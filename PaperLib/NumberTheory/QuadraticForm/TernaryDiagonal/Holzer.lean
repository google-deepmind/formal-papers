module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.Sqrt
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Find
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

/-!
# Holzer's Theorem and Finite-Box Decidability for Diagonal Ternary Conics

This module formalizes Holzer's theorem (Mordell, *Diophantine Equations*, Chapter 7, Theorem 5)
on small integer solutions to diagonal ternary quadratic equations $a X^2 + b Y^2 + c Z^2 = 0$,
together with the resulting finite-box decision procedure over $\mathbb{Z}$ and its equivalence
with isotropy of `QuadraticMap.weightedSumSquares ℤ ![a, b, c]`:

1. **Projective secant identities**: over any commutative ring $R$, the tangent-secant map
   $(X', Y', Z') = (x Q - 2 p_1 B, y Q - 2 p_2 B, z Q - 2 p_3 B)$ scales the diagonal form
   $\langle d, -b, -c \rangle$ by $Q^2$ and satisfies the divisibility relation
   $x X' + b(y p_1 - x p_2)^2 + c(z p_1 - x p_3)^2 = -p_1^2 \langle d, -b, -c \rangle(x, y, z)$.
2. **Holzer's theorem**: whenever $b, c > 0$ and $a X^2 + b Y^2 + c Z^2 = 0$ admits a nontrivial
   integer solution, it admits a nontrivial integer solution $(X_0, Y_0, Z_0)$ inside Mordell's
   box $X_0^2 \le b c$, $Y_0^2 \le |a| c$, $Z_0^2 \le |a| b$.
3. **Finite-box decidability**: reduction of nontrivial solvability of $a X^2 + b Y^2 + c Z^2 = 0$
   for arbitrary $a, b, c \in \mathbb{Z}$ to a bounded search over `Finset.Icc`.

## Main declarations

- `QuadraticMap.weightedSumSquares_ternary_secant`,
  `QuadraticMap.weightedSumSquares_ternary_secant_mul`: projective secant and divisibility
  identities for diagonal ternary quadratic forms over arbitrary commutative rings.
- `Int.mordellConicBounded`, `Int.mordellConicBounded_def`, `Int.mordellConicBounded_iff`:
  Mordell's coordinate bound $X^2 \le b c \wedge Y^2 \le |a| c \wedge Z^2 \le |a| b$.
- `Int.mordell_conic_bounded`, `Int.mordell_conic_bounded_iff_box`: Holzer's theorem and its
  equivalent `Finset.Icc` bounded-search formulation.
- `Int.hasNontrivialConicBox`, `Int.hasNontrivialConicBox_def`, `Int.hasNontrivialConicBox_apply`,
  `Int.hasNontrivialConicSol`, `Int.hasNontrivialConicSol_def`, `Int.hasNontrivialConicSol_apply`,
  `Int.hasNontrivialConicSol_eq_true_iff`: finite-step decision procedure for nontrivial integer
  solutions of $a X^2 + b Y^2 + c Z^2 = 0$ and its soundness and completeness.
- `Int.mordell_conic_bounded_weightedSumSquares`,
  `Int.hasNontrivialConicSol_eq_true_iff_weightedSumSquares`: bridges to
  `QuadraticMap.weightedSumSquares ℤ ![a, b, c]`.

## References

* Alessandro Podo, Filippo Revello, *Integer solutions to the anomaly equations for a class of
  chiral gauge theories*, arXiv:2205.03428 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace QuadraticMap

private lemma weightedSumSquares_ternary_eq {R : Type*} [CommRing R] (a b c : R) (v : Fin 3 → R) :
    weightedSumSquares R ![a, b, c] v = a * v 0 ^ 2 + b * v 1 ^ 2 + c * v 2 ^ 2 := by
  rw [weightedSumSquares_apply, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]
  ring

/-- Projective secant identity for diagonal ternary quadratic forms: over any commutative ring $R$,
setting $Q = d p_1^2 - b p_2^2 - c p_3^2$ and $B = d x p_1 - b y p_2 - c z p_3$, the secant point
$(X', Y', Z') = (x Q - 2 p_1 B, y Q - 2 p_2 B, z Q - 2 p_3 B)$ satisfies
$\langle d, -b, -c \rangle(X', Y', Z') = Q^2 \langle d, -b, -c \rangle(x, y, z)$. -/
theorem weightedSumSquares_ternary_secant {R : Type*} [CommRing R]
    (d b c x y z p₁ p₂ p₃ : R) :
    let Q := d * p₁ ^ 2 - b * p₂ ^ 2 - c * p₃ ^ 2
    let B := d * x * p₁ - b * y * p₂ - c * z * p₃
    weightedSumSquares R ![d, -b, -c]
        ![x * Q - 2 * p₁ * B, y * Q - 2 * p₂ * B, z * Q - 2 * p₃ * B] =
      Q ^ 2 * weightedSumSquares R ![d, -b, -c] ![x, y, z] := by
  intro Q B
  rw [weightedSumSquares_ternary_eq, weightedSumSquares_ternary_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Q, B]
  ring

/-- Secant divisibility identity for diagonal ternary quadratic forms: over any commutative ring
$R$, setting $Q = d p_1^2 - b p_2^2 - c p_3^2$ and $B = d x p_1 - b y p_2 - c z p_3$, one has
$x(x Q - 2 p_1 B) + b(y p_1 - x p_2)^2 + c(z p_1 - x p_3)^2 =
  -p_1^2 \langle d, -b, -c \rangle(x, y, z)$. -/
theorem weightedSumSquares_ternary_secant_mul {R : Type*} [CommRing R]
    (d b c x y z p₁ p₂ p₃ : R) :
    let Q := d * p₁ ^ 2 - b * p₂ ^ 2 - c * p₃ ^ 2
    let B := d * x * p₁ - b * y * p₂ - c * z * p₃
    x * (x * Q - 2 * p₁ * B) + b * (y * p₁ - x * p₂) ^ 2 + c * (z * p₁ - x * p₃) ^ 2 =
      -(p₁ ^ 2 * weightedSumSquares R ![d, -b, -c] ![x, y, z]) := by
  intro Q B
  rw [weightedSumSquares_ternary_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Q, B]
  ring

end QuadraticMap

namespace Int

/-- Mordell's search box for nontrivial integer solutions to $a X^2 + b Y^2 + c Z^2 = 0$ with
$b, c > 0$: $X^2 \le b c$, $Y^2 \le |a| c$, and $Z^2 \le |a| b$. -/
@[expose] def mordellConicBounded (a b c X Y Z : ℤ) : Prop :=
  X ^ 2 ≤ b * c ∧ Y ^ 2 ≤ |a| * c ∧ Z ^ 2 ≤ |a| * b

/-- Defining formula for `Int.mordellConicBounded`. -/
theorem mordellConicBounded_def :
    mordellConicBounded = fun a b c X Y Z ↦
      X ^ 2 ≤ b * c ∧ Y ^ 2 ≤ |a| * c ∧ Z ^ 2 ≤ |a| * b :=
  rfl

/-- Unfolding characterization of `Int.mordellConicBounded`. -/
@[simp, grind =]
theorem mordellConicBounded_iff (a b c X Y Z : ℤ) :
    mordellConicBounded a b c X Y Z ↔ X ^ 2 ≤ b * c ∧ Y ^ 2 ≤ |a| * c ∧ Z ^ 2 ≤ |a| * b :=
  Iff.rfl

private lemma int_abs_le_sqrt_iff_sq_le {X B : ℤ} (hB : 0 ≤ B) :
    |X| ≤ B.sqrt ↔ X ^ 2 ≤ B := by
  change |X| ≤ (B.toNat.sqrt : ℤ) ↔ X ^ 2 ≤ B
  rw [← Int.natCast_natAbs X, Nat.cast_le, Nat.le_sqrt', ← Nat.cast_le (α := ℤ),
    Nat.cast_pow, Int.natCast_natAbs, sq_abs, Int.toNat_of_nonneg hB]

private lemma exists_min_pos_x_sol {d b c : ℤ} (hb : 0 < b) (hc : 0 < c)
    (hsol : ∃ X Y Z : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ d * X ^ 2 = b * Y ^ 2 + c * Z ^ 2) :
    ∃ x y z : ℤ, 0 < x ∧ d * x ^ 2 = b * y ^ 2 + c * z ^ 2 ∧
      ∀ x' y' z' : ℤ, 0 < x' → d * x' ^ 2 = b * y' ^ 2 + c * z' ^ 2 → x ≤ x' := by
  classical
  have h_ex : ∃ n : ℕ, 0 < n ∧ ∃ y z : ℤ, d * (n : ℤ) ^ 2 = b * y ^ 2 + c * z ^ 2 := by
    rcases hsol with ⟨X, Y, Z, hne, hsq⟩
    have hX : X ≠ 0 := by
      intro hX0
      subst hX0
      have hY0 : Y = 0 := by nlinarith only [hsq, hb, hc, sq_nonneg Y, sq_nonneg Z]
      have hZ0 : Z = 0 := by nlinarith only [hsq, hb, hc, sq_nonneg Y, sq_nonneg Z]
      exact hne.elim (· rfl) (·.elim (· hY0) (· hZ0))
    refine ⟨X.natAbs, Int.natAbs_pos.mpr hX, Y, Z, ?_⟩
    rw [Int.natAbs_sq]
    exact hsq
  let n₀ : ℕ := Nat.find h_ex
  have hn₀ := Nat.find_spec h_ex
  rcases hn₀.2 with ⟨y, z, hyz⟩
  refine ⟨(n₀ : ℤ), y, z, Nat.cast_pos.mpr hn₀.1, hyz, fun x' y' z' hx' hsq' ↦ ?_⟩
  have hle : n₀ ≤ x'.natAbs := Nat.find_min' h_ex
    ⟨Int.natAbs_pos.mpr hx'.ne', y', z', by rw [Int.natAbs_sq]; exact hsq'⟩
  have hcast : (n₀ : ℤ) ≤ (x'.natAbs : ℤ) := Nat.cast_le.mpr hle
  rwa [Int.natAbs_of_nonneg hx'.le] at hcast

private lemma exists_add_two_mul_abs_le {A B' : ℤ} (hA : 0 < A) :
    ∃ k : ℤ, |B' + 2 * k * A| ≤ A := by
  let q : ℤ := (B' + A) / (2 * A)
  refine ⟨-q, ?_⟩
  have h2A : 0 < 2 * A := mul_pos two_pos hA
  have hmod0 : 0 ≤ (B' + A) % (2 * A) := Int.emod_nonneg _ h2A.ne'
  have hmod1 : (B' + A) % (2 * A) < 2 * A := Int.emod_lt_of_pos _ h2A
  have hdiv : 2 * A * q + (B' + A) % (2 * A) = B' + A := Int.mul_ediv_add_emod (B' + A) (2 * A)
  rw [abs_le]
  constructor <;> linarith

private def holzerT (x y z : ℤ) (p : ℤ × ℤ × ℤ) : ℤ × ℤ :=
  (y * p.1 - x * p.2.1, z * p.1 - x * p.2.2)

private def holzerQ (d b c : ℤ) (p : ℤ × ℤ × ℤ) : ℤ :=
  d * p.1 ^ 2 - b * p.2.1 ^ 2 - c * p.2.2 ^ 2

private def holzerB (d b c x y z : ℤ) (p : ℤ × ℤ × ℤ) : ℤ :=
  d * x * p.1 - b * y * p.2.1 - c * z * p.2.2

private def holzerP (P₀ Q₀ : ℤ × ℤ × ℤ) (s t : ℤ) : ℤ × ℤ × ℤ :=
  (s * P₀.1 + t * Q₀.1, s * P₀.2.1 + t * Q₀.2.1, s * P₀.2.2 + t * Q₀.2.2)

private def holzerLatPred (b c x y z : ℤ) (P₀ Q₀ : ℤ × ℤ × ℤ) (n : ℕ) : Prop :=
  0 < n ∧ ∃ s t : ℤ, (s ≠ 0 ∨ t ≠ 0) ∧
    b * (holzerT x y z (holzerP P₀ Q₀ s t)).1 ^ 2 +
      c * (holzerT x y z (holzerP P₀ Q₀ s t)).2 ^ 2 = x * (n : ℤ)

private lemma holzer_x_dvd {d b c x y z : ℤ}
    (hxyz : d * x ^ 2 = b * y ^ 2 + c * z ^ 2) (p : ℤ × ℤ × ℤ) :
    b * (holzerT x y z p).1 ^ 2 + c * (holzerT x y z p).2 ^ 2 =
      x * (2 * p.1 * holzerB d b c x y z p - x * holzerQ d b c p) := by
  dsimp only [holzerT, holzerQ, holzerB]
  linear_combination -p.1 ^ 2 * hxyz

private lemma holzer_secant_sol {d b c x y z : ℤ}
    (hxyz : d * x ^ 2 = b * y ^ 2 + c * z ^ 2) (p : ℤ × ℤ × ℤ) :
    let X' := x * holzerQ d b c p - 2 * p.1 * holzerB d b c x y z p
    let Y' := y * holzerQ d b c p - 2 * p.2.1 * holzerB d b c x y z p
    let Z' := z * holzerQ d b c p - 2 * p.2.2 * holzerB d b c x y z p
    d * X' ^ 2 = b * Y' ^ 2 + c * Z' ^ 2 ∧
      x * X' = -(b * (holzerT x y z p).1 ^ 2 + c * (holzerT x y z p).2 ^ 2) := by
  intro X' Y' Z'
  refine ⟨?_, ?_⟩
  · have hzero : d * X' ^ 2 - b * Y' ^ 2 - c * Z' ^ 2 = 0 := by
      dsimp only [X', Y', Z', holzerQ, holzerB]
      linear_combination (d * p.1 ^ 2 - b * p.2.1 ^ 2 - c * p.2.2 ^ 2) ^ 2 * hxyz
    linarith
  · rw [holzer_x_dvd hxyz p]
    dsimp only [X']
    ring

private lemma holzer_gcd_eq_one_of_min {d b c x y z : ℤ} (hx_pos : 0 < x)
    (hxyz : d * x ^ 2 = b * y ^ 2 + c * z ^ 2)
    (hmin : ∀ x' y' z' : ℤ, 0 < x' → d * x' ^ 2 = b * y' ^ 2 + c * z' ^ 2 → x ≤ x') :
    Int.gcd x (Int.gcd y z) = 1 := by
  let g : ℕ := Int.gcd x (Int.gcd y z)
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun hg0 ↦
    hx_pos.ne' (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hg0).1)
  by_contra hg1
  have hg2 : 2 ≤ g := by omega
  have hgx : (g : ℤ) ∣ x := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  have hgy : (g : ℤ) ∣ y :=
    Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hgz : (g : ℤ) ∣ z :=
    Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  let x' := x / (g : ℤ)
  let y' := y / (g : ℤ)
  let z' := z / (g : ℤ)
  have hx'g : (g : ℤ) * x' = x := Int.mul_ediv_cancel' hgx
  have hy'g : (g : ℤ) * y' = y := Int.mul_ediv_cancel' hgy
  have hz'g : (g : ℤ) * z' = z := Int.mul_ediv_cancel' hgz
  have hx'_pos : 0 < x' := by nlinarith only [hx'g, hx_pos, hg_pos]
  have hsq' : d * x' ^ 2 = b * y' ^ 2 + c * z' ^ 2 := by
    have hmul : (g : ℤ) ^ 2 * (d * x' ^ 2 - b * y' ^ 2 - c * z' ^ 2) = 0 := by
      calc
        (g : ℤ) ^ 2 * (d * x' ^ 2 - b * y' ^ 2 - c * z' ^ 2)
          = d * ((g : ℤ) * x') ^ 2 - b * ((g : ℤ) * y') ^ 2 - c * ((g : ℤ) * z') ^ 2 := by ring
        _ = d * x ^ 2 - b * y ^ 2 - c * z ^ 2 := by rw [hx'g, hy'g, hz'g]
        _ = 0 := by linarith
    have hg2_ne : (g : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hg_pos.ne')
    have h0 := (mul_eq_zero.mp hmul).resolve_left hg2_ne
    linarith
  have hx_le := hmin x' y' z' hx'_pos hsq'
  have hg2z : (2 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hg2
  have hmul_le : 2 * x' ≤ (g : ℤ) * x' := mul_le_mul_of_nonneg_right hg2z hx'_pos.le
  linarith

private lemma holzer_even_Q_contradiction {d b c x y z : ℤ} (hx_pos : 0 < x)
    (hxyz : d * x ^ 2 = b * y ^ 2 + c * z ^ 2)
    (hmin : ∀ x' y' z' : ℤ, 0 < x' → d * x' ^ 2 = b * y' ^ 2 + c * z' ^ 2 → x ≤ x')
    {p : ℤ × ℤ × ℤ} {M : ℤ} (hQ : 2 ∣ holzerQ d b c p) (hM_pos : 0 < M) (hM_lt : M < 2 * x)
    (hM_eq : b * (holzerT x y z p).1 ^ 2 + c * (holzerT x y z p).2 ^ 2 = x * M) : False := by
  rcases hQ with ⟨q, hq⟩
  let X₂ := x * q - p.1 * holzerB d b c x y z p
  let Y₂ := y * q - p.2.1 * holzerB d b c x y z p
  let Z₂ := z * q - p.2.2 * holzerB d b c x y z p
  have hsol2 : d * X₂ ^ 2 = b * Y₂ ^ 2 + c * Z₂ ^ 2 := by
    have hs := (holzer_secant_sol hxyz p).1
    have hmul : 4 * (d * X₂ ^ 2 - b * Y₂ ^ 2 - c * Z₂ ^ 2) = 0 := by
      calc
        4 * (d * X₂ ^ 2 - b * Y₂ ^ 2 - c * Z₂ ^ 2)
          = d * (2 * X₂) ^ 2 - b * (2 * Y₂) ^ 2 - c * (2 * Z₂) ^ 2 := by ring
        _ = d * (x * holzerQ d b c p - 2 * p.1 * holzerB d b c x y z p) ^ 2 -
              b * (y * holzerQ d b c p - 2 * p.2.1 * holzerB d b c x y z p) ^ 2 -
              c * (z * holzerQ d b c p - 2 * p.2.2 * holzerB d b c x y z p) ^ 2 := by
            rw [hq]; dsimp only [X₂, Y₂, Z₂]; ring_nf
        _ = 0 := by linarith
    linarith
  have hX2_eq : 2 * x * X₂ = -(x * M) := by
    have hxX := (holzer_secant_sol hxyz p).2
    rw [hM_eq, hq] at hxX
    dsimp only [X₂]
    linear_combination hxX
  have h2X2 : 2 * (-X₂) = M := mul_left_cancel₀ hx_pos.ne' (by linear_combination -hX2_eq)
  have hsol2' : d * (-X₂) ^ 2 = b * Y₂ ^ 2 + c * Z₂ ^ 2 := by rw [neg_sq]; exact hsol2
  have hX2_pos : 0 < -X₂ := by linarith [hM_pos, h2X2]
  have hle_x := hmin (-X₂) Y₂ Z₂ hX2_pos hsol2'
  linarith [hM_lt, h2X2, hle_x]

private lemma holzer_pos_x_bound {d b c : ℤ} (hd : 0 < d) (hb : 0 < b) (hc : 0 < c)
    (hsol : ∃ X Y Z : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ d * X ^ 2 = b * Y ^ 2 + c * Z ^ 2) :
    ∃ X₀ Y₀ Z₀ : ℤ, (X₀ ≠ 0 ∨ Y₀ ≠ 0 ∨ Z₀ ≠ 0) ∧
      d * X₀ ^ 2 = b * Y₀ ^ 2 + c * Z₀ ^ 2 ∧ X₀ ^ 2 ≤ b * c := by
  classical
  obtain ⟨x, y, z, hx_pos, hxyz, hmin⟩ := exists_min_pos_x_sol hb hc hsol
  by_cases hle : x ^ 2 ≤ b * c
  · exact ⟨x, y, z, Or.inl hx_pos.ne', hxyz, hle⟩
  · exfalso
    have hx_gt : b * c < x ^ 2 := lt_of_not_ge hle
    have hg_eq1 : Int.gcd x (Int.gcd y z) = 1 := holzer_gcd_eq_one_of_min hx_pos hxyz hmin
    let h : ℕ := Int.gcd y z
    have hh_ne : h ≠ 0 := by
      intro hh0
      have hy0 : y = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hh0).1
      have hz0 : z = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hh0).2
      rw [hy0, hz0] at hxyz
      have hx0 : x = 0 := by nlinarith only [hxyz, hd, hx_pos]
      exact hx_pos.ne' hx0
    have hhy : (h : ℤ) ∣ y := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
    have hhz : (h : ℤ) ∣ z := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
    let y' : ℤ := y / (h : ℤ)
    let z' : ℤ := z / (h : ℤ)
    have hy' : (h : ℤ) * y' = y := Int.mul_ediv_cancel' hhy
    have hz' : (h : ℤ) * z' = z := Int.mul_ediv_cancel' hhz
    have hgcd_yz : Int.gcd y' z' = 1 := by
      have hmul : h * Int.gcd y' z' = h * 1 := by
        calc
          h * Int.gcd y' z' = ((h : ℤ).natAbs * y'.natAbs).gcd ((h : ℤ).natAbs * z'.natAbs) := by
              rw [Int.natAbs_natCast, Nat.gcd_mul_left]; rfl
          _ = ((h : ℤ) * y').natAbs.gcd ((h : ℤ) * z').natAbs := by
              rw [← Int.natAbs_mul, ← Int.natAbs_mul]
          _ = h := by rw [hy', hz']; rfl
          _ = h * 1 := (Nat.mul_one h).symm
      exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hh_ne) hmul
    have hgcd_hx : Int.gcd (h : ℤ) x = 1 := by
      have hcomm : Int.gcd (h : ℤ) x = Int.gcd x h := by
        change (h : ℤ).natAbs.gcd x.natAbs = x.natAbs.gcd h
        rw [Int.natAbs_natCast, Nat.gcd_comm]
      rw [hcomm, hg_eq1]
    let u₀ : ℤ := Int.gcdA y' z'
    let v₀ : ℤ := Int.gcdB y' z'
    have huv : y' * u₀ + z' * v₀ = 1 := by
      have h1 := Int.gcd_eq_gcd_ab y' z'
      rw [hgcd_yz] at h1
      exact h1.symm
    let α : ℤ := Int.gcdA (h : ℤ) x
    let β : ℤ := Int.gcdB (h : ℤ) x
    have hαβ : (h : ℤ) * α + x * β = 1 := by
      have h1 := Int.gcd_eq_gcd_ab (h : ℤ) x
      rw [hgcd_hx] at h1
      exact h1.symm
    let P₀ : ℤ × ℤ × ℤ := (α, -β * y', -β * z')
    let Q₀ : ℤ × ℤ × ℤ := (0, v₀, -u₀)
    have hTP : ∀ s t : ℤ,
        holzerT x y z (holzerP P₀ Q₀ s t) = (s * y' - t * x * v₀, s * z' + t * x * u₀) := by
      intro s t
      dsimp only [holzerT, holzerP, P₀, Q₀]
      ext
      · calc
          y * (s * α + t * 0) - x * (s * (-β * y') + t * v₀)
            = ((h : ℤ) * y') * (s * α) + x * s * β * y' - t * x * v₀ := by rw [hy']; ring
          _ = s * ((h : ℤ) * α + x * β) * y' - t * x * v₀ := by ring
          _ = s * y' - t * x * v₀ := by rw [hαβ, mul_one]
      · calc
          z * (s * α + t * 0) - x * (s * (-β * z') + t * (-u₀))
            = ((h : ℤ) * z') * (s * α) + x * s * β * z' + t * x * u₀ := by rw [hz']; ring
          _ = s * ((h : ℤ) * α + x * β) * z' + t * x * u₀ := by ring
          _ = s * z' + t * x * u₀ := by rw [hαβ, mul_one]
    have hT_ne : ∀ s t : ℤ, (s ≠ 0 ∨ t ≠ 0) →
        holzerT x y z (holzerP P₀ Q₀ s t) ≠ (0, 0) := by
      intro s t hst h0
      have h1 : (holzerT x y z (holzerP P₀ Q₀ s t)).1 = 0 := congrArg Prod.fst h0
      have h2 : (holzerT x y z (holzerP P₀ Q₀ s t)).2 = 0 := congrArg Prod.snd h0
      rw [hTP] at h1 h2
      dsimp only at h1 h2
      have hs0 : s = 0 := by
        have hlin : s * (y' * u₀ + z' * v₀) =
            u₀ * (s * y' - t * x * v₀) + v₀ * (s * z' + t * x * u₀) := by ring
        rw [huv, mul_one, h1, h2] at hlin
        linarith
      have htx0 : t * x = 0 := by
        have hlin : t * x * (y' * u₀ + z' * v₀) =
            y' * (s * z' + t * x * u₀) - z' * (s * y' - t * x * v₀) := by ring
        rw [huv, mul_one, h1, h2] at hlin
        linarith
      have ht0 : t = 0 := (mul_eq_zero.mp htx0).resolve_right hx_pos.ne'
      exact hst.elim (· hs0) (· ht0)
    have hdet : ∀ s₁ t₁ s₂ t₂ : ℤ,
        (holzerT x y z (holzerP P₀ Q₀ s₁ t₁)).1 * (holzerT x y z (holzerP P₀ Q₀ s₂ t₂)).2 -
          (holzerT x y z (holzerP P₀ Q₀ s₁ t₁)).2 * (holzerT x y z (holzerP P₀ Q₀ s₂ t₂)).1 =
          (s₁ * t₂ - t₁ * s₂) * x := by
      intro s₁ t₁ s₂ t₂
      rw [hTP, hTP]
      dsimp only
      linear_combination (s₁ * t₂ - t₁ * s₂) * x * huv
    have h_inhab : ∃ n : ℕ, holzerLatPred b c x y z P₀ Q₀ n := by
      let w0 := holzerT x y z (holzerP P₀ Q₀ 1 0)
      let M := 2 * (holzerP P₀ Q₀ 1 0).1 * holzerB d b c x y z (holzerP P₀ Q₀ 1 0) -
        x * holzerQ d b c (holzerP P₀ Q₀ 1 0)
      have hpos : 0 < b * w0.1 ^ 2 + c * w0.2 ^ 2 := by
        have hne := hT_ne 1 0 (Or.inl one_ne_zero)
        by_contra hle0
        have h10 : w0.1 = 0 := by
          nlinarith only [hle0, hb, hc, sq_nonneg w0.1, sq_nonneg w0.2]
        have h20 : w0.2 = 0 := by
          nlinarith only [hle0, hb, hc, sq_nonneg w0.1, sq_nonneg w0.2]
        exact hne (Prod.ext h10 h20)
      have hM_eq : b * w0.1 ^ 2 + c * w0.2 ^ 2 = x * M := holzer_x_dvd hxyz _
      have hM_pos : 0 < M := by nlinarith only [hpos, hx_pos, hM_eq]
      refine ⟨M.natAbs, Int.natAbs_pos.mpr hM_pos.ne', 1, 0, Or.inl one_ne_zero, ?_⟩
      rw [Int.natAbs_of_nonneg hM_pos.le]
      exact hM_eq
    let A_nat : ℕ := Nat.find h_inhab
    have hA_spec := Nat.find_spec h_inhab
    rcases hA_spec.2 with ⟨s₁, t₁, hst₁, hA_eq⟩
    let A : ℤ := (A_nat : ℤ)
    have hA_pos : 0 < A := Nat.cast_pos.mpr hA_spec.1
    have hgcd_st : Int.gcd s₁ t₁ = 1 := by
      by_contra hr1
      let r : ℕ := Int.gcd s₁ t₁
      have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦
        hst₁.elim (fun hs ↦ hs (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hr0).1))
          (fun ht ↦ ht (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hr0).2))
      have hr2 : 2 ≤ r := by omega
      have hrs : (r : ℤ) ∣ s₁ := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
      have hrt : (r : ℤ) ∣ t₁ := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
      let s' := s₁ / (r : ℤ)
      let t' := t₁ / (r : ℤ)
      have hs' : (r : ℤ) * s' = s₁ := Int.mul_ediv_cancel' hrs
      have ht' : (r : ℤ) * t' = t₁ := Int.mul_ediv_cancel' hrt
      have hst' : s' ≠ 0 ∨ t' ≠ 0 := by
        rcases hst₁ with hs | ht
        · exact Or.inl fun h0 ↦ hs (by rw [← hs', h0, mul_zero])
        · exact Or.inr fun h0 ↦ ht (by rw [← ht', h0, mul_zero])
      let P' := holzerP P₀ Q₀ s' t'
      let M := 2 * P'.1 * holzerB d b c x y z P' - x * holzerQ d b c P'
      have hM_eq : b * (holzerT x y z P').1 ^ 2 + c * (holzerT x y z P').2 ^ 2 = x * M :=
        holzer_x_dvd hxyz P'
      have hscale : (holzerT x y z (holzerP P₀ Q₀ s₁ t₁)).1 =
            (r : ℤ) * (holzerT x y z P').1 ∧
          (holzerT x y z (holzerP P₀ Q₀ s₁ t₁)).2 = (r : ℤ) * (holzerT x y z P').2 := by
        dsimp only [P']
        rw [hTP, hTP]
        dsimp only
        rw [← hs', ← ht']
        constructor <;> ring
      have hr2_M : x * A = x * ((r : ℤ) ^ 2 * M) := by
        calc
          x * A = b * (holzerT x y z (holzerP P₀ Q₀ s₁ t₁)).1 ^ 2 +
              c * (holzerT x y z (holzerP P₀ Q₀ s₁ t₁)).2 ^ 2 := hA_eq.symm
          _ = (r : ℤ) ^ 2 * (b * (holzerT x y z P').1 ^ 2 + c * (holzerT x y z P').2 ^ 2) := by
              rw [hscale.1, hscale.2]; ring
          _ = x * ((r : ℤ) ^ 2 * M) := by rw [hM_eq]; ring
      have hA_rM : A = (r : ℤ) ^ 2 * M := mul_left_cancel₀ hx_pos.ne' hr2_M
      have hM_pos : 0 < M := by
        by_contra hle0
        have : (r : ℤ) ^ 2 * M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.mp hle0)
        linarith [hA_rM, hA_pos]
      have hM_lt : M.natAbs < A_nat := by
        have hr4 : (4 : ℤ) ≤ (r : ℤ) ^ 2 := by
          have hr2z : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr2
          nlinarith only [hr2z]
        have hlt : M < A := by
          have : 4 * M ≤ (r : ℤ) ^ 2 * M := mul_le_mul_of_nonneg_right hr4 hM_pos.le
          linarith [hA_rM, hM_pos]
        have hcast : (M.natAbs : ℤ) < (A_nat : ℤ) := by rwa [Int.natAbs_of_nonneg hM_pos.le]
        exact Nat.cast_lt.mp hcast
      exact Nat.find_min h_inhab hM_lt
        ⟨Int.natAbs_pos.mpr hM_pos.ne', s', t', hst', by
          rw [Int.natAbs_of_nonneg hM_pos.le]; exact hM_eq⟩
    let a₁ := Int.gcdA s₁ t₁
    let b₁ := Int.gcdB s₁ t₁
    have hab₁ : s₁ * a₁ + t₁ * b₁ = 1 := by
      have h1 := Int.gcd_eq_gcd_ab s₁ t₁
      rw [hgcd_st] at h1
      exact h1.symm
    let s₂' := -b₁
    let t₂' := a₁
    let P₁ := holzerP P₀ Q₀ s₁ t₁
    let P₂' := holzerP P₀ Q₀ s₂' t₂'
    let P₁₂' := holzerP P₀ Q₀ (s₁ + s₂') (t₁ + t₂')
    let w₁ := holzerT x y z P₁
    let w₂' := holzerT x y z P₂'
    have hP₁₂' : holzerT x y z P₁₂' = (w₁.1 + w₂'.1, w₁.2 + w₂'.2) := by
      dsimp only [P₁₂', w₁, w₂', P₁, P₂']
      rw [hTP, hTP, hTP]
      ext <;> dsimp only <;> ring
    let C' := 2 * P₂'.1 * holzerB d b c x y z P₂' - x * holzerQ d b c P₂'
    let S' := 2 * P₁₂'.1 * holzerB d b c x y z P₁₂' - x * holzerQ d b c P₁₂'
    let B' := S' - A - C'
    have hC'_eq : b * w₂'.1 ^ 2 + c * w₂'.2 ^ 2 = x * C' := holzer_x_dvd hxyz P₂'
    have hS'_eq : b * (w₁.1 + w₂'.1) ^ 2 + c * (w₁.2 + w₂'.2) ^ 2 = x * S' := by
      have h1 := holzer_x_dvd hxyz P₁₂'
      rw [hP₁₂'] at h1
      exact h1
    have hB'_eq : 2 * (b * w₁.1 * w₂'.1 + c * w₁.2 * w₂'.2) = x * B' := by
      dsimp only [B']
      linear_combination hS'_eq - hA_eq - hC'_eq
    obtain ⟨k, hkB⟩ := exists_add_two_mul_abs_le (B' := B') hA_pos
    let s₂ := s₂' + k * s₁
    let t₂ := t₂' + k * t₁
    let P₂ := holzerP P₀ Q₀ s₂ t₂
    let w₂ := holzerT x y z P₂
    let B := B' + 2 * k * A
    let C := C' + k * B' + k ^ 2 * A
    have hdet_st : s₁ * t₂ - t₁ * s₂ = 1 := by
      dsimp only [s₂, t₂, s₂', t₂']
      linear_combination hab₁
    have hst₂ : s₂ ≠ 0 ∨ t₂ ≠ 0 := by
      by_contra h0
      push Not at h0
      rw [h0.1, h0.2] at hdet_st
      linarith
    have hw₂ : w₂ = (w₂'.1 + k * w₁.1, w₂'.2 + k * w₁.2) := by
      dsimp only [w₂, P₂, w₂', P₂', w₁, P₁, s₂, t₂]
      rw [hTP, hTP, hTP]
      ext <;> dsimp only <;> ring
    have hC_eq : b * w₂.1 ^ 2 + c * w₂.2 ^ 2 = x * C := by
      rw [hw₂]
      dsimp only [C]
      calc
        b * (w₂'.1 + k * w₁.1) ^ 2 + c * (w₂'.2 + k * w₁.2) ^ 2
          = (b * w₂'.1 ^ 2 + c * w₂'.2 ^ 2) +
              k * (2 * (b * w₁.1 * w₂'.1 + c * w₁.2 * w₂'.2)) +
              k ^ 2 * (b * w₁.1 ^ 2 + c * w₁.2 ^ 2) := by ring
        _ = x * C' + k * (x * B') + k ^ 2 * (x * A) := by rw [hC'_eq, hB'_eq, hA_eq]
        _ = x * (C' + k * B' + k ^ 2 * A) := by ring
    have hB_eq : 2 * (b * w₁.1 * w₂.1 + c * w₁.2 * w₂.2) = x * B := by
      rw [hw₂]
      dsimp only [B]
      calc
        2 * (b * w₁.1 * (w₂'.1 + k * w₁.1) + c * w₁.2 * (w₂'.2 + k * w₁.2))
          = 2 * (b * w₁.1 * w₂'.1 + c * w₁.2 * w₂'.2) +
              2 * k * (b * w₁.1 ^ 2 + c * w₁.2 ^ 2) := by ring
        _ = x * B' + 2 * k * (x * A) := by rw [hB'_eq, hA_eq]
        _ = x * (B' + 2 * k * A) := by ring
    have hC_pos : 0 < C := by
      have hne := hT_ne s₂ t₂ hst₂
      have hpos : 0 < b * w₂.1 ^ 2 + c * w₂.2 ^ 2 := by
        by_contra h0
        have hw21 : w₂.1 = 0 := by nlinarith only [h0, hb, hc, sq_nonneg w₂.1, sq_nonneg w₂.2]
        have hw22 : w₂.2 = 0 := by nlinarith only [h0, hb, hc, sq_nonneg w₂.1, sq_nonneg w₂.2]
        exact hne (Prod.ext hw21 hw22)
      nlinarith only [hpos, hx_pos, hC_eq]
    have hAC : A ≤ C := by
      have hle := Nat.find_min' h_inhab (m := C.natAbs)
        ⟨Int.natAbs_pos.mpr hC_pos.ne', s₂, t₂, hst₂, by
          rw [Int.natAbs_of_nonneg hC_pos.le]; exact hC_eq⟩
      have hle' : (A_nat : ℤ) ≤ (C.natAbs : ℤ) := Nat.cast_le.mpr hle
      rwa [Int.natAbs_of_nonneg hC_pos.le] at hle'
    have hdet_w : w₁.1 * w₂.2 - w₁.2 * w₂.1 = x := by
      have hd_det := hdet s₁ t₁ s₂ t₂
      rw [hdet_st, one_mul] at hd_det
      exact hd_det
    have hdisc : B ^ 2 - 4 * A * C = -4 * b * c := by
      have hmul : x ^ 2 * (B ^ 2 - 4 * A * C) = x ^ 2 * (-4 * b * c) := by
        calc
          x ^ 2 * (B ^ 2 - 4 * A * C)
            = (x * B) ^ 2 - 4 * (x * A) * (x * C) := by ring
          _ = (2 * (b * w₁.1 * w₂.1 + c * w₁.2 * w₂.2)) ^ 2 -
                4 * (b * w₁.1 ^ 2 + c * w₁.2 ^ 2) * (b * w₂.1 ^ 2 + c * w₂.2 ^ 2) := by
              rw [hB_eq, hA_eq, hC_eq]
          _ = -4 * b * c * (w₁.1 * w₂.2 - w₁.2 * w₂.1) ^ 2 := by ring
          _ = x ^ 2 * (-4 * b * c) := by rw [hdet_w]; ring
      exact mul_left_cancel₀ (pow_ne_zero 2 hx_pos.ne') hmul
    by_cases hAx : A < x
    · have hs := (holzer_secant_sol hxyz P₁).1
      have hxX := (holzer_secant_sol hxyz P₁).2
      rw [hA_eq] at hxX
      set X' := x * holzerQ d b c P₁ - 2 * P₁.1 * holzerB d b c x y z P₁
      set Y' := y * holzerQ d b c P₁ - 2 * P₁.2.1 * holzerB d b c x y z P₁
      set Z' := z * holzerQ d b c P₁ - 2 * P₁.2.2 * holzerB d b c x y z P₁
      have hX'_eq : X' = -A := mul_left_cancel₀ hx_pos.ne' (by linear_combination hxX)
      have hsq_neg : d * (-X') ^ 2 = b * Y' ^ 2 + c * Z' ^ 2 := by
        rw [neg_sq]; exact hs
      have hle_x := hmin (-X') Y' Z' (by omega) hsq_neg
      omega
    · have hxA : x ≤ A := le_of_not_gt hAx
      by_cases hQ1 : holzerQ d b c P₁ % 2 = 0
      · have hB2 : B ^ 2 ≤ A ^ 2 := by nlinarith only [abs_le.mp hkB]
        have h3A2 : 3 * A ^ 2 ≤ 4 * b * c := by nlinarith only [hdisc, hB2, hAC, hA_pos]
        have hA_lt2x : A < 2 * x := by
          have : A ^ 2 < (2 * x) ^ 2 := by nlinarith only [h3A2, hx_gt]
          nlinarith only [this, hA_pos, hx_pos]
        exact holzer_even_Q_contradiction hx_pos hxyz hmin
          (Int.dvd_of_emod_eq_zero hQ1) hA_pos hA_lt2x hA_eq
      · by_cases hQ2 : holzerQ d b c P₂ % 2 = 0
        · have hB2 : B ^ 2 ≤ A ^ 2 := by nlinarith only [abs_le.mp hkB]
          have h3A2 : 3 * A ^ 2 ≤ 4 * b * c := by nlinarith only [hdisc, hB2, hAC, hA_pos]
          have hA_lt2x : A < 2 * x := by
            have : A ^ 2 < (2 * x) ^ 2 := by nlinarith only [h3A2, hx_gt]
            nlinarith only [this, hA_pos, hx_pos]
          have h4AC : 4 * A * C < 4 * x ^ 2 + A ^ 2 := by nlinarith only [hdisc, hB2, hx_gt]
          have hC_lt2x : C < 2 * x := by
            nlinarith only [h4AC, hxA, hA_lt2x, hx_pos, hA_pos]
          exact holzer_even_Q_contradiction hx_pos hxyz hmin
            (Int.dvd_of_emod_eq_zero hQ2) hC_pos hC_lt2x hC_eq
        · let σ : ℤ := if 0 ≤ B then -1 else 1
          have hσ2 : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
          have hσB : σ * B = -|B| := by
            dsimp only [σ]
            split_ifs with hB0
            · rw [abs_of_nonneg hB0]; ring
            · rw [abs_of_neg (lt_of_not_ge hB0)]; ring
          let P₃ := holzerP P₀ Q₀ (s₁ + σ * s₂) (t₁ + σ * t₂)
          have hP₃_lin : P₃.1 = P₁.1 + σ * P₂.1 ∧ P₃.2.1 = P₁.2.1 + σ * P₂.2.1 ∧
              P₃.2.2 = P₁.2.2 + σ * P₂.2.2 := by
            dsimp only [P₃, P₁, P₂, holzerP]
            refine ⟨by ring, by ring, by ring⟩
          have hQ3 : 2 ∣ holzerQ d b c P₃ := by
            have hq_exp : holzerQ d b c P₃ = holzerQ d b c P₁ + σ ^ 2 * holzerQ d b c P₂ +
                2 * (σ * (d * P₁.1 * P₂.1 - b * P₁.2.1 * P₂.2.1 - c * P₁.2.2 * P₂.2.2)) := by
              dsimp only [holzerQ]
              rw [hP₃_lin.1, hP₃_lin.2.1, hP₃_lin.2.2]
              ring
            rw [hq_exp, hσ2, one_mul]
            refine dvd_add ?_ (dvd_mul_right 2 _)
            omega
          have hw3 : holzerT x y z P₃ = (w₁.1 + σ * w₂.1, w₁.2 + σ * w₂.2) := by
            dsimp only [P₃, w₁, w₂, P₁, P₂]
            rw [hTP, hTP, hTP]
            ext <;> dsimp only <;> ring
          have hM3_eq : b * (holzerT x y z P₃).1 ^ 2 + c * (holzerT x y z P₃).2 ^ 2 =
              x * (A - |B| + C) := by
            rw [hw3]
            calc
              b * (w₁.1 + σ * w₂.1) ^ 2 + c * (w₁.2 + σ * w₂.2) ^ 2
                = (b * w₁.1 ^ 2 + c * w₁.2 ^ 2) +
                    σ * (2 * (b * w₁.1 * w₂.1 + c * w₁.2 * w₂.2)) +
                    σ ^ 2 * (b * w₂.1 ^ 2 + c * w₂.2 ^ 2) := by ring
              _ = x * A + σ * (x * B) + 1 * (x * C) := by rw [hA_eq, hB_eq, hC_eq, hσ2]
              _ = x * (A + (σ * B) + C) := by ring
              _ = x * (A - |B| + C) := by rw [hσB]; ring
          have hM3_pos : 0 < A - |B| + C := by linarith [abs_le.mp hkB, hC_pos]
          have hB_gt : 2 * (A - x) < |B| := by
            have hB2_gt : 4 * (A ^ 2 - x ^ 2) < B ^ 2 := by
              nlinarith only [hdisc, hx_gt, hAC, hA_pos]
            have hAx2_le : 4 * (A - x) ^ 2 ≤ 4 * (A ^ 2 - x ^ 2) := by
              have : 0 ≤ 8 * x * (A - x) := by nlinarith only [hx_pos, hxA]
              linarith
            have hsq_lt : (2 * (A - x)) ^ 2 < |B| ^ 2 := by
              rw [sq_abs]
              linarith
            nlinarith only [hsq_lt, abs_nonneg B, hxA]
          have h2AB : 0 ≤ 2 * A - |B| ∧ 2 * A - |B| < 2 * x :=
            ⟨by linarith [abs_le.mp hkB], by linarith⟩
          have hsq_2AB : (2 * A - |B|) ^ 2 < 4 * x ^ 2 := by nlinarith only [h2AB, hx_pos]
          have h4AM3 : 4 * A * (A - |B| + C) < 8 * A * x := by
            have hid : 4 * A * (A - |B| + C) = (2 * A - |B|) ^ 2 + 4 * b * c := by
              calc
                4 * A * (A - |B| + C) = 4 * A ^ 2 - 4 * A * |B| + 4 * A * C := by ring
                _ = (2 * A - |B|) ^ 2 - |B| ^ 2 + 4 * A * C := by ring
                _ = (2 * A - |B|) ^ 2 - B ^ 2 + 4 * A * C := by rw [sq_abs]
                _ = (2 * A - |B|) ^ 2 + 4 * b * c := by linear_combination -hdisc
            nlinarith only [hid, hsq_2AB, hx_gt, hxA, hx_pos]
          have hM3_lt2x : A - |B| + C < 2 * x := by nlinarith only [h4AM3, hA_pos]
          exact holzer_even_Q_contradiction hx_pos hxyz hmin hQ3 hM3_pos hM3_lt2x hM3_eq

/-- **Holzer's theorem** (Mordell, *Diophantine Equations*, Ch. 7, Theorem 5): if $b > 0$, $c > 0$,
and $a X^2 + b Y^2 + c Z^2 = 0$ admits a nontrivial integer solution, then it admits a nontrivial
integer solution $(X_0, Y_0, Z_0)$ satisfying `Int.mordellConicBounded a b c X₀ Y₀ Z₀`
($X_0^2 \le b c$, $Y_0^2 \le |a| c$, $Z_0^2 \le |a| b$). -/
theorem mordell_conic_bounded {a b c : ℤ} (hb : 0 < b) (hc : 0 < c)
    (hsol : ∃ X Y Z : ℤ,
      (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ a * X ^ 2 + b * Y ^ 2 + c * Z ^ 2 = 0) :
    ∃ X₀ Y₀ Z₀ : ℤ, (X₀ ≠ 0 ∨ Y₀ ≠ 0 ∨ Z₀ ≠ 0) ∧
      a * X₀ ^ 2 + b * Y₀ ^ 2 + c * Z₀ ^ 2 = 0 ∧
      mordellConicBounded a b c X₀ Y₀ Z₀ := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hd : 0 < -a := by omega
    have hsol' : ∃ X Y Z : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ (-a) * X ^ 2 = b * Y ^ 2 + c * Z ^ 2 := by
      rcases hsol with ⟨X, Y, Z, hne, h⟩
      exact ⟨X, Y, Z, hne, by linarith⟩
    obtain ⟨X₀, Y₀, Z₀, hne, hsq, hX2⟩ := holzer_pos_x_bound hd hb hc hsol'
    have hY2 : Y₀ ^ 2 ≤ |a| * c := by
      rw [abs_of_neg ha]
      have h1 : b * Y₀ ^ 2 ≤ (-a) * (b * c) := by nlinarith [hc, sq_nonneg Z₀]
      nlinarith [hb, h1]
    have hZ2 : Z₀ ^ 2 ≤ |a| * b := by
      rw [abs_of_neg ha]
      have h1 : c * Z₀ ^ 2 ≤ (-a) * (b * c) := by nlinarith [hb, sq_nonneg Y₀]
      nlinarith [hc, h1]
    refine ⟨X₀, Y₀, Z₀, hne, by linarith, ?_⟩
    rw [mordellConicBounded_iff]
    exact ⟨hX2, hY2, hZ2⟩
  · refine ⟨1, 0, 0, Or.inl one_ne_zero, by norm_num, ?_⟩
    rw [mordellConicBounded_iff]
    refine ⟨by nlinarith [hb, hc], by norm_num, by norm_num⟩
  · exfalso
    rcases hsol with ⟨X, Y, Z, hne, h⟩
    have hX : X = 0 := by nlinarith [ha, hb, hc, sq_nonneg X, sq_nonneg Y, sq_nonneg Z]
    have hY : Y = 0 := by nlinarith [ha, hb, hc, sq_nonneg X, sq_nonneg Y, sq_nonneg Z]
    have hZ : Z = 0 := by nlinarith [ha, hb, hc, sq_nonneg X, sq_nonneg Y, sq_nonneg Z]
    exact hne.elim (· hX) (·.elim (· hY) (· hZ))

/-- Finite-box equivalence for Holzer's theorem: when $b, c > 0$, $a X^2 + b Y^2 + c Z^2 = 0$
admits a nontrivial integer solution if and only if it admits a nontrivial integer solution inside
the finite box $[-\lfloor\sqrt{bc}\rfloor, \lfloor\sqrt{bc}\rfloor] \times
[-\lfloor\sqrt{|a|c}\rfloor, \lfloor\sqrt{|a|c}\rfloor] \times
[-\lfloor\sqrt{|a|b}\rfloor, \lfloor\sqrt{|a|b}\rfloor]$. -/
theorem mordell_conic_bounded_iff_box {a b c : ℤ} (hb : 0 < b) (hc : 0 < c) :
    (∃ X Y Z : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ a * X ^ 2 + b * Y ^ 2 + c * Z ^ 2 = 0) ↔
      ∃ X₀ ∈ Finset.Icc (-(b * c).sqrt) (b * c).sqrt,
        ∃ Y₀ ∈ Finset.Icc (-(|a| * c).sqrt) (|a| * c).sqrt,
          ∃ Z₀ ∈ Finset.Icc (-(|a| * b).sqrt) (|a| * b).sqrt,
            (X₀ ≠ 0 ∨ Y₀ ≠ 0 ∨ Z₀ ≠ 0) ∧ a * X₀ ^ 2 + b * Y₀ ^ 2 + c * Z₀ ^ 2 = 0 := by
  constructor
  · intro hsol
    obtain ⟨X₀, Y₀, Z₀, hne, hsq, hbd⟩ := mordell_conic_bounded hb hc hsol
    rw [mordellConicBounded_iff] at hbd
    have hX : X₀ ∈ Finset.Icc (-(b * c).sqrt) (b * c).sqrt := by
      rw [Finset.mem_Icc, ← abs_le, int_abs_le_sqrt_iff_sq_le (mul_nonneg hb.le hc.le)]
      exact hbd.1
    have hY : Y₀ ∈ Finset.Icc (-(|a| * c).sqrt) (|a| * c).sqrt := by
      rw [Finset.mem_Icc, ← abs_le, int_abs_le_sqrt_iff_sq_le (mul_nonneg (abs_nonneg a) hc.le)]
      exact hbd.2.1
    have hZ : Z₀ ∈ Finset.Icc (-(|a| * b).sqrt) (|a| * b).sqrt := by
      rw [Finset.mem_Icc, ← abs_le, int_abs_le_sqrt_iff_sq_le (mul_nonneg (abs_nonneg a) hb.le)]
      exact hbd.2.2
    exact ⟨X₀, hX, Y₀, hY, Z₀, hZ, hne, hsq⟩
  · rintro ⟨X₀, _, Y₀, _, Z₀, _, hne, hsq⟩
    exact ⟨X₀, Y₀, Z₀, hne, hsq⟩

/-- Finite-box decision helper checking whether $a X^2 + b Y^2 + c Z^2 = 0$ admits a nontrivial
integer solution inside Mordell's search box $|X| \le \lfloor\sqrt{bc}\rfloor$,
$|Y| \le \lfloor\sqrt{|a|c}\rfloor$, $|Z| \le \lfloor\sqrt{|a|b}\rfloor$. -/
@[expose] def hasNontrivialConicBox (a b c : ℤ) : Bool :=
  decide (∃ X₀ ∈ Finset.Icc (-(b * c).sqrt) (b * c).sqrt,
    ∃ Y₀ ∈ Finset.Icc (-(|a| * c).sqrt) (|a| * c).sqrt,
      ∃ Z₀ ∈ Finset.Icc (-(|a| * b).sqrt) (|a| * b).sqrt,
        (X₀ ≠ 0 ∨ Y₀ ≠ 0 ∨ Z₀ ≠ 0) ∧ a * X₀ ^ 2 + b * Y₀ ^ 2 + c * Z₀ ^ 2 = 0)

/-- Defining formula for `Int.hasNontrivialConicBox`. -/
theorem hasNontrivialConicBox_def :
    hasNontrivialConicBox = fun a b c ↦
      decide (∃ X₀ ∈ Finset.Icc (-(b * c).sqrt) (b * c).sqrt,
        ∃ Y₀ ∈ Finset.Icc (-(|a| * c).sqrt) (|a| * c).sqrt,
          ∃ Z₀ ∈ Finset.Icc (-(|a| * b).sqrt) (|a| * b).sqrt,
            (X₀ ≠ 0 ∨ Y₀ ≠ 0 ∨ Z₀ ≠ 0) ∧ a * X₀ ^ 2 + b * Y₀ ^ 2 + c * Z₀ ^ 2 = 0) :=
  rfl

/-- Unfolding characterization of `Int.hasNontrivialConicBox`. -/
theorem hasNontrivialConicBox_apply (a b c : ℤ) :
    hasNontrivialConicBox a b c =
      decide (∃ X₀ ∈ Finset.Icc (-(b * c).sqrt) (b * c).sqrt,
        ∃ Y₀ ∈ Finset.Icc (-(|a| * c).sqrt) (|a| * c).sqrt,
          ∃ Z₀ ∈ Finset.Icc (-(|a| * b).sqrt) (|a| * b).sqrt,
            (X₀ ≠ 0 ∨ Y₀ ≠ 0 ∨ Z₀ ≠ 0) ∧ a * X₀ ^ 2 + b * Y₀ ^ 2 + c * Z₀ ^ 2 = 0) :=
  rfl

/-- Finite-step decision procedure for nontrivial integer solvability of any diagonal ternary
conic $a X^2 + b Y^2 + c Z^2 = 0$ ($a, b, c \in \mathbb{Z}$). -/
@[expose] def hasNontrivialConicSol (a b c : ℤ) : Bool :=
  if a = 0 ∨ b = 0 ∨ c = 0 then true
  else if 0 < b ∧ 0 < c then hasNontrivialConicBox a b c
  else if b < 0 ∧ c < 0 then hasNontrivialConicBox (-a) (-b) (-c)
  else if 0 < a ∧ 0 < c then hasNontrivialConicBox b a c
  else if a < 0 ∧ c < 0 then hasNontrivialConicBox (-b) (-a) (-c)
  else if 0 < a ∧ 0 < b then hasNontrivialConicBox c a b
  else hasNontrivialConicBox (-c) (-a) (-b)

/-- Defining formula for `Int.hasNontrivialConicSol`. -/
theorem hasNontrivialConicSol_def :
    hasNontrivialConicSol = fun a b c ↦
      if a = 0 ∨ b = 0 ∨ c = 0 then true
      else if 0 < b ∧ 0 < c then hasNontrivialConicBox a b c
      else if b < 0 ∧ c < 0 then hasNontrivialConicBox (-a) (-b) (-c)
      else if 0 < a ∧ 0 < c then hasNontrivialConicBox b a c
      else if a < 0 ∧ c < 0 then hasNontrivialConicBox (-b) (-a) (-c)
      else if 0 < a ∧ 0 < b then hasNontrivialConicBox c a b
      else hasNontrivialConicBox (-c) (-a) (-b) :=
  rfl

/-- Unfolding characterization of `Int.hasNontrivialConicSol`. -/
theorem hasNontrivialConicSol_apply (a b c : ℤ) :
    hasNontrivialConicSol a b c =
      if a = 0 ∨ b = 0 ∨ c = 0 then true
      else if 0 < b ∧ 0 < c then hasNontrivialConicBox a b c
      else if b < 0 ∧ c < 0 then hasNontrivialConicBox (-a) (-b) (-c)
      else if 0 < a ∧ 0 < c then hasNontrivialConicBox b a c
      else if a < 0 ∧ c < 0 then hasNontrivialConicBox (-b) (-a) (-c)
      else if 0 < a ∧ 0 < b then hasNontrivialConicBox c a b
      else hasNontrivialConicBox (-c) (-a) (-b) :=
  rfl

/-- Soundness and completeness of the finite-step decision procedure `Int.hasNontrivialConicSol`
for all $a, b, c \in \mathbb{Z}$. -/
theorem hasNontrivialConicSol_eq_true_iff (a b c : ℤ) :
    hasNontrivialConicSol a b c = true ↔
      ∃ X Y Z : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ a * X ^ 2 + b * Y ^ 2 + c * Z ^ 2 = 0 := by
  have hneg_iff : ∀ u v w : ℤ,
      (∃ X Y Z : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ u * X ^ 2 + v * Y ^ 2 + w * Z ^ 2 = 0) ↔
        (∃ X Y Z : ℤ,
          (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ (-u) * X ^ 2 + (-v) * Y ^ 2 + (-w) * Z ^ 2 = 0) :=
    fun u v w ↦ ⟨fun ⟨X, Y, Z, hne, h⟩ ↦ ⟨X, Y, Z, hne, by linarith⟩,
      fun ⟨X, Y, Z, hne, h⟩ ↦ ⟨X, Y, Z, hne, by linarith⟩⟩
  have hswap12 : ∀ u v w : ℤ,
      (∃ X Y Z : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ u * X ^ 2 + v * Y ^ 2 + w * Z ^ 2 = 0) ↔
        (∃ X Y Z : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ v * X ^ 2 + u * Y ^ 2 + w * Z ^ 2 = 0) :=
    fun u v w ↦ ⟨fun ⟨X, Y, Z, hne, h⟩ ↦ ⟨Y, X, Z, by tauto, by linarith⟩,
      fun ⟨X, Y, Z, hne, h⟩ ↦ ⟨Y, X, Z, by tauto, by linarith⟩⟩
  have hswap13 : ∀ u v w : ℤ,
      (∃ X Y Z : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ u * X ^ 2 + v * Y ^ 2 + w * Z ^ 2 = 0) ↔
        (∃ X Y Z : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ w * X ^ 2 + u * Y ^ 2 + v * Z ^ 2 = 0) :=
    fun u v w ↦ ⟨fun ⟨X, Y, Z, hne, h⟩ ↦ ⟨Z, X, Y, by tauto, by linarith⟩,
      fun ⟨X, Y, Z, hne, h⟩ ↦ ⟨Y, Z, X, by tauto, by linarith⟩⟩
  rw [hasNontrivialConicSol_apply]
  split_ifs with hz hbc_pos hbc_neg hac_pos hac_neg hab_pos
  · constructor
    · intro _
      rcases hz with rfl | rfl | rfl
      · exact ⟨1, 0, 0, Or.inl one_ne_zero, by ring⟩
      · exact ⟨0, 1, 0, Or.inr (Or.inl one_ne_zero), by ring⟩
      · exact ⟨0, 0, 1, Or.inr (Or.inr one_ne_zero), by ring⟩
    · intro _; rfl
  · rw [hasNontrivialConicBox_apply, decide_eq_true_iff,
      ← mordell_conic_bounded_iff_box hbc_pos.1 hbc_pos.2]
  · rw [hasNontrivialConicBox_apply, decide_eq_true_iff,
      ← mordell_conic_bounded_iff_box (neg_pos.mpr hbc_neg.1) (neg_pos.mpr hbc_neg.2),
      ← hneg_iff a b c]
  · rw [hasNontrivialConicBox_apply, decide_eq_true_iff,
      ← mordell_conic_bounded_iff_box hac_pos.1 hac_pos.2, ← hswap12 a b c]
  · rw [hasNontrivialConicBox_apply, decide_eq_true_iff,
      ← mordell_conic_bounded_iff_box (neg_pos.mpr hac_neg.1) (neg_pos.mpr hac_neg.2),
      ← hneg_iff b a c, ← hswap12 a b c]
  · rw [hasNontrivialConicBox_apply, decide_eq_true_iff,
      ← mordell_conic_bounded_iff_box hab_pos.1 hab_pos.2, ← hswap13 a b c]
  · push Not at hz hbc_pos hbc_neg hac_pos hac_neg hab_pos
    have ha_ne : a ≠ 0 := hz.1
    have hb_ne : b ≠ 0 := hz.2.1
    have hc_ne : c ≠ 0 := hz.2.2
    have hab_neg : a < 0 ∧ b < 0 := by
      rcases lt_or_gt_of_ne ha_ne with ha | ha <;>
      rcases lt_or_gt_of_ne hb_ne with hb | hb <;>
      rcases lt_or_gt_of_ne hc_ne with hc | hc <;> omega
    rw [hasNontrivialConicBox_apply, decide_eq_true_iff,
      ← mordell_conic_bounded_iff_box (neg_pos.mpr hab_neg.1) (neg_pos.mpr hab_neg.2),
      ← hneg_iff c a b, ← hswap13 a b c]

private lemma exists_ne_zero_weightedSumSquares_eq_zero_iff (a b c : ℤ) :
    (∃ v : Fin 3 → ℤ, v ≠ 0 ∧ QuadraticMap.weightedSumSquares ℤ ![a, b, c] v = 0) ↔
      ∃ X Y Z : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ a * X ^ 2 + b * Y ^ 2 + c * Z ^ 2 = 0 := by
  constructor
  · rintro ⟨v, hv, hq⟩
    rw [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three] at hq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul] at hq
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hv
      ext i
      fin_cases i
      · exact h0.1
      · exact h0.2.1
      · exact h0.2.2
    exact ⟨v 0, v 1, v 2, hne, by linear_combination hq⟩
  · rintro ⟨X, Y, Z, hne, hq⟩
    refine ⟨![X, Y, Z], ?_, ?_⟩
    · intro h0
      rcases hne with hX | hY | hZ
      · exact hX (congr_fun h0 0)
      · exact hY (congr_fun h0 1)
      · exact hZ (congr_fun h0 2)
    · rw [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]
      linear_combination hq

/-- Holzer's theorem in terms of `QuadraticMap.weightedSumSquares`: if $b, c > 0$ and the diagonal
ternary quadratic form $\langle a, b, c \rangle$ is isotropic over $\mathbb{Z}$, then it admits
a nonzero isotropic vector $v \in \mathbb{Z}^3$ satisfying
`Int.mordellConicBounded a b c (v 0) (v 1) (v 2)`. -/
theorem mordell_conic_bounded_weightedSumSquares {a b c : ℤ} (hb : 0 < b) (hc : 0 < c)
    (hiso : ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ QuadraticMap.weightedSumSquares ℤ ![a, b, c] v = 0) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ QuadraticMap.weightedSumSquares ℤ ![a, b, c] v = 0 ∧
      mordellConicBounded a b c (v 0) (v 1) (v 2) := by
  obtain ⟨X₀, Y₀, Z₀, hne, hq, hbd⟩ :=
    mordell_conic_bounded hb hc ((exists_ne_zero_weightedSumSquares_eq_zero_iff a b c).mp hiso)
  refine ⟨![X₀, Y₀, Z₀], ?_, ?_, hbd⟩
  · intro h0
    rcases hne with hX | hY | hZ
    · exact hX (congr_fun h0 0)
    · exact hY (congr_fun h0 1)
    · exact hZ (congr_fun h0 2)
  · rw [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]
    linear_combination hq

/-- Soundness and completeness of `Int.hasNontrivialConicSol` for isotropy of the diagonal ternary
quadratic form $\langle a, b, c \rangle$ over $\mathbb{Z}$. -/
theorem hasNontrivialConicSol_eq_true_iff_weightedSumSquares (a b c : ℤ) :
    hasNontrivialConicSol a b c = true ↔
      ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ QuadraticMap.weightedSumSquares ℤ ![a, b, c] v = 0 := by
  rw [hasNontrivialConicSol_eq_true_iff, exists_ne_zero_weightedSumSquares_eq_zero_iff]

end Int
