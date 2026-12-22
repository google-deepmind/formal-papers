module

public import PaperLib.FieldTheory.Finite.CrookedFunction
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Gold Family of Quadratic Crooked Functions

This module develops the Gold family of monomial functions $g_t(x) = x^{2^t + 1}$ over finite
fields of characteristic $2$ and establishes their quadratic crookedness when the extension degree
$[F : \mathbb{F}_2]$ is odd and coprime to $t$:

1. **Gold monomials and $\mathbb{F}_2$-bilinearity (`FiniteField.goldFunction`,
   `FiniteField.isBilinearCrookedBilin_goldFunction`)**:
   definition of $g_t(x) = x^{2^t + 1}$ for $t \in \mathbb{N}$ over any field $F$, and proof that
   in characteristic $2$ its associated bivariate map
   $B_{g_t}(x, y) = x^{2^t} y + x y^{2^t}$ is additive in each argument.
2. **Crookedness of the Gold family (`FiniteField.isCrooked_goldFunction`,
   `FiniteField.isQuadraticCrooked_goldFunction`)**:
   over a finite field $F$ of characteristic $2$ whose extension degree $n = [F : \mathbb{F}_2]$ is
   odd, if $\gcd(t, n) = 1$, then $g_t$ is both almost perfect nonlinear and bijective, and hence
   quadratic crooked by
   `FiniteField.isCrooked_of_isAPN_of_bijective_of_isBilinearCrookedBilin`.
3. **Concrete witnesses and sharpness counterexample
   (`FiniteField.isQuadraticCrooked_goldFunction_galoisField_three`,
   `FiniteField.isQuadraticCrooked_goldFunction_galoisField_five`,
   `FiniteField.not_isCrooked_goldFunction_zero_galoisField_three`)**:
   the cube map $x \mapsto x^3$ ($t = 1$) on $\mathbb{F}_8$ and $\mathbb{F}_{32}$ is quadratic
   crooked, whereas $x \mapsto x^2$ ($t = 0$, failing $\gcd(t, 3) = 1$) on $\mathbb{F}_8$ is not
   crooked.

## Main declarations

* `FiniteField.goldFunction`, `FiniteField.goldFunction_def`, `FiniteField.goldFunction_apply`:
  the Gold monomial $x \mapsto x^{2^t + 1}$.
* `FiniteField.isBilinearCrookedBilin_goldFunction`, `FiniteField.isCrooked_goldFunction`,
  `FiniteField.isQuadraticCrooked_goldFunction`: bilinearity of $B_{g_t}$ and quadratic crookedness
  of the Gold family when $[F : \mathbb{F}_2]$ is odd and $\gcd(t, [F : \mathbb{F}_2]) = 1$.
* `FiniteField.isQuadraticCrooked_goldFunction_galoisField_three`,
  `FiniteField.isQuadraticCrooked_goldFunction_galoisField_five`,
  `FiniteField.not_isCrooked_goldFunction_zero_galoisField_three`: positive witnesses on
  $\mathbb{F}_8$ and $\mathbb{F}_{32}$ and sharpness counterexample for $\gcd(t, n) = 1$.

## References

* Philipp Heering, Vladislav Taranchuk, *Line-parallelisms of PG$(n, 2)$ from Preparata-like
  codes*, arXiv:2508.19901 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped CharTwo

namespace FiniteField

/-! ### Private Arithmetic and Power Helpers -/

private lemma two_eq_zero' (R : Type*) [NonAssocSemiring R] [CharP R 2] : (2 : R) = 0 :=
  CharTwo.two_eq_zero

private lemma add_pow_two_pow {R : Type*} [CommSemiring R] [CharP R 2] (x y : R) (t : ℕ) :
    (x + y) ^ 2 ^ t = x ^ 2 ^ t + y ^ 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, pow_mul, ih, CharTwo.add_sq, ← pow_mul, ← pow_mul]

private lemma natCard_eq_two_pow_finrank (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] : Nat.card V = 2 ^ Module.finrank (ZMod 2) V := by
  have : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

private lemma pow_two_pow_mul {R : Type*} [CommMonoid R] (u : R) (m k : ℕ)
    (hu : u ^ 2 ^ m = u) : u ^ 2 ^ (k * m) = u := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, pow_add, pow_mul, ih, hu]

/-! ### 1. Gold Monomials and Associated Bivariate Bilinearity -/

section GoldDefinition

variable {F : Type*} [Field F]

/-- The Gold monomial function $x \mapsto x^{2^t + 1}$ on $F$ for a natural number parameter $t$. -/
def goldFunction (t : ℕ) (x : F) : F := x ^ (2 ^ t + 1)

/-- Definitional unfolding of `FiniteField.goldFunction`. -/
theorem goldFunction_def (t : ℕ) (x : F) : goldFunction t x = x ^ (2 ^ t + 1) := rfl

/-- Evaluation of `FiniteField.goldFunction t x` as `x ^ (2 ^ t + 1)`. -/
@[simp]
theorem goldFunction_apply (t : ℕ) (x : F) : goldFunction t x = x ^ (2 ^ t + 1) := rfl

private lemma crookedBilin_goldFunction [CharP F 2] (t : ℕ) (x y : F) :
    crookedBilin (goldFunction t) x y = x ^ 2 ^ t * y + x * y ^ 2 ^ t := by
  rw [crookedBilin_apply, goldFunction_apply, goldFunction_apply, goldFunction_apply, pow_succ,
    pow_succ, pow_succ, add_pow_two_pow]
  linear_combination (x ^ 2 ^ t * x + y ^ 2 ^ t * y) * two_eq_zero' F

/-- For every $t \in \mathbb{N}$ over a field $F$ of characteristic $2$, the associated bivariate
map of the Gold function $x \mapsto x^{2^t + 1}$ is bilinear over $\mathbb{F}_2$. -/
theorem isBilinearCrookedBilin_goldFunction [CharP F 2] (t : ℕ) :
    IsBilinearCrookedBilin (goldFunction (F := F) t) := by
  intro x y z
  simp only [crookedBilin_goldFunction, add_pow_two_pow]
  ring

end GoldDefinition

/-! ### 2. Quadratic Crookedness of the Gold Family -/

section GoldCrooked

variable {F : Type*} [Field F] [Module (ZMod 2) F] [Finite F] [CharP F 2]

omit [Module (ZMod 2) F] [CharP F 2] in
private lemma eq_zero_or_one_of_pow_two_pow_eq_self {t n : ℕ}
    (hn_card : Nat.card F = 2 ^ n) (hn_pos : 0 < n) (ht : Nat.Coprime t n)
    {u : F} (hu : u ^ 2 ^ t = u) : u = 0 ∨ u = 1 := by
  have hun : u ^ 2 ^ n = u := by
    let _ := Fintype.ofFinite F
    rw [← hn_card, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have hu2 : u ^ 2 = u := by
    rcases eq_or_ne n 1 with rfl | hn1
    · simpa using hun
    · have : NeZero n := ⟨hn_pos.ne'⟩
      let u_inv : ZMod n := ↑((ZMod.unitOfCoprime t ht)⁻¹)
      let r : ℕ := u_inv.val
      have hrt_mod : (r * t) % n = 1 := by
        have hz : ((r * t : ℕ) : ZMod n) = (1 : ℕ) := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val u_inv, Nat.cast_one]
          exact Units.inv_mul (ZMod.unitOfCoprime t ht)
        have hmeq : Nat.ModEq n (r * t) 1 := (ZMod.natCast_eq_natCast_iff (r * t) 1 n).mp hz
        change (r * t) % n = 1 % n at hmeq
        rwa [Nat.mod_eq_of_lt (by omega : 1 < n)] at hmeq
      have hrt_eq : r * t = (r * t / n) * n + 1 := by
        have hdiv := Nat.div_add_mod (r * t) n
        rw [hrt_mod, mul_comm n] at hdiv
        exact hdiv.symm
      have h1 : u ^ 2 ^ (r * t) = u := pow_two_pow_mul u t r hu
      have h2 : u ^ 2 ^ ((r * t / n) * n + 1) = u ^ 2 := by
        rw [pow_add, pow_one, pow_mul, pow_two_pow_mul u n (r * t / n) hun]
      rw [hrt_eq, h2] at h1
      exact h1
  have hmul : u * (u - 1) = 0 := by rw [mul_sub, mul_one, ← sq, hu2, sub_self]
  rcases mul_eq_zero.mp hmul with rfl | h1
  · exact Or.inl rfl
  · exact Or.inr (sub_eq_zero.mp h1)

private lemma isAPN_goldFunction {t : ℕ} (ht : Nat.Coprime t (Module.finrank (ZMod 2) F)) :
    IsAPN (goldFunction (F := F) t) := by
  set n := Module.finrank (ZMod 2) F
  have hn_pos : 0 < n := Module.finrank_pos (R := ZMod 2) (M := F)
  have hn_card : Nat.card F = 2 ^ n := natCard_eq_two_pow_finrank F
  rw [isAPN_iff_forall_ne]
  intro a ha x y hxy
  have hcb_diff : ∀ w : F,
      goldFunction t (w + a) + goldFunction t w =
        crookedBilin (goldFunction t) a w + goldFunction t a := fun w ↦ by
    rw [crookedBilin_apply, add_comm a w]
    linear_combination -goldFunction t a * two_eq_zero' F
  have hcb0 : crookedBilin (goldFunction t) a (x + y) = 0 := by
    have hadd := (isBilinearCrookedBilin_goldFunction (F := F) t).add_right a x y
    rw [hcb_diff x, hcb_diff y] at hxy
    linear_combination hadd + hxy + crookedBilin (goldFunction t) a y * two_eq_zero' F
  set u : F := (x + y) * a⁻¹
  have hxy_au : x + y = a * u := by
    dsimp [u]
    rw [mul_comm a, mul_assoc, inv_mul_cancel₀ ha, mul_one]
  rw [hxy_au, crookedBilin_goldFunction, mul_pow] at hcb0
  have hmul : (a ^ 2 ^ t * a) * (u ^ 2 ^ t + u) = 0 := by linear_combination hcb0
  have ha_pow : a ^ 2 ^ t * a ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) ha
  have hu : u ^ 2 ^ t = u := CharTwo.add_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha_pow)
  rcases eq_zero_or_one_of_pow_two_pow_eq_self hn_card hn_pos ht hu with hu0 | hu1
  · rw [hu0, mul_zero] at hxy_au
    exact Or.inl (CharTwo.add_eq_zero.mp hxy_au).symm
  · rw [hu1, mul_one] at hxy_au
    exact Or.inr (by linear_combination hxy_au - x * two_eq_zero' F)

private lemma bijective_goldFunction (t : ℕ) (hn : Odd (Module.finrank (ZMod 2) F)) :
    Function.Bijective (goldFunction (F := F) t) := by
  set n := Module.finrank (ZMod 2) F
  have hn_card : Nat.card F = 2 ^ n := natCard_eq_two_pow_finrank F
  refine Finite.injective_iff_bijective.mp fun x y hxy ↦ ?_
  rw [goldFunction_apply, goldFunction_apply] at hxy
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [zero_pow (Nat.succ_ne_zero _)] at hxy
    exact eq_zero_of_pow_eq_zero hxy
  · set v : F := x * y⁻¹
    have hv_pow : v ^ (2 ^ t + 1) = 1 := by
      dsimp [v]
      rw [mul_pow, inv_pow, hxy, mul_inv_cancel₀ (pow_ne_zero _ hy0)]
    have hv_mul : v ^ 2 ^ t * v = 1 := by rwa [← pow_succ]
    have hv0 : v ≠ 0 := right_ne_zero_of_mul_eq_one hv_mul
    have hv_t : v ^ 2 ^ t = v⁻¹ := eq_inv_of_mul_eq_one_left hv_mul
    have hv_2t : v ^ 2 ^ (2 * t) = v := by
      rw [two_mul, pow_add, pow_mul, hv_t, inv_pow, hv_t, inv_inv]
    obtain ⟨m, hm⟩ := hn
    have hv_nt1 : v ^ 2 ^ (n * t) = v⁻¹ := by
      have hnt : n * t = m * (2 * t) + t := by rw [hm]; ring
      rw [hnt, pow_add, pow_mul, pow_two_pow_mul v (2 * t) m hv_2t, hv_t]
    have hvn : v ^ 2 ^ n = v := by
      let _ := Fintype.ofFinite F
      rw [← hn_card, Nat.card_eq_fintype_card, FiniteField.pow_card]
    have hv_nt2 : v ^ 2 ^ (n * t) = v := by
      rw [mul_comm n t]
      exact pow_two_pow_mul v n t hvn
    have hv_inv : v = v⁻¹ := hv_nt2.symm.trans hv_nt1
    have hv_sq : v ^ 2 = 1 := by
      rw [sq]
      nth_rw 2 [hv_inv]
      exact mul_inv_cancel₀ hv0
    have hv1_sq : (v + 1) ^ 2 = 0 := by
      rw [CharTwo.add_sq, hv_sq, one_pow, CharTwo.add_self_eq_zero]
    have hv1 : x * y⁻¹ = 1 := CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero hv1_sq)
    exact (mul_inv_eq_one₀ hy0).mp hv1

/-- **Gold crooked functions**: over a finite field $F$ of characteristic $2$ whose degree
$n = [F : \mathbb{F}_2]$ is odd, the Gold function $x \mapsto x^{2^t + 1}$ is crooked whenever
$\gcd(t, n) = 1$. -/
theorem isCrooked_goldFunction {t : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    (ht : Nat.Coprime t (Module.finrank (ZMod 2) F)) :
    IsCrooked (goldFunction (F := F) t) :=
  isCrooked_of_isAPN_of_bijective_of_isBilinearCrookedBilin
    (isAPN_goldFunction ht) (bijective_goldFunction t hn) (isBilinearCrookedBilin_goldFunction t)

/-- For any $t \in \mathbb{N}$ coprime to the odd extension degree $[F : \mathbb{F}_2]$, the Gold
function $x \mapsto x^{2^t + 1}$ is quadratic crooked. -/
theorem isQuadraticCrooked_goldFunction {t : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    (ht : Nat.Coprime t (Module.finrank (ZMod 2) F)) :
    IsQuadraticCrooked (goldFunction (F := F) t) :=
  ⟨isCrooked_goldFunction hn ht, isBilinearCrookedBilin_goldFunction t⟩

end GoldCrooked

/-! ### 3. Concrete Intended-Domain Witnesses and Sharpness Counterexample -/

section GoldWitnesses

/-- Concrete intended-domain witness: the Gold function $x \mapsto x^3$ ($t = 1$) on
$\mathbb{F}_8 = \mathrm{GaloisField}\, 2\, 3$ is quadratic crooked. -/
theorem isQuadraticCrooked_goldFunction_galoisField_three :
    IsQuadraticCrooked (goldFunction (F := GaloisField 2 3) 1) := by
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 :=
    GaloisField.finrank 2 (by decide)
  exact isQuadraticCrooked_goldFunction (by rw [hfin]; decide) (by rw [hfin]; decide)

/-- Concrete intended-domain witness: the Gold function $x \mapsto x^3$ ($t = 1$) on
$\mathbb{F}_{32} = \mathrm{GaloisField}\, 2\, 5$ is quadratic crooked. -/
theorem isQuadraticCrooked_goldFunction_galoisField_five :
    IsQuadraticCrooked (goldFunction (F := GaloisField 2 5) 1) := by
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 5) = 5 :=
    GaloisField.finrank 2 (by decide)
  exact isQuadraticCrooked_goldFunction (by rw [hfin]; decide) (by rw [hfin]; decide)

/-- Sharpness counterexample for $\gcd(t, [F : \mathbb{F}_2]) = 1$: at $t = 0$ on
$\mathbb{F}_8 = \mathrm{GaloisField}\, 2\, 3$, the Gold function $x \mapsto x^2$ is additive and
fails to be crooked. -/
theorem not_isCrooked_goldFunction_zero_galoisField_three :
    ¬ IsCrooked (goldFunction (F := GaloisField 2 3) 0) := by
  classical
  let F := GaloisField 2 3
  let _ := Fintype.ofFinite F
  intro hf
  have hcard : Nat.card F = 8 := GaloisField.card 2 (n := 3) (by decide)
  have hlt : ({0, 1} : Finset F).card < (Finset.univ : Finset F).card := by
    have h2 : ({0, 1} : Finset F).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
    omega
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  have hquad := hf.quad_ne_zero (zero_ne_one (α := F)) (Ne.symm hz.2) (Ne.symm hz.1)
  apply hquad
  simp only [goldFunction_apply, pow_zero, Nat.reduceAdd, zero_add, CharTwo.add_sq, one_pow]
  linear_combination (1 + z ^ 2) * two_eq_zero' F

end GoldWitnesses

end FiniteField
