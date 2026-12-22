module

public import PaperLib.Combinatorics.IntegerTiling.Basic

import PaperLib.RingTheory.RootsOfUnity.VanishingSum
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Periodic Integer Tilings: Primary CRT Array Coordinates, Digit Valuations, and Fiber Polynomials

This module develops the primary Chinese Remainder Theorem coordinate system on
$\mathbb{Z}/M\mathbb{Z}$ and the cyclotomic divisibility characterization of fiber polynomials
used in the construction of standard tiling sets and the replacement characterization of condition
`(T2)`.

## Main declarations

* `ZMod.primeCofactor`: the primary cofactor $M_p = M / p^{v_p(M)}$, together with its
  factorization, divisibility, coprimality, and product-over-other-primes identities
  (`ZMod.pow_factorization_mul_primeCofactor`, `ZMod.coprime_primeCofactor_prime`,
  `ZMod.coprime_primeCofactor_pow_factorization`, `ZMod.pow_factorization_dvd_primeCofactor_of_ne`,
  `ZMod.primeCofactor_eq_prod_erase`).
* `ZMod.arrayCoordMod`, `ZMod.arrayCoord`, `ZMod.arrayCoordEquiv`: the primary CRT coordinate
  homomorphism $\mathbb{Z}/M\mathbb{Z} \to \mathbb{Z}/p^{v_p(M)}\mathbb{Z}$, its canonical
  representative $\pi_p(x) \in \{0, \dots, p^{v_p(M)} - 1\}$, unique reconstruction
  (`ZMod.sum_arrayCoord_mul_primeCofactor`, `ZMod.eq_arrayCoord_of_sum_mul_primeCofactor`), the
  additive group isomorphism
  $\mathbb{Z}/M\mathbb{Z} \simeq+ \prod_{p \mid M} \mathbb{Z}/p^{v_p(M)}\mathbb{Z}$, and grid,
  plane, and line characterizations (`ZMod.mem_grid_iff_forall_arrayCoord_modEq`,
  `ZMod.mem_plane_iff_arrayCoord_modEq`, `ZMod.mem_line_iff_forall_arrayCoord_eq`).
* `ZMod.arrayDigit`, `ZMod.mkOfDigits`, `ZMod.existsUnique_of_arrayDigit`: base-$p$ digit expansion
  $\pi_{p, j}(x)$ of $\pi_p(x)$, reconstruction from arbitrary digits, and exact prime-power
  valuation and product formulas for $\gcd(\mathrm{val}(x - x'), M)$
  (`ZMod.le_factorization_gcd_val_sub_iff`, `ZMod.factorization_gcd_val_sub_of_arrayCoord_eq`,
  `ZMod.factorization_gcd_val_sub_of_arrayCoord_ne`,
  `ZMod.factorization_gcd_val_sub_eq_factorization_arrayCoord_sub`,
  `ZMod.gcd_val_sub_eq_prod_pow_factorization`).
* `ZMod.cyclotomic_dvd_cyclotomic_prime_comp_X_pow_iff`,
  `ZMod.cyclotomic_dvd_sum_X_pow_mul_iff`, `ZMod.cyclotomic_dvd_primeCofactor_fiber_iff`: exact
  characterization of the cyclotomic divisors $\Phi_s(X)$ of the fiber polynomial
  $\Phi_p(X^{N p^{\alpha - 1}}) = \sum_{c = 0}^{p - 1} X^{c N p^{\alpha - 1}}$ in $\mathbb{Z}[X]$.
* `ZMod.arrayCoord_fifteen_zmod_eighteen`, `ZMod.arrayDigit_fifteen_zmod_eighteen`,
  `ZMod.factorization_gcd_fifteen_zmod_eighteen`,
  `ZMod.cyclotomic_dvd_fiber_poly_witness_eighteen`: concrete nontrivial witnesses on
  $\mathbb{Z}/18\mathbb{Z}$.
-/

@[expose] public section

open Polynomial

namespace ZMod

section PrimeCofactor

/-- The primary cofactor $M_p = M / p^{v_p(M)}$ obtained by removing the $p$-primary part of
$M$. -/
def primeCofactor (M p : ℕ) : ℕ :=
  M / p ^ M.factorization p

theorem primeCofactor_def (M p : ℕ) :
    primeCofactor M p = M / p ^ M.factorization p :=
  rfl

@[simp, grind =]
theorem primeCofactor_zero (p : ℕ) : primeCofactor 0 p = 0 := by
  simp [primeCofactor_def]

@[simp, grind =]
theorem primeCofactor_one (p : ℕ) : primeCofactor 1 p = 1 := by
  simp [primeCofactor_def]

/-- If $p$ is not prime, then `primeCofactor M p = M$. -/
theorem primeCofactor_of_not_prime (M : ℕ) {p : ℕ} (hp : ¬ p.Prime) :
    primeCofactor M p = M :=
  Nat.ordCompl_of_not_prime M p hp

/-- The $p$-primary factorization $p^{v_p(M)} \cdot M_p = M$. -/
theorem pow_factorization_mul_primeCofactor (M p : ℕ) :
    p ^ M.factorization p * primeCofactor M p = M :=
  Nat.ordProj_mul_ordCompl_eq_self M p

/-- Commuted $p$-primary factorization $M_p \cdot p^{v_p(M)} = M$. -/
theorem primeCofactor_mul_pow_factorization (M p : ℕ) :
    primeCofactor M p * p ^ M.factorization p = M := by
  rw [mul_comm, pow_factorization_mul_primeCofactor]

/-- The primary cofactor `primeCofactor M p` divides $M$. -/
theorem primeCofactor_dvd (M p : ℕ) : primeCofactor M p ∣ M :=
  Nat.ordCompl_dvd M p

/-- When $M \ne 0$, `primeCofactor M p` is positive. -/
theorem primeCofactor_pos (M : ℕ) [NeZero M] (p : ℕ) : 0 < primeCofactor M p :=
  Nat.ordCompl_pos p (NeZero.ne M)

/-- When $M \ne 0$ and $p$ is prime, $p$ does not divide `primeCofactor M p`. -/
theorem not_dvd_primeCofactor {M p : ℕ} [NeZero M] (hp : p.Prime) :
    ¬ p ∣ primeCofactor M p :=
  Nat.not_dvd_ordCompl hp (NeZero.ne M)

/-- When $M \ne 0$ and $p$ is prime, $M_p$ is coprime to $p$. -/
theorem coprime_primeCofactor_prime {M p : ℕ} [NeZero M] (hp : p.Prime) :
    (primeCofactor M p).Coprime p :=
  (Nat.coprime_ordCompl hp (NeZero.ne M)).symm

/-- For every $M, p \in \mathbb{N}$, the primary cofactor $M_p$ is coprime to $p^{v_p(M)}$. -/
theorem coprime_primeCofactor_pow_factorization (M p : ℕ) :
    (primeCofactor M p).Coprime (p ^ M.factorization p) := by
  by_cases hM : M = 0
  · subst hM
    simp
  · by_cases hp : p.Prime
    · have : NeZero M := ⟨hM⟩
      exact (coprime_primeCofactor_prime hp).pow_right (M.factorization p)
    · rw [Nat.factorization_eq_zero_of_not_prime M hp, pow_zero]
      exact Nat.coprime_one_right _

/-- For distinct primes $q \ne p$, the $q$-primary part $q^{v_q(M)}$ divides $M_p$. -/
theorem pow_factorization_dvd_primeCofactor_of_ne (M : ℕ) {p q : ℕ} (hqp : q ≠ p)
    (hq : q.Prime) : q ^ M.factorization q ∣ primeCofactor M p := by
  by_cases hp : p.Prime
  · refine Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.ordProj_dvd M q) fun hdiv ↦ ?_
    have hpq : p ∣ q := hp.dvd_of_dvd_pow hdiv
    rcases (Nat.dvd_prime hq).mp hpq with hp1 | rfl
    · exact hp.ne_one hp1
    · exact hqp rfl
  · rw [primeCofactor_of_not_prime M hp]
    exact Nat.ordProj_dvd M q

/-- For $M \ne 0$, the primary cofactor $M_p$ equals $\prod_{q \mid M,\, q \ne p} q^{v_q(M)}$. -/
theorem primeCofactor_eq_prod_erase (M : ℕ) [NeZero M] (p : ℕ) :
    primeCofactor M p = ∏ q ∈ M.primeFactors.erase p, q ^ M.factorization q := by
  have hM : ∏ q ∈ M.primeFactors, q ^ M.factorization q = M := by
    simpa [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self (NeZero.ne M)
  by_cases hp : p ∈ M.primeFactors
  · refine Nat.eq_of_mul_eq_mul_left (Nat.ordProj_pos M p) ?_
    rw [pow_factorization_mul_primeCofactor,
      Finset.mul_prod_erase _ (fun q ↦ q ^ M.factorization q) hp, hM]
  · have hfac0 : M.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [Finset.erase_eq_of_notMem hp, hM, primeCofactor_def, hfac0, pow_zero, Nat.div_one]

end PrimeCofactor

section ArrayCoord

variable {M : ℕ}

/-- The primary CRT coordinate homomorphism $\mathbb{Z}/M\mathbb{Z} \to^+
\mathbb{Z}/p^{v_p(M)}\mathbb{Z}$ sending $x$ to $x \cdot M_p^{-1} \bmod p^{v_p(M)}$. -/
def arrayCoordMod (M p : ℕ) : ZMod M →+ ZMod (p ^ M.factorization p) :=
  (AddMonoidHom.mulRight
    (((ZMod.unitOfCoprime (primeCofactor M p)
      (coprime_primeCofactor_pow_factorization M p))⁻¹ :
        (ZMod (p ^ M.factorization p))ˣ) : ZMod (p ^ M.factorization p))).comp
    (ZMod.castHom (Nat.ordProj_dvd M p) (ZMod (p ^ M.factorization p))).toAddMonoidHom

theorem arrayCoordMod_def (M p : ℕ) :
    arrayCoordMod M p =
      (AddMonoidHom.mulRight
        (((ZMod.unitOfCoprime (primeCofactor M p)
          (coprime_primeCofactor_pow_factorization M p))⁻¹ :
            (ZMod (p ^ M.factorization p))ˣ) : ZMod (p ^ M.factorization p))).comp
        (ZMod.castHom (Nat.ordProj_dvd M p) (ZMod (p ^ M.factorization p))).toAddMonoidHom :=
  rfl

/-- Multiplying `arrayCoordMod M p x` by $M_p$ recovers the canonical reduction of $x$ modulo
$p^{v_p(M)}$. -/
theorem arrayCoordMod_mul_primeCofactor (x : ZMod M) (p : ℕ) :
    arrayCoordMod M p x * (primeCofactor M p : ZMod (p ^ M.factorization p)) =
      ZMod.castHom (Nat.ordProj_dvd M p) (ZMod (p ^ M.factorization p)) x := by
  set u : (ZMod (p ^ M.factorization p))ˣ :=
    ZMod.unitOfCoprime (primeCofactor M p) (coprime_primeCofactor_pow_factorization M p)
  have hu :
      (u : ZMod (p ^ M.factorization p)) = (primeCofactor M p : ZMod (p ^ M.factorization p)) :=
    ZMod.coe_unitOfCoprime _ _
  rw [arrayCoordMod_def, AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass, AddMonoidHom.mulRight_apply, mul_assoc, ← hu, Units.inv_mul, mul_one]

/-- Uniqueness characterization of `arrayCoordMod M p x` via multiplication by the unit $M_p$. -/
theorem arrayCoordMod_eq_iff (x : ZMod M) (p : ℕ) (y : ZMod (p ^ M.factorization p)) :
    arrayCoordMod M p x = y ↔
      y * (primeCofactor M p : ZMod (p ^ M.factorization p)) =
        ZMod.castHom (Nat.ordProj_dvd M p) (ZMod (p ^ M.factorization p)) x := by
  refine ⟨fun h ↦ h ▸ arrayCoordMod_mul_primeCofactor x p, fun h ↦ ?_⟩
  have hu : IsUnit (primeCofactor M p : ZMod (p ^ M.factorization p)) := by
    rw [← ZMod.coe_unitOfCoprime (primeCofactor M p) (coprime_primeCofactor_pow_factorization M p)]
    exact Units.isUnit _
  exact hu.mul_right_cancel ((arrayCoordMod_mul_primeCofactor x p).trans h.symm)

/-- Evaluating `arrayCoordMod M p` at $c \cdot M_p$ reduces $c$ modulo $p^{v_p(M)}$. -/
theorem arrayCoordMod_mul_primeCofactor_self (p : ℕ) (c : ZMod M) :
    arrayCoordMod M p (c * (primeCofactor M p : ZMod M)) =
      ZMod.castHom (Nat.ordProj_dvd M p) (ZMod (p ^ M.factorization p)) c := by
  rw [arrayCoordMod_eq_iff, map_mul, map_natCast]

/-- Evaluating `arrayCoordMod M p` at `(c : ZMod M) * M_p` gives
`(c : ZMod (p ^ M.factorization p))`. -/
theorem arrayCoordMod_natCast_mul_primeCofactor_self (p c : ℕ) :
    arrayCoordMod M p ((c : ZMod M) * (primeCofactor M p : ZMod M)) =
      (c : ZMod (p ^ M.factorization p)) := by
  rw [arrayCoordMod_mul_primeCofactor_self, map_natCast]

/-- For distinct primes $q \ne p$, `arrayCoordMod M q` vanishes on multiples of $M_p$. -/
theorem arrayCoordMod_mul_primeCofactor_of_ne {p q : ℕ} (hqp : q ≠ p) (hq : q.Prime)
    (c : ZMod M) : arrayCoordMod M q (c * (primeCofactor M p : ZMod M)) = 0 := by
  rw [arrayCoordMod_eq_iff, zero_mul, map_mul, map_natCast]
  have hzero : (primeCofactor M p : ZMod (q ^ M.factorization q)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (pow_factorization_dvd_primeCofactor_of_ne M hqp hq)
  rw [hzero, mul_zero]

/-- Evaluating `arrayCoordMod M p` on a CRT linear combination $\sum_{q \mid M} c_q M_q$ extracts
$c_p \bmod p^{v_p(M)}$. -/
theorem arrayCoordMod_sum_mul_primeCofactor (c : ℕ → ℕ) {p : ℕ} (hp : p ∈ M.primeFactors) :
    arrayCoordMod M p
        (∑ q ∈ M.primeFactors, (c q : ZMod M) * (primeCofactor M q : ZMod M)) =
      (c p : ZMod (p ^ M.factorization p)) := by
  rw [map_sum, Finset.sum_eq_single p]
  · exact arrayCoordMod_natCast_mul_primeCofactor_self p (c p)
  · intro q _ hqp
    exact arrayCoordMod_mul_primeCofactor_of_ne (Ne.symm hqp) (Nat.prime_of_mem_primeFactors hp) _
  · exact fun hmem ↦ absurd hp hmem

/-- The primary CRT array coordinate $\pi_p(x) \in \{0, \dots, p^{v_p(M)} - 1\}$ of
$x \in \mathbb{Z}/M\mathbb{Z}$. -/
def arrayCoord (x : ZMod M) (p : ℕ) : ℕ :=
  (arrayCoordMod M p x).val

theorem arrayCoord_def (x : ZMod M) (p : ℕ) :
    arrayCoord x p = (arrayCoordMod M p x).val :=
  rfl

/-- Every primary array coordinate satisfies $\pi_p(x) < p^{v_p(M)}$. -/
theorem arrayCoord_lt (x : ZMod M) (p : ℕ) :
    arrayCoord x p < p ^ M.factorization p := by
  have : NeZero (p ^ M.factorization p) := ⟨(Nat.ordProj_pos M p).ne'⟩
  exact ZMod.val_lt (arrayCoordMod M p x)

@[simp, grind =]
theorem arrayCoord_zero (p : ℕ) : arrayCoord (0 : ZMod M) p = 0 := by
  simp [arrayCoord_def]

@[simp, grind =]
theorem natCast_arrayCoord (x : ZMod M) (p : ℕ) :
    (arrayCoord x p : ZMod (p ^ M.factorization p)) = arrayCoordMod M p x := by
  have : NeZero (p ^ M.factorization p) := ⟨(Nat.ordProj_pos M p).ne'⟩
  exact ZMod.natCast_zmod_val (arrayCoordMod M p x)

/-- When $p$ is not prime, `arrayCoord x p = 0`. -/
theorem arrayCoord_eq_zero_of_not_prime (x : ZMod M) {p : ℕ} (hp : ¬ p.Prime) :
    arrayCoord x p = 0 := by
  have hlt := arrayCoord_lt x p
  rw [Nat.factorization_eq_zero_of_not_prime M hp, pow_zero] at hlt
  exact Nat.lt_one_iff.mp hlt

/-- When $p \notin M.\mathrm{primeFactors}$, `arrayCoord x p = 0`. -/
theorem arrayCoord_eq_zero_of_notMem_primeFactors (x : ZMod M) {p : ℕ}
    (hp : p ∉ M.primeFactors) : arrayCoord x p = 0 := by
  have hlt := arrayCoord_lt x p
  have hfac0 : M.factorization p = 0 :=
    Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
  rw [hfac0, pow_zero] at hlt
  exact Nat.lt_one_iff.mp hlt

/-- Equality of `arrayCoord` is equivalent to equality of `arrayCoordMod`. -/
theorem arrayCoord_eq_iff_arrayCoordMod_eq (x x' : ZMod M) (p : ℕ) :
    arrayCoord x p = arrayCoord x' p ↔ arrayCoordMod M p x = arrayCoordMod M p x' := by
  have : NeZero (p ^ M.factorization p) := ⟨(Nat.ordProj_pos M p).ne'⟩
  exact (ZMod.val_injective (p ^ M.factorization p)).eq_iff

theorem arrayCoord_sub_eq_zero_iff (x x' : ZMod M) (p : ℕ) :
    arrayCoord (x - x') p = 0 ↔ arrayCoord x p = arrayCoord x' p := by
  rw [← arrayCoord_zero (M := M) p, arrayCoord_eq_iff_arrayCoordMod_eq,
    arrayCoord_eq_iff_arrayCoordMod_eq, map_zero, map_sub, sub_eq_zero]

/-- Primary congruence identity: $\pi_p(x) M_p \equiv \mathrm{val}(x) \pmod{p^{v_p(M)}}$. -/
theorem arrayCoord_mul_primeCofactor_modEq [NeZero M] (x : ZMod M) (p : ℕ) :
    arrayCoord x p * primeCofactor M p ≡ x.val [MOD p ^ M.factorization p] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, natCast_arrayCoord,
    arrayCoordMod_mul_primeCofactor, natCast_val_eq_castHom (Nat.ordProj_dvd M p)]

/-- Additivity of primary array coordinates modulo $p^{v_p(M)}$. -/
theorem arrayCoord_add_mod (x y : ZMod M) (p : ℕ) :
    arrayCoord (x + y) p ≡ arrayCoord x p + arrayCoord y p [MOD p ^ M.factorization p] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, natCast_arrayCoord, natCast_arrayCoord,
    natCast_arrayCoord, map_add]

/-- Addition formula for primary array coordinates:
$\pi_p(x + y) = (\pi_p(x) + \pi_p(y)) \bmod p^{v_p(M)}$. -/
theorem arrayCoord_add_eq_mod (x y : ZMod M) (p : ℕ) :
    arrayCoord (x + y) p = (arrayCoord x p + arrayCoord y p) % p ^ M.factorization p := by
  have hmod := arrayCoord_add_mod x y p
  rwa [Nat.ModEq, Nat.mod_eq_of_lt (arrayCoord_lt (x + y) p)] at hmod

/-- Subtraction congruence for primary array coordinates modulo $p^{v_p(M)}$. -/
theorem arrayCoord_sub_mod (x y : ZMod M) (p : ℕ) :
    arrayCoord (x - y) p + arrayCoord y p ≡ arrayCoord x p [MOD p ^ M.factorization p] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, natCast_arrayCoord, natCast_arrayCoord,
    natCast_arrayCoord, map_sub, sub_add_cancel]

private lemma prod_nat_dvd_of_coprime {s : Finset ℕ} {f : ℕ → ℕ} {n : ℕ}
    (hcop : (s : Set ℕ).Pairwise fun p q ↦ (f p).Coprime (f q))
    (hdvd : ∀ p ∈ s, f p ∣ n) : (∏ p ∈ s, f p) ∣ n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_a : (f a).Coprime (∏ p ∈ s, f p) :=
      Nat.Coprime.prod_right fun p hp ↦
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hp) (fun h ↦ ha (h ▸ hp))
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        fun p hp ↦ hdvd p (Finset.mem_insert_of_mem hp))

/-- Two elements of $\mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$) with equal primary coordinates at every
prime factor $p \mid M$ are equal. -/
theorem eq_of_forall_arrayCoordMod_eq [NeZero M] {x x' : ZMod M}
    (h : ∀ p ∈ M.primeFactors, arrayCoordMod M p x = arrayCoordMod M p x') : x = x' := by
  suffices hsub : x - x' = 0 from sub_eq_zero.mp hsub
  have hdvd_pow : ∀ p ∈ M.primeFactors, p ^ M.factorization p ∣ (x - x').val := by
    intro p hp
    have hcoord : arrayCoordMod M p (x - x') = 0 := by
      rw [map_sub, h p hp, sub_self]
    have hcast : ((x - x').val : ZMod (p ^ M.factorization p)) = 0 := by
      rw [natCast_val_eq_castHom (Nat.ordProj_dvd M p), ← arrayCoordMod_mul_primeCofactor,
        hcoord, zero_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hdvd_M : M ∣ (x - x').val := by
    have hM : ∏ p ∈ M.primeFactors, p ^ M.factorization p = M := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self (NeZero.ne M)
    have hdvd_prod : (∏ p ∈ M.primeFactors, p ^ M.factorization p) ∣ (x - x').val := by
      refine prod_nat_dvd_of_coprime ?_ hdvd_pow
      intro p hp q hq hpq
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
    rwa [hM] at hdvd_prod
  have hval0 : (x - x').val = 0 :=
    Nat.eq_zero_of_dvd_of_lt hdvd_M (ZMod.val_lt (x - x'))
  exact (ZMod.val_eq_zero (x - x')).mp hval0

/-- Primary CRT reconstruction identity in $\mathbb{Z}/M\mathbb{Z}$:
$x = \sum_{p \mid M} \pi_p(x) M_p$. -/
theorem sum_arrayCoord_mul_primeCofactor [NeZero M] (x : ZMod M) :
    (∑ p ∈ M.primeFactors, (arrayCoord x p : ZMod M) * (primeCofactor M p : ZMod M)) = x := by
  refine eq_of_forall_arrayCoordMod_eq fun p hp ↦ ?_
  rw [arrayCoordMod_sum_mul_primeCofactor (fun q ↦ arrayCoord x q) hp, natCast_arrayCoord]

/-- Uniqueness of the primary CRT representation: if $0 \le c_p < p^{v_p(M)}$ for all $p \mid M$
and $\sum_{p \mid M} c_p M_p = x$ in $\mathbb{Z}/M\mathbb{Z}$, then $c_p = \pi_p(x)$. -/
theorem eq_arrayCoord_of_sum_mul_primeCofactor {x : ZMod M} {c : ℕ → ℕ}
    (hlt : ∀ p ∈ M.primeFactors, c p < p ^ M.factorization p)
    (hsum : (∑ p ∈ M.primeFactors, (c p : ZMod M) * (primeCofactor M p : ZMod M)) = x)
    {p : ℕ} (hp : p ∈ M.primeFactors) : c p = arrayCoord x p := by
  have hmod : (c p : ZMod (p ^ M.factorization p)) = arrayCoordMod M p x := by
    rw [← hsum, arrayCoordMod_sum_mul_primeCofactor c hp]
  have : NeZero (p ^ M.factorization p) := ⟨(Nat.ordProj_pos M p).ne'⟩
  have hval := congrArg ZMod.val hmod
  rwa [ZMod.val_natCast_of_lt (hlt p hp), ← arrayCoord_def] at hval

/-- Two elements of $\mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$) are equal if and only if all of their
primary array coordinates coincide. -/
theorem eq_iff_forall_arrayCoord_eq [NeZero M] {x x' : ZMod M} :
    x = x' ↔ ∀ p ∈ M.primeFactors, arrayCoord x p = arrayCoord x' p := by
  refine ⟨fun h p _ ↦ h ▸ rfl, fun h ↦ eq_of_forall_arrayCoordMod_eq fun p hp ↦ ?_⟩
  exact (arrayCoord_eq_iff_arrayCoordMod_eq x x' p).mp (h p hp)

/-- An element $x \in \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$) is $0$ iff all its primary array
coordinates vanish. -/
theorem eq_zero_iff_forall_arrayCoord_eq_zero [NeZero M] {x : ZMod M} :
    x = 0 ↔ ∀ p ∈ M.primeFactors, arrayCoord x p = 0 := by
  simpa only [arrayCoord_zero] using eq_iff_forall_arrayCoord_eq (x := x) (x' := 0)

/-- The canonical primary CRT additive group isomorphism
$\mathbb{Z}/M\mathbb{Z} \simeq+ \prod_{p \mid M} \mathbb{Z}/p^{v_p(M)}\mathbb{Z}$
given by $x \mapsto (\pi_p(x) \bmod p^{v_p(M)})_{p \mid M}$. -/
def arrayCoordEquiv (M : ℕ) [NeZero M] :
    ZMod M ≃+ (∀ p : M.primeFactors, ZMod (p.val ^ M.factorization p.val)) where
  toFun x p := arrayCoordMod M p.val x
  invFun f := ∑ p ∈ M.primeFactors.attach, ((f p).val : ZMod M) * (primeCofactor M p.val : ZMod M)
  left_inv x := by
    change (∑ p ∈ M.primeFactors.attach,
        (arrayCoord x p.val : ZMod M) * (primeCofactor M p.val : ZMod M)) = x
    rw [Finset.sum_attach M.primeFactors
      (fun p ↦ (arrayCoord x p : ZMod M) * (primeCofactor M p : ZMod M))]
    exact sum_arrayCoord_mul_primeCofactor x
  right_inv f := by
    funext p
    dsimp only
    rw [map_sum, Finset.sum_eq_single p]
    · have : NeZero (p.val ^ M.factorization p.val) := ⟨(Nat.ordProj_pos M p.val).ne'⟩
      rw [arrayCoordMod_natCast_mul_primeCofactor_self, ZMod.natCast_zmod_val]
    · intro q _ hqp
      exact arrayCoordMod_mul_primeCofactor_of_ne (fun h ↦ hqp (Subtype.ext h.symm))
        (Nat.prime_of_mem_primeFactors p.property) _
    · exact fun hmem ↦ absurd (Finset.mem_attach _ p) hmem
  map_add' x y := by
    funext p
    exact map_add (arrayCoordMod M p.val) x y

theorem arrayCoordEquiv_def (M : ℕ) [NeZero M] (x : ZMod M) :
    arrayCoordEquiv M x = fun p : M.primeFactors ↦ arrayCoordMod M p.val x :=
  rfl

@[simp, grind =]
theorem arrayCoordEquiv_apply [NeZero M] (x : ZMod M) (p : M.primeFactors) :
    arrayCoordEquiv M x p = arrayCoordMod M p.val x :=
  rfl

@[simp, grind =]
theorem arrayCoordEquiv_symm_apply [NeZero M]
    (f : ∀ p : M.primeFactors, ZMod (p.val ^ M.factorization p.val)) :
    (arrayCoordEquiv M).symm f =
      ∑ p ∈ M.primeFactors.attach, ((f p).val : ZMod M) * (primeCofactor M p.val : ZMod M) :=
  rfl

private lemma pow_dvd_val_sub_iff_arrayCoord_modEq [NeZero M] {x x' : ZMod M} {p k : ℕ}
    (hp : p.Prime) (hk : k ≤ M.factorization p) :
    p ^ k ∣ (x - x').val ↔ arrayCoord x' p ≡ arrayCoord x p [MOD p ^ k] := by
  have hdvd_pow : p ^ k ∣ p ^ M.factorization p := pow_dvd_pow p hk
  have hmod1 : arrayCoord (x - x') p * primeCofactor M p ≡ (x - x').val [MOD p ^ k] :=
    (arrayCoord_mul_primeCofactor_modEq (x - x') p).of_dvd hdvd_pow
  have hmod2 : arrayCoord (x - x') p + arrayCoord x' p ≡ arrayCoord x p [MOD p ^ k] :=
    (arrayCoord_sub_mod x x' p).of_dvd hdvd_pow
  have hcop : (primeCofactor M p).Coprime (p ^ k) :=
    (coprime_primeCofactor_prime hp).pow_right k
  have hiff1 : p ^ k ∣ (x - x').val ↔ p ^ k ∣ arrayCoord (x - x') p := by
    rw [← hmod1.dvd_iff (dvd_refl _), hcop.symm.dvd_mul_right]
  have hiff2 : p ^ k ∣ arrayCoord (x - x') p ↔ arrayCoord x' p ≡ arrayCoord x p [MOD p ^ k] := by
    rw [← Nat.modEq_zero_iff_dvd]
    refine ⟨fun h0 ↦ ?_, fun heq ↦ ?_⟩
    · have hadd : 0 + arrayCoord x' p ≡ arrayCoord x p [MOD p ^ k] :=
        (h0.add_right (arrayCoord x' p)).symm.trans hmod2
      simpa using hadd
    · have hadd : arrayCoord (x - x') p + arrayCoord x' p ≡ 0 + arrayCoord x' p [MOD p ^ k] := by
        simpa using hmod2.trans heq.symm
      exact Nat.ModEq.add_right_cancel' (arrayCoord x' p) hadd
  exact hiff1.trans hiff2

/-- Array-coordinate characterization of membership in a $D$-grid $\Lambda(x, D)$ for $D \mid M$:
$x' \in \Lambda(x, D)$ if and only if $\pi_p(x') \equiv \pi_p(x) \pmod{p^{v_p(D)}}$ for every
prime factor $p \mid M$. -/
theorem mem_grid_iff_forall_arrayCoord_modEq [NeZero M] {x x' : ZMod M} {D : ℕ} (hD : D ∣ M) :
    x' ∈ grid x D ↔
      ∀ p ∈ M.primeFactors, arrayCoord x' p ≡ arrayCoord x p [MOD p ^ D.factorization p] := by
  have hD_ne : D ≠ 0 := (Nat.pos_of_dvd_of_pos hD (NeZero.pos M)).ne'
  rw [mem_grid_iff_dvd_val_sub hD]
  have hD_prod : ∏ p ∈ M.primeFactors, p ^ D.factorization p = D := by
    have hD_self : ∏ p ∈ D.primeFactors, p ^ D.factorization p = D := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hD_ne
    have hsub : (∏ p ∈ D.primeFactors, p ^ D.factorization p) =
        ∏ p ∈ M.primeFactors, p ^ D.factorization p := by
      refine Finset.prod_subset (Nat.primeFactors_mono hD (NeZero.ne M)) fun p _ hpD ↦ ?_
      have hfac0 : D.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [hfac0, pow_zero]
    rw [← hsub, hD_self]
  refine ⟨fun hdvd p hp ↦ ?_, fun hall ↦ ?_⟩
  · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hle : D.factorization p ≤ M.factorization p :=
      (Nat.factorization_le_iff_dvd hD_ne (NeZero.ne M)).mpr hD p
    exact (pow_dvd_val_sub_iff_arrayCoord_modEq hp_prime hle).mp
      ((Nat.ordProj_dvd D p).trans hdvd)
  · rw [← hD_prod]
    refine prod_nat_dvd_of_coprime ?_ fun p hp ↦ ?_
    · intro p hp q hq hpq
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
    · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hle : D.factorization p ≤ M.factorization p :=
        (Nat.factorization_le_iff_dvd hD_ne (NeZero.ne M)).mpr hD p
      exact (pow_dvd_val_sub_iff_arrayCoord_modEq hp_prime hle).mpr (hall p hp)

/-- Array-coordinate characterization of planes: for prime $p$ and $\alpha \le v_p(M)$,
$x' \in \Pi(x, p^\alpha)$ if and only if $\pi_p(x') \equiv \pi_p(x) \pmod{p^\alpha}$. -/
theorem mem_plane_iff_arrayCoord_modEq [NeZero M] {x x' : ZMod M} {p α : ℕ} (hp : p.Prime)
    (hα : α ≤ M.factorization p) :
    x' ∈ plane p α x ↔ arrayCoord x' p ≡ arrayCoord x p [MOD p ^ α] := by
  have hdvd : p ^ α ∣ M := (pow_dvd_pow p hα).trans (Nat.ordProj_dvd M p)
  rw [plane_def, mem_grid_iff_dvd_val_sub hdvd, pow_dvd_val_sub_iff_arrayCoord_modEq hp hα]

/-- Array-coordinate characterization of $p$-lines: $x' \in \ell_p(x)$ if and only if
$\pi_q(x') = \pi_q(x)$ for every prime factor $q \mid M$ with $q \ne p$. -/
theorem mem_line_iff_forall_arrayCoord_eq [NeZero M] {x x' : ZMod M} (p : ℕ) :
    x' ∈ line p x ↔ ∀ q ∈ M.primeFactors, q ≠ p → arrayCoord x' q = arrayCoord x q := by
  rw [line_def, ← primeCofactor_def, mem_grid_iff_forall_arrayCoord_modEq (primeCofactor_dvd M p)]
  refine ⟨fun hall q hq hqp ↦ ?_, fun hall q hq ↦ ?_⟩
  · have hfac : (primeCofactor M p).factorization q = M.factorization q := by
      rw [primeCofactor_def, Nat.factorization_ordCompl, Finsupp.erase_ne hqp]
    have hmod := hall q hq
    rw [hfac, Nat.ModEq, Nat.mod_eq_of_lt (arrayCoord_lt x' q),
      Nat.mod_eq_of_lt (arrayCoord_lt x q)] at hmod
    exact hmod
  · by_cases hqp : q = p
    · subst hqp
      rw [primeCofactor_def, Nat.factorization_ordCompl, Finsupp.erase_same, pow_zero]
      exact Nat.modEq_one
    · rw [hall q hq hqp]

end ArrayCoord

section ArrayDigit

variable {M : ℕ}

/-- The $j$-th base-$p$ digit $\pi_{p, j}(x) = \lfloor \pi_p(x) / p^j \rfloor \bmod p$ of the
primary array coordinate $\pi_p(x)$. -/
def arrayDigit (x : ZMod M) (p j : ℕ) : ℕ :=
  (arrayCoord x p / p ^ j) % p

theorem arrayDigit_def (x : ZMod M) (p j : ℕ) :
    arrayDigit x p j = (arrayCoord x p / p ^ j) % p :=
  rfl

/-- Every base-$p$ array digit for a prime $p$ satisfies $\pi_{p, j}(x) < p$. -/
theorem arrayDigit_lt (x : ZMod M) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    arrayDigit x p j < p :=
  Nat.mod_lt _ hp.pos

@[simp, grind =]
theorem arrayDigit_zero (p j : ℕ) : arrayDigit (0 : ZMod M) p j = 0 := by
  simp [arrayDigit_def]

/-- For prime $p$ and $j \ge v_p(M)$, the base-$p$ array digit $\pi_{p, j}(x)$ vanishes. -/
theorem arrayDigit_eq_zero_of_ge (x : ZMod M) {p j : ℕ} (hp : p.Prime)
    (hj : M.factorization p ≤ j) : arrayDigit x p j = 0 := by
  have hlt : arrayCoord x p < p ^ j :=
    (arrayCoord_lt x p).trans_le (Nat.pow_le_pow_right hp.pos hj)
  rw [arrayDigit_def, Nat.div_eq_of_lt hlt, Nat.zero_mod]

private lemma sum_div_pow_mod_mul_pow {p : ℕ} :
    ∀ (n m : ℕ), m < p ^ n → ∑ j ∈ Finset.range n, ((m / p ^ j) % p) * p ^ j = m := by
  intro n
  induction n with
  | zero =>
    intro m hm
    simp [Nat.lt_one_iff.mp hm]
  | succ n ih =>
    intro m hm
    rw [Finset.sum_range_succ']
    have hdiv_lt : m / p < p ^ n := by
      refine Nat.div_lt_of_lt_mul ?_
      rwa [mul_comm, ← pow_succ]
    have hstep : ∑ k ∈ Finset.range n, ((m / p ^ (k + 1)) % p) * p ^ (k + 1) =
        (∑ k ∈ Finset.range n, (((m / p) / p ^ k) % p) * p ^ k) * p := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ', Nat.div_div_eq_div_mul]
      ring
    rw [hstep, ih (m / p) hdiv_lt, pow_zero, Nat.div_one, mul_one, mul_comm, Nat.div_add_mod]

private lemma sum_mul_pow_lt {p : ℕ} {d : ℕ → ℕ} :
    ∀ (n : ℕ), (∀ j < n, d j < p) → ∑ j ∈ Finset.range n, d j * p ^ j < p ^ n := by
  intro n
  induction n with
  | zero =>
    intro _
    simp
  | succ n ih =>
    intro hd
    rw [Finset.sum_range_succ]
    have h1 := ih fun j hj ↦ hd j (Nat.lt_succ_of_lt hj)
    have h2 : d n + 1 ≤ p := Nat.succ_le_of_lt (hd n (Nat.lt_succ_self n))
    calc ∑ j ∈ Finset.range n, d j * p ^ j + d n * p ^ n
        < p ^ n + d n * p ^ n := Nat.add_lt_add_right h1 _
      _ = (d n + 1) * p ^ n := by ring
      _ ≤ p * p ^ n := Nat.mul_le_mul_right _ h2
      _ = p ^ (n + 1) := (pow_succ' p n).symm

private lemma div_pow_mod_sum_mul_pow {p : ℕ} (hp : p.Prime) :
    ∀ (k n : ℕ) (d : ℕ → ℕ), (∀ j < n, d j < p) →
      ((∑ j ∈ Finset.range n, d j * p ^ j) / p ^ k) % p = if k < n then d k else 0 := by
  intro k
  induction k with
  | zero =>
    intro n d hd
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ', pow_zero, Nat.div_one, mul_one]
      have hfac : ∑ j ∈ Finset.range n, d (j + 1) * p ^ (j + 1) =
          (∑ j ∈ Finset.range n, d (j + 1) * p ^ j) * p := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ]; ring
      rw [hfac, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hd 0 (Nat.succ_pos n)),
        ite_eq_left_iff.mpr fun h ↦ absurd (Nat.succ_pos n) h]
  | succ k ih =>
    intro n d hd
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ', pow_zero, mul_one]
      have hfac : ∑ j ∈ Finset.range n, d (j + 1) * p ^ (j + 1) =
          (∑ j ∈ Finset.range n, d (j + 1) * p ^ j) * p := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ]; ring
      rw [hfac, pow_succ', ← Nat.div_div_eq_div_mul, add_comm,
        Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt (hd 0 (Nat.succ_pos n)), zero_add,
        ih n (fun j ↦ d (j + 1)) (fun j hj ↦ hd (j + 1) (Nat.succ_lt_succ hj))]
      simp only [Nat.succ_lt_succ_iff]

private lemma div_pow_mod_eq_mod_pow_succ_div {p : ℕ} (hp : p.Prime) (m j : ℕ) :
    (m / p ^ j) % p = (m % p ^ (j + 1)) / p ^ j := by
  have hpos : 0 < p ^ j := pow_pos hp.pos j
  have hdecomp : m = m % p ^ (j + 1) + (m / p ^ (j + 1)) * p ^ (j + 1) := by
    rw [mul_comm, Nat.mod_add_div]
  conv_lhs => rw [hdecomp]
  have hmul : (m / p ^ (j + 1)) * p ^ (j + 1) = ((m / p ^ (j + 1)) * p) * p ^ j := by
    rw [pow_succ]; ring
  rw [hmul, Nat.add_mul_div_right _ _ hpos, Nat.add_mul_mod_self_right]
  have hlt : (m % p ^ (j + 1)) / p ^ j < p := by
    refine Nat.div_lt_of_lt_mul ?_
    rw [← pow_succ]
    exact Nat.mod_lt m (pow_pos hp.pos (j + 1))
  exact Nat.mod_eq_of_lt hlt

private lemma mod_pow_eq_iff_forall_digit_eq {p : ℕ} (hp : p.Prime) (a b k : ℕ) :
    a % p ^ k = b % p ^ k ↔ ∀ j < k, (a / p ^ j) % p = (b / p ^ j) % p := by
  have hdig : ∀ (m j : ℕ), j < k → ((m % p ^ k) / p ^ j) % p = (m / p ^ j) % p := by
    intro m j hj
    rw [div_pow_mod_eq_mod_pow_succ_div hp, div_pow_mod_eq_mod_pow_succ_div hp,
      Nat.mod_mod_of_dvd m (pow_dvd_pow p (Nat.succ_le_of_lt hj))]
  refine ⟨fun h j hj ↦ ?_, fun h ↦ ?_⟩
  · rw [← hdig a j hj, ← hdig b j hj, h]
  · rw [← sum_div_pow_mod_mul_pow k (a % p ^ k) (Nat.mod_lt a (pow_pos hp.pos k)),
      ← sum_div_pow_mod_mul_pow k (b % p ^ k) (Nat.mod_lt b (pow_pos hp.pos k))]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [hdig a j hj, hdig b j hj, h j hj]

/-- Base-$p$ digit expansion of the primary array coordinate:
$\sum_{j = 0}^{v_p(M) - 1} \pi_{p, j}(x) p^j = \pi_p(x)$. -/
theorem sum_arrayDigit_mul_pow (x : ZMod M) (p : ℕ) :
    ∑ j ∈ Finset.range (M.factorization p), arrayDigit x p j * p ^ j = arrayCoord x p :=
  sum_div_pow_mod_mul_pow (M.factorization p) (arrayCoord x p) (arrayCoord_lt x p)

/-- Congruence of primary array coordinates modulo $p^k$ holds if and only if the first $k$
base-$p$ digits agree. -/
theorem arrayCoord_modEq_pow_iff_forall_arrayDigit_eq (x x' : ZMod M) {p : ℕ} (hp : p.Prime)
    (k : ℕ) :
    arrayCoord x p ≡ arrayCoord x' p [MOD p ^ k] ↔
      ∀ j < k, arrayDigit x p j = arrayDigit x' p j :=
  mod_pow_eq_iff_forall_digit_eq hp (arrayCoord x p) (arrayCoord x' p) k

/-- Equality of primary array coordinates holds if and only if all $v_p(M)$ base-$p$ digits
agree. -/
theorem arrayCoord_eq_iff_forall_arrayDigit_eq (x x' : ZMod M) {p : ℕ} (hp : p.Prime) :
    arrayCoord x p = arrayCoord x' p ↔
      ∀ j < M.factorization p, arrayDigit x p j = arrayDigit x' p j := by
  rw [← arrayCoord_modEq_pow_iff_forall_arrayDigit_eq x x' hp (M.factorization p), Nat.ModEq,
    Nat.mod_eq_of_lt (arrayCoord_lt x p), Nat.mod_eq_of_lt (arrayCoord_lt x' p)]

/-- Two elements of $\mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$) are equal if and only if all of their
base-$p$ array digits agree across all $p \mid M$ and $j < v_p(M)$. -/
theorem eq_iff_forall_arrayDigit_eq [NeZero M] {x x' : ZMod M} :
    x = x' ↔
      ∀ p ∈ M.primeFactors, ∀ j < M.factorization p, arrayDigit x p j = arrayDigit x' p j := by
  rw [eq_iff_forall_arrayCoord_eq]
  refine forall₂_congr fun p hp ↦ ?_
  exact arrayCoord_eq_iff_forall_arrayDigit_eq x x' (Nat.prime_of_mem_primeFactors hp)

/-- Constructs the element of $\mathbb{Z}/M\mathbb{Z}$ with prescribed base-$p$ array digits
$d(p, j)$ via $\sum_{p \mid M} \sum_{j = 0}^{v_p(M) - 1} d(p, j) p^j M_p$. -/
def mkOfDigits (M : ℕ) (d : ℕ → ℕ → ℕ) : ZMod M :=
  ∑ p ∈ M.primeFactors,
    ∑ j ∈ Finset.range (M.factorization p),
      (d p j : ZMod M) * (p : ZMod M) ^ j * (primeCofactor M p : ZMod M)

theorem mkOfDigits_def (M : ℕ) (d : ℕ → ℕ → ℕ) :
    mkOfDigits M d =
      ∑ p ∈ M.primeFactors,
        ∑ j ∈ Finset.range (M.factorization p),
          (d p j : ZMod M) * (p : ZMod M) ^ j * (primeCofactor M p : ZMod M) :=
  rfl

/-- Primary array coordinate of `mkOfDigits M d` for valid digits $d(p, j) < p$. -/
theorem arrayCoord_mkOfDigits {d : ℕ → ℕ → ℕ}
    (hd : ∀ p ∈ M.primeFactors, ∀ j < M.factorization p, d p j < p) {p : ℕ}
    (hp : p ∈ M.primeFactors) :
    arrayCoord (mkOfDigits M d) p = ∑ j ∈ Finset.range (M.factorization p), d p j * p ^ j := by
  have hrew : mkOfDigits M d =
      ∑ q ∈ M.primeFactors,
        ((∑ j ∈ Finset.range (M.factorization q), d q j * q ^ j : ℕ) : ZMod M) *
          (primeCofactor M q : ZMod M) := by
    rw [mkOfDigits_def]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  exact (eq_arrayCoord_of_sum_mul_primeCofactor
    (fun q hq ↦ sum_mul_pow_lt (M.factorization q) (hd q hq)) hrew.symm hp).symm

/-- Base-$p$ array digit of `mkOfDigits M d` recovers $d(p, j)$ whenever $d(q, i) < q$ for all
$q \mid M$ and $i < v_q(M)$. -/
theorem arrayDigit_mkOfDigits {d : ℕ → ℕ → ℕ}
    (hd : ∀ p ∈ M.primeFactors, ∀ j < M.factorization p, d p j < p) {p : ℕ}
    (hp : p ∈ M.primeFactors) {j : ℕ} (hj : j < M.factorization p) :
    arrayDigit (mkOfDigits M d) p j = d p j := by
  rw [arrayDigit_def, arrayCoord_mkOfDigits hd hp,
    div_pow_mod_sum_mul_pow (Nat.prime_of_mem_primeFactors hp) j (M.factorization p) (d p)
      (hd p hp),
    ite_eq_left_iff.mpr fun h ↦ absurd hj h]

/-- Reconstructing an element $x \in \mathbb{Z}/M\mathbb{Z}$ from its own base-$p$ digits recovers
$x$. -/
theorem mkOfDigits_arrayDigit [NeZero M] (x : ZMod M) :
    mkOfDigits M (arrayDigit x) = x := by
  rw [eq_iff_forall_arrayDigit_eq]
  intro p hp j hj
  exact arrayDigit_mkOfDigits (fun q hq i _ ↦ arrayDigit_lt x (Nat.prime_of_mem_primeFactors hq) i)
    hp hj

/-- Every valid digit assignment $(d(p, j))_{p \mid M,\, 0 \le j < v_p(M)}$ with $d(p, j) < p$
determines a unique element $x \in \mathbb{Z}/M\mathbb{Z}$ with $\pi_{p, j}(x) = d(p, j)$. -/
theorem existsUnique_of_arrayDigit [NeZero M] {d : ℕ → ℕ → ℕ}
    (hd : ∀ p ∈ M.primeFactors, ∀ j < M.factorization p, d p j < p) :
    ∃! x : ZMod M, ∀ p ∈ M.primeFactors, ∀ j < M.factorization p, arrayDigit x p j = d p j := by
  refine ⟨mkOfDigits M d, fun p hp j hj ↦ arrayDigit_mkOfDigits hd hp hj, fun y hy ↦ ?_⟩
  rw [eq_iff_forall_arrayDigit_eq]
  intro p hp j hj
  rw [hy p hp j hj, arrayDigit_mkOfDigits hd hp hj]

/-- Prime-power valuation characterization of $\gcd(\mathrm{val}(x - x'), M)$: for prime $p$ and
$M \ne 0$, $k \le v_p(\gcd(\mathrm{val}(x - x'), M))$ if and only if $k \le v_p(M)$ and the first
$k$ base-$p$ digits of $x$ and $x'$ agree. -/
theorem le_factorization_gcd_val_sub_iff [NeZero M] (x x' : ZMod M) {p : ℕ} (hp : p.Prime)
    (k : ℕ) :
    k ≤ (Nat.gcd (x - x').val M).factorization p ↔
      k ≤ M.factorization p ∧ ∀ j < k, arrayDigit x p j = arrayDigit x' p j := by
  have hg_ne : Nat.gcd (x - x').val M ≠ 0 := (Nat.gcd_pos_of_pos_right _ (NeZero.pos M)).ne'
  rw [← hp.pow_dvd_iff_le_factorization hg_ne, Nat.dvd_gcd_iff,
    hp.pow_dvd_iff_le_factorization (NeZero.ne M), and_comm]
  refine and_congr_right fun hk ↦ ?_
  rw [pow_dvd_val_sub_iff_arrayCoord_modEq hp hk, Nat.ModEq.comm,
    arrayCoord_modEq_pow_iff_forall_arrayDigit_eq x x' hp k]

/-- When $\pi_p(x) = \pi_p(x')$, the $p$-adic valuation of $\gcd(\mathrm{val}(x - x'), M)$ equals
$v_p(M)$. -/
theorem factorization_gcd_val_sub_of_arrayCoord_eq [NeZero M] {x x' : ZMod M} {p : ℕ}
    (hp : p.Prime) (h : arrayCoord x p = arrayCoord x' p) :
    (Nat.gcd (x - x').val M).factorization p = M.factorization p := by
  refine le_antisymm ?_ ?_
  · exact ((le_factorization_gcd_val_sub_iff x x' hp _).mp le_rfl).1
  · exact (le_factorization_gcd_val_sub_iff x x' hp (M.factorization p)).mpr
      ⟨le_rfl, (arrayCoord_eq_iff_forall_arrayDigit_eq x x' hp).mp h⟩

/-- Distinct primary coordinates $\pi_p(x) \ne \pi_p(x')$ differ at some base-$p$ digit index
$j < v_p(M)$. -/
theorem exists_arrayDigit_ne_of_arrayCoord_ne {x x' : ZMod M} {p : ℕ} (hp : p.Prime)
    (h : arrayCoord x p ≠ arrayCoord x' p) :
    ∃ j < M.factorization p, arrayDigit x p j ≠ arrayDigit x' p j := by
  by_contra hnot
  push Not at hnot
  exact h ((arrayCoord_eq_iff_forall_arrayDigit_eq x x' hp).mpr hnot)

/-- When $\pi_p(x) \ne \pi_p(x')$, the $p$-adic valuation of $\gcd(\mathrm{val}(x - x'), M)$ is
the least index $j < v_p(M)$ where $\pi_{p, j}(x) \ne \pi_{p, j}(x')$. -/
theorem factorization_gcd_val_sub_of_arrayCoord_ne [NeZero M] {x x' : ZMod M} {p : ℕ}
    (hp : p.Prime) (h : arrayCoord x p ≠ arrayCoord x' p) :
    (Nat.gcd (x - x').val M).factorization p =
      Nat.find (exists_arrayDigit_ne_of_arrayCoord_ne hp h) := by
  set j₀ := Nat.find (exists_arrayDigit_ne_of_arrayCoord_ne hp h)
  have hspec := Nat.find_spec (exists_arrayDigit_ne_of_arrayCoord_ne hp h)
  have hle : j₀ ≤ (Nat.gcd (x - x').val M).factorization p := by
    refine (le_factorization_gcd_val_sub_iff x x' hp j₀).mpr ⟨hspec.1.le, fun j hj ↦ ?_⟩
    by_contra hne
    exact Nat.find_min (exists_arrayDigit_ne_of_arrayCoord_ne hp h) hj ⟨hj.trans hspec.1, hne⟩
  have hlt : (Nat.gcd (x - x').val M).factorization p < j₀ + 1 := by
    by_contra hge
    have hagree := ((le_factorization_gcd_val_sub_iff x x' hp (j₀ + 1)).mp (not_lt.mp hge)).2
    exact hspec.2 (hagree j₀ (Nat.lt_succ_self j₀))
  lia

/-- Explicit threshold characterization: for $k < v_p(M)$, $v_p(\gcd(\mathrm{val}(x - x'), M)) = k$
if and only if $\pi_{p, j}(x) = \pi_{p, j}(x')$ for all $j < k$ and
$\pi_{p, k}(x) \ne \pi_{p, k}(x')$. -/
theorem factorization_gcd_val_sub_eq_iff [NeZero M] {x x' : ZMod M} {p k : ℕ} (hp : p.Prime)
    (hk : k < M.factorization p) :
    (Nat.gcd (x - x').val M).factorization p = k ↔
      (∀ j < k, arrayDigit x p j = arrayDigit x' p j) ∧ arrayDigit x p k ≠ arrayDigit x' p k := by
  refine ⟨fun heq ↦ ⟨?_, ?_⟩, fun ⟨hagree, hne⟩ ↦ ?_⟩
  · exact ((le_factorization_gcd_val_sub_iff x x' hp k).mp heq.ge).2
  · intro hkeq
    have hsucc : k + 1 ≤ (Nat.gcd (x - x').val M).factorization p := by
      refine (le_factorization_gcd_val_sub_iff x x' hp (k + 1)).mpr ⟨hk, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact ((le_factorization_gcd_val_sub_iff x x' hp k).mp heq.ge).2 j hlt
      · exact hkeq
    lia
  · have hle : k ≤ (Nat.gcd (x - x').val M).factorization p :=
      (le_factorization_gcd_val_sub_iff x x' hp k).mpr ⟨hk.le, hagree⟩
    have hlt : (Nat.gcd (x - x').val M).factorization p < k + 1 := by
      by_contra hge
      exact hne (((le_factorization_gcd_val_sub_iff x x' hp (k + 1)).mp (not_lt.mp hge)).2
        k (Nat.lt_succ_self k))
    lia

/-- When $\pi_p(x) \ne \pi_p(x')$ (so $\pi_p(x - x') \ne 0$), $v_p(\gcd(\mathrm{val}(x - x'), M))$
equals $v_p(\pi_p(x - x'))$. -/
theorem factorization_gcd_val_sub_eq_factorization_arrayCoord_sub [NeZero M] {x x' : ZMod M}
    {p : ℕ} (hp : p.Prime) (h : arrayCoord x p ≠ arrayCoord x' p) :
    (Nat.gcd (x - x').val M).factorization p = (arrayCoord (x - x') p).factorization p := by
  have hsub_ne : arrayCoord (x - x') p ≠ 0 :=
    fun h0 ↦ h ((arrayCoord_sub_eq_zero_iff x x' p).mp h0)
  have hg_ne : Nat.gcd (x - x').val M ≠ 0 := (Nat.gcd_pos_of_pos_right _ (NeZero.pos M)).ne'
  have hlt_fac : (arrayCoord (x - x') p).factorization p < M.factorization p := by
    by_contra hge
    have hdvd : p ^ M.factorization p ∣ arrayCoord (x - x') p :=
      (hp.pow_dvd_iff_le_factorization hsub_ne).mpr (not_lt.mp hge)
    exact hsub_ne (Nat.eq_zero_of_dvd_of_lt hdvd (arrayCoord_lt (x - x') p))
  have hiff : ∀ k ≤ M.factorization p,
      k ≤ (Nat.gcd (x - x').val M).factorization p ↔
        k ≤ (arrayCoord (x - x') p).factorization p := by
    intro k hk
    rw [← hp.pow_dvd_iff_le_factorization hg_ne, ← hp.pow_dvd_iff_le_factorization hsub_ne,
      Nat.dvd_gcd_iff, and_iff_left ((pow_dvd_pow p hk).trans (Nat.ordProj_dvd M p))]
    have hmod : arrayCoord (x - x') p * primeCofactor M p ≡ (x - x').val [MOD p ^ k] :=
      (arrayCoord_mul_primeCofactor_modEq (x - x') p).of_dvd (pow_dvd_pow p hk)
    rw [← hmod.dvd_iff (dvd_refl _),
      ((coprime_primeCofactor_prime hp).pow_right k).symm.dvd_mul_right]
  refine le_antisymm ?_ ?_
  · exact (hiff _ (((le_factorization_gcd_val_sub_iff x x' hp _).mp le_rfl).1)).mp le_rfl
  · exact (hiff _ hlt_fac.le).mpr le_rfl

/-- Product expansion of $\gcd(\mathrm{val}(x - x'), M)$ over the prime factors of $M$. -/
theorem gcd_val_sub_eq_prod_pow_factorization [NeZero M] (x x' : ZMod M) :
    Nat.gcd (x - x').val M =
      ∏ p ∈ M.primeFactors, p ^ (Nat.gcd (x - x').val M).factorization p := by
  set g := Nat.gcd (x - x').val M
  have hg_ne : g ≠ 0 := (Nat.gcd_pos_of_pos_right _ (NeZero.pos M)).ne'
  have hg_self : ∏ p ∈ g.primeFactors, p ^ g.factorization p = g := by
    simpa [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hg_ne
  have hsub : (∏ p ∈ g.primeFactors, p ^ g.factorization p) =
      ∏ p ∈ M.primeFactors, p ^ g.factorization p := by
    refine Finset.prod_subset (Nat.primeFactors_mono (Nat.gcd_dvd_right _ _) (NeZero.ne M))
      fun p _ hpg ↦ ?_
    have hfac0 : g.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [hfac0, pow_zero]
  exact hg_self.symm.trans hsub

end ArrayDigit

section FiberPolyDivisors

/-- Cyclotomic divisors of fiber polynomials: for prime $p$, $\alpha \ge 1$, $N \ge 1$ with
$\gcd(N, p) = 1$, and $s \ge 1$, $\Phi_s(X) \mid \Phi_p(X^{N p^{\alpha - 1}})$ in $\mathbb{Z}[X]$
if and only if $s = d p^\alpha$ for some divisor $d \mid N$. -/
theorem cyclotomic_dvd_cyclotomic_prime_comp_X_pow_iff {p α N s : ℕ} (hp : p.Prime)
    (hα : 1 ≤ α) (hN : 0 < N) (hcop : N.Coprime p) (hs : 1 ≤ s) :
    Polynomial.cyclotomic s ℤ ∣ (Polynomial.cyclotomic p ℤ).comp (X ^ (N * p ^ (α - 1))) ↔
      ∃ d, d ∣ N ∧ s = d * p ^ α := by
  have hs_ne : s ≠ 0 := by lia
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / s)) s :=
    Complex.isPrimitiveRoot_exp s hs_ne
  have hm_mul : N * p ^ (α - 1) * p = N * p ^ α := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hα]
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have : NeZero (p : ℂ) := ⟨hp_ne⟩
  rw [← hζ.aeval_eq_zero_iff_cyclotomic_int_dvd hs_ne, Polynomial.aeval_comp,
    Polynomial.aeval_X_pow]
  have hroot_iff :
      Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / s) ^ (N * p ^ (α - 1)))
          (Polynomial.cyclotomic p ℤ) = 0 ↔
        IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / s) ^ (N * p ^ (α - 1))) p := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic,
      ← Polynomial.IsRoot.def, Polynomial.isRoot_cyclotomic_iff]
  rw [hroot_iff]
  have hprim_iff :
      IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / s) ^ (N * p ^ (α - 1))) p ↔
        s ∣ N * p ^ α ∧ ¬ s ∣ N * p ^ (α - 1) := by
    rw [IsPrimitiveRoot.iff_def]
    simp_rw [← pow_mul, hζ.pow_eq_one_iff_dvd, hm_mul]
    refine ⟨fun ⟨hdvd, hmin⟩ ↦ ⟨hdvd, fun hndvd ↦ ?_⟩, fun ⟨hdvd, hndvd⟩ ↦ ⟨hdvd, fun l hl ↦ ?_⟩⟩
    · exact hp.not_dvd_one (hmin 1 (by simpa using hndvd))
    · have hgcd : s ∣ N * p ^ (α - 1) * Nat.gcd l p := by
        rw [← Nat.gcd_mul_left]
        exact Nat.dvd_gcd hl (hm_mul ▸ hdvd)
      rcases hp.eq_one_or_self_of_dvd (Nat.gcd l p) (Nat.gcd_dvd_right l p) with h1 | hp_eq
      · rw [h1, mul_one] at hgcd
        exact absurd hgcd hndvd
      · exact hp_eq ▸ Nat.gcd_dvd_left l p
  rw [hprim_iff]
  refine ⟨fun ⟨hdvd, hndvd⟩ ↦ ?_, fun ⟨d, hdN, hsd⟩ ↦ ?_⟩
  · refine ⟨primeCofactor s p, ?_, ?_⟩
    · have hcop_sp : (primeCofactor s p).Coprime (p ^ α) := by
        have : NeZero s := ⟨hs_ne⟩
        exact (coprime_primeCofactor_prime hp).pow_right α
      exact hcop_sp.dvd_of_dvd_mul_right ((primeCofactor_dvd s p).trans hdvd)
    · have hle_fac : s.factorization p ≤ α := by
        have hNp_ne : N * p ^ α ≠ 0 := mul_ne_zero hN.ne' (pow_ne_zero α hp.ne_zero)
        have hfac_Np : (N * p ^ α).factorization p = α := by
          rw [Nat.factorization_mul hN.ne' (pow_ne_zero α hp.ne_zero), add_apply,
            Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop.symm),
            hp.factorization_pow, Finsupp.single_eq_same, zero_add]
        exact hfac_Np ▸ (Nat.factorization_le_iff_dvd hs_ne hNp_ne).mpr hdvd p
      have hge_fac : α ≤ s.factorization p := by
        by_contra hlt
        have hle_prev : s.factorization p ≤ α - 1 := by lia
        have hd_dvd_N : primeCofactor s p ∣ N := by
          have : NeZero s := ⟨hs_ne⟩
          exact ((coprime_primeCofactor_prime hp).pow_right α).dvd_of_dvd_mul_right
            ((primeCofactor_dvd s p).trans hdvd)
        have hs_dvd_prev : s ∣ N * p ^ (α - 1) := by
          rw [← primeCofactor_mul_pow_factorization s p]
          exact mul_dvd_mul hd_dvd_N (pow_dvd_pow p hle_prev)
        exact hndvd hs_dvd_prev
      have heq_fac : s.factorization p = α := le_antisymm hle_fac hge_fac
      rw [← heq_fac, primeCofactor_mul_pow_factorization]
  · refine ⟨hsd ▸ mul_dvd_mul_right hdN (p ^ α), fun hdiv ↦ ?_⟩
    have hpow_dvd : p ^ α ∣ N * p ^ (α - 1) := (hsd ▸ dvd_mul_left (p ^ α) d).trans hdiv
    have hpow_dvd_prev : p ^ α ∣ p ^ (α - 1) :=
      (hcop.pow_right α).symm.dvd_of_dvd_mul_left hpow_dvd
    have hle : p ^ α ≤ p ^ (α - 1) := Nat.le_of_dvd (pow_pos hp.pos _) hpow_dvd_prev
    have hlt : p ^ (α - 1) < p ^ α := Nat.pow_lt_pow_right hp.one_lt (by lia)
    lia

/-- Geometric-sum formulation of `cyclotomic_dvd_cyclotomic_prime_comp_X_pow_iff`:
$\Phi_s(X) \mid \sum_{c = 0}^{p - 1} X^{c N p^{\alpha - 1}}$ in $\mathbb{Z}[X]$ if and only if
$s = d p^\alpha$ for some divisor $d \mid N$. -/
theorem cyclotomic_dvd_sum_X_pow_mul_iff {p α N s : ℕ} (hp : p.Prime)
    (hα : 1 ≤ α) (hN : 0 < N) (hcop : N.Coprime p) (hs : 1 ≤ s) :
    Polynomial.cyclotomic s ℤ ∣
        ∑ c ∈ Finset.range p, (X : Polynomial ℤ) ^ (c * (N * p ^ (α - 1))) ↔
      ∃ d, d ∣ N ∧ s = d * p ^ α := by
  have hcomp :
      (Polynomial.cyclotomic p ℤ).comp (X ^ (N * p ^ (α - 1))) =
        ∑ c ∈ Finset.range p, (X : Polynomial ℤ) ^ (c * (N * p ^ (α - 1))) := by
    have : Fact p.Prime := ⟨hp⟩
    rw [Polynomial.cyclotomic_prime ℤ p, Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, mul_comm]
  rw [← hcomp]
  exact cyclotomic_dvd_cyclotomic_prime_comp_X_pow_iff hp hα hN hcop hs

/-- Specialization of `cyclotomic_dvd_cyclotomic_prime_comp_X_pow_iff` to the primary cofactor
$M_p$: for $M \ne 0$, prime $p$, $\alpha \ge 1$, and $s \mid M$ with $s \ge 1$,
$\Phi_s(X) \mid \Phi_p(X^{M_p p^{\alpha - 1}})$ if and only if $v_p(s) = \alpha$. -/
theorem cyclotomic_dvd_primeCofactor_fiber_iff {M p α s : ℕ} [NeZero M] (hp : p.Prime)
    (hα : 1 ≤ α) (hsM : s ∣ M) (hs : 1 ≤ s) :
    Polynomial.cyclotomic s ℤ ∣
        (Polynomial.cyclotomic p ℤ).comp (X ^ (primeCofactor M p * p ^ (α - 1))) ↔
      s.factorization p = α := by
  rw [cyclotomic_dvd_cyclotomic_prime_comp_X_pow_iff hp hα (primeCofactor_pos M p)
    (coprime_primeCofactor_prime hp) hs]
  refine ⟨fun ⟨d, hdMp, hsd⟩ ↦ ?_, fun hfac ↦ ?_⟩
  · have hd_ne : d ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hsd
      lia
    have hnot_dvd : ¬ p ∣ d := fun hpd ↦ not_dvd_primeCofactor hp (hpd.trans hdMp)
    rw [hsd, Nat.factorization_mul hd_ne (pow_ne_zero α hp.ne_zero), add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot_dvd, hp.factorization_pow,
      Finsupp.single_eq_same, zero_add]
  · refine ⟨primeCofactor s p, Nat.ordCompl_dvd_ordCompl_of_dvd hsM p, ?_⟩
    rw [← hfac, primeCofactor_mul_pow_factorization]

end FiberPolyDivisors

section ArrayCoordWitnesses

private lemma factorization_eighteen_two : (18 : ℕ).factorization 2 = 1 := by
  change (2 * 3 ^ 2 : ℕ).factorization 2 = 1
  rw [Nat.factorization_mul (by decide) (by decide), add_apply,
    Nat.prime_two.factorization, Nat.prime_three.factorization_pow]
  simp

private lemma factorization_eighteen_three : (18 : ℕ).factorization 3 = 2 := by
  change (2 * 3 ^ 2 : ℕ).factorization 3 = 2
  rw [Nat.factorization_mul (by decide) (by decide), add_apply,
    Nat.prime_two.factorization, Nat.prime_three.factorization_pow]
  simp

private lemma primeFactors_eighteen : (18 : ℕ).primeFactors = {2, 3} := by
  change (2 * 3 ^ 2 : ℕ).primeFactors = {2, 3}
  rw [Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_pow 3 (by decide),
    Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
  rfl

/-- Concrete witness on $\mathbb{Z}/18\mathbb{Z}$ ($18 = 2 \cdot 3^2$, $M_2 = 9$, $M_3 = 2$):
the element $15 \in \mathbb{Z}/18\mathbb{Z}$ has primary array coordinates $\pi_2(15) = 1$ and
$\pi_3(15) = 3$. -/
theorem arrayCoord_fifteen_zmod_eighteen :
    arrayCoord (15 : ZMod 18) 2 = 1 ∧ arrayCoord (15 : ZMod 18) 3 = 3 := by
  have hM2 : primeCofactor 18 2 = 9 := by
    rw [primeCofactor_def, factorization_eighteen_two]
    rfl
  have hM3 : primeCofactor 18 3 = 2 := by
    rw [primeCofactor_def, factorization_eighteen_three]
    rfl
  let c : ℕ → ℕ := fun p ↦ if p = 2 then 1 else if p = 3 then 3 else 0
  have hlt : ∀ p ∈ (18 : ℕ).primeFactors, c p < p ^ (18 : ℕ).factorization p := by
    intro p hp
    rw [primeFactors_eighteen, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · simp [c, factorization_eighteen_two]
    · simp [c, factorization_eighteen_three]
  have hsum : (∑ p ∈ (18 : ℕ).primeFactors,
      (c p : ZMod 18) * (primeCofactor 18 p : ZMod 18)) = (15 : ZMod 18) := by
    rw [primeFactors_eighteen, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
    simp only [c, ↓reduceIte, (by decide : (3 : ℕ) ≠ 2), hM2, hM3]
    decide
  have h2 := eq_arrayCoord_of_sum_mul_primeCofactor hlt hsum (p := 2)
    (by rw [primeFactors_eighteen]; simp)
  have h3 := eq_arrayCoord_of_sum_mul_primeCofactor hlt hsum (p := 3)
    (by rw [primeFactors_eighteen]; simp)
  exact ⟨by simpa [c] using h2.symm, by simpa [c] using h3.symm⟩

/-- Concrete base-$p$ digit witness on $\mathbb{Z}/18\mathbb{Z}$:
for $15 \in \mathbb{Z}/18\mathbb{Z}$, $\pi_{2, 0}(15) = 1$, $\pi_{3, 0}(15) = 0$, and
$\pi_{3, 1}(15) = 1$. -/
theorem arrayDigit_fifteen_zmod_eighteen :
    arrayDigit (15 : ZMod 18) 2 0 = 1 ∧
      arrayDigit (15 : ZMod 18) 3 0 = 0 ∧
      arrayDigit (15 : ZMod 18) 3 1 = 1 := by
  rcases arrayCoord_fifteen_zmod_eighteen with ⟨h2, h3⟩
  simp [arrayDigit_def, h2, h3]

/-- Concrete GCD prime-power valuation witness on $\mathbb{Z}/18\mathbb{Z}$:
$v_2(\gcd(\mathrm{val}(15 - 0), 18)) = 0$ and $v_3(\gcd(\mathrm{val}(15 - 0), 18)) = 1$,
matching the least differing base-$p$ digit indices $j = 0$ and $j = 1$. -/
theorem factorization_gcd_fifteen_zmod_eighteen :
    (Nat.gcd ((15 : ZMod 18) - 0).val 18).factorization 2 = 0 ∧
      (Nat.gcd ((15 : ZMod 18) - 0).val 18).factorization 3 = 1 := by
  rcases arrayDigit_fifteen_zmod_eighteen with ⟨hd2, hd30, hd31⟩
  have h18_2 := factorization_eighteen_two
  have h18_3 := factorization_eighteen_three
  refine ⟨?_, ?_⟩
  · rw [factorization_gcd_val_sub_eq_iff Nat.prime_two (by lia : 0 < (18 : ℕ).factorization 2)]
    exact ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero j), by simp [hd2]⟩
  · rw [factorization_gcd_val_sub_eq_iff Nat.prime_three (by lia : 1 < (18 : ℕ).factorization 3)]
    refine ⟨fun j hj ↦ ?_, by simp [hd31]⟩
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    simp [hj0, hd30]

/-- Concrete fiber-polynomial cyclotomic divisibility witness at $p = 3$, $\alpha = 2$, $N = 2$:
$\Phi_{18}(X) \mid \Phi_3(X^6)$ and $\Phi_9(X) \mid \Phi_3(X^6)$, whereas
$\Phi_6(X) \nmid \Phi_3(X^6)$. -/
theorem cyclotomic_dvd_fiber_poly_witness_eighteen :
    Polynomial.cyclotomic 18 ℤ ∣ (Polynomial.cyclotomic 3 ℤ).comp (X ^ 6) ∧
      Polynomial.cyclotomic 9 ℤ ∣ (Polynomial.cyclotomic 3 ℤ).comp (X ^ 6) ∧
      ¬ Polynomial.cyclotomic 6 ℤ ∣ (Polynomial.cyclotomic 3 ℤ).comp (X ^ 6) := by
  have hcop : (2 : ℕ).Coprime 3 := by decide
  change Polynomial.cyclotomic 18 ℤ ∣ (Polynomial.cyclotomic 3 ℤ).comp (X ^ (2 * 3 ^ (2 - 1))) ∧
    Polynomial.cyclotomic 9 ℤ ∣ (Polynomial.cyclotomic 3 ℤ).comp (X ^ (2 * 3 ^ (2 - 1))) ∧
    ¬ Polynomial.cyclotomic 6 ℤ ∣ (Polynomial.cyclotomic 3 ℤ).comp (X ^ (2 * 3 ^ (2 - 1)))
  refine ⟨?_, ?_, ?_⟩
  · exact (cyclotomic_dvd_cyclotomic_prime_comp_X_pow_iff Nat.prime_three (by decide : 1 ≤ 2)
      (by decide : 0 < 2) hcop (by decide : 1 ≤ 18)).mpr ⟨2, dvd_rfl, rfl⟩
  · exact (cyclotomic_dvd_cyclotomic_prime_comp_X_pow_iff Nat.prime_three (by decide : 1 ≤ 2)
      (by decide : 0 < 2) hcop (by decide : 1 ≤ 9)).mpr ⟨1, one_dvd 2, rfl⟩
  · rw [cyclotomic_dvd_cyclotomic_prime_comp_X_pow_iff Nat.prime_three (by decide : 1 ≤ 2)
      (by decide : 0 < 2) hcop (by decide : 1 ≤ 6)]
    rintro ⟨d, _, hd⟩
    have : 9 ∣ 6 := ⟨d, by lia⟩
    exact absurd this (by decide)

end ArrayCoordWitnesses

end ZMod
