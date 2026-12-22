module

public import PaperLib.NumberTheory.Zsqrtd.ImaginaryOrder

import Mathlib.GroupTheory.Sylow

/-!
# Eisenstein Integers: Units, Unique Factorization, and Prime Classification

Arithmetic and prime classification in the ring of Eisenstein integers
$\mathbb{Z}[\omega] = \mathcal{O}_{1,-3} \cong \mathbb{Z}[X]/(X^2 - X + 1)$
(where $\omega = (1 + \sqrt{-3})/2$, $\omega^2 = \omega - 1$, and
$N(a + b\omega) = a^2 + ab + b^2$):

1. **Norm, conjugation, and unit group**: `QuadraticAlgebra.EisensteinInt`, exact norm
   formula $N(a + b\omega) = a^2 + ab + b^2$, the $6$-element unit finset
   `unitFinset = {1, -1, ω, -ω, ω ^ 2, -ω ^ 2}`, unit orbits `orbitFinset`, and unique
   positive-coordinate orbit representatives when $N(z)$ is not a square.
2. **Euclidean division and unique factorization**: norm-Euclidean division remainder bound
   $N(z - q w) < N(w)$ for $w \ne 0$, giving `IsDomain`, `WfDvdMonoid`, and
   `UniqueFactorizationMonoid` for `EisensteinInt`.
3. **Classification of rational primes**: ramification $3 = -\omega^2(1 + \omega)^2$,
   inertness of rational primes $q \equiv 2 \pmod 3$, splitting $p = \rho \bar{\rho}$
   into non-associated conjugate primes for $p \equiv 1 \pmod 3$, and converse
   classification of all primes in `EisensteinInt`.

## Main declarations

- `QuadraticAlgebra.EisensteinInt`: the ring
  $\mathbb{Z}[\omega] = \mathrm{ImaginaryOrder}\,1\,(-3)$.
- `QuadraticAlgebra.EisensteinInt.norm_eq`, `QuadraticAlgebra.EisensteinInt.norm_mk`,
  `QuadraticAlgebra.EisensteinInt.four_mul_norm_eq`, `QuadraticAlgebra.EisensteinInt.natNorm`.
- `QuadraticAlgebra.EisensteinInt.isDomain`, `QuadraticAlgebra.EisensteinInt.wfDvdMonoid`,
  `QuadraticAlgebra.EisensteinInt.exists_norm_lt_of_ne_zero`,
  `QuadraticAlgebra.EisensteinInt.uniqueFactorizationMonoid`.
- `QuadraticAlgebra.EisensteinInt.unitFinset`,
  `QuadraticAlgebra.EisensteinInt.mem_unitFinset_iff_isUnit`,
  `QuadraticAlgebra.EisensteinInt.card_unitFinset`,
  `QuadraticAlgebra.EisensteinInt.orbitFinset`,
  `QuadraticAlgebra.EisensteinInt.card_orbitFinset_of_ne_zero`,
  `QuadraticAlgebra.EisensteinInt.existsUnique_isPositiveCoords_of_not_isSquare`.
- `QuadraticAlgebra.EisensteinInt.prime_one_add_omega`,
  `QuadraticAlgebra.EisensteinInt.three_eq_mul_sq`,
  `QuadraticAlgebra.EisensteinInt.associated_one_add_omega_of_norm_eq_three`,
  `QuadraticAlgebra.EisensteinInt.prime_intCast_of_mod_three_eq_two`,
  `QuadraticAlgebra.EisensteinInt.exists_prime_splitting_of_mod_three_eq_one`,
  `QuadraticAlgebra.EisensteinInt.prime_classification`.

## References

* Hajrudin Fejzić, *Nontrivial Solutions to a Cubic Identity and the Factorization of
  $n^2+n+1$*, arXiv:2508.14937 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace QuadraticAlgebra

/-- The ring of Eisenstein integers $\mathbb{Z}[\omega] = \mathcal{O}_{1,-3}$ with
$\omega^2 = \omega - 1$ and norm $N(a + b\omega) = a^2 + ab + b^2$. -/
abbrev EisensteinInt : Type := QuadraticAlgebra ℤ (-1) 1

namespace EisensteinInt

/-! ### Basic arithmetic, conjugation, and norms -/

/-- Exact coordinate formula for the norm in `EisensteinInt`. -/
theorem norm_eq (z : EisensteinInt) : z.norm = z.re ^ 2 + z.re * z.im + z.im ^ 2 := by
  simp [norm_def]; ring

/-- Coordinate formula for the norm of `⟨a, b⟩ : EisensteinInt`. -/
@[simp] theorem norm_mk (a b : ℤ) : (⟨a, b⟩ : EisensteinInt).norm = a ^ 2 + a * b + b ^ 2 := by
  rw [norm_eq]

/-- Four times the Eisenstein norm satisfies $4 N(z) = (2\mathrm{re}(z) + \mathrm{im}(z))^2 +
3\,\mathrm{im}(z)^2$. -/
theorem four_mul_norm_eq (z : EisensteinInt) :
    4 * z.norm = (2 * z.re + z.im) ^ 2 + 3 * z.im ^ 2 := by
  rw [norm_eq]; ring

/-- Quadratic relation $\omega^2 = \omega - 1$ in `EisensteinInt`. -/
theorem omega_sq : (ω : EisensteinInt) ^ 2 = ω - 1 := by
  ext <;> simp [sq]

/-- Coordinate formula for conjugation in `EisensteinInt`. -/
theorem star_mk (a b : ℤ) : star (⟨a, b⟩ : EisensteinInt) = ⟨a + b, -b⟩ := by
  ext <;> simp

/-- Product with conjugate equals the integer norm cast to `EisensteinInt`. -/
theorem mul_star_eq_norm (z : EisensteinInt) : z * star z = (z.norm : EisensteinInt) := by
  rw [← algebraMap_norm_eq_mul_star]; rfl

/-- Natural-number norm $N_{\mathbb{N}}(z) = |N(z)| = N(z)$ on `EisensteinInt`. -/
@[expose] def natNorm : EisensteinInt →*₀ ℕ where
  toFun z := z.norm.natAbs
  map_zero' := by simp
  map_one' := by simp
  map_mul' z w := by simp [Int.natAbs_mul]

/-- Definitional formula for `EisensteinInt.natNorm`. -/
lemma natNorm_def (z : EisensteinInt) : natNorm z = z.norm.natAbs := rfl

/-- Casting `natNorm z` back to `ℤ` recovers `z.norm`. -/
@[simp] theorem coe_natNorm (z : EisensteinInt) : (natNorm z : ℤ) = z.norm := by
  have h : 0 ≤ z.norm := by
    have h4 := four_mul_norm_eq z
    nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]
  exact Int.natAbs_of_nonneg h

private lemma discr_lt_zero : discr (-1 : ℤ) 1 < 0 := by
  rw [discr_def]; norm_num

private lemma discr_le_zero : discr (-1 : ℤ) 1 ≤ 0 := discr_lt_zero.le

/-- `natNorm z = 0` iff `z = 0`. -/
@[simp] theorem natNorm_eq_zero_iff {z : EisensteinInt} : natNorm z = 0 ↔ z = 0 := by
  rw [← Int.ofNat_inj, coe_natNorm, Int.ofNat_zero]
  exact PaperLib.QuadraticAlgebra.norm_eq_zero_iff_of_discr_neg discr_lt_zero z

/-- `natNorm z = 1` iff `IsUnit z`. -/
@[simp] theorem natNorm_eq_one_iff {z : EisensteinInt} : natNorm z = 1 ↔ IsUnit z := by
  rw [← Int.ofNat_inj, coe_natNorm, Int.ofNat_one]
  exact (PaperLib.QuadraticAlgebra.isUnit_iff_norm_eq_one_of_discr_nonpos discr_le_zero z).symm

/-- Natural norm of an integer cast is `m.natAbs ^ 2`. -/
@[simp] theorem natNorm_intCast (m : ℤ) : natNorm (m : EisensteinInt) = m.natAbs ^ 2 := by
  rw [← Int.ofNat_inj, coe_natNorm, norm_intCast]
  push_cast
  exact (sq_abs m).symm

/-- Natural norm of a natural-number cast is `n ^ 2`. -/
@[simp] theorem natNorm_natCast (n : ℕ) : natNorm (n : EisensteinInt) = n ^ 2 := by
  simpa using natNorm_intCast (n : ℤ)

/-! ### Domain, Euclidean division, and unique factorization structure -/

/-- `EisensteinInt` is an integral domain. -/
theorem isDomain : IsDomain EisensteinInt :=
  PaperLib.QuadraticAlgebra.isDomain_of_discr_neg discr_lt_zero

/-- `EisensteinInt` has well-founded strict divisibility. -/
theorem wfDvdMonoid : WfDvdMonoid EisensteinInt :=
  PaperLib.QuadraticAlgebra.wfDvdMonoid_of_discr_neg discr_lt_zero

private lemma exists_nearest_int (x d : ℤ) (hd : 0 < d) :
    ∃ q : ℤ, 2 * |x - q * d| ≤ d := by
  let q : ℤ := (2 * x + d) / (2 * d)
  refine ⟨q, ?_⟩
  have h2d : 0 < 2 * d := by omega
  have hlo : q * (2 * d) ≤ 2 * x + d := Int.ediv_mul_le (2 * x + d) (by omega)
  have hhi : 2 * x + d < (q + 1) * (2 * d) := by
    have hrem := Int.emod_lt_of_pos (2 * x + d) h2d
    have hdiv := Int.emod_def (2 * x + d) (2 * d)
    nlinarith
  rcases abs_cases (x - q * d) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> nlinarith

/-- Norm-Euclidean division in `EisensteinInt`: for any $z, w \in \mathbb{Z}[\omega]$ with
$w \ne 0$, there exists $q \in \mathbb{Z}[\omega]$ such that $N(z - qw) < N(w)$. -/
theorem exists_norm_lt_of_ne_zero (z : EisensteinInt) {w : EisensteinInt} (hw : w ≠ 0) :
    ∃ q : EisensteinInt, (z - q * w).norm < w.norm := by
  have hd : 0 < w.norm :=
    (PaperLib.QuadraticAlgebra.norm_pos_iff_of_discr_neg discr_lt_zero w).mpr hw
  let u : EisensteinInt := z * star w
  obtain ⟨q₁, hq₁⟩ := exists_nearest_int u.re w.norm hd
  obtain ⟨q₂, hq₂⟩ := exists_nearest_int u.im w.norm hd
  let q : EisensteinInt := ⟨q₁, q₂⟩
  refine ⟨q, ?_⟩
  let r : EisensteinInt := z - q * w
  have hrw : r * star w = u - q * (w.norm : EisensteinInt) := by
    dsimp [r, u]
    calc
      (z - q * w) * star w = z * star w - q * (w * star w) := by ring
      _ = z * star w - q * (w.norm : EisensteinInt) := by rw [mul_star_eq_norm]
  have hre : (r * star w).re = u.re - q₁ * w.norm := by
    rw [hrw]; simp [q, mul_comm]
  have him : (r * star w).im = u.im - q₂ * w.norm := by
    rw [hrw]; simp [q, mul_comm]
  have hnorm_prod : (r * star w).norm = r.norm * w.norm := by
    rw [map_mul, norm_star]
  have h4_le : 4 * (r * star w).norm ≤ 3 * w.norm ^ 2 := by
    rw [norm_eq, hre, him]
    have ha_sq : 4 * (u.re - q₁ * w.norm) ^ 2 ≤ w.norm ^ 2 := by
      have : (2 * |u.re - q₁ * w.norm|) ^ 2 ≤ w.norm ^ 2 :=
        pow_le_pow_left₀ (by positivity) hq₁ 2
      nlinarith [sq_abs (u.re - q₁ * w.norm)]
    have hb_sq : 4 * (u.im - q₂ * w.norm) ^ 2 ≤ w.norm ^ 2 := by
      have : (2 * |u.im - q₂ * w.norm|) ^ 2 ≤ w.norm ^ 2 :=
        pow_le_pow_left₀ (by positivity) hq₂ 2
      nlinarith [sq_abs (u.im - q₂ * w.norm)]
    have hab : 4 * ((u.re - q₁ * w.norm) * (u.im - q₂ * w.norm)) ≤ w.norm ^ 2 := by
      have h1 : |2 * (u.re - q₁ * w.norm)| ≤ w.norm := by
        rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]; exact hq₁
      have h2 : |2 * (u.im - q₂ * w.norm)| ≤ w.norm := by
        rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]; exact hq₂
      have hmul : |(2 * (u.re - q₁ * w.norm)) * (2 * (u.im - q₂ * w.norm))| ≤ w.norm * w.norm := by
        rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hd.le
      nlinarith [le_abs_self ((2 * (u.re - q₁ * w.norm)) * (2 * (u.im - q₂ * w.norm))), sq w.norm]
    linarith
  rw [hnorm_prod] at h4_le
  nlinarith

/-- `EisensteinInt` is a unique factorization domain. -/
theorem uniqueFactorizationMonoid : UniqueFactorizationMonoid EisensteinInt := by
  classical
  let _ := isDomain
  let : EuclideanDomain EisensteinInt :=
    { quotient := fun x y ↦ if hy : y = 0 then 0 else (exists_norm_lt_of_ne_zero x hy).choose
      quotient_zero := fun x ↦ by simp
      remainder := fun x y ↦
        x - y * (if hy : y = 0 then 0 else (exists_norm_lt_of_ne_zero x hy).choose)
      quotient_mul_add_remainder_eq := fun x y ↦ by ring
      r := fun a b ↦ natNorm a < natNorm b
      r_wellFounded := InvImage.wf natNorm WellFoundedRelation.wf
      remainder_lt := fun x {y} hy ↦ by
        rw [← Int.ofNat_lt, coe_natNorm, coe_natNorm]
        change (x - y * (if hy' : y = 0 then 0 else _)).norm < y.norm
        simp only [hy, ↓reduceDIte, mul_comm y]
        exact (exists_norm_lt_of_ne_zero x hy).choose_spec
      mul_left_not_lt := fun a {b} hb ↦ by
        apply not_lt_of_ge
        rw [map_mul]
        have hpos : 0 < natNorm b := Nat.pos_of_ne_zero (mt natNorm_eq_zero_iff.mp hb)
        exact Nat.le_mul_of_pos_right _ hpos }
  exact PrincipalIdealRing.to_uniqueFactorizationMonoid

/-- Every element of `EisensteinInt` with prime natural norm is prime. -/
theorem prime_of_prime_natNorm {z : EisensteinInt} (hp : (natNorm z).Prime) : Prime z := by
  let := isDomain
  let := uniqueFactorizationMonoid
  rw [← irreducible_iff_prime]
  refine PaperLib.QuadraticAlgebra.irreducible_of_prime_norm ?_
  rw [← coe_natNorm]
  exact Nat.prime_iff_prime_int.mp hp

/-! ### The six units and unit orbits -/

/-- The six units $\{1, -1, \omega, -\omega, \omega^2, -\omega^2\}$ of `EisensteinInt`. -/
@[expose] def unitFinset : Finset EisensteinInt := {1, -1, ω, -ω, ω ^ 2, -ω ^ 2}

/-- Definitional formula for `EisensteinInt.unitFinset`. -/
lemma unitFinset_def : unitFinset = {1, -1, ω, -ω, ω ^ 2, -ω ^ 2} := rfl

/-- The six elements of `unitFinset` are pairwise distinct and `unitFinset.card = 6`. -/
theorem card_unitFinset : unitFinset.card = 6 := by decide

/-- Membership in `EisensteinInt.unitFinset` characterizes units of `EisensteinInt`. -/
@[simp] theorem mem_unitFinset_iff_isUnit {u : EisensteinInt} : u ∈ unitFinset ↔ IsUnit u := by
  rw [PaperLib.QuadraticAlgebra.isUnit_iff_norm_eq_one_of_discr_nonpos discr_le_zero u]
  refine ⟨fun hu ↦ ?_, fun hnorm ↦ ?_⟩
  · fin_cases hu <;> decide
  · have h4 : (2 * u.re + u.im) ^ 2 + 3 * u.im ^ 2 = 4 := by
      linarith [four_mul_norm_eq u]
    have him_sq : u.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * u.re + u.im)]
    have him_cases : u.im = 0 ∨ u.im = 1 ∨ u.im = -1 := by
      have : -1 ≤ u.im ∧ u.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      omega
    rcases him_cases with him | him | him
    · have hre_sq : u.re ^ 2 = 1 := by rw [him] at h4; linarith
      rcases Int.eq_one_or_neg_one_of_mul_eq_one (by simpa [sq] using hre_sq) with hre | hre
      · have : u = 1 := by ext <;> simp [hre, him]
        subst this; decide
      · have : u = -1 := by ext <;> simp [hre, him]
        subst this; decide
    · have hlin : (2 * u.re + 1) ^ 2 = 1 := by rw [him] at h4; linarith
      rcases Int.eq_one_or_neg_one_of_mul_eq_one (by simpa [sq] using hlin) with h | h
      · have : u = ω := by ext <;> simp [him]; omega
        subst this; decide
      · have : u = ω ^ 2 := by ext <;> simp [sq, him]; omega
        subst this; decide
    · have hlin : (2 * u.re - 1) ^ 2 = 1 := by rw [him] at h4; linarith
      rcases Int.eq_one_or_neg_one_of_mul_eq_one (by simpa [sq] using hlin) with h | h
      · have : u = -ω ^ 2 := by ext <;> simp [sq, him]; omega
        subst this; decide
      · have : u = -ω := by ext <;> simp [him]; omega
        subst this; decide

/-- The unit orbit $\{u \cdot z \mid u \in \mathbb{Z}[\omega]^\times\}$ of $z$. -/
@[expose] def orbitFinset (z : EisensteinInt) : Finset EisensteinInt :=
  unitFinset.image (· * z)

/-- Definitional formula for `EisensteinInt.orbitFinset`. -/
lemma orbitFinset_def (z : EisensteinInt) : orbitFinset z = unitFinset.image (· * z) := rfl

/-- Membership in `orbitFinset z` is equivalent to `Associated z w`. -/
@[simp] theorem mem_orbitFinset_iff_associated {z w : EisensteinInt} :
    w ∈ orbitFinset z ↔ Associated z w := by
  simp only [orbitFinset_def, Finset.mem_image, mem_unitFinset_iff_isUnit, Associated]
  refine ⟨fun ⟨u, hu, huz⟩ ↦ ?_, fun ⟨u, huz⟩ ↦ ⟨u, u.isUnit, by rw [mul_comm, huz]⟩⟩
  rcases hu with ⟨u', rfl⟩
  exact ⟨u', by rw [mul_comm, huz]⟩

/-- For any nonzero $z \in \mathbb{Z}[\omega]$, the unit orbit `orbitFinset z` has $6$ elements. -/
theorem card_orbitFinset_of_ne_zero {z : EisensteinInt} (hz : z ≠ 0) :
    (orbitFinset z).card = 6 := by
  let := isDomain
  rw [orbitFinset_def, Finset.card_image_of_injective _ (mul_left_injective₀ hz), card_unitFinset]

/-- Predicate that both Eisenstein coordinates $a, b$ of $a + b\omega$ are strictly positive. -/
@[expose] def IsPositiveCoords (z : EisensteinInt) : Prop :=
  0 < z.re ∧ 0 < z.im

/-- Definitional formula for `EisensteinInt.IsPositiveCoords`. -/
lemma isPositiveCoords_def (z : EisensteinInt) : IsPositiveCoords z ↔ 0 < z.re ∧ 0 < z.im :=
  Iff.rfl

/-- If $N(z)$ is not a square in $\mathbb{Z}$, then the unit orbit of $z$ contains a unique
element with strictly positive coordinates $a > 0$ and $b > 0$. -/
theorem existsUnique_isPositiveCoords_of_not_isSquare {z : EisensteinInt}
    (hnsq : ¬ IsSquare z.norm) :
    ∃! w ∈ orbitFinset z, IsPositiveCoords w := by
  have ha : z.re ≠ 0 := fun h ↦ hnsq ⟨z.im, by rw [norm_eq, h]; ring⟩
  have hb : z.im ≠ 0 := fun h ↦ hnsq ⟨z.re, by rw [norm_eq, h]; ring⟩
  have hab : z.re + z.im ≠ 0 := fun h ↦ by
    have hbe : z.im = -z.re := by omega
    exact hnsq ⟨z.re, by rw [norm_eq, hbe]; ring⟩
  have horb : ∀ w, w ∈ orbitFinset z ↔
      w = z ∨ w = -z ∨ w = ω * z ∨ w = -ω * z ∨ w = ω ^ 2 * z ∨ w = -ω ^ 2 * z := by
    intro w
    simp only [orbitFinset_def, unitFinset_def, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨u, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨1, Or.inl rfl, one_mul w⟩
      · exact ⟨-1, Or.inr (Or.inl rfl), neg_one_mul z⟩
      · exact ⟨ω, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨-ω, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
      · exact ⟨ω ^ 2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
      · exact ⟨-ω ^ 2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), rfl⟩
  have h1 : (1 * z).re = z.re ∧ (1 * z).im = z.im := by simp
  have h2 : (-z).re = -z.re ∧ (-z).im = -z.im := by simp
  have h3 : (ω * z).re = -z.im ∧ (ω * z).im = z.re + z.im := by simp
  have h4 : (-ω * z).re = z.im ∧ (-ω * z).im = -(z.re + z.im) := by simp
  have h5 : (ω ^ 2 * z).re = -(z.re + z.im) ∧ (ω ^ 2 * z).im = z.re := by
    rw [omega_sq]; simp; ring
  have h6 : (-ω ^ 2 * z).re = z.re + z.im ∧ (-ω ^ 2 * z).im = -z.re := by
    rw [omega_sq]; simp
  suffices h : (∃ w ∈ orbitFinset z, IsPositiveCoords w) ∧
      ∀ w₁ ∈ orbitFinset z, IsPositiveCoords w₁ →
        ∀ w₂ ∈ orbitFinset z, IsPositiveCoords w₂ → w₁ = w₂ by
    rcases h with ⟨⟨w, hw, hpos⟩, huniq⟩
    exact ⟨w, ⟨hw, hpos⟩, fun y ⟨hy, hypos⟩ ↦ huniq y hy hypos w hw hpos⟩
  refine ⟨?_, ?_⟩
  · by_cases ha_pos : 0 < z.re
    · by_cases hb_pos : 0 < z.im
      · exact ⟨z, (horb z).mpr (Or.inl rfl), ha_pos, hb_pos⟩
      · have hb_neg : z.im < 0 := lt_of_le_of_ne (not_lt.mp hb_pos) hb
        by_cases hab_pos : 0 < z.re + z.im
        · exact ⟨ω * z, (horb _).mpr (Or.inr (Or.inr (Or.inl rfl))),
            by rw [h3.1]; omega, by rw [h3.2]; omega⟩
        · have hab_neg : z.re + z.im < 0 := lt_of_le_of_ne (not_lt.mp hab_pos) hab
          exact ⟨ω ^ 2 * z, (horb _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
            by rw [h5.1]; omega, by rw [h5.2]; omega⟩
    · have ha_neg : z.re < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) ha
      by_cases hb_pos : 0 < z.im
      · by_cases hab_pos : 0 < z.re + z.im
        · exact ⟨-ω ^ 2 * z, (horb _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
            by rw [h6.1]; omega, by rw [h6.2]; omega⟩
        · have hab_neg : z.re + z.im < 0 := lt_of_le_of_ne (not_lt.mp hab_pos) hab
          exact ⟨-ω * z, (horb _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
            by rw [h4.1]; omega, by rw [h4.2]; omega⟩
      · have hb_neg : z.im < 0 := lt_of_le_of_ne (not_lt.mp hb_pos) hb
        exact ⟨-z, (horb _).mpr (Or.inr (Or.inl rfl)),
          by rw [h2.1]; omega, by rw [h2.2]; omega⟩
  · intro w₁ hw₁ hw₁_pos w₂ hw₂ hw₂_pos
    rcases (horb w₁).mp hw₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases (horb w₂).mp hw₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [isPositiveCoords_def, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2,
        h5.1, h5.2, h6.1, h6.2] at hw₁_pos hw₂_pos <;>
      first | rfl | omega

/-! ### Classification of primes in `EisensteinInt` -/

/-- The element $1 + \omega \in \mathbb{Z}[\omega]$ is prime of norm $3$. -/
theorem prime_one_add_omega : Prime (1 + (ω : EisensteinInt)) := by
  refine prime_of_prime_natNorm ?_
  have hnorm : natNorm (1 + (ω : EisensteinInt)) = 3 := by decide
  rw [hnorm]; decide

/-- Ramification identity $3 = -\omega^2 (1 + \omega)^2$ in `EisensteinInt`. -/
theorem three_eq_mul_sq :
    (3 : EisensteinInt) = -(ω : EisensteinInt) ^ 2 * (1 + ω) ^ 2 := by
  ext <;> decide

/-- Every element $\pi \in \mathbb{Z}[\omega]$ with $N(\pi) = 3$ is associated to $1 + \omega$. -/
theorem associated_one_add_omega_of_norm_eq_three {π : EisensteinInt} (hnorm : π.norm = 3) :
    Associated π (1 + ω) := by
  let := isDomain
  let := uniqueFactorizationMonoid
  have hπ_prime : Prime π := by
    refine prime_of_prime_natNorm ?_
    have : natNorm π = 3 := by
      rw [← Int.ofNat_inj, coe_natNorm, hnorm]; rfl
    rw [this]; decide
  have hdvd3 : π ∣ (3 : EisensteinInt) := by
    refine ⟨star π, ?_⟩
    rw [mul_star_eq_norm, hnorm]; rfl
  rw [three_eq_mul_sq] at hdvd3
  have hdvd_sq : π ∣ (1 + (ω : EisensteinInt)) ^ 2 := by
    have hunit : IsUnit (-(ω : EisensteinInt) ^ 2) := by
      rw [← mem_unitFinset_iff_isUnit]; decide
    rw [← hunit.unit_spec] at hdvd3
    exact Units.dvd_mul_left.mp hdvd3
  exact hπ_prime.associated_of_dvd prime_one_add_omega (hπ_prime.dvd_of_dvd_pow hdvd_sq)

/-- Every rational prime $q \equiv 2 \pmod 3$ remains prime in `EisensteinInt`. -/
theorem prime_intCast_of_mod_three_eq_two {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2) :
    Prime (q : EisensteinInt) := by
  let := isDomain
  let := uniqueFactorizationMonoid
  rw [← irreducible_iff_prime]
  refine ⟨?_, fun a b hab ↦ ?_⟩
  · rw [← natNorm_eq_one_iff, natNorm_natCast]
    have := hq.two_le; nlinarith
  · have hnorm : (natNorm a) * (natNorm b) = q ^ 2 := by
      rw [← map_mul, ← hab, natNorm_natCast]
    have hcases : (natNorm a = 1 ∧ natNorm b = q ^ 2) ∨
        (natNorm a = q ∧ natNorm b = q) ∨ (natNorm a = q ^ 2 ∧ natNorm b = 1) := by
      have ha_dvd : natNorm a ∣ q ^ 2 := ⟨natNorm b, hnorm.symm⟩
      rcases (Nat.dvd_prime_pow hq).mp ha_dvd with ⟨i, hi, hai⟩
      have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi_cases with rfl | rfl | rfl
      · rw [pow_zero] at hai; left
        exact ⟨hai, by rw [hai, one_mul] at hnorm; exact hnorm⟩
      · rw [pow_one] at hai; right; left
        have hb_eq : natNorm b = q := by
          have : q * natNorm b = q * q := by linarith [hai ▸ hnorm, sq q]
          exact Nat.mul_left_cancel hq.pos this
        exact ⟨hai, hb_eq⟩
      · right; right
        have hb_eq : natNorm b = 1 := by
          have : q ^ 2 * natNorm b = q ^ 2 * 1 := by linarith [hai ▸ hnorm]
          exact Nat.mul_left_cancel (pow_pos hq.pos 2) this
        exact ⟨hai, hb_eq⟩
    rcases hcases with ⟨ha1, _⟩ | ⟨haq, _⟩ | ⟨_, hb1⟩
    · exact Or.inl (natNorm_eq_one_iff.mp ha1)
    · exfalso
      have h4 : (2 * a.re + a.im) ^ 2 + 3 * a.im ^ 2 = 4 * (q : ℤ) := by
        have han : a.norm = (q : ℤ) := by rw [← coe_natNorm, haq]
        linarith [four_mul_norm_eq a]
      have hmod : ((2 * a.re + a.im) ^ 2) % 3 = (4 * (q : ℤ)) % 3 := by omega
      have hq_mod : (4 * (q : ℤ)) % 3 = 2 := by omega
      have hsq_mod : ∀ t : ℤ, (t ^ 2) % 3 ≠ 2 := fun t ↦ by
        have hmod3 : (t ^ 2) % 3 = ((t % 3) ^ 2) % 3 := by simp [sq, Int.mul_emod]
        have ht : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
        rcases ht with h0 | h1 | h2
        · simp [hmod3, h0]
        · simp [hmod3, h1]
        · simp [hmod3, h2]
      exact hsq_mod (2 * a.re + a.im) (hmod.trans hq_mod)
    · exact Or.inr (natNorm_eq_one_iff.mp hb1)

private lemma not_associated_star_of_prime_norm {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    {ρ : EisensteinInt} (hρ : ρ.norm = p) : ¬ Associated ρ (star ρ) := by
  rintro ⟨u, hu⟩
  have hu_mem : u.val ∈ unitFinset := mem_unitFinset_iff_isUnit.mpr u.isUnit
  have hp_sq : ∀ t : ℤ, (p : ℤ) ≠ t ^ 2 := fun t hpt ↦ by
    exact hp.not_isSquare ⟨t.natAbs, by zify; rw [← sq, sq_abs]; exact hpt⟩
  have hp_3sq : ∀ t : ℤ, (p : ℤ) ≠ 3 * t ^ 2 := fun t _ ↦ by omega
  have hnorm_eq : (p : ℤ) = ρ.re ^ 2 + ρ.re * ρ.im + ρ.im ^ 2 := by
    rw [← hρ, norm_eq]
  simp only [unitFinset_def, Finset.mem_insert, Finset.mem_singleton] at hu_mem
  rcases hu_mem with hu1 | hu1 | hu1 | hu1 | hu1 | hu1
  · have him : ρ.im = 0 := by
      simpa [hu1] using congr_arg QuadraticAlgebra.re hu
    exact hp_sq ρ.re (by rw [hnorm_eq, him]; ring)
  · have hre : -ρ.re = ρ.re + ρ.im := by
      simpa [hu1] using congr_arg QuadraticAlgebra.re hu
    have him : ρ.im = -2 * ρ.re := by omega
    exact hp_3sq ρ.re (by rw [hnorm_eq, him]; ring)
  · have him : ρ.re + ρ.im = -ρ.im := by
      simpa [hu1] using congr_arg QuadraticAlgebra.im hu
    have hre : ρ.re = -2 * ρ.im := by omega
    exact hp_3sq ρ.im (by rw [hnorm_eq, hre]; ring)
  · have him : -(ρ.re + ρ.im) = -ρ.im := by
      simpa [hu1] using congr_arg QuadraticAlgebra.im hu
    have hre : ρ.re = 0 := by omega
    exact hp_sq ρ.im (by rw [hnorm_eq, hre]; ring)
  · have him : ρ.re = -ρ.im := by
      have := congr_arg QuadraticAlgebra.im hu
      rw [hu1, omega_sq] at this; simp at this; linarith
    exact hp_sq ρ.im (by rw [hnorm_eq, him]; ring)
  · have him : -ρ.re = -ρ.im := by
      have := congr_arg QuadraticAlgebra.im hu
      rw [hu1, omega_sq] at this; simp at this; linarith
    have hreq : ρ.re = ρ.im := by omega
    exact hp_3sq ρ.im (by rw [hnorm_eq, hreq]; ring)

/-- Every rational prime $p \equiv 1 \pmod 3$ splits in `EisensteinInt` as $p = \rho \bar{\rho}$
where $\rho$ and $\bar{\rho}$ are non-associated primes of norm $p$. -/
theorem exists_prime_splitting_of_mod_three_eq_one {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ ρ : EisensteinInt, Prime ρ ∧ ρ.norm = p ∧
      (p : EisensteinInt) = ρ * star ρ ∧ ¬ Associated ρ (star ρ) := by
  let := isDomain
  let := uniqueFactorizationMonoid
  have : Fact p.Prime := ⟨hp⟩
  have h3_dvd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]; omega
  obtain ⟨u, hu_ord⟩ := exists_prime_orderOf_dvd_card 3 h3_dvd
  have hu3 : (u : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hu_ord, pow_orderOf_eq_one, Units.val_one]
  have hu1 : (u : ZMod p) ≠ 1 := by
    intro h
    have h1 : orderOf u = 1 := orderOf_eq_one_iff.mpr (Units.ext h)
    omega
  have hquad : (u : ZMod p) ^ 2 + (u : ZMod p) + 1 = 0 := by
    have hfac : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1) = 0 := by
      linear_combination hu3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hu1)
  let c : ℤ := ((u : ZMod p).val : ℤ)
  have hc_dvd : (p : ℤ) ∣ c ^ 2 + c + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [c]
    simpa using hquad
  let α : EisensteinInt := ⟨c, 1⟩
  have hα_norm : α.norm = c ^ 2 + c + 1 := by rw [norm_mk]; ring
  have hp_dvd_α : (p : EisensteinInt) ∣ α * star α := by
    rw [mul_star_eq_norm, hα_norm]
    rcases hc_dvd with ⟨k, hk⟩
    exact ⟨(k : EisensteinInt), by exact_mod_cast hk⟩
  have hp_not_dvd_α : ¬ ((p : EisensteinInt) ∣ α) := by
    rintro ⟨w, hw⟩
    have him : (1 : ℤ) = (p : ℤ) * w.im := by
      have := congr_arg QuadraticAlgebra.im hw
      simpa [α] using this
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    rcases Int.eq_one_or_neg_one_of_mul_eq_one him.symm with h | h <;> omega
  have hp_not_prime : ¬ Prime (p : EisensteinInt) := by
    intro hp_prime
    rcases hp_prime.dvd_or_dvd hp_dvd_α with h1 | h2
    · exact hp_not_dvd_α h1
    · rcases h2 with ⟨w, hw⟩
      exact hp_not_dvd_α ⟨star w, by
        have := congr_arg star hw
        simpa [star_mul, mul_comm] using this⟩
  have hp_ne_zero : (p : EisensteinInt) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_not_unit : ¬ IsUnit (p : EisensteinInt) := by
    rw [← natNorm_eq_one_iff, natNorm_natCast]
    have := hp.two_le; nlinarith
  obtain ⟨ρ, hρ_fac⟩ := UniqueFactorizationMonoid.exists_mem_factors hp_ne_zero hp_not_unit
  have hρ_prime : Prime ρ :=
    UniqueFactorizationMonoid.prime_of_factor ρ hρ_fac
  have hρ_dvd : ρ ∣ (p : EisensteinInt) :=
    UniqueFactorizationMonoid.dvd_of_mem_factors hρ_fac
  rcases hρ_dvd with ⟨β, hβ⟩
  have hnorm_prod : natNorm ρ * natNorm β = p ^ 2 := by
    rw [← map_mul, ← hβ, natNorm_natCast]
  have hρ_ne_one : natNorm ρ ≠ 1 := by
    rw [ne_eq, natNorm_eq_one_iff]; exact hρ_prime.not_isUnit
  have hβ_ne_one : natNorm β ≠ 1 := by
    intro hβ1
    have hβ_unit : IsUnit β := natNorm_eq_one_iff.mp hβ1
    have hassoc : Associated ρ (p : EisensteinInt) :=
      ⟨hβ_unit.unit, by rw [hβ, IsUnit.unit_spec, mul_comm]⟩
    exact hp_not_prime (hassoc.prime_iff.mp hρ_prime)
  have hρ_natNorm : natNorm ρ = p := by
    rcases (Nat.dvd_prime_pow hp).mp ⟨natNorm β, hnorm_prod.symm⟩ with ⟨i, hi, hri⟩
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi_cases with rfl | rfl | rfl
    · rw [pow_zero] at hri; exact absurd hri hρ_ne_one
    · rw [pow_one] at hri; exact hri
    · exfalso
      have : p ^ 2 * natNorm β = p ^ 2 * 1 := by linarith [hri ▸ hnorm_prod]
      exact hβ_ne_one (Nat.mul_left_cancel (pow_pos hp.pos 2) this)
  have hρ_norm : ρ.norm = p := by
    rw [← coe_natNorm, hρ_natNorm]
  have hp_eq : (p : EisensteinInt) = ρ * star ρ := by
    rw [mul_star_eq_norm, hρ_norm]; rfl
  exact ⟨ρ, hρ_prime, hρ_norm, hp_eq, not_associated_star_of_prime_norm hp hp3 hρ_norm⟩

/-- Converse classification: every prime $\pi \in \mathbb{Z}[\omega]$ is associated to $1 + \omega$,
or associated to an inert prime $q \equiv 2 \pmod 3$, or has prime norm $p \equiv 1 \pmod 3$. -/
theorem prime_classification {π : EisensteinInt} (hπ : Prime π) :
    Associated π (1 + ω) ∨
      (∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ Associated π q) ∨
      (∃ p : ℕ, p.Prime ∧ p % 3 = 1 ∧ π.norm = p) := by
  let := isDomain
  let := uniqueFactorizationMonoid
  have hπ_norm_gt : 1 < natNorm π := by
    have h0 : natNorm π ≠ 0 := by
      rw [ne_eq, natNorm_eq_zero_iff]; exact hπ.ne_zero
    have h1 : natNorm π ≠ 1 := by
      rw [ne_eq, natNorm_eq_one_iff]; exact hπ.not_isUnit
    omega
  have hex_prime_dvd : ∃ r : ℕ, r.Prime ∧ π ∣ (r : EisensteinInt) := by
    have hdvd_norm : π ∣ ((natNorm π : ℕ) : EisensteinInt) := by
      refine ⟨star π, ?_⟩
      rw [mul_star_eq_norm, ← coe_natNorm, Int.cast_natCast]
    suffices hrec : ∀ m : ℕ, 1 < m → π ∣ (m : EisensteinInt) →
        ∃ r : ℕ, r.Prime ∧ π ∣ (r : EisensteinInt) from
      hrec (natNorm π) hπ_norm_gt hdvd_norm
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm1 hdvd
      obtain ⟨r, hr_prime, k, rfl⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      rw [Nat.cast_mul] at hdvd
      rcases hπ.dvd_or_dvd hdvd with hπr | hπk
      · exact ⟨r, hr_prime, hπr⟩
      · have hk1 : 1 < k := by
          by_contra hk_le
          have hk_cases : k = 0 ∨ k = 1 := by omega
          rcases hk_cases with rfl | rfl
          · omega
          · simp only [Nat.cast_one] at hπk
            exact hπ.not_isUnit (isUnit_of_dvd_one hπk)
        exact ih k (by nlinarith [hr_prime.two_le]) hk1 hπk
  obtain ⟨r, hr_prime, hπ_dvd_r⟩ := hex_prime_dvd
  have hr_mod : r = 3 ∨ r % 3 = 2 ∨ r % 3 = 1 := by
    have : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases this with h0 | h1 | h2
    · left
      exact ((hr_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left
        (by decide)).symm
    · right; right; exact h1
    · right; left; exact h2
  rcases hr_mod with rfl | hr2 | hr1
  · change π ∣ (3 : EisensteinInt) at hπ_dvd_r
    rw [three_eq_mul_sq] at hπ_dvd_r
    have hunit : IsUnit (-(ω : EisensteinInt) ^ 2) := by
      rw [← mem_unitFinset_iff_isUnit]; decide
    rw [← hunit.unit_spec] at hπ_dvd_r
    have hdvd_sq : π ∣ (1 + (ω : EisensteinInt)) ^ 2 := Units.dvd_mul_left.mp hπ_dvd_r
    exact Or.inl (hπ.associated_of_dvd prime_one_add_omega (hπ.dvd_of_dvd_pow hdvd_sq))
  · right; left
    have hq_prime := prime_intCast_of_mod_three_eq_two hr_prime hr2
    exact ⟨r, hr_prime, hr2, hπ.associated_of_dvd hq_prime hπ_dvd_r⟩
  · right; right
    obtain ⟨ρ, hρ_prime, hρ_norm, hr_eq, _⟩ :=
      exists_prime_splitting_of_mod_three_eq_one hr_prime hr1
    rw [hr_eq] at hπ_dvd_r
    rcases hπ.dvd_or_dvd hπ_dvd_r with h1 | h2
    · have hassoc := hπ.associated_of_dvd hρ_prime h1
      have hnat : natNorm π = natNorm ρ := by
        rcases hassoc with ⟨u, hu⟩
        rw [← hu, map_mul, natNorm_eq_one_iff.mpr u.isUnit, mul_one]
      refine ⟨r, hr_prime, hr1, ?_⟩
      rw [← coe_natNorm, hnat, coe_natNorm, hρ_norm]
    · have hstar_prime : Prime (star ρ) := by
        have hsn : natNorm (star ρ) = r := by
          rw [← Int.ofNat_inj, coe_natNorm, norm_star, hρ_norm]
        exact prime_of_prime_natNorm (hsn ▸ hr_prime)
      have hassoc := hπ.associated_of_dvd hstar_prime h2
      have hnat : natNorm π = natNorm (star ρ) := by
        rcases hassoc with ⟨u, hu⟩
        rw [← hu, map_mul, natNorm_eq_one_iff.mpr u.isUnit, mul_one]
      refine ⟨r, hr_prime, hr1, ?_⟩
      rw [← coe_natNorm, hnat, coe_natNorm, norm_star, hρ_norm]

end EisensteinInt

end QuadraticAlgebra
