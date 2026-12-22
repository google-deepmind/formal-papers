module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Minpoly.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.FiniteAbelian.Duality
import TauCeti.FieldTheory.Finite.Minpoly.Orbit
import TauCeti.Algebra.GroupWithZero.Basic

/-!
# Frobenius Orbits, Relative Norms, Orbit Pairings, and Discrete Fourier Orthogonality

General finite-field Frobenius orbit, relative norm, character pairing, and discrete Fourier
orthogonality theory on commutative monoids and finite commutative groups, bridging to
`TauCeti.FieldTheory.Finite.MinpolyOrbit` and
`Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality`.

## Main declarations

* `FiniteField.frobeniusPow`, `FiniteField.dualFrobeniusPow`, `FiniteField.frobeniusNorm`,
  `FiniteField.dualFrobeniusNorm`: Frobenius power maps, relative norms, product expansion, and
  fixed-point power laws.
* `FiniteField.frobeniusOrbit`, `FiniteField.frobeniusOrbitDeg`,
  `FiniteField.dualFrobeniusOrbit`, `FiniteField.dualFrobeniusOrbitDeg`,
  `FiniteField.sum_range_pow_pow_eq_nsmul_sum_frobeniusOrbit`,
  `FiniteField.frobeniusOrbitDeg_eq_natDegree_minpoly`, `FiniteField.IsFrobeniusOrbitPoly`:
  Frobenius orbits, degrees, periodicity, orbit folding, `MinpolyOrbit` bridge, and orbit
  polynomials.
* `FiniteField.frobeniusOrbitPairing`, `FiniteField.frobeniusOrbitPairing_symm`:
  $F$-invariant orbit pairing, representative independence, symmetry, and normalization.
* `MonoidHom.finGroup_star_apply`, `FiniteField.mulCharEquivAddChar`,
  `FiniteField.sum_star_mul_apply_eq_ite`, `FiniteField.sum_monoidHom_star_mul_eq_ite`,
  `FiniteField.frobeniusFourier`, `FiniteField.sum_frobeniusFourier_eq`,
  `FiniteField.frobeniusFourier_inner_eq`, `FiniteField.frobeniusFourier_cross_inner_eq`,
  `FiniteField.exists_mulEquiv_dual_comm_frobeniusPow`, `FiniteField.frobeniusOrbitEquivDual`:
  character orthogonality, discrete Fourier transform/inversion, sesquilinear orbit
  diagonalization, cross-pairing, and Frobenius-equivariant duality.
-/

public section

open scoped BigOperators
open Polynomial

namespace FiniteField

/-! ### 1. Frobenius Power Map, Relative Norm, and Dual Homomorphisms -/

section FrobeniusPowAndNorm

variable {M : Type*} [CommMonoid M]

/-- The `q`-power Frobenius endomorphism `x ↦ x ^ q` on a commutative monoid `M`. -/
def frobeniusPow (q : ℕ) : M →* M := powMonoidHom q

theorem frobeniusPow_def (q : ℕ) : (frobeniusPow q : M →* M) = powMonoidHom q := by rfl

@[simp, grind =] theorem frobeniusPow_apply (q : ℕ) (x : M) : frobeniusPow q x = x ^ q := by rfl

@[simp] theorem frobeniusPow_iterate (q k : ℕ) (x : M) : (frobeniusPow q)^[k] x = x ^ (q ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, frobeniusPow_apply, ← pow_mul, pow_succ]

/-- Transpose Frobenius endomorphism on `M →* ℂ`, sending `ξ ↦ (x ↦ ξ (x ^ q))`. -/
def dualFrobeniusPow (q : ℕ) : (M →* ℂ) →* (M →* ℂ) where
  toFun ξ := ξ.comp (frobeniusPow q)
  map_one' := by ext x; simp
  map_mul' _ _ := by ext x; simp

theorem dualFrobeniusPow_def (q : ℕ) (ξ : M →* ℂ) :
    dualFrobeniusPow q ξ = ξ.comp (frobeniusPow q) := by rfl

@[simp, grind =] theorem dualFrobeniusPow_apply (q : ℕ) (ξ : M →* ℂ) (x : M) :
    dualFrobeniusPow q ξ x = ξ (x ^ q) := by rfl

/-- On complex characters `M →* ℂ`, `dualFrobeniusPow q` agrees with the pointwise `q`-th power. -/
theorem dualFrobeniusPow_eq_pow (q : ℕ) (ξ : M →* ℂ) : dualFrobeniusPow q ξ = ξ ^ q := by
  ext x; simp [MonoidHom.pow_apply, map_pow]

@[simp] theorem dualFrobeniusPow_iterate (q k : ℕ) (ξ : M →* ℂ) :
    (dualFrobeniusPow q)^[k] ξ = ξ ^ (q ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, dualFrobeniusPow_eq_pow, ← pow_mul, pow_succ]

theorem dualFrobeniusPow_iterate_apply (q k : ℕ) (ξ : M →* ℂ) (x : M) :
    (dualFrobeniusPow q)^[k] ξ x = ξ (x ^ (q ^ k)) := by
  rw [dualFrobeniusPow_iterate, MonoidHom.pow_apply, map_pow]

/-- If `∀ x : M, x ^ (q ^ n) = x` (`0 < n`), then `frobeniusPow q` is bijective on `M`. -/
theorem bijective_frobeniusPow_of_pow_eq_self {q n : ℕ} (hn : 0 < n)
    (hM : ∀ x : M, x ^ (q ^ n) = x) : Function.Bijective (frobeniusPow (M := M) q) :=
  Function.bijective_iff_has_inverse.mpr ⟨(frobeniusPow q)^[n - 1],
    fun x ↦ by
      rw [← Function.iterate_succ_apply (frobeniusPow q) (n - 1) x, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hn, frobeniusPow_iterate, hM x],
    fun x ↦ by
      rw [← Function.iterate_succ_apply' (frobeniusPow q) (n - 1) x, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hn, frobeniusPow_iterate, hM x]⟩

/-- If `∀ x : M, x ^ (q ^ n) = x` (`0 < n`), then `dualFrobeniusPow q` is bijective on `M →* ℂ`. -/
theorem bijective_dualFrobeniusPow_of_pow_eq_self {q n : ℕ} (hn : 0 < n)
    (hM : ∀ x : M, x ^ (q ^ n) = x) : Function.Bijective (dualFrobeniusPow (M := M) q) := by
  rw [show (⇑(dualFrobeniusPow (M := M) q)) = ⇑(frobeniusPow (M := M →* ℂ) q) from
    funext fun ξ ↦ dualFrobeniusPow_eq_pow q ξ]
  exact bijective_frobeniusPow_of_pow_eq_self hn fun ξ ↦ by
    ext x; rw [MonoidHom.pow_apply, ← map_pow, hM x]

/-- Relative Frobenius norm `x ↦ x ^ ((q ^ n - 1) / (q ^ m - 1))` on a commutative monoid `M`. -/
def frobeniusNorm (q n m : ℕ) : M →* M := powMonoidHom ((q ^ n - 1) / (q ^ m - 1))

theorem frobeniusNorm_def (q n m : ℕ) :
    (frobeniusNorm q n m : M →* M) = powMonoidHom ((q ^ n - 1) / (q ^ m - 1)) := by rfl

@[simp, grind =] theorem frobeniusNorm_apply (q n m : ℕ) (x : M) :
    frobeniusNorm q n m x = x ^ ((q ^ n - 1) / (q ^ m - 1)) := by rfl

/-- Transpose relative Frobenius norm on `M →* ℂ`, sending `ξ ↦ ξ.comp (frobeniusNorm q n m)`. -/
def dualFrobeniusNorm (q n m : ℕ) : (M →* ℂ) →* (M →* ℂ) where
  toFun ξ := ξ.comp (frobeniusNorm q n m)
  map_one' := by ext x; simp
  map_mul' _ _ := by ext x; simp

theorem dualFrobeniusNorm_def (q n m : ℕ) (ξ : M →* ℂ) :
    dualFrobeniusNorm q n m ξ = ξ.comp (frobeniusNorm q n m) := by rfl

@[simp, grind =] theorem dualFrobeniusNorm_apply (q n m : ℕ) (ξ : M →* ℂ) (x : M) :
    dualFrobeniusNorm q n m ξ x = ξ (frobeniusNorm q n m x) := by rfl

/-- Divisibility of Mersenne-type exponents: if `m ∣ n`, then `(q ^ m - 1) ∣ (q ^ n - 1)`. -/
theorem pow_sub_one_dvd_pow_sub_one {q n m : ℕ} (hdvd : m ∣ n) : (q ^ m - 1) ∣ (q ^ n - 1) := by
  rcases hdvd with ⟨k, rfl⟩
  simpa only [pow_mul, one_pow] using Nat.sub_dvd_pow_sub_pow (q ^ m) 1 k

private lemma geomSum_mul_sub_one {a : ℕ} (ha : 1 ≤ a) (r : ℕ) :
    (∑ i ∈ Finset.range r, a ^ i) * (a - 1) = a ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have h1 : 1 ≤ a ^ r := Nat.one_le_pow r a ha
    have h2 : a ^ r ≤ a ^ (r + 1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ ha
    zify [ha, h1, h2, Nat.one_le_pow (r + 1) a ha]; ring

private lemma pow_sub_one_div_eq_geomSum {q n m : ℕ} (hq : 1 < q) (hm : 0 < m) (hdvd : m ∣ n) :
    (q ^ n - 1) / (q ^ m - 1) = ∑ i ∈ Finset.range (n / m), q ^ (m * i) := by
  have hqm : 1 < q ^ m := one_lt_pow₀ hq hm.ne'
  have hmul : (∑ i ∈ Finset.range (n / m), q ^ (m * i)) * (q ^ m - 1) = q ^ n - 1 := by
    rw [Finset.sum_congr rfl fun i _ ↦ pow_mul q m i,
      geomSum_mul_sub_one (le_of_lt hqm) (n / m), ← pow_mul, Nat.mul_div_cancel' hdvd]
  rw [← hmul, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hqm)]

/-- Product expansion of the relative Frobenius norm for `1 < q`, `0 < m`, and `m ∣ n`. -/
theorem frobeniusNorm_eq_prod {q n m : ℕ} (hq : 1 < q) (hm : 0 < m) (hdvd : m ∣ n) (x : M) :
    frobeniusNorm q n m x = ∏ i ∈ Finset.range (n / m), x ^ (q ^ (m * i)) := by
  rw [frobeniusNorm_apply, pow_sub_one_div_eq_geomSum hq hm hdvd, Finset.prod_pow_eq_pow_sum]

/-- Raising `frobeniusNorm q n m x` to `q ^ m - 1` yields `x ^ (q ^ n - 1)` whenever `m ∣ n`. -/
theorem frobeniusNorm_pow_sub_one {q n m : ℕ} (hdvd : m ∣ n) (x : M) :
    (frobeniusNorm q n m x) ^ (q ^ m - 1) = x ^ (q ^ n - 1) := by
  rw [frobeniusNorm_apply, ← pow_mul, Nat.div_mul_cancel (pow_sub_one_dvd_pow_sub_one hdvd)]

private lemma pow_pow_mul_eq_self_of_pow_eq_self {q m : ℕ} {x : M}
    (hx : x ^ (q ^ m) = x) (i : ℕ) : x ^ (q ^ (m * i)) = x := by
  induction i with
  | zero => simp
  | succ i ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hx]

/-- On `q ^ m`-fixed elements (`x ^ (q ^ m) = x`), `frobeniusNorm q n m x = x ^ (n / m)`. -/
theorem frobeniusNorm_of_pow_eq_self {q n m : ℕ} (hq : 1 < q) (hm : 0 < m) (hdvd : m ∣ n)
    {x : M} (hx : x ^ (q ^ m) = x) : frobeniusNorm q n m x = x ^ (n / m) := by
  rw [frobeniusNorm_eq_prod hq hm hdvd,
    Finset.prod_congr rfl fun i _ ↦ pow_pow_mul_eq_self_of_pow_eq_self hx i]; simp

/-- On `q ^ m`-fixed elements, `dualFrobeniusNorm q n m ξ x = (ξ x) ^ (n / m)`. -/
theorem dualFrobeniusNorm_apply_of_pow_eq_self {q n m : ℕ} (hq : 1 < q) (hm : 0 < m)
    (hdvd : m ∣ n) (ξ : M →* ℂ) {x : M} (hx : x ^ (q ^ m) = x) :
    dualFrobeniusNorm q n m ξ x = (ξ x) ^ (n / m) := by
  rw [dualFrobeniusNorm_apply, frobeniusNorm_of_pow_eq_self hq hm hdvd hx, map_pow]

end FrobeniusPowAndNorm

/-! ### 2. Frobenius Orbits, Orbit Folding, `MinpolyOrbit` Bridge, and Orbit Polynomials -/

section FrobeniusOrbits

variable {M : Type*} [CommMonoid M]

/-- The level-`n` Frobenius orbit `{x ^ (q ^ k) | 0 ≤ k < n}` of `x` in a commutative monoid `M`. -/
noncomputable def frobeniusOrbit (q n : ℕ) (x : M) : Finset M :=
  let _ := Classical.decEq M; (Finset.range n).image (fun k ↦ x ^ (q ^ k))

theorem frobeniusOrbit_def (q n : ℕ) (x : M) :
    frobeniusOrbit q n x = let _ := Classical.decEq M
      (Finset.range n).image (fun k ↦ x ^ (q ^ k)) := by rfl

@[simp, grind =] theorem mem_frobeniusOrbit {q n : ℕ} {x y : M} :
    y ∈ frobeniusOrbit q n x ↔ ∃ k < n, x ^ (q ^ k) = y := by classical simp [frobeniusOrbit]

theorem self_mem_frobeniusOrbit {q n : ℕ} (hn : 0 < n) (x : M) : x ∈ frobeniusOrbit q n x :=
  mem_frobeniusOrbit.mpr ⟨0, hn, by simp⟩

/-- The cardinality `|(frobeniusOrbit q n x)|`, called the Frobenius orbit degree of `x`. -/
noncomputable def frobeniusOrbitDeg (q n : ℕ) (x : M) : ℕ := (frobeniusOrbit q n x).card

theorem frobeniusOrbitDeg_def (q n : ℕ) (x : M) :
    frobeniusOrbitDeg q n x = (frobeniusOrbit q n x).card := by rfl

/-- For `0 < n`, every element has positive Frobenius orbit degree. -/
theorem frobeniusOrbitDeg_pos {q n : ℕ} (hn : 0 < n) (x : M) : 0 < frobeniusOrbitDeg q n x :=
  Finset.card_pos.mpr ⟨x, self_mem_frobeniusOrbit hn x⟩

private lemma pow_pow_mod_eq_of_pow_eq_self {q d : ℕ} {x : M}
    (hx : x ^ (q ^ d) = x) (k : ℕ) : x ^ (q ^ (k % d)) = x ^ (q ^ k) := by
  conv_rhs => rw [← Nat.div_add_mod k d]
  rw [pow_add, pow_mul, pow_pow_mul_eq_self_of_pow_eq_self hx]

private lemma frobenius_period_spec {q n : ℕ} (hn : 0 < n) {x : M} (hx : x ^ (q ^ n) = x) :
    let d := frobeniusOrbitDeg q n x
    0 < d ∧ d ∣ n ∧ (∀ k : ℕ, x ^ (q ^ k) = x ↔ d ∣ k) ∧
      Set.InjOn (fun k : ℕ ↦ x ^ (q ^ k)) (Finset.range d : Set ℕ) ∧
      frobeniusOrbit q n x =
        let _ := Classical.decEq M; (Finset.range d).image (fun k ↦ x ^ (q ^ k)) := by
  classical
  have hex : ∃ d : ℕ, 0 < d ∧ x ^ (q ^ d) = x := ⟨n, hn, hx⟩
  set d₀ : ℕ := Nat.find hex
  obtain ⟨hd₀_pos, hd₀_fix⟩ := Nat.find_spec hex
  have hd₀_min : ∀ m < d₀, 0 < m → x ^ (q ^ m) ≠ x := fun m hm hpos hfix ↦
    Nat.find_min hex hm ⟨hpos, hfix⟩
  have hiff : ∀ k : ℕ, x ^ (q ^ k) = x ↔ d₀ ∣ k := fun k ↦
    ⟨fun hk ↦ by_contra fun hndvd ↦ hd₀_min (k % d₀) (Nat.mod_lt k hd₀_pos)
      (Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0))
      ((pow_pow_mod_eq_of_pow_eq_self hd₀_fix k).trans hk),
     fun ⟨m, hm⟩ ↦ hm ▸ pow_pow_mul_eq_self_of_pow_eq_self hd₀_fix m⟩
  have hd₀_dvd : d₀ ∣ n := (hiff n).mp hx
  have hd₀_le : d₀ ≤ n := Nat.le_of_dvd hn hd₀_dvd
  have hlt : ∀ a b : ℕ, a < b → b < d₀ → x ^ (q ^ a) = x ^ (q ^ b) → False := fun a b hab hbd heq ↦
    hd₀_min (b - a) (by omega) (by omega) (by
      have h1 : (x ^ (q ^ a)) ^ (q ^ (n - a)) = x := by
        rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' (by omega), hx]
      have h2 : (x ^ (q ^ b)) ^ (q ^ (n - a)) = x ^ (q ^ (b - a)) := by
        rw [← pow_mul, ← pow_add, show b + (n - a) = n + (b - a) by omega, pow_add, pow_mul, hx]
      rw [← h2, ← heq, h1])
  have hinj : Set.InjOn (fun k : ℕ ↦ x ^ (q ^ k)) (Finset.range d₀ : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim (fun h ↦ hlt i j h hj hij)
      (fun h ↦ hlt j i h hi hij.symm)
  have horb : frobeniusOrbit q n x = (Finset.range d₀).image (fun k ↦ x ^ (q ^ k)) := by
    ext y; simp only [mem_frobeniusOrbit, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨k, _, hk⟩ ↦ ⟨k % d₀, Nat.mod_lt k hd₀_pos,
      (pow_pow_mod_eq_of_pow_eq_self hd₀_fix k).trans hk⟩,
      fun ⟨k, hk, h⟩ ↦ ⟨k, lt_of_lt_of_le hk (Nat.le_of_dvd hn hd₀_dvd), h⟩⟩
  have hdeg : frobeniusOrbitDeg q n x = d₀ := by
    rw [frobeniusOrbitDeg_def, horb, Finset.card_image_of_injOn hinj, Finset.card_range]
  simpa only [hdeg] using ⟨hd₀_pos, hd₀_dvd, hiff, hinj, horb⟩

/-- If `0 < n` and `x ^ (q ^ n) = x`, then `frobeniusOrbitDeg q n x ∣ n`. -/
theorem frobeniusOrbitDeg_dvd {q n : ℕ} (hn : 0 < n) {x : M} (hx : x ^ (q ^ n) = x) :
    frobeniusOrbitDeg q n x ∣ n := (frobenius_period_spec hn hx).2.1

/-- Periodicity characterization: `x ^ (q ^ k) = x ↔ frobeniusOrbitDeg q n x ∣ k`. -/
theorem pow_pow_eq_self_iff_frobeniusOrbitDeg_dvd {q n : ℕ} (hn : 0 < n) {x : M}
    (hx : x ^ (q ^ n) = x) (k : ℕ) : x ^ (q ^ k) = x ↔ frobeniusOrbitDeg q n x ∣ k :=
  (frobenius_period_spec hn hx).2.2.1 k

/-- Every element in the level-`n` Frobenius orbit of a `q ^ n`-fixed element is `q ^ n`-fixed. -/
theorem pow_pow_eq_self_of_mem_frobeniusOrbit {q n : ℕ} {x y : M}
    (hx : x ^ (q ^ n) = x) (hy : y ∈ frobeniusOrbit q n x) : y ^ (q ^ n) = y := by
  rcases mem_frobeniusOrbit.mp hy with ⟨k, _, rfl⟩
  rw [← pow_mul, ← pow_add, Nat.add_comm, pow_add, pow_mul, hx]

/-- Two elements in the same Frobenius orbit generate the same level-`n` Frobenius orbit. -/
theorem frobeniusOrbit_eq_of_mem {q n : ℕ} (hn : 0 < n) {x y : M}
    (hx : x ^ (q ^ n) = x) (hy : y ∈ frobeniusOrbit q n x) :
    frobeniusOrbit q n y = frobeniusOrbit q n x := by
  rcases mem_frobeniusOrbit.mp hy with ⟨r, hr, rfl⟩
  have hfix := pow_pow_eq_self_of_mem_frobeniusOrbit hx (mem_frobeniusOrbit.mpr ⟨r, hr, rfl⟩)
  ext z; simp only [mem_frobeniusOrbit]
  refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨(r + k) % n, Nat.mod_lt _ hn, ?_⟩,
    fun ⟨k, _, hk⟩ ↦ ⟨(n - r + k) % n, Nat.mod_lt _ hn, ?_⟩⟩
  · rw [pow_pow_mod_eq_of_pow_eq_self hx (r + k), pow_add, pow_mul, hk]
  · rw [pow_pow_mod_eq_of_pow_eq_self hfix (n - r + k), ← pow_mul, ← pow_add,
      show r + (n - r + k) = n + k by omega, pow_add, pow_mul, hx, hk]

/-- Symmetry of membership in level-`n` Frobenius orbits when both endpoints are `q ^ n`-fixed. -/
theorem mem_frobeniusOrbit_comm {q n : ℕ} (hn : 0 < n) {x y : M}
    (hx : x ^ (q ^ n) = x) (hy : y ^ (q ^ n) = y) :
    y ∈ frobeniusOrbit q n x ↔ x ∈ frobeniusOrbit q n y :=
  ⟨fun h ↦ by rw [frobeniusOrbit_eq_of_mem hn hx h]; exact self_mem_frobeniusOrbit hn x,
   fun h ↦ by rw [frobeniusOrbit_eq_of_mem hn hy h]; exact self_mem_frobeniusOrbit hn y⟩

/-- Elements in the same level-`n` Frobenius orbit have equal Frobenius orbit degrees. -/
theorem frobeniusOrbitDeg_eq_of_mem {q n : ℕ} (hn : 0 < n) {x y : M}
    (hx : x ^ (q ^ n) = x) (hy : y ∈ frobeniusOrbit q n x) :
    frobeniusOrbitDeg q n y = frobeniusOrbitDeg q n x := by
  rw [frobeniusOrbitDeg_def, frobeniusOrbitDeg_def, frobeniusOrbit_eq_of_mem hn hx hy]

/-- **Primal Orbit Folding Identity**: summing `F (x ^ (q ^ j))` over `j < n` repeats the sum over
`frobeniusOrbit q n x` exactly `n / frobeniusOrbitDeg q n x` times. -/
theorem sum_range_pow_pow_eq_nsmul_sum_frobeniusOrbit {A : Type*} [AddCommMonoid A]
    {q n : ℕ} (hn : 0 < n) {x : M} (hx : x ^ (q ^ n) = x) (F : M → A) :
    ∑ j ∈ Finset.range n, F (x ^ (q ^ j)) =
      (n / frobeniusOrbitDeg q n x) • ∑ y ∈ frobeniusOrbit q n x, F y := by
  classical
  obtain ⟨_, hdvd, hiff, hinj, horb⟩ := frobenius_period_spec hn hx
  set d := frobeniusOrbitDeg q n x
  have hfix_d : x ^ (q ^ d) = x := (hiff d).mpr dvd_rfl
  rw [horb, Finset.sum_image hinj]
  have hsplit : ∀ r : ℕ, ∑ j ∈ Finset.range (d * r), F (x ^ (q ^ j)) =
      r • ∑ j ∈ Finset.range d, F (x ^ (q ^ j)) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [mul_add, mul_one, Finset.sum_range_add, ih, add_nsmul, one_nsmul]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
        rw [pow_add, pow_mul, pow_pow_mul_eq_self_of_pow_eq_self hfix_d r])
  conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
  exact hsplit (n / d)

/-- Level-`n` dual Frobenius orbit `{(dualFrobeniusPow q)^[k] ξ | 0 ≤ k < n}` of `ξ : M →* ℂ`. -/
noncomputable def dualFrobeniusOrbit (q n : ℕ) (ξ : M →* ℂ) : Finset (M →* ℂ) :=
  let _ := Classical.decEq (M →* ℂ); (Finset.range n).image (fun k ↦ (dualFrobeniusPow q)^[k] ξ)

theorem dualFrobeniusOrbit_def (q n : ℕ) (ξ : M →* ℂ) :
    dualFrobeniusOrbit q n ξ = let _ := Classical.decEq (M →* ℂ)
      (Finset.range n).image (fun k ↦ (dualFrobeniusPow q)^[k] ξ) := by rfl

theorem dualFrobeniusOrbit_eq_frobeniusOrbit (q n : ℕ) (ξ : M →* ℂ) :
    dualFrobeniusOrbit q n ξ = frobeniusOrbit q n ξ := by
  classical ext η; simp [dualFrobeniusOrbit, frobeniusOrbit, dualFrobeniusPow_iterate]

@[simp, grind =] theorem mem_dualFrobeniusOrbit {q n : ℕ} {ξ η : M →* ℂ} :
    η ∈ dualFrobeniusOrbit q n ξ ↔ ∃ k < n, (dualFrobeniusPow q)^[k] ξ = η := by
  classical simp [dualFrobeniusOrbit]

theorem self_mem_dualFrobeniusOrbit {q n : ℕ} (hn : 0 < n) (ξ : M →* ℂ) :
    ξ ∈ dualFrobeniusOrbit q n ξ :=
  dualFrobeniusOrbit_eq_frobeniusOrbit q n ξ ▸ self_mem_frobeniusOrbit hn ξ

/-- The cardinality `|(dualFrobeniusOrbit q n ξ)|`, called the dual Frobenius orbit degree. -/
noncomputable def dualFrobeniusOrbitDeg (q n : ℕ) (ξ : M →* ℂ) : ℕ :=
  (dualFrobeniusOrbit q n ξ).card

theorem dualFrobeniusOrbitDeg_def (q n : ℕ) (ξ : M →* ℂ) :
    dualFrobeniusOrbitDeg q n ξ = (dualFrobeniusOrbit q n ξ).card := by rfl

theorem dualFrobeniusOrbitDeg_eq_frobeniusOrbitDeg (q n : ℕ) (ξ : M →* ℂ) :
    dualFrobeniusOrbitDeg q n ξ = frobeniusOrbitDeg q n ξ := by
  rw [dualFrobeniusOrbitDeg_def, frobeniusOrbitDeg_def, dualFrobeniusOrbit_eq_frobeniusOrbit]

theorem dualFrobeniusOrbitDeg_pos {q n : ℕ} (hn : 0 < n) (ξ : M →* ℂ) :
    0 < dualFrobeniusOrbitDeg q n ξ :=
  dualFrobeniusOrbitDeg_eq_frobeniusOrbitDeg q n ξ ▸ frobeniusOrbitDeg_pos hn ξ

theorem dualFrobeniusOrbitDeg_dvd {q n : ℕ} (hn : 0 < n) {ξ : M →* ℂ}
    (hξ : (dualFrobeniusPow q)^[n] ξ = ξ) : dualFrobeniusOrbitDeg q n ξ ∣ n :=
  dualFrobeniusOrbitDeg_eq_frobeniusOrbitDeg q n ξ ▸
    frobeniusOrbitDeg_dvd hn (dualFrobeniusPow_iterate q n ξ ▸ hξ)

theorem dualFrobeniusOrbit_eq_of_mem {q n : ℕ} (hn : 0 < n) {ξ η : M →* ℂ}
    (hξ : (dualFrobeniusPow q)^[n] ξ = ξ) (hη : η ∈ dualFrobeniusOrbit q n ξ) :
    dualFrobeniusOrbit q n η = dualFrobeniusOrbit q n ξ := by
  simp only [dualFrobeniusOrbit_eq_frobeniusOrbit] at hη ⊢
  exact frobeniusOrbit_eq_of_mem hn (dualFrobeniusPow_iterate q n ξ ▸ hξ) hη

/-- **Dual Orbit Folding Identity**: summing `F ((dualFrobeniusPow q)^[j] ξ)` over `j < n`
repeats the sum over `dualFrobeniusOrbit q n ξ` exactly `n / dualFrobeniusOrbitDeg q n ξ` times. -/
theorem sum_range_dualFrobeniusPow_eq_nsmul_sum_dualFrobeniusOrbit {A : Type*} [AddCommMonoid A]
    {q n : ℕ} (hn : 0 < n) {ξ : M →* ℂ} (hξ : (dualFrobeniusPow q)^[n] ξ = ξ)
    (F : (M →* ℂ) → A) :
    ∑ j ∈ Finset.range n, F ((dualFrobeniusPow q)^[j] ξ) =
      (n / dualFrobeniusOrbitDeg q n ξ) • ∑ η ∈ dualFrobeniusOrbit q n ξ, F η := by
  rw [dualFrobeniusOrbit_eq_frobeniusOrbit, dualFrobeniusOrbitDeg_eq_frobeniusOrbitDeg]
  simpa only [dualFrobeniusPow_iterate] using
    sum_range_pow_pow_eq_nsmul_sum_frobeniusOrbit hn (dualFrobeniusPow_iterate q n ξ ▸ hξ) F

end FrobeniusOrbits

section MinpolyOrbitBridge

/-- **Bridge to `TauCeti.FiniteField.MinpolyOrbit`**: for a finite field `K`, an arbitrary field
extension `E / K`, and `x : E` with `x ^ (Nat.card K ^ n) = x` (`0 < n`),
`frobeniusOrbitDeg (Nat.card K) n x = (minpoly K x).natDegree`. -/
theorem frobeniusOrbitDeg_eq_natDegree_minpoly {K E : Type*} [Field K] [Finite K] [Field E]
    [Algebra K E] {n : ℕ} (hn : 0 < n) {x : E} (hx : x ^ (Nat.card K ^ n) = x) :
    frobeniusOrbitDeg (Nat.card K) n x = (minpoly K x).natDegree := by
  let _ := Fintype.ofFinite K
  have hmonic : (X ^ (Nat.card K ^ n) - X : K[X]).Monic := by
    refine Monic.sub_of_left (monic_X_pow (Nat.card K ^ n)) ?_
    rw [degree_X, degree_X_pow]
    exact_mod_cast one_lt_pow₀ (Finite.one_lt_card (α := K)) hn.ne'
  have hx_int : IsIntegral K x :=
    ⟨X ^ (Nat.card K ^ n) - X, hmonic, by simp [-Nat.card_eq_fintype_card, hx]⟩
  have hd_fix_min : x ^ (Nat.card K ^ (minpoly K x).natDegree) = x := by
    simpa [Nat.card_eq_fintype_card] using
      TauCeti.FiniteField.pow_card_pow_natDegree_minpoly K hx_int
  have h1 := (pow_pow_eq_self_iff_frobeniusOrbitDeg_dvd hn hx _).mp hd_fix_min
  have hfix_orb := (pow_pow_eq_self_iff_frobeniusOrbitDeg_dvd hn hx _).mpr dvd_rfl
  have hdvd_poly : minpoly K x ∣ X ^ (Nat.card K ^ frobeniusOrbitDeg (Nat.card K) n x) - X :=
    minpoly.dvd K x (by simp [-Nat.card_eq_fintype_card, hfix_orb])
  exact Nat.dvd_antisymm h1
    ((minpoly.irreducible hx_int).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr hdvd_poly)

/-- Unit-group specialization: for `x : Eˣ` with `(x : E) ^ (Nat.card K ^ n) = x` (`0 < n`),
`frobeniusOrbitDeg (Nat.card K) n x = (minpoly K (x : E)).natDegree`. -/
theorem frobeniusOrbitDeg_units_eq_natDegree_minpoly {K E : Type*} [Field K] [Finite K] [Field E]
    [Algebra K E] {n : ℕ} (hn : 0 < n) {x : Eˣ} (hx : (x : E) ^ (Nat.card K ^ n) = x) :
    frobeniusOrbitDeg (Nat.card K) n x = (minpoly K (x : E)).natDegree := by
  classical
  have himg : (frobeniusOrbit (Nat.card K) n x).image Units.val =
      frobeniusOrbit (Nat.card K) n (x : E) := by
    ext y; simp only [Finset.mem_image, mem_frobeniusOrbit]
    exact ⟨fun ⟨_, ⟨k, hk, rfl⟩, h⟩ ↦ ⟨k, hk, h⟩,
      fun ⟨k, hk, h⟩ ↦ ⟨x ^ (Nat.card K ^ k), ⟨k, hk, rfl⟩, h⟩⟩
  rw [frobeniusOrbitDeg_def, ← Finset.card_image_of_injective _ Units.val_injective, himg,
    ← frobeniusOrbitDeg_def, frobeniusOrbitDeg_eq_natDegree_minpoly hn hx]

/-- A polynomial `f ∈ K[X]` is a *Frobenius orbit polynomial* if it is monic, irreducible, and
distinct from `X`. -/
def IsFrobeniusOrbitPoly (K : Type*) [Field K] (f : K[X]) : Prop :=
  f.Monic ∧ Irreducible f ∧ f ≠ X

@[simp, grind =] theorem isFrobeniusOrbitPoly_iff {K : Type*} [Field K] {f : K[X]} :
    IsFrobeniusOrbitPoly K f ↔ f.Monic ∧ Irreducible f ∧ f ≠ X := Iff.rfl

theorem IsFrobeniusOrbitPoly.natDegree_pos {K : Type*} [Field K] {f : K[X]}
    (hf : IsFrobeniusOrbitPoly K f) : 0 < f.natDegree := hf.2.1.natDegree_pos

/-- A monic irreducible polynomial `f ∈ K[X]` is distinct from `X` iff `f(0) ≠ 0`. -/
theorem isFrobeniusOrbitPoly_iff_eval_zero_ne_zero {K : Type*} [Field K] {f : K[X]} :
    IsFrobeniusOrbitPoly K f ↔ f.Monic ∧ Irreducible f ∧ f.eval 0 ≠ 0 := by
  refine ⟨fun hf ↦ ⟨hf.1, hf.2.1, fun h0 ↦ ?_⟩, fun ⟨hm, hi, h0⟩ ↦ ⟨hm, hi, fun hX ↦ ?_⟩⟩
  · rcases (by simpa using dvd_iff_isRoot.mpr h0 : X ∣ f) with ⟨u, hu⟩
    have hu_unit : IsUnit u := (hf.2.1.isUnit_or_isUnit hu).resolve_left not_isUnit_X
    rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu_unit)] at hu
    have hc : f.leadingCoeff = u.coeff 0 := by rw [hu, mul_comm, leadingCoeff_C_mul_X]
    rw [hf.1.leadingCoeff] at hc; rw [← hc, C_1, mul_one] at hu; exact hf.2.2 hu
  · subst hX; exact h0 (by simp)

theorem IsFrobeniusOrbitPoly.eval_zero_ne_zero {K : Type*} [Field K] {f : K[X]}
    (hf : IsFrobeniusOrbitPoly K f) : f.eval 0 ≠ 0 :=
  (isFrobeniusOrbitPoly_iff_eval_zero_ne_zero.mp hf).2.2

/-- Non-vacuity witness: `X - 1` is a Frobenius orbit polynomial over every field `K`. -/
theorem isFrobeniusOrbitPoly_X_sub_one (K : Type*) [Field K] : IsFrobeniusOrbitPoly K (X - 1) := by
  refine ⟨monic_X_sub_C 1, by simpa using irreducible_X_sub_C (1 : K), fun h ↦ ?_⟩
  have h0 := congrArg (eval (1 : K)) h; simp at h0

/-- Non-tautology witness: `X` is not a Frobenius orbit polynomial. -/
theorem not_isFrobeniusOrbitPoly_X (K : Type*) [Field K] : ¬ IsFrobeniusOrbitPoly K X := by
  simp [IsFrobeniusOrbitPoly]

end MinpolyOrbitBridge

/-! ### 3. The $F$-Invariant Orbit Pairing $(\phi, f)_n$ -/

section OrbitPairing

variable {M : Type*} [CommMonoid M]

/-- The level-`n` $F$-invariant orbit pairing $(\phi, f)_n$ between the dual Frobenius orbit of
`ξ : M →* ℂ` and the Frobenius orbit of `x : M`. -/
noncomputable def frobeniusOrbitPairing (q n : ℕ) (ξ : M →* ℂ) (x : M) : ℂ :=
  let _ := Classical.propDecidable
  if 0 < n ∧ (dualFrobeniusPow q)^[n] ξ = ξ ∧ x ^ (q ^ n) = x then
    (dualFrobeniusOrbitDeg q n ξ : ℂ)⁻¹ * ∑ η ∈ dualFrobeniusOrbit q n ξ, η x
  else 0

theorem frobeniusOrbitPairing_def (q n : ℕ) (ξ : M →* ℂ) (x : M) :
    frobeniusOrbitPairing q n ξ x = let _ := Classical.propDecidable
      if 0 < n ∧ (dualFrobeniusPow q)^[n] ξ = ξ ∧ x ^ (q ^ n) = x then
        (dualFrobeniusOrbitDeg q n ξ : ℂ)⁻¹ * ∑ η ∈ dualFrobeniusOrbit q n ξ, η x
      else 0 := by rfl

theorem frobeniusOrbitPairing_of_valid {q n : ℕ} (hn : 0 < n) {ξ : M →* ℂ}
    (hξ : (dualFrobeniusPow q)^[n] ξ = ξ) {x : M} (hx : x ^ (q ^ n) = x) :
    frobeniusOrbitPairing q n ξ x =
      (dualFrobeniusOrbitDeg q n ξ : ℂ)⁻¹ * ∑ η ∈ dualFrobeniusOrbit q n ξ, η x := by
  rw [frobeniusOrbitPairing_def, ite_eq_left ⟨hn, hξ, hx⟩]

theorem frobeniusOrbitPairing_of_not_valid {q n : ℕ} {ξ : M →* ℂ} {x : M}
    (h : ¬ (0 < n ∧ (dualFrobeniusPow q)^[n] ξ = ξ ∧ x ^ (q ^ n) = x)) :
    frobeniusOrbitPairing q n ξ x = 0 := by
  rw [frobeniusOrbitPairing_def, ite_eq_right h]

private lemma inv_natCast_mul_eq_inv_deg_mul {d n : ℕ} (hn : 0 < n) (hd_pos : 0 < d) (hdvd : d ∣ n)
    {R S : ℂ} (hfold : R = (n / d) • S) : (n : ℂ)⁻¹ * R = (d : ℂ)⁻¹ * S := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  rw [hfold, nsmul_eq_mul, Nat.cast_div hdvd hd_ne]; field_simp [hn_ne, hd_ne]

/-- Average-over-`Finset.range n` expression for `FiniteField.frobeniusOrbitPairing`. -/
theorem frobeniusOrbitPairing_eq_inv_mul_sum_range {q n : ℕ} (hn : 0 < n) {ξ : M →* ℂ}
    (hξ : (dualFrobeniusPow q)^[n] ξ = ξ) {x : M} (hx : x ^ (q ^ n) = x) :
    frobeniusOrbitPairing q n ξ x = (n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, ξ (x ^ (q ^ j)) := by
  rw [frobeniusOrbitPairing_of_valid hn hξ hx]
  have h := inv_natCast_mul_eq_inv_deg_mul hn (dualFrobeniusOrbitDeg_pos hn ξ)
    (dualFrobeniusOrbitDeg_dvd hn hξ)
    (sum_range_dualFrobeniusPow_eq_nsmul_sum_dualFrobeniusOrbit hn hξ (fun η ↦ η x))
  simpa only [dualFrobeniusPow_iterate_apply] using h.symm

/-- **Symmetry of the $F$-Invariant Orbit Pairing**: under periodicity,
`frobeniusOrbitPairing q n ξ x = (frobeniusOrbitDeg q n x)⁻¹ * ∑ y ∈ frobeniusOrbit q n x, ξ y`. -/
theorem frobeniusOrbitPairing_symm {q n : ℕ} (hn : 0 < n) {ξ : M →* ℂ}
    (hξ : (dualFrobeniusPow q)^[n] ξ = ξ) {x : M} (hx : x ^ (q ^ n) = x) :
    frobeniusOrbitPairing q n ξ x =
      (frobeniusOrbitDeg q n x : ℂ)⁻¹ * ∑ y ∈ frobeniusOrbit q n x, ξ y := by
  rw [frobeniusOrbitPairing_eq_inv_mul_sum_range hn hξ hx]
  exact inv_natCast_mul_eq_inv_deg_mul hn (frobeniusOrbitDeg_pos hn x)
    (frobeniusOrbitDeg_dvd hn hx)
    (sum_range_pow_pow_eq_nsmul_sum_frobeniusOrbit hn hx (fun y ↦ ξ y))

/-- Left representative independence of `FiniteField.frobeniusOrbitPairing` on dual orbits. -/
theorem frobeniusOrbitPairing_eq_of_mem_left {q n : ℕ} (hn : 0 < n) {ξ η : M →* ℂ}
    (hξ : (dualFrobeniusPow q)^[n] ξ = ξ) (hη : η ∈ dualFrobeniusOrbit q n ξ)
    {x : M} (hx : x ^ (q ^ n) = x) :
    frobeniusOrbitPairing q n η x = frobeniusOrbitPairing q n ξ x := by
  have hη_fix : (dualFrobeniusPow q)^[n] η = η := by
    rw [dualFrobeniusPow_iterate] at hξ ⊢
    exact pow_pow_eq_self_of_mem_frobeniusOrbit hξ (dualFrobeniusOrbit_eq_frobeniusOrbit q n ξ ▸ hη)
  rw [frobeniusOrbitPairing_of_valid hn hη_fix hx, frobeniusOrbitPairing_of_valid hn hξ hx,
    dualFrobeniusOrbitDeg_def, dualFrobeniusOrbitDeg_def, dualFrobeniusOrbit_eq_of_mem hn hξ hη]

/-- Right representative independence of `FiniteField.frobeniusOrbitPairing` on primal orbits. -/
theorem frobeniusOrbitPairing_eq_of_mem_right {q n : ℕ} (hn : 0 < n) {ξ : M →* ℂ}
    (hξ : (dualFrobeniusPow q)^[n] ξ = ξ) {x y : M} (hx : x ^ (q ^ n) = x)
    (hy : y ∈ frobeniusOrbit q n x) :
    frobeniusOrbitPairing q n ξ y = frobeniusOrbitPairing q n ξ x := by
  rw [frobeniusOrbitPairing_symm hn hξ (pow_pow_eq_self_of_mem_frobeniusOrbit hx hy),
    frobeniusOrbitPairing_symm hn hξ hx, frobeniusOrbitDeg_def, frobeniusOrbitDeg_def,
    frobeniusOrbit_eq_of_mem hn hx hy]

/-- Normalization at the identity: `frobeniusOrbitPairing q n ξ 1 = 1`. -/
theorem frobeniusOrbitPairing_one_right {q n : ℕ} (hn : 0 < n) {ξ : M →* ℂ}
    (hξ : (dualFrobeniusPow q)^[n] ξ = ξ) : frobeniusOrbitPairing q n ξ 1 = 1 := by
  rw [frobeniusOrbitPairing_of_valid hn hξ (one_pow _)]
  have hne : ((dualFrobeniusOrbit q n ξ).card : ℂ) ≠ 0 := by
    rw [← dualFrobeniusOrbitDeg_def]
    exact Nat.cast_ne_zero.mpr (dualFrobeniusOrbitDeg_pos hn ξ).ne'
  simp [dualFrobeniusOrbitDeg_def, inv_mul_cancel₀ hne]

/-- Normalization at the trivial character: `frobeniusOrbitPairing q n 1 x = 1`. -/
theorem frobeniusOrbitPairing_one_left {q n : ℕ} (hn : 0 < n) {x : M}
    (hx : x ^ (q ^ n) = x) : frobeniusOrbitPairing q n 1 x = 1 := by
  have h1 : (dualFrobeniusPow (M := M) q)^[n] 1 = 1 := by rw [dualFrobeniusPow_iterate, one_pow]
  rw [frobeniusOrbitPairing_symm hn h1 hx]
  have hne : ((frobeniusOrbit q n x).card : ℂ) ≠ 0 := by
    rw [← frobeniusOrbitDeg_def]; exact Nat.cast_ne_zero.mpr (frobeniusOrbitDeg_pos hn x).ne'
  simp [frobeniusOrbitDeg_def, inv_mul_cancel₀ hne]

end OrbitPairing

/-! ### 4. Character Orthogonality, Discrete Fourier Transform, and Frobenius Duality -/

section CharacterOrthogonality

private lemma norm_monoidHom_apply_eq_one {M : Type*} [Group M] [Finite M]
    (ξ : M →* ℂ) (x : M) : ‖ξ x‖ = 1 := by
  have hord : 0 < orderOf x := (isOfFinOrder_of_finite x).orderOf_pos
  have hpow : ‖ξ x‖ ^ orderOf x = 1 := by
    rw [← norm_pow, ← map_pow, pow_orderOf_eq_one, map_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hord.ne').mp hpow

/-- For any complex character `ξ : M →* ℂ` of a finite group `M`, `star (ξ x) = ξ x⁻¹`. -/
@[simp] theorem _root_.MonoidHom.finGroup_star_apply {M : Type*} [Group M] [Finite M]
    (ξ : M →* ℂ) (x : M) : star (ξ x) = ξ x⁻¹ := by
  have hmul_star : star (ξ x) * ξ x = 1 := by
    have h := Complex.normSq_eq_conj_mul_self (z := ξ x)
    rw [Complex.normSq_eq_norm_sq, norm_monoidHom_apply_eq_one ξ x] at h
    simpa [RCLike.star_def] using h.symm
  have hmul_inv : ξ x⁻¹ * ξ x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  exact mul_right_cancel₀ (fun h0 ↦ by rw [h0, mul_zero] at hmul_inv; exact zero_ne_one hmul_inv)
    (hmul_star.trans hmul_inv.symm)

/-- Canonical multiplicative isomorphism `(M →* ℂ) ≃* AddChar (Additive M) ℂ`. -/
def mulCharEquivAddChar (M : Type*) [CommMonoid M] : (M →* ℂ) ≃* AddChar (Additive M) ℂ where
  toFun ξ := ⟨fun a ↦ ξ (Additive.toMul a), ξ.map_one,
    fun a b ↦ ξ.map_mul (Additive.toMul a) (Additive.toMul b)⟩
  invFun ψ := ⟨⟨fun x ↦ ψ (Additive.ofMul x), ψ.map_zero_eq_one⟩,
    fun x y ↦ ψ.map_add_eq_mul (Additive.ofMul x) (Additive.ofMul y)⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp, grind =] theorem mulCharEquivAddChar_apply {M : Type*} [CommMonoid M] (ξ : M →* ℂ)
    (a : Additive M) : mulCharEquivAddChar M ξ a = ξ (Additive.toMul a) := by rfl

@[simp, grind =] theorem mulCharEquivAddChar_symm_apply {M : Type*} [CommMonoid M]
    (ψ : AddChar (Additive M) ℂ) (x : M) :
    (mulCharEquivAddChar M).symm ψ x = ψ (Additive.ofMul x) := by rfl

/-- `Fintype` instance on complex characters `M →* ℂ` of a finite commutative group `M`. -/
noncomputable instance instFintypeMonoidHomComplex (M : Type*) [CommGroup M] [Finite M] :
    Fintype (M →* ℂ) :=
  Fintype.ofEquiv (AddChar (Additive M) ℂ) (mulCharEquivAddChar M).symm.toEquiv

@[simp] theorem card_monoidHom_complex (M : Type*) [CommGroup M] [Fintype M] :
    Fintype.card (M →* ℂ) = Fintype.card M := by
  rw [Fintype.card_congr (mulCharEquivAddChar M).toEquiv, AddChar.card_eq, Fintype.card_additive]

variable {M : Type*} [CommGroup M] [Fintype M]

/-- Second character orthogonality sum: `∑ ξ : M →* ℂ, ξ x = |M| * δ_{x, 1}`. -/
theorem sum_monoidHom_apply_eq_ite [DecidableEq M] (x : M) :
    ∑ ξ : M →* ℂ, ξ x = if x = 1 then (Fintype.card M : ℂ) else 0 := by
  rw [Fintype.sum_equiv (mulCharEquivAddChar M).toEquiv (fun ξ : M →* ℂ ↦ ξ x)
    (fun ψ : AddChar (Additive M) ℂ ↦ ψ (Additive.ofMul x)) fun _ ↦ rfl,
    AddChar.sum_apply_eq_ite]; simp [Fintype.card_additive]

/-- First character orthogonality sum: `∑ x : M, ξ x = |M| * δ_{ξ, 1}`. -/
theorem sum_apply_eq_ite [DecidableEq (M →* ℂ)] (ξ : M →* ℂ) :
    ∑ x : M, ξ x = if ξ = 1 then (Fintype.card M : ℂ) else 0 := by
  classical
  rw [Fintype.sum_equiv Additive.ofMul (fun x : M ↦ ξ x)
    (fun a : Additive M ↦ mulCharEquivAddChar M ξ a) fun _ ↦ rfl, AddChar.sum_eq_ite]
  have hiff : mulCharEquivAddChar M ξ = 0 ↔ ξ = 1 :=
    map_eq_one_iff (mulCharEquivAddChar M) (mulCharEquivAddChar M).injective
  simp [hiff, Fintype.card_additive]

/-- Conjugate first character orthogonality: `∑ x : M, star (ξ x) * η x = |M| * δ_{ξ, η}`. -/
theorem sum_star_mul_apply_eq_ite [DecidableEq (M →* ℂ)] (ξ η : M →* ℂ) :
    ∑ x : M, star (ξ x) * η x = if ξ = η then (Fintype.card M : ℂ) else 0 := by
  let χ : M →* ℂ := ⟨⟨fun x ↦ ξ x⁻¹ * η x, by simp⟩,
    fun x y ↦ by dsimp only; rw [mul_inv, map_mul, map_mul]; ring⟩
  have hiff : χ = 1 ↔ ξ = η :=
    ⟨fun h ↦ by
      ext x; have hx : ξ x⁻¹ * η x = 1 := DFunLike.congr_fun h x
      calc ξ x = ξ x * (ξ x⁻¹ * η x) := by rw [hx, mul_one]
        _ = (ξ x * ξ x⁻¹) * η x := by rw [mul_assoc]
        _ = η x := by rw [← map_mul, mul_inv_cancel, map_one, one_mul],
     fun h ↦ by subst h; ext x; change ξ x⁻¹ * ξ x = 1; rw [← map_mul, inv_mul_cancel, map_one]⟩
  rw [Finset.sum_congr rfl fun x _ ↦ by rw [MonoidHom.finGroup_star_apply]]
  change ∑ x : M, χ x = _
  rw [sum_apply_eq_ite χ, if_congr hiff rfl rfl]

/-- Conjugate second character orthogonality: `∑ ξ : M →* ℂ, star (ξ x) * ξ y = |M| * δ_{x, y}`. -/
theorem sum_monoidHom_star_mul_eq_ite [DecidableEq M] (x y : M) :
    ∑ ξ : M →* ℂ, star (ξ x) * ξ y = if x = y then (Fintype.card M : ℂ) else 0 := by
  rw [Finset.sum_congr rfl fun ξ _ ↦ by rw [MonoidHom.finGroup_star_apply, ← map_mul],
    sum_monoidHom_apply_eq_ite, if_congr inv_mul_eq_one rfl rfl]

end CharacterOrthogonality

section DiscreteFourierAndInnerProduct

variable {M V : Type*} [CommGroup M] [Fintype M] [AddCommMonoid V] [Module ℂ V]

/-- The level-`N` signed discrete Fourier transform on a finite commutative group `M` with values
in a complex module `V`. -/
noncomputable def frobeniusFourier (N : ℕ) (pHat : (M →* ℂ) → V) (x : M) : V :=
  (((-1 : ℂ) ^ (N - 1)) / (Fintype.card M : ℂ)) • ∑ ξ : M →* ℂ, star (ξ x) • pHat ξ

theorem frobeniusFourier_def (N : ℕ) (pHat : (M →* ℂ) → V) :
    frobeniusFourier N pHat = fun x : M ↦
      (((-1 : ℂ) ^ (N - 1)) / (Fintype.card M : ℂ)) • ∑ ξ : M →* ℂ, star (ξ x) • pHat ξ := by rfl

@[simp, grind =] theorem frobeniusFourier_apply (N : ℕ) (pHat : (M →* ℂ) → V) (x : M) :
    frobeniusFourier N pHat x =
      (((-1 : ℂ) ^ (N - 1)) / (Fintype.card M : ℂ)) • ∑ ξ : M →* ℂ, star (ξ x) • pHat ξ := by rfl

private lemma neg_one_pow_mul_self (k : ℕ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- **Discrete Fourier Inversion**:
`(-1) ^ (N - 1) • ∑ x : M, ξ x • frobeniusFourier N pHat x = pHat ξ`. -/
theorem sum_frobeniusFourier_eq (N : ℕ) (pHat : (M →* ℂ) → V) (ξ : M →* ℂ) :
    ((-1 : ℂ) ^ (N - 1)) • ∑ x : M, ξ x • frobeniusFourier N pHat x = pHat ξ := by
  classical
  have hcard : (Fintype.card M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc : (-1 : ℂ) ^ (N - 1) * ((-1 : ℂ) ^ (N - 1) / (Fintype.card M : ℂ)) =
      (Fintype.card M : ℂ)⁻¹ := by rw [mul_div_assoc', neg_one_pow_mul_self, one_div]
  calc ((-1 : ℂ) ^ (N - 1)) • ∑ x : M, ξ x • frobeniusFourier N pHat x
      = ((Fintype.card M : ℂ)⁻¹) • ∑ η : M →* ℂ, (∑ x : M, star (η x) * ξ x) • pHat η := by
        simp only [frobeniusFourier_apply, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun η _ ↦ by
          rw [Finset.mul_sum, Finset.sum_smul]
          exact Finset.sum_congr rfl fun x _ ↦ by congr 1; rw [← hc]; ring
    _ = ((Fintype.card M : ℂ)⁻¹) • ((Fintype.card M : ℂ) • pHat ξ) := by
        simp_rw [sum_star_mul_apply_eq_ite]; simp
    _ = pHat ξ := by rw [smul_smul, inv_mul_cancel₀ hcard, one_smul]

/-- **Frobenius Invariance of the Discrete Fourier Transform**. -/
theorem frobeniusFourier_pow (N q : ℕ) (hbij : Function.Bijective (dualFrobeniusPow (M := M) q))
    {pHat : (M →* ℂ) → V} (hinv : ∀ ξ : M →* ℂ, pHat (dualFrobeniusPow q ξ) = pHat ξ) (x : M) :
    frobeniusFourier N pHat (x ^ q) = frobeniusFourier N pHat x := by
  simp only [frobeniusFourier_apply]; congr 1
  rw [Finset.sum_congr rfl fun ξ _ ↦ by rw [← dualFrobeniusPow_apply q ξ x, ← hinv ξ]]
  exact Fintype.sum_bijective (dualFrobeniusPow q) hbij _ _ fun _ ↦ rfl

/-- Orbit invariance of `FiniteField.frobeniusFourier` on every level-`n` Frobenius orbit. -/
theorem frobeniusFourier_eq_of_mem_frobeniusOrbit (N q : ℕ) {n : ℕ} (hn : 0 < n)
    (hM : ∀ z : M, z ^ (q ^ n) = z) {pHat : (M →* ℂ) → V}
    (hinv : ∀ ξ : M →* ℂ, pHat (dualFrobeniusPow q ξ) = pHat ξ)
    {x y : M} (hy : y ∈ frobeniusOrbit q n x) :
    frobeniusFourier N pHat y = frobeniusFourier N pHat x := by
  have hbij := bijective_dualFrobeniusPow_of_pow_eq_self hn hM
  rcases mem_frobeniusOrbit.mp hy with ⟨k, hk, rfl⟩; clear hy hk
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, frobeniusFourier_pow N q hbij hinv, ih]

private lemma star_fourierCoeff (N m : ℕ) :
    star (((-1 : ℂ) ^ (N - 1)) / (m : ℂ)) = ((-1 : ℂ) ^ (N - 1)) / (m : ℂ) := by simp

private lemma sum_apply_mul_inner_dualOrbit {G : Type*} [CommGroup G] [Finite G]
    [DecidableEq (G →* ℂ)] (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) {q N : ℕ} (pHat : (G →* ℂ) → V)
    (hB : ∀ ξ η : G →* ℂ, B (pHat ξ) (pHat η) =
      if η ∈ dualFrobeniusOrbit q N ξ then (N : ℂ) / (dualFrobeniusOrbitDeg q N ξ : ℂ) else 0)
    (ξ : G →* ℂ) (y : G) :
    ∑ η : G →* ℂ, η y * B (pHat ξ) (pHat η) =
      ((N : ℂ) / (dualFrobeniusOrbitDeg q N ξ : ℂ)) * ∑ η ∈ dualFrobeniusOrbit q N ξ, η y := by
  rw [show ∑ η : G →* ℂ, η y * B (pHat ξ) (pHat η) =
      ∑ η : G →* ℂ, if η ∈ dualFrobeniusOrbit q N ξ then
        ((N : ℂ) / (dualFrobeniusOrbitDeg q N ξ : ℂ)) * η y else 0 from
      Finset.sum_congr rfl fun η _ ↦ by rw [hB ξ η]; split_ifs <;> ring,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]

/-- **Sesquilinear Orbit-Diagonalization Formula**: for `B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ` (linear in the
first argument, conjugate-linear in the second) with `B (pHat ξ) (pHat η) = N / d(ξ)` on dual
orbits and `0` otherwise, `B (frobeniusFourier N pHat x) (frobeniusFourier N pHat y)` equals
`(N / d(x)) / |M|` if `y ∈ frobeniusOrbit q N x` and `0` otherwise. -/
theorem frobeniusFourier_inner_eq [DecidableEq M] [DecidableEq (M →* ℂ)]
    (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) {q N : ℕ} (hN : 0 < N)
    (hM : ∀ z : M, z ^ (q ^ N) = z) (pHat : (M →* ℂ) → V)
    (hB : ∀ ξ η : M →* ℂ, B (pHat ξ) (pHat η) =
      if η ∈ dualFrobeniusOrbit q N ξ then (N : ℂ) / (dualFrobeniusOrbitDeg q N ξ : ℂ) else 0)
    (x y : M) :
    B (frobeniusFourier N pHat x) (frobeniusFourier N pHat y) =
      if y ∈ frobeniusOrbit q N x then
        ((N : ℂ) / (frobeniusOrbitDeg q N x : ℂ)) / (Fintype.card M : ℂ)
      else 0 := by
  have hcard : (Fintype.card M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdual : ∀ ξ : M →* ℂ, (dualFrobeniusPow q)^[N] ξ = ξ := fun ξ ↦ by
    ext z; rw [dualFrobeniusPow_iterate_apply, hM z]
  have hc : ((-1 : ℂ) ^ (N - 1) / (Fintype.card M : ℂ)) *
      ((-1 : ℂ) ^ (N - 1) / (Fintype.card M : ℂ)) = ((Fintype.card M : ℂ) ^ 2)⁻¹ := by
    rw [div_mul_div_comm, neg_one_pow_mul_self, ← sq, one_div]
  have hfold_dual : ∀ ξ : M →* ℂ,
      ((N : ℂ) / (dualFrobeniusOrbitDeg q N ξ : ℂ)) * ∑ η ∈ dualFrobeniusOrbit q N ξ, η y =
        ∑ j ∈ Finset.range N, ξ (y ^ (q ^ j)) := fun ξ ↦ by
    rw [← Nat.cast_div (K := ℂ) (dualFrobeniusOrbitDeg_dvd hN (hdual ξ))
      (Nat.cast_ne_zero.mpr (dualFrobeniusOrbitDeg_pos hN ξ).ne'), ← nsmul_eq_mul,
      ← sum_range_dualFrobeniusPow_eq_nsmul_sum_dualFrobeniusOrbit hN (hdual ξ) (fun η ↦ η y)]
    simp only [dualFrobeniusPow_iterate_apply]
  calc B (frobeniusFourier N pHat x) (frobeniusFourier N pHat y)
      = ((Fintype.card M : ℂ) ^ 2)⁻¹ *
          ∑ ξ : M →* ℂ, star (ξ x) * ∑ η : M →* ℂ, η y * B (pHat ξ) (pHat η) := by
        simp only [frobeniusFourier_apply, map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ,
          starRingEnd_apply, smul_eq_mul, star_fourierCoeff, map_sum, LinearMap.coe_sum,
          Finset.sum_apply, star_star]
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun η _ ↦ by rw [← hc]; ring
    _ = ((Fintype.card M : ℂ) ^ 2)⁻¹ *
          ∑ j ∈ Finset.range N, ∑ ξ : M →* ℂ, star (ξ x) * ξ (y ^ (q ^ j)) := by
        congr 1; simp_rw [sum_apply_mul_inner_dualOrbit B pHat hB, hfold_dual, Finset.mul_sum]
        exact Finset.sum_comm
    _ = (Fintype.card M : ℂ)⁻¹ *
          ∑ j ∈ Finset.range N, (if x = y ^ (q ^ j) then (1 : ℂ) else 0) := by
        simp_rw [sum_monoidHom_star_mul_eq_ite]
        rw [show ∑ j ∈ Finset.range N, (if x = y ^ (q ^ j) then (Fintype.card M : ℂ) else 0) =
            (Fintype.card M : ℂ) * ∑ j ∈ Finset.range N, (if x = y ^ (q ^ j) then (1 : ℂ) else 0)
            from by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp,
          ← mul_assoc]; congr 1; field_simp [hcard]
    _ = if y ∈ frobeniusOrbit q N x then
          ((N : ℂ) / (frobeniusOrbitDeg q N x : ℂ)) / (Fintype.card M : ℂ) else 0 := by
        rw [sum_range_pow_pow_eq_nsmul_sum_frobeniusOrbit hN (hM y)
          (fun z ↦ if x = z then (1 : ℂ) else 0), nsmul_eq_mul,
          Nat.cast_div (frobeniusOrbitDeg_dvd hN (hM y))
            (Nat.cast_ne_zero.mpr (frobeniusOrbitDeg_pos hN y).ne')]
        have hcomm := mem_frobeniusOrbit_comm hN (hM y) (hM x)
        by_cases hy : y ∈ frobeniusOrbit q N x
        · simp only [Finset.sum_ite_eq, hcomm.mpr hy, hy, ↓reduceIte]
          rw [frobeniusOrbitDeg_eq_of_mem hN (hM x) hy]; ring
        · simp [mt hcomm.mp hy, hy]

/-- **Sesquilinear Cross-Pairing Formula**: under the hypotheses of
`FiniteField.frobeniusFourier_inner_eq`, `B (pHat ξ) (frobeniusFourier N pHat x)` equals
`((-1) ^ (N - 1) * N / |M|) * frobeniusOrbitPairing q N ξ x`. -/
theorem frobeniusFourier_cross_inner_eq [DecidableEq (M →* ℂ)]
    (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) {q N : ℕ} (hN : 0 < N)
    (hM : ∀ z : M, z ^ (q ^ N) = z) (pHat : (M →* ℂ) → V)
    (hB : ∀ ξ η : M →* ℂ, B (pHat ξ) (pHat η) =
      if η ∈ dualFrobeniusOrbit q N ξ then (N : ℂ) / (dualFrobeniusOrbitDeg q N ξ : ℂ) else 0)
    (ξ : M →* ℂ) (x : M) :
    B (pHat ξ) (frobeniusFourier N pHat x) =
      (((-1 : ℂ) ^ (N - 1) * (N : ℂ)) / (Fintype.card M : ℂ)) *
        frobeniusOrbitPairing q N ξ x := by
  have hdual : (dualFrobeniusPow q)^[N] ξ = ξ := by
    ext z; rw [dualFrobeniusPow_iterate_apply, hM z]
  rw [frobeniusOrbitPairing_of_valid hN hdual (hM x)]
  simp only [frobeniusFourier_apply, LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul,
    star_fourierCoeff, map_sum, star_star]
  rw [sum_apply_mul_inner_dualOrbit B pHat hB ξ x]; ring

end DiscreteFourierAndInnerProduct

section FrobeniusEquivariantDuality

private noncomputable def circleUnitsHomEquivComplex (M : Type*) [Group M] [Finite M] :
    (M →* Circleˣ) ≃* (M →* ℂ) where
  toFun φ := ⟨⟨fun x ↦ ((φ x : Circle) : ℂ), by simp⟩, fun x y ↦ by simp⟩
  invFun ξ := (toUnits (G := Circle)).toMonoidHom.comp
    (⟨⟨fun x ↦ ⟨ξ x, mem_sphere_zero_iff_norm.mpr (norm_monoidHom_apply_eq_one ξ x)⟩,
      by ext; simp⟩, fun x y ↦ by ext; exact map_mul ξ x y⟩ : M →* Circle)
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- **Frobenius-Equivariant Duality**: every finite commutative group `M` admits a group
isomorphism `e : M ≃* (M →* ℂ)` intertwining `x ↦ x ^ q` with `dualFrobeniusPow q`. -/
theorem exists_mulEquiv_dual_comm_frobeniusPow (M : Type*) [CommGroup M] [Finite M] :
    ∃ e : M ≃* (M →* ℂ), ∀ (q : ℕ) (x : M), e (x ^ q) = dualFrobeniusPow q (e x) := by
  have _ : NeZero (Monoid.exponent M) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨e₁⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity M Circle
  exact ⟨e₁.symm.trans (circleUnitsHomEquivComplex M), fun q x ↦ by
    rw [map_pow, dualFrobeniusPow_eq_pow]⟩

/-- Any group isomorphism `e : M ≃* (M →* ℂ)` maps `frobeniusOrbit q n x` onto
`dualFrobeniusOrbit q n (e x)`. -/
theorem map_frobeniusOrbit {M : Type*} [CommMonoid M] (e : M ≃* (M →* ℂ)) (q n : ℕ) (x : M) :
    (frobeniusOrbit q n x).map e.toEquiv.toEmbedding = dualFrobeniusOrbit q n (e x) := by
  ext η
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_frobeniusOrbit, mem_dualFrobeniusOrbit]
  refine ⟨fun ⟨_, ⟨k, hk, rfl⟩, h⟩ ↦ ⟨k, hk, ?_⟩, fun ⟨k, hk, h⟩ ↦ ⟨x ^ (q ^ k), ⟨k, hk, rfl⟩, ?_⟩⟩
  · change e (x ^ (q ^ k)) = η at h; rw [dualFrobeniusPow_iterate, ← map_pow, h]
  · change e (x ^ (q ^ k)) = η; rw [map_pow, ← dualFrobeniusPow_iterate, h]

/-- Any group isomorphism `e : M ≃* (M →* ℂ)` preserves Frobenius orbit degrees. -/
theorem dualFrobeniusOrbitDeg_map {M : Type*} [CommMonoid M] (e : M ≃* (M →* ℂ))
    (q n : ℕ) (x : M) : dualFrobeniusOrbitDeg q n (e x) = frobeniusOrbitDeg q n x := by
  rw [dualFrobeniusOrbitDeg_def, ← map_frobeniusOrbit e q n x, Finset.card_map,
    frobeniusOrbitDeg_def]

/-- Degree-preserving bijection between level-`n` Frobenius orbits of `M` and level-`n` dual
Frobenius orbits of `M →* ℂ`, induced by `e : M ≃* (M →* ℂ)`. -/
noncomputable def frobeniusOrbitEquivDual {M : Type*} [CommMonoid M] (e : M ≃* (M →* ℂ))
    (q n : ℕ) :
    {s : Finset M // ∃ x, s = frobeniusOrbit q n x} ≃
      {t : Finset (M →* ℂ) // ∃ ξ, t = dualFrobeniusOrbit q n ξ} where
  toFun s := ⟨s.val.map e.toEquiv.toEmbedding, by
    rcases s.property with ⟨x, hx⟩; exact ⟨e x, by rw [hx, map_frobeniusOrbit]⟩⟩
  invFun t := ⟨t.val.map e.symm.toEquiv.toEmbedding, by
    rcases t.property with ⟨ξ, ht⟩
    have h1 := map_frobeniusOrbit e q n (e.symm ξ); rw [e.apply_symm_apply] at h1
    exact ⟨e.symm ξ, by rw [ht, ← h1]; ext x; simp⟩⟩
  left_inv s := by ext x; simp
  right_inv t := by ext ξ; simp

@[simp] theorem frobeniusOrbitEquivDual_apply {M : Type*} [CommMonoid M] (e : M ≃* (M →* ℂ))
    (q n : ℕ) (s : {s : Finset M // ∃ x, s = frobeniusOrbit q n x}) :
    (frobeniusOrbitEquivDual e q n s).val = s.val.map e.toEquiv.toEmbedding := by rfl

theorem card_frobeniusOrbitEquivDual {M : Type*} [CommMonoid M] (e : M ≃* (M →* ℂ))
    (q n : ℕ) (s : {s : Finset M // ∃ x, s = frobeniusOrbit q n x}) :
    (frobeniusOrbitEquivDual e q n s).val.card = s.val.card := by simp [frobeniusOrbitEquivDual]

end FrobeniusEquivariantDuality

/-! ### 5. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

private lemma eq_two_of_dvd_two {d : ℕ} (h0 : 0 < d) (hd : d ∣ 2) (h1 : d ≠ 1) : d = 2 := by
  have := Nat.le_of_dvd (by decide) hd; omega

private lemma zmod3_pow_four (x : Multiplicative (ZMod 3)) : x ^ (2 ^ 2) = x := by
  apply Multiplicative.toAdd.injective
  change (4 : ℕ) • Multiplicative.toAdd x = Multiplicative.toAdd x
  rw [nsmul_eq_mul, show ((4 : ℕ) : ZMod 3) = 1 by decide, one_mul]

/-- Witness on `Multiplicative (ZMod 3)` (`q = 2, n = 2`): `1` has orbit degree `1`. -/
theorem frobeniusOrbitDeg_zmod3_one : frobeniusOrbitDeg 2 2 (1 : Multiplicative (ZMod 3)) = 1 := by
  have horb : frobeniusOrbit 2 2 (1 : Multiplicative (ZMod 3)) = {1} := by
    ext y; simp only [mem_frobeniusOrbit, one_pow, Finset.mem_singleton]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, by decide, h.symm⟩⟩
  rw [frobeniusOrbitDeg_def, horb, Finset.card_singleton]

/-- Witness on `Multiplicative (ZMod 3)` (`q = 2, n = 2`): `ofAdd 1` has orbit degree `2`. -/
theorem frobeniusOrbitDeg_zmod3_gen :
    frobeniusOrbitDeg 2 2 (Multiplicative.ofAdd (1 : ZMod 3)) = 2 := by
  set x : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
  exact eq_two_of_dvd_two (frobeniusOrbitDeg_pos (q := 2) (n := 2) (by decide) x)
    (frobeniusOrbitDeg_dvd (by decide) (zmod3_pow_four x)) fun h1 ↦
      absurd (congrArg Multiplicative.toAdd
        ((pow_pow_eq_self_iff_frobeniusOrbitDeg_dvd (by decide) (zmod3_pow_four x) 1).mpr
          (h1 ▸ dvd_rfl))) (by decide)

/-- Non-vacuity and non-degeneracy witness for `FiniteField.frobeniusOrbitPairing` on
`Multiplicative (ZMod 3)` (`q = 2, n = 2`). -/
theorem exists_dualChar_zmod3_pairing_eq_neg_half :
    ∃ ξ : Multiplicative (ZMod 3) →* ℂ,
      dualFrobeniusOrbitDeg 2 2 ξ = 2 ∧
      frobeniusOrbitPairing 2 2 ξ 1 = 1 ∧
      frobeniusOrbitPairing 2 2 ξ (Multiplicative.ofAdd (1 : ZMod 3)) = -1 / 2 := by
  set x : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
  obtain ⟨e, _⟩ := exists_mulEquiv_dual_comm_frobeniusPow (Multiplicative (ZMod 3))
  have hfix_ξ : (dualFrobeniusPow 2)^[2] (e x) = e x :=
    DFunLike.ext _ _ fun z ↦ by rw [dualFrobeniusPow_iterate_apply, zmod3_pow_four]
  refine ⟨e x, by rw [dualFrobeniusOrbitDeg_map, frobeniusOrbitDeg_zmod3_gen],
    frobeniusOrbitPairing_one_right (by decide) hfix_ξ, ?_⟩
  rw [frobeniusOrbitPairing_symm (by decide) hfix_ξ (zmod3_pow_four x), frobeniusOrbitDeg_zmod3_gen]
  have horb : frobeniusOrbit 2 2 x = {x, x ^ 2} := by
    rw [frobeniusOrbit_def]; ext y
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨k, hk, h⟩ ↦ by interval_cases k <;> simp_all,
      fun h ↦ h.elim (fun hy ↦ ⟨0, by decide, by simp [hy]⟩)
        (fun hy ↦ ⟨1, by decide, by simp [hy]⟩)⟩
  have hne : x ≠ x ^ 2 := fun h ↦ absurd (congrArg Multiplicative.toAdd h) (by decide)
  have hne_one : e x x ≠ 1 := fun h1 ↦ by
    have htriv : e x = 1 := DFunLike.ext _ _ fun z ↦ by
      have hz : x ^ (Multiplicative.toAdd z).val = z := Multiplicative.toAdd.injective (by
        change (Multiplicative.toAdd z).val • (1 : ZMod 3) = Multiplicative.toAdd z
        rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val])
      rw [← hz, map_pow, h1, one_pow, MonoidHom.one_apply]
    exact absurd (congrArg Multiplicative.toAdd ((map_eq_one_iff e e.injective).mp htriv))
      (by decide)
  have hcube : (e x x) ^ 3 = 1 := by
    rw [← map_pow, show x ^ 3 = 1 from Multiplicative.toAdd.injective (by decide), map_one]
  have hsum_zero : 1 + e x x + (e x x) ^ 2 = 0 :=
    (mul_eq_zero.mp (by linear_combination hcube :
      (e x x - 1) * (1 + e x x + (e x x) ^ 2) = 0)).resolve_left (sub_ne_zero.mpr hne_one)
  rw [horb, Finset.sum_pair hne, map_pow]; linear_combination ((2 : ℂ)⁻¹) * hsum_zero

/-- Concrete finite-field witness bridging to `TauCeti.FiniteField.MinpolyOrbit` on
`(GaloisField 2 2)ˣ` over `ZMod 2`. -/
theorem exists_units_galoisField_two_two_frobeniusOrbitDeg_eq_two :
    ∃ x : (GaloisField 2 2)ˣ,
      (x : GaloisField 2 2) ^ (Nat.card (ZMod 2) ^ 2) = x ∧
      frobeniusOrbitDeg (Nat.card (ZMod 2)) 2 x = 2 ∧
      (minpoly (ZMod 2) (x : GaloisField 2 2)).natDegree = 2 := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ := Fintype.ofFinite (GaloisField 2 2)
  have hq : Nat.card (ZMod 2) = 2 := by simp
  have hcard_units : Fintype.card (GaloisField 2 2)ˣ = 3 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num
  obtain ⟨x, hx1⟩ : ∃ x : (GaloisField 2 2)ˣ, x ≠ 1 := by
    by_contra h; push Not at h
    have := Fintype.card_le_one_iff.mpr fun a b : (GaloisField 2 2)ˣ ↦ by rw [h a, h b]
    omega
  have hx_units_pow : x ^ (Nat.card (ZMod 2) ^ 2) = x := by
    have hcube : x ^ 3 = 1 := hcard_units ▸ pow_card_eq_one (x := x)
    rw [hq, show 2 ^ 2 = 3 + 1 from rfl, pow_add, hcube, one_mul, pow_one]
  have hx_pow : (x : GaloisField 2 2) ^ (Nat.card (ZMod 2) ^ 2) = x := by
    simpa using congrArg Units.val hx_units_pow
  have hdeg : frobeniusOrbitDeg (Nat.card (ZMod 2)) 2 x = 2 :=
    eq_two_of_dvd_two (frobeniusOrbitDeg_pos (q := Nat.card (ZMod 2)) (n := 2) (by decide) x)
      (frobeniusOrbitDeg_dvd (by decide) hx_units_pow) fun h1 ↦ by
        have hfix1 := (pow_pow_eq_self_iff_frobeniusOrbitDeg_dvd (by decide) hx_units_pow 1).mpr
          (h1 ▸ dvd_rfl)
        rw [hq, pow_one, sq, mul_eq_right] at hfix1; exact hx1 hfix1
  exact ⟨x, hx_pow, hdeg,
    (frobeniusOrbitDeg_units_eq_natDegree_minpoly (by decide) hx_pow).symm.trans hdeg⟩

end Witnesses

end FiniteField
