module

public import PaperLib.NumberTheory.Cyclotomic.Coset
public import PaperLib.NumberTheory.Cyclotomic.UnitRootSum
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum

import PaperLib.NumberTheory.DirichletCharacter.RamanujanPrimePower
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization

/-!
# Frobenius Orbits of Roots of Unity, Finite-Field Ramanujan Sums, and Cyclotomic Irreducibility

This module unifies primitive-root sums over arbitrary integral domains with Frobenius orbit traces
over finite fields, integer Ramanujan sums, and cyclotomic irreducibility criteria:

1. **Primitive-root power sums as integer Ramanujan sums**: over any integral domain $R$, for any
   $d \ge 1$ (`[NeZero d]`), primitive $d$-th root of unity $\zeta \in R$, and $j \in \mathbb{N}$,
   `ZMod.unitRootSum d (ζ ^ j)` and $\sum_{1 \le a \le d,\, \gcd(a, d) = 1} \zeta^{aj}$ equal the
   coercion of `ZMod.intRamanujanSum d j` (and likewise for $j \in \mathbb{Z}$ over any field $K$),
   together with the explicit five-branch formula
   `PaperLib.ZMod.intRamanujanSum_two_mul_prime_pow_ite_dvd` for modulus $2 p^k$ ($p \ne 2$ prime,
   $k \ge 1$).
2. **Frobenius orbits and field traces**: over a finite field $F$ of cardinality $q$ and an
   algebraic extension $E/F$, any primitive $d$-th root of unity $\zeta \in E$ automatically
   satisfies $\gcd(q, d) = 1$, has Frobenius orbit size, minimal polynomial degree, and extension
   degree $[F(\zeta) : F]$ equal to $\mathrm{ord}_{\mathbb{Z}/d\mathbb{Z}}(q)$, and has orbit
   power sums coinciding with $\mathrm{Tr}_{F(\zeta)/F}(\zeta^j)$ (invariant under orbit
   representatives) and with $\mathrm{Tr}_{L/F}(\zeta^j)$ for any degree-$t$ extension $L/F$
   ($t = \mathrm{ord}_{\mathbb{Z}/d\mathbb{Z}}(q)$).
3. **Single-orbit Ramanujan-sum trace theorem**: whenever
   $\mathrm{ord}_{\mathbb{Z}/d\mathbb{Z}}(q) = \varphi(d)$, the Frobenius orbit of $\zeta$ exhausts
   all primitive $d$-th roots $\{\zeta^{\widetilde{u}} : u \in (\mathbb{Z}/d\mathbb{Z})^\times\}$,
   reducing $\mathrm{Tr}_{F(\zeta)/F}(\zeta^j)$ and $\mathrm{Tr}_{L/F}(\zeta^j)$ (when
   $[L : F] = \varphi(d)$) to `ZMod.intRamanujanSum d j`, with explicit $p^k$ and $2 p^k$
   specializations.
4. **Cyclotomic irreducibility and square obstruction**: for $\gcd(|F|, n) = 1$,
   `Polynomial.cyclotomic n F` is irreducible over $F$ iff
   $\mathrm{ord}_{\mathbb{Z}/n\mathbb{Z}}(|F|) = \varphi(n)$ (specializing at prime $r$ to
   $\mathrm{ord}_{\mathbb{Z}/r\mathbb{Z}}(|F|) = r - 1$), which fails whenever $r \ne 2$ is an odd
   prime and $|F|$ is a square (since $\mathrm{ord}_{\mathbb{Z}/r\mathbb{Z}}(a^2) \mid (r - 1)/2$).

## Main declarations

- `PaperLib.ZMod.sum_Icc_coprime_pow_eq_unitRootSum`,
  `PaperLib.ZMod.unitRootSum_pow_eq_intRamanujanSum`,
  `PaperLib.ZMod.sum_Icc_coprime_pow_eq_intRamanujanSum`,
  `PaperLib.ZMod.unitRootSum_zpow_eq_intRamanujanSum`,
  `PaperLib.ZMod.sum_Icc_coprime_zpow_eq_intRamanujanSum`,
  `PaperLib.ZMod.intRamanujanSum_two_mul_prime_pow_ite_dvd`.
- `PaperLib.FiniteField.coprime_card_of_isPrimitiveRoot`,
  `PaperLib.FiniteField.card_toFinset_finite_orbit_of_isPrimitiveRoot`,
  `PaperLib.FiniteField.natDegree_minpoly_of_isPrimitiveRoot`,
  `PaperLib.FiniteField.finrank_adjoin_of_isPrimitiveRoot`,
  `PaperLib.FiniteField.sum_orbit_pow_eq_sum_range`,
  `PaperLib.FiniteField.sum_orbit_zpow_eq_sum_range`,
  `PaperLib.FiniteField.algebraMap_trace_adjoin_pow_eq_sum_orbit`,
  `PaperLib.FiniteField.algebraMap_trace_adjoin_zpow_eq_sum_orbit`,
  `PaperLib.FiniteField.sum_orbit_pow_eq_of_mem_orbit`,
  `PaperLib.FiniteField.sum_orbit_zpow_eq_of_mem_orbit`,
  `PaperLib.FiniteField.trace_adjoin_pow_eq_of_mem_orbit`,
  `PaperLib.FiniteField.trace_adjoin_zpow_eq_of_mem_orbit`,
  `PaperLib.FiniteField.algebraMap_trace_pow_eq_sum_range`,
  `PaperLib.FiniteField.algebraMap_trace_zpow_eq_sum_range`,
  `PaperLib.FiniteField.algebraMap_trace_pow_eq_sum_orbit`,
  `PaperLib.FiniteField.algebraMap_trace_zpow_eq_sum_orbit`.
- `PaperLib.ZMod.cyclotomicCoset_one_eq_unitFinset_of_orderOf_eq_totient`,
  `PaperLib.FiniteField.toFinset_finite_orbit_eq_image_unitFinset_of_orderOf_eq_totient`,
  `PaperLib.FiniteField.sum_orbit_pow_eq_intRamanujanSum`,
  `PaperLib.FiniteField.sum_orbit_zpow_eq_intRamanujanSum`,
  `PaperLib.FiniteField.trace_adjoin_pow_eq_intRamanujanSum`,
  `PaperLib.FiniteField.trace_adjoin_zpow_eq_intRamanujanSum`,
  `PaperLib.FiniteField.trace_pow_eq_intRamanujanSum`,
  `PaperLib.FiniteField.trace_zpow_eq_intRamanujanSum`,
  `PaperLib.FiniteField.trace_zpow_prime_pow_of_orderOf_eq_totient`,
  `PaperLib.FiniteField.trace_zpow_two_mul_prime_pow_of_orderOf_eq_totient`.
- `PaperLib.Polynomial.irreducible_cyclotomic_iff_orderOf_eq_totient`,
  `PaperLib.Polynomial.irreducible_cyclotomic_prime_iff_orderOf_eq_sub_one`,
  `PaperLib.Polynomial.irreducible_sum_range_X_pow_iff_orderOf_eq_sub_one`,
  `PaperLib.ZMod.orderOf_sq_dvd_pred_div_two`, `PaperLib.ZMod.orderOf_sq_ne_pred`,
  `PaperLib.ZMod.orderOf_pow_two_mul_dvd_pred_div_two`,
  `PaperLib.Polynomial.not_irreducible_cyclotomic_prime_of_card_eq_sq`,
  `PaperLib.Polynomial.not_irreducible_cyclotomic_prime_of_card_eq_pow_two_mul`.

## References

- T. M. Apostol, *Arithmetical properties of generalized Ramanujan sums*, Pacific J. Math. **41**
  (1972), 281--293, DOI:10.2140/pjm.1972.41.281.
- T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976,
  DOI:10.1007/978-3-662-28579-4.
- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, Springer, 1982,
  DOI:10.1007/978-1-4757-1779-2.
- L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Springer, 1997,
  DOI:10.1007/978-1-4612-1934-7.
* Tarek Emmrich, Stefan Kunis, *Real and finite field versions of Chebotarev's theorem*,
  arXiv:2506.02947 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace ZMod

open _root_.ZMod

section PrimitiveRootRamanujan

/-- In any commutative ring $R$, for $d \ge 1$ (`[NeZero d]`), $\zeta \in R$ with $\zeta^d = 1$,
and $j \in \mathbb{N}$, the coprime interval sum
$\sum_{1 \le a \le d,\, \gcd(a, d) = 1} \zeta^{aj}$ equals `ZMod.unitRootSum d (ζ ^ j)`. -/
theorem sum_Icc_coprime_pow_eq_unitRootSum {R : Type*} [CommRing R] {d : ℕ} [NeZero d]
    {ζ : R} (hζ : ζ ^ d = 1) (j : ℕ) :
    ∑ a ∈ (Finset.Icc 1 d).filter (fun a ↦ Nat.Coprime a d), ζ ^ (a * j) =
      unitRootSum d (ζ ^ j) := by
  classical
  rw [unitRootSum_def]
  refine Finset.sum_bij (fun a _ ↦ (a : ZMod d)) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha
    exact mem_unitFinset.mpr ((isUnit_iff_coprime a d).mpr ha.2)
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
    have hmod : a₁ ≡ a₂ [MOD d] := (ZMod.natCast_eq_natCast_iff a₁ a₂ d).mp heq
    rcases le_total a₁ a₂ with hle | hle
    · have hdvd : d ∣ a₂ - a₁ := (Nat.modEq_iff_dvd' hle).mp hmod
      by_contra hne
      have hle_sub := Nat.le_of_dvd (Nat.sub_pos_of_lt (lt_of_le_of_ne hle hne)) hdvd
      omega
    · have hdvd : d ∣ a₁ - a₂ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
      by_contra hne
      have hle_sub := Nat.le_of_dvd (Nat.sub_pos_of_lt (lt_of_le_of_ne hle (Ne.symm hne))) hdvd
      omega
  · intro u hu
    rw [mem_unitFinset] at hu
    have hcop_val : u.val.Coprime d := by
      rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    rcases eq_or_ne u.val 0 with h0 | hne0
    · have hd1 : d = 1 := by simpa [h0] using hcop_val
      subst hd1
      exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, Nat.coprime_one_left 1⟩,
        Subsingleton.elim _ _⟩
    · have h1 : 1 ≤ u.val := Nat.one_le_iff_ne_zero.mpr hne0
      exact ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, u.val_lt.le⟩, hcop_val⟩,
        ZMod.natCast_zmod_val u⟩
  · intro a _
    have hpow : (ζ ^ j) ^ d = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
    rw [mul_comm, pow_mul, pow_val_natCast_eq_pow hpow a]

/-- In any integral domain $R$, for $d \ge 1$ (`[NeZero d]`), a primitive $d$-th root of unity
$\zeta \in R$, and $j \in \mathbb{N}$, `ZMod.unitRootSum d (ζ ^ j)` equals the coercion of the
integer Ramanujan sum `ZMod.intRamanujanSum d j` to $R$. -/
theorem unitRootSum_pow_eq_intRamanujanSum {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    [hd : NeZero d] {ζ : R} (hζ : IsPrimitiveRoot ζ d) (j : ℕ) :
    unitRootSum d (ζ ^ j) = (intRamanujanSum d j : R) := by
  revert hd
  induction d using Nat.recOnPosPrimePosCoprime generalizing ζ with
  | zero => intro hd; exact absurd rfl hd.out
  | one =>
    intro _
    have h1 : ζ = 1 := by simpa using hζ.pow_eq_one
    subst h1; simp [intRamanujanSum_one_left]
  | prime_pow p k hp hk =>
    intro _
    rw [unitRootSum_prime_pow_pow_of_isPrimitiveRoot hp hk hζ j,
      intRamanujanSum_prime_pow_ite_dvd hp hk (j : ℤ)]
    simp only [← Nat.cast_pow, Int.natCast_dvd_natCast]
    split_ifs <;> simp
  | coprime a b ha hb hcop iha ihb =>
    intro _
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    have hζa : IsPrimitiveRoot (ζ ^ b) a := hζ.pow (NeZero.pos _) (mul_comm a b)
    have hζb : IsPrimitiveRoot (ζ ^ a) b := hζ.pow (NeZero.pos _) rfl
    rw [unitRootSum_mul_pow hcop hζ.pow_eq_one j, mul_comm j b, pow_mul, iha hζa,
      mul_comm j a, pow_mul, ihb hζb, intRamanujanSum_mul_of_coprime hcop, Int.cast_mul]

/-- In any integral domain $R$, for $d \ge 1$ (`[NeZero d]`), a primitive $d$-th root of unity
$\zeta \in R$, and $j \in \mathbb{N}$,
$\sum_{1 \le a \le d,\, \gcd(a, d) = 1} \zeta^{aj} = c_d^{\mathbb{Z}}(j)$ in $R$. -/
theorem sum_Icc_coprime_pow_eq_intRamanujanSum {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    [NeZero d] {ζ : R} (hζ : IsPrimitiveRoot ζ d) (j : ℕ) :
    ∑ a ∈ (Finset.Icc 1 d).filter (fun a ↦ Nat.Coprime a d), ζ ^ (a * j) =
      (intRamanujanSum d j : R) := by
  rw [sum_Icc_coprime_pow_eq_unitRootSum hζ.pow_eq_one j,
    unitRootSum_pow_eq_intRamanujanSum hζ j]

private lemma zpow_eq_pow_mod_nat {K : Type*} [Field K] {d : ℕ} [NeZero d] {ζ : K}
    (hζ : IsPrimitiveRoot ζ d) (j : ℤ) :
    ζ ^ j = ζ ^ (j % (d : ℤ)).toNat := by
  have hd_pos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr (NeZero.pos d)
  set r : ℕ := (j % (d : ℤ)).toNat
  have hr : (r : ℤ) = j % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg j hd_pos.ne')
  have hzd : ζ ^ (d : ℤ) = 1 := by rw [zpow_natCast, hζ.pow_eq_one]
  conv_lhs => rw [← Int.emod_add_mul_ediv j (d : ℤ)]
  rw [zpow_add₀ (hζ.ne_zero (NeZero.ne d)), zpow_mul, hzd, one_zpow, mul_one, ← hr, zpow_natCast]

/-- Over any field $K$, for $d \ge 1$ (`[NeZero d]`), a primitive $d$-th root of unity
$\zeta \in K$, and $j \in \mathbb{Z}$, `ZMod.unitRootSum d (ζ ^ j)` equals the coercion of
`ZMod.intRamanujanSum d j` to $K$. -/
theorem unitRootSum_zpow_eq_intRamanujanSum {K : Type*} [Field K] {d : ℕ} [NeZero d]
    {ζ : K} (hζ : IsPrimitiveRoot ζ d) (j : ℤ) :
    unitRootSum d (ζ ^ j) = (intRamanujanSum d j : K) := by
  have hr : ((j % (d : ℤ)).toNat : ℤ) = j % (d : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg j (Int.natCast_pos.mpr (NeZero.pos d)).ne')
  rw [zpow_eq_pow_mod_nat hζ j, unitRootSum_pow_eq_intRamanujanSum hζ, hr, intRamanujanSum_emod]

/-- Over any field $K$, for $d \ge 1$ (`[NeZero d]`), a primitive $d$-th root of unity
$\zeta \in K$, and $j \in \mathbb{Z}$,
$\sum_{1 \le a \le d,\, \gcd(a, d) = 1} \zeta^{aj} = c_d^{\mathbb{Z}}(j)$ in $K$. -/
theorem sum_Icc_coprime_zpow_eq_intRamanujanSum {K : Type*} [Field K] {d : ℕ} [NeZero d]
    {ζ : K} (hζ : IsPrimitiveRoot ζ d) (j : ℤ) :
    ∑ a ∈ (Finset.Icc 1 d).filter (fun a ↦ Nat.Coprime a d), ζ ^ ((a : ℤ) * j) =
      (intRamanujanSum d j : K) := by
  have hpow : ∀ a : ℕ, ζ ^ ((a : ℤ) * j) = ζ ^ (a * (j % (d : ℤ)).toNat) := fun a ↦ by
    rw [mul_comm (a : ℤ) j, zpow_mul, zpow_eq_pow_mod_nat hζ j, zpow_natCast, ← pow_mul, mul_comm]
  have hr : ((j % (d : ℤ)).toNat : ℤ) = j % (d : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg j (Int.natCast_pos.mpr (NeZero.pos d)).ne')
  refine (Finset.sum_congr rfl fun a _ ↦ hpow a).trans ?_
  rw [sum_Icc_coprime_pow_eq_intRamanujanSum hζ, hr, intRamanujanSum_emod]

/-- Explicit evaluation of `ZMod.intRamanujanSum (2 * p ^ k) j` for an odd prime $p \ne 2$,
$k \ge 1$, and $j \in \mathbb{Z}$. -/
theorem intRamanujanSum_two_mul_prime_pow_ite_dvd {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) (j : ℤ) :
    intRamanujanSum (2 * p ^ k) j =
      if (2 * p ^ k : ℤ) ∣ j then ((p ^ (k - 1) * (p - 1) : ℕ) : ℤ)
      else if (2 * p ^ (k - 1) : ℤ) ∣ j then -(p ^ (k - 1) : ℤ)
      else if (p ^ k : ℤ) ∣ j then -((p ^ (k - 1) * (p - 1) : ℕ) : ℤ)
      else if (p ^ (k - 1) : ℤ) ∣ j then (p ^ (k - 1) : ℤ)
      else 0 := by
  have hcop2p : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h ↦ hp2 ((Nat.dvd_prime hp).mp h |>.resolve_left (by decide)).symm)
  have h2 : intRamanujanSum 2 j = if (2 : ℤ) ∣ j then 1 else -1 := by
    simpa using intRamanujanSum_prime_pow_ite_dvd Nat.prime_two (k := 1) le_rfl j
  have hpk := intRamanujanSum_prime_pow_ite_dvd hp hk j
  rw [Nat.totient_prime_pow hp hk] at hpk
  have hdvd_two_mul : ∀ m : ℕ, (2 * p ^ m : ℤ) ∣ j ↔ (2 : ℤ) ∣ j ∧ (p ^ m : ℤ) ∣ j := fun m ↦
    ⟨fun h ↦ ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩, fun ⟨h1, h2⟩ ↦ by
      simpa [Nat.cast_pow] using (Nat.isCoprime_iff_coprime.mpr (hcop2p.pow_right m)).mul_dvd h1
        (by simpa [Nat.cast_pow] using h2)⟩
  have hdvd_sub : (p ^ k : ℤ) ∣ j → (p ^ (k - 1) : ℤ) ∣ j :=
    dvd_trans (mod_cast Nat.pow_dvd_pow p (Nat.sub_le k 1))
  rw [intRamanujanSum_mul_of_coprime (hcop2p.pow_right k), h2, hpk]
  simp only [hdvd_two_mul]
  by_cases h2j : (2 : ℤ) ∣ j <;> by_cases hpkj : (p ^ k : ℤ) ∣ j <;>
    by_cases hpk1j : (p ^ (k - 1) : ℤ) ∣ j <;>
    first | exact absurd (hdvd_sub hpkj) hpk1j | simp [h2j, hpkj, hpk1j]

/-- When `orderOf (l : ZMod d) = d.totient` ($d \ge 1$), the $l$-cyclotomic coset of $1$ modulo
$d$ coincides with the unit finset `ZMod.unitFinset d`. -/
theorem cyclotomicCoset_one_eq_unitFinset_of_orderOf_eq_totient {d l : ℕ} [NeZero d]
    (hord : orderOf (l : ZMod d) = d.totient) :
    cyclotomicCoset d l 1 = unitFinset d := by
  have hord_pos : 0 < orderOf (l : ZMod d) := hord.symm ▸ Nat.totient_pos.mpr (NeZero.pos d)
  have hu : IsUnit (l : ZMod d) :=
    IsUnit.of_mul_eq_one ((l : ZMod d) ^ (orderOf (l : ZMod d) - 1))
      (by rw [← pow_succ', Nat.sub_add_cancel hord_pos, pow_orderOf_eq_one])
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
  · rcases mem_cyclotomicCoset.mp hx with ⟨k, rfl⟩
    rw [one_mul]; exact mem_unitFinset.mpr (hu.pow k)
  · rw [card_cyclotomicCoset_one ((isUnit_iff_coprime l d).mp hu), hord, card_unitFinset]

end PrimitiveRootRamanujan

end ZMod

open scoped Finset

namespace FiniteField

section OrbitDegreeAndTrace

private lemma frobenius_iterate_adjoin_val (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] (x : E) (i : ℕ) :
    let L := IntermediateField.adjoin F ({x} : Set E)
    have : FiniteDimensional F L :=
      IntermediateField.adjoin.finiteDimensional
        (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral
    have : Finite L := Module.finite_of_finite F
    (((FiniteField.frobeniusAlgEquivOfAlgebraic F L ^ i)
      ⟨x, IntermediateField.subset_adjoin F {x} (Set.mem_singleton x)⟩ : L) : E) =
      x ^ (Fintype.card F ^ i) := by
  intro L hfd hfin
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  rfl

private lemma toFinset_finite_orbit_eq_image_range_finrank (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [DecidableEq E] [Algebra F E] [Algebra.IsAlgebraic F E] (x : E) :
    (TauCeti.FiniteField.finite_orbit F x).toFinset =
      (Finset.range (Module.finrank F (IntermediateField.adjoin F ({x} : Set E)))).image
        (fun i ↦ x ^ (Fintype.card F ^ i)) ∧
      Set.InjOn (fun i ↦ x ^ (Fintype.card F ^ i))
        (Finset.range (Module.finrank F (IntermediateField.adjoin F ({x} : Set E)))) := by
  let L := IntermediateField.adjoin F ({x} : Set E)
  have hint : IsIntegral F x := (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral
  have hfd : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional hint
  have hfin : Finite L := Module.finite_of_finite F
  let α : L := ⟨x, IntermediateField.subset_adjoin F {x} (Set.mem_singleton x)⟩
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic F L
  have hinj : Set.InjOn (fun i ↦ x ^ (Fintype.card F ^ i))
      (Finset.range (Module.finrank F L)) := by
    intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.coe_range, Set.mem_Iio] at hi₁ hi₂
    have hα_eq : (φ ^ i₁) α = (φ ^ i₂) α := by
      ext
      rw [frobenius_iterate_adjoin_val F x i₁, frobenius_iterate_adjoin_val F x i₂]
      exact heq
    have hom_eq : ((φ ^ i₁ : L ≃ₐ[F] L) : L →ₐ[F] L) = ((φ ^ i₂ : L ≃ₐ[F] L) : L →ₐ[F] L) :=
      (IntermediateField.adjoin.powerBasis hint).algHom_ext hα_eq
    have hequiv : φ ^ i₁ = φ ^ i₂ := AlgEquiv.coe_toAlgHom_injective hom_eq
    exact congrArg Fin.val ((FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F L).injective
      (a₁ := ⟨i₁, hi₁⟩) (a₂ := ⟨i₂, hi₂⟩) hequiv)
  refine ⟨(Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_).symm, hinj⟩
  · rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact (Set.Finite.mem_toFinset _).mpr (TauCeti.FiniteField.pow_card_pow_mem_orbit F x i)
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range, IntermediateField.adjoin.finrank hint,
      ← TauCeti.FiniteField.natCard_orbit_eq_natDegree_minpoly F x, Nat.card_coe_set_eq,
      Set.ncard_eq_toFinset_card _ (TauCeti.FiniteField.finite_orbit F x)]

/-- Over a finite field $F$ and an $F$-algebra field $E$, any primitive $d$-th root of unity
$\zeta \in E$ ($d \ge 1$) forces $\gcd(\lvert F \rvert, d) = 1$. -/
theorem coprime_card_of_isPrimitiveRoot (F : Type*) [Field F] [Fintype F] {E : Type*}
    [Field E] [Algebra F E] {d : ℕ} [NeZero d] {ζ : E} (hζ : IsPrimitiveRoot ζ d) :
    (Fintype.card F).Coprime d := by
  obtain ⟨p, hcharF, f, hp, hcard⟩ := FiniteField.card' F
  have : Fact p.Prime := ⟨hp⟩
  have hcharE : CharP E p :=
    (RingHom.charP_iff (algebraMap F E) (algebraMap F E).injective p).mp hcharF
  have hndvd : ¬ p ∣ d := by
    rintro ⟨k, rfl⟩
    have hk0 : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (p * k)))
    have hpow : (ζ ^ k - 1) ^ p = 0 := by
      rw [sub_pow_char, one_pow, ← pow_mul, mul_comm, hζ.pow_eq_one, sub_self]
    have hdvd := hζ.dvd_of_pow_eq_one k (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow))
    exact absurd (Nat.le_of_dvd hk0 hdvd) (not_le.mpr (lt_mul_of_one_lt_left hk0 hp.one_lt))
  exact hcard ▸ (hp.coprime_iff_not_dvd.mpr hndvd).pow_left (f : ℕ)

/-- For a finite field $F$, an algebraic extension $E/F$, and a primitive $d$-th root of unity
$\zeta \in E$ ($d \ge 1$), the $F$-Frobenius orbit of $\zeta$ has cardinality
$\mathrm{ord}_{\mathbb{Z}/d\mathbb{Z}}(\lvert F \rvert)$. -/
theorem card_toFinset_finite_orbit_of_isPrimitiveRoot (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {d : ℕ} [NeZero d]
    {ζ : E} (hζ : IsPrimitiveRoot ζ d) :
    #(TauCeti.FiniteField.finite_orbit F ζ).toFinset = orderOf (Fintype.card F : ZMod d) := by
  classical
  have hcop := coprime_card_of_isPrimitiveRoot F hζ
  have hζ1 : ζ ^ (1 : ZMod d).val = ζ := by
    simpa using ZMod.pow_val_natCast_eq_pow hζ.pow_eq_one 1
  calc #(TauCeti.FiniteField.finite_orbit F ζ).toFinset
      = #(TauCeti.FiniteField.finite_orbit F (ζ ^ (1 : ZMod d).val)).toFinset := by rw [hζ1]
    _ = #((ZMod.cyclotomicCoset d (Fintype.card F) 1).image (fun i : ZMod d ↦ ζ ^ i.val)) := by
      rw [ZMod.toFinset_finite_orbit_pow_val F hζ 1]
    _ = #(ZMod.cyclotomicCoset d (Fintype.card F) 1) :=
      Finset.card_image_of_injective _ (ZMod.pow_val_injective hζ)
    _ = orderOf (Fintype.card F : ZMod d) := ZMod.card_cyclotomicCoset_one hcop

/-- For a finite field $F$, an algebraic extension $E/F$, and a primitive $d$-th root of unity
$\zeta \in E$ ($d \ge 1$), the minimal polynomial $\mathrm{minpoly}_F(\zeta)$ has degree
$\mathrm{ord}_{\mathbb{Z}/d\mathbb{Z}}(\lvert F \rvert)$. -/
theorem natDegree_minpoly_of_isPrimitiveRoot (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {d : ℕ} [NeZero d]
    {ζ : E} (hζ : IsPrimitiveRoot ζ d) :
    (minpoly F ζ).natDegree = orderOf (Fintype.card F : ZMod d) := by
  classical
  rw [← TauCeti.FiniteField.natCard_orbit_eq_natDegree_minpoly F ζ, Nat.card_coe_set_eq,
    Set.ncard_eq_toFinset_card _ (TauCeti.FiniteField.finite_orbit F ζ),
    card_toFinset_finite_orbit_of_isPrimitiveRoot F hζ]

/-- For a finite field $F$, an algebraic extension $E/F$, and a primitive $d$-th root of unity
$\zeta \in E$ ($d \ge 1$),
$[F(\zeta) : F] = \mathrm{ord}_{\mathbb{Z}/d\mathbb{Z}}(\lvert F \rvert)$. -/
theorem finrank_adjoin_of_isPrimitiveRoot (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {d : ℕ} [NeZero d]
    {ζ : E} (hζ : IsPrimitiveRoot ζ d) :
    Module.finrank F (IntermediateField.adjoin F ({ζ} : Set E)) =
      orderOf (Fintype.card F : ZMod d) := by
  have hint : IsIntegral F ζ := (Algebra.IsAlgebraic.isAlgebraic (R := F) ζ).isIntegral
  rw [IntermediateField.adjoin.finrank hint, natDegree_minpoly_of_isPrimitiveRoot F hζ]

private lemma toFinset_finite_orbit_eq_image_range_orderOf (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [DecidableEq E] [Algebra F E] [Algebra.IsAlgebraic F E]
    {d : ℕ} [NeZero d] {ζ : E} (hζ : IsPrimitiveRoot ζ d) :
    (TauCeti.FiniteField.finite_orbit F ζ).toFinset =
      (Finset.range (orderOf (Fintype.card F : ZMod d))).image
        (fun i ↦ ζ ^ (Fintype.card F ^ i)) ∧
      Set.InjOn (fun i ↦ ζ ^ (Fintype.card F ^ i))
        (Finset.range (orderOf (Fintype.card F : ZMod d))) := by
  have h := toFinset_finite_orbit_eq_image_range_finrank F ζ
  rwa [finrank_adjoin_of_isPrimitiveRoot F hζ] at h

/-- For a finite field $F$, an algebraic extension $E/F$, a primitive $d$-th root of unity
$\zeta \in E$ ($d \ge 1$), and $j \in \mathbb{N}$, summing $\gamma^j$ over the $F$-Frobenius
orbit of $\zeta$ equals $\sum_{i=0}^{\mathrm{ord}(|F| \bmod d)-1} (\zeta^j)^{|F|^i}$. -/
theorem sum_orbit_pow_eq_sum_range (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {d : ℕ} [NeZero d]
    {ζ : E} (hζ : IsPrimitiveRoot ζ d) (j : ℕ) :
    ∑ γ ∈ (TauCeti.FiniteField.finite_orbit F ζ).toFinset, γ ^ j =
      ∑ i ∈ Finset.range (orderOf (Fintype.card F : ZMod d)),
        (ζ ^ j) ^ (Fintype.card F ^ i) := by
  classical
  obtain ⟨him, hinj⟩ := toFinset_finite_orbit_eq_image_range_orderOf F hζ
  rw [him, Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm, pow_mul]

/-- For a finite field $F$, an algebraic extension $E/F$, a primitive $d$-th root of unity
$\zeta \in E$ ($d \ge 1$), and $j \in \mathbb{Z}$, summing $\gamma^j$ over the $F$-Frobenius
orbit of $\zeta$ equals $\sum_{i=0}^{\mathrm{ord}(|F| \bmod d)-1} (\zeta^j)^{|F|^i}$. -/
theorem sum_orbit_zpow_eq_sum_range (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {d : ℕ} [NeZero d]
    {ζ : E} (hζ : IsPrimitiveRoot ζ d) (j : ℤ) :
    ∑ γ ∈ (TauCeti.FiniteField.finite_orbit F ζ).toFinset, γ ^ j =
      ∑ i ∈ Finset.range (orderOf (Fintype.card F : ZMod d)),
        (ζ ^ j) ^ (Fintype.card F ^ i) := by
  classical
  obtain ⟨him, hinj⟩ := toFinset_finite_orbit_eq_image_range_orderOf F hζ
  rw [him, Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

private lemma algebraMap_trace_adjoin_eq_sum_range_finrank (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
    (x : E) (a : IntermediateField.adjoin F ({x} : Set E)) :
    algebraMap F E (Algebra.trace F (IntermediateField.adjoin F ({x} : Set E)) a) =
      ∑ i ∈ Finset.range (Module.finrank F (IntermediateField.adjoin F ({x} : Set E))),
        (a : E) ^ (Fintype.card F ^ i) := by
  let L := IntermediateField.adjoin F ({x} : Set E)
  have : FiniteDimensional F L :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral
  have : Finite L := Module.finite_of_finite F
  rw [IsScalarTower.algebraMap_apply F L E, FiniteField.algebraMap_trace_eq_sum_pow F L a, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_pow, Nat.card_eq_fintype_card]; rfl

/-- Over a finite field $F$ and algebraic extension $E/F$, for any $x \in E$ and $j \in \mathbb{N}$,
the field trace $\mathrm{Tr}_{F(x)/F}(x^j)$ mapped into $E$ equals the power sum over the
$F$-Frobenius orbit of $x$. -/
theorem algebraMap_trace_adjoin_pow_eq_sum_orbit (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] (x : E) (j : ℕ) :
    algebraMap F E (Algebra.trace F (IntermediateField.adjoin F ({x} : Set E))
      (⟨x, IntermediateField.subset_adjoin F {x} (Set.mem_singleton x)⟩ ^ j)) =
      ∑ γ ∈ (TauCeti.FiniteField.finite_orbit F x).toFinset, γ ^ j := by
  classical
  obtain ⟨him, hinj⟩ := toFinset_finite_orbit_eq_image_range_finrank F x
  rw [algebraMap_trace_adjoin_eq_sum_range_finrank, him, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (x ^ j) ^ (Fintype.card F ^ i) = (x ^ (Fintype.card F ^ i)) ^ j
  rw [← pow_mul, mul_comm, pow_mul]

/-- Over a finite field $F$ and algebraic extension $E/F$, for any $x \in E$ and $j \in \mathbb{Z}$,
the field trace $\mathrm{Tr}_{F(x)/F}(x^j)$ mapped into $E$ equals the power sum over the
$F$-Frobenius orbit of $x$. -/
theorem algebraMap_trace_adjoin_zpow_eq_sum_orbit (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] (x : E) (j : ℤ) :
    algebraMap F E (Algebra.trace F (IntermediateField.adjoin F ({x} : Set E))
      (⟨x, IntermediateField.subset_adjoin F {x} (Set.mem_singleton x)⟩ ^ j)) =
      ∑ γ ∈ (TauCeti.FiniteField.finite_orbit F x).toFinset, γ ^ j := by
  classical
  obtain ⟨him, hinj⟩ := toFinset_finite_orbit_eq_image_range_finrank F x
  rw [algebraMap_trace_adjoin_eq_sum_range_finrank, him, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (x ^ j) ^ (Fintype.card F ^ i) = (x ^ (Fintype.card F ^ i)) ^ j
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

private lemma toFinset_finite_orbit_eq_of_mem_orbit (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {x x' : E}
    (hx' : x' ∈ MulAction.orbit
      (Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic F E)) x) :
    (TauCeti.FiniteField.finite_orbit F x').toFinset =
      (TauCeti.FiniteField.finite_orbit F x).toFinset := by
  rw [← Finset.coe_inj, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset,
    MulAction.orbit_eq_iff.mpr hx']

/-- Elements in the same $F$-Frobenius orbit have identical orbit $\mathbb{N}$-power sums. -/
theorem sum_orbit_pow_eq_of_mem_orbit (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {x x' : E}
    (hx' : x' ∈ MulAction.orbit (Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic F E)) x)
    (j : ℕ) :
    ∑ γ ∈ (TauCeti.FiniteField.finite_orbit F x').toFinset, γ ^ j =
      ∑ γ ∈ (TauCeti.FiniteField.finite_orbit F x).toFinset, γ ^ j := by
  rw [toFinset_finite_orbit_eq_of_mem_orbit F hx']

/-- Elements in the same $F$-Frobenius orbit have identical orbit $\mathbb{Z}$-power sums. -/
theorem sum_orbit_zpow_eq_of_mem_orbit (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {x x' : E}
    (hx' : x' ∈ MulAction.orbit (Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic F E)) x)
    (j : ℤ) :
    ∑ γ ∈ (TauCeti.FiniteField.finite_orbit F x').toFinset, γ ^ j =
      ∑ γ ∈ (TauCeti.FiniteField.finite_orbit F x).toFinset, γ ^ j := by
  rw [toFinset_finite_orbit_eq_of_mem_orbit F hx']

/-- Elements in the same $F$-Frobenius orbit have equal field traces $\mathrm{Tr}_{F(x)/F}(x^j)$
($j \in \mathbb{N}$). -/
theorem trace_adjoin_pow_eq_of_mem_orbit (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {x x' : E}
    (hx' : x' ∈ MulAction.orbit (Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic F E)) x)
    (j : ℕ) :
    Algebra.trace F (IntermediateField.adjoin F ({x'} : Set E))
      (⟨x', IntermediateField.subset_adjoin F {x'} (Set.mem_singleton x')⟩ ^ j) =
      Algebra.trace F (IntermediateField.adjoin F ({x} : Set E))
        (⟨x, IntermediateField.subset_adjoin F {x} (Set.mem_singleton x)⟩ ^ j) := by
  apply (algebraMap F E).injective
  rw [algebraMap_trace_adjoin_pow_eq_sum_orbit, algebraMap_trace_adjoin_pow_eq_sum_orbit,
    sum_orbit_pow_eq_of_mem_orbit F hx' j]

/-- Elements in the same $F$-Frobenius orbit have equal field traces $\mathrm{Tr}_{F(x)/F}(x^j)$
($j \in \mathbb{Z}$). -/
theorem trace_adjoin_zpow_eq_of_mem_orbit (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {x x' : E}
    (hx' : x' ∈ MulAction.orbit (Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic F E)) x)
    (j : ℤ) :
    Algebra.trace F (IntermediateField.adjoin F ({x'} : Set E))
      (⟨x', IntermediateField.subset_adjoin F {x'} (Set.mem_singleton x')⟩ ^ j) =
      Algebra.trace F (IntermediateField.adjoin F ({x} : Set E))
        (⟨x, IntermediateField.subset_adjoin F {x} (Set.mem_singleton x)⟩ ^ j) := by
  apply (algebraMap F E).injective
  rw [algebraMap_trace_adjoin_zpow_eq_sum_orbit, algebraMap_trace_adjoin_zpow_eq_sum_orbit,
    sum_orbit_zpow_eq_of_mem_orbit F hx' j]

/-- For a finite extension $L/F$ of degree
$[L : F] = \mathrm{ord}_{\mathbb{Z}/d\mathbb{Z}}(\lvert F \rvert)$, $x \in L$, and
$j \in \mathbb{N}$,
$\mathrm{Tr}_{L/F}(x^j) = \sum_{i=0}^{\mathrm{ord}(|F| \bmod d)-1} (x^j)^{|F|^i}$ inside $L$. -/
theorem algebraMap_trace_pow_eq_sum_range (F L : Type*) [Field F] [Fintype F]
    [Field L] [Algebra F L] [Module.Finite F L] {d : ℕ}
    (hfin : Module.finrank F L = orderOf (Fintype.card F : ZMod d)) (x : L) (j : ℕ) :
    algebraMap F L (Algebra.trace F L (x ^ j)) =
      ∑ i ∈ Finset.range (orderOf (Fintype.card F : ZMod d)),
        (x ^ j) ^ (Fintype.card F ^ i) := by
  have : Finite L := Module.finite_of_finite F
  rw [FiniteField.algebraMap_trace_eq_sum_pow F L (x ^ j), hfin, Nat.card_eq_fintype_card]

/-- For a finite extension $L/F$ of degree
$[L : F] = \mathrm{ord}_{\mathbb{Z}/d\mathbb{Z}}(\lvert F \rvert)$, $x \in L$, and
$j \in \mathbb{Z}$,
$\mathrm{Tr}_{L/F}(x^j) = \sum_{i=0}^{\mathrm{ord}(|F| \bmod d)-1} (x^j)^{|F|^i}$ inside $L$. -/
theorem algebraMap_trace_zpow_eq_sum_range (F L : Type*) [Field F] [Fintype F]
    [Field L] [Algebra F L] [Module.Finite F L] {d : ℕ}
    (hfin : Module.finrank F L = orderOf (Fintype.card F : ZMod d)) (x : L) (j : ℤ) :
    algebraMap F L (Algebra.trace F L (x ^ j)) =
      ∑ i ∈ Finset.range (orderOf (Fintype.card F : ZMod d)),
        (x ^ j) ^ (Fintype.card F ^ i) := by
  have : Finite L := Module.finite_of_finite F
  rw [FiniteField.algebraMap_trace_eq_sum_pow F L (x ^ j), hfin, Nat.card_eq_fintype_card]

private lemma module_finite_of_finrank_eq_orderOf (F : Type*) [Field F] [Fintype F]
    {L : Type*} [Field L] [Algebra F L] {d : ℕ} [NeZero d]
    (hfin : Module.finrank F L = orderOf (Fintype.card F : ZMod d))
    {ζ : L} (hζ : IsPrimitiveRoot ζ d) : Module.Finite F L := by
  have hord_pos : 0 < orderOf (Fintype.card F : ZMod d) := by
    rw [← ZMod.coe_unitOfCoprime _ (coprime_card_of_isPrimitiveRoot F hζ), orderOf_units]
    exact (isOfFinOrder_of_finite _).orderOf_pos
  exact Module.finite_of_finrank_pos (hfin ▸ hord_pos)

/-- For an algebraic extension $L/F$ of degree
$[L : F] = \mathrm{ord}_{\mathbb{Z}/d\mathbb{Z}}(\lvert F \rvert)$ containing a primitive $d$-th
root of unity $\zeta \in L$ ($d \ge 1$), $\mathrm{Tr}_{L/F}(\zeta^j)$ coincides with the orbit sum
$\sum_{\gamma \in \mathcal{O}_F(\zeta)} \gamma^j$ ($j \in \mathbb{N}$). -/
theorem algebraMap_trace_pow_eq_sum_orbit (F : Type*) [Field F] [Fintype F]
    {L : Type*} [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] {d : ℕ} [NeZero d]
    (hfin : Module.finrank F L = orderOf (Fintype.card F : ZMod d))
    {ζ : L} (hζ : IsPrimitiveRoot ζ d) (j : ℕ) :
    algebraMap F L (Algebra.trace F L (ζ ^ j)) =
      ∑ γ ∈ (TauCeti.FiniteField.finite_orbit F ζ).toFinset, γ ^ j := by
  have : Module.Finite F L := module_finite_of_finrank_eq_orderOf F hfin hζ
  rw [algebraMap_trace_pow_eq_sum_range F L hfin ζ j, ← sum_orbit_pow_eq_sum_range F hζ j]

/-- For an algebraic extension $L/F$ of degree
$[L : F] = \mathrm{ord}_{\mathbb{Z}/d\mathbb{Z}}(\lvert F \rvert)$ containing a primitive $d$-th
root of unity $\zeta \in L$ ($d \ge 1$), $\mathrm{Tr}_{L/F}(\zeta^j)$ coincides with the orbit sum
$\sum_{\gamma \in \mathcal{O}_F(\zeta)} \gamma^j$ ($j \in \mathbb{Z}$). -/
theorem algebraMap_trace_zpow_eq_sum_orbit (F : Type*) [Field F] [Fintype F]
    {L : Type*} [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] {d : ℕ} [NeZero d]
    (hfin : Module.finrank F L = orderOf (Fintype.card F : ZMod d))
    {ζ : L} (hζ : IsPrimitiveRoot ζ d) (j : ℤ) :
    algebraMap F L (Algebra.trace F L (ζ ^ j)) =
      ∑ γ ∈ (TauCeti.FiniteField.finite_orbit F ζ).toFinset, γ ^ j := by
  have : Module.Finite F L := module_finite_of_finrank_eq_orderOf F hfin hζ
  rw [algebraMap_trace_zpow_eq_sum_range F L hfin ζ j, ← sum_orbit_zpow_eq_sum_range F hζ j]

end OrbitDegreeAndTrace

section SingleOrbitRamanujan

/-- **Single-orbit parametrization**: when $\mathrm{ord}_{\mathbb{Z}/d\mathbb{Z}}(\lvert F \rvert)
= \varphi(d)$ ($d \ge 1$), the $F$-Frobenius orbit of a primitive $d$-th root of unity $\zeta$
equals $\{\zeta^{\widetilde{u}} : u \in (\mathbb{Z}/d\mathbb{Z})^\times\}$. -/
theorem toFinset_finite_orbit_eq_image_unitFinset_of_orderOf_eq_totient
    (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [DecidableEq E]
    [Algebra F E] [Algebra.IsAlgebraic F E] {d : ℕ} [NeZero d]
    (hord : orderOf (Fintype.card F : ZMod d) = d.totient)
    {ζ : E} (hζ : IsPrimitiveRoot ζ d) :
    (TauCeti.FiniteField.finite_orbit F ζ).toFinset =
      (ZMod.unitFinset d).image (fun u ↦ ζ ^ u.val) := by
  have hζ1 : ζ ^ (1 : ZMod d).val = ζ := by
    simpa using ZMod.pow_val_natCast_eq_pow hζ.pow_eq_one 1
  conv_lhs => rw [← hζ1]
  rw [ZMod.toFinset_finite_orbit_pow_val F hζ 1,
    ZMod.cyclotomicCoset_one_eq_unitFinset_of_orderOf_eq_totient hord]

/-- **Single-orbit Ramanujan sum** ($\mathbb{N}$-power): when
$\mathrm{ord}_{\mathbb{Z}/d\mathbb{Z}}(\lvert F \rvert) = \varphi(d)$ ($d \ge 1$),
$\sum_{\gamma \in \mathcal{O}_F(\zeta)} \gamma^j = c_d^{\mathbb{Z}}(j)$ in $E$. -/
theorem sum_orbit_pow_eq_intRamanujanSum (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {d : ℕ} [NeZero d]
    (hord : orderOf (Fintype.card F : ZMod d) = d.totient)
    {ζ : E} (hζ : IsPrimitiveRoot ζ d) (j : ℕ) :
    ∑ γ ∈ (TauCeti.FiniteField.finite_orbit F ζ).toFinset, γ ^ j =
      (ZMod.intRamanujanSum d j : E) := by
  classical
  rw [toFinset_finite_orbit_eq_image_unitFinset_of_orderOf_eq_totient F hord hζ,
    Finset.sum_image (fun _ _ _ _ h ↦ ZMod.pow_val_injective hζ h)]
  have hsum : ∑ u ∈ ZMod.unitFinset d, (ζ ^ u.val) ^ j =
      ∑ u ∈ ZMod.unitFinset d, (ζ ^ j) ^ u.val :=
    Finset.sum_congr rfl fun u _ ↦ by rw [← pow_mul, mul_comm, pow_mul]
  rw [hsum, ← ZMod.unitRootSum_def, ZMod.unitRootSum_pow_eq_intRamanujanSum hζ j]

/-- **Single-orbit Ramanujan sum** ($\mathbb{Z}$-power): when
$\mathrm{ord}_{\mathbb{Z}/d\mathbb{Z}}(\lvert F \rvert) = \varphi(d)$ ($d \ge 1$),
$\sum_{\gamma \in \mathcal{O}_F(\zeta)} \gamma^j = c_d^{\mathbb{Z}}(j)$ in $E$. -/
theorem sum_orbit_zpow_eq_intRamanujanSum (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {d : ℕ} [NeZero d]
    (hord : orderOf (Fintype.card F : ZMod d) = d.totient)
    {ζ : E} (hζ : IsPrimitiveRoot ζ d) (j : ℤ) :
    ∑ γ ∈ (TauCeti.FiniteField.finite_orbit F ζ).toFinset, γ ^ j =
      (ZMod.intRamanujanSum d j : E) := by
  classical
  rw [toFinset_finite_orbit_eq_image_unitFinset_of_orderOf_eq_totient F hord hζ,
    Finset.sum_image (fun _ _ _ _ h ↦ ZMod.pow_val_injective hζ h)]
  have hsum : ∑ u ∈ ZMod.unitFinset d, (ζ ^ u.val) ^ j =
      ∑ u ∈ ZMod.unitFinset d, (ζ ^ j) ^ u.val :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  rw [hsum, ← ZMod.unitRootSum_def, ZMod.unitRootSum_zpow_eq_intRamanujanSum hζ j]

/-- **Single-orbit adjoin trace = integer Ramanujan sum** ($\mathbb{N}$-power): when
$\mathrm{ord}_{\mathbb{Z}/d\mathbb{Z}}(\lvert F \rvert) = \varphi(d)$ ($d \ge 1$),
$\mathrm{Tr}_{F(\zeta)/F}(\zeta^j) = c_d^{\mathbb{Z}}(j)$ in $F$. -/
theorem trace_adjoin_pow_eq_intRamanujanSum (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {d : ℕ} [NeZero d]
    (hord : orderOf (Fintype.card F : ZMod d) = d.totient)
    {ζ : E} (hζ : IsPrimitiveRoot ζ d) (j : ℕ) :
    Algebra.trace F (IntermediateField.adjoin F ({ζ} : Set E))
      (⟨ζ, IntermediateField.subset_adjoin F {ζ} (Set.mem_singleton ζ)⟩ ^ j) =
      (ZMod.intRamanujanSum d j : F) := by
  apply (algebraMap F E).injective
  rw [algebraMap_trace_adjoin_pow_eq_sum_orbit,
    sum_orbit_pow_eq_intRamanujanSum F hord hζ j, map_intCast]

/-- **Single-orbit adjoin trace = integer Ramanujan sum** ($\mathbb{Z}$-power): when
$\mathrm{ord}_{\mathbb{Z}/d\mathbb{Z}}(\lvert F \rvert) = \varphi(d)$ ($d \ge 1$),
$\mathrm{Tr}_{F(\zeta)/F}(\zeta^j) = c_d^{\mathbb{Z}}(j)$ in $F$. -/
theorem trace_adjoin_zpow_eq_intRamanujanSum (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {d : ℕ} [NeZero d]
    (hord : orderOf (Fintype.card F : ZMod d) = d.totient)
    {ζ : E} (hζ : IsPrimitiveRoot ζ d) (j : ℤ) :
    Algebra.trace F (IntermediateField.adjoin F ({ζ} : Set E))
      (⟨ζ, IntermediateField.subset_adjoin F {ζ} (Set.mem_singleton ζ)⟩ ^ j) =
      (ZMod.intRamanujanSum d j : F) := by
  apply (algebraMap F E).injective
  rw [algebraMap_trace_adjoin_zpow_eq_sum_orbit,
    sum_orbit_zpow_eq_intRamanujanSum F hord hζ j, map_intCast]

/-- **Single-orbit general extension trace = integer Ramanujan sum** ($\mathbb{N}$-power): for any
extension $L/F$ of degree $\varphi(d)$ ($d \ge 1$) with
$\mathrm{ord}_{\mathbb{Z}/d\mathbb{Z}}(\lvert F \rvert) = \varphi(d)$ and any primitive $d$-th
root of unity $\zeta \in L$, $\mathrm{Tr}_{L/F}(\zeta^j) = c_d^{\mathbb{Z}}(j)$ in $F$. -/
theorem trace_pow_eq_intRamanujanSum (F : Type*) [Field F] [Fintype F]
    {L : Type*} [Field L] [Algebra F L] {d : ℕ} [NeZero d]
    (hord : orderOf (Fintype.card F : ZMod d) = d.totient)
    (hfin : Module.finrank F L = d.totient)
    {ζ : L} (hζ : IsPrimitiveRoot ζ d) (j : ℕ) :
    Algebra.trace F L (ζ ^ j) = (ZMod.intRamanujanSum d j : F) := by
  have : Module.Finite F L :=
    Module.finite_of_finrank_pos (hfin ▸ Nat.totient_pos.mpr (NeZero.pos d))
  have : Algebra.IsAlgebraic F L := Algebra.IsAlgebraic.of_finite F L
  apply (algebraMap F L).injective
  rw [algebraMap_trace_pow_eq_sum_orbit F (hfin.trans hord.symm) hζ j,
    sum_orbit_pow_eq_intRamanujanSum F hord hζ j, map_intCast]

/-- **Single-orbit general extension trace = integer Ramanujan sum** ($\mathbb{Z}$-power): for any
extension $L/F$ of degree $\varphi(d)$ ($d \ge 1$) with
$\mathrm{ord}_{\mathbb{Z}/d\mathbb{Z}}(\lvert F \rvert) = \varphi(d)$ and any primitive $d$-th
root of unity $\zeta \in L$, $\mathrm{Tr}_{L/F}(\zeta^j) = c_d^{\mathbb{Z}}(j)$ in $F$. -/
theorem trace_zpow_eq_intRamanujanSum (F : Type*) [Field F] [Fintype F]
    {L : Type*} [Field L] [Algebra F L] {d : ℕ} [NeZero d]
    (hord : orderOf (Fintype.card F : ZMod d) = d.totient)
    (hfin : Module.finrank F L = d.totient)
    {ζ : L} (hζ : IsPrimitiveRoot ζ d) (j : ℤ) :
    Algebra.trace F L (ζ ^ j) = (ZMod.intRamanujanSum d j : F) := by
  have : Module.Finite F L :=
    Module.finite_of_finrank_pos (hfin ▸ Nat.totient_pos.mpr (NeZero.pos d))
  have : Algebra.IsAlgebraic F L := Algebra.IsAlgebraic.of_finite F L
  apply (algebraMap F L).injective
  rw [algebraMap_trace_zpow_eq_sum_orbit F (hfin.trans hord.symm) hζ j,
    sum_orbit_zpow_eq_intRamanujanSum F hord hζ j, map_intCast]

/-- Explicit prime-power trace evaluation: when
$[L : F] = \varphi(p^k) = \mathrm{ord}(|F| \bmod p^k)$ ($p$ prime, $k \ge 1$) and $\zeta \in L$ is
a primitive $p^k$-th root of unity, $\mathrm{Tr}_{L/F}(\zeta^j)$ evaluates via the three-branch
prime-power divisibility law. -/
theorem trace_zpow_prime_pow_of_orderOf_eq_totient (F : Type*) [Field F] [Fintype F]
    {L : Type*} [Field L] [Algebra F L] {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hord : orderOf (Fintype.card F : ZMod (p ^ k)) = (p ^ k).totient)
    (hfin : Module.finrank F L = (p ^ k).totient)
    {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ k)) (j : ℤ) :
    Algebra.trace F L (ζ ^ j) =
      if (p ^ k : ℤ) ∣ j then ((p ^ k).totient : F)
      else if (p ^ (k - 1) : ℤ) ∣ j then -(p ^ (k - 1) : F)
      else 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [trace_zpow_eq_intRamanujanSum F hord hfin hζ j,
    ZMod.intRamanujanSum_prime_pow_ite_dvd hp hk j]
  split_ifs <;> simp

/-- Explicit twice-prime-power trace evaluation: when
$[L : F] = \varphi(2 p^k) = \mathrm{ord}(|F| \bmod 2 p^k)$ ($p \ne 2$ odd prime, $k \ge 1$) and
$\zeta \in L$ is a primitive $2 p^k$-th root of unity, $\mathrm{Tr}_{L/F}(\zeta^j)$ evaluates via
the five-branch divisibility law. -/
theorem trace_zpow_two_mul_prime_pow_of_orderOf_eq_totient (F : Type*) [Field F] [Fintype F]
    {L : Type*} [Field L] [Algebra F L] {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hord : orderOf (Fintype.card F : ZMod (2 * p ^ k)) = (2 * p ^ k).totient)
    (hfin : Module.finrank F L = (2 * p ^ k).totient)
    {ζ : L} (hζ : IsPrimitiveRoot ζ (2 * p ^ k)) (j : ℤ) :
    Algebra.trace F L (ζ ^ j) =
      if (2 * p ^ k : ℤ) ∣ j then ((p ^ (k - 1) * (p - 1) : ℕ) : F)
      else if (2 * p ^ (k - 1) : ℤ) ∣ j then -(p ^ (k - 1) : F)
      else if (p ^ k : ℤ) ∣ j then -((p ^ (k - 1) * (p - 1) : ℕ) : F)
      else if (p ^ (k - 1) : ℤ) ∣ j then (p ^ (k - 1) : F)
      else 0 := by
  have : NeZero (2 * p ^ k) := ⟨mul_ne_zero two_ne_zero (pow_ne_zero k hp.ne_zero)⟩
  rw [trace_zpow_eq_intRamanujanSum F hord hfin hζ j,
    ZMod.intRamanujanSum_two_mul_prime_pow_ite_dvd hp hp2 hk j]
  split_ifs <;> simp

end SingleOrbitRamanujan

end FiniteField

section CyclotomicIrreducibility

namespace Polynomial

open _root_.Polynomial

/-- **Irreducibility criterion for cyclotomic polynomials over finite fields**: for a finite field
$F$ and $n \in \mathbb{N}$ with $\gcd(\lvert F \rvert, n) = 1$ (which forces $n \ge 1$),
$\Phi_n(X) \in F[X]$ is irreducible over $F$ if and only if
$\mathrm{ord}_{\mathbb{Z}/n\mathbb{Z}}(\lvert F \rvert) = \varphi(n)$. -/
theorem irreducible_cyclotomic_iff_orderOf_eq_totient (F : Type*) [Field F] [Fintype F]
    {n : ℕ} (hcop : (Fintype.card F).Coprime n) :
    Irreducible (cyclotomic n F) ↔ orderOf (Fintype.card F : ZMod n) = n.totient := by
  obtain ⟨p, _, f, hp, hcard⟩ := _root_.FiniteField.card' F
  have : Fact p.Prime := ⟨hp⟩
  have hpn : p.Coprime n := (hcard ▸ hcop).coprime_dvd_left (dvd_pow_self p f.ne_zero)
  have hord_eq :
      orderOf (_root_.ZMod.unitOfCoprime (p ^ (f : ℕ)) (hpn.pow_left (f : ℕ))) =
        orderOf (Fintype.card F : ZMod n) := by
    rw [← orderOf_units, _root_.ZMod.coe_unitOfCoprime, hcard]
  refine ⟨fun hirr ↦ ?_, fun hord ↦ ?_⟩
  · have hdeg := natDegree_of_dvd_cyclotomic_of_irreducible hcard hpn dvd_rfl hirr
    rw [natDegree_cyclotomic, hord_eq] at hdeg
    exact hdeg.symm
  · refine irreducible_of_dvd_cyclotomic_of_natDegree hcard hpn dvd_rfl ?_
    rw [natDegree_cyclotomic, hord_eq, hord]

/-- **Prime-cyclotomic irreducibility criterion over finite fields**: for a finite field $F$ and a
prime $r$ with $\gcd(\lvert F \rvert, r) = 1$, $\Phi_r(X) \in F[X]$ is irreducible over $F$ if and
only if $\mathrm{ord}_{\mathbb{Z}/r\mathbb{Z}}(\lvert F \rvert) = r - 1$. -/
theorem irreducible_cyclotomic_prime_iff_orderOf_eq_sub_one (F : Type*) [Field F] [Fintype F]
    {r : ℕ} (hr : r.Prime) (hcop : (Fintype.card F).Coprime r) :
    Irreducible (cyclotomic r F) ↔ orderOf (Fintype.card F : ZMod r) = r - 1 := by
  rw [irreducible_cyclotomic_iff_orderOf_eq_totient F hcop, Nat.totient_prime hr]

/-- For a finite field $F$ and a prime $r$ with $\gcd(\lvert F \rvert, r) = 1$,
$\sum_{i=0}^{r-1} X^i \in F[X]$ is irreducible over $F$ if and only if
$\mathrm{ord}_{\mathbb{Z}/r\mathbb{Z}}(\lvert F \rvert) = r - 1$. -/
theorem irreducible_sum_range_X_pow_iff_orderOf_eq_sub_one (F : Type*) [Field F] [Fintype F]
    {r : ℕ} (hr : r.Prime) (hcop : (Fintype.card F).Coprime r) :
    Irreducible (∑ i ∈ Finset.range r, (X : F[X]) ^ i) ↔
      orderOf (Fintype.card F : ZMod r) = r - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  rw [← cyclotomic_prime F r]
  exact irreducible_cyclotomic_prime_iff_orderOf_eq_sub_one F hr hcop

end Polynomial

namespace ZMod

/-- **Square-order divisibility obstruction**: for an odd prime $r \ne 2$ and any $a \in \mathbb{N}$
coprime to $r$, $\mathrm{ord}_{\mathbb{Z}/r\mathbb{Z}}(a^2)$ divides $(r - 1)/2$. -/
theorem orderOf_sq_dvd_pred_div_two {r a : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hcop : a.Coprime r) :
    orderOf ((a ^ 2 : ℕ) : ZMod r) ∣ (r - 1) / 2 := by
  have : Fact r.Prime := ⟨hr⟩
  have hodd : r % 2 = 1 := hr.eq_two_or_odd.resolve_left hr2
  have heven : 2 * ((r - 1) / 2) = r - 1 := by omega
  have ha0 : (a : ZMod r) ≠ 0 := fun h0 ↦
    (hr.coprime_iff_not_dvd.mp hcop.symm) ((_root_.ZMod.natCast_eq_zero_iff a r).mp h0)
  rw [orderOf_dvd_iff_pow_eq_one, Nat.cast_pow, ← pow_mul, heven,
    _root_.ZMod.pow_card_sub_one_eq_one ha0]

/-- **Square-order non-primitivity**: for an odd prime $r \ne 2$ and any $a \in \mathbb{N}$ coprime
to $r$, $\mathrm{ord}_{\mathbb{Z}/r\mathbb{Z}}(a^2) \ne r - 1$. -/
theorem orderOf_sq_ne_pred {r a : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hcop : a.Coprime r) :
    orderOf ((a ^ 2 : ℕ) : ZMod r) ≠ r - 1 := by
  have hodd : r % 2 = 1 := hr.eq_two_or_odd.resolve_left hr2
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  intro heq
  have hle := Nat.le_of_dvd (by omega) (heq ▸ orderOf_sq_dvd_pred_div_two hr hr2 hcop)
  omega

/-- For an odd prime $r \ne 2$ and $q = p^{2m}$ coprime to $r$,
$\mathrm{ord}_{\mathbb{Z}/r\mathbb{Z}}(p^{2m}) \mid (r - 1)/2$ and
$\mathrm{ord}_{\mathbb{Z}/r\mathbb{Z}}(p^{2m}) \ne r - 1$. -/
theorem orderOf_pow_two_mul_dvd_pred_div_two {r p m : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hcop : (p ^ (2 * m)).Coprime r) :
    orderOf ((p ^ (2 * m) : ℕ) : ZMod r) ∣ (r - 1) / 2 ∧
      orderOf ((p ^ (2 * m) : ℕ) : ZMod r) ≠ r - 1 := by
  have hcop_pm : (p ^ m).Coprime r := hcop.coprime_dvd_left (pow_dvd_pow p (by omega))
  have hsq : p ^ (2 * m) = (p ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [hsq]
  exact ⟨orderOf_sq_dvd_pred_div_two hr hr2 hcop_pm, orderOf_sq_ne_pred hr hr2 hcop_pm⟩

end ZMod

namespace Polynomial

open _root_.Polynomial

/-- **Square-cardinality reducibility of prime cyclotomic polynomials**: over any finite field $F$
of square cardinality $\lvert F \rvert = a^2$ coprime to an odd prime $r \ne 2$, $\Phi_r(X)$ is
not irreducible over $F$. -/
theorem not_irreducible_cyclotomic_prime_of_card_eq_sq (F : Type*) [Field F] [Fintype F]
    {r a : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hF : Fintype.card F = a ^ 2)
    (hcop : a.Coprime r) :
    ¬ Irreducible (cyclotomic r F) := by
  have hcopF : (Fintype.card F).Coprime r := hF ▸ hcop.pow_left 2
  rw [irreducible_cyclotomic_prime_iff_orderOf_eq_sub_one F hr hcopF, hF]
  exact ZMod.orderOf_sq_ne_pred hr hr2 hcop

/-- Over any finite field $F$ of cardinality $\lvert F \rvert = p^{2m}$ coprime to an odd prime
$r \ne 2$, $\Phi_r(X)$ is not irreducible over $F$. -/
theorem not_irreducible_cyclotomic_prime_of_card_eq_pow_two_mul (F : Type*) [Field F] [Fintype F]
    {r p m : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hF : Fintype.card F = p ^ (2 * m))
    (hcop : (p ^ (2 * m)).Coprime r) :
    ¬ Irreducible (cyclotomic r F) := by
  rw [irreducible_cyclotomic_prime_iff_orderOf_eq_sub_one F hr (hF ▸ hcop), hF]
  exact (ZMod.orderOf_pow_two_mul_dvd_pred_div_two hr hr2 hcop).2

end Polynomial

end CyclotomicIrreducibility

section NonVacuityAndSharpness

private lemma exists_isPrimitiveRoot_algebraicClosure (F : Type*) [Field F] [Fintype F]
    {d : ℕ} [NeZero d] (hcop : (Fintype.card F).Coprime d) :
    ∃ ζ : AlgebraicClosure F, IsPrimitiveRoot ζ d := by
  have hdeg : (_root_.Polynomial.cyclotomic d F).degree ≠ 0 := by
    rw [_root_.Polynomial.degree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure F)
    (_root_.Polynomial.cyclotomic d F) hdeg
  obtain ⟨p, hcharF, f, hp, hcard⟩ := _root_.FiniteField.card' F
  have hcharA : CharP (AlgebraicClosure F) p :=
    (RingHom.charP_iff (algebraMap F (AlgebraicClosure F))
      (algebraMap F (AlgebraicClosure F)).injective p).mp hcharF
  have hndvd : ¬ p ∣ d := hp.coprime_iff_not_dvd.mp
    ((hcard ▸ hcop).coprime_dvd_left (dvd_pow_self p f.ne_zero))
  have : NeZero (d : AlgebraicClosure F) :=
    ⟨fun h0 ↦ hndvd ((CharP.cast_eq_zero_iff (AlgebraicClosure F) p d).mp h0)⟩
  refine ⟨ζ, (_root_.Polynomial.isRoot_cyclotomic_iff (R := AlgebraicClosure F)).mp ?_⟩
  rw [_root_.Polynomial.IsRoot.def,
    ← _root_.Polynomial.map_cyclotomic d (algebraMap F (AlgebraicClosure F)),
    _root_.Polynomial.eval_map, ← _root_.Polynomial.aeval_def]
  exact hζ

private lemma orderOf_three_zmod_seven : orderOf (3 : ZMod 7) = 6 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hdvd ↦ ?_
  have hge : 2 ≤ p := hp.two_le
  have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  interval_cases p <;> decide

private lemma orderOf_four_zmod_five : orderOf (4 : ZMod 5) = 2 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hdvd ↦ ?_
  have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hp.ne_one
  subst hp2; decide

-- Positive irreducibility check: `Φ_7(X)` is irreducible over `𝔽_3`.
example : Irreducible (_root_.Polynomial.cyclotomic 7 (ZMod 3)) := by
  have hcop : (Fintype.card (ZMod 3)).Coprime 7 := by decide
  rw [Polynomial.irreducible_cyclotomic_iff_orderOf_eq_totient (ZMod 3) hcop, _root_.ZMod.card,
    Nat.cast_ofNat, orderOf_three_zmod_seven]
  decide

-- Non-vacuity check: there exists a primitive 7-th root of unity in `𝔽̄_3` whose trace equals
-- the integer Ramanujan sum `c_7^ℤ(j)` for all `j : ℤ`.
example :
    ∃ ζ : AlgebraicClosure (ZMod 3), IsPrimitiveRoot ζ 7 ∧
      ∀ j : ℤ,
        Algebra.trace (ZMod 3)
          (IntermediateField.adjoin (ZMod 3) ({ζ} : Set (AlgebraicClosure (ZMod 3))))
          (⟨ζ, IntermediateField.subset_adjoin (ZMod 3) {ζ} (Set.mem_singleton ζ)⟩ ^ j) =
          (_root_.ZMod.intRamanujanSum 7 j : ZMod 3) := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_algebraicClosure (ZMod 3) (d := 7) (by decide)
  have hord : orderOf (Fintype.card (ZMod 3) : ZMod 7) = (7 : ℕ).totient := by
    rw [_root_.ZMod.card, Nat.cast_ofNat, orderOf_three_zmod_seven]; decide
  exact ⟨ζ, hζ, fun j ↦ FiniteField.trace_adjoin_zpow_eq_intRamanujanSum (ZMod 3) hord hζ j⟩

-- Sharpness check: `Φ_5(X)` is reducible over `𝔽_4`.
example : ¬ Irreducible (_root_.Polynomial.cyclotomic 5 (GaloisField 2 2)) := by
  have : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hF : Fintype.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
  exact Polynomial.not_irreducible_cyclotomic_prime_of_card_eq_sq (GaloisField 2 2)
    (by decide) (by decide) hF (by decide)

-- Sharpness check for the single-orbit hypothesis: over any field of cardinality 4, the orbit sum
-- of a primitive 5-th root of unity in its algebraic closure differs from `c_5^ℤ(1)`.
example (F : Type*) [Field F] [Fintype F] (hF : Fintype.card F = 4) :
    ∃ ζ : AlgebraicClosure F, IsPrimitiveRoot ζ 5 ∧
      ∑ γ ∈ (TauCeti.FiniteField.finite_orbit F ζ).toFinset, γ ≠
        (_root_.ZMod.intRamanujanSum 5 1 : AlgebraicClosure F) := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_algebraicClosure F (d := 5) (by rw [hF]; decide)
  refine ⟨ζ, hζ, ?_⟩
  have hsum : ∑ γ ∈ (TauCeti.FiniteField.finite_orbit F ζ).toFinset, γ = ζ + ζ ^ 4 := by
    have h1 := FiniteField.sum_orbit_pow_eq_sum_range F hζ 1
    simp only [pow_one, hF, Nat.cast_ofNat, orderOf_four_zmod_five] at h1
    simpa [Finset.sum_range_succ] using h1
  have hram : _root_.ZMod.intRamanujanSum 5 1 = -1 := by
    simpa using _root_.ZMod.intRamanujanSum_prime_pow_ite_dvd (p := 5) (k := 1) (by decide) le_rfl 1
  intro heq
  rw [hsum, hram, Int.cast_neg, Int.cast_one] at heq
  have hquad : ζ ^ 2 + ζ + 1 = 0 := by
    have hmul : ζ * (ζ + ζ ^ 4 + 1) = 0 := by rw [heq]; ring
    linear_combination hmul - hζ.pow_eq_one
  have hcube : ζ ^ 3 = 1 := sub_eq_zero.mp (by linear_combination (ζ - 1) * hquad)
  exact absurd (hζ.dvd_of_pow_eq_one 3 hcube) (by decide)

end NonVacuityAndSharpness

end PaperLib
