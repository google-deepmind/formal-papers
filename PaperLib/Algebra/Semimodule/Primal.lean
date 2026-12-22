module

public import PaperLib.RingTheory.Submodule.Primary
public import PaperLib.RingTheory.Submodule.Prime
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Coatoms over Commutative Semirings, Weakly Prime, and Primal Subsemimodules

Reusable theory of maximal (coatomic), weakly prime, and primal subsemimodules over commutative
semirings, extending `PaperLib.RingTheory.Submodule.Prime` and
`PaperLib.RingTheory.Submodule.Primary`.

## Main declarations

* `Submodule.IsPrime.of_isCoatom_semiring`: every coatom in the subsemimodule lattice over an
  arbitrary commutative semiring is prime.
* `Submodule.IsWeaklyPrime`: predicate that a proper subsemimodule `N ≠ ⊤` satisfies
  `0 ≠ r • x ∈ N → x ∈ N ∨ r ∈ N.colon Set.univ`, together with implications from primality,
  to weak primarity, universal `⊥` witness in nontrivial modules, and equivalence invariance.
* `Submodule.primeToSet`: the multiplicatively closed set `{r : R | ∀ x : M, r • x ∈ N → x ∈ N}`
  of scalars prime to `N`.
* `Submodule.IsPrimal`: predicate that `N ≠ ⊤` and `N.primeToSetᶜ` is the underlying set of an
  ideal of `R`, additive closure criterion `Submodule.isPrimal_iff_add_notMem`, and proofs that
  every primary and every prime subsemimodule is primal.
* Concrete separating witnesses over `ZMod 12`, `ZMod 6`, `ℤ`, and `ℤ × ℤ`.

## References

* Amartya Goswami, *Some classes of subsemimodule spaces*, arXiv:2303.00267 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace Submodule

section PrimeWeaklyPrimePrimal

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Every maximal subsemimodule (coatom in the submodule lattice) over an arbitrary commutative
semiring is prime. -/
theorem IsPrime.of_isCoatom_semiring {N : Submodule R M} (hN : IsCoatom N) : N.IsPrime := by
  rw [isPrime_iff]
  refine ⟨hN.1,
    fun {r x} hrx ↦ or_iff_not_imp_left.mpr fun hx ↦ mem_colon_univ_iff.mpr fun y ↦ ?_⟩
  have hlt : N < N ⊔ span R {x} :=
    lt_of_le_of_ne le_sup_left fun h ↦ hx (h ▸ mem_sup_right (mem_span_singleton_self x))
  have hy : y ∈ N ⊔ span R {x} := (hN.2 _ hlt).symm ▸ mem_top
  obtain ⟨m, hm, z, hz, rfl⟩ := mem_sup.mp hy
  obtain ⟨s, rfl⟩ := mem_span_singleton.mp hz
  rw [smul_add, smul_comm r s x]
  exact N.add_mem (N.smul_mem r hm) (N.smul_mem s hrx)

/-- A subsemimodule `N ≤ M` over a commutative semiring `R` is *weakly prime* if `N ≠ ⊤` and
whenever `0 ≠ r • x ∈ N`, either `x ∈ N` or `r ∈ N.colon Set.univ`. -/
protected def IsWeaklyPrime (N : Submodule R M) : Prop :=
  N ≠ ⊤ ∧ ∀ ⦃r : R⦄ ⦃x : M⦄, r • x ≠ 0 → r • x ∈ N → x ∈ N ∨ r ∈ N.colon Set.univ

/-- Definitional unfolding of `Submodule.IsWeaklyPrime`. -/
theorem isWeaklyPrime_def {N : Submodule R M} :
    N.IsWeaklyPrime =
      (N ≠ ⊤ ∧ ∀ ⦃r : R⦄ ⦃x : M⦄, r • x ≠ 0 → r • x ∈ N → x ∈ N ∨ r ∈ N.colon Set.univ) :=
  (rfl)

/-- Characterization of `Submodule.IsWeaklyPrime`. -/
theorem isWeaklyPrime_iff {N : Submodule R M} :
    N.IsWeaklyPrime ↔
      N ≠ ⊤ ∧ ∀ ⦃r : R⦄ ⦃x : M⦄, r • x ≠ 0 → r • x ∈ N → x ∈ N ∨ r ∈ N.colon Set.univ :=
  Iff.rfl

/-- A weakly prime subsemimodule is proper. -/
theorem IsWeaklyPrime.ne_top {N : Submodule R M} (hN : N.IsWeaklyPrime) : N ≠ ⊤ := hN.1

/-- Elimination rule for `Submodule.IsWeaklyPrime`. -/
theorem IsWeaklyPrime.mem_or_mem {N : Submodule R M} (hN : N.IsWeaklyPrime) {r : R} {x : M}
    (hne : r • x ≠ 0) (h : r • x ∈ N) : x ∈ N ∨ r ∈ N.colon Set.univ := hN.2 hne h

/-- The improper subsemimodule `⊤` is never weakly prime. -/
@[simp]
theorem not_isWeaklyPrime_top : ¬ (⊤ : Submodule R M).IsWeaklyPrime := fun h ↦ h.ne_top rfl

/-- A subsingleton semimodule admits no weakly prime subsemimodules. -/
theorem not_exists_isWeaklyPrime_of_subsingleton [Subsingleton M] :
    ¬ ∃ N : Submodule R M, N.IsWeaklyPrime :=
  fun ⟨N, hN⟩ ↦ hN.ne_top (Subsingleton.elim N ⊤)

/-- Every prime subsemimodule is weakly prime. -/
theorem IsPrime.isWeaklyPrime {N : Submodule R M} (hN : N.IsPrime) : N.IsWeaklyPrime :=
  ⟨hN.ne_top, fun {_ _} _ hrx ↦ hN.mem_or_mem hrx⟩

/-- In any nontrivial semimodule, the zero subsemimodule `⊥` is weakly prime. -/
theorem isWeaklyPrime_bot [Nontrivial M] : (⊥ : Submodule R M).IsWeaklyPrime := by
  refine ⟨?_, fun {_ _} hne hmem ↦ (hne ((mem_bot R).mp hmem)).elim⟩
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  exact fun h ↦ hm ((mem_bot R).mp (h.symm ▸ mem_top))

/-- Every weakly prime subsemimodule is weakly primary. -/
theorem IsWeaklyPrime.isWeaklyPrimary {N : Submodule R M} (hN : N.IsWeaklyPrime) :
    N.IsWeaklyPrimary :=
  isWeaklyPrimary_iff.mpr
    ⟨hN.ne_top, fun {_ _} hne hrx ↦ (hN.mem_or_mem hne hrx).imp id fun hr ↦ Ideal.le_radical hr⟩

/-- Pulling back a subsemimodule along an `R`-linear equivalence preserves and reflects weak
primality. -/
@[simp, grind =]
theorem isWeaklyPrime_comap_equiv_iff {M' : Type*} [AddCommMonoid M'] [Module R M']
    (e : M ≃ₗ[R] M') {N' : Submodule R M'} :
    (N'.comap e.toLinearMap).IsWeaklyPrime ↔ N'.IsWeaklyPrime := by
  rw [isWeaklyPrime_iff, isWeaklyPrime_iff, colon_univ_comap_equiv e N']
  refine and_congr ((comap_injective_of_surjective e.surjective).ne_iff' (comap_top e.toLinearMap))
    ⟨fun h r y hne hry ↦ ?_, fun h r x hne hrx ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    exact h (fun h0 ↦ hne (by rw [← map_smul, h0, map_zero]))
      (by simpa only [mem_comap, LinearEquiv.coe_toLinearMap, map_smul] using hry)
  · exact h (by rw [← map_smul]; exact (map_ne_zero_iff e e.injective).mpr hne)
      (by simpa only [mem_comap, LinearEquiv.coe_toLinearMap, map_smul] using hrx)

/-- Pushing forward a subsemimodule along an `R`-linear equivalence preserves and reflects weak
primality. -/
@[simp, grind =]
theorem isWeaklyPrime_map_equiv_iff {M' : Type*} [AddCommMonoid M'] [Module R M']
    (e : M ≃ₗ[R] M') {N : Submodule R M} :
    (N.map e.toLinearMap).IsWeaklyPrime ↔ N.IsWeaklyPrime := by
  rw [← isWeaklyPrime_comap_equiv_iff e, comap_map_eq_of_injective e.injective]

/-- The set of scalars *prime to `N`*: all `r : R` such that `r • x ∈ N → x ∈ N` for every
`x : M`. -/
def primeToSet (N : Submodule R M) : Set R := {r : R | ∀ x : M, r • x ∈ N → x ∈ N}

/-- Definitional unfolding of `Submodule.primeToSet`. -/
theorem primeToSet_def (N : Submodule R M) :
    N.primeToSet = {r : R | ∀ x : M, r • x ∈ N → x ∈ N} := (rfl)

/-- A scalar `r : R` is prime to `N` iff `r • x ∈ N` implies `x ∈ N` for all `x : M`. -/
@[simp, grind =]
theorem mem_primeToSet_iff {N : Submodule R M} {r : R} :
    r ∈ N.primeToSet ↔ ∀ x : M, r • x ∈ N → x ∈ N := Iff.rfl

/-- The set `primeToSet N` is closed under multiplication. -/
theorem primeToSet_mul_mem {N : Submodule R M} {a b : R} (ha : a ∈ N.primeToSet)
    (hb : b ∈ N.primeToSet) : a * b ∈ N.primeToSet :=
  fun x h ↦ hb x (ha (b • x) (by rwa [← mul_smul]))

/-- The identity `1 : R` is always prime to `N`. -/
theorem one_mem_primeToSet (N : Submodule R M) : (1 : R) ∈ N.primeToSet :=
  fun _ hx ↦ by rwa [one_smul] at hx

/-- If `N ≠ ⊤`, then `0 : R` is not prime to `N`. -/
theorem zero_notMem_primeToSet {N : Submodule R M} (hN : N ≠ ⊤) : (0 : R) ∉ N.primeToSet :=
  fun h0 ↦ hN (eq_top_iff'.mpr fun x ↦ h0 x (by rw [zero_smul]; exact N.zero_mem))

/-- A subsemimodule `N ≤ M` is *primal* if `N ≠ ⊤` and the scalars not prime to `N` form an ideal
of `R`. -/
protected def IsPrimal (N : Submodule R M) : Prop :=
  N ≠ ⊤ ∧ ∃ I : Ideal R, (I : Set R) = N.primeToSetᶜ

/-- Definitional unfolding of `Submodule.IsPrimal`. -/
theorem isPrimal_def {N : Submodule R M} :
    N.IsPrimal = (N ≠ ⊤ ∧ ∃ I : Ideal R, (I : Set R) = N.primeToSetᶜ) := (rfl)

/-- Characterization of `Submodule.IsPrimal`. -/
theorem isPrimal_iff {N : Submodule R M} :
    N.IsPrimal ↔ N ≠ ⊤ ∧ ∃ I : Ideal R, (I : Set R) = N.primeToSetᶜ := Iff.rfl

/-- A primal subsemimodule is proper. -/
theorem IsPrimal.ne_top {N : Submodule R M} (hN : N.IsPrimal) : N ≠ ⊤ := hN.1

/-- A subsemimodule `N` is primal if and only if `N ≠ ⊤` and the complement `N.primeToSetᶜ` is
closed under addition. -/
theorem isPrimal_iff_add_notMem {N : Submodule R M} :
    N.IsPrimal ↔
      N ≠ ⊤ ∧ ∀ ⦃a b : R⦄, a ∉ N.primeToSet → b ∉ N.primeToSet → a + b ∉ N.primeToSet := by
  constructor
  · rintro ⟨hne, I, hI⟩
    refine ⟨hne, fun {a b} ha hb ↦ ?_⟩
    have haI : a ∈ I := by rw [← SetLike.mem_coe, hI]; exact ha
    have hbI : b ∈ I := by rw [← SetLike.mem_coe, hI]; exact hb
    have habI : a + b ∈ (I : Set R) := I.add_mem haI hbI
    rwa [hI] at habI
  · rintro ⟨hne, hadd⟩
    refine ⟨hne,
      { carrier := N.primeToSetᶜ
        zero_mem' := zero_notMem_primeToSet hne
        add_mem' := fun ha hb ↦ hadd ha hb
        smul_mem' := fun c {x} hx hcx ↦ hx fun m hm ↦ hcx m (by
          rw [smul_eq_mul, mul_smul]; exact N.smul_mem c hm) }, rfl⟩

/-- For a primary subsemimodule `N`, the radical colon ideal `(N.colon Set.univ).radical` equals
the complement `N.primeToSetᶜ` of the scalars prime to `N`. -/
theorem IsPrimary.radical_colon_univ_eq_compl_primeToSet {N : Submodule R M} (hN : N.IsPrimary) :
    ((N.colon Set.univ).radical : Set R) = N.primeToSetᶜ := by
  classical
  ext r
  simp only [SetLike.mem_coe, Set.mem_compl_iff, mem_primeToSet_iff, not_forall]
  refine ⟨?_, fun ⟨x, hrx, hx⟩ ↦ hN.mem_radical_colon_univ_of_smul_mem hrx hx⟩
  rintro ⟨n, hn⟩
  let k := Nat.find (⟨n, hn⟩ : ∃ m : ℕ, r ^ m ∈ N.colon Set.univ)
  have hk : r ^ k ∈ N.colon Set.univ :=
    Nat.find_spec (⟨n, hn⟩ : ∃ m : ℕ, r ^ m ∈ N.colon Set.univ)
  have hk0 : k ≠ 0 := fun hkzero ↦
    (colon_univ_ne_top_iff.mpr hN.ne_top)
      ((Ideal.eq_top_iff_one _).mpr (by simpa [hkzero] using hk))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hm_not : r ^ m ∉ N.colon Set.univ :=
    Nat.find_min (⟨n, hn⟩ : ∃ j : ℕ, r ^ j ∈ N.colon Set.univ) (by omega)
  rw [mem_colon_univ_iff, not_forall] at hm_not
  obtain ⟨y, hy⟩ := hm_not
  refine ⟨r ^ m • y, ?_, hy⟩
  rw [← mul_smul, ← pow_succ', ← Nat.succ_eq_add_one, ← hm]
  exact mem_colon_univ_iff.mp hk y

/-- Every primary subsemimodule is primal. -/
theorem IsPrimary.isPrimal {N : Submodule R M} (hN : N.IsPrimary) : N.IsPrimal :=
  ⟨hN.ne_top, (N.colon Set.univ).radical, hN.radical_colon_univ_eq_compl_primeToSet⟩

/-- Every prime subsemimodule is primal. -/
theorem IsPrime.isPrimal {P : Submodule R M} (hP : P.IsPrime) : P.IsPrimal :=
  hP.isPrimary.isPrimal

end PrimeWeaklyPrimePrimal

/-! ### Concrete separating witnesses over `ZMod` and `ℤ` -/

section PrimalWitnesses

private lemma zmod_eq_val_zsmul_one {n : ℕ} [NeZero n] (x : ZMod n) :
    (x.val : ℤ) • (1 : ZMod n) = x := by
  rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma not_isPrimary_bot_zmod {n p : ℕ} (hp : Nat.Prime p) (hp_dvd : p ∣ n)
    (a : ℤ) (b : ZMod n) (hb : b ≠ 0) (hab : a • b = 0) (hpa : ¬ (p : ℤ) ∣ a) :
    ¬ (⊥ : Submodule ℤ (ZMod n)).IsPrimary := by
  intro h
  rcases h.mem_or_mem ((mem_bot ℤ).mpr hab) with hb' | ⟨k, hk⟩
  · exact hb ((mem_bot ℤ).mp hb')
  · have h0 : (a ^ k) • (1 : ZMod n) = 0 := (mem_bot ℤ).mp (mem_colon_univ_iff.mp hk 1)
    rw [zsmul_eq_mul, mul_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    exact hpa ((Int.prime_iff_natAbs_prime.mpr (by simpa)).dvd_of_dvd_pow
      (dvd_trans (Int.natCast_dvd_natCast.mpr hp_dvd) h0))

/-- Over `ℤ`, the zero submodule `⊥ ≤ ZMod 12` is weakly prime (hence weakly primary). -/
theorem isWeaklyPrime_bot_zmod_twelve : (⊥ : Submodule ℤ (ZMod 12)).IsWeaklyPrime :=
  have : Nontrivial (ZMod 12) := ⟨⟨0, 1, by decide⟩⟩
  isWeaklyPrime_bot

/-- Over `ℤ`, `⊥ ≤ ZMod 12` is not primary (`3 • 4 = 0`, `4 ≠ 0`, `3^n • 1 ≠ 0`). -/
theorem not_isPrimary_bot_zmod_twelve : ¬ (⊥ : Submodule ℤ (ZMod 12)).IsPrimary :=
  not_isPrimary_bot_zmod Nat.prime_two (by decide : 2 ∣ 12) 3 4 (by decide) (by decide) (by decide)

/-- Over `ℤ`, `⊥ ≤ ZMod 12` is not semiprime (`2^2 • 3 = 0`, yet `2 • 3 = 6 ≠ 0`). -/
theorem not_isSemiprime_bot_zmod_twelve : ¬ (⊥ : Submodule ℤ (ZMod 12)).IsSemiprime := fun h ↦
  absurd ((mem_bot ℤ).mp (h.smul_mem_of_sq_smul_mem
    ((mem_bot ℤ).mpr (by decide) : ((2 : ℤ) ^ 2) • (3 : ZMod 12) ∈ (⊥ : Submodule ℤ _))))
    (by decide)

/-- Over `ℤ`, `⊥ ≤ ZMod 6` is weakly prime. -/
theorem isWeaklyPrime_bot_zmod_six : (⊥ : Submodule ℤ (ZMod 6)).IsWeaklyPrime :=
  have : Nontrivial (ZMod 6) := ⟨⟨0, 1, by decide⟩⟩
  isWeaklyPrime_bot

/-- Over `ℤ`, `⊥ ≤ ZMod 6` is semiprime. -/
theorem isSemiprime_bot_zmod_six : (⊥ : Submodule ℤ (ZMod 6)).IsSemiprime := by
  have : Nontrivial (ZMod 6) := ⟨⟨0, 1, by decide⟩⟩
  refine ⟨bot_ne_top, fun {r x} hrx ↦ (mem_bot ℤ).mpr ?_⟩
  have hrx' : ((r ^ 2 : ℤ) : ZMod 6) * x = 0 := by
    simpa [zsmul_eq_mul] using (mem_bot ℤ).mp hrx
  have hxval : (x.val : ℤ) • (1 : ZMod 6) = x := zmod_eq_val_zsmul_one x
  have hdvd : ((6 : ℕ) : ℤ) ∣ r ^ 2 * (x.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa [zsmul_eq_mul, hxval] using hrx'
  have h2 : (2 : ℤ) ∣ r * (x.val : ℤ) :=
    (Int.prime_two.dvd_mul.mp (dvd_trans (by decide : (2 : ℤ) ∣ 6) hdvd)).elim
      (fun hr2 ↦ dvd_mul_of_dvd_left (Int.prime_two.dvd_of_dvd_pow hr2) _)
      (fun hx2 ↦ dvd_mul_of_dvd_right hx2 _)
  have hp3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_three
  have h3 : (3 : ℤ) ∣ r * (x.val : ℤ) :=
    (hp3.dvd_mul.mp (dvd_trans (by decide : (3 : ℤ) ∣ 6) hdvd)).elim
      (fun hr3 ↦ dvd_mul_of_dvd_left (hp3.dvd_of_dvd_pow hr3) _)
      (fun hx3 ↦ dvd_mul_of_dvd_right hx3 _)
  have h6 : ((6 : ℕ) : ℤ) ∣ r * (x.val : ℤ) := by omega
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h6
  simpa [hxval] using h6

/-- Over `ℤ`, `⊥ ≤ ZMod 6` is not primary (`2 • 3 = 0`, `3 ≠ 0`, `2^n • 1 ≠ 0`). -/
theorem not_isPrimary_bot_zmod_six : ¬ (⊥ : Submodule ℤ (ZMod 6)).IsPrimary :=
  not_isPrimary_bot_zmod Nat.prime_three (by decide : 3 ∣ 6) 2 3 (by decide) (by decide) (by decide)

/-- Over `ℤ`, `4ℤ ≤ ℤ` is primal (since it is primary). -/
theorem isPrimal_span_four_int : (span ℤ {(4 : ℤ)}).IsPrimal :=
  isPrimary_span_singleton_four_int.isPrimal

/-- Over `ℤ`, `4ℤ ≤ ℤ` is not weakly prime (`2 • 2 = 4 ≠ 0` in `4ℤ`, yet `2 ∉ 4ℤ`). -/
theorem not_isWeaklyPrime_span_four_int : ¬ (span ℤ {(4 : ℤ)}).IsWeaklyPrime := fun h ↦
  (h.mem_or_mem (by decide) (by rw [smul_eq_mul]; exact mem_span_singleton_self 4 :
      (2 : ℤ) • (2 : ℤ) ∈ span ℤ {(4 : ℤ)})).elim
    (fun h2 ↦ absurd (Ideal.mem_span_singleton.mp h2) (by decide))
    (fun hcol ↦ absurd (Ideal.mem_span_singleton.mp (mem_colon_univ_iff.mp hcol 1)) (by decide))

/-- Over `ℤ`, `2ℤ × ⊥ ≤ ℤ × ℤ` is primal, with non-prime scalars equal to `2ℤ`. -/
theorem isPrimal_prod_span_two_bot_int :
    ((span ℤ {(2 : ℤ)}).prod (⊥ : Submodule ℤ ℤ)).IsPrimal := by
  let N : Submodule ℤ (ℤ × ℤ) := (span ℤ {(2 : ℤ)}).prod ⊥
  have hne : N ≠ ⊤ := fun h ↦ absurd ((mem_bot ℤ).mp (h ▸ mem_top : ((0 : ℤ), (1 : ℤ)) ∈ N).2)
    (by decide)
  refine ⟨hne, Ideal.span {(2 : ℤ)}, ?_⟩
  ext r; simp only [SetLike.mem_coe, Ideal.mem_span_singleton, Set.mem_compl_iff,
    mem_primeToSet_iff, not_forall]
  refine ⟨fun hr ↦ ⟨((1 : ℤ), (0 : ℤ)), ⟨Ideal.mem_span_singleton.mpr
    (by simpa [smul_eq_mul] using hr), (mem_bot ℤ).mpr (mul_zero r)⟩,
    fun hm ↦ absurd (Ideal.mem_span_singleton.mp hm.1) (by decide)⟩, ?_⟩
  rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hnot⟩; by_contra hr2
  have ha2 : (2 : ℤ) ∣ a :=
    (Int.prime_two.dvd_mul.mp (Ideal.mem_span_singleton.mp ha)).resolve_left hr2
  have hb0 : b = 0 :=
    (mul_eq_zero.mp ((mem_bot ℤ).mp hb)).resolve_left fun h0 ↦ hr2 (h0 ▸ dvd_zero 2)
  exact hnot ⟨Ideal.mem_span_singleton.mpr ha2, (mem_bot ℤ).mpr hb0⟩

/-- Over `ℤ`, `2ℤ × ⊥ ≤ ℤ × ℤ` is not weakly primary. -/
theorem not_isWeaklyPrimary_prod_span_two_bot_int :
    ¬ ((span ℤ {(2 : ℤ)}).prod (⊥ : Submodule ℤ ℤ)).IsWeaklyPrimary := fun h ↦ by
  rcases h.mem_or_mem (by decide)
    (⟨mem_span_singleton_self 2, (mem_bot ℤ).mpr (mul_zero 2)⟩ :
      (2 : ℤ) • ((1 : ℤ), (0 : ℤ)) ∈ (span ℤ {(2 : ℤ)}).prod ⊥) with hx | ⟨n, hn⟩
  · exact absurd (Ideal.mem_span_singleton.mp hx.1) (by decide)
  · exact absurd (by simpa [mem_bot] using (mem_colon_univ_iff.mp hn ((0 : ℤ), (1 : ℤ))).2 :
      (2 : ℤ) ^ n = 0) (pow_ne_zero n (by decide))

/-- Over `ℤ`, `6ℤ ≤ ℤ` is not primal (`2, 3 ∉ primeToSet (6ℤ)`, yet `2 + 3 = 5` is). -/
theorem not_isPrimal_span_six_int : ¬ (span ℤ {(6 : ℤ)}).IsPrimal := by
  rw [isPrimal_iff_add_notMem]; rintro ⟨_, hadd⟩
  have h2 : (2 : ℤ) ∉ (span ℤ {(6 : ℤ)}).primeToSet := fun hm ↦ absurd (Ideal.mem_span_singleton.mp
    (hm 3 (by rw [smul_eq_mul]; exact mem_span_singleton_self 6))) (by decide)
  have h3 : (3 : ℤ) ∉ (span ℤ {(6 : ℤ)}).primeToSet := fun hm ↦ absurd (Ideal.mem_span_singleton.mp
    (hm 2 (by rw [smul_eq_mul]; exact mem_span_singleton_self 6))) (by decide)
  exact hadd h2 h3 fun x hx ↦ by
    rw [smul_eq_mul, Ideal.mem_span_singleton] at hx; rw [Ideal.mem_span_singleton]; omega

end PrimalWitnesses

end Submodule
