module

public import PaperLib.Algebra.Semimodule.Primal
public import PaperLib.RingTheory.Submodule.ColonLocalization
public import PaperLib.RingTheory.Submodule.Localization
public import PaperLib.RingTheory.Submodule.Multiplication
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Atoms
public import Mathlib.Order.Irreducible

import Mathlib.Algebra.Module.LocalizedModule.AtPrime
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Finiteness

/-!
# Prime Radical Extensions, Extraordinary, Irreducible, and Lying-Over Submodules

Reusable theory of prime radicals, prime-intersection subsemimodules, extraordinary subsemimodules,
meet-irreducibility and complete meet-irreducibility in subsemimodule lattices, and lying-over
prime submodule existence over commutative rings.

## Main declarations

* Prime radical extensions (building on `Submodule.primeRadical` in
  `PaperLib.RingTheory.Submodule.Multiplication`): `Submodule.primeRadical_idem`,
  `Submodule.primeRadical_le_of_isCoatom`, `Submodule.primeRadical_eq_self_of_isCoatom`,
  `Submodule.primeRadical_ne_top_of_isCoatomic`,
  `Submodule.radical_colon_univ_le_colon_univ_primeRadical`.
* `Submodule.IsPrimeIntersection`: predicate that `N.primeRadical = N`, characterization as an
  infimum of prime subsemimodules, closure under arbitrary infima, and semiprimality when proper.
* `Submodule.IsExtraordinary`: predicate that a prime subsemimodule `N` is meet-prime with respect
  to prime-intersection subsemimodules, together with properness reduction and implication from
  `InfPrime`.
* Lattice irreducibility characterizations (`Submodule.isStronglyIrreducible_iff_infPrime`,
  `Submodule.isIrreducible_iff_infIrred`) and complete meet-irreducibility
  (`Submodule.IsCompletelyInfIrred`, `Submodule.isCompletelyInfIrred_iff_sInf_ssubset`,
  `Submodule.IsCompletelyInfIrred.of_isCoatom`).
* `Submodule.exists_isPrime_colon_eq`, `Submodule.exists_isPrime_colon_eq_iff`: existence of a
  prime submodule lying over a prime ideal containing `(⊥ : Submodule R M).colon Set.univ` in
  finitely generated modules over commutative rings.
* Concrete separating witnesses over `ZMod 6`, `ZMod 4`, `ZMod 2`, `ℤ`, `ℤ × ℤ`, and `ℚ × ℚ`.

## References

* Amartya Goswami, *Some classes of subsemimodule spaces*, arXiv:2303.00267 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace Submodule

/-! ### Prime radical extensions, prime intersections, extraordinary, and irreducible submodules -/

section RadicalAndIrreducible

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Idempotence of `Submodule.primeRadical`. -/
@[simp]
theorem primeRadical_idem (N : Submodule R M) : N.primeRadical.primeRadical = N.primeRadical :=
  le_antisymm
    (le_sInf fun _ ⟨hNP, hP⟩ ↦ primeRadical_le_of_isPrime (primeRadical_le_of_isPrime hNP hP) hP)
    (le_primeRadical N.primeRadical)

/-- If `N ≤ K` and `K` is a coatom, then `N.primeRadical ≤ K`. -/
theorem primeRadical_le_of_isCoatom {N K : Submodule R M} (hK : IsCoatom K) (hNK : N ≤ K) :
    N.primeRadical ≤ K := primeRadical_le_of_isPrime hNK (IsPrime.of_isCoatom_semiring hK)

/-- The prime radical of a coatom is itself. -/
theorem primeRadical_eq_self_of_isCoatom {K : Submodule R M} (hK : IsCoatom K) :
    K.primeRadical = K := primeRadical_eq_of_isPrime (IsPrime.of_isCoatom_semiring hK)

/-- In a module with a coatomic submodule lattice (such as any finitely generated module), the
prime radical of every proper subsemimodule is proper. -/
theorem primeRadical_ne_top_of_isCoatomic [IsCoatomic (Submodule R M)] {N : Submodule R M}
    (hN : N ≠ ⊤) : N.primeRadical ≠ ⊤ := by
  obtain ⟨K, hK, hNK⟩ := (eq_top_or_exists_le_coatom N).resolve_left hN
  exact fun htop ↦ hK.1 (top_unique (htop ▸ primeRadical_le_of_isCoatom hK hNK))

/-- The radical of `(N.colon Set.univ)` is contained in `(N.primeRadical.colon Set.univ)`. -/
theorem radical_colon_univ_le_colon_univ_primeRadical (N : Submodule R M) :
    (N.colon Set.univ).radical ≤ N.primeRadical.colon Set.univ := by
  rintro r ⟨n, hn⟩
  rw [mem_colon_univ_iff]
  intro x
  refine mem_primeRadical_iff.mpr fun P hNP hP ↦ ?_
  exact mem_colon_univ_iff.mp
    (hP.isPrime_colon_univ.mem_of_pow_mem n (colon_mono hNP Set.Subset.rfl hn)) x

/-- A subsemimodule `N ≤ M` is a *prime-intersection* if `N.primeRadical = N`. -/
protected def IsPrimeIntersection (N : Submodule R M) : Prop := N.primeRadical = N

/-- Definitional unfolding of `Submodule.IsPrimeIntersection`. -/
theorem isPrimeIntersection_def {N : Submodule R M} :
    N.IsPrimeIntersection = (N.primeRadical = N) := (rfl)

/-- Characterization of `Submodule.IsPrimeIntersection`. -/
theorem isPrimeIntersection_iff {N : Submodule R M} :
    N.IsPrimeIntersection ↔ N.primeRadical = N := Iff.rfl

/-- A subsemimodule `N` satisfies `N.IsPrimeIntersection` iff `N` is an intersection of a set of
prime subsemimodules. -/
theorem isPrimeIntersection_iff_exists_sInf_isPrime {N : Submodule R M} :
    N.IsPrimeIntersection ↔ ∃ S : Set (Submodule R M), (∀ P ∈ S, P.IsPrime) ∧ sInf S = N :=
  ⟨fun hN ↦ ⟨{P : Submodule R M | N ≤ P ∧ P.IsPrime}, fun _ hP ↦ hP.2, hN⟩,
    fun ⟨_, hS, hSN⟩ ↦ hSN ▸ le_antisymm
      (le_sInf fun P hP ↦ primeRadical_le_of_isPrime (sInf_le hP) (hS P hP)) (le_primeRadical _)⟩

/-- Every prime subsemimodule is a prime-intersection. -/
theorem IsPrime.isPrimeIntersection {P : Submodule R M} (hP : P.IsPrime) :
    P.IsPrimeIntersection := primeRadical_eq_of_isPrime hP

/-- The improper subsemimodule `⊤` is a prime-intersection (empty intersection). -/
theorem isPrimeIntersection_top : (⊤ : Submodule R M).IsPrimeIntersection := primeRadical_top

/-- Any intersection of prime-intersection subsemimodules is a prime-intersection. -/
theorem isPrimeIntersection_sInf {S : Set (Submodule R M)}
    (hS : ∀ N ∈ S, N.IsPrimeIntersection) : (sInf S).IsPrimeIntersection :=
  le_antisymm (le_sInf fun N hN ↦ (hS N hN) ▸ primeRadical_mono (sInf_le hN)) (le_primeRadical _)

/-- The intersection of two prime-intersection subsemimodules is a prime-intersection. -/
protected theorem IsPrimeIntersection.inf {N₁ N₂ : Submodule R M}
    (h₁ : N₁.IsPrimeIntersection) (h₂ : N₂.IsPrimeIntersection) :
    (N₁ ⊓ N₂).IsPrimeIntersection := by
  rw [← sInf_pair]; exact isPrimeIntersection_sInf (by rintro N (rfl | rfl) <;> assumption)

/-- Every proper prime-intersection subsemimodule is semiprime. -/
theorem IsPrimeIntersection.isSemiprime {N : Submodule R M} (hN : N.IsPrimeIntersection)
    (hne : N ≠ ⊤) : N.IsSemiprime := by
  rw [isSemiprime_iff]
  refine ⟨hne, fun {r x} hrx ↦ ?_⟩
  rw [← hN]
  exact mem_primeRadical_iff.mpr fun P hNP hP ↦ hP.isSemiprime.smul_mem_of_sq_smul_mem (hNP hrx)

/-- A prime subsemimodule `N ≤ M` is *extraordinary* if whenever `L ⊓ K ≤ N` for
prime-intersection subsemimodules `L, K`, either `L ≤ N` or `K ≤ N`. -/
protected def IsExtraordinary (N : Submodule R M) : Prop :=
  N.IsPrime ∧
    ∀ ⦃L K : Submodule R M⦄,
      L.IsPrimeIntersection → K.IsPrimeIntersection → L ⊓ K ≤ N → L ≤ N ∨ K ≤ N

/-- Definitional unfolding of `Submodule.IsExtraordinary`. -/
theorem isExtraordinary_def {N : Submodule R M} :
    N.IsExtraordinary =
      (N.IsPrime ∧
        ∀ ⦃L K : Submodule R M⦄,
          L.IsPrimeIntersection → K.IsPrimeIntersection → L ⊓ K ≤ N → L ≤ N ∨ K ≤ N) := (rfl)

/-- Characterization of `Submodule.IsExtraordinary`. -/
theorem isExtraordinary_iff {N : Submodule R M} :
    N.IsExtraordinary ↔
      N.IsPrime ∧
        ∀ ⦃L K : Submodule R M⦄,
          L.IsPrimeIntersection → K.IsPrimeIntersection → L ⊓ K ≤ N → L ≤ N ∨ K ≤ N := Iff.rfl

/-- An extraordinary subsemimodule is prime. -/
theorem IsExtraordinary.isPrime {N : Submodule R M} (hN : N.IsExtraordinary) : N.IsPrime := hN.1

/-- An extraordinary subsemimodule is proper. -/
theorem IsExtraordinary.ne_top {N : Submodule R M} (hN : N.IsExtraordinary) : N ≠ ⊤ :=
  hN.1.ne_top

/-- In the definition of extraordinary subsemimodules, it suffices to test proper
prime-intersection subsemimodules `L ≠ ⊤, K ≠ ⊤`. -/
theorem isExtraordinary_iff_ne_top {N : Submodule R M} :
    N.IsExtraordinary ↔
      N.IsPrime ∧
        ∀ ⦃L K : Submodule R M⦄,
          L ≠ ⊤ → K ≠ ⊤ → L.IsPrimeIntersection → K.IsPrimeIntersection →
            L ⊓ K ≤ N → L ≤ N ∨ K ≤ N := by
  refine ⟨fun ⟨hP, h⟩ ↦ ⟨hP, fun _ _ _ _ hL hK hLK ↦ h hL hK hLK⟩,
    fun ⟨hP, h⟩ ↦ ⟨hP, fun {L K} hL hK hLK ↦ ?_⟩⟩
  by_cases hLt : L = ⊤
  · exact Or.inr (by rwa [hLt, top_inf_eq] at hLK)
  · by_cases hKt : K = ⊤
    · exact Or.inl (by rwa [hKt, inf_top_eq] at hLK)
    · exact h hLt hKt hL hK hLK

/-- Every strongly irreducible (`InfPrime`) prime subsemimodule is extraordinary. -/
theorem isExtraordinary_of_infPrime_of_isPrime {N : Submodule R M} (hinf : InfPrime N)
    (hP : N.IsPrime) : N.IsExtraordinary :=
  ⟨hP, fun _ _ _ _ hLK ↦ hinf.2 hLK⟩

/-- Characterization of strongly irreducible (`InfPrime`) subsemimodules in terms of properness
and meet-primality. -/
theorem isStronglyIrreducible_iff_infPrime {N : Submodule R M} :
    InfPrime N ↔ N ≠ ⊤ ∧ ∀ ⦃L K : Submodule R M⦄, L ⊓ K ≤ N → L ≤ N ∨ K ≤ N := by
  refine and_congr ?_ Iff.rfl; rw [not_isMax_iff_ne_top]

/-- Characterization of irreducible (`InfIrred`) subsemimodules in terms of properness and
meet-irreducibility. -/
theorem isIrreducible_iff_infIrred {N : Submodule R M} :
    InfIrred N ↔ N ≠ ⊤ ∧ ∀ ⦃L K : Submodule R M⦄, L ⊓ K = N → L = N ∨ K = N := by
  refine and_congr ?_ Iff.rfl; rw [not_isMax_iff_ne_top]

/-- A subsemimodule `N ≤ M` is *completely irreducible* (completely meet-irreducible) if whenever
`N` equals an arbitrary infimum `sInf S`, we have `N ∈ S`. -/
protected def IsCompletelyInfIrred (N : Submodule R M) : Prop :=
  ∀ S : Set (Submodule R M), sInf S = N → N ∈ S

/-- Definitional unfolding of `Submodule.IsCompletelyInfIrred`. -/
theorem isCompletelyInfIrred_def {N : Submodule R M} :
    N.IsCompletelyInfIrred = ∀ S : Set (Submodule R M), sInf S = N → N ∈ S := (rfl)

/-- Characterization of `Submodule.IsCompletelyInfIrred`. -/
theorem isCompletelyInfIrred_iff {N : Submodule R M} :
    N.IsCompletelyInfIrred ↔ ∀ S : Set (Submodule R M), sInf S = N → N ∈ S := Iff.rfl

/-- A completely irreducible subsemimodule is proper (`≠ ⊤`). -/
theorem IsCompletelyInfIrred.ne_top {N : Submodule R M} (hN : N.IsCompletelyInfIrred) :
    N ≠ ⊤ := by rintro rfl; exact hN ∅ sInf_empty

/-- Every completely irreducible subsemimodule is irreducible (`InfIrred`). -/
theorem IsCompletelyInfIrred.infIrred {N : Submodule R M} (hN : N.IsCompletelyInfIrred) :
    InfIrred N := by
  rw [isIrreducible_iff_infIrred]
  refine ⟨hN.ne_top, fun {L K} hLK ↦ ?_⟩
  rcases hN {L, K} (by simpa [sInf_pair] using hLK) with rfl | rfl <;> simp

/-- A subsemimodule `N` is completely irreducible iff it is strictly contained in the intersection
of all subsemimodules strictly containing `N`. -/
theorem isCompletelyInfIrred_iff_sInf_ssubset {N : Submodule R M} :
    N.IsCompletelyInfIrred ↔ N < sInf {K : Submodule R M | N < K} := by
  constructor
  · intro hN
    refine lt_of_le_of_ne (le_sInf fun K hK ↦ hK.le) fun heq ↦ ?_
    exact lt_irrefl N (hN {K : Submodule R M | N < K} heq.symm)
  · intro hlt S hS
    by_contra hN
    have hsub : S ⊆ {K : Submodule R M | N < K} := by
      intro K hK; refine lt_of_le_of_ne (hS ▸ sInf_le hK) ?_; rintro rfl; exact hN hK
    exact hlt.not_ge (le_trans (sInf_le_sInf hsub) hS.le)

/-- Every coatom in the submodule lattice is completely irreducible. -/
theorem IsCompletelyInfIrred.of_isCoatom {N : Submodule R M} (hN : IsCoatom N) :
    N.IsCompletelyInfIrred := by
  rw [isCompletelyInfIrred_iff_sInf_ssubset]
  have heq : {K : Submodule R M | N < K} = {⊤} := by
    ext K
    exact ⟨fun hK ↦ hN.2 K hK, fun hK ↦ by rw [Set.mem_singleton_iff.mp hK]; exact hN.1.lt_top⟩
  rw [heq, sInf_singleton]
  exact hN.1.lt_top

end RadicalAndIrreducible

/-! ### Lying-over prime submodule existence over commutative rings -/

section LyingOver

/-- For a finitely generated module `M` over a commutative ring `R` and a prime ideal `p` of `R`
containing `(⊥ : Submodule R M).colon Set.univ`, there exists a prime submodule `Q ≤ M` with
`Q.colon Set.univ = p`. -/
theorem exists_isPrime_colon_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] {p : Ideal R} [p.IsPrime]
    (hp : (⊥ : Submodule R M).colon Set.univ ≤ p) :
    ∃ Q : Submodule R M, Q.IsPrime ∧ Q.colon Set.univ = p := by
  let S := Localization.AtPrime p
  let N := LocalizedModule.AtPrime p M
  let f : M →ₗ[R] N := LocalizedModule.mkLinearMap p.primeCompl M
  have hbot_ne_top : (⊥ : Submodule S N) ≠ ⊤ := by
    rw [← localized'_bot (S := S) (p := p.primeCompl) (f := f)]
    exact (localized'_ne_top_iff_disjoint_colon_univ_of_finite S f).mpr
      (Set.disjoint_left.mpr fun _ hr hrc ↦ hrc (hp hr))
  obtain ⟨M', hM'coat, _⟩ :=
    (eq_top_or_exists_le_coatom (⊥ : Submodule S N)).resolve_left hbot_ne_top
  have hM'prime : M'.IsPrime := IsPrime.of_isCoatom_semiring hM'coat
  have hM'col_max : (M'.colon Set.univ).IsMaximal := by
    rw [Ideal.isMaximal_def]
    refine ⟨hM'prime.colon_univ_ne_top, fun J hlt ↦ (Ideal.eq_top_iff_one _).mpr ?_⟩
    have hne : ¬ J ≤ M'.colon Set.univ := not_le_of_gt hlt
    rw [not_le_iff_exists_mem_notMem] at hne
    obtain ⟨s, hsJ, hscol⟩ := hne
    rw [mem_colon_univ_iff, not_forall] at hscol
    obtain ⟨y, hy⟩ := hscol
    have hyM' : y ∉ M' := fun hy' ↦ hy (M'.smul_mem s hy')
    have htop : M' ⊔ span S {s • y} = ⊤ := hM'coat.2 _ (lt_of_le_of_ne le_sup_left fun h ↦
      hy (h ▸ mem_sup_right (mem_span_singleton_self (s • y))))
    obtain ⟨m, hm, z, hz, hym⟩ := mem_sup.mp (htop.symm ▸ mem_top : y ∈ M' ⊔ span S {s • y})
    obtain ⟨t, rfl⟩ := mem_span_singleton.mp hz
    have h1ts : (1 - t * s) • y ∈ M' := by
      have heq : (1 - t * s) • y = m := by
        calc (1 - t * s) • y = y - (t * s) • y := by rw [sub_smul, one_smul]
          _ = (m + t • (s • y)) - t • (s • y) := by rw [hym, mul_smul]
          _ = m := add_sub_cancel_right m _
      rwa [heq]
    simpa only [sub_add_cancel] using
      J.add_mem (hlt.le (hM'prime.mem_colon_univ_of_smul_mem h1ts hyM')) (J.mul_mem_left t hsJ)
  refine ⟨(M'.restrictScalars R).comap f, hM'prime.comap_restrictScalars p.primeCompl f, ?_⟩
  rw [colon_univ_comap_restrictScalars p.primeCompl f M', IsLocalRing.eq_maximalIdeal hM'col_max]
  exact Localization.AtPrime.under_maximalIdeal

/-- For a finitely generated module `M` over a commutative ring `R` and a prime ideal `p` of `R`,
there exists a prime submodule `Q ≤ M` with `Q.colon Set.univ = p` if and only if
`(⊥ : Submodule R M).colon Set.univ ≤ p`. -/
theorem exists_isPrime_colon_eq_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] {p : Ideal R} [p.IsPrime] :
    (∃ Q : Submodule R M, Q.IsPrime ∧ Q.colon Set.univ = p) ↔
      (⊥ : Submodule R M).colon Set.univ ≤ p :=
  ⟨fun ⟨_, _, hQ⟩ ↦ hQ ▸ colon_mono bot_le Set.Subset.rfl, exists_isPrime_colon_eq⟩

end LyingOver

/-! ### Concrete separating witnesses -/

section ExtraordinaryWitnesses

private lemma zmod_eq_val_zsmul_one {n : ℕ} [NeZero n] (x : ZMod n) :
    (x.val : ℤ) • (1 : ZMod n) = x := by
  rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma zmod_prime_bot_isPrime (p : ℕ) [Fact p.Prime] :
    (⊥ : Submodule ℤ (ZMod p)).IsPrime := by
  have hp : Nat.Prime p := Fact.out
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hne : (0 : ZMod p) ≠ 1 := fun h ↦ by
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one
      ((ZMod.intCast_zmod_eq_zero_iff_dvd 1 p).mp (by simpa using h.symm))
    have hlt := hp.one_lt; omega
  refine ⟨fun htop ↦ hne ((mem_bot ℤ).mp (htop ▸ mem_top : (1 : ZMod p) ∈ ⊥)).symm,
    fun {r x} hrx ↦ ?_⟩
  rw [mem_bot, zsmul_eq_mul] at hrx
  have hxval : (x.val : ℤ) • (1 : ZMod p) = x := zmod_eq_val_zsmul_one x
  have hdvd : (p : ℤ) ∣ r * (x.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa [zsmul_eq_mul, hxval] using hrx
  rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_mul.mp hdvd with hr | hx
  · exact Or.inr (mem_colon_univ_iff.mpr fun y ↦ by
      rw [mem_bot, zsmul_eq_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd r p).mpr hr, zero_mul])
  · refine Or.inl ((mem_bot ℤ).mpr ?_)
    have hx0 : ((x.val : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hx
    rw [← hxval, zsmul_eq_mul, hx0, zero_mul]

private lemma zmod_prime_ker_prime {m n : ℕ} (hm : m ∣ n) [Fact m.Prime]
    (hsurj : Function.Surjective (ZMod.castHom hm (ZMod m))) :
    (LinearMap.ker (ZMod.castHom hm (ZMod m)).toIntLinearMap).IsPrime := by
  change ((⊥ : Submodule ℤ (ZMod m)).comap (ZMod.castHom hm (ZMod m)).toIntLinearMap).IsPrime
  rw [isPrime_comap_iff_of_surjective hsurj]; exact zmod_prime_bot_isPrime m

private lemma ker_isCoatom_of_surj_rat {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : M →ₗ[ℚ] ℚ) (hf : Function.Surjective f) : IsCoatom (LinearMap.ker f) := by
  have hne : LinearMap.ker f ≠ ⊤ := fun htop ↦ by
    obtain ⟨u, hu⟩ := hf 1
    exact (one_ne_zero : (1 : ℚ) ≠ 0)
      (hu.symm.trans (LinearMap.mem_ker.mp (htop ▸ mem_top : u ∈ LinearMap.ker f)))
  refine ⟨hne, fun K hK ↦ eq_top_iff'.mpr fun x ↦ ?_⟩
  obtain ⟨y, hyK, hy⟩ : ∃ y ∈ K, y ∉ LinearMap.ker f := by
    by_contra h; push Not at h; exact hK.ne' (le_antisymm (fun z hz ↦ h z hz) hK.le)
  have hfy : f y ≠ 0 := fun h0 ↦ hy (LinearMap.mem_ker.mpr h0)
  have hker : x - (f x / f y) • y ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfy, sub_self]
  simpa using K.add_mem (hK.le hker) (K.smul_mem (f x / f y) hyK)

private lemma ne_bot_exists_mem_ne_zero {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {N : Submodule R M} (hN : N ≠ ⊥) : ∃ x ∈ N, x ≠ 0 := by
  by_contra h; push Not at h
  exact hN (eq_bot_iff.mpr fun z hz ↦ (Submodule.mem_bot R).mpr (h z hz))

/-- Over `ℤ`, `⊥ ≤ ZMod 6` is a prime-intersection (`2(ZMod 6) ⊓ 3(ZMod 6)`). -/
theorem isPrimeIntersection_bot_zmod_six : (⊥ : Submodule ℤ (ZMod 6)).IsPrimeIntersection := by
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let φ : ZMod 6 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)
  let ψ : ZMod 6 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)
  have hφ : Function.Surjective φ := fun y ↦ by
    fin_cases y <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩
  have hψ : Function.Surjective ψ := fun y ↦ by
    fin_cases y <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
  have hinf : LinearMap.ker φ.toIntLinearMap ⊓ LinearMap.ker ψ.toIntLinearMap = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hx₂, hx₃⟩
    have h2 : φ x = 0 := LinearMap.mem_ker.mp hx₂; have h3 : ψ x = 0 := LinearMap.mem_ker.mp hx₃
    fin_cases x <;>
      first | exact (mem_bot ℤ).mpr rfl | exact absurd h2 (by decide) | exact absurd h3 (by decide)
  rw [isPrimeIntersection_iff_exists_sInf_isPrime]
  refine ⟨{LinearMap.ker φ.toIntLinearMap, LinearMap.ker ψ.toIntLinearMap}, ?_,
    by simpa [sInf_pair] using hinf⟩
  rintro P (rfl | rfl)
  · exact zmod_prime_ker_prime (by decide : 2 ∣ 6) hφ
  · exact zmod_prime_ker_prime (by decide : 3 ∣ 6) hψ

/-- Over `ℤ`, `6ℤ ≤ ℤ` is a prime-intersection (hence semiprime). -/
theorem isPrimeIntersection_span_six_int : (span ℤ {(6 : ℤ)}).IsPrimeIntersection := by
  have hinf : span ℤ {(2 : ℤ)} ⊓ span ℤ {(3 : ℤ)} = span ℤ {(6 : ℤ)} := by
    ext x; simp only [mem_inf, Ideal.mem_span_singleton]
    exact ⟨fun ⟨h2, h3⟩ ↦ by omega, fun h6 ↦ ⟨dvd_trans (by decide) h6, dvd_trans (by decide) h6⟩⟩
  rw [isPrimeIntersection_iff_exists_sInf_isPrime]
  refine ⟨{span ℤ {(2 : ℤ)}, span ℤ {(3 : ℤ)}}, ?_, by simpa [sInf_pair] using hinf⟩
  rintro P (rfl | rfl)
  · exact isPrime_span_singleton_two_int
  · rw [isPrime_iff_idealIsPrime]
    exact (Ideal.span_singleton_prime (by decide : (3 : ℤ) ≠ 0)).mpr
      (Int.prime_iff_natAbs_prime.mpr Nat.prime_three)

/-- Over `ℤ`, `2ℤ × 2ℤ ≤ ℤ × ℤ` is prime yet not extraordinary. -/
theorem not_isExtraordinary_prod_span_two_int :
    ¬ ((span ℤ {(2 : ℤ)}).prod (span ℤ {(2 : ℤ)})).IsExtraordinary := by
  intro hex; let P₂ : Submodule ℤ ℤ := span ℤ {(2 : ℤ)}
  rcases hex.2 ((isPrime_prod_left_top_iff.mpr isPrime_span_singleton_two_int).isPrimeIntersection)
      ((isPrime_prod_top_right_iff.mpr isPrime_span_singleton_two_int).isPrimeIntersection)
      (fun ⟨_, _⟩ ⟨h₁, h₂⟩ ↦ ⟨h₁.1, h₂.2⟩) with hLP | hKP
  · exact absurd (Ideal.mem_span_singleton.mp
      (hLP ⟨zero_mem _, trivial⟩ : ((0 : ℤ), (1 : ℤ)) ∈ P₂.prod P₂).2) (by decide)
  · exact absurd (Ideal.mem_span_singleton.mp
      (hKP ⟨trivial, zero_mem _⟩ : ((1 : ℤ), (0 : ℤ)) ∈ P₂.prod P₂).1) (by decide)

/-- Over `ℚ`, `LinearMap.snd ℚ ℚ ℚ` has prime and completely irreducible kernel. -/
theorem isPrime_and_isCompletelyInfIrred_span_one_zero_rat_sq :
    (span ℚ {((1 : ℚ), (0 : ℚ))}).IsPrime ∧
      (span ℚ {((1 : ℚ), (0 : ℚ))}).IsCompletelyInfIrred := by
  let f : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.snd ℚ ℚ ℚ
  have heq : span ℚ {((1 : ℚ), (0 : ℚ))} = LinearMap.ker f := by
    refine le_antisymm (span_le.mpr (Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr rfl)))
      fun ⟨x, y⟩ hy ↦ ?_
    rw [LinearMap.mem_ker] at hy; dsimp [f] at hy; rw [hy]
    exact mem_span_singleton.mpr ⟨x, by ext <;> simp⟩
  have hcoat : IsCoatom (span ℚ {((1 : ℚ), (0 : ℚ))}) :=
    heq ▸ ker_isCoatom_of_surj_rat f fun y ↦ ⟨(0, y), rfl⟩
  exact ⟨IsPrime.of_isCoatom_semiring hcoat, IsCompletelyInfIrred.of_isCoatom hcoat⟩

/-- Over `ℚ`, `span ℚ {(1, 0)} ≤ ℚ × ℚ` is not extraordinary (nor strongly irreducible). -/
theorem not_isExtraordinary_span_one_zero_rat_sq :
    ¬ (span ℚ {((1 : ℚ), (0 : ℚ))}).IsExtraordinary := by
  intro hex
  let N : Submodule ℚ (ℚ × ℚ) := span ℚ {((1 : ℚ), (0 : ℚ))}
  let L : Submodule ℚ (ℚ × ℚ) := LinearMap.ker (LinearMap.fst ℚ ℚ ℚ)
  let K : Submodule ℚ (ℚ × ℚ) := LinearMap.ker (LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ)
  have hL : L.IsPrimeIntersection :=
    (IsPrime.of_isCoatom_semiring
      (ker_isCoatom_of_surj_rat _ fun y ↦ ⟨(y, 0), rfl⟩)).isPrimeIntersection
  have hK : K.IsPrimeIntersection :=
    (IsPrime.of_isCoatom_semiring
      (ker_isCoatom_of_surj_rat _ fun y ↦ ⟨(y, 0), sub_zero y⟩)).isPrimeIntersection
  have hinf : L ⊓ K ≤ N := fun ⟨x, y⟩ ⟨hxL, hxK⟩ ↦ by
    have hx0 : x = 0 := LinearMap.mem_ker.mp hxL
    have hxy : x - y = 0 := LinearMap.mem_ker.mp hxK
    rw [hx0, zero_sub, neg_eq_zero] at hxy
    rw [hx0, hxy]; exact N.zero_mem
  rcases hex.2 hL hK hinf with hLN | hKN
  · obtain ⟨_, hc⟩ := mem_span_singleton.mp
      (hLN (LinearMap.mem_ker.mpr rfl : ((0 : ℚ), (1 : ℚ)) ∈ L))
    exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa using congrArg Prod.snd hc)
  · obtain ⟨_, hc⟩ := mem_span_singleton.mp
      (hKN (LinearMap.mem_ker.mpr (sub_self (1 : ℚ)) : ((1 : ℚ), (1 : ℚ)) ∈ K))
    exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa using congrArg Prod.snd hc)

/-- Over `ℤ`, `⊥ ≤ ℤ` is strongly irreducible (`InfPrime`) and extraordinary. -/
theorem isExtraordinary_and_infPrime_bot_int :
    (⊥ : Submodule ℤ ℤ).IsExtraordinary ∧ InfPrime (⊥ : Submodule ℤ ℤ) := by
  have hinf : InfPrime (⊥ : Submodule ℤ ℤ) := by
    rw [isStronglyIrreducible_iff_infPrime]
    refine ⟨bot_ne_top, fun {L K} hLK ↦ ?_⟩
    by_contra hcon; push Not at hcon
    obtain ⟨a, haL, ha0⟩ := ne_bot_exists_mem_ne_zero fun h ↦ hcon.1 (le_of_eq h)
    obtain ⟨b, hbK, hb0⟩ := ne_bot_exists_mem_ne_zero fun h ↦ hcon.2 (le_of_eq h)
    exact mul_ne_zero ha0 hb0 ((mem_bot ℤ).mp (hLK
      ⟨by rw [mul_comm, ← smul_eq_mul]; exact L.smul_mem b haL,
        by rw [← smul_eq_mul]; exact K.smul_mem a hbK⟩))
  exact ⟨isExtraordinary_of_infPrime_of_isPrime hinf isPrime_bot_of_isTorsionFree, hinf⟩

/-- Over `ℤ`, `⊥ ≤ ℤ` is not completely irreducible (`⋂_{K > ⊥} K = ⊥`). -/
theorem not_isCompletelyInfIrred_bot_int : ¬ (⊥ : Submodule ℤ ℤ).IsCompletelyInfIrred := by
  rw [isCompletelyInfIrred_iff_sInf_ssubset]
  intro hlt
  refine hlt.not_ge fun x hx ↦ ?_
  by_contra hx0; rw [mem_bot] at hx0
  have hKgt : (⊥ : Submodule ℤ ℤ) < span ℤ {(2 * x : ℤ)} := lt_of_le_of_ne bot_le fun hbot ↦ by
    have h2x : 2 * x = 0 := (mem_bot ℤ).mp (hbot.symm ▸ mem_span_singleton_self (2 * x))
    omega
  obtain ⟨c, hc⟩ := mem_span_singleton.mp (mem_sInf.mp hx _ hKgt)
  rw [smul_eq_mul] at hc
  have hmul : x * (1 - 2 * c) = 0 := by
    calc x * (1 - 2 * c) = x - (2 * x) * c := by
          rw [mul_sub, mul_one, mul_left_comm x 2 c, ← mul_assoc 2 x c]
      _ = x - c * (2 * x) := by rw [mul_comm (2 * x) c]
      _ = 0 := sub_eq_zero.mpr hc.symm
  rcases mul_eq_zero.mp hmul with rfl | h12
  · exact hx0 rfl
  · omega

/-- Over `ℤ`, `⊥ ≤ ZMod 4` is completely irreducible yet not prime. -/
theorem isCompletelyInfIrred_and_not_isPrime_bot_zmod_four :
    (⊥ : Submodule ℤ (ZMod 4)).IsCompletelyInfIrred ∧ ¬ (⊥ : Submodule ℤ (ZMod 4)).IsPrime := by
  refine ⟨?_, fun hP ↦ ?_⟩
  · rw [isCompletelyInfIrred_iff_sInf_ssubset]
    refine lt_of_le_of_ne bot_le fun hbot ↦ ?_
    have h2mem : (2 : ZMod 4) ∈ sInf {K : Submodule ℤ (ZMod 4) | ⊥ < K} :=
      mem_sInf.mpr fun K hK ↦ by
        obtain ⟨y, hyK, hy0⟩ := ne_bot_exists_mem_ne_zero hK.ne'
        fin_cases y <;> first | exact absurd rfl hy0 | exact hyK |
          exact (by decide : (2 : ℤ) • (1 : ZMod 4) = 2) ▸ K.smul_mem 2 hyK |
          exact (by decide : (2 : ℤ) • (3 : ZMod 4) = 2) ▸ K.smul_mem 2 hyK
    exact absurd ((mem_bot ℤ).mp (hbot.symm ▸ h2mem)) (by decide)
  · have h4 : (2 : ℤ) • (2 : ZMod 4) ∈ (⊥ : Submodule ℤ (ZMod 4)) := (mem_bot ℤ).mpr (by decide)
    rcases hP.mem_or_mem h4 with h2 | hcol
    · exact absurd ((mem_bot ℤ).mp h2) (by decide)
    · exact absurd ((mem_bot ℤ).mp (mem_colon_univ_iff.mp hcol 1)) (by decide)

/-- Lying-over witness: `ZMod 6` over `ℤ` admits a prime submodule with colon ideal `2ℤ`,
whereas `ZMod 2` admits no prime submodule with colon ideal `3ℤ` since `2ℤ ≰ 3ℤ`. -/
theorem exists_isPrime_colon_eq_zmod_six_and_sharpness :
    (∃ Q : Submodule ℤ (ZMod 6), Q.IsPrime ∧ Q.colon Set.univ = Ideal.span {(2 : ℤ)}) ∧
      ¬ (∃ Q : Submodule ℤ (ZMod 2), Q.IsPrime ∧ Q.colon Set.univ = Ideal.span {(3 : ℤ)}) := by
  have hp2 : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr
      (Int.prime_iff_natAbs_prime.mpr Nat.prime_two)
  have hle6 : (⊥ : Submodule ℤ (ZMod 6)).colon Set.univ ≤ Ideal.span {(2 : ℤ)} := fun r hr ↦ by
    have hr1 : r • (1 : ZMod 6) = 0 := (mem_bot ℤ).mp (mem_colon_univ_iff.mp hr 1)
    rw [zsmul_eq_mul, mul_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at hr1
    exact Ideal.mem_span_singleton.mpr (dvd_trans (by decide : (2 : ℤ) ∣ 6) hr1)
  refine ⟨exists_isPrime_colon_eq hle6, fun ⟨Q, _, hQ⟩ ↦ ?_⟩
  have h2mem : (2 : ℤ) ∈ (⊥ : Submodule ℤ (ZMod 2)).colon Set.univ :=
    mem_colon_univ_iff.mpr fun x ↦ (by fin_cases x <;> decide : (2 : ℤ) • x = 0) ▸ zero_mem _
  have h2in3 : (2 : ℤ) ∈ Ideal.span {(3 : ℤ)} :=
    hQ ▸ colon_mono (bot_le : (⊥ : Submodule ℤ (ZMod 2)) ≤ Q) Set.Subset.rfl h2mem
  exact absurd (Ideal.mem_span_singleton.mp h2in3) (by decide)

end ExtraordinaryWitnesses

end Submodule
