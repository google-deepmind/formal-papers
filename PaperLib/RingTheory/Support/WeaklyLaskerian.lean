module

public import PaperLib.RingTheory.Support.Torsion
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Lasker

import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-!
# Weakly Laskerian and FSF Modules

This module introduces two standard finiteness conditions on modules over a commutative ring $R$:
- **Weakly Laskerian modules** (Divaani-Aazar and Mafi, 2005): an $R$-module $M$ satisfies
  `Module.IsWeaklyLaskerian R M` if $\mathrm{Ass}_R(M / N)$ is finite for every submodule
  $N \le M$.
- **FSF modules** (Quy, 2010): an $R$-module $M$ satisfies `Module.IsFSF R M` if there exists a
  finitely generated submodule $N \le M$ whose quotient $M / N$ has finite support
  $\mathrm{Supp}_R(M / N)$ in $\mathrm{Spec}(R)$.

We establish basic closure and inheritance properties (`IsLasker.isWeaklyLaskerian` via
`Submodule.associatedPrimes_eq_quotient`, Noetherian inheritance, linear equivalence invariance, and
submodule/quotient permanence), together with explicit separating $\mathbb{Z}$-module witnesses:
$\bigoplus_{n \in \mathbb{N}} \mathbb{Z} / (2)$ is FSF and weakly Laskerian yet not finitely
generated, whereas $\bigoplus_{p \text{ prime}} \mathbb{Z} / (p)$ is neither weakly Laskerian nor
FSF.

## Main declarations

- `Submodule.associatedPrimes_eq_quotient`: equality between `N.associatedPrimes` and
  `associatedPrimes R (M ⧸ N)`.
- `Module.IsWeaklyLaskerian`, `Module.isWeaklyLaskerian_def`, `Module.isWeaklyLaskerian_iff`,
  `Module.isWeaklyLaskerian_iff_finite_associatedPrimeSpectrum`,
  `Module.IsWeaklyLaskerian.finite_associatedPrimes`,
  `Module.IsWeaklyLaskerian.finite_associatedPrimeSpectrum`,
  `Module.isWeaklyLaskerian_of_subsingleton`, `LinearEquiv.isWeaklyLaskerian_iff`,
  `Module.IsWeaklyLaskerian.quotient`, `Module.IsWeaklyLaskerian.of_injective`,
  `Module.IsWeaklyLaskerian.submodule`, `Module.IsWeaklyLaskerian.of_isLasker`,
  `Module.isWeaklyLaskerian_of_isNoetherian`: weakly Laskerian modules and inheritance.
- `Module.IsFSF`, `Module.isFSF_def`, `Module.isFSF_iff`, `Module.isFSF_of_subsingleton`,
  `Module.isFSF_of_finite`, `LinearEquiv.isFSF_iff`, `Module.IsFSF.of_surjective`,
  `Module.IsFSF.quotient`: FSF modules and quotient permanence.
- `Module.isFSF_directSum_nat_quotient_span_two_int`,
  `Module.isWeaklyLaskerian_directSum_nat_quotient_span_two_int`,
  `Module.not_finite_directSum_nat_quotient_span_two_int`,
  `Module.not_isWeaklyLaskerian_directSum_prime_int`,
  `Module.not_isFSF_directSum_prime_int`: separating witnesses over $\mathbb{Z}$.

## References

* Ali Fathi, *A new characterization of the weakly Laskerian (FSF) modules*, arXiv:2507.04573
  (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped DirectSum

namespace Submodule

private lemma bot_colon_mkQ_eq {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) (x : M) :
    (⊥ : Submodule R (M ⧸ N)).colon {N.mkQ x} = N.colon {x} := by
  ext r
  simp only [mem_colon_singleton, mem_bot, mkQ_apply, ← Quotient.mk_smul, Quotient.mk_eq_zero]

/-- For a submodule $N \le M$ over a commutative ring $R$, the submodule-level associated primes
`N.associatedPrimes` coincide with `associatedPrimes R (M ⧸ N)`. -/
theorem associatedPrimes_eq_quotient {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) : N.associatedPrimes = associatedPrimes R (M ⧸ N) := by
  ext I
  rw [AssociatePrimes.mem_iff, N.isAssociatedPrime_def, AssociatedPrimes.mem_iff,
    IsAssociatedPrime, Submodule.isAssociatedPrime_def]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨N.mkQ x, by rw [bot_colon_mkQ_eq]⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := N.mkQ_surjective y
    exact ⟨x, by rw [bot_colon_mkQ_eq]⟩

end Submodule

namespace Module

section WeaklyLaskerian

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- An $R$-module $M$ is *weakly Laskerian* if every quotient $M / N$ by a submodule $N \le M$ has
finitely many associated primes. -/
@[expose] def IsWeaklyLaskerian : Prop :=
  ∀ N : Submodule R M, (associatedPrimes R (M ⧸ N)).Finite

variable {R M}

/-- Definitional equality for `Module.IsWeaklyLaskerian`. -/
theorem isWeaklyLaskerian_def :
    IsWeaklyLaskerian R M = ∀ N : Submodule R M, (associatedPrimes R (M ⧸ N)).Finite :=
  rfl

/-- Characterization of `Module.IsWeaklyLaskerian` in terms of `associatedPrimes`. -/
theorem isWeaklyLaskerian_iff :
    IsWeaklyLaskerian R M ↔ ∀ N : Submodule R M, (associatedPrimes R (M ⧸ N)).Finite :=
  Iff.rfl

/-- Characterization of `Module.IsWeaklyLaskerian` using `Module.associatedPrimeSpectrum`. -/
theorem isWeaklyLaskerian_iff_finite_associatedPrimeSpectrum :
    IsWeaklyLaskerian R M ↔ ∀ N : Submodule R M, (associatedPrimeSpectrum R (M ⧸ N)).Finite := by
  refine forall_congr' fun N ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact h.preimage fun _ _ _ _ heq ↦ PrimeSpectrum.ext heq
  · rw [← image_asIdeal_associatedPrimeSpectrum]
    exact h.image PrimeSpectrum.asIdeal

/-- If $M$ is weakly Laskerian, then `associatedPrimes R (M ⧸ N)` is finite for every submodule
$N \le M$. -/
theorem IsWeaklyLaskerian.finite_associatedPrimes (h : IsWeaklyLaskerian R M)
    (N : Submodule R M) : (associatedPrimes R (M ⧸ N)).Finite :=
  h N

/-- If $M$ is weakly Laskerian, then `Module.associatedPrimeSpectrum R (M ⧸ N)` is finite for
every submodule $N \le M$. -/
theorem IsWeaklyLaskerian.finite_associatedPrimeSpectrum (h : IsWeaklyLaskerian R M)
    (N : Submodule R M) : (associatedPrimeSpectrum R (M ⧸ N)).Finite :=
  (isWeaklyLaskerian_iff_finite_associatedPrimeSpectrum.mp h) N

/-- Every subsingleton $R$-module is weakly Laskerian. -/
theorem isWeaklyLaskerian_of_subsingleton [Subsingleton M] : IsWeaklyLaskerian R M := fun N ↦ by
  rw [associatedPrimes.eq_empty_of_subsingleton]
  exact Set.finite_empty

/-- Every quotient of a weakly Laskerian module is weakly Laskerian. -/
theorem IsWeaklyLaskerian.quotient (h : IsWeaklyLaskerian R M) (N : Submodule R M) :
    IsWeaklyLaskerian R (M ⧸ N) := by
  intro K
  let L := K.comap N.mkQ
  have hLK : L.map N.mkQ = K := Submodule.map_comap_eq_self (Submodule.range_mkQ N ▸ le_top)
  have e : ((M ⧸ N) ⧸ K) ≃ₗ[R] (M ⧸ L) :=
    (Submodule.quotEquivOfEq K (L.map N.mkQ) hLK.symm).trans
      (Submodule.quotientQuotientEquivQuotient N L (N.le_comap_mkQ K))
  rw [LinearEquiv.AssociatedPrimes.eq e]
  exact h L

/-- Weakly Laskerianness descends along injective $R$-linear maps. -/
theorem IsWeaklyLaskerian.of_injective {N : Type*} [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} (hf : Function.Injective f) (hN : IsWeaklyLaskerian R N) :
    IsWeaklyLaskerian R M := by
  intro L
  let g : (M ⧸ L) →ₗ[R] (N ⧸ L.map f) := L.mapQ (L.map f) f (Submodule.le_comap_map f L)
  have hker : LinearMap.ker g = ⊥ := by
    rw [Submodule.ker_mapQ, Submodule.comap_map_eq_of_injective hf, Submodule.mkQ_map_self]
  exact (hN (L.map f)).subset (associatedPrimes.subset_of_injective (LinearMap.ker_eq_bot.mp hker))

/-- Every submodule of a weakly Laskerian module is weakly Laskerian. -/
theorem IsWeaklyLaskerian.submodule (h : IsWeaklyLaskerian R M) (N : Submodule R M) :
    IsWeaklyLaskerian R N :=
  IsWeaklyLaskerian.of_injective N.injective_subtype h

/-- Every Laskerian $R$-module is weakly Laskerian. -/
theorem IsWeaklyLaskerian.of_isLasker (h : IsLasker R M) : IsWeaklyLaskerian R M := by
  intro N
  obtain ⟨t, ht⟩ := Submodule.IsLasker.exists_isMinimalPrimaryDecomposition h N
  rw [← Submodule.associatedPrimes_eq_quotient, ← ht.image_radical_eq_associated_primes]
  exact t.finite_toSet.image _

/-- Every Noetherian $R$-module is weakly Laskerian. -/
theorem isWeaklyLaskerian_of_isNoetherian [IsNoetherian R M] : IsWeaklyLaskerian R M :=
  IsWeaklyLaskerian.of_isLasker (Submodule.isLasker R M)

end WeaklyLaskerian

section FSF

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- An $R$-module $M$ is an *FSF module* if there exists a finitely generated submodule $N \le M$
such that $\mathrm{Supp}_R(M / N)$ is finite. -/
@[expose] def IsFSF : Prop :=
  ∃ N : Submodule R M, N.FG ∧ (Module.support R (M ⧸ N)).Finite

variable {R M}

/-- Definitional equality for `Module.IsFSF`. -/
theorem isFSF_def :
    IsFSF R M = ∃ N : Submodule R M, N.FG ∧ (Module.support R (M ⧸ N)).Finite :=
  rfl

/-- Characterization of `Module.IsFSF` in terms of a finitely generated submodule with finite
quotient support. -/
theorem isFSF_iff :
    IsFSF R M ↔ ∃ N : Submodule R M, N.FG ∧ (Module.support R (M ⧸ N)).Finite :=
  Iff.rfl

/-- Every subsingleton $R$-module is an FSF module. -/
theorem isFSF_of_subsingleton [Subsingleton M] : IsFSF R M :=
  ⟨⊥, Submodule.fg_bot, by rw [Module.support_eq_empty]; exact Set.finite_empty⟩

/-- Every finitely generated $R$-module is an FSF module. -/
theorem isFSF_of_finite [Module.Finite R M] : IsFSF R M :=
  ⟨⊤, Module.Finite.fg_top, by rw [Module.support_eq_empty]; exact Set.finite_empty⟩

/-- Surjective $R$-linear images of FSF modules are FSF modules. -/
theorem IsFSF.of_surjective {N : Type*} [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} (hf : Function.Surjective f) (hM : IsFSF R M) : IsFSF R N := by
  obtain ⟨K, hK, hsupp⟩ := hM
  refine ⟨K.map f, hK.map f, ?_⟩
  let g : (M ⧸ K) →ₗ[R] (N ⧸ K.map f) := K.mapQ (K.map f) f (Submodule.le_comap_map f K)
  have hgsurj : Function.Surjective g := fun y ↦ by
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨m, rfl⟩ := hf n
    exact ⟨Submodule.Quotient.mk m, rfl⟩
  exact hsupp.subset (Module.support_subset_of_surjective g hgsurj)

/-- Every quotient of an FSF module is an FSF module. -/
theorem IsFSF.quotient (h : IsFSF R M) (N : Submodule R M) : IsFSF R (M ⧸ N) :=
  h.of_surjective (Submodule.mkQ_surjective N)

end FSF

end Module

namespace LinearEquiv

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Linear equivalences preserve and reflect `Module.IsWeaklyLaskerian`. -/
theorem isWeaklyLaskerian_iff (e : M ≃ₗ[R] N) :
    Module.IsWeaklyLaskerian R M ↔ Module.IsWeaklyLaskerian R N :=
  ⟨fun h ↦ Module.IsWeaklyLaskerian.of_injective e.symm.injective h,
    fun h ↦ Module.IsWeaklyLaskerian.of_injective e.injective h⟩

/-- Linear equivalences preserve and reflect `Module.IsFSF`. -/
theorem isFSF_iff (e : M ≃ₗ[R] N) : Module.IsFSF R M ↔ Module.IsFSF R N :=
  ⟨fun h ↦ h.of_surjective e.surjective, fun h ↦ h.of_surjective e.symm.surjective⟩

end LinearEquiv

namespace Module

private lemma two_smul_eq_zero_directSum_two (x : ⨁ _ : ℕ, ℤ ⧸ Ideal.span {(2 : ℤ)}) :
    (2 : ℤ) • x = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i y =>
    rw [← DirectSum.of_smul]
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h0 : (2 : ℤ) • Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) a = 0 := by
      rw [← map_zsmul, zsmul_eq_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right a _ (Ideal.subset_span rfl)
    rw [h0, map_zero]
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]

private lemma support_quotient_directSum_two_subset
    (L : Submodule ℤ (⨁ _ : ℕ, ℤ ⧸ Ideal.span {(2 : ℤ)})) :
    Module.support ℤ ((⨁ _ : ℕ, ℤ ⧸ Ideal.span {(2 : ℤ)}) ⧸ L) ⊆ {Int.primeSpecTwo} := by
  intro p hp
  have h2ann : (2 : ℤ) ∈ Module.annihilator ℤ ((⨁ _ : ℕ, ℤ ⧸ Ideal.span {(2 : ℤ)}) ⧸ L) := by
    rw [Module.mem_annihilator]
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L q
    rw [← Submodule.Quotient.mk_smul, two_smul_eq_zero_directSum_two, Submodule.Quotient.mk_zero]
  have hle : Ideal.span {(2 : ℤ)} ≤ p.asIdeal :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Module.annihilator_le_of_mem_support hp h2ann)
  exact Set.mem_singleton_iff.mpr (PrimeSpectrum.ext
    (((PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible).eq_of_le
      p.isPrime.ne_top hle).symm.trans Int.primeSpecTwo_asIdeal.symm))

/-- The infinite direct sum $\bigoplus_{n \in \mathbb{N}} \mathbb{Z} / (2)$ is an FSF
$\mathbb{Z}$-module. -/
theorem isFSF_directSum_nat_quotient_span_two_int :
    IsFSF ℤ (⨁ _ : ℕ, ℤ ⧸ Ideal.span {(2 : ℤ)}) :=
  ⟨⊥, Submodule.fg_bot,
    (Set.finite_singleton Int.primeSpecTwo).subset (support_quotient_directSum_two_subset ⊥)⟩

/-- The infinite direct sum $\bigoplus_{n \in \mathbb{N}} \mathbb{Z} / (2)$ is a weakly
Laskerian $\mathbb{Z}$-module. -/
theorem isWeaklyLaskerian_directSum_nat_quotient_span_two_int :
    IsWeaklyLaskerian ℤ (⨁ _ : ℕ, ℤ ⧸ Ideal.span {(2 : ℤ)}) := by
  rw [isWeaklyLaskerian_iff_finite_associatedPrimeSpectrum]
  intro L
  exact ((Set.finite_singleton Int.primeSpecTwo).subset
    (support_quotient_directSum_two_subset L)).subset associatedPrimeSpectrum_subset_support

/-- The infinite direct sum $\bigoplus_{n \in \mathbb{N}} \mathbb{Z} / (2)$ is not finitely
generated over $\mathbb{Z}$, separating FSF (and weakly Laskerian) modules from finitely generated
and Noetherian modules. -/
theorem not_finite_directSum_nat_quotient_span_two_int :
    ¬ Module.Finite ℤ (⨁ _ : ℕ, ℤ ⧸ Ideal.span {(2 : ℤ)}) := by
  intro hfin
  have hnoeth : IsNoetherian ℤ (⨁ _ : ℕ, ℤ ⧸ Ideal.span {(2 : ℤ)}) :=
    isNoetherian_of_isNoetherianRing_of_finite ℤ _
  let f : ℕ →o Submodule ℤ (⨁ _ : ℕ, ℤ ⧸ Ideal.span {(2 : ℤ)}) :=
    { toFun := fun n ↦ ⨆ k < n, LinearMap.range (DirectSum.lof ℤ ℕ
        (fun _ ↦ ℤ ⧸ Ideal.span {(2 : ℤ)}) k)
      monotone' := fun _ _ hab ↦ iSup_le fun k ↦ iSup_le fun hk ↦
        le_iSup_of_le k (le_iSup_of_le (lt_of_lt_of_le hk hab) le_rfl) }
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hnoeth f
  have hmem : DirectSum.lof ℤ ℕ (fun _ ↦ ℤ ⧸ Ideal.span {(2 : ℤ)}) n 1 ∈ f (n + 1) :=
    Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem (Nat.lt_succ_self n) ⟨1, rfl⟩)
  rw [← hn (n + 1) (Nat.le_succ n)] at hmem
  have hcomp : ∀ x ∈ f n, DirectSum.component ℤ ℕ (fun _ ↦ ℤ ⧸ Ideal.span {(2 : ℤ)}) n x = 0 := by
    intro x hx
    refine Submodule.iSup_induction (fun k ↦ ⨆ (_ : k < n), LinearMap.range
      (DirectSum.lof ℤ ℕ (fun _ ↦ ℤ ⧸ Ideal.span {(2 : ℤ)}) k))
      (motive := fun z ↦ DirectSum.component ℤ ℕ (fun _ ↦ ℤ ⧸ Ideal.span {(2 : ℤ)}) n z = 0)
      hx (fun k y hy ↦ ?_) (map_zero _) (fun _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    by_cases hkn : k < n
    · rw [iSup_pos hkn] at hy
      obtain ⟨z, rfl⟩ := hy
      rw [DirectSum.component.of]
      split_ifs with heq
      · exact absurd heq hkn.ne
      · rfl
    · rw [iSup_neg hkn, Submodule.mem_bot] at hy
      rw [hy, map_zero]
  have hzero := hcomp _ hmem
  rw [DirectSum.component.of] at hzero
  split_ifs at hzero with heq
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
    omega
  · exact absurd rfl heq

/-- The infinite direct sum $\bigoplus_{p \text{ prime}} \mathbb{Z} / (p)$ is not weakly
Laskerian over $\mathbb{Z}$. -/
theorem not_isWeaklyLaskerian_directSum_prime_int :
    ¬ IsWeaklyLaskerian ℤ (⨁ p : {p : ℕ // p.Prime}, ℤ ⧸ Ideal.span {(p.val : ℤ)}) := by
  intro h
  have hfin := (h ⊥).subset (associatedPrimes.subset_of_injective
    ((⊥ : Submodule ℤ _).quotEquivOfEqBot rfl).symm.injective)
  have hsub : ∀ p : {p : ℕ // p.Prime}, Ideal.span {(p.val : ℤ)} ∈
      associatedPrimes ℤ (⨁ p : {p : ℕ // p.Prime}, ℤ ⧸ Ideal.span {(p.val : ℤ)}) := by
    intro p
    have hp : (Ideal.span {(p.val : ℤ)}).IsPrime :=
      Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp p.property)
    have hass : Ideal.span {(p.val : ℤ)} ∈ associatedPrimes ℤ (ℤ ⧸ Ideal.span {(p.val : ℤ)}) := by
      rw [associatedPrimes.eq_singleton_of_isPrimary hp.isPrimary, hp.radical]
      exact Set.mem_singleton _
    exact associatedPrimes.subset_of_injective (f := DirectSum.lof ℤ {p : ℕ // p.Prime} _ p)
      DFinsupp.single_injective hass
  have hinj : Function.Injective (fun p : {p : ℕ // p.Prime} ↦ Ideal.span {(p.val : ℤ)}) := by
    intro p q hpq
    dsimp only at hpq
    have hmem : (q.val : ℤ) ∈ Ideal.span {(p.val : ℤ)} := by rw [hpq]; exact Ideal.subset_span rfl
    rw [Ideal.mem_span_singleton] at hmem
    have hdvd : p.val ∣ q.val := Int.natCast_dvd.mp hmem
    exact Subtype.ext ((q.property.dvd_iff_eq p.property.ne_one).mp hdvd).symm
  have hinf : (Set.range (fun p : {p : ℕ // p.Prime} ↦ Ideal.span {(p.val : ℤ)})).Infinite := by
    have : Infinite {p : ℕ // p.Prime} := Nat.infinite_setOfPred_prime.to_subtype
    exact Set.infinite_range_of_injective hinj
  exact hinf (hfin.subset (Set.range_subset_iff.mpr hsub))

/-- The infinite direct sum $\bigoplus_{p \text{ prime}} \mathbb{Z} / (p)$ is not an FSF
$\mathbb{Z}$-module. -/
theorem not_isFSF_directSum_prime_int :
    ¬ IsFSF ℤ (⨁ p : {p : ℕ // p.Prime}, ℤ ⧸ Ideal.span {(p.val : ℤ)}) := by
  classical
  rintro ⟨N, hN, hsupp⟩
  obtain ⟨s, hs⟩ := hN
  let P : Finset ℕ := s.biUnion fun m ↦ (DFinsupp.support m).image Subtype.val
  have hbound : ∀ y ∈ N, ∀ q : {p : ℕ // p.Prime}, P.sup id < q.val → y q = 0 := by
    intro y hy q hq
    rw [← hs] at hy
    refine Submodule.span_induction (fun m hm ↦ ?_) rfl
      (fun a b _ _ ha hb ↦ by simp [ha, hb])
      (fun r a _ ha ↦ by rw [DFinsupp.coe_smul, Pi.smul_apply, ha, smul_zero]) hy
    by_contra hnz
    have hmem : q.val ∈ P := Finset.mem_biUnion.mpr
      ⟨m, hm, Finset.mem_image.mpr ⟨q, DFinsupp.mem_support_iff.mpr hnz, rfl⟩⟩
    exact absurd (Finset.le_sup (f := id) hmem) (not_le_of_gt hq)
  let T : Set ℕ := {q : ℕ | q.Prime ∧ P.sup id < q}
  have hTinf : T.Infinite := by
    have hsub : T = {q : ℕ | q.Prime} \ {q : ℕ | q ≤ P.sup id} := by
      ext q
      simp [T, not_le]
    rw [hsub]
    exact Nat.infinite_setOfPred_prime.sdiff (Set.finite_le_nat (P.sup id))
  let ι : T → PrimeSpectrum ℤ := fun q ↦ ⟨Ideal.span {(q.val : ℤ)},
    Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp q.property.1)⟩
  have hι_inj : Function.Injective ι := by
    intro a b hab
    have heq : Ideal.span {(a.val : ℤ)} = Ideal.span {(b.val : ℤ)} :=
      congrArg PrimeSpectrum.asIdeal hab
    have hmem : (b.val : ℤ) ∈ Ideal.span {(a.val : ℤ)} := heq ▸ Ideal.subset_span rfl
    rw [Ideal.mem_span_singleton] at hmem
    have hdvd : a.val ∣ b.val := Int.natCast_dvd.mp hmem
    exact Subtype.ext ((b.property.1.dvd_iff_eq a.property.1.ne_one).mp hdvd).symm
  have hι_mem : ∀ q : T, ι q ∈ Module.support ℤ
      ((⨁ p : {p : ℕ // p.Prime}, ℤ ⧸ Ideal.span {(p.val : ℤ)}) ⧸ N) := by
    intro q
    let φ : (ℤ ⧸ Ideal.span {(q.val : ℤ)}) →ₗ[ℤ]
        ((⨁ p : {p : ℕ // p.Prime}, ℤ ⧸ Ideal.span {(p.val : ℤ)}) ⧸ N) :=
      N.mkQ.comp (DirectSum.lof ℤ {p : ℕ // p.Prime}
        (fun p ↦ ℤ ⧸ Ideal.span {(p.val : ℤ)}) ⟨q.val, q.property.1⟩)
    have hφinj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun a ha ↦ by
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at ha
      have h0 := hbound _ ha ⟨q.val, q.property.1⟩ q.property.2
      change (DirectSum.lof ℤ {p : ℕ // p.Prime}
        (fun p ↦ ℤ ⧸ Ideal.span {(p.val : ℤ)}) ⟨q.val, q.property.1⟩ a)
        ⟨q.val, q.property.1⟩ = 0 at h0
      rwa [DirectSum.lof_eq_of, DirectSum.of_eq_same] at h0
    have hq_mem : ι q ∈ Module.support ℤ (ℤ ⧸ Ideal.span {(q.val : ℤ)}) := by
      rw [Module.support_quotient_ideal, PrimeSpectrum.mem_zeroLocus]
    exact Module.support_subset_of_injective φ hφinj hq_mem
  have : Infinite T := hTinf.to_subtype
  exact (Set.infinite_range_of_injective hι_inj)
    (hsupp.subset (Set.range_subset_iff.mpr hι_mem))

end Module
