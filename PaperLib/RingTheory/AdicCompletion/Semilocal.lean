module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import TauCeti.RingTheory.AdicCompletion.AlgHom

import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.LocalRing.NonLocalRing

/-!
# Chinese Remainder Splitting and Semilocal Adic Completions

Completing a commutative ring `R` (or an `R`-module `M`) along a finite intersection `J = ⨅ i, I i`
of pairwise coprime ideals splits canonically as the direct product of the `I i`-adic completions,
without Noetherian or finite-generation assumptions and allowing empty index types and unit ideals.
Combining this splitting with the isomorphism between `AdicCompletion 𝔪 R` and the completion of a
localization `Rₘ` at `𝔪 Rₘ` yields the structure theorem for completions of semilocal commutative
rings along their Jacobson radical.

## Main declarations

* `Ideal.pairwise_isCoprime_pow`, `Ideal.iInf_pow_eq_of_pairwise_isCoprime`,
  `Ideal.quotientInfAlgEquivPiQuotient`, `Ideal.quotientInfPowAlgEquivPiQuotient`,
  `Submodule.quotientInfPowSMulTopLinearEquiv`: coprime power intersections and Chinese Remainder
  isomorphisms for rings and modules.
* `AdicCompletion.factor`, `AdicCompletion.factor_smul`, `AdicCompletion.coprimeAlgEquiv`,
  `AdicCompletion.infAlgEquivProd`, `AdicCompletion.coprimeLinearEquiv`,
  `AdicCompletion.coprimeSemilinearEquiv`: change-of-ideal module transition maps and Chinese
  Remainder splittings of ring and module adic completions.
* `AdicCompletion.localizationAtMaximalAlgEquiv`, `AdicCompletion.localizationAtPrimeAlgEquiv`:
  maximal-ideal localization-completion `R`-algebra isomorphisms.
* `Ring.jacobson_eq_iInf_maximalSpectrum`, `MaximalSpectrum.pairwise_isCoprime`,
  `AdicCompletion.semilocalJacobsonAlgEquiv`, `AdicCompletion.semilocalJacobsonStalkAlgEquiv`:
  semilocal Jacobson-radical completion decompositions.
* `AdicCompletion.instIsLocalRingIntSpanNatPrime`, `AdicCompletion.intSpanMulPrimeAlgEquiv`,
  `AdicCompletion.nontrivial_int_span_mul_prime`,
  `AdicCompletion.not_isLocalRing_int_span_mul_prime`, `AdicCompletion.intSpanSixRingEquiv`,
  `AdicCompletion.nontrivial_int_span_six`, `AdicCompletion.not_isLocalRing_int_span_six`:
  arithmetic witnesses over `ℤ`.
-/

public section

open Function

/-! ### Coprime ideal power intersections and module Chinese Remainder quotients -/

namespace Ideal

section CommSemiring

variable {R ι : Type*} [CommSemiring R] {I : ι → Ideal R}

/-- If `I : ι → Ideal R` is pairwise coprime in a commutative semiring `R`, then `fun i ↦ I i ^ n`
is pairwise coprime for every `n : ℕ`. -/
theorem pairwise_isCoprime_pow (hI : Pairwise (IsCoprime on I)) (n : ℕ) :
    Pairwise (IsCoprime on fun i ↦ I i ^ n) := fun _ _ hij ↦ (hI hij).pow

/-- For a finite pairwise coprime family `I : ι → Ideal R` in a commutative semiring `R` and any
`n : ℕ`, `(⨅ i, I i) ^ n = ⨅ i, I i ^ n` (allowing empty index types and unit ideals). -/
theorem iInf_pow_eq_of_pairwise_isCoprime [Finite ι] (hI : Pairwise (IsCoprime on I)) (n : ℕ) :
    (⨅ i, I i) ^ n = ⨅ i, I i ^ n := by
  classical
  have := Fintype.ofFinite ι
  have huniv : (⨅ i, I i) = ⨅ i ∈ (Finset.univ : Finset ι), I i := by simp
  have hpow : (⨅ i, I i ^ n) = ⨅ i ∈ (Finset.univ : Finset ι), I i ^ n := by simp
  rw [huniv, hpow, ← Ideal.prod_eq_iInf_of_pairwise_isCoprime fun i _ j _ hij ↦ hI hij,
    ← Finset.prod_pow, Ideal.prod_eq_iInf_of_pairwise_isCoprime fun i _ j _ hij ↦ (hI hij).pow]

end CommSemiring

section CommRing

variable {R ι : Type*} [CommRing R] [Finite ι] {I : ι → Ideal R}

/-- **Chinese Remainder Theorem** as an `R`-algebra isomorphism `(R ⧸ ⨅ i, I i) ≃ₐ[R] ∀ i, R ⧸ I i`
for a finite pairwise coprime family of ideals `I : ι → Ideal R`. -/
noncomputable def quotientInfAlgEquivPiQuotient (hI : Pairwise (IsCoprime on I)) :
    (R ⧸ ⨅ i, I i) ≃ₐ[R] ∀ i, R ⧸ I i :=
  AlgEquiv.ofCommutes (e := Ideal.quotientInfRingEquivPiQuotient I hI) fun _ ↦ rfl

/-- Explicit definition of `Ideal.quotientInfAlgEquivPiQuotient` from
`Ideal.quotientInfRingEquivPiQuotient`. -/
theorem quotientInfAlgEquivPiQuotient_def (hI : Pairwise (IsCoprime on I)) :
    quotientInfAlgEquivPiQuotient hI =
      AlgEquiv.ofCommutes (e := Ideal.quotientInfRingEquivPiQuotient I hI) fun _ ↦ rfl := by rfl

/-- `Ideal.quotientInfAlgEquivPiQuotient` sends the residue class of `r` to the tuple of residue
classes modulo each `I i`. -/
@[simp, grind =] theorem quotientInfAlgEquivPiQuotient_mk (hI : Pairwise (IsCoprime on I)) (r : R) :
    quotientInfAlgEquivPiQuotient hI (Ideal.Quotient.mk _ r) =
      fun i ↦ Ideal.Quotient.mk (I i) r := by rfl

/-- Power-level `R`-algebra Chinese Remainder isomorphism `(R ⧸ (⨅ i, I i) ^ n) ≃ₐ[R]
∀ i, R ⧸ I i ^ n` for a finite pairwise coprime family `I : ι → Ideal R` and `n : ℕ`. -/
noncomputable def quotientInfPowAlgEquivPiQuotient (hI : Pairwise (IsCoprime on I)) (n : ℕ) :
    (R ⧸ (⨅ i, I i) ^ n) ≃ₐ[R] ∀ i, R ⧸ I i ^ n :=
  (Ideal.quotientEquivAlgOfEq R (Ideal.iInf_pow_eq_of_pairwise_isCoprime hI n)).trans
    (quotientInfAlgEquivPiQuotient (pairwise_isCoprime_pow hI n))

/-- Explicit definition of `Ideal.quotientInfPowAlgEquivPiQuotient` via
`Ideal.quotientEquivAlgOfEq` and `Ideal.quotientInfAlgEquivPiQuotient`. -/
theorem quotientInfPowAlgEquivPiQuotient_def (hI : Pairwise (IsCoprime on I)) (n : ℕ) :
    quotientInfPowAlgEquivPiQuotient hI n =
      (Ideal.quotientEquivAlgOfEq R (Ideal.iInf_pow_eq_of_pairwise_isCoprime hI n)).trans
        (quotientInfAlgEquivPiQuotient (pairwise_isCoprime_pow hI n)) := by rfl

/-- The `i`-th coordinate of `Ideal.quotientInfPowAlgEquivPiQuotient` is the canonical quotient
projection `Ideal.Quotient.factor`. -/
@[simp, grind =] theorem quotientInfPowAlgEquivPiQuotient_apply (hI : Pairwise (IsCoprime on I))
    (n : ℕ) (x : R ⧸ (⨅ i, I i) ^ n) (i : ι) :
    quotientInfPowAlgEquivPiQuotient hI n x i =
      Ideal.Quotient.factor (Ideal.pow_right_mono (iInf_le I i) n) x := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl

/-- `Ideal.quotientInfPowAlgEquivPiQuotient` sends the residue class of `r` to the tuple of
residue classes modulo each `I i ^ n`. -/
@[simp, grind =] theorem quotientInfPowAlgEquivPiQuotient_mk (hI : Pairwise (IsCoprime on I))
    (n : ℕ) (r : R) :
    quotientInfPowAlgEquivPiQuotient hI n (Ideal.Quotient.mk _ r) =
      fun i ↦ Ideal.Quotient.mk (I i ^ n) r := by rfl

/-- The `i`-th coordinate of `Ideal.quotientInfPowAlgEquivPiQuotient` on the residue class of `r`
is `Ideal.Quotient.mk (I i ^ n) r`. -/
@[grind =] theorem quotientInfPowAlgEquivPiQuotient_mk_apply (hI : Pairwise (IsCoprime on I))
    (n : ℕ) (r : R) (i : ι) :
    quotientInfPowAlgEquivPiQuotient hI n (Ideal.Quotient.mk _ r) i =
      Ideal.Quotient.mk (I i ^ n) r := by rfl

private theorem factor_quotientInfPowAlgEquivPiQuotient_symm (hI : Pairwise (IsCoprime on I))
    {m n : ℕ} (hle : m ≤ n) (g : ∀ i, R ⧸ I i ^ n) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right hle)
        ((quotientInfPowAlgEquivPiQuotient hI n).symm g) =
      (quotientInfPowAlgEquivPiQuotient hI m).symm
        (fun i ↦ Ideal.Quotient.factor (Ideal.pow_le_pow_right hle) (g i)) := by
  apply (quotientInfPowAlgEquivPiQuotient hI m).injective; ext i
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective ((quotientInfPowAlgEquivPiQuotient hI n).symm g)
  have hg : g i = Ideal.Quotient.mk (I i ^ n) r := by
    have h := congrArg (fun z ↦ quotientInfPowAlgEquivPiQuotient hI n z i) hr
    rw [quotientInfPowAlgEquivPiQuotient_mk_apply, AlgEquiv.apply_symm_apply] at h; exact h.symm
  rw [← hr, Ideal.Quotient.factor_mk, quotientInfPowAlgEquivPiQuotient_mk_apply,
    AlgEquiv.apply_symm_apply, hg, Ideal.Quotient.factor_mk]

end CommRing

end Ideal

namespace Submodule

section CoprimeQuotient

variable {R ι : Type*} [CommRing R] [Finite ι] {I : ι → Ideal R}

private theorem bijective_pi_factor_pow_smul_top (hI : Pairwise (IsCoprime on I))
    (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) :
    Function.Bijective (LinearMap.pi fun i ↦
      Submodule.factor (Submodule.smul_mono_left (Ideal.pow_right_mono (iInf_le I i) n) :
        (⨅ j, I j) ^ n • (⊤ : Submodule R M) ≤ I i ^ n • (⊤ : Submodule R M))) := by
  classical
  have := Fintype.ofFinite ι
  choose e he using fun i ↦
    Ideal.exists_forall_sub_mem_ideal (Ideal.pairwise_isCoprime_pow hI n) (Pi.single i (1 : R))
  have he1 (i : ι) : 1 - e i ∈ I i ^ n := by simpa using (I i ^ n).neg_mem (he i i)
  have he0 (i j : ι) (hij : j ≠ i) : e i ∈ I j ^ n := by
    simpa [Pi.single_eq_of_ne hij] using he i j
  refine ⟨?_, fun g ↦ ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq; obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.Quotient.mk_eq_zero]
    have hsum : 1 - ∑ i : ι, e i ∈ (⨅ k, I k) ^ n := by
      rw [Ideal.iInf_pow_eq_of_pairwise_isCoprime hI n, Ideal.mem_iInf]; intro k
      rw [show 1 - ∑ i : ι, e i = (1 - e k) - ∑ i ∈ Finset.univ.erase k, e i by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; ring]
      exact (I k ^ n).sub_mem (he1 k)
        (Submodule.sum_mem _ fun i hi ↦ he0 i k (Finset.ne_of_mem_erase hi).symm)
    have hterm (i : ι) : e i • m ∈ (⨅ k, I k) ^ n • (⊤ : Submodule R M) := by
      have hmi : m ∈ I i ^ n • (⊤ : Submodule R M) := by
        simpa [LinearMap.pi_apply, Submodule.Quotient.mk_eq_zero] using congrFun hq i
      refine Submodule.smul_induction_on hmi
        (fun r hr x _ ↦ smul_smul (e i) r x ▸ Submodule.smul_mem_smul ?_ Submodule.mem_top)
        (fun x y hx hy ↦ smul_add (e i) x y ▸ Submodule.add_mem _ hx hy)
      rw [Ideal.iInf_pow_eq_of_pairwise_isCoprime hI n, Ideal.mem_iInf]; intro k
      by_cases hik : k = i
      · subst hik; exact (I k ^ n).mul_mem_left (e k) hr
      · exact (I k ^ n).mul_mem_right r (he0 i k hik)
    rw [show m = (1 - ∑ i : ι, e i) • m + ∑ i : ι, e i • m by
      rw [sub_smul, one_smul, Finset.sum_smul, sub_add_cancel]]
    exact Submodule.add_mem _ (Submodule.smul_mem_smul hsum Submodule.mem_top)
      (Submodule.sum_mem _ fun i _ ↦ hterm i)
  · choose m hm using fun i ↦ Submodule.mkQ_surjective _ (g i)
    refine ⟨Submodule.mkQ _ (∑ i : ι, e i • m i), funext fun k ↦ ?_⟩
    rw [LinearMap.pi_apply, Submodule.factor_mk, map_sum, Finset.sum_eq_single k]
    · rw [← hm k, Submodule.mkQ_apply, Submodule.mkQ_apply]
      refine ((Submodule.Quotient.eq (I k ^ n • ⊤)).mpr ?_).symm
      rw [show m k - e k • m k = (1 - e k) • m k by rw [sub_smul, one_smul]]
      exact Submodule.smul_mem_smul (he1 k) Submodule.mem_top
    · intro i _ hik; rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul (he0 i k hik.symm) Submodule.mem_top
    · exact fun hk ↦ absurd (Finset.mem_univ k) hk

/-- Power-level module Chinese Remainder isomorphism `(M ⧸ ((⨅ i, I i) ^ n • ⊤)) ≃ₗ[R]
∀ i, M ⧸ (I i ^ n • ⊤)` for a finite pairwise coprime family `I : ι → Ideal R`, any `R`-module `M`,
and any `n : ℕ`. -/
noncomputable def quotientInfPowSMulTopLinearEquiv (hI : Pairwise (IsCoprime on I))
    (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) :
    (M ⧸ ((⨅ i, I i) ^ n • (⊤ : Submodule R M))) ≃ₗ[R] ∀ i, M ⧸ (I i ^ n • (⊤ : Submodule R M)) :=
  LinearEquiv.ofBijective
    (LinearMap.pi fun i ↦
      Submodule.factor (Submodule.smul_mono_left (Ideal.pow_right_mono (iInf_le I i) n)))
    (bijective_pi_factor_pow_smul_top hI M n)

/-- Explicit characterization of `Submodule.quotientInfPowSMulTopLinearEquiv` as a linear map. -/
theorem quotientInfPowSMulTopLinearEquiv_def (hI : Pairwise (IsCoprime on I))
    (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) :
    (quotientInfPowSMulTopLinearEquiv hI M n).toLinearMap =
      LinearMap.pi fun i ↦
        Submodule.factor (Submodule.smul_mono_left (Ideal.pow_right_mono (iInf_le I i) n)) := by rfl

/-- The `i`-th coordinate of `Submodule.quotientInfPowSMulTopLinearEquiv` is the canonical quotient
projection `Submodule.factor`. -/
@[simp, grind =] theorem quotientInfPowSMulTopLinearEquiv_apply (hI : Pairwise (IsCoprime on I))
    (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ)
    (q : M ⧸ ((⨅ i, I i) ^ n • (⊤ : Submodule R M))) (i : ι) :
    quotientInfPowSMulTopLinearEquiv hI M n q i =
      Submodule.factor (Submodule.smul_mono_left (Ideal.pow_right_mono (iInf_le I i) n)) q := by rfl

/-- `Submodule.quotientInfPowSMulTopLinearEquiv` sends the residue class of `m` to the tuple of
residue classes modulo each `I i ^ n • ⊤`. -/
@[simp, grind =] theorem quotientInfPowSMulTopLinearEquiv_mk (hI : Pairwise (IsCoprime on I))
    (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) (m : M) :
    quotientInfPowSMulTopLinearEquiv hI M n (Submodule.Quotient.mk m) =
      fun i ↦ Submodule.Quotient.mk (p := I i ^ n • (⊤ : Submodule R M)) m := by rfl

/-- The `i`-th coordinate of `Submodule.quotientInfPowSMulTopLinearEquiv` on the residue class of
`m` is `Submodule.Quotient.mk m` modulo `I i ^ n • ⊤`. -/
@[grind =] theorem quotientInfPowSMulTopLinearEquiv_mk_apply (hI : Pairwise (IsCoprime on I))
    (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) (m : M) (i : ι) :
    quotientInfPowSMulTopLinearEquiv hI M n (Submodule.Quotient.mk m) i =
      Submodule.Quotient.mk (p := I i ^ n • (⊤ : Submodule R M)) m := by rfl

private theorem transitionMap_quotientInfPowSMulTopLinearEquiv_symm
    (hI : Pairwise (IsCoprime on I)) (M : Type*) [AddCommGroup M] [Module R M]
    {m n : ℕ} (hle : m ≤ n) (g : ∀ i, M ⧸ (I i ^ n • (⊤ : Submodule R M))) :
    AdicCompletion.transitionMap (⨅ i, I i) M hle
        ((quotientInfPowSMulTopLinearEquiv hI M n).symm g) =
      (quotientInfPowSMulTopLinearEquiv hI M m).symm
        (fun i ↦ AdicCompletion.transitionMap (I i) M hle (g i)) := by
  apply (quotientInfPowSMulTopLinearEquiv hI M m).injective; ext i
  obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ ((quotientInfPowSMulTopLinearEquiv hI M n).symm g)
  have hg : g i = Submodule.mkQ (I i ^ n • (⊤ : Submodule R M)) x := by
    have h := congrArg (fun z ↦ quotientInfPowSMulTopLinearEquiv hI M n z i) hx
    rw [Submodule.mkQ_apply, quotientInfPowSMulTopLinearEquiv_mk_apply,
      LinearEquiv.apply_symm_apply] at h; exact h.symm
  rw [← hx, AdicCompletion.transitionMap, Submodule.factorPow, Submodule.factor_mk,
    Submodule.mkQ_apply, quotientInfPowSMulTopLinearEquiv_mk_apply,
    LinearEquiv.apply_symm_apply, hg, AdicCompletion.transitionMap, Submodule.factorPow,
    Submodule.factor_mk, Submodule.mkQ_apply]

end CoprimeQuotient

end Submodule

/-! ### Change-of-ideal module maps and Chinese Remainder splitting of adic completions -/

namespace AdicCompletion

section Factor

variable {R : Type*} [CommRing R]

private theorem evalₐ_mapₐ_ofId {J K : Ideal R} (hJK : J ≤ K) (n : ℕ) (a : AdicCompletion J R) :
    evalₐ K n (mapₐ (Algebra.ofId R R) hJK a) =
      Ideal.Quotient.factor (Ideal.pow_right_mono hJK n) (evalₐ J n a) := by
  refine (evalₐ_mapₐ (Algebra.ofId R R) hJK n a).trans ?_
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (evalₐ J n a); rw [← hr]; rfl

private theorem mapₐ_ofId_comp {J K L : Ideal R} (hKL : K ≤ L) (hJK : J ≤ K)
    (x : AdicCompletion J R) :
    mapₐ (Algebra.ofId R R) hKL (mapₐ (Algebra.ofId R R) hJK x) =
      mapₐ (Algebra.ofId R R) (hJK.trans hKL) x :=
  ext_evalₐ fun n ↦ by
    have hstep :
        Ideal.Quotient.factor (Ideal.pow_right_mono hKL n)
            (Ideal.Quotient.factor (Ideal.pow_right_mono hJK n) (evalₐ J n x)) =
          Ideal.Quotient.factor (Ideal.pow_right_mono (hJK.trans hKL) n) (evalₐ J n x) := by
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (evalₐ J n x); rw [← hr]; rfl
    exact ((evalₐ_mapₐ_ofId hKL n _).trans
      (congrArg (Ideal.Quotient.factor _) (evalₐ_mapₐ_ofId hJK n x))).trans
      (hstep.trans (evalₐ_mapₐ_ofId (hJK.trans hKL) n x).symm)

private noncomputable def congrIdeal {J K : Ideal R} (hJK : J = K) :
    AdicCompletion J R ≃ₐ[R] AdicCompletion K R :=
  AlgEquiv.ofAlgHom (mapₐ (Algebra.ofId R R) hJK.le) (mapₐ (Algebra.ofId R R) hJK.ge)
    (AlgHom.ext fun x ↦ (mapₐ_ofId_comp hJK.le hJK.ge x).trans (by simp))
    (AlgHom.ext fun x ↦ (mapₐ_ofId_comp hJK.ge hJK.le x).trans (by simp))

/-- Functorial `R`-linear change-of-ideal transition map
`AdicCompletion J M →ₗ[R] AdicCompletion K M` induced by `J ≤ K`, reducing at level `n` to the
quotient projection `M ⧸ (J ^ n • ⊤) →ₗ[R] M ⧸ (K ^ n • ⊤)`. -/
noncomputable def factor {J K : Ideal R} (hJK : J ≤ K) (M : Type*) [AddCommGroup M] [Module R M] :
    AdicCompletion J M →ₗ[R] AdicCompletion K M :=
  lift K
    (fun n ↦ Submodule.factor (Submodule.smul_mono_left (Ideal.pow_right_mono hJK n)) ∘ₗ eval J M n)
    (fun {_ n} hle ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, coe_eval]
      rw [← transitionMap_comp_eval_apply J M hle x]
      obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ (x.val n); rw [← hy]; rfl)

/-- Composing `AdicCompletion.eval K M n` with `AdicCompletion.factor hJK M` equals reducing
`AdicCompletion.eval J M n` via `Submodule.factor`. -/
@[simp, grind =] theorem eval_factor {J K : Ideal R} (hJK : J ≤ K)
    (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) :
    eval K M n ∘ₗ factor hJK M =
      Submodule.factor (Submodule.smul_mono_left (Ideal.pow_right_mono hJK n)) ∘ₗ eval J M n := by
  rfl

/-- The level-`n` component of `AdicCompletion.factor hJK M x` is the quotient reduction of
`x.val n` via `Submodule.factor`. -/
@[simp, grind =] theorem val_factor_apply {J K : Ideal R} (hJK : J ≤ K)
    (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) (x : AdicCompletion J M) :
    (factor hJK M x).val n =
      Submodule.factor (Submodule.smul_mono_left (Ideal.pow_right_mono hJK n)) (x.val n) := by rfl

/-- `AdicCompletion.factor` maps `AdicCompletion.of J M m` to `AdicCompletion.of K M m`. -/
@[simp, grind =] theorem factor_of {J K : Ideal R} (hJK : J ≤ K)
    (M : Type*) [AddCommGroup M] [Module R M] (m : M) :
    factor hJK M (of J M m) = of K M m := by ext n; rfl

/-- Along a reflexive ideal inclusion `J ≤ J`, `AdicCompletion.factor` is the identity map. -/
@[simp, grind =] theorem factor_refl {J : Ideal R} (hJJ : J ≤ J)
    (M : Type*) [AddCommGroup M] [Module R M] :
    factor hJJ M = LinearMap.id :=
  LinearMap.ext fun x ↦ ext fun n ↦ by
    obtain ⟨m, hm⟩ := Submodule.mkQ_surjective _ (x.val n)
    rw [val_factor_apply, ← hm, Submodule.factor_mk, LinearMap.id_apply, hm]

/-- Change-of-ideal maps `AdicCompletion.factor` compose functorially along `J ≤ K ≤ L`. -/
theorem factor_comp {J K L : Ideal R} (hKL : K ≤ L) (hJK : J ≤ K)
    (M : Type*) [AddCommGroup M] [Module R M] :
    factor hKL M ∘ₗ factor hJK M = factor (hJK.trans hKL) M :=
  LinearMap.ext fun x ↦ ext fun n ↦ by
    obtain ⟨m, hm⟩ := Submodule.mkQ_surjective _ (x.val n); simp [← hm]

/-- Semilinearity of `AdicCompletion.factor` over `AdicCompletion.mapₐ (Algebra.ofId R R) hJK`. -/
@[simp, grind =] theorem factor_smul {J K : Ideal R} (hJK : J ≤ K)
    {M : Type*} [AddCommGroup M] [Module R M] (a : AdicCompletion J R) (x : AdicCompletion J M) :
    factor hJK M (a • x) = mapₐ (Algebra.ofId R R) hJK a • factor hJK M x := by
  ext n
  rw [val_factor_apply, smul_eval, val_smul_eq_evalₐ_smul, smul_eval, val_smul_eq_evalₐ_smul,
    evalₐ_mapₐ_ofId, val_factor_apply]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (evalₐ J n a)
  obtain ⟨m, hm⟩ := Submodule.mkQ_surjective _ (x.val n); rw [← hr, ← hm]; rfl

end Factor

section CoprimeSplitting

variable {R ι : Type*} [CommRing R] [Finite ι] {I : ι → Ideal R}

private theorem coprimeAlgEquivInv_aux (hI : Pairwise (IsCoprime on I)) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hle)).comp
        ((Ideal.quotientInfPowAlgEquivPiQuotient hI n).symm.toAlgHom.comp
          (AlgHom.pi fun i ↦
            (evalₐ (I i) n).comp (Pi.evalAlgHom R (fun j ↦ AdicCompletion (I j) R) i))) =
      (Ideal.quotientInfPowAlgEquivPiQuotient hI m).symm.toAlgHom.comp
        (AlgHom.pi fun i ↦
          (evalₐ (I i) m).comp (Pi.evalAlgHom R (fun j ↦ AdicCompletion (I j) R) i)) :=
  AlgHom.ext fun y ↦ by
    change Ideal.Quotient.factor (Ideal.pow_le_pow_right hle)
        ((Ideal.quotientInfPowAlgEquivPiQuotient hI n).symm fun i ↦ evalₐ (I i) n (y i)) =
      (Ideal.quotientInfPowAlgEquivPiQuotient hI m).symm fun i ↦ evalₐ (I i) m (y i)
    rw [Ideal.factor_quotientInfPowAlgEquivPiQuotient_symm hI hle]
    congr 1; funext i; exact factor_evalₐ hle (y i)

private noncomputable def coprimeAlgEquivInv (hI : Pairwise (IsCoprime on I)) :
    (∀ i, AdicCompletion (I i) R) →ₐ[R] AdicCompletion (⨅ i, I i) R :=
  liftAlgHom (⨅ i, I i)
    (fun n ↦ (Ideal.quotientInfPowAlgEquivPiQuotient hI n).symm.toAlgHom.comp
      (AlgHom.pi fun i ↦ (evalₐ (I i) n).comp (Pi.evalAlgHom R (fun j ↦ AdicCompletion (I j) R) i)))
    (coprimeAlgEquivInv_aux hI)

/-- **Chinese Remainder decomposition of ring adic completions.** For any finite family of pairwise
coprime ideals `I : ι → Ideal R`, completing `R` along `⨅ i, I i` is canonically isomorphic as an
`R`-algebra to `∀ i, AdicCompletion (I i) R`. -/
noncomputable def coprimeAlgEquiv (hI : Pairwise (IsCoprime on I)) :
    AdicCompletion (⨅ i, I i) R ≃ₐ[R] ∀ i, AdicCompletion (I i) R :=
  AlgEquiv.ofAlgHom (AlgHom.pi fun i ↦ mapₐ (Algebra.ofId R R) (iInf_le I i))
    (coprimeAlgEquivInv hI)
    (AlgHom.ext fun y ↦ funext fun i ↦ ext_evalₐ fun n ↦ by
      change evalₐ (I i) n (mapₐ (Algebra.ofId R R) (iInf_le I i) (coprimeAlgEquivInv hI y)) =
        evalₐ (I i) n (y i)
      have hl : evalₐ (⨅ j, I j) n (coprimeAlgEquivInv hI y) =
          (Ideal.quotientInfPowAlgEquivPiQuotient hI n).symm fun j ↦ evalₐ (I j) n (y j) :=
        evalₐ_liftAlgHom _ _ (coprimeAlgEquivInv_aux hI) n y
      rw [evalₐ_mapₐ_ofId, hl, ← Ideal.quotientInfPowAlgEquivPiQuotient_apply hI n _ i,
        AlgEquiv.apply_symm_apply])
    (AlgHom.ext fun x ↦ ext_evalₐ fun n ↦ by
      change evalₐ (⨅ i, I i) n
        (coprimeAlgEquivInv hI fun i ↦ mapₐ (Algebra.ofId R R) (iInf_le I i) x) =
        evalₐ (⨅ i, I i) n x
      have hl : evalₐ (⨅ i, I i) n
          (coprimeAlgEquivInv hI fun i ↦ mapₐ (Algebra.ofId R R) (iInf_le I i) x) =
          (Ideal.quotientInfPowAlgEquivPiQuotient hI n).symm
            fun i ↦ evalₐ (I i) n (mapₐ (Algebra.ofId R R) (iInf_le I i) x) :=
        evalₐ_liftAlgHom _ _ (coprimeAlgEquivInv_aux hI) n _
      rw [hl]
      apply (Ideal.quotientInfPowAlgEquivPiQuotient hI n).injective
      rw [AlgEquiv.apply_symm_apply]
      ext i; rw [evalₐ_mapₐ_ofId, Ideal.quotientInfPowAlgEquivPiQuotient_apply])

/-- Explicit characterization of `AdicCompletion.coprimeAlgEquiv` as the product of the
change-of-ideal algebra homomorphisms `AdicCompletion.mapₐ`. -/
theorem coprimeAlgEquiv_def (hI : Pairwise (IsCoprime on I)) :
    (coprimeAlgEquiv hI : AdicCompletion (⨅ i, I i) R →ₐ[R] ∀ i, AdicCompletion (I i) R) =
      AlgHom.pi fun i ↦ mapₐ (Algebra.ofId R R) (iInf_le I i) := by rfl

/-- The `i`-th coordinate of `AdicCompletion.coprimeAlgEquiv hI x` is
`AdicCompletion.mapₐ (Algebra.ofId R R) (iInf_le I i) x`. -/
@[simp, grind =] theorem coprimeAlgEquiv_apply (hI : Pairwise (IsCoprime on I))
    (x : AdicCompletion (⨅ i, I i) R) (i : ι) :
    coprimeAlgEquiv hI x i = mapₐ (Algebra.ofId R R) (iInf_le I i) x := by rfl

/-- Level-`n` evaluation of the `i`-th coordinate of `AdicCompletion.coprimeAlgEquiv hI x` equals
reducing `AdicCompletion.evalₐ (⨅ j, I j) n x` via `Ideal.Quotient.factor`. -/
@[grind =] theorem evalₐ_coprimeAlgEquiv_apply (hI : Pairwise (IsCoprime on I))
    (x : AdicCompletion (⨅ i, I i) R) (i : ι) (n : ℕ) :
    evalₐ (I i) n (coprimeAlgEquiv hI x i) =
      Ideal.Quotient.factor (Ideal.pow_right_mono (iInf_le I i) n) (evalₐ (⨅ j, I j) n x) :=
  evalₐ_mapₐ_ofId (iInf_le I i) n x

/-- `AdicCompletion.coprimeAlgEquiv` sends `AdicCompletion.of (⨅ i, I i) R r` to the tuple
`fun i ↦ AdicCompletion.of (I i) R r`. -/
@[simp, grind =] theorem coprimeAlgEquiv_of (hI : Pairwise (IsCoprime on I)) (r : R) :
    coprimeAlgEquiv hI (of (⨅ i, I i) R r) = fun i ↦ of (I i) R r :=
  funext fun i ↦ mapₐ_of (Algebra.ofId R R) (iInf_le I i) r

/-- Inverse-pair instance enabling semilinear equivalences over `(coprimeAlgEquiv hI).toRingHom`. -/
noncomputable instance instRingHomInvPairCoprimeAlgEquiv (hI : Pairwise (IsCoprime on I)) :
    RingHomInvPair (coprimeAlgEquiv hI).toRingHom (coprimeAlgEquiv hI).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (coprimeAlgEquiv hI).toRingEquiv

/-- Symmetric inverse-pair instance for `(coprimeAlgEquiv hI).symm.toRingHom`. -/
noncomputable instance instRingHomInvPairCoprimeAlgEquivSymm (hI : Pairwise (IsCoprime on I)) :
    RingHomInvPair (coprimeAlgEquiv hI).symm.toRingHom (coprimeAlgEquiv hI).toRingHom :=
  RingHomInvPair.of_ringEquiv_symm (coprimeAlgEquiv hI).toRingEquiv

private theorem coprimeLinearEquivInv_aux (hI : Pairwise (IsCoprime on I))
    (M : Type*) [AddCommGroup M] [Module R M] {m n : ℕ} (hle : m ≤ n) :
    transitionMap (⨅ i, I i) M hle ∘ₗ
        ((Submodule.quotientInfPowSMulTopLinearEquiv hI M n).symm.toLinearMap ∘ₗ
          LinearMap.pi fun i ↦ eval (I i) M n ∘ₗ LinearMap.proj i) =
      (Submodule.quotientInfPowSMulTopLinearEquiv hI M m).symm.toLinearMap ∘ₗ
        LinearMap.pi fun i ↦ eval (I i) M m ∘ₗ LinearMap.proj i :=
  LinearMap.ext fun y ↦ by
    change transitionMap (⨅ i, I i) M hle
        ((Submodule.quotientInfPowSMulTopLinearEquiv hI M n).symm fun i ↦ (y i).val n) =
      (Submodule.quotientInfPowSMulTopLinearEquiv hI M m).symm fun i ↦ (y i).val m
    rw [Submodule.transitionMap_quotientInfPowSMulTopLinearEquiv_symm hI M hle]
    congr 1; funext i; exact transitionMap_comp_eval_apply (I i) M hle (y i)

private noncomputable def coprimeLinearEquivInv (hI : Pairwise (IsCoprime on I))
    (M : Type*) [AddCommGroup M] [Module R M] :
    (∀ i, AdicCompletion (I i) M) →ₗ[R] AdicCompletion (⨅ i, I i) M :=
  lift (⨅ i, I i)
    (fun n ↦ (Submodule.quotientInfPowSMulTopLinearEquiv hI M n).symm.toLinearMap ∘ₗ
      LinearMap.pi fun i ↦ eval (I i) M n ∘ₗ LinearMap.proj i)
    (coprimeLinearEquivInv_aux hI M)

/-- **Chinese Remainder decomposition of module adic completions.** For any finite family of
pairwise coprime ideals `I : ι → Ideal R` and any `R`-module `M`, completing `M` along `⨅ i, I i`
is canonically isomorphic as an `R`-module to `∀ i, AdicCompletion (I i) M`. -/
noncomputable def coprimeLinearEquiv (hI : Pairwise (IsCoprime on I))
    (M : Type*) [AddCommGroup M] [Module R M] :
    AdicCompletion (⨅ i, I i) M ≃ₗ[R] ∀ i, AdicCompletion (I i) M :=
  LinearEquiv.ofLinearMap (LinearMap.pi fun i ↦ factor (iInf_le I i) M) (coprimeLinearEquivInv hI M)
    (LinearMap.ext fun y ↦ funext fun i ↦ ext fun n ↦ by
      change (factor (iInf_le I i) M (coprimeLinearEquivInv hI M y)).val n = (y i).val n
      rw [val_factor_apply]
      change Submodule.factor _
        ((Submodule.quotientInfPowSMulTopLinearEquiv hI M n).symm fun j ↦ (y j).val n) = (y i).val n
      rw [← Submodule.quotientInfPowSMulTopLinearEquiv_apply hI M n _ i,
        LinearEquiv.apply_symm_apply])
    (LinearMap.ext fun x ↦ ext fun n ↦ by
      change ((Submodule.quotientInfPowSMulTopLinearEquiv hI M n).symm
        fun i ↦ (factor (iInf_le I i) M x).val n) = x.val n
      apply (Submodule.quotientInfPowSMulTopLinearEquiv hI M n).injective
      rw [LinearEquiv.apply_symm_apply]
      ext i; rw [val_factor_apply, Submodule.quotientInfPowSMulTopLinearEquiv_apply])

/-- Explicit characterization of `AdicCompletion.coprimeLinearEquiv` as the product of the
change-of-ideal maps `AdicCompletion.factor`. -/
theorem coprimeLinearEquiv_def (hI : Pairwise (IsCoprime on I))
    (M : Type*) [AddCommGroup M] [Module R M] :
    (coprimeLinearEquiv hI M).toLinearMap = LinearMap.pi fun i ↦ factor (iInf_le I i) M := by rfl

/-- The `i`-th coordinate of `AdicCompletion.coprimeLinearEquiv hI M x` is
`AdicCompletion.factor (iInf_le I i) M x`. -/
@[simp, grind =] theorem coprimeLinearEquiv_apply (hI : Pairwise (IsCoprime on I))
    (M : Type*) [AddCommGroup M] [Module R M] (x : AdicCompletion (⨅ i, I i) M) (i : ι) :
    coprimeLinearEquiv hI M x i = factor (iInf_le I i) M x := by rfl

/-- Level-`n` evaluation of the `i`-th coordinate of `AdicCompletion.coprimeLinearEquiv hI M x`
equals reducing `AdicCompletion.eval (⨅ j, I j) M n x` via `Submodule.factor`. -/
@[grind =] theorem eval_coprimeLinearEquiv_apply (hI : Pairwise (IsCoprime on I))
    (M : Type*) [AddCommGroup M] [Module R M] (x : AdicCompletion (⨅ i, I i) M) (i : ι) (n : ℕ) :
    eval (I i) M n (coprimeLinearEquiv hI M x i) =
      Submodule.factor (Submodule.smul_mono_left (Ideal.pow_right_mono (iInf_le I i) n))
        (eval (⨅ j, I j) M n x) := by rfl

/-- `AdicCompletion.coprimeLinearEquiv` sends `AdicCompletion.of (⨅ i, I i) M m` to the tuple
`fun i ↦ AdicCompletion.of (I i) M m`. -/
@[simp, grind =] theorem coprimeLinearEquiv_of (hI : Pairwise (IsCoprime on I))
    (M : Type*) [AddCommGroup M] [Module R M] (m : M) :
    coprimeLinearEquiv hI M (of (⨅ i, I i) M m) = fun i ↦ of (I i) M m := by funext i; simp

/-- Semilinearity of `AdicCompletion.coprimeLinearEquiv` over `AdicCompletion.coprimeAlgEquiv`. -/
@[simp, grind =] theorem coprimeLinearEquiv_smul (hI : Pairwise (IsCoprime on I))
    (M : Type*) [AddCommGroup M] [Module R M]
    (a : AdicCompletion (⨅ i, I i) R) (x : AdicCompletion (⨅ i, I i) M) :
    coprimeLinearEquiv hI M (a • x) = coprimeAlgEquiv hI a • coprimeLinearEquiv hI M x :=
  funext fun i ↦ factor_smul (iInf_le I i) a x

/-- Bundled semilinear Chinese Remainder decomposition of `AdicCompletion (⨅ i, I i) M` over
`(AdicCompletion.coprimeAlgEquiv hI).toRingHom`. -/
noncomputable def coprimeSemilinearEquiv (hI : Pairwise (IsCoprime on I))
    (M : Type*) [AddCommGroup M] [Module R M] :
    AdicCompletion (⨅ i, I i) M ≃ₛₗ[(coprimeAlgEquiv hI).toRingHom]
      ∀ i, AdicCompletion (I i) M where
  toAddEquiv := (coprimeLinearEquiv hI M).toAddEquiv
  map_smul' := coprimeLinearEquiv_smul hI M

/-- The underlying additive equivalence of `AdicCompletion.coprimeSemilinearEquiv` agrees with that
of `AdicCompletion.coprimeLinearEquiv`. -/
theorem coprimeSemilinearEquiv_def (hI : Pairwise (IsCoprime on I))
    (M : Type*) [AddCommGroup M] [Module R M] :
    (coprimeSemilinearEquiv hI M).toAddEquiv = (coprimeLinearEquiv hI M).toAddEquiv := by rfl

/-- The `i`-th coordinate of `AdicCompletion.coprimeSemilinearEquiv hI M x` is
`AdicCompletion.factor (iInf_le I i) M x`. -/
@[simp, grind =] theorem coprimeSemilinearEquiv_apply (hI : Pairwise (IsCoprime on I))
    (M : Type*) [AddCommGroup M] [Module R M] (x : AdicCompletion (⨅ i, I i) M) (i : ι) :
    coprimeSemilinearEquiv hI M x i = factor (iInf_le I i) M x := by rfl

/-- The inverse of `AdicCompletion.coprimeSemilinearEquiv` agrees pointwise with the inverse of
`AdicCompletion.coprimeLinearEquiv`. -/
@[simp, grind =] theorem coprimeSemilinearEquiv_symm_apply (hI : Pairwise (IsCoprime on I))
    (M : Type*) [AddCommGroup M] [Module R M] (y : ∀ i, AdicCompletion (I i) M) :
    (coprimeSemilinearEquiv hI M).symm y = (coprimeLinearEquiv hI M).symm y := by rfl

end CoprimeSplitting

section BinaryCoprimeSplitting

variable {R : Type*} [CommRing R] {I J : Ideal R}

private theorem bijective_prod_mapₐ (hIJ : IsCoprime I J) :
    Function.Bijective (AlgHom.prod (mapₐ (Algebra.ofId R R) (inf_le_left : I ⊓ J ≤ I))
      (mapₐ (Algebra.ofId R R) (inf_le_right : I ⊓ J ≤ J))) := by
  let fam : Bool → Ideal R := fun b ↦ bif b then I else J
  have hfam : Pairwise (IsCoprime on fam) := fun a b hab ↦ by
    cases a <;> cases b
    · exact absurd rfl hab
    · exact hIJ.symm
    · exact hIJ
    · exact absurd rfl hab
  have hinf : (⨅ b, fam b) = I ⊓ J := iInf_bool_eq (f := fam)
  let e₂ : (∀ b, AdicCompletion (fam b) R) ≃ₐ[R] AdicCompletion I R × AdicCompletion J R :=
    { toFun := fun f ↦ (f true, f false)
      invFun := fun p b ↦ match b with | true => p.1 | false => p.2
      left_inv := fun f ↦ funext fun b ↦ by cases b <;> rfl
      right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hcomp : ⇑(AlgHom.prod (mapₐ (Algebra.ofId R R) (inf_le_left : I ⊓ J ≤ I))
      (mapₐ (Algebra.ofId R R) (inf_le_right : I ⊓ J ≤ J))) =
        ⇑((congrIdeal hinf.symm).trans ((coprimeAlgEquiv hfam).trans e₂)) :=
    funext fun x ↦ Prod.ext (mapₐ_ofId_comp (iInf_le fam true) hinf.ge x).symm
      (mapₐ_ofId_comp (iInf_le fam false) hinf.ge x).symm
  rw [hcomp]; exact ((congrIdeal hinf.symm).trans ((coprimeAlgEquiv hfam).trans e₂)).bijective

/-- Binary Chinese Remainder decomposition of ring adic completions: for coprime ideals `I` and `J`
of `R`, `AdicCompletion (I ⊓ J) R ≃ₐ[R] AdicCompletion I R × AdicCompletion J R`. -/
noncomputable def infAlgEquivProd (hIJ : IsCoprime I J) :
    AdicCompletion (I ⊓ J) R ≃ₐ[R] AdicCompletion I R × AdicCompletion J R :=
  AlgEquiv.ofBijective (AlgHom.prod (mapₐ (Algebra.ofId R R) (inf_le_left : I ⊓ J ≤ I))
    (mapₐ (Algebra.ofId R R) (inf_le_right : I ⊓ J ≤ J))) (bijective_prod_mapₐ hIJ)

/-- Explicit characterization of `AdicCompletion.infAlgEquivProd` as the product of the two
change-of-ideal algebra homomorphisms `AdicCompletion.mapₐ`. -/
theorem infAlgEquivProd_def (hIJ : IsCoprime I J) :
    (infAlgEquivProd hIJ : AdicCompletion (I ⊓ J) R →ₐ[R] AdicCompletion I R × AdicCompletion J R) =
      AlgHom.prod (mapₐ (Algebra.ofId R R) (inf_le_left : I ⊓ J ≤ I))
        (mapₐ (Algebra.ofId R R) (inf_le_right : I ⊓ J ≤ J)) := by rfl

/-- The first component of `AdicCompletion.infAlgEquivProd hIJ x` is
`AdicCompletion.mapₐ (Algebra.ofId R R) inf_le_left x`. -/
@[simp, grind =] theorem infAlgEquivProd_fst (hIJ : IsCoprime I J) (x : AdicCompletion (I ⊓ J) R) :
    (infAlgEquivProd hIJ x).1 = mapₐ (Algebra.ofId R R) inf_le_left x := by rfl

/-- The second component of `AdicCompletion.infAlgEquivProd hIJ x` is
`AdicCompletion.mapₐ (Algebra.ofId R R) inf_le_right x`. -/
@[simp, grind =] theorem infAlgEquivProd_snd (hIJ : IsCoprime I J) (x : AdicCompletion (I ⊓ J) R) :
    (infAlgEquivProd hIJ x).2 = mapₐ (Algebra.ofId R R) inf_le_right x := by rfl

/-- `AdicCompletion.infAlgEquivProd` sends `AdicCompletion.of (I ⊓ J) R r` to
`(AdicCompletion.of I R r, AdicCompletion.of J R r)`. -/
@[simp, grind =] theorem infAlgEquivProd_of (hIJ : IsCoprime I J) (r : R) :
    infAlgEquivProd hIJ (of (I ⊓ J) R r) = (of I R r, of J R r) :=
  Prod.ext (mapₐ_of (Algebra.ofId R R) inf_le_left r) (mapₐ_of (Algebra.ofId R R) inf_le_right r)

end BinaryCoprimeSplitting

/-! ### Completion at a maximal ideal via localization -/

section LocalizationMaximal

section GeneralLocalization

variable {R : Type*} [CommRing R] (𝔪 : Ideal R) [𝔪.IsMaximal]
  (Rₘ : Type*) [CommRing Rₘ] [Algebra R Rₘ] [IsLocalization.AtPrime Rₘ 𝔪] [IsLocalRing Rₘ]

private theorem quotientMap_eq_equivQuotMaximalIdealPow (n : ℕ) :
    Ideal.quotientMap (IsLocalRing.maximalIdeal Rₘ ^ n) (Algebra.ofId R Rₘ).toRingHom
        ((Ideal.pow_right_mono (IsLocalization.AtPrime.under_maximalIdeal Rₘ 𝔪 ‹_›).ge n).trans
          (Ideal.le_comap_pow _ n)) =
      (IsLocalization.AtPrime.equivQuotMaximalIdealPow 𝔪 Rₘ n).toRingHom :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ rfl)

private theorem bijective_mapₐ_localizationAtMaximal :
    Function.Bijective
      (mapₐ (Algebra.ofId R Rₘ) (IsLocalization.AtPrime.under_maximalIdeal Rₘ 𝔪 ‹_›).ge) :=
  mapₐ_bijective (Algebra.ofId R Rₘ)
    (IsLocalization.AtPrime.under_maximalIdeal Rₘ 𝔪 ‹_›).ge fun n ↦ by
      rw [quotientMap_eq_equivQuotMaximalIdealPow 𝔪 Rₘ n]
      exact (IsLocalization.AtPrime.equivQuotMaximalIdealPow 𝔪 Rₘ n).bijective

/-- **Completion at a maximal ideal via localization.** For a maximal ideal `𝔪` of a commutative
ring `R` and any localization `Rₘ` of `R` at `𝔪`, the functorial completion map induced by
`R →ₐ[R] Rₘ` is an `R`-algebra isomorphism
`AdicCompletion 𝔪 R ≃ₐ[R] AdicCompletion (IsLocalRing.maximalIdeal Rₘ) Rₘ`. -/
noncomputable def localizationAtMaximalAlgEquiv :
    AdicCompletion 𝔪 R ≃ₐ[R] AdicCompletion (IsLocalRing.maximalIdeal Rₘ) Rₘ :=
  AlgEquiv.ofBijective
    (mapₐ (Algebra.ofId R Rₘ) (IsLocalization.AtPrime.under_maximalIdeal Rₘ 𝔪 ‹_›).ge)
    (bijective_mapₐ_localizationAtMaximal 𝔪 Rₘ)

/-- Underlying `R`-algebra homomorphism of `AdicCompletion.localizationAtMaximalAlgEquiv`. -/
@[simp, grind =] theorem toAlgHom_localizationAtMaximalAlgEquiv :
    (localizationAtMaximalAlgEquiv 𝔪 Rₘ :
        AdicCompletion 𝔪 R →ₐ[R] AdicCompletion (IsLocalRing.maximalIdeal Rₘ) Rₘ) =
      mapₐ (Algebra.ofId R Rₘ) (IsLocalization.AtPrime.under_maximalIdeal Rₘ 𝔪 ‹_›).ge := by rfl

/-- Level-`n` evaluation of `AdicCompletion.localizationAtMaximalAlgEquiv` agrees with
`IsLocalization.AtPrime.equivQuotMaximalIdealPow` applied to `AdicCompletion.evalₐ 𝔪 n x`. -/
@[simp, grind =] theorem evalₐ_localizationAtMaximalAlgEquiv (n : ℕ) (x : AdicCompletion 𝔪 R) :
    evalₐ (IsLocalRing.maximalIdeal Rₘ) n (localizationAtMaximalAlgEquiv 𝔪 Rₘ x) =
      IsLocalization.AtPrime.equivQuotMaximalIdealPow 𝔪 Rₘ n (evalₐ 𝔪 n x) := by
  refine (evalₐ_mapₐ (Algebra.ofId R Rₘ)
    (IsLocalization.AtPrime.under_maximalIdeal Rₘ 𝔪 ‹_›).ge n x).trans ?_
  rw [quotientMap_eq_equivQuotMaximalIdealPow 𝔪 Rₘ n]; rfl

/-- `AdicCompletion.localizationAtMaximalAlgEquiv` sends `AdicCompletion.of 𝔪 R r` to
`AdicCompletion.of (IsLocalRing.maximalIdeal Rₘ) Rₘ (algebraMap R Rₘ r)`. -/
@[simp, grind =] theorem localizationAtMaximalAlgEquiv_of (r : R) :
    localizationAtMaximalAlgEquiv 𝔪 Rₘ (of 𝔪 R r) =
      of (IsLocalRing.maximalIdeal Rₘ) Rₘ (algebraMap R Rₘ r) :=
  mapₐ_of (Algebra.ofId R Rₘ) (IsLocalization.AtPrime.under_maximalIdeal Rₘ 𝔪 ‹_›).ge r

/-- The inverse of `AdicCompletion.localizationAtMaximalAlgEquiv` sends
`AdicCompletion.of (IsLocalRing.maximalIdeal Rₘ) Rₘ (algebraMap R Rₘ r)` to
`AdicCompletion.of 𝔪 R r`. -/
@[simp, grind =] theorem localizationAtMaximalAlgEquiv_symm_of_algebraMap (r : R) :
    (localizationAtMaximalAlgEquiv 𝔪 Rₘ).symm
        (of (IsLocalRing.maximalIdeal Rₘ) Rₘ (algebraMap R Rₘ r)) = of 𝔪 R r :=
  (localizationAtMaximalAlgEquiv 𝔪 Rₘ).symm_apply_eq.mpr
    (localizationAtMaximalAlgEquiv_of 𝔪 Rₘ r).symm

end GeneralLocalization

section CanonicalLocalization

variable {R : Type*} [CommRing R] (𝔪 : Ideal R) [𝔪.IsMaximal]

/-- Canonical `R`-algebra isomorphism between the completion of `R` at a maximal ideal `𝔪` and the
completion of `Localization.AtPrime 𝔪` at its unique maximal ideal. -/
noncomputable def localizationAtPrimeAlgEquiv :
    AdicCompletion 𝔪 R ≃ₐ[R]
      AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪))
        (Localization.AtPrime 𝔪) :=
  localizationAtMaximalAlgEquiv 𝔪 (Localization.AtPrime 𝔪)

/-- Explicit definition of `AdicCompletion.localizationAtPrimeAlgEquiv` as
`AdicCompletion.localizationAtMaximalAlgEquiv` at `Localization.AtPrime 𝔪`. -/
theorem localizationAtPrimeAlgEquiv_def :
    localizationAtPrimeAlgEquiv 𝔪 = localizationAtMaximalAlgEquiv 𝔪 (Localization.AtPrime 𝔪) := by
  rfl

/-- Underlying `R`-algebra homomorphism of `AdicCompletion.localizationAtPrimeAlgEquiv`. -/
@[simp, grind =] theorem toAlgHom_localizationAtPrimeAlgEquiv :
    (localizationAtPrimeAlgEquiv 𝔪 : AdicCompletion 𝔪 R →ₐ[R]
        AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪))
          (Localization.AtPrime 𝔪)) =
      mapₐ (Algebra.ofId R (Localization.AtPrime 𝔪))
        (Localization.AtPrime.under_maximalIdeal (I := 𝔪)).ge := by rfl

/-- Level-`n` evaluation of `AdicCompletion.localizationAtPrimeAlgEquiv` agrees with
`IsLocalization.AtPrime.equivQuotMaximalIdealPow` applied to `AdicCompletion.evalₐ 𝔪 n x`. -/
@[simp, grind =] theorem evalₐ_localizationAtPrimeAlgEquiv (n : ℕ) (x : AdicCompletion 𝔪 R) :
    evalₐ (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)) n (localizationAtPrimeAlgEquiv 𝔪 x) =
      IsLocalization.AtPrime.equivQuotMaximalIdealPow 𝔪 (Localization.AtPrime 𝔪) n (evalₐ 𝔪 n x) :=
  evalₐ_localizationAtMaximalAlgEquiv 𝔪 (Localization.AtPrime 𝔪) n x

/-- `AdicCompletion.localizationAtPrimeAlgEquiv` sends `AdicCompletion.of 𝔪 R r` to the completion
of `algebraMap R (Localization.AtPrime 𝔪) r`. -/
@[simp, grind =] theorem localizationAtPrimeAlgEquiv_of (r : R) :
    localizationAtPrimeAlgEquiv 𝔪 (of 𝔪 R r) =
      of (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)) (Localization.AtPrime 𝔪)
        (algebraMap R (Localization.AtPrime 𝔪) r) :=
  localizationAtMaximalAlgEquiv_of 𝔪 (Localization.AtPrime 𝔪) r

/-- The inverse of `AdicCompletion.localizationAtPrimeAlgEquiv` sends the completion of
`algebraMap R (Localization.AtPrime 𝔪) r` to `AdicCompletion.of 𝔪 R r`. -/
@[simp, grind =] theorem localizationAtPrimeAlgEquiv_symm_of_algebraMap (r : R) :
    (localizationAtPrimeAlgEquiv 𝔪).symm
        (of (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)) (Localization.AtPrime 𝔪)
          (algebraMap R (Localization.AtPrime 𝔪) r)) = of 𝔪 R r :=
  localizationAtMaximalAlgEquiv_symm_of_algebraMap 𝔪 (Localization.AtPrime 𝔪) r

end CanonicalLocalization

end LocalizationMaximal

end AdicCompletion

/-! ### Semilocal Jacobson-radical completion decomposition and arithmetic witnesses -/

namespace Ring

/-- Over any commutative ring `R`, `Ring.jacobson R = ⨅ m : MaximalSpectrum R, m.asIdeal`. -/
theorem jacobson_eq_iInf_maximalSpectrum (R : Type*) [CommRing R] :
    Ring.jacobson R = ⨅ m : MaximalSpectrum R, m.asIdeal := by
  rw [Ring.jacobson_eq_sInf_isMaximal, ← MaximalSpectrum.range_asIdeal, sInf_range]

end Ring

namespace MaximalSpectrum

/-- Distinct points of `MaximalSpectrum R` have coprime underlying maximal ideals. -/
theorem pairwise_isCoprime (R : Type*) [CommSemiring R] :
    Pairwise (IsCoprime on fun m : MaximalSpectrum R ↦ m.asIdeal) :=
  fun _ _ hne ↦ MaximalSpectrum.isCoprime_of_ne hne

end MaximalSpectrum

namespace AdicCompletion

section SemilocalJacobson

variable (R : Type*) [CommRing R] [Finite (MaximalSpectrum R)]

/-- **Semilocal Jacobson-radical completion decomposition.** For any semilocal commutative ring `R`
(`[Finite (MaximalSpectrum R)]`), completing `R` along `Ring.jacobson R` decomposes canonically as
`∀ m : MaximalSpectrum R, AdicCompletion m.asIdeal R`. -/
noncomputable def semilocalJacobsonAlgEquiv :
    AdicCompletion (Ring.jacobson R) R ≃ₐ[R] ∀ m : MaximalSpectrum R, AdicCompletion m.asIdeal R :=
  (congrIdeal (Ring.jacobson_eq_iInf_maximalSpectrum R)).trans
    (coprimeAlgEquiv (MaximalSpectrum.pairwise_isCoprime R))

/-- The `m`-th coordinate of `AdicCompletion.semilocalJacobsonAlgEquiv R x` is the change-of-ideal
map `AdicCompletion.mapₐ` from `Ring.jacobson R` to `m.asIdeal`. -/
@[simp, grind =] theorem semilocalJacobsonAlgEquiv_apply (x : AdicCompletion (Ring.jacobson R) R)
    (m : MaximalSpectrum R) :
    semilocalJacobsonAlgEquiv R x m =
      mapₐ (Algebra.ofId R R) (Ring.jacobson_le_of_isMaximal m.asIdeal) x :=
  mapₐ_ofId_comp (iInf_le _ m) (Ring.jacobson_eq_iInf_maximalSpectrum R).le x

/-- `AdicCompletion.semilocalJacobsonAlgEquiv` sends `AdicCompletion.of (Ring.jacobson R) R r` to
`fun m ↦ AdicCompletion.of m.asIdeal R r`. -/
@[simp, grind =] theorem semilocalJacobsonAlgEquiv_of (r : R) :
    semilocalJacobsonAlgEquiv R (of (Ring.jacobson R) R r) =
      fun m : MaximalSpectrum R ↦ of m.asIdeal R r :=
  funext fun m ↦ (semilocalJacobsonAlgEquiv_apply R _ m).trans
    (mapₐ_of (Algebra.ofId R R) (Ring.jacobson_le_of_isMaximal m.asIdeal) r)

/-- **Semilocal Jacobson-radical completion decomposition into completed local stalks.** -/
noncomputable def semilocalJacobsonStalkAlgEquiv :
    AdicCompletion (Ring.jacobson R) R ≃ₐ[R]
      ∀ m : MaximalSpectrum R,
        AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime m.asIdeal))
          (Localization.AtPrime m.asIdeal) :=
  (semilocalJacobsonAlgEquiv R).trans
    (AlgEquiv.piCongrRight fun m ↦ localizationAtPrimeAlgEquiv m.asIdeal)

/-- Explicit definition of `AdicCompletion.semilocalJacobsonStalkAlgEquiv` via
`AdicCompletion.semilocalJacobsonAlgEquiv` and `AdicCompletion.localizationAtPrimeAlgEquiv`. -/
theorem semilocalJacobsonStalkAlgEquiv_def :
    semilocalJacobsonStalkAlgEquiv R =
      (semilocalJacobsonAlgEquiv R).trans
        (AlgEquiv.piCongrRight fun m ↦ localizationAtPrimeAlgEquiv m.asIdeal) := by rfl

/-- The `m`-th coordinate of `AdicCompletion.semilocalJacobsonStalkAlgEquiv R x` applies
`AdicCompletion.localizationAtPrimeAlgEquiv` to the `m`-th factor of `x`. -/
@[simp, grind =] theorem semilocalJacobsonStalkAlgEquiv_apply
    (x : AdicCompletion (Ring.jacobson R) R) (m : MaximalSpectrum R) :
    semilocalJacobsonStalkAlgEquiv R x m =
      localizationAtPrimeAlgEquiv m.asIdeal
        (mapₐ (Algebra.ofId R R) (Ring.jacobson_le_of_isMaximal m.asIdeal) x) := by
  change localizationAtPrimeAlgEquiv m.asIdeal (semilocalJacobsonAlgEquiv R x m) = _
  rw [semilocalJacobsonAlgEquiv_apply]

/-- `AdicCompletion.semilocalJacobsonStalkAlgEquiv` sends
`AdicCompletion.of (Ring.jacobson R) R r` to the tuple of localized completions of `r`. -/
@[simp, grind =] theorem semilocalJacobsonStalkAlgEquiv_of (r : R) :
    semilocalJacobsonStalkAlgEquiv R (of (Ring.jacobson R) R r) =
      fun m : MaximalSpectrum R ↦
        of (IsLocalRing.maximalIdeal (Localization.AtPrime m.asIdeal))
          (Localization.AtPrime m.asIdeal) (algebraMap R (Localization.AtPrime m.asIdeal) r) := by
  funext m
  change localizationAtPrimeAlgEquiv m.asIdeal
    (semilocalJacobsonAlgEquiv R (of (Ring.jacobson R) R r) m) = _
  rw [congrFun (semilocalJacobsonAlgEquiv_of R r) m, localizationAtPrimeAlgEquiv_of]

end SemilocalJacobson

/-! ### Arithmetic witnesses over `ℤ`: distinct prime products and `(6) = (2) ⊓ (3)` -/

section ArithmeticWitnesses

private theorem isCoprime_span_int_prime_of_ne {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) : IsCoprime (Ideal.span {(p : ℤ)}) (Ideal.span {(q : ℤ)}) := by
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    (Nat.prime_iff_prime_int.mp Fact.out).isMaximal_span_singleton
  have : (Ideal.span {(q : ℤ)}).IsMaximal :=
    (Nat.prime_iff_prime_int.mp Fact.out).isMaximal_span_singleton
  refine Ideal.isCoprime_of_isMaximal fun h ↦ hpq ?_
  have hdvd : (q : ℤ) ∣ (p : ℤ) :=
    Ideal.mem_span_singleton.mp (h ▸ Ideal.mem_span_singleton_self _)
  exact ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp (Int.ofNat_dvd.mp hdvd)).symm

private theorem span_int_mul_prime_eq_inf {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    Ideal.span {((p : ℤ) * (q : ℤ))} = Ideal.span {(p : ℤ)} ⊓ Ideal.span {(q : ℤ)} := by
  rw [← Ideal.mul_eq_inf_of_isCoprime (isCoprime_span_int_prime_of_ne hpq),
    Ideal.span_singleton_mul_span_singleton]

/-- For any prime `p : ℕ`, `AdicCompletion (Ideal.span {(p : ℤ)}) ℤ` is a nontrivial local ring. -/
scoped instance instIsLocalRingIntSpanNatPrime (p : ℕ) [Fact p.Prime] :
    IsLocalRing (AdicCompletion (Ideal.span {(p : ℤ)}) ℤ) := by
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    (Nat.prime_iff_prime_int.mp Fact.out).isMaximal_span_singleton
  have hfg := Submodule.fg_span_singleton (R := ℤ) (p : ℤ)
  have := isMaximal_map_of_le (Ideal.span {(p : ℤ)}) (Ideal.span {(p : ℤ)}) le_rfl hfg
  have := isAdicComplete_self (Ideal.span {(p : ℤ)}) hfg
  exact isLocalRing_of_isAdicComplete_maximal ((Ideal.span {(p : ℤ)}).map (algebraMap ℤ _))

/-- For any prime `p : ℕ`, `AdicCompletion (Ideal.span {(p : ℤ)}) ℤ` is complete with respect to
its maximal ideal. -/
theorem isAdicComplete_maximalIdeal_int_span_prime (p : ℕ) [Fact p.Prime] :
    IsAdicComplete (IsLocalRing.maximalIdeal (AdicCompletion (Ideal.span {(p : ℤ)}) ℤ))
      (AdicCompletion (Ideal.span {(p : ℤ)}) ℤ) := by
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    (Nat.prime_iff_prime_int.mp Fact.out).isMaximal_span_singleton
  have hfg := Submodule.fg_span_singleton (R := ℤ) (p : ℤ)
  rw [(IsLocalRing.eq_maximalIdeal (isMaximal_map_of_le _ _ le_rfl hfg)).symm]
  exact isAdicComplete_self _ hfg

section DistinctPrimes

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

/-- Explicit `ℤ`-algebra Chinese Remainder isomorphism splitting the `(p * q)`-adic completion of
`ℤ` for distinct primes `p ≠ q` as the product of the `(p)`-adic and `(q)`-adic completions. -/
noncomputable def intSpanMulPrimeAlgEquiv (hpq : p ≠ q) :
    AdicCompletion (Ideal.span {((p : ℤ) * (q : ℤ))}) ℤ ≃ₐ[ℤ]
      AdicCompletion (Ideal.span {(p : ℤ)}) ℤ × AdicCompletion (Ideal.span {(q : ℤ)}) ℤ :=
  (congrIdeal (span_int_mul_prime_eq_inf hpq)).trans
    (infAlgEquivProd (isCoprime_span_int_prime_of_ne hpq))

/-- Explicit formula for `AdicCompletion.intSpanMulPrimeAlgEquiv` as the pair of change-of-ideal
maps from `(p * q)` to `(p)` and `(q)`. -/
theorem intSpanMulPrimeAlgEquiv_def (hpq : p ≠ q)
    (x : AdicCompletion (Ideal.span {((p : ℤ) * (q : ℤ))}) ℤ) :
    intSpanMulPrimeAlgEquiv hpq x =
      (mapₐ (Algebra.ofId ℤ ℤ)
        (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right (p : ℤ) (q : ℤ))) x,
       mapₐ (Algebra.ofId ℤ ℤ)
        (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left (q : ℤ) (p : ℤ))) x) :=
  Prod.ext (mapₐ_ofId_comp inf_le_left (span_int_mul_prime_eq_inf hpq).le x)
    (mapₐ_ofId_comp inf_le_right (span_int_mul_prime_eq_inf hpq).le x)

/-- The first component of `AdicCompletion.intSpanMulPrimeAlgEquiv hpq x` is the change-of-ideal
map from `(p * q)` to `(p)`. -/
@[simp, grind =] theorem intSpanMulPrimeAlgEquiv_fst (hpq : p ≠ q)
    (x : AdicCompletion (Ideal.span {((p : ℤ) * (q : ℤ))}) ℤ) :
    (intSpanMulPrimeAlgEquiv hpq x).1 =
      mapₐ (Algebra.ofId ℤ ℤ)
        (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right (p : ℤ) (q : ℤ))) x :=
  congrArg Prod.fst (intSpanMulPrimeAlgEquiv_def hpq x)

/-- The second component of `AdicCompletion.intSpanMulPrimeAlgEquiv hpq x` is the change-of-ideal
map from `(p * q)` to `(q)`. -/
@[simp, grind =] theorem intSpanMulPrimeAlgEquiv_snd (hpq : p ≠ q)
    (x : AdicCompletion (Ideal.span {((p : ℤ) * (q : ℤ))}) ℤ) :
    (intSpanMulPrimeAlgEquiv hpq x).2 =
      mapₐ (Algebra.ofId ℤ ℤ)
        (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left (q : ℤ) (p : ℤ))) x :=
  congrArg Prod.snd (intSpanMulPrimeAlgEquiv_def hpq x)

/-- `AdicCompletion.intSpanMulPrimeAlgEquiv` sends
`AdicCompletion.of (Ideal.span {((p : ℤ) * (q : ℤ))}) ℤ z` to the pair of completions of `z` at
`(p)` and `(q)`. -/
@[simp, grind =] theorem intSpanMulPrimeAlgEquiv_of (hpq : p ≠ q) (z : ℤ) :
    intSpanMulPrimeAlgEquiv hpq (of (Ideal.span {((p : ℤ) * (q : ℤ))}) ℤ z) =
      (of (Ideal.span {(p : ℤ)}) ℤ z, of (Ideal.span {(q : ℤ)}) ℤ z) :=
  Prod.ext ((intSpanMulPrimeAlgEquiv_fst hpq _).trans (mapₐ_of (Algebra.ofId ℤ ℤ) _ z))
    ((intSpanMulPrimeAlgEquiv_snd hpq _).trans (mapₐ_of (Algebra.ofId ℤ ℤ) _ z))

/-- For distinct primes `p ≠ q`, the `(p * q)`-adic completion of `ℤ` is nontrivial. -/
theorem nontrivial_int_span_mul_prime (hpq : p ≠ q) :
    Nontrivial (AdicCompletion (Ideal.span {((p : ℤ) * (q : ℤ))}) ℤ) :=
  ((RingHom.fst _ _).comp (intSpanMulPrimeAlgEquiv hpq).toRingHom).domain_nontrivial

/-- For distinct primes `p ≠ q`, the `(p * q)`-adic completion of `ℤ` is NOT a local ring. -/
theorem not_isLocalRing_int_span_mul_prime (hpq : p ≠ q) :
    ¬ IsLocalRing (AdicCompletion (Ideal.span {((p : ℤ) * (q : ℤ))}) ℤ) := fun hloc ↦
  IsLocalRing.not_isLocalRing_of_prod_of_nontrivial
    (AdicCompletion (Ideal.span {(p : ℤ)}) ℤ) (AdicCompletion (Ideal.span {(q : ℤ)}) ℤ)
    (@RingEquiv.isLocalRing _ _ _ hloc _ (intSpanMulPrimeAlgEquiv hpq).toRingEquiv)

end DistinctPrimes

private theorem span_six_eq :
    Ideal.span {(6 : ℤ)} = Ideal.span {((2 : ℕ) : ℤ) * ((3 : ℕ) : ℤ)} := by norm_num

/-- Concrete ring isomorphism `AdicCompletion (Ideal.span {(6 : ℤ)}) ℤ ≃+*
AdicCompletion (Ideal.span {(2 : ℤ)}) ℤ × AdicCompletion (Ideal.span {(3 : ℤ)}) ℤ`. -/
noncomputable def intSpanSixRingEquiv :
    AdicCompletion (Ideal.span {(6 : ℤ)}) ℤ ≃+*
      AdicCompletion (Ideal.span {(2 : ℤ)}) ℤ × AdicCompletion (Ideal.span {(3 : ℤ)}) ℤ :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  ((congrIdeal span_six_eq).trans
    (intSpanMulPrimeAlgEquiv (p := 2) (q := 3) (by decide))).toRingEquiv

/-- Explicit formula for `AdicCompletion.intSpanSixRingEquiv` as the pair of change-of-ideal maps
from `(6)` to `(2)` and `(3)`. -/
theorem intSpanSixRingEquiv_def (x : AdicCompletion (Ideal.span {(6 : ℤ)}) ℤ) :
    intSpanSixRingEquiv x =
      (mapₐ (Algebra.ofId ℤ ℤ) (Ideal.span_singleton_le_span_singleton.mpr ⟨3, by norm_num⟩) x,
       mapₐ (Algebra.ofId ℤ ℤ)
        (Ideal.span_singleton_le_span_singleton.mpr ⟨2, by norm_num⟩) x) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact Prod.ext
    ((intSpanMulPrimeAlgEquiv_fst (p := 2) (q := 3) (by decide) (congrIdeal span_six_eq x)).trans
      (mapₐ_ofId_comp _ span_six_eq.le x))
    ((intSpanMulPrimeAlgEquiv_snd (p := 2) (q := 3) (by decide) (congrIdeal span_six_eq x)).trans
      (mapₐ_ofId_comp _ span_six_eq.le x))

/-- The first component of `AdicCompletion.intSpanSixRingEquiv x` is the change-of-ideal map from
`(6)` to `(2)`. -/
@[simp, grind =] theorem intSpanSixRingEquiv_fst (x : AdicCompletion (Ideal.span {(6 : ℤ)}) ℤ) :
    (intSpanSixRingEquiv x).1 =
      mapₐ (Algebra.ofId ℤ ℤ) (Ideal.span_singleton_le_span_singleton.mpr ⟨3, by norm_num⟩) x :=
  congrArg Prod.fst (intSpanSixRingEquiv_def x)

/-- The second component of `AdicCompletion.intSpanSixRingEquiv x` is the change-of-ideal map from
`(6)` to `(3)`. -/
@[simp, grind =] theorem intSpanSixRingEquiv_snd (x : AdicCompletion (Ideal.span {(6 : ℤ)}) ℤ) :
    (intSpanSixRingEquiv x).2 =
      mapₐ (Algebra.ofId ℤ ℤ) (Ideal.span_singleton_le_span_singleton.mpr ⟨2, by norm_num⟩) x :=
  congrArg Prod.snd (intSpanSixRingEquiv_def x)

/-- `AdicCompletion.intSpanSixRingEquiv` sends `AdicCompletion.of (Ideal.span {(6 : ℤ)}) ℤ z` to
the pair of completions of `z` at `(2)` and `(3)`. -/
@[simp, grind =] theorem intSpanSixRingEquiv_of (z : ℤ) :
    intSpanSixRingEquiv (of (Ideal.span {(6 : ℤ)}) ℤ z) =
      (of (Ideal.span {(2 : ℤ)}) ℤ z, of (Ideal.span {(3 : ℤ)}) ℤ z) :=
  Prod.ext ((intSpanSixRingEquiv_fst _).trans (mapₐ_of (Algebra.ofId ℤ ℤ) _ z))
    ((intSpanSixRingEquiv_snd _).trans (mapₐ_of (Algebra.ofId ℤ ℤ) _ z))

/-- The `2`-adic completion `AdicCompletion (Ideal.span {(2 : ℤ)}) ℤ` is a local ring. -/
theorem isLocalRing_int_span_two : IsLocalRing (AdicCompletion (Ideal.span {(2 : ℤ)}) ℤ) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; instIsLocalRingIntSpanNatPrime 2

/-- The `2`-adic completion `AdicCompletion (Ideal.span {(2 : ℤ)}) ℤ` is nontrivial. -/
theorem nontrivial_int_span_two : Nontrivial (AdicCompletion (Ideal.span {(2 : ℤ)}) ℤ) :=
  isLocalRing_int_span_two.toNontrivial

/-- The `2`-adic completion `AdicCompletion (Ideal.span {(2 : ℤ)}) ℤ` is `(2)`-adically complete. -/
theorem isAdicComplete_int_span_two :
    IsAdicComplete (Ideal.span {(2 : ℤ)}) (AdicCompletion (Ideal.span {(2 : ℤ)}) ℤ) :=
  isAdicComplete (Submodule.fg_span_singleton (2 : ℤ))

/-- The `3`-adic completion `AdicCompletion (Ideal.span {(3 : ℤ)}) ℤ` is a local ring. -/
theorem isLocalRing_int_span_three : IsLocalRing (AdicCompletion (Ideal.span {(3 : ℤ)}) ℤ) :=
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; instIsLocalRingIntSpanNatPrime 3

/-- The `3`-adic completion `AdicCompletion (Ideal.span {(3 : ℤ)}) ℤ` is nontrivial. -/
theorem nontrivial_int_span_three : Nontrivial (AdicCompletion (Ideal.span {(3 : ℤ)}) ℤ) :=
  isLocalRing_int_span_three.toNontrivial

/-- The `3`-adic completion `AdicCompletion (Ideal.span {(3 : ℤ)}) ℤ` is `(3)`-adically complete. -/
theorem isAdicComplete_int_span_three :
    IsAdicComplete (Ideal.span {(3 : ℤ)}) (AdicCompletion (Ideal.span {(3 : ℤ)}) ℤ) :=
  isAdicComplete (Submodule.fg_span_singleton (3 : ℤ))

/-- The `6`-adic completion `AdicCompletion (Ideal.span {(6 : ℤ)}) ℤ` is nontrivial. -/
theorem nontrivial_int_span_six : Nontrivial (AdicCompletion (Ideal.span {(6 : ℤ)}) ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [span_six_eq]; exact nontrivial_int_span_mul_prime (p := 2) (q := 3) (by decide)

/-- The `6`-adic completion `AdicCompletion (Ideal.span {(6 : ℤ)}) ℤ` is NOT a local ring. -/
theorem not_isLocalRing_int_span_six :
    ¬ IsLocalRing (AdicCompletion (Ideal.span {(6 : ℤ)}) ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [span_six_eq]; exact not_isLocalRing_int_span_mul_prime (p := 2) (q := 3) (by decide)

end ArithmeticWitnesses

end AdicCompletion
