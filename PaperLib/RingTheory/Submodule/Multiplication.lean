module

public import PaperLib.RingTheory.Submodule.Localization
public import PaperLib.RingTheory.Submodule.TwoAbsorbing
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing

import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Nakayama

/-!
# Multiplication Modules, Submodule Products, and Valuation Modules

Over a commutative semiring $R$, an $R$-module $M$ is a *multiplication module*
(`Module.IsMultiplication`) if every submodule $F \le M$ has the form $I \cdot \top$ for an ideal
$I$ of $R$, and a *valuation module* (`Module.IsValuation`) if its submodules are totally ordered
by inclusion. We develop local cyclicity, $(I \cdot \top :_R M) = I \sqcup \mathrm{Ann}_R(M)$,
submodule products and powers (`Submodule.mulSubmodule`, `Submodule.powSubmodule`), prime radicals
(`Submodule.primeRadical`), and 2-absorbing classifications over valuation rings and modules.

## Main declarations

- `Module.IsMultiplication`, `Module.isMultiplication_iff`, `Submodule.colon_univ_smul_top_eq`,
  `Module.isMultiplication_iff_colon_univ_smul_top`, `Module.instIsMultiplicationSelf`,
  `Module.instIsMultiplicationOfSubsingleton`, `Module.IsMultiplication.of_isPrincipal_top`,
  `Module.IsMultiplication.of_surjective`, `Module.IsMultiplication.of_linearEquiv`,
  `Submodule.Quotient.instIsMultiplication`, `Module.IsMultiplication.of_isLocalizedModule`,
  `LocalizedModule.instIsMultiplication`.
- `Module.IsMultiplication.isPrincipal_top_of_isLocalRing`,
  `Module.IsMultiplication.finite_of_isLocalRing`,
  `Submodule.colon_univ_smul_top_of_isMultiplication`, `Submodule.colon_univ_smul_top_eq_self`,
  `Submodule.colon_univ_smul_top_of_faithful`, `Submodule.isPrime_iff_isPrime_colon_univ`,
  `Submodule.isPrimary_iff_isPrimary_colon_univ`,
  `Submodule.isTwoAbsorbing_iff_isTwoAbsorbing_colon_univ`, `Submodule.isTwoAbsorbing_smul_top_iff`,
  `Submodule.isTwoAbsorbing_smul_top_of_isTwoAbsorbing`.
- `Submodule.mulSubmodule`, `Submodule.smul_top_mulSubmodule_smul_top`,
  `Submodule.mulSubmodule_assoc`, `Submodule.colon_univ_mulSubmodule`, `Submodule.powSubmodule`,
  `Submodule.powSubmodule_succ`, `Submodule.colon_univ_powSubmodule`, `Submodule.primeRadical`,
  `Submodule.primeRadical_eq_of_isPrime`, `Submodule.primeRadical_eq_radical_colon_univ_smul_top`,
  `Submodule.colon_univ_primeRadical`.
- `Module.IsValuation`, `Module.isValuation_iff_span_singleton_le_total`,
  `ValuationRing.instIsValuationSelf`, `Module.IsValuation.of_surjective`,
  `Module.IsValuation.of_isLocalizedModule`,
  `Module.IsValuation.valuationRing_of_faithful_multiplication`,
  `Ideal.IsTwoAbsorbing.radical_sq_le`, `Ideal.isPrime_radical_of_valuationRing`,
  `Ideal.IsPrime.isPrimary_pow_two_of_valuationRing`,
  `Ideal.IsPrime.pow_two_isTwoAbsorbing_of_valuationRing`,
  `Ideal.isTwoAbsorbing_iff_of_valuationRing`, `Submodule.IsPrime.powSubmodule_two_isTwoAbsorbing`,
  `Submodule.isTwoAbsorbing_of_eq_or_eq_powSubmodule_two`,
  `Submodule.isPrime_primeRadical_of_ne_top`, `Submodule.isTwoAbsorbing_iff_exists_isPPrimary`,
  `Submodule.isTwoAbsorbing_iff_eq_primeRadical_or_powSubmodule_two`.
- `Submodule.valuationRing_localization_span_two_int`,
  `Module.isValuation_localization_span_two_int`,
  `Submodule.isTwoAbsorbing_maximalIdeal_sq_localization_span_two_int`,
  `Submodule.not_isPrime_maximalIdeal_sq_localization_span_two_int`,
  `Module.not_isMultiplication_int_prod`, `Module.not_isValuation_int_prod`,
  `Submodule.isTwoAbsorbing_colon_univ_bot_prod_int_quotient_six`.

## References

* Abuzer Gündüz, *On 2-absorbing submodules and their Amalgamations*, arXiv:2510.09863 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Multiplication modules -/

namespace Module

/-- An $R$-module $M$ over a commutative semiring $R$ is a *multiplication module* if every
submodule $F \le M$ has the form $I \cdot \top$ for some ideal $I$ of $R$. -/
class IsMultiplication (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] : Prop where
  /-- Every submodule of $M$ is obtained by scaling $\top$ by an ideal of $R$. -/
  exists_ideal_smul_top (F : Submodule R M) : ∃ I : Ideal R, F = I • (⊤ : Submodule R M)

/-- Characterization of `Module.IsMultiplication` by existence of scaling ideals. -/
theorem isMultiplication_iff (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    IsMultiplication R M ↔ ∀ F : Submodule R M, ∃ I : Ideal R, F = I • (⊤ : Submodule R M) :=
  ⟨fun h ↦ h.exists_ideal_smul_top, fun h ↦ ⟨h⟩⟩

end Module

namespace Submodule

section MultiplicationCommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- For every submodule $F \le M$, $(F :_R M) \cdot \top \le F$. -/
theorem colon_univ_smul_top_le (F : Submodule R M) : (F.colon Set.univ) • (⊤ : Submodule R M) ≤ F :=
  smul_le.mpr fun _ hr m _ ↦ mem_colon_univ_iff.mp hr m

/-- In a multiplication module $M$, every submodule $F$ satisfies $(F :_R M) \cdot \top = F$. -/
@[simp, grind =]
theorem colon_univ_smul_top_eq [Module.IsMultiplication R M] (F : Submodule R M) :
    (F.colon Set.univ) • (⊤ : Submodule R M) = F := by
  refine le_antisymm F.colon_univ_smul_top_le ?_
  obtain ⟨I, hI⟩ := Module.IsMultiplication.exists_ideal_smul_top F
  have hle : I ≤ F.colon Set.univ := fun _ hr ↦
    mem_colon_univ_iff.mpr fun x ↦ hI ▸ smul_mem_smul hr (mem_top : x ∈ ⊤)
  exact hI.trans_le (smul_mono_left hle)

end MultiplicationCommSemiring

end Submodule

namespace Module

/-- Every commutative semiring $R$ is a multiplication module over itself. -/
instance instIsMultiplicationSelf (R : Type*) [CommSemiring R] : IsMultiplication R R where
  exists_ideal_smul_top I := ⟨I, le_antisymm
    (fun _ hx ↦ by simpa only [smul_eq_mul, mul_one] using
      Submodule.smul_mem_smul hx (Submodule.mem_top : (1 : R) ∈ ⊤))
    (Submodule.smul_le.mpr fun r hr s _ ↦ by
      rw [smul_eq_mul, mul_comm, ← smul_eq_mul]; exact I.smul_mem s hr)⟩

section InstancesAndTransfers

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]

/-- $M$ is a multiplication module iff $(F :_R M) \cdot \top = F$ for every $F \le M$. -/
theorem isMultiplication_iff_colon_univ_smul_top :
    IsMultiplication R M ↔ ∀ F : Submodule R M, (F.colon Set.univ) • (⊤ : Submodule R M) = F :=
  ⟨fun _ F ↦ F.colon_univ_smul_top_eq, fun h ↦ ⟨fun F ↦ ⟨F.colon Set.univ, (h F).symm⟩⟩⟩

/-- Any subsingleton module is a multiplication module. -/
instance instIsMultiplicationOfSubsingleton [Subsingleton M] : IsMultiplication R M where
  exists_ideal_smul_top F := ⟨⊥, by rw [Submodule.bot_smul, Subsingleton.elim F ⊥]⟩

/-- Every cyclic module (`(⊤ : Submodule R M).IsPrincipal`) is a multiplication module. -/
theorem IsMultiplication.of_isPrincipal_top (h : (⊤ : Submodule R M).IsPrincipal) :
    IsMultiplication R M := by
  obtain ⟨x₀, hx₀⟩ := h.principal
  refine isMultiplication_iff_colon_univ_smul_top.mpr fun F ↦
    le_antisymm F.colon_univ_smul_top_le fun x hx ↦ ?_
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hx₀ ▸ Submodule.mem_top : x ∈ _)
  have hr : r ∈ F.colon Set.univ := Submodule.mem_colon_univ_iff.mpr fun y ↦ by
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp (hx₀ ▸ Submodule.mem_top : y ∈ _)
    rw [smul_comm r s x₀]; exact F.smul_mem s hx
  exact Submodule.smul_mem_smul hr Submodule.mem_top

/-- Surjective $R$-linear maps preserve `Module.IsMultiplication`. -/
theorem IsMultiplication.of_surjective [IsMultiplication R M] (f : M →ₗ[R] N)
    (hf : Function.Surjective f) : IsMultiplication R N where
  exists_ideal_smul_top G := by
    obtain ⟨I, hI⟩ := IsMultiplication.exists_ideal_smul_top (G.comap f)
    have hmapG : (G.comap f).map f = G := le_antisymm (Submodule.map_comap_le f G) fun y hy ↦
      let ⟨x, hx⟩ := hf y; ⟨x, Submodule.mem_comap.mpr (hx.symm ▸ hy), hx⟩
    have hmapTop : (⊤ : Submodule R M).map f = ⊤ :=
      Submodule.eq_top_iff'.mpr fun y ↦ let ⟨x, hx⟩ := hf y; ⟨x, Submodule.mem_top, hx⟩
    exact ⟨I, by rw [← hmapG, hI, Submodule.map_smul'', hmapTop]⟩

/-- $R$-linear equivalences transfer `Module.IsMultiplication`. -/
theorem IsMultiplication.of_linearEquiv [IsMultiplication R M] (e : M ≃ₗ[R] N) :
    IsMultiplication R N := IsMultiplication.of_surjective e.toLinearMap e.surjective

/-- Localization preserves `Module.IsMultiplication` along a module localization map $g$. -/
theorem IsMultiplication.of_isLocalizedModule (S : Type*) [CommSemiring S] [Algebra R S]
    [Module S N] [IsScalarTower R S N] (U : Submonoid R) [IsLocalization U S]
    (g : M →ₗ[R] N) [IsLocalizedModule U g] [IsMultiplication R M] : IsMultiplication S N where
  exists_ideal_smul_top Q' := by
    obtain ⟨I, hI⟩ := IsMultiplication.exists_ideal_smul_top ((Q'.restrictScalars R).comap g)
    refine ⟨I.localized' S U (Algebra.linearMap R S), ?_⟩
    rw [← Submodule.localized'_comap_restrictScalars S U g Q', hI, Submodule.localized'_smul,
      Submodule.localized'_top]

end InstancesAndTransfers
end Module

/-- Every quotient of a multiplication module over a commutative ring is a multiplication module. -/
instance Submodule.Quotient.instIsMultiplication {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.IsMultiplication R M] (N : Submodule R M) :
    Module.IsMultiplication R (M ⧸ N) :=
  Module.IsMultiplication.of_surjective N.mkQ (Submodule.mkQ_surjective N)

/-- `LocalizedModule U M` of a multiplication module $M$ is a multiplication module. -/
instance LocalizedModule.instIsMultiplication {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (U : Submonoid R) [Module.IsMultiplication R M] :
    Module.IsMultiplication (Localization U) (LocalizedModule U M) :=
  Module.IsMultiplication.of_isLocalizedModule (Localization U) U (LocalizedModule.mkLinearMap U M)

/-! ### Local cyclicity and colon-ideal identities for multiplication modules -/

namespace Module.IsMultiplication

/-- Every multiplication module over a commutative local ring is cyclic (`⊤` is principal), with no
finite-generation assumption on $M$. -/
theorem isPrincipal_top_of_isLocalRing {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.IsMultiplication R M] :
    (⊤ : Submodule R M).IsPrincipal := by
  by_cases hex : ∃ x : M, ¬ (Submodule.span R {x}).colon Set.univ ≤ IsLocalRing.maximalIdeal R
  · obtain ⟨x, hx⟩ := hex
    obtain ⟨u, hu_mem, hu_not⟩ := not_le_iff_exists_mem_notMem.mp hx
    have htop : (Submodule.span R {x}).colon Set.univ = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ hu_mem (IsLocalRing.notMem_maximalIdeal.mp hu_not)
    exact ⟨⟨x, by rw [← (Submodule.span R {x}).colon_univ_smul_top_eq, htop, Submodule.top_smul]⟩⟩
  · push Not at hex
    have hm_top : IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) = ⊤ := top_unique fun y _ ↦ by
      have hy : y ∈ ((Submodule.span R {y}).colon Set.univ) • (⊤ : Submodule R M) := by
        rw [Submodule.colon_univ_smul_top_eq]; exact Submodule.mem_span_singleton_self y
      exact Submodule.smul_mono_left (hex y) hy
    refine ⟨⟨0, le_antisymm (fun x _ ↦ ?_) le_top⟩⟩
    set N : Submodule R M := Submodule.span R {x}
    set I : Ideal R := N.colon Set.univ
    have hN_eq : IsLocalRing.maximalIdeal R • N = N := by
      calc
        IsLocalRing.maximalIdeal R • N
            = IsLocalRing.maximalIdeal R • (I • (⊤ : Submodule R M)) := by
              rw [N.colon_univ_smul_top_eq]
        _ = (IsLocalRing.maximalIdeal R * I) • (⊤ : Submodule R M) := (mul_smul _ _ _).symm
        _ = (I * IsLocalRing.maximalIdeal R) • (⊤ : Submodule R M) := by rw [mul_comm]
        _ = I • (IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)) := mul_smul _ _ _
        _ = N := by rw [hm_top, N.colon_univ_smul_top_eq]
    have hN_bot : N = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal R) N
      (Submodule.fg_span_singleton x) hN_eq.ge
      (IsLocalRing.ringJacobson_eq_maximalIdeal R).symm.le
    have hx_bot : x ∈ (⊥ : Submodule R M) := hN_bot ▸ Submodule.mem_span_singleton_self x
    have hx0 : x = 0 := (Submodule.mem_bot R).mp hx_bot
    rw [hx0]; exact Submodule.zero_mem _

/-- Every multiplication module over a commutative local ring is finitely generated. -/
theorem finite_of_isLocalRing {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.IsMultiplication R M] : Module.Finite R M := by
  obtain ⟨x, hx⟩ := (isPrincipal_top_of_isLocalRing (R := R) (M := M)).principal
  exact ⟨⟨{x}, by simpa only [Finset.coe_singleton] using hx.symm⟩⟩

end Module.IsMultiplication

namespace Submodule

section PrimePrimaryMultiplication

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- For every primary submodule $F \le M$, its colon ideal $(F :_R M)$ is a primary ideal of $R$. -/
theorem IsPrimary.isPrimary_colon_univ {F : Submodule R M} (hF : F.IsPrimary) :
    (F.colon Set.univ).IsPrimary := by
  rw [Ideal.isPrimary_iff]
  refine ⟨colon_univ_ne_top_iff.mpr hF.ne_top, fun {a b} hab ↦
    or_iff_not_imp_left.mpr fun ha ↦ ?_⟩
  rw [mem_colon_univ_iff, not_forall] at ha
  obtain ⟨x, hx⟩ := ha
  have hba : b • (a • x) ∈ F := by rw [← mul_smul, mul_comm]; exact mem_colon_univ_iff.mp hab x
  exact (hF.mem_or_mem hba).resolve_left hx

/-- In a multiplication module, $P$ is prime iff $(P :_R M)$ is prime. -/
theorem isPrime_iff_isPrime_colon_univ [Module.IsMultiplication R M] {P : Submodule R M} :
    P.IsPrime ↔ (P.colon Set.univ).IsPrime := by
  refine ⟨IsPrime.isPrime_colon_univ, fun hcol ↦ isPrime_iff.mpr
    ⟨colon_univ_ne_top_iff.mp hcol.ne_top, fun {r m} hrm ↦ or_iff_not_imp_right.mpr fun hr ↦ ?_⟩⟩
  set K : Ideal R := (span R {m}).colon Set.univ
  have hK : K ≤ P.colon Set.univ := fun k hk ↦ by
    have hrk : r * k ∈ P.colon Set.univ := mem_colon_univ_iff.mpr fun x ↦ by
      obtain ⟨s, hs⟩ := mem_span_singleton.mp
        ((span R {m}).colon_univ_smul_top_eq ▸ smul_mem_smul hk mem_top)
      rw [mul_smul, ← hs, smul_comm r s m]; exact P.smul_mem s hrm
    exact (hcol.mem_or_mem hrk).resolve_left hr
  have hm : m ∈ K • (⊤ : Submodule R M) := by
    rw [colon_univ_smul_top_eq]; exact mem_span_singleton_self m
  exact P.colon_univ_smul_top_eq ▸ smul_mono_left hK hm

/-- In a multiplication module, $F$ is primary iff $(F :_R M)$ is primary. -/
theorem isPrimary_iff_isPrimary_colon_univ [Module.IsMultiplication R M] {F : Submodule R M} :
    F.IsPrimary ↔ (F.colon Set.univ).IsPrimary := by
  refine ⟨IsPrimary.isPrimary_colon_univ, fun hcol ↦ ?_⟩
  rw [Ideal.isPrimary_iff] at hcol
  refine ⟨colon_univ_ne_top_iff.mp hcol.1, fun {r m} hrm ↦ or_iff_not_imp_right.mpr fun hr ↦ ?_⟩
  set K : Ideal R := (span R {m}).colon Set.univ
  have hK : K ≤ F.colon Set.univ := fun k hk ↦ by
    have hkr : k * r ∈ F.colon Set.univ := mem_colon_univ_iff.mpr fun x ↦ by
      obtain ⟨s, hs⟩ := mem_span_singleton.mp
        ((span R {m}).colon_univ_smul_top_eq ▸ smul_mem_smul hk mem_top)
      rw [mul_comm k r, mul_smul, ← hs, smul_comm r s m]; exact F.smul_mem s hrm
    exact (hcol.2 hkr).resolve_right hr
  have hm : m ∈ K • (⊤ : Submodule R M) := by
    rw [colon_univ_smul_top_eq]; exact mem_span_singleton_self m
  exact F.colon_univ_smul_top_eq ▸ smul_mono_left hK hm

theorem isPPrimary_iff_colon_univ [Module.IsMultiplication R M] {F : Submodule R M} {P : Ideal R} :
    F.IsPPrimary P ↔ (F.colon Set.univ).IsPrimary ∧ (F.colon Set.univ).radical = P := by
  rw [isPPrimary_iff, isPrimary_iff_isPrimary_colon_univ]

end PrimePrimaryMultiplication

section MultiplicationCommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma bot_colon_univ_eq_annihilator :
    (⊥ : Submodule R M).colon Set.univ = Module.annihilator R M := by
  ext r; simp only [mem_colon_univ_iff, mem_bot, Module.mem_annihilator]

private lemma annihilator_smul_top : Module.annihilator R M • (⊤ : Submodule R M) = ⊥ :=
  eq_bot_iff.mpr (smul_le.mpr fun _ hr x _ ↦ (mem_bot R).mpr (Module.mem_annihilator.mp hr x))

private lemma colon_univ_smul_top_of_isPrincipal_top (hprin : (⊤ : Submodule R M).IsPrincipal)
    (I : Ideal R) : (I • (⊤ : Submodule R M)).colon Set.univ = I ⊔ Module.annihilator R M := by
  obtain ⟨x₀, hx₀⟩ := hprin.principal
  refine le_antisymm (fun r hr ↦ ?_) (sup_le
    (fun _ hr ↦ mem_colon_univ_iff.mpr fun _ ↦ smul_mem_smul hr mem_top)
    (fun _ hr ↦ mem_colon_univ_iff.mpr fun x ↦ by
      rw [Module.mem_annihilator.mp hr x]; exact zero_mem (I • (⊤ : Submodule R M))))
  obtain ⟨c, hcI, hcx₀⟩ :=
    mem_smul_span_singleton.mp (hx₀ ▸ mem_colon_univ_iff.mp hr x₀ : r • x₀ ∈ I • span R {x₀})
  have hann : r - c ∈ Module.annihilator R M := Module.mem_annihilator.mpr fun m ↦ by
    obtain ⟨s, rfl⟩ := mem_span_singleton.mp (hx₀ ▸ mem_top : m ∈ span R {x₀})
    rw [smul_comm (r - c) s x₀, sub_smul, hcx₀, sub_self, smul_zero]
  exact mem_sup.mpr ⟨c, hcI, r - c, hann, add_sub_cancel c r⟩

/-- In a finitely generated multiplication module $M$ over a commutative ring $R$, every ideal
$I \le R$ satisfies $(I \cdot \top :_R M) = I \sqcup \mathrm{Ann}_R(M)$. -/
theorem colon_univ_smul_top_of_isMultiplication [Module.Finite R M] [Module.IsMultiplication R M]
    (I : Ideal R) : (I • (⊤ : Submodule R M)).colon Set.univ = I ⊔ Module.annihilator R M := by
  rw [← bot_colon_univ_eq_annihilator]
  refine Submodule.eq_of_localization_maximal
    (fun P _ ↦ Localization.AtPrime P) (fun P _ ↦ Localization.AtPrime P)
    (fun P _ ↦ Algebra.linearMap R (Localization.AtPrime P)) fun P _ ↦ ?_
  set S := Localization.AtPrime P
  let g : M →ₗ[R] LocalizedModule P.primeCompl M := LocalizedModule.mkLinearMap P.primeCompl M
  have hprin : (⊤ : Submodule S (LocalizedModule P.primeCompl M)).IsPrincipal :=
    Module.IsMultiplication.isPrincipal_top_of_isLocalRing
  have hsup : (I ⊔ (⊥ : Submodule R M).colon Set.univ).localized' S P.primeCompl
      (Algebra.linearMap R S) =
      I.localized' S P.primeCompl (Algebra.linearMap R S) ⊔
        ((⊥ : Submodule R M).colon Set.univ).localized' S P.primeCompl (Algebra.linearMap R S) := by
    simp only [Ideal.localized'_eq_map, Ideal.map_sup]
  rw [← colon_univ_localized' S g (I • (⊤ : Submodule R M)), localized'_smul, localized'_top,
    colon_univ_smul_top_of_isPrincipal_top hprin, ← bot_colon_univ_eq_annihilator, hsup,
    ← localized'_bot S P.primeCompl g, colon_univ_localized' S g (⊥ : Submodule R M)]

/-- In a finitely generated multiplication module $M$, $(I \cdot \top :_R M) = I$ whenever
$\mathrm{Ann}_R(M) \le I$. -/
theorem colon_univ_smul_top_eq_self [Module.Finite R M] [Module.IsMultiplication R M]
    {I : Ideal R} (hann : Module.annihilator R M ≤ I) :
    (I • (⊤ : Submodule R M)).colon Set.univ = I := by
  rw [colon_univ_smul_top_of_isMultiplication, sup_eq_left.mpr hann]

/-- In a faithful finitely generated multiplication module $M$, $(I \cdot \top :_R M) = I$. -/
@[simp]
theorem colon_univ_smul_top_of_faithful [Module.Finite R M] [FaithfulSMul R M]
    [Module.IsMultiplication R M] (I : Ideal R) : (I • (⊤ : Submodule R M)).colon Set.univ = I :=
  colon_univ_smul_top_eq_self ((Module.annihilator_eq_bot.mpr inferInstance).trans_le bot_le)

/-- Over a commutative ring, a submodule $F$ of a multiplication module $M$ is 2-absorbing if and
only if its colon ideal $(F :_R M)$ is 2-absorbing. -/
theorem isTwoAbsorbing_iff_isTwoAbsorbing_colon_univ [Module.IsMultiplication R M]
    {F : Submodule R M} : F.IsTwoAbsorbing ↔ (F.colon Set.univ).IsTwoAbsorbing := by
  refine ⟨IsTwoAbsorbing.isTwoAbsorbing_colon_univ, fun hcol ↦
    isTwoAbsorbing_iff.mpr ⟨colon_univ_ne_top_iff.mp hcol.ne_top, fun {a b m} habm ↦ ?_⟩⟩
  set K : Ideal R := (span R {m}).colon Set.univ
  have hall : ∀ k ∈ K, a * b * k ∈ F.colon Set.univ := fun k hk ↦
    mem_colon_univ_iff.mpr fun x ↦ by
      obtain ⟨s, hs⟩ := mem_span_singleton.mp
        ((span R {m}).colon_univ_smul_top_eq ▸ smul_mem_smul hk mem_top)
      rw [mul_smul (a * b) k x, ← hs, smul_comm (a * b) s m]; exact F.smul_mem s habm
  have hsmul : ∀ {r : R}, (∀ k ∈ K, r * k ∈ F.colon Set.univ) → r • m ∈ F := fun {r} hr ↦ by
    have hm : m ∈ K • (⊤ : Submodule R M) := by
      rw [colon_univ_smul_top_eq]; exact mem_span_singleton_self m
    exact (smul_le.mpr fun k hk x _ ↦ by
      simpa only [mem_comap, LinearMap.lsmul_apply, mul_smul] using
        mem_colon_univ_iff.mp (hr k hk) x : K • ⊤ ≤ F.comap (LinearMap.lsmul R M r)) hm
  rcases hcol.forall_mul_mem_of_forall_mul_mul_mem K hall with hab | ha | hb
  · exact Or.inl hab
  · exact Or.inr (Or.inl (hsmul ha))
  · exact Or.inr (Or.inr (hsmul hb))

/-- In a finitely generated multiplication module $M$, $I \cdot \top$ is 2-absorbing iff $I$ is
2-absorbing, whenever $\mathrm{Ann}_R(M) \le I$. -/
theorem isTwoAbsorbing_smul_top_iff [Module.Finite R M] [Module.IsMultiplication R M]
    {I : Ideal R} (hann : Module.annihilator R M ≤ I) :
    (I • (⊤ : Submodule R M)).IsTwoAbsorbing ↔ I.IsTwoAbsorbing := by
  rw [isTwoAbsorbing_iff_isTwoAbsorbing_colon_univ, colon_univ_smul_top_eq_self hann]

/-- In a finitely generated multiplication module $M$, $I \cdot \top$ is 2-absorbing for every
2-absorbing ideal $I$ containing $\mathrm{Ann}_R(M)$. -/
theorem isTwoAbsorbing_smul_top_of_isTwoAbsorbing [Module.Finite R M] [Module.IsMultiplication R M]
    {I : Ideal R} (hI : I.IsTwoAbsorbing) (hann : Module.annihilator R M ≤ I) :
    (I • (⊤ : Submodule R M)).IsTwoAbsorbing :=
  (isTwoAbsorbing_smul_top_iff hann).mpr hI

end MultiplicationCommRing

/-! ### Submodule multiplication, powers, and prime radical -/

section SubmoduleProductCommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Ameri's product $F \cdot_M G := \bigl((F :_R M)(G :_R M)\bigr) \cdot \top$ of submodules. -/
def mulSubmodule (F G : Submodule R M) : Submodule R M :=
  (F.colon Set.univ * G.colon Set.univ) • (⊤ : Submodule R M)

theorem mulSubmodule_def (F G : Submodule R M) :
    F.mulSubmodule G = (F.colon Set.univ * G.colon Set.univ) • (⊤ : Submodule R M) := rfl

/-- Commutativity of `Submodule.mulSubmodule`. -/
theorem mulSubmodule_comm (F G : Submodule R M) : F.mulSubmodule G = G.mulSubmodule F := by
  rw [mulSubmodule_def, mulSubmodule_def, mul_comm]

/-- Monotonicity of `Submodule.mulSubmodule` in both arguments. -/
theorem mulSubmodule_mono {F₁ F₂ G₁ G₂ : Submodule R M} (hF : F₁ ≤ F₂) (hG : G₁ ≤ G₂) :
    F₁.mulSubmodule G₁ ≤ F₂.mulSubmodule G₂ :=
  smul_mono_left (Ideal.mul_mono (colon_mono hF Set.Subset.rfl) (colon_mono hG Set.Subset.rfl))

/-- `F.mulSubmodule G` is always contained in $F$. -/
theorem mulSubmodule_le_left (F G : Submodule R M) : F.mulSubmodule G ≤ F :=
  (smul_mono_left (Submodule.mul_le.mpr fun _ hr s _ ↦
    (F.colon Set.univ).mul_mem_right s hr)).trans F.colon_univ_smul_top_le

/-- `F.mulSubmodule G` is always contained in $G$. -/
theorem mulSubmodule_le_right (F G : Submodule R M) : F.mulSubmodule G ≤ G :=
  mulSubmodule_comm F G ▸ G.mulSubmodule_le_left F

@[simp, grind =]
theorem mulSubmodule_top_right [Module.IsMultiplication R M] (F : Submodule R M) :
    F.mulSubmodule ⊤ = F := by
  rw [mulSubmodule_def, top_colon, Ideal.mul_top, colon_univ_smul_top_eq]

@[simp, grind =]
theorem mulSubmodule_top_left [Module.IsMultiplication R M] (F : Submodule R M) :
    (⊤ : Submodule R M).mulSubmodule F = F := by rw [mulSubmodule_comm, mulSubmodule_top_right]

/-- The $n$-th submodule power $F^n := (F :_R M)^n \cdot \top$ of a submodule $F \le M$. -/
def powSubmodule (F : Submodule R M) (n : ℕ) : Submodule R M :=
  ((F.colon Set.univ) ^ n) • (⊤ : Submodule R M)

theorem powSubmodule_def (F : Submodule R M) (n : ℕ) :
    F.powSubmodule n = ((F.colon Set.univ) ^ n) • (⊤ : Submodule R M) := rfl

@[simp, grind =]
theorem powSubmodule_zero (F : Submodule R M) : F.powSubmodule 0 = ⊤ := by
  rw [powSubmodule_def, pow_zero, one_smul]

@[simp, grind =]
theorem powSubmodule_one [Module.IsMultiplication R M] (F : Submodule R M) : F.powSubmodule 1 = F :=
  by rw [powSubmodule_def, pow_one, colon_univ_smul_top_eq]

/-- The second submodule power equals `F.mulSubmodule F`. -/
theorem powSubmodule_two (F : Submodule R M) : F.powSubmodule 2 = F.mulSubmodule F := by
  rw [powSubmodule_def, sq, mulSubmodule_def]

/-- Positive submodule powers are contained in $F$. -/
theorem powSubmodule_le_self (F : Submodule R M) {n : ℕ} (hn : n ≠ 0) : F.powSubmodule n ≤ F :=
  (smul_mono_left (Ideal.pow_le_self hn)).trans F.colon_univ_smul_top_le

/-- The *prime radical* $\mathrm{rad}_M(F)$ of a submodule $F \le M$. -/
protected def primeRadical (F : Submodule R M) : Submodule R M :=
  sInf {P : Submodule R M | F ≤ P ∧ P.IsPrime}

theorem primeRadical_def (F : Submodule R M) :
    F.primeRadical = sInf {P : Submodule R M | F ≤ P ∧ P.IsPrime} := rfl

@[simp, grind =]
theorem mem_primeRadical_iff {F : Submodule R M} {x : M} :
    x ∈ F.primeRadical ↔ ∀ P : Submodule R M, F ≤ P → P.IsPrime → x ∈ P := by
  simp [Submodule.primeRadical_def]

/-- Every submodule is contained in its prime radical. -/
theorem le_primeRadical (F : Submodule R M) : F ≤ F.primeRadical :=
  fun _ hx ↦ mem_primeRadical_iff.mpr fun _ hFP _ ↦ hFP hx

/-- If $P$ is a prime submodule containing $F$, then `F.primeRadical ≤ P`. -/
theorem primeRadical_le_of_isPrime {F P : Submodule R M} (hFP : F ≤ P) (hP : P.IsPrime) :
    F.primeRadical ≤ P := sInf_le ⟨hFP, hP⟩

/-- The prime radical of a prime submodule $P$ equals $P$. -/
theorem primeRadical_eq_of_isPrime {P : Submodule R M} (hP : P.IsPrime) : P.primeRadical = P :=
  le_antisymm (primeRadical_le_of_isPrime le_rfl hP) P.le_primeRadical

/-- Monotonicity of `Submodule.primeRadical`. -/
theorem primeRadical_mono {F G : Submodule R M} (h : F ≤ G) : F.primeRadical ≤ G.primeRadical :=
  le_sInf fun _ ⟨hGP, hP⟩ ↦ primeRadical_le_of_isPrime (h.trans hGP) hP

@[simp, grind =]
theorem primeRadical_top : (⊤ : Submodule R M).primeRadical = ⊤ := top_unique (le_primeRadical ⊤)

end SubmoduleProductCommSemiring

section SubmoduleProductCommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.IsMultiplication R M]

/-- In a finitely generated multiplication module, `(I • ⊤).mulSubmodule (J • ⊤) = (I * J) • ⊤`
for all ideals $I, J \le R$. -/
theorem smul_top_mulSubmodule_smul_top (I J : Ideal R) :
    (I • (⊤ : Submodule R M)).mulSubmodule (J • (⊤ : Submodule R M)) =
      (I * J) • (⊤ : Submodule R M) := by
  set A : Ideal R := Module.annihilator R M
  rw [mulSubmodule_def, colon_univ_smul_top_of_isMultiplication,
    colon_univ_smul_top_of_isMultiplication]
  refine le_antisymm ?_ (smul_mono_left (Ideal.mul_mono le_sup_left le_sup_left))
  have hmul : (I ⊔ A) * (J ⊔ A) ≤ I * J ⊔ A := Submodule.mul_le.mpr fun x hx y hy ↦ by
    rcases mem_sup.mp hx with ⟨i, hi, a, ha, rfl⟩
    rcases mem_sup.mp hy with ⟨j, hj, b, hb, rfl⟩
    have heq : (i + a) * (j + b) = i * j + (i * b + a * (j + b)) := by ring
    rw [heq]
    exact add_mem (mem_sup_left (Ideal.mul_mem_mul hi hj))
      (mem_sup_right (A.add_mem (A.mul_mem_left i hb) (A.mul_mem_right (j + b) ha)))
  calc
    ((I ⊔ A) * (J ⊔ A)) • (⊤ : Submodule R M)
        ≤ (I * J ⊔ A) • (⊤ : Submodule R M) := smul_mono_left hmul
    _ = (I * J) • (⊤ : Submodule R M) ⊔ A • (⊤ : Submodule R M) := sup_smul _ _ _
    _ = (I * J) • (⊤ : Submodule R M) := by rw [annihilator_smul_top, sup_bot_eq]

/-- Associativity of `Submodule.mulSubmodule` on a finitely generated multiplication module. -/
theorem mulSubmodule_assoc (F G H : Submodule R M) :
    (F.mulSubmodule G).mulSubmodule H = F.mulSubmodule (G.mulSubmodule H) := by
  conv_lhs => rw [← H.colon_univ_smul_top_eq]
  conv_rhs => rw [← F.colon_univ_smul_top_eq]
  rw [mulSubmodule_def F G, mulSubmodule_def G H, smul_top_mulSubmodule_smul_top,
    smul_top_mulSubmodule_smul_top, mul_assoc]

/-- Colon ideal of `F.mulSubmodule G` in a finitely generated multiplication module. -/
theorem colon_univ_mulSubmodule (F G : Submodule R M) :
    (F.mulSubmodule G).colon Set.univ =
      F.colon Set.univ * G.colon Set.univ ⊔ Module.annihilator R M :=
  colon_univ_smul_top_of_isMultiplication _

/-- Recursive step `F.powSubmodule (n + 1) = (F.powSubmodule n).mulSubmodule F` in a finitely
generated multiplication module. -/
theorem powSubmodule_succ (F : Submodule R M) (n : ℕ) :
    F.powSubmodule (n + 1) = (F.powSubmodule n).mulSubmodule F := by
  calc
    F.powSubmodule (n + 1) = (F.colon Set.univ ^ n * F.colon Set.univ) • ⊤ := by
      rw [powSubmodule_def, pow_succ]
    _ = ((F.colon Set.univ ^ n) • (⊤ : Submodule R M)).mulSubmodule
          ((F.colon Set.univ) • (⊤ : Submodule R M)) :=
      (smul_top_mulSubmodule_smul_top _ _).symm
    _ = (F.powSubmodule n).mulSubmodule F := by rw [powSubmodule_def, F.colon_univ_smul_top_eq]

/-- Colon ideal of `F.powSubmodule n` in a finitely generated multiplication module. -/
theorem colon_univ_powSubmodule (F : Submodule R M) (n : ℕ) :
    (F.powSubmodule n).colon Set.univ = (F.colon Set.univ) ^ n ⊔ Module.annihilator R M :=
  colon_univ_smul_top_of_isMultiplication _

/-- In a finitely generated multiplication module $M$, the prime radical of any submodule $F$
satisfies $\mathrm{rad}_M(F) = \sqrt{(F :_R M)} \cdot \top$. -/
theorem primeRadical_eq_radical_colon_univ_smul_top (F : Submodule R M) :
    F.primeRadical = (F.colon Set.univ).radical • (⊤ : Submodule R M) := by
  have hann_F : Module.annihilator R M ≤ F.colon Set.univ := by
    rw [← bot_colon_univ_eq_annihilator]; exact colon_mono bot_le Set.Subset.rfl
  refine le_antisymm (fun x hx ↦ ?_) (le_sInf fun P ⟨hFP, hP⟩ ↦ ?_)
  · set K : Ideal R := (span R {x}).colon Set.univ
    have hK_le : K ≤ (F.colon Set.univ).radical := by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun p ⟨hFp, hp⟩ ↦ ?_
      have hp_col : (p • (⊤ : Submodule R M)).colon Set.univ = p :=
        colon_univ_smul_top_eq_self (hann_F.trans hFp)
      have hp_prime : (p • (⊤ : Submodule R M)).IsPrime :=
        isPrime_iff_isPrime_colon_univ.mpr (by rwa [hp_col])
      have hx_mem : x ∈ p • (⊤ : Submodule R M) :=
        mem_primeRadical_iff.mp hx (p • ⊤) (F.colon_univ_smul_top_eq ▸ smul_mono_left hFp) hp_prime
      exact (colon_mono ((span_singleton_le_iff_mem x _).mpr hx_mem) Set.Subset.rfl).trans_eq hp_col
    have hxK : x ∈ K • (⊤ : Submodule R M) := by
      rw [colon_univ_smul_top_eq]; exact mem_span_singleton_self x
    exact smul_mono_left hK_le hxK
  · have hrad : (F.colon Set.univ).radical ≤ P.colon Set.univ :=
      hP.isPrime_colon_univ.radical ▸ Ideal.radical_mono (colon_mono hFP Set.Subset.rfl)
    exact P.colon_univ_smul_top_eq ▸ smul_mono_left hrad

/-- In a finitely generated multiplication module $M$, $(\mathrm{rad}_M(F) :_R M) =
\sqrt{(F :_R M)}$. -/
@[simp]
theorem colon_univ_primeRadical (F : Submodule R M) :
    F.primeRadical.colon Set.univ = (F.colon Set.univ).radical := by
  have hann : Module.annihilator R M ≤ (F.colon Set.univ).radical := by
    rw [← bot_colon_univ_eq_annihilator]
    exact (colon_mono bot_le Set.Subset.rfl).trans Ideal.le_radical
  rw [primeRadical_eq_radical_colon_univ_smul_top, colon_univ_smul_top_eq_self hann]

end SubmoduleProductCommRing

end Submodule

/-! ### Valuation modules and 2-absorbing ideals/submodules over valuation rings -/

namespace Module

/-- An $R$-module $M$ over a commutative semiring $R$ is a *valuation module* if its lattice of
$R$-submodules is totally ordered under inclusion. -/
class IsValuation (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] : Prop where
  /-- Any two submodules of $M$ are comparable under inclusion. -/
  submodule_le_total (N K : Submodule R M) : N ≤ K ∨ K ≤ N

/-- Characterization of `Module.IsValuation` by totality of submodule inclusion. -/
theorem isValuation_iff (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    IsValuation R M ↔ ∀ N K : Submodule R M, N ≤ K ∨ K ≤ N :=
  ⟨fun h ↦ h.submodule_le_total, fun h ↦ ⟨h⟩⟩

/-- An $R$-module $M$ is a valuation module if and only if for all nonzero elements $m, n \in M$,
either $R m \le R n$ or $R n \le R m$. -/
theorem isValuation_iff_span_singleton_le_total {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] :
    IsValuation R M ↔
      ∀ m n : M, m ≠ 0 → n ≠ 0 →
        Submodule.span R {m} ≤ Submodule.span R {n} ∨
          Submodule.span R {n} ≤ Submodule.span R {m} := by
  refine ⟨fun h m n _ _ ↦ h.submodule_le_total _ _, fun h ↦ ⟨fun N K ↦ ?_⟩⟩
  by_cases hNK : N ≤ K
  · exact Or.inl hNK
  · right
    obtain ⟨m, hmN, hmK⟩ := not_le_iff_exists_mem_notMem.mp hNK
    have hm0 : m ≠ 0 := fun h0 ↦ hmK (h0 ▸ K.zero_mem)
    intro n hnK
    by_cases hn0 : n = 0
    · exact hn0 ▸ N.zero_mem
    · rcases h m n hm0 hn0 with hmn | hnm
      · exact (hmK (((Submodule.span_singleton_le_iff_mem n K).mpr hnK)
          (hmn (Submodule.mem_span_singleton_self m)))).elim
      · exact ((Submodule.span_singleton_le_iff_mem m N).mpr hmN)
          (hnm (Submodule.mem_span_singleton_self n))

/-- Any subsingleton module is a valuation module. -/
instance instIsValuationOfSubsingleton {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Subsingleton M] : IsValuation R M where
  submodule_le_total N K := Or.inl (Subsingleton.elim N K).le

/-- Surjective $R$-linear maps preserve `Module.IsValuation`. -/
theorem IsValuation.of_surjective {R M N : Type*} [CommSemiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] [IsValuation R M]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) : IsValuation R N where
  submodule_le_total K₁ K₂ := by
    have hmap : ∀ K : Submodule R N, (K.comap f).map f = K := fun K ↦
      le_antisymm (Submodule.map_comap_le f K) fun y hy ↦
        let ⟨x, hx⟩ := hf y; ⟨x, Submodule.mem_comap.mpr (hx.symm ▸ hy), hx⟩
    exact (IsValuation.submodule_le_total (K₁.comap f) (K₂.comap f)).imp
      (fun h ↦ hmap K₁ ▸ hmap K₂ ▸ Submodule.map_mono h)
      (fun h ↦ hmap K₂ ▸ hmap K₁ ▸ Submodule.map_mono h)

/-- Module localization preserves `Module.IsValuation`. -/
theorem IsValuation.of_isLocalizedModule {R M N : Type*} (S : Type*) [CommSemiring R]
    [CommSemiring S] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    [Algebra R S] [Module S N] [IsScalarTower R S N] (U : Submonoid R) [IsLocalization U S]
    (g : M →ₗ[R] N) [IsLocalizedModule U g] [IsValuation R M] : IsValuation S N where
  submodule_le_total Q₁' Q₂' :=
    (IsValuation.submodule_le_total
      ((Q₁'.restrictScalars R).comap g) ((Q₂'.restrictScalars R).comap g)).imp
      (fun h ↦ Submodule.localized'_comap_restrictScalars S U g Q₁' ▸
        Submodule.localized'_comap_restrictScalars S U g Q₂' ▸
        (Submodule.localized'gi S U g).gc.monotone_l h)
      (fun h ↦ Submodule.localized'_comap_restrictScalars S U g Q₂' ▸
        Submodule.localized'_comap_restrictScalars S U g Q₁' ▸
        (Submodule.localized'gi S U g).gc.monotone_l h)

/-- Every valuation domain is a valuation module over itself. -/
instance _root_.ValuationRing.instIsValuationSelf (R : Type*) [CommRing R] [IsDomain R]
    [ValuationRing R] : Module.IsValuation R R where
  submodule_le_total := (ValuationRing.iff_ideal_total.mp inferInstance).total

/-- If a commutative domain $R$ admits a faithful finitely generated valuation multiplication
module $M$, then $R$ is a valuation ring. -/
theorem IsValuation.valuationRing_of_faithful_multiplication {R M : Type*} [CommRing R]
    [IsDomain R] [AddCommGroup M] [Module R M] [Module.Finite R M] [FaithfulSMul R M]
    [IsMultiplication R M] [IsValuation R M] : ValuationRing R :=
  ValuationRing.iff_ideal_total.mpr ⟨fun I J ↦
    (IsValuation.submodule_le_total (I • (⊤ : Submodule R M)) (J • (⊤ : Submodule R M))).imp
      (fun h ↦ by
        simpa only [Submodule.colon_univ_smul_top_of_faithful] using
          Submodule.colon_mono h (Set.Subset.rfl : (Set.univ : Set M) ⊆ Set.univ))
      (fun h ↦ by
        simpa only [Submodule.colon_univ_smul_top_of_faithful] using
          Submodule.colon_mono h (Set.Subset.rfl : (Set.univ : Set M) ⊆ Set.univ))⟩

end Module

namespace Ideal

private lemma radical_pow_two_of_isPrime {T : Type*} [CommSemiring T] {p : Ideal T}
    (hp : p.IsPrime) : (p ^ 2).radical = p :=
  le_antisymm ((Ideal.radical_mono (Ideal.pow_le_self (n := 2) (by decide))).trans_eq hp.radical)
    fun _ hr ↦ ⟨2, Ideal.pow_mem_pow hr 2⟩

/-- Over any commutative ring, if $I$ is a 2-absorbing ideal, then $(\sqrt{I})^2 \le I$. -/
theorem IsTwoAbsorbing.radical_sq_le {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I.IsTwoAbsorbing) : I.radical ^ 2 ≤ I := by
  have hpow_sq : ∀ n : ℕ, ∀ x : R, x ^ n ∈ I → x ^ 2 ∈ I := fun n ↦
    Nat.strongRecOn n fun k ih x hxk ↦ by
      rcases k with _ | _ | _ | m
      · rw [pow_zero] at hxk; exact mul_one (x ^ 2) ▸ I.mul_mem_left (x ^ 2) hxk
      · rw [pow_one] at hxk; exact sq x ▸ I.mul_mem_left x hxk
      · exact hxk
      · have h3 : x * x * x ^ (m + 1) ∈ I := by
          have heq : x * x * x ^ (m + 1) = x ^ (m + 3) := by ring
          exact heq ▸ hxk
        rcases hI.mul_mem_or h3 with hxx | hxm | hxm
        · exact sq x ▸ hxx
        · exact ih (m + 2) (by omega) x (by simpa only [pow_succ'] using hxm)
        · exact ih (m + 2) (by omega) x (by simpa only [pow_succ'] using hxm)
  have hrad_sq : ∀ x ∈ I.radical, x ^ 2 ∈ I := fun x ⟨n, hxn⟩ ↦ hpow_sq n x hxn
  rw [sq]
  refine Submodule.mul_le.mpr fun x hx y hy ↦ ?_
  have hxy_prod : (x + y) * x * y ∈ I := by
    have heq : (x + y) * x * y = x ^ 2 * y + x * y ^ 2 := by ring
    rw [heq]; exact I.add_mem (I.mul_mem_right y (hrad_sq x hx)) (I.mul_mem_left x (hrad_sq y hy))
  rcases hI.mul_mem_or hxy_prod with h1 | h2 | h3
  · have hsub := I.sub_mem h1 (hrad_sq x hx)
    have heq : (x + y) * x - x ^ 2 = x * y := by ring
    rwa [heq] at hsub
  · have hsub := I.sub_mem h2 (hrad_sq y hy)
    have heq : (x + y) * y - y ^ 2 = x * y := by ring
    rwa [heq] at hsub
  · exact h3

section ValuationRing

variable {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R]

/-- In a valuation ring, the radical of every proper ideal is prime. -/
theorem isPrime_radical_of_valuationRing {I : Ideal R} (hI : I ≠ ⊤) : I.radical.IsPrime := by
  refine ⟨fun htop ↦ hI ?_, fun {a b} hab ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (htop ▸ Submodule.mem_top : (1 : R) ∈ I.radical)
    exact (eq_top_iff_one I).mpr (by simpa only [one_pow] using hn)
  · rcases ValuationRing.dvd_total a b with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · right; obtain ⟨n, hn⟩ := I.radical.mul_mem_right k hab
      exact ⟨2 * n, by have h : (a * k) ^ (2 * n) = (a * (a * k) * k) ^ n := by ring
                       rwa [h]⟩
    · left; obtain ⟨n, hn⟩ := I.radical.mul_mem_right k hab
      exact ⟨2 * n, by have h : (b * k) ^ (2 * n) = (b * k * b * k) ^ n := by ring
                       rwa [h]⟩

private lemma exists_mem_and_sq_dvd_of_mem_sq {I : Ideal R} {x : R} (hx : x ∈ I ^ 2) :
    ∃ t ∈ I, t ^ 2 ∣ x := by
  rw [sq] at hx
  refine Submodule.smul_induction_on hx (fun u hu v hv ↦ ?_)
    (fun _ _ ⟨t₁, ht₁, h₁⟩ ⟨t₂, ht₂, h₂⟩ ↦ ?_)
  · exact (ValuationRing.dvd_total u v).elim (fun ⟨k, hk⟩ ↦ ⟨u, hu, k, by rw [hk]; ring⟩)
      (fun ⟨k, hk⟩ ↦ ⟨v, hv, k, by rw [hk]; ring⟩)
  · exact (ValuationRing.dvd_total t₁ t₂).elim
      (fun h ↦ ⟨t₁, ht₁, dvd_add h₁ ((pow_dvd_pow_of_dvd h 2).trans h₂)⟩)
      (fun h ↦ ⟨t₂, ht₂, dvd_add ((pow_dvd_pow_of_dvd h 2).trans h₁) h₂⟩)

/-- In a valuation ring, the square $p^2$ of any prime ideal $p$ is primary. -/
theorem IsPrime.isPrimary_pow_two_of_valuationRing {p : Ideal R} (hp : p.IsPrime) :
    (p ^ 2).IsPrimary := by
  rw [Ideal.isPrimary_iff, radical_pow_two_of_isPrime hp]
  refine ⟨fun htop ↦ hp.ne_top
    (top_unique (htop.symm.le.trans (Ideal.pow_le_self (n := 2) (by decide)))),
    fun {x y} hxy ↦ or_iff_not_imp_right.mpr fun hy ↦ ?_⟩
  obtain ⟨t, htp, d, hd⟩ := exists_mem_and_sq_dvd_of_mem_sq hxy
  obtain ⟨v, htv⟩ := (ValuationRing.dvd_total t y).resolve_left
    fun ⟨k, hk⟩ ↦ hy (hk ▸ p.mul_mem_right k htp)
  have hvp : v ∈ p := (hp.mem_or_mem (htv ▸ htp)).resolve_left hy
  have heq : x = t * v * d :=
    mul_right_cancel₀ (fun h0 : y = 0 ↦ hy (h0 ▸ p.zero_mem)) (by rw [hd, htv]; ring)
  rw [heq, sq]; exact (p * p).mul_mem_right d (Ideal.mul_mem_mul htp hvp)

/-- In a valuation ring, the square $p^2$ of any prime ideal $p$ is 2-absorbing. -/
theorem IsPrime.pow_two_isTwoAbsorbing_of_valuationRing {p : Ideal R} (hp : p.IsPrime) :
    (p ^ 2).IsTwoAbsorbing := by
  rw [← Submodule.isTwoAbsorbing_iff_idealIsTwoAbsorbing]
  have hpprim : Submodule.IsPPrimary (p ^ 2 : Submodule R R) p := by
    rw [Submodule.isPPrimary_iff, Submodule.colon_univ, radical_pow_two_of_isPrime hp]
    exact ⟨hp.isPrimary_pow_two_of_valuationRing, rfl⟩
  refine hpprim.isTwoAbsorbing_of_pow_le ?_; rw [Submodule.colon_univ]

/-- Badawi's characterization: in a valuation ring, $I$ is 2-absorbing iff $I = p$ or $I = p^2$ for
a prime ideal $p$. -/
theorem isTwoAbsorbing_iff_of_valuationRing {I : Ideal R} :
    I.IsTwoAbsorbing ↔ ∃ p : Ideal R, p.IsPrime ∧ (I = p ∨ I = p ^ 2) := by
  refine ⟨fun hI ↦ ?_, fun ⟨p, hp, h⟩ ↦
    h.elim (fun e ↦ e ▸ hp.isTwoAbsorbing) (fun e ↦ e ▸ hp.pow_two_isTwoAbsorbing_of_valuationRing)⟩
  set p : Ideal R := I.radical
  have hp : p.IsPrime := isPrime_radical_of_valuationRing hI.ne_top
  have hprim : I.IsPrimary := by
    rw [Ideal.isPrimary_iff]
    refine ⟨hI.ne_top, fun {x y} hxy ↦ or_iff_not_imp_right.mpr fun hy ↦ ?_⟩
    have hxp : x ∈ p := (hp.mem_or_mem (Ideal.le_radical hxy)).resolve_right hy
    obtain ⟨u, rfl⟩ := (ValuationRing.dvd_total x y).resolve_left
      fun ⟨k, hk⟩ ↦ hy (hk ▸ p.mul_mem_right k hxp)
    have hyyu : y * y * u ∈ I := (by ring : y * y * u = y * u * y) ▸ hxy
    rcases hI.mul_mem_or hyyu with hyy | hyu | hyu
    · exact (hy (hp.mem_of_pow_mem 2 (sq y ▸ Ideal.le_radical hyy))).elim
    · exact hyu
    · exact hyu
  by_cases hIp : I = p
  · exact ⟨p, hp, Or.inl hIp⟩
  · refine ⟨p, hp, Or.inr (le_antisymm (fun y hy ↦ ?_) hI.radical_sq_le)⟩
    obtain ⟨x, hxp, hxI⟩ := not_le_iff_exists_mem_notMem.mp
      (fun h ↦ hIp (le_antisymm Ideal.le_radical h))
    obtain ⟨b, rfl⟩ := (ValuationRing.dvd_total y x).resolve_left
      fun ⟨k, hk⟩ ↦ hxI (hk ▸ I.mul_mem_right k hy)
    by_cases hbp : b ∈ p
    · exact sq p ▸ Ideal.mul_mem_mul hxp hbp
    · rw [Ideal.isPrimary_iff] at hprim; exact (hxI ((hprim.2 hy).resolve_right hbp)).elim

end ValuationRing
end Ideal

namespace Submodule
section ValuationMultiplicationModule

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [FaithfulSMul R M] [Module.IsMultiplication R M] [Module.IsValuation R M]

/-- In a faithful finite valuation multiplication module, `P.powSubmodule 2` is 2-absorbing for
every prime submodule $P$. -/
theorem IsPrime.powSubmodule_two_isTwoAbsorbing {P : Submodule R M} (hP : P.IsPrime) :
    (P.powSubmodule 2).IsTwoAbsorbing := by
  have : ValuationRing R := Module.IsValuation.valuationRing_of_faithful_multiplication (M := M)
  rw [powSubmodule_def]
  exact isTwoAbsorbing_smul_top_of_isTwoAbsorbing
    hP.isPrime_colon_univ.pow_two_isTwoAbsorbing_of_valuationRing
    ((Module.annihilator_eq_bot.mpr inferInstance).trans_le bot_le)

/-- Any submodule equal to $P$ or `P.powSubmodule 2` for prime $P$ is 2-absorbing. -/
theorem isTwoAbsorbing_of_eq_or_eq_powSubmodule_two {F P : Submodule R M} (hP : P.IsPrime)
    (hF : F = P ∨ F = P.powSubmodule 2) : F.IsTwoAbsorbing :=
  hF.elim (fun h ↦ h ▸ hP.isTwoAbsorbing) (fun h ↦ h ▸ hP.powSubmodule_two_isTwoAbsorbing)

/-- In a faithful finite valuation multiplication module, `F.primeRadical` is prime for $F \neq
\top$. -/
theorem isPrime_primeRadical_of_ne_top {F : Submodule R M} (hF : F ≠ ⊤) :
    F.primeRadical.IsPrime := by
  have : ValuationRing R := Module.IsValuation.valuationRing_of_faithful_multiplication (M := M)
  rw [isPrime_iff_isPrime_colon_univ, colon_univ_primeRadical]
  exact Ideal.isPrime_radical_of_valuationRing (colon_univ_ne_top_iff.mpr hF)

/-- Darani–Soheilnia (primary form): $F$ is 2-absorbing iff $F$ is $p$-primary with $p^2 \cdot \top
\le F$. -/
theorem isTwoAbsorbing_iff_exists_isPPrimary {F : Submodule R M} :
    F.IsTwoAbsorbing ↔ ∃ p : Ideal R, F.IsPPrimary p ∧ (p ^ 2) • (⊤ : Submodule R M) ≤ F := by
  have : ValuationRing R := Module.IsValuation.valuationRing_of_faithful_multiplication (M := M)
  refine ⟨fun hF ↦ ?_, fun ⟨p, hp, hle⟩ ↦ hp.isTwoAbsorbing_of_pow_smul_top_le hle⟩
  obtain ⟨p, hp, hp_or⟩ :=
    Ideal.isTwoAbsorbing_iff_of_valuationRing.mp hF.isTwoAbsorbing_colon_univ
  refine ⟨p, isPPrimary_iff_colon_univ.mpr ?_, ?_⟩
  · rcases hp_or with heq | heq
    · rw [heq, hp.radical]
      exact ⟨(isPrime_iff_isPrimary_and_isSemiprime.mp (isPrime_iff_idealIsPrime.mpr hp)).1, rfl⟩
    · rw [heq]; exact ⟨hp.isPrimary_pow_two_of_valuationRing, Ideal.radical_pow_two_of_isPrime hp⟩
  · have hle_col : p ^ 2 ≤ F.colon Set.univ :=
      hp_or.elim (fun h ↦ h ▸ Ideal.pow_le_self (n := 2) (by decide)) (fun h ↦ h.symm.le)
    exact (smul_mono_left hle_col).trans F.colon_univ_smul_top_le

/-- Darani–Soheilnia (prime-radical form): $F$ is 2-absorbing iff $F \neq \top$ and
$F = \mathrm{rad}_M(F)$ or $F = \mathrm{rad}_M(F)^2$. -/
theorem isTwoAbsorbing_iff_eq_primeRadical_or_powSubmodule_two {F : Submodule R M} :
    F.IsTwoAbsorbing ↔ F ≠ ⊤ ∧ (F = F.primeRadical ∨ F = F.primeRadical.powSubmodule 2) := by
  have : ValuationRing R := Module.IsValuation.valuationRing_of_faithful_multiplication (M := M)
  refine ⟨fun hF ↦ ⟨hF.ne_top, ?_⟩,
    fun ⟨hne, hor⟩ ↦ isTwoAbsorbing_of_eq_or_eq_powSubmodule_two
      (isPrime_primeRadical_of_ne_top hne) hor⟩
  obtain ⟨p, hp, hp_or⟩ :=
    Ideal.isTwoAbsorbing_iff_of_valuationRing.mp hF.isTwoAbsorbing_colon_univ
  have hrad_eq : (F.colon Set.univ).radical = p := hp_or.elim
    (fun h ↦ by rw [h, hp.radical]) (fun h ↦ by rw [h, Ideal.radical_pow_two_of_isPrime hp])
  rcases hp_or with heq | heq
  · left; rw [primeRadical_eq_radical_colon_univ_smul_top, hrad_eq, ← heq, colon_univ_smul_top_eq]
  · right; rw [powSubmodule_def, colon_univ_primeRadical, hrad_eq, ← heq, colon_univ_smul_top_eq]

end ValuationMultiplicationModule
end Submodule

/-! ### Concrete non-triviality and sharpness witnesses over `ℤ_{(2)}` and `ℤ × ℤ` -/

namespace Submodule.IntTwoPrime
/-- Scoped primality instance on $2\mathbb{Z}$. -/
scoped instance instIsPrimeSpanTwoInt : (Ideal.span {(2 : ℤ)}).IsPrime :=
  (PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible).isPrime

/-- Scoped domain instance on $\mathbb{Z}_{(2)}$. -/
scoped instance instIsDomainLocalizationSpanTwoInt :
    IsDomain (Localization.AtPrime (Ideal.span {(2 : ℤ)})) :=
  IsLocalization.isDomain_of_local_atPrime instIsPrimeSpanTwoInt
end Submodule.IntTwoPrime

section ConcreteWitnesses

open scoped Submodule.IntTwoPrime

private lemma isBezout_of_isLocalization {R : Type*} [CommRing R] [IsBezout R]
    (U : Submonoid R) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization U S] : IsBezout S := by
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro x y
  obtain ⟨a, u, rfl⟩ := IsLocalization.exists_mk'_eq U x
  obtain ⟨b, v, rfl⟩ := IsLocalization.exists_mk'_eq U y
  obtain ⟨g, hg⟩ := IsBezout.span_pair_isPrincipal a b
  have hunit : ∀ (r : R) (w : U),
      Ideal.span ({IsLocalization.mk' S r w} : Set S) = Ideal.span {algebraMap R S r} :=
    fun r w ↦ le_antisymm
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (Ideal.mem_span_singleton.mpr
        ⟨IsLocalization.mk' S 1 w, by rw [IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one]⟩))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (Ideal.mem_span_singleton.mpr
        ⟨algebraMap R S (w : R), (IsLocalization.mk'_spec S r w).symm⟩))
  refine ⟨⟨algebraMap R S g, ?_⟩⟩
  rw [Ideal.span_insert, hunit a u, hunit b v, ← Ideal.span_insert, ← Set.image_singleton,
    ← Set.image_insert_eq, ← Ideal.map_span, hg, Ideal.map_span, Set.image_singleton]

/-- The local ring $\mathbb{Z}_{(2)}$ is a valuation domain. -/
theorem Submodule.valuationRing_localization_span_two_int :
    ValuationRing (Localization.AtPrime (Ideal.span {(2 : ℤ)})) := by
  have : IsBezout (Localization.AtPrime (Ideal.span {(2 : ℤ)})) :=
    isBezout_of_isLocalization (Ideal.span {(2 : ℤ)}).primeCompl _
  infer_instance

/-- $\mathbb{Z}_{(2)}$ is a valuation module over itself. -/
theorem Module.isValuation_localization_span_two_int :
    Module.IsValuation (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
      (Localization.AtPrime (Ideal.span {(2 : ℤ)})) := by
  have := Submodule.valuationRing_localization_span_two_int; infer_instance

/-- In $\mathbb{Z}_{(2)}$, the square of the maximal ideal is a 2-absorbing ideal. -/
theorem Submodule.isTwoAbsorbing_maximalIdeal_sq_localization_span_two_int :
    ((IsLocalRing.maximalIdeal
      (Localization.AtPrime (Ideal.span {(2 : ℤ)}))) ^ 2).IsTwoAbsorbing := by
  have := Submodule.valuationRing_localization_span_two_int
  exact (IsLocalRing.maximalIdeal.isMaximal _).isPrime.pow_two_isTwoAbsorbing_of_valuationRing

/-- In $\mathbb{Z}_{(2)}$, the square of the maximal ideal is not prime. -/
theorem Submodule.not_isPrime_maximalIdeal_sq_localization_span_two_int :
    ¬ ((IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)}))) ^ 2).IsPrime := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  set S := Localization.AtPrime (Ideal.span {(2 : ℤ)})
  set t : S := algebraMap ℤ S 2
  set J : Ideal S := Ideal.map (algebraMap ℤ S) (Ideal.span {(2 : ℤ)}) with hJ_def
  have htJ : t ∈ J := Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
  intro hprime
  have ht_mem : t ∈ J ^ 2 := (hprime.mem_or_mem (sq J ▸ Ideal.mul_mem_mul htJ htJ)).elim id id
  have hJ_eq : J ^ 2 = Ideal.span {t ^ 2} := by
    rw [hJ_def, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow]
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hJ_eq ▸ ht_mem)
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq (Ideal.span {(2 : ℤ)}).primeCompl u
  have hb2 : ¬ (2 : ℤ) ∣ (b : ℤ) := fun hdvd ↦ b.property (Ideal.mem_span_singleton.mpr hdvd)
  have hmk : IsLocalization.mk' S 2 (1 : (Ideal.span {(2 : ℤ)}).primeCompl) =
      IsLocalization.mk' S (4 * a) b := by
    calc
      IsLocalization.mk' S 2 (1 : (Ideal.span {(2 : ℤ)}).primeCompl) = t :=
        IsLocalization.mk'_one (M := (Ideal.span {(2 : ℤ)}).primeCompl) S 2
      _ = algebraMap ℤ S 4 * IsLocalization.mk' S a b := by
            rw [hu]; have h4 : (4 : ℤ) = 2 ^ 2 := by decide
            rw [h4, map_pow]
      _ = IsLocalization.mk' S (4 * a) b := IsLocalization.mul_mk'_eq_mk'_of_mul 4 a b
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Ideal.span {(2 : ℤ)}).primeCompl S).mp
    (IsLocalization.mk'_eq_iff_eq.mp hmk)
  have hc2 : ¬ (2 : ℤ) ∣ (c : ℤ) := fun hdvd ↦ c.property (Ideal.mem_span_singleton.mpr hdvd)
  have hdvd : (2 : ℤ) ∣ (c : ℤ) * (b : ℤ) :=
    ⟨(c : ℤ) * a, by simp only [Submonoid.coe_one, one_mul] at hc; linarith⟩
  exact (Int.prime_two.dvd_or_dvd hdvd).elim hc2 hb2

/-- Sharpness witness: in $\mathbb{Z} \times (\mathbb{Z} / 6\mathbb{Z})$, $(\bot : \top) = \bot$
is 2-absorbing in $\mathbb{Z}$, even though $\bot$ is not 2-absorbing. -/
theorem Submodule.isTwoAbsorbing_colon_univ_bot_prod_int_quotient_six :
    ((⊥ : Submodule ℤ (ℤ × (ℤ ⧸ Ideal.span {(6 : ℤ)}))).colon Set.univ).IsTwoAbsorbing := by
  have hbot : (⊥ : Submodule ℤ (ℤ × (ℤ ⧸ Ideal.span {(6 : ℤ)}))).colon Set.univ = ⊥ := by
    rw [← Submodule.prod_bot (R := ℤ), Submodule.colon_univ_prod, Submodule.colon_univ, bot_inf_eq]
  rw [hbot]; exact Ideal.isPrime_bot.isTwoAbsorbing

/-- $\mathbb{Z} \times \mathbb{Z}$ is not a multiplication $\mathbb{Z}$-module. -/
theorem Module.not_isMultiplication_int_prod : ¬ Module.IsMultiplication ℤ (ℤ × ℤ) := by
  intro hmul
  let F : Submodule ℤ (ℤ × ℤ) := (⊤ : Submodule ℤ ℤ).prod (⊥ : Submodule ℤ ℤ)
  have hcol : F.colon Set.univ = ⊥ := by
    rw [Submodule.colon_univ_prod, Submodule.top_colon, Submodule.colon_univ, top_inf_eq]
  have heq := F.colon_univ_smul_top_eq; rw [hcol, Submodule.bot_smul] at heq
  have hmem : ((1 : ℤ), (0 : ℤ)) ∈ F := ⟨Submodule.mem_top, rfl⟩
  rw [← heq, Submodule.mem_bot] at hmem
  exact (one_ne_zero : (1 : ℤ) ≠ 0) (congrArg Prod.fst hmem)

/-- $\mathbb{Z} \times \mathbb{Z}$ is not a valuation $\mathbb{Z}$-module. -/
theorem Module.not_isValuation_int_prod : ¬ Module.IsValuation ℤ (ℤ × ℤ) := by
  intro hval
  rcases hval.submodule_le_total (Submodule.span ℤ {((1 : ℤ), (0 : ℤ))})
    (Submodule.span ℤ {((0 : ℤ), (1 : ℤ))}) with hNK | hKN
  · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hNK (Submodule.mem_span_singleton_self _))
    exact (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa using (congrArg Prod.fst hr).symm)
  · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hKN (Submodule.mem_span_singleton_self _))
    exact (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa using (congrArg Prod.snd hr).symm)
end ConcreteWitnesses
