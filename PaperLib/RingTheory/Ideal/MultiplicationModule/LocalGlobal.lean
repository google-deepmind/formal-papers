module

public import PaperLib.RingTheory.Ideal.MultiplicationModule.Basic

import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.LocalProperties.Submodule

/-!
# Local Cyclicity, Prime/Maximal Descent, Cancellation, and Endomorphism Algebras

Over a commutative local ring $(A, \mathfrak{m})$, Barnard and El-Bast--Smith proved that every
multiplication $A$-module is cyclic **without** any finite-generation assumption on the module, so
every commutative local multiplication ring is a principal ideal ring (hence Noetherian, with
ideals linearly ordered by inclusion). Globally over a commutative ring $R$, finite generation
unlocks three pillars of multiplication-module theory:

1. **Barnard's prime and maximal local-global criterion**: a finitely generated $R$-module $M$ is a
   multiplication $R$-module if and only if $M_{\mathfrak{p}}$ is a multiplication
   $R_{\mathfrak{p}}$-module for every prime ideal $\mathfrak{p}$ of $R$, if and only if
   $M_{\mathfrak{m}}$ is a multiplication $R_{\mathfrak{m}}$-module for every maximal ideal
   $\mathfrak{m}$ of $R$.
2. **El-Bast--Smith cancellation law and lattice isomorphism**: for a finitely generated, faithful
   multiplication $R$-module $M$, scaling $\top$ by ideals reflects order ($I \cdot \top \le
   J \cdot \top \iff I \le J$), inducing an order isomorphism `Ideal R ≃o Submodule R M` via
   $I \mapsto I \cdot \top$ and $N \mapsto (N :_R M)$.
3. **Submodule invariance and endomorphism algebra**: every endomorphism $f \in \mathrm{End}_R(M)$
   of an arbitrary multiplication $R$-module leaves every submodule invariant; when $M$ is finitely
   generated over a commutative ring $R$, the scalar action $R \to \mathrm{End}_R(M)$ is surjective
   with kernel $\mathrm{ann}_R(M)$, inducing a canonical $R$-algebra isomorphism
   $(R \mathbin{/\mkern-5mu/} \mathrm{ann}_R(M)) \simeq_R \mathrm{End}_R(M)$ and making $M$ a
   faithful multiplication $\mathrm{End}_R(M)$-module over a commutative endomorphism ring.
4. **Separation witnesses**: $\prod_{n \in \mathbb{N}} \mathbb{F}_2$ is a non-Noetherian commutative
   multiplication ring, whereas $\mathbb{Z}[X]$ is a Noetherian integral domain (hence has finitely
   many minimal prime ideals) that is not a multiplication ring.

## Main declarations

- `IsMultiplicationModule.maximalIdeal_smul_top_ne_top`,
  `IsMultiplicationModule.exists_span_singleton_eq_top_of_isLocalRing`,
  `IsMultiplicationModule.nonempty_quotientAnnihilator_linearEquiv_of_isLocalRing`,
  `IsMultiplicationModule.nonempty_linearEquiv_self_of_isLocalRing`:
  local cyclicity of multiplication modules over commutative local rings without finite generation.
- `IsMultiplicationRing.isPrincipalIdealRing_of_isLocalRing`,
  `IsMultiplicationRing.isNoetherianRing_of_isLocalRing`,
  `IsPrincipalIdealRing.le_or_ge_of_isLocalRing`:
  every commutative local multiplication ring is a Noetherian principal ideal ring, and ideals of a
  commutative local principal ideal ring form a chain under inclusion.
- `Submodule.localized'_colon_univ`, `Module.localized'_annihilator`,
  `IsLocalizedModule.faithfulSMul_of_finite`,
  `isMultiplicationModule_iff_forall_isPrime_localizedModule`,
  `isMultiplicationModule_iff_forall_isMaximal_localizedModule`:
  localization of full-module colon ideals and annihilators of finitely generated modules, and
  Barnard's prime/maximal local-global criterion.
- `IsMultiplicationModule.smul_top_le_smul_top_iff`,
  `IsMultiplicationModule.smul_top_eq_smul_top_iff`,
  `IsMultiplicationModule.colon_univ_smul_top_eq`,
  `IsMultiplicationModule.idealOrderIsoSubmodule`,
  `IsMultiplicationModule.idealOrderIsoSubmodule_apply`,
  `IsMultiplicationModule.idealOrderIsoSubmodule_symm_apply`:
  El-Bast--Smith cancellation law and the lattice isomorphism `Ideal R ≃o Submodule R M`.
- `IsMultiplicationModule.map_end_le`, `IsMultiplicationModule.end_apply_mem_span_singleton`,
  `Module.ker_toModuleEnd`, `IsMultiplicationModule.toModuleEnd_surjective`,
  `IsMultiplicationModule.quotientAnnihilatorAlgEquivEnd`,
  `IsMultiplicationModule.endRingEquivQuotientAnnihilator`,
  `IsMultiplicationModule.mul_comm_end`, `IsMultiplicationModule.isMultiplicationModule_end`:
  submodule invariance, surjectivity of scalar action, canonical endomorphism algebra/ring
  isomorphisms, commutativity of $\mathrm{End}_R(M)$, and multiplication structure over
  $\mathrm{End}_R(M)$.
- `isMultiplicationRing_nat_arrow_zmod_two`, `not_isNoetherianRing_nat_arrow_zmod_two`,
  `not_isMultiplicationRing_polynomial_int`,
  `isNoetherianRing_and_minimalPrimes_finite_and_not_isMultiplicationRing_polynomial_int`:
  Boolean product and polynomial ring separation witnesses.

## References

* Volodymyr Bavula, *Classification of multiplication modules over multiplication rings with
  finitely many minimal primes*, arXiv:2312.17170 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### Barnard--El-Bast--Smith local cyclicity and local principal ideal rings -/

section LocalCyclicity

private lemma isUnit_one_sub_of_mem_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A]
    {m : A} (hm : m ∈ IsLocalRing.maximalIdeal A) : IsUnit (1 - m) := by
  rw [← IsLocalRing.notMem_maximalIdeal]
  intro h1m
  have h1 : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
    simpa only [sub_add_cancel] using (IsLocalRing.maximalIdeal A).add_mem h1m hm
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
    ((Ideal.eq_top_iff_one (IsLocalRing.maximalIdeal A)).mpr h1)

private lemma exists_mem_smul_eq_of_mem_smul_span_singleton {A N : Type*} [CommSemiring A]
    [AddCommMonoid N] [Module A N] {I : Ideal A} {y z : N}
    (hz : z ∈ I • Submodule.span A {y}) : ∃ a ∈ I, a • y = z := by
  refine Submodule.smul_induction_on hz (fun a ha w hw ↦ ?_)
    fun _ _ ⟨a₁, ha₁, h₁⟩ ⟨a₂, ha₂, h₂⟩ ↦ ⟨a₁ + a₂, I.add_mem ha₁ ha₂, ?_⟩
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨a * r, I.mul_mem_right r ha, mul_smul a r y⟩
  · rw [add_smul, h₁, h₂]

private lemma maximalIdeal_smul_span_singleton_ne_self {A N : Type*} [CommRing A] [IsLocalRing A]
    [AddCommGroup N] [Module A N] {y : N} (hy : y ≠ 0) :
    IsLocalRing.maximalIdeal A • Submodule.span A {y} ≠ Submodule.span A {y} := by
  intro heq
  have hy_mem : y ∈ IsLocalRing.maximalIdeal A • Submodule.span A {y} := by
    rw [heq]
    exact Submodule.mem_span_singleton_self y
  obtain ⟨m, hm, hmy⟩ := exists_mem_smul_eq_of_mem_smul_span_singleton hy_mem
  have hzero : (1 - m) • y = 0 := by
    rw [sub_smul, one_smul, hmy, sub_self]
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_mem_maximalIdeal hm
  apply hy
  have hu_smul : (u : A) • y = 0 := hu ▸ hzero
  simpa only [Units.smul_def, smul_smul, Units.inv_mul, one_smul, smul_zero] using
    congrArg ((↑u⁻¹ : A) • ·) hu_smul

section ModuleOverLocal

variable {A M : Type*} [CommRing A] [IsLocalRing A] [AddCommGroup M] [Module A M]
  [IsMultiplicationModule A M]

/-- Over a commutative local ring `A`, any nontrivial multiplication `A`-module `M` satisfies
`maximalIdeal A • ⊤ ≠ ⊤` (without any finite-generation hypothesis on `M`). -/
theorem IsMultiplicationModule.maximalIdeal_smul_top_ne_top [Nontrivial M] :
    IsLocalRing.maximalIdeal A • (⊤ : Submodule A M) ≠ ⊤ := by
  intro hmM
  obtain ⟨x, hx0⟩ := exists_ne (0 : M)
  let S : Set (Submodule A M) := { P | x ∉ P }
  have hbot : (⊥ : Submodule A M) ∈ S := by
    change x ∉ (⊥ : Submodule A M)
    rwa [Submodule.mem_bot]
  obtain ⟨P, _, hPmax⟩ := zorn_le_nonempty₀ S (fun c hcS hchain P₀ hP₀ ↦ by
    refine ⟨sSup c, ?_, fun Q hQ ↦ le_sSup hQ⟩
    change x ∉ sSup c
    rw [Submodule.mem_sSup_of_directed ⟨P₀, hP₀⟩ hchain.directedOn]
    rintro ⟨Q, hQc, hxQ⟩
    exact hcS hQc hxQ) ⊥ hbot
  have hxP : x ∉ P := hPmax.prop
  let xbar : M ⧸ P := P.mkQ x
  have hxbar0 : xbar ≠ 0 := by
    intro h0
    exact hxP ((Submodule.Quotient.mk_eq_zero P).mp h0)
  have hmQ_top : IsLocalRing.maximalIdeal A • (⊤ : Submodule A (M ⧸ P)) = ⊤ := by
    have htop : (⊤ : Submodule A (M ⧸ P)) = (⊤ : Submodule A M).map P.mkQ := by
      rw [Submodule.map_top, LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective P)]
    rw [htop, ← Submodule.map_smul'', hmM]
  have hmin : ∀ Q : Submodule A (M ⧸ P), Q ≠ ⊥ → xbar ∈ Q := by
    intro Q hQ
    by_contra hxQ
    have hQP : P ≤ Q.comap P.mkQ := fun p hp ↦ by
      rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero P).mpr hp]
      exact Q.zero_mem
    have hcomap_mem : Q.comap P.mkQ ∈ S := hxQ
    have heq : Q.comap P.mkQ = P := le_antisymm (hPmax.le_of_ge hcomap_mem hQP) hQP
    apply hQ
    rw [← Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective P) Q, heq]
    ext z
    simp only [Submodule.mem_map, Submodule.mkQ_apply, Submodule.mem_bot]
    refine ⟨?_, fun hz ↦ ⟨0, P.zero_mem, hz.symm⟩⟩
    rintro ⟨p, hp, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero P).mpr hp
  let C : Submodule A (M ⧸ P) := Submodule.span A {xbar}
  have hC_ne : C ≠ ⊥ := by
    intro hC
    apply hxbar0
    have hxC : xbar ∈ C := Submodule.mem_span_singleton_self xbar
    rwa [hC, Submodule.mem_bot] at hxC
  have hC_simple : ∀ Q : Submodule A (M ⧸ P), Q ≤ C → Q = ⊥ ∨ Q = C := by
    intro Q hQC
    rcases eq_or_ne Q ⊥ with rfl | hQ
    · exact Or.inl rfl
    · exact Or.inr (le_antisymm hQC ((Submodule.span_singleton_le_iff_mem xbar Q).mpr (hmin Q hQ)))
  have hmC : IsLocalRing.maximalIdeal A • C = ⊥ :=
    (hC_simple _ Submodule.smul_le_right).resolve_right
      (maximalIdeal_smul_span_singleton_ne_self hxbar0)
  obtain ⟨J, hJ⟩ := IsMultiplicationModule.exists_smul_top_eq C
  have hexists_by : ∃ b ∈ J, ∃ y : M ⧸ P, b • y ≠ 0 := by
    by_contra! hzero
    apply hC_ne
    rw [hJ, eq_bot_iff]
    exact Submodule.smul_le.mpr fun b hb y _ ↦ by
      rw [Submodule.mem_bot]
      exact hzero b hb y
  obtain ⟨b, hbJ, y, hby0⟩ := hexists_by
  have hb_mem_C : ∀ z : M ⧸ P, b • z ∈ C := fun z ↦ by
    rw [hJ]
    exact Submodule.smul_mem_smul hbJ Submodule.mem_top
  have hspan_by : Submodule.span A {b • y} = C := by
    refine (hC_simple _
      ((Submodule.span_singleton_le_iff_mem (b • y) C).mpr (hb_mem_C y))).resolve_left ?_
    intro hbot_by
    exact hby0 ((Submodule.mem_bot A).mp (hbot_by ▸ Submodule.mem_span_singleton_self (b • y)))
  obtain ⟨L, hL⟩ := IsMultiplicationModule.exists_smul_top_eq (Submodule.span A {y})
  have hby_mem_LC : b • y ∈ L • C := by
    have hyL : y ∈ L • (⊤ : Submodule A (M ⧸ P)) := by
      rw [← hL]
      exact Submodule.mem_span_singleton_self y
    refine Submodule.smul_induction_on hyL (fun l hl z _ ↦ ?_) fun u₁ u₂ h₁ h₂ ↦ ?_
    · rw [smul_comm b l z]
      exact Submodule.smul_mem_smul hl (hb_mem_C z)
    · rw [smul_add]
      exact add_mem h₁ h₂
  have hC_le_LC : C ≤ L • C :=
    hspan_by ▸ (Submodule.span_singleton_le_iff_mem (b • y) (L • C)).mpr hby_mem_LC
  have hL_top : L = ⊤ := by
    by_contra hL_ne
    have hL_le : L ≤ IsLocalRing.maximalIdeal A := IsLocalRing.le_maximalIdeal hL_ne
    have hC_bot : C ≤ ⊥ :=
      hC_le_LC.trans ((Submodule.smul_mono_left hL_le).trans_eq hmC)
    exact hC_ne (le_bot_iff.mp hC_bot)
  have hy_top : Submodule.span A {y} = ⊤ := by
    rw [hL, hL_top, Submodule.top_smul]
  have hy0 : y ≠ 0 := by
    intro rfl
    exact hby0 (smul_zero b)
  apply maximalIdeal_smul_span_singleton_ne_self (A := A) hy0
  rw [hy_top]
  exact hmQ_top

/-- **Barnard--El-Bast--Smith local cyclicity theorem**: over a commutative local ring `A`, every
multiplication `A`-module `M` is cyclic (`∃ x : M, A ∙ x = ⊤`), without any finite-generation
assumption on `M`. -/
theorem IsMultiplicationModule.exists_span_singleton_eq_top_of_isLocalRing :
    ∃ x : M, Submodule.span A {x} = ⊤ := by
  rcases subsingleton_or_nontrivial M with hsub | hnontriv
  · exact ⟨0, Subsingleton.elim _ _⟩
  · have hm_ne := IsMultiplicationModule.maximalIdeal_smul_top_ne_top (A := A) (M := M)
    have hexists_w : ∃ w : M, w ∉ IsLocalRing.maximalIdeal A • (⊤ : Submodule A M) := by
      by_contra! hall
      exact hm_ne (eq_top_iff.mpr fun w _ ↦ hall w)
    obtain ⟨w, hw⟩ := hexists_w
    obtain ⟨I, hI⟩ := IsMultiplicationModule.exists_smul_top_eq (Submodule.span A {w})
    have hI_top : I = ⊤ := by
      by_contra hI_ne
      apply hw
      have hw_mem : w ∈ I • (⊤ : Submodule A M) := by
        rw [← hI]
        exact Submodule.mem_span_singleton_self w
      exact Submodule.smul_mono_left (IsLocalRing.le_maximalIdeal hI_ne) hw_mem
    refine ⟨w, ?_⟩
    rw [hI, hI_top, Submodule.top_smul]

/-- Over a commutative local ring `A`, every multiplication `A`-module `M` is `A`-linearly
isomorphic to `A ⧸ Module.annihilator A M`. -/
theorem IsMultiplicationModule.nonempty_quotientAnnihilator_linearEquiv_of_isLocalRing :
    Nonempty ((A ⧸ Module.annihilator A M) ≃ₗ[A] M) := by
  obtain ⟨x, hx⟩ :=
    IsMultiplicationModule.exists_span_singleton_eq_top_of_isLocalRing (A := A) (M := M)
  let φ : A →ₗ[A] M := LinearMap.toSpanSingleton A M x
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, ← LinearMap.span_singleton_eq_range, hx]
  have hker : LinearMap.ker φ = Module.annihilator A M := by
    ext a
    simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, Module.mem_annihilator, φ]
    refine ⟨fun hax y ↦ ?_, fun ha ↦ ha x⟩
    have hy : y ∈ Submodule.span A {x} := hx.symm ▸ Submodule.mem_top
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_comm a r x, hax, smul_zero]
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)⟩

/-- Over a commutative local ring `A`, every faithful multiplication `A`-module `M` is `A`-linearly
isomorphic to `A`. -/
theorem IsMultiplicationModule.nonempty_linearEquiv_self_of_isLocalRing [FaithfulSMul A M] :
    Nonempty (A ≃ₗ[A] M) := by
  obtain ⟨e⟩ :=
    IsMultiplicationModule.nonempty_quotientAnnihilator_linearEquiv_of_isLocalRing (A := A) (M := M)
  have hann : Module.annihilator A M = ⊥ := Module.annihilator_eq_bot.mpr ‹_›
  exact ⟨(Submodule.quotEquivOfEqBot _ hann).symm.trans e⟩

end ModuleOverLocal

section LocalRing

/-- Every commutative local multiplication ring is a principal ideal ring. -/
theorem IsMultiplicationRing.isPrincipalIdealRing_of_isLocalRing {A : Type*} [CommRing A]
    [IsLocalRing A] [IsMultiplicationRing A] : IsPrincipalIdealRing A where
  principal I := by
    obtain ⟨x, hx⟩ :=
      IsMultiplicationModule.exists_span_singleton_eq_top_of_isLocalRing (A := A) (M := I)
    refine ⟨(x : A), ?_⟩
    have hmap := congrArg (Submodule.map I.subtype) hx
    rw [Submodule.map_span, Set.image_singleton, Submodule.coe_subtype, Submodule.map_top,
      Submodule.range_subtype] at hmap
    exact hmap.symm

/-- Every commutative local multiplication ring is a Noetherian ring. -/
theorem IsMultiplicationRing.isNoetherianRing_of_isLocalRing {A : Type*} [CommRing A]
    [IsLocalRing A] [IsMultiplicationRing A] : IsNoetherianRing A := by
  have : IsPrincipalIdealRing A := IsMultiplicationRing.isPrincipalIdealRing_of_isLocalRing
  exact inferInstance

/-- In a commutative local principal ideal ring `A`, any two ideals are comparable under
inclusion (`I ≤ J ∨ J ≤ I`). -/
theorem IsPrincipalIdealRing.le_or_ge_of_isLocalRing {A : Type*} [CommRing A] [IsLocalRing A]
    [IsPrincipalIdealRing A] (I J : Ideal A) : I ≤ J ∨ J ≤ I := by
  let d : A := Submodule.IsPrincipal.generator (I ⊔ J)
  have hd_span : Ideal.span {d} = I ⊔ J := Ideal.span_singleton_generator (I ⊔ J)
  have hd_mem : d ∈ I ⊔ J := Submodule.IsPrincipal.generator_mem (I ⊔ J)
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hd_mem
  have ha_span : a ∈ Ideal.span {d} := hd_span.symm ▸ Submodule.mem_sup_left ha
  have hb_span : b ∈ Ideal.span {d} := hd_span.symm ▸ Submodule.mem_sup_right hb
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp ha_span
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hb_span
  by_cases hu_unit : IsUnit u
  · obtain ⟨u₀, rfl⟩ := hu_unit
    have hd_eq : d = a * ↑u₀⁻¹ := by
      rw [hu, mul_assoc, Units.mul_inv, mul_one]
    have hdI : d ∈ I := hd_eq ▸ I.mul_mem_right (↑u₀⁻¹) ha
    exact Or.inr (le_sup_right.trans (hd_span ▸ (Ideal.span_singleton_le_iff_mem I).mpr hdI))
  · by_cases hv_unit : IsUnit v
    · obtain ⟨v₀, rfl⟩ := hv_unit
      have hd_eq : d = b * ↑v₀⁻¹ := by
        rw [hv, mul_assoc, Units.mul_inv, mul_one]
      have hdJ : d ∈ J := hd_eq ▸ J.mul_mem_right (↑v₀⁻¹) hb
      exact Or.inl (le_sup_left.trans (hd_span ▸ (Ideal.span_singleton_le_iff_mem J).mpr hdJ))
    · have hu_max : u ∈ IsLocalRing.maximalIdeal A := by
        by_contra hu_not
        exact hu_unit (IsLocalRing.notMem_maximalIdeal.mp hu_not)
      have hv_max : v ∈ IsLocalRing.maximalIdeal A := by
        by_contra hv_not
        exact hv_unit (IsLocalRing.notMem_maximalIdeal.mp hv_not)
      have huv_unit : IsUnit (1 - (u + v)) :=
        isUnit_one_sub_of_mem_maximalIdeal ((IsLocalRing.maximalIdeal A).add_mem hu_max hv_max)
      have hd_mul : d * (1 - (u + v)) = 0 := by
        rw [mul_sub, mul_one, mul_add, ← hu, ← hv, hab, sub_self]
      obtain ⟨w, hw⟩ := huv_unit
      have hd_zero : d = 0 := by
        have hdw : d * (w : A) = 0 := hw ▸ hd_mul
        simpa only [mul_assoc, Units.mul_inv, mul_one, zero_mul] using
          congrArg (· * (↑w⁻¹ : A)) hdw
      rw [hd_zero, Ideal.span_singleton_zero] at hd_span
      exact Or.inl ((le_sup_left.trans hd_span.symm.le).trans bot_le)

end LocalRing

end LocalCyclicity

/-! ### Localization of colon ideals and Barnard's prime/maximal local-global criterion -/

section LocalGlobal

/-- For a finitely generated `R`-module `M` over a commutative semiring `R`, localizing the
full-module colon ideal `N.colon Set.univ` at a multiplicative submonoid `U` commutes with taking
the full-module colon ideal in the localized module. -/
theorem Submodule.localized'_colon_univ {R M M' : Type*} (S : Type*) [CommSemiring R]
    [CommSemiring S] [Algebra R S] (U : Submonoid R) [IsLocalization U S] [AddCommMonoid M]
    [AddCommMonoid M'] [Module R M] [Module R M'] [Module S M'] [IsScalarTower R S M']
    (f : M →ₗ[R] M') [IsLocalizedModule U f] [Module.Finite R M] (N : Submodule R M) :
    (N.colon Set.univ).localized' S U (Algebra.linearMap R S) =
      (N.localized' S U f).colon Set.univ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨r, hr, u, rfl⟩
    rw [Submodule.mem_colon]
    intro y _
    obtain ⟨⟨m, v⟩, rfl⟩ := IsLocalizedModule.mk'_surjective U f y
    refine ⟨r • m, Submodule.mem_colon.mp hr m (Set.mem_univ m), u * v, ?_⟩
    dsimp only [Function.uncurry_apply_pair]
    rw [← IsLocalizedModule.mk'_smul_mk' S, IsLocalization.mk'_eq_mk']
  · obtain ⟨s, hs⟩ := ‹Module.Finite R M›
    intro z hz
    obtain ⟨⟨r, u⟩, rfl⟩ := IsLocalization.mk'_surjective U z
    have hmem_s : ∀ x : s, ∃ t : U, ((t : R) * r) • (x : M) ∈ N := by
      intro x
      have hzf : IsLocalization.mk' S r u • f (x : M) ∈ N.localized' S U f :=
        Submodule.mem_colon.mp hz (f (x : M)) (Set.mem_univ _)
      have hrf : f (r • (x : M)) ∈ N.localized' S U f := by
        have hmul : algebraMap R S (u : R) • (IsLocalization.mk' S r u • f (x : M)) =
            f (r • (x : M)) := by
          rw [← mul_smul, IsLocalization.mk'_spec' S r u, algebraMap_smul, LinearMap.map_smul]
        rw [← hmul]
        exact (N.localized' S U f).smul_mem _ hzf
      obtain ⟨n, hn, v, hnv⟩ := hrf
      rw [← IsLocalizedModule.mk'_one U f (r • (x : M)), IsLocalizedModule.mk'_eq_mk'_iff] at hnv
      obtain ⟨w, hw⟩ := hnv
      refine ⟨w * v, ?_⟩
      have hwn : ((w * v : U) : R) • (r • (x : M)) = (w : R) • n := by
        rw [Submonoid.coe_mul, mul_smul]
        simpa only [Submonoid.smul_def, one_smul] using hw
      rw [mul_smul, hwn]
      exact N.smul_mem (w : R) hn
    choose t ht using hmem_s
    let t_prod : U := ∏ x ∈ s.attach, t x
    have htr_colon : (t_prod : R) * r ∈ N.colon Set.univ := by
      have hspan_univ : (Submodule.span R (s : Set M) : Set M) = Set.univ := by
        rw [hs, Submodule.top_coe]
      rw [← hspan_univ, Submodule.colon_span, Submodule.mem_colon]
      intro x hx
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem t (Finset.mem_attach s ⟨x, hx⟩)
      have hcR : (t_prod : R) * r = (c : R) * ((t ⟨x, hx⟩ : R) * r) := by
        have hval : (t_prod : R) = (t ⟨x, hx⟩ : R) * (c : R) := congrArg Subtype.val hc
        rw [hval, mul_comm (t ⟨x, hx⟩ : R) (c : R), mul_assoc]
      rw [hcR, mul_smul]
      exact N.smul_mem (c : R) (ht ⟨x, hx⟩)
    refine ⟨(t_prod : R) * r, htr_colon, t_prod * u, ?_⟩
    dsimp only
    rw [IsLocalization.mk'_eq_mk']
    exact IsLocalizedModule.mk'_cancel_left _ _ _ _

/-- For a finitely generated `R`-module `M` over a commutative semiring `R`, localizing the module
annihilator `Module.annihilator R M` at `U` yields the annihilator `Module.annihilator S M'` of the
localized module. -/
theorem Module.localized'_annihilator {R M M' : Type*} (S : Type*) [CommSemiring R]
    [CommSemiring S] [Algebra R S] (U : Submonoid R) [IsLocalization U S] [AddCommMonoid M]
    [AddCommMonoid M'] [Module R M] [Module R M'] [Module S M'] [IsScalarTower R S M']
    (f : M →ₗ[R] M') [IsLocalizedModule U f] [Module.Finite R M] :
    (Module.annihilator R M).localized' S U (Algebra.linearMap R S) = Module.annihilator S M' := by
  have hbot₁ : (⊥ : Submodule R M).colon Set.univ = Module.annihilator R M := by
    rw [← Submodule.top_coe (R := R) (M := M), Submodule.bot_colon, Submodule.annihilator_top]
  have hbot₂ : (⊥ : Submodule S M').colon Set.univ = Module.annihilator S M' := by
    rw [← Submodule.top_coe (R := S) (M := M'), Submodule.bot_colon, Submodule.annihilator_top]
  rw [← hbot₁, Submodule.localized'_colon_univ S U f ⊥, Submodule.localized'_bot, hbot₂]

/-- Localization preserves faithfulness of finitely generated modules over commutative rings. -/
theorem IsLocalizedModule.faithfulSMul_of_finite {R M M' : Type*} (S : Type*) [CommRing R]
    [CommRing S] [Algebra R S] (U : Submonoid R) [IsLocalization U S] [AddCommGroup M]
    [AddCommGroup M'] [Module R M] [Module R M'] [Module S M'] [IsScalarTower R S M']
    (f : M →ₗ[R] M') [IsLocalizedModule U f] [Module.Finite R M] [FaithfulSMul R M] :
    FaithfulSMul S M' := by
  rw [← Module.annihilator_eq_bot, ← Module.localized'_annihilator S U f,
    Module.annihilator_eq_bot.mpr ‹_›, Submodule.localized'_bot]

/-- **Barnard's maximal local-global criterion**: a finitely generated module `M` over a commutative
ring `R` is a multiplication `R`-module if and only if `LocalizedModule m.primeCompl M` is a
multiplication `(Localization.AtPrime m)`-module for every maximal ideal `m` of `R`. -/
theorem isMultiplicationModule_iff_forall_isMaximal_localizedModule {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsMultiplicationModule R M ↔
      ∀ (m : Ideal R) [m.IsMaximal],
        IsMultiplicationModule (Localization.AtPrime m) (LocalizedModule m.primeCompl M) := by
  refine ⟨fun _ m _ ↦ inferInstance, fun h ↦ ?_⟩
  rw [isMultiplicationModule_iff_colon_univ_smul_top]
  intro N
  refine Submodule.eq_of_localization_maximal
    (fun m _ ↦ Localization.AtPrime m)
    (fun m _ ↦ LocalizedModule m.primeCompl M)
    (fun m _ ↦ LocalizedModule.mkLinearMap m.primeCompl M)
    fun m hm ↦ ?_
  have hm_mult := h m
  rw [Submodule.localized'_smul,
    Submodule.localized'_colon_univ _ _ (LocalizedModule.mkLinearMap m.primeCompl M),
    Submodule.localized'_top]
  exact IsMultiplicationModule.colon_univ_smul_top _

/-- **Barnard's prime local-global criterion**: a finitely generated module `M` over a commutative
ring `R` is a multiplication `R`-module if and only if `LocalizedModule p.primeCompl M` is a
multiplication `(Localization.AtPrime p)`-module for every prime ideal `p` of `R`. -/
theorem isMultiplicationModule_iff_forall_isPrime_localizedModule {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsMultiplicationModule R M ↔
      ∀ (p : Ideal R) [p.IsPrime],
        IsMultiplicationModule (Localization.AtPrime p) (LocalizedModule p.primeCompl M) :=
  ⟨fun _ _ _ ↦ inferInstance, fun h ↦
    isMultiplicationModule_iff_forall_isMaximal_localizedModule.mpr fun m _ ↦ h m⟩

end LocalGlobal

/-! ### El-Bast--Smith cancellation law and ideal-submodule lattice isomorphism -/

section Cancellation

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [FaithfulSMul R M] [IsMultiplicationModule R M]

/-- **El-Bast--Smith cancellation law (order form)**: for a finitely generated, faithful
multiplication module `M` over a commutative ring `R` and ideals `I, J` of `R`,
`I • ⊤ ≤ J • ⊤ ↔ I ≤ J`. -/
@[simp, grind =]
theorem IsMultiplicationModule.smul_top_le_smul_top_iff {I J : Ideal R} :
    I • (⊤ : Submodule R M) ≤ J • (⊤ : Submodule R M) ↔ I ≤ J := by
  refine ⟨fun h ↦ ?_, Submodule.smul_mono_left⟩
  refine Submodule.le_of_localization_maximal
    (fun m _ ↦ Localization.AtPrime m)
    (fun m _ ↦ Algebra.linearMap R (Localization.AtPrime m))
    fun m hm ↦ ?_
  let Rₘ := Localization.AtPrime m
  let Mₘ := LocalizedModule m.primeCompl M
  let fₘ := LocalizedModule.mkLinearMap m.primeCompl M
  have hfaith : FaithfulSMul Rₘ Mₘ :=
    IsLocalizedModule.faithfulSMul_of_finite Rₘ m.primeCompl fₘ
  obtain ⟨e⟩ := IsMultiplicationModule.nonempty_linearEquiv_self_of_isLocalRing (A := Rₘ) (M := Mₘ)
  have hloc : (I • (⊤ : Submodule R M)).localized' Rₘ m.primeCompl fₘ ≤
      (J • (⊤ : Submodule R M)).localized' Rₘ m.primeCompl fₘ :=
    (Submodule.localized'gi Rₘ m.primeCompl fₘ).gc.monotone_l h
  rw [Submodule.localized'_smul, Submodule.localized'_smul, Submodule.localized'_top] at hloc
  have hmap : ∀ K : Ideal Rₘ,
      (K • (⊤ : Submodule Rₘ Mₘ)).map e.symm.toLinearMap = K := by
    intro K
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range, Ideal.smul_eq_mul,
      Ideal.mul_top]
  have hle_Rₘ : I.localized' Rₘ m.primeCompl (Algebra.linearMap R Rₘ) ≤
      J.localized' Rₘ m.primeCompl (Algebra.linearMap R Rₘ) := by
    rw [← hmap (I.localized' Rₘ m.primeCompl _), ← hmap (J.localized' Rₘ m.primeCompl _)]
    exact Submodule.map_mono hloc
  exact fun x hx ↦ hle_Rₘ hx

/-- **El-Bast--Smith cancellation law (equality form)**: for a finitely generated, faithful
multiplication module `M` over a commutative ring `R` and ideals `I, J` of `R`,
`I • ⊤ = J • ⊤ ↔ I = J`. -/
@[simp, grind =]
theorem IsMultiplicationModule.smul_top_eq_smul_top_iff {I J : Ideal R} :
    I • (⊤ : Submodule R M) = J • (⊤ : Submodule R M) ↔ I = J := by
  simp only [le_antisymm_iff, IsMultiplicationModule.smul_top_le_smul_top_iff]

/-- For a finitely generated, faithful multiplication module `M` over a commutative ring `R`, the
full-module colon ideal `(I • ⊤).colon Set.univ` recovers `I` for every ideal `I` of `R`. -/
@[simp, grind =]
theorem IsMultiplicationModule.colon_univ_smul_top_eq (I : Ideal R) :
    (I • (⊤ : Submodule R M)).colon Set.univ = I :=
  IsMultiplicationModule.smul_top_eq_smul_top_iff.mp
    (IsMultiplicationModule.colon_univ_smul_top (I • (⊤ : Submodule R M)))

end Cancellation

section OrderIso

/-- For a finitely generated, faithful multiplication module `M` over a commutative ring `R`, the
map `I ↦ I • ⊤` with inverse `N ↦ N.colon Set.univ` is an order isomorphism from the ideal lattice
`Ideal R` onto the submodule lattice `Submodule R M`. -/
noncomputable def IsMultiplicationModule.idealOrderIsoSubmodule (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [FaithfulSMul R M]
    [IsMultiplicationModule R M] : Ideal R ≃o Submodule R M where
  toFun I := I • ⊤
  invFun N := N.colon Set.univ
  left_inv := IsMultiplicationModule.colon_univ_smul_top_eq
  right_inv := IsMultiplicationModule.colon_univ_smul_top
  map_rel_iff' := IsMultiplicationModule.smul_top_le_smul_top_iff

/-- Evaluating `IsMultiplicationModule.idealOrderIsoSubmodule R M` on an ideal `I` gives `I • ⊤`. -/
@[simp, grind =]
theorem IsMultiplicationModule.idealOrderIsoSubmodule_apply {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [FaithfulSMul R M]
    [IsMultiplicationModule R M] (I : Ideal R) :
    IsMultiplicationModule.idealOrderIsoSubmodule R M I = I • (⊤ : Submodule R M) := by
  rfl

/-- Evaluating `(IsMultiplicationModule.idealOrderIsoSubmodule R M).symm` on a submodule `N` gives
`N.colon Set.univ`. -/
@[simp, grind =]
theorem IsMultiplicationModule.idealOrderIsoSubmodule_symm_apply {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [FaithfulSMul R M]
    [IsMultiplicationModule R M] (N : Submodule R M) :
    (IsMultiplicationModule.idealOrderIsoSubmodule R M).symm N = N.colon Set.univ := by
  rfl

end OrderIso

/-! ### Submodule invariance and the endomorphism algebra -/

section SubmoduleInvariance

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [IsMultiplicationModule R M]

/-- Every `R`-linear endomorphism `f` of a multiplication `R`-module `M` maps every submodule `N`
of `M` into `N` (without any finite-generation or commutativity assumption). -/
theorem IsMultiplicationModule.map_end_le (f : Module.End R M) (N : Submodule R M) :
    N.map f ≤ N := by
  obtain ⟨I, hI⟩ := IsMultiplicationModule.exists_smul_top_eq N
  rw [hI, Submodule.map_smul'']
  exact Submodule.smul_mono le_rfl le_top

/-- Every `R`-linear endomorphism `f` of a multiplication `R`-module `M` sends each element `x`
into its cyclic submodule `R ∙ x`. -/
theorem IsMultiplicationModule.end_apply_mem_span_singleton (f : Module.End R M) (x : M) :
    f x ∈ Submodule.span R {x} :=
  IsMultiplicationModule.map_end_le f (Submodule.span R {x})
    (Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self x))

end SubmoduleInvariance

/-- The kernel of the scalar-action ring homomorphism `Module.toModuleEnd R M` equals the
annihilator `Module.annihilator S M`. -/
@[simp, grind =]
theorem Module.ker_toModuleEnd (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]
    {S : Type*} [Semiring S] [Module S M] [SMulCommClass S R M] :
    RingHom.ker (Module.toModuleEnd R (S := S) M) = Module.annihilator S M := by
  ext s
  simp [Module.mem_annihilator, LinearMap.ext_iff]

section EndomorphismAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [IsMultiplicationModule R M]

/-- For a finitely generated multiplication module `M` over a commutative ring `R`, the scalar
action `Module.toModuleEnd R M : R →+* Module.End R M` is surjective. -/
theorem IsMultiplicationModule.toModuleEnd_surjective :
    Function.Surjective (Module.toModuleEnd R (S := R) M) := by
  intro f
  obtain ⟨s, hs⟩ := ‹Module.Finite R M›
  let J : Ideal R := ⨆ x ∈ s, (Submodule.span R {x}).colon Set.univ
  have htop_le : (⊤ : Submodule R M) ≤ J • (⊤ : Submodule R M) := by
    have hJ_smul : J • (⊤ : Submodule R M) = ⨆ x ∈ s, Submodule.span R {x} := by
      simp_rw [J, Submodule.iSup_smul, IsMultiplicationModule.colon_univ_smul_top]
    rw [hJ_smul, ← hs, Submodule.span_le]
    intro x hx
    exact Submodule.mem_iSup_of_mem x
      (Submodule.mem_iSup_of_mem hx (Submodule.mem_span_singleton_self x))
  obtain ⟨u, huJ, hu_smul⟩ :=
    Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul J ⊤ Module.Finite.fg_top htop_le
  have hexists_scalar : ∀ v ∈ J, ∃ r : R, ∀ y : M, f (v • y) = r • y := by
    intro v hv
    refine Submodule.iSup_induction
      (fun x : M ↦ ⨆ (_ : x ∈ s), (Submodule.span R {x}).colon Set.univ)
      (motive := fun w ↦ ∃ r : R, ∀ y : M, f (w • y) = r • y) hv
      (fun x w hw ↦ ?_) ⟨0, fun y ↦ ?_⟩
      fun w₁ w₂ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦ ⟨r₁ + r₂, fun y ↦ ?_⟩
    · refine Submodule.iSup_induction (fun _ : x ∈ s ↦ (Submodule.span R {x}).colon Set.univ)
        (motive := fun w' ↦ ∃ r : R, ∀ y : M, f (w' • y) = r • y) hw
        (fun _ w' hw' ↦ ?_) ⟨0, fun y ↦ ?_⟩
        fun u₁ u₂ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ ↦ ⟨a₁ + a₂, fun y ↦ ?_⟩
      · obtain ⟨c, hc⟩ :=
          Submodule.mem_span_singleton.mp (IsMultiplicationModule.end_apply_mem_span_singleton f x)
        refine ⟨c * w', fun y ↦ ?_⟩
        obtain ⟨d, hd⟩ :=
          Submodule.mem_span_singleton.mp (Submodule.mem_colon.mp hw' y (Set.mem_univ y))
        rw [← hd, map_smul, ← hc, smul_comm d c x, hd, mul_smul]
      · rw [zero_smul, map_zero]
      · rw [add_smul, map_add, ha₁, ha₂, add_smul]
    · rw [zero_smul, map_zero]
    · rw [add_smul, map_add, hr₁, hr₂, add_smul]
  obtain ⟨r, hr⟩ := hexists_scalar u huJ
  refine ⟨r, LinearMap.ext fun y ↦ ?_⟩
  change r • y = f y
  rw [← hr y, hu_smul y Submodule.mem_top]

variable (R M) in
/-- For a finitely generated multiplication module `M` over a commutative ring `R`, the canonical
`R`-algebra isomorphism `(R ⧸ Module.annihilator R M) ≃ₐ[R] Module.End R M` induced by the scalar
action. -/
noncomputable def IsMultiplicationModule.quotientAnnihilatorAlgEquivEnd :
    (R ⧸ Module.annihilator R M) ≃ₐ[R] Module.End R M :=
  AlgEquiv.ofBijective
    (Ideal.Quotient.liftₐ (Module.annihilator R M) (Algebra.ofId R (Module.End R M)) fun r hr ↦
      LinearMap.ext fun m ↦ Module.mem_annihilator.mp hr m)
    ⟨fun q₁ q₂ hq ↦ by
      obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
      obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
      rw [Ideal.Quotient.eq]
      refine Module.mem_annihilator.mpr fun m ↦ ?_
      have hm : (r₁ - r₂) • m = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact LinearMap.congr_fun hq m
      exact hm,
    fun f ↦ by
      obtain ⟨r, rfl⟩ := IsMultiplicationModule.toModuleEnd_surjective (R := R) (M := M) f
      exact ⟨Ideal.Quotient.mk (Module.annihilator R M) r, rfl⟩⟩

/-- Evaluating `IsMultiplicationModule.quotientAnnihilatorAlgEquivEnd R M` on the residue class of
`r : R` gives `Module.toModuleEnd R M r`. -/
@[simp, grind =]
theorem IsMultiplicationModule.quotientAnnihilatorAlgEquivEnd_apply (r : R) :
    IsMultiplicationModule.quotientAnnihilatorAlgEquivEnd R M
        (Ideal.Quotient.mk (Module.annihilator R M) r) =
      Module.toModuleEnd R (S := R) M r := by
  rfl

/-- Evaluating `(IsMultiplicationModule.quotientAnnihilatorAlgEquivEnd R M).symm` on
`DistribSMul.toLinearMap R M r` recovers the class of `r` modulo `Module.annihilator R M`. -/
@[simp, grind =]
theorem IsMultiplicationModule.quotientAnnihilatorAlgEquivEnd_symm_apply (r : R) :
    (IsMultiplicationModule.quotientAnnihilatorAlgEquivEnd R M).symm
        (DistribSMul.toLinearMap R M r) =
      Ideal.Quotient.mk (Module.annihilator R M) r := by
  apply (IsMultiplicationModule.quotientAnnihilatorAlgEquivEnd R M).injective
  rw [AlgEquiv.apply_symm_apply, IsMultiplicationModule.quotientAnnihilatorAlgEquivEnd_apply]
  rfl

variable (R M) in
/-- For a finitely generated multiplication module `M` over a commutative ring `R`, the canonical
ring isomorphism `Module.End R M ≃+* R ⧸ Module.annihilator R M` inverse to scalar action. -/
noncomputable def IsMultiplicationModule.endRingEquivQuotientAnnihilator :
    Module.End R M ≃+* R ⧸ Module.annihilator R M :=
  (IsMultiplicationModule.quotientAnnihilatorAlgEquivEnd R M).symm.toRingEquiv

/-- Evaluating `IsMultiplicationModule.endRingEquivQuotientAnnihilator R M` on
`DistribSMul.toLinearMap R M r` gives the residue class of `r` modulo `Module.annihilator R M`. -/
@[simp, grind =]
theorem IsMultiplicationModule.endRingEquivQuotientAnnihilator_apply (r : R) :
    IsMultiplicationModule.endRingEquivQuotientAnnihilator R M
        (DistribSMul.toLinearMap R M r) =
      Ideal.Quotient.mk (Module.annihilator R M) r := by
  exact IsMultiplicationModule.quotientAnnihilatorAlgEquivEnd_symm_apply r

/-- Evaluating `(IsMultiplicationModule.endRingEquivQuotientAnnihilator R M).symm` on the residue
class of `r : R` gives `Module.toModuleEnd R M r`. -/
@[simp, grind =]
theorem IsMultiplicationModule.endRingEquivQuotientAnnihilator_symm_apply (r : R) :
    (IsMultiplicationModule.endRingEquivQuotientAnnihilator R M).symm
        (Ideal.Quotient.mk (Module.annihilator R M) r) =
      Module.toModuleEnd R (S := R) M r := by
  rfl

/-- The endomorphism ring `Module.End R M` of a finitely generated multiplication module `M` over a
commutative ring `R` is commutative. -/
theorem IsMultiplicationModule.mul_comm_end (f g : Module.End R M) :
    f * g = g * f := by
  obtain ⟨r, rfl⟩ := IsMultiplicationModule.toModuleEnd_surjective (R := R) (M := M) f
  obtain ⟨s, rfl⟩ := IsMultiplicationModule.toModuleEnd_surjective (R := R) (M := M) g
  rw [← map_mul, mul_comm r s, map_mul]

/-- Any finitely generated multiplication module `M` over a commutative ring `R` is a
multiplication `(Module.End R M)`-module (in addition to being faithful via
`Module.End.apply_faithfulSMul`). -/
theorem IsMultiplicationModule.isMultiplicationModule_end :
    IsMultiplicationModule (Module.End R M) M :=
  (RingHom.isMultiplicationModule_iff_of_surjective
    (f := Module.toModuleEnd R (S := R) M)
    IsMultiplicationModule.toModuleEnd_surjective
    fun _ _ ↦ rfl).mp ‹_›

end EndomorphismAlgebra

/-! ### Separation witnesses: Boolean infinite products and integer polynomials -/

section SeparationExamples

private lemma zmod_two_mul_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

/-- The infinite Boolean product ring `ℕ → ZMod 2` is a commutative multiplication ring. -/
theorem isMultiplicationRing_nat_arrow_zmod_two :
    IsMultiplicationRing (ℕ → ZMod 2) := by
  refine isMultiplicationRing_iff.mpr fun {I J} hJI ↦ ⟨J, ?_⟩
  refine le_antisymm (fun x hx ↦ ?_) Ideal.mul_le_left
  have hx_idem : x * x = x := by
    ext n
    exact zmod_two_mul_self (x n)
  rw [← hx_idem]
  exact Ideal.mul_mem_mul hx (hJI hx)

/-- The infinite Boolean product ring `ℕ → ZMod 2` is not a Noetherian ring. -/
theorem not_isNoetherianRing_nat_arrow_zmod_two :
    ¬ IsNoetherianRing (ℕ → ZMod 2) := by
  intro hnoeth
  let tailZeroIdeal : ℕ → Ideal (ℕ → ZMod 2) := fun k ↦
    { carrier := { f | ∀ n ≥ k, f n = 0 }
      add_mem' := fun {f g} hf hg n hn ↦ by
        change f n + g n = 0
        rw [hf n hn, hg n hn, add_zero]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c {f} hf n hn ↦ by
        change c n * f n = 0
        rw [hf n hn, mul_zero] }
  have hmono : Monotone tailZeroIdeal := fun j k hjk f hf n hn ↦ hf n (hjk.trans hn)
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.mpr hnoeth ⟨tailZeroIdeal, hmono⟩
  let e : ℕ → ZMod 2 := fun n ↦ if n = m then 1 else 0
  have he_succ : e ∈ tailZeroIdeal (m + 1) := fun n hn ↦ by
    simp [e, Nat.ne_of_gt hn]
  have he_m : e ∈ tailZeroIdeal m := by
    have heq : tailZeroIdeal (m + 1) = tailZeroIdeal m := (hm (m + 1) (Nat.le_succ m)).symm
    exact heq ▸ he_succ
  have h10 : (1 : ZMod 2) = 0 := by
    simpa only [e, ↓reduceIte] using he_m m le_rfl
  exact one_ne_zero h10

/-- The polynomial ring `Polynomial ℤ` is not a multiplication ring. -/
theorem not_isMultiplicationRing_polynomial_int :
    ¬ IsMultiplicationRing (Polynomial ℤ) := by
  intro hmult
  let J : Ideal (Polynomial ℤ) := Ideal.span {(2 : Polynomial ℤ)}
  let I : Ideal (Polynomial ℤ) := Ideal.span {(2 : Polynomial ℤ), Polynomial.X}
  have hJI : J ≤ I :=
    Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert (2 : Polynomial ℤ) _))
  obtain ⟨K, hK⟩ := IsMultiplicationRing.exists_mul_eq_of_le hJI
  have hK_even : ∀ p ∈ K, (2 : ℤ) ∣ p.coeff 0 := by
    intro p hp
    have hX : Polynomial.X ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have hpX : p * Polynomial.X ∈ J := by
      rw [hK]
      exact Ideal.mul_mem_mul hp hX
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hpX
    refine ⟨q.coeff 1, ?_⟩
    have hcoeff := congrArg (fun f : Polynomial ℤ ↦ f.coeff 1) hq
    simpa only [Polynomial.coeff_mul_X, Polynomial.coeff_ofNat_mul] using hcoeff
  have hI_even : ∀ g ∈ I, (2 : ℤ) ∣ g.coeff 0 := by
    intro g hg
    refine Submodule.span_induction (fun f hf ↦ ?_) (by simp)
      (fun f₁ f₂ _ _ h₁ h₂ ↦ ?_) (fun r f _ hf ↦ ?_) hg
    · rcases Set.mem_insert_iff.mp hf with rfl | hX
      · simp
      · rw [Set.mem_singleton_iff.mp hX]
        simp
    · rw [Polynomial.coeff_add]
      exact dvd_add h₁ h₂
    · rw [smul_eq_mul, Polynomial.mul_coeff_zero]
      exact dvd_mul_of_dvd_right hf (r.coeff 0)
  have hKI_four : ∀ h ∈ K * I, (4 : ℤ) ∣ h.coeff 0 := by
    intro h hh
    refine Submodule.mul_induction_on hh (fun p hp g hg ↦ ?_) fun h₁ h₂ hh₁ hh₂ ↦ ?_
    · rw [Polynomial.mul_coeff_zero]
      exact mul_dvd_mul (hK_even p hp) (hI_even g hg)
    · rw [Polynomial.coeff_add]
      exact dvd_add hh₁ hh₂
  have h2_mem : (2 : Polynomial ℤ) ∈ K * I := hK ▸ Ideal.mem_span_singleton_self 2
  have h4_dvd_2 : (4 : ℤ) ∣ 2 := by
    simpa using hKI_four 2 h2_mem
  omega

/-- The polynomial ring `Polynomial ℤ` is a Noetherian ring with finitely many minimal prime ideals,
yet is not a multiplication ring (showing that the converse of Mott's theorem fails without the
multiplication-ring hypothesis). -/
theorem isNoetherianRing_and_minimalPrimes_finite_and_not_isMultiplicationRing_polynomial_int :
    IsNoetherianRing (Polynomial ℤ) ∧
      (minimalPrimes (Polynomial ℤ)).Finite ∧
      ¬ IsMultiplicationRing (Polynomial ℤ) :=
  ⟨inferInstance,
    minimalPrimes.finite_of_isNoetherianRing (Polynomial ℤ),
    not_isMultiplicationRing_polynomial_int⟩

end SeparationExamples

end PaperLib
