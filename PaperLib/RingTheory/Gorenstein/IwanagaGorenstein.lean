module

public import PaperLib.RingTheory.BigCohenMacaulay.SystemOfParameters
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.IwanagaGorenstein

import PaperLib.RingTheory.Depth.Gorenstein
import PaperLib.RingTheory.Gorenstein.Ischebeck
import Mathlib.RingTheory.LocalProperties.InjectiveDimension
import TauCeti.RingTheory.Localization.PrincipalIdealRing
import TauCeti.RingTheory.Noetherian.MulOpposite

/-!
# Iwanaga–Gorenstein Rings, Bass's Theorem, and Regular Quotient Transfer

Building on `TauCeti.IsIwanagaGorenstein` and `PaperLib.RingTheory.Gorenstein.Ischebeck`, this
module establishes permanence properties (ring isomorphism, localization, principal ideal domains),
Bass's Cohen–Macaulay theorem (`injdim R = depth R = dim R`), Rees $\mathrm{Ext}$ shift, local
regular-element quotient transfer, and concrete witnesses over `ZMod 4` and `ℤ_{(2)}`.

## Main declarations

- `RingEquiv.isIwanagaGorenstein`, `RingEquiv.isIwanagaGorenstein_iff`,
  `TauCeti.isIwanagaGorenstein_commRing_iff`, `TauCeti.IsIwanagaGorenstein.localization`,
  `TauCeti.IsIwanagaGorenstein.of_isLocalization`,
  `TauCeti.IsIwanagaGorenstein.of_isPrincipalIdealRing`: invariance, localization, and PIDs.
- `TauCeti.IsIwanagaGorenstein.injectiveDimension_eq_depth`,
  `TauCeti.IsIwanagaGorenstein.isCohenMacaulayModule_self`,
  `TauCeti.IsIwanagaGorenstein.isCohenMacaulay`,
  `TauCeti.IsIwanagaGorenstein.injectiveDimension_eq_ringKrullDim`,
  `TauCeti.isIwanagaGorenstein_iff_injective_self`: Bass's theorem and Artinian local criterion.
- `ModuleCat.subsingleton_ext_quotient_span_singleton_iff`,
  `ModuleCat.hasInjectiveDimensionLE_quotient_span_singleton_iff`,
  `TauCeti.isIwanagaGorenstein_iff_quotient_span_singleton`: Rees shift and regular quotients.

## References

* C. Bakkari, S. Kabbaj, N. Mahdou, *Trivial extensions defined by Prufer conditions*,
  arXiv:0808.0275 (2008) (source licensed under CC BY 3.0).
-/

public section

universe u v

section PermanenceAndPID

open CategoryTheory Abelian

section RingEquiv

variable {A : Type u} {B : Type v} [Ring A] [Ring B]

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
private def opRegularSemilinearEquiv (e : A ≃+* B) :
    (ModuleCat.of Aᵐᵒᵖ A) ≃ₛₗ[RingHomClass.toRingHom e.op] (ModuleCat.of Bᵐᵒᵖ B) :=
  { e.toAddEquiv with map_smul' r a := by simp [MulOpposite.smul_eq_mul_unop] }

/-- Bounded left self-injective dimension is invariant under ring isomorphism. -/
theorem RingEquiv.hasInjectiveDimensionLE_self_iff (e : A ≃+* B) (n : ℕ) :
    HasInjectiveDimensionLE (ModuleCat.of A A) n ↔ HasInjectiveDimensionLE (ModuleCat.of B B) n :=
  ModuleCat.hasInjectiveDimensionLE_iff_of_semiLinearEquiv e e.toSemilinearEquiv n

/-- Bounded right self-injective dimension is invariant under ring isomorphism. -/
theorem RingEquiv.hasInjectiveDimensionLE_op_iff (e : A ≃+* B) (n : ℕ) :
    HasInjectiveDimensionLE (ModuleCat.of Aᵐᵒᵖ A) n ↔
      HasInjectiveDimensionLE (ModuleCat.of Bᵐᵒᵖ B) n :=
  ModuleCat.hasInjectiveDimensionLE_iff_of_semiLinearEquiv e.op (opRegularSemilinearEquiv e) n

/-- Left self-injective dimension is preserved under ring isomorphism. -/
theorem RingEquiv.injectiveDimension_self_eq (e : A ≃+* B) :
    injectiveDimension (ModuleCat.of A A) = injectiveDimension (ModuleCat.of B B) :=
  ModuleCat.injectiveDimension_eq_of_semiLinearEquiv e e.toSemilinearEquiv

/-- Right self-injective dimension is preserved under ring isomorphism. -/
theorem RingEquiv.injectiveDimension_op_eq (e : A ≃+* B) :
    injectiveDimension (ModuleCat.of Aᵐᵒᵖ A) = injectiveDimension (ModuleCat.of Bᵐᵒᵖ B) :=
  ModuleCat.injectiveDimension_eq_of_semiLinearEquiv e.op (opRegularSemilinearEquiv e)

/-- The Iwanaga–Gorenstein property is preserved by a ring isomorphism. -/
theorem RingEquiv.isIwanagaGorenstein (e : A ≃+* B) [TauCeti.IsIwanagaGorenstein A] :
    TauCeti.IsIwanagaGorenstein B where
  isNoetherianRing := isNoetherianRing_of_ringEquiv A e
  isNoetherianRing_op := isNoetherianRing_of_ringEquiv Aᵐᵒᵖ e.op
  exists_hasInjectiveDimensionLE :=
    let ⟨n, hn⟩ := TauCeti.IsIwanagaGorenstein.exists_hasInjectiveDimensionLE (A := A)
    ⟨n, (e.hasInjectiveDimensionLE_self_iff n).mp hn⟩
  exists_hasInjectiveDimensionLE_op :=
    let ⟨n, hn⟩ := TauCeti.IsIwanagaGorenstein.exists_hasInjectiveDimensionLE_op (A := A)
    ⟨n, (e.hasInjectiveDimensionLE_op_iff n).mp hn⟩

/-- The Iwanaga–Gorenstein property is invariant under ring isomorphism. -/
theorem RingEquiv.isIwanagaGorenstein_iff (e : A ≃+* B) :
    TauCeti.IsIwanagaGorenstein A ↔ TauCeti.IsIwanagaGorenstein B :=
  ⟨fun _ ↦ e.isIwanagaGorenstein, fun _ ↦ e.symm.isIwanagaGorenstein⟩

end RingEquiv

/-- Over a commutative semiring `R`, `Rᵐᵒᵖ` is Noetherian if and only if `R` is Noetherian. -/
theorem isNoetherianRing_op_iff {R : Type u} [CommSemiring R] :
    IsNoetherianRing Rᵐᵒᵖ ↔ IsNoetherianRing R :=
  ⟨fun _ ↦ isNoetherianRing_of_ringEquiv Rᵐᵒᵖ (RingEquiv.toOpposite R).symm, fun _ ↦ inferInstance⟩

section CommRing

variable {R : Type u} [CommRing R]

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
private def commOpSemilinearEquiv :
    (ModuleCat.of Rᵐᵒᵖ R) ≃ₛₗ[RingHomClass.toRingHom (RingEquiv.toOpposite R).symm]
      (ModuleCat.of R R) :=
  { AddEquiv.refl R with map_smul' r a := by simp [MulOpposite.smul_eq_mul_unop, mul_comm] }

/-- Over a commutative ring `R`, right and left self-injective dimension bounds coincide. -/
theorem ModuleCat.hasInjectiveDimensionLE_op_iff (n : ℕ) :
    HasInjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ R) n ↔
      HasInjectiveDimensionLE (ModuleCat.of R R) n :=
  ModuleCat.hasInjectiveDimensionLE_iff_of_semiLinearEquiv
    (RingEquiv.toOpposite R).symm commOpSemilinearEquiv n

/-- A commutative ring `R` is Iwanaga–Gorenstein iff it is Noetherian of bounded self-injective
dimension. -/
theorem TauCeti.isIwanagaGorenstein_commRing_iff :
    TauCeti.IsIwanagaGorenstein R ↔
      IsNoetherianRing R ∧ ∃ n : ℕ, HasInjectiveDimensionLE (ModuleCat.of R R) n :=
  ⟨fun h ↦ ⟨h.isNoetherianRing, h.exists_hasInjectiveDimensionLE⟩,
    fun ⟨_, n, hn⟩ ↦ ⟨inferInstance, inferInstance, ⟨n, hn⟩,
      ⟨n, (ModuleCat.hasInjectiveDimensionLE_op_iff n).mpr hn⟩⟩⟩

/-- A commutative ring `R` is Iwanaga–Gorenstein iff it is Noetherian with `injectiveDimension < ⊤`.
-/
theorem TauCeti.isIwanagaGorenstein_commRing_iff_injectiveDimension_lt_top :
    TauCeti.IsIwanagaGorenstein R ↔
      IsNoetherianRing R ∧ injectiveDimension (ModuleCat.of R R) < ⊤ := by
  rw [TauCeti.isIwanagaGorenstein_commRing_iff, lt_top_iff_ne_top, injectiveDimension_ne_top_iff]

private lemma isIwanagaGorenstein_of_hasInjectiveDimensionLE [IsNoetherianRing R] (n : ℕ)
    [HasInjectiveDimensionLE (ModuleCat.of R R) n] : TauCeti.IsIwanagaGorenstein R :=
  TauCeti.isIwanagaGorenstein_commRing_iff.mpr ⟨inferInstance, n, inferInstance⟩

private lemma hasInjectiveDimensionLE_localization [IsNoetherianRing R] (S : Submonoid R)
    (n : ℕ) [HasInjectiveDimensionLE (ModuleCat.of R R) n] :
    HasInjectiveDimensionLE (ModuleCat.of (Localization S) (Localization S)) n := by
  have := ModuleCat.localizedModule_isLocalizedModule (ModuleCat.of R R) S
  let eLoc : (ModuleCat.of R R).localizedModule S ≃ₗ[Localization S] Localization S :=
    LinearEquiv.extendScalarsOfIsLocalization S (Localization S)
      (IsLocalizedModule.linearEquiv S ((ModuleCat.of R R).localizedModuleMkLinearMap S)
        (Algebra.linearMap R (Localization S)))
  have := ModuleCat.localizedModule_hasInjectiveDimensionLE n S (ModuleCat.of R R)
  exact (ModuleCat.hasInjectiveDimensionLE_iff_of_linearEquiv eLoc n).mp inferInstance

namespace TauCeti.IsIwanagaGorenstein

/-- Localizing a commutative Iwanaga–Gorenstein ring yields an Iwanaga–Gorenstein ring. -/
instance localization [TauCeti.IsIwanagaGorenstein R]
    (S : Submonoid R) : TauCeti.IsIwanagaGorenstein (Localization S) := by
  obtain ⟨n, _⟩ := TauCeti.IsIwanagaGorenstein.exists_hasInjectiveDimensionLE (A := R)
  have := IsLocalization.isNoetherianRing S (Localization S) inferInstance
  have := hasInjectiveDimensionLE_localization S n
  exact isIwanagaGorenstein_of_hasInjectiveDimensionLE n

end TauCeti.IsIwanagaGorenstein

/-- Any `IsLocalization S B` algebra over a commutative Iwanaga–Gorenstein ring is
Iwanaga–Gorenstein. -/
theorem TauCeti.IsIwanagaGorenstein.of_isLocalization [TauCeti.IsIwanagaGorenstein R]
    (S : Submonoid R) (B : Type v) [CommRing B] [Algebra R B] [IsLocalization S B] :
    TauCeti.IsIwanagaGorenstein B :=
  (IsLocalization.algEquiv S (Localization S) B).toRingEquiv.isIwanagaGorenstein

end CommRing

/-- Over a nontrivial Iwanaga–Gorenstein ring `R`, there is a unique `d : ℕ` equal to the left
self-injective dimension of `R`. -/
theorem TauCeti.IsIwanagaGorenstein.existsUnique_injectiveDimension_eq_nat
    {R : Type u} [Ring R] [Nontrivial R] [TauCeti.IsIwanagaGorenstein R] :
    ∃! d : ℕ, injectiveDimension (ModuleCat.of R R) = (d : WithBot ℕ∞) := by
  have hne_bot : injectiveDimension (ModuleCat.of R R) ≠ ⊥ := by
    rw [ne_eq, injectiveDimension_eq_bot_iff, ModuleCat.isZero_iff_subsingleton]
    exact not_subsingleton R
  have hne_top := (injectiveDimension_ne_top_iff (ModuleCat.of R R)).mpr
    TauCeti.IsIwanagaGorenstein.exists_hasInjectiveDimensionLE
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp hne_bot
  lift d to ℕ using fun htop ↦ hne_top (hd.symm.trans (by simp [htop]))
  exact ⟨d, hd.symm, fun d' hd' ↦ by exact_mod_cast hd'.symm.trans hd.symm⟩

/-- Over a nontrivial Iwanaga–Gorenstein ring `R`, the left self-injective dimension lies in `ℕ`. -/
theorem TauCeti.IsIwanagaGorenstein.exists_injectiveDimension_eq_nat
    {R : Type u} [Ring R] [Nontrivial R] [TauCeti.IsIwanagaGorenstein R] :
    ∃ d : ℕ, injectiveDimension (ModuleCat.of R R) = (d : WithBot ℕ∞) :=
  TauCeti.IsIwanagaGorenstein.existsUnique_injectiveDimension_eq_nat.exists

/-- Every commutative principal ideal domain has self-injective dimension at most `1`. -/
theorem ModuleCat.hasInjectiveDimensionLE_self_one_of_isPrincipalIdealRing
    (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    HasInjectiveDimensionLE (ModuleCat.of R R) 1 :=
  HasInjectiveDimensionLT.mk fun _ hi _ e ↦ e.eq_zero_of_hasProjectiveDimensionLT 2 hi

/-- Every commutative principal ideal domain is Iwanaga–Gorenstein. -/
theorem TauCeti.IsIwanagaGorenstein.of_isPrincipalIdealRing
    (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    TauCeti.IsIwanagaGorenstein R :=
  have := ModuleCat.hasInjectiveDimensionLE_self_one_of_isPrincipalIdealRing R
  isIwanagaGorenstein_of_hasInjectiveDimensionLE 1

/-- The ring of integers `ℤ` does not have self-injective dimension `0`. -/
theorem ModuleCat.not_hasInjectiveDimensionLE_int_zero :
    ¬ HasInjectiveDimensionLE (ModuleCat.of ℤ ℤ) 0 := by
  rw [← injective_iff_hasInjectiveDimensionLE_zero]
  intro hInj
  let f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
    ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
  have : Mono f := (ModuleCat.mono_iff_injective f).mpr fun _ _ hxy ↦
    mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hxy
  obtain ⟨h, hh⟩ := Injective.factors (𝟙 (ModuleCat.of ℤ ℤ)) f
  have h1 : (h.hom ((2 : ℤ) • (1 : ℤ)) : ℤ) = 1 :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hh) 1
  rw [map_zsmul] at h1
  have h2 : (2 : ℤ) * (h.hom (1 : ℤ) : ℤ) = 1 := h1
  omega

/-- Over any nontrivial ring `A`, the infinite product ring `ℕ → A` is not left Noetherian. -/
theorem not_isNoetherianRing_nat_fun (A : Type u) [Ring A] [Nontrivial A] :
    ¬ IsNoetherianRing (ℕ → A) := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro hFG
  let I : Ideal (ℕ → A) :=
    { carrier := {f : ℕ → A | ∃ N : ℕ, ∀ k ≥ N, f k = 0}
      add_mem' := fun ⟨Na, hNa⟩ ⟨Nb, hNb⟩ ↦ ⟨max Na Nb, fun k hk ↦ by
        simp [hNa k ((le_max_left Na Nb).trans hk), hNb k ((le_max_right Na Nb).trans hk)]⟩
      zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
      smul_mem' := fun _ _ ⟨N, hN⟩ ↦ ⟨N, fun k hk ↦ by simp [hN k hk]⟩ }
  obtain ⟨s, hs⟩ := hFG I
  have hBound : ∀ f ∈ I, ∃ N : ℕ, ∀ k ≥ N, f k = 0 := fun _ hf ↦ hf
  choose b hb using fun g : s ↦ hBound g.val (hs ▸ Submodule.subset_span g.property)
  let M : ℕ := s.attach.sup b
  have hZero : ∀ f ∈ Submodule.span (ℕ → A) (s : Set (ℕ → A)), f M = 0 := fun f hf ↦
    Submodule.span_induction (fun x hx ↦ hb ⟨x, hx⟩ M
      (Finset.le_sup (f := b) (Finset.mem_attach s ⟨x, hx⟩))) rfl
      (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx]) hf
  let eM : ℕ → A := Pi.single M 1
  have hMem : eM ∈ I := ⟨M + 1, fun _ hk ↦ Pi.single_eq_of_ne (by omega) 1⟩
  rw [← hs] at hMem
  exact one_ne_zero (by simpa [eM] using hZero eM hMem : (1 : A) = 0)

/-- Over any nontrivial ring `A`, the infinite product ring `ℕ → A` is not Iwanaga–Gorenstein. -/
theorem TauCeti.not_isIwanagaGorenstein_nat_fun (A : Type u) [Ring A] [Nontrivial A] :
    ¬ TauCeti.IsIwanagaGorenstein (ℕ → A) :=
  fun h ↦ not_isNoetherianRing_nat_fun A h.isNoetherianRing

end PermanenceAndPID

section BassTheorem

open CategoryTheory Abelian IsLocalRing

/-- Over a commutative Noetherian ring `R`, localization at `S` preserves the vanishing of
`Ext M E i` whenever `M` is finitely generated. -/
theorem ModuleCat.subsingleton_ext_localizedModule_of_finite
    {R : Type u} [CommRing R] [IsNoetherianRing R] (S : Submonoid R)
    (M E : ModuleCat.{u} R) [Module.Finite R M] (i : ℕ) (hM : Subsingleton (Ext M E i)) :
    Subsingleton (Ext (M.localizedModule S) (E.localizedModule S) i) :=
  ModuleCat.subsingleton_ext_localizedModule_of_subsingleton S hM

private noncomputable def localizedQuotientPrimeEquivResidue
    {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime] :
    (Localization.AtPrime p ⧸ maximalIdeal (Localization.AtPrime p)) ≃ₗ[Localization.AtPrime p]
      (ModuleCat.of R (R ⧸ p)).localizedModule p.primeCompl := by
  let Rp := Localization.AtPrime p
  let fmk := (ModuleCat.of R (R ⧸ p)).localizedModuleMkLinearMap p.primeCompl
  have : IsLocalizedModule p.primeCompl fmk := ModuleCat.localizedModule_isLocalizedModule _ _
  let φ : Rp →ₗ[Rp] _ := LinearMap.toSpanSingleton Rp _ (fmk 1)
  have hr1 (r : R) : r • (1 : R ⧸ p) = Ideal.Quotient.mk p r := by
    rw [Algebra.smul_def, mul_one]; rfl
  have hsurj : Function.Surjective φ := fun z ↦ by
    obtain ⟨⟨q, s⟩, hzs⟩ := IsLocalizedModule.surj p.primeCompl fmk z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨IsLocalization.mk' Rp r s, ((Module.End.isUnit_iff _).mp
      ((IsLocalization.map_units Rp s).map (algebraMap _ (Module.End Rp _)))).1 ?_⟩
    simp only [Module.algebraMap_end_apply, LinearMap.toSpanSingleton_apply, φ]
    rw [← mul_smul, IsLocalization.mk'_spec', algebraMap_smul, ← fmk.map_smul, hr1]
    simpa [Submonoid.smul_def, algebraMap_smul] using hzs.symm
  have hker : LinearMap.ker φ = maximalIdeal Rp := by
    refine le_antisymm (le_maximalIdeal fun htop ↦ ?_) fun z hz ↦ ?_
    · have h0 : fmk 1 = 0 := by
        simpa [LinearMap.mem_ker, φ] using (htop ▸ Submodule.mem_top : (1 : Rp) ∈ LinearMap.ker φ)
      obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists p.primeCompl fmk).mp
        (h0.trans fmk.map_zero.symm)
      exact c.property (Ideal.Quotient.eq_zero_iff_mem.mp
          (by simpa [Submonoid.smul_def, hr1] using hc))
    · obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl z
      have hap : a ∈ p := by_contra fun hanp ↦
        (notMem_maximalIdeal.mpr (IsLocalization.map_units Rp (⟨a, hanp⟩ : p.primeCompl)))
          (IsLocalization.mk'_spec' Rp a s ▸ Ideal.mul_mem_left _ _ hz)
      exact ((Module.End.isUnit_iff _).mp ((IsLocalization.map_units Rp s).map
        (algebraMap _ (Module.End Rp _)))).1 (by
          simp only [Module.algebraMap_end_apply, map_zero, LinearMap.toSpanSingleton_apply, φ]
          rw [← mul_smul, IsLocalization.mk'_spec', algebraMap_smul, ← fmk.map_smul, hr1,
            Ideal.Quotient.eq_zero_iff_mem.mpr hap, map_zero])
  exact Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ LinearMap.quotKerEquivOfSurjective φ hsurj

/-- Strict drop of injective dimension at non-maximal primes: over a Noetherian local ring `R`, if a
finitely generated `R`-module `E` satisfies `HasInjectiveDimensionLE (ModuleCat.of R E) n`, then for
every prime `p ≠ maximalIdeal R` the localized `(Localization.AtPrime p)`-module
`LocalizedModule p.primeCompl E` satisfies `HasInjectiveDimensionLT` at `n`. -/
theorem ModuleCat.hasInjectiveDimensionLT_localization_atPrime_of_ne_maximalIdeal
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (E : Type u) [AddCommGroup E] [Module R E] [Module.Finite R E]
    (n : ℕ) [HasInjectiveDimensionLE (ModuleCat.of R E) n]
    {p : Ideal R} [p.IsPrime] (hp_ne : p ≠ maximalIdeal R) :
    HasInjectiveDimensionLT
      (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl E)) n := by
  let Rp := Localization.AtPrime p
  let Em := LocalizedModule p.primeCompl E
  have := ModuleCat.localizedModule_isLocalizedModule (ModuleCat.of R E) p.primeCompl
  let eEm : Em ≃ₗ[Rp] (ModuleCat.of R E).localizedModule p.primeCompl :=
    LinearEquiv.extendScalarsOfIsLocalization p.primeCompl Rp
      (IsLocalizedModule.linearEquiv p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl E)
        ((ModuleCat.of R E).localizedModuleMkLinearMap p.primeCompl))
  have : Module.Finite Rp Em :=
    Module.Finite.of_isLocalizedModule p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl E)
  have hle0 : HasInjectiveDimensionLE ((ModuleCat.of R E).localizedModule p.primeCompl) n :=
    ModuleCat.localizedModule_hasInjectiveDimensionLE n p.primeCompl (ModuleCat.of R E)
  have : HasInjectiveDimensionLE (ModuleCat.of Rp Em) n :=
    (ModuleCat.hasInjectiveDimensionLE_iff_of_linearEquiv eEm n).mpr hle0
  exact ModuleCat.hasInjectiveDimensionLT_of_subsingleton_ext_residue (R := Rp) Em n
    ((ModuleCat.ext_subsingleton_congr (localizedQuotientPrimeEquivResidue p).toModuleIso
      eEm.toModuleIso n).mpr (ModuleCat.subsingleton_ext_localizedModule_of_finite p.primeCompl
        (ModuleCat.of R (R ⧸ p)) (ModuleCat.of R E) n
        (ModuleCat.subsingleton_ext_quotient_prime_of_ne_maximalIdeal E n hp_ne)))

private lemma mem_support_localizedModule_of_le
    {R : Type u} [CommRing R] {E : Type u} [AddCommGroup E] [Module R E]
    {p q : Ideal R} [p.IsPrime] [q.IsPrime] (hqp : q ≤ p)
    (hq : ⟨q, ‹_›⟩ ∈ Module.support R E) :
    let Rp := Localization.AtPrime p
    let oiso := IsLocalization.AtPrime.orderIsoOfPrime Rp p
    (⟨(oiso.symm ⟨q, ‹_›, hqp⟩).val, (oiso.symm ⟨q, ‹_›, hqp⟩).property⟩ : PrimeSpectrum Rp) ∈
      Module.support Rp (LocalizedModule p.primeCompl E) := by
  intro Rp oiso
  let fmk := LocalizedModule.mkLinearMap p.primeCompl E
  let Qsub := oiso.symm ⟨q, ‹_›, hqp⟩
  have hQ_comap : Qsub.val.comap (algebraMap R Rp) = q :=
    congrArg Subtype.val (oiso.apply_symm_apply ⟨q, ‹_›, hqp⟩)
  rw [Module.mem_support_iff'] at hq ⊢
  obtain ⟨m, hm⟩ := hq
  refine ⟨fmk m, fun z hz h0 ↦ ?_⟩
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
  dsimp only at hz h0
  have ha : a ∉ q := fun haq ↦ hz (by
    rw [← hQ_comap, Ideal.mem_comap] at haq
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    exact Qsub.val.mul_mem_right (IsLocalization.mk' Rp 1 s) haq)
  have hsm : fmk (a • m) = 0 := by
    rw [fmk.map_smul, ← algebraMap_smul Rp, ← IsLocalization.mk'_spec' Rp a s, mul_smul, h0,
      smul_zero]
  obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_iff_exists p.primeCompl fmk).mp
    (hsm.trans (map_zero fmk).symm)
  rw [smul_zero, Submonoid.smul_def, ← mul_smul] at ht
  have htq : (t : R) ∉ q := fun h ↦ t.property (hqp h)
  exact hm (t * a) (Ideal.IsPrime.mul_notMem ‹_› htq ha) ht

/-- Over a commutative Noetherian local ring `R`, every finitely generated `R`-module `E` with
`HasInjectiveDimensionLE (ModuleCat.of R E) n` satisfies `Module.supportDim R E ≤ n`. -/
theorem ModuleCat.supportDim_le_of_hasInjectiveDimensionLE
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (E : Type u) [AddCommGroup E] [Module R E] [Module.Finite R E] (n : ℕ)
    [HasInjectiveDimensionLE (ModuleCat.of R E) n] :
    Module.supportDim R E ≤ (n : WithBot ℕ∞) := by
  induction n using Nat.strong_induction_on generalizing R E with
  | ind n ih =>
    rw [Module.supportDim, Order.krullDim]
    refine iSup_le fun s ↦ ?_
    cases hlen : s.length with
    | zero => exact WithBot.coe_le_coe.mpr zero_le
    | succ r =>
      have hr1 : r < s.length + 1 := by rw [hlen]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self r)
      have hr2 : r + 1 < s.length + 1 := by rw [hlen]; exact Nat.lt_succ_self (r + 1)
      have hr0 : r < s.length := by rw [hlen]; exact Nat.lt_succ_self r
      let p_r : PrimeSpectrum R := (s ⟨r, hr1⟩).val
      let p_top : PrimeSpectrum R := (s ⟨r + 1, hr2⟩).val
      have hp_mem : p_r ∈ Module.support R E := (s ⟨r, hr1⟩).property
      have hp_ne : p_r.asIdeal ≠ maximalIdeal R := fun heq ↦ by
        have hlt_step : p_r < p_top := s.step ⟨r, hr0⟩
        refine hlt_step.not_ge ?_
        change p_top.asIdeal ≤ p_r.asIdeal
        rw [heq]
        exact le_maximalIdeal p_top.isPrime.ne_top
      have := p_r.isPrime
      let Rp := Localization.AtPrime p_r.asIdeal
      let Em := LocalizedModule p_r.asIdeal.primeCompl E
      have : Module.Finite Rp Em :=
        Module.Finite.of_isLocalizedModule p_r.asIdeal.primeCompl
          (LocalizedModule.mkLinearMap p_r.asIdeal.primeCompl E)
      have hlt_inj := ModuleCat.hasInjectiveDimensionLT_localization_atPrime_of_ne_maximalIdeal
        E n hp_ne
      cases n with
      | zero =>
        have hSub : Subsingleton Em :=
          (ModuleCat.isZero_iff_subsingleton (M := ModuleCat.of Rp Em)).mp
            (isZero_of_hasInjectiveDimensionLT_zero _)
        have : Nontrivial Em := Module.mem_support_iff.mp hp_mem
        exact False.elim (not_subsingleton Em hSub)
      | succ m =>
        have : HasInjectiveDimensionLE (ModuleCat.of Rp Em) m := hlt_inj
        let oiso := IsLocalization.AtPrime.orderIsoOfPrime Rp p_r.asIdeal
        have hi_bound (i : Fin (r + 1)) : i.val < s.length + 1 := by
          rw [hlen]; exact Nat.lt_succ_of_lt i.isLt
        have hle_pr (i : Fin (r + 1)) : (s ⟨i.val, hi_bound i⟩).val.asIdeal ≤ p_r.asIdeal := by
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with heq | hlt_i
          · exact (congrArg (fun j : Fin (s.length + 1) ↦ (s j).val.asIdeal) (Fin.ext heq)).le
          · exact (show (s ⟨i.val, hi_bound i⟩).val < p_r from
              s.strictMono (hlt_i : (⟨i.val, hi_bound i⟩ : Fin _) < ⟨r, hr1⟩)).le
        let toSupp (i : Fin (r + 1)) : Module.support Rp Em :=
          ⟨⟨(oiso.symm ⟨(s ⟨i.val, hi_bound i⟩).val.asIdeal,
              (s ⟨i.val, hi_bound i⟩).val.isPrime, hle_pr i⟩).val,
            (oiso.symm ⟨(s ⟨i.val, hi_bound i⟩).val.asIdeal,
                (s ⟨i.val, hi_bound i⟩).val.isPrime, hle_pr i⟩).property⟩,
            mem_support_localizedModule_of_le (hle_pr i) (s ⟨i.val, hi_bound i⟩).property⟩
        let s' : LTSeries (Module.support Rp Em) :=
          ⟨r, toSupp, fun i ↦ oiso.symm.strictMono
            (show (s ⟨i.val, hi_bound ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩).val <
              (s ⟨i.val + 1, hi_bound ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩⟩).val from
              s.step ⟨i.val, by rw [hlen]; exact Nat.lt_succ_of_lt i.isLt⟩)⟩
        have hr_le : (r : ℕ) ≤ m := by
          exact_mod_cast (le_iSup (fun t : LTSeries (Module.support Rp Em) ↦
            (t.length : WithBot ℕ∞)) s').trans (ih (R := Rp) m (Nat.lt_succ_self m) Em)
        exact_mod_cast Nat.succ_le_succ hr_le

/-- Over a commutative Noetherian local ring `R`, if a finitely generated `R`-module `E` of full
support `Module.support R E = Set.univ` has injective dimension `≤ n`, then `ringKrullDim R ≤ n`. -/
theorem ModuleCat.ringKrullDim_le_of_hasInjectiveDimensionLE_of_support_eq_univ
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (E : Type u) [AddCommGroup E] [Module R E] [Module.Finite R E] (n : ℕ)
    [HasInjectiveDimensionLE (ModuleCat.of R E) n] (hsupp : Module.support R E = Set.univ) :
    ringKrullDim R ≤ (n : WithBot ℕ∞) := by
  have heq : ringKrullDim R = Module.supportDim R E := by
    rw [ringKrullDim, Module.supportDim, hsupp]
    exact (Order.krullDim_eq_of_orderIso OrderIso.Set.univ).symm
  exact heq ▸ ModuleCat.supportDim_le_of_hasInjectiveDimensionLE E n

/-- Over a commutative Noetherian local ring `R` of self-injective dimension `≤ n`, one has
`ringKrullDim R ≤ n`. -/
theorem ModuleCat.ringKrullDim_le_of_hasInjectiveDimensionLE
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (n : ℕ)
    [HasInjectiveDimensionLE (ModuleCat.of R R) n] : ringKrullDim R ≤ (n : WithBot ℕ∞) :=
  Module.supportDim_self_eq_ringKrullDim R ▸
    ModuleCat.supportDim_le_of_hasInjectiveDimensionLE R n

section LocalGorenstein

variable {R : Type u} [CommRing R] [IsLocalRing R] [TauCeti.IsIwanagaGorenstein R]

/-- **Bass's theorem (depth equality)**: over a commutative Iwanaga–Gorenstein local ring `R`, the
self-injective dimension of `R` equals `IsLocalRing.depth (ModuleCat.of R R)`. -/
theorem TauCeti.IsIwanagaGorenstein.injectiveDimension_eq_depth :
    injectiveDimension (ModuleCat.of R R) =
      (IsLocalRing.depth (ModuleCat.of R R) : WithBot ℕ∞) :=
  IsLocalRing.injectiveDimension_eq_depth_self (ModuleCat.of R R)
    (CommRing.isIwanagaGorenstein_iff_injectiveDimension_ne_top.mp inferInstance)

/-- **Bass's theorem (local Cohen–Macaulayness)**: every commutative Iwanaga–Gorenstein local ring
is Cohen–Macaulay as a module over itself. -/
theorem TauCeti.IsIwanagaGorenstein.isCohenMacaulayModule_self : Module.IsCohenMacaulay R R :=
  (IsLocalRing.isIwanagaGorenstein_iff_isCohenMacaulay_and_moduleType_eq_one.mp inferInstance).1

/-- **Bass's theorem (Krull dimension equality)**: over a commutative Iwanaga–Gorenstein local ring
`R`, the self-injective dimension of `R` equals `ringKrullDim R`. -/
theorem TauCeti.IsIwanagaGorenstein.injectiveDimension_eq_ringKrullDim :
    injectiveDimension (ModuleCat.of R R) = ringKrullDim R :=
  IsLocalRing.isIwanagaGorenstein_iff_injectiveDimension_eq_ringKrullDim.mp inferInstance

end LocalGorenstein

namespace TauCeti.IsIwanagaGorenstein

/-- **Bass's theorem (global Cohen–Macaulayness)**: every commutative Iwanaga–Gorenstein ring is a
Cohen–Macaulay ring (`TauCeti.Ring.IsCohenMacaulay`). -/
instance (priority := low) isCohenMacaulay
    {R : Type u} [CommRing R] [TauCeti.IsIwanagaGorenstein R] :
    TauCeti.Ring.IsCohenMacaulay R where
  isCohenMacaulay_localization p _ :=
    TauCeti.IsIwanagaGorenstein.isCohenMacaulayModule_self (R := Localization.AtPrime p)

end TauCeti.IsIwanagaGorenstein

/-- Over a commutative Artinian local ring `R`, `TauCeti.IsIwanagaGorenstein R` holds if and only if
`R` is self-injective (`Module.Injective R R`). -/
theorem TauCeti.isIwanagaGorenstein_iff_injective_self
    {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] :
    TauCeti.IsIwanagaGorenstein R ↔ Module.Injective R R := by
  rw [Module.injective_iff_injective_object, injective_iff_hasInjectiveDimensionLE_zero]
  refine ⟨fun _ ↦ (injectiveDimension_le_iff (ModuleCat.of R R) 0).mp ?_,
    fun _ ↦ isIwanagaGorenstein_of_hasInjectiveDimensionLE 0⟩
  rw [TauCeti.IsIwanagaGorenstein.injectiveDimension_eq_ringKrullDim]
  exact Order.KrullDimLE.krullDim_le

end BassTheorem

section ReesShiftAndTransfer

open CategoryTheory Abelian IsLocalRing

/-- **Rees $\mathrm{Ext}$ vanishing shift**: for an `R`-regular element `x` and any
`(R ⧸ Ideal.span {x})`-module `N`, `Ext N (R ⧸ Ideal.span {x}) j` vanishes over
`R ⧸ Ideal.span {x}` iff `Ext N R (j + 1)` vanishes over `R`. -/
theorem ModuleCat.subsingleton_ext_quotient_span_singleton_iff
    {R : Type u} [CommRing R] {x : R} (hreg : IsSMulRegular R x)
    (N : Type u) [AddCommGroup N] [Module R N] [Module (R ⧸ Ideal.span {x}) N]
    [IsScalarTower R (R ⧸ Ideal.span {x}) N] (j : ℕ) :
    Subsingleton (Ext (ModuleCat.of (R ⧸ Ideal.span {x}) N)
      (ModuleCat.of (R ⧸ Ideal.span {x}) (R ⧸ Ideal.span {x})) j) ↔
      Subsingleton (Ext (ModuleCat.of R N) (ModuleCat.of R R) (j + 1)) :=
  (ModuleCat.reesExtQuotientRingLinearEquiv hreg N j).toEquiv.subsingleton_congr

section LocalRegularTransfer

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {x : R}

/-- Over a Noetherian local ring `R` admitting an `R`-regular element `x ∈ maximalIdeal R`, the
regular module `R` does not have injective dimension `0`. -/
theorem ModuleCat.not_hasInjectiveDimensionLE_zero_of_isSMulRegular
    (hx : x ∈ maximalIdeal R) (hreg : IsSMulRegular R x) :
    ¬ HasInjectiveDimensionLE (ModuleCat.of R R) 0 := fun h0 ↦ by
  have := isIwanagaGorenstein_of_hasInjectiveDimensionLE (R := R) 0
  have hle : (IsLocalRing.depth (ModuleCat.of R R) : WithBot ℕ∞) ≤ ((0 : ℕ) : WithBot ℕ∞) := by
    rw [← TauCeti.IsIwanagaGorenstein.injectiveDimension_eq_depth, injectiveDimension_le_iff]
    exact h0
  exact absurd ((((maximalIdeal R).one_le_depth_iff_exists_isSMulRegular (ModuleCat.of R R)).mpr
    ⟨x, hx, hreg⟩).trans (WithBot.coe_le_coe.mp hle)) (by simp)

/-- Over a Noetherian local ring `R` and `R`-regular `x ∈ maximalIdeal R`, `R ⧸ Ideal.span {x}` has
self-injective dimension `≤ n` iff `R` has self-injective dimension `≤ n + 1`. -/
theorem ModuleCat.hasInjectiveDimensionLE_quotient_span_singleton_iff
    (hx : x ∈ maximalIdeal R) (hreg : IsSMulRegular R x) (n : ℕ) :
    HasInjectiveDimensionLE (ModuleCat.of (R ⧸ Ideal.span {x}) (R ⧸ Ideal.span {x})) n ↔
      HasInjectiveDimensionLE (ModuleCat.of R R) (n + 1) := by
  rw [← injectiveDimension_le_iff, ← injectiveDimension_le_iff,
    ← IsLocalRing.injectiveDimension_quotient_span_singleton_add_one hx hreg]
  exact ENat.WithBot.add_le_add_one_right_iff.symm

/-- **Local regular-element Iwanaga–Gorenstein transfer**: for `R`-regular `x ∈ maximalIdeal R`,
`R` is Iwanaga–Gorenstein iff `R ⧸ Ideal.span {x}` is Iwanaga–Gorenstein. -/
theorem TauCeti.isIwanagaGorenstein_iff_quotient_span_singleton
    (hx : x ∈ maximalIdeal R) (hreg : IsSMulRegular R x) :
    TauCeti.IsIwanagaGorenstein R ↔ TauCeti.IsIwanagaGorenstein (R ⧸ Ideal.span {x}) := by
  have := isNoetherianRing_of_surjective R _ _ (Ideal.Quotient.mk_surjective (I := Ideal.span {x}))
  rw [TauCeti.isIwanagaGorenstein_commRing_iff, TauCeti.isIwanagaGorenstein_commRing_iff,
    and_iff_right (inferInstance : IsNoetherianRing R),
    and_iff_right (inferInstance : IsNoetherianRing (R ⧸ Ideal.span {x}))]
  refine ⟨fun ⟨d, hd⟩ ↦ ?_, fun ⟨n, hn⟩ ↦
    ⟨n + 1, (ModuleCat.hasInjectiveDimensionLE_quotient_span_singleton_iff hx hreg n).mp hn⟩⟩
  cases d with
  | zero => exact (ModuleCat.not_hasInjectiveDimensionLE_zero_of_isSMulRegular hx hreg hd).elim
  | succ n =>
    exact ⟨n, (ModuleCat.hasInjectiveDimensionLE_quotient_span_singleton_iff hx hreg n).mpr hd⟩

end LocalRegularTransfer

end ReesShiftAndTransfer

section ConcreteWitnesses

open CategoryTheory

namespace TauCeti

/-- The local ring `ZMod 4` is Iwanaga–Gorenstein. -/
scoped instance instIsIwanagaGorensteinZModFour : TauCeti.IsIwanagaGorenstein (ZMod 4) :=
  ZMod.isIwanagaGorenstein_four

end TauCeti

/-- The local ring `ZMod 4` has self-injective dimension `0`. -/
theorem ModuleCat.injectiveDimension_zmod_four :
    injectiveDimension (ModuleCat.of (ZMod 4) (ZMod 4)) = 0 :=
  have := TauCeti.instIsIwanagaGorensteinZModFour
  TauCeti.IsIwanagaGorenstein.injectiveDimension_eq_ringKrullDim.trans ZMod.ringKrullDim_four

/-- The localization `ℤ_{(2)}` of `ℤ` at `(2)` is an Iwanaga–Gorenstein local domain. -/
theorem TauCeti.isIwanagaGorenstein_localization_atPrime_span_two_int :
    TauCeti.IsIwanagaGorenstein (Localization.AtPrime (Ideal.span {(2 : ℤ)})) :=
  have := IsLocalization.isDomain_localization (Ideal.span {(2 : ℤ)}).primeCompl_le_nonZeroDivisors
  TauCeti.IsIwanagaGorenstein.of_isPrincipalIdealRing _

/-- The localization `ℤ_{(2)}` of `ℤ` at `(2)` has self-injective dimension `1`. -/
theorem ModuleCat.injectiveDimension_localization_atPrime_span_two_int :
    injectiveDimension (ModuleCat.of (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
      (Localization.AtPrime (Ideal.span {(2 : ℤ)}))) = 1 := by
  have := TauCeti.isIwanagaGorenstein_localization_atPrime_span_two_int
  exact TauCeti.IsIwanagaGorenstein.injectiveDimension_eq_ringKrullDim.trans
    Localization.AtPrime.ringKrullDim_span_two_int

end ConcreteWitnesses
