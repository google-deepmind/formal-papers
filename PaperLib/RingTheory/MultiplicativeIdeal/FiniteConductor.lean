module

public import PaperLib.RingTheory.Bezout.Basic
public import PaperLib.RingTheory.MultiplicativeIdeal.Prufer
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.Coherent.Basic

import PaperLib.RingTheory.Coherent.Descent
import PaperLib.RingTheory.UniqueFactorizationDomain.PrincipalIdealGcd
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Localization.Ideal

/-!
# Finite Conductor Domains: Ideal-Theoretic Characterizations, Permanence, and Witnesses

An integral domain $R$ with fraction field $K$ is a *finite conductor domain*
(`Ring.IsFiniteConductorDomain R`) if for every pair $x, y \in K$, the intersection of principal
$R$-submodules $R x \cap R y$ is a finitely generated $R$-module (McAdam, 1972).

We establish:
1. **Fraction-field independence and internal ideal criteria**: independence of the choice of
   fraction field (`Ring.isFiniteConductorDomain_iff`), equivalence with finite generation of every
   intersection of two principal ideals $(a) \cap (b)$ in $R$
   (`Ring.isFiniteConductorDomain_iff_ideal_inf_fg`), equivalence with finite generation of every
   divisibility colon ideal `PaperLib.Ideal.divColon a b = ((a) : b)`
   (`Ring.isFiniteConductorDomain_iff_colon_fg`), and invariance under ring equivalences
   (`RingEquiv.isFiniteConductorDomain_iff`).
2. **Ring-theoretic hierarchy**: every coherent domain (and in particular every Noetherian domain,
   Prüfer domain, and Bézout domain) and every GCD domain is a finite conductor domain
   (`Ring.IsFiniteConductorDomain.of_isCoherentRing`,
   `Ring.IsFiniteConductorDomain.of_isGCDMonoid`, `Ring.IsFiniteConductorDomain.of_isPruferDomain`,
   `Ring.IsFiniteConductorDomain.of_isNoetherianRing`,
   `Ring.IsFiniteConductorDomain.of_isBezout`).
3. **Localization permanence**: every domain localization of a finite conductor domain at a
   submonoid of nonzero elements is a finite conductor domain
   (`Ring.IsFiniteConductorDomain.of_isLocalization`,
   `Localization.isFiniteConductorDomain_of_le_nonZeroDivisors`).
4. **Concrete positive and negative witnesses**: $\mathbb{Z}$ and $\mathbb{Z}[X]$ are finite
   conductor domains (`Ring.isFiniteConductorDomain_int`,
   `Ring.isFiniteConductorDomain_polynomial_int`), whereas the polynomial composite
   $\mathbb{Q} + X\,\mathbb{Q}(T)[X]$ is an integral domain that fails to be a finite conductor
   domain (`Ring.not_isFiniteConductorDomain_ratPolyComposite`).

## Main declarations

- `Ring.IsFiniteConductorDomain`, `Ring.isFiniteConductorDomain_def`,
  `Ring.isFiniteConductorDomain_iff_fractionRing`, `Ring.isFiniteConductorDomain_iff`,
  `Ring.isFiniteConductorDomain_iff_ideal_inf_fg`, `Ring.isFiniteConductorDomain_iff_colon_fg`,
  `RingEquiv.isFiniteConductorDomain_iff`: definition, fraction-field independence, principal-ideal
  intersection and colon-ideal characterizations, and ring-equivalence invariance.
- `Ring.IsFiniteConductorDomain.of_isCoherentRing`,
  `Ring.IsFiniteConductorDomain.of_isGCDMonoid`,
  `Ring.IsFiniteConductorDomain.of_isPruferDomain`,
  `Ring.IsFiniteConductorDomain.of_isNoetherianRing`,
  `Ring.IsFiniteConductorDomain.of_isBezout`: coherent, GCD, Prüfer, Noetherian, and Bézout
  domains are finite conductor domains.
- `Ring.IsFiniteConductorDomain.of_isLocalization`,
  `Localization.isFiniteConductorDomain_of_le_nonZeroDivisors`: permanence under localization.
- `Ring.isFiniteConductorDomain_int`, `Ring.isFiniteConductorDomain_polynomial_int`,
  `Ring.not_isFiniteConductorDomain_ratPolyComposite`: positive and negative separation witnesses.

## References

* Łukasz Matysiak, *K + M constructions with general overrings and relationships with polynomial
  composites*, arXiv:2011.12777 (2020) (source licensed under CC0 1.0).
-/

public section

open scoped nonZeroDivisors

/-! ### Definition and equivalent characterizations of finite conductor domains -/

namespace Ring

section Defs

/-- An integral domain $R$ is a *finite conductor domain* if for every $x, y \in \mathrm{Frac}(R)$,
the intersection $R x \cap R y$ is a finitely generated $R$-module. By
`Ring.isFiniteConductorDomain_iff`, this condition is independent of the choice of fraction field
of $R$. -/
class IsFiniteConductorDomain (R : Type*) [CommRing R] [IsDomain R] : Prop where
  /-- The intersection of any two principal $R$-submodules of `FractionRing R` is finitely
  generated. -/
  fg_inf_span_fractionRing :
    ∀ x y : FractionRing R,
      (Submodule.span R {x} ⊓ Submodule.span R {y} : Submodule R (FractionRing R)).FG

/-- Definitional characterization of `Ring.IsFiniteConductorDomain R` in `FractionRing R`. -/
theorem isFiniteConductorDomain_def (R : Type*) [CommRing R] [IsDomain R] :
    IsFiniteConductorDomain R ↔
      ∀ x y : FractionRing R,
        (Submodule.span R {x} ⊓ Submodule.span R {y} : Submodule R (FractionRing R)).FG :=
  ⟨fun h ↦ h.fg_inf_span_fractionRing, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `Ring.IsFiniteConductorDomain R` in `FractionRing R`. -/
theorem isFiniteConductorDomain_iff_fractionRing {R : Type*} [CommRing R] [IsDomain R] :
    IsFiniteConductorDomain R ↔
      ∀ x y : FractionRing R,
        (Submodule.span R {x} ⊓ Submodule.span R {y} : Submodule R (FractionRing R)).FG :=
  isFiniteConductorDomain_def R

end Defs

section Equivalence

variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
private theorem fg_inf_span_map_equiv {K K' : Type*} [Field K] [Field K'] [Algebra R K]
    [Algebra R K'] (e : K ≃ₗ[R] K') {x y : K}
    (h : (Submodule.span R {x} ⊓ Submodule.span R {y} : Submodule R K).FG) :
    (Submodule.span R {e x} ⊓ Submodule.span R {e y} : Submodule R K').FG := by
  have hmap :
      (Submodule.span R {x} ⊓ Submodule.span R {y} : Submodule R K).map e.toLinearMap =
        Submodule.span R {e x} ⊓ Submodule.span R {e y} := by
    rw [Submodule.map_inf _ e.injective, Submodule.map_span, Set.image_singleton,
      Submodule.map_span, Set.image_singleton]
    rfl
  exact hmap ▸ h.map e.toLinearMap

/-- Fraction-field-independent characterization of finite conductor domains: for any fraction field
$K$ of $R$, `Ring.IsFiniteConductorDomain R` holds if and only if $R x \cap R y$ is finitely
generated over $R$ for all $x, y \in K$. -/
theorem isFiniteConductorDomain_iff (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    IsFiniteConductorDomain R ↔
      ∀ x y : K, (Submodule.span R {x} ⊓ Submodule.span R {y} : Submodule R K).FG := by
  rw [isFiniteConductorDomain_iff_fractionRing]
  let e : FractionRing R ≃ₗ[R] K :=
    (IsLocalization.algEquiv R⁰ (FractionRing R) K).toLinearEquiv
  constructor
  · intro h x y
    simpa only [e.apply_symm_apply] using fg_inf_span_map_equiv e (h (e.symm x) (e.symm y))
  · intro h x y
    simpa only [e.symm_apply_apply] using fg_inf_span_map_equiv e.symm (h (e x) (e y))

omit [IsDomain R] in
private lemma map_algebraMap_inf_span {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (a b : R) :
    Submodule.map (Algebra.linearMap R K) (Ideal.span {a} ⊓ Ideal.span {b} : Ideal R) =
      Submodule.span R {algebraMap R K a} ⊓ Submodule.span R {algebraMap R K b} := by
  rw [Submodule.map_inf _ (IsFractionRing.injective R K), Submodule.map_span,
    Set.image_singleton, Submodule.map_span, Set.image_singleton]
  rfl

/-- An integral domain $R$ is a finite conductor domain if and only if the intersection
$(a) \cap (b)$ of any two principal ideals of $R$ is finitely generated. -/
theorem isFiniteConductorDomain_iff_ideal_inf_fg :
    IsFiniteConductorDomain R ↔
      ∀ a b : R, (Ideal.span {a} ⊓ Ideal.span {b} : Ideal R).FG := by
  rw [isFiniteConductorDomain_iff (FractionRing R)]
  constructor
  · intro h a b
    have hfg :
        (Submodule.map (Algebra.linearMap R (FractionRing R))
          (Ideal.span {a} ⊓ Ideal.span {b} : Ideal R)).FG := by
      rw [map_algebraMap_inf_span]
      exact h (algebraMap R (FractionRing R) a) (algebraMap R (FractionRing R) b)
    exact Submodule.fg_of_fg_map_injective (Algebra.linearMap R (FractionRing R))
      (IsFractionRing.injective R (FractionRing R)) hfg
  · intro h x y
    obtain ⟨a₁, s₁, rfl⟩ := IsLocalization.exists_mk'_eq R⁰ x
    obtain ⟨a₂, s₂, rfl⟩ := IsLocalization.exists_mk'_eq R⁰ y
    let d : R := s₁.val * s₂.val
    have hd : d ≠ 0 := nonZeroDivisors.ne_zero (R⁰.mul_mem s₁.property s₂.property)
    have hdK : algebraMap R (FractionRing R) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hd
    let e : FractionRing R ≃ₗ[R] FractionRing R :=
      { toFun := fun z ↦ algebraMap R (FractionRing R) d * z
        map_add' := fun u v ↦ mul_add _ u v
        map_smul' := fun r z ↦ by
          simp only [Algebra.smul_def, RingHom.id_apply]
          ring
        invFun := fun z ↦ (algebraMap R (FractionRing R) d)⁻¹ * z
        left_inv := fun z ↦ by
          dsimp only
          rw [← mul_assoc, inv_mul_cancel₀ hdK, one_mul]
        right_inv := fun z ↦ by
          dsimp only
          rw [← mul_assoc, mul_inv_cancel₀ hdK, one_mul] }
    have hex : e (IsLocalization.mk' (FractionRing R) a₁ s₁) =
        algebraMap R (FractionRing R) (a₁ * s₂.val) := by
      change algebraMap R (FractionRing R) d * IsLocalization.mk' (FractionRing R) a₁ s₁ = _
      rw [IsFractionRing.mk'_eq_div]
      have hs₁0 : algebraMap R (FractionRing R) s₁.val ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr
          (nonZeroDivisors.ne_zero s₁.property)
      dsimp only [d]
      rw [map_mul, map_mul, mul_assoc, mul_comm (algebraMap R (FractionRing R) s₂.val), ← mul_assoc,
        mul_div_cancel₀ _ hs₁0]
    have hey : e (IsLocalization.mk' (FractionRing R) a₂ s₂) =
        algebraMap R (FractionRing R) (a₂ * s₁.val) := by
      change algebraMap R (FractionRing R) d * IsLocalization.mk' (FractionRing R) a₂ s₂ = _
      rw [IsFractionRing.mk'_eq_div]
      have hs₂0 : algebraMap R (FractionRing R) s₂.val ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr
          (nonZeroDivisors.ne_zero s₂.property)
      dsimp only [d]
      rw [map_mul, map_mul, mul_assoc, mul_div_cancel₀ _ hs₂0,
        mul_comm (algebraMap R (FractionRing R) s₁.val)]
    have hfg_img :
        (Submodule.span R {e (IsLocalization.mk' (FractionRing R) a₁ s₁)} ⊓
          Submodule.span R {e (IsLocalization.mk' (FractionRing R) a₂ s₂)} :
            Submodule R (FractionRing R)).FG := by
      rw [hex, hey, ← map_algebraMap_inf_span]
      exact Submodule.FG.map (Algebra.linearMap R (FractionRing R))
        (h (a₁ * s₂.val) (a₂ * s₁.val))
    simpa only [e.symm_apply_apply] using fg_inf_span_map_equiv e.symm hfg_img

omit [IsDomain R] in
private lemma map_lsmul_divColon (a b : R) :
    Submodule.map (LinearMap.lsmul R R b) (PaperLib.Ideal.divColon a b) =
      (Ideal.span {a} ⊓ Ideal.span {b} : Ideal R) := by
  ext x
  rw [Submodule.mem_map]
  change (∃ u, u ∈ PaperLib.Ideal.divColon a b ∧ b * u = x) ↔
    x ∈ Ideal.span {a} ⊓ Ideal.span {b}
  rw [Ideal.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨u, haub, rfl⟩
    rw [PaperLib.Ideal.mem_divColon_iff, mul_comm u b] at haub
    exact ⟨haub, ⟨u, rfl⟩⟩
  · rintro ⟨hax, ⟨u, rfl⟩⟩
    exact ⟨u, PaperLib.Ideal.mem_divColon_iff.mpr (by rwa [mul_comm u b]), rfl⟩

/-- An integral domain $R$ is a finite conductor domain if and only if every divisibility colon
ideal `PaperLib.Ideal.divColon a b = ((a) : b)` is finitely generated. -/
theorem isFiniteConductorDomain_iff_colon_fg :
    IsFiniteConductorDomain R ↔ ∀ a b : R, (PaperLib.Ideal.divColon a b).FG := by
  rw [isFiniteConductorDomain_iff_ideal_inf_fg]
  constructor
  · intro h a b
    by_cases hb : b = 0
    · subst hb
      rw [PaperLib.Ideal.divColon_zero_right]
      exact ⟨{1}, by simp⟩
    · let φ : R →ₗ[R] R := LinearMap.lsmul R R b
      have hinj : Function.Injective φ := fun u v huv ↦ mul_left_cancel₀ hb huv
      exact Submodule.fg_of_fg_map_injective φ hinj
        ((map_lsmul_divColon a b).symm ▸ h a b)
  · intro h a b
    exact (map_lsmul_divColon a b) ▸ Submodule.FG.map (LinearMap.lsmul R R b) (h a b)

end Equivalence

end Ring

section RingEquiv

private theorem fg_inf_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (h : ∀ a b : R, (Ideal.span {a} ⊓ Ideal.span {b} : Ideal R).FG) (x y : S) :
    (Ideal.span {x} ⊓ Ideal.span {y} : Ideal S).FG := by
  have hmap :
      (Ideal.span {e.symm x} ⊓ Ideal.span {e.symm y} : Ideal R).map (e : R →+* S) =
        Ideal.span {x} ⊓ Ideal.span {y} := by
    ext z
    rw [Ideal.mem_map_iff_of_surjective (e : R →+* S) e.surjective, Ideal.mem_inf,
      Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [Ideal.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at hw
      exact ⟨by simpa using map_dvd (e : R →+* S) hw.1,
        by simpa using map_dvd (e : R →+* S) hw.2⟩
    · rintro ⟨hx, hy⟩
      refine ⟨e.symm z, Ideal.mem_inf.mpr ⟨?_, ?_⟩, e.apply_symm_apply z⟩
      · exact Ideal.mem_span_singleton.mpr (map_dvd (e.symm : S →+* R) hx)
      · exact Ideal.mem_span_singleton.mpr (map_dvd (e.symm : S →+* R) hy)
  have hfg_ideal :
      ((Ideal.span {e.symm x} ⊓ Ideal.span {e.symm y} : Ideal R).map (e : R →+* S)).FG := by
    obtain ⟨s, hs⟩ := h (e.symm x) (e.symm y)
    classical
    refine ⟨s.image (e : R →+* S), ?_⟩
    rw [Finset.coe_image, ← Ideal.map_span, hs]
  exact hmap ▸ hfg_ideal

/-- Being a finite conductor domain is invariant under ring equivalences. -/
theorem RingEquiv.isFiniteConductorDomain_iff {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] (e : R ≃+* S) :
    Ring.IsFiniteConductorDomain R ↔ Ring.IsFiniteConductorDomain S := by
  rw [Ring.isFiniteConductorDomain_iff_ideal_inf_fg, Ring.isFiniteConductorDomain_iff_ideal_inf_fg]
  exact ⟨fg_inf_of_ringEquiv e, fg_inf_of_ringEquiv e.symm⟩

end RingEquiv

/-! ### Hierarchy and localization permanence -/

namespace Ring

section Hierarchy

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Every coherent integral domain (`TauCeti.IsCoherentRing R`) is a finite conductor domain. -/
instance (priority := 100) IsFiniteConductorDomain.of_isCoherentRing [TauCeti.IsCoherentRing R] :
    IsFiniteConductorDomain R := by
  rw [isFiniteConductorDomain_iff_ideal_inf_fg]
  have hchase := (TauCeti.isCoherentRing_iff_forall_fg_inf_and_annihilator (R := R)).mp ‹_›
  intro a b
  exact hchase.1 (Submodule.fg_span_singleton a) (Submodule.fg_span_singleton b)

/-- Every GCD domain (`IsGCDMonoid R`) is a finite conductor domain. -/
instance (priority := 100) IsFiniteConductorDomain.of_isGCDMonoid [IsGCDMonoid R] :
    IsFiniteConductorDomain R := by
  rw [isFiniteConductorDomain_iff_ideal_inf_fg]
  obtain ⟨_⟩ := ‹IsGCDMonoid R›
  intro a b
  rw [PaperLib.Ideal.span_singleton_inf_span_singleton_eq_span_lcm]
  exact Submodule.fg_span_singleton _

/-- Every Prüfer domain (`IsPruferDomain R`) is a finite conductor domain. -/
theorem IsFiniteConductorDomain.of_isPruferDomain [IsPruferDomain R] :
    IsFiniteConductorDomain R := by
  have : TauCeti.IsCoherentRing R := IsPruferDomain.isCoherentRing
  infer_instance

/-- Every Noetherian integral domain (`IsNoetherianRing R`) is a finite conductor domain. -/
theorem IsFiniteConductorDomain.of_isNoetherianRing [IsNoetherianRing R] :
    IsFiniteConductorDomain R :=
  inferInstance

/-- Every Bézout domain (`IsBezout R`) is a finite conductor domain. -/
theorem IsFiniteConductorDomain.of_isBezout [IsBezout R] :
    IsFiniteConductorDomain R :=
  IsFiniteConductorDomain.of_isPruferDomain

end Hierarchy

section Localization

variable {R : Type*} [CommRing R] [IsDomain R] [IsFiniteConductorDomain R]

omit [IsDomain R] [IsFiniteConductorDomain R] in
private lemma fg_ideal_map {S : Type*} [CommRing S] (f : R →+* S) {I : Ideal R} (hI : I.FG) :
    (I.map f).FG := by
  obtain ⟨s, rfl⟩ := hI
  classical
  exact ⟨s.image f, by rw [Ideal.map_span, Finset.coe_image]⟩

/-- Any integral domain localization $S$ of a finite conductor domain $R$ at a submonoid
$W \subseteq R$ is a finite conductor domain. -/
theorem IsFiniteConductorDomain.of_isLocalization (W : Submonoid R) (S : Type*) [CommRing S]
    [IsDomain S] [Algebra R S] [IsLocalization W S] :
    IsFiniteConductorDomain S := by
  rw [isFiniteConductorDomain_iff_ideal_inf_fg]
  intro x y
  obtain ⟨⟨a₁, w₁⟩, hx⟩ := IsLocalization.surj W x
  obtain ⟨⟨a₂, w₂⟩, hy⟩ := IsLocalization.surj W y
  obtain ⟨u₁, hu₁⟩ := IsLocalization.map_units S w₁
  obtain ⟨u₂, hu₂⟩ := IsLocalization.map_units S w₂
  have hx_span : Ideal.span {x} = Ideal.span {algebraMap R S a₁} := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨↑u₁⁻¹, by
        calc x = (x * ↑u₁) * ↑u₁⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
          _ = algebraMap R S a₁ * ↑u₁⁻¹ := by rw [hu₁, hx]⟩
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨↑u₁, by rw [hu₁, hx]⟩
  have hy_span : Ideal.span {y} = Ideal.span {algebraMap R S a₂} := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨↑u₂⁻¹, by
        calc y = (y * ↑u₂) * ↑u₂⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
          _ = algebraMap R S a₂ * ↑u₂⁻¹ := by rw [hu₂, hy]⟩
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨↑u₂, by rw [hu₂, hy]⟩
  have hinf :
      (Ideal.span {a₁} ⊓ Ideal.span {a₂} : Ideal R).map (algebraMap R S) =
        Ideal.span {x} ⊓ Ideal.span {y} := by
    rw [IsLocalization.map_inf (S := S) W, Ideal.map_span, Set.image_singleton, Ideal.map_span,
      Set.image_singleton, hx_span, hy_span]
  have hRfg : (Ideal.span {a₁} ⊓ Ideal.span {a₂} : Ideal R).FG :=
    (isFiniteConductorDomain_iff_ideal_inf_fg.mp ‹_›) a₁ a₂
  exact hinf ▸ fg_ideal_map (algebraMap R S) hRfg

end Localization

end Ring

/-- The canonical localization `Localization W` of a finite conductor domain $R$ at a submonoid
$W \le R^0$ is a finite conductor domain. -/
theorem Localization.isFiniteConductorDomain_of_le_nonZeroDivisors {R : Type*} [CommRing R]
    [IsDomain R] [Ring.IsFiniteConductorDomain R] {W : Submonoid R} (hW : W ≤ R⁰) :
    let _ : IsDomain (Localization W) := IsLocalization.isDomain_localization hW
    Ring.IsFiniteConductorDomain (Localization W) := by
  let _ : IsDomain (Localization W) := IsLocalization.isDomain_localization hW
  exact Ring.IsFiniteConductorDomain.of_isLocalization W (Localization W)

/-! ### Concrete positive and negative separation witnesses -/

namespace Ring

/-- Positive witness: $\mathbb{Z}$ is a finite conductor domain. -/
theorem isFiniteConductorDomain_int : IsFiniteConductorDomain ℤ :=
  inferInstance

/-- Positive non-Bézout witness: $\mathbb{Z}[X]$ is a finite conductor domain. -/
theorem isFiniteConductorDomain_polynomial_int : IsFiniteConductorDomain (Polynomial ℤ) :=
  inferInstance

private lemma ratFunc_X_pow_linearIndependent :
    LinearIndependent ℚ (fun n : ℕ ↦ (RatFunc.X : RatFunc ℚ) ^ n) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hC : ∀ c : ℚ, RatFunc.C c = algebraMap ℚ (RatFunc ℚ) c := fun c ↦ by
    rw [eq_ratCast (RatFunc.C : ℚ →+* RatFunc ℚ) c, eq_ratCast (algebraMap ℚ (RatFunc ℚ)) c]
  have hsum :
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (∑ j ∈ s, Polynomial.monomial j (g j)) = 0 := by
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hg
    rw [RatFunc.algebraMap_monomial, hC (g j), ← Algebra.smul_def]
  have hpoly : ∑ j ∈ s, Polynomial.monomial j (g j) = 0 :=
    IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) (by rwa [map_zero])
  have hcoeff := congrArg (fun p : Polynomial ℚ ↦ p.coeff i) hpoly
  simpa only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
    Finset.sum_ite_eq, hi, ↓reduceIte, Polynomial.coeff_zero] using hcoeff

/-- Negative witness: the polynomial composite $\mathbb{Q} + X\,\mathbb{Q}(T)[X]$ is an integral
domain that fails to be a finite conductor domain, witnessed by $(T X) \cap (X)$. -/
theorem not_isFiniteConductorDomain_ratPolyComposite :
    ¬ IsFiniteConductorDomain
      ↥((algebraMap ℚ (RatFunc ℚ)).range.comap
        (Polynomial.evalRingHom (0 : RatFunc ℚ))) := by
  classical
  let K : Subring (RatFunc ℚ) := (algebraMap ℚ (RatFunc ℚ)).range
  let R : Subring (Polynomial (RatFunc ℚ)) := K.comap (Polynomial.evalRingHom (0 : RatFunc ℚ))
  intro hfc
  have ha_mem : Polynomial.C RatFunc.X * Polynomial.X ∈ R := by
    change Polynomial.eval 0 (Polynomial.C RatFunc.X * Polynomial.X) ∈ K
    simp only [Polynomial.eval_mul, Polynomial.eval_X, mul_zero]
    exact K.zero_mem
  have hb_mem : (Polynomial.X : Polynomial (RatFunc ℚ)) ∈ R := by
    change Polynomial.eval 0 (Polynomial.X : Polynomial (RatFunc ℚ)) ∈ K
    simp only [Polynomial.eval_X]
    exact K.zero_mem
  let a : R := ⟨Polynomial.C RatFunc.X * Polynomial.X, ha_mem⟩
  let b : R := ⟨Polynomial.X, hb_mem⟩
  have hfg : (Ideal.span {a} ⊓ Ideal.span {b} : Ideal R).FG :=
    (isFiniteConductorDomain_iff_ideal_inf_fg.mp hfc) a b
  obtain ⟨s, hs⟩ := hfg
  have hX_inj : Function.Injective (algebraMap (Polynomial ℚ) (RatFunc ℚ)) :=
    IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)
  have hRatX_coeff : ∀ c₁ c₂ : ℚ,
      algebraMap ℚ (RatFunc ℚ) c₁ * RatFunc.X = algebraMap ℚ (RatFunc ℚ) c₂ → c₁ = 0 := by
    intro c₁ c₂ heq
    have hC : ∀ c : ℚ, RatFunc.C c = algebraMap ℚ (RatFunc ℚ) c := fun c ↦ by
      rw [eq_ratCast (RatFunc.C : ℚ →+* RatFunc ℚ) c, eq_ratCast (algebraMap ℚ (RatFunc ℚ)) c]
    have hpoly : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C c₁ * Polynomial.X) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C c₂) := by
      rw [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
        hC c₁, hC c₂]
      exact heq
    have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) (hX_inj hpoly)
    simpa only [Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C_succ] using hc
  have hf_coeff : ∀ f ∈ Ideal.span {a} ⊓ Ideal.span {b},
      f.val.coeff 0 = 0 ∧ f.val.coeff 1 = 0 := by
    intro f hf
    rw [Ideal.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at hf
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hf
    have hp1 : f.val = (p.val * Polynomial.C RatFunc.X) * Polynomial.X := by
      have := congrArg Subtype.val hp
      change f.val = (Polynomial.C RatFunc.X * Polynomial.X) * p.val at this
      rw [this]
      ring
    have hq1 : f.val = Polynomial.X * q.val := congrArg Subtype.val hq
    have hf0 : f.val.coeff 0 = 0 := by
      rw [hq1, mul_comm, Polynomial.coeff_mul_X_zero]
    have hp0 : p.val.coeff 0 ∈ K := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact p.property
    have hq0 : q.val.coeff 0 ∈ K := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact q.property
    obtain ⟨c₁, hc₁⟩ := hp0
    obtain ⟨c₂, hc₂⟩ := hq0
    have hf1_p : f.val.coeff 1 = p.val.coeff 0 * RatFunc.X := by
      rw [hp1, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
    have hf1_q : f.val.coeff 1 = q.val.coeff 0 := by
      rw [hq1, mul_comm, Polynomial.coeff_mul_X]
    have hc10 : c₁ = 0 := hRatX_coeff c₁ c₂ (by rw [hc₁, hc₂, ← hf1_p, ← hf1_q])
    have hp_zero : p.val.coeff 0 = 0 := by rw [← hc₁, hc10, map_zero]
    exact ⟨hf0, by rw [hf1_p, hp_zero, zero_mul]⟩
  let V : Submodule ℚ (RatFunc ℚ) :=
    Submodule.span ℚ (s.image (fun g : R ↦ g.val.coeff 2) : Set (RatFunc ℚ))
  have hmem_V : ∀ f ∈ Ideal.span {a} ⊓ Ideal.span {b}, f.val.coeff 2 ∈ V := by
    intro f hf
    rw [← hs] at hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · intro g hg
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg))
    · change (0 : Polynomial (RatFunc ℚ)).coeff 2 ∈ V
      rw [Polynomial.coeff_zero]
      exact V.zero_mem
    · intro u v _ _ hu hv
      change (u.val + v.val).coeff 2 ∈ V
      rw [Polynomial.coeff_add]
      exact V.add_mem hu hv
    · intro r g hg_mem hg_V
      have hg_inf : g ∈ Ideal.span {a} ⊓ Ideal.span {b} := hs ▸ hg_mem
      obtain ⟨hg0, hg1⟩ := hf_coeff g hg_inf
      have hmul_coeff : (r • g).val.coeff 2 = r.val.coeff 0 * g.val.coeff 2 := by
        change (r.val * g.val).coeff 2 = r.val.coeff 0 * g.val.coeff 2
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
          Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
          Finset.sum_singleton]
        simp [hg0, hg1]
      have hr0 : r.val.coeff 0 ∈ K := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        exact r.property
      obtain ⟨c, hc⟩ := hr0
      rw [hmul_coeff, ← hc, ← Algebra.smul_def]
      exact V.smul_mem c hg_V
  have hpow_mem_V : ∀ n : ℕ, (RatFunc.X : RatFunc ℚ) ^ n ∈ V := by
    intro n
    have hfn_mem : Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ n) * Polynomial.X ^ 2 ∈ R := by
      change Polynomial.eval 0
        (Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ n) * Polynomial.X ^ 2) ∈ K
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact K.zero_mem
    let fn : R := ⟨Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ n) * Polynomial.X ^ 2, hfn_mem⟩
    have hpa_mem : Polynomial.C
        ((RatFunc.X : RatFunc ℚ) ^ n * (RatFunc.X : RatFunc ℚ)⁻¹) * Polynomial.X ∈ R := by
      change Polynomial.eval 0 _ ∈ K
      simp only [Polynomial.eval_mul, Polynomial.eval_X, mul_zero]
      exact K.zero_mem
    have hqb_mem : Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ n) * Polynomial.X ∈ R := by
      change Polynomial.eval 0 _ ∈ K
      simp only [Polynomial.eval_mul, Polynomial.eval_X, mul_zero]
      exact K.zero_mem
    have hfn_a : fn ∈ Ideal.span {a} := by
      rw [Ideal.mem_span_singleton]
      refine ⟨⟨Polynomial.C
          ((RatFunc.X : RatFunc ℚ) ^ n * (RatFunc.X : RatFunc ℚ)⁻¹) * Polynomial.X,
        hpa_mem⟩, Subtype.ext ?_⟩
      change Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ n) * Polynomial.X ^ 2 =
        (Polynomial.C RatFunc.X * Polynomial.X) *
          (Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ n * (RatFunc.X : RatFunc ℚ)⁻¹) *
            Polynomial.X)
      have hX0 : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
      have hmul : (Polynomial.C RatFunc.X * Polynomial.X) *
          (Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ n * (RatFunc.X : RatFunc ℚ)⁻¹) *
            Polynomial.X) =
          Polynomial.C (RatFunc.X * ((RatFunc.X : RatFunc ℚ) ^ n * (RatFunc.X : RatFunc ℚ)⁻¹)) *
            Polynomial.X ^ 2 := by
        simp only [Polynomial.C_mul]
        ring
      rw [hmul, mul_comm (RatFunc.X : RatFunc ℚ), mul_assoc, inv_mul_cancel₀ hX0, mul_one]
    have hfn_b : fn ∈ Ideal.span {b} := by
      rw [Ideal.mem_span_singleton]
      refine ⟨⟨Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ n) * Polynomial.X, hqb_mem⟩,
        Subtype.ext ?_⟩
      change Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ n) * Polynomial.X ^ 2 =
        Polynomial.X * (Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ n) * Polynomial.X)
      ring
    have hcoeff : fn.val.coeff 2 = (RatFunc.X : RatFunc ℚ) ^ n := by
      change (Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ n) * Polynomial.X ^ 2).coeff 2 =
        (RatFunc.X : RatFunc ℚ) ^ n
      rw [Polynomial.coeff_C_mul_X_pow]
      simp
    rw [← hcoeff]
    exact hmem_V fn (Ideal.mem_inf.mpr ⟨hfn_a, hfn_b⟩)
  have hlin : LinearIndependent ℚ
      (fun n : ℕ ↦ (⟨(RatFunc.X : RatFunc ℚ) ^ n, hpow_mem_V n⟩ : V)) :=
    ratFunc_X_pow_linearIndependent.of_comp V.subtype
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Finset.finite_toSet _)
  have hcard : ∀ n : ℕ, n ≤ Module.finrank ℚ V := fun n ↦ by
    have hlin_fin : LinearIndependent ℚ
        (fun i : Fin n ↦ (⟨(RatFunc.X : RatFunc ℚ) ^ (i : ℕ), hpow_mem_V i⟩ : V)) :=
      hlin.comp Fin.val Fin.val_injective
    have hle := hlin_fin.fintype_card_le_finrank
    rwa [Fintype.card_fin] at hle
  have hlt := hcard (Module.finrank ℚ V + 1)
  omega

end Ring
