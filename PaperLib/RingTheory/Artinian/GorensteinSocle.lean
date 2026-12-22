module

public import PaperLib.RingTheory.Artinian.QuasiFrobenius
public import Mathlib.RingTheory.Length
public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.Algebra.Module.Submodule.Essential
public import TauCeti.RingTheory.SimpleModule.Socle
public import TauCeti.RingTheory.TrivSqZeroExt
import TauCeti.RingTheory.Length

/-!
# Gorenstein Artinian Local Rings, Socle Essentiality, and Canonical Modules

This module develops the ideal socle functor $\mathrm{Soc}_I(M) = (0 :_M I)$ (`Ideal.socle`,
`Ideal.socleMap`, `Ideal.socleEquiv`), its unification over local rings $(R, \mathfrak{m}_R)$ with
the intrinsic module socle `TauCeti.socle`, essentiality (`TauCeti.IsEssential`) and injectivity
detection, Gorenstein Artinian local rings (`IsLocalRing.IsGorensteinArtin`) and the local
Ikeda–Nakayama six-way equivalence with `IsQuasiFrobeniusRing`, trivial square-zero extension socle
and length formulas, and zero-dimensional canonical modules (`Module.IsCanonicalModule`).

## Main declarations

- `Ideal.socle`, `Ideal.socleMap`, `Ideal.socleEquiv`, `Ideal.socleProdEquiv`, `Ideal.soclePiEquiv`:
  ideal socle functor $(0 :_M I)$, left exactness, and product decompositions.
- `IsLocalRing.socle_maximalIdeal_eq_socle`, `IsLocalRing.isEssential_socle_maximalIdeal`,
  `LinearMap.injective_iff_socleMap_maximalIdeal_injective`: unification with `TauCeti.socle`,
  essentiality via `TauCeti.IsEssential`, and injectivity detection.
- `IsLocalRing.IsGorensteinArtin`, `RingEquiv.isGorensteinArtin_iff`,
  `IsLocalRing.isGorensteinArtin_tfae`: Gorenstein Artinian local rings and the six-way equivalence.
- `TrivSqZeroExt.socle_maximalIdeal_eq_maximalIdeal`, `DualNumber.isGorensteinArtin`,
  `TrivSqZeroExt.not_isGorensteinArtin_prod_self`: square-zero extension socle/length witnesses.
- `Module.IsCanonicalModule`, `LinearEquiv.isCanonicalModule_iff`,
  `IsLocalRing.isCanonicalModule_self_iff_isGorensteinArtin`: canonical modules over Artinian local
  rings.
-/

@[expose] public section
section IdealSocleDefs

namespace Ideal
section CommSemiring
variable {R : Type*} [CommSemiring R]

/-- The `I`-socle `(0 :_M I) = {x : M | ∀ a ∈ I, a • x = 0}` of an `R`-module `M`. -/
def socle (I : Ideal R) (M : Type*) [AddCommMonoid M] [Module R M] : Submodule R M where
  carrier := {x : M | ∀ a ∈ I, a • x = 0}
  add_mem' hx hy a ha := by rw [smul_add, hx a ha, hy a ha, add_zero]
  zero_mem' a _ := smul_zero a
  smul_mem' r x hx a ha := by rw [smul_comm, hx a ha, smul_zero]

/-- Carrier set of `Ideal.socle`. -/
lemma socle_def (I : Ideal R) (M : Type*) [AddCommMonoid M] [Module R M] :
    (I.socle M : Set M) = {x : M | ∀ a ∈ I, a • x = 0} := rfl

variable {M N P : Type*}
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- Membership in `I.socle M` means annihilation by every element of `I`. -/
@[simp, grind =]
theorem mem_socle_iff {I : Ideal R} {x : M} : x ∈ I.socle M ↔ ∀ a ∈ I, a • x = 0 := Iff.rfl

variable (M) in
/-- The `(⊥ : Ideal R)`-socle of `M` is `⊤`. -/
@[simp]
theorem socle_bot : (⊥ : Ideal R).socle M = ⊤ := by ext; simp

variable (M) in
/-- The `(⊤ : Ideal R)`-socle of `M` is `⊥`. -/
@[simp]
theorem socle_top : (⊤ : Ideal R).socle M = ⊥ := by
  ext x; simp only [mem_socle_iff, Submodule.mem_bot]
  exact ⟨fun h ↦ by simpa using h 1 Submodule.mem_top, fun h a _ ↦ by rw [h, smul_zero]⟩

/-- The `(I ⊔ J)`-socle of `M` is the intersection `I.socle M ⊓ J.socle M`. -/
theorem socle_sup (I J : Ideal R) : (I ⊔ J).socle M = I.socle M ⊓ J.socle M := by
  ext x; simp only [mem_socle_iff, Submodule.mem_inf]
  refine ⟨fun h ↦ ⟨fun a ha ↦ h a (Submodule.mem_sup_left ha),
    fun b hb ↦ h b (Submodule.mem_sup_right hb)⟩, fun ⟨hI, hJ⟩ c hc ↦ ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hc
  rw [add_smul, hI a ha, hJ b hb, add_zero]

variable (M) in
/-- `I ↦ I.socle M` reverses inclusion of ideals. -/
theorem socle_antitone : Antitone (fun I : Ideal R ↦ I.socle M) :=
  fun _ _ hIJ _ hx a ha ↦ hx a (hIJ ha)

/-- On the regular module `R`, the `I`-socle coincides with `I.annihilator`. -/
theorem socle_self_eq_annihilator (I : Ideal R) : I.socle R = I.annihilator := by
  ext r; simp [mem_socle_iff, Submodule.mem_annihilator, mul_comm]

/-- Double ideal-socle unit inclusion `I ≤ Ideal.socle (I.socle R) R`. -/
theorem le_socle_socle (I : Ideal R) : I ≤ Ideal.socle (I.socle R) R := by
  rw [socle_self_eq_annihilator, socle_self_eq_annihilator]
  exact Ideal.le_annihilator_annihilator I

/-- Functorial `R`-linear restriction `I.socle M →ₗ[R] I.socle N` of `f : M →ₗ[R] N`. -/
def socleMap (I : Ideal R) (f : M →ₗ[R] N) : I.socle M →ₗ[R] I.socle N where
  toFun x := ⟨f x.val, fun a ha ↦ by rw [← f.map_smul, x.property a ha, map_zero]⟩
  map_add' x y := Subtype.ext (f.map_add x.val y.val)
  map_smul' r x := Subtype.ext (f.map_smul r x.val)

/-- Pointwise unfolding formula for `Ideal.socleMap`. -/
lemma socleMap_def (I : Ideal R) (f : M →ₗ[R] N) (x : I.socle M) :
    I.socleMap f x = ⟨f x.val, fun a ha ↦ by rw [← f.map_smul, x.property a ha, map_zero]⟩ := rfl

/-- Coercion of `I.socleMap f x` to `N` evaluates to `f x.1`. -/
@[simp, grind =]
theorem coe_socleMap_apply (I : Ideal R) (f : M →ₗ[R] N) (x : I.socle M) :
    (I.socleMap f x : N) = f x.val := rfl

/-- `Ideal.socleMap` sends `LinearMap.id` to `LinearMap.id`. -/
@[simp]
theorem socleMap_id (I : Ideal R) : I.socleMap (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  ext; rfl

/-- `Ideal.socleMap` commutes with composition of linear maps. -/
@[simp]
theorem socleMap_comp (I : Ideal R) (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    I.socleMap (g.comp f) = (I.socleMap g).comp (I.socleMap f) := by ext; rfl

/-- `Ideal.socleMap` preserves injectivity. -/
theorem socleMap_injective_of_injective (I : Ideal R) {f : M →ₗ[R] N} (hf : Function.Injective f) :
    Function.Injective (I.socleMap f) :=
  fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))

/-- Functorial `R`-linear equivalence `I.socle M ≃ₗ[R] I.socle N` induced by `e : M ≃ₗ[R] N`. -/
def socleEquiv (I : Ideal R) (e : M ≃ₗ[R] N) : I.socle M ≃ₗ[R] I.socle N :=
  LinearEquiv.ofLinearMap (I.socleMap e.toLinearMap) (I.socleMap e.symm.toLinearMap)
    (by ext; simp) (by ext; simp)

/-- Underlying linear map of `Ideal.socleEquiv`. -/
lemma socleEquiv_def (I : Ideal R) (e : M ≃ₗ[R] N) :
    (I.socleEquiv e).toLinearMap = I.socleMap e.toLinearMap := rfl

/-- Coercion of `I.socleEquiv e x` to `N` evaluates to `e x.1`. -/
@[simp, grind =]
theorem coe_socleEquiv_apply (I : Ideal R) (e : M ≃ₗ[R] N) (x : I.socle M) :
    (I.socleEquiv e x : N) = e x.val := rfl

/-- `Ideal.socleEquiv` sends `LinearEquiv.refl` to `LinearEquiv.refl`. -/
@[simp]
theorem socleEquiv_refl (I : Ideal R) :
    I.socleEquiv (LinearEquiv.refl R M) = LinearEquiv.refl R (I.socle M) := by ext; rfl

/-- `Ideal.socleEquiv` commutes with `LinearEquiv.symm`. -/
@[simp]
theorem socleEquiv_symm (I : Ideal R) (e : M ≃ₗ[R] N) :
    (I.socleEquiv e).symm = I.socleEquiv e.symm := by ext; rfl

/-- `Ideal.socleEquiv` commutes with `LinearEquiv.trans`. -/
@[simp]
theorem socleEquiv_trans (I : Ideal R) (e₁ : M ≃ₗ[R] N) (e₂ : N ≃ₗ[R] P) :
    I.socleEquiv (e₁.trans e₂) = (I.socleEquiv e₁).trans (I.socleEquiv e₂) := by ext; rfl

/-- Left exactness of `Ideal.socle`: embedded kernel of `I.socleMap f` is `f.ker ⊓ I.socle M`. -/
theorem map_subtype_ker_socleMap (I : Ideal R) (f : M →ₗ[R] N) :
    (LinearMap.ker (I.socleMap f)).map (I.socle M).subtype = LinearMap.ker f ⊓ I.socle M := by
  ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Subtype.exists,
    Submodule.mem_inf, Subtype.ext_iff, coe_socleMap_apply, ZeroMemClass.coe_zero]
  exact ⟨by rintro ⟨y, hy, hfy, rfl⟩; exact ⟨hfy, hy⟩, fun ⟨hfx, hx⟩ ↦ ⟨x, hx, hfx, rfl⟩⟩

/-- Binary product compatibility `I.socle (M × N) ≃ₗ[R] I.socle M × I.socle N`. -/
def socleProdEquiv (I : Ideal R) (M₁ N₁ : Type*) [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid N₁] [Module R N₁] : I.socle (M₁ × N₁) ≃ₗ[R] I.socle M₁ × I.socle N₁ where
  toFun x := (⟨x.val.1, fun a ha ↦ congrArg Prod.fst (x.property a ha)⟩,
    ⟨x.val.2, fun a ha ↦ congrArg Prod.snd (x.property a ha)⟩)
  invFun x := ⟨(x.1.val, x.2.val), fun a ha ↦ Prod.ext (x.1.property a ha) (x.2.property a ha)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `Ideal.socleProdEquiv`. -/
@[simp]
theorem socleProdEquiv_apply (I : Ideal R) (x : I.socle (M × N)) :
    I.socleProdEquiv M N x =
      (⟨x.val.1, fun a ha ↦ congrArg Prod.fst (x.property a ha)⟩,
       ⟨x.val.2, fun a ha ↦ congrArg Prod.snd (x.property a ha)⟩) := rfl

/-- Inverse evaluation of `Ideal.socleProdEquiv`. -/
@[simp]
theorem socleProdEquiv_symm_apply (I : Ideal R) (x : I.socle M × I.socle N) :
    ((I.socleProdEquiv M N).symm x : M × N) = (x.1.val, x.2.val) := rfl

/-- Arbitrary indexed product compatibility `I.socle (∀ j, M j) ≃ₗ[R] ∀ j, I.socle (M j)`. -/
def soclePiEquiv (I : Ideal R) {ι : Type*} (M : ι → Type*) [∀ j, AddCommMonoid (M j)]
    [∀ j, Module R (M j)] : I.socle (∀ j, M j) ≃ₗ[R] ∀ j, I.socle (M j) where
  toFun x j := ⟨x.val j, fun a ha ↦ congrFun (x.property a ha) j⟩
  invFun x := ⟨fun j ↦ (x j).val, fun a ha ↦ funext fun j ↦ (x j).property a ha⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coordinatewise forward evaluation of `Ideal.soclePiEquiv`. -/
@[simp]
theorem coe_soclePiEquiv_apply (I : Ideal R) {ι : Type*} {M : ι → Type*}
    [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)] (x : I.socle (∀ j, M j)) (j : ι) :
    (I.soclePiEquiv M x j : M j) = x.val j := rfl

/-- Coordinatewise inverse evaluation of `Ideal.soclePiEquiv`. -/
@[simp]
theorem coe_soclePiEquiv_symm_apply (I : Ideal R) {ι : Type*} {M : ι → Type*}
    [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)] (x : ∀ j, I.socle (M j)) (j : ι) :
    ((I.soclePiEquiv M).symm x : ∀ j, M j) j = (x j).val := rfl
end CommSemiring
end Ideal

/-- A commutative local ring `(R, 𝔪_R)` is a *Gorenstein Artinian local ring* when `R` is an
Artinian ring and its maximal-ideal socle `(IsLocalRing.maximalIdeal R).socle R` has `R`-module
length `1`. -/
class IsLocalRing.IsGorensteinArtin (R : Type*) [CommRing R] [IsLocalRing R] : Prop where
  /-- Every Gorenstein Artinian local ring is Artinian. -/
  isArtinianRing : IsArtinianRing R
  /-- The maximal-ideal socle of `R` has length `1`. -/
  length_socle_eq_one : Module.length R ((IsLocalRing.maximalIdeal R).socle R) = 1

attribute [instance 50] IsLocalRing.IsGorensteinArtin.isArtinianRing

/-- Unfolding characterization of `IsLocalRing.IsGorensteinArtin` over an Artinian local ring. -/
@[grind =]
theorem IsLocalRing.isGorensteinArtin_iff {R : Type*} [CommRing R] [IsLocalRing R]
    [IsArtinianRing R] :
    IsLocalRing.IsGorensteinArtin R ↔
      Module.length R ((IsLocalRing.maximalIdeal R).socle R) = 1 :=
  ⟨fun h ↦ h.length_socle_eq_one, fun h ↦ ⟨inferInstance, h⟩⟩

/-- Over a commutative local ring `(R, 𝔪_R)`, an `R`-module `M` is a *zero-dimensional canonical
module* (i.e. an Artinian local canonical module) if `R` is Artinian, `M` is finitely generated,
satisfies Baer's injectivity criterion, and has socle length `1`. -/
structure Module.IsCanonicalModule (R M : Type*) [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] : Prop where
  /-- The base local ring of a zero-dimensional canonical module is Artinian. -/
  isArtinianRing : IsArtinianRing R
  /-- A canonical module is finitely generated. -/
  finite : Module.Finite R M
  /-- A canonical module satisfies Baer's injectivity criterion. -/
  baer : Module.Baer R M
  /-- The maximal-ideal socle of a canonical module has length `1`. -/
  length_socle_eq_one : Module.length R ((IsLocalRing.maximalIdeal R).socle M) = 1

/-- Unfolding characterization of `Module.IsCanonicalModule` over an Artinian local ring. -/
@[grind =]
theorem Module.isCanonicalModule_iff {R M : Type*} [CommRing R] [IsLocalRing R] [IsArtinianRing R]
    [AddCommGroup M] [Module R M] :
    Module.IsCanonicalModule R M ↔
      Module.Finite R M ∧ Module.Baer R M ∧
        Module.length R ((IsLocalRing.maximalIdeal R).socle M) = 1 :=
  ⟨fun h ↦ ⟨h.finite, h.baer, h.length_socle_eq_one⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨inferInstance, h₁, h₂, h₃⟩⟩
end IdealSocleDefs
section SocleUnificationAndEssentiality
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Length additivity along `0 → K → M → M ⧸ K → 0`. -/
theorem Submodule.length_add_length_quotient (K : Submodule R M) :
    Module.length R K + Module.length R (M ⧸ K) = Module.length R M :=
  (Module.length_eq_add_of_exact K.subtype K.mkQ (Submodule.subtype_injective K)
    (Submodule.mkQ_surjective K) (LinearMap.exact_subtype_mkQ K)).symm

/-- Covering step `A ⋖ B` of submodules gives `Module.length R B = Module.length R A + 1`. -/
theorem Submodule.length_eq_add_one_of_covBy {A B : Submodule R M} (h : A ⋖ B) :
    Module.length R B = Module.length R A + 1 := by
  have : IsSimpleModule R (B ⧸ A.comap B.subtype) := (covBy_iff_quot_is_simple h.le).mp h
  have e : ↥(A.comap B.subtype) ≃ₗ[R] A :=
    (Submodule.equivMapOfInjective B.subtype Subtype.val_injective _).trans
      (LinearEquiv.ofEq _ _ (by simp [Submodule.map_comap_subtype, inf_eq_right.mpr h.le]))
  rw [← Submodule.length_add_length_quotient (A.comap B.subtype), e.length_eq,
    Module.length_eq_one R (B ⧸ A.comap B.subtype)]

/-- In a finite-length module, `A ≤ B` and `Module.length R B ≤ Module.length R A` force `A = B`. -/
theorem Submodule.eq_of_le_of_length_ge [IsArtinian R M] [IsNoetherian R M]
    {A B : Submodule R M} (hAB : A ≤ B) (hlen : Module.length R B ≤ Module.length R A) : A = B := by
  refine hAB.eq_of_not_lt fun hlt ↦ hlen.not_gt ?_
  simpa only [Module.length_submodule] using Submodule.height_strictMono hlt

/-- An injective linear map into a finite-length module of equal length is bijective. -/
theorem LinearMap.bijective_of_injective_of_length_eq [IsArtinian R N] [IsNoetherian R N]
    {f : M →ₗ[R] N} (hf : Function.Injective f) (hlen : Module.length R M = Module.length R N) :
    Function.Bijective f :=
  ⟨hf, TauCeti.surjective_of_injective_of_length_eq hf (hlen.trans_ne Module.length_ne_top) hlen⟩

private lemma inf_socle_eq_bot_iff_of_isEssential {I : Ideal R}
    (hEss : TauCeti.IsEssential (I.socle M)) (K : Submodule R M) :
    K ⊓ I.socle M = ⊥ ↔ K = ⊥ :=
  ⟨fun h ↦ TauCeti.isEssential_iff.mp hEss K (inf_comm K (I.socle M) ▸ h), fun h ↦ by simp [h]⟩

private lemma socle_eq_bot_iff_of_isEssential {I : Ideal R}
    (hEss : TauCeti.IsEssential (I.socle M)) : I.socle M = ⊥ ↔ Subsingleton M :=
  ⟨fun h ↦ (Submodule.subsingleton_iff R).mp (TauCeti.isEssential_bot_iff.mp (h ▸ hEss)),
    fun _ ↦ Subsingleton.elim _ _⟩

private lemma one_le_length_socle_of_isEssential [Nontrivial M] {I : Ideal R}
    (hEss : TauCeti.IsEssential (I.socle M)) : 1 ≤ Module.length R (I.socle M) :=
  have : Nontrivial (I.socle M) := Submodule.nontrivial_iff_ne_bot.mpr hEss.ne_bot
  Order.one_le_iff_pos.mpr Module.length_pos

private lemma injective_iff_socleMap_injective_of_isEssential {I : Ideal R}
    (hEss : TauCeti.IsEssential (I.socle M)) (f : M →ₗ[R] N) :
    Function.Injective f ↔ Function.Injective (I.socleMap f) := by
  refine ⟨Ideal.socleMap_injective_of_injective I, fun hf ↦ ?_⟩
  rw [← LinearMap.ker_eq_bot] at hf ⊢
  rw [← inf_socle_eq_bot_iff_of_isEssential hEss,
    ← Ideal.map_subtype_ker_socleMap I f, hf, Submodule.map_bot]

section LocalRing
variable [IsLocalRing R]

/-- Over a commutative local ring `(R, 𝔪_R)`, every simple `R`-module has annihilator `𝔪_R`. -/
@[simp]
theorem IsSimpleModule.annihilator_eq_maximalIdeal [IsSimpleModule R M] :
    Module.annihilator R M = IsLocalRing.maximalIdeal R :=
  IsLocalRing.eq_maximalIdeal (IsSimpleModule.annihilator_isMaximal (R := R) (M := M))

/-- Over a commutative local ring `(R, 𝔪_R)`, any simple `R`-module equals its `𝔪_R`-socle. -/
@[simp, grind =]
theorem IsSimpleModule.socle_maximalIdeal_eq_top [IsSimpleModule R M] :
    (IsLocalRing.maximalIdeal R).socle M = ⊤ := by
  ext m; simp only [Ideal.mem_socle_iff, Submodule.mem_top, iff_true,
    ← IsSimpleModule.annihilator_eq_maximalIdeal (R := R) (M := M), Module.mem_annihilator]
  exact fun _ ha ↦ ha m

variable (R M) in
/-- Every simple module over a commutative local ring `(R, 𝔪_R)` is `R`-linearly isomorphic to
`R ⧸ 𝔪_R`. -/
theorem IsLocalRing.nonempty_linearEquiv_quotient_maximalIdeal_of_isSimpleModule
    [IsSimpleModule R M] : Nonempty (M ≃ₗ[R] R ⧸ IsLocalRing.maximalIdeal R) := by
  obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp ‹IsSimpleModule R M›
  exact ⟨IsLocalRing.eq_maximalIdeal hm ▸ e⟩

variable (R M N) in
/-- All simple modules over a commutative local ring `R` are `R`-linearly isomorphic. -/
theorem IsLocalRing.nonempty_linearEquiv_of_isSimpleModule
    [IsSimpleModule R M] [IsSimpleModule R N] : Nonempty (M ≃ₗ[R] N) := by
  obtain ⟨eM⟩ := IsLocalRing.nonempty_linearEquiv_quotient_maximalIdeal_of_isSimpleModule R M
  obtain ⟨eN⟩ := IsLocalRing.nonempty_linearEquiv_quotient_maximalIdeal_of_isSimpleModule R N
  exact ⟨eM.trans eN.symm⟩

/-- Over a commutative local ring `(R, 𝔪_R)`, every atomic submodule `A ≤ M` lies in
`(IsLocalRing.maximalIdeal R).socle M`. -/
theorem Submodule.le_socle_maximalIdeal_of_isAtom {A : Submodule R M} (hA : IsAtom A) :
    A ≤ (IsLocalRing.maximalIdeal R).socle M := by
  have : IsSimpleModule R A := isSimpleModule_iff_isAtom.mpr hA
  intro m hm a ha
  have hmem : (⟨m, hm⟩ : A) ∈ (IsLocalRing.maximalIdeal R).socle A := by simp
  exact congrArg Subtype.val (Ideal.mem_socle_iff.mp hmem a ha)

variable (R M) in
/-- **Socle unification over commutative local rings**: the maximal-ideal socle
`(IsLocalRing.maximalIdeal R).socle M` coincides with `TauCeti.socle R M`. -/
theorem IsLocalRing.socle_maximalIdeal_eq_socle :
    (IsLocalRing.maximalIdeal R).socle M = TauCeti.socle R M := by
  refine le_antisymm (fun x hx ↦ ?_) (TauCeti.socle_le fun S hS ↦
    Submodule.le_socle_maximalIdeal_of_isAtom (isSimpleModule_iff_isAtom.mp hS))
  by_cases hx0 : x = 0
  · exact hx0 ▸ (TauCeti.socle R M).zero_mem
  have hsimple : IsSimpleModule R (Submodule.span R {x}) := by
    refine isSimpleModule_iff_toSpanSingleton_surjective.mpr
      ⟨⟨⟨0, Submodule.zero_mem _⟩, ⟨x, Submodule.mem_span_singleton_self x⟩,
        fun h ↦ hx0 (congrArg Subtype.val h.symm)⟩, fun y hy z ↦ ?_⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp y.property
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp z.property
    have hrm : r ∉ IsLocalRing.maximalIdeal R := fun hmem ↦
      hy (Subtype.ext (hr.symm.trans (hx r hmem)))
    obtain ⟨u, rfl⟩ := IsLocalRing.notMem_maximalIdeal.mp hrm
    refine ⟨t * ↑u⁻¹, Subtype.ext ?_⟩
    simp only [LinearMap.toSpanSingleton_apply, SetLike.val_smul, ← hr, smul_smul, mul_assoc,
      Units.inv_mul, mul_one, ht]
  exact TauCeti.le_socle hsimple (Submodule.mem_span_singleton_self x)

/-- Over a commutative local ring `(R, 𝔪_R)`, `(IsLocalRing.maximalIdeal R).socle M` is essential in
any Artinian `R`-module `M`. -/
theorem IsLocalRing.isEssential_socle_maximalIdeal_of_isArtinian [IsArtinian R M] :
    TauCeti.IsEssential ((IsLocalRing.maximalIdeal R).socle M) :=
  TauCeti.isEssential_of_forall_atom_le fun _ ↦ Submodule.le_socle_maximalIdeal_of_isAtom

/-- A submodule of an Artinian module over a local ring meets the socle trivially iff `= ⊥`. -/
@[simp, grind =]
theorem Submodule.inf_socle_maximalIdeal_eq_bot_iff [IsArtinian R M] (K : Submodule R M) :
    K ⊓ (IsLocalRing.maximalIdeal R).socle M = ⊥ ↔ K = ⊥ :=
  inf_socle_eq_bot_iff_of_isEssential IsLocalRing.isEssential_socle_maximalIdeal_of_isArtinian K

/-- Every nonzero submodule of an Artinian module over a local ring meets the socle
nontrivially. -/
theorem Submodule.inf_socle_maximalIdeal_ne_bot [IsArtinian R M] {K : Submodule R M} (hK : K ≠ ⊥) :
    K ⊓ (IsLocalRing.maximalIdeal R).socle M ≠ ⊥ :=
  mt (Submodule.inf_socle_maximalIdeal_eq_bot_iff K).mp hK

/-- For Artinian `M` over a local ring `R`, `(maximalIdeal R).socle M = ⊥ ↔ Subsingleton M`. -/
@[simp, grind =]
theorem Ideal.socle_maximalIdeal_eq_bot_iff [IsArtinian R M] :
    (IsLocalRing.maximalIdeal R).socle M = ⊥ ↔ Subsingleton M :=
  socle_eq_bot_iff_of_isEssential IsLocalRing.isEssential_socle_maximalIdeal_of_isArtinian

/-- For a nontrivial Artinian module `M` over a local ring `R`, its socle has length `≥ 1`. -/
theorem Ideal.one_le_length_socle_maximalIdeal_of_isArtinian [IsArtinian R M] [Nontrivial M] :
    1 ≤ Module.length R ((IsLocalRing.maximalIdeal R).socle M) :=
  one_le_length_socle_of_isEssential IsLocalRing.isEssential_socle_maximalIdeal_of_isArtinian

/-- Injectivity detection by `Ideal.socleMap` on Artinian modules over a local ring `R`. -/
theorem LinearMap.injective_iff_socleMap_injective_of_isArtinian [IsArtinian R M] (f : M →ₗ[R] N) :
    Function.Injective f ↔ Function.Injective ((IsLocalRing.maximalIdeal R).socleMap f) :=
  injective_iff_socleMap_injective_of_isEssential
    IsLocalRing.isEssential_socle_maximalIdeal_of_isArtinian f

private lemma eq_zero_of_pow_maximalIdeal_smul_eq_zero {K : Submodule R M}
    (hK : (IsLocalRing.maximalIdeal R).socle M ⊓ K = ⊥) :
    ∀ (n : ℕ) {x : M}, x ∈ K → (∀ r ∈ IsLocalRing.maximalIdeal R ^ n, r • x = 0) → x = 0
  | 0, _, _, hx => by simpa using hx 1 (by simp)
  | n + 1, x, hxK, hx =>
    eq_zero_of_pow_maximalIdeal_smul_eq_zero hK n hxK fun a ha ↦ by
      have hmem : a • x ∈ (IsLocalRing.maximalIdeal R).socle M ⊓ K :=
        ⟨fun m hm ↦ by
          rw [smul_smul]
          exact hx (m * a) (pow_succ' (IsLocalRing.maximalIdeal R) n ▸ Ideal.mul_mem_mul hm ha),
         K.smul_mem a hxK⟩
      rwa [hK, Submodule.mem_bot] at hmem

variable [IsArtinianRing R]

/-- Over a commutative Artinian local ring `(R, 𝔪_R)`, `(IsLocalRing.maximalIdeal R).socle M` is
essential in every `R`-module `M` (without assuming `M` is Artinian). -/
theorem IsLocalRing.isEssential_socle_maximalIdeal :
    TauCeti.IsEssential ((IsLocalRing.maximalIdeal R).socle M) := by
  rw [TauCeti.isEssential_iff]
  intro K hK
  obtain ⟨n, hn⟩ : IsNilpotent (IsLocalRing.maximalIdeal R) :=
    Ring.KrullDimLE.nilradical_eq_maximalIdeal R ▸ IsArtinianRing.isNilpotent_nilradical R
  refine (Submodule.eq_bot_iff _).mpr fun x hxK ↦
    eq_zero_of_pow_maximalIdeal_smul_eq_zero hK n hxK fun r hr ↦ ?_
  rw [hn, Ideal.zero_eq_bot, Submodule.mem_bot] at hr
  rw [hr, zero_smul]

/-- Essentiality characterization over an Artinian local ring `R` on an arbitrary `R`-module `M`. -/
theorem Submodule.inf_socle_maximalIdeal_eq_bot_iff_of_isArtinianRing (K : Submodule R M) :
    K ⊓ (IsLocalRing.maximalIdeal R).socle M = ⊥ ↔ K = ⊥ :=
  inf_socle_eq_bot_iff_of_isEssential IsLocalRing.isEssential_socle_maximalIdeal K

/-- Over an Artinian local ring `R`, `(maximalIdeal R).socle M = ⊥ ↔ Subsingleton M` for all `M`. -/
theorem Ideal.socle_maximalIdeal_eq_bot_iff_of_isArtinianRing :
    (IsLocalRing.maximalIdeal R).socle M = ⊥ ↔ Subsingleton M :=
  socle_eq_bot_iff_of_isEssential IsLocalRing.isEssential_socle_maximalIdeal

/-- Over an Artinian local ring `R`, any nontrivial `R`-module `M` has socle length `≥ 1`. -/
theorem Ideal.one_le_length_socle_maximalIdeal [Nontrivial M] :
    1 ≤ Module.length R ((IsLocalRing.maximalIdeal R).socle M) :=
  one_le_length_socle_of_isEssential IsLocalRing.isEssential_socle_maximalIdeal

/-- Over an Artinian local ring `R`, an arbitrary `R`-linear map `f : M →ₗ[R] N` is injective if and
only if `(IsLocalRing.maximalIdeal R).socleMap f` is injective. -/
theorem LinearMap.injective_iff_socleMap_maximalIdeal_injective (f : M →ₗ[R] N) :
    Function.Injective f ↔ Function.Injective ((IsLocalRing.maximalIdeal R).socleMap f) :=
  injective_iff_socleMap_injective_of_isEssential IsLocalRing.isEssential_socle_maximalIdeal f
end LocalRing
end SocleUnificationAndEssentiality
section LocalIkedaNakayama
section GeneralLocal
variable {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]

/-- Covering-step length inequality: for `I ⋖ J` in a commutative local ring `S`,
`length (I.socle S) ≤ length (J.socle S) + length ((maximalIdeal S).socle S)`. -/
theorem Ideal.length_socle_le_add_of_covBy {I J : Ideal S} (hIJ : I ⋖ J) :
    Module.length S (I.socle S) ≤
      Module.length S (J.socle S) + Module.length S ((IsLocalRing.maximalIdeal S).socle S) := by
  obtain ⟨x, hxJ, hxI⟩ := exists_mem_notMem_of_lt hIJ.lt
  have hsup : I ⊔ Ideal.span {x} = J := by
    have hlt : I < I ⊔ Ideal.span {x} := lt_of_le_of_ne le_sup_left fun heq ↦
      hxI (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self x))
    exact (hIJ.eq_or_eq le_sup_left
      (sup_le hIJ.le ((Submodule.span_singleton_le_iff_mem x J).mpr hxJ))).resolve_left hlt.ne'
  have hmul : ∀ m ∈ IsLocalRing.maximalIdeal S, m * x ∈ I := fun m hm ↦ by
    have : IsSimpleModule S (J ⧸ Submodule.comap J.subtype I) :=
      (covBy_iff_quot_is_simple hIJ.le).mp hIJ
    have h0 : m • (Submodule.Quotient.mk ⟨x, hxJ⟩ : J ⧸ Submodule.comap J.subtype I) = 0 := by
      rw [← IsSimpleModule.annihilator_eq_maximalIdeal (R := S)
        (M := J ⧸ Submodule.comap J.subtype I), Module.mem_annihilator] at hm
      exact hm _
    rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
  let f : I.socle S →ₗ[S] (IsLocalRing.maximalIdeal S).socle S :=
    { toFun := fun s ↦ ⟨x * s.val, fun m hm ↦ by
        simpa [smul_eq_mul, mul_assoc] using s.property (m * x) (hmul m hm)⟩
      map_add' := fun s₁ s₂ ↦ Subtype.ext (mul_add x s₁.val s₂.val)
      map_smul' := fun r s ↦ Subtype.ext (by simp [smul_eq_mul, mul_left_comm x r s.val]) }
  have hker : LinearMap.ker f.rangeRestrict =
      Submodule.comap (I.socle S).subtype (J.socle S) := by
    ext ⟨s, hs⟩
    simp only [LinearMap.ker_rangeRestrict, LinearMap.mem_ker, f, LinearMap.coe_mk, AddHom.coe_mk,
      Subtype.ext_iff, ZeroMemClass.coe_zero, Submodule.mem_comap, Submodule.coe_subtype,
      Ideal.mem_socle_iff, smul_eq_mul]
    refine ⟨fun hxs a ha ↦ ?_, fun hJ ↦ hJ x hxJ⟩
    rw [← hsup] at ha
    obtain ⟨i, hi, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy
    have his : i * s = 0 := hs i hi
    calc (i + x * r) * s = i * s + r * (x * s) := by ring
      _ = 0 := by rw [his, hxs, mul_zero, add_zero]
  have eKer : ↥(LinearMap.ker f.rangeRestrict) ≃ₗ[S] J.socle S :=
    (LinearEquiv.ofEq _ _ hker).trans
      ((Submodule.equivMapOfInjective (I.socle S).subtype Subtype.val_injective _).trans
        (LinearEquiv.ofEq _ _ (by
          rw [Submodule.map_comap_subtype, inf_eq_right.mpr (Ideal.socle_antitone S hIJ.le)])))
  have h1 := Module.length_eq_add_of_exact (LinearMap.ker f.rangeRestrict).subtype f.rangeRestrict
    (Submodule.subtype_injective _) f.surjective_rangeRestrict
    (LinearMap.exact_subtype_ker_map f.rangeRestrict)
  rw [h1, eKer.length_eq]
  exact add_le_add_right (Module.length_le_of_injective (LinearMap.range f).subtype
    (Submodule.subtype_injective _)) _

/-- A ring isomorphism between local rings preserves and reflects membership in the maximal
ideal. -/
theorem RingEquiv.mem_maximalIdeal_iff (e : R ≃+* S) {x : R} :
    e x ∈ IsLocalRing.maximalIdeal S ↔ x ∈ IsLocalRing.maximalIdeal R := by
  simp [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

/-- Ring equivalences preserve the module length of the maximal-ideal socle. -/
theorem RingEquiv.length_socle_maximalIdeal_eq (e : R ≃+* S) :
    Module.length R ((IsLocalRing.maximalIdeal R).socle R) =
      Module.length S ((IsLocalRing.maximalIdeal S).socle S) := by
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let f : (IsLocalRing.maximalIdeal R).socle R →ₛₗ[e.toRingHom]
      (IsLocalRing.maximalIdeal S).socle S :=
    { toFun := fun x ↦ ⟨e x.val, fun s hs ↦ by
        obtain ⟨r, rfl⟩ := e.surjective s
        simpa [smul_eq_mul] using congrArg e (x.property r (e.mem_maximalIdeal_iff.mp hs))⟩
      map_add' := fun x y ↦ Subtype.ext (map_add e x.val y.val)
      map_smul' := fun r x ↦ Subtype.ext (map_mul e r x.val) }
  have hf : Function.Bijective f :=
    ⟨fun _ _ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)), fun y ↦
      ⟨⟨e.symm y.val, fun r hr ↦ by
        simpa [smul_eq_mul] using congrArg e.symm (y.property (e r)
            (e.mem_maximalIdeal_iff.mpr hr))⟩,
       Subtype.ext (e.apply_symm_apply y.val)⟩⟩
  rw [Module.length, Module.length, WithBot.unbot_inj,
    Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective f hf)]

/-- `IsLocalRing.IsGorensteinArtin` is invariant under ring equivalences. -/
theorem RingEquiv.isGorensteinArtin_iff (e : R ≃+* S) :
    IsLocalRing.IsGorensteinArtin R ↔ IsLocalRing.IsGorensteinArtin S :=
  ⟨fun h ↦ ⟨have := h.isArtinianRing; e.isArtinianRing,
      e.length_socle_maximalIdeal_eq ▸ h.length_socle_eq_one⟩,
   fun h ↦ ⟨have := h.isArtinianRing; e.symm.isArtinianRing,
      e.length_socle_maximalIdeal_eq.symm ▸ h.length_socle_eq_one⟩⟩

variable (R) in
/-- Over an Artinian local ring `R`, `IsLocalRing.IsGorensteinArtin R` holds iff
`(IsLocalRing.maximalIdeal R).socle R` is simple. -/
theorem IsLocalRing.isGorensteinArtin_iff_isSimpleModule_socle [IsArtinianRing R] :
    IsLocalRing.IsGorensteinArtin R ↔ IsSimpleModule R ((IsLocalRing.maximalIdeal R).socle R) :=
  IsLocalRing.isGorensteinArtin_iff.trans Module.length_eq_one_iff

variable (R) in
/-- Over an Artinian local ring `R`, equivalence of `IsLocalRing.IsGorensteinArtin R` with
simplicity of `TauCeti.socle R R`. -/
theorem IsLocalRing.isGorensteinArtin_iff_isSimpleModule_tauCetiSocle [IsArtinianRing R] :
    IsLocalRing.IsGorensteinArtin R ↔ IsSimpleModule R (TauCeti.socle R R) := by
  rw [IsLocalRing.isGorensteinArtin_iff_isSimpleModule_socle,
    IsLocalRing.socle_maximalIdeal_eq_socle]
end GeneralLocal

/-- Over a Noetherian commutative ring `S`, double-socle recovery for all ideals implies
`Module.Baer S S`. -/
theorem Ideal.baer_of_socle_socle_eq {S : Type*} [CommRing S] [IsNoetherianRing S]
    (hsoc : ∀ I : Ideal S, Ideal.socle (I.socle S) S = I) : Module.Baer S S := by
  refine Ideal.baer_of_forall_annihilator_annihilator fun J ↦ ?_
  simpa [Ideal.socle_self_eq_annihilator] using hsoc J
section ArtinianLocal
variable {S : Type*} [CommRing S] [IsLocalRing S] [IsArtinianRing S]

/-- Over a Gorenstein Artinian local ring `S`, `I ↦ length (I.socle S) + length I` is monotone. -/
theorem IsLocalRing.IsGorensteinArtin.length_socle_add_length_le_of_le
    [hG : IsLocalRing.IsGorensteinArtin S] {I J : Ideal S} (hIJ : I ≤ J) :
    Module.length S (I.socle S) + Module.length S I ≤
      Module.length S (J.socle S) + Module.length S J := by
  induction J using WellFoundedLT.induction with
  | ind J ih =>
    rcases hIJ.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hnotmin : ¬ IsMin (⟨J, hIJ⟩ : Set.Ici I) := fun hmin ↦
        hlt.ne' (congrArg Subtype.val
          (le_antisymm (hmin (show (⟨I, le_refl I⟩ : Set.Ici I) ≤ ⟨J, hIJ⟩ from hIJ)) hIJ))
      obtain ⟨⟨K, hIK⟩, hcovKJ⟩ := exists_covBy_of_wellFoundedGT hnotmin
      have hKJ : K ⋖ J := ⟨hcovKJ.lt, fun L hKL hLJ ↦
        hcovKJ.2 (show (⟨K, hIK⟩ : Set.Ici I) < ⟨L, hIK.trans hKL.le⟩ from hKL) hLJ⟩
      refine (ih K hKJ.lt hIK).trans ?_
      have h1 := Ideal.length_socle_le_add_of_covBy hKJ
      rw [hG.length_socle_eq_one] at h1
      calc Module.length S (K.socle S) + Module.length S K
        _ ≤ (Module.length S (J.socle S) + 1) + Module.length S K := add_le_add_left h1 _
        _ = Module.length S (J.socle S) + (Module.length S K + 1) := by ac_rfl
        _ = Module.length S (J.socle S) + Module.length S J := by
          rw [Submodule.length_eq_add_one_of_covBy hKJ]

/-- Length duality `length (I.socle S) + length I = length S` over a Gorenstein Artinian local
ring. -/
theorem IsLocalRing.IsGorensteinArtin.length_socle_add_length
    [hG : IsLocalRing.IsGorensteinArtin S] (I : Ideal S) :
    Module.length S (I.socle S) + Module.length S I = Module.length S S := by
  apply le_antisymm
  · have htop := hG.length_socle_add_length_le_of_le (le_top : I ≤ ⊤)
    rwa [Ideal.socle_top S, Module.length_bot, zero_add, Module.length_top] at htop
  · have hbot := hG.length_socle_add_length_le_of_le (bot_le : (⊥ : Ideal S) ≤ I)
    rwa [Ideal.socle_bot S, Module.length_top, Module.length_bot, add_zero] at hbot

/-- Over a Gorenstein Artinian local ring `S`, `length (I.socle S) = length (S ⧸ I)`. -/
theorem IsLocalRing.IsGorensteinArtin.length_socle_eq_length_quotient
    [hG : IsLocalRing.IsGorensteinArtin S] (I : Ideal S) :
    Module.length S (I.socle S) = Module.length S (S ⧸ I) :=
  WithTop.add_right_cancel Module.length_ne_top <|
    (hG.length_socle_add_length I).trans
      ((Submodule.length_add_length_quotient I).symm.trans (add_comm _ _))

/-- Over a Gorenstein Artinian local ring `S`, every ideal equals its double socle. -/
theorem IsLocalRing.IsGorensteinArtin.socle_socle_eq_self
    [hG : IsLocalRing.IsGorensteinArtin S] (I : Ideal S) : Ideal.socle (I.socle S) S = I :=
  (Submodule.eq_of_le_of_length_ge (Ideal.le_socle_socle I)
    (WithTop.add_right_cancel Module.length_ne_top <|
      (hG.length_socle_add_length (I.socle S)).trans
        ((hG.length_socle_add_length I).symm.trans (add_comm _ _))).le).symm

/-- Every Gorenstein Artinian local ring satisfies Baer's criterion over itself. -/
theorem IsLocalRing.IsGorensteinArtin.baer [hG : IsLocalRing.IsGorensteinArtin S] :
    Module.Baer S S := Ideal.baer_of_socle_socle_eq hG.socle_socle_eq_self

/-- Every Gorenstein Artinian local ring is self-injective. -/
theorem IsLocalRing.IsGorensteinArtin.injective [hG : IsLocalRing.IsGorensteinArtin S] :
    Module.Injective S S := hG.baer.injective

/-- Every Gorenstein Artinian local ring is quasi-Frobenius. -/
theorem IsLocalRing.IsGorensteinArtin.isQuasiFrobeniusRing [hG : IsLocalRing.IsGorensteinArtin S] :
    IsQuasiFrobeniusRing S := isQuasiFrobeniusRing_iff.mpr ⟨inferInstance, hG.injective⟩

/-- Any Artinian local ring satisfying `Module.Baer S S` is Gorenstein Artinian. -/
theorem IsLocalRing.isGorensteinArtin_of_baer (hB : Module.Baer S S) :
    IsLocalRing.IsGorensteinArtin S := by
  rw [IsLocalRing.isGorensteinArtin_iff_isSimpleModule_socle, isSimpleModule_iff]
  have hne : (IsLocalRing.maximalIdeal S).socle S ≠ ⊥ := by
    rw [ne_eq, Ideal.socle_maximalIdeal_eq_bot_iff, not_subsingleton_iff_nontrivial]
    infer_instance
  have : Nontrivial ((IsLocalRing.maximalIdeal S).socle S) :=
    Submodule.nontrivial_iff_ne_bot.mpr hne
  refine ⟨fun N ↦ or_iff_not_imp_left.mpr fun hNbot ↦ ?_⟩
  obtain ⟨⟨x, hx_soc⟩, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNbot
  have hx_val0 : x ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
  rw [eq_top_iff]; rintro ⟨y, hy_soc⟩ _
  let φx : S →ₗ[S] S := LinearMap.toSpanSingleton S S x
  let φy : S →ₗ[S] S := LinearMap.toSpanSingleton S S y
  have hker : LinearMap.ker φx ≤ LinearMap.ker φy := fun r hr ↦ by
    simp only [LinearMap.mem_ker, φx, φy, LinearMap.toSpanSingleton_apply, smul_eq_mul] at hr ⊢
    refine hy_soc r (by_contra fun hnot ↦ hx_val0 ?_)
    obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hnot
    calc x = ↑u⁻¹ * (r * x) := by rw [← hu]; simp
      _ = 0 := by rw [hr, mul_zero]
  let ψ : LinearMap.range φx →ₗ[S] S :=
    (Submodule.liftQ (LinearMap.ker φx) φy hker).comp φx.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g', hg'⟩ := hB (LinearMap.range φx) ψ
  have hx_mem : x ∈ LinearMap.range φx := ⟨1, one_smul S x⟩
  have hψx : ψ ⟨x, hx_mem⟩ = y := by
    have h1 : φx.quotKerEquivRange (Submodule.Quotient.mk 1) = ⟨x, hx_mem⟩ :=
      Subtype.ext ((LinearMap.quotKerEquivRange_apply_mk φx 1).trans (one_smul S x))
    rw [← h1, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    exact (Submodule.liftQ_apply _ _ 1).trans (one_smul S y)
  have hy_eq : g' 1 • (⟨x, hx_soc⟩ : (IsLocalRing.maximalIdeal S).socle S) = ⟨y, hy_soc⟩ := by
    ext; simp only [SetLike.val_smul, smul_eq_mul]
    calc g' 1 * x = g' (x • 1) := by rw [mul_comm, g'.map_smul, smul_eq_mul]
      _ = y := by rw [smul_eq_mul, mul_one, hg' x hx_mem, hψx]
  exact hy_eq ▸ N.smul_mem (g' 1) hxN

/-- Over an Artinian local ring `S`, `IsGorensteinArtin S ↔ Module.Baer S S`. -/
theorem IsLocalRing.isGorensteinArtin_iff_baer :
    IsLocalRing.IsGorensteinArtin S ↔ Module.Baer S S :=
  ⟨fun h ↦ h.baer, IsLocalRing.isGorensteinArtin_of_baer⟩

/-- Over an Artinian local ring `S`, `IsGorensteinArtin S ↔ IsQuasiFrobeniusRing S`. -/
theorem IsLocalRing.isGorensteinArtin_iff_isQuasiFrobeniusRing :
    IsLocalRing.IsGorensteinArtin S ↔ IsQuasiFrobeniusRing S := by
  rw [IsLocalRing.isGorensteinArtin_iff_baer, Module.Baer.iff_injective, isQuasiFrobeniusRing_iff]
  exact ⟨fun h ↦ ⟨inferInstance, h⟩, And.right⟩

variable (S) in
/-- **Local Ikeda–Nakayama six-way equivalence** for a commutative Artinian local ring `S`. -/
theorem IsLocalRing.isGorensteinArtin_tfae :
    List.TFAE
      [IsLocalRing.IsGorensteinArtin S,
       IsSimpleModule S ((IsLocalRing.maximalIdeal S).socle S),
       ∀ I : Ideal S,
         Module.length S (I.socle S) + Module.length S I = Module.length S S ∧
           Ideal.socle (I.socle S) S = I,
       ∀ I : Ideal S, Ideal.socle (I.socle S) S = I,
       Module.Baer S S,
       IsQuasiFrobeniusRing S] := by
  tfae_have 1 ↔ 2 := IsLocalRing.isGorensteinArtin_iff_isSimpleModule_socle S
  tfae_have 1 → 3 := fun h I ↦ ⟨h.length_socle_add_length I, h.socle_socle_eq_self I⟩
  tfae_have 3 → 4 := fun h I ↦ (h I).2
  tfae_have 4 → 5 := Ideal.baer_of_socle_socle_eq
  tfae_have 5 → 1 := IsLocalRing.isGorensteinArtin_of_baer
  tfae_have 5 ↔ 6 := by
    rw [Module.Baer.iff_injective, isQuasiFrobeniusRing_iff]
    exact ⟨fun h ↦ ⟨inferInstance, h⟩, And.right⟩
  tfae_finish
end ArtinianLocal
end LocalIkedaNakayama
section TrivSqZeroExtAndCanonicalModules

/-- Every commutative local ring that is a field is Gorenstein Artinian. -/
theorem IsLocalRing.isGorensteinArtin_of_isField (R : Type*) [CommRing R] [IsLocalRing R]
    (hF : IsField R) : IsLocalRing.IsGorensteinArtin R := by
  let _ : Field R := hF.toField
  rw [IsLocalRing.isGorensteinArtin_iff, IsLocalRing.maximalIdeal_eq_bot, Ideal.socle_bot,
    Module.length_top, Module.length_eq_one_iff]
  infer_instance

namespace IsLocalRing

/-- Every field `K` is a Gorenstein Artinian local ring. -/
instance instIsGorensteinArtinOfField (K : Type*) [Field K] :
    IsLocalRing.IsGorensteinArtin K :=
  IsLocalRing.isGorensteinArtin_of_isField K (Field.toIsField K)

end IsLocalRing

/-- Explicit theorem form of `IsLocalRing.instIsGorensteinArtinOfField`. -/
theorem IsLocalRing.isGorensteinArtin_of_field (K : Type*) [Field K] :
    IsLocalRing.IsGorensteinArtin K := inferInstance
section TrivSqZeroExtField
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M]

namespace TrivSqZeroExt

/-- When `M` is finite-dimensional over `K`, `TrivSqZeroExt K M` is an Artinian ring. -/
instance instIsArtinianRingOfFinite [Module.Finite K M] :
    IsArtinianRing (TrivSqZeroExt K M) :=
  IsArtinianRing.of_finite K (TrivSqZeroExt K M)

end TrivSqZeroExt

/-- Over a field `K`, the maximal ideal of `TrivSqZeroExt K M` is `{0} × M` (`x.fst = 0`). -/
theorem TrivSqZeroExt.mem_maximalIdeal_iff_fst_eq_zero {x : TrivSqZeroExt K M} :
    x ∈ IsLocalRing.maximalIdeal (TrivSqZeroExt K M) ↔ x.fst = 0 := by
  rw [TrivSqZeroExt.mem_maximalIdeal_iff, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]

variable (K M) in
/-- Over a field `K`, the maximal ideal `{0} × M` of `TrivSqZeroExt K M` has `(K ⋉ M)`-length equal
to `Module.length K M`. -/
theorem TrivSqZeroExt.length_maximalIdeal :
    Module.length (TrivSqZeroExt K M) (IsLocalRing.maximalIdeal (TrivSqZeroExt K M)) =
      Module.length K M := by
  let σ : TrivSqZeroExt K M →+* K := (TrivSqZeroExt.fstHom K K M).toRingHom
  have : RingHomSurjective σ := ⟨fun r ↦ ⟨TrivSqZeroExt.inl r, rfl⟩⟩
  let f : IsLocalRing.maximalIdeal (TrivSqZeroExt K M) →ₛₗ[σ] M :=
    { toFun := fun x ↦ x.val.snd
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun a x ↦ by
        have hx : x.val.fst = 0 := TrivSqZeroExt.mem_maximalIdeal_iff_fst_eq_zero.mp x.property
        simp [σ, hx] }
  have hf : Function.Bijective f :=
    ⟨fun x y h ↦ Subtype.ext <| TrivSqZeroExt.ext
      ((TrivSqZeroExt.mem_maximalIdeal_iff_fst_eq_zero.mp x.property).trans
        (TrivSqZeroExt.mem_maximalIdeal_iff_fst_eq_zero.mp y.property).symm) h,
     fun m ↦ ⟨⟨TrivSqZeroExt.inr m, TrivSqZeroExt.mem_maximalIdeal_iff_fst_eq_zero.mpr rfl⟩, rfl⟩⟩
  rw [Module.length, Module.length, WithBot.unbot_inj,
    Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective f hf)]

variable (K M) in
/-- Total module length of `TrivSqZeroExt K M` over itself equals `1 + Module.length K M`. -/
theorem TrivSqZeroExt.length_self :
    Module.length (TrivSqZeroExt K M) (TrivSqZeroExt K M) = 1 + Module.length K M := by
  let m := IsLocalRing.maximalIdeal (TrivSqZeroExt K M)
  have : IsSimpleModule (TrivSqZeroExt K M) (TrivSqZeroExt K M ⧸ m) :=
    isSimpleModule_iff_quot_maximal.mpr
      ⟨m, IsLocalRing.maximalIdeal.isMaximal _, ⟨LinearEquiv.refl _ _⟩⟩
  rw [← Submodule.length_add_length_quotient m, TrivSqZeroExt.length_maximalIdeal,
    Module.length_eq_one (TrivSqZeroExt K M) (TrivSqZeroExt K M ⧸ m), add_comm]

variable (K M) in
/-- When `M` is finite-dimensional over `K`, `TrivSqZeroExt K M` has total length
`1 + Module.finrank K M`. -/
theorem TrivSqZeroExt.length_self_of_finite [Module.Finite K M] :
    Module.length (TrivSqZeroExt K M) (TrivSqZeroExt K M) = 1 + Module.finrank K M := by
  rw [TrivSqZeroExt.length_self, Module.length_eq_finrank]

/-- When `M` is nontrivial, `x ∈ Soc_𝔪(K ⋉ M)` holds iff `x.fst = 0`. -/
theorem TrivSqZeroExt.mem_socle_maximalIdeal_iff [Nontrivial M] (x : TrivSqZeroExt K M) :
    x ∈ (IsLocalRing.maximalIdeal (TrivSqZeroExt K M)).socle (TrivSqZeroExt K M) ↔ x.fst = 0 := by
  simp only [Ideal.mem_socle_iff, TrivSqZeroExt.mem_maximalIdeal_iff_fst_eq_zero, smul_eq_mul]
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun hx y hy ↦ ?_⟩
  · obtain ⟨m, hm⟩ := exists_ne (0 : M)
    have hsnd : (TrivSqZeroExt.inr m * x).snd = 0 := by
      rw [h (TrivSqZeroExt.inr m) rfl, TrivSqZeroExt.snd_zero]
    simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, zero_smul,
      zero_add, op_smul_eq_smul] at hsnd
    exact hm ((smul_eq_zero.mp hsnd).resolve_left hne)
  · ext <;> simp [hy, hx]

/-- When `M` is nontrivial, the maximal-ideal socle of `TrivSqZeroExt K M` equals its maximal
ideal. -/
theorem TrivSqZeroExt.socle_maximalIdeal_eq_maximalIdeal [Nontrivial M] :
    (IsLocalRing.maximalIdeal (TrivSqZeroExt K M)).socle (TrivSqZeroExt K M) =
      IsLocalRing.maximalIdeal (TrivSqZeroExt K M) := by
  ext x
  rw [TrivSqZeroExt.mem_socle_maximalIdeal_iff, TrivSqZeroExt.mem_maximalIdeal_iff_fst_eq_zero]

/-- When `M` is nontrivial, `Soc_𝔪(K ⋉ M)` has `(K ⋉ M)`-length equal to `Module.length K M`. -/
@[simp]
theorem TrivSqZeroExt.length_socle_maximalIdeal [Nontrivial M] :
    Module.length (TrivSqZeroExt K M)
        ((IsLocalRing.maximalIdeal (TrivSqZeroExt K M)).socle (TrivSqZeroExt K M)) =
      Module.length K M := by
  rw [TrivSqZeroExt.socle_maximalIdeal_eq_maximalIdeal, TrivSqZeroExt.length_maximalIdeal]
end TrivSqZeroExtField
section DualNumberAndProd
variable (K : Type*) [Field K]

namespace DualNumber

/-- Over any field `K`, the dual numbers `DualNumber K` form a Gorenstein Artinian local ring. -/
instance instIsGorensteinArtin : IsLocalRing.IsGorensteinArtin (DualNumber K) := by
  rw [IsLocalRing.isGorensteinArtin_iff, TrivSqZeroExt.length_socle_maximalIdeal,
    Module.length_eq_one_iff]
  infer_instance

end DualNumber

/-- Explicit theorem form of `DualNumber.instIsGorensteinArtin`. -/
theorem DualNumber.isGorensteinArtin : IsLocalRing.IsGorensteinArtin (DualNumber K) :=
  inferInstance

/-- Over any field `K`, `DualNumber K` has module length `2` over itself. -/
theorem DualNumber.length_eq_two : Module.length (DualNumber K) (DualNumber K) = 2 := by
  rw [TrivSqZeroExt.length_self, Module.length_eq_one K K]; rfl

/-- Over any field `K`, `K ⋉ (K × K)` has total module length `3` over itself. -/
theorem TrivSqZeroExt.length_prod_self_eq_three :
    Module.length (TrivSqZeroExt K (K × K)) (TrivSqZeroExt K (K × K)) = 3 := by
  rw [TrivSqZeroExt.length_self, Module.length_prod, Module.length_eq_one K K]; rfl

/-- Over any field `K`, the maximal-ideal socle of `K ⋉ (K × K)` has length `2`. -/
theorem TrivSqZeroExt.length_socle_maximalIdeal_prod_self :
    Module.length (TrivSqZeroExt K (K × K))
        ((IsLocalRing.maximalIdeal (TrivSqZeroExt K (K × K))).socle
          (TrivSqZeroExt K (K × K))) = 2 := by
  rw [TrivSqZeroExt.length_socle_maximalIdeal, Module.length_prod, Module.length_eq_one K K]; rfl

/-- Negative nontrivial witness: `K ⋉ (K × K)` is an Artinian local ring of length `3` that is not
Gorenstein Artinian. -/
theorem TrivSqZeroExt.not_isGorensteinArtin_prod_self :
    ¬ IsLocalRing.IsGorensteinArtin (TrivSqZeroExt K (K × K)) := by
  rw [IsLocalRing.isGorensteinArtin_iff, TrivSqZeroExt.length_socle_maximalIdeal_prod_self]
  decide
end DualNumberAndProd
section CanonicalModules
variable {R ω ω' : Type*} [CommRing R] [IsLocalRing R]
  [AddCommGroup ω] [Module R ω] [AddCommGroup ω'] [Module R ω']

namespace Module.IsCanonicalModule

/-- Every canonical module over `R` is an injective `R`-module. -/
theorem injective (hω : Module.IsCanonicalModule R ω) : Module.Injective R ω := hω.baer.injective

/-- The maximal-ideal socle of a canonical module is a simple `R`-module. -/
theorem isSimpleModule_socle (hω : Module.IsCanonicalModule R ω) :
    IsSimpleModule R ((IsLocalRing.maximalIdeal R).socle ω) :=
  Module.length_eq_one_iff.mp hω.length_socle_eq_one

/-- The maximal-ideal socle of a canonical module is nontrivial. -/
theorem nontrivial_socle (hω : Module.IsCanonicalModule R ω) :
    Nontrivial ((IsLocalRing.maximalIdeal R).socle ω) :=
  Module.length_pos_iff.mp (by rw [hω.length_socle_eq_one]; exact zero_lt_one)

/-- Every canonical module over a commutative local ring is nontrivial. -/
theorem nontrivial (hω : Module.IsCanonicalModule R ω) : Nontrivial ω := by
  obtain ⟨x, y, hxy⟩ := hω.nontrivial_socle
  exact ⟨⟨x.val, y.val, fun h ↦ hxy (Subtype.ext h)⟩⟩

/-- Transport of `Module.IsCanonicalModule` along an `R`-linear isomorphism. -/
theorem of_linearEquiv (hω : Module.IsCanonicalModule R ω) (e : ω ≃ₗ[R] ω') :
    Module.IsCanonicalModule R ω' := by
  have := hω.finite
  refine ⟨hω.isArtinianRing, Module.Finite.equiv e, hω.baer.of_equiv e, ?_⟩
  rw [← ((IsLocalRing.maximalIdeal R).socleEquiv e).length_eq]; exact hω.length_socle_eq_one

variable [IsArtinianRing R]

/-- Over an Artinian local ring `R`, every canonical module is Noetherian. -/
theorem isNoetherian (hω : Module.IsCanonicalModule R ω) : IsNoetherian R ω :=
  have := hω.finite; inferInstance

/-- Over an Artinian local ring `R`, every canonical module is Artinian. -/
theorem isArtinian (hω : Module.IsCanonicalModule R ω) : IsArtinian R ω :=
  have := hω.finite; inferInstance

/-- Over an Artinian local ring `R`, every canonical module has finite length. -/
theorem isFiniteLength (hω : Module.IsCanonicalModule R ω) : IsFiniteLength R ω :=
  isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨hω.isNoetherian, hω.isArtinian⟩
end Module.IsCanonicalModule

/-- `Module.IsCanonicalModule` is invariant under `R`-linear equivalence. -/
theorem LinearEquiv.isCanonicalModule_iff (e : ω ≃ₗ[R] ω') :
    Module.IsCanonicalModule R ω ↔ Module.IsCanonicalModule R ω' :=
  ⟨fun h ↦ h.of_linearEquiv e, fun h ↦ h.of_linearEquiv e.symm⟩

variable (R) in
/-- An Artinian local ring `R` is a canonical module over itself iff `R` is Gorenstein Artinian. -/
theorem IsLocalRing.isCanonicalModule_self_iff_isGorensteinArtin [IsArtinianRing R] :
    Module.IsCanonicalModule R R ↔ IsLocalRing.IsGorensteinArtin R :=
  ⟨fun h ↦ ⟨h.isArtinianRing, h.length_socle_eq_one⟩,
    fun h ↦ ⟨h.isArtinianRing, inferInstance, h.baer, h.length_socle_eq_one⟩⟩

variable (R) in
/-- The zero submodule `(⊥ : Submodule R R)` is never a canonical module of a local ring `R`. -/
theorem Module.not_isCanonicalModule_bot : ¬ Module.IsCanonicalModule R (⊥ : Submodule R R) :=
  fun h ↦ not_nontrivial (⊥ : Submodule R R) h.nontrivial
section FieldWitnesses
variable (K : Type*) [Field K]

/-- Positive witness: every field `K` is a canonical module over itself. -/
theorem Module.isCanonicalModule_self_of_field : Module.IsCanonicalModule K K :=
  (IsLocalRing.isCanonicalModule_self_iff_isGorensteinArtin K).mpr inferInstance

/-- Negative nontrivial witness: `K × K` is not a canonical module of `K`. -/
theorem Module.not_isCanonicalModule_prod_self_of_field : ¬ Module.IsCanonicalModule K (K × K) := by
  intro h
  have hlen := h.length_socle_eq_one
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.socle_bot, Module.length_top, Module.length_prod,
    Module.length_eq_one] at hlen
  norm_num at hlen

/-- Over a field `K`, the zero module `PUnit` is not a canonical module of `K`. -/
theorem Module.not_isCanonicalModule_punit_of_field : ¬ Module.IsCanonicalModule K PUnit :=
  fun h ↦ not_nontrivial PUnit h.nontrivial
end FieldWitnesses
end CanonicalModules
end TrivSqZeroExtAndCanonicalModules

