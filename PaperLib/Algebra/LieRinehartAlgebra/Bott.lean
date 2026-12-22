module

public import PaperLib.Algebra.LieRinehartAlgebra.DeRham
public import Mathlib.Algebra.Lie.Normalizer
public import TauCeti.Algebra.Lie.Hom
public import TauCeti.Algebra.Lie.Subalgebra.Normalizer

/-!
# Bott Representations, Atiyah Derivations, and Lie–Rinehart Bott Connections

Building on `Mathlib.Algebra.Lie.Normalizer`, `Mathlib.Algebra.LieRinehartAlgebra`, and
`PaperLib.Algebra.LieRinehartAlgebra.{Basic,Connection,DeRham}`, this module develops:

1. **Lie-algebra Bott representation & normalizer–flat equivalence**: `K.bottQuotient`
   (`L ⧸ K.toLieSubmodule`) with `K.bottAction`, invariant submodule `K.flatQuotient`, Lie
   equivalence `K.quotientNormalizerLieEquivFlat`, and functorial maps `mapBottQuotient`,
   `mapFlatQuotient`.
2. **Atiyah derivations & flat connections**: `AtiyahDerivation R A E` as a Lie–Rinehart algebra
   with anchor `symbol`, plus `Connection.toAtiyah` and `Connection.flatEquivAtiyahHom`.
3. **Lie–Rinehart Bott connection & naturality**: flat `K.bottConnection`, square-zero
   `bottConnection_extDeriv_extDeriv`, `K.bottAtiyahHom`, `K.flatSections`, naturality
   (`mapQuotient_bottConnection`, `bottAtiyahHom_naturality_equiv`, `mapFlatSections`), and
   `[Nontrivial R]` witnesses.

## Main declarations

- `LieSubalgebra.{bottQuotient,bottAction,flatQuotient,mk_mem_flatQuotient_iff,
  quotientNormalizerLieEquivFlat,lie_mk_eq_mk_lie,mapBottQuotient,mapFlatQuotient}`
- `AtiyahDerivation`, `AtiyahDerivation.{instLieRinehartAlgebra,ofEndA,mapEquiv}`,
  `LieRinehartAlgebra.Connection.{toAtiyah,isFlat_iff_toAtiyah_lie,flatEquivAtiyahHom}`
- `LieRinehartSubalgebra.{bottConnection,isFlat_bottConnection,bottConnection_extDeriv_extDeriv,
  bottAtiyahHom,flatSections,flatSectionsLieEquiv,mapQuotient,mapQuotient_bottConnection,
  bijective_mapQuotient_of_surjective_comap,bottAtiyahHom_naturality_equiv,mapFlatSections}`

## References

* Antonio Maglio, Fabricio Valencia, *Basic sections of LA-groupoids*, arXiv:2511.04289 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped LieRinehartAlgebra

/-! ### Part 1: Pure Lie-algebra Bott representation and normalizer–flat equivalence -/

namespace LieSubalgebra
section BottRepresentation
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The Bott quotient `L ⧸ K.toLieSubmodule` of `K : LieSubalgebra R L`, carrying the canonical
`LieModule R K` Bott representation `⁅k, x mod K⁆ = ⁅k, x⁆ mod K`. -/
abbrev bottQuotient (K : LieSubalgebra R L) : Type _ := L ⧸ K.toLieSubmodule

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The Bott representation of `K` on `K.bottQuotient` as `K →ₗ⁅R⁆ Module.End R K.bottQuotient`. -/
def bottAction (K : LieSubalgebra R L) : K →ₗ⁅R⁆ Module.End R K.bottQuotient :=
  LieSubmodule.Quotient.actionAsEndoMap K.toLieSubmodule

/-- Definitional unfolding of `K.bottAction`. -/
theorem bottAction_def (K : LieSubalgebra R L) :
    K.bottAction = LieSubmodule.Quotient.actionAsEndoMap K.toLieSubmodule := rfl

@[simp, grind =] theorem bottAction_apply (K : LieSubalgebra R L) (k : K) (q : K.bottQuotient) :
    K.bottAction k q = ⁅k, q⁆ := rfl

/-- Action of `K` on a coset `x mod K` via the Bott representation. -/
theorem bottAction_mk (K : LieSubalgebra R L) (k : K) (x : L) :
    K.bottAction k (LieSubmodule.Quotient.mk x) = LieSubmodule.Quotient.mk ⁅(k : L), x⁆ := rfl

/-- The `R`-submodule of `K`-flat (Bott-invariant) elements in `L ⧸ K.toLieSubmodule`. -/
def flatQuotient (K : LieSubalgebra R L) : Submodule R (L ⧸ K.toLieSubmodule) :=
  (LieModule.maxTrivSubmodule R K (L ⧸ K.toLieSubmodule)).toSubmodule

/-- Definitional identification of `K.flatQuotient` with `maxTrivSubmodule`. -/
theorem flatQuotient_def (K : LieSubalgebra R L) :
    K.flatQuotient = (LieModule.maxTrivSubmodule R K (L ⧸ K.toLieSubmodule)).toSubmodule := rfl

@[simp, grind =] theorem mem_flatQuotient_iff (K : LieSubalgebra R L)
    {q : L ⧸ K.toLieSubmodule} : q ∈ K.flatQuotient ↔ ∀ k : K, ⁅k, q⁆ = 0 := Iff.rfl

/-- A coset `x mod K` is `K`-flat if and only if `x` lies in `K.normalizer`. -/
theorem mk_mem_flatQuotient_iff (K : LieSubalgebra R L) {x : L} :
    (LieSubmodule.Quotient.mk x : L ⧸ K.toLieSubmodule) ∈ K.flatQuotient ↔ x ∈ K.normalizer := by
  rw [mem_flatQuotient_iff, K.mem_normalizer_iff']
  exact ⟨fun h y hy ↦ (LieSubmodule.Quotient.mk_eq_zero' (N := K.toLieSubmodule)).mp (h ⟨y, hy⟩),
    fun h k ↦ (LieSubmodule.Quotient.mk_eq_zero' (N := K.toLieSubmodule)).mpr (h k.val k.property)⟩

/-- Canonical `R`-linear projection from `K.normalizer` onto `K.flatQuotient`. -/
def normalizerToFlat (K : LieSubalgebra R L) : K.normalizer →ₗ[R] K.flatQuotient where
  toFun x := ⟨LieSubmodule.Quotient.mk (x : L), K.mk_mem_flatQuotient_iff.mpr x.property⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

@[simp, grind =] theorem coe_normalizerToFlat_apply (K : LieSubalgebra R L) (x : K.normalizer) :
    (K.normalizerToFlat x : L ⧸ K.toLieSubmodule) = LieSubmodule.Quotient.mk (x : L) := rfl

/-- The kernel of `K.normalizerToFlat` is `LieSubalgebra.idealOfLeNormalizer (T := K) le_rfl`. -/
theorem ker_normalizerToFlat (K : LieSubalgebra R L) :
    LinearMap.ker K.normalizerToFlat =
      (LieSubalgebra.idealOfLeNormalizer (T := K) le_rfl).toSubmodule := by
  ext x
  simp [LinearMap.mem_ker, Subtype.ext_iff, LieSubmodule.Quotient.mk_eq_zero',
    LieSubalgebra.mem_idealOfLeNormalizer]

/-- `K.normalizerToFlat` is surjective onto `K.flatQuotient`. -/
theorem surjective_normalizerToFlat (K : LieSubalgebra R L) :
    Function.Surjective K.normalizerToFlat := fun ⟨q, hq⟩ ↦ by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K.toLieSubmodule.toSubmodule q
  exact ⟨⟨x, K.mk_mem_flatQuotient_iff.mp hq⟩, rfl⟩

/-- Canonical `R`-linear equivalence
`(K.normalizer ⧸ LieSubalgebra.idealOfLeNormalizer (T := K) le_rfl) ≃ₗ[R] K.flatQuotient`. -/
noncomputable def quotientNormalizerLinearEquivFlat (K : LieSubalgebra R L) :
    (K.normalizer ⧸ LieSubalgebra.idealOfLeNormalizer (T := K) le_rfl) ≃ₗ[R] K.flatQuotient :=
  LinearEquiv.ofBijective
    ((LieSubalgebra.idealOfLeNormalizer (T := K) le_rfl).toSubmodule.liftQ K.normalizerToFlat
      (by rw [← K.ker_normalizerToFlat]))
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
      obtain ⟨x, rfl⟩ := (LieSubalgebra.idealOfLeNormalizer (T := K) le_rfl).surjective_mkQ q
      exact (LieSubalgebra.idealOfLeNormalizer (T := K) le_rfl).mkQ_eq_zero.mpr <| by
        rwa [← LieSubmodule.mem_toSubmodule, ← K.ker_normalizerToFlat, LinearMap.mem_ker],
     fun y ↦ by obtain ⟨x, rfl⟩ := K.surjective_normalizerToFlat y
                exact ⟨(LieSubalgebra.idealOfLeNormalizer (T := K) le_rfl).mkQ x, rfl⟩⟩

@[simp, grind =] theorem quotientNormalizerLinearEquivFlat_mkQ (K : LieSubalgebra R L)
    (x : K.normalizer) :
    K.quotientNormalizerLinearEquivFlat
      ((LieSubalgebra.idealOfLeNormalizer (T := K) le_rfl).mkQ x) = K.normalizerToFlat x := rfl

@[simp, grind =] theorem quotientNormalizerLinearEquivFlat_symm_normalizerToFlat
    (K : LieSubalgebra R L) (x : K.normalizer) :
    K.quotientNormalizerLinearEquivFlat.symm (K.normalizerToFlat x) =
      (LieSubalgebra.idealOfLeNormalizer (T := K) le_rfl).mkQ x :=
  K.quotientNormalizerLinearEquivFlat.symm_apply_apply
    ((LieSubalgebra.idealOfLeNormalizer (T := K) le_rfl).mkQ x)

/-- Induced `LieRing` structure on `K.flatQuotient`. -/
noncomputable instance instLieRingFlatQuotient (K : LieSubalgebra R L) :
    LieRing K.flatQuotient where
  bracket u v := K.quotientNormalizerLinearEquivFlat
    ⁅K.quotientNormalizerLinearEquivFlat.symm u, K.quotientNormalizerLinearEquivFlat.symm v⁆
  add_lie u v w := by
    let e := K.quotientNormalizerLinearEquivFlat
    change e ⁅e.symm (u + v), e.symm w⁆ = _; rw [map_add, add_lie, map_add]
  lie_add u v w := by
    let e := K.quotientNormalizerLinearEquivFlat
    change e ⁅e.symm u, e.symm (v + w)⁆ = _; rw [map_add, lie_add, map_add]
  lie_self _ := by change K.quotientNormalizerLinearEquivFlat ⁅_, _⁆ = 0; rw [lie_self, map_zero]
  leibniz_lie u v w := by
    let e := K.quotientNormalizerLinearEquivFlat
    change e ⁅e.symm u, e.symm (e ⁅e.symm v, e.symm w⁆)⁆ =
      e ⁅e.symm (e ⁅e.symm u, e.symm v⁆), e.symm w⁆ +
        e ⁅e.symm v, e.symm (e ⁅e.symm u, e.symm w⁆)⁆
    rw [e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply, leibniz_lie, map_add]

/-- Induced `LieAlgebra R` structure on `K.flatQuotient`. -/
noncomputable instance instLieAlgebraFlatQuotient (K : LieSubalgebra R L) :
    LieAlgebra R K.flatQuotient where
  lie_smul r u v := by
    let e := K.quotientNormalizerLinearEquivFlat
    change e ⁅e.symm u, e.symm (r • v)⁆ = r • e ⁅e.symm u, e.symm v⁆
    rw [map_smul, lie_smul, map_smul]

/-- Canonical Lie `R`-algebra equivalence
`(K.normalizer ⧸ LieSubalgebra.idealOfLeNormalizer (T := K) le_rfl) ≃ₗ⁅R⁆ K.flatQuotient`. -/
noncomputable def quotientNormalizerLieEquivFlat (K : LieSubalgebra R L) :
    (K.normalizer ⧸ LieSubalgebra.idealOfLeNormalizer (T := K) le_rfl) ≃ₗ⁅R⁆ K.flatQuotient where
  __ := K.quotientNormalizerLinearEquivFlat
  map_lie' {u v} := by
    let e := K.quotientNormalizerLinearEquivFlat
    change e ⁅u, v⁆ = e ⁅e.symm (e u), e.symm (e v)⁆; rw [e.symm_apply_apply, e.symm_apply_apply]

@[simp, grind =] theorem quotientNormalizerLieEquivFlat_mkQ (K : LieSubalgebra R L)
    (x : K.normalizer) :
    K.quotientNormalizerLieEquivFlat
      ((LieSubalgebra.idealOfLeNormalizer (T := K) le_rfl).mkQ x) = K.normalizerToFlat x := rfl

@[simp, grind =] theorem quotientNormalizerLieEquivFlat_symm_normalizerToFlat
    (K : LieSubalgebra R L) (x : K.normalizer) :
    K.quotientNormalizerLieEquivFlat.symm (K.normalizerToFlat x) =
      (LieSubalgebra.idealOfLeNormalizer (T := K) le_rfl).mkQ x :=
  K.quotientNormalizerLinearEquivFlat_symm_normalizerToFlat x

/-- Explicit bracket formula on `K.flatQuotient` for representatives in `K.normalizer`. -/
@[simp, grind =] theorem lie_normalizerToFlat (K : LieSubalgebra R L) (x y : K.normalizer) :
    ⁅K.normalizerToFlat x, K.normalizerToFlat y⁆ = K.normalizerToFlat ⁅x, y⁆ := by
  have h := K.quotientNormalizerLieEquivFlat.map_lie
    ((LieSubalgebra.idealOfLeNormalizer (T := K) le_rfl).mkQ x)
    ((LieSubalgebra.idealOfLeNormalizer (T := K) le_rfl).mkQ y)
  rw [← LieHom.map_lie] at h; exact h.symm

/-- Explicit bracket formula on `K.flatQuotient` in terms of cosets in `L ⧸ K.toLieSubmodule`. -/
theorem lie_mk_eq_mk_lie (K : LieSubalgebra R L) {x y : L} (hx : x ∈ K.normalizer)
    (hy : y ∈ K.normalizer) :
    ((⁅(⟨LieSubmodule.Quotient.mk x, K.mk_mem_flatQuotient_iff.mpr hx⟩ : K.flatQuotient),
       ⟨LieSubmodule.Quotient.mk y, K.mk_mem_flatQuotient_iff.mpr hy⟩⁆ : K.flatQuotient) :
      L ⧸ K.toLieSubmodule) = LieSubmodule.Quotient.mk ⁅x, y⁆ :=
  congrArg Subtype.val (K.lie_normalizerToFlat ⟨x, hx⟩ ⟨y, hy⟩)
end BottRepresentation

section BottNaturality
variable {R L₁ L₂ L₃ : Type*} [CommRing R]
  [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] [LieRing L₃] [LieAlgebra R L₃]
  {K₁ : LieSubalgebra R L₁} {K₂ : LieSubalgebra R L₂} {K₃ : LieSubalgebra R L₃}
/-- Induced `R`-linear map `K₁.bottQuotient →ₗ[R] K₂.bottQuotient`. -/
def mapBottQuotient (φ : L₁ →ₗ⁅R⁆ L₂) (hK : ∀ k ∈ K₁, φ k ∈ K₂) :
    K₁.bottQuotient →ₗ[R] K₂.bottQuotient :=
  K₁.toLieSubmodule.toSubmodule.mapQ K₂.toLieSubmodule.toSubmodule φ.toLinearMap
    (fun k hk ↦ hK k hk)

@[simp, grind =] theorem mapBottQuotient_mk (φ : L₁ →ₗ⁅R⁆ L₂)
    (hK : ∀ k ∈ K₁, φ k ∈ K₂) (x : L₁) :
    mapBottQuotient φ hK (LieSubmodule.Quotient.mk x) = LieSubmodule.Quotient.mk (φ x) := rfl

/-- `mapBottQuotient φ hK` intertwines the Bott actions of `K₁` and `K₂`. -/
theorem mapBottQuotient_bottAction (φ : L₁ →ₗ⁅R⁆ L₂) (hK : ∀ k ∈ K₁, φ k ∈ K₂)
    (k : K₁) (q : K₁.bottQuotient) :
    mapBottQuotient φ hK (K₁.bottAction k q) =
      K₂.bottAction (φ.restrict hK k) (mapBottQuotient φ hK q) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K₁.toLieSubmodule.toSubmodule q
  rw [K₁.bottAction_mk, mapBottQuotient_mk, mapBottQuotient_mk, K₂.bottAction_mk,
    LieHom.coe_restrict_apply, φ.map_lie]

@[simp] theorem mapBottQuotient_id (K : LieSubalgebra R L₁) :
    mapBottQuotient (LieHom.id : L₁ →ₗ⁅R⁆ L₁) (K₁ := K) (K₂ := K) (fun _ hk ↦ hk) =
      (LinearMap.id : K.bottQuotient →ₗ[R] K.bottQuotient) := by
  ext q; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K.toLieSubmodule.toSubmodule q; rfl

/-- Functoriality of `mapBottQuotient` under composition. -/
theorem mapBottQuotient_comp (φ : L₁ →ₗ⁅R⁆ L₂) (ψ : L₂ →ₗ⁅R⁆ L₃)
    (hK₁ : ∀ k ∈ K₁, φ k ∈ K₂) (hK₂ : ∀ k ∈ K₂, ψ k ∈ K₃) :
    mapBottQuotient (ψ.comp φ) (fun k hk ↦ hK₂ _ (hK₁ k hk)) =
      (mapBottQuotient ψ hK₂).comp (mapBottQuotient φ hK₁) := by
  ext q; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K₁.toLieSubmodule.toSubmodule q; rfl

/-- If `φ` maps `K₁` surjectively onto `K₂`, then `φ` maps `K₁.normalizer` into `K₂.normalizer`. -/
theorem mem_normalizer_of_surjOn (φ : L₁ →ₗ⁅R⁆ L₂) (hK : ∀ k ∈ K₁, φ k ∈ K₂)
    (hsurj : Set.SurjOn φ K₁ K₂) {x : L₁} (hx : x ∈ K₁.normalizer) : φ x ∈ K₂.normalizer := by
  rw [K₂.mem_normalizer_iff']; intro k₂ hk₂; obtain ⟨k₁, hk₁, rfl⟩ := hsurj hk₂
  rw [← φ.map_lie]; exact hK _ ((K₁.mem_normalizer_iff' x).mp hx k₁ hk₁)

/-- Induced Lie `R`-algebra homomorphism `K₁.flatQuotient →ₗ⁅R⁆ K₂.flatQuotient`. -/
noncomputable def mapFlatQuotient (φ : L₁ →ₗ⁅R⁆ L₂) (hK : ∀ k ∈ K₁, φ k ∈ K₂)
    (hN : ∀ x ∈ K₁.normalizer, φ x ∈ K₂.normalizer) : K₁.flatQuotient →ₗ⁅R⁆ K₂.flatQuotient where
  toFun q := ⟨mapBottQuotient φ hK q.val, by
    rcases q with ⟨q₁, hq₁⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K₁.toLieSubmodule.toSubmodule q₁
    exact K₂.mk_mem_flatQuotient_iff.mpr (hN x (K₁.mk_mem_flatQuotient_iff.mp hq₁))⟩
  map_add' _ _ := Subtype.ext (map_add (mapBottQuotient φ hK) _ _)
  map_smul' r q := Subtype.ext ((mapBottQuotient φ hK).map_smul r q.val)
  map_lie' {u v} := by
    obtain ⟨x, rfl⟩ := K₁.surjective_normalizerToFlat u
    obtain ⟨y, rfl⟩ := K₁.surjective_normalizerToFlat v
    apply Subtype.ext; rw [K₁.lie_normalizerToFlat]
    change mapBottQuotient φ hK (K₁.normalizerToFlat ⁅x, y⁆ : L₁ ⧸ K₁.toLieSubmodule) =
      (⁅K₂.normalizerToFlat ⟨φ x.val, hN x.val x.property⟩,
        K₂.normalizerToFlat ⟨φ y.val, hN y.val y.property⟩⁆ : K₂.flatQuotient)
    rw [K₂.lie_normalizerToFlat]
    change (LieSubmodule.Quotient.mk (φ ⁅x.val, y.val⁆) : L₂ ⧸ K₂.toLieSubmodule) =
      LieSubmodule.Quotient.mk ⁅φ x.val, φ y.val⁆; rw [φ.map_lie]

@[simp, grind =] theorem coe_mapFlatQuotient_apply (φ : L₁ →ₗ⁅R⁆ L₂) (hK : ∀ k ∈ K₁, φ k ∈ K₂)
    (hN : ∀ x ∈ K₁.normalizer, φ x ∈ K₂.normalizer) (q : K₁.flatQuotient) :
    (mapFlatQuotient φ hK hN q : L₂ ⧸ K₂.toLieSubmodule) = mapBottQuotient φ hK q.val := rfl

@[simp] theorem mapFlatQuotient_id (K : LieSubalgebra R L₁) :
    mapFlatQuotient (LieHom.id : L₁ →ₗ⁅R⁆ L₁) (K₁ := K) (K₂ := K)
      (fun _ hk ↦ hk) (fun _ hx ↦ hx) = LieHom.id := by
  ext q; exact LinearMap.congr_fun (mapBottQuotient_id K) q.val

/-- Functoriality of `mapFlatQuotient` under composition. -/
theorem mapFlatQuotient_comp (φ : L₁ →ₗ⁅R⁆ L₂) (ψ : L₂ →ₗ⁅R⁆ L₃)
    (hK₁ : ∀ k ∈ K₁, φ k ∈ K₂) (hK₂ : ∀ k ∈ K₂, ψ k ∈ K₃)
    (hN₁ : ∀ x ∈ K₁.normalizer, φ x ∈ K₂.normalizer)
    (hN₂ : ∀ x ∈ K₂.normalizer, ψ x ∈ K₃.normalizer) :
    mapFlatQuotient (ψ.comp φ) (fun k hk ↦ hK₂ _ (hK₁ k hk)) (fun x hx ↦ hN₂ _ (hN₁ x hx)) =
      (mapFlatQuotient ψ hK₂ hN₂).comp (mapFlatQuotient φ hK₁ hN₁) := by
  ext q; exact LinearMap.congr_fun (mapBottQuotient_comp φ ψ hK₁ hK₂) q.val
end BottNaturality
end LieSubalgebra

/-! ### Part 2: Atiyah derivations (`Der(E)`), connections, and Lie–Rinehart Bott connections -/

/-- An Atiyah derivation (covariant differential operator of order at most `1` with scalar symbol)
on an `(R, A)`-module `E`: an `R`-linear endomorphism paired with `symbol : Derivation R A A`
satisfying `D (a • e) = a • D e + symbol a • e`. -/
structure AtiyahDerivation (R A E : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup E] [Module R E] [Module A E] where
  /-- Underlying `R`-linear endomorphism `E →ₗ[R] E`. -/
  toLinearMap : Module.End R E
  /-- Scalar symbol in `Derivation R A A`. -/
  symbol : Derivation R A A
  /-- Leibniz rule `D (a • e) = a • D e + symbol a • e`. -/
  leibniz' (a : A) (e : E) : toLinearMap (a • e) = a • toLinearMap e + symbol a • e

namespace AtiyahDerivation
section Basic
variable {R A E : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup E] [Module R E] [Module A E]

/-- Coercion of an `AtiyahDerivation R A E` to its underlying map `E → E`. -/
instance instCoeFun : CoeFun (AtiyahDerivation R A E) (fun _ ↦ E → E) := ⟨fun D ↦ D.toLinearMap⟩

@[simp] theorem coe_mk (f : Module.End R E) (σ : Derivation R A A) (h) :
    ⇑(AtiyahDerivation.mk f σ h) = ⇑f := rfl

/-- Two Atiyah derivations are equal if they agree on `E` and have the same symbol. -/
@[ext] theorem ext {D₁ D₂ : AtiyahDerivation R A E}
    (hfun : ∀ e : E, D₁ e = D₂ e) (hsym : ∀ a : A, D₁.symbol a = D₂.symbol a) : D₁ = D₂ := by
  cases D₁; cases D₂; congr; exacts [LinearMap.ext hfun, Derivation.ext hsym]

/-- Over a faithful `A`-module `E`, an Atiyah derivation is determined by its action on `E`. -/
theorem ext_of_faithfulSMul [FaithfulSMul A E] {D₁ D₂ : AtiyahDerivation R A E}
    (hfun : ∀ e : E, D₁ e = D₂ e) : D₁ = D₂ := by
  refine ext hfun fun a ↦ eq_of_smul_eq_smul (α := E) fun e ↦ ?_
  have h1 := D₁.leibniz' a e; have h2 := D₂.leibniz' a e
  rw [show D₁.toLinearMap (a • e) = D₂.toLinearMap (a • e) from hfun (a • e),
      show D₁.toLinearMap e = D₂.toLinearMap e from hfun e] at h1
  exact add_left_cancel (h1.symm.trans h2)

@[simp, grind =] theorem leibniz (D : AtiyahDerivation R A E) (a : A) (e : E) :
    D (a • e) = a • D e + D.symbol a • e := D.leibniz' a e

@[simp, grind =] theorem map_zero (D : AtiyahDerivation R A E) : D 0 = 0 := D.toLinearMap.map_zero

@[simp, grind =] theorem map_add (D : AtiyahDerivation R A E) (e₁ e₂ : E) :
    D (e₁ + e₂) = D e₁ + D e₂ := D.toLinearMap.map_add e₁ e₂

@[simp, grind =] theorem map_neg (D : AtiyahDerivation R A E) (e : E) :
    D (-e) = -D e := D.toLinearMap.map_neg e

@[simp, grind =] theorem map_sub (D : AtiyahDerivation R A E) (e₁ e₂ : E) :
    D (e₁ - e₂) = D e₁ - D e₂ := D.toLinearMap.map_sub e₁ e₂

/-- An Atiyah derivation is `R`-linear on `E`. -/
@[grind =] theorem map_smul_base (D : AtiyahDerivation R A E) (r : R) (e : E) :
    D (r • e) = r • D e := D.toLinearMap.map_smul r e

/-- Zero Atiyah derivation `(0, 0)`. -/
instance instZero : Zero (AtiyahDerivation R A E) := ⟨⟨0, 0, fun _ _ ↦ by simp⟩⟩

/-- Default `Inhabited` instance on `AtiyahDerivation R A E`. -/
instance instInhabited : Inhabited (AtiyahDerivation R A E) := ⟨0⟩

/-- Sum of Atiyah derivations `(D₁ + D₂, σ₁ + σ₂)`. -/
instance instAdd : Add (AtiyahDerivation R A E) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.toLinearMap + D₂.toLinearMap, D₁.symbol + D₂.symbol, fun _ _ ↦ by
    simp only [LinearMap.add_apply, leibniz, _root_.add_apply, smul_add, add_smul]; abel⟩⟩

/-- Negation of an Atiyah derivation `(-D, -σ)`. -/
instance instNeg : Neg (AtiyahDerivation R A E) :=
  ⟨fun D ↦ ⟨-D.toLinearMap, -D.symbol, fun _ _ ↦ by
    simp only [LinearMap.neg_apply, leibniz, _root_.neg_apply, smul_neg, neg_smul]; abel⟩⟩

/-- Difference of Atiyah derivations `(D₁ - D₂, σ₁ - σ₂)`. -/
instance instSub : Sub (AtiyahDerivation R A E) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.toLinearMap - D₂.toLinearMap, D₁.symbol - D₂.symbol, fun _ _ ↦ by
    simp only [LinearMap.sub_apply, leibniz, _root_.sub_apply, smul_sub, sub_smul]; abel⟩⟩

@[simp, grind =] theorem zero_apply (e : E) : (0 : AtiyahDerivation R A E) e = 0 := rfl

@[simp, grind =] theorem zero_symbol : (0 : AtiyahDerivation R A E).symbol = 0 := rfl

@[simp, grind =] theorem add_apply (D₁ D₂ : AtiyahDerivation R A E) (e : E) :
    (D₁ + D₂) e = D₁ e + D₂ e := rfl

@[simp, grind =] theorem add_symbol (D₁ D₂ : AtiyahDerivation R A E) :
    (D₁ + D₂).symbol = D₁.symbol + D₂.symbol := rfl

@[simp, grind =] theorem neg_apply (D : AtiyahDerivation R A E) (e : E) : (-D) e = -D e := rfl

@[simp, grind =] theorem sub_apply (D₁ D₂ : AtiyahDerivation R A E) (e : E) :
    (D₁ - D₂) e = D₁ e - D₂ e := rfl

/-- Additive commutative group structure on `AtiyahDerivation R A E`. -/
instance instAddCommGroup : AddCommGroup (AtiyahDerivation R A E) where
  add_assoc _ _ _ := ext (fun _ ↦ add_assoc _ _ _) (fun _ ↦ add_assoc _ _ _)
  zero_add _ := ext (fun _ ↦ zero_add _) (fun _ ↦ zero_add _)
  add_zero _ := ext (fun _ ↦ add_zero _) (fun _ ↦ add_zero _)
  add_comm _ _ := ext (fun _ ↦ add_comm _ _) (fun _ ↦ add_comm _ _)
  sub_eq_add_neg _ _ := ext (fun _ ↦ sub_eq_add_neg _ _) (fun _ ↦ sub_eq_add_neg _ _)
  neg_add_cancel _ := ext (fun _ ↦ neg_add_cancel _) (fun _ ↦ neg_add_cancel _)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Commutator Lie bracket `⁅D₁, D₂⁆ = (D₁ ∘ D₂ - D₂ ∘ D₁, ⁅σ₁, σ₂⁆)`. -/
instance instBracket : Bracket (AtiyahDerivation R A E) (AtiyahDerivation R A E) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.toLinearMap.comp D₂.toLinearMap - D₂.toLinearMap.comp D₁.toLinearMap,
    ⁅D₁.symbol, D₂.symbol⁆, fun _ _ ↦ by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, leibniz, map_add,
        Derivation.commutator_apply, sub_smul, smul_sub]; abel⟩⟩

@[simp, grind =] theorem lie_apply (D₁ D₂ : AtiyahDerivation R A E) (e : E) :
    ⁅D₁, D₂⁆ e = D₁ (D₂ e) - D₂ (D₁ e) := rfl

@[simp, grind =] theorem lie_symbol (D₁ D₂ : AtiyahDerivation R A E) :
    ⁅D₁, D₂⁆.symbol = ⁅D₁.symbol, D₂.symbol⁆ := rfl

/-- `LieRing` structure on `AtiyahDerivation R A E` under the commutator bracket. -/
instance instLieRing : LieRing (AtiyahDerivation R A E) where
  add_lie D₁ D₂ D₃ := ext (fun _ ↦ by simp only [lie_apply, add_apply, map_add]; abel)
    (fun a ↦ congrArg (· a) (add_lie D₁.symbol D₂.symbol D₃.symbol))
  lie_add D₁ D₂ D₃ := ext (fun _ ↦ by simp only [lie_apply, add_apply, map_add]; abel)
    (fun a ↦ congrArg (· a) (lie_add D₁.symbol D₂.symbol D₃.symbol))
  lie_self D := ext (fun _ ↦ sub_self _) (fun a ↦ congrArg (· a) (lie_self D.symbol))
  leibniz_lie D₁ D₂ D₃ := ext (fun _ ↦ by simp only [lie_apply, map_sub, add_apply]; abel)
    (fun a ↦ congrArg (· a) (leibniz_lie D₁.symbol D₂.symbol D₃.symbol))

/-- Anchor action `⁅D, a⁆ = D.symbol a` of `AtiyahDerivation R A E` on `A`. -/
instance instLieRingModule : LieRingModule (AtiyahDerivation R A E) A where
  bracket D a := D.symbol a
  add_lie _ _ _ := rfl
  lie_add D a b := D.symbol.map_add a b
  leibniz_lie D₁ D₂ a := by
    change D₁.symbol (D₂.symbol a) = ⁅D₁.symbol, D₂.symbol⁆ a + D₂.symbol (D₁.symbol a)
    rw [Derivation.commutator_apply]; abel

@[simp, grind =] theorem lie_base_apply (D : AtiyahDerivation R A E) (a : A) :
    ⁅D, a⁆ = D.symbol a := rfl
end Basic

section Tower
variable {R A E : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]

section BaseScalar
variable {S : Type*} [CommRing S] [Algebra S A] [Module S E] [IsScalarTower S A E]
/-- Compatible scalar action of any commutative `A`-base ring `S` (uniformly covering `R` and `A`).
-/
instance instSMul : SMul S (AtiyahDerivation R A E) where
  smul s D := ⟨
    { toFun := fun e ↦ s • D e
      map_add' := fun _ _ ↦ by rw [map_add, smul_add]
      map_smul' := fun r e ↦ by
        simp only [RingHom.id_apply, map_smul_base]
        rw [← algebraMap_smul A s (r • D e), ← algebraMap_smul A r (D e),
          ← algebraMap_smul A s (D e), ← algebraMap_smul A r (algebraMap S A s • D e),
          smul_smul, smul_smul, mul_comm] },
    algebraMap S A s • D.symbol, fun a e ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, leibniz, smul_add, _root_.smul_apply,
        smul_eq_mul, mul_smul]
      rw [← algebraMap_smul A s (a • D e), ← algebraMap_smul A s (D e), smul_smul, smul_smul,
        mul_comm (algebraMap S A s) a, ← algebraMap_smul A s (D.symbol a • e), smul_smul]⟩

@[simp, grind =] theorem smul_apply (s : S) (D : AtiyahDerivation R A E) (e : E) :
    (s • D) e = s • D e := rfl

@[simp, grind =] theorem smul_symbol (s : S) (D : AtiyahDerivation R A E) (a : A) :
    (s • D).symbol a = algebraMap S A s * D.symbol a := rfl

/-- Module structure on `AtiyahDerivation R A E` over any commutative `A`-base ring `S`. -/
instance instModule : Module S (AtiyahDerivation R A E) where
  one_smul _ := ext (fun _ ↦ one_smul S _) (fun _ ↦ by simp)
  mul_smul _ _ _ := ext (fun _ ↦ mul_smul _ _ _) (fun _ ↦ by simp [mul_assoc])
  smul_zero _ := ext (fun _ ↦ smul_zero _) (fun _ ↦ by simp)
  smul_add _ _ _ := ext (fun _ ↦ smul_add _ _ _) (fun _ ↦ by simp [mul_add])
  add_smul _ _ _ := ext (fun _ ↦ add_smul _ _ _) (fun _ ↦ by simp [add_mul])
  zero_smul _ := ext (fun _ ↦ zero_smul S _) (fun _ ↦ by simp)
end BaseScalar
/-- Scalar tower `IsScalarTower R A (AtiyahDerivation R A E)`. -/
instance instIsScalarTower : IsScalarTower R A (AtiyahDerivation R A E) where
  smul_assoc r a D := ext (fun e ↦ smul_assoc r a (D e)) (fun _ ↦ by simp [Algebra.smul_def,
    mul_assoc])

/-- `LieAlgebra R` structure on `AtiyahDerivation R A E`. -/
instance instLieAlgebra : LieAlgebra R (AtiyahDerivation R A E) where
  lie_smul r D₁ D₂ := ext (fun _ ↦ by simp only [lie_apply, smul_apply, map_smul_base, smul_sub])
    (fun a ↦ by
      simp only [lie_symbol, smul_symbol, Derivation.commutator_apply, Algebra.smul_def,
        Derivation.leibniz, Derivation.map_algebraMap, Algebra.algebraMap_self, RingHom.id_apply]
      ring)

/-- `R`-linear Lie module compatibility of the anchor action on `A`. -/
instance instLieModule : LieModule R (AtiyahDerivation R A E) A where
  smul_lie r D a := by change algebraMap R A r * D.symbol a = r • D.symbol a; rw [Algebra.smul_def]
  lie_smul r D a := D.symbol.map_smul r a

/-- `LieRinehartRing A (AtiyahDerivation R A E)` instance with anchor given by `symbol`. -/
instance instLieRinehartRing : LieRinehartRing A (AtiyahDerivation R A E) where
  lie_smul_eq_mul' a b D := by change algebraMap A A a * D.symbol b = a * D.symbol b; rfl
  leibniz_mul_right' D a b := by
    change D.symbol (a * b) = a • D.symbol b + D.symbol a * b
    rw [D.symbol.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b]
  leibniz_smul_right' D₁ D₂ a := ext (fun _ ↦ by
      simp only [lie_apply, smul_apply, leibniz, add_apply, lie_base_apply, smul_sub]; abel)
    (fun b ↦ by
      change ⁅D₁.symbol, a • D₂.symbol⁆ b = a * ⁅D₁.symbol, D₂.symbol⁆ b + D₁.symbol a * D₂.symbol b
      rw [LieRinehartRing.leibniz_smul_right]; rfl)

/-- `LieRinehartAlgebra R A (AtiyahDerivation R A E)` instance. -/
instance instLieRinehartAlgebra : LieRinehartAlgebra R A (AtiyahDerivation R A E) where

/-- The anchor of `AtiyahDerivation R A E` is the symbol map `D ↦ D.symbol`. -/
@[simp, grind =] theorem anchor_eq_symbol (D : AtiyahDerivation R A E) :
    LieRinehartAlgebra.anchor R A (AtiyahDerivation R A E) D = D.symbol := by ext a; rfl

/-- Embed an `A`-linear endomorphism `φ : Module.End A E` as a zero-symbol Atiyah derivation. -/
def ofEndA : Module.End A E →ₗ[A] AtiyahDerivation R A E where
  toFun φ := ⟨φ.restrictScalars R, 0, fun _ _ ↦ by simp⟩
  map_add' _ _ := ext (fun _ ↦ rfl) (fun _ ↦ by simp)
  map_smul' _ _ := ext (fun _ ↦ rfl) (fun _ ↦ by simp)

@[simp, grind =] theorem ofEndA_apply (φ : Module.End A E) (e : E) :
    ofEndA (R := R) φ e = φ e := rfl

@[simp, grind =] theorem ofEndA_symbol (φ : Module.End A E) :
    (ofEndA (R := R) φ).symbol = 0 := rfl
end Tower

section MapEquiv
variable {R A E₁ E₂ : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup E₁] [Module R E₁] [Module A E₁] [IsScalarTower R A E₁]
  [AddCommGroup E₂] [Module R E₂] [Module A E₂] [IsScalarTower R A E₂]
/-- Conjugation by `e : E₁ ≃ₗ[A] E₂` induces a base-preserving Lie–Rinehart equivalence
`AtiyahDerivation R A E₁ ≃ₗ⁅AlgEquiv.refl⁆ AtiyahDerivation R A E₂`. -/
def mapEquiv (e : E₁ ≃ₗ[A] E₂) :
    AtiyahDerivation R A E₁ ≃ₗ⁅(AlgEquiv.refl : A ≃ₐ[R] A)⁆ AtiyahDerivation R A E₂ where
  toFun D := ⟨((e.toLinearMap.restrictScalars R).comp D.toLinearMap).comp
    (e.symm.toLinearMap.restrictScalars R), D.symbol, fun a v ↦ by
      change e (D (e.symm (a • v))) = a • e (D (e.symm v)) + D.symbol a • v
      rw [e.symm.map_smul, D.leibniz, e.map_add, e.map_smul, e.map_smul, e.apply_symm_apply]⟩
  invFun D := ⟨((e.symm.toLinearMap.restrictScalars R).comp D.toLinearMap).comp
    (e.toLinearMap.restrictScalars R), D.symbol, fun a v ↦ by
      change e.symm (D (e (a • v))) = a • e.symm (D (e v)) + D.symbol a • v
      rw [e.map_smul, D.leibniz, e.symm.map_add, e.symm.map_smul, e.symm.map_smul,
        e.symm_apply_apply]⟩
  left_inv D := ext (fun v ↦ by change e.symm (e (D (e.symm (e v)))) = D v; simp) (fun _ ↦ rfl)
  right_inv D := ext (fun v ↦ by change e (e.symm (D (e (e.symm v)))) = D v; simp) (fun _ ↦ rfl)
  map_add' D₁ D₂ := ext (fun v ↦ e.map_add (D₁ (e.symm v)) (D₂ (e.symm v))) (fun _ ↦ rfl)
  map_smul' r D := ext (fun v ↦ e.toLinearMap.map_smul_of_tower r (D (e.symm v))) (fun _ ↦ rfl)
  map_lie' {D₁ D₂} := ext (fun v ↦ by
    change e (D₁ (D₂ (e.symm v)) - D₂ (D₁ (e.symm v))) =
      e (D₁ (e.symm (e (D₂ (e.symm v))))) - e (D₂ (e.symm (e (D₁ (e.symm v))))); simp) (fun _ ↦ rfl)
  map_smul_apply' a D := ext (fun v ↦ e.map_smul a (D (e.symm v))) (fun _ ↦ rfl)
  apply_lie' _ _ := rfl

@[simp, grind =] theorem mapEquiv_apply (e : E₁ ≃ₗ[A] E₂) (D : AtiyahDerivation R A E₁) (v : E₂) :
    mapEquiv (R := R) e D v = e (D (e.symm v)) := rfl

@[simp, grind =] theorem mapEquiv_symbol (e : E₁ ≃ₗ[A] E₂) (D : AtiyahDerivation R A E₁) :
    (mapEquiv (R := R) e D).symbol = D.symbol := rfl
end MapEquiv
end AtiyahDerivation

/-! ### Bridge between `(A, L)`-connections and Atiyah derivations -/

namespace LieRinehartAlgebra
namespace Connection
section AtiyahBridge
variable {R A L E : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]
  [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]
/-- Interpret an `(A, L)`-connection `conn` on `E` as an `A`-linear map into
`AtiyahDerivation R A E`. -/
def toAtiyah (conn : Connection R A L E) : L →ₗ[A] AtiyahDerivation R A E where
  toFun x := ⟨conn x, LieRinehartAlgebra.anchor R A L x, fun a e ↦ by
    change conn x (a • e) = a • conn x e + ⁅x, a⁆ • e; rw [conn.leibniz, add_comm]⟩
  map_add' x y := AtiyahDerivation.ext (fun e ↦ conn.add_apply x y e) (fun a ↦ add_lie x y a)
  map_smul' a x := AtiyahDerivation.ext (fun e ↦ conn.map_smul_left a x e)
    (fun b ↦ LieRinehartRing.lie_smul_eq_mul a b x)

@[simp, grind =] theorem toAtiyah_apply (conn : Connection R A L E) (x : L) (e : E) :
    conn.toAtiyah x e = conn x e := rfl

@[simp, grind =] theorem toAtiyah_symbol (conn : Connection R A L E) (x : L) :
    (conn.toAtiyah x).symbol = LieRinehartAlgebra.anchor R A L x := rfl

/-- An `(A, L)`-connection `conn` is flat iff `conn.toAtiyah` preserves the Lie bracket. -/
theorem isFlat_iff_toAtiyah_lie (conn : Connection R A L E) :
    conn.IsFlat ↔ ∀ x y : L, conn.toAtiyah ⁅x, y⁆ = ⁅conn.toAtiyah x, conn.toAtiyah y⁆ := by
  rw [conn.isFlat_iff_map_lie]
  exact ⟨fun h x y ↦ AtiyahDerivation.ext (fun e ↦ h x y e) (fun a ↦ lie_lie x y a),
    fun h x y e ↦ by simpa [AtiyahDerivation.lie_apply] using congrArg (fun D ↦ D e) (h x y)⟩

/-- Base-preserving Lie–Rinehart morphism `L →ₗ⁅AlgHom.id R A⁆ AtiyahDerivation R A E` of a flat
connection. -/
def IsFlat.toAtiyahHom {conn : Connection R A L E} (hflat : conn.IsFlat) :
    L →ₗ⁅AlgHom.id R A⁆ AtiyahDerivation R A E where
  toLinearMap := conn.toAtiyah.restrictScalars R
  map_lie' {x y} := (conn.isFlat_iff_toAtiyah_lie.mp hflat) x y
  map_smul_apply' a x := conn.toAtiyah.map_smul a x
  apply_lie' _ _ := rfl

@[simp, grind =] theorem IsFlat.toAtiyahHom_apply {conn : Connection R A L E}
    (hflat : conn.IsFlat) (x : L) : hflat.toAtiyahHom x = conn.toAtiyah x := rfl

/-- Canonical bijection between flat `(A, L)`-connections on `E` and base-preserving Lie–Rinehart
morphisms `L →ₗ⁅AlgHom.id R A⁆ AtiyahDerivation R A E`. -/
def flatEquivAtiyahHom :
    {conn : Connection R A L E // conn.IsFlat} ≃ (L →ₗ⁅AlgHom.id R A⁆ AtiyahDerivation R A E) where
  toFun conn := conn.property.toAtiyahHom
  invFun F :=
    ⟨{ toFun := fun x ↦ (F x).toLinearMap
       map_add' := fun x y ↦ LinearMap.ext fun e ↦ congrArg (fun D ↦ D e) (F.map_add x y)
       map_smul' := fun r x ↦ LinearMap.ext fun e ↦ congrArg (fun D ↦ D e) (F.map_smul r x)
       map_smul_left' := fun a x e ↦ congrArg (fun D ↦ D e) (F.map_smul_id a x)
       leibniz' := fun x a e ↦ by
         change F x (a • e) = ⁅x, a⁆ • e + a • F x e
         rw [(F x).leibniz, add_comm, ← AtiyahDerivation.lie_base_apply, F.apply_lie_id] },
     (isFlat_iff_map_lie _).mpr fun x y e ↦ congrArg (fun D ↦ D e) (F.map_lie x y)⟩
  left_inv _ := Subtype.ext <| Connection.ext fun _ _ ↦ rfl
  right_inv F := LieRinehartAlgebra.Hom.ext fun x ↦
    AtiyahDerivation.ext (fun _ ↦ rfl) fun a ↦ F.apply_lie a x

@[simp, grind =] theorem flatEquivAtiyahHom_apply
    (conn : {conn : Connection R A L E // conn.IsFlat}) (x : L) :
    flatEquivAtiyahHom conn x = conn.val.toAtiyah x := rfl

@[simp, grind =] theorem flatEquivAtiyahHom_symm_apply
    (F : L →ₗ⁅AlgHom.id R A⁆ AtiyahDerivation R A E) (x : L) (e : E) :
    (flatEquivAtiyahHom.symm F).val x e = F x e := rfl
end AtiyahBridge
end Connection
end LieRinehartAlgebra

/-! ### Lie–Rinehart Bott connection, flat sections, and naturality -/

namespace LieRinehartSubalgebra
section BottConnection
variable (R : Type*) {A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]
/-- Canonical Bott connection `∇^{Bott}_k (x mod K) = ⁅k, x⁆ mod K` of `K` on `L ⧸ K`. -/
def bottConnection (K : LieRinehartSubalgebra A L) :
    LieRinehartAlgebra.Connection R A K (L ⧸ K.toSubmodule) where
  toFun k := (K.toSubmodule.restrictScalars R).mapQ (K.toSubmodule.restrictScalars R)
    (LieModule.toEnd R L L (k : L)) (fun _ hx ↦ K.lie_mem k.property hx)
  map_add' k₁ k₂ := LinearMap.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K.toSubmodule q
    change K.toSubmodule.mkQ ⁅(k₁ : L) + (k₂ : L), x⁆ =
      K.toSubmodule.mkQ ⁅(k₁ : L), x⁆ + K.toSubmodule.mkQ ⁅(k₂ : L), x⁆; rw [add_lie, map_add]
  map_smul' r k := LinearMap.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K.toSubmodule q
    change K.toSubmodule.mkQ ⁅r • (k : L), x⁆ = r • K.toSubmodule.mkQ ⁅(k : L), x⁆
    rw [smul_lie, LinearMap.map_smul_of_tower]
  map_smul_left' a k q := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K.toSubmodule q
    change K.toSubmodule.mkQ ⁅a • (k : L), x⁆ = a • K.toSubmodule.mkQ ⁅(k : L), x⁆
    rw [LieRinehartRing.smul_lie_left, map_sub, map_smul]
    have h0 : K.toSubmodule.mkQ (⁅x, a⁆ • (k : L)) = 0 :=
      (Submodule.Quotient.mk_eq_zero K.toSubmodule).mpr (K.smul_mem ⁅x, a⁆ k.property)
    rw [h0, sub_zero]
  leibniz' k a q := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K.toSubmodule q
    change K.toSubmodule.mkQ ⁅(k : L), a • x⁆ =
      ⁅(k : L), a⁆ • K.toSubmodule.mkQ x + a • K.toSubmodule.mkQ ⁅(k : L), x⁆
    rw [LieRinehartRing.leibniz_smul_right, map_add, map_smul, map_smul, add_comm]

/-- Evaluation of the Bott connection on a quotient class `x mod K`. -/
theorem bottConnection_mk (K : LieRinehartSubalgebra A L) (k : K) (x : L) :
    K.bottConnection R k (K.toSubmodule.mkQ x) = K.toSubmodule.mkQ ⁅(k : L), x⁆ := rfl

/-- The Bott connection `K.bottConnection R` is flat by the Jacobi identity. -/
theorem isFlat_bottConnection (K : LieRinehartSubalgebra A L) :
    (K.bottConnection R).IsFlat :=
  (LieRinehartAlgebra.Connection.isFlat_iff_map_lie _).mpr fun k₁ k₂ q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K.toSubmodule q
    change K.toSubmodule.mkQ ⁅⁅(k₁ : L), (k₂ : L)⁆, x⁆ =
      K.toSubmodule.mkQ ⁅(k₁ : L), ⁅(k₂ : L), x⁆⁆ - K.toSubmodule.mkQ ⁅(k₂ : L), ⁅(k₁ : L), x⁆⁆
    rw [lie_lie, map_sub]

/-- The covariant exterior derivative of the Bott connection squares to zero in every degree. -/
@[simp, grind =] theorem bottConnection_extDeriv_extDeriv (K : LieRinehartSubalgebra A L)
    (n : ℕ) (ω : K [⋀^Fin n]→ₗ[A] (L ⧸ K.toSubmodule)) :
    (K.bottConnection R).extDeriv (n + 1) ((K.bottConnection R).extDeriv n ω) = 0 :=
  (K.isFlat_bottConnection R).extDeriv_extDeriv n ω

/-- Linear-map composition form of `bottConnection_extDeriv_extDeriv`. -/
theorem bottConnection_extDeriv_comp_extDeriv (K : LieRinehartSubalgebra A L) (n : ℕ) :
    ((K.bottConnection R).extDeriv (n + 1)).comp ((K.bottConnection R).extDeriv n) = 0 :=
  (K.isFlat_bottConnection R).extDeriv_comp_extDeriv n

/-- Canonical Lie–Rinehart morphism `K →ₗ⁅AlgHom.id R A⁆ AtiyahDerivation R A (L ⧸ K.toSubmodule)`
associated to the flat Bott connection. -/
def bottAtiyahHom (K : LieRinehartSubalgebra A L) :
    K →ₗ⁅AlgHom.id R A⁆ AtiyahDerivation R A (L ⧸ K.toSubmodule) :=
  (K.isFlat_bottConnection R).toAtiyahHom

/-- Evaluation of `K.bottAtiyahHom R` on a quotient class `x mod K`. -/
theorem bottAtiyahHom_apply_mk (K : LieRinehartSubalgebra A L) (k : K) (x : L) :
    K.bottAtiyahHom R k (K.toSubmodule.mkQ x) = K.toSubmodule.mkQ ⁅(k : L), x⁆ := rfl

@[simp, grind =] theorem bottAtiyahHom_symbol (K : LieRinehartSubalgebra A L) (k : K) :
    (K.bottAtiyahHom R k).symbol = LieRinehartAlgebra.anchor R A K k := rfl

/-- Canonical `R`-linear equivalence `(L ⧸ K) ≃ₗ[R] (K.toLieSubalgebra R).bottQuotient`. -/
def bottQuotientEquiv (K : LieRinehartSubalgebra A L) :
    (L ⧸ K.toSubmodule) ≃ₗ[R] (K.toLieSubalgebra R).bottQuotient where
  toLinearMap := (K.toSubmodule.restrictScalars R).mapQ
    (K.toLieSubalgebra R).toLieSubmodule.toSubmodule LinearMap.id
    (fun x hx ↦ (Set.ext_iff.mp (K.coe_toLieSubalgebra R) x).mpr hx)
  invFun := ((K.toLieSubalgebra R).toLieSubmodule.toSubmodule).mapQ
    (K.toSubmodule.restrictScalars R) LinearMap.id
    (fun x hx ↦ (Set.ext_iff.mp (K.coe_toLieSubalgebra R) x).mp hx)
  left_inv q := by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K.toSubmodule q; rfl
  right_inv q := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective
      (K.toLieSubalgebra R).toLieSubmodule.toSubmodule q; rfl

/-- Evaluation of `bottQuotientEquiv` on a quotient class `x mod K`. -/
theorem bottQuotientEquiv_mk (K : LieRinehartSubalgebra A L) (x : L) :
    K.bottQuotientEquiv R (K.toSubmodule.mkQ x) = LieSubmodule.Quotient.mk x := rfl

@[simp, grind =] theorem bottQuotientEquiv_symm_mk (K : LieRinehartSubalgebra A L) (x : L) :
    (K.bottQuotientEquiv R).symm (LieSubmodule.Quotient.mk x) = K.toSubmodule.mkQ x := rfl

/-- `K.bottQuotientEquiv R` intertwines `K.bottConnection R` with the Bott action. -/
theorem bottQuotientEquiv_bottConnection (K : LieRinehartSubalgebra A L) (k : K)
    (q : L ⧸ K.toSubmodule) :
    K.bottQuotientEquiv R (K.bottConnection R k q) =
      (K.toLieSubalgebra R).bottAction
        ⟨k.val, (Set.ext_iff.mp (K.coe_toLieSubalgebra R) k.val).mpr k.property⟩
        (K.bottQuotientEquiv R q) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K.toSubmodule q; rfl

/-- The `R`-submodule of Bott-flat sections `{q ∈ L ⧸ K | ∀ k : K, ∇^{Bott}_k q = 0}`. -/
def flatSections (K : LieRinehartSubalgebra A L) : Submodule R (L ⧸ K.toSubmodule) where
  carrier := {q | ∀ k : K, K.bottConnection R k q = 0}
  add_mem' h₁ h₂ k := by rw [map_add, h₁ k, h₂ k, add_zero]
  zero_mem' k := by rw [map_zero]
  smul_mem' r _ h k := by rw [map_smul, h k, smul_zero]

@[simp, grind =] theorem mem_flatSections_iff (K : LieRinehartSubalgebra A L)
    {q : L ⧸ K.toSubmodule} :
    q ∈ K.flatSections R ↔ ∀ k : K, K.bottConnection R k q = 0 := Iff.rfl

/-- A coset `x mod K` is flat iff `x` lies in `(K.toLieSubalgebra R).normalizer`. -/
theorem mk_mem_flatSections_iff (K : LieRinehartSubalgebra A L) {x : L} :
    K.toSubmodule.mkQ x ∈ K.flatSections R ↔ x ∈ (K.toLieSubalgebra R).normalizer := by
  rw [mem_flatSections_iff, ← (K.toLieSubalgebra R).mk_mem_flatQuotient_iff,
    LieSubalgebra.mem_flatQuotient_iff]
  refine ⟨fun h ⟨k, hk⟩ ↦ ?_, fun h ⟨k, hk⟩ ↦ (K.bottQuotientEquiv R).injective ?_⟩
  · have hk' : k ∈ K := (Set.ext_iff.mp (K.coe_toLieSubalgebra R) k).mp hk
    have h0 := congrArg (K.bottQuotientEquiv R) (h ⟨k, hk'⟩)
    rw [K.bottQuotientEquiv_bottConnection R ⟨k, hk'⟩ (K.toSubmodule.mkQ x), map_zero] at h0
    exact h0
  · rw [K.bottQuotientEquiv_bottConnection R ⟨k, hk⟩ (K.toSubmodule.mkQ x), map_zero]
    exact h ⟨k, (Set.ext_iff.mp (K.coe_toLieSubalgebra R) k).mpr hk⟩

/-- A section `q` is flat if and only if it is closed under `d_{∇^{Bott}}_0`. -/
theorem mem_flatSections_iff_extDeriv_zero (K : LieRinehartSubalgebra A L)
    {q : L ⧸ K.toSubmodule} :
    q ∈ K.flatSections R ↔
      (K.bottConnection R).extDeriv 0 (AlternatingMap.constOfIsEmpty A K (Fin 0) q) = 0 := by
  rw [mem_flatSections_iff]
  exact ⟨fun h ↦ AlternatingMap.ext fun v ↦ by
      rw [LieRinehartAlgebra.Connection.extDeriv_zero_apply]; exact h (v 0),
    fun h k ↦ by simpa [LieRinehartAlgebra.Connection.extDeriv_zero_apply] using congr($h ![k])⟩

/-- `R`-linear equivalence `K.flatSections R ≃ₗ[R] (K.toLieSubalgebra R).flatQuotient`. -/
def flatSectionsLinearEquiv (K : LieRinehartSubalgebra A L) :
    K.flatSections R ≃ₗ[R] (K.toLieSubalgebra R).flatQuotient where
  toFun q := ⟨K.bottQuotientEquiv R q.val, by
    rcases q with ⟨q₁, hq₁⟩; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K.toSubmodule q₁
    exact (K.toLieSubalgebra R).mk_mem_flatQuotient_iff.mpr ((K.mk_mem_flatSections_iff R).mp hq₁)⟩
  invFun q := ⟨(K.bottQuotientEquiv R).symm q.val, by
    rcases q with ⟨q₁, hq₁⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective
      (K.toLieSubalgebra R).toLieSubmodule.toSubmodule q₁
    exact (K.mk_mem_flatSections_iff R).mpr ((K.toLieSubalgebra R).mk_mem_flatQuotient_iff.mp hq₁)⟩
  left_inv q := Subtype.ext ((K.bottQuotientEquiv R).symm_apply_apply q.val)
  right_inv q := Subtype.ext ((K.bottQuotientEquiv R).apply_symm_apply q.val)
  map_add' _ _ := Subtype.ext (map_add (K.bottQuotientEquiv R) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (K.bottQuotientEquiv R) _ _)

/-- Induced `LieRing` structure on `K.flatSections R`. -/
noncomputable instance instLieRingFlatSections (K : LieRinehartSubalgebra A L) :
    LieRing (K.flatSections R) where
  bracket u v := (K.flatSectionsLinearEquiv R).symm
    ⁅K.flatSectionsLinearEquiv R u, K.flatSectionsLinearEquiv R v⁆
  add_lie u v w := by
    let e := K.flatSectionsLinearEquiv R
    change e.symm ⁅e (u + v), e w⁆ = _; rw [map_add, add_lie, map_add]
  lie_add u v w := by
    let e := K.flatSectionsLinearEquiv R
    change e.symm ⁅e u, e (v + w)⁆ = _; rw [map_add, lie_add, map_add]
  lie_self _ := by
    change (K.flatSectionsLinearEquiv R).symm ⁅_, _⁆ = 0; rw [lie_self, map_zero]
  leibniz_lie u v w := by
    let e := K.flatSectionsLinearEquiv R
    change e.symm ⁅e u, e (e.symm ⁅e v, e w⁆)⁆ =
      e.symm ⁅e (e.symm ⁅e u, e v⁆), e w⁆ + e.symm ⁅e v, e (e.symm ⁅e u, e w⁆)⁆
    rw [e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply, leibniz_lie, map_add]

/-- Induced `LieAlgebra R` structure on `K.flatSections R`. -/
noncomputable instance instLieAlgebraFlatSections (K : LieRinehartSubalgebra A L) :
    LieAlgebra R (K.flatSections R) where
  lie_smul r u v := by
    let e := K.flatSectionsLinearEquiv R
    change e.symm ⁅e u, e (r • v)⁆ = r • e.symm ⁅e u, e v⁆; rw [map_smul, lie_smul, map_smul]

/-- Canonical Lie `R`-algebra equivalence
`K.flatSections R ≃ₗ⁅R⁆ (K.toLieSubalgebra R).flatQuotient`. -/
noncomputable def flatSectionsLieEquiv (K : LieRinehartSubalgebra A L) :
    K.flatSections R ≃ₗ⁅R⁆ (K.toLieSubalgebra R).flatQuotient where
  __ := K.flatSectionsLinearEquiv R
  map_lie' := (K.flatSectionsLinearEquiv R).apply_symm_apply _

/-- Explicit bracket formula for flat sections represented by elements in the normalizer. -/
theorem lie_flatSections_mk (K : LieRinehartSubalgebra A L) {x y : L}
    (hx : x ∈ (K.toLieSubalgebra R).normalizer) (hy : y ∈ (K.toLieSubalgebra R).normalizer) :
    ((⁅(⟨K.toSubmodule.mkQ x, (K.mk_mem_flatSections_iff R).mpr hx⟩ : K.flatSections R),
       ⟨K.toSubmodule.mkQ y, (K.mk_mem_flatSections_iff R).mpr hy⟩⁆ : K.flatSections R) :
      L ⧸ K.toSubmodule) = K.toSubmodule.mkQ ⁅x, y⁆ :=
  (K.bottQuotientEquiv R).injective <| (congrArg Subtype.val <|
    (K.flatSectionsLieEquiv R).map_lie
      ⟨K.toSubmodule.mkQ x, (K.mk_mem_flatSections_iff R).mpr hx⟩
      ⟨K.toSubmodule.mkQ y, (K.mk_mem_flatSections_iff R).mpr hy⟩).trans
    ((K.toLieSubalgebra R).lie_mk_eq_mk_lie hx hy)
end BottConnection

section NaturalityBasic
variable {R A L₁ L₂ : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L₁] [LieAlgebra R L₁] [Module A L₁] [LieRingModule L₁ A]
  [LieRing L₂] [LieAlgebra R L₂] [Module A L₂] [LieRingModule L₂ A]
  {K₁ : LieRinehartSubalgebra A L₁} {K₂ : LieRinehartSubalgebra A L₂}
/-- Induced `A`-linear quotient map `(L₁ ⧸ K₁.toSubmodule) →ₗ[A] (L₂ ⧸ K₂.toSubmodule)`. -/
def mapQuotient (Φ : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) (hK : ∀ k ∈ K₁, Φ k ∈ K₂) :
    (L₁ ⧸ K₁.toSubmodule) →ₗ[A] (L₂ ⧸ K₂.toSubmodule) :=
  K₁.toSubmodule.mapQ K₂.toSubmodule (LieRinehartAlgebra.Hom.toBaseLinearMap Φ) (fun k hk ↦ hK k hk)

/-- Action of `mapQuotient` on a quotient class `x mod K₁`. -/
theorem mapQuotient_mk (Φ : L₁ →ₗ⁅AlgHom.id R A⁆ L₂)
    (hK : ∀ k ∈ K₁, Φ k ∈ K₂) (x : L₁) :
    mapQuotient Φ hK (K₁.toSubmodule.mkQ x) = K₂.toSubmodule.mkQ (Φ x) := rfl

/-- When `Φ` is surjective and `K₁ = Φ.comap K₂`, `mapQuotient Φ hK` is bijective. -/
theorem bijective_mapQuotient_of_surjective_comap (Φ : L₁ →ₗ⁅AlgHom.id R A⁆ L₂)
    (hsurj : Function.Surjective Φ) (K₂ : LieRinehartSubalgebra A L₂) :
    Function.Bijective
      (mapQuotient Φ (K₁ := LieRinehartAlgebra.Hom.comap Φ K₂) (K₂ := K₂) fun _ hk ↦ hk) := by
  refine ⟨?_, fun q₂ ↦ ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective
      (LieRinehartAlgebra.Hom.comap Φ K₂).toSubmodule q
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((Submodule.Quotient.mk_eq_zero K₂.toSubmodule).mp hq)
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective K₂.toSubmodule q₂
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨(LieRinehartAlgebra.Hom.comap Φ K₂).toSubmodule.mkQ x, rfl⟩
end NaturalityBasic

section NaturalityBott
variable {R A L₁ L₂ : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L₁] [LieAlgebra R L₁] [Module A L₁] [LieRingModule L₁ A]
  [LieRinehartRing A L₁] [LieRinehartAlgebra R A L₁]
  [LieRing L₂] [LieAlgebra R L₂] [Module A L₂] [LieRingModule L₂ A]
  [LieRinehartRing A L₂] [LieRinehartAlgebra R A L₂]
  {K₁ : LieRinehartSubalgebra A L₁} {K₂ : LieRinehartSubalgebra A L₂}
/-- Restrict a base-preserving Lie–Rinehart morphism `Φ` mapping `K₁` into `K₂` to `K₁ → K₂`. -/
def mapSubalgebra (Φ : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) (hK : ∀ k ∈ K₁, Φ k ∈ K₂) :
    K₁ →ₗ⁅AlgHom.id R A⁆ K₂ where
  toFun k := ⟨Φ k.val, hK k.val k.property⟩
  map_add' _ _ := Subtype.ext (Φ.map_add _ _)
  map_smul' _ _ := Subtype.ext (Φ.map_smul _ _)
  map_lie' := Subtype.ext (Φ.map_lie _ _)
  map_smul_apply' a k := Subtype.ext (Φ.map_smul_id a k.val)
  apply_lie' a k := Φ.apply_lie a k.val

@[simp, grind =] theorem coe_mapSubalgebra_apply (Φ : L₁ →ₗ⁅AlgHom.id R A⁆ L₂)
    (hK : ∀ k ∈ K₁, Φ k ∈ K₂) (k : K₁) : (mapSubalgebra Φ hK k : L₂) = Φ k := rfl

/-- **Naturality of Bott connections**: `mapQuotient Φ hK` intertwines `K₁.bottConnection R` and
`K₂.bottConnection R` along `mapSubalgebra Φ hK`. -/
theorem mapQuotient_bottConnection (Φ : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) (hK : ∀ k ∈ K₁, Φ k ∈ K₂)
    (k : K₁) (q : L₁ ⧸ K₁.toSubmodule) :
    mapQuotient Φ hK (K₁.bottConnection R k q) =
      K₂.bottConnection R (mapSubalgebra Φ hK k) (mapQuotient Φ hK q) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K₁.toSubmodule q
  change K₂.toSubmodule.mkQ (Φ ⁅(k : L₁), x⁆) = K₂.toSubmodule.mkQ ⁅Φ k.val, Φ x⁆; rw [Φ.map_lie]

/-- **Naturality square in the Atiyah Lie–Rinehart algebra**: when `mapQuotient Φ hK` is
bijective, the Bott Atiyah morphisms commute with `AtiyahDerivation.mapEquiv`. -/
theorem bottAtiyahHom_naturality_equiv (Φ : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) (hK : ∀ k ∈ K₁, Φ k ∈ K₂)
    (hb : Function.Bijective (mapQuotient Φ hK)) :
    (K₁.bottAtiyahHom R).comp
        (AtiyahDerivation.mapEquiv (R := R) (LinearEquiv.ofBijective (mapQuotient Φ hK) hb)).toHom =
      (mapSubalgebra Φ hK).comp (K₂.bottAtiyahHom R) := by
  set e := LinearEquiv.ofBijective (mapQuotient Φ hK) hb
  refine LieRinehartAlgebra.Hom.ext fun k ↦
    AtiyahDerivation.ext (fun v ↦ ?_) (fun a ↦ Φ.apply_lie a k.val)
  have hnat := mapQuotient_bottConnection Φ hK k (e.symm v)
  change e (K₁.bottConnection R k (e.symm v)) =
    K₂.bottConnection R (mapSubalgebra Φ hK k) (e (e.symm v)) at hnat
  rwa [e.apply_symm_apply] at hnat

/-- When `Φ` maps `K₁` surjectively onto `K₂`, `mapQuotient Φ hK` restricts to a Lie `R`-algebra
homomorphism `K₁.flatSections R →ₗ⁅R⁆ K₂.flatSections R`. -/
noncomputable def mapFlatSections (Φ : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) (hK : ∀ k ∈ K₁, Φ k ∈ K₂)
    (hsurj : Set.SurjOn Φ K₁ K₂) : K₁.flatSections R →ₗ⁅R⁆ K₂.flatSections R :=
  let hK' : ∀ k ∈ K₁.toLieSubalgebra R, Φ.toLieHom k ∈ K₂.toLieSubalgebra R := fun k hk ↦
    (Set.ext_iff.mp (K₂.coe_toLieSubalgebra R) _).mpr <|
      hK k ((Set.ext_iff.mp (K₁.coe_toLieSubalgebra R) k).mp hk)
  let hsurj' : Set.SurjOn Φ.toLieHom (K₁.toLieSubalgebra R) (K₂.toLieSubalgebra R) := by
    rwa [K₁.coe_toLieSubalgebra R, K₂.coe_toLieSubalgebra R]
  ((K₂.flatSectionsLieEquiv R).symm.toLieHom.comp
    (LieSubalgebra.mapFlatQuotient Φ.toLieHom hK'
      (fun _ hx ↦ LieSubalgebra.mem_normalizer_of_surjOn Φ.toLieHom hK' hsurj' hx))).comp
    (K₁.flatSectionsLieEquiv R).toLieHom

@[simp, grind =] theorem coe_mapFlatSections_apply (Φ : L₁ →ₗ⁅AlgHom.id R A⁆ L₂)
    (hK : ∀ k ∈ K₁, Φ k ∈ K₂) (hsurj : Set.SurjOn Φ K₁ K₂) (q : K₁.flatSections R) :
    (mapFlatSections Φ hK hsurj q : L₂ ⧸ K₂.toSubmodule) = mapQuotient Φ hK q.val := by
  rcases q with ⟨q₁, hq₁⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K₁.toSubmodule q₁; rfl
end NaturalityBott
end LieRinehartSubalgebra

/-! ### `[Nontrivial R]` non-vacuity and separation witnesses -/

namespace LieRinehartAlgebra
section BottWitnesses
attribute [local instance 100] LieRing.ofAssociativeRing
/-- Canonical Lie `R`-algebra equivalence `(⊥ : LieSubalgebra R L).flatQuotient ≃ₗ⁅R⁆ L`. -/
noncomputable def botFlatQuotientLieEquiv (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    (⊥ : LieSubalgebra R L).flatQuotient ≃ₗ⁅R⁆ L :=
  let liftBot : (⊥ : LieSubalgebra R L).bottQuotient →ₗ[R] L :=
    (⊥ : LieSubalgebra R L).toLieSubmodule.toSubmodule.liftQ LinearMap.id
      (fun _ hx ↦ LinearMap.mem_ker.mpr ((Submodule.mem_bot R).mp hx))
  { toLinearMap := liftBot.comp (⊥ : LieSubalgebra R L).flatQuotient.subtype
    invFun := fun x ↦ ⟨LieSubmodule.Quotient.mk x, by
      rw [LieSubalgebra.mk_mem_flatQuotient_iff, LieSubalgebra.mem_normalizer_iff']
      intro y hy; rw [(Submodule.mem_bot R).mp hy, zero_lie]; exact Submodule.zero_mem _⟩
    left_inv := fun ⟨q₁, _⟩ ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective
        (⊥ : LieSubalgebra R L).toLieSubmodule.toSubmodule q₁; rfl
    right_inv := fun _ ↦ rfl
    map_lie' := fun {u v} ↦ by
      rcases u with ⟨u₁, hu₁⟩; rcases v with ⟨v₁, hv₁⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective
        (⊥ : LieSubalgebra R L).toLieSubmodule.toSubmodule u₁
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective
        (⊥ : LieSubalgebra R L).toLieSubmodule.toSubmodule v₁
      have hlie := (⊥ : LieSubalgebra R L).lie_mk_eq_mk_lie
        ((⊥ : LieSubalgebra R L).mk_mem_flatQuotient_iff.mp hu₁)
        ((⊥ : LieSubalgebra R L).mk_mem_flatQuotient_iff.mp hv₁)
      change liftBot ((⁅(⟨LieSubmodule.Quotient.mk x, hu₁⟩ : (⊥ : LieSubalgebra R L).flatQuotient),
        ⟨LieSubmodule.Quotient.mk y, hv₁⟩⁆ : (⊥ : LieSubalgebra R L).flatQuotient) :
        (⊥ : LieSubalgebra R L).bottQuotient) = ⁅x, y⁆; rw [hlie]; rfl }

/-- Over any `[Nontrivial R]`, `AtiyahDerivation R (Polynomial R) (Polynomial R)` is nontrivial,
witnessed both by `d/dX` (nonzero symbol) and `id` (zero symbol). -/
theorem exists_atiyahDerivation_symbol_witnesses (R : Type*) [CommRing R] [Nontrivial R] :
    (∃ D : AtiyahDerivation R (Polynomial R) (Polynomial R), D ≠ 0 ∧ D.symbol ≠ 0) ∧
    (∃ D : AtiyahDerivation R (Polynomial R) (Polynomial R), D ≠ 0 ∧ D.symbol = 0) := by
  refine ⟨⟨⟨(Polynomial.derivative' (R := R)).toLinearMap, Polynomial.derivative', fun a b ↦ by
    change Polynomial.derivative (a * b) = a * Polynomial.derivative b + Polynomial.derivative a * b
    rw [Polynomial.derivative_mul, add_comm]⟩, ?_, ?_⟩,
    ⟨AtiyahDerivation.ofEndA (R := R) LinearMap.id, ?_, rfl⟩⟩
  · exact fun h ↦ one_ne_zero (α := Polynomial R) (by
      simpa [Polynomial.derivative_X] using congrArg (fun D ↦ D (Polynomial.X : Polynomial R)) h)
  · exact fun h ↦ one_ne_zero (α := Polynomial R) (by
      simpa [Polynomial.derivative_X] using
        congrArg (fun d : Derivation R (Polynomial R) (Polynomial R) ↦ d Polynomial.X) h)
  · exact fun h ↦ one_ne_zero (α := Polynomial R) (by
      simpa using congrArg (fun D ↦ D (1 : Polynomial R)) h)

/-- Over any `[Nontrivial R]`, for `L = Action (Polynomial R) (polynomialDerivativeAction R)`,
there exist a non-bottom Lie subalgebra `K` with a nonzero element in `K.flatQuotient`, and a
Lie subalgebra `K'` with an element outside `K'.flatQuotient`. -/
theorem exists_flatQuotient_witnesses (R : Type*) [CommRing R] [Nontrivial R] :
    (∃ (K : LieSubalgebra R (Action (Polynomial R) (polynomialDerivativeAction R)))
       (q : K.bottQuotient), K ≠ ⊥ ∧ q ≠ 0 ∧ q ∈ K.flatQuotient) ∧
    (∃ (K' : LieSubalgebra R (Action (Polynomial R) (polynomialDerivativeAction R)))
       (q' : K'.bottQuotient), q' ∉ K'.flatQuotient) := by
  let L := Action (Polynomial R) (polynomialDerivativeAction R)
  let e1 : L := Action.tmul 1 (1 : R); let eX : L := Action.tmul Polynomial.X (1 : R)
  have hbr : ⁅e1, eX⁆ = e1 := lie_polynomialDerivativeAction_one_X R
  have he1X : ⁅e1, (Polynomial.X : Polynomial R)⁆ = 1 := by
    change (1 : Polynomial R) * (1 : R) • Polynomial.derivative Polynomial.X = 1; simp
  have heXX : ⁅eX, (Polynomial.X : Polynomial R)⁆ = Polynomial.X := by
    change (Polynomial.X : Polynomial R) * (1 : R) • Polynomial.derivative Polynomial.X = _; simp
  let mkLine : L → LieSubalgebra R L := fun v ↦
    { toSubmodule := Submodule.span R {v}
      lie_mem' := fun ha hb ↦ by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
        obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hb
        rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]; exact Submodule.zero_mem _ }
  refine ⟨⟨mkLine e1, LieSubmodule.Quotient.mk eX, ?_, ?_, ?_⟩,
    ⟨mkLine eX, LieSubmodule.Quotient.mk e1, ?_⟩⟩
  · intro hbot
    have hsub : (mkLine e1).toSubmodule = ⊥ := congrArg LieSubalgebra.toSubmodule hbot
    have h0 : e1 = 0 :=
      (Submodule.mem_bot R).mp (hsub ▸ Submodule.subset_span (Set.mem_singleton e1))
    have hX : ⁅e1, (Polynomial.X : Polynomial R)⁆ = 0 := by rw [h0]; exact zero_lie _
    rw [he1X] at hX; exact one_ne_zero hX
  · intro h0
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
      ((LieSubmodule.Quotient.mk_eq_zero' (N := (mkLine e1).toLieSubmodule)).mp h0)
    have hX := congrArg (fun u : L ↦ ⁅u, (Polynomial.X : Polynomial R)⁆) hr
    rw [smul_lie, he1X, heXX, Algebra.smul_def, mul_one] at hX
    have hc := congrArg (fun p : Polynomial R ↦ p.coeff 1) hX; simp [Polynomial.coeff_X] at hc
  · rw [(mkLine e1).mk_mem_flatQuotient_iff, (mkLine e1).mem_normalizer_iff']
    intro y hy; obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_lie, hbr]; exact Submodule.mem_span_singleton.mpr ⟨r, rfl⟩
  · rw [(mkLine eX).mk_mem_flatQuotient_iff, (mkLine eX).mem_normalizer_iff']
    intro h
    have hmem : ⁅eX, e1⁆ ∈ mkLine eX := h eX (Submodule.subset_span (Set.mem_singleton eX))
    rw [← lie_skew eX e1, hbr] at hmem
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    have hX := congrArg (fun u : L ↦ ⁅u, (Polynomial.X : Polynomial R)⁆) hr
    rw [smul_lie, neg_lie, he1X, heXX, Algebra.smul_def] at hX
    have hc := congrArg (fun p : Polynomial R ↦ p.coeff 0) hX; simp [Polynomial.coeff_X] at hc
end BottWitnesses
end LieRinehartAlgebra
