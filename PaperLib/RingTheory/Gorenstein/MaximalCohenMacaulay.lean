module

public import PaperLib.RingTheory.Gorenstein.ColonDuality
public import PaperLib.RingTheory.Gorenstein.IwanagaGorenstein
public import TauCeti.Algebra.Homology.GorensteinProjective.IwanagaGorenstein
public import TauCeti.RingTheory.LocalRing.Module

import PaperLib.RingTheory.Gorenstein.Ischebeck
import TauCeti.RingTheory.Depth.WeaklyRegular

/-!
# Maximal Cohen–Macaulay Modules, Minimal Free Covers, and Auslander–Bridger–Buchweitz Theory

For a commutative local ring `(R, 𝔪)` (`[Small.{v} R]`) and `M : Type v`, this module defines
*maximal Cohen–Macaulay* modules (`Module.IsMaximalCohenMacaulay R M`) by finite generation and
`ringKrullDim R ≤ (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞)`, establishes closure rules,
minimal free covers (`IsLocalRing.IsMinimalFreeCover` bridged to `TauCeti.IsProjectiveCover` and
`TauCeti.IsSuperfluous`), canonical minimal first syzygies (`IsLocalRing.MinimalFirstSyzygy`), and
the **Auslander–Bridger–Buchweitz theorem** over commutative Iwanaga–Gorenstein local rings
connecting `Module.IsMaximalCohenMacaulay`, `Ext^{>0}(-, R)` vanishing,
`TauCeti.IsTotallyReflexive`, `TauCeti.IsGorensteinProjective`, `Module.IsReflexive`, and
`Module.Dual R M`, with `[Nontrivial]` witnesses over `ZMod 4` and `ℤ_{(2)}`.

## Main declarations

- `Module.IsMaximalCohenMacaulay`, `Module.isMaximalCohenMacaulay_iff`,
  `Module.isMaximalCohenMacaulay_iff_depth_eq_ringKrullDim`,
  `Module.IsMaximalCohenMacaulay.isCohenMacaulay`, `Module.isMaximalCohenMacaulay_self_iff`,
  `Module.isMaximalCohenMacaulay_iff_finite_of_isArtinianRing`.
- `LinearEquiv.isMaximalCohenMacaulay_iff`, `Module.isMaximalCohenMacaulay_prod_iff`,
  `Module.IsMaximalCohenMacaulay.of_leftInverse`, `Module.IsMaximalCohenMacaulay.of_shortExact_mid`,
  `Module.IsMaximalCohenMacaulay.of_shortExact_left_of_le_depth_add_one`,
  `IsLocalRing.IsMinimalFreeCover`, `IsLocalRing.MinimalFirstSyzygy`,
  `IsLocalRing.subsingleton_minimalFirstSyzygy_iff_free`,
  `Module.IsMaximalCohenMacaulay.minimalFirstSyzygy`.
- `Module.isMaximalCohenMacaulay_iff_ext_subsingleton`,
  `Module.isMaximalCohenMacaulay_iff_isTotallyReflexive`,
  `Module.isMaximalCohenMacaulay_iff_isGorensteinProjective`,
  `Module.auslander_bridger_buchweitz_tfae`, `Module.IsMaximalCohenMacaulay.isReflexive`,
  `Module.IsMaximalCohenMacaulay.dual`.
-/

@[expose] public section

section MaximalCohenMacaulayFoundations

universe u v w

open CategoryTheory Abelian IsLocalRing

namespace Module

variable (R : Type u) [CommRing R] [IsLocalRing R] [Small.{v} R]
  (M : Type v) [AddCommGroup M] [Module R M]

/-- An `R`-module `M` over a commutative local ring `R` is *maximal Cohen–Macaulay* if `M` is
finitely generated over `R` and `ringKrullDim R ≤ (IsLocalRing.depth (ModuleCat.of R M) :
WithBot ℕ∞)` (so `0` is maximal Cohen–Macaulay with `depth 0 = ⊤`). -/
def IsMaximalCohenMacaulay : Prop :=
  Module.Finite R M ∧ ringKrullDim R ≤ (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞)

variable {R M}

/-- Definitional characterization of `Module.IsMaximalCohenMacaulay R M`. -/
@[grind =] theorem isMaximalCohenMacaulay_iff :
    IsMaximalCohenMacaulay R M ↔ Module.Finite R M ∧
      ringKrullDim R ≤ (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) := Iff.rfl

/-- Every maximal Cohen–Macaulay `R`-module is finitely generated over `R`. -/
theorem IsMaximalCohenMacaulay.finite (h : IsMaximalCohenMacaulay R M) : Module.Finite R M := h.1

/-- Every maximal Cohen–Macaulay `R`-module satisfies `ringKrullDim R ≤ depth M`. -/
theorem IsMaximalCohenMacaulay.ringKrullDim_le_depth (h : IsMaximalCohenMacaulay R M) :
    ringKrullDim R ≤ (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) := h.2

/-- Every subsingleton (zero) module over a commutative local ring is maximal Cohen–Macaulay. -/
theorem isMaximalCohenMacaulay_of_subsingleton [Subsingleton M] : IsMaximalCohenMacaulay R M :=
  ⟨inferInstance, by rw [IsLocalRing.depth_eq_top_of_subsingleton]; exact le_top⟩

section Noetherian

variable [IsNoetherianRing R]

private lemma depth_le_ringKrullDim_of_nontrivial [Module.Finite R M] [Nontrivial M] :
    (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) ≤ ringKrullDim R :=
  IsLocalRing.depth_le_supportDim.trans (Module.supportDim_le_ringKrullDim R M)

/-- Over a Noetherian local ring `R`, `M` is maximal Cohen–Macaulay iff `M` is finitely generated
and either `Subsingleton M` or `IsLocalRing.depth M = ringKrullDim R`. -/
theorem isMaximalCohenMacaulay_iff_subsingleton_or_depth_eq :
    IsMaximalCohenMacaulay R M ↔ Module.Finite R M ∧ (Subsingleton M ∨
      (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) = ringKrullDim R) := by
  refine ⟨fun ⟨hfin, hle⟩ ↦ ⟨hfin, or_iff_not_imp_left.mpr fun hsub ↦ ?_⟩,
    fun ⟨hfin, hor⟩ ↦ ⟨hfin, hor.elim (fun _ ↦ isMaximalCohenMacaulay_of_subsingleton.2) ge_of_eq⟩⟩
  have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hsub
  exact le_antisymm depth_le_ringKrullDim_of_nontrivial hle

/-- Over a Noetherian local ring `R`, a nontrivial finite module `M` is maximal Cohen–Macaulay iff
`IsLocalRing.depth M = ringKrullDim R`. -/
theorem isMaximalCohenMacaulay_iff_depth_eq_ringKrullDim [Module.Finite R M] [Nontrivial M] :
    IsMaximalCohenMacaulay R M ↔
      (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) = ringKrullDim R :=
  ⟨fun h ↦ le_antisymm depth_le_ringKrullDim_of_nontrivial h.2, fun h ↦ ⟨inferInstance, h.ge⟩⟩

/-- Every nontrivial maximal Cohen–Macaulay module over a Noetherian local ring `R` has
`IsLocalRing.depth M = ringKrullDim R`. -/
theorem IsMaximalCohenMacaulay.depth_eq_ringKrullDim [Nontrivial M]
    (h : IsMaximalCohenMacaulay R M) :
    (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) = ringKrullDim R :=
  have := h.finite; isMaximalCohenMacaulay_iff_depth_eq_ringKrullDim.mp h

/-- Every nontrivial maximal Cohen–Macaulay module over a Noetherian local ring `R` has
`Module.supportDim R M = ringKrullDim R`. -/
theorem IsMaximalCohenMacaulay.supportDim_eq_ringKrullDim [Nontrivial M]
    (h : IsMaximalCohenMacaulay R M) : Module.supportDim R M = ringKrullDim R :=
  have := h.finite
  le_antisymm (Module.supportDim_le_ringKrullDim R M) (h.2.trans IsLocalRing.depth_le_supportDim)

/-- Every maximal Cohen–Macaulay module over a Noetherian local ring `R` is Cohen–Macaulay. -/
theorem IsMaximalCohenMacaulay.isCohenMacaulay (h : IsMaximalCohenMacaulay R M) :
    Module.IsCohenMacaulay R M := by
  cases subsingleton_or_nontrivial M
  · exact Module.isCohenMacaulay_of_subsingleton
  · exact Module.isCohenMacaulay_iff_depth_eq.mpr
      (h.depth_eq_ringKrullDim.trans h.supportDim_eq_ringKrullDim.symm)

/-- Over a Noetherian local ring `R`, a nontrivial finite module `M` is maximal Cohen–Macaulay iff
`Module.IsCohenMacaulay R M` and `Module.supportDim R M = ringKrullDim R`. -/
theorem isMaximalCohenMacaulay_iff_isCohenMacaulay_and_supportDim_eq
    [Module.Finite R M] [Nontrivial M] :
    IsMaximalCohenMacaulay R M ↔
      Module.IsCohenMacaulay R M ∧ Module.supportDim R M = ringKrullDim R := by
  rw [isMaximalCohenMacaulay_iff_depth_eq_ringKrullDim, Module.isCohenMacaulay_iff_depth_eq]
  exact ⟨fun h ↦
      have hsupp : Module.supportDim R M = ringKrullDim R :=
        le_antisymm (Module.supportDim_le_ringKrullDim R M)
          (h.ge.trans IsLocalRing.depth_le_supportDim)
      ⟨h.trans hsupp.symm, hsupp⟩,
    fun ⟨hcm, hsupp⟩ ↦ hcm.trans hsupp⟩

end Noetherian

/-- Over an Artinian local ring `R`, `M` is maximal Cohen–Macaulay iff `Module.Finite R M`. -/
theorem isMaximalCohenMacaulay_iff_finite_of_isArtinianRing [IsArtinianRing R] :
    IsMaximalCohenMacaulay R M ↔ Module.Finite R M :=
  ⟨And.left, fun hfin ↦ ⟨hfin, (Order.KrullDimLE.krullDim_le : ringKrullDim R ≤ (0 : ℕ)).trans
    (WithBot.coe_le_coe.mpr zero_le)⟩⟩

end Module

/-- Over a Noetherian local ring `R`, `R` is maximal Cohen–Macaulay over itself iff
`Module.IsCohenMacaulay R R`. -/
theorem Module.isMaximalCohenMacaulay_self_iff {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] : Module.IsMaximalCohenMacaulay R R ↔ Module.IsCohenMacaulay R R := by
  rw [Module.isMaximalCohenMacaulay_iff_depth_eq_ringKrullDim, Module.isCohenMacaulay_iff_depth_eq,
    Module.supportDim_self_eq_ringKrullDim]

/-- Over a Cohen–Macaulay local ring `R`, the regular module `R` is maximal Cohen–Macaulay. -/
theorem TauCeti.Ring.IsCohenMacaulay.isMaximalCohenMacaulay_self
    (R : Type u) [CommRing R] [IsLocalRing R] [TauCeti.Ring.IsCohenMacaulay R] :
    Module.IsMaximalCohenMacaulay R R :=
  Module.isMaximalCohenMacaulay_self_iff.mpr
    (TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp inferInstance)

/-- Over a commutative Iwanaga–Gorenstein local ring `R`, `R` is maximal Cohen–Macaulay. -/
theorem TauCeti.IsIwanagaGorenstein.isMaximalCohenMacaulay_self
    (R : Type u) [CommRing R] [IsLocalRing R] [TauCeti.IsIwanagaGorenstein R] :
    Module.IsMaximalCohenMacaulay R R :=
  have := TauCeti.IsIwanagaGorenstein.isCohenMacaulayModule_self (R := R)
  have := TauCeti.IsIwanagaGorenstein.isNoetherianRing (A := R)
  Module.isMaximalCohenMacaulay_self_iff.mpr ‹_›

/-- Maximal Cohen–Macaulayness is invariant under `R`-linear equivalence across universes. -/
theorem LinearEquiv.isMaximalCohenMacaulay_iff {R : Type u} [CommRing R] [IsLocalRing R]
    [Small.{v} R] [Small.{w} R] {M : Type v} [AddCommGroup M] [Module R M]
    {N : Type w} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    Module.IsMaximalCohenMacaulay R M ↔ Module.IsMaximalCohenMacaulay R N :=
  ⟨fun ⟨_, hle⟩ ↦ ⟨Module.Finite.equiv e, by rwa [← IsLocalRing.depth_eq_of_linearEquiv e]⟩,
    fun ⟨_, hle⟩ ↦ ⟨Module.Finite.equiv e.symm, by rwa [IsLocalRing.depth_eq_of_linearEquiv e]⟩⟩

namespace Module

variable {R : Type u} [CommRing R] [IsLocalRing R] [Small.{v} R]
  {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Over a commutative local ring `R`, `M × N` is maximal Cohen–Macaulay iff both `M` and `N` are.
-/
@[grind =] theorem isMaximalCohenMacaulay_prod_iff :
    IsMaximalCohenMacaulay R (M × N) ↔ IsMaximalCohenMacaulay R M ∧ IsMaximalCohenMacaulay R N := by
  refine ⟨fun ⟨_, hle⟩ ↦ ?_, fun ⟨⟨_, hM⟩, ⟨_, hN⟩⟩ ↦ ⟨inferInstance, ?_⟩⟩
  · rw [IsLocalRing.depth_prod, WithBot.coe_min, le_min_iff] at hle
    exact ⟨⟨Module.Finite.of_surjective (LinearMap.fst R M N) LinearMap.fst_surjective, hle.1⟩,
      ⟨Module.Finite.of_surjective (LinearMap.snd R M N) LinearMap.snd_surjective, hle.2⟩⟩
  · rw [IsLocalRing.depth_prod, WithBot.coe_min, le_min_iff]; exact ⟨hM, hN⟩

/-- Binary product of maximal Cohen–Macaulay modules is maximal Cohen–Macaulay. -/
theorem IsMaximalCohenMacaulay.prod (hM : IsMaximalCohenMacaulay R M)
    (hN : IsMaximalCohenMacaulay R N) : IsMaximalCohenMacaulay R (M × N) :=
  isMaximalCohenMacaulay_prod_iff.mpr ⟨hM, hN⟩

private lemma depth_le_of_leftInverse {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (hfg : Function.LeftInverse g f) :
    IsLocalRing.depth (ModuleCat.of R N) ≤ IsLocalRing.depth (ModuleCat.of R M) := by
  let K := ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))
  change K.depth (ModuleCat.of R N) ≤ K.depth (ModuleCat.of R M)
  rw [ModuleCat.depth, ModuleCat.depth]
  refine sSup_le_sSup fun n hn i hi ↦ subsingleton_of_forall_eq 0 fun x ↦ ?_
  have h0 : x.comp (Ext.mk₀ (ModuleCat.ofHom f)) (add_zero i) = 0 := (hn i hi).elim _ _
  have h1 := congrArg (fun y : Ext K (ModuleCat.of R N) i ↦
    y.comp (Ext.mk₀ (ModuleCat.ofHom g)) (add_zero i)) h0
  have hcomp : ModuleCat.ofHom f ≫ ModuleCat.ofHom g = 𝟙 (ModuleCat.of R M) :=
    ModuleCat.hom_ext (LinearMap.ext hfg)
  simpa [Ext.comp_assoc _ _ _ (add_zero i) (zero_add 0) (add_zero i),
    Ext.mk₀_comp_mk₀, hcomp, Ext.comp_mk₀_id] using h1

/-- Any `R`-linear retract of a maximal Cohen–Macaulay module is maximal Cohen–Macaulay. -/
theorem IsMaximalCohenMacaulay.of_leftInverse {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (hfg : Function.LeftInverse g f) (hN : IsMaximalCohenMacaulay R N) :
    IsMaximalCohenMacaulay R M :=
  have := hN.finite
  ⟨Module.Finite.of_surjective g hfg.surjective,
    hN.2.trans (WithBot.coe_le_coe.mpr (depth_le_of_leftInverse hfg))⟩

/-- Extension closure of maximal Cohen–Macaulay modules along `0 → M' → M → M'' → 0`. -/
theorem IsMaximalCohenMacaulay.of_shortExact_mid
    {M' M'' : Type v} [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
    {f : M' →ₗ[R] M} {g : M →ₗ[R] M''}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (h₁ : IsMaximalCohenMacaulay R M') (h₃ : IsMaximalCohenMacaulay R M'') :
    IsMaximalCohenMacaulay R M := by
  have := h₁.finite; have := h₃.finite
  have : Module.Finite R (LinearMap.ker g) :=
    (Module.Finite.of_surjective f.rangeRestrict f.surjective_rangeRestrict).equiv
      (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp hfg).symm)
  have : Module.Finite R (M ⧸ LinearMap.ker g) :=
    Module.Finite.equiv (LinearMap.quotKerEquivOfSurjective g hg).symm
  exact ⟨Module.Finite.of_submodule_quotient (LinearMap.ker g),
    (le_min h₁.2 h₃.2).trans (WithBot.coe_min (IsLocalRing.depth (ModuleCat.of R M'))
      (IsLocalRing.depth (ModuleCat.of R M'')) ▸
        WithBot.coe_le_coe.mpr (IsLocalRing.depth_min_fst_trd_le_snd_of_exact f g hfg hf hg))⟩

/-- Over a Noetherian local ring `R`, along `0 → M' → M → M'' → 0` with `M` maximal Cohen–Macaulay
and `ringKrullDim R ≤ depth M'' + 1`, the kernel `M'` is maximal Cohen–Macaulay. -/
theorem IsMaximalCohenMacaulay.of_shortExact_left_of_le_depth_add_one [IsNoetherianRing R]
    {M' M'' : Type v} [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
    {f : M' →ₗ[R] M} {g : M →ₗ[R] M''}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (h₂ : IsMaximalCohenMacaulay R M)
    (h₃ : ringKrullDim R ≤ ((IsLocalRing.depth (ModuleCat.of R M'') + 1 : ℕ∞) : WithBot ℕ∞)) :
    IsMaximalCohenMacaulay R M' := by
  have := h₂.finite
  refine ⟨Module.Finite.equiv (LinearEquiv.ofInjective f hf).symm,
    (le_min h₂.2 h₃).trans (WithBot.coe_min (IsLocalRing.depth (ModuleCat.of R M))
      (IsLocalRing.depth (ModuleCat.of R M'') + 1) ▸ ?_)⟩
  exact WithBot.coe_le_coe.mpr (IsLocalRing.depth_min_snd_trd_add_one_le_fst_of_exact f g hfg hf hg)

/-- Over a Noetherian local ring `R`, maximal Cohen–Macaulay modules are closed under kernels of
short exact sequences `0 → M' → M → M'' → 0`. -/
theorem IsMaximalCohenMacaulay.of_shortExact_left [IsNoetherianRing R]
    {M' M'' : Type v} [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
    {f : M' →ₗ[R] M} {g : M →ₗ[R] M''}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (h₂ : IsMaximalCohenMacaulay R M) (h₃ : IsMaximalCohenMacaulay R M'') :
    IsMaximalCohenMacaulay R M' :=
  h₂.of_shortExact_left_of_le_depth_add_one hf hg hfg
    (h₃.2.trans (WithBot.coe_le_coe.mpr le_self_add))

end Module

section FreeAndProjective

variable (R : Type u) [CommRing R] [IsLocalRing R] [Small.{v} R]

/-- Over a commutative local ring `R` with `Module.IsCohenMacaulay R R`, every finite free
`R`-module `F` is maximal Cohen–Macaulay. -/
theorem Module.isMaximalCohenMacaulay_of_free (hR : Module.IsCohenMacaulay R R)
    (F : Type v) [AddCommGroup F] [Module R F] [Module.Finite R F] [Module.Free R F] :
    Module.IsMaximalCohenMacaulay R F := by
  refine ⟨inferInstance, ?_⟩
  cases subsingleton_or_nontrivial F
  · rw [IsLocalRing.depth_eq_top_of_subsingleton]; exact le_top
  · rw [IsLocalRing.depth_eq_depth_self_of_free F, hR.depth_eq,
      Module.supportDim_self_eq_ringKrullDim]

/-- Over a commutative local ring `R` with `Module.IsCohenMacaulay R R`, every finite projective
`R`-module `P` is maximal Cohen–Macaulay. -/
theorem Module.isMaximalCohenMacaulay_of_projective (hR : Module.IsCohenMacaulay R R)
    (P : Type v) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P] :
    Module.IsMaximalCohenMacaulay R P :=
  have : Module.Free R P := Module.free_of_flat_of_isLocalRing
  Module.isMaximalCohenMacaulay_of_free R hR P

end FreeAndProjective

end MaximalCohenMacaulayFoundations

section MinimalFreeCoversAndSyzygies

universe u v w

open IsLocalRing TensorProduct

section SuperfluousNakayama

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- Over a commutative local ring `(R, 𝔪)`, every submodule `N ≤ 𝔪 • ⊤` of a finitely
generated `R`-module `F` is superfluous (`TauCeti.IsSuperfluous N`) by Nakayama's lemma. -/
theorem TauCeti.isSuperfluous_of_le_maximalIdeal_smul_top {F : Type v} [AddCommGroup F]
    [Module R F] [Module.Finite R F] {N : Submodule R F} (hN : N ≤ maximalIdeal R • ⊤) :
    TauCeti.IsSuperfluous N :=
  TauCeti.isSuperfluous_of_le_jacobson
    (hN.trans (ringJacobson_eq_maximalIdeal R ▸ Ring.jacobson_smul_top_le R F))

/-- Over a commutative local ring `(R, 𝔪)`, every superfluous submodule `N` of an arbitrary
`R`-module `F` satisfies `N ≤ 𝔪 • ⊤`. -/
theorem TauCeti.IsSuperfluous.le_maximalIdeal_smul_top {F : Type v} [AddCommGroup F]
    [Module R F] {N : Submodule R F} (hN : TauCeti.IsSuperfluous N) :
    N ≤ maximalIdeal R • ⊤ := by
  let k := R ⧸ maximalIdeal R
  let _ : Field k := Ideal.Quotient.field (maximalIdeal R)
  let e := (TensorProduct.quotTensorEquivQuotSMul F (maximalIdeal R)).symm
  let g : F →ₗ[R] (k ⊗[R] F) := e.toLinearMap.comp (maximalIdeal R • (⊤ : Submodule R F)).mkQ
  have hker : LinearMap.ker g = maximalIdeal R • ⊤ := by
    rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]
  rw [← hker, LinearMap.le_ker_iff_map]
  let oiso := Submodule.orderIsoOfAlgebraMapSurjective
    (M := k ⊗[R] F) (Ideal.Quotient.mk_surjective (I := maximalIdeal R))
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (oiso.symm (N.map g))
  have hCompl : IsCompl (N.map g) (oiso W) := by
    rw [← oiso.apply_symm_apply (N.map g)]
    exact ⟨disjoint_iff.mpr ((oiso.map_inf _ _).symm.trans
        ((congrArg oiso hW.inf_eq_bot).trans oiso.map_bot)),
      codisjoint_iff.mpr ((oiso.map_sup _ _).symm.trans
        ((congrArg oiso hW.sup_eq_top).trans oiso.map_top))⟩
  exact (hN.map g).eq_bot_of_isCompl hCompl

/-- Over a commutative local ring `(R, 𝔪)`, a submodule `N` of a finitely generated `R`-module `F`
is superfluous (`TauCeti.IsSuperfluous N`) if and only if `N ≤ 𝔪 • ⊤`. -/
theorem TauCeti.isSuperfluous_iff_le_maximalIdeal_smul_top {F : Type v} [AddCommGroup F]
    [Module R F] [Module.Finite R F] (N : Submodule R F) :
    TauCeti.IsSuperfluous N ↔ N ≤ maximalIdeal R • ⊤ :=
  ⟨TauCeti.IsSuperfluous.le_maximalIdeal_smul_top,
    TauCeti.isSuperfluous_of_le_maximalIdeal_smul_top⟩

end SuperfluousNakayama

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- An `R`-linear map `π : F →ₗ[R] M` over a local ring `(R, 𝔪)` is a *minimal free cover* of `M`
if `F` is finite free over `R`, `π` is surjective, and `LinearMap.ker π ≤ 𝔪 • ⊤`. -/
def IsMinimalFreeCover {F : Type w} [AddCommGroup F] [Module R F] (π : F →ₗ[R] M) : Prop :=
  Module.Finite R F ∧ Module.Free R F ∧ Function.Surjective π ∧ LinearMap.ker π ≤ maximalIdeal R • ⊤

/-- Definitional characterization of `IsLocalRing.IsMinimalFreeCover`. -/
@[grind =]
theorem isMinimalFreeCover_iff {F : Type w} [AddCommGroup F] [Module R F] (π : F →ₗ[R] M) :
    IsMinimalFreeCover π ↔ Module.Finite R F ∧ Module.Free R F ∧ Function.Surjective π ∧
      LinearMap.ker π ≤ maximalIdeal R • ⊤ := Iff.rfl

/-- The source `F` of a minimal free cover is finitely generated over `R`. -/
theorem IsMinimalFreeCover.finite {F : Type w} [AddCommGroup F] [Module R F]
    {π : F →ₗ[R] M} (hπ : IsMinimalFreeCover π) : Module.Finite R F := hπ.1

/-- The source `F` of a minimal free cover is free over `R`. -/
theorem IsMinimalFreeCover.free {F : Type w} [AddCommGroup F] [Module R F]
    {π : F →ₗ[R] M} (hπ : IsMinimalFreeCover π) : Module.Free R F := hπ.2.1

/-- Every minimal free cover is surjective. -/
theorem IsMinimalFreeCover.surjective {F : Type w} [AddCommGroup F] [Module R F]
    {π : F →ₗ[R] M} (hπ : IsMinimalFreeCover π) : Function.Surjective π := hπ.2.2.1

/-- The kernel of a minimal free cover lies inside `maximalIdeal R • ⊤`. -/
theorem IsMinimalFreeCover.ker_le {F : Type w} [AddCommGroup F] [Module R F]
    {π : F →ₗ[R] M} (hπ : IsMinimalFreeCover π) : LinearMap.ker π ≤ maximalIdeal R • ⊤ := hπ.2.2.2

/-- `π : F →ₗ[R] M` is a minimal free cover iff `F` is finite free and `TauCeti.IsProjectiveCover π`
holds. -/
theorem isMinimalFreeCover_iff_isProjectiveCover {F : Type w} [AddCommGroup F] [Module R F]
    (π : F →ₗ[R] M) :
    IsMinimalFreeCover π ↔ Module.Finite R F ∧ Module.Free R F ∧ TauCeti.IsProjectiveCover π :=
  ⟨fun hπ ↦
    have := hπ.finite; have := hπ.free
    ⟨hπ.finite, hπ.free, inferInstance, hπ.surjective,
      TauCeti.isSuperfluous_of_le_maximalIdeal_smul_top hπ.ker_le⟩,
   fun ⟨hfin, hfree, hcov⟩ ↦
    ⟨hfin, hfree, hcov.surjective, hcov.isSuperfluous_ker.le_maximalIdeal_smul_top⟩⟩

/-- Every minimal free cover is a projective cover (`TauCeti.IsProjectiveCover`). -/
theorem IsMinimalFreeCover.isProjectiveCover {F : Type w} [AddCommGroup F] [Module R F]
    {π : F →ₗ[R] M} (hπ : IsMinimalFreeCover π) : TauCeti.IsProjectiveCover π :=
  ((isMinimalFreeCover_iff_isProjectiveCover π).mp hπ).2.2

variable (R M) in
/-- Canonical minimal free cover `(Fin (finrank_k (k ⊗_R M)) → R) →ₗ[R] M` of a finite module `M`,
chosen via `TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul`. -/
noncomputable def minimalFreeCoverProj [Module.Finite R M] :
    (Fin (Module.finrank (ResidueField R) (ResidueField R ⊗[R] M)) → R) →ₗ[R] M :=
  Classical.choose (TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul R M)

variable (R M) in
/-- The canonical map `IsLocalRing.minimalFreeCoverProj R M` is a minimal free cover of `M`. -/
theorem isMinimalFreeCover_minimalFreeCoverProj [Module.Finite R M] :
    IsMinimalFreeCover (minimalFreeCoverProj R M) :=
  let h := Classical.choose_spec
    (TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul R M)
  ⟨inferInstance, inferInstance, h.1, h.2⟩

variable (R M) in
/-- Surjectivity of the canonical minimal free cover `IsLocalRing.minimalFreeCoverProj R M`. -/
theorem surjective_minimalFreeCoverProj [Module.Finite R M] :
    Function.Surjective (minimalFreeCoverProj R M) :=
  (isMinimalFreeCover_minimalFreeCoverProj R M).surjective

variable (R M) in
/-- The canonical *minimal first syzygy* `Ω¹_R(M) := ker(minimalFreeCoverProj R M)`. -/
abbrev MinimalFirstSyzygy [Module.Finite R M] : Type u :=
  ↥(LinearMap.ker (minimalFreeCoverProj R M))

section CoverEquiv

variable {F₁ F₂ : Type*} [AddCommGroup F₁] [Module R F₁] [AddCommGroup F₂] [Module R F₂]
  {π₁ : F₁ →ₗ[R] M} {π₂ : F₂ →ₗ[R] M}

/-- Chosen `R`-linear equivalence `e : F₁ ≃ₗ[R] F₂` between two minimal free covers of `M`. -/
noncomputable def IsMinimalFreeCover.coverLinearEquiv
    (h₁ : IsMinimalFreeCover π₁) (h₂ : IsMinimalFreeCover π₂) : F₁ ≃ₗ[R] F₂ :=
  Classical.choose (h₁.isProjectiveCover.exists_linearEquiv h₂.isProjectiveCover)

/-- Commutativity of `h₁.coverLinearEquiv h₂` with the cover maps `π₁` and `π₂`. -/
@[simp, grind =] theorem IsMinimalFreeCover.coverLinearEquiv_comp
    (h₁ : IsMinimalFreeCover π₁) (h₂ : IsMinimalFreeCover π₂) :
    π₂.comp (h₁.coverLinearEquiv h₂).toLinearMap = π₁ :=
  Classical.choose_spec (h₁.isProjectiveCover.exists_linearEquiv h₂.isProjectiveCover)

/-- Pointwise compatibility `π₂ (h₁.coverLinearEquiv h₂ x) = π₁ x`. -/
@[simp, grind =] theorem IsMinimalFreeCover.apply_coverLinearEquiv
    (h₁ : IsMinimalFreeCover π₁) (h₂ : IsMinimalFreeCover π₂) (x : F₁) :
    π₂ (h₁.coverLinearEquiv h₂ x) = π₁ x :=
  LinearMap.congr_fun (h₁.coverLinearEquiv_comp h₂) x

/-- Pointwise compatibility `π₁ ((h₁.coverLinearEquiv h₂).symm y) = π₂ y`. -/
@[simp, grind =] theorem IsMinimalFreeCover.apply_coverLinearEquiv_symm
    (h₁ : IsMinimalFreeCover π₁) (h₂ : IsMinimalFreeCover π₂) (y : F₂) :
    π₁ ((h₁.coverLinearEquiv h₂).symm y) = π₂ y := by
  simpa using (h₁.apply_coverLinearEquiv h₂ ((h₁.coverLinearEquiv h₂).symm y)).symm

/-- Uniqueness of minimal free covers up to `R`-linear equivalence commuting with the covers. -/
theorem exists_linearEquiv_of_isMinimalFreeCover
    (h₁ : IsMinimalFreeCover π₁) (h₂ : IsMinimalFreeCover π₂) :
    ∃ e : F₁ ≃ₗ[R] F₂, π₂.comp e.toLinearMap = π₁ :=
  ⟨h₁.coverLinearEquiv h₂, h₁.coverLinearEquiv_comp h₂⟩

/-- `coverLinearEquiv` carries `ker π₁` onto `ker π₂`. -/
theorem IsMinimalFreeCover.map_coverLinearEquiv_ker
    (h₁ : IsMinimalFreeCover π₁) (h₂ : IsMinimalFreeCover π₂) :
    Submodule.map (h₁.coverLinearEquiv h₂ : F₁ →ₗ[R] F₂) (LinearMap.ker π₁) = LinearMap.ker π₂ := by
  ext y; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_toLinearMap]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (h₁.apply_coverLinearEquiv h₂ x).trans hx,
    fun hy ↦ ⟨(h₁.coverLinearEquiv h₂).symm y, (h₁.apply_coverLinearEquiv_symm h₂ y).trans hy,
      (h₁.coverLinearEquiv h₂).apply_symm_apply y⟩⟩

/-- Induced `R`-linear equivalence `ker π₁ ≃ₗ[R] ker π₂` between kernels of minimal free covers. -/
noncomputable def IsMinimalFreeCover.kerLinearEquiv
    (h₁ : IsMinimalFreeCover π₁) (h₂ : IsMinimalFreeCover π₂) :
    ↥(LinearMap.ker π₁) ≃ₗ[R] ↥(LinearMap.ker π₂) :=
  (h₁.coverLinearEquiv h₂).ofSubmodules (LinearMap.ker π₁) (LinearMap.ker π₂)
    (h₁.map_coverLinearEquiv_ker h₂)

/-- Coercion to `F₂` of `h₁.kerLinearEquiv h₂ x` equals `h₁.coverLinearEquiv h₂ x`. -/
@[simp, grind =] theorem IsMinimalFreeCover.coe_kerLinearEquiv_apply
    (h₁ : IsMinimalFreeCover π₁) (h₂ : IsMinimalFreeCover π₂) (x : ↥(LinearMap.ker π₁)) :
    ((h₁.kerLinearEquiv h₂ x : ↥(LinearMap.ker π₂)) : F₂) = h₁.coverLinearEquiv h₂ x :=
  LinearEquiv.ofSubmodules_apply _ _ x

/-- Coercion to `F₁` of `(h₁.kerLinearEquiv h₂).symm y` equals `(h₁.coverLinearEquiv h₂).symm y`.
-/
@[simp, grind =] theorem IsMinimalFreeCover.coe_kerLinearEquiv_symm_apply
    (h₁ : IsMinimalFreeCover π₁) (h₂ : IsMinimalFreeCover π₂) (y : ↥(LinearMap.ker π₂)) :
    (((h₁.kerLinearEquiv h₂).symm y : ↥(LinearMap.ker π₁)) : F₁) =
      (h₁.coverLinearEquiv h₂).symm y :=
  LinearEquiv.ofSubmodules_symm_apply _ _ y

end CoverEquiv

section MinimalSyzygyEquiv

variable {F : Type w} [AddCommGroup F] [Module R F] [Module.Finite R M] {π : F →ₗ[R] M}

/-- Canonical `R`-linear equivalence `ker π ≃ₗ[R] MinimalFirstSyzygy R M` for any minimal free
cover `π : F →ₗ[R] M` of a finite module `M`. -/
noncomputable def IsMinimalFreeCover.kerLinearEquivMinimalFirstSyzygy
    (hπ : IsMinimalFreeCover π) : ↥(LinearMap.ker π) ≃ₗ[R] MinimalFirstSyzygy R M :=
  hπ.kerLinearEquiv (isMinimalFreeCover_minimalFreeCoverProj R M)

/-- Coercion to the canonical free cover domain of `hπ.kerLinearEquivMinimalFirstSyzygy x`. -/
@[simp, grind =] theorem IsMinimalFreeCover.coe_kerLinearEquivMinimalFirstSyzygy_apply
    (hπ : IsMinimalFreeCover π) (x : ↥(LinearMap.ker π)) :
    ((hπ.kerLinearEquivMinimalFirstSyzygy x : MinimalFirstSyzygy R M) :
      Fin (Module.finrank (ResidueField R) (ResidueField R ⊗[R] M)) → R) =
      hπ.coverLinearEquiv (isMinimalFreeCover_minimalFreeCoverProj R M) x :=
  hπ.coe_kerLinearEquiv_apply (isMinimalFreeCover_minimalFreeCoverProj R M) x

/-- Coercion to `F` of `hπ.kerLinearEquivMinimalFirstSyzygy.symm y`. -/
@[simp, grind =] theorem IsMinimalFreeCover.coe_kerLinearEquivMinimalFirstSyzygy_symm_apply
    (hπ : IsMinimalFreeCover π) (y : MinimalFirstSyzygy R M) :
    ((hπ.kerLinearEquivMinimalFirstSyzygy.symm y : ↥(LinearMap.ker π)) : F) =
      (hπ.coverLinearEquiv (isMinimalFreeCover_minimalFreeCoverProj R M)).symm y :=
  hπ.coe_kerLinearEquiv_symm_apply (isMinimalFreeCover_minimalFreeCoverProj R M) y

end MinimalSyzygyEquiv

variable (R M) in
/-- Over a commutative local ring `R`, `MinimalFirstSyzygy R M` is subsingleton (`0`) if and only if
`M` is free over `R`. -/
theorem subsingleton_minimalFirstSyzygy_iff_free [Module.Finite R M] :
    Subsingleton (MinimalFirstSyzygy R M) ↔ Module.Free R M := by
  refine ⟨fun hsub ↦ ?_, fun _ ↦ ?_⟩
  · have hinj : Function.Injective (minimalFreeCoverProj R M) :=
      LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx ↦
        congrArg Subtype.val (@Subsingleton.elim (MinimalFirstSyzygy R M) hsub ⟨x, hx⟩ 0))
    exact Module.Free.of_equiv
      (LinearEquiv.ofBijective _ ⟨hinj, surjective_minimalFreeCoverProj R M⟩)
  · have hid : IsMinimalFreeCover (LinearMap.id : M →ₗ[R] M) :=
      ⟨inferInstance, inferInstance, Function.surjective_id, by simp⟩
    have : Subsingleton ↥(LinearMap.ker (LinearMap.id : M →ₗ[R] M)) := by
      rw [LinearMap.ker_id]; infer_instance
    exact hid.kerLinearEquivMinimalFirstSyzygy.symm.toEquiv.subsingleton

end IsLocalRing

end MinimalFreeCoversAndSyzygies

section MinimalFreeCoverSyzygyMCM

universe u v

open TensorProduct

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]

/-- Over a Noetherian local ring `R` with `Module.IsCohenMacaulay R R`, if
`ringKrullDim R ≤ IsLocalRing.depth M + 1`, then the kernel of any minimal free cover
`π : F →ₗ[R] M` is maximal Cohen–Macaulay. -/
theorem IsMinimalFreeCover.isMaximalCohenMacaulay_ker_of_le_depth_add_one
    (hR : Module.IsCohenMacaulay R R) {F M : Type v} [AddCommGroup F] [Module R F]
    [AddCommGroup M] [Module R M] {π : F →ₗ[R] M} (hπ : IsMinimalFreeCover π)
    (hM : ringKrullDim R ≤ ((IsLocalRing.depth (ModuleCat.of R M) + 1 : ℕ∞) : WithBot ℕ∞)) :
    Module.IsMaximalCohenMacaulay R ↥(LinearMap.ker π) := by
  have := hπ.finite; have := hπ.free
  exact (Module.isMaximalCohenMacaulay_of_free R hR F).of_shortExact_left_of_le_depth_add_one
    (Submodule.injective_subtype _) hπ.surjective (LinearMap.exact_subtype_ker_map π) hM

/-- Over a Noetherian local ring `R` with `Module.IsCohenMacaulay R R`, the kernel of any minimal
free cover `π : F →ₗ[R] M` of a maximal Cohen–Macaulay module `M` is maximal Cohen–Macaulay. -/
theorem IsMinimalFreeCover.isMaximalCohenMacaulay_ker
    (hR : Module.IsCohenMacaulay R R) {F M : Type v} [AddCommGroup F] [Module R F]
    [AddCommGroup M] [Module R M] {π : F →ₗ[R] M} (hπ : IsMinimalFreeCover π)
    (hM : Module.IsMaximalCohenMacaulay R M) :
    Module.IsMaximalCohenMacaulay R ↥(LinearMap.ker π) :=
  hπ.isMaximalCohenMacaulay_ker_of_le_depth_add_one hR
    (hM.2.trans (WithBot.coe_le_coe.mpr le_self_add))

/-- Over a Noetherian local ring `R` with `Module.IsCohenMacaulay R R`, if `M` is finitely generated
with `ringKrullDim R ≤ IsLocalRing.depth M + 1`, then `MinimalFirstSyzygy R M` is maximal
Cohen–Macaulay. -/
theorem isMaximalCohenMacaulay_minimalFirstSyzygy_of_le_depth_add_one
    (hR : Module.IsCohenMacaulay R R) {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M]
    (hM : ringKrullDim R ≤ ((IsLocalRing.depth (ModuleCat.of R M) + 1 : ℕ∞) : WithBot ℕ∞)) :
    Module.IsMaximalCohenMacaulay R (MinimalFirstSyzygy R M) := by
  let μ := Module.finrank (ResidueField R) (ResidueField R ⊗[R] M)
  let eF : (Fin μ → Shrink.{v} R) ≃ₗ[R] (Fin μ → R) :=
    LinearEquiv.piCongrRight fun _ ↦ Shrink.linearEquiv R R
  let π' : (Fin μ → Shrink.{v} R) →ₗ[R] M := (minimalFreeCoverProj R M).comp eF.toLinearMap
  have hπ' : IsMinimalFreeCover π' := by
    refine ⟨inferInstance, inferInstance,
      (surjective_minimalFreeCoverProj R M).comp eF.surjective, ?_⟩
    rw [LinearMap.ker_comp, Submodule.comap_equiv_eq_map_symm]
    refine (Submodule.map_mono (isMinimalFreeCover_minimalFreeCoverProj R M).ker_le).trans ?_
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
  exact hπ'.kerLinearEquivMinimalFirstSyzygy.isMaximalCohenMacaulay_iff.mp
    (hπ'.isMaximalCohenMacaulay_ker_of_le_depth_add_one hR hM)

/-- Over a Noetherian local ring `R` with `Module.IsCohenMacaulay R R`, `MinimalFirstSyzygy R M` is
maximal Cohen–Macaulay whenever `M` is maximal Cohen–Macaulay. -/
theorem _root_.Module.IsMaximalCohenMacaulay.minimalFirstSyzygy
    (hR : Module.IsCohenMacaulay R R) {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (hM : Module.IsMaximalCohenMacaulay R M) :
    Module.IsMaximalCohenMacaulay R (MinimalFirstSyzygy R M) :=
  isMaximalCohenMacaulay_minimalFirstSyzygy_of_le_depth_add_one hR
    (hM.2.trans (WithBot.coe_le_coe.mpr le_self_add))

end IsLocalRing

end MinimalFreeCoverSyzygyMCM

section AuslanderBridgerBuchweitz

universe u

open CategoryTheory Abelian IsLocalRing

section ReflexiveBridge

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

private def opDualLinearEquiv :
    (Module.Dual R M →ₗ[Rᵐᵒᵖ] R) ≃ₗ[R] Module.Dual R (Module.Dual R M) where
  toFun F :=
    { toFun φ := F φ, map_add' φ ψ := F.map_add φ ψ
      map_smul' r φ := by
        have h : MulOpposite.op r • φ = r • φ := LinearMap.ext fun m ↦ mul_comm (φ m) r
        have hf := F.map_smul (MulOpposite.op r) φ
        rwa [h, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_comm] at hf }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun G :=
    { toFun φ := G φ, map_add' φ ψ := G.map_add φ ψ
      map_smul' r φ := by
        have h : MulOpposite.unop r • φ = r • φ := LinearMap.ext fun m ↦ mul_comm r.unop (φ m)
        have hg := G.map_smul (MulOpposite.unop r) φ
        rwa [h, smul_eq_mul, mul_comm] at hg }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Over a commutative ring `R`, `TauCeti.opDualEval R M` is bijective iff `Module.IsReflexive R M`.
-/
theorem TauCeti.opDualEval_bijective_iff_isReflexive :
    Function.Bijective (TauCeti.opDualEval R M) ↔ Module.IsReflexive R M := by
  have heq : ⇑(opDualLinearEquiv (R := R) (M := M)) ∘ ⇑(TauCeti.opDualEval R M) =
      ⇑(Module.Dual.eval R M) := by ext m φ; exact TauCeti.opDualEval_apply R M m φ
  exact ⟨fun h ↦ ⟨heq ▸ opDualLinearEquiv.bijective.comp h⟩, fun h ↦
    (Function.Bijective.of_comp_iff' opDualLinearEquiv.bijective (TauCeti.opDualEval R M)).mp
      (heq.symm ▸ h.bijective_dual_eval')⟩

private lemma subsingleton_ext_dual_of_isTotallyReflexive
    (h : TauCeti.IsTotallyReflexive R (ModuleCat.of R M)) (n : ℕ) :
    Subsingleton (Ext (ModuleCat.of R (Module.Dual R M)) (ModuleCat.of R R) (n + 1)) := by
  let eRing : R ≃+* Rᵐᵒᵖ := RingEquiv.toOpposite R
  let eqv := ModuleCat.restrictScalarsEquivalenceOfRingEquiv eRing
  let isoM : (ModuleCat.restrictScalars.{u} eRing.toRingHom).obj
      (ModuleCat.of Rᵐᵒᵖ (Module.Dual R M)) ≅ ModuleCat.of R (Module.Dual R M) :=
    { hom := ConcreteCategory.ofHom
        { toFun := fun φ ↦ (show Module.Dual R M from φ), map_add' := fun _ _ ↦ rfl
          map_smul' := fun r φ ↦ by
            rw [ModuleCat.restrictScalars.smul_def]; ext m
            exact mul_comm ((show Module.Dual R M from φ) m) r }
      inv := ConcreteCategory.ofHom
        { toFun := fun φ ↦ (show (ModuleCat.restrictScalars.{u} eRing.toRingHom).obj
            (ModuleCat.of Rᵐᵒᵖ (Module.Dual R M)) from φ), map_add' := fun _ _ ↦ rfl
          map_smul' := fun r φ ↦ by
            rw [RingHom.id_apply, ModuleCat.restrictScalars.smul_def]
            change (r • φ : Module.Dual R M) = eRing r • φ; ext m; exact mul_comm r (φ m) }
      hom_inv_id := rfl, inv_hom_id := rfl }
  let isoR : (ModuleCat.restrictScalars.{u} eRing.toRingHom).obj (ModuleCat.of Rᵐᵒᵖ R) ≅
      ModuleCat.of R R :=
    { hom := ConcreteCategory.ofHom
        { toFun := fun x ↦ (show R from x), map_add' := fun _ _ ↦ rfl
          map_smul' := fun r x ↦ by
            rw [ModuleCat.restrictScalars.smul_def]; exact mul_comm (show R from x) r }
      inv := ConcreteCategory.ofHom
        { toFun := fun x ↦ (show (ModuleCat.restrictScalars.{u} eRing.toRingHom).obj
            (ModuleCat.of Rᵐᵒᵖ R) from x), map_add' := fun _ _ ↦ rfl
          map_smul' := fun r x ↦ by
            rw [RingHom.id_apply, ModuleCat.restrictScalars.smul_def]; exact mul_comm r x }
      hom_inv_id := rfl, inv_hom_id := rfl }
  exact ((eqv.extAddEquiv.{u, u} (ModuleCat.of Rᵐᵒᵖ (Module.Dual R M)) (ModuleCat.of Rᵐᵒᵖ R)
    (n + 1)).trans (TauCeti.extAddEquivOfIso isoM isoR (n + 1))).toEquiv.subsingleton_congr.mp
    (subsingleton_of_forall_eq 0 fun e ↦ h.ext_dual_eq_zero n e)

end ReflexiveBridge

section LocalIwanagaGorenstein

variable {R M : Type u} [CommRing R] [IsLocalRing R] [TauCeti.IsIwanagaGorenstein R]
  [AddCommGroup M] [Module R M]

private lemma exists_depth_eq_nat_of_nontrivial [Module.Finite R M] [Nontrivial M] :
    ∃ t : ℕ, IsLocalRing.depth (ModuleCat.of R M) = (t : ℕ∞) :=
  have := TauCeti.IsIwanagaGorenstein.isNoetherianRing (A := R)
  (ENat.ne_top_iff_exists.mp
    (mt (IsLocalRing.depth_eq_top_iff _).mp (not_subsingleton_iff_nontrivial.mpr ‹_›))).imp
    fun _ ↦ Eq.symm

/-- **Auslander–Bridger–Buchweitz (`Ext` vanishing criterion)**: over a commutative
Iwanaga–Gorenstein local ring `R`, an `R`-module `M` is maximal Cohen–Macaulay if and only if `M`
is finitely generated and `Ext M R (i + 1)` is subsingleton for all `i : ℕ`. -/
theorem Module.isMaximalCohenMacaulay_iff_ext_subsingleton :
    Module.IsMaximalCohenMacaulay R M ↔
      Module.Finite R M ∧
        ∀ i : ℕ, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) (i + 1)) := by
  have := TauCeti.IsIwanagaGorenstein.isNoetherianRing (A := R)
  obtain ⟨d, hinj⟩ := TauCeti.IsIwanagaGorenstein.exists_injectiveDimension_eq_nat (R := R)
  have hdim : ringKrullDim R = (d : WithBot ℕ∞) :=
    TauCeti.IsIwanagaGorenstein.injectiveDimension_eq_ringKrullDim.symm.trans hinj
  refine ⟨fun ⟨hfin, hle⟩ ↦ ⟨hfin, fun i ↦ ?_⟩, fun ⟨hfin, hext⟩ ↦ ⟨hfin, ?_⟩⟩
  · cases subsingleton_or_nontrivial M
    · exact TauCeti.subsingleton_ext_of_isZero_left
        ((ModuleCat.isZero_iff_subsingleton (M := ModuleCat.of R M)).mpr inferInstance)
        (ModuleCat.of R R) (i + 1)
    · obtain ⟨t, ht⟩ := exists_depth_eq_nat_of_nontrivial (R := R) (M := M)
      have hdt : d ≤ t := by rw [hdim, ht] at hle; exact_mod_cast hle
      exact ModuleCat.subsingleton_ext_of_depth_eq hinj ht (by omega)
  · cases subsingleton_or_nontrivial M
    · rw [IsLocalRing.depth_eq_top_of_subsingleton]; exact le_top
    · obtain ⟨t, ht⟩ := exists_depth_eq_nat_of_nontrivial (R := R) (M := M)
      have htd := ModuleCat.le_of_depth_eq_of_injectiveDimension_eq hinj ht
      have hntr := ModuleCat.nontrivial_ext_of_depth_eq hinj ht
      have hdt0 : d - t = 0 := by_contra fun hne ↦ by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
        exact not_subsingleton _ (hk ▸ hext k :
          Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) (d - t)))
      rw [hdim, ht, (by omega : t = d)]; rfl

/-- **Auslander–Bridger–Buchweitz (Gorenstein-projective equivalence)**: over a commutative
Iwanaga–Gorenstein local ring `R`, an `R`-module `M` is maximal Cohen–Macaulay if and only if
`TauCeti.IsGorensteinProjective R (ModuleCat.of R M)` holds. -/
theorem Module.isMaximalCohenMacaulay_iff_isGorensteinProjective :
    Module.IsMaximalCohenMacaulay R M ↔ TauCeti.IsGorensteinProjective R (ModuleCat.of R M) := by
  rw [Module.isMaximalCohenMacaulay_iff_ext_subsingleton,
    TauCeti.isGorensteinProjective_iff_ext_eq_zero]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦
    ⟨fun h e ↦ h.elim e 0, fun h ↦ subsingleton_of_forall_eq 0 h⟩

/-- **Auslander–Bridger–Buchweitz (total reflexivity equivalence)**: over a commutative
Iwanaga–Gorenstein local ring `R`, an `R`-module `M` is maximal Cohen–Macaulay if and only if
`TauCeti.IsTotallyReflexive R (ModuleCat.of R M)` holds. -/
theorem Module.isMaximalCohenMacaulay_iff_isTotallyReflexive :
    Module.IsMaximalCohenMacaulay R M ↔ TauCeti.IsTotallyReflexive R (ModuleCat.of R M) := by
  have := TauCeti.IsIwanagaGorenstein.isNoetherianRing (A := R)
  have := TauCeti.IsIwanagaGorenstein.isNoetherianRing_op (A := R)
  exact Module.isMaximalCohenMacaulay_iff_isGorensteinProjective.trans
    (TauCeti.isTotallyReflexive_iff_isGorensteinProjective (ModuleCat.of R M)).symm

/-- **Auslander–Bridger–Buchweitz theorem (`List.TFAE`)**: for a finitely generated module `M` over
a commutative Iwanaga–Gorenstein local ring `R`, the following four conditions are equivalent:
1. `Module.IsMaximalCohenMacaulay R M`;
2. `∀ i : ℕ, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) (i + 1))`;
3. `TauCeti.IsTotallyReflexive R (ModuleCat.of R M)`;
4. `TauCeti.IsGorensteinProjective R (ModuleCat.of R M)`. -/
theorem Module.auslander_bridger_buchweitz_tfae [Module.Finite R M] :
    List.TFAE
      [Module.IsMaximalCohenMacaulay R M,
       ∀ i : ℕ, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) (i + 1)),
       TauCeti.IsTotallyReflexive R (ModuleCat.of R M),
       TauCeti.IsGorensteinProjective R (ModuleCat.of R M)] := by
  tfae_have 1 ↔ 2 := by
    rw [Module.isMaximalCohenMacaulay_iff_ext_subsingleton,
      and_iff_right (inferInstance : Module.Finite R M)]
  tfae_have 1 ↔ 3 := Module.isMaximalCohenMacaulay_iff_isTotallyReflexive
  tfae_have 1 ↔ 4 := Module.isMaximalCohenMacaulay_iff_isGorensteinProjective
  tfae_finish

/-- Over a commutative Iwanaga–Gorenstein local ring `R`, every maximal Cohen–Macaulay module is
totally reflexive (`TauCeti.IsTotallyReflexive`). -/
theorem Module.IsMaximalCohenMacaulay.isTotallyReflexive (hM : Module.IsMaximalCohenMacaulay R M) :
    TauCeti.IsTotallyReflexive R (ModuleCat.of R M) :=
  Module.isMaximalCohenMacaulay_iff_isTotallyReflexive.mp hM

/-- Over a commutative Iwanaga–Gorenstein local ring `R`, every maximal Cohen–Macaulay module is
Gorenstein-projective (`TauCeti.IsGorensteinProjective`). -/
theorem Module.IsMaximalCohenMacaulay.isGorensteinProjective
    (hM : Module.IsMaximalCohenMacaulay R M) :
    TauCeti.IsGorensteinProjective R (ModuleCat.of R M) :=
  Module.isMaximalCohenMacaulay_iff_isGorensteinProjective.mp hM

/-- Over a commutative Iwanaga–Gorenstein local ring `R`, bidual evaluation `TauCeti.opDualEval R M`
is bijective for every maximal Cohen–Macaulay module `M`. -/
theorem Module.IsMaximalCohenMacaulay.bijective_opDualEval
    (hM : Module.IsMaximalCohenMacaulay R M) : Function.Bijective (TauCeti.opDualEval R M) :=
  hM.isTotallyReflexive.bijective_opDualEval

/-- Over a commutative Iwanaga–Gorenstein local ring `R`, every maximal Cohen–Macaulay module `M` is
reflexive (`Module.IsReflexive R M`). -/
theorem Module.IsMaximalCohenMacaulay.isReflexive
    (hM : Module.IsMaximalCohenMacaulay R M) : Module.IsReflexive R M :=
  TauCeti.opDualEval_bijective_iff_isReflexive.mp hM.bijective_opDualEval

/-- Over a commutative Iwanaga–Gorenstein local ring `R`, the `R`-linear dual `Module.Dual R M` of
any maximal Cohen–Macaulay module `M` is maximal Cohen–Macaulay. -/
theorem Module.IsMaximalCohenMacaulay.dual (hM : Module.IsMaximalCohenMacaulay R M) :
    Module.IsMaximalCohenMacaulay R (Module.Dual R M) := by
  have := TauCeti.IsIwanagaGorenstein.isNoetherianRing (A := R)
  have := hM.finite
  obtain ⟨r, π, hπ⟩ := Module.Finite.exists_fin' R M
  have hfin_dual : Module.Finite R (Module.Dual R M) :=
    Module.Finite.of_injective π.dualMap (LinearMap.dualMap_injective_of_surjective hπ)
  exact Module.isMaximalCohenMacaulay_iff_ext_subsingleton.mpr
    ⟨hfin_dual, subsingleton_ext_dual_of_isTotallyReflexive hM.isTotallyReflexive⟩

/-- Over a commutative Iwanaga–Gorenstein local ring `R`, every maximal Cohen–Macaulay module `M`
satisfies `Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R P) (i + 1))` for every projective
`R`-module `P` and all `i : ℕ`. -/
theorem Module.IsMaximalCohenMacaulay.subsingleton_ext_of_projective
    (hM : Module.IsMaximalCohenMacaulay R M)
    (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P] (i : ℕ) :
    Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R P) (i + 1)) :=
  subsingleton_of_forall_eq 0 fun e ↦ hM.isGorensteinProjective.ext_eq_zero (ModuleCat.of R P) e
end LocalIwanagaGorenstein
end AuslanderBridgerBuchweitz

section ConcreteWitnesses

open CategoryTheory Abelian

namespace IsLocalRing

/-- Over the Artinian Gorenstein local ring `ZMod 4`, `ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}` is
maximal Cohen–Macaulay. -/
theorem isMaximalCohenMacaulay_zmod4_quot_span_two :
    Module.IsMaximalCohenMacaulay (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}) :=
  Module.isMaximalCohenMacaulay_iff_finite_of_isArtinianRing.mpr inferInstance

/-- Over `ZMod 4`, the nontrivial maximal Cohen–Macaulay module
`ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}` is not free. -/
theorem not_free_zmod4_quot_span_two :
    ¬ Module.Free (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}) := by
  intro hfree
  let Q := ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}
  have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ZMod 4) ∈ _)
    revert c; decide
  obtain ⟨x, hx⟩ := exists_ne (0 : Q)
  let b := Module.Free.chooseBasis (ZMod 4) Q
  have hex : ∃ i, b.repr x i ≠ 0 := by
    by_contra! hall; exact hx (b.repr.injective (by rw [map_zero]; exact Finsupp.ext hall))
  obtain ⟨i₀, _⟩ := hex
  have h20 : (2 : ZMod 4) • b i₀ = 0 := by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (b i₀)
    rw [← hr, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr ⟨r, rfl⟩
  have hcoord := congrArg (fun q ↦ b.repr q i₀) h20
  rw [map_smul, map_zero, smul_apply, b.repr_self, Finsupp.single_eq_same,
    zero_apply, smul_eq_mul, mul_one] at hcoord
  exact absurd hcoord (by decide)

/-- Over `ZMod 4`, the canonical minimal first syzygy of `ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}` is
nontrivial. -/
theorem nontrivial_minimalFirstSyzygy_zmod4_quot_span_two :
    Nontrivial (IsLocalRing.MinimalFirstSyzygy (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)})) :=
  not_subsingleton_iff_nontrivial.mp
    (mt (IsLocalRing.subsingleton_minimalFirstSyzygy_iff_free (ZMod 4) _).mp
      not_free_zmod4_quot_span_two)

/-- Over `ZMod 4`, the canonical minimal first syzygy of `ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}` is
maximal Cohen–Macaulay. -/
theorem isMaximalCohenMacaulay_minimalFirstSyzygy_zmod4_quot_span_two :
    Module.IsMaximalCohenMacaulay (ZMod 4)
      (IsLocalRing.MinimalFirstSyzygy (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)})) :=
  isMaximalCohenMacaulay_zmod4_quot_span_two.minimalFirstSyzygy
    (TauCeti.IsIwanagaGorenstein.isCohenMacaulayModule_self (R := ZMod 4))

/-- Positive witness for `IsLocalRing.IsMinimalFreeCover`: `ZMod 4 →ₗ[ZMod 4] ZMod 4 ⧸ 𝔪`. -/
theorem isMinimalFreeCover_mkQ_maximalIdeal_zmod4 :
    IsLocalRing.IsMinimalFreeCover
      ((maximalIdeal (ZMod 4)).mkQ : ZMod 4 →ₗ[ZMod 4] (ZMod 4 ⧸ maximalIdeal (ZMod 4))) := by
  refine ⟨inferInstance, inferInstance, Submodule.mkQ_surjective _, ?_⟩
  rw [Submodule.ker_mkQ]; intro x hx
  simpa using Submodule.smul_mem_smul hx
    (Submodule.mem_top : (1 : ZMod 4) ∈ (⊤ : Submodule (ZMod 4) (ZMod 4)))

/-- Negative witness for `IsLocalRing.IsMinimalFreeCover`: `LinearMap.fst` on `ZMod 4 × ZMod 4`. -/
theorem not_isMinimalFreeCover_fst_zmod4 :
    ¬ IsLocalRing.IsMinimalFreeCover (LinearMap.fst (ZMod 4) (ZMod 4) (ZMod 4)) := by
  intro hcov
  have h2z : ∀ z : ZMod 4, ¬ IsUnit z → 2 * z = 0 := by decide
  have h2 : ∀ p ∈ (maximalIdeal (ZMod 4) • (⊤ : Submodule (ZMod 4) (ZMod 4 × ZMod 4))),
      (2 : ZMod 4) * p.2 = 0 := fun p hp ↦
    Submodule.smul_induction_on hp (fun r hr x _ ↦ by
      have hr2 : (2 : ZMod 4) * r = 0 := h2z r ((IsLocalRing.mem_maximalIdeal _).mp hr)
      rw [Prod.smul_snd, smul_eq_mul, ← mul_assoc, hr2, zero_mul])
      (fun x y hx hy ↦ by simp [mul_add, hx, hy])
  have h01 : ((0 : ZMod 4), (1 : ZMod 4)) ∈
      LinearMap.ker (LinearMap.fst (ZMod 4) (ZMod 4) (ZMod 4)) := rfl
  exact absurd (h2 (0, 1) (hcov.ker_le h01)) (by decide)

/-- Over `ℤ_{(2)}`, the residue field has depth `0`. -/
theorem depth_quotient_maximalIdeal_span_two_int :
    IsLocalRing.depth
      (ModuleCat.of (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
        (Localization.AtPrime (Ideal.span {(2 : ℤ)}) ⧸
          maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)})))) = 0 := by
  let R := Localization.AtPrime (Ideal.span {(2 : ℤ)})
  let k := R ⧸ maximalIdeal R
  exact IsLocalRing.depth_eq_zero_iff_nontrivial_linearMap.mpr ⟨LinearMap.id, 0,
    fun h ↦ one_ne_zero (by simpa using LinearMap.congr_fun h (1 : k) : (1 : k) = 0)⟩

/-- Over the `1`-dimensional Gorenstein local domain `ℤ_{(2)}`, the nontrivial residue field is not
maximal Cohen–Macaulay. -/
theorem not_isMaximalCohenMacaulay_quotient_maximalIdeal_span_two_int :
    ¬ Module.IsMaximalCohenMacaulay (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
      (Localization.AtPrime (Ideal.span {(2 : ℤ)}) ⧸
        maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)}))) := fun ⟨_, hle⟩ ↦ by
  rw [Localization.AtPrime.ringKrullDim_span_two_int,
    depth_quotient_maximalIdeal_span_two_int] at hle
  exact absurd hle (by simp)

/-- Over `ℤ_{(2)}`, the minimal first syzygy of the residue field is maximal Cohen–Macaulay. -/
theorem isMaximalCohenMacaulay_minimalFirstSyzygy_quotient_maximalIdeal_span_two_int :
    Module.IsMaximalCohenMacaulay (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
      (IsLocalRing.MinimalFirstSyzygy (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
        (Localization.AtPrime (Ideal.span {(2 : ℤ)}) ⧸
          maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)})))) := by
  have := TauCeti.isIwanagaGorenstein_localization_atPrime_span_two_int
  refine IsLocalRing.isMaximalCohenMacaulay_minimalFirstSyzygy_of_le_depth_add_one
    (TauCeti.IsIwanagaGorenstein.isCohenMacaulayModule_self (R := _)) ?_
  rw [Localization.AtPrime.ringKrullDim_span_two_int,
    depth_quotient_maximalIdeal_span_two_int, zero_add]
  exact le_rfl

/-- Over `ℤ_{(2)}`, the minimal first syzygy of the residue field is nontrivial. -/
theorem nontrivial_minimalFirstSyzygy_quotient_maximalIdeal_span_two_int :
    Nontrivial (IsLocalRing.MinimalFirstSyzygy (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
      (Localization.AtPrime (Ideal.span {(2 : ℤ)}) ⧸
        maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)})))) := by
  let R := Localization.AtPrime (Ideal.span {(2 : ℤ)})
  let k := R ⧸ maximalIdeal R
  have := TauCeti.isIwanagaGorenstein_localization_atPrime_span_two_int
  have hCM := TauCeti.IsIwanagaGorenstein.isCohenMacaulayModule_self (R := R)
  exact not_subsingleton_iff_nontrivial.mp fun hsub ↦
    not_isMaximalCohenMacaulay_quotient_maximalIdeal_span_two_int (by
      have : Module.Free R k := (IsLocalRing.subsingleton_minimalFirstSyzygy_iff_free R k).mp hsub
      exact Module.isMaximalCohenMacaulay_of_free R hCM k)

end IsLocalRing

end ConcreteWitnesses
