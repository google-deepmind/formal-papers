module

public import PaperLib.RingTheory.Depth.LocalCohomology
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.RingTheory.Support
public import TauCeti.Algebra.Homology.Ext.AcyclicResolution
public import TauCeti.Algebra.Module.Injective.Noetherian
public import TauCeti.CategoryTheory.Abelian.RightDerived
public import TauCeti.RingTheory.AdicCompletion.Torsion

import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.LocalCohomology.Basic

/-!
# Right-Derived Torsion Cohomology, Acyclic Resolutions, and Torsion Quotients
Develops finite-limit preservation for `Ideal.powerTorsionFunctor`, boundary/localization vanishing
and prime support of `localCohomology`, the `AdicCompletion I R`-module structure on `H^i_I(M)`,
acyclic cochain resolution computation and `localCohomology I i ≅
I.powerTorsionFunctor.rightDerived i` over arbitrary `[CommRing R]`, and Noetherian torsion
vanishing together with `H^{i+1}_I(M) ≅ H^{i+1}_I(M ⧸ Γ_I(M))`.

## Main declarations
- `Ideal.powerTorsion_eq_primaryComponent`, `Ideal.instPreservesFiniteLimitsPowerTorsionFunctor`
- `localCohomology.isZero_top`, `localCohomology.zeroIsoIdOfBot`, `localCohomology.isZero_bot_succ`,
  `localCohomology.isZero_of_bijective_smul`, `localCohomology.support_obj_subset_zeroLocus`,
  `localCohomology.instModuleAdicCompletionObj`, `localCohomology.adicCompletion_smul_eq`
- `CochainComplex.isoHomologyOfAcyclicResolution`, `CochainComplex.isoLocalCohomologyOfResolution`,
  `CategoryTheory.InjectiveResolution.isoLocalCohomologyObj`,
  `localCohomology.isZero_succ_of_injective`, `localCohomology.isoRightDerivedPowerTorsion`
- `localCohomology.isZero_succ_of_powerTorsion_eq_top`,
  `localCohomology.quotientPowerTorsionIsoSucc`,
  `localCohomology.quotientPowerTorsionSuccLinearEquiv`,
  `localCohomology.isZero_succ_of_le_jacobson_of_isArtinianRing`
-/

public section
universe u
open CategoryTheory Limits Opposite
namespace localCohomology
section Linearity
variable {R : Type u} [CommRing R]
private lemma ext_obj_additive (X : ModuleCat.{u} R) (i : ℕ) :
    ((Abelian.linearExtFunctor R (ModuleCat.{u} R) i).obj (op X)).Additive where
  map_add {M N} f g := by
    ext x
    change x.comp (Abelian.Ext.mk₀ (f + g)) (add_zero i) =
      x.comp (Abelian.Ext.mk₀ f) (add_zero i) + x.comp (Abelian.Ext.mk₀ g) (add_zero i)
    rw [Abelian.Ext.mk₀_add, Abelian.Ext.comp_add]

private lemma ext_obj_linear (X : ModuleCat.{u} R) (i : ℕ) :
    have := ext_obj_additive X i
    ((Abelian.linearExtFunctor R (ModuleCat.{u} R) i).obj (op X)).Linear R := by
  let : ((Abelian.linearExtFunctor R (ModuleCat.{u} R) i).obj (op X)).Additive :=
    ext_obj_additive X i
  refine (Functor.linear_iff _ _).mpr fun M r ↦ ?_
  ext x
  exact (Abelian.Ext.smul_eq_comp_mk₀ x r).symm

/-- `localCohomology I i` is an additive endofunctor on `ModuleCat.{u} R`. -/
instance instAdditive (I : Ideal R) (i : ℕ) : (localCohomology I i).Additive where
  map_add {M N} f g := by
    rw [← cancel_epi (objIsoColimit I i M).inv, Preadditive.comp_add]
    refine colimit.hom_ext fun t ↦ ?_
    let : ((diagram (idealPowersDiagram I) i).obj t).Additive :=
      ext_obj_additive ((ringModIdeals (idealPowersDiagram I)).obj t.unop) i
    have hfg := ιLocalCohomology_naturality I i t (f + g)
    have hf := ιLocalCohomology_naturality I i t f
    have hg := ιLocalCohomology_naturality I i t g
    change ιLocalCohomology I i t M ≫ (localCohomology I i).map (f + g) =
      ιLocalCohomology I i t M ≫ ((localCohomology I i).map f + (localCohomology I i).map g)
    rw [Preadditive.comp_add, hfg, hf, hg]
    change ((diagram (idealPowersDiagram I) i).obj t).map (f + g) ≫ _ =
      ((diagram (idealPowersDiagram I) i).obj t).map f ≫ _ +
        ((diagram (idealPowersDiagram I) i).obj t).map g ≫ _
    rw [Functor.map_add, Preadditive.add_comp]

/-- `localCohomology I i` is an `R`-linear endofunctor on `ModuleCat.{u} R`. -/
instance instLinear (I : Ideal R) (i : ℕ) : (localCohomology I i).Linear R := by
  refine (Functor.linear_iff _ _).mpr fun M r ↦ ?_
  rw [← cancel_epi (objIsoColimit I i M).inv]; refine colimit.hom_ext fun t ↦ ?_
  let : ((diagram (idealPowersDiagram I) i).obj t).Additive :=
    ext_obj_additive ((ringModIdeals (idealPowersDiagram I)).obj t.unop) i
  let : ((diagram (idealPowersDiagram I) i).obj t).Linear R :=
    ext_obj_linear ((ringModIdeals (idealPowersDiagram I)).obj t.unop) i
  have hr := ιLocalCohomology_naturality I i t (r • 𝟙 M)
  change ιLocalCohomology I i t M ≫ (localCohomology I i).map (r • 𝟙 M) =
    ιLocalCohomology I i t M ≫ (r • 𝟙 ((localCohomology I i).obj M))
  rw [hr]
  change ((diagram (idealPowersDiagram I) i).obj t).map (r • 𝟙 M) ≫ _ = _
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Category.comp_id]
end Linearity
end localCohomology
namespace Ideal
/-- `Ideal.powerTorsion` coincides with Mathlib's `Ideal.primaryComponent`. -/
theorem powerTorsion_eq_primaryComponent {R : Type*} [CommRing R] (I : Ideal R)
    (M : Type*) [AddCommMonoid M] [Module R M] : I.powerTorsion M = I.primaryComponent M := by
  ext m; simp only [Ideal.mem_powerTorsion_iff, Ideal.primaryComponent_mem,
    Submodule.mem_torsionBySet_iff, Subtype.forall, SetLike.mem_coe]
section PowerTorsionFunctor
variable {R : Type u} [CommRing R] (I : Ideal R)
/-- `Ideal.powerTorsionFunctor` is an additive endofunctor on `ModuleCat.{u} R`. -/
instance instAdditivePowerTorsionFunctor : I.powerTorsionFunctor.Additive where
  map_add {M N} (f g : M ⟶ N) := ModuleCat.hom_ext <| LinearMap.ext fun (x : I.powerTorsion M) ↦
    Subtype.ext (LinearMap.add_apply f.hom g.hom x.val)

/-- `Ideal.powerTorsionFunctor` is `R`-linear on `ModuleCat.{u} R`. -/
instance instLinearPowerTorsionFunctor : I.powerTorsionFunctor.Linear R where
  map_smul {M N} (f : M ⟶ N) r := ModuleCat.hom_ext <| LinearMap.ext fun (x : I.powerTorsion M) ↦
    Subtype.ext (LinearMap.smul_apply r f.hom x.val)

/-- `Ideal.powerTorsionFunctor` preserves all finite limits on `ModuleCat.{u} R`. -/
noncomputable instance instPreservesFiniteLimitsPowerTorsionFunctor :
    PreservesFiniteLimits I.powerTorsionFunctor := by
  have : PreservesFiniteLimits (localCohomology I 0) :=
    (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono (localCohomology I 0)).mpr
      fun S hS ↦ ⟨localCohomology.exact_map_f_map_g I hS 0, localCohomology.mono_map_f_zero I hS⟩
  exact Limits.preservesFiniteLimits_of_natIso (localCohomology.zeroIsoPowerTorsionFunctor I)
end PowerTorsionFunctor

/-- Over a Noetherian ring, `Ideal.powerTorsion` depends only on the radical of the ideal. -/
theorem powerTorsion_eq_of_radical_eq {R : Type*} [CommRing R] [IsNoetherianRing R]
    {J K : Ideal R} (hJK : J.radical = K.radical)
    (M : Type*) [AddCommMonoid M] [Module R M] : J.powerTorsion M = K.powerTorsion M := by
  ext m
  simp only [Ideal.mem_powerTorsion_iff]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
      (Ideal.le_radical.trans hJK.symm.le) (IsNoetherian.noetherian K)
    exact ⟨k * n, fun a ha ↦ hn a (Ideal.pow_right_mono hk n (pow_mul K k n ▸ ha))⟩
  · rintro ⟨k, hk⟩
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
      (Ideal.le_radical.trans hJK.le) (IsNoetherian.noetherian J)
    exact ⟨n * k, fun a ha ↦ hk a (Ideal.pow_right_mono hn k (pow_mul J n k ▸ ha))⟩

/-- Canonical natural isomorphism `J.powerTorsionFunctor ≅ K.powerTorsionFunctor` when
`J.radical = K.radical` over a Noetherian ring. -/
@[expose]
def powerTorsionFunctorIsoOfSameRadical {R : Type u} [CommRing R] [IsNoetherianRing R]
    {J K : Ideal R} (hJK : J.radical = K.radical) :
    J.powerTorsionFunctor ≅ K.powerTorsionFunctor :=
  NatIso.ofComponents
    (fun M ↦ (LinearEquiv.ofEq _ _ (powerTorsion_eq_of_radical_eq hJK M)).toModuleIso)
    fun _ ↦ by ext ⟨x, hx⟩; rfl

/-- Underlying value of `(powerTorsionFunctorIsoOfSameRadical hJK).hom.app M x` is `x.1`. -/
@[simp]
theorem coe_powerTorsionFunctorIsoOfSameRadical_hom_app {R : Type u} [CommRing R]
    [IsNoetherianRing R] {J K : Ideal R} (hJK : J.radical = K.radical)
    (M : ModuleCat.{u} R) (x : J.powerTorsion M) :
    (((powerTorsionFunctorIsoOfSameRadical hJK).hom.app M) x).val = x.val := rfl
end Ideal
namespace localCohomology
section BoundaryAndAway
variable {R : Type u} [CommRing R]
open ZeroObject
/-- `localCohomology (⊤ : Ideal R) i` vanishes on every `R`-module `M` in every degree `i ≥ 0`. -/
theorem isZero_top (i : ℕ) (M : ModuleCat.{u} R) :
    IsZero ((localCohomology (⊤ : Ideal R) i).obj M) := by
  refine isZero_obj_of_forall_subsingleton_ext (⊤ : Ideal R) M fun n ↦ ?_
  refine TauCeti.subsingleton_ext_of_isZero_left ?_ M i
  rw [ModuleCat.isZero_iff_subsingleton]
  change Subsingleton (R ⧸ (⊤ : Ideal R) ^ n)
  rw [show (⊤ : Ideal R) ^ n = ⊤ by rw [← Ideal.one_eq_top, one_pow, Ideal.one_eq_top]]
  infer_instance

/-- Natural isomorphism `H^0_{(0)} ≅ 𝟭 (ModuleCat.{u} R)` for the zero ideal `⊥`. -/
@[expose] noncomputable def zeroIsoIdOfBot :
    localCohomology (⊥ : Ideal R) 0 ≅ 𝟭 (ModuleCat.{u} R) :=
  zeroIsoPowerTorsionFunctor (⊥ : Ideal R) ≪≫ NatIso.ofComponents
    (fun M : ModuleCat.{u} R ↦ ((LinearEquiv.ofTop ((⊥ : Ideal R).powerTorsion M)
      (Ideal.powerTorsion_bot (R := R) M))).toModuleIso) (fun _ ↦ by ext _; rfl)

/-- Equational unfolding of `localCohomology.zeroIsoIdOfBot`. -/
theorem zeroIsoIdOfBot_def : zeroIsoIdOfBot (R := R) = zeroIsoPowerTorsionFunctor (⊥ : Ideal R) ≪≫
    NatIso.ofComponents (F := (⊥ : Ideal R).powerTorsionFunctor) (G := 𝟭 (ModuleCat.{u} R))
      (fun M : ModuleCat.{u} R ↦ ((LinearEquiv.ofTop ((⊥ : Ideal R).powerTorsion M)
        (Ideal.powerTorsion_bot (R := R) M))).toModuleIso) (fun _ ↦ by ext _; rfl) := rfl

/-- Pointwise evaluation of `localCohomology.zeroIsoIdOfBot.hom.app M` via
`localCohomology.zeroObjLinearEquiv`. -/
@[simp] theorem zeroIsoIdOfBot_hom_app_apply (M : ModuleCat.{u} R)
    (z : (localCohomology (⊥ : Ideal R) 0).obj M) :
    dsimp% (zeroIsoIdOfBot.hom.app M) z = (zeroObjLinearEquiv (⊥ : Ideal R) M z : M) := rfl

/-- Higher local cohomology `H^{i+1}_{(0)}(M)` at the zero ideal `⊥` vanishes for every `i ≥ 0`. -/
theorem isZero_bot_succ (i : ℕ) (M : ModuleCat.{u} R) :
    IsZero ((localCohomology (⊥ : Ideal R) (i + 1)).obj M) := by
  refine isZero_obj_of_forall_subsingleton_ext (⊥ : Ideal R) M fun n ↦ ?_
  rcases n with _ | k
  · refine TauCeti.subsingleton_ext_of_isZero_left ?_ M (i + 1)
    rw [ModuleCat.isZero_iff_subsingleton]
    change Subsingleton (R ⧸ (⊥ : Ideal R) ^ 0)
    rw [pow_zero, Ideal.one_eq_top]
    infer_instance
  · let Xk : ModuleCat.{u} R := ModuleCat.of R (R ⧸ (⊥ : Ideal R) ^ (k + 1))
    let eR : (R ⧸ (⊥ : Ideal R) ^ (k + 1)) ≃ₗ[R] R :=
      (Submodule.quotEquivOfEq _ _ (zero_pow (Nat.succ_ne_zero k))).trans
        (Submodule.quotEquivOfEqBot ⊥ rfl)
    have : Projective Xk := Projective.of_iso eR.toModuleIso.symm
      ((ModuleCat.of R R).projective_of_categoryTheory_projective)
    exact Abelian.Ext.subsingleton_of_projective Xk M i

/-- **Vanishing under invertible radical scalar.** If `f ∈ I.radical` acts bijectively on `M`, then
`H^i_I(M) = 0` in every degree `i ≥ 0`. -/
theorem isZero_of_bijective_smul {I : Ideal R} {f : R} (hf : f ∈ I.radical)
    (M : ModuleCat.{u} R) (hbij : Function.Bijective (fun m : M ↦ f • m)) (i : ℕ) :
    IsZero ((localCohomology I i).obj M) := by
  obtain ⟨k, hfk⟩ := Ideal.mem_radical_iff.mp hf
  let eM : M ≃ₗ[R] M := LinearEquiv.ofBijective (DistribSMul.toLinearMap R M f) hbij
  have : IsIso (f • 𝟙 M) := (show ModuleCat.ofHom eM.toLinearMap = f • 𝟙 M by ext m; rfl) ▸
    (inferInstance : IsIso eM.toModuleIso.hom)
  have hMapIso : IsIso (f • 𝟙 ((localCohomology I i).obj M)) := by
    rw [← CategoryTheory.Functor.map_id (localCohomology I i), ← Functor.map_smul]
    exact (localCohomology I i).map_isIso (f • 𝟙 M)
  have hinj : Function.Injective (fun z : (localCohomology I i).obj M ↦ f • z) :=
    ((ConcreteCategory.isIso_iff_bijective (f • 𝟙 ((localCohomology I i).obj M))).mp hMapIso).1
  have hiter : ∀ m : ℕ, ∀ w : (localCohomology I i).obj M, f ^ m • w = 0 → w = 0 := fun m ↦ by
    induction m with
    | zero => intro w hw; simpa only [pow_zero, one_smul] using hw
    | succ m ih =>
      intro w hw; rw [pow_succ', mul_smul] at hw; exact ih w (hinj (hw.trans (smul_zero f).symm))
  rw [ModuleCat.isZero_iff_subsingleton]; refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero I i M z
  exact hiter (k * n) z (hn (f ^ (k * n)) (by rw [pow_mul]; exact Ideal.pow_mem_pow hfk n))

/-- Categorical `IsIso (f • 𝟙 M)` form of `localCohomology.isZero_of_bijective_smul`. -/
theorem isZero_of_isUnit_smul {I : Ideal R} {f : R} (hf : f ∈ I.radical)
    (M : ModuleCat.{u} R) [IsIso (f • 𝟙 M)] (i : ℕ) : IsZero ((localCohomology I i).obj M) :=
  isZero_of_bijective_smul hf M
    ((ConcreteCategory.isIso_iff_bijective (f • 𝟙 M)).mp inferInstance) i

/-- **Away localization vanishing.** For any `f ∈ I` and any `R`-module `N`, `H^i_I(N_f) = 0`. -/
theorem isZero_localizedModule_away_of_mem {I : Ideal R} {f : R} (hf : f ∈ I)
    (N : Type u) [AddCommGroup N] [Module R N] (i : ℕ) :
    IsZero ((localCohomology I i).obj (ModuleCat.of R (LocalizedModule (Submonoid.powers f) N))) :=
  isZero_of_bijective_smul (Ideal.le_radical hf) _
    ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units
      (LocalizedModule.mkLinearMap (Submonoid.powers f) N) ⟨f, Submonoid.mem_powers f⟩)) i

/-- **Prime stalk vanishing outside `V(I)`.** For `¬ I ≤ p`, `H^i_I(N_p) = 0` for all `i ≥ 0`. -/
theorem isZero_localizedModule_atPrime_of_not_le {I : Ideal R} (p : Ideal R) [p.IsPrime]
    (hp : ¬ I ≤ p) (N : Type u) [AddCommGroup N] [Module R N] (i : ℕ) :
    IsZero ((localCohomology I i).obj (ModuleCat.of R (LocalizedModule p.primeCompl N))) := by
  obtain ⟨f, hfI, hfp⟩ := not_le_iff_exists_mem_notMem.mp hp
  exact isZero_of_bijective_smul (Ideal.le_radical hfI) _ ((Module.End.isUnit_iff _).mp
    (IsLocalizedModule.map_units (LocalizedModule.mkLinearMap p.primeCompl N)
      (⟨f, hfp⟩ : p.primeCompl))) i

/-- **Support containment in `V(I)`.** `Module.support R (H^i_I(M)) ⊆ PrimeSpectrum.zeroLocus I`. -/
theorem support_obj_subset_zeroLocus (I : Ideal R) (i : ℕ) (M : ModuleCat.{u} R) :
    Module.support R ((localCohomology I i).obj M) ⊆ PrimeSpectrum.zeroLocus (I : Set R) := by
  intro p hp; rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]; by_contra hnot
  obtain ⟨f, hfI, hfp⟩ := not_le_iff_exists_mem_notMem.mp hnot
  obtain ⟨z, hz⟩ := Module.mem_support_iff'.mp hp; obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero I i M z
  exact hz (f ^ n) (fun hpow ↦ hfp (p.isPrime.mem_of_pow_mem n hpow))
    (hn (f ^ n) (Ideal.pow_mem_pow hfI n))
end BoundaryAndAway
section AdicCompletionAction
variable {R : Type u} [CommRing R]
private lemma mem_primaryComponent_obj (I : Ideal R) (i : ℕ) (M : ModuleCat.{u} R)
    (z : (localCohomology I i).obj M) : z ∈ I.primaryComponent ((localCohomology I i).obj M) := by
  rw [← Ideal.powerTorsion_eq_primaryComponent, powerTorsion_obj_eq_top]; exact Submodule.mem_top

/-- Canonical `AdicCompletion I R`-module structure on `(localCohomology I i).obj M`. -/
noncomputable instance instModuleAdicCompletionObj (I : Ideal R) (i : ℕ) (M : ModuleCat.{u} R) :
    Module (AdicCompletion I R) ((localCohomology I i).obj M) :=
  TauCeti.AdicCompletion.torsionModule fun _ ↦ by
    rw [← Ideal.powerTorsion_eq_primaryComponent, powerTorsion_obj_eq_top]; exact Submodule.mem_top

/-- The `AdicCompletion I R`-action on `(localCohomology I i).obj M` extends the `R`-action. -/
instance instIsScalarTowerAdicCompletionObj (I : Ideal R) (i : ℕ) (M : ModuleCat.{u} R) :
    IsScalarTower R (AdicCompletion I R) ((localCohomology I i).obj M) :=
  TauCeti.AdicCompletion.torsionModule_isScalarTower (mem_primaryComponent_obj I i M)

/-- Residue evaluation formula for the canonical `AdicCompletion I R`-action on `H^i_I(M)`. -/
theorem adicCompletion_smul_eq (I : Ideal R) (i : ℕ) (M : ModuleCat.{u} R)
    (a : AdicCompletion I R) (z : (localCohomology I i).obj M) {n : ℕ} (r : R)
    (hz : z ∈ Submodule.torsionBySet R ((localCohomology I i).obj M) ↑(I ^ n))
    (ha : AdicCompletion.evalₐ I n a = Ideal.Quotient.mk (I ^ n) r) : a • z = r • z :=
  AdicCompletion.torsion_smul_eq a (mem_primaryComponent_obj I i M) z r hz ha

/-- Every induced map `(localCohomology I i).map g` is linear over `AdicCompletion I R`. -/
@[simp] theorem map_adicCompletion_smul (I : Ideal R) (i : ℕ) {M N : ModuleCat.{u} R} (g : M ⟶ N)
    (a : AdicCompletion I R) (z : (localCohomology I i).obj M) :
    ((localCohomology I i).map g) (a • z) = a • ((localCohomology I i).map g) z :=
  LinearMap.map_adicCompletion_smul (mem_primaryComponent_obj I i M)
    (mem_primaryComponent_obj I i N) ((localCohomology I i).map g).hom a z

/-- Every connecting homomorphism `localCohomology.δ I hS i` is linear over
`AdicCompletion I R`. -/
@[simp] theorem δ_adicCompletion_smul (I : Ideal R) {S : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) (i : ℕ) (a : AdicCompletion I R) (z : (localCohomology I i).obj S.X₃) :
    (δ I hS i) (a • z) = a • (δ I hS i) z :=
  LinearMap.map_adicCompletion_smul (mem_primaryComponent_obj I i S.X₃)
    (mem_primaryComponent_obj I (i + 1) S.X₁) (δ I hS i).hom a z
end AdicCompletionAction
end localCohomology
namespace CochainComplex
section AcyclicResolutionHelpers
variable {C : Type*} [Category* C] [Abelian C] (T : ℕ → C ⥤ C)
  (F : C ⥤ C) [F.Additive] [PreservesFiniteLimits F] (e₀ : T 0 ≅ F)
private lemma up_next_nat (j : ℕ) : (ComplexShape.up ℕ).next j = j + 1 := by simp

private noncomputable def cyclesEqIso (K : CochainComplex C ℕ) {a b : ℕ} (hab : a = b) :
    K.cycles a ≅ K.cycles b := hab ▸ Iso.refl _

private lemma cyclesEqIso_naturality {K K' : CochainComplex C ℕ} (ψ : K ⟶ K') {a b : ℕ}
    (hab : a = b) : HomologicalComplex.cyclesMap ψ a ≫ (cyclesEqIso K' hab).hom =
      (cyclesEqIso K hab).hom ≫ HomologicalComplex.cyclesMap ψ b := by subst hab; simp [cyclesEqIso]

omit [PreservesFiniteLimits F] in
private lemma map_comp_d_eq_zero (K : CochainComplex C ℕ) (j : ℕ) {X : C}
    (u : X ⟶ K.X j) (hu : u ≫ K.d j (j + 1) = 0) :
    F.map u ≫ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).d j (j + 1) = 0 := by
  change F.map u ≫ F.map (K.d j (j + 1)) = 0; rw [← F.map_comp, hu, F.map_zero]

private lemma isIso_liftCyclesMapObj (K : CochainComplex C ℕ) (j : ℕ) {X : C} (u : X ⟶ K.X j)
    [Mono u] (hu : u ≫ K.d j (j + 1) = 0) (hu_ex : (ShortComplex.mk u (K.d j (j + 1)) hu).Exact) :
    IsIso (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).liftCycles (F.map u) (j + 1)
      (up_next_nat j) (map_comp_d_eq_zero F K j u hu)) := by
  let FK : CochainComplex C ℕ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K
  have hSF : ((ShortComplex.mk u (K.d j (j + 1)) hu).map F).Exact :=
    hu_ex.map_of_mono_of_preservesKernel F inferInstance inferInstance
  have : Mono ((ShortComplex.mk u (K.d j (j + 1)) hu).map F).f := inferInstanceAs (Mono (F.map u))
  have hLim : IsLimit (KernelFork.ofι (F.map u) (map_comp_d_eq_zero F K j u hu)) := hSF.fIsKernel
  have hCyc := FK.cyclesIsKernel j (j + 1) (up_next_nat j)
  have he : (IsLimit.conePointUniqueUpToIso hLim hCyc).hom =
      FK.liftCycles (F.map u) (j + 1) (up_next_nat j) (map_comp_d_eq_zero F K j u hu) := by
    rw [← cancel_mono (FK.iCycles j), HomologicalComplex.liftCycles_i]
    exact IsLimit.conePointUniqueUpToIso_hom_comp hLim hCyc WalkingParallelPair.zero
  rw [← he]; infer_instance

private noncomputable def isoCyclesMapObj (K : CochainComplex C ℕ) (j : ℕ) {X : C} (u : X ⟶ K.X j)
    [Mono u] (hu : u ≫ K.d j (j + 1) = 0) (hu_ex : (ShortComplex.mk u (K.d j (j + 1)) hu).Exact) :
    F.obj X ≅ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).cycles j :=
  have := isIso_liftCyclesMapObj F K j u hu hu_ex
  asIso (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).liftCycles (F.map u) (j + 1)
    (up_next_nat j) (map_comp_d_eq_zero F K j u hu))

@[reassoc] private lemma isoCyclesMapObj_hom_iCycles (K : CochainComplex C ℕ) (j : ℕ) {X : C}
    (u : X ⟶ K.X j) [Mono u] (hu : u ≫ K.d j (j + 1) = 0)
    (hu_ex : (ShortComplex.mk u (K.d j (j + 1)) hu).Exact) :
    (isoCyclesMapObj F K j u hu hu_ex).hom ≫
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).iCycles j = F.map u :=
  ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).liftCycles_i (F.map u) (j + 1)
    (up_next_nat j) (map_comp_d_eq_zero F K j u hu)

private lemma isoCyclesMapObj_naturality {X X' : C} (f : X ⟶ X') (j : ℕ)
    {K K' : CochainComplex C ℕ} (ψ : K ⟶ K') (u : X ⟶ K.X j) [Mono u] (hu : u ≫ K.d j (j + 1) = 0)
    (hu_ex : (ShortComplex.mk u (K.d j (j + 1)) hu).Exact) (u' : X' ⟶ K'.X j) [Mono u']
    (hu' : u' ≫ K'.d j (j + 1) = 0) (hu'_ex : (ShortComplex.mk u' (K'.d j (j + 1)) hu').Exact)
    (comm : u ≫ ψ.f j = f ≫ u') : F.map f ≫ (isoCyclesMapObj F K' j u' hu' hu'_ex).hom =
      (isoCyclesMapObj F K j u hu hu_ex).hom ≫
        HomologicalComplex.cyclesMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) j := by
  let FK' : CochainComplex C ℕ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K'
  rw [← cancel_mono (FK'.iCycles j), Category.assoc, Category.assoc,
    HomologicalComplex.cyclesMap_i, isoCyclesMapObj_hom_iCycles, isoCyclesMapObj_hom_iCycles_assoc]
  change F.map f ≫ F.map u' = F.map u ≫ F.map (ψ.f j); rw [← F.map_comp, ← F.map_comp, comm]

private lemma exact_iCycles_d (K : CochainComplex C ℕ) (j : ℕ) :
    (ShortComplex.mk (K.iCycles j) (K.d j (j + 1)) (K.iCycles_d j (j + 1))).Exact :=
  ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel j (j + 1) (up_next_nat j))

private noncomputable def degreeZeroIso (K : CochainComplex C ℕ) {M : C} (η : M ⟶ K.X 0) [Mono η]
    (hη : η ≫ K.d 0 1 = 0) (hη_ex : (ShortComplex.mk η (K.d 0 1) hη).Exact) :
    (T 0).obj M ≅ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology 0 :=
  e₀.app M ≪≫ isoCyclesMapObj F K 0 η hη hη_ex ≪≫
    CochainComplex.isoHomologyπ₀ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K)

private lemma degreeZeroIso_hom_naturality {M M' : C} (f : M ⟶ M')
    {K K' : CochainComplex C ℕ} (ψ : K ⟶ K') (η : M ⟶ K.X 0) [Mono η] (hη : η ≫ K.d 0 1 = 0)
    (hη_ex : (ShortComplex.mk η (K.d 0 1) hη).Exact) (η' : M' ⟶ K'.X 0) [Mono η']
    (hη' : η' ≫ K'.d 0 1 = 0) (hη'_ex : (ShortComplex.mk η' (K'.d 0 1) hη').Exact)
    (comm : η ≫ ψ.f 0 = f ≫ η') : (T 0).map f ≫ (degreeZeroIso T F e₀ K' η' hη' hη'_ex).hom =
      (degreeZeroIso T F e₀ K η hη hη_ex).hom ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) 0 := by
  let FK : CochainComplex C ℕ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K
  let FK' : CochainComplex C ℕ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K'
  let Fψ : FK ⟶ FK' := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ
  have hcyc := isoCyclesMapObj_naturality F f 0 ψ η hη hη_ex η' hη' hη'_ex comm
  have hπ : (CochainComplex.isoHomologyπ₀ FK).hom ≫ HomologicalComplex.homologyMap Fψ 0 =
      HomologicalComplex.cyclesMap Fψ 0 ≫ (CochainComplex.isoHomologyπ₀ FK').hom := by
    rw [← cancel_mono (CochainComplex.isoHomologyπ₀ FK').inv, Category.assoc,
      CochainComplex.isoHomologyπ₀_inv_naturality, Iso.hom_inv_id_assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  change (T 0).map f ≫ e₀.hom.app M' ≫ (isoCyclesMapObj F K' 0 η' hη' hη'_ex).hom ≫
      (CochainComplex.isoHomologyπ₀ FK').hom = (e₀.hom.app M ≫
      (isoCyclesMapObj F K 0 η hη hη_ex).hom ≫ (CochainComplex.isoHomologyπ₀ FK).hom) ≫
      HomologicalComplex.homologyMap Fψ 0
  rw [← Category.assoc ((T 0).map f), e₀.hom.naturality f, Category.assoc,
    ← Category.assoc (F.map f), hcyc, Category.assoc, Category.assoc, Category.assoc, hπ]

private lemma cokernel_desc_comp_eq_id {X₁ Y₁ Q₁ X₂ Y₂ Q₂ : C} {f₁ : X₁ ⟶ Y₁} {π₁ : Y₁ ⟶ Q₁}
    [Epi π₁] {w₁ : f₁ ≫ π₁ = 0} (hc₁ : IsColimit (CokernelCofork.ofπ π₁ w₁))
    {f₂ : X₂ ⟶ Y₂} {π₂ : Y₂ ⟶ Q₂} {w₂ : f₂ ≫ π₂ = 0}
    (hc₂ : IsColimit (CokernelCofork.ofπ π₂ w₂)) (g₁ : Y₁ ⟶ Y₂) (g₂ : Y₂ ⟶ Y₁)
    (hg : g₁ ≫ g₂ = 𝟙 Y₁) (hw₁ : f₁ ≫ g₁ ≫ π₂ = 0) (hw₂ : f₂ ≫ g₂ ≫ π₁ = 0) :
    hc₁.desc (CokernelCofork.ofπ (g₁ ≫ π₂) hw₁) ≫
      hc₂.desc (CokernelCofork.ofπ (g₂ ≫ π₁) hw₂) = 𝟙 Q₁ := by
  have hd₁ : π₁ ≫ hc₁.desc (CokernelCofork.ofπ (g₁ ≫ π₂) hw₁) = g₁ ≫ π₂ :=
    Cofork.IsColimit.π_desc hc₁
  have hd₂ : π₂ ≫ hc₂.desc (CokernelCofork.ofπ (g₂ ≫ π₁) hw₂) = g₂ ≫ π₁ :=
    Cofork.IsColimit.π_desc hc₂
  rw [← cancel_epi π₁, ← Category.assoc, hd₁, Category.assoc, hd₂, ← Category.assoc g₁, hg,
    Category.id_comp, Category.comp_id]

private noncomputable def mutualCokernelIso {X₁ Y₁ Q₁ X₂ Y₂ Q₂ : C}
    {f₁ : X₁ ⟶ Y₁} {π₁ : Y₁ ⟶ Q₁} [Epi π₁] {w₁ : f₁ ≫ π₁ = 0}
    (hc₁ : IsColimit (CokernelCofork.ofπ π₁ w₁)) {f₂ : X₂ ⟶ Y₂} {π₂ : Y₂ ⟶ Q₂} [Epi π₂]
    {w₂ : f₂ ≫ π₂ = 0} (hc₂ : IsColimit (CokernelCofork.ofπ π₂ w₂)) (eY : Y₁ ≅ Y₂)
    (hw₁ : f₁ ≫ eY.hom ≫ π₂ = 0) (hw₂ : f₂ ≫ eY.inv ≫ π₁ = 0) : Q₁ ≅ Q₂ where
  hom := hc₁.desc (CokernelCofork.ofπ (eY.hom ≫ π₂) hw₁)
  inv := hc₂.desc (CokernelCofork.ofπ (eY.inv ≫ π₁) hw₂)
  hom_inv_id := cokernel_desc_comp_eq_id hc₁ hc₂ eY.hom eY.inv eY.hom_inv_id hw₁ hw₂
  inv_hom_id := cokernel_desc_comp_eq_id hc₂ hc₁ eY.inv eY.hom eY.inv_hom_id hw₂ hw₁
end AcyclicResolutionHelpers
section AcyclicResolutionShift
variable {C : Type*} [Category* C] [Abelian C] (T : ℕ → C ⥤ C)
  (δ : ∀ {S : ShortComplex C}, S.ShortExact → ∀ i : ℕ, (T i).obj S.X₃ ⟶ (T (i + 1)).obj S.X₁)
private lemma inv_δ_naturality
    (hδ_nat : ∀ {S₁ S₂ : ShortComplex C} (φ : S₁ ⟶ S₂) (hS₁ : S₁.ShortExact)
      (hS₂ : S₂.ShortExact) (i : ℕ), δ hS₁ i ≫ (T (i + 1)).map φ.τ₁ = (T i).map φ.τ₃ ≫ δ hS₂ i)
    {S₁ S₂ : ShortComplex C} (φ : S₁ ⟶ S₂) (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (k : ℕ)
    [IsIso (δ hS₁ (k + 1))] [IsIso (δ hS₂ (k + 1))] :
    (T (k + 2)).map φ.τ₁ ≫ (asIso (δ hS₂ (k + 1))).inv =
      (asIso (δ hS₁ (k + 1))).inv ≫ (T (k + 1)).map φ.τ₃ := by
  rw [← cancel_epi (asIso (δ hS₁ (k + 1))).hom, Iso.hom_inv_id_assoc,
    ← cancel_mono (asIso (δ hS₂ (k + 1))).hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]; exact hδ_nat φ hS₁ hS₂ (k + 1)

private lemma isIso_δ_succ [∀ i, (T i).Additive]
    {hgδ_zero : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ), (T i).map S.g ≫ δ hS i = 0}
    {hδf_zero : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      δ hS i ≫ (T (i + 1)).map S.f = 0}
    (hex_gδ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      (ShortComplex.mk ((T i).map S.g) (δ hS i) (hgδ_zero hS i)).Exact)
    (hex_δf : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      (ShortComplex.mk (δ hS i) ((T (i + 1)).map S.f) (hδf_zero hS i)).Exact)
    {S : ShortComplex C} (hS : S.ShortExact) (k : ℕ)
    (h1 : IsZero ((T (k + 1)).obj S.X₂)) (h2 : IsZero ((T (k + 2)).obj S.X₂)) :
    IsIso (δ hS (k + 1)) := by
  have : (T (k + 1)).Additive := inferInstance
  have : Mono (δ hS (k + 1)) := (hex_gδ hS (k + 1)).mono_g (h1.eq_of_src _ _)
  have : Epi (δ hS (k + 1)) := (hex_δf hS (k + 1)).epi_f (h2.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi (δ hS (k + 1))

private noncomputable def dimShiftCyclesIso [∀ i, (T i).Additive]
    {hgδ_zero : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ), (T i).map S.g ≫ δ hS i = 0}
    {hδf_zero : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      δ hS i ≫ (T (i + 1)).map S.f = 0}
    (hex_gδ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      (ShortComplex.mk ((T i).map S.g) (δ hS i) (hgδ_zero hS i)).Exact)
    (hex_δf : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      (ShortComplex.mk (δ hS i) ((T (i + 1)).map S.f) (hδf_zero hS i)).Exact)
    (K : CochainComplex C ℕ) (hK : ∀ j, K.ExactAt (j + 1))
    (hT : ∀ j k, IsZero ((T (k + 1)).obj (K.X j))) :
    ∀ (m j : ℕ), (T (m + 1)).obj (K.cycles (j + 1)) ≅ (T 1).obj (K.cycles (j + m + 1))
  | 0, _ => Iso.refl _
  | m + 1, j =>
    have := isIso_δ_succ T δ hex_gδ hex_δf (K.shortExact_resolution_succ hK j) m
      (hT (j + 1) m) (hT (j + 1) (m + 1))
    (asIso (δ (K.shortExact_resolution_succ hK j) (m + 1))).symm ≪≫
      dimShiftCyclesIso hex_gδ hex_δf K hK hT m (j + 1) ≪≫ (T 1).mapIso (cyclesEqIso K (by omega))

private lemma dimShiftCyclesIso_hom_naturality [∀ i, (T i).Additive]
    {hgδ_zero : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ), (T i).map S.g ≫ δ hS i = 0}
    {hδf_zero : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      δ hS i ≫ (T (i + 1)).map S.f = 0}
    (hex_gδ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      (ShortComplex.mk ((T i).map S.g) (δ hS i) (hgδ_zero hS i)).Exact)
    (hex_δf : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      (ShortComplex.mk (δ hS i) ((T (i + 1)).map S.f) (hδf_zero hS i)).Exact)
    (hδ_nat : ∀ {S₁ S₂ : ShortComplex C} (φ : S₁ ⟶ S₂) (hS₁ : S₁.ShortExact)
      (hS₂ : S₂.ShortExact) (i : ℕ), δ hS₁ i ≫ (T (i + 1)).map φ.τ₁ = (T i).map φ.τ₃ ≫ δ hS₂ i)
    {K K' : CochainComplex C ℕ} (ψ : K ⟶ K') (hK : ∀ j, K.ExactAt (j + 1))
    (hK' : ∀ j, K'.ExactAt (j + 1)) (hT : ∀ j k, IsZero ((T (k + 1)).obj (K.X j)))
    (hT' : ∀ j k, IsZero ((T (k + 1)).obj (K'.X j))) : ∀ (m j : ℕ),
      (T (m + 1)).map (HomologicalComplex.cyclesMap ψ (j + 1)) ≫
        (dimShiftCyclesIso T δ hex_gδ hex_δf K' hK' hT' m j).hom =
      (dimShiftCyclesIso T δ hex_gδ hex_δf K hK hT m j).hom ≫
        (T 1).map (HomologicalComplex.cyclesMap ψ (j + m + 1))
  | 0, _ => by dsimp only [dimShiftCyclesIso]; simp only [Nat.add_zero, Iso.refl_hom,
      Category.comp_id, Category.id_comp]
  | m + 1, j => by
    dsimp only [dimShiftCyclesIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    have := isIso_δ_succ T δ hex_gδ hex_δf (K.shortExact_resolution_succ hK j) m
      (hT (j + 1) m) (hT (j + 1) (m + 1))
    have := isIso_δ_succ T δ hex_gδ hex_δf (K'.shortExact_resolution_succ hK' j) m
      (hT' (j + 1) m) (hT' (j + 1) (m + 1))
    let φS : ShortComplex.mk (K.iCycles (j + 1)) (K.toCycles (j + 1) (j + 2))
          (K.iCycles_toCycles _ _) ⟶ ShortComplex.mk (K'.iCycles (j + 1))
          (K'.toCycles (j + 1) (j + 2)) (K'.iCycles_toCycles _ _) :=
      { τ₁ := HomologicalComplex.cyclesMap ψ (j + 1), τ₂ := ψ.f (j + 1)
        τ₃ := HomologicalComplex.cyclesMap ψ (j + 2)
        comm₁₂ := HomologicalComplex.cyclesMap_i ψ (j + 1)
        comm₂₃ := (K.toCycles_cyclesMap ψ (j + 1) (j + 2)).symm }
    have hstep := inv_δ_naturality T δ hδ_nat φS
      (K.shortExact_resolution_succ hK j) (K'.shortExact_resolution_succ hK' j) m
    have ih := dimShiftCyclesIso_hom_naturality hex_gδ hex_δf hδ_nat ψ hK hK' hT hT' m (j + 1)
    have heq : j + 1 + m + 1 = j + (m + 1) + 1 := by omega
    have hceq : (T 1).map (HomologicalComplex.cyclesMap ψ (j + 1 + m + 1)) ≫
        (T 1).map (cyclesEqIso K' heq).hom = (T 1).map (cyclesEqIso K heq).hom ≫
          (T 1).map (HomologicalComplex.cyclesMap ψ (j + (m + 1) + 1)) := by
      rw [← (T 1).map_comp, ← (T 1).map_comp, cyclesEqIso_naturality ψ heq]
    dsimp only [φS] at hstep; rw [← Category.assoc, hstep, Category.assoc,
      ← Category.assoc ((T (m + 1)).map _), ih, Category.assoc, hceq, Category.assoc,
      Category.assoc]
end AcyclicResolutionShift
section AcyclicResolutionDegreeOne
variable {C : Type*} [Category* C] [Abelian C] (T : ℕ → C ⥤ C)
  (F : C ⥤ C) [F.Additive] [PreservesFiniteLimits F] (e₀ : T 0 ≅ F)
  (δ : ∀ {S : ShortComplex C}, S.ShortExact → ∀ i : ℕ, (T i).obj S.X₃ ⟶ (T (i + 1)).obj S.X₁)
  {hgδ_zero : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ), (T i).map S.g ≫ δ hS i = 0}
  {hδf_zero : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ), δ hS i ≫ (T (i + 1)).map S.f = 0}
  (hex_gδ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
    (ShortComplex.mk ((T i).map S.g) (δ hS i) (hgδ_zero hS i)).Exact)
  (hex_δf : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
    (ShortComplex.mk (δ hS i) ((T (i + 1)).map S.f) (hδf_zero hS i)).Exact)
private noncomputable def degreeOneStepIso (K : CochainComplex C ℕ) (j : ℕ) {A : C} (u : A ⟶ K.X j)
    [Mono u] (hu : u ≫ K.d j (j + 1) = 0) (hu_ex : (ShortComplex.mk u (K.d j (j + 1)) hu).Exact)
    (hK_j : K.ExactAt (j + 1)) (hT_van : IsZero ((T 1).obj (K.X j))) :
    (T 1).obj A ≅ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology (j + 1) := by
  let S := ShortComplex.mk u (K.toCycles j (j + 1)) (K.comp_toCycles_eq_zero (j + 1) u hu)
  have hS : S.ShortExact := K.shortExact_toCycles u hu hu_ex (by simp) hK_j
  have : Epi (δ hS 0) := (hex_δf hS 0).epi_f (hT_van.eq_of_tgt _ _)
  let FK : CochainComplex C ℕ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K
  let eZ : (T 0).obj S.X₃ ≅ FK.cycles (j + 1) := e₀.app (K.cycles (j + 1)) ≪≫
    isoCyclesMapObj F K (j + 1) (K.iCycles (j + 1)) (K.iCycles_d (j + 1) (j + 2))
      (exact_iCycles_d K (j + 1))
  have hcomm : (T 0).map S.g ≫ eZ.hom = e₀.hom.app (K.X j) ≫ FK.toCycles j (j + 1) := by
    change (T 0).map S.g ≫ e₀.hom.app S.X₃ ≫
      (isoCyclesMapObj F K (j + 1) (K.iCycles (j + 1)) (K.iCycles_d (j + 1) (j + 2)) _).hom =
      e₀.hom.app (K.X j) ≫ FK.toCycles j (j + 1)
    rw [← Category.assoc, e₀.hom.naturality S.g, Category.assoc]; congr 1
    rw [← cancel_mono (FK.iCycles (j + 1)), Category.assoc, isoCyclesMapObj_hom_iCycles,
      HomologicalComplex.toCycles_i]
    change F.map (K.toCycles j (j + 1)) ≫ F.map (K.iCycles (j + 1)) = F.map (K.d j (j + 1))
    rw [← F.map_comp, HomologicalComplex.toCycles_i]
  refine mutualCokernelIso (hex_gδ hS 0).gIsCokernel (FK.homologyIsCokernel j (j + 1) (by simp)) eZ
    (by rw [← Category.assoc, hcomm, Category.assoc, HomologicalComplex.toCycles_comp_homologyπ,
      Limits.comp_zero]) ?_
  have h1 : FK.toCycles j (j + 1) ≫ eZ.inv = e₀.inv.app (K.X j) ≫ (T 0).map S.g := by
    rw [Iso.comp_inv_eq, Category.assoc, hcomm, Iso.inv_hom_id_app_assoc]
  rw [← Category.assoc, h1, Category.assoc, hgδ_zero, Limits.comp_zero]

private lemma δ_comp_degreeOneStepIso_hom (K : CochainComplex C ℕ) (j : ℕ) {A : C} (u : A ⟶ K.X j)
    [Mono u] (hu : u ≫ K.d j (j + 1) = 0) (hu_ex : (ShortComplex.mk u (K.d j (j + 1)) hu).Exact)
    (hK_j : K.ExactAt (j + 1)) (hT_van : IsZero ((T 1).obj (K.X j))) :
    δ (K.shortExact_toCycles u hu hu_ex (by simp) hK_j) 0 ≫
      (degreeOneStepIso T F e₀ δ hex_gδ hex_δf K j u hu hu_ex hK_j hT_van).hom =
      e₀.hom.app (K.cycles (j + 1)) ≫
        (isoCyclesMapObj F K (j + 1) (K.iCycles (j + 1)) (K.iCycles_d (j + 1) (j + 2))
          (exact_iCycles_d K (j + 1))).hom ≫
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homologyπ (j + 1) := by
  have hS := K.shortExact_toCycles u hu hu_ex (by simp) hK_j
  have : Epi (δ hS 0) := (hex_δf hS 0).epi_f (hT_van.eq_of_tgt _ _)
  exact (Cofork.IsColimit.π_desc (hex_gδ hS 0).gIsCokernel).trans (Category.assoc _ _ _)

private lemma degreeOneStepIso_hom_naturality
    (hδ_nat : ∀ {S₁ S₂ : ShortComplex C} (φ : S₁ ⟶ S₂) (hS₁ : S₁.ShortExact)
      (hS₂ : S₂.ShortExact) (i : ℕ), δ hS₁ i ≫ (T (i + 1)).map φ.τ₁ = (T i).map φ.τ₃ ≫ δ hS₂ i)
    {A A' : C} (f : A ⟶ A') (j : ℕ) {K K' : CochainComplex C ℕ} (ψ : K ⟶ K') (u : A ⟶ K.X j)
    [Mono u] (hu : u ≫ K.d j (j + 1) = 0) (hu_ex : (ShortComplex.mk u (K.d j (j + 1)) hu).Exact)
    (hK_j : K.ExactAt (j + 1)) (hT_van : IsZero ((T 1).obj (K.X j))) (u' : A' ⟶ K'.X j) [Mono u']
    (hu' : u' ≫ K'.d j (j + 1) = 0) (hu'_ex : (ShortComplex.mk u' (K'.d j (j + 1)) hu').Exact)
    (hK'_j : K'.ExactAt (j + 1)) (hT'_van : IsZero ((T 1).obj (K'.X j)))
    (comm : u ≫ ψ.f j = f ≫ u') :
    (T 1).map f ≫ (degreeOneStepIso T F e₀ δ hex_gδ hex_δf K' j u' hu' hu'_ex hK'_j hT'_van).hom =
      (degreeOneStepIso T F e₀ δ hex_gδ hex_δf K j u hu hu_ex hK_j hT_van).hom ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ)
          (j + 1) := by
  let S := ShortComplex.mk u (K.toCycles j (j + 1)) (K.comp_toCycles_eq_zero (j + 1) u hu)
  let S' := ShortComplex.mk u' (K'.toCycles j (j + 1)) (K'.comp_toCycles_eq_zero (j + 1) u' hu')
  have hS : S.ShortExact := K.shortExact_toCycles u hu hu_ex (by simp) hK_j
  have hS' : S'.ShortExact := K'.shortExact_toCycles u' hu' hu'_ex (by simp) hK'_j
  have : Epi (δ hS 0) := (hex_δf hS 0).epi_f (hT_van.eq_of_tgt _ _)
  let φS : S ⟶ S' := { τ₁ := f, τ₂ := ψ.f j, τ₃ := HomologicalComplex.cyclesMap ψ (j + 1)
                       comm₁₂ := comm.symm, comm₂₃ := (K.toCycles_cyclesMap ψ j (j + 1)).symm }
  have hL := δ_comp_degreeOneStepIso_hom T F e₀ δ hex_gδ hex_δf K j u hu hu_ex hK_j hT_van
  have hR := δ_comp_degreeOneStepIso_hom T F e₀ δ hex_gδ hex_δf K' j u' hu' hu'_ex hK'_j hT'_van
  rw [← cancel_epi (δ hS 0), ← Category.assoc, hδ_nat φS hS hS' 0, Category.assoc, hR,
    ← Category.assoc (δ hS 0), hL]
  have hcyc := isoCyclesMapObj_naturality F (HomologicalComplex.cyclesMap ψ (j + 1)) (j + 1) ψ
    (K.iCycles (j + 1)) (K.iCycles_d (j + 1) (j + 2)) (exact_iCycles_d K (j + 1))
    (K'.iCycles (j + 1)) (K'.iCycles_d (j + 1) (j + 2)) (exact_iCycles_d K' (j + 1))
    (HomologicalComplex.cyclesMap_i ψ (j + 1)).symm; dsimp only [φS]
  rw [← Category.assoc ((T 0).map _), e₀.hom.naturality (HomologicalComplex.cyclesMap ψ (j + 1)),
    Category.assoc, ← Category.assoc (F.map _), hcyc, Category.assoc, Category.assoc,
    Category.assoc, HomologicalComplex.homologyπ_naturality]
end AcyclicResolutionDegreeOne
section AcyclicResolutionMain
variable {C : Type*} [Category* C] [Abelian C] (T : ℕ → C ⥤ C) [∀ i, (T i).Additive]
  (F : C ⥤ C) [F.Additive] [PreservesFiniteLimits F] (e₀ : T 0 ≅ F)
  (δ : ∀ {S : ShortComplex C}, S.ShortExact → ∀ i : ℕ, (T i).obj S.X₃ ⟶ (T (i + 1)).obj S.X₁)
  {hgδ_zero : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ), (T i).map S.g ≫ δ hS i = 0}
  {hδf_zero : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ), δ hS i ≫ (T (i + 1)).map S.f = 0}
  (hex_gδ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
    (ShortComplex.mk ((T i).map S.g) (δ hS i) (hgδ_zero hS i)).Exact)
  (hex_δf : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
    (ShortComplex.mk (δ hS i) ((T (i + 1)).map S.f) (hδf_zero hS i)).Exact)
/-- **Cohomological `δ`-functor computation from an acyclic cochain resolution.** Given additive
`(T i)_{i ≥ 0}`, left-exact additive `F` with `e₀ : T 0 ≅ F`, connecting morphisms `δ`, and an
exact resolution `0 → M →[η] K.X 0 → K.X 1 → ⋯` with `IsZero ((T (k + 1)).obj (K.X j))`, constructs
`(T i).obj M ≅ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology i`. -/
noncomputable def isoHomologyOfAcyclicResolution (K : CochainComplex C ℕ) {M : C}
    (η : M ⟶ K.X 0) [Mono η] (hη : η ≫ K.d 0 1 = 0) (hη_ex : (ShortComplex.mk η (K.d 0 1) hη).Exact)
    (hK : ∀ j, K.ExactAt (j + 1)) (hT : ∀ j k, IsZero ((T (k + 1)).obj (K.X j))) :
    ∀ i : ℕ, (T i).obj M ≅ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology i
  | 0 => degreeZeroIso T F e₀ K η hη hη_ex
  | 1 => degreeOneStepIso T F e₀ δ hex_gδ hex_δf K 0 η hη hη_ex (hK 0) (hT 0 0)
  | m + 2 =>
    have := isIso_δ_succ T δ hex_gδ hex_δf (K.shortExact_resolution_zero η hη hη_ex hK) m
      (hT 0 m) (hT 0 (m + 1))
    (asIso (δ (K.shortExact_resolution_zero η hη hη_ex hK) (m + 1))).symm ≪≫
      dimShiftCyclesIso T δ hex_gδ hex_δf K hK hT m 0 ≪≫ (T 1).mapIso (cyclesEqIso K (by omega)) ≪≫
      degreeOneStepIso T F e₀ δ hex_gδ hex_δf K (m + 1) (K.iCycles (m + 1))
        (K.iCycles_d (m + 1) (m + 2)) (exact_iCycles_d K (m + 1)) (hK (m + 1)) (hT (m + 1) 0)

/-- **Naturality of `CochainComplex.isoHomologyOfAcyclicResolution`** along `(f, ψ)`. -/
@[reassoc] theorem isoHomologyOfAcyclicResolution_hom_naturality
    (hδ_nat : ∀ {S₁ S₂ : ShortComplex C} (φ : S₁ ⟶ S₂) (hS₁ : S₁.ShortExact)
      (hS₂ : S₂.ShortExact) (i : ℕ), δ hS₁ i ≫ (T (i + 1)).map φ.τ₁ = (T i).map φ.τ₃ ≫ δ hS₂ i)
    {M M' : C} (f : M ⟶ M') {K K' : CochainComplex C ℕ} (ψ : K ⟶ K')
    (η : M ⟶ K.X 0) [Mono η] (hη : η ≫ K.d 0 1 = 0) (hη_ex : (ShortComplex.mk η (K.d 0 1) hη).Exact)
    (hK : ∀ j, K.ExactAt (j + 1)) (hT : ∀ j k, IsZero ((T (k + 1)).obj (K.X j)))
    (η' : M' ⟶ K'.X 0) [Mono η'] (hη' : η' ≫ K'.d 0 1 = 0)
    (hη'_ex : (ShortComplex.mk η' (K'.d 0 1) hη').Exact) (hK' : ∀ j, K'.ExactAt (j + 1))
    (hT' : ∀ j k, IsZero ((T (k + 1)).obj (K'.X j))) (comm : η ≫ ψ.f 0 = f ≫ η') (i : ℕ) :
    (T i).map f ≫ (isoHomologyOfAcyclicResolution T F e₀ δ hex_gδ hex_δf
      K' η' hη' hη'_ex hK' hT' i).hom = (isoHomologyOfAcyclicResolution T F e₀ δ hex_gδ hex_δf
        K η hη hη_ex hK hT i).hom ≫
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) i := by
  rcases i with _ | _ | m
  · dsimp only [isoHomologyOfAcyclicResolution]
    exact degreeZeroIso_hom_naturality T F e₀ f ψ η hη hη_ex η' hη' hη'_ex comm
  · dsimp only [isoHomologyOfAcyclicResolution]
    exact degreeOneStepIso_hom_naturality T F e₀ δ hex_gδ hex_δf hδ_nat f 0 ψ η hη hη_ex (hK 0)
      (hT 0 0) η' hη' hη'_ex (hK' 0) (hT' 0 0) comm
  · dsimp only [isoHomologyOfAcyclicResolution, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    have := isIso_δ_succ T δ hex_gδ hex_δf (K.shortExact_resolution_zero η hη hη_ex hK) m
      (hT 0 m) (hT 0 (m + 1))
    have := isIso_δ_succ T δ hex_gδ hex_δf (K'.shortExact_resolution_zero η' hη' hη'_ex hK') m
      (hT' 0 m) (hT' 0 (m + 1))
    let φ₀ : ShortComplex.mk η (K.toCycles 0 1) (K.comp_toCycles_eq_zero 1 η hη) ⟶
        ShortComplex.mk η' (K'.toCycles 0 1) (K'.comp_toCycles_eq_zero 1 η' hη') :=
      { τ₁ := f, τ₂ := ψ.f 0, τ₃ := HomologicalComplex.cyclesMap ψ 1
        comm₁₂ := comm.symm, comm₂₃ := (K.toCycles_cyclesMap ψ 0 1).symm }
    have hstep₀ := inv_δ_naturality T δ hδ_nat φ₀ (K.shortExact_resolution_zero η hη hη_ex hK)
      (K'.shortExact_resolution_zero η' hη' hη'_ex hK') m
    have hshift := dimShiftCyclesIso_hom_naturality T δ hex_gδ hex_δf hδ_nat ψ hK hK' hT hT' m 0
    have hdeg1 := degreeOneStepIso_hom_naturality T F e₀ δ hex_gδ hex_δf hδ_nat
      (HomologicalComplex.cyclesMap ψ (m + 1)) (m + 1) ψ (K.iCycles (m + 1))
      (K.iCycles_d (m + 1) (m + 2)) (exact_iCycles_d K (m + 1)) (hK (m + 1)) (hT (m + 1) 0)
      (K'.iCycles (m + 1)) (K'.iCycles_d (m + 1) (m + 2)) (exact_iCycles_d K' (m + 1))
      (hK' (m + 1)) (hT' (m + 1) 0) (HomologicalComplex.cyclesMap_i ψ (m + 1)).symm
    have heq : 0 + m + 1 = m + 1 := by omega
    have hcomm_eq : (T 1).map (HomologicalComplex.cyclesMap ψ (0 + m + 1)) ≫
        (T 1).map (cyclesEqIso K' heq).hom = (T 1).map (cyclesEqIso K heq).hom ≫
          (T 1).map (HomologicalComplex.cyclesMap ψ (m + 1)) := by
      rw [← (T 1).map_comp, ← (T 1).map_comp, cyclesEqIso_naturality ψ heq]
    dsimp only [φ₀] at hstep₀; rw [← Category.assoc, hstep₀, Category.assoc,
      ← Category.assoc ((T (m + 1)).map _), hshift, Category.assoc,
      ← Category.assoc ((T 1).map (HomologicalComplex.cyclesMap ψ (0 + m + 1))), hcomm_eq,
      Category.assoc, hdeg1, Category.assoc, Category.assoc, Category.assoc]

private lemma isoCyclesMapObj_comm {F₁ F₂ : C ⥤ C} [F₁.Additive] [PreservesFiniteLimits F₁]
    [F₂.Additive] [PreservesFiniteLimits F₂] (β : F₁ ⟶ F₂) (K : CochainComplex C ℕ) (j : ℕ)
    {X : C} (u : X ⟶ K.X j) [Mono u] (hu : u ≫ K.d j (j + 1) = 0)
    (hu_ex : (ShortComplex.mk u (K.d j (j + 1)) hu).Exact) :
    β.app X ≫ (isoCyclesMapObj F₂ K j u hu hu_ex).hom =
      (isoCyclesMapObj F₁ K j u hu hu_ex).hom ≫
        HomologicalComplex.cyclesMap ((NatTrans.mapHomologicalComplex β (ComplexShape.up ℕ)).app K)
          j := by
  let FK₂ : CochainComplex C ℕ := (F₂.mapHomologicalComplex (ComplexShape.up ℕ)).obj K
  rw [← cancel_mono (FK₂.iCycles j), Category.assoc, Category.assoc,
    HomologicalComplex.cyclesMap_i, isoCyclesMapObj_hom_iCycles, isoCyclesMapObj_hom_iCycles_assoc]
  exact (β.naturality u).symm

private lemma degreeZeroIso_hom_comm (T₁ T₂ : ℕ → C ⥤ C) (F₁ F₂ : C ⥤ C)
    [F₁.Additive] [PreservesFiniteLimits F₁] [F₂.Additive] [PreservesFiniteLimits F₂]
    (e₁ : T₁ 0 ≅ F₁) (e₂ : T₂ 0 ≅ F₂) (α : ∀ i : ℕ, T₁ i ⟶ T₂ i) (β : F₁ ⟶ F₂)
    (hα₀ : α 0 ≫ e₂.hom = e₁.hom ≫ β) (K : CochainComplex C ℕ) {M : C} (η : M ⟶ K.X 0)
    [Mono η] (hη : η ≫ K.d 0 1 = 0) (hη_ex : (ShortComplex.mk η (K.d 0 1) hη).Exact) :
    (α 0).app M ≫ (degreeZeroIso T₂ F₂ e₂ K η hη hη_ex).hom =
      (degreeZeroIso T₁ F₁ e₁ K η hη hη_ex).hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex β (ComplexShape.up ℕ)).app K) 0 := by
  let FK₁ : CochainComplex C ℕ := (F₁.mapHomologicalComplex (ComplexShape.up ℕ)).obj K
  let FK₂ : CochainComplex C ℕ := (F₂.mapHomologicalComplex (ComplexShape.up ℕ)).obj K
  let βK : FK₁ ⟶ FK₂ := (NatTrans.mapHomologicalComplex β (ComplexShape.up ℕ)).app K
  have hcyc := isoCyclesMapObj_comm β K 0 η hη hη_ex
  have hπ : (CochainComplex.isoHomologyπ₀ FK₁).hom ≫ HomologicalComplex.homologyMap βK 0 =
      HomologicalComplex.cyclesMap βK 0 ≫ (CochainComplex.isoHomologyπ₀ FK₂).hom := by
    rw [← cancel_mono (CochainComplex.isoHomologyπ₀ FK₂).inv, Category.assoc,
      CochainComplex.isoHomologyπ₀_inv_naturality, Iso.hom_inv_id_assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have h0 : (α 0).app M ≫ e₂.hom.app M = e₁.hom.app M ≫ β.app M := congrArg (·.app M) hα₀
  change (α 0).app M ≫ e₂.hom.app M ≫ (isoCyclesMapObj F₂ K 0 η hη hη_ex).hom ≫
      (CochainComplex.isoHomologyπ₀ FK₂).hom =
    (e₁.hom.app M ≫ (isoCyclesMapObj F₁ K 0 η hη hη_ex).hom ≫
      (CochainComplex.isoHomologyπ₀ FK₁).hom) ≫ HomologicalComplex.homologyMap βK 0
  rw [← Category.assoc ((α 0).app M), h0, Category.assoc, ← Category.assoc (β.app M), hcyc,
    Category.assoc, Category.assoc, Category.assoc, hπ]

private lemma degreeOneStepIso_hom_comm (T₁ T₂ : ℕ → C ⥤ C) (F₁ F₂ : C ⥤ C)
    [F₁.Additive] [PreservesFiniteLimits F₁] [F₂.Additive] [PreservesFiniteLimits F₂]
    (e₁ : T₁ 0 ≅ F₁) (e₂ : T₂ 0 ≅ F₂)
    (δ₁ : ∀ {S : ShortComplex C}, S.ShortExact → ∀ i : ℕ,
      (T₁ i).obj S.X₃ ⟶ (T₁ (i + 1)).obj S.X₁)
    (δ₂ : ∀ {S : ShortComplex C}, S.ShortExact → ∀ i : ℕ,
      (T₂ i).obj S.X₃ ⟶ (T₂ (i + 1)).obj S.X₁)
    {hgδ₁_zero : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      (T₁ i).map S.g ≫ δ₁ hS i = 0}
    {hδf₁_zero : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      δ₁ hS i ≫ (T₁ (i + 1)).map S.f = 0}
    (hex_gδ₁ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      (ShortComplex.mk ((T₁ i).map S.g) (δ₁ hS i) (hgδ₁_zero hS i)).Exact)
    (hex_δf₁ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      (ShortComplex.mk (δ₁ hS i) ((T₁ (i + 1)).map S.f) (hδf₁_zero hS i)).Exact)
    {hgδ₂_zero : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      (T₂ i).map S.g ≫ δ₂ hS i = 0}
    {hδf₂_zero : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      δ₂ hS i ≫ (T₂ (i + 1)).map S.f = 0}
    (hex_gδ₂ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      (ShortComplex.mk ((T₂ i).map S.g) (δ₂ hS i) (hgδ₂_zero hS i)).Exact)
    (hex_δf₂ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      (ShortComplex.mk (δ₂ hS i) ((T₂ (i + 1)).map S.f) (hδf₂_zero hS i)).Exact)
    (α : ∀ i : ℕ, T₁ i ⟶ T₂ i) (β : F₁ ⟶ F₂)
    (hα₀ : α 0 ≫ e₂.hom = e₁.hom ≫ β)
    (hαδ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      δ₁ hS i ≫ (α (i + 1)).app S.X₁ = (α i).app S.X₃ ≫ δ₂ hS i)
    (K : CochainComplex C ℕ) (j : ℕ) {A : C} (u : A ⟶ K.X j) [Mono u] (hu : u ≫ K.d j (j + 1) = 0)
    (hu_ex : (ShortComplex.mk u (K.d j (j + 1)) hu).Exact) (hK_j : K.ExactAt (j + 1))
    (hT₁_van : IsZero ((T₁ 1).obj (K.X j))) (hT₂_van : IsZero ((T₂ 1).obj (K.X j))) :
    (α 1).app A ≫
        (degreeOneStepIso T₂ F₂ e₂ δ₂ hex_gδ₂ hex_δf₂ K j u hu hu_ex hK_j hT₂_van).hom =
      (degreeOneStepIso T₁ F₁ e₁ δ₁ hex_gδ₁ hex_δf₁ K j u hu hu_ex hK_j hT₁_van).hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex β (ComplexShape.up ℕ)).app K) (j + 1) := by
  let hS := K.shortExact_toCycles u hu hu_ex (by simp) hK_j
  have : Epi (δ₁ hS 0) := (hex_δf₁ hS 0).epi_f (hT₁_van.eq_of_tgt _ _)
  have hL := δ_comp_degreeOneStepIso_hom T₁ F₁ e₁ δ₁ hex_gδ₁ hex_δf₁ K j u hu hu_ex hK_j hT₁_van
  have hR := δ_comp_degreeOneStepIso_hom T₂ F₂ e₂ δ₂ hex_gδ₂ hex_δf₂ K j u hu hu_ex hK_j hT₂_van
  have h0 : (α 0).app (K.cycles (j + 1)) ≫ e₂.hom.app (K.cycles (j + 1)) =
      e₁.hom.app (K.cycles (j + 1)) ≫ β.app (K.cycles (j + 1)) :=
    NatTrans.congr_app hα₀ (K.cycles (j + 1))
  have hcyc := isoCyclesMapObj_comm β K (j + 1) (K.iCycles (j + 1))
    (K.iCycles_d (j + 1) (j + 2)) (exact_iCycles_d K (j + 1))
  rw [← cancel_epi (δ₁ hS 0), ← Category.assoc, hαδ hS 0, Category.assoc, hR,
    ← Category.assoc (δ₁ hS 0), hL, ← Category.assoc ((α 0).app _), h0, Category.assoc,
    ← Category.assoc (β.app _), hcyc, Category.assoc, Category.assoc, Category.assoc,
    HomologicalComplex.homologyπ_naturality]

private lemma dimShiftCyclesIso_hom_comm (T₁ T₂ : ℕ → C ⥤ C)
    [∀ i, (T₁ i).Additive] [∀ i, (T₂ i).Additive]
    (δ₁ : ∀ {S : ShortComplex C}, S.ShortExact → ∀ i : ℕ,
      (T₁ i).obj S.X₃ ⟶ (T₁ (i + 1)).obj S.X₁)
    (δ₂ : ∀ {S : ShortComplex C}, S.ShortExact → ∀ i : ℕ,
      (T₂ i).obj S.X₃ ⟶ (T₂ (i + 1)).obj S.X₁)
    {hgδ₁_zero : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      (T₁ i).map S.g ≫ δ₁ hS i = 0}
    {hδf₁_zero : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      δ₁ hS i ≫ (T₁ (i + 1)).map S.f = 0}
    (hex_gδ₁ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      (ShortComplex.mk ((T₁ i).map S.g) (δ₁ hS i) (hgδ₁_zero hS i)).Exact)
    (hex_δf₁ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      (ShortComplex.mk (δ₁ hS i) ((T₁ (i + 1)).map S.f) (hδf₁_zero hS i)).Exact)
    {hgδ₂_zero : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      (T₂ i).map S.g ≫ δ₂ hS i = 0}
    {hδf₂_zero : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      δ₂ hS i ≫ (T₂ (i + 1)).map S.f = 0}
    (hex_gδ₂ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      (ShortComplex.mk ((T₂ i).map S.g) (δ₂ hS i) (hgδ₂_zero hS i)).Exact)
    (hex_δf₂ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      (ShortComplex.mk (δ₂ hS i) ((T₂ (i + 1)).map S.f) (hδf₂_zero hS i)).Exact)
    (α : ∀ i : ℕ, T₁ i ⟶ T₂ i)
    (hαδ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      δ₁ hS i ≫ (α (i + 1)).app S.X₁ = (α i).app S.X₃ ≫ δ₂ hS i)
    (K : CochainComplex C ℕ) (hK : ∀ j, K.ExactAt (j + 1))
    (hT₁ : ∀ j k, IsZero ((T₁ (k + 1)).obj (K.X j)))
    (hT₂ : ∀ j k, IsZero ((T₂ (k + 1)).obj (K.X j))) :
    ∀ (m j : ℕ),
      (α (m + 1)).app (K.cycles (j + 1)) ≫
          (dimShiftCyclesIso T₂ δ₂ hex_gδ₂ hex_δf₂ K hK hT₂ m j).hom =
        (dimShiftCyclesIso T₁ δ₁ hex_gδ₁ hex_δf₁ K hK hT₁ m j).hom ≫
          (α 1).app (K.cycles (j + m + 1))
  | 0, _ => by
    dsimp only [dimShiftCyclesIso]
    simp only [Nat.add_zero, Iso.refl_hom, Category.comp_id, Category.id_comp]
  | m + 1, j => by
    dsimp only [dimShiftCyclesIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    have := isIso_δ_succ T₁ δ₁ hex_gδ₁ hex_δf₁ (K.shortExact_resolution_succ hK j) m
      (hT₁ (j + 1) m) (hT₁ (j + 1) (m + 1))
    have := isIso_δ_succ T₂ δ₂ hex_gδ₂ hex_δf₂ (K.shortExact_resolution_succ hK j) m
      (hT₂ (j + 1) m) (hT₂ (j + 1) (m + 1))
    have hstep :
        (α (m + 2)).app (K.cycles (j + 1)) ≫
            (asIso (δ₂ (K.shortExact_resolution_succ hK j) (m + 1))).inv =
          (asIso (δ₁ (K.shortExact_resolution_succ hK j) (m + 1))).inv ≫
            (α (m + 1)).app (K.cycles (j + 2)) := by
      rw [← cancel_epi (asIso (δ₁ (K.shortExact_resolution_succ hK j) (m + 1))).hom,
        Iso.hom_inv_id_assoc,
        ← cancel_mono (asIso (δ₂ (K.shortExact_resolution_succ hK j) (m + 1))).hom,
        Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact hαδ (K.shortExact_resolution_succ hK j) (m + 1)
    have ih := dimShiftCyclesIso_hom_comm T₁ T₂ δ₁ δ₂ hex_gδ₁ hex_δf₁ hex_gδ₂ hex_δf₂
      α hαδ K hK hT₁ hT₂ m (j + 1)
    have heq : j + 1 + m + 1 = j + (m + 1) + 1 := by omega
    have hceq : (α 1).app (K.cycles (j + 1 + m + 1)) ≫ (T₂ 1).map (cyclesEqIso K heq).hom =
        (T₁ 1).map (cyclesEqIso K heq).hom ≫ (α 1).app (K.cycles (j + (m + 1) + 1)) :=
      ((α 1).naturality (cyclesEqIso K heq).hom).symm
    rw [← Category.assoc, hstep, Category.assoc, ← Category.assoc ((α (m + 1)).app _), ih,
      Category.assoc, hceq, Category.assoc, Category.assoc]

/-- **Compatibility of `CochainComplex.isoHomologyOfAcyclicResolution`** with any morphism of
cohomological `δ`-functors `(α, β)`. -/
@[reassoc] theorem isoHomologyOfAcyclicResolution_hom_comm
    (T₁ T₂ : ℕ → C ⥤ C) [∀ i, (T₁ i).Additive] [∀ i, (T₂ i).Additive]
    (F₁ F₂ : C ⥤ C) [F₁.Additive] [PreservesFiniteLimits F₁]
    [F₂.Additive] [PreservesFiniteLimits F₂] (e₁ : T₁ 0 ≅ F₁) (e₂ : T₂ 0 ≅ F₂)
    (δ₁ : ∀ {S : ShortComplex C}, S.ShortExact → ∀ i : ℕ,
      (T₁ i).obj S.X₃ ⟶ (T₁ (i + 1)).obj S.X₁)
    (δ₂ : ∀ {S : ShortComplex C}, S.ShortExact → ∀ i : ℕ,
      (T₂ i).obj S.X₃ ⟶ (T₂ (i + 1)).obj S.X₁)
    {hgδ₁_zero : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      (T₁ i).map S.g ≫ δ₁ hS i = 0}
    {hδf₁_zero : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      δ₁ hS i ≫ (T₁ (i + 1)).map S.f = 0}
    (hex_gδ₁ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      (ShortComplex.mk ((T₁ i).map S.g) (δ₁ hS i) (hgδ₁_zero hS i)).Exact)
    (hex_δf₁ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      (ShortComplex.mk (δ₁ hS i) ((T₁ (i + 1)).map S.f) (hδf₁_zero hS i)).Exact)
    {hgδ₂_zero : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      (T₂ i).map S.g ≫ δ₂ hS i = 0}
    {hδf₂_zero : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      δ₂ hS i ≫ (T₂ (i + 1)).map S.f = 0}
    (hex_gδ₂ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      (ShortComplex.mk ((T₂ i).map S.g) (δ₂ hS i) (hgδ₂_zero hS i)).Exact)
    (hex_δf₂ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      (ShortComplex.mk (δ₂ hS i) ((T₂ (i + 1)).map S.f) (hδf₂_zero hS i)).Exact)
    (α : ∀ i : ℕ, T₁ i ⟶ T₂ i) (β : F₁ ⟶ F₂)
    (hα₀ : α 0 ≫ e₂.hom = e₁.hom ≫ β)
    (hαδ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
      δ₁ hS i ≫ (α (i + 1)).app S.X₁ = (α i).app S.X₃ ≫ δ₂ hS i)
    (K : CochainComplex C ℕ) {M : C} (η : M ⟶ K.X 0) [Mono η] (hη : η ≫ K.d 0 1 = 0)
    (hη_ex : (ShortComplex.mk η (K.d 0 1) hη).Exact) (hK : ∀ j, K.ExactAt (j + 1))
    (hT₁ : ∀ j k, IsZero ((T₁ (k + 1)).obj (K.X j)))
    (hT₂ : ∀ j k, IsZero ((T₂ (k + 1)).obj (K.X j))) (i : ℕ) :
    (α i).app M ≫ (isoHomologyOfAcyclicResolution T₂ F₂ e₂ δ₂ hex_gδ₂ hex_δf₂
      K η hη hη_ex hK hT₂ i).hom =
      (isoHomologyOfAcyclicResolution T₁ F₁ e₁ δ₁ hex_gδ₁ hex_δf₁
        K η hη hη_ex hK hT₁ i).hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex β (ComplexShape.up ℕ)).app K) i := by
  rcases i with _ | _ | m
  · dsimp only [isoHomologyOfAcyclicResolution]
    exact degreeZeroIso_hom_comm T₁ T₂ F₁ F₂ e₁ e₂ α β hα₀ K η hη hη_ex
  · dsimp only [isoHomologyOfAcyclicResolution]
    exact degreeOneStepIso_hom_comm T₁ T₂ F₁ F₂ e₁ e₂ δ₁ δ₂ hex_gδ₁ hex_δf₁ hex_gδ₂ hex_δf₂
      α β hα₀ hαδ K 0 η hη hη_ex (hK 0) (hT₁ 0 0) (hT₂ 0 0)
  · dsimp only [isoHomologyOfAcyclicResolution, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    have := isIso_δ_succ T₁ δ₁ hex_gδ₁ hex_δf₁ (K.shortExact_resolution_zero η hη hη_ex hK) m
      (hT₁ 0 m) (hT₁ 0 (m + 1))
    have := isIso_δ_succ T₂ δ₂ hex_gδ₂ hex_δf₂ (K.shortExact_resolution_zero η hη hη_ex hK) m
      (hT₂ 0 m) (hT₂ 0 (m + 1))
    have hstep₀ :
        (α (m + 2)).app M ≫
            (asIso (δ₂ (K.shortExact_resolution_zero η hη hη_ex hK) (m + 1))).inv =
          (asIso (δ₁ (K.shortExact_resolution_zero η hη hη_ex hK) (m + 1))).inv ≫
            (α (m + 1)).app (K.cycles 1) := by
      rw [← cancel_epi (asIso (δ₁ (K.shortExact_resolution_zero η hη hη_ex hK) (m + 1))).hom,
        Iso.hom_inv_id_assoc,
        ← cancel_mono (asIso (δ₂ (K.shortExact_resolution_zero η hη hη_ex hK) (m + 1))).hom,
        Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact hαδ (K.shortExact_resolution_zero η hη hη_ex hK) (m + 1)
    have hshift := dimShiftCyclesIso_hom_comm T₁ T₂ δ₁ δ₂ hex_gδ₁ hex_δf₁ hex_gδ₂ hex_δf₂
      α hαδ K hK hT₁ hT₂ m 0
    have hdeg1 := degreeOneStepIso_hom_comm T₁ T₂ F₁ F₂ e₁ e₂ δ₁ δ₂ hex_gδ₁ hex_δf₁
      hex_gδ₂ hex_δf₂ α β hα₀ hαδ K (m + 1) (K.iCycles (m + 1))
      (K.iCycles_d (m + 1) (m + 2)) (exact_iCycles_d K (m + 1)) (hK (m + 1))
      (hT₁ (m + 1) 0) (hT₂ (m + 1) 0)
    have heq : 0 + m + 1 = m + 1 := by omega
    have hceq : (α 1).app (K.cycles (0 + m + 1)) ≫ (T₂ 1).map (cyclesEqIso K heq).hom =
        (T₁ 1).map (cyclesEqIso K heq).hom ≫ (α 1).app (K.cycles (m + 1)) :=
      ((α 1).naturality (cyclesEqIso K heq).hom).symm
    rw [← Category.assoc, hstep₀, Category.assoc, ← Category.assoc ((α (m + 1)).app _), hshift,
      Category.assoc, ← Category.assoc ((α 1).app (K.cycles (0 + m + 1))), hceq, Category.assoc,
      hdeg1, Category.assoc, Category.assoc, Category.assoc]
end AcyclicResolutionMain
end CochainComplex
namespace localCohomology
section InjectiveAndRightDerived
variable {R : Type u} [CommRing R]
/-- **Injective acyclicity in local cohomology.** Over `[CommRing R]`, `H^{i+1}_I(E) = 0` for
every `[Injective E]` in `ModuleCat.{u} R`. -/
theorem isZero_succ_of_injective (I : Ideal R) (i : ℕ) (E : ModuleCat.{u} R) [Injective E] :
    IsZero ((localCohomology I (i + 1)).obj E) :=
  isZero_obj_of_forall_subsingleton_ext I E fun _ ↦ Abelian.Ext.subsingleton_of_injective _ E i
end InjectiveAndRightDerived
end localCohomology
namespace CochainComplex
section LocalCohomologyResolution
variable {R : Type u} [CommRing R]
/-- **Computation of local cohomology from an acyclic cochain resolution** over `[CommRing R]`. -/
noncomputable def isoLocalCohomologyOfResolution (I : Ideal R)
    (K : CochainComplex (ModuleCat.{u} R) ℕ) {M : ModuleCat.{u} R} (η : M ⟶ K.X 0) [Mono η]
    (hη : η ≫ K.d 0 1 = 0) (hη_ex : (ShortComplex.mk η (K.d 0 1) hη).Exact)
    (hK : ∀ j, K.ExactAt (j + 1)) (hT : ∀ j k, IsZero ((localCohomology I (k + 1)).obj (K.X j)))
    (i : ℕ) : (localCohomology I i).obj M ≅
      ((I.powerTorsionFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology i :=
  K.isoHomologyOfAcyclicResolution (localCohomology I) I.powerTorsionFunctor
    (localCohomology.zeroIsoPowerTorsionFunctor I) (fun hS k ↦ localCohomology.δ I hS k)
    (fun hS k ↦ localCohomology.exact_map_g_δ I hS k)
    (fun hS k ↦ localCohomology.exact_δ_map_f I hS k) η hη hη_ex hK hT i

/-- **Naturality of `CochainComplex.isoLocalCohomologyOfResolution`** along resolution morphisms. -/
@[reassoc] theorem isoLocalCohomologyOfResolution_hom_naturality (I : Ideal R)
    {M M' : ModuleCat.{u} R} (f : M ⟶ M') {K K' : CochainComplex (ModuleCat.{u} R) ℕ} (ψ : K ⟶ K')
    (η : M ⟶ K.X 0) [Mono η] (hη : η ≫ K.d 0 1 = 0) (hη_ex : (ShortComplex.mk η (K.d 0 1) hη).Exact)
    (hK : ∀ j, K.ExactAt (j + 1)) (hT : ∀ j k, IsZero ((localCohomology I (k + 1)).obj (K.X j)))
    (η' : M' ⟶ K'.X 0) [Mono η'] (hη' : η' ≫ K'.d 0 1 = 0)
    (hη'_ex : (ShortComplex.mk η' (K'.d 0 1) hη').Exact) (hK' : ∀ j, K'.ExactAt (j + 1))
    (hT' : ∀ j k, IsZero ((localCohomology I (k + 1)).obj (K'.X j)))
    (comm : η ≫ ψ.f 0 = f ≫ η') (i : ℕ) : (localCohomology I i).map f ≫
      (K'.isoLocalCohomologyOfResolution I η' hη' hη'_ex hK' hT' i).hom =
      (K.isoLocalCohomologyOfResolution I η hη hη_ex hK hT i).hom ≫ HomologicalComplex.homologyMap
        ((I.powerTorsionFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) i :=
  CochainComplex.isoHomologyOfAcyclicResolution_hom_naturality (localCohomology I)
    I.powerTorsionFunctor (localCohomology.zeroIsoPowerTorsionFunctor I)
    (fun hS k ↦ localCohomology.δ I hS k) (fun hS k ↦ localCohomology.exact_map_g_δ I hS k)
    (fun hS k ↦ localCohomology.exact_δ_map_f I hS k)
    (fun φ hS₁ hS₂ k ↦ localCohomology.δ_naturality I φ hS₁ hS₂ k)
    f ψ η hη hη_ex hK hT η' hη' hη'_ex hK' hT' comm i
end LocalCohomologyResolution
end CochainComplex
namespace CategoryTheory.InjectiveResolution
variable {R : Type u} [CommRing R]
/-- **Computation of local cohomology from an injective resolution** over `[CommRing R]`. -/
noncomputable def isoLocalCohomologyObj {M : ModuleCat.{u} R} (J : InjectiveResolution M)
    (I : Ideal R) (i : ℕ) : (localCohomology I i).obj M ≅
      ((I.powerTorsionFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        J.cocomplex).homology i :=
  J.cocomplex.isoLocalCohomologyOfResolution I J.ι₀ J.ι₀_comp_d J.exact_ι₀ J.cocomplex_exactAt_succ
    (fun j k ↦ localCohomology.isZero_succ_of_injective I k (J.cocomplex.X j)) i

/-- **Naturality of `InjectiveResolution.isoLocalCohomologyObj`** along cochain lifts. -/
@[reassoc] theorem isoLocalCohomologyObj_hom_naturality {M M' : ModuleCat.{u} R} (f : M ⟶ M')
    (J : InjectiveResolution M) (J' : InjectiveResolution M') (ψ : J.cocomplex ⟶ J'.cocomplex)
    (comm : J.ι₀ ≫ ψ.f 0 = f ≫ J'.ι₀) (I : Ideal R) (i : ℕ) :
    (localCohomology I i).map f ≫ (J'.isoLocalCohomologyObj I i).hom =
      (J.isoLocalCohomologyObj I i).hom ≫ HomologicalComplex.homologyMap
        ((I.powerTorsionFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) i :=
  CochainComplex.isoLocalCohomologyOfResolution_hom_naturality I f ψ
    J.ι₀ J.ι₀_comp_d J.exact_ι₀ J.cocomplex_exactAt_succ
    (fun j k ↦ localCohomology.isZero_succ_of_injective I k (J.cocomplex.X j))
    J'.ι₀ J'.ι₀_comp_d J'.exact_ι₀ J'.cocomplex_exactAt_succ
    (fun j k ↦ localCohomology.isZero_succ_of_injective I k (J'.cocomplex.X j)) comm i

/-- **Compatibility of `InjectiveResolution.isoLocalCohomologyObj`** with
`localCohomology.isoOfSameRadical` for ideals of the same radical over a Noetherian ring. -/
@[reassoc] theorem isoLocalCohomologyObj_hom_comm_of_sameRadical [IsNoetherianRing R]
    {I K : Ideal R} (hIK : I.radical = K.radical) {M : ModuleCat.{u} R}
    (E : InjectiveResolution M) (i : ℕ) :
    (localCohomology.isoOfSameRadical hIK i).hom.app M ≫ (E.isoLocalCohomologyObj K i).hom =
      (E.isoLocalCohomologyObj I i).hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex
            (Ideal.powerTorsionFunctorIsoOfSameRadical hIK).hom (ComplexShape.up ℕ)).app
            E.cocomplex) i :=
  CochainComplex.isoHomologyOfAcyclicResolution_hom_comm
    (localCohomology I) (localCohomology K) I.powerTorsionFunctor K.powerTorsionFunctor
    (localCohomology.zeroIsoPowerTorsionFunctor I) (localCohomology.zeroIsoPowerTorsionFunctor K)
    (fun hS k ↦ localCohomology.δ I hS k) (fun hS k ↦ localCohomology.δ K hS k)
    (fun hS k ↦ localCohomology.exact_map_g_δ I hS k)
    (fun hS k ↦ localCohomology.exact_δ_map_f I hS k)
    (fun hS k ↦ localCohomology.exact_map_g_δ K hS k)
    (fun hS k ↦ localCohomology.exact_δ_map_f K hS k)
    (fun k ↦ (localCohomology.isoOfSameRadical hIK k).hom)
    (Ideal.powerTorsionFunctorIsoOfSameRadical hIK).hom
    (by
      ext X z
      apply Subtype.ext
      exact localCohomology.coe_zeroObjLinearEquiv_isoOfSameRadical hIK X z)
    (fun hS k ↦ localCohomology.δ_comp_isoOfSameRadical hIK hS k)
    E.cocomplex E.ι₀ E.ι₀_comp_d E.exact_ι₀ E.cocomplex_exactAt_succ
    (fun j k ↦ localCohomology.isZero_succ_of_injective I k (E.cocomplex.X j))
    (fun j k ↦ localCohomology.isZero_succ_of_injective K k (E.cocomplex.X j)) i
end CategoryTheory.InjectiveResolution
namespace localCohomology
section RightDerivedIso
variable {R : Type u} [CommRing R]
/-- **Equivalence of local cohomology with the right-derived functor of `I`-power torsion** over an
arbitrary commutative ring `R`: `H^i_I(-) ≅ R^i Γ_I(-)`. -/
@[expose] noncomputable def isoRightDerivedPowerTorsion (I : Ideal R) (i : ℕ) :
    localCohomology I i ≅ I.powerTorsionFunctor.rightDerived i :=
  NatIso.ofComponents (fun M ↦ (injectiveResolution M).isoLocalCohomologyObj I i ≪≫
      ((injectiveResolution M).isoRightDerivedObj I.powerTorsionFunctor i).symm)
    (fun {M N} f ↦ by
      let J := injectiveResolution M; let J' := injectiveResolution N
      let ψ := InjectiveResolution.desc f J' J
      have hιM : J.ι₀ = J.ι.f 0 := (congrArg Subtype.val J.fromSingle₀Equiv_ι).symm.trans
        (CochainComplex.fromSingle₀Equiv_apply_coe _ _ _)
      have hιN : J'.ι₀ = J'.ι.f 0 := (congrArg Subtype.val J'.fromSingle₀Equiv_ι).symm.trans
        (CochainComplex.fromSingle₀Equiv_apply_coe _ _ _)
      have comm : J.ι₀ ≫ ψ.f 0 = f ≫ J'.ι₀ := by
        rw [hιM, hιN]; exact InjectiveResolution.desc_commutes_zero f J' J
      have h1 := J.isoLocalCohomologyObj_hom_naturality f J' ψ comm I i
      let eL := J.isoLocalCohomologyObj I i; let eL' := J'.isoLocalCohomologyObj I i
      let eR : (I.powerTorsionFunctor.rightDerived i).obj M ≅
          ((I.powerTorsionFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).obj
            J.cocomplex).homology i := J.isoRightDerivedObj I.powerTorsionFunctor i
      let eR' : (I.powerTorsionFunctor.rightDerived i).obj N ≅
          ((I.powerTorsionFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).obj
            J'.cocomplex).homology i := J'.isoRightDerivedObj I.powerTorsionFunctor i
      have h2 : (I.powerTorsionFunctor.rightDerived i).map f = eR.hom ≫
          HomologicalComplex.homologyMap
            ((I.powerTorsionFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) i ≫ eR'.inv :=
        I.powerTorsionFunctor.rightDerived_map_eq i f ψ (InjectiveResolution.desc_commutes f J' J)
      change (localCohomology I i).map f ≫ eL'.hom ≫ eR'.inv =
        (eL.hom ≫ eR.inv) ≫ (I.powerTorsionFunctor.rightDerived i).map f
      rw [h2, ← Category.assoc ((localCohomology I i).map f), h1, Category.assoc, Category.assoc,
        Iso.inv_hom_id_assoc])

/-- Equational characterization of `localCohomology.isoRightDerivedPowerTorsion` on objects. -/
theorem isoRightDerivedPowerTorsion_hom_app (I : Ideal R) (i : ℕ) (M : ModuleCat.{u} R) :
    (isoRightDerivedPowerTorsion I i).hom.app M =
      ((injectiveResolution M).isoLocalCohomologyObj I i ≪≫
        ((injectiveResolution M).isoRightDerivedObj I.powerTorsionFunctor i).symm).hom := rfl
end RightDerivedIso
section NoetherianTorsionQuotient
variable {R : Type u} [CommRing R]
private lemma shortExact_submodule_mkQ {A : Type u} [AddCommGroup A] [Module R A]
    (N : Submodule R A) : (ShortComplex.mk (ModuleCat.ofHom N.subtype) (ModuleCat.ofHom N.mkQ)
      (by ext x; exact Submodule.mkQ_apply N x ▸
        (Submodule.Quotient.mk_eq_zero N).mpr x.property)).ShortExact :=
  ModuleCat.shortComplex_shortExact _
    (LinearMap.exact_subtype_mkQ N) (Submodule.injective_subtype N) (Submodule.mkQ_surjective N)

private lemma exists_shortExact_injective_of_powerTorsion_eq_top [IsNoetherianRing R]
    (I : Ideal R) (M : ModuleCat.{u} R) (hM : I.powerTorsion M = ⊤) :
    ∃ (S : ShortComplex (ModuleCat.{u} R)), S.ShortExact ∧ Nonempty (M ≅ S.X₁) ∧
      Injective S.X₂ ∧ I.powerTorsion S.X₃ = ⊤ ∧
      Function.Surjective ((localCohomology I 0).map S.g) := by
  let E_obj : ModuleCat.{u} R := Injective.under M; let ι : M ⟶ E_obj := Injective.ι M
  have hι_inj : Function.Injective ι.hom := (ModuleCat.mono_iff_injective ι).mp inferInstance
  have hEinj_cat : Injective (ModuleCat.of R E_obj) := Injective.injective_under M
  have : Module.Injective R E_obj :=
    @Module.injective_module_of_injective_object R E_obj _ _ _ hEinj_cat
  let E₀_sub : Submodule R E_obj := I.primaryComponent E_obj
  have : Module.Injective R E₀_sub := Ideal.injective_primaryComponent I
  let E₀ : ModuleCat.{u} R := ModuleCat.of R E₀_sub
  let f_lin : M →ₗ[R] E₀_sub := ι.hom.codRestrict E₀_sub fun m ↦ by
    change ι.hom m ∈ I.primaryComponent E_obj; rw [← Ideal.powerTorsion_eq_primaryComponent]
    exact I.map_powerTorsion_le ι.hom ⟨m, hM ▸ Submodule.mem_top, rfl⟩
  let N : Submodule R E₀_sub := LinearMap.range f_lin
  let eM : M ≃ₗ[R] N :=
    LinearEquiv.ofInjective f_lin fun _ _ hxy ↦ hι_inj (congrArg Subtype.val hxy)
  let S := ShortComplex.mk (ModuleCat.ofHom N.subtype) (ModuleCat.ofHom N.mkQ)
    (by ext x; exact Submodule.mkQ_apply N x ▸ (Submodule.Quotient.mk_eq_zero N).mpr x.property)
  have hE₀_pt : I.powerTorsion E₀_sub = ⊤ := (Ideal.powerTorsion_eq_primaryComponent I
    E₀_sub).trans (Ideal.primaryComponent_primaryComponent_eq_top I)
  have hQ_pt : I.powerTorsion S.X₃ = ⊤ := by
    change I.powerTorsion (E₀_sub ⧸ N) = ⊤; rw [eq_top_iff]; intro q _
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective N q
    exact I.map_powerTorsion_le N.mkQ ⟨x, hE₀_pt ▸ Submodule.mem_top, rfl⟩
  have hsurj_g : Function.Surjective ((localCohomology I 0).map S.g) := fun z ↦ by
    obtain ⟨y, hy⟩ := Submodule.mkQ_surjective N (zeroObjLinearEquiv I S.X₃ z : E₀_sub ⧸ N)
    have hy_mem : y ∈ I.powerTorsion E₀_sub := hE₀_pt ▸ Submodule.mem_top
    refine ⟨(zeroObjLinearEquiv I E₀).symm ⟨y, hy_mem⟩,
      (zeroObjLinearEquiv I S.X₃).injective (Subtype.ext ?_)⟩; rw [coe_zeroObjLinearEquiv_map]
    exact (congrArg S.g (congrArg Subtype.val
      ((zeroObjLinearEquiv I E₀).apply_symm_apply ⟨y, hy_mem⟩))).trans hy
  exact ⟨S, shortExact_submodule_mkQ N, ⟨eM.toModuleIso⟩,
    Module.injective_object_of_injective_module R E₀_sub, hQ_pt, hsurj_g⟩

/-- **Higher vanishing on `I`-power torsion modules over Noetherian rings.** If `R` is Noetherian
and `I.powerTorsion M = ⊤`, then `H^{i+1}_I(M) = 0` for all `i ≥ 0`. -/
theorem isZero_succ_of_powerTorsion_eq_top [IsNoetherianRing R] (I : Ideal R)
    (M : ModuleCat.{u} R) (hM : I.powerTorsion M = ⊤) (i : ℕ) :
    IsZero ((localCohomology I (i + 1)).obj M) := by
  induction i generalizing M with
  | zero =>
    obtain ⟨S, hS, ⟨eM⟩, _, -, hsurj_g⟩ := exists_shortExact_injective_of_powerTorsion_eq_top I M hM
    have hδ_zero : δ I hS 0 = 0 := by
      have : Epi ((localCohomology I 0).map S.g) := (ModuleCat.epi_iff_surjective _).mpr hsurj_g
      rw [← cancel_epi ((localCohomology I 0).map S.g), map_g_comp_δ, Limits.comp_zero]
    exact ((exact_δ_map_f I hS 0).isZero_X₂ hδ_zero
      ((isZero_succ_of_injective I 0 S.X₂).eq_of_tgt _ _)).of_iso ((localCohomology I 1).mapIso eM)
  | succ i ih =>
    obtain ⟨S, hS, ⟨eM⟩, _, hQ_pt, -⟩ := exists_shortExact_injective_of_powerTorsion_eq_top I M hM
    exact ((exact_δ_map_f I hS (i + 1)).isZero_of_both_isZero (ih S.X₃ hQ_pt)
      (isZero_succ_of_injective I (i + 1) S.X₂)).of_iso ((localCohomology I (i + 2)).mapIso eM)

/-- Over a Noetherian ring `R`, `H^0_I(M ⧸ Γ_I(M)) = 0` for every `R`-module `M`. -/
theorem isZero_zero_quotient_powerTorsion [IsNoetherianRing R] (I : Ideal R)
    (M : Type u) [AddCommGroup M] [Module R M] :
    IsZero ((localCohomology I 0).obj (ModuleCat.of R (M ⧸ I.powerTorsion M))) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  have hbot : I.powerTorsion (M ⧸ I.powerTorsion M) = ⊥ := by
    rw [Ideal.powerTorsion_eq_primaryComponent (I := I) (M := M),
      Ideal.powerTorsion_eq_primaryComponent]
    exact Ideal.primaryComponent_quotient_primaryComponent (IsNoetherian.noetherian I)
  have : Subsingleton (I.powerTorsion (M ⧸ I.powerTorsion M)) := hbot ▸ inferInstance
  exact (zeroObjLinearEquiv I (ModuleCat.of R (M ⧸ I.powerTorsion M))).toEquiv.subsingleton

/-- Over a Noetherian ring `R`, `M → M ⧸ Γ_I(M)` induces an isomorphism `H^{i+1}_I(M) ⟶
H^{i+1}_I(M ⧸ Γ_I(M))` in every degree `i ≥ 0`. -/
theorem isIso_map_mkQ_powerTorsion_succ [IsNoetherianRing R] (I : Ideal R)
    (M : Type u) [AddCommGroup M] [Module R M] (i : ℕ) :
    IsIso ((localCohomology I (i + 1)).map (ModuleCat.ofHom (I.powerTorsion M).mkQ)) := by
  let P := I.powerTorsion M
  let S := ShortComplex.mk (ModuleCat.ofHom P.subtype) (ModuleCat.ofHom P.mkQ)
    (by ext x; exact Submodule.mkQ_apply P x ▸ (Submodule.Quotient.mk_eq_zero P).mpr x.property)
  have hS : S.ShortExact := shortExact_submodule_mkQ P
  have hpt : I.powerTorsion S.X₁ = ⊤ := by
    change I.powerTorsion (I.powerTorsion M) = ⊤
    rw [Ideal.powerTorsion_eq_primaryComponent (I := I) (M := M),
      Ideal.powerTorsion_eq_primaryComponent]
    exact Ideal.primaryComponent_primaryComponent_eq_top I
  have : Mono ((localCohomology I (i + 1)).map S.g) := (exact_map_f_map_g I hS (i + 1)).mono_g
    ((isZero_succ_of_powerTorsion_eq_top I S.X₁ hpt i).eq_of_src _ _)
  have : Epi ((localCohomology I (i + 1)).map S.g) := (exact_map_g_δ I hS (i + 1)).epi_f
    ((isZero_succ_of_powerTorsion_eq_top I S.X₁ hpt (i + 1)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((localCohomology I (i + 1)).map S.g)

/-- Bundled isomorphism `H^{i+1}_I(M) ≅ H^{i+1}_I(M ⧸ Γ_I(M))` over `[IsNoetherianRing R]`. -/
@[expose] noncomputable def quotientPowerTorsionIsoSucc [IsNoetherianRing R] (I : Ideal R)
    (M : Type u) [AddCommGroup M] [Module R M] (i : ℕ) :
    (localCohomology I (i + 1)).obj (ModuleCat.of R M) ≅
      (localCohomology I (i + 1)).obj (ModuleCat.of R (M ⧸ I.powerTorsion M)) :=
  have := isIso_map_mkQ_powerTorsion_succ I M i
  asIso ((localCohomology I (i + 1)).map (ModuleCat.ofHom (I.powerTorsion M).mkQ))

/-- Forward morphism of `localCohomology.quotientPowerTorsionIsoSucc` is the map induced by
`(I.powerTorsion M).mkQ`. -/
@[simp] theorem quotientPowerTorsionIsoSucc_hom [IsNoetherianRing R] (I : Ideal R)
    (M : Type u) [AddCommGroup M] [Module R M] (i : ℕ) : (quotientPowerTorsionIsoSucc I M i).hom =
      (localCohomology I (i + 1)).map (ModuleCat.ofHom (I.powerTorsion M).mkQ) := rfl

/-- Bundled `R`-linear equivalence `H^{i+1}_I(M) ≃ₗ[R] H^{i+1}_I(M ⧸ Γ_I(M))`. -/
@[expose] noncomputable def quotientPowerTorsionSuccLinearEquiv [IsNoetherianRing R] (I : Ideal R)
    (M : Type u) [AddCommGroup M] [Module R M] (i : ℕ) :
    ((localCohomology I (i + 1)).obj (ModuleCat.of R M)) ≃ₗ[R]
      ((localCohomology I (i + 1)).obj (ModuleCat.of R (M ⧸ I.powerTorsion M))) :=
  (quotientPowerTorsionIsoSucc I M i).toLinearEquiv

/-- Pointwise evaluation of `localCohomology.quotientPowerTorsionSuccLinearEquiv` agrees with the
map induced by `(I.powerTorsion M).mkQ`. -/
@[simp] theorem quotientPowerTorsionSuccLinearEquiv_apply [IsNoetherianRing R] (I : Ideal R)
    (M : Type u) [AddCommGroup M] [Module R M] (i : ℕ)
    (z : (localCohomology I (i + 1)).obj (ModuleCat.of R M)) :
    quotientPowerTorsionSuccLinearEquiv I M i z =
      ((localCohomology I (i + 1)).map (ModuleCat.ofHom (I.powerTorsion M).mkQ)) z := rfl

/-- **Artinian higher vanishing.** If `I ≤ Ring.jacobson R` over `[IsArtinianRing R]`, then
`H^{i+1}_I(M) = 0` for every `i ≥ 0` and every `R`-module `M`. -/
theorem isZero_succ_of_le_jacobson_of_isArtinianRing [IsArtinianRing R] {I : Ideal R}
    (hI : I ≤ Ring.jacobson R) (i : ℕ) (M : ModuleCat.{u} R) :
    IsZero ((localCohomology I (i + 1)).obj M) := by
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson R; have hpt : I.powerTorsion M = ⊤ := by
    rw [eq_top_iff]; intro m _; refine Ideal.mem_powerTorsion_iff.mpr ⟨n, fun a ha ↦ ?_⟩
    have ha0 : a ∈ (⊥ : Ideal R) := by
      rw [← Ideal.zero_eq_bot, ← hn]; exact Ideal.pow_right_mono hI n ha
    rw [Ideal.mem_bot.mp ha0, zero_smul]
  exact isZero_succ_of_powerTorsion_eq_top I M hpt i

/-- Over an Artinian local ring `(R, 𝔪)`, if `I ≤ 𝔪`, then `H^{i+1}_I(M) = 0` for all `i ≥ 0`. -/
theorem isZero_succ_of_le_maximalIdeal_of_isArtinianRing [IsLocalRing R] [IsArtinianRing R]
    {I : Ideal R} (hI : I ≤ IsLocalRing.maximalIdeal R) (i : ℕ) (M : ModuleCat.{u} R) :
    IsZero ((localCohomology I (i + 1)).obj M) := isZero_succ_of_le_jacobson_of_isArtinianRing
    (hI.trans (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge) i M
end NoetherianTorsionQuotient
section ArithmeticWitnesses
/-- Over `ℤ` at `(2)`, `H^{i+1}_{(2)}(ℤ ⧸ (4)) = 0` for all `i ≥ 0` (contrasting with
`localCohomology.nontrivial_zero_span_two_quotient_four_int` in degree `0`). -/
theorem isZero_succ_span_two_quotient_four_int (i : ℕ) :
    IsZero ((localCohomology (Ideal.span {(2 : ℤ)}) (i + 1)).obj
      (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(4 : ℤ)}))) :=
  isZero_succ_of_powerTorsion_eq_top (Ideal.span {(2 : ℤ)})
    (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(4 : ℤ)})) Ideal.powerTorsion_span_two_quotient_four_int i

/-- Over `ℤ` at `(2)`, `H^i_{(2)}(ℚ) = 0` for all `i ≥ 0` (contrasting with
`localCohomology.nontrivial_one_span_two_int` on `ℤ`). -/
theorem isZero_span_two_rat (i : ℕ) :
    IsZero ((localCohomology (Ideal.span {(2 : ℤ)}) i).obj (ModuleCat.of ℤ ℚ)) := by
  refine isZero_of_bijective_smul (f := (2 : ℤ))
    (Ideal.le_radical (Ideal.mem_span_singleton_self (2 : ℤ))) (ModuleCat.of ℤ ℚ) ?_ i
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨y / 2, ?_⟩⟩
  · change (2 : ℤ) • x = (2 : ℤ) • y at hxy; rw [zsmul_eq_mul, zsmul_eq_mul] at hxy
    exact mul_left_cancel₀ (by norm_num : ((2 : ℤ) : ℚ) ≠ 0) hxy
  · change (2 : ℤ) • (y / 2) = y; rw [zsmul_eq_mul]; ring
end ArithmeticWitnesses
end localCohomology
