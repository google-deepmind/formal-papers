module

public import PaperLib.RingTheory.LocalCohomology.Cech
public import PaperLib.RingTheory.LocalCohomology.RightDerived

import PaperLib.RingTheory.LocalCohomology.Principal
import Mathlib.Data.Finset.Sort
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Order Embeddings, Inductive Splitting, and the Grothendieck–Čech Isomorphism

Establishes order-embedding functoriality and order-isomorphism invariance of the ordered algebraic
Čech complex `localCohomology.cechComplex` and Čech cohomology `localCohomology.cechCohomology`,
constructs the inductive mapping-cocone splitting short exact sequence on `Fin (r + 1)`, proves
Noetherian injective Čech acyclicity, and establishes the Grothendieck–Čech natural isomorphism
`localCohomology I i ≅ cechCohomology f i` over Noetherian commutative rings together with
arithmetic witnesses over `ℤ`.

## Main declarations

- `localCohomology.cechEmbedCochain`, `localCohomology.cechEmbedCochain_apply`,
  `localCohomology.cechEmbedMap`, `localCohomology.cechEmbedCohomology`,
  `localCohomology.cechEmbedCohomology_δ_naturality`, `localCohomology.cechEmbedMap_refl`,
  `localCohomology.cechEmbedMap_comp`, `localCohomology.cechComplexOrderIso`,
  `localCohomology.cechCohomologyOrderIso`: restriction along order embeddings and order
  isomorphism invariance.
- `localCohomology.cechSuccShift`, `localCohomology.isZero_cechSuccShift_homology_zero`,
  `localCohomology.cechSuccShiftHomologyIso`, `localCohomology.cechLastInl`,
  `localCohomology.cechLastProj`, `localCohomology.cechLastInl_comp_cechLastProj`,
  `localCohomology.cechLastShortExact`, `localCohomology.cechLast_δ_zero`: inductive splitting of
  Čech complexes on `Fin (r + 1)` and identification of its degree-zero connecting map.
- `Module.Injective.localizedModule_powers`,
  `localCohomology.isZero_cechCohomology_succ_of_injective`: injectivity of away localizations of
  Noetherian injectives and Noetherian injective Čech acyclicity.
- `localCohomology.cechIsoHomologyInjectiveResolution`, `localCohomology.isoCech`,
  `localCohomology.isoCechOfSameRadical`, `localCohomology.isoCechOfSpanEq`,
  `localCohomology.cechLinearEquiv`, `localCohomology.localCohomologyObjEquivCech`: the
  Grothendieck–Čech comparison isomorphism and `R`-linear equivalences.
- `localCohomology.nontrivial_cechCohomology_one_two_int`,
  `localCohomology.isZero_cechCohomology_two_two_int`: arithmetic witnesses on `ℤ` at `![2]`.

## References

* Majid Eghbali, *A note on the Annihilator of local cohomology modules in characteristic zero*,
  arXiv:1501.00718 (2015) (source licensed under CC BY 3.0).
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace localCohomology

/-! ### 1. Order-embedding functoriality and order-isomorphism invariance -/

section OrderEmbeddingFunctoriality

variable {R : Type u} [CommRing R]

/-- Product invariance under `Finset.map` along an order embedding. -/
theorem cechProd_map_orderEmbedding {J₁ J₂ : Type*} [Preorder J₁] [Preorder J₂]
    (f : J₂ → R) (e : J₁ ↪o J₂) (T : Finset J₁) :
    cechProd f (T.map e.toEmbedding) = cechProd (f ∘ e) T := by
  rw [cechProd_def, cechProd_def, Finset.prod_map]; rfl

private lemma map_orderEmbedding_erase {J₁ J₂ : Type*} [Preorder J₁] [Preorder J₂]
    [DecidableEq J₁] [DecidableEq J₂] (e : J₁ ↪o J₂) (T : Finset J₁) (j : J₁) :
    (T.map e.toEmbedding).erase (e j) = (T.erase j).map e.toEmbedding := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_map, RelEmbedding.coe_toEmbedding]
  refine ⟨fun ⟨hne, k, hkT, hkx⟩ ↦ ⟨k, ⟨fun hkj ↦ hne (hkx ▸ congrArg e hkj), hkT⟩, hkx⟩,
    fun ⟨k, ⟨hkj, hkT⟩, hkx⟩ ↦ ⟨fun hx ↦ hkj (e.injective (hkx.trans hx)), k, hkT, hkx⟩⟩

private lemma cechSignExp_map_orderEmbedding {J₁ J₂ : Type*} [LinearOrder J₁] [LinearOrder J₂]
    (e : J₁ ↪o J₂) (T : Finset J₁) (j : J₁) :
    cechSignExp (T.map e.toEmbedding) (e j) = cechSignExp T j := by
  rw [cechSignExp_def, cechSignExp_def]
  have hfilt : (T.map e.toEmbedding).filter (· < e j) = (T.filter (· < j)).map e.toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨⟨k, hkT, hkx⟩, hlt⟩ ↦ ⟨k, ⟨hkT, e.lt_iff_lt.mp (hkx ▸ hlt)⟩, hkx⟩,
      fun ⟨k, ⟨hkT, hkj⟩, hkx⟩ ↦ ⟨⟨k, hkT, hkx⟩, hkx ▸ e.lt_iff_lt.mpr hkj⟩⟩
  rw [hfilt, Finset.card_map]

private noncomputable def cechMapOfEq {J₁ J₂ : Type*} {f₁ : J₁ → R} {f₂ : J₂ → R}
    {S₁ : Finset J₁} {S₂ : Finset J₂} (hprod : cechProd f₁ S₁ = cechProd f₂ S₂)
    (M : Type u) [AddCommGroup M] [Module R M] :
    LocalizedModule (cechSubmonoid f₁ S₁) M →ₗ[R] LocalizedModule (cechSubmonoid f₂ S₂) M :=
  LocalizedModule.awayMapOfDvd (dvd_of_eq hprod) M

private lemma cechMapOfEq_mkLinearMap {J₁ J₂ : Type*} {f₁ : J₁ → R} {f₂ : J₂ → R}
    {S₁ : Finset J₁} {S₂ : Finset J₂} (hprod : cechProd f₁ S₁ = cechProd f₂ S₂)
    (M : Type u) [AddCommGroup M] [Module R M] (m : M) :
    cechMapOfEq hprod M (LocalizedModule.mkLinearMap (cechSubmonoid f₁ S₁) M m) =
      LocalizedModule.mkLinearMap (cechSubmonoid f₂ S₂) M m := by
  have h : ∀ (A B : Submonoid R) (hA : A = Submonoid.powers (cechProd f₁ S₁))
      (hB : B = Submonoid.powers (cechProd f₂ S₂)),
      (hA.symm ▸ hB.symm ▸ LocalizedModule.awayMapOfDvd (dvd_of_eq hprod) M :
        LocalizedModule A M →ₗ[R] LocalizedModule B M) (LocalizedModule.mkLinearMap A M m) =
        LocalizedModule.mkLinearMap B M m := by
    rintro _ _ rfl rfl; exact LocalizedModule.awayMapOfDvd_mkLinearMap (dvd_of_eq hprod) M m
  exact h _ _ (cechSubmonoid_def f₁ S₁) (cechSubmonoid_def f₂ S₂)

private lemma cechMapOfEq_refl {J : Type} {f : J → R} {S : Finset J}
    (hprod : cechProd f S = cechProd f S) (M : Type u) [AddCommGroup M] [Module R M]
    (x : LocalizedModule (cechSubmonoid f S) M) :
    cechMapOfEq hprod M x = x :=
  LinearMap.congr_fun (LocalizedModule.awayMapOfDvd_refl _ M) x

private lemma cechMapOfEq_cechMapOfEq {J₁ J₂ J₃ : Type} {f₁ : J₁ → R} {f₂ : J₂ → R}
    {f₃ : J₃ → R} {S₁ : Finset J₁} {S₂ : Finset J₂} {S₃ : Finset J₃}
    (h₁₂ : cechProd f₁ S₁ = cechProd f₂ S₂) (h₂₃ : cechProd f₂ S₂ = cechProd f₃ S₃)
    (M : Type u) [AddCommGroup M] [Module R M]
    (x : LocalizedModule (cechSubmonoid f₁ S₁) M) :
    cechMapOfEq h₂₃ M (cechMapOfEq h₁₂ M x) = cechMapOfEq (h₁₂.trans h₂₃) M x :=
  LocalizedModule.awayMapOfDvd_awayMapOfDvd _ _ M x

private lemma map_cechMapOfEq {J₁ J₂ : Type} {f₁ : J₁ → R} {f₂ : J₂ → R}
    {S₁ : Finset J₁} {S₂ : Finset J₂} (hprod : cechProd f₁ S₁ = cechProd f₂ S₂)
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M →ₗ[R] N) (x : LocalizedModule (cechSubmonoid f₁ S₁) M) :
    LocalizedModule.map (cechSubmonoid f₂ S₂) φ (cechMapOfEq hprod M x) =
      cechMapOfEq hprod N (LocalizedModule.map (cechSubmonoid f₁ S₁) φ x) := by
  have h : ∀ (A B : Submonoid R) (hA : A = Submonoid.powers (cechProd f₁ S₁))
      (hB : B = Submonoid.powers (cechProd f₂ S₂)) (y : LocalizedModule A M),
      LocalizedModule.map B φ
        ((hA.symm ▸ hB.symm ▸ LocalizedModule.awayMapOfDvd (dvd_of_eq hprod) M :
          LocalizedModule A M →ₗ[R] LocalizedModule B M) y) =
        (hA.symm ▸ hB.symm ▸ LocalizedModule.awayMapOfDvd (dvd_of_eq hprod) N :
          LocalizedModule A N →ₗ[R] LocalizedModule B N) (LocalizedModule.map A φ y) := by
    rintro _ _ rfl rfl y; exact LocalizedModule.map_awayMapOfDvd (dvd_of_eq hprod) φ y
  exact h _ _ (cechSubmonoid_def f₁ S₁) (cechSubmonoid_def f₂ S₂) x

private lemma cechMapOfEq_cechTransition {J₁ J₂ : Type} {f₁ : J₁ → R} {f₂ : J₂ → R}
    {T₁ S₁ : Finset J₁} {T₂ S₂ : Finset J₂} (h₁ : T₁ ⊆ S₁) (h₂ : T₂ ⊆ S₂)
    (hT : cechProd f₁ T₁ = cechProd f₂ T₂) (hS : cechProd f₁ S₁ = cechProd f₂ S₂)
    (M : Type u) [AddCommGroup M] [Module R M]
    (x : LocalizedModule (cechSubmonoid f₁ T₁) M) :
    cechMapOfEq hS M (cechTransition f₁ h₁ M x) =
      cechTransition f₂ h₂ M (cechMapOfEq hT M x) := by
  have hlhs : cechMapOfEq hS M (cechTransition f₁ h₁ M x) =
      LocalizedModule.awayMapOfDvd
        ((cechProd_dvd_of_subset f₁ h₁).trans (dvd_of_eq hS)) M x := by
    dsimp only [cechMapOfEq]
    rw [cechTransition_def]
    exact LocalizedModule.awayMapOfDvd_awayMapOfDvd _ _ M x
  have hrhs : cechTransition f₂ h₂ M (cechMapOfEq hT M x) =
      LocalizedModule.awayMapOfDvd
        ((dvd_of_eq hT).trans (cechProd_dvd_of_subset f₂ h₂)) M x := by
    dsimp only [cechMapOfEq]
    rw [cechTransition_def]
    exact LocalizedModule.awayMapOfDvd_awayMapOfDvd _ _ M x
  exact hlhs.trans hrhs.symm

private lemma cechMapOfEq_cech_eq {J : Type} (f : J → R)
    {S₁ S₂ : Finset J} (hS : S₁ = S₂) (hprod : cechProd f S₁ = cechProd f S₂)
    (M : Type u) [AddCommGroup M] [Module R M] {p : ℕ} (h₁ : S₁.card = p) (h₂ : S₂.card = p)
    (c : CechCochain f M p) :
    cechMapOfEq hprod M (c ⟨S₁, h₁⟩) = c ⟨S₂, h₂⟩ := by
  subst hS
  exact cechMapOfEq_refl hprod M (c ⟨S₁, h₁⟩)

private lemma cechMapOfEq_cech_target {J₁ J₂ : Type} {f₁ : J₁ → R} {f₂ : J₂ → R}
    {S₁ S₂ : Finset J₁} {T : Finset J₂} (hS : S₁ = S₂)
    (hp₁ : cechProd f₁ S₁ = cechProd f₂ T) (hp₂ : cechProd f₂ T = cechProd f₁ S₂)
    (M : Type u) [AddCommGroup M] [Module R M] {p : ℕ}
    (h₁ : S₁.card = p) (h₂ : S₂.card = p) (c : CechCochain f₁ M p) :
    cechMapOfEq hp₂ M (cechMapOfEq hp₁ M (c ⟨S₁, h₁⟩)) = c ⟨S₂, h₂⟩ := by
  rw [cechMapOfEq_cechMapOfEq]
  exact cechMapOfEq_cech_eq f₁ hS (hp₁.trans hp₂) M h₁ h₂ c

private lemma cechMapOfEq_cech_congr {J₁ J₂ : Type} {f₁ : J₁ → R} {f₂ : J₂ → R}
    {S₁ S₂ : Finset J₁} {T : Finset J₂} (hS : S₁ = S₂)
    (hp₁ : cechProd f₁ S₁ = cechProd f₂ T) (hp₂ : cechProd f₁ S₂ = cechProd f₂ T)
    (M : Type u) [AddCommGroup M] [Module R M] {p : ℕ}
    (h₁ : S₁.card = p) (h₂ : S₂.card = p) (c : CechCochain f₁ M p) :
    cechMapOfEq hp₁ M (c ⟨S₁, h₁⟩) = cechMapOfEq hp₂ M (c ⟨S₂, h₂⟩) := by
  subst hS; rfl

private lemma cechCochain_eq_of_eq {J : Type} {f : J → R} {M : Type u}
    [AddCommGroup M] [Module R M] {p : ℕ} {c₁ c₂ : CechCochain f M p}
    {S₁ S₂ : Finset J} (hS : S₁ = S₂) (h₁ : S₁.card = p) (h₂ : S₂.card = p)
    (heq : c₁ ⟨S₁, h₁⟩ = c₂ ⟨S₁, h₁⟩) :
    c₁ ⟨S₂, h₂⟩ = c₂ ⟨S₂, h₂⟩ := by
  subst hS; exact heq

/-- Restriction of Čech `p`-cochains along an order embedding `e : J₁ ↪o J₂`. -/
noncomputable def cechEmbedCochain {J₁ J₂ : Type} [LinearOrder J₁] [LinearOrder J₂]
    (f : J₂ → R) (e : J₁ ↪o J₂) (M : Type u) [AddCommGroup M] [Module R M] (p : ℕ) :
    CechCochain f M p →ₗ[R] CechCochain (f ∘ e) M p where
  toFun c T :=
    LocalizedModule.awayMapOfDvd (dvd_of_eq (cechProd_map_orderEmbedding f e T.val)) M
      (c ⟨T.val.map e.toEmbedding, (Finset.card_map _).trans T.property⟩)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' r _ := funext fun _ ↦ map_smul _ r _

/-- Pointwise evaluation formula for `localCohomology.cechEmbedCochain`. -/
@[simp, grind =]
theorem cechEmbedCochain_apply {J₁ J₂ : Type} [LinearOrder J₁] [LinearOrder J₂]
    (f : J₂ → R) (e : J₁ ↪o J₂) (M : Type u) [AddCommGroup M] [Module R M] (p : ℕ)
    (c : CechCochain f M p) (T : {T : Finset J₁ // T.card = p}) :
    cechEmbedCochain f e M p c T =
      LocalizedModule.awayMapOfDvd (dvd_of_eq (cechProd_map_orderEmbedding f e T.val)) M
        (c ⟨T.val.map e.toEmbedding, (Finset.card_map _).trans T.property⟩) := by rfl

private lemma cechEmbedCochain_apply_eq {J₁ J₂ : Type} [LinearOrder J₁] [LinearOrder J₂]
    (f : J₂ → R) (e : J₁ ↪o J₂) (M : Type u) [AddCommGroup M] [Module R M] (p : ℕ)
    (c : CechCochain f M p) (T : {T : Finset J₁ // T.card = p}) :
    cechEmbedCochain f e M p c T =
      cechMapOfEq (cechProd_map_orderEmbedding f e T.val) M
        (c ⟨T.val.map e.toEmbedding, (Finset.card_map _).trans T.property⟩) := rfl

private lemma cechEmbedCochain_comp_cechDiff {J₁ J₂ : Type} [LinearOrder J₁] [LinearOrder J₂]
    (f : J₂ → R) (e : J₁ ↪o J₂) (M : Type u) [AddCommGroup M] [Module R M] (p : ℕ) :
    (cechEmbedCochain f e M (p + 1)).comp (cechDiff f M p) =
      (cechDiff (f ∘ e) M p).comp (cechEmbedCochain f e M p) := by
  refine LinearMap.ext fun c ↦ funext fun T ↦ ?_
  simp only [LinearMap.comp_apply, cechEmbedCochain_apply_eq, cechDiff_apply, map_sum, map_smul]
  let embAtt : {j // j ∈ T.val} ↪ {x // x ∈ T.val.map e.toEmbedding} :=
    ⟨fun j ↦ ⟨e j.val, Finset.mem_map_of_mem e.toEmbedding j.property⟩,
      fun _ _ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h))⟩
  have hatt : (T.val.map e.toEmbedding).attach = T.val.attach.map embAtt := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_attach, Finset.mem_map, embAtt, true_iff]
    obtain ⟨j, hjT, rfl⟩ := Finset.mem_map.mp hx
    exact ⟨⟨j, hjT⟩, trivial, rfl⟩
  rw [hatt, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ((-1 : R) ^ cechSignExp (T.val.map e.toEmbedding) (e j.val)) •
      cechMapOfEq (cechProd_map_orderEmbedding f e T.val) M
        (cechTransition f (Finset.erase_subset (e j.val) (T.val.map e.toEmbedding)) M
          (c ⟨(T.val.map e.toEmbedding).erase (e j.val), _⟩)) =
    ((-1 : R) ^ cechSignExp T.val j.val) •
      cechTransition (f ∘ e) (Finset.erase_subset j.val T.val) M
        (cechMapOfEq (cechProd_map_orderEmbedding f e (T.val.erase j.val)) M
          (c ⟨(T.val.erase j.val).map e.toEmbedding, _⟩))
  rw [cechSignExp_map_orderEmbedding e T.val j.val]
  congr 1
  have her : (T.val.map e.toEmbedding).erase (e j.val) = (T.val.erase j.val).map e.toEmbedding :=
    map_orderEmbedding_erase e T.val j.val
  have hprod_er : cechProd f ((T.val.map e.toEmbedding).erase (e j.val)) =
      cechProd (f ∘ e) (T.val.erase j.val) := by
    rw [her]; exact cechProd_map_orderEmbedding f e (T.val.erase j.val)
  rw [cechMapOfEq_cechTransition _ (Finset.erase_subset j.val T.val) hprod_er
    (cechProd_map_orderEmbedding f e T.val) M]
  congr 1
  exact cechMapOfEq_cech_congr her hprod_er _ M _ _ c

/-- Natural transformation of Čech cochain complex functors `cechComplex f ⟶ cechComplex (f ∘ e)`
induced by an order embedding `e : J₁ ↪o J₂`. -/
@[expose]
noncomputable def cechEmbedMap {J₁ J₂ : Type} [LinearOrder J₁] [LinearOrder J₂] (f : J₂ → R)
    (e : J₁ ↪o J₂) :
    cechComplex (R := R) f ⟶ cechComplex (R := R) (f ∘ e) where
  app M :=
    { f p := ModuleCat.ofHom
        (((cechComplexXEquiv (f ∘ e) M p).symm.toLinearMap.comp
          (cechEmbedCochain f e M p)).comp (cechComplexXEquiv f M p).toLinearMap)
      comm' := by
        rintro p _ rfl
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun c ↦ ?_
        have hd₁ : ∀ x, (((cechComplex (f ∘ e)).obj M).d p (p + 1)).hom
            ((cechComplexXEquiv (f ∘ e) M p).symm x) =
            (cechComplexXEquiv (f ∘ e) M (p + 1)).symm (cechDiff (f ∘ e) M p x) := fun x ↦ by
          rw [cechComplex_obj_d]; rfl
        have hd₂ : (((cechComplex f).obj M).d p (p + 1)).hom c =
            (cechComplexXEquiv f M (p + 1)).symm
              (cechDiff f M p (cechComplexXEquiv f M p c)) := by
          rw [cechComplex_obj_d]; rfl
        change (((cechComplex (f ∘ e)).obj M).d p (p + 1)).hom
            ((cechComplexXEquiv (f ∘ e) M p).symm
              (cechEmbedCochain f e M p (cechComplexXEquiv f M p c))) =
          (cechComplexXEquiv (f ∘ e) M (p + 1)).symm
            (cechEmbedCochain f e M (p + 1)
              (cechComplexXEquiv f M (p + 1)
                ((((cechComplex f).obj M).d p (p + 1)).hom c)))
        rw [hd₁, hd₂]
        apply (cechComplexXEquiv (f ∘ e) M (p + 1)).injective
        exact (LinearMap.congr_fun (cechEmbedCochain_comp_cechDiff f e M p)
          (cechComplexXEquiv f M p c)).symm }
  naturality M N φ := by
    ext p : 1; apply ModuleCat.hom_ext
    refine LinearMap.ext fun c ↦ ?_
    apply (cechComplexXEquiv (f ∘ e) N p).injective
    funext T
    let c' : CechCochain f M p := cechComplexXEquiv f M p c
    change cechEmbedCochain f e N p (cechCochainMap f φ.hom p c') T =
      cechCochainMap (f ∘ e) φ.hom p (cechEmbedCochain f e M p c') T
    simp only [cechEmbedCochain_apply_eq, cechCochainMap_apply]
    exact (map_cechMapOfEq (cechProd_map_orderEmbedding f e T.val) φ.hom _).symm

/-- Natural transformation on Čech cohomology induced by `e : J₁ ↪o J₂`. -/
@[expose]
noncomputable def cechEmbedCohomology {J₁ J₂ : Type} [LinearOrder J₁] [LinearOrder J₂]
    (f : J₂ → R) (e : J₁ ↪o J₂) (p : ℕ) :
    cechCohomology (R := R) f p ⟶ cechCohomology (R := R) (f ∘ e) p :=
  Functor.whiskerRight (cechEmbedMap f e)
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) p)

/-- Naturality of the Čech connecting morphism with respect to an order embedding `e : J₁ ↪o J₂`. -/
@[reassoc]
theorem cechEmbedCohomology_δ_naturality {J₁ J₂ : Type} [LinearOrder J₁] [LinearOrder J₂]
    (f : J₂ → R) (e : J₁ ↪o J₂) {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (p : ℕ) :
    cechδ f hS p ≫ (cechEmbedCohomology f e (p + 1)).app S.X₁ =
      (cechEmbedCohomology f e p).app S.X₃ ≫ cechδ (f ∘ e) hS p := by
  let ψ : S.map (cechComplex f) ⟶ S.map (cechComplex (f ∘ e)) :=
    { τ₁ := (cechEmbedMap f e).app S.X₁
      τ₂ := (cechEmbedMap f e).app S.X₂
      τ₃ := (cechEmbedMap f e).app S.X₃
      comm₁₂ := ((cechEmbedMap f e).naturality S.f).symm
      comm₂₃ := ((cechEmbedMap f e).naturality S.g).symm }
  rw [cechδ_def, cechδ_def]
  exact HomologicalComplex.HomologySequence.δ_naturality ψ (cechComplex_map_shortExact f hS)
    (cechComplex_map_shortExact (f ∘ e) hS) p (p + 1) rfl

/-- Restriction along the identity order embedding is the identity natural transformation. -/
@[simp]
theorem cechEmbedMap_refl {J : Type} [LinearOrder J] (f : J → R) :
    cechEmbedMap f (OrderEmbedding.id J) = 𝟙 (cechComplex f) := by
  apply NatTrans.ext; funext M
  ext p : 1; apply ModuleCat.hom_ext
  refine LinearMap.ext fun c ↦ ?_
  apply (cechComplexXEquiv f M p).injective
  funext T
  let c' : CechCochain f M p := cechComplexXEquiv f M p c
  change cechEmbedCochain f (OrderEmbedding.id J) M p c' T = c' T
  rw [cechEmbedCochain_apply_eq]
  have hmap : T.val.map (OrderEmbedding.id J).toEmbedding = T.val := by simp
  exact cechMapOfEq_cech_eq f hmap _ M _ _ c'

/-- Functoriality of restriction along composite order embeddings. -/
theorem cechEmbedMap_comp {J₁ J₂ J₃ : Type} [LinearOrder J₁] [LinearOrder J₂] [LinearOrder J₃]
    (f : J₃ → R) (e₁ : J₁ ↪o J₂) (e₂ : J₂ ↪o J₃) :
    cechEmbedMap f e₂ ≫ cechEmbedMap (f ∘ e₂) e₁ = cechEmbedMap f (e₁.comp e₂) := by
  apply NatTrans.ext; funext M
  ext p : 1; apply ModuleCat.hom_ext
  refine LinearMap.ext fun c ↦ ?_
  apply (cechComplexXEquiv (f ∘ e₁.comp e₂) M p).injective
  funext T
  let c' : CechCochain f M p := cechComplexXEquiv f M p c
  change cechEmbedCochain (f ∘ e₂) e₁ M p (cechEmbedCochain f e₂ M p c') T =
    cechEmbedCochain f (e₁.comp e₂) M p c' T
  simp only [cechEmbedCochain_apply_eq, cechMapOfEq_cechMapOfEq]
  have hmap : (T.val.map e₁.toEmbedding).map e₂.toEmbedding =
      T.val.map (e₁.comp e₂).toEmbedding := Finset.map_map _ _ _
  exact cechMapOfEq_cech_congr hmap _ _ M _ _ c'

/-- Order isomorphism invariance of `cechComplex`: `cechComplex f ≅ cechComplex (f ∘ e)` for
`e : J₁ ≃o J₂`. -/
@[expose]
noncomputable def cechComplexOrderIso {J₁ J₂ : Type} [LinearOrder J₁] [LinearOrder J₂]
    (f : J₂ → R) (e : J₁ ≃o J₂) :
    cechComplex (R := R) f ≅ cechComplex (R := R) (f ∘ e) where
  hom := cechEmbedMap f e.toOrderEmbedding
  inv := cechEmbedMap (f ∘ e.toOrderEmbedding) e.symm.toOrderEmbedding ≫
    eqToHom (congrArg cechComplex (funext fun x ↦ congrArg f (e.apply_symm_apply x)))
  hom_inv_id := by
    let η : cechComplex ((f ∘ e.toOrderEmbedding) ∘ e.symm.toOrderEmbedding) ⟶ cechComplex f :=
      eqToHom (congrArg cechComplex (funext fun x ↦ congrArg f (e.apply_symm_apply x)))
    change (cechEmbedMap f e.toOrderEmbedding ≫
        cechEmbedMap (f ∘ e.toOrderEmbedding) e.symm.toOrderEmbedding) ≫ η = 𝟙 (cechComplex f)
    rw [cechEmbedMap_comp]
    have he : e.symm.toOrderEmbedding.comp e.toOrderEmbedding = OrderEmbedding.id J₂ := by
      ext x; exact e.apply_symm_apply x
    have hcomp : ∀ (u : J₂ ↪o J₂) (hu : u = OrderEmbedding.id J₂),
        cechEmbedMap f u ≫ eqToHom (congrArg cechComplex (by rw [hu]; rfl)) =
          𝟙 (cechComplex f) := by
      rintro u rfl
      simp [cechEmbedMap_refl]
    exact hcomp _ he
  inv_hom_id := by
    let η : cechComplex ((f ∘ e.toOrderEmbedding) ∘ e.symm.toOrderEmbedding) ⟶ cechComplex f :=
      eqToHom (congrArg cechComplex (funext fun x ↦ congrArg f (e.apply_symm_apply x)))
    have hpt : ∀ x : J₁,
        (f ∘ e.toOrderEmbedding) (e.symm.toOrderEmbedding (e.toOrderEmbedding x)) =
          (f ∘ e.toOrderEmbedding) x := fun x ↦ congrArg f (e.apply_symm_apply (e x))
    have hnat : η ≫ cechEmbedMap f e.toOrderEmbedding =
        cechEmbedMap ((f ∘ e.toOrderEmbedding) ∘ e.symm.toOrderEmbedding) e.toOrderEmbedding ≫
          eqToHom (congrArg cechComplex (funext hpt)) := by
      have hgen : ∀ (g : J₂ → R) (hg : g = f),
          eqToHom (congrArg cechComplex hg) ≫ cechEmbedMap f e.toOrderEmbedding =
            cechEmbedMap g e.toOrderEmbedding ≫
              eqToHom (congrArg cechComplex (congrArg (· ∘ e.toOrderEmbedding) hg)) := by
        rintro g rfl
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact hgen _ (funext fun x ↦ congrArg f (e.apply_symm_apply x))
    change (cechEmbedMap (f ∘ e.toOrderEmbedding) e.symm.toOrderEmbedding ≫ η) ≫
        cechEmbedMap f e.toOrderEmbedding = 𝟙 (cechComplex (f ∘ e.toOrderEmbedding))
    rw [Category.assoc, hnat, ← Category.assoc, cechEmbedMap_comp]
    have he : e.toOrderEmbedding.comp e.symm.toOrderEmbedding = OrderEmbedding.id J₁ := by
      ext x; exact e.symm_apply_apply x
    have hcomp : ∀ (u : J₁ ↪o J₁) (hu : u = OrderEmbedding.id J₁),
        cechEmbedMap (f ∘ e.toOrderEmbedding) u ≫
            eqToHom (congrArg cechComplex (by rw [hu]; rfl)) =
          𝟙 (cechComplex (f ∘ e.toOrderEmbedding)) := by
      rintro u rfl
      simp [cechEmbedMap_refl]
    exact hcomp _ he

/-- Order isomorphism invariance of `cechCohomology`:
`cechCohomology f p ≅ cechCohomology (f ∘ e) p` for `e : J₁ ≃o J₂`. -/
@[expose]
noncomputable def cechCohomologyOrderIso {J₁ J₂ : Type} [LinearOrder J₁] [LinearOrder J₂]
    (f : J₂ → R) (e : J₁ ≃o J₂) (p : ℕ) :
    cechCohomology (R := R) f p ≅ cechCohomology (R := R) (f ∘ e) p :=
  Functor.isoWhiskerRight (cechComplexOrderIso f e)
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) p)

end OrderEmbeddingFunctoriality

/-! ### 2. Inductive splitting on `Fin (r + 1)` and Noetherian injective acyclicity -/

section InductiveFinSequence

variable {R : Type u} [CommRing R]

/-- Unshifted degree-`+1` suspension of a cochain complex `K` indexed by `ℕ`, with `0` in degree
`0`, `K.X p` in degree `p + 1`, and original differentials `(K.d p (p + 1))` without sign change. -/
@[expose]
noncomputable def cechSuccShift (K : CochainComplex (ModuleCat.{u} R) ℕ) :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of
    (fun | 0 => ModuleCat.of R PUnit | p + 1 => K.X p)
    (fun | 0 => 0 | p + 1 => K.d p (p + 1))
    (fun | 0 => Limits.zero_comp | p + 1 => K.d_comp_d p (p + 1) (p + 2))

private lemma cechSuccShift_d_zero (K : CochainComplex (ModuleCat.{u} R) ℕ) :
    (cechSuccShift K).d 0 1 = 0 := by
  dsimp only [cechSuccShift]
  exact CochainComplex.of_d _ _ 0

private lemma cechSuccShift_d_succ (K : CochainComplex (ModuleCat.{u} R) ℕ) (p : ℕ) :
    (cechSuccShift K).d (p + 1) (p + 2) = K.d p (p + 1) := by
  dsimp only [cechSuccShift]
  exact CochainComplex.of_d _ _ (p + 1)

/-- `H^0(cechSuccShift K) = 0`. -/
theorem isZero_cechSuccShift_homology_zero (K : CochainComplex (ModuleCat.{u} R) ℕ) :
    IsZero ((cechSuccShift K).homology 0) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology, HomologicalComplex.exactAt_iff]
  refine ShortComplex.exact_of_isZero_X₂ _ ?_
  rw [ModuleCat.isZero_iff_subsingleton]
  change Subsingleton PUnit
  infer_instance

private noncomputable def cechSuccShiftKerEquiv (K : CochainComplex (ModuleCat.{u} R) ℕ) :
    LinearMap.ker (((cechSuccShift K).sc' 0 1 2).g.hom) ≃ₗ[R]
      LinearMap.ker ((K.sc' 0 0 1).g.hom) :=
  LinearEquiv.ofBijective
    { toFun := fun z : LinearMap.ker (((cechSuccShift K).sc' 0 1 2).g.hom) ↦
        (⟨(show K.X 0 from z.val), by
          let x : K.X 0 := z.val
          have hz : ((cechSuccShift K).d 1 2).hom x = 0 := z.property
          rw [cechSuccShift_d_succ] at hz
          exact hz⟩ : LinearMap.ker ((K.sc' 0 0 1).g.hom))
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
    ⟨fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h),
      fun z : LinearMap.ker ((K.sc' 0 0 1).g.hom) ↦
        ⟨⟨(show (cechSuccShift K).X 1 from z.val), by
          change ((cechSuccShift K).d 1 2).hom (show (cechSuccShift K).X 1 from z.val) = 0
          rw [cechSuccShift_d_succ]; exact z.property⟩, Subtype.ext rfl⟩⟩

private noncomputable def cechSuccShiftCyclesOneEquiv (K : CochainComplex (ModuleCat.{u} R) ℕ) :
    (cechSuccShift K).cycles 1 ≃ₗ[R] K.cycles 0 :=
  (((cechSuccShift K).cyclesIsoSc' 0 1 2 (by simp) (by simp)).toLinearEquiv.trans
    (((cechSuccShift K).sc' 0 1 2).moduleCatCyclesIso.toLinearEquiv)).trans
    ((cechSuccShiftKerEquiv K).trans
      ((K.sc' 0 0 1).moduleCatCyclesIso.symm.toLinearEquiv.trans
        (K.cyclesIsoSc' 0 0 1 (by simp) (by simp)).symm.toLinearEquiv))

private noncomputable def cechSuccShiftCyclesOneIso (K : CochainComplex (ModuleCat.{u} R) ℕ) :
    (cechSuccShift K).cycles 1 ≅ K.cycles 0 :=
  (cechSuccShiftCyclesOneEquiv K).toModuleIso

/-- Canonical homology shift isomorphism `(cechSuccShift K).homology (p + 1) ≅ K.homology p` for
all `p : ℕ`. -/
noncomputable def cechSuccShiftHomologyIso (K : CochainComplex (ModuleCat.{u} R) ℕ) :
    ∀ p : ℕ, (cechSuccShift K).homology (p + 1) ≅ K.homology p
  | 0 =>
    ((cechSuccShift K).isoHomologyπ 0 1 (by simp) (cechSuccShift_d_zero K)).symm ≪≫
      cechSuccShiftCyclesOneIso K ≪≫
      CochainComplex.isoHomologyπ₀ K
  | m + 1 =>
    ((cechSuccShift K).homologyIsoSc' (m + 1) (m + 2) (m + 3) (by simp) (by simp)) ≪≫
      ShortComplex.homologyMapIso
        (ShortComplex.isoMk
          (Iso.refl (K.X m) :
            ((cechSuccShift K).sc' (m + 1) (m + 2) (m + 3)).X₁ ≅ (K.sc' m (m + 1) (m + 2)).X₁)
          (Iso.refl (K.X (m + 1)) :
            ((cechSuccShift K).sc' (m + 1) (m + 2) (m + 3)).X₂ ≅ (K.sc' m (m + 1) (m + 2)).X₂)
          (Iso.refl (K.X (m + 2)) :
            ((cechSuccShift K).sc' (m + 1) (m + 2) (m + 3)).X₃ ≅ (K.sc' m (m + 1) (m + 2)).X₃)
          (by
            apply ModuleCat.hom_ext
            refine LinearMap.ext fun x ↦ ?_
            have hd := cechSuccShift_d_succ K m
            exact congrArg (fun φ : K.X m ⟶ K.X (m + 1) ↦ φ.hom x) hd.symm)
          (by
            apply ModuleCat.hom_ext
            refine LinearMap.ext fun x ↦ ?_
            have hd := cechSuccShift_d_succ K (m + 1)
            exact congrArg (fun φ : K.X (m + 1) ⟶ K.X (m + 2) ↦ φ.hom x) hd.symm)) ≪≫
      (K.homologyIsoSc' m (m + 1) (m + 2) (by simp) (by simp)).symm

private lemma cechSuccShiftHomologyIso_zero_inv_homologyπ (K : CochainComplex (ModuleCat.{u} R) ℕ)
    (z : K.cycles 0) :
    (cechSuccShiftHomologyIso K 0).inv ((K.homologyπ 0) z) =
      ((cechSuccShift K).homologyπ 1)
        ((cechSuccShift K).moduleCatCyclesMk
          (show (cechSuccShift K).X 1 from (K.iCycles 0) z) 2 (by simp) (by
            change (cechSuccShift K).d 1 2 ((K.iCycles 0) z) = 0
            rw [cechSuccShift_d_succ]
            exact K.iCycles_d_apply 0 1 z)) := by
  let L := cechSuccShift K
  let w : L.cycles 1 := L.moduleCatCyclesMk
    (show L.X 1 from (K.iCycles 0) z) 2 (by simp) (by
      change L.d 1 2 ((K.iCycles 0) z) = 0
      rw [cechSuccShift_d_succ]
      exact K.iCycles_d_apply 0 1 z)
  change ((CochainComplex.isoHomologyπ₀ K).inv ≫ (cechSuccShiftCyclesOneIso K).inv ≫
      (L.isoHomologyπ 0 1 (by simp) (cechSuccShift_d_zero K)).hom) ((K.homologyπ 0) z) =
    (L.homologyπ 1) w
  simp only [ModuleCat.comp_apply, HomologicalComplex.isoHomologyπ_hom]
  have hπ : (CochainComplex.isoHomologyπ₀ K).inv ((K.homologyπ 0) z) = z :=
    LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (CochainComplex.isoHomologyπ₀ K).hom_inv_id) z
  rw [hπ]
  congr 1
  apply L.moduleCat_iCycles_injective 1
  have hw : (L.iCycles 1) w = (show L.X 1 from (K.iCycles 0) z) :=
    L.iCycles_moduleCatCyclesMk (n := 1) _ 2 (by simp) _
  rw [hw]
  have hcyc : (L.iCycles 1) ((cechSuccShiftCyclesOneIso K).inv z) =
      (show L.X 1 from (K.iCycles 0) z) := by
    have h1 : (K.iCycles 0) ((cechSuccShiftCyclesOneIso K).hom
        ((cechSuccShiftCyclesOneIso K).inv z)) = (K.iCycles 0) z := by
      congr 1
      exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
        (cechSuccShiftCyclesOneIso K).inv_hom_id) z
    have h2 : ∀ u : L.cycles 1,
        (K.iCycles 0) ((cechSuccShiftCyclesOneIso K).hom u) =
          (show K.X 0 from (L.iCycles 1) u) := fun u ↦ by
      let i1 := (L.cyclesIsoSc' 0 1 2 (by simp) (by simp)).hom
      let i2 := (L.sc' 0 1 2).moduleCatCyclesIso.hom
      let i3 := cechSuccShiftKerEquiv K
      let i4 := (K.sc' 0 0 1).moduleCatCyclesIso.inv
      let i5 := (K.cyclesIsoSc' 0 0 1 (by simp) (by simp)).inv
      have hhom : (cechSuccShiftCyclesOneIso K).hom u = i5 (i4 (i3 (i2 (i1 u)))) := rfl
      rw [hhom]
      have ha := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
        (K.cyclesIsoSc'_inv_iCycles 0 0 1 (by simp) (by simp))) (i4 (i3 (i2 (i1 u))))
      have hb := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
        (L.cyclesIsoSc'_hom_iCycles 0 1 2 (by simp) (by simp))) u
      have hc1 : ((K.sc' 0 0 1).iCycles) (i4 (i3 (i2 (i1 u)))) = (i3 (i2 (i1 u))).val :=
        ShortComplex.moduleCatCyclesIso_inv_iCycles_apply (K.sc' 0 0 1) (i3 (i2 (i1 u)))
      have hc2 : ((i3 (i2 (i1 u))).val : K.X 0) = (show K.X 0 from (i2 (i1 u)).val) := rfl
      have hc3 : (i2 (i1 u)).val = ((L.sc' 0 1 2).iCycles) (i1 u) :=
        ShortComplex.moduleCatCyclesIso_hom_i_apply (L.sc' 0 1 2) (i1 u)
      exact ha.trans
        (hc1.trans (hc2.trans ((congrArg (fun x : L.X 1 ↦ (show K.X 0 from x)) hc3).trans hb)))
    exact (h2 _).symm.trans h1
  exact hcyc

private def eraseLastFin {r : ℕ} (S : Finset (Fin (r + 1))) : Finset (Fin r) :=
  Finset.univ.filter fun j : Fin r ↦ Fin.castSucc j ∈ S

private lemma eraseLastFin_mono {r : ℕ} {S₁ S₂ : Finset (Fin (r + 1))} (hS : S₁ ⊆ S₂) :
    eraseLastFin S₁ ⊆ eraseLastFin S₂ :=
  fun _ hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS (Finset.mem_filter.mp hj).2⟩

private lemma map_castSucc_eraseLastFin {r : ℕ} (S : Finset (Fin (r + 1))) :
    (eraseLastFin S).map Fin.castSuccOrderEmb.toEmbedding = S.erase (Fin.last r) := by
  ext x
  simp only [eraseLastFin, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding, Fin.castSuccOrderEmb_apply, Finset.mem_erase]
  refine ⟨fun ⟨j, hjS, hxj⟩ ↦ ⟨hxj ▸ Fin.castSucc_ne_last j, hxj ▸ hjS⟩, fun ⟨hne, hxS⟩ ↦ ?_⟩
  exact ⟨x.castPred hne, by rwa [Fin.castSucc_castPred], Fin.castSucc_castPred x hne⟩

private lemma insert_last_map_eraseLastFin {r : ℕ} {S : Finset (Fin (r + 1))}
    (hlast : Fin.last r ∈ S) :
    insert (Fin.last r) ((eraseLastFin S).map Fin.castSuccOrderEmb.toEmbedding) = S := by
  rw [map_castSucc_eraseLastFin, Finset.insert_erase hlast]

private lemma card_eraseLastFin {r p : ℕ} {S : Finset (Fin (r + 1))} (hS : S.card = p + 1)
    (hlast : Fin.last r ∈ S) :
    (eraseLastFin S).card = p := by
  rw [← Finset.card_map Fin.castSuccOrderEmb.toEmbedding, map_castSucc_eraseLastFin]
  exact card_erase_eq hS hlast

private lemma cechProd_eq_mul_last {r : ℕ} (f : Fin (r + 1) → R) {S : Finset (Fin (r + 1))}
    (hlast : Fin.last r ∈ S) :
    cechProd f S = cechProd (f ∘ Fin.castSucc) (eraseLastFin S) * f (Fin.last r) := by
  conv_lhs => rw [← insert_last_map_eraseLastFin hlast]
  have hnot : Fin.last r ∉ (eraseLastFin S).map Fin.castSuccOrderEmb.toEmbedding := by
    rw [map_castSucc_eraseLastFin]; exact Finset.notMem_erase _ _
  rw [cechProd_insert f hnot, mul_comm]
  congr 1
  exact cechProd_map_orderEmbedding f Fin.castSuccOrderEmb (eraseLastFin S)

private noncomputable def lastLocEquiv {r : ℕ} (f : Fin (r + 1) → R) {S : Finset (Fin (r + 1))}
    (hlast : Fin.last r ∈ S) (M : Type u) [AddCommGroup M] [Module R M] :
    LocalizedModule (cechSubmonoid f S) M ≃ₗ[R]
      LocalizedModule (cechSubmonoid (f ∘ Fin.castSucc) (eraseLastFin S))
        (LocalizedModule (Submonoid.powers (f (Fin.last r))) M) :=
  let e₁ : LocalizedModule (Submonoid.powers (cechProd f S)) M ≃ₗ[R]
      LocalizedModule
        (Submonoid.powers (cechProd (f ∘ Fin.castSucc) (eraseLastFin S) * f (Fin.last r))) M :=
    { toFun := LocalizedModule.awayMapOfDvd (dvd_of_eq (cechProd_eq_mul_last f hlast)) M
      invFun := LocalizedModule.awayMapOfDvd (dvd_of_eq (cechProd_eq_mul_last f hlast).symm) M
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun x ↦ by
        rw [LocalizedModule.awayMapOfDvd_awayMapOfDvd]
        exact LinearMap.congr_fun (LocalizedModule.awayMapOfDvd_refl _ M) x
      right_inv := fun x ↦ by
        rw [LocalizedModule.awayMapOfDvd_awayMapOfDvd]
        exact LinearMap.congr_fun (LocalizedModule.awayMapOfDvd_refl _ M) x }
  e₁.trans
    (LocalizedModule.mulAwayLinearEquiv
      (cechProd (f ∘ Fin.castSucc) (eraseLastFin S)) (f (Fin.last r)) M)

private lemma lastLocEquiv_mkLinearMap {r : ℕ} (f : Fin (r + 1) → R) {S : Finset (Fin (r + 1))}
    (hlast : Fin.last r ∈ S) (M : Type u) [AddCommGroup M] [Module R M] (m : M) :
    lastLocEquiv f hlast M (LocalizedModule.mkLinearMap (cechSubmonoid f S) M m) =
      LocalizedModule.mkLinearMap (cechSubmonoid (f ∘ Fin.castSucc) (eraseLastFin S)) _
        (LocalizedModule.mkLinearMap (Submonoid.powers (f (Fin.last r))) M m) := by
  have h : ∀ (A B : Submonoid R) (hA : A = Submonoid.powers (cechProd f S))
      (hB : B = Submonoid.powers (cechProd (f ∘ Fin.castSucc) (eraseLastFin S))),
      (hA.symm ▸ hB.symm ▸ lastLocEquiv f hlast M :
        LocalizedModule A M ≃ₗ[R]
          LocalizedModule B (LocalizedModule (Submonoid.powers (f (Fin.last r))) M))
        (LocalizedModule.mkLinearMap A M m) =
        LocalizedModule.mkLinearMap B _
          (LocalizedModule.mkLinearMap (Submonoid.powers (f (Fin.last r))) M m) := by
    rintro _ _ rfl rfl
    change (LocalizedModule.mulAwayLinearEquiv _ _ M)
        (LocalizedModule.awayMapOfDvd (dvd_of_eq (cechProd_eq_mul_last f hlast)) M
          (LocalizedModule.mkLinearMap (Submonoid.powers (cechProd f S)) M m)) =
      LocalizedModule.mkLinearMap (Submonoid.powers (cechProd (f ∘ Fin.castSucc) (eraseLastFin S)))
        (LocalizedModule (Submonoid.powers (f (Fin.last r))) M)
        (LocalizedModule.mkLinearMap (Submonoid.powers (f (Fin.last r))) M m)
    rw [LocalizedModule.awayMapOfDvd_mkLinearMap, LocalizedModule.mulAwayLinearEquiv_mkLinearMap]
    rfl
  exact h (cechSubmonoid f S) (cechSubmonoid (f ∘ Fin.castSucc) (eraseLastFin S))
    (cechSubmonoid_def f S) (cechSubmonoid_def (f ∘ Fin.castSucc) (eraseLastFin S))

private lemma lastLocEquiv_symm_cechMapOfEq {r : ℕ} (f : Fin (r + 1) → R)
    {S₁ S₂ : Finset (Fin (r + 1))} (hS : S₁ = S₂)
    (her : eraseLastFin S₁ = eraseLastFin S₂) (h₁ : Fin.last r ∈ S₁)
    (h₂ : Fin.last r ∈ S₂) (M : Type u) [AddCommGroup M] [Module R M] {p : ℕ}
    (hp₁ : S₁.card = p) (hp₂ : S₂.card = p) (c : CechCochain f M p) :
    (lastLocEquiv f h₂ M).symm
        (cechMapOfEq (congrArg (cechProd (f ∘ Fin.castSucc)) her)
          (LocalizedModule (Submonoid.powers (f (Fin.last r))) M)
          (lastLocEquiv f h₁ M (c ⟨S₁, hp₁⟩))) =
      c ⟨S₂, hp₂⟩ := by
  subst hS
  rw [cechMapOfEq_refl]
  exact (lastLocEquiv f h₂ M).symm_apply_apply (c ⟨S₁, hp₁⟩)

private lemma lastLocEquiv_symm_cechTransition {r : ℕ} (f : Fin (r + 1) → R)
    {S₁ S₂ : Finset (Fin (r + 1))} (h₁ : Fin.last r ∈ S₁) (h₂ : Fin.last r ∈ S₂)
    (hS : S₁ ⊆ S₂) (M : Type u) [AddCommGroup M] [Module R M]
    (x : LocalizedModule (cechSubmonoid (f ∘ Fin.castSucc) (eraseLastFin S₁))
      (LocalizedModule (Submonoid.powers (f (Fin.last r))) M)) :
    cechTransition f hS M ((lastLocEquiv f h₁ M).symm x) =
      (lastLocEquiv f h₂ M).symm
        (cechTransition (f ∘ Fin.castSucc) (eraseLastFin_mono hS)
          (LocalizedModule (Submonoid.powers (f (Fin.last r))) M) x) := by
  have hcomm : (lastLocEquiv f h₂ M).toLinearMap.comp (cechTransition f hS M) =
      (cechTransition (f ∘ Fin.castSucc) (eraseLastFin_mono hS)
        (LocalizedModule (Submonoid.powers (f (Fin.last r))) M)).comp
        (lastLocEquiv f h₁ M).toLinearMap := by
    let gS₂ := (LocalizedModule.mkLinearMap
        (cechSubmonoid (f ∘ Fin.castSucc) (eraseLastFin S₂))
        (LocalizedModule (Submonoid.powers (f (Fin.last r))) M)).comp
      (LocalizedModule.mkLinearMap (Submonoid.powers (f (Fin.last r))) M)
    have : IsLocalizedModule (cechSubmonoid f S₂) gS₂ := by
      dsimp only [gS₂]
      rw [cechSubmonoid_def f S₂,
        cechSubmonoid_def (f ∘ Fin.castSucc) (eraseLastFin S₂),
        cechProd_eq_mul_last f h₂]
      exact IsLocalizedModule.Away.mul _ _ M
    refine IsLocalizedModule.ext (cechSubmonoid f S₁)
      (LocalizedModule.mkLinearMap (cechSubmonoid f S₁) M)
      (fun u ↦ ?_) ?_
    · obtain ⟨n, hn⟩ :=
        (cechSubmonoid_def f S₁ ▸ u.property : u.val ∈ Submonoid.powers (cechProd f S₁))
      rw [← hn, map_pow]
      let uS₂ : cechSubmonoid f S₂ :=
        ⟨cechProd f S₂, by rw [cechSubmonoid_def]; exact Submonoid.mem_powers _⟩
      let EndM := Module.End R
        (LocalizedModule (cechSubmonoid (f ∘ Fin.castSucc) (eraseLastFin S₂))
          (LocalizedModule (Submonoid.powers (f (Fin.last r))) M))
      have hunitS₂ : IsUnit (algebraMap R EndM (cechProd f S₂)) :=
        IsLocalizedModule.map_units gS₂ uS₂
      obtain ⟨c, hc⟩ := cechProd_dvd_of_subset f hS
      rw [hc] at hunitS₂
      have hcomm_end : ∀ g : EndM, ∀ r₀ : R,
          g * algebraMap R EndM r₀ = algebraMap R EndM r₀ * g := fun g r₀ ↦ by
        ext y; exact g.map_smul r₀ y
      obtain ⟨u₂, hu₂⟩ := hunitS₂
      refine (isUnit_iff_exists.mpr ⟨algebraMap R EndM c * (u₂⁻¹ : EndMˣ),
        by
          rw [← mul_assoc, ← map_mul, ← hu₂, Units.mul_inv],
        by
          rw [mul_assoc, hcomm_end (u₂⁻¹ : EndMˣ) (cechProd f S₁), ← mul_assoc,
            hcomm_end (algebraMap R EndM c) (cechProd f S₁), ← map_mul, ← hu₂,
            Units.mul_inv]⟩).pow n
    · refine LinearMap.ext fun m ↦ ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, cechTransition_mkLinearMap,
        lastLocEquiv_mkLinearMap]
  apply (lastLocEquiv f h₂ M).injective
  rw [LinearEquiv.apply_symm_apply]
  have hx := LinearMap.congr_fun hcomm ((lastLocEquiv f h₁ M).symm x)
  change (lastLocEquiv f h₂ M) (cechTransition f hS M ((lastLocEquiv f h₁ M).symm x)) =
    cechTransition (f ∘ Fin.castSucc) (eraseLastFin_mono hS) _
      ((lastLocEquiv f h₁ M) ((lastLocEquiv f h₁ M).symm x)) at hx
  rwa [(lastLocEquiv f h₁ M).apply_symm_apply] at hx

private noncomputable def cechLastInlStep {r : ℕ} (f : Fin (r + 1) → R) (M : Type u)
    [AddCommGroup M] [Module R M] (p : ℕ) :
    CechCochain (f ∘ Fin.castSucc) (LocalizedModule (Submonoid.powers (f (Fin.last r))) M) p →ₗ[R]
      CechCochain f M (p + 1) where
  toFun c' S :=
    if hlast : Fin.last r ∈ S.val then
      (lastLocEquiv f hlast M).symm (c' ⟨eraseLastFin S.val, card_eraseLastFin S.property hlast⟩)
    else 0
  map_add' _ _ := funext fun S ↦ by
    by_cases hlast : Fin.last r ∈ S.val
    · simp [hlast, map_add]
    · simp [hlast]
  map_smul' _ _ := funext fun S ↦ by
    by_cases hlast : Fin.last r ∈ S.val
    · simp [hlast, map_smul]
    · simp [hlast]

private lemma cechLastInlStep_comm_cechDiff {r : ℕ} (f : Fin (r + 1) → R) (M : Type u)
    [AddCommGroup M] [Module R M] (p : ℕ) :
    (cechDiff f M (p + 1)).comp (cechLastInlStep f M p) =
      (cechLastInlStep f M (p + 1)).comp
        (cechDiff (f ∘ Fin.castSucc)
          (LocalizedModule (Submonoid.powers (f (Fin.last r))) M) p) := by
  refine LinearMap.ext fun c' ↦ funext fun U ↦ ?_
  simp only [LinearMap.comp_apply]
  by_cases hlast : Fin.last r ∈ U.val
  · simp only [cechLastInlStep, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hlast,
      cechDiff_apply]
    rw [map_sum]
    let TU := eraseLastFin U.val
    have hU_eq : U.val = insert (Fin.last r) (TU.map Fin.castSuccOrderEmb.toEmbedding) :=
      (insert_last_map_eraseLastFin hlast).symm
    let embJ : {j // j ∈ TU} ↪ {x // x ∈ U.val} :=
      ⟨fun j ↦ ⟨Fin.castSucc j.val, (Finset.mem_filter.mp j.property).2⟩,
        fun _ _ h ↦ Subtype.ext (Fin.castSucc_injective r (congrArg Subtype.val h))⟩
    have hatt : U.val.attach = insert ⟨Fin.last r, hlast⟩ (TU.attach.map embJ) := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_map, embJ, true_iff]
      by_cases hxl : x = Fin.last r
      · exact Or.inl (Subtype.ext hxl)
      · exact Or.inr ⟨⟨x.castPred hxl, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rwa [Fin.castSucc_castPred]⟩⟩, trivial, Subtype.ext (Fin.castSucc_castPred x hxl)⟩
    have hnot_att : (⟨Fin.last r, hlast⟩ : {x // x ∈ U.val}) ∉ TU.attach.map embJ := by
      simp only [Finset.mem_map, embJ, not_exists, not_and]
      intro j _ h; exact Fin.castSucc_ne_last j.val (congrArg Subtype.val h)
    rw [hatt, Finset.sum_insert hnot_att, Finset.sum_map]
    have hlast_zero : ((-1 : R) ^ cechSignExp U.val (Fin.last r)) •
        cechTransition f (Finset.erase_subset (Fin.last r) U.val) M
          (if hl : Fin.last r ∈ U.val.erase (Fin.last r) then
            (lastLocEquiv f hl M).symm
              (c' ⟨eraseLastFin (U.val.erase (Fin.last r)),
                card_eraseLastFin (card_erase_eq U.property hlast) hl⟩)
          else 0) = 0 := by
      rw [dite_eq_right (Finset.notMem_erase _ _), map_zero, smul_zero]
    rw [hlast_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlast_er : Fin.last r ∈ U.val.erase (Fin.castSucc j.val) :=
      Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last j.val).symm, hlast⟩
    change ((-1 : R) ^ cechSignExp U.val (Fin.castSucc j.val)) •
        cechTransition f (Finset.erase_subset (Fin.castSucc j.val) U.val) M
          (if hl : Fin.last r ∈ U.val.erase (Fin.castSucc j.val) then
            (lastLocEquiv f hl M).symm
              (c' ⟨eraseLastFin (U.val.erase (Fin.castSucc j.val)),
                card_eraseLastFin (card_erase_eq U.property
                    (Finset.mem_filter.mp j.property).2) hl⟩)
          else 0) =
      (lastLocEquiv f hlast M).symm
        (((-1 : R) ^ cechSignExp TU j.val) •
          cechTransition (f ∘ Fin.castSucc) (Finset.erase_subset j.val TU) _
            (c' ⟨TU.erase j.val, _⟩))
    rw [dite_eq_left hlast_er, map_smul]
    have hsign : cechSignExp U.val (Fin.castSucc j.val) = cechSignExp TU j.val := by
      rw [hU_eq, ← cechSignExp_erase_of_lt (Fin.castSucc_lt_last j.val),
        Finset.erase_insert (by
          rw [map_castSucc_eraseLastFin]; exact Finset.notMem_erase _ _)]
      change cechSignExp (TU.map Fin.castSuccOrderEmb.toEmbedding) (Fin.castSuccOrderEmb j.val) =
        cechSignExp TU j.val
      exact cechSignExp_map_orderEmbedding Fin.castSuccOrderEmb TU j.val
    rw [hsign]
    congr 1
    rw [lastLocEquiv_symm_cechTransition f hlast_er hlast
      (Finset.erase_subset (Fin.castSucc j.val) U.val) M]
    congr 1
    have her_eq : eraseLastFin (U.val.erase (Fin.castSucc j.val)) = TU.erase j.val := by
      ext k
      simp only [eraseLastFin, TU, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      exact ⟨fun ⟨hne, h⟩ ↦ ⟨fun hk ↦ hne (congrArg Fin.castSucc hk), h⟩,
        fun ⟨hne, h⟩ ↦ ⟨fun hk ↦ hne (Fin.castSucc_injective r hk), h⟩⟩
    exact cechTransition_congr_src (f ∘ Fin.castSucc) her_eq _ _ _ _ _ c'
  · simp only [cechLastInlStep, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right hlast,
      cechDiff_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hx_not : Fin.last r ∉ U.val.erase x.val :=
      fun h ↦ hlast (Finset.erase_subset x.val U.val h)
    rw [dite_eq_right hx_not, map_zero, smul_zero]

/-- Inductive kernel inclusion
`cechSuccShift ((cechComplex (f ∘ Fin.castSucc)).obj M_{f_r}) ⟶ (cechComplex f).obj M` on
`Fin (r + 1)`. -/
noncomputable def cechLastInl {r : ℕ} (f : Fin (r + 1) → R) (M : ModuleCat.{u} R) :
    cechSuccShift ((cechComplex (f ∘ Fin.castSucc)).obj
      (ModuleCat.of R (LocalizedModule (Submonoid.powers (f (Fin.last r))) M))) ⟶
      (cechComplex f).obj M where
  f
    | 0 => 0
    | p + 1 => ModuleCat.ofHom
        (((cechComplexXEquiv f M (p + 1)).symm.toLinearMap.comp
          (cechLastInlStep f M p)).comp
          (cechComplexXEquiv (f ∘ Fin.castSucc)
            (ModuleCat.of R (LocalizedModule (Submonoid.powers (f (Fin.last r))) M)) p).toLinearMap)
  comm' := by
    rintro p _ rfl
    cases p with
    | zero =>
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun x ↦ ?_
      have hsub : Subsingleton ((cechSuccShift ((cechComplex (f ∘ Fin.castSucc)).obj
          (ModuleCat.of R (LocalizedModule (Submonoid.powers (f (Fin.last r))) M)))).X 0) := by
        change Subsingleton PUnit; infer_instance
      rw [hsub.elim x 0, map_zero, map_zero]
    | succ p =>
      dsimp only
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun c' ↦ ?_
      let Mg := ModuleCat.of R (LocalizedModule (Submonoid.powers (f (Fin.last r))) M)
      have hd₁ : ∀ x, (((cechComplex f).obj M).d (p + 1) (p + 2)).hom
          ((cechComplexXEquiv f M (p + 1)).symm x) =
          (cechComplexXEquiv f M (p + 2)).symm (cechDiff f M (p + 1) x) := fun x ↦ by
        rw [cechComplex_obj_d]; rfl
      have hd₂ : (((cechSuccShift ((cechComplex (f ∘ Fin.castSucc)).obj Mg)).d (p + 1) (p + 2)).hom
          c') = (cechComplexXEquiv (f ∘ Fin.castSucc) Mg (p + 1)).symm
            (cechDiff (f ∘ Fin.castSucc) Mg p
              (cechComplexXEquiv (f ∘ Fin.castSucc) Mg p c')) := by
        rw [cechSuccShift_d_succ, cechComplex_obj_d]; rfl
      change (((cechComplex f).obj M).d (p + 1) (p + 2)).hom
          ((cechComplexXEquiv f M (p + 1)).symm
            (cechLastInlStep f M p (cechComplexXEquiv (f ∘ Fin.castSucc) Mg p c'))) =
        (cechComplexXEquiv f M (p + 2)).symm
          (cechLastInlStep f M (p + 1)
            (cechComplexXEquiv (f ∘ Fin.castSucc) Mg (p + 1)
              ((((cechSuccShift ((cechComplex (f ∘ Fin.castSucc)).obj Mg)).d (p + 1) (p + 2)).hom
                c'))))
      rw [hd₁, hd₂]
      apply (cechComplexXEquiv f M (p + 2)).injective
      exact LinearMap.congr_fun (cechLastInlStep_comm_cechDiff f M p)
        (cechComplexXEquiv (f ∘ Fin.castSucc) Mg p c')

/-- Inductive projection `(cechComplex f).obj M ⟶ (cechComplex (f ∘ Fin.castSucc)).obj M` onto the
first `r` generators of `f : Fin (r + 1) → R`. -/
noncomputable def cechLastProj {r : ℕ} (f : Fin (r + 1) → R) (M : ModuleCat.{u} R) :
    (cechComplex f).obj M ⟶ (cechComplex (f ∘ Fin.castSucc)).obj M :=
  (cechEmbedMap f Fin.castSuccOrderEmb).app M

/-- The composite `cechLastInl f M ≫ cechLastProj f M` vanishes. -/
theorem cechLastInl_comp_cechLastProj {r : ℕ} (f : Fin (r + 1) → R) (M : ModuleCat.{u} R) :
    cechLastInl f M ≫ cechLastProj f M = 0 := by
  ext p : 1
  cases p with
  | zero =>
    change (0 : _ ⟶ _) ≫ _ = 0
    rw [Limits.zero_comp]
  | succ p =>
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun c' ↦ ?_
    apply (cechComplexXEquiv (f ∘ Fin.castSucc) M (p + 1)).injective
    funext T
    let Mg := ModuleCat.of R (LocalizedModule (Submonoid.powers (f (Fin.last r))) M)
    change cechEmbedCochain f Fin.castSuccOrderEmb M (p + 1)
      (cechLastInlStep f M p (cechComplexXEquiv (f ∘ Fin.castSucc) Mg p c')) T = 0
    rw [cechEmbedCochain_apply_eq]
    have hnot : Fin.last r ∉ T.val.map Fin.castSuccOrderEmb.toEmbedding := by
      simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Fin.castSuccOrderEmb_apply,
        not_exists, not_and]
      intro j _; exact Fin.castSucc_ne_last j
    dsimp only [cechLastInlStep, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dite_eq_right hnot, map_zero]

private lemma cechLastInlStep_injective {r : ℕ} (f : Fin (r + 1) → R) (M : Type u)
    [AddCommGroup M] [Module R M] (p : ℕ) :
    Function.Injective (cechLastInlStep f M p) := by
  intro c₁ c₂ hcc
  funext T
  have hnot : Fin.last r ∉ T.val.map Fin.castSuccOrderEmb.toEmbedding := by
    simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Fin.castSuccOrderEmb_apply,
      not_exists, not_and]
    intro j _; exact Fin.castSucc_ne_last j
  have hmem : Fin.last r ∈ insert (Fin.last r) (T.val.map Fin.castSuccOrderEmb.toEmbedding) :=
    Finset.mem_insert_self _ _
  let ST : {U : Finset (Fin (r + 1)) // U.card = p + 1} :=
    ⟨insert (Fin.last r) (T.val.map Fin.castSuccOrderEmb.toEmbedding), by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, T.property]⟩
  have hST := congr_fun hcc ST
  change cechLastInlStep f M p c₁ ST = cechLastInlStep f M p c₂ ST at hST
  dsimp only [cechLastInlStep, LinearMap.coe_mk, AddHom.coe_mk] at hST
  rw [dite_eq_left hmem, dite_eq_left hmem] at hST
  have hST' := (lastLocEquiv f hmem M).symm.injective hST
  have her : eraseLastFin ST.val = T.val := by
    ext j
    simp only [eraseLastFin, ST, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Fin.castSucc_ne_last, false_or, Finset.mem_map,
      RelEmbedding.coe_toEmbedding, Fin.castSuccOrderEmb_apply, Fin.castSucc_inj, exists_eq_right]
  exact cechCochain_eq_of_eq her (card_eraseLastFin ST.property hmem) T.property hST'

private lemma cechEmbedCochain_castSucc_surjective {r : ℕ} (f : Fin (r + 1) → R) (M : Type u)
    [AddCommGroup M] [Module R M] (p : ℕ) :
    Function.Surjective (cechEmbedCochain f Fin.castSuccOrderEmb M p) := by
  intro c'
  refine ⟨fun S ↦ if hlast : Fin.last r ∈ S.val then 0 else
      have hmap : (eraseLastFin S.val).map Fin.castSuccOrderEmb.toEmbedding = S.val := by
        rw [map_castSucc_eraseLastFin, Finset.erase_eq_of_notMem hlast]
      have hcard : (eraseLastFin S.val).card = p := by
        rw [← Finset.card_map Fin.castSuccOrderEmb.toEmbedding, hmap, S.property]
      have hprod : cechProd (f ∘ Fin.castSuccOrderEmb) (eraseLastFin S.val) = cechProd f S.val :=
        (cechProd_map_orderEmbedding f Fin.castSuccOrderEmb (eraseLastFin S.val)).symm.trans
          (congrArg (cechProd f) hmap)
      cechMapOfEq hprod M (c' ⟨eraseLastFin S.val, hcard⟩), funext fun T ↦ ?_⟩
  rw [cechEmbedCochain_apply_eq]
  have hnot : Fin.last r ∉ T.val.map Fin.castSuccOrderEmb.toEmbedding := by
    simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Fin.castSuccOrderEmb_apply,
      not_exists, not_and]
    intro j _; exact Fin.castSucc_ne_last j
  dsimp only
  rw [dite_eq_right hnot, cechMapOfEq_cechMapOfEq]
  have her : ∀ U : Finset (Fin r),
      eraseLastFin (U.map Fin.castSuccOrderEmb.toEmbedding) = U := fun U ↦ by
    ext j
    simp only [eraseLastFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      RelEmbedding.coe_toEmbedding, Fin.castSuccOrderEmb_apply]
    exact ⟨fun ⟨k, hk, hkj⟩ ↦ Fin.castSucc_injective r hkj ▸ hk, fun hj ↦ ⟨j, hj, rfl⟩⟩
  exact cechMapOfEq_cech_eq (f ∘ Fin.castSuccOrderEmb) (her _)
    (congrArg (cechProd (f ∘ Fin.castSuccOrderEmb)) (her _)) M _ _ c'

private noncomputable def cechLastPreimage {r : ℕ} (f : Fin (r + 1) → R) (M : Type u)
    [AddCommGroup M] [Module R M] (p : ℕ) (c : CechCochain f M (p + 1)) :
    CechCochain (f ∘ Fin.castSucc)
      (LocalizedModule (Submonoid.powers (f (Fin.last r))) M) p := fun T ↦
  have hnot : Fin.last r ∉ T.val.map Fin.castSuccOrderEmb.toEmbedding := by
    simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Fin.castSuccOrderEmb_apply,
      not_exists, not_and]
    intro j _; exact Fin.castSucc_ne_last j
  have hmem : Fin.last r ∈ insert (Fin.last r) (T.val.map Fin.castSuccOrderEmb.toEmbedding) :=
    Finset.mem_insert_self _ _
  have hcard : (insert (Fin.last r) (T.val.map Fin.castSuccOrderEmb.toEmbedding)).card = p + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map, T.property]
  have her : eraseLastFin (insert (Fin.last r) (T.val.map Fin.castSuccOrderEmb.toEmbedding)) =
      T.val := by
    ext j
    simp only [eraseLastFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.castSucc_ne_last, false_or, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Fin.castSuccOrderEmb_apply, Fin.castSucc_inj, exists_eq_right]
  cechMapOfEq (congrArg (cechProd (f ∘ Fin.castSucc)) her)
    (LocalizedModule (Submonoid.powers (f (Fin.last r))) M)
    (lastLocEquiv f hmem M (c ⟨_, hcard⟩))

private lemma cechLast_exact_succ {r : ℕ} (f : Fin (r + 1) → R) (M : Type u)
    [AddCommGroup M] [Module R M] (p : ℕ) :
    Function.Exact (cechLastInlStep f M p) (cechEmbedCochain f Fin.castSuccOrderEmb M (p + 1)) := by
  intro c
  refine ⟨fun hc ↦ ⟨cechLastPreimage f M p c, funext fun S ↦ ?_⟩, ?_⟩
  · dsimp only [cechLastInlStep, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hlast : Fin.last r ∈ S.val
    · rw [dite_eq_left hlast]
      have hins : insert (Fin.last r)
          ((eraseLastFin S.val).map Fin.castSuccOrderEmb.toEmbedding) = S.val :=
        insert_last_map_eraseLastFin hlast
      have her : eraseLastFin (insert (Fin.last r)
          ((eraseLastFin S.val).map Fin.castSuccOrderEmb.toEmbedding)) = eraseLastFin S.val :=
        congrArg eraseLastFin hins
      exact lastLocEquiv_symm_cechMapOfEq f hins her
        (Finset.mem_insert_self (Fin.last r) _) hlast M _ S.property c
    · rw [dite_eq_right hlast]
      have hmap : (eraseLastFin S.val).map Fin.castSuccOrderEmb.toEmbedding = S.val := by
        rw [map_castSucc_eraseLastFin, Finset.erase_eq_of_notMem hlast]
      let T : {T : Finset (Fin r) // T.card = p + 1} :=
        ⟨eraseLastFin S.val, by
          rw [← Finset.card_map Fin.castSuccOrderEmb.toEmbedding, hmap, S.property]⟩
      have hp₁ : cechProd f ((eraseLastFin S.val).map Fin.castSuccOrderEmb.toEmbedding) =
          cechProd (f ∘ Fin.castSucc) (eraseLastFin S.val) :=
        cechProd_map_orderEmbedding f Fin.castSuccOrderEmb (eraseLastFin S.val)
      have hp₂ : cechProd (f ∘ Fin.castSucc) (eraseLastFin S.val) = cechProd f S.val :=
        hp₁.symm.trans (congrArg (cechProd f) hmap)
      have h0 : cechMapOfEq hp₁ M
          (c ⟨(eraseLastFin S.val).map Fin.castSuccOrderEmb.toEmbedding,
            (Finset.card_map _).trans T.property⟩) = 0 := congr_fun hc T
      exact (((cechMapOfEq_cech_target hmap hp₁ hp₂ M _ S.property c).symm.trans
        (congrArg (cechMapOfEq hp₂ M) h0)).trans (map_zero _)).symm
  · rintro ⟨c', rfl⟩
    funext T
    rw [cechEmbedCochain_apply_eq, Pi.zero_apply]
    have hnot : Fin.last r ∉ T.val.map Fin.castSuccOrderEmb.toEmbedding := by
      simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Fin.castSuccOrderEmb_apply,
        not_exists, not_and]
      intro j _; exact Fin.castSucc_ne_last j
    dsimp only [cechLastInlStep, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dite_eq_right hnot, map_zero]

/-- **Inductive Čech short exact sequence on `Fin (r + 1)`**:
`0 ⟶ cechSuccShift C(f'; M_{f_r}) ⟶ C(f; M) ⟶ C(f'; M) ⟶ 0`. -/
theorem cechLastShortExact {r : ℕ} (f : Fin (r + 1) → R) (M : ModuleCat.{u} R) :
    (ShortComplex.mk (cechLastInl f M) (cechLastProj f M)
      (cechLastInl_comp_cechLastProj f M)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p ↦ ?_
  let SCp := (ShortComplex.mk (cechLastInl f M) (cechLastProj f M)
    (cechLastInl_comp_cechLastProj f M)).map
    (HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) p)
  change SCp.ShortExact
  cases p with
  | zero =>
    have hsub : Subsingleton SCp.X₁ := by
      change Subsingleton PUnit; infer_instance
    refine ModuleCat.shortComplex_shortExact SCp (fun c ↦ ?_)
      (fun x y _ ↦ hsub.elim x y) (fun c' ↦ ?_)
    · refine ⟨fun hc ↦ ⟨0, ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
      · rw [map_zero]
        apply (cechComplexXEquiv f M 0).injective
        rw [map_zero]
        funext ⟨S, hS⟩
        obtain rfl := Finset.card_eq_zero.mp hS
        have hmap : (∅ : Finset (Fin r)).map Fin.castSuccOrderEmb.toEmbedding = ∅ :=
          Finset.map_empty _
        have hp₁ : cechProd f ((∅ : Finset (Fin r)).map Fin.castSuccOrderEmb.toEmbedding) =
            cechProd (f ∘ Fin.castSucc) (∅ : Finset (Fin r)) :=
          cechProd_map_orderEmbedding f Fin.castSuccOrderEmb (∅ : Finset (Fin r))
        have hp₂ : cechProd (f ∘ Fin.castSucc) (∅ : Finset (Fin r)) = cechProd f ∅ :=
          hp₁.symm.trans (congrArg (cechProd f) hmap)
        have h0 : cechMapOfEq hp₁ M
            (cechComplexXEquiv f M 0 c ⟨(∅ : Finset (Fin r)).map Fin.castSuccOrderEmb.toEmbedding,
              (Finset.card_map _).trans Finset.card_empty⟩) = 0 :=
          congr_fun (congrArg (cechComplexXEquiv (f ∘ Fin.castSucc) M 0) hc)
            ⟨∅, Finset.card_empty⟩
        exact (((cechMapOfEq_cech_target hmap hp₁ hp₂ M _ Finset.card_empty
          (cechComplexXEquiv f M 0 c)).symm.trans
          (congrArg (cechMapOfEq hp₂ M) h0)).trans (map_zero _)).symm
      · rw [← hx, hsub.elim x 0, map_zero, map_zero]
    · obtain ⟨c, hc⟩ := cechEmbedCochain_castSucc_surjective f M 0
        (cechComplexXEquiv (f ∘ Fin.castSucc) M 0 c')
      refine ⟨(cechComplexXEquiv f M 0).symm c, ?_⟩
      apply (cechComplexXEquiv (f ∘ Fin.castSucc) M 0).injective
      exact hc
  | succ p =>
    let Mg := ModuleCat.of R (LocalizedModule (Submonoid.powers (f (Fin.last r))) M)
    refine ModuleCat.shortComplex_shortExact SCp (fun c ↦ ?_) (fun x y hxy ↦ ?_) (fun c' ↦ ?_)
    · refine ⟨fun hc ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
      · have hc' : cechEmbedCochain f Fin.castSuccOrderEmb M (p + 1)
            (cechComplexXEquiv f M (p + 1) c) = 0 :=
          congrArg (cechComplexXEquiv (f ∘ Fin.castSucc) M (p + 1)) hc
        obtain ⟨y, hy⟩ := (cechLast_exact_succ f M p (cechComplexXEquiv f M (p + 1) c)).mp hc'
        refine ⟨(cechComplexXEquiv (f ∘ Fin.castSucc) Mg p).symm y, ?_⟩
        apply (cechComplexXEquiv f M (p + 1)).injective
        exact hy
      · rw [← hx]
        apply (cechComplexXEquiv (f ∘ Fin.castSucc) M (p + 1)).injective
        exact (cechLast_exact_succ f M p _).mpr
          ⟨cechComplexXEquiv (f ∘ Fin.castSucc) Mg p x, rfl⟩
    · apply (cechComplexXEquiv (f ∘ Fin.castSucc) Mg p).injective
      exact cechLastInlStep_injective f M p (congrArg (cechComplexXEquiv f M (p + 1)) hxy)
    · obtain ⟨c, hc⟩ := cechEmbedCochain_castSucc_surjective f M (p + 1)
        (cechComplexXEquiv (f ∘ Fin.castSucc) M (p + 1) c')
      refine ⟨(cechComplexXEquiv f M (p + 1)).symm c, ?_⟩
      apply (cechComplexXEquiv (f ∘ Fin.castSucc) M (p + 1)).injective
      exact hc

/-- **Degree-zero connecting map of `cechLastShortExact` equals Čech localization**
`H^0(C(f'; M)) ⟶ H^0(C(f'; M_{f_r}))`. -/
theorem cechLast_δ_zero {r : ℕ} (f : Fin (r + 1) → R) (M : ModuleCat.{u} R) :
    (cechLastShortExact f M).δ 0 1 (by simp : (ComplexShape.up ℕ).Rel 0 1) ≫
      (cechSuccShiftHomologyIso ((cechComplex (f ∘ Fin.castSucc)).obj
        (ModuleCat.of R (LocalizedModule (Submonoid.powers (f (Fin.last r))) M))) 0).hom =
      (cechCohomology (f ∘ Fin.castSucc) 0).map
        (ModuleCat.ofHom (LocalizedModule.mkLinearMap (Submonoid.powers (f (Fin.last r))) M) :
          M ⟶ ModuleCat.of R (LocalizedModule (Submonoid.powers (f (Fin.last r))) M)) := by
  let f' := f ∘ Fin.castSucc
  let g := f (Fin.last r)
  let Mg := ModuleCat.of R (LocalizedModule (Submonoid.powers g) M)
  let loc : M ⟶ Mg := ModuleCat.ofHom (LocalizedModule.mkLinearMap (Submonoid.powers g) M)
  let hS := cechLastShortExact f M
  let isoS := cechSuccShiftHomologyIso ((cechComplex f').obj Mg) 0
  change hS.δ 0 1 (by simp : (ComplexShape.up ℕ).Rel 0 1) ≫ isoS.hom =
    HomologicalComplex.homologyMap ((cechComplex f').map loc) 0
  suffices heq : hS.δ 0 1 (by simp : (ComplexShape.up ℕ).Rel 0 1) =
      HomologicalComplex.homologyMap ((cechComplex f').map loc) 0 ≫ isoS.inv by
    rw [heq, Category.assoc, isoS.inv_hom_id, Category.comp_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨z₃, rfl⟩ := ((cechComplex f').obj M).moduleCat_homologyπ_surjective 0 x
  let m : M := cechCochainZeroEquiv f' M
    (cechComplexXEquiv f' M 0 (((cechComplex f').obj M).iCycles 0 z₃))
  have hm_cyc : cechComplexXEquiv f' M 0 (((cechComplex f').obj M).iCycles 0 z₃) =
      (cechCochainZeroEquiv f' M).symm m :=
    ((cechCochainZeroEquiv f' M).symm_apply_apply _).symm
  have hm_tors : m ∈ (Ideal.span (Set.range f')).powerTorsion M := by
    rw [← ker_cechDiff_zero_iff f' M m, ← hm_cyc]
    exact ((cechComplex f').obj M).iCycles_d_apply 0 1 z₃
  let x₂ : ((cechComplex f).obj M).X 0 :=
    (cechComplexXEquiv f M 0).symm ((cechCochainZeroEquiv f M).symm m)
  have hx₂ : ((cechLastProj f M).f 0).hom x₂ = (((cechComplex f').obj M).iCycles 0).hom z₃ := by
    apply (cechComplexXEquiv f' M 0).injective
    rw [hm_cyc]
    change cechEmbedCochain f Fin.castSuccOrderEmb M 0 ((cechCochainZeroEquiv f M).symm m) =
      (cechCochainZeroEquiv f' M).symm m
    funext ⟨T, hT⟩
    obtain rfl := Finset.card_eq_zero.mp hT
    rw [cechEmbedCochain_apply_eq, cechCochainZeroEquiv_symm_apply_empty]
    have hzero : ∀ (S₁ : Finset (Fin (r + 1))) (hS₁ : S₁ = ∅) (h₁ : S₁.card = 0)
        (hp : cechProd f S₁ = cechProd f' ∅),
        cechMapOfEq hp M ((cechCochainZeroEquiv f M).symm m ⟨S₁, h₁⟩) =
          LocalizedModule.mkLinearMap (cechSubmonoid f' ∅) M m := by
      intro S₁ hS₁ h₁ hp; subst hS₁
      rw [cechCochainZeroEquiv_symm_apply_empty, cechMapOfEq_mkLinearMap]
    exact hzero _ (Finset.map_empty Fin.castSuccOrderEmb.toEmbedding) _ _
  let m_Mg : (Ideal.span (Set.range f')).powerTorsion Mg :=
    ⟨loc m, (Ideal.span (Set.range f')).map_powerTorsion_le loc.hom
      (Submodule.mem_map_of_mem hm_tors)⟩
  let z₀_Mg : ((cechComplex f').obj Mg).cycles 0 := cechZeroCycle f' Mg m_Mg
  let z₁ : (cechSuccShift ((cechComplex f').obj Mg)).cycles 1 :=
    (cechSuccShift ((cechComplex f').obj Mg)).moduleCatCyclesMk
      (show (cechSuccShift ((cechComplex f').obj Mg)).X 1 from
        ((cechComplex f').obj Mg).iCycles 0 z₀_Mg) 2 (by simp) (by
        change (cechSuccShift ((cechComplex f').obj Mg)).d 1 2
          (((cechComplex f').obj Mg).iCycles 0 z₀_Mg) = 0
        rw [cechSuccShift_d_succ]
        exact ((cechComplex f').obj Mg).iCycles_d_apply 0 1 z₀_Mg)
  have hz₁ : ((cechLastInl f M).f 1).hom
      (((cechSuccShift ((cechComplex f').obj Mg)).iCycles 1).hom z₁) =
      (((cechComplex f).obj M).d 0 1).hom x₂ := by
    have hz₁_i : (((cechSuccShift ((cechComplex f').obj Mg)).iCycles 1).hom z₁) =
        (show (cechSuccShift ((cechComplex f').obj Mg)).X 1 from
          ((cechComplex f').obj Mg).iCycles 0 z₀_Mg) :=
      (cechSuccShift ((cechComplex f').obj Mg)).iCycles_moduleCatCyclesMk
        (n := 1) _ 2 (by simp) _
    rw [hz₁_i]
    have hz₀_i : (((cechComplex f').obj Mg).iCycles 0).hom z₀_Mg =
        (cechComplexXEquiv f' Mg 0).symm ((cechCochainZeroEquiv f' Mg).symm (loc m)) :=
      iCycles_cechZeroCycle f' Mg m_Mg
    apply (cechComplexXEquiv f M 1).injective
    have hrhs : cechComplexXEquiv f M 1 ((((cechComplex f).obj M).d 0 1).hom x₂) =
        cechDiff f M 0 ((cechCochainZeroEquiv f M).symm m) := by
      rw [cechComplex_obj_d]; rfl
    have hlhs : cechComplexXEquiv f M 1 (((cechLastInl f M).f 1).hom
        (show (cechSuccShift ((cechComplex f').obj Mg)).X 1 from
          ((cechComplex f').obj Mg).iCycles 0 z₀_Mg)) =
        cechLastInlStep f M 0
          (cechComplexXEquiv f' Mg 0 (((cechComplex f').obj Mg).iCycles 0 z₀_Mg)) := rfl
    rw [hlhs, hz₀_i, LinearEquiv.apply_symm_apply, hrhs]
    funext ⟨S, hS_card⟩
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hS_card
    rw [cechDiff_zero_symm_apply f M m j]
    dsimp only [cechLastInlStep, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hjl : j = Fin.last r
    · subst hjl
      have hmem : Fin.last r ∈ ({Fin.last r} : Finset (Fin (r + 1))) := Finset.mem_singleton_self _
      rw [dite_eq_left hmem]
      have her : eraseLastFin ({Fin.last r} : Finset (Fin (r + 1))) = ∅ := by
        ext k; simp [eraseLastFin, Fin.castSucc_ne_last]
      apply (lastLocEquiv f hmem M).injective
      rw [LinearEquiv.apply_symm_apply, lastLocEquiv_mkLinearMap]
      have hzero : ∀ (T₁ : Finset (Fin r)) (hT₁ : T₁ = ∅) (h₁ : T₁.card = 0),
          (cechCochainZeroEquiv f' Mg).symm (loc m) ⟨T₁, h₁⟩ =
            LocalizedModule.mkLinearMap (cechSubmonoid f' T₁) Mg (loc m) := by
        intro T₁ hT₁ h₁; subst hT₁; exact cechCochainZeroEquiv_symm_apply_empty f' Mg (loc m)
      exact hzero _ her _
    · have hnot : Fin.last r ∉ ({j} : Finset (Fin (r + 1))) := by
        rw [Finset.mem_singleton]; exact Ne.symm hjl
      rw [dite_eq_right hnot]
      let j' : Fin r := j.castPred hjl
      have hj' : Fin.castSucc j' = j := Fin.castSucc_castPred j hjl
      have hzero_j' : cechDiff f' M 0 ((cechCochainZeroEquiv f' M).symm m)
          ⟨{j'}, Finset.card_singleton j'⟩ = 0 :=
        congr_fun ((ker_cechDiff_zero_iff f' M m).mpr hm_tors) ⟨{j'}, Finset.card_singleton j'⟩
      rw [cechDiff_zero_symm_apply f' M m j'] at hzero_j'
      have hsub_eq : cechSubmonoid f {j} = cechSubmonoid f' {j'} := by
        rw [cechSubmonoid_def, cechSubmonoid_def, cechProd_singleton, cechProd_singleton]
        exact congrArg Submonoid.powers (congrArg f hj'.symm)
      have hmk_eq : ∀ {S₁ S₂ : Submonoid R} (hS : S₁ = S₂),
          LocalizedModule.mkLinearMap S₂ M m = 0 →
            LocalizedModule.mkLinearMap S₁ M m = 0 := by
        intro S₁ S₂ hS h; subst hS; exact h
      exact (hmk_eq hsub_eq hzero_j').symm
  have hδ := hS.moduleCat_δ_homologyπ 0 1 rfl z₃ x₂ hx₂ z₁ hz₁
  change (hS.δ 0 1 rfl) (((cechComplex f').obj M).homologyπ 0 z₃) =
    isoS.inv (HomologicalComplex.homologyMap ((cechComplex f').map loc) 0
      (((cechComplex f').obj M).homologyπ 0 z₃))
  have hmap : HomologicalComplex.homologyMap ((cechComplex f').map loc) 0
      (((cechComplex f').obj M).homologyπ 0 z₃) =
      ((cechComplex f').obj Mg).homologyπ 0 z₀_Mg := by
    rw [HomologicalComplex.moduleCat_homologyMap_homologyπ]
    congr 1
    apply ((cechComplex f').obj Mg).moduleCat_iCycles_injective 0
    have h1 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
      (HomologicalComplex.cyclesMap_i ((cechComplex f').map loc) 0)) z₃
    refine h1.trans ?_
    change (((cechComplex f').map loc).f 0) ((((cechComplex f').obj M).iCycles 0) z₃) =
      (((cechComplex f').obj Mg).iCycles 0) (cechZeroCycle f' Mg m_Mg)
    rw [iCycles_cechZeroCycle]
    apply (cechComplexXEquiv f' Mg 0).injective
    rw [LinearEquiv.apply_symm_apply]
    have hlhs : cechComplexXEquiv f' Mg 0
        ((((cechComplex f').map loc).f 0) ((((cechComplex f').obj M).iCycles 0) z₃)) =
        cechCochainMap f' loc.hom 0 (cechComplexXEquiv f' M 0
          (((cechComplex f').obj M).iCycles 0 z₃)) := rfl
    rw [hlhs, hm_cyc]
    funext ⟨T, hT⟩
    obtain rfl := Finset.card_eq_zero.mp hT
    simp [m_Mg, loc, cechCochainMap_apply, LocalizedModule.mkLinearMap_apply]
  rw [hmap, cechSuccShiftHomologyIso_zero_inv_homologyπ]
  exact hδ

end InductiveFinSequence

end localCohomology

/-- **Localization of an injective module over a Noetherian ring away from an element is
injective.** -/
theorem Module.Injective.localizedModule_powers {R : Type u} [CommRing R] [IsNoetherianRing R]
    (g : R) (E : Type u) [AddCommGroup E] [Module R E] [Module.Injective R E] :
    Module.Injective R (LocalizedModule (Submonoid.powers g) E) := by
  let loc := LocalizedModule.mkLinearMap (Submonoid.powers g) E
  have hsurj : Function.Surjective loc :=
    Submonoid.surjective_of_isLocalizedModule (Submonoid.powers g) loc
  let K : Submodule R E := LinearMap.ker loc
  have hK_eq : K = (Ideal.span {g}).primaryComponent E := by
    rw [← Ideal.powerTorsion_eq_primaryComponent, Ideal.powerTorsion_span_singleton_eq_ker_away]
  have hK_inj : Module.Injective R K := by
    rw [hK_eq]; exact Ideal.injective_primaryComponent (Ideal.span {g})
  have : CategoryTheory.Injective (ModuleCat.of R K) :=
    Module.injective_object_of_injective_module R K
  have : CategoryTheory.Mono (ModuleCat.ofHom K.subtype) :=
    (ModuleCat.mono_iff_injective _).mpr K.injective_subtype
  let r_cat : ModuleCat.of R E ⟶ ModuleCat.of R K :=
    CategoryTheory.Injective.factorThru (𝟙 (ModuleCat.of R K)) (ModuleCat.ofHom K.subtype)
  have hr : ∀ x : K, r_cat.hom x.val = x := fun x ↦ LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
    (CategoryTheory.Injective.comp_factorThru (𝟙 (ModuleCat.of R K)) (ModuleCat.ofHom K.subtype))) x
  let p : E →ₗ[R] E := LinearMap.id - K.subtype.comp r_cat.hom
  have hp_ker : K ≤ LinearMap.ker p := fun x hx ↦ by
    rw [LinearMap.mem_ker]; dsimp only [p]
    rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, hr ⟨x, hx⟩,
      Submodule.coe_subtype, sub_self]
  let sec : LocalizedModule (Submonoid.powers g) E →ₗ[R] E :=
    (K.liftQ p hp_ker).comp (loc.quotKerEquivOfSurjective hsurj).symm.toLinearMap
  have hret : loc.comp sec = LinearMap.id := by
    ext y; obtain ⟨x, rfl⟩ := hsurj y
    simp only [LinearMap.comp_apply, LinearMap.id_apply, sec, LinearEquiv.coe_toLinearMap]
    rw [loc.quotKerEquivOfSurjective_symm_apply hsurj x, Submodule.liftQ_apply]
    dsimp only [p]; rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
    have hk : loc (r_cat.hom x).val = 0 := (r_cat.hom x).property
    rw [Submodule.coe_subtype, hk, sub_zero]
  have : CategoryTheory.Injective (ModuleCat.of R E) :=
    Module.injective_object_of_injective_module R E
  have hEg_cat :
      CategoryTheory.Injective (ModuleCat.of R (LocalizedModule (Submonoid.powers g) E)) :=
    { factors := fun {A B} α β hβ ↦
        ⟨CategoryTheory.Injective.factorThru (α ≫ ModuleCat.ofHom sec) β ≫ ModuleCat.ofHom loc, by
          rw [← CategoryTheory.Category.assoc, CategoryTheory.Injective.comp_factorThru,
            CategoryTheory.Category.assoc, ← ModuleCat.ofHom_comp, hret, ModuleCat.ofHom_id,
            CategoryTheory.Category.comp_id]⟩ }
  exact Module.injective_module_of_injective_object R
    (ModuleCat.of R (LocalizedModule (Submonoid.powers g) E))

namespace localCohomology

/-! ### 3. Grothendieck–Čech comparison isomorphism and arithmetic witnesses -/

section GrothendieckCech

variable {R : Type u} [CommRing R]

private lemma isZero_cechCohomology_succ_fin_of_injective [IsNoetherianRing R] :
    ∀ (r : ℕ) (f : Fin r → R) (p : ℕ) (E : ModuleCat.{u} R) [Injective E],
      IsZero ((cechCohomology f (p + 1)).obj E)
  | 0, f, p, E, _ =>
    isZero_cechCohomology_of_card_lt f (by simp : Fintype.card (Fin 0) < p + 1) E
  | r + 1, f, p, E, hE => by
    let f' := f ∘ Fin.castSucc
    let g := f (Fin.last r)
    have : Module.Injective R E := Module.injective_module_of_injective_object R E
    have : Module.Injective R (LocalizedModule (Submonoid.powers g) E) :=
      Module.Injective.localizedModule_powers g E
    let Eg : ModuleCat.{u} R := ModuleCat.of R (LocalizedModule (Submonoid.powers g) E)
    have : Injective Eg := Module.injective_object_of_injective_module R _
    let hS := cechLastShortExact f E
    cases p with
    | zero =>
      have hex₂ := hS.homology_exact₂ 1
      have hzero_right : IsZero (((cechComplex f').obj E).homology 1) :=
        isZero_cechCohomology_succ_fin_of_injective r f' 0 E
      have hepi_δ : Epi (hS.δ 0 1 rfl) := by
        have hsurj_prim := Ideal.primaryComponent_map_surjective (Ideal.span (Set.range f'))
          (Submonoid.powers g) (LocalizedModule.mkLinearMap (Submonoid.powers g) E)
        let locHom : E ⟶ Eg :=
          ModuleCat.ofHom (LocalizedModule.mkLinearMap (Submonoid.powers g) E)
        have hepi_pt : Epi ((Ideal.span (Set.range f')).powerTorsionFunctor.map locHom) := by
          rw [ModuleCat.epi_iff_surjective]; rintro ⟨y, hy⟩
          have hy' : y ∈ (Ideal.span (Set.range f')).primaryComponent Eg := by
            rwa [← Ideal.powerTorsion_eq_primaryComponent]
          obtain ⟨⟨x, hx⟩, hxy⟩ := hsurj_prim ⟨y, hy'⟩
          have hx' : x ∈ (Ideal.span (Set.range f')).powerTorsion E := by
            rwa [Ideal.powerTorsion_eq_primaryComponent]
          exact ⟨⟨x, hx'⟩, Subtype.ext (congrArg Subtype.val hxy)⟩
        have hepi_c0 : Epi ((cechCohomology f' 0).map locHom) := by
          have hnat := (cechZeroIsoPowerTorsion f').hom.naturality locHom
          have hcomp_epi : Epi ((cechCohomology f' 0).map locHom ≫
              (cechZeroIsoPowerTorsion f').hom.app Eg) := by rw [hnat]; exact epi_comp _ _
          have hfact : (cechCohomology f' 0).map locHom =
              ((cechCohomology f' 0).map locHom ≫ (cechZeroIsoPowerTorsion f').hom.app Eg) ≫
              (cechZeroIsoPowerTorsion f').inv.app Eg := by
            rw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
          rw [hfact]; exact epi_comp _ _
        have hδ_comp_epi : Epi (hS.δ 0 1 rfl ≫
            (cechSuccShiftHomologyIso ((cechComplex f').obj Eg) 0).hom) := by
          rw [cechLast_δ_zero f E]; exact hepi_c0
        have hfact_δ : hS.δ 0 1 rfl =
            (hS.δ 0 1 rfl ≫ (cechSuccShiftHomologyIso ((cechComplex f').obj Eg) 0).hom) ≫
            (cechSuccShiftHomologyIso ((cechComplex f').obj Eg) 0).inv := by
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        rw [hfact_δ]; exact epi_comp _ _
      have hf_zero : HomologicalComplex.homologyMap (cechLastInl f E) 1 = 0 := by
        rw [← cancel_epi (hS.δ 0 1 rfl), hS.δ_comp 0 1 rfl, Limits.comp_zero]
      exact hex₂.isZero_X₂ hf_zero (hzero_right.eq_of_tgt _ _)
    | succ m =>
      have hex₂ := hS.homology_exact₂ (m + 2)
      have hleft : IsZero ((cechSuccShift ((cechComplex f').obj Eg)).homology (m + 2)) :=
        (isZero_cechCohomology_succ_fin_of_injective r f' m Eg).of_iso
          (cechSuccShiftHomologyIso ((cechComplex f').obj Eg) (m + 1))
      have hright : IsZero (((cechComplex f').obj E).homology (m + 2)) :=
        isZero_cechCohomology_succ_fin_of_injective r f' (m + 1) E
      exact hex₂.isZero_of_both_isZero hleft hright

/-- **Noetherian injective Čech acyclicity.** Over `[IsNoetherianRing R]`, $\check{H}^{p+1}(f; E)$
vanishes for every finite linearly ordered family `f : J → R`, every `p : ℕ`, and every injective
object `E` in `ModuleCat.{u} R`. -/
theorem isZero_cechCohomology_succ_of_injective [IsNoetherianRing R] {J : Type} [Finite J]
    [LinearOrder J] (f : J → R) (p : ℕ) (E : ModuleCat.{u} R) [Injective E] :
    IsZero ((cechCohomology f (p + 1)).obj E) :=
  let _ := Fintype.ofFinite J
  (isZero_cechCohomology_succ_fin_of_injective (Fintype.card J)
    (f ∘ Fintype.orderIsoFinOfCardEq J rfl) p E).of_iso
    ((cechCohomologyOrderIso f (Fintype.orderIsoFinOfCardEq J rfl) (p + 1)).app E)

/-- Computation of `cechCohomology f i` from an injective resolution over `[IsNoetherianRing R]`. -/
@[expose]
noncomputable def cechIsoHomologyInjectiveResolution [IsNoetherianRing R] {J : Type} [Finite J]
    [LinearOrder J] (f : J → R) {M : ModuleCat.{u} R} (E : InjectiveResolution M) (i : ℕ) :
    (cechCohomology f i).obj M ≅
      (((Ideal.span (Set.range f)).powerTorsionFunctor.mapHomologicalComplex
        (ComplexShape.up ℕ)).obj E.cocomplex).homology i :=
  E.cocomplex.isoHomologyOfAcyclicResolution (cechCohomology f)
    (Ideal.span (Set.range f)).powerTorsionFunctor (cechZeroIsoPowerTorsion f)
    (fun hS k ↦ cechδ f hS k) (fun hS k ↦ cechCohomology_exact_map_g_δ f hS k)
    (fun hS k ↦ cechCohomology_exact_δ_map_f f hS k)
    E.ι₀ E.ι₀_comp_d E.exact_ι₀ E.cocomplex_exactAt_succ
    (fun j k ↦ isZero_cechCohomology_succ_of_injective f k (E.cocomplex.X j)) i

/-- **Grothendieck–Čech natural isomorphism**
`localCohomology (Ideal.span (Set.range f)) i ≅ cechCohomology f i` over `[IsNoetherianRing R]`. -/
@[expose]
noncomputable def isoCech [IsNoetherianRing R] {J : Type} [Finite J] [LinearOrder J]
    (f : J → R) (i : ℕ) :
    localCohomology (Ideal.span (Set.range f)) i ≅ cechCohomology f i :=
  NatIso.ofComponents
    (fun M ↦ (injectiveResolution M).isoLocalCohomologyObj (Ideal.span (Set.range f)) i ≪≫
      (cechIsoHomologyInjectiveResolution f (injectiveResolution M) i).symm)
    fun {M N} φ ↦ by
      let EM := injectiveResolution M
      let EN := injectiveResolution N
      let ψ := InjectiveResolution.desc φ EN EM
      have hιM : EM.ι₀ = EM.ι.f 0 :=
        (congrArg Subtype.val EM.fromSingle₀Equiv_ι).symm.trans
          (CochainComplex.fromSingle₀Equiv_apply_coe _ _ _)
      have hιN : EN.ι₀ = EN.ι.f 0 :=
        (congrArg Subtype.val EN.fromSingle₀Equiv_ι).symm.trans
          (CochainComplex.fromSingle₀Equiv_apply_coe _ _ _)
      have comm : EM.ι₀ ≫ ψ.f 0 = φ ≫ EN.ι₀ := by
        rw [hιM, hιN]; exact InjectiveResolution.desc_commutes_zero φ EN EM
      have h1 := EM.isoLocalCohomologyObj_hom_naturality φ EN ψ comm (Ideal.span (Set.range f)) i
      have h2 := CochainComplex.isoHomologyOfAcyclicResolution_hom_naturality
        (cechCohomology f) (Ideal.span (Set.range f)).powerTorsionFunctor
        (cechZeroIsoPowerTorsion f) (cechδ f) (cechCohomology_exact_map_g_δ f)
        (cechCohomology_exact_δ_map_f f) (fun α hS₁ hS₂ k ↦ cechδ_naturality f α hS₁ hS₂ k)
        φ ψ EM.ι₀ EM.ι₀_comp_d EM.exact_ι₀ EM.cocomplex_exactAt_succ
        (fun j k ↦ isZero_cechCohomology_succ_of_injective f k (EM.cocomplex.X j))
        EN.ι₀ EN.ι₀_comp_d EN.exact_ι₀ EN.cocomplex_exactAt_succ
        (fun j k ↦ isZero_cechCohomology_succ_of_injective f k (EN.cocomplex.X j)) comm i
      let eL := EM.isoLocalCohomologyObj (Ideal.span (Set.range f)) i
      let eL' := EN.isoLocalCohomologyObj (Ideal.span (Set.range f)) i
      let eC := cechIsoHomologyInjectiveResolution f EM i
      let eC' := cechIsoHomologyInjectiveResolution f EN i
      change (localCohomology _ i).map φ ≫ eL'.hom ≫ eC'.inv =
        (eL.hom ≫ eC.inv) ≫ (cechCohomology f i).map φ
      have h2' : eC.inv ≫ (cechCohomology f i).map φ =
          HomologicalComplex.homologyMap
            (((Ideal.span (Set.range f)).powerTorsionFunctor.mapHomologicalComplex
              (ComplexShape.up ℕ)).map ψ) i ≫ eC'.inv := by
        rw [← cancel_epi eC.hom, Iso.hom_inv_id_assoc, ← cancel_mono eC'.hom, Category.assoc,
          Category.assoc, Iso.inv_hom_id, Category.comp_id]; exact h2
      rw [Category.assoc, h2', ← Category.assoc ((localCohomology _ i).map φ), h1, Category.assoc]

/-- Grothendieck–Čech natural isomorphism up to radical
`localCohomology I i ≅ cechCohomology f i` when `I.radical = (Ideal.span (Set.range f)).radical`. -/
@[expose]
noncomputable def isoCechOfSameRadical [IsNoetherianRing R] {I : Ideal R} {J : Type} [Finite J]
    [LinearOrder J] (f : J → R) (hI : I.radical = (Ideal.span (Set.range f)).radical) (i : ℕ) :
    localCohomology I i ≅ cechCohomology f i :=
  isoOfSameRadical hI i ≪≫ isoCech f i

/-- Specialization of `isoCechOfSameRadical` when `Ideal.span (Set.range f) = I`. -/
@[expose]
noncomputable def isoCechOfSpanEq [IsNoetherianRing R] {I : Ideal R} {J : Type} [Finite J]
    [LinearOrder J] (f : J → R) (hI : Ideal.span (Set.range f) = I) (i : ℕ) :
    localCohomology I i ≅ cechCohomology f i :=
  isoCechOfSameRadical f (congrArg Ideal.radical hI.symm) i

/-- Objectwise `R`-linear Grothendieck–Čech equivalence for `Ideal.span (Set.range f)`. -/
@[expose]
noncomputable def cechLinearEquiv [IsNoetherianRing R] {J : Type} [Finite J] [LinearOrder J]
    (f : J → R) (i : ℕ) (M : ModuleCat.{u} R) :
    ((localCohomology (Ideal.span (Set.range f)) i).obj M) ≃ₗ[R] ((cechCohomology f i).obj M) :=
  ((isoCech f i).app M).toLinearEquiv

/-- Objectwise `R`-linear Grothendieck–Čech equivalence up to radical. -/
@[expose]
noncomputable def localCohomologyObjEquivCech [IsNoetherianRing R] {I : Ideal R} {J : Type}
    [Finite J] [LinearOrder J] (f : J → R)
    (hI : I.radical = (Ideal.span (Set.range f)).radical) (i : ℕ) (M : ModuleCat.{u} R) :
    ((localCohomology I i).obj M) ≃ₗ[R] ((cechCohomology f i).obj M) :=
  ((isoCechOfSameRadical f hI i).app M).toLinearEquiv

end GrothendieckCech

section ArithmeticWitnesses

/-- Nonvanishing Čech witness on `ℤ` at `![2] : Fin 1 → ℤ`: $\check{H}^1((2); \mathbb{Z})$ is
nontrivial. -/
theorem nontrivial_cechCohomology_one_two_int :
    Nontrivial ((cechCohomology (![(2 : ℤ)] : Fin 1 → ℤ) 1).obj (ModuleCat.of ℤ ℤ)) := by
  have hspan : Ideal.span (Set.range (![(2 : ℤ)] : Fin 1 → ℤ)) = Ideal.span {(2 : ℤ)} := by
    congr 1; ext x; simp
  have := nontrivial_one_span_two_int
  exact ((localCohomologyObjEquivCech (![(2 : ℤ)] : Fin 1 → ℤ) (congrArg Ideal.radical hspan.symm)
    1 (ModuleCat.of ℤ ℤ)).toEquiv.symm.nontrivial)

/-- Vanishing Čech witness on `ℤ` at `![2] : Fin 1 → ℤ`: $\check{H}^2((2); \mathbb{Z}) = 0$. -/
theorem isZero_cechCohomology_two_two_int :
    IsZero ((cechCohomology (![(2 : ℤ)] : Fin 1 → ℤ) 2).obj (ModuleCat.of ℤ ℤ)) :=
  isZero_cechCohomology_of_card_lt (![(2 : ℤ)] : Fin 1 → ℤ)
    (by decide : Fintype.card (Fin 1) < 2) (ModuleCat.of ℤ ℤ)

end ArithmeticWitnesses

end localCohomology
