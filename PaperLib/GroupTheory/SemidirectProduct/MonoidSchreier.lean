module

public import PaperLib.GroupTheory.SemidirectProduct.MonoidSemidirect
public import PaperLib.CategoryTheory.RegularCategory.Protomodular

/-!
# Pointed Structure of `MonCat` and Schreier Split Extensions

This module develops the pointed category structure and categorical kernels in `MonCat`,
Schreier points (`MonCat.IsSchreierPoint`) and Schreier split extensions
(`MonCat.SchreierSplitExt`), rigidity of morphisms fixing the outer monoids, split short
exactness in `MonCat`, and automatic Schreier exactness in the group case.

## Main declarations

- **Pointedness & kernels in `MonCat`**: `MonCat.isZero_of_subsingleton`,
  `MonCat.instHasZeroObject`, `MonCat.instHasZeroMorphisms`, `MonCat.zero_apply`, `MonCat.zero_hom`,
  `MonCat.kerSubmonoid`, `MonCat.kerObj`, `MonCat.kerι`, `MonCat.kerKernelFork`,
  `MonCat.kerIsLimit`, `MonCat.isKernel_iff`.
- **Schreier points & extensions**: `MonCat.IsSchreierPoint`, `MonCat.isSchreierPoint_def`,
  `MonCat.isSchreierPoint_iff`, `MonCat.isSchreierPoint_iff_ker`, `MonCat.SchreierSplitExt`,
  `MonCat.SchreierSplitExt.Hom`, `MonCat.SchreierSplitExt.instCategory`,
  `MonCat.SchreierSplitExt.q`, `MonCat.SchreierSplitExt.q_spec`,
  `MonCat.SchreierSplitExt.eq_q_of_eq`, `MonCat.SchreierSplitExt.s_mul_k`.
- **Exactness & rigidity**: `MonCat.SchreierSplitExt.isSchreierPoint`,
  `MonCat.SchreierSplitExt.isIso_of_hom`, `MonCat.SchreierSplitExt.toSplitShortExact`,
  `MonCat.SchreierSplitExt.cokernelIsColimit`, `MonCat.SchreierSplitExt.ofIsUnitSplitShortExact`,
  `MonCat.SchreierSplitExt.ofGroupSplitShortExact`.

## References

* Célia Borlido, *On semidirect products of quantale enriched monoids*, arXiv:2405.06844 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MonCat
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject
universe u

section PointedAndKernels

/-- Any subsingleton monoid is a zero object in `MonCat`. -/
theorem isZero_of_subsingleton (M : MonCat.{u}) [Subsingleton M] : IsZero M := by
  refine ⟨fun X ↦ ⟨⟨⟨1⟩, fun f ↦ ?_⟩⟩, fun X ↦ ⟨⟨⟨1⟩, fun f ↦ ?_⟩⟩⟩
  · ext x; rw [Subsingleton.elim x 1, map_one, map_one]
  · ext; subsingleton

/-- `MonCat` has a zero object, given by `MonCat.of PUnit`. -/
scoped instance instHasZeroObject : HasZeroObject MonCat.{u} :=
  ⟨⟨of PUnit, isZero_of_subsingleton _⟩⟩

/-- `MonCat` has zero morphisms induced by its zero object. -/
noncomputable scoped instance instHasZeroMorphisms : HasZeroMorphisms MonCat.{u} :=
  HasZeroObject.zeroMorphismsOfZeroObject

@[scoped simp] lemma zero_apply (X Y : MonCat.{u}) (x : X) : (0 : X ⟶ Y) x = 1 := by
  have hsub : Subsingleton (0 : MonCat.{u}) :=
    ((isZero_zero MonCat.{u}).iso (isZero_of_subsingleton (of PUnit)))
      |>.monCatIsoToMulEquiv.subsingleton
  have h0 : (0 : X ⟶ Y) = (default : X ⟶ 0) ≫ (default : 0 ⟶ Y) := rfl
  rw [h0, comp_apply, Subsingleton.elim ((default : X ⟶ 0) x) 1, map_one]

/-- The underlying monoid homomorphism of a zero morphism in `MonCat` is `1`. -/
lemma zero_hom (X Y : MonCat.{u}) : (0 : X ⟶ Y).hom = 1 := by ext x; exact zero_apply X Y x

/-- The kernel submonoid of a morphism `p : Z ⟶ Y` in `MonCat`. -/
def kerSubmonoid {Z Y : MonCat.{u}} (p : Z ⟶ Y) : Submonoid Z := MonoidHom.mker p.hom

@[simp] lemma mem_kerSubmonoid {Z Y : MonCat.{u}} (p : Z ⟶ Y) {z : Z} :
    z ∈ kerSubmonoid p ↔ p z = 1 := Iff.rfl

/-- The canonical kernel object `of (kerSubmonoid p)` in `MonCat`. -/
def kerObj {Z Y : MonCat.{u}} (p : Z ⟶ Y) : MonCat.{u} := of (kerSubmonoid p)

/-- The canonical kernel inclusion morphism `kerObj p ⟶ Z` in `MonCat`. -/
def kerι {Z Y : MonCat.{u}} (p : Z ⟶ Y) : kerObj p ⟶ Z := ofHom (kerSubmonoid p).subtype

@[simp] lemma kerι_apply {Z Y : MonCat.{u}} (p : Z ⟶ Y) (x : kerObj p) : kerι p x = x.val := rfl

@[reassoc (attr := simp)] lemma kerι_comp {Z Y : MonCat.{u}} (p : Z ⟶ Y) : kerι p ≫ p = 0 := by
  ext x; simp only [coe_comp, Function.comp_apply, kerι_apply, zero_apply]; exact x.property

/-- The canonical `KernelFork p` formed by `kerι p`. -/
noncomputable def kerKernelFork {Z Y : MonCat.{u}} (p : Z ⟶ Y) : KernelFork p :=
  KernelFork.ofι (kerι p) (kerι_comp p)

/-- `kerKernelFork p` is a limit kernel fork in `MonCat`. -/
noncomputable def kerIsLimit {Z Y : MonCat.{u}} (p : Z ⟶ Y) : IsLimit (kerKernelFork p) :=
  KernelFork.IsLimit.ofι (kerι p) (kerι_comp p)
    (fun {W} g hg ↦ ofHom (g.hom.codRestrict (kerSubmonoid p) fun w ↦ by
      simpa only [coe_comp, Function.comp_apply, zero_apply, mem_kerSubmonoid] using
        ConcreteCategory.congr_hom hg w))
    (fun {W} _ _ ↦ by ext w; rfl)
    (fun {W} _ _ m hm ↦ by ext w; exact Subtype.ext (ConcreteCategory.congr_hom hm w))

/-- Explicit algebraic characterization of categorical kernels in `MonCat`: `k : X ⟶ Z` is a
kernel of `p : Z ⟶ Y` if and only if `k` is injective and its image equals `{z | p z = 1}`. -/
theorem isKernel_iff {X Z Y : MonCat.{u}} (k : X ⟶ Z) (p : Z ⟶ Y) (w : k ≫ p = 0) :
    Nonempty (IsLimit (KernelFork.ofι k w)) ↔
      Function.Injective k ∧ ∀ z : Z, p z = 1 ↔ ∃ x : X, k x = z := by
  constructor
  · rintro ⟨hk⟩; have hmono : Mono k := Fork.IsLimit.mono hk
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun z ↦ ⟨fun hz ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩⟩
    · let mkPow (x : X) : of (ULift.{u} (Multiplicative ℕ)) ⟶ X :=
        ofHom ⟨⟨fun n ↦ x ^ Multiplicative.toAdd n.down, pow_zero x⟩, fun _ _ ↦ pow_add x _ _⟩
      have heq : mkPow x₁ ≫ k = mkPow x₂ ≫ k := by
        ext n; change k (x₁ ^ Multiplicative.toAdd n.down) = k (x₂ ^ Multiplicative.toAdd n.down)
        rw [map_pow, map_pow, hx]
      simpa only [mkPow, hom_ofHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, pow_one] using
        ConcreteCategory.congr_hom ((cancel_mono k).mp heq) (ULift.up (Multiplicative.ofAdd 1))
    · let l := (KernelFork.IsLimit.lift' hk (kerι p) (kerι_comp p)).val
      exact ⟨l ⟨z, hz⟩, ConcreteCategory.congr_hom
        (KernelFork.IsLimit.lift' hk (kerι p) (kerι_comp p)).property ⟨z, hz⟩⟩
    · subst hx
      simpa only [coe_comp, Function.comp_apply, zero_apply] using ConcreteCategory.congr_hom w x
  · rintro ⟨hinj, hmem⟩
    have hex : ∀ {W : MonCat.{u}} (g : W ⟶ Z), g ≫ p = 0 → ∀ w' : W, ∃ x : X, k x = g w' :=
      fun g hg w' ↦ (hmem (g w')).mp (by
        simpa only [coe_comp, Function.comp_apply, zero_apply] using
          ConcreteCategory.congr_hom hg w')
    refine ⟨KernelFork.IsLimit.ofι k w
      (fun {W} g hg ↦ ofHom ⟨⟨fun w' ↦ (hex g hg w').choose,
        hinj (by rw [(hex g hg 1).choose_spec, map_one, map_one])⟩,
        fun w₁ w₂ ↦ hinj (by rw [(hex g hg (w₁ * w₂)).choose_spec, map_mul, map_mul,
          (hex g hg w₁).choose_spec, (hex g hg w₂).choose_spec])⟩)
      (fun {W} g hg ↦ by ext w'; exact (hex g hg w').choose_spec)
      (fun {W} g hg _ hm ↦ by
        ext w'
        exact hinj ((ConcreteCategory.congr_hom hm w').trans (hex g hg w').choose_spec.symm))⟩

end PointedAndKernels

section SchreierPointAndExt

/-- A pair `(p : Z ⟶ Y, s : Y ⟶ Z)` in `MonCat` is a *Schreier point* if `s` is a section of `p`
and for every kernel `k : X ⟶ Z` of `p`, there exists a unique function `q : Z → X` satisfying
`z = k (q z) * s (p z)` for all `z : Z`. -/
def IsSchreierPoint {Z Y : MonCat.{u}} (p : Z ⟶ Y) (s : Y ⟶ Z) : Prop :=
  s ≫ p = 𝟙 Y ∧ ∀ ⦃X : MonCat.{u}⦄ (k : X ⟶ Z) (w : k ≫ p = 0),
    IsLimit (KernelFork.ofι k w) → ∃! q : Z → X, ∀ z : Z, z = k (q z) * s (p z)

/-- Definitional unfolding of `MonCat.IsSchreierPoint`. -/
lemma isSchreierPoint_def {Z Y : MonCat.{u}} (p : Z ⟶ Y) (s : Y ⟶ Z) :
    IsSchreierPoint p s ↔ s ≫ p = 𝟙 Y ∧ ∀ ⦃X : MonCat.{u}⦄ (k : X ⟶ Z) (w : k ≫ p = 0),
      IsLimit (KernelFork.ofι k w) → ∃! q : Z → X, ∀ z : Z, z = k (q z) * s (p z) := Iff.rfl

@[simp, grind =] lemma isSchreierPoint_iff {Z Y : MonCat.{u}} (p : Z ⟶ Y) (s : Y ⟶ Z) :
    IsSchreierPoint p s ↔ s ≫ p = 𝟙 Y ∧ ∀ ⦃X : MonCat.{u}⦄ (k : X ⟶ Z) (w : k ≫ p = 0),
      IsLimit (KernelFork.ofι k w) → ∃! q : Z → X, ∀ z : Z, z = k (q z) * s (p z) := Iff.rfl

/-- A pair `(p, s)` in `MonCat` is a Schreier point if and only if `s ≫ p = 𝟙 Y` and the unique
Schreier decomposition property holds for the canonical kernel `kerι p : kerObj p ⟶ Z`. -/
theorem isSchreierPoint_iff_ker {Z Y : MonCat.{u}} (p : Z ⟶ Y) (s : Y ⟶ Z) :
    IsSchreierPoint p s ↔
      s ≫ p = 𝟙 Y ∧ ∃! q : Z → kerObj p, ∀ z : Z, z = kerι p (q z) * s (p z) := by
  constructor
  · rintro ⟨hsec, hq⟩; exact ⟨hsec, hq (kerι p) (kerι_comp p) (kerIsLimit p)⟩
  · rintro ⟨hsec, ⟨q₀, hq₀, hq₀_uniq⟩⟩; refine ⟨hsec, fun {X} k w hk ↦ ?_⟩
    let f : kerObj p ⟶ X := (KernelFork.IsLimit.lift' hk (kerι p) (kerι_comp p)).val
    have hf : ∀ a, k (f a) = kerι p a :=
      ConcreteCategory.congr_hom (KernelFork.IsLimit.lift' hk (kerι p) (kerι_comp p)).property
    let g : X ⟶ kerObj p := (KernelFork.IsLimit.lift' (kerIsLimit p) k w).val
    have hg : ∀ a, kerι p (g a) = k a :=
      ConcreteCategory.congr_hom (KernelFork.IsLimit.lift' (kerIsLimit p) k w).property
    have hgf : g ≫ f = 𝟙 X := Fork.IsLimit.hom_ext hk (by
      ext a; simp only [KernelFork.ι_ofι, coe_comp, Function.comp_apply, coe_id, id_eq, hf, hg])
    have hgf_apply : ∀ a, f (g a) = a := ConcreteCategory.congr_hom hgf
    refine ⟨fun z ↦ f (q₀ z), fun z ↦ by rw [hf]; exact hq₀ z, fun q' hq' ↦ ?_⟩
    have heq := congr_fun (hq₀_uniq (fun z ↦ g (q' z)) fun z ↦ by rw [hg]; exact hq' z)
    ext z; rw [← hgf_apply (q' z), heq z]

/-- A bundled Schreier split extension `X ↪ Z ⇄ Y` in `MonCat`. -/
structure SchreierSplitExt (X Y : MonCat.{u}) where
  /-- The middle monoid `Z`. -/ Z : MonCat.{u}
  /-- The kernel embedding `k : X ⟶ Z`. -/ k : X ⟶ Z
  /-- The split epimorphism projection `p : Z ⟶ Y`. -/ p : Z ⟶ Y
  /-- The splitting section `s : Y ⟶ Z`. -/ s : Y ⟶ Z
  /-- Zero-composition relation `k ≫ p = 0`. -/ w : k ≫ p = 0 := by cat_disch
  /-- Splitting identity `s ≫ p = 𝟙 Y`. -/ sec : s ≫ p = 𝟙 Y := by cat_disch
  /-- Witness that `k` is a kernel of `p`. -/ isKernel : IsLimit (KernelFork.ofι k w)
  /-- Unique Schreier decomposition `∃! q : Z → X, ∀ z, z = k (q z) * s (p z)`. -/
  existsUnique_q : ∃! q : Z → X, ∀ z : Z, z = k (q z) * s (p z)

attribute [reassoc (attr := simp)] SchreierSplitExt.w SchreierSplitExt.sec

namespace SchreierSplitExt

variable {X Y : MonCat.{u}}

/-- A morphism between two Schreier split extensions `E₁` and `E₂` with fixed outer monoids
`X` and `Y`. -/
@[ext] structure Hom (E₁ E₂ : SchreierSplitExt X Y) where
  /-- Underlying monoid homomorphism `E₁.Z ⟶ E₂.Z`. -/ hom : E₁.Z ⟶ E₂.Z
  /-- Kernel compatibility `E₁.k ≫ hom = E₂.k`. -/ k_comp : E₁.k ≫ hom = E₂.k := by cat_disch
  /-- Projection compatibility `hom ≫ E₂.p = E₁.p`. -/ comp_p : hom ≫ E₂.p = E₁.p := by cat_disch
  /-- Section compatibility `E₁.s ≫ hom = E₂.s`. -/ s_comp : E₁.s ≫ hom = E₂.s := by cat_disch

attribute [reassoc (attr := simp)] Hom.k_comp Hom.comp_p Hom.s_comp

/-- Schreier split extensions with fixed outer monoids `X` and `Y` form a category. -/
@[simps] instance instCategory : Category (SchreierSplitExt X Y) where
  Hom := Hom
  id E := ⟨𝟙 E.Z, comp_id E.k, id_comp E.p, comp_id E.s⟩
  comp f g := ⟨f.hom ≫ g.hom, by simp, by simp, by simp⟩

@[ext] lemma hom_ext {E₁ E₂ : SchreierSplitExt X Y} {f g : E₁ ⟶ E₂} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp] lemma p_k (E : SchreierSplitExt X Y) (x : X) : E.p (E.k x) = 1 := by
  simpa only [coe_comp, Function.comp_apply, zero_apply] using ConcreteCategory.congr_hom E.w x

@[simp] lemma p_s (E : SchreierSplitExt X Y) (y : Y) : E.p (E.s y) = y :=
  ConcreteCategory.congr_hom E.sec y

@[simp] lemma Hom.k_comp_apply {E₁ E₂ : SchreierSplitExt X Y} (f : E₁ ⟶ E₂) (x : X) :
    f.hom (E₁.k x) = E₂.k x := ConcreteCategory.congr_hom f.k_comp x

@[simp] lemma Hom.comp_p_apply {E₁ E₂ : SchreierSplitExt X Y} (f : E₁ ⟶ E₂) (z : E₁.Z) :
    E₂.p (f.hom z) = E₁.p z := ConcreteCategory.congr_hom f.comp_p z

@[simp] lemma Hom.s_comp_apply {E₁ E₂ : SchreierSplitExt X Y} (f : E₁ ⟶ E₂) (y : Y) :
    f.hom (E₁.s y) = E₂.s y := ConcreteCategory.congr_hom f.s_comp y

/-- The unique Schreier retraction map `E.q : E.Z → X` associated to `E`. -/
noncomputable def q (E : SchreierSplitExt X Y) : E.Z → X := E.existsUnique_q.choose

/-- Defining identity of `E.q`: `z = E.k (E.q z) * E.s (E.p z)`. -/
lemma q_spec (E : SchreierSplitExt X Y) (z : E.Z) : z = E.k (E.q z) * E.s (E.p z) :=
  E.existsUnique_q.choose_spec.1 z

/-- Pointwise uniqueness of `E.q`: any `x : X` with `z = E.k x * E.s (E.p z)` equals `E.q z`. -/
lemma eq_q_of_eq (E : SchreierSplitExt X Y) {z : E.Z} {x : X}
    (h : z = E.k x * E.s (E.p z)) : x = E.q z := by
  classical
  let q' : E.Z → X := fun w ↦ if w = z then x else E.q w
  have hq' : ∀ w : E.Z, w = E.k (q' w) * E.s (E.p w) := fun w ↦ by
    by_cases hw : w = z
    · subst hw; simp only [q', ↓reduceIte]; exact h
    · simp only [q', hw, ↓reduceIte]; exact E.q_spec w
  have huniq : (if z = z then x else E.q z) = E.q z :=
    congr_fun (E.existsUnique_q.choose_spec.2 q' hq') z
  simpa only [↓reduceIte] using huniq

@[simp] lemma q_k (E : SchreierSplitExt X Y) (x : X) : E.q (E.k x) = x :=
  (E.eq_q_of_eq (by simp only [p_k, map_one, mul_one])).symm

@[simp] lemma q_s (E : SchreierSplitExt X Y) (y : Y) : E.q (E.s y) = 1 :=
  (E.eq_q_of_eq (by simp only [p_s, map_one, one_mul])).symm

@[simp] lemma q_k_mul_s (E : SchreierSplitExt X Y) (x : X) (y : Y) : E.q (E.k x * E.s y) = x :=
  (E.eq_q_of_eq (by simp only [map_mul, p_k, p_s, one_mul])).symm

/-- Commutation relation `E.s y * E.k x = E.k (E.q (E.s y * E.k x)) * E.s y`. -/
lemma s_mul_k (E : SchreierSplitExt X Y) (y : Y) (x : X) :
    E.s y * E.k x = E.k (E.q (E.s y * E.k x)) * E.s y := by
  have h := E.q_spec (E.s y * E.k x); rwa [map_mul, E.p_s, E.p_k, mul_one] at h

/-- The projection and section `(E.p, E.s)` of any `SchreierSplitExt` form a Schreier point. -/
lemma isSchreierPoint (E : SchreierSplitExt X Y) : IsSchreierPoint E.p E.s := by
  rw [isSchreierPoint_iff_ker]; refine ⟨E.sec, ?_⟩
  let g : X ⟶ kerObj E.p := (KernelFork.IsLimit.lift' (kerIsLimit E.p) E.k E.w).val
  have hg : ∀ a, kerι E.p (g a) = E.k a :=
    ConcreteCategory.congr_hom (KernelFork.IsLimit.lift' (kerIsLimit E.p) E.k E.w).property
  let f : kerObj E.p ⟶ X := (KernelFork.IsLimit.lift' E.isKernel (kerι E.p) (kerι_comp E.p)).val
  have hf : ∀ a, E.k (f a) = kerι E.p a :=
    ConcreteCategory.congr_hom (KernelFork.IsLimit.lift' E.isKernel (kerι E.p)
        (kerι_comp E.p)).property
  have hfg : f ≫ g = 𝟙 (kerObj E.p) := Fork.IsLimit.hom_ext (kerIsLimit E.p) (by
    ext a; simp only [kerKernelFork, KernelFork.ι_ofι, coe_comp, Function.comp_apply, coe_id,
      id_eq, hg, hf])
  have hfg_apply : ∀ a, g (f a) = a := ConcreteCategory.congr_hom hfg
  refine ⟨fun z ↦ g (E.q z), fun z ↦ by rw [hg]; exact E.q_spec z, fun q' hq' ↦ ?_⟩
  ext z; have hfq : f (q' z) = E.q z := E.eq_q_of_eq (by rw [hf]; exact hq' z)
  rw [← hfg_apply (q' z), hfq]

/-- Split Short Five Lemma for Schreier split extensions: every morphism in `SchreierSplitExt X Y`
is an isomorphism. -/
lemma isIso_of_hom {E₁ E₂ : SchreierSplitExt X Y} (f : E₁ ⟶ E₂) : IsIso f := by
  have hbij : Function.Bijective f.hom.hom := by
    refine ⟨fun z₁ z₂ hz ↦ ?_, fun w ↦ ⟨E₁.k (E₂.q w) * E₁.s (E₂.p w), ?_⟩⟩
    · have hp12 : E₁.p z₁ = E₁.p z₂ := by rw [← f.comp_p_apply z₁, ← f.comp_p_apply z₂, hz]
      have hq_eq : ∀ z : E₁.Z, E₁.q z = E₂.q (f.hom z) := fun z ↦ E₂.eq_q_of_eq (by
        have hspec := congrArg f.hom (E₁.q_spec z)
        simpa only [map_mul, Hom.k_comp_apply, Hom.s_comp_apply, Hom.comp_p_apply] using hspec)
      rw [E₁.q_spec z₁, E₁.q_spec z₂, hq_eq z₁, hq_eq z₂, hz, hp12]
    · simp only [map_mul, Hom.k_comp_apply, Hom.s_comp_apply, ← E₂.q_spec w]
  let e : E₁.Z ≃* E₂.Z := MulEquiv.ofBijective f.hom.hom hbij
  let g : E₂.Z ⟶ E₁.Z := ofHom e.symm.toMonoidHom
  have hfg : f.hom ≫ g = 𝟙 E₁.Z := by ext z; exact e.left_inv z
  have hgf : g ≫ f.hom = 𝟙 E₂.Z := by ext w; exact e.right_inv w
  refine ⟨⟨g, ?_, ?_, ?_⟩, hom_ext hfg, hom_ext hgf⟩
  · rw [← f.k_comp, assoc, hfg, comp_id]
  · rw [← f.comp_p, ← assoc, hgf, id_comp]
  · rw [← f.s_comp, assoc, hfg, comp_id]

/-- Forget the unique Schreier decomposition witness to view `E` as a `SplitShortExact`
sequence in `MonCat`. -/
@[simps] def toSplitShortExact (E : SchreierSplitExt X Y) : SplitShortExact MonCat.{u} :=
  { K := X, A := E.Z, B := Y, k := E.k, f := E.p, s := E.s
    w := E.w, isKernel := E.isKernel, sec := E.sec }

/-- In every `SchreierSplitExt`, the projection `E.p` is the categorical cokernel of `E.k` in
`MonCat`. -/
noncomputable def cokernelIsColimit (E : SchreierSplitExt X Y) :
    IsColimit (CokernelCofork.ofπ E.p E.w) :=
  CokernelCofork.IsColimit.ofπ E.p E.w (fun {W} g _ ↦ E.s ≫ g)
    (fun {W} g hg ↦ by
      ext z
      have hkz : g (E.k (E.q z)) = 1 := by
        simpa only [coe_comp, Function.comp_apply, zero_apply] using
          ConcreteCategory.congr_hom hg (E.q z)
      calc (E.p ≫ E.s ≫ g) z = g (E.k (E.q z)) * g (E.s (E.p z)) := by
            rw [hkz, one_mul]; rfl
        _ = g z := by rw [← map_mul g.hom, ← E.q_spec z])
    (fun {W} _ _ m hm ↦ by rw [← hm, ← assoc, E.sec, id_comp])

/-- Any split short exact sequence in `MonCat` whose middle monoid consists entirely of units
is a `SchreierSplitExt`. -/
noncomputable def ofIsUnitSplitShortExact (S : SplitShortExact MonCat.{u})
    (hZ : ∀ z : S.A, IsUnit z) : SchreierSplitExt S.K S.B :=
  { Z := S.A, k := S.k, p := S.f, s := S.s, w := S.w, sec := S.sec, isKernel := S.isKernel
    existsUnique_q := by
      let u : S.A → S.Aˣ := fun z ↦ (hZ (S.s (S.f z))).unit
      have hu_val : ∀ z : S.A, (u z : S.A) = S.s (S.f z) := fun _ ↦ rfl
      have hk_iff := (isKernel_iff S.k S.f S.w).mp ⟨S.isKernel⟩
      have hex : ∀ z : S.A, ∃ x : S.K, S.k x = z * (u z)⁻¹.val := fun z ↦ by
        refine (hk_iff.2 _).mp ?_
        have hpu : S.f (u z : S.A) = S.f z := ConcreteCategory.congr_hom S.sec (S.f z)
        rw [map_mul S.f.hom, ← hpu, ← map_mul S.f.hom, Units.mul_inv (u z), map_one]
      refine ⟨fun z ↦ (hex z).choose, fun z ↦ ?_, fun q' hq' ↦ ?_⟩
      · rw [(hex z).choose_spec, mul_assoc, ← hu_val z, Units.inv_mul (u z), mul_one]
      · ext z; apply hk_iff.1
        have hmul := congrArg (· * (u z)⁻¹.val) (hq' z); dsimp only at hmul
        rw [← hu_val z, mul_assoc, Units.mul_inv (u z), mul_one] at hmul
        exact hmul.symm.trans (hex z).choose_spec.symm }

/-- When `X`, `Y`, `Z` are groups, every `IsSplitShortExact` diagram in `MonCat` yields a
`SchreierSplitExt`. -/
noncomputable def ofGroupSplitShortExact {X Y Z : Type u} [Group X] [Group Y] [Group Z]
    {k : of X ⟶ of Z} {p : of Z ⟶ of Y} {s : of Y ⟶ of Z}
    (hS : IsSplitShortExact k p s) : SchreierSplitExt (of X) (of Y) :=
  let S : SplitShortExact MonCat.{u} :=
    { K := of X, A := of Z, B := of Y, k := k, f := p, s := s
      w := hS.w, isKernel := hS.isKernel, sec := hS.sec }
  ofIsUnitSplitShortExact S fun (z : Z) ↦ Group.isUnit z

end SchreierSplitExt
end SchreierPointAndExt
end MonCat
