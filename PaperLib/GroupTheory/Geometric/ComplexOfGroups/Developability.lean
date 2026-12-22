module

public import PaperLib.GroupTheory.Geometric.ComplexOfGroups.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Scwol Actions, Quotient Scwols, and Developability of Complexes of Groups

This module formalizes Bridson--Haefliger group actions on scwols without inversions, quotient
scwols, the complex of groups associated to a group action, the development construction
`D(Y, φ)`, and the developability characterization (Bridson--Haefliger III.C.2.15).

## Main declarations

- `GeometricGroupTheory.ScwolAction`: group action on a scwol by automorphisms without inversions.
- `GeometricGroupTheory.QuotientScwol`, `GeometricGroupTheory.QuotientScwolHom`: quotient scwol
  `G \ X` with its `Category` and `IsScwol` instances.
- `GeometricGroupTheory.ComplexOfGroups.ofAction`,
  `GeometricGroupTheory.ComplexOfGroups.ofActionHom`,
  `GeometricGroupTheory.ComplexOfGroups.ofActionHom_isInjectiveOnLocalGroups`: the complex of
  groups associated to a scwol action and its canonical morphism into `Θ(G)`.
- `GeometricGroupTheory.ComplexOfGroups.developmentScwol`,
  `GeometricGroupTheory.ComplexOfGroups.developmentAction`,
  `GeometricGroupTheory.ComplexOfGroups.developmentIso`: the development scwol `D(Y, φ)`,
  its `G`-action, and the isomorphism `Λ ≅ G \ D(Y, φ)` when `φ` is injective on local groups.
- `GeometricGroupTheory.ComplexOfGroups.IsDevelopable`,
  `GeometricGroupTheory.ComplexOfGroups.isDevelopable_of_hom_injective`,
  `GeometricGroupTheory.ComplexOfGroups.isDevelopable_ofAction`,
  `GeometricGroupTheory.ComplexOfGroups.isDevelopable_iff`: developability of a complex of groups
  and its equivalence with the existence of a morphism `Λ → Θ(G)` injective on local groups.

## References

* Joshua L. Faber, *Sheaves over complexes of groups and developability*, arXiv:2202.05899
  (2022) (source licensed under CC BY 4.0).
-/

universe u v w u' v' w'

open CategoryTheory

namespace GeometricGroupTheory

public section

/-! ### Group actions on scwols and quotient scwols -/

/-- An action of a group `G` on a scwol `X` by automorphisms without inversions in the sense of
Bridson--Haefliger III.C.1.11. -/
structure ScwolAction (G : Type w) [Group G] (X : Type u) [Category.{v} X] [IsScwol X]
    extends MulAction G X where
  /-- Action of `g ∈ G` on arrows of `X`. -/
  smulHom : ∀ (g : G) {σ τ : X}, (σ ⟶ τ) → (g • σ ⟶ g • τ)
  /-- `g` preserves identity arrows. -/
  smulHom_id : ∀ (g : G) (σ : X), smulHom g (𝟙 σ) = 𝟙 (g • σ)
  /-- `g` preserves composition of arrows. -/
  smulHom_comp : ∀ (g : G) {σ τ ρ : X} (a : σ ⟶ τ) (b : τ ⟶ ρ),
    smulHom g (a ≫ b) = smulHom g a ≫ smulHom g b
  /-- Action of `1 ∈ G` on arrows agrees with the identity up to `eqToHom`. -/
  one_smulHom : ∀ {σ τ : X} (a : σ ⟶ τ),
    smulHom 1 a = eqToHom (one_smul σ) ≫ a ≫ eqToHom (one_smul τ).symm
  /-- Action of `g * h` on arrows agrees with iterated action up to `eqToHom`. -/
  mul_smulHom : ∀ (g h : G) {σ τ : X} (a : σ ⟶ τ),
    smulHom (g * h) a =
      eqToHom (mul_smul g h σ) ≫ smulHom g (smulHom h a) ≫ eqToHom (mul_smul g h τ).symm
  /-- No inversion: for any non-identity arrow `a : σ ⟶ τ`, no group element sends `σ` to `τ`. -/
  no_inversion : ∀ {σ τ : X} (_a : σ ⟶ τ) (g : G), σ ≠ τ → g • σ ≠ τ
  /-- Fixing the source of an arrow fixes its target. -/
  tgt_eq_of_smul_src_eq : ∀ {σ τ : X} (_a : σ ⟶ τ) (g : G), g • σ = σ → g • τ = τ
  /-- Fixing the source of an arrow fixes the arrow itself up to `eqToHom`. -/
  smulHom_eq_of_smul_src_eq : ∀ {σ τ : X} (a : σ ⟶ τ) (g : G) (hσ : g • σ = σ),
    smulHom g a = eqToHom hσ ≫ a ≫ eqToHom (tgt_eq_of_smul_src_eq a g hσ).symm

namespace ScwolAction

variable {G : Type w} [Group G] {X : Type u} [Category.{v} X] [IsScwol X]

/-- Action of `g ∈ G` on an `eqToHom` morphism. -/
theorem smulHom_eqToHom (A : ScwolAction G X) (g : G) {σ τ : X} (h : σ = τ) :
    let _ := A.toMulAction
    A.smulHom g (eqToHom h) = eqToHom (congrArg (g • ·) h) := by
  let _ := A.toMulAction
  subst h
  simpa using A.smulHom_id g σ

private theorem smulHom_congr (A : ScwolAction G X) {g₁ g₂ : G} (hg : g₁ = g₂)
    {σ τ : X} (a : σ ⟶ τ) :
    let _ := A.toMulAction
    A.smulHom g₁ a =
      eqToHom (congrArg (· • σ) hg) ≫ A.smulHom g₂ a ≫ eqToHom (congrArg (· • τ) hg.symm) := by
  let _ := A.toMulAction
  subst hg
  simp

/-- If `g₁ • σ = g₂ • σ` and `a : σ ⟶ τ`, then `g₁ • τ = g₂ • τ`. -/
theorem tgt_eq_of_smul_eq (A : ScwolAction G X) {σ τ : X} (a : σ ⟶ τ) {g₁ g₂ : G}
    (hσ : let _ := A.toMulAction; g₁ • σ = g₂ • σ) :
    let _ := A.toMulAction; g₁ • τ = g₂ • τ := by
  let _ := A.toMulAction
  have hk : (g₂⁻¹ * g₁) • σ = σ := by
    rw [mul_smul, hσ, inv_smul_smul]
  have hkτ := A.tgt_eq_of_smul_src_eq a (g₂⁻¹ * g₁) hk
  calc
    g₁ • τ = (g₂ * (g₂⁻¹ * g₁)) • τ := by simp
    _ = g₂ • ((g₂⁻¹ * g₁) • τ) := mul_smul g₂ (g₂⁻¹ * g₁) τ
    _ = g₂ • τ := by rw [hkτ]

/-- If `g₁ • σ = g₂ • σ` and `a : σ ⟶ τ`, then `g₁ • a` and `g₂ • a` coincide up to `eqToHom`. -/
theorem smulHom_eq_of_smul_eq (A : ScwolAction G X) {σ τ : X} (a : σ ⟶ τ) {g₁ g₂ : G}
    (hσ : let _ := A.toMulAction; g₁ • σ = g₂ • σ) :
    let _ := A.toMulAction
    A.smulHom g₁ a =
      eqToHom hσ ≫ A.smulHom g₂ a ≫ eqToHom (A.tgt_eq_of_smul_eq a hσ).symm := by
  let _ := A.toMulAction
  have hk : (g₂⁻¹ * g₁) • σ = σ := by
    rw [mul_smul, hσ, inv_smul_smul]
  have h1 : g₁ = g₂ * (g₂⁻¹ * g₁) := by simp
  have hm := A.mul_smulHom g₂ (g₂⁻¹ * g₁) a
  have hka := A.smulHom_eq_of_smul_src_eq a (g₂⁻¹ * g₁) hk
  have hg₂ : A.smulHom g₂ (A.smulHom (g₂⁻¹ * g₁) a) =
      eqToHom (congrArg (g₂ • ·) hk) ≫ A.smulHom g₂ a ≫
        eqToHom (congrArg (g₂ • ·) (A.tgt_eq_of_smul_src_eq a (g₂⁻¹ * g₁) hk).symm) := by
    rw [hka, A.smulHom_comp, A.smulHom_comp, A.smulHom_eqToHom, A.smulHom_eqToHom]
  have hmul : A.smulHom (g₂ * (g₂⁻¹ * g₁)) a =
      eqToHom (by rw [mul_smul, hk] : (g₂ * (g₂⁻¹ * g₁)) • σ = g₂ • σ) ≫
        A.smulHom g₂ a ≫
        eqToHom (by rw [mul_smul, A.tgt_eq_of_smul_src_eq a (g₂⁻¹ * g₁) hk] :
          g₂ • τ = (g₂ * (g₂⁻¹ * g₁)) • τ) := by
    rw [hm, hg₂]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  rw [A.smulHom_congr h1 a, hmul]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

end ScwolAction

/-- The quotient set of objects `G \ X` of a scwol `X` under a group action `A`. -/
def QuotientScwol {G : Type w} [Group G] {X : Type u} [Category.{v} X] [IsScwol X]
    (A : ScwolAction G X) : Type u :=
  Quotient (@MulAction.orbitRel G X _ A.toMulAction)

namespace QuotientScwol

variable {G : Type w} [Group G] {X : Type u} [Category.{v} X] [IsScwol X]

/-- Projection map `X → G \ X` sending an object to its `G`-orbit. -/
def mk (A : ScwolAction G X) (σ : X) : QuotientScwol A :=
  Quotient.mk (@MulAction.orbitRel G X _ A.toMulAction) σ

/-- Chosen orbit representative `liftObj x ∈ X` for each orbit `x ∈ G \ X`. -/
noncomputable def liftObj {A : ScwolAction G X} (x : QuotientScwol A) : X :=
  Quotient.out x

@[simp]
theorem mk_liftObj {A : ScwolAction G X} (x : QuotientScwol A) :
    mk A (liftObj x) = x :=
  Quotient.out_eq x

theorem mk_eq_iff {A : ScwolAction G X} {σ τ : X} :
    mk A σ = mk A τ ↔ let _ := A.toMulAction; ∃ g : G, g • τ = σ := by
  let _ := A.toMulAction
  change Quotient.mk (MulAction.orbitRel G X) σ = Quotient.mk (MulAction.orbitRel G X) τ ↔ _
  rw [Quotient.eq]
  exact MulAction.orbitRel_apply

@[simp]
theorem mk_smul (A : ScwolAction G X) (g : G) (σ : X) :
    let _ := A.toMulAction
    mk A (g • σ) = mk A σ := by
  let _ := A.toMulAction
  exact (mk_eq_iff (A := A)).mpr ⟨g, rfl⟩

end QuotientScwol

/-- Morphisms in the quotient scwol `G \ X`: arrows in `X` starting at `liftObj x` whose target
lies in the orbit `y`. -/
structure QuotientScwolHom {G : Type w} [Group G] {X : Type u} [Category.{v} X] [IsScwol X]
    {A : ScwolAction G X} (x y : QuotientScwol A) : Type (max u v) where
  /-- Target vertex in `X`. -/
  tgt : X
  /-- Underlying arrow in `X` from `liftObj x` to `tgt`. -/
  arrow : QuotientScwol.liftObj x ⟶ tgt
  /-- The target lies in the orbit `y`. -/
  tgt_mk : QuotientScwol.mk A tgt = y

namespace QuotientScwolHom

variable {G : Type w} [Group G] {X : Type u} [Category.{v} X] [IsScwol X]
variable {A : ScwolAction G X}

/-- Extensionality for morphisms in `QuotientScwol A` using `eqToHom` on the target. -/
theorem ext {x y : QuotientScwol A} {f₁ f₂ : QuotientScwolHom x y}
    (ht : f₁.tgt = f₂.tgt) (ha : f₁.arrow ≫ eqToHom ht = f₂.arrow) : f₁ = f₂ := by
  cases f₁
  cases f₂
  dsimp only at ht ha
  subst ht
  simp only [eqToHom_refl, Category.comp_id] at ha
  subst ha
  rfl

/-- Existence of a group element mapping `liftObj y` to `f.tgt`. -/
theorem exists_smul_liftObj_eq {x y : QuotientScwol A} (f : QuotientScwolHom x y) :
    let _ := A.toMulAction
    ∃ k : G, k • QuotientScwol.liftObj y = f.tgt := by
  let _ := A.toMulAction
  have h : QuotientScwol.mk A f.tgt = QuotientScwol.mk A (QuotientScwol.liftObj y) := by
    rw [f.tgt_mk, QuotientScwol.mk_liftObj]
  exact (QuotientScwol.mk_eq_iff (A := A)).mp h

/-- Existence of a group element mapping `f.tgt` to `liftObj y`. -/
theorem exists_smul_tgt_eq {x y : QuotientScwol A} (f : QuotientScwolHom x y) :
    let _ := A.toMulAction
    ∃ h : G, h • f.tgt = QuotientScwol.liftObj y := by
  let _ := A.toMulAction
  rcases f.exists_smul_liftObj_eq with ⟨k, hk⟩
  exact ⟨k⁻¹, by rw [← hk, inv_smul_smul]⟩

/-- Composition of morphisms in `QuotientScwol A` given an explicit transport element `k` with
`k • liftObj y = f.tgt`. -/
noncomputable def compWith {x y z : QuotientScwol A} (f : QuotientScwolHom x y)
    (g : QuotientScwolHom y z) (k : G)
    (hk : let _ := A.toMulAction; k • QuotientScwol.liftObj y = f.tgt) :
    QuotientScwolHom x z :=
  let _ := A.toMulAction
  { tgt := k • g.tgt
    arrow := f.arrow ≫ eqToHom hk.symm ≫ A.smulHom k g.arrow
    tgt_mk := by rw [QuotientScwol.mk_smul, g.tgt_mk] }

/-- Composition in `QuotientScwol A` is independent of the choice of transport element `k`. -/
theorem compWith_eq {x y z : QuotientScwol A} (f : QuotientScwolHom x y)
    (g : QuotientScwolHom y z) {k₁ k₂ : G}
    (hk₁ : let _ := A.toMulAction; k₁ • QuotientScwol.liftObj y = f.tgt)
    (hk₂ : let _ := A.toMulAction; k₂ • QuotientScwol.liftObj y = f.tgt) :
    compWith f g k₁ hk₁ = compWith f g k₂ hk₂ := by
  let _ := A.toMulAction
  have hk : k₁ • QuotientScwol.liftObj y = k₂ • QuotientScwol.liftObj y := hk₁.trans hk₂.symm
  have ht : k₁ • g.tgt = k₂ • g.tgt := A.tgt_eq_of_smul_eq g.arrow hk
  apply QuotientScwolHom.ext ht
  change (f.arrow ≫ eqToHom hk₁.symm ≫ A.smulHom k₁ g.arrow) ≫ eqToHom ht =
    f.arrow ≫ eqToHom hk₂.symm ≫ A.smulHom k₂ g.arrow
  rw [A.smulHom_eq_of_smul_eq g.arrow hk]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Canonical composition of morphisms in `QuotientScwol A`. -/
noncomputable def comp {x y z : QuotientScwol A}
    (f : QuotientScwolHom x y) (g : QuotientScwolHom y z) : QuotientScwolHom x z :=
  compWith f g (Classical.choose f.exists_smul_liftObj_eq)
    (Classical.choose_spec f.exists_smul_liftObj_eq)

theorem comp_eq_compWith {x y z : QuotientScwol A}
    (f : QuotientScwolHom x y) (g : QuotientScwolHom y z) (k : G)
    (hk : let _ := A.toMulAction; k • QuotientScwol.liftObj y = f.tgt) :
    comp f g = compWith f g k hk :=
  compWith_eq f g _ hk

end QuotientScwolHom

/-- Category structure on the quotient scwol `G \ X`. -/
noncomputable instance instCategoryQuotientScwol {G : Type w} [Group G]
    {X : Type u} [Category.{v} X] [IsScwol X] (A : ScwolAction G X) :
    Category.{max u v} (QuotientScwol A) where
  Hom x y := QuotientScwolHom x y
  id x := ⟨QuotientScwol.liftObj x, 𝟙 (QuotientScwol.liftObj x), QuotientScwol.mk_liftObj x⟩
  comp f g := QuotientScwolHom.comp f g
  id_comp {x y} f := by
    let _ := A.toMulAction
    have h1 : (1 : G) • QuotientScwol.liftObj x = QuotientScwol.liftObj x := one_smul G _
    rw [QuotientScwolHom.comp_eq_compWith _ f 1 h1]
    apply QuotientScwolHom.ext (one_smul G f.tgt)
    change (𝟙 _ ≫ eqToHom h1.symm ≫ A.smulHom 1 f.arrow) ≫ eqToHom (one_smul G f.tgt) = f.arrow
    rw [A.one_smulHom f.arrow]
    simp only [Category.id_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id]
  comp_id {x y} f := by
    let _ := A.toMulAction
    rcases f.exists_smul_liftObj_eq with ⟨k, hk⟩
    rw [QuotientScwolHom.comp_eq_compWith f _ k hk]
    apply QuotientScwolHom.ext hk
    change (f.arrow ≫ eqToHom hk.symm ≫ A.smulHom k (𝟙 _)) ≫ eqToHom hk = f.arrow
    rw [A.smulHom_id]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  assoc {w x y z} f g h := by
    let _ := A.toMulAction
    rcases f.exists_smul_liftObj_eq with ⟨k₁, hk₁⟩
    rcases g.exists_smul_liftObj_eq with ⟨k₂, hk₂⟩
    have hfg : QuotientScwolHom.comp f g = QuotientScwolHom.compWith f g k₁ hk₁ :=
      QuotientScwolHom.comp_eq_compWith f g k₁ hk₁
    have hgh : QuotientScwolHom.comp g h = QuotientScwolHom.compWith g h k₂ hk₂ :=
      QuotientScwolHom.comp_eq_compWith g h k₂ hk₂
    have hk₁₂ : (k₁ * k₂) • QuotientScwol.liftObj y = k₁ • g.tgt := by
      rw [mul_smul, hk₂]
    have hk₁₂' : (k₁ * k₂) • QuotientScwol.liftObj y =
        (QuotientScwolHom.compWith f g k₁ hk₁).tgt := hk₁₂
    rw [hfg, hgh, QuotientScwolHom.comp_eq_compWith _ h (k₁ * k₂) hk₁₂',
      QuotientScwolHom.comp_eq_compWith f _ k₁ hk₁]
    apply QuotientScwolHom.ext (mul_smul k₁ k₂ h.tgt)
    change ((f.arrow ≫ eqToHom hk₁.symm ≫ A.smulHom k₁ g.arrow) ≫
        eqToHom hk₁₂.symm ≫ A.smulHom (k₁ * k₂) h.arrow) ≫ eqToHom (mul_smul k₁ k₂ h.tgt) =
      f.arrow ≫ eqToHom hk₁.symm ≫
        A.smulHom k₁ (g.arrow ≫ eqToHom hk₂.symm ≫ A.smulHom k₂ h.arrow)
    rw [A.mul_smulHom k₁ k₂ h.arrow, A.smulHom_comp, A.smulHom_comp, A.smulHom_eqToHom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The quotient `G \ X` of a scwol by a scwol action is a scwol (Bridson--Haefliger III.C.1.12). -/
instance instIsScwolQuotientScwol {G : Type w} [Group G]
    {X : Type u} [Category.{v} X] [IsScwol X] (A : ScwolAction G X) :
    IsScwol (QuotientScwol A) where
  eq_id_of_eq {x} f := by
    let _ := A.toMulAction
    rcases f.exists_smul_liftObj_eq with ⟨k, hk⟩
    have ht : f.tgt = QuotientScwol.liftObj x := by
      by_contra hne
      exact A.no_inversion f.arrow k (Ne.symm hne) hk
    apply QuotientScwolHom.ext ht
    exact IsScwol.hom_self_eq_id (f.arrow ≫ eqToHom ht)
  ne_of_comp_ne {x y z} a b ha hb hxz := by
    let _ := A.toMulAction
    subst hxz
    rcases b.exists_smul_liftObj_eq with ⟨k, hk⟩
    have hne₁ : QuotientScwol.liftObj x ≠ b.tgt := by
      intro h
      apply hb
      have hm := congrArg (QuotientScwol.mk A) h
      rw [QuotientScwol.mk_liftObj, b.tgt_mk] at hm
      exact hm
    have hne₂ : b.tgt ≠ k • a.tgt := by
      intro h
      apply ha
      have hm := congrArg (QuotientScwol.mk A) h
      rw [b.tgt_mk, QuotientScwol.mk_smul, a.tgt_mk] at hm
      exact hm
    have hne₃ : QuotientScwol.liftObj x ≠ k • a.tgt :=
      IsScwol.ne_of_comp_ne (eqToHom hk.symm ≫ A.smulHom k a.arrow) b.arrow hne₂ hne₁
    have horb : QuotientScwol.mk A (k • a.tgt) = QuotientScwol.mk A (QuotientScwol.liftObj x) := by
      rw [QuotientScwol.mk_smul, a.tgt_mk, QuotientScwol.mk_liftObj]
    rcases (QuotientScwol.mk_eq_iff (A := A)).mp horb with ⟨g, hg⟩
    exact A.no_inversion (b.arrow ≫ eqToHom hk.symm ≫ A.smulHom k a.arrow) g hne₃ hg

/-! ### Complex of groups of an action and developability -/

namespace ComplexOfGroups

section OfAction

variable {G : Type w} [Group G] {X : Type u} [Category.{v} X] [IsScwol X]

/-- Chosen transport element `h_a ∈ G` satisfying `h_a • a.tgt = liftObj y`, normalized so that
`h_a = 1` whenever `a.tgt = liftObj y`. -/
noncomputable def actionTransportElem {A : ScwolAction G X} {x y : QuotientScwol A} (a : x ⟶ y) :
    G := by
  classical
  exact if _h : a.tgt = QuotientScwol.liftObj y then 1
    else Classical.choose a.exists_smul_tgt_eq

theorem actionTransportElem_smul {A : ScwolAction G X} {x y : QuotientScwol A} (a : x ⟶ y) :
    let _ := A.toMulAction
    actionTransportElem a • a.tgt = QuotientScwol.liftObj y := by
  let _ := A.toMulAction
  classical
  unfold actionTransportElem
  dsimp only
  split_ifs with h
  · rw [one_smul, h]
  · exact Classical.choose_spec a.exists_smul_tgt_eq

@[simp]
theorem actionTransportElem_id {A : ScwolAction G X} (x : QuotientScwol A) :
    actionTransportElem (𝟙 x) = (1 : G) := by
  classical
  unfold actionTransportElem
  have h : (𝟙 x : QuotientScwolHom x x).tgt = QuotientScwol.liftObj x := rfl
  exact dite_eq_left h

private theorem actionTransportElem_comp_mem {A : ScwolAction G X} {x y z : QuotientScwol A}
    (a : y ⟶ z) (b : x ⟶ y) :
    actionTransportElem a * actionTransportElem b * (actionTransportElem (b ≫ a))⁻¹ ∈
      @MulAction.stabilizer G X _ A.toMulAction (QuotientScwol.liftObj z) := by
  let _ := A.toMulAction
  rw [MulAction.mem_stabilizer_iff]
  have hb_inv : (actionTransportElem b)⁻¹ • QuotientScwol.liftObj y = b.tgt := by
    rw [← actionTransportElem_smul b, inv_smul_smul]
  have hcomp : b ≫ a = QuotientScwolHom.compWith b a (actionTransportElem b)⁻¹ hb_inv :=
    QuotientScwolHom.comp_eq_compWith b a (actionTransportElem b)⁻¹ hb_inv
  have htgt : (b ≫ a).tgt = (actionTransportElem b)⁻¹ • a.tgt := congrArg QuotientScwolHom.tgt hcomp
  have hba_inv : (actionTransportElem (b ≫ a))⁻¹ • QuotientScwol.liftObj z = (b ≫ a).tgt := by
    rw [← actionTransportElem_smul (b ≫ a), inv_smul_smul]
  rw [mul_smul, mul_smul, hba_inv, htgt, smul_inv_smul, actionTransportElem_smul a]

/-- The complex of groups associated to a scwol action `A : ScwolAction G X` over the quotient
scwol `G \ X` (Bridson--Haefliger III.C.1.13). -/
noncomputable def ofAction (A : ScwolAction G X) :
    ComplexOfGroups.{u, max u v, w} (QuotientScwol A) where
  localGroup x := @MulAction.stabilizer G X _ A.toMulAction (QuotientScwol.liftObj x)
  instGroup _ := inferInstance
  hom {x y} a :=
    let _ := A.toMulAction
    { toFun := fun g =>
        ⟨actionTransportElem a * g.val * (actionTransportElem a)⁻¹, by
          rw [MulAction.mem_stabilizer_iff]
          have hg : g.val • QuotientScwol.liftObj x = QuotientScwol.liftObj x :=
            (MulAction.mem_stabilizer_iff).mp g.property
          have hgt : g.val • a.tgt = a.tgt := A.tgt_eq_of_smul_src_eq a.arrow g.val hg
          have ha_inv : (actionTransportElem a)⁻¹ • QuotientScwol.liftObj y = a.tgt := by
            rw [← actionTransportElem_smul a, inv_smul_smul]
          rw [mul_smul, mul_smul, ha_inv, hgt, actionTransportElem_smul a]⟩
      map_one' := by ext; simp
      map_mul' := fun g₁ g₂ => by ext; simp [mul_assoc] }
  hom_injective {x y} a g₁ g₂ h := by
    have hval := congrArg Subtype.val h
    dsimp only at hval
    ext
    exact mul_left_cancel (mul_right_cancel hval)
  hom_id x := by
    ext g
    simp
  twist {x y z} a b :=
    ⟨actionTransportElem a * actionTransportElem b * (actionTransportElem (b ≫ a))⁻¹,
      actionTransportElem_comp_mem a b⟩
  twist_id_left {x y} a := by
    ext
    change actionTransportElem (𝟙 y) * actionTransportElem a *
      (actionTransportElem (a ≫ 𝟙 y))⁻¹ = 1
    simp
  twist_id_right {x y} a := by
    ext
    change actionTransportElem a * actionTransportElem (𝟙 x) *
      (actionTransportElem (𝟙 x ≫ a))⁻¹ = 1
    simp
  hom_comp {x y z} a b g := by
    ext
    change (actionTransportElem a * actionTransportElem b * (actionTransportElem (b ≫ a))⁻¹) *
        (actionTransportElem (b ≫ a) * g.val * (actionTransportElem (b ≫ a))⁻¹) *
        (actionTransportElem a * actionTransportElem b * (actionTransportElem (b ≫ a))⁻¹)⁻¹ =
      actionTransportElem a * (actionTransportElem b * g.val * (actionTransportElem b)⁻¹) *
        (actionTransportElem a)⁻¹
    simp [mul_assoc]
  cocycle {w x y z} a b c := by
    ext
    change (actionTransportElem a *
          (actionTransportElem b * actionTransportElem c * (actionTransportElem (c ≫ b))⁻¹) *
          (actionTransportElem a)⁻¹) *
        (actionTransportElem a * actionTransportElem (c ≫ b) *
          (actionTransportElem ((c ≫ b) ≫ a))⁻¹) =
      (actionTransportElem a * actionTransportElem b * (actionTransportElem (b ≫ a))⁻¹) *
        (actionTransportElem (b ≫ a) * actionTransportElem c *
          (actionTransportElem (c ≫ (b ≫ a)))⁻¹)
    rw [Category.assoc]
    simp [mul_assoc]

private noncomputable def ofActionLocalSubtype (A : ScwolAction G X) (x : QuotientScwol A) :
    (ofAction A).localGroup x →* G :=
  Subgroup.subtype (@MulAction.stabilizer G X _ A.toMulAction (QuotientScwol.liftObj x))

/-- Canonical morphism `G \ X → Θ(G)` from the complex of groups of a scwol action into the
acting group `G`. -/
noncomputable def ofActionHom (A : ScwolAction G X) :
    (ofAction A).Hom (ofGroup.{u'} G) :=
  ofGroupHomMk
    (ofActionLocalSubtype A)
    (fun a => actionTransportElem a)
    (fun a g => by
      change actionTransportElem a * g.val * (actionTransportElem a)⁻¹ =
        actionTransportElem a * g.val * (actionTransportElem a)⁻¹
      rfl)
    (fun a b => by
      change (actionTransportElem a * actionTransportElem b * (actionTransportElem (b ≫ a))⁻¹) *
          actionTransportElem (b ≫ a) = actionTransportElem a * actionTransportElem b
      simp [mul_assoc])

/-- The canonical morphism `ofActionHom A` is injective on every local group. -/
theorem ofActionHom_isInjectiveOnLocalGroups (A : ScwolAction G X) :
    (ofActionHom.{u, v, w, u'} A).IsInjectiveOnLocalGroups := by
  rw [Hom.isInjectiveOnLocalGroups_iff]
  intro x
  have hloc : (ofActionHom.{u, v, w, u'} A).localHom x = ofActionLocalSubtype A x := by
    unfold ofActionHom
    apply ofGroupHomMk_localHom
    · intro _ _ _ _; rfl
    · intro _ _ _ a b
      change (actionTransportElem a * actionTransportElem b * (actionTransportElem (b ≫ a))⁻¹) *
          actionTransportElem (b ≫ a) = actionTransportElem a * actionTransportElem b
      simp [mul_assoc]
  rw [hloc]
  exact Subtype.val_injective

end OfAction

/-! ### The development scwol `D(Y, φ)` and developability -/

section Development

variable {Y : Type u} [Category.{v} Y] [IsScwol Y]
variable {Λ : ComplexOfGroups.{u, v, w} Y} {G : Type w'} [Group G]

/-- Local group homomorphism `Λ.localGroup σ →* G` extracted from `φ : Λ → Θ(G)`. -/
@[expose]
def ofGroupLocalHom (φ : Λ.Hom (ofGroup.{u'} G)) (σ : Y) : Λ.localGroup σ →* G :=
  φ.localHom σ

/-- Arrow element in `G` extracted from `φ : Λ → Θ(G)`. -/
@[expose]
def ofGroupElem (φ : Λ.Hom (ofGroup.{u'} G)) {σ τ : Y} (a : σ ⟶ τ) : G :=
  φ.elem a

private theorem ofGroup_comp_eq (φ : Λ.Hom (ofGroup.{u'} G)) {σ τ ρ : Y}
    (a : τ ⟶ ρ) (b : σ ⟶ τ) :
    ofGroupLocalHom φ ρ (Λ.twist a b) * ofGroupElem φ (b ≫ a) =
      ofGroupElem φ a * ofGroupElem φ b := by
  have h := φ.comp_eq a b
  change ofGroupLocalHom φ ρ (Λ.twist a b) * ofGroupElem φ (b ≫ a) =
    ofGroupElem φ a * ofGroupElem φ b * 1 at h
  rwa [mul_one] at h

/-- Right-translation coset map `g φ_σ(G_σ) ↦ g φ(a)⁻¹ φ_τ(G_τ)` attached to an arrow `a : σ ⟶ τ`
and a morphism `φ : Λ → Θ(G)`. -/
def devTargetCoset (φ : Λ.Hom (ofGroup.{u'} G)) {σ τ : Y} (a : σ ⟶ τ) :
    G ⧸ (ofGroupLocalHom φ σ).range → G ⧸ (ofGroupLocalHom φ τ).range :=
  Quotient.lift
    (fun g : G => (QuotientGroup.mk (g * (ofGroupElem φ a)⁻¹) : G ⧸ (ofGroupLocalHom φ τ).range))
    (by
      intro g₁ g₂ h
      change (QuotientGroup.leftRel (ofGroupLocalHom φ σ).range) g₁ g₂ at h
      rw [QuotientGroup.leftRel_apply] at h
      rcases h with ⟨k, hk⟩
      apply Quotient.sound
      change (QuotientGroup.leftRel (ofGroupLocalHom φ τ).range) _ _
      rw [QuotientGroup.leftRel_apply]
      refine ⟨Λ.hom a k, ?_⟩
      have had : ofGroupElem φ a * ofGroupLocalHom φ σ k * (ofGroupElem φ a)⁻¹ =
          ofGroupLocalHom φ τ (Λ.hom a k) := φ.ad_eq a k
      change ofGroupLocalHom φ τ (Λ.hom a k) =
        (g₁ * (ofGroupElem φ a)⁻¹)⁻¹ * (g₂ * (ofGroupElem φ a)⁻¹)
      rw [← had, hk]
      simp [mul_assoc])

@[simp]
theorem devTargetCoset_mk (φ : Λ.Hom (ofGroup.{u'} G)) {σ τ : Y} (a : σ ⟶ τ) (g : G) :
    devTargetCoset φ a (QuotientGroup.mk g : G ⧸ (ofGroupLocalHom φ σ).range) =
      (QuotientGroup.mk (g * (ofGroupElem φ a)⁻¹) : G ⧸ (ofGroupLocalHom φ τ).range) := by
  simp [devTargetCoset]

theorem devTargetCoset_smul (φ : Λ.Hom (ofGroup.{u'} G)) {σ τ : Y} (a : σ ⟶ τ)
    (g : G) (c : G ⧸ (ofGroupLocalHom φ σ).range) :
    devTargetCoset φ a (g • c) = g • devTargetCoset φ a c := by
  refine Quotient.inductionOn c fun k => ?_
  change devTargetCoset φ a (QuotientGroup.mk (g * k)) =
    g • devTargetCoset φ a (QuotientGroup.mk k)
  rw [devTargetCoset_mk, devTargetCoset_mk]
  change (QuotientGroup.mk ((g * k) * (ofGroupElem φ a)⁻¹) : G ⧸ (ofGroupLocalHom φ τ).range) =
    (QuotientGroup.mk (g * (k * (ofGroupElem φ a)⁻¹)) : G ⧸ (ofGroupLocalHom φ τ).range)
  rw [mul_assoc]

@[simp]
theorem devTargetCoset_id (φ : Λ.Hom (ofGroup.{u'} G)) (σ : Y)
    (c : G ⧸ (ofGroupLocalHom φ σ).range) :
    devTargetCoset φ (𝟙 σ) c = c := by
  refine Quotient.inductionOn c fun g => ?_
  change devTargetCoset φ (𝟙 σ) (QuotientGroup.mk g) = QuotientGroup.mk g
  rw [devTargetCoset_mk]
  have hid : ofGroupElem φ (𝟙 σ) = 1 := φ.elem_id σ
  rw [hid, inv_one, mul_one]

theorem devTargetCoset_comp (φ : Λ.Hom (ofGroup.{u'} G)) {σ τ ρ : Y}
    (b : σ ⟶ τ) (a : τ ⟶ ρ) (c : G ⧸ (ofGroupLocalHom φ σ).range) :
    devTargetCoset φ a (devTargetCoset φ b c) = devTargetCoset φ (b ≫ a) c := by
  refine Quotient.inductionOn c fun g => ?_
  change devTargetCoset φ a (devTargetCoset φ b (QuotientGroup.mk g)) =
    devTargetCoset φ (b ≫ a) (QuotientGroup.mk g)
  rw [devTargetCoset_mk, devTargetCoset_mk, devTargetCoset_mk]
  apply Quotient.sound
  change (QuotientGroup.leftRel (ofGroupLocalHom φ ρ).range) _ _
  rw [QuotientGroup.leftRel_apply]
  refine ⟨Λ.twist a b, ?_⟩
  have hcomp := ofGroup_comp_eq φ a b
  have hinv : ofGroupElem φ a * ofGroupElem φ b * (ofGroupElem φ (b ≫ a))⁻¹ =
      ofGroupLocalHom φ ρ (Λ.twist a b) := by
    rw [← hcomp]
    simp [mul_assoc]
  change ofGroupLocalHom φ ρ (Λ.twist a b) =
    (g * (ofGroupElem φ b)⁻¹ * (ofGroupElem φ a)⁻¹)⁻¹ * (g * (ofGroupElem φ (b ≫ a))⁻¹)
  rw [← hinv]
  simp [mul_assoc]

/-- Objects of the development scwol `D(Y, φ)` associated to `φ : Λ → Θ(G)`
(Bridson--Haefliger III.C.2.13): pairs `(σ, g φ_σ(G_σ))` with `σ ∈ Obj(Y)` and
`g φ_σ(G_σ) ∈ G / φ_σ(G_σ)`. -/
structure developmentScwol (φ : Λ.Hom (ofGroup.{u'} G)) : Type (max u w') where
  /-- Base object in `Y`. -/
  obj : Y
  /-- Left coset in `G / φ_{obj}(G_{obj})`. -/
  coset : G ⧸ (ofGroupLocalHom φ obj).range

private theorem developmentScwol_coset_eq {φ : Λ.Hom (ofGroup.{u'} G)} {σ : Y}
    {c₁ c₂ : G ⧸ (ofGroupLocalHom φ σ).range}
    (h : (⟨σ, c₁⟩ : developmentScwol φ) = ⟨σ, c₂⟩) : c₁ = c₂ := by
  cases h
  rfl

private theorem developmentScwol_mk_eqToHom_id {φ : Λ.Hom (ofGroup.{u'} G)}
    (u : developmentScwol φ) {σ : Y} (hu : u.obj = σ) :
    (⟨σ, devTargetCoset φ (eqToHom hu ≫ 𝟙 σ) u.coset⟩ : developmentScwol φ) = u := by
  cases u with
  | mk s cs =>
    dsimp only at hu
    subst hu
    simp

/-- Morphisms in the development scwol `D(Y, φ)`: arrows `a : x.obj ⟶ y.obj` in `Y` carrying
`x.coset` to `y.coset` via `devTargetCoset φ a`. -/
structure developmentHom {φ : Λ.Hom (ofGroup.{u'} G)}
    (x y : developmentScwol φ) : Type v where
  /-- Underlying arrow in `Y`. -/
  arrow : x.obj ⟶ y.obj
  /-- Compatibility of cosets along `arrow`. -/
  coset_eq : devTargetCoset φ arrow x.coset = y.coset

@[ext]
theorem developmentHom.ext {φ : Λ.Hom (ofGroup.{u'} G)} {x y : developmentScwol φ}
    {f₁ f₂ : developmentHom x y} (h : f₁.arrow = f₂.arrow) : f₁ = f₂ := by
  cases f₁; cases f₂; simp_all

/-- Category structure on the development scwol `D(Y, φ)`. -/
instance instCategoryDevelopmentScwol (φ : Λ.Hom (ofGroup.{u'} G)) :
    Category.{v} (developmentScwol φ) where
  Hom x y := developmentHom x y
  id x := ⟨𝟙 x.obj, devTargetCoset_id φ x.obj x.coset⟩
  comp f g := ⟨f.arrow ≫ g.arrow, by
    rw [← devTargetCoset_comp φ f.arrow g.arrow, f.coset_eq, g.coset_eq]⟩
  id_comp f := by apply developmentHom.ext; exact Category.id_comp f.arrow
  comp_id f := by apply developmentHom.ext; exact Category.comp_id f.arrow
  assoc f g h := by apply developmentHom.ext; exact Category.assoc f.arrow g.arrow h.arrow

private theorem developmentScwol_obj_ne_of_ne {φ : Λ.Hom (ofGroup.{u'} G)}
    {x y : developmentScwol φ} (f : x ⟶ y) (hne : x ≠ y) : x.obj ≠ y.obj := by
  intro hobj
  apply hne
  cases x with
  | mk σ c₁ =>
    cases y with
    | mk τ c₂ =>
      dsimp only at hobj
      subst hobj
      have ha : f.arrow = 𝟙 σ := IsScwol.hom_self_eq_id f.arrow
      have hc : c₁ = c₂ := by
        have h := f.coset_eq
        rw [ha, devTargetCoset_id] at h
        exact h
      subst hc
      rfl

/-- The development `D(Y, φ)` is a scwol. -/
instance instIsScwolDevelopmentScwol (φ : Λ.Hom (ofGroup.{u'} G)) :
    IsScwol (developmentScwol φ) where
  eq_id_of_eq {x} f := by
    apply developmentHom.ext
    exact IsScwol.hom_self_eq_id f.arrow
  ne_of_comp_ne {x y z} a b ha hb hxz := by
    have h1 : x.obj ≠ y.obj := developmentScwol_obj_ne_of_ne b hb
    have h2 : y.obj ≠ z.obj := developmentScwol_obj_ne_of_ne a ha
    have h3 : x.obj ≠ z.obj := IsScwol.ne_of_comp_ne a.arrow b.arrow h2 h1
    exact h3 (congrArg developmentScwol.obj hxz)

private theorem developmentScwol_eqToHom_arrow {φ : Λ.Hom (ofGroup.{u'} G)}
    {x y : developmentScwol φ} (h : x = y) :
    (eqToHom h).arrow = eqToHom (congrArg developmentScwol.obj h) := by
  subst h
  rfl

/-- Canonical left action of `G` on the development scwol `D(Y, φ)` without inversions. -/
def developmentAction (φ : Λ.Hom (ofGroup.{u'} G)) :
    ScwolAction G (developmentScwol φ) where
  smul g x := ⟨x.obj, g • x.coset⟩
  one_smul x := by
    cases x with
    | mk σ c =>
      change developmentScwol.mk σ ((1 : G) • c) = developmentScwol.mk σ c
      rw [one_smul]
  mul_smul g h x := by
    cases x with
    | mk σ c =>
      change developmentScwol.mk σ ((g * h) • c) = developmentScwol.mk σ (g • h • c)
      rw [mul_smul]
  smulHom g {x y} f := ⟨f.arrow, by
    change devTargetCoset φ f.arrow (g • x.coset) = g • y.coset
    rw [devTargetCoset_smul, f.coset_eq]⟩
  smulHom_id _ _ := rfl
  smulHom_comp _ {_ _ _} _ _ := by
    apply developmentHom.ext
    rfl
  one_smulHom {x y} f := by
    apply developmentHom.ext
    have h1 : (⟨x.obj, (1 : G) • x.coset⟩ : developmentScwol φ) = x := by
      cases x; congr 1; exact one_smul G _
    have h2 : y = ⟨y.obj, (1 : G) • y.coset⟩ := by
      cases y; congr 1; exact (one_smul G _).symm
    change f.arrow = (eqToHom h1).arrow ≫ f.arrow ≫ (eqToHom h2).arrow
    rw [developmentScwol_eqToHom_arrow, developmentScwol_eqToHom_arrow]
    simp
  mul_smulHom g h {x y} f := by
    apply developmentHom.ext
    have h1 : (⟨x.obj, (g * h) • x.coset⟩ : developmentScwol φ) = ⟨x.obj, g • h • x.coset⟩ := by
      cases x; congr 1; exact mul_smul g h _
    have h2 : (⟨y.obj, g • h • y.coset⟩ : developmentScwol φ) = ⟨y.obj, (g * h) • y.coset⟩ := by
      cases y; congr 1; exact (mul_smul g h _).symm
    change f.arrow = (eqToHom h1).arrow ≫ f.arrow ≫ (eqToHom h2).arrow
    rw [developmentScwol_eqToHom_arrow, developmentScwol_eqToHom_arrow]
    simp
  no_inversion {x y} f g hne heq := by
    have hobj : x.obj ≠ y.obj := developmentScwol_obj_ne_of_ne f hne
    have heq' : (⟨x.obj, g • x.coset⟩ : developmentScwol φ) = y := heq
    have h2 := congrArg developmentScwol.obj heq'
    exact hobj h2
  tgt_eq_of_smul_src_eq {x y} f g hx := by
    cases x with
    | mk σ c₁ =>
      cases y with
      | mk τ c₂ =>
        have hc₁ : g • c₁ = c₁ := developmentScwol_coset_eq hx
        have hc₂ : g • c₂ = c₂ := by
          have hfc : devTargetCoset φ f.arrow c₁ = c₂ := f.coset_eq
          rw [← hfc, ← devTargetCoset_smul, hc₁]
        change developmentScwol.mk τ (g • c₂) = developmentScwol.mk τ c₂
        rw [hc₂]
  smulHom_eq_of_smul_src_eq {x y} f g hx := by
    apply developmentHom.ext
    have hy : (⟨y.obj, g • y.coset⟩ : developmentScwol φ) = y := by
      cases x with
      | mk σ c₁ =>
        cases y with
        | mk τ c₂ =>
          have hc₁ : g • c₁ = c₁ := developmentScwol_coset_eq hx
          have hfc : devTargetCoset φ f.arrow c₁ = c₂ := f.coset_eq
          have hc₂ : g • c₂ = c₂ := by rw [← hfc, ← devTargetCoset_smul, hc₁]
          change developmentScwol.mk τ (g • c₂) = developmentScwol.mk τ c₂
          rw [hc₂]
    change f.arrow = (eqToHom hx).arrow ≫ f.arrow ≫ (eqToHom hy.symm).arrow
    rw [developmentScwol_eqToHom_arrow, developmentScwol_eqToHom_arrow]
    simp

private theorem developmentAction_orbit_iff (φ : Λ.Hom (ofGroup.{u'} G))
    (x y : developmentScwol φ) :
    QuotientScwol.mk (developmentAction φ) x = QuotientScwol.mk (developmentAction φ) y ↔
      x.obj = y.obj := by
  rw [QuotientScwol.mk_eq_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact (congrArg developmentScwol.obj hg).symm
  · intro hobj
    cases x with
    | mk σ c₁ =>
      cases y with
      | mk τ c₂ =>
        dsimp only at hobj
        subst hobj
        refine Quotient.inductionOn c₁ fun g₁ => Quotient.inductionOn c₂ fun g₂ => ?_
        refine ⟨g₁ * g₂⁻¹, ?_⟩
        change developmentScwol.mk σ
            ((g₁ * g₂⁻¹) • (QuotientGroup.mk g₂ : G ⧸ (ofGroupLocalHom φ σ).range)) =
          developmentScwol.mk σ (QuotientGroup.mk g₁ : G ⧸ (ofGroupLocalHom φ σ).range)
        congr 1
        change (QuotientGroup.mk ((g₁ * g₂⁻¹) * g₂) : G ⧸ (ofGroupLocalHom φ σ).range) =
          (QuotientGroup.mk g₁ : G ⧸ (ofGroupLocalHom φ σ).range)
        simp

private noncomputable def developmentQuotientObj (φ : Λ.Hom (ofGroup.{u'} G)) (σ : Y) :
    QuotientScwol (developmentAction φ) :=
  QuotientScwol.mk (developmentAction φ)
    ⟨σ, (QuotientGroup.mk 1 : G ⧸ (ofGroupLocalHom φ σ).range)⟩

private theorem developmentLiftObj_obj (φ : Λ.Hom (ofGroup.{u'} G)) (σ : Y) :
    (QuotientScwol.liftObj (developmentQuotientObj φ σ)).obj = σ := by
  have h := QuotientScwol.mk_liftObj (developmentQuotientObj φ σ)
  exact (developmentAction_orbit_iff φ _ _).mp h

private noncomputable def developmentRep (φ : Λ.Hom (ofGroup.{u'} G)) (σ : Y) : G :=
  Quotient.out (QuotientScwol.liftObj (developmentQuotientObj φ σ)).coset

private theorem developmentRep_mk (φ : Λ.Hom (ofGroup.{u'} G)) (σ : Y) :
    (QuotientGroup.mk (developmentRep φ σ) : G ⧸ (ofGroupLocalHom φ
        (QuotientScwol.liftObj (developmentQuotientObj φ σ)).obj).range) =
      (QuotientScwol.liftObj (developmentQuotientObj φ σ)).coset :=
  Quotient.out_eq _

private theorem development_mem_stabilizer_iff (φ : Λ.Hom (ofGroup.{u'} G)) (σ : Y) (g : G) :
    g ∈ @MulAction.stabilizer G (developmentScwol φ) _ (developmentAction φ).toMulAction
        (QuotientScwol.liftObj (developmentQuotientObj φ σ)) ↔
      (developmentRep φ σ)⁻¹ * g * developmentRep φ σ ∈ (ofGroupLocalHom φ σ).range := by
  let _ := (developmentAction φ).toMulAction
  have hu : (QuotientScwol.liftObj (developmentQuotientObj φ σ)).obj = σ :=
    developmentLiftObj_obj φ σ
  have hrep : (QuotientGroup.mk (developmentRep φ σ) :
      G ⧸ (ofGroupLocalHom φ (QuotientScwol.liftObj (developmentQuotientObj φ σ)).obj).range) =
      (QuotientScwol.liftObj (developmentQuotientObj φ σ)).coset :=
    developmentRep_mk φ σ
  set r : G := developmentRep φ σ
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro hg
    have hc : g • (QuotientScwol.liftObj (developmentQuotientObj φ σ)).coset =
        (QuotientScwol.liftObj (developmentQuotientObj φ σ)).coset := by
      cases hq : QuotientScwol.liftObj (developmentQuotientObj φ σ) with
      | mk s cs =>
        rw [hq] at hg
        exact developmentScwol_coset_eq hg
    rw [← hrep] at hc
    have hc' : (QuotientGroup.mk (g * r) :
        G ⧸ (ofGroupLocalHom φ (QuotientScwol.liftObj (developmentQuotientObj φ σ)).obj).range) =
        QuotientGroup.mk r := hc
    have hrel := Quotient.exact hc'
    change (QuotientGroup.leftRel _) _ _ at hrel
    rw [QuotientGroup.leftRel_apply] at hrel
    have hmem : r⁻¹ * g * r ∈
        (ofGroupLocalHom φ (QuotientScwol.liftObj (developmentQuotientObj φ σ)).obj).range := by
      have hinv := Subgroup.inv_mem _ hrel
      simpa [mul_assoc] using hinv
    rwa [hu] at hmem
  · intro hmem
    rw [← hu] at hmem
    have hrel : (QuotientGroup.leftRel
        (ofGroupLocalHom φ (QuotientScwol.liftObj (developmentQuotientObj φ σ)).obj).range)
        (g * r) r := by
      rw [QuotientGroup.leftRel_apply]
      have hinv := Subgroup.inv_mem _ hmem
      simpa [mul_assoc] using hinv
    have hc : g • (QuotientScwol.liftObj (developmentQuotientObj φ σ)).coset =
        (QuotientScwol.liftObj (developmentQuotientObj φ σ)).coset := by
      rw [← hrep]
      exact Quotient.sound hrel
    cases hq : QuotientScwol.liftObj (developmentQuotientObj φ σ) with
    | mk s cs =>
      rw [hq] at hc
      change developmentScwol.mk s (g • cs) = developmentScwol.mk s cs
      rw [hc]

private theorem devTargetCoset_comp_eq {φ : Λ.Hom (ofGroup.{u'} G)}
    {σ τ ρ : Y} (b : σ ⟶ τ) (a : τ ⟶ ρ)
    (uσ uτ : developmentScwol φ) (huσ : uσ.obj = σ) (huτ : uτ.obj = τ)
    (k : G)
    (hk : (⟨uτ.obj, k • uτ.coset⟩ : developmentScwol φ) =
      ⟨τ, devTargetCoset φ (eqToHom huσ ≫ b) uσ.coset⟩) :
    devTargetCoset φ (eqToHom huσ ≫ (b ≫ a)) uσ.coset =
      k • devTargetCoset φ (eqToHom huτ ≫ a) uτ.coset := by
  cases uτ with
  | mk s cs =>
    dsimp only at huτ hk
    subst huτ
    have hkc : k • cs = devTargetCoset φ (eqToHom huσ ≫ b) uσ.coset :=
      developmentScwol_coset_eq hk
    rw [← devTargetCoset_smul, hkc, devTargetCoset_comp]
    simp [Category.assoc]

private noncomputable def developmentQuotientFunctor (φ : Λ.Hom (ofGroup.{u'} G)) :
    Y ⥤ QuotientScwol (developmentAction φ) where
  obj := developmentQuotientObj φ
  map {σ τ} a :=
    let u := QuotientScwol.liftObj (developmentQuotientObj φ σ)
    let a' : u.obj ⟶ τ := eqToHom (developmentLiftObj_obj φ σ) ≫ a
    { tgt := ⟨τ, devTargetCoset φ a' u.coset⟩
      arrow := ⟨a', rfl⟩
      tgt_mk := (developmentAction_orbit_iff φ _ _).mpr rfl }
  map_id σ := by
    have ht : (⟨σ, devTargetCoset φ (eqToHom (developmentLiftObj_obj φ σ) ≫ 𝟙 σ)
        (QuotientScwol.liftObj (developmentQuotientObj φ σ)).coset⟩ : developmentScwol φ) =
        QuotientScwol.liftObj (developmentQuotientObj φ σ) :=
      developmentScwol_mk_eqToHom_id _ (developmentLiftObj_obj φ σ)
    apply QuotientScwolHom.ext ht
    apply developmentHom.ext
    change (eqToHom (developmentLiftObj_obj φ σ) ≫ 𝟙 σ) ≫ (eqToHom ht).arrow =
      𝟙 (QuotientScwol.liftObj (developmentQuotientObj φ σ)).obj
    rw [developmentScwol_eqToHom_arrow]
    simp
  map_comp {σ τ ρ} b a := by
    let _ := (developmentAction φ).toMulAction
    have huσ : (QuotientScwol.liftObj (developmentQuotientObj φ σ)).obj = σ :=
      developmentLiftObj_obj φ σ
    have huτ : (QuotientScwol.liftObj (developmentQuotientObj φ τ)).obj = τ :=
      developmentLiftObj_obj φ τ
    let fb : developmentQuotientObj φ σ ⟶ developmentQuotientObj φ τ :=
      { tgt := ⟨τ, devTargetCoset φ (eqToHom huσ ≫ b)
          (QuotientScwol.liftObj (developmentQuotientObj φ σ)).coset⟩
        arrow := ⟨eqToHom huσ ≫ b, rfl⟩
        tgt_mk := (developmentAction_orbit_iff φ _ _).mpr rfl }
    let fa : developmentQuotientObj φ τ ⟶ developmentQuotientObj φ ρ :=
      { tgt := ⟨ρ, devTargetCoset φ (eqToHom huτ ≫ a)
          (QuotientScwol.liftObj (developmentQuotientObj φ τ)).coset⟩
        arrow := ⟨eqToHom huτ ≫ a, rfl⟩
        tgt_mk := (developmentAction_orbit_iff φ _ _).mpr rfl }
    rcases fb.exists_smul_liftObj_eq with ⟨k, hk⟩
    change _ = QuotientScwolHom.comp fb fa
    rw [QuotientScwolHom.comp_eq_compWith fb fa k hk]
    have ht : (⟨ρ, devTargetCoset φ (eqToHom huσ ≫ (b ≫ a))
        (QuotientScwol.liftObj (developmentQuotientObj φ σ)).coset⟩ : developmentScwol φ) =
        k • fa.tgt := by
      change developmentScwol.mk ρ (devTargetCoset φ (eqToHom huσ ≫ (b ≫ a))
          (QuotientScwol.liftObj (developmentQuotientObj φ σ)).coset) =
        developmentScwol.mk ρ (k • devTargetCoset φ (eqToHom huτ ≫ a)
          (QuotientScwol.liftObj (developmentQuotientObj φ τ)).coset)
      congr 1
      exact devTargetCoset_comp_eq b a _ _ huσ huτ k hk
    apply QuotientScwolHom.ext ht
    apply developmentHom.ext
    have hhk_obj : (k • QuotientScwol.liftObj (developmentQuotientObj φ τ)).obj =
        (QuotientScwol.liftObj (developmentQuotientObj φ τ)).obj := rfl
    have hfa_obj : (k • fa.tgt).obj = ρ := rfl
    change (eqToHom huσ ≫ (b ≫ a)) ≫ (eqToHom ht).arrow =
      (eqToHom huσ ≫ b) ≫ (eqToHom hk.symm).arrow ≫ (eqToHom huτ ≫ a)
    rw [developmentScwol_eqToHom_arrow, developmentScwol_eqToHom_arrow]
    have h1 : eqToHom (congrArg developmentScwol.obj ht) = eqToHom hfa_obj.symm := rfl
    have h2 : eqToHom (congrArg developmentScwol.obj hk.symm) =
        eqToHom (huτ.symm.trans hhk_obj.symm) := rfl
    rw [h1, h2]
    change (eqToHom huσ ≫ (b ≫ a)) ≫ eqToHom (rfl : ρ = ρ) =
      (eqToHom huσ ≫ b) ≫ eqToHom huτ.symm ≫ eqToHom huτ ≫ a
    simp [Category.assoc]

private theorem heq_of_eqToHom_conj {C : Type*} [Category C] {x₁ x₂ y₁ y₂ : C}
    (h₁ : x₁ = y₁) (h₂ : x₂ = y₂) (f : x₁ ⟶ x₂) (g : y₁ ⟶ y₂)
    (h : f = eqToHom h₁ ≫ g ≫ eqToHom h₂.symm) : HEq f g := by
  subst h₁
  subst h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  rw [h]

/-- General criterion: a morphism `α : Λ → Λ'` whose underlying scwol functor is a bijection on
objects and hom-sets and whose local homomorphisms are bijective yields an isomorphism `Λ ≅ Λ'`. -/
private noncomputable def isoOfBijectiveBH {X₁ : Type u} [Category.{v} X₁] [IsScwol X₁]
    {X₂ : Type u'} [Category.{v'} X₂] [IsScwol X₂]
    {Λ₁ : ComplexOfGroups.{u, v, w} X₁} {Λ₂ : ComplexOfGroups.{u', v', w'} X₂}
    (α : Λ₁.Hom Λ₂)
    (objInv : X₂ → X₁)
    (hleft : ∀ σ, objInv (α.scwolFunctor.obj σ) = σ)
    (hright : ∀ τ, α.scwolFunctor.obj (objInv τ) = τ)
    (hmap : ∀ σ τ, Function.Bijective (α.scwolFunctor.map (X := σ) (Y := τ)))
    (hloc : ∀ σ, Function.Bijective (α.localHom σ)) : Λ₁.Iso Λ₂ := by
  classical
  let F : BHCategory Λ₁ ⥤ BHCategory Λ₂ := α.toBHFunctor
  let objInvBH : BHCategory Λ₂ → BHCategory Λ₁ := fun x => BHCategory.mk (objInv x.obj)
  have hL : ∀ x : BHCategory Λ₁, objInvBH (F.obj x) = x := fun x => by
    cases x; exact congrArg BHCategory.mk (hleft _)
  have hR : ∀ y : BHCategory Λ₂, F.obj (objInvBH y) = y := fun y => by
    cases y; exact congrArg BHCategory.mk (hright _)
  have hFmap : ∀ x₁ x₂ : BHCategory Λ₁, Function.Bijective (F.map (X := x₁) (Y := x₂)) := by
    intro x₁ x₂
    constructor
    · intro f₁ f₂ hf
      have ha : α.scwolFunctor.map f₁.arrow = α.scwolFunctor.map f₂.arrow :=
        congrArg BHHom.arrow hf
      have har : f₁.arrow = f₂.arrow := (hmap x₁.obj x₂.obj).1 ha
      have he : α.localHom x₂.obj f₁.elem * α.elem f₁.arrow =
          α.localHom x₂.obj f₂.elem * α.elem f₂.arrow := congrArg BHHom.elem hf
      rw [har] at he
      have hel : f₁.elem = f₂.elem := (hloc x₂.obj).1 (mul_right_cancel he)
      exact BHHom.ext har hel
    · intro g
      rcases (hmap x₁.obj x₂.obj).2 g.arrow with ⟨a, ha⟩
      let ge : Λ₂.localGroup (α.scwolFunctor.obj x₂.obj) := g.elem
      rcases (hloc x₂.obj).2 (ge * (α.elem a)⁻¹) with ⟨k, hk⟩
      refine ⟨⟨a, k⟩, ?_⟩
      apply BHHom.ext
      · exact ha
      · change α.localHom x₂.obj k * α.elem a = ge
        rw [hk, inv_mul_cancel_right]
  let mapInv : ∀ {y₁ y₂ : BHCategory Λ₂}, (y₁ ⟶ y₂) → (objInvBH y₁ ⟶ objInvBH y₂) :=
    fun {y₁ y₂} g =>
      (Equiv.ofBijective (F.map (X := objInvBH y₁) (Y := objInvBH y₂))
        (hFmap (objInvBH y₁) (objInvBH y₂))).symm (eqToHom (hR y₁) ≫ g ≫ eqToHom (hR y₂).symm)
  have hF_mapInv : ∀ {y₁ y₂ : BHCategory Λ₂} (g : y₁ ⟶ y₂),
      F.map (mapInv g) = eqToHom (hR y₁) ≫ g ≫ eqToHom (hR y₂).symm := fun g =>
    (Equiv.ofBijective _ (hFmap _ _)).apply_symm_apply _
  let Gfun : BHCategory Λ₂ ⥤ BHCategory Λ₁ :=
    { obj := objInvBH
      map := @mapInv
      map_id := fun y => (hFmap _ _).1 (by
        rw [hF_mapInv, F.map_id]
        simp)
      map_comp := fun {y₁ y₂ y₃} g₁ g₂ => (hFmap _ _).1 (by
        rw [F.map_comp, hF_mapInv, hF_mapInv, hF_mapInv]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]) }
  have hFG : F ⋙ Gfun = 𝟭 (BHCategory Λ₁) := by
    refine CategoryTheory.Functor.hext hL fun x₁ x₂ f => ?_
    have h1 : F.map (Gfun.map (F.map f)) =
        F.map (eqToHom (hL x₁) ≫ f ≫ eqToHom (hL x₂).symm) := by
      rw [show Gfun.map (F.map f) = mapInv (F.map f) from rfl, hF_mapInv,
        F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
    have h2 : Gfun.map (F.map f) = eqToHom (hL x₁) ≫ f ≫ eqToHom (hL x₂).symm :=
      (hFmap _ _).1 h1
    exact heq_of_eqToHom_conj (hL x₁) (hL x₂) (Gfun.map (F.map f)) f h2
  have hGF : Gfun ⋙ F = 𝟭 (BHCategory Λ₂) := by
    refine CategoryTheory.Functor.hext hR fun y₁ y₂ g => ?_
    exact heq_of_eqToHom_conj (hR y₁) (hR y₂) (F.map (mapInv g)) g (hF_mapInv g)
  let β : Λ₂.Hom Λ₁ := bhFunctorToHom Gfun
  have hβF : β.toBHFunctor = Gfun := by
    simpa only [homEquivBHFunctor_apply, homEquivBHFunctor_symm_apply] using
      (homEquivBHFunctor Λ₂ Λ₁).apply_symm_apply Gfun
  refine ⟨α, β, ?_, ?_⟩
  · apply (homEquivBHFunctor Λ₁ Λ₁).injective
    rw [homEquivBHFunctor_apply, homEquivBHFunctor_apply,
      Hom.toBHFunctor_comp, Hom.toBHFunctor_id, hβF, hFG]
  · apply (homEquivBHFunctor Λ₂ Λ₂).injective
    rw [homEquivBHFunctor_apply, homEquivBHFunctor_apply,
      Hom.toBHFunctor_comp, Hom.toBHFunctor_id, hβF, hGF]

private theorem devTargetCoset_eqToHom_mk {φ : Λ.Hom (ofGroup.{u'} G)}
    {σ τ : Y} (a : σ ⟶ τ) (u : developmentScwol φ) (hu : u.obj = σ) (r : G)
    (hr : (QuotientGroup.mk r : G ⧸ (ofGroupLocalHom φ u.obj).range) = u.coset) :
    devTargetCoset φ (eqToHom hu ≫ a) u.coset =
      (QuotientGroup.mk (r * (ofGroupElem φ a)⁻¹) : G ⧸ (ofGroupLocalHom φ τ).range) := by
  cases u with
  | mk s cs =>
    dsimp only at hu hr
    subst hu
    rw [← hr]
    simp

private theorem developmentScwol_smul_coset_eq_mk {φ : Λ.Hom (ofGroup.{u'} G)}
    {τ : Y} (g : G) (c : G ⧸ (ofGroupLocalHom φ τ).range)
    (u : developmentScwol φ) (hu : u.obj = τ) (r : G)
    (hr : (QuotientGroup.mk r : G ⧸ (ofGroupLocalHom φ u.obj).range) = u.coset)
    (hsmul : (⟨τ, g • c⟩ : developmentScwol φ) = u) :
    g • c = (QuotientGroup.mk r : G ⧸ (ofGroupLocalHom φ τ).range) := by
  cases u with
  | mk t ct =>
    dsimp only at hu hr hsmul
    subst hu
    have hc := developmentScwol_coset_eq hsmul
    rw [← hr] at hc
    exact hc

/-- Canonical isomorphism `Λ ≅ G \ D(Y, φ)` between a complex of groups `Λ` and the complex of
groups of the action of `G` on the development scwol `D(Y, φ)`, assuming `φ : Λ → Θ(G)` is
injective on local groups (Bridson--Haefliger III.C.2.15). -/
noncomputable def developmentIso (φ : Λ.Hom (ofGroup.{u'} G))
    (hφ : φ.IsInjectiveOnLocalGroups) :
    Λ.Iso (ofAction (developmentAction φ)) := by
  let _ := (developmentAction φ).toMulAction
  let F := developmentQuotientFunctor φ
  have h_elem_mem : ∀ {σ τ : Y} (a : σ ⟶ τ),
      developmentRep φ τ * ofGroupElem φ a * (developmentRep φ σ)⁻¹ *
        (actionTransportElem (F.map a))⁻¹ ∈
        @MulAction.stabilizer G (developmentScwol φ) _ (developmentAction φ).toMulAction
          (QuotientScwol.liftObj (F.obj τ)) := by
    intro σ τ a
    change _ ∈ @MulAction.stabilizer G (developmentScwol φ) _ (developmentAction φ).toMulAction
      (QuotientScwol.liftObj (developmentQuotientObj φ τ))
    rw [development_mem_stabilizer_iff]
    have huσ : (QuotientScwol.liftObj (developmentQuotientObj φ σ)).obj = σ :=
      developmentLiftObj_obj φ σ
    have huτ : (QuotientScwol.liftObj (developmentQuotientObj φ τ)).obj = τ :=
      developmentLiftObj_obj φ τ
    have hsmul : (⟨τ, actionTransportElem (F.map a) •
        devTargetCoset φ (eqToHom huσ ≫ a)
          (QuotientScwol.liftObj (developmentQuotientObj φ σ)).coset⟩ : developmentScwol φ) =
        QuotientScwol.liftObj (developmentQuotientObj φ τ) :=
      actionTransportElem_smul (F.map a)
    have hcoset : actionTransportElem (F.map a) •
        devTargetCoset φ (eqToHom huσ ≫ a)
          (QuotientScwol.liftObj (developmentQuotientObj φ σ)).coset =
        (QuotientGroup.mk (developmentRep φ τ) : G ⧸ (ofGroupLocalHom φ τ).range) :=
      developmentScwol_smul_coset_eq_mk _ _ _ huτ (developmentRep φ τ) (developmentRep_mk φ τ) hsmul
    have hdev : devTargetCoset φ (eqToHom huσ ≫ a)
        (QuotientScwol.liftObj (developmentQuotientObj φ σ)).coset =
        (QuotientGroup.mk (developmentRep φ σ * (ofGroupElem φ a)⁻¹) :
          G ⧸ (ofGroupLocalHom φ τ).range) :=
      devTargetCoset_eqToHom_mk a _ huσ (developmentRep φ σ) (developmentRep_mk φ σ)
    rw [hdev] at hcoset
    have hcoset' : (QuotientGroup.mk
        (actionTransportElem (F.map a) * (developmentRep φ σ * (ofGroupElem φ a)⁻¹)) :
          G ⧸ (ofGroupLocalHom φ τ).range) =
        QuotientGroup.mk (developmentRep φ τ) := hcoset
    have hrel := Quotient.exact hcoset'
    change (QuotientGroup.leftRel (ofGroupLocalHom φ τ).range) _ _ at hrel
    rw [QuotientGroup.leftRel_apply] at hrel
    simpa [mul_assoc] using hrel
  let α : Λ.Hom (ofAction (developmentAction φ)) :=
    { scwolFunctor := F
      localHom := fun σ =>
        { toFun := fun g =>
            ⟨developmentRep φ σ * ofGroupLocalHom φ σ g * (developmentRep φ σ)⁻¹, by
              change _ ∈ @MulAction.stabilizer G (developmentScwol φ) _
                (developmentAction φ).toMulAction
                (QuotientScwol.liftObj (developmentQuotientObj φ σ))
              rw [development_mem_stabilizer_iff]
              simp [mul_assoc]⟩
          map_one' := Subtype.ext (by
            change developmentRep φ σ * ofGroupLocalHom φ σ 1 * (developmentRep φ σ)⁻¹ = 1
            simp)
          map_mul' := fun g₁ g₂ => Subtype.ext (by
            change developmentRep φ σ * ofGroupLocalHom φ σ (g₁ * g₂) * (developmentRep φ σ)⁻¹ =
              (developmentRep φ σ * ofGroupLocalHom φ σ g₁ * (developmentRep φ σ)⁻¹) *
                (developmentRep φ σ * ofGroupLocalHom φ σ g₂ * (developmentRep φ σ)⁻¹)
            simp [mul_assoc]) }
      elem := fun {σ τ} a =>
        ⟨developmentRep φ τ * ofGroupElem φ a * (developmentRep φ σ)⁻¹ *
          (actionTransportElem (F.map a))⁻¹, h_elem_mem a⟩
      ad_eq := fun {σ τ} a g => Subtype.ext (by
        have had : ofGroupElem φ a * ofGroupLocalHom φ σ g * (ofGroupElem φ a)⁻¹ =
            ofGroupLocalHom φ τ (Λ.hom a g) := φ.ad_eq a g
        change (developmentRep φ τ * ofGroupElem φ a * (developmentRep φ σ)⁻¹ *
              (actionTransportElem (F.map a))⁻¹) *
            (actionTransportElem (F.map a) *
              (developmentRep φ σ * ofGroupLocalHom φ σ g * (developmentRep φ σ)⁻¹) *
              (actionTransportElem (F.map a))⁻¹) *
            (developmentRep φ τ * ofGroupElem φ a * (developmentRep φ σ)⁻¹ *
              (actionTransportElem (F.map a))⁻¹)⁻¹ =
          developmentRep φ τ * ofGroupLocalHom φ τ (Λ.hom a g) * (developmentRep φ τ)⁻¹
        rw [← had]
        simp [mul_assoc])
      comp_eq := fun {σ τ ρ} a b => Subtype.ext (by
        have hcomp := ofGroup_comp_eq φ a b
        have hFcomp : F.map b ≫ F.map a = F.map (b ≫ a) := (F.map_comp b a).symm
        change (developmentRep φ ρ * ofGroupLocalHom φ ρ (Λ.twist a b) * (developmentRep φ ρ)⁻¹) *
            (developmentRep φ ρ * ofGroupElem φ (b ≫ a) * (developmentRep φ σ)⁻¹ *
              (actionTransportElem (F.map (b ≫ a)))⁻¹) =
          (developmentRep φ ρ * ofGroupElem φ a * (developmentRep φ τ)⁻¹ *
              (actionTransportElem (F.map a))⁻¹) *
            (actionTransportElem (F.map a) *
              (developmentRep φ τ * ofGroupElem φ b * (developmentRep φ σ)⁻¹ *
                (actionTransportElem (F.map b))⁻¹) *
              (actionTransportElem (F.map a))⁻¹) *
            (actionTransportElem (F.map a) * actionTransportElem (F.map b) *
              (actionTransportElem (F.map b ≫ F.map a))⁻¹)
        rw [hFcomp]
        calc
          developmentRep φ ρ * ofGroupLocalHom φ ρ (Λ.twist a b) * (developmentRep φ ρ)⁻¹ *
              (developmentRep φ ρ * ofGroupElem φ (b ≫ a) * (developmentRep φ σ)⁻¹ *
                (actionTransportElem (F.map (b ≫ a)))⁻¹)
              = developmentRep φ ρ *
                  (ofGroupLocalHom φ ρ (Λ.twist a b) * ofGroupElem φ (b ≫ a)) *
                  (developmentRep φ σ)⁻¹ * (actionTransportElem (F.map (b ≫ a)))⁻¹ := by
                simp [mul_assoc]
          _ = developmentRep φ ρ * (ofGroupElem φ a * ofGroupElem φ b) *
                (developmentRep φ σ)⁻¹ * (actionTransportElem (F.map (b ≫ a)))⁻¹ := by rw [hcomp]
          _ = _ := by simp [mul_assoc]) }
  refine isoOfBijectiveBH α (fun x => (QuotientScwol.liftObj x).obj) ?_ ?_ ?_ ?_
  · intro σ
    exact developmentLiftObj_obj φ σ
  · intro x
    change QuotientScwol.mk (developmentAction φ)
      ⟨(QuotientScwol.liftObj x).obj, (QuotientGroup.mk 1 : G ⧸ (ofGroupLocalHom φ _).range)⟩ = x
    conv_rhs => rw [← QuotientScwol.mk_liftObj x]
    exact (developmentAction_orbit_iff φ _ _).mpr rfl
  · intro σ τ
    constructor
    · intro a₁ a₂ ha
      dsimp only [α] at ha
      have har := congrArg (fun f : F.obj σ ⟶ F.obj τ =>
        f.arrow.arrow ≫ eqToHom ((developmentAction_orbit_iff φ f.tgt
          ⟨τ, (QuotientGroup.mk 1 : G ⧸ (ofGroupLocalHom φ τ).range)⟩).mp f.tgt_mk)) ha
      dsimp only [F, developmentQuotientFunctor] at har
      change (eqToHom (developmentLiftObj_obj φ σ) ≫ a₁) ≫ eqToHom (rfl : τ = τ) =
        (eqToHom (developmentLiftObj_obj φ σ) ≫ a₂) ≫ eqToHom (rfl : τ = τ) at har
      simp only [eqToHom_refl, Category.comp_id] at har
      exact (Iso.cancel_iso_hom_left (eqToIso (developmentLiftObj_obj φ σ)) a₁ a₂).mp har
    · intro f
      dsimp only [α, F, developmentQuotientFunctor] at f ⊢
      have hftgt : f.tgt.obj = τ := (developmentAction_orbit_iff φ f.tgt
        ⟨τ, (QuotientGroup.mk 1 : G ⧸ (ofGroupLocalHom φ τ).range)⟩).mp f.tgt_mk
      let a : σ ⟶ τ := eqToHom (developmentLiftObj_obj φ σ).symm ≫ f.arrow.arrow ≫ eqToHom hftgt
      refine ⟨a, ?_⟩
      have hfa : eqToHom (developmentLiftObj_obj φ σ) ≫ a = f.arrow.arrow ≫ eqToHom hftgt := by
        dsimp only [a]
        rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      have ht : (⟨τ, devTargetCoset φ (eqToHom (developmentLiftObj_obj φ σ) ≫ a)
          (QuotientScwol.liftObj (developmentQuotientObj φ σ)).coset⟩ : developmentScwol φ) =
          f.tgt := by
        cases f with
        | mk ft far fmk =>
          cases ft with
          | mk t ct =>
            dsimp only at hftgt hfa ⊢
            subst hftgt
            rw [hfa]
            simp only [eqToHom_refl, Category.comp_id]
            congr 1
            exact far.coset_eq
      apply QuotientScwolHom.ext ht
      apply developmentHom.ext
      change (eqToHom (developmentLiftObj_obj φ σ) ≫ a) ≫ (eqToHom ht).arrow = f.arrow.arrow
      rw [developmentScwol_eqToHom_arrow]
      have hht : eqToHom (congrArg developmentScwol.obj ht) = eqToHom hftgt.symm := rfl
      rw [hht, hfa]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  · intro σ
    constructor
    · intro g₁ g₂ hg
      have hval : developmentRep φ σ * ofGroupLocalHom φ σ g₁ * (developmentRep φ σ)⁻¹ =
          developmentRep φ σ * ofGroupLocalHom φ σ g₂ * (developmentRep φ σ)⁻¹ :=
        congrArg Subtype.val hg
      have hloc : ofGroupLocalHom φ σ g₁ = ofGroupLocalHom φ σ g₂ :=
        mul_left_cancel (mul_right_cancel hval)
      exact (Hom.isInjectiveOnLocalGroups_iff φ).mp hφ σ hloc
    · intro k
      have hk := (development_mem_stabilizer_iff φ σ k.val).mp k.property
      rcases hk with ⟨g, hg⟩
      refine ⟨g, ?_⟩
      apply Subtype.ext
      change developmentRep φ σ * ofGroupLocalHom φ σ g * (developmentRep φ σ)⁻¹ = k.val
      rw [hg]
      simp [mul_assoc]

end Development

/-! ### Developability characterization (Bridson--Haefliger III.C.2.15) -/

/-- A complex of groups `Λ` over `Y` is *developable* if it is isomorphic to the complex of groups
associated to a group action on a scwol (Bridson--Haefliger III.C.2.1). -/
def IsDevelopable {Y : Type u} [Category.{v} Y] [IsScwol Y]
    (Λ : ComplexOfGroups.{u, v, w} Y) : Prop :=
  ∃ (G : Type (max u v w)) (_ : Group G)
    (X : Type (max u v w)) (_ : Category.{v} X) (_ : IsScwol X)
    (A : ScwolAction G X), Nonempty (Λ.Iso (ofAction A))

private inductive DevGen {Y : Type u} [Category.{v} Y] [IsScwol Y]
    (Λ : ComplexOfGroups.{u, v, w} Y) : Type (max u v w) where
  | localElem (σ : Y) (g : Λ.localGroup σ) : DevGen Λ
  | arrowElem {σ τ : Y} (a : σ ⟶ τ) : DevGen Λ

/-- Universe-lowering lemma: any morphism `φ : Λ → Θ(G)` injective on local groups (with `G` in
an arbitrary universe `w'`) factors through a group `H : Type (max u v w)` with an injective-on-
local-groups morphism `ψ : Λ → Θ(H)`. -/
private theorem exists_hom_injective_small {Y : Type u} [Category.{v} Y] [IsScwol Y]
    {Λ : ComplexOfGroups.{u, v, w} Y} {G : Type w'} [Group G]
    (φ : Λ.Hom (ofGroup.{u'} G)) (hφ : φ.IsInjectiveOnLocalGroups) :
    ∃ (H : Type (max u v w)) (_ : Group H) (ψ : Λ.Hom (ofGroup.{u} H)),
      ψ.IsInjectiveOnLocalGroups := by
  let Φ : FreeGroup (DevGen Λ) →* G := FreeGroup.lift fun x =>
    match x with
    | .localElem σ g => ofGroupLocalHom φ σ g
    | .arrowElem a => ofGroupElem φ a
  let H : Type (max u v w) := FreeGroup (DevGen Λ) ⧸ Φ.ker
  have hinj : Function.Injective (QuotientGroup.kerLift Φ) := QuotientGroup.kerLift_injective Φ
  have hker_loc : ∀ (σ : Y) (g : Λ.localGroup σ),
      QuotientGroup.kerLift Φ (QuotientGroup.mk (FreeGroup.of (.localElem σ g)) : H) =
        ofGroupLocalHom φ σ g := fun σ g => by
    rw [QuotientGroup.kerLift_mk]
    simp [Φ]
  have hker_arr : ∀ {σ τ : Y} (a : σ ⟶ τ),
      QuotientGroup.kerLift Φ (QuotientGroup.mk (FreeGroup.of (.arrowElem a)) : H) =
        ofGroupElem φ a := fun a => by
    rw [QuotientGroup.kerLift_mk]
    simp [Φ]
  let mkLoc : ∀ σ : Y, Λ.localGroup σ →* H := fun σ =>
    { toFun := fun g => QuotientGroup.mk (FreeGroup.of (.localElem σ g))
      map_one' := hinj (by
        rw [map_one, hker_loc, map_one])
      map_mul' := fun g₁ g₂ => hinj (by
        rw [map_mul, hker_loc, hker_loc, hker_loc, map_mul]) }
  let mkElem : ∀ {σ τ : Y}, (σ ⟶ τ) → H := fun a =>
    QuotientGroup.mk (FreeGroup.of (.arrowElem a))
  let ψ : Λ.Hom (ofGroup.{u} H) :=
    ofGroupHomMk mkLoc mkElem
      (fun {σ τ} a g => hinj (by
        simp only [map_mul, map_inv, mkElem, mkLoc, MonoidHom.coe_mk, OneHom.coe_mk,
          hker_arr, hker_loc]
        exact φ.ad_eq a g))
      (fun {σ τ ρ} a b => hinj (by
        simp only [map_mul, mkElem, mkLoc, MonoidHom.coe_mk, OneHom.coe_mk, hker_arr, hker_loc]
        exact ofGroup_comp_eq φ a b))
  refine ⟨H, inferInstance, ψ, (Hom.isInjectiveOnLocalGroups_iff ψ).mpr fun σ g₁ g₂ h => ?_⟩
  have hloc : ψ.localHom σ = mkLoc σ := ofGroupHomMk_localHom ..
  rw [hloc] at h
  have hG := congrArg (QuotientGroup.kerLift Φ) h
  change QuotientGroup.kerLift Φ (QuotientGroup.mk (FreeGroup.of (.localElem σ g₁)) : H) =
    QuotientGroup.kerLift Φ (QuotientGroup.mk (FreeGroup.of (.localElem σ g₂)) : H) at hG
  rw [hker_loc, hker_loc] at hG
  exact (Hom.isInjectiveOnLocalGroups_iff φ).mp hφ σ hG

/-- If there exists a morphism `φ : Λ → Θ(G)` injective on local groups into a group `G` in any
universe `w'`, then `Λ` is developable (Bridson--Haefliger III.C.2.15). -/
theorem isDevelopable_of_hom_injective {Y : Type u} [Category.{v} Y] [IsScwol Y]
    {Λ : ComplexOfGroups.{u, v, w} Y} {G : Type w'} [Group G]
    (φ : Λ.Hom (ofGroup.{u'} G)) (hφ : φ.IsInjectiveOnLocalGroups) :
    Λ.IsDevelopable := by
  rcases exists_hom_injective_small φ hφ with ⟨H, _, ψ, hψ⟩
  exact ⟨H, inferInstance, developmentScwol ψ, inferInstance, inferInstance,
    developmentAction ψ, ⟨developmentIso ψ hψ⟩⟩

/-- Every complex of groups arising from a scwol action is developable. -/
theorem isDevelopable_ofAction {G : Type w} [Group G]
    {X : Type u} [Category.{v} X] [IsScwol X] (A : ScwolAction G X) :
    (ofAction A).IsDevelopable :=
  isDevelopable_of_hom_injective (ofActionHom.{u, v, w, u} A)
    (ofActionHom_isInjectiveOnLocalGroups A)

/-- Bridson--Haefliger III.C.2.15: a complex of groups `Λ` is developable if and only if there
exists a group `G` and a morphism `φ : Λ → Θ(G)` that is injective on local groups. -/
theorem isDevelopable_iff {Y : Type u} [Category.{v} Y] [IsScwol Y]
    (Λ : ComplexOfGroups.{u, v, w} Y) :
    Λ.IsDevelopable ↔
      ∃ (G : Type (max u v w)) (_ : Group G) (φ : Λ.Hom (ofGroup.{u} G)),
        φ.IsInjectiveOnLocalGroups := by
  constructor
  · rintro ⟨G, _, X, _, _, A, ⟨e⟩⟩
    exact ⟨G, inferInstance, e.hom.comp (ofActionHom.{max u v w, v, max u v w, u} A),
      e.hom_isInjectiveOnLocalGroups.comp (ofActionHom_isInjectiveOnLocalGroups A)⟩
  · rintro ⟨G, _, φ, hφ⟩
    exact isDevelopable_of_hom_injective φ hφ

end ComplexOfGroups

end

end GeometricGroupTheory
