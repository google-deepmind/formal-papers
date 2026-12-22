module

public import PaperLib.GroupTheory.Profinite.Basic
public import Mathlib.GroupTheory.Coprod.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.Free.ProC

/-!
# Free Pro-$\mathcal{C}$ Products and Kernel Subgroup Theorems

This module develops universal properties, constructive realizations, and wreath-product kernel
theorems for free pro-$\mathcal{C}$ products and free pro-$\mathcal{C}$ groups
(Ribes–Zalesskii, *Profinite Groups*, 2nd ed., Springer, 2010, Chapter 9; Wilson, *Profinite
Groups*, 1998):

1. **Universal properties and constructive realizations**:
   `ProfiniteGrp.IsBinaryFreeProCProduct`, `ProfiniteGrp.IsFreeProCProductOfFamily`,
   `ProfiniteGrp.IsFreeProCGroupOfRank`, together with universal-descent, extensionality, symmetry,
   reindexing, isomorphism-transport, and uniqueness APIs, plus constructive realizations via
   `TauCeti.freeProC` and `ProfiniteGrp.discreteFreeProCProduct`.
2. **Krasner–Kaloujnine wreath-product retraction**:
   Given a split epimorphism `φ : G ⟶ A` onto a discrete finite group `A` with section
   `ι₂ : A ⟶ G`, the conjugation 1-cocycle `ProfiniteGrp.conjProj` induces a continuous lift
   `ProfiniteGrp.liftToWreath : (kerProfiniteGrp φ ⟶ H) → (G ⟶ wreath H A)` with left inverse
   `ProfiniteGrp.projFromWreath`.
3. **General kernel structure theorems for free pro-$\mathcal{C}$ products**:
   - `ProfiniteGrp.isFreeProCGroupOfRank_ker_diag`: for any finite discrete `A ∈ C` and
     `G = A *^C A`, the kernel of the codiagonal `φ : G ⟶ A` induced by `(𝟙 A, 𝟙 A)` is a free
     pro-$\mathcal{C}$ group of rank `Nat.card A - 1`.
   - `ProfiniteGrp.isFreeProCProductOfFamily_ker_snd` /
     `ProfiniteGrp.isFreeProCProductOfFamily_fin_ker_snd`: for any profinite `B`, finite discrete
     `A ∈ C`, and `G = B *^C A`, the kernel of the projection `φ : G ⟶ A` induced by `(1, 𝟙 A)` is
     the free pro-$\mathcal{C}$ product of `Nat.card A` copies of `B`.

Specializations to cyclic groups $\mathbb{Z}/n\mathbb{Z}$ and $\mathbb{Z}/p\mathbb{Z}$ and
nontrivial positive and negative witnesses are developed in
`PaperLib.GroupTheory.Profinite.CyclicKernels`.

## Main declarations

* `ProfiniteGrp.IsBinaryFreeProCProduct`, `ProfiniteGrp.isBinaryFreeProCProduct_def`,
  `ProfiniteGrp.isBinaryFreeProCProduct_iff`, `ProfiniteGrp.IsBinaryFreeProCProduct.desc`,
  `ProfiniteGrp.IsBinaryFreeProCProduct.hom_ext`, `ProfiniteGrp.IsBinaryFreeProCProduct.symm`,
  `ProfiniteGrp.IsBinaryFreeProCProduct.existsUnique_iso`
* `ProfiniteGrp.IsFreeProCProductOfFamily`, `ProfiniteGrp.isFreeProCProductOfFamily_def`,
  `ProfiniteGrp.isFreeProCProductOfFamily_iff`, `ProfiniteGrp.IsFreeProCProductOfFamily.of_equiv`,
  `ProfiniteGrp.IsFreeProCProductOfFamily.of_iso`
* `ProfiniteGrp.IsFreeProCGroupOfRank`, `ProfiniteGrp.isFreeProCGroupOfRank_def`,
  `ProfiniteGrp.isFreeProCGroupOfRank_iff`, `ProfiniteGrp.IsFreeProCGroupOfRank.of_iso`,
  `ProfiniteGrp.IsFreeProCGroupOfRank.nonempty_iso`
* `ProfiniteGrp.isFreeProCGroupOfRank_freeProC`, `ProfiniteGrp.discreteFreeProCProduct`,
  `ProfiniteGrp.discreteFreeProCProductInl`, `ProfiniteGrp.discreteFreeProCProductInr`,
  `ProfiniteGrp.isBinaryFreeProCProduct_discreteFreeProCProduct`
* `ProfiniteGrp.conjProj`, `ProfiniteGrp.continuous_conjProj`, `ProfiniteGrp.conjProj_mul`,
  `ProfiniteGrp.conjProj_section`, `ProfiniteGrp.conjProj_one_ker`, `ProfiniteGrp.liftToWreath`,
  `ProfiniteGrp.liftToWreath_comp_section`, `ProfiniteGrp.liftToWreath_comp_wreathRightHom`,
  `ProfiniteGrp.projFromWreath`, `ProfiniteGrp.projFromWreath_liftToWreath`
* `ProfiniteGrp.isFreeProCGroupOfRank_ker_diag`, `ProfiniteGrp.isFreeProCProductOfFamily_ker_snd`,
  `ProfiniteGrp.isFreeProCProductOfFamily_fin_ker_snd`
-/

@[expose] public section

open CategoryTheory

universe u

namespace ProfiniteGrp

/-! ### 1. Universal Properties and Constructive Realizations -/

/-- `(G, ι₁, ι₂)` is the **binary free pro-`C` product** `A *^C B` if `G` is pro-`C` and satisfies
the coproduct universal property in the full subcategory of pro-`C` groups. -/
def IsBinaryFreeProCProduct (C : FiniteGrp.{u} → Prop)
    (A B G : ProfiniteGrp.{u}) (ι₁ : A ⟶ G) (ι₂ : B ⟶ G) : Prop :=
  IsProC C G ∧ ∀ ⦃H : ProfiniteGrp.{u}⦄, IsProC C H →
    ∀ (f₁ : A ⟶ H) (f₂ : B ⟶ H), ∃! φ : G ⟶ H, ι₁ ≫ φ = f₁ ∧ ι₂ ≫ φ = f₂

theorem isBinaryFreeProCProduct_def (C : FiniteGrp.{u} → Prop)
    (A B G : ProfiniteGrp.{u}) (ι₁ : A ⟶ G) (ι₂ : B ⟶ G) :
    IsBinaryFreeProCProduct C A B G ι₁ ι₂ =
      (IsProC C G ∧ ∀ ⦃H : ProfiniteGrp.{u}⦄, IsProC C H →
        ∀ (f₁ : A ⟶ H) (f₂ : B ⟶ H), ∃! φ : G ⟶ H, ι₁ ≫ φ = f₁ ∧ ι₂ ≫ φ = f₂) := rfl

theorem isBinaryFreeProCProduct_iff (C : FiniteGrp.{u} → Prop)
    (A B G : ProfiniteGrp.{u}) (ι₁ : A ⟶ G) (ι₂ : B ⟶ G) :
    IsBinaryFreeProCProduct C A B G ι₁ ι₂ ↔
      IsProC C G ∧ ∀ ⦃H : ProfiniteGrp.{u}⦄, IsProC C H →
        ∀ (f₁ : A ⟶ H) (f₂ : B ⟶ H), ∃! φ : G ⟶ H, ι₁ ≫ φ = f₁ ∧ ι₂ ≫ φ = f₂ := Iff.rfl

/-- `K` is a **free pro-`C` product** of a family `A : ι → ProfiniteGrp` if `K` is pro-`C` and
admits canonical morphisms `j i : A i ⟶ K` satisfying the coproduct universal property in the
category of pro-`C` groups. -/
def IsFreeProCProductOfFamily (C : FiniteGrp.{u} → Prop) {ι : Type*}
    (A : ι → ProfiniteGrp.{u}) (K : ProfiniteGrp.{u}) : Prop :=
  IsProC C K ∧ ∃ j : (i : ι) → (A i ⟶ K),
    ∀ ⦃H : ProfiniteGrp.{u}⦄, IsProC C H →
      ∀ f : (i : ι) → (A i ⟶ H), ∃! φ : K ⟶ H, ∀ i, j i ≫ φ = f i

theorem isFreeProCProductOfFamily_def (C : FiniteGrp.{u} → Prop) {ι : Type*}
    (A : ι → ProfiniteGrp.{u}) (K : ProfiniteGrp.{u}) :
    IsFreeProCProductOfFamily C A K =
      (IsProC C K ∧ ∃ j : (i : ι) → (A i ⟶ K),
        ∀ ⦃H : ProfiniteGrp.{u}⦄, IsProC C H →
          ∀ f : (i : ι) → (A i ⟶ H), ∃! φ : K ⟶ H, ∀ i, j i ≫ φ = f i) := rfl

theorem isFreeProCProductOfFamily_iff (C : FiniteGrp.{u} → Prop) {ι : Type*}
    (A : ι → ProfiniteGrp.{u}) (K : ProfiniteGrp.{u}) :
    IsFreeProCProductOfFamily C A K ↔
      IsProC C K ∧ ∃ j : (i : ι) → (A i ⟶ K),
        ∀ ⦃H : ProfiniteGrp.{u}⦄, IsProC C H →
          ∀ f : (i : ι) → (A i ⟶ H), ∃! φ : K ⟶ H, ∀ i, j i ≫ φ = f i := Iff.rfl

/-- `F` is a **free pro-`C` group of finite rank `r`** if `F` is pro-`C` and admits a generating
map `ι : Fin r → F` satisfying the universal property of the free pro-`C` group on `r`
generators. -/
def IsFreeProCGroupOfRank (C : FiniteGrp.{u} → Prop) (r : ℕ) (F : ProfiniteGrp.{u}) : Prop :=
  IsProC C F ∧ ∃ ι : Fin r → F,
    ∀ ⦃H : ProfiniteGrp.{u}⦄, IsProC C H →
      ∀ s : Fin r → H, ∃! φ : F ⟶ H, ∀ i, φ (ι i) = s i

theorem isFreeProCGroupOfRank_def (C : FiniteGrp.{u} → Prop) (r : ℕ) (F : ProfiniteGrp.{u}) :
    IsFreeProCGroupOfRank C r F =
      (IsProC C F ∧ ∃ ι : Fin r → F,
        ∀ ⦃H : ProfiniteGrp.{u}⦄, IsProC C H →
          ∀ s : Fin r → H, ∃! φ : F ⟶ H, ∀ i, φ (ι i) = s i) := rfl

theorem isFreeProCGroupOfRank_iff (C : FiniteGrp.{u} → Prop) (r : ℕ) (F : ProfiniteGrp.{u}) :
    IsFreeProCGroupOfRank C r F ↔
      IsProC C F ∧ ∃ ι : Fin r → F,
        ∀ ⦃H : ProfiniteGrp.{u}⦄, IsProC C H →
          ∀ s : Fin r → H, ∃! φ : F ⟶ H, ∀ i, φ (ι i) = s i := Iff.rfl

section UniversalAPI

variable {C : FiniteGrp.{u} → Prop}

/-- The universal morphism out of a binary free pro-`C` product induced by `(f₁, f₂)`. -/
noncomputable def IsBinaryFreeProCProduct.desc {A B G H : ProfiniteGrp.{u}}
    {ι₁ : A ⟶ G} {ι₂ : B ⟶ G} (hG : IsBinaryFreeProCProduct C A B G ι₁ ι₂)
    (hH : IsProC C H) (f₁ : A ⟶ H) (f₂ : B ⟶ H) : G ⟶ H :=
  (hG.2 hH f₁ f₂).choose

@[simp]
theorem IsBinaryFreeProCProduct.inl_comp_desc {A B G H : ProfiniteGrp.{u}}
    {ι₁ : A ⟶ G} {ι₂ : B ⟶ G} (hG : IsBinaryFreeProCProduct C A B G ι₁ ι₂)
    (hH : IsProC C H) (f₁ : A ⟶ H) (f₂ : B ⟶ H) :
    ι₁ ≫ hG.desc hH f₁ f₂ = f₁ :=
  (hG.2 hH f₁ f₂).choose_spec.1.1

@[simp]
theorem IsBinaryFreeProCProduct.inr_comp_desc {A B G H : ProfiniteGrp.{u}}
    {ι₁ : A ⟶ G} {ι₂ : B ⟶ G} (hG : IsBinaryFreeProCProduct C A B G ι₁ ι₂)
    (hH : IsProC C H) (f₁ : A ⟶ H) (f₂ : B ⟶ H) :
    ι₂ ≫ hG.desc hH f₁ f₂ = f₂ :=
  (hG.2 hH f₁ f₂).choose_spec.1.2

/-- Extensionality for morphisms out of a binary free pro-`C` product into a pro-`C` group. -/
theorem IsBinaryFreeProCProduct.hom_ext {A B G H : ProfiniteGrp.{u}}
    {ι₁ : A ⟶ G} {ι₂ : B ⟶ G} (hG : IsBinaryFreeProCProduct C A B G ι₁ ι₂)
    (hH : IsProC C H) {φ ψ : G ⟶ H} (h₁ : ι₁ ≫ φ = ι₁ ≫ ψ) (h₂ : ι₂ ≫ φ = ι₂ ≫ ψ) :
    φ = ψ :=
  (hG.2 hH (ι₁ ≫ ψ) (ι₂ ≫ ψ)).unique ⟨h₁, h₂⟩ ⟨rfl, rfl⟩

/-- Symmetry of binary free pro-`C` products. -/
theorem IsBinaryFreeProCProduct.symm {A B G : ProfiniteGrp.{u}} {ι₁ : A ⟶ G} {ι₂ : B ⟶ G}
    (hG : IsBinaryFreeProCProduct C A B G ι₁ ι₂) :
    IsBinaryFreeProCProduct C B A G ι₂ ι₁ :=
  ⟨hG.1, fun _ hH f₂ f₁ ↦ by
    obtain ⟨φ, ⟨h1, h2⟩, huniq⟩ := hG.2 hH f₁ f₂
    exact ⟨φ, ⟨h2, h1⟩, fun ψ ⟨hψ2, hψ1⟩ ↦ huniq ψ ⟨hψ1, hψ2⟩⟩⟩

/-- Uniqueness up to unique isomorphism of a binary free pro-`C` product. -/
theorem IsBinaryFreeProCProduct.existsUnique_iso {A B G₁ G₂ : ProfiniteGrp.{u}}
    {ι₁ : A ⟶ G₁} {ι₂ : B ⟶ G₁} {j₁ : A ⟶ G₂} {j₂ : B ⟶ G₂}
    (hG₁ : IsBinaryFreeProCProduct C A B G₁ ι₁ ι₂)
    (hG₂ : IsBinaryFreeProCProduct C A B G₂ j₁ j₂) :
    ∃! e : G₁ ≅ G₂, ι₁ ≫ e.hom = j₁ ∧ ι₂ ≫ e.hom = j₂ := by
  let f : G₁ ⟶ G₂ := hG₁.desc hG₂.1 j₁ j₂
  let g : G₂ ⟶ G₁ := hG₂.desc hG₁.1 ι₁ ι₂
  have hfg : f ≫ g = 𝟙 G₁ := hG₁.hom_ext hG₁.1
    (by rw [← Category.assoc, hG₁.inl_comp_desc, hG₂.inl_comp_desc, Category.comp_id])
    (by rw [← Category.assoc, hG₁.inr_comp_desc, hG₂.inr_comp_desc, Category.comp_id])
  have hgf : g ≫ f = 𝟙 G₂ := hG₂.hom_ext hG₂.1
    (by rw [← Category.assoc, hG₂.inl_comp_desc, hG₁.inl_comp_desc, Category.comp_id])
    (by rw [← Category.assoc, hG₂.inr_comp_desc, hG₁.inr_comp_desc, Category.comp_id])
  refine ⟨⟨f, g, hfg, hgf⟩, ⟨hG₁.inl_comp_desc hG₂.1 j₁ j₂, hG₁.inr_comp_desc hG₂.1 j₁ j₂⟩, ?_⟩
  intro e ⟨he1, he2⟩
  ext1
  exact hG₁.hom_ext hG₂.1 (by simp [f, he1]) (by simp [f, he2])

private theorem eqToHom_comp_family {ι₁ ι₂ : Type*} {A : ι₂ → ProfiniteGrp.{u}}
    {H : ProfiniteGrp.{u}} {e : ι₁ ≃ ι₂} (f : (i : ι₁) → A (e i) ⟶ H)
    {i₁ i₂ : ι₁} (h : i₁ = i₂) :
    eqToHom (congrArg (fun x ↦ A (e x)) h) ≫ f i₂ = f i₁ := by
  subst h; simp

private theorem comp_eq_eqToHom_comp {ι₂ : Type*} {A : ι₂ → ProfiniteGrp.{u}}
    {K H : ProfiniteGrp.{u}} {j : (i : ι₂) → A i ⟶ K} {ψ : K ⟶ H}
    {k₁ k₂ : ι₂} (h : k₁ = k₂) {g : A k₂ ⟶ H} (hg : j k₂ ≫ ψ = g) :
    j k₁ ≫ ψ = eqToHom (congrArg A h) ≫ g := by
  subst h; simpa using hg

/-- Reindexing a free pro-`C` product of a family along an equivalence of index types. -/
theorem IsFreeProCProductOfFamily.of_equiv {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    {A : ι₂ → ProfiniteGrp.{u}} {K : ProfiniteGrp.{u}}
    (hK : IsFreeProCProductOfFamily C A K) :
    IsFreeProCProductOfFamily C (fun i ↦ A (e i)) K := by
  rcases hK with ⟨hproC, j, huniv⟩
  refine ⟨hproC, fun i ↦ j (e i), fun H hH f ↦ ?_⟩
  let f' : (k : ι₂) → (A k ⟶ H) :=
    fun k ↦ eqToHom (congrArg A (e.apply_symm_apply k).symm) ≫ f (e.symm k)
  obtain ⟨φ, hφ, huniq⟩ := huniv hH f'
  refine ⟨φ, fun i ↦ ?_, fun ψ hψ ↦ huniq ψ fun k ↦ ?_⟩
  · exact (hφ (e i)).trans (eqToHom_comp_family f (e.symm_apply_apply i).symm)
  · exact comp_eq_eqToHom_comp (e.apply_symm_apply k).symm (hψ (e.symm k))

/-- Transporting `IsFreeProCProductOfFamily` along an isomorphism in `ProfiniteGrp`. -/
theorem IsFreeProCProductOfFamily.of_iso (hC : IsExtensionClosedVariety C) {ι : Type*}
    {A : ι → ProfiniteGrp.{u}} {K₁ K₂ : ProfiniteGrp.{u}} (e : K₁ ≅ K₂)
    (hK₁ : IsFreeProCProductOfFamily C A K₁) :
    IsFreeProCProductOfFamily C A K₂ := by
  rcases hK₁ with ⟨hproC, j, huniv⟩
  refine ⟨(isProC_congr hC e).mp hproC, fun i ↦ j i ≫ e.hom, fun H hH f ↦ ?_⟩
  obtain ⟨φ, hφ, huniq⟩ := huniv hH f
  refine ⟨e.inv ≫ φ, fun i ↦ by simp [hφ i], fun ψ hψ ↦ ?_⟩
  have h1 : e.hom ≫ ψ = φ := huniq (e.hom ≫ ψ) fun i ↦ by simpa [Category.assoc] using hψ i
  rw [← h1, Iso.inv_hom_id_assoc]

/-- Transporting `IsFreeProCGroupOfRank` along an isomorphism in `ProfiniteGrp`. -/
theorem IsFreeProCGroupOfRank.of_iso (hC : IsExtensionClosedVariety C) {r : ℕ}
    {F₁ F₂ : ProfiniteGrp.{u}} (e : F₁ ≅ F₂) (hF₁ : IsFreeProCGroupOfRank C r F₁) :
    IsFreeProCGroupOfRank C r F₂ := by
  rcases hF₁ with ⟨hproC, ι, huniv⟩
  refine ⟨(isProC_congr hC e).mp hproC, fun i ↦ e.hom (ι i), fun H hH s ↦ ?_⟩
  obtain ⟨φ, hφ, huniq⟩ := huniv hH s
  refine ⟨e.inv ≫ φ, fun i ↦ by
    change φ (e.inv (e.hom (ι i))) = s i
    rw [inv_hom_apply, hφ i], fun ψ hψ ↦ ?_⟩
  have h1 : e.hom ≫ ψ = φ := huniq (e.hom ≫ ψ) fun i ↦ hψ i
  rw [← h1, Iso.inv_hom_id_assoc]

/-- Uniqueness up to isomorphism of a free pro-`C` group of finite rank `r`. -/
theorem IsFreeProCGroupOfRank.nonempty_iso {r : ℕ} {F₁ F₂ : ProfiniteGrp.{u}}
    (hF₁ : IsFreeProCGroupOfRank C r F₁) (hF₂ : IsFreeProCGroupOfRank C r F₂) :
    Nonempty (F₁ ≅ F₂) := by
  rcases hF₁ with ⟨hpro1, ι₁, hu₁⟩
  rcases hF₂ with ⟨hpro2, ι₂, hu₂⟩
  obtain ⟨f, hf, _⟩ := hu₁ hpro2 ι₂
  obtain ⟨g, hg, _⟩ := hu₂ hpro1 ι₁
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · exact (hu₁ hpro1 ι₁).unique
      (fun i ↦ by change g (f (ι₁ i)) = ι₁ i; rw [hf, hg]) (fun _ ↦ rfl)
  · exact (hu₂ hpro2 ι₂).unique
      (fun i ↦ by change f (g (ι₂ i)) = ι₂ i; rw [hg, hf]) (fun _ ↦ rfl)

/-- **Constructive realization of free pro-`C` groups**: for any `TauCeti.FiniteGroupClass 𝒞` and
rank `r : ℕ`, `TauCeti.freeProC 𝒞 (ULift (Fin r))` is a free pro-`C` group of rank `r`. -/
theorem isFreeProCGroupOfRank_freeProC (𝒞 : TauCeti.FiniteGroupClass.{u}) (r : ℕ) :
    IsFreeProCGroupOfRank (fun G : FiniteGrp.{u} ↦ 𝒞.mem G) r
      (ProfiniteGrp.of (TauCeti.freeProC 𝒞 (ULift.{u} (Fin r)))) := by
  refine ⟨(isProC_iff_tauCeti 𝒞 _).mpr (TauCeti.isProC_freeProC 𝒞 _),
    fun i ↦ TauCeti.freeProC.of (ULift.up i), ?_⟩
  intro H hH s
  have hH' : TauCeti.IsProC 𝒞 H := (isProC_iff_tauCeti 𝒞 H).mp hH
  obtain ⟨g, hg, huniq⟩ :=
    TauCeti.freeProC.existsUnique_lift hH' (fun x : ULift.{u} (Fin r) ↦ s x.down)
  refine ⟨ProfiniteGrp.ofHom g, fun i ↦ hg (ULift.up i), fun ψ hψ ↦ ?_⟩
  have heq : ψ.hom = g := huniq ψ.hom fun ⟨i⟩ ↦ hψ i
  exact ProfiniteGrp.hom_ext heq

/-- Constructive realization of the binary free pro-`C` product of two discrete (finite) profinite
groups via the pro-`C` completion of the profinite completion of their discrete free product. -/
noncomputable def discreteFreeProCProduct (𝒞 : TauCeti.FiniteGroupClass.{u})
    (A B : ProfiniteGrp.{u}) : ProfiniteGrp.{u} :=
  ProfiniteGrp.of
    (TauCeti.proCCompletion 𝒞 (ProfiniteCompletion.completion (GrpCat.of (Monoid.Coprod A B))))

theorem discreteFreeProCProduct_def (𝒞 : TauCeti.FiniteGroupClass.{u})
    (A B : ProfiniteGrp.{u}) :
    discreteFreeProCProduct 𝒞 A B =
      ProfiniteGrp.of
        (TauCeti.proCCompletion 𝒞
          (ProfiniteCompletion.completion (GrpCat.of (Monoid.Coprod A B)))) := rfl

/-- Left canonical morphism `A ⟶ discreteFreeProCProduct 𝒞 A B` for discrete `A`. -/
noncomputable def discreteFreeProCProductInl (𝒞 : TauCeti.FiniteGroupClass.{u})
    (A B : ProfiniteGrp.{u}) [DiscreteTopology A] : A ⟶ discreteFreeProCProduct 𝒞 A B :=
  ProfiniteGrp.ofHom
    ⟨(TauCeti.proCCompletion.mk 𝒞 _).comp
      ((ProfiniteCompletion.eta (GrpCat.of (Monoid.Coprod A B))).hom.comp Monoid.Coprod.inl),
      continuous_of_discreteTopology⟩

theorem discreteFreeProCProductInl_def (𝒞 : TauCeti.FiniteGroupClass.{u})
    (A B : ProfiniteGrp.{u}) [DiscreteTopology A] :
    discreteFreeProCProductInl 𝒞 A B =
      ProfiniteGrp.ofHom
        ⟨(TauCeti.proCCompletion.mk 𝒞 _).comp
          ((ProfiniteCompletion.eta (GrpCat.of (Monoid.Coprod A B))).hom.comp Monoid.Coprod.inl),
          continuous_of_discreteTopology⟩ := rfl

@[simp, grind =]
theorem discreteFreeProCProductInl_apply (𝒞 : TauCeti.FiniteGroupClass.{u})
    (A B : ProfiniteGrp.{u}) [DiscreteTopology A] (a : A) :
    discreteFreeProCProductInl 𝒞 A B a =
      TauCeti.proCCompletion.mk 𝒞 _
        (ProfiniteCompletion.eta (GrpCat.of (Monoid.Coprod A B)) (Monoid.Coprod.inl a)) := rfl

/-- Right canonical morphism `B ⟶ discreteFreeProCProduct 𝒞 A B` for discrete `B`. -/
noncomputable def discreteFreeProCProductInr (𝒞 : TauCeti.FiniteGroupClass.{u})
    (A B : ProfiniteGrp.{u}) [DiscreteTopology B] : B ⟶ discreteFreeProCProduct 𝒞 A B :=
  ProfiniteGrp.ofHom
    ⟨(TauCeti.proCCompletion.mk 𝒞 _).comp
      ((ProfiniteCompletion.eta (GrpCat.of (Monoid.Coprod A B))).hom.comp Monoid.Coprod.inr),
      continuous_of_discreteTopology⟩

theorem discreteFreeProCProductInr_def (𝒞 : TauCeti.FiniteGroupClass.{u})
    (A B : ProfiniteGrp.{u}) [DiscreteTopology B] :
    discreteFreeProCProductInr 𝒞 A B =
      ProfiniteGrp.ofHom
        ⟨(TauCeti.proCCompletion.mk 𝒞 _).comp
          ((ProfiniteCompletion.eta (GrpCat.of (Monoid.Coprod A B))).hom.comp Monoid.Coprod.inr),
          continuous_of_discreteTopology⟩ := rfl

@[simp, grind =]
theorem discreteFreeProCProductInr_apply (𝒞 : TauCeti.FiniteGroupClass.{u})
    (A B : ProfiniteGrp.{u}) [DiscreteTopology B] (b : B) :
    discreteFreeProCProductInr 𝒞 A B b =
      TauCeti.proCCompletion.mk 𝒞 _
        (ProfiniteCompletion.eta (GrpCat.of (Monoid.Coprod A B)) (Monoid.Coprod.inr b)) := rfl

/-- `discreteFreeProCProduct 𝒞 A B` satisfies the universal property of the binary free pro-`C`
product of any two discrete profinite groups `A` and `B`. -/
theorem isBinaryFreeProCProduct_discreteFreeProCProduct (𝒞 : TauCeti.FiniteGroupClass.{u})
    (A B : ProfiniteGrp.{u}) [DiscreteTopology A] [DiscreteTopology B] :
    IsBinaryFreeProCProduct (fun G : FiniteGrp.{u} ↦ 𝒞.mem G) A B
      (discreteFreeProCProduct 𝒞 A B)
      (discreteFreeProCProductInl 𝒞 A B) (discreteFreeProCProductInr 𝒞 A B) := by
  let P := ProfiniteCompletion.completion (GrpCat.of (Monoid.Coprod A B))
  refine ⟨(isProC_iff_tauCeti 𝒞 _).mpr TauCeti.isProC_proCCompletion, fun H hH f₁ f₂ ↦ ?_⟩
  have hH' : TauCeti.IsProC 𝒞 H := (isProC_iff_tauCeti 𝒞 H).mp hH
  let f0 : GrpCat.of (Monoid.Coprod A B) ⟶ ↧H :=
    GrpCat.ofHom (Monoid.Coprod.lift f₁.hom.toMonoidHom f₂.hom.toMonoidHom)
  let fP : P ⟶ H := ProfiniteCompletion.lift f0
  let φ : discreteFreeProCProduct 𝒞 A B ⟶ H :=
    ProfiniteGrp.ofHom
      ⟨TauCeti.proCCompletion.lift hH' fP.hom.toMonoidHom fP.hom.continuous_toFun,
        TauCeti.proCCompletion.continuous_lift hH' fP.hom.toMonoidHom fP.hom.continuous_toFun⟩
  have hlift_eta : ∀ w : Monoid.Coprod A B,
      fP (ProfiniteCompletion.eta (GrpCat.of (Monoid.Coprod A B)) w) = f0 w := fun w ↦ by
    have h := ProfiniteCompletion.lift_eta f0
    exact congrFun (congrArg (fun m : GrpCat.of (Monoid.Coprod A B) ⟶ ↧H ↦ (m : _ → _)) h) w
  refine ⟨φ, ⟨?_, ?_⟩, ?_⟩
  · ext a
    simp only [CategoryTheory.comp_apply, discreteFreeProCProductInl_apply]
    change TauCeti.proCCompletion.lift hH' fP.hom.toMonoidHom fP.hom.continuous_toFun
      (TauCeti.proCCompletion.mk 𝒞 P
        (ProfiniteCompletion.eta (GrpCat.of (Monoid.Coprod A B)) (Monoid.Coprod.inl a))) = f₁ a
    rw [TauCeti.proCCompletion.mk_apply, TauCeti.proCCompletion.lift_mk]
    change fP (ProfiniteCompletion.eta (GrpCat.of (Monoid.Coprod A B)) (Monoid.Coprod.inl a)) = f₁ a
    rw [hlift_eta]
    exact Monoid.Coprod.lift_apply_inl f₁.hom.toMonoidHom f₂.hom.toMonoidHom a
  · ext b
    simp only [CategoryTheory.comp_apply, discreteFreeProCProductInr_apply]
    change TauCeti.proCCompletion.lift hH' fP.hom.toMonoidHom fP.hom.continuous_toFun
      (TauCeti.proCCompletion.mk 𝒞 P
        (ProfiniteCompletion.eta (GrpCat.of (Monoid.Coprod A B)) (Monoid.Coprod.inr b))) = f₂ b
    rw [TauCeti.proCCompletion.mk_apply, TauCeti.proCCompletion.lift_mk]
    change fP (ProfiniteCompletion.eta (GrpCat.of (Monoid.Coprod A B)) (Monoid.Coprod.inr b)) = f₂ b
    rw [hlift_eta]
    exact Monoid.Coprod.lift_apply_inr f₁.hom.toMonoidHom f₂.hom.toMonoidHom b
  · intro ψ ⟨hψ₁, hψ₂⟩
    let q : P ⟶ discreteFreeProCProduct 𝒞 A B :=
      ProfiniteGrp.ofHom ⟨TauCeti.proCCompletion.mk 𝒞 P, TauCeti.proCCompletion.continuous_mk 𝒞 P⟩
    have hqeq : q ≫ ψ = fP := by
      apply ProfiniteCompletion.lift_unique
      rw [ProfiniteCompletion.lift_eta]
      apply ConcreteCategory.hom_ext
      intro w
      change ((forget₂ ProfiniteGrp GrpCat).map (q ≫ ψ)).hom
        (ProfiniteCompletion.eta (GrpCat.of (Monoid.Coprod A B)) w) = f0 w
      have hhom : ((forget₂ ProfiniteGrp GrpCat).map (q ≫ ψ)).hom.comp
          (ProfiniteCompletion.eta (GrpCat.of (Monoid.Coprod A B))).hom =
          Monoid.Coprod.lift f₁.hom.toMonoidHom f₂.hom.toMonoidHom := by
        apply Monoid.Coprod.hom_ext
        · ext a
          exact congrArg (fun m : A ⟶ H ↦ m a) hψ₁
        · ext b
          exact congrArg (fun m : B ⟶ H ↦ m b) hψ₂
      exact DFunLike.congr_fun hhom w
    ext x
    obtain ⟨y, rfl⟩ := TauCeti.proCCompletion.mk_surjective 𝒞 P x
    have hy : ψ (TauCeti.proCCompletion.mk 𝒞 P y) = fP y := congrArg (fun m : P ⟶ H ↦ m y) hqeq
    rw [hy]
    change fP y = TauCeti.proCCompletion.lift hH' fP.hom.toMonoidHom fP.hom.continuous_toFun
      (TauCeti.proCCompletion.mk 𝒞 P y)
    rw [TauCeti.proCCompletion.mk_apply, TauCeti.proCCompletion.lift_mk]
    rfl

end UniversalAPI

/-! ### 2. Krasner–Kaloujnine Wreath-Product Retraction -/

section WreathRetraction

variable {G A H : ProfiniteGrp.{u}}

private theorem section_apply (ι₂ : A ⟶ G) (φ : G ⟶ A) (hsec : ι₂ ≫ φ = 𝟙 A) (a : A) :
    φ (ι₂ a) = a := by
  change (ι₂ ≫ φ) a = a
  rw [hsec]
  rfl

/-- Given a split epimorphism `φ : G ⟶ A` with section `ι₂ : A ⟶ G`, the conjugation projection
`conjProj ι₂ φ hsec a g = ι₂ a⁻¹ * g * (ι₂ (φ g))⁻¹ * ι₂ a` takes values in `kerProfiniteGrp φ`
and satisfies the wreath-product 1-cocycle law. -/
def conjProj (ι₂ : A ⟶ G) (φ : G ⟶ A) (hsec : ι₂ ≫ φ = 𝟙 A) (a : A) (g : G) :
    kerProfiniteGrp φ :=
  ⟨ι₂ a⁻¹ * g * (ι₂ (φ g))⁻¹ * ι₂ a, by
    change φ (ι₂ a⁻¹ * g * (ι₂ (φ g))⁻¹ * ι₂ a) = 1
    simp only [map_inv, map_mul, section_apply ι₂ φ hsec, mul_inv_cancel_right, inv_mul_cancel]⟩

theorem conjProj_val (ι₂ : A ⟶ G) (φ : G ⟶ A) (hsec : ι₂ ≫ φ = 𝟙 A) (a : A) (g : G) :
    (conjProj ι₂ φ hsec a g).val = ι₂ a⁻¹ * g * (ι₂ (φ g))⁻¹ * ι₂ a := rfl

/-- For fixed `a : A`, `conjProj ι₂ φ hsec a : G → kerProfiniteGrp φ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_conjProj (ι₂ : A ⟶ G) (φ : G ⟶ A) (hsec : ι₂ ≫ φ = 𝟙 A) (a : A) :
    Continuous (conjProj ι₂ φ hsec a) :=
  Continuous.subtype_mk
    (((continuous_const.mul continuous_id).mul
      ((ι₂.hom.continuous_toFun.comp φ.hom.continuous_toFun).inv)).mul continuous_const) _

/-- Twisted multiplicative cocycle identity for `conjProj`. -/
theorem conjProj_mul (ι₂ : A ⟶ G) (φ : G ⟶ A) (hsec : ι₂ ≫ φ = 𝟙 A)
    (a : A) (g₁ g₂ : G) :
    conjProj ι₂ φ hsec a (g₁ * g₂) =
      conjProj ι₂ φ hsec a g₁ * conjProj ι₂ φ hsec ((φ g₁)⁻¹ * a) g₂ := by
  apply Subtype.ext
  change ι₂ a⁻¹ * (g₁ * g₂) * (ι₂ (φ (g₁ * g₂)))⁻¹ * ι₂ a =
    (ι₂ a⁻¹ * g₁ * (ι₂ (φ g₁))⁻¹ * ι₂ a) *
      (ι₂ ((φ g₁)⁻¹ * a)⁻¹ * g₂ * (ι₂ (φ g₂))⁻¹ * ι₂ ((φ g₁)⁻¹ * a))
  simp only [map_inv, map_mul, mul_inv_rev, mul_assoc, inv_inv,
    mul_inv_cancel_left, inv_mul_cancel_left]

/-- Evaluating `conjProj` on elements of the section `ι₂` yields `1`. -/
@[simp]
theorem conjProj_section (ι₂ : A ⟶ G) (φ : G ⟶ A) (hsec : ι₂ ≫ φ = 𝟙 A)
    (a b : A) :
    conjProj ι₂ φ hsec a (ι₂ b) = 1 := by
  apply Subtype.ext
  change ι₂ a⁻¹ * ι₂ b * (ι₂ (φ (ι₂ b)))⁻¹ * ι₂ a = 1
  simp only [map_inv, section_apply ι₂ φ hsec, mul_inv_cancel_right, inv_mul_cancel]

/-- Evaluating `conjProj` at `a = 1` restricts to the identity on `kerProfiniteGrp φ`. -/
@[simp]
theorem conjProj_one_ker (ι₂ : A ⟶ G) (φ : G ⟶ A) (hsec : ι₂ ≫ φ = 𝟙 A)
    (k : kerProfiniteGrp φ) :
    conjProj ι₂ φ hsec 1 k.val = k := by
  apply Subtype.ext
  have hk : φ k.val = 1 := k.property
  change ι₂ 1⁻¹ * k.val * (ι₂ (φ k.val))⁻¹ * ι₂ 1 = k.val
  simp only [inv_one, map_one, one_mul, hk, mul_one]

/-- Krasner–Kaloujnine wreath-product lift: a continuous homomorphism `ψ : kerProfiniteGrp φ ⟶ H`
extends to a continuous homomorphism `G ⟶ wreath H A` agreeing with `wreathInl` on `ι₂`. -/
def liftToWreath [DiscreteTopology A] (ι₂ : A ⟶ G) (φ : G ⟶ A) (hsec : ι₂ ≫ φ = 𝟙 A)
    (ψ : kerProfiniteGrp φ ⟶ H) : G ⟶ wreath H A :=
  ProfiniteGrp.ofHom (X := G) (Y := H ≀ᵣ A)
    { toFun := fun g ↦ ⟨fun a ↦ ψ (conjProj ι₂ φ hsec a g), φ g⟩
      map_one' := by
        ext a
        · have h1 : conjProj ι₂ φ hsec a 1 = 1 := by
            apply Subtype.ext
            change ι₂ a⁻¹ * 1 * (ι₂ (φ 1))⁻¹ * ι₂ a = 1
            simp only [map_inv, mul_one, map_one, inv_one, inv_mul_cancel]
          change ψ (conjProj ι₂ φ hsec a 1) = 1
          rw [h1, map_one]
        · exact map_one φ.hom
      map_mul' := fun g₁ g₂ ↦ by
        ext a
        · change ψ (conjProj ι₂ φ hsec a (g₁ * g₂)) =
            ψ (conjProj ι₂ φ hsec a g₁) * ψ (conjProj ι₂ φ hsec ((φ g₁)⁻¹ * a) g₂)
          rw [conjProj_mul, map_mul]
        · exact map_mul φ.hom g₁ g₂
      continuous_toFun :=
        RegularWreathProduct.continuous_mk
          (continuous_pi fun a ↦ ψ.hom.continuous_toFun.comp (continuous_conjProj ι₂ φ hsec a))
          φ.hom.continuous_toFun }

@[simp, grind =]
theorem liftToWreath_apply [DiscreteTopology A] (ι₂ : A ⟶ G) (φ : G ⟶ A) (hsec : ι₂ ≫ φ = 𝟙 A)
    (ψ : kerProfiniteGrp φ ⟶ H) (g : G) :
    liftToWreath ι₂ φ hsec ψ g = ⟨fun a ↦ ψ (conjProj ι₂ φ hsec a g), φ g⟩ := rfl

/-- The wreath lift `liftToWreath` sends the section `ι₂` to `wreathInl H A`. -/
@[simp]
theorem liftToWreath_comp_section [DiscreteTopology A] (ι₂ : A ⟶ G) (φ : G ⟶ A)
    (hsec : ι₂ ≫ φ = 𝟙 A) (ψ : kerProfiniteGrp φ ⟶ H) :
    ι₂ ≫ liftToWreath ι₂ φ hsec ψ = wreathInl H A := by
  ext b
  refine RegularWreathProduct.ext (funext fun a ↦ ?_) (section_apply ι₂ φ hsec b)
  change ψ (conjProj ι₂ φ hsec a (ι₂ b)) = 1
  rw [conjProj_section, map_one]

/-- The wreath lift `liftToWreath` projects onto `φ` along `wreathRightHom H A`. -/
@[simp]
theorem liftToWreath_comp_wreathRightHom [DiscreteTopology A] (ι₂ : A ⟶ G) (φ : G ⟶ A)
    (hsec : ι₂ ≫ φ = 𝟙 A) (ψ : kerProfiniteGrp φ ⟶ H) :
    liftToWreath ι₂ φ hsec ψ ≫ wreathRightHom H A = φ := by
  ext g
  rfl

/-- Extracting a homomorphism `kerProfiniteGrp φ ⟶ H` from a morphism `Φ : G ⟶ wreath H A`
covering `φ`. -/
def projFromWreath [DiscreteTopology A] (φ : G ⟶ A)
    (Φ : G ⟶ wreath H A) (hΦ : ∀ g : G, (Φ g).right = φ g) :
    kerProfiniteGrp φ ⟶ H :=
  ProfiniteGrp.ofHom (X := kerProfiniteGrp φ) (Y := H)
    { toFun := fun k ↦ (Φ k.val).left 1
      map_one' := by
        change (Φ 1).left 1 = 1
        rw [map_one]
        rfl
      map_mul' := fun k₁ k₂ ↦ by
        change (Φ (k₁.val * k₂.val)).left 1 = (Φ k₁.val).left 1 * (Φ k₂.val).left 1
        rw [map_mul]
        change (Φ k₁.val).left 1 * (Φ k₂.val).left ((Φ k₁.val).right⁻¹ * 1) =
          (Φ k₁.val).left 1 * (Φ k₂.val).left 1
        have hk₁ : (Φ k₁.val).right = 1 := by rw [hΦ k₁.val]; exact k₁.property
        simp only [hk₁, inv_one, mul_one]
      continuous_toFun :=
        (continuous_apply 1).comp
          (RegularWreathProduct.continuous_left.comp
            (Φ.hom.continuous_toFun.comp continuous_subtypeVal)) }

@[simp, grind =]
theorem projFromWreath_apply [DiscreteTopology A] (φ : G ⟶ A)
    (Φ : G ⟶ wreath H A) (hΦ : ∀ g : G, (Φ g).right = φ g) (k : kerProfiniteGrp φ) :
    projFromWreath φ Φ hΦ k = (Φ k.val).left 1 := rfl

/-- `projFromWreath` is a left inverse to `liftToWreath`. -/
@[simp]
theorem projFromWreath_liftToWreath [DiscreteTopology A]
    (ι₂ : A ⟶ G) (φ : G ⟶ A) (hsec : ι₂ ≫ φ = 𝟙 A) (ψ : kerProfiniteGrp φ ⟶ H) :
    projFromWreath φ (liftToWreath ι₂ φ hsec ψ) (fun _ ↦ rfl) = ψ := by
  ext k
  change ψ (conjProj ι₂ φ hsec 1 k.val) = ψ k
  rw [conjProj_one_ker]

end WreathRetraction

/-! ### 3. General Kernel Structure Theorems -/

section KernelTheorems

/-- **Kernel of the codiagonal epimorphism on `A *^C A`**: for any extension-closed variety `C`,
any finite discrete group `A ∈ C`, and any binary free pro-`C` product `G = A *^C A`, the kernel
of the codiagonal homomorphism `φ : G ⟶ A` induced by `(𝟙 A, 𝟙 A)` is a free pro-`C` group of rank
`Nat.card A - 1`. -/
theorem isFreeProCGroupOfRank_ker_diag
    {C : FiniteGrp.{u} → Prop} (hC : IsExtensionClosedVariety C)
    (A : ProfiniteGrp.{u}) [Finite A] (hAC : C (FiniteGrp.of A))
    (G : ProfiniteGrp.{u}) (ι₁ ι₂ : A ⟶ G)
    (hG : IsBinaryFreeProCProduct C A A G ι₁ ι₂)
    (φ : G ⟶ A) (hφ_left : ι₁ ≫ φ = 𝟙 A) (hφ_right : ι₂ ≫ φ = 𝟙 A) :
    IsFreeProCGroupOfRank C (Nat.card A - 1) (kerProfiniteGrp φ) := by
  classical
  have hAproC : IsProC C A := fun N ↦
    hC.of_surjective (QuotientGroup.mk' N.toSubgroup)
      (QuotientGroup.mk'_surjective N.toSubgroup) hAC
  have hι₁_φ : ∀ x : A, φ (ι₁ x) = x := fun x ↦ by
    change (ι₁ ≫ φ) x = x
    rw [hφ_left]
    rfl
  refine ⟨isProC_kerProfiniteGrp hC hG.1 φ, ?_⟩
  let _ : Fintype A := Fintype.ofFinite A
  have hcard : Fintype.card {x : A // x ≠ 1} = Nat.card A - 1 := by
    rw [Fintype.card_subtype_compl, Nat.card_eq_fintype_card, Fintype.card_subtype_eq]
  let e₁ : Fin (Nat.card A - 1) ≃ {x : A // x ≠ 1} := (Fintype.equivFinOfCardEq hcard).symm
  let t : A → kerProfiniteGrp φ := fun x ↦ conjProj ι₂ φ hφ_right 1 (ι₁ x)
  refine ⟨fun i ↦ t (e₁ i).val, ?_⟩
  intro H hH s
  let c : A → H := fun x ↦ if hx : x = 1 then 1 else s (e₁.symm ⟨x, hx⟩)
  have hc1 : c 1 = 1 := by simp [c]
  have hce : ∀ i : Fin (Nat.card A - 1), c (e₁ i).val = s i := fun i ↦ by
    simp [c, (e₁ i).property]
  let r₁ : A ⟶ wreath H A :=
    ProfiniteGrp.ofHom (X := A) (Y := H ≀ᵣ A)
      { toFun := fun x ↦ ⟨fun a ↦ (c a⁻¹)⁻¹ * c (a⁻¹ * x), x⟩
        map_one' := by
          ext a
          · change (c a⁻¹)⁻¹ * c (a⁻¹ * 1) = 1
            simp only [mul_one, inv_mul_cancel]
          · rfl
        map_mul' := fun x y ↦ by
          ext a
          · change (c a⁻¹)⁻¹ * c (a⁻¹ * (x * y)) =
              ((c a⁻¹)⁻¹ * c (a⁻¹ * x)) * ((c (x⁻¹ * a)⁻¹)⁻¹ * c ((x⁻¹ * a)⁻¹ * y))
            simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
          · rfl
        continuous_toFun := continuous_of_discreteTopology }
  have hWproC : IsProC C (wreath H A) := isProC_wreath hC H A hAC hH
  obtain ⟨Φ, ⟨hΦ₁, hΦ₂⟩, hΦuniq⟩ := hG.2 hWproC r₁ (wreathInl H A)
  have hΦright : ∀ g : G, (Φ g).right = φ g := by
    have heq : Φ ≫ wreathRightHom H A = φ :=
      (hG.2 hAproC (𝟙 A) (𝟙 A)).unique
        ⟨by
          ext x
          exact congrArg RegularWreathProduct.right
            (congrArg (fun m : A ⟶ wreath H A ↦ m x) hΦ₁),
         by
          ext x
          exact congrArg RegularWreathProduct.right
            (congrArg (fun m : A ⟶ wreath H A ↦ m x) hΦ₂)⟩
        ⟨hφ_left, hφ_right⟩
    intro g
    exact congrArg (fun m : G ⟶ A ↦ m g) heq
  let ψ := projFromWreath φ Φ hΦright
  have hψt : ∀ x : A, ψ (t x) = c x := fun x ↦ by
    have htval : (t x).val = ι₁ x * (ι₂ x)⁻¹ := by
      change ι₂ 1⁻¹ * ι₁ x * (ι₂ (φ (ι₁ x)))⁻¹ * ι₂ 1 = ι₁ x * (ι₂ x)⁻¹
      simp only [inv_one, map_one, one_mul, hι₁_φ, mul_one]
    change (Φ (t x).val).left 1 = c x
    rw [htval, map_mul, map_inv]
    have h1x : Φ (ι₁ x) = r₁ x := congrArg (fun m : A ⟶ wreath H A ↦ m x) hΦ₁
    have h2x : Φ (ι₂ x) = wreathInl H A x := congrArg (fun m : A ⟶ wreath H A ↦ m x) hΦ₂
    rw [h1x, h2x, ← map_inv (wreathInl H A).hom x]
    change ((c 1⁻¹)⁻¹ * c (1⁻¹ * x)) * 1 = c x
    simp only [inv_one, hc1, one_mul, mul_one]
  refine ⟨ψ, fun i ↦ by rw [hψt, hce], ?_⟩
  intro ψ' hψ'
  have hψ't : ∀ x : A, ψ' (t x) = c x := fun x ↦ by
    by_cases hx : x = 1
    · subst hx
      have ht1 : t 1 = 1 := by
        apply Subtype.ext
        change ι₂ 1⁻¹ * ι₁ 1 * (ι₂ (φ (ι₁ 1)))⁻¹ * ι₂ 1 = 1
        simp only [inv_one, map_one, mul_one]
      rw [ht1, map_one, hc1]
    · let i := e₁.symm ⟨x, hx⟩
      have hi : (e₁ i).val = x := by simp only [Equiv.apply_symm_apply, i]
      rw [← hi, hψ' i, hce i]
  let Φ' := liftToWreath ι₂ φ hφ_right ψ'
  have hΦ'eq : Φ' = Φ := by
    apply hΦuniq
    refine ⟨?_, liftToWreath_comp_section ι₂ φ hφ_right ψ'⟩
    have hleft1 : ∀ z : A, (Φ' (ι₁ z)).left 1 = c z := fun z ↦ hψ't z
    have hright : ∀ z : A, (Φ' (ι₁ z)).right = z := fun z ↦ hι₁_φ z
    ext x
    refine RegularWreathProduct.ext (funext fun a ↦ ?_) (hright x)
    have hmul : (Φ' (ι₁ (a⁻¹ * x))).left 1 =
        (Φ' (ι₁ a⁻¹)).left 1 * (Φ' (ι₁ x)).left a := by
      rw [map_mul, map_mul]
      change (Φ' (ι₁ a⁻¹)).left 1 * (Φ' (ι₁ x)).left ((Φ' (ι₁ a⁻¹)).right⁻¹ * 1) =
        (Φ' (ι₁ a⁻¹)).left 1 * (Φ' (ι₁ x)).left a
      rw [hright]
      simp only [inv_inv, mul_one]
    rw [hleft1, hleft1] at hmul
    change (Φ' (ι₁ x)).left a = (c a⁻¹)⁻¹ * c (a⁻¹ * x)
    rw [hmul, inv_mul_cancel_left]
  rw [← projFromWreath_liftToWreath ι₂ φ hφ_right ψ']
  ext k
  change (Φ' k.val).left 1 = (Φ k.val).left 1
  rw [hΦ'eq]

/-- **Kernel of the second-factor projection on `B *^C A`**: for any extension-closed variety `C`,
any profinite group `B`, any finite discrete group `A ∈ C`, and any binary free pro-`C` product
`G = B *^C A`, the kernel of the projection `φ : G ⟶ A` induced by `(1, 𝟙 A)` is the free pro-`C`
product of copies of `B` indexed by `A`. -/
theorem isFreeProCProductOfFamily_ker_snd
    {C : FiniteGrp.{u} → Prop} (hC : IsExtensionClosedVariety C)
    (B A : ProfiniteGrp.{u}) [Finite A] (hAC : C (FiniteGrp.of A))
    (G : ProfiniteGrp.{u}) (ι₁ : B ⟶ G) (ι₂ : A ⟶ G)
    (hG : IsBinaryFreeProCProduct C B A G ι₁ ι₂)
    (φ : G ⟶ A) (hφ_left : ι₁ ≫ φ = trivialHom B A) (hφ_right : ι₂ ≫ φ = 𝟙 A) :
    IsFreeProCProductOfFamily C (fun _ : A ↦ B) (kerProfiniteGrp φ) := by
  have hAproC : IsProC C A := fun N ↦
    hC.of_surjective (QuotientGroup.mk' N.toSubgroup)
      (QuotientGroup.mk'_surjective N.toSubgroup) hAC
  have hι₁_φ : ∀ x : B, φ (ι₁ x) = 1 := fun x ↦ by
    change (ι₁ ≫ φ) x = 1
    rw [hφ_left]
    rfl
  refine ⟨isProC_kerProfiniteGrp hC hG.1 φ, ?_⟩
  let j : A → (B ⟶ kerProfiniteGrp φ) := fun a ↦
    ProfiniteGrp.ofHom (X := B) (Y := kerProfiniteGrp φ)
      { toFun := fun x ↦ conjProj ι₂ φ hφ_right a⁻¹ (ι₁ x)
        map_one' := by
          apply Subtype.ext
          change ι₂ (a⁻¹)⁻¹ * ι₁ 1 * (ι₂ (φ (ι₁ 1)))⁻¹ * ι₂ a⁻¹ = 1
          simp only [inv_inv, map_one, mul_one, inv_one, map_inv, mul_inv_cancel]
        map_mul' := fun x y ↦ by
          apply Subtype.ext
          change ι₂ (a⁻¹)⁻¹ * ι₁ (x * y) * (ι₂ (φ (ι₁ (x * y))))⁻¹ * ι₂ a⁻¹ =
            (ι₂ (a⁻¹)⁻¹ * ι₁ x * (ι₂ (φ (ι₁ x)))⁻¹ * ι₂ a⁻¹) *
              (ι₂ (a⁻¹)⁻¹ * ι₁ y * (ι₂ (φ (ι₁ y)))⁻¹ * ι₂ a⁻¹)
          simp only [inv_inv, map_mul, hι₁_φ, mul_one, map_one, inv_one, map_inv,
            mul_assoc, inv_mul_cancel_left]
        continuous_toFun :=
          (continuous_conjProj ι₂ φ hφ_right a⁻¹).comp ι₁.hom.continuous_toFun }
  refine ⟨j, fun H hH f ↦ ?_⟩
  let r₁ : B ⟶ wreath H A :=
    ProfiniteGrp.ofHom (X := B) (Y := H ≀ᵣ A)
      { toFun := fun x ↦ ⟨fun a ↦ f a⁻¹ x, 1⟩
        map_one' := by
          ext a
          · exact map_one (f a⁻¹).hom
          · rfl
        map_mul' := fun x y ↦ by
          ext a
          · change f a⁻¹ (x * y) = f a⁻¹ x * f (1⁻¹ * a)⁻¹ y
            have ha : (1⁻¹ * a)⁻¹ = a⁻¹ := by simp only [inv_one, one_mul]
            rw [ha, map_mul]
          · change (1 : A) = 1 * 1
            simp only [mul_one]
        continuous_toFun :=
          RegularWreathProduct.continuous_mk
            (continuous_pi fun a ↦ (f a⁻¹).hom.continuous_toFun) continuous_const }
  have hWproC : IsProC C (wreath H A) := isProC_wreath hC H A hAC hH
  obtain ⟨Φ, ⟨hΦ₁, hΦ₂⟩, hΦuniq⟩ := hG.2 hWproC r₁ (wreathInl H A)
  have hΦright : ∀ g : G, (Φ g).right = φ g := by
    have heq : Φ ≫ wreathRightHom H A = φ :=
      (hG.2 hAproC (trivialHom B A) (𝟙 A)).unique
        ⟨by
          ext x
          exact congrArg RegularWreathProduct.right
            (congrArg (fun m : B ⟶ wreath H A ↦ m x) hΦ₁),
         by
          ext x
          exact congrArg RegularWreathProduct.right
            (congrArg (fun m : A ⟶ wreath H A ↦ m x) hΦ₂)⟩
        ⟨hφ_left, hφ_right⟩
    intro g
    exact congrArg (fun m : G ⟶ A ↦ m g) heq
  let ψ := projFromWreath φ Φ hΦright
  have hψj : ∀ (a : A) (x : B), ψ (j a x) = f a x := fun a x ↦ by
    have hjval : (j a x).val = ι₂ a * ι₁ x * (ι₂ a)⁻¹ := by
      change ι₂ (a⁻¹)⁻¹ * ι₁ x * (ι₂ (φ (ι₁ x)))⁻¹ * ι₂ a⁻¹ = ι₂ a * ι₁ x * (ι₂ a)⁻¹
      simp only [inv_inv, hι₁_φ, map_one, inv_one, mul_one, map_inv]
    change (Φ (j a x).val).left 1 = f a x
    rw [hjval, map_mul, map_mul, map_inv]
    have h1x : Φ (ι₁ x) = r₁ x := congrArg (fun m : B ⟶ wreath H A ↦ m x) hΦ₁
    have h2a : Φ (ι₂ a) = wreathInl H A a := congrArg (fun m : A ⟶ wreath H A ↦ m a) hΦ₂
    rw [h1x, h2a, ← map_inv (wreathInl H A).hom a]
    have ha : (a⁻¹ * 1)⁻¹ = a := by rw [mul_one, inv_inv]
    change (1 * f (a⁻¹ * 1)⁻¹ x) * 1 = f a x
    rw [one_mul, mul_one, ha]
  refine ⟨ψ, fun a ↦ by ext x; exact hψj a x, ?_⟩
  intro ψ' hψ'
  let Φ' := liftToWreath ι₂ φ hφ_right ψ'
  have hΦ'eq : Φ' = Φ := by
    apply hΦuniq
    refine ⟨?_, liftToWreath_comp_section ι₂ φ hφ_right ψ'⟩
    ext x
    refine RegularWreathProduct.ext (funext fun a ↦ ?_) (hι₁_φ x)
    change ψ' (conjProj ι₂ φ hφ_right a (ι₁ x)) = f a⁻¹ x
    have hja : conjProj ι₂ φ hφ_right a (ι₁ x) = j a⁻¹ x := by
      apply Subtype.ext
      change ι₂ a⁻¹ * ι₁ x * (ι₂ (φ (ι₁ x)))⁻¹ * ι₂ a =
        ι₂ ((a⁻¹)⁻¹)⁻¹ * ι₁ x * (ι₂ (φ (ι₁ x)))⁻¹ * ι₂ (a⁻¹)⁻¹
      simp only [inv_inv]
    rw [hja]
    exact congrArg (fun m : B ⟶ H ↦ m x) (hψ' a⁻¹)
  rw [← projFromWreath_liftToWreath ι₂ φ hφ_right ψ']
  ext k
  change (Φ' k.val).left 1 = (Φ k.val).left 1
  rw [hΦ'eq]

/-- `Fin (Nat.card A)`-indexed form of `isFreeProCProductOfFamily_ker_snd`. -/
theorem isFreeProCProductOfFamily_fin_ker_snd
    {C : FiniteGrp.{u} → Prop} (hC : IsExtensionClosedVariety C)
    (B A : ProfiniteGrp.{u}) [Finite A] (hAC : C (FiniteGrp.of A))
    (G : ProfiniteGrp.{u}) (ι₁ : B ⟶ G) (ι₂ : A ⟶ G)
    (hG : IsBinaryFreeProCProduct C B A G ι₁ ι₂)
    (φ : G ⟶ A) (hφ_left : ι₁ ≫ φ = trivialHom B A) (hφ_right : ι₂ ≫ φ = 𝟙 A) :
    IsFreeProCProductOfFamily C (fun _ : Fin (Nat.card A) ↦ B) (kerProfiniteGrp φ) :=
  (isFreeProCProductOfFamily_ker_snd hC B A hAC G ι₁ ι₂ hG φ hφ_left hφ_right).of_equiv
    (Finite.equivFinOfCardEq (rfl : Nat.card A = Nat.card A)).symm

end KernelTheorems

end ProfiniteGrp
