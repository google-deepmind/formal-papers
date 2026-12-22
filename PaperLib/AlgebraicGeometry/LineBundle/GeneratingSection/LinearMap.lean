module

public import PaperLib.AlgebraicGeometry.Picard.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic

/-!
# Basepoint-Free Linear Systems of Sections and Intertwining Uniqueness

For a commutative ring $R$, an $R$-module $M$, and an $R$-scheme $X$
(`[Scheme.Over X (Spec (.of R))]`), this module defines basepoint-free $R$-linear maps
$v : M \to_R \Gamma(X, \mathcal{L})$ into the global sections of an invertible
$\mathcal{O}_X$-module $\mathcal{L}$, proves global uniqueness of intertwining
$\mathcal{O}_X$-module morphisms, and bundles equivalence classes of generating linear pairs
$(\mathcal{L}, v)$.

## Main declarations

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsGeneratingLinearMap`: predicate that
  $\bigsqcup_{m \in M} X_{v(m)} = \top$, with `isGeneratingLinearMap_def`,
  `isGeneratingLinearMap_iff`, `isGeneratingLinearMap_iff_forall`, `isGloballyGenerated`, and
  `pullback`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackGlobalSectionsLinearMap`: $R$-linear pullback
  of global sections along a `Spec R`-morphism.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isGeneratingLinearMap_trivial_polynomial_int` and
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.not_isGeneratingLinearMap_zero_polynomial_int`:
  positive and negative `[Nontrivial]` witnesses on $\mathbb{A}^1_{\mathbb{Z}}$.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsGeneratingLinearMap.module_hom_ext`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsGeneratingLinearMap.hom_ext`, and
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsGeneratingLinearMap.eq_of_intertwining`: uniqueness
  of morphisms and isomorphisms intertwining basepoint-free linear maps.
* `TauCeti.AlgebraicGeometry.GeneratingLinearMap`,
  `TauCeti.AlgebraicGeometry.GeneratingLinearPair`,
  `TauCeti.AlgebraicGeometry.GeneratingLinearPair.Rel`, and
  `TauCeti.AlgebraicGeometry.GeneratingLinearClass`: bundled generating linear pairs, pullback, and
  isomorphism classes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

/-! ### Basepoint-free linear maps and intertwining uniqueness -/

section GeneratingLinearMap

variable (R : Type u) [CommRing R] {M : Type u} [AddCommMonoid M] [Module R M]
variable {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]

namespace InvertibleSheaf

/-- An $R$-linear map $v : M \to \Gamma(X, \mathcal{L})$ into the global sections of an invertible
$\mathcal{O}_X$-module $\mathcal{L}$ on an $R$-scheme $X$ is **basepoint-free** if
$\bigsqcup_{m \in M} X_{v(m)} = \top$. -/
def IsGeneratingLinearMap (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤)) : Prop :=
  ⨆ m : M, L.obj.nonvanishingLocus (v m) = ⊤

variable {R}

/-- Definitional unfolding of `InvertibleSheaf.IsGeneratingLinearMap`. -/
theorem isGeneratingLinearMap_def (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤)) :
    L.IsGeneratingLinearMap R v = (⨆ m : M, L.obj.nonvanishingLocus (v m) = ⊤) := rfl

/-- Characterization of `InvertibleSheaf.IsGeneratingLinearMap` as an equality of open covers. -/
@[simp, grind =]
theorem isGeneratingLinearMap_iff {L : InvertibleSheaf X} {v : M →ₗ[R] Γ(L.obj, ⊤)} :
    L.IsGeneratingLinearMap R v ↔ ⨆ m : M, L.obj.nonvanishingLocus (v m) = ⊤ := Iff.rfl

/-- Pointwise characterization: $v$ is basepoint-free iff every $x \in X$ lies in $X_{v(m)}$ for
some $m \in M$. -/
theorem isGeneratingLinearMap_iff_forall (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤)) :
    L.IsGeneratingLinearMap R v ↔ ∀ x : X, ∃ m : M, x ∈ L.obj.nonvanishingLocus (v m) :=
  ⟨fun h x ↦ Opens.mem_iSup.mp (h.symm ▸ Opens.mem_top x),
    fun h ↦ top_unique fun x _ ↦ Opens.mem_iSup.mpr (h x)⟩

/-- Any invertible sheaf admitting a basepoint-free $R$-linear map is globally generated. -/
theorem IsGeneratingLinearMap.isGloballyGenerated {L : InvertibleSheaf X}
    {v : M →ₗ[R] Γ(L.obj, ⊤)} (hv : L.IsGeneratingLinearMap R v) : L.IsGloballyGenerated :=
  isGloballyGenerated_iff.mpr fun x ↦
    let ⟨m, hm⟩ := (isGeneratingLinearMap_iff_forall L v).mp hv x; ⟨v m, hm⟩

/-- Pulling back global sections of an invertible sheaf along a `Spec R`-morphism $f : X \to Y$
as an $R$-linear map. -/
def pullbackGlobalSectionsLinearMap {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of R))]
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of R))] (L : InvertibleSheaf Y) :
    Γ(L.obj, ⊤) →ₗ[R] Γ(((InvertibleSheaf.pullback f).obj L).obj, ⊤) where
  toFun := f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge
  map_add' := map_add _
  map_smul' r s := by
    change f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge (r • s) =
      r • f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge s
    rw [Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
      Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul, map_smulₛₗ]
    exact congrArg (· • _) ((ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app f) _).trans
      (Scheme.Modules.app_baseRingToStructurePresheaf R f ⊤ r))

/-- Evaluation of `pullbackGlobalSectionsLinearMap` on a global section. -/
@[simp]
theorem pullbackGlobalSectionsLinearMap_apply {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of R))]
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of R))] (L : InvertibleSheaf Y) (s : Γ(L.obj, ⊤)) :
    pullbackGlobalSectionsLinearMap (R := R) f L s =
      f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge s := rfl

/-- Basepoint-freeness is preserved under pullback along any `Spec R`-morphism $f : X \to Y$. -/
theorem IsGeneratingLinearMap.pullback {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of R))]
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of R))] {L : InvertibleSheaf Y}
    {v : M →ₗ[R] Γ(L.obj, ⊤)} (hv : L.IsGeneratingLinearMap R v) :
    ((InvertibleSheaf.pullback f).obj L).IsGeneratingLinearMap R
      ((pullbackGlobalSectionsLinearMap (R := R) f L).comp v) := by
  rw [isGeneratingLinearMap_iff] at hv ⊢
  have hloc (m : M) : ((InvertibleSheaf.pullback f).obj L).obj.nonvanishingLocus
      (f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge (v m)) =
      f ⁻¹ᵁ L.obj.nonvanishingLocus (v m) := by
    change ((Scheme.Modules.pullback f).obj L.obj).nonvanishingLocus _ = _
    rw [Scheme.Modules.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]
  simp only [LinearMap.comp_apply, pullbackGlobalSectionsLinearMap_apply, hloc,
    ← Scheme.Hom.preimage_iSup, hv, Scheme.Hom.preimage_top]

/-- Positive `[Nontrivial]` witness on $\mathbb{A}^1_{\mathbb{Z}} = \mathrm{Spec}\,\mathbb{Z}[T]$:
the unit scalar map is basepoint-free. -/
theorem isGeneratingLinearMap_trivial_polynomial_int :
    let A := Spec (.of (Polynomial ℤ))
    let _ : Scheme.Over A A := ⟨𝟙 _⟩
    let O : InvertibleSheaf A := ⟨(SheafOfModules.unit A.ringCatSheaf : A.Modules), inferInstance⟩
    let one : Γ(O.obj, ⊤) := (1 : Γ(A, ⊤))
    IsGeneratingLinearMap (Polynomial ℤ) O
      (LinearMap.toSpanSingleton (Polynomial ℤ) Γ(O.obj, ⊤) one) := by
  intro A _ O one; rw [isGeneratingLinearMap_iff, eq_top_iff]
  refine le_iSup_of_le (1 : Polynomial ℤ) ?_
  rw [LinearMap.toSpanSingleton_apply, one_smul, Scheme.Modules.nonvanishingLocus_unit,
    A.basicOpen_one]

/-- Negative `[Nontrivial]` witness on $\mathbb{A}^1_{\mathbb{Z}} = \mathrm{Spec}\,\mathbb{Z}[T]$:
the zero map is not basepoint-free. -/
theorem not_isGeneratingLinearMap_zero_polynomial_int :
    let A := Spec (.of (Polynomial ℤ))
    let _ : Scheme.Over A A := ⟨𝟙 _⟩
    let O : InvertibleSheaf A := ⟨(SheafOfModules.unit A.ringCatSheaf : A.Modules), inferInstance⟩
    ¬ IsGeneratingLinearMap (Polynomial ℤ) O (0 : Polynomial ℤ →ₗ[Polynomial ℤ] Γ(O.obj, ⊤)) := by
  intro A _ O htop; rw [isGeneratingLinearMap_iff] at htop
  have hbot : (⨆ m : Polynomial ℤ, O.obj.nonvanishingLocus
      ((0 : Polynomial ℤ →ₗ[Polynomial ℤ] Γ(O.obj, ⊤)) m)) = ⊥ := by
    simp only [LinearMap.zero_apply, Scheme.Modules.nonvanishingLocus_zero, iSup_bot]
  obtain ⟨x⟩ := (inferInstance : Nonempty A)
  have hx : x ∈ (⊤ : A.Opens) := Opens.mem_top x
  rw [← htop, hbot] at hx; exact hx

/-- Any two morphisms $\varphi, \psi : \mathcal{L}_1.\mathrm{obj} \to \mathcal{N}$ of
$\mathcal{O}_X$-modules agreeing on $v_1(m)$ for all $m \in M$ are equal. -/
theorem IsGeneratingLinearMap.module_hom_ext {L₁ : InvertibleSheaf X}
    {v₁ : M →ₗ[R] Γ(L₁.obj, ⊤)} (hv₁ : L₁.IsGeneratingLinearMap R v₁) {N : X.Modules}
    {φ ψ : L₁.obj ⟶ N} (h : ∀ m : M, φ.app ⊤ (v₁ m) = ψ.app ⊤ (v₁ m)) : φ = ψ := by
  have hnat (p : L₁.obj ⟶ N) {U V : X.Opens} (i : V ⟶ U) (s : Γ(L₁.obj, U)) :
      p.app V (L₁.obj.presheaf.map i.op s) = N.presheaf.map i.op (p.app U s) :=
    p.mapPresheaf.naturality_apply i.op s
  ext U s
  apply TopCat.Presheaf.section_ext (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
  intro x hx
  obtain ⟨m, hxm⟩ := (isGeneratingLinearMap_iff_forall L₁ v₁).mp hv₁ x
  let V := U ⊓ L₁.obj.nonvanishingLocus (v₁ m)
  let i : V ⟶ U := homOfLE inf_le_left
  have hV : V ≤ L₁.obj.nonvanishingLocus (L₁.obj.presheaf.map V.leTop.op (v₁ m)) := by
    rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl inf_le_right
  obtain ⟨r, hr⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hV
    (L₁.obj.presheaf.map i.op s)
  have heq : N.presheaf.map i.op (φ.app U s) = N.presheaf.map i.op (ψ.app U s) := by
    rw [← hnat, ← hnat, ← hr, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul,
      hnat, hnat, h m]
  rw [← TopCat.Presheaf.germ_res_apply N.presheaf i x ⟨hx, hxm⟩,
    ← TopCat.Presheaf.germ_res_apply N.presheaf i x ⟨hx, hxm⟩]
  exact congrArg _ heq

/-- Any two morphisms $\varphi, \psi: \mathcal{L}_1 \to \mathcal{L}_2$ of invertible sheaves
agreeing on $v_1(m)$ for all $m \in M$ are equal (
part (a)). -/
theorem IsGeneratingLinearMap.hom_ext {L₁ L₂ : InvertibleSheaf X}
    {v₁ : M →ₗ[R] Γ(L₁.obj, ⊤)} (hv₁ : L₁.IsGeneratingLinearMap R v₁)
    {φ ψ : L₁ ⟶ L₂} (h : ∀ m : M, φ.hom.app ⊤ (v₁ m) = ψ.hom.app ⊤ (v₁ m)) : φ = ψ :=
  ObjectProperty.hom_ext _ (hv₁.module_hom_ext h)

/-- An isomorphism $\varphi : \mathcal{L}_1 \cong \mathcal{L}_2$ intertwining a basepoint-free
linear map $v_1$ with $v_2$ is unique when it exists. -/
theorem IsGeneratingLinearMap.eq_of_intertwining {L₁ L₂ : InvertibleSheaf X}
    {v₁ : M →ₗ[R] Γ(L₁.obj, ⊤)} {v₂ : M →ₗ[R] Γ(L₂.obj, ⊤)}
    (hv₁ : L₁.IsGeneratingLinearMap R v₁) {φ ψ : L₁ ≅ L₂}
    (hφ : ∀ m : M, φ.hom.hom.app ⊤ (v₁ m) = v₂ m)
    (hψ : ∀ m : M, ψ.hom.hom.app ⊤ (v₁ m) = v₂ m) : φ = ψ :=
  Iso.ext (hv₁.hom_ext fun m ↦ (hφ m).trans (hψ m).symm)

end InvertibleSheaf

end GeneratingLinearMap

section BundledGeneratingLinear

/-- Subtype of basepoint-free $R$-linear maps $M \to_R \Gamma(X, \mathcal{L})$ on an $R$-scheme
$X$. -/
def GeneratingLinearMap (R M : Type u) [CommRing R] [AddCommMonoid M] [Module R M]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))] (L : InvertibleSheaf X) : Type u :=
  {v : M →ₗ[R] Γ(L.obj, ⊤) // L.IsGeneratingLinearMap R v}

/-- A bundled pair $(\mathcal{L}, v)$ of an invertible $\mathcal{O}_X$-module and a basepoint-free
$R$-linear map $v : M \to \Gamma(X, \mathcal{L})$. -/
structure GeneratingLinearPair (R M : Type u) [CommRing R] [AddCommMonoid M] [Module R M]
    (X : Scheme.{u}) [Scheme.Over X (Spec (.of R))] where
  /-- The underlying invertible $\mathcal{O}_X$-module $\mathcal{L}$. -/
  lineBundle : InvertibleSheaf X
  /-- The bundled basepoint-free $R$-linear map
  $v : M \to_R \Gamma(\mathcal{L}.\mathrm{obj}, \top)$. -/
  generatingMap : GeneratingLinearMap R M lineBundle

namespace GeneratingLinearPair

section PairOps

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M]
variable {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]

/-- Extract the underlying $R$-linear map $M \to_R \Gamma(\mathcal{L}.\mathrm{obj}, \top)$. -/
def linearMap (P : GeneratingLinearPair R M X) : M →ₗ[R] Γ(P.lineBundle.obj, ⊤) :=
  P.generatingMap.val

/-- The linear map of a `GeneratingLinearPair` is basepoint-free. -/
theorem isGeneratingLinearMap (P : GeneratingLinearPair R M X) :
    P.lineBundle.IsGeneratingLinearMap R P.linearMap := P.generatingMap.property

variable (R) in
/-- Constructor for `GeneratingLinearPair` from `(L, v, hv)`. -/
def ofIsGenerating {L : InvertibleSheaf X} (v : M →ₗ[R] Γ(L.obj, ⊤))
    (hv : L.IsGeneratingLinearMap R v) : GeneratingLinearPair R M X := ⟨L, ⟨v, hv⟩⟩

/-- The underlying invertible sheaf of `GeneratingLinearPair.ofIsGenerating R v hv` is `L`. -/
@[simp]
theorem ofIsGenerating_lineBundle {L : InvertibleSheaf X} (v : M →ₗ[R] Γ(L.obj, ⊤))
    (hv : L.IsGeneratingLinearMap R v) : (ofIsGenerating R v hv).lineBundle = L := rfl

/-- The underlying linear map of `GeneratingLinearPair.ofIsGenerating R v hv` is `v`. -/
@[simp]
theorem ofIsGenerating_linearMap {L : InvertibleSheaf X} (v : M →ₗ[R] Γ(L.obj, ⊤))
    (hv : L.IsGeneratingLinearMap R v) : (ofIsGenerating R v hv).linearMap = v := rfl

/-- Two generating linear pairs $(\mathcal{L}_1, v_1)$ and $(\mathcal{L}_2, v_2)$ are **equivalent**
if there exists $\varphi : \mathcal{L}_1 \cong \mathcal{L}_2$ with $\varphi(X)(v_1(m)) = v_2(m)$. -/
def Rel (P₁ P₂ : GeneratingLinearPair R M X) : Prop :=
  ∃ φ : P₁.lineBundle ≅ P₂.lineBundle,
    ∀ m : M, φ.hom.hom.app ⊤ (P₁.linearMap m) = P₂.linearMap m

/-- Characterization of `GeneratingLinearPair.Rel` via an intertwining isomorphism of invertible
sheaves. -/
@[grind =]
theorem rel_iff {P₁ P₂ : GeneratingLinearPair R M X} :
    Rel P₁ P₂ ↔ ∃ φ : P₁.lineBundle ≅ P₂.lineBundle,
      ∀ m : M, φ.hom.hom.app ⊤ (P₁.linearMap m) = P₂.linearMap m := Iff.rfl

/-- Equivalent generating pairs admit a unique intertwining isomorphism. -/
theorem Rel.existsUnique_iso {P₁ P₂ : GeneratingLinearPair R M X} (h : Rel P₁ P₂) :
    ∃! φ : P₁.lineBundle ≅ P₂.lineBundle,
      ∀ m : M, φ.hom.hom.app ⊤ (P₁.linearMap m) = P₂.linearMap m :=
  let ⟨φ, hφ⟩ := h; ⟨φ, hφ, fun _ hψ ↦ P₁.isGeneratingLinearMap.eq_of_intertwining hψ hφ⟩

/-- Equivalence of `GeneratingLinearPair`s is reflexive. -/
theorem rel_refl (P : GeneratingLinearPair R M X) : Rel P P := ⟨Iso.refl _, fun _ ↦ rfl⟩

/-- Equivalence of `GeneratingLinearPair`s is symmetric. -/
theorem rel_symm {P₁ P₂ : GeneratingLinearPair R M X} (h : Rel P₁ P₂) : Rel P₂ P₁ := by
  obtain ⟨φ, hφ⟩ := h; refine ⟨φ.symm, fun m ↦ ?_⟩
  have hid : (φ.hom.hom ≫ φ.inv.hom).app ⊤ (P₁.linearMap m) =
      Scheme.Modules.Hom.app (𝟙 P₁.lineBundle.obj) ⊤ (P₁.linearMap m) :=
    congr(Scheme.Modules.Hom.app
      $(congrArg (fun α : P₁.lineBundle ⟶ P₁.lineBundle ↦ α.hom) φ.hom_inv_id) ⊤ (P₁.linearMap m))
  simpa only [Iso.symm_hom, ← hφ m, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
    ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using hid

/-- Equivalence of `GeneratingLinearPair`s is transitive. -/
theorem rel_trans {P₁ P₂ P₃ : GeneratingLinearPair R M X} (h₁₂ : Rel P₁ P₂) (h₂₃ : Rel P₂ P₃) :
    Rel P₁ P₃ := by
  obtain ⟨φ₁₂, hφ₁₂⟩ := h₁₂; obtain ⟨φ₂₃, hφ₂₃⟩ := h₂₃
  refine ⟨φ₁₂ ≪≫ φ₂₃, fun m ↦ ?_⟩
  change (φ₁₂.hom.hom ≫ φ₂₃.hom.hom).app ⊤ (P₁.linearMap m) = P₃.linearMap m
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hφ₁₂ m, hφ₂₃ m]

/-- Pulling back a `GeneratingLinearPair` along a `Spec R`-morphism $f : X \to Y$. -/
def pullback {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of R))] (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of R))] (P : GeneratingLinearPair R M Y) :
    GeneratingLinearPair R M X :=
  ofIsGenerating R ((InvertibleSheaf.pullbackGlobalSectionsLinearMap (R := R) f
    P.lineBundle).comp P.linearMap) (P.isGeneratingLinearMap.pullback f)

/-- The underlying invertible sheaf of `P.pullback f` is
`(InvertibleSheaf.pullback f).obj P.lineBundle`. -/
theorem pullback_lineBundle {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of R))] (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of R))] (P : GeneratingLinearPair R M Y) :
    (P.pullback f).lineBundle = (InvertibleSheaf.pullback f).obj P.lineBundle := rfl

/-- Evaluation of the pulled-back linear map `(P.pullback f).linearMap` on `m : M`. -/
@[simp]
theorem pullback_linearMap_apply {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of R))] (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of R))] (P : GeneratingLinearPair R M Y) (m : M) :
    (P.pullback f).linearMap m =
      f.pullbackSectionsLE P.lineBundle.obj ⊤ ⊤ f.preimage_top.ge (P.linearMap m) := rfl

end PairOps

/-- Equivalence of `GeneratingLinearPair`s as a `Setoid`. -/
instance instSetoid (R M : Type u) [CommRing R] [AddCommMonoid M] [Module R M]
    (X : Scheme.{u}) [Scheme.Over X (Spec (.of R))] : Setoid (GeneratingLinearPair R M X) where
  r := Rel
  iseqv := ⟨rel_refl, rel_symm, rel_trans⟩

end GeneratingLinearPair

/-- Equivalence classes of pairs $(\mathcal{L}, v)$ on an $R$-scheme $X$. -/
def GeneratingLinearClass (R M : Type u) [CommRing R] [AddCommMonoid M] [Module R M]
    (X : Scheme.{u}) [Scheme.Over X (Spec (.of R))] : Type _ :=
  Quotient (GeneratingLinearPair.instSetoid R M X)

namespace GeneratingLinearClass

section ClassOps

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M]
variable {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]

/-- Quotient projection sending a `GeneratingLinearPair` to its equivalence class. -/
def mk (P : GeneratingLinearPair R M X) : GeneratingLinearClass R M X := Quotient.mk _ P

/-- Two `GeneratingLinearPair`s have the same class iff they are equivalent under
`GeneratingLinearPair.Rel`. -/
@[simp]
theorem mk_eq_mk_iff {P₁ P₂ : GeneratingLinearPair R M X} :
    mk P₁ = mk P₂ ↔ GeneratingLinearPair.Rel P₁ P₂ := Quotient.eq

/-- The quotient map `GeneratingLinearClass.mk` is surjective. -/
theorem mk_surjective :
    Function.Surjective (mk : GeneratingLinearPair R M X → GeneratingLinearClass R M X) :=
  Quotient.mk_surjective

end ClassOps

end GeneratingLinearClass

end BundledGeneratingLinear

end TauCeti.AlgebraicGeometry

end
