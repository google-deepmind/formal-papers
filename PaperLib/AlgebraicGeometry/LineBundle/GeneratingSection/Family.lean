module

public import PaperLib.AlgebraicGeometry.LineBundle.GeneratingSection.LinearMap

/-!
# Generating Coordinate Section Families and Equivalence with Linear Pairs

For a commutative ring $R$ and an $R$-scheme $X$, this module develops basepoint-free coordinate
section families $s : \iota \to \Gamma(X, \mathcal{L})$ of an invertible $\mathcal{O}_X$-module
$\mathcal{L}$ (`IsGeneratingSectionFamily`), global section pullback (`pullbackGlobalSection`),
the canonical equivalence between finite generating section families
`GeneratingSectionFamily R n X` and basepoint-free linear pairs
`GeneratingLinearPair R (Fin (n + 1) → R) X`, and the induced equivalence on isomorphism classes
`GeneratingSectionClass R n X ≃ GeneratingLinearClass R (Fin (n + 1) → R) X`.

## Main declarations

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsGeneratingSectionFamily`: predicate that
  $\bigsqcup_{i : \iota} X_{s_i} = \top$, with `isGeneratingSectionFamily_def`,
  `isGeneratingSectionFamily_iff`, `isGeneratingSectionFamily_iff_forall`, `isGloballyGenerated`,
  and `pullback`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackGlobalSection`: pullback of a global section
  along an arbitrary scheme morphism, with `nonvanishingLocus_pullbackGlobalSection`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isGeneratingSectionFamily_trivial_polynomial_int` and
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.not_isGeneratingSectionFamily_zero_polynomial_int`:
  positive and negative `[Nontrivial]` witnesses on $\mathbb{A}^1_{\mathbb{Z}}$.
* `InvertibleSheaf.isGeneratingLinearMap_constr_iff`,
  `InvertibleSheaf.IsGeneratingLinearMap.isGeneratingSectionFamily_single`,
  and `InvertibleSheaf.IsGeneratingSectionFamily.hom_ext` (in `TauCeti.AlgebraicGeometry`):
  correspondence between generating `(n + 1)`-families and basepoint-free maps out of
  `Fin (n + 1) → R`.
* `TauCeti.AlgebraicGeometry.GeneratingSections`,
  `TauCeti.AlgebraicGeometry.GeneratingSectionFamily`,
  `TauCeti.AlgebraicGeometry.GeneratingSectionClass`,
  `TauCeti.AlgebraicGeometry.generatingSectionFamilyEquivLinearPair`,
  `TauCeti.AlgebraicGeometry.generatingSectionClassEquivLinearClass`,
  `TauCeti.AlgebraicGeometry.nontrivial_generatingSectionClass_specInt`, and
  `TauCeti.AlgebraicGeometry.nontrivial_generatingLinearClass_specInt`: bundled coordinate families,
  equivalences with `GeneratingLinearPair` and `GeneratingLinearClass`, and `[Nontrivial]`
  witnesses on $\mathrm{Spec}\,\mathbb{Z}$.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

/-! ### Coordinate section families and equivalence with linear pairs -/

section GeneratingSectionFamily

namespace InvertibleSheaf

variable {X : Scheme.{u}}

private theorem nonvanishingLocus_add_le (L : InvertibleSheaf X) (s t : Γ(L.obj, ⊤)) :
    L.obj.nonvanishingLocus (s + t) ≤ L.obj.nonvanishingLocus s ⊔ L.obj.nonvanishingLocus t := by
  intro x hx; obtain ⟨V, tr, hxV⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
  let j : V ⟶ ⊤ := V.leTop
  have hcoord (u : Γ(L.obj, ⊤)) : x ∈ L.obj.nonvanishingLocus u ↔
      x ∈ X.basicOpen (Scheme.Modules.trivializationCoordinate L.obj tr (𝟙 V)
        (L.obj.presheaf.map j.op u)) := by
    have hm := Scheme.Modules.nonvanishingLocus_map j u
    rw [Scheme.Modules.nonvanishingLocus_eq_basicOpen tr (𝟙 V)] at hm
    exact ⟨fun hu ↦ hm.symm ▸ ⟨hxV, hu⟩, fun hu ↦ (hm ▸ hu).2⟩
  rw [Opens.mem_sup, hcoord s, hcoord t]
  have hst := (hcoord (s + t)).mp hx; rw [map_add, map_add] at hst
  exact X.basicOpen_add_le _ _ hst

private theorem nonvanishingLocus_base_smul_le {R : Type u} [CommRing R]
    [Scheme.Over X (Spec (.of R))] (L : InvertibleSheaf X) (c : R) (s : Γ(L.obj, ⊤)) :
    L.obj.nonvanishingLocus (c • s) ≤ L.obj.nonvanishingLocus s := by
  rw [Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
    Scheme.Modules.nonvanishingLocus_smul]
  exact inf_le_right

/-- A family of global sections $s : \iota \to \Gamma(X, \mathcal{L})$ of an invertible
$\mathcal{O}_X$-module $\mathcal{L}$ **generates $\mathcal{L}$ globally** (is basepoint-free) if
$\bigsqcup_{i : \iota} X_{s_i} = \top$. -/
def IsGeneratingSectionFamily {ι : Type*} (L : InvertibleSheaf X)
    (s : ι → Γ(L.obj, ⊤)) : Prop :=
  ⨆ i : ι, L.obj.nonvanishingLocus (s i) = ⊤

/-- Definitional unfolding of `InvertibleSheaf.IsGeneratingSectionFamily`. -/
theorem isGeneratingSectionFamily_def {ι : Type*} (L : InvertibleSheaf X)
    (s : ι → Γ(L.obj, ⊤)) :
    L.IsGeneratingSectionFamily s = (⨆ i : ι, L.obj.nonvanishingLocus (s i) = ⊤) := rfl

/-- Characterization of `InvertibleSheaf.IsGeneratingSectionFamily` as an equality of open
covers. -/
@[simp, grind =]
theorem isGeneratingSectionFamily_iff {ι : Type*} {L : InvertibleSheaf X}
    {s : ι → Γ(L.obj, ⊤)} :
    L.IsGeneratingSectionFamily s ↔ ⨆ i : ι, L.obj.nonvanishingLocus (s i) = ⊤ := Iff.rfl

/-- Pointwise characterization: $s$ is a generating section family iff every $x \in X$ lies in
$X_{s_i}$ for some $i$. -/
theorem isGeneratingSectionFamily_iff_forall {ι : Type*} (L : InvertibleSheaf X)
    (s : ι → Γ(L.obj, ⊤)) :
    L.IsGeneratingSectionFamily s ↔ ∀ x : X, ∃ i : ι, x ∈ L.obj.nonvanishingLocus (s i) :=
  ⟨fun h x ↦ Opens.mem_iSup.mp (h.symm ▸ Opens.mem_top x),
    fun h ↦ top_unique fun x _ ↦ Opens.mem_iSup.mpr (h x)⟩

/-- Any invertible sheaf admitting a generating section family is globally generated. -/
theorem IsGeneratingSectionFamily.isGloballyGenerated {ι : Type*} {L : InvertibleSheaf X}
    {s : ι → Γ(L.obj, ⊤)} (hs : L.IsGeneratingSectionFamily s) : L.IsGloballyGenerated :=
  isGloballyGenerated_iff.mpr fun x ↦
    let ⟨i, hi⟩ := (isGeneratingSectionFamily_iff_forall L s).mp hs x; ⟨s i, hi⟩

/-- Pulling back global sections of an invertible sheaf along any scheme morphism $f : Y \to X$. -/
def pullbackGlobalSection {Y : Scheme.{u}} (f : Y ⟶ X) (L : InvertibleSheaf X)
    (s : Γ(L.obj, ⊤)) : Γ(((InvertibleSheaf.pullback f).obj L).obj, ⊤) :=
  f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge s

/-- Definitional unfolding of `InvertibleSheaf.pullbackGlobalSection`. -/
theorem pullbackGlobalSection_def {Y : Scheme.{u}} (f : Y ⟶ X) (L : InvertibleSheaf X)
    (s : Γ(L.obj, ⊤)) :
    pullbackGlobalSection f L s = f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge s := rfl

/-- The nonvanishing locus of a pulled-back global section is the preimage of the original
nonvanishing locus. -/
@[simp, grind =]
theorem nonvanishingLocus_pullbackGlobalSection {Y : Scheme.{u}} (f : Y ⟶ X)
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    ((InvertibleSheaf.pullback f).obj L).obj.nonvanishingLocus (pullbackGlobalSection f L s) =
      f ⁻¹ᵁ L.obj.nonvanishingLocus s := by
  change ((Scheme.Modules.pullback f).obj L.obj).nonvanishingLocus
    (f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge s) = _
  rw [Scheme.Modules.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]

/-- Pulling back a generating section family along any scheme morphism $f : Y \to X$ yields a
generating section family on $Y$. -/
theorem IsGeneratingSectionFamily.pullback {Y : Scheme.{u}} (f : Y ⟶ X) {ι : Type*}
    {L : InvertibleSheaf X} {s : ι → Γ(L.obj, ⊤)} (hs : L.IsGeneratingSectionFamily s) :
    ((InvertibleSheaf.pullback f).obj L).IsGeneratingSectionFamily
      (fun i ↦ pullbackGlobalSection f L (s i)) := by
  rw [isGeneratingSectionFamily_iff] at hs ⊢
  simp only [nonvanishingLocus_pullbackGlobalSection, ← Scheme.Hom.preimage_iSup, hs,
    Scheme.Hom.preimage_top]

/-- Positive `[Nontrivial]` witness on $\mathbb{A}^1_{\mathbb{Z}} = \mathrm{Spec}\,\mathbb{Z}[T]$:
the pair $(1, T)$ of global sections of $\mathcal{O}_{\mathbb{A}^1_{\mathbb{Z}}}$ is a generating
section family indexed by `Fin 2`. -/
theorem isGeneratingSectionFamily_trivial_polynomial_int :
    let A := Spec (.of (Polynomial ℤ))
    let O : InvertibleSheaf A := ⟨(SheafOfModules.unit A.ringCatSheaf : A.Modules), inferInstance⟩
    let one : Γ(O.obj, ⊤) := (1 : Γ(A, ⊤))
    let varT : Γ(O.obj, ⊤) := (Scheme.ΓSpecIso (.of (Polynomial ℤ))).inv Polynomial.X
    O.IsGeneratingSectionFamily ![one, varT] := by
  intro A O one varT; rw [isGeneratingSectionFamily_iff, eq_top_iff]
  refine le_iSup_of_le (0 : Fin 2) ?_
  rw [Matrix.cons_val_zero, Scheme.Modules.nonvanishingLocus_unit, A.basicOpen_one]

/-- Negative `[Nontrivial]` witness on $\mathbb{A}^1_{\mathbb{Z}} = \mathrm{Spec}\,\mathbb{Z}[T]$:
the identically zero `Fin 2`-family of sections of $\mathcal{O}_{\mathbb{A}^1_{\mathbb{Z}}}$ is not
basepoint-free. -/
theorem not_isGeneratingSectionFamily_zero_polynomial_int :
    let A := Spec (.of (Polynomial ℤ))
    let O : InvertibleSheaf A := ⟨(SheafOfModules.unit A.ringCatSheaf : A.Modules), inferInstance⟩
    ¬ O.IsGeneratingSectionFamily (fun _ : Fin 2 ↦ (0 : Γ(O.obj, ⊤))) := by
  intro A O htop; rw [isGeneratingSectionFamily_iff] at htop
  have hbot : (⨆ _ : Fin 2, O.obj.nonvanishingLocus (0 : Γ(O.obj, ⊤))) = ⊥ := by
    simp only [Scheme.Modules.nonvanishingLocus_zero, iSup_bot]
  obtain ⟨x⟩ := (inferInstance : Nonempty A)
  have hx : x ∈ (⊤ : A.Opens) := Opens.mem_top x
  rw [← htop, hbot] at hx; exact hx

/-- Over a commutative ring $R$, the $R$-linear map `(Fin (n + 1) → R) →ₗ[R] Γ(L.obj, ⊤)`
determined by $s_0, \dots, s_n \in \Gamma(X, \mathcal{L})$ is basepoint-free if and only if
$\bigsqcup_{i=0}^n X_{s_i} = \top$ ( part (c)). -/
theorem isGeneratingLinearMap_constr_iff (R : Type u) [CommRing R] [Scheme.Over X (Spec (.of R))]
    {n : ℕ} (L : InvertibleSheaf X) (s : Fin (n + 1) → Γ(L.obj, ⊤)) :
    L.IsGeneratingLinearMap R ((Pi.basisFun R (Fin (n + 1))).constr R s) ↔
      L.IsGeneratingSectionFamily s := by
  let b := Pi.basisFun R (Fin (n + 1)); let v := b.constr R s
  have hv_single (i : Fin (n + 1)) : v (Pi.single i 1) = s i := by
    rw [← Pi.basisFun_apply R (Fin (n + 1)) i, Module.Basis.constr_basis]
  rw [isGeneratingLinearMap_iff, isGeneratingSectionFamily_iff]
  refine ⟨fun htop ↦ top_unique fun x hx ↦ ?_, fun htop ↦ top_unique fun x hx ↦ ?_⟩
  · rw [← htop, Opens.mem_iSup] at hx; obtain ⟨m, hxm⟩ := hx
    have hm : v m = ∑ i : Fin (n + 1), m i • s i := by
      rw [Module.Basis.constr_apply_fintype]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.basisFun_equivFun, LinearEquiv.refl_apply]
    have hsum : ∀ A : Finset (Fin (n + 1)), L.obj.nonvanishingLocus (∑ i ∈ A, m i • s i) ≤
        ⨆ i : Fin (n + 1), L.obj.nonvanishingLocus (s i) := fun A ↦ by
      induction A using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Scheme.Modules.nonvanishingLocus_zero]; exact bot_le
      | insert a A ha ih =>
        rw [Finset.sum_insert ha]
        exact (nonvanishingLocus_add_le L _ _).trans
          (sup_le ((nonvanishingLocus_base_smul_le L (m a) (s a)).trans
            (le_iSup (fun i : Fin (n + 1) ↦ L.obj.nonvanishingLocus (s i)) a)) ih)
    exact hsum Finset.univ (hm ▸ hxm)
  · rw [← htop, Opens.mem_iSup] at hx; obtain ⟨i, hxi⟩ := hx
    exact Opens.mem_iSup.mpr ⟨Pi.single i 1, (hv_single i).symm ▸ hxi⟩

/-- Conversely, any basepoint-free $R$-linear map
$v : (\mathrm{Fin}(n+1) \to R) \to_R \Gamma(X, \mathcal{L})$ evaluates on `Pi.single i 1` to a
generating section family. -/
theorem IsGeneratingLinearMap.isGeneratingSectionFamily_single {R : Type u} [CommRing R]
    [Scheme.Over X (Spec (.of R))] {n : ℕ} {L : InvertibleSheaf X}
    {v : (Fin (n + 1) → R) →ₗ[R] Γ(L.obj, ⊤)} (hv : L.IsGeneratingLinearMap R v) :
    L.IsGeneratingSectionFamily (fun i : Fin (n + 1) ↦ v (Pi.single i 1)) := by
  have hv_eq : (Pi.basisFun R (Fin (n + 1))).constr R (fun i ↦ v (Pi.single i 1)) = v :=
    (Pi.basisFun R (Fin (n + 1))).ext fun i ↦ by rw [Module.Basis.constr_basis, Pi.basisFun_apply]
  exact (isGeneratingLinearMap_constr_iff R L _).mp (hv_eq.symm ▸ hv)

/-- Any two morphisms $\varphi, \psi : \mathcal{L}_1 \to \mathcal{L}_2$ of invertible sheaves
agreeing on a generating section family $(s_i)$ are equal. -/
theorem IsGeneratingSectionFamily.hom_ext {R : Type u} [CommRing R]
    [Scheme.Over X (Spec (.of R))] {n : ℕ} {L₁ L₂ : InvertibleSheaf X}
    {s₁ : Fin (n + 1) → Γ(L₁.obj, ⊤)} (hs₁ : L₁.IsGeneratingSectionFamily s₁)
    {φ ψ : L₁ ⟶ L₂} (h : ∀ i : Fin (n + 1), φ.hom.app ⊤ (s₁ i) = ψ.hom.app ⊤ (s₁ i)) :
    φ = ψ := by
  let b := Pi.basisFun R (Fin (n + 1))
  refine ((isGeneratingLinearMap_constr_iff R L₁ s₁).mpr hs₁).hom_ext fun m ↦ ?_
  have hm : b.constr R s₁ m = ∑ i : Fin (n + 1), m i • s₁ i := by
    rw [Module.Basis.constr_apply_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.basisFun_equivFun, LinearEquiv.refl_apply]
  rw [hm, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
      Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, h i]

end InvertibleSheaf

/-- Subtype of generating `(n + 1)`-element section families of an invertible sheaf `L`. -/
def GeneratingSections {X : Scheme.{u}} (n : ℕ) (L : InvertibleSheaf X) : Type u :=
  {s : Fin (n + 1) → Γ(L.obj, ⊤) // L.IsGeneratingSectionFamily s}

/-- A bundled family $(\mathcal{L}; s_0, \dots, s_n)$ consisting of an invertible
$\mathcal{O}_X$-module $\mathcal{L}$ on an $R$-scheme $X$ and global sections
$s_0, \dots, s_n \in \Gamma(X, \mathcal{L})$ whose nonvanishing loci cover $X$
( part (c)). -/
structure GeneratingSectionFamily (R : Type u) [CommRing R] (n : ℕ) (X : Scheme.{u})
    [Scheme.Over X (Spec (.of R))] where
  /-- The underlying invertible $\mathcal{O}_X$-module $\mathcal{L}$. -/
  lineBundle : InvertibleSheaf X
  /-- The bundled generating `(n + 1)`-family of global sections of $\mathcal{L}$. -/
  generatingSections : GeneratingSections n lineBundle

namespace GeneratingSectionFamily

section FamilyOps

variable {R : Type u} [CommRing R] {n : ℕ} {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]

/-- Extract the underlying coordinate section family `Fin (n + 1) → Γ(L.obj, ⊤)`. -/
def sections (S : GeneratingSectionFamily R n X) : Fin (n + 1) → Γ(S.lineBundle.obj, ⊤) :=
  S.generatingSections.val

/-- The section family of a `GeneratingSectionFamily` covers $X$. -/
theorem isGeneratingSectionFamily (S : GeneratingSectionFamily R n X) :
    S.lineBundle.IsGeneratingSectionFamily S.sections := S.generatingSections.property

variable (R) in
/-- Constructor for `GeneratingSectionFamily` from `(L, s, hs)`. -/
def ofIsGenerating {L : InvertibleSheaf X} (s : Fin (n + 1) → Γ(L.obj, ⊤))
    (hs : L.IsGeneratingSectionFamily s) : GeneratingSectionFamily R n X := ⟨L, ⟨s, hs⟩⟩

/-- The underlying invertible sheaf of `GeneratingSectionFamily.ofIsGenerating R s hs` is `L`. -/
@[simp]
theorem ofIsGenerating_lineBundle {L : InvertibleSheaf X} (s : Fin (n + 1) → Γ(L.obj, ⊤))
    (hs : L.IsGeneratingSectionFamily s) : (ofIsGenerating R s hs).lineBundle = L := rfl

/-- The underlying section family of `GeneratingSectionFamily.ofIsGenerating R s hs` is `s`. -/
@[simp]
theorem ofIsGenerating_sections {L : InvertibleSheaf X} (s : Fin (n + 1) → Γ(L.obj, ⊤))
    (hs : L.IsGeneratingSectionFamily s) : (ofIsGenerating R s hs).sections = s := rfl

/-- Associated `GeneratingLinearPair R (Fin (n + 1) → R) X` obtained via the standard basis
`Pi.basisFun R (Fin (n + 1))`. -/
def toLinearPair (S : GeneratingSectionFamily R n X) :
    GeneratingLinearPair R (Fin (n + 1) → R) X :=
  GeneratingLinearPair.ofIsGenerating R ((Pi.basisFun R (Fin (n + 1))).constr R S.sections)
    ((InvertibleSheaf.isGeneratingLinearMap_constr_iff R S.lineBundle S.sections).mpr
      S.isGeneratingSectionFamily)

/-- Passing from a `GeneratingSectionFamily` to a `GeneratingLinearPair` preserves the
underlying invertible sheaf. -/
theorem toLinearPair_lineBundle (S : GeneratingSectionFamily R n X) :
    S.toLinearPair.lineBundle = S.lineBundle := rfl

/-- Evaluating `S.toLinearPair.linearMap` on the $i$-th standard basis vector recovers
`S.sections i`. -/
@[simp]
theorem toLinearPair_linearMap_single (S : GeneratingSectionFamily R n X) (i : Fin (n + 1)) :
    S.toLinearPair.linearMap (Pi.single i 1) = S.sections i := by
  change (Pi.basisFun R (Fin (n + 1))).constr R S.sections (Pi.single i 1) = S.sections i
  rw [← Pi.basisFun_apply R (Fin (n + 1)) i, Module.Basis.constr_basis]

/-- Inverse passage from `GeneratingLinearPair R (Fin (n + 1) → R) X` to
`GeneratingSectionFamily R n X` by evaluating on `Pi.single i 1`. -/
def ofLinearPair (P : GeneratingLinearPair R (Fin (n + 1) → R) X) :
    GeneratingSectionFamily R n X :=
  ofIsGenerating R (fun i ↦ P.linearMap (Pi.single i 1))
    P.isGeneratingLinearMap.isGeneratingSectionFamily_single

/-- Passing from a `GeneratingLinearPair` to a `GeneratingSectionFamily` preserves the
underlying invertible sheaf. -/
@[simp]
theorem ofLinearPair_lineBundle (P : GeneratingLinearPair R (Fin (n + 1) → R) X) :
    (ofLinearPair P).lineBundle = P.lineBundle := rfl

/-- The $i$-th section of `GeneratingSectionFamily.ofLinearPair P` is
`P.linearMap (Pi.single i 1)`. -/
@[simp]
theorem ofLinearPair_sections (P : GeneratingLinearPair R (Fin (n + 1) → R) X) (i : Fin (n + 1)) :
    (ofLinearPair P).sections i = P.linearMap (Pi.single i 1) := rfl

/-- Two generating section families $(\mathcal{L}_1, s_1)$ and $(\mathcal{L}_2, s_2)$ are
**equivalent** if there exists an isomorphism $\varphi : \mathcal{L}_1 \cong \mathcal{L}_2$
carrying $s_{1, i}$ to $s_{2, i}$ for every $i : \mathrm{Fin}(n + 1)$. -/
def Rel (S₁ S₂ : GeneratingSectionFamily R n X) : Prop :=
  ∃ φ : S₁.lineBundle ≅ S₂.lineBundle,
    ∀ i : Fin (n + 1), φ.hom.hom.app ⊤ (S₁.sections i) = S₂.sections i

/-- Characterization of `GeneratingSectionFamily.Rel` via an intertwining isomorphism of
invertible sheaves. -/
@[grind =]
theorem rel_iff {S₁ S₂ : GeneratingSectionFamily R n X} :
    Rel S₁ S₂ ↔ ∃ φ : S₁.lineBundle ≅ S₂.lineBundle,
      ∀ i : Fin (n + 1), φ.hom.hom.app ⊤ (S₁.sections i) = S₂.sections i := Iff.rfl

/-- Two `GeneratingSectionFamily`s are equivalent iff their associated `GeneratingLinearPair`s
are equivalent. -/
theorem rel_iff_toLinearPair_rel {S₁ S₂ : GeneratingSectionFamily R n X} :
    Rel S₁ S₂ ↔ GeneratingLinearPair.Rel S₁.toLinearPair S₂.toLinearPair := by
  let b := Pi.basisFun R (Fin (n + 1))
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨φ, hφ⟩ ↦ ?_⟩
  · let φ' : S₁.toLinearPair.lineBundle ≅ S₂.toLinearPair.lineBundle := φ
    refine ⟨φ', fun m ↦ ?_⟩
    have hm (S : GeneratingSectionFamily R n X) :
        S.toLinearPair.linearMap m = ∑ i : Fin (n + 1), m i • S.sections i := by
      change b.constr R S.sections m = _; rw [Module.Basis.constr_apply_fintype]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.basisFun_equivFun, LinearEquiv.refl_apply]
    change φ.hom.hom.app ⊤ (S₁.toLinearPair.linearMap m : Γ(S₁.lineBundle.obj, ⊤)) =
      (S₂.toLinearPair.linearMap m : Γ(S₂.lineBundle.obj, ⊤))
    rw [hm S₁, hm S₂, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
        Scheme.Modules.Hom.app_smul, hφ i,
        ← Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul]
  · let φ' : S₁.lineBundle ≅ S₂.lineBundle := φ
    refine ⟨φ', fun i ↦ ?_⟩
    have hi := hφ (Pi.single i 1)
    rwa [toLinearPair_linearMap_single, toLinearPair_linearMap_single] at hi

/-- Equivalence of `GeneratingSectionFamily`s is reflexive. -/
theorem rel_refl (S : GeneratingSectionFamily R n X) : Rel S S := ⟨Iso.refl _, fun _ ↦ rfl⟩

/-- Equivalence of `GeneratingSectionFamily`s is symmetric. -/
theorem rel_symm {S₁ S₂ : GeneratingSectionFamily R n X} (h : Rel S₁ S₂) : Rel S₂ S₁ :=
  rel_iff_toLinearPair_rel.mpr (GeneratingLinearPair.rel_symm (rel_iff_toLinearPair_rel.mp h))

/-- Equivalence of `GeneratingSectionFamily`s is transitive. -/
theorem rel_trans {S₁ S₂ S₃ : GeneratingSectionFamily R n X} (h₁₂ : Rel S₁ S₂)
    (h₂₃ : Rel S₂ S₃) : Rel S₁ S₃ :=
  rel_iff_toLinearPair_rel.mpr
    (GeneratingLinearPair.rel_trans (rel_iff_toLinearPair_rel.mp h₁₂)
      (rel_iff_toLinearPair_rel.mp h₂₃))

/-- Pulling back a `GeneratingSectionFamily` along a scheme morphism $f : X \to Y$. -/
def pullback {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of R))] (f : X ⟶ Y)
    (S : GeneratingSectionFamily R n Y) : GeneratingSectionFamily R n X :=
  ofIsGenerating (L := (InvertibleSheaf.pullback f).obj S.lineBundle) R
    (fun i ↦ InvertibleSheaf.pullbackGlobalSection f S.lineBundle (S.sections i))
    (S.isGeneratingSectionFamily.pullback f)

/-- The underlying invertible sheaf of `S.pullback f` is
`(InvertibleSheaf.pullback f).obj S.lineBundle`. -/
@[simp]
theorem pullback_lineBundle {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of R))] (f : X ⟶ Y)
    (S : GeneratingSectionFamily R n Y) :
    (S.pullback f).lineBundle = (InvertibleSheaf.pullback f).obj S.lineBundle := rfl

/-- The $i$-th section of `S.pullback f` is the pullback of `S.sections i` along `f`. -/
@[simp]
theorem pullback_sections_apply {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of R))] (f : X ⟶ Y)
    (S : GeneratingSectionFamily R n Y) (i : Fin (n + 1)) :
    (S.pullback f).sections i =
      f.pullbackSectionsLE S.lineBundle.obj ⊤ ⊤ f.preimage_top.ge (S.sections i) := rfl

end FamilyOps

/-- Equivalence of `GeneratingSectionFamily`s as a `Setoid`. -/
instance instSetoid (R : Type u) [CommRing R] (n : ℕ) (X : Scheme.{u})
    [Scheme.Over X (Spec (.of R))] : Setoid (GeneratingSectionFamily R n X) where
  r := Rel
  iseqv := ⟨rel_refl, rel_symm, rel_trans⟩

end GeneratingSectionFamily

/-- Equivalence classes of generating coordinate section families $(\mathcal{L}; s_0, \dots, s_n)$
on an $R$-scheme $X$. -/
def GeneratingSectionClass (R : Type u) [CommRing R] (n : ℕ) (X : Scheme.{u})
    [Scheme.Over X (Spec (.of R))] : Type _ :=
  Quotient (GeneratingSectionFamily.instSetoid R n X)

namespace GeneratingSectionClass

section ClassOps

variable {R : Type u} [CommRing R] {n : ℕ} {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]

/-- Quotient projection sending a `GeneratingSectionFamily` to its equivalence class. -/
def mk (S : GeneratingSectionFamily R n X) : GeneratingSectionClass R n X := Quotient.mk _ S

/-- Two `GeneratingSectionFamily`s have the same class iff they are equivalent under
`GeneratingSectionFamily.Rel`. -/
@[simp]
theorem mk_eq_mk_iff {S₁ S₂ : GeneratingSectionFamily R n X} :
    mk S₁ = mk S₂ ↔ GeneratingSectionFamily.Rel S₁ S₂ := Quotient.eq

/-- The quotient map `GeneratingSectionClass.mk` is surjective. -/
theorem mk_surjective :
    Function.Surjective (mk : GeneratingSectionFamily R n X → GeneratingSectionClass R n X) :=
  Quotient.mk_surjective

end ClassOps

end GeneratingSectionClass

/-- Canonical bijection between `GeneratingSectionFamily R n X` and
`GeneratingLinearPair R (Fin (n + 1) → R) X`. -/
def generatingSectionFamilyEquivLinearPair (R : Type u) [CommRing R] (n : ℕ) (X : Scheme.{u})
    [Scheme.Over X (Spec (.of R))] :
    GeneratingSectionFamily R n X ≃ GeneratingLinearPair R (Fin (n + 1) → R) X where
  toFun := GeneratingSectionFamily.toLinearPair
  invFun := GeneratingSectionFamily.ofLinearPair
  left_inv S := by
    cases S with | mk L gs =>
    apply congrArg (GeneratingSectionFamily.mk L); apply Subtype.ext; funext i
    exact GeneratingSectionFamily.toLinearPair_linearMap_single ⟨L, gs⟩ i
  right_inv P := by
    cases P with | mk L gm =>
    apply congrArg (GeneratingLinearPair.mk L); apply Subtype.ext
    exact (Pi.basisFun R (Fin (n + 1))).ext fun i ↦ by
      change (Pi.basisFun R (Fin (n + 1))).constr R (fun k ↦ gm.val (Pi.single k 1))
        (Pi.basisFun R (Fin (n + 1)) i) = gm.val (Pi.basisFun R (Fin (n + 1)) i)
      rw [Module.Basis.constr_basis, Pi.basisFun_apply]

/-- Forward evaluation of `generatingSectionFamilyEquivLinearPair`. -/
@[simp]
theorem generatingSectionFamilyEquivLinearPair_apply {R : Type u} [CommRing R] {n : ℕ}
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))] (S : GeneratingSectionFamily R n X) :
    generatingSectionFamilyEquivLinearPair R n X S = S.toLinearPair := rfl

/-- Inverse evaluation of `generatingSectionFamilyEquivLinearPair`. -/
@[simp]
theorem generatingSectionFamilyEquivLinearPair_symm_apply {R : Type u} [CommRing R] {n : ℕ}
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    (P : GeneratingLinearPair R (Fin (n + 1) → R) X) :
    (generatingSectionFamilyEquivLinearPair R n X).symm P =
      GeneratingSectionFamily.ofLinearPair P := rfl

/-- Canonical equivalence between `GeneratingSectionClass R n X` and
`GeneratingLinearClass R (Fin (n + 1) → R) X` (
part (c)). -/
def generatingSectionClassEquivLinearClass (R : Type u) [CommRing R] (n : ℕ) (X : Scheme.{u})
    [Scheme.Over X (Spec (.of R))] :
    GeneratingSectionClass R n X ≃ GeneratingLinearClass R (Fin (n + 1) → R) X where
  toFun := Quotient.lift (fun S ↦ GeneratingLinearClass.mk S.toLinearPair)
    fun _ _ h ↦ GeneratingLinearClass.mk_eq_mk_iff.mpr
      (GeneratingSectionFamily.rel_iff_toLinearPair_rel.mp h)
  invFun := Quotient.lift
    (fun P ↦ GeneratingSectionClass.mk (GeneratingSectionFamily.ofLinearPair P))
    fun P₁ P₂ h ↦ GeneratingSectionClass.mk_eq_mk_iff.mpr <| by
      rw [GeneratingSectionFamily.rel_iff_toLinearPair_rel,
        show (GeneratingSectionFamily.ofLinearPair P₁).toLinearPair = P₁ from
          (generatingSectionFamilyEquivLinearPair R n X).apply_symm_apply P₁,
        show (GeneratingSectionFamily.ofLinearPair P₂).toLinearPair = P₂ from
          (generatingSectionFamilyEquivLinearPair R n X).apply_symm_apply P₂]
      exact h
  left_inv := Quotient.ind fun S ↦ congrArg GeneratingSectionClass.mk
    ((generatingSectionFamilyEquivLinearPair R n X).symm_apply_apply S)
  right_inv := Quotient.ind fun P ↦ congrArg GeneratingLinearClass.mk
    ((generatingSectionFamilyEquivLinearPair R n X).apply_symm_apply P)

/-- Forward evaluation of `generatingSectionClassEquivLinearClass` on a quotient class. -/
@[simp]
theorem generatingSectionClassEquivLinearClass_mk {R : Type u} [CommRing R] {n : ℕ}
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))] (S : GeneratingSectionFamily R n X) :
    generatingSectionClassEquivLinearClass R n X (GeneratingSectionClass.mk S) =
      GeneratingLinearClass.mk S.toLinearPair := rfl

/-- Inverse evaluation of `generatingSectionClassEquivLinearClass` on a quotient class. -/
@[simp]
theorem generatingSectionClassEquivLinearClass_symm_mk {R : Type u} [CommRing R] {n : ℕ}
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    (P : GeneratingLinearPair R (Fin (n + 1) → R) X) :
    (generatingSectionClassEquivLinearClass R n X).symm (GeneratingLinearClass.mk P) =
      GeneratingSectionClass.mk (GeneratingSectionFamily.ofLinearPair P) := rfl

/-- `[Nontrivial]` witness on $\mathrm{Spec}\,\mathbb{Z}$: the classes of $(\mathcal{O}; 1, 0)$
and $(\mathcal{O}; 0, 1)$ in `GeneratingSectionClass ℤ 1 (Spec (.of ℤ))` are distinct. -/
theorem nontrivial_generatingSectionClass_specInt :
    let A := Spec (.of ℤ)
    let _ : Scheme.Over A A := ⟨𝟙 _⟩
    Nontrivial (GeneratingSectionClass ℤ 1 A) := by
  intro A _
  let O : InvertibleSheaf A := ⟨(SheafOfModules.unit A.ringCatSheaf : A.Modules), inferInstance⟩
  let one : Γ(O.obj, ⊤) := (1 : Γ(A, ⊤))
  let zero : Γ(O.obj, ⊤) := 0
  have h1 : O.IsGeneratingSectionFamily ![one, zero] := by
    rw [InvertibleSheaf.isGeneratingSectionFamily_iff, eq_top_iff]
    refine le_iSup_of_le (0 : Fin 2) ?_
    rw [Matrix.cons_val_zero, Scheme.Modules.nonvanishingLocus_unit, A.basicOpen_one]
  have h2 : O.IsGeneratingSectionFamily ![zero, one] := by
    rw [InvertibleSheaf.isGeneratingSectionFamily_iff, eq_top_iff]
    refine le_iSup_of_le (1 : Fin 2) ?_
    rw [Matrix.cons_val_one, Matrix.cons_val_zero, Scheme.Modules.nonvanishingLocus_unit,
      A.basicOpen_one]
  refine ⟨GeneratingSectionClass.mk (GeneratingSectionFamily.ofIsGenerating ℤ ![one, zero] h1),
    GeneratingSectionClass.mk (GeneratingSectionFamily.ofIsGenerating ℤ ![zero, one] h2), ?_⟩
  intro heq
  obtain ⟨φ, hφ⟩ := GeneratingSectionFamily.rel_iff.mp (GeneratingSectionClass.mk_eq_mk_iff.mp heq)
  have h0 : φ.hom.hom.app ⊤ one = zero := hφ 0
  have hloc : O.obj.nonvanishingLocus (φ.hom.hom.app ⊤ one) = O.obj.nonvanishingLocus one :=
    Scheme.Modules.nonvanishingLocus_hom_app
      { hom := φ.hom.hom
        inv := φ.inv.hom
        hom_inv_id := congrArg (fun α : O ⟶ O ↦ α.hom) φ.hom_inv_id
        inv_hom_id := congrArg (fun α : O ⟶ O ↦ α.hom) φ.inv_hom_id } one
  rw [h0, Scheme.Modules.nonvanishingLocus_zero, Scheme.Modules.nonvanishingLocus_unit,
    A.basicOpen_one] at hloc
  obtain ⟨x⟩ := (inferInstance : Nonempty A)
  have hx : x ∈ (⊤ : A.Opens) := Opens.mem_top x
  rw [← hloc] at hx
  exact hx

/-- `[Nontrivial]` witness on $\mathrm{Spec}\,\mathbb{Z}$: `GeneratingLinearClass ℤ (Fin 2 → ℤ)`
on $\mathrm{Spec}\,\mathbb{Z}$ is nontrivial. -/
theorem nontrivial_generatingLinearClass_specInt :
    let A := Spec (.of ℤ)
    let _ : Scheme.Over A A := ⟨𝟙 _⟩
    Nontrivial (GeneratingLinearClass ℤ (Fin 2 → ℤ) A) := by
  intro A _
  have _ : Nontrivial (GeneratingSectionClass ℤ 1 A) := nontrivial_generatingSectionClass_specInt
  exact (generatingSectionClassEquivLinearClass ℤ 1 A).injective.nontrivial

end GeneratingSectionFamily

end TauCeti.AlgebraicGeometry

end
