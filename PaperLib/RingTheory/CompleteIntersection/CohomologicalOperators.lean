module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RegularLocalRing.Defs

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import PaperLib.RingTheory.RegularLocalRing.Syzygy
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.Algebra.Homology.Ext.Equivalence
import TauCeti.Algebra.Homology.Ext.Projective.Resolution
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Eisenbud Cohomological Operators and Complete Intersection Self-`Ext` Vanishing

This module constructs Eisenbud's degree-2 cohomological operator for a single nonzerodivisor
`f ∈ A` and deduces the Avramov–Buchweitz self-`Ext` vanishing theorem for quotients of a regular
local ring by a regular sequence under standard Lean axioms:

1. **Eisenbud's degree-2 cohomological operator (`PaperLib.eisenbudOperator`)**: for a commutative
   ring `A`, a nonzerodivisor `f ∈ A`, the quotient `B = A / (f)`, and any `B`-module `M`, a
   projective resolution `P` of `M` over `A` induces a class `η ∈ Ext^2_B(M, M)` such that:
   * precomposition with `η` is injective on `Ext^j_B(M, N)` whenever `j ≥ 2` and
     `Ext^{j+1}_A(M, N) = 0` (`PaperLib.eisenbudOperator_comp_injective`);
   * `η` is compatible with restriction of scalars along quotient squares `A → A'`,
     `A / (f) → A' / (φ f)` (`PaperLib.eisenbudOperator_mapExactFunctor_restrictScalars`).
2. **Regular-sequence induction
   (`PaperLib.projectiveDimension_ne_top_of_quotient_regularSequence`)**:
   if `S` is a regular local ring and `rs` is a regular sequence in `S`, then any
   `S / (rs)`-module `M` satisfying `Ext^{2(n+1)}(M, M) = 0` for some `n : ℕ` has finite
   projective dimension.

## Main declarations

* `PaperLib.eisenbudOperator`
* `PaperLib.eisenbudOperator_comp_injective`
* `PaperLib.eisenbudOperator_mapExactFunctor_restrictScalars`
* `PaperLib.extPow`
* `PaperLib.projectiveDimension_ne_top_of_quotient_regularSequence`

## References

* D. Eisenbud, *Homological algebra on a complete intersection, with an application to group
  representations*, *Trans. Amer. Math. Soc.* 260 (1980), 35–64.
* T. H. Gulliksen, *A change of ring theorem with applications to Poincaré series and
  intersection multiplicity*, *Math. Scand.* 34 (1974), 167–183.
* L. L. Avramov and R.-O. Buchweitz, *Support varieties and cohomology over complete
  intersections*, *Invent. Math.* 142 (2000), 285–318, Theorem 4.2.
* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, revised ed., Cambridge Studies in Advanced
  Mathematics 39, Cambridge Univ. Press, 1998.
-/

public section

universe u u' w w₁ w₂ w₃

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace PaperLib

/-! ### 1. Eisenbud's degree-2 cohomological operator for a regular element -/

section EisenbudOperator

variable {A : Type u} [CommRing A]

private lemma isSMulRegular_of_projective {f : A} (hf : IsSMulRegular A f)
    (X : Type w) [AddCommGroup X] [Module A X] [Module.Projective A X] :
    IsSMulRegular X f := by
  obtain ⟨s, hs⟩ := Module.projective_def.mp (inferInstance : Module.Projective A X)
  intro x y hxy
  dsimp only at hxy
  have h1 : f • s x = f • s y := by rw [← map_smul, ← map_smul, hxy]
  have h2 : s x = s y := by
    ext i
    have hi := congrArg (fun g : X →₀ A ↦ g i) h1
    simpa [smul_apply] using hf hi
  rw [← hs x, ← hs y, h2]

/-- The submodule `f • ⊤` of an `A`-module `X`. -/
private abbrev spanSmulTop (f : A) (X : Type w) [AddCommGroup X] [Module A X] : Submodule A X :=
  Ideal.span ({f} : Set A) • (⊤ : Submodule A X)

/-- Quotient of an `A`-module `X` by `f • ⊤`, viewed as a module over `A ⧸ Ideal.span {f}`. -/
private abbrev ModQuot (f : A) (X : Type w) [AddCommGroup X] [Module A X] : Type w :=
  X ⧸ spanSmulTop f X

private lemma mem_spanSmulTop_iff (f : A) {X : Type w} [AddCommGroup X] [Module A X] (x : X) :
    x ∈ spanSmulTop f X ↔ ∃ u : X, f • u = x := by
  rw [spanSmulTop, Submodule.ideal_span_singleton_smul]
  exact ⟨fun ⟨u, _, h⟩ ↦ ⟨u, h⟩, fun ⟨u, h⟩ ↦ ⟨u, trivial, h⟩⟩

private lemma modQuot_mk_eq_zero_iff (f : A) {X : Type w} [AddCommGroup X] [Module A X] (x : X) :
    (Submodule.Quotient.mk x : ModQuot f X) = 0 ↔ ∃ u : X, f • u = x := by
  rw [Submodule.Quotient.mk_eq_zero, mem_spanSmulTop_iff]

private instance instSMulModQuot (f : A) (X : Type w) [AddCommGroup X] [Module A X] :
    SMul (A ⧸ Ideal.span {f}) (ModQuot f X) where
  smul b z := Quotient.liftOn' b (fun a ↦ a • z) fun a₁ a₂ h ↦ by
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (spanSmulTop f X) z
    change (Submodule.Quotient.mk (a₁ • u) : ModQuot f X) = Submodule.Quotient.mk (a₂ • u)
    rw [Submodule.Quotient.eq, ← sub_smul, mem_spanSmulTop_iff]
    have hmem : a₁ - a₂ ∈ Ideal.span ({f} : Set A) := by
      have h1 : -a₁ + a₂ ∈ Ideal.span ({f} : Set A) := QuotientAddGroup.leftRel_apply.mp h
      simpa [sub_eq_add_neg, add_comm] using neg_mem h1
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨c • u, by rw [← mul_smul, ← hc]⟩

private lemma modQuot_smul_mk (f : A) {X : Type w} [AddCommGroup X] [Module A X] (a : A) (x : X) :
    (Ideal.Quotient.mk (Ideal.span {f}) a : A ⧸ Ideal.span {f}) •
      (Submodule.Quotient.mk x : ModQuot f X) = Submodule.Quotient.mk (a • x) := rfl

private instance instModuleModQuot (f : A) (X : Type w) [AddCommGroup X] [Module A X] :
    Module (A ⧸ Ideal.span {f}) (ModQuot f X) where
  one_smul z := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (spanSmulTop f X) z
    change Submodule.Quotient.mk ((1 : A) • x) = Submodule.Quotient.mk x
    rw [one_smul]
  mul_smul b₁ b₂ z := by
    obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective b₁
    obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective b₂
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (spanSmulTop f X) z
    change Submodule.Quotient.mk ((a₁ * a₂) • x) = Submodule.Quotient.mk (a₁ • (a₂ • x))
    rw [mul_smul]
  smul_zero b := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    change Submodule.Quotient.mk (a • (0 : X)) = 0
    rw [smul_zero, Submodule.Quotient.mk_zero]
  smul_add b z₁ z₂ := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨x₁, rfl⟩ := Submodule.mkQ_surjective (spanSmulTop f X) z₁
    obtain ⟨x₂, rfl⟩ := Submodule.mkQ_surjective (spanSmulTop f X) z₂
    change Submodule.Quotient.mk (a • (x₁ + x₂)) =
      Submodule.Quotient.mk (a • x₁) + Submodule.Quotient.mk (a • x₂)
    rw [smul_add, Submodule.Quotient.mk_add]
  add_smul b₁ b₂ z := by
    obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective b₁
    obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective b₂
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (spanSmulTop f X) z
    change Submodule.Quotient.mk ((a₁ + a₂) • x) =
      Submodule.Quotient.mk (a₁ • x) + Submodule.Quotient.mk (a₂ • x)
    rw [add_smul, Submodule.Quotient.mk_add]
  zero_smul z := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (spanSmulTop f X) z
    change Submodule.Quotient.mk ((0 : A) • x) = 0
    rw [zero_smul, Submodule.Quotient.mk_zero]

/-- Functorial map on `ModQuot f` induced by an `A`-linear map `g : X →ₗ[A] Y`. -/
private def modQuotMap (f : A) {X : Type w₁} {Y : Type w₂} [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] (g : X →ₗ[A] Y) :
    ModQuot f X →ₗ[A ⧸ Ideal.span {f}] ModQuot f Y :=
  { toFun := Submodule.mapQ (spanSmulTop f X) (spanSmulTop f Y) g fun x hx ↦ by
      obtain ⟨u, rfl⟩ := (mem_spanSmulTop_iff f x).mp hx
      rw [Submodule.mem_comap, mem_spanSmulTop_iff]
      exact ⟨g u, by rw [map_smul]⟩
    map_add' := fun x y ↦ map_add _ x y
    map_smul' := fun b x ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (spanSmulTop f X) x
      change Submodule.Quotient.mk (g (a • u)) = Submodule.Quotient.mk (a • g u)
      rw [map_smul] }

private lemma modQuotMap_comp (f : A) {X : Type w₁} {Y : Type w₂} {Z : Type w₃}
    [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] [AddCommGroup Z] [Module A Z]
    (g : Y →ₗ[A] Z) (h : X →ₗ[A] Y) :
    modQuotMap f (g.comp h) = (modQuotMap f g).comp (modQuotMap f h) :=
  LinearMap.ext fun x ↦ by
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (spanSmulTop f X) x
    rfl

private lemma modQuotMap_id (f : A) (X : Type w) [AddCommGroup X] [Module A X] :
    modQuotMap f (LinearMap.id : X →ₗ[A] X) = LinearMap.id :=
  LinearMap.ext fun x ↦ by
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (spanSmulTop f X) x
    rfl

private lemma modQuot_projective (f : A) (X : Type w) [AddCommGroup X] [Module A X]
    [Module.Projective A X] :
    Module.Projective (A ⧸ Ideal.span {f}) (ModQuot f X) := by
  obtain ⟨s, hs⟩ := Module.projective_def.mp (inferInstance : Module.Projective A X)
  let π : A →+* (A ⧸ Ideal.span {f}) := Ideal.Quotient.mk (Ideal.span {f})
  let πLin : A →ₗ[A] (ModuleCat.restrictScalars π).obj (ModuleCat.of (A ⧸ Ideal.span {f})
      (A ⧸ Ideal.span {f})) :=
    { toFun := π
      map_add' := map_add π
      map_smul' := fun a x ↦ map_mul π a x }
  let toFree : ModQuot f (X →₀ A) →ₗ[A ⧸ Ideal.span {f}] (X →₀ (A ⧸ Ideal.span {f})) :=
    { toFun := Submodule.liftQ (spanSmulTop f (X →₀ A))
        (Finsupp.mapRange.linearMap πLin) fun x hx ↦ by
          obtain ⟨u, rfl⟩ := (mem_spanSmulTop_iff f x).mp hx
          ext i
          change π (f * u i) = 0
          rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.subset_span (Set.mem_singleton f)), zero_mul]
      map_add' := fun x y ↦ map_add _ x y
      map_smul' := fun b x ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
        obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (spanSmulTop f (X →₀ A)) x
        ext i
        exact map_mul π a (u i) }
  let fromFree : (X →₀ (A ⧸ Ideal.span {f})) →ₗ[A ⧸ Ideal.span {f}] ModQuot f (X →₀ A) :=
    Finsupp.lsum (A ⧸ Ideal.span {f}) fun i ↦
      { toFun := fun b ↦ b • (Submodule.Quotient.mk (Finsupp.single i 1) : ModQuot f (X →₀ A))
        map_add' := fun b₁ b₂ ↦ add_smul b₁ b₂ _
        map_smul' := fun b₁ b₂ ↦ mul_smul b₁ b₂ _ }
  have hcomp : fromFree.comp toFree = LinearMap.id := LinearMap.ext fun x ↦ by
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (spanSmulTop f (X →₀ A)) x
    change fromFree (Finsupp.mapRange π (map_zero π) u) = Submodule.Quotient.mk u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ ih₁ ih₂ =>
      have : Finsupp.mapRange π (map_zero π) (u₁ + u₂) =
          Finsupp.mapRange π (map_zero π) u₁ + Finsupp.mapRange π (map_zero π) u₂ := by
        ext i; simp [map_add]
      rw [this, map_add, ih₁, ih₂, ← Submodule.Quotient.mk_add]
    | single i a =>
      rw [Finsupp.mapRange_single]
      dsimp only [fromFree]
      rw [Finsupp.lsum_single]
      change (π a) • (Submodule.Quotient.mk (Finsupp.single i (1 : A)) : ModQuot f (X →₀ A)) =
        Submodule.Quotient.mk (Finsupp.single i a)
      rw [modQuot_smul_mk]
      simp
  let rB := (modQuotMap f (Finsupp.linearCombination A id)).comp fromFree
  let sB := toFree.comp (modQuotMap f s)
  have hsr : rB.comp sB = LinearMap.id := LinearMap.ext fun z ↦ by
    change modQuotMap f (Finsupp.linearCombination A id)
      ((fromFree.comp toFree) (modQuotMap f s z)) = z
    rw [hcomp, LinearMap.id_apply]
    have hcomp2 := LinearMap.congr_fun (modQuotMap_comp f (Finsupp.linearCombination A id) s).symm z
    rw [LinearMap.comp_apply] at hcomp2
    rw [hcomp2, show (Finsupp.linearCombination A id).comp s = LinearMap.id from LinearMap.ext hs,
      modQuotMap_id, LinearMap.id_apply]
  exact Module.Projective.of_split sB rB hsr

/-- Descent of an `A`-linear map `g : X →ₗ[A] N` (where `N` is an `A ⧸ Ideal.span {f}`-module)
to an `A ⧸ Ideal.span {f}`-linear map `ModQuot f X →ₗ[A ⧸ Ideal.span {f}] N`. -/
private noncomputable def modQuotLift (f : A) {X : Type w} [AddCommGroup X] [Module A X]
    {N : Type w} [AddCommGroup N] [Module (A ⧸ Ideal.span {f}) N]
    (g : X →ₗ[A] (ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {f}))).obj
      (ModuleCat.of (A ⧸ Ideal.span {f}) N)) :
    ModQuot f X →ₗ[A ⧸ Ideal.span {f}] N :=
  { toFun := Submodule.liftQ (spanSmulTop f X) g fun x hx ↦ by
      obtain ⟨u, rfl⟩ := (mem_spanSmulTop_iff f x).mp hx
      rw [LinearMap.mem_ker, map_smul]
      change (Ideal.Quotient.mk (Ideal.span {f}) f) • (g u : N) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f)),
        zero_smul]
    map_add' := fun x y ↦ map_add _ x y
    map_smul' := fun b x ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (spanSmulTop f X) x
      change g (a • u) = (Ideal.Quotient.mk (Ideal.span {f}) a) • (g u : N)
      rw [map_smul]
      rfl }

section ResolutionData

variable [Small.{w} A]

private abbrev resObj (f : A) {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M))
    (i : ℕ) : ModuleCat.{w} (A ⧸ Ideal.span {f}) :=
  ModuleCat.of (A ⧸ Ideal.span {f}) (ModQuot f (P.complex.X i))

private lemma resObj_projective (f : A) {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M))
    (i : ℕ) : Projective (resObj f P i) := by
  have : Projective (P.complex.X i) := P.projective i
  have : Module.Projective A (P.complex.X i) :=
    (IsProjective.iff_projective (R := A) (P.complex.X i : Type w)).mpr inferInstance
  have : Module.Projective (A ⧸ Ideal.span {f}) (ModQuot f (P.complex.X i)) :=
    modQuot_projective f (P.complex.X i)
  exact (IsProjective.iff_projective (R := A ⧸ Ideal.span {f}) (resObj f P i : Type w)).mp this

private def resD (f : A) {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M))
    (i : ℕ) : resObj f P (i + 1) ⟶ resObj f P i :=
  ModuleCat.ofHom (modQuotMap f (P.complex.d (i + 1) i).hom)

omit [Small.{w} A] in
private lemma resD_comp_resD (f : A) {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M))
    (i : ℕ) : resD f P (i + 1) ≫ resD f P i = 0 := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (spanSmulTop f (P.complex.X (i + 2))) x
  change Submodule.Quotient.mk ((P.complex.d (i + 2) (i + 1) ≫ P.complex.d (i + 1) i) u) = 0
  rw [P.complex.d_comp_d]
  exact Submodule.Quotient.mk_zero _

private noncomputable def resAugA (f : A) {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)) :
    P.complex.X 0 →ₗ[A]
      (ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M :=
  (P.π.f 0 : P.complex.X 0 ⟶ _).hom

omit [Small.{w} A] in
private lemma resAugA_surjective (f : A) {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)) :
    Function.Surjective (resAugA f P) :=
  (ModuleCat.epi_iff_surjective (P.π.f 0 : P.complex.X 0 ⟶ _)).mp inferInstance

omit [Small.{w} A] in
private lemma resAugA_exact (f : A) {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)) :
    Function.Exact (P.complex.d 1 0).hom (resAugA f P) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp P.exact₀

omit [Small.{w} A] in
private lemma resP_exact (f : A) {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M))
    (i : ℕ) :
    Function.Exact (P.complex.d (i + 2) (i + 1)).hom (P.complex.d (i + 1) i).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (P.exact_succ i)

private noncomputable def resAugB (f : A) {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)) :
    resObj f P 0 ⟶ M :=
  ModuleCat.ofHom (modQuotLift f (resAugA f P))

omit [Small.{w} A] in
private lemma resAugB_surjective (f : A) {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)) :
    Function.Surjective (resAugB f P).hom := fun m ↦ by
  obtain ⟨x, hx⟩ := resAugA_surjective f P m
  exact ⟨Submodule.Quotient.mk x, hx⟩

omit [Small.{w} A] in
private lemma resAugB_exact (f : A) {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)) :
    Function.Exact (resD f P 0).hom (resAugB f P).hom := fun z ↦ by
  constructor
  · intro hz
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (spanSmulTop f (P.complex.X 0)) z
    obtain ⟨y, hy⟩ := (resAugA_exact f P x).mp hz
    exact ⟨Submodule.Quotient.mk y, by
      change Submodule.Quotient.mk ((P.complex.d 1 0).hom y) = Submodule.Quotient.mk x
      rw [hy]⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (spanSmulTop f (P.complex.X 1)) w
    exact (resAugA_exact f P).apply_apply_eq_zero y

private lemma resD_exact_ge_two (f : A) (hf : IsSMulRegular A f)
    {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M))
    (i : ℕ) :
    Function.Exact (resD f P (i + 2)).hom (resD f P (i + 1)).hom := fun z ↦ by
  constructor
  · intro hz
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (spanSmulTop f (P.complex.X (i + 2))) z
    obtain ⟨u, hu⟩ := (modQuot_mk_eq_zero_iff f ((P.complex.d (i + 2) (i + 1)).hom x)).mp hz
    have hdu0 : (P.complex.d (i + 1) i).hom u = 0 := by
      have hreg : IsSMulRegular (P.complex.X i) f := by
        have : Projective (P.complex.X i) := P.projective i
        have : Module.Projective A (P.complex.X i) :=
          (IsProjective.iff_projective (R := A) (P.complex.X i : Type w)).mpr inferInstance
        exact isSMulRegular_of_projective hf (P.complex.X i)
      apply hreg
      dsimp only
      rw [smul_zero, ← map_smul, hu]
      exact (resP_exact f P i).apply_apply_eq_zero x
    obtain ⟨v, hv⟩ := (resP_exact f P i u).mp hdu0
    have hsub : (P.complex.d (i + 2) (i + 1)).hom (x - f • v) = 0 := by
      rw [map_sub, map_smul, hv, ← hu, sub_self]
    obtain ⟨w, hw⟩ := (resP_exact f P (i + 1) (x - f • v)).mp hsub
    refine ⟨Submodule.Quotient.mk w, ?_⟩
    change Submodule.Quotient.mk ((P.complex.d (i + 3) (i + 2)).hom w) = Submodule.Quotient.mk x
    rw [hw, Submodule.Quotient.eq, sub_sub_cancel_left, neg_mem_iff, mem_spanSmulTop_iff]
    exact ⟨v, rfl⟩
  · rintro ⟨w, rfl⟩
    exact congrArg (fun g : resObj f P (i + 3) ⟶ resObj f P (i + 1) ↦ g w)
      (resD_comp_resD f P (i + 1))

private abbrev resI₀ (f : A) {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)) :
    Submodule (A ⧸ Ideal.span {f}) (resObj f P 0) :=
  LinearMap.range (resD f P 0).hom

private abbrev resZ₁ (f : A) {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)) :
    Submodule (A ⧸ Ideal.span {f}) (resObj f P 1) :=
  LinearMap.ker (resD f P 0).hom

private abbrev resB₁ (f : A) {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)) :
    Submodule (A ⧸ Ideal.span {f}) (resObj f P 1) :=
  LinearMap.range (resD f P 1).hom

omit [Small.{w} A] in
private lemma resB₁_le_resZ₁ (f : A) {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)) :
    resB₁ f P ≤ resZ₁ f P := by
  rintro _ ⟨z, rfl⟩
  exact congrArg (fun g : resObj f P 2 ⟶ resObj f P 0 ↦ g z) (resD_comp_resD f P 0)

private lemma exists_unique_smul_d1 (f : A) (hf : IsSMulRegular A f)
    {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M))
    (y : P.complex.X 1)
    (hy : (Submodule.Quotient.mk y : ModQuot f (P.complex.X 1)) ∈ resZ₁ f P) :
    ∃! x : P.complex.X 0, f • x = (P.complex.d 1 0).hom y := by
  obtain ⟨x, hx⟩ := (modQuot_mk_eq_zero_iff f ((P.complex.d 1 0).hom y)).mp hy
  refine ⟨x, hx, fun x' hx' ↦ ?_⟩
  have hreg : IsSMulRegular (P.complex.X 0) f := by
    have : Projective (P.complex.X 0) := P.projective 0
    have : Module.Projective A (P.complex.X 0) :=
      (IsProjective.iff_projective (R := A) (P.complex.X 0 : Type w)).mpr inferInstance
    exact isSMulRegular_of_projective hf (P.complex.X 0)
  exact hreg (hx'.trans hx.symm)

private lemma resSnake_wellDefined (f : A) (hf : IsSMulRegular A f)
    {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M))
    (y₁ y₂ : P.complex.X 1) (x₁ x₂ : P.complex.X 0)
    (hmk : (Submodule.Quotient.mk y₁ : ModQuot f (P.complex.X 1)) = Submodule.Quotient.mk y₂)
    (hx₁ : f • x₁ = (P.complex.d 1 0).hom y₁) (hx₂ : f • x₂ = (P.complex.d 1 0).hom y₂) :
    resAugA f P x₁ = resAugA f P x₂ := by
  obtain ⟨w, hw⟩ := (mem_spanSmulTop_iff f _).mp
    ((Submodule.Quotient.eq (spanSmulTop f (P.complex.X 1))).mp hmk)
  have hreg : IsSMulRegular (P.complex.X 0) f := by
    have : Projective (P.complex.X 0) := P.projective 0
    have : Module.Projective A (P.complex.X 0) :=
      (IsProjective.iff_projective (R := A) (P.complex.X 0 : Type w)).mpr inferInstance
    exact isSMulRegular_of_projective hf (P.complex.X 0)
  have hdiff : x₁ - x₂ = (P.complex.d 1 0).hom w := by
    apply hreg
    dsimp only
    rw [smul_sub, hx₁, hx₂, ← map_sub, ← hw, map_smul]
  rw [← sub_eq_zero, ← map_sub, hdiff]
  exact (resAugA_exact f P).apply_apply_eq_zero w

private lemma exists_snake_lift (f : A) (hf : IsSMulRegular A f)
    {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M))
    (z : resZ₁ f P) :
    ∃ p : P.complex.X 1 × P.complex.X 0,
      (Submodule.Quotient.mk p.1 : ModQuot f (P.complex.X 1)) = z.val ∧
      f • p.2 = (P.complex.d 1 0).hom p.1 := by
  obtain ⟨y, hy⟩ := Submodule.mkQ_surjective (spanSmulTop f (P.complex.X 1)) z.val
  have hy' : (Submodule.Quotient.mk y : ModQuot f (P.complex.X 1)) = z.val := hy
  obtain ⟨x, hx, _⟩ := exists_unique_smul_d1 f hf P y (hy'.symm ▸ z.property)
  exact ⟨(y, x), hy', hx⟩

/-- The connecting map `π : Z₁ →ₗ[B] M` identifying `Z₁ / B₁ = H₁(C_•) ≅ M`. -/
private noncomputable def resSnake (f : A) (hf : IsSMulRegular A f)
    {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)) :
    resZ₁ f P →ₗ[A ⧸ Ideal.span {f}] M :=
  { toFun := fun z ↦ resAugA f P (exists_snake_lift f hf P z).choose.2
    map_add' := fun z₁ z₂ ↦ by
      dsimp only
      let p1 := (exists_snake_lift f hf P z₁).choose
      let p2 := (exists_snake_lift f hf P z₂).choose
      let p12 := (exists_snake_lift f hf P (z₁ + z₂)).choose
      have h1 := (exists_snake_lift f hf P z₁).choose_spec
      have h2 := (exists_snake_lift f hf P z₂).choose_spec
      have h12 := (exists_snake_lift f hf P (z₁ + z₂)).choose_spec
      have hwd := resSnake_wellDefined f hf P p12.1 (p1.1 + p2.1) p12.2 (p1.2 + p2.2)
        (by rw [Submodule.Quotient.mk_add, h1.1, h2.1, h12.1]; rfl)
        h12.2 (by rw [smul_add, h1.2, h2.2, map_add])
      exact hwd.trans (map_add (resAugA f P) p1.2 p2.2)
    map_smul' := fun b z ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      dsimp only [RingHom.id_apply]
      let p1 := (exists_snake_lift f hf P z).choose
      let p2 := (exists_snake_lift f hf P (Ideal.Quotient.mk (Ideal.span {f}) a • z)).choose
      have h1 := (exists_snake_lift f hf P z).choose_spec
      have h2 := (exists_snake_lift f hf P
        (Ideal.Quotient.mk (Ideal.span {f}) a • z)).choose_spec
      have hwd := resSnake_wellDefined f hf P p2.1 (a • p1.1) p2.2 (a • p1.2)
        (by
          rw [h2.1]
          change (Ideal.Quotient.mk (Ideal.span {f}) a) • z.val = Submodule.Quotient.mk (a • p1.1)
          rw [← h1.1, modQuot_smul_mk])
        h2.2 (by rw [smul_comm, h1.2, map_smul])
      exact hwd.trans (map_smul (resAugA f P) a p1.2) }

private lemma resSnake_apply_mk (f : A) (hf : IsSMulRegular A f)
    {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M))
    (y : P.complex.X 1) (x : P.complex.X 0)
    (hx : f • x = (P.complex.d 1 0).hom y)
    (hy : (Submodule.Quotient.mk y : ModQuot f (P.complex.X 1)) ∈ resZ₁ f P) :
    resSnake f hf P ⟨Submodule.Quotient.mk y, hy⟩ = resAugA f P x := by
  have h := (exists_snake_lift f hf P ⟨Submodule.Quotient.mk y, hy⟩).choose_spec
  exact resSnake_wellDefined f hf P _ y _ x h.1 h.2 hx

private lemma resSnake_surjective (f : A) (hf : IsSMulRegular A f)
    {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)) :
    Function.Surjective (resSnake f hf P) := fun m ↦ by
  obtain ⟨x, hx⟩ := resAugA_surjective f P m
  have hfx : resAugA f P (f • x) = 0 := by
    rw [map_smul]
    change (Ideal.Quotient.mk (Ideal.span {f}) f) • (resAugA f P x : M) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f)), zero_smul]
  obtain ⟨y, hy⟩ := (resAugA_exact f P (f • x)).mp hfx
  have hyZ : (Submodule.Quotient.mk y : ModQuot f (P.complex.X 1)) ∈ resZ₁ f P := by
    change Submodule.Quotient.mk ((P.complex.d 1 0).hom y) = 0
    rw [modQuot_mk_eq_zero_iff]
    exact ⟨x, hy.symm⟩
  exact ⟨⟨Submodule.Quotient.mk y, hyZ⟩, by rw [resSnake_apply_mk f hf P y x hy.symm hyZ, hx]⟩

private def resB₁Incl (f : A) {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)) :
    resB₁ f P →ₗ[A ⧸ Ideal.span {f}] resZ₁ f P :=
  Submodule.inclusion (resB₁_le_resZ₁ f P)

private lemma resB₁_exact (f : A) (hf : IsSMulRegular A f)
    {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)) :
    Function.Exact (resB₁Incl f P) (resSnake f hf P) := fun ⟨z, hz⟩ ↦ by
  constructor
  · intro h0
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (spanSmulTop f (P.complex.X 1)) z
    obtain ⟨x, hx⟩ := (modQuot_mk_eq_zero_iff f ((P.complex.d 1 0).hom y)).mp hz
    have hεx : resAugA f P x = 0 := by
      rw [← resSnake_apply_mk f hf P y x hx hz]
      exact h0
    obtain ⟨v, hv⟩ := (resAugA_exact f P x).mp hεx
    have hsub : (P.complex.d 1 0).hom (y - f • v) = 0 := by
      rw [map_sub, map_smul, hv, ← hx, sub_self]
    obtain ⟨w, hw⟩ := (resP_exact f P 0 (y - f • v)).mp hsub
    have hmem : (Submodule.Quotient.mk y : ModQuot f (P.complex.X 1)) ∈ resB₁ f P := by
      refine ⟨Submodule.Quotient.mk w, ?_⟩
      change Submodule.Quotient.mk ((P.complex.d 2 1).hom w) = Submodule.Quotient.mk y
      rw [hw, Submodule.Quotient.eq, sub_sub_cancel_left, neg_mem_iff, mem_spanSmulTop_iff]
      exact ⟨v, rfl⟩
    exact ⟨⟨Submodule.Quotient.mk y, hmem⟩, rfl⟩
  · rintro ⟨⟨_, ⟨w, rfl⟩⟩, hEq⟩
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (spanSmulTop f (P.complex.X 2)) w
    have hEq' : (⟨z, hz⟩ : resZ₁ f P) =
        ⟨Submodule.Quotient.mk ((P.complex.d 2 1).hom u),
          resB₁_le_resZ₁ f P ⟨Submodule.Quotient.mk u, rfl⟩⟩ := hEq.symm
    rw [hEq', resSnake_apply_mk f hf P ((P.complex.d 2 1).hom u) 0
      (by rw [smul_zero]; exact ((resP_exact f P 0).apply_apply_eq_zero u).symm)]
    exact map_zero _

/-- Short exact sequence `0 → B₁ → Z₁ → M → 0` over `A / (f)`. -/
private noncomputable def ses₁ (f : A) (hf : IsSMulRegular A f)
    {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)) :
    ShortComplex (ModuleCat.{w} (A ⧸ Ideal.span {f})) :=
  ShortComplex.mk
    (ModuleCat.ofHom (resB₁Incl f P))
    (ModuleCat.ofHom (resSnake f hf P))
    (ModuleCat.hom_ext (LinearMap.ext fun x ↦ (resB₁_exact f hf P).apply_apply_eq_zero x))

private lemma ses₁_shortExact (f : A) (hf : IsSMulRegular A f)
    {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)) :
    (ses₁ f hf P).ShortExact :=
  { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
      (resB₁_exact f hf P)
    mono_f := (ModuleCat.mono_iff_injective _).mpr
      (Submodule.inclusion_injective (resB₁_le_resZ₁ f P))
    epi_g := (ModuleCat.epi_iff_surjective _).mpr (resSnake_surjective f hf P) }

/-- Short exact sequence `0 → Z₁ → C₁ → I₀ → 0` over `A / (f)`. -/
private abbrev ses₂ (f : A) {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)) :
    ShortComplex (ModuleCat.{w} (A ⧸ Ideal.span {f})) :=
  ShortComplex.mk
    (ModuleCat.ofHom (resZ₁ f P).subtype)
    (ModuleCat.ofHom ((resD f P 0).hom.rangeRestrict))
    (ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext x.property))

omit [Small.{w} A] in
private lemma ses₂_shortExact (f : A) {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)) :
    (ses₂ f P).ShortExact :=
  { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr fun x ↦
      ⟨fun hx ↦ ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ by
        rw [← hy]; exact Subtype.ext y.property⟩
    mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
    epi_g := (ModuleCat.epi_iff_surjective _).mpr fun ⟨_, ⟨x, hx⟩⟩ ↦ ⟨x, Subtype.ext hx⟩ }

/-- Short exact sequence `0 → I₀ → C₀ → M → 0` over `A / (f)`. -/
private noncomputable abbrev ses₃ (f : A) {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)) :
    ShortComplex (ModuleCat.{w} (A ⧸ Ideal.span {f})) :=
  ShortComplex.mk
    (ModuleCat.ofHom (resI₀ f P).subtype)
    (resAugB f P)
    (ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
      rcases x with ⟨_, ⟨z, rfl⟩⟩
      exact (resAugB_exact f P).apply_apply_eq_zero z))

omit [Small.{w} A] in
private lemma ses₃_shortExact (f : A) {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)) :
    (ses₃ f P).ShortExact :=
  { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr fun x ↦
      ⟨fun hx ↦ ⟨⟨x, (resAugB_exact f P x).mp hx⟩, rfl⟩, fun ⟨⟨_, ⟨z, rfl⟩⟩, hy⟩ ↦ by
        rw [← hy]; exact (resAugB_exact f P).apply_apply_eq_zero z⟩
    mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
    epi_g := (ModuleCat.epi_iff_surjective _).mpr (resAugB_surjective f P) }

private noncomputable abbrev resB₁Complex (f : A) {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)) :
    ChainComplex (ModuleCat.{w} (A ⧸ Ideal.span {f})) ℕ :=
  ChainComplex.of (fun k ↦ resObj f P (k + 2)) (fun k ↦ resD f P (k + 2))
    (fun k ↦ resD_comp_resD f P (k + 2))

omit [Small.{w} A] in
private lemma resB₁Complex_d (f : A) {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)) (k : ℕ) :
    (resB₁Complex f P).d (k + 1) k = resD f P (k + 2) :=
  ChainComplex.of_d (fun j ↦ resObj f P (j + 2)) (fun j ↦ resD f P (j + 2)) k

/-- Projective resolution `... → C₄ → C₃ → C₂ → B₁ → 0` of `B₁` over `A / (f)`. -/
private noncomputable def resB₁ProjectiveResolution (f : A) (hf : IsSMulRegular A f)
    {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)) :
    ProjectiveResolution (ModuleCat.of (A ⧸ Ideal.span {f}) (resB₁ f P)) := by
  let C := resB₁Complex f P
  let π₀ : C.X 0 ⟶ ModuleCat.of (A ⧸ Ideal.span {f}) (resB₁ f P) :=
    ModuleCat.ofHom (resD f P 1).hom.rangeRestrict
  have hπ₀_zero : C.d 1 0 ≫ π₀ = 0 := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun z ↦ Subtype.ext ?_
    exact congrArg (fun g : resObj f P 3 ⟶ resObj f P 1 ↦ g z) (resD_comp_resD f P 1)
  have hπ₀_surj : Function.Surjective π₀.hom := fun ⟨_, ⟨x, hx⟩⟩ ↦ ⟨x, Subtype.ext hx⟩
  have hπ₀_exact : LinearMap.range (C.d 1 0).hom = LinearMap.ker π₀.hom := by
    have h := (LinearMap.exact_iff.mp (resD_exact_ge_two f hf P 0)).symm
    ext x
    change x ∈ LinearMap.range (resD f P 2).hom ↔ Subtype.mk ((resD f P 1).hom x) _ = 0
    rw [Subtype.ext_iff]
    exact SetLike.ext_iff.mp h x
  let πC : C ⟶ (ChainComplex.single₀ (ModuleCat.{w} (A ⧸ Ideal.span {f}))).obj
      (ModuleCat.of (A ⧸ Ideal.span {f}) (resB₁ f P)) :=
    (ChainComplex.toSingle₀Equiv C (ModuleCat.of (A ⧸ Ideal.span {f}) (resB₁ f P))).symm
      ⟨π₀, hπ₀_zero⟩
  have hπC0 : πC.f 0 = π₀ := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
  exact
    { complex := C
      π := πC
      projective := fun k ↦ resObj_projective f P (k + 2)
      quasiIso := by
        constructor
        intro m
        induction m with
        | zero =>
          rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
          refine ⟨?_, ?_⟩
          · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
            change LinearMap.range (C.d 1 0).hom = LinearMap.ker (πC.f 0).hom
            rw [hπC0]
            exact hπ₀_exact
          · rw [ModuleCat.epi_iff_surjective]
            change Function.Surjective (πC.f 0).hom
            rw [hπC0]
            exact hπ₀_surj
        | succ m _ =>
          rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
            HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m (by simp) (by simp),
            ShortComplex.moduleCat_exact_iff_range_eq_ker]
          change LinearMap.range ((resB₁Complex f P).d (m + 2) (m + 1)).hom =
            LinearMap.ker ((resB₁Complex f P).d (m + 1) m).hom
          rw [resB₁Complex_d f P (m + 1), resB₁Complex_d f P m]
          exact (LinearMap.exact_iff.mp (resD_exact_ge_two f hf P (m + 1))).symm }

private lemma subsingleton_ext_resB₁_of_subsingleton_ext_A (f : A) (hf : IsSMulRegular A f)
    {M : ModuleCat.{w} (A ⧸ Ideal.span {f})}
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M))
    (N : ModuleCat.{w} (A ⧸ Ideal.span {f})) (m : ℕ)
    (hA : Subsingleton (Ext.{w}
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj N) (m + 3))) :
    Subsingleton (Ext.{w} (ModuleCat.of (A ⧸ Ideal.span {f}) (resB₁ f P)) N (m + 1)) := by
  let PB := resB₁ProjectiveResolution f hf P
  rw [PB.subsingleton_ext_succ_iff m]
  have hP := (P.subsingleton_ext_succ_iff (m + 2)).mp hA
  intro g hg
  let g' : resObj f P (m + 3) ⟶ N := g
  have hg' : resD f P (m + 3) ≫ g' = 0 := by
    have hd : PB.complex.d (m + 2) (m + 1) = resD f P (m + 3) := resB₁Complex_d f P (m + 1)
    rw [← hd]
    exact hg
  let NA : ModuleCat.{w} A :=
    (ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj N
  let gA_lin : P.complex.X (m + 3) →ₗ[A] NA :=
    { toFun := fun u ↦ g' (Submodule.Quotient.mk u)
      map_add' := fun u₁ u₂ ↦ by
        change g' (Submodule.Quotient.mk (u₁ + u₂)) =
          g' (Submodule.Quotient.mk u₁) + g' (Submodule.Quotient.mk u₂)
        rw [Submodule.Quotient.mk_add, map_add]
      map_smul' := fun a u ↦ by
        change g' (Submodule.Quotient.mk (a • u)) =
          (Ideal.Quotient.mk (Ideal.span {f}) a) • g' (Submodule.Quotient.mk u)
        rw [← modQuot_smul_mk, map_smul] }
  let gA : P.complex.X (m + 3) ⟶ NA := ModuleCat.ofHom (X := P.complex.X (m + 3)) (Y := NA) gA_lin
  have hgA : P.complex.d (m + 4) (m + 3) ≫ gA = 0 := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun u ↦ ?_
    exact congrArg (fun h : resObj f P (m + 4) ⟶ N ↦ h (Submodule.Quotient.mk u)) hg'
  obtain ⟨hA', hhA'⟩ := hP gA hgA
  let hB : resObj f P (m + 2) ⟶ N := ModuleCat.ofHom (modQuotLift f hA'.hom)
  refine ⟨hB, ?_⟩
  have hd : PB.complex.d (m + 1) m = resD f P (m + 2) := resB₁Complex_d f P m
  change PB.complex.d (m + 1) m ≫ hB = g'
  rw [hd]
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (spanSmulTop f (P.complex.X (m + 3))) z
  exact congrArg (fun k : P.complex.X (m + 3) ⟶ NA ↦ k u) hhA'

/-- **Eisenbud's degree-2 cohomological operator** `η ∈ Ext^2_{A/(f)}(M, M)` associated to a
nonzerodivisor `f ∈ A`, a module `M` over `A / (f)`, and a projective resolution `P` of `M`
over `A`. -/
noncomputable def eisenbudOperator (f : A) (hf : IsSMulRegular A f)
    (M : ModuleCat.{w} (A ⧸ Ideal.span {f}))
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)) :
    Ext.{w} M M 2 :=
  ((ses₃_shortExact f P).extClass.comp (ses₂_shortExact f P).extClass (by omega : 1 + 1 = 2)).comp
    (Ext.mk₀ (ModuleCat.ofHom (resSnake f hf P))) (add_zero 2)

/-- If `j ≥ 2` and `Ext^{j+1}_A(M, N) = 0`, then precomposition with `eisenbudOperator` is
injective on `Ext^j_{A/(f)}(M, N)`. -/
theorem eisenbudOperator_comp_injective (f : A) (hf : IsSMulRegular A f)
    (M : ModuleCat.{w} (A ⧸ Ideal.span {f}))
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M))
    (N : ModuleCat.{w} (A ⧸ Ideal.span {f})) (j : ℕ) (hj : 2 ≤ j)
    (hA : Subsingleton (Ext.{w}
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj M)
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj N) (j + 1))) :
    Function.Injective (fun x : Ext.{w} M N j ↦
      (eisenbudOperator f hf M P).comp x (add_comm 2 j)) := by
  intro x y hxy
  rw [← sub_eq_zero]
  set z := x - y
  have h0 : (eisenbudOperator f hf M P).comp z (add_comm 2 j) = 0 := by
    change (eisenbudOperator f hf M P).precomp N (add_comm 2 j) (x - y) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hxy
  let πZ : (ses₂ f P).X₁ ⟶ M := ModuleCat.ofHom (resSnake f hf P)
  have h1 : (ses₃_shortExact f P).extClass.comp
      ((ses₂_shortExact f P).extClass.comp ((Ext.mk₀ πZ).comp z (zero_add j)) (add_comm 1 j))
      (by omega : 1 + (j + 1) = j + 2) = 0 := by
    rw [← Ext.comp_assoc (ses₃_shortExact f P).extClass (ses₂_shortExact f P).extClass
        ((Ext.mk₀ πZ).comp z (zero_add j)) (by omega : 1 + 1 = 2) (add_comm 1 j) (by omega),
      ← Ext.comp_assoc_of_second_deg_zero _ (Ext.mk₀ πZ) z (add_comm 2 j)]
    exact h0
  have hproj0 : Projective (ses₃ f P).X₂ := resObj_projective f P 0
  have hproj1 : Projective (ses₂ f P).X₂ := resObj_projective f P 1
  obtain ⟨w₃, hw₃⟩ := Ext.contravariant_sequence_exact₁ (ses₃_shortExact f P) N _
    (by omega : 1 + (j + 1) = j + 2) h1
  have hsub3 : Subsingleton (Ext.{w} (ses₃ f P).X₂ N (j + 1)) :=
    Ext.subsingleton_of_projective _ N j
  have hw₃0 : w₃ = 0 := Subsingleton.elim _ _
  rw [hw₃0, Ext.comp_zero] at hw₃
  obtain ⟨w₂, hw₂⟩ := Ext.contravariant_sequence_exact₁ (ses₂_shortExact f P) N _
    (add_comm 1 j) hw₃.symm
  have hw₂0 : w₂ = 0 := by
    have : Subsingleton (Ext.{w} (ses₂ f P).X₂ N j) := by
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      exact Ext.subsingleton_of_projective _ N m
    exact Subsingleton.elim _ _
  rw [hw₂0, Ext.comp_zero] at hw₂
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  obtain ⟨w₁, hw₁⟩ := Ext.contravariant_sequence_exact₃ (ses₁_shortExact f hf P) N z hw₂.symm
    (n₀ := m + 1) (by omega)
  have hsubB₁ : Subsingleton (Ext.{w} (ses₁ f hf P).X₁ N (m + 1)) :=
    subsingleton_ext_resB₁_of_subsingleton_ext_A f hf P N m hA
  have hw₁0 : w₁ = 0 := Subsingleton.elim _ _
  rw [← hw₁, hw₁0]
  exact Ext.comp_zero (ses₁_shortExact f hf P).extClass N (m + 1) (m + 2) (by omega)

end ResolutionData

end EisenbudOperator

private noncomputable def modQuotLiftChangeOfRings {A : Type u} [CommRing A] {A' : Type u'}
    [CommRing A'] (φA : A →+* A') (f : A)
    (φB : (A ⧸ Ideal.span {f}) →+* (A' ⧸ Ideal.span {φA f}))
    (hφ : ∀ a : A, φB (Ideal.Quotient.mk (Ideal.span {f}) a) =
      Ideal.Quotient.mk (Ideal.span {φA f}) (φA a))
    {X : ModuleCat.{w} A} {X' : ModuleCat.{w} A'}
    (ψ : X ⟶ (ModuleCat.restrictScalars.{w} φA).obj X') :
    ModuleCat.of (A ⧸ Ideal.span {f}) (ModQuot f X) ⟶
      (ModuleCat.restrictScalars.{w} φB).obj
        (ModuleCat.of (A' ⧸ Ideal.span {φA f}) (ModQuot (φA f) X')) :=
  let T : ModuleCat.{w} (A ⧸ Ideal.span {f}) :=
    (ModuleCat.restrictScalars.{w} φB).obj
      (ModuleCat.of (A' ⧸ Ideal.span {φA f}) (ModQuot (φA f) X'))
  let TA : ModuleCat.{w} A :=
    (ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj T
  let ψf : X → X' := fun x ↦ ψ x
  let gA : X →ₗ[A] TA :=
    { toFun := fun x ↦ (Submodule.Quotient.mk (ψf x) : ModQuot (φA f) X')
      map_add' := fun x₁ x₂ ↦ by
        have hadd : ψf (x₁ + x₂) = ψf x₁ + ψf x₂ := map_add ψ.hom x₁ x₂
        change (Submodule.Quotient.mk (ψf (x₁ + x₂)) : ModQuot (φA f) X') =
          (Submodule.Quotient.mk (ψf x₁) : ModQuot (φA f) X') +
            (Submodule.Quotient.mk (ψf x₂) : ModQuot (φA f) X')
        rw [hadd, Submodule.Quotient.mk_add]
      map_smul' := fun a x ↦ by
        have hsm : ψf (a • x) = (φA a) • ψf x := map_smul ψ.hom a x
        change (Submodule.Quotient.mk (ψf (a • x)) : ModQuot (φA f) X') =
          (φB (Ideal.Quotient.mk (Ideal.span {f}) a)) •
            (Submodule.Quotient.mk (ψf x) : ModQuot (φA f) X')
        rw [hsm, hφ a]; rfl }
  let gB : ModQuot f X →ₗ[A ⧸ Ideal.span {f}] T :=
    { toFun := Submodule.liftQ (spanSmulTop f X) gA fun x hx ↦ by
        obtain ⟨u, rfl⟩ := (mem_spanSmulTop_iff f x).mp hx
        change (Submodule.Quotient.mk (ψf (f • u)) : ModQuot (φA f) X') = 0
        rw [modQuot_mk_eq_zero_iff]
        exact ⟨ψf u, (map_smul ψ.hom f u).symm⟩
      map_add' := fun x y ↦ map_add _ x y
      map_smul' := fun b z ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (spanSmulTop f X) z
        have hsm : ψf (a • x) = (φA a) • ψf x := map_smul ψ.hom a x
        change (Submodule.Quotient.mk (ψf (a • x)) : ModQuot (φA f) X') =
          (φB (Ideal.Quotient.mk (Ideal.span {f}) a)) •
            (Submodule.Quotient.mk (ψf x) : ModQuot (φA f) X')
        rw [hsm, hφ a]; rfl }
  ModuleCat.ofHom (X := ModuleCat.of (A ⧸ Ideal.span {f}) (ModQuot f X)) (Y := T) gB

private lemma modQuotLiftChangeOfRings_mk {A : Type u} [CommRing A] {A' : Type u'}
    [CommRing A'] (φA : A →+* A') (f : A)
    (φB : (A ⧸ Ideal.span {f}) →+* (A' ⧸ Ideal.span {φA f}))
    (hφ : ∀ a : A, φB (Ideal.Quotient.mk (Ideal.span {f}) a) =
      Ideal.Quotient.mk (Ideal.span {φA f}) (φA a))
    {X : ModuleCat.{w} A} {X' : ModuleCat.{w} A'}
    (ψ : X ⟶ (ModuleCat.restrictScalars.{w} φA).obj X') (x : X) :
    (modQuotLiftChangeOfRings φA f φB hφ ψ (Submodule.Quotient.mk x) : ModQuot (φA f) X') =
      Submodule.Quotient.mk (ψ x : X') := rfl

/-- Naturality of `eisenbudOperator` under a commutative square of ring homomorphisms
`A → A'`, `A / (f) → A' / (φ f)` with `f` regular in `A` and `φ f` regular in `A'`. -/
theorem eisenbudOperator_mapExactFunctor_restrictScalars
    {A : Type u} [CommRing A] [Small.{w} A]
    {A' : Type u'} [CommRing A'] [Small.{w} A']
    (φA : A →+* A') (f : A) (hf : IsSMulRegular A f) (hf' : IsSMulRegular A' (φA f))
    (M : ModuleCat.{w} (A' ⧸ Ideal.span {φA f}))
    (φB : (A ⧸ Ideal.span {f}) →+* (A' ⧸ Ideal.span {φA f}))
    (hφ : ∀ a : A, φB (Ideal.Quotient.mk (Ideal.span {f}) a) =
      Ideal.Quotient.mk (Ideal.span {φA f}) (φA a))
    (P : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj
        ((ModuleCat.restrictScalars.{w} φB).obj M)))
    (P' : ProjectiveResolution
      ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {φA f}))).obj M)) :
    Ext.mapExactFunctor (ModuleCat.restrictScalars.{w} φB)
        (eisenbudOperator (φA f) hf' M P') =
      eisenbudOperator f hf ((ModuleCat.restrictScalars.{w} φB).obj M) P := by
  let RφB := ModuleCat.restrictScalars.{w} φB
  let RφA := ModuleCat.restrictScalars.{w} φA
  let MB := RφB.obj M
  let MA : ModuleCat.{w} A :=
    (ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {f}))).obj MB
  let MA' : ModuleCat.{w} A' :=
    (ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {φA f}))).obj M
  let eqM_lin : MA →ₗ[A] RφA.obj MA' :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun a m ↦ by
        let m' : M := m
        change (φB (Ideal.Quotient.mk (Ideal.span {f}) a)) • m' =
          (Ideal.Quotient.mk (Ideal.span {φA f}) (φA a)) • m'
        rw [hφ a] }
  let eqM : MA ⟶ RφA.obj MA' := ModuleCat.ofHom (X := MA) (Y := RφA.obj MA') eqM_lin
  let aug'A : RφA.obj (P'.complex.X 0) ⟶ RφA.obj MA' :=
    RφA.map (P'.π.f 0 : P'.complex.X 0 ⟶ MA')
  have haug'_epi : Epi aug'A :=
    (ModuleCat.epi_iff_surjective aug'A).mpr (resAugA_surjective (φA f) P')
  have hproj0 : Projective (P.complex.X 0) := P.projective 0
  let ψ₀ : P.complex.X 0 ⟶ RφA.obj (P'.complex.X 0) :=
    Projective.factorThru ((P.π.f 0 : P.complex.X 0 ⟶ MA) ≫ eqM) aug'A
  have hψ₀ : ψ₀ ≫ aug'A = (P.π.f 0 : P.complex.X 0 ⟶ MA) ≫ eqM :=
    Projective.factorThru_comp _ _
  let kerAug' : Submodule A (RφA.obj (P'.complex.X 0)) := LinearMap.ker aug'A.hom
  let d1'A : RφA.obj (P'.complex.X 1) ⟶ RφA.obj (P'.complex.X 0) :=
    RφA.map (P'.complex.d 1 0)
  let d1'ToKer_lin : RφA.obj (P'.complex.X 1) →ₗ[A] kerAug' :=
    { toFun := fun u ↦ ⟨d1'A u, (resAugA_exact (φA f) P').apply_apply_eq_zero u⟩
      map_add' := fun u₁ u₂ ↦ Subtype.ext (map_add d1'A.hom u₁ u₂)
      map_smul' := fun a u ↦ Subtype.ext (map_smul d1'A.hom a u) }
  let d1'ToKer : RφA.obj (P'.complex.X 1) ⟶ ModuleCat.of A kerAug' :=
    ModuleCat.ofHom (X := RφA.obj (P'.complex.X 1)) (Y := ModuleCat.of A kerAug') d1'ToKer_lin
  have hd1'_epi : Epi d1'ToKer := (ModuleCat.epi_iff_surjective d1'ToKer).mpr fun ⟨x, hx⟩ ↦ by
    let x' : P'.complex.X 0 := x
    have hx' : resAugA (φA f) P' x' = 0 := hx
    obtain ⟨u, hu⟩ := (resAugA_exact (φA f) P' x').mp hx'
    exact ⟨u, Subtype.ext hu⟩
  let d1ToKer_lin : P.complex.X 1 →ₗ[A] kerAug' :=
    { toFun := fun u ↦ ⟨ψ₀ ((P.complex.d 1 0).hom u), by
        change aug'A (ψ₀ ((P.complex.d 1 0).hom u)) = 0
        have h := congrArg (fun g : P.complex.X 0 ⟶ RφA.obj MA' ↦
          g ((P.complex.d 1 0).hom u)) hψ₀
        change aug'A (ψ₀ ((P.complex.d 1 0).hom u)) =
          eqM (resAugA f P ((P.complex.d 1 0).hom u)) at h
        rw [h, (resAugA_exact f P).apply_apply_eq_zero u, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  let d1ToKer : P.complex.X 1 ⟶ ModuleCat.of A kerAug' :=
    ModuleCat.ofHom (X := P.complex.X 1) (Y := ModuleCat.of A kerAug') d1ToKer_lin
  have hproj1 : Projective (P.complex.X 1) := P.projective 1
  let ψ₁ : P.complex.X 1 ⟶ RφA.obj (P'.complex.X 1) := Projective.factorThru d1ToKer d1'ToKer
  have hψ₁ : ∀ u : P.complex.X 1,
      (P'.complex.d 1 0).hom (ψ₁ u) = (ψ₀ ((P.complex.d 1 0).hom u) : P'.complex.X 0) := fun u ↦ by
    have h := congrArg (fun g : P.complex.X 1 ⟶ ModuleCat.of A kerAug' ↦ (g u).val)
      (Projective.factorThru_comp d1ToKer d1'ToKer)
    exact h
  let psiBar0 : resObj f P 0 ⟶ RφB.obj (resObj (φA f) P' 0) :=
    modQuotLiftChangeOfRings φA f φB hφ ψ₀
  let psiBar1 : resObj f P 1 ⟶ RφB.obj (resObj (φA f) P' 1) :=
    modQuotLiftChangeOfRings φA f φB hφ ψ₁
  have hpsiBar_d1 : psiBar1 ≫ RφB.map (resD (φA f) P' 0) = resD f P 0 ≫ psiBar0 :=
    ModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (spanSmulTop f (P.complex.X 1)) z
      change (RφB.map (resD (φA f) P' 0)) (psiBar1 (Submodule.Quotient.mk y)) =
        psiBar0 (Submodule.Quotient.mk ((P.complex.d 1 0).hom y))
      change (resD (φA f) P' 0) (Submodule.Quotient.mk (ψ₁ y : P'.complex.X 1)) =
        (Submodule.Quotient.mk (ψ₀ ((P.complex.d 1 0).hom y) : P'.complex.X 0) :
          ModQuot (φA f) (P'.complex.X 0))
      exact congrArg (Submodule.Quotient.mk (p := spanSmulTop (φA f) (P'.complex.X 0))) (hψ₁ y)
  have hpsiBar_aug : psiBar0 ≫ RφB.map (resAugB (φA f) P') = resAugB f P :=
    ModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (spanSmulTop f (P.complex.X 0)) z
      have h := congrArg (fun g : P.complex.X 0 ⟶ RφA.obj MA' ↦ g x) hψ₀
      exact h
  let fI_lin : resI₀ f P →ₗ[A ⧸ Ideal.span {f}]
      RφB.obj (ModuleCat.of (A' ⧸ Ideal.span {φA f}) (resI₀ (φA f) P')) :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨psiBar0 z, by
        obtain ⟨w, rfl⟩ := hz
        exact ⟨psiBar1 w, congrArg (fun g : resObj f P 1 ⟶ _ ↦ g w) hpsiBar_d1⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add psiBar0.hom _ _)
      map_smul' := fun b _ ↦ Subtype.ext (map_smul psiBar0.hom b _) }
  let fI : ModuleCat.of (A ⧸ Ideal.span {f}) (resI₀ f P) ⟶
      RφB.obj (ModuleCat.of (A' ⧸ Ideal.span {φA f}) (resI₀ (φA f) P')) :=
    ModuleCat.ofHom (X := ModuleCat.of (A ⧸ Ideal.span {f}) (resI₀ f P))
      (Y := RφB.obj (ModuleCat.of (A' ⧸ Ideal.span {φA f}) (resI₀ (φA f) P'))) fI_lin
  let fZ_lin : resZ₁ f P →ₗ[A ⧸ Ideal.span {f}]
      RφB.obj (ModuleCat.of (A' ⧸ Ideal.span {φA f}) (resZ₁ (φA f) P')) :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨psiBar1 z, by
        change (RφB.map (resD (φA f) P' 0)) (psiBar1 z) = 0
        have h := congrArg (fun g : resObj f P 1 ⟶ _ ↦ g z) hpsiBar_d1
        change (RφB.map (resD (φA f) P' 0)) (psiBar1 z) = psiBar0 ((resD f P 0) z) at h
        rw [h, show (resD f P 0) z = 0 from hz, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add psiBar1.hom _ _)
      map_smul' := fun b _ ↦ Subtype.ext (map_smul psiBar1.hom b _) }
  let fZ : ModuleCat.of (A ⧸ Ideal.span {f}) (resZ₁ f P) ⟶
      RφB.obj (ModuleCat.of (A' ⧸ Ideal.span {φA f}) (resZ₁ (φA f) P')) :=
    ModuleCat.ofHom (X := ModuleCat.of (A ⧸ Ideal.span {f}) (resZ₁ f P))
      (Y := RφB.obj (ModuleCat.of (A' ⧸ Ideal.span {φA f}) (resZ₁ (φA f) P'))) fZ_lin
  let m₃ : ses₃ f P ⟶ (ses₃ (φA f) P').map RφB :=
    { τ₁ := fI
      τ₂ := psiBar0
      τ₃ := 𝟙 MB
      comm₁₂ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
      comm₂₃ := by
        change psiBar0 ≫ RφB.map (resAugB (φA f) P') = resAugB f P ≫ 𝟙 MB
        rw [Category.comp_id]
        exact hpsiBar_aug }
  let m₂ : ses₂ f P ⟶ (ses₂ (φA f) P').map RφB :=
    { τ₁ := fZ
      τ₂ := psiBar1
      τ₃ := fI
      comm₁₂ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
      comm₂₃ := ModuleCat.hom_ext <| LinearMap.ext fun z ↦
        Subtype.ext (congrArg (fun g : resObj f P 1 ⟶ _ ↦ g z) hpsiBar_d1) }
  have hπ_comm : fZ ≫ RφB.map (ModuleCat.ofHom (resSnake (φA f) hf' P')) =
      ModuleCat.ofHom (resSnake f hf P) :=
    ModuleCat.hom_ext <| LinearMap.ext fun ⟨z, hz⟩ ↦ by
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (spanSmulTop f (P.complex.X 1)) z
      obtain ⟨x, hx⟩ := (modQuot_mk_eq_zero_iff f ((P.complex.d 1 0).hom y)).mp hz
      let y' : P'.complex.X 1 := ψ₁ y
      let x' : P'.complex.X 0 := ψ₀ x
      have hx' : (φA f) • x' = (P'.complex.d 1 0).hom y' := by
        rw [hψ₁ y, ← hx]
        exact (map_smul ψ₀.hom f x).symm
      have hy' : (Submodule.Quotient.mk y' : ModQuot (φA f) (P'.complex.X 1)) ∈
          resZ₁ (φA f) P' :=
        (modQuot_mk_eq_zero_iff (φA f) ((P'.complex.d 1 0).hom y')).mpr ⟨x', hx'⟩
      change resSnake (φA f) hf' P' ⟨Submodule.Quotient.mk y', hy'⟩ =
        resSnake f hf P ⟨Submodule.Quotient.mk y, hz⟩
      rw [resSnake_apply_mk (φA f) hf' P' y' x' hx' hy',
        resSnake_apply_mk f hf P y x hx hz]
      exact congrArg (fun g : P.complex.X 0 ⟶ RφA.obj MA' ↦ g x) hψ₀
  have hnat₃ := ShortComplex.ShortExact.extClass_naturality
    (ses₃_shortExact f P) ((ses₃_shortExact (φA f) P').map_of_exact RφB) m₃
  have hnat₂ := ShortComplex.ShortExact.extClass_naturality
    (ses₂_shortExact f P) ((ses₂_shortExact (φA f) P').map_of_exact RφB) m₂
  dsimp only [m₃, m₂] at hnat₃ hnat₂
  rw [Ext.mk₀_id_comp] at hnat₃
  unfold eisenbudOperator
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass, ← hnat₃,
    Ext.comp_assoc_of_second_deg_zero _ (Ext.mk₀ fI) _ (by omega : 1 + 1 = 2),
    ← hnat₂,
    ← Ext.comp_assoc_of_third_deg_zero _ _ (Ext.mk₀ fZ) (by omega : 1 + 1 = 2),
    Ext.comp_assoc_of_second_deg_zero _ (Ext.mk₀ fZ) _ (add_zero 2),
    Ext.mk₀_comp_mk₀, hπ_comm]

/-! ### 2. Iterated `Ext` powers and complete intersection self-`Ext` vanishing -/

section CompleteIntersectionInduction

/-- The `r`-fold Yoneda power `η^r ∈ Ext^{2r}(M, M)` of an element `η ∈ Ext^2(M, M)`. -/
noncomputable def extPow {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C]
    {M : C} (η : Ext.{w} M M 2) : (r : ℕ) → Ext.{w} M M (2 * r)
  | 0 => Ext.mk₀ (𝟙 M)
  | r + 1 => (extPow η r).comp η (by omega)

private lemma extPow_mapExactFunctor {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasExt.{w} C] [HasExt.{w} D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {M : C} (η : Ext.{w} M M 2) (r : ℕ) :
    (extPow η r).mapExactFunctor F = extPow (η.mapExactFunctor F) r := by
  induction r with
  | zero => simp [extPow, Ext.mapExactFunctor_mk₀]
  | succ r ih => simp [extPow, Ext.mapExactFunctor_comp, ih]

private lemma extPow_comp_injective {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C]
    {M N : C} (η : Ext.{w} M M 2) (D : ℕ)
    (hinj : ∀ m : ℕ, D ≤ m →
      Function.Injective (fun x : Ext.{w} M N m ↦ η.comp x (add_comm 2 m)))
    (r : ℕ) :
    ∀ (j k : ℕ), D ≤ j → (hjk : 2 * r + j = k) →
      Function.Injective (fun x : Ext.{w} M N j ↦ (extPow η r).comp x hjk) := by
  induction r with
  | zero =>
    intro j k _ hjk x y hxy
    have hEq : j = k := by omega
    subst hEq
    simpa [extPow, Ext.mk₀_id_comp] using hxy
  | succ r ih =>
    intro j k hj hjk x y hxy
    dsimp only at hxy
    have hcomp (z : Ext.{w} M N j) :
        (extPow η (r + 1)).comp z hjk =
          (extPow η r).comp (η.comp z (add_comm 2 j)) (by omega : 2 * r + (j + 2) = k) :=
      Ext.comp_assoc (extPow η r) η z (by omega : 2 * r + 2 = 2 * (r + 1))
        (add_comm 2 j) (by omega : 2 * r + 2 + j = k)
    rw [hcomp x, hcomp y] at hxy
    exact hinj j hj (ih (j + 2) k (by omega) (by omega) hxy)

/-- Ring isomorphism `(S / I) / (f̄) ≃+* S / (I ⊔ (f))` for any ideal `I` and `f ∈ S`. -/
private noncomputable def quotientQuotientSpanEquiv {S : Type u} [CommRing S]
    (I : Ideal S) (f : S) :
    ((S ⧸ I) ⧸ Ideal.span ({Ideal.Quotient.mk I f} : Set (S ⧸ I))) ≃+*
      (S ⧸ (I ⊔ Ideal.span {f})) := by
  have hmap : Ideal.map (Ideal.Quotient.mk I) (I ⊔ Ideal.span {f}) =
      Ideal.span {Ideal.Quotient.mk I f} := by
    rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, Set.image_singleton]
  exact (Ideal.quotEquivOfEq hmap.symm).trans (DoubleQuot.quotQuotEquivQuotOfLE le_sup_left)

private lemma ofList_take_succ_eq_sup {S : Type u} [CommRing S] (rs : List S)
    {k : ℕ} (hk : k < rs.length) :
    Ideal.ofList (rs.take (k + 1)) = Ideal.ofList (rs.take k) ⊔ Ideal.span {rs[k]} := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    Ideal.ofList_append, Ideal.ofList_singleton]

private lemma ofList_eraseIdx_sup_eq {S : Type u} [CommRing S] (rs : List S)
    {k : ℕ} (hk : k < rs.length) :
    Ideal.ofList (rs.eraseIdx k) ⊔ Ideal.span {rs[k]} = Ideal.ofList rs := by
  have hperm : (rs.eraseIdx k ++ [rs[k]]).Perm rs :=
    (List.perm_append_singleton rs[k] (rs.eraseIdx k)).trans (List.getElem_cons_eraseIdx_perm hk)
  rw [← Ideal.ofList_singleton, ← Ideal.ofList_append]
  simp only [Ideal.ofList]
  congr 1
  ext x
  exact hperm.mem_iff

private lemma ofList_take_le_ofList_eraseIdx {S : Type u} [CommRing S] (rs : List S)
    {k : ℕ} (hk : k < rs.length) :
    Ideal.ofList (rs.take k) ≤ Ideal.ofList (rs.eraseIdx k) := by
  rw [Ideal.ofList, Ideal.ofList, Ideal.span_le]
  intro x hx
  apply Ideal.subset_span
  rw [Set.mem_ofPred_eq] at hx ⊢
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.length_take] at hi
  have hik : i < k := lt_of_lt_of_le hi (Nat.min_le_left _ _)
  rw [List.getElem_take]
  have hi' : i < (rs.eraseIdx k).length := by rw [List.length_eraseIdx_of_lt hk]; omega
  rw [← List.getElem_eraseIdx_of_lt (l := rs) (i := k) (j := i) hi' hik]
  exact List.getElem_mem hi'

/-- **Complete intersection self-`Ext` vanishing for quotients of a regular local ring by a
regular sequence**: if `S` is a regular local ring, `rs` is a regular sequence in `S`, and `M` is
any `S / (rs)`-module satisfying `Ext^{2(n+1)}(M, M) = 0` for some `n : ℕ`, then `M` has finite
projective dimension over `S / (rs)`. -/
theorem projectiveDimension_ne_top_of_quotient_regularSequence
    {S : Type u} [CommRing S] [IsRegularLocalRing S] [Small.{w} S]
    (rs : List S) (hrs : RingTheory.Sequence.IsRegular S rs)
    (M : ModuleCat.{w} (S ⧸ Ideal.ofList rs))
    (n : ℕ) (hExt : Subsingleton (Ext.{w} M M (2 * (n + 1)))) :
    CategoryTheory.projectiveDimension M ≠ ⊤ := by
  let R := S ⧸ Ideal.ofList rs
  let πR : S →+* R := Ideal.Quotient.mk (Ideal.ofList rs)
  have hpdS : CategoryTheory.projectiveDimension
      ((ModuleCat.restrictScalars.{w} πR).obj M) ≠ ⊤ := by
    have h0 := IsRegularLocalRing.projectiveDimension_ne_top (R := S)
      (M := ((ModuleCat.restrictScalars.{w} πR).obj M : Type w))
    rwa [CategoryTheory.projectiveDimension_eq_of_iso
      (LinearEquiv.refl S ((ModuleCat.restrictScalars.{w} πR).obj M)).toModuleIso] at h0
  obtain ⟨D₀, hD₀⟩ := (CategoryTheory.projectiveDimension_ne_top_iff _).mp hpdS
  let D : ℕ := max 2 (D₀ + 1)
  have hR_ind : ∀ k (_ : k ≤ rs.length),
      ∀ (N : ModuleCat.{w} R) (j : ℕ), D ≤ j →
        let qk : (S ⧸ Ideal.ofList (rs.take k)) →+* R :=
          Ideal.Quotient.factor (by
            rw [Ideal.ofList, Ideal.ofList]
            exact Ideal.span_mono fun x hx ↦ List.mem_of_mem_take hx)
        Subsingleton (Ext.{w}
          ((ModuleCat.restrictScalars.{w} qk).obj M)
          ((ModuleCat.restrictScalars.{w} qk).obj N) j) := by
    intro k hk
    induction k with
    | zero =>
      intro N j hj
      dsimp only
      let e₀ : S ≃+* (S ⧸ Ideal.ofList (rs.take 0)) :=
        (RingEquiv.quotientBot S).symm.trans (Ideal.quotEquivOfEq (by simp [Ideal.ofList]))
      let E₀ := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u, u, w} e₀
      have hsubS : Subsingleton (Ext.{w}
          ((ModuleCat.restrictScalars.{w} πR).obj M)
          ((ModuleCat.restrictScalars.{w} πR).obj N) j) :=
        HasProjectiveDimensionLT.subsingleton _ (D₀ + 1) j (by omega) _
      let q0 : (S ⧸ Ideal.ofList (rs.take 0)) →+* R :=
        Ideal.Quotient.factor (by
          rw [Ideal.ofList, Ideal.ofList]
          exact Ideal.span_mono fun x hx ↦ List.mem_of_mem_take hx)
      have hq0 : q0.comp e₀.toRingHom = πR := RingHom.ext fun _ ↦ rfl
      let isoM : E₀.functor.obj ((ModuleCat.restrictScalars.{w} q0).obj M) ≅
          (ModuleCat.restrictScalars.{w} πR).obj M :=
        (ModuleCat.restrictScalarsComp e₀.toRingHom q0).symm.app M ≪≫
          (ModuleCat.restrictScalarsCongr hq0).app M
      let isoN : E₀.functor.obj ((ModuleCat.restrictScalars.{w} q0).obj N) ≅
          (ModuleCat.restrictScalars.{w} πR).obj N :=
        (ModuleCat.restrictScalarsComp e₀.toRingHom q0).symm.app N ≪≫
          (ModuleCat.restrictScalarsCongr hq0).app N
      have hE₀_sub := (TauCeti.extAddEquivOfIso isoM isoN j).toEquiv.subsingleton_congr.mpr hsubS
      exact (E₀.extAddEquiv _ _ j).toEquiv.subsingleton_congr.mpr hE₀_sub
    | succ k ih =>
      have hk_lt : k < rs.length := Nat.lt_of_succ_le hk
      let f : S := rs[k]
      let Ik : Ideal S := Ideal.ofList (rs.take k)
      let Ik1 : Ideal S := Ideal.ofList (rs.take (k + 1))
      let Jk : Ideal S := Ideal.ofList (rs.eraseIdx k)
      let Rk := S ⧸ Ik
      let Rk1 := S ⧸ Ik1
      let Sk := S ⧸ Jk
      have : Small.{w} Rk := small_of_surjective Ideal.Quotient.mk_surjective
      have : Small.{w} Sk := small_of_surjective Ideal.Quotient.mk_surjective
      let fk : Rk := Ideal.Quotient.mk Ik f
      let fk' : Sk := Ideal.Quotient.mk Jk f
      have hfk_reg : IsSMulRegular Rk fk := by
        have htake : RingTheory.Sequence.IsWeaklyRegular S (rs.take k ++ [f]) := by
          have h1 : rs.take (k + 1) = rs.take k ++ [f] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some]
          rw [← h1]
          have hsplit : rs = rs.take (k + 1) ++ rs.drop (k + 1) := (List.take_append_drop _ _).symm
          have hw := hrs.toIsWeaklyRegular
          rw [hsplit] at hw
          exact (RingTheory.Sequence.isWeaklyRegular_append_iff S _ _).mp hw |>.1
        exact (RingTheory.Sequence.IsWeaklyRegular.isLeftRegular_mk_ofList htake).isSMulRegular
      have hfk'_reg : IsSMulRegular Sk fk' := by
        have hperm : rs.Perm (rs.eraseIdx k ++ [f]) :=
          (List.getElem_cons_eraseIdx_perm hk_lt).symm.trans
            (List.perm_append_singleton f (rs.eraseIdx k)).symm
        exact (RingTheory.Sequence.IsWeaklyRegular.isLeftRegular_mk_ofList
          (IsLocalRing.isRegular_of_perm hrs hperm).toIsWeaklyRegular).isSMulRegular
      let φA : Rk →+* Sk := Ideal.Quotient.factor (ofList_take_le_ofList_eraseIdx rs hk_lt)
      have hφAf : φA fk = fk' := rfl
      let Bk := Rk ⧸ Ideal.span {fk}
      let Bk' := Sk ⧸ Ideal.span {fk'}
      let φB : Bk →+* Bk' :=
        Ideal.Quotient.lift (Ideal.span {fk})
          ((Ideal.Quotient.mk (Ideal.span {fk'})).comp φA) fun a ha ↦ by
            obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
            rw [RingHom.comp_apply, map_mul, hφAf, map_mul,
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton fk')),
              zero_mul]
      have hφB : ∀ a : Rk, φB (Ideal.Quotient.mk (Ideal.span {fk}) a) =
          Ideal.Quotient.mk (Ideal.span {fk'}) (φA a) := fun _ ↦ rfl
      let eRk1 : Bk ≃+* Rk1 :=
        (quotientQuotientSpanEquiv Ik f).trans
          (Ideal.quotEquivOfEq (ofList_take_succ_eq_sup rs hk_lt).symm)
      let eR : Bk' ≃+* R :=
        (quotientQuotientSpanEquiv Jk f).trans
          (Ideal.quotEquivOfEq (ofList_eraseIdx_sup_eq rs hk_lt))
      let ER := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u, u, w} eR
      let ERk1 := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u, u, w} eRk1
      let MB' : ModuleCat.{w} Bk' := ER.functor.obj M
      have hExtMB' : Subsingleton (Ext.{w} MB' MB' (2 * (n + 1))) :=
        (ER.extAddEquiv M M (2 * (n + 1))).toEquiv.subsingleton_congr.mp hExt
      let MB : ModuleCat.{w} Bk := (ModuleCat.restrictScalars.{w} φB).obj MB'
      let P := projectiveResolution
        ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {fk}))).obj MB)
      let P' := projectiveResolution
        ((ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {fk'}))).obj MB')
      let η : Ext.{w} MB MB 2 := eisenbudOperator fk hfk_reg MB P
      let η' : Ext.{w} MB' MB' 2 := eisenbudOperator (φA fk) (hφAf.symm ▸ hfk'_reg) MB' P'
      have hη_eq : Ext.mapExactFunctor (ModuleCat.restrictScalars.{w} φB) η' = η :=
        eisenbudOperator_mapExactFunctor_restrictScalars φA fk hfk_reg (hφAf.symm ▸ hfk'_reg)
          MB' φB hφB P P'
      have hpow0 : extPow η (n + 1) = 0 := by
        rw [← hη_eq, ← extPow_mapExactFunctor]
        have h0' : extPow η' (n + 1) = 0 := Subsingleton.elim _ _
        rw [h0', Ext.mapExactFunctor_zero]
      intro N j hj
      dsimp only
      let qk1 : Rk1 →+* R :=
        Ideal.Quotient.factor (by
          dsimp only [Ik1]
          rw [Ideal.ofList, Ideal.ofList]
          exact Ideal.span_mono fun x hx ↦ List.mem_of_mem_take hx)
      let qk : Rk →+* R :=
        Ideal.Quotient.factor (by
          dsimp only [Ik]
          rw [Ideal.ofList, Ideal.ofList]
          exact Ideal.span_mono fun x hx ↦ List.mem_of_mem_take hx)
      let NB' : ModuleCat.{w} Bk' := ER.functor.obj N
      let NB : ModuleCat.{w} Bk := (ModuleCat.restrictScalars.{w} φB).obj NB'
      have hsub_MB_NB : Subsingleton (Ext.{w} MB NB j) := by
        have hinj : ∀ m : ℕ, D ≤ m →
            Function.Injective (fun x : Ext.{w} MB NB m ↦ η.comp x (add_comm 2 m)) := by
          intro m hm
          refine eisenbudOperator_comp_injective fk hfk_reg MB P NB m
            (le_trans (le_max_left 2 (D₀ + 1)) hm) ?_
          have hring : ((eR.toRingHom.comp φB).comp (Ideal.Quotient.mk (Ideal.span {fk}))) = qk :=
            RingHom.ext fun x ↦ by
              obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
              rfl
          have hsub_qk := ih (Nat.le_of_succ_le hk) N (m + 1) (by omega)
          let isoM : (ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {fk}))).obj MB ≅
              (ModuleCat.restrictScalars.{w} qk).obj M :=
            (ModuleCat.restrictScalarsComp _ _).symm.app MB' ≪≫
              (ModuleCat.restrictScalarsComp _ _).symm.app M ≪≫
              (ModuleCat.restrictScalarsCongr hring).app M
          let isoN : (ModuleCat.restrictScalars.{w} (Ideal.Quotient.mk (Ideal.span {fk}))).obj NB ≅
              (ModuleCat.restrictScalars.{w} qk).obj N :=
            (ModuleCat.restrictScalarsComp _ _).symm.app NB' ≪≫
              (ModuleCat.restrictScalarsComp _ _).symm.app N ≪≫
              (ModuleCat.restrictScalarsCongr hring).app N
          exact (TauCeti.extAddEquivOfIso isoM isoN (m + 1)).toEquiv.subsingleton_congr.mpr hsub_qk
        have hpow_inj := extPow_comp_injective η D hinj (n + 1) j (j + 2 * (n + 1)) hj
          (add_comm _ _)
        refine ⟨fun x y ↦ hpow_inj ?_⟩
        dsimp only
        rw [hpow0, Ext.zero_comp, Ext.zero_comp]
      have hring1 : eR.toRingHom.comp φB = qk1.comp eRk1.toRingHom :=
        RingHom.ext fun x ↦ by
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
          rfl
      let isoM1 : MB ≅ ERk1.functor.obj ((ModuleCat.restrictScalars.{w} qk1).obj M) :=
        (ModuleCat.restrictScalarsComp φB eR.toRingHom).symm.app M ≪≫
          (ModuleCat.restrictScalarsCongr hring1).app M ≪≫
          (ModuleCat.restrictScalarsComp eRk1.toRingHom qk1).app M
      let isoN1 : NB ≅ ERk1.functor.obj ((ModuleCat.restrictScalars.{w} qk1).obj N) :=
        (ModuleCat.restrictScalarsComp φB eR.toRingHom).symm.app N ≪≫
          (ModuleCat.restrictScalarsCongr hring1).app N ≪≫
          (ModuleCat.restrictScalarsComp eRk1.toRingHom qk1).app N
      have hE1_sub := (TauCeti.extAddEquivOfIso isoM1 isoN1 j).toEquiv.subsingleton_congr.mp
        hsub_MB_NB
      exact (ERk1.extAddEquiv _ _ j).toEquiv.subsingleton_congr.mpr hE1_sub
  have hle : HasProjectiveDimensionLE M D := HasProjectiveDimensionLT.mk fun i hi N α ↦ by
    have hsub := hR_ind rs.length le_rfl N i (by omega)
    let qlen : (S ⧸ Ideal.ofList (rs.take rs.length)) →+* R :=
      Ideal.Quotient.factor (by
        rw [Ideal.ofList, Ideal.ofList]
        exact Ideal.span_mono fun x hx ↦ List.mem_of_mem_take hx)
    let elen : (S ⧸ Ideal.ofList (rs.take rs.length)) ≃+* R :=
      Ideal.quotEquivOfEq (by rw [List.take_length])
    have helen_eq : elen.toRingHom = qlen := RingHom.ext fun x ↦ by
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
    let Elen := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u, u, w} elen
    let isoM : (ModuleCat.restrictScalars.{w} qlen).obj M ≅ Elen.functor.obj M :=
      (ModuleCat.restrictScalarsCongr helen_eq.symm).app M
    let isoN : (ModuleCat.restrictScalars.{w} qlen).obj N ≅ Elen.functor.obj N :=
      (ModuleCat.restrictScalarsCongr helen_eq.symm).app N
    have hE_sub := (TauCeti.extAddEquivOfIso isoM isoN i).toEquiv.subsingleton_congr.mp hsub
    have : Subsingleton (Ext.{w} M N i) :=
      (Elen.extAddEquiv M N i).toEquiv.subsingleton_congr.mpr hE_sub
    exact Subsingleton.elim α 0
  exact (CategoryTheory.projectiveDimension_ne_top_iff M).mpr ⟨D, hle⟩

end CompleteIntersectionInduction

end PaperLib
