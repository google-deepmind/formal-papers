module

public import PaperLib.LinearAlgebra.Jordan.JordanChevalley.Defs
public import Mathlib.Algebra.Lie.AdjointAction.Basic
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.LinearAlgebra.End.ScalarExtension

import PaperLib.LinearAlgebra.Jordan.JordanChevalley.Semisimple.Basic
import Mathlib.LinearAlgebra.Contraction
import TauCeti.LinearAlgebra.End.Adjoin
import TauCeti.LinearAlgebra.End.TensorProduct

/-!
# Functoriality, Exact Constructions, Commuting Families, and Scalar Extension

Functoriality, exactness, tensor, commuting-family, scalar-extension, internal-Hom, and derivation
properties of additive Jordan–Chevalley decompositions
(`PaperLib.Module.End.IsAdditiveJordanDecomposition`, `PaperLib.Module.End.jordanDecomposition`,
`PaperLib.Module.End.nilpotentPart`, `PaperLib.Module.End.semisimplePart`).

## Main declarations

* `PaperLib.Module.End.comp_nilpotentPart_eq_of_comp_eq`,
  `PaperLib.Module.End.comp_semisimplePart_eq_of_comp_eq`,
  `PaperLib.Module.End.mem_invtSubmodule_iff_nilpotentPart_and_semisimplePart`,
  `PaperLib.Module.End.kroneckerSum`, `PaperLib.IsNilpotent.kroneckerSum`,
  `PaperLib.Module.End.nilpotentPart_tensorProduct`,
  `PaperLib.Module.End.semisimplePart_tensorProduct`, `PaperLib.Module.End.nilpotentPart_ad`,
  `PaperLib.Module.End.semisimplePart_ad`.
* `PaperLib.Module.End.semisimplePart_add_of_commute`,
  `PaperLib.Module.End.nilpotentPart_add_of_commute`,
  `PaperLib.Module.End.semisimplePart_mul_of_commute`,
  `PaperLib.Module.End.nilpotentPart_mul_of_commute`,
  `PaperLib.Module.End.semisimplePart_pow`, `PaperLib.Module.End.nilpotentPart_pow`,
  `PaperLib.Module.End.IsSemisimple.mapValue`, `PaperLib.Module.End.IsSemisimple.baseChange`,
  `PaperLib.Module.End.nilpotentPart_mapValue`, `PaperLib.Module.End.semisimplePart_mapValue`,
  `PaperLib.Module.End.nilpotentPart_baseChange`, `PaperLib.Module.End.semisimplePart_baseChange`.
* `PaperLib.Module.End.intertwiningCommutator`,
  `PaperLib.Module.End.ker_intertwiningCommutator_eq_inf`,
  `PaperLib.Module.End.nilpotentPart_map_bilinear_of_leibniz`,
  `PaperLib.Module.End.semisimplePart_map_bilinear_of_leibniz`,
  `PaperLib.Module.End.nilpotentPart_map_mul_of_leibniz`,
  `PaperLib.Module.End.semisimplePart_map_mul_of_leibniz`,
  `PaperLib.Derivation.nilpotentPart`, `PaperLib.Derivation.semisimplePart`,
  `PaperLib.LieDerivation.nilpotentPart`, `PaperLib.LieDerivation.semisimplePart`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in
  Mathematics 9, Springer-Verlag, New York–Berlin (1972), doi:10.1007/978-1-4612-6398-2.
* N. Bourbaki, *Algebra II. Chapters 4–7*, Elements of Mathematics, Springer-Verlag, Berlin (1990),
  ISBN 3-540-19375-8.
* N. Bourbaki, *Lie Groups and Lie Algebras. Chapters 1–3*, Elements of Mathematics,
  Springer-Verlag, Berlin (1998), ISBN 3-540-64242-0.
* P. Tauvel and R. W. T. Yu, *Lie Algebras and Algebraic Groups*, Springer Monographs in
  Mathematics, Springer, Berlin (2005), doi:10.1007/b139060.
-/

public section

namespace PaperLib

open _root_.DirectSum _root_.Module _root_.Polynomial
open scoped TensorProduct

namespace Module.End

open _root_.Module.End

/-! ### 1. Direct products, external direct sums, and dependent products -/

section ProdCommRing
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Componentwise product of additive Jordan–Chevalley decompositions on `M × N`. -/
theorem IsAdditiveJordanDecomposition.prodMap {f₁ n₁ s₁ : End R M} {f₂ n₂ s₂ : End R N}
    (h₁ : IsAdditiveJordanDecomposition f₁ n₁ s₁) (h₂ : IsAdditiveJordanDecomposition f₂ n₂ s₂) :
    IsAdditiveJordanDecomposition (f₁.prodMap f₂) (n₁.prodMap n₂) (s₁.prodMap s₂) :=
  (isAdditiveJordanDecomposition_def _ _ _).mpr ⟨h₁.isNilpotent.prodMap h₂.isNilpotent,
    h₁.isSemisimple.prodMap h₂.isSemisimple,
    by rw [Commute, SemiconjBy, _root_.LinearMap.prodMap_mul, _root_.LinearMap.prodMap_mul,
      h₁.commute.eq, h₂.commute.eq],
    by rw [h₁.eq_add, h₂.eq_add, _root_.LinearMap.prodMap_add]⟩

/-- A componentwise product decomposition `(n₁.prodMap n₂, s₁.prodMap s₂)` is an additive
Jordan–Chevalley decomposition of `f₁.prodMap f₂` if and only if each factor is an additive
Jordan–Chevalley decomposition. -/
@[grind =] theorem isAdditiveJordanDecomposition_prodMap_iff
    {f₁ n₁ s₁ : End R M} {f₂ n₂ s₂ : End R N} :
    IsAdditiveJordanDecomposition (f₁.prodMap f₂) (n₁.prodMap n₂) (s₁.prodMap s₂) ↔
      IsAdditiveJordanDecomposition f₁ n₁ s₁ ∧ IsAdditiveJordanDecomposition f₂ n₂ s₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ h₁.prodMap h₂⟩
  obtain ⟨hn, hs, hc, hf⟩ := (isAdditiveJordanDecomposition_def _ _ _).mp h
  rw [LinearMap.isNilpotent_prodMap_iff] at hn; rw [isSemisimple_prodMap_iff] at hs
  exact ⟨(isAdditiveJordanDecomposition_def _ _ _).mpr ⟨hn.1, hs.1,
      _root_.LinearMap.ext fun x ↦ congrArg Prod.fst (_root_.LinearMap.congr_fun hc.eq (x, 0)),
      _root_.LinearMap.ext fun x ↦ congrArg Prod.fst (_root_.LinearMap.congr_fun hf (x, 0))⟩,
    (isAdditiveJordanDecomposition_def _ _ _).mpr ⟨hn.2, hs.2,
      _root_.LinearMap.ext fun y ↦ congrArg Prod.snd (_root_.LinearMap.congr_fun hc.eq (0, y)),
      _root_.LinearMap.ext fun y ↦ congrArg Prod.snd (_root_.LinearMap.congr_fun hf (0, y))⟩⟩

end ProdCommRing

section IndexedCommRing
variable {R ι : Type*} [CommRing R] [Finite ι] {M : ι → Type*}
  [(i : ι) → AddCommGroup (M i)] [(i : ι) → Module R (M i)]

/-- On a finite direct sum of modules, `(lmap n, lmap s)` is an additive Jordan–Chevalley
decomposition of `lmap f` if and only if `(n i, s i)` is one for every summand `i`. -/
@[grind =] theorem isAdditiveJordanDecomposition_lmap_iff {f n s : (i : ι) → End R (M i)} :
    IsAdditiveJordanDecomposition (_root_.DirectSum.lmap f) (_root_.DirectSum.lmap n)
        (_root_.DirectSum.lmap s) ↔
      ∀ i, IsAdditiveJordanDecomposition (f i) (n i) (s i) := by
  classical
  refine ⟨fun h i ↦ ?_, fun h ↦ (isAdditiveJordanDecomposition_def _ _ _).mpr
    ⟨DirectSum.isNilpotent_lmap_iff.mpr fun i ↦ (h i).isNilpotent,
      isSemisimple_lmap_iff.mpr fun i ↦ (h i).isSemisimple,
      _root_.DirectSum.linearMap_ext R fun i ↦ _root_.LinearMap.ext fun x ↦ by
        simpa using congr_arg (lof R ι M i) (_root_.LinearMap.congr_fun (h i).commute.eq x),
      _root_.DirectSum.linearMap_ext R fun i ↦ _root_.LinearMap.ext fun x ↦ by
        simpa using congr_arg (lof R ι M i) (_root_.LinearMap.congr_fun (h i).eq_add x)⟩⟩
  obtain ⟨hn, hs, hc, hf⟩ := (isAdditiveJordanDecomposition_def _ _ _).mp h
  exact (isAdditiveJordanDecomposition_def _ _ _).mpr
    ⟨DirectSum.isNilpotent_lmap_iff.mp hn i, isSemisimple_lmap_iff.mp hs i,
      _root_.LinearMap.ext fun x ↦ by
        simpa using congr_arg (fun y : ⨁ j, M j ↦ y i)
          (_root_.LinearMap.congr_fun hc.eq (lof R ι M i x)),
      _root_.LinearMap.ext fun x ↦ by
        simpa using congr_arg (fun y : ⨁ j, M j ↦ y i)
          (_root_.LinearMap.congr_fun hf (lof R ι M i x))⟩

/-- On a finite dependent product of modules, `(piMap n, piMap s)` is an additive
Jordan–Chevalley decomposition of `piMap f` if and only if `(n i, s i)` is one for every factor
`i`. -/
@[grind =] theorem isAdditiveJordanDecomposition_piMap_iff {f n s : (i : ι) → End R (M i)} :
    IsAdditiveJordanDecomposition (_root_.LinearMap.piMap f) (_root_.LinearMap.piMap n)
        (_root_.LinearMap.piMap s) ↔
      ∀ i, IsAdditiveJordanDecomposition (f i) (n i) (s i) := by
  classical
  refine ⟨fun h i ↦ ?_, fun h ↦ (isAdditiveJordanDecomposition_def _ _ _).mpr
    ⟨LinearMap.isNilpotent_piMap_iff.mpr fun i ↦ (h i).isNilpotent,
      isSemisimple_piMap_iff.mpr fun i ↦ (h i).isSemisimple,
      _root_.LinearMap.ext fun x ↦ funext fun i ↦
        _root_.LinearMap.congr_fun (h i).commute.eq (x i),
      _root_.LinearMap.ext fun x ↦ funext fun i ↦
        _root_.LinearMap.congr_fun (h i).eq_add (x i)⟩⟩
  obtain ⟨hn, hs, hc, hf⟩ := (isAdditiveJordanDecomposition_def _ _ _).mp h
  exact (isAdditiveJordanDecomposition_def _ _ _).mpr
    ⟨LinearMap.isNilpotent_piMap_iff.mp hn i, isSemisimple_piMap_iff.mp hs i,
      _root_.LinearMap.ext fun x ↦ by
        simpa using congr_fun (_root_.LinearMap.congr_fun hc.eq (Pi.single i x)) i,
      _root_.LinearMap.ext fun x ↦ by
        simpa using congr_fun (_root_.LinearMap.congr_fun hf (Pi.single i x)) i⟩

end IndexedCommRing

section IndexedPerfectField
variable {K ι : Type*} [Field K] [PerfectField K] [Finite ι] {V : ι → Type*}
  [(i : ι) → AddCommGroup (V i)] [(i : ι) → Module K (V i)]
  [(i : ι) → FiniteDimensional K (V i)]

@[simp, grind =] theorem jordanDecomposition_lmap (f : (i : ι) → End K (V i)) :
    jordanDecomposition (_root_.DirectSum.lmap f) =
      (_root_.DirectSum.lmap (fun i ↦ nilpotentPart (f i)),
       _root_.DirectSum.lmap (fun i ↦ semisimplePart (f i))) :=
  ((eq_jordanDecomposition_iff _ _ _).mpr <| isAdditiveJordanDecomposition_lmap_iff.mpr fun i ↦
    isAdditiveJordanDecomposition_nilpotentPart_semisimplePart (f i)).symm

@[simp, grind =] theorem nilpotentPart_lmap (f : (i : ι) → End K (V i)) :
    nilpotentPart (_root_.DirectSum.lmap f) =
      _root_.DirectSum.lmap fun i ↦ nilpotentPart (f i) :=
  (isAdditiveJordanDecomposition_lmap_iff.mpr fun i ↦
    isAdditiveJordanDecomposition_nilpotentPart_semisimplePart (f i)).nilpotentPart_eq

@[simp, grind =] theorem semisimplePart_lmap (f : (i : ι) → End K (V i)) :
    semisimplePart (_root_.DirectSum.lmap f) =
      _root_.DirectSum.lmap fun i ↦ semisimplePart (f i) :=
  (isAdditiveJordanDecomposition_lmap_iff.mpr fun i ↦
    isAdditiveJordanDecomposition_nilpotentPart_semisimplePart (f i)).semisimplePart_eq

@[simp, grind =] theorem jordanDecomposition_piMap (f : (i : ι) → End K (V i)) :
    jordanDecomposition (_root_.LinearMap.piMap f) =
      (_root_.LinearMap.piMap (fun i ↦ nilpotentPart (f i)),
       _root_.LinearMap.piMap (fun i ↦ semisimplePart (f i))) :=
  ((eq_jordanDecomposition_iff _ _ _).mpr <| isAdditiveJordanDecomposition_piMap_iff.mpr fun i ↦
    isAdditiveJordanDecomposition_nilpotentPart_semisimplePart (f i)).symm

@[simp, grind =] theorem nilpotentPart_piMap (f : (i : ι) → End K (V i)) :
    nilpotentPart (_root_.LinearMap.piMap f) =
      _root_.LinearMap.piMap fun i ↦ nilpotentPart (f i) :=
  (isAdditiveJordanDecomposition_piMap_iff.mpr fun i ↦
    isAdditiveJordanDecomposition_nilpotentPart_semisimplePart (f i)).nilpotentPart_eq

@[simp, grind =] theorem semisimplePart_piMap (f : (i : ι) → End K (V i)) :
    semisimplePart (_root_.LinearMap.piMap f) =
      _root_.LinearMap.piMap fun i ↦ semisimplePart (f i) :=
  (isAdditiveJordanDecomposition_piMap_iff.mpr fun i ↦
    isAdditiveJordanDecomposition_nilpotentPart_semisimplePart (f i)).semisimplePart_eq

end IndexedPerfectField

/-! ### 2. Intertwiners, conjugations, invariant subspaces, restrictions, and quotients -/

section SubQuotCommRing
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Restricting `(n, s)` to a submodule `U` invariant under `n` and `s` decomposes `f.restrict`. -/
theorem IsAdditiveJordanDecomposition.restrict {f n s : End R M}
    (h : IsAdditiveJordanDecomposition f n s) {U : Submodule R M}
    (hnU : U ∈ n.invtSubmodule) (hsU : U ∈ s.invtSubmodule) :
    IsAdditiveJordanDecomposition
      (f.restrict
        (h.eq_add ▸ invtSubmodule_inf_invtSubmodule_le_invtSubmodule_add n s ⟨hnU, hsU⟩))
      (n.restrict hnU) (s.restrict hsU) :=
  (isAdditiveJordanDecomposition_def _ _ _).mpr
    ⟨isNilpotent.restrict hnU h.isNilpotent, h.isSemisimple.restrict hsU,
      _root_.LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext (_root_.LinearMap.congr_fun h.commute.eq x),
      _root_.LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext (_root_.LinearMap.congr_fun h.eq_add x)⟩

/-- Passing to the quotient modulo `U` invariant under `n` and `s` decomposes `U.mapQ U f`. -/
theorem IsAdditiveJordanDecomposition.mapQ {f n s : End R M}
    (h : IsAdditiveJordanDecomposition f n s) {U : Submodule R M}
    (hnU : U ≤ U.comap n) (hsU : U ≤ U.comap s) :
    IsAdditiveJordanDecomposition
      (U.mapQ U f
        (h.eq_add ▸ invtSubmodule_inf_invtSubmodule_le_invtSubmodule_add n s ⟨hnU, hsU⟩))
      (U.mapQ U n hnU) (U.mapQ U s hsU) := by
  refine (isAdditiveJordanDecomposition_def _ _ _).mpr
    ⟨IsNilpotent.mapQ hnU h.isNilpotent, IsSemisimple.mapQ h.isSemisimple U hsU, ?_, ?_⟩
  · refine _root_.LinearMap.ext fun q ↦ Submodule.Quotient.induction_on U q fun x ↦ ?_
    simpa [mul_apply_eq_comp] using
      congr_arg Submodule.Quotient.mk (_root_.LinearMap.congr_fun h.commute.eq x)
  · refine _root_.LinearMap.ext fun q ↦ Submodule.Quotient.induction_on U q fun x ↦ ?_
    simpa [← Submodule.Quotient.mk_add] using
      congr_arg Submodule.Quotient.mk (_root_.LinearMap.congr_fun h.eq_add x)

end SubQuotCommRing

section ProdAndIntertwining
variable {K V W : Type*} [Field K] [PerfectField K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

@[simp, grind =] theorem jordanDecomposition_prodMap (f : End K V) (g : End K W) :
    jordanDecomposition (f.prodMap g) =
      ((nilpotentPart f).prodMap (nilpotentPart g),
        (semisimplePart f).prodMap (semisimplePart g)) :=
  ((eq_jordanDecomposition_iff _ _ _).mpr <|
    (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).prodMap
      (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart g)).symm

/-- The canonical nilpotent part of `f.prodMap g` is computed componentwise. -/
@[simp, grind =] theorem nilpotentPart_prodMap (f : End K V) (g : End K W) :
    nilpotentPart (f.prodMap g) = (nilpotentPart f).prodMap (nilpotentPart g) :=
  ((isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).prodMap
    (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart g)).nilpotentPart_eq

/-- The canonical semisimple part of `f.prodMap g` is computed componentwise. -/
@[simp, grind =] theorem semisimplePart_prodMap (f : End K V) (g : End K W) :
    semisimplePart (f.prodMap g) = (semisimplePart f).prodMap (semisimplePart g) :=
  ((isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).prodMap
    (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart g)).semisimplePart_eq

/-- **Functoriality under intertwining linear maps (semisimple part)**: any `φ : V →ₗ[K] W`
satisfying `φ ∘ₗ f = g ∘ₗ φ` also satisfies `φ ∘ₗ semisimplePart f = semisimplePart g ∘ₗ φ`. -/
theorem comp_semisimplePart_eq_of_comp_eq {f : End K V} {g : End K W} {φ : V →ₗ[K] W}
    (hφ : φ ∘ₗ f = g ∘ₗ φ) : φ ∘ₗ semisimplePart f = semisimplePart g ∘ₗ φ := by
  have hgraph : φ.graph ≤ φ.graph.comap (f.prodMap g) := fun p hp ↦ by
    rw [Submodule.mem_comap]; rw [_root_.LinearMap.mem_graph_iff] at hp ⊢
    rw [_root_.LinearMap.prodMap_apply, hp]; exact (_root_.LinearMap.congr_fun hφ p.1).symm
  obtain ⟨P, hP⟩ := Algebra.adjoin_singleton_eq_range_aeval K (f.prodMap g) ▸
    semisimplePart_mem_adjoin (f.prodMap g)
  ext v
  have hPv := aeval_apply_smul_mem_of_le_comap
    (by simp : (v, φ v) ∈ φ.graph) P (f.prodMap g) hgraph
  change (aeval (f.prodMap g) P : End K (V × W)) = semisimplePart (f.prodMap g) at hP
  rw [hP, semisimplePart_prodMap, _root_.LinearMap.mem_graph_iff,
    _root_.LinearMap.prodMap_apply] at hPv
  exact hPv.symm

/-- **Functoriality under intertwining linear maps (nilpotent part)**: any `φ : V →ₗ[K] W`
satisfying `φ ∘ₗ f = g ∘ₗ φ` also satisfies `φ ∘ₗ nilpotentPart f = nilpotentPart g ∘ₗ φ`. -/
theorem comp_nilpotentPart_eq_of_comp_eq {f : End K V} {g : End K W} {φ : V →ₗ[K] W}
    (hφ : φ ∘ₗ f = g ∘ₗ φ) : φ ∘ₗ nilpotentPart f = nilpotentPart g ∘ₗ φ := by
  rw [← sub_semisimplePart_eq_nilpotentPart f, ← sub_semisimplePart_eq_nilpotentPart g,
    _root_.LinearMap.comp_sub, _root_.LinearMap.sub_comp, hφ, comp_semisimplePart_eq_of_comp_eq hφ]

end ProdAndIntertwining
end Module.End

namespace LinearEquiv

open _root_.LinearEquiv
open _root_.Module (End)

section ConjPerfectField
variable {K V W : Type*} [Field K] [PerfectField K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

@[simp, grind =] theorem jordanDecomposition_conjAlgEquiv (e : V ≃ₗ[K] W) (f : End K V) :
    Module.End.jordanDecomposition (e.conjAlgEquiv K f) =
      (e.conjAlgEquiv K (Module.End.nilpotentPart f),
        e.conjAlgEquiv K (Module.End.semisimplePart f)) :=
  ((Module.End.eq_jordanDecomposition_iff _ _ _).mpr <|
    (LinearEquiv.isAdditiveJordanDecomposition_conj_iff e).mpr
      (Module.End.isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f)).symm

@[simp, grind =] theorem nilpotentPart_conjAlgEquiv (e : V ≃ₗ[K] W) (f : End K V) :
    Module.End.nilpotentPart (e.conjAlgEquiv K f) =
      e.conjAlgEquiv K (Module.End.nilpotentPart f) :=
  ((LinearEquiv.isAdditiveJordanDecomposition_conj_iff e).mpr
    (Module.End.isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f)).nilpotentPart_eq

@[simp, grind =] theorem semisimplePart_conjAlgEquiv (e : V ≃ₗ[K] W) (f : End K V) :
    Module.End.semisimplePart (e.conjAlgEquiv K f) =
      e.conjAlgEquiv K (Module.End.semisimplePart f) :=
  ((LinearEquiv.isAdditiveJordanDecomposition_conj_iff e).mpr
    (Module.End.isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f)).semisimplePart_eq

end ConjPerfectField
end LinearEquiv

namespace Module.End

open _root_.Module.End

/-! ### 3. Invariant subspaces, quotients, and contragredient transposes -/

section DualField
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Taking `LinearMap.dualMap` preserves additive Jordan–Chevalley decompositions over any field `K`
(without `[PerfectField K]`). -/
theorem IsAdditiveJordanDecomposition.dualMap {f n s : End K V}
    (h : IsAdditiveJordanDecomposition f n s) :
    IsAdditiveJordanDecomposition f.dualMap n.dualMap s.dualMap := by
  have hmul : ∀ a b : End K V, a.dualMap * b.dualMap = (b * a).dualMap := fun _ _ ↦ rfl
  exact (isAdditiveJordanDecomposition_def _ _ _).mpr
    ⟨(isNilpotent_dualMap_iff n).mpr h.isNilpotent, (isSemisimple_dualMap_iff s).mpr h.isSemisimple,
      by rw [Commute, SemiconjBy, hmul, hmul, h.commute.symm.eq], by rw [h.eq_add]; ext; simp⟩

@[simp, grind =] theorem isAdditiveJordanDecomposition_dualMap_iff {f n s : End K V} :
    IsAdditiveJordanDecomposition f.dualMap n.dualMap s.dualMap ↔
      IsAdditiveJordanDecomposition f n s := by
  refine ⟨fun h ↦ ?_, IsAdditiveJordanDecomposition.dualMap⟩
  obtain ⟨hn, hs, hc, hf⟩ := (isAdditiveJordanDecomposition_def _ _ _).mp h
  have hmul : ∀ a b : End K V, (a * b).dualMap = b.dualMap * a.dualMap := fun _ _ ↦ rfl
  exact (isAdditiveJordanDecomposition_def _ _ _).mpr
    ⟨(isNilpotent_dualMap_iff n).mp hn, (isSemisimple_dualMap_iff s).mp hs,
      LinearMap.dualMap_injective (by rw [hmul, hmul, hc.symm.eq]),
      LinearMap.dualMap_injective (by rw [hf]; ext; simp)⟩

end DualField

section SubQuotDualPerfectField
variable {K V : Type*} [Field K] [PerfectField K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Over a perfect field, a subspace `U ≤ V` is `f`-invariant iff it is both
`(nilpotentPart f)`- and `(semisimplePart f)`-invariant. -/
theorem mem_invtSubmodule_iff_nilpotentPart_and_semisimplePart {f : End K V} {U : Submodule K V} :
    U ∈ f.invtSubmodule ↔
      U ∈ (nilpotentPart f).invtSubmodule ∧ U ∈ (semisimplePart f).invtSubmodule :=
  ⟨fun hU ↦
    ⟨TauCeti.mem_invtSubmodule_of_mem_adjoin (by simpa using hU) (nilpotentPart_mem_adjoin f),
      TauCeti.mem_invtSubmodule_of_mem_adjoin (by simpa using hU) (semisimplePart_mem_adjoin f)⟩,
    fun ⟨hn, hs⟩ ↦ nilpotentPart_add_semisimplePart f ▸
      invtSubmodule_inf_invtSubmodule_le_invtSubmodule_add _ _ ⟨hn, hs⟩⟩

/-- The canonical nilpotent part of `f.restrict hU` is the restriction of `nilpotentPart f`. -/
@[simp, grind =]
theorem nilpotentPart_restrict (f : End K V) {U : Submodule K V} (hU : U ∈ f.invtSubmodule) :
    nilpotentPart (f.restrict hU) =
      (nilpotentPart f).restrict
        ((mem_invtSubmodule_iff_nilpotentPart_and_semisimplePart.mp hU).1) :=
  _root_.LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext <| _root_.LinearMap.congr_fun
    (comp_nilpotentPart_eq_of_comp_eq (φ := U.subtype) (_root_.LinearMap.ext fun _ ↦ rfl))
    ⟨x, hx⟩

/-- The canonical semisimple part of `f.restrict hU` is the restriction of `semisimplePart f`. -/
@[simp, grind =]
theorem semisimplePart_restrict (f : End K V) {U : Submodule K V} (hU : U ∈ f.invtSubmodule) :
    semisimplePart (f.restrict hU) = (semisimplePart f).restrict
      ((mem_invtSubmodule_iff_nilpotentPart_and_semisimplePart.mp hU).2) :=
  _root_.LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext <| _root_.LinearMap.congr_fun
    (comp_semisimplePart_eq_of_comp_eq (φ := U.subtype) (_root_.LinearMap.ext fun _ ↦ rfl))
    ⟨x, hx⟩

/-- The canonical nilpotent part of `U.mapQ U f hU` on `V ⧸ U` is induced by `nilpotentPart f`. -/
@[simp, grind =] theorem nilpotentPart_mapQ (f : End K V) {U : Submodule K V} (hU : U ≤ U.comap f) :
    nilpotentPart (U.mapQ U f hU) =
      U.mapQ U (nilpotentPart f)
        ((mem_invtSubmodule_iff_nilpotentPart_and_semisimplePart.mp hU).1) :=
  _root_.LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦
    (_root_.LinearMap.congr_fun (comp_nilpotentPart_eq_of_comp_eq (U.mapQ_mkQ U f).symm) x).symm

/-- The canonical semisimple part of `U.mapQ U f hU` on `V ⧸ U` is induced by
`semisimplePart f`. -/
@[simp, grind =]
theorem semisimplePart_mapQ (f : End K V) {U : Submodule K V} (hU : U ≤ U.comap f) :
    semisimplePart (U.mapQ U f hU) =
      U.mapQ U (semisimplePart f)
        ((mem_invtSubmodule_iff_nilpotentPart_and_semisimplePart.mp hU).2) :=
  _root_.LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦
    (_root_.LinearMap.congr_fun (comp_semisimplePart_eq_of_comp_eq (U.mapQ_mkQ U f).symm) x).symm

@[simp, grind =] theorem jordanDecomposition_dualMap (f : End K V) :
    jordanDecomposition f.dualMap = ((nilpotentPart f).dualMap, (semisimplePart f).dualMap) :=
  ((eq_jordanDecomposition_iff _ _ _).mpr
    (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).dualMap).symm

/-- The canonical nilpotent part of the transpose `f.dualMap` is `(nilpotentPart f).dualMap`. -/
@[simp, grind =] theorem nilpotentPart_dualMap (f : End K V) :
    nilpotentPart f.dualMap = (nilpotentPart f).dualMap :=
  (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).dualMap.nilpotentPart_eq

/-- The canonical semisimple part of the transpose `f.dualMap` is `(semisimplePart f).dualMap`. -/
@[simp, grind =] theorem semisimplePart_dualMap (f : End K V) :
    semisimplePart f.dualMap = (semisimplePart f).dualMap :=
  (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).dualMap.semisimplePart_eq

end SubQuotDualPerfectField

/-! ### 4. Tensor extensions, Kronecker sums, multiplicative tensor products, and Lie adjoints -/

section KroneckerSumCommSemiring
variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The **Kronecker sum** `f ⊞ g = f.rTensor N + g.lTensor M` on `M ⊗[R] N`. -/
@[expose] def kroneckerSum (f : End R M) (g : End R N) : End R (M ⊗[R] N) :=
  f.rTensor N + g.lTensor M

/-- Definitional unfolding of `PaperLib.Module.End.kroneckerSum`. -/
theorem kroneckerSum_def (f : End R M) (g : End R N) :
    kroneckerSum f g = f.rTensor N + g.lTensor M := rfl

@[simp, grind =] theorem kroneckerSum_tmul (f : End R M) (g : End R N) (x : M) (y : N) :
    kroneckerSum f g (x ⊗ₜ[R] y) = f x ⊗ₜ[R] y + x ⊗ₜ[R] g y := rfl

@[simp, grind =] theorem kroneckerSum_zero_left (g : End R N) :
    kroneckerSum (0 : End R M) g = g.lTensor M := by
  rw [kroneckerSum_def, _root_.LinearMap.rTensor_zero, zero_add]

@[simp, grind =] theorem kroneckerSum_zero_right (f : End R M) :
    kroneckerSum f (0 : End R N) = f.rTensor N := by
  rw [kroneckerSum_def, _root_.LinearMap.lTensor_zero, add_zero]

/-- Left additivity of the Kronecker sum: `(f₁ + f₂) ⊞ g = (f₁ ⊗ 1) + (f₂ ⊞ g)`. -/
theorem kroneckerSum_add_left (f₁ f₂ : End R M) (g : End R N) :
    kroneckerSum (f₁ + f₂) g = f₁.rTensor N + kroneckerSum f₂ g := by
  rw [kroneckerSum_def, kroneckerSum_def, ← rTensorAlgHom_apply, map_add, rTensorAlgHom_apply,
    rTensorAlgHom_apply, add_assoc]

/-- Right additivity of the Kronecker sum: `f ⊞ (g₁ + g₂) = (f ⊞ g₁) + (1 ⊗ g₂)`. -/
theorem kroneckerSum_add_right (f : End R M) (g₁ g₂ : End R N) :
    kroneckerSum f (g₁ + g₂) = kroneckerSum f g₁ + g₂.lTensor M := by
  rw [kroneckerSum_def, kroneckerSum_def, ← lTensorAlgHom_apply, map_add, lTensorAlgHom_apply,
    lTensorAlgHom_apply, add_assoc]

end KroneckerSumCommSemiring

end Module.End

section KroneckerSumNilpotent

open _root_.Module.End in
/-- The Kronecker sum of two nilpotent endomorphisms is nilpotent over any commutative semiring. -/
theorem IsNilpotent.kroneckerSum {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {f : End R M} {g : End R N}
    (hf : IsNilpotent f) (hg : IsNilpotent g) : IsNilpotent (Module.End.kroneckerSum f g) :=
  Module.End.kroneckerSum_def f g ▸ (commute_rTensor_lTensor f g).isNilpotent_add
    (by simpa only [rTensorAlgHom_apply] using hf.map (rTensorAlgHom R M N))
    (by simpa only [lTensorAlgHom_apply] using hg.map (lTensorAlgHom R N M))

end KroneckerSumNilpotent

namespace Module.End

open _root_.Module.End

section TensorCommRing
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Right tensoring with a projective module preserves additive Jordan–Chevalley decompositions. -/
theorem IsAdditiveJordanDecomposition.rTensor [Module.Projective R N] {f n s : End R M}
    (h : IsAdditiveJordanDecomposition f n s) :
    IsAdditiveJordanDecomposition (f.rTensor N) (n.rTensor N) (s.rTensor N) :=
  (isAdditiveJordanDecomposition_def _ _ _).mpr
    ⟨by simpa only [rTensorAlgHom_apply] using h.isNilpotent.map (rTensorAlgHom R M N),
      h.isSemisimple.rTensor,
      by simpa only [rTensorAlgHom_apply] using h.commute.map (rTensorAlgHom R M N),
      by simpa only [rTensorAlgHom_apply, map_add] using congr_arg (rTensorAlgHom R M N) h.eq_add⟩

/-- Left tensoring with a projective module preserves additive Jordan–Chevalley decompositions. -/
theorem IsAdditiveJordanDecomposition.lTensor [Module.Projective R M] {g n s : End R N}
    (h : IsAdditiveJordanDecomposition g n s) :
    IsAdditiveJordanDecomposition (g.lTensor M) (n.lTensor M) (s.lTensor M) :=
  (isAdditiveJordanDecomposition_def _ _ _).mpr
    ⟨by simpa only [lTensorAlgHom_apply] using h.isNilpotent.map (lTensorAlgHom R N M),
      h.isSemisimple.lTensor,
      by simpa only [lTensorAlgHom_apply] using h.commute.map (lTensorAlgHom R N M),
      by simpa only [lTensorAlgHom_apply, map_add] using congr_arg (lTensorAlgHom R N M) h.eq_add⟩

end TensorCommRing

section CommutingPairHelper
variable {K U : Type*} [Field K] [PerfectField K] [AddCommGroup U] [Module K U]
  [FiniteDimensional K U]

private lemma isAdditiveJordanDecomposition_add_of_commute_parts {f₁ n₁ s₁ f₂ n₂ s₂ : End K U}
    (h₁ : IsAdditiveJordanDecomposition f₁ n₁ s₁) (h₂ : IsAdditiveJordanDecomposition f₂ n₂ s₂)
    (hnn : Commute n₁ n₂) (hns : Commute n₁ s₂) (hsn : Commute s₁ n₂) (hss : Commute s₁ s₂) :
    IsAdditiveJordanDecomposition (f₁ + f₂) (n₁ + n₂) (s₁ + s₂) :=
  (isAdditiveJordanDecomposition_def _ _ _).mpr
    ⟨hnn.isNilpotent_add h₁.isNilpotent h₂.isNilpotent,
      h₁.isSemisimple.add_of_commute hss h₂.isSemisimple,
      (h₁.commute.add_right hns).add_left (hsn.symm.add_right h₂.commute),
      by rw [h₁.eq_add, h₂.eq_add]; exact add_add_add_comm _ _ _ _⟩

private lemma isAdditiveJordanDecomposition_mul_of_commute_parts {f₁ n₁ s₁ f₂ n₂ s₂ : End K U}
    (h₁ : IsAdditiveJordanDecomposition f₁ n₁ s₁) (h₂ : IsAdditiveJordanDecomposition f₂ n₂ s₂)
    (hnn : Commute n₁ n₂) (hns : Commute n₁ s₂) (hsn : Commute s₁ n₂) (hss : Commute s₁ s₂) :
    IsAdditiveJordanDecomposition (f₁ * f₂) (n₁ * s₂ + s₁ * n₂ + n₁ * n₂) (s₁ * s₂) := by
  have hc12 := (h₁.commute.mul_left hss.symm).mul_right (hnn.mul_left h₂.commute.symm)
  have hc13 := ((Commute.refl n₁).mul_left hns.symm).mul_right (hnn.mul_left h₂.commute.symm)
  have hc23 := (h₁.commute.symm.mul_left hnn.symm).mul_right (hsn.mul_left (Commute.refl n₂))
  refine (isAdditiveJordanDecomposition_def _ _ _).mpr
    ⟨(hc13.add_left hc23).isNilpotent_add
      (hc12.isNilpotent_add (hns.isNilpotent_mul_right h₁.isNilpotent)
        (hsn.isNilpotent_mul_left h₂.isNilpotent)) (hnn.isNilpotent_mul_right h₁.isNilpotent),
    h₁.isSemisimple.mul_of_commute hss h₂.isSemisimple,
    (((h₁.commute.mul_left hss.symm).mul_right (hns.mul_left (Commute.refl s₂))).add_left
      (((Commute.refl s₁).mul_left hsn.symm).mul_right (hss.mul_left h₂.commute))).add_left
      ((h₁.commute.mul_left hsn.symm).mul_right (hns.mul_left h₂.commute)), ?_⟩
  rw [h₁.eq_add, h₂.eq_add, add_mul, mul_add, mul_add]; abel

end CommutingPairHelper

section TensorPerfectField
variable {K V W : Type*} [Field K] [PerfectField K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Over a perfect field, the Kronecker sum of two semisimple endomorphisms is semisimple. -/
theorem IsSemisimple.kroneckerSum {s : End K V} {t : End K W}
    (hs : s.IsSemisimple) (ht : t.IsSemisimple) : (kroneckerSum s t).IsSemisimple :=
  kroneckerSum_def s t ▸ hs.rTensor.add_of_commute (commute_rTensor_lTensor s t) ht.lTensor

/-- Additive Jordan–Chevalley decomposition of a Kronecker sum `kroneckerSum f₁ f₂`. -/
theorem IsAdditiveJordanDecomposition.kroneckerSum {f₁ n₁ s₁ : End K V} {f₂ n₂ s₂ : End K W}
    (h₁ : IsAdditiveJordanDecomposition f₁ n₁ s₁) (h₂ : IsAdditiveJordanDecomposition f₂ n₂ s₂) :
    IsAdditiveJordanDecomposition (kroneckerSum f₁ f₂)
      (kroneckerSum n₁ n₂) (kroneckerSum s₁ s₂) := by
  simpa only [kroneckerSum_def] using isAdditiveJordanDecomposition_add_of_commute_parts
    h₁.rTensor h₂.lTensor (commute_rTensor_lTensor _ _) (commute_rTensor_lTensor _ _)
    (commute_rTensor_lTensor _ _) (commute_rTensor_lTensor _ _)

/-- Multiplicative tensor product of additive Jordan–Chevalley decompositions on `V ⊗[K] W`. -/
theorem IsAdditiveJordanDecomposition.tensorProduct {f₁ n₁ s₁ : End K V} {f₂ n₂ s₂ : End K W}
    (h₁ : IsAdditiveJordanDecomposition f₁ n₁ s₁) (h₂ : IsAdditiveJordanDecomposition f₂ n₂ s₂) :
    IsAdditiveJordanDecomposition (TensorProduct.map f₁ f₂)
      (TensorProduct.map n₁ s₂ + TensorProduct.map s₁ n₂ + TensorProduct.map n₁ n₂)
      (TensorProduct.map s₁ s₂) := by
  have hm : ∀ (a : End K V) (b : End K W), a.rTensor W * b.lTensor V = TensorProduct.map a b :=
    fun a b ↦ _root_.LinearMap.rTensor_comp_lTensor V a b
  simpa only [hm] using isAdditiveJordanDecomposition_mul_of_commute_parts
    h₁.rTensor h₂.lTensor (commute_rTensor_lTensor _ _) (commute_rTensor_lTensor _ _)
    (commute_rTensor_lTensor _ _) (commute_rTensor_lTensor _ _)

/-- Right tensoring commutes with `nilpotentPart`. -/
@[simp, grind =] theorem nilpotentPart_rTensor (f : End K V) :
    nilpotentPart (f.rTensor W) = (nilpotentPart f).rTensor W :=
  (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).rTensor.nilpotentPart_eq

/-- Right tensoring commutes with `semisimplePart`. -/
@[simp, grind =] theorem semisimplePart_rTensor (f : End K V) :
    semisimplePart (f.rTensor W) = (semisimplePart f).rTensor W :=
  (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).rTensor.semisimplePart_eq

/-- Left tensoring commutes with `nilpotentPart`. -/
@[simp, grind =] theorem nilpotentPart_lTensor (g : End K W) :
    nilpotentPart (g.lTensor V) = (nilpotentPart g).lTensor V :=
  (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart g).lTensor.nilpotentPart_eq

/-- Left tensoring commutes with `semisimplePart`. -/
@[simp, grind =] theorem semisimplePart_lTensor (g : End K W) :
    semisimplePart (g.lTensor V) = (semisimplePart g).lTensor V :=
  (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart g).lTensor.semisimplePart_eq

/-- `kroneckerSum` commutes with `nilpotentPart`. -/
@[simp, grind =] theorem nilpotentPart_kroneckerSum (f : End K V) (g : End K W) :
    nilpotentPart (kroneckerSum f g) = kroneckerSum (nilpotentPart f) (nilpotentPart g) :=
  ((isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).kroneckerSum
    (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart g)).nilpotentPart_eq

/-- `kroneckerSum` commutes with `semisimplePart`. -/
@[simp, grind =] theorem semisimplePart_kroneckerSum (f : End K V) (g : End K W) :
    semisimplePart (kroneckerSum f g) = kroneckerSum (semisimplePart f) (semisimplePart g) :=
  ((isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).kroneckerSum
    (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart g)).semisimplePart_eq

/-- `TensorProduct.map` commutes with `semisimplePart`. -/
@[simp, grind =] theorem semisimplePart_tensorProduct (f : End K V) (g : End K W) :
    semisimplePart (TensorProduct.map f g) =
      TensorProduct.map (semisimplePart f) (semisimplePart g) :=
  ((isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).tensorProduct
    (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart g)).semisimplePart_eq

/-- Explicit three-term expansion for `nilpotentPart (TensorProduct.map f g)`. -/
@[simp, grind =] theorem nilpotentPart_tensorProduct (f : End K V) (g : End K W) :
    nilpotentPart (TensorProduct.map f g) =
      TensorProduct.map (nilpotentPart f) (semisimplePart g) +
      TensorProduct.map (semisimplePart f) (nilpotentPart g) +
      TensorProduct.map (nilpotentPart f) (nilpotentPart g) :=
  ((isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).tensorProduct
    (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart g)).nilpotentPart_eq

end TensorPerfectField

section AdjointPerfectField
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K V : Type*} [Field K] [PerfectField K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- `LieAlgebra.ad K (End K V)` preserves additive Jordan–Chevalley decompositions on `End K V`. -/
theorem IsAdditiveJordanDecomposition.ad {f n s : End K V}
    (h : IsAdditiveJordanDecomposition f n s) :
    IsAdditiveJordanDecomposition (LieAlgebra.ad K (End K V) f)
      (LieAlgebra.ad K (End K V) n) (LieAlgebra.ad K (End K V) s) :=
  (isAdditiveJordanDecomposition_def _ _ _).mpr
    ⟨LieAlgebra.ad_nilpotent_of_nilpotent h.isNilpotent,
      LieAlgebra.ad_isSemisimple_of_isSemisimple h.isSemisimple,
      LieAlgebra.commute_ad_of_commute h.commute, by rw [h.eq_add, map_add]⟩

/-- `LieAlgebra.ad` commutes with `nilpotentPart`. -/
@[simp, grind =] theorem nilpotentPart_ad (f : End K V) :
    nilpotentPart (LieAlgebra.ad K (End K V) f) = LieAlgebra.ad K (End K V) (nilpotentPart f) :=
  (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).ad.nilpotentPart_eq

/-- `LieAlgebra.ad` commutes with `semisimplePart`. -/
@[simp, grind =] theorem semisimplePart_ad (f : End K V) :
    semisimplePart (LieAlgebra.ad K (End K V) f) = LieAlgebra.ad K (End K V) (semisimplePart f) :=
  (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).ad.semisimplePart_eq

/-- `LieAlgebra.ad K (End K V) (nilpotentPart f)` lies in `K[LieAlgebra.ad K (End K V) f]`. -/
theorem ad_nilpotentPart_mem_adjoin (f : End K V) :
    LieAlgebra.ad K (End K V) (nilpotentPart f) ∈
      Algebra.adjoin K {LieAlgebra.ad K (End K V) f} :=
  nilpotentPart_ad f ▸ nilpotentPart_mem_adjoin _

/-- `LieAlgebra.ad K (End K V) (semisimplePart f)` lies in `K[LieAlgebra.ad K (End K V) f]`. -/
theorem ad_semisimplePart_mem_adjoin (f : End K V) :
    LieAlgebra.ad K (End K V) (semisimplePart f) ∈
      Algebra.adjoin K {LieAlgebra.ad K (End K V) f} :=
  semisimplePart_ad f ▸ semisimplePart_mem_adjoin _

end AdjointPerfectField

/-! ### 5. Commuting endomorphisms and scalar extension -/

section CommutingPerfectField
variable {K V : Type*} [Field K] [PerfectField K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- If `f` and `g` commute, then `nilpotentPart f` and `nilpotentPart g` commute. -/
theorem commute_nilpotentPart_nilpotentPart_of_commute {f g : End K V} (hfg : Commute f g) :
    Commute (nilpotentPart f) (nilpotentPart g) :=
  (commute_nilpotentPart_of_commute (commute_nilpotentPart_of_commute hfg).symm).symm

/-- If `f` and `g` commute, then `nilpotentPart f` and `semisimplePart g` commute. -/
theorem commute_nilpotentPart_semisimplePart_of_commute {f g : End K V} (hfg : Commute f g) :
    Commute (nilpotentPart f) (semisimplePart g) :=
  (commute_semisimplePart_of_commute (commute_nilpotentPart_of_commute hfg).symm).symm

/-- If `f` and `g` commute, then `semisimplePart f` and `nilpotentPart g` commute. -/
theorem commute_semisimplePart_nilpotentPart_of_commute {f g : End K V} (hfg : Commute f g) :
    Commute (semisimplePart f) (nilpotentPart g) :=
  (commute_nilpotentPart_of_commute (commute_semisimplePart_of_commute hfg).symm).symm

/-- If `f` and `g` commute, then `semisimplePart f` and `semisimplePart g` commute. -/
theorem commute_semisimplePart_semisimplePart_of_commute {f g : End K V} (hfg : Commute f g) :
    Commute (semisimplePart f) (semisimplePart g) :=
  (commute_semisimplePart_of_commute (commute_semisimplePart_of_commute hfg).symm).symm

private lemma isAdditiveJordanDecomposition_add_of_commute {f g : End K V} (hfg : Commute f g) :
    IsAdditiveJordanDecomposition (f + g)
      (nilpotentPart f + nilpotentPart g) (semisimplePart f + semisimplePart g) :=
  isAdditiveJordanDecomposition_add_of_commute_parts
    (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f)
    (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart g)
    (commute_nilpotentPart_nilpotentPart_of_commute hfg)
    (commute_nilpotentPart_semisimplePart_of_commute hfg)
    (commute_semisimplePart_nilpotentPart_of_commute hfg)
    (commute_semisimplePart_semisimplePart_of_commute hfg)

/-- Semisimple part of a sum of commuting endomorphisms. -/
theorem semisimplePart_add_of_commute {f g : End K V} (hfg : Commute f g) :
    semisimplePart (f + g) = semisimplePart f + semisimplePart g :=
  (isAdditiveJordanDecomposition_add_of_commute hfg).semisimplePart_eq

/-- Nilpotent part of a sum of commuting endomorphisms. -/
theorem nilpotentPart_add_of_commute {f g : End K V} (hfg : Commute f g) :
    nilpotentPart (f + g) = nilpotentPart f + nilpotentPart g :=
  (isAdditiveJordanDecomposition_add_of_commute hfg).nilpotentPart_eq

/-- Semisimple part of a difference of commuting endomorphisms. -/
theorem semisimplePart_sub_of_commute {f g : End K V} (hfg : Commute f g) :
    semisimplePart (f - g) = semisimplePart f - semisimplePart g := by
  rw [sub_eq_add_neg, semisimplePart_add_of_commute hfg.neg_right, semisimplePart_neg,
    ← sub_eq_add_neg]

/-- Nilpotent part of a difference of commuting endomorphisms. -/
theorem nilpotentPart_sub_of_commute {f g : End K V} (hfg : Commute f g) :
    nilpotentPart (f - g) = nilpotentPart f - nilpotentPart g := by
  rw [sub_eq_add_neg, nilpotentPart_add_of_commute hfg.neg_right, nilpotentPart_neg,
    ← sub_eq_add_neg]

private lemma isAdditiveJordanDecomposition_mul_of_commute {f g : End K V} (hfg : Commute f g) :
    IsAdditiveJordanDecomposition (f * g)
      (nilpotentPart f * semisimplePart g + semisimplePart f * nilpotentPart g +
        nilpotentPart f * nilpotentPart g)
      (semisimplePart f * semisimplePart g) :=
  isAdditiveJordanDecomposition_mul_of_commute_parts
    (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f)
    (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart g)
    (commute_nilpotentPart_nilpotentPart_of_commute hfg)
    (commute_nilpotentPart_semisimplePart_of_commute hfg)
    (commute_semisimplePart_nilpotentPart_of_commute hfg)
    (commute_semisimplePart_semisimplePart_of_commute hfg)

/-- Semisimple part of a product of commuting endomorphisms. -/
theorem semisimplePart_mul_of_commute {f g : End K V} (hfg : Commute f g) :
    semisimplePart (f * g) = semisimplePart f * semisimplePart g :=
  (isAdditiveJordanDecomposition_mul_of_commute hfg).semisimplePart_eq

/-- Nilpotent part of a product of commuting endomorphisms. -/
theorem nilpotentPart_mul_of_commute {f g : End K V} (hfg : Commute f g) :
    nilpotentPart (f * g) = nilpotentPart f * semisimplePart g +
      semisimplePart f * nilpotentPart g + nilpotentPart f * nilpotentPart g :=
  (isAdditiveJordanDecomposition_mul_of_commute hfg).nilpotentPart_eq

/-- For every natural exponent `k : ℕ`, `semisimplePart (f ^ k) = semisimplePart f ^ k`. -/
@[simp, grind =] theorem semisimplePart_pow (f : End K V) (k : ℕ) :
    semisimplePart (f ^ k) = semisimplePart f ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', semisimplePart_mul_of_commute (Commute.pow_right (Commute.refl f) k),
      ih]

/-- Binomial formula for `nilpotentPart (f ^ k)` for every `k : ℕ` (`0` at `k = 0`). -/
theorem nilpotentPart_pow (f : End K V) (k : ℕ) :
    nilpotentPart (f ^ k) =
      ∑ j ∈ Finset.Icc 1 k, k.choose j • (nilpotentPart f ^ j * semisimplePart f ^ (k - j)) := by
  have hbinom := (commute_nilpotentPart_semisimplePart f).add_pow k
  rw [nilpotentPart_add_semisimplePart] at hbinom
  have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 k)] at hbinom
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one] at hbinom
  rw [← sub_semisimplePart_eq_nilpotentPart (f ^ k), semisimplePart_pow, hbinom,
    add_sub_cancel_left]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← (Nat.cast_commute (k.choose j) (nilpotentPart f ^ j * semisimplePart f ^ (k - j))).eq,
      nsmul_eq_mul]

end CommutingPerfectField

section ScalarExtension

/-- Extending the value field along `ι : K →ₐ[R] L` from a perfect field `K` to an arbitrary field
`L` preserves semisimplicity of endomorphisms on `K ⊗[R] M`. -/
theorem IsSemisimple.mapValue {R K L M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Field K] [PerfectField K] [Algebra R K] [Field L] [Algebra R L]
    [FiniteDimensional K (K ⊗[R] M)] {φ : End K (K ⊗[R] M)} (hφ : φ.IsSemisimple)
    (ι : K →ₐ[R] L) :
    (_root_.Module.End.mapValue ι φ).IsSemisimple := by
  have hsep := PerfectField.separable_iff_squarefree.mpr hφ.minpoly_squarefree
  refine isSemisimple_of_squarefree_aeval_eq_zero (p := (minpoly K φ).map ι.toRingHom)
    (hsep.map (f := ι.toRingHom)).squarefree ?_
  rw [← mapValue_aeval, minpoly.aeval K φ, mapValue_zero]

/-- Extending scalars from a perfect field `K` to an arbitrary field `L` preserves semisimplicity
of finite-dimensional endomorphisms. -/
theorem IsSemisimple.baseChange {K V : Type*} (L : Type*) [Field K] [PerfectField K]
    [Field L] [Algebra K L] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {s : End K V} (hs : s.IsSemisimple) : IsSemisimple (s.baseChange L) := by
  have hsep := PerfectField.separable_iff_squarefree.mpr hs.minpoly_squarefree
  refine isSemisimple_of_squarefree_aeval_eq_zero (p := (minpoly K s).map (algebraMap K L))
    (hsep.map (f := algebraMap K L)).squarefree ?_
  have hcomp : (algebraMap L (End L (L ⊗[K] V))).comp (algebraMap K L) =
      (_root_.Module.End.baseChangeHom K L V).toRingHom.comp (algebraMap K (End K V)) :=
    RingHom.ext fun c ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply K L]
      exact ((_root_.Module.End.baseChangeHom K L V).commutes c).symm
  have haev := (Polynomial.map_aeval_eq_aeval_map hcomp (minpoly K s) s).symm
  rwa [minpoly.aeval K s, map_zero] at haev

/-- Transporting along `ι : K →ₐ[R] L` from a perfect field `K` to any field `L` preserves additive
Jordan–Chevalley decompositions. -/
theorem IsAdditiveJordanDecomposition.mapValue {R K L M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [Field K] [PerfectField K] [Algebra R K]
    [Field L] [Algebra R L] [FiniteDimensional K (K ⊗[R] M)]
    {φ n s : End K (K ⊗[R] M)} (h : IsAdditiveJordanDecomposition φ n s) (ι : K →ₐ[R] L) :
    IsAdditiveJordanDecomposition (_root_.Module.End.mapValue ι φ)
      (_root_.Module.End.mapValue ι n) (_root_.Module.End.mapValue ι s) :=
  (isAdditiveJordanDecomposition_def _ _ _).mpr
    ⟨by simpa only [mapValueRingHom_apply] using h.isNilpotent.map (mapValueRingHom ι),
      IsSemisimple.mapValue h.isSemisimple ι,
      by simpa only [mapValueRingHom_apply] using h.commute.map (mapValueRingHom ι),
      by rw [h.eq_add, mapValue_add]⟩

/-- Scalar extension from a perfect field `K` to any field `L` preserves additive Jordan–Chevalley
decompositions. -/
theorem IsAdditiveJordanDecomposition.baseChange {K V : Type*} (L : Type*) [Field K]
    [PerfectField K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {f n s : End K V} (h : IsAdditiveJordanDecomposition f n s) :
    IsAdditiveJordanDecomposition (f.baseChange L) (n.baseChange L) (s.baseChange L) :=
  (isAdditiveJordanDecomposition_def _ _ _).mpr
    ⟨h.isNilpotent.map (_root_.Module.End.baseChangeHom K L V),
      IsSemisimple.baseChange L h.isSemisimple,
      h.commute.map (_root_.Module.End.baseChangeHom K L V),
      by rw [h.eq_add, _root_.LinearMap.baseChange_add]⟩

end ScalarExtension

section MapValuePerfectFields
variable {R K L M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [Field K] [PerfectField K] [Algebra R K] [Field L] [PerfectField L] [Algebra R L]
  [FiniteDimensional K (K ⊗[R] M)] [FiniteDimensional L (L ⊗[R] M)]

@[simp, grind =] theorem jordanDecomposition_mapValue (ι : K →ₐ[R] L) (φ : End K (K ⊗[R] M)) :
    jordanDecomposition (_root_.Module.End.mapValue ι φ) =
      (_root_.Module.End.mapValue ι (nilpotentPart φ),
        _root_.Module.End.mapValue ι (semisimplePart φ)) :=
  ((eq_jordanDecomposition_iff _ _ _).mpr <|
    (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart φ).mapValue ι).symm

/-- Between perfect fields `K` and `L`, `nilpotentPart` commutes with `mapValue`. -/
@[simp, grind =] theorem nilpotentPart_mapValue (ι : K →ₐ[R] L) (φ : End K (K ⊗[R] M)) :
    nilpotentPart (_root_.Module.End.mapValue ι φ) =
      _root_.Module.End.mapValue ι (nilpotentPart φ) :=
  ((isAdditiveJordanDecomposition_nilpotentPart_semisimplePart φ).mapValue ι).nilpotentPart_eq

/-- Between perfect fields `K` and `L`, `semisimplePart` commutes with `mapValue`. -/
@[simp, grind =] theorem semisimplePart_mapValue (ι : K →ₐ[R] L) (φ : End K (K ⊗[R] M)) :
    semisimplePart (_root_.Module.End.mapValue ι φ) =
      _root_.Module.End.mapValue ι (semisimplePart φ) :=
  ((isAdditiveJordanDecomposition_nilpotentPart_semisimplePart φ).mapValue ι).semisimplePart_eq

end MapValuePerfectFields

section BaseChangePerfectFields
variable {K V : Type*} (L : Type*) [Field K] [PerfectField K] [Field L] [PerfectField L]
  [Algebra K L] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

@[simp, grind =] theorem jordanDecomposition_baseChange (f : End K V) :
    jordanDecomposition (f.baseChange L) =
      ((nilpotentPart f).baseChange L, (semisimplePart f).baseChange L) :=
  ((eq_jordanDecomposition_iff _ _ _).mpr <|
    (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).baseChange L).symm

/-- Between perfect fields `K` and `L`, `nilpotentPart` commutes with `baseChange`. -/
@[simp, grind =] theorem nilpotentPart_baseChange (f : End K V) :
    nilpotentPart (f.baseChange L) = (nilpotentPart f).baseChange L :=
  ((isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).baseChange L).nilpotentPart_eq

/-- Between perfect fields `K` and `L`, `semisimplePart` commutes with `baseChange`. -/
@[simp, grind =] theorem semisimplePart_baseChange (f : End K V) :
    semisimplePart (f.baseChange L) = (semisimplePart f).baseChange L :=
  ((isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).baseChange L).semisimplePart_eq

end BaseChangePerfectFields

/-! ### 6. Internal Hom commutator and derivation compatibility -/

section IntertwiningCommutatorRing
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The **intertwining commutator operator** `D_{f, g}` on `M →ₗ[R] N`, sending `φ` to
`g ∘ₗ φ - φ ∘ₗ f`. Its kernel consists of all `R`-linear maps intertwining `f` and `g`. -/
@[expose] def intertwiningCommutator (f : End R M) (g : End R N) : End R (M →ₗ[R] N) :=
  g.compRight R - f.lcomp R N

/-- Definitional unfolding of `PaperLib.Module.End.intertwiningCommutator`. -/
theorem intertwiningCommutator_def (f : End R M) (g : End R N) :
    intertwiningCommutator f g = g.compRight R - f.lcomp R N := rfl

@[simp, grind =]
theorem intertwiningCommutator_apply (f : End R M) (g : End R N) (φ : M →ₗ[R] N) :
    intertwiningCommutator f g φ = g ∘ₗ φ - φ ∘ₗ f := rfl

/-- `φ : M →ₗ[R] N` lies in the kernel of `intertwiningCommutator f g` if and only if
`φ ∘ₗ f = g ∘ₗ φ`. -/
@[grind =] theorem mem_ker_intertwiningCommutator_iff {f : End R M} {g : End R N} {φ : M →ₗ[R] N} :
    φ ∈ _root_.LinearMap.ker (intertwiningCommutator f g) ↔ φ ∘ₗ f = g ∘ₗ φ := by
  rw [_root_.LinearMap.mem_ker, intertwiningCommutator_apply, sub_eq_zero, eq_comm]

private lemma dualTensorHom_comp_kroneckerSum (f : End R M) (g : End R N) :
    dualTensorHom R M N ∘ₗ kroneckerSum (-f.dualMap) g =
      intertwiningCommutator f g ∘ₗ dualTensorHom R M N :=
  TensorProduct.ext' fun _ _ ↦ _root_.LinearMap.ext fun _ ↦ by
    simp [kroneckerSum_tmul, sub_eq_add_neg, add_comm]

end IntertwiningCommutatorRing

section IntertwiningCommutatorPerfectField
variable {K V W : Type*} [Field K] [PerfectField K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- `intertwiningCommutator` commutes with `nilpotentPart`. -/
@[simp, grind =] theorem nilpotentPart_intertwiningCommutator (f : End K V) (g : End K W) :
    nilpotentPart (intertwiningCommutator f g) =
      intertwiningCommutator (nilpotentPart f) (nilpotentPart g) := by
  have hinter := comp_nilpotentPart_eq_of_comp_eq
    (V := Module.Dual K V ⊗[K] W) (W := V →ₗ[K] W)
    (f := kroneckerSum (-f.dualMap) g) (g := intertwiningCommutator f g)
    (φ := dualTensorHom K V W) (dualTensorHom_comp_kroneckerSum f g)
  rw [nilpotentPart_kroneckerSum, nilpotentPart_neg, nilpotentPart_dualMap,
    dualTensorHom_comp_kroneckerSum] at hinter
  exact (_root_.LinearMap.cancel_right (dualTensorHomEquiv K V W).surjective).mp hinter.symm

/-- `intertwiningCommutator` commutes with `semisimplePart`. -/
@[simp, grind =] theorem semisimplePart_intertwiningCommutator (f : End K V) (g : End K W) :
    semisimplePart (intertwiningCommutator f g) =
      intertwiningCommutator (semisimplePart f) (semisimplePart g) := by
  have hinter := comp_semisimplePart_eq_of_comp_eq
    (V := Module.Dual K V ⊗[K] W) (W := V →ₗ[K] W)
    (f := kroneckerSum (-f.dualMap) g) (g := intertwiningCommutator f g)
    (φ := dualTensorHom K V W) (dualTensorHom_comp_kroneckerSum f g)
  rw [semisimplePart_kroneckerSum, semisimplePart_neg, semisimplePart_dualMap,
    dualTensorHom_comp_kroneckerSum] at hinter
  exact (_root_.LinearMap.cancel_right (dualTensorHomEquiv K V W).surjective).mp hinter.symm

/-- `ker (intertwiningCommutator f g)` is the intersection of the intertwiner spaces of the
canonical nilpotent and semisimple parts. -/
theorem ker_intertwiningCommutator_eq_inf (f : End K V) (g : End K W) :
    _root_.LinearMap.ker (intertwiningCommutator f g) =
      _root_.LinearMap.ker (intertwiningCommutator (nilpotentPart f) (nilpotentPart g)) ⊓
        _root_.LinearMap.ker (intertwiningCommutator (semisimplePart f) (semisimplePart g)) := by
  ext φ; simp only [Submodule.mem_inf, mem_ker_intertwiningCommutator_iff]
  refine ⟨fun h ↦ ⟨comp_nilpotentPart_eq_of_comp_eq h, comp_semisimplePart_eq_of_comp_eq h⟩,
    fun ⟨hn, hs⟩ ↦ ?_⟩
  rw [← nilpotentPart_add_semisimplePart f, ← nilpotentPart_add_semisimplePart g,
    _root_.LinearMap.comp_add, _root_.LinearMap.add_comp, hn, hs]

end IntertwiningCommutatorPerfectField

section BilinearHelper
variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

private lemma lift_comp_kroneckerSum_of_leibniz (B : M →ₗ[R] M →ₗ[R] M) {δ : End R M}
    (hδ : ∀ x y : M, δ (B x y) = B (δ x) y + B x (δ y)) :
    TensorProduct.lift B ∘ₗ kroneckerSum δ δ = δ ∘ₗ TensorProduct.lift B :=
  TensorProduct.ext' fun x y ↦ by simp [hδ x y]

end BilinearHelper

section BilinearDerivations
variable {K V : Type*} [Field K] [PerfectField K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- If `δ : End K V` satisfies the Leibniz rule for `B : V →ₗ[K] V →ₗ[K] V` on a
finite-dimensional space over a perfect field, then so does `nilpotentPart δ`. -/
theorem nilpotentPart_map_bilinear_of_leibniz (B : V →ₗ[K] V →ₗ[K] V) {δ : End K V}
    (hδ : ∀ x y : V, δ (B x y) = B (δ x) y + B x (δ y)) (x y : V) :
    nilpotentPart δ (B x y) = B (nilpotentPart δ x) y + B x (nilpotentPart δ y) := by
  have hcomp := comp_nilpotentPart_eq_of_comp_eq (f := kroneckerSum δ δ) (g := δ)
    (lift_comp_kroneckerSum_of_leibniz B hδ)
  rw [nilpotentPart_kroneckerSum] at hcomp
  simpa using (_root_.LinearMap.congr_fun hcomp (x ⊗ₜ[K] y)).symm

/-- If `δ : End K V` satisfies the Leibniz rule for `B : V →ₗ[K] V →ₗ[K] V` on a
finite-dimensional space over a perfect field, then so does `semisimplePart δ`. -/
theorem semisimplePart_map_bilinear_of_leibniz (B : V →ₗ[K] V →ₗ[K] V) {δ : End K V}
    (hδ : ∀ x y : V, δ (B x y) = B (δ x) y + B x (δ y)) (x y : V) :
    semisimplePart δ (B x y) = B (semisimplePart δ x) y + B x (semisimplePart δ y) := by
  have hcomp := comp_semisimplePart_eq_of_comp_eq (f := kroneckerSum δ δ) (g := δ)
    (lift_comp_kroneckerSum_of_leibniz B hδ)
  rw [semisimplePart_kroneckerSum] at hcomp
  simpa using (_root_.LinearMap.congr_fun hcomp (x ⊗ₜ[K] y)).symm

end BilinearDerivations

section NonAssocAlgebraDerivations
variable {K A : Type*} [Field K] [PerfectField K] [NonUnitalNonAssocRing A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A] [FiniteDimensional K A]

/-- On any finite-dimensional (not necessarily associative or unital) `K`-algebra `A` over a perfect
field `K`, if `δ : End K A` is a `K`-linear derivation, then so is `nilpotentPart δ`. -/
theorem nilpotentPart_map_mul_of_leibniz {δ : End K A}
    (hδ : ∀ x y : A, δ (x * y) = δ x * y + x * δ y) (x y : A) :
    nilpotentPart δ (x * y) = nilpotentPart δ x * y + x * nilpotentPart δ y :=
  nilpotentPart_map_bilinear_of_leibniz (_root_.LinearMap.mul K A) hδ x y

/-- On any finite-dimensional (not necessarily associative or unital) `K`-algebra `A` over a perfect
field `K`, if `δ : End K A` is a `K`-linear derivation, then so is `semisimplePart δ`. -/
theorem semisimplePart_map_mul_of_leibniz {δ : End K A}
    (hδ : ∀ x y : A, δ (x * y) = δ x * y + x * δ y) (x y : A) :
    semisimplePart δ (x * y) = semisimplePart δ x * y + x * semisimplePart δ y :=
  semisimplePart_map_bilinear_of_leibniz (_root_.LinearMap.mul K A) hδ x y

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- If `δ : End K A` belongs to `TauCeti.derivationLieAlgebra K A` over a perfect field `K`, then
so does `nilpotentPart δ`. -/
theorem nilpotentPart_mem_derivationLieAlgebra {δ : End K A}
    (hδ : δ ∈ TauCeti.derivationLieAlgebra K A) :
    nilpotentPart δ ∈ TauCeti.derivationLieAlgebra K A :=
  TauCeti.mem_derivationLieAlgebra.mpr
    (nilpotentPart_map_mul_of_leibniz (TauCeti.mem_derivationLieAlgebra.mp hδ))

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- If `δ : End K A` belongs to `TauCeti.derivationLieAlgebra K A` over a perfect field `K`, then
so does `semisimplePart δ`. -/
theorem semisimplePart_mem_derivationLieAlgebra {δ : End K A}
    (hδ : δ ∈ TauCeti.derivationLieAlgebra K A) :
    semisimplePart δ ∈ TauCeti.derivationLieAlgebra K A :=
  TauCeti.mem_derivationLieAlgebra.mpr
    (semisimplePart_map_mul_of_leibniz (TauCeti.mem_derivationLieAlgebra.mp hδ))

end NonAssocAlgebraDerivations

/-! ### Non-vacuity witnesses on `ℚ × ℚ` -/

section RatWitnesses

/-- Non-vacuity witness: `kroneckerSum jordanBlockRat jordanBlockRat` on `(ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)`
has nonzero nilpotent part and nonzero semisimple part. -/
theorem kroneckerSum_jordanBlockRat_parts_ne_zero :
    nilpotentPart (kroneckerSum jordanBlockRat jordanBlockRat) ≠ 0 ∧
      semisimplePart (kroneckerSum jordanBlockRat jordanBlockRat) ≠ 0 := by
  rw [nilpotentPart_kroneckerSum, semisimplePart_kroneckerSum,
    isAdditiveJordanDecomposition_jordanBlockRat.nilpotentPart_eq,
    isAdditiveJordanDecomposition_jordanBlockRat.semisimplePart_eq]
  let P := (_root_.LinearMap.fst ℚ ℚ ℚ) ∘ₗ (TensorProduct.rid ℚ (ℚ × ℚ)).toLinearMap ∘ₗ
    (_root_.LinearMap.fst ℚ ℚ ℚ).lTensor (ℚ × ℚ)
  refine ⟨fun hn ↦ ?_, fun hs ↦ ?_⟩
  · have h := congrArg P (_root_.LinearMap.congr_fun hn ((0, 1) ⊗ₜ[ℚ] (1, 0)))
    simp only [P, kroneckerSum_tmul, jordanNilpotentRat_apply, _root_.LinearMap.zero_apply,
      map_add, map_zero, _root_.LinearMap.coe_comp, Function.comp_apply,
      _root_.LinearMap.lTensor_tmul, _root_.LinearMap.fst_apply, LinearEquiv.coe_toLinearMap,
      TensorProduct.rid_tmul] at h
    norm_num at h
  · have h := congrArg P (_root_.LinearMap.congr_fun hs ((1, 0) ⊗ₜ[ℚ] (1, 0)))
    simp only [P, kroneckerSum_tmul, jordanSemisimpleRat_apply, _root_.LinearMap.zero_apply,
      map_add, map_zero, _root_.LinearMap.coe_comp, Function.comp_apply,
      _root_.LinearMap.lTensor_tmul, _root_.LinearMap.fst_apply, LinearEquiv.coe_toLinearMap,
      TensorProduct.rid_tmul] at h
    norm_num at h

/-- Non-vacuity witness: `intertwiningCommutator 0 jordanBlockRat` on `End ℚ (ℚ × ℚ)` has nonzero
nilpotent part and nonzero semisimple part. -/
theorem intertwiningCommutator_zero_jordanBlockRat_parts_ne_zero :
    nilpotentPart (intertwiningCommutator (0 : End ℚ (ℚ × ℚ)) jordanBlockRat) ≠ 0 ∧
      semisimplePart (intertwiningCommutator (0 : End ℚ (ℚ × ℚ)) jordanBlockRat) ≠ 0 := by
  rw [nilpotentPart_intertwiningCommutator, semisimplePart_intertwiningCommutator,
    nilpotentPart_zero, semisimplePart_zero,
    isAdditiveJordanDecomposition_jordanBlockRat.nilpotentPart_eq,
    isAdditiveJordanDecomposition_jordanBlockRat.semisimplePart_eq]
  exact ⟨fun hn ↦ jordanNilpotentRat_ne_zero
      (by simpa using _root_.LinearMap.congr_fun hn _root_.LinearMap.id),
    fun hs ↦ jordanSemisimpleRat_ne_zero
      (by simpa using _root_.LinearMap.congr_fun hs _root_.LinearMap.id)⟩

end RatWitnesses
end Module.End

namespace Derivation

open _root_.Derivation
open _root_.Module (End)

section PerfectField
variable {K A : Type*} [Field K] [PerfectField K] [CommRing A] [Algebra K A]
  [FiniteDimensional K A]

/-- The canonical nilpotent part of `D : Derivation K A A`, bundled as a `Derivation K A A`. -/
@[expose] noncomputable def nilpotentPart (D : _root_.Derivation K A A) :
    _root_.Derivation K A A :=
  _root_.Derivation.mk' (Module.End.nilpotentPart D.toLinearMap) fun x y ↦ by
    have h := Module.End.nilpotentPart_map_mul_of_leibniz (δ := D.toLinearMap) (fun a b ↦ by
      simp only [_root_.Derivation.coeFn_coe, _root_.Derivation.leibniz, smul_eq_mul]
      ring) x y
    rw [h, smul_eq_mul, smul_eq_mul, mul_comm y, add_comm]

/-- The canonical semisimple part of `D : Derivation K A A`, bundled as a `Derivation K A A`. -/
@[expose] noncomputable def semisimplePart (D : _root_.Derivation K A A) :
    _root_.Derivation K A A :=
  _root_.Derivation.mk' (Module.End.semisimplePart D.toLinearMap) fun x y ↦ by
    have h := Module.End.semisimplePart_map_mul_of_leibniz (δ := D.toLinearMap) (fun a b ↦ by
      simp only [_root_.Derivation.coeFn_coe, _root_.Derivation.leibniz, smul_eq_mul]
      ring) x y
    rw [h, smul_eq_mul, smul_eq_mul, mul_comm y, add_comm]

@[simp, grind =] theorem toLinearMap_nilpotentPart (D : _root_.Derivation K A A) :
    (nilpotentPart D).toLinearMap = Module.End.nilpotentPart D.toLinearMap := (rfl)

@[simp, grind =] theorem toLinearMap_semisimplePart (D : _root_.Derivation K A A) :
    (semisimplePart D).toLinearMap = Module.End.semisimplePart D.toLinearMap := (rfl)

@[simp, grind =] theorem nilpotentPart_apply (D : _root_.Derivation K A A) (x : A) :
    nilpotentPart D x = Module.End.nilpotentPart D.toLinearMap x := (rfl)

@[simp, grind =] theorem semisimplePart_apply (D : _root_.Derivation K A A) (x : A) :
    semisimplePart D x = Module.End.semisimplePart D.toLinearMap x := (rfl)

@[simp, grind =] theorem nilpotentPart_add_semisimplePart (D : _root_.Derivation K A A) :
    nilpotentPart D + semisimplePart D = D :=
  ext fun x ↦ _root_.LinearMap.congr_fun
    (Module.End.nilpotentPart_add_semisimplePart D.toLinearMap) x

end PerfectField
end Derivation

namespace LieDerivation

open _root_.LieDerivation
open _root_.Module (End)

section PerfectField
variable {K L : Type*} [Field K] [PerfectField K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L]

/-- The canonical nilpotent part of `D : LieDerivation K L L`, bundled as a
`LieDerivation K L L`. -/
@[expose] noncomputable def nilpotentPart (D : _root_.LieDerivation K L L) :
    _root_.LieDerivation K L L where
  toLinearMap := Module.End.nilpotentPart D.toLinearMap
  leibniz' := TauCeti.leibniz_add_iff_leibniz_sub.mp
    (Module.End.nilpotentPart_map_bilinear_of_leibniz
      (_root_.LinearMap.mk₂ K (fun a b ↦ ⁅a, b⁆) add_lie smul_lie lie_add lie_smul)
      (TauCeti.leibniz_add_iff_leibniz_sub.mpr D.apply_lie_eq_sub))

/-- The canonical semisimple part of `D : LieDerivation K L L`, bundled as a
`LieDerivation K L L`. -/
@[expose] noncomputable def semisimplePart (D : _root_.LieDerivation K L L) :
    _root_.LieDerivation K L L where
  toLinearMap := Module.End.semisimplePart D.toLinearMap
  leibniz' := TauCeti.leibniz_add_iff_leibniz_sub.mp
    (Module.End.semisimplePart_map_bilinear_of_leibniz
      (_root_.LinearMap.mk₂ K (fun a b ↦ ⁅a, b⁆) add_lie smul_lie lie_add lie_smul)
      (TauCeti.leibniz_add_iff_leibniz_sub.mpr D.apply_lie_eq_sub))

@[simp, grind =] theorem toLinearMap_nilpotentPart (D : _root_.LieDerivation K L L) :
    (nilpotentPart D).toLinearMap = Module.End.nilpotentPart D.toLinearMap := (rfl)

@[simp, grind =] theorem toLinearMap_semisimplePart (D : _root_.LieDerivation K L L) :
    (semisimplePart D).toLinearMap = Module.End.semisimplePart D.toLinearMap := (rfl)

@[simp, grind =] theorem nilpotentPart_apply (D : _root_.LieDerivation K L L) (x : L) :
    nilpotentPart D x = Module.End.nilpotentPart D.toLinearMap x := (rfl)

@[simp, grind =] theorem semisimplePart_apply (D : _root_.LieDerivation K L L) (x : L) :
    semisimplePart D x = Module.End.semisimplePart D.toLinearMap x := (rfl)

@[simp, grind =] theorem nilpotentPart_add_semisimplePart (D : _root_.LieDerivation K L L) :
    nilpotentPart D + semisimplePart D = D :=
  ext fun x ↦ _root_.LinearMap.congr_fun
    (Module.End.nilpotentPart_add_semisimplePart D.toLinearMap) x

end PerfectField
end LieDerivation

end PaperLib
