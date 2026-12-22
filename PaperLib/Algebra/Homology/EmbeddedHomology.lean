module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.LinearAlgebra.Prod

/-!
# Infimum and Supremum Chain Complexes and Embedded Homology

Given a `ℤ`-indexed chain complex `C` of `R`-modules and an arbitrary graded family
`D: ∀ q: ℤ, Submodule R (C.X q)` of `R`-submodules (not assumed closed under the boundary map of
`C`), this module develops the homological algebra of the infimum and supremum chain complexes and
their embedded homology following S. Bressan, J. Li, S. Ren, and J. Wu, "The embedded homology of
hypergraphs and applications", *Asian Journal of Mathematics* 23(3) (2019), 479–500, Section 2:

- Differential-closed graded submodules (`ChainComplex.IsSubchain`), the degreewise infimum
  submodules `Inf_q(D, C) = D_q ⊓ d_q⁻¹(D_{q - 1})` (`ChainComplex.infSubmodule`), and the
  degreewise supremum submodules `Sup_q(D, C) = D_q ⊔ d_{q + 1}(D_{q + 1})`
  (`ChainComplex.supSubmodule`), together with their universal extremal characterizations as the
  largest subcomplex contained in `D` (`ChainComplex.le_infSubmodule_iff`) and the smallest
  subcomplex containing `D` (`ChainComplex.supSubmodule_le_iff`).
- The infimum and supremum chain complexes (`ChainComplex.infComplex`, `ChainComplex.supComplex`),
  their canonical monomorphic inclusions into `C` (`ChainComplex.infComplexIncl`,
  `ChainComplex.supComplexIncl`), and the canonical chain monomorphism
  `ChainComplex.infToSup C D: infComplex C D ⟶ supComplex C D`.
- The fundamental quasi-isomorphism theorem (`ChainComplex.instQuasiIsoInfToSup`,
  `ChainComplex.instIsIsoHomologyMapInfToSup`, `ChainComplex.infToSupHomologyEquiv`) showing that
  `ChainComplex.infToSup C D` induces isomorphisms on homology in every degree, and the resulting
  embedded homology modules (`ChainComplex.embeddedHomology`).
- Functoriality on submodule-preserving chain maps (`ChainComplex.infMap`, `ChainComplex.supMap`,
  `ChainComplex.embeddedHomologyMap`), preservation of monomorphisms, ambient independence along
  degreewise injective chain maps carrying `D` onto `D'`
  (`ChainComplex.isIso_infMap_of_injective_of_map_eq`,
  `ChainComplex.isIso_supMap_of_injective_of_map_eq`,
  `ChainComplex.ambientIndependenceHomologyEquiv`), and induced monoid/group actions and
  equivariance (`ChainComplex.infAction`, `ChainComplex.supAction`,
  `ChainComplex.embeddedHomologyAction`).
- A concrete three-term `ℤ`-chain complex witness (`ChainComplex.embeddedWitnessComplex`,
  `ChainComplex.embeddedWitnessSubmodule`) whose graded submodule is strictly neither differential
  closed nor equal to its infimum or supremum submodules, yet carries nontrivial embedded homology
  isomorphic to `ℤ` in degree `1` (`ChainComplex.embeddedWitnessHomologyOneEquiv`,
  `ChainComplex.nontrivial_embeddedHomology_embeddedWitness`).

All results hold over an arbitrary (not necessarily commutative) ring `R` under standard Lean
axioms.

## Main declarations

- `ChainComplex.IsSubchain`, `ChainComplex.infSubmodule`, `ChainComplex.supSubmodule`: subchain
  predicate and extremal graded submodules associated to `D`.
- `ChainComplex.le_infSubmodule_iff`, `ChainComplex.supSubmodule_le_iff`,
  `ChainComplex.infSubmodule_eq_self_iff`, `ChainComplex.supSubmodule_eq_self_iff`,
  `ChainComplex.infSubmodule_eq_supSubmodule_iff`: extremal universal properties and subchain
  criteria.
- `ChainComplex.infComplex`, `ChainComplex.supComplex`, `ChainComplex.infComplexIncl`,
  `ChainComplex.supComplexIncl`, `ChainComplex.infToSup`: infimum and supremum chain complexes and
  canonical inclusions.
- `ChainComplex.instQuasiIsoInfToSup`, `ChainComplex.instIsIsoHomologyMapInfToSup`,
  `ChainComplex.infToSupHomologyIso`, `ChainComplex.infToSupHomologyEquiv`,
  `ChainComplex.embeddedHomology`: canonical quasi-isomorphism between infimum and supremum chain
  complexes and embedded homology.
- `ChainComplex.infMap`, `ChainComplex.supMap`, `ChainComplex.embeddedHomologyMap`,
  `ChainComplex.isIso_infMap_of_injective_of_map_eq`,
  `ChainComplex.isIso_supMap_of_injective_of_map_eq`,
  `ChainComplex.ambientIndependenceHomologyEquiv`: functoriality and ambient independence.
- `ChainComplex.infAction`, `ChainComplex.supAction`, `ChainComplex.embeddedHomologyAction`:
  induced monoid actions and equivariance.
- `ChainComplex.embeddedWitnessComplex`, `ChainComplex.embeddedWitnessSubmodule`,
  `ChainComplex.embeddedWitnessHomologyOneEquiv`,
  `ChainComplex.nontrivial_embeddedHomology_embeddedWitness`: non-vacuity witness over `ℤ`.

## Source correspondence

- Literature reference: S. Bressan, J. Li, S. Ren, and J. Wu, "The embedded homology of hypergraphs
  and applications", *Asian J. Math.* 23(3) (2019), 479–500, Section 2.
- module overview.
- `ChainComplex.IsSubchain`,
  `ChainComplex.infSubmodule`, `ChainComplex.supSubmodule`.
- `ChainComplex.isSubchain_infSubmodule`,
  `ChainComplex.isSubchain_supSubmodule`, `ChainComplex.le_infSubmodule_iff`,
  `ChainComplex.supSubmodule_le_iff`, `ChainComplex.infSubmodule_eq_self_iff`,
  `ChainComplex.supSubmodule_eq_self_iff`, `ChainComplex.infSubmodule_eq_supSubmodule_iff`.
- `ChainComplex.infComplex`, `ChainComplex.supComplex`,
  `ChainComplex.infComplexIncl`, `ChainComplex.supComplexIncl`, `ChainComplex.infToSup`,
  `ChainComplex.embeddedHomology`.
- `ChainComplex.instQuasiIsoAtInfToSup`,
  `ChainComplex.instQuasiIsoInfToSup`, `ChainComplex.instIsIsoHomologyMapInfToSup`,
  `ChainComplex.infToSupHomologyIso`, `ChainComplex.infToSupHomologyEquiv`.
- `ChainComplex.infMap`, `ChainComplex.supMap`,
  `ChainComplex.embeddedHomologyMap`, `ChainComplex.infMap_comp_infToSup`,
  `ChainComplex.homologyMap_infMap_comp_infToSup`, `ChainComplex.mono_infMap`,
  `ChainComplex.mono_supMap`.
-
  `ChainComplex.isIso_infMap_of_injective_of_map_eq`,
  `ChainComplex.isIso_supMap_of_injective_of_map_eq`,
  `ChainComplex.isIso_embeddedHomologyMap_of_injective_of_map_eq`,
  `ChainComplex.ambientIndependenceHomologyEquiv`.
- `ChainComplex.infAction`,
  `ChainComplex.supAction`, `ChainComplex.embeddedHomologyAction`,
  `ChainComplex.infAction_comp_infToSup`, `ChainComplex.infAction_equivariant`,
  `ChainComplex.supAction_equivariant`, `ChainComplex.embeddedHomologyAction_equivariant`.
- `ChainComplex.embeddedWitnessComplex`,
  `ChainComplex.embeddedWitnessSubmodule`, `ChainComplex.not_isSubchain_embeddedWitnessSubmodule`,
  `ChainComplex.infSubmodule_embeddedWitness_ne`, `ChainComplex.supSubmodule_embeddedWitness_ne`,
  `ChainComplex.embeddedWitnessHomologyOneEquiv`,
  `ChainComplex.nontrivial_embeddedHomology_embeddedWitness`,
  `ChainComplex.exists_not_isSubchain_and_nontrivial_embeddedHomology`.

## References

* Shiquan Ren, *Topological persistence of configuration spaces and independence complexes for
  digraphs*, arXiv:2504.15126 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory Category Limits

namespace ChainComplex

universe v u w

section Submodules

variable {R : Type u} [Ring R]

private lemma d_d_apply (C : ChainComplex (ModuleCat.{v} R) ℤ) (i j k : ℤ) (x : C.X i) :
    (C.d j k).hom ((C.d i j).hom x) = 0 := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (C.d_comp_d i j k)) x
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] using h

private lemma shape_apply (C : ChainComplex (ModuleCat.{v} R) ℤ) (i j : ℤ)
    (hij : ¬ (ComplexShape.down ℤ).Rel i j) (x : C.X i) :
    (C.d i j).hom x = 0 := by
  rw [C.shape i j hij]
  rfl

/-- A graded family `S : ∀ q : ℤ, Submodule R (C.X q)` of submodules in a `ℤ`-indexed chain complex
`C` of `R`-modules is a *subchain* if each differential `(C.d q (q - 1)).hom` carries `S q` into
`S (q - 1)`. -/
def IsSubchain (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (S : ∀ q : ℤ, Submodule R (C.X q)) : Prop :=
  ∀ q : ℤ, (S q).map (C.d q (q - 1)).hom ≤ S (q - 1)

lemma isSubchain_def (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (S : ∀ q : ℤ, Submodule R (C.X q)) :
    IsSubchain C S = ∀ q : ℤ, (S q).map (C.d q (q - 1)).hom ≤ S (q - 1) :=
  rfl

/-- Elementwise characterization of `ChainComplex.IsSubchain`. -/
lemma isSubchain_iff {C : ChainComplex (ModuleCat.{v} R) ℤ}
    {S : ∀ q : ℤ, Submodule R (C.X q)} :
    IsSubchain C S ↔ ∀ q : ℤ, ∀ x ∈ S q, (C.d q (q - 1)).hom x ∈ S (q - 1) := by
  constructor
  · intro h q x hx
    exact h q (Submodule.mem_map_of_mem hx)
  · rintro h q _ ⟨x, hx, rfl⟩
    exact h q x hx

/-- If `S` is a subchain of `C`, the boundary map `(C.d q (q - 1)).hom` sends elements of `S q` into
`S (q - 1)`. -/
lemma IsSubchain.d_mem {C : ChainComplex (ModuleCat.{v} R) ℤ}
    {S : ∀ q : ℤ, Submodule R (C.X q)} (hS : IsSubchain C S) {q : ℤ} {x : C.X q}
    (hx : x ∈ S q) : (C.d q (q - 1)).hom x ∈ S (q - 1) :=
  isSubchain_iff.mp hS q x hx

/-- If `S` is a subchain of `C`, every morphism `(C.d i j).hom` (for arbitrary `i, j : ℤ`) sends
elements of `S i` into `S j`. -/
lemma IsSubchain.d_mem' {C : ChainComplex (ModuleCat.{v} R) ℤ}
    {S : ∀ q : ℤ, Submodule R (C.X q)} (hS : IsSubchain C S) {i j : ℤ} {x : C.X i}
    (hx : x ∈ S i) : (C.d i j).hom x ∈ S j := by
  by_cases hij : j = i - 1
  · subst hij
    exact hS.d_mem hx
  · have hrel : ¬ (ComplexShape.down ℤ).Rel i j := by
      simp only [ComplexShape.down_Rel]
      omega
    rw [shape_apply C i j hrel x]
    exact (S j).zero_mem

/-- The degree-`q` *infimum submodule* `D q ⊓ (D (q - 1)).comap (C.d q (q - 1)).hom` of a graded
submodule `D` in a chain complex `C`. -/
def infSubmodule (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) : Submodule R (C.X q) :=
  D q ⊓ (D (q - 1)).comap (C.d q (q - 1)).hom

lemma infSubmodule_def (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) :
    infSubmodule C D q = D q ⊓ (D (q - 1)).comap (C.d q (q - 1)).hom :=
  rfl

@[simp, grind =]
lemma mem_infSubmodule_iff {C : ChainComplex (ModuleCat.{v} R) ℤ}
    {D : ∀ q : ℤ, Submodule R (C.X q)} {q : ℤ} {x : C.X q} :
    x ∈ infSubmodule C D q ↔ x ∈ D q ∧ (C.d q (q - 1)).hom x ∈ D (q - 1) :=
  Iff.rfl

/-- Every degree of `infSubmodule C D` is contained in `D`. -/
lemma infSubmodule_le (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) :
    infSubmodule C D q ≤ D q :=
  inf_le_left

/-- Monotonicity of `infSubmodule C` with respect to degreewise inclusion of graded submodules. -/
lemma infSubmodule_mono {C : ChainComplex (ModuleCat.{v} R) ℤ}
    {D₁ D₂ : ∀ q : ℤ, Submodule R (C.X q)} (h : ∀ q : ℤ, D₁ q ≤ D₂ q) (q : ℤ) :
    infSubmodule C D₁ q ≤ infSubmodule C D₂ q :=
  inf_le_inf (h q) (Submodule.comap_mono (h (q - 1)))

/-- The degree-`q` *supremum submodule* `D q ⊔ (D (q + 1)).map (C.d (q + 1) q).hom` of a graded
submodule `D` in a chain complex `C`. -/
def supSubmodule (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) : Submodule R (C.X q) :=
  D q ⊔ (D (q + 1)).map (C.d (q + 1) q).hom

lemma supSubmodule_def (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) :
    supSubmodule C D q = D q ⊔ (D (q + 1)).map (C.d (q + 1) q).hom :=
  rfl

@[simp, grind =]
lemma mem_supSubmodule_iff {C : ChainComplex (ModuleCat.{v} R) ℤ}
    {D : ∀ q : ℤ, Submodule R (C.X q)} {q : ℤ} {x : C.X q} :
    x ∈ supSubmodule C D q ↔
      ∃ a ∈ D q, ∃ b ∈ D (q + 1), a + (C.d (q + 1) q).hom b = x := by
  simp only [supSubmodule, Submodule.mem_sup, Submodule.mem_map]
  constructor
  · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩

/-- `D q` is contained in `supSubmodule C D q` in every degree `q`. -/
lemma le_supSubmodule (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) :
    D q ≤ supSubmodule C D q :=
  le_sup_left

/-- The boundary image `(D (q + 1)).map (C.d (q + 1) q).hom` is contained in
`supSubmodule C D q`. -/
lemma map_d_le_supSubmodule (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) :
    (D (q + 1)).map (C.d (q + 1) q).hom ≤ supSubmodule C D q :=
  le_sup_right

/-- `infSubmodule C D q` is contained in `supSubmodule C D q` in every degree `q`. -/
lemma infSubmodule_le_supSubmodule (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) :
    infSubmodule C D q ≤ supSubmodule C D q :=
  (infSubmodule_le C D q).trans (le_supSubmodule C D q)

/-- Monotonicity of `supSubmodule C` with respect to degreewise inclusion of graded submodules. -/
lemma supSubmodule_mono {C : ChainComplex (ModuleCat.{v} R) ℤ}
    {D₁ D₂ : ∀ q : ℤ, Submodule R (C.X q)} (h : ∀ q : ℤ, D₁ q ≤ D₂ q) (q : ℤ) :
    supSubmodule C D₁ q ≤ supSubmodule C D₂ q :=
  sup_le_sup (h q) (Submodule.map_mono (h (q + 1)))

/-- The infimum graded submodule `infSubmodule C D` is closed under the differentials of `C`. -/
theorem isSubchain_infSubmodule (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) :
    IsSubchain C (infSubmodule C D) := by
  rw [isSubchain_iff]
  intro q x hx
  obtain ⟨_, hdx⟩ := mem_infSubmodule_iff.mp hx
  rw [mem_infSubmodule_iff, d_d_apply C q (q - 1) (q - 1 - 1) x]
  exact ⟨hdx, (D (q - 1 - 1)).zero_mem⟩

/-- The supremum graded submodule `supSubmodule C D` is closed under the differentials of `C`. -/
theorem isSubchain_supSubmodule (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) :
    IsSubchain C (supSubmodule C D) := by
  rw [isSubchain_iff]
  intro q x hx
  obtain ⟨a, ha, b, _, rfl⟩ := mem_supSubmodule_iff.mp hx
  rw [map_add, d_d_apply C (q + 1) q (q - 1) b, add_zero, mem_supSubmodule_iff]
  refine ⟨0, (D (q - 1)).zero_mem, ?_⟩
  have hq : q - 1 + 1 = q := sub_add_cancel q 1
  rw [hq]
  exact ⟨a, ha, zero_add _⟩

/-- Universal largest-subchain property of `infSubmodule`: a subchain `S` is degreewise contained in
`D` if and only if it is degreewise contained in `infSubmodule C D`. -/
theorem le_infSubmodule_iff {C : ChainComplex (ModuleCat.{v} R) ℤ}
    {D S : ∀ q : ℤ, Submodule R (C.X q)} (hS : IsSubchain C S) :
    (∀ q : ℤ, S q ≤ D q) ↔ ∀ q : ℤ, S q ≤ infSubmodule C D q := by
  constructor
  · intro h q x hx
    exact ⟨h q hx, h (q - 1) (hS.d_mem hx)⟩
  · intro h q
    exact (h q).trans (infSubmodule_le C D q)

/-- Universal smallest-subchain property of `supSubmodule`: a subchain `S` degreewise contains `D`
if and only if it degreewise contains `supSubmodule C D`. -/
theorem supSubmodule_le_iff {C : ChainComplex (ModuleCat.{v} R) ℤ}
    {D S : ∀ q : ℤ, Submodule R (C.X q)} (hS : IsSubchain C S) :
    (∀ q : ℤ, D q ≤ S q) ↔ ∀ q : ℤ, supSubmodule C D q ≤ S q := by
  constructor
  · intro h q
    refine sup_le (h q) ?_
    have h2 := hS (q + 1)
    rw [add_sub_cancel_right] at h2
    exact (Submodule.map_mono (h (q + 1))).trans h2
  · intro h q
    exact (le_supSubmodule C D q).trans (h q)

/-- `infSubmodule C D` coincides with `D` if and only if `D` is a subchain of `C`. -/
theorem infSubmodule_eq_self_iff {C : ChainComplex (ModuleCat.{v} R) ℤ}
    {D : ∀ q : ℤ, Submodule R (C.X q)} :
    infSubmodule C D = D ↔ IsSubchain C D := by
  constructor
  · intro h
    rw [← h]
    exact isSubchain_infSubmodule C D
  · intro hD
    ext q x
    simp only [mem_infSubmodule_iff, and_iff_left_iff_imp]
    exact fun hx ↦ hD.d_mem hx

/-- `supSubmodule C D` coincides with `D` if and only if `D` is a subchain of `C`. -/
theorem supSubmodule_eq_self_iff {C : ChainComplex (ModuleCat.{v} R) ℤ}
    {D : ∀ q : ℤ, Submodule R (C.X q)} :
    supSubmodule C D = D ↔ IsSubchain C D := by
  constructor
  · intro h
    rw [← h]
    exact isSubchain_supSubmodule C D
  · intro hD
    funext q
    exact le_antisymm ((supSubmodule_le_iff hD).mp (fun _ ↦ le_rfl) q) (le_supSubmodule C D q)

/-- `infSubmodule C D` and `supSubmodule C D` coincide if and only if `D` is a subchain of `C`. -/
theorem infSubmodule_eq_supSubmodule_iff {C : ChainComplex (ModuleCat.{v} R) ℤ}
    {D : ∀ q : ℤ, Submodule R (C.X q)} :
    infSubmodule C D = supSubmodule C D ↔ IsSubchain C D := by
  constructor
  · intro h
    rw [← infSubmodule_eq_self_iff]
    funext q
    refine le_antisymm (infSubmodule_le C D q) ?_
    have hq : infSubmodule C D q = supSubmodule C D q := congrFun h q
    rw [hq]
    exact le_supSubmodule C D q
  · intro hD
    rw [infSubmodule_eq_self_iff.mpr hD, supSubmodule_eq_self_iff.mpr hD]

@[simp]
lemma infSubmodule_infSubmodule (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) :
    infSubmodule C (infSubmodule C D) = infSubmodule C D :=
  infSubmodule_eq_self_iff.mpr (isSubchain_infSubmodule C D)

@[simp]
lemma supSubmodule_supSubmodule (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) :
    supSubmodule C (supSubmodule C D) = supSubmodule C D :=
  supSubmodule_eq_self_iff.mpr (isSubchain_supSubmodule C D)

end Submodules

section ComplexesAndQuasiIso

variable {R : Type u} [Ring R]

/-- The *infimum chain complex* `Inf_•(D, C)` of a graded submodule `D` of `C`, with degree-`q`
object `ModuleCat.of R (infSubmodule C D q)` and differentials restricted from `C`. -/
@[implicit_reducible]
def infComplex (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) : ChainComplex (ModuleCat.{v} R) ℤ where
  X q := ModuleCat.of R (infSubmodule C D q)
  d i j := ModuleCat.ofHom (((C.d i j).hom.domRestrict (infSubmodule C D i)).codRestrict
    (infSubmodule C D j) fun x ↦ (isSubchain_infSubmodule C D).d_mem' x.property)
  shape i j hij := by
    ext x
    exact shape_apply C i j hij x.val
  d_comp_d' i j k _ _ := by
    ext x
    exact d_d_apply C i j k x.val

lemma infComplex_X (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) :
    (infComplex C D).X q = ModuleCat.of R (infSubmodule C D q) :=
  rfl

@[simp, grind =]
lemma infComplex_d_coe (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (i j : ℤ) (x : (infComplex C D).X i) :
    (((infComplex C D).d i j).hom x).val = (C.d i j).hom x.val :=
  rfl

/-- The *supremum chain complex* `Sup_•(D, C)` of a graded submodule `D` of `C`, with degree-`q`
object `ModuleCat.of R (supSubmodule C D q)` and differentials restricted from `C`. -/
@[implicit_reducible]
def supComplex (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) : ChainComplex (ModuleCat.{v} R) ℤ where
  X q := ModuleCat.of R (supSubmodule C D q)
  d i j := ModuleCat.ofHom (((C.d i j).hom.domRestrict (supSubmodule C D i)).codRestrict
    (supSubmodule C D j) fun x ↦ (isSubchain_supSubmodule C D).d_mem' x.property)
  shape i j hij := by
    ext x
    exact shape_apply C i j hij x.val
  d_comp_d' i j k _ _ := by
    ext x
    exact d_d_apply C i j k x.val

lemma supComplex_X (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) :
    (supComplex C D).X q = ModuleCat.of R (supSubmodule C D q) :=
  rfl

@[simp, grind =]
lemma supComplex_d_coe (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (i j : ℤ) (x : (supComplex C D).X i) :
    (((supComplex C D).d i j).hom x).val = (C.d i j).hom x.val :=
  rfl

/-- Canonical chain inclusion `infComplex C D ⟶ C`. -/
@[implicit_reducible]
def infComplexIncl (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) : infComplex C D ⟶ C where
  f q := ModuleCat.ofHom (infSubmodule C D q).subtype
  comm' _ _ _ := by ext; rfl

@[simp, grind =]
lemma infComplexIncl_f_apply (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) (x : (infComplex C D).X q) :
    ((infComplexIncl C D).f q).hom x = x.val :=
  rfl

/-- Canonical chain inclusion `supComplex C D ⟶ C`. -/
@[implicit_reducible]
def supComplexIncl (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) : supComplex C D ⟶ C where
  f q := ModuleCat.ofHom (supSubmodule C D q).subtype
  comm' _ _ _ := by ext; rfl

@[simp, grind =]
lemma supComplexIncl_f_apply (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) (x : (supComplex C D).X q) :
    ((supComplexIncl C D).f q).hom x = x.val :=
  rfl

/-- Canonical chain inclusion `infComplex C D ⟶ supComplex C D` induced by
`infSubmodule_le_supSubmodule`. -/
@[implicit_reducible]
def infToSup (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) : infComplex C D ⟶ supComplex C D where
  f q := ModuleCat.ofHom (Submodule.inclusion (infSubmodule_le_supSubmodule C D q))
  comm' _ _ _ := by ext; rfl

@[simp, grind =]
lemma infToSup_f_coe (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) (x : (infComplex C D).X q) :
    (((infToSup C D).f q).hom x).val = x.val :=
  rfl

/-- The inclusion `infComplexIncl C D` factors as `infToSup C D` followed by
`supComplexIncl C D`. -/
@[simp, reassoc]
theorem infToSup_comp_supComplexIncl (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) :
    infToSup C D ≫ supComplexIncl C D = infComplexIncl C D := by
  ext q x
  rfl

/-- Each degree-`q` component of `infComplexIncl C D` is injective. -/
lemma injective_infComplexIncl_f (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) :
    Function.Injective ((infComplexIncl C D).f q) :=
  (infSubmodule C D q).injective_subtype

/-- Each degree-`q` component of `supComplexIncl C D` is injective. -/
lemma injective_supComplexIncl_f (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) :
    Function.Injective ((supComplexIncl C D).f q) :=
  (supSubmodule C D q).injective_subtype

/-- Each degree-`q` component of `infToSup C D` is injective. -/
lemma injective_infToSup_f (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) :
    Function.Injective ((infToSup C D).f q) :=
  Submodule.inclusion_injective (infSubmodule_le_supSubmodule C D q)

/-- Each degree-`q` component of `infComplexIncl C D` is a monomorphism in `ModuleCat.{v} R`. -/
instance instMonoInfComplexInclF (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) :
    Mono ((infComplexIncl C D).f q) :=
  (ModuleCat.mono_iff_injective _).mpr (injective_infComplexIncl_f C D q)

/-- `infComplexIncl C D` is a monomorphism of chain complexes. -/
instance instMonoInfComplexIncl (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) :
    Mono (infComplexIncl C D) :=
  HomologicalComplex.mono_of_mono_f _ fun _ ↦ inferInstance

/-- Each degree-`q` component of `supComplexIncl C D` is a monomorphism in `ModuleCat.{v} R`. -/
instance instMonoSupComplexInclF (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) :
    Mono ((supComplexIncl C D).f q) :=
  (ModuleCat.mono_iff_injective _).mpr (injective_supComplexIncl_f C D q)

/-- `supComplexIncl C D` is a monomorphism of chain complexes. -/
instance instMonoSupComplexIncl (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) :
    Mono (supComplexIncl C D) :=
  HomologicalComplex.mono_of_mono_f _ fun _ ↦ inferInstance

/-- Each degree-`q` component of `infToSup C D` is a monomorphism in `ModuleCat.{v} R`. -/
instance instMonoInfToSupF (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) :
    Mono ((infToSup C D).f q) :=
  (ModuleCat.mono_iff_injective _).mpr (injective_infToSup_f C D q)

/-- `infToSup C D` is a monomorphism of chain complexes. -/
instance instMonoInfToSup (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) :
    Mono (infToSup C D) :=
  HomologicalComplex.mono_of_mono_f _ fun _ ↦ inferInstance

/-- In every degree `q : ℤ`, the canonical inclusion
`infToSup C D : infComplex C D ⟶ supComplex C D` is a quasi-isomorphism at `q`. -/
instance instQuasiIsoAtInfToSup (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) :
    QuasiIsoAt (infToSup C D) q := by
  rw [quasiIsoAt_iff' (infToSup C D) (q + 1) q (q - 1) (ChainComplex.prev ℤ q)
    (ChainComplex.next ℤ q)]
  let S₁ := (infComplex C D).sc' (q + 1) q (q - 1)
  let S₂ := (supComplex C D).sc' (q + 1) q (q - 1)
  let ψ : S₁ ⟶ S₂ :=
    (HomologicalComplex.shortComplexFunctor' (ModuleCat.{v} R) (ComplexShape.down ℤ)
      (q + 1) q (q - 1)).map (infToSup C D)
  let fK : LinearMap.ker S₁.g.hom →ₗ[R] LinearMap.ker S₂.g.hom :=
    (ψ.τ₂.hom.domRestrict (LinearMap.ker S₁.g.hom)).codRestrict (LinearMap.ker S₂.g.hom) fun z ↦ by
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply]
      have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ψ.comm₂₃) z.val
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.mem_ker.mp z.property,
        map_zero] using h
  have hfK_range :
      LinearMap.range S₁.moduleCatToCycles ≤
        (LinearMap.range S₂.moduleCatToCycles).comap fK := by
    rintro _ ⟨u, rfl⟩
    exact ⟨ψ.τ₁.hom u, Subtype.ext (Subtype.ext rfl)⟩
  let fH :
      (LinearMap.ker S₁.g.hom ⧸ LinearMap.range S₁.moduleCatToCycles) →ₗ[R]
        (LinearMap.ker S₂.g.hom ⧸ LinearMap.range S₂.moduleCatToCycles) :=
    Submodule.mapQ (LinearMap.range S₁.moduleCatToCycles)
      (LinearMap.range S₂.moduleCatToCycles) fK hfK_range
  let γ : ShortComplex.LeftHomologyMapData ψ S₁.moduleCatLeftHomologyData
      S₂.moduleCatLeftHomologyData :=
    { φK := ModuleCat.ofHom fK
      φH := ModuleCat.ofHom fH
      commi := by ext; rfl
      commf' := by ext; rfl
      commπ := by ext ⟨_, _⟩; rfl }
  rw [γ.quasiIso_iff]
  refine (ConcreteCategory.isIso_iff_bijective γ.φH).mpr ?_
  change Function.Bijective fH
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Submodule.Quotient.induction_on with | _ z =>
    dsimp only [fH] at hx
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hx
    obtain ⟨u, hu⟩ := hx
    have hu_val : (C.d (q + 1) q).hom u.val = z.val.val :=
      congrArg (fun t : LinearMap.ker S₂.g.hom ↦ t.val.val) hu
    obtain ⟨b, hb, c, _, hbc⟩ := mem_supSubmodule_iff.mp u.property
    have hdb : (C.d (q + 1) q).hom b = z.val.val := by
      have hdd := d_d_apply C (q + 1 + 1) (q + 1) q c
      calc
        (C.d (q + 1) q).hom b
            = (C.d (q + 1) q).hom (b + (C.d (q + 1 + 1) (q + 1)).hom c) := by
              rw [map_add, hdd, add_zero]
        _ = (C.d (q + 1) q).hom u.val := by rw [hbc]
        _ = z.val.val := hu_val
    have hb_inf : b ∈ infSubmodule C D (q + 1) := by
      rw [mem_infSubmodule_iff]
      refine ⟨hb, ?_⟩
      have hz1 : z.val.val ∈ D q := (mem_infSubmodule_iff.mp z.val.property).1
      rwa [add_sub_cancel_right, hdb]
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    exact ⟨⟨b, hb_inf⟩, Subtype.ext (Subtype.ext hdb)⟩
  · intro y
    induction y using Submodule.Quotient.induction_on with | _ w =>
    obtain ⟨a, ha, b, hb, hab⟩ := mem_supSubmodule_iff.mp w.val.property
    have hw : S₂.g.hom w.val = 0 := w.property
    have hw0 : (C.d q (q - 1)).hom w.val.val = 0 := congrArg Subtype.val hw
    have hda : (C.d q (q - 1)).hom a = 0 := by
      have hdd := d_d_apply C (q + 1) q (q - 1) b
      have hsum : (C.d q (q - 1)).hom a + (C.d q (q - 1)).hom ((C.d (q + 1) q).hom b) = 0 := by
        rw [← map_add, hab, hw0]
      rwa [hdd, add_zero] at hsum
    have ha_inf : a ∈ infSubmodule C D q := by
      rw [mem_infSubmodule_iff, hda]
      exact ⟨ha, (D (q - 1)).zero_mem⟩
    let z : LinearMap.ker S₁.g.hom := ⟨⟨a, ha_inf⟩, Subtype.ext hda⟩
    let b' : (supComplex C D).X (q + 1) := ⟨b, le_supSubmodule C D (q + 1) hb⟩
    refine ⟨Submodule.Quotient.mk z, ?_⟩
    dsimp only [fH]
    rw [Submodule.mapQ_apply, Submodule.Quotient.eq, LinearMap.mem_range]
    refine ⟨-b', Subtype.ext (Subtype.ext ?_)⟩
    calc
      (S₂.moduleCatToCycles (-b')).val.val
          = (C.d (q + 1) q).hom (-b) := rfl
      _ = -(C.d (q + 1) q).hom b := map_neg _ b
      _ = a - w.val.val := by rw [← hab]; exact (sub_add_cancel_left a _).symm
      _ = (fK z - w).val.val := rfl

/-- Fundamental theorem of embedded homology: the canonical inclusion
`infToSup C D : infComplex C D ⟶ supComplex C D` is a quasi-isomorphism of chain complexes. -/
instance instQuasiIsoInfToSup (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) :
    QuasiIso (infToSup C D) where

/-- In every degree `q : ℤ`, `HomologicalComplex.homologyMap (infToSup C D) q` is an isomorphism in
`ModuleCat.{v} R`. -/
instance instIsIsoHomologyMapInfToSup (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) :
    IsIso (HomologicalComplex.homologyMap (infToSup C D) q) :=
  inferInstance

/-- Categorical isomorphism `(infComplex C D).homology q ≅ (supComplex C D).homology q` induced by
`infToSup C D`. -/
noncomputable def infToSupHomologyIso (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) :
    (infComplex C D).homology q ≅ (supComplex C D).homology q :=
  isoOfQuasiIsoAt (infToSup C D) q

@[simp]
lemma infToSupHomologyIso_hom (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) :
    (infToSupHomologyIso C D q).hom = HomologicalComplex.homologyMap (infToSup C D) q := by
  simp [infToSupHomologyIso]

/-- Canonical `R`-linear equivalence between the degree-`q` homology of `infComplex C D` and the
degree-`q` homology of `supComplex C D` induced by `infToSup C D`. -/
noncomputable def infToSupHomologyEquiv (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) :
    ((infComplex C D).homology q : Type v) ≃ₗ[R] ((supComplex C D).homology q : Type v) :=
  (infToSupHomologyIso C D q).toLinearEquiv

@[simp]
lemma infToSupHomologyEquiv_apply (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) (x : (infComplex C D).homology q) :
    infToSupHomologyEquiv C D q x = (HomologicalComplex.homologyMap (infToSup C D) q).hom x := by
  simp [infToSupHomologyEquiv]

/-- The degree-`q` *embedded homology* `H_q^{\mathrm{emb}}(D, C)` of a graded submodule `D` in an
ambient chain complex `C`, defined as the degree-`q` homology of `infComplex C D`. -/
@[implicit_reducible]
noncomputable def embeddedHomology (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) : ModuleCat.{v} R :=
  (infComplex C D).homology q

lemma embeddedHomology_def (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) :
    embeddedHomology C D q = (infComplex C D).homology q :=
  rfl

/-- Canonical isomorphism identifying `embeddedHomology C D q` with
`(supComplex C D).homology q`. -/
noncomputable def embeddedHomologyIsoSupHomology (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) (q : ℤ) :
    embeddedHomology C D q ≅ (supComplex C D).homology q :=
  infToSupHomologyIso C D q

end ComplexesAndQuasiIso

section FunctorialityAndEquivariance

variable {R : Type u} [Ring R]
variable {C C' C'' : ChainComplex (ModuleCat.{v} R) ℤ}
variable {D : ∀ q : ℤ, Submodule R (C.X q)}
variable {D' : ∀ q : ℤ, Submodule R (C'.X q)}
variable {D'' : ∀ q : ℤ, Submodule R (C''.X q)}

private lemma comm_apply (φ : C ⟶ C') (i j : ℤ) (x : C.X i) :
    (C'.d i j).hom ((φ.f i).hom x) = (φ.f j).hom ((C.d i j).hom x) := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (φ.comm i j)) x
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h

/-- A chain map `φ : C ⟶ C'` carrying `D` degreewise into `D'` carries `infSubmodule C D` degreewise
into `infSubmodule C' D'`. -/
lemma map_infSubmodule_le {φ : C ⟶ C'} (hφ : ∀ q : ℤ, (D q).map (φ.f q).hom ≤ D' q) (q : ℤ) :
    (infSubmodule C D q).map (φ.f q).hom ≤ infSubmodule C' D' q := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hx1, hx2⟩ := mem_infSubmodule_iff.mp hx
  rw [mem_infSubmodule_iff, comm_apply φ q (q - 1) x]
  exact ⟨hφ q (Submodule.mem_map_of_mem hx1), hφ (q - 1) (Submodule.mem_map_of_mem hx2)⟩

/-- A chain map `φ : C ⟶ C'` carrying `D` degreewise into `D'` carries `supSubmodule C D` degreewise
into `supSubmodule C' D'`. -/
lemma map_supSubmodule_le {φ : C ⟶ C'} (hφ : ∀ q : ℤ, (D q).map (φ.f q).hom ≤ D' q) (q : ℤ) :
    (supSubmodule C D q).map (φ.f q).hom ≤ supSubmodule C' D' q := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_supSubmodule_iff.mp hx
  rw [map_add, mem_supSubmodule_iff]
  exact ⟨(φ.f q).hom a, hφ q (Submodule.mem_map_of_mem ha),
    (φ.f (q + 1)).hom b, hφ (q + 1) (Submodule.mem_map_of_mem hb),
    congrArg ((φ.f q).hom a + ·) (comm_apply φ (q + 1) q b)⟩

/-- Chain map `infComplex C D ⟶ infComplex C' D'` induced by a chain map `φ : C ⟶ C'` carrying `D`
into `D'`. -/
@[implicit_reducible]
def infMap (φ : C ⟶ C') (hφ : ∀ q : ℤ, (D q).map (φ.f q).hom ≤ D' q) :
    infComplex C D ⟶ infComplex C' D' where
  f q := ModuleCat.ofHom ((((φ.f q).hom.domRestrict (infSubmodule C D q)).codRestrict
    (infSubmodule C' D' q)) fun x ↦ map_infSubmodule_le hφ q (Submodule.mem_map_of_mem x.property))
  comm' i j _ := by
    ext x
    exact Subtype.ext (comm_apply φ i j x.val)

@[simp, grind =]
lemma infMap_f_coe (φ : C ⟶ C') (hφ : ∀ q : ℤ, (D q).map (φ.f q).hom ≤ D' q)
    (q : ℤ) (x : (infComplex C D).X q) :
    (((infMap φ hφ).f q).hom x).val = (φ.f q).hom x.val :=
  rfl

/-- Chain map `supComplex C D ⟶ supComplex C' D'` induced by a chain map `φ : C ⟶ C'` carrying `D`
into `D'`. -/
@[implicit_reducible]
def supMap (φ : C ⟶ C') (hφ : ∀ q : ℤ, (D q).map (φ.f q).hom ≤ D' q) :
    supComplex C D ⟶ supComplex C' D' where
  f q := ModuleCat.ofHom ((((φ.f q).hom.domRestrict (supSubmodule C D q)).codRestrict
    (supSubmodule C' D' q)) fun x ↦ map_supSubmodule_le hφ q (Submodule.mem_map_of_mem x.property))
  comm' i j _ := by
    ext x
    exact Subtype.ext (comm_apply φ i j x.val)

@[simp, grind =]
lemma supMap_f_coe (φ : C ⟶ C') (hφ : ∀ q : ℤ, (D q).map (φ.f q).hom ≤ D' q)
    (q : ℤ) (x : (supComplex C D).X q) :
    (((supMap φ hφ).f q).hom x).val = (φ.f q).hom x.val :=
  rfl

/-- Induced morphism `embeddedHomology C D q ⟶ embeddedHomology C' D' q` on degree-`q` embedded
homology associated to a chain map `φ : C ⟶ C'` carrying `D` into `D'`. -/
@[implicit_reducible]
noncomputable def embeddedHomologyMap (φ : C ⟶ C')
    (hφ : ∀ q : ℤ, (D q).map (φ.f q).hom ≤ D' q) (q : ℤ) :
    embeddedHomology C D q ⟶ embeddedHomology C' D' q :=
  HomologicalComplex.homologyMap (infMap φ hφ) q

lemma embeddedHomologyMap_def (φ : C ⟶ C') (hφ : ∀ q : ℤ, (D q).map (φ.f q).hom ≤ D' q) (q : ℤ) :
    embeddedHomologyMap φ hφ q = HomologicalComplex.homologyMap (infMap φ hφ) q :=
  rfl

/-- `infMap φ hφ` intertwines the canonical inclusions `infComplexIncl` with `φ`. -/
@[simp, reassoc]
lemma infMap_comp_infComplexIncl (φ : C ⟶ C') (hφ : ∀ q : ℤ, (D q).map (φ.f q).hom ≤ D' q) :
    infMap φ hφ ≫ infComplexIncl C' D' = infComplexIncl C D ≫ φ := by
  ext q x
  rfl

/-- `supMap φ hφ` intertwines the canonical inclusions `supComplexIncl` with `φ`. -/
@[simp, reassoc]
lemma supMap_comp_supComplexIncl (φ : C ⟶ C') (hφ : ∀ q : ℤ, (D q).map (φ.f q).hom ≤ D' q) :
    supMap φ hφ ≫ supComplexIncl C' D' = supComplexIncl C D ≫ φ := by
  ext q x
  rfl

/-- Naturality of the quasi-isomorphism `infToSup` with respect to submodule-preserving chain
maps. -/
@[reassoc]
theorem infMap_comp_infToSup (φ : C ⟶ C') (hφ : ∀ q : ℤ, (D q).map (φ.f q).hom ≤ D' q) :
    infMap φ hφ ≫ infToSup C' D' = infToSup C D ≫ supMap φ hφ := by
  ext q x
  rfl

/-- Compatibility of the induced homology maps of `infMap` and `supMap` along
`HomologicalComplex.homologyMap (infToSup _ _) q`. -/
@[reassoc]
theorem homologyMap_infMap_comp_infToSup (φ : C ⟶ C')
    (hφ : ∀ q : ℤ, (D q).map (φ.f q).hom ≤ D' q) (q : ℤ) :
    HomologicalComplex.homologyMap (infMap φ hφ) q ≫
        HomologicalComplex.homologyMap (infToSup C' D') q =
      HomologicalComplex.homologyMap (infToSup C D) q ≫
        HomologicalComplex.homologyMap (supMap φ hφ) q := by
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    infMap_comp_infToSup]

/-- Compatibility of `embeddedHomologyMap` with `HomologicalComplex.homologyMap (supMap φ hφ) q`
via `infToSupHomologyIso`. -/
@[reassoc]
theorem embeddedHomologyMap_comp_infToSupHomologyIso_hom (φ : C ⟶ C')
    (hφ : ∀ q : ℤ, (D q).map (φ.f q).hom ≤ D' q) (q : ℤ) :
    embeddedHomologyMap φ hφ q ≫ (infToSupHomologyIso C' D' q).hom =
      (infToSupHomologyIso C D q).hom ≫ HomologicalComplex.homologyMap (supMap φ hφ) q := by
  simp only [embeddedHomologyMap_def, infToSupHomologyIso_hom]
  exact homologyMap_infMap_comp_infToSup φ hφ q

/-- Congruence of `infMap` under equality of ambient chain maps. -/
lemma infMap_congr {φ₁ φ₂ : C ⟶ C'} (h : φ₁ = φ₂)
    (h₁ : ∀ q : ℤ, (D q).map (φ₁.f q).hom ≤ D' q)
    (h₂ : ∀ q : ℤ, (D q).map (φ₂.f q).hom ≤ D' q) :
    infMap φ₁ h₁ = infMap φ₂ h₂ := by
  subst h
  rfl

/-- Congruence of `supMap` under equality of ambient chain maps. -/
lemma supMap_congr {φ₁ φ₂ : C ⟶ C'} (h : φ₁ = φ₂)
    (h₁ : ∀ q : ℤ, (D q).map (φ₁.f q).hom ≤ D' q)
    (h₂ : ∀ q : ℤ, (D q).map (φ₂.f q).hom ≤ D' q) :
    supMap φ₁ h₁ = supMap φ₂ h₂ := by
  subst h
  rfl

/-- Congruence of `embeddedHomologyMap` under equality of ambient chain maps. -/
lemma embeddedHomologyMap_congr {φ₁ φ₂ : C ⟶ C'} (h : φ₁ = φ₂)
    (h₁ : ∀ q : ℤ, (D q).map (φ₁.f q).hom ≤ D' q)
    (h₂ : ∀ q : ℤ, (D q).map (φ₂.f q).hom ≤ D' q) (q : ℤ) :
    embeddedHomologyMap φ₁ h₁ q = embeddedHomologyMap φ₂ h₂ q := by
  subst h
  rfl

private lemma map_id_le (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (D : ∀ q : ℤ, Submodule R (C.X q)) :
    ∀ q : ℤ, (D q).map ((𝟙 C : C ⟶ C).f q).hom ≤ D q := by
  intro q
  simp

private lemma map_comp_le {φ : C ⟶ C'} {ψ : C' ⟶ C''}
    (hφ : ∀ q : ℤ, (D q).map (φ.f q).hom ≤ D' q)
    (hψ : ∀ q : ℤ, (D' q).map (ψ.f q).hom ≤ D'' q) :
    ∀ q : ℤ, (D q).map ((φ ≫ ψ).f q).hom ≤ D'' q := by
  intro q
  rintro _ ⟨x, hx, rfl⟩
  exact hψ q (Submodule.mem_map_of_mem (hφ q (Submodule.mem_map_of_mem hx)))

/-- Identity functoriality of `infMap`. -/
@[simp]
theorem infMap_id (h : ∀ q : ℤ, (D q).map ((𝟙 C : C ⟶ C).f q).hom ≤ D q) :
    infMap (𝟙 C) h = 𝟙 (infComplex C D) := by
  ext q x
  rfl

/-- Composition functoriality of `infMap`. -/
theorem infMap_comp (φ : C ⟶ C') (ψ : C' ⟶ C'')
    (hφ : ∀ q : ℤ, (D q).map (φ.f q).hom ≤ D' q)
    (hψ : ∀ q : ℤ, (D' q).map (ψ.f q).hom ≤ D'' q)
    (hφψ : ∀ q : ℤ, (D q).map ((φ ≫ ψ).f q).hom ≤ D'' q) :
    infMap (φ ≫ ψ) hφψ = infMap φ hφ ≫ infMap ψ hψ := by
  ext q x
  rfl

/-- Identity functoriality of `supMap`. -/
@[simp]
theorem supMap_id (h : ∀ q : ℤ, (D q).map ((𝟙 C : C ⟶ C).f q).hom ≤ D q) :
    supMap (𝟙 C) h = 𝟙 (supComplex C D) := by
  ext q x
  rfl

/-- Composition functoriality of `supMap`. -/
theorem supMap_comp (φ : C ⟶ C') (ψ : C' ⟶ C'')
    (hφ : ∀ q : ℤ, (D q).map (φ.f q).hom ≤ D' q)
    (hψ : ∀ q : ℤ, (D' q).map (ψ.f q).hom ≤ D'' q)
    (hφψ : ∀ q : ℤ, (D q).map ((φ ≫ ψ).f q).hom ≤ D'' q) :
    supMap (φ ≫ ψ) hφψ = supMap φ hφ ≫ supMap ψ hψ := by
  ext q x
  rfl

/-- Identity functoriality of `embeddedHomologyMap`. -/
@[simp]
theorem embeddedHomologyMap_id (h : ∀ q : ℤ, (D q).map ((𝟙 C : C ⟶ C).f q).hom ≤ D q) (q : ℤ) :
    embeddedHomologyMap (𝟙 C) h q = 𝟙 (embeddedHomology C D q) := by
  simp [embeddedHomologyMap_def, embeddedHomology_def]

/-- Composition functoriality of `embeddedHomologyMap`. -/
theorem embeddedHomologyMap_comp (φ : C ⟶ C') (ψ : C' ⟶ C'')
    (hφ : ∀ q : ℤ, (D q).map (φ.f q).hom ≤ D' q)
    (hψ : ∀ q : ℤ, (D' q).map (ψ.f q).hom ≤ D'' q)
    (hφψ : ∀ q : ℤ, (D q).map ((φ ≫ ψ).f q).hom ≤ D'' q) (q : ℤ) :
    embeddedHomologyMap (φ ≫ ψ) hφψ q =
      embeddedHomologyMap φ hφ q ≫ embeddedHomologyMap ψ hψ q := by
  rw [embeddedHomologyMap_def, embeddedHomologyMap_def, embeddedHomologyMap_def,
    infMap_comp φ ψ hφ hψ hφψ, HomologicalComplex.homologyMap_comp]

/-- If `φ.f q` is injective on `D q`, then `(infMap φ hφ).f q` is injective. -/
theorem injective_infMap_f_of_injOn {φ : C ⟶ C'} (hφ : ∀ q : ℤ, (D q).map (φ.f q).hom ≤ D' q)
    {q : ℤ} (hinj : Set.InjOn (φ.f q) (D q)) :
    Function.Injective ((infMap φ hφ).f q) := by
  intro x y hxy
  apply Subtype.ext
  exact hinj (mem_infSubmodule_iff.mp x.property).1 (mem_infSubmodule_iff.mp y.property).1
    (congrArg Subtype.val hxy)

/-- If `φ.f q` is injective, then `(infMap φ hφ).f q` is injective. -/
theorem injective_infMap_f {φ : C ⟶ C'} (hφ : ∀ q : ℤ, (D q).map (φ.f q).hom ≤ D' q)
    {q : ℤ} (hinj : Function.Injective (φ.f q)) :
    Function.Injective ((infMap φ hφ).f q) :=
  injective_infMap_f_of_injOn hφ hinj.injOn

/-- If `φ.f q` is injective, then `(supMap φ hφ).f q` is injective. -/
theorem injective_supMap_f {φ : C ⟶ C'} (hφ : ∀ q : ℤ, (D q).map (φ.f q).hom ≤ D' q)
    {q : ℤ} (hinj : Function.Injective (φ.f q)) :
    Function.Injective ((supMap φ hφ).f q) := by
  intro x y hxy
  apply Subtype.ext
  exact hinj (congrArg Subtype.val hxy)

/-- A degreewise injective chain map `φ : C ⟶ C'` preserving graded submodules induces a
monomorphism `infMap φ hφ` on infimum chain complexes. -/
theorem mono_infMap {φ : C ⟶ C'} (hφ : ∀ q : ℤ, (D q).map (φ.f q).hom ≤ D' q)
    (hinj : ∀ q : ℤ, Function.Injective (φ.f q)) :
    Mono (infMap φ hφ) :=
  HomologicalComplex.mono_of_mono_f _ fun q ↦
    (ModuleCat.mono_iff_injective _).mpr (injective_infMap_f hφ (hinj q))

/-- A degreewise injective chain map `φ : C ⟶ C'` preserving graded submodules induces a
monomorphism `supMap φ hφ` on supremum chain complexes. -/
theorem mono_supMap {φ : C ⟶ C'} (hφ : ∀ q : ℤ, (D q).map (φ.f q).hom ≤ D' q)
    (hinj : ∀ q : ℤ, Function.Injective (φ.f q)) :
    Mono (supMap φ hφ) :=
  HomologicalComplex.mono_of_mono_f _ fun q ↦
    (ModuleCat.mono_iff_injective _).mpr (injective_supMap_f hφ (hinj q))

/-- If `j : C ⟶ C'` is degreewise injective and maps `D q` onto `D' q` for every `q`, then `j` maps
`infSubmodule C D q` onto `infSubmodule C' D' q`. -/
lemma map_infSubmodule_eq_of_injective {j : C ⟶ C'}
    (hinj : ∀ q : ℤ, Function.Injective (j.f q))
    (hmap : ∀ q : ℤ, (D q).map (j.f q).hom = D' q) (q : ℤ) :
    (infSubmodule C D q).map (j.f q).hom = infSubmodule C' D' q := by
  refine le_antisymm (map_infSubmodule_le (fun n ↦ (hmap n).le) q) ?_
  intro y hy
  obtain ⟨hyD', hdy'⟩ := mem_infSubmodule_iff.mp hy
  have hyD : y ∈ (D q).map (j.f q).hom := by rwa [hmap q]
  obtain ⟨x, hxD, rfl⟩ := Submodule.mem_map.mp hyD
  have hdy : (C'.d q (q - 1)).hom ((j.f q).hom x) ∈ (D (q - 1)).map (j.f (q - 1)).hom := by
    rwa [hmap (q - 1)]
  obtain ⟨z, hzD, hz⟩ := Submodule.mem_map.mp hdy
  have hdx : (C.d q (q - 1)).hom x = z :=
    hinj (q - 1) (by
      change (j.f (q - 1)).hom ((C.d q (q - 1)).hom x) = (j.f (q - 1)).hom z
      rw [← comm_apply j q (q - 1) x, hz])
  refine Submodule.mem_map.mpr ⟨x, mem_infSubmodule_iff.mpr ⟨hxD, ?_⟩, rfl⟩
  rwa [hdx]

/-- If `j : C ⟶ C'` maps `D q` onto `D' q` for every `q`, then `j` maps `supSubmodule C D q` onto
`supSubmodule C' D' q`. -/
lemma map_supSubmodule_eq {j : C ⟶ C'}
    (hmap : ∀ q : ℤ, (D q).map (j.f q).hom = D' q) (q : ℤ) :
    (supSubmodule C D q).map (j.f q).hom = supSubmodule C' D' q := by
  refine le_antisymm (map_supSubmodule_le (fun n ↦ (hmap n).le) q) ?_
  intro y hy
  obtain ⟨a', ha', b', hb', rfl⟩ := mem_supSubmodule_iff.mp hy
  rw [← hmap q] at ha'
  rw [← hmap (q + 1)] at hb'
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp ha'
  obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hb'
  refine Submodule.mem_map.mpr ⟨a + (C.d (q + 1) q).hom b,
    mem_supSubmodule_iff.mpr ⟨a, ha, b, hb, rfl⟩, ?_⟩
  rw [map_add, ← comm_apply j (q + 1) q b]

/-- Ambient independence for infimum chain complexes: if `j : C ⟶ C'` is degreewise injective and
carries `D` bijectively onto `D'` in every degree, then `infMap j hj` is an isomorphism of chain
complexes. -/
theorem isIso_infMap_of_injective_of_map_eq {j : C ⟶ C'}
    (hinj : ∀ q : ℤ, Function.Injective (j.f q))
    (hmap : ∀ q : ℤ, (D q).map (j.f q).hom = D' q)
    (hj : ∀ q : ℤ, (D q).map (j.f q).hom ≤ D' q := fun q ↦ (hmap q).le) :
    IsIso (infMap j hj) := by
  have hcomp : ∀ q : ℤ, IsIso ((infMap j hj).f q) := fun q ↦ by
    refine (ConcreteCategory.isIso_iff_bijective ((infMap j hj).f q)).mpr
      ⟨injective_infMap_f hj (hinj q), ?_⟩
    intro y
    have hy : y.val ∈ (infSubmodule C D q).map (j.f q).hom := by
      rw [map_infSubmodule_eq_of_injective hinj hmap q]
      exact y.property
    obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  exact HomologicalComplex.Hom.isIso_of_components (infMap j hj)

/-- Ambient independence for supremum chain complexes: if `j : C ⟶ C'` is degreewise injective and
carries `D` bijectively onto `D'` in every degree, then `supMap j hj` is an isomorphism of chain
complexes. -/
theorem isIso_supMap_of_injective_of_map_eq {j : C ⟶ C'}
    (hinj : ∀ q : ℤ, Function.Injective (j.f q))
    (hmap : ∀ q : ℤ, (D q).map (j.f q).hom = D' q)
    (hj : ∀ q : ℤ, (D q).map (j.f q).hom ≤ D' q := fun q ↦ (hmap q).le) :
    IsIso (supMap j hj) := by
  have hcomp : ∀ q : ℤ, IsIso ((supMap j hj).f q) := fun q ↦ by
    refine (ConcreteCategory.isIso_iff_bijective ((supMap j hj).f q)).mpr
      ⟨injective_supMap_f hj (hinj q), ?_⟩
    intro y
    have hy : y.val ∈ (supSubmodule C D q).map (j.f q).hom := by
      rw [map_supSubmodule_eq hmap q]
      exact y.property
    obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  exact HomologicalComplex.Hom.isIso_of_components (supMap j hj)

/-- Ambient independence on embedded homology: a degreewise injective chain map `j : C ⟶ C'`
carrying `D` onto `D'` induces isomorphisms on embedded homology in every degree. -/
theorem isIso_embeddedHomologyMap_of_injective_of_map_eq {j : C ⟶ C'}
    (hinj : ∀ q : ℤ, Function.Injective (j.f q))
    (hmap : ∀ q : ℤ, (D q).map (j.f q).hom = D' q)
    (hj : ∀ q : ℤ, (D q).map (j.f q).hom ≤ D' q := fun q ↦ (hmap q).le) (q : ℤ) :
    IsIso (embeddedHomologyMap j hj q) := by
  have : IsIso (infMap j hj) := isIso_infMap_of_injective_of_map_eq hinj hmap hj
  rw [embeddedHomologyMap_def]
  exact ((HomologicalComplex.homologyFunctor _ _ q).mapIso (asIso (infMap j hj))).isIso_hom

/-- Bundled `R`-linear equivalence on degree-`q` embedded homology induced by a degreewise injective
ambient chain map `j : C ⟶ C'` carrying `D` onto `D'`. -/
noncomputable def ambientIndependenceHomologyEquiv {j : C ⟶ C'}
    (hinj : ∀ q : ℤ, Function.Injective (j.f q))
    (hmap : ∀ q : ℤ, (D q).map (j.f q).hom = D' q) (q : ℤ) :
    (embeddedHomology C D q : Type v) ≃ₗ[R] (embeddedHomology C' D' q : Type v) := by
  let hj : ∀ n : ℤ, (D n).map (j.f n).hom ≤ D' n := fun n ↦ (hmap n).le
  have : IsIso (embeddedHomologyMap j hj q) :=
    isIso_embeddedHomologyMap_of_injective_of_map_eq hinj hmap hj q
  exact (asIso (embeddedHomologyMap j hj q)).toLinearEquiv

section Equivariance

variable {G : Type w} [Monoid G]

/-- Induced monoid action `G →* End (infComplex C D)` associated to a monoid action
`ρ : G →* End C` preserving `D`. -/
def infAction (ρ : G →* End C) (hρ : ∀ (g : G) (q : ℤ), (D q).map ((ρ g).asHom.f q).hom ≤ D q) :
    G →* End (infComplex C D) where
  toFun g := End.of (infMap (ρ g).asHom (hρ g))
  map_one' := by
    ext : 1
    have h1 : (ρ 1).asHom = 𝟙 C := by simp
    change infMap (ρ 1).asHom (hρ 1) = 𝟙 (infComplex C D)
    rw [infMap_congr h1 (hρ 1) (map_id_le C D), infMap_id]
  map_mul' g₁ g₂ := by
    ext : 1
    have hmul : (ρ (g₁ * g₂)).asHom = (ρ g₂).asHom ≫ (ρ g₁).asHom := by simp
    change infMap (ρ (g₁ * g₂)).asHom (hρ (g₁ * g₂)) =
      infMap (ρ g₂).asHom (hρ g₂) ≫ infMap (ρ g₁).asHom (hρ g₁)
    rw [infMap_congr hmul (hρ (g₁ * g₂)) (map_comp_le (hρ g₂) (hρ g₁)), infMap_comp]

@[simp]
lemma infAction_apply_asHom (ρ : G →* End C)
    (hρ : ∀ (g : G) (q : ℤ), (D q).map ((ρ g).asHom.f q).hom ≤ D q) (g : G) :
    (infAction ρ hρ g).asHom = infMap (ρ g).asHom (hρ g) :=
  rfl

/-- Induced monoid action `G →* End (supComplex C D)` associated to a monoid action
`ρ : G →* End C` preserving `D`. -/
def supAction (ρ : G →* End C) (hρ : ∀ (g : G) (q : ℤ), (D q).map ((ρ g).asHom.f q).hom ≤ D q) :
    G →* End (supComplex C D) where
  toFun g := End.of (supMap (ρ g).asHom (hρ g))
  map_one' := by
    ext : 1
    have h1 : (ρ 1).asHom = 𝟙 C := by simp
    change supMap (ρ 1).asHom (hρ 1) = 𝟙 (supComplex C D)
    rw [supMap_congr h1 (hρ 1) (map_id_le C D), supMap_id]
  map_mul' g₁ g₂ := by
    ext : 1
    have hmul : (ρ (g₁ * g₂)).asHom = (ρ g₂).asHom ≫ (ρ g₁).asHom := by simp
    change supMap (ρ (g₁ * g₂)).asHom (hρ (g₁ * g₂)) =
      supMap (ρ g₂).asHom (hρ g₂) ≫ supMap (ρ g₁).asHom (hρ g₁)
    rw [supMap_congr hmul (hρ (g₁ * g₂)) (map_comp_le (hρ g₂) (hρ g₁)), supMap_comp]

@[simp]
lemma supAction_apply_asHom (ρ : G →* End C)
    (hρ : ∀ (g : G) (q : ℤ), (D q).map ((ρ g).asHom.f q).hom ≤ D q) (g : G) :
    (supAction ρ hρ g).asHom = supMap (ρ g).asHom (hρ g) :=
  rfl

/-- Induced monoid action `G →* End (embeddedHomology C D q)` on degree-`q` embedded homology
associated to a monoid action `ρ : G →* End C` preserving `D`. -/
noncomputable def embeddedHomologyAction (ρ : G →* End C)
    (hρ : ∀ (g : G) (q : ℤ), (D q).map ((ρ g).asHom.f q).hom ≤ D q) (q : ℤ) :
    G →* End (embeddedHomology C D q) where
  toFun g := End.of (embeddedHomologyMap (ρ g).asHom (hρ g) q)
  map_one' := by
    ext : 1
    have h1 : (ρ 1).asHom = 𝟙 C := by simp
    change embeddedHomologyMap (ρ 1).asHom (hρ 1) q = 𝟙 (embeddedHomology C D q)
    rw [embeddedHomologyMap_congr h1 (hρ 1) (map_id_le C D) q, embeddedHomologyMap_id]
  map_mul' g₁ g₂ := by
    ext : 1
    have hmul : (ρ (g₁ * g₂)).asHom = (ρ g₂).asHom ≫ (ρ g₁).asHom := by simp
    change embeddedHomologyMap (ρ (g₁ * g₂)).asHom (hρ (g₁ * g₂)) q =
      embeddedHomologyMap (ρ g₂).asHom (hρ g₂) q ≫ embeddedHomologyMap (ρ g₁).asHom (hρ g₁) q
    rw [embeddedHomologyMap_congr hmul (hρ (g₁ * g₂)) (map_comp_le (hρ g₂) (hρ g₁)) q,
      embeddedHomologyMap_comp]

@[simp]
lemma embeddedHomologyAction_apply_asHom (ρ : G →* End C)
    (hρ : ∀ (g : G) (q : ℤ), (D q).map ((ρ g).asHom.f q).hom ≤ D q) (q : ℤ) (g : G) :
    (embeddedHomologyAction ρ hρ q g).asHom = embeddedHomologyMap (ρ g).asHom (hρ g) q :=
  rfl

/-- The canonical quasi-isomorphism `infToSup C D` is `G`-equivariant with respect to `infAction`
and `supAction`. -/
@[reassoc]
theorem infAction_comp_infToSup (ρ : G →* End C)
    (hρ : ∀ (g : G) (q : ℤ), (D q).map ((ρ g).asHom.f q).hom ≤ D q) (g : G) :
    (infAction ρ hρ g).asHom ≫ infToSup C D = infToSup C D ≫ (supAction ρ hρ g).asHom :=
  infMap_comp_infToSup (ρ g).asHom (hρ g)

/-- Any `G`-equivariant chain map `φ : C ⟶ C'` carrying `D` into `D'` induces a `G`-equivariant
chain map `infMap φ hφ` between infimum chain complexes. -/
@[reassoc]
theorem infAction_equivariant (ρ : G →* End C) (ρ' : G →* End C')
    (hρ : ∀ (g : G) (q : ℤ), (D q).map ((ρ g).asHom.f q).hom ≤ D q)
    (hρ' : ∀ (g : G) (q : ℤ), (D' q).map ((ρ' g).asHom.f q).hom ≤ D' q)
    (φ : C ⟶ C') (hφ : ∀ q : ℤ, (D q).map (φ.f q).hom ≤ D' q)
    (heq : ∀ g : G, (ρ g).asHom ≫ φ = φ ≫ (ρ' g).asHom) (g : G) :
    (infAction ρ hρ g).asHom ≫ infMap φ hφ = infMap φ hφ ≫ (infAction ρ' hρ' g).asHom := by
  simp only [infAction_apply_asHom]
  rw [← infMap_comp (ρ g).asHom φ (hρ g) hφ (map_comp_le (hρ g) hφ),
    ← infMap_comp φ (ρ' g).asHom hφ (hρ' g) (map_comp_le hφ (hρ' g))]
  exact infMap_congr (heq g) _ _

/-- Any `G`-equivariant chain map `φ : C ⟶ C'` carrying `D` into `D'` induces a `G`-equivariant
chain map `supMap φ hφ` between supremum chain complexes. -/
@[reassoc]
theorem supAction_equivariant (ρ : G →* End C) (ρ' : G →* End C')
    (hρ : ∀ (g : G) (q : ℤ), (D q).map ((ρ g).asHom.f q).hom ≤ D q)
    (hρ' : ∀ (g : G) (q : ℤ), (D' q).map ((ρ' g).asHom.f q).hom ≤ D' q)
    (φ : C ⟶ C') (hφ : ∀ q : ℤ, (D q).map (φ.f q).hom ≤ D' q)
    (heq : ∀ g : G, (ρ g).asHom ≫ φ = φ ≫ (ρ' g).asHom) (g : G) :
    (supAction ρ hρ g).asHom ≫ supMap φ hφ = supMap φ hφ ≫ (supAction ρ' hρ' g).asHom := by
  simp only [supAction_apply_asHom]
  rw [← supMap_comp (ρ g).asHom φ (hρ g) hφ (map_comp_le (hρ g) hφ),
    ← supMap_comp φ (ρ' g).asHom hφ (hρ' g) (map_comp_le hφ (hρ' g))]
  exact supMap_congr (heq g) _ _

/-- Any `G`-equivariant chain map `φ : C ⟶ C'` carrying `D` into `D'` induces a `G`-equivariant
morphism `embeddedHomologyMap φ hφ q` on embedded homology in every degree `q`. -/
@[reassoc]
theorem embeddedHomologyAction_equivariant (ρ : G →* End C) (ρ' : G →* End C')
    (hρ : ∀ (g : G) (q : ℤ), (D q).map ((ρ g).asHom.f q).hom ≤ D q)
    (hρ' : ∀ (g : G) (q : ℤ), (D' q).map ((ρ' g).asHom.f q).hom ≤ D' q)
    (φ : C ⟶ C') (hφ : ∀ q : ℤ, (D q).map (φ.f q).hom ≤ D' q)
    (heq : ∀ g : G, (ρ g).asHom ≫ φ = φ ≫ (ρ' g).asHom) (q : ℤ) (g : G) :
    (embeddedHomologyAction ρ hρ q g).asHom ≫ embeddedHomologyMap φ hφ q =
      embeddedHomologyMap φ hφ q ≫ (embeddedHomologyAction ρ' hρ' q g).asHom := by
  simp only [embeddedHomologyAction_apply_asHom, embeddedHomologyMap_def]
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  exact congrArg (fun ψ ↦ HomologicalComplex.homologyMap ψ q)
    (infAction_equivariant ρ ρ' hρ hρ' φ hφ heq g)

end Equivariance

end FunctorialityAndEquivariance

section NonVacuityWitness

/-- Concrete three-term `ℤ`-chain complex `0 → ℤ --inl--> ℤ × ℤ --snd--> ℤ → 0` concentrated in
degrees `2`, `1`, and `0` (with zero objects `PUnit` in all other degrees). -/
@[implicit_reducible]
def embeddedWitnessComplex : ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X
    | 2 => ModuleCat.of ℤ ℤ
    | 1 => ModuleCat.of ℤ (ℤ × ℤ)
    | 0 => ModuleCat.of ℤ ℤ
    | _ => ModuleCat.of ℤ PUnit
  d
    | 2, 1 => ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
    | 1, 0 => ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)
    | _, _ => 0
  shape n m hnm := by
    match n, m with
    | 2, 1 => exact absurd (by simp) hnm
    | 1, 0 => exact absurd (by simp) hnm
    | 2, 0 | 2, 2 | 2, (Int.ofNat (_ + 3)) | 2, (Int.negSucc _) => rfl
    | 1, (Int.ofNat (_ + 1)) | 1, (Int.negSucc _) => rfl
    | 0, _ | (Int.ofNat (_ + 3)), _ | (Int.negSucc _), _ => rfl
  d_comp_d' i j k _ _ := by
    match i, j, k with
    | 2, 1, 0 => exact ModuleCat.hom_ext (LinearMap.snd_comp_inl ℤ ℤ ℤ)
    | 2, 1, (Int.ofNat (_ + 1)) | 2, 1, (Int.negSucc _) => exact Limits.comp_zero
    | 1, 0, _ => exact Limits.comp_zero
    | 2, 0, _ | 2, 2, _ | 2, (Int.ofNat (_ + 3)), _ | 2, (Int.negSucc _), _ =>
      exact Limits.zero_comp
    | 1, (Int.ofNat (_ + 1)), _ | 1, (Int.negSucc _), _ => exact Limits.zero_comp
    | 0, _, _ | (Int.ofNat (_ + 3)), _, _ | (Int.negSucc _), _, _ => exact Limits.zero_comp

/-- Graded submodule of `embeddedWitnessComplex` equal to `⊤` (`ℤ × ℤ`) in degree `1` and `⊥` in all
other degrees. -/
def embeddedWitnessSubmodule : ∀ q : ℤ, Submodule ℤ (embeddedWitnessComplex.X q)
  | 1 => ⊤
  | _ => ⊥

/-- `embeddedWitnessSubmodule` is not a subchain of `embeddedWitnessComplex`, because `(0, 1)` in
degree `1` has boundary `1 ≠ 0` in degree `0`. -/
theorem not_isSubchain_embeddedWitnessSubmodule :
    ¬ IsSubchain embeddedWitnessComplex embeddedWitnessSubmodule := by
  rw [isSubchain_iff]
  intro h
  let x01 : embeddedWitnessComplex.X 1 := ((0, 1) : ℤ × ℤ)
  have h01 : x01 ∈ embeddedWitnessSubmodule 1 := Submodule.mem_top
  have hd : (embeddedWitnessComplex.d 1 (1 - 1)).hom x01 ∈
      embeddedWitnessSubmodule (1 - 1) := h 1 x01 h01
  change (1 : ℤ) ∈ (⊥ : Submodule ℤ ℤ) at hd
  exact one_ne_zero ((Submodule.mem_bot ℤ).mp hd)

/-- `infSubmodule` of `embeddedWitnessSubmodule` is strictly smaller than
`embeddedWitnessSubmodule`. -/
theorem infSubmodule_embeddedWitness_ne :
    infSubmodule embeddedWitnessComplex embeddedWitnessSubmodule ≠ embeddedWitnessSubmodule :=
  mt infSubmodule_eq_self_iff.mp not_isSubchain_embeddedWitnessSubmodule

/-- `supSubmodule` of `embeddedWitnessSubmodule` is strictly larger than
`embeddedWitnessSubmodule`. -/
theorem supSubmodule_embeddedWitness_ne :
    embeddedWitnessSubmodule ≠ supSubmodule embeddedWitnessComplex embeddedWitnessSubmodule :=
  mt (fun h ↦ supSubmodule_eq_self_iff.mp h.symm) not_isSubchain_embeddedWitnessSubmodule

/-- Explicit `ℤ`-linear equivalence identifying the degree-`1` embedded homology of
`embeddedWitnessSubmodule` in `embeddedWitnessComplex` with `ℤ`. -/
noncomputable def embeddedWitnessHomologyOneEquiv :
    (embeddedHomology embeddedWitnessComplex embeddedWitnessSubmodule 1 : Type) ≃ₗ[ℤ] ℤ :=
  let K := infComplex embeddedWitnessComplex embeddedWitnessSubmodule
  let S' := K.sc' 2 1 0
  let e0 : K.homology 1 ≅ S'.moduleCatLeftHomologyData.H :=
    ShortComplex.homologyMapIso (K.isoSc' 2 1 0 (by simp) (by simp)) ≪≫ S'.moduleCatHomologyIso
  let proj : LinearMap.ker S'.g.hom →ₗ[ℤ] ℤ :=
    (LinearMap.fst ℤ ℤ ℤ).comp
      ((infSubmodule embeddedWitnessComplex embeddedWitnessSubmodule 1).subtype.comp
        (LinearMap.ker S'.g.hom).subtype)
  have hproj : LinearMap.range S'.moduleCatToCycles ≤ LinearMap.ker proj := by
    rintro _ ⟨w, rfl⟩
    have hw0 : (w.val : ℤ) = 0 := (Submodule.mem_bot ℤ).mp (mem_infSubmodule_iff.mp w.property).1
    change ((embeddedWitnessComplex.d 2 1).hom w.val).1 = 0
    rw [hw0]
    rfl
  let qMap :
      (LinearMap.ker S'.g.hom ⧸ LinearMap.range S'.moduleCatToCycles) →ₗ[ℤ] ℤ :=
    Submodule.liftQ (LinearMap.range S'.moduleCatToCycles) proj hproj
  let invElem : ℤ → LinearMap.ker S'.g.hom := fun n ↦
    ⟨⟨((n, 0) : ℤ × ℤ),
        mem_infSubmodule_iff.mpr ⟨Submodule.mem_top, (Submodule.mem_bot ℤ).mpr rfl⟩⟩,
      Subtype.ext rfl⟩
  e0.toLinearEquiv.trans
    { toLinearMap := qMap
      invFun := fun n ↦ Submodule.Quotient.mk (invElem n)
      left_inv := fun x ↦ by
        induction x using Submodule.Quotient.induction_on with | _ z =>
        apply congrArg Submodule.Quotient.mk
        apply Subtype.ext
        apply Subtype.ext
        have hz2 : (z.val.val : ℤ × ℤ).2 = 0 :=
          (Submodule.mem_bot ℤ).mp (mem_infSubmodule_iff.mp z.val.property).2
        exact Prod.ext rfl hz2.symm
      right_inv := fun _ ↦ rfl }

/-- The degree-`1` embedded homology of `(embeddedWitnessComplex, embeddedWitnessSubmodule)` is
nontrivial. -/
theorem nontrivial_embeddedHomology_embeddedWitness :
    Nontrivial (embeddedHomology embeddedWitnessComplex embeddedWitnessSubmodule 1) :=
  ⟨⟨embeddedWitnessHomologyOneEquiv.symm 0, embeddedWitnessHomologyOneEquiv.symm 1,
    fun h ↦ zero_ne_one (embeddedWitnessHomologyOneEquiv.symm.injective h)⟩⟩

/-- Non-vacuity witness: there exist a `ℤ`-chain complex `C` and a graded submodule `D` that is not
a subchain (so `infSubmodule C D ≠ D` and `D ≠ supSubmodule C D`) whose degree-`1` embedded
homology is nontrivial. -/
theorem exists_not_isSubchain_and_nontrivial_embeddedHomology :
    ∃ (C : ChainComplex (ModuleCat.{0} ℤ) ℤ) (D : ∀ q : ℤ, Submodule ℤ (C.X q)),
      ¬ IsSubchain C D ∧ infSubmodule C D ≠ D ∧ D ≠ supSubmodule C D ∧
        Nontrivial (embeddedHomology C D 1) :=
  ⟨embeddedWitnessComplex, embeddedWitnessSubmodule,
    not_isSubchain_embeddedWitnessSubmodule,
    infSubmodule_embeddedWitness_ne,
    supSubmodule_embeddedWitness_ne,
    nontrivial_embeddedHomology_embeddedWitness⟩

end NonVacuityWitness

end ChainComplex
