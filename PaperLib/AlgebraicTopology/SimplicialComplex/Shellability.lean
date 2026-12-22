module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure

import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector
import Mathlib.Data.Finset.Interval

/-!
# Shellable Simplicial Complexes, McMullen's `h`-Theorem, and Collapsibility

Combinatorial and piecewise-linear theory of pure shellable simplicial precomplexes and abstract
simplicial complexes: facet-generated precomplexes, shelling orders, restriction sets, purity and
facet injectivity, pure codimension-one attachment characterizations, Boolean face-interval
partitions, McMullen's `h`-polynomial and `h`-vector formulas, `h`-vector nonnegativity, reduced
Euler characteristic counts of spanning facets, collapsibility in the absence of spanning facets,
and shellability witnesses for simplices and simplex boundaries versus disconnected pure
one-complexes.

## Main declarations

- `PreAbstractSimplicialComplex.ofFacets`, `PreAbstractSimplicialComplex.ofFacetsPrefix`.
- `PreAbstractSimplicialComplex.IsShellingOrder`, `PreAbstractSimplicialComplex.IsShellable`,
  `AbstractSimplicialComplex.IsShellable`.
- `PreAbstractSimplicialComplex.restrictionSet`,
  `PreAbstractSimplicialComplex.isShellingOrder_iff_prefix_inf`,
  `PreAbstractSimplicialComplex.IsShellingOrder.existsUnique_restrictionSet_subset`.
- `PreAbstractSimplicialComplex.IsShellingOrder.hPolynomial_ofFacets`,
  `PreAbstractSimplicialComplex.IsShellingOrder.hNumber_ofFacets`,
  `PreAbstractSimplicialComplex.IsShellable.hNumber_nonneg`,
  `PreAbstractSimplicialComplex.IsShellingOrder.reducedEulerChar_ofFacets`,
  `PreAbstractSimplicialComplex.IsShellingOrder.collapsesTo_point_ofFacets`,
  `PreAbstractSimplicialComplex.IsShellingOrder.collapsible_ofFacets`.
- `PreAbstractSimplicialComplex.isShellable_simplex`,
  `PreAbstractSimplicialComplex.isShellable_simplexBoundary`,
  `PreAbstractSimplicialComplex.disjointTwoEdges`,
  `PreAbstractSimplicialComplex.not_isShellable_disjointTwoEdges`.
-/

public section

/-! ### 1. Facet-generated precomplexes, shelling orders, shellability, and restriction sets -/

namespace PreAbstractSimplicialComplex
section Definitions

variable {ι : Type*}

/-- The facet-generated simplicial precomplex `⟨F⟩` whose faces are the nonempty finite subsets of
`ι` contained in `F j` for some `j : Fin m`. -/
def ofFacets {m : ℕ} (F : Fin m → Finset ι) : PreAbstractSimplicialComplex ι where
  faces := {σ : Finset ι | σ.Nonempty ∧ ∃ j : Fin m, σ ⊆ F j}
  isRelLowerSet_faces := fun _ ⟨hσ, j, hj⟩ ↦ ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, j, hτσ.trans hj⟩⟩

/-- Explicit face-set formula for `ofFacets F`. -/
theorem ofFacets_def {m : ℕ} (F : Fin m → Finset ι) :
    (ofFacets F).faces = {σ : Finset ι | σ.Nonempty ∧ ∃ j : Fin m, σ ⊆ F j} := by rfl

/-- Membership characterization for `ofFacets F`: a finite set `σ` is a face iff it is nonempty
and contained in some facet `F j`. -/
@[simp, grind =]
theorem mem_ofFacets_iff {m : ℕ} {F : Fin m → Finset ι} {σ : Finset ι} :
    σ ∈ ofFacets F ↔ σ.Nonempty ∧ ∃ j : Fin m, σ ⊆ F j := by rfl

/-- An empty family of facets generates the void precomplex `⊥`. -/
@[simp]
theorem ofFacets_zero (F : Fin 0 → Finset ι) : ofFacets F = ⊥ :=
  SetLike.ext fun σ ↦ by rw [mem_ofFacets_iff]; exact ⟨fun ⟨_, j, _⟩ ↦ Fin.elim0 j, False.elim⟩

/-- A single-facet family generates the abstract simplex `simplex V`. -/
theorem ofFacets_singleton (V : Finset ι) : ofFacets (fun _ : Fin 1 ↦ V) = simplex V :=
  SetLike.ext fun σ ↦ by
    rw [mem_ofFacets_iff, mem_simplex]
    exact ⟨fun ⟨hσ, _, hV⟩ ↦ ⟨hσ, hV⟩, fun ⟨hσ, hV⟩ ↦ ⟨hσ, 0, hV⟩⟩

/-- `F` is a shelling order of dimension `d` if every `F j` has cardinality `d + 1` and for all
`i < j` there exist `k < j` and `x ∈ F j` with `F i ∩ F j ⊆ F k ∩ F j = F j \ {x}`. -/
def IsShellingOrder (d : ℕ) {m : ℕ} (F : Fin m → Finset ι) : Prop :=
  (∀ j : Fin m, (F j).card = d + 1) ∧ ∀ ⦃i j : Fin m⦄, i < j →
    ∃ (k : Fin m) (x : ι), k < j ∧ x ∈ F j ∧
      ((F i : Set ι) ∩ (F j : Set ι) ⊆ (F k : Set ι) ∩ (F j : Set ι)) ∧
      ((F k : Set ι) ∩ (F j : Set ι) = (F j : Set ι) \ {x})

/-- Definitional characterization of `IsShellingOrder d F`. -/
theorem isShellingOrder_def (d : ℕ) {m : ℕ} (F : Fin m → Finset ι) :
    IsShellingOrder d F ↔ (∀ j : Fin m, (F j).card = d + 1) ∧ ∀ ⦃i j : Fin m⦄, i < j →
      ∃ (k : Fin m) (x : ι), k < j ∧ x ∈ F j ∧
        ((F i : Set ι) ∩ (F j : Set ι) ⊆ (F k : Set ι) ∩ (F j : Set ι)) ∧
        ((F k : Set ι) ∩ (F j : Set ι) = (F j : Set ι) \ {x}) := by rfl

/-- Explicit-quantifier characterization of `IsShellingOrder d F`. -/
theorem isShellingOrder_iff {d m : ℕ} {F : Fin m → Finset ι} :
    IsShellingOrder d F ↔ (∀ j : Fin m, (F j).card = d + 1) ∧ ∀ i j : Fin m, i < j →
      ∃ (k : Fin m) (x : ι), k < j ∧ x ∈ F j ∧
        ((F i : Set ι) ∩ (F j : Set ι) ⊆ (F k : Set ι) ∩ (F j : Set ι)) ∧
        ((F k : Set ι) ∩ (F j : Set ι) = (F j : Set ι) \ {x}) := by rw [isShellingOrder_def]

/-- Under `[DecidableEq ι]`, `IsShellingOrder d F` is characterized via `Finset` intersections and
`Finset.erase`. -/
theorem isShellingOrder_iff_finset [DecidableEq ι] {d m : ℕ} {F : Fin m → Finset ι} :
    IsShellingOrder d F ↔ (∀ j : Fin m, (F j).card = d + 1) ∧ ∀ i j : Fin m, i < j →
      ∃ (k : Fin m) (x : ι), k < j ∧ x ∈ F j ∧
        F i ∩ F j ⊆ F k ∩ F j ∧ F k ∩ F j = (F j).erase x := by
  rw [isShellingOrder_iff]
  refine and_congr_right' (forall₃_congr fun _ _ _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ ?_)
  refine and_congr_right' (and_congr_right' ?_)
  rw [← Finset.coe_inter, ← Finset.coe_inter, Finset.coe_subset, ← Finset.coe_erase, Finset.coe_inj]

/-- A simplicial precomplex `K` is shellable of dimension `d` if `K = ofFacets F` for some shelling
order `F : Fin m → Finset ι` of dimension `d`. -/
def IsShellable (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  ∃ (m : ℕ) (F : Fin m → Finset ι), IsShellingOrder d F ∧ K = ofFacets F

/-- Definitional characterization of `K.IsShellable d`. -/
theorem isShellable_def (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    K.IsShellable d ↔ ∃ (m : ℕ) (F : Fin m → Finset ι), IsShellingOrder d F ∧ K = ofFacets F := by
  rfl

/-- Unfolding equivalence for `K.IsShellable d`. -/
theorem isShellable_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ} :
    K.IsShellable d ↔ ∃ (m : ℕ) (F : Fin m → Finset ι), IsShellingOrder d F ∧ K = ofFacets F := by
  rfl

/-- The restriction set `\mathcal{R}(F, j)` of facet `F j`, consisting of those vertices `x ∈ F j`
such that `(F j : Set ι) \ {x} ⊆ (F i : Set ι)` for some `i < j`. -/
noncomputable def restrictionSet {m : ℕ} (F : Fin m → Finset ι) (j : Fin m) : Finset ι :=
  @Finset.filter ι (fun x ↦ ∃ i < j, (F j : Set ι) \ {x} ⊆ (F i : Set ι))
    (Classical.decPred _) (F j)

/-- Definitional filter formula for `restrictionSet F j`. -/
theorem restrictionSet_def {m : ℕ} (F : Fin m → Finset ι) (j : Fin m) :
    restrictionSet F j = @Finset.filter ι (fun x ↦ ∃ i < j, (F j : Set ι) \ {x} ⊆ (F i : Set ι))
      (Classical.decPred _) (F j) := by rfl

/-- Membership characterization for `restrictionSet F j`: `x` lies in the restriction set iff
`x ∈ F j` and `F j \ {x}` is contained in some earlier facet `F i` (`i < j`). -/
@[simp, grind =]
theorem mem_restrictionSet_iff {m : ℕ} {F : Fin m → Finset ι} {j : Fin m} {x : ι} :
    x ∈ restrictionSet F j ↔ x ∈ F j ∧ ∃ i < j, (F j : Set ι) \ {x} ⊆ (F i : Set ι) := by
  rw [restrictionSet_def, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- The restriction set `restrictionSet F j` is contained in `F j`. -/
theorem restrictionSet_subset {m : ℕ} (F : Fin m → Finset ι) (j : Fin m) :
    restrictionSet F j ⊆ F j := fun _ hx ↦ (mem_restrictionSet_iff.mp hx).1

/-- Under `[DecidableEq ι]`, `x ∈ restrictionSet F j` iff `x ∈ F j` and `(F j).erase x ⊆ F i` for
some `i < j`. -/
theorem mem_restrictionSet_iff_erase_subset [DecidableEq ι] {m : ℕ} {F : Fin m → Finset ι}
    {j : Fin m} {x : ι} :
    x ∈ restrictionSet F j ↔ x ∈ F j ∧ ∃ i < j, (F j).erase x ⊆ F i := by
  rw [mem_restrictionSet_iff]
  refine and_congr_right' (exists_congr fun _ ↦ and_congr_right' ?_)
  rw [← Finset.coe_erase, Finset.coe_subset]

end Definitions
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type*}

/-- An abstract simplicial complex `K` is shellable of dimension `d` if its underlying simplicial
precomplex is shellable of dimension `d`. -/
def IsShellable (K : AbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  K.toPreAbstractSimplicialComplex.IsShellable d

/-- Definitional bridge from `AbstractSimplicialComplex.IsShellable` to
`PreAbstractSimplicialComplex.IsShellable`. -/
theorem isShellable_def (K : AbstractSimplicialComplex ι) (d : ℕ) :
    K.IsShellable d ↔ K.toPreAbstractSimplicialComplex.IsShellable d := by rfl

/-- Explicit shelling-order characterization of `K.IsShellable d`. -/
theorem isShellable_iff {K : AbstractSimplicialComplex ι} {d : ℕ} :
    K.IsShellable d ↔ ∃ (m : ℕ) (F : Fin m → Finset ι),
      PreAbstractSimplicialComplex.IsShellingOrder d F ∧
      K.toPreAbstractSimplicialComplex = PreAbstractSimplicialComplex.ofFacets F := by
  rw [isShellable_def, PreAbstractSimplicialComplex.isShellable_iff]

/-- The underlying precomplex of `K` is shellable of dimension `d` iff `K` is. -/
@[simp, grind =]
theorem toPreAbstractSimplicialComplex_isShellable (K : AbstractSimplicialComplex ι) (d : ℕ) :
    K.toPreAbstractSimplicialComplex.IsShellable d ↔ K.IsShellable d := by rfl

end AbstractSimplicialComplex

/-! ### 2. Purity, codimension-one attachment characterization, and Boolean interval partition -/

namespace PreAbstractSimplicialComplex
section IntervalPartition

variable {ι : Type*}

/-- Every facet-generated precomplex `ofFacets F` indexed by `Fin m` has finitely many faces. -/
theorem finite_faces_ofFacets {m : ℕ} (F : Fin m → Finset ι) : (ofFacets F).faces.Finite := by
  classical
  refine ((Finset.univ.biUnion fun j : Fin m ↦ (F j).powerset).finite_toSet).subset fun σ hσ ↦ ?_
  obtain ⟨_, j, hj⟩ := mem_ofFacets_iff.mp hσ
  exact Finset.mem_coe.mpr
    (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_powerset.mpr hj⟩)

/-- If every `F j` has cardinality `d + 1`, then `ofFacets F` is pure of dimension `d`. -/
theorem isPure_ofFacets {d m : ℕ} {F : Fin m → Finset ι} (hcard : ∀ j : Fin m, (F j).card = d + 1) :
    (ofFacets F).IsPure d :=
  isPure_iff.mpr fun _ hσ ↦ by
    obtain ⟨_, j, hj⟩ := mem_ofFacets_iff.mp hσ
    have hne : (F j).Nonempty := Finset.card_pos.mp (by have := hcard j; omega)
    exact ⟨F j, mem_ofFacets_iff.mpr ⟨hne, j, Finset.Subset.rfl⟩, hj, hcard j⟩

/-- Every shellable precomplex has finitely many faces. -/
theorem IsShellable.finite_faces {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsShellable d) : K.faces.Finite := by
  obtain ⟨_, F, _, rfl⟩ := isShellable_iff.mp hK; exact finite_faces_ofFacets F

/-- Every precomplex shellable of dimension `d` is pure of dimension `d`. -/
theorem IsShellable.isPure {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hK : K.IsShellable d) :
    K.IsPure d := by
  obtain ⟨_, F, hF, rfl⟩ := isShellable_iff.mp hK; exact isPure_ofFacets hF.1

/-- Every shelling order `F : Fin m → Finset ι` of dimension `d` is injective. -/
theorem IsShellingOrder.injective {d m : ℕ} {F : Fin m → Finset ι} (hF : IsShellingOrder d F) :
    Function.Injective F := by
  classical
  have hlt_ne : ∀ ⦃i j : Fin m⦄, i < j → F i ≠ F j := fun i j hij heq ↦ by
    obtain ⟨_, x, _, hxj, hsub, hker⟩ := (isShellingOrder_iff_finset.mp hF).2 i j hij
    exact Finset.notMem_erase x (F j) (hker ▸ hsub (by rw [heq, Finset.inter_self]; exact hxj))
  intro i j heq
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact absurd heq (hlt_ne hij)
  · rfl
  · exact absurd heq.symm (hlt_ne hji)

/-- The prefix precomplex `⟨F_0, ..., F_{j - 1}⟩` generated by the facets strictly preceding `j`. -/
def ofFacetsPrefix {m : ℕ} (F : Fin m → Finset ι) (j : Fin m) : PreAbstractSimplicialComplex ι :=
  ofFacets (fun i : Fin j.val ↦ F ⟨i.val, i.isLt.trans j.isLt⟩)

/-- Definitional formula for `ofFacetsPrefix F j`. -/
theorem ofFacetsPrefix_def {m : ℕ} (F : Fin m → Finset ι) (j : Fin m) :
    ofFacetsPrefix F j = ofFacets (fun i : Fin j.val ↦ F ⟨i.val, i.isLt.trans j.isLt⟩) := by rfl

/-- Membership characterization for `ofFacetsPrefix F j`: a finite set `σ` is a face iff it is
nonempty and contained in some earlier facet `F i` (`i < j`). -/
@[simp, grind =]
theorem mem_ofFacetsPrefix_iff {m : ℕ} {F : Fin m → Finset ι} {j : Fin m} {σ : Finset ι} :
    σ ∈ ofFacetsPrefix F j ↔ σ.Nonempty ∧ ∃ i < j, σ ⊆ F i := by
  rw [ofFacetsPrefix_def, mem_ofFacets_iff]
  exact ⟨fun ⟨hσ, i, hsub⟩ ↦ ⟨hσ, ⟨i.val, i.isLt.trans j.isLt⟩, i.isLt, hsub⟩,
    fun ⟨hσ, i, hij, hsub⟩ ↦ ⟨hσ, ⟨i.val, hij⟩, hsub⟩⟩

/-- For `1 ≤ d` and `∀ j, (F j).card = d + 1`, `F` is a shelling order of dimension `d` iff for
every `j` with `0 < j.1`, the attachment intersection `ofFacetsPrefix F j ⊓ simplex (F j)` is
nonvoid, pure of dimension `d - 1`, and misses `F j`. -/
theorem isShellingOrder_iff_prefix_inf {d m : ℕ} {F : Fin m → Finset ι} (hd : 1 ≤ d)
    (hcard : ∀ j : Fin m, (F j).card = d + 1) :
    IsShellingOrder d F ↔ ∀ j : Fin m, 0 < j.val →
      ofFacetsPrefix F j ⊓ simplex (F j) ≠ ⊥ ∧
      (ofFacetsPrefix F j ⊓ simplex (F j)).IsPure (d - 1) ∧ F j ∉ ofFacetsPrefix F j := by
  classical
  constructor
  · intro hF j hj
    obtain ⟨_, hshell⟩ := isShellingOrder_iff_finset.mp hF
    have hnotMem : F j ∉ ofFacetsPrefix F j := fun hmem ↦ by
      obtain ⟨_, i, hij, hsub⟩ := mem_ofFacetsPrefix_iff.mp hmem
      exact hij.ne (hF.injective
        (Finset.eq_of_subset_of_card_le hsub (by rw [hcard i, hcard j])).symm)
    obtain ⟨k₀, x₀, hk₀j, hx₀j, _, hk₀er⟩ := hshell ⟨0, hj.trans j.isLt⟩ j hj
    have hne : ofFacetsPrefix F j ⊓ simplex (F j) ≠ ⊥ := fun hbot ↦ by
      have hρne : ((F j).erase x₀).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hx₀j, hcard j]; omega)
      have hρmem : (F j).erase x₀ ∈ ofFacetsPrefix F j ⊓ simplex (F j) :=
        mem_inf.mpr ⟨mem_ofFacetsPrefix_iff.mpr ⟨hρne, k₀, hk₀j, hk₀er ▸ Finset.inter_subset_left⟩,
          mem_simplex.mpr ⟨hρne, Finset.erase_subset x₀ (F j)⟩⟩
      rw [hbot] at hρmem; exact hρmem.elim
    refine ⟨hne, isPure_iff.mpr fun τ hτ ↦ ?_, hnotMem⟩
    obtain ⟨hτpre, hτsim⟩ := mem_inf.mp hτ
    obtain ⟨hτne, i, hij, hτi⟩ := mem_ofFacetsPrefix_iff.mp hτpre
    obtain ⟨k, x, hkj, hxj, hsub, hker⟩ := hshell i j hij
    have hτρ : τ ⊆ (F j).erase x := by
      rw [← hker]; exact (Finset.subset_inter hτi (mem_simplex.mp hτsim).2).trans hsub
    refine ⟨(F j).erase x, mem_inf.mpr ⟨mem_ofFacetsPrefix_iff.mpr
      ⟨hτne.mono hτρ, k, hkj, hker ▸ Finset.inter_subset_left⟩,
      mem_simplex.mpr ⟨hτne.mono hτρ, Finset.erase_subset x (F j)⟩⟩, hτρ, ?_⟩
    rw [Finset.card_erase_of_mem hxj, hcard j]; omega
  · intro hatt
    refine isShellingOrder_iff_finset.mpr ⟨hcard, fun i j hij ↦ ?_⟩
    obtain ⟨hne, hpure, hnotMem⟩ := hatt j (Nat.zero_lt_of_lt hij)
    have hexτ : ∃ τ ∈ ofFacetsPrefix F j ⊓ simplex (F j), F i ∩ F j ⊆ τ := by
      rcases (F i ∩ F j).eq_empty_or_nonempty with hemp | hne_inter
      · have hexL : ∃ τ, τ ∈ ofFacetsPrefix F j ⊓ simplex (F j) := by
          by_contra hall; push Not at hall
          exact hne (SetLike.ext fun τ ↦ ⟨fun h ↦ False.elim (hall τ h), False.elim⟩)
        obtain ⟨τ, hτ⟩ := hexL; exact ⟨τ, hτ, hemp ▸ Finset.empty_subset τ⟩
      · exact ⟨F i ∩ F j, mem_inf.mpr ⟨mem_ofFacetsPrefix_iff.mpr
          ⟨hne_inter, i, hij, Finset.inter_subset_left⟩,
          mem_simplex.mpr ⟨hne_inter, Finset.inter_subset_right⟩⟩, Finset.Subset.rfl⟩
    obtain ⟨τ, hτL, hsubτ⟩ := hexτ
    obtain ⟨ρ, hρL, hτρ, hρcard⟩ := isPure_iff.mp hpure τ hτL
    obtain ⟨hρpre, hρsim⟩ := mem_inf.mp hρL
    obtain ⟨_, k, hkj, hρk⟩ := mem_ofFacetsPrefix_iff.mp hρpre
    have hρj : ρ ⊆ F j := (mem_simplex.mp hρsim).2
    obtain ⟨x, hxj, hxρ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨hρj, fun heq ↦ by rw [heq, hcard j] at hρcard; omega⟩)
    have hρeq : ρ = (F j).erase x := Finset.eq_of_subset_of_card_le
      (Finset.subset_erase.mpr ⟨hρj, hxρ⟩)
      (by rw [Finset.card_erase_of_mem hxj, hcard j, hρcard]; omega)
    have hxnotk : x ∉ F k ∩ F j := fun hxk ↦ hnotMem (mem_ofFacetsPrefix_iff.mpr
      ⟨⟨x, hxj⟩, k, hkj, by
        rw [← Finset.insert_erase hxj, ← hρeq]
        exact Finset.insert_subset (Finset.mem_inter.mp hxk).1 hρk⟩)
    have hker : F k ∩ F j = (F j).erase x := Finset.Subset.antisymm
      (Finset.subset_erase.mpr ⟨Finset.inter_subset_right, hxnotk⟩)
      (hρeq ▸ Finset.subset_inter hρk hρj)
    exact ⟨k, x, hkj, hxj, (hsubτ.trans hτρ).trans (by rw [hρeq, hker]), hker⟩

/-- Restriction criterion: for a shelling order `F`, `j : Fin m`, and `σ ⊆ F j`, `σ` lies in an
earlier facet `F i` (`i < j`) iff `¬ restrictionSet F j ⊆ σ`. -/
theorem IsShellingOrder.exists_lt_subset_iff {d m : ℕ} {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F) {j : Fin m} {σ : Finset ι} (hσ : σ ⊆ F j) :
    (∃ i < j, σ ⊆ F i) ↔ ¬ restrictionSet F j ⊆ σ := by
  classical
  constructor
  · rintro ⟨i, hij, hσi⟩ hsub
    obtain ⟨k, x, hkj, hxj, hinter, hker⟩ := (isShellingOrder_iff_finset.mp hF).2 i j hij
    have hxR : x ∈ restrictionSet F j := mem_restrictionSet_iff_erase_subset.mpr
      ⟨hxj, k, hkj, hker ▸ Finset.inter_subset_left⟩
    exact Finset.notMem_erase x (F j) (hker ▸ hinter (Finset.subset_inter hσi hσ (hsub hxR)))
  · intro hnot
    obtain ⟨x, hxR, hxσ⟩ := Finset.not_subset.mp hnot
    obtain ⟨_, i, hij, hier⟩ := mem_restrictionSet_iff_erase_subset.mp hxR
    exact ⟨i, hij, (Finset.subset_erase.mpr ⟨hσ, hxσ⟩).trans hier⟩

/-- The restriction set of the initial facet `F ⟨0, hm⟩` is always empty. -/
@[simp]
theorem restrictionSet_zero {m : ℕ} (F : Fin m → Finset ι) (hm : 0 < m) :
    restrictionSet F ⟨0, hm⟩ = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hx ↦
    let ⟨_, i, hi, _⟩ := mem_restrictionSet_iff.mp hx; Nat.not_lt_zero i.val hi

/-- In a shelling order `F`, every positive-index facet `F j` (`0 < j.1`) has a nonempty
restriction set. -/
theorem IsShellingOrder.restrictionSet_nonempty {d m : ℕ} {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F) {j : Fin m} (hj : 0 < j.val) : (restrictionSet F j).Nonempty :=
  Finset.ne_empty_iff_nonempty.mp fun hemp ↦
    (hF.exists_lt_subset_iff (Finset.empty_subset (F j))).mp
      ⟨⟨0, hj.trans j.isLt⟩, hj, Finset.empty_subset _⟩ (hemp ▸ Finset.Subset.rfl)

/-- Boolean interval partition: in a nonempty shelling order `F` (`0 < m`), every augmented face
`σ` (`σ = ∅ ∨ σ ∈ ofFacets F`) belongs to a unique Boolean interval `[restrictionSet F j, F j]`. -/
theorem IsShellingOrder.existsUnique_restrictionSet_subset {d m : ℕ} {F : Fin m → Finset ι}
    (hm : 0 < m) (hF : IsShellingOrder d F) {σ : Finset ι} (hσ : σ = ∅ ∨ σ ∈ ofFacets F) :
    ∃! j : Fin m, restrictionSet F j ⊆ σ ∧ σ ⊆ F j := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun j ↦ σ ⊆ F j
  have hSne : S.Nonempty := by
    rcases hσ with rfl | hσF
    · exact ⟨⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.empty_subset _⟩⟩
    · obtain ⟨_, j, hj⟩ := mem_ofFacets_iff.mp hσF
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let j₀ : Fin m := S.min' hSne
  have hj₀S : σ ⊆ F j₀ := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have hno_lt : ¬ ∃ i < j₀, σ ⊆ F i := fun ⟨i, hij₀, hσi⟩ ↦
    hij₀.not_ge (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσi⟩))
  refine ⟨j₀, ⟨not_not.mp ((hF.exists_lt_subset_iff hj₀S).not.mp hno_lt), hj₀S⟩,
    fun j ⟨hRj, hσj⟩ ↦ ?_⟩
  have hj₀_le : j₀ ≤ j := Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσj⟩)
  by_contra hjne
  exact (hF.exists_lt_subset_iff hσj).mp ⟨j₀, lt_of_le_of_ne hj₀_le (Ne.symm hjne), hj₀S⟩ hRj

end IntervalPartition

/-! ### 3. McMullen's `h`-polynomial formula, `h`-vector nonnegativity, and collapsibility -/
section McMullenAndCollapse

variable {ι : Type*}

/-- McMullen's `h`-polynomial formula: for a nonempty shelling order `F` (`0 < m`) of dimension `d`,
`(ofFacets F).hPolynomial (d + 1) = ∑ j, X ^ (restrictionSet F j).card`. -/
theorem IsShellingOrder.hPolynomial_ofFacets {d m : ℕ} {F : Fin m → Finset ι} (hm : 0 < m)
    (hF : IsShellingOrder d F) :
    (ofFacets F).hPolynomial (d + 1) = ∑ j : Fin m, Polynomial.X ^ (restrictionSet F j).card := by
  classical
  let I (j : Fin m) : Finset (Finset ι) := Finset.Icc (restrictionSet F j) (F j)
  let A : Finset (Finset ι) := Finset.univ.biUnion I
  have haug_of_mem : ∀ {j : Fin m} {σ : Finset ι}, σ ∈ I j → σ = ∅ ∨ σ ∈ ofFacets F :=
    fun {j σ} hσ ↦ σ.eq_empty_or_nonempty.imp id fun hne ↦
      mem_ofFacets_iff.mpr ⟨hne, j, (Finset.mem_Icc.mp hσ).2⟩
  have hdisj : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint I :=
    fun j₁ _ j₂ _ hjne ↦ Finset.disjoint_left.mpr fun σ h₁ h₂ ↦ hjne <|
      (hF.existsUnique_restrictionSet_subset hm (haug_of_mem h₁)).unique
        (Finset.mem_Icc.mp h₁) (Finset.mem_Icc.mp h₂)
  have hA : ∀ σ, σ ∈ A ↔ σ = ∅ ∨ σ ∈ ofFacets F := fun σ ↦ by
    simp only [A, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hσ⟩ ↦ haug_of_mem hσ, fun hσ ↦
      let ⟨j, hj, _⟩ := hF.existsUnique_restrictionSet_subset hm hσ; ⟨j, Finset.mem_Icc.mpr hj⟩⟩
  have hd : ∀ σ ∈ ofFacets F, σ.card ≤ d + 1 := fun _ hσ ↦ (isPure_ofFacets hF.1).card_le hσ
  rw [hPolynomial_eq_sum_augFaces hA hd, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let R := restrictionSet F j
  let S := F j \ R
  have hRsub : R ⊆ F j := restrictionSet_subset F j
  have hcardRS : R.card + S.card = d + 1 := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hRsub,
      hF.1 j]
  have hbij : ∑ σ ∈ I j,
        (Polynomial.X : Polynomial ℤ) ^ σ.card * (1 - Polynomial.X) ^ (d + 1 - σ.card) =
      ∑ τ ∈ S.powerset, (Polynomial.X : Polynomial ℤ) ^ R.card *
        (Polynomial.X ^ τ.card * (1 - Polynomial.X) ^ (S.card - τ.card)) := by
    refine Finset.sum_bij (fun σ _ ↦ σ \ R)
      (fun _ hσ ↦ Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff (Finset.mem_Icc.mp hσ).2 Finset.Subset.rfl))
      (fun σ₁ h₁ σ₂ h₂ heq ↦ by
        rw [← Finset.union_sdiff_of_subset (Finset.mem_Icc.mp h₁).1, heq,
          Finset.union_sdiff_of_subset (Finset.mem_Icc.mp h₂).1])
      (fun τ hτ ↦
        have hτS := Finset.mem_powerset.mp hτ
        ⟨R ∪ τ, Finset.mem_Icc.mpr ⟨Finset.subset_union_left,
          Finset.union_subset hRsub (hτS.trans Finset.sdiff_subset)⟩,
          Finset.union_sdiff_cancel_left (Finset.disjoint_sdiff.mono_right hτS)⟩)
      fun σ hσ ↦ ?_
    obtain ⟨hRσ, hσF⟩ := Finset.mem_Icc.mp hσ
    have hcardσ : σ.card = R.card + (σ \ R).card := by
      conv_lhs => rw [← Finset.union_sdiff_of_subset hRσ]
      exact Finset.card_union_of_disjoint Finset.disjoint_sdiff
    have hτle : (σ \ R).card ≤ S.card :=
      Finset.card_le_card (Finset.sdiff_subset_sdiff hσF Finset.Subset.rfl)
    rw [hcardσ, pow_add, show d + 1 - (R.card + (σ \ R).card) = S.card - (σ \ R).card by omega,
      mul_assoc]
  have hsum : ∑ τ ∈ S.powerset,
      (Polynomial.X : Polynomial ℤ) ^ τ.card * (1 - Polynomial.X) ^ (S.card - τ.card) = 1 := by
    have hprod :=
      Finset.prod_add (fun _ ↦ (Polynomial.X : Polynomial ℤ)) (fun _ ↦ 1 - Polynomial.X) S
    simp only [add_sub_cancel, Finset.prod_const_one, Finset.prod_const] at hprod
    refine (Finset.sum_congr rfl fun τ hτ ↦ ?_).trans hprod.symm
    rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hτ)]
  rw [hbij, ← Finset.mul_sum, hsum, mul_one]

/-- McMullen's `h`-vector formula: for a nonempty shelling order `F` (`0 < m`) of dimension `d`,
`h_k(ofFacets F, d + 1)` counts the facets `j` whose restriction set has cardinality `k`. -/
theorem IsShellingOrder.hNumber_ofFacets {d m : ℕ} {F : Fin m → Finset ι} (hm : 0 < m)
    (hF : IsShellingOrder d F) (k : ℕ) :
    (ofFacets F).hNumber (d + 1) k =
      ((Finset.univ.filter fun j : Fin m ↦ (restrictionSet F j).card = k).card : ℤ) := by
  rw [← coeff_hPolynomial, hF.hPolynomial_ofFacets hm, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  rw [← Finset.sum_filter, Finset.filter_congr (fun _ _ ↦ eq_comm), Finset.sum_const, nsmul_one]

/-- Every nonvoid precomplex `K` shellable of dimension `d` has nonnegative `h`-numbers
`0 ≤ K.hNumber (d + 1) k` for all `k : ℕ`. -/
theorem IsShellable.hNumber_nonneg {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hKbot : K ≠ ⊥)
    (hK : K.IsShellable d) (k : ℕ) : 0 ≤ K.hNumber (d + 1) k := by
  obtain ⟨m, F, hF, rfl⟩ := isShellable_iff.mp hK
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact absurd (ofFacets_zero F) hKbot
  · rw [hF.hNumber_ofFacets hm k]; exact Nat.cast_nonneg _

private theorem restrictionSet_card_eq_iff {d m : ℕ} {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F) (j : Fin m) :
    (restrictionSet F j).card = d + 1 ↔ restrictionSet F j = F j :=
  ⟨fun hc ↦ Finset.eq_of_subset_of_card_le (restrictionSet_subset F j) (by rw [hc, hF.1 j]),
    fun heq ↦ heq ▸ hF.1 j⟩

/-- For a nonempty shelling order `F` (`0 < m`) of dimension `d`, the reduced Euler characteristic
of `ofFacets F` equals `(-1)^d` times the number of spanning facets (`restrictionSet F j = F j`). -/
theorem IsShellingOrder.reducedEulerChar_ofFacets [DecidableEq ι] {d m : ℕ} {F : Fin m → Finset ι}
    (hm : 0 < m) (hF : IsShellingOrder d F) :
    (ofFacets F).reducedEulerChar =
      (-1 : ℤ) ^ d * ((Finset.univ.filter fun j : Fin m ↦ restrictionSet F j = F j).card : ℤ) := by
  have hd : ∀ σ ∈ ofFacets F, σ.card ≤ d + 1 := fun _ hσ ↦ (isPure_ofFacets hF.1).card_le hσ
  have hself := hNumber_self (finite_faces_ofFacets F) hd
  rw [hF.hNumber_ofFacets hm (d + 1),
    Finset.filter_congr (fun j _ ↦ restrictionSet_card_eq_iff hF j)] at hself
  calc (ofFacets F).reducedEulerChar
      = ((-1 : ℤ) ^ d * (-1 : ℤ) ^ (d + 2)) * (ofFacets F).reducedEulerChar := by
          rw [← pow_add, show d + (d + 2) = 2 * (d + 1) by omega, pow_mul]; norm_num
    _ = (-1 : ℤ) ^ d * ((-1 : ℤ) ^ (d + 2) * (ofFacets F).reducedEulerChar) := mul_assoc _ _ _
    _ = (-1 : ℤ) ^ d * ((Finset.univ.filter fun j : Fin m ↦ restrictionSet F j = F j).card : ℤ) :=
          by rw [← hself]

/-- Decidability-free form of McMullen's reduced Euler characteristic formula via `Nat.card`. -/
theorem IsShellingOrder.reducedEulerChar_ofFacets_eq_natCard {d m : ℕ} {F : Fin m → Finset ι}
    (hm : 0 < m) (hF : IsShellingOrder d F) :
    (ofFacets F).reducedEulerChar =
      (-1 : ℤ) ^ d * (Nat.card {j : Fin m // restrictionSet F j = F j} : ℤ) := by
  classical
  rw [hF.reducedEulerChar_ofFacets hm, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- In a nonempty shelling order `F` (`0 < m`) of dimension `d`, no facet is spanning
(`∀ j, restrictionSet F j ≠ F j`) iff `(ofFacets F).hNumber (d + 1) (d + 1) = 0`. -/
theorem IsShellingOrder.forall_restrictionSet_ne_iff {d m : ℕ} {F : Fin m → Finset ι} (hm : 0 < m)
    (hF : IsShellingOrder d F) :
    (∀ j : Fin m, restrictionSet F j ≠ F j) ↔ (ofFacets F).hNumber (d + 1) (d + 1) = 0 := by
  classical
  rw [hF.hNumber_ofFacets hm (d + 1),
    Finset.filter_congr (fun j _ ↦ restrictionSet_card_eq_iff hF j), Nat.cast_eq_zero,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h j _ ↦ h j, fun h j ↦ h (Finset.mem_univ j)⟩

private def intervalStepComplex [DecidableEq ι] (L : PreAbstractSimplicialComplex ι)
    (R W : Finset ι) (a : ι) (S : Finset (Finset ι)) (hRne : R.Nonempty) (haW : a ∈ W)
    (haR : a ∉ R) (hprev : ∀ σ : Finset ι, σ.Nonempty → σ ⊆ W → ¬ R ⊆ σ → σ ∈ L)
    (hSB : S ⊆ Finset.Icc R (W.erase a))
    (hlow : ∀ ⦃τ₁ τ₂ : Finset ι⦄, τ₁ ∈ Finset.Icc R (W.erase a) → τ₂ ∈ S → τ₁ ⊆ τ₂ → τ₁ ∈ S) :
    PreAbstractSimplicialComplex ι where
  faces := L.faces ∪ (S : Set (Finset ι)) ∪ ((insert a ·) '' (S : Set (Finset ι)))
  isRelLowerSet_faces := by
    rintro σ ((hσL | hσS) | ⟨τ, hτS, rfl⟩)
    · obtain ⟨hne, hdown⟩ := L.isRelLowerSet_faces hσL
      exact ⟨hne, fun ρ hρσ hρne ↦ Or.inl (Or.inl (hdown hρσ hρne))⟩
    · obtain ⟨hRσ, hσW⟩ := Finset.mem_Icc.mp (hSB hσS)
      refine ⟨hRne.mono hRσ, fun ρ hρσ hρne ↦ ?_⟩
      by_cases hRρ : R ⊆ ρ
      · exact Or.inl (Or.inr (hlow (Finset.mem_Icc.mpr ⟨hRρ, hρσ.trans hσW⟩) hσS hρσ))
      · exact Or.inl (Or.inl (hprev ρ hρne (hρσ.trans (hσW.trans (Finset.erase_subset a W))) hRρ))
    · obtain ⟨_, hτW⟩ := Finset.mem_Icc.mp (hSB hτS)
      refine ⟨Finset.insert_nonempty a τ, fun ρ hρσ hρne ↦ ?_⟩
      have hσW : insert a τ ⊆ W :=
        Finset.insert_subset haW (hτW.trans (Finset.erase_subset a W))
      by_cases hRρ : R ⊆ ρ
      · have haτ : a ∉ τ := Finset.notMem_mono hτW (Finset.notMem_erase a W)
        have hρer_τ : ρ.erase a ⊆ τ := by
          simpa only [Finset.erase_insert haτ] using Finset.erase_subset_erase a hρσ
        have hρer_S : ρ.erase a ∈ S := hlow
          (Finset.mem_Icc.mpr ⟨Finset.subset_erase.mpr ⟨hRρ, haR⟩, hρer_τ.trans hτW⟩) hτS hρer_τ
        by_cases haρ : a ∈ ρ
        · exact Or.inr ⟨ρ.erase a, hρer_S, Finset.insert_erase haρ⟩
        · rw [← Finset.erase_eq_of_notMem haρ]; exact Or.inl (Or.inr hρer_S)
      · exact Or.inl (Or.inl (hprev ρ hρne (hρσ.trans hσW) hRρ))

private theorem collapsesTo_of_interval_attachment
    {L : PreAbstractSimplicialComplex ι} {R W : Finset ι} {a : ι} (hRne : R.Nonempty)
    (haW : a ∈ W) (haR : a ∉ R) (hRL : R ∉ L)
    (hprev : ∀ σ : Finset ι, σ.Nonempty → σ ⊆ W → ¬ R ⊆ σ → σ ∈ L) :
    CollapsesTo (L ⊔ simplex W) L := by
  classical
  have hnotL : ∀ {ω : Finset ι}, R ⊆ ω → ω ∉ L := fun hRω hωL ↦
    hRL ((L.isRelLowerSet_faces hωL).2 hRω hRne)
  have hstep : ∀ (n : ℕ) (S : Finset (Finset ι)) (hn : S.card = n)
      (hSB : S ⊆ Finset.Icc R (W.erase a))
      (hlow : ∀ ⦃τ₁ τ₂ : Finset ι⦄, τ₁ ∈ Finset.Icc R (W.erase a) → τ₂ ∈ S → τ₁ ⊆ τ₂ → τ₁ ∈ S),
      CollapsesTo (intervalStepComplex L R W a S hRne haW haR hprev hSB hlow) L := by
    intro n; induction n with
    | zero =>
      intro S hn hSB hlow
      obtain rfl : S = ∅ := Finset.card_eq_zero.mp hn
      have heq : intervalStepComplex L R W a ∅ hRne haW haR hprev hSB hlow = L :=
        SetLike.ext fun σ ↦ by
          change ((σ ∈ L ∨ σ ∈ (∅ : Finset _)) ∨ ∃ τ ∈ (∅ : Finset _), insert a τ = σ) ↔ σ ∈ L
          simp
      rw [heq]
    | succ k ih =>
      intro S hn hSB hlow
      obtain ⟨τ, hτS, hmax⟩ := S.exists_max_image Finset.card (Finset.card_pos.mp (by omega))
      obtain ⟨hRτ, hτW⟩ := Finset.mem_Icc.mp (hSB hτS)
      have haτ : a ∉ τ := Finset.notMem_mono hτW (Finset.notMem_erase a W)
      let M := intervalStepComplex L R W a S hRne haW haR hprev hSB hlow
      have hSB' : S.erase τ ⊆ Finset.Icc R (W.erase a) := (Finset.erase_subset τ S).trans hSB
      have hlow' : ∀ ⦃τ₁ τ₂ : Finset ι⦄,
          τ₁ ∈ Finset.Icc R (W.erase a) → τ₂ ∈ S.erase τ → τ₁ ⊆ τ₂ → τ₁ ∈ S.erase τ := by
        intro τ₁ τ₂ h₁ h₂ hsub
        obtain ⟨h₂ne, h₂S⟩ := Finset.mem_erase.mp h₂
        refine Finset.mem_erase.mpr ⟨?_, hlow h₁ h₂S hsub⟩
        rintro rfl; exact h₂ne (Finset.eq_of_subset_of_card_le hsub (hmax τ₂ h₂S)).symm
      let M' := intervalStepComplex L R W a (S.erase τ) hRne haW haR hprev hSB' hlow'
      have hfree : IsFreePair M τ (insert a τ) := by
        refine ⟨Or.inl (Or.inr hτS), Or.inr ⟨τ, hτS, rfl⟩, Finset.ssubset_insert haτ, ?_⟩
        rintro ω ((hωL | hωS) | ⟨τ', hτ'S, rfl⟩) hτω
        · exact False.elim (hnotL (hRτ.trans hτω) hωL)
        · exact Or.inl (Finset.eq_of_subset_of_card_le hτω (hmax ω hωS)).symm
        · have hττ' : τ ⊆ τ' := (Finset.subset_insert_iff_of_notMem haτ).mp hτω
          exact Or.inr
            (congrArg (insert a) (Finset.eq_of_subset_of_card_le hττ' (hmax τ' hτ'S)).symm)
      have hdel : M' = deletion M τ := SetLike.ext fun ω ↦ by
        rw [mem_deletion, mem_deletion_of_isFreePair M hfree]
        constructor
        · rintro ((hωL | hωS') | ⟨τ', hτ'S', rfl⟩)
          · exact ⟨Or.inl (Or.inl hωL), fun h ↦ hnotL hRτ (h ▸ hωL),
              fun h ↦ hnotL (hRτ.trans (Finset.subset_insert a τ)) (h ▸ hωL)⟩
          · obtain ⟨hneτ, hωS⟩ := Finset.mem_erase.mp hωS'
            have haω : a ∉ ω :=
              Finset.notMem_mono (Finset.mem_Icc.mp (hSB hωS)).2 (Finset.notMem_erase a W)
            exact ⟨Or.inl (Or.inr hωS), hneτ, fun h ↦ haω (h ▸ Finset.mem_insert_self a τ)⟩
          · obtain ⟨hneτ, hτ'S⟩ := Finset.mem_erase.mp hτ'S'
            have haτ' : a ∉ τ' :=
              Finset.notMem_mono (Finset.mem_Icc.mp (hSB hτ'S)).2 (Finset.notMem_erase a W)
            refine ⟨Or.inr ⟨τ', hτ'S, rfl⟩, fun h ↦ haτ (h ▸ Finset.mem_insert_self a τ'),
              fun hins ↦ hneτ ?_⟩
            simpa only [Finset.erase_insert haτ', Finset.erase_insert haτ] using
              congrArg (fun s : Finset ι ↦ s.erase a) hins
        · rintro ⟨((hωL | hωS) | ⟨τ', hτ'S, rfl⟩), hne₁, hne₂⟩
          · exact Or.inl (Or.inl hωL)
          · exact Or.inl (Or.inr (Finset.mem_erase.mpr ⟨hne₁, hωS⟩))
          · exact Or.inr ⟨τ', Finset.mem_erase.mpr ⟨fun h ↦ hne₂ (h ▸ rfl), hτ'S⟩, rfl⟩
      have hcard' : (S.erase τ).card = k := by rw [Finset.card_erase_of_mem hτS, hn]; omega
      exact CollapsesTo.head (ElementaryCollapsesTo.of_isFreePair hfree hdel)
        (ih (S.erase τ) hcard' hSB' hlow')
  let B₀ := Finset.Icc R (W.erase a)
  have hlow₀ : ∀ ⦃τ₁ τ₂ : Finset ι⦄, τ₁ ∈ B₀ → τ₂ ∈ B₀ → τ₁ ⊆ τ₂ → τ₁ ∈ B₀ := fun _ _ h₁ _ _ ↦ h₁
  have htop : L ⊔ simplex W =
      intervalStepComplex L R W a B₀ hRne haW haR hprev Finset.Subset.rfl hlow₀ :=
    SetLike.ext fun σ ↦ by
      change σ ∈ L ⊔ simplex W ↔ (σ ∈ L ∨ σ ∈ B₀) ∨ ∃ τ ∈ B₀, insert a τ = σ
      rw [mem_sup, mem_simplex]
      constructor
      · rintro (hσL | ⟨hσne, hσW⟩)
        · exact Or.inl (Or.inl hσL)
        · by_cases hRσ : R ⊆ σ
          · by_cases haσ : a ∈ σ
            · exact Or.inr ⟨σ.erase a, Finset.mem_Icc.mpr
                ⟨Finset.subset_erase.mpr ⟨hRσ, haR⟩, Finset.erase_subset_erase a hσW⟩,
                Finset.insert_erase haσ⟩
            · exact Or.inl (Or.inr (Finset.mem_Icc.mpr ⟨hRσ, Finset.subset_erase.mpr ⟨hσW, haσ⟩⟩))
          · exact Or.inl (Or.inl (hprev σ hσne hσW hRσ))
      · rintro ((hσL | hσB) | ⟨τ, hτB, rfl⟩)
        · exact Or.inl hσL
        · obtain ⟨hRσ, hσW⟩ := Finset.mem_Icc.mp hσB
          exact Or.inr ⟨hRne.mono hRσ, hσW.trans (Finset.erase_subset a W)⟩
        · obtain ⟨_, hτW⟩ := Finset.mem_Icc.mp hτB
          exact Or.inr ⟨Finset.insert_nonempty a τ,
            Finset.insert_subset haW (hτW.trans (Finset.erase_subset a W))⟩
  rw [htop]; exact hstep B₀.card B₀ rfl Finset.Subset.rfl hlow₀

/-- Non-spanning collapsibility: if `F` is a nonempty shelling order (`0 < m`) with
`∀ j, restrictionSet F j ≠ F j`, then for every `v ∈ F ⟨0, hm⟩`, `ofFacets F` collapses to
`point v`. -/
theorem IsShellingOrder.collapsesTo_point_ofFacets {d m : ℕ} {F : Fin m → Finset ι} (hm : 0 < m)
    (hF : IsShellingOrder d F) (hno : ∀ j : Fin m, restrictionSet F j ≠ F j) {v : ι}
    (hv : v ∈ F ⟨0, hm⟩) : CollapsesTo (ofFacets F) (point v) := by
  have hind : ∀ (r : ℕ) (hr_pos : 0 < r) (hr : r ≤ m),
      CollapsesTo (ofFacets (fun i : Fin r ↦ F ⟨i.val, i.isLt.trans_le hr⟩)) (point v) := by
    intro r; induction r with
    | zero => intro hr_pos; exact absurd hr_pos (Nat.lt_irrefl 0)
    | succ r ih =>
      intro _ hr1
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · have hfun : (fun i : Fin 1 ↦ F ⟨i.val, i.isLt.trans_le hr1⟩) = fun _ : Fin 1 ↦ F ⟨0, hm⟩ :=
          funext fun i ↦ congrArg F (Fin.ext (Nat.lt_one_iff.mp i.isLt))
        rw [hfun, ofFacets_singleton]; exact collapsesTo_point_simplex hv
      · classical
        let j : Fin m := ⟨r, hr1⟩
        have hpre_eq : ofFacets (fun i : Fin r ↦ F ⟨i.val, i.isLt.trans_le
            (Nat.le_of_succ_le hr1)⟩) =
            ofFacetsPrefix F j := rfl
        have hsucc_eq : ofFacets (fun i : Fin (r + 1) ↦ F ⟨i.val, i.isLt.trans_le hr1⟩) =
            ofFacetsPrefix F j ⊔ simplex (F j) := SetLike.ext fun σ ↦ by
          rw [mem_ofFacets_iff, mem_sup, mem_ofFacetsPrefix_iff, mem_simplex]
          constructor
          · rintro ⟨hσne, i, hσi⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hlt | heq
            · exact Or.inl ⟨hσne, ⟨i.val, i.isLt.trans_le hr1⟩, hlt, hσi⟩
            · exact Or.inr ⟨hσne, (Fin.ext heq : (⟨i.val, i.isLt.trans_le hr1⟩ : Fin m) = j) ▸ hσi⟩
          · rintro (⟨hσne, i, hij, hσi⟩ | ⟨hσne, hσj⟩)
            · exact ⟨hσne, ⟨i.val, Nat.lt_succ_of_lt hij⟩, hσi⟩
            · exact ⟨hσne, ⟨r, Nat.lt_succ_self r⟩, hσj⟩
        obtain ⟨a, haW, haR⟩ := Finset.exists_of_ssubset
          (Finset.ssubset_iff_subset_ne.mpr ⟨restrictionSet_subset F j, hno j⟩)
        have hRL : restrictionSet F j ∉ ofFacetsPrefix F j := fun hmem ↦ by
          obtain ⟨_, i, hij, hsub⟩ := mem_ofFacetsPrefix_iff.mp hmem
          exact (hF.exists_lt_subset_iff (restrictionSet_subset F j)).mp ⟨i, hij, hsub⟩
            Finset.Subset.rfl
        have hprev : ∀ σ : Finset ι, σ.Nonempty → σ ⊆ F j → ¬ restrictionSet F j ⊆ σ →
            σ ∈ ofFacetsPrefix F j := fun σ hσne hσW hnotR ↦
          let ⟨i, hij, hσi⟩ := (hF.exists_lt_subset_iff hσW).mpr hnotR
          mem_ofFacetsPrefix_iff.mpr ⟨hσne, i, hij, hσi⟩
        rw [hsucc_eq]
        exact (collapsesTo_of_interval_attachment (hF.restrictionSet_nonempty hr_pos)
          haW haR hRL hprev).trans (hpre_eq ▸ ih hr_pos (Nat.le_of_succ_le hr1))
  exact hind m hm le_rfl

/-- If `F` is a nonempty shelling order (`0 < m`) with `∀ j, restrictionSet F j ≠ F j`, then
`ofFacets F` is collapsible. -/
theorem IsShellingOrder.collapsible_ofFacets {d m : ℕ} {F : Fin m → Finset ι} (hm : 0 < m)
    (hF : IsShellingOrder d F) (hno : ∀ j : Fin m, restrictionSet F j ≠ F j) :
    Collapsible (ofFacets F) := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hF.1 ⟨0, hm⟩]; omega)
  exact collapsible_iff.mpr ⟨v, hF.collapsesTo_point_ofFacets hm hno hv⟩

/-- Every nonvoid precomplex `K` shellable of dimension `d` with `K.hNumber (d + 1) (d + 1) = 0` is
collapsible. -/
theorem IsShellable.collapsible_of_hNumber_eq_zero {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hKbot : K ≠ ⊥) (hK : K.IsShellable d) (hh : K.hNumber (d + 1) (d + 1) = 0) :
    Collapsible K := by
  obtain ⟨m, F, hF, rfl⟩ := isShellable_iff.mp hK
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact absurd (ofFacets_zero F) hKbot
  · exact hF.collapsible_ofFacets hm ((hF.forall_restrictionSet_ne_iff hm).mpr hh)

end McMullenAndCollapse

/-! ### 4. Simplex and simplex-boundary shellings versus disconnected pure one-complexes -/
section Witnesses

variable {ι : Type*}

/-- Every finite simplex `simplex V` with `V.card = d + 1` is shellable of dimension `d`. -/
theorem isShellable_simplex {V : Finset ι} {d : ℕ} (hV : V.card = d + 1) :
    (simplex V).IsShellable d :=
  ⟨1, fun _ ↦ V, ⟨fun _ ↦ hV, fun i j hij ↦ absurd hij (by have := i.isLt; have := j.isLt; omega)⟩,
    (ofFacets_singleton V).symm⟩

/-- Every simplex boundary `simplexBoundary V` with `V.card = d + 2` is shellable of dimension `d`
by ordering `V` via `Fin (d + 2) ≃ V` and listing the facets `V.erase (e j)`. -/
theorem isShellable_simplexBoundary {V : Finset ι} {d : ℕ} (hV : V.card = d + 2) :
    (simplexBoundary V).IsShellable d := by
  classical
  let e : Fin (d + 2) ≃ V := (Fintype.equivFinOfCardEq (by simp [hV])).symm
  let F : Fin (d + 2) → Finset ι := fun j ↦ V.erase (e j).val
  have hshell : IsShellingOrder d F := by
    refine isShellingOrder_iff_finset.mpr ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
    · dsimp only [F]; rw [Finset.card_erase_of_mem (e j).property, hV]; omega
    · refine ⟨i, (e i).val, hij, Finset.mem_erase.mpr ⟨fun h ↦ hij.ne
        (e.injective (Subtype.ext h)), (e i).property⟩, Finset.Subset.rfl, ?_⟩
      dsimp only [F]; ext y; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
  refine ⟨d + 2, F, hshell, SetLike.ext fun σ ↦ ?_⟩
  rw [mem_simplexBoundary, mem_ofFacets_iff]
  constructor
  · rintro ⟨hσne, hσV⟩
    obtain ⟨v, hvV, hvσ⟩ := Finset.exists_of_ssubset hσV
    refine ⟨hσne, e.symm ⟨v, hvV⟩, ?_⟩
    dsimp only [F]
    rw [show (e (e.symm ⟨v, hvV⟩)).val = v from congrArg Subtype.val (e.apply_symm_apply ⟨v, hvV⟩)]
    exact Finset.subset_erase.mpr ⟨hσV.subset, hvσ⟩
  · exact fun ⟨hσne, j, hσj⟩ ↦ ⟨hσne, hσj.trans_ssubset (Finset.erase_ssubset (e j).property)⟩

/-- The pure `1`-dimensional precomplex on `Fin 4` generated by the two disjoint edges `{0, 1}`
and `{2, 3}`. -/
def disjointTwoEdges : PreAbstractSimplicialComplex (Fin 4) := simplex {0, 1} ⊔ simplex {2, 3}

/-- Definitional formula for `disjointTwoEdges`. -/
theorem disjointTwoEdges_def :
    disjointTwoEdges = simplex ({0, 1} : Finset (Fin 4)) ⊔ simplex {2, 3} := by rfl

/-- Membership characterization for `disjointTwoEdges`: a finite set `σ` is a face iff it is
nonempty and contained in `{0, 1}` or `{2, 3}`. -/
@[simp, grind =]
theorem mem_disjointTwoEdges {σ : Finset (Fin 4)} :
    σ ∈ disjointTwoEdges ↔ σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {2, 3}) := by
  rw [disjointTwoEdges_def, mem_sup, mem_simplex, mem_simplex, and_or_left]

/-- `disjointTwoEdges` is pure of dimension `1`. -/
theorem isPure_disjointTwoEdges : disjointTwoEdges.IsPure 1 :=
  isPure_iff.mpr fun _ hσ ↦ by
    obtain ⟨_, hsub | hsub⟩ := mem_disjointTwoEdges.mp hσ
    · exact ⟨{0, 1}, mem_disjointTwoEdges.mpr ⟨by simp, Or.inl Finset.Subset.rfl⟩, hsub, by decide⟩
    · exact ⟨{2, 3}, mem_disjointTwoEdges.mpr ⟨by simp, Or.inr Finset.Subset.rfl⟩, hsub, by decide⟩

/-- The disconnected pure one-complex `disjointTwoEdges` on `Fin 4` is not shellable of
dimension `1`. -/
theorem not_isShellable_disjointTwoEdges : ¬ disjointTwoEdges.IsShellable 1 := by
  rintro ⟨m, F, hF, heq⟩
  have htwo : ∀ j : Fin m, F j = {0, 1} ∨ F j = {2, 3} := fun j ↦ by
    have hmem : F j ∈ disjointTwoEdges := heq ▸ mem_ofFacets_iff.mpr
      ⟨Finset.card_pos.mp (by rw [hF.1 j]; decide), j, Finset.Subset.rfl⟩
    obtain ⟨_, hsub | hsub⟩ := mem_disjointTwoEdges.mp hmem
    · exact Or.inl (Finset.eq_of_subset_of_card_le hsub (by rw [hF.1 j]; decide))
    · exact Or.inr (Finset.eq_of_subset_of_card_le hsub (by rw [hF.1 j]; decide))
  have hm01 : ({0, 1} : Finset (Fin 4)) ∈ ofFacets F :=
    heq ▸ mem_disjointTwoEdges.mpr ⟨by simp, Or.inl Finset.Subset.rfl⟩
  have hm23 : ({2, 3} : Finset (Fin 4)) ∈ ofFacets F :=
    heq ▸ mem_disjointTwoEdges.mpr ⟨by simp, Or.inr Finset.Subset.rfl⟩
  obtain ⟨_, j₁, hj₁⟩ := mem_ofFacets_iff.mp hm01
  obtain ⟨_, j₂, hj₂⟩ := mem_ofFacets_iff.mp hm23
  have hFj₁ : F j₁ = {0, 1} := (Finset.eq_of_subset_of_card_le hj₁ (by rw [hF.1 j₁]; decide)).symm
  have hFj₂ : F j₂ = {2, 3} := (Finset.eq_of_subset_of_card_le hj₂ (by rw [hF.1 j₂]; decide)).symm
  have hjne : j₁ ≠ j₂ := fun h ↦
    absurd (hFj₁.symm.trans (h ▸ hFj₂) : ({0, 1} : Finset (Fin 4)) = {2, 3}) (by decide)
  have hm_ge : 2 ≤ m := by
    have := j₁.isLt; have := j₂.isLt; have := Fin.val_ne_of_ne hjne; omega
  have himg : Finset.univ.image F ⊆ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) := fun τ hτ ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hτ; rcases htwo j with h | h <;> simp [h]
  have hm_le : m ≤ 2 :=
    calc m = (Finset.univ.image F).card := by
            rw [Finset.card_image_of_injective _ hF.injective, Finset.card_fin]
      _ ≤ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))).card := Finset.card_le_card himg
      _ ≤ 2 := by decide
  obtain rfl : m = 2 := by omega
  obtain ⟨k, x, _, hx, _, hker⟩ := (isShellingOrder_iff_finset.mp hF).2 (0 : Fin 2) 1 (by decide)
  obtain rfl : k = 0 := Fin.ext (by have := k.isLt; omega)
  have hinter : F 0 ∩ F 1 = ∅ := by
    have h01_ne : F 0 ≠ F 1 := fun h ↦ absurd (hF.injective h) (by decide)
    rcases htwo 0 with h0 | h0 <;> rcases htwo 1 with h1 | h1
    · exact absurd (h0.trans h1.symm) h01_ne
    · rw [h0, h1]; decide
    · rw [h0, h1]; decide
    · exact absurd (h0.trans h1.symm) h01_ne
  have hcard_er : ((F 1).erase x).card = 1 := by rw [Finset.card_erase_of_mem hx, hF.1 1]
  rw [← hker, hinter, Finset.card_empty] at hcard_er
  exact Nat.zero_ne_one hcard_er

/-- Non-vacuity positive witness: there exists a `1`-dimensional shellable precomplex on `Fin 4`. -/
theorem exists_isShellable_fin_four :
    ∃ K : PreAbstractSimplicialComplex (Fin 4), K.IsShellable 1 :=
  ⟨simplexBoundary {0, 1, 2}, isShellable_simplexBoundary (by decide)⟩

/-- Non-tautology negative witness: there exists a pure `1`-dimensional precomplex on `Fin 4` that
is not shellable of dimension `1`. -/
theorem exists_isPure_not_isShellable_fin_four :
    ∃ K : PreAbstractSimplicialComplex (Fin 4), K.IsPure 1 ∧ ¬ K.IsShellable 1 :=
  ⟨disjointTwoEdges, isPure_disjointTwoEdges, not_isShellable_disjointTwoEdges⟩

/-- Non-vacuity positive witness for `IsShellingOrder` on `Fin 2 → Finset (Fin 4)`. -/
theorem exists_isShellingOrder_fin_four :
    ∃ F : Fin 2 → Finset (Fin 4), IsShellingOrder 1 F := by
  refine ⟨![{0, 1}, {1, 2}], isShellingOrder_iff_finset.mpr ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · fin_cases j <;> decide
  · obtain rfl : i = 0 := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    obtain rfl : j = 1 := Fin.ext (by have := j.isLt; omega)
    exact ⟨0, 2, by decide, by decide, Finset.Subset.rfl, by decide⟩

/-- Non-tautology negative witness for `IsShellingOrder` on `Fin 2 → Finset (Fin 4)`. -/
theorem exists_not_isShellingOrder_fin_four :
    ∃ F : Fin 2 → Finset (Fin 4), ¬ IsShellingOrder 1 F :=
  ⟨fun _ ↦ {0, 1}, fun hF ↦ absurd (hF.injective rfl : (0 : Fin 2) = 1) (by decide)⟩

end Witnesses
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

/-- The standard `(d + 1)`-simplex boundary `standardSuccSimplexBoundary d` is shellable of
dimension `d`. -/
theorem isShellable_standardSuccSimplexBoundary (d : ℕ) :
    (standardSuccSimplexBoundary d).IsShellable d := by
  rw [isShellable_def, standardSuccSimplexBoundary_toPreAbstractSimplicialComplex]
  exact PreAbstractSimplicialComplex.isShellable_simplexBoundary (by simp)

/-- Non-vacuity positive witness for `AbstractSimplicialComplex.IsShellable` on `Fin 3`. -/
theorem exists_isShellable_fin_three :
    ∃ K : AbstractSimplicialComplex (Fin 3), K.IsShellable 1 :=
  ⟨standardSuccSimplexBoundary 1, isShellable_standardSuccSimplexBoundary 1⟩

/-- Non-tautology negative witness for `AbstractSimplicialComplex.IsShellable` on `Fin 3`. -/
theorem exists_not_isShellable_fin_three :
    ∃ K : AbstractSimplicialComplex (Fin 3), ¬ K.IsShellable 1 := by
  refine ⟨⊥, fun h ↦ ?_⟩
  have hpure := PreAbstractSimplicialComplex.isPure_iff.mp h.isPure
  obtain ⟨τ, hτ, _, hcard⟩ := hpure {0} ((⊥ : AbstractSimplicialComplex (Fin 3)).singleton_mem 0)
  obtain ⟨v, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hτ
  simp at hcard

end AbstractSimplicialComplex
