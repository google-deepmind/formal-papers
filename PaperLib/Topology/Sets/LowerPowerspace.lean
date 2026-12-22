module

public import Mathlib.Topology.Order.UpperLowerSetTopology
public import Mathlib.Topology.Sets.Closeds

import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Lower Powerspaces, Quasi-Polish Spaces, and Posite Cover Presentations

This module develops the lower powerspace $\mathcal{F}(X)$ of closed subsets of a topological
space $X$ with the lower Vietoris topology, Sierpiński-cube embeddings and $\boldsymbol{\Pi}^0_2$
subsets in de Brecht's theory of quasi-Polish spaces, countable posite cover presentations,
open-cover co-ideals, $\triangleright$-prime filters, the Baire property of quasi-Polish spaces,
and quasi-Polishness of $\mathcal{F}(X)$.

## Main declarations

- `TopologicalSpace.LowerPowerspace`, `TopologicalSpace.LowerPowerspace.orderIsoCloseds`,
  `TopologicalSpace.LowerPowerspace.diamond`, `TopologicalSpace.LowerPowerspace.map`,
  `TopologicalSpace.LowerPowerspace.basisEval`: lower powerspace $\mathcal{F}(X)$, complete
  lattice, lower Vietoris topology, specialization, compactness, pushforward, and basis embedding.
- `TopologicalSpace.sierpinskiCylinder`, `TopologicalSpace.sierpinskiEval`,
  `TopologicalSpace.IsPi0Two`, `TopologicalSpace.IsQuasiPolishSpace`: finite cylinders and basis
  evaluation into `ℕ → Prop`, $\boldsymbol{\Pi}^0_2$ subsets, Scott continuous extension, and
  quasi-Polish spaces with subspace and product closure.
- `TopologicalSpace.IsPositeCover`, `TopologicalSpace.IsOpenCoverCoideal`,
  `TopologicalSpace.IsPositePrimeFilter`, `TopologicalSpace.positeCoverSet`,
  `TopologicalSpace.IsQuasiPolishSpace.baireSpace`,
  `TopologicalSpace.IsQuasiPolishSpace.exists_isPositeCover`: posite cover presentations,
  co-ideals, $\triangleright$-prime filters, chain convergence, Baire property, and characterizing
  presentations.
- `TopologicalSpace.LowerPowerspace.equivOpenCoverCoideal`,
  `TopologicalSpace.equivPositePrimeFilter`,
  `TopologicalSpace.LowerPowerspace.instIsQuasiPolishSpace`: bijections with open-cover co-ideals
  and $\triangleright$-prime filters, and quasi-Polishness of `LowerPowerspace X`.
-/

public section

open Filter Function Set Topology

namespace TopologicalSpace

/-! ### Sierpiński characteristic pullback and the lower powerspace -/

/-- Pulling back `sierpinskiSpace` on `Prop` along `(· ∈ W)` equals `generateFrom {W}`. -/
theorem induced_mem_eq_generateFrom {Z : Type*} (W : Set Z) :
    sierpinskiSpace.induced (· ∈ W) = generateFrom {W} := by
  rw [sierpinskiSpace, induced_generateFrom_eq, image_singleton]; congr 2; ext z; simp

private lemma induced_pi_mem_eq_generateFrom_range {Z ι : Type*} (W : ι → Set Z) :
    Pi.topologicalSpace.induced (fun z i ↦ z ∈ W i) = generateFrom (Set.range W) := by
  rw [Pi.topologicalSpace, induced_iInf]
  simp_rw [induced_compose, Function.comp_def, fun i ↦ induced_mem_eq_generateFrom (W i)]
  refine le_antisymm ?_ ?_
  · rw [le_generateFrom_iff_subset_isOpen]; rintro _ ⟨i, rfl⟩
    exact iInf_le (fun j ↦ generateFrom {W j}) i (W i) (isOpen_generateFrom_of_mem rfl)
  · rw [le_iInf_iff]; intro i; rw [le_generateFrom_iff_subset_isOpen]; rintro _ ⟨rfl⟩
    exact isOpen_generateFrom_of_mem ⟨i, rfl⟩

/-- The **lower powerspace** $\mathcal{F}(X)$ of closed subsets of $X$, equipped with the lower
Vietoris topology (distinct from `Closeds X`, which carries the Hausdorff metric topology). -/
@[ext]
structure LowerPowerspace (X : Type*) [TopologicalSpace X] where
  /-- The underlying closed subset of `X`. -/
  toCloseds : Closeds X

namespace LowerPowerspace

section LatticeAndTopology
variable {X : Type*} [TopologicalSpace X]

/-- `SetLike` instance identifying each element of `LowerPowerspace X` with its closed carrier. -/
instance instSetLike : SetLike (LowerPowerspace X) X where
  coe F := F.toCloseds
  coe_injective F₁ F₂ h := by cases F₁; cases F₂; congr; exact SetLike.coe_injective h

/-- Coercing `F.toCloseds` to `Set X` agrees with coercing `F : LowerPowerspace X`. -/
@[simp, grind =] theorem coe_toCloseds (F : LowerPowerspace X) : (F.toCloseds : Set X) = F := by rfl

/-- Coercing `⟨C⟩ : LowerPowerspace X` to `Set X` recovers `(C : Set X)`. -/
@[simp, grind =] theorem coe_mk (C : Closeds X) : ((⟨C⟩ : LowerPowerspace X) : Set X) = C := by rfl

/-- Membership in `⟨C⟩ : LowerPowerspace X` reduces to membership in `C`. -/
@[simp, grind =] theorem mem_mk {C : Closeds X} {x : X} :
    x ∈ (⟨C⟩ : LowerPowerspace X) ↔ x ∈ C := Iff.rfl

/-- Complete lattice structure on `LowerPowerspace X` ordered by subset inclusion. -/
instance instCompleteLattice : CompleteLattice (LowerPowerspace X) where
  __ := PartialOrder.ofSetLike (LowerPowerspace X)
  sup F₁ F₂ := ⟨F₁.toCloseds ⊔ F₂.toCloseds⟩
  le_sup_left F₁ F₂ := le_sup_left (a := F₁.toCloseds) (b := F₂.toCloseds)
  le_sup_right F₁ F₂ := le_sup_right (a := F₁.toCloseds) (b := F₂.toCloseds)
  sup_le _ _ _ h₁ h₂ := @sup_le (Closeds X) _ _ _ _ h₁ h₂
  inf F₁ F₂ := ⟨F₁.toCloseds ⊓ F₂.toCloseds⟩
  inf_le_left F₁ F₂ := inf_le_left (a := F₁.toCloseds) (b := F₂.toCloseds)
  inf_le_right F₁ F₂ := inf_le_right (a := F₁.toCloseds) (b := F₂.toCloseds)
  le_inf _ _ _ h₁ h₂ := @le_inf (Closeds X) _ _ _ _ h₁ h₂
  sSup S := ⟨sSup (LowerPowerspace.toCloseds '' S)⟩
  isLUB_sSup S := ⟨fun F hF ↦ le_sSup (s := LowerPowerspace.toCloseds '' S) ⟨F, hF, rfl⟩,
    fun _ hF ↦ sSup_le (s := LowerPowerspace.toCloseds '' S)
      (by rintro _ ⟨G, hG, rfl⟩; exact hF hG)⟩
  sInf S := ⟨sInf (LowerPowerspace.toCloseds '' S)⟩
  isGLB_sInf S := ⟨fun F hF ↦ sInf_le (s := LowerPowerspace.toCloseds '' S) ⟨F, hF, rfl⟩,
    fun _ hF ↦ le_sInf (s := LowerPowerspace.toCloseds '' S)
      (by rintro _ ⟨G, hG, rfl⟩; exact hF hG)⟩
  top := ⟨⊤⟩
  le_top F := le_top (a := F.toCloseds)
  bot := ⟨⊥⟩
  bot_le F := bot_le (a := F.toCloseds)

/-- Default element of `LowerPowerspace X`, given by the empty closed subset `⊥`. -/
instance instInhabited : Inhabited (LowerPowerspace X) := ⟨⊥⟩

/-- The underlying set of `⊥ : LowerPowerspace X` is `∅`. -/
@[simp, grind =] theorem coe_bot : ((⊥ : LowerPowerspace X) : Set X) = ∅ := by rfl

/-- No point belongs to `⊥ : LowerPowerspace X`. -/
@[simp, grind .] theorem notMem_bot (x : X) : x ∉ (⊥ : LowerPowerspace X) := id

/-- The underlying set of `⊤ : LowerPowerspace X` is `Set.univ`. -/
@[simp, grind =] theorem coe_top : ((⊤ : LowerPowerspace X) : Set X) = Set.univ := by rfl

/-- Coercion to `Set X` commutes with binary joins in `LowerPowerspace X`. -/
@[simp, grind =] theorem coe_sup (F₁ F₂ : LowerPowerspace X) :
    ((F₁ ⊔ F₂ : LowerPowerspace X) : Set X) = (F₁ : Set X) ∪ F₂ := by rfl

/-- Coercion to `Set X` commutes with binary meets in `LowerPowerspace X`. -/
@[simp, grind =] theorem coe_inf (F₁ F₂ : LowerPowerspace X) :
    ((F₁ ⊓ F₂ : LowerPowerspace X) : Set X) = (F₁ : Set X) ∩ F₂ := by rfl

/-- Coercion to `Set X` sends `sInf S` to `⋂ F ∈ S, (F : Set X)`. -/
@[simp, grind =] theorem coe_sInf (S : Set (LowerPowerspace X)) :
    ((sInf S : LowerPowerspace X) : Set X) = ⋂ F ∈ S, (F : Set X) :=
  (Closeds.coe_sInf (S := LowerPowerspace.toCloseds '' S)).trans biInter_image

/-- Coercion to `Set X` sends `sSup S` to `closure (⋃ F ∈ S, (F : Set X))`. -/
@[simp, grind =] theorem coe_sSup (S : Set (LowerPowerspace X)) :
    ((sSup S : LowerPowerspace X) : Set X) = closure (⋃ F ∈ S, (F : Set X)) := by
  refine (Closeds.coe_sSup (S := LowerPowerspace.toCloseds '' S)).trans (congr_arg closure ?_)
  simp only [sUnion_image, biUnion_image, coe_toCloseds]

/-- Every element of `LowerPowerspace X` is a closed subset of `X`. -/
theorem isClosed (F : LowerPowerspace X) : IsClosed (F : Set X) := F.toCloseds.isClosed

/-- Canonical order isomorphism between `LowerPowerspace X` and `TopologicalSpace.Closeds X`. -/
def orderIsoCloseds : LowerPowerspace X ≃o Closeds X where
  toFun F := F.toCloseds
  invFun C := ⟨C⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Forward evaluation of `LowerPowerspace.orderIsoCloseds`. -/
@[simp, grind =] theorem orderIsoCloseds_apply (F : LowerPowerspace X) :
    orderIsoCloseds F = F.toCloseds := by rfl

/-- Inverse evaluation of `LowerPowerspace.orderIsoCloseds`. -/
@[simp, grind =] theorem orderIsoCloseds_symm_apply (C : Closeds X) :
    orderIsoCloseds.symm C = ⟨C⟩ := by rfl

/-- The subbasic diamond set `{F : LowerPowerspace X | ((F : Set X) ∩ U).Nonempty}`. -/
def diamond (U : Set X) : Set (LowerPowerspace X) := {F | ((F : Set X) ∩ U).Nonempty}

/-- Definitional unfolding of `LowerPowerspace.diamond`. -/
theorem diamond_def (U : Set X) :
    diamond U = {F : LowerPowerspace X | ((F : Set X) ∩ U).Nonempty} := by rfl

/-- Membership characterization of `LowerPowerspace.diamond`. -/
@[simp, grind =] theorem mem_diamond {U : Set X} {F : LowerPowerspace X} :
    F ∈ diamond U ↔ ((F : Set X) ∩ U).Nonempty := Iff.rfl

/-- The diamond of the empty set is empty. -/
@[simp, grind =] theorem diamond_empty : diamond (∅ : Set X) = ∅ := by ext F; simp

/-- Monotonicity of `LowerPowerspace.diamond` under subset inclusion. -/
theorem diamond_mono {U V : Set X} (h : U ⊆ V) : diamond U ⊆ diamond V :=
  fun _ ⟨x, hxF, hxU⟩ ↦ ⟨x, hxF, h hxU⟩

/-- `LowerPowerspace.diamond` distributes over binary unions. -/
@[simp, grind =] theorem diamond_union (U V : Set X) :
    diamond (U ∪ V) = diamond U ∪ diamond V := by
  ext F; simp only [mem_diamond, mem_union, inter_union_distrib_left, union_nonempty]

/-- `LowerPowerspace.diamond` commutes with arbitrary indexed unions. -/
@[simp, grind =] theorem diamond_iUnion {ι : Sort*} (f : ι → Set X) :
    diamond (⋃ i, f i) = ⋃ i, diamond (f i) := by
  ext F; simp only [mem_diamond, mem_iUnion]
  exact ⟨fun ⟨x, hxF, hxf⟩ ↦ let ⟨i, hxi⟩ := mem_iUnion.mp hxf; ⟨i, x, hxF, hxi⟩,
    fun ⟨i, x, hxF, hxi⟩ ↦ ⟨x, hxF, mem_iUnion.mpr ⟨i, hxi⟩⟩⟩

/-- `LowerPowerspace.diamond` commutes with bounded indexed unions. -/
theorem diamond_biUnion {ι : Type*} (s : Set ι) (f : ι → Set X) :
    diamond (⋃ i ∈ s, f i) = ⋃ i ∈ s, diamond (f i) := by simp only [diamond_iUnion]

/-- Lower Vietoris topology on `LowerPowerspace X`, generated by `diamond U` for open `U`. -/
instance instTopologicalSpace : TopologicalSpace (LowerPowerspace X) :=
  generateFrom {W | ∃ U : Set X, IsOpen U ∧ W = diamond U}

/-- Whenever `U ⊆ X` is open, `diamond U` is open in `LowerPowerspace X`. -/
theorem isOpen_diamond {U : Set X} (hU : IsOpen U) : IsOpen (diamond U) :=
  isOpen_generateFrom_of_mem ⟨U, hU, rfl⟩

private lemma isUpperSet_of_isOpen {W : Set (LowerPowerspace X)} (hW : IsOpen W) :
    IsUpperSet W := by
  induction hW with
  | basic _ hW => rcases hW with ⟨U, _, rfl⟩; exact fun _ _ hle ⟨x, hxF, hxU⟩ ↦ ⟨x, hle hxF, hxU⟩
  | univ => exact isUpperSet_univ
  | inter _ _ _ _ ih₁ ih₂ => exact ih₁.inter ih₂
  | sUnion _ _ ih => exact isUpperSet_sUnion ih

/-- Specialization in `LowerPowerspace X` satisfies `F₁ ⤳ F₂ ↔ F₂ ≤ F₁` (`𝓝 F₁ ≤ 𝓝 F₂`). -/
theorem specializes_iff_le {F₁ F₂ : LowerPowerspace X} : F₁ ⤳ F₂ ↔ F₂ ≤ F₁ :=
  ⟨fun h x hx₂ ↦ by
    by_contra hx₁
    obtain ⟨y, hy₁, hy₁'⟩ := h.mem_open (isOpen_diamond F₁.isClosed.isOpen_compl) ⟨x, hx₂, hx₁⟩
    exact hy₁' hy₁,
   fun h ↦ specializes_iff_forall_open.mpr fun _ hW hF₂ ↦ isUpperSet_of_isOpen hW h hF₂⟩

/-- `LowerPowerspace X` is compact for every topological space `X`. -/
instance instCompactSpace : CompactSpace (LowerPowerspace X) := by
  refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hUo hcov ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (mem_univ (⊥ : LowerPowerspace X)))
  have h_univ : U i = Set.univ :=
    eq_univ_iff_forall.mpr fun F ↦ (specializes_iff_le.mpr bot_le).mem_open (hUo i) hi
  exact ⟨{i}, by simp [h_univ]⟩

/-- Basis evaluation map sending `F` to `fun i ↦ ((F : Set X) ∩ B i).Nonempty`. -/
def basisEval {ι : Type*} (B : ι → Set X) (F : LowerPowerspace X) : ι → Prop :=
  fun i ↦ ((F : Set X) ∩ B i).Nonempty

/-- Definitional unfolding of `LowerPowerspace.basisEval`. -/
theorem basisEval_def {ι : Type*} (B : ι → Set X) (F : LowerPowerspace X) :
    basisEval B F = fun i ↦ ((F : Set X) ∩ B i).Nonempty := by rfl

/-- Coordinate evaluation of `LowerPowerspace.basisEval`. -/
@[simp, grind =] theorem basisEval_apply {ι : Type*} (B : ι → Set X) (F : LowerPowerspace X)
    (i : ι) : basisEval B F i ↔ ((F : Set X) ∩ B i).Nonempty := Iff.rfl

/-- Whenever `Set.range B` is a topological basis of `X`, `basisEval B` is a topological
embedding into `ι → Prop`. -/
theorem isEmbedding_basisEval {ι : Type*} {B : ι → Set X}
    (hB : IsTopologicalBasis (Set.range B)) : IsEmbedding (basisEval B) := by
  have h_eq_top : (instTopologicalSpace : TopologicalSpace (LowerPowerspace X)) =
      generateFrom (Set.range fun i ↦ diamond (B i)) := by
    refine le_antisymm (le_generateFrom fun _ ⟨i, h⟩ ↦ h ▸ isOpen_diamond (hB.isOpen ⟨i, rfl⟩)) ?_
    rw [instTopologicalSpace, le_generateFrom_iff_subset_isOpen]; rintro _ ⟨U, hU, rfl⟩
    have hU_union : U = ⋃ i ∈ {i : ι | B i ⊆ U}, B i := Subset.antisymm
      (fun x hxU ↦ let ⟨_, ⟨i, rfl⟩, hxi, hiU⟩ := hB.exists_subset_of_mem_open hxU hU
        mem_iUnion₂.mpr ⟨i, hiU, hxi⟩) (iUnion₂_subset fun _ hi ↦ hi)
    rw [hU_union, diamond_biUnion]
    exact @isOpen_iUnion _ _ (generateFrom (Set.range fun i ↦ diamond (B i))) _ fun i ↦
      @isOpen_iUnion _ _ (generateFrom (Set.range fun i ↦ diamond (B i))) _ fun _ ↦
        isOpen_generateFrom_of_mem (mem_range_self i)
  have h_sub : ∀ {G₁ G₂ : LowerPowerspace X},
      basisEval B G₁ = basisEval B G₂ → (G₁ : Set X) ⊆ G₂ := fun {G₁ G₂} hG x hx₁ ↦ by
    by_contra hx₂
    obtain ⟨_, ⟨i, rfl⟩, hxi, hi_compl⟩ := hB.exists_subset_of_mem_open hx₂ G₂.isClosed.isOpen_compl
    obtain ⟨y, hy₂, hyB⟩ := (congr_fun hG i).mp ⟨x, hx₁, hxi⟩
    exact hi_compl hyB hy₂
  exact ⟨⟨h_eq_top.trans (induced_pi_mem_eq_generateFrom_range fun i ↦ diamond (B i)).symm⟩,
    fun F₁ F₂ hF ↦ SetLike.coe_injective (Subset.antisymm (h_sub hF) (h_sub hF.symm))⟩

/-- `LowerPowerspace X` is a $T_0$ space for every topological space `X`. -/
instance instT0Space : T0Space (LowerPowerspace X) :=
  (isEmbedding_basisEval (B := (Subtype.val : {U : Set X // IsOpen U} → Set X))
    (by simpa using isTopologicalBasis_opens)).t0Space

end LatticeAndTopology

section Functoriality
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Continuous pushforward `C(LowerPowerspace X, LowerPowerspace Y)` sending `F` to
`⟨Closeds.closure (f '' F)⟩`. -/
def map (f : C(X, Y)) : C(LowerPowerspace X, LowerPowerspace Y) where
  toFun F := ⟨Closeds.closure (f '' (F : Set X))⟩
  continuous_toFun := by
    rw [continuous_generateFrom_iff]; rintro _ ⟨V, hV, rfl⟩
    have hpre : (fun F : LowerPowerspace X ↦
        (⟨Closeds.closure (f '' (F : Set X))⟩ : LowerPowerspace Y)) ⁻¹' diamond V =
          diamond (f ⁻¹' V) := by
      ext F; simp only [mem_preimage, mem_diamond, coe_mk, Closeds.coe_closure,
        closure_inter_open_nonempty_iff hV]
      exact ⟨fun ⟨_, ⟨x, hxF, rfl⟩, hfxV⟩ ↦ ⟨x, hxF, hfxV⟩,
        fun ⟨x, hxF, hfxV⟩ ↦ ⟨f x, ⟨x, hxF, rfl⟩, hfxV⟩⟩
    exact hpre ▸ isOpen_diamond (hV.preimage f.continuous)

/-- Definitional unfolding of `LowerPowerspace.map`. -/
theorem map_def (f : C(X, Y)) (F : LowerPowerspace X) :
    map f F = ⟨Closeds.closure (f '' (F : Set X))⟩ := by rfl

/-- Underlying closed subset of `LowerPowerspace.map f F`. -/
@[simp, grind =] theorem coe_map_apply (f : C(X, Y)) (F : LowerPowerspace X) :
    ((map f F : LowerPowerspace Y) : Set Y) = closure (f '' (F : Set X)) := by rfl

/-- `LowerPowerspace.map` sends the identity continuous map to the identity continuous map. -/
@[simp, grind =] theorem map_id :
    map (ContinuousMap.id X) = ContinuousMap.id (LowerPowerspace X) :=
  ContinuousMap.ext fun F ↦ SetLike.coe_injective (by simp [F.isClosed.closure_eq])

/-- Functoriality of `LowerPowerspace.map` under composition of continuous maps. -/
theorem map_comp (g : C(Y, Z)) (f : C(X, Y)) : map (g.comp f) = (map g).comp (map f) := by
  refine ContinuousMap.ext fun F ↦ SetLike.coe_injective ?_
  simp only [ContinuousMap.comp_apply, coe_map_apply]
  change closure ((g ∘ f) '' (F : Set X)) = closure (g '' closure (f '' (F : Set X)))
  rw [image_comp]
  exact Subset.antisymm (closure_mono (image_mono subset_closure))
    (closure_minimal (image_subset_iff.mpr (closure_minimal (image_subset_iff.mp subset_closure)
      (isClosed_closure.preimage g.continuous_toFun))) isClosed_closure)

end Functoriality
end LowerPowerspace

/-! ### Sierpiński cube, $\boldsymbol{\Pi}^0_2$ subsets, and quasi-Polish spaces -/

/-- Finite-coordinate open cylinder `{z : ℕ → Prop | ∀ i ∈ I, z i}` in `ℕ → Prop`. -/
def sierpinskiCylinder (I : Finset ℕ) : Set (ℕ → Prop) := {z | ∀ i ∈ I, z i}

/-- Definitional unfolding of `TopologicalSpace.sierpinskiCylinder`. -/
theorem sierpinskiCylinder_def (I : Finset ℕ) :
    sierpinskiCylinder I = {z : ℕ → Prop | ∀ i ∈ I, z i} := by rfl

/-- Membership characterization of `TopologicalSpace.sierpinskiCylinder`. -/
@[grind =] theorem mem_sierpinskiCylinder {I : Finset ℕ} {z : ℕ → Prop} :
    z ∈ sierpinskiCylinder I ↔ ∀ i ∈ I, z i := Iff.rfl

/-- Every finite-coordinate cylinder `sierpinskiCylinder I` is open in `ℕ → Prop`. -/
theorem isOpen_sierpinskiCylinder (I : Finset ℕ) : IsOpen (sierpinskiCylinder I) :=
  (show sierpinskiCylinder I = ⋂ i ∈ I, {z : ℕ → Prop | z i} by
      ext z; simp [mem_sierpinskiCylinder]) ▸
    isOpen_biInter_finset fun i _ ↦ continuous_Prop.mp (continuous_apply i)

/-- Finite-coordinate cylinders `sierpinskiCylinder I` form a topological basis of `ℕ → Prop`. -/
theorem isTopologicalBasis_range_sierpinskiCylinder :
    IsTopologicalBasis (Set.range sierpinskiCylinder) := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun z W hzW hW ↦ ?_
  · rintro _ ⟨I, rfl⟩; exact isOpen_sierpinskiCylinder I
  · classical
    obtain ⟨I₀, hI₀, t, ht, hsub⟩ := mem_pi.mp (nhds_pi (a := z) ▸ hW.mem_nhds hzW)
    let I : Finset ℕ := hI₀.toFinset.filter fun i ↦ z i
    refine ⟨sierpinskiCylinder I, ⟨I, rfl⟩,
      fun i hi ↦ (Finset.mem_filter.mp hi).2, fun w hw ↦ hsub fun i hi ↦ ?_⟩
    by_cases hzi : z i
    · have hwi : w i := hw i (Finset.mem_filter.mpr ⟨hI₀.mem_toFinset.mpr hi, hzi⟩)
      exact (propext ⟨fun _ ↦ hzi, fun _ ↦ hwi⟩ : w i = z i) ▸ mem_of_mem_nhds (ht i)
    · have hnhds : 𝓝 False = 𝓟 (Ici False) := IsUpperSet.nhds_eq_principal_Ici False
      have huniv : Ici False = (Set.univ : Set Prop) := eq_univ_of_forall fun _ ↦ False.elim
      have hmem : t i ∈ (𝓟 Set.univ : Filter Prop) := by
        rw [← huniv, ← hnhds, ← eq_false hzi]; exact ht i
      simp [univ_subset_iff.mp (mem_principal.mp hmem)]

/-- Point evaluation map sending `x : X` to `(fun n ↦ x ∈ U n) : ℕ → Prop`. -/
def sierpinskiEval {X : Type*} (U : ℕ → Set X) (x : X) : ℕ → Prop := fun n ↦ x ∈ U n

/-- Definitional unfolding of `TopologicalSpace.sierpinskiEval`. -/
theorem sierpinskiEval_def {X : Type*} (U : ℕ → Set X) (x : X) :
    sierpinskiEval U x = fun n ↦ x ∈ U n := by rfl

/-- Coordinatewise evaluation of `TopologicalSpace.sierpinskiEval`. -/
@[simp, grind =] theorem sierpinskiEval_apply {X : Type*} (U : ℕ → Set X) (x : X) (n : ℕ) :
    sierpinskiEval U x n ↔ x ∈ U n := Iff.rfl

/-- On a $T_0$ space `X`, `sierpinskiEval U` is a topological embedding for any basis `U`. -/
theorem isEmbedding_sierpinskiEval {X : Type*} [TopologicalSpace X] [T0Space X] {U : ℕ → Set X}
    (hU : IsTopologicalBasis (Set.range U)) : IsEmbedding (sierpinskiEval U) := by
  have hind : IsInducing (sierpinskiEval U) :=
    ⟨hU.eq_generateFrom.trans (induced_pi_mem_eq_generateFrom_range U).symm⟩
  exact hind.isEmbedding

section Pi0Two

/-- A subset `S : Set Z` is $\boldsymbol{\Pi}^0_2$ if `S = ⋂ j, (A j ⇨ B j)` for open `A j, B j`. -/
def IsPi0Two {Z : Type*} [TopologicalSpace Z] (S : Set Z) : Prop :=
  ∃ A B : ℕ → Set Z, (∀ j, IsOpen (A j)) ∧ (∀ j, IsOpen (B j)) ∧ S = ⋂ j, (A j ⇨ B j)

/-- Unfolding iff characterization of `TopologicalSpace.IsPi0Two`. -/
@[grind =] theorem isPi0Two_iff {Z : Type*} [TopologicalSpace Z] {S : Set Z} :
    IsPi0Two S ↔
      ∃ A B : ℕ → Set Z, (∀ j, IsOpen (A j)) ∧ (∀ j, IsOpen (B j)) ∧ S = ⋂ j, (A j ⇨ B j) :=
  Iff.rfl

/-- For open subsets `A, B : Set Z`, `A ⇨ B` satisfies `IsPi0Two`. -/
theorem IsPi0Two.himp_of_isOpen {Z : Type*} [TopologicalSpace Z] {A B : Set Z}
    (hA : IsOpen A) (hB : IsOpen B) : IsPi0Two (A ⇨ B) :=
  ⟨fun _ ↦ A, fun _ ↦ B, fun _ ↦ hA, fun _ ↦ hB, (iInter_const (A ⇨ B)).symm⟩

/-- Every open subset satisfies `IsPi0Two`. -/
theorem _root_.IsOpen.isPi0Two {Z : Type*} [TopologicalSpace Z] {U : Set Z} (hU : IsOpen U) :
    IsPi0Two U :=
  (show U = Set.univ ⇨ U by ext z; simp) ▸ IsPi0Two.himp_of_isOpen isOpen_univ hU

/-- Every closed subset satisfies `IsPi0Two`. -/
theorem _root_.IsClosed.isPi0Two {Z : Type*} [TopologicalSpace Z] {F : Set Z} (hF : IsClosed F) :
    IsPi0Two F :=
  (show F = Fᶜ ⇨ ∅ by ext z; simp) ▸ IsPi0Two.himp_of_isOpen hF.isOpen_compl isOpen_empty

/-- `IsPi0Two` is closed under `ℕ`-indexed intersections. -/
theorem IsPi0Two.iInter_nat {Z : Type*} [TopologicalSpace Z] {S : ℕ → Set Z}
    (hS : ∀ n, IsPi0Two (S n)) : IsPi0Two (⋂ n, S n) := by
  choose A B hAo hBo hSeq using hS
  refine ⟨fun k ↦ A (Nat.unpair k).1 (Nat.unpair k).2,
    fun k ↦ B (Nat.unpair k).1 (Nat.unpair k).2, fun _ ↦ hAo _ _, fun _ ↦ hBo _ _, ?_⟩
  ext z; simp only [mem_iInter, hSeq]
  exact ⟨fun hz k ↦ hz (Nat.unpair k).1 (Nat.unpair k).2,
    fun hz n j ↦ by simpa [Nat.unpair_pair] using hz (Nat.pair n j)⟩

/-- `IsPi0Two` is closed under intersections indexed by any countable sort `κ`. -/
theorem IsPi0Two.iInter_countable {Z : Type*} [TopologicalSpace Z] {κ : Sort*} [Countable κ]
    {S : κ → Set Z} (hS : ∀ k, IsPi0Two (S k)) : IsPi0Two (⋂ k, S k) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact (show (⋂ k : κ, S k) = ∅ ⇨ ∅ by ext z; simp) ▸
      IsPi0Two.himp_of_isOpen isOpen_empty isOpen_empty
  · obtain ⟨e, he⟩ := exists_surjective_nat κ
    have heq : (⋂ k : κ, S k) = ⋂ n : ℕ, S (e n) := by
      ext z; simp only [mem_iInter]
      exact ⟨fun hz n ↦ hz (e n), fun hz k ↦ let ⟨n, hn⟩ := he k; hn ▸ hz n⟩
    exact heq ▸ IsPi0Two.iInter_nat fun n ↦ hS (e n)

/-- `IsPi0Two` is closed under binary intersections. -/
theorem IsPi0Two.inter {Z : Type*} [TopologicalSpace Z] {S T : Set Z}
    (hS : IsPi0Two S) (hT : IsPi0Two T) : IsPi0Two (S ∩ T) :=
  (show S ∩ T = ⋂ b : Bool, cond b S T by ext z; simp [Bool.forall_bool, and_comm]) ▸
    IsPi0Two.iInter_countable fun b ↦ by cases b <;> assumption

/-- `IsPi0Two` pulls back along continuous maps. -/
theorem IsPi0Two.preimage {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {f : Y → Z} (hf : Continuous f) {S : Set Z} (hS : IsPi0Two S) : IsPi0Two (f ⁻¹' S) := by
  rcases hS with ⟨A, B, hAo, hBo, rfl⟩
  exact ⟨fun j ↦ f ⁻¹' A j, fun j ↦ f ⁻¹' B j, fun j ↦ (hAo j).preimage hf,
    fun j ↦ (hBo j).preimage hf, by ext y; simp⟩

/-- Along an embedding `e : Y → Z` with `IsPi0Two (Set.range e)`, `e '' S` satisfies `IsPi0Two`
whenever `S` does. -/
theorem _root_.Topology.IsEmbedding.isPi0Two_image {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] {e : Y → Z} (he : IsEmbedding e) (hr : IsPi0Two (Set.range e))
    {S : Set Y} (hS : IsPi0Two S) : IsPi0Two (e '' S) := by
  rcases hS with ⟨A, B, hAo, hBo, rfl⟩
  choose A' hA'o hA'e using fun j ↦ isOpen_induced_iff.mp (he.eq_induced ▸ hAo j)
  choose B' hB'o hB'e using fun j ↦ isOpen_induced_iff.mp (he.eq_induced ▸ hBo j)
  have himg : e '' (⋂ j, (A j ⇨ B j)) = Set.range e ∩ ⋂ j, (A' j ⇨ B' j) := by
    ext z; simp only [mem_image, mem_iInter, mem_himp_iff, mem_inter_iff, mem_range]
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, rfl⟩, fun j hyA' ↦
        mem_preimage.mp (hB'e j ▸ hy j (hA'e j ▸ hyA'))⟩,
      by rintro ⟨⟨y, rfl⟩, hy⟩; exact ⟨y, fun j hyA ↦
        hB'e j ▸ hy j (mem_preimage.mp (hA'e j ▸ hyA)), rfl⟩⟩
  exact himg ▸ hr.inter ⟨A', B', hA'o, hB'o, rfl⟩

/-- Non-tautology witness on `[Nontrivial]` `Bool` with indiscrete topology `⊤`: `{true}` fails
`IsPi0Two`. -/
theorem not_isPi0Two_singleton_true_top_bool :
    ¬ @IsPi0Two Bool (⊤ : TopologicalSpace Bool) {true} := by
  rintro ⟨A, B, hAo, hBo, h_eq⟩
  have htop : ∀ {U : Set Bool}, @IsOpen Bool ⊤ U → ∀ {b}, b ∈ U → U = Set.univ :=
    fun {U} hU {b} hb ↦
      ((TopologicalSpace.isOpen_top_iff U).mp hU).resolve_left fun h0 ↦ by rw [h0] at hb; exact hb
  have htrue_mem : true ∈ ⋂ j, (A j ⇨ B j) := h_eq ▸ mem_singleton true
  have hfalse_mem : false ∈ ⋂ j, (A j ⇨ B j) := mem_iInter.mpr fun j hfA ↦ by
    have htB : true ∈ B j := mem_iInter.mp htrue_mem j (by simp [htop (hAo j) hfA])
    simp [htop (hBo j) htB]
  exact Bool.noConfusion (mem_singleton_iff.mp (h_eq.symm ▸ hfalse_mem))

end Pi0Two

section QuasiPolish

/-- A topological space `X` is **quasi-Polish** (de Brecht, 2013) if it embeds topologically as an
`IsPi0Two` subset of the Sierpiński cube `ℕ → Prop`. -/
class IsQuasiPolishSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Existence of a topological embedding into `ℕ → Prop` with $\boldsymbol{\Pi}^0_2$ range. -/
  exists_embedding_isPi0Two : ∃ f : X → (ℕ → Prop), IsEmbedding f ∧ IsPi0Two (Set.range f)

/-- Unfolding characterization of `IsQuasiPolishSpace X`. -/
theorem isQuasiPolishSpace_iff (X : Type*) [TopologicalSpace X] :
    IsQuasiPolishSpace X ↔ ∃ f : X → (ℕ → Prop), IsEmbedding f ∧ IsPi0Two (Set.range f) :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Every quasi-Polish space is $T_0$. -/
instance (priority := 100) IsQuasiPolishSpace.t0Space {X : Type*} [TopologicalSpace X]
    [IsQuasiPolishSpace X] : T0Space X :=
  let ⟨_, hf, _⟩ := IsQuasiPolishSpace.exists_embedding_isPi0Two (X := X); hf.t0Space

/-- Every quasi-Polish space is second-countable. -/
instance (priority := 100) IsQuasiPolishSpace.secondCountableTopology {X : Type*}
    [TopologicalSpace X] [IsQuasiPolishSpace X] : SecondCountableTopology X :=
  let ⟨_, hf, _⟩ := IsQuasiPolishSpace.exists_embedding_isPi0Two (X := X)
  hf.secondCountableTopology

/-- Every second-countable space `X` admits an `ℕ`-indexed open basis `U` with `U 0 = Set.univ`. -/
theorem exists_nat_open_basis_zero_univ (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] :
    ∃ U : ℕ → Set X, U 0 = Set.univ ∧ (∀ n, IsOpen (U n)) ∧ IsTopologicalBasis (Set.range U) := by
  obtain ⟨V, hV⟩ := ((countable_countableBasis X).insert Set.univ).exists_eq_range
    (insert_nonempty Set.univ (countableBasis X))
  let U : ℕ → Set X | 0 => Set.univ | n + 1 => V n
  have hrange : Set.range U = insert (Set.univ : Set X) (countableBasis X) := by
    have hU_range : Set.range U = insert (Set.univ : Set X) (Set.range V) := by
      ext S; simp only [mem_range, mem_insert_iff]
      exact ⟨fun ⟨k, hk⟩ ↦ by rcases k with _ | m; exacts [Or.inl hk.symm, Or.inr ⟨m, hk⟩],
        fun h ↦ h.elim (fun hS ↦ ⟨0, hS.symm⟩) fun ⟨m, hm⟩ ↦ ⟨m + 1, hm⟩⟩
    rw [hU_range, ← hV, insert_idem]
  have hopen : ∀ n, IsOpen (U n) := fun n ↦
    (mem_insert_iff.mp (hrange ▸ mem_range_self n)).elim
      (fun hU0 : U n = Set.univ ↦ hU0 ▸ isOpen_univ) isOpen_of_mem_countableBasis
  refine ⟨U, rfl, hopen, isTopologicalBasis_of_isOpen_of_nhds (by rintro _ ⟨n, rfl⟩; exact hopen n)
    fun x W hxW hW ↦ ?_⟩
  obtain ⟨B, hBb, hxB, hBW⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hxW hW
  exact ⟨B, hrange ▸ mem_insert_of_mem Set.univ hBb, hxB, hBW⟩

/-- **Scott continuous extension**: any continuous `f : X → (ℕ → Prop)` extends continuously along
any topologically inducing map `e : X → Z`. -/
theorem exists_continuous_comp_eq_of_isInducing {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {e : X → Z} (he : IsInducing e) {f : X → (ℕ → Prop)}
    (hf : Continuous f) : ∃ F : Z → (ℕ → Prop), Continuous F ∧ F ∘ e = f := by
  choose V hVo hVe using fun n : ℕ ↦
    isOpen_induced_iff.mp (he.eq_induced ▸ continuous_Prop.mp ((continuous_apply n).comp hf))
  exact ⟨fun z n ↦ z ∈ V n, continuous_pi fun n ↦ continuous_Prop.mpr (hVo n),
    funext fun x ↦ funext fun n ↦ propext (Set.ext_iff.mp (hVe n) x)⟩

private lemma isPi0Two_setOf_eq_sierpinskiCube {Z : Type*} [TopologicalSpace Z]
    {h₁ h₂ : Z → (ℕ → Prop)} (hh₁ : Continuous h₁) (hh₂ : Continuous h₂) :
    IsPi0Two {z : Z | h₁ z = h₂ z} := by
  have h₁o : ∀ n, IsOpen {z : Z | h₁ z n} :=
    fun n ↦ continuous_Prop.mp ((continuous_apply n).comp hh₁)
  have h₂o : ∀ n, IsOpen {z : Z | h₂ z n} :=
    fun n ↦ continuous_Prop.mp ((continuous_apply n).comp hh₂)
  have heq : {z : Z | h₁ z = h₂ z} =
      (⋂ n : ℕ, ({z : Z | h₁ z n} ⇨ {z : Z | h₂ z n})) ∩
      (⋂ n : ℕ, ({z : Z | h₂ z n} ⇨ {z : Z | h₁ z n})) := by
    ext z; simp only [mem_ofPred_eq, funext_iff, eq_iff_iff, mem_inter_iff, mem_iInter,
      mem_himp_iff]
    exact ⟨fun h ↦ ⟨fun n ↦ (h n).mp, fun n ↦ (h n).mpr⟩, fun ⟨h12, h21⟩ n ↦ ⟨h12 n, h21 n⟩⟩
  exact heq ▸ (IsPi0Two.iInter_nat fun n ↦ IsPi0Two.himp_of_isOpen (h₁o n) (h₂o n)).inter
    (IsPi0Two.iInter_nat fun n ↦ IsPi0Two.himp_of_isOpen (h₂o n) (h₁o n))

/-- Lavrentiev–Scott invariance: for **any** embedding `g : X → (ℕ → Prop)` of a quasi-Polish space
`X`, `Set.range g` satisfies `IsPi0Two`. -/
theorem IsQuasiPolishSpace.isPi0Two_range_of_isEmbedding {X : Type*} [TopologicalSpace X]
    [IsQuasiPolishSpace X] {g : X → (ℕ → Prop)} (hg : IsEmbedding g) : IsPi0Two (Set.range g) := by
  obtain ⟨f, hf, hfr⟩ := IsQuasiPolishSpace.exists_embedding_isPi0Two (X := X)
  obtain ⟨F, hFc, hFe⟩ := exists_continuous_comp_eq_of_isInducing hg.isInducing hf.continuous
  obtain ⟨G, hGc, hGe⟩ := exists_continuous_comp_eq_of_isInducing hf.isInducing hg.continuous
  have hrange : Set.range g = F ⁻¹' Set.range f ∩ {z : ℕ → Prop | G (F z) = z} := by
    ext z; simp only [mem_range, mem_inter_iff, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩; have hFgx : F (g x) = f x := congr_fun hFe x
      exact ⟨⟨x, hFgx.symm⟩, by rw [hFgx]; exact congr_fun hGe x⟩
    · rintro ⟨⟨x, hfx⟩, hGFz⟩; have hGfx : G (f x) = g x := congr_fun hGe x
      exact ⟨x, by rw [← hGFz, ← hfx, hGfx]⟩
  exact hrange ▸ (hfr.preimage hFc).inter
    (isPi0Two_setOf_eq_sierpinskiCube (hGc.comp hFc) continuous_id)

/-- On any quasi-Polish space `X` with countable open basis `U`, `Set.range (sierpinskiEval U)`
satisfies `IsPi0Two`. -/
theorem IsQuasiPolishSpace.isPi0Two_range_sierpinskiEval {X : Type*} [TopologicalSpace X]
    [IsQuasiPolishSpace X] {U : ℕ → Set X} (hU : IsTopologicalBasis (Set.range U)) :
    IsPi0Two (Set.range (sierpinskiEval U)) :=
  IsQuasiPolishSpace.isPi0Two_range_of_isEmbedding (isEmbedding_sierpinskiEval hU)

/-- The countable Sierpiński cube `ℕ → Prop` is quasi-Polish. -/
instance instIsQuasiPolishSpaceSierpinskiCube : IsQuasiPolishSpace (ℕ → Prop) :=
  ⟨⟨id, IsEmbedding.id, by rw [range_id]; exact isOpen_univ.isPi0Two⟩⟩

/-- Sierpiński space `Prop` is quasi-Polish. -/
instance instIsQuasiPolishSpaceProp : IsQuasiPolishSpace Prop := by
  let g : Prop → (ℕ → Prop) := fun p _ ↦ p
  have hg_cont : Continuous g := continuous_pi fun _ ↦ continuous_id
  have hleft : Function.LeftInverse (fun z : ℕ → Prop ↦ z 0) g := fun _ ↦ rfl
  have hrange : Set.range g = {z : ℕ → Prop | g (z 0) = z} := by
    ext z; simp only [mem_range, mem_ofPred_eq]
    exact ⟨fun ⟨p, hp⟩ ↦ by rw [← hp], fun hz ↦ ⟨z 0, hz⟩⟩
  exact ⟨⟨g, hleft.isEmbedding (continuous_apply 0) hg_cont,
    hrange ▸ isPi0Two_setOf_eq_sierpinskiCube (hg_cont.comp (continuous_apply 0)) continuous_id⟩⟩

/-- Any space embedding as an `IsPi0Two` subset into a quasi-Polish space is quasi-Polish. -/
theorem IsQuasiPolishSpace.of_isEmbedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [IsQuasiPolishSpace Y] {g : X → Y} (hg : IsEmbedding g) (hr : IsPi0Two (Set.range g)) :
    IsQuasiPolishSpace X :=
  let ⟨f, hf, hfr⟩ := IsQuasiPolishSpace.exists_embedding_isPi0Two (X := Y)
  ⟨⟨f ∘ g, hf.comp hg, range_comp f g ▸ hf.isPi0Two_image hfr hr⟩⟩

/-- Every closed subspace of a quasi-Polish space is quasi-Polish. -/
theorem _root_.IsClosed.isQuasiPolishSpace {X : Type*} [TopologicalSpace X] [IsQuasiPolishSpace X]
    {F : Set X} (hF : IsClosed F) : IsQuasiPolishSpace F :=
  IsQuasiPolishSpace.of_isEmbedding IsEmbedding.subtypeVal (Subtype.range_coe ▸ hF.isPi0Two)

/-- Every open subspace of a quasi-Polish space is quasi-Polish. -/
theorem _root_.IsOpen.isQuasiPolishSpace {X : Type*} [TopologicalSpace X] [IsQuasiPolishSpace X]
    {U : Set X} (hU : IsOpen U) : IsQuasiPolishSpace U :=
  IsQuasiPolishSpace.of_isEmbedding IsEmbedding.subtypeVal (Subtype.range_coe ▸ hU.isPi0Two)

private def sierpinskiCubeProdHomeomorph : ((ℕ → Prop) × (ℕ → Prop)) ≃ₜ (ℕ → Prop) :=
  (Homeomorph.sumArrowHomeomorphProdArrow (X := Prop) (ι := ℕ) (ι' := ℕ)).symm.trans
    (Homeomorph.piCongrLeft (Y := fun _ : ℕ ↦ Prop) (Denumerable.eqv (ℕ ⊕ ℕ)))

/-- Binary products of quasi-Polish spaces are quasi-Polish. -/
instance instIsQuasiPolishSpaceProd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [IsQuasiPolishSpace X] [IsQuasiPolishSpace Y] : IsQuasiPolishSpace (X × Y) := by
  obtain ⟨fX, hfX, hrX⟩ := IsQuasiPolishSpace.exists_embedding_isPi0Two (X := X)
  obtain ⟨fY, hfY, hrY⟩ := IsQuasiPolishSpace.exists_embedding_isPi0Two (X := Y)
  have _ : IsQuasiPolishSpace ((ℕ → Prop) × (ℕ → Prop)) :=
    IsQuasiPolishSpace.of_isEmbedding sierpinskiCubeProdHomeomorph.isEmbedding
      (by rw [sierpinskiCubeProdHomeomorph.surjective.range_eq]; exact isOpen_univ.isPi0Two)
  have hrange : Set.range (Prod.map fX fY) =
      Prod.fst ⁻¹' Set.range fX ∩ Prod.snd ⁻¹' Set.range fY := by ext ⟨a, b⟩; simp
  exact IsQuasiPolishSpace.of_isEmbedding (hfX.prodMap hfY)
    (hrange ▸ (hrX.preimage continuous_fst).inter (hrY.preimage continuous_snd))

/-- Separation witness on `[Nontrivial]` `Bool`: `Bool` with indiscrete topology `⊤` is not
quasi-Polish. -/
theorem not_isQuasiPolishSpace_top_bool :
    ¬ @IsQuasiPolishSpace Bool (⊤ : TopologicalSpace Bool) := by
  let _ : TopologicalSpace Bool := ⊤
  intro _
  have _ : T0Space Bool := IsQuasiPolishSpace.t0Space
  have hins : Inseparable true false := inseparable_iff_forall_isOpen.mpr fun U hU ↦ by
    rw [TopologicalSpace.isOpen_top_iff] at hU; rcases hU with rfl | rfl <;> simp
  exact Bool.noConfusion hins.eq

end QuasiPolish

/-! ### Posite cover presentations, open-cover co-ideals, and $\triangleright$-prime filters -/

section PositeCoverDefs
variable {X : Type*} {U : ℕ → Set X} {u : ℕ → ℕ} {𝒱 : ℕ → Set ℕ}

/-- `(u, 𝒱)` is a **posite cover presentation** on `U : ℕ → Set X` if every `U (u k)` equals
`⋃ m ∈ 𝒱 k, U m` and every `U u' ⊆ U (u k)` lifts to some `k'` with `u k' = u'` and `𝒱 k' ⊆ 𝒱 k`. -/
def IsPositeCover (U : ℕ → Set X) (u : ℕ → ℕ) (𝒱 : ℕ → Set ℕ) : Prop :=
  (∀ k : ℕ, U (u k) = ⋃ m ∈ 𝒱 k, U m) ∧
    ∀ (k u' : ℕ), U u' ⊆ U (u k) → ∃ k' : ℕ, u k' = u' ∧ 𝒱 k' ⊆ 𝒱 k

/-- Definitional unfolding of `TopologicalSpace.IsPositeCover`. -/
theorem isPositeCover_def (U : ℕ → Set X) (u : ℕ → ℕ) (𝒱 : ℕ → Set ℕ) :
    IsPositeCover U u 𝒱 = ((∀ k : ℕ, U (u k) = ⋃ m ∈ 𝒱 k, U m) ∧
      ∀ (k u' : ℕ), U u' ⊆ U (u k) → ∃ k' : ℕ, u k' = u' ∧ 𝒱 k' ⊆ 𝒱 k) := by rfl

/-- Unfolding iff characterization of `TopologicalSpace.IsPositeCover`. -/
@[grind =] theorem isPositeCover_iff :
    IsPositeCover U u 𝒱 ↔ (∀ k : ℕ, U (u k) = ⋃ m ∈ 𝒱 k, U m) ∧
      ∀ (k u' : ℕ), U u' ⊆ U (u k) → ∃ k' : ℕ, u k' = u' ∧ 𝒱 k' ⊆ 𝒱 k := Iff.rfl

/-- Cover equality `U (u k) = ⋃ m ∈ 𝒱 k, U m` for a posite cover presentation. -/
theorem IsPositeCover.eq_biUnion (hP : IsPositeCover U u 𝒱) (k : ℕ) :
    U (u k) = ⋃ m ∈ 𝒱 k, U m := hP.1 k

/-- Lifting property for `U u' ⊆ U (u k)` in a posite cover presentation. -/
theorem IsPositeCover.exists_cover_subset (hP : IsPositeCover U u 𝒱) {k u' : ℕ}
    (hsub : U u' ⊆ U (u k)) : ∃ k' : ℕ, u k' = u' ∧ 𝒱 k' ⊆ 𝒱 k := hP.2 k u' hsub

/-- Downward-inclusion presentation `(id, k ↦ {m | U m ⊆ U k})` satisfies `IsPositeCover`. -/
theorem isPositeCover_id_subset (U : ℕ → Set X) :
    IsPositeCover U id (fun k ↦ {m : ℕ | U m ⊆ U k}) :=
  ⟨fun k ↦ Subset.antisymm (fun _ hx ↦ mem_iUnion₂.mpr ⟨k, Subset.rfl, hx⟩)
      (iUnion₂_subset fun _ hm ↦ hm),
    fun _ u' hsub ↦ ⟨u', rfl, fun _ hm ↦ hm.trans hsub⟩⟩

/-- `C : Set ℕ` is an **open-cover co-ideal** with respect to `(U, u, 𝒱)` if `C` is upward-closed
under `U n ⊆ U m` and splits each `u k ∈ C` into some `m ∈ 𝒱 k` with `m ∈ C`. -/
def IsOpenCoverCoideal (U : ℕ → Set X) (u : ℕ → ℕ) (𝒱 : ℕ → Set ℕ) (C : Set ℕ) : Prop :=
  (∀ ⦃n m : ℕ⦄, U n ⊆ U m → n ∈ C → m ∈ C) ∧ ∀ k : ℕ, u k ∈ C → ∃ m ∈ 𝒱 k, m ∈ C

/-- Definitional unfolding of `TopologicalSpace.IsOpenCoverCoideal`. -/
theorem isOpenCoverCoideal_def (U : ℕ → Set X) (u : ℕ → ℕ) (𝒱 : ℕ → Set ℕ) (C : Set ℕ) :
    IsOpenCoverCoideal U u 𝒱 C =
      ((∀ ⦃n m : ℕ⦄, U n ⊆ U m → n ∈ C → m ∈ C) ∧ ∀ k : ℕ, u k ∈ C → ∃ m ∈ 𝒱 k, m ∈ C) := by rfl

/-- Unfolding iff characterization of `TopologicalSpace.IsOpenCoverCoideal`. -/
@[grind =] theorem isOpenCoverCoideal_iff {C : Set ℕ} : IsOpenCoverCoideal U u 𝒱 C ↔
    (∀ ⦃n m : ℕ⦄, U n ⊆ U m → n ∈ C → m ∈ C) ∧ ∀ k : ℕ, u k ∈ C → ∃ m ∈ 𝒱 k, m ∈ C := Iff.rfl

/-- Upward closure of an open-cover co-ideal along `U n ⊆ U m`. -/
theorem IsOpenCoverCoideal.mono {C : Set ℕ} (hC : IsOpenCoverCoideal U u 𝒱 C) {n m : ℕ}
    (hnm : U n ⊆ U m) (hn : n ∈ C) : m ∈ C := hC.1 hnm hn

/-- Splitting property of an open-cover co-ideal on `u k ∈ C`. -/
theorem IsOpenCoverCoideal.exists_mem_cover {C : Set ℕ} (hC : IsOpenCoverCoideal U u 𝒱 C)
    {k : ℕ} (hk : u k ∈ C) : ∃ m ∈ 𝒱 k, m ∈ C := hC.2 k hk

/-- `A : Set ℕ` is a **$\triangleright$-prime filter** with respect to `(U, u, 𝒱)` if `A` is a
nonempty `IsOpenCoverCoideal` downward-directed under `U k ⊆ U n ∩ U m`. -/
def IsPositePrimeFilter (U : ℕ → Set X) (u : ℕ → ℕ) (𝒱 : ℕ → Set ℕ) (A : Set ℕ) : Prop :=
  IsOpenCoverCoideal U u 𝒱 A ∧ A.Nonempty ∧
    ∀ ⦃n m : ℕ⦄, n ∈ A → m ∈ A → ∃ k ∈ A, U k ⊆ U n ∩ U m

/-- Definitional unfolding of `TopologicalSpace.IsPositePrimeFilter`. -/
theorem isPositePrimeFilter_def (U : ℕ → Set X) (u : ℕ → ℕ) (𝒱 : ℕ → Set ℕ) (A : Set ℕ) :
    IsPositePrimeFilter U u 𝒱 A = (IsOpenCoverCoideal U u 𝒱 A ∧ A.Nonempty ∧
      ∀ ⦃n m : ℕ⦄, n ∈ A → m ∈ A → ∃ k ∈ A, U k ⊆ U n ∩ U m) := by rfl

/-- Unfolding iff characterization of `TopologicalSpace.IsPositePrimeFilter`. -/
@[grind =] theorem isPositePrimeFilter_iff {A : Set ℕ} :
    IsPositePrimeFilter U u 𝒱 A ↔ IsOpenCoverCoideal U u 𝒱 A ∧ A.Nonempty ∧
      ∀ ⦃n m : ℕ⦄, n ∈ A → m ∈ A → ∃ k ∈ A, U k ⊆ U n ∩ U m := Iff.rfl

/-- Every $\triangleright$-prime filter is an open-cover co-ideal. -/
theorem IsPositePrimeFilter.isOpenCoverCoideal {A : Set ℕ} (hA : IsPositePrimeFilter U u 𝒱 A) :
    IsOpenCoverCoideal U u 𝒱 A := hA.1

/-- Every $\triangleright$-prime filter is nonempty. -/
theorem IsPositePrimeFilter.nonempty {A : Set ℕ} (hA : IsPositePrimeFilter U u 𝒱 A) :
    A.Nonempty := hA.2.1

/-- Downward-directedness of a $\triangleright$-prime filter under `U k ⊆ U n ∩ U m`. -/
theorem IsPositePrimeFilter.directed {A : Set ℕ} (hA : IsPositePrimeFilter U u 𝒱 A) {n m : ℕ}
    (hn : n ∈ A) (hm : m ∈ A) : ∃ k ∈ A, U k ⊆ U n ∩ U m := hA.2.2 hn hm

/-- The empty set is never a $\triangleright$-prime filter. -/
theorem not_isPositePrimeFilter_empty (U : ℕ → Set X) (u : ℕ → ℕ) (𝒱 : ℕ → Set ℕ) :
    ¬ IsPositePrimeFilter U u 𝒱 ∅ := fun h ↦ not_nonempty_empty h.nonempty

/-- Whenever `U 0 ⊆ U 1`, `{0}` is not an open-cover co-ideal for `(U, u, 𝒱)`. -/
theorem not_isOpenCoverCoideal_singleton_zero (h01 : U 0 ⊆ U 1) (u : ℕ → ℕ) (𝒱 : ℕ → Set ℕ) :
    ¬ IsOpenCoverCoideal U u 𝒱 {0} :=
  fun h ↦ Nat.one_ne_zero (mem_singleton_iff.mp (h.mono h01 (mem_singleton 0)))

/-- Whenever `U 0 ⊆ U 1`, `{0}` is not a $\triangleright$-prime filter for `(U, u, 𝒱)`. -/
theorem not_isPositePrimeFilter_singleton_zero (h01 : U 0 ⊆ U 1) (u : ℕ → ℕ) (𝒱 : ℕ → Set ℕ) :
    ¬ IsPositePrimeFilter U u 𝒱 {0} :=
  fun h ↦ not_isOpenCoverCoideal_singleton_zero h01 u 𝒱 h.isOpenCoverCoideal

end PositeCoverDefs

section BasicCoidealAndWitnesses
variable {X : Type*} [TopologicalSpace X]

/-- For `IsPositeCover U u 𝒱` and `F : LowerPowerspace X`, `{n | ((F : Set X) ∩ U n).Nonempty}` is
an open-cover co-ideal. -/
theorem LowerPowerspace.isOpenCoverCoideal_setOf_inter_nonempty {U : ℕ → Set X} {u : ℕ → ℕ}
    {𝒱 : ℕ → Set ℕ} (hP : IsPositeCover U u 𝒱) (F : LowerPowerspace X) :
    IsOpenCoverCoideal U u 𝒱 {n : ℕ | ((F : Set X) ∩ U n).Nonempty} :=
  ⟨fun _ _ hnm ⟨x, hxF, hxU⟩ ↦ ⟨x, hxF, hnm hxU⟩, fun k ⟨x, hxF, hxU⟩ ↦
    let ⟨m, hm, hxm⟩ := mem_iUnion₂.mp (hP.eq_biUnion k ▸ hxU); ⟨m, hm, x, hxF, hxm⟩⟩

private lemma nonempty_and_directed_setOf_mem {U : ℕ → Set X}
    (hU : IsTopologicalBasis (Set.range U)) (x : X) :
    {n : ℕ | x ∈ U n}.Nonempty ∧
      ∀ ⦃n m : ℕ⦄, x ∈ U n → x ∈ U m → ∃ k, x ∈ U k ∧ U k ⊆ U n ∩ U m :=
  ⟨let ⟨_, ⟨n, rfl⟩, hxn, _⟩ := hU.exists_subset_of_mem_open (mem_univ x) isOpen_univ; ⟨n, hxn⟩,
    fun n m hxn hxm ↦
      let ⟨_, ⟨k, rfl⟩, hxk, hk_sub⟩ := hU.exists_subset_of_mem_open
        (⟨hxn, hxm⟩ : x ∈ U n ∩ U m) ((hU.isOpen ⟨n, rfl⟩).inter (hU.isOpen ⟨m, rfl⟩))
      ⟨k, hxk, hk_sub⟩⟩

/-- For a topological basis `U` and `IsPositeCover U u 𝒱`, `{n | x ∈ U n}` is a
$\triangleright$-prime filter for every `x : X`. -/
theorem isPositePrimeFilter_setOf_mem {U : ℕ → Set X} (hU : IsTopologicalBasis (Set.range U))
    {u : ℕ → ℕ} {𝒱 : ℕ → Set ℕ} (hP : IsPositeCover U u 𝒱) (x : X) :
    IsPositePrimeFilter U u 𝒱 {n : ℕ | x ∈ U n} :=
  ⟨⟨fun _ _ hnm hx ↦ hnm hx, fun k hxk ↦
    let ⟨m, hm, hxm⟩ := mem_iUnion₂.mp (hP.eq_biUnion k ▸ show x ∈ U (u k) from hxk)
    ⟨m, hm, hxm⟩⟩, nonempty_and_directed_setOf_mem hU x⟩

/-- Canonical `ℕ`-indexed open basis on `Prop`, with `U 0 = {True}` and `U (n + 1) = Set.univ`. -/
def sierpinskiNatBasis : ℕ → Set Prop | 0 => {True} | _ + 1 => Set.univ

/-- At index `0`, `sierpinskiNatBasis 0 = {True}`. -/
@[simp, grind =] theorem sierpinskiNatBasis_zero : sierpinskiNatBasis 0 = {True} := by rfl

/-- At successor indices `n + 1`, `sierpinskiNatBasis (n + 1) = Set.univ`. -/
@[simp, grind =] theorem sierpinskiNatBasis_succ (n : ℕ) :
    sierpinskiNatBasis (n + 1) = Set.univ := by rfl

/-- `sierpinskiNatBasis` forms a topological basis of Sierpiński space `Prop`. -/
theorem isTopologicalBasis_range_sierpinskiNatBasis :
    IsTopologicalBasis (Set.range sierpinskiNatBasis) := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun p V hpV hV ↦ ?_
  · rintro _ ⟨_ | n, rfl⟩; exacts [isOpen_singleton_true, isOpen_univ]
  · by_cases hp : p
    · have hpT : p = True := eq_true hp
      refine ⟨sierpinskiNatBasis 0, ⟨0, rfl⟩, hpT, fun q hq ↦ ?_⟩
      rw [sierpinskiNatBasis_zero, mem_singleton_iff] at hq
      rwa [hq, ← hpT]
    · have hfV : False ∈ V := (eq_false hp) ▸ hpV
      exact ⟨sierpinskiNatBasis 1, ⟨1, rfl⟩, mem_univ p,
        fun _ _ ↦ (IsUpperSet.isOpen_iff_isUpperSet.mp hV) False.elim hfV⟩

/-- Negative witness on `[Nontrivial]` `Prop`: `(fun _ ↦ 0, fun _ ↦ ∅)` fails `IsPositeCover`. -/
theorem not_isPositeCover_empty_sierpinskiNatBasis :
    ¬ IsPositeCover sierpinskiNatBasis (fun _ ↦ 0) (fun _ ↦ ∅) :=
  fun h ↦ by simpa using congr_arg (True ∈ ·) (h.eq_biUnion 0)

/-- Positive witness on `[Nontrivial]` `Prop` for `IsPositePrimeFilter`. -/
theorem isPositePrimeFilter_sierpinskiNatBasis_true :
    IsPositePrimeFilter sierpinskiNatBasis id
      (fun k ↦ {m : ℕ | sierpinskiNatBasis m ⊆ sierpinskiNatBasis k})
      {n : ℕ | True ∈ sierpinskiNatBasis n} :=
  isPositePrimeFilter_setOf_mem isTopologicalBasis_range_sierpinskiNatBasis
    (isPositeCover_id_subset sierpinskiNatBasis) True

/-- Positive witness on `[Nontrivial]` `Prop` for `IsOpenCoverCoideal`. -/
theorem isOpenCoverCoideal_sierpinskiNatBasis_true :
    IsOpenCoverCoideal sierpinskiNatBasis id
      (fun k ↦ {m : ℕ | sierpinskiNatBasis m ⊆ sierpinskiNatBasis k})
      {n : ℕ | True ∈ sierpinskiNatBasis n} :=
  isPositePrimeFilter_sierpinskiNatBasis_true.isOpenCoverCoideal

/-- Negative witness on `[Nontrivial]` `Prop` for `IsOpenCoverCoideal`. -/
theorem not_isOpenCoverCoideal_sierpinskiNatBasis_singleton_zero :
    ¬ IsOpenCoverCoideal sierpinskiNatBasis id
      (fun k ↦ {m : ℕ | sierpinskiNatBasis m ⊆ sierpinskiNatBasis k}) {0} :=
  not_isOpenCoverCoideal_singleton_zero (subset_univ _) _ _

/-- Negative witness on `[Nontrivial]` `Prop` for `IsPositePrimeFilter`. -/
theorem not_isPositePrimeFilter_sierpinskiNatBasis_singleton_zero :
    ¬ IsPositePrimeFilter sierpinskiNatBasis id
      (fun k ↦ {m : ℕ | sierpinskiNatBasis m ⊆ sierpinskiNatBasis k}) {0} :=
  not_isPositePrimeFilter_singleton_zero (subset_univ _) _ _

end BasicCoidealAndWitnesses

/-! ### Posite cover chains, the Baire property, and characterizing presentations -/

section PositeCoverChainAndBaire

/-- Auxiliary posite cover set $\mathcal{V}_{j, I, u}$ refining `A j ⇨ B j` inside `U u`. -/
def positeCoverSet {X : Type*} (U : ℕ → Set X) (A B : ℕ → Set (ℕ → Prop))
    (j : ℕ) (I : Finset ℕ) (u : ℕ) : Set ℕ :=
  {v : ℕ | U v ⊆ U u ∧ (sierpinskiCylinder I ⊆ A j ∧ U u ⊆ ⋂ i ∈ I, U i →
    ∃ J : Finset ℕ, sierpinskiCylinder J ⊆ B j ∧ ∀ m ∈ J, U v ⊆ U m)}

/-- Definitional unfolding of `TopologicalSpace.positeCoverSet`. -/
theorem positeCoverSet_def {X : Type*} (U : ℕ → Set X) (A B : ℕ → Set (ℕ → Prop))
    (j : ℕ) (I : Finset ℕ) (u : ℕ) :
    positeCoverSet U A B j I u = {v : ℕ | U v ⊆ U u ∧
      (sierpinskiCylinder I ⊆ A j ∧ U u ⊆ ⋂ i ∈ I, U i →
        ∃ J : Finset ℕ, sierpinskiCylinder J ⊆ B j ∧ ∀ m ∈ J, U v ⊆ U m)} := by rfl

/-- Membership characterization of `TopologicalSpace.positeCoverSet`. -/
@[grind =] theorem mem_positeCoverSet {X : Type*} {U : ℕ → Set X}
    {A B : ℕ → Set (ℕ → Prop)} {j : ℕ} {I : Finset ℕ} {u v : ℕ} :
    v ∈ positeCoverSet U A B j I u ↔ U v ⊆ U u ∧
      (sierpinskiCylinder I ⊆ A j ∧ U u ⊆ ⋂ i ∈ I, U i →
        ∃ J : Finset ℕ, sierpinskiCylinder J ⊆ B j ∧ ∀ m ∈ J, U v ⊆ U m) := Iff.rfl

/-- `positeCoverSet U A B j I u` is monotone in `u` under `U u' ⊆ U u`. -/
theorem positeCoverSet_mono {X : Type*} (U : ℕ → Set X) (A B : ℕ → Set (ℕ → Prop))
    (j : ℕ) (I : Finset ℕ) {u u' : ℕ} (hu : U u' ⊆ U u) :
    positeCoverSet U A B j I u' ⊆ positeCoverSet U A B j I u :=
  fun _ ⟨hv_sub, hv_imp⟩ ↦ ⟨hv_sub.trans hu, fun ⟨hI, huI⟩ ↦ hv_imp ⟨hI, hu.trans huI⟩⟩

private lemma mem_positeCoverSet_of_subset {X : Type*} {U : ℕ → Set X}
    {A B : ℕ → Set (ℕ → Prop)} {j : ℕ} {I : Finset ℕ} {u v w : ℕ} (hwv : U w ⊆ U v)
    (hv : v ∈ positeCoverSet U A B j I u) : w ∈ positeCoverSet U A B j I u :=
  ⟨hwv.trans hv.1, fun hcond ↦
    let ⟨J, hJB, hJv⟩ := hv.2 hcond; ⟨J, hJB, fun m hm ↦ hwv.trans (hJv m hm)⟩⟩

/-- When `U` is a topological basis, each `B j` is open, and
`Set.range (sierpinskiEval U) = ⋂ j, (A j ⇨ B j)`, `U u` is covered by `positeCoverSet`. -/
theorem eq_biUnion_positeCoverSet {X : Type*} [TopologicalSpace X] {U : ℕ → Set X}
    (hU : IsTopologicalBasis (Set.range U)) {A B : ℕ → Set (ℕ → Prop)}
    (hB_open : ∀ j, IsOpen (B j))
    (hrange : Set.range (sierpinskiEval U) = ⋂ j : ℕ, (A j ⇨ B j))
    (j : ℕ) (I : Finset ℕ) (u : ℕ) : U u = ⋃ m ∈ positeCoverSet U A B j I u, U m := by
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦ hU.isOpen ⟨n, rfl⟩
  refine Subset.antisymm (fun x hxu ↦ ?_) (iUnion₂_subset fun m hm ↦ hm.1)
  by_cases h : sierpinskiCylinder I ⊆ A j ∧ U u ⊆ ⋂ i ∈ I, U i
  · have hxI : sierpinskiEval U x ∈ sierpinskiCylinder I :=
      fun i hi ↦ (mem_iInter₂.mp (h.2 hxu)) i hi
    have hx_mem : sierpinskiEval U x ∈ ⋂ j : ℕ, (A j ⇨ B j) := hrange ▸ mem_range_self x
    have hxB : sierpinskiEval U x ∈ B j := mem_himp_iff.mp (mem_iInter.mp hx_mem j) (h.1 hxI)
    obtain ⟨_, ⟨J, rfl⟩, hxJ, hJB⟩ :=
      isTopologicalBasis_range_sierpinskiCylinder.exists_subset_of_mem_open hxB (hB_open j)
    have h_open_inter : IsOpen (U u ∩ ⋂ m ∈ J, U m) :=
      (hU_open u).inter (isOpen_biInter_finset fun m _ ↦ hU_open m)
    have hx_inter : x ∈ U u ∩ ⋂ m ∈ J, U m := ⟨hxu, mem_iInter₂.mpr hxJ⟩
    obtain ⟨_, ⟨v, rfl⟩, hxv, hv_sub⟩ := hU.exists_subset_of_mem_open hx_inter h_open_inter
    exact mem_iUnion₂.mpr ⟨v, ⟨hv_sub.trans inter_subset_left, fun _ ↦ ⟨J, hJB, fun m hm ↦
      hv_sub.trans (inter_subset_right.trans (iInter₂_subset m hm))⟩⟩, hxv⟩
  · exact mem_iUnion₂.mpr ⟨u, ⟨Subset.rfl, fun h' ↦ False.elim (h h')⟩, hxu⟩

/-- **Posite cover chain convergence**: any sequence `u` stepping through `positeCoverSet` along a
surjective enumeration `epair : ℕ → ℕ × Finset ℕ` realizes `x : X` with
`x ∈ U n ↔ ∃ s, U (u s) ⊆ U n`. -/
theorem exists_mem_of_positeCoverSet_chain {X : Type*} {U : ℕ → Set X}
    {A B : ℕ → Set (ℕ → Prop)} (hA_open : ∀ j, IsOpen (A j))
    (hrange : Set.range (sierpinskiEval U) = ⋂ j : ℕ, (A j ⇨ B j))
    {epair : ℕ → ℕ × Finset ℕ} (hepair : Function.Surjective epair) {u : ℕ → ℕ}
    (hu_cov : ∀ s : ℕ, u (s + 1) ∈
      positeCoverSet U A B (epair (Nat.unpair s).1).1 (epair (Nat.unpair s).1).2 (u s)) :
    ∃ x : X, ∀ n : ℕ, x ∈ U n ↔ ∃ s : ℕ, U (u s) ⊆ U n := by
  have hu_mono : ∀ ⦃s t : ℕ⦄, s ≤ t → U (u t) ⊆ U (u s) := fun s t hst ↦ by
    induction hst with
    | refl => exact Subset.rfl
    | @step m _ ih => exact ((hu_cov m).1).trans ih
  let y : ℕ → Prop := fun n ↦ ∃ s : ℕ, U (u s) ⊆ U n
  have hy_range : y ∈ Set.range (sierpinskiEval U) := by
    rw [hrange, mem_iInter]; intro j hyA
    obtain ⟨_, ⟨I, rfl⟩, hyI, hIA⟩ :=
      isTopologicalBasis_range_sierpinskiCylinder.exists_subset_of_mem_open hyA (hA_open j)
    choose s_of hs_of using fun i : I ↦ hyI i.val i.property
    let M : ℕ := I.attach.sup s_of
    have hM : U (u M) ⊆ ⋂ i ∈ I, U i := subset_iInter₂_iff.mpr fun i hi ↦
      (hu_mono (Finset.le_sup (Finset.mem_attach I ⟨i, hi⟩))).trans (hs_of ⟨i, hi⟩)
    obtain ⟨r, hr⟩ := hepair (j, I)
    let s : ℕ := Nat.pair r (Nat.pair M r)
    have hs_M : M ≤ s := (Nat.left_le_pair M r).trans (Nat.right_le_pair r (Nat.pair M r))
    have hcov_s := hu_cov s
    rw [Nat.unpair_pair, hr, mem_positeCoverSet] at hcov_s
    obtain ⟨J, hJB, hJ_sub⟩ := hcov_s.2 ⟨hIA, (hu_mono hs_M).trans hM⟩
    exact hJB fun m hm ↦ ⟨s + 1, hJ_sub m hm⟩
  rcases hy_range with ⟨x, hx⟩
  exact ⟨x, fun n ↦ by simpa [sierpinskiEval_apply] using (congr_fun hx n)⟩

/-- **Baire category theorem for quasi-Polish spaces**: every quasi-Polish space is `BaireSpace`. -/
instance (priority := 100) IsQuasiPolishSpace.baireSpace {X : Type*} [TopologicalSpace X]
    [IsQuasiPolishSpace X] : BaireSpace X where
  baire_property D hDo hDd := by
    obtain ⟨U, _, hUo, hU⟩ := exists_nat_open_basis_zero_univ X
    obtain ⟨A, B, hAo, hBo, hrange⟩ :=
      isPi0Two_iff.mp (IsQuasiPolishSpace.isPi0Two_range_sierpinskiEval hU)
    obtain ⟨epair, hepair⟩ := exists_surjective_nat (ℕ × Finset ℕ)
    rw [dense_iff_inter_open]; intro O hOo ⟨x₀, hx₀⟩
    obtain ⟨_, ⟨u₀, rfl⟩, hx₀u₀, hu₀O⟩ := hU.exists_subset_of_mem_open hx₀ hOo
    have h_step : ∀ (s : ℕ) (v : {u : ℕ // (U u).Nonempty}),
        ∃ w : {u : ℕ // (U u).Nonempty},
          w.val ∈ positeCoverSet U A B (epair (Nat.unpair s).1).1 (epair (Nat.unpair s).1).2 v.val ∧
            U w.val ⊆ D s := fun s v ↦ by
      obtain ⟨y₀, hy₀⟩ := v.property
      rw [eq_biUnion_positeCoverSet hU hBo hrange (epair (Nat.unpair s).1).1
        (epair (Nat.unpair s).1).2 v.val] at hy₀
      obtain ⟨m, hm_cov, hym⟩ := mem_iUnion₂.mp hy₀
      obtain ⟨y₁, hy₁m, hy₁D⟩ := dense_iff_inter_open.mp (hDd s) (U m) (hUo m) ⟨y₀, hym⟩
      obtain ⟨_, ⟨w, rfl⟩, hy₁w, hw_sub⟩ :=
        hU.exists_subset_of_mem_open (⟨hy₁m, hy₁D⟩ : y₁ ∈ U m ∩ D s) ((hUo m).inter (hDo s))
      exact ⟨⟨w, y₁, hy₁w⟩, mem_positeCoverSet_of_subset (hw_sub.trans inter_subset_left) hm_cov,
        hw_sub.trans inter_subset_right⟩
    choose next hnext_cov hnext_D using h_step
    let u_sub : ℕ → {u : ℕ // (U u).Nonempty} := fun s ↦ Nat.rec ⟨u₀, x₀, hx₀u₀⟩ next s
    obtain ⟨x, hx⟩ := exists_mem_of_positeCoverSet_chain hAo hrange hepair
      (fun s ↦ hnext_cov s (u_sub s))
    exact ⟨x, hu₀O ((hx u₀).mpr ⟨0, Subset.rfl⟩), mem_iInter.mpr fun s ↦
      hnext_D s (u_sub s) ((hx (u_sub (s + 1)).val).mpr ⟨s + 1, Subset.rfl⟩)⟩

/-- **Existence of a characterizing posite cover presentation** on any quasi-Polish space `X` with
countable open basis `U : ℕ → Set X`. -/
theorem IsQuasiPolishSpace.exists_isPositeCover {X : Type*} [TopologicalSpace X]
    [IsQuasiPolishSpace X] {U : ℕ → Set X} (hU : IsTopologicalBasis (Set.range U)) :
    ∃ (u : ℕ → ℕ) (𝒱 : ℕ → Set ℕ), IsPositeCover U u 𝒱 ∧ ∀ C : Set ℕ,
      IsOpenCoverCoideal U u 𝒱 C ↔
        ∃ F : LowerPowerspace X, C = {n : ℕ | ((F : Set X) ∩ U n).Nonempty} := by
  obtain ⟨A, B, hAo, hBo, hrange⟩ :=
    isPi0Two_iff.mp (IsQuasiPolishSpace.isPi0Two_range_sierpinskiEval hU)
  obtain ⟨epair, hepair⟩ := exists_surjective_nat (ℕ × Finset ℕ)
  let u : ℕ → ℕ := fun k ↦ (Nat.unpair k).2
  let 𝒱 : ℕ → Set ℕ := fun k ↦
    positeCoverSet U A B (epair (Nat.unpair k).1).1 (epair (Nat.unpair k).1).2 (Nat.unpair k).2
  have hP : IsPositeCover U u 𝒱 :=
    ⟨fun k ↦ eq_biUnion_positeCoverSet hU hBo hrange
        (epair (Nat.unpair k).1).1 (epair (Nat.unpair k).1).2 (Nat.unpair k).2,
      fun k u' hsub ↦ ⟨Nat.pair (Nat.unpair k).1 u', by simp [u], by
        simp only [𝒱, Nat.unpair_pair]; exact positeCoverSet_mono U A B _ _ hsub⟩⟩
  refine ⟨u, 𝒱, hP, fun C ↦ ⟨fun hC ↦ ?_, fun ⟨F, hF⟩ ↦ ?_⟩⟩
  · let F : LowerPowerspace X :=
      ⟨⟨(⋃ m ∈ Cᶜ, U m)ᶜ, isClosed_compl_iff.mpr (isOpen_biUnion fun m _ ↦ hU.isOpen ⟨m, rfl⟩)⟩⟩
    refine ⟨F, Subset.antisymm (fun u₀ hu₀ ↦ ?_) (fun n ⟨x, hxF, hxn⟩ ↦ ?_)⟩
    · choose next hnext_cov hnext_mem using fun (s : ℕ) (v : {n : ℕ // n ∈ C}) ↦
        hC.exists_mem_cover (k := Nat.pair (Nat.unpair s).1 v.val) (by simp [u, v.property])
      let u_sub : ℕ → {n : ℕ // n ∈ C} :=
        fun s ↦ Nat.rec ⟨u₀, hu₀⟩ (fun s v ↦ ⟨next s v, hnext_mem s v⟩) s
      obtain ⟨x, hx⟩ := exists_mem_of_positeCoverSet_chain hAo hrange hepair fun s ↦ by
        simpa only [𝒱, Nat.unpair_pair] using hnext_cov s (u_sub s)
      refine ⟨x, fun hxm ↦ ?_, (hx u₀).mpr ⟨0, Subset.rfl⟩⟩
      obtain ⟨m, hmC, hxm⟩ := mem_iUnion₂.mp hxm
      obtain ⟨s, hs⟩ := (hx m).mp hxm
      exact hmC (hC.mono hs (u_sub s).property)
    · by_contra hnC; exact hxF (mem_iUnion₂.mpr ⟨n, hnC, hxn⟩)
  · exact hF ▸ LowerPowerspace.isOpenCoverCoideal_setOf_inter_nonempty hP F

end PositeCoverChainAndBaire

/-! ### Bijections with open-cover co-ideals and prime filters, and $\mathcal{F}(X)$ -/

section CoidealAndPrimeFilterEquivs
variable {X : Type*} [TopologicalSpace X] {U : ℕ → Set X} {u : ℕ → ℕ} {𝒱 : ℕ → Set ℕ}

/-- When `U` forms a topological basis of `X`, `F ↦ {n | ((F : Set X) ∩ U n).Nonempty}` is
injective on `LowerPowerspace X`. -/
theorem LowerPowerspace.injective_setOf_inter_nonempty (hU : IsTopologicalBasis (Set.range U)) :
    Function.Injective (fun F : LowerPowerspace X ↦ {n : ℕ | ((F : Set X) ∩ U n).Nonempty}) :=
  fun _ _ h_eq ↦ (LowerPowerspace.isEmbedding_basisEval hU).injective
    (funext fun n ↦ propext (Set.ext_iff.mp h_eq n))

private lemma lowerPowerspace_compl_biUnion_eq (hU : IsTopologicalBasis (Set.range U))
    (G : LowerPowerspace X) :
    (⟨⟨(⋃ m ∈ {n : ℕ | ((G : Set X) ∩ U n).Nonempty}ᶜ, U m)ᶜ,
      isClosed_compl_iff.mpr (isOpen_biUnion fun m _ ↦ hU.isOpen ⟨m, rfl⟩)⟩⟩ :
        LowerPowerspace X) = G := by
  refine SetLike.ext' (Set.ext fun x ↦ ?_)
  simp only [LowerPowerspace.coe_mk, Closeds.coe_mk, mem_compl_iff, mem_iUnion, exists_prop,
    not_exists, not_and]
  refine ⟨fun hxnot ↦ ?_, fun hxG m hm hxm ↦ hm ⟨x, hxG, hxm⟩⟩
  by_contra hxG
  obtain ⟨_, ⟨m, rfl⟩, hxm, hm_sub⟩ := hU.exists_subset_of_mem_open hxG G.isClosed.isOpen_compl
  exact hxnot m (fun ⟨y, hyG, hym⟩ ↦ hm_sub hym hyG) hxm

/-- Explicit computable equivalence between `LowerPowerspace X` and open-cover co-ideals for a
characterizing posite cover presentation `(u, 𝒱)` on `U`, with inverse `(⋃ m ∈ Cᶜ, U m)ᶜ`. -/
def LowerPowerspace.equivOpenCoverCoideal (hU : IsTopologicalBasis (Set.range U))
    (hP : ∀ C : Set ℕ, IsOpenCoverCoideal U u 𝒱 C ↔
      ∃ F : LowerPowerspace X, C = {n : ℕ | ((F : Set X) ∩ U n).Nonempty}) :
    LowerPowerspace X ≃ {C : Set ℕ // IsOpenCoverCoideal U u 𝒱 C} where
  toFun F := ⟨{n : ℕ | ((F : Set X) ∩ U n).Nonempty}, (hP _).mpr ⟨F, rfl⟩⟩
  invFun C := ⟨⟨(⋃ m ∈ (C : Set ℕ)ᶜ, U m)ᶜ,
    isClosed_compl_iff.mpr (isOpen_biUnion fun m _ ↦ hU.isOpen ⟨m, rfl⟩)⟩⟩
  left_inv F := lowerPowerspace_compl_biUnion_eq hU F
  right_inv C := by
    obtain ⟨G, hCG⟩ := (hP C.val).mp C.property; ext n
    have hG : (⟨⟨(⋃ m ∈ (C : Set ℕ)ᶜ, U m)ᶜ,
        isClosed_compl_iff.mpr (isOpen_biUnion fun m _ ↦ hU.isOpen ⟨m, rfl⟩)⟩⟩ :
          LowerPowerspace X) = G := by simpa only [hCG] using lowerPowerspace_compl_biUnion_eq hU G
    change (((⟨⟨(⋃ m ∈ (C : Set ℕ)ᶜ, U m)ᶜ, _⟩⟩ : LowerPowerspace X) : Set X) ∩ U n).Nonempty ↔
      n ∈ (C : Set ℕ)
    rw [hG, hCG]; rfl

/-- Coerced forward evaluation of `LowerPowerspace.equivOpenCoverCoideal`. -/
@[simp, grind =] theorem LowerPowerspace.coe_equivOpenCoverCoideal_apply
    (hU : IsTopologicalBasis (Set.range U)) (hP : ∀ C : Set ℕ, IsOpenCoverCoideal U u 𝒱 C ↔
      ∃ F : LowerPowerspace X, C = {n : ℕ | ((F : Set X) ∩ U n).Nonempty}) (F : LowerPowerspace X) :
    ((LowerPowerspace.equivOpenCoverCoideal hU hP F :
      {C : Set ℕ // IsOpenCoverCoideal U u 𝒱 C}) : Set ℕ) =
      {n : ℕ | ((F : Set X) ∩ U n).Nonempty} := by rfl

/-- Membership characterization of `LowerPowerspace.equivOpenCoverCoideal hU hP F`. -/
theorem LowerPowerspace.mem_coe_equivOpenCoverCoideal_apply
    (hU : IsTopologicalBasis (Set.range U)) (hP : ∀ C : Set ℕ, IsOpenCoverCoideal U u 𝒱 C ↔
      ∃ F : LowerPowerspace X, C = {n : ℕ | ((F : Set X) ∩ U n).Nonempty})
    (F : LowerPowerspace X) (n : ℕ) :
    n ∈ ((LowerPowerspace.equivOpenCoverCoideal hU hP F :
      {C : Set ℕ // IsOpenCoverCoideal U u 𝒱 C}) : Set ℕ) ↔ ((F : Set X) ∩ U n).Nonempty := Iff.rfl

/-- Coerced inverse evaluation of `LowerPowerspace.equivOpenCoverCoideal`. -/
@[simp, grind =] theorem LowerPowerspace.coe_equivOpenCoverCoideal_symm_apply
    (hU : IsTopologicalBasis (Set.range U)) (hP : ∀ C : Set ℕ, IsOpenCoverCoideal U u 𝒱 C ↔
      ∃ F : LowerPowerspace X, C = {n : ℕ | ((F : Set X) ∩ U n).Nonempty})
    (C : {C : Set ℕ // IsOpenCoverCoideal U u 𝒱 C}) :
    (((LowerPowerspace.equivOpenCoverCoideal hU hP).symm C : LowerPowerspace X) : Set X) =
      (⋃ m ∈ (C : Set ℕ)ᶜ, U m)ᶜ := by rfl

/-- When every closed subspace of `X` is a `BaireSpace` and `(u, 𝒱)` characterizes open-cover
co-ideals of `LowerPowerspace X` along a basis `U`, `IsPositePrimeFilter U u 𝒱 A` holds iff
`A = {n | x ∈ U n}` for some `x : X`. -/
theorem isPositePrimeFilter_iff_exists_eq_setOf_mem (hBaire : ∀ F : Closeds X, BaireSpace F)
    (hU : IsTopologicalBasis (Set.range U)) (hP : ∀ C : Set ℕ, IsOpenCoverCoideal U u 𝒱 C ↔
      ∃ F : LowerPowerspace X, C = {n : ℕ | ((F : Set X) ∩ U n).Nonempty})
    {A : Set ℕ} : IsPositePrimeFilter U u 𝒱 A ↔ ∃ x : X, A = {n : ℕ | x ∈ U n} := by
  refine ⟨fun hA ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨F, hAF⟩ := (hP A).mp hA.isOpenCoverCoideal
    have _ : BaireSpace F.toCloseds := hBaire F.toCloseds
    obtain ⟨n₀, hn₀⟩ := hA.nonempty
    obtain ⟨x₀, hx₀F, _⟩ := (Set.ext_iff.mp hAF n₀).mp hn₀
    have _ : Nonempty F.toCloseds := ⟨⟨x₀, hx₀F⟩⟩
    have hV_open : ∀ a : A, IsOpen ((Subtype.val : F.toCloseds → X) ⁻¹' U a.val) := fun a ↦
      (hU.isOpen ⟨a.val, rfl⟩).preimage continuous_subtypeVal
    have hV_dense : ∀ a : A, Dense ((Subtype.val : F.toCloseds → X) ⁻¹' U a.val) := fun a ↦ by
      rw [dense_iff_inter_open]; rintro W hW ⟨⟨y, hyF⟩, hyW⟩
      obtain ⟨O, hO_open, rfl⟩ := isOpen_induced_iff.mp hW
      obtain ⟨_, ⟨m, rfl⟩, hym, hmO⟩ := hU.exists_subset_of_mem_open hyW hO_open
      obtain ⟨k, hkA, hk_sub⟩ := hA.directed a.property ((Set.ext_iff.mp hAF m).mpr ⟨y, hyF, hym⟩)
      obtain ⟨z, hzF, hzk⟩ := (Set.ext_iff.mp hAF k).mp hkA
      exact ⟨⟨z, hzF⟩, hmO (hk_sub hzk).2, (hk_sub hzk).1⟩
    obtain ⟨⟨x, hxF⟩, hx_inter⟩ := (dense_iInter_of_isOpen hV_open hV_dense).nonempty
    exact ⟨x, Set.ext fun n ↦ ⟨fun hnA ↦ mem_iInter.mp hx_inter ⟨n, hnA⟩,
      fun hxn ↦ (Set.ext_iff.mp hAF n).mpr ⟨x, hxF, hxn⟩⟩⟩
  · subst hx
    refine ⟨(hP _).mpr ⟨⟨Closeds.closure {x}⟩, ?_⟩, nonempty_and_directed_setOf_mem hU x⟩
    ext n; simp [closure_inter_open_nonempty_iff (hU.isOpen ⟨n, rfl⟩)]

/-- On a $T_0$ space `X` whose closed subspaces are Baire spaces, `x ↦ {n | x ∈ U n}` is a
bijection between `X` and `{A : Set ℕ // IsPositePrimeFilter U u 𝒱 A}`. -/
noncomputable def equivPositePrimeFilter [T0Space X] (hBaire : ∀ F : Closeds X, BaireSpace F)
    (hU : IsTopologicalBasis (Set.range U)) (hP : ∀ C : Set ℕ, IsOpenCoverCoideal U u 𝒱 C ↔
      ∃ F : LowerPowerspace X, C = {n : ℕ | ((F : Set X) ∩ U n).Nonempty}) :
    X ≃ {A : Set ℕ // IsPositePrimeFilter U u 𝒱 A} :=
  Equiv.ofBijective
    (fun x ↦ ⟨{n : ℕ | x ∈ U n},
      (isPositePrimeFilter_iff_exists_eq_setOf_mem hBaire hU hP).mpr ⟨x, rfl⟩⟩)
    ⟨fun _ _ hxy ↦ (isEmbedding_sierpinskiEval hU).injective
        (funext fun n ↦ propext (Set.ext_iff.mp (Subtype.ext_iff.mp hxy) n)),
      fun ⟨_, hA⟩ ↦
        let ⟨x, hx⟩ := (isPositePrimeFilter_iff_exists_eq_setOf_mem hBaire hU hP).mp hA
        ⟨x, Subtype.ext hx.symm⟩⟩

/-- Coerced forward evaluation of `TopologicalSpace.equivPositePrimeFilter`. -/
@[simp, grind =] theorem coe_equivPositePrimeFilter_apply [T0Space X]
    (hBaire : ∀ F : Closeds X, BaireSpace F) (hU : IsTopologicalBasis (Set.range U))
    (hP : ∀ C : Set ℕ, IsOpenCoverCoideal U u 𝒱 C ↔
      ∃ F : LowerPowerspace X, C = {n : ℕ | ((F : Set X) ∩ U n).Nonempty}) (x : X) :
    ((equivPositePrimeFilter hBaire hU hP x :
      {A : Set ℕ // IsPositePrimeFilter U u 𝒱 A}) : Set ℕ) = {n : ℕ | x ∈ U n} := by rfl

/-- Membership characterization of `TopologicalSpace.equivPositePrimeFilter`. -/
theorem mem_coe_equivPositePrimeFilter_apply [T0Space X]
    (hBaire : ∀ F : Closeds X, BaireSpace F) (hU : IsTopologicalBasis (Set.range U))
    (hP : ∀ C : Set ℕ, IsOpenCoverCoideal U u 𝒱 C ↔
      ∃ F : LowerPowerspace X, C = {n : ℕ | ((F : Set X) ∩ U n).Nonempty}) (x : X) (n : ℕ) :
    n ∈ ((equivPositePrimeFilter hBaire hU hP x :
      {A : Set ℕ // IsPositePrimeFilter U u 𝒱 A}) : Set ℕ) ↔ x ∈ U n := Iff.rfl

/-- Inverse membership characterization of `TopologicalSpace.equivPositePrimeFilter`. -/
@[simp] theorem mem_equivPositePrimeFilter_symm_apply_iff [T0Space X]
    (hBaire : ∀ F : Closeds X, BaireSpace F) (hU : IsTopologicalBasis (Set.range U))
    (hP : ∀ C : Set ℕ, IsOpenCoverCoideal U u 𝒱 C ↔
      ∃ F : LowerPowerspace X, C = {n : ℕ | ((F : Set X) ∩ U n).Nonempty})
    (A : {A : Set ℕ // IsPositePrimeFilter U u 𝒱 A}) (n : ℕ) :
    (equivPositePrimeFilter hBaire hU hP).symm A ∈ U n ↔ n ∈ (A : Set ℕ) := by
  rw [← mem_coe_equivPositePrimeFilter_apply hBaire hU hP, Equiv.apply_symm_apply]

/-- Quasi-Polish specialization of `isPositePrimeFilter_iff_exists_eq_setOf_mem`. -/
theorem IsQuasiPolishSpace.isPositePrimeFilter_iff_exists_eq_setOf_mem [IsQuasiPolishSpace X]
    (hU : IsTopologicalBasis (Set.range U)) (hP : ∀ C : Set ℕ, IsOpenCoverCoideal U u 𝒱 C ↔
      ∃ F : LowerPowerspace X, C = {n : ℕ | ((F : Set X) ∩ U n).Nonempty})
    {A : Set ℕ} : IsPositePrimeFilter U u 𝒱 A ↔ ∃ x : X, A = {n : ℕ | x ∈ U n} :=
  TopologicalSpace.isPositePrimeFilter_iff_exists_eq_setOf_mem
    (fun F ↦ have := F.isClosed.isQuasiPolishSpace; inferInstance) hU hP

/-- Quasi-Polish specialization of `equivPositePrimeFilter`. -/
noncomputable def IsQuasiPolishSpace.equivPositePrimeFilter [IsQuasiPolishSpace X]
    (hU : IsTopologicalBasis (Set.range U)) (hP : ∀ C : Set ℕ, IsOpenCoverCoideal U u 𝒱 C ↔
      ∃ F : LowerPowerspace X, C = {n : ℕ | ((F : Set X) ∩ U n).Nonempty}) :
    X ≃ {A : Set ℕ // IsPositePrimeFilter U u 𝒱 A} :=
  TopologicalSpace.equivPositePrimeFilter
    (fun F ↦ have := F.isClosed.isQuasiPolishSpace; inferInstance) hU hP

/-- **Quasi-Polishness of the lower powerspace**: `LowerPowerspace X` is quasi-Polish whenever `X`
is quasi-Polish. -/
instance LowerPowerspace.instIsQuasiPolishSpace [IsQuasiPolishSpace X] :
    IsQuasiPolishSpace (LowerPowerspace X) := by
  obtain ⟨U, _, _, hU⟩ := exists_nat_open_basis_zero_univ X
  obtain ⟨u, 𝒱, _, hP⟩ := IsQuasiPolishSpace.exists_isPositeCover hU
  refine IsQuasiPolishSpace.of_isEmbedding (LowerPowerspace.isEmbedding_basisEval hU) ?_
  have h_range : Set.range (LowerPowerspace.basisEval U) =
      (⋂ p : {p : ℕ × ℕ // U p.1 ⊆ U p.2}, ({z : ℕ → Prop | z p.val.1} ⇨ {z : ℕ →
        Prop | z p.val.2})) ∩
      (⋂ k : ℕ, ({z : ℕ → Prop | z (u k)} ⇨ ⋃ m ∈ 𝒱 k, {z : ℕ → Prop | z m})) := by
    ext y
    simp only [mem_range, mem_inter_iff, mem_iInter, mem_himp_iff, mem_ofPred_eq, mem_iUnion,
      exists_prop, Subtype.forall, Prod.forall]
    have hy_iff : (∃ F : LowerPowerspace X, LowerPowerspace.basisEval U F = y) ↔
        ∃ F : LowerPowerspace X, {n : ℕ | y n} = {n : ℕ | ((F : Set X) ∩ U n).Nonempty} :=
      exists_congr fun F ↦ by
        simp only [funext_iff, eq_iff_iff, Set.ext_iff, mem_ofPred_eq,
          LowerPowerspace.basisEval_apply]
        exact forall_congr' fun _ ↦ iff_comm
    rw [hy_iff, ← hP {n : ℕ | y n}, isOpenCoverCoideal_iff]; rfl
  rw [h_range]
  have h_open : ∀ n : ℕ, IsOpen {z : ℕ → Prop | z n} :=
    fun n ↦ continuous_Prop.mp (continuous_apply n)
  exact IsPi0Two.inter
    (IsPi0Two.iInter_countable fun p ↦ IsPi0Two.himp_of_isOpen (h_open p.val.1) (h_open p.val.2))
    (IsPi0Two.iInter_nat fun k ↦
      IsPi0Two.himp_of_isOpen (h_open (u k)) (isOpen_biUnion fun m _ ↦ h_open m))

end CoidealAndPrimeFilterEquivs
end TopologicalSpace
