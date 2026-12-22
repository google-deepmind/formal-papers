module

public import PaperLib.Combinatorics.DigitalTopology.Homotopy
public import PaperLib.Combinatorics.DigitalTopology.Hyperspace

/-!
# Digital Hyperspace Homotopy: Induced Homotopies, Contractibility, and Deformation Retractions

Reusable Layer-3 foundations transferring digital homotopies, homotopy equivalences,
contractibility, and deformation retractions from simple graphs `SimpleGraph V` to their full
digital hyperspaces `G.hyperspaceGraph` (`NonemptyFinset V`) and connected digital hyperspaces
`G.connectedHyperspace` (`G.connectedSubset`):
1. Induced homotopies `DigitalHomotopy.hyperspace`, `DigitalHomotopy.connectedHyperspace`,
   `StrongDigitalHomotopy.hyperspace`, and `StrongDigitalHomotopy.connectedHyperspace`, together
   with time-slice, reflexivity, symmetry, transitivity, and basepoint-preservation APIs
   (`DigitalHomotopy.IsPointed.hyperspace`, `DigitalHomotopy.IsPointed.connectedHyperspace`,
   `StrongDigitalHomotopy.IsPointed.hyperspace`,
   `StrongDigitalHomotopy.IsPointed.connectedHyperspace`).
2. Transfer of homotopy relations (`DigitalHomotopic.hyperspace`,
   `DigitalHomotopic.connectedHyperspace`, `StrongDigitalHomotopic.hyperspace`,
   `StrongDigitalHomotopic.connectedHyperspace`, `PointedDigitalHomotopic.hyperspace`,
   `PointedDigitalHomotopic.connectedHyperspace`, `PointedStrongDigitalHomotopic.hyperspace`,
   `PointedStrongDigitalHomotopic.connectedHyperspace`).
3. Functoriality on constant digital maps (`hyperspaceMap_const`, `connectedHyperspaceMap_const`)
   and transfer of homotopy equivalences and contractibility (`IsDigitalHomotopyEquiv.hyperspace`,
   `IsDigitalHomotopyEquiv.connectedHyperspace`, `IsStrongDigitalHomotopyEquiv.hyperspace`,
   `IsStrongDigitalHomotopyEquiv.connectedHyperspace`, `IsPointedDigitalHomotopyEquiv.hyperspace`,
   `IsPointedDigitalHomotopyEquiv.connectedHyperspace`,
   `IsPointedStrongDigitalHomotopyEquiv.hyperspace`,
   `IsPointedStrongDigitalHomotopyEquiv.connectedHyperspace`, `IsDigitalContractible.hyperspace`,
   `IsDigitalContractible.connectedHyperspace`, `IsStrongDigitalContractible.hyperspace`,
   `IsStrongDigitalContractible.connectedHyperspace`, `IsPointedDigitalContractible.hyperspace`,
   `IsPointedDigitalContractible.connectedHyperspace`,
   `IsPointedStrongDigitalContractible.hyperspace`,
   `IsPointedStrongDigitalContractible.connectedHyperspace`).
4. Transfer of digital deformation retractions (`IsDigitalDeformRetraction.hyperspace`,
   `IsDigitalDeformRetraction.connectedHyperspace`, `IsStrongHtpyDeformRetraction.hyperspace`,
   `IsStrongHtpyDeformRetraction.connectedHyperspace`, `IsFixedDeformRetraction.hyperspace`,
   `IsFixedDeformRetraction.connectedHyperspace`, `IsStrongFixedDeformRetraction.hyperspace`,
   `IsStrongFixedDeformRetraction.connectedHyperspace`) onto subsets contained in `Y`.
5. Concrete witness `pathGraph_three_hyperspace_contractible_witness` on `pathGraph 3`.

## Main declarations

- Induced homotopies & basepoints: `DigitalHomotopy.hyperspace`, `DigitalHomotopy.hyperspace_trans`,
  `DigitalHomotopy.connectedHyperspace`, `DigitalHomotopy.connectedHyperspace_trans`,
  `DigitalHomotopy.IsPointed.hyperspace`, `DigitalHomotopy.IsPointed.connectedHyperspace`,
  `DigitalHomotopy.hyperspace_isPointed_of_forall`,
  `DigitalHomotopy.connectedHyperspace_isPointed_of_forall`, `StrongDigitalHomotopy.hyperspace`,
  `StrongDigitalHomotopy.hyperspace_trans`, `StrongDigitalHomotopy.connectedHyperspace`,
  `StrongDigitalHomotopy.connectedHyperspace_trans`, `StrongDigitalHomotopy.IsPointed.hyperspace`,
  `StrongDigitalHomotopy.IsPointed.connectedHyperspace`,
  `StrongDigitalHomotopy.hyperspace_isPointed_of_forall`,
  `StrongDigitalHomotopy.connectedHyperspace_isPointed_of_forall`.
- Homotopy relations: `DigitalHomotopic.hyperspace`, `DigitalHomotopic.connectedHyperspace`,
  `StrongDigitalHomotopic.hyperspace`, `StrongDigitalHomotopic.connectedHyperspace`,
  `PointedDigitalHomotopic.hyperspace`, `PointedDigitalHomotopic.connectedHyperspace`,
  `PointedStrongDigitalHomotopic.hyperspace`, `PointedStrongDigitalHomotopic.connectedHyperspace`.
- Equivalences & contractibility: `hyperspaceMap_const`, `connectedHyperspaceMap_const`,
  `IsDigitalHomotopyEquiv.hyperspace`, `IsDigitalHomotopyEquiv.connectedHyperspace`,
  `IsStrongDigitalHomotopyEquiv.hyperspace`, `IsStrongDigitalHomotopyEquiv.connectedHyperspace`,
  `IsPointedDigitalHomotopyEquiv.hyperspace`,
  `IsPointedDigitalHomotopyEquiv.connectedHyperspace`,
  `IsPointedStrongDigitalHomotopyEquiv.hyperspace`,
  `IsPointedStrongDigitalHomotopyEquiv.connectedHyperspace`, `IsDigitalContractible.hyperspace`,
  `IsDigitalContractible.connectedHyperspace`, `IsStrongDigitalContractible.hyperspace`,
  `IsStrongDigitalContractible.connectedHyperspace`, `IsPointedDigitalContractible.hyperspace`,
  `IsPointedDigitalContractible.connectedHyperspace`,
  `IsPointedStrongDigitalContractible.hyperspace`,
  `IsPointedStrongDigitalContractible.connectedHyperspace`.
- Deformation retractions & witness: `subtypeVal_comp_hyperspaceRetraction`,
  `subtypeVal_comp_connectedHyperspaceRetraction`, `IsDigitalDeformRetraction.hyperspace`,
  `IsDigitalDeformRetraction.connectedHyperspace`, `IsStrongHtpyDeformRetraction.hyperspace`,
  `IsStrongHtpyDeformRetraction.connectedHyperspace`, `IsFixedDeformRetraction.hyperspace`,
  `IsFixedDeformRetraction.connectedHyperspace`, `IsStrongFixedDeformRetraction.hyperspace`,
  `IsStrongFixedDeformRetraction.connectedHyperspace`,
  `pathGraph_three_hyperspace_contractible_witness`.

## References

* Laurence Boxer, *Hyperspaces and Function Graphs in Digital Topology*, arXiv:2108.13310 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Induced Homotopies on `hyperspaceGraph` and `connectedHyperspace` -/

section InducedHomotopies

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma hyperspaceGraph_adjOrEq_image_self {φ ψ : V → W} (A : NonemptyFinset V)
    (h : ∀ a ∈ A, H.AdjOrEq (φ a) (ψ a)) :
    H.hyperspaceGraph.AdjOrEq (A.image φ) (A.image ψ) := by
  rw [hyperspaceGraph_adjOrEq_iff]
  refine ⟨fun y hy ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := NonemptyFinset.mem_image.mp hy
    exact ⟨ψ a, NonemptyFinset.mem_image.mpr ⟨a, ha, rfl⟩, h a ha⟩
  · obtain ⟨a, ha, rfl⟩ := NonemptyFinset.mem_image.mp hz
    exact ⟨φ a, NonemptyFinset.mem_image.mpr ⟨a, ha, rfl⟩, adjOrEq_symm (h a ha)⟩

private lemma hyperspaceGraph_adjOrEq_image {φ ψ : V → W} {A B : NonemptyFinset V}
    (hAB : G.hyperspaceGraph.AdjOrEq A B)
    (h : ∀ ⦃a b : V⦄, G.AdjOrEq a b → H.AdjOrEq (φ a) (ψ b)) :
    H.hyperspaceGraph.AdjOrEq (A.image φ) (B.image ψ) := by
  obtain ⟨h1, h2⟩ := hyperspaceGraph_adjOrEq_iff.mp hAB
  rw [hyperspaceGraph_adjOrEq_iff]
  refine ⟨fun y hy ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := NonemptyFinset.mem_image.mp hy
    obtain ⟨b, hb, hab⟩ := h1 a ha
    exact ⟨ψ b, NonemptyFinset.mem_image.mpr ⟨b, hb, rfl⟩, h hab⟩
  · obtain ⟨b, hb, rfl⟩ := NonemptyFinset.mem_image.mp hz
    obtain ⟨a, ha, hba⟩ := h2 b hb
    exact ⟨φ a, NonemptyFinset.mem_image.mpr ⟨a, ha, rfl⟩, adjOrEq_symm (h (adjOrEq_symm hba))⟩

private lemma connectedHyperspace_adjOrEq_iff_val {A B : G.connectedSubset} :
    G.connectedHyperspace.AdjOrEq A B ↔ G.hyperspaceGraph.AdjOrEq A.val B.val :=
  connectedHyperspace_adjOrEq_iff.trans hyperspaceGraph_adjOrEq_iff.symm

private lemma connectedHyperspaceMap_val (f : DigitalMap G H) (A : G.connectedSubset) :
    (f.connectedHyperspaceMap A).val = A.val.image f :=
  congrArg Subtype.val (f.connectedHyperspaceMap_apply A)

private lemma image_eq_self_of_forall_eq {φ : V → V} {A : NonemptyFinset V}
    (h : ∀ a ∈ A, φ a = a) : A.image φ = A := by
  ext x
  simp only [NonemptyFinset.mem_image]
  refine ⟨?_, fun hx ↦ ⟨x, hx, h x hx⟩⟩
  rintro ⟨a, ha, rfl⟩
  rwa [h a ha]

namespace DigitalHomotopy

section

variable {f g h : DigitalMap G H} {m m₁ m₂ : ℕ} {x₀ : V} {y₀ : W}

private def copyEndpoints (F : DigitalHomotopy G H f g m) {f' g' : DigitalMap G H}
    (hf : f = f') (hg : g = g') : DigitalHomotopy G H f' g' m where
  pos := F.pos
  toFun := F
  map_zero' x := hf ▸ F.apply_zero x
  map_last' x := hg ▸ F.apply_last x
  adj_time' x {_ _} ht := F.adj_time x ht
  adj_space' t {_ _} hx := F.adj_space t hx

private lemma isPointed_copyEndpoints {F : DigitalHomotopy G H f g m} {f' g' : DigitalMap G H}
    (hf : f = f') (hg : g = g') :
    (F.copyEndpoints hf hg).IsPointed x₀ y₀ ↔ F.IsPointed x₀ y₀ := by
  simp only [isPointed_iff, copyEndpoints, coe_mk]

/-- Induced `DigitalHomotopy` on full digital hyperspaces `G.hyperspaceGraph` and
`H.hyperspaceGraph` obtained by applying each time slice `F.atTime t` to nonempty finite
subsets. -/
noncomputable def hyperspace (F : DigitalHomotopy G H f g m) :
    DigitalHomotopy G.hyperspaceGraph H.hyperspaceGraph f.hyperspaceMap g.hyperspaceMap m where
  pos := F.pos
  toFun A t := (F.atTime t).hyperspaceMap A
  map_zero' A := by rw [F.atTime_zero]
  map_last' A := by rw [F.atTime_last]
  adj_time' A {_ _} ht := by
    simp only [DigitalMap.hyperspaceMap_apply]
    exact hyperspaceGraph_adjOrEq_image_self A fun a _ ↦ by
      simpa only [atTime_apply] using F.adj_time a ht
  adj_space' t {_ _} hA := (F.atTime t).hyperspaceMap.map_adjOrEq hA

/-- Definitional unfolding of `SimpleGraph.DigitalHomotopy.hyperspace`. -/
theorem hyperspace_def (F : DigitalHomotopy G H f g m) :
    F.hyperspace =
      { pos := F.pos
        toFun := fun A t ↦ (F.atTime t).hyperspaceMap A
        map_zero' := fun A ↦ by rw [F.atTime_zero]
        map_last' := fun A ↦ by rw [F.atTime_last]
        adj_time' := fun A {_ _} ht ↦ by
          simp only [DigitalMap.hyperspaceMap_apply]
          exact hyperspaceGraph_adjOrEq_image_self A fun a _ ↦ by
            simpa only [atTime_apply] using F.adj_time a ht
        adj_space' := fun t {_ _} hA ↦ (F.atTime t).hyperspaceMap.map_adjOrEq hA } := rfl

@[simp, grind =] theorem hyperspace_apply (F : DigitalHomotopy G H f g m)
    (A : NonemptyFinset V) (t : Fin (m + 1)) :
    F.hyperspace A t = A.image (fun x ↦ F x t) := by
  change (F.atTime t).hyperspaceMap A = A.image (fun x ↦ F x t)
  rw [DigitalMap.hyperspaceMap_apply]
  exact congrArg A.image (funext (F.atTime_apply t))

@[simp] theorem hyperspace_atTime (F : DigitalHomotopy G H f g m) (t : Fin (m + 1)) :
    F.hyperspace.atTime t = (F.atTime t).hyperspaceMap :=
  DigitalMap.ext fun A ↦ by
    simp only [atTime_apply, hyperspace_apply, DigitalMap.hyperspaceMap_apply]
    exact congrArg A.image (funext fun x ↦ (F.atTime_apply t x).symm)

@[simp] theorem hyperspace_refl (f : DigitalMap G H) :
    (refl f).hyperspace = refl f.hyperspaceMap :=
  ext fun A t ↦ by simp only [hyperspace_apply, refl_apply, DigitalMap.hyperspaceMap_apply]

@[simp] theorem hyperspace_symm (F : DigitalHomotopy G H f g m) :
    F.symm.hyperspace = F.hyperspace.symm :=
  ext fun A t ↦ by simp only [hyperspace_apply, symm_apply]

/-- Hyperspace functoriality commutes with concatenation of digital homotopies. -/
theorem hyperspace_trans (F₁ : DigitalHomotopy G H f g m₁) (F₂ : DigitalHomotopy G H g h m₂) :
    (F₁.trans F₂).hyperspace = F₁.hyperspace.trans F₂.hyperspace := by
  ext A t x
  by_cases ht : t.val ≤ m₁
  · rw [F₁.hyperspace.trans_apply_le F₂.hyperspace A ht, hyperspace_apply, hyperspace_apply]
    simp only [NonemptyFinset.mem_image, F₁.trans_apply_le F₂ _ ht]
  · have hge : m₁ ≤ t.val := by omega
    rw [F₁.hyperspace.trans_apply_ge F₂.hyperspace A hge, hyperspace_apply, hyperspace_apply]
    simp only [NonemptyFinset.mem_image, F₁.trans_apply_ge F₂ _ hge]

/-- Induced `DigitalHomotopy` on connected digital hyperspaces `G.connectedHyperspace` and
`H.connectedHyperspace` obtained by applying `(F.atTime t).connectedHyperspaceMap` at each time
slice. -/
noncomputable def connectedHyperspace (F : DigitalHomotopy G H f g m) :
    DigitalHomotopy G.connectedHyperspace H.connectedHyperspace
      f.connectedHyperspaceMap g.connectedHyperspaceMap m where
  pos := F.pos
  toFun A t := (F.atTime t).connectedHyperspaceMap A
  map_zero' A := by rw [F.atTime_zero]
  map_last' A := by rw [F.atTime_last]
  adj_time' A {_ _} ht := by
    rw [connectedHyperspace_adjOrEq_iff_val, connectedHyperspaceMap_val,
      connectedHyperspaceMap_val]
    exact hyperspaceGraph_adjOrEq_image_self A.val fun a _ ↦ by
      simpa only [atTime_apply] using F.adj_time a ht
  adj_space' t {_ _} hA := (F.atTime t).connectedHyperspaceMap.map_adjOrEq hA

/-- Definitional unfolding of `SimpleGraph.DigitalHomotopy.connectedHyperspace`. -/
theorem connectedHyperspace_def (F : DigitalHomotopy G H f g m) :
    F.connectedHyperspace =
      { pos := F.pos
        toFun := fun A t ↦ (F.atTime t).connectedHyperspaceMap A
        map_zero' := fun A ↦ by rw [F.atTime_zero]
        map_last' := fun A ↦ by rw [F.atTime_last]
        adj_time' := fun A {_ _} ht ↦ by
          rw [connectedHyperspace_adjOrEq_iff_val, connectedHyperspaceMap_val,
            connectedHyperspaceMap_val]
          exact hyperspaceGraph_adjOrEq_image_self A.val fun a _ ↦ by
            simpa only [atTime_apply] using F.adj_time a ht
        adj_space' := fun t {_ _} hA ↦
          (F.atTime t).connectedHyperspaceMap.map_adjOrEq hA } := rfl

@[simp, grind =] theorem connectedHyperspace_apply_val (F : DigitalHomotopy G H f g m)
    (A : G.connectedSubset) (t : Fin (m + 1)) :
    (F.connectedHyperspace A t).val = A.val.image (fun x ↦ F x t) := by
  change ((F.atTime t).connectedHyperspaceMap A).val = A.val.image (fun x ↦ F x t)
  rw [connectedHyperspaceMap_val]
  exact congrArg A.val.image (funext (F.atTime_apply t))

@[simp] theorem connectedHyperspace_atTime (F : DigitalHomotopy G H f g m) (t : Fin (m + 1)) :
    F.connectedHyperspace.atTime t = (F.atTime t).connectedHyperspaceMap :=
  DigitalMap.ext fun A ↦ Subtype.ext (by
    rw [atTime_apply, connectedHyperspace_apply_val, connectedHyperspaceMap_val]
    exact congrArg A.val.image (funext fun x ↦ (F.atTime_apply t x).symm))

@[simp] theorem connectedHyperspace_refl (f : DigitalMap G H) :
    (refl f).connectedHyperspace = refl f.connectedHyperspaceMap :=
  ext fun A t ↦ Subtype.ext (by
    rw [connectedHyperspace_apply_val, refl_apply, connectedHyperspaceMap_val]
    exact congrArg A.val.image (funext fun x ↦ refl_apply f x t))

@[simp] theorem connectedHyperspace_symm (F : DigitalHomotopy G H f g m) :
    F.symm.connectedHyperspace = F.connectedHyperspace.symm :=
  ext fun A t ↦ Subtype.ext (by simp only [connectedHyperspace_apply_val, symm_apply])

/-- Connected-hyperspace functoriality commutes with concatenation of digital homotopies. -/
theorem connectedHyperspace_trans (F₁ : DigitalHomotopy G H f g m₁)
    (F₂ : DigitalHomotopy G H g h m₂) :
    (F₁.trans F₂).connectedHyperspace =
      F₁.connectedHyperspace.trans F₂.connectedHyperspace := by
  refine ext fun A t ↦ Subtype.ext ?_
  by_cases ht : t.val ≤ m₁
  · rw [F₁.connectedHyperspace.trans_apply_le F₂.connectedHyperspace A ht,
      connectedHyperspace_apply_val, connectedHyperspace_apply_val]
    ext x; simp only [NonemptyFinset.mem_image, F₁.trans_apply_le F₂ _ ht]
  · have hge : m₁ ≤ t.val := by omega
    rw [F₁.connectedHyperspace.trans_apply_ge F₂.connectedHyperspace A hge,
      connectedHyperspace_apply_val, connectedHyperspace_apply_val]
    ext x; simp only [NonemptyFinset.mem_image, F₁.trans_apply_ge F₂ _ hge]

/-- If `F : DigitalHomotopy G H f g m` holds `x₀` fixed at `y₀`, then `F.hyperspace` holds `{x₀}`
fixed at `{y₀}`. -/
theorem IsPointed.hyperspace {F : DigitalHomotopy G H f g m} (hp : F.IsPointed x₀ y₀) :
    F.hyperspace.IsPointed ({x₀} : NonemptyFinset V) ({y₀} : NonemptyFinset W) := by
  rw [isPointed_iff] at hp ⊢
  intro t
  rw [hyperspace_apply, NonemptyFinset.image_singleton, hp t]

/-- If `F : DigitalHomotopy G H f g m` holds `x₀` fixed at `y₀`, then `F.connectedHyperspace`
holds the singleton connected subset `{x₀}` fixed at `{y₀}`. -/
theorem IsPointed.connectedHyperspace {F : DigitalHomotopy G H f g m} (hp : F.IsPointed x₀ y₀) :
    F.connectedHyperspace.IsPointed ⟨{x₀}, singleton_mem_connectedSubset G x₀⟩
      ⟨{y₀}, singleton_mem_connectedSubset H y₀⟩ := by
  rw [isPointed_iff] at hp ⊢
  intro t
  apply Subtype.ext
  rw [connectedHyperspace_apply_val, NonemptyFinset.image_singleton, hp t]

/-- If an endomorphism homotopy `F : DigitalHomotopy G G f g m` fixes every vertex of
`A : NonemptyFinset V`, then `F.hyperspace` fixes `A` at every time step. -/
theorem hyperspace_isPointed_of_forall {f' g' : DigitalMap G G}
    {F : DigitalHomotopy G G f' g' m} {A : NonemptyFinset V}
    (hA : ∀ a ∈ A, F.IsPointed a a) : F.hyperspace.IsPointed A A := by
  rw [isPointed_iff]
  intro t
  rw [hyperspace_apply]
  exact image_eq_self_of_forall_eq fun a ha ↦ isPointed_iff.mp (hA a ha) t

/-- If an endomorphism homotopy `F : DigitalHomotopy G G f g m` fixes every vertex of
`A : G.connectedSubset`, then `F.connectedHyperspace` fixes `A` at every time step. -/
theorem connectedHyperspace_isPointed_of_forall {f' g' : DigitalMap G G}
    {F : DigitalHomotopy G G f' g' m} {A : G.connectedSubset}
    (hA : ∀ a ∈ A.val, F.IsPointed a a) : F.connectedHyperspace.IsPointed A A := by
  rw [isPointed_iff]
  intro t
  apply Subtype.ext
  rw [connectedHyperspace_apply_val]
  exact image_eq_self_of_forall_eq fun a ha ↦ isPointed_iff.mp (hA a ha) t

end

end DigitalHomotopy

namespace StrongDigitalHomotopy

section

variable {f g h : DigitalMap G H} {m m₁ m₂ : ℕ} {x₀ : V} {y₀ : W}

private def copyEndpoints (F : StrongDigitalHomotopy G H f g m) {f' g' : DigitalMap G H}
    (hf : f = f') (hg : g = g') : StrongDigitalHomotopy G H f' g' m where
  pos := F.pos
  toFun := F
  map_zero' x := hf ▸ F.apply_zero x
  map_last' x := hg ▸ F.apply_last x
  adj_strong' hx ht := F.adj_strong hx ht

private lemma isPointed_copyEndpoints {F : StrongDigitalHomotopy G H f g m}
    {f' g' : DigitalMap G H} (hf : f = f') (hg : g = g') :
    (F.copyEndpoints hf hg).IsPointed x₀ y₀ ↔ F.IsPointed x₀ y₀ := by
  simp only [isPointed_iff, copyEndpoints, coe_mk]

/-- Induced `StrongDigitalHomotopy` on full digital hyperspaces `G.hyperspaceGraph` and
`H.hyperspaceGraph`. -/
noncomputable def hyperspace (F : StrongDigitalHomotopy G H f g m) :
    StrongDigitalHomotopy G.hyperspaceGraph H.hyperspaceGraph
      f.hyperspaceMap g.hyperspaceMap m where
  pos := F.pos
  toFun A t := (F.atTime t).hyperspaceMap A
  map_zero' A := by rw [F.atTime_zero]
  map_last' A := by rw [F.atTime_last]
  adj_strong' {_ _ _ _} hA ht := by
    simp only [DigitalMap.hyperspaceMap_apply]
    exact hyperspaceGraph_adjOrEq_image hA fun _ _ hab ↦ by
      simpa only [atTime_apply] using F.adj_strong hab ht

/-- Definitional unfolding of `SimpleGraph.StrongDigitalHomotopy.hyperspace`. -/
theorem hyperspace_def (F : StrongDigitalHomotopy G H f g m) :
    F.hyperspace =
      { pos := F.pos
        toFun := fun A t ↦ (F.atTime t).hyperspaceMap A
        map_zero' := fun A ↦ by rw [F.atTime_zero]
        map_last' := fun A ↦ by rw [F.atTime_last]
        adj_strong' := fun {_ _ _ _} hA ht ↦ by
          simp only [DigitalMap.hyperspaceMap_apply]
          exact hyperspaceGraph_adjOrEq_image hA fun _ _ hab ↦ by
            simpa only [atTime_apply] using F.adj_strong hab ht } := rfl

@[simp, grind =] theorem hyperspace_apply (F : StrongDigitalHomotopy G H f g m)
    (A : NonemptyFinset V) (t : Fin (m + 1)) :
    F.hyperspace A t = A.image (fun x ↦ F x t) := by
  change (F.atTime t).hyperspaceMap A = A.image (fun x ↦ F x t)
  rw [DigitalMap.hyperspaceMap_apply]
  exact congrArg A.image (funext (F.atTime_apply t))

@[simp] theorem toDigitalHomotopy_hyperspace (F : StrongDigitalHomotopy G H f g m) :
    F.hyperspace.toDigitalHomotopy = F.toDigitalHomotopy.hyperspace :=
  DigitalHomotopy.ext fun A t ↦ by
    simp only [toDigitalHomotopy_apply, hyperspace_apply, DigitalHomotopy.hyperspace_apply]

@[simp] theorem hyperspace_atTime (F : StrongDigitalHomotopy G H f g m) (t : Fin (m + 1)) :
    F.hyperspace.atTime t = (F.atTime t).hyperspaceMap :=
  DigitalMap.ext fun A ↦ by
    simp only [atTime_apply, hyperspace_apply, DigitalMap.hyperspaceMap_apply]
    exact congrArg A.image (funext fun x ↦ (F.atTime_apply t x).symm)

@[simp] theorem hyperspace_refl (f : DigitalMap G H) :
    (refl f).hyperspace = refl f.hyperspaceMap :=
  ext fun A t ↦ by simp only [hyperspace_apply, refl_apply, DigitalMap.hyperspaceMap_apply]

@[simp] theorem hyperspace_symm (F : StrongDigitalHomotopy G H f g m) :
    F.symm.hyperspace = F.hyperspace.symm :=
  ext fun A t ↦ by simp only [hyperspace_apply, symm_apply]

/-- Strong hyperspace functoriality commutes with concatenation of strong digital homotopies. -/
theorem hyperspace_trans (F₁ : StrongDigitalHomotopy G H f g m₁)
    (F₂ : StrongDigitalHomotopy G H g h m₂) :
    (F₁.trans F₂).hyperspace = F₁.hyperspace.trans F₂.hyperspace := by
  ext A t x
  by_cases ht : t.val ≤ m₁
  · rw [F₁.hyperspace.trans_apply_le F₂.hyperspace A ht, hyperspace_apply, hyperspace_apply]
    simp only [NonemptyFinset.mem_image, F₁.trans_apply_le F₂ _ ht]
  · have hge : m₁ ≤ t.val := by omega
    rw [F₁.hyperspace.trans_apply_ge F₂.hyperspace A hge, hyperspace_apply, hyperspace_apply]
    simp only [NonemptyFinset.mem_image, F₁.trans_apply_ge F₂ _ hge]

/-- Induced `StrongDigitalHomotopy` on connected digital hyperspaces `G.connectedHyperspace` and
`H.connectedHyperspace`. -/
noncomputable def connectedHyperspace (F : StrongDigitalHomotopy G H f g m) :
    StrongDigitalHomotopy G.connectedHyperspace H.connectedHyperspace
      f.connectedHyperspaceMap g.connectedHyperspaceMap m where
  pos := F.pos
  toFun A t := (F.atTime t).connectedHyperspaceMap A
  map_zero' A := by rw [F.atTime_zero]
  map_last' A := by rw [F.atTime_last]
  adj_strong' {_ _ _ _} hA ht := by
    rw [connectedHyperspace_adjOrEq_iff_val] at hA ⊢
    rw [connectedHyperspaceMap_val, connectedHyperspaceMap_val]
    exact hyperspaceGraph_adjOrEq_image hA fun _ _ hab ↦ by
      simpa only [atTime_apply] using F.adj_strong hab ht

/-- Definitional unfolding of `SimpleGraph.StrongDigitalHomotopy.connectedHyperspace`. -/
theorem connectedHyperspace_def (F : StrongDigitalHomotopy G H f g m) :
    F.connectedHyperspace =
      { pos := F.pos
        toFun := fun A t ↦ (F.atTime t).connectedHyperspaceMap A
        map_zero' := fun A ↦ by rw [F.atTime_zero]
        map_last' := fun A ↦ by rw [F.atTime_last]
        adj_strong' := fun {_ _ _ _} hA ht ↦ by
          rw [connectedHyperspace_adjOrEq_iff_val] at hA ⊢
          rw [connectedHyperspaceMap_val, connectedHyperspaceMap_val]
          exact hyperspaceGraph_adjOrEq_image hA fun _ _ hab ↦ by
            simpa only [atTime_apply] using F.adj_strong hab ht } := rfl

@[simp, grind =] theorem connectedHyperspace_apply_val (F : StrongDigitalHomotopy G H f g m)
    (A : G.connectedSubset) (t : Fin (m + 1)) :
    (F.connectedHyperspace A t).val = A.val.image (fun x ↦ F x t) := by
  change ((F.atTime t).connectedHyperspaceMap A).val = A.val.image (fun x ↦ F x t)
  rw [connectedHyperspaceMap_val]
  exact congrArg A.val.image (funext (F.atTime_apply t))

@[simp] theorem toDigitalHomotopy_connectedHyperspace (F : StrongDigitalHomotopy G H f g m) :
    F.connectedHyperspace.toDigitalHomotopy = F.toDigitalHomotopy.connectedHyperspace :=
  DigitalHomotopy.ext fun A t ↦ Subtype.ext (by
    simp only [toDigitalHomotopy_apply, connectedHyperspace_apply_val,
      DigitalHomotopy.connectedHyperspace_apply_val])

@[simp] theorem connectedHyperspace_atTime (F : StrongDigitalHomotopy G H f g m)
    (t : Fin (m + 1)) :
    F.connectedHyperspace.atTime t = (F.atTime t).connectedHyperspaceMap :=
  DigitalMap.ext fun A ↦ Subtype.ext (by
    rw [atTime_apply, connectedHyperspace_apply_val, connectedHyperspaceMap_val]
    exact congrArg A.val.image (funext fun x ↦ (F.atTime_apply t x).symm))

@[simp] theorem connectedHyperspace_refl (f : DigitalMap G H) :
    (refl f).connectedHyperspace = refl f.connectedHyperspaceMap :=
  ext fun A t ↦ Subtype.ext (by
    rw [connectedHyperspace_apply_val, refl_apply, connectedHyperspaceMap_val]
    exact congrArg A.val.image (funext fun x ↦ refl_apply f x t))

@[simp] theorem connectedHyperspace_symm (F : StrongDigitalHomotopy G H f g m) :
    F.symm.connectedHyperspace = F.connectedHyperspace.symm :=
  ext fun A t ↦ Subtype.ext (by simp only [connectedHyperspace_apply_val, symm_apply])

/-- Connected-hyperspace functoriality commutes with concatenation of strong digital homotopies. -/
theorem connectedHyperspace_trans (F₁ : StrongDigitalHomotopy G H f g m₁)
    (F₂ : StrongDigitalHomotopy G H g h m₂) :
    (F₁.trans F₂).connectedHyperspace =
      F₁.connectedHyperspace.trans F₂.connectedHyperspace := by
  refine ext fun A t ↦ Subtype.ext ?_
  by_cases ht : t.val ≤ m₁
  · rw [F₁.connectedHyperspace.trans_apply_le F₂.connectedHyperspace A ht,
      connectedHyperspace_apply_val, connectedHyperspace_apply_val]
    ext x; simp only [NonemptyFinset.mem_image, F₁.trans_apply_le F₂ _ ht]
  · have hge : m₁ ≤ t.val := by omega
    rw [F₁.connectedHyperspace.trans_apply_ge F₂.connectedHyperspace A hge,
      connectedHyperspace_apply_val, connectedHyperspace_apply_val]
    ext x; simp only [NonemptyFinset.mem_image, F₁.trans_apply_ge F₂ _ hge]

/-- If `F : StrongDigitalHomotopy G H f g m` holds `x₀` fixed at `y₀`, then `F.hyperspace` holds
`{x₀}` fixed at `{y₀}`. -/
theorem IsPointed.hyperspace {F : StrongDigitalHomotopy G H f g m} (hp : F.IsPointed x₀ y₀) :
    F.hyperspace.IsPointed ({x₀} : NonemptyFinset V) ({y₀} : NonemptyFinset W) := by
  rw [← isPointed_toDigitalHomotopy, toDigitalHomotopy_hyperspace]
  exact (isPointed_toDigitalHomotopy.mpr hp).hyperspace

/-- If `F : StrongDigitalHomotopy G H f g m` holds `x₀` fixed at `y₀`, then
`F.connectedHyperspace` holds the singleton connected subset `{x₀}` fixed at `{y₀}`. -/
theorem IsPointed.connectedHyperspace {F : StrongDigitalHomotopy G H f g m}
    (hp : F.IsPointed x₀ y₀) :
    F.connectedHyperspace.IsPointed ⟨{x₀}, singleton_mem_connectedSubset G x₀⟩
      ⟨{y₀}, singleton_mem_connectedSubset H y₀⟩ := by
  rw [← isPointed_toDigitalHomotopy, toDigitalHomotopy_connectedHyperspace]
  exact (isPointed_toDigitalHomotopy.mpr hp).connectedHyperspace

/-- If a strong endomorphism homotopy `F : StrongDigitalHomotopy G G f g m` fixes every vertex of
`A : NonemptyFinset V`, then `F.hyperspace` fixes `A` at every time step. -/
theorem hyperspace_isPointed_of_forall {f' g' : DigitalMap G G}
    {F : StrongDigitalHomotopy G G f' g' m} {A : NonemptyFinset V}
    (hA : ∀ a ∈ A, F.IsPointed a a) : F.hyperspace.IsPointed A A := by
  rw [← isPointed_toDigitalHomotopy, toDigitalHomotopy_hyperspace]
  exact DigitalHomotopy.hyperspace_isPointed_of_forall fun a ha ↦
    isPointed_toDigitalHomotopy.mpr (hA a ha)

/-- If a strong endomorphism homotopy `F : StrongDigitalHomotopy G G f g m` fixes every vertex of
`A : G.connectedSubset`, then `F.connectedHyperspace` fixes `A` at every time step. -/
theorem connectedHyperspace_isPointed_of_forall {f' g' : DigitalMap G G}
    {F : StrongDigitalHomotopy G G f' g' m} {A : G.connectedSubset}
    (hA : ∀ a ∈ A.val, F.IsPointed a a) : F.connectedHyperspace.IsPointed A A := by
  rw [← isPointed_toDigitalHomotopy, toDigitalHomotopy_connectedHyperspace]
  exact DigitalHomotopy.connectedHyperspace_isPointed_of_forall fun a ha ↦
    isPointed_toDigitalHomotopy.mpr (hA a ha)

end

end StrongDigitalHomotopy

end InducedHomotopies

/-! ### 2. Homotopy Relation Transfer -/

section HomotopyRelationTransfer

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {x₀ : V} {y₀ : W}
  {f g : DigitalMap G H}

/-- Digitally homotopic maps induce digitally homotopic maps on full digital hyperspaces. -/
theorem DigitalHomotopic.hyperspace (hp : DigitalHomotopic f g) :
    DigitalHomotopic f.hyperspaceMap g.hyperspaceMap := by
  rw [digitalHomotopic_iff] at hp ⊢
  obtain ⟨m, ⟨F⟩⟩ := hp
  exact ⟨m, ⟨F.hyperspace⟩⟩

/-- Digitally homotopic maps induce digitally homotopic maps on connected digital hyperspaces. -/
theorem DigitalHomotopic.connectedHyperspace (hp : DigitalHomotopic f g) :
    DigitalHomotopic f.connectedHyperspaceMap g.connectedHyperspaceMap := by
  rw [digitalHomotopic_iff] at hp ⊢
  obtain ⟨m, ⟨F⟩⟩ := hp
  exact ⟨m, ⟨F.connectedHyperspace⟩⟩

/-- Strongly digitally homotopic maps induce strongly digitally homotopic maps on full digital
hyperspaces. -/
theorem StrongDigitalHomotopic.hyperspace (hp : StrongDigitalHomotopic f g) :
    StrongDigitalHomotopic f.hyperspaceMap g.hyperspaceMap := by
  rw [strongDigitalHomotopic_iff] at hp ⊢
  obtain ⟨m, ⟨F⟩⟩ := hp
  exact ⟨m, ⟨F.hyperspace⟩⟩

/-- Strongly digitally homotopic maps induce strongly digitally homotopic maps on connected
digital hyperspaces. -/
theorem StrongDigitalHomotopic.connectedHyperspace (hp : StrongDigitalHomotopic f g) :
    StrongDigitalHomotopic f.connectedHyperspaceMap g.connectedHyperspaceMap := by
  rw [strongDigitalHomotopic_iff] at hp ⊢
  obtain ⟨m, ⟨F⟩⟩ := hp
  exact ⟨m, ⟨F.connectedHyperspace⟩⟩

/-- Pointed digitally homotopic maps relative to `(x₀, y₀)` induce pointed digitally homotopic
maps on full digital hyperspaces relative to `({x₀}, {y₀})`. -/
theorem PointedDigitalHomotopic.hyperspace (hp : PointedDigitalHomotopic x₀ y₀ f g) :
    PointedDigitalHomotopic ({x₀} : NonemptyFinset V) ({y₀} : NonemptyFinset W)
      f.hyperspaceMap g.hyperspaceMap := by
  rw [pointedDigitalHomotopic_iff] at hp ⊢
  obtain ⟨m, F, hF⟩ := hp
  exact ⟨m, F.hyperspace, hF.hyperspace⟩

/-- Pointed digitally homotopic maps relative to `(x₀, y₀)` induce pointed digitally homotopic
maps on connected digital hyperspaces relative to singleton basepoints `({x₀}, {y₀})`. -/
theorem PointedDigitalHomotopic.connectedHyperspace (hp : PointedDigitalHomotopic x₀ y₀ f g) :
    PointedDigitalHomotopic ⟨{x₀}, singleton_mem_connectedSubset G x₀⟩
      ⟨{y₀}, singleton_mem_connectedSubset H y₀⟩
      f.connectedHyperspaceMap g.connectedHyperspaceMap := by
  rw [pointedDigitalHomotopic_iff] at hp ⊢
  obtain ⟨m, F, hF⟩ := hp
  exact ⟨m, F.connectedHyperspace, hF.connectedHyperspace⟩

/-- Pointed strongly digitally homotopic maps relative to `(x₀, y₀)` induce pointed strongly
digitally homotopic maps on full digital hyperspaces relative to `({x₀}, {y₀})`. -/
theorem PointedStrongDigitalHomotopic.hyperspace
    (hp : PointedStrongDigitalHomotopic x₀ y₀ f g) :
    PointedStrongDigitalHomotopic ({x₀} : NonemptyFinset V) ({y₀} : NonemptyFinset W)
      f.hyperspaceMap g.hyperspaceMap := by
  rw [pointedStrongDigitalHomotopic_iff] at hp ⊢
  obtain ⟨m, F, hF⟩ := hp
  exact ⟨m, F.hyperspace, hF.hyperspace⟩

/-- Pointed strongly digitally homotopic maps relative to `(x₀, y₀)` induce pointed strongly
digitally homotopic maps on connected digital hyperspaces relative to singleton basepoints
`({x₀}, {y₀})`. -/
theorem PointedStrongDigitalHomotopic.connectedHyperspace
    (hp : PointedStrongDigitalHomotopic x₀ y₀ f g) :
    PointedStrongDigitalHomotopic ⟨{x₀}, singleton_mem_connectedSubset G x₀⟩
      ⟨{y₀}, singleton_mem_connectedSubset H y₀⟩
      f.connectedHyperspaceMap g.connectedHyperspaceMap := by
  rw [pointedStrongDigitalHomotopic_iff] at hp ⊢
  obtain ⟨m, F, hF⟩ := hp
  exact ⟨m, F.connectedHyperspace, hF.connectedHyperspace⟩

end HomotopyRelationTransfer

/-! ### 3. Homotopy Equivalence and Contractibility Transfer -/

section HomotopyEquivAndContractibility

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {x₀ : V} {y₀ : W}

/-- On full digital hyperspaces, the map induced by `DigitalMap.const G H c` is the constant
digital map at `{c}`. -/
@[simp] theorem hyperspaceMap_const (G : SimpleGraph V) (H : SimpleGraph W) (c : W) :
    (DigitalMap.const G H c).hyperspaceMap =
      DigitalMap.const G.hyperspaceGraph H.hyperspaceGraph {c} := by
  ext A y
  simp only [DigitalMap.hyperspaceMap_apply, DigitalMap.const_apply,
    NonemptyFinset.mem_image, NonemptyFinset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, rfl⟩; rfl
  · rintro rfl; obtain ⟨a, ha⟩ := A.exists_mem; exact ⟨a, ha, rfl⟩

/-- On connected digital hyperspaces, the map induced by `DigitalMap.const G H c` is the constant
digital map at the singleton connected subset `{c}`. -/
@[simp] theorem connectedHyperspaceMap_const (G : SimpleGraph V) (H : SimpleGraph W) (c : W) :
    (DigitalMap.const G H c).connectedHyperspaceMap =
      DigitalMap.const G.connectedHyperspace H.connectedHyperspace
        ⟨{c}, singleton_mem_connectedSubset H c⟩ := by
  apply DigitalMap.ext; intro A; apply Subtype.ext
  simpa only [DigitalMap.connectedHyperspaceMap_apply, DigitalMap.hyperspaceMap_apply,
    DigitalMap.const_apply] using DFunLike.congr_fun (hyperspaceMap_const G H c) A.val

private lemma hyperspaceMap_singleton_eq {f : DigitalMap G H} (hf : f x₀ = y₀) :
    f.hyperspaceMap {x₀} = {y₀} := by
  rw [DigitalMap.hyperspaceMap_apply, NonemptyFinset.image_singleton, hf]

private lemma connectedHyperspaceMap_singleton_eq {f : DigitalMap G H} (hf : f x₀ = y₀) :
    f.connectedHyperspaceMap ⟨{x₀}, singleton_mem_connectedSubset G x₀⟩ =
      ⟨{y₀}, singleton_mem_connectedSubset H y₀⟩ :=
  Subtype.ext (by rw [connectedHyperspaceMap_val, NonemptyFinset.image_singleton, hf])

/-- Digital homotopy equivalence transfers to full digital hyperspaces. -/
theorem IsDigitalHomotopyEquiv.hyperspace (h : G.IsDigitalHomotopyEquiv H) :
    G.hyperspaceGraph.IsDigitalHomotopyEquiv H.hyperspaceGraph := by
  rw [isDigitalHomotopyEquiv_iff] at h ⊢
  obtain ⟨f, g, hL, hR⟩ := h
  refine ⟨f.hyperspaceMap, g.hyperspaceMap, ?_, ?_⟩
  · simpa only [hyperspaceMap_comp, hyperspaceMap_id] using hL.hyperspace
  · simpa only [hyperspaceMap_comp, hyperspaceMap_id] using hR.hyperspace

/-- Digital homotopy equivalence transfers to connected digital hyperspaces. -/
theorem IsDigitalHomotopyEquiv.connectedHyperspace (h : G.IsDigitalHomotopyEquiv H) :
    G.connectedHyperspace.IsDigitalHomotopyEquiv H.connectedHyperspace := by
  rw [isDigitalHomotopyEquiv_iff] at h ⊢
  obtain ⟨f, g, hL, hR⟩ := h
  refine ⟨f.connectedHyperspaceMap, g.connectedHyperspaceMap, ?_, ?_⟩
  · simpa only [connectedHyperspaceMap_comp, connectedHyperspaceMap_id] using
      hL.connectedHyperspace
  · simpa only [connectedHyperspaceMap_comp, connectedHyperspaceMap_id] using
      hR.connectedHyperspace

/-- Strong digital homotopy equivalence transfers to full digital hyperspaces. -/
theorem IsStrongDigitalHomotopyEquiv.hyperspace (h : G.IsStrongDigitalHomotopyEquiv H) :
    G.hyperspaceGraph.IsStrongDigitalHomotopyEquiv H.hyperspaceGraph := by
  rw [isStrongDigitalHomotopyEquiv_iff] at h ⊢
  obtain ⟨f, g, hL, hR⟩ := h
  refine ⟨f.hyperspaceMap, g.hyperspaceMap, ?_, ?_⟩
  · simpa only [hyperspaceMap_comp, hyperspaceMap_id] using hL.hyperspace
  · simpa only [hyperspaceMap_comp, hyperspaceMap_id] using hR.hyperspace

/-- Strong digital homotopy equivalence transfers to connected digital hyperspaces. -/
theorem IsStrongDigitalHomotopyEquiv.connectedHyperspace (h : G.IsStrongDigitalHomotopyEquiv H) :
    G.connectedHyperspace.IsStrongDigitalHomotopyEquiv H.connectedHyperspace := by
  rw [isStrongDigitalHomotopyEquiv_iff] at h ⊢
  obtain ⟨f, g, hL, hR⟩ := h
  refine ⟨f.connectedHyperspaceMap, g.connectedHyperspaceMap, ?_, ?_⟩
  · simpa only [connectedHyperspaceMap_comp, connectedHyperspaceMap_id] using
      hL.connectedHyperspace
  · simpa only [connectedHyperspaceMap_comp, connectedHyperspaceMap_id] using
      hR.connectedHyperspace

/-- Pointed digital homotopy equivalence at `(x₀, y₀)` transfers to full digital hyperspaces at
`({x₀}, {y₀})`. -/
theorem IsPointedDigitalHomotopyEquiv.hyperspace (h : G.IsPointedDigitalHomotopyEquiv H x₀ y₀) :
    G.hyperspaceGraph.IsPointedDigitalHomotopyEquiv H.hyperspaceGraph {x₀} {y₀} := by
  rw [isPointedDigitalHomotopyEquiv_iff] at h ⊢
  obtain ⟨f, g, hf, hg, hL, hR⟩ := h
  refine ⟨f.hyperspaceMap, g.hyperspaceMap, hyperspaceMap_singleton_eq hf,
    hyperspaceMap_singleton_eq hg, ?_, ?_⟩
  · simpa only [hyperspaceMap_comp, hyperspaceMap_id] using hL.hyperspace
  · simpa only [hyperspaceMap_comp, hyperspaceMap_id] using hR.hyperspace

/-- Pointed digital homotopy equivalence at `(x₀, y₀)` transfers to connected digital hyperspaces
at singleton basepoints `({x₀}, {y₀})`. -/
theorem IsPointedDigitalHomotopyEquiv.connectedHyperspace
    (h : G.IsPointedDigitalHomotopyEquiv H x₀ y₀) :
    G.connectedHyperspace.IsPointedDigitalHomotopyEquiv H.connectedHyperspace
      ⟨{x₀}, singleton_mem_connectedSubset G x₀⟩ ⟨{y₀}, singleton_mem_connectedSubset H y₀⟩ := by
  rw [isPointedDigitalHomotopyEquiv_iff] at h ⊢
  obtain ⟨f, g, hf, hg, hL, hR⟩ := h
  refine ⟨f.connectedHyperspaceMap, g.connectedHyperspaceMap,
    connectedHyperspaceMap_singleton_eq hf, connectedHyperspaceMap_singleton_eq hg, ?_, ?_⟩
  · simpa only [connectedHyperspaceMap_comp, connectedHyperspaceMap_id] using
      hL.connectedHyperspace
  · simpa only [connectedHyperspaceMap_comp, connectedHyperspaceMap_id] using
      hR.connectedHyperspace

/-- Pointed strong digital homotopy equivalence at `(x₀, y₀)` transfers to full digital
hyperspaces at `({x₀}, {y₀})`. -/
theorem IsPointedStrongDigitalHomotopyEquiv.hyperspace
    (h : G.IsPointedStrongDigitalHomotopyEquiv H x₀ y₀) :
    G.hyperspaceGraph.IsPointedStrongDigitalHomotopyEquiv H.hyperspaceGraph {x₀} {y₀} := by
  rw [isPointedStrongDigitalHomotopyEquiv_iff] at h ⊢
  obtain ⟨f, g, hf, hg, hL, hR⟩ := h
  refine ⟨f.hyperspaceMap, g.hyperspaceMap, hyperspaceMap_singleton_eq hf,
    hyperspaceMap_singleton_eq hg, ?_, ?_⟩
  · simpa only [hyperspaceMap_comp, hyperspaceMap_id] using hL.hyperspace
  · simpa only [hyperspaceMap_comp, hyperspaceMap_id] using hR.hyperspace

/-- Pointed strong digital homotopy equivalence at `(x₀, y₀)` transfers to connected digital
hyperspaces at singleton basepoints `({x₀}, {y₀})`. -/
theorem IsPointedStrongDigitalHomotopyEquiv.connectedHyperspace
    (h : G.IsPointedStrongDigitalHomotopyEquiv H x₀ y₀) :
    G.connectedHyperspace.IsPointedStrongDigitalHomotopyEquiv H.connectedHyperspace
      ⟨{x₀}, singleton_mem_connectedSubset G x₀⟩ ⟨{y₀}, singleton_mem_connectedSubset H y₀⟩ := by
  rw [isPointedStrongDigitalHomotopyEquiv_iff] at h ⊢
  obtain ⟨f, g, hf, hg, hL, hR⟩ := h
  refine ⟨f.connectedHyperspaceMap, g.connectedHyperspaceMap,
    connectedHyperspaceMap_singleton_eq hf, connectedHyperspaceMap_singleton_eq hg, ?_, ?_⟩
  · simpa only [connectedHyperspaceMap_comp, connectedHyperspaceMap_id] using
      hL.connectedHyperspace
  · simpa only [connectedHyperspaceMap_comp, connectedHyperspaceMap_id] using
      hR.connectedHyperspace

/-- Digital contractibility of `G` transfers to `G.hyperspaceGraph`. -/
theorem IsDigitalContractible.hyperspace (h : G.IsDigitalContractible) :
    G.hyperspaceGraph.IsDigitalContractible := by
  rw [isDigitalContractible_iff] at h ⊢
  obtain ⟨c, hc⟩ := h
  exact ⟨{c}, by simpa only [hyperspaceMap_id, hyperspaceMap_const] using hc.hyperspace⟩

/-- Digital contractibility of `G` transfers to `G.connectedHyperspace`. -/
theorem IsDigitalContractible.connectedHyperspace (h : G.IsDigitalContractible) :
    G.connectedHyperspace.IsDigitalContractible := by
  rw [isDigitalContractible_iff] at h ⊢
  obtain ⟨c, hc⟩ := h
  refine ⟨⟨{c}, singleton_mem_connectedSubset G c⟩, ?_⟩
  simpa only [connectedHyperspaceMap_id, connectedHyperspaceMap_const] using
    hc.connectedHyperspace

/-- Strong digital contractibility of `G` transfers to `G.hyperspaceGraph`. -/
theorem IsStrongDigitalContractible.hyperspace (h : G.IsStrongDigitalContractible) :
    G.hyperspaceGraph.IsStrongDigitalContractible := by
  rw [isStrongDigitalContractible_iff] at h ⊢
  obtain ⟨c, hc⟩ := h
  exact ⟨{c}, by simpa only [hyperspaceMap_id, hyperspaceMap_const] using hc.hyperspace⟩

/-- Strong digital contractibility of `G` transfers to `G.connectedHyperspace`. -/
theorem IsStrongDigitalContractible.connectedHyperspace (h : G.IsStrongDigitalContractible) :
    G.connectedHyperspace.IsStrongDigitalContractible := by
  rw [isStrongDigitalContractible_iff] at h ⊢
  obtain ⟨c, hc⟩ := h
  refine ⟨⟨{c}, singleton_mem_connectedSubset G c⟩, ?_⟩
  simpa only [connectedHyperspaceMap_id, connectedHyperspaceMap_const] using
    hc.connectedHyperspace

/-- Pointed digital contractibility of `G` at `x₀` transfers to `G.hyperspaceGraph` at `{x₀}`. -/
theorem IsPointedDigitalContractible.hyperspace (h : G.IsPointedDigitalContractible x₀) :
    G.hyperspaceGraph.IsPointedDigitalContractible {x₀} := by
  rw [isPointedDigitalContractible_iff] at h ⊢
  simpa only [hyperspaceMap_id, hyperspaceMap_const] using h.hyperspace

/-- Pointed digital contractibility of `G` at `x₀` transfers to `G.connectedHyperspace` at the
singleton connected subset `{x₀}`. -/
theorem IsPointedDigitalContractible.connectedHyperspace (h : G.IsPointedDigitalContractible x₀) :
    G.connectedHyperspace.IsPointedDigitalContractible
      ⟨{x₀}, singleton_mem_connectedSubset G x₀⟩ := by
  rw [isPointedDigitalContractible_iff] at h ⊢
  simpa only [connectedHyperspaceMap_id, connectedHyperspaceMap_const] using
    h.connectedHyperspace

/-- Pointed strong digital contractibility of `G` at `x₀` transfers to `G.hyperspaceGraph` at
`{x₀}`. -/
theorem IsPointedStrongDigitalContractible.hyperspace
    (h : G.IsPointedStrongDigitalContractible x₀) :
    G.hyperspaceGraph.IsPointedStrongDigitalContractible {x₀} := by
  rw [isPointedStrongDigitalContractible_iff] at h ⊢
  simpa only [hyperspaceMap_id, hyperspaceMap_const] using h.hyperspace

/-- Pointed strong digital contractibility of `G` at `x₀` transfers to `G.connectedHyperspace` at
the singleton connected subset `{x₀}`. -/
theorem IsPointedStrongDigitalContractible.connectedHyperspace
    (h : G.IsPointedStrongDigitalContractible x₀) :
    G.connectedHyperspace.IsPointedStrongDigitalContractible
      ⟨{x₀}, singleton_mem_connectedSubset G x₀⟩ := by
  rw [isPointedStrongDigitalContractible_iff] at h ⊢
  simpa only [connectedHyperspaceMap_id, connectedHyperspaceMap_const] using
    h.connectedHyperspace

end HomotopyEquivAndContractibility

/-! ### 4. Deformation Retraction Transfer -/

section DeformationRetractionTransfer

variable {V : Type*} {G : SimpleGraph V} {Y : Set V} {r : DigitalMap G (G.induce Y)}

/-- Composing `r.hyperspaceRetraction` with the subgraph inclusion `DigitalMap.subtypeVal`
coincides with the induced hyperspace map of `(DigitalMap.subtypeVal G Y).comp r`. -/
@[simp] theorem subtypeVal_comp_hyperspaceRetraction (r : DigitalMap G (G.induce Y)) :
    (DigitalMap.subtypeVal G.hyperspaceGraph
        { A : NonemptyFinset V | A.toSet ⊆ Y }).comp r.hyperspaceRetraction =
      ((DigitalMap.subtypeVal G Y).comp r).hyperspaceMap := by
  ext A x
  simp only [DigitalMap.comp_apply, DigitalMap.subtypeVal_apply,
    DigitalMap.hyperspaceRetraction_apply, DigitalMap.hyperspaceMap_apply,
    NonemptyFinset.image_image]
  rfl

/-- Composing `r.connectedHyperspaceRetraction` with the subgraph inclusion
`DigitalMap.subtypeVal` coincides with the induced connected-hyperspace map of
`(DigitalMap.subtypeVal G Y).comp r`. -/
@[simp] theorem subtypeVal_comp_connectedHyperspaceRetraction (r : DigitalMap G (G.induce Y)) :
    (DigitalMap.subtypeVal G.connectedHyperspace
        { A : G.connectedSubset | A.val.toSet ⊆ Y }).comp r.connectedHyperspaceRetraction =
      ((DigitalMap.subtypeVal G Y).comp r).connectedHyperspaceMap := by
  apply DigitalMap.ext; intro A; apply Subtype.ext
  ext x
  simp only [DigitalMap.comp_apply, DigitalMap.subtypeVal_apply,
    DigitalMap.connectedHyperspaceRetraction_apply, DigitalMap.connectedHyperspaceMap_apply,
    NonemptyFinset.image_image]
  rfl

/-- A digital deformation retraction `r` of `G` onto `Y` induces a digital deformation retraction
`r.hyperspaceRetraction` of `G.hyperspaceGraph` onto `{A : NonemptyFinset V | A.toSet ⊆ Y}`. -/
theorem IsDigitalDeformRetraction.hyperspace (h : G.IsDigitalDeformRetraction Y r) :
    G.hyperspaceGraph.IsDigitalDeformRetraction
      { A : NonemptyFinset V | A.toSet ⊆ Y } r.hyperspaceRetraction := by
  rw [isDigitalDeformRetraction_iff] at h ⊢
  obtain ⟨hr, hhtpy⟩ := h
  refine ⟨hr.hyperspace, ?_⟩
  simpa only [hyperspaceMap_id, subtypeVal_comp_hyperspaceRetraction] using hhtpy.hyperspace

/-- A digital deformation retraction `r` of `G` onto `Y` induces a digital deformation retraction
`r.connectedHyperspaceRetraction` of `G.connectedHyperspace` onto
`{A : G.connectedSubset | A.1.toSet ⊆ Y}`. -/
theorem IsDigitalDeformRetraction.connectedHyperspace (h : G.IsDigitalDeformRetraction Y r) :
    G.connectedHyperspace.IsDigitalDeformRetraction
      { A : G.connectedSubset | A.val.toSet ⊆ Y } r.connectedHyperspaceRetraction := by
  rw [isDigitalDeformRetraction_iff] at h ⊢
  obtain ⟨hr, hhtpy⟩ := h
  refine ⟨hr.connectedHyperspace, ?_⟩
  simpa only [connectedHyperspaceMap_id, subtypeVal_comp_connectedHyperspaceRetraction] using
    hhtpy.connectedHyperspace

/-- A strong-homotopy digital deformation retraction `r` of `G` onto `Y` induces a strong-homotopy
digital deformation retraction `r.hyperspaceRetraction` of `G.hyperspaceGraph` onto
`{A : NonemptyFinset V | A.toSet ⊆ Y}`. -/
theorem IsStrongHtpyDeformRetraction.hyperspace (h : G.IsStrongHtpyDeformRetraction Y r) :
    G.hyperspaceGraph.IsStrongHtpyDeformRetraction
      { A : NonemptyFinset V | A.toSet ⊆ Y } r.hyperspaceRetraction := by
  rw [isStrongHtpyDeformRetraction_iff] at h ⊢
  obtain ⟨hr, hhtpy⟩ := h
  refine ⟨hr.hyperspace, ?_⟩
  simpa only [hyperspaceMap_id, subtypeVal_comp_hyperspaceRetraction] using hhtpy.hyperspace

/-- A strong-homotopy digital deformation retraction `r` of `G` onto `Y` induces a strong-homotopy
digital deformation retraction `r.connectedHyperspaceRetraction` of `G.connectedHyperspace` onto
`{A : G.connectedSubset | A.1.toSet ⊆ Y}`. -/
theorem IsStrongHtpyDeformRetraction.connectedHyperspace
    (h : G.IsStrongHtpyDeformRetraction Y r) :
    G.connectedHyperspace.IsStrongHtpyDeformRetraction
      { A : G.connectedSubset | A.val.toSet ⊆ Y } r.connectedHyperspaceRetraction := by
  rw [isStrongHtpyDeformRetraction_iff] at h ⊢
  obtain ⟨hr, hhtpy⟩ := h
  refine ⟨hr.connectedHyperspace, ?_⟩
  simpa only [connectedHyperspaceMap_id, subtypeVal_comp_connectedHyperspaceRetraction] using
    hhtpy.connectedHyperspace

/-- A fixed digital deformation retraction `r` of `G` onto `Y` induces a fixed digital deformation
retraction `r.hyperspaceRetraction` of `G.hyperspaceGraph` onto
`{A : NonemptyFinset V | A.toSet ⊆ Y}`. -/
theorem IsFixedDeformRetraction.hyperspace (h : G.IsFixedDeformRetraction Y r) :
    G.hyperspaceGraph.IsFixedDeformRetraction
      { A : NonemptyFinset V | A.toSet ⊆ Y } r.hyperspaceRetraction := by
  rw [isFixedDeformRetraction_iff] at h ⊢
  obtain ⟨hr, m, F, hfix⟩ := h
  refine ⟨hr.hyperspace, m,
    F.hyperspace.copyEndpoints (hyperspaceMap_id G)
      (subtypeVal_comp_hyperspaceRetraction r).symm, fun A hA ↦ ?_⟩
  rw [DigitalHomotopy.isPointed_copyEndpoints]
  exact DigitalHomotopy.hyperspace_isPointed_of_forall fun a ha ↦
    hfix a (hA (NonemptyFinset.mem_toSet.mpr ha))

/-- A fixed digital deformation retraction `r` of `G` onto `Y` induces a fixed digital deformation
retraction `r.connectedHyperspaceRetraction` of `G.connectedHyperspace` onto
`{A : G.connectedSubset | A.1.toSet ⊆ Y}`. -/
theorem IsFixedDeformRetraction.connectedHyperspace (h : G.IsFixedDeformRetraction Y r) :
    G.connectedHyperspace.IsFixedDeformRetraction
      { A : G.connectedSubset | A.val.toSet ⊆ Y } r.connectedHyperspaceRetraction := by
  rw [isFixedDeformRetraction_iff] at h ⊢
  obtain ⟨hr, m, F, hfix⟩ := h
  refine ⟨hr.connectedHyperspace, m,
    F.connectedHyperspace.copyEndpoints (connectedHyperspaceMap_id G)
      (subtypeVal_comp_connectedHyperspaceRetraction r).symm, fun A hA ↦ ?_⟩
  rw [DigitalHomotopy.isPointed_copyEndpoints]
  exact DigitalHomotopy.connectedHyperspace_isPointed_of_forall fun a ha ↦
    hfix a (hA (NonemptyFinset.mem_toSet.mpr ha))

/-- A strong fixed digital deformation retraction `r` of `G` onto `Y` induces a strong fixed
digital deformation retraction `r.hyperspaceRetraction` of `G.hyperspaceGraph` onto
`{A : NonemptyFinset V | A.toSet ⊆ Y}`. -/
theorem IsStrongFixedDeformRetraction.hyperspace (h : G.IsStrongFixedDeformRetraction Y r) :
    G.hyperspaceGraph.IsStrongFixedDeformRetraction
      { A : NonemptyFinset V | A.toSet ⊆ Y } r.hyperspaceRetraction := by
  rw [isStrongFixedDeformRetraction_iff] at h ⊢
  obtain ⟨hr, m, F, hfix⟩ := h
  refine ⟨hr.hyperspace, m,
    F.hyperspace.copyEndpoints (hyperspaceMap_id G)
      (subtypeVal_comp_hyperspaceRetraction r).symm, fun A hA ↦ ?_⟩
  rw [StrongDigitalHomotopy.isPointed_copyEndpoints]
  exact StrongDigitalHomotopy.hyperspace_isPointed_of_forall fun a ha ↦
    hfix a (hA (NonemptyFinset.mem_toSet.mpr ha))

/-- A strong fixed digital deformation retraction `r` of `G` onto `Y` induces a strong fixed
digital deformation retraction `r.connectedHyperspaceRetraction` of `G.connectedHyperspace` onto
`{A : G.connectedSubset | A.1.toSet ⊆ Y}`. -/
theorem IsStrongFixedDeformRetraction.connectedHyperspace
    (h : G.IsStrongFixedDeformRetraction Y r) :
    G.connectedHyperspace.IsStrongFixedDeformRetraction
      { A : G.connectedSubset | A.val.toSet ⊆ Y } r.connectedHyperspaceRetraction := by
  rw [isStrongFixedDeformRetraction_iff] at h ⊢
  obtain ⟨hr, m, F, hfix⟩ := h
  refine ⟨hr.connectedHyperspace, m,
    F.connectedHyperspace.copyEndpoints (connectedHyperspaceMap_id G)
      (subtypeVal_comp_connectedHyperspaceRetraction r).symm, fun A hA ↦ ?_⟩
  rw [StrongDigitalHomotopy.isPointed_copyEndpoints]
  exact StrongDigitalHomotopy.connectedHyperspace_isPointed_of_forall fun a ha ↦
    hfix a (hA (NonemptyFinset.mem_toSet.mpr ha))

end DeformationRetractionTransfer

/-! ### 5. Concrete Witness -/

section Witnesses

/-- Concrete witness on `pathGraph 3`: `(pathGraph 3).hyperspaceGraph` and
`(pathGraph 3).connectedHyperspace` are pointed strongly digitally contractible at `{0}`, and both
admit strong fixed digital deformation retractions onto subsets contained in
`{x : Fin 3 | x.1 ≤ 1}`. -/
theorem pathGraph_three_hyperspace_contractible_witness :
    (pathGraph 3).hyperspaceGraph.IsPointedStrongDigitalContractible
        ({0} : NonemptyFinset (Fin 3)) ∧
      (pathGraph 3).connectedHyperspace.IsPointedStrongDigitalContractible
        ⟨{0}, singleton_mem_connectedSubset (pathGraph 3) 0⟩ ∧
      (∃ R : DigitalMap (pathGraph 3).hyperspaceGraph
          ((pathGraph 3).hyperspaceGraph.induce
            { A : NonemptyFinset (Fin 3) | A.toSet ⊆ {x : Fin 3 | x.val ≤ 1} }),
        (pathGraph 3).hyperspaceGraph.IsStrongFixedDeformRetraction
          { A : NonemptyFinset (Fin 3) | A.toSet ⊆ {x : Fin 3 | x.val ≤ 1} } R) ∧
      ∃ R' : DigitalMap (pathGraph 3).connectedHyperspace
          ((pathGraph 3).connectedHyperspace.induce
            { A : (pathGraph 3).connectedSubset | A.val.toSet ⊆ {x : Fin 3 | x.val ≤ 1} }),
        (pathGraph 3).connectedHyperspace.IsStrongFixedDeformRetraction
          { A : (pathGraph 3).connectedSubset | A.val.toSet ⊆ {x : Fin 3 | x.val ≤ 1} } R' := by
  obtain ⟨hcon, r, _, _, hstrong⟩ := pathGraph_three_contractible_witness
  exact ⟨hcon.hyperspace, hcon.connectedHyperspace,
    ⟨r.hyperspaceRetraction, hstrong.hyperspace⟩,
    ⟨r.connectedHyperspaceRetraction, hstrong.connectedHyperspace⟩⟩

end Witnesses

end SimpleGraph
