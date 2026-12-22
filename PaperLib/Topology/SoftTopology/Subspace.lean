module

public import PaperLib.Topology.TopologicalSpace.SimpleExtension.Basic
public import PaperLib.Topology.SoftTopology.Defs

/-!
# Soft Subspaces and Relative Soft Topologies

Relative soft topologies (`SoftSubtopology Y`) on an arbitrary soft subset `Y : SoftSet Z E` and
subspace restriction (`SoftTopology.subspace`) of an ambient soft topology `τ : SoftTopology Z E`.
`SoftSubtopology Y` forms a `CompleteLattice` order-anti-isomorphic to
`TopologicalSpace {p : SoftPoint Z E // p ∈ Y}` (`SoftSubtopology.orderIsoTopologicalSpaceDual`),
and `SoftTopology Z E ≃o SoftSubtopology (⊤ : SoftSet Z E)` (`SoftTopology.orderIsoTopSubtopology`).

## Main declarations

- `SoftSubtopology`, `SoftSubtopology.instCompleteLattice`, `SoftSubtopology.ext_iff_isOpen`,
  `SoftSubtopology.isOpen_sup`, `SoftSubtopology.isOpen_iSup`: relative soft topologies on `Y`.
- `SoftSubtopology.generateFrom`, `SoftSubtopology.isOpen_generateFrom_of_mem`,
  `SoftSubtopology.generateFrom_le_iff`, `SoftSubtopology.simpleExtension`,
  `SoftSubtopology.isOpen_simpleExtension_iff`, `SoftSubtopology.simpleExtension_le_iff`,
  `SoftSubtopology.simpleExtension_lt_of_not_isOpen`: generated subtopologies and extensions.
- `SoftSubtopology.toTopologicalSpace`, `SoftSubtopology.ofTopologicalSpace`,
  `SoftSubtopology.orderIsoTopologicalSpaceDual`, `SoftSubtopology.toTopologicalSpace_generateFrom`,
  `SoftSubtopology.toTopologicalSpace_simpleExtension`: crisp topology correspondence.
- `SoftSubtopology.IsClosed`, `SoftSubtopology.interior`, `SoftSubtopology.closure`,
  `SoftSubtopology.IsDense`, `SoftSubtopology.isDense_iff_inter_nonempty`,
  `SoftSubtopology.isDense_iff_dense_toPointSet`, `SoftSubtopology.subspace`,
  `SoftSubtopology.toSoftTopology`: closed sets, interior, closure, density, restriction.
- `SoftTopology.subspace`, `SoftTopology.subspace_mono`, `SoftTopology.toTopologicalSpace_subspace`,
  `SoftTopology.subspace_simpleExtension`, `SoftTopology.subspace_subspace`,
  `SoftTopology.isClosed_subspace_iff`, `SoftTopology.closure_subspace`,
  `SoftTopology.orderIsoTopSubtopology`: ambient subspace restriction and compatibility API.

## References

* Samer Al Ghour, Zanyar A. Ameen, *Soft Maximal Topologies*, arXiv:2208.07691 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Set Topology

universe u v

/-! ### Soft subtopologies on a fixed soft subset -/

/-- A **soft subtopology** (relative soft topology) on a soft subset `Y : SoftSet Z E` is a
collection `openSets` of soft subsets of `Y` containing `⊥` and `Y` and closed under finite meets
(`⊓`) and arbitrary suprema (`sSup`). -/
@[ext]
structure SoftSubtopology {Z : Type u} {E : Type v} (Y : SoftSet Z E) where
  /-- Collection of relatively soft open sets in `Y`. -/
  openSets : Set (SoftSet Z E)
  /-- Every relatively soft open set is contained in the ambient soft subset `Y`. -/
  subset_ambient' : ∀ {U}, U ∈ openSets → U ≤ Y
  /-- The null soft set `⊥` is relatively soft open. -/
  isOpen_bot' : ⊥ ∈ openSets
  /-- The ambient soft subset `Y` is relatively soft open. -/
  isOpen_ambient' : Y ∈ openSets
  /-- Relatively soft open sets are closed under finite meets. -/
  isOpen_inter' : ∀ {U V}, U ∈ openSets → V ∈ openSets → U ⊓ V ∈ openSets
  /-- Relatively soft open sets are closed under arbitrary suprema. -/
  isOpen_sSup' : ∀ {S : Set (SoftSet Z E)}, (∀ U ∈ S, U ∈ openSets) → sSup S ∈ openSets

namespace SoftSubtopology

section BasicOpen

variable {Z : Type u} {E : Type v} {Y : SoftSet Z E}

/-- Predicate picking out the relatively soft open sets in `Y`. -/
def IsOpen (σ : SoftSubtopology Y) (U : SoftSet Z E) : Prop := U ∈ σ.openSets

/-- Every relatively soft open set is contained in the ambient soft subset `Y`. -/
theorem subset_ambient (σ : SoftSubtopology Y) {U : SoftSet Z E} (hU : σ.IsOpen U) : U ≤ Y :=
  σ.subset_ambient' hU

/-- The null soft set `⊥` is relatively soft open. -/
theorem isOpen_bot (σ : SoftSubtopology Y) : σ.IsOpen ⊥ :=
  σ.isOpen_bot'

/-- The ambient soft subset `Y` is relatively soft open. -/
theorem isOpen_ambient (σ : SoftSubtopology Y) : σ.IsOpen Y :=
  σ.isOpen_ambient'

/-- Relatively soft open sets are closed under finite meets. -/
theorem isOpen_inter (σ : SoftSubtopology Y) {U V : SoftSet Z E}
    (hU : σ.IsOpen U) (hV : σ.IsOpen V) : σ.IsOpen (U ⊓ V) :=
  σ.isOpen_inter' hU hV

/-- Relatively soft open sets are closed under arbitrary suprema. -/
theorem isOpen_sSup (σ : SoftSubtopology Y) {S : Set (SoftSet Z E)}
    (hS : ∀ U ∈ S, σ.IsOpen U) : σ.IsOpen (sSup S) :=
  σ.isOpen_sSup' hS

/-- Two soft subtopologies on `Y` are equal if and only if they have the same open soft sets. -/
theorem ext_iff_isOpen {σ₁ σ₂ : SoftSubtopology Y} :
    σ₁ = σ₂ ↔ ∀ U, σ₁.IsOpen U ↔ σ₂.IsOpen U :=
  ⟨fun h _ ↦ h ▸ Iff.rfl, fun h ↦ SoftSubtopology.ext (Set.ext h)⟩

/-- Relatively soft open sets are closed under binary joins. -/
theorem isOpen_sup (σ : SoftSubtopology Y) {U V : SoftSet Z E}
    (hU : σ.IsOpen U) (hV : σ.IsOpen V) : σ.IsOpen (U ⊔ V) := by
  rw [← sSup_pair]; exact σ.isOpen_sSup (by rintro W (rfl | rfl) <;> assumption)

/-- Relatively soft open sets are closed under arbitrary indexed suprema. -/
theorem isOpen_iSup (σ : SoftSubtopology Y) {ι : Sort*} {f : ι → SoftSet Z E}
    (hf : ∀ i, σ.IsOpen (f i)) : σ.IsOpen (⨆ i, f i) :=
  σ.isOpen_sSup (Set.forall_mem_range.mpr hf)

end BasicOpen

section Lattice

variable {Z : Type u} {E : Type v} {Y : SoftSet Z E}

/-- Complete lattice structure on `SoftSubtopology Y`, ordered by inclusion of open soft sets
(`σ₁ ≤ σ₂ ↔ ∀ U, σ₁.IsOpen U → σ₂.IsOpen U`). -/
instance instCompleteLattice : CompleteLattice (SoftSubtopology Y) where
  le σ₁ σ₂ := ∀ U, σ₁.IsOpen U → σ₂.IsOpen U
  le_refl _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ U hU := h₂₃ U (h₁₂ U hU)
  le_antisymm _ _ h₁₂ h₂₁ := ext_iff_isOpen.mpr fun U ↦ ⟨h₁₂ U, h₂₁ U⟩
  top :=
    { openSets := {U | U ≤ Y}, subset_ambient' := fun h ↦ h
      isOpen_bot' := Set.mem_ofPred.mpr bot_le
      isOpen_ambient' := Set.mem_ofPred.mpr le_rfl
      isOpen_inter' := fun hU _ ↦ Set.mem_ofPred.mpr (inf_le_left.trans hU)
      isOpen_sSup' := fun hS ↦ Set.mem_ofPred.mpr (sSup_le hS) }
  le_top σ _ hU := σ.subset_ambient hU
  bot :=
    { openSets := {U | U = ⊥ ∨ U = Y}
      subset_ambient' := by rintro U (rfl | rfl); exacts [bot_le, le_rfl]
      isOpen_bot' := Or.inl rfl, isOpen_ambient' := Or.inr rfl
      isOpen_inter' := by rintro U V (rfl | rfl) (rfl | rfl) <;> simp
      isOpen_sSup' := fun {S} hS ↦ (Classical.em (Y ∈ S)).elim
        (fun hY ↦ Or.inr (le_antisymm
          (sSup_le fun U hU ↦ (hS U hU).elim (fun h ↦ h ▸ bot_le) (fun h ↦ h.le)) (le_sSup hY)))
        (fun hnot ↦ Or.inl (sSup_eq_bot.mpr fun U hU ↦
          (hS U hU).resolve_right fun h ↦ hnot (h ▸ hU))) }
  bot_le σ _ := by rintro (rfl | rfl); exacts [σ.isOpen_bot, σ.isOpen_ambient]
  inf σ₁ σ₂ :=
    { openSets := {U | σ₁.IsOpen U ∧ σ₂.IsOpen U}
      subset_ambient' := fun h ↦ σ₁.subset_ambient h.1
      isOpen_bot' := ⟨σ₁.isOpen_bot, σ₂.isOpen_bot⟩
      isOpen_ambient' := ⟨σ₁.isOpen_ambient, σ₂.isOpen_ambient⟩
      isOpen_inter' := fun hU hV ↦ ⟨σ₁.isOpen_inter hU.1 hV.1, σ₂.isOpen_inter hU.2 hV.2⟩
      isOpen_sSup' := fun hS ↦
        ⟨σ₁.isOpen_sSup fun U hU ↦ (hS U hU).1, σ₂.isOpen_sSup fun U hU ↦ (hS U hU).2⟩ }
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ U hU := ⟨h₁ U hU, h₂ U hU⟩
  sInf S :=
    { openSets := {U | U ≤ Y ∧ ∀ σ ∈ S, σ.IsOpen U}, subset_ambient' := fun h ↦ h.1
      isOpen_bot' := ⟨bot_le, fun σ _ ↦ σ.isOpen_bot⟩
      isOpen_ambient' := ⟨le_rfl, fun σ _ ↦ σ.isOpen_ambient⟩
      isOpen_inter' := fun hU hV ↦
        ⟨inf_le_left.trans hU.1, fun σ hσ ↦ σ.isOpen_inter (hU.2 σ hσ) (hV.2 σ hσ)⟩
      isOpen_sSup' := fun hT ↦ ⟨sSup_le fun U hU ↦ (hT U hU).1,
        fun σ hσ ↦ σ.isOpen_sSup fun U hU ↦ (hT U hU).2 σ hσ⟩ }
  isGLB_sInf _ :=
    ⟨fun _ hσ _ hU ↦ hU.2 _ hσ, fun τ hτ U hU ↦ ⟨τ.subset_ambient hU, fun _ hσ ↦ hτ hσ U hU⟩⟩
  sup σ₁ σ₂ :=
    { openSets := {U | ∀ τ : SoftSubtopology Y,
        (∀ V, σ₁.IsOpen V → τ.IsOpen V) → (∀ V, σ₂.IsOpen V → τ.IsOpen V) → τ.IsOpen U}
      subset_ambient' := fun h ↦ h ⟨{U | U ≤ Y}, id, Set.mem_ofPred.mpr bot_le,
        Set.mem_ofPred.mpr le_rfl, fun hU _ ↦ Set.mem_ofPred.mpr (inf_le_left.trans hU),
        fun hS ↦ Set.mem_ofPred.mpr (sSup_le hS)⟩
        (fun _ ↦ σ₁.subset_ambient) (fun _ ↦ σ₂.subset_ambient)
      isOpen_bot' := fun τ _ _ ↦ τ.isOpen_bot, isOpen_ambient' := fun τ _ _ ↦ τ.isOpen_ambient
      isOpen_inter' := fun hU hV τ h₁ h₂ ↦ τ.isOpen_inter (hU τ h₁ h₂) (hV τ h₁ h₂)
      isOpen_sSup' := fun hT τ h₁ h₂ ↦ τ.isOpen_sSup fun U hU ↦ hT U hU τ h₁ h₂ }
  le_sup_left _ _ _ hU _ h₁ _ := h₁ _ hU
  le_sup_right _ _ _ hV _ _ h₂ := h₂ _ hV
  sup_le _ _ τ h₁ h₂ U hU := hU τ h₁ h₂
  sSup S :=
    { openSets := {U | ∀ τ : SoftSubtopology Y,
        (∀ σ ∈ S, ∀ V, σ.IsOpen V → τ.IsOpen V) → τ.IsOpen U}
      subset_ambient' := fun h ↦ h ⟨{U | U ≤ Y}, id, Set.mem_ofPred.mpr bot_le,
        Set.mem_ofPred.mpr le_rfl, fun hU _ ↦ Set.mem_ofPred.mpr (inf_le_left.trans hU),
        fun hS ↦ Set.mem_ofPred.mpr (sSup_le hS)⟩
        fun σ _ _ ↦ σ.subset_ambient
      isOpen_bot' := fun τ _ ↦ τ.isOpen_bot, isOpen_ambient' := fun τ _ ↦ τ.isOpen_ambient
      isOpen_inter' := fun hU hV τ h ↦ τ.isOpen_inter (hU τ h) (hV τ h)
      isOpen_sSup' := fun hT τ h ↦ τ.isOpen_sSup fun U hU ↦ hT U hU τ h }
  isLUB_sSup _ := ⟨fun _ hσ _ hU _ h ↦ h _ hσ _ hU, fun _ h _ hU ↦ hU _ fun _ hσ ↦ h hσ⟩

instance instInhabited : Inhabited (SoftSubtopology Y) := ⟨⊥⟩

protected theorem le_iff {σ₁ σ₂ : SoftSubtopology Y} :
    σ₁ ≤ σ₂ ↔ ∀ U, σ₁.IsOpen U → σ₂.IsOpen U := Iff.rfl

/-- Monotonicity of openness along coarsening/refinement `σ₁ ≤ σ₂`. -/
theorem IsOpen.mono {σ₁ σ₂ : SoftSubtopology Y} {U : SoftSet Z E}
    (hU : σ₁.IsOpen U) (h : σ₁ ≤ σ₂) : σ₂.IsOpen U := SoftSubtopology.le_iff.mp h U hU

@[simp] theorem bot_isOpen_iff {U : SoftSet Z E} :
    (⊥ : SoftSubtopology Y).IsOpen U ↔ U = ⊥ ∨ U = Y := Iff.rfl

@[simp] theorem top_isOpen_iff {U : SoftSet Z E} :
    (⊤ : SoftSubtopology Y).IsOpen U ↔ U ≤ Y := Iff.rfl

@[simp] theorem sInf_isOpen_iff {S : Set (SoftSubtopology Y)} {U : SoftSet Z E} :
    (sInf S).IsOpen U ↔ U ≤ Y ∧ ∀ σ ∈ S, σ.IsOpen U := Iff.rfl

@[simp] theorem inf_isOpen_iff {σ₁ σ₂ : SoftSubtopology Y} {U : SoftSet Z E} :
    (σ₁ ⊓ σ₂).IsOpen U ↔ σ₁.IsOpen U ∧ σ₂.IsOpen U := Iff.rfl

@[simp] theorem iInf_isOpen_iff {ι : Sort*} {f : ι → SoftSubtopology Y} {U : SoftSet Z E} :
    (⨅ i, f i).IsOpen U ↔ U ≤ Y ∧ ∀ i, (f i).IsOpen U := by
  rw [iInf, sInf_isOpen_iff, Set.forall_mem_range]

/-- `SoftSubtopology Y` is nontrivial whenever `Y` contains at least two distinct soft points. -/
instance instNontrivial [Nontrivial {p : SoftPoint Z E // p ∈ Y}] :
    Nontrivial (SoftSubtopology Y) := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne {p : SoftPoint Z E // p ∈ Y}
  refine ⟨⊥, ⊤, fun h ↦ ?_⟩
  have hopen : (⊥ : SoftSubtopology Y).IsOpen (SoftSet.singlePoint p.val.point p.val.param) := by
    rw [h]; exact top_isOpen_iff.mpr (SoftSet.singlePoint_le_iff.mpr p.property)
  rcases bot_isOpen_iff.mp hopen with hbot | htop
  · exact SoftSet.singlePoint_ne_bot p.val.point p.val.param hbot
  · exact hpq (Subtype.ext (SoftSet.mem_singlePoint_iff.mp (htop.symm ▸ q.property))).symm

/-- Smallest soft subtopology on `Y` containing `{U ⊓ Y | U ∈ C}` for `C : Set (SoftSet Z E)`. -/
def generateFrom (Y : SoftSet Z E) (C : Set (SoftSet Z E)) : SoftSubtopology Y :=
  sInf {σ | ∀ U ∈ C, σ.IsOpen (U ⊓ Y)}

theorem generateFrom_def (Y : SoftSet Z E) (C : Set (SoftSet Z E)) :
    generateFrom Y C = sInf {σ | ∀ U ∈ C, σ.IsOpen (U ⊓ Y)} := rfl

theorem isOpen_generateFrom_inter_of_mem {C : Set (SoftSet Z E)} {U : SoftSet Z E} (hU : U ∈ C) :
    (generateFrom Y C).IsOpen (U ⊓ Y) := sInf_isOpen_iff.mpr ⟨inf_le_right, fun _ hσ ↦ hσ U hU⟩

/-- Every `U ∈ C` with `U ≤ Y` is open in `generateFrom Y C`. -/
theorem isOpen_generateFrom_of_mem {C : Set (SoftSet Z E)} {U : SoftSet Z E}
    (hU : U ∈ C) (hUY : U ≤ Y) : (generateFrom Y C).IsOpen U := by
  simpa [inf_eq_left.mpr hUY] using isOpen_generateFrom_inter_of_mem (Y := Y) hU

theorem generateFrom_le_iff {C : Set (SoftSet Z E)} {σ : SoftSubtopology Y} :
    generateFrom Y C ≤ σ ↔ ∀ U ∈ C, σ.IsOpen (U ⊓ Y) :=
  ⟨fun h _ hU ↦ (isOpen_generateFrom_inter_of_mem hU).mono h, fun h ↦ sInf_le h⟩

@[mono, gcongr] theorem generateFrom_mono {C₁ C₂ : Set (SoftSet Z E)} (h : C₁ ⊆ C₂) :
    generateFrom Y C₁ ≤ generateFrom Y C₂ :=
  generateFrom_le_iff.mpr fun _ hU ↦ isOpen_generateFrom_inter_of_mem (h hU)

@[simp] theorem generateFrom_isOpen (σ : SoftSubtopology Y) :
    generateFrom Y {U | σ.IsOpen U} = σ := by
  refine le_antisymm (generateFrom_le_iff.mpr fun U hU ↦ ?_)
    (SoftSubtopology.le_iff.mpr fun _ hU ↦ isOpen_generateFrom_of_mem hU (σ.subset_ambient hU))
  rw [inf_eq_left.mpr (σ.subset_ambient hU)]; exact hU

/-- The supremum `sSup S` equals the soft subtopology generated by the union of open sets. -/
theorem sSup_eq_generateFrom (S : Set (SoftSubtopology Y)) :
    sSup S = generateFrom Y (⋃ σ ∈ S, {U | σ.IsOpen U}) := by
  refine le_antisymm (sSup_le fun σ hσ ↦ SoftSubtopology.le_iff.mpr fun U hU ↦
      isOpen_generateFrom_of_mem (Set.mem_biUnion hσ hU) (σ.subset_ambient hU))
    (generateFrom_le_iff.mpr fun _ hU ↦ ?_)
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hU
  rcases hU with ⟨σ, hσ, hUσ⟩; rw [inf_eq_left.mpr (σ.subset_ambient hUσ)]
  exact hUσ.mono (le_sSup hσ)

/-- The join `σ₁ ⊔ σ₂` is generated by pairwise meets of open sets of `σ₁` and `σ₂`. -/
theorem join_eq_generateFrom_inter (σ₁ σ₂ : SoftSubtopology Y) :
    σ₁ ⊔ σ₂ = generateFrom Y {U ⊓ V | (U) (V) (_ : σ₁.IsOpen U) (_ : σ₂.IsOpen V)} := by
  refine le_antisymm (sup_le
      (SoftSubtopology.le_iff.mpr fun U hU ↦ isOpen_generateFrom_of_mem
        ⟨U, Y, hU, σ₂.isOpen_ambient, inf_eq_left.mpr (σ₁.subset_ambient hU)⟩
        (σ₁.subset_ambient hU))
      (SoftSubtopology.le_iff.mpr fun V hV ↦ isOpen_generateFrom_of_mem
        ⟨Y, V, σ₁.isOpen_ambient, hV, inf_eq_right.mpr (σ₂.subset_ambient hV)⟩
        (σ₂.subset_ambient hV)))
    (generateFrom_le_iff.mpr ?_)
  rintro _ ⟨U, V, hU, hV, rfl⟩
  rw [inf_eq_left.mpr (inf_le_left.trans (σ₁.subset_ambient hU))]
  exact (σ₁ ⊔ σ₂).isOpen_inter (hU.mono le_sup_left) (hV.mono le_sup_right)
end Lattice

section SimpleExtension
variable {Z : Type u} {E : Type v} {Y : SoftSet Z E}

/-- The **simple extension** `σ.simpleExtension B` of a soft subtopology `σ` on `Y` by a soft
set `B : SoftSet Z E`, generated by `σ` together with `B ⊓ Y`. -/
def simpleExtension (σ : SoftSubtopology Y) (B : SoftSet Z E) : SoftSubtopology Y :=
  generateFrom Y (insert (B ⊓ Y) {U | σ.IsOpen U})

theorem simpleExtension_def (σ : SoftSubtopology Y) (B : SoftSet Z E) :
    σ.simpleExtension B = generateFrom Y (insert (B ⊓ Y) {U | σ.IsOpen U}) := rfl

/-- Every `σ`-open soft set is open in `σ.simpleExtension B`. -/
theorem le_simpleExtension (σ : SoftSubtopology Y) (B : SoftSet Z E) : σ ≤ σ.simpleExtension B :=
  SoftSubtopology.le_iff.mpr fun _ hU ↦
    isOpen_generateFrom_of_mem (Set.mem_insert_of_mem _ hU) (σ.subset_ambient hU)

@[simp] theorem isOpen_simpleExtension_self (σ : SoftSubtopology Y) (B : SoftSet Z E) :
    (σ.simpleExtension B).IsOpen (B ⊓ Y) :=
  isOpen_generateFrom_of_mem (Set.mem_insert _ _) inf_le_right

/-- When `B ≤ Y`, `B` itself is open in `σ.simpleExtension B`. -/
theorem isOpen_simpleExtension_of_le (σ : SoftSubtopology Y) {B : SoftSet Z E} (hBY : B ≤ Y) :
    (σ.simpleExtension B).IsOpen B := by
  simpa [inf_eq_left.mpr hBY] using σ.isOpen_simpleExtension_self B

theorem simpleExtension_le_iff (σ : SoftSubtopology Y) (B : SoftSet Z E)
    {σ' : SoftSubtopology Y} : σ.simpleExtension B ≤ σ' ↔ σ ≤ σ' ∧ σ'.IsOpen (B ⊓ Y) := by
  rw [simpleExtension_def, generateFrom_le_iff, Set.forall_mem_insert, inf_assoc, inf_idem]
  refine ⟨fun ⟨hB, hσ⟩ ↦ ⟨fun U hU ↦ ?_, hB⟩, fun ⟨hσ, hB⟩ ↦ ⟨hB, fun U hU ↦ ?_⟩⟩
  · simpa [inf_eq_left.mpr (σ.subset_ambient hU)] using hσ U hU
  · rw [inf_eq_left.mpr (σ.subset_ambient hU)]; exact hσ U hU

private def simpleExtensionWitness (σ : SoftSubtopology Y) (B : SoftSet Z E) :
    SoftSubtopology Y where
  openSets := {W | ∃ U V, σ.IsOpen U ∧ σ.IsOpen V ∧ W = U ⊔ (V ⊓ (B ⊓ Y))}
  subset_ambient' := by
    rintro _ ⟨U, -, hU, -, rfl⟩
    exact sup_le (σ.subset_ambient hU) (inf_le_right.trans inf_le_right)
  isOpen_bot' := ⟨⊥, ⊥, σ.isOpen_bot, σ.isOpen_bot, by simp⟩
  isOpen_ambient' := ⟨Y, ⊥, σ.isOpen_ambient, σ.isOpen_bot, by simp⟩
  isOpen_inter' := by
    rintro _ _ ⟨U₁, V₁, hU₁, hV₁, rfl⟩ ⟨U₂, V₂, hU₂, hV₂, rfl⟩
    refine ⟨U₁ ⊓ U₂, (U₁ ⊓ V₂) ⊔ (V₁ ⊓ U₂) ⊔ (V₁ ⊓ V₂), σ.isOpen_inter hU₁ hU₂,
      σ.isOpen_sup (σ.isOpen_sup (σ.isOpen_inter hU₁ hV₂) (σ.isOpen_inter hV₁ hU₂))
        (σ.isOpen_inter hV₁ hV₂), SoftSet.ext_iff_apply.mpr fun e ↦ ?_⟩
    ext z; simp only [SoftSet.inf_apply, SoftSet.sup_apply, Set.mem_inter_iff, Set.mem_union]; tauto
  isOpen_sSup' := by
    rintro S hS; classical
    choose U V hUV using fun W : S ↦ hS W.val W.property
    refine ⟨⨆ W : S, U W, ⨆ W : S, V W,
      σ.isOpen_iSup fun W ↦ (hUV W).1, σ.isOpen_iSup fun W ↦ (hUV W).2.1, ?_⟩
    rw [sSup_eq_iSup', iSup_congr fun W ↦ (hUV W).2.2, iSup_sup_eq, iSup_inf_eq]

/-- Characterization of open sets in `σ.simpleExtension B`: `W` is open in `σ.simpleExtension B`
if and only if `W = U ⊔ (V ⊓ (B ⊓ Y))` for some `σ`-open `U, V`. -/
theorem isOpen_simpleExtension_iff (σ : SoftSubtopology Y) (B W : SoftSet Z E) :
    (σ.simpleExtension B).IsOpen W ↔
      ∃ U V, σ.IsOpen U ∧ σ.IsOpen V ∧ W = U ⊔ (V ⊓ (B ⊓ Y)) := by
  have heq : σ.simpleExtension B = simpleExtensionWitness σ B := by
    refine le_antisymm ((simpleExtension_le_iff _ _).mpr ⟨SoftSubtopology.le_iff.mpr fun U hU ↦
        ⟨U, ⊥, hU, σ.isOpen_bot, by simp⟩, ⟨⊥, Y, σ.isOpen_bot, σ.isOpen_ambient, by simp⟩⟩)
      (SoftSubtopology.le_iff.mpr fun _ ⟨U, V, hU, hV, hEq⟩ ↦ hEq ▸
        (σ.simpleExtension B).isOpen_sup (hU.mono (σ.le_simpleExtension B))
          ((σ.simpleExtension B).isOpen_inter (hV.mono (σ.le_simpleExtension B))
            (σ.isOpen_simpleExtension_self B)))
  rw [heq]; exact Iff.rfl

@[simp] theorem simpleExtension_inf_ambient (σ : SoftSubtopology Y) (B : SoftSet Z E) :
    σ.simpleExtension (B ⊓ Y) = σ.simpleExtension B := by
  rw [simpleExtension_def, inf_assoc, inf_idem, simpleExtension_def]

@[simp] theorem simpleExtension_eq_self_iff {σ : SoftSubtopology Y} {B : SoftSet Z E} :
    σ.simpleExtension B = σ ↔ σ.IsOpen (B ⊓ Y) :=
  ⟨fun h ↦ h ▸ σ.isOpen_simpleExtension_self B,
    fun h ↦ le_antisymm ((simpleExtension_le_iff σ B).mpr ⟨le_rfl, h⟩) (σ.le_simpleExtension B)⟩

/-- When `B ≤ Y` and `B` is not `σ`-open, `σ.simpleExtension B` is strictly finer than `σ`. -/
theorem simpleExtension_lt_of_not_isOpen {σ : SoftSubtopology Y} {B : SoftSet Z E}
    (hBY : B ≤ Y) (hB : ¬ σ.IsOpen B) : σ < σ.simpleExtension B :=
  lt_of_le_of_ne (σ.le_simpleExtension B) fun h ↦ hB (h ▸ σ.isOpen_simpleExtension_of_le hBY)

@[simp] theorem simpleExtension_bot (σ : SoftSubtopology Y) : σ.simpleExtension ⊥ = σ := by
  simp [σ.isOpen_bot]

@[simp] theorem simpleExtension_ambient (σ : SoftSubtopology Y) : σ.simpleExtension Y = σ := by
  simp [σ.isOpen_ambient]

@[simp] theorem simpleExtension_idem (σ : SoftSubtopology Y) (B : SoftSet Z E) :
    (σ.simpleExtension B).simpleExtension B = σ.simpleExtension B := by
  simp [isOpen_simpleExtension_self]

@[mono, gcongr] theorem simpleExtension_mono_left {σ₁ σ₂ : SoftSubtopology Y}
    {B : SoftSet Z E} (h : σ₁ ≤ σ₂) : σ₁.simpleExtension B ≤ σ₂.simpleExtension B :=
  (simpleExtension_le_iff _ _).mpr
    ⟨h.trans (σ₂.le_simpleExtension B), σ₂.isOpen_simpleExtension_self B⟩
end SimpleExtension

section TopologicalSpaceIso
variable {Z : Type u} {E : Type v} {Y : SoftSet Z E}

private lemma inf_ofPointSet_image_val (Y : SoftSet Z E) (S : Set {p : SoftPoint Z E // p ∈ Y}) :
    Y ⊓ SoftSet.ofPointSet (Subtype.val '' S) = SoftSet.ofPointSet (Subtype.val '' S) :=
  inf_eq_right.mpr (SoftSet.le_iff_mem.mpr fun _ hp ↦ by
    rcases SoftSet.mem_ofPointSet_iff.mp hp with ⟨q, -, rfl⟩; exact q.property)

private lemma ofPointSet_image_preimage_val (Y U : SoftSet Z E) :
    SoftSet.ofPointSet (Subtype.val '' (Subtype.val ⁻¹' U.toPointSet :
      Set {p : SoftPoint Z E // p ∈ Y})) = U ⊓ Y := by
  refine SoftSet.ext_iff_mem.mpr fun p ↦ ?_
  simp only [SoftSet.mem_ofPointSet_iff, SoftSet.mem_inf, Set.mem_image, Set.mem_preimage,
    SoftSet.mem_toPointSet_iff, Subtype.exists]
  exact ⟨fun ⟨_, hqY, hqU, hqp⟩ ↦ hqp ▸ ⟨hqU, hqY⟩, fun ⟨hpU, hpY⟩ ↦ ⟨p, hpY, hpU, rfl⟩⟩

private lemma preimage_val_inf_ambient (Y A : SoftSet Z E) :
    (Subtype.val : {p : SoftPoint Z E // p ∈ Y} → SoftPoint Z E) ⁻¹' (A ⊓ Y).toPointSet =
      Subtype.val ⁻¹' A.toPointSet := by
  ext p; simp only [Set.mem_preimage, SoftSet.mem_toPointSet_iff, SoftSet.mem_inf,
    and_iff_left p.property]

/-- View a soft subtopology `σ : SoftSubtopology Y` as an ordinary `TopologicalSpace` on the
subtype `{p : SoftPoint Z E // p ∈ Y}`. -/
@[instance_reducible]
def toTopologicalSpace (σ : SoftSubtopology Y) : TopologicalSpace {p : SoftPoint Z E // p ∈ Y} where
  IsOpen S := σ.IsOpen (Y ⊓ SoftSet.ofPointSet (Subtype.val '' S))
  isOpen_univ := by
    rw [show Y ⊓ SoftSet.ofPointSet (Subtype.val '' (Set.univ : Set {p : SoftPoint Z E // p ∈ Y})) =
      Y from inf_eq_left.mpr (SoftSet.le_iff_mem.mpr fun p hp ↦
        SoftSet.mem_ofPointSet_iff.mpr ⟨⟨p, hp⟩, trivial, rfl⟩)]
    exact σ.isOpen_ambient
  isOpen_inter _ _ hS hT := by
    rw [Set.image_inter Subtype.val_injective, SoftSet.ofPointSet_inter, inf_inf_distrib_left]
    exact σ.isOpen_inter hS hT
  isOpen_sUnion 𝒮 h𝒮 := by
    have hEq : Y ⊓ SoftSet.ofPointSet (Subtype.val '' ⋃₀ 𝒮) =
        ⨆ S : 𝒮, Y ⊓ SoftSet.ofPointSet (Subtype.val '' S.val) := SoftSet.ext_iff_mem.mpr fun p ↦ by
      simp only [SoftSet.mem_inf, SoftSet.mem_ofPointSet_iff, SoftSet.mem_iSup,
        Set.mem_image, Set.mem_sUnion, Subtype.exists]
      exact ⟨fun ⟨hpY, q, hqY, ⟨S, hS, hqS⟩, hqp⟩ ↦ ⟨S, hS, hpY, q, hqY, hqS, hqp⟩,
        fun ⟨S, hS, hpY, q, hqY, hqS, hqp⟩ ↦ ⟨hpY, q, hqY, ⟨S, hS, hqS⟩, hqp⟩⟩
    rw [hEq]; exact σ.isOpen_iSup fun S ↦ h𝒮 S.val S.property

/-- View an ordinary `TopologicalSpace` on `{p : SoftPoint Z E // p ∈ Y}` as a
`SoftSubtopology Y`. -/
def ofTopologicalSpace (t : TopologicalSpace {p : SoftPoint Z E // p ∈ Y}) :
    SoftSubtopology Y where
  openSets := {U | U ≤ Y ∧ IsOpen[t] (Subtype.val ⁻¹' U.toPointSet)}
  subset_ambient' h := h.1
  isOpen_bot' := ⟨bot_le, by simp [@isOpen_empty _ t]⟩
  isOpen_ambient' := ⟨le_rfl, by
    rw [show (Subtype.val : {p : SoftPoint Z E // p ∈ Y} → SoftPoint Z E) ⁻¹' Y.toPointSet =
      Set.univ from Set.eq_univ_iff_forall.mpr fun p ↦ p.property]; exact @isOpen_univ _ t⟩
  isOpen_inter' hU hV := ⟨inf_le_left.trans hU.1, by
    simpa [Set.preimage_inter] using @IsOpen.inter _ t _ _ hU.2 hV.2⟩
  isOpen_sSup' hS := ⟨sSup_le fun U hU ↦ (hS U hU).1, by
    let := t; rw [SoftSet.toPointSet_sSup, Set.preimage_iUnion]
    exact isOpen_iUnion fun U ↦ by
      rw [Set.preimage_iUnion]; exact isOpen_iUnion fun hU ↦ (hS U hU).2⟩

theorem isOpen_toTopologicalSpace_iff (σ : SoftSubtopology Y)
    {S : Set {p : SoftPoint Z E // p ∈ Y}} :
    IsOpen[σ.toTopologicalSpace] S ↔ σ.IsOpen (SoftSet.ofPointSet (Subtype.val '' S)) := by
  change σ.IsOpen (Y ⊓ SoftSet.ofPointSet (Subtype.val '' S)) ↔ _
  rw [inf_ofPointSet_image_val]

theorem isOpen_toTopologicalSpace_preimage_iff (σ : SoftSubtopology Y) {U : SoftSet Z E} :
    IsOpen[σ.toTopologicalSpace] (Subtype.val ⁻¹' U.toPointSet) ↔ σ.IsOpen (U ⊓ Y) := by
  rw [isOpen_toTopologicalSpace_iff, ofPointSet_image_preimage_val]

@[simp, grind =] theorem isOpen_ofTopologicalSpace_iff
    (t : TopologicalSpace {p : SoftPoint Z E // p ∈ Y}) {U : SoftSet Z E} :
    (ofTopologicalSpace t).IsOpen U ↔ U ≤ Y ∧ IsOpen[t] (Subtype.val ⁻¹' U.toPointSet) := Iff.rfl

@[simp] theorem ofTopologicalSpace_toTopologicalSpace (σ : SoftSubtopology Y) :
    ofTopologicalSpace σ.toTopologicalSpace = σ := by
  refine ext_iff_isOpen.mpr fun U ↦ ?_
  rw [isOpen_ofTopologicalSpace_iff, isOpen_toTopologicalSpace_preimage_iff]
  exact ⟨fun ⟨hUY, h⟩ ↦ inf_eq_left.mpr hUY ▸ h,
    fun h ↦ ⟨σ.subset_ambient h, (inf_eq_left.mpr (σ.subset_ambient h)).symm ▸ h⟩⟩

@[simp] theorem toTopologicalSpace_ofTopologicalSpace
    (t : TopologicalSpace {p : SoftPoint Z E // p ∈ Y}) :
    (ofTopologicalSpace t).toTopologicalSpace = t := by
  ext S; rw [isOpen_toTopologicalSpace_iff, isOpen_ofTopologicalSpace_iff,
    SoftSet.toPointSet_ofPointSet, Subtype.coe_injective.preimage_image]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(inf_ofPointSet_image_val Y S) ▸ inf_le_left, h⟩⟩

/-- Order isomorphism between `SoftSubtopology Y` and
`(TopologicalSpace {p : SoftPoint Z E // p ∈ Y})ᵒᵈ` (reversing inclusion order on open sets). -/
def orderIsoTopologicalSpaceDual :
    SoftSubtopology Y ≃o (TopologicalSpace {p : SoftPoint Z E // p ∈ Y})ᵒᵈ where
  toFun σ := OrderDual.toDual σ.toTopologicalSpace
  invFun t := ofTopologicalSpace (OrderDual.ofDual t)
  left_inv := ofTopologicalSpace_toTopologicalSpace
  right_inv := toTopologicalSpace_ofTopologicalSpace
  map_rel_iff' {σ₁ σ₂} := by
    change σ₂.toTopologicalSpace ≤ σ₁.toTopologicalSpace ↔ σ₁ ≤ σ₂
    rw [SoftSubtopology.le_iff]
    refine ⟨fun h U hU ↦ ?_, fun h S hS ↦ ?_⟩
    · have hU₁ : IsOpen[σ₁.toTopologicalSpace] (Subtype.val ⁻¹' U.toPointSet) := by
        rw [isOpen_toTopologicalSpace_preimage_iff, inf_eq_left.mpr (σ₁.subset_ambient hU)]
        exact hU
      have hU₂ := h _ hU₁
      rwa [isOpen_toTopologicalSpace_preimage_iff, inf_eq_left.mpr (σ₁.subset_ambient hU)] at hU₂
    · exact (isOpen_toTopologicalSpace_iff σ₂).mpr (h _ ((isOpen_toTopologicalSpace_iff σ₁).mp hS))

@[simp, grind =] theorem orderIsoTopologicalSpaceDual_apply (σ : SoftSubtopology Y) :
    orderIsoTopologicalSpaceDual σ = OrderDual.toDual σ.toTopologicalSpace := rfl

@[simp, grind =] theorem orderIsoTopologicalSpaceDual_symm_apply
    (t : (TopologicalSpace {p : SoftPoint Z E // p ∈ Y})ᵒᵈ) :
    (orderIsoTopologicalSpaceDual :
      SoftSubtopology Y ≃o (TopologicalSpace {p : SoftPoint Z E // p ∈ Y})ᵒᵈ).symm t =
        ofTopologicalSpace (OrderDual.ofDual t) := rfl

@[simp] theorem toTopologicalSpace_bot : (⊥ : SoftSubtopology Y).toTopologicalSpace = ⊤ :=
  congrArg OrderDual.ofDual (orderIsoTopologicalSpaceDual (Y := Y)).map_bot

@[simp] theorem toTopologicalSpace_top : (⊤ : SoftSubtopology Y).toTopologicalSpace = ⊥ :=
  congrArg OrderDual.ofDual (orderIsoTopologicalSpaceDual (Y := Y)).map_top

/-- `toTopologicalSpace` sends `generateFrom Y C` to the crisp topology generated by the
preimages `Subtype.val ⁻¹' U.toPointSet` for `U ∈ C`. -/
theorem toTopologicalSpace_generateFrom (Y : SoftSet Z E) (C : Set (SoftSet Z E)) :
    (generateFrom Y C).toTopologicalSpace =
      TopologicalSpace.generateFrom
        ((fun U : SoftSet Z E ↦
          (Subtype.val : {p : SoftPoint Z E // p ∈ Y} → SoftPoint Z E) ⁻¹' U.toPointSet) ''
            C) := by
  refine le_antisymm (TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_) ?_
  · rintro _ ⟨U, hU, rfl⟩
    exact (isOpen_toTopologicalSpace_preimage_iff _).mpr (isOpen_generateFrom_inter_of_mem hU)
  · have hle : generateFrom Y C ≤ ofTopologicalSpace (TopologicalSpace.generateFrom
        ((fun U : SoftSet Z E ↦
          (Subtype.val : {p : SoftPoint Z E // p ∈ Y} → SoftPoint Z E) ⁻¹' U.toPointSet) ''
            C)) := by
      refine generateFrom_le_iff.mpr fun U hU ↦ ?_
      rw [isOpen_ofTopologicalSpace_iff, preimage_val_inf_ambient]
      exact ⟨inf_le_right, TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, hU, rfl⟩⟩
    have h' : (ofTopologicalSpace (TopologicalSpace.generateFrom _)).toTopologicalSpace ≤
        (generateFrom Y C).toTopologicalSpace := orderIsoTopologicalSpaceDual.monotone hle
    simpa using h'

/-- The crisp topology on `{p : SoftPoint Z E // p ∈ Y}` associated with `σ.simpleExtension B`
is the crisp simple extension of `σ.toTopologicalSpace` by `Subtype.val ⁻¹' B.toPointSet`. -/
theorem toTopologicalSpace_simpleExtension (σ : SoftSubtopology Y) (B : SoftSet Z E) :
    (σ.simpleExtension B).toTopologicalSpace =
      PaperLib.TopologicalSpace.simpleExtension
        σ.toTopologicalSpace (Subtype.val ⁻¹' B.toPointSet) := by
  rw [simpleExtension_def, toTopologicalSpace_generateFrom, Set.image_insert_eq,
    preimage_val_inf_ambient, PaperLib.TopologicalSpace.simpleExtension_def]
  congr 2; ext S
  refine ⟨?_, fun hS ↦ ⟨SoftSet.ofPointSet (Subtype.val '' S),
      (isOpen_toTopologicalSpace_iff σ).mp hS,
      by dsimp only; rw [SoftSet.toPointSet_ofPointSet, Subtype.coe_injective.preimage_image]⟩⟩
  rintro ⟨U, hU, rfl⟩
  exact (isOpen_toTopologicalSpace_preimage_iff σ).mpr
    (by rw [inf_eq_left.mpr (σ.subset_ambient hU)]; exact hU)
end TopologicalSpaceIso

section ClosedInteriorClosure
variable {Z : Type u} {E : Type v} {Y : SoftSet Z E}

/-- A soft set `F` is **relatively soft closed** in `σ : SoftSubtopology Y` if `F ≤ Y` and its
relative complement `Y \ F` is `σ`-open. -/
def IsClosed (σ : SoftSubtopology Y) (F : SoftSet Z E) : Prop := F ≤ Y ∧ σ.IsOpen (Y \ F)

theorem isClosed_def (σ : SoftSubtopology Y) (F : SoftSet Z E) :
    σ.IsClosed F = (F ≤ Y ∧ σ.IsOpen (Y \ F)) := rfl

theorem isClosed_iff (σ : SoftSubtopology Y) {F : SoftSet Z E} :
    σ.IsClosed F ↔ F ≤ Y ∧ σ.IsOpen (Y \ F) := Iff.rfl

theorem isClosed_sdiff_iff (σ : SoftSubtopology Y) {U : SoftSet Z E} (hUY : U ≤ Y) :
    σ.IsClosed (Y \ U) ↔ σ.IsOpen U := by
  rw [isClosed_iff, sdiff_sdiff_eq_self hUY]; exact and_iff_right sdiff_le

theorem isOpen_sdiff_iff (σ : SoftSubtopology Y) {F : SoftSet Z E} (hFY : F ≤ Y) :
    σ.IsOpen (Y \ F) ↔ σ.IsClosed F := ⟨fun h ↦ ⟨hFY, h⟩, fun h ↦ h.2⟩

@[simp] theorem isClosed_bot (σ : SoftSubtopology Y) : σ.IsClosed ⊥ :=
  ⟨bot_le, by simpa using σ.isOpen_ambient⟩

@[simp] theorem isClosed_ambient (σ : SoftSubtopology Y) : σ.IsClosed Y :=
  ⟨le_rfl, by simpa using σ.isOpen_bot⟩

/-- Relatively soft closed sets are closed under binary joins. -/
theorem isClosed_sup (σ : SoftSubtopology Y) {F₁ F₂ : SoftSet Z E}
    (h₁ : σ.IsClosed F₁) (h₂ : σ.IsClosed F₂) : σ.IsClosed (F₁ ⊔ F₂) := by
  refine ⟨sup_le h₁.1 h₂.1, ?_⟩
  have heq : Y \ (F₁ ⊔ F₂) = (Y \ F₁) ⊓ (Y \ F₂) := SoftSet.ext_iff_mem.mpr fun p ↦ by
    simp only [SoftSet.mem_sdiff, SoftSet.mem_sup, SoftSet.mem_inf]; tauto
  rw [heq]; exact σ.isOpen_inter h₁.2 h₂.2

/-- Relatively soft closed sets are closed under binary meets. -/
theorem isClosed_inf (σ : SoftSubtopology Y) {F₁ F₂ : SoftSet Z E}
    (h₁ : σ.IsClosed F₁) (h₂ : σ.IsClosed F₂) : σ.IsClosed (F₁ ⊓ F₂) := by
  refine ⟨inf_le_left.trans h₁.1, ?_⟩
  have heq : Y \ (F₁ ⊓ F₂) = (Y \ F₁) ⊔ (Y \ F₂) := SoftSet.ext_iff_mem.mpr fun p ↦ by
    simp only [SoftSet.mem_sdiff, SoftSet.mem_inf, SoftSet.mem_sup]; tauto
  rw [heq]; exact σ.isOpen_sup h₁.2 h₂.2

/-- Relatively soft closed sets are closed under nonempty arbitrary infima. -/
theorem isClosed_sInf (σ : SoftSubtopology Y) {S : Set (SoftSet Z E)}
    (hSne : S.Nonempty) (hS : ∀ F ∈ S, σ.IsClosed F) : σ.IsClosed (sInf S) := by
  obtain ⟨F₀, hF₀⟩ := hSne
  refine ⟨(sInf_le hF₀).trans (hS F₀ hF₀).1, ?_⟩
  have heq : Y \ sInf S = ⨆ F : S, (Y \ F.val) := SoftSet.ext_iff_mem.mpr fun p ↦ by
    simp only [SoftSet.mem_sdiff, SoftSet.mem_sInf, SoftSet.mem_iSup, Subtype.exists]
    push Not; exact ⟨fun ⟨h, F, hF, h2⟩ ↦ ⟨F, hF, h, h2⟩, fun ⟨F, hF, h, h2⟩ ↦ ⟨h, F, hF, h2⟩⟩
  rw [heq]; exact σ.isOpen_iSup fun F ↦ (hS F.val F.property).2

theorem isClosed_toTopologicalSpace_iff (σ : SoftSubtopology Y)
    {S : Set {p : SoftPoint Z E // p ∈ Y}} :
    IsClosed[σ.toTopologicalSpace] S ↔ σ.IsClosed (SoftSet.ofPointSet (Subtype.val '' S)) := by
  rw [← @_root_.isOpen_compl_iff _ _ σ.toTopologicalSpace, isOpen_toTopologicalSpace_iff]
  have hle : SoftSet.ofPointSet (Subtype.val '' S) ≤ Y :=
    (inf_ofPointSet_image_val Y S) ▸ inf_le_left
  have heq : SoftSet.ofPointSet (Subtype.val '' Sᶜ) =
      Y \ SoftSet.ofPointSet (Subtype.val '' S) := by
    refine SoftSet.ext_iff_mem.mpr fun p ↦ ?_
    simp only [SoftSet.mem_ofPointSet_iff, SoftSet.mem_sdiff, Set.mem_image, Set.mem_compl_iff,
      Subtype.exists]
    exact ⟨fun ⟨q, hqY, hqS, hqp⟩ ↦ ⟨hqp ▸ hqY, fun ⟨r, hrY, hrS, hrq⟩ ↦
        hqS ((Subtype.ext (hrq.trans hqp.symm) :
          (⟨r, hrY⟩ : {p : SoftPoint Z E // p ∈ Y}) = ⟨q, hqY⟩) ▸ hrS)⟩,
      fun ⟨hpY, hnot⟩ ↦ ⟨p, hpY, fun hpS ↦ hnot ⟨p, hpY, hpS, rfl⟩, rfl⟩⟩
  rw [heq, isOpen_sdiff_iff σ hle]

@[simp] theorem isClosed_ofTopologicalSpace_iff
    (t : TopologicalSpace {p : SoftPoint Z E // p ∈ Y}) {F : SoftSet Z E} :
    (ofTopologicalSpace t).IsClosed F ↔ F ≤ Y ∧ IsClosed[t] (Subtype.val ⁻¹' F.toPointSet) := by
  rw [isClosed_iff, isOpen_ofTopologicalSpace_iff, ← @_root_.isOpen_compl_iff _ _ t]
  have hpre : (Subtype.val ⁻¹' (Y \ F).toPointSet : Set {p : SoftPoint Z E // p ∈ Y}) =
      (Subtype.val ⁻¹' F.toPointSet)ᶜ := by
    ext p; simp only [Set.mem_preimage, SoftSet.mem_toPointSet_iff, SoftSet.mem_sdiff,
      Set.mem_compl_iff, p.property, true_and]
  exact and_congr Iff.rfl ⟨fun h ↦ hpre ▸ h.2, fun h ↦ ⟨sdiff_le, hpre ▸ h⟩⟩

theorem isClosed_toTopologicalSpace_preimage_iff (σ : SoftSubtopology Y) {F : SoftSet Z E}
    (hFY : F ≤ Y) :
    IsClosed[σ.toTopologicalSpace] (Subtype.val ⁻¹' F.toPointSet) ↔ σ.IsClosed F := by
  rw [isClosed_toTopologicalSpace_iff, ofPointSet_image_preimage_val, inf_eq_left.mpr hFY]

/-- The relative soft interior `σ.interior A` of `A : SoftSet Z E` in `σ : SoftSubtopology Y`. -/
def interior (σ : SoftSubtopology Y) (A : SoftSet Z E) : SoftSet Z E :=
  sSup {U | σ.IsOpen U ∧ U ≤ A ⊓ Y}

/-- The relative soft closure `σ.closure A` of `A : SoftSet Z E` in `σ : SoftSubtopology Y`. -/
def closure (σ : SoftSubtopology Y) (A : SoftSet Z E) : SoftSet Z E :=
  sInf {F | σ.IsClosed F ∧ A ⊓ Y ≤ F}

theorem interior_def (σ : SoftSubtopology Y) (A : SoftSet Z E) :
    σ.interior A = sSup {U | σ.IsOpen U ∧ U ≤ A ⊓ Y} := rfl

theorem closure_def (σ : SoftSubtopology Y) (A : SoftSet Z E) :
    σ.closure A = sInf {F | σ.IsClosed F ∧ A ⊓ Y ≤ F} := rfl

theorem interior_le_inf (σ : SoftSubtopology Y) (A : SoftSet Z E) : σ.interior A ≤ A ⊓ Y :=
  sSup_le fun _ h ↦ h.2

theorem interior_le (σ : SoftSubtopology Y) (A : SoftSet Z E) : σ.interior A ≤ A :=
  (σ.interior_le_inf A).trans inf_le_left

theorem interior_le_ambient (σ : SoftSubtopology Y) (A : SoftSet Z E) : σ.interior A ≤ Y :=
  (σ.interior_le_inf A).trans inf_le_right

theorem inf_le_closure (σ : SoftSubtopology Y) (A : SoftSet Z E) : A ⊓ Y ≤ σ.closure A :=
  le_sInf fun _ h ↦ h.2

theorem le_closure (σ : SoftSubtopology Y) {A : SoftSet Z E} (hAY : A ≤ Y) : A ≤ σ.closure A := by
  simpa [inf_eq_left.mpr hAY] using σ.inf_le_closure A

theorem closure_le_ambient (σ : SoftSubtopology Y) (A : SoftSet Z E) : σ.closure A ≤ Y :=
  sInf_le ⟨σ.isClosed_ambient, inf_le_right⟩

@[simp] theorem isOpen_interior (σ : SoftSubtopology Y) (A : SoftSet Z E) :
    σ.IsOpen (σ.interior A) := σ.isOpen_sSup fun _ h ↦ h.1

@[simp] theorem isClosed_closure (σ : SoftSubtopology Y) (A : SoftSet Z E) :
    σ.IsClosed (σ.closure A) :=
  σ.isClosed_sInf ⟨Y, σ.isClosed_ambient, inf_le_right⟩ fun _ h ↦ h.1

/-- Maximality of relative soft interior: any `σ`-open `U ≤ A` satisfies `U ≤ σ.interior A`. -/
theorem interior_maximal {σ : SoftSubtopology Y} {U A : SoftSet Z E}
    (hUA : U ≤ A) (hU : σ.IsOpen U) : U ≤ σ.interior A :=
  le_sSup ⟨hU, le_inf hUA (σ.subset_ambient hU)⟩

/-- Minimality of relative soft closure: any `σ`-closed `F ≥ A ⊓ Y` satisfies `σ.closure A ≤ F`. -/
theorem closure_minimal {σ : SoftSubtopology Y} {A F : SoftSet Z E}
    (hAF : A ⊓ Y ≤ F) (hF : σ.IsClosed F) : σ.closure A ≤ F := sInf_le ⟨hF, hAF⟩

theorem interior_eq_iff_isOpen {σ : SoftSubtopology Y} {U : SoftSet Z E} :
    σ.interior U = U ↔ σ.IsOpen U :=
  ⟨fun h ↦ h ▸ σ.isOpen_interior U,
    fun h ↦ le_antisymm (σ.interior_le U) (interior_maximal le_rfl h)⟩

theorem closure_eq_iff_isClosed {σ : SoftSubtopology Y} {F : SoftSet Z E} :
    σ.closure F = F ↔ σ.IsClosed F :=
  ⟨fun h ↦ h ▸ σ.isClosed_closure F,
    fun h ↦ le_antisymm (closure_minimal inf_le_left h) (σ.le_closure h.1)⟩

@[mono, gcongr] theorem interior_mono {σ : SoftSubtopology Y} {A B : SoftSet Z E} (h : A ≤ B) :
    σ.interior A ≤ σ.interior B :=
  interior_maximal ((σ.interior_le A).trans h) (σ.isOpen_interior A)

@[mono, gcongr] theorem closure_mono {σ : SoftSubtopology Y} {A B : SoftSet Z E} (h : A ≤ B) :
    σ.closure A ≤ σ.closure B :=
  closure_minimal ((inf_le_inf_right Y h).trans (σ.inf_le_closure B)) (σ.isClosed_closure B)

@[simp] theorem interior_bot (σ : SoftSubtopology Y) : σ.interior ⊥ = ⊥ :=
  interior_eq_iff_isOpen.mpr σ.isOpen_bot

@[simp] theorem interior_ambient (σ : SoftSubtopology Y) : σ.interior Y = Y :=
  interior_eq_iff_isOpen.mpr σ.isOpen_ambient

@[simp] theorem closure_bot (σ : SoftSubtopology Y) : σ.closure ⊥ = ⊥ :=
  closure_eq_iff_isClosed.mpr σ.isClosed_bot

@[simp] theorem closure_ambient (σ : SoftSubtopology Y) : σ.closure Y = Y :=
  closure_eq_iff_isClosed.mpr σ.isClosed_ambient

/-- Duality between relative soft interior and closure under relative complementation in `Y`. -/
theorem interior_sdiff_ambient (σ : SoftSubtopology Y) (A : SoftSet Z E) :
    σ.interior (Y \ A) = Y \ σ.closure A := by
  refine le_antisymm ?_ (interior_maximal (SoftSet.le_iff_mem.mpr fun p ⟨hpY, hpc⟩ ↦
      SoftSet.mem_sdiff.mpr ⟨hpY, fun hpA ↦
        hpc (SoftSet.le_iff_mem.mp (σ.inf_le_closure A) p ⟨hpA, hpY⟩)⟩)
      (σ.isClosed_closure A).2)
  have hcl := closure_minimal (SoftSet.le_iff_mem.mpr fun p ⟨hpA, hpY⟩ ↦
    SoftSet.mem_sdiff.mpr ⟨hpY, fun hpint ↦
      (SoftSet.mem_sdiff.mp (SoftSet.le_iff_mem.mp (σ.interior_le (Y \ A)) p hpint)).2 hpA⟩)
    ((isClosed_sdiff_iff σ (σ.interior_le_ambient (Y \ A))).mpr (σ.isOpen_interior (Y \ A)))
  exact SoftSet.le_iff_mem.mpr fun p hp ↦ SoftSet.mem_sdiff.mpr
    ⟨SoftSet.le_iff_mem.mp (σ.interior_le_ambient _) p hp,
      fun hpc ↦ (SoftSet.mem_sdiff.mp (SoftSet.le_iff_mem.mp hcl p hpc)).2 hp⟩

/-- Duality between relative soft closure and interior under relative complementation in `Y`. -/
theorem closure_sdiff_ambient (σ : SoftSubtopology Y) (A : SoftSet Z E) :
    σ.closure (Y \ A) = Y \ σ.interior A := by
  have heq : Y \ (Y \ A) = A ⊓ Y := SoftSet.ext_iff_mem.mpr fun p ↦ by
    simp only [SoftSet.mem_sdiff, SoftSet.mem_inf]; tauto
  have h1 : σ.interior (Y \ (Y \ A)) = σ.interior A := by
    rw [heq]; exact le_antisymm (interior_mono inf_le_left)
      (interior_maximal (le_inf (σ.interior_le A) (σ.interior_le_ambient A)) (σ.isOpen_interior A))
  have h2 := congrArg (fun S ↦ Y \ S) (σ.interior_sdiff_ambient (Y \ A))
  rw [h1, sdiff_sdiff_eq_self (σ.closure_le_ambient (Y \ A))] at h2; exact h2.symm

@[simp] theorem preimage_toPointSet_interior (σ : SoftSubtopology Y) (A : SoftSet Z E) :
    (Subtype.val : {p : SoftPoint Z E // p ∈ Y} → SoftPoint Z E) ⁻¹' (σ.interior A).toPointSet =
      @_root_.interior _ σ.toTopologicalSpace (Subtype.val ⁻¹' A.toPointSet) := by
  let := σ.toTopologicalSpace
  refine le_antisymm (@_root_.interior_maximal _ σ.toTopologicalSpace _ _ (fun p hp ↦
      SoftSet.mem_toPointSet_iff.mpr
        (SoftSet.le_iff_mem.mp (σ.interior_le A) p.val (SoftSet.mem_toPointSet_iff.mp hp)))
      (by rw [isOpen_toTopologicalSpace_preimage_iff, inf_eq_left.mpr (σ.interior_le_ambient A)]
          exact σ.isOpen_interior A)) fun p hp ↦ ?_
  have hopen := (isOpen_toTopologicalSpace_iff σ).mp (@_root_.isOpen_interior _ σ.toTopologicalSpace
    (Subtype.val ⁻¹' A.toPointSet))
  have hsub : SoftSet.ofPointSet (Subtype.val ''
      (@_root_.interior _ σ.toTopologicalSpace (Subtype.val ⁻¹' A.toPointSet))) ≤ A :=
    SoftSet.le_iff_mem.mpr fun _ hq ↦ by
      rcases SoftSet.mem_ofPointSet_iff.mp hq with ⟨q, hqint, rfl⟩
      exact SoftSet.mem_toPointSet_iff.mp ((@_root_.interior_subset _ σ.toTopologicalSpace _) hqint)
  exact SoftSet.mem_toPointSet_iff.mpr (SoftSet.le_iff_mem.mp (interior_maximal hsub hopen) p.val
    (SoftSet.mem_ofPointSet_iff.mpr ⟨p, hp, rfl⟩))

@[simp] theorem preimage_toPointSet_closure (σ : SoftSubtopology Y) (A : SoftSet Z E) :
    (Subtype.val : {p : SoftPoint Z E // p ∈ Y} → SoftPoint Z E) ⁻¹' (σ.closure A).toPointSet =
      closure[σ.toTopologicalSpace] (Subtype.val ⁻¹' A.toPointSet) := by
  let := σ.toTopologicalSpace
  refine le_antisymm ?_ (@_root_.closure_minimal _ σ.toTopologicalSpace _ _ (fun p hp ↦
      SoftSet.mem_toPointSet_iff.mpr
        (SoftSet.le_iff_mem.mp (σ.inf_le_closure A) p.val
          ⟨SoftSet.mem_toPointSet_iff.mp hp, p.property⟩))
      ((isClosed_toTopologicalSpace_preimage_iff σ (σ.closure_le_ambient A)).mpr
        (σ.isClosed_closure A)))
  have hclosed := (isClosed_toTopologicalSpace_iff σ).mp
    (@_root_.isClosed_closure _ σ.toTopologicalSpace (Subtype.val ⁻¹' A.toPointSet))
  have hsub : A ⊓ Y ≤ SoftSet.ofPointSet (Subtype.val ''
      (closure[σ.toTopologicalSpace] (Subtype.val ⁻¹' A.toPointSet))) :=
    SoftSet.le_iff_mem.mpr fun p ⟨hpA, hpY⟩ ↦ SoftSet.mem_ofPointSet_iff.mpr
      ⟨⟨p, hpY⟩, _root_.subset_closure (SoftSet.mem_toPointSet_iff.mpr hpA), rfl⟩
  intro p hp
  rcases SoftSet.mem_ofPointSet_iff.mp (SoftSet.le_iff_mem.mp (closure_minimal hsub hclosed) p.val
    (SoftSet.mem_toPointSet_iff.mp hp)) with ⟨q, hqcl, hqp⟩
  exact Subtype.ext hqp ▸ hqcl

/-- A soft set `D` is **relatively soft dense** in `σ : SoftSubtopology Y` if `D ≤ Y` and its
relative soft closure equals `Y`. -/
def IsDense (σ : SoftSubtopology Y) (D : SoftSet Z E) : Prop := D ≤ Y ∧ σ.closure D = Y

theorem isDense_def (σ : SoftSubtopology Y) (D : SoftSet Z E) :
    σ.IsDense D = (D ≤ Y ∧ σ.closure D = Y) := rfl

theorem isDense_iff (σ : SoftSubtopology Y) {D : SoftSet Z E} :
    σ.IsDense D ↔ D ≤ Y ∧ σ.closure D = Y := Iff.rfl

/-- A soft set `D` is relatively soft dense in `σ : SoftSubtopology Y` if and only if `D ≤ Y`
and `D` meets every non-null `σ`-open soft set. -/
theorem isDense_iff_inter_nonempty (σ : SoftSubtopology Y) {D : SoftSet Z E} :
    σ.IsDense D ↔ D ≤ Y ∧ ∀ U, σ.IsOpen U → U ≠ ⊥ → U ⊓ D ≠ ⊥ := by
  refine ⟨fun ⟨hDY, hcl⟩ ↦ ⟨hDY, fun U hU hne hbot ↦ ?_⟩, fun ⟨hDY, hinter⟩ ↦ ⟨hDY, ?_⟩⟩
  · have hle : D ⊓ Y ≤ Y \ U := SoftSet.le_iff_mem.mpr fun p ⟨hpD, hpY⟩ ↦
      SoftSet.mem_sdiff.mpr ⟨hpY, fun hpU ↦ by
        have hpbot : p ∈ U ⊓ D := ⟨hpU, hpD⟩; rw [hbot] at hpbot; exact hpbot⟩
    have hlecl := closure_minimal hle ((isClosed_sdiff_iff σ (σ.subset_ambient hU)).mpr hU)
    rw [hcl] at hlecl
    exact hne (SoftSet.ext_iff_mem.mpr fun p ↦ ⟨fun hpU ↦ (SoftSet.mem_sdiff.mp
      (SoftSet.le_iff_mem.mp hlecl p (SoftSet.le_iff_mem.mp (σ.subset_ambient hU) p hpU))).2
      hpU, False.elim⟩)
  · refine le_antisymm (σ.closure_le_ambient D) ?_
    by_contra hnot
    have hne : Y \ σ.closure D ≠ ⊥ := fun hbot ↦ hnot (SoftSet.le_iff_mem.mpr fun p hpY ↦ by
      by_contra hpc; have hpm : p ∈ Y \ σ.closure D := ⟨hpY, hpc⟩; rw [hbot] at hpm; exact hpm)
    have hbot : (Y \ σ.closure D) ⊓ D = ⊥ := SoftSet.ext_iff_mem.mpr fun p ↦
      ⟨fun ⟨⟨_, hpc⟩, hpD⟩ ↦ hpc (SoftSet.le_iff_mem.mp (σ.le_closure hDY) p hpD), False.elim⟩
    exact hinter (Y \ σ.closure D) (σ.isClosed_closure D).2 hne hbot

/-- A soft set `D` is relatively soft dense in `σ : SoftSubtopology Y` if and only if `D ≤ Y`
and `Subtype.val ⁻¹' D.toPointSet` is dense in `σ.toTopologicalSpace`. -/
theorem isDense_iff_dense_toPointSet (σ : SoftSubtopology Y) {D : SoftSet Z E} :
    σ.IsDense D ↔
      D ≤ Y ∧ @Dense {p : SoftPoint Z E // p ∈ Y} σ.toTopologicalSpace
        (Subtype.val ⁻¹' D.toPointSet) := by
  let := σ.toTopologicalSpace
  rw [isDense_iff, dense_iff_closure_eq, ← preimage_toPointSet_closure]
  refine and_congr Iff.rfl ⟨fun hcl ↦ ?_, fun hcl ↦ le_antisymm (σ.closure_le_ambient D) ?_⟩
  · ext p; simpa only [Set.mem_preimage, SoftSet.mem_toPointSet_iff, Set.mem_univ, iff_true] using
      hcl.symm ▸ p.property
  · refine SoftSet.le_iff_mem.mpr fun p hpY ↦ SoftSet.mem_toPointSet_iff.mp ?_
    change (⟨p, hpY⟩ : {q : SoftPoint Z E // q ∈ Y}) ∈ Subtype.val ⁻¹' (σ.closure D).toPointSet
    rw [hcl]; trivial

@[simp] theorem isDense_ambient (σ : SoftSubtopology Y) : σ.IsDense Y := ⟨le_rfl, σ.closure_ambient⟩
end ClosedInteriorClosure

section Subspace
variable {Z : Type u} {E : Type v} {Y : SoftSet Z E}
/-- Restrict a soft subtopology `σ : SoftSubtopology Y` to a smaller soft subset `X ≤ Y`. -/
def subspace (σ : SoftSubtopology Y) {X : SoftSet Z E} (hXY : X ≤ Y) : SoftSubtopology X where
  openSets := {U | ∃ G, σ.IsOpen G ∧ U = G ⊓ X}
  subset_ambient' := by rintro _ ⟨G, -, rfl⟩; exact inf_le_right
  isOpen_bot' := ⟨⊥, σ.isOpen_bot, by simp⟩
  isOpen_ambient' := ⟨Y, σ.isOpen_ambient, (inf_eq_right.mpr hXY).symm⟩
  isOpen_inter' := by
    rintro _ _ ⟨G₁, hG₁, rfl⟩ ⟨G₂, hG₂, rfl⟩
    exact ⟨G₁ ⊓ G₂, σ.isOpen_inter hG₁ hG₂, by simp only [inf_assoc, inf_left_comm, inf_idem]⟩
  isOpen_sSup' := by
    rintro S hS; classical
    choose G hG using fun U : S ↦ hS U.val U.property
    refine ⟨⨆ U : S, G U, σ.isOpen_iSup fun U ↦ (hG U).1, ?_⟩
    rw [sSup_eq_iSup', iSup_inf_eq]; exact iSup_congr fun U ↦ (hG U).2

theorem subspace_def (σ : SoftSubtopology Y) {X : SoftSet Z E} (hXY : X ≤ Y) :
    (σ.subspace hXY).IsOpen = fun U ↦ ∃ G, σ.IsOpen G ∧ U = G ⊓ X := rfl

theorem isOpen_subspace_iff (σ : SoftSubtopology Y) {X : SoftSet Z E} (hXY : X ≤ Y)
    {U : SoftSet Z E} : (σ.subspace hXY).IsOpen U ↔ ∃ G, σ.IsOpen G ∧ U = G ⊓ X := Iff.rfl

@[mono, gcongr] theorem subspace_mono {σ₁ σ₂ : SoftSubtopology Y} {X : SoftSet Z E} (hXY : X ≤ Y)
    (h : σ₁ ≤ σ₂) : σ₁.subspace hXY ≤ σ₂.subspace hXY := by
  rintro _ ⟨G, hG, rfl⟩; exact ⟨G, hG.mono h, rfl⟩

@[simp] theorem subspace_self (σ : SoftSubtopology Y) : σ.subspace (le_rfl : Y ≤ Y) = σ := by
  refine ext_iff_isOpen.mpr fun U ↦
    ⟨?_, fun hU ↦ ⟨U, hU, (inf_eq_left.mpr (σ.subset_ambient hU)).symm⟩⟩
  rintro ⟨G, hG, rfl⟩; rwa [inf_eq_left.mpr (σ.subset_ambient hG)]

/-- Iterated subspace restriction along `W ≤ X ≤ Y` agrees with direct restriction to `W`. -/
theorem subspace_subspace (σ : SoftSubtopology Y) {W X : SoftSet Z E}
    (hWX : W ≤ X) (hXY : X ≤ Y) : (σ.subspace hXY).subspace hWX = σ.subspace (hWX.trans hXY) := by
  refine ext_iff_isOpen.mpr fun U ↦ ⟨?_, ?_⟩
  · rintro ⟨H, ⟨G, hG, rfl⟩, rfl⟩; exact ⟨G, hG, by rw [inf_assoc, inf_eq_right.mpr hWX]⟩
  · rintro ⟨G, hG, rfl⟩; exact ⟨G ⊓ X, ⟨G, hG, rfl⟩, by rw [inf_assoc, inf_eq_right.mpr hWX]⟩

/-- Restricting a simple extension on `Y` to `X ≤ Y` commutes with simple extension. -/
theorem subspace_simpleExtension (σ : SoftSubtopology Y) {X : SoftSet Z E} (hXY : X ≤ Y)
    (B : SoftSet Z E) :
    (σ.simpleExtension B).subspace hXY = (σ.subspace hXY).simpleExtension B := by
  refine ext_iff_isOpen.mpr fun W ↦ ?_; simp only [isOpen_subspace_iff, isOpen_simpleExtension_iff]
  constructor
  · rintro ⟨G, ⟨U, V, hU, hV, rfl⟩, rfl⟩
    exact ⟨U ⊓ X, V ⊓ X, ⟨U, hU, rfl⟩, ⟨V, hV, rfl⟩, SoftSet.ext_iff_mem.mpr fun p ↦ by
      have hp := fun hpX ↦ SoftSet.le_iff_mem.mp hXY p hpX
      simp only [SoftSet.mem_inf, SoftSet.mem_sup]; tauto⟩
  · rintro ⟨U', V', ⟨U, hU, rfl⟩, ⟨V, hV, rfl⟩, rfl⟩
    exact ⟨U ⊔ (V ⊓ (B ⊓ Y)), ⟨U, V, hU, hV, rfl⟩, SoftSet.ext_iff_mem.mpr fun p ↦ by
      have hp := fun hpX ↦ SoftSet.le_iff_mem.mp hXY p hpX
      simp only [SoftSet.mem_inf, SoftSet.mem_sup]; tauto⟩

/-- Characterization of closed sets in a restricted subtopology `σ.subspace hXY`. -/
theorem isClosed_subspace_iff (σ : SoftSubtopology Y) {X : SoftSet Z E} (hXY : X ≤ Y)
    {F : SoftSet Z E} : (σ.subspace hXY).IsClosed F ↔ F ≤ X ∧ ∃ K, σ.IsClosed K ∧ F = K ⊓ X := by
  rw [isClosed_iff, isOpen_subspace_iff]; refine and_congr_right fun hFX ↦ ⟨?_, ?_⟩
  · rintro ⟨G, hG, hEq⟩
    refine ⟨Y \ G, (isClosed_sdiff_iff σ (σ.subset_ambient hG)).mpr hG,
      SoftSet.ext_iff_mem.mpr fun p ↦ ?_⟩
    have hpFX := fun hpF ↦ SoftSet.le_iff_mem.mp hFX p hpF
    have hpXY := fun hpX ↦ SoftSet.le_iff_mem.mp hXY p hpX
    have hpEq : p ∈ X \ F ↔ p ∈ G ⊓ X := hEq ▸ Iff.rfl
    simp only [SoftSet.mem_sdiff, SoftSet.mem_inf] at hpEq ⊢; tauto
  · rintro ⟨K, hK, rfl⟩
    exact ⟨Y \ K, hK.2, SoftSet.ext_iff_mem.mpr fun p ↦ by
      have hpXY := fun hpX ↦ SoftSet.le_iff_mem.mp hXY p hpX
      simp only [SoftSet.mem_sdiff, SoftSet.mem_inf]; tauto⟩

/-- For `A ≤ X ≤ Y`, closure in `σ.subspace hXY` equals `σ.closure A ⊓ X`. -/
theorem closure_subspace (σ : SoftSubtopology Y) {A X : SoftSet Z E} (hAX : A ≤ X) (hXY : X ≤ Y) :
    (σ.subspace hXY).closure A = σ.closure A ⊓ X := by
  refine le_antisymm (closure_minimal
      (by rw [inf_eq_left.mpr hAX]; exact le_inf (σ.le_closure (hAX.trans hXY)) hAX)
      ((isClosed_subspace_iff σ hXY).mpr ⟨inf_le_right, σ.closure A, σ.isClosed_closure A, rfl⟩)) ?_
  rcases (isClosed_subspace_iff σ hXY).mp ((σ.subspace hXY).isClosed_closure A) with ⟨_, K, hK, hEq⟩
  have hAK : A ⊓ Y ≤ K := by
    rw [inf_eq_left.mpr (hAX.trans hXY)]
    have hsub := (σ.subspace hXY).le_closure hAX; rw [hEq] at hsub; exact hsub.trans inf_le_left
  rw [hEq]; exact inf_le_inf_right X (closure_minimal hAK hK)

/-- `toTopologicalSpace` sends `σ.subspace hXY` to the topology induced from `σ.toTopologicalSpace`
along `{p // p ∈ X} → {p // p ∈ Y}`. -/
theorem toTopologicalSpace_subspace (σ : SoftSubtopology Y) {X : SoftSet Z E} (hXY : X ≤ Y) :
    (σ.subspace hXY).toTopologicalSpace =
      σ.toTopologicalSpace.induced
        (fun p : {p : SoftPoint Z E // p ∈ X} ↦
          ⟨p.val, SoftSet.le_iff_mem.mp hXY p.val p.property⟩) := by
  ext S; rw [isOpen_toTopologicalSpace_iff, isOpen_subspace_iff,
    @_root_.isOpen_induced_iff _ _ σ.toTopologicalSpace]
  constructor
  · rintro ⟨G, hG, hEq⟩
    refine ⟨Subtype.val ⁻¹' G.toPointSet, by
      rw [isOpen_toTopologicalSpace_preimage_iff, inf_eq_left.mpr (σ.subset_ambient hG)]
      exact hG, ?_⟩
    ext p
    have hp : p.val ∈ SoftSet.ofPointSet (Subtype.val '' S) ↔ p ∈ S := by
      rw [SoftSet.mem_ofPointSet_iff, Subtype.coe_injective.mem_set_image]
    simp only [Set.mem_preimage, SoftSet.mem_toPointSet_iff]
    rw [← hp, hEq, SoftSet.mem_inf, and_iff_left p.property]
  · rintro ⟨T, hT, rfl⟩
    refine ⟨SoftSet.ofPointSet (Subtype.val '' T), (isOpen_toTopologicalSpace_iff σ).mp hT,
      SoftSet.ext_iff_mem.mpr fun p ↦ ?_⟩
    simp only [SoftSet.mem_ofPointSet_iff, SoftSet.mem_inf, Set.mem_image, Set.mem_preimage,
      Subtype.exists]
    exact ⟨fun ⟨q, hqX, hqT, hqp⟩ ↦ hqp ▸ ⟨⟨q, SoftSet.le_iff_mem.mp hXY q hqX, hqT, rfl⟩, hqX⟩,
      fun ⟨⟨q, _, hqT, hqp⟩, hpX⟩ ↦ ⟨p, hpX, hqp ▸ hqT, rfl⟩⟩

/-- When `X` is `σ`-open, every `(σ.subspace hXY)`-open set is `σ`-open. -/
theorem isOpen_of_subspace_isOpen (σ : SoftSubtopology Y) {X : SoftSet Z E} (hXY : X ≤ Y)
    (hX : σ.IsOpen X) {U : SoftSet Z E} (hU : (σ.subspace hXY).IsOpen U) : σ.IsOpen U := by
  rcases hU with ⟨G, hG, rfl⟩; exact σ.isOpen_inter hG hX

/-- When `X` is `σ`-closed, every `(σ.subspace hXY)`-closed set is `σ`-closed. -/
theorem isClosed_of_subspace_isClosed (σ : SoftSubtopology Y) {X : SoftSet Z E} (hXY : X ≤ Y)
    (hX : σ.IsClosed X) {F : SoftSet Z E} (hF : (σ.subspace hXY).IsClosed F) : σ.IsClosed F := by
  rcases (isClosed_subspace_iff σ hXY).mp hF with ⟨_, K, hK, rfl⟩; exact σ.isClosed_inf hK hX

/-- View a soft subtopology on the top soft set `⊤` as an ambient `SoftTopology Z E`. -/
def toSoftTopology (σ : SoftSubtopology (⊤ : SoftSet Z E)) : SoftTopology Z E :=
  { IsOpen := σ.IsOpen, isOpen_bot := σ.isOpen_bot, isOpen_top := σ.isOpen_ambient
    isOpen_inter := σ.isOpen_inter, isOpen_sSup := σ.isOpen_sSup }

theorem isOpen_toSoftTopology_iff (σ : SoftSubtopology (⊤ : SoftSet Z E)) {U : SoftSet Z E} :
    σ.toSoftTopology.IsOpen U ↔ σ.IsOpen U := Iff.rfl
end Subspace
end SoftSubtopology

/-! ### Relative soft topologies induced by ambient soft topologies -/
namespace SoftTopology
section Subspace
variable {Z : Type u} {E : Type v}
/-- The **relative soft topology** `τ.subspace Y` induced by an ambient soft topology
`τ : SoftTopology Z E` on `Y : SoftSet Z E`, whose open sets are `{G ⊓ Y | τ.IsOpen G}`. -/
def subspace (τ : SoftTopology Z E) (Y : SoftSet Z E) : SoftSubtopology Y where
  openSets := {U | ∃ G, τ.IsOpen G ∧ U = G ⊓ Y}
  subset_ambient' := by rintro _ ⟨G, -, rfl⟩; exact inf_le_right
  isOpen_bot' := ⟨⊥, τ.isOpen_bot, by simp⟩
  isOpen_ambient' := ⟨⊤, τ.isOpen_top, by simp⟩
  isOpen_inter' := by
    rintro _ _ ⟨G₁, hG₁, rfl⟩ ⟨G₂, hG₂, rfl⟩
    exact ⟨G₁ ⊓ G₂, τ.isOpen_inter hG₁ hG₂, by simp only [inf_assoc, inf_left_comm, inf_idem]⟩
  isOpen_sSup' := by
    rintro S hS; classical
    choose G hG using fun U : S ↦ hS U.val U.property
    refine ⟨⨆ U : S, G U, τ.isOpen_iSup fun U ↦ (hG U).1, ?_⟩
    rw [sSup_eq_iSup', iSup_inf_eq]; exact iSup_congr fun U ↦ (hG U).2

/-- Definitional unfolding of `SoftTopology.subspace`. -/
theorem subspace_def (τ : SoftTopology Z E) (Y : SoftSet Z E) :
    (τ.subspace Y).IsOpen = fun U ↦ ∃ G, τ.IsOpen G ∧ U = G ⊓ Y := rfl

/-- Characterization of open soft sets in the subspace `τ.subspace Y`. -/
theorem isOpen_subspace_iff (τ : SoftTopology Z E) (Y U : SoftSet Z E) :
    (τ.subspace Y).IsOpen U ↔ ∃ G, τ.IsOpen G ∧ U = G ⊓ Y := Iff.rfl

/-- Subspace restriction is monotone in the ambient soft topology. -/
@[mono, gcongr] theorem subspace_mono {τ₁ τ₂ : SoftTopology Z E} {Y : SoftSet Z E} (h : τ₁ ≤ τ₂) :
    τ₁.subspace Y ≤ τ₂.subspace Y := by rintro _ ⟨G, hG, rfl⟩; exact ⟨G, hG.mono h, rfl⟩

@[simp] theorem subspace_bot (Y : SoftSet Z E) : (⊥ : SoftTopology Z E).subspace Y = ⊥ := by
  refine SoftSubtopology.ext_iff_isOpen.mpr fun U ↦ ?_
  rw [isOpen_subspace_iff, SoftSubtopology.bot_isOpen_iff]
  refine ⟨fun ⟨G, hG, hEq⟩ ↦ ?_, ?_⟩
  · rcases (bot_isOpen_iff).mp hG with rfl | rfl <;> simp [hEq]
  · rintro (rfl | rfl)
    exacts [⟨⊥, (⊥ : SoftTopology Z E).isOpen_bot, by simp⟩,
      ⟨⊤, (⊥ : SoftTopology Z E).isOpen_top, by simp⟩]

@[simp] theorem subspace_top (Y : SoftSet Z E) : (⊤ : SoftTopology Z E).subspace Y = ⊤ := by
  refine SoftSubtopology.ext_iff_isOpen.mpr fun U ↦ ?_
  rw [isOpen_subspace_iff, SoftSubtopology.top_isOpen_iff]
  exact ⟨by rintro ⟨G, -, rfl⟩; exact inf_le_right,
    fun hUY ↦ ⟨U, top_isOpen U, (inf_eq_left.mpr hUY).symm⟩⟩

/-- `(τ.subspace Y).toTopologicalSpace` coincides with the crisp subspace topology on
`Y.toPointSet` induced by `τ.toTopologicalSpace`. -/
theorem toTopologicalSpace_subspace (τ : SoftTopology Z E) (Y : SoftSet Z E) :
    (τ.subspace Y).toTopologicalSpace =
      (@instTopologicalSpaceSubtype (SoftPoint Z E) (· ∈ Y.toPointSet) τ.toTopologicalSpace) := by
  ext S
  change IsOpen[(τ.subspace Y).toTopologicalSpace] S ↔
    IsOpen[τ.toTopologicalSpace.induced (Subtype.val : {p : SoftPoint Z E // p ∈ Y} → _)] S
  rw [SoftSubtopology.isOpen_toTopologicalSpace_iff, isOpen_subspace_iff,
    @_root_.isOpen_induced_iff _ _ τ.toTopologicalSpace]
  constructor
  · rintro ⟨G, hG, hEq⟩
    refine ⟨G.toPointSet, (isOpen_toTopologicalSpace_toPointSet_iff τ).mpr hG, Set.ext fun p ↦ ?_⟩
    have hp : p.val ∈ SoftSet.ofPointSet (Subtype.val '' S) ↔ p ∈ S := by
      rw [SoftSet.mem_ofPointSet_iff, Subtype.coe_injective.mem_set_image]
    simp only [Set.mem_preimage, SoftSet.mem_toPointSet_iff]
    rw [← hp, hEq, SoftSet.mem_inf, and_iff_left p.property]
  · rintro ⟨T, hT, rfl⟩
    refine ⟨SoftSet.ofPointSet T, (isOpen_toTopologicalSpace_iff τ).mp hT, SoftSet.ext_iff_mem.mpr
      fun p ↦ by simp only [SoftSet.mem_ofPointSet_iff, SoftSet.mem_inf, Set.mem_image,
        Set.mem_preimage, Subtype.exists]; exact ⟨fun ⟨_, hY, hT, h⟩ ↦ h ▸ ⟨hT, hY⟩,
        fun ⟨hT, hY⟩ ↦ ⟨p, hY, hT, rfl⟩⟩⟩

/-- Restricting `SoftTopology.generateFrom C` to `Y` gives `SoftSubtopology.generateFrom Y C`. -/
theorem subspace_generateFrom (Y : SoftSet Z E) (C : Set (SoftSet Z E)) :
    (SoftTopology.generateFrom C).subspace Y = SoftSubtopology.generateFrom Y C := by
  apply SoftSubtopology.orderIsoTopologicalSpaceDual.injective; apply OrderDual.ofDual_inj.mp
  change ((SoftTopology.generateFrom C).subspace Y).toTopologicalSpace =
    (SoftSubtopology.generateFrom Y C).toTopologicalSpace
  rw [toTopologicalSpace_subspace]
  change (SoftTopology.generateFrom C).toTopologicalSpace.induced
      (Subtype.val : {p : SoftPoint Z E // p ∈ Y} → SoftPoint Z E) =
    (SoftSubtopology.generateFrom Y C).toTopologicalSpace
  rw [SoftTopology.toTopologicalSpace_generateFrom,
    SoftSubtopology.toTopologicalSpace_generateFrom, induced_generateFrom_eq, Set.image_image]

/-- Restricting a simple extension `τ.simpleExtension A` to `Y` commutes with simple extension. -/
theorem subspace_simpleExtension (τ : SoftTopology Z E) (Y A : SoftSet Z E) :
    (τ.simpleExtension A).subspace Y = (τ.subspace Y).simpleExtension A := by
  refine SoftSubtopology.ext_iff_isOpen.mpr fun W ↦ ?_
  rw [isOpen_subspace_iff, SoftSubtopology.isOpen_simpleExtension_iff]
  constructor
  · rintro ⟨G, hG, rfl⟩
    rcases (isOpen_simpleExtension_iff τ A G).mp hG with ⟨U, V, hU, hV, rfl⟩
    exact ⟨U ⊓ Y, V ⊓ Y, ⟨U, hU, rfl⟩, ⟨V, hV, rfl⟩, SoftSet.ext_iff_mem.mpr fun p ↦ by
      simp only [SoftSet.mem_inf, SoftSet.mem_sup]; tauto⟩
  · rintro ⟨U', V', ⟨U, hU, rfl⟩, ⟨V, hV, rfl⟩, rfl⟩
    exact ⟨U ⊔ (V ⊓ A), (isOpen_simpleExtension_iff τ A _).mpr ⟨U, V, hU, hV, rfl⟩,
      SoftSet.ext_iff_mem.mpr fun p ↦ by simp only [SoftSet.mem_inf, SoftSet.mem_sup]; tauto⟩

/-- When `Y ≤ A`, the simple extension `τ.simpleExtension A` restricts to `τ.subspace Y`. -/
theorem subspace_simpleExtension_of_le (τ : SoftTopology Z E) {Y A : SoftSet Z E} (hYA : Y ≤ A) :
    (τ.simpleExtension A).subspace Y = τ.subspace Y := by
  rw [subspace_simpleExtension, SoftSubtopology.simpleExtension_eq_self_iff, inf_eq_right.mpr hYA]
  exact (τ.subspace Y).isOpen_ambient

/-- When `Y` and `A` are disjoint, `τ.simpleExtension A` restricts to `τ.subspace Y`. -/
theorem subspace_simpleExtension_of_disjoint (τ : SoftTopology Z E) {Y A : SoftSet Z E}
    (hdisj : Disjoint Y A) : (τ.simpleExtension A).subspace Y = τ.subspace Y := by
  have hbot : A ⊓ Y = ⊥ := by rw [inf_comm]; exact SoftSet.disjoint_iff_inf_eq_bot.mp hdisj
  rw [subspace_simpleExtension, SoftSubtopology.simpleExtension_eq_self_iff, hbot]
  exact (τ.subspace Y).isOpen_bot

@[simp] theorem subspace_simpleExtension_self (τ : SoftTopology Z E) (Y : SoftSet Z E) :
    (τ.simpleExtension Y).subspace Y = τ.subspace Y := subspace_simpleExtension_of_le τ le_rfl

@[simp] theorem subspace_simpleExtension_compl (τ : SoftTopology Z E) (Y : SoftSet Z E) :
    (τ.simpleExtension Y).subspace Yᶜ = τ.subspace Yᶜ :=
  subspace_simpleExtension_of_disjoint τ disjoint_compl_left

/-- Iterated subspace restriction `(τ.subspace Y).subspace hXY` agrees with `τ.subspace X`. -/
theorem subspace_subspace (τ : SoftTopology Z E) {X Y : SoftSet Z E} (hXY : X ≤ Y) :
    (τ.subspace Y).subspace hXY = τ.subspace X := by
  refine SoftSubtopology.ext_iff_isOpen.mpr fun U ↦ ?_
  rw [SoftSubtopology.isOpen_subspace_iff, isOpen_subspace_iff]
  constructor
  · rintro ⟨H, ⟨G, hG, rfl⟩, rfl⟩; exact ⟨G, hG, by rw [inf_assoc, inf_eq_right.mpr hXY]⟩
  · rintro ⟨G, hG, rfl⟩; exact ⟨G ⊓ Y, ⟨G, hG, rfl⟩, by rw [inf_assoc, inf_eq_right.mpr hXY]⟩

/-- Characterization of closed soft sets in the subspace `τ.subspace Y`. -/
theorem isClosed_subspace_iff (τ : SoftTopology Z E) (Y F : SoftSet Z E) :
    (τ.subspace Y).IsClosed F ↔ F ≤ Y ∧ ∃ K, τ.IsClosed K ∧ F = K ⊓ Y := by
  rw [SoftSubtopology.isClosed_iff, isOpen_subspace_iff]; refine and_congr_right fun hFY ↦ ⟨?_, ?_⟩
  · rintro ⟨G, hG, hEq⟩
    refine ⟨Gᶜ, (τ.isClosed_compl_iff).mpr hG, SoftSet.ext_iff_mem.mpr fun p ↦ ?_⟩
    have hpFY := fun hpF ↦ SoftSet.le_iff_mem.mp hFY p hpF
    have hpEq : p ∈ Y \ F ↔ p ∈ G ⊓ Y := hEq ▸ Iff.rfl
    simp only [SoftSet.mem_sdiff, SoftSet.mem_inf, SoftSet.mem_compl] at hpEq ⊢; tauto
  · rintro ⟨K, hK, rfl⟩
    exact ⟨Kᶜ, (τ.isOpen_compl_iff).mpr hK, SoftSet.ext_iff_mem.mpr fun p ↦ by
      simp only [SoftSet.mem_sdiff, SoftSet.mem_inf, SoftSet.mem_compl]; tauto⟩

/-- Closure of an arbitrary soft set `A` in `τ.subspace Y` equals `τ.closure (A ⊓ Y) ⊓ Y`. -/
theorem closure_subspace_inf (τ : SoftTopology Z E) (A Y : SoftSet Z E) :
    (τ.subspace Y).closure A = τ.closure (A ⊓ Y) ⊓ Y := by
  refine le_antisymm (SoftSubtopology.closure_minimal (le_inf (τ.le_closure (A ⊓ Y)) inf_le_right)
      ((isClosed_subspace_iff τ Y _).mpr ⟨inf_le_right, τ.closure _, τ.isClosed_closure _, rfl⟩)) ?_
  rcases (isClosed_subspace_iff τ Y _).mp ((τ.subspace Y).isClosed_closure A) with ⟨_, K, hK, hEq⟩
  exact hEq ▸ inf_le_inf_right Y (closure_minimal
    (hEq ▸ (τ.subspace Y).inf_le_closure A |>.trans inf_le_left) hK)

/-- When `A ≤ Y`, closure in `τ.subspace Y` equals `τ.closure A ⊓ Y`. -/
theorem closure_subspace (τ : SoftTopology Z E) {A Y : SoftSet Z E} (hAY : A ≤ Y) :
    (τ.subspace Y).closure A = τ.closure A ⊓ Y := by rw [closure_subspace_inf, inf_eq_left.mpr hAY]

/-- When `Y` is `τ`-open, every `(τ.subspace Y)`-open soft set is `τ`-open. -/
theorem isOpen_of_subspace_isOpen (τ : SoftTopology Z E) {Y U : SoftSet Z E}
    (hY : τ.IsOpen Y) (hU : (τ.subspace Y).IsOpen U) : τ.IsOpen U := by
  rcases (isOpen_subspace_iff τ Y U).mp hU with ⟨G, hG, rfl⟩; exact τ.isOpen_inter hG hY

/-- When `Y` is `τ`-closed, every `(τ.subspace Y)`-closed soft set is `τ`-closed. -/
theorem isClosed_of_subspace_isClosed (τ : SoftTopology Z E) {Y F : SoftSet Z E}
    (hY : τ.IsClosed Y) (hF : (τ.subspace Y).IsClosed F) : τ.IsClosed F := by
  rcases (isClosed_subspace_iff τ Y F).mp hF with ⟨_, K, hK, rfl⟩
  rw [← τ.isOpen_compl_iff, show (K ⊓ Y)ᶜ = Kᶜ ⊔ Yᶜ from SoftSet.ext_iff_mem.mpr fun p ↦ by
    simp only [SoftSet.mem_compl, SoftSet.mem_inf, SoftSet.mem_sup]; tauto]
  exact τ.isOpen_sup ((τ.isOpen_compl_iff).mpr hK) ((τ.isOpen_compl_iff).mpr hY)

/-- Order isomorphism between ambient soft topologies `SoftTopology Z E` and soft subtopologies
on the absolute soft set `⊤`. -/
def orderIsoTopSubtopology : SoftTopology Z E ≃o SoftSubtopology (⊤ : SoftSet Z E) where
  toFun τ := τ.subspace ⊤
  invFun σ := σ.toSoftTopology
  left_inv τ := ext_iff_isOpen.mpr fun U ↦ by
    dsimp only; rw [SoftSubtopology.isOpen_toSoftTopology_iff, isOpen_subspace_iff]
    exact ⟨by rintro ⟨G, hG, rfl⟩; simpa using hG, fun hU ↦ ⟨U, hU, by simp⟩⟩
  right_inv σ := SoftSubtopology.ext_iff_isOpen.mpr fun U ↦ by
    dsimp only; simp_rw [isOpen_subspace_iff, SoftSubtopology.isOpen_toSoftTopology_iff]
    exact ⟨by rintro ⟨G, hG, rfl⟩; simpa using hG, fun hU ↦ ⟨U, hU, by simp⟩⟩
  map_rel_iff' {τ₁ τ₂} := by
    change τ₁.subspace ⊤ ≤ τ₂.subspace ⊤ ↔ τ₁ ≤ τ₂
    rw [SoftSubtopology.le_iff, SoftTopology.le_iff]
    refine ⟨fun h U hU ↦ ?_, fun h U ⟨G, hG, hEq⟩ ↦ ⟨G, h G hG, hEq⟩⟩
    rcases h U ⟨U, hU, by simp⟩ with ⟨G, hG, hEq⟩; rw [inf_top_eq] at hEq; exact hEq ▸ hG

@[simp, grind =] theorem orderIsoTopSubtopology_apply (τ : SoftTopology Z E) :
    (orderIsoTopSubtopology τ : SoftSubtopology (⊤ : SoftSet Z E)) = τ.subspace ⊤ := rfl

@[simp, grind =] theorem orderIsoTopSubtopology_symm_apply (σ : SoftSubtopology (⊤ : SoftSet Z E)) :
    (orderIsoTopSubtopology : SoftTopology Z E ≃o SoftSubtopology (⊤ : SoftSet Z E)).symm σ =
      σ.toSoftTopology := rfl
end Subspace
end SoftTopology
