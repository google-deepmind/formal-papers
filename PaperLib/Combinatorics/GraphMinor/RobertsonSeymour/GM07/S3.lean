/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S3Part2
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.Open
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S11
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S11b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S11f
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.CutParallel

/-!
Part 3 of the 3 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S3`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S3Part2`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM07
open Set Function Topology PaperLib.GraphMinor.Surface PaperLib.GraphMinor.GM11
universe u v w
variable {S : Type u} [TopologicalSpace S]
open unitInterval

/-- Every surface `S : Type u` is homeomorphic to a topological space `S₀ : Type 0`. -/
theorem exists_homeo_type_zero (hS : IsSurface S) :
    ∃ (S₀ : Type 0) (_ : TopologicalSpace S₀), Nonempty (S ≃ₜ S₀) := by
  classical
  have : CompactSpace S := hS.1
  choose U V hU _ hx hφ using hS.2.2
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ => (hU x).mem_nhds (hx x))
  have hcov : ∀ s : S, ∃ i : ↥t, s ∈ U i.val := fun s => by
    obtain ⟨x, hxt, hsx⟩ := mem_iUnion₂.mp (ht.2 (mem_univ s))
    exact ⟨⟨x, hxt⟩, hsx⟩
  choose idx hidx using hcov
  let g : S → Fin t.card × EuclideanHalfSpace 2 := fun s =>
    (t.equivFin (idx s), ((hφ (idx s).val).some ⟨s, hidx s⟩).val)
  have hginj : Function.Injective g := by
    intro s₁ s₂ h
    have h2 : ∀ (i₁ i₂ : ↥t) (h₁ : s₁ ∈ U i₁.val) (h₂ : s₂ ∈ U i₂.val),
        i₁ = i₂ →
        ((hφ i₁.val).some ⟨s₁, h₁⟩).val = ((hφ i₂.val).some ⟨s₂, h₂⟩).val → s₁ = s₂ := by
      rintro i₁ _ h₁ h₂ rfl heq
      exact congrArg Subtype.val ((hφ i₁.val).some.injective (Subtype.ext heq))
    exact h2 (idx s₁) (idx s₂) (hidx s₁) (hidx s₂)
      (t.equivFin.injective (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2
  let S₀ : Type 0 := Set.range g
  let e₀ : S ≃ S₀ := Equiv.ofInjective g hginj
  let τ₀ : TopologicalSpace S₀ := TopologicalSpace.induced e₀.symm inferInstance
  let _ : TopologicalSpace S₀ := τ₀
  have hind : Topology.IsInducing e₀ := by
    refine ⟨?_⟩
    change _ = TopologicalSpace.induced e₀ (TopologicalSpace.induced e₀.symm _)
    rw [induced_compose]
    have hcomp : e₀.symm ∘ e₀ = id := funext e₀.symm_apply_apply
    rw [hcomp, induced_id]
  exact ⟨S₀, τ₀, ⟨e₀.toHomeomorphOfIsInducing hind⟩⟩

end PaperLib.GraphMinor.GM07
