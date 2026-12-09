/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Replication

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas

open PaperLib.PerfectGraph.Types.Replication.SPGT

theorem ReplicateInduceWithoutNewIso
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (v : V) (X : Set (V ⊕ Unit))
    (hw : Sum.inr () ∉ X) :
    ∃ e : (replicateVertex G v).induce X ≃g G.induce {a : V | Sum.inl a ∈ X},
      ∀ (a : V) (ha : Sum.inl a ∈ X),
        e ⟨Sum.inl a, ha⟩ = ⟨a, ha⟩ := by
  have := Fintype.ofFinite V
  classical
  let e : (replicateVertex G v).induce X ≃g G.induce {a : V | Sum.inl a ∈ X} :=
    { toFun := fun x =>
        match x with
        | ⟨Sum.inl a, ha⟩ => ⟨a, ha⟩
        | ⟨Sum.inr u, hu⟩ => (hw hu).elim
      invFun := fun y => ⟨Sum.inl y.1, y.2⟩
      left_inv := by
        rintro ⟨(a | u), ha⟩
        · rfl
        · exact (hw ha).elim
      right_inv := by
        rintro ⟨a, ha⟩
        rfl
      map_rel_iff' := by
        rintro ⟨(a | u), ha⟩ ⟨(b | w), hb⟩
        · rfl
        · exact (hw hb).elim
        · exact (hw ha).elim
        · exact (hw ha).elim }
  refine ⟨e, ?_⟩
  intro a ha
  rfl

end PaperLib.PerfectGraph.ProofLemmas
