module

public import PaperLib.GroupTheory.RightAngledArtin.OuterAut.SupportGraph

import PaperLib.GroupTheory.RightAngledArtin.NormalForm
import PaperLib.GroupTheory.Artin.RightAngledArtin.OuterAut.CycleObstruction
import PaperLib.GroupTheory.Artin.RightAngledArtin.OuterAut.DayWadeEquiv

/-!
# The Day--Wade Characterization of Right-Angled Artin `PSO(A(Γ))`

For a finite simple graph `Γ : SimpleGraph V`, Day and Wade completely characterized when the pure
symmetric outer automorphism group `PSO(A(Γ))` (`pureSymmetricOuterSubgroup Γ`) is itself
isomorphic to a right-angled Artin group, showing that this occurs precisely when every support
graph `S_v^Γ` (`supportGraph Γ v`) is acyclic, in which case `PSO(A(Γ)) ≃* A(Θ(Γ))` for the
Day--Wade graph `dayWadeGraph Γ`.

This module proves, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **The Day--Wade Theorem**:
   - `SimpleGraph.RightAngledArtinGroup.dayWade_pureSymmetricOuter_isRaag_iff_and_equiv`
     (M. B. Day and R. D. Wade, *Subspace arrangements, BNS invariants, and pure symmetric outer
     automorphisms of right-angled Artin groups*, Groups Geom. Dyn. **12** (2018), no. 1,
     173--206, Theorem 5.12), combining the cycle obstruction
     (`isAcyclic_supportGraph_of_raag_equiv`) with the explicit forest cut-basis isomorphism
     (`pureSymmetricOuterSubgroup_equiv_dayWade_of_isAcyclic`).
2. **Consequences**:
   - Universe-polymorphic characterization `pureSymmetricOuterSubgroup_isRaag_iff`,
   - Direct Day--Wade isomorphism `pureSymmetricOuterSubgroup_equiv_dayWade` and graph-isomorphism
     transport `pureSymmetricOuterSubgroup_equiv_of_dayWade_iso`,
   - Concrete rank-3 realization `pureSymmetricOuterSubgroup_bot_fin3_equiv_freeGroup`
     (`PSO(F₃) ≃* F₃`) and rank-4 non-RAAG obstruction
     `not_exists_raag_equiv_pureSymmetricOuterSubgroup_bot_fin4`.
3. **Complete-graph base case and sharpness of finiteness**:
   - Unconditional complete-graph base case for any vertex type `V` (empty, finite, or infinite):
     `pureSymmetricOuterSubgroup_top_eq_bot` and `pureSymmetricOuterSubgroupTopEquivDayWade`.
   - Sharpness of the finiteness hypothesis: the countably infinite join of `P₅` on `ℕ × Fin 5`
     (`infiniteP5Join`) has every support graph acyclic (`isAcyclic_supportGraph_infiniteP5Join`),
     Day--Wade graph isomorphic to `K_ℕ` (`dayWadeGraphInfiniteP5JoinEquivTopNat`), and hence
     countable `A(Θ(Γ_∞))` (`countable_dayWade_raag_infiniteP5Join`), whereas `ℤ^ℕ` embeds
     injectively into `PSO(A(Γ_∞))`, making `PSO(A(Γ_∞))` uncountable
     (`not_countable_pureSymmetricOuterSubgroup_infiniteP5Join`) and not isomorphic to
     `A(Θ(Γ_∞))` (`isEmpty_pureSymmetricOuterSubgroup_infiniteP5Join_equiv_dayWade`).

## Main declarations

- `SimpleGraph.RightAngledArtinGroup.dayWade_pureSymmetricOuter_isRaag_iff_and_equiv`: Day--Wade
  Theorem 5.12.
- `SimpleGraph.RightAngledArtinGroup.pureSymmetricOuterSubgroup_isRaag_iff`,
  `SimpleGraph.RightAngledArtinGroup.pureSymmetricOuterSubgroup_equiv_dayWade`,
  `SimpleGraph.RightAngledArtinGroup.pureSymmetricOuterSubgroup_equiv_of_dayWade_iso`,
  `SimpleGraph.RightAngledArtinGroup.pureSymmetricOuterSubgroup_bot_fin3_equiv_freeGroup`,
  `SimpleGraph.RightAngledArtinGroup.not_exists_raag_equiv_pureSymmetricOuterSubgroup_bot_fin4`:
  immediate consequences.
- `SimpleGraph.RightAngledArtinGroup.pureSymmetricOuterSubgroup_top_eq_bot`,
  `SimpleGraph.RightAngledArtinGroup.pureSymmetricOuterSubgroupTopEquivDayWade`: complete-graph
  base case.
- `SimpleGraph.RightAngledArtinGroup.infiniteP5Join`,
  `SimpleGraph.RightAngledArtinGroup.isAcyclic_supportGraph_infiniteP5Join`,
  `SimpleGraph.RightAngledArtinGroup.dayWadeGraphInfiniteP5JoinEquivTopNat`,
  `SimpleGraph.RightAngledArtinGroup.countable_dayWade_raag_infiniteP5Join`,
  `SimpleGraph.RightAngledArtinGroup.not_countable_pureSymmetricOuterSubgroup_infiniteP5Join`, and
  `isEmpty_pureSymmetricOuterSubgroup_infiniteP5Join_equiv_dayWade`: finiteness-sharpness
  counterexample.

## References

* Manuel Wiedmer, *Right-angled Artin groups as finite-index subgroups of their outer
  automorphism groups*, arXiv:2209.02033 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

namespace RightAngledArtinGroup

/-! ### 1. Day--Wade Characterization Theorem and Corollaries -/

section DayWadeTheorem

universe u v

/-- **Day--Wade Characterization of Right-Angled Artin `PSO(A(Γ))`**: for any finite simple graph
`Γ` on a vertex type `V`, (1) `pureSymmetricOuterSubgroup Γ` is isomorphic to a right-angled Artin
group over some finite simple graph `Λ` if and only if every support graph `supportGraph Γ v` is
acyclic (a forest), and (2) whenever every `supportGraph Γ v` is acyclic,
`pureSymmetricOuterSubgroup Γ` is isomorphic to `(dayWadeGraph Γ).RightAngledArtinGroup`.

Reference: M. B. Day and R. D. Wade, *Subspace arrangements, BNS invariants, and pure symmetric
outer automorphisms of right-angled Artin groups*, Groups Geom. Dyn. **12** (2018), no. 1,
173--206, Theorem 5.12. -/
theorem dayWade_pureSymmetricOuter_isRaag_iff_and_equiv
    {V : Type u} [Finite V] (Γ : SimpleGraph V) :
    ((∃ (n : ℕ) (Λ : SimpleGraph (Fin n)),
        Nonempty (pureSymmetricOuterSubgroup Γ ≃* Λ.RightAngledArtinGroup)) ↔
      ∀ v : V, (supportGraph Γ v).IsAcyclic) ∧
    ((∀ v : V, (supportGraph Γ v).IsAcyclic) →
      Nonempty (pureSymmetricOuterSubgroup Γ ≃* (dayWadeGraph Γ).RightAngledArtinGroup)) := by
  open PaperLib.RightAngledArtinGroup in
  refine ⟨⟨?_, ?_⟩, fun h ↦ pureSymmetricOuterSubgroup_equiv_dayWade_of_isAcyclic Γ h⟩
  · rintro ⟨n, Λ, ⟨e⟩⟩ v
    exact PaperLib.RightAngledArtinGroup.isAcyclic_supportGraph_of_raag_equiv e v
  · intro h
    open PaperLib.RightAngledArtinGroup in
    obtain ⟨φ⟩ := pureSymmetricOuterSubgroup_equiv_dayWade_of_isAcyclic Γ h
    have _ : Fintype (DayWadeVertex Γ) := Fintype.ofFinite _
    let eqv : DayWadeVertex Γ ≃ Fin (Fintype.card (DayWadeVertex Γ)) :=
      Fintype.equivFin (DayWadeVertex Γ)
    let Λ : SimpleGraph (Fin (Fintype.card (DayWadeVertex Γ))) :=
      SimpleGraph.comap eqv.symm (dayWadeGraph Γ)
    let iso : dayWadeGraph Γ ≃g Λ :=
      { toEquiv := eqv
        map_rel_iff' := fun {a b} ↦ by simp [Λ] }
    exact ⟨Fintype.card (DayWadeVertex Γ), Λ, ⟨φ.trans (mapEquiv iso)⟩⟩

/-- Universe-polymorphic Day--Wade criterion: for a finite simple graph `Γ`, `PSO(A(Γ))` is
isomorphic to `Λ.RightAngledArtinGroup` for some finite simple graph `Λ` in any universe `v` if and
only if every support graph `supportGraph Γ v` is acyclic. -/
theorem pureSymmetricOuterSubgroup_isRaag_iff {V : Type u} [Finite V] (Γ : SimpleGraph V) :
    (∃ (W : Type v) (_ : Finite W) (Λ : SimpleGraph W),
      Nonempty (pureSymmetricOuterSubgroup Γ ≃* Λ.RightAngledArtinGroup)) ↔
    ∀ v : V, (supportGraph Γ v).IsAcyclic := by
  constructor
  · rintro ⟨W, hW, Λ, ⟨e⟩⟩
    have _ : Fintype W := Fintype.ofFinite W
    let eqv : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
    let Λ' : SimpleGraph (Fin (Fintype.card W)) := SimpleGraph.comap eqv.symm Λ
    let iso : Λ ≃g Λ' :=
      { toEquiv := eqv
        map_rel_iff' := fun {a b} ↦ by simp [Λ'] }
    exact (dayWade_pureSymmetricOuter_isRaag_iff_and_equiv Γ).1.mp
      ⟨Fintype.card W, Λ', ⟨e.trans (mapEquiv iso)⟩⟩
  · intro h
    obtain ⟨n, Λ, ⟨e⟩⟩ := (dayWade_pureSymmetricOuter_isRaag_iff_and_equiv Γ).1.mpr h
    let Λ' : SimpleGraph (ULift.{v} (Fin n)) := SimpleGraph.comap Equiv.ulift Λ
    let iso : Λ ≃g Λ' :=
      { toEquiv := Equiv.ulift.symm
        map_rel_iff' := fun {a b} ↦ by simp [Λ'] }
    exact ⟨ULift.{v} (Fin n), Finite.of_equiv (Fin n) Equiv.ulift.symm, Λ',
      ⟨e.trans (mapEquiv iso)⟩⟩

/-- When every support graph `supportGraph Γ v` of a finite simple graph `Γ` is acyclic,
`PSO(A(Γ))` is isomorphic to the right-angled Artin group of `dayWadeGraph Γ`. -/
theorem pureSymmetricOuterSubgroup_equiv_dayWade {V : Type*} [Finite V] (Γ : SimpleGraph V)
    (h : ∀ v : V, (supportGraph Γ v).IsAcyclic) :
    Nonempty (pureSymmetricOuterSubgroup Γ ≃* (dayWadeGraph Γ).RightAngledArtinGroup) :=
  (dayWade_pureSymmetricOuter_isRaag_iff_and_equiv Γ).2 h

/-- Transporting the Day--Wade isomorphism along a graph isomorphism `dayWadeGraph Γ ≃g Λ`. -/
theorem pureSymmetricOuterSubgroup_equiv_of_dayWade_iso {V W : Type*} [Finite V]
    {Γ : SimpleGraph V} {Λ : SimpleGraph W}
    (h : ∀ v : V, (supportGraph Γ v).IsAcyclic) (e : dayWadeGraph Γ ≃g Λ) :
    Nonempty (pureSymmetricOuterSubgroup Γ ≃* Λ.RightAngledArtinGroup) := by
  obtain ⟨φ⟩ := pureSymmetricOuterSubgroup_equiv_dayWade Γ h
  exact ⟨φ.trans (mapEquiv e)⟩

/-- For the rank-3 free group `F₃ ≃* A(⊥₃)`, `PSO(F₃)` is isomorphic to `F₃`. -/
theorem pureSymmetricOuterSubgroup_bot_fin3_equiv_freeGroup :
    Nonempty (pureSymmetricOuterSubgroup (⊥ : SimpleGraph (Fin 3)) ≃* FreeGroup (Fin 3)) := by
  obtain ⟨eDW⟩ := dayWadeGraph_bot_fin3_equiv_bot_fin3
  obtain ⟨φ⟩ := pureSymmetricOuterSubgroup_equiv_of_dayWade_iso isAcyclic_supportGraph_bot_fin3 eDW
  exact ⟨φ.trans freeGroupEquivRightAngledArtinBot.symm⟩

/-- Non-RAAG obstruction for `F₄`: `PSO(F₄)` is not isomorphic to any right-angled Artin group over
a finite simple graph. -/
theorem not_exists_raag_equiv_pureSymmetricOuterSubgroup_bot_fin4 :
    ¬ ∃ (W : Type v) (_ : Finite W) (Λ : SimpleGraph W),
      Nonempty (pureSymmetricOuterSubgroup (⊥ : SimpleGraph (Fin 4)) ≃*
        Λ.RightAngledArtinGroup) := by
  rw [pureSymmetricOuterSubgroup_isRaag_iff.{0, v}]
  intro h
  exact not_isAcyclic_supportGraph_bot_fin4 0 (h 0)

end DayWadeTheorem

/-! ### 2. Unconditional Complete-Graph Base Case (Standard Lean Axioms) -/

section CompleteGraphBaseCase

private lemma pureSymmetricAutSubgroup_top_eq_bot (V : Type*) :
    pureSymmetricAutSubgroup (⊤ : SimpleGraph V) = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  rw [Subgroup.mem_bot]
  apply MulEquiv.toMonoidHom_injective
  refine (⊤ : SimpleGraph V).raag_hom_ext fun v ↦ ?_
  obtain ⟨g, hg⟩ := mem_pureSymmetricAutSubgroup_iff.mp hφ v
  change φ ((⊤ : SimpleGraph V).raagGen v) = (⊤ : SimpleGraph V).raagGen v
  rw [hg, mul_comm_of_top g, mul_inv_cancel_right]

/-- For the complete graph `⊤` on any vertex type `V` (empty, finite, or infinite),
`PSO(A(⊤)) = ⊥`. -/
theorem pureSymmetricOuterSubgroup_top_eq_bot (V : Type*) :
    pureSymmetricOuterSubgroup (⊤ : SimpleGraph V) = ⊥ := by
  rw [pureSymmetricOuterSubgroup_def, pureSymmetricAutSubgroup_top_eq_bot, Subgroup.map_bot]

private lemma eq_one_of_isEmpty_raag {W : Type*} [IsEmpty W] {Λ : SimpleGraph W}
    (x : Λ.RightAngledArtinGroup) : x = 1 := by
  have hid : MonoidHom.id Λ.RightAngledArtinGroup = 1 :=
    Λ.raag_hom_ext fun w ↦ IsEmpty.elim ‹IsEmpty W› w
  exact congrArg (fun f : Λ.RightAngledArtinGroup →* Λ.RightAngledArtinGroup ↦ f x) hid

/-- Unconditional complete-graph base case of the Day--Wade isomorphism (proved under standard Lean
axioms for every vertex type `V`, including empty and infinite types): both `PSO(A(⊤))` and
`A(Θ(⊤))` are trivial. -/
noncomputable def pureSymmetricOuterSubgroupTopEquivDayWade (V : Type*) :
    pureSymmetricOuterSubgroup (⊤ : SimpleGraph V) ≃*
      (dayWadeGraph (⊤ : SimpleGraph V)).RightAngledArtinGroup where
  toFun _ := 1
  invFun _ := 1
  left_inv x := by
    apply Subtype.ext
    have hx : (x : MulAut.OutAut (⊤ : SimpleGraph V).RightAngledArtinGroup) ∈
        (⊥ : Subgroup (MulAut.OutAut (⊤ : SimpleGraph V).RightAngledArtinGroup)) := by
      rw [← pureSymmetricOuterSubgroup_top_eq_bot V]
      exact x.property
    exact (Subgroup.mem_bot.mp hx).symm
  right_inv y := by
    have _ : IsEmpty (DayWadeVertex (⊤ : SimpleGraph V)) := isEmpty_dayWadeVertex_top V
    exact (eq_one_of_isEmpty_raag y).symm
  map_mul' _ _ := (mul_one 1).symm

/-- Evaluation of `pureSymmetricOuterSubgroupTopEquivDayWade`. -/
@[simp]
theorem pureSymmetricOuterSubgroupTopEquivDayWade_apply (V : Type*)
    (x : pureSymmetricOuterSubgroup (⊤ : SimpleGraph V)) :
    pureSymmetricOuterSubgroupTopEquivDayWade V x = 1 := by
  have _ : IsEmpty (DayWadeVertex (⊤ : SimpleGraph V)) := isEmpty_dayWadeVertex_top V
  exact eq_one_of_isEmpty_raag _

/-- Evaluation of `(pureSymmetricOuterSubgroupTopEquivDayWade V).symm`. -/
@[simp]
theorem pureSymmetricOuterSubgroupTopEquivDayWade_symm_apply (V : Type*)
    (y : (dayWadeGraph (⊤ : SimpleGraph V)).RightAngledArtinGroup) :
    (pureSymmetricOuterSubgroupTopEquivDayWade V).symm y = 1 := by
  apply Subtype.ext
  have hy : (((pureSymmetricOuterSubgroupTopEquivDayWade V).symm y :
      pureSymmetricOuterSubgroup (⊤ : SimpleGraph V)) :
      MulAut.OutAut (⊤ : SimpleGraph V).RightAngledArtinGroup) ∈
      (⊥ : Subgroup (MulAut.OutAut (⊤ : SimpleGraph V).RightAngledArtinGroup)) := by
    rw [← pureSymmetricOuterSubgroup_top_eq_bot V]
    exact ((pureSymmetricOuterSubgroupTopEquivDayWade V).symm y).property
  exact Subgroup.mem_bot.mp hy

end CompleteGraphBaseCase

/-! ### 3. Sharpness of Finiteness via the Infinite Join of `P₅` (Standard Lean Axioms) -/

section InfiniteP5JoinSharpness

/-- The countably infinite graph join of copies of the 5-vertex path `P₅` on `ℕ × Fin 5`: vertices
in distinct `ℕ`-fibers are adjacent, and vertices in the same fiber are adjacent iff their `Fin 5`
coordinates differ by `1`. -/
def infiniteP5Join : SimpleGraph (ℕ × Fin 5) where
  Adj u v := u.1 ≠ v.1 ∨ (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val))
  symm := ⟨by
    intro u v h
    rcases h with hne | ⟨heq, h1 | h2⟩
    · exact Or.inl hne.symm
    · exact Or.inr ⟨heq.symm, Or.inr h1⟩
    · exact Or.inr ⟨heq.symm, Or.inl h2⟩⟩
  loopless := ⟨by
    intro u h
    rcases h with hne | ⟨_, h1 | h2⟩
    · exact hne rfl
    · omega
    · omega⟩

/-- Definitional characterization of adjacency in `infiniteP5Join`. -/
theorem infiniteP5Join_def (u v : ℕ × Fin 5) :
    infiniteP5Join.Adj u v ↔
      u.1 ≠ v.1 ∨ (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) :=
  Iff.rfl

/-- Simp adjacency characterization for `infiniteP5Join`. -/
@[simp, grind =]
theorem infiniteP5Join_adj {u v : ℕ × Fin 5} :
    infiniteP5Join.Adj u v ↔
      u.1 ≠ v.1 ∨ (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) :=
  Iff.rfl

private lemma notMem_closedStar_infiniteP5Join_iff (m n : ℕ) (i j : Fin 5) :
    (n, j) ∉ closedStar infiniteP5Join (m, i) ↔
      n = m ∧ j ≠ i ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val := by
  simp only [mem_closedStar_iff, infiniteP5Join_adj, Prod.mk.injEq, not_or, not_and]
  constructor
  · rintro ⟨hne, hnm, hstep⟩
    have hmn : m = n := by by_contra h; exact hnm h
    subst hmn
    have hji : j ≠ i := hne rfl
    have h12 := hstep rfl
    exact ⟨rfl, hji, h12.1, h12.2⟩
  · rintro ⟨rfl, hji, h1, h2⟩
    exact ⟨fun _ ↦ hji, fun h ↦ h rfl, fun _ ↦ ⟨h1, h2⟩⟩

private lemma notMem_closedStar_zero_three (m : ℕ) :
    (m, (3 : Fin 5)) ∉ closedStar infiniteP5Join (m, 0) :=
  (notMem_closedStar_infiniteP5Join_iff m m 0 3).mpr ⟨rfl, by decide⟩

private lemma notMem_closedStar_one_three (m : ℕ) :
    (m, (3 : Fin 5)) ∉ closedStar infiniteP5Join (m, 1) :=
  (notMem_closedStar_infiniteP5Join_iff m m 1 3).mpr ⟨rfl, by decide⟩

private lemma notMem_closedStar_two_zero (m : ℕ) :
    (m, (0 : Fin 5)) ∉ closedStar infiniteP5Join (m, 2) :=
  (notMem_closedStar_infiniteP5Join_iff m m 2 0).mpr ⟨rfl, by decide⟩

private lemma notMem_closedStar_two_four (m : ℕ) :
    (m, (4 : Fin 5)) ∉ closedStar infiniteP5Join (m, 2) :=
  (notMem_closedStar_infiniteP5Join_iff m m 2 4).mpr ⟨rfl, by decide⟩

private lemma notMem_closedStar_three_one (m : ℕ) :
    (m, (1 : Fin 5)) ∉ closedStar infiniteP5Join (m, 3) :=
  (notMem_closedStar_infiniteP5Join_iff m m 3 1).mpr ⟨rfl, by decide⟩

private lemma notMem_closedStar_four_one (m : ℕ) :
    (m, (1 : Fin 5)) ∉ closedStar infiniteP5Join (m, 4) :=
  (notMem_closedStar_infiniteP5Join_iff m m 4 1).mpr ⟨rfl, by decide⟩

private lemma deletedStarComponent_zero_eq (m : ℕ)
    (C : (deletedStar infiniteP5Join (m, 0)).ConnectedComponent) :
    C = deletedStarComponent infiniteP5Join (m, 0) (notMem_closedStar_zero_three m) := by
  obtain ⟨⟨⟨n, j⟩, hnj⟩, rfl⟩ := C.exists_rep
  obtain ⟨rfl, hj0, h1, h2⟩ := (notMem_closedStar_infiniteP5Join_iff m n 0 j).mp hnj
  rw [deletedStarComponent_def]
  fin_cases j
  · exact absurd rfl hj0
  · exact absurd rfl h1
  · exact ConnectedComponent.sound (Adj.reachable (by simp [deletedStar_adj]))
  · rfl
  · exact ConnectedComponent.sound (Adj.reachable (by simp [deletedStar_adj]))

private lemma deletedStarComponent_one_eq (m : ℕ)
    (C : (deletedStar infiniteP5Join (m, 1)).ConnectedComponent) :
    C = deletedStarComponent infiniteP5Join (m, 1) (notMem_closedStar_one_three m) := by
  obtain ⟨⟨⟨n, j⟩, hnj⟩, rfl⟩ := C.exists_rep
  obtain ⟨rfl, hj1, h1, h2⟩ := (notMem_closedStar_infiniteP5Join_iff m n 1 j).mp hnj
  rw [deletedStarComponent_def]
  fin_cases j
  · exact absurd rfl h2
  · exact absurd rfl hj1
  · exact absurd rfl h1
  · rfl
  · exact ConnectedComponent.sound (Adj.reachable (by simp [deletedStar_adj]))

private lemma deletedStarComponent_three_eq (m : ℕ)
    (C : (deletedStar infiniteP5Join (m, 3)).ConnectedComponent) :
    C = deletedStarComponent infiniteP5Join (m, 3) (notMem_closedStar_three_one m) := by
  obtain ⟨⟨⟨n, j⟩, hnj⟩, rfl⟩ := C.exists_rep
  obtain ⟨rfl, hj3, h1, h2⟩ := (notMem_closedStar_infiniteP5Join_iff m n 3 j).mp hnj
  rw [deletedStarComponent_def]
  fin_cases j
  · exact ConnectedComponent.sound (Adj.reachable (by simp [deletedStar_adj]))
  · rfl
  · exact absurd rfl h2
  · exact absurd rfl hj3
  · exact absurd rfl h1

private lemma deletedStarComponent_four_eq (m : ℕ)
    (C : (deletedStar infiniteP5Join (m, 4)).ConnectedComponent) :
    C = deletedStarComponent infiniteP5Join (m, 4) (notMem_closedStar_four_one m) := by
  obtain ⟨⟨⟨n, j⟩, hnj⟩, rfl⟩ := C.exists_rep
  obtain ⟨rfl, hj4, h1, h2⟩ := (notMem_closedStar_infiniteP5Join_iff m n 4 j).mp hnj
  rw [deletedStarComponent_def]
  fin_cases j
  · exact ConnectedComponent.sound (Adj.reachable (by simp [deletedStar_adj]))
  · rfl
  · exact ConnectedComponent.sound (Adj.reachable (by simp [deletedStar_adj]))
  · exact absurd rfl h2
  · exact absurd rfl hj4

private lemma subsingleton_deletedStarComponent_ne_two (m : ℕ) {i : Fin 5} (hi : i ≠ 2) :
    Subsingleton (deletedStar infiniteP5Join (m, i)).ConnectedComponent := by
  constructor
  intro C₁ C₂
  fin_cases i
  · exact (deletedStarComponent_zero_eq m C₁).trans (deletedStarComponent_zero_eq m C₂).symm
  · exact (deletedStarComponent_one_eq m C₁).trans (deletedStarComponent_one_eq m C₂).symm
  · exact absurd rfl hi
  · exact (deletedStarComponent_three_eq m C₁).trans (deletedStarComponent_three_eq m C₂).symm
  · exact (deletedStarComponent_four_eq m C₁).trans (deletedStarComponent_four_eq m C₂).symm

private lemma nonempty_deletedStarComponent_ne_two (m : ℕ) {i : Fin 5} (hi : i ≠ 2) :
    Nonempty (deletedStar infiniteP5Join (m, i)).ConnectedComponent := by
  fin_cases i
  · exact ⟨deletedStarComponent infiniteP5Join (m, 0) (notMem_closedStar_zero_three m)⟩
  · exact ⟨deletedStarComponent infiniteP5Join (m, 1) (notMem_closedStar_one_three m)⟩
  · exact absurd rfl hi
  · exact ⟨deletedStarComponent infiniteP5Join (m, 3) (notMem_closedStar_three_one m)⟩
  · exact ⟨deletedStarComponent infiniteP5Join (m, 4) (notMem_closedStar_four_one m)⟩

private def compTwoZero (m : ℕ) : (deletedStar infiniteP5Join (m, 2)).ConnectedComponent :=
  deletedStarComponent infiniteP5Join (m, 2) (notMem_closedStar_two_zero m)

private def compTwoFour (m : ℕ) : (deletedStar infiniteP5Join (m, 2)).ConnectedComponent :=
  deletedStarComponent infiniteP5Join (m, 2) (notMem_closedStar_two_four m)

private lemma deletedStar_two_eq_bot (m : ℕ) :
    deletedStar infiniteP5Join (m, 2) = ⊥ := by
  ext ⟨⟨n₁, j₁⟩, h₁⟩ ⟨⟨n₂, j₂⟩, h₂⟩
  obtain ⟨hn₁, hj₁, h₁a, h₁b⟩ := (notMem_closedStar_infiniteP5Join_iff m n₁ 2 j₁).mp h₁
  obtain ⟨hn₂, hj₂, h₂a, h₂b⟩ := (notMem_closedStar_infiniteP5Join_iff m n₂ 2 j₂).mp h₂
  subst hn₁; subst hn₂
  simp only [deletedStar_adj, infiniteP5Join_adj, bot_adj, iff_false]
  fin_cases j₁ <;> fin_cases j₂ <;> simp_all

private lemma deletedStarComponent_two_inj (m : ℕ)
    {x y : ((closedStar infiniteP5Join (m, 2))ᶜ : Set (ℕ × Fin 5))} :
    (deletedStar infiniteP5Join (m, 2)).connectedComponentMk x =
      (deletedStar infiniteP5Join (m, 2)).connectedComponentMk y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨p⟩ := ConnectedComponent.exact h
  cases p with
  | nil => rfl
  | @cons _ z _ hxz _ =>
    exfalso
    have hbot : (deletedStar infiniteP5Join (m, 2)).Adj x z := hxz
    rw [deletedStar_two_eq_bot m] at hbot
    exact hbot

private lemma compTwoZero_ne_compTwoFour (m : ℕ) : compTwoZero m ≠ compTwoFour m := by
  intro h
  have hsub := (deletedStarComponent_two_inj m).mp h
  have hval : (0 : Fin 5) = 4 :=
    congrArg (fun x : ((closedStar infiniteP5Join (m, 2))ᶜ : Set (ℕ × Fin 5)) ↦ x.val.2) hsub
  exact absurd hval (by decide)

private lemma deletedStarComponent_two_eq_or (m : ℕ)
    (C : (deletedStar infiniteP5Join (m, 2)).ConnectedComponent) :
    C = compTwoZero m ∨ C = compTwoFour m := by
  obtain ⟨⟨⟨n, j⟩, hnj⟩, rfl⟩ := C.exists_rep
  obtain ⟨rfl, hj2, h1, h2⟩ := (notMem_closedStar_infiniteP5Join_iff m n 2 j).mp hnj
  fin_cases j
  · exact Or.inl rfl
  · exact absurd rfl h2
  · exact absurd rfl hj2
  · exact absurd rfl h1
  · exact Or.inr rfl

private lemma deletedStarComponentSet_compTwoZero (m : ℕ) :
    deletedStarComponentSet infiniteP5Join (m, 2) (compTwoZero m) = {(m, (0 : Fin 5))} := by
  ext u
  simp only [mem_deletedStarComponentSet_iff, compTwoZero, deletedStarComponent_def,
    deletedStarComponent_two_inj, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, h⟩ ↦ congrArg Subtype.val h,
    fun h ↦ by subst h; exact ⟨notMem_closedStar_two_zero m, rfl⟩⟩

private lemma deletedStarComponentSet_compTwoFour (m : ℕ) :
    deletedStarComponentSet infiniteP5Join (m, 2) (compTwoFour m) = {(m, (4 : Fin 5))} := by
  ext u
  simp only [mem_deletedStarComponentSet_iff, compTwoFour, deletedStarComponent_def,
    deletedStarComponent_two_inj, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, h⟩ ↦ congrArg Subtype.val h,
    fun h ↦ by subst h; exact ⟨notMem_closedStar_two_four m, rfl⟩⟩

private lemma not_exists_deletedStarComponentSet_eq_two (m : ℕ)
    {A B : (deletedStar infiniteP5Join (m, 2)).ConnectedComponent} (hne : A ≠ B) :
    ¬ ∃ b ∈ deletedStarComponentSet infiniteP5Join (m, 2) B,
        ∃ C : (deletedStar infiniteP5Join b).ConnectedComponent,
          deletedStarComponentSet infiniteP5Join b C =
            deletedStarComponentSet infiniteP5Join (m, 2) A := by
  rintro ⟨b, hb, C, hC⟩
  rcases deletedStarComponent_two_eq_or m A with rfl | rfl <;>
    rcases deletedStarComponent_two_eq_or m B with rfl | rfl
  · exact hne rfl
  · rw [deletedStarComponentSet_compTwoFour, Set.mem_singleton_iff] at hb
    subst hb
    have hmem : (m, (1 : Fin 5)) ∈ deletedStarComponentSet infiniteP5Join (m, 4) C := by
      rw [deletedStarComponent_four_eq m C]
      exact mem_deletedStarComponentSet_self infiniteP5Join (m, 4)
        (notMem_closedStar_four_one m)
    rw [hC, deletedStarComponentSet_compTwoZero, Set.mem_singleton_iff] at hmem
    have h10 : (1 : Fin 5) = 0 := congrArg Prod.snd hmem
    exact absurd h10 (by decide)
  · rw [deletedStarComponentSet_compTwoZero, Set.mem_singleton_iff] at hb
    subst hb
    have hmem : (m, (3 : Fin 5)) ∈ deletedStarComponentSet infiniteP5Join (m, 0) C := by
      rw [deletedStarComponent_zero_eq m C]
      exact mem_deletedStarComponentSet_self infiniteP5Join (m, 0)
        (notMem_closedStar_zero_three m)
    rw [hC, deletedStarComponentSet_compTwoFour, Set.mem_singleton_iff] at hmem
    have h34 : (3 : Fin 5) = 4 := congrArg Prod.snd hmem
    exact absurd h34 (by decide)
  · exact hne rfl

private lemma supportGraph_infiniteP5Join_eq_bot (v : ℕ × Fin 5) :
    supportGraph infiniteP5Join v = ⊥ := by
  rcases v with ⟨m, i⟩
  ext A B
  simp only [bot_adj, iff_false]
  by_cases hi : i = 2
  · subst hi
    rintro ⟨hne, h₁ | h₂⟩
    · exact not_exists_deletedStarComponentSet_eq_two m hne h₁
    · exact not_exists_deletedStarComponentSet_eq_two m hne.symm h₂
  · intro hadj
    have _ : Subsingleton (deletedStar infiniteP5Join (m, i)).ConnectedComponent :=
      subsingleton_deletedStarComponent_ne_two m hi
    exact hadj.ne (Subsingleton.elim A B)

/-- Every support graph `supportGraph infiniteP5Join v` has no edges and is therefore acyclic. -/
theorem isAcyclic_supportGraph_infiniteP5Join (v : ℕ × Fin 5) :
    (supportGraph infiniteP5Join v).IsAcyclic := by
  rw [supportGraph_infiniteP5Join_eq_bot v]
  intro A p hp
  cases p with
  | nil => exact hp.ne_nil rfl
  | cons hadj _ => exact hadj

private lemma isEmpty_supportGraph_edgeSet_infiniteP5Join (v : ℕ × Fin 5) :
    IsEmpty (supportGraph infiniteP5Join v).edgeSet :=
  ⟨fun ⟨e, he⟩ ↦ by
    rw [supportGraph_infiniteP5Join_eq_bot v] at he
    induction e using Sym2.ind with
    | _ A B => exact he⟩

private lemma supportGraphComponentCount_infiniteP5Join_ne_two (m : ℕ) {i : Fin 5} (hi : i ≠ 2) :
    supportGraphComponentCount infiniteP5Join (m, i) = 1 := by
  have _ : Subsingleton (deletedStar infiniteP5Join (m, i)).ConnectedComponent :=
    subsingleton_deletedStarComponent_ne_two m hi
  obtain ⟨c₀⟩ := nonempty_deletedStarComponent_ne_two m hi
  let _ : Unique (deletedStar infiniteP5Join (m, i)).ConnectedComponent :=
    { default := c₀, uniq := fun a ↦ Subsingleton.elim a c₀ }
  exact supportGraphComponentCount_eq_one_of_unique infiniteP5Join (m, i)

private lemma supportGraph_two_connectedComponent_inj (m : ℕ)
    {A B : (deletedStar infiniteP5Join (m, 2)).ConnectedComponent} :
    (supportGraph infiniteP5Join (m, 2)).connectedComponentMk A =
      (supportGraph infiniteP5Join (m, 2)).connectedComponentMk B ↔ A = B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨p⟩ := ConnectedComponent.exact h
  cases p with
  | nil => rfl
  | @cons _ z _ hxz _ =>
    exfalso
    have hbot : (supportGraph infiniteP5Join (m, 2)).Adj A z := hxz
    rw [supportGraph_infiniteP5Join_eq_bot] at hbot
    exact hbot

private lemma supportGraphComponentCount_infiniteP5Join_two (m : ℕ) :
    supportGraphComponentCount infiniteP5Join (m, 2) = 2 := by
  classical
  let e : (supportGraph infiniteP5Join (m, 2)).ConnectedComponent ≃ Bool :=
    { toFun := fun C ↦
        Quot.lift (fun A ↦ if A = compTwoZero m then false else true)
          (fun A B h ↦ by
            have hab : A = B := (supportGraph_two_connectedComponent_inj m).mp
              (ConnectedComponent.sound h)
            subst hab; rfl) C
      invFun := fun b ↦
        (supportGraph infiniteP5Join (m, 2)).connectedComponentMk
          (if b then compTwoFour m else compTwoZero m)
      left_inv := fun C ↦ by
        obtain ⟨A, rfl⟩ := C.exists_rep
        rcases deletedStarComponent_two_eq_or m A with rfl | rfl
        · change (supportGraph infiniteP5Join (m, 2)).connectedComponentMk
            (if (if compTwoZero m = compTwoZero m then false else true)
              then compTwoFour m else compTwoZero m) =
            (supportGraph infiniteP5Join (m, 2)).connectedComponentMk (compTwoZero m)
          simp
        · change (supportGraph infiniteP5Join (m, 2)).connectedComponentMk
            (if (if compTwoFour m = compTwoZero m then false else true)
              then compTwoFour m else compTwoZero m) =
            (supportGraph infiniteP5Join (m, 2)).connectedComponentMk (compTwoFour m)
          simp [Ne.symm (compTwoZero_ne_compTwoFour m)]
      right_inv := fun b ↦ by
        cases b
        · change (if compTwoZero m = compTwoZero m then false else true) = false
          simp
        · change (if compTwoFour m = compTwoZero m then false else true) = true
          simp [Ne.symm (compTwoZero_ne_compTwoFour m)] }
  rw [supportGraphComponentCount_def, Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_bool]

/-- The Day--Wade graph of `infiniteP5Join` is isomorphic to the countably infinite complete graph
`(⊤ : SimpleGraph ℕ)` (one Type II vertex `β_0^(m, 2)` per fiber `m : ℕ`, and no Type I
vertices). -/
noncomputable def dayWadeGraphInfiniteP5JoinEquivTopNat :
    dayWadeGraph infiniteP5Join ≃g (⊤ : SimpleGraph ℕ) where
  toFun
    | .typeI v e => (isEmpty_supportGraph_edgeSet_infiniteP5Join v).elim e
    | .typeII v _ => v.1
  invFun m :=
    .typeII (m, 2) ⟨0, by rw [supportGraphComponentCount_infiniteP5Join_two m]; decide⟩
  left_inv x := by
    rcases x with ⟨v, e⟩ | ⟨⟨m, i⟩, k⟩
    · exact (isEmpty_supportGraph_edgeSet_infiniteP5Join v).elim e
    · by_cases hi : i = 2
      · subst hi
        have hk : k.val = 0 := by
          have hlt : k.val < supportGraphComponentCount infiniteP5Join (m, 2) - 1 := k.isLt
          have hc := supportGraphComponentCount_infiniteP5Join_two m
          omega
        change DayWadeVertex.typeII (m, 2) _ = DayWadeVertex.typeII (m, 2) k
        congr 1
        exact Fin.ext hk.symm
      · exfalso
        have hlt : k.val < supportGraphComponentCount infiniteP5Join (m, i) - 1 := k.isLt
        have hc := supportGraphComponentCount_infiniteP5Join_ne_two m hi
        omega
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    rcases x with ⟨v, e⟩ | ⟨⟨m₁, i₁⟩, k₁⟩
    · exact (isEmpty_supportGraph_edgeSet_infiniteP5Join v).elim e
    · rcases y with ⟨w, f⟩ | ⟨⟨m₂, i₂⟩, k₂⟩
      · exact (isEmpty_supportGraph_edgeSet_infiniteP5Join w).elim f
      · simp only [top_adj, dayWadeGraph_adj_typeII_left, ne_eq, not_iff_not]
        constructor
        · intro hm
          have hm12 : m₁ = m₂ := hm
          subst hm12
          have hi₁ : i₁ = 2 := by
            by_contra hne
            have hlt : k₁.val < supportGraphComponentCount infiniteP5Join (m₁, i₁) - 1 := k₁.isLt
            have hc := supportGraphComponentCount_infiniteP5Join_ne_two m₁ hne
            omega
          have hi₂ : i₂ = 2 := by
            by_contra hne
            have hlt : k₂.val < supportGraphComponentCount infiniteP5Join (m₁, i₂) - 1 := k₂.isLt
            have hc := supportGraphComponentCount_infiniteP5Join_ne_two m₁ hne
            omega
          subst hi₁; subst hi₂
          have hk₁ : k₁.val = 0 := by
            have hlt : k₁.val < supportGraphComponentCount infiniteP5Join (m₁, 2) - 1 := k₁.isLt
            have hc := supportGraphComponentCount_infiniteP5Join_two m₁
            omega
          have hk₂ : k₂.val = 0 := by
            have hlt : k₂.val < supportGraphComponentCount infiniteP5Join (m₁, 2) - 1 := k₂.isLt
            have hc := supportGraphComponentCount_infiniteP5Join_two m₁
            omega
          congr 1
          exact Fin.ext (hk₁.trans hk₂.symm)
        · intro h
          cases h
          rfl

/-- Since `dayWadeGraph infiniteP5Join ≃g (⊤ : SimpleGraph ℕ)`, its right-angled Artin group
`A(Θ(Γ_∞)) ≃* ℤ^(ℕ)` is countable. -/
theorem countable_dayWade_raag_infiniteP5Join :
    Countable (dayWadeGraph infiniteP5Join).RightAngledArtinGroup := by
  let e : (dayWadeGraph infiniteP5Join).RightAngledArtinGroup ≃* Multiplicative (ℕ →₀ ℤ) :=
    (mapEquiv dayWadeGraphInfiniteP5JoinEquivTopNat).trans
      SimpleGraph.completeRightAngledArtinEquiv
  have hfinset : Countable (Finset (ℕ × ℤ)) :=
    (show Function.Surjective (List.toFinset : List (ℕ × ℤ) → Finset (ℕ × ℤ)) from
      fun s ↦ ⟨s.toList, s.toList_toFinset⟩).countable
  have hfinsupp : Countable (ℕ →₀ ℤ) := (Finsupp.graph_injective ℕ ℤ).countable
  have hmul : Countable (Multiplicative (ℕ →₀ ℤ)) :=
    Countable.of_equiv (ℕ →₀ ℤ) Multiplicative.ofAdd
  exact Countable.of_equiv _ e.symm.toEquiv

private noncomputable def infiniteP5JoinGenMap (f : ℕ → ℤ) (v : ℕ × Fin 5) :
    infiniteP5Join.RightAngledArtinGroup :=
  if v.2 = 0 then
    infiniteP5Join.raagGen (v.1, 2) ^ f v.1 * infiniteP5Join.raagGen v *
      (infiniteP5Join.raagGen (v.1, 2) ^ f v.1)⁻¹
  else
    infiniteP5Join.raagGen v

private lemma commute_infiniteP5JoinGenMap_zero_ne (f : ℕ → ℤ) {u v : ℕ × Fin 5}
    (hadj : infiniteP5Join.Adj u v) (hu : u.2 = 0) (hv : v.2 ≠ 0) :
    Commute (infiniteP5JoinGenMap f u) (infiniteP5JoinGenMap f v) := by
  have hadj2 : infiniteP5Join.Adj (u.1, 2) v := by
    rcases hadj with hne | ⟨heq, h1 | h2⟩
    · exact Or.inl hne
    · rw [hu] at h1
      exact Or.inr ⟨heq, Or.inr (by change v.2.val + 1 = 2; omega)⟩
    · rw [hu] at h2
      omega
  have hc1 : Commute (infiniteP5Join.raagGen (u.1, 2) ^ f u.1) (infiniteP5Join.raagGen v) :=
    (infiniteP5Join.commute_raagGen_of_adj hadj2).zpow_left (f u.1)
  have hc2 : Commute (infiniteP5Join.raagGen u) (infiniteP5Join.raagGen v) :=
    infiniteP5Join.commute_raagGen_of_adj hadj
  simpa only [infiniteP5JoinGenMap, hu, hv, ↓reduceIte] using
    (hc1.mul_left hc2).mul_left hc1.inv_left

private lemma commute_infiniteP5JoinGenMap (f : ℕ → ℤ) {u v : ℕ × Fin 5}
    (hadj : infiniteP5Join.Adj u v) :
    Commute (infiniteP5JoinGenMap f u) (infiniteP5JoinGenMap f v) := by
  by_cases hu : u.2 = 0
  · by_cases hv : v.2 = 0
    · have hne : u.1 ≠ v.1 := by
        rcases hadj with hne | ⟨_, h1 | h2⟩
        · exact hne
        · rw [hu, hv] at h1; omega
        · rw [hu, hv] at h2; omega
      have h_u2_v2 : Commute (infiniteP5Join.raagGen (u.1, 2) ^ f u.1)
          (infiniteP5Join.raagGen (v.1, 2) ^ f v.1) :=
        ((infiniteP5Join.commute_raagGen_of_adj
          (u := (u.1, 2)) (v := (v.1, 2)) (Or.inl hne)).zpow_left _).zpow_right _
      have h_u2_v : Commute (infiniteP5Join.raagGen (u.1, 2) ^ f u.1)
          (infiniteP5Join.raagGen v) :=
        (infiniteP5Join.commute_raagGen_of_adj
          (u := (u.1, 2)) (v := v) (Or.inl hne)).zpow_left _
      have h_u_v2 : Commute (infiniteP5Join.raagGen u)
          (infiniteP5Join.raagGen (v.1, 2) ^ f v.1) :=
        (infiniteP5Join.commute_raagGen_of_adj
          (u := u) (v := (v.1, 2)) (Or.inl hne)).zpow_right _
      have h_u_v : Commute (infiniteP5Join.raagGen u) (infiniteP5Join.raagGen v) :=
        infiniteP5Join.commute_raagGen_of_adj hadj
      have h_left_v2 : Commute
          (infiniteP5Join.raagGen (u.1, 2) ^ f u.1 * infiniteP5Join.raagGen u *
            (infiniteP5Join.raagGen (u.1, 2) ^ f u.1)⁻¹)
          (infiniteP5Join.raagGen (v.1, 2) ^ f v.1) :=
        (h_u2_v2.mul_left h_u_v2).mul_left h_u2_v2.inv_left
      have h_left_v : Commute
          (infiniteP5Join.raagGen (u.1, 2) ^ f u.1 * infiniteP5Join.raagGen u *
            (infiniteP5Join.raagGen (u.1, 2) ^ f u.1)⁻¹)
          (infiniteP5Join.raagGen v) :=
        (h_u2_v.mul_left h_u_v).mul_left h_u2_v.inv_left
      simpa only [infiniteP5JoinGenMap, hu, hv, ↓reduceIte] using
        (h_left_v2.mul_right h_left_v).mul_right h_left_v2.inv_right
    · exact commute_infiniteP5JoinGenMap_zero_ne f hadj hu hv
  · by_cases hv : v.2 = 0
    · exact (commute_infiniteP5JoinGenMap_zero_ne f hadj.symm hv hu).symm
    · simp only [infiniteP5JoinGenMap, hu, hv, ↓reduceIte]
      exact infiniteP5Join.commute_raagGen_of_adj hadj

private noncomputable def infiniteP5JoinEnd (f : ℕ → ℤ) :
    infiniteP5Join.RightAngledArtinGroup →* infiniteP5Join.RightAngledArtinGroup :=
  infiniteP5Join.raagLift (infiniteP5JoinGenMap f) (commute_infiniteP5JoinGenMap f)

private lemma infiniteP5JoinEnd_raagGen (f : ℕ → ℤ) (v : ℕ × Fin 5) :
    infiniteP5JoinEnd f (infiniteP5Join.raagGen v) = infiniteP5JoinGenMap f v :=
  infiniteP5Join.raagLift_raagGen _ _ v

private lemma infiniteP5JoinEnd_comp (f g : ℕ → ℤ) :
    (infiniteP5JoinEnd f).comp (infiniteP5JoinEnd g) = infiniteP5JoinEnd (f + g) := by
  refine infiniteP5Join.raag_hom_ext fun v ↦ ?_
  simp only [MonoidHom.comp_apply, infiniteP5JoinEnd_raagGen]
  by_cases hv : v.2 = 0
  · have h20 : ((2 : Fin 5) ≠ 0) := by decide
    simp only [infiniteP5JoinGenMap, hv, ↓reduceIte, map_mul, map_inv, map_zpow,
      infiniteP5JoinEnd_raagGen, h20, Pi.add_apply]
    have hadd : infiniteP5Join.raagGen (v.1, 2) ^ g v.1 *
        infiniteP5Join.raagGen (v.1, 2) ^ f v.1 =
        infiniteP5Join.raagGen (v.1, 2) ^ (f v.1 + g v.1) := by
      rw [← zpow_add, add_comm]
    have hinv : (infiniteP5Join.raagGen (v.1, 2) ^ f v.1)⁻¹ *
        (infiniteP5Join.raagGen (v.1, 2) ^ g v.1)⁻¹ =
        (infiniteP5Join.raagGen (v.1, 2) ^ (f v.1 + g v.1))⁻¹ := by
      rw [← mul_inv_rev, hadd]
    calc infiniteP5Join.raagGen (v.1, 2) ^ g v.1 *
          (infiniteP5Join.raagGen (v.1, 2) ^ f v.1 * infiniteP5Join.raagGen v *
            (infiniteP5Join.raagGen (v.1, 2) ^ f v.1)⁻¹) *
          (infiniteP5Join.raagGen (v.1, 2) ^ g v.1)⁻¹
        = (infiniteP5Join.raagGen (v.1, 2) ^ g v.1 * infiniteP5Join.raagGen (v.1, 2) ^ f v.1) *
          infiniteP5Join.raagGen v *
          ((infiniteP5Join.raagGen (v.1, 2) ^ f v.1)⁻¹ *
            (infiniteP5Join.raagGen (v.1, 2) ^ g v.1)⁻¹) := by group
      _ = infiniteP5Join.raagGen (v.1, 2) ^ (f v.1 + g v.1) * infiniteP5Join.raagGen v *
          (infiniteP5Join.raagGen (v.1, 2) ^ (f v.1 + g v.1))⁻¹ := by rw [hadd, hinv]
  · simp [infiniteP5JoinGenMap, hv, infiniteP5JoinEnd_raagGen]

private lemma infiniteP5JoinEnd_zero :
    infiniteP5JoinEnd 0 = MonoidHom.id infiniteP5Join.RightAngledArtinGroup := by
  refine infiniteP5Join.raag_hom_ext fun v ↦ ?_
  by_cases hv : v.2 = 0 <;> simp [infiniteP5JoinEnd_raagGen, infiniteP5JoinGenMap, hv]

private noncomputable def infiniteP5JoinAut (f : ℕ → ℤ) :
    MulAut infiniteP5Join.RightAngledArtinGroup :=
  MonoidHom.toMulEquiv (infiniteP5JoinEnd f) (infiniteP5JoinEnd (-f))
    (by rw [infiniteP5JoinEnd_comp, neg_add_cancel, infiniteP5JoinEnd_zero])
    (by rw [infiniteP5JoinEnd_comp, add_neg_cancel, infiniteP5JoinEnd_zero])

private lemma infiniteP5JoinAut_mem_psa (f : ℕ → ℤ) :
    infiniteP5JoinAut f ∈ pureSymmetricAutSubgroup infiniteP5Join := by
  intro v
  change ∃ g, infiniteP5JoinEnd f (infiniteP5Join.raagGen v) =
    g * infiniteP5Join.raagGen v * g⁻¹
  rw [infiniteP5JoinEnd_raagGen]
  by_cases hv : v.2 = 0
  · exact ⟨infiniteP5Join.raagGen (v.1, 2) ^ f v.1, by simp [infiniteP5JoinGenMap, hv]⟩
  · exact ⟨1, by simp [infiniteP5JoinGenMap, hv]⟩

private noncomputable def infiniteP5JoinPSO (f : ℕ → ℤ) :
    pureSymmetricOuterSubgroup infiniteP5Join :=
  ⟨MulAut.outAutMk infiniteP5Join.RightAngledArtinGroup (infiniteP5JoinAut f),
    outAutMk_mem_pureSymmetricOuterSubgroup_iff.mpr (infiniteP5JoinAut_mem_psa f)⟩

private noncomputable def coordProj (w : ℕ × Fin 5) :
    infiniteP5Join.RightAngledArtinGroup →* Multiplicative ℤ :=
  infiniteP5Join.raagLift (fun v ↦ if v = w then Multiplicative.ofAdd (1 : ℤ) else 1)
    (fun _ ↦ Commute.all _ _)

private lemma coordProj_raagGen_self (w : ℕ × Fin 5) :
    coordProj w (infiniteP5Join.raagGen w) = Multiplicative.ofAdd (1 : ℤ) :=
  (infiniteP5Join.raagLift_raagGen
    (fun v ↦ if v = w then Multiplicative.ofAdd (1 : ℤ) else 1)
    (fun _ ↦ Commute.all _ _) w).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)

private lemma coordProj_raagGen_of_ne {w v : ℕ × Fin 5} (h : v ≠ w) :
    coordProj w (infiniteP5Join.raagGen v) = 1 :=
  (infiniteP5Join.raagLift_raagGen
    (fun u ↦ if u = w then Multiplicative.ofAdd (1 : ℤ) else 1)
    (fun _ ↦ Commute.all _ _) v).trans (ite_eq_right_iff.mpr fun hvw ↦ absurd hvw h)

private lemma coordProj_eq_one_of_commute {w u : ℕ × Fin 5}
    {g : infiniteP5Join.RightAngledArtinGroup} (hcomm : Commute g (infiniteP5Join.raagGen u))
    (hw : w ∉ insert u (infiniteP5Join.neighborSet u)) :
    coordProj w g = 1 := by
  have hsub : (support g : Set (ℕ × Fin 5)) ⊆ insert u (infiniteP5Join.neighborSet u) :=
    commute_raagGen_right_iff.mp hcomm
  have hmem : g ∈ parabolicSubgroup infiniteP5Join (insert u (infiniteP5Join.neighborSet u)) :=
    mem_parabolicSubgroup_iff_support_subset.mpr hsub
  obtain ⟨y, rfl⟩ := mem_parabolicSubgroup_def.mp hmem
  have hcomp : (coordProj w).comp (induceHom infiniteP5Join
      (insert u (infiniteP5Join.neighborSet u))) = 1 := by
    refine (infiniteP5Join.induce (insert u (infiniteP5Join.neighborSet u))).raag_hom_ext fun z ↦ ?_
    have hne : z.val ≠ w := fun h ↦ hw (h ▸ z.property)
    simp [induceHom_raagGen, coordProj_raagGen_of_ne hne]
  exact congrArg (fun φ : _ →* Multiplicative ℤ ↦ φ y) hcomp

private lemma infiniteP5JoinPSO_injective : Function.Injective infiniteP5JoinPSO := by
  intro f₁ f₂ heq
  have hout : MulAut.outAutMk infiniteP5Join.RightAngledArtinGroup (infiniteP5JoinAut f₁) =
      MulAut.outAutMk infiniteP5Join.RightAngledArtinGroup (infiniteP5JoinAut f₂) :=
    congrArg Subtype.val heq
  obtain ⟨h, hh⟩ := (MulAut.outAutMk_eq_iff (G := infiniteP5Join.RightAngledArtinGroup)).mp hout
  funext m
  have hh4 : infiniteP5Join.raagGen (m, 4) = h * infiniteP5Join.raagGen (m, 4) * h⁻¹ := by
    simpa [infiniteP5JoinAut, infiniteP5JoinEnd_raagGen, infiniteP5JoinGenMap] using
      hh (infiniteP5Join.raagGen (m, 4))
  have hcomm4 : Commute h (infiniteP5Join.raagGen (m, 4)) := by
    rw [commute_iff_eq]
    calc h * infiniteP5Join.raagGen (m, 4)
        = (h * infiniteP5Join.raagGen (m, 4) * h⁻¹) * h := by group
      _ = infiniteP5Join.raagGen (m, 4) * h := by rw [← hh4]
  have hw4 : (m, (2 : Fin 5)) ∉ insert (m, (4 : Fin 5)) (infiniteP5Join.neighborSet (m, 4)) := by
    simp [infiniteP5Join_adj]
  have hproj_h : coordProj (m, 2) h = 1 := coordProj_eq_one_of_commute hcomm4 hw4
  have hh0 : infiniteP5Join.raagGen (m, 2) ^ f₂ m * infiniteP5Join.raagGen (m, 0) *
      (infiniteP5Join.raagGen (m, 2) ^ f₂ m)⁻¹ =
      h * (infiniteP5Join.raagGen (m, 2) ^ f₁ m * infiniteP5Join.raagGen (m, 0) *
        (infiniteP5Join.raagGen (m, 2) ^ f₁ m)⁻¹) * h⁻¹ := by
    simpa [infiniteP5JoinAut, infiniteP5JoinEnd_raagGen, infiniteP5JoinGenMap] using
      hh (infiniteP5Join.raagGen (m, 0))
  let g : infiniteP5Join.RightAngledArtinGroup :=
    (infiniteP5Join.raagGen (m, 2) ^ f₂ m)⁻¹ * h * infiniteP5Join.raagGen (m, 2) ^ f₁ m
  have hcomm0 : Commute g (infiniteP5Join.raagGen (m, 0)) := by
    rw [commute_iff_eq]
    have hmul := congrArg
      (fun x ↦ (infiniteP5Join.raagGen (m, 2) ^ f₂ m)⁻¹ * x * h *
        infiniteP5Join.raagGen (m, 2) ^ f₁ m) hh0
    have hlhs : (infiniteP5Join.raagGen (m, 2) ^ f₂ m)⁻¹ *
        (infiniteP5Join.raagGen (m, 2) ^ f₂ m * infiniteP5Join.raagGen (m, 0) *
          (infiniteP5Join.raagGen (m, 2) ^ f₂ m)⁻¹) * h *
        infiniteP5Join.raagGen (m, 2) ^ f₁ m =
        infiniteP5Join.raagGen (m, 0) * g := by
      dsimp only [g]; group
    have hrhs : (infiniteP5Join.raagGen (m, 2) ^ f₂ m)⁻¹ *
        (h * (infiniteP5Join.raagGen (m, 2) ^ f₁ m * infiniteP5Join.raagGen (m, 0) *
          (infiniteP5Join.raagGen (m, 2) ^ f₁ m)⁻¹) * h⁻¹) * h *
        infiniteP5Join.raagGen (m, 2) ^ f₁ m =
        g * infiniteP5Join.raagGen (m, 0) := by
      dsimp only [g]; group
    exact (hlhs.symm.trans (hmul.trans hrhs)).symm
  have hw0 : (m, (2 : Fin 5)) ∉ insert (m, (0 : Fin 5)) (infiniteP5Join.neighborSet (m, 0)) := by
    simp [infiniteP5Join_adj]
  have hproj_g : coordProj (m, 2) g = 1 := coordProj_eq_one_of_commute hcomm0 hw0
  have hcalc : coordProj (m, 2) g = Multiplicative.ofAdd (-f₂ m + f₁ m) := by
    dsimp only [g]
    rw [map_mul, map_mul, map_inv, map_zpow, map_zpow, hproj_h, mul_one, coordProj_raagGen_self,
      ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_neg, ← ofAdd_add]
    simp
  rw [hcalc] at hproj_g
  have hzero : -f₂ m + f₁ m = 0 := by
    have := congrArg Multiplicative.toAdd hproj_g
    simpa using this
  omega

/-- Because `ℤ^ℕ` embeds injectively into `PSO(A(infiniteP5Join))`, `PSO(A(infiniteP5Join))` is
uncountable. -/
theorem not_countable_pureSymmetricOuterSubgroup_infiniteP5Join :
    ¬ Countable (pureSymmetricOuterSubgroup infiniteP5Join) := by
  intro hcount
  classical
  let emb : Set ℕ → pureSymmetricOuterSubgroup infiniteP5Join :=
    fun S ↦ infiniteP5JoinPSO (fun m ↦ if m ∈ S then 1 else 0)
  have hemb : Function.Injective emb := by
    intro S₁ S₂ h
    have hf := infiniteP5JoinPSO_injective h
    ext m
    have hm := congrFun hf m
    by_cases h1 : m ∈ S₁ <;> by_cases h2 : m ∈ S₂ <;> simp [h1, h2] at hm ⊢
  have hset : Countable (Set ℕ) := hemb.countable
  obtain ⟨φ, hφ⟩ := Countable.exists_injective_nat (Set ℕ)
  exact Function.cantor_injective φ hφ

/-- Sharpness of the finiteness hypothesis in Day--Wade's theorem (proved under standard Lean
axioms): `infiniteP5Join` has every support graph acyclic, yet `PSO(A(infiniteP5Join))` is
uncountable and therefore not isomorphic to the countable group
`(dayWadeGraph infiniteP5Join).RightAngledArtinGroup`. -/
theorem isEmpty_pureSymmetricOuterSubgroup_infiniteP5Join_equiv_dayWade :
    IsEmpty (pureSymmetricOuterSubgroup infiniteP5Join ≃*
      (dayWadeGraph infiniteP5Join).RightAngledArtinGroup) :=
  ⟨fun e ↦ not_countable_pureSymmetricOuterSubgroup_infiniteP5Join
    (have _ : Countable (dayWadeGraph infiniteP5Join).RightAngledArtinGroup :=
      countable_dayWade_raag_infiniteP5Join
    Countable.of_equiv _ e.symm.toEquiv)⟩

end InfiniteP5JoinSharpness

end RightAngledArtinGroup

end SimpleGraph
