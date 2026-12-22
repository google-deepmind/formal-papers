module

public import PaperLib.KnotTheory.BraidWord.Planarity
public import PaperLib.KnotTheory.PDCode.LinkingNumber.Basic
public import PaperLib.KnotTheory.PDCode.RegularIsotopy

import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Circle.Component

/-!
# Regular-Isotopy and Reidemeister Invariance of Component Self-Writhe and Linking Numbers

Component-bijection transport of component self-writhe, over-crossing linking numbers, doubled
symmetric linking numbers, off-diagonal linking multisets, total self-writhe, and doubled total
linking number across all elementary oriented regular and Reidemeister moves, together with virtual
chiral asymmetry and odd doubled linking on `TauCeti.OrientedPDCode.nonplanarOneCrossing`.

## Main declarations

- `TauCeti.OrientedPDCode.totalSelfWrithe_adjoinCircle`, `totalSelfWrithe_relabel`,
  `totalSelfWrithe_rotateCrossing`, `totalSelfWrithe_insertClasp`,
  `totalSelfWrithe_insertCircleClasp`, `totalSelfWrithe_adjoinTwoCircleClasp`,
  `totalSelfWrithe_reidemeisterThree`.
- `TauCeti.OrientedPDCode.IsRegularMove` / `RegularEquiv`:
  `exists_componentEquiv_componentWrithe_and_overLinkingNumber`, `totalSelfWrithe_eq`.
- `TauCeti.OrientedPDCode.IsReidemeisterMove.exists_componentEquiv_overLinkingNumber`,
  `TauCeti.OrientedPDCode.IsReidemeisterMove.doubledTotalLinkingNumber_eq`,
  `TauCeti.OrientedPDCode.ReidemeisterEquiv.exists_componentEquiv_overLinkingNumber`,
  `TauCeti.OrientedPDCode.ReidemeisterEquiv.doubledTotalLinkingNumber_eq`,
  `TauCeti.OrientedPDCode.ReidemeisterEquiv.overLinkingMultiset_eq`,
  `TauCeti.OrientedPDCode.ReidemeisterEquiv.doubledLinkingMultiset_eq`.
- `TauCeti.OrientedPDCode.nonplanarOneCrossingOverComponent`,
  `TauCeti.OrientedPDCode.nonplanarOneCrossingUnderComponent`,
  `TauCeti.OrientedPDCode.nonplanarOneCrossingOverComponent_ne_underComponent`,
  `TauCeti.OrientedPDCode.overLinkingNumber_nonplanarOneCrossing_over_under`,
  `TauCeti.OrientedPDCode.overLinkingNumber_nonplanarOneCrossing_under_over`,
  `TauCeti.OrientedPDCode.doubledTotalLinkingNumber_nonplanarOneCrossing`,
  `TauCeti.OrientedPDCode.not_reidemeisterEquiv_nonplanarOneCrossing_mirror`,
  `TauCeti.OrientedPDCode.not_reidemeisterEquiv_nonplanarOneCrossing_unlink`.
-/

public section
open scoped Finset
namespace TauCeti
open Equiv Equiv.Perm PDCode
namespace OrientedPDCode

/-! ### Component bijections, Reidemeister invariance, and regular-isotopy transport -/
section Invariance
variable {n m : ℕ}
private theorem ite_congr_left {P Q : Prop} [Decidable P] [Decidable Q] (hPQ : P ↔ Q) {a b : ℤ}
    (hab : a = b) : (if P then a else 0) = if Q then b else 0 := by
  by_cases hQ : Q <;> [rw [ite_eq_left (hPQ.mpr hQ), ite_eq_left hQ, hab];
    rw [ite_eq_right (mt hPQ.mp hQ), ite_eq_right hQ]]

private theorem hEdge_eq_map {D : OrientedPDCode n} {E : OrientedPDCode m}
    (β : D.Component → E.Component) (g : Fin (4 * n) → Fin (4 * m))
    (hori : ∀ x, E.orientation (g x) = D.orientation x)
    (hedge : ∀ x, E.edgePair.val (g x) = g (D.edgePair.val x))
    (hout : ∀ x : {x // D.orientation x = true},
      β (D.componentOfOutgoing x) = E.componentOfOutgoing ⟨g x.val, (hori x.val).trans x.property⟩)
    (h : Fin (4 * n)) : E.componentOfHalfEdge (g h) = β (D.componentOfHalfEdge h) := by
  cases ho : D.orientation h
  · rw [componentOfHalfEdge_of_orientation_false E ((hori h).trans ho),
      componentOfHalfEdge_of_orientation_false D ho, hout]; exact congrArg _ (Subtype.ext (hedge h))
  · rw [componentOfHalfEdge_of_orientation_true E ((hori h).trans ho),
      componentOfHalfEdge_of_orientation_true D ho, hout ⟨h, ho⟩]

private theorem ou_eq_of_crossing {D : OrientedPDCode n} {E : OrientedPDCode m}
    (β : D.Component → E.Component) (i : Fin n) (j : Fin m) (hp : E.overPair j = D.overPair i)
    (h01 : ∀ s, s = 0 ∨ s = 1 →
      E.componentOfHalfEdge (E.crossing j s) = β (D.componentOfHalfEdge (D.crossing i s))) :
    E.overComponent j = β (D.overComponent i) ∧ E.underComponent j = β (D.underComponent i) :=
  ⟨by rw [overComponent_eq_crossing, overComponent_eq_crossing, hp]
      exact h01 _ (by cases D.overPair i <;> simp),
   by rw [underComponent_eq_crossing, underComponent_eq_crossing, hp]
      exact h01 _ (by cases D.overPair i <;> simp)⟩

private abbrev PreservesWL {D : OrientedPDCode n} {E : OrientedPDCode m}
    (β : D.Component ≃ E.Component) : Prop := (∀ K, E.componentWrithe (β K) = D.componentWrithe K) ∧
  ∀ K L, E.overLinkingNumber (β K) (β L) = D.overLinkingNumber K L

private noncomputable def collapseMap {D : OrientedPDCode n} {E : OrientedPDCode m}
    (f : Fin (4 * m) → D.Component) (ht : ∀ x, f (E.crossingTurn x) = f x)
    (he : ∀ x, f (E.edgePair.val x) = f x)
    (iso : Fin E.crossinglessComponentCount → D.Component) : E.Component → D.Component :=
  Sum.elim (Quotient.lift (s := SameCycle.setoid E.componentPermOutgoing) (fun x ↦ f x.val)
    fun _ _ (hxy : E.componentPermOutgoing.SameCycle _ _) ↦
      SameCycle.apply_eq_of_apply_eq (f := fun z ↦ f z.val) hxy fun z ↦ by
        have hz : (E.componentPermOutgoing z).val = E.toPDCode.componentPerm z.val := by simp
        rw [hz, componentPerm_apply, ht, he]) iso

private theorem collapseMap_hEdge {D : OrientedPDCode n} {E : OrientedPDCode m}
    (f : Fin (4 * m) → D.Component) (ht : ∀ x, f (E.crossingTurn x) = f x)
    (he : ∀ x, f (E.edgePair.val x) = f x) (iso : Fin E.crossinglessComponentCount → D.Component)
    (x : Fin (4 * m)) : collapseMap f ht he iso (E.componentOfHalfEdge x) = f x := by
  cases ho : E.orientation x <;> simp [collapseMap, ho, componentOfOutgoing_def, he]

private noncomputable def collapseEquiv {D : OrientedPDCode n} {E : OrientedPDCode m}
    (hc : E.toPDCode.componentCount = D.toPDCode.componentCount) (f : Fin (4 * m) → D.Component)
    (ht : ∀ x, f (E.crossingTurn x) = f x) (he : ∀ x, f (E.edgePair.val x) = f x)
    (iso : Fin E.crossinglessComponentCount → D.Component)
    (hs : Function.Surjective (collapseMap f ht he iso)) : D.Component ≃ E.Component :=
  (Equiv.ofBijective _ ((Nat.bijective_iff_surjective_and_card _).mpr
    ⟨hs, by rw [card_component, card_component, hc]⟩)).symm

private theorem collapseEquiv_symm_hEdge {D : OrientedPDCode n} {E : OrientedPDCode m}
    (hc : E.toPDCode.componentCount = D.toPDCode.componentCount) (f : Fin (4 * m) → D.Component)
    (ht : ∀ x, f (E.crossingTurn x) = f x) (he : ∀ x, f (E.edgePair.val x) = f x)
    (iso : Fin E.crossinglessComponentCount → D.Component)
    (hs : Function.Surjective (collapseMap f ht he iso)) (x : Fin (4 * m)) :
    (collapseEquiv hc f ht he iso hs).symm (E.componentOfHalfEdge x) = f x :=
  collapseMap_hEdge f ht he iso x

private theorem preservesWL_of_crossingEquiv {D : OrientedPDCode n} {E : OrientedPDCode m}
    (β : D.Component ≃ E.Component) (σ : Fin n ≃ Fin m)
    (hcomp : ∀ i, E.overComponent (σ i) = β (D.overComponent i) ∧
      E.underComponent (σ i) = β (D.underComponent i))
    (hsign : ∀ i, E.crossingSign (σ i) = D.crossingSign i) : PreservesWL β :=
  ⟨fun K ↦ by rw [componentWrithe_def, componentWrithe_def, ← σ.sum_comp]
              exact Finset.sum_congr rfl fun i _ ↦
                ite_congr_left (by simp [(hcomp i).1, (hcomp i).2]) (hsign i),
   fun K L ↦ by by_cases hKL : K = L; · subst hKL; simp
                rw [overLinkingNumber_of_ne (β.injective.ne hKL), overLinkingNumber_of_ne hKL,
                  ← σ.sum_comp]
                exact Finset.sum_congr rfl fun i _ ↦
                  ite_congr_left (by simp [(hcomp i).1, (hcomp i).2]) (hsign i)⟩

private theorem preservesWL_of_cancelling_pair {D : OrientedPDCode n} {E : OrientedPDCode (n + 2)}
    (β : D.Component ≃ E.Component)
    (hold : ∀ i : Fin n, E.overComponent i.castSucc.castSucc = β (D.overComponent i) ∧
      E.underComponent i.castSucc.castSucc = β (D.underComponent i))
    (hsign_old : ∀ i : Fin n, E.crossingSign i.castSucc.castSucc = D.crossingSign i)
    (hover_new : E.overComponent (Fin.last (n + 1)) = E.overComponent (Fin.last n).castSucc)
    (hunder_new : E.underComponent (Fin.last (n + 1)) = E.underComponent (Fin.last n).castSucc)
    (hsign_new : E.crossingSign (Fin.last (n + 1)) = -E.crossingSign (Fin.last n).castSucc) :
    PreservesWL β := by
  have hpair (P₁ P₂ : Prop) [Decidable P₁] [Decidable P₂] (s₁ s₂ : ℤ) (hP : P₂ ↔ P₁)
      (hs : s₂ = -s₁) : (if P₁ then s₁ else 0) + (if P₂ then s₂ else 0) = 0 := by
    by_cases h1 : P₁ <;> [rw [ite_eq_left h1, ite_eq_left (hP.mpr h1), hs];
      rw [ite_eq_right h1, ite_eq_right (mt hP.mp h1)]] <;> omega
  exact ⟨fun K ↦ by
    rw [componentWrithe_def, componentWrithe_def, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      add_assoc, hpair _ _ _ _ (by rw [hover_new, hunder_new]) hsign_new, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦
      ite_congr_left (by simp [(hold i).1, (hold i).2]) (hsign_old i), fun K L ↦ by
    by_cases hKL : K = L; · subst hKL; simp
    rw [overLinkingNumber_of_ne (β.injective.ne hKL), overLinkingNumber_of_ne hKL,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc,
      hpair _ _ _ _ (by rw [hover_new, hunder_new]) hsign_new, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦
      ite_congr_left (by simp [(hold i).1, (hold i).2]) (hsign_old i)⟩

private theorem exists_equiv_relabel (D : OrientedPDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) : ∃ β : D.Component ≃ (D.relabel half cross).Component, PreservesWL β :=
  have hcomp (x : Fin (4 * n)) : (D.relabel half cross).componentOfHalfEdge (half x) =
      D.relabelComponentEquiv half cross (D.componentOfHalfEdge x) :=
    hEdge_eq_map _ half (fun _ ↦ by simp) (fun _ ↦ by simp)
      (fun z ↦ (D.relabelComponentEquiv_componentOfOutgoing half cross z).trans
        (congrArg _ (Subtype.ext (by simp)))) x
  ⟨D.relabelComponentEquiv half cross, preservesWL_of_crossingEquiv _ cross
    (fun i ↦ ou_eq_of_crossing _ i (cross i) (by simp) fun s _ ↦ by
      rw [relabel_toPDCode, crossing_relabel, Equiv.symm_apply_apply, hcomp]) (fun _ ↦ by simp)⟩

private theorem exists_equiv_rotateCrossing (D : OrientedPDCode n) (i : Fin n) :
    ∃ β : D.Component ≃ (D.rotateCrossing i).Component, PreservesWL β := by
  let β := D.componentEquiv (D.rotateCrossing i) ((Equiv.refl _).subtypeEquiv fun _ ↦ by simp)
    (by apply Equiv.ext; intro x; apply Subtype.ext; simp [Equiv.subtypeEquiv]) (finCongr (by simp))
  have hcomp (h : Fin (4 * n)) : (D.rotateCrossing i).componentOfHalfEdge h =
      β (D.componentOfHalfEdge h) := hEdge_eq_map β id (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun z ↦ (D.componentEquiv_componentOfOutgoing _ _ _ _ z).trans
      (congrArg _ (Subtype.ext (by simp [Equiv.subtypeEquiv])))) h
  have hslot (j : Fin n) (s₀ s₁ : Fin 4) (h0 : s₀ = 0 ∧ s₁ = 1 ∨ s₀ = 1 ∧ s₁ = 0) :
      D.componentOfHalfEdge ((D.rotateCrossing i).crossing j
        (if (D.rotateCrossing i).overPair j then s₁ else s₀)) =
      D.componentOfHalfEdge (D.crossing j (if D.overPair j then s₁ else s₀)) := by
    by_cases hj : j = i; swap; · simp [hj]
    subst hj; simp only [toPDCode_rotateCrossing, rotateCrossing_overPair_self, crossing_apply,
      rotateCrossing_crossing_self]
    have hopp : D.componentOfHalfEdge (D.halfEdge (crossingSlotEquiv n (j, 2))) =
        D.componentOfHalfEdge (D.halfEdge (crossingSlotEquiv n (j, 0))) := by
      simpa [oppositeCrossingSlot_apply] using
        D.componentOfHalfEdge_crossing_oppositeCrossingSlot j 0
    rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases D.overPair j <;> simp [hopp]
  exact ⟨β, preservesWL_of_crossingEquiv β (Equiv.refl _) (fun j ↦
    ⟨by rw [Equiv.refl_apply, overComponent_eq_crossing, overComponent_eq_crossing, hcomp,
          hslot j 0 1 (.inl ⟨rfl, rfl⟩)],
     by rw [Equiv.refl_apply, underComponent_eq_crossing, underComponent_eq_crossing, hcomp,
          hslot j 1 0 (.inr ⟨rfl, rfl⟩)]⟩) (fun _ ↦ by simp)⟩

private theorem overLinkingNumber_of_self_crossing {D : OrientedPDCode n}
    {E : OrientedPDCode (n + 1)} (β : D.Component ≃ E.Component)
    (hold : ∀ i : Fin n, E.overComponent i.castSucc = β (D.overComponent i) ∧
      E.underComponent i.castSucc = β (D.underComponent i))
    (hsign_old : ∀ i : Fin n, E.crossingSign i.castSucc = D.crossingSign i)
    (hself : E.overComponent (Fin.last n) = E.underComponent (Fin.last n)) (K L : D.Component) :
    E.overLinkingNumber (β K) (β L) = D.overLinkingNumber K L := by
  by_cases hKL : K = L; · subst hKL; simp
  rw [overLinkingNumber_of_ne (β.injective.ne hKL), overLinkingNumber_of_ne hKL,
    Fin.sum_univ_castSucc,
    ite_eq_right (fun ⟨h1, h2⟩ ↦ β.injective.ne hKL ((h1.symm.trans hself).trans h2)), add_zero]
  exact Finset.sum_congr rfl fun i _ ↦
    ite_congr_left (by simp [(hold i).1, (hold i).2]) (hsign_old i)

private theorem exists_equiv_reidemeisterOne (D : OrientedPDCode n) (h : Fin (4 * n)) (b : Bool) :
    ∃ β : D.Component ≃ (D.reidemeisterOne h b).Component,
      ∀ K L, (D.reidemeisterOne h b).overLinkingNumber (β K) (β L) = D.overLinkingNumber K L := by
  let E := D.reidemeisterOne h b; let f : Fin (4 * (n + 1)) → D.Component :=
    Sum.elim D.componentOfHalfEdge (fun _ ↦ D.componentOfHalfEdge h) ∘ (halfEdgeSuccEquiv n).symm
  have ht (x : Fin (4 * (n + 1))) : f (E.crossingTurn x) = f x := by
    rw [show E.toPDCode = D.toPDCode.reidemeisterOne h b by simp [E],
      crossingTurn_eq_permCongr_sumCongr (reidemeisterOne_halfEdge D.toPDCode h b)]
    obtain ⟨y | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective x <;> simp [f]
  have he (x : Fin (4 * (n + 1))) : f (E.edgePair.val x) = f x := by
    obtain ⟨y | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective x
    · by_cases hy : y = h; · subst hy; simp [f, E]
      by_cases hy' : y = D.edgePair.val h; · subst hy'; simp [f, E]
      simp [f, E, D.toPDCode.reidemeisterOne_edgePair_inl_of_ne h b hy hy']
    · fin_cases s <;> simp [f, E]
  have hs : Function.Surjective (collapseMap (E := E) f ht he fun i ↦ Sum.inr (Fin.cast
      (by simp [E]) i)) := fun c ↦ by
    rcases D.component_cases c with ⟨x, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨E.componentOfHalfEdge (halfEdgeSuccEquiv n (.inl x.val)),
        by rw [collapseMap_hEdge]; simp [f, x.property]⟩
    · exact ⟨Sum.inr (Fin.cast (by simp [E]) i), by simp [collapseMap]⟩
  let β := collapseEquiv (by simp [E, componentCount_eq]) f ht he _ hs
  have hold (i : Fin n) (s : Fin 4) : E.componentOfHalfEdge (E.crossing i.castSucc s) =
      β (D.componentOfHalfEdge (D.crossing i s)) := by
    rw [← Equiv.symm_apply_eq, collapseEquiv_symm_hEdge, crossing_apply]
    simp [E, f, crossing_apply]
  have hlast (s : Fin 4) : E.componentOfHalfEdge (E.crossing (Fin.last n) s) =
      β (D.componentOfHalfEdge h) := by
    rw [← Equiv.symm_apply_eq, collapseEquiv_symm_hEdge, crossing_apply]; simp [E, f]
  exact ⟨β, overLinkingNumber_of_self_crossing β
    (fun i ↦ ou_eq_of_crossing β i i.castSucc (by simp [E]) fun s _ ↦ hold i s)
    (D.crossingSign_reidemeisterOne_castSucc h b)
    (by rw [overComponent_eq_crossing, underComponent_eq_crossing, hlast, hlast])⟩

private theorem overLinkingNumber_adjoinKink (D : OrientedPDCode n) (o b : Bool)
    (K L : (D.adjoinCircle o).Component) :
    (D.adjoinKink o b).overLinkingNumber (D.adjoinKinkComponentEquiv o b K)
      (D.adjoinKinkComponentEquiv o b L) = (D.adjoinCircle o).overLinkingNumber K L := by
  let C := D.adjoinCircle o; let E := D.adjoinKink o b; let β := D.adjoinKinkComponentEquiv o b
  have hinl (x : Fin (4 * n)) : E.componentOfHalfEdge (halfEdgeSuccEquiv n (.inl x)) =
      β (C.componentOfHalfEdge x) := hEdge_eq_map (D := C) (E := E) β
    (fun y ↦ halfEdgeSuccEquiv n (.inl y)) (fun _ ↦ by simp [C, E]) (fun _ ↦ by simp [C, E])
    (fun z ↦ D.adjoinKinkComponentEquiv_componentOfOutgoing o b ⟨z.val, by simpa [C] using
        z.property⟩) x
  have hinr (s : Fin 4) : E.componentOfHalfEdge (halfEdgeSuccEquiv n (.inr s)) =
      β (Sum.inr (Fin.cast (by simp) (Fin.last D.crossinglessComponentCount))) := by
    rw [← Equiv.symm_apply_eq]; cases ho : E.orientation (halfEdgeSuccEquiv n (.inr s))
    · have he_ori : E.orientation (E.edgePair.val (halfEdgeSuccEquiv n (.inr s))) = true := by
        rw [orientation_edgePair, ho]; rfl
      have he : E.edgePair.val (halfEdgeSuccEquiv n (.inr s)) =
          halfEdgeSuccEquiv n (.inr (slotSmoothing true s)) := by simp [E]
      rw [componentOfHalfEdge_of_orientation_false _ ho,
        show (⟨_, he_ori⟩ : {x // E.orientation x = true}) = ⟨_, he ▸ he_ori⟩ from Subtype.ext he,
        adjoinKinkComponentEquiv_symm_componentOfOutgoing_inr]
    · rw [componentOfHalfEdge_of_orientation_true _ ho,
        adjoinKinkComponentEquiv_symm_componentOfOutgoing_inr]
  exact overLinkingNumber_of_self_crossing β
    (fun i ↦ ou_eq_of_crossing β i i.castSucc (by simp) fun s _ ↦ by
      rw [show E.crossing i.castSucc s = halfEdgeSuccEquiv n (.inl (C.crossing i s)) by
        simp [C, E, crossing_apply], hinl]) (fun _ ↦ by simp)
    (by rw [overComponent_eq_crossing, underComponent_eq_crossing]
        simp only [E, toPDCode_adjoinKink, adjoinKink_crossing_last, hinr]) K L

private def claspSlotMap {α : Type*} (old : Fin (4 * n) → α) (c₁ c₂ : α)
    (x : Fin (4 * (n + 2))) : α := match (halfEdgeSuccEquiv (n + 1)).symm x with
  | .inl y => match (halfEdgeSuccEquiv n).symm y with
    | .inl z => old z | .inr s => if s = 0 ∨ s = 2 then c₁ else c₂
  | .inr s => if s = 1 ∨ s = 3 then c₁ else c₂

private theorem exists_clasp_equiv (C : OrientedPDCode n) (E : OrientedPDCode (n + 2)) (b : Bool)
    (hc : E.toPDCode.componentCount = C.toPDCode.componentCount) (c₁ c₂ : C.Component)
    (iso : Fin E.crossinglessComponentCount → C.Component)
    (hold : ∀ (i : Fin n) s, E.crossing i.castSucc.castSucc s =
      halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl (C.crossing i s)))))
    (h1 : ∀ s, E.crossing (Fin.last n).castSucc s =
      halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inr s))))
    (h2 : ∀ s, E.crossing (Fin.last (n + 1)) s = halfEdgeSuccEquiv (n + 1) (.inr s))
    (hedge : ∀ x, claspSlotMap C.componentOfHalfEdge c₁ c₂ (E.edgePair.val x) =
      claspSlotMap C.componentOfHalfEdge c₁ c₂ x)
    (hp_old : ∀ i : Fin n, E.overPair i.castSucc.castSucc = C.overPair i)
    (hp_new : E.overPair (Fin.last n).castSucc = b ∧ E.overPair (Fin.last (n + 1)) = !b)
    (hsign_old : ∀ i : Fin n, E.crossingSign i.castSucc.castSucc = C.crossingSign i)
    (hsign_new : E.crossingSign (Fin.last (n + 1)) = -E.crossingSign (Fin.last n).castSucc)
    (hiso : ∀ i : Fin C.crossinglessComponentCount,
      Sum.inr i = c₁ ∨ Sum.inr i = c₂ ∨ ∃ j, iso j = Sum.inr i) :
    ∃ β : C.Component ≃ E.Component, PreservesWL β := by
  have ht (x : Fin (4 * (n + 2))) :
      claspSlotMap C.componentOfHalfEdge c₁ c₂ (E.crossingTurn x) =
      claspSlotMap C.componentOfHalfEdge c₁ c₂ x := by
    obtain ⟨⟨i, s⟩, rfl⟩ := ((crossingSlotEquiv (n + 2)).trans E.halfEdge).surjective x
    simp only [Equiv.trans_apply, crossingTurn_crossing]; rw [← crossing_apply]
    induction i using Fin.lastCases with
    | last => rw [h2, h2]; fin_cases s <;> simp [claspSlotMap, oppositeCrossingSlot_apply]
    | cast i => induction i using Fin.lastCases with
      | last => rw [h1, h1]; fin_cases s <;> simp [claspSlotMap, oppositeCrossingSlot_apply]
      | cast i => rw [hold, hold]; simp [claspSlotMap, crossing_apply]
  have hs : Function.Surjective (collapseMap (claspSlotMap C.componentOfHalfEdge c₁ c₂) ht hedge
      iso) := fun c ↦ by
    rcases C.component_cases c with ⟨x, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨E.componentOfHalfEdge
        (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl x.val)))),
        by rw [collapseMap_hEdge]; simp [claspSlotMap, x.property]⟩
    · rcases hiso i with hc1 | hc2 | ⟨j, hj⟩
      · exact ⟨E.componentOfHalfEdge (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n
          (.inr 0)))), by rw [collapseMap_hEdge]; simp [claspSlotMap, hc1]⟩
      · exact ⟨E.componentOfHalfEdge (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n
          (.inr 1)))), by rw [collapseMap_hEdge]; simp [claspSlotMap, hc2]⟩
      · exact ⟨Sum.inr j, by simpa [collapseMap] using hj⟩
  let β := collapseEquiv hc _ ht hedge iso hs
  have hnew (s₀ s₁ : Fin 4) (h01 : s₀ = 0 ∧ s₁ = 1 ∨ s₀ = 1 ∧ s₁ = 0) :
      E.componentOfHalfEdge (E.crossing (Fin.last (n + 1))
        (if E.overPair (Fin.last (n + 1)) then s₁ else s₀)) =
      E.componentOfHalfEdge (E.crossing (Fin.last n).castSucc
        (if E.overPair (Fin.last n).castSucc then s₁ else s₀)) := by
    apply β.symm.injective
    rw [hp_new.2, hp_new.1, h2, h1, collapseEquiv_symm_hEdge, collapseEquiv_symm_hEdge]
    rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases b <;> simp [claspSlotMap]
  exact ⟨β, preservesWL_of_cancelling_pair β
    (fun i ↦ ou_eq_of_crossing β i i.castSucc.castSucc (hp_old i) fun s _ ↦ by
      rw [← Equiv.symm_apply_eq, hold, collapseEquiv_symm_hEdge]; simp [claspSlotMap]) hsign_old
    (by rw [overComponent_eq_crossing, overComponent_eq_crossing]
        exact hnew 0 1 (.inl ⟨rfl, rfl⟩))
    (by rw [underComponent_eq_crossing, underComponent_eq_crossing]
        exact hnew 1 0 (.inr ⟨rfl, rfl⟩)) hsign_new⟩

private theorem exists_equiv_insertClasp (D : OrientedPDCode n) (p q : Fin (4 * n)) (b : Bool)
    (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) :
    ∃ β : D.Component ≃ (D.insertClasp p q b hqp hqe).Component, PreservesWL β :=
  exists_clasp_equiv D (D.insertClasp p q b hqp hqe) b (by simp [componentCount_eq])
    (D.componentOfHalfEdge p) (D.componentOfHalfEdge q) (fun i ↦ Sum.inr (Fin.cast (by simp) i))
    (fun _ _ ↦ by simp [crossing_apply]) (fun _ ↦ by simp [crossing_apply])
    (fun _ ↦ by simp [crossing_apply]) (fun x ↦ by
      obtain ⟨y | s, rfl⟩ := (halfEdgeSuccEquiv (n + 1)).surjective x
      · obtain ⟨z | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective y
        · by_cases hzp : z = p; · subst hzp; simp [claspSlotMap]
          by_cases hze : z = D.edgePair.val p; · subst hze; simp [claspSlotMap]
          by_cases hzq : z = q; · subst hzq; simp [claspSlotMap]
          by_cases hze' : z = D.edgePair.val q; · subst hze'; simp [claspSlotMap]
          simp [claspSlotMap,
            D.toPDCode.insertClasp_edgePair_inl_inl_of_ne p q b hqp hqe hzp hze hzq hze']
        · fin_cases s <;> simp [claspSlotMap]
      · fin_cases s <;> simp [claspSlotMap])
    (fun _ ↦ by simp) ⟨by simp, by simp⟩ (fun _ ↦ by simp)
    (D.crossingSign_insertClasp_last p q b hqp hqe)
    (fun i ↦ .inr (.inr ⟨Fin.cast (by simp) i, congrArg Sum.inr (Fin.ext (by simp))⟩))

private theorem exists_equiv_insertCircleClasp (D : OrientedPDCode n) (p : Fin (4 * n))
    (o b : Bool) : ∃ β : (D.adjoinCircle o).Component ≃ (D.insertCircleClasp p o b).Component,
      PreservesWL β :=
  exists_clasp_equiv (D.adjoinCircle o) (D.insertCircleClasp p o b) b (by simp)
  ((D.adjoinCircle o).componentOfHalfEdge p)
  (Sum.inr (Fin.cast (by simp) (Fin.last D.crossinglessComponentCount)))
  (fun i ↦ Sum.inr (Fin.cast (by simp) (Fin.cast (by simp) i :
    Fin D.crossinglessComponentCount).castSucc)) (fun _ _ ↦ by simp [crossing_apply])
  (fun _ ↦ by simp [crossing_apply]) (fun _ ↦ by simp [crossing_apply]) (fun x ↦ by
    obtain ⟨y | s, rfl⟩ := (halfEdgeSuccEquiv (n + 1)).surjective x
    · obtain ⟨z | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective y
      · by_cases hzp : z = p; · subst hzp; simp [claspSlotMap]
        by_cases hze : z = D.edgePair.val p
        · subst hze
          simpa [claspSlotMap] using ((D.adjoinCircle o).componentOfHalfEdge_edgePair p).symm
        simp only [toPDCode_insertCircleClasp, D.toPDCode.insertCircleClasp_edgePair_old p b hzp
          hze, claspSlotMap, Equiv.symm_apply_apply]
        simpa using (D.adjoinCircle o).componentOfHalfEdge_edgePair z
      · rw [toPDCode_insertCircleClasp, D.toPDCode.insertCircleClasp_edgePair_first]
        fin_cases s <;> simp [claspSlotMap]
    · rw [toPDCode_insertCircleClasp, D.toPDCode.insertCircleClasp_edgePair_second]
      fin_cases s <;> simp [claspSlotMap]
      simpa using (D.adjoinCircle o).componentOfHalfEdge_edgePair p)
  (fun _ ↦ by simp) ⟨by simp, by simp⟩ (fun _ ↦ by simp)
  (D.crossingSign_insertCircleClasp_last p o b) (fun i ↦ by
    obtain ⟨j, rfl⟩ := (finCongr (by simp : D.crossinglessComponentCount + 1 =
      (D.adjoinCircle o).crossinglessComponentCount)).surjective i
    induction j using Fin.lastCases with
    | last => exact .inr (.inl rfl)
    | cast j => exact .inr (.inr ⟨Fin.cast (by simp) j, congrArg Sum.inr (Fin.ext (by simp))⟩))

private theorem exists_equiv_adjoinTwoCircleClasp (D : OrientedPDCode n) (o₁ o₂ b : Bool) :
    ∃ β : ((D.adjoinCircle o₁).adjoinCircle o₂).Component ≃
        (D.adjoinTwoCircleClasp o₁ o₂ b).Component, PreservesWL β := by
  have hc (i : Fin n) : i.castSucc.castSucc = Fin.castAdd 2 i := Fin.ext rfl
  have hl0 : (Fin.last n).castSucc = Fin.natAdd n (0 : Fin 2) := Fin.ext (by simp)
  have hl1 : Fin.last (n + 1) = Fin.natAdd n (1 : Fin 2) := Fin.ext (by simp)
  have hdu_inl (z : Fin (4 * n)) : disjointUnionHalfEdgeEquiv n 2 (.inl z) =
      halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl z))) := by
    obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective z
    rw [disjointUnionHalfEdgeEquiv_inl_crossingSlot, ← crossingSlotEquiv_succ_castSucc,
      ← crossingSlotEquiv_succ_castSucc]; rfl
  have hdu0 (s : Fin 4) : disjointUnionHalfEdgeEquiv n 2 (.inr (crossingSlotEquiv 2 (0, s))) =
      halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inr s))) := by
    rw [disjointUnionHalfEdgeEquiv_inr_crossingSlot, ← hl0, crossingSlotEquiv_succ_castSucc,
      crossingSlotEquiv_succ_last]
  have hdu1 (s : Fin 4) : disjointUnionHalfEdgeEquiv n 2 (.inr (crossingSlotEquiv 2 (1, s))) =
      halfEdgeSuccEquiv (n + 1) (.inr s) := by
    rw [disjointUnionHalfEdgeEquiv_inr_crossingSlot, ← hl1, crossingSlotEquiv_succ_last]
  exact exists_clasp_equiv ((D.adjoinCircle o₁).adjoinCircle o₂)
    (D.adjoinTwoCircleClasp o₁ o₂ b) b
    (by simp) (Sum.inr (Fin.cast (by simp) (Fin.last D.crossinglessComponentCount).castSucc))
    (Sum.inr (Fin.cast (by simp) (Fin.last (D.crossinglessComponentCount + 1))))
    (fun i ↦ Sum.inr (Fin.cast (by simp) (Fin.cast (by simp) i :
      Fin D.crossinglessComponentCount).castSucc.castSucc))
    (fun i s ↦ by rw [hc, toPDCode_adjoinTwoCircleClasp, PDCode.adjoinTwoCircleClasp_def,
      crossing_disjointUnion_castAdd, hdu_inl]; simp [crossing_apply])
    (fun s ↦ by rw [hl0, toPDCode_adjoinTwoCircleClasp, PDCode.adjoinTwoCircleClasp_def,
      crossing_disjointUnion_natAdd, crossing_apply, twoCircleClasp_halfEdge, Perm.one_apply, hdu0])
    (fun s ↦ by rw [hl1, toPDCode_adjoinTwoCircleClasp, PDCode.adjoinTwoCircleClasp_def,
      crossing_disjointUnion_natAdd, crossing_apply, twoCircleClasp_halfEdge, Perm.one_apply, hdu1])
    (fun x ↦ by rw [toPDCode_adjoinTwoCircleClasp, PDCode.adjoinTwoCircleClasp_def]
                obtain ⟨z | w, rfl⟩ := (disjointUnionHalfEdgeEquiv n 2).surjective x
                · rw [disjointUnion_edgePair_val, Equiv.permCongr_apply, Equiv.symm_apply_apply,
                    Perm.sumCongr_apply, Sum.map_inl, hdu_inl, hdu_inl]; simpa [claspSlotMap] using
                    ((D.adjoinCircle o₁).adjoinCircle o₂).componentOfHalfEdge_edgePair z
                · obtain ⟨⟨j, s⟩, rfl⟩ := (crossingSlotEquiv 2).surjective w
                  rw [disjointUnion_edgePair_val, twoCircleClasp_edgePair_val,
                    Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply, Sum.map_inr,
                    Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply,
                    Prod.map_apply, Fin.revPerm_apply, Fin.revPerm_apply]
                  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
                  · rw [show (0 : Fin 2).rev = 1 from rfl, hdu1, hdu0]
                    fin_cases s <;> simp [claspSlotMap, Fin.rev]
                  · rw [show (1 : Fin 2).rev = 0 from rfl, hdu0, hdu1]
                    fin_cases s <;> simp [claspSlotMap, Fin.rev])
    (fun i ↦ by rw [hc, adjoinTwoCircleClasp_def]; simp)
    ⟨by rw [hl0, adjoinTwoCircleClasp_def]; simp, by rw [hl1, adjoinTwoCircleClasp_def]; simp⟩
    (fun i ↦ by rw [hc, adjoinTwoCircleClasp_def]; simp)
    (by rw [hl1, hl0, adjoinTwoCircleClasp_def]; simp) (fun i ↦ by
      obtain ⟨j, rfl⟩ := (finCongr (by simp : D.crossinglessComponentCount + 1 + 1 =
        ((D.adjoinCircle o₁).adjoinCircle o₂).crossinglessComponentCount)).surjective i
      induction j using Fin.lastCases with
      | last => exact .inr (.inl rfl)
      | cast j => induction j using Fin.lastCases with
        | last => exact .inl rfl
        | cast j =>
          exact .inr (.inr ⟨Fin.cast (by simp) j, congrArg Sum.inr (Fin.ext (by simp))⟩))

private theorem exists_equiv_reidemeisterThree (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangleArcs c) :
    ∃ β : D.Component ≃ (D.reidemeisterThree c).Component, PreservesWL β := by
  let E := D.reidemeisterThree c; let β := D.componentEquiv E
    ((D.reidemeisterThreePerm c).subtypeEquiv
      fun x ↦ by rw [D.orientation_reidemeisterThree_reidemeisterThreePerm])
    (by apply Equiv.ext; intro x; apply Subtype.ext
        obtain ⟨y, rfl⟩ := ((D.reidemeisterThreePerm c).subtypeEquiv
          fun z ↦ by rw [D.orientation_reidemeisterThree_reidemeisterThreePerm]).surjective x
        simp [E, Equiv.subtypeEquiv, componentPerm_reidemeisterThree]) (finCongr (by simp [E]))
  have hperm (x : Fin (4 * n)) : E.componentOfHalfEdge (D.reidemeisterThreePerm c x) =
      β (D.componentOfHalfEdge x) := hEdge_eq_map β (D.reidemeisterThreePerm c)
    (D.orientation_reidemeisterThree_reidemeisterThreePerm c)
    (fun y ↦ by simpa [E] using D.toPDCode.reidemeisterThree_edgePair_transport c y)
    (fun z ↦ (D.componentEquiv_componentOfOutgoing _ _ _ _ z).trans
      (congrArg _ (Subtype.ext (by simp [Equiv.subtypeEquiv])))) x
  have hcross (i : Fin n) (s : Fin 4) (hs : s = 0 ∨ s = 1) : E.componentOfHalfEdge
      (E.crossing i s) = β (D.componentOfHalfEdge (D.crossing (Equiv.swap (c 0) (c 2) i) s)) := by
    by_cases hi : i ∈ Set.range c
    · obtain ⟨j, rfl⟩ := hi; rw [← c.injective.map_swap]
      obtain ⟨ha, hb, hc⟩ := (hasReidemeisterThreeTriangleArcs_iff D.toPDCode c).mp h
      have hopp (k : Fin 3) (t : Fin 4) : D.componentOfHalfEdge (D.crossing (c k)
          (oppositeCrossingSlot t)) = D.componentOfHalfEdge (D.crossing (c k) t) := by
        simp [crossing_apply]
      have h10 : D.componentOfHalfEdge (D.crossing (c 1) 0) = D.componentOfHalfEdge
          (D.crossing (c 0) 0) := by
        rw [← ha, componentOfHalfEdge_edgePair]; simpa [oppositeCrossingSlot_apply] using hopp 0 0
      have h20 : D.componentOfHalfEdge (D.crossing (c 2) 0) = D.componentOfHalfEdge
          (D.crossing (c 0) 1) := by rw [← hc, componentOfHalfEdge_edgePair]
      have h23 : D.componentOfHalfEdge (D.crossing (c 2) 3) = D.componentOfHalfEdge
          (D.crossing (c 2) 1) := by simpa [oppositeCrossingSlot_apply] using hopp 2 1
      have h21 : D.componentOfHalfEdge (D.crossing (c 2) 1) = D.componentOfHalfEdge
          (D.crossing (c 1) 1) := by rw [← h23, ← hb, componentOfHalfEdge_edgePair]
      rw [show E.crossing (c j) s = D.reidemeisterThreePerm c
        (D.crossing (c (reidemeisterThreeSlots.symm (j, s)).1)
          (reidemeisterThreeSlots.symm (j, s)).2) by
        rw [show E.toPDCode = D.toPDCode.reidemeisterThree c by simp [E],
          reidemeisterThree_crossing, reidemeisterThreePerm_apply_crossing,
          Equiv.apply_symm_apply], hperm]; congr 1
      rcases hs with rfl | rfl <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Equiv.swap_apply_left,
          Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0)
            (by decide : (1 : Fin 3) ≠ 2),
          reidemeisterThreeSlots_symm_apply, Matrix.cons_val, Matrix.cons_val_zero,
          Matrix.cons_val_one, h10, h20, h21]
      · simpa [oppositeCrossingSlot_apply] using hopp 0 1
      · exact (by simpa [oppositeCrossingSlot_apply] using hopp 2 0 :
          D.componentOfHalfEdge (D.crossing (c 2) 2) = _).trans h20
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h0 ↦ hi ⟨0, h0.symm⟩)
          (fun h2 ↦ hi ⟨2, h2.symm⟩),
        show E.toPDCode = D.toPDCode.reidemeisterThree c by simp [E], reidemeisterThree_crossing,
        ← D.toPDCode.reidemeisterThreePerm_crossing_of_notMem c hi, hperm,
        D.toPDCode.reidemeisterThreePerm_crossing_of_notMem c hi]
  exact ⟨β, preservesWL_of_crossingEquiv β (Equiv.swap (c 0) (c 2))
    (fun i ↦ ou_eq_of_crossing β i (Equiv.swap (c 0) (c 2) i) (by simp [E]) fun s hs ↦ by
      rw [hcross _ _ hs, Equiv.swap_apply_self])
    (fun i ↦ by
      simpa [E] using D.crossingSign_reidemeisterThree c h (Equiv.swap (c 0) (c 2) i))⟩

private theorem totalSelfWrithe_eq_of_equiv {D : OrientedPDCode n} {E : OrientedPDCode m}
    (β : D.Component ≃ E.Component)
    (hw : ∀ K, E.componentWrithe (β K) = D.componentWrithe K) :
    E.totalSelfWrithe = D.totalSelfWrithe := E.finsum_componentWrithe.symm.trans
  ((finsum_comp_equiv β).symm.trans ((finsum_congr hw).trans D.finsum_componentWrithe))

private theorem doubledTotalLinkingNumber_eq_of_equiv {D : OrientedPDCode n} {E : OrientedPDCode m}
    (β : D.Component ≃ E.Component)
    (hlk : ∀ K L, E.overLinkingNumber (β K) (β L) = D.overLinkingNumber K L) :
    E.doubledTotalLinkingNumber = D.doubledTotalLinkingNumber := by
  rw [← E.finsum_overLinkingNumber, ← D.finsum_overLinkingNumber, ← finsum_comp_equiv β]
  exact finsum_congr fun K ↦ (finsum_comp_equiv β).symm.trans (finsum_congr (hlk K))

/-- Adjoining a crossing-free circle leaves total self-writhe unchanged. -/
@[simp] theorem totalSelfWrithe_adjoinCircle (D : OrientedPDCode n) (o : Bool) :
    (D.adjoinCircle o).totalSelfWrithe = D.totalSelfWrithe := by
  let emb : D.Component ↪ (D.adjoinCircle o).Component :=
    ⟨Sum.map (((Equiv.refl _).subtypeEquiv fun _ ↦ by simp).sameCycleQuotientCongr
        (by apply Equiv.ext; intro x; apply Subtype.ext; simp [Equiv.subtypeEquiv]))
        (fun i ↦ Fin.cast (by simp) i.castSucc),
      Sum.map_injective.mpr ⟨Equiv.injective _, fun _ _ h ↦
        Fin.castSucc_inj.mp ((Fin.cast_injective _) h)⟩⟩
  have hcomp (h : Fin (4 * n)) : (D.adjoinCircle o).componentOfHalfEdge h =
      emb (D.componentOfHalfEdge h) := hEdge_eq_map emb id (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun z ↦ by simp [emb, componentOfOutgoing_def, Equiv.subtypeEquiv]) h
  rw [totalSelfWrithe_def, totalSelfWrithe_def]
  exact Finset.sum_congr rfl fun i _ ↦ ite_congr_left
    (by rw [overComponent_eq_crossing, overComponent_eq_crossing, underComponent_eq_crossing,
            underComponent_eq_crossing]; simp [crossing_apply, hcomp])
    (D.crossingSign_adjoinCircle o i)

/-- Relabelling half-edges and crossings preserves total self-writhe. -/
@[simp] theorem totalSelfWrithe_relabel (D : OrientedPDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) : (D.relabel half cross).totalSelfWrithe = D.totalSelfWrithe :=
  let ⟨β, hw, _⟩ := exists_equiv_relabel D half cross; totalSelfWrithe_eq_of_equiv β hw

/-- Rotating the starting slot of a crossing preserves total self-writhe. -/
@[simp] theorem totalSelfWrithe_rotateCrossing (D : OrientedPDCode n) (i : Fin n) :
    (D.rotateCrossing i).totalSelfWrithe = D.totalSelfWrithe :=
  let ⟨β, hw, _⟩ := exists_equiv_rotateCrossing D i; totalSelfWrithe_eq_of_equiv β hw

/-- Two-arc Reidemeister II clasp insertion preserves total self-writhe. -/
@[simp] theorem totalSelfWrithe_insertClasp (D : OrientedPDCode n) (p q : Fin (4 * n)) (b : Bool)
    (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) :
    (D.insertClasp p q b hqp hqe).totalSelfWrithe = D.totalSelfWrithe :=
  let ⟨β, hw, _⟩ := exists_equiv_insertClasp D p q b hqp hqe; totalSelfWrithe_eq_of_equiv β hw

/-- Circle-and-arc Reidemeister II clasp insertion preserves total self-writhe. -/
@[simp] theorem totalSelfWrithe_insertCircleClasp (D : OrientedPDCode n) (p : Fin (4 * n))
    (o b : Bool) : (D.insertCircleClasp p o b).totalSelfWrithe = D.totalSelfWrithe :=
  let ⟨β, hw, _⟩ := exists_equiv_insertCircleClasp D p o b
  (totalSelfWrithe_eq_of_equiv β hw).trans (totalSelfWrithe_adjoinCircle D o)

/-- Two-circle Reidemeister II clasp insertion preserves total self-writhe. -/
@[simp] theorem totalSelfWrithe_adjoinTwoCircleClasp (D : OrientedPDCode n) (o₁ o₂ b : Bool) :
    (D.adjoinTwoCircleClasp o₁ o₂ b).totalSelfWrithe = D.totalSelfWrithe :=
  let ⟨β, hw, _⟩ := exists_equiv_adjoinTwoCircleClasp D o₁ o₂ b
  (totalSelfWrithe_eq_of_equiv β hw).trans (((D.adjoinCircle o₁).totalSelfWrithe_adjoinCircle
    o₂).trans (D.totalSelfWrithe_adjoinCircle o₁))

/-- Performing a Reidemeister III triangle move preserves total self-writhe. -/
@[simp] theorem totalSelfWrithe_reidemeisterThree (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangleArcs c) :
    (D.reidemeisterThree c).totalSelfWrithe = D.totalSelfWrithe :=
  let ⟨β, hw, _⟩ := exists_equiv_reidemeisterThree D c h; totalSelfWrithe_eq_of_equiv β hw

/-- Every oriented regular move preserves self-writhes, over-linking, and doubled linking. -/
theorem IsRegularMove.exists_componentEquiv_componentWrithe_and_overLinkingNumber
    {x y : Σ n, OrientedPDCode n} (h : IsRegularMove x y) :
    ∃ β : x.2.Component ≃ y.2.Component,
      (∀ K, y.2.componentWrithe (β K) = x.2.componentWrithe K) ∧
      (∀ K L, y.2.overLinkingNumber (β K) (β L) = x.2.overLinkingNumber K L) ∧
      (∀ K L, y.2.doubledLinkingNumber (β K) (β L) = x.2.doubledLinkingNumber K L) := by
  have up {k l : ℕ} {D : OrientedPDCode k} {E : OrientedPDCode l}
      (hex : ∃ β : D.Component ≃ E.Component, PreservesWL β) :
      ∃ β : D.Component ≃ E.Component,
        (∀ K, E.componentWrithe (β K) = D.componentWrithe K) ∧
        (∀ K L, E.overLinkingNumber (β K) (β L) = D.overLinkingNumber K L) ∧
        ∀ K L, E.doubledLinkingNumber (β K) (β L) = D.doubledLinkingNumber K L :=
    let ⟨β, hw, hlk⟩ := hex
    ⟨β, hw, hlk, fun K L ↦ by
      rw [doubledLinkingNumber_def, doubledLinkingNumber_def, hlk, hlk]⟩
  exact h.elim
    (motive := fun x y ↦ ∃ β : x.2.Component ≃ y.2.Component,
      (∀ K, y.2.componentWrithe (β K) = x.2.componentWrithe K) ∧
      (∀ K L, y.2.overLinkingNumber (β K) (β L) = x.2.overLinkingNumber K L) ∧
      (∀ K L, y.2.doubledLinkingNumber (β K) (β L) = x.2.doubledLinkingNumber K L))
    (fun D half cross ↦ up (exists_equiv_relabel D half cross))
    (fun D i ↦ up (exists_equiv_rotateCrossing D i))
    (fun D p q b hqp hqe _ ↦ up (exists_equiv_insertClasp D p q b hqp hqe))
    (fun D p o b ↦ up (exists_equiv_insertCircleClasp D p o b))
    (fun D o₁ o₂ b ↦ up (exists_equiv_adjoinTwoCircleClasp D o₁ o₂ b))
    (fun D c htri ↦ up (exists_equiv_reidemeisterThree D c htri.arcs))

/-- Every elementary oriented regular move preserves `totalSelfWrithe`. -/
theorem IsRegularMove.totalSelfWrithe_eq {x y : Σ n, OrientedPDCode n} (h : IsRegularMove x y) :
    x.2.totalSelfWrithe = y.2.totalSelfWrithe :=
  let ⟨β, hw, _, _⟩ := h.exists_componentEquiv_componentWrithe_and_overLinkingNumber
  (totalSelfWrithe_eq_of_equiv β hw).symm

/-- Oriented regular isotopy preserves component self-writhes and pairwise linking numbers. -/
theorem RegularEquiv.exists_componentEquiv_componentWrithe_and_overLinkingNumber
    {D : OrientedPDCode n} {D' : OrientedPDCode m} (h : RegularEquiv D D') :
    ∃ β : D.Component ≃ D'.Component,
      (∀ K, D'.componentWrithe (β K) = D.componentWrithe K) ∧
      (∀ K L, D'.overLinkingNumber (β K) (β L) = D.overLinkingNumber K L) ∧
      (∀ K L, D'.doubledLinkingNumber (β K) (β L) = D.doubledLinkingNumber K L) :=
  h.induction (motive := fun x y ↦ ∃ β : x.2.Component ≃ y.2.Component,
      (∀ K, y.2.componentWrithe (β K) = x.2.componentWrithe K) ∧
      (∀ K L, y.2.overLinkingNumber (β K) (β L) = x.2.overLinkingNumber K L) ∧
      (∀ K L, y.2.doubledLinkingNumber (β K) (β L) = x.2.doubledLinkingNumber K L))
    (fun hm ↦ hm.exists_componentEquiv_componentWrithe_and_overLinkingNumber)
    (fun _ ↦ ⟨Equiv.refl _, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩)
    (fun _ ⟨β, hw, h1, h2⟩ ↦ ⟨β.symm, fun K ↦ by simpa using (hw (β.symm K)).symm,
      fun K L ↦ by simpa using (h1 (β.symm K) (β.symm L)).symm,
      fun K L ↦ by simpa using (h2 (β.symm K) (β.symm L)).symm⟩)
    (fun _ _ ⟨β₁, hw₁, h1₁, h2₁⟩ ⟨β₂, hw₂, h1₂, h2₂⟩ ↦
      ⟨β₁.trans β₂, fun K ↦ (hw₂ (β₁ K)).trans (hw₁ K),
        fun K L ↦ (h1₂ (β₁ K) (β₁ L)).trans (h1₁ K L),
        fun K L ↦ (h2₂ (β₁ K) (β₁ L)).trans (h2₁ K L)⟩)

/-- Oriented regular isotopy preserves `totalSelfWrithe`. -/
theorem RegularEquiv.totalSelfWrithe_eq {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (h : RegularEquiv D D') : D.totalSelfWrithe = D'.totalSelfWrithe :=
  RegularEquiv.eq_of_isRegularMove (fun x ↦ x.2.totalSelfWrithe)
    (fun _ _ hm ↦ hm.totalSelfWrithe_eq) h

/-- Every oriented Reidemeister move induces a component bijection preserving linking numbers. -/
theorem IsReidemeisterMove.exists_componentEquiv_overLinkingNumber
    {x y : Σ n, OrientedPDCode n} (h : IsReidemeisterMove x y) :
    ∃ β : x.2.Component ≃ y.2.Component, ∀ K L : x.2.Component,
      y.2.overLinkingNumber (β K) (β L) = x.2.overLinkingNumber K L ∧
      y.2.doubledLinkingNumber (β K) (β L) = x.2.doubledLinkingNumber K L := by
  by_cases hmod : x.1 ≡ y.1 [MOD 2]
  · obtain ⟨β, _, hlk, hdbl⟩ :=
      IsRegularMove.exists_componentEquiv_componentWrithe_and_overLinkingNumber
        ((isRegularMove_iff x y).mpr ⟨h, hmod⟩)
    exact ⟨β, fun K L ↦ ⟨hlk K L, hdbl K L⟩⟩
  · have up {k l : ℕ} {D : OrientedPDCode k} {E : OrientedPDCode l}
        (hex : ∃ β : D.Component ≃ E.Component,
          ∀ K L, E.overLinkingNumber (β K) (β L) = D.overLinkingNumber K L) :
        ∃ β : D.Component ≃ E.Component, ∀ K L,
          E.overLinkingNumber (β K) (β L) = D.overLinkingNumber K L ∧
          E.doubledLinkingNumber (β K) (β L) = D.doubledLinkingNumber K L :=
      let ⟨β, hlk⟩ := hex
      ⟨β, fun K L ↦ ⟨hlk K L, by
        rw [doubledLinkingNumber_def, doubledLinkingNumber_def, hlk, hlk]⟩⟩
    cases h with
    | reidemeisterOne D p b => exact up (exists_equiv_reidemeisterOne D p b)
    | adjoinKink D o b =>
      exact up ⟨D.adjoinKinkComponentEquiv o b, overLinkingNumber_adjoinKink D o b⟩
    | relabel _ _ cross =>
      obtain rfl : _ = _ := by simpa using Fintype.card_congr cross
      exact absurd .rfl hmod
    | rotateCrossing | reidemeisterThree => exact absurd .rfl hmod
    | insertClasp | insertCircleClasp | adjoinTwoCircleClasp =>
      exact absurd (Nat.add_mod_right _ 2).symm hmod

/-- Every elementary oriented Reidemeister move preserves `doubledTotalLinkingNumber`. -/
theorem IsReidemeisterMove.doubledTotalLinkingNumber_eq {x y : Σ n, OrientedPDCode n}
    (h : IsReidemeisterMove x y) : x.2.doubledTotalLinkingNumber = y.2.doubledTotalLinkingNumber :=
  let ⟨β, hlk⟩ := h.exists_componentEquiv_overLinkingNumber
  (doubledTotalLinkingNumber_eq_of_equiv β fun K L ↦ (hlk K L).1).symm

/-- `ReidemeisterEquiv D D'` induces a component bijection preserving linking numbers. -/
theorem ReidemeisterEquiv.exists_componentEquiv_overLinkingNumber
    {D : OrientedPDCode n} {D' : OrientedPDCode m} (h : ReidemeisterEquiv D D') :
    ∃ β : D.Component ≃ D'.Component, ∀ K L : D.Component,
      D'.overLinkingNumber (β K) (β L) = D.overLinkingNumber K L ∧
      D'.doubledLinkingNumber (β K) (β L) = D.doubledLinkingNumber K L :=
  h.induction (motive := fun x y ↦ ∃ β : x.2.Component ≃ y.2.Component, ∀ K L,
      y.2.overLinkingNumber (β K) (β L) = x.2.overLinkingNumber K L ∧
      y.2.doubledLinkingNumber (β K) (β L) = x.2.doubledLinkingNumber K L)
    (fun hm ↦ hm.exists_componentEquiv_overLinkingNumber)
    (fun _ ↦ ⟨Equiv.refl _, fun _ _ ↦ ⟨rfl, rfl⟩⟩)
    (fun _ ⟨β, hβ⟩ ↦ ⟨β.symm, fun K L ↦ by
      have hKL := hβ (β.symm K) (β.symm L); simp only [Equiv.apply_symm_apply] at hKL
      exact ⟨hKL.1.symm, hKL.2.symm⟩⟩)
    (fun _ _ ⟨β₁, hβ₁⟩ ⟨β₂, hβ₂⟩ ↦ ⟨β₁.trans β₂, fun K L ↦
      ⟨(hβ₂ (β₁ K) (β₁ L)).1.trans (hβ₁ K L).1,
        (hβ₂ (β₁ K) (β₁ L)).2.trans (hβ₁ K L).2⟩⟩)

/-- Reidemeister-equivalent oriented PD-codes have equal doubled total linking numbers. -/
theorem ReidemeisterEquiv.doubledTotalLinkingNumber_eq {D : OrientedPDCode n}
    {D' : OrientedPDCode m} (h : ReidemeisterEquiv D D') :
    D.doubledTotalLinkingNumber = D'.doubledTotalLinkingNumber :=
  ReidemeisterEquiv.eq_of_isReidemeisterMove (fun x ↦ x.2.doubledTotalLinkingNumber)
    (fun _ _ hm ↦ hm.doubledTotalLinkingNumber_eq) h

/-- Reidemeister-equivalent oriented PD-codes have equal off-diagonal over-linking multisets. -/
theorem ReidemeisterEquiv.overLinkingMultiset_eq {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (h : ReidemeisterEquiv D D') : D.overLinkingMultiset = D'.overLinkingMultiset :=
  let ⟨β, hβ⟩ := h.exists_componentEquiv_overLinkingNumber
  (overLinkingMultiset_eq_of_componentEquiv β fun K L ↦ (hβ K L).1).symm

/-- Reidemeister-equivalent oriented PD-codes have equal off-diagonal doubled linking multisets. -/
theorem ReidemeisterEquiv.doubledLinkingMultiset_eq {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (h : ReidemeisterEquiv D D') : D.doubledLinkingMultiset = D'.doubledLinkingMultiset :=
  let ⟨β, hβ⟩ := h.exists_componentEquiv_overLinkingNumber
  (doubledLinkingMultiset_eq_of_componentEquiv β fun K L ↦ (hβ K L).2).symm
end Invariance

/-! ### Virtual asymmetry and odd doubled linking on `nonplanarOneCrossing` -/
/-- The over-component of the unique crossing of `nonplanarOneCrossing`. -/
noncomputable def nonplanarOneCrossingOverComponent : nonplanarOneCrossing.Component :=
  nonplanarOneCrossing.overComponent 0

/-- Defining equation for `TauCeti.OrientedPDCode.nonplanarOneCrossingOverComponent`. -/
theorem nonplanarOneCrossingOverComponent_def :
    nonplanarOneCrossingOverComponent = nonplanarOneCrossing.overComponent 0 := (rfl)

/-- The under-component of the unique crossing of `nonplanarOneCrossing`. -/
noncomputable def nonplanarOneCrossingUnderComponent : nonplanarOneCrossing.Component :=
  nonplanarOneCrossing.underComponent 0

/-- Defining equation for `TauCeti.OrientedPDCode.nonplanarOneCrossingUnderComponent`. -/
theorem nonplanarOneCrossingUnderComponent_def :
    nonplanarOneCrossingUnderComponent = nonplanarOneCrossing.underComponent 0 := (rfl)

private theorem componentPermOutgoing_nonplanarOneCrossing :
    nonplanarOneCrossing.componentPermOutgoing = 1 := by
  apply Equiv.ext; intro x; apply Subtype.ext
  obtain ⟨⟨i, s⟩, hs⟩ := (crossingSlotEquiv 1).surjective x.val; cases Subsingleton.elim i 0
  have hx := x.property; rw [← hs, orientation_nonplanarOneCrossing] at hx
  have hval : (nonplanarOneCrossing.componentPermOutgoing x).val =
      nonplanarOneCrossing.toPDCode.componentPerm x.val :=
    congrArg Subtype.val (nonplanarOneCrossing.componentPermOutgoing_apply x)
  rw [hval, componentPerm_apply, ← hs, edgePair_nonplanarOneCrossing]
  have hturn := nonplanarOneCrossing.toPDCode.crossingTurn_crossing 0
    ((swap 0 2 * swap 1 3 : Perm (Fin 4)) s)
  rw [halfEdge_nonplanarOneCrossing, Perm.one_apply, crossing_apply,
    halfEdge_nonplanarOneCrossing, Perm.one_apply] at hturn
  rw [hturn, Perm.one_apply, ← hs]; congr 2; rcases of_decide_eq_true hx with rfl | rfl <;>
    rw [oppositeCrossingSlot_apply, Perm.mul_apply] <;> decide

private theorem crossingSign_nonplanarOneCrossing : nonplanarOneCrossing.crossingSign 0 = 1 := by
  rw [crossingSign_def, crossing_apply, crossing_apply, halfEdge_nonplanarOneCrossing,
    Perm.one_apply, Perm.one_apply, orientation_nonplanarOneCrossing,
    orientation_nonplanarOneCrossing, overPair_nonplanarOneCrossing]; decide

/-- The over- and under-strands of `nonplanarOneCrossing` lie in distinct link components. -/
theorem nonplanarOneCrossingOverComponent_ne_underComponent :
    nonplanarOneCrossingOverComponent ≠ nonplanarOneCrossingUnderComponent := by
  rw [nonplanarOneCrossingOverComponent_def, nonplanarOneCrossingUnderComponent_def,
    overComponent_eq_crossing, underComponent_eq_crossing, overPair_nonplanarOneCrossing,
    ite_eq_left rfl, ite_eq_left rfl, crossing_apply, crossing_apply,
    halfEdge_nonplanarOneCrossing, Perm.one_apply, Perm.one_apply]
  rw [componentOfHalfEdge_of_orientation_true _ (by rw [orientation_nonplanarOneCrossing]; decide),
    componentOfHalfEdge_of_orientation_false _ (by rw [orientation_nonplanarOneCrossing]; decide),
    ne_eq, componentOfOutgoing_eq_iff, componentPermOutgoing_nonplanarOneCrossing,
    sameCycle_one, Subtype.mk.injEq, edgePair_nonplanarOneCrossing,
    (crossingSlotEquiv 1).apply_eq_iff_eq]; decide

/-- On `nonplanarOneCrossing`, `overLinkingNumber` from over- to under-component equals `1`. -/
@[simp] theorem overLinkingNumber_nonplanarOneCrossing_over_under :
    nonplanarOneCrossing.overLinkingNumber nonplanarOneCrossingOverComponent
      nonplanarOneCrossingUnderComponent = 1 := by
  rw [overLinkingNumber_of_ne nonplanarOneCrossingOverComponent_ne_underComponent, Fin.sum_univ_one,
    ite_eq_left ⟨rfl, rfl⟩, crossingSign_nonplanarOneCrossing]

/-- On `nonplanarOneCrossing`, `overLinkingNumber` from under- to over-component equals `0`. -/
@[simp] theorem overLinkingNumber_nonplanarOneCrossing_under_over :
    nonplanarOneCrossing.overLinkingNumber nonplanarOneCrossingUnderComponent
      nonplanarOneCrossingOverComponent = 0 := by
  rw [overLinkingNumber_of_ne nonplanarOneCrossingOverComponent_ne_underComponent.symm,
    Fin.sum_univ_one,
    ite_eq_right fun h ↦ nonplanarOneCrossingOverComponent_ne_underComponent h.1]

/-- The doubled total linking number of `nonplanarOneCrossing` equals `1` (odd). -/
@[simp] theorem doubledTotalLinkingNumber_nonplanarOneCrossing :
    nonplanarOneCrossing.doubledTotalLinkingNumber = 1 := by
  rw [doubledTotalLinkingNumber_def, Fin.sum_univ_one, ← nonplanarOneCrossingOverComponent_def,
    ← nonplanarOneCrossingUnderComponent_def, ite_eq_left
      nonplanarOneCrossingOverComponent_ne_underComponent, crossingSign_nonplanarOneCrossing]

/-- `nonplanarOneCrossing` is chiral: it is not Reidemeister equivalent to its mirror image. -/
theorem not_reidemeisterEquiv_nonplanarOneCrossing_mirror :
    ¬ ReidemeisterEquiv nonplanarOneCrossing nonplanarOneCrossing.mirror := by
  intro h; have hlk := h.doubledTotalLinkingNumber_eq; simp at hlk

/-- `nonplanarOneCrossing` is not Reidemeister equivalent to any crossing-free unlink. -/
theorem not_reidemeisterEquiv_nonplanarOneCrossing_unlink (ms : Multiset Bool) :
    ¬ ReidemeisterEquiv nonplanarOneCrossing (unlink ms) := by
  intro h; have hlk := h.doubledTotalLinkingNumber_eq; simp at hlk
end OrientedPDCode
end TauCeti
