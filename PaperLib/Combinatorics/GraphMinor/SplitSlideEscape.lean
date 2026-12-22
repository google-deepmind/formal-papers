module

public import PaperLib.Combinatorics.GraphMinor.LinkCyclePeripheral
public import PaperLib.Combinatorics.GraphMinor.PlanarFaceInsert
public import PaperLib.Combinatorics.GraphMinor.VertexSplit
public import PaperLib.Combinatorics.HypergraphRegularity.BlowUpApplications
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import PaperLib.Combinatorics.GraphMinor.CyclicSplitEscape

/-!
# Incident Split Contractions and Cycle-Chord Minor Models

This module defines the vertex-sliding graph operation `splitSlide` obtained by contracting an
incident split edge in `SimpleGraph.fourSplit`, proves the degree-4 terminal escape lemmas on
cycle squares `cyclePowerGraph n 2` (`7 ≤ n`) and triangle-free cubic line graphs, and constructs
the `K₃,₃` minor obstruction in `splitSlide H v₀ P Q x₀` from any alternating quadruple along a
peripheral facial link cycle around `v₀`.

## References

* Linsong Wei, Yuqi Xu, Weihua Yang, Yunxia Zhang, *A characterization of 4-connected graphs
  with no $K_{3,3}+v$-minor*, arXiv:2310.12283 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics.GraphMinor

open _root_.SimpleGraph

/-! ### 1. Incident Split Contraction (`splitSlide`), Isomorphism Transport, and Terminal Bounds -/

section SplitSlideAndTerminal

variable {U V W : Type*}

/-- Graph on `U` obtained from `H.fourSplit v₀ A B` by contracting an incident split edge
`{x, 0}`. -/
def splitSlide (H : SimpleGraph U) (v₀ : U) (A B : Set U) (x : U) : SimpleGraph U where
  Adj u w :=
    u ≠ w ∧
      ((u = v₀ ∧ (w = x ∨ w ∈ B)) ∨
        (w = v₀ ∧ (u = x ∨ u ∈ B)) ∨
        (u ≠ v₀ ∧ w ≠ v₀ ∧ (H.Adj u w ∨ (u = x ∧ w ∈ A) ∨ (w = x ∧ u ∈ A))))
  symm := ⟨fun u w ⟨hne, h⟩ ↦ by
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨hu, hw⟩ | ⟨hw, hu⟩ | ⟨hu, hw, hadj | h1 | h2⟩
    · exact Or.inr (Or.inl ⟨hu, hw⟩)
    · exact Or.inl ⟨hw, hu⟩
    · exact Or.inr (Or.inr ⟨hw, hu, Or.inl hadj.symm⟩)
    · exact Or.inr (Or.inr ⟨hw, hu, Or.inr (Or.inr h1)⟩)
    · exact Or.inr (Or.inr ⟨hw, hu, Or.inr (Or.inl h2)⟩)⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp] lemma splitSlide_adj_iff {H : SimpleGraph U} {v₀ : U} {A B : Set U} {x u w : U} :
    (splitSlide H v₀ A B x).Adj u w ↔
      u ≠ w ∧
        ((u = v₀ ∧ (w = x ∨ w ∈ B)) ∨
          (w = v₀ ∧ (u = x ∨ u ∈ B)) ∨
          (u ≠ v₀ ∧ w ≠ v₀ ∧ (H.Adj u w ∨ (u = x ∧ w ∈ A) ∨ (w = x ∧ u ∈ A)))) := Iff.rfl

/-- Graph isomorphism between edge contractions induced by an isomorphism of the underlying
graphs. -/
noncomputable def isoContractEdge {G₁ : SimpleGraph U} {G₂ : SimpleGraph V}
    (φ : G₁ ≃g G₂) (u w : U) :
    G₁.contractEdge s(u, w) ≃g G₂.contractEdge s(φ u, φ w) := by
  let e₁ : Sym2 U := s(u, w)
  let e₂ : Sym2 V := s(φ u, φ w)
  have hrel : ∀ a b : U, (edgeSetoid e₁).r a b → (edgeSetoid e₂).r (φ a) (φ b) := fun a b hr ↦ by
    rw [edgeSetoid_rel_iff] at hr ⊢
    rcases hr with rfl | hpair
    · exact Or.inl rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr rfl
      · exact Or.inr Sym2.eq_swap
  have hrel_inv : ∀ a b : V, (edgeSetoid e₂).r a b → (edgeSetoid e₁).r (φ.symm a) (φ.symm b) :=
    fun a b hr ↦ by
      rw [edgeSetoid_rel_iff] at hr ⊢
      rcases hr with rfl | hpair
      · exact Or.inl rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [φ.symm_apply_apply, φ.symm_apply_apply]; exact Or.inr rfl
        · rw [φ.symm_apply_apply, φ.symm_apply_apply]; exact Or.inr Sym2.eq_swap
  refine
    { toFun := Quotient.lift (fun a ↦ contractProj e₂ (φ a))
        fun a b h ↦ contractProj_eq_iff.mpr (edgeSetoid_rel_iff.mp (hrel a b h))
      invFun := Quotient.lift (fun a ↦ contractProj e₁ (φ.symm a))
        fun a b h ↦ contractProj_eq_iff.mpr (edgeSetoid_rel_iff.mp (hrel_inv a b h))
      left_inv := Quotient.ind fun a ↦ by
        change contractProj e₁ (φ.symm (φ a)) = contractProj e₁ a
        rw [φ.symm_apply_apply]
      right_inv := Quotient.ind fun a ↦ by
        change contractProj e₂ (φ (φ.symm a)) = contractProj e₂ a
        rw [φ.apply_symm_apply]
      map_rel_iff' := fun {c₁ c₂} ↦ Quotient.ind₂ (fun a b ↦ ?_) c₁ c₂ }
  change (G₂.contractEdge e₂).Adj (contractProj e₂ (φ a)) (contractProj e₂ (φ b)) ↔
    (G₁.contractEdge e₁).Adj (contractProj e₁ a) (contractProj e₁ b)
  rw [contractEdge_adj_iff, contractEdge_adj_iff]
  have heq_iff : contractProj e₂ (φ a) = contractProj e₂ (φ b) ↔
      contractProj e₁ a = contractProj e₁ b :=
    ⟨fun h ↦ by
      have h' := hrel_inv (φ a) (φ b) (edgeSetoid_rel_iff.mpr (contractProj_eq_iff.mp h))
      simpa only [φ.symm_apply_apply] using contractProj_eq_iff.mpr (edgeSetoid_rel_iff.mp h'),
     fun h ↦ contractProj_eq_iff.mpr
      (edgeSetoid_rel_iff.mp (hrel a b (edgeSetoid_rel_iff.mpr (contractProj_eq_iff.mp h))))⟩
  refine ⟨fun ⟨hne, x₂, y₂, hxy, hx, hy⟩ ↦ ⟨mt heq_iff.mpr hne, φ.symm x₂, φ.symm y₂,
      φ.symm.map_rel_iff.mpr hxy, ?_, ?_⟩,
    fun ⟨hne, x₁, y₁, hxy, hx, hy⟩ ↦ ⟨mt heq_iff.mp hne, φ x₁, φ y₁,
      φ.map_rel_iff.mpr hxy,
      contractProj_eq_iff.mpr (edgeSetoid_rel_iff.mp
        (hrel _ _ (edgeSetoid_rel_iff.mpr (contractProj_eq_iff.mp hx)))),
      contractProj_eq_iff.mpr (edgeSetoid_rel_iff.mp
        (hrel _ _ (edgeSetoid_rel_iff.mpr (contractProj_eq_iff.mp hy))))⟩⟩
  · simpa only [φ.symm_apply_apply] using contractProj_eq_iff.mpr
      (edgeSetoid_rel_iff.mp (hrel_inv _ _ (edgeSetoid_rel_iff.mpr (contractProj_eq_iff.mp hx))))
  · simpa only [φ.symm_apply_apply] using contractProj_eq_iff.mpr
      (edgeSetoid_rel_iff.mp (hrel_inv _ _ (edgeSetoid_rel_iff.mpr (contractProj_eq_iff.mp hy))))

/-- Contracting the incident split edge `{.inl x, .inr false}` in `H.fourSplit v₀ A B` yields
`splitSlide H v₀ A B x`. -/
noncomputable def fourSplitIncidentContractIso {H : SimpleGraph U} {v₀ : U}
    {A B : Set U} {x : U} (hxv : x ≠ v₀) (_hxA : x ∈ A) :
    (H.fourSplit v₀ A B).contractEdge s(.inl ⟨x, hxv⟩, .inr false) ≃g
      splitSlide H v₀ A B x := by
  classical
  let xSub : {z : U // z ≠ v₀} := ⟨x, hxv⟩
  let e₀ : Sym2 ({z : U // z ≠ v₀} ⊕ Bool) := s(.inl xSub, .inr false)
  let col : ({z : U // z ≠ v₀} ⊕ Bool) → U := fun u ↦
    match u with
    | .inl z => z.val
    | .inr false => x
    | .inr true => v₀
  have hcol : ∀ u w, (edgeSetoid e₀).r u w → col u = col w := fun u w hr ↦ by
    rcases edgeSetoid_rel_iff.mp hr with rfl | hpair
    · rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  let liftU : U → ({z : U // z ≠ v₀} ⊕ Bool) := fun u ↦
    if hu : u = v₀ then .inr true else .inl ⟨u, hu⟩
  have hcol_lift : ∀ u : U, col (liftU u) = u := fun u ↦ by
    dsimp only [liftU]; split_ifs with hu
    · exact hu.symm
    · rfl
  have hproj_inr_false : contractProj e₀ (.inr false) = contractProj e₀ (.inl xSub) :=
    contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)
  have hproj_lift_col : ∀ u, contractProj e₀ (liftU (col u)) = contractProj e₀ u := fun u ↦ by
    rcases u with ⟨z, hz⟩ | (_ | _)
    · simp [col, liftU, hz]
    · simp only [col, liftU, hxv, ↓reduceDIte]
      exact hproj_inr_false.symm
    · simp [col, liftU]
  have hproj_eq_iff : ∀ u w, contractProj e₀ u = contractProj e₀ w ↔ col u = col w := by
    intro u w
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases contractProj_eq_iff.mp h with rfl | hpair
      · rfl
      · exact hcol u w (edgeSetoid_rel_iff.mpr (Or.inr hpair))
    · rw [← hproj_lift_col u, ← hproj_lift_col w, h]
  refine
    { toFun := Quotient.lift col hcol
      invFun := fun u ↦ contractProj e₀ (liftU u)
      left_inv := Quotient.ind fun u ↦ hproj_lift_col u
      right_inv := hcol_lift
      map_rel_iff' := fun {a b} ↦ Quotient.ind₂ (fun u₁ u₂ ↦ ?_) a b }
  change (splitSlide H v₀ A B x).Adj (col u₁) (col u₂) ↔
    ((H.fourSplit v₀ A B).contractEdge e₀).Adj (contractProj e₀ u₁) (contractProj e₀ u₂)
  rw [contractEdge_adj_iff, ne_eq, hproj_eq_iff, splitSlide_adj_iff]
  refine ⟨fun ⟨hne, hadj⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, w₁, w₂, hadj, hw₁, hw₂⟩ ↦ ⟨hne, ?_⟩⟩
  · rcases hadj with ⟨h1, h2x | h2B⟩ | ⟨h2, h1x | h1B⟩ | ⟨h1, h2, hH | ⟨h1x, h2A⟩ | ⟨h2x, h1A⟩⟩
    · exact ⟨.inr true, .inr false, fourSplit_adj_inr_inr.mpr (by decide),
        (hproj_eq_iff _ _).mpr h1.symm, (hproj_eq_iff _ _).mpr h2x.symm⟩
    · have h2v : col u₂ ≠ v₀ := fun h2 ↦ hne (h1.trans h2.symm)
      exact ⟨.inr true, .inl ⟨col u₂, h2v⟩, fourSplit_adj_inr_true_inl.mpr h2B,
        (hproj_eq_iff _ _).mpr h1.symm, (hproj_eq_iff _ _).mpr rfl⟩
    · exact ⟨.inr false, .inr true, fourSplit_adj_inr_inr.mpr (by decide),
        (hproj_eq_iff _ _).mpr h1x.symm, (hproj_eq_iff _ _).mpr h2.symm⟩
    · have h1v : col u₁ ≠ v₀ := fun h1 ↦ hne (h1.trans h2.symm)
      exact ⟨.inl ⟨col u₁, h1v⟩, .inr true, fourSplit_adj_inl_inr_true.mpr h1B,
        (hproj_eq_iff _ _).mpr rfl, (hproj_eq_iff _ _).mpr h2.symm⟩
    · exact ⟨.inl ⟨col u₁, h1⟩, .inl ⟨col u₂, h2⟩, fourSplit_adj_inl_inl.mpr hH,
        (hproj_eq_iff _ _).mpr rfl, (hproj_eq_iff _ _).mpr rfl⟩
    · exact ⟨.inr false, .inl ⟨col u₂, h2⟩, fourSplit_adj_inr_false_inl.mpr h2A,
        (hproj_eq_iff _ _).mpr h1x.symm, (hproj_eq_iff _ _).mpr rfl⟩
    · exact ⟨.inl ⟨col u₁, h1⟩, .inr false, fourSplit_adj_inl_inr_false.mpr h1A,
        (hproj_eq_iff _ _).mpr rfl, (hproj_eq_iff _ _).mpr h2x.symm⟩
  · have hc₁ : col w₁ = col u₁ := (hproj_eq_iff _ _).mp hw₁
    have hc₂ : col w₂ = col u₂ := (hproj_eq_iff _ _).mp hw₂
    rw [← hc₁, ← hc₂]
    have hne' : col w₁ ≠ col w₂ := by rwa [hc₁, hc₂]
    rcases w₁ with ⟨z₁, hz₁⟩ | (_ | _) <;> rcases w₂ with ⟨z₂, hz₂⟩ | (_ | _)
    · exact Or.inr (Or.inr ⟨hz₁, hz₂, Or.inl (fourSplit_adj_inl_inl.mp hadj)⟩)
    · exact Or.inr (Or.inr ⟨hz₁, hxv,
        Or.inr (Or.inr ⟨rfl, fourSplit_adj_inl_inr_false.mp hadj⟩)⟩)
    · exact Or.inr (Or.inl ⟨rfl, Or.inr (fourSplit_adj_inl_inr_true.mp hadj)⟩)
    · exact Or.inr (Or.inr ⟨hxv, hz₂,
        Or.inr (Or.inl ⟨rfl, fourSplit_adj_inr_false_inl.mp hadj⟩)⟩)
    · exact (hne' rfl).elim
    · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact Or.inl ⟨rfl, Or.inr (fourSplit_adj_inr_true_inl.mp hadj)⟩
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact (hne' rfl).elim

lemma exists_contractEdge_iso_splitSlide {H : SimpleGraph U} {v₀ : U} {A B P Q : Set U}
    {G : SimpleGraph V} (isoG : G ≃g H.fourSplit v₀ A B)
    (hPQ : (P = A ∧ Q = B) ∨ (P = B ∧ Q = A)) {x : U} (hxv : x ≠ v₀) (hxP : x ∈ P) :
    ∃ u w : V, G.Adj u w ∧ Nonempty (G.contractEdge s(u, w) ≃g splitSlide H v₀ P Q x) := by
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let u₀ : {z : U // z ≠ v₀} ⊕ Bool := .inl ⟨x, hxv⟩
    let w₀ : {z : U // z ≠ v₀} ⊕ Bool := .inr false
    have hadj₀ : (H.fourSplit v₀ P Q).Adj u₀ w₀ := fourSplit_adj_inl_inr_false.mpr hxP
    refine ⟨isoG.symm u₀, isoG.symm w₀, isoG.symm.map_rel_iff.mpr hadj₀, ⟨?_⟩⟩
    have h1 := isoContractEdge isoG (isoG.symm u₀) (isoG.symm w₀)
    rw [isoG.apply_symm_apply, isoG.apply_symm_apply] at h1
    exact h1.trans (fourSplitIncidentContractIso hxv hxP)
  · let isoSw := isoG.trans (H.fourSplitSwapIso v₀ Q P)
    let u₀ : {z : U // z ≠ v₀} ⊕ Bool := .inl ⟨x, hxv⟩
    let w₀ : {z : U // z ≠ v₀} ⊕ Bool := .inr false
    have hadj₀ : (H.fourSplit v₀ P Q).Adj u₀ w₀ := fourSplit_adj_inl_inr_false.mpr hxP
    refine ⟨isoSw.symm u₀, isoSw.symm w₀, isoSw.symm.map_rel_iff.mpr hadj₀, ⟨?_⟩⟩
    have h1 := isoContractEdge isoSw (isoSw.symm u₀) (isoSw.symm w₀)
    rw [isoSw.apply_symm_apply, isoSw.apply_symm_apply] at h1
    exact h1.trans (fourSplitIncidentContractIso hxv hxP)

private lemma le_splitSlide_of_sdiff_subset {H : SimpleGraph U} {v₀ : U} {A B : Set U} {x : U}
    (hAB : A ∪ B = H.neighborSet v₀) (hdiff : A \ B ⊆ {x}) :
    H ≤ splitSlide H v₀ A B x := by
  intro u w hadj
  refine ⟨hadj.ne, ?_⟩
  by_cases hu : u = v₀
  · subst hu
    have hw : w ∈ A ∪ B := hAB.symm ▸ hadj
    refine Or.inl ⟨rfl, ?_⟩
    rcases hw with hwA | hwB
    · by_cases hwB : w ∈ B
      · exact Or.inr hwB
      · exact Or.inl (Set.mem_singleton_iff.mp (hdiff ⟨hwA, hwB⟩))
    · exact Or.inr hwB
  · by_cases hw : w = v₀
    · subst hw
      have huN : u ∈ A ∪ B := hAB.symm ▸ hadj.symm
      refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      rcases huN with huA | huB
      · by_cases huB : u ∈ B
        · exact Or.inr huB
        · exact Or.inl (Set.mem_singleton_iff.mp (hdiff ⟨huA, huB⟩))
      · exact Or.inr huB
    · exact Or.inr (Or.inr ⟨hu, hw, Or.inl hadj⟩)

private lemma splitSlide_le_of_subset_neighborSet {H : SimpleGraph U} {v₀ : U} {A B : Set U}
    {x : U} (hA : A ⊆ H.neighborSet v₀) (hB : B ⊆ H.neighborSet v₀) (hxA : x ∈ A)
    (hsub : A \ {x} ⊆ H.neighborSet x) :
    splitSlide H v₀ A B x ≤ H := by
  intro u w ⟨hne, hadj⟩
  rcases hadj with ⟨rfl, rfl | hwB⟩ | ⟨rfl, rfl | huB⟩ | ⟨_, _, hH | ⟨rfl, hwA⟩ | ⟨rfl, huA⟩⟩
  · exact hA hxA
  · exact hB hwB
  · exact (hA hxA).symm
  · exact (hB huB).symm
  · exact hH
  · exact hsub ⟨hwA, hne.symm⟩
  · exact (hsub ⟨huA, hne⟩).symm

private lemma isVertexConnected_of_le {H H' : SimpleGraph U} {k : ℕ}
    (hH : H.IsVertexConnected k) (hle : H ≤ H') : H'.IsVertexConnected k := by
  rw [isVertexConnected_iff] at hH ⊢
  refine ⟨hH.1, fun s hs u v ↦ ?_⟩
  let f : H.induce sᶜ →g H'.induce sᶜ := { toFun := id, map_rel' := fun h ↦ hle h }
  exact Reachable.map f (hH.2 hs u v)

private lemma five_le_ncard_neighborSet_splitSlide [Finite U] {H : SimpleGraph U} {v₀ : U}
    {A B : Set U} {x a : U} (hA : A ⊆ H.neighborSet v₀) (hxA : x ∈ A) (haA : a ∈ A)
    (hax : a ≠ x) (hnadj : ¬ H.Adj x a) (hdeg4 : 4 ≤ (H.neighborSet x).ncard) :
    5 ≤ ((splitSlide H v₀ A B x).neighborSet x).ncard := by
  have hxv : x ≠ v₀ := (H.ne_of_adj (hA hxA)).symm
  have hav : a ≠ v₀ := (H.ne_of_adj (hA haA)).symm
  have hsub : H.neighborSet x ⊆ (splitSlide H v₀ A B x).neighborSet x := by
    intro w hw
    rw [mem_neighborSet, splitSlide_adj_iff]
    refine ⟨hw.ne, ?_⟩
    by_cases hwv : w = v₀
    · exact Or.inr (Or.inl ⟨hwv, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨hxv, hwv, Or.inl hw⟩)
  have ha_mem : a ∈ (splitSlide H v₀ A B x).neighborSet x := by
    rw [mem_neighborSet, splitSlide_adj_iff]
    exact ⟨hax.symm, Or.inr (Or.inr ⟨hxv, hav, Or.inr (Or.inl ⟨rfl, haA⟩)⟩)⟩
  have hins : insert a (H.neighborSet x) ⊆ (splitSlide H v₀ A B x).neighborSet x :=
    Set.insert_subset ha_mem hsub
  have hcard : (insert a (H.neighborSet x)).ncard = (H.neighborSet x).ncard + 1 :=
    Set.ncard_insert_of_notMem hnadj (Set.toFinite _)
  have hle := Set.ncard_le_ncard hins (Set.toFinite _)
  omega

private lemma ncard_neighborSet_cyclePowerGraph_le_four {n : ℕ} (hn : 5 ≤ n) (x : Fin n) :
    ((cyclePowerGraph n 2).neighborSet x).ncard ≤ 4 := by
  let fVal : Fin 4 → ℕ := fun i ↦
    match i.val with
    | 0 => (x.val + 1) % n
    | 1 => (x.val + 2) % n
    | 2 => (x.val + n - 1) % n
    | _ => (x.val + n - 2) % n
  let f : Fin 4 → Fin n := fun i ↦ ⟨fVal i, by fin_cases i <;> exact Nat.mod_lt _ (by omega)⟩
  have hsub : (cyclePowerGraph n 2).neighborSet x ⊆ Set.range f := by
    intro y hy
    rw [mem_neighborSet, cyclePowerGraph_adj] at hy
    obtain ⟨_, s, hs, hmod⟩ := hy
    have hs12 : s = 1 ∨ s = 2 := by rw [Finset.mem_Icc] at hs; omega
    rcases hs12 with rfl | rfl
    · rcases hmod with h1 | h1
      · refine ⟨0, Fin.ext ?_⟩
        change (x.val + 1) % n = y.val
        have hm : y.val % n = (x.val + 1) % n := h1
        rw [← hm, Nat.mod_eq_of_lt y.isLt]
      · refine ⟨2, Fin.ext ?_⟩
        change (x.val + n - 1) % n = y.val
        have hxmod : x.val = (y.val + 1) % n := by rw [← Nat.mod_eq_of_lt x.isLt]; exact h1
        rw [hxmod]
        by_cases hy1 : y.val + 1 < n
        · rw [Nat.mod_eq_of_lt hy1, show y.val + 1 + n - 1 = y.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
        · have hy_eq : y.val + 1 = n := by have := y.isLt; omega
          rw [hy_eq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · rcases hmod with h2 | h2
      · refine ⟨1, Fin.ext ?_⟩
        change (x.val + 2) % n = y.val
        have hm : y.val % n = (x.val + 2) % n := h2
        rw [← hm, Nat.mod_eq_of_lt y.isLt]
      · refine ⟨3, Fin.ext ?_⟩
        change (x.val + n - 2) % n = y.val
        have hxmod : x.val = (y.val + 2) % n := by rw [← Nat.mod_eq_of_lt x.isLt]; exact h2
        rw [hxmod]
        by_cases hy2 : y.val + 2 < n
        · rw [Nat.mod_eq_of_lt hy2, show y.val + 2 + n - 2 = y.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
        · have _hy_lt := y.isLt
          have hmod' : (y.val + 2) % n = y.val + 2 - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod', show (y.val + 2 - n) + n - 2 = y.val by omega, Nat.mod_eq_of_lt y.isLt]
  have hrange : (Set.range f).ncard ≤ 4 := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp)
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hrange

private lemma ncard_neighborSet_lineGraph_le_four [Finite W] {R : SimpleGraph W}
    (hreg : ∀ w : W, (R.neighborSet w).ncard = 3) (x : R.edgeSet) :
    (R.lineGraph.neighborSet x).ncard ≤ 4 := by
  rcases x with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    have huv : R.Adj u v := R.mem_edgeSet.mp hs
    let Su : Set (Sym2 W) := (fun z ↦ s(u, z)) '' (R.neighborSet u \ {v})
    let Sv : Set (Sym2 W) := (fun z ↦ s(v, z)) '' (R.neighborSet v \ {u})
    have hsub : Subtype.val '' R.lineGraph.neighborSet ⟨s(u, v), hs⟩ ⊆ Su ∪ Sv := by
      rintro _ ⟨⟨e, he⟩, hadj, rfl⟩
      rw [mem_neighborSet, lineGraph_adj_iff_exists] at hadj
      obtain ⟨hne, w, hw1, hw2⟩ := hadj
      have hne_val : e ≠ s(u, v) := fun h ↦ hne (Subtype.ext h.symm)
      induction e using Sym2.ind with
      | _ a b =>
        have hab : R.Adj a b := R.mem_edgeSet.mp he
        rcases Sym2.mem_iff.mp hw1 with rfl | rfl
        · rcases Sym2.mem_iff.mp hw2 with rfl | rfl
          · exact Or.inl ⟨b, ⟨hab, fun hbv ↦ hne_val (hbv ▸ rfl)⟩, rfl⟩
          · exact Or.inl ⟨a, ⟨hab.symm, fun hav ↦ hne_val (hav ▸ Sym2.eq_swap)⟩, Sym2.eq_swap⟩
        · rcases Sym2.mem_iff.mp hw2 with rfl | rfl
          · exact Or.inr ⟨b, ⟨hab, fun hbu ↦ hne_val (hbu ▸ Sym2.eq_swap)⟩, rfl⟩
          · exact Or.inr ⟨a, ⟨hab.symm, fun hau ↦ hne_val (hau ▸ rfl)⟩, Sym2.eq_swap⟩
    have hcard_img : (Subtype.val '' R.lineGraph.neighborSet ⟨s(u, v), hs⟩).ncard =
        (R.lineGraph.neighborSet ⟨s(u, v), hs⟩).ncard :=
      Set.ncard_image_of_injective _ Subtype.val_injective
    have hu_diff : (R.neighborSet u \ {v}).ncard = 2 := by
      rw [Set.ncard_sdiff_singleton_of_mem (show v ∈ R.neighborSet u from huv), hreg u]
    have hv_diff : (R.neighborSet v \ {u}).ncard = 2 := by
      rw [Set.ncard_sdiff_singleton_of_mem (show u ∈ R.neighborSet v from huv.symm), hreg v]
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le Su Sv)
    have hSu : Su.ncard ≤ 2 := hu_diff ▸ Set.ncard_image_le (Set.toFinite _)
    have hSv : Sv.ncard ≤ 2 := hv_diff ▸ Set.ncard_image_le (Set.toFinite _)
    omega

lemma iso_ncard_neighborSet {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (x : V) :
    (H.neighborSet (e x)).ncard = (G.neighborSet x).ncard := by
  have himg : e '' G.neighborSet x = H.neighborSet (e x) := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact e.map_rel_iff.mpr hz
    · intro hy
      exact ⟨e.symm y, by simpa using e.symm.map_rel_iff.mpr hy, e.apply_symm_apply y⟩
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

lemma not_cyclePower_not_lineGraph_of_exists_ncard_neighborSet_ge_five
    {G : SimpleGraph V} {x : V} (hx5 : 5 ≤ (G.neighborSet x).ncard) :
    (∀ n : ℕ, 5 ≤ n → IsEmpty (G ≃g cyclePowerGraph n 2)) ∧
      (∀ (m : ℕ) (R : SimpleGraph (Fin m)),
        (∀ w, (R.neighborSet w).ncard = 3) → R.IsCyclicallyFourConnected →
          IsEmpty (G ≃g R.lineGraph)) := by
  refine ⟨fun n hn ↦ ⟨fun e ↦ ?_⟩, fun m R hreg _ ↦ ⟨fun e ↦ ?_⟩⟩
  · have hle := ncard_neighborSet_cyclePowerGraph_le_four hn (e x)
    rw [iso_ncard_neighborSet e x] at hle; omega
  · have hle := ncard_neighborSet_lineGraph_le_four hreg (e x)
    rw [iso_ncard_neighborSet e x] at hle; omega

/-- Graph isomorphism between `cyclePowerGraph 5 2` and `completeGraph (Fin 5)`. -/
def cyclePowerFiveIsoK5 : cyclePowerGraph 5 2 ≃g completeGraph (Fin 5) where
  toEquiv := Equiv.refl (Fin 5)
  map_rel_iff' {x y} := by fin_cases x <;> fin_cases y <;> decide

private def k4EdgeOfFin6' : Fin 6 → (completeGraph (Fin 4)).edgeSet
  | 0 => ⟨s(0, 1), by decide⟩
  | 1 => ⟨s(0, 2), by decide⟩
  | 2 => ⟨s(0, 3), by decide⟩
  | 3 => ⟨s(2, 3), by decide⟩
  | 4 => ⟨s(1, 3), by decide⟩
  | 5 => ⟨s(1, 2), by decide⟩

private def fin6OfSym2Fin4' (e : Sym2 (Fin 4)) : Fin 6 :=
  if e = s(0, 1) then 0
  else if e = s(0, 2) then 1
  else if e = s(0, 3) then 2
  else if e = s(2, 3) then 3
  else if e = s(1, 3) then 4
  else 5

private def lineGraphK4IsoCyclePowerSix :
    (completeGraph (Fin 4)).lineGraph ≃g cyclePowerGraph 6 2 :=
  ({ toFun := k4EdgeOfFin6'
     invFun := fun e ↦ fin6OfSym2Fin4' e.val
     left_inv := fun i ↦ by fin_cases i <;> decide
     right_inv := by
       rintro ⟨e, he⟩
       apply Subtype.ext
       change (k4EdgeOfFin6' (fin6OfSym2Fin4' e)).val = e
       induction e using Sym2.ind with
       | _ a b =>
         have hab : a ≠ b := (completeGraph (Fin 4)).mem_edgeSet.mp he
         fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | decide
     map_rel_iff' := fun {i j} ↦ by
       rw [lineGraph_adj_iff_exists]
       fin_cases i <;> fin_cases j <;> decide } :
    cyclePowerGraph 6 2 ≃g (completeGraph (Fin 4)).lineGraph).symm

/-! ### 2. Cubic Cyclically 4-Connected Dichotomy (`K₄` vs `CliqueFree 3`) -/

private def cutEdgeSetFin {k : ℕ} (R : SimpleGraph (Fin k)) (A : Set (Fin k)) :
    Set (Sym2 (Fin k)) :=
  {e ∈ R.edgeSet | ∃ x ∈ A, ∃ y ∉ A, e = s(x, y)}

private lemma isCycle_of_map_hom {G₁ : SimpleGraph U} {G₂ : SimpleGraph V}
    (f : G₁ →g G₂) {u : U} {c : G₁.Walk u u} (hc : (c.map f).IsCycle) : c.IsCycle :=
  { edges_nodup := by
      have hnd := hc.edges_nodup; rw [Walk.edges_map] at hnd; exact hnd.of_map _
    ne_nil := by cases c with | nil => exact (hc.ne_nil rfl).elim | cons _ _ => rintro ⟨⟩
    support_nodup := by
      have hnd := hc.support_nodup; rw [Walk.support_map, ← List.map_tail] at hnd
      exact hnd.of_map _ }

private lemma walk_lift_comp {G : SimpleGraph U} (C : G.ConnectedComponent) {a b : U}
    (p : G.Walk a b) (ha : a ∈ C) :
    ∃ hb : b ∈ C, ∃ q : C.toSimpleGraph.Walk ⟨a, ha⟩ ⟨b, hb⟩, q.map C.toSimpleGraph_hom = p := by
  induction p with
  | nil => exact ⟨ha, .nil, rfl⟩
  | @cons x y _ hxy rest ih =>
    have hy : y ∈ C := (C.mem_supp_iff y).mpr
      ((ConnectedComponent.eq.mpr hxy.symm.reachable).trans ((C.mem_supp_iff x).mp ha))
    obtain ⟨hz, q, hq⟩ := ih hy
    exact ⟨hz, .cons ((C.toSimpleGraph_adj ha hy).mpr hxy) q, by rw [Walk.map_cons, hq]; rfl⟩

lemma cubic_fin_k4_or_cliqueFree {k : ℕ} (R : SimpleGraph (Fin k))
    (hreg : ∀ w : Fin k, (R.neighborSet w).ncard = 3)
    (hcyc : R.IsCyclicallyFourConnected) :
    Nonempty (R.lineGraph ≃g cyclePowerGraph 6 2) ∨ R.CliqueFree 3 := by
  classical
  obtain ⟨w₀⟩ := (isCyclicallyFourConnected_iff.mp hcyc).1.nonempty
  have hk4 : 4 ≤ k := by
    have hins : (insert w₀ (R.neighborSet w₀)).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (fun h ↦ R.loopless.irrefl w₀ h), hreg w₀]
    have hle := Set.ncard_le_ncard (Set.subset_univ (insert w₀ (R.neighborSet w₀)))
    rw [hins, Set.ncard_univ, Nat.card_fin] at hle; exact hle
  have heven : 2 * R.edgeFinset.card = 3 * k := by
    have hsum := R.sum_degrees_eq_twice_card_edges
    have hconst : ∑ w : Fin k, R.degree w = 3 * k := by
      trans ∑ _w : Fin k, 3
      · refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [← R.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, R.coe_neighborFinset,
          hreg w]
      · simp [mul_comm]
    omega
  by_cases hk6 : 6 ≤ k
  · right
    have hdeg_cut : ∀ A : Set (Fin k),
        3 * A.ncard = 2 * (R.induce A).edgeSet.ncard + (cutEdgeSetFin R A).ncard := by
      intro A
      have hsplit : ∀ x : ↥A,
          3 = (R.induce A).degree x + ({y : Fin k | y ∉ A ∧
              R.Adj x.val y} : Set (Fin k)).ncard := by
        intro x
        have hun : R.neighborSet x.val =
            (Subtype.val '' (R.induce A).neighborSet x) ∪ {y | y ∉ A ∧ R.Adj x.val y} := by
          ext y; simp only [mem_neighborSet, Set.mem_union, Set.mem_image]
          exact ⟨fun h ↦ if hy : y ∈ A then Or.inl ⟨⟨y, hy⟩, h, rfl⟩ else Or.inr ⟨hy, h⟩,
            fun h ↦ h.elim (fun ⟨_, hz, hzy⟩ ↦ hzy ▸ hz) And.right⟩
        have hdj : Disjoint (Subtype.val '' (R.induce A).neighborSet x)
            {y | y ∉ A ∧ R.Adj x.val y} :=
          Set.disjoint_left.mpr fun _ ⟨z, _, hzy⟩ ⟨hny, _⟩ ↦ hny (hzy ▸ z.property)
        have h1 := hreg x.val
        rw [hun, Set.ncard_union_eq hdj, Set.ncard_image_of_injective _ Subtype.val_injective,
          ← (R.induce A).coe_neighborFinset x, Set.ncard_coe_finset,
          card_neighborFinset_eq_degree] at h1
        exact h1.symm
      let φ : (Σ x : ↥A, {y : Fin k // y ∉ A ∧ R.Adj x.val y}) → cutEdgeSetFin R A :=
        fun ⟨x, y⟩ ↦ ⟨s(x.val, y.val), R.mem_edgeSet.mpr y.property.2, x.val, x.property, y.val,
            y.property.1, rfl⟩
      have hbij : Function.Bijective φ :=
        ⟨fun ⟨x₁, y₁, hy₁, _⟩ ⟨x₂, y₂, _, _⟩ h ↦ by
          rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨hx, hy⟩ | ⟨_, hyx⟩
          · cases Subtype.ext hx; subst hy; rfl
          · have hyx' : y₁ = x₂.val := hyx
            exact (hy₁ (hyx' ▸ x₂.property)).elim,
         by rintro ⟨e, he, x, hx, y, hy, rfl⟩
            exact ⟨⟨⟨x, hx⟩, ⟨y, hy, R.mem_edgeSet.mp he⟩⟩, rfl⟩⟩
      have hcc : (cutEdgeSetFin R A).ncard =
          ∑ x : ↥A, ({y : Fin k | y ∉ A ∧ R.Adj x.val y} : Set (Fin k)).ncard := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective φ hbij),
          Nat.card_eq_fintype_card, Fintype.card_sigma]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Fintype.card_eq_nat_card]
        exact Nat.card_coe_set_eq {y : Fin k | y ∉ A ∧ R.Adj x.val y}
      have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
        fun x _ ↦ hsplit x
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_eq_nat_card,
        Nat.card_coe_set_eq, Finset.sum_add_distrib, sum_degrees_eq_twice_card_edges] at hsum
      have hee : (R.induce A).edgeFinset.card = (R.induce A).edgeSet.ncard := by
        rw [← (R.induce A).coe_edgeFinset, Set.ncard_coe_finset]
      omega
    have hnot_acyc : ∀ {B : Set (Fin k)}, 2 ≤ B.ncard → (cutEdgeSetFin R B).ncard ≤ 3 →
        ¬ (R.induce B).IsAcyclic := fun {B} hB2 hcut hacyc ↦ by
      have _ : Nonempty ↥B := ((Set.ncard_pos (Set.toFinite B)).mp (by omega)).to_subtype
      have htree := hacyc.ncard_edgeSet_add_one_le_card
      rw [Nat.card_coe_set_eq] at htree
      have hd := hdeg_cut B; omega
    have hex_comp : ∀ {B : Set (Fin k)} {F : Set (Sym2 (Fin k))},
        (∀ ⦃x y⦄, x ∈ B → y ∈ B → R.Adj x y → s(x, y) ∉ F) → ¬ (R.induce B).IsAcyclic →
        ∃ x ∈ B, ¬ ((R.deleteEdges F).connectedComponentMk x).toSimpleGraph.IsAcyclic := by
      intro B F hno hcycB
      obtain ⟨u, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hcycB
      refine ⟨u.val, u.property, fun hacyc ↦ ?_⟩
      let H_del := R.deleteEdges F
      let liftH : R.induce B →g H_del :=
        { toFun := Subtype.val
          map_rel' := fun {a b} hab ↦ deleteEdges_adj.mpr ⟨hab, hno a.property b.property hab⟩ }
      obtain ⟨_, q, hq⟩ := walk_lift_comp (H_del.connectedComponentMk u.val)
        (c.map liftH) ((ConnectedComponent.mem_supp_iff _ _).mpr rfl)
      exact hacyc q (isCycle_of_map_hom _ (hq.symm ▸ hc.map Subtype.val_injective))
    intro T ⟨hclq, hTc⟩
    let A : Set (Fin k) := (T : Set (Fin k))
    have hAnc : A.ncard = 3 := by rw [Set.ncard_coe_finset, hTc]
    have hAc2 : 2 ≤ Aᶜ.ncard := by
      have ht := Set.ncard_add_ncard_compl A; rw [Nat.card_fin] at ht; omega
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hTc
    have haA : a ∈ A := by simp [A]
    have hbA : b ∈ A := by simp [A]
    have hcA : c ∈ A := by simp [A]
    let E3 : Set (Sym2 ↥A) :=
      {s(⟨a, haA⟩, ⟨b, hbA⟩), s(⟨a, haA⟩, ⟨c, hcA⟩), s(⟨b, hbA⟩, ⟨c, hcA⟩)}
    have hE3_sub : E3 ⊆ (R.induce A).edgeSet := by
      rintro e (rfl | rfl | rfl)
      · exact (R.induce A).mem_edgeSet.mpr (hclq haA hbA hab)
      · exact (R.induce A).mem_edgeSet.mpr (hclq haA hcA hac)
      · exact (R.induce A).mem_edgeSet.mpr (hclq hbA hcA hbc)
    have hne12 : (s(⟨a, haA⟩, ⟨b, hbA⟩) : Sym2 ↥A) ≠ s(⟨a, haA⟩, ⟨c, hcA⟩) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;>
        [exact hbc (Subtype.mk.inj h2); exact hac (Subtype.mk.inj h1)]
    have hne13 : (s(⟨a, haA⟩, ⟨b, hbA⟩) : Sym2 ↥A) ≠ s(⟨b, hbA⟩, ⟨c, hcA⟩) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        [exact hab (Subtype.mk.inj h1); exact hac (Subtype.mk.inj h1)]
    have hne23 : (s(⟨a, haA⟩, ⟨c, hcA⟩) : Sym2 ↥A) ≠ s(⟨b, hbA⟩, ⟨c, hcA⟩) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        [exact hab (Subtype.mk.inj h1); exact hac (Subtype.mk.inj h1)]
    have hE3c : E3.ncard = 3 := by
      dsimp only [E3]
      rw [Set.ncard_insert_of_notMem (by simp [hne12, hne13]), Set.ncard_pair hne23]
    have hed3 : 3 ≤ (R.induce A).edgeSet.ncard := hE3c ▸ Set.ncard_le_ncard hE3_sub
    have hdA := hdeg_cut A
    have hcut3 : (cutEdgeSetFin R A).ncard ≤ 3 := by omega
    have hcut_eq : cutEdgeSetFin R Aᶜ = cutEdgeSetFin R A := by
      ext e; exact ⟨fun ⟨he, x, hx, y, hy, hxy⟩ ↦
          ⟨he, y, not_not.mp hy, x, hx, hxy.trans Sym2.eq_swap⟩,
        fun ⟨he, x, hx, y, hy, hxy⟩ ↦
          ⟨he, y, hy, x, not_not.mpr hx, hxy.trans Sym2.eq_swap⟩⟩
    obtain ⟨x, hxA, hxC⟩ := hex_comp (B := A) (F := cutEdgeSetFin R A)
      (fun u v hu hv _ ⟨_, _, _, q, hq, heq⟩ ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hq hv
        · exact hq hu)
      (hnot_acyc (by omega) hcut3)
    obtain ⟨y, hyAc, hyC⟩ := hex_comp (B := Aᶜ) (F := cutEdgeSetFin R A)
      (fun u v hu hv _ ⟨_, p, hp, _, _, heq⟩ ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hu hp
        · exact hv hp)
      (hnot_acyc hAc2 (hcut_eq.symm ▸ hcut3))
    have hne_cc : (R.deleteEdges (cutEdgeSetFin R A)).connectedComponentMk x ≠
        (R.deleteEdges (cutEdgeSetFin R A)).connectedComponentMk y := by
      rw [ne_eq, ConnectedComponent.eq]
      rintro ⟨p⟩
      have hwalk : ∀ {u v}, (R.deleteEdges (cutEdgeSetFin R A)).Walk u v → u ∈ A → v ∈ A := by
        intro u v q; induction q with
        | nil => exact id
        | @cons s t _ hst _ ih =>
          intro hs
          refine ih ?_
          by_contra ht
          exact (deleteEdges_adj.mp hst).2
            ⟨R.mem_edgeSet.mpr (deleteEdges_adj.mp hst).1, s, hs, t, ht, rfl⟩
      exact hyAc (hwalk p hxA)
    rcases (isCyclicallyFourConnected_iff.mp hcyc).2 (cutEdgeSetFin R A)
        (fun _ he ↦ he.1) (by omega) _ _ hne_cc with h1 | h2
    · exact hxC h1
    · exact hyC h2
  · left
    have hk_eq : k = 4 := by omega
    subst hk_eq
    have hR_eq : R = completeGraph (Fin 4) := by
      ext u v; refine ⟨Adj.ne, fun huv ↦ ?_⟩
      have hsub : R.neighborSet u ⊆ ({u}ᶜ : Set (Fin 4)) :=
        fun w hw hwu ↦ hw.ne (Set.mem_singleton_iff.mp hwu).symm
      have hc3 : ({u}ᶜ : Set (Fin 4)).ncard = 3 := by
        have ht := Set.ncard_add_ncard_compl ({u} : Set (Fin 4))
        rw [Set.ncard_singleton, Nat.card_fin] at ht; omega
      have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [hc3, hreg u]) (Set.toFinite _)
      change v ∈ R.neighborSet u; rw [heq]; exact huv.symm
    exact ⟨hR_eq ▸ lineGraphK4IsoCyclePowerSix⟩

lemma escape_of_iso_terminal_deg4 [Finite U] {H : SimpleGraph U}
    {G : SimpleGraph V} (hH4 : H.IsVertexConnected 4) (hsplit : H.IsFourSplit G)
    (hterm : (∃ n : ℕ, 7 ≤ n ∧ Nonempty (H ≃g cyclePowerGraph n 2)) ∨
      (∃ (k : ℕ) (R : SimpleGraph (Fin k)),
        (∀ w, (R.neighborSet w).ncard = 3) ∧ R.CliqueFree 3 ∧ Nonempty (H ≃g R.lineGraph))) :
    ∃ u w : V, G.Adj u w ∧
      (G.contractEdge s(u, w)).IsVertexConnected 4 ∧
      (¬ H.IsTopologicallyPlanar → ¬ (G.contractEdge s(u, w)).IsTopologicallyPlanar) ∧
      (∀ n : ℕ, 5 ≤ n → IsEmpty (G.contractEdge s(u, w) ≃g cyclePowerGraph n 2)) ∧
      (∀ (m : ℕ) (R : SimpleGraph (Fin m)),
        (∀ z, (R.neighborSet z).ncard = 3) → R.IsCyclicallyFourConnected →
          IsEmpty (G.contractEdge s(u, w) ≃g R.lineGraph)) := by
  classical
  obtain ⟨v₀, hv₀_split⟩ := isFourSplit_iff.mp hsplit
  obtain ⟨A, B, hA, hB, hAB, hA3, hB3, ⟨isoG⟩⟩ := isFourSplitAt_iff.mp hv₀_split
  suffices hex : ∃ P Q : Set U, ((P = A ∧ Q = B) ∨ (P = B ∧ Q = A)) ∧
      ∃ x ∈ P, P \ Q ⊆ {x} ∧ 4 ≤ (H.neighborSet x).ncard ∧ ∃ a ∈ P, a ≠ x ∧ ¬ H.Adj x a by
    obtain ⟨P, Q, hPQ, x, hxP, hdiff, hdeg4, a, haP, hax, hnadj⟩ := hex
    have hP_sub : P ⊆ H.neighborSet v₀ := hPQ.elim (fun h ↦ h.1 ▸ hA) (fun h ↦ h.1 ▸ hB)
    have hPQ_un : P ∪ Q = H.neighborSet v₀ :=
      hPQ.elim (fun h ↦ h.1 ▸ h.2 ▸ hAB) (fun h ↦ h.1 ▸ h.2 ▸ (Set.union_comm A B ▸ hAB))
    have hxv : x ≠ v₀ := (H.ne_of_adj (hP_sub hxP)).symm
    obtain ⟨u, w, huw, ⟨isoC⟩⟩ := exists_contractEdge_iso_splitSlide isoG hPQ hxv hxP
    have hle : H ≤ splitSlide H v₀ P Q x := le_splitSlide_of_sdiff_subset hPQ_un hdiff
    have hH'4 : (splitSlide H v₀ P Q x).IsVertexConnected 4 := isVertexConnected_of_le hH4 hle
    have h5 : 5 ≤ ((splitSlide H v₀ P Q x).neighborSet x).ncard :=
      five_le_ncard_neighborSet_splitSlide hP_sub hxP haP hax hnadj hdeg4
    have h5C : 5 ≤ ((G.contractEdge s(u, w)).neighborSet (isoC.symm x)).ncard := by
      rw [iso_ncard_neighborSet isoC.symm x]; exact h5
    obtain ⟨hnotC', hnotL'⟩ :=
      not_cyclePower_not_lineGraph_of_exists_ncard_neighborSet_ge_five h5C
    exact ⟨u, w, huw, isoC.isVertexConnected_iff.mp hH'4,
      fun hnp hpC ↦ hnp ((isoC.isTopologicallyPlanar_iff.mp hpC).mono hle), hnotC', hnotL'⟩
  rcases hterm with ⟨n, hn7, ⟨eH⟩⟩ | ⟨k, R, hreg, hcf, ⟨eH⟩⟩
  · let w₀ := eH v₀
    let f := cyclePowerNbhdEquiv w₀
    have hf_inj := cyclePowerNbhd_inj hn7 w₀
    have hf_rng := cyclePowerNbhd_range hn7 w₀
    let sA : Finset (Fin 4) := Finset.univ.filter fun i ↦ eH.symm (f i) ∈ A
    let sB : Finset (Fin 4) := Finset.univ.filter fun i ↦ eH.symm (f i) ∈ B
    have hmap_sub : ∀ {S : Set U}, S ⊆ H.neighborSet v₀ →
        S ⊆ (fun i ↦ eH.symm (f i)) '' (Set.univ : Set (Fin 4)) := fun {S} hS z hz ↦ by
      have hez : eH z ∈ Set.range f := by
        rw [hf_rng]; exact eH.map_rel_iff.mpr (hS hz)
      obtain ⟨i, hi⟩ := hez
      exact ⟨i, trivial, (congrArg eH.symm hi).trans (eH.symm_apply_apply z)⟩
    have hcard_eq : ∀ (S : Set U), S ⊆ H.neighborSet v₀ →
        (Finset.univ.filter fun i : Fin 4 ↦ eH.symm (f i) ∈ S).card = S.ncard := fun S hS ↦ by
      have himg : ((Finset.univ.filter fun i : Fin 4 ↦ eH.symm (f i) ∈ S) : Set (Fin 4)) =
          (fun i ↦ eH.symm (f i)) ⁻¹' S := by ext i; simp
      have hinj : Function.Injective (fun i : Fin 4 ↦ eH.symm (f i)) :=
        eH.symm.injective.comp hf_inj
      have hbi : (fun i ↦ eH.symm (f i)) '' ((fun i ↦ eH.symm (f i)) ⁻¹' S) = S := by
        refine Set.Subset.antisymm (Set.image_preimage_subset _ _) fun z hz ↦ ?_
        obtain ⟨i, _, rfl⟩ := hmap_sub hS hz; exact ⟨i, hz, rfl⟩
      rw [← Set.ncard_coe_finset, himg, ← Set.ncard_image_of_injective _ hinj, hbi]
    have hsA3 : 3 ≤ sA.card := by rw [hcard_eq A hA]; exact hA3
    have hsB3 : 3 ≤ sB.card := by rw [hcard_eq B hB]; exact hB3
    have hsAB : sA ∪ sB = Finset.univ := by
      ext i; simp only [sA, sB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      have hmem : f i ∈ (cyclePowerGraph n 2).neighborSet w₀ := hf_rng ▸ ⟨i, rfl⟩
      have hv : eH.symm (f i) ∈ A ∪ B := by
        rw [hAB]; simpa [w₀] using eH.symm.map_rel_iff.mpr hmem
      exact hv
    rcases exists_p4_split_escape sA sB hsA3 hsB3 hsAB with
      ⟨i, hiA, j, hjA, hnon, huniq⟩ | ⟨i, hiB, j, hjB, hnon, huniq⟩
    · refine ⟨A, B, Or.inl ⟨rfl, rfl⟩, eH.symm (f i), (Finset.mem_filter.mp hiA).2,
        fun z ⟨hzA, hzB⟩ ↦ ?_, hH4.le_ncard_neighborSet _, eH.symm (f j),
        (Finset.mem_filter.mp hjA).2, ?_, ?_⟩
      · obtain ⟨k, _, rfl⟩ := hmap_sub hA hzA
        have hkA : k ∈ sA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzA⟩
        have hkB : k ∉ sB := fun hk ↦ hzB (Finset.mem_filter.mp hk).2
        exact Set.mem_singleton_iff.mpr (congrArg (fun r ↦ eH.symm (f r)) (huniq k hkA hkB))
      · intro heq
        have hfj : cyclePowerNbhdEquiv w₀ j = cyclePowerNbhdEquiv w₀ i := eH.symm.injective heq
        have hij : j = i := hf_inj hfj
        rw [← hij, p4NonAdj_self] at hnon; exact Bool.false_ne_true hnon
      · intro hadj
        exact not_adj_cyclePowerNbhd_of_p4NonAdj hn7 w₀ hnon
          (by simpa using eH.map_rel_iff.mpr hadj)
    · refine ⟨B, A, Or.inr ⟨rfl, rfl⟩, eH.symm (f i), (Finset.mem_filter.mp hiB).2,
        fun z ⟨hzB, hzA⟩ ↦ ?_, hH4.le_ncard_neighborSet _, eH.symm (f j),
        (Finset.mem_filter.mp hjB).2, ?_, ?_⟩
      · obtain ⟨k, _, rfl⟩ := hmap_sub hB hzB
        have hkB : k ∈ sB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzB⟩
        have hkA : k ∉ sA := fun hk ↦ hzA (Finset.mem_filter.mp hk).2
        exact Set.mem_singleton_iff.mpr (congrArg (fun r ↦ eH.symm (f r)) (huniq k hkB hkA))
      · intro heq
        have hfj : cyclePowerNbhdEquiv w₀ j = cyclePowerNbhdEquiv w₀ i := eH.symm.injective heq
        have hij : j = i := hf_inj hfj
        rw [← hij, p4NonAdj_self] at hnon; exact Bool.false_ne_true hnon
      · intro hadj
        exact not_adj_cyclePowerNbhd_of_p4NonAdj hn7 w₀ hnon
          (by simpa using eH.map_rel_iff.mpr hadj)
  · have hN_eq : eH '' H.neighborSet v₀ = R.lineGraph.neighborSet (eH v₀) := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩; exact eH.map_rel_iff.mpr hz
      · intro hy
        exact ⟨eH.symm y, by simpa using eH.symm.map_rel_iff.mpr hy, eH.apply_symm_apply y⟩
    have hA' : eH '' A ⊆ R.lineGraph.neighborSet (eH v₀) := hN_eq ▸ Set.image_mono hA
    have hB' : eH '' B ⊆ R.lineGraph.neighborSet (eH v₀) := hN_eq ▸ Set.image_mono hB
    have hAB' : eH '' A ∪ eH '' B = R.lineGraph.neighborSet (eH v₀) := by
      rw [← Set.image_union, hAB, hN_eq]
    have hA3' : 3 ≤ (eH '' A).ncard := by rwa [Set.ncard_image_of_injective _ eH.injective]
    have hB3' : 3 ≤ (eH '' B).ncard := by rwa [Set.ncard_image_of_injective _ eH.injective]
    obtain ⟨_, x', ⟨x, hxA, rfl⟩, hdiff', _, a', ⟨a, haA, rfl⟩, hne', hnadj'⟩ :=
      lineGraph_cubic_cliqueFree_escape hreg hcf (eH v₀) hA' hB' hAB' hA3' hB3'
    refine ⟨A, B, Or.inl ⟨rfl, rfl⟩, x, hxA, fun z ⟨hzA, hzB⟩ ↦ ?_,
      hH4.le_ncard_neighborSet x, a, haA, fun h ↦ hne' (congrArg eH h),
      fun hadj ↦ hnadj' (eH.map_rel_iff.mpr hadj)⟩
    have hz' : eH z ∈ (eH '' A) \ (eH '' B) :=
      ⟨⟨z, hzA, rfl⟩, fun ⟨w, hwB, hwz⟩ ↦ hzB (eH.injective hwz ▸ hwB)⟩
    exact Set.mem_singleton_iff.mpr (eH.injective (Set.mem_singleton_iff.mp (hdiff' hz')))

end SplitSlideAndTerminal

/-! ### 3. Facial Link Cycle Non-Planarity and Escape Assembly -/

section PlanarLinkEscape

lemma not_inCyclicArc_sep_of_nonplanar_fourSplit {U : Type*} [Finite U] {H : SimpleGraph U}
    {v₀ : U} {A B : Set U} (hAB_eq : A ∪ B = H.neighborSet v₀)
    (hA3 : 3 ≤ A.ncard) (hB3 : 3 ≤ B.ncard)
    (hnot_plan : ¬ (H.fourSplit v₀ A B).IsTopologicallyPlanar)
    (hH₀_conn : (H.induce ({v₀}ᶜ : Set U)).Connected)
    (MH : PlanarMap (H.induce ({v₀}ᶜ : Set U)))
    (d₀ : (H.induce ({v₀}ᶜ : Set U)).Dart)
    (hnd : (faceWalkList MH d₀).Nodup) (hlen : 3 ≤ (faceWalkList MH d₀).length)
    (hcov : ∀ w : ({v₀}ᶜ : Set U), H.Adj v₀ w.val → w ∈ faceWalkList MH d₀) :
    let m := (faceWalkList MH d₀).length
    let cyc : Fin m → ({v₀}ᶜ : Set U) := fun k ↦ (faceWalkList MH d₀)[k.val]'k.isLt
    ¬ ∃ p q : Fin m, p ≠ q ∧
      (∀ i : Fin m, (cyc i).val ∈ A → InCyclicArc m p q i) ∧
      (∀ j : Fin m, (cyc j).val ∈ B → InCyclicArc m q p j) := by
  classical
  intro m cyc ⟨p, q, hpq, hA_arc, hB_arc⟩
  let K := H.fourSplit v₀ A B
  let Lxy := faceWalkList MH d₀
  have hlen_xy : 3 ≤ m := hlen
  let d_rot := (MH.facePerm ^ p.val) d₀
  let L_rot := faceWalkList MH d_rot
  have hlen_rot : L_rot.length = m := length_faceWalkList_pow MH d₀ p.val
  have hget_rot : ∀ (k : ℕ) (hk : k < L_rot.length),
      L_rot[k]'hk = Lxy[(p.val + k) % m]'(Nat.mod_lt _ (by omega)) :=
    fun k hk ↦ getElem_faceWalkList_pow MH d₀ p.val k hk
  have hnd_rot : L_rot.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    apply Fin.ext; dsimp only at heq ⊢
    rw [hget_rot, hget_rot] at heq
    have hmod := hnd.getElem_inj_iff.mp heq
    rw [hlen_rot] at hi hj
    by_cases h1 : p.val + i < m <;> by_cases h2 : p.val + j < m
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
    · have hm2 : (p.val + j) % m = p.val + j - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt h1, hm2] at hmod; omega
    · have hm1 : (p.val + i) % m = p.val + i - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm1, Nat.mod_eq_of_lt h2] at hmod; omega
    · have hm1 : (p.val + i) % m = p.val + i - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hm2 : (p.val + j) % m = p.val + j - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm1, hm2] at hmod; omega
  let q' : ℕ := cycDist p q
  have hq'_pos : 0 < q' := by
    by_contra h0; exact hpq ((cycDist_eq_zero_iff p q).mp (by omega)).symm
  have hq'_lt : q' < m := cycDist_lt p q
  have hA_rot : ∀ k : Fin L_rot.length, (L_rot[k.val]'k.isLt).val ∈ A → k.val ≤ q' := by
    intro k hk; rw [hget_rot] at hk
    let j : Fin m := ⟨(p.val + k.val) % m, Nat.mod_lt _ (by omega)⟩
    have harc := inCyclicArc_iff_cycDist.mp (hA_arc j hk)
    have hk_lt : k.val < m := hlen_rot ▸ k.isLt
    rwa [cycDist_shift p hk_lt] at harc
  have hB_rot : ∀ k : Fin L_rot.length, (L_rot[k.val]'k.isLt).val ∈ B → q' ≤ k.val ∨ k.val = 0 := by
    intro k hk; rw [hget_rot] at hk
    let j : Fin m := ⟨(p.val + k.val) % m, Nat.mod_lt _ (by omega)⟩
    have harc := inCyclicArc_iff_cycDist.mp (hB_arc j hk)
    have hk_lt : k.val < m := hlen_rot ▸ k.isLt
    have hpj : cycDist p j = k.val := cycDist_shift p hk_lt
    have hqp : cycDist q p = m - q' := by
      rw [cycDist_rel p q p, cycDist_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    have hqj : cycDist q j = (k.val + m - q') % m := by rw [cycDist_rel p q j, hpj]
    rw [hqj, hqp] at harc
    by_cases hge : q' ≤ k.val
    · exact Or.inl hge
    · right
      by_cases hk0 : k.val = 0
      · exact hk0
      · rw [Nat.mod_eq_of_lt (by omega)] at harc; omega
  let V_K := ({v₀}ᶜ : Set U) ⊕ Bool
  let S_not_true : Set V_K := ({Sum.inr true} : Set V_K)ᶜ
  let K₁ := K.induce S_not_true
  have hfalse_mem : (Sum.inr false : V_K) ∈ S_not_true := by simp [S_not_true]
  have hinl_mem : ∀ w : ({v₀}ᶜ : Set U), (Sum.inl w : V_K) ∈ S_not_true :=
    fun _ ↦ by simp [S_not_true]
  let x₁ : S_not_true := ⟨Sum.inr false, hfalse_mem⟩
  let e1 : H.induce ({v₀}ᶜ : Set U) ≃g K₁.induce ({x₁}ᶜ : Set S_not_true) :=
    { toFun := fun w ↦ ⟨⟨Sum.inl w, hinl_mem w⟩, by simp [x₁]⟩
      invFun := fun z ↦ match z with
        | ⟨⟨Sum.inl w, _⟩, _⟩ => w
        | ⟨⟨Sum.inr false, _⟩, h⟩ => (h (Subtype.ext rfl)).elim
        | ⟨⟨Sum.inr true, h⟩, _⟩ => (h rfl).elim
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ by
        rcases z with ⟨⟨w | b, h1⟩, h2⟩
        · rfl
        · cases b
          · exact (h2 (Subtype.ext rfl)).elim
          · exact (h1 rfl).elim
      map_rel_iff' := fourSplit_adj_inl_inl }
  let Rxy₁ := MH.ofIso e1
  let d_rot₁ := PlanarMap.dartEquivOfIso e1 d_rot
  have hLrot₁_eq : faceWalkList Rxy₁ d_rot₁ = L_rot.map e1 := faceWalkList_ofIso e1 MH d_rot
  have hnd_rot₁ : (faceWalkList Rxy₁ d_rot₁).Nodup := by
    rw [hLrot₁_eq]; exact hnd_rot.map e1.injective
  have hlen_rot₁ : 3 ≤ (faceWalkList Rxy₁ d_rot₁).length := by
    rw [hLrot₁_eq, List.length_map, hlen_rot]; exact hlen_xy
  have hA_sub : A ⊆ H.neighborSet v₀ := fun a ha ↦ hAB_eq ▸ Or.inl ha
  have hB_sub : B ⊆ H.neighborSet v₀ := fun b hb ↦ hAB_eq ▸ Or.inr hb
  obtain ⟨a₁, ha₁A, a₂, ha₂A, ha12_ne⟩ := (Set.one_lt_ncard (Set.toFinite A)).mp (by omega)
  have ha₁_ne_v0 : a₁ ≠ v₀ := (hA_sub ha₁A).ne'
  have ha₂_ne_v0 : a₂ ≠ v₀ := (hA_sub ha₂A).ne'
  have hdeg_x₁ : ∃ u₁ u₂ : S_not_true, u₁ ≠ u₂ ∧ K₁.Adj x₁ u₁ ∧ K₁.Adj x₁ u₂ :=
    ⟨⟨Sum.inl ⟨a₁, ha₁_ne_v0⟩, hinl_mem _⟩, ⟨Sum.inl ⟨a₂, ha₂_ne_v0⟩, hinl_mem _⟩,
      fun h ↦ ha12_ne (congrArg (fun z : S_not_true ↦
        match z.val with | Sum.inl w => w.val | Sum.inr _ => v₀) h),
      fourSplit_adj_inr_false_inl.mpr ha₁A, fourSplit_adj_inr_false_inl.mpr ha₂A⟩
  have hcov_x₁ :
      ∀ w : ({x₁}ᶜ : Set S_not_true), K₁.Adj x₁ w.val → w ∈ faceWalkList Rxy₁ d_rot₁ := by
    intro w hw
    have hwA : (e1.symm w).val ∈ A := by
      rcases w with ⟨⟨u | b, h1⟩, h2⟩
      · exact fourSplit_adj_inr_false_inl.mp hw
      · cases b
        · exact (h2 (Subtype.ext rfl)).elim
        · exact (h1 rfl).elim
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (hcov (e1.symm w) (hA_sub hwA))
    let k := (j + m - p.val) % m
    have hk_lt : k < L_rot.length := by rw [hlen_rot]; exact Nat.mod_lt _ (by omega)
    have hget_k : L_rot[k]'hk_lt = e1.symm w := by
      rw [hget_rot k hk_lt]
      have hpk : (p.val + k) % m = j := by
        dsimp only [k]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show p.val + (j + m - p.val) = j + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      simpa only [Lxy, hpk] using hj_eq
    rw [hLrot₁_eq, List.mem_map]
    exact ⟨e1.symm w, hget_k ▸ List.getElem_mem hk_lt, e1.apply_symm_apply w⟩
  have hq_x₁ : ∀ k : Fin (faceWalkList Rxy₁ d_rot₁).length,
      K₁.Adj x₁ ((faceWalkList Rxy₁ d_rot₁)[k.val]'k.isLt).val → k.val ≤ q' := by
    intro k hk
    have hk_len : k.val < L_rot.length := by
      have hlen_eq : (faceWalkList Rxy₁ d_rot₁).length = L_rot.length := by
        rw [hLrot₁_eq, List.length_map]
      have hk2 := k.isLt; omega
    have hwA : (L_rot[k.val]'hk_len).val ∈ A := by
      have hget : ((faceWalkList Rxy₁ d_rot₁)[k.val]'k.isLt).val =
          (e1 (L_rot[k.val]'hk_len)).val := by
        simp only [hLrot₁_eq, List.getElem_map]
      exact fourSplit_adj_inr_false_inl.mp (hget ▸ hk)
    exact hA_rot ⟨k.val, hk_len⟩ hwA
  obtain ⟨R₁, d₁, hnd₁, hlen₁, hx₁_mem, hcov₁⟩ :=
    exists_planarMap_insertVertex_in_simpleFace x₁ Rxy₁ d_rot₁ hnd_rot₁ hlen_rot₁
      hdeg_x₁ hcov_x₁ q' hq_x₁
  obtain ⟨b₁, hb₁B, _, _, _⟩ := (Set.one_lt_ncard (Set.toFinite B)).mp (by omega)
  have hb₁_ne_v0 : b₁ ≠ v₀ := (hB_sub hb₁B).ne'
  have hdeg_y : ∃ u₁ u₂ : V_K, u₁ ≠ u₂ ∧
      K.Adj (Sum.inr true) u₁ ∧ K.Adj (Sum.inr true) u₂ :=
    ⟨Sum.inr false, Sum.inl ⟨b₁, hb₁_ne_v0⟩, by simp,
      fourSplit_adj_inr_inr.mpr (by decide), fourSplit_adj_inr_true_inl.mpr hb₁B⟩
  have hcov_y : ∀ w : S_not_true, K.Adj (Sum.inr true) w.val → w ∈ faceWalkList R₁ d₁ := by
    intro w hw
    by_cases hwx : w = x₁
    · exact hwx ▸ hx₁_mem
    · have hwB : (e1.symm ⟨w, hwx⟩).val ∈ B := by
        rcases w with ⟨u | b, h1⟩
        · exact fourSplit_adj_inr_true_inl.mp hw
        · cases b
          · exact (hwx (Subtype.ext rfl)).elim
          · exact (h1 rfl).elim
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (hcov (e1.symm ⟨w, hwx⟩) (hB_sub hwB))
      let k := (j + m - p.val) % m
      have hk_lt : k < L_rot.length := by rw [hlen_rot]; exact Nat.mod_lt _ (by omega)
      have hget_k : L_rot[k]'hk_lt = e1.symm ⟨w, hwx⟩ := by
        rw [hget_rot k hk_lt]
        have hpk : (p.val + k) % m = j := by
          dsimp only [k]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show p.val + (j + m - p.val) = j + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        simpa only [Lxy, hpk] using hj_eq
      have hord : q' ≤ k ∨ k = 0 := hB_rot ⟨k, hk_lt⟩ (by rw [hget_k]; exact hwB)
      have hk_lt1 : k < (faceWalkList Rxy₁ d_rot₁).length := by
        rw [hLrot₁_eq, List.length_map]; exact hk_lt
      have hmem := hcov₁ ⟨k, hk_lt1⟩ hord
      have hval : ((faceWalkList Rxy₁ d_rot₁)[k]'hk_lt1).val = w := by
        simp only [hLrot₁_eq, List.getElem_map, hget_k, e1.apply_symm_apply]
      exact hval ▸ hmem
  obtain ⟨RK, _, _, _, _, _⟩ :=
    exists_planarMap_insertVertex_in_simpleFace (Sum.inr true : V_K) R₁ d₁ hnd₁ hlen₁
      hdeg_y hcov_y (faceWalkList R₁ d₁).length (fun k _ ↦ k.isLt.le)
  have hK_conn : K.Connected := by
    rw [connected_iff]
    refine ⟨fun u v ↦ ?_, ⟨Sum.inr false⟩⟩
    have hto : ∀ z : V_K, K.Reachable (Sum.inr false) z := by
      rintro (w | (_ | _))
      · obtain ⟨pw⟩ := hH₀_conn.preconnected ⟨a₁, ha₁_ne_v0⟩ w
        have hwalk : ∀ {s t : ({v₀}ᶜ : Set U)}, (H.induce ({v₀}ᶜ : Set U)).Walk s t →
            K.Reachable (Sum.inl s) (Sum.inl t) := by
          intro s t qw
          induction qw with
          | nil => exact .refl _
          | cons hst _ ih =>
            exact (Adj.reachable (fourSplit_adj_inl_inl.mpr hst)).trans ih
        exact (Adj.reachable (fourSplit_adj_inr_false_inl.mpr ha₁A)).trans (hwalk pw)
      · exact .refl _
      · exact Adj.reachable (fourSplit_adj_inr_inr.mpr (by decide))
    exact (hto u).symm.trans (hto v)
  exact hnot_plan (planarMap_isTopologicallyPlanar RK hK_conn
    ⟨⟨(Sum.inr false, Sum.inr true), fourSplit_adj_inr_inr.mpr (by decide)⟩⟩)

lemma connected_singleton_induce {U : Type*} {G : SimpleGraph U} (u : U) :
    (G.induce ({u} : Set U)).Connected := by
  rw [connected_iff]
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨u, rfl⟩⟩⟩
  rw [Set.mem_singleton_iff] at ha hb; subst ha hb; exact .refl _

lemma connected_splitSlide_image_of_induce {U : Type*} {H : SimpleGraph U} {v₀ : U}
    {P Q : Set U} {x₀ : U} {S : Set ({v₀}ᶜ : Set U)}
    (hS : ((H.induce ({v₀}ᶜ : Set U)).induce S).Connected) :
    ((splitSlide H v₀ P Q x₀).induce (Subtype.val '' S)).Connected := by
  obtain ⟨⟨s₀, hs₀⟩⟩ := hS.nonempty
  let f : (H.induce ({v₀}ᶜ : Set U)).induce S →g
      (splitSlide H v₀ P Q x₀).induce (Subtype.val '' S) :=
    { toFun := fun z ↦ ⟨z.val.val, ⟨z.val, z.property, rfl⟩⟩
      map_rel' := fun {a b} hab ↦ by
        change (splitSlide H v₀ P Q x₀).Adj a.val.val b.val.val
        rw [splitSlide_adj_iff]
        exact ⟨(H.ne_of_adj hab), Or.inr (Or.inr ⟨a.val.property, b.val.property, Or.inl hab⟩)⟩ }
  rw [connected_iff]
  refine ⟨fun ⟨u, a, ha, hua⟩ ⟨v, b, hb, hvb⟩ ↦ ?_, ⟨⟨s₀.val, ⟨s₀, hs₀, rfl⟩⟩⟩⟩
  subst hua hvb
  exact Reachable.map f (hS.preconnected ⟨a, ha⟩ ⟨b, hb⟩)

private def bipartiteSixOrd : Fin 3 ⊕ Fin 3 → ℕ
  | .inl i => i.val
  | .inr j => j.val + 3

private lemma bipartiteSixOrd_injective : Function.Injective bipartiteSixOrd := by
  rintro (i | j) (i' | j') h <;> dsimp only [bipartiteSixOrd] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

lemma not_isTopologicallyPlanar_splitSlide_of_cyc_altQuad {U : Type*} [Finite U]
    {H : SimpleGraph U} (hH4 : H.IsVertexConnected 4) (hHplan : H.IsTopologicallyPlanar)
    {v₀ : U} {P Q : Set U} (hP : P ⊆ H.neighborSet v₀) (hQ : Q ⊆ H.neighborSet v₀)
    (MH : PlanarMap (H.induce ({v₀}ᶜ : Set U)))
    (d₀ : (H.induce ({v₀}ᶜ : Set U)).Dart)
    (hnd : (faceWalkList MH d₀).Nodup) (hlen : 3 ≤ (faceWalkList MH d₀).length)
    {u₀ u₁ u₂ u₃ : Fin (faceWalkList MH d₀).length}
    {x₀ : U} (hx₀_eq : ((faceWalkList MH d₀)[u₀.val]'u₀.isLt).val = x₀)
    (hu₀P : x₀ ∈ P)
    (hu₁Q : ((faceWalkList MH d₀)[u₁.val]'u₁.isLt).val ∈ Q)
    (hu₂P : ((faceWalkList MH d₀)[u₂.val]'u₂.isLt).val ∈ P)
    (hu₃Q : ((faceWalkList MH d₀)[u₃.val]'u₃.isLt).val ∈ Q)
    (h01 : 0 < cycDist u₀ u₁) (h12 : cycDist u₀ u₁ < cycDist u₀ u₂)
    (h23 : cycDist u₀ u₂ < cycDist u₀ u₃) :
    ¬ (splitSlide H v₀ P Q x₀).IsTopologicallyPlanar ∧
      5 ≤ ((splitSlide H v₀ P Q x₀).neighborSet x₀).ncard := by
  let L := faceWalkList MH d₀
  let m := L.length
  have hm_len : (faceWalkList MH d₀).length = m := rfl
  have hne_v₀ : ∀ z : ({v₀}ᶜ : Set U), z.val ≠ v₀ :=
      fun z h ↦ z.property (Set.mem_singleton_iff.mpr h)
  let H₀ := H.induce ({v₀}ᶜ : Set U)
  let cyc : Fin m → ({v₀}ᶜ : Set U) := fun k ↦ L[k.val]'k.isLt
  have hx₀_cyc : (cyc u₀).val = x₀ := hx₀_eq
  have hx₀_ne_v₀ : x₀ ≠ v₀ := hx₀_cyc ▸ hne_v₀ (cyc u₀)
  let a₂ := (cyc u₂).val
  let H' := splitSlide H v₀ P Q x₀
  have hlt3 : cycDist u₀ u₃ < m := hm_len ▸ cycDist_lt u₀ u₃
  have hm4 : 4 ≤ m := by omega
  have hm0 : 0 < m := by omega
  have hsub_mod : ∀ a b : ℕ, b ≤ a → a < m → (a + m - b) % m = a - b := fun a b _ _ ↦ by
    rw [show a + m - b = m + (a - b) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hmod_lt : ∀ a : ℕ, a < m → a % m = a := fun _ ha ↦ Nat.mod_eq_of_lt ha
  have hcyc_inj : Function.Injective cyc := fun a b h ↦ Fin.ext (hnd.getElem_inj_iff.mp h)
  have hcyc_adj : ∀ k : Fin m, H₀.Adj (cyc k) (cyc ⟨(k.val + 1) % m, Nat.mod_lt _ hm0⟩) :=
    fun k ↦ faceWalk_adj_mod MH d₀ hnd hlen k
  let u₀' : Fin m := ⟨(u₀.val + 1) % m, Nat.mod_lt _ hm0⟩
  let u₂' : Fin m := ⟨(u₂.val + 1) % m, Nat.mod_lt _ hm0⟩
  have hd_u₀' : cycDist u₀ u₀' = 1 := cycDist_shift u₀ (by omega)
  have hd_u₂_step : cycDist u₂ u₂' = 1 := cycDist_shift u₂ (by omega)
  have hd_u₂' : cycDist u₀ u₂' = cycDist u₀ u₂ + 1 := by
    have hsum : (u₀.val + (cycDist u₀ u₂ + 1)) % m = u₂'.val := by
      dsimp only [u₂']
      rw [← add_assoc, Nat.add_mod (u₀.val + cycDist u₀ u₂), shift_cycDist_val u₀ u₂,
        Nat.mod_eq_of_lt (by omega : 1 < m)]
    have hs := cycDist_shift u₀ (k := cycDist u₀ u₂ + 1) (by omega)
    convert hs using 2; exact Fin.ext hsum.symm
  obtain ⟨hd01, hd02, hd03, hd12, hd13, hd23⟩ :=
    disjoint_cycleArc_quad (c := cyc) hcyc_inj (u₀ := u₀) (u₁ := u₀') (u₂ := u₂) (u₃ := u₂')
      (by omega) (by omega) (by omega)
  let J₁ := cycleArc cyc u₀' u₂
  let J₃ := cycleArc cyc u₂' u₀
  let K_ext : Set ({v₀}ᶜ : Set U) := (Set.range cyc)ᶜ
  have hu₀_mem_A₀ : cyc u₀ ∈ cycleArc cyc u₀ u₀' := ⟨u₀, by rw [cycDist_self]; omega, rfl⟩
  have hu₂_mem_A₂ : cyc u₂ ∈ cycleArc cyc u₂ u₂' :=
    ⟨u₂, by rw [cycDist_self, hd_u₂_step]; omega, rfl⟩
  have hu₁_mem_J₁ : cyc u₁ ∈ J₁ := by
    refine ⟨u₁, ?_, rfl⟩
    rw [cycDist_rel u₀ u₀' u₁, cycDist_rel u₀ u₀' u₂, hd_u₀',
      hsub_mod _ _ (by omega) (by omega), hsub_mod _ _ (by omega) (by omega)]
    omega
  have hu₃_mem_J₃ : cyc u₃ ∈ J₃ := by
    refine ⟨u₃, ?_, rfl⟩
    rw [cycDist_rel u₀ u₂' u₃, cycDist_rel u₀ u₂' u₀, cycDist_self, zero_add, hd_u₂',
      hsub_mod _ _ (by omega) (by omega), hmod_lt _ (by omega)]
    omega
  have hu₂'_mem_J₃ : cyc u₂' ∈ J₃ := by
    refine ⟨u₂', ?_, rfl⟩
    rw [cycDist_self, cycDist_rel u₀ u₂' u₀, cycDist_self, zero_add, hd_u₂',
      hmod_lt _ (by omega)]
    omega
  have hu₀'_ne_u₂ : u₀' ≠ u₂ := fun h ↦ by rw [h] at hd_u₀'; omega
  have hu₂'_ne_u₀ : u₂' ≠ u₀ := fun h ↦ by rw [h, cycDist_self] at hd_u₂'; omega
  have hne_a2_x0 : a₂ ≠ x₀ := fun h ↦ by
    have hu20 : u₂ = u₀ := hcyc_inj (Subtype.ext (h.trans hx₀_cyc.symm))
    rw [hu20, cycDist_self] at h12; omega
  have hnot_plan : ¬ H'.IsTopologicallyPlanar := by
    intro hp'
    let B : Fin 3 ⊕ Fin 3 → Set U
      | .inl ⟨0, _⟩ => {v₀}
      | .inl ⟨1, _⟩ => {a₂}
      | .inl _ => Subtype.val '' K_ext
      | .inr ⟨0, _⟩ => {x₀}
      | .inr ⟨1, _⟩ => Subtype.val '' J₁
      | .inr _ => Subtype.val '' J₃
    refine hp'.not_isMinor_completeBipartiteGraph_fin3 ((isMinor_iff _ _).mpr ⟨B, ?_⟩)
    rw [isMinorModel_iff]
    obtain ⟨k₀, hk₀_mem, hadj_u0_k0⟩ := exists_adj_compl_link hH4 MH d₀ hnd hlen u₀
    obtain ⟨k₁, hk₁_mem, hadj_u1_k1⟩ := exists_adj_compl_link hH4 MH d₀ hnd hlen u₁
    obtain ⟨k₃, hk₃_mem, hadj_u3_k3⟩ := exists_adj_compl_link hH4 MH d₀ hnd hlen u₃
    obtain ⟨z₁, hz₁_mem, hadj_z1_u2⟩ := exists_adj_cycleArc_end' hm0 hcyc_adj hu₀'_ne_u₂
    have hH₀_to_H' : ∀ {p q : ({v₀}ᶜ : Set U)}, H₀.Adj p q → H'.Adj p.val q.val := fun {p q} hpq ↦
      splitSlide_adj_iff.mpr ⟨H.ne_of_adj hpq, Or.inr (Or.inr ⟨hne_v₀ p, hne_v₀ q, Or.inl hpq⟩)⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (⟨_ | _ | _ | i', hi⟩ | ⟨_ | _ | _ | j', hj⟩)
      · exact ⟨v₀, rfl⟩
      · exact ⟨a₂, rfl⟩
      · exact ⟨k₀.val, k₀, hk₀_mem, rfl⟩
      · exact absurd hi (by omega)
      · exact ⟨x₀, rfl⟩
      · exact ⟨(cyc u₁).val, cyc u₁, hu₁_mem_J₁, rfl⟩
      · exact ⟨(cyc u₃).val, cyc u₃, hu₃_mem_J₃, rfl⟩
      · exact absurd hj (by omega)
    · rintro (⟨_ | _ | _ | i', hi⟩ | ⟨_ | _ | _ | j', hj⟩)
      · exact connected_singleton_induce v₀
      · exact connected_singleton_induce a₂
      · exact connected_splitSlide_image_of_induce (connected_induce_compl_link hH4 MH d₀ hnd hlen)
      · exact absurd hi (by omega)
      · exact connected_singleton_induce x₀
      · exact connected_splitSlide_image_of_induce
          (connected_induce_cycleArc' hm0 hcyc_adj hu₀'_ne_u₂)
      · exact connected_splitSlide_image_of_induce
          (connected_induce_cycleArc' hm0 hcyc_adj hu₂'_ne_u₀)
      · exact absurd hj (by omega)
    · have hsub_rng : ∀ a b : Fin m, cycleArc cyc a b ⊆ Set.range cyc :=
        fun _ _ _ ⟨k, _, hkw⟩ ↦ ⟨k, hkw⟩
      have hdj_v₀_sub : ∀ S : Set ({v₀}ᶜ : Set U), Disjoint ({v₀} : Set U) (Subtype.val '' S) :=
        fun _ ↦ Set.disjoint_singleton_left.mpr fun ⟨z, _, hzv⟩ ↦ hne_v₀ z hzv
      suffices hlt_dj : ∀ u w : Fin 3 ⊕ Fin 3,
          bipartiteSixOrd u < bipartiteSixOrd w → Disjoint (B u) (B w) by
        intro u w huw
        rcases lt_or_gt_of_ne (bipartiteSixOrd_injective.ne huw) with h1 | h2
        · exact hlt_dj u w h1
        · exact (hlt_dj w u h2).symm
      rintro (⟨_ | _ | _ | i', hi⟩ | ⟨_ | _ | _ | j', hj⟩)
        (⟨_ | _ | _ | i₂', hi₂⟩ | ⟨_ | _ | _ | j₂', hj₂⟩) hlt
      all_goals dsimp only [bipartiteSixOrd] at hlt
      all_goals try omega
      · exact Set.disjoint_singleton.mpr (hne_v₀ (cyc u₂)).symm
      · exact hdj_v₀_sub K_ext
      · exact Set.disjoint_singleton.mpr hx₀_ne_v₀.symm
      · exact hdj_v₀_sub J₁
      · exact hdj_v₀_sub J₃
      · exact Set.disjoint_singleton_left.mpr fun ⟨z, hzK, hza⟩ ↦
          hzK ⟨u₂, Subtype.ext hza.symm⟩
      · exact Set.disjoint_singleton.mpr hne_a2_x0
      · exact Set.disjoint_singleton_left.mpr fun ⟨z, hz, hza⟩ ↦
          Set.disjoint_left.mp hd12 hz (Subtype.ext hza ▸ hu₂_mem_A₂)
      · exact Set.disjoint_singleton_left.mpr fun ⟨z, hz, hza⟩ ↦
          Set.disjoint_left.mp hd23 hu₂_mem_A₂ (Subtype.ext hza ▸ hz)
      · exact Set.disjoint_singleton_right.mpr fun ⟨z, hzK, hzx⟩ ↦
          hzK ⟨u₀, Subtype.ext (hx₀_cyc.trans hzx.symm)⟩
      · exact Set.disjoint_image_of_injective Subtype.val_injective
          (Set.disjoint_left.mpr fun _ hK hJ ↦ hK (hsub_rng _ _ hJ))
      · exact Set.disjoint_image_of_injective Subtype.val_injective
          (Set.disjoint_left.mpr fun _ hK hJ ↦ hK (hsub_rng _ _ hJ))
      · exact Set.disjoint_singleton_left.mpr fun ⟨z, hz, hzx⟩ ↦
          Set.disjoint_left.mp hd01 hu₀_mem_A₀ (Subtype.ext (hzx.trans hx₀_cyc.symm) ▸ hz)
      · exact Set.disjoint_singleton_left.mpr fun ⟨z, hz, hzx⟩ ↦
          Set.disjoint_left.mp hd03 hu₀_mem_A₀ (Subtype.ext (hzx.trans hx₀_cyc.symm) ▸ hz)
      · exact Set.disjoint_image_of_injective Subtype.val_injective hd13
    · have hmem_adj : ∀ (i j : Fin 3), ∃ p ∈ B (.inl i), ∃ q ∈ B (.inr j), H'.Adj p q := by
        rintro ⟨_ | _ | _ | i', hi⟩ ⟨_ | _ | _ | j', hj⟩
        all_goals try omega
        · exact ⟨v₀, rfl, x₀, rfl,
            splitSlide_adj_iff.mpr ⟨hx₀_ne_v₀.symm, Or.inl ⟨rfl, Or.inl rfl⟩⟩⟩
        · exact ⟨v₀, rfl, (cyc u₁).val, ⟨cyc u₁, hu₁_mem_J₁, rfl⟩,
            splitSlide_adj_iff.mpr ⟨(hne_v₀ (cyc u₁)).symm, Or.inl ⟨rfl, Or.inr hu₁Q⟩⟩⟩
        · exact ⟨v₀, rfl, (cyc u₃).val, ⟨cyc u₃, hu₃_mem_J₃, rfl⟩,
            splitSlide_adj_iff.mpr ⟨(hne_v₀ (cyc u₃)).symm, Or.inl ⟨rfl, Or.inr hu₃Q⟩⟩⟩
        · exact ⟨a₂, rfl, x₀, rfl, splitSlide_adj_iff.mpr
            ⟨hne_a2_x0, Or.inr (Or.inr ⟨hne_v₀ (cyc u₂), hx₀_ne_v₀,
              Or.inr (Or.inr ⟨rfl, hu₂P⟩)⟩)⟩⟩
        · exact ⟨a₂, rfl, z₁.val, ⟨z₁, hz₁_mem, rfl⟩, hH₀_to_H' hadj_z1_u2.symm⟩
        · exact ⟨a₂, rfl, (cyc u₂').val, ⟨cyc u₂', hu₂'_mem_J₃, rfl⟩, hH₀_to_H' (hcyc_adj u₂)⟩
        · exact ⟨k₀.val, ⟨k₀, hk₀_mem, rfl⟩, x₀, rfl, hx₀_cyc ▸ hH₀_to_H' hadj_u0_k0.symm⟩
        · exact ⟨k₁.val, ⟨k₁, hk₁_mem, rfl⟩, (cyc u₁).val, ⟨cyc u₁, hu₁_mem_J₁, rfl⟩,
            hH₀_to_H' hadj_u1_k1.symm⟩
        · exact ⟨k₃.val, ⟨k₃, hk₃_mem, rfl⟩, (cyc u₃).val, ⟨cyc u₃, hu₃_mem_J₃, rfl⟩,
            hH₀_to_H' hadj_u3_k3.symm⟩
      rintro (i | j) (i' | j') hadj
      · simp at hadj
      · exact hmem_adj i j'
      · obtain ⟨p, hp, q, hq, hpq⟩ := hmem_adj i' j
        exact ⟨q, hq, p, hp, hpq.symm⟩
      · simp at hadj
  refine ⟨hnot_plan, ?_⟩
  have hex_nonadj : ∃ a ∈ P, a ≠ x₀ ∧ ¬ H.Adj x₀ a := by
    by_contra! hall
    have hle : H' ≤ H := splitSlide_le_of_subset_neighborSet hP hQ hu₀P
      fun a ⟨haP, hax⟩ ↦ hall a haP hax
    exact hnot_plan (hHplan.mono hle)
  obtain ⟨a, haP, hax, hnadj⟩ := hex_nonadj
  exact five_le_ncard_neighborSet_splitSlide hP hu₀P haP hax hnadj (hH4.le_ncard_neighborSet x₀)

end PlanarLinkEscape

end PaperLib.Combinatorics.GraphMinor
