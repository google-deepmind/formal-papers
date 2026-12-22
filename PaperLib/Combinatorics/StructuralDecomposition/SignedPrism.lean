/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.BinaryDuality

/-!
# Odd `K₄` and the Signed Triangular Prism

This module proves the two finite base-case excluded-minor results for signed binary coextensions:

1. **Odd `K₄` isomorphism** (`Matroid.oddK4_isIso_fanoDual`): the signed binary coextension of
   `K₄` with all edges odd is isomorphic to the dual Fano matroid `fanoMatroid✶`.
2. **Signed triangular prism** (`Matroid.signedPrism_hasIsoMinor_k5_or_fanoDual`): for any
   signature on `triangularPrism` making both triangles odd, `signedCoext triangularPrism sig` has
   a minor isomorphic to either `M*(K₅)` or `fanoMatroid✶`.
-/

@[expose] public section

open Set Function
open scoped Graph Matroid symmDiff

namespace Matroid

/-! ### 1. Odd `K₄` Isomorphism with `fanoMatroid✶` -/

section OddK4

private abbrev k4Graph : Graph (Fin 4) (Sym2 (Fin 4)) :=
  Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))

private lemma k4_isLink {a b : Fin 4} (hab : a ≠ b) : k4Graph.IsLink s(a, b) a b := by
  rw [Graph.ofSimpleGraph_isLink]; exact ⟨rfl, hab⟩

private lemma k4_edgeSet_eq : E(k4Graph) =
    {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)} := by
  ext e; refine e.ind fun a b ↦ ?_
  change a ≠ b ↔ s(a, b) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)} :
    Set (Sym2 (Fin 4)))
  revert a b; decide

private lemma k4_graphIncVec {a b : Fin 4} (hab : a ≠ b) (v : Fin 4) :
    graphIncVec k4Graph s(a, b) v =
      (if v = a then (1 : ZMod 2) else 0) + (if v = b then 1 else 0) := by
  rw [graphIncVec_of_isLink (k4_isLink hab) v]
  congr 1
  · by_cases h : v = a <;> simp [h]
  · by_cases h : v = b <;> simp [h]

private def k4EdgeList : Fin 7 → Option (Sym2 (Fin 4))
  | 0 => some s(1, 2) | 1 => some s(1, 3) | 2 => some s(2, 3)
  | 3 => some s(0, 1) | 4 => some s(0, 3) | 5 => some s(0, 2) | 6 => none

private lemma k4EdgeList_mem (i : Fin 7) : k4EdgeList i ∈ signedCoextGround k4Graph := by
  rw [signedCoextGround_def, k4_edgeSet_eq]; fin_cases i <;> simp [k4EdgeList]

private lemma k4EdgeList_inj : Injective k4EdgeList := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [k4EdgeList]

private lemma signedCoext_iso_of_equiv {α β γ : Type*} {G : Graph α β} [Finite E(G)]
    {sig : Set β} {M : Matroid γ} [M.Finite] (hM : M.IsBinary)
    (e : M.E ≃ signedCoextGround G)
    (hiff : ∀ w : M.E → ZMod 2, w ∈ M.binaryCycleSpace ↔
      (fun y : signedCoextGround G ↦ w (e.symm y)) ∈ signedCoextSpace G sig) :
    M.IsIso (signedCoext G sig) := by
  let e' : M.E ≃ (signedCoext G sig).E :=
    e.trans (Equiv.subtypeEquivRight fun x ↦ by rw [signedCoext_ground])
  refine ⟨isoOfBinaryCycleSpaceEquiv hM (signedCoext_isBinary G sig) e' fun w ↦ ?_⟩
  have hgen : ∀ (N : Matroid (Option β)) (hN : N = signedCoext G sig)
      (hE : N.E = signedCoextGround G) (u : N.E → ZMod 2),
      u ∈ N.binaryCycleSpace ↔
        (fun y : signedCoextGround G ↦ u ⟨y.val, hE.symm ▸ y.property⟩) ∈
          signedCoextSpace G sig := by
    rintro _ rfl _ u
    rw [signedCoext_binaryCycleSpace]; rfl
  rw [hgen (signedCoext G sig) rfl (signedCoext_ground G sig)]
  have hEq : (fun y : signedCoextGround G ↦
      w (e'.symm ⟨y.val, (signedCoext_ground G sig).symm ▸ y.property⟩)) =
      (fun y : signedCoextGround G ↦ w (e.symm y)) := by
    ext y; congr 1
  rw [hEq]; exact hiff w

private noncomputable def k4ToFanoEquiv :
    fanoMatroid✶.E ≃ signedCoextGround k4Graph := by
  refine Equiv.ofBijective (fun x ↦ ⟨k4EdgeList x.val, k4EdgeList_mem x.val⟩) ⟨?_, ?_⟩
  · intro x y h; apply Subtype.ext; exact k4EdgeList_inj (Subtype.mk.inj h)
  · rintro ⟨x, hx⟩
    rw [signedCoextGround_def, k4_edgeSet_eq] at hx
    rcases hx with rfl | ⟨e, he, rfl⟩
    · exact ⟨⟨6, mem_univ _⟩, rfl⟩
    · rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨3, mem_univ _⟩, rfl⟩
      · exact ⟨⟨5, mem_univ _⟩, rfl⟩
      · exact ⟨⟨4, mem_univ _⟩, rfl⟩
      · exact ⟨⟨0, mem_univ _⟩, rfl⟩
      · exact ⟨⟨1, mem_univ _⟩, rfl⟩
      · exact ⟨⟨2, mem_univ _⟩, rfl⟩

/-- **Odd `K₄` isomorphism**: the signed binary coextension of `K₄` with all edges odd is
isomorphic to the dual Fano matroid `fanoMatroid✶`. -/
theorem oddK4_isIso_fanoDual :
    (signedCoext (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4)))
      E(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4)))).IsIso fanoMatroid✶ := by
  classical
  have hfinF : fanoMatroid✶.Finite := ⟨Set.toFinite _⟩
  have hbinF : fanoMatroid✶.IsBinary := isBinary_fanoMatroid.dual
  refine (signedCoext_iso_of_equiv hbinF k4ToFanoEquiv fun w ↦ ?_).symm
  let _ : Fintype k4Graph.cycleMatroid.E := Fintype.ofFinite _
  rw [mem_fanoDual_binaryCycleSpace_iff, mem_signedCoextSpace_iff,
    mem_cycleMatroid_binaryCycleSpace_iff k4Graph]
  have hval : ∀ i : Fin 7,
      w (k4ToFanoEquiv.symm ⟨k4EdgeList i, k4EdgeList_mem i⟩) = w ⟨i, mem_univ i⟩ := fun i ↦ by
    have heq : k4ToFanoEquiv.symm ⟨k4EdgeList i, k4EdgeList_mem i⟩ = ⟨i, mem_univ i⟩ :=
      k4ToFanoEquiv.symm_apply_apply ⟨i, mem_univ i⟩
    rw [heq]
  have hsum_k4 : ∀ (g : k4Graph.cycleMatroid.E → ZMod 2),
      (∑ e : k4Graph.cycleMatroid.E, g e) =
        g ⟨s(1, 2), by rw [Graph.cycleMatroid_ground, k4_edgeSet_eq]; simp⟩ +
        g ⟨s(1, 3), by rw [Graph.cycleMatroid_ground, k4_edgeSet_eq]; simp⟩ +
        g ⟨s(2, 3), by rw [Graph.cycleMatroid_ground, k4_edgeSet_eq]; simp⟩ +
        g ⟨s(0, 1), by rw [Graph.cycleMatroid_ground, k4_edgeSet_eq]; simp⟩ +
        g ⟨s(0, 3), by rw [Graph.cycleMatroid_ground, k4_edgeSet_eq]; simp⟩ +
        g ⟨s(0, 2), by rw [Graph.cycleMatroid_ground, k4_edgeSet_eq]; simp⟩ := by
    intro g
    let e6 : Fin 6 ≃ k4Graph.cycleMatroid.E :=
      Equiv.ofBijective (fun i ↦ ⟨match i with
          | 0 => s(1, 2) | 1 => s(1, 3) | 2 => s(2, 3)
          | 3 => s(0, 1) | 4 => s(0, 3) | 5 => s(0, 2), by
        rw [Graph.cycleMatroid_ground, k4_edgeSet_eq]; fin_cases i <;> simp⟩)
      ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all,
       fun ⟨e, he⟩ ↦ by
        rw [Graph.cycleMatroid_ground, k4_edgeSet_eq] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, rfl⟩
        · exact ⟨5, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩⟩
    rw [← Equiv.sum_comp e6, Fin.sum_univ_six]; rfl
  set w0 := w ⟨0, mem_univ 0⟩; set w1 := w ⟨1, mem_univ 1⟩; set w2 := w ⟨2, mem_univ 2⟩
  set w3 := w ⟨3, mem_univ 3⟩; set w4 := w ⟨4, mem_univ 4⟩
  set w5 := w ⟨5, mem_univ 5⟩; set w6 := w ⟨6, mem_univ 6⟩
  have hdeg : ∀ v : Fin 4,
      (∑ e : k4Graph.cycleMatroid.E,
        w (k4ToFanoEquiv.symm ⟨some e.val, mem_signedCoextGround_some e⟩) *
          graphIncVec k4Graph e.val v) =
      match v with
      | 0 => w3 + w4 + w5
      | 1 => w0 + w1 + w3
      | 2 => w0 + w2 + w5
      | 3 => w1 + w2 + w4 := by
    intro v; rw [hsum_k4]
    have h0 := hval 0; have h1 := hval 1; have h2 := hval 2
    have h3 := hval 3; have h4 := hval 4; have h5 := hval 5
    simp only [k4EdgeList] at h0 h1 h2 h3 h4 h5
    rw [h0, h1, h2, h3, h4, h5,
      k4_graphIncVec (by decide : (1 : Fin 4) ≠ 2),
      k4_graphIncVec (by decide : (1 : Fin 4) ≠ 3),
      k4_graphIncVec (by decide : (2 : Fin 4) ≠ 3),
      k4_graphIncVec (by decide : (0 : Fin 4) ≠ 1),
      k4_graphIncVec (by decide : (0 : Fin 4) ≠ 3),
      k4_graphIncVec (by decide : (0 : Fin 4) ≠ 2)]
    fin_cases v <;> simp [w0, w1, w2, w3, w4, w5]
  have hnone : (∑ e : k4Graph.cycleMatroid.E, if e.val ∈ E(k4Graph) then
      w (k4ToFanoEquiv.symm ⟨some e.val, mem_signedCoextGround_some e⟩) else 0) =
      w0 + w1 + w2 + w3 + w4 + w5 := by
    have hm : ∀ (e : k4Graph.cycleMatroid.E), e.val ∈ E(k4Graph) := fun e ↦ by
      rw [← Graph.cycleMatroid_ground]; exact e.property
    have hcongr : (∑ e : k4Graph.cycleMatroid.E, if e.val ∈ E(k4Graph) then
        w (k4ToFanoEquiv.symm ⟨some e.val, mem_signedCoextGround_some e⟩) else 0) =
        ∑ e : k4Graph.cycleMatroid.E,
          w (k4ToFanoEquiv.symm ⟨some e.val, mem_signedCoextGround_some e⟩) :=
      Finset.sum_congr rfl fun e _ ↦ by simp only [hm e, ↓reduceIte]
    rw [hcongr, hsum_k4]
    have h0 := hval 0; have h1 := hval 1; have h2 := hval 2
    have h3 := hval 3; have h4 := hval 4; have h5 := hval 5
    simp only [k4EdgeList] at h0 h1 h2 h3 h4 h5
    rw [h0, h1, h2, h3, h4, h5]
  have hval6 : w (k4ToFanoEquiv.symm ⟨none, mem_insert _ _⟩) = w6 := hval 6
  rw [hval6, hnone]
  constructor
  · rintro ⟨c, hc⟩
    have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2
    have hc3 := hc 3; have hc4 := hc 4; have hc5 := hc 5; have hc6 := hc 6
    simp only [Fin.sum_univ_three] at hc0 hc1 hc2 hc3 hc4 hc5 hc6
    change w0 = _ at hc0; change w1 = _ at hc1; change w2 = _ at hc2
    change w3 = _ at hc3; change w4 = _ at hc4; change w5 = _ at hc5; change w6 = _ at hc6
    refine ⟨fun v ↦ ?_, ?_⟩
    · rw [hdeg v, hc0, hc1, hc2, hc3, hc4, hc5]
      generalize c 0 = a; generalize c 1 = b; generalize c 2 = d
      fin_cases v <;> (revert a b d; decide)
    · rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
      generalize c 0 = a; generalize c 1 = b; generalize c 2 = d; revert a b d; decide
  · rintro ⟨hd, hn⟩
    have hd1 : w0 + w1 + w3 = 0 := by simpa only [hdeg 1] using hd 1
    have hd2 : w0 + w2 + w5 = 0 := by simpa only [hdeg 2] using hd 2
    have hd3 : w1 + w2 + w4 = 0 := by simpa only [hdeg 3] using hd 3
    have hlin3 : ∀ a b c : ZMod 2, a + b + c = 0 → c = a + b := by decide
    have hw3 : w3 = w0 + w1 := hlin3 w0 w1 w3 hd1
    have hw4 : w4 = w1 + w2 := hlin3 w1 w2 w4 hd3
    have hw5 : w5 = w0 + w2 := hlin3 w0 w2 w5 hd2
    have hw6 : w6 = w0 + w1 + w2 := by
      rw [hn, hw3, hw4, hw5]
      generalize w0 = a; generalize w1 = b; generalize w2 = d; revert a b d; decide
    refine ⟨![w0, w1, w2], fun i ↦ ?_⟩
    rw [Fin.sum_univ_three]
    fin_cases i
    · change w0 = w0 * 1 + w1 * 0 + w2 * 0; ring
    · change w1 = w0 * 0 + w1 * 1 + w2 * 0; ring
    · change w2 = w0 * 0 + w1 * 0 + w2 * 1; ring
    · change w3 = w0 * 1 + w1 * 1 + w2 * 0; rw [hw3]; ring
    · change w4 = w0 * 0 + w1 * 1 + w2 * 1; rw [hw4]; ring
    · change w5 = w0 * 1 + w1 * 0 + w2 * 1; rw [hw5]; ring
    · change w6 = w0 * 1 + w1 * 1 + w2 * 1; rw [hw6]; ring

end OddK4

/-! ### 2. Signed Triangular Prism -/

section SignedPrism

/-- The simple triangular prism graph on `Fin 6`: triangles `{0, 1, 2}` and `{3, 4, 5}` joined
by the matching `0–3, 1–4, 2–5`. -/
def triangularPrismSimple : SimpleGraph (Fin 6) where
  Adj u v := (u.val / 3 = v.val / 3 ∨ u.val % 3 = v.val % 3) ∧ u ≠ v
  symm := ⟨fun _ _ h ↦ ⟨h.1.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr h2.symm), h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- The triangular prism as a `Graph (Fin 6) (Sym2 (Fin 6))`. -/
def triangularPrism : Graph (Fin 6) (Sym2 (Fin 6)) :=
  Graph.ofSimpleGraph triangularPrismSimple

/-- Definitional equation for `triangularPrism`. -/
theorem triangularPrism_def : triangularPrism = Graph.ofSimpleGraph triangularPrismSimple := rfl

/-- A signature `sig` on the triangular prism has both triangles `{0, 1, 2}` and `{3, 4, 5}`
odd. -/
def IsOddPrismSig (sig : Set (Sym2 (Fin 6))) : Prop :=
  Odd (({s((0 : Fin 6), 1), s(1, 2), s(0, 2)} ∩ sig).ncard) ∧
  Odd (({s((3 : Fin 6), 4), s(4, 5), s(3, 5)} ∩ sig).ncard)

/-- Adjacency characterization for `triangularPrismSimple`. -/
@[simp] theorem triangularPrismSimple_adj_iff (u v : Fin 6) :
    triangularPrismSimple.Adj u v ↔
      (u.val / 3 = v.val / 3 ∨ u.val % 3 = v.val % 3) ∧ u ≠ v := Iff.rfl

/-- Characterization of `IsOddPrismSig`. -/
@[simp] theorem isOddPrismSig_iff (sig : Set (Sym2 (Fin 6))) :
    IsOddPrismSig sig ↔
      Odd (({s((0 : Fin 6), 1), s(1, 2), s(0, 2)} ∩ sig).ncard) ∧
      Odd (({s((3 : Fin 6), 4), s(4, 5), s(3, 5)} ∩ sig).ncard) := Iff.rfl

private lemma prism_isLink {a b : Fin 6}
    (hab : (a.val / 3 = b.val / 3 ∨ a.val % 3 = b.val % 3) ∧ a ≠ b) :
    triangularPrism.IsLink s(a, b) a b := by
  rw [triangularPrism_def, Graph.ofSimpleGraph_isLink]; exact ⟨rfl, hab⟩

private lemma prism_edgeSet_eq : E(triangularPrism) =
    {s(0, 1), s(1, 2), s(0, 2), s(3, 4), s(4, 5), s(3, 5), s(0, 3), s(1, 4), s(2, 5)} := by
  ext e; refine e.ind fun a b ↦ ?_
  change ((a.val / 3 = b.val / 3 ∨ a.val % 3 = b.val % 3) ∧ a ≠ b) ↔
    s(a, b) ∈ ({s(0, 1), s(1, 2), s(0, 2), s(3, 4), s(4, 5), s(3, 5),
      s(0, 3), s(1, 4), s(2, 5)} : Set (Sym2 (Fin 6)))
  revert a b; decide

private lemma prism_graphIncVec {a b : Fin 6}
    (hab : (a.val / 3 = b.val / 3 ∨ a.val % 3 = b.val % 3) ∧ a ≠ b) (v : Fin 6) :
    graphIncVec triangularPrism s(a, b) v =
      (if v = a then (1 : ZMod 2) else 0) + (if v = b then 1 else 0) := by
  rw [graphIncVec_of_isLink (prism_isLink hab) v]
  congr 1
  · by_cases h : v = a <;> simp [h]
  · by_cases h : v = b <;> simp [h]

private noncomputable def prismEdgeEquiv : Fin 9 ≃ triangularPrism.cycleMatroid.E :=
  Equiv.ofBijective (fun i ↦ ⟨match i with
      | 0 => s(0, 1) | 1 => s(1, 2) | 2 => s(0, 2)
      | 3 => s(3, 4) | 4 => s(4, 5) | 5 => s(3, 5)
      | 6 => s(0, 3) | 7 => s(1, 4) | 8 => s(2, 5), by
    rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; fin_cases i <;> simp⟩)
  ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all,
   fun ⟨e, he⟩ ↦ by
    rw [Graph.cycleMatroid_ground, prism_edgeSet_eq] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨8, rfl⟩⟩

private lemma prism_sum_edges (F : Fintype triangularPrism.cycleMatroid.E)
    (g : triangularPrism.cycleMatroid.E → ZMod 2) :
    @Finset.sum _ _ _ (@Finset.univ _ F) g =
      g ⟨s(0, 1), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩ +
      g ⟨s(1, 2), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩ +
      g ⟨s(0, 2), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩ +
      g ⟨s(3, 4), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩ +
      g ⟨s(4, 5), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩ +
      g ⟨s(3, 5), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩ +
      g ⟨s(0, 3), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩ +
      g ⟨s(1, 4), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩ +
      g ⟨s(2, 5), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩ := by
  let _ := F
  rw [← Equiv.sum_comp prismEdgeEquiv, Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

private lemma prism_vertex_deg (F : Fintype triangularPrism.cycleMatroid.E)
    (f : triangularPrism.cycleMatroid.E → ZMod 2) (v : Fin 6) :
    @Finset.sum _ _ _ (@Finset.univ _ F) (fun x ↦ f x * graphIncVec triangularPrism x.val v) =
      match v with
      | 0 => f ⟨s(0, 1), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩ +
             f ⟨s(0, 2), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩ +
             f ⟨s(0, 3), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩
      | 1 => f ⟨s(0, 1), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩ +
             f ⟨s(1, 2), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩ +
             f ⟨s(1, 4), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩
      | 2 => f ⟨s(1, 2), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩ +
             f ⟨s(0, 2), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩ +
             f ⟨s(2, 5), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩
      | 3 => f ⟨s(3, 4), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩ +
             f ⟨s(3, 5), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩ +
             f ⟨s(0, 3), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩
      | 4 => f ⟨s(3, 4), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩ +
             f ⟨s(4, 5), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩ +
             f ⟨s(1, 4), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩
      | 5 => f ⟨s(4, 5), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩ +
             f ⟨s(3, 5), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩ +
             f ⟨s(2, 5), by rw [Graph.cycleMatroid_ground, prism_edgeSet_eq]; simp⟩ := by
  rw [prism_sum_edges F (fun y ↦ f y * graphIncVec triangularPrism y.val v)]
  rw [prism_graphIncVec (by decide), prism_graphIncVec (by decide),
    prism_graphIncVec (by decide), prism_graphIncVec (by decide),
    prism_graphIncVec (by decide), prism_graphIncVec (by decide),
    prism_graphIncVec (by decide), prism_graphIncVec (by decide),
    prism_graphIncVec (by decide)]
  fin_cases v <;> simp

private abbrev k5Graph : Graph (Fin 5) (Sym2 (Fin 5)) :=
  Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 5))

private lemma k5_isLink {a b : Fin 5} (hab : a ≠ b) : k5Graph.IsLink s(a, b) a b := by
  rw [Graph.ofSimpleGraph_isLink]; exact ⟨rfl, hab⟩

private lemma k5_edgeSet_eq : E(k5Graph) =
    {s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 2),
     s(1, 3), s(1, 4), s(2, 3), s(2, 4), s(3, 4)} := by
  ext e; refine e.ind fun a b ↦ ?_
  change a ≠ b ↔ s(a, b) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 2),
    s(1, 3), s(1, 4), s(2, 3), s(2, 4), s(3, 4)} : Set (Sym2 (Fin 5)))
  revert a b; decide

private lemma k5_cut_eval (c : Fin 5 → ZMod 2) {a b : Fin 5} (hab : a ≠ b) :
    (∑ v : Fin 5, c v * graphIncVec k5Graph s(a, b) v) = c a + c b := by
  have hinc : ∀ v : Fin 5, graphIncVec k5Graph s(a, b) v =
      (if v = a then (1 : ZMod 2) else 0) + (if v = b then 1 else 0) := fun v ↦ by
    rw [graphIncVec_of_isLink (k5_isLink hab) v]
    congr 1
    · by_cases h : v = a <;> simp [h]
    · by_cases h : v = b <;> simp [h]
  simp_rw [hinc, mul_add, Finset.sum_add_distrib, zmod2_mul_ite]
  simp

private def k5EdgeList : Fin 10 → Sym2 (Fin 5)
  | 0 => s(0, 1) | 1 => s(0, 2) | 2 => s(0, 3) | 3 => s(0, 4) | 4 => s(1, 2)
  | 5 => s(1, 3) | 6 => s(1, 4) | 7 => s(2, 3) | 8 => s(2, 4) | 9 => s(3, 4)

private def prismGroundList : Fin 10 → Option (Sym2 (Fin 6))
  | 0 => none | 1 => some s(1, 2) | 2 => some s(0, 2) | 3 => some s(0, 1)
  | 4 => some s(4, 5) | 5 => some s(3, 5) | 6 => some s(3, 4) | 7 => some s(2, 5)
  | 8 => some s(1, 4) | 9 => some s(0, 3)

private noncomputable def k5EdgeEquiv : Fin 10 ≃ k5Graph.cycleMatroid✶.E :=
  Equiv.ofBijective (fun i ↦ ⟨k5EdgeList i, by
      rw [dual_ground, Graph.cycleMatroid_ground, k5_edgeSet_eq]
      fin_cases i <;> simp [k5EdgeList]⟩)
    ⟨fun i j h ↦ by
        have h1 := Subtype.mk.inj h
        fin_cases i <;> fin_cases j <;> simp_all [k5EdgeList],
     fun ⟨e, he⟩ ↦ by
        rw [dual_ground, Graph.cycleMatroid_ground, k5_edgeSet_eq] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
        · exact ⟨6, rfl⟩
        · exact ⟨7, rfl⟩
        · exact ⟨8, rfl⟩
        · exact ⟨9, rfl⟩⟩

private noncomputable def prismGroundEquiv :
    Fin 10 ≃ signedCoextGround triangularPrism :=
  Equiv.ofBijective (fun i ↦ ⟨prismGroundList i, by
      rw [signedCoextGround_def, prism_edgeSet_eq]
      fin_cases i <;> simp [prismGroundList]⟩)
    ⟨fun i j h ↦ by
        have h1 := Subtype.mk.inj h
        fin_cases i <;> fin_cases j <;> simp_all [prismGroundList],
     fun ⟨x, hx⟩ ↦ by
        rw [signedCoextGround_def, prism_edgeSet_eq] at hx
        rcases hx with rfl | ⟨e, he, rfl⟩
        · exact ⟨0, rfl⟩
        · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨3, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨6, rfl⟩
          · exact ⟨4, rfl⟩
          · exact ⟨5, rfl⟩
          · exact ⟨9, rfl⟩
          · exact ⟨8, rfl⟩
          · exact ⟨7, rfl⟩⟩

private lemma signedPrism_base_isIso_bondK5 :
    (signedCoext triangularPrism {s((1 : Fin 6), 2), s(4, 5)}).IsIso k5Graph.cycleMatroid✶ := by
  classical
  have hfin5 : k5Graph.cycleMatroid✶.Finite := ⟨Set.toFinite _⟩
  have hbin5 : k5Graph.cycleMatroid✶.IsBinary := (cycleMatroid_isBinary k5Graph).dual
  set sig0 : Set (Sym2 (Fin 6)) := {s(1, 2), s(4, 5)}
  let e10 : k5Graph.cycleMatroid✶.E ≃ signedCoextGround triangularPrism :=
    k5EdgeEquiv.symm.trans prismGroundEquiv
  refine (signedCoext_iso_of_equiv hbin5 e10 fun w ↦ ?_).symm
  let _ : Fintype k5Graph.cycleMatroid.E := Fintype.ofFinite _
  let _ : Fintype triangularPrism.cycleMatroid.E := Fintype.ofFinite _
  rw [mem_cycleMatroid_dual_binaryCycleSpace_iff k5Graph, mem_signedCoextSpace_iff,
    mem_cycleMatroid_binaryCycleSpace_iff triangularPrism]
  have hval : ∀ i : Fin 10,
      w (e10.symm ⟨prismGroundList i, (prismGroundEquiv i).property⟩) = w (k5EdgeEquiv i) := by
    intro i
    have hEq : e10.symm ⟨prismGroundList i, (prismGroundEquiv i).property⟩ = k5EdgeEquiv i := by
      have : (⟨prismGroundList i,
          (prismGroundEquiv i).property⟩ : signedCoextGround triangularPrism) =
          e10 (k5EdgeEquiv i) := by
        simp only [e10, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
      rw [this, Equiv.symm_apply_apply]
    rw [hEq]
  set w01 := w (k5EdgeEquiv 0); set w02 := w (k5EdgeEquiv 1); set w03 := w (k5EdgeEquiv 2)
  set w04 := w (k5EdgeEquiv 3); set w12 := w (k5EdgeEquiv 4); set w13 := w (k5EdgeEquiv 5)
  set w14 := w (k5EdgeEquiv 6); set w23 := w (k5EdgeEquiv 7); set w24 := w (k5EdgeEquiv 8)
  set w34 := w (k5EdgeEquiv 9)
  have h0 := hval 0; have h1 := hval 1; have h2 := hval 2; have h3 := hval 3; have h4 := hval 4
  have h5 := hval 5; have h6 := hval 6; have h7 := hval 7; have h8 := hval 8; have h9 := hval 9
  simp only [prismGroundList] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hdeg : ∀ v : Fin 6,
      (∑ e : triangularPrism.cycleMatroid.E,
        w (e10.symm ⟨some e.val, mem_signedCoextGround_some e⟩) *
          graphIncVec triangularPrism e.val v) =
      match v with
      | 0 => w04 + w03 + w34
      | 1 => w04 + w02 + w24
      | 2 => w02 + w03 + w23
      | 3 => w14 + w13 + w34
      | 4 => w14 + w12 + w24
      | 5 => w12 + w13 + w23 := fun v ↦ by
    rw [prism_vertex_deg _]
    fin_cases v <;> simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9,
      w02, w03, w04, w12, w13, w14, w23, w24, w34]
  have hsig_sum : (∑ e : triangularPrism.cycleMatroid.E,
      if e.val ∈ sig0 then w (e10.symm ⟨some e.val, mem_signedCoextGround_some e⟩) else 0) =
      w02 + w12 := by
    rw [prism_sum_edges _]
    simp only [sig0, mem_insert_iff, mem_singleton_iff, h1, h4, w02, w12]
    simp [show s((0 : Fin 6), 1) ≠ s(1, 2) by decide,
      show s((0 : Fin 6), 1) ≠ s(4, 5) by decide,
      show s((0 : Fin 6), 2) ≠ s(1, 2) by decide,
      show s((0 : Fin 6), 2) ≠ s(4, 5) by decide,
      show s((3 : Fin 6), 4) ≠ s(1, 2) by decide,
      show s((3 : Fin 6), 4) ≠ s(4, 5) by decide,
      show s((3 : Fin 6), 5) ≠ s(1, 2) by decide,
      show s((3 : Fin 6), 5) ≠ s(4, 5) by decide,
      show s((0 : Fin 6), 3) ≠ s(1, 2) by decide,
      show s((0 : Fin 6), 3) ≠ s(4, 5) by decide,
      show s((1 : Fin 6), 4) ≠ s(1, 2) by decide,
      show s((1 : Fin 6), 4) ≠ s(4, 5) by decide,
      show s((2 : Fin 6), 5) ≠ s(1, 2) by decide,
      show s((2 : Fin 6), 5) ≠ s(4, 5) by decide]
  rw [h0, hsig_sum]
  constructor
  · rintro ⟨c, hc⟩
    have hc_at : ∀ i : Fin 10, w (k5EdgeEquiv i) =
        ∑ v : Fin 5, c v * graphIncVec k5Graph (k5EdgeList i) v := fun i ↦
      hc ⟨k5EdgeList i, (dual_ground (M := k5Graph.cycleMatroid)) ▸ (k5EdgeEquiv i).property⟩
    have hc01 : w01 = c 0 + c 1 := (hc_at 0).trans (k5_cut_eval c (by decide))
    have hc02 : w02 = c 0 + c 2 := (hc_at 1).trans (k5_cut_eval c (by decide))
    have hc03 : w03 = c 0 + c 3 := (hc_at 2).trans (k5_cut_eval c (by decide))
    have hc04 : w04 = c 0 + c 4 := (hc_at 3).trans (k5_cut_eval c (by decide))
    have hc12 : w12 = c 1 + c 2 := (hc_at 4).trans (k5_cut_eval c (by decide))
    have hc13 : w13 = c 1 + c 3 := (hc_at 5).trans (k5_cut_eval c (by decide))
    have hc14 : w14 = c 1 + c 4 := (hc_at 6).trans (k5_cut_eval c (by decide))
    have hc23 : w23 = c 2 + c 3 := (hc_at 7).trans (k5_cut_eval c (by decide))
    have hc24 : w24 = c 2 + c 4 := (hc_at 8).trans (k5_cut_eval c (by decide))
    have hc34 : w34 = c 3 + c 4 := (hc_at 9).trans (k5_cut_eval c (by decide))
    refine ⟨fun v ↦ ?_, ?_⟩
    · rw [hdeg v, hc02, hc03, hc04, hc12, hc13, hc14, hc23, hc24, hc34]
      generalize c 0 = a0; generalize c 1 = a1; generalize c 2 = a2
      generalize c 3 = a3; generalize c 4 = a4
      fin_cases v <;> (revert a0 a1 a2 a3 a4; decide)
    · change w01 = w02 + w12; rw [hc01, hc02, hc12]
      generalize c 0 = a0; generalize c 1 = a1; generalize c 2 = a2; revert a0 a1 a2; decide
  · rintro ⟨hd, hn⟩
    have hd0 : w04 + w03 + w34 = 0 := by simpa only [hdeg 0] using hd 0
    have hd1 : w04 + w02 + w24 = 0 := by simpa only [hdeg 1] using hd 1
    have hd2 : w02 + w03 + w23 = 0 := by simpa only [hdeg 2] using hd 2
    have hd4 : w14 + w12 + w24 = 0 := by simpa only [hdeg 4] using hd 4
    have hd5 : w12 + w13 + w23 = 0 := by simpa only [hdeg 5] using hd 5
    have hlin3 : ∀ a b c : ZMod 2, a + b + c = 0 → c = a + b := by decide
    have hlin2 : ∀ a b c : ZMod 2, a = b + c → c = a + b := by decide
    have hw12 : w12 = w01 + w02 := hlin2 w01 w02 w12 hn
    have hw23 : w23 = w02 + w03 := hlin3 w02 w03 w23 hd2
    have hw24 : w24 = w02 + w04 := by
      have h : w02 + w04 + w24 = 0 := by rw [add_comm w02 w04]; exact hd1
      exact hlin3 w02 w04 w24 h
    have hw34 : w34 = w03 + w04 := by
      have h : w03 + w04 + w34 = 0 := by rw [add_comm w03 w04]; exact hd0
      exact hlin3 w03 w04 w34 h
    have hw13 : w13 = w01 + w03 := by
      have h : w13 = w12 + w23 := hlin3 w12 w23 w13 (by rw [← hd5]; ring)
      rw [h, hw12, hw23]
      generalize w01 = a; generalize w02 = b; generalize w03 = d; revert a b d; decide
    have hw14 : w14 = w01 + w04 := by
      have h : w14 = w12 + w24 := hlin3 w12 w24 w14 (by rw [← hd4]; ring)
      rw [h, hw12, hw24]
      generalize w01 = a; generalize w02 = b; generalize w04 = d; revert a b d; decide
    let c : Fin 5 → ZMod 2 := ![0, w01, w02, w03, w04]
    refine ⟨c, fun e ↦ ?_⟩
    have heDual : e.val ∈ k5Graph.cycleMatroid✶.E := by rw [dual_ground]; exact e.property
    obtain ⟨i, hi⟩ := k5EdgeEquiv.surjective ⟨e.val, heDual⟩
    have he1 : e.val = k5EdgeList i := (congr_arg Subtype.val hi).symm
    have hwe : w ⟨e.val, heDual⟩ = w (k5EdgeEquiv i) := congr_arg w hi.symm
    change w ⟨e.val, heDual⟩ = _
    rw [hwe, he1]
    fin_cases i
    · change w01 = ∑ v, c v * graphIncVec k5Graph s(0, 1) v
      rw [k5_cut_eval c (by decide)]; simp [c]
    · change w02 = ∑ v, c v * graphIncVec k5Graph s(0, 2) v
      rw [k5_cut_eval c (by decide)]; simp [c]
    · change w03 = ∑ v, c v * graphIncVec k5Graph s(0, 3) v
      rw [k5_cut_eval c (by decide)]; simp [c]
    · change w04 = ∑ v, c v * graphIncVec k5Graph s(0, 4) v
      rw [k5_cut_eval c (by decide)]; simp [c]
    · change w12 = ∑ v, c v * graphIncVec k5Graph s(1, 2) v
      rw [k5_cut_eval c (by decide)]; exact hw12
    · change w13 = ∑ v, c v * graphIncVec k5Graph s(1, 3) v
      rw [k5_cut_eval c (by decide)]; exact hw13
    · change w14 = ∑ v, c v * graphIncVec k5Graph s(1, 4) v
      rw [k5_cut_eval c (by decide)]; exact hw14
    · change w23 = ∑ v, c v * graphIncVec k5Graph s(2, 3) v
      rw [k5_cut_eval c (by decide)]; exact hw23
    · change w24 = ∑ v, c v * graphIncVec k5Graph s(2, 4) v
      rw [k5_cut_eval c (by decide)]; exact hw24
    · change w34 = ∑ v, c v * graphIncVec k5Graph s(3, 4) v
      rw [k5_cut_eval c (by decide)]; exact hw34

private def twistedEdgeList : Fin 7 → Option (Sym2 (Fin 6))
  | 0 => some s(0, 1) | 1 => some s(0, 2) | 2 => some s(3, 4) | 3 => some s(0, 3)
  | 4 => none | 5 => some s(1, 2) | 6 => some s(3, 5)

private noncomputable def twistedWitness (c : Fin 3 → ZMod 2)
    (x : signedCoextGround triangularPrism) : ZMod 2 :=
  (![c 1 + c 2, c 0 + c 2, c 1, c 0, 0, c 0 + c 1 + c 2, c 2,
     c 0 + c 1 + c 2, c 2, c 0 + c 1] : Fin 10 → ZMod 2) (prismGroundEquiv.symm x)

private lemma twistedWitness_at (c : Fin 3 → ZMod 2) (i : Fin 10)
    (h : prismGroundList i ∈ signedCoextGround triangularPrism) :
    twistedWitness c ⟨prismGroundList i, h⟩ =
      (![c 1 + c 2, c 0 + c 2, c 1, c 0, 0, c 0 + c 1 + c 2, c 2,
         c 0 + c 1 + c 2, c 2, c 0 + c 1] : Fin 10 → ZMod 2) i := by
  have hsub : (⟨prismGroundList i, h⟩ : signedCoextGround triangularPrism) = prismGroundEquiv i :=
    Subtype.ext rfl
  simp only [twistedWitness, hsub, Equiv.symm_apply_apply]

private lemma twisted_hsig_eq (F : Fintype triangularPrism.cycleMatroid.E)
    (z : signedCoextGround triangularPrism → ZMod 2) :
    @Finset.sum _ _ _ (@Finset.univ _ F)
      (fun e ↦ if e.val ∈ ({s((0 : Fin 6), 1), s(3, 5)} : Set (Sym2 (Fin 6))) then
        z ⟨some e.val, mem_signedCoextGround_some e⟩ else 0) =
      z ⟨some s(0, 1), by rw [signedCoextGround_def, prism_edgeSet_eq]; simp⟩ +
      z ⟨some s(3, 5), by rw [signedCoextGround_def, prism_edgeSet_eq]; simp⟩ := by
  rw [prism_sum_edges F]
  simp only [mem_insert_iff, mem_singleton_iff]
  simp [show s((1 : Fin 6), 2) ≠ s(0, 1) by decide,
    show s((1 : Fin 6), 2) ≠ s(3, 5) by decide,
    show s((0 : Fin 6), 2) ≠ s(0, 1) by decide,
    show s((0 : Fin 6), 2) ≠ s(3, 5) by decide,
    show s((3 : Fin 6), 4) ≠ s(0, 1) by decide,
    show s((3 : Fin 6), 4) ≠ s(3, 5) by decide,
    show s((4 : Fin 6), 5) ≠ s(0, 1) by decide,
    show s((4 : Fin 6), 5) ≠ s(3, 5) by decide,
    show s((0 : Fin 6), 3) ≠ s(0, 1) by decide,
    show s((0 : Fin 6), 3) ≠ s(3, 5) by decide,
    show s((1 : Fin 6), 4) ≠ s(0, 1) by decide,
    show s((1 : Fin 6), 4) ≠ s(3, 5) by decide,
    show s((2 : Fin 6), 5) ≠ s(0, 1) by decide,
    show s((2 : Fin 6), 5) ≠ s(3, 5) by decide]

private lemma twistedWitness_mem_space (c : Fin 3 → ZMod 2) :
    twistedWitness c ∈ signedCoextSpace triangularPrism {s((0 : Fin 6), 1), s(3, 5)} := by
  classical
  let _ : Fintype triangularPrism.cycleMatroid.E := Fintype.ofFinite _
  have hw_none : ∀ h, twistedWitness c ⟨none, h⟩ = c 1 + c 2 := twistedWitness_at c 0
  have hw_12 : ∀ h, twistedWitness c ⟨some s(1, 2), h⟩ = c 0 + c 2 := twistedWitness_at c 1
  have hw_02 : ∀ h, twistedWitness c ⟨some s(0, 2), h⟩ = c 1 := twistedWitness_at c 2
  have hw_01 : ∀ h, twistedWitness c ⟨some s(0, 1), h⟩ = c 0 := twistedWitness_at c 3
  have hw_45 : ∀ h, twistedWitness c ⟨some s(4, 5), h⟩ = 0 := twistedWitness_at c 4
  have hw_35 : ∀ h, twistedWitness c ⟨some s(3, 5), h⟩ = c 0 + c 1 + c 2 := twistedWitness_at c 5
  have hw_34 : ∀ h, twistedWitness c ⟨some s(3, 4), h⟩ = c 2 := twistedWitness_at c 6
  have hw_25 : ∀ h, twistedWitness c ⟨some s(2, 5), h⟩ = c 0 + c 1 + c 2 := twistedWitness_at c 7
  have hw_14 : ∀ h, twistedWitness c ⟨some s(1, 4), h⟩ = c 2 := twistedWitness_at c 8
  have hw_03 : ∀ h, twistedWitness c ⟨some s(0, 3), h⟩ = c 0 + c 1 := twistedWitness_at c 9
  rw [mem_signedCoextSpace_iff, mem_cycleMatroid_binaryCycleSpace_iff triangularPrism]
  refine ⟨fun v ↦ ?_, ?_⟩
  · rw [prism_vertex_deg _]
    fin_cases v
    · dsimp only; rw [hw_01, hw_02, hw_03]
      generalize c 0 = a0; generalize c 1 = a1; revert a0 a1; decide
    · dsimp only; rw [hw_01, hw_12, hw_14]
      generalize c 0 = a0; generalize c 2 = a2; revert a0 a2; decide
    · dsimp only; rw [hw_12, hw_02, hw_25]
      generalize c 0 = a0; generalize c 1 = a1; generalize c 2 = a2; revert a0 a1 a2; decide
    · dsimp only; rw [hw_34, hw_35, hw_03]
      generalize c 0 = a0; generalize c 1 = a1; generalize c 2 = a2; revert a0 a1 a2; decide
    · dsimp only; rw [hw_34, hw_45, hw_14]
      generalize c 2 = a2; revert a2; decide
    · dsimp only; rw [hw_45, hw_35, hw_25]
      generalize c 0 = a0; generalize c 1 = a1; generalize c 2 = a2; revert a0 a1 a2; decide
  · rw [twisted_hsig_eq _, hw_01, hw_35]
    exact (hw_none (by rw [signedCoextGround_def]; exact mem_insert _ _)).trans (by
      generalize c 0 = a0; generalize c 1 = a1; generalize c 2 = a2; revert a0 a1 a2; decide)

private lemma twistedEdgeList_mem (i : Fin 7) :
    twistedEdgeList i ∈ signedCoextGround triangularPrism := by
  rw [signedCoextGround_def, prism_edgeSet_eq]; fin_cases i <;> simp [twistedEdgeList]

private lemma twisted_backward_sol (z : signedCoextGround triangularPrism → ZMod 2)
    (hz : z ∈ signedCoextSpace triangularPrism {s((0 : Fin 6), 1), s(3, 5)})
    (hz45 : z ⟨some s(4, 5), by rw [signedCoextGround_def, prism_edgeSet_eq]; simp⟩ = 0) :
    ∃ c : Fin 3 → ZMod 2, ∀ i : Fin 7,
      z ⟨twistedEdgeList i, twistedEdgeList_mem i⟩ = ∑ j : Fin 3, c j * fanoVec i j := by
  classical
  let _ : Fintype triangularPrism.cycleMatroid.E := Fintype.ofFinite _
  obtain ⟨hdeg, hnone⟩ := (mem_signedCoextSpace_iff triangularPrism _).mp hz
  rw [mem_cycleMatroid_binaryCycleSpace_iff triangularPrism] at hdeg
  rw [twisted_hsig_eq _] at hnone
  set w0 := z ⟨some s(0, 1), by rw [signedCoextGround_def, prism_edgeSet_eq]; simp⟩
  set w1 := z ⟨some s(0, 2), by rw [signedCoextGround_def, prism_edgeSet_eq]; simp⟩
  set w2 := z ⟨some s(3, 4), by rw [signedCoextGround_def, prism_edgeSet_eq]; simp⟩
  set w3 := z ⟨some s(0, 3), by rw [signedCoextGround_def, prism_edgeSet_eq]; simp⟩
  set w4 := z ⟨none, mem_insert _ _⟩
  set w5 := z ⟨some s(1, 2), by rw [signedCoextGround_def, prism_edgeSet_eq]; simp⟩
  set w6 := z ⟨some s(3, 5), by rw [signedCoextGround_def, prism_edgeSet_eq]; simp⟩
  set z14 := z ⟨some s(1, 4), by rw [signedCoextGround_def, prism_edgeSet_eq]; simp⟩
  set z25 := z ⟨some s(2, 5), by rw [signedCoextGround_def, prism_edgeSet_eq]; simp⟩
  have hd0 : w0 + w1 + w3 = 0 := by have h := hdeg 0; rw [prism_vertex_deg _] at h; exact h
  have hd1 : w0 + w5 + z14 = 0 := by have h := hdeg 1; rw [prism_vertex_deg _] at h; exact h
  have hd2 : w5 + w1 + z25 = 0 := by have h := hdeg 2; rw [prism_vertex_deg _] at h; exact h
  have hd4 : w2 + 0 + z14 = 0 := by
    have h := hdeg 4; rw [prism_vertex_deg _] at h; rwa [hz45] at h
  have hd5 : 0 + w6 + z25 = 0 := by
    have h := hdeg 5; rw [prism_vertex_deg _] at h; rwa [hz45] at h
  have hlin3 : ∀ a b c : ZMod 2, a + b + c = 0 → c = a + b := by decide
  have hz14_eq : z14 = w2 := (hlin3 w2 0 z14 hd4).trans (add_zero w2)
  have hw3 : w3 = w0 + w1 := hlin3 w0 w1 w3 hd0
  have hw5 : w5 = w0 + w2 := by
    rw [hz14_eq] at hd1; exact hlin3 w0 w2 w5 (by rw [← hd1]; ring)
  have hz25_eq : z25 = w0 + w1 + w2 := by
    have h := hlin3 w5 w1 z25 hd2; rw [h, hw5]; ring
  have hw6 : w6 = w0 + w1 + w2 := by
    have h : z25 = w6 := (hlin3 0 w6 z25 hd5).trans (zero_add w6)
    exact h.symm.trans hz25_eq
  have hw4 : w4 = w1 + w2 := by
    change w4 = w0 + w6 at hnone
    rw [hnone, hw6]
    generalize w0 = a; generalize w1 = b; generalize w2 = d; revert a b d; decide
  refine ⟨![w0, w1, w2], fun i ↦ ?_⟩
  rw [Fin.sum_univ_three]
  fin_cases i
  · change w0 = w0 * 1 + w1 * 0 + w2 * 0; ring
  · change w1 = w0 * 0 + w1 * 1 + w2 * 0; ring
  · change w2 = w0 * 0 + w1 * 0 + w2 * 1; ring
  · change w3 = w0 * 1 + w1 * 1 + w2 * 0; rw [hw3]; ring
  · change w4 = w0 * 0 + w1 * 1 + w2 * 1; rw [hw4]; ring
  · change w5 = w0 * 1 + w1 * 0 + w2 * 1; rw [hw5]; ring
  · change w6 = w0 * 1 + w1 * 1 + w2 * 1; rw [hw6]; ring

private lemma twistedEdgeList_inj : Injective twistedEdgeList := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [twistedEdgeList]

private lemma twistedWitness_eval (c : Fin 3 → ZMod 2) (i : Fin 7) :
    twistedWitness c ⟨twistedEdgeList i, twistedEdgeList_mem i⟩ =
      ∑ j : Fin 3, c j * fanoVec i j := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · dsimp only [twistedEdgeList]
    exact (twistedWitness_at c 3 _).trans (by change c 0 = c 0 * 1 + c 1 * 0 + c 2 * 0; ring)
  · dsimp only [twistedEdgeList]
    exact (twistedWitness_at c 2 _).trans (by change c 1 = c 0 * 0 + c 1 * 1 + c 2 * 0; ring)
  · dsimp only [twistedEdgeList]
    exact (twistedWitness_at c 6 _).trans (by change c 2 = c 0 * 0 + c 1 * 0 + c 2 * 1; ring)
  · dsimp only [twistedEdgeList]
    exact (twistedWitness_at c 9 _).trans
      (by change c 0 + c 1 = c 0 * 1 + c 1 * 1 + c 2 * 0; ring)
  · dsimp only [twistedEdgeList]
    exact (twistedWitness_at c 0 _).trans
      (by change c 1 + c 2 = c 0 * 0 + c 1 * 1 + c 2 * 1; ring)
  · dsimp only [twistedEdgeList]
    exact (twistedWitness_at c 1 _).trans
      (by change c 0 + c 2 = c 0 * 1 + c 1 * 0 + c 2 * 1; ring)
  · dsimp only [twistedEdgeList]
    exact (twistedWitness_at c 5 _).trans
      (by change c 0 + c 1 + c 2 = c 0 * 1 + c 1 * 1 + c 2 * 1; ring)

private lemma signedPrism_twisted_hasIsoMinor_fanoDual :
    ∃ N : Matroid (Option (Sym2 (Fin 6))),
      N ≤m signedCoext triangularPrism {s((0 : Fin 6), 1), s(3, 5)} ∧
      N.IsIso fanoMatroid✶ := by
  classical
  set sig1 : Set (Sym2 (Fin 6)) := {s(0, 1), s(3, 5)}
  set M := signedCoext triangularPrism sig1
  set D : Set (Option (Sym2 (Fin 6))) := {some s(4, 5)}
  set C : Set (Option (Sym2 (Fin 6))) := {some s(1, 4), some s(2, 5)}
  set N := (M ＼ D) ／ C
  have hCD : Disjoint C D := by
    simp only [C, D, disjoint_insert_left, mem_singleton_iff, disjoint_singleton_left]
    decide
  have hNM : N ≤m M := by
    have hcomm : (M ＼ D) ／ C = (M ／ C) ＼ D := (contract_delete_comm M hCD).symm
    rw [show N = (M ／ C) ＼ D from hcomm]
    exact contract_delete_isMinor M C D
  have hNE : N.E = {some s(0, 1), some s(0, 2), some s(3, 4), some s(0, 3),
      none, some s(1, 2), some s(3, 5)} := by
    rw [contract_ground, delete_ground, signedCoext_ground, signedCoextGround_def, prism_edgeSet_eq]
    ext x
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, mem_image, D, C]
    constructor
    · rintro ⟨⟨rfl | ⟨e, he, rfl⟩, hD⟩, hC⟩
      · simp
      · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        exact ⟨⟨by simp, by decide⟩, by decide⟩
  let e7 : fanoMatroid✶.E ≃ N.E :=
    Equiv.ofBijective (fun i ↦ ⟨twistedEdgeList i.val, by
        rw [hNE]; rcases i with ⟨i, _⟩; fin_cases i <;> simp [twistedEdgeList]⟩)
      ⟨fun i j h ↦ Subtype.ext (twistedEdgeList_inj (Subtype.mk.inj h)),
       fun ⟨x, hx⟩ ↦ by
          rw [hNE] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨⟨0, mem_univ _⟩, rfl⟩
          · exact ⟨⟨1, mem_univ _⟩, rfl⟩
          · exact ⟨⟨2, mem_univ _⟩, rfl⟩
          · exact ⟨⟨3, mem_univ _⟩, rfl⟩
          · exact ⟨⟨4, mem_univ _⟩, rfl⟩
          · exact ⟨⟨5, mem_univ _⟩, rfl⟩
          · exact ⟨⟨6, mem_univ _⟩, rfl⟩⟩
  have hfinF : fanoMatroid✶.Finite := ⟨Set.toFinite _⟩
  have hbinF : fanoMatroid✶.IsBinary := isBinary_fanoMatroid.dual
  have hbinN : N.IsBinary := ((signedCoext_isBinary triangularPrism sig1).delete D).contract C
  have hiso : N.IsIso fanoMatroid✶ :=
    ⟨(isoOfBinaryCycleSpaceEquiv hbinF hbinN e7 fun w ↦ ?_).symm⟩
  · exact ⟨N, hNM, hiso⟩
  have hdel_iff : ∀ u : (M ＼ D).E → ZMod 2,
      u ∈ (M ＼ D).binaryCycleSpace ↔
      ∃ z ∈ signedCoextSpace triangularPrism sig1,
        z ⟨some s(4, 5), by rw [signedCoextGround_def, prism_edgeSet_eq]; simp⟩ = 0 ∧
        ∀ x : (M ＼ D).E, z ⟨x.val, (signedCoext_ground triangularPrism sig1) ▸ x.property.1⟩ =
            u x := by
    intro u
    rw [mem_delete_binaryCycleSpace_iff (signedCoext_isBinary triangularPrism sig1) D]
    have hgen : ∀ (P : Matroid (Option (Sym2 (Fin 6)))) (hP : P = signedCoext triangularPrism sig1)
        (hE : P.E = signedCoextGround triangularPrism) (f : P.E → ZMod 2),
        f ∈ P.binaryCycleSpace ↔
          (fun y : signedCoextGround triangularPrism ↦ f ⟨y.val, hE.symm ▸ y.property⟩) ∈
            signedCoextSpace triangularPrism sig1 := by
      rintro _ rfl _ f; rw [signedCoext_binaryCycleSpace]; rfl
    rw [hgen M rfl (signedCoext_ground triangularPrism sig1)]
    constructor
    · intro hu
      refine ⟨fun e ↦ if h : e.val ∈ (M ＼ D).E then u ⟨e.val, h⟩ else 0, hu, ?_, fun x ↦ by
        simp only [x.property, ↓reduceDIte]⟩
      have hnot : some s((4 : Fin 6), 5) ∉ (M ＼ D).E := fun h ↦ h.2 rfl
      simp only [hnot, ↓reduceDIte]
    · rintro ⟨z, hz, hz45, hzeq⟩
      have hfun : (fun e : signedCoextGround triangularPrism ↦
          if h : e.val ∈ (M ＼ D).E then u ⟨e.val, h⟩ else 0) = z := by
        ext ⟨e, he⟩
        by_cases hm : e ∈ (M ＼ D).E
        · simp only [hm, ↓reduceDIte]; exact (hzeq ⟨e, hm⟩).symm
        · simp only [hm, ↓reduceDIte]
          have heD : e = some s(4, 5) := by_contra fun hne ↦
            hm ⟨(signedCoext_ground triangularPrism sig1).symm ▸ he, hne⟩
          subst heD; exact hz45.symm
      rw [hfun]; exact hz
  have hN_iff : (fun y : N.E ↦ w (e7.symm y)) ∈ N.binaryCycleSpace ↔
      ∃ z ∈ signedCoextSpace triangularPrism sig1,
        z ⟨some s(4, 5), by rw [signedCoextGround_def, prism_edgeSet_eq]; simp⟩ = 0 ∧
        ∀ i : Fin 7, z ⟨twistedEdgeList i, twistedEdgeList_mem i⟩ = w ⟨i, mem_univ i⟩ := by
    rw [mem_contract_binaryCycleSpace_iff ((signedCoext_isBinary triangularPrism sig1).delete D) C]
    constructor
    · rintro ⟨u, hu, hueq⟩
      obtain ⟨z, hz, hz45, hzeq⟩ := (hdel_iff u).mp hu
      refine ⟨z, hz, hz45, fun i ↦ ?_⟩
      have h1 := hzeq ⟨(e7 ⟨i, mem_univ i⟩).val, (e7 ⟨i, mem_univ i⟩).property.1⟩
      have h2 := hueq (e7 ⟨i, mem_univ i⟩)
      rw [Equiv.symm_apply_apply] at h2
      exact h1.trans h2
    · rintro ⟨z, hz, hz45, hzeq⟩
      refine ⟨fun x ↦ z ⟨x.val, (signedCoext_ground triangularPrism sig1) ▸ x.property.1⟩,
        (hdel_iff _).mpr ⟨z, hz, hz45, fun _ ↦ rfl⟩, fun y ↦ ?_⟩
      obtain ⟨⟨i, hi⟩, rfl⟩ := e7.surjective y
      rw [Equiv.symm_apply_apply]; exact hzeq i
  rw [mem_fanoDual_binaryCycleSpace_iff, hN_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨twistedWitness c, twistedWitness_mem_space c, twistedWitness_at c 4 _,
      fun i ↦ (twistedWitness_eval c i).trans (hc i).symm⟩
  · rintro ⟨z, hz, hz45, hzeq⟩
    obtain ⟨c, hc⟩ := twisted_backward_sol z hz hz45
    exact ⟨c, fun i ↦ (hzeq i).symm.trans (hc i)⟩

private def prismPermVert (σ : Equiv.Perm (Fin 3)) (v : Fin 6) : Fin 6 :=
  ⟨(v.val / 3) * 3 + (σ ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩).val, by
    have hv := v.isLt; have hs := (σ ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩).isLt; omega⟩

private def prismPermVertEquiv (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 6) where
  toFun := prismPermVert σ
  invFun := prismPermVert σ.symm
  left_inv v := by
    apply Fin.ext
    have hv := v.isLt
    have hs := (σ ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩).isLt
    simp only [prismPermVert]
    have hdiv : ((v.val / 3) * 3 + (σ ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩).val) / 3 =
        v.val / 3 := by omega
    have hmod : ((v.val / 3) * 3 + (σ ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩).val) % 3 =
        (σ ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩).val := by omega
    rw [hdiv]
    have hfin : (⟨((v.val / 3) * 3 + (σ ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩).val) % 3,
        Nat.mod_lt _ (by decide)⟩ : Fin 3) = σ ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩ :=
      Fin.ext hmod
    rw [hfin, Equiv.symm_apply_apply]; change v.val / 3 * 3 + v.val % 3 = v.val; omega
  right_inv v := by
    apply Fin.ext
    have hv := v.isLt
    have hs := (σ.symm ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩).isLt
    simp only [prismPermVert]
    have hdiv : ((v.val / 3) * 3 + (σ.symm ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩).val) / 3 =
        v.val / 3 := by omega
    have hmod : ((v.val / 3) * 3 + (σ.symm ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩).val) % 3 =
        (σ.symm ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩).val := by omega
    rw [hdiv]
    have hfin : (⟨((v.val / 3) * 3 + (σ.symm ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩).val) % 3,
        Nat.mod_lt _ (by decide)⟩ : Fin 3) = σ.symm ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩ :=
      Fin.ext hmod
    rw [hfin, Equiv.apply_symm_apply]; change v.val / 3 * 3 + v.val % 3 = v.val; omega

private lemma prismPermVert_adj (σ : Equiv.Perm (Fin 3)) (u v : Fin 6) :
    triangularPrismSimple.Adj (prismPermVertEquiv σ u) (prismPermVertEquiv σ v) ↔
      triangularPrismSimple.Adj u v := by
  have hdiv : ∀ x : Fin 6, (prismPermVertEquiv σ x).val / 3 = x.val / 3 := fun x ↦ by
    have hx := x.isLt; have hs := (σ ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩).isLt
    change ((x.val / 3) * 3 + (σ ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩).val) / 3 = x.val / 3
    omega
  have hmod : ∀ x : Fin 6, (prismPermVertEquiv σ x).val % 3 =
      (σ ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩).val := fun x ↦ by
    have hx := x.isLt; have hs := (σ ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩).isLt
    change ((x.val / 3) * 3 + (σ ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩).val) % 3 = _
    omega
  simp only [triangularPrismSimple, hdiv, hmod, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  have hmod_iff : (σ ⟨u.val % 3, Nat.mod_lt _ (by decide)⟩).val =
      (σ ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩).val ↔ u.val % 3 = v.val % 3 := by
    rw [← Fin.ext_iff, Equiv.apply_eq_iff_eq, Fin.ext_iff]
  rw [hmod_iff]

private lemma signedPrism_iso_of_perm (σ : Equiv.Perm (Fin 3)) (sig : Set (Sym2 (Fin 6))) :
    (signedCoext triangularPrism sig).IsIso
      (signedCoext triangularPrism (Sym2.map (prismPermVertEquiv σ) '' sig)) := by
  classical
  let fV := prismPermVertEquiv σ
  let fE : Equiv.Perm (Sym2 (Fin 6)) :=
    { toFun := Sym2.map fV
      invFun := Sym2.map fV.symm
      left_inv := fun e ↦ by rw [Sym2.map_map]; simp
      right_inv := fun e ↦ by rw [Sym2.map_map]; simp }
  have hfE_mem : ∀ e : Sym2 (Fin 6), fE e ∈ E(triangularPrism) ↔ e ∈ E(triangularPrism) := by
    intro e; refine e.ind fun a b ↦ ?_
    change triangularPrismSimple.Adj (fV a) (fV b) ↔ triangularPrismSimple.Adj a b
    exact prismPermVert_adj σ a b
  have hfE_inc : ∀ (e : Sym2 (Fin 6)) (v : Fin 6),
      graphIncVec triangularPrism (fE e) (fV v) = graphIncVec triangularPrism e v := by
    intro e v; refine e.ind fun a b ↦ ?_
    by_cases hadj : triangularPrismSimple.Adj a b
    · have hadj' : triangularPrismSimple.Adj (fV a) (fV b) := (prismPermVert_adj σ a b).mpr hadj
      have h1 : triangularPrism.IsLink s(a, b) a b := by
        rw [triangularPrism_def, Graph.ofSimpleGraph_isLink]; exact ⟨rfl, hadj⟩
      have h2 : triangularPrism.IsLink s(fV a, fV b) (fV a) (fV b) := by
        rw [triangularPrism_def, Graph.ofSimpleGraph_isLink]; exact ⟨rfl, hadj'⟩
      change graphIncVec triangularPrism s(fV a, fV b) (fV v) = _
      rw [graphIncVec_of_isLink h1 v, graphIncVec_of_isLink h2 (fV v)]
      by_cases hva : v = a <;> by_cases hvb : v = b <;> simp [fV, hva, hvb]
    · have h1 : s(a, b) ∉ E(triangularPrism) := hadj
      have h2 : fE s(a, b) ∉ E(triangularPrism) := fun h ↦ hadj ((hfE_mem s(a, b)).mp h)
      rw [graphIncVec_of_notMem h1 v, graphIncVec_of_notMem h2 (fV v)]
  let eOpt : Equiv.Perm (Option (Sym2 (Fin 6))) := Equiv.optionCongr fE
  let ePerm : Equiv.Perm (signedCoextGround triangularPrism) :=
    Equiv.subtypeEquiv eOpt fun x ↦ by
      rw [signedCoextGround_def]
      cases x with
      | none => simp [eOpt]
      | some e =>
        simp only [eOpt, Equiv.optionCongr_apply, Option.map_some, mem_insert_iff,
          Option.some_ne_none, false_or, mem_image, Option.some.injEq, exists_eq_right]
        exact (hfE_mem e).symm
  let eGround : (signedCoext triangularPrism sig).E ≃ signedCoextGround triangularPrism :=
    (Equiv.subtypeEquivRight fun x ↦ by rw [signedCoext_ground]).trans ePerm
  have hfinS : (signedCoext triangularPrism sig).Finite := ⟨by
    rw [signedCoext_ground]; exact Set.toFinite _⟩
  refine signedCoext_iso_of_equiv (signedCoext_isBinary triangularPrism sig) eGround fun z ↦ ?_
  let _ : Fintype triangularPrism.cycleMatroid.E := Fintype.ofFinite _
  have hgen : ∀ (M : Matroid (Option (Sym2 (Fin 6)))) (hM : M = signedCoext triangularPrism sig)
      (hE : M.E = signedCoextGround triangularPrism) (u : M.E → ZMod 2),
      u ∈ M.binaryCycleSpace ↔
        (fun y : signedCoextGround triangularPrism ↦ u ⟨y.val, hE.symm ▸ y.property⟩) ∈
          signedCoextSpace triangularPrism sig := by
    rintro _ rfl _ u; rw [signedCoext_binaryCycleSpace]; rfl
  rw [hgen (signedCoext triangularPrism sig) rfl (signedCoext_ground triangularPrism sig)]
  let z' : signedCoextGround triangularPrism → ZMod 2 :=
    fun y ↦ z ⟨y.val, (signedCoext_ground triangularPrism sig).symm ▸ y.property⟩
  have hcomp : (fun y : signedCoextGround triangularPrism ↦ z (eGround.symm y)) =
      (fun y : signedCoextGround triangularPrism ↦ z' (ePerm.symm y)) := by
    ext y; congr 1
  rw [hcomp]
  change z' ∈ signedCoextSpace triangularPrism sig ↔ _
  rw [mem_signedCoextSpace_iff, mem_signedCoextSpace_iff,
    mem_cycleMatroid_binaryCycleSpace_iff triangularPrism,
    mem_cycleMatroid_binaryCycleSpace_iff triangularPrism]
  let eEdge : Equiv.Perm triangularPrism.cycleMatroid.E :=
    Equiv.subtypeEquiv fE fun e ↦ by
      rw [Graph.cycleMatroid_ground]; exact (hfE_mem e).symm
  have hsym_some : ∀ e : triangularPrism.cycleMatroid.E,
      z' (ePerm.symm ⟨some (eEdge e).val, mem_signedCoextGround_some (eEdge e)⟩) =
      z' ⟨some e.val, mem_signedCoextGround_some e⟩ := fun e ↦ by
    have hEq : ePerm.symm ⟨some (eEdge e).val, mem_signedCoextGround_some (eEdge e)⟩ =
        ⟨some e.val, mem_signedCoextGround_some e⟩ := by
      apply Subtype.ext
      change eOpt.symm (eOpt (some e.val)) = some e.val
      exact eOpt.symm_apply_apply _
    rw [hEq]
  have hsym_none : z' (ePerm.symm ⟨none, mem_insert _ _⟩) = z' ⟨none, mem_insert _ _⟩ := by
    have hEq : ePerm.symm ⟨none, mem_insert _ _⟩ = ⟨none, mem_insert _ _⟩ := by
      apply Subtype.ext
      change eOpt.symm (eOpt none) = none
      exact eOpt.symm_apply_apply _
    rw [hEq]
  have hdeg_iff : (∀ v : Fin 6, ∑ e : triangularPrism.cycleMatroid.E,
        z' ⟨some e.val, mem_signedCoextGround_some e⟩ * graphIncVec triangularPrism e.val v = 0) ↔
      (∀ v : Fin 6, ∑ e : triangularPrism.cycleMatroid.E,
        z' (ePerm.symm ⟨some e.val, mem_signedCoextGround_some e⟩) *
          graphIncVec triangularPrism e.val v = 0) := by
    refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
    · rw [← Equiv.sum_comp eEdge, ← fV.apply_symm_apply v, ← h (fV.symm v)]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hsym_some e, show (eEdge e).val = fE e.val from rfl, hfE_inc e.val (fV.symm v)]
    · have h1 := h (fV v); rw [← Equiv.sum_comp eEdge] at h1; rw [← h1]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hsym_some e, show (eEdge e).val = fE e.val from rfl, hfE_inc e.val v]
  have hsig_eq : (∑ e : triangularPrism.cycleMatroid.E, if e.val ∈ Sym2.map fV '' sig then
        z' (ePerm.symm ⟨some e.val, mem_signedCoextGround_some e⟩) else 0) =
      ∑ e : triangularPrism.cycleMatroid.E, if e.val ∈ sig then
        z' ⟨some e.val, mem_signedCoextGround_some e⟩ else 0 := by
    rw [← Equiv.sum_comp eEdge]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hsym_some e]
    have hmem : (eEdge e).val ∈ Sym2.map fV '' sig ↔ e.val ∈ sig := by
      change Sym2.map fV e.val ∈ Sym2.map fV '' sig ↔ e.val ∈ sig
      exact ⟨fun ⟨x, hx, hEq⟩ ↦ (Sym2.map.injective fV.injective hEq) ▸ hx,
        fun hx ↦ ⟨e.val, hx, rfl⟩⟩
    simp only [hmem]
  rw [hdeg_iff, hsym_none, hsig_eq]

private lemma signedCoext_congr_sig_inter {α β : Type*} (G : Graph α β) [Finite E(G)]
    {sig₁ sig₂ : Set β} (hEq : ∀ e ∈ E(G), e ∈ sig₁ ↔ e ∈ sig₂) :
    signedCoext G sig₁ = signedCoext G sig₂ := by
  classical
  let _ : Fintype G.cycleMatroid.E := Fintype.ofFinite _
  refine congr_arg (ofBinaryCycleSpace (signedCoextGround G)) (Submodule.ext fun z ↦ ?_)
  rw [mem_signedCoextSpace_iff, mem_signedCoextSpace_iff]
  have hsum : (∑ e : G.cycleMatroid.E, if e.val ∈ sig₁ then
      z ⟨some e.val, mem_signedCoextGround_some e⟩ else 0) =
      ∑ e : G.cycleMatroid.E, if e.val ∈ sig₂ then
      z ⟨some e.val, mem_signedCoextGround_some e⟩ else 0 :=
    Finset.sum_congr rfl fun e _ ↦ by
      have hm : e.val ∈ E(G) := by rw [← Graph.cycleMatroid_ground]; exact e.property
      simp only [hEq e.val hm]
  rw [hsum]

private lemma prism_bool_step (a01 a12 a02 e34 e45 e35 : Bool)
    (hc1 : xor (xor a01 a12) a02 = true) (hc2 : xor (xor e34 e45) e35 = true) :
    ∃ (v0 v1 v2 : Bool) (p0 p1 p2 : Fin 3),
      p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧
      ((xor a01 (v0 != v1) = decide (s((0 : Fin 3), 1) = s(p1, p2)) ∧
        xor a12 (v1 != v2) = decide (s((1 : Fin 3), 2) = s(p1, p2)) ∧
        xor a02 (v0 != v2) = decide (s((0 : Fin 3), 2) = s(p1, p2)) ∧
        xor e34 (v0 != v1) = decide (s((0 : Fin 3), 1) = s(p1, p2)) ∧
        xor e45 (v1 != v2) = decide (s((1 : Fin 3), 2) = s(p1, p2)) ∧
        xor e35 (v0 != v2) = decide (s((0 : Fin 3), 2) = s(p1, p2))) ∨
       (xor a01 (v0 != v1) = decide (s((0 : Fin 3), 1) = s(p0, p1)) ∧
        xor a12 (v1 != v2) = decide (s((1 : Fin 3), 2) = s(p0, p1)) ∧
        xor a02 (v0 != v2) = decide (s((0 : Fin 3), 2) = s(p0, p1)) ∧
        xor e34 (v0 != v1) = decide (s((0 : Fin 3), 1) = s(p0, p2)) ∧
        xor e45 (v1 != v2) = decide (s((1 : Fin 3), 2) = s(p0, p2)) ∧
        xor e35 (v0 != v2) = decide (s((0 : Fin 3), 2) = s(p0, p2)))) := by
  have h1 : (a01 = true ∧ a12 = false ∧ a02 = false) ∨
      (a01 = false ∧ a12 = true ∧ a02 = false) ∨
      (a01 = false ∧ a12 = false ∧ a02 = true) ∨
      (a01 = true ∧ a12 = true ∧ a02 = true) := by revert a01 a12 a02 hc1; decide
  have h2 : (e34 = true ∧ e45 = false ∧ e35 = false) ∨
      (e34 = false ∧ e45 = true ∧ e35 = false) ∨
      (e34 = false ∧ e45 = false ∧ e35 = true) ∨
      (e34 = true ∧ e45 = true ∧ e35 = true) := by revert e34 e45 e35 hc2; decide
  rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨false, false, false, 2, 0, 1, by decide⟩
  · exact ⟨false, false, false, 1, 0, 2, by decide⟩
  · exact ⟨false, false, false, 0, 1, 2, by decide⟩
  · exact ⟨true, false, false, 2, 0, 1, by decide⟩
  · exact ⟨false, false, false, 1, 2, 0, by decide⟩
  · exact ⟨false, false, false, 0, 1, 2, by decide⟩
  · exact ⟨false, false, false, 2, 1, 0, by decide⟩
  · exact ⟨false, false, true, 0, 2, 1, by decide⟩
  · exact ⟨false, false, false, 0, 2, 1, by decide⟩
  · exact ⟨false, false, false, 2, 0, 1, by decide⟩
  · exact ⟨false, false, false, 1, 0, 2, by decide⟩
  · exact ⟨true, false, false, 1, 0, 2, by decide⟩
  · exact ⟨true, false, false, 2, 1, 0, by decide⟩
  · exact ⟨false, false, true, 0, 1, 2, by decide⟩
  · exact ⟨true, false, false, 1, 2, 0, by decide⟩
  · exact ⟨false, false, true, 2, 0, 1, by decide⟩

private lemma prism_switch_canonical (S : Finset (Sym2 (Fin 6)))
    (h1 : xor (xor (decide (s((0 : Fin 6), 1) ∈ S)) (decide (s((1 : Fin 6), 2) ∈ S)))
      (decide (s((0 : Fin 6), 2) ∈ S)) = true)
    (h2 : xor (xor (decide (s((3 : Fin 6), 4) ∈ S)) (decide (s((4 : Fin 6), 5) ∈ S)))
      (decide (s((3 : Fin 6), 5) ∈ S)) = true) :
    ∃ (U : Finset (Fin 6)) (σ : Equiv.Perm (Fin 3)),
      (∀ e ∈ E(triangularPrism),
        (e ∈ (S : Set (Sym2 (Fin 6))) ∆ triangularPrism.edgeCut (U : Set (Fin 6))) ↔
        e ∈ Sym2.map (prismPermVertEquiv σ) '' ({s((1 : Fin 6), 2), s(4, 5)} :
          Set (Sym2 (Fin 6)))) ∨
      (∀ e ∈ E(triangularPrism),
        (e ∈ (S : Set (Sym2 (Fin 6))) ∆ triangularPrism.edgeCut (U : Set (Fin 6))) ↔
        e ∈ Sym2.map (prismPermVertEquiv σ) '' ({s((0 : Fin 6), 1), s(3, 5)} :
          Set (Sym2 (Fin 6)))) := by
  classical
  have hcut : ∀ (U : Finset (Fin 6)) {a b : Fin 6},
      s(a, b) ∈ E(triangularPrism) →
      (s(a, b) ∈ triangularPrism.edgeCut (U : Set (Fin 6)) ↔ (a ∈ U ↔ b ∉ U)) := by
    intro U a b hab
    have hlink : triangularPrism.IsLink s(a, b) a b := by
      rw [triangularPrism_def, Graph.ofSimpleGraph_isLink]; exact ⟨rfl, hab⟩
    rw [Graph.mem_edgeCut_iff]
    constructor
    · rintro ⟨x, y, hxy, hxU, hyU⟩
      rcases hxy.eq_and_eq_or_eq_and_eq hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact iff_of_true hxU hyU
      · exact iff_of_false hyU (not_not.mpr hxU)
    · intro hiff
      by_cases ha : a ∈ U
      · exact ⟨a, b, hlink, ha, hiff.mp ha⟩
      · exact ⟨b, a, hlink.symm, by_contra fun hb ↦ ha (hiff.mpr hb), ha⟩
  set b01 := decide (s((0 : Fin 6), 1) ∈ S); set b12 := decide (s((1 : Fin 6), 2) ∈ S)
  set b02 := decide (s((0 : Fin 6), 2) ∈ S); set b34 := decide (s((3 : Fin 6), 4) ∈ S)
  set b45 := decide (s((4 : Fin 6), 5) ∈ S); set b35 := decide (s((3 : Fin 6), 5) ∈ S)
  set b03 := decide (s((0 : Fin 6), 3) ∈ S); set b14 := decide (s((1 : Fin 6), 4) ∈ S)
  set b25 := decide (s((2 : Fin 6), 5) ∈ S)
  let d34 := xor b34 (b03 != b14)
  let d45 := xor b45 (b14 != b25)
  let d35 := xor b35 (b03 != b25)
  have hd_aux : ∀ a b c x y z : Bool, xor (xor a b) c = true →
      xor (xor (xor a (x != y)) (xor b (y != z))) (xor c (x != z)) = true := by decide
  have hd2 : xor (xor d34 d45) d35 = true := hd_aux b34 b45 b35 b03 b14 b25 h2
  obtain ⟨v0, v1, v2, p0, p1, p2, hp01, hp02, hp12, hres⟩ :=
    prism_bool_step b01 b12 b02 d34 d45 d35 h1 hd2
  set u0 := v0; set u1 := v1; set u2 := v2
  set u3 := xor v0 b03; set u4 := xor v1 b14; set u5 := xor v2 b25
  have hxor_aux : ∀ a b c x y : Bool,
      xor a (xor x b != xor y c) = xor (xor a (b != c)) (x != y) := by decide
  have hm_aux : ∀ x b : Bool, xor b (x != xor x b) = false := by decide
  have hm1 : xor b03 (u0 != u3) = false := hm_aux v0 b03
  have hm2 : xor b14 (u1 != u4) = false := hm_aux v1 b14
  have hm3 : xor b25 (u2 != u5) = false := hm_aux v2 b25
  have he34 : xor b34 (u3 != u4) = xor d34 (v0 != v1) := hxor_aux b34 b03 b14 v0 v1
  have he45 : xor b45 (u4 != u5) = xor d45 (v1 != v2) := hxor_aux b45 b14 b25 v1 v2
  have he35 : xor b35 (u3 != u5) = xor d35 (v0 != v2) := hxor_aux b35 b03 b25 v0 v2
  let f : Fin 3 → Fin 3 := fun i ↦ if i = 0 then p0 else if i = 1 then p1 else p2
  have hfinj : Injective f := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [f]
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  let uVal : Fin 6 → Bool := ![u0, u1, u2, u3, u4, u5]
  let U : Finset (Fin 6) := Finset.univ.filter (fun v ↦ uVal v = true)
  refine ⟨U, σ, ?_⟩
  have hsw : ∀ {a b : Fin 6} (hab : s(a, b) ∈ E(triangularPrism)),
      (s(a, b) ∈ (S : Set (Sym2 (Fin 6))) ∆ triangularPrism.edgeCut (U : Set (Fin 6))) ↔
      xor (decide (s(a, b) ∈ S)) (uVal a != uVal b) = true := by
    intro a b hab
    rw [mem_symmDiff, hcut U hab, Finset.mem_coe, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    by_cases hS : s(a, b) ∈ S <;> cases ha : uVal a <;> cases hb : uVal b <;> simp [hS]
  have himg_eq : ∀ (a b : Fin 3),
      Sym2.map (prismPermVertEquiv σ) s(⟨a.val, by omega⟩, ⟨b.val, by omega⟩) =
        s(⟨(f a).val, by omega⟩, ⟨(f b).val, by omega⟩) := fun a b ↦ by
    have hf0 : ∀ x : Fin 3, prismPermVertEquiv σ ⟨x.val, by omega⟩ = ⟨(f x).val, by omega⟩ := by
      intro x; apply Fin.ext
      change (x.val / 3) * 3 + (σ ⟨x.val % 3, _⟩).val = (f x).val
      have hx := x.isLt
      have hdiv : x.val / 3 = 0 := Nat.div_eq_of_lt hx
      have hmod : (⟨x.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = x :=
        Fin.ext (Nat.mod_eq_of_lt hx)
      rw [hdiv, zero_mul, zero_add, hmod]; rfl
    change s(prismPermVertEquiv σ ⟨a.val, by omega⟩, prismPermVertEquiv σ ⟨b.val, by omega⟩) = _
    rw [hf0 a, hf0 b]
  have himg_eq3 : ∀ (a b : Fin 3),
      Sym2.map (prismPermVertEquiv σ) s(⟨3 + a.val, by omega⟩, ⟨3 + b.val, by omega⟩) =
        s(⟨3 + (f a).val, by omega⟩, ⟨3 + (f b).val, by omega⟩) := fun a b ↦ by
    have hf3 : ∀ x : Fin 3, prismPermVertEquiv σ ⟨3 + x.val, by omega⟩ =
        ⟨3 + (f x).val, by omega⟩ := by
      intro x; apply Fin.ext
      change ((3 + x.val) / 3) * 3 + (σ ⟨(3 + x.val) % 3, _⟩).val = 3 + (f x).val
      have hx := x.isLt
      have hdiv : (3 + x.val) / 3 = 1 := by omega
      have hmod : (⟨(3 + x.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = x :=
        Fin.ext (by dsimp only; omega)
      rw [hdiv, one_mul, hmod]; rfl
    change s(prismPermVertEquiv σ ⟨3 + a.val, by omega⟩,
      prismPermVertEquiv σ ⟨3 + b.val, by omega⟩) = _
    rw [hf3 a, hf3 b]
  have hpair_eq0 : ∀ (a b c d : Fin 3),
      (s((⟨a.val, by omega⟩ : Fin 6), ⟨b.val, by omega⟩) =
        s(⟨c.val, by omega⟩, ⟨d.val, by omega⟩)) ↔ s(a, b) = s(c, d) := fun a b c d ↦ by
    simp only [Sym2.eq_iff, Fin.ext_iff]
  have hpair_eq3 : ∀ (a b c d : Fin 3),
      (s((⟨3 + a.val, by omega⟩ : Fin 6), ⟨3 + b.val, by omega⟩) =
        s(⟨3 + c.val, by omega⟩, ⟨3 + d.val, by omega⟩)) ↔ s(a, b) = s(c, d) := fun a b c d ↦ by
    simp only [Sym2.eq_iff, Fin.ext_iff]; omega
  have hpair_ne03 : ∀ (a b c d : Fin 3),
      s((⟨a.val, by omega⟩ : Fin 6), ⟨b.val, by omega⟩) ≠
        s(⟨3 + c.val, by omega⟩, ⟨3 + d.val, by omega⟩) := fun a b c d h ↦ by
    simp only [Sym2.eq_iff, Fin.ext_iff] at h; omega
  have hpair_neM0 : ∀ (a c d : Fin 3),
      s((⟨a.val, by omega⟩ : Fin 6), ⟨3 + a.val, by omega⟩) ≠
        s(⟨c.val, by omega⟩, ⟨d.val, by omega⟩) := fun a c d h ↦ by
    simp only [Sym2.eq_iff, Fin.ext_iff] at h; omega
  have hpair_neM3 : ∀ (a c d : Fin 3),
      s((⟨a.val, by omega⟩ : Fin 6), ⟨3 + a.val, by omega⟩) ≠
        s(⟨3 + c.val, by omega⟩, ⟨3 + d.val, by omega⟩) := fun a c d h ↦ by
    simp only [Sym2.eq_iff, Fin.ext_iff] at h; omega
  have hchk : ∀ (c1 d1 c2 d2 : Fin 3)
      (h01 : xor b01 (u0 != u1) = decide (s((0 : Fin 3), 1) = s(c1, d1)))
      (h12 : xor b12 (u1 != u2) = decide (s((1 : Fin 3), 2) = s(c1, d1)))
      (h02 : xor b02 (u0 != u2) = decide (s((0 : Fin 3), 2) = s(c1, d1)))
      (h34 : xor b34 (u3 != u4) = decide (s((0 : Fin 3), 1) = s(c2, d2)))
      (h45 : xor b45 (u4 != u5) = decide (s((1 : Fin 3), 2) = s(c2, d2)))
      (h35 : xor b35 (u3 != u5) = decide (s((0 : Fin 3), 2) = s(c2, d2)))
      (e : Sym2 (Fin 6)), e ∈ E(triangularPrism) →
      ((e ∈ (S : Set (Sym2 (Fin 6))) ∆ triangularPrism.edgeCut (U : Set (Fin 6))) ↔
        e ∈ ({s(⟨c1.val, by omega⟩, ⟨d1.val, by omega⟩),
              s(⟨3 + c2.val, by omega⟩, ⟨3 + d2.val, by omega⟩)} : Set (Sym2 (Fin 6)))) := by
    intro c1 d1 c2 d2 h01 h12 h02 h34 h45 h35 e he
    have hT1 : ∀ (a b : Fin 3)
        (hab : s(⟨a.val, by omega⟩, ⟨b.val, by omega⟩) ∈ E(triangularPrism))
        (hxor : xor (decide (s((⟨a.val, by omega⟩ : Fin 6), ⟨b.val, by omega⟩) ∈ S))
          (uVal ⟨a.val, by omega⟩ != uVal ⟨b.val, by omega⟩) = decide (s(a, b) = s(c1, d1))),
        (s(⟨a.val, by omega⟩, ⟨b.val, by omega⟩) ∈
            (S : Set (Sym2 (Fin 6))) ∆ triangularPrism.edgeCut (U : Set (Fin 6))) ↔
          s(⟨a.val, by omega⟩, ⟨b.val, by omega⟩) ∈
            ({s(⟨c1.val, by omega⟩, ⟨d1.val, by omega⟩),
              s(⟨3 + c2.val, by omega⟩, ⟨3 + d2.val, by omega⟩)} : Set (Sym2 (Fin 6))) := by
      intro a b hab hxor
      rw [hsw hab, hxor]; simp only [mem_insert_iff, mem_singleton_iff]
      exact ⟨fun h ↦ Or.inl ((hpair_eq0 a b c1 d1).mpr (of_decide_eq_true h)),
        fun h ↦ h.elim (fun h1 ↦ decide_eq_true ((hpair_eq0 a b c1 d1).mp h1))
          (fun h2 ↦ (hpair_ne03 a b c2 d2 h2).elim)⟩
    have hT2 : ∀ (a b : Fin 3)
        (hab : s(⟨3 + a.val, by omega⟩, ⟨3 + b.val, by omega⟩) ∈ E(triangularPrism))
        (hxor : xor (decide (s((⟨3 + a.val, by omega⟩ : Fin 6), ⟨3 + b.val, by omega⟩) ∈ S))
          (uVal ⟨3 + a.val, by omega⟩ != uVal ⟨3 + b.val, by omega⟩) =
            decide (s(a, b) = s(c2, d2))),
        (s(⟨3 + a.val, by omega⟩, ⟨3 + b.val, by omega⟩) ∈
            (S : Set (Sym2 (Fin 6))) ∆ triangularPrism.edgeCut (U : Set (Fin 6))) ↔
          s(⟨3 + a.val, by omega⟩, ⟨3 + b.val, by omega⟩) ∈
            ({s(⟨c1.val, by omega⟩, ⟨d1.val, by omega⟩),
              s(⟨3 + c2.val, by omega⟩, ⟨3 + d2.val, by omega⟩)} : Set (Sym2 (Fin 6))) := by
      intro a b hab hxor
      rw [hsw hab, hxor]; simp only [mem_insert_iff, mem_singleton_iff]
      exact ⟨fun h ↦ Or.inr ((hpair_eq3 a b c2 d2).mpr (of_decide_eq_true h)),
        fun h ↦ h.elim (fun h1 ↦ (hpair_ne03 c1 d1 a b h1.symm).elim)
          (fun h2 ↦ decide_eq_true ((hpair_eq3 a b c2 d2).mp h2))⟩
    have hM : ∀ (a : Fin 3)
        (hab : s(⟨a.val, by omega⟩, ⟨3 + a.val, by omega⟩) ∈ E(triangularPrism))
        (hxor : xor (decide (s((⟨a.val, by omega⟩ : Fin 6), ⟨3 + a.val, by omega⟩) ∈ S))
          (uVal ⟨a.val, by omega⟩ != uVal ⟨3 + a.val, by omega⟩) = false),
        (s(⟨a.val, by omega⟩, ⟨3 + a.val, by omega⟩) ∈
            (S : Set (Sym2 (Fin 6))) ∆ triangularPrism.edgeCut (U : Set (Fin 6))) ↔
          s(⟨a.val, by omega⟩, ⟨3 + a.val, by omega⟩) ∈
            ({s(⟨c1.val, by omega⟩, ⟨d1.val, by omega⟩),
              s(⟨3 + c2.val, by omega⟩, ⟨3 + d2.val, by omega⟩)} : Set (Sym2 (Fin 6))) := by
      intro a hab hxor
      rw [hsw hab, hxor]; simp only [mem_insert_iff, mem_singleton_iff]
      exact iff_of_false Bool.false_ne_true
        (not_or.mpr ⟨hpair_neM0 a c1 d1, hpair_neM3 a c2 d2⟩)
    rw [prism_edgeSet_eq] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hT1 0 1 (by rw [prism_edgeSet_eq]; simp) h01
    · exact hT1 1 2 (by rw [prism_edgeSet_eq]; simp) h12
    · exact hT1 0 2 (by rw [prism_edgeSet_eq]; simp) h02
    · exact hT2 0 1 (by rw [prism_edgeSet_eq]; simp) h34
    · exact hT2 1 2 (by rw [prism_edgeSet_eq]; simp) h45
    · exact hT2 0 2 (by rw [prism_edgeSet_eq]; simp) h35
    · exact hM 0 (by rw [prism_edgeSet_eq]; simp) hm1
    · exact hM 1 (by rw [prism_edgeSet_eq]; simp) hm2
    · exact hM 2 (by rw [prism_edgeSet_eq]; simp) hm3
  rcases hres with hbase | htwist
  · refine Or.inl fun e he ↦ ?_
    have hset : Sym2.map (prismPermVertEquiv σ) '' ({s((1 : Fin 6), 2), s(4, 5)} :
        Set (Sym2 (Fin 6))) =
        {s(⟨(f 1).val, by omega⟩, ⟨(f 2).val, by omega⟩),
         s(⟨3 + (f 1).val, by omega⟩, ⟨3 + (f 2).val, by omega⟩)} := by
      rw [image_insert_eq, image_singleton]
      exact congr_arg₂ (fun x y ↦ ({x, y} : Set (Sym2 (Fin 6)))) (himg_eq 1 2) (himg_eq3 1 2)
    rw [hset]
    exact hchk (f 1) (f 2) (f 1) (f 2) hbase.1 hbase.2.1 hbase.2.2.1
      (he34.trans hbase.2.2.2.1) (he45.trans hbase.2.2.2.2.1)
      (he35.trans hbase.2.2.2.2.2) e he
  · refine Or.inr fun e he ↦ ?_
    have hset : Sym2.map (prismPermVertEquiv σ) '' ({s((0 : Fin 6), 1), s(3, 5)} :
        Set (Sym2 (Fin 6))) =
        {s(⟨(f 0).val, by omega⟩, ⟨(f 1).val, by omega⟩),
         s(⟨3 + (f 0).val, by omega⟩, ⟨3 + (f 2).val, by omega⟩)} := by
      rw [image_insert_eq, image_singleton]
      exact congr_arg₂ (fun x y ↦ ({x, y} : Set (Sym2 (Fin 6)))) (himg_eq 0 1) (himg_eq3 0 2)
    rw [hset]
    exact hchk (f 0) (f 1) (f 0) (f 2) htwist.1 htwist.2.1 htwist.2.2.1
      (he34.trans htwist.2.2.2.1) (he45.trans htwist.2.2.2.2.1)
      (he35.trans htwist.2.2.2.2.2) e he

private lemma odd_triple_iff_xor {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (S : Finset α) :
    Odd (({a, b, c} ∩ (S : Set α)).ncard) ↔
      xor (xor (decide (a ∈ S)) (decide (b ∈ S))) (decide (c ∈ S)) = true := by
  have hEq : ({a, b, c} ∩ (S : Set α)) = (({a, b, c} : Finset α).filter (· ∈ S) : Set α) := by
    ext x; simp
  rw [hEq, ncard_coe_finset]
  have hcard : (({a, b, c} : Finset α).filter (· ∈ S)).card =
      (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) + (if c ∈ S then 1 else 0) := by
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
      simp [ha, hb, hc, hab, hac, hbc]
  rw [hcard]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
    simp only [ha, hb, hc, ↓reduceIte, decide_true, decide_false, Bool.xor_true, Bool.xor_false] <;>
    decide

private lemma isIsoMinor_of_isIso {α β γ : Type*} {M : Matroid α} {M' : Matroid β} {K : Matroid γ}
    (hIso : M.IsIso M') (h : ∃ N, N ≤m M ∧ N.IsIso K) :
    ∃ N', N' ≤m M' ∧ N'.IsIso K := by
  obtain ⟨N, hNM, ⟨ψ⟩⟩ := h
  obtain ⟨φ⟩ := hIso
  obtain ⟨C, D, hC, hD, hCD, rfl⟩ := hNM.exists_eq_contract_delete_disjoint
  let eC := φ.contract hC
  have hD' : D ⊆ (M ／ C).E := by rw [contract_ground]; exact subset_sdiff.mpr ⟨hD, hCD.symm⟩
  exact ⟨M' ／ φ.image C ＼ eC.image D, contract_delete_isMinor _ _ _,
    ⟨(eC.delete hD').symm.trans ψ⟩⟩

/-- **Signed triangular prism excluded minor**: for any signature `sig` on `triangularPrism`
making both triangles odd, `signedCoext triangularPrism sig` has a minor isomorphic to either
`M*(K₅)` or `fanoMatroid✶`. -/
theorem signedPrism_hasIsoMinor_k5_or_fanoDual (sig : Set (Sym2 (Fin 6)))
    (hsig : IsOddPrismSig sig) :
    (∃ N : Matroid (Option (Sym2 (Fin 6))),
        N ≤m signedCoext triangularPrism sig ∧
        N.IsIso (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 5))).cycleMatroid✶) ∨
      (∃ N : Matroid (Option (Sym2 (Fin 6))),
        N ≤m signedCoext triangularPrism sig ∧ N.IsIso fanoMatroid✶) := by
  classical
  let S : Finset (Sym2 (Fin 6)) := Finset.univ.filter (fun e ↦ e ∈ sig)
  have hS : (S : Set (Sym2 (Fin 6))) = sig := by ext e; simp [S]
  have h1 : xor (xor (decide (s((0 : Fin 6), 1) ∈ S)) (decide (s((1 : Fin 6), 2) ∈ S)))
      (decide (s((0 : Fin 6), 2) ∈ S)) = true :=
    (odd_triple_iff_xor (by decide) (by decide) (by decide) S).mp (hS ▸ hsig.1)
  have h2 : xor (xor (decide (s((3 : Fin 6), 4) ∈ S)) (decide (s((4 : Fin 6), 5) ∈ S)))
      (decide (s((3 : Fin 6), 5) ∈ S)) = true :=
    (odd_triple_iff_xor (by decide) (by decide) (by decide) S).mp (hS ▸ hsig.2)
  obtain ⟨U, σ, hcase | hcase⟩ := prism_switch_canonical S h1 h2
  · left
    have hsw : signedCoext triangularPrism sig =
        signedCoext triangularPrism
          (Sym2.map (prismPermVertEquiv σ) '' {s((1 : Fin 6), 2), s(4, 5)}) := by
      rw [← signedCoext_switchSet triangularPrism sig (U : Set (Fin 6))]
      exact signedCoext_congr_sig_inter triangularPrism fun e he ↦ by
        rw [mem_switchSet_iff, ← hcase e he, hS]
    rw [hsw]
    obtain ⟨φ1⟩ := signedPrism_iso_of_perm σ {s((1 : Fin 6), 2), s(4, 5)}
    obtain ⟨φ2⟩ := signedPrism_base_isIso_bondK5
    exact ⟨_, .refl, ⟨φ1.symm.trans φ2⟩⟩
  · right
    have hsw : signedCoext triangularPrism sig =
        signedCoext triangularPrism
          (Sym2.map (prismPermVertEquiv σ) '' {s((0 : Fin 6), 1), s(3, 5)}) := by
      rw [← signedCoext_switchSet triangularPrism sig (U : Set (Fin 6))]
      exact signedCoext_congr_sig_inter triangularPrism fun e he ↦ by
        rw [mem_switchSet_iff, ← hcase e he, hS]
    rw [hsw]
    exact isIsoMinor_of_isIso (signedPrism_iso_of_perm σ {s((0 : Fin 6), 1), s(3, 5)})
      signedPrism_twisted_hasIsoMinor_fanoDual

end SignedPrism

end Matroid
