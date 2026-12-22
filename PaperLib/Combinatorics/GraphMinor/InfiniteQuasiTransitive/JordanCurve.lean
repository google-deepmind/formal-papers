module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.CombinatorialMap
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.Algebra.Field.ZMod

/-!
# Simple Planar Edge Bounds, Wagner Planarity, and $\mathbb{F}_2$ Combinatorial Jordan Curve

Building on finite combinatorial maps from `CombinatorialMap.lean`, this module establishes:

1. **Simple planar maps and edge bounds**:
   - `SimpleGraph.CombMap.IsSimple` and simplification `exists_isSimple_of_isPlanar`
   - Edge bounds $E \le 3V - 6$ (`numEdges_le_three_mul_card_sub_six`) and triangle-free
     $E \le 2V - 4$ (`numEdges_le_two_mul_card_sub_four`)
2. **Minor closure and Wagner planarity**:
   - `SimpleGraph.CombMap.exists_isPlanar_of_isMinor`: every minor of a planar combinatorial map
     admits a planar combinatorial map
   - `SimpleGraph.CombMap.isWagnerPlanar_of_isPlanar` and `isWagnerPlanar_of_le`: every planar
     combinatorial map (and every spanning/general subgraph thereof) is Wagner-planar
3. **$\mathbb{F}_2$ cycle space and combinatorial Jordan curve theorem**:
   - Boundary operator `CombMap.boundaryMap` and cycle-space dimension `finrank_ker_boundaryMap`
   - Face boundary vectors `CombMap.faceVec`, linear independence `linearIndependent_faceVec`
   - `CombMap.exists_jordanSide_of_mem_cycleSpace`: unique inside/outside face partition for every
     $\mathbb{F}_2$-cycle
   - `CombMap.walkVec`, `CombMap.exists_jordanSide_of_isCycle`, and `CombMap.jordan_cycle_partition`

## Main declarations

* `SimpleGraph.CombMap.IsSimple`, `SimpleGraph.CombMap.exists_isSimple_of_isPlanar`
* `SimpleGraph.CombMap.numEdges_le_three_mul_card_sub_six`,
  `SimpleGraph.CombMap.numEdges_le_two_mul_card_sub_four`
* `SimpleGraph.CombMap.exists_isPlanar_of_isMinor`
* `SimpleGraph.CombMap.isWagnerPlanar_of_isPlanar`, `SimpleGraph.CombMap.isWagnerPlanar_of_le`
* `SimpleGraph.CombMap.boundaryMap`, `SimpleGraph.CombMap.faceVec`
* `SimpleGraph.CombMap.finrank_ker_boundaryMap`, `SimpleGraph.CombMap.linearIndependent_faceVec`
* `SimpleGraph.CombMap.exists_jordanSide_of_mem_cycleSpace`
* `SimpleGraph.CombMap.walkVec`, `SimpleGraph.CombMap.jordan_cycle_partition`

## References

* Diestel, R. (2017), Graph Theory (5th ed.), Springer (Ch. 4: planar graphs, Euler edge bounds,
  cycle space, and Wagner's theorem) — missing classical textbook citation.
* Mohar, B. & Thomassen, C. (2001), Graphs on Surfaces, Johns Hopkins University Press
  (combinatorial maps, F_2 homology, and combinatorial Jordan curve duality) — missing classical
  monograph citation.
* Wagner, K. (1937), Über eine Eigenschaft der ebenen Komplexe, Math. Ann. 114, 570–590 —
  foundational classical reference for K_5/K_{3,3} minor exclusion.
-/

@[expose] public section

namespace SimpleGraph

namespace CombMap

universe u v w

variable {V : Type u} {W : Type w} {D : Type v}
  [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]

/-! ### Section 1: Simple Planar Maps, Edge Bounds, Minor Closure, and Wagner Planarity -/

/-- A combinatorial map is simple if it has no loops and no parallel darts. -/
def IsSimple (M : CombMap V D) : Prop :=
  (∀ d : D, M.src d ≠ M.tgt d) ∧
    (∀ d₁ d₂ : D, M.src d₁ = M.src d₂ → M.tgt d₁ = M.tgt d₂ → d₁ = d₂)

lemma isSimple_iff (M : CombMap V D) :
    M.IsSimple ↔ (∀ d : D, M.src d ≠ M.tgt d) ∧
      (∀ d₁ d₂ : D, M.src d₁ = M.src d₂ → M.tgt d₁ = M.tgt d₂ → d₁ = d₂) := Iff.rfl

private lemma isSimple_deleteEdge (M : CombMap V D) (hS : M.IsSimple) (d : D) :
    (M.deleteEdge d).IsSimple :=
  ⟨fun x ↦ hS.1 x.val, fun x y h1 h2 ↦ Subtype.ext (hS.2 x.val y.val h1 h2)⟩

private lemma isSimple_deleteIsoVertex (M : CombMap V D) (hS : M.IsSimple) (a : V)
    (ha : ∀ d, M.src d ≠ a) : (M.deleteIsoVertex a ha).IsSimple :=
  ⟨fun d h ↦ hS.1 d (congrArg Subtype.val h),
   fun d₁ d₂ h1 h2 ↦ hS.2 d₁ d₂ (congrArg Subtype.val h1) (congrArg Subtype.val h2)⟩

/-- Every planar combinatorial map can be simplified (deleting loops and parallel edges) to a
simple planar combinatorial map with the exact same underlying simple graph. -/
theorem exists_isSimple_of_isPlanar (M : CombMap V D) (hM : M.IsPlanar) :
    ∃ (D' : Type v) (_ : Fintype D') (_ : DecidableEq D') (M' : CombMap V D'),
      M'.IsPlanar ∧ M'.IsSimple ∧ M'.toSimpleGraph = M.toSimpleGraph := by
  suffices h : ∀ (n : ℕ) {D₀ : Type v} [Fintype D₀] [DecidableEq D₀] (N : CombMap V D₀),
      N.numEdges ≤ n → N.IsPlanar →
      ∃ (D' : Type v) (_ : Fintype D') (_ : DecidableEq D') (M' : CombMap V D'),
        M'.IsPlanar ∧ M'.IsSimple ∧ M'.toSimpleGraph = N.toSimpleGraph from
    h M.numEdges M le_rfl hM
  intro n
  induction n with
  | zero =>
    intro D₀ _ _ N hE hN
    have hcard : Fintype.card D₀ = 0 := by have := N.two_mul_numEdges; omega
    have _ : IsEmpty D₀ := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨D₀, inferInstance, inferInstance, N, hN, ⟨isEmptyElim, fun d ↦ isEmptyElim d⟩, rfl⟩
  | succ n ih =>
    intro D₀ _ _ N hE hN
    by_cases hloop : ∃ d : D₀, N.src d = N.tgt d
    · rcases hloop with ⟨d, hd⟩
      have hG : (N.deleteEdge d).toSimpleGraph = N.toSimpleGraph := by
        ext a b; refine ⟨fun h ↦ N.toSimpleGraph_deleteEdge_le d h, ?_⟩
        rintro ⟨hne, e, rfl, rfl⟩
        have h1 : e ≠ d := fun h ↦ hne (h ▸ hd)
        have h2 : e ≠ N.α d := fun h ↦ hne (by rw [h, tgt_α]; exact hd.symm)
        exact ⟨hne, ⟨e, h1, h2⟩, rfl, rfl⟩
      obtain ⟨D', _, _, M', hP', hS', hEq⟩ := ih (N.deleteEdge d)
        (by have := N.numEdges_deleteEdge d; omega) (N.isPlanar_deleteEdge hN d)
      exact ⟨D', inferInstance, inferInstance, M', hP', hS', hEq.trans hG⟩
    · push Not at hloop
      by_cases hpar : ∃ d₁ d₂ : D₀, d₁ ≠ d₂ ∧ N.src d₁ = N.src d₂ ∧ N.tgt d₁ = N.tgt d₂
      · rcases hpar with ⟨d₁, d₂, hne12, hs, ht⟩
        have hd2_α : d₂ ≠ N.α d₁ := fun h ↦ hloop d₁ (by rw [hs, h]; rfl)
        have hG : (N.deleteEdge d₁).toSimpleGraph = N.toSimpleGraph := by
          ext a b; refine ⟨fun h ↦ N.toSimpleGraph_deleteEdge_le d₁ h, ?_⟩
          rintro ⟨hne, e, rfl, rfl⟩
          by_cases h1 : e = d₁
          · subst h1; exact ⟨hne, ⟨d₂, hne12.symm, hd2_α⟩, hs.symm, ht.symm⟩
          · by_cases h2 : e = N.α d₁
            · subst h2
              have hα1 : N.α d₂ ≠ d₁ := fun h ↦ hd2_α (by rw [← h, N.α_invol])
              have hα2 : N.α d₂ ≠ N.α d₁ := fun h ↦ hne12 (N.α.injective h).symm
              refine ⟨hne, ⟨N.α d₂, hα1, hα2⟩, ht.symm, ?_⟩
              change N.src (N.α (N.α d₂)) = N.tgt (N.α d₁)
              rw [N.α_invol, N.tgt_α, hs]
            · exact ⟨hne, ⟨e, h1, h2⟩, rfl, rfl⟩
        obtain ⟨D', _, _, M', hP', hS', hEq⟩ := ih (N.deleteEdge d₁)
          (by have := N.numEdges_deleteEdge d₁; omega) (N.isPlanar_deleteEdge hN d₁)
        exact ⟨D', inferInstance, inferInstance, M', hP', hS', hEq.trans hG⟩
      · push Not at hpar
        exact ⟨D₀, inferInstance, inferInstance, N, hN,
          ⟨hloop, fun d₁ d₂ hs ht ↦ by_contra fun hne ↦ hpar d₁ d₂ hne hs ht⟩, rfl⟩

lemma card_darts_of_isSimple (M : CombMap V D) (hS : M.IsSimple)
    [DecidableRel M.toSimpleGraph.Adj] :
    Fintype.card D = Fintype.card {p : V × V // M.toSimpleGraph.Adj p.1 p.2} := by
  let f : D → {p : V × V // M.toSimpleGraph.Adj p.1 p.2} :=
    fun d ↦ ⟨(M.src d, M.tgt d), ⟨hS.1 d, d, rfl, rfl⟩⟩
  refine Fintype.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro d₁ d₂ h
    have hp : (M.src d₁, M.tgt d₁) = (M.src d₂, M.tgt d₂) := congrArg Subtype.val h
    exact hS.2 d₁ d₂ (congrArg Prod.fst hp) (congrArg Prod.snd hp)
  · rintro ⟨⟨a, b⟩, ⟨_, d, h1, h2⟩⟩
    exact ⟨d, Subtype.ext (Prod.ext h1 h2)⟩

private lemma card_subtype_ne' {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} + 1 = Fintype.card α := by
  rw [Fintype.card_subtype]
  have h : (Finset.univ.filter fun x : α ↦ x ≠ a) = Finset.univ.erase a := by
    ext x; simp [Finset.mem_erase]
  rw [h, Finset.card_erase_add_one (Finset.mem_univ a), Finset.card_univ]


private lemma face_card_ge_three (M : CombMap V D) (hS : M.IsSimple)
    (hdeg : ∀ d : D, M.σ d ≠ d) [DecidableEq M.Face] (f : M.Face) :
    3 ≤ Fintype.card {d : D // M.faceOf d = f} := by
  obtain ⟨d, rfl⟩ := Quotient.exists_rep f
  let P := {x : D // M.faceOf x = M.faceOf d}
  let d₀ : P := ⟨d, rfl⟩
  let d₁ : P := ⟨M.φ d, M.faceOf_φ d⟩
  let d₂ : P := ⟨M.φ (M.φ d), by rw [M.faceOf_φ, M.faceOf_φ]⟩
  have h01 : d₀ ≠ d₁ := fun h ↦ hS.1 d (by
    have h' : M.src d = M.src (M.φ d) := congrArg (fun x : P ↦ M.src x.val) h
    rwa [M.src_φ] at h')
  have h12 : d₁ ≠ d₂ := fun h ↦ h01 (Subtype.ext (M.φ.injective (congrArg Subtype.val h)))
  have h02 : d₀ ≠ d₂ := fun h ↦ by
    have hφ2 : M.φ (M.φ d) = d := (congrArg Subtype.val h).symm
    have hs : M.src (M.φ d) = M.src (M.α d) := M.src_φ d
    have ht : M.tgt (M.φ d) = M.tgt (M.α d) := by
      rw [← M.src_φ (M.φ d), hφ2, M.tgt_α]
    exact hdeg (M.α d) (hS.2 (M.φ d) (M.α d) hs ht)
  have hle : ({d₀, d₁, d₂} : Finset P).card ≤ (Finset.univ : Finset P).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
    Finset.card_pair h12, Finset.card_univ] at hle
  exact hle

private lemma face_card_ge_four (M : CombMap V D) (hS : M.IsSimple)
    (hdeg : ∀ d : D, M.σ d ≠ d)
    (htf : ∀ a b c : V, M.toSimpleGraph.Adj a b → M.toSimpleGraph.Adj b c →
      ¬ M.toSimpleGraph.Adj c a)
    [DecidableEq M.Face] (f : M.Face) :
    4 ≤ Fintype.card {d : D // M.faceOf d = f} := by
  obtain ⟨d, rfl⟩ := Quotient.exists_rep f
  let P := {x : D // M.faceOf x = M.faceOf d}
  let d₀ : P := ⟨d, rfl⟩
  let d₁ : P := ⟨M.φ d, M.faceOf_φ d⟩
  let d₂ : P := ⟨M.φ (M.φ d), by rw [M.faceOf_φ, M.faceOf_φ]⟩
  let d₃ : P := ⟨M.φ (M.φ (M.φ d)), by rw [M.faceOf_φ, M.faceOf_φ, M.faceOf_φ]⟩
  have hne1 : ∀ x : D, M.φ x ≠ x := fun x h ↦ hS.1 x (by
    have h' := congrArg M.src h; rw [M.src_φ] at h'; exact h'.symm)
  have hne2 : ∀ x : D, M.φ (M.φ x) ≠ x := fun x h ↦ by
    have hs : M.src (M.φ x) = M.src (M.α x) := M.src_φ x
    have ht : M.tgt (M.φ x) = M.tgt (M.α x) := by rw [← M.src_φ (M.φ x), h, M.tgt_α]
    exact hdeg (M.α x) (hS.2 (M.φ x) (M.α x) hs ht)
  have h01 : d₀ ≠ d₁ := fun h ↦ hne1 d (congrArg Subtype.val h).symm
  have h12 : d₁ ≠ d₂ := fun h ↦ hne1 (M.φ d) (congrArg Subtype.val h).symm
  have h23 : d₂ ≠ d₃ := fun h ↦ hne1 (M.φ (M.φ d)) (congrArg Subtype.val h).symm
  have h02 : d₀ ≠ d₂ := fun h ↦ hne2 d (congrArg Subtype.val h).symm
  have h13 : d₁ ≠ d₃ := fun h ↦ hne2 (M.φ d) (congrArg Subtype.val h).symm
  have h03 : d₀ ≠ d₃ := fun h ↦ by
    have hφ3 : M.φ (M.φ (M.φ d)) = d := (congrArg Subtype.val h).symm
    have h01' : M.toSimpleGraph.Adj (M.src d) (M.tgt d) := ⟨hS.1 d, d, rfl, rfl⟩
    have h12' : M.toSimpleGraph.Adj (M.tgt d) (M.tgt (M.φ d)) :=
      ⟨by rw [← M.src_φ]; exact hS.1 (M.φ d), M.φ d, M.src_φ d, rfl⟩
    have ht2 : M.tgt (M.φ (M.φ d)) = M.src d := by rw [← M.src_φ, hφ3]
    have h20' : M.toSimpleGraph.Adj (M.tgt (M.φ d)) (M.src d) :=
      ⟨by rw [← M.src_φ (M.φ d), ← ht2]; exact hS.1 (M.φ (M.φ d)),
       M.φ (M.φ d), M.src_φ (M.φ d), ht2⟩
    exact htf _ _ _ h01' h12' h20'
  have hle : ({d₀, d₁, d₂, d₃} : Finset P).card ≤ (Finset.univ : Finset P).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
    Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_pair h23, Finset.card_univ] at hle
  exact hle

private lemma sum_face_card (M : CombMap V D) [Fintype M.Face] [DecidableEq M.Face] :
    ∑ f : M.Face, Fintype.card {d : D // M.faceOf d = f} = 2 * M.numEdges := by
  have heq : (Σ f : M.Face, {d : D // M.faceOf d = f}) ≃ D :=
    ⟨fun p ↦ p.2.val, fun d ↦ ⟨M.faceOf d, ⟨d, rfl⟩⟩, by rintro ⟨_, ⟨_, rfl⟩⟩; rfl, fun _ ↦ rfl⟩
  rw [← Fintype.card_sigma, Fintype.card_congr heq, M.two_mul_numEdges]

private lemma card_pair_ne {α : Type*} [Fintype α] [DecidableEq α] :
    Fintype.card {p : α × α // p.1 ≠ p.2} + Fintype.card α = Fintype.card α * Fintype.card α := by
  have hcomp := Fintype.card_subtype_compl (fun p : α × α ↦ p.1 = p.2)
  have hdiag : Fintype.card {p : α × α // p.1 = p.2} = Fintype.card α :=
    Fintype.card_congr
      ⟨fun p ↦ p.val.1, fun a ↦ ⟨(a, a), rfl⟩,
       fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl h), fun _ ↦ rfl⟩
  rw [Fintype.card_prod, hdiag] at hcomp
  have hne : Fintype.card {p : α × α // p.1 ≠ p.2} =
      Fintype.card {p : α × α // ¬ p.1 = p.2} := rfl
  have hle : Fintype.card α ≤ Fintype.card α * Fintype.card α := Nat.le_mul_self _
  omega

/-- Edge bound for simple planar combinatorial maps: if `|V| ≥ 3`, then `E ≤ 3|V| - 6`. -/
theorem numEdges_le_three_mul_card_sub_six (M : CombMap V D) (hM : M.IsPlanar)
    (hS : M.IsSimple) (hV : 3 ≤ Fintype.card V) :
    M.numEdges ≤ 3 * Fintype.card V - 6 := by
  suffices h : ∀ (n : ℕ) {V₀ : Type u} {D₀ : Type v} [Fintype V₀] [Fintype D₀]
      [DecidableEq V₀] [DecidableEq D₀] (N : CombMap V₀ D₀),
      Fintype.card V₀ = n → 3 ≤ n → N.IsPlanar → N.IsSimple →
      N.numEdges ≤ 3 * n - 6 from h (Fintype.card V) M rfl hV hM hS
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V₀ D₀ _ _ _ _ N hcard hn hP hSimp
    classical
    by_cases hn3 : n = 3
    · have hle : Fintype.card {p : V₀ × V₀ // N.toSimpleGraph.Adj p.1 p.2} ≤
          Fintype.card {p : V₀ × V₀ // p.1 ≠ p.2} :=
        Fintype.card_le_of_injective (fun p ↦ ⟨p.val, p.property.ne⟩) fun _ _ h ↦
          Subtype.ext (congrArg (Subtype.val : {p : V₀ × V₀ // p.1 ≠ p.2} → V₀ × V₀) h)
      have hne_card : Fintype.card {p : V₀ × V₀ // p.1 ≠ p.2} + Fintype.card V₀ =
          Fintype.card V₀ * Fintype.card V₀ := card_pair_ne
      rw [hcard, hn3] at hne_card
      have hD := N.card_darts_of_isSimple hSimp
      have h2E := N.two_mul_numEdges
      omega
    · by_cases hiso : ∃ a : V₀, ∀ d : D₀, N.src d ≠ a
      · rcases hiso with ⟨a, ha⟩
        have hV' := card_subtype_ne' a
        have h1 := ih (n - 1) (by omega) (N.deleteIsoVertex a ha) (by omega) (by omega)
          (N.isPlanar_deleteIsoVertex hP a ha) (N.isSimple_deleteIsoVertex hSimp a ha)
        change N.numEdges ≤ _ at h1; omega
      · push Not at hiso
        by_cases hdeg1 : ∃ d : D₀, N.σ d = d
        · rcases hdeg1 with ⟨d, hd⟩
          have hv : ∀ x : {z : D₀ // z ≠ d ∧ z ≠ N.α d}, N.src x.val ≠ N.src d := fun x hx ↦
            x.property.1 (((N.sameCycle_σ_iff.mpr hx.symm).eq_of_left hd).symm)
          let N₁ := N.deleteEdge d
          let N₂ := N₁.deleteIsoVertex (N.src d) hv
          have hV' := card_subtype_ne' (N.src d)
          have h1 := ih (n - 1) (by omega) N₂ (by omega) (by omega)
            (N₁.isPlanar_deleteIsoVertex (N.isPlanar_deleteEdge hP d) (N.src d) hv)
            (N₁.isSimple_deleteIsoVertex (N.isSimple_deleteEdge hSimp d) (N.src d) hv)
          have hE : N₂.numEdges + 1 = N.numEdges := N.numEdges_deleteEdge d
          omega
        · push Not at hdeg1
          have hIso0 : N.numIsolated = 0 := N.numIsolated_eq_zero_of_forall hiso
          have _ : Finite N.Face := Quotient.finite _
          have _ : Fintype N.Face := Fintype.ofFinite _
          have hsum := N.sum_face_card
          have hbound : 3 * Fintype.card N.Face ≤ 2 * N.numEdges := by
            rw [← hsum]
            calc 3 * Fintype.card N.Face = ∑ _f : N.Face, 3 := by
                  simp [Finset.sum_const, mul_comm]
              _ ≤ ∑ f : N.Face, Fintype.card {d : D₀ // N.faceOf d = f} :=
                  Finset.sum_le_sum fun f _ ↦ N.face_card_ge_three hSimp hdeg1 f
          have hF : N.numFaces = Fintype.card N.Face := N.numFaces_eq_card_face hIso0
          have _ : Nonempty V₀ := Fintype.card_pos_iff.mp (by omega)
          have hC : 1 ≤ N.numComps := N.one_le_numComps_of_nonempty
          rw [isPlanar_iff, eulerChar_def] at hP
          omega

/-- Edge bound for triangle-free simple planar maps: if `|V| ≥ 3`, then `E ≤ 2|V| - 4`. -/
theorem numEdges_le_two_mul_card_sub_four (M : CombMap V D) (hM : M.IsPlanar)
    (hS : M.IsSimple) (hV : 3 ≤ Fintype.card V)
    (htf : ∀ a b c : V, M.toSimpleGraph.Adj a b → M.toSimpleGraph.Adj b c →
      ¬ M.toSimpleGraph.Adj c a) :
    M.numEdges ≤ 2 * Fintype.card V - 4 := by
  suffices h : ∀ (n : ℕ) {V₀ : Type u} {D₀ : Type v} [Fintype V₀] [Fintype D₀]
      [DecidableEq V₀] [DecidableEq D₀] (N : CombMap V₀ D₀),
      Fintype.card V₀ = n → 3 ≤ n → N.IsPlanar → N.IsSimple →
      (∀ a b c : V₀, N.toSimpleGraph.Adj a b → N.toSimpleGraph.Adj b c →
        ¬ N.toSimpleGraph.Adj c a) →
      N.numEdges ≤ 2 * n - 4 from h (Fintype.card V) M rfl hV hM hS htf
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V₀ D₀ _ _ _ _ N hcard hn hP hSimp htf'
    classical
    by_cases hn3 : n = 3
    · by_contra hgt
      have hge3 : 3 ≤ N.numEdges := by omega
      have hD := N.card_darts_of_isSimple hSimp
      have h2E := N.two_mul_numEdges
      let f : {p : V₀ × V₀ // N.toSimpleGraph.Adj p.1 p.2} → {p : V₀ × V₀ // p.1 ≠ p.2} :=
        fun p ↦ ⟨p.val, p.property.ne⟩
      have hf_inj : Function.Injective f := fun _ _ h ↦
        Subtype.ext (congrArg (Subtype.val : {p : V₀ × V₀ // p.1 ≠ p.2} → V₀ × V₀) h)
      have hne_card : Fintype.card {p : V₀ × V₀ // p.1 ≠ p.2} = 6 := by
        have hc : Fintype.card {p : V₀ × V₀ // p.1 ≠ p.2} + Fintype.card V₀ =
            Fintype.card V₀ * Fintype.card V₀ := card_pair_ne
        rw [hcard, hn3] at hc; omega
      have hf_surj : Function.Surjective f := by
        have hcard_eq : Fintype.card {p : V₀ × V₀ // N.toSimpleGraph.Adj p.1 p.2} =
            Fintype.card {p : V₀ × V₀ // p.1 ≠ p.2} := by
          have hle := Fintype.card_le_of_injective f hf_inj; omega
        exact ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩).2
      have hadj : ∀ a b : V₀, a ≠ b → N.toSimpleGraph.Adj a b := fun a b hab ↦ by
        obtain ⟨⟨⟨a', b'⟩, ha⟩, hEq⟩ := hf_surj ⟨(a, b), hab⟩
        have hpair : (a', b') = (a, b) := congrArg Subtype.val hEq
        cases hpair; exact ha
      let e : V₀ ≃ Fin 3 := Fintype.equivFinOfCardEq (by omega)
      exact htf' (e.symm 0) (e.symm 1) (e.symm 2)
        (hadj _ _ (e.symm.injective.ne (by decide)))
        (hadj _ _ (e.symm.injective.ne (by decide)))
        (hadj _ _ (e.symm.injective.ne (by decide)))
    · by_cases hiso : ∃ a : V₀, ∀ d : D₀, N.src d ≠ a
      · rcases hiso with ⟨a, ha⟩
        have hV' := card_subtype_ne' a
        have htf_sub : ∀ x y z : {t : V₀ // t ≠ a},
            (N.deleteIsoVertex a ha).toSimpleGraph.Adj x y →
            (N.deleteIsoVertex a ha).toSimpleGraph.Adj y z →
            ¬ (N.deleteIsoVertex a ha).toSimpleGraph.Adj z x := fun x y z h1 h2 h3 ↦
          htf' x.val y.val z.val
            ⟨fun h ↦ h1.1 (Subtype.ext h), h1.2.choose, congrArg Subtype.val h1.2.choose_spec.1,
              congrArg Subtype.val h1.2.choose_spec.2⟩
            ⟨fun h ↦ h2.1 (Subtype.ext h), h2.2.choose, congrArg Subtype.val h2.2.choose_spec.1,
              congrArg Subtype.val h2.2.choose_spec.2⟩
            ⟨fun h ↦ h3.1 (Subtype.ext h), h3.2.choose, congrArg Subtype.val h3.2.choose_spec.1,
              congrArg Subtype.val h3.2.choose_spec.2⟩
        have h1 := ih (n - 1) (by omega) (N.deleteIsoVertex a ha) (by omega) (by omega)
          (N.isPlanar_deleteIsoVertex hP a ha) (N.isSimple_deleteIsoVertex hSimp a ha) htf_sub
        change N.numEdges ≤ _ at h1; omega
      · push Not at hiso
        by_cases hdeg1 : ∃ d : D₀, N.σ d = d
        · rcases hdeg1 with ⟨d, hd⟩
          have hv : ∀ x : {z : D₀ // z ≠ d ∧ z ≠ N.α d}, N.src x.val ≠ N.src d := fun x hx ↦
            x.property.1 (((N.sameCycle_σ_iff.mpr hx.symm).eq_of_left hd).symm)
          let N₁ := N.deleteEdge d
          let N₂ := N₁.deleteIsoVertex (N.src d) hv
          have htf2 : ∀ x y z : {t : V₀ // t ≠ N.src d},
              N₂.toSimpleGraph.Adj x y → N₂.toSimpleGraph.Adj y z →
              ¬ N₂.toSimpleGraph.Adj z x := fun x y z h1 h2 h3 ↦
            htf' x.val y.val z.val
              (N.toSimpleGraph_deleteEdge_le d ⟨fun h ↦ h1.1 (Subtype.ext h), h1.2.choose,
                congrArg Subtype.val h1.2.choose_spec.1, congrArg Subtype.val h1.2.choose_spec.2⟩)
              (N.toSimpleGraph_deleteEdge_le d ⟨fun h ↦ h2.1 (Subtype.ext h), h2.2.choose,
                congrArg Subtype.val h2.2.choose_spec.1, congrArg Subtype.val h2.2.choose_spec.2⟩)
              (N.toSimpleGraph_deleteEdge_le d ⟨fun h ↦ h3.1 (Subtype.ext h), h3.2.choose,
                congrArg Subtype.val h3.2.choose_spec.1, congrArg Subtype.val h3.2.choose_spec.2⟩)
          have hV' := card_subtype_ne' (N.src d)
          have h1 := ih (n - 1) (by omega) N₂ (by omega) (by omega)
            (N₁.isPlanar_deleteIsoVertex (N.isPlanar_deleteEdge hP d) (N.src d) hv)
            (N₁.isSimple_deleteIsoVertex (N.isSimple_deleteEdge hSimp d) (N.src d) hv) htf2
          have hE : N₂.numEdges + 1 = N.numEdges := N.numEdges_deleteEdge d
          omega
        · push Not at hdeg1
          have hIso0 : N.numIsolated = 0 := N.numIsolated_eq_zero_of_forall hiso
          have _ : Finite N.Face := Quotient.finite _
          have _ : Fintype N.Face := Fintype.ofFinite _
          have hsum := N.sum_face_card
          have hbound : 4 * Fintype.card N.Face ≤ 2 * N.numEdges := by
            rw [← hsum]
            calc 4 * Fintype.card N.Face = ∑ _f : N.Face, 4 := by
                  simp [Finset.sum_const, mul_comm]
              _ ≤ ∑ f : N.Face, Fintype.card {d : D₀ // N.faceOf d = f} :=
                  Finset.sum_le_sum fun f _ ↦ N.face_card_ge_four hSimp hdeg1 htf' f
          have hF : N.numFaces = Fintype.card N.Face := N.numFaces_eq_card_face hIso0
          have _ : Nonempty V₀ := Fintype.card_pos_iff.mp (by omega)
          have hC : 1 ≤ N.numComps := N.one_le_numComps_of_nonempty
          rw [isPlanar_iff, eulerChar_def] at hP
          omega

private lemma exists_isPlanar_eq_of_le [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (M : CombMap W D) (hM : M.IsPlanar) (hle : H ≤ M.toSimpleGraph) :
    ∃ (D' : Type v) (_ : Fintype D') (_ : DecidableEq D') (M' : CombMap W D'),
      M'.IsPlanar ∧ M'.toSimpleGraph = H := by
  suffices h : ∀ (n : ℕ) {D₀ : Type v} [Fintype D₀] [DecidableEq D₀] (N : CombMap W D₀),
      N.numEdges ≤ n → N.IsPlanar → H ≤ N.toSimpleGraph →
      ∃ (D' : Type v) (_ : Fintype D') (_ : DecidableEq D') (M' : CombMap W D'),
        M'.IsPlanar ∧ M'.toSimpleGraph = H from h M.numEdges M le_rfl hM hle
  intro n
  induction n with
  | zero =>
    intro D₀ _ _ N hE hN hle'
    have hcard : Fintype.card D₀ = 0 := by have := N.two_mul_numEdges; omega
    have _ : IsEmpty D₀ := Fintype.card_eq_zero_iff.mp hcard
    refine ⟨D₀, inferInstance, inferInstance, N, hN, le_antisymm ?_ hle'⟩
    intro a b ⟨_, d, _⟩; exact isEmptyElim d
  | succ n ih =>
    intro D₀ _ _ N hE hN hle'
    by_cases hex : ∃ d : D₀, ¬ H.Adj (N.src d) (N.tgt d)
    · rcases hex with ⟨d, hd⟩
      have hle_del : H ≤ (N.deleteEdge d).toSimpleGraph := by
        intro a b hab
        rcases hle' hab with ⟨hne, e, hs, ht⟩
        have h1 : e ≠ d := fun h ↦ hd (by rw [← h, hs, ht]; exact hab)
        have h2 : e ≠ N.α d := fun h ↦ hd (by
          rw [h, tgt_α] at ht; rw [h] at hs
          change N.tgt d = a at hs
          rw [hs, ht]; exact hab.symm)
        exact ⟨hne, ⟨e, h1, h2⟩, hs, ht⟩
      exact ih (N.deleteEdge d) (by have := N.numEdges_deleteEdge d; omega)
        (N.isPlanar_deleteEdge hN d) hle_del
    · push Not at hex
      refine ⟨D₀, inferInstance, inferInstance, N, hN, le_antisymm ?_ hle'⟩
      intro a b ⟨_, d, hs, ht⟩; rw [← hs, ← ht]; exact hex d

/-- Minor closure of planar combinatorial maps: every finite minor of the underlying graph of a
planar combinatorial map admits a planar combinatorial map. -/
theorem exists_isPlanar_of_isMinor [Fintype W] [DecidableEq W]
    (M : CombMap V D) (hM : M.IsPlanar) {H : SimpleGraph W}
    (hmin : IsMinor H M.toSimpleGraph) :
    ∃ (D' : Type v) (_ : Fintype D') (_ : DecidableEq D') (M' : CombMap W D'),
      M'.IsPlanar ∧ M'.toSimpleGraph = H := by
  suffices h : ∀ (n : ℕ) {V₀ : Type u} {D₀ : Type v} [Fintype V₀] [Fintype D₀]
      [DecidableEq V₀] [DecidableEq D₀] (N : CombMap V₀ D₀),
      Fintype.card V₀ + N.numEdges ≤ n → N.IsPlanar → IsMinor H N.toSimpleGraph →
      ∃ (D' : Type v) (_ : Fintype D') (_ : DecidableEq D') (M' : CombMap W D'),
        M'.IsPlanar ∧ M'.toSimpleGraph = H from
    h (Fintype.card V + M.numEdges) M le_rfl hM hmin
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V₀ D₀ _ _ _ _ N hmeas hP hmin'
    rcases hmin' with ⟨B, hB⟩
    by_cases hbig : ∃ w₀ : W, ∃ x ∈ B w₀, ∃ y ∈ B w₀, x ≠ y
    · rcases hbig with ⟨w₀, x, hx, y, hy, hxy⟩
      obtain ⟨p⟩ := (hB.connected w₀).preconnected ⟨x, hx⟩ ⟨y, hy⟩
      have hex_adj : ∃ a ∈ B w₀, ∃ b ∈ B w₀, N.toSimpleGraph.Adj a b := by
        cases p with
        | nil => exact absurd rfl hxy
        | @cons _ b _ hadj _ => exact ⟨x, hx, b.val, b.property, hadj⟩
      rcases hex_adj with ⟨a, ha, b, hb, hab⟩
      rcases hab with ⟨hne, d, rfl, rfl⟩
      let N' := N.contractEdge d hne
      let B' : W → Set {t : V₀ // t ≠ N.tgt d} := fun u₀ ↦ {t | t.val ∈ B u₀}
      have hB' : IsMinorModel H N'.toSimpleGraph B' := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro u₀
          by_cases huw : u₀ = w₀
          · subst huw; exact ⟨⟨N.src d, hne⟩, ha⟩
          · obtain ⟨z, hz⟩ := hB.nonempty u₀
            have hzb : z ≠ N.tgt d := fun h ↦ Set.disjoint_left.mp (hB.disjoint huw) hz (h ▸ hb)
            exact ⟨⟨z, hzb⟩, hz⟩
        · intro u₀
          have hne_u : Nonempty (B' u₀) := by
            by_cases huw : u₀ = w₀
            · subst huw; exact ⟨⟨⟨N.src d, hne⟩, ha⟩⟩
            · obtain ⟨z, hz⟩ := hB.nonempty u₀
              have hzb : z ≠ N.tgt d := fun h ↦ Set.disjoint_left.mp (hB.disjoint huw) hz (h ▸ hb)
              exact ⟨⟨⟨z, hzb⟩, hz⟩⟩
          refine { nonempty := hne_u, preconnected := fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ↦ ?_ }
          obtain ⟨q⟩ := (hB.connected u₀).preconnected ⟨v₁.val, hv₁⟩ ⟨v₂.val, hv₂⟩
          let projB : B u₀ → B' u₀ := fun z ↦ ⟨N.contractVert d hne z.val, by
            by_cases h : z.val = N.tgt d
            · have huw : u₀ = w₀ := by_contra fun hne' ↦
                Set.disjoint_left.mp (hB.disjoint hne') z.property (h ▸ hb)
              subst huw; rw [h, N.contractVert_tgt d hne]; exact ha
            · rw [N.contractVert_of_ne d hne h]; exact z.property⟩
          have hmap : ∀ {z₁ z₂ : B u₀} (q : (N.toSimpleGraph.induce (B u₀)).Walk z₁ z₂),
              (N'.toSimpleGraph.induce (B' u₀)).Reachable (projB z₁) (projB z₂) := by
            intro z₁ z₂ q
            induction q with
            | nil => exact Reachable.refl _
            | @cons p₁ p₂ p₃ hadj _ ihq =>
              refine Reachable.trans ?_ ihq
              rcases hadj with ⟨_, e, he1, he2⟩
              change N.src e = p₁.val at he1
              change N.tgt e = p₂.val at he2
              by_cases h1 : e = d
              · have hEq : projB p₁ = projB p₂ := Subtype.ext (by
                  change N.contractVert d hne p₁.val = N.contractVert d hne p₂.val
                  rw [← he1, ← he2, h1, N.contractVert_src, N.contractVert_tgt])
                rw [hEq]
              · by_cases h2 : e = N.α d
                · have hEq : projB p₁ = projB p₂ := Subtype.ext (by
                    change N.contractVert d hne p₁.val = N.contractVert d hne p₂.val
                    rw [← he1, ← he2, h2, N.src_α, N.tgt_α, N.contractVert_tgt, N.contractVert_src])
                  rw [hEq]
                · by_cases hEq : N.contractVert d hne p₁.val = N.contractVert d hne p₂.val
                  · have hEq' : projB p₁ = projB p₂ := Subtype.ext hEq
                    rw [hEq']
                  · exact (show (N'.toSimpleGraph.induce (B' u₀)).Adj (projB p₁) (projB p₂) from
                      ⟨hEq, ⟨e, h1, h2⟩, congrArg (N.contractVert d hne) he1,
                        congrArg (N.contractVert d hne) he2⟩).reachable
          have hres := hmap q
          have h1 : projB ⟨v₁.val, hv₁⟩ = ⟨v₁, hv₁⟩ := Subtype.ext (by
            change N.contractVert d hne v₁.val = v₁; exact N.contractVert_of_ne d hne v₁.property)
          have h2 : projB ⟨v₂.val, hv₂⟩ = ⟨v₂, hv₂⟩ := Subtype.ext (by
            change N.contractVert d hne v₂.val = v₂; exact N.contractVert_of_ne d hne v₂.property)
          rwa [h1, h2] at hres
        · intro u₁ u₂ hu
          exact Set.disjoint_left.mpr fun t hv₁ hv₂ ↦ Set.disjoint_left.mp (hB.disjoint hu) hv₁ hv₂
        · intro u₁ u₂ hadj
          obtain ⟨z₁, hz₁, z₂, hz₂, hne12, e, rfl, rfl⟩ := hB.exists_adj hadj
          have hne_u : u₁ ≠ u₂ := hadj.ne
          have h1 : e ≠ d := fun h ↦ by
            subst h
            exact Set.disjoint_left.mp (hB.disjoint hne_u) hz₁
              (by have : u₂ = w₀ := by_contra fun h' ↦ Set.disjoint_left.mp (hB.disjoint h') hz₂ hb
                  exact this ▸ ha)
          have h2 : e ≠ N.α d := fun h ↦ by
            subst h
            have ht : N.tgt (N.α d) = N.src d := N.tgt_α d
            exact Set.disjoint_left.mp (hB.disjoint hne_u)
              (by have : u₁ = w₀ := by_contra fun h' ↦ Set.disjoint_left.mp (hB.disjoint h') hz₁ hb
                  exact this ▸ ha)
              (ht ▸ hz₂)
          have hm1 : N.contractVert d hne (N.src e) ∈ B' u₁ := by
            by_cases h : N.src e = N.tgt d
            · have : u₁ = w₀ := by_contra fun h' ↦
                Set.disjoint_left.mp (hB.disjoint h') hz₁ (h ▸ hb)
              subst this; rw [h, N.contractVert_tgt d hne]; exact ha
            · rw [N.contractVert_of_ne d hne h]; exact hz₁
          have hm2 : N.contractVert d hne (N.tgt e) ∈ B' u₂ := by
            by_cases h : N.tgt e = N.tgt d
            · have : u₂ = w₀ := by_contra fun h' ↦
                Set.disjoint_left.mp (hB.disjoint h') hz₂ (h ▸ hb)
              subst this; rw [h, N.contractVert_tgt d hne]; exact ha
            · rw [N.contractVert_of_ne d hne h]; exact hz₂
          have hne' : N.contractVert d hne (N.src e) ≠ N.contractVert d hne (N.tgt e) := fun h ↦
            Set.disjoint_left.mp (hB.disjoint hne_u) hm1 (h ▸ hm2)
          exact ⟨_, hm1, _, hm2, hne', ⟨e, h1, h2⟩, rfl, rfl⟩
      have hV' := card_subtype_ne' (N.tgt d)
      have hE' : N'.numEdges + 1 = N.numEdges := N.numEdges_contractEdge d hne
      exact ih (Fintype.card {t : V₀ // t ≠ N.tgt d} + N'.numEdges) (by omega) N' le_rfl
        (N.isPlanar_contractEdge hP d hne) ⟨B', hB'⟩
    · push Not at hbig
      let f : W → V₀ := fun w₀ ↦ (hB.nonempty w₀).some
      have hf_mem : ∀ w₀, f w₀ ∈ B w₀ := fun w₀ ↦ (hB.nonempty w₀).some_mem
      have hf_eq : ∀ w₀ x, x ∈ B w₀ → x = f w₀ := fun w₀ x hx ↦ hbig w₀ x hx (f w₀) (hf_mem w₀)
      have hf_inj : Function.Injective f := fun w₁ w₂ hEq ↦ by_contra fun hne ↦
        Set.disjoint_left.mp (hB.disjoint hne) (hf_mem w₁) (hEq ▸ hf_mem w₂)
      have hf_adj : ∀ a b, H.Adj a b → N.toSimpleGraph.Adj (f a) (f b) := fun a b hab ↦ by
        obtain ⟨x, hx, y, hy, hadj⟩ := hB.exists_adj hab
        rwa [hf_eq a x hx, hf_eq b y hy] at hadj
      by_cases hexv : ∃ t : V₀, ∀ w₀ : W, f w₀ ≠ t
      · rcases hexv with ⟨t, ht⟩
        by_cases hinc : ∃ d : D₀, N.src d = t
        · rcases hinc with ⟨d, hd⟩
          have hf_adj' : ∀ a b, H.Adj a b → (N.deleteEdge d).toSimpleGraph.Adj (f a) (f b) := by
            intro a b hab
            rcases hf_adj a b hab with ⟨hne, e, h1, h2⟩
            have he1 : e ≠ d := fun h ↦ ht a (by rw [← h1, h, hd])
            have he2 : e ≠ N.α d := fun h ↦ ht b (by rw [← h2, h, tgt_α, hd])
            exact ⟨hne, ⟨e, he1, he2⟩, h1, h2⟩
          have hE' := N.numEdges_deleteEdge d
          exact ih (Fintype.card V₀ + (N.deleteEdge d).numEdges) (by omega) (N.deleteEdge d) le_rfl
            (N.isPlanar_deleteEdge hP d) (IsMinor.of_injective_of_adj hf_inj hf_adj')
        · push Not at hinc
          let f' : W → {x : V₀ // x ≠ t} := fun w₀ ↦ ⟨f w₀, ht w₀⟩
          have hf'_inj : Function.Injective f' := fun a b h ↦ hf_inj (congrArg Subtype.val h)
          have hf'_adj : ∀ a b, H.Adj a b →
              (N.deleteIsoVertex t hinc).toSimpleGraph.Adj (f' a) (f' b) := by
            intro a b hab
            rcases hf_adj a b hab with ⟨hne, e, h1, h2⟩
            exact ⟨fun h ↦ hne (congrArg Subtype.val h), e, Subtype.ext h1, Subtype.ext h2⟩
          have hV' := card_subtype_ne' t
          have hE' : (N.deleteIsoVertex t hinc).numEdges = N.numEdges := rfl
          exact ih (Fintype.card {x : V₀ // x ≠ t} + (N.deleteIsoVertex t hinc).numEdges)
            (by omega) (N.deleteIsoVertex t hinc) le_rfl
            (N.isPlanar_deleteIsoVertex hP t hinc) (IsMinor.of_injective_of_adj hf'_inj hf'_adj)
      · push Not at hexv
        let e : W ≃ V₀ := Equiv.ofBijective f ⟨hf_inj, hexv⟩
        let N₁ := N.reindexVert e.symm
        have hle : H ≤ N₁.toSimpleGraph := by
          intro a b hab
          have hadj := hf_adj a b hab
          have h1 : N₁.toSimpleGraph.Adj (e.symm (f a)) (e.symm (f b)) :=
            (N.toSimpleGraphReindexIso e.symm).map_rel_iff.mpr hadj
          have ha : e.symm (f a) = a := e.symm_apply_apply a
          have hb : e.symm (f b) = b := e.symm_apply_apply b
          rwa [ha, hb] at h1
        exact exists_isPlanar_eq_of_le N₁ ((N.isPlanar_reindexVert e.symm).mpr hP) hle

private lemma card_adj_eq_of_graph_eq {α : Type*} [Fintype α] {G₁ G₂ : SimpleGraph α}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) :
    Fintype.card {p : α × α // G₁.Adj p.1 p.2} = Fintype.card {p : α × α // G₂.Adj p.1 p.2} :=
  Fintype.card_congr
    ⟨fun p ↦ ⟨p.val, h ▸ p.property⟩, fun p ↦ ⟨p.val, h.symm ▸ p.property⟩, fun _ ↦ rfl, fun _ ↦
        rfl⟩

/-- Every planar combinatorial map has a Wagner-planar underlying simple graph (excludes both
$K_5$ and $K_{3,3}$ as minors). -/
theorem isWagnerPlanar_of_isPlanar (M : CombMap V D) (hM : M.IsPlanar) :
    M.toSimpleGraph.IsWagnerPlanar := by
  classical
  refine ⟨fun h5 ↦ ?_, fun h33 ↦ ?_⟩
  · obtain ⟨D₁, _, _, M₁, hP₁, hG₁⟩ := M.exists_isPlanar_of_isMinor hM h5
    obtain ⟨D₂, _, _, M₂, hP₂, hS₂, hG₂⟩ := M₁.exists_isSimple_of_isPlanar hP₁
    have hEq : M₂.toSimpleGraph = completeGraph (Fin 5) := hG₂.trans hG₁
    have hbound := M₂.numEdges_le_three_mul_card_sub_six hP₂ hS₂ (by decide)
    have hD : Fintype.card D₂ =
        Fintype.card {p : Fin 5 × Fin 5 // (completeGraph (Fin 5)).Adj p.1 p.2} :=
      (M₂.card_darts_of_isSimple hS₂).trans (card_adj_eq_of_graph_eq hEq)
    have h2E := M₂.two_mul_numEdges
    have hcard20 : Fintype.card {p : Fin 5 × Fin 5 // p.1 ≠ p.2} = 20 := by
      have hc : Fintype.card {p : Fin 5 × Fin 5 // p.1 ≠ p.2} + Fintype.card (Fin 5) =
          Fintype.card (Fin 5) * Fintype.card (Fin 5) := card_pair_ne
      simp only [Fintype.card_fin] at hc; omega
    have hD20 : Fintype.card D₂ = 20 := hD.trans (by
      rw [← hcard20]; exact Fintype.card_congr (Equiv.refl _))
    simp only [Fintype.card_fin] at hbound
    omega
  · obtain ⟨D₁, _, _, M₁, hP₁, hG₁⟩ := M.exists_isPlanar_of_isMinor hM h33
    obtain ⟨D₂, _, _, M₂, hP₂, hS₂, hG₂⟩ := M₁.exists_isSimple_of_isPlanar hP₁
    have hEq : M₂.toSimpleGraph = completeBipartiteGraph (Fin 3) (Fin 3) := hG₂.trans hG₁
    have htf : ∀ a b c : Fin 3 ⊕ Fin 3, M₂.toSimpleGraph.Adj a b →
        M₂.toSimpleGraph.Adj b c → ¬ M₂.toSimpleGraph.Adj c a := by
      rw [hEq]
      rintro (a | a) (b | b) (c | c) h1 h2 h3 <;> simp [completeBipartiteGraph] at h1 h2 h3
    have hbound := M₂.numEdges_le_two_mul_card_sub_four hP₂ hS₂ (by decide) htf
    have hD : Fintype.card D₂ = Fintype.card {p : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3) //
        (completeBipartiteGraph (Fin 3) (Fin 3)).Adj p.1 p.2} :=
      (M₂.card_darts_of_isSimple hS₂).trans (card_adj_eq_of_graph_eq hEq)
    have h2E := M₂.two_mul_numEdges
    have hcard18 : Fintype.card {p : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3) //
        (completeBipartiteGraph (Fin 3) (Fin 3)).Adj p.1 p.2} = 18 := by
      let e : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3) ≃
          {p : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3) //
            (completeBipartiteGraph (Fin 3) (Fin 3)).Adj p.1 p.2} :=
        { toFun := fun s ↦ match s with
            | Sum.inl (i, j) => ⟨(Sum.inl i, Sum.inr j), Or.inl ⟨rfl, rfl⟩⟩
            | Sum.inr (i, j) => ⟨(Sum.inr i, Sum.inl j), Or.inr ⟨rfl, rfl⟩⟩
          invFun := fun ⟨p, hp⟩ ↦ match p, hp with
            | (Sum.inl i, Sum.inr j), _ => Sum.inl (i, j)
            | (Sum.inr i, Sum.inl j), _ => Sum.inr (i, j)
            | (Sum.inl _, Sum.inl _), hp => by simp [completeBipartiteGraph] at hp
            | (Sum.inr _, Sum.inr _), hp => by simp [completeBipartiteGraph] at hp
          left_inv := by rintro (⟨i, j⟩ | ⟨i, j⟩) <;> rfl
          right_inv := by
            rintro ⟨⟨i | i, j | j⟩, hp⟩
            · simp [completeBipartiteGraph] at hp
            · rfl
            · rfl
            · simp [completeBipartiteGraph] at hp }
      rw [← Fintype.card_congr e]; decide
    rw [hcard18] at hD
    simp only [Fintype.card_sum, Fintype.card_fin] at hbound
    omega

/-- Every spanning subgraph of a planar combinatorial map is Wagner-planar. -/
theorem isWagnerPlanar_of_le (M : CombMap V D) (hM : M.IsPlanar) {H : SimpleGraph V}
    (hle : H ≤ M.toSimpleGraph) : H.IsWagnerPlanar :=
  (M.isWagnerPlanar_of_isPlanar hM).of_isMinor
    (IsMinor.of_injective_of_adj Function.injective_id fun _ _ h ↦ hle h)

/-! ### Section 2: $\mathbb{F}_2$ Cycle Space and Combinatorial Jordan Curve Theorem -/

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b; decide

private lemma zmod2_add_eq_one_iff (a b : ZMod 2) : a + b = 1 ↔ a ≠ b := by
  revert a b; decide

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma exists_edgeOf (M : CombMap V D) (e : M.Edge) : ∃ d : D, M.edgeOf d = e :=
  Quotient.exists_rep e

/-- The $\mathbb{F}_2$ boundary map $\partial : \mathbb{F}_2^E \to \mathbb{F}_2^V$, sending an
edge indicator vector `x` to the mod-2 incidence count at each vertex. -/
def boundaryMap (M : CombMap V D) : (M.Edge → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) where
  toFun x a := ∑ d ∈ Finset.univ.filter (fun d : D ↦ M.src d = a), x (M.edgeOf d)
  map_add' x y := by ext a; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext a; simp [Finset.mul_sum]

@[simp]
lemma boundaryMap_apply (M : CombMap V D) (x : M.Edge → ZMod 2) (a : V) :
    M.boundaryMap x a = ∑ d ∈ Finset.univ.filter (fun d : D ↦ M.src d = a), x (M.edgeOf d) := rfl

lemma boundaryMap_single_edgeOf (M : CombMap V D) {d : D} (hne : M.src d ≠ M.tgt d) :
    M.boundaryMap (Pi.single (M.edgeOf d) 1) =
      Pi.single (M.src d) (1 : ZMod 2) + Pi.single (M.tgt d) 1 := by
  ext a
  simp only [boundaryMap_apply, Pi.add_apply, Pi.single_apply]
  have hsum : ∑ x ∈ Finset.univ.filter (fun x : D ↦ M.src x = a),
      (if M.edgeOf x = M.edgeOf d then (1 : ZMod 2) else 0) =
      (if M.src d = a then (1 : ZMod 2) else 0) + (if M.tgt d = a then 1 else 0) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : (Finset.univ.filter (fun x : D ↦ M.src x = a)).filter
        (fun x : D ↦ M.edgeOf x = M.edgeOf d) =
        ({d, M.α d} : Finset D).filter (fun x : D ↦ M.src x = a) := by
      ext x; simp [M.edgeOf_eq_iff, and_comm]
    rw [hfilt]
    by_cases h1 : M.src d = a
    · have h2 : M.tgt d ≠ a := fun h ↦ hne (h1.trans h.symm)
      have hset : ({d, M.α d} : Finset D).filter (fun x : D ↦ M.src x = a) = {d} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · rfl
          · exact absurd hx h2
        · rintro rfl; exact ⟨Or.inl rfl, h1⟩
      rw [hset]; simp [h1, h2]
    · by_cases h2 : M.tgt d = a
      · have hset : ({d, M.α d} : Finset D).filter (fun x : D ↦ M.src x = a) = {M.α d} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hx⟩
            · exact absurd hx h1
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, h2⟩
        rw [hset]; simp [h1, h2]
      · have hset : ({d, M.α d} : Finset D).filter (fun x : D ↦ M.src x = a) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl)
          · exact h1
          · exact h2
        rw [hset]; simp [h1, h2]
  have hcomm : (M.src d = a) ↔ (a = M.src d) := eq_comm
  have hcomm' : (M.tgt d = a) ↔ (a = M.tgt d) := eq_comm
  simpa [hcomm, hcomm', eq_comm] using hsum

lemma sum_boundaryMap_eq_zero (M : CombMap V D) (x : M.Edge → ZMod 2) :
    ∑ a : V, M.boundaryMap x a = 0 := by
  simp only [boundaryMap_apply]
  have h1 : ∑ a : V, ∑ d ∈ Finset.univ.filter (fun d : D ↦ M.src d = a), x (M.edgeOf d) =
      ∑ d : D, x (M.edgeOf d) :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  rw [h1]
  have h2 : ∑ d : D, x (M.edgeOf d) =
      ∑ e : M.Edge, ∑ _d ∈ Finset.univ.filter (fun d : D ↦ M.edgeOf d = e), x e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := M.edgeOf) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun d hd ↦ ?_
    rw [(Finset.mem_filter.mp hd).2]
  rw [h2]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  have hcard : (Finset.univ.filter fun d : D ↦ M.edgeOf d = e).card = 2 := by
    rw [← Fintype.card_subtype]; exact M.card_edge_fiber e
  rw [Finset.sum_const, hcard, two_smul, zmod2_add_self]

/-- Dimension of the $\mathbb{F}_2$ cycle space `ker M.boundaryMap` for a connected map:
$\dim \ker \partial + |V| = |E| + 1$. -/
theorem finrank_ker_boundaryMap (M : CombMap V D) (hconn : M.toSimpleGraph.Connected) :
    Module.finrank (ZMod 2) (LinearMap.ker M.boundaryMap) + Fintype.card V = M.numEdges + 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let sumMap : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun y ↦ ∑ a : V, y a
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  have hrange : LinearMap.range M.boundaryMap = LinearMap.ker sumMap := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; exact M.sum_boundaryMap_eq_zero x
    · intro y hy
      obtain ⟨v₀⟩ := hconn.nonempty
      have hpair : ∀ a : V, Pi.single a (1 : ZMod 2) + Pi.single v₀ 1 ∈
          LinearMap.range M.boundaryMap := fun a ↦ by
        obtain ⟨p⟩ := hconn.preconnected a v₀
        induction p with
        | nil => refine ⟨0, ?_⟩; ext t; simp [zmod2_add_self]
        | @cons x b c hadj _ ih =>
          rcases hadj with ⟨hne, d, rfl, rfl⟩
          rcases ih with ⟨evec, hevec⟩
          refine ⟨Pi.single (M.edgeOf d) 1 + evec, ?_⟩
          rw [map_add, M.boundaryMap_single_edgeOf hne, hevec]
          ext t
          simp only [Pi.add_apply]
          let s_s : V → ZMod 2 := Pi.single (M.src d) 1
          let s_t : V → ZMod 2 := Pi.single (M.tgt d) 1
          let s_c : V → ZMod 2 := Pi.single c 1
          have hcancel : s_t t + s_t t = 0 := zmod2_add_self (s_t t)
          change s_s t + s_t t + (s_t t + s_c t) = s_s t + s_c t
          calc s_s t + s_t t + (s_t t + s_c t) = s_s t + (s_t t + s_t t) + s_c t := by ring
            _ = s_s t + s_c t := by rw [hcancel, add_zero]
      have hy_eq : y = ∑ a : V, y a • (Pi.single a (1 : ZMod 2) + Pi.single v₀ 1) := by
        ext t
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero]
        have h1 : ∑ a : V, (if t = a then y a else 0) = y t := by simp
        have h2 : ∑ a : V, (if t = v₀ then y a else 0) = if t = v₀ then ∑ a : V, y a else 0 := by
          split_ifs <;> simp
        have hy0 : ∑ a : V, y a = 0 := hy
        rw [h1, h2, hy0]; split_ifs <;> simp
      rw [hy_eq]
      exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (hpair a)
  have hsum_surj : LinearMap.range sumMap = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro c
    obtain ⟨v₀⟩ := hconn.nonempty
    exact ⟨Pi.single v₀ c, by simp [sumMap]⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker sumMap
  rw [hsum_surj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker M.boundaryMap
  rw [hrange, Module.finrank_fintype_fun_eq_card, M.card_edge_eq_numEdges] at h2
  omega

/-- Face boundary vector `M.faceVec f : M.Edge → ZMod 2`, supported on edges having `f` on
exactly one of their two sides. -/
noncomputable def faceVec (M : CombMap V D) (f : M.Face) (e : M.Edge) : ZMod 2 := by
  classical
  exact Quotient.liftOn e
    (fun d ↦ (if M.faceOf d = f then (1 : ZMod 2) else 0) +
      (if M.faceOf (M.α d) = f then 1 else 0))
    fun d₁ d₂ h ↦ by
      rcases h with rfl | rfl
      · rfl
      · simp [M.α_invol, add_comm]

@[simp]
lemma faceVec_edgeOf (M : CombMap V D) (f : M.Face) (d : D) [DecidableEq M.Face] :
    M.faceVec f (M.edgeOf d) =
      (if M.faceOf d = f then (1 : ZMod 2) else 0) + (if M.faceOf (M.α d) = f then 1 else 0) := by
  unfold faceVec
  rw [M.liftOn_edgeOf]
  congr 1 <;> split_ifs <;> rfl

/-- Every face boundary vector lies in the $\mathbb{F}_2$ cycle space `ker M.boundaryMap`. -/
theorem faceVec_mem_ker_boundaryMap (M : CombMap V D) (f : M.Face) :
    M.faceVec f ∈ LinearMap.ker M.boundaryMap := by
  classical
  rw [LinearMap.mem_ker]
  ext a
  simp only [boundaryMap_apply, Pi.zero_apply, M.faceVec_edgeOf, Finset.sum_add_distrib]
  have hσ_bij : ∑ d ∈ Finset.univ.filter (fun d : D ↦ M.src d = a),
      (if M.faceOf (M.α d) = f then (1 : ZMod 2) else 0) =
      ∑ d ∈ Finset.univ.filter (fun d : D ↦ M.src d = a),
      (if M.faceOf d = f then (1 : ZMod 2) else 0) := by
    refine Finset.sum_bij (fun d _ ↦ M.σ d) ?_ ?_ ?_ ?_
    · intro d hd; rw [Finset.mem_filter] at hd ⊢
      exact ⟨Finset.mem_univ _, (M.src_σ d).trans hd.2⟩
    · intro d₁ _ d₂ _ h; exact M.σ.injective h
    · intro d hd; rw [Finset.mem_filter] at hd
      refine ⟨M.σ.symm d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, M.σ.apply_symm_apply d⟩
      have h := M.src_σ (M.σ.symm d); rw [M.σ.apply_symm_apply, hd.2] at h; exact h.symm
    · intro d _; rw [M.faceOf_α_eq_faceOf_σ]
  rw [hσ_bij, zmod2_add_self]

private lemma sum_smul_faceVec_edgeOf (M : CombMap V D) [Fintype M.Face]
    (c : M.Face → ZMod 2) (d : D) :
    (∑ f : M.Face, c f • M.faceVec f) (M.edgeOf d) =
      c (M.faceOf d) + c (M.faceOf (M.α d)) := by
  classical
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M.faceVec_edgeOf, mul_add,
    Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

private lemma face_const_of_eq_on_α (M : CombMap V D) (hconn : M.toSimpleGraph.Connected)
    (c : M.Face → ZMod 2) (hα : ∀ d : D, c (M.faceOf d) = c (M.faceOf (M.α d))) :
    ∀ f₁ f₂ : M.Face, c f₁ = c f₂ := by
  have hσ : ∀ d : D, c (M.faceOf (M.σ d)) = c (M.faceOf d) := fun d ↦ by
    rw [← M.faceOf_α_eq_faceOf_σ, ← hα]
  have hsrc : ∀ d₁ d₂ : D, M.src d₁ = M.src d₂ → c (M.faceOf d₁) = c (M.faceOf d₂) := by
    intro d₁ d₂ h
    obtain ⟨n, hn⟩ := M.σ_trans d₁ d₂ h
    rw [← hn]; clear hn h
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hσ, ih]
  have hwalk : ∀ {a b : V} (p : M.toSimpleGraph.Walk a b) (d₁ d₂ : D),
      M.src d₁ = a → M.src d₂ = b → c (M.faceOf d₁) = c (M.faceOf d₂) := by
    intro a b p
    induction p with
    | nil => intro d₁ d₂ h1 h2; exact hsrc d₁ d₂ (h1.trans h2.symm)
    | @cons x y z hadj _ ih =>
      intro d₁ d₂ h1 h2
      rcases hadj with ⟨_, e, he1, he2⟩
      exact (hsrc d₁ e (h1.trans he1.symm)).trans ((hα e).trans (ih (M.α e) d₂ he2 h2))
  intro f₁ f₂
  obtain ⟨d₁, rfl⟩ := Quotient.exists_rep f₁
  obtain ⟨d₂, rfl⟩ := Quotient.exists_rep f₂
  obtain ⟨p⟩ := hconn.preconnected (M.src d₁) (M.src d₂)
  exact hwalk p d₁ d₂ rfl rfl

/-- For a connected map `M` and any chosen outer face `f_out`, the remaining face boundary
vectors are linearly independent over `ZMod 2`. -/
theorem linearIndependent_faceVec (M : CombMap V D) (hconn : M.toSimpleGraph.Connected)
    (f_out : M.Face) :
    LinearIndependent (ZMod 2) (fun f : {f : M.Face // f ≠ f_out} ↦
      (⟨M.faceVec f.val, M.faceVec_mem_ker_boundaryMap f.val⟩ : LinearMap.ker M.boundaryMap)) := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Finite M.Face := Quotient.finite _
  have _ : Fintype M.Face := Fintype.ofFinite _
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let c : M.Face → ZMod 2 := fun f ↦ if h : f = f_out then 0 else g ⟨f, h⟩
  have hsum_eq : ∑ f : M.Face, c f • M.faceVec f = 0 := by
    have hval := congrArg Subtype.val hg
    simp only [ZeroMemClass.coe_zero, Submodule.coe_sum, SetLike.val_smul] at hval
    have h1 : ∑ f : M.Face, c f • M.faceVec f =
        ∑ f : {f : M.Face // f ≠ f_out}, g f • M.faceVec f.val := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f_out)]
      have h0 : c f_out • M.faceVec f_out = 0 := by simp [c]
      rw [h0, zero_add]
      refine Finset.sum_bij (fun f hf ↦ ⟨f, (Finset.mem_erase.mp hf).1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun f _ ↦ ⟨f.val, Finset.mem_erase.mpr ⟨f.property, Finset.mem_univ _⟩, rfl⟩)
        (fun f hf ↦ by simp [c, (Finset.mem_erase.mp hf).1])
    rw [h1, hval]
  have hα : ∀ d : D, c (M.faceOf d) = c (M.faceOf (M.α d)) := fun d ↦ by
    have h := congrFun hsum_eq (M.edgeOf d)
    rw [M.sum_smul_faceVec_edgeOf c d, Pi.zero_apply, zmod2_add_eq_zero_iff] at h
    exact h
  intro ⟨f, hf⟩
  have hconst := M.face_const_of_eq_on_α hconn c hα f f_out
  simp only [c, hf, ↓reduceDIte] at hconst
  exact hconst

/-- **Combinatorial Jordan Curve Theorem over $\mathbb{F}_2$**: for any connected planar
combinatorial map `M` with at least one dart, any chosen outer face `f_out`, and any
$\mathbb{F}_2$-cycle `z ∈ ker M.boundaryMap`, there is a unique face subset `Inside : Set M.Face`
not containing `f_out` whose coboundary is `z` (an edge separates `Inside` from `Insideᶜ` iff
`z e = 1`). -/
theorem exists_jordanSide_of_mem_cycleSpace (M : CombMap V D)
    (hconn : M.toSimpleGraph.Connected) (hplanar : M.IsPlanar) [Nonempty D]
    (f_out : M.Face) (z : M.Edge → ZMod 2) (hz : z ∈ LinearMap.ker M.boundaryMap) :
    ∃! Inside : Set M.Face, f_out ∉ Inside ∧
      ∀ d : D, (M.faceOf d ∈ Inside ↔ M.faceOf (M.α d) ∉ Inside) ↔ z (M.edgeOf d) = 1 := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Finite M.Face := Quotient.finite _
  have _ : Fintype M.Face := Fintype.ofFinite _
  have hIso0 : M.numIsolated = 0 := M.numIsolated_eq_zero_of_forall fun a ↦ by
    obtain ⟨d₀⟩ := ‹Nonempty D›
    obtain ⟨p⟩ := hconn.preconnected a (M.src d₀)
    cases p with
    | nil => exact ⟨d₀, rfl⟩
    | cons hadj _ => obtain ⟨_, d, hd, _⟩ := hadj; exact ⟨d, hd⟩
  have hC1 : M.numComps = 1 := M.numComps_eq_one_of_connected hconn
  have hF : M.numFaces = Fintype.card M.Face := M.numFaces_eq_card_face hIso0
  have hdim := M.finrank_ker_boundaryMap hconn
  rw [isPlanar_iff, eulerChar_def] at hplanar
  have hcard_ne := card_subtype_ne' f_out
  have hcard_eq : Fintype.card {f : M.Face // f ≠ f_out} =
      Module.finrank (ZMod 2) (LinearMap.ker M.boundaryMap) := by omega
  let b_fun : {f : M.Face // f ≠ f_out} → LinearMap.ker M.boundaryMap :=
    fun f ↦ ⟨M.faceVec f.val, M.faceVec_mem_ker_boundaryMap f.val⟩
  let B := basisOfLinearIndependentOfCardEqFinrank' b_fun
    (M.linearIndependent_faceVec hconn f_out) hcard_eq
  let g : {f : M.Face // f ≠ f_out} → ZMod 2 := fun f ↦ B.repr ⟨z, hz⟩ f
  let c : M.Face → ZMod 2 := fun f ↦ if h : f = f_out then 0 else g ⟨f, h⟩
  have hz_eq : ∑ f : M.Face, c f • M.faceVec f = z := by
    have hrepr := B.sum_repr ⟨z, hz⟩
    have hval := congrArg Subtype.val hrepr
    simp only [Submodule.coe_sum, SetLike.val_smul] at hval
    have hBi : ∀ i : {f : M.Face // f ≠ f_out}, (B i : M.Edge → ZMod 2) = M.faceVec i.val := fun i ↦
      congrArg Subtype.val (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' b_fun
        (M.linearIndependent_faceVec hconn f_out) hcard_eq) i)
    simp only [hBi] at hval
    have h1 : ∑ f : M.Face, c f • M.faceVec f =
        ∑ f : {f : M.Face // f ≠ f_out}, g f • M.faceVec f.val := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f_out)]
      have h0 : c f_out • M.faceVec f_out = 0 := by simp [c]
      rw [h0, zero_add]
      refine Finset.sum_bij (fun f hf ↦ ⟨f, (Finset.mem_erase.mp hf).1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun f _ ↦ ⟨f.val, Finset.mem_erase.mpr ⟨f.property, Finset.mem_univ _⟩, rfl⟩)
        (fun f hf ↦ by simp [c, (Finset.mem_erase.mp hf).1])
    rw [h1]; exact hval
  refine ⟨{f : M.Face | c f = 1}, ⟨by simp [c], fun d ↦ ?_⟩, ?_⟩
  · have hze : z (M.edgeOf d) = c (M.faceOf d) + c (M.faceOf (M.α d)) := by
      rw [← hz_eq, M.sum_smul_faceVec_edgeOf c d]
    rw [hze, zmod2_add_eq_one_iff]
    change (c (M.faceOf d) = 1 ↔ c (M.faceOf (M.α d)) ≠ 1) ↔ c (M.faceOf d) ≠ c (M.faceOf (M.α d))
    rcases zmod2_eq_zero_or_one (c (M.faceOf d)) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (c (M.faceOf (M.α d))) with h2 | h2 <;>
      rw [h1, h2] <;> simp
  · rintro Inside' ⟨hout', hiff'⟩
    let c' : M.Face → ZMod 2 := fun f ↦ if f ∈ Inside' then 1 else 0
    have hdiff : ∀ d : D, (c + c') (M.faceOf d) = (c + c') (M.faceOf (M.α d)) := fun d ↦ by
      have h1 : c (M.faceOf d) + c (M.faceOf (M.α d)) = z (M.edgeOf d) := by
        rw [← hz_eq, M.sum_smul_faceVec_edgeOf c d]
      have h2 : c' (M.faceOf d) + c' (M.faceOf (M.α d)) = z (M.edgeOf d) := by
        have hd' := hiff' d
        by_cases hm1 : M.faceOf d ∈ Inside' <;> by_cases hm2 : M.faceOf (M.α d) ∈ Inside'
        · have hz0 : z (M.edgeOf d) ≠ 1 := fun h ↦ (hd'.mpr h).mp hm1 hm2
          have hz0' : z (M.edgeOf d) = 0 := (zmod2_eq_zero_or_one _).resolve_right hz0
          simp only [c', hm1, hm2, ↓reduceIte, hz0', zmod2_add_self]
        · have hz1 : z (M.edgeOf d) = 1 := hd'.mp ⟨fun _ ↦ hm2, fun _ ↦ hm1⟩
          simp only [c', hm1, hm2, ↓reduceIte, hz1, add_zero]
        · have hz1 : z (M.edgeOf d) = 1 := hd'.mp ⟨fun h ↦ absurd h hm1, fun h ↦ absurd hm2 h⟩
          simp only [c', hm1, hm2, ↓reduceIte, hz1, zero_add]
        · have hz0 : z (M.edgeOf d) ≠ 1 := fun h ↦ hm1 ((hd'.mpr h).mpr hm2)
          have hz0' : z (M.edgeOf d) = 0 := (zmod2_eq_zero_or_one _).resolve_right hz0
          simp only [c', hm1, hm2, ↓reduceIte, hz0', add_zero]
      have h3 : (c (M.faceOf d) + c' (M.faceOf d)) +
          (c (M.faceOf (M.α d)) + c' (M.faceOf (M.α d))) = 0 := by
        calc (c (M.faceOf d) + c' (M.faceOf d)) + (c (M.faceOf (M.α d)) + c' (M.faceOf (M.α d)))
            = (c (M.faceOf d) + c (M.faceOf (M.α d))) +
                (c' (M.faceOf d) + c' (M.faceOf (M.α d))) := by ring
          _ = z (M.edgeOf d) + z (M.edgeOf d) := by rw [h1, h2]
          _ = 0 := zmod2_add_self _
      exact (zmod2_add_eq_zero_iff _ _).mp h3
    ext f
    have hconst := M.face_const_of_eq_on_α hconn (c + c') hdiff f f_out
    have hout0 : (c + c') f_out = 0 := by simp [c, c', hout']
    rw [hout0] at hconst
    have hcc' : c f = c' f := (zmod2_add_eq_zero_iff _ _).mp hconst
    change f ∈ Inside' ↔ c f = 1
    rw [hcc']
    by_cases hf : f ∈ Inside' <;> simp [c', hf]

/-- Endpoints of an undirected map edge as an unordered pair `Sym2 V`. -/
def edgeEndpoints (M : CombMap V D) (e : M.Edge) : Sym2 V :=
  Quotient.liftOn e (fun d ↦ s(M.src d, M.tgt d)) fun d₁ d₂ h ↦ by
    rcases h with rfl | rfl
    · rfl
    · rw [M.src_α, M.tgt_α, Sym2.eq_swap]

@[simp]
lemma edgeEndpoints_edgeOf (M : CombMap V D) (d : D) :
    M.edgeEndpoints (M.edgeOf d) = s(M.src d, M.tgt d) := rfl

lemma edgeEndpoints_injective_of_isSimple (M : CombMap V D) (hS : M.IsSimple) :
    Function.Injective M.edgeEndpoints := by
  intro e₁ e₂ hEq
  obtain ⟨d₁, rfl⟩ := M.exists_edgeOf e₁
  obtain ⟨d₂, rfl⟩ := M.exists_edgeOf e₂
  have hp : s(M.src d₁, M.tgt d₁) = s(M.src d₂, M.tgt d₂) := hEq
  rw [Sym2.eq_iff] at hp
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact congrArg M.edgeOf (hS.2 d₁ d₂ h1 h2)
  · have hEq' : d₁ = M.α d₂ := hS.2 d₁ (M.α d₂) h1 (by simp [h2])
    rw [hEq', M.edgeOf_α]

/-- Canonical choice of one map edge realizing an unordered vertex pair `p : Sym2 V`. -/
noncomputable def chooseEdge (M : CombMap V D) (p : Sym2 V) : Option M.Edge := by
  classical
  exact if h : ∃ e : M.Edge, M.edgeEndpoints e = p then some h.choose else none

/-- The $\mathbb{F}_2$ edge vector associated to a walk in `M.toSimpleGraph`, using `chooseEdge`
to pick one map edge per step. -/
noncomputable def walkVec (M : CombMap V D) :
    {a b : V} → M.toSimpleGraph.Walk a b → (M.Edge → ZMod 2)
  | _, _, .nil => 0
  | a, _, .cons (v := b) _ q =>
      (match M.chooseEdge s(a, b) with | some e => Pi.single e 1 | none => 0) + M.walkVec q

lemma boundaryMap_walkVec (M : CombMap V D) {a b : V} (p : M.toSimpleGraph.Walk a b) :
    M.boundaryMap (M.walkVec p) = Pi.single a (1 : ZMod 2) + Pi.single b 1 := by
  induction p with
  | nil =>
    ext t; simp [walkVec, zmod2_add_self]
  | @cons x y z hadj q ih =>
    simp only [walkVec, map_add, ih]
    rcases hadj with ⟨hne, d, rfl, rfl⟩
    have hex : ∃ e : M.Edge, M.edgeEndpoints e = s(M.src d, M.tgt d) := ⟨M.edgeOf d, rfl⟩
    have hch : M.chooseEdge s(M.src d, M.tgt d) = some hex.choose := by
      unfold chooseEdge; simp [hex]
    rw [hch]
    obtain ⟨d', hd'⟩ := M.exists_edgeOf hex.choose
    have hep : s(M.src d', M.tgt d') = s(M.src d, M.tgt d) := by
      have hspec := hex.choose_spec; rwa [← hd'] at hspec
    rw [Sym2.eq_iff] at hep
    have hbd : M.boundaryMap (Pi.single hex.choose 1) =
        Pi.single (M.src d) (1 : ZMod 2) + Pi.single (M.tgt d) 1 := by
      rw [← hd']
      rcases hep with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [M.boundaryMap_single_edgeOf (by rw [h1, h2]; exact hne), h1, h2]
      · rw [M.boundaryMap_single_edgeOf (by rw [h1, h2]; exact hne.symm), h1, h2, add_comm]
    rw [hbd]
    ext t
    simp only [Pi.add_apply]
    let s_s : V → ZMod 2 := Pi.single (M.src d) 1
    let s_t : V → ZMod 2 := Pi.single (M.tgt d) 1
    let s_z : V → ZMod 2 := Pi.single z 1
    have hcancel : s_t t + s_t t = 0 := zmod2_add_self (s_t t)
    change s_s t + s_t t + (s_t t + s_z t) = s_s t + s_z t
    calc s_s t + s_t t + (s_t t + s_z t) = s_s t + (s_t t + s_t t) + s_z t := by ring
      _ = s_s t + s_z t := by rw [hcancel, add_zero]

lemma walkVec_mem_ker_boundaryMap (M : CombMap V D) {a : V} (p : M.toSimpleGraph.Walk a a) :
    M.walkVec p ∈ LinearMap.ker M.boundaryMap := by
  rw [LinearMap.mem_ker, M.boundaryMap_walkVec]
  ext t; simp [zmod2_add_self]

lemma walkVec_apply_of_isTrail (M : CombMap V D) {a b : V} (p : M.toSimpleGraph.Walk a b)
    (ht : p.IsTrail) (e : M.Edge) :
    M.walkVec p e =
      if M.chooseEdge (M.edgeEndpoints e) = some e ∧ M.edgeEndpoints e ∈ p.edges then 1 else 0 := by
  induction p with
  | nil => simp [walkVec]
  | @cons x y z hadj q ih =>
    have hnd : (s(x, y) :: q.edges).Nodup := ht.edges_nodup
    rw [List.nodup_cons] at hnd
    have htq : q.IsTrail := ⟨hnd.2⟩
    have hex : ∃ e₀ : M.Edge, M.edgeEndpoints e₀ = s(x, y) := by
      rcases hadj with ⟨_, d, rfl, rfl⟩; exact ⟨M.edgeOf d, rfl⟩
    have hch : M.chooseEdge s(x, y) = some hex.choose := by
      unfold chooseEdge; simp [hex]
    simp only [walkVec, hch, Pi.add_apply, ih htq, Walk.edges_cons, List.mem_cons]
    by_cases he : e = hex.choose
    · subst he
      have hep : M.edgeEndpoints hex.choose = s(x, y) := hex.choose_spec
      rw [Pi.single_eq_same, hep, hch]
      simp [hnd.1]
    · rw [Pi.single_eq_of_ne he, zero_add]
      by_cases hep : M.edgeEndpoints e = s(x, y)
      · rw [hep, hch]; simp [Ne.symm he, hnd.1]
      · simp [hep]

lemma walkVec_eq_one_iff_of_isSimple (M : CombMap V D) (hS : M.IsSimple) {a b : V}
    (p : M.toSimpleGraph.Walk a b) (ht : p.IsTrail) (d : D) :
    M.walkVec p (M.edgeOf d) = 1 ↔ s(M.src d, M.tgt d) ∈ p.edges := by
  rw [M.walkVec_apply_of_isTrail p ht (M.edgeOf d), M.edgeEndpoints_edgeOf]
  have hch : M.chooseEdge s(M.src d, M.tgt d) = some (M.edgeOf d) := by
    have hex : ∃ e : M.Edge, M.edgeEndpoints e = s(M.src d, M.tgt d) := ⟨M.edgeOf d, rfl⟩
    unfold chooseEdge; simp only [hex, ↓reduceDIte, Option.some.injEq]
    exact M.edgeEndpoints_injective_of_isSimple hS hex.choose_spec
  rw [hch]
  by_cases hmem : s(M.src d, M.tgt d) ∈ p.edges <;> simp [hmem]

/-- Jordan partition for any simple cycle in a connected planar combinatorial map `M`,
expressed via the lifted $\mathbb{F}_2$ cycle `M.walkVec p`. -/
theorem exists_jordanSide_of_isCycle (M : CombMap V D) (hconn : M.toSimpleGraph.Connected)
    (hplanar : M.IsPlanar) [Nonempty D] (f_out : M.Face) {a : V}
    (p : M.toSimpleGraph.Walk a a) (_hp : p.IsCycle) :
    ∃! Inside : Set M.Face, f_out ∉ Inside ∧
      ∀ d : D, (M.faceOf d ∈ Inside ↔ M.faceOf (M.α d) ∉ Inside) ↔
        M.walkVec p (M.edgeOf d) = 1 :=
  M.exists_jordanSide_of_mem_cycleSpace hconn hplanar f_out (M.walkVec p)
    (M.walkVec_mem_ker_boundaryMap p)

/-- **Jordan Cycle Partition** for simple connected planar combinatorial maps: any simple cycle
`p` partitions `M.Face` uniquely into `Inside` (not containing `f_out`) and `Insideᶜ` such that
a dart `d` crosses between `Inside` and `Insideᶜ` if and only if `s(M.src d, M.tgt d) ∈ p.edges`. -/
theorem jordan_cycle_partition (M : CombMap V D) (hconn : M.toSimpleGraph.Connected)
    (hplanar : M.IsPlanar) (hS : M.IsSimple) [Nonempty D] (f_out : M.Face) {a : V}
    (p : M.toSimpleGraph.Walk a a) (hp : p.IsCycle) :
    ∃! Inside : Set M.Face, f_out ∉ Inside ∧
      ∀ d : D, (M.faceOf d ∈ Inside ↔ M.faceOf (M.α d) ∉ Inside) ↔
        s(M.src d, M.tgt d) ∈ p.edges := by
  have h := M.exists_jordanSide_of_isCycle hconn hplanar f_out p hp
  have hiff : ∀ d : D, M.walkVec p (M.edgeOf d) = 1 ↔ s(M.src d, M.tgt d) ∈ p.edges :=
    fun d ↦ M.walkVec_eq_one_iff_of_isSimple hS p hp.isTrail d
  simpa only [hiff] using h

end CombMap

end SimpleGraph
