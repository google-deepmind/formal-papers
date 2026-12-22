module

public import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber
public import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.CFIHomomorphism

import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Fintype.BigOperators

/-!
# Oddomorphism Parity Propagation and Placement Cop-Win Pullback

This module develops two structural reductions for the non-monotone and monotone vertex-robber
`q`-placement `k`-cops-and-robber games (`PaperLib.Combinatorics.GraphMinor.PlacementCopRobber`)
and oddomorphisms (`PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.CFIHomomorphism`),
in Lean with standard Lean axioms:

1. **Connected-component decomposition**:
   - `SimpleGraph.isVertexPlacementCopWin_iff_forall_connectedComponent`,
     `SimpleGraph.IsVertexPlacementCopWin.connectedComponent`,
     `SimpleGraph.isMonVertexPlacementCopWin_iff_forall_connectedComponent`, and
     `SimpleGraph.IsMonVertexPlacementCopWin.connectedComponent`: a simple graph `G` is
     `(k, q)`-cop-win (monotone or non-monotone) if and only if each of its connected components
     `C.toSimpleGraph` is `(k, q)`-cop-win.
2. **Oddomorphism parity propagation and monotone strategy pullback**:
   - `SimpleGraph.IsOddomorphism.odd_fiber`: along any connected base graph `F₀`, an oddomorphism
     `(φ : A' →g F₀, W)` forces every fiber `W ∩ φ ⁻¹' {u}` to have odd cardinality.
   - `SimpleGraph.isVertexPlacementCopWin_of_isMonVertexPlacementCopWin_of_isOddomorphism` and
     `SimpleGraph.IsMonVertexPlacementCopWin.isVertexPlacementCopWin_of_isOddomorphism`: if `A'`
     has a monotone `(k, q)`-cop-win strategy and admits an oddomorphism onto a connected graph
     `F₀`, then `F₀` has a (non-monotone) `(k, q)`-cop-win strategy obtained by pushing forward the
     cop placements and tracking a connected robber component in `A'` whose `W`-intersection over
     the current robber vertex in `F₀` has odd size.

## Main declarations

* `SimpleGraph.isVertexPlacementCopWin_iff_forall_connectedComponent`,
  `SimpleGraph.IsVertexPlacementCopWin.connectedComponent`.
* `SimpleGraph.isMonVertexPlacementCopWin_iff_forall_connectedComponent`,
  `SimpleGraph.IsMonVertexPlacementCopWin.connectedComponent`.
* `SimpleGraph.IsOddomorphism.odd_fiber`.
* `SimpleGraph.isVertexPlacementCopWin_of_isMonVertexPlacementCopWin_of_isOddomorphism`,
  `SimpleGraph.IsMonVertexPlacementCopWin.isVertexPlacementCopWin_of_isOddomorphism`.

## Formalization notes

None.
-/

public section

namespace SimpleGraph

/-! ### 1. Connected-Component Decomposition of Placement Cop-Win Games -/

section ConnectedComponentDecomp

private lemma preimage_val_finite_and_ncard_le {V : Type*} {G : SimpleGraph V}
    (C : G.ConnectedComponent) {X : Set V} {k : ℕ} (hX : X.Finite ∧ X.ncard ≤ k) :
    (Subtype.val ⁻¹' X : Set C).Finite ∧ (Subtype.val ⁻¹' X : Set C).ncard ≤ k := by
  refine ⟨hX.1.preimage Subtype.val_injective.injOn, ?_⟩
  have hsub : Subtype.val '' (Subtype.val ⁻¹' X : Set C) ⊆ X := Set.image_preimage_subset _ _
  calc (Subtype.val ⁻¹' X : Set C).ncard
      = (Subtype.val '' (Subtype.val ⁻¹' X : Set C)).ncard :=
        (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    _ ≤ X.ncard := Set.ncard_le_ncard hsub hX.1
    _ ≤ k := hX.2

private lemma exists_walk_toSimpleGraph_of_walk {V : Type*} {G : SimpleGraph V}
    (C : G.ConnectedComponent) {u v : V} (hu : u ∈ C) (p : G.Walk u v) :
    ∃ hv : v ∈ C, ∃ q : C.toSimpleGraph.Walk ⟨u, hu⟩ ⟨v, hv⟩,
      ∀ x ∈ q.support, (x : V) ∈ p.support := by
  induction p with
  | nil =>
    exact ⟨hu, .nil, fun x hx ↦ by simp_all⟩
  | @cons u u' v hadj prest ih =>
    have hu' : u' ∈ C := by
      have hmk : G.connectedComponentMk u = C := (ConnectedComponent.mem_supp_iff C u).mp hu
      refine (ConnectedComponent.mem_supp_iff C u').mpr ?_
      rw [← hmk]
      exact ConnectedComponent.sound hadj.reachable.symm
    obtain ⟨hv, q, hq⟩ := ih hu'
    refine ⟨hv, .cons ((C.toSimpleGraph_adj hu hu').mpr hadj) q, fun x hx ↦ ?_⟩
    simp only [Walk.support_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (hq x hx)

private lemma mem_support_map_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {u v : V} (p : G.Walk u v) (w : W) :
    w ∈ (p.map f).support ↔ ∃ x ∈ p.support, f x = w := by
  rw [Walk.support_map]
  exact List.mem_map

private lemma walk_map_toSimpleGraph_hom_avoid {V : Type*} {G : SimpleGraph V}
    {C : G.ConnectedComponent} {X : Set V} {r r' : C}
    (hp : ∃ p : C.toSimpleGraph.Walk r r', ∀ x ∈ p.support, x ∉ Subtype.val ⁻¹' X) :
    ∃ q : G.Walk r.val r'.val, ∀ w ∈ q.support, w ∉ X := by
  rcases hp with ⟨p, hp⟩
  refine ⟨p.map C.toSimpleGraph_hom, fun w hw ↦ ?_⟩
  rcases (mem_support_map_iff C.toSimpleGraph_hom p w).mp hw with ⟨x, hx, rfl⟩
  exact hp x hx

private lemma vertexCopWinFrom_connectedComponent {V : Type*} {G : SimpleGraph V}
    (C : G.ConnectedComponent) {k : ℕ} {X : Set V} {r : V} {rem : ℕ}
    (h : G.VertexCopWinFrom k X r rem) (hrX : r ∉ X) (hrC : r ∈ C) :
    C.toSimpleGraph.VertexCopWinFrom k (Subtype.val ⁻¹' X) ⟨r, hrC⟩ rem := by
  classical
  induction h with
  | @drop X X' r rem hsub hX' _ ih =>
    refine .drop (Set.preimage_mono hsub) (preimage_val_finite_and_ncard_le C hX')
      fun r' hr' hp ↦ ?_
    have hr'X' : r'.val ∉ X' := hr'
    exact ih r'.val hr'X' (walk_map_toSimpleGraph_hom_avoid hp) hr'X' r'.property
  | @place X v r rem hfin hcard _ ih =>
    by_cases hvC : v ∈ C
    · have hins : insert (⟨v, hvC⟩ : C) (Subtype.val ⁻¹' X) = Subtype.val ⁻¹' insert v X := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_preimage, Subtype.ext_iff]
      refine .place ⟨v, hvC⟩
        (by rw [hins]; exact (preimage_val_finite_and_ncard_le C ⟨hfin, hcard⟩).1)
        (by rw [hins]; exact (preimage_val_finite_and_ncard_le C ⟨hfin, hcard⟩).2)
        fun r' hr' hp ↦ ?_
      have hr'ins : r'.val ∉ insert v X := by
        intro hmem
        apply hr'
        rw [hins]
        exact hmem
      have hstep := ih r'.val hr'ins (walk_map_toSimpleGraph_hom_avoid hp) hr'ins r'.property
      rwa [← hins] at hstep
    · have hpre_eq : (Subtype.val ⁻¹' insert v X : Set C) = (Subtype.val ⁻¹' X : Set C) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_insert_iff, or_iff_right_iff_imp]
        rintro rfl
        exact absurd x.property hvC
      have hr_not_ins : r ∉ insert v X := fun hmem ↦ hmem.elim (fun hrv ↦ hvC (hrv ▸ hrC)) hrX
      have hstep := ih r hr_not_ins ⟨.nil, by simp [hrX]⟩ hr_not_ins hrC
      rw [hpre_eq] at hstep
      exact hstep.mono_rem (Nat.le_succ rem)

private lemma monVertexCopWinFrom_connectedComponent {V : Type*} {G : SimpleGraph V}
    (C : G.ConnectedComponent) {k : ℕ} {X : Set V} {r : V} {rem : ℕ}
    (h : G.MonVertexCopWinFrom k X r rem) (hrX : r ∉ X) (hrC : r ∈ C) :
    C.toSimpleGraph.MonVertexCopWinFrom k (Subtype.val ⁻¹' X) ⟨r, hrC⟩ rem := by
  classical
  induction h with
  | @drop X X' r rem hsub hX' hmono _ ih =>
    refine .drop (Set.preimage_mono hsub) (preimage_val_finite_and_ncard_le C hX')
      (fun r' hr' hp ↦ ?_) (fun r' hr' hp ↦ ?_)
    · have hr'X' : r'.val ∉ X' := hr'
      obtain ⟨q, hq⟩ := hmono r'.val hr'X' (walk_map_toSimpleGraph_hom_avoid hp)
      obtain ⟨hv, qC, hqC⟩ := exists_walk_toSimpleGraph_of_walk C hrC q
      refine ⟨qC, fun x hx hmem ↦ ?_⟩
      exact hq x.val (hqC x hx) hmem
    · have hr'X' : r'.val ∉ X' := hr'
      exact ih r'.val hr'X' (walk_map_toSimpleGraph_hom_avoid hp) hr'X' r'.property
  | @place X v r rem hfin hcard _ ih =>
    by_cases hvC : v ∈ C
    · have hins : insert (⟨v, hvC⟩ : C) (Subtype.val ⁻¹' X) = Subtype.val ⁻¹' insert v X := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_preimage, Subtype.ext_iff]
      refine .place ⟨v, hvC⟩
        (by rw [hins]; exact (preimage_val_finite_and_ncard_le C ⟨hfin, hcard⟩).1)
        (by rw [hins]; exact (preimage_val_finite_and_ncard_le C ⟨hfin, hcard⟩).2)
        fun r' hr' hp ↦ ?_
      have hr'ins : r'.val ∉ insert v X := by
        intro hmem
        apply hr'
        rw [hins]
        exact hmem
      have hstep := ih r'.val hr'ins (walk_map_toSimpleGraph_hom_avoid hp) hr'ins r'.property
      rwa [← hins] at hstep
    · have hpre_eq : (Subtype.val ⁻¹' insert v X : Set C) = (Subtype.val ⁻¹' X : Set C) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_insert_iff, or_iff_right_iff_imp]
        rintro rfl
        exact absurd x.property hvC
      have hr_not_ins : r ∉ insert v X := fun hmem ↦ hmem.elim (fun hrv ↦ hvC (hrv ▸ hrC)) hrX
      have hstep := ih r hr_not_ins ⟨.nil, by simp [hrX]⟩ hr_not_ins hrC
      rw [hpre_eq] at hstep
      exact hstep.mono_rem (Nat.le_succ rem)

private lemma vertexCopWinFrom_of_connectedComponent {V : Type*} {G : SimpleGraph V}
    {C : G.ConnectedComponent} {k : ℕ} {Y : Set C} {r : C} {rem : ℕ}
    (h : C.toSimpleGraph.VertexCopWinFrom k Y r rem) :
    G.VertexCopWinFrom k (Subtype.val '' Y) r.val rem := by
  induction h with
  | @drop Y Y' r rem hsub hY' _ ih =>
    refine .drop (Set.image_mono hsub)
      ⟨hY'.1.image Subtype.val, (Set.ncard_image_le hY'.1).trans hY'.2⟩
      fun r' hr' ⟨p, hp⟩ ↦ ?_
    obtain ⟨hr'C, q, hq⟩ := exists_walk_toSimpleGraph_of_walk C r.property p
    have hr'Y' : (⟨r', hr'C⟩ : C) ∉ Y' := fun hmem ↦ hr' ⟨⟨r', hr'C⟩, hmem, rfl⟩
    have hq_avoid : ∀ x ∈ q.support, x ∉ Y' := fun x hx hmem ↦ hp x.val (hq x hx) ⟨x, hmem, rfl⟩
    exact ih ⟨r', hr'C⟩ hr'Y' ⟨q, hq_avoid⟩
  | @place Y v r rem hfin hcard _ ih =>
    have hins : insert v.val (Subtype.val '' Y) = Subtype.val '' insert v Y :=
      Set.image_insert_eq.symm
    refine .place v.val (by rw [hins]; exact hfin.image Subtype.val)
      (by rw [hins]; exact (Set.ncard_image_le hfin).trans hcard) fun r' hr' ⟨p, hp⟩ ↦ ?_
    obtain ⟨hr'C, q, hq⟩ := exists_walk_toSimpleGraph_of_walk C r.property p
    have hr'Y : (⟨r', hr'C⟩ : C) ∉ insert v Y := by
      intro hmem
      apply hr'
      rw [hins]
      exact ⟨⟨r', hr'C⟩, hmem, rfl⟩
    have hq_avoid : ∀ x ∈ q.support, x ∉ Y := fun x hx hmem ↦ hp x.val (hq x hx) ⟨x, hmem, rfl⟩
    have hstep := ih ⟨r', hr'C⟩ hr'Y ⟨q, hq_avoid⟩
    rwa [← hins] at hstep

private lemma monVertexCopWinFrom_of_connectedComponent {V : Type*} {G : SimpleGraph V}
    {C : G.ConnectedComponent} {k : ℕ} {Y : Set C} {r : C} {rem : ℕ}
    (h : C.toSimpleGraph.MonVertexCopWinFrom k Y r rem) :
    G.MonVertexCopWinFrom k (Subtype.val '' Y) r.val rem := by
  induction h with
  | @drop Y Y' r rem hsub hY' hmono _ ih =>
    refine .drop (Set.image_mono hsub)
      ⟨hY'.1.image Subtype.val, (Set.ncard_image_le hY'.1).trans hY'.2⟩
      (fun r' hr' ⟨p, hp⟩ ↦ ?_) (fun r' hr' ⟨p, hp⟩ ↦ ?_)
    · obtain ⟨hr'C, q, hq⟩ := exists_walk_toSimpleGraph_of_walk C r.property p
      have hr'Y' : (⟨r', hr'C⟩ : C) ∉ Y' := fun hmem ↦ hr' ⟨⟨r', hr'C⟩, hmem, rfl⟩
      have hq_avoid : ∀ x ∈ q.support, x ∉ Y' :=
        fun x hx hmem ↦ hp x.val (hq x hx) ⟨x, hmem, rfl⟩
      obtain ⟨qC, hqC⟩ := hmono ⟨r', hr'C⟩ hr'Y' ⟨q, hq_avoid⟩
      refine ⟨qC.map C.toSimpleGraph_hom, fun w hw hmem ↦ ?_⟩
      rcases (mem_support_map_iff C.toSimpleGraph_hom qC w).mp hw with ⟨x, hx, rfl⟩
      rcases hmem with ⟨y, hy, hyx⟩
      have hy_eq : y = x := Subtype.val_injective hyx
      exact hqC x hx (hy_eq ▸ hy)
    · obtain ⟨hr'C, q, hq⟩ := exists_walk_toSimpleGraph_of_walk C r.property p
      have hr'Y' : (⟨r', hr'C⟩ : C) ∉ Y' := fun hmem ↦ hr' ⟨⟨r', hr'C⟩, hmem, rfl⟩
      have hq_avoid : ∀ x ∈ q.support, x ∉ Y' :=
        fun x hx hmem ↦ hp x.val (hq x hx) ⟨x, hmem, rfl⟩
      exact ih ⟨r', hr'C⟩ hr'Y' ⟨q, hq_avoid⟩
  | @place Y v r rem hfin hcard _ ih =>
    have hins : insert v.val (Subtype.val '' Y) = Subtype.val '' insert v Y :=
      Set.image_insert_eq.symm
    refine .place v.val (by rw [hins]; exact hfin.image Subtype.val)
      (by rw [hins]; exact (Set.ncard_image_le hfin).trans hcard) fun r' hr' ⟨p, hp⟩ ↦ ?_
    obtain ⟨hr'C, q, hq⟩ := exists_walk_toSimpleGraph_of_walk C r.property p
    have hr'Y : (⟨r', hr'C⟩ : C) ∉ insert v Y := by
      intro hmem
      apply hr'
      rw [hins]
      exact ⟨⟨r', hr'C⟩, hmem, rfl⟩
    have hq_avoid : ∀ x ∈ q.support, x ∉ Y := fun x hx hmem ↦ hp x.val (hq x hx) ⟨x, hmem, rfl⟩
    have hstep := ih ⟨r', hr'C⟩ hr'Y ⟨q, hq_avoid⟩
    rwa [← hins] at hstep

/-- Every connected component of a `(k, q)`-cop-win graph is `(k, q)`-cop-win in the
non-monotone vertex-robber placement game. -/
theorem IsVertexPlacementCopWin.connectedComponent {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (h : G.IsVertexPlacementCopWin k q) (C : G.ConnectedComponent) :
    C.toSimpleGraph.IsVertexPlacementCopWin k q := by
  rw [isVertexPlacementCopWin_iff] at h ⊢
  intro r
  have hstep := vertexCopWinFrom_connectedComponent C (h r.val) (Set.notMem_empty r.val) r.property
  simpa using hstep

/-- A simple graph `G` is `(k, q)`-cop-win in the non-monotone vertex-robber placement game if and
only if every connected component `C.toSimpleGraph` is `(k, q)`-cop-win. -/
theorem isVertexPlacementCopWin_iff_forall_connectedComponent {V : Type*} (G : SimpleGraph V)
    (k q : ℕ) :
    G.IsVertexPlacementCopWin k q ↔
      ∀ C : G.ConnectedComponent, C.toSimpleGraph.IsVertexPlacementCopWin k q := by
  refine ⟨fun h C ↦ h.connectedComponent C, fun h ↦ ?_⟩
  rw [isVertexPlacementCopWin_iff]
  intro r
  let C := G.connectedComponentMk r
  have hrC : r ∈ C := ConnectedComponent.connectedComponentMk_mem
  have hstep := vertexCopWinFrom_of_connectedComponent ((isVertexPlacementCopWin_iff.mp (h C)) ⟨r,
    hrC⟩)
  simpa using hstep

/-- Every connected component of a monotone `(k, q)`-cop-win graph is monotone
`(k, q)`-cop-win. -/
theorem IsMonVertexPlacementCopWin.connectedComponent {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (h : G.IsMonVertexPlacementCopWin k q) (C : G.ConnectedComponent) :
    C.toSimpleGraph.IsMonVertexPlacementCopWin k q := by
  rw [isMonVertexPlacementCopWin_iff] at h ⊢
  intro r
  have hstep := monVertexCopWinFrom_connectedComponent C (h r.val)
      (Set.notMem_empty r.val) r.property
  simpa using hstep

/-- A simple graph `G` is monotone `(k, q)`-cop-win if and only if every connected component
`C.toSimpleGraph` is monotone `(k, q)`-cop-win. -/
theorem isMonVertexPlacementCopWin_iff_forall_connectedComponent {V : Type*} (G : SimpleGraph V)
    (k q : ℕ) :
    G.IsMonVertexPlacementCopWin k q ↔
      ∀ C : G.ConnectedComponent, C.toSimpleGraph.IsMonVertexPlacementCopWin k q := by
  refine ⟨fun h C ↦ h.connectedComponent C, fun h ↦ ?_⟩
  rw [isMonVertexPlacementCopWin_iff]
  intro r
  let C := G.connectedComponentMk r
  have hrC : r ∈ C := ConnectedComponent.connectedComponentMk_mem
  have hstep :=
    monVertexCopWinFrom_of_connectedComponent ((isMonVertexPlacementCopWin_iff.mp (h C)) ⟨r, hrC⟩)
  simpa using hstep

end ConnectedComponentDecomp

/-! ### 2. Oddomorphism Parity Propagation and Monotone Strategy Pullback -/

section OddomorphismPullback

private lemma zmod2_natCast_eq_ite_odd (n : ℕ) :
    (n : ZMod 2) = if Odd n then 1 else 0 := by
  rcases Nat.even_or_odd n with he | ho
  · have hnot : ¬ Odd n := Nat.not_odd_iff_even.mpr he
    rw [ite_eq_right hnot, ZMod.natCast_eq_zero_iff]
    exact even_iff_two_dvd.mp he
  · rw [ite_eq_left ho]
    rcases ho with ⟨m, rfl⟩
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]

private lemma odd_iff_zmod2_natCast_eq_one (n : ℕ) : Odd n ↔ (n : ZMod 2) = 1 := by
  rw [zmod2_natCast_eq_ite_odd]
  split_ifs with h
  · simp [h]
  · simp [h, (by decide : (0 : ZMod 2) ≠ 1)]

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  have hlt := ZMod.val_lt a
  apply ZMod.val_injective
  have hne : a.val ≠ 0 := fun h ↦ ha (ZMod.val_injective 2 (h.trans ZMod.val_zero.symm))
  change a.val = 1
  omega

private lemma set_ncard_cast_zmod2 {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    ({x : α | P x}.ncard : ZMod 2) = ∑ x : α, if P x then (1 : ZMod 2) else 0 := by
  rw [← Finset.sum_filter P (fun _ ↦ (1 : ZMod 2))]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

private lemma odd_inter_preimage_iff_of_adj {V U₀ : Type*} [Finite V]
    {A' : SimpleGraph V} {F₀ : SimpleGraph U₀} {φ : A' →g F₀} {W : Set V}
    (hodd : IsOddomorphism A' F₀ φ W) (S : Set V) {x y : U₀} (hxy : F₀.Adj x y)
    (hxyS : ∀ a ∈ S, φ a = x → ∀ b : V, A'.Adj a b → φ b = y → b ∈ S)
    (hyxS : ∀ b ∈ S, φ b = y → ∀ a : V, A'.Adj b a → φ a = x → a ∈ S) :
    Odd ((S ∩ W) ∩ φ ⁻¹' {x}).ncard ↔ Odd ((S ∩ W) ∩ φ ⁻¹' {y}).ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have half : ∀ (x' y' : U₀) (hx'y' : F₀.Adj x' y')
      (hclosed : ∀ a ∈ S, φ a = x' → ∀ b : V, A'.Adj a b → φ b = y' → b ∈ S),
      (((S ∩ W) ∩ φ ⁻¹' {x'}).ncard : ZMod 2) =
        ∑ a : V, ∑ b : V,
          if a ∈ S ∧ φ a = x' ∧ b ∈ S ∧ φ b = y' ∧ A'.Adj a b then (1 : ZMod 2) else 0 := by
    intro x' y' hx'y' hclosed
    have hset : (S ∩ W) ∩ φ ⁻¹' {x'} = {a : V | a ∈ S ∧ a ∈ W ∧ φ a = x'} := by
      ext a
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        and_assoc]
    rw [hset, set_ncard_cast_zmod2]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∈ S ∧ φ a = x'
    · rcases ha with ⟨haS, hφa⟩
      have hlhs : (if a ∈ S ∧ a ∈ W ∧ φ a = x' then (1 : ZMod 2) else 0) =
          if a ∈ W then (1 : ZMod 2) else 0 := by
        by_cases haW : a ∈ W <;> simp [haS, hφa, haW]
      have hrhs : (∑ b : V, if a ∈ S ∧ φ a = x' ∧ b ∈ S ∧ φ b = y' ∧ A'.Adj a b
            then (1 : ZMod 2) else 0) =
          ({b : V | A'.Adj a b ∧ φ b = y'}.ncard : ZMod 2) := by
        rw [set_ncard_cast_zmod2]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hb : A'.Adj a b ∧ φ b = y'
        · have hbS : b ∈ S := hclosed a haS hφa b hb.1 hb.2
          simp [haS, hφa, hbS, hb.1, hb.2]
        · have hnot : ¬ (a ∈ S ∧ φ a = x' ∧ b ∈ S ∧ φ b = y' ∧ A'.Adj a b) :=
            fun h ↦ hb ⟨h.2.2.2.2, h.2.2.2.1⟩
          simp [hb, hnot]
      rw [hlhs, hrhs, zmod2_natCast_eq_ite_odd]
      have hpar := hodd.fiber_parity a y' (hφa ▸ hx'y')
      by_cases haW : a ∈ W
      · simp [haW, hpar.mp haW]
      · simp [haW, mt hpar.mpr haW]
    · have hlhs : (if a ∈ S ∧ a ∈ W ∧ φ a = x' then (1 : ZMod 2) else 0) = 0 :=
        ite_eq_right (fun h ↦ ha ⟨h.1, h.2.2⟩)
      have hrhs : (∑ b : V, if a ∈ S ∧ φ a = x' ∧ b ∈ S ∧ φ b = y' ∧ A'.Adj a b
            then (1 : ZMod 2) else 0) = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        exact ite_eq_right (fun h ↦ ha ⟨h.1, h.2.1⟩)
      rw [hlhs, hrhs]
  have heq : (((S ∩ W) ∩ φ ⁻¹' {x}).ncard : ZMod 2) = (((S ∩ W) ∩ φ ⁻¹' {y}).ncard : ZMod 2) := by
    rw [half x y hxy hxyS, half y x hxy.symm hyxS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hiff : (a ∈ S ∧ φ a = x ∧ b ∈ S ∧ φ b = y ∧ A'.Adj a b) ↔
        (b ∈ S ∧ φ b = y ∧ a ∈ S ∧ φ a = x ∧ A'.Adj b a) := by
      rw [A'.adj_comm]
      tauto
    simp only [hiff]
  rw [odd_iff_zmod2_natCast_eq_one, odd_iff_zmod2_natCast_eq_one, heq]

private lemma odd_fiber_of_walk {V U₀ : Type*} [Finite V] {A' : SimpleGraph V}
    {F₀ : SimpleGraph U₀} {φ : A' →g F₀} {W : Set V}
    (hodd : IsOddomorphism A' F₀ φ W) {u₀ u : U₀} (p : F₀.Walk u₀ u)
    (hu₀ : Odd (W ∩ φ ⁻¹' {u₀}).ncard) :
    Odd (W ∩ φ ⁻¹' {u}).ncard := by
  induction p with
  | nil => exact hu₀
  | @cons u v w huv pvw ih =>
    apply ih
    have hstep := odd_inter_preimage_iff_of_adj hodd Set.univ huv
      (fun _ _ _ _ _ _ ↦ Set.mem_univ _) (fun _ _ _ _ _ _ ↦ Set.mem_univ _)
    rw [Set.univ_inter] at hstep
    exact hstep.mp hu₀

/-- Along any connected base graph `F₀`, every vertex fiber of `W` under an oddomorphism
`(φ : A' →g F₀, W)` has odd cardinality. -/
theorem IsOddomorphism.odd_fiber {V U₀ : Type*} [Finite V] {A' : SimpleGraph V}
    {F₀ : SimpleGraph U₀} {φ : A' →g F₀} {W : Set V}
    (hodd : IsOddomorphism A' F₀ φ W) (hconn : F₀.Connected) (u : U₀) :
    Odd (W ∩ φ ⁻¹' {u}).ncard := by
  obtain ⟨u₀, hu₀⟩ := hodd.exists_odd_fiber
  obtain ⟨p⟩ := hconn.preconnected u₀ u
  exact odd_fiber_of_walk hodd p hu₀

private def avoidComp {V : Type*} (G : SimpleGraph V) (X : Set V) (r : V) : Set V :=
  {z : V | z ∉ X ∧ ∃ p : G.Walk r z, ∀ w ∈ p.support, w ∉ X}

private lemma avoidComp_eq_of_mono {V : Type*} {G : SimpleGraph V} {X X' : Set V} {r : V}
    (hsub : X' ⊆ X)
    (hmono : ∀ r' : V, r' ∉ X' →
      (∃ p : G.Walk r r', ∀ w ∈ p.support, w ∉ X') →
      ∃ q : G.Walk r r', ∀ w ∈ q.support, w ∉ X) :
    avoidComp G X' r = avoidComp G X r := by
  ext z
  constructor
  · rintro ⟨hzX', p, hp⟩
    obtain ⟨q, hq⟩ := hmono z hzX' ⟨p, hp⟩
    exact ⟨hq z q.end_mem_support, q, hq⟩
  · rintro ⟨hzX, p, hp⟩
    exact ⟨fun hzX' ↦ hzX (hsub hzX'), p, fun w hw hwX' ↦ hp w hw (hsub hwX')⟩

private lemma walk_concat_avoid {V : Type*} {G : SimpleGraph V} {X : Set V} {r a b : V}
    (ha : ∃ p : G.Walk r a, ∀ w ∈ p.support, w ∉ X) (hab : G.Adj a b) (hb : b ∉ X) :
    ∃ q : G.Walk r b, ∀ w ∈ q.support, w ∉ X := by
  rcases ha with ⟨p, hp⟩
  refine ⟨p.concat hab, fun w hw ↦ ?_⟩
  rw [Walk.support_concat, List.mem_append] at hw
  rcases hw with hw | hw
  · exact hp w hw
  · rw [List.mem_singleton.mp hw]
    exact hb

private lemma walk_append_avoid {V : Type*} {G : SimpleGraph V} {X : Set V} {r a b : V}
    (ha : ∃ p : G.Walk r a, ∀ w ∈ p.support, w ∉ X)
    (hb : ∃ q : G.Walk a b, ∀ w ∈ q.support, w ∉ X) :
    ∃ s : G.Walk r b, ∀ w ∈ s.support, w ∉ X := by
  rcases ha with ⟨p, hp⟩
  rcases hb with ⟨q, hq⟩
  refine ⟨p.append q, fun w hw ↦ ?_⟩
  rw [Walk.support_append, List.mem_append] at hw
  rcases hw with hw | hw
  · exact hp w hw
  · exact hq w (List.mem_of_mem_tail hw)

private lemma odd_avoidComp_walk {V U₀ : Type*} [Finite V] {A' : SimpleGraph V}
    {F₀ : SimpleGraph U₀} {φ : A' →g F₀} {W : Set V}
    (hodd : IsOddomorphism A' F₀ φ W) {X_A : Set V} {r_A : V} {r_F r'_F : U₀}
    (p : F₀.Walk r_F r'_F) (hp : ∀ w ∈ p.support, w ∉ φ '' X_A) :
    Odd ((avoidComp A' X_A r_A ∩ W) ∩ φ ⁻¹' {r_F}).ncard ↔
      Odd ((avoidComp A' X_A r_A ∩ W) ∩ φ ⁻¹' {r'_F}).ncard := by
  induction p with
  | nil => rfl
  | @cons u u' v huv puv ih =>
    have hu : u ∉ φ '' X_A := hp u (Walk.start_mem_support _)
    have hu' : u' ∉ φ '' X_A := hp u' (List.mem_cons_of_mem _ puv.start_mem_support)
    have hpuv : ∀ w ∈ puv.support, w ∉ φ '' X_A :=
      fun w hw ↦ hp w (List.mem_cons_of_mem _ hw)
    have hstep := odd_inter_preimage_iff_of_adj hodd (avoidComp A' X_A r_A) huv
      (fun a ha _ b hab hφb ↦ by
        have hb : b ∉ X_A := fun hbX ↦ hu' ⟨b, hbX, hφb⟩
        exact ⟨hb, walk_concat_avoid ha.2 hab hb⟩)
      (fun b hb _ a hba hφa ↦ by
        have ha : a ∉ X_A := fun haX ↦ hu ⟨a, haX, hφa⟩
        exact ⟨ha, walk_concat_avoid hb.2 hba ha⟩)
    exact hstep.trans (ih hpuv)

private lemma walk_avoid_of_induce_walk {V : Type*} {G : SimpleGraph V} {Y : Set V}
    {u v : ↥Yᶜ} (q : (G.induce Yᶜ).Walk u v) :
    ∃ p : G.Walk u.val v.val, ∀ w ∈ p.support, w ∉ Y := by
  refine ⟨q.map (Embedding.induce Yᶜ).toHom, fun w hw ↦ ?_⟩
  rcases (mem_support_map_iff (Embedding.induce Yᶜ).toHom q w).mp hw with ⟨x, _, rfl⟩
  exact x.property

private lemma exists_odd_avoidComp {V U₀ : Type*} [Finite V] {A' : SimpleGraph V}
    {F₀ : SimpleGraph U₀} {φ : A' →g F₀} {W : Set V}
    {S Y : Set V} {r'_F : U₀} (hr'_F : r'_F ∉ φ '' Y)
    (hclosed : ∀ u₀ ∈ S, ∀ u, u ∈ avoidComp A' Y u₀ → u ∈ S)
    (hodd_S : Odd ((S ∩ W) ∩ φ ⁻¹' {r'_F}).ncard) :
    ∃ r'_A ∈ S, r'_A ∉ Y ∧ Odd ((avoidComp A' Y r'_A ∩ W) ∩ φ ⁻¹' {r'_F}).ncard := by
  classical
  let _ : Fintype ↥Yᶜ := Fintype.ofFinite _
  let T := (S ∩ W) ∩ φ ⁻¹' {r'_F}
  let S_sub : Finset ↥Yᶜ := Finset.univ.filter fun u : ↥Yᶜ ↦ u.val ∈ T
  have himage : (Subtype.val '' (S_sub : Set ↥Yᶜ)) = T := by
    ext a
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (Finset.mem_filter.mp hu).2
    · intro ha
      have haY : a ∉ Y := fun haY ↦ hr'_F ⟨a, haY, ha.2⟩
      exact ⟨⟨a, haY⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
  have hcard_eq : S_sub.card = T.ncard := by
    rw [← himage, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  have hsum1 : (∑ C ∈ S_sub.image (A'.induce Yᶜ).connectedComponentMk,
      ((S_sub.filter fun u ↦ (A'.induce Yᶜ).connectedComponentMk u = C).card : ZMod 2)) = 1 := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (fun u (hu : u ∈ S_sub) ↦ Finset.mem_image_of_mem (A'.induce Yᶜ).connectedComponentMk hu)
      (fun _ ↦ (1 : ZMod 2))
    have hsum_eq : (∑ C ∈ S_sub.image (A'.induce Yᶜ).connectedComponentMk,
        ((S_sub.filter fun u ↦ (A'.induce Yᶜ).connectedComponentMk u = C).card : ZMod 2)) =
        ∑ C ∈ S_sub.image (A'.induce Yᶜ).connectedComponentMk,
          ∑ u ∈ S_sub with (A'.induce Yᶜ).connectedComponentMk u = C, (1 : ZMod 2) := by
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      simp [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_eq, hfib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact (odd_iff_zmod2_natCast_eq_one _).mp (hcard_eq ▸ hodd_S)
  have hex : ∃ C ∈ S_sub.image (A'.induce Yᶜ).connectedComponentMk,
      ((S_sub.filter fun u ↦ (A'.induce Yᶜ).connectedComponentMk u = C).card : ZMod 2) ≠ 0 := by
    by_contra hnot
    push Not at hnot
    rw [Finset.sum_eq_zero hnot] at hsum1
    exact zero_ne_one hsum1
  rcases hex with ⟨C, hCmem, hCodd⟩
  obtain ⟨u₀, hu₀_mem, rfl⟩ := Finset.mem_image.mp hCmem
  have hu₀T : u₀.val ∈ T := (Finset.mem_filter.mp hu₀_mem).2
  refine ⟨u₀.val, hu₀T.1.1, u₀.property, ?_⟩
  let F_sub := S_sub.filter fun u ↦
    (A'.induce Yᶜ).connectedComponentMk u = (A'.induce Yᶜ).connectedComponentMk u₀
  have hF_image : (Subtype.val '' (F_sub : Set ↥Yᶜ)) =
    (avoidComp A' Y u₀.val ∩ W) ∩ φ ⁻¹' {r'_F} := by
    ext a
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter] at hu
      have huT : u.val ∈ T := (Finset.mem_filter.mp hu.1).2
      have hreach : (A'.induce Yᶜ).Reachable u₀ u := ConnectedComponent.exact hu.2.symm
      obtain ⟨q⟩ := hreach
      exact ⟨⟨walk_avoid_of_induce_walk q |>.elim fun p hp ↦ ⟨u.property, p, hp⟩, huT.1.2⟩, huT.2⟩
    · rintro ⟨⟨⟨haY, p, hp⟩, haW⟩, hφa⟩
      have haS : a ∈ S := hclosed u₀.val hu₀T.1.1 a ⟨haY, p, hp⟩
      have hcomp : (A'.induce Yᶜ).connectedComponentMk ⟨a, haY⟩ =
          (A'.induce Yᶜ).connectedComponentMk u₀ :=
        (ConnectedComponent.sound ⟨p.induce Yᶜ (fun w hw ↦ hp w hw)⟩).symm
      refine ⟨⟨a, haY⟩, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨haS, haW⟩, hφa⟩⟩, hcomp⟩
  have hF_card : ((avoidComp A' Y u₀.val ∩ W) ∩ φ ⁻¹' {r'_F}).ncard = F_sub.card := by
    rw [← hF_image, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  rw [hF_card, odd_iff_zmod2_natCast_eq_one]
  exact zmod2_eq_one_of_ne_zero hCodd

private lemma vertexCopWinFrom_image_of_monVertexCopWinFrom
    {V U₀ : Type*} [Finite V] {A' : SimpleGraph V} {F₀ : SimpleGraph U₀}
    {φ : A' →g F₀} {W : Set V} (hodd : IsOddomorphism A' F₀ φ W)
    {k : ℕ} {X_A : Set V} {r_A : V} {rem : ℕ}
    (hwin : A'.MonVertexCopWinFrom k X_A r_A rem)
    (hr_A : r_A ∉ X_A)
    {r_F : U₀} (hr_F : r_F ∉ φ '' X_A)
    (hpar : Odd ((avoidComp A' X_A r_A ∩ W) ∩ φ ⁻¹' {r_F}).ncard) :
    F₀.VertexCopWinFrom k (φ '' X_A) r_F rem := by
  induction hwin generalizing r_F with
  | @drop X_A X' r_A rem hsub hX' hmono _ ih =>
    have hr_A' : r_A ∉ X' := fun hmem ↦ hr_A (hsub hmem)
    have hcomp_eq : avoidComp A' X' r_A = avoidComp A' X_A r_A := avoidComp_eq_of_mono hsub hmono
    have hpar' : Odd ((avoidComp A' X' r_A ∩ W) ∩ φ ⁻¹' {r_F}).ncard := by
      rwa [hcomp_eq]
    refine .drop (Set.image_mono hsub) ⟨hX'.1.image φ, (Set.ncard_image_le hX'.1).trans hX'.2⟩
      fun r'_F hr'_F ⟨p, hp⟩ ↦ ?_
    have hpar'' : Odd ((avoidComp A' X' r_A ∩ W) ∩ φ ⁻¹' {r'_F}).ncard :=
      (odd_avoidComp_walk hodd p hp).mp hpar'
    exact ih r_A hr_A' ⟨.nil, by simp [hr_A']⟩ hr_A' hr'_F hpar''
  | @place X_A v_A r_A rem hfin hcard _ ih =>
    have hins : insert (φ v_A) (φ '' X_A) = φ '' insert v_A X_A := Set.image_insert_eq.symm
    refine .place (φ v_A) (by rw [hins]; exact hfin.image φ)
      (by rw [hins]; exact (Set.ncard_image_le hfin).trans hcard) fun r'_F hr'_F_ins ⟨p, hp⟩ ↦ ?_
    have hr'_F : r'_F ∉ φ '' insert v_A X_A := by
      rwa [← hins]
    have hpar' : Odd ((avoidComp A' X_A r_A ∩ W) ∩ φ ⁻¹' {r'_F}).ncard :=
      (odd_avoidComp_walk hodd p hp).mp hpar
    have hclosed : ∀ u₀ ∈ avoidComp A' X_A r_A,
        ∀ u ∈ avoidComp A' (insert v_A X_A) u₀, u ∈ avoidComp A' X_A r_A := by
      intro u₀ hu₀ u hu
      refine ⟨fun huX ↦ hu.1 (Set.mem_insert_of_mem v_A huX),
        walk_append_avoid hu₀.2 ⟨hu.2.choose, fun w hw hwX ↦ hu.2.choose_spec w hw
          (Set.mem_insert_of_mem v_A hwX)⟩⟩
    obtain ⟨r'_A, hr'_A_comp, hr'_A_not, hpar_sub⟩ :=
      exists_odd_avoidComp hr'_F hclosed hpar'
    have hstep := ih r'_A hr'_A_not hr'_A_comp.2 hr'_A_not hr'_F hpar_sub
    rwa [← hins] at hstep

/-- If a finite graph `A'` has a monotone `(k, q)`-cop-win strategy and admits an oddomorphism
`(φ : A' →g F₀, W)` onto a connected graph `F₀`, then `F₀` is `(k, q)`-cop-win in the
non-monotone vertex-robber placement game. -/
theorem isVertexPlacementCopWin_of_isMonVertexPlacementCopWin_of_isOddomorphism
    {V U₀ : Type*} [Finite V] {A' : SimpleGraph V} {F₀ : SimpleGraph U₀}
    {φ : A' →g F₀} {W : Set V} (hodd : IsOddomorphism A' F₀ φ W)
    (hconn : F₀.Connected) {k q : ℕ} (hwin : A'.IsMonVertexPlacementCopWin k q) :
    F₀.IsVertexPlacementCopWin k q := by
  rw [isVertexPlacementCopWin_iff]
  rw [isMonVertexPlacementCopWin_iff] at hwin
  intro r_F
  have hfib : Odd ((Set.univ ∩ W) ∩ φ ⁻¹' {r_F}).ncard := by
    rw [Set.univ_inter]
    exact hodd.odd_fiber hconn r_F
  have hr_F : r_F ∉ φ '' (∅ : Set V) := by simp
  obtain ⟨r_A, _, _, hpar⟩ :=
    exists_odd_avoidComp hr_F (fun _ _ _ _ ↦ Set.mem_univ _) hfib
  have hstep := vertexCopWinFrom_image_of_monVertexCopWinFrom hodd (hwin r_A)
    (Set.notMem_empty r_A) hr_F hpar
  simpa using hstep

/-- Dot-notation alias for
`SimpleGraph.isVertexPlacementCopWin_of_isMonVertexPlacementCopWin_of_isOddomorphism`. -/
theorem IsMonVertexPlacementCopWin.isVertexPlacementCopWin_of_isOddomorphism
    {V U₀ : Type*} [Finite V] {A' : SimpleGraph V} {F₀ : SimpleGraph U₀}
    {φ : A' →g F₀} {W : Set V} {k q : ℕ} (hwin : A'.IsMonVertexPlacementCopWin k q)
    (hodd : IsOddomorphism A' F₀ φ W) (hconn : F₀.Connected) :
    F₀.IsVertexPlacementCopWin k q :=
  isVertexPlacementCopWin_of_isMonVertexPlacementCopWin_of_isOddomorphism hodd hconn hwin

end OddomorphismPullback

end SimpleGraph
