module

public import PaperLib.Combinatorics.Digraph.Basic

import PaperLib.Combinatorics.Digraph.Tournament

/-!
# Walk Flashes, Rainbow Walks, Robust Vertices, and Flash Potentials

Foundational walk Ramsey infrastructure for `Digraph V` with arrow-family colorings
`c : TauCeti.Assignment D.AdjHom κ` and directed walks `TauCeti.ArrowWalk D.AdjHom s t`.

## Main declarations

- Bridges: `PaperLib.Digraph.Assignment.ofAdjFun`, `PaperLib.Digraph.Assignment.ofRelFun`,
  `PaperLib.Digraph.Assignment.induce`, `PaperLib.Digraph.Iso.pullbackAssignment`,
  `PaperLib.Digraph.walkMapInduce`,
  `PaperLib.Digraph.walkMapIso`, `PaperLib.Digraph.walkColors`,
  `PaperLib.Digraph.exists_prefix_arrowWalk`,
  `PaperLib.Digraph.exists_suffix_arrowWalk`
- Walk predicates & existence: `PaperLib.Digraph.IsWalkColorFlash`, `PaperLib.Digraph.IsWalkFlash`,
  `PaperLib.Digraph.IsWalkRainbow`, `PaperLib.Digraph.HasColorFlash`, `PaperLib.Digraph.HasFlash`,
  `PaperLib.Digraph.HasRainbowAt`, `PaperLib.Digraph.HasRainbowEndingAt`,
  `PaperLib.Digraph.HasRainbow`,
  `PaperLib.Digraph.HasRainbowAvoidingAt`, `PaperLib.Digraph.HasRainbowAvoidingEndingAt`,
  `PaperLib.Digraph.HasPathFlash`, `PaperLib.Digraph.HasPathRainbow`
- Color sets, robustness & compression: `PaperLib.Digraph.inColorSet`,
  `PaperLib.Digraph.outColorSet`,
  `PaperLib.Digraph.incidentColorSet`, `PaperLib.Digraph.flashColorSet`,
  `PaperLib.Digraph.outColorSet_finite_and_ncard_le_of_hasRainbowEndingAt`,
  `PaperLib.Digraph.inColorSet_finite_and_ncard_le_of_hasRainbowAt`, `PaperLib.Digraph.IsInRobust`,
  `PaperLib.Digraph.IsOutRobust`, `PaperLib.Digraph.IsStronglyRobust`,
  `PaperLib.Digraph.exists_nat_assignment_iff`
- Potentials: `PaperLib.Digraph.longestColorFlashLen`, `PaperLib.Digraph.flashPotential`,
  `PaperLib.Digraph.flashPotential_lt_of_adj`, `PaperLib.Digraph.flashPotential_mem_endpoints_iff`

## References

* António Girão, Freddie Illingworth, Lukas Michel, Michael Savery, Alex Scott, *Flashes and
  rainbows in tournaments*, arXiv:2305.13422 (2023) (source licensed under CC BY 4.0).
-/

public section

open TauCeti _root_.Digraph

namespace PaperLib.Digraph

/-! ### 1. Assignment and Walk Bridges -/

section Bridges
variable {V W κ κ' : Type*}

namespace Assignment

/-- Construct an arrow-family coloring on `D` from a dependent function on `D.Adj`. -/
@[expose] def ofAdjFun {D : Digraph V} (c : ∀ ⦃u v : V⦄, D.Adj u v → κ) :
    TauCeti.Assignment D.AdjHom κ :=
  fun _ _ e ↦ c e.down
lemma ofAdjFun_def {D : Digraph V} (c : ∀ ⦃u v : V⦄, D.Adj u v → κ) :
    ofAdjFun c = fun _ _ e ↦ c e.down := rfl
@[simp, grind =] theorem ofAdjFun_apply {D : Digraph V} (c : ∀ ⦃u v : V⦄, D.Adj u v → κ)
    {u v : V} (e : D.AdjHom u v) : ofAdjFun c e = c e.down := rfl

/-- Construct an arrow-family coloring on `D` from a binary function on vertices. -/
@[expose] def ofRelFun {D : Digraph V} (c : V → V → κ) : TauCeti.Assignment D.AdjHom κ :=
  fun u v _ ↦ c u v
lemma ofRelFun_def {D : Digraph V} (c : V → V → κ) :
    ofRelFun (D := D) c = fun u v _ ↦ c u v := rfl
@[simp, grind =] theorem ofRelFun_apply {D : Digraph V} (c : V → V → κ) {u v : V}
    (e : D.AdjHom u v) : ofRelFun (D := D) c e = c u v := rfl

/-- Restrict an arrow-family coloring `c` on `D` to the induced subdigraph `D.induce S`. -/
@[expose] def induce {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ) (S : Set V) :
    TauCeti.Assignment (D.induce S).AdjHom κ := fun _ _ e ↦ c ⟨induce_adj.mp e.down⟩
lemma induce_def {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ) (S : Set V) :
    induce c S = fun _ _ e ↦ c ⟨induce_adj.mp e.down⟩ := rfl
@[simp, grind =] theorem induce_apply {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    (S : Set V) {u v : S} (e : (D.induce S).AdjHom u v) :
    induce c S e = c ⟨induce_adj.mp e.down⟩ := rfl
theorem induce_map {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ) (φ : κ → κ') (S : Set V) :
    induce (c.map φ) S = (induce c S).map φ := rfl

end Assignment

/-- Pull back an arrow-family coloring along a digraph isomorphism `φ : D.Iso E`. -/
@[expose] def Iso.pullbackAssignment {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : TauCeti.Assignment E.AdjHom κ) : TauCeti.Assignment D.AdjHom κ :=
  fun _ _ e ↦ c ⟨φ.map_rel_iff.mpr e.down⟩
lemma Iso.pullbackAssignment_def {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : TauCeti.Assignment E.AdjHom κ) :
    Iso.pullbackAssignment φ c = fun _ _ e ↦ c ⟨φ.map_rel_iff.mpr e.down⟩ := rfl
@[simp, grind =] theorem Iso.pullbackAssignment_apply {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (c : TauCeti.Assignment E.AdjHom κ) {u v : V} (e : D.AdjHom u v) :
    Iso.pullbackAssignment φ c e = c ⟨φ.map_rel_iff.mpr e.down⟩ := rfl

/-- Lift a directed walk in the induced subdigraph `D.induce S` to a walk in `D`. -/
@[expose] def walkMapInduce {D : Digraph V} {S : Set V} {s : S} :
    ∀ {t : S}, TauCeti.ArrowWalk (D.induce S).AdjHom s t → TauCeti.ArrowWalk D.AdjHom s t
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil (s : V)
  | _, @Quiver.Path.cons _ .(_) _ _ _ w e => (walkMapInduce w).cons ⟨induce_adj.mp e.down⟩
@[simp] theorem walkMapInduce_nil {D : Digraph V} {S : Set V} (s : S) :
    walkMapInduce (TauCeti.ArrowWalk.nil s : TauCeti.ArrowWalk (D.induce S).AdjHom s s) =
      TauCeti.ArrowWalk.nil (s : V) := rfl
@[simp] theorem walkMapInduce_cons {D : Digraph V} {S : Set V} {s t x : S}
    (w : TauCeti.ArrowWalk (D.induce S).AdjHom s t) (e : (D.induce S).AdjHom t x) :
    walkMapInduce (w.cons e) = (walkMapInduce w).cons ⟨induce_adj.mp e.down⟩ := rfl
@[simp] theorem walkMapInduce_comp {D : Digraph V} {S : Set V} {s t x : S}
    (w₁ : TauCeti.ArrowWalk (D.induce S).AdjHom s t)
    (w₂ : TauCeti.ArrowWalk (D.induce S).AdjHom t x) :
    walkMapInduce (w₁.comp w₂) = (walkMapInduce w₁).comp (walkMapInduce w₂) := by
  induction w₂ with | nil => rfl | cons p e ih => exact congrArg (TauCeti.ArrowWalk.cons · _) ih
@[simp] theorem length_walkMapInduce {D : Digraph V} {S : Set V} {s t : S}
    (w : TauCeti.ArrowWalk (D.induce S).AdjHom s t) : (walkMapInduce w).length = w.length := by
  induction w with | nil => rfl | cons p e ih => simp [ih]
@[simp] theorem vertices_walkMapInduce {D : Digraph V} {S : Set V} {s t : S}
    (w : TauCeti.ArrowWalk (D.induce S).AdjHom s t) :
    (walkMapInduce w).vertices = w.vertices.map Subtype.val := by
  induction w with | nil => rfl | cons p e ih => simp [ih]
theorem isPath_walkMapInduce_iff {D : Digraph V} {S : Set V} {s t : S}
    (w : TauCeti.ArrowWalk (D.induce S).AdjHom s t) : (walkMapInduce w).IsPath ↔ w.IsPath := by
  rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.isPath_def, vertices_walkMapInduce,
    List.nodup_map_iff Subtype.val_injective]

/-- Transport a directed walk along a digraph isomorphism `φ : D.Iso E`. -/
@[expose] def walkMapIso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {s : V} :
    ∀ {t : V}, TauCeti.ArrowWalk D.AdjHom s t → TauCeti.ArrowWalk E.AdjHom (φ s) (φ t)
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil (φ s)
  | _, @Quiver.Path.cons _ .(_) _ _ _ w e => (walkMapIso φ w).cons ⟨φ.map_rel_iff.mpr e.down⟩
@[simp] theorem walkMapIso_nil {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (s : V) :
    walkMapIso φ (TauCeti.ArrowWalk.nil s : TauCeti.ArrowWalk D.AdjHom s s) =
      TauCeti.ArrowWalk.nil (φ s) := rfl
@[simp] theorem walkMapIso_cons {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {s t x : V}
    (w : TauCeti.ArrowWalk D.AdjHom s t) (e : D.AdjHom t x) :
    walkMapIso φ (w.cons e) = (walkMapIso φ w).cons ⟨φ.map_rel_iff.mpr e.down⟩ := rfl
@[simp] theorem walkMapIso_comp {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {s t x : V}
    (w₁ : TauCeti.ArrowWalk D.AdjHom s t) (w₂ : TauCeti.ArrowWalk D.AdjHom t x) :
    walkMapIso φ (w₁.comp w₂) = (walkMapIso φ w₁).comp (walkMapIso φ w₂) := by
  induction w₂ with | nil => rfl | cons p e ih => exact congrArg (TauCeti.ArrowWalk.cons · _) ih
@[simp] theorem length_walkMapIso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {s t : V}
    (w : TauCeti.ArrowWalk D.AdjHom s t) : (walkMapIso φ w).length = w.length := by
  induction w with | nil => rfl | cons p e ih => simp [ih]
@[simp] theorem vertices_walkMapIso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {s t : V}
    (w : TauCeti.ArrowWalk D.AdjHom s t) : (walkMapIso φ w).vertices = w.vertices.map φ := by
  induction w with | nil => rfl | cons p e ih => simp [ih]
theorem isPath_walkMapIso_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {s t : V}
    (w : TauCeti.ArrowWalk D.AdjHom s t) : (walkMapIso φ w).IsPath ↔ w.IsPath := by
  rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.isPath_def, vertices_walkMapIso,
    List.nodup_map_iff φ.injective]

/-- The ordered list of arrow colors traversed by a directed walk `w` under `c`. -/
@[expose] def walkColors {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ) {s t : V}
    (w : TauCeti.ArrowWalk D.AdjHom s t) : List κ := w.arrows.map fun a ↦ c a.2.2
lemma walkColors_def {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ) {s t : V}
    (w : TauCeti.ArrowWalk D.AdjHom s t) :
    walkColors c w = w.arrows.map fun a ↦ c a.2.2 := rfl
@[simp, grind =] theorem walkColors_nil {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    (s : V) : walkColors c (TauCeti.ArrowWalk.nil s : TauCeti.ArrowWalk D.AdjHom s s) = [] := by
  simp [walkColors_def]
@[simp, grind =] theorem walkColors_cons {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    {s t x : V} (w : TauCeti.ArrowWalk D.AdjHom s t) (e : D.AdjHom t x) :
    walkColors c (w.cons e) = walkColors c w ++ [c e] := by simp [walkColors_def]
@[simp, grind =] theorem walkColors_comp {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    {s t x : V} (w₁ : TauCeti.ArrowWalk D.AdjHom s t) (w₂ : TauCeti.ArrowWalk D.AdjHom t x) :
    walkColors c (w₁.comp w₂) = walkColors c w₁ ++ walkColors c w₂ := by simp [walkColors_def]
@[simp, grind =] theorem length_walkColors {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    {s t : V} (w : TauCeti.ArrowWalk D.AdjHom s t) : (walkColors c w).length = w.length := by
  simp [walkColors_def]
@[simp, grind =] theorem walkColors_mapInduce {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    {S : Set V} {s t : S} (w : TauCeti.ArrowWalk (D.induce S).AdjHom s t) :
    walkColors c (walkMapInduce w) = walkColors (Assignment.induce c S) w := by
  induction w with | nil => simp | cons _ _ ih => simp [ih]
@[simp, grind =] theorem walkColors_mapIso {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : TauCeti.Assignment E.AdjHom κ) {s t : V} (w : TauCeti.ArrowWalk D.AdjHom s t) :
    walkColors c (walkMapIso φ w) = walkColors (Iso.pullbackAssignment φ c) w := by
  induction w with | nil => simp | cons _ _ ih => simp [ih]
@[simp, grind =] theorem walkColors_assignment_map {D : Digraph V}
    (c : TauCeti.Assignment D.AdjHom κ) (φ : κ → κ') {s t : V}
    (w : TauCeti.ArrowWalk D.AdjHom s t) :
    walkColors (c.map φ) w = (walkColors c w).map φ := by
  induction w with | nil => simp | cons _ _ ih => simp [ih]

theorem walkColors_pullbackAssignment_mapIso_symm {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (c : TauCeti.Assignment E.AdjHom κ) {s t : W}
    (w : TauCeti.ArrowWalk E.AdjHom s t) :
    walkColors (Iso.pullbackAssignment φ c) (walkMapIso φ.symm w) = walkColors c w := by
  induction w with
  | nil => simp
  | @cons x y _ e ih =>
    simp only [walkMapIso_cons, walkColors_cons, ih, Iso.pullbackAssignment_apply]; congr 2
    have hx : φ (φ.symm x) = x := φ.apply_symm_apply x
    have hy : φ (φ.symm y) = y := φ.apply_symm_apply y
    let e' : E.AdjHom (φ (φ.symm x)) (φ (φ.symm y)) :=
      ⟨φ.map_rel_iff.mpr (φ.symm.map_rel_iff.mpr e.down)⟩
    have heq : @Quiver.homOfEq W ⟨E.AdjHom⟩ _ _ x y e' hx hy = e := by
      cases e; exact congrArg PLift.up rfl
    rw [← heq]; exact (TauCeti.Assignment.apply_homOfEq c e' hx hy).symm

private lemma exists_comp_length_eq {D : Digraph V} {s t : V}
    (w : TauCeti.ArrowWalk D.AdjHom s t) {m : ℕ} (hm : m ≤ w.length) :
    ∃ (u : V) (w₁ : TauCeti.ArrowWalk D.AdjHom s u) (w₂ : TauCeti.ArrowWalk D.AdjHom u t),
      w₁.length = m ∧ w₁.comp w₂ = w := by
  induction w with
  | nil => obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
           exact ⟨s, TauCeti.ArrowWalk.nil s, TauCeti.ArrowWalk.nil s, rfl, rfl⟩
  | @cons _ y p e ih =>
    rcases Nat.eq_or_lt_of_le hm with rfl | hm'
    · exact ⟨y, TauCeti.ArrowWalk.cons p e, TauCeti.ArrowWalk.nil y, rfl, rfl⟩
    · obtain ⟨u, w₁, w₂, hlen, hcomp⟩ := ih (Nat.lt_succ_iff.mp hm')
      exact ⟨u, w₁, TauCeti.ArrowWalk.cons w₂ e, hlen, congrArg (TauCeti.ArrowWalk.cons · e) hcomp⟩

/-- Truncate a directed walk of length at least `m` to a prefix walk of length `m`. -/
theorem exists_prefix_arrowWalk {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    {s t : V} (w : TauCeti.ArrowWalk D.AdjHom s t) {m : ℕ} (hm : m ≤ w.length) :
    ∃ (u : V) (w' : TauCeti.ArrowWalk D.AdjHom s u),
      w'.length = m ∧ walkColors c w' = (walkColors c w).take m := by
  obtain ⟨u, w₁, _, hlen, rfl⟩ := exists_comp_length_eq w hm
  exact ⟨u, w₁, hlen, by rw [walkColors_comp, List.take_left' (by simp [hlen])]⟩

/-- Truncate a directed walk of length at least `m` to a suffix walk of length `m`. -/
theorem exists_suffix_arrowWalk {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    {s t : V} (w : TauCeti.ArrowWalk D.AdjHom s t) {m : ℕ} (hm : m ≤ w.length) :
    ∃ (u : V) (w' : TauCeti.ArrowWalk D.AdjHom u t),
      w'.length = m ∧ walkColors c w' = (walkColors c w).drop (w.length - m) := by
  obtain ⟨u, w₁, w₂, hlen, hcomp⟩ := exists_comp_length_eq w (Nat.sub_le w.length m)
  have hlen_comp : (walkColors c (w₁.comp w₂)).length = (walkColors c w).length :=
    congrArg (fun q ↦ (walkColors c q).length) hcomp
  simp only [walkColors_comp, List.length_append, length_walkColors, hlen] at hlen_comp
  refine ⟨u, w₂, by omega, ?_⟩
  conv_rhs => arg 2; rw [← hcomp, walkColors_comp]
  rw [List.drop_left' (by simp [hlen])]

end Bridges

/-! ### 2. Walk Flashes and Rainbow Walks -/

section WalkPredicates
variable {V W κ κ' : Type*}

/-- A walk `w` is an `a`-colored flash under `c` if every arrow it traverses has color `a`. -/
@[expose] def IsWalkColorFlash {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ) (a : κ)
    {s t : V} (w : TauCeti.ArrowWalk D.AdjHom s t) : Prop := ∀ x ∈ walkColors c w, x = a
lemma isWalkColorFlash_def {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ) (a : κ)
    {s t : V} (w : TauCeti.ArrowWalk D.AdjHom s t) :
    IsWalkColorFlash c a w = (∀ x ∈ walkColors c w, x = a) := rfl
@[grind =] theorem isWalkColorFlash_iff {D : Digraph V}
    (c : TauCeti.Assignment D.AdjHom κ) (a : κ) {s t : V} (w : TauCeti.ArrowWalk D.AdjHom s t) :
    IsWalkColorFlash c a w ↔ ∀ x ∈ walkColors c w, x = a := .rfl

theorem isWalkColorFlash_nil {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ) (a : κ)
    (s : V) : IsWalkColorFlash c a (TauCeti.ArrowWalk.nil s : TauCeti.ArrowWalk D.AdjHom s s) :=
  by simp [isWalkColorFlash_iff]
theorem isWalkColorFlash_singleton {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ) (a : κ)
    {s t : V} (e : D.AdjHom s t) :
    IsWalkColorFlash c a ((TauCeti.ArrowWalk.nil s).cons e) ↔ c e = a := by
  simp [isWalkColorFlash_iff]
theorem isWalkColorFlash_cons_iff {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ) (a : κ)
    {s t x : V} (w : TauCeti.ArrowWalk D.AdjHom s t) (e : D.AdjHom t x) :
    IsWalkColorFlash c a (w.cons e) ↔ IsWalkColorFlash c a w ∧ c e = a := by
  simp [isWalkColorFlash_iff, or_imp, forall_and]
theorem isWalkColorFlash_comp_iff {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ) (a : κ)
    {s t x : V} (w₁ : TauCeti.ArrowWalk D.AdjHom s t) (w₂ : TauCeti.ArrowWalk D.AdjHom t x) :
    IsWalkColorFlash c a (w₁.comp w₂) ↔ IsWalkColorFlash c a w₁ ∧ IsWalkColorFlash c a w₂ := by
  simp [isWalkColorFlash_iff, or_imp, forall_and]
theorem isWalkColorFlash_mapInduce_iff {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    (a : κ) {S : Set V} {s t : S} (w : TauCeti.ArrowWalk (D.induce S).AdjHom s t) :
    IsWalkColorFlash c a (walkMapInduce w) ↔ IsWalkColorFlash (Assignment.induce c S) a w := by
  simp [isWalkColorFlash_iff]
theorem isWalkColorFlash_mapIso_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : TauCeti.Assignment E.AdjHom κ) (a : κ) {s t : V} (w : TauCeti.ArrowWalk D.AdjHom s t) :
    IsWalkColorFlash c a (walkMapIso φ w) ↔
      IsWalkColorFlash (Iso.pullbackAssignment φ c) a w := by
  simp [isWalkColorFlash_iff]
theorem IsWalkColorFlash.take {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ} {a : κ}
    {s t u : V} {w : TauCeti.ArrowWalk D.AdjHom s t} {w' : TauCeti.ArrowWalk D.AdjHom s u}
    (hw : IsWalkColorFlash c a w) {m : ℕ}
    (ht : walkColors c w' = (walkColors c w).take m) : IsWalkColorFlash c a w' :=
  fun x hx ↦ hw x (List.mem_of_mem_take (ht ▸ hx))
theorem IsWalkColorFlash.map {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ} {a : κ}
    {s t : V} {w : TauCeti.ArrowWalk D.AdjHom s t} (hw : IsWalkColorFlash c a w) (φ : κ → κ') :
    IsWalkColorFlash (c.map φ) (φ a) w := by
  intro x hx; simp only [walkColors_assignment_map, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx; rw [hw y hy]

/-- A walk `w` is a flash (monochromatic walk) under `c` if all arrow colors along `w` agree. -/
@[expose] def IsWalkFlash {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ) {s t : V}
    (w : TauCeti.ArrowWalk D.AdjHom s t) : Prop := ∀ x ∈ walkColors c w, ∀ y ∈ walkColors c w, x = y
lemma isWalkFlash_def {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ) {s t : V}
    (w : TauCeti.ArrowWalk D.AdjHom s t) :
    IsWalkFlash c w = (∀ x ∈ walkColors c w, ∀ y ∈ walkColors c w, x = y) := rfl
@[grind =] theorem isWalkFlash_iff {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    {s t : V} (w : TauCeti.ArrowWalk D.AdjHom s t) :
    IsWalkFlash c w ↔ ∀ x ∈ walkColors c w, ∀ y ∈ walkColors c w, x = y := .rfl
@[simp] theorem isWalkFlash_nil {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ) (s : V) :
    IsWalkFlash c (TauCeti.ArrowWalk.nil s : TauCeti.ArrowWalk D.AdjHom s s) := by
  simp [isWalkFlash_iff]
@[simp] theorem isWalkFlash_singleton {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    {s t : V} (e : D.AdjHom s t) : IsWalkFlash c ((TauCeti.ArrowWalk.nil s).cons e) := by
  simp [isWalkFlash_iff]
theorem IsWalkFlash.of_isWalkColorFlash {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {a : κ} {s t : V} {w : TauCeti.ArrowWalk D.AdjHom s t}
    (hw : IsWalkColorFlash c a w) : IsWalkFlash c w :=
  fun x hx y hy ↦ (hw x hx).trans (hw y hy).symm

/-- A walk is a flash iff it is an `a`-colored flash for some `a`, provided `0 < w.length` or
`κ` is nonempty (guarding against vacuous empty walks over empty `κ`). -/
theorem isWalkFlash_iff_exists_isWalkColorFlash {D : Digraph V}
    (c : TauCeti.Assignment D.AdjHom κ) {s t : V} (w : TauCeti.ArrowWalk D.AdjHom s t)
    (hw : 0 < w.length ∨ Nonempty κ) :
    IsWalkFlash c w ↔ ∃ a : κ, IsWalkColorFlash c a w := by
  refine ⟨fun h ↦ ?_, fun ⟨a, ha⟩ ↦ IsWalkFlash.of_isWalkColorFlash ha⟩
  rcases hw with hpos | ⟨⟨a⟩⟩
  · have hne : walkColors c w ≠ [] := by rw [← List.length_pos_iff, length_walkColors]; exact hpos
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne; exact ⟨a, fun x hx ↦ h x hx a ha⟩
  · cases hcols : walkColors c w with
    | nil => exact ⟨a, fun x hx ↦ by simp [hcols] at hx⟩
    | cons b _ => exact ⟨b, fun x hx ↦ h x hx b (by simp [hcols])⟩

theorem IsWalkFlash.of_comp_left {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {s t x : V} {w₁ : TauCeti.ArrowWalk D.AdjHom s t} {w₂ : TauCeti.ArrowWalk D.AdjHom t x}
    (hw : IsWalkFlash c (w₁.comp w₂)) : IsWalkFlash c w₁ :=
  fun a ha b hb ↦ hw a (by simp [ha]) b (by simp [hb])
theorem IsWalkFlash.of_comp_right {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {s t x : V} {w₁ : TauCeti.ArrowWalk D.AdjHom s t} {w₂ : TauCeti.ArrowWalk D.AdjHom t x}
    (hw : IsWalkFlash c (w₁.comp w₂)) : IsWalkFlash c w₂ :=
  fun a ha b hb ↦ hw a (by simp [ha]) b (by simp [hb])
theorem IsWalkFlash.of_cons {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {s t x : V} {w : TauCeti.ArrowWalk D.AdjHom s t} {e : D.AdjHom t x}
    (hw : IsWalkFlash c (w.cons e)) : IsWalkFlash c w :=
  fun a ha b hb ↦ hw a (by simp [ha]) b (by simp [hb])
theorem IsWalkFlash.take {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {s t u : V} {w : TauCeti.ArrowWalk D.AdjHom s t} {w' : TauCeti.ArrowWalk D.AdjHom s u}
    (hw : IsWalkFlash c w) {m : ℕ}
    (ht : walkColors c w' = (walkColors c w).take m) : IsWalkFlash c w' :=
  fun x hx y hy ↦ hw x (List.mem_of_mem_take (ht ▸ hx)) y (List.mem_of_mem_take (ht ▸ hy))
theorem isWalkFlash_mapInduce_iff {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    {S : Set V} {s t : S} (w : TauCeti.ArrowWalk (D.induce S).AdjHom s t) :
    IsWalkFlash c (walkMapInduce w) ↔ IsWalkFlash (Assignment.induce c S) w := by
  simp [isWalkFlash_iff]
theorem isWalkFlash_mapIso_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : TauCeti.Assignment E.AdjHom κ) {s t : V} (w : TauCeti.ArrowWalk D.AdjHom s t) :
    IsWalkFlash c (walkMapIso φ w) ↔ IsWalkFlash (Iso.pullbackAssignment φ c) w := by
  simp [isWalkFlash_iff]

/-- A walk `w` is rainbow under `c` if all arrow colors along `w` are pairwise distinct. -/
@[expose] def IsWalkRainbow {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ) {s t : V}
    (w : TauCeti.ArrowWalk D.AdjHom s t) : Prop := (walkColors c w).Nodup
lemma isWalkRainbow_def {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ) {s t : V}
    (w : TauCeti.ArrowWalk D.AdjHom s t) : IsWalkRainbow c w = (walkColors c w).Nodup := rfl
@[simp, grind =] theorem isWalkRainbow_iff {D : Digraph V}
    (c : TauCeti.Assignment D.AdjHom κ) {s t : V} (w : TauCeti.ArrowWalk D.AdjHom s t) :
    IsWalkRainbow c w ↔ (walkColors c w).Nodup := .rfl
theorem isWalkRainbow_nil {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ) (s : V) :
    IsWalkRainbow c (TauCeti.ArrowWalk.nil s : TauCeti.ArrowWalk D.AdjHom s s) := by simp
theorem isWalkRainbow_singleton {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    {s t : V} (e : D.AdjHom s t) : IsWalkRainbow c ((TauCeti.ArrowWalk.nil s).cons e) := by simp
theorem isWalkRainbow_cons_iff {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    {s t x : V} (w : TauCeti.ArrowWalk D.AdjHom s t) (e : D.AdjHom t x) :
    IsWalkRainbow c (w.cons e) ↔ IsWalkRainbow c w ∧ c e ∉ walkColors c w := by
  simp only [isWalkRainbow_iff, walkColors_cons, List.nodup_append, List.nodup_singleton,
    true_and, List.mem_singleton]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hm ↦ h2 _ hm _ rfl rfl⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ hm _ hy heq ↦ h2 (hy ▸ heq ▸ hm)⟩⟩
theorem isWalkRainbow_comp_iff {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    {s t x : V} (w₁ : TauCeti.ArrowWalk D.AdjHom s t) (w₂ : TauCeti.ArrowWalk D.AdjHom t x) :
    IsWalkRainbow c (w₁.comp w₂) ↔
      IsWalkRainbow c w₁ ∧ IsWalkRainbow c w₂ ∧ (walkColors c w₁).Disjoint (walkColors c w₂) :=
  by simp [List.nodup_append, List.disjoint_iff_ne]
theorem isWalkRainbow_nil_cons_comp_iff {D : Digraph V}
    (c : TauCeti.Assignment D.AdjHom κ) {s t x : V} (e : D.AdjHom s t)
    (w : TauCeti.ArrowWalk D.AdjHom t x) :
    IsWalkRainbow c (((TauCeti.ArrowWalk.nil s).cons e).comp w) ↔
      IsWalkRainbow c w ∧ c e ∉ walkColors c w := by rw [isWalkRainbow_comp_iff]; simp
theorem isWalkRainbow_cons_comp_iff {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    {s t u x : V} (w₁ : TauCeti.ArrowWalk D.AdjHom s t) (e : D.AdjHom t u)
    (w₂ : TauCeti.ArrowWalk D.AdjHom u x) :
    IsWalkRainbow c ((w₁.cons e).comp w₂) ↔
      IsWalkRainbow c w₁ ∧ IsWalkRainbow c w₂ ∧ c e ∉ walkColors c w₁ ∧
        c e ∉ walkColors c w₂ ∧ (walkColors c w₁).Disjoint (walkColors c w₂) := by
  rw [isWalkRainbow_comp_iff, isWalkRainbow_cons_iff]
  simp only [walkColors_cons, List.disjoint_append_left, List.singleton_disjoint]; tauto
theorem IsWalkRainbow.of_comp_left {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {s t x : V} {w₁ : TauCeti.ArrowWalk D.AdjHom s t} {w₂ : TauCeti.ArrowWalk D.AdjHom t x}
    (hw : IsWalkRainbow c (w₁.comp w₂)) : IsWalkRainbow c w₁ :=
  ((isWalkRainbow_comp_iff c w₁ w₂).mp hw).1
theorem IsWalkRainbow.of_comp_right {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {s t x : V} {w₁ : TauCeti.ArrowWalk D.AdjHom s t} {w₂ : TauCeti.ArrowWalk D.AdjHom t x}
    (hw : IsWalkRainbow c (w₁.comp w₂)) : IsWalkRainbow c w₂ :=
  ((isWalkRainbow_comp_iff c w₁ w₂).mp hw).2.1
theorem IsWalkRainbow.of_cons {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {s t x : V} {w : TauCeti.ArrowWalk D.AdjHom s t} {e : D.AdjHom t x}
    (hw : IsWalkRainbow c (w.cons e)) : IsWalkRainbow c w :=
  ((isWalkRainbow_cons_iff c w e).mp hw).1
theorem IsWalkRainbow.take {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {s t u : V} {w : TauCeti.ArrowWalk D.AdjHom s t} {w' : TauCeti.ArrowWalk D.AdjHom s u}
    (hw : IsWalkRainbow c w) {m : ℕ}
    (ht : walkColors c w' = (walkColors c w).take m) : IsWalkRainbow c w' := by
  rw [isWalkRainbow_iff, ht]; exact hw.sublist (List.take_sublist m _)
theorem isWalkRainbow_mapInduce_iff {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    {S : Set V} {s t : S} (w : TauCeti.ArrowWalk (D.induce S).AdjHom s t) :
    IsWalkRainbow c (walkMapInduce w) ↔ IsWalkRainbow (Assignment.induce c S) w := by simp
theorem isWalkRainbow_mapIso_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : TauCeti.Assignment E.AdjHom κ) {s t : V} (w : TauCeti.ArrowWalk D.AdjHom s t) :
    IsWalkRainbow c (walkMapIso φ w) ↔ IsWalkRainbow (Iso.pullbackAssignment φ c) w := by simp
theorem isWalkRainbow_assignment_map_iff {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    {φ : κ → κ'} (hφ : Function.Injective φ) {s t : V} (w : TauCeti.ArrowWalk D.AdjHom s t) :
    IsWalkRainbow (c.map φ) w ↔ IsWalkRainbow c w := by simp [List.nodup_map_iff hφ]

end WalkPredicates

section ExistencePredicates
variable {V W κ : Type*}

/-- `D` has an `a`-colored flash of length `l` under `c`. -/
@[expose] def HasColorFlash (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (a : κ)
    (l : ℕ) : Prop :=
  ∃ (s t : V) (w : TauCeti.ArrowWalk D.AdjHom s t), w.length = l ∧ IsWalkColorFlash c a w
lemma hasColorFlash_def (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (a : κ) (l : ℕ) :
    HasColorFlash D c a l = ∃ (s t : V) (w : TauCeti.ArrowWalk D.AdjHom s t),
      w.length = l ∧ IsWalkColorFlash c a w := rfl
@[grind =] theorem hasColorFlash_iff {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {a : κ} {l : ℕ} : HasColorFlash D c a l ↔ ∃ (s t : V) (w : TauCeti.ArrowWalk D.AdjHom s t),
      w.length = l ∧ IsWalkColorFlash c a w := .rfl

/-- `D` has a monochromatic flash walk of length `l` under `c`. -/
@[expose] def HasFlash (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (l : ℕ) : Prop :=
  ∃ (s t : V) (w : TauCeti.ArrowWalk D.AdjHom s t), w.length = l ∧ IsWalkFlash c w
lemma hasFlash_def (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (l : ℕ) :
    HasFlash D c l =
      ∃ (s t : V) (w : TauCeti.ArrowWalk D.AdjHom s t), w.length = l ∧ IsWalkFlash c w := rfl
@[grind =] theorem hasFlash_iff {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ} {l : ℕ} :
    HasFlash D c l ↔
      ∃ (s t : V) (w : TauCeti.ArrowWalk D.AdjHom s t), w.length = l ∧ IsWalkFlash c w := .rfl

/-- `D` has a rainbow walk of length `k` starting at `s` under `c`. -/
@[expose] def HasRainbowAt (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (s : V)
    (k : ℕ) : Prop :=
  ∃ (t : V) (w : TauCeti.ArrowWalk D.AdjHom s t), w.length = k ∧ IsWalkRainbow c w
lemma hasRainbowAt_def (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (s : V) (k : ℕ) :
    HasRainbowAt D c s k =
      ∃ (t : V) (w : TauCeti.ArrowWalk D.AdjHom s t), w.length = k ∧ IsWalkRainbow c w := rfl
@[grind =] theorem hasRainbowAt_iff {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {s : V} {k : ℕ} : HasRainbowAt D c s k ↔
      ∃ (t : V) (w : TauCeti.ArrowWalk D.AdjHom s t), w.length = k ∧ IsWalkRainbow c w := .rfl

/-- `D` has a rainbow walk of length `k` ending at `t` under `c`. -/
@[expose] def HasRainbowEndingAt (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (t : V)
    (k : ℕ) : Prop :=
  ∃ (s : V) (w : TauCeti.ArrowWalk D.AdjHom s t), w.length = k ∧ IsWalkRainbow c w
lemma hasRainbowEndingAt_def (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (t : V) (k : ℕ) :
    HasRainbowEndingAt D c t k =
      ∃ (s : V) (w : TauCeti.ArrowWalk D.AdjHom s t), w.length = k ∧ IsWalkRainbow c w := rfl
@[grind =] theorem hasRainbowEndingAt_iff {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {t : V} {k : ℕ} : HasRainbowEndingAt D c t k ↔
      ∃ (s : V) (w : TauCeti.ArrowWalk D.AdjHom s t), w.length = k ∧ IsWalkRainbow c w := .rfl

/-- `D` has a rainbow walk of length `k` under `c`. -/
@[expose] def HasRainbow (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (k : ℕ) : Prop :=
  ∃ (s t : V) (w : TauCeti.ArrowWalk D.AdjHom s t), w.length = k ∧ IsWalkRainbow c w
lemma hasRainbow_def (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (k : ℕ) :
    HasRainbow D c k =
      ∃ (s t : V) (w : TauCeti.ArrowWalk D.AdjHom s t), w.length = k ∧ IsWalkRainbow c w := rfl
@[grind =] theorem hasRainbow_iff {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ} {k : ℕ} :
    HasRainbow D c k ↔
      ∃ (s t : V) (w : TauCeti.ArrowWalk D.AdjHom s t), w.length = k ∧ IsWalkRainbow c w := .rfl

/-- `D` has a rainbow walk of length `k` starting at `s` avoiding color `a`. -/
@[expose] def HasRainbowAvoidingAt (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (s : V)
    (k : ℕ) (a : κ) : Prop :=
  ∃ (t : V) (w : TauCeti.ArrowWalk D.AdjHom s t),
    w.length = k ∧ IsWalkRainbow c w ∧ a ∉ walkColors c w
lemma hasRainbowAvoidingAt_def (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ)
    (s : V) (k : ℕ) (a : κ) : HasRainbowAvoidingAt D c s k a =
      ∃ (t : V) (w : TauCeti.ArrowWalk D.AdjHom s t),
        w.length = k ∧ IsWalkRainbow c w ∧ a ∉ walkColors c w := rfl
@[grind =] theorem hasRainbowAvoidingAt_iff {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {s : V} {k : ℕ} {a : κ} : HasRainbowAvoidingAt D c s k a ↔
      ∃ (t : V) (w : TauCeti.ArrowWalk D.AdjHom s t),
        w.length = k ∧ IsWalkRainbow c w ∧ a ∉ walkColors c w := .rfl

/-- `D` has a rainbow walk of length `k` ending at `t` avoiding color `a`. -/
@[expose] def HasRainbowAvoidingEndingAt (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (t : V)
    (k : ℕ) (a : κ) : Prop :=
  ∃ (s : V) (w : TauCeti.ArrowWalk D.AdjHom s t),
    w.length = k ∧ IsWalkRainbow c w ∧ a ∉ walkColors c w
lemma hasRainbowAvoidingEndingAt_def (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ)
    (t : V) (k : ℕ) (a : κ) : HasRainbowAvoidingEndingAt D c t k a =
      ∃ (s : V) (w : TauCeti.ArrowWalk D.AdjHom s t),
        w.length = k ∧ IsWalkRainbow c w ∧ a ∉ walkColors c w := rfl
@[grind =] theorem hasRainbowAvoidingEndingAt_iff {D : Digraph V}
    {c : TauCeti.Assignment D.AdjHom κ} {t : V} {k : ℕ} {a : κ} :
    HasRainbowAvoidingEndingAt D c t k a ↔ ∃ (s : V) (w : TauCeti.ArrowWalk D.AdjHom s t),
      w.length = k ∧ IsWalkRainbow c w ∧ a ∉ walkColors c w := .rfl

/-- `D` has a simple-path monochromatic flash of length `l` under `c`. -/
@[expose] def HasPathFlash (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (l : ℕ) : Prop :=
  ∃ (s t : V) (w : TauCeti.ArrowWalk D.AdjHom s t), w.IsPath ∧ w.length = l ∧ IsWalkFlash c w
lemma hasPathFlash_def (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (l : ℕ) :
    HasPathFlash D c l = ∃ (s t : V) (w : TauCeti.ArrowWalk D.AdjHom s t),
      w.IsPath ∧ w.length = l ∧ IsWalkFlash c w := rfl
@[grind =] theorem hasPathFlash_iff {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ} {l : ℕ} :
    HasPathFlash D c l ↔ ∃ (s t : V) (w : TauCeti.ArrowWalk D.AdjHom s t),
      w.IsPath ∧ w.length = l ∧ IsWalkFlash c w := .rfl

/-- `D` has a simple-path rainbow of length `k` under `c`. -/
@[expose] def HasPathRainbow (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (k : ℕ) : Prop :=
  ∃ (s t : V) (w : TauCeti.ArrowWalk D.AdjHom s t), w.IsPath ∧ w.length = k ∧ IsWalkRainbow c w
lemma hasPathRainbow_def (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (k : ℕ) :
    HasPathRainbow D c k = ∃ (s t : V) (w : TauCeti.ArrowWalk D.AdjHom s t),
      w.IsPath ∧ w.length = k ∧ IsWalkRainbow c w := rfl
@[grind =] theorem hasPathRainbow_iff {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ} {k : ℕ} :
    HasPathRainbow D c k ↔ ∃ (s t : V) (w : TauCeti.ArrowWalk D.AdjHom s t),
      w.IsPath ∧ w.length = k ∧ IsWalkRainbow c w := .rfl

@[simp] theorem hasColorFlash_zero_iff {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    (a : κ) : HasColorFlash D c a 0 ↔ Nonempty V :=
  ⟨fun ⟨s, _⟩ ↦ ⟨s⟩,
    fun ⟨s⟩ ↦ ⟨s, s, TauCeti.ArrowWalk.nil s, rfl, by simp [isWalkColorFlash_iff]⟩⟩
@[simp] theorem hasFlash_zero_iff {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ) :
    HasFlash D c 0 ↔ Nonempty V :=
  ⟨fun ⟨s, _⟩ ↦ ⟨s⟩, fun ⟨s⟩ ↦ ⟨s, s, TauCeti.ArrowWalk.nil s, rfl, by simp⟩⟩
theorem HasFlash.of_hasColorFlash {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {a : κ} {l : ℕ} (h : HasColorFlash D c a l) : HasFlash D c l := by
  obtain ⟨s, t, w, hlen, hw⟩ := h; exact ⟨s, t, w, hlen, IsWalkFlash.of_isWalkColorFlash hw⟩

/-- Existence of an `l`-flash is equivalent to existence of a color-`a` `l`-flash when `0 < l`
or `κ` is nonempty. -/
theorem hasFlash_iff_exists_hasColorFlash {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    {l : ℕ} (hl : 0 < l ∨ Nonempty κ) :
    HasFlash D c l ↔ ∃ a : κ, HasColorFlash D c a l := by
  refine ⟨fun ⟨s, t, w, hlen, hw⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ HasFlash.of_hasColorFlash ha⟩
  obtain ⟨a, ha⟩ := (isWalkFlash_iff_exists_isWalkColorFlash c w (hlen ▸ hl)).mp hw
  exact ⟨a, s, t, w, hlen, ha⟩

@[simp] theorem hasRainbowAt_zero {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ) (s : V) :
    HasRainbowAt D c s 0 := ⟨s, TauCeti.ArrowWalk.nil s, rfl, by simp⟩
@[simp] theorem hasRainbowEndingAt_zero {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    (t : V) : HasRainbowEndingAt D c t 0 := ⟨t, TauCeti.ArrowWalk.nil t, rfl, by simp⟩
@[simp] theorem hasRainbow_zero_iff {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ) :
    HasRainbow D c 0 ↔ Nonempty V :=
  ⟨fun ⟨s, _⟩ ↦ ⟨s⟩, fun ⟨s⟩ ↦ ⟨s, s, TauCeti.ArrowWalk.nil s, rfl, by simp⟩⟩
@[simp] theorem hasRainbowAvoidingAt_zero {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    (s : V) (a : κ) : HasRainbowAvoidingAt D c s 0 a :=
  ⟨s, TauCeti.ArrowWalk.nil s, rfl, by simp, by simp⟩
@[simp] theorem hasRainbowAvoidingEndingAt_zero {D : Digraph V}
    (c : TauCeti.Assignment D.AdjHom κ) (t : V) (a : κ) :
    HasRainbowAvoidingEndingAt D c t 0 a := ⟨t, TauCeti.ArrowWalk.nil t, rfl, by simp, by simp⟩
@[simp] theorem hasPathFlash_zero_iff {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ) :
    HasPathFlash D c 0 ↔ Nonempty V :=
  ⟨fun ⟨s, _⟩ ↦ ⟨s⟩,
    fun ⟨s⟩ ↦ ⟨s, s, TauCeti.ArrowWalk.nil s, TauCeti.ArrowWalk.isPath_nil s, rfl, by simp⟩⟩
@[simp] theorem hasPathRainbow_zero_iff {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ) :
    HasPathRainbow D c 0 ↔ Nonempty V :=
  ⟨fun ⟨s, _⟩ ↦ ⟨s⟩,
    fun ⟨s⟩ ↦ ⟨s, s, TauCeti.ArrowWalk.nil s, TauCeti.ArrowWalk.isPath_nil s, rfl, by simp⟩⟩

theorem HasRainbow.of_hasRainbowAt {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {s : V} {k : ℕ} (h : HasRainbowAt D c s k) : HasRainbow D c k := by
  obtain ⟨t, w, hlen, hw⟩ := h; exact ⟨s, t, w, hlen, hw⟩
theorem HasRainbow.of_hasRainbowEndingAt {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {t : V} {k : ℕ} (h : HasRainbowEndingAt D c t k) : HasRainbow D c k := by
  obtain ⟨s, w, hlen, hw⟩ := h; exact ⟨s, t, w, hlen, hw⟩
theorem hasRainbow_iff_exists_hasRainbowAt {D : Digraph V}
    (c : TauCeti.Assignment D.AdjHom κ) (k : ℕ) :
    HasRainbow D c k ↔ ∃ s : V, HasRainbowAt D c s k :=
  ⟨fun ⟨s, t, w, hlen, hw⟩ ↦ ⟨s, t, w, hlen, hw⟩, fun ⟨_, h⟩ ↦ HasRainbow.of_hasRainbowAt h⟩
theorem hasRainbow_iff_exists_hasRainbowEndingAt {D : Digraph V}
    (c : TauCeti.Assignment D.AdjHom κ) (k : ℕ) :
    HasRainbow D c k ↔ ∃ t : V, HasRainbowEndingAt D c t k :=
  ⟨fun ⟨s, t, w, hlen, hw⟩ ↦ ⟨t, s, w, hlen, hw⟩,
    fun ⟨_, h⟩ ↦ HasRainbow.of_hasRainbowEndingAt h⟩
theorem HasRainbowAt.of_hasRainbowAvoidingAt {D : Digraph V}
    {c : TauCeti.Assignment D.AdjHom κ} {s : V} {k : ℕ} {a : κ}
    (h : HasRainbowAvoidingAt D c s k a) : HasRainbowAt D c s k := by
  obtain ⟨t, w, hlen, hw, _⟩ := h; exact ⟨t, w, hlen, hw⟩
theorem HasRainbowEndingAt.of_hasRainbowAvoidingEndingAt {D : Digraph V}
    {c : TauCeti.Assignment D.AdjHom κ} {t : V} {k : ℕ} {a : κ}
    (h : HasRainbowAvoidingEndingAt D c t k a) : HasRainbowEndingAt D c t k := by
  obtain ⟨s, w, hlen, hw, _⟩ := h; exact ⟨s, w, hlen, hw⟩
theorem HasFlash.of_hasPathFlash {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {l : ℕ} (h : HasPathFlash D c l) : HasFlash D c l := by
  obtain ⟨s, t, w, _, hlen, hw⟩ := h; exact ⟨s, t, w, hlen, hw⟩
theorem HasRainbow.of_hasPathRainbow {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {k : ℕ} (h : HasPathRainbow D c k) : HasRainbow D c k := by
  obtain ⟨s, t, w, _, hlen, hw⟩ := h; exact ⟨s, t, w, hlen, hw⟩

theorem HasColorFlash.of_le {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ} {a : κ}
    {m l : ℕ} (hml : m ≤ l) (h : HasColorFlash D c a l) : HasColorFlash D c a m := by
  obtain ⟨s, t, w, rfl, hw⟩ := h; obtain ⟨u, w', hlen, ht⟩ := exists_prefix_arrowWalk c w hml
  exact ⟨s, u, w', hlen, hw.take ht⟩
theorem HasFlash.of_le {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ} {m l : ℕ}
    (hml : m ≤ l) (h : HasFlash D c l) : HasFlash D c m := by
  obtain ⟨s, t, w, rfl, hw⟩ := h; obtain ⟨u, w', hlen, ht⟩ := exists_prefix_arrowWalk c w hml
  exact ⟨s, u, w', hlen, hw.take ht⟩
theorem HasRainbowAt.of_le {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ} {s : V}
    {m k : ℕ} (hmk : m ≤ k) (h : HasRainbowAt D c s k) : HasRainbowAt D c s m := by
  obtain ⟨t, w, rfl, hw⟩ := h; obtain ⟨u, w', hlen, ht⟩ := exists_prefix_arrowWalk c w hmk
  exact ⟨u, w', hlen, hw.take ht⟩
theorem HasRainbowEndingAt.of_le {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ} {t : V}
    {m k : ℕ} (hmk : m ≤ k) (h : HasRainbowEndingAt D c t k) : HasRainbowEndingAt D c t m := by
  obtain ⟨s, w, rfl, hw⟩ := h; obtain ⟨u, w', hlen, hdrop⟩ := exists_suffix_arrowWalk c w hmk
  exact ⟨u, w', hlen, by rw [isWalkRainbow_iff, hdrop]; exact hw.sublist (List.drop_sublist _ _)⟩
theorem HasRainbow.of_le {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ} {m k : ℕ}
    (hmk : m ≤ k) (h : HasRainbow D c k) : HasRainbow D c m := by
  obtain ⟨s, hs⟩ := (hasRainbow_iff_exists_hasRainbowAt c k).mp h
  exact HasRainbow.of_hasRainbowAt (hs.of_le hmk)
theorem HasRainbowAvoidingAt.of_le {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {s : V} {m k : ℕ} {a : κ} (hmk : m ≤ k) (h : HasRainbowAvoidingAt D c s k a) :
    HasRainbowAvoidingAt D c s m a := by
  obtain ⟨t, w, rfl, hw, ha⟩ := h; obtain ⟨u, w', hlen, ht⟩ := exists_prefix_arrowWalk c w hmk
  exact ⟨u, w', hlen, hw.take ht, fun hm ↦ ha (List.mem_of_mem_take (ht ▸ hm))⟩
theorem HasRainbowAvoidingEndingAt.of_le {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {t : V} {m k : ℕ} {a : κ} (hmk : m ≤ k) (h : HasRainbowAvoidingEndingAt D c t k a) :
    HasRainbowAvoidingEndingAt D c t m a := by
  obtain ⟨s, w, rfl, hw, ha⟩ := h; obtain ⟨u, w', hlen, hdrop⟩ := exists_suffix_arrowWalk c w hmk
  refine ⟨u, w', hlen, by rw [isWalkRainbow_iff, hdrop]; exact hw.sublist (List.drop_sublist _ _),
    fun hm ↦ ha (List.mem_of_mem_drop (hdrop ▸ hm))⟩
theorem HasPathFlash.of_le {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ} {m l : ℕ}
    (hml : m ≤ l) (h : HasPathFlash D c l) : HasPathFlash D c m := by
  obtain ⟨s, t, w, hp, rfl, hw⟩ := h; obtain ⟨u, w₁, _, hlen, rfl⟩ := exists_comp_length_eq w hml
  exact ⟨s, u, w₁, hp.of_comp_left, hlen, hw.of_comp_left⟩
theorem HasPathRainbow.of_le {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ} {m k : ℕ}
    (hmk : m ≤ k) (h : HasPathRainbow D c k) : HasPathRainbow D c m := by
  obtain ⟨s, t, w, hp, rfl, hw⟩ := h; obtain ⟨u, w₁, _, hlen, rfl⟩ := exists_comp_length_eq w hmk
  exact ⟨s, u, w₁, hp.of_comp_left, hlen, hw.of_comp_left⟩

theorem HasColorFlash.of_induce {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {S : Set V} {a : κ} {l : ℕ}
    (h : HasColorFlash (D.induce S) (Assignment.induce c S) a l) : HasColorFlash D c a l := by
  obtain ⟨s, t, w, hlen, hw⟩ := h
  exact ⟨s, t, walkMapInduce w, by simpa using hlen, (isWalkColorFlash_mapInduce_iff c a w).mpr hw⟩
theorem HasFlash.of_induce {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ} {S : Set V}
    {l : ℕ} (h : HasFlash (D.induce S) (Assignment.induce c S) l) : HasFlash D c l := by
  obtain ⟨s, t, w, hlen, hw⟩ := h
  exact ⟨s, t, walkMapInduce w, by simpa using hlen, (isWalkFlash_mapInduce_iff c w).mpr hw⟩
theorem HasRainbowAt.of_induce {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ} {S : Set V}
    {s : S} {k : ℕ} (h : HasRainbowAt (D.induce S) (Assignment.induce c S) s k) :
    HasRainbowAt D c s k := by
  obtain ⟨t, w, hlen, hw⟩ := h
  exact ⟨t, walkMapInduce w, by simpa using hlen, (isWalkRainbow_mapInduce_iff c w).mpr hw⟩
theorem HasRainbowEndingAt.of_induce {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {S : Set V} {t : S} {k : ℕ}
    (h : HasRainbowEndingAt (D.induce S) (Assignment.induce c S) t k) :
    HasRainbowEndingAt D c t k := by
  obtain ⟨s, w, hlen, hw⟩ := h
  exact ⟨s, walkMapInduce w, by simpa using hlen, (isWalkRainbow_mapInduce_iff c w).mpr hw⟩
theorem HasRainbow.of_induce {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ} {S : Set V}
    {k : ℕ} (h : HasRainbow (D.induce S) (Assignment.induce c S) k) : HasRainbow D c k := by
  obtain ⟨s, hs⟩ := (hasRainbow_iff_exists_hasRainbowAt _ k).mp h
  exact HasRainbow.of_hasRainbowAt (HasRainbowAt.of_induce hs)
theorem HasRainbowAvoidingAt.of_induce {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {S : Set V} {s : S} {k : ℕ} {a : κ}
    (h : HasRainbowAvoidingAt (D.induce S) (Assignment.induce c S) s k a) :
    HasRainbowAvoidingAt D c s k a := by
  obtain ⟨t, w, hlen, hw, ha⟩ := h
  exact ⟨t, walkMapInduce w, by simpa using hlen, (isWalkRainbow_mapInduce_iff c w).mpr hw,
    by simpa using ha⟩
theorem HasRainbowAvoidingEndingAt.of_induce {D : Digraph V}
    {c : TauCeti.Assignment D.AdjHom κ} {S : Set V} {t : S} {k : ℕ} {a : κ}
    (h : HasRainbowAvoidingEndingAt (D.induce S) (Assignment.induce c S) t k a) :
    HasRainbowAvoidingEndingAt D c t k a := by
  obtain ⟨s, w, hlen, hw, ha⟩ := h
  exact ⟨s, walkMapInduce w, by simpa using hlen, (isWalkRainbow_mapInduce_iff c w).mpr hw,
    by simpa using ha⟩
theorem HasPathFlash.of_induce {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ} {S : Set V}
    {l : ℕ} (h : HasPathFlash (D.induce S) (Assignment.induce c S) l) : HasPathFlash D c l := by
  obtain ⟨s, t, w, hp, hlen, hw⟩ := h
  exact ⟨s, t, walkMapInduce w, (isPath_walkMapInduce_iff w).mpr hp, by simpa using hlen,
    (isWalkFlash_mapInduce_iff c w).mpr hw⟩
theorem HasPathRainbow.of_induce {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {S : Set V} {k : ℕ} (h : HasPathRainbow (D.induce S) (Assignment.induce c S) k) :
    HasPathRainbow D c k := by
  obtain ⟨s, t, w, hp, hlen, hw⟩ := h
  exact ⟨s, t, walkMapInduce w, (isPath_walkMapInduce_iff w).mpr hp, by simpa using hlen,
    (isWalkRainbow_mapInduce_iff c w).mpr hw⟩

private lemma walkColors_cast {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    {s s' t t' : V} (hs : s = s') (ht : t = t') (w : TauCeti.ArrowWalk D.AdjHom s t) :
    walkColors c (@Quiver.Path.cast V ⟨D.AdjHom⟩ _ _ _ _ hs ht w) = walkColors c w := by
  subst hs ht; rfl
private lemma length_cast {D : Digraph V} {s s' t t' : V} (hs : s = s') (ht : t = t')
    (w : TauCeti.ArrowWalk D.AdjHom s t) :
    TauCeti.ArrowWalk.length (@Quiver.Path.cast V ⟨D.AdjHom⟩ _ _ _ _ hs ht w) = w.length := by
  subst hs ht; rfl

theorem Iso.hasColorFlash_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : TauCeti.Assignment E.AdjHom κ) (a : κ) (l : ℕ) :
    HasColorFlash D (Iso.pullbackAssignment φ c) a l ↔ HasColorFlash E c a l := by
  refine ⟨fun ⟨s, t, w, hlen, hw⟩ ↦ ⟨φ s, φ t, walkMapIso φ w, by simpa using hlen,
    (isWalkColorFlash_mapIso_iff φ c a w).mpr hw⟩, fun ⟨s, t, w, hlen, hw⟩ ↦
    ⟨φ.symm s, φ.symm t, walkMapIso φ.symm w, by simpa using hlen, ?_⟩⟩
  rw [isWalkColorFlash_iff, walkColors_pullbackAssignment_mapIso_symm]; exact hw
theorem Iso.hasFlash_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : TauCeti.Assignment E.AdjHom κ) (l : ℕ) :
    HasFlash D (Iso.pullbackAssignment φ c) l ↔ HasFlash E c l := by
  refine ⟨fun ⟨s, t, w, hlen, hw⟩ ↦ ⟨φ s, φ t, walkMapIso φ w, by simpa using hlen,
    (isWalkFlash_mapIso_iff φ c w).mpr hw⟩, fun ⟨s, t, w, hlen, hw⟩ ↦
    ⟨φ.symm s, φ.symm t, walkMapIso φ.symm w, by simpa using hlen, ?_⟩⟩
  rw [isWalkFlash_iff, walkColors_pullbackAssignment_mapIso_symm]; exact hw
theorem Iso.hasRainbowAt_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : TauCeti.Assignment E.AdjHom κ) (s : V) (k : ℕ) :
    HasRainbowAt D (Iso.pullbackAssignment φ c) s k ↔ HasRainbowAt E c (φ s) k := by
  refine ⟨fun ⟨t, w, hlen, hw⟩ ↦
    ⟨φ t, walkMapIso φ w, by simpa using hlen, (isWalkRainbow_mapIso_iff φ c w).mpr hw⟩,
    fun ⟨t, w, hlen, hw⟩ ↦ ⟨φ.symm t,
      @Quiver.Path.cast V ⟨D.AdjHom⟩ _ _ _ _ (φ.symm_apply_apply s) rfl (walkMapIso φ.symm w),
      by rw [length_cast, length_walkMapIso, hlen], ?_⟩⟩
  rw [isWalkRainbow_iff, walkColors_cast, walkColors_pullbackAssignment_mapIso_symm]; exact hw
theorem Iso.hasRainbowEndingAt_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : TauCeti.Assignment E.AdjHom κ) (t : V) (k : ℕ) :
    HasRainbowEndingAt D (Iso.pullbackAssignment φ c) t k ↔ HasRainbowEndingAt E c (φ t) k := by
  refine ⟨fun ⟨s, w, hlen, hw⟩ ↦
    ⟨φ s, walkMapIso φ w, by simpa using hlen, (isWalkRainbow_mapIso_iff φ c w).mpr hw⟩,
    fun ⟨s, w, hlen, hw⟩ ↦ ⟨φ.symm s,
      @Quiver.Path.cast V ⟨D.AdjHom⟩ _ _ _ _ rfl (φ.symm_apply_apply t) (walkMapIso φ.symm w),
      by rw [length_cast, length_walkMapIso, hlen], ?_⟩⟩
  rw [isWalkRainbow_iff, walkColors_cast, walkColors_pullbackAssignment_mapIso_symm]; exact hw
theorem Iso.hasRainbow_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : TauCeti.Assignment E.AdjHom κ) (k : ℕ) :
    HasRainbow D (Iso.pullbackAssignment φ c) k ↔ HasRainbow E c k := by
  simp only [hasRainbow_iff_exists_hasRainbowAt]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨φ s, (Iso.hasRainbowAt_iff φ c s k).mp hs⟩,
    fun ⟨s, hs⟩ ↦ ⟨φ.symm s, (Iso.hasRainbowAt_iff φ c (φ.symm s) k).mpr
      (by simpa [φ.apply_symm_apply] using hs)⟩⟩
theorem Iso.hasRainbowAvoidingAt_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : TauCeti.Assignment E.AdjHom κ) (s : V) (k : ℕ) (a : κ) :
    HasRainbowAvoidingAt D (Iso.pullbackAssignment φ c) s k a ↔
      HasRainbowAvoidingAt E c (φ s) k a := by
  refine ⟨fun ⟨t, w, hlen, hw, ha⟩ ↦ ⟨φ t, walkMapIso φ w, by simpa using hlen,
    (isWalkRainbow_mapIso_iff φ c w).mpr hw, by simpa using ha⟩, fun ⟨t, w, hlen, hw, ha⟩ ↦
    ⟨φ.symm t, @Quiver.Path.cast V ⟨D.AdjHom⟩ _ _ _ _ (φ.symm_apply_apply s) rfl
      (walkMapIso φ.symm w), by rw [length_cast, length_walkMapIso, hlen], ?_, ?_⟩⟩
  · rw [isWalkRainbow_iff, walkColors_cast, walkColors_pullbackAssignment_mapIso_symm]; exact hw
  · rw [walkColors_cast, walkColors_pullbackAssignment_mapIso_symm]; exact ha
theorem Iso.hasRainbowAvoidingEndingAt_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : TauCeti.Assignment E.AdjHom κ) (t : V) (k : ℕ) (a : κ) :
    HasRainbowAvoidingEndingAt D (Iso.pullbackAssignment φ c) t k a ↔
      HasRainbowAvoidingEndingAt E c (φ t) k a := by
  refine ⟨fun ⟨s, w, hlen, hw, ha⟩ ↦ ⟨φ s, walkMapIso φ w, by simpa using hlen,
    (isWalkRainbow_mapIso_iff φ c w).mpr hw, by simpa using ha⟩, fun ⟨s, w, hlen, hw, ha⟩ ↦
    ⟨φ.symm s, @Quiver.Path.cast V ⟨D.AdjHom⟩ _ _ _ _ rfl (φ.symm_apply_apply t)
      (walkMapIso φ.symm w), by rw [length_cast, length_walkMapIso, hlen], ?_, ?_⟩⟩
  · rw [isWalkRainbow_iff, walkColors_cast, walkColors_pullbackAssignment_mapIso_symm]; exact hw
  · rw [walkColors_cast, walkColors_pullbackAssignment_mapIso_symm]; exact ha
theorem Iso.hasPathFlash_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : TauCeti.Assignment E.AdjHom κ) (l : ℕ) :
    HasPathFlash D (Iso.pullbackAssignment φ c) l ↔ HasPathFlash E c l := by
  refine ⟨fun ⟨s, t, w, hp, hlen, hw⟩ ↦ ⟨φ s, φ t, walkMapIso φ w,
    (isPath_walkMapIso_iff φ w).mpr hp, by simpa using hlen, (isWalkFlash_mapIso_iff φ c w).mpr hw⟩,
    fun ⟨s, t, w, hp, hlen, hw⟩ ↦ ⟨φ.symm s, φ.symm t, walkMapIso φ.symm w,
      (isPath_walkMapIso_iff φ.symm w).mpr hp, by simpa using hlen, ?_⟩⟩
  rw [isWalkFlash_iff, walkColors_pullbackAssignment_mapIso_symm]; exact hw
theorem Iso.hasPathRainbow_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : TauCeti.Assignment E.AdjHom κ) (k : ℕ) :
    HasPathRainbow D (Iso.pullbackAssignment φ c) k ↔ HasPathRainbow E c k := by
  refine ⟨fun ⟨s, t, w, hp, hlen, hw⟩ ↦ ⟨φ s, φ t, walkMapIso φ w,
    (isPath_walkMapIso_iff φ w).mpr hp, by simpa using hlen,
    (isWalkRainbow_mapIso_iff φ c w).mpr hw⟩,
    fun ⟨s, t, w, hp, hlen, hw⟩ ↦ ⟨φ.symm s, φ.symm t, walkMapIso φ.symm w,
      (isPath_walkMapIso_iff φ.symm w).mpr hp, by simpa using hlen, ?_⟩⟩
  rw [isWalkRainbow_iff, walkColors_pullbackAssignment_mapIso_symm]; exact hw

end ExistencePredicates

/-! ### 3. Color Sets, Extension Bounds, Robustness, and `ℕ`-Compression -/

section ColorSetsAndRobustness
variable {V W κ κ' : Type*}

/-- The set of colors appearing on incoming arcs at `v` in `D` under `c`. -/
@[expose] def inColorSet (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (v : V) : Set κ :=
  {a | ∃ u : V, ∃ h : D.Adj u v, c ⟨h⟩ = a}
lemma inColorSet_def (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (v : V) :
    inColorSet D c v = {a | ∃ u : V, ∃ h : D.Adj u v, c ⟨h⟩ = a} := rfl
@[grind =] theorem mem_inColorSet_iff {D : Digraph V}
    {c : TauCeti.Assignment D.AdjHom κ} {v : V} {a : κ} :
    a ∈ inColorSet D c v ↔ ∃ u : V, ∃ h : D.Adj u v, c ⟨h⟩ = a := .rfl
/-- The set of colors appearing on outgoing arcs at `v` in `D` under `c`. -/
@[expose] def outColorSet (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (v : V) : Set κ :=
  {a | ∃ u : V, ∃ h : D.Adj v u, c ⟨h⟩ = a}
lemma outColorSet_def (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (v : V) :
    outColorSet D c v = {a | ∃ u : V, ∃ h : D.Adj v u, c ⟨h⟩ = a} := rfl
@[grind =] theorem mem_outColorSet_iff {D : Digraph V}
    {c : TauCeti.Assignment D.AdjHom κ} {v : V} {a : κ} :
    a ∈ outColorSet D c v ↔ ∃ u : V, ∃ h : D.Adj v u, c ⟨h⟩ = a := .rfl
/-- The set of colors appearing on arcs incident to `v` under `c`. -/
@[expose] def incidentColorSet (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ)
    (v : V) : Set κ :=
  inColorSet D c v ∪ outColorSet D c v
lemma incidentColorSet_def (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (v : V) :
    incidentColorSet D c v = inColorSet D c v ∪ outColorSet D c v := rfl
@[simp, grind =] theorem mem_incidentColorSet_iff {D : Digraph V}
    {c : TauCeti.Assignment D.AdjHom κ} {v : V} {a : κ} :
    a ∈ incidentColorSet D c v ↔ a ∈ inColorSet D c v ∨ a ∈ outColorSet D c v := .rfl
/-- The set of colors `a` admitting an `a`-colored `m`-flash passing through `v`. -/
@[expose] def flashColorSet (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (m : ℕ)
    (v : V) : Set κ :=
  {a | ∃ (s t : V) (w : TauCeti.ArrowWalk D.AdjHom s t),
    w.length = m ∧ IsWalkColorFlash c a w ∧ v ∈ w.vertices}
lemma flashColorSet_def (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (m : ℕ) (v : V) :
    flashColorSet D c m v = {a | ∃ (s t : V) (w : TauCeti.ArrowWalk D.AdjHom s t),
      w.length = m ∧ IsWalkColorFlash c a w ∧ v ∈ w.vertices} := rfl
@[grind =] theorem mem_flashColorSet_iff {D : Digraph V}
    {c : TauCeti.Assignment D.AdjHom κ} {m : ℕ} {v : V} {a : κ} :
    a ∈ flashColorSet D c m v ↔ ∃ (s t : V) (w : TauCeti.ArrowWalk D.AdjHom s t),
      w.length = m ∧ IsWalkColorFlash c a w ∧ v ∈ w.vertices := .rfl
@[simp] theorem flashColorSet_zero (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (v : V) :
    flashColorSet D c 0 v = Set.univ := by
  ext a
  exact ⟨fun _ ↦ trivial,
    fun _ ↦ ⟨v, v, TauCeti.ArrowWalk.nil v, rfl, by simp [isWalkColorFlash_iff], by simp⟩⟩

private lemma exists_mem_arrows_endpoint {D : Digraph V} {s t v : V}
    (w : TauCeti.ArrowWalk D.AdjHom s t) (hlen : 0 < w.length) (hv : v ∈ w.vertices) :
    ∃ (x y : V) (e : D.AdjHom x y), ⟨x, y, e⟩ ∈ w.arrows ∧ (x = v ∨ y = v) := by
  induction w with
  | nil => simp at hlen
  | @cons x y p e ih =>
    change D.AdjHom x y at e
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hv
    rcases hv with hv | hv
    · cases p with
      | nil =>
        have hvs : v = s := by simpa using hv
        exact ⟨s, y, e, by simp, Or.inl hvs.symm⟩
      | cons p' e' =>
        obtain ⟨a, b, eab, hab, hmem⟩ := ih (by simp) hv
        refine ⟨a, b, eab, ?_, hmem⟩
        rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append]
        exact Or.inl hab
    · exact ⟨x, y, e, by simp, Or.inr hv.symm⟩

/-- For `0 < m`, every `m`-flash color at `v` is incident to `v`. -/
theorem flashColorSet_subset_incidentColorSet {D : Digraph V}
    (c : TauCeti.Assignment D.AdjHom κ) {m : ℕ} (hm : 0 < m) (v : V) :
    flashColorSet D c m v ⊆ incidentColorSet D c v := by
  intro a ha
  obtain ⟨s, t, w, rfl, hflash, hv⟩ := ha
  obtain ⟨x, y, e, he, hxy⟩ := exists_mem_arrows_endpoint w hm hv
  have hcol : c e = a := by
    apply hflash; rw [walkColors_def, List.mem_map]; exact ⟨⟨x, y, e⟩, he, rfl⟩
  rcases hxy with rfl | rfl
  · exact Or.inr ⟨y, e.down, by simpa using hcol⟩
  · exact Or.inl ⟨x, e.down, by simpa using hcol⟩

theorem inColorSet_finite [Finite V] (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ)
    (v : V) : (inColorSet D c v).Finite :=
  (Set.finite_range (fun u : {u : V // D.Adj u v} ↦ c ⟨u.property⟩)).subset
    fun _ ⟨u, hu, ha⟩ ↦ ⟨⟨u, hu⟩, ha⟩
theorem outColorSet_finite [Finite V] (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ)
    (v : V) : (outColorSet D c v).Finite :=
  (Set.finite_range (fun u : {u : V // D.Adj v u} ↦ c ⟨u.property⟩)).subset
    fun _ ⟨u, hu, ha⟩ ↦ ⟨⟨u, hu⟩, ha⟩
theorem incidentColorSet_finite [Finite V] (D : Digraph V)
    (c : TauCeti.Assignment D.AdjHom κ) (v : V) : (incidentColorSet D c v).Finite :=
  (inColorSet_finite D c v).union (outColorSet_finite D c v)
theorem flashColorSet_finite [Finite V] (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ)
    {m : ℕ} (hm : 0 < m) (v : V) : (flashColorSet D c m v).Finite :=
  (incidentColorSet_finite D c v).subset (flashColorSet_subset_incidentColorSet c hm v)

theorem inColorSet_induce_subset {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    (S : Set V) (v : S) : inColorSet (D.induce S) (Assignment.induce c S) v ⊆ inColorSet D c v :=
  fun _ ⟨u, hu, ha⟩ ↦ ⟨u, induce_adj.mp hu, ha⟩
theorem outColorSet_induce_subset {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    (S : Set V) (v : S) :
    outColorSet (D.induce S) (Assignment.induce c S) v ⊆ outColorSet D c v :=
  fun _ ⟨u, hu, ha⟩ ↦ ⟨u, induce_adj.mp hu, ha⟩
theorem incidentColorSet_induce_subset {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    (S : Set V) (v : S) :
    incidentColorSet (D.induce S) (Assignment.induce c S) v ⊆ incidentColorSet D c v :=
  Set.union_subset_union (inColorSet_induce_subset c S v) (outColorSet_induce_subset c S v)
theorem flashColorSet_induce_subset {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    (S : Set V) (m : ℕ) (v : S) :
    flashColorSet (D.induce S) (Assignment.induce c S) m v ⊆ flashColorSet D c m v := by
  rintro a ⟨s, t, w, hlen, hflash, hv⟩
  exact ⟨s, t, walkMapInduce w, by simpa using hlen,
    (isWalkColorFlash_mapInduce_iff c a w).mpr hflash, by simp [hv]⟩

theorem Iso.inColorSet_pullbackAssignment {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : TauCeti.Assignment E.AdjHom κ) (v : V) :
    inColorSet D (Iso.pullbackAssignment φ c) v = inColorSet E c (φ v) := by
  ext a; refine ⟨fun ⟨u, hu, ha⟩ ↦ ⟨φ u, φ.map_rel_iff.mpr hu, ha⟩, fun ⟨u, hu, ha⟩ ↦ ?_⟩
  have hu' : D.Adj (φ.symm u) v := φ.map_rel_iff.mp (by simpa [φ.apply_symm_apply] using hu)
  have hx : φ (φ.symm u) = u := φ.apply_symm_apply u
  have heq : (@Quiver.homOfEq W ⟨E.AdjHom⟩ _ _ u (φ v)
      (⟨φ.map_rel_iff.mpr hu'⟩ : E.AdjHom (φ (φ.symm u)) (φ v)) hx rfl : E.AdjHom u (φ v)) =
      ⟨hu⟩ := @Subsingleton.elim (E.AdjHom u (φ v)) inferInstance _ _
  exact ⟨φ.symm u, hu', by rw [Iso.pullbackAssignment_apply, ← ha, ← heq]; exact
    (TauCeti.Assignment.apply_homOfEq c _ hx rfl).symm⟩
theorem Iso.outColorSet_pullbackAssignment {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : TauCeti.Assignment E.AdjHom κ) (v : V) :
    outColorSet D (Iso.pullbackAssignment φ c) v = outColorSet E c (φ v) := by
  ext a; refine ⟨fun ⟨u, hu, ha⟩ ↦ ⟨φ u, φ.map_rel_iff.mpr hu, ha⟩, fun ⟨u, hu, ha⟩ ↦ ?_⟩
  have hu' : D.Adj v (φ.symm u) := φ.map_rel_iff.mp (by simpa [φ.apply_symm_apply] using hu)
  have hy : φ (φ.symm u) = u := φ.apply_symm_apply u
  have heq : (@Quiver.homOfEq W ⟨E.AdjHom⟩ _ _ (φ v) u
      (⟨φ.map_rel_iff.mpr hu'⟩ : E.AdjHom (φ v) (φ (φ.symm u))) rfl hy : E.AdjHom (φ v) u) =
      ⟨hu⟩ := @Subsingleton.elim (E.AdjHom (φ v) u) inferInstance _ _
  exact ⟨φ.symm u, hu', by rw [Iso.pullbackAssignment_apply, ← ha, ← heq]; exact
    (TauCeti.Assignment.apply_homOfEq c _ rfl hy).symm⟩
theorem Iso.incidentColorSet_pullbackAssignment {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : TauCeti.Assignment E.AdjHom κ) (v : V) :
    incidentColorSet D (Iso.pullbackAssignment φ c) v = incidentColorSet E c (φ v) := by
  simp [incidentColorSet_def, Iso.inColorSet_pullbackAssignment φ,
    Iso.outColorSet_pullbackAssignment φ]
theorem Iso.flashColorSet_pullbackAssignment {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : TauCeti.Assignment E.AdjHom κ) (m : ℕ) (v : V) :
    flashColorSet D (Iso.pullbackAssignment φ c) m v = flashColorSet E c m (φ v) := by
  ext a
  refine ⟨fun ⟨s, t, w, hlen, hw, hv⟩ ↦ ⟨φ s, φ t, walkMapIso φ w, by simpa using hlen,
    (isWalkColorFlash_mapIso_iff φ c a w).mpr hw, by simp [hv]⟩,
    fun ⟨s, t, w, hlen, hw, hv⟩ ↦
      ⟨φ.symm s, φ.symm t, walkMapIso φ.symm w, by simpa using hlen, ?_, ?_⟩⟩
  · rw [isWalkColorFlash_iff, walkColors_pullbackAssignment_mapIso_symm]; exact hw
  · simp only [vertices_walkMapIso, List.mem_map]; exact ⟨φ v, hv, φ.symm_apply_apply v⟩

private lemma finite_and_ncard_le_of_subset_list {S : Set κ} {L : List κ}
    (hsub : ∀ a ∈ S, a ∈ L) : S.Finite ∧ S.ncard ≤ L.length := by
  classical
  have hS : S ⊆ (L.toFinset : Set κ) := fun a ha ↦ by simpa using hsub a ha
  refine ⟨L.toFinset.finite_toSet.subset hS, ?_⟩
  calc S.ncard ≤ (L.toFinset : Set κ).ncard := Set.ncard_le_ncard hS L.toFinset.finite_toSet
    _ = L.toFinset.card := Set.ncard_coe_finset _
    _ ≤ L.length := List.toFinset_card_le L

/-- If `D` has no `k`-rainbow (`1 ≤ k`) and a `(k - 1)`-rainbow ends at `v`, then
`outColorSet D c v` is finite of cardinality at most `k - 1`. -/
theorem outColorSet_finite_and_ncard_le_of_hasRainbowEndingAt {D : Digraph V}
    {c : TauCeti.Assignment D.AdjHom κ} {v : V} {k : ℕ} (hno : ¬ HasRainbow D c k)
    (hk : 1 ≤ k) (hr : HasRainbowEndingAt D c v (k - 1)) :
    (outColorSet D c v).Finite ∧ (outColorSet D c v).ncard ≤ k - 1 := by
  obtain ⟨s, w, hlen, hw⟩ := hr
  have hsub : ∀ a ∈ outColorSet D c v, a ∈ walkColors c w := by
    rintro a ⟨u, hu, rfl⟩; by_contra hnot
    exact hno ⟨s, u, w.cons ⟨hu⟩, by simp [hlen]; omega,
      (isWalkRainbow_cons_iff c w ⟨hu⟩).mpr ⟨hw, hnot⟩⟩
  simpa [hlen] using finite_and_ncard_le_of_subset_list hsub

/-- If `D` has no `k`-rainbow (`1 ≤ k`) and a `(k - 1)`-rainbow starts at `v`, then
`inColorSet D c v` is finite of cardinality at most `k - 1`. -/
theorem inColorSet_finite_and_ncard_le_of_hasRainbowAt {D : Digraph V}
    {c : TauCeti.Assignment D.AdjHom κ} {v : V} {k : ℕ} (hno : ¬ HasRainbow D c k)
    (hk : 1 ≤ k) (hr : HasRainbowAt D c v (k - 1)) :
    (inColorSet D c v).Finite ∧ (inColorSet D c v).ncard ≤ k - 1 := by
  obtain ⟨t, w, hlen, hw⟩ := hr
  have hsub : ∀ a ∈ inColorSet D c v, a ∈ walkColors c w := by
    rintro a ⟨u, hu, rfl⟩; by_contra hnot
    refine hno ⟨u, t, ((TauCeti.ArrowWalk.nil u).cons ⟨hu⟩).comp w, ?_,
      (isWalkRainbow_nil_cons_comp_iff c ⟨hu⟩ w).mpr ⟨hw, hnot⟩⟩
    rw [← length_walkColors c, walkColors_comp, walkColors_cons, walkColors_nil,
      List.length_append, length_walkColors, hlen]; simp; omega
  simpa [hlen] using finite_and_ncard_le_of_subset_list hsub

/-- Vertex `v` is `r`-in-robust under `c` if for every color `a : κ` there is an `r`-rainbow
ending at `v` avoiding `a`. -/
@[expose] def IsInRobust (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (r : ℕ)
    (v : V) : Prop :=
  ∀ a : κ, HasRainbowAvoidingEndingAt D c v r a
lemma isInRobust_def (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (r : ℕ) (v : V) :
    IsInRobust D c r v = ∀ a : κ, HasRainbowAvoidingEndingAt D c v r a := rfl
@[grind =] theorem isInRobust_iff {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {r : ℕ} {v : V} : IsInRobust D c r v ↔ ∀ a : κ, HasRainbowAvoidingEndingAt D c v r a := .rfl

/-- Vertex `v` is `r`-out-robust under `c` if for every color `a : κ` there is an `r`-rainbow
starting at `v` avoiding `a`. -/
@[expose] def IsOutRobust (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (r : ℕ)
    (v : V) : Prop :=
  ∀ a : κ, HasRainbowAvoidingAt D c v r a
lemma isOutRobust_def (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (r : ℕ) (v : V) :
    IsOutRobust D c r v = ∀ a : κ, HasRainbowAvoidingAt D c v r a := rfl
@[grind =] theorem isOutRobust_iff {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {r : ℕ} {v : V} : IsOutRobust D c r v ↔ ∀ a : κ, HasRainbowAvoidingAt D c v r a := .rfl

/-- Vertex `v` is strongly `r`-robust under `c` if some finite `(r + 1)`-color set `C` contains
all colors incident to `v` and every `a ∈ C` has `r`-rainbows with exact color set `C \ {a}`
both ending and starting at `v`. -/
@[expose] def IsStronglyRobust (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (r : ℕ)
    (v : V) : Prop :=
  ∃ C : Set κ, C.Finite ∧ C.ncard = r + 1 ∧ incidentColorSet D c v ⊆ C ∧
    ∀ a ∈ C,
      (∃ (s : V) (w : TauCeti.ArrowWalk D.AdjHom s v),
        w.length = r ∧ IsWalkRainbow c w ∧ {x | x ∈ walkColors c w} = C \ {a}) ∧
      (∃ (t : V) (w : TauCeti.ArrowWalk D.AdjHom v t),
        w.length = r ∧ IsWalkRainbow c w ∧ {x | x ∈ walkColors c w} = C \ {a})
lemma isStronglyRobust_def (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (r : ℕ)
    (v : V) :
    IsStronglyRobust D c r v =
      (∃ C : Set κ, C.Finite ∧ C.ncard = r + 1 ∧ incidentColorSet D c v ⊆ C ∧
        ∀ a ∈ C,
          (∃ (s : V) (w : TauCeti.ArrowWalk D.AdjHom s v),
            w.length = r ∧ IsWalkRainbow c w ∧ {x | x ∈ walkColors c w} = C \ {a}) ∧
          (∃ (t : V) (w : TauCeti.ArrowWalk D.AdjHom v t),
            w.length = r ∧ IsWalkRainbow c w ∧ {x | x ∈ walkColors c w} = C \ {a})) := rfl
@[grind =] theorem isStronglyRobust_iff {D : Digraph V}
    {c : TauCeti.Assignment D.AdjHom κ} {r : ℕ} {v : V} :
    IsStronglyRobust D c r v ↔
      ∃ C : Set κ, C.Finite ∧ C.ncard = r + 1 ∧ incidentColorSet D c v ⊆ C ∧
        ∀ a ∈ C,
          (∃ (s : V) (w : TauCeti.ArrowWalk D.AdjHom s v),
            w.length = r ∧ IsWalkRainbow c w ∧ {x | x ∈ walkColors c w} = C \ {a}) ∧
          (∃ (t : V) (w : TauCeti.ArrowWalk D.AdjHom v t),
            w.length = r ∧ IsWalkRainbow c w ∧ {x | x ∈ walkColors c w} = C \ {a}) := .rfl

@[simp] theorem isInRobust_zero (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (v : V) :
    IsInRobust D c 0 v := fun a ↦ hasRainbowAvoidingEndingAt_zero c v a
@[simp] theorem isOutRobust_zero (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (v : V) :
    IsOutRobust D c 0 v := fun a ↦ hasRainbowAvoidingAt_zero c v a
theorem IsInRobust.of_induce {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ} {S : Set V}
    {r : ℕ} {v : S} (h : IsInRobust (D.induce S) (Assignment.induce c S) r v) :
    IsInRobust D c r v := fun a ↦ HasRainbowAvoidingEndingAt.of_induce (h a)
theorem IsOutRobust.of_induce {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ} {S : Set V}
    {r : ℕ} {v : S} (h : IsOutRobust (D.induce S) (Assignment.induce c S) r v) :
    IsOutRobust D c r v := fun a ↦ HasRainbowAvoidingAt.of_induce (h a)

private lemma exists_avoiding_of_stronglyRobust_aux {r : ℕ} {C : Set κ} (hCcard : C.ncard = r + 1)
    {P : κ → (List κ → Prop)} (hw : ∀ a ∈ C, ∃ L, P a L ∧ {x | x ∈ L} = C \ {a}) (b : κ) :
    ∃ a ∈ C, ∃ L, P a L ∧ b ∉ L := by
  classical
  by_cases hb : b ∈ C
  · obtain ⟨L, hP, hcols⟩ := hw b hb
    exact ⟨b, hb, L, hP, fun hmem ↦ (hcols ▸ hmem : b ∈ C \ {b}).2 rfl⟩
  · obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (by omega : C.ncard ≠ 0)
    obtain ⟨L, hP, hcols⟩ := hw a ha
    exact ⟨a, ha, L, hP, fun hmem ↦ hb (hcols ▸ hmem : b ∈ C \ {a}).1⟩

/-- Strong `r`-robustness implies `r`-in-robustness. -/
theorem IsStronglyRobust.isInRobust {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {r : ℕ} {v : V} (h : IsStronglyRobust D c r v) : IsInRobust D c r v := by
  obtain ⟨C, _, hCcard, _, hw⟩ := h; intro b
  obtain ⟨a, _, _, ⟨s, w, hlen, hr, rfl⟩, hnot⟩ :=
    exists_avoiding_of_stronglyRobust_aux hCcard (P := fun _ L ↦ ∃ (s : V)
      (w : TauCeti.ArrowWalk D.AdjHom s v), w.length = r ∧ IsWalkRainbow c w ∧ L = walkColors c w)
      (fun a ha ↦ let ⟨s, w, h1, h2, h3⟩ := (hw a ha).1; ⟨walkColors c w, ⟨s, w, h1, h2, rfl⟩, h3⟩)
      b
  exact ⟨s, w, hlen, hr, hnot⟩

/-- Strong `r`-robustness implies `r`-out-robustness. -/
theorem IsStronglyRobust.isOutRobust {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {r : ℕ} {v : V} (h : IsStronglyRobust D c r v) : IsOutRobust D c r v := by
  obtain ⟨C, _, hCcard, _, hw⟩ := h; intro b
  obtain ⟨a, _, _, ⟨t, w, hlen, hr, rfl⟩, hnot⟩ :=
    exists_avoiding_of_stronglyRobust_aux hCcard (P := fun _ L ↦ ∃ (t : V)
      (w : TauCeti.ArrowWalk D.AdjHom v t), w.length = r ∧ IsWalkRainbow c w ∧ L = walkColors c w)
      (fun a ha ↦ let ⟨t, w, h1, h2, h3⟩ := (hw a ha).2; ⟨walkColors c w, ⟨t, w, h1, h2, rfl⟩, h3⟩)
      b
  exact ⟨t, w, hlen, hr, hnot⟩

/-- For nonempty `κ`, absence of `k`-rainbows rules out `r`-in-robust vertices for `k ≤ r`. -/
theorem not_isInRobust_of_not_hasRainbow [Nonempty κ] {D : Digraph V}
    {c : TauCeti.Assignment D.AdjHom κ} {k r : ℕ} {v : V} (hkr : k ≤ r)
    (hno : ¬ HasRainbow D c k) : ¬ IsInRobust D c r v := by
  intro hrob; obtain ⟨a⟩ := ‹Nonempty κ›
  exact hno ((HasRainbow.of_hasRainbowEndingAt
    (HasRainbowEndingAt.of_hasRainbowAvoidingEndingAt (hrob a))).of_le hkr)

/-- For nonempty `κ`, absence of `k`-rainbows rules out `r`-out-robust vertices for `k ≤ r`. -/
theorem not_isOutRobust_of_not_hasRainbow [Nonempty κ] {D : Digraph V}
    {c : TauCeti.Assignment D.AdjHom κ} {k r : ℕ} {v : V} (hkr : k ≤ r)
    (hno : ¬ HasRainbow D c k) : ¬ IsOutRobust D c r v := by
  intro hrob; obtain ⟨a⟩ := ‹Nonempty κ›
  exact hno ((HasRainbow.of_hasRainbowAt (HasRainbowAt.of_hasRainbowAvoidingAt (hrob a))).of_le hkr)

theorem Iso.isInRobust_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : TauCeti.Assignment E.AdjHom κ) (r : ℕ) (v : V) :
    IsInRobust D (Iso.pullbackAssignment φ c) r v ↔ IsInRobust E c r (φ v) :=
  forall_congr' fun a ↦ Iso.hasRainbowAvoidingEndingAt_iff φ c v r a
theorem Iso.isOutRobust_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : TauCeti.Assignment E.AdjHom κ) (r : ℕ) (v : V) :
    IsOutRobust D (Iso.pullbackAssignment φ c) r v ↔ IsOutRobust E c r (φ v) :=
  forall_congr' fun a ↦ Iso.hasRainbowAvoidingAt_iff φ c v r a

private lemma iso_stronglyRobust_in {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : TauCeti.Assignment E.AdjHom κ) (r : ℕ) (v : V) (C : Set κ) (a : κ) :
    (∃ (s : V) (w : TauCeti.ArrowWalk D.AdjHom s v),
      w.length = r ∧ IsWalkRainbow (Iso.pullbackAssignment φ c) w ∧
        {x | x ∈ walkColors (Iso.pullbackAssignment φ c) w} = C \ {a}) ↔
    (∃ (s : W) (w : TauCeti.ArrowWalk E.AdjHom s (φ v)),
      w.length = r ∧ IsWalkRainbow c w ∧ {x | x ∈ walkColors c w} = C \ {a}) := by
  refine ⟨fun ⟨s, w, hlen, hr, hcols⟩ ↦ ⟨φ s, walkMapIso φ w, by simpa using hlen,
    (isWalkRainbow_mapIso_iff φ c w).mpr hr, by simpa using hcols⟩,
    fun ⟨s, w, hlen, hr, hcols⟩ ↦ ⟨φ.symm s, @Quiver.Path.cast V ⟨D.AdjHom⟩ _ _ _ _ rfl
      (φ.symm_apply_apply v) (walkMapIso φ.symm w),
      by rw [length_cast, length_walkMapIso, hlen], ?_, ?_⟩⟩
  · rw [isWalkRainbow_iff, walkColors_cast, walkColors_pullbackAssignment_mapIso_symm]; exact hr
  · rw [walkColors_cast, walkColors_pullbackAssignment_mapIso_symm]; exact hcols
private lemma iso_stronglyRobust_out {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : TauCeti.Assignment E.AdjHom κ) (r : ℕ) (v : V) (C : Set κ) (a : κ) :
    (∃ (t : V) (w : TauCeti.ArrowWalk D.AdjHom v t),
      w.length = r ∧ IsWalkRainbow (Iso.pullbackAssignment φ c) w ∧
        {x | x ∈ walkColors (Iso.pullbackAssignment φ c) w} = C \ {a}) ↔
    (∃ (t : W) (w : TauCeti.ArrowWalk E.AdjHom (φ v) t),
      w.length = r ∧ IsWalkRainbow c w ∧ {x | x ∈ walkColors c w} = C \ {a}) := by
  refine ⟨fun ⟨t, w, hlen, hr, hcols⟩ ↦ ⟨φ t, walkMapIso φ w, by simpa using hlen,
    (isWalkRainbow_mapIso_iff φ c w).mpr hr, by simpa using hcols⟩,
    fun ⟨t, w, hlen, hr, hcols⟩ ↦ ⟨φ.symm t, @Quiver.Path.cast V ⟨D.AdjHom⟩ _ _ _ _
      (φ.symm_apply_apply v) rfl (walkMapIso φ.symm w),
      by rw [length_cast, length_walkMapIso, hlen], ?_, ?_⟩⟩
  · rw [isWalkRainbow_iff, walkColors_cast, walkColors_pullbackAssignment_mapIso_symm]; exact hr
  · rw [walkColors_cast, walkColors_pullbackAssignment_mapIso_symm]; exact hcols
theorem Iso.isStronglyRobust_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : TauCeti.Assignment E.AdjHom κ) (r : ℕ) (v : V) :
    IsStronglyRobust D (Iso.pullbackAssignment φ c) r v ↔ IsStronglyRobust E c r (φ v) := by
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Iso.incidentColorSet_pullbackAssignment φ]
  exact and_congr_right fun _ ↦ forall₂_congr fun a _ ↦
    and_congr (iso_stronglyRobust_in φ c r v C a) (iso_stronglyRobust_out φ c r v C a)

private lemma nodup_map_congr {α β γ : Type*} (l : List α) (f : α → β) (g : α → γ)
    (hker : ∀ x ∈ l, ∀ y ∈ l, f x = f y ↔ g x = g y) :
    (l.map f).Nodup ↔ (l.map g).Nodup := by
  induction l with | nil => simp | cons x xs ih =>
    have hker' : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b ↔ g a = g b :=
      fun a ha b hb ↦ hker a (by simp [ha]) b (by simp [hb])
    simp only [List.map_cons, List.nodup_cons, ih hker', List.mem_map]
    exact and_congr_left'
      ⟨fun h ⟨y, hy, hyx⟩ ↦ h ⟨y, hy, (hker y (by simp [hy]) x (by simp)).mpr hyx⟩,
       fun h ⟨y, hy, hyx⟩ ↦ h ⟨y, hy, (hker y (by simp [hy]) x (by simp)).mp hyx⟩⟩
private lemma isWalkFlash_iff_of_kernel {D : Digraph V} {c₁ : TauCeti.Assignment D.AdjHom κ}
    {c₂ : TauCeti.Assignment D.AdjHom κ'}
    (hker : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (e₁ : D.AdjHom u₁ v₁) (e₂ : D.AdjHom u₂ v₂),
      c₁ e₁ = c₁ e₂ ↔ c₂ e₁ = c₂ e₂)
    {s t : V} (w : TauCeti.ArrowWalk D.AdjHom s t) : IsWalkFlash c₁ w ↔ IsWalkFlash c₂ w := by
  simp only [isWalkFlash_iff, walkColors_def, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun a _ ↦ forall₂_congr fun b _ ↦ hker a.2.2 b.2.2
private lemma isWalkRainbow_iff_of_kernel {D : Digraph V} {c₁ : TauCeti.Assignment D.AdjHom κ}
    {c₂ : TauCeti.Assignment D.AdjHom κ'}
    (hker : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (e₁ : D.AdjHom u₁ v₁) (e₂ : D.AdjHom u₂ v₂),
      c₁ e₁ = c₁ e₂ ↔ c₂ e₁ = c₂ e₂)
    {s t : V} (w : TauCeti.ArrowWalk D.AdjHom s t) : IsWalkRainbow c₁ w ↔ IsWalkRainbow c₂ w :=
  nodup_map_congr w.arrows (fun a ↦ c₁ a.2.2) (fun a ↦ c₂ a.2.2) fun a _ b _ ↦ hker a.2.2 b.2.2
private lemma ncard_range_eq_of_kernel {α : Type*} (f₁ : α → κ) (f₂ : α → κ')
    (hker : ∀ x y : α, f₁ x = f₁ y ↔ f₂ x = f₂ y) :
    (Set.range f₁).ncard = (Set.range f₂).ncard := by
  classical
  have h1 : ∀ y : Set.range f₁, ∃ x : α, f₁ x = y.val := fun y ↦ y.property
  have h2 : ∀ z : Set.range f₂, ∃ x : α, f₂ x = z.val := fun z ↦ z.property
  let e : Set.range f₁ ≃ Set.range f₂ :=
    { toFun := fun y ↦ ⟨f₂ (h1 y).choose, (h1 y).choose, rfl⟩
      invFun := fun z ↦ ⟨f₁ (h2 z).choose, (h2 z).choose, rfl⟩
      left_inv := fun y ↦ Subtype.ext <|
        ((hker _ _).mpr (h2 ⟨f₂ (h1 y).choose, (h1 y).choose, rfl⟩).choose_spec).trans
          (h1 y).choose_spec
      right_inv := fun z ↦ Subtype.ext <|
        ((hker _ _).mp (h1 ⟨f₁ (h2 z).choose, (h2 z).choose, rfl⟩).choose_spec).trans
          (h2 z).choose_spec }
  rw [Set.ncard_def, Set.ncard_def]; exact Nat.card_congr e
private lemma isInRobust_imp_of_kernel [Nonempty κ] {D : Digraph V}
    {ca : TauCeti.Assignment D.AdjHom κ} {cb : TauCeti.Assignment D.AdjHom κ'}
    (hker : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (e₁ : D.AdjHom u₁ v₁) (e₂ : D.AdjHom u₂ v₂),
      ca e₁ = ca e₂ ↔ cb e₁ = cb e₂)
    {r : ℕ} {v : V} (hrob : IsInRobust D ca r v) : IsInRobust D cb r v := by
  classical
  intro b; by_cases hb : ∃ (x y : V) (e : D.AdjHom x y), cb e = b
  · obtain ⟨x, y, e, rfl⟩ := hb; obtain ⟨s, w, hlen, hr, ha⟩ := hrob (ca e)
    refine ⟨s, w, hlen, (isWalkRainbow_iff_of_kernel hker w).mp hr, fun hmem ↦ ha ?_⟩
    rw [walkColors_def, List.mem_map] at hmem ⊢
    obtain ⟨arr, harr, hcol⟩ := hmem; exact ⟨arr, harr, (hker arr.2.2 e).mpr hcol⟩
  · obtain ⟨a⟩ := ‹Nonempty κ›; obtain ⟨s, w, hlen, hr, _⟩ := hrob a
    refine ⟨s, w, hlen, (isWalkRainbow_iff_of_kernel hker w).mp hr, fun hmem ↦ ?_⟩
    rw [walkColors_def, List.mem_map] at hmem
    obtain ⟨arr, _, hcol⟩ := hmem; exact hb ⟨arr.1, arr.2.1, arr.2.2, hcol⟩
private lemma isOutRobust_imp_of_kernel [Nonempty κ] {D : Digraph V}
    {ca : TauCeti.Assignment D.AdjHom κ} {cb : TauCeti.Assignment D.AdjHom κ'}
    (hker : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (e₁ : D.AdjHom u₁ v₁) (e₂ : D.AdjHom u₂ v₂),
      ca e₁ = ca e₂ ↔ cb e₁ = cb e₂)
    {r : ℕ} {v : V} (hrob : IsOutRobust D ca r v) : IsOutRobust D cb r v := by
  classical
  intro b; by_cases hb : ∃ (x y : V) (e : D.AdjHom x y), cb e = b
  · obtain ⟨x, y, e, rfl⟩ := hb; obtain ⟨t, w, hlen, hr, ha⟩ := hrob (ca e)
    refine ⟨t, w, hlen, (isWalkRainbow_iff_of_kernel hker w).mp hr, fun hmem ↦ ha ?_⟩
    rw [walkColors_def, List.mem_map] at hmem ⊢
    obtain ⟨arr, harr, hcol⟩ := hmem; exact ⟨arr, harr, (hker arr.2.2 e).mpr hcol⟩
  · obtain ⟨a⟩ := ‹Nonempty κ›; obtain ⟨t, w, hlen, hr, _⟩ := hrob a
    refine ⟨t, w, hlen, (isWalkRainbow_iff_of_kernel hker w).mp hr, fun hmem ↦ ?_⟩
    rw [walkColors_def, List.mem_map] at hmem
    obtain ⟨arr, _, hcol⟩ := hmem; exact hb ⟨arr.1, arr.2.1, arr.2.2, hcol⟩
private lemma inColorSet_eq_range (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (v : V) :
    inColorSet D c v = Set.range (fun u : {u : V // D.Adj u v} ↦ c ⟨u.property⟩) := by
  ext a; exact ⟨fun ⟨u, hu, ha⟩ ↦ ⟨⟨u, hu⟩, ha⟩, fun ⟨u, hu⟩ ↦ ⟨u.val, u.property, hu⟩⟩
private lemma outColorSet_eq_range (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (v : V) :
    outColorSet D c v = Set.range (fun u : {u : V // D.Adj v u} ↦ c ⟨u.property⟩) := by
  ext a; exact ⟨fun ⟨u, hu, ha⟩ ↦ ⟨⟨u, hu⟩, ha⟩, fun ⟨u, hu⟩ ↦ ⟨u.val, u.property, hu⟩⟩

/-- On a finite vertex type, any arrow-family coloring `c` into an arbitrary universe `κ` can be
compressed to a coloring `c₀` into `ℕ` with the exact same equality kernel, preserving `HasFlash`,
`HasRainbow`, `HasPathFlash`, `HasPathRainbow`, `inColorSet.ncard`, `outColorSet.ncard`, and (for
nonempty `κ`) `IsInRobust` and `IsOutRobust`. -/
theorem exists_nat_assignment_iff [Finite V] {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ) :
    ∃ c₀ : TauCeti.Assignment D.AdjHom ℕ,
      (∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (e₁ : D.AdjHom u₁ v₁) (e₂ : D.AdjHom u₂ v₂),
        c₀ e₁ = c₀ e₂ ↔ c e₁ = c e₂) ∧
      (∀ l : ℕ, HasFlash D c₀ l ↔ HasFlash D c l) ∧
      (∀ k : ℕ, HasRainbow D c₀ k ↔ HasRainbow D c k) ∧
      (∀ l : ℕ, HasPathFlash D c₀ l ↔ HasPathFlash D c l) ∧
      (∀ k : ℕ, HasPathRainbow D c₀ k ↔ HasPathRainbow D c k) ∧
      (∀ r : ℕ, ∀ v : V, Nonempty κ → (IsInRobust D c₀ r v ↔ IsInRobust D c r v)) ∧
      (∀ r : ℕ, ∀ v : V, Nonempty κ → (IsOutRobust D c₀ r v ↔ IsOutRobust D c r v)) ∧
      (∀ v : V, (inColorSet D c₀ v).ncard = (inColorSet D c v).ncard) ∧
      (∀ v : V, (outColorSet D c₀ v).ncard = (outColorSet D c v).ncard) := by
  classical
  have : Finite (Σ v w : V, D.AdjHom v w) :=
    (Equiv.finite_iff (sigmaAdjHomEquiv D)).mpr inferInstance
  let R : Set κ := Set.range (fun a : Σ v w : V, D.AdjHom v w ↦ c a.2.2)
  have : Finite R := (Set.finite_range _).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin R
  let φ : κ → ℕ := fun x ↦ if hx : x ∈ R then (e ⟨x, hx⟩).val else 0
  let c₀ : TauCeti.Assignment D.AdjHom ℕ := c.map φ
  have hker : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (e₁ : D.AdjHom u₁ v₁) (e₂ : D.AdjHom u₂ v₂),
      c₀ e₁ = c₀ e₂ ↔ c e₁ = c e₂ := fun u₁ v₁ u₂ v₂ e₁ e₂ ↦ by
    have h₁ : c e₁ ∈ R := ⟨⟨u₁, v₁, e₁⟩, rfl⟩; have h₂ : c e₂ ∈ R := ⟨⟨u₂, v₂, e₂⟩, rfl⟩
    refine ⟨fun heq ↦ ?_, fun heq ↦ congrArg φ heq⟩
    simp only [c₀, TauCeti.Assignment.map_apply, φ] at heq; split_ifs at heq
    exact congrArg Subtype.val (e.injective (Fin.ext heq))
  have hsymm : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (e₁ : D.AdjHom u₁ v₁) (e₂ : D.AdjHom u₂ v₂),
      c e₁ = c e₂ ↔ c₀ e₁ = c₀ e₂ := fun _ _ _ _ e₁ e₂ ↦ (hker e₁ e₂).symm
  refine ⟨c₀, hker, fun l ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun w ↦
    and_congr_right fun _ ↦ isWalkFlash_iff_of_kernel hker w,
    fun k ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun w ↦
      and_congr_right fun _ ↦ isWalkRainbow_iff_of_kernel hker w,
    fun l ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun w ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ isWalkFlash_iff_of_kernel hker w,
    fun k ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun w ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ isWalkRainbow_iff_of_kernel hker w,
    fun _ _ _ ↦ ⟨isInRobust_imp_of_kernel hker, isInRobust_imp_of_kernel hsymm⟩,
    fun _ _ _ ↦ ⟨isOutRobust_imp_of_kernel hker, isOutRobust_imp_of_kernel hsymm⟩,
    fun v ↦ by rw [inColorSet_eq_range, inColorSet_eq_range]
               exact ncard_range_eq_of_kernel _ _ fun u₁ u₂ ↦ hker ⟨u₁.property⟩ ⟨u₂.property⟩,
    fun v ↦ by rw [outColorSet_eq_range, outColorSet_eq_range]
               exact ncard_range_eq_of_kernel _ _ fun u₁ u₂ ↦ hker ⟨u₁.property⟩ ⟨u₂.property⟩⟩

end ColorSetsAndRobustness

/-! ### 4. Flash Potentials -/

section FlashPotentials
variable {V κ : Type*}

/-- The supremum of lengths strictly less than `l` of `a`-colored flashes ending at `v`. -/
@[expose] noncomputable def longestColorFlashLen (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ)
    (l : ℕ) (a : κ) (v : V) : ℕ :=
  sSup {m : ℕ | m < l ∧ ∃ (s : V) (w : TauCeti.ArrowWalk D.AdjHom s v),
    w.length = m ∧ IsWalkColorFlash c a w}
lemma longestColorFlashLen_def (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (l : ℕ)
    (a : κ) (v : V) : longestColorFlashLen D c l a v = sSup {m : ℕ | m < l ∧
      ∃ (s : V) (w : TauCeti.ArrowWalk D.AdjHom s v), w.length = m ∧ IsWalkColorFlash c a w} := rfl

/-- The flash potential `l_a(v)` of color `a` at `v` for flash bound `l`: `l - 1` if `a` enters
`v` without leaving `v`, and `longestColorFlashLen D c l a v` otherwise. -/
@[expose] noncomputable def flashPotential (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ)
    (l : ℕ) (a : κ) (v : V) : ℕ :=
  @ite ℕ (a ∈ inColorSet D c v \ outColorSet D c v) (Classical.propDecidable _) (l - 1)
    (longestColorFlashLen D c l a v)
lemma flashPotential_def (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ) (l : ℕ) (a : κ)
    (v : V) : flashPotential D c l a v = @ite ℕ (a ∈ inColorSet D c v \ outColorSet D c v)
      (Classical.propDecidable _) (l - 1) (longestColorFlashLen D c l a v) := rfl

theorem flashPotential_of_mem_sdiff {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    {l : ℕ} {a : κ} {v : V} (ha : a ∈ inColorSet D c v \ outColorSet D c v) :
    flashPotential D c l a v = l - 1 := by simp [flashPotential_def, ha]
theorem flashPotential_of_notMem_sdiff {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    {l : ℕ} {a : κ} {v : V} (ha : a ∉ inColorSet D c v \ outColorSet D c v) :
    flashPotential D c l a v = longestColorFlashLen D c l a v := by simp [flashPotential_def, ha]
private lemma colorFlashLenSet_nonempty (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ)
    {l : ℕ} (hl : 0 < l) (a : κ) (v : V) :
    ({m : ℕ | m < l ∧ ∃ (s : V) (w : TauCeti.ArrowWalk D.AdjHom s v),
      w.length = m ∧ IsWalkColorFlash c a w} : Set ℕ).Nonempty :=
  ⟨0, hl, v, TauCeti.ArrowWalk.nil v, rfl, by simp [isWalkColorFlash_iff]⟩
private lemma colorFlashLenSet_bddAbove (D : Digraph V) (c : TauCeti.Assignment D.AdjHom κ)
    (l : ℕ) (a : κ) (v : V) :
    BddAbove ({m : ℕ | m < l ∧ ∃ (s : V) (w : TauCeti.ArrowWalk D.AdjHom s v),
      w.length = m ∧ IsWalkColorFlash c a w} : Set ℕ) := ⟨l, fun _ hm ↦ hm.1.le⟩

/-- For `0 < l`, `longestColorFlashLen D c l a v < l`. -/
theorem longestColorFlashLen_lt {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    {l : ℕ} (hl : 0 < l) (a : κ) (v : V) : longestColorFlashLen D c l a v < l :=
  (Nat.sSup_mem (colorFlashLenSet_nonempty D c hl a v) (colorFlashLenSet_bddAbove D c l a v)).1

/-- For `0 < l`, `flashPotential D c l a v < l`. -/
theorem flashPotential_lt {D : Digraph V} (c : TauCeti.Assignment D.AdjHom κ)
    {l : ℕ} (hl : 0 < l) (a : κ) (v : V) : flashPotential D c l a v < l := by
  by_cases ha : a ∈ inColorSet D c v \ outColorSet D c v
  · rw [flashPotential_of_mem_sdiff c ha]; omega
  · rw [flashPotential_of_notMem_sdiff c ha]; exact longestColorFlashLen_lt c hl a v

/-- If `a ∉ inColorSet D c v`, then `longestColorFlashLen D c l a v = 0`. -/
theorem longestColorFlashLen_eq_zero_of_notMem_inColorSet {D : Digraph V}
    (c : TauCeti.Assignment D.AdjHom κ) (l : ℕ) {a : κ} {v : V}
    (ha : a ∉ inColorSet D c v) : longestColorFlashLen D c l a v = 0 := by
  apply Nat.eq_zero_of_le_zero; apply csSup_le'; rintro m ⟨_, s, w, rfl, hw⟩
  cases w with | nil => exact le_rfl | @cons x _ _ e =>
    change D.AdjHom x v at e; exact absurd ⟨x, e.down, hw (c e) (by simp)⟩ ha

/-- If `a ∉ inColorSet D c v`, then `flashPotential D c l a v = 0`. -/
theorem flashPotential_eq_zero_of_notMem_inColorSet {D : Digraph V}
    (c : TauCeti.Assignment D.AdjHom κ) (l : ℕ) {a : κ} {v : V}
    (ha : a ∉ inColorSet D c v) : flashPotential D c l a v = 0 := by
  rw [flashPotential_of_notMem_sdiff c (fun h ↦ ha h.1)]
  exact longestColorFlashLen_eq_zero_of_notMem_inColorSet c l ha

/-- In a coloring with no `l`-flash (`2 ≤ l`), the `a`-potential increases strictly across every
`a`-colored arc `(u, v)`. -/
theorem flashPotential_lt_of_adj {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ} {l : ℕ}
    (hl : 2 ≤ l) (hno : ¬ HasFlash D c l) {u v : V} (h : D.Adj u v) {a : κ}
    (ha : c ⟨h⟩ = a) : flashPotential D c l a u < flashPotential D c l a v := by
  have hl0 : 0 < l := Nat.lt_of_lt_of_le Nat.zero_lt_two hl
  rw [flashPotential_of_notMem_sdiff c (fun hm ↦ hm.2 ⟨v, h, ha⟩)]
  obtain ⟨hm_lt, s, w, hlen, hw⟩ :=
    Nat.sSup_mem (colorFlashLenSet_nonempty D c hl0 a u) (colorFlashLenSet_bddAbove D c l a u)
  change longestColorFlashLen D c l a u < l at hm_lt
  have hlen' : (w.cons ⟨h⟩).length = longestColorFlashLen D c l a u + 1 := by
    simp [hlen, longestColorFlashLen_def]
  have hw' : IsWalkColorFlash c a (w.cons ⟨h⟩) := (isWalkColorFlash_cons_iff c a w ⟨h⟩).mpr ⟨hw, ha⟩
  have hne : longestColorFlashLen D c l a u + 1 ≠ l := fun heq ↦
    hno ⟨s, v, w.cons ⟨h⟩, hlen'.trans heq, IsWalkFlash.of_isWalkColorFlash hw'⟩
  by_cases hv : a ∈ inColorSet D c v \ outColorSet D c v
  · rw [flashPotential_of_mem_sdiff c hv]; omega
  · rw [flashPotential_of_notMem_sdiff c hv]
    have hle : longestColorFlashLen D c l a u + 1 ≤ longestColorFlashLen D c l a v :=
      le_csSup (colorFlashLenSet_bddAbove D c l a v) ⟨by omega, s, w.cons ⟨h⟩, hlen', hw'⟩
    omega

/-- For an incident color `a` at `v` in a coloring without `l`-flashes (`2 ≤ l`), the potential
takes an extremal value `{0, l - 1}` iff `a` lies in `symmDiff (inColorSet) (outColorSet)`. -/
theorem flashPotential_mem_endpoints_iff {D : Digraph V} {c : TauCeti.Assignment D.AdjHom κ}
    {l : ℕ} (hl : 2 ≤ l) (hno : ¬ HasFlash D c l) {v : V} {a : κ}
    (ha : a ∈ incidentColorSet D c v) :
    flashPotential D c l a v ∈ ({0, l - 1} : Set ℕ) ↔
      a ∈ symmDiff (inColorSet D c v) (outColorSet D c v) := by
  have hl1 : 1 < l := Nat.lt_of_lt_of_le Nat.one_lt_two hl
  refine ⟨fun hmem ↦ by_contra fun hnot ↦ ?_, ?_⟩
  · have hin : a ∈ inColorSet D c v :=
      ha.elim id fun h ↦ by_contra fun hn ↦ hnot (Or.inr ⟨h, hn⟩)
    have hout : a ∈ outColorSet D c v := by_contra fun hn ↦ hnot (Or.inl ⟨hin, hn⟩)
    rw [flashPotential_of_notMem_sdiff c (fun h ↦ h.2 hout)] at hmem
    obtain ⟨u, hu, rfl⟩ := hin
    have hge1 : 1 ≤ longestColorFlashLen D c l (c ⟨hu⟩) v :=
      le_csSup (colorFlashLenSet_bddAbove D c l (c ⟨hu⟩) v)
        ⟨hl1, u, (TauCeti.ArrowWalk.nil u).cons ⟨hu⟩, rfl, by simp [isWalkColorFlash_iff]⟩
    rcases hmem with h0 | htop
    · omega
    · obtain ⟨_, s, w, hlen, hw⟩ := Nat.sSup_mem
        (colorFlashLenSet_nonempty D c (by omega) (c ⟨hu⟩) v)
        (colorFlashLenSet_bddAbove D c l (c ⟨hu⟩) v)
      obtain ⟨x, hx, hcx⟩ := hout
      exact hno ⟨s, x, w.cons ⟨hx⟩, by simp [hlen.trans htop]; omega,
        IsWalkFlash.of_isWalkColorFlash ((isWalkColorFlash_cons_iff c (c ⟨hu⟩) w ⟨hx⟩).mpr
          ⟨hw, hcx⟩)⟩
  · rintro (⟨hin, hout⟩ | ⟨_, hin⟩)
    · rw [flashPotential_of_mem_sdiff c ⟨hin, hout⟩]; simp
    · rw [flashPotential_eq_zero_of_notMem_inColorSet c l hin]; simp

end FlashPotentials

/-! ### 5. Nontrivial Witnesses -/

section Witnesses

private def finThreeComplete : Digraph (Fin 3) where Adj u v := u ≠ v
private instance instDecidableRelFinThreeCompleteAdj : DecidableRel finThreeComplete.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v))

private lemma cyc_c0_props :
    let c₀ : TauCeti.Assignment cycTournamentFinThree.AdjHom (Fin 2) :=
      Assignment.ofRelFun (fun _ _ ↦ 0)
    HasFlash cycTournamentFinThree c₀ 3 ∧ ¬ HasRainbow cycTournamentFinThree c₀ 2 := by
  let c₀ : TauCeti.Assignment cycTournamentFinThree.AdjHom (Fin 2) :=
    Assignment.ofRelFun (fun _ _ ↦ 0)
  let w₃ : TauCeti.ArrowWalk cycTournamentFinThree.AdjHom (0 : Fin 3) 0 :=
    (((TauCeti.ArrowWalk.nil 0).cons (⟨by decide⟩ : cycTournamentFinThree.AdjHom 0 1)).cons
      (⟨by decide⟩ : cycTournamentFinThree.AdjHom 1 2)).cons
        (⟨by decide⟩ : cycTournamentFinThree.AdjHom 2 0)
  refine ⟨⟨0, 0, w₃, rfl, fun x hx y hy ↦ ?_⟩, fun ⟨_, _, w, hlen, hw⟩ ↦ ?_⟩
  · rw [show x = 0 by simpa [w₃] using hx, show y = 0 by simpa [w₃] using hy]
  have hlen_c : (walkColors c₀ w).length = 2 := by simp [hlen]
  have hall : ∀ x ∈ walkColors c₀ w, x = (0 : Fin 2) := fun x hx ↦ by
    rw [walkColors_def, List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; rfl
  rcases h : walkColors c₀ w with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp [h] at hlen_c
  rw [isWalkRainbow_iff, h] at hw; simp [hall x (by simp [h]), hall y (by simp [h])] at hw

/-- Positive and negative `[Nontrivial]` witnesses for `HasFlash` and `HasRainbow` on
`cycTournamentFinThree`. -/
private theorem exists_fin_three_flash_rainbow_witnesses :
    ∃ (c₀ : TauCeti.Assignment cycTournamentFinThree.AdjHom (Fin 2))
      (c₁ : TauCeti.Assignment cycTournamentFinThree.AdjHom (Fin 3)),
      HasFlash cycTournamentFinThree c₀ 3 ∧ ¬ HasRainbow cycTournamentFinThree c₀ 2 ∧
      HasRainbow cycTournamentFinThree c₁ 3 ∧ ¬ HasFlash cycTournamentFinThree c₁ 2 := by
  let c₀ : TauCeti.Assignment cycTournamentFinThree.AdjHom (Fin 2) :=
    Assignment.ofRelFun (fun _ _ ↦ 0)
  let c₁ : TauCeti.Assignment cycTournamentFinThree.AdjHom (Fin 3) :=
    Assignment.ofRelFun (fun u _ ↦ u)
  let w₃ : TauCeti.ArrowWalk cycTournamentFinThree.AdjHom (0 : Fin 3) 0 :=
    (((TauCeti.ArrowWalk.nil 0).cons (⟨by decide⟩ : cycTournamentFinThree.AdjHom 0 1)).cons
      (⟨by decide⟩ : cycTournamentFinThree.AdjHom 1 2)).cons
        (⟨by decide⟩ : cycTournamentFinThree.AdjHom 2 0)
  refine ⟨c₀, c₁, cyc_c0_props.1, cyc_c0_props.2, ⟨0, 0, w₃, rfl, ?_⟩, ?_⟩
  · rw [isWalkRainbow_iff]; simp [w₃, c₁]
  · rintro ⟨_, _, w, hlen, hw⟩
    cases w with | nil => simp at hlen | @cons u _ p e =>
      cases p with | nil => simp at hlen | @cons z _ _ e' =>
        have huv : cycTournamentFinThree.Adj z u := e'.down
        have hne : z ≠ u := by fin_cases z <;> fin_cases u <;> simp_all [cycTournamentFinThree_adj]
        exact hne (hw (c₁ e') (by simp) (c₁ e) (by simp))

/-- Positive and negative `[Nontrivial]` witnesses for `IsStronglyRobust`, `IsInRobust`, and
`IsOutRobust` on `Fin 3`. -/
private theorem exists_fin_three_robust_witnesses :
    ∃ (D : Digraph (Fin 3)) (c : TauCeti.Assignment D.AdjHom (Fin 2))
      (c₀ : TauCeti.Assignment cycTournamentFinThree.AdjHom (Fin 2)),
      IsStronglyRobust D c 1 0 ∧ IsInRobust D c 1 0 ∧ IsOutRobust D c 1 0 ∧
      ¬ IsStronglyRobust cycTournamentFinThree c₀ 1 0 ∧
      ¬ IsInRobust cycTournamentFinThree c₀ 1 0 ∧
      ¬ IsOutRobust cycTournamentFinThree c₀ 1 0 := by
  let c : TauCeti.Assignment finThreeComplete.AdjHom (Fin 2) :=
    Assignment.ofRelFun (fun u v ↦ if u = 1 ∨ v = 1 then 0 else 1)
  let c₀ : TauCeti.Assignment cycTournamentFinThree.AdjHom (Fin 2) :=
    Assignment.ofRelFun (fun _ _ ↦ 0)
  have hstrong : IsStronglyRobust finThreeComplete c 1 0 := by
    refine ⟨Set.univ, Set.finite_univ, by simp, Set.subset_univ _, fun a _ ↦ ?_⟩
    fin_cases a
    · refine ⟨⟨2, (TauCeti.ArrowWalk.nil 2).cons (⟨by decide⟩ : finThreeComplete.AdjHom 2 0),
          rfl, by simp, ?_⟩,
        ⟨2, (TauCeti.ArrowWalk.nil 0).cons (⟨by decide⟩ : finThreeComplete.AdjHom 0 2),
          rfl, by simp, ?_⟩⟩ <;> · ext x; fin_cases x <;> simp [c]
    · refine ⟨⟨1, (TauCeti.ArrowWalk.nil 1).cons (⟨by decide⟩ : finThreeComplete.AdjHom 1 0),
          rfl, by simp, ?_⟩,
        ⟨1, (TauCeti.ArrowWalk.nil 0).cons (⟨by decide⟩ : finThreeComplete.AdjHom 0 1),
          rfl, by simp, ?_⟩⟩ <;> · ext x; fin_cases x <;> simp [c]
  have hnoIn : ¬ IsInRobust cycTournamentFinThree c₀ 1 0 := fun h ↦ by
    obtain ⟨_, w, hlen, _, h0⟩ := h 0
    cases w with | nil => simp at hlen | cons _ _ => exact h0 (by simp [c₀])
  have hnoOut : ¬ IsOutRobust cycTournamentFinThree c₀ 1 0 := fun h ↦ by
    obtain ⟨_, w, hlen, _, h0⟩ := h 0
    cases w with | nil => simp at hlen | cons _ _ => exact h0 (by simp [c₀])
  exact ⟨finThreeComplete, c, c₀, hstrong, hstrong.isInRobust, hstrong.isOutRobust,
    fun h ↦ hnoIn h.isInRobust, hnoIn, hnoOut⟩

/-- Concrete `[Nontrivial]` witness on `Fin 3` computing `flashPotential` along `0 → 1 → 2` in
`ofLinearOrder`. -/
private theorem exists_fin_three_flashPotential_strict_chain :
    ∃ (D : Digraph (Fin 3)) (c : TauCeti.Assignment D.AdjHom (Fin 2)),
      ¬ HasFlash D c 3 ∧ flashPotential D c 3 0 0 = 0 ∧ flashPotential D c 3 0 1 = 1 ∧
      flashPotential D c 3 0 2 = 2 ∧ flashPotential D c 3 0 0 < flashPotential D c 3 0 1 ∧
      flashPotential D c 3 0 1 < flashPotential D c 3 0 2 := by
  let D := ofLinearOrder (inferInstance : LinearOrder (Fin 3))
  let c : TauCeti.Assignment D.AdjHom (Fin 2) :=
    Assignment.ofRelFun (fun u v ↦ if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) then 0 else 1)
  have hno3 : ¬ HasFlash D c 3 := by
    rintro ⟨_, t, w, hlen, _⟩
    cases w with | nil => simp at hlen | @cons x₃ _ p₁ e₁ =>
      cases p₁ with | nil => simp at hlen | @cons x₂ _ p₂ e₂ =>
        cases p₂ with | nil => simp at hlen | @cons x₁ _ _ e₃ =>
          have h1 : x₁ < x₂ := e₃.down; have h2 : x₂ < x₃ := e₂.down
          have h3 : x₃ < t := e₁.down; omega
  have h0 : flashPotential D c 3 0 0 = 0 :=
    flashPotential_eq_zero_of_notMem_inColorSet c 3 fun ⟨u, hu, _⟩ ↦ by
      have : u < (0 : Fin 3) := hu; omega
  have h2 : flashPotential D c 3 0 2 = 2 :=
    flashPotential_of_mem_sdiff c ⟨⟨1, ofLinearOrder_adj _ 1 2 |>.mpr (by decide), by simp [c]⟩,
      fun ⟨u, hu, _⟩ ↦ by have : (2 : Fin 3) < u := hu; omega⟩
  have h01 : flashPotential D c 3 0 0 < flashPotential D c 3 0 1 :=
    flashPotential_lt_of_adj (by omega) hno3 (ofLinearOrder_adj _ 0 1 |>.mpr (by decide))
      (by simp [c])
  have h12 : flashPotential D c 3 0 1 < flashPotential D c 3 0 2 :=
    flashPotential_lt_of_adj (by omega) hno3 (ofLinearOrder_adj _ 1 2 |>.mpr (by decide))
      (by simp [c])
  exact ⟨D, c, hno3, h0, by omega, h2, h01, h12⟩

/-- Concrete `[Nontrivial]` witness on `Fin 2`: `ofLinearOrder` has a `1`-flash and `1`-rainbow,
but neither `1`-in-robustness at `0` nor `1`-out-robustness at `1`. -/
private theorem exists_fin_two_walk_witness :
    ∃ (D : Digraph (Fin 2)) (c : TauCeti.Assignment D.AdjHom (Fin 2)),
      HasFlash D c 1 ∧ HasRainbow D c 1 ∧ ¬ IsInRobust D c 1 0 ∧ ¬ IsOutRobust D c 1 1 := by
  let D := ofLinearOrder (inferInstance : LinearOrder (Fin 2))
  let c : TauCeti.Assignment D.AdjHom (Fin 2) := Assignment.ofRelFun (fun _ _ ↦ 0)
  have h01 : D.Adj 0 1 := (ofLinearOrder_adj _ 0 1).mpr (by decide)
  refine ⟨D, c, ⟨0, 1, (TauCeti.ArrowWalk.nil 0).cons ⟨h01⟩, rfl, by simp⟩,
    ⟨0, 1, (TauCeti.ArrowWalk.nil 0).cons ⟨h01⟩, rfl, by simp⟩, ?_, ?_⟩
  · intro h; obtain ⟨_, w, hlen, _⟩ := h 0
    cases w with | nil => simp at hlen | @cons x _ _ e => have : x < (0 : Fin 2) := e.down; omega
  · intro h; obtain ⟨t, w, hlen, _⟩ := h 0
    cases w with | nil => simp at hlen | @cons _ _ p e =>
      cases p with | nil => have : (1 : Fin 2) < t := e.down; omega | cons _ _ => simp at hlen

end Witnesses

end PaperLib.Digraph
