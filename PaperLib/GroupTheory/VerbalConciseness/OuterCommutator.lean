module

public import PaperLib.GroupTheory.VerbalConciseness.NormalSubset

/-!
# Outer Commutator Words, Trees, and Normal-Subgroup Evaluation

This module develops word evaluation on tuples of subsets and subgroups (`Group.wordSubsetValues`,
`Group.wordSubgroup`), outer commutator trees (`Group.OuterCommutatorTree`), inductive outer
commutator predicates directly on `FreeGroup α` (`FreeGroup.IsOuterCommutatorOn`), generating
normal-subset closure for outer commutator words, bounded-length absorption (`2 ^ height` and
bilinear power-product absorption) for outer commutator trees, and concrete `[Nontrivial]` tree
witnesses on `Equiv.Perm (Fin 4)` and `Equiv.Perm (Fin 3)`.

## Main declarations

* **Subset and subgroup word evaluation**:
  `Group.wordSubsetValues`, `Group.wordSubsetValues_def`, `Group.mem_wordSubsetValues_iff`,
  `Group.wordSubsetValues_univ`, `Group.wordSubsetValues_of`,
  `Group.isNormalSubset_wordSubsetValues`, `Group.wordSubsetValues_mono`,
  `Group.evalWord_eq_of_mem_closure`, `Group.wordSubsetValues_lift_eq_of_disjoint`,
  `Group.wordSubgroup`, `Group.wordSubgroup_def`, `Group.wordSubgroup_univ`,
  `Group.normal_wordSubgroup_of_isNormalSubset`, `Group.wordSubgroup_mono`,
  `Group.wordSubgroup_lift_eq_of_disjoint`.
* **Outer commutator trees**:
  `Group.OuterCommutatorTree`, `Group.OuterCommutatorTree.arity`,
  `Group.OuterCommutatorTree.arity_pos`, `Group.OuterCommutatorTree.instNeZeroArity`,
  `Group.OuterCommutatorTree.height`, `Group.OuterCommutatorTree.height_le_arity_sub_one`,
  `Group.OuterCommutatorTree.toFreeGroup`, `Group.OuterCommutatorTree.toFreeGroupIn`,
  `Group.OuterCommutatorTree.toFreeGroupIn_leaf`, `Group.OuterCommutatorTree.toFreeGroupIn_comm`,
  `Group.OuterCommutatorTree.evalSet`, `Group.OuterCommutatorTree.mem_evalSet_iff`,
  `Group.OuterCommutatorTree.evalSet_eq_wordSubsetValues`,
  `Group.OuterCommutatorTree.evalSet_eq_wordSubsetValues_comp`,
  `Group.OuterCommutatorTree.isNormalSubset_evalSet`, `Group.OuterCommutatorTree.evalSet_mono`,
  `Group.OuterCommutatorTree.evalSubgroup`, `Group.OuterCommutatorTree.evalSubgroup_normal`,
  `Group.OuterCommutatorTree.evalSubgroup_closure_eq_closure_evalSet`,
  `Group.OuterCommutatorTree.evalSubgroup_eq_closure_evalSet`,
  `Group.OuterCommutatorTree.evalSubgroup_eq_wordSubgroup`,
  `Group.OuterCommutatorTree.evalSubgroup_le_component`,
  `Group.OuterCommutatorTree.evalSubgroup_mono`,
  `Group.OuterCommutatorTree.evalSet_subset_subsetPow`,
  `Group.OuterCommutatorTree.evalSet_subset_subsetPow_arity_sub_one`,
  `Group.OuterCommutatorTree.evalSet_subset_subsetPow_of_height_le_one`,
  `Group.OuterCommutatorTree.evalSet_subsetPow_prod`,
  `Group.OuterCommutatorTree.instFiniteSubtypeArity`,
  `Group.OuterCommutatorTree.nilpotentTree`, `Group.OuterCommutatorTree.solvableTree`.
* **Free-group outer commutator predicate and closure equivalence**:
  `FreeGroup.IsOuterCommutatorOn`, `FreeGroup.isOuterCommutatorOn_toFreeGroupIn`,
  `FreeGroup.isOuterCommutatorOn_toFreeGroup`,
  `FreeGroup.exists_outerCommutatorTree_of_isOuterCommutatorOn`,
  `FreeGroup.isOuterCommutatorOn_commutatorWord`, `FreeGroup.isOuterCommutatorOn_nilpotentWord`,
  `FreeGroup.isOuterCommutatorOn_solvableWord`,
  `Group.wordSubgroup_eq_evalSubgroup_of_toFreeGroupIn`,
  `Group.wordSubgroup_closure_eq_of_isOuterCommutatorOn`,
  `Group.wordSubgroup_closure_eq_of_isOuterCommutatorOn_univ`.
* **Concrete `[Nontrivial]` witnesses**:
  `Group.solvableTree_two_perm_fin_four_witness`,
  `Group.nilpotentTree_two_perm_fin_three_witness`.

## References

* Gustavo A. Fernández-Alcober, Matteo Pintonello, *Conciseness on normal subgroups and new
  concise words from outer commutator words*, arXiv:2404.00023 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open scoped commutatorElement

namespace Group

/-! ### 1. Word Evaluation on Tuples of Subsets and Subgroups -/

section WordSubsetValues

variable {α β G : Type*} [Group G]

/-- The set of values `w{S}` obtained by evaluating `w : FreeGroup α` on assignments
`g : α → G` with `g a ∈ S a` for every `a : α`. -/
@[expose] def wordSubsetValues (w : FreeGroup α) (S : α → Set G) : Set G :=
  { x : G | ∃ g : α → G, (∀ a, g a ∈ S a) ∧ FreeGroup.evalWord w g = x }

/-- Definitional unfolding of `Group.wordSubsetValues`. -/
theorem wordSubsetValues_def (w : FreeGroup α) (S : α → Set G) :
    wordSubsetValues w S =
      { x : G | ∃ g : α → G, (∀ a, g a ∈ S a) ∧ FreeGroup.evalWord w g = x } :=
  rfl

/-- Membership characterization for `Group.wordSubsetValues`. -/
@[simp, grind =]
theorem mem_wordSubsetValues_iff {w : FreeGroup α} {S : α → Set G} {x : G} :
    x ∈ wordSubsetValues w S ↔ ∃ g : α → G, (∀ a, g a ∈ S a) ∧ FreeGroup.evalWord w g = x :=
  Iff.rfl

/-- Evaluating `wordSubsetValues` at the constant `Set.univ` tuple recovers `Group.wordValues`. -/
@[simp, grind =]
theorem wordSubsetValues_univ (w : FreeGroup α) :
    wordSubsetValues w (fun _ ↦ (Set.univ : Set G)) = wordValues G w := by
  ext x
  simp [wordValues_def]

/-- Evaluating `wordSubsetValues` on a single variable `FreeGroup.of a` when all components of
`S` are nonempty recovers `S a`. -/
theorem wordSubsetValues_of (a : α) {S : α → Set G} (hne : ∀ b, (S b).Nonempty) :
    wordSubsetValues (FreeGroup.of a) S = S a := by
  classical
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨g, hg, rfl⟩
    simpa using hg a
  · refine ⟨fun b ↦ if b = a then x else (hne b).some, fun b ↦ ?_, by simp⟩
    by_cases h : b = a
    · subst h; simp [hx]
    · simp [h, (hne b).some_mem]

/-- If every `S a` is a normal subset of `G`, then `Group.wordSubsetValues w S` is a normal subset
of `G`. -/
theorem isNormalSubset_wordSubsetValues (w : FreeGroup α) {S : α → Set G}
    (hS : ∀ a, IsNormalSubset (S a)) : IsNormalSubset (wordSubsetValues w S) := by
  rintro c _ ⟨g, hg, rfl⟩
  refine ⟨fun a ↦ c * g a * c⁻¹, fun a ↦ hS a c (g a) (hg a), ?_⟩
  have hconj := FreeGroup.map_evalWord (MulAut.conj c).toMonoidHom w g
  simpa [Function.comp_def] using hconj.symm

/-- Monotonicity of `Group.wordSubsetValues` in the subset tuple `S`. -/
theorem wordSubsetValues_mono (w : FreeGroup α) {S₁ S₂ : α → Set G} (hS : ∀ a, S₁ a ⊆ S₂ a) :
    wordSubsetValues w S₁ ⊆ wordSubsetValues w S₂ := by
  rintro x ⟨g, hg, rfl⟩
  exact ⟨g, fun a ↦ hS a (hg a), rfl⟩

/-- If `w ∈ Subgroup.closure (FreeGroup.of '' V)` and two assignments agree on `V`, then they
assign the same value to `w`. -/
theorem evalWord_eq_of_mem_closure {V : Set β} {w : FreeGroup β}
    (hw : w ∈ Subgroup.closure (FreeGroup.of '' V)) {g₁ g₂ : β → G}
    (heq : ∀ b ∈ V, g₁ b = g₂ b) :
    FreeGroup.evalWord w g₁ = FreeGroup.evalWord w g₂ := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨b, hb, rfl⟩
    simp [heq b hb]
  | one => simp
  | mul x y _ _ ihx ihy => simp [ihx, ihy]
  | inv x _ ihx => simp [ihx]

/-- Substituting words `u : α → FreeGroup β` in pairwise disjoint variable sets `V : α → Set β`
into `w : FreeGroup α` satisfies `w{u_i{G}} = w(u){G}`. -/
theorem wordSubsetValues_lift_eq_of_disjoint (w : FreeGroup α) (u : α → FreeGroup β)
    {V : α → Set β} (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j))
    (hu : ∀ i, u i ∈ Subgroup.closure (FreeGroup.of '' V i)) :
    wordSubsetValues w (fun i ↦ wordValues G (u i)) = wordValues G (FreeGroup.lift u w) := by
  classical
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    choose gs hgs using fun i ↦ (mem_wordValues_iff.mp (hy i))
    let g : β → G := fun b ↦ if h : ∃ i, b ∈ V i then gs h.choose b else 1
    refine mem_wordValues_iff.mpr ⟨g, ?_⟩
    have heval_u : ∀ i, FreeGroup.evalWord (u i) g = y i := by
      intro i
      rw [← hgs i]
      refine evalWord_eq_of_mem_closure (hu i) fun b hb ↦ ?_
      have hex : ∃ j, b ∈ V j := ⟨i, hb⟩
      have hch : hex.choose = i := by
        by_contra hne
        exact (hdisj hne).le_bot ⟨hex.choose_spec, hb⟩
      simp only [g, hex, ↓reduceDIte, hch]
    have hhom : (FreeGroup.lift g).comp (FreeGroup.lift u) =
        FreeGroup.lift (fun i ↦ FreeGroup.evalWord (u i) g) := by
      ext i
      simp [FreeGroup.evalWord_def]
    calc
      FreeGroup.evalWord (FreeGroup.lift u w) g
          = ((FreeGroup.lift g).comp (FreeGroup.lift u)) w := rfl
      _ = FreeGroup.evalWord w (fun i ↦ FreeGroup.evalWord (u i) g) :=
        DFunLike.congr_fun hhom w
      _ = FreeGroup.evalWord w y := by simp [heval_u]
  · intro hx
    obtain ⟨g, rfl⟩ := mem_wordValues_iff.mp hx
    refine ⟨fun i ↦ FreeGroup.evalWord (u i) g, fun i ↦ mem_wordValues_iff.mpr ⟨g, rfl⟩, ?_⟩
    have hhom : (FreeGroup.lift g).comp (FreeGroup.lift u) =
        FreeGroup.lift (fun i ↦ FreeGroup.evalWord (u i) g) := by
      ext i
      simp [FreeGroup.evalWord_def]
    exact (DFunLike.congr_fun hhom w).symm

/-- The subgroup `w(S)` generated by `Group.wordSubsetValues w S`. -/
@[expose] def wordSubgroup (w : FreeGroup α) (S : α → Set G) : Subgroup G :=
  Subgroup.closure (wordSubsetValues w S)

/-- Definitional unfolding of `Group.wordSubgroup`. -/
theorem wordSubgroup_def (w : FreeGroup α) (S : α → Set G) :
    wordSubgroup w S = Subgroup.closure (wordSubsetValues w S) :=
  rfl

/-- Evaluating `wordSubgroup` at `Set.univ` recovers `Group.verbalSubgroup G {w}`. -/
@[simp, grind =]
theorem wordSubgroup_univ (w : FreeGroup α) :
    wordSubgroup w (fun _ ↦ (Set.univ : Set G)) = verbalSubgroup G {w} := by
  rw [wordSubgroup_def, wordSubsetValues_univ, ← verbalSubgroup_singleton_eq_closure_wordValues]

/-- If every `S a` is a normal subset of `G`, then `Group.wordSubgroup w S` is normal in `G`. -/
theorem normal_wordSubgroup_of_isNormalSubset (w : FreeGroup α) {S : α → Set G}
    (hS : ∀ a, IsNormalSubset (S a)) : (wordSubgroup w S).Normal :=
  (isNormalSubset_wordSubsetValues w hS).normal_closure

/-- Monotonicity of `Group.wordSubgroup` in the subset tuple `S`. -/
theorem wordSubgroup_mono (w : FreeGroup α) {S₁ S₂ : α → Set G} (hS : ∀ a, S₁ a ⊆ S₂ a) :
    wordSubgroup w S₁ ≤ wordSubgroup w S₂ :=
  Subgroup.closure_mono (wordSubsetValues_mono w hS)

/-- Substituting words `u : α → FreeGroup β` in pairwise disjoint variable sets `V : α → Set β`
into `w : FreeGroup α` satisfies `w(u_i{G}) = w(u)(G)`. -/
theorem wordSubgroup_lift_eq_of_disjoint (w : FreeGroup α) (u : α → FreeGroup β)
    {V : α → Set β} (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j))
    (hu : ∀ i, u i ∈ Subgroup.closure (FreeGroup.of '' V i)) :
    wordSubgroup w (fun i ↦ wordValues G (u i)) = verbalSubgroup G {FreeGroup.lift u w} := by
  rw [wordSubgroup_def, wordSubsetValues_lift_eq_of_disjoint w u hdisj hu,
    ← verbalSubgroup_singleton_eq_closure_wordValues]

end WordSubsetValues

/-! ### 2. Outer Commutator Trees -/

/-- Full binary bracket tree representing an outer commutator word whose leaves correspond
left-to-right to distinct variables `Fin t.arity`. -/
inductive OuterCommutatorTree : Type
  | leaf : OuterCommutatorTree
  | comm (left right : OuterCommutatorTree) : OuterCommutatorTree
  deriving DecidableEq

namespace OuterCommutatorTree

/-- Number of variables (leaves) of an `OuterCommutatorTree`. -/
@[expose] def arity : OuterCommutatorTree → ℕ
  | .leaf => 1
  | .comm l r => l.arity + r.arity

/-- Base case of `OuterCommutatorTree.arity`. -/
@[simp, grind =]
theorem arity_leaf : arity .leaf = 1 :=
  rfl

/-- Recursive case of `OuterCommutatorTree.arity`. -/
@[simp, grind =]
theorem arity_comm (l r : OuterCommutatorTree) : arity (.comm l r) = l.arity + r.arity :=
  rfl

/-- Every `OuterCommutatorTree` has strictly positive arity. -/
theorem arity_pos : ∀ t : OuterCommutatorTree, 0 < t.arity
  | .leaf => Nat.one_pos
  | .comm l r => Nat.add_pos_left (arity_pos l) r.arity

/-- `NeZero` instance for `OuterCommutatorTree.arity`. -/
instance instNeZeroArity (t : OuterCommutatorTree) : NeZero t.arity :=
  ⟨(arity_pos t).ne'⟩

/-- Height `ht(t)` of an `OuterCommutatorTree`, with `height leaf = 0` and
`height (comm l r) = 1 + max (height l) (height r)`. -/
@[expose] def height : OuterCommutatorTree → ℕ
  | .leaf => 0
  | .comm l r => 1 + max l.height r.height

/-- Base case of `OuterCommutatorTree.height`. -/
@[simp, grind =]
theorem height_leaf : height .leaf = 0 :=
  rfl

/-- Recursive case of `OuterCommutatorTree.height`. -/
@[simp, grind =]
theorem height_comm (l r : OuterCommutatorTree) :
    height (.comm l r) = 1 + max l.height r.height :=
  rfl

/-- The height of an outer commutator tree in `r` variables is at most `r - 1`. -/
theorem height_le_arity_sub_one : ∀ t : OuterCommutatorTree, t.height ≤ t.arity - 1
  | .leaf => by simp
  | .comm l r => by
    have hl := height_le_arity_sub_one l
    have hr := height_le_arity_sub_one r
    have hal : 1 ≤ l.arity := arity_pos l
    have har : 1 ≤ r.arity := arity_pos r
    simp only [height_comm, arity_comm]
    omega

/-- Standard left-normed free-group word `t.toFreeGroup : FreeGroup (Fin t.arity)`. -/
@[expose] def toFreeGroup : (t : OuterCommutatorTree) → FreeGroup (Fin t.arity)
  | .leaf => FreeGroup.of 0
  | .comm l r =>
    (⁅FreeGroup.lift (FreeGroup.of ∘ Fin.castAdd r.arity) l.toFreeGroup,
      FreeGroup.lift (FreeGroup.of ∘ Fin.natAdd l.arity) r.toFreeGroup⁆ :
      FreeGroup (Fin (l.arity + r.arity)))

/-- Base case of `OuterCommutatorTree.toFreeGroup`. -/
@[simp, grind =]
theorem toFreeGroup_leaf : toFreeGroup .leaf = FreeGroup.of (0 : Fin (arity .leaf)) :=
  rfl

/-- Recursive case of `OuterCommutatorTree.toFreeGroup`. -/
@[simp, grind =]
theorem toFreeGroup_comm (l r : OuterCommutatorTree) :
    toFreeGroup (.comm l r) =
      (⁅FreeGroup.lift (FreeGroup.of ∘ Fin.castAdd r.arity) l.toFreeGroup,
        FreeGroup.lift (FreeGroup.of ∘ Fin.natAdd l.arity) r.toFreeGroup⁆ :
        FreeGroup (Fin (l.arity + r.arity))) :=
  rfl

/-- Evaluation of `(comm l r).toFreeGroup` splits into evaluation of `l` and `r`. -/
theorem evalWord_toFreeGroup_comm {G : Type*} [Group G] (l r : OuterCommutatorTree)
    (g : Fin (arity (.comm l r)) → G) :
    FreeGroup.evalWord (toFreeGroup (.comm l r)) g =
      ⁅FreeGroup.evalWord l.toFreeGroup (fun j ↦ g (Fin.castAdd r.arity j)),
        FreeGroup.evalWord r.toFreeGroup (fun k ↦ g (Fin.natAdd l.arity k))⁆ := by
  let g' : Fin (l.arity + r.arity) → G := g
  change FreeGroup.evalWord
    (⁅FreeGroup.lift (FreeGroup.of ∘ Fin.castAdd r.arity) l.toFreeGroup,
      FreeGroup.lift (FreeGroup.of ∘ Fin.natAdd l.arity) r.toFreeGroup⁆ :
      FreeGroup (Fin (l.arity + r.arity))) g' = _
  rw [FreeGroup.evalWord_commutatorElement, FreeGroup.evalWord_lift_of_comp,
    FreeGroup.evalWord_lift_of_comp]
  rfl

/-- Embeds `t : OuterCommutatorTree` into `FreeGroup α` along a variable map
`ι : Fin t.arity → α`. -/
@[expose] def toFreeGroupIn (t : OuterCommutatorTree) {α : Type*} (ι : Fin t.arity → α) :
    FreeGroup α :=
  FreeGroup.lift (FreeGroup.of ∘ ι) t.toFreeGroup

/-- Definitional unfolding of `OuterCommutatorTree.toFreeGroupIn`. -/
theorem toFreeGroupIn_def (t : OuterCommutatorTree) {α : Type*} (ι : Fin t.arity → α) :
    t.toFreeGroupIn ι = FreeGroup.lift (FreeGroup.of ∘ ι) t.toFreeGroup :=
  rfl

/-- Evaluation of `t.toFreeGroupIn ι` at `g : α → G` equals `FreeGroup.evalWord t.toFreeGroup
(g ∘ ι)`. -/
@[simp, grind =]
theorem evalWord_toFreeGroupIn {α G : Type*} [Group G] (t : OuterCommutatorTree)
    (ι : Fin t.arity → α) (g : α → G) :
    FreeGroup.evalWord (t.toFreeGroupIn ι) g = FreeGroup.evalWord t.toFreeGroup (g ∘ ι) :=
  FreeGroup.evalWord_lift_of_comp ι t.toFreeGroup g

/-- Base case of `OuterCommutatorTree.toFreeGroupIn` at `.leaf`. -/
@[simp, grind =]
theorem toFreeGroupIn_leaf {α : Type*} (ι : Fin (arity .leaf) → α) :
    toFreeGroupIn .leaf ι = FreeGroup.of (ι 0) := by
  change FreeGroup.lift (FreeGroup.of ∘ ι) (FreeGroup.of 0) = _
  rw [FreeGroup.lift_apply_of]
  rfl

/-- Recursive splitting of `OuterCommutatorTree.toFreeGroupIn` on `.comm l r`. -/
theorem toFreeGroupIn_comm {α : Type*} (l r : OuterCommutatorTree)
    (ι : Fin (arity (.comm l r)) → α) :
    toFreeGroupIn (.comm l r) ι =
      ⁅l.toFreeGroupIn (fun j ↦ ι (Fin.castAdd r.arity j)),
        r.toFreeGroupIn (fun k ↦ ι (Fin.natAdd l.arity k))⁆ := by
  let ι' : Fin (l.arity + r.arity) → α := ι
  change FreeGroup.lift (FreeGroup.of ∘ ι')
    (⁅FreeGroup.lift (FreeGroup.of ∘ Fin.castAdd r.arity) l.toFreeGroup,
      FreeGroup.lift (FreeGroup.of ∘ Fin.natAdd l.arity) r.toFreeGroup⁆ :
      FreeGroup (Fin (l.arity + r.arity))) = _
  rw [map_commutatorElement]
  congr 1
  · have hhom : (FreeGroup.lift (FreeGroup.of ∘ ι')).comp
        (FreeGroup.lift (FreeGroup.of ∘ Fin.castAdd r.arity)) =
        FreeGroup.lift (FreeGroup.of ∘ fun j ↦ ι (Fin.castAdd r.arity j)) := by
      ext j; rfl
    exact DFunLike.congr_fun hhom l.toFreeGroup
  · have hhom : (FreeGroup.lift (FreeGroup.of ∘ ι')).comp
        (FreeGroup.lift (FreeGroup.of ∘ Fin.natAdd l.arity)) =
        FreeGroup.lift (FreeGroup.of ∘ fun k ↦ ι (Fin.natAdd l.arity k)) := by
      ext k; rfl
    exact DFunLike.congr_fun hhom r.toFreeGroup

section TreeEval

variable {G : Type*} [Group G]

/-- Set of values `t.evalSet S` of an outer commutator tree `t` on a tuple of subsets
`S : Fin t.arity → Set G`. -/
@[expose] def evalSet : (t : OuterCommutatorTree) → (Fin t.arity → Set G) → Set G
  | .leaf, S => S 0
  | .comm l r, S =>
    commutatorSubset (evalSet l (S ∘ Fin.castAdd r.arity))
      (evalSet r (S ∘ Fin.natAdd l.arity))

/-- Base case of `OuterCommutatorTree.evalSet`. -/
@[simp, grind =]
theorem evalSet_leaf (S : Fin (arity .leaf) → Set G) : evalSet .leaf S = S 0 :=
  rfl

/-- Recursive case of `OuterCommutatorTree.evalSet`. -/
@[simp, grind =]
theorem evalSet_comm (l r : OuterCommutatorTree) (S : Fin (arity (.comm l r)) → Set G) :
    evalSet (.comm l r) S =
      commutatorSubset (evalSet l (fun j ↦ S (Fin.castAdd r.arity j)))
        (evalSet r (fun k ↦ S (Fin.natAdd l.arity k))) :=
  rfl

/-- Membership in `t.evalSet S` characterizes all values `FreeGroup.evalWord t.toFreeGroup g`
with `∀ i, g i ∈ S i`. -/
theorem mem_evalSet_iff : ∀ (t : OuterCommutatorTree) (S : Fin t.arity → Set G) (x : G),
    x ∈ t.evalSet S ↔ ∃ g : Fin t.arity → G, (∀ i, g i ∈ S i) ∧
      FreeGroup.evalWord t.toFreeGroup g = x
  | .leaf, S, x => by
    refine ⟨fun hx ↦ ⟨fun _ ↦ x, fun i ↦ ?_, ?_⟩, ?_⟩
    · fin_cases i
      exact hx
    · rw [toFreeGroup_leaf, FreeGroup.evalWord_of]
    · rintro ⟨g, hg, rfl⟩
      rw [toFreeGroup_leaf, FreeGroup.evalWord_of]
      exact hg 0
  | .comm l r, S, x => by
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨ga, hga, rfl⟩ :=
        (mem_evalSet_iff l (fun j ↦ S (Fin.castAdd r.arity j)) a).mp ha
      obtain ⟨gb, hgb, rfl⟩ :=
        (mem_evalSet_iff r (fun k ↦ S (Fin.natAdd l.arity k)) b).mp hb
      let g : Fin (OuterCommutatorTree.comm l r).arity → G := Fin.addCases ga gb
      refine ⟨g, fun i ↦ ?_, ?_⟩
      · refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i
        · change Fin.addCases ga gb (Fin.castAdd r.arity j) ∈ S (Fin.castAdd r.arity j)
          rw [Fin.addCases_left]
          exact hga j
        · change Fin.addCases ga gb (Fin.natAdd l.arity k) ∈ S (Fin.natAdd l.arity k)
          rw [Fin.addCases_right]
          exact hgb k
      · rw [evalWord_toFreeGroup_comm]
        congr 1
        · congr 1; ext j
          change Fin.addCases ga gb (Fin.castAdd r.arity j) = ga j
          exact Fin.addCases_left j
        · congr 1; ext k
          change Fin.addCases ga gb (Fin.natAdd l.arity k) = gb k
          exact Fin.addCases_right k
    · rintro ⟨g, hg, rfl⟩
      refine ⟨_, (mem_evalSet_iff l _ _).mpr ⟨_, fun j ↦ hg (Fin.castAdd r.arity j), rfl⟩,
        _, (mem_evalSet_iff r _ _).mpr ⟨_, fun k ↦ hg (Fin.natAdd l.arity k), rfl⟩, ?_⟩
      exact (evalWord_toFreeGroup_comm l r g).symm

/-- `t.evalSet S` coincides with `Group.wordSubsetValues t.toFreeGroup S`. -/
theorem evalSet_eq_wordSubsetValues (t : OuterCommutatorTree) (S : Fin t.arity → Set G) :
    t.evalSet S = wordSubsetValues t.toFreeGroup S := by
  ext x
  exact mem_evalSet_iff t S x

/-- When `ι : Fin t.arity → α` is injective and every `S a` is nonempty,
`Group.wordSubsetValues (t.toFreeGroupIn ι) S = t.evalSet (S ∘ ι)`. -/
theorem evalSet_eq_wordSubsetValues_comp {α : Type*} (t : OuterCommutatorTree)
    {ι : Fin t.arity → α} (hι : Function.Injective ι) {S : α → Set G}
    (hne : ∀ a, (S a).Nonempty) :
    wordSubsetValues (t.toFreeGroupIn ι) S = t.evalSet (S ∘ ι) := by
  classical
  ext x
  rw [mem_wordSubsetValues_iff, mem_evalSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g ∘ ι, fun i ↦ hg (ι i), (evalWord_toFreeGroupIn t ι g).symm⟩
  · rintro ⟨gt, hgt, rfl⟩
    let g : α → G := fun a ↦ if h : ∃ i, ι i = a then gt h.choose else (hne a).some
    refine ⟨g, fun a ↦ ?_, ?_⟩
    · dsimp only [g]
      split_ifs with h'
      · let x := gt h'.choose
        change x ∈ S a
        rw [← h'.choose_spec]
        exact hgt h'.choose
      · exact (hne a).some_mem
    · rw [evalWord_toFreeGroupIn]
      congr 1
      ext i
      have hex : ∃ j, ι j = ι i := ⟨i, rfl⟩
      have hch : hex.choose = i := hι hex.choose_spec
      simp [g, hex, hch]

/-- If every `S i` is a normal subset of `G`, then `t.evalSet S` is a normal subset of `G`. -/
theorem isNormalSubset_evalSet : ∀ (t : OuterCommutatorTree) {S : Fin t.arity → Set G},
    (∀ i, IsNormalSubset (S i)) → IsNormalSubset (t.evalSet S)
  | .leaf, _, hS => hS 0
  | .comm l r, _, hS =>
    (isNormalSubset_evalSet l fun j ↦ hS (Fin.castAdd r.arity j)).commutatorSubset
      (isNormalSubset_evalSet r fun k ↦ hS (Fin.natAdd l.arity k))

/-- Monotonicity of `OuterCommutatorTree.evalSet`. -/
theorem evalSet_mono : ∀ (t : OuterCommutatorTree) {S₁ S₂ : Fin t.arity → Set G},
    (∀ i, S₁ i ⊆ S₂ i) → t.evalSet S₁ ⊆ t.evalSet S₂
  | .leaf, _, _, h => h 0
  | .comm l r, _, _, h => by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, evalSet_mono l (fun j ↦ h (Fin.castAdd r.arity j)) ha,
      b, evalSet_mono r (fun k ↦ h (Fin.natAdd l.arity k)) hb, rfl⟩

/-- Subgroup evaluation `t.evalSubgroup N` of an outer commutator tree `t` on a tuple of
subgroups `N : Fin t.arity → Subgroup G`. -/
@[expose] def evalSubgroup : (t : OuterCommutatorTree) → (Fin t.arity → Subgroup G) → Subgroup G
  | .leaf, N => N 0
  | .comm l r, N =>
    ⁅evalSubgroup l (N ∘ Fin.castAdd r.arity), evalSubgroup r (N ∘ Fin.natAdd l.arity)⁆

/-- Base case of `OuterCommutatorTree.evalSubgroup`. -/
@[simp, grind =]
theorem evalSubgroup_leaf (N : Fin (arity .leaf) → Subgroup G) : evalSubgroup .leaf N = N 0 :=
  rfl

/-- Recursive case of `OuterCommutatorTree.evalSubgroup`. -/
@[simp, grind =]
theorem evalSubgroup_comm (l r : OuterCommutatorTree)
    (N : Fin (arity (.comm l r)) → Subgroup G) :
    evalSubgroup (.comm l r) N =
      ⁅evalSubgroup l (fun j ↦ N (Fin.castAdd r.arity j)),
        evalSubgroup r (fun k ↦ N (Fin.natAdd l.arity k))⁆ :=
  rfl

/-- If every `N i` is normal in `G`, then `t.evalSubgroup N` is normal in `G`. -/
theorem evalSubgroup_normal : ∀ (t : OuterCommutatorTree) (N : Fin t.arity → Subgroup G),
    (∀ i, (N i).Normal) → (t.evalSubgroup N).Normal
  | .leaf, N, hN => hN 0
  | .comm l r, N, hN => by
    have _ := evalSubgroup_normal l (fun j ↦ N (Fin.castAdd r.arity j))
      fun j ↦ hN (Fin.castAdd r.arity j)
    have _ := evalSubgroup_normal r (fun k ↦ N (Fin.natAdd l.arity k))
      fun k ↦ hN (Fin.natAdd l.arity k)
    rw [evalSubgroup_comm]
    infer_instance

/-- When every `S i` is a normal subset of `G`, evaluating `t` on the generated subgroups
`Subgroup.closure (S i)` coincides with `Subgroup.closure (t.evalSet S)`. -/
theorem evalSubgroup_closure_eq_closure_evalSet :
    ∀ (t : OuterCommutatorTree) {S : Fin t.arity → Set G},
      (∀ i, IsNormalSubset (S i)) →
      t.evalSubgroup (fun i ↦ Subgroup.closure (S i)) = Subgroup.closure (t.evalSet S)
  | .leaf, S, _ => rfl
  | .comm l r, S, hS => by
    have hl := evalSubgroup_closure_eq_closure_evalSet l fun j ↦ hS (Fin.castAdd r.arity j)
    have hr := evalSubgroup_closure_eq_closure_evalSet r fun k ↦ hS (Fin.natAdd l.arity k)
    have hnl : IsNormalSubset (l.evalSet (fun j ↦ S (Fin.castAdd r.arity j))) :=
      isNormalSubset_evalSet l fun j ↦ hS (Fin.castAdd r.arity j)
    have hnr : IsNormalSubset (r.evalSet (fun k ↦ S (Fin.natAdd l.arity k))) :=
      isNormalSubset_evalSet r fun k ↦ hS (Fin.natAdd l.arity k)
    rw [evalSubgroup_comm, evalSet_comm]
    rw [hl, hr, Subgroup.commutator_closure_eq_closure_commutatorSubset hnl hnr]

/-- For normal subgroups `N : Fin t.arity → Subgroup G`, `t.evalSubgroup N` is generated by
`t.evalSet (fun i ↦ (N i : Set G))`. -/
theorem evalSubgroup_eq_closure_evalSet (t : OuterCommutatorTree) (N : Fin t.arity → Subgroup G)
    (hN : ∀ i, (N i).Normal) :
    t.evalSubgroup N = Subgroup.closure (t.evalSet (fun i ↦ (N i : Set G))) := by
  have hS : ∀ i, IsNormalSubset ((N i : Set G)) := fun i ↦
    @isNormalSubset_of_normal G _ (N i) (hN i)
  simpa using evalSubgroup_closure_eq_closure_evalSet t hS

/-- For normal subgroups `N : Fin t.arity → Subgroup G`, `t.evalSubgroup N` coincides with
`Group.wordSubgroup t.toFreeGroup (fun i ↦ (N i : Set G))`. -/
theorem evalSubgroup_eq_wordSubgroup (t : OuterCommutatorTree) (N : Fin t.arity → Subgroup G)
    (hN : ∀ i, (N i).Normal) :
    t.evalSubgroup N = wordSubgroup t.toFreeGroup (fun i ↦ (N i : Set G)) := by
  rw [evalSubgroup_eq_closure_evalSet t N hN, evalSet_eq_wordSubsetValues, wordSubgroup_def]

/-- When every `N i` is normal in `G`, `t.evalSubgroup N` is contained in each component `N i`. -/
theorem evalSubgroup_le_component : ∀ (t : OuterCommutatorTree) (N : Fin t.arity → Subgroup G),
    (∀ i, (N i).Normal) → ∀ i : Fin t.arity, t.evalSubgroup N ≤ N i
  | .leaf, N, _, i => by
    fin_cases i
    exact le_rfl
  | .comm l r, N, hN, i => by
    have _ := evalSubgroup_normal l (fun a ↦ N (Fin.castAdd r.arity a))
      fun a ↦ hN (Fin.castAdd r.arity a)
    have _ := evalSubgroup_normal r (fun b ↦ N (Fin.natAdd l.arity b))
      fun b ↦ hN (Fin.natAdd l.arity b)
    rw [evalSubgroup_comm]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · exact (Subgroup.commutator_le_left _ _).trans
        (evalSubgroup_le_component l _ (fun x ↦ hN (Fin.castAdd r.arity x)) a)
    · exact (Subgroup.commutator_le_right _ _).trans
        (evalSubgroup_le_component r _ (fun y ↦ hN (Fin.natAdd l.arity y)) b)

/-- Monotonicity of `OuterCommutatorTree.evalSubgroup`. -/
theorem evalSubgroup_mono : ∀ (t : OuterCommutatorTree) {N₁ N₂ : Fin t.arity → Subgroup G},
    (∀ i, N₁ i ≤ N₂ i) → t.evalSubgroup N₁ ≤ t.evalSubgroup N₂
  | .leaf, _, _, h => h 0
  | .comm l r, _, _, h =>
    Subgroup.commutator_mono (evalSubgroup_mono l fun i ↦ h (Fin.castAdd r.arity i))
      (evalSubgroup_mono r fun j ↦ h (Fin.natAdd l.arity j))

/-- For normal subsets `S : Fin t.arity → Set G`, every value in `t.evalSet S` lies in
`Group.subsetPow (S i) (2 ^ t.height)`. -/
theorem evalSet_subset_subsetPow :
    ∀ (t : OuterCommutatorTree) {S : Fin t.arity → Set G},
      (∀ i, IsNormalSubset (S i)) → ∀ i : Fin t.arity,
        t.evalSet S ⊆ Group.subsetPow (S i) (2 ^ t.height)
  | .leaf, S, _, i => by
    fin_cases i
    rw [evalSet_leaf, height_leaf, pow_zero]
    exact Group.subset_subsetPow_one (S 0)
  | .comm l r, S, hS, i => by
    have hl : ∀ a, IsNormalSubset (S (Fin.castAdd r.arity a)) := fun a ↦ hS _
    have hr : ∀ b, IsNormalSubset (S (Fin.natAdd l.arity b)) := fun b ↦ hS _
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · have ih := evalSet_subset_subsetPow l hl a
      rintro _ ⟨x, hx, y, _, rfl⟩
      have hx' := (hS (Fin.castAdd r.arity a)).commutatorElement_mem_subsetPow_two_mul_left
        (ih hx) y
      have hexp : 2 * 2 ^ l.height ≤ 2 ^ (1 + max l.height r.height) := by
        rw [Nat.pow_add, Nat.pow_one]
        exact Nat.mul_le_mul_left 2
          (Nat.pow_le_pow_right (n := 2) (by norm_num) (le_max_left l.height r.height))
      exact Group.subsetPow_mono hexp hx'
    · have ih := evalSet_subset_subsetPow r hr b
      rintro _ ⟨x, _, y, hy, rfl⟩
      have hy' := (hS (Fin.natAdd l.arity b)).commutatorElement_mem_subsetPow_two_mul_right
        (ih hy) x
      have hexp : 2 * 2 ^ r.height ≤ 2 ^ (1 + max l.height r.height) := by
        rw [Nat.pow_add, Nat.pow_one]
        exact Nat.mul_le_mul_left 2
          (Nat.pow_le_pow_right (n := 2) (by norm_num) (le_max_right l.height r.height))
      exact Group.subsetPow_mono hexp hy'

/-- For normal subsets `S : Fin t.arity → Set G`, every value in `t.evalSet S` lies in
`Group.subsetPow (S i) (2 ^ (t.arity - 1))`. -/
theorem evalSet_subset_subsetPow_arity_sub_one (t : OuterCommutatorTree)
    {S : Fin t.arity → Set G} (hS : ∀ i, IsNormalSubset (S i)) (i : Fin t.arity) :
    t.evalSet S ⊆ Group.subsetPow (S i) (2 ^ (t.arity - 1)) :=
  (evalSet_subset_subsetPow t hS i).trans
    (Group.subsetPow_mono (Nat.pow_le_pow_right (n := 2) (by norm_num) t.height_le_arity_sub_one))

/-- When `t.height ≤ 1`, `t.evalSet S ⊆ Group.subsetPow (S i) t.arity` for every `i`. -/
theorem evalSet_subset_subsetPow_of_height_le_one (t : OuterCommutatorTree)
    (ht : t.height ≤ 1) {S : Fin t.arity → Set G} (hS : ∀ i, IsNormalSubset (S i))
    (i : Fin t.arity) :
    t.evalSet S ⊆ Group.subsetPow (S i) t.arity := by
  refine (evalSet_subset_subsetPow t hS i).trans (Group.subsetPow_mono ?_)
  cases t with
  | leaf => simp
  | comm l r =>
    have hhl : l.height = 0 := by
      simp only [height_comm] at ht
      omega
    have hhr : r.height = 0 := by
      simp only [height_comm] at ht
      omega
    have hal : 1 ≤ l.arity := arity_pos l
    have har : 1 ≤ r.arity := arity_pos r
    simp only [height_comm, hhl, hhr, max_self, arity_comm]
    omega

/-- Bilinear power-product absorption for outer commutator trees: if every `S i` is normal and
`T i ⊆ Group.subsetPow (S i) (m i)`, then
`t.evalSet T ⊆ Group.subsetPow (t.evalSet S) (∏ i, m i)`. -/
theorem evalSet_subsetPow_prod :
    ∀ (t : OuterCommutatorTree) {S T : Fin t.arity → Set G} {m : Fin t.arity → ℕ},
      (∀ i, IsNormalSubset (S i)) →
      (∀ i, T i ⊆ Group.subsetPow (S i) (m i)) →
      t.evalSet T ⊆ Group.subsetPow (t.evalSet S) (∏ i, m i)
  | .leaf, S, T, m, _, hT => by
    rw [evalSet_leaf, evalSet_leaf]
    have hprod : (∏ i : Fin (arity .leaf), m i) = m 0 := Fin.prod_univ_one m
    rw [hprod]
    exact hT 0
  | .comm l r, S, T, m, hS, hT => by
    have hl : IsNormalSubset (l.evalSet (fun j ↦ S (Fin.castAdd r.arity j))) :=
      isNormalSubset_evalSet l fun j ↦ hS (Fin.castAdd r.arity j)
    have hr : IsNormalSubset (r.evalSet (fun k ↦ S (Fin.natAdd l.arity k))) :=
      isNormalSubset_evalSet r fun k ↦ hS (Fin.natAdd l.arity k)
    have ihl := evalSet_subsetPow_prod l (fun j ↦ hS (Fin.castAdd r.arity j))
      (fun j ↦ hT (Fin.castAdd r.arity j))
    have ihr := evalSet_subsetPow_prod r (fun k ↦ hS (Fin.natAdd l.arity k))
      (fun k ↦ hT (Fin.natAdd l.arity k))
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hmem := hl.commutatorElement_mem_commutatorSubset_subsetPow hr (ihl ha) (ihr hb)
    have hprod : (∏ i : Fin (arity (.comm l r)), m i) =
        (∏ j : Fin l.arity, m (Fin.castAdd r.arity j)) *
          (∏ k : Fin r.arity, m (Fin.natAdd l.arity k)) := by
      dsimp only [arity]
      exact Fin.prod_univ_add m
    rw [evalSet_comm, hprod]
    exact hmem

end TreeEval

/-- Explicit finite list of all `OuterCommutatorTree`s of arity `r`. -/
private def treesOfArity : ℕ → List OuterCommutatorTree
  | 0 => []
  | 1 => [.leaf]
  | r + 2 =>
    (List.finRange (r + 1)).flatMap fun q ↦
      (treesOfArity (q.val + 1)).flatMap fun l ↦
        (treesOfArity (r + 1 - q.val)).map fun r' ↦ .comm l r'
termination_by r => r
decreasing_by
  · have := q.isLt; omega
  · omega

private theorem mem_treesOfArity :
    ∀ (r : ℕ) (t : OuterCommutatorTree), t.arity = r → t ∈ treesOfArity r := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro t ht
    cases r with
    | zero => exact absurd ht (arity_pos t).ne'
    | succ r =>
      cases r with
      | zero =>
        cases t with
        | leaf => rw [treesOfArity]; simp
        | comm l r' =>
          have hl := arity_pos l
          have hr' := arity_pos r'
          simp only [arity_comm] at ht
          omega
      | succ r =>
        cases t with
        | leaf => simp only [arity_leaf] at ht; omega
        | comm l r' =>
          have hl : 1 ≤ l.arity := arity_pos l
          have hr' : 1 ≤ r'.arity := arity_pos r'
          simp only [arity_comm] at ht
          have hq : l.arity - 1 < r + 1 := by omega
          have hll : l.arity = (l.arity - 1) + 1 := by omega
          have hrr : r'.arity = r + 1 - (l.arity - 1) := by omega
          have hl_mem := ih (l.arity - 1 + 1) (by omega) l hll
          have hr_mem := ih (r + 1 - (l.arity - 1)) (by omega) r' hrr
          rw [treesOfArity]
          simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
          exact ⟨⟨l.arity - 1, hq⟩, l, hl_mem, r', hr_mem, rfl⟩

/-- For every `r : ℕ`, there are only finitely many `OuterCommutatorTree`s of arity `r`. -/
instance instFiniteSubtypeArity (r : ℕ) : Finite { t : OuterCommutatorTree // t.arity = r } := by
  refine Finite.of_injective
    (fun t : { t : OuterCommutatorTree // t.arity = r } ↦
      (⟨t.val, mem_treesOfArity r t.val t.property⟩ : { t : OuterCommutatorTree // t ∈
          treesOfArity r }))
    ?_
  intro a b h
  exact Subtype.ext (congrArg (Subtype.val : { t // t ∈ treesOfArity r } → _) h)

/-- Canonical outer commutator tree for `FreeGroup.nilpotentWord c`. -/
@[expose] def nilpotentTree : ℕ → OuterCommutatorTree
  | 0 => .leaf
  | c + 1 => .comm (nilpotentTree c) .leaf

/-- Base case of `OuterCommutatorTree.nilpotentTree`. -/
@[simp, grind =]
theorem nilpotentTree_zero : nilpotentTree 0 = .leaf :=
  rfl

/-- Recursive case of `OuterCommutatorTree.nilpotentTree`. -/
@[simp, grind =]
theorem nilpotentTree_succ (c : ℕ) : nilpotentTree (c + 1) = .comm (nilpotentTree c) .leaf :=
  rfl

/-- Arity of `OuterCommutatorTree.nilpotentTree c` is `c + 1`. -/
@[simp, grind =]
theorem arity_nilpotentTree : ∀ c : ℕ, (nilpotentTree c).arity = c + 1
  | 0 => rfl
  | c + 1 => by simp [arity_nilpotentTree c]

/-- Height of `OuterCommutatorTree.nilpotentTree c` is `c`. -/
@[simp, grind =]
theorem height_nilpotentTree : ∀ c : ℕ, (nilpotentTree c).height = c
  | 0 => rfl
  | c + 1 => by simp [height_nilpotentTree c]; omega

/-- `nilpotentTree c` maps to `FreeGroup.nilpotentWord c` under the arity cast. -/
theorem toFreeGroupIn_nilpotentTree :
    ∀ c : ℕ,
      (nilpotentTree c).toFreeGroupIn (Fin.cast (arity_nilpotentTree c)) =
        FreeGroup.nilpotentWord c
  | 0 => by
    change OuterCommutatorTree.toFreeGroupIn .leaf (Fin.cast (arity_nilpotentTree 0)) =
      FreeGroup.nilpotentWord 0
    rw [toFreeGroupIn_leaf, FreeGroup.nilpotentWord_zero]
    rfl
  | c + 1 => by
    have ih := toFreeGroupIn_nilpotentTree c
    change (OuterCommutatorTree.comm (nilpotentTree c) .leaf).toFreeGroupIn
      (Fin.cast (arity_nilpotentTree (c + 1))) = FreeGroup.nilpotentWord (c + 1)
    rw [toFreeGroupIn_comm, FreeGroup.nilpotentWord_succ]
    congr 1
    · rw [← ih, toFreeGroupIn_def, toFreeGroupIn_def]
      have hhom : FreeGroup.lift (FreeGroup.of ∘ fun j ↦
          Fin.cast (arity_nilpotentTree (c + 1))
            (Fin.castAdd OuterCommutatorTree.leaf.arity j)) =
          (FreeGroup.lift (FreeGroup.of ∘ Fin.castSucc)).comp
            (FreeGroup.lift (FreeGroup.of ∘ Fin.cast (arity_nilpotentTree c))) := by
        ext j
        exact congrArg FreeGroup.of (Fin.ext rfl)
      exact DFunLike.congr_fun hhom (nilpotentTree c).toFreeGroup
    · rw [toFreeGroupIn_leaf]
      congr 1
      ext
      change (nilpotentTree c).arity + 0 = c + 1
      rw [add_zero, arity_nilpotentTree c]

/-- Canonical outer commutator tree for `FreeGroup.solvableWord d`. -/
@[expose] def solvableTree : ℕ → OuterCommutatorTree
  | 0 => .leaf
  | d + 1 => .comm (solvableTree d) (solvableTree d)

/-- Base case of `OuterCommutatorTree.solvableTree`. -/
@[simp, grind =]
theorem solvableTree_zero : solvableTree 0 = .leaf :=
  rfl

/-- Recursive case of `OuterCommutatorTree.solvableTree`. -/
@[simp, grind =]
theorem solvableTree_succ (d : ℕ) :
    solvableTree (d + 1) = .comm (solvableTree d) (solvableTree d) :=
  rfl

/-- Arity of `OuterCommutatorTree.solvableTree d` is `2 ^ d`. -/
@[simp, grind =]
theorem arity_solvableTree : ∀ d : ℕ, (solvableTree d).arity = 2 ^ d
  | 0 => rfl
  | d + 1 => by
    simp [solvableTree_succ, arity_comm, arity_solvableTree d, Nat.pow_succ, mul_two]

/-- Height of `OuterCommutatorTree.solvableTree d` is `d`. -/
@[simp, grind =]
theorem height_solvableTree : ∀ d : ℕ, (solvableTree d).height = d
  | 0 => rfl
  | d + 1 => by simp [height_solvableTree d]; omega

/-- `solvableTree d` maps to `FreeGroup.solvableWord d` under the arity cast. -/
theorem toFreeGroupIn_solvableTree :
    ∀ d : ℕ,
      (solvableTree d).toFreeGroupIn (Fin.cast (arity_solvableTree d)) =
        FreeGroup.solvableWord d
  | 0 => by
    change OuterCommutatorTree.toFreeGroupIn .leaf (Fin.cast (arity_solvableTree 0)) =
      FreeGroup.solvableWord 0
    rw [toFreeGroupIn_leaf, FreeGroup.solvableWord_zero]
    rfl
  | d + 1 => by
    have ih := toFreeGroupIn_solvableTree d
    change (OuterCommutatorTree.comm (solvableTree d) (solvableTree d)).toFreeGroupIn
      (Fin.cast (arity_solvableTree (d + 1))) = FreeGroup.solvableWord (d + 1)
    rw [toFreeGroupIn_comm, FreeGroup.solvableWord_succ]
    congr 1
    · rw [← ih, toFreeGroupIn_def, toFreeGroupIn_def]
      have hhom : FreeGroup.lift (FreeGroup.of ∘ fun j ↦
          Fin.cast (arity_solvableTree (d + 1)) (Fin.castAdd (solvableTree d).arity j)) =
          (FreeGroup.lift (FreeGroup.of ∘ Fin.cast (Nat.two_pow_succ d).symm ∘
            Fin.castAdd (2 ^ d))).comp
            (FreeGroup.lift (FreeGroup.of ∘ Fin.cast (arity_solvableTree d))) := by
        ext i
        exact congrArg FreeGroup.of (Fin.ext rfl)
      exact DFunLike.congr_fun hhom (solvableTree d).toFreeGroup
    · rw [← ih, toFreeGroupIn_def, toFreeGroupIn_def]
      have hhom : FreeGroup.lift (FreeGroup.of ∘ fun k ↦
          Fin.cast (arity_solvableTree (d + 1)) (Fin.natAdd (solvableTree d).arity k)) =
          (FreeGroup.lift (FreeGroup.of ∘ Fin.cast (Nat.two_pow_succ d).symm ∘
            Fin.natAdd (2 ^ d))).comp
            (FreeGroup.lift (FreeGroup.of ∘ Fin.cast (arity_solvableTree d))) := by
        ext i
        exact congrArg FreeGroup.of
          (Fin.ext (congrArg (· + i.val) (arity_solvableTree d)))
      exact DFunLike.congr_fun hhom (solvableTree d).toFreeGroup

end OuterCommutatorTree

end Group

/-! ### 3. Free-Group Outer Commutator Predicate and Closure Equivalence -/

namespace FreeGroup

open Group

/-- Inductive predicate stating that `w : FreeGroup α` is an outer commutator word supported on
variable set `S : Set α`. -/
inductive IsOuterCommutatorOn {α : Type*} : Set α → FreeGroup α → Prop
  | of (a : α) : IsOuterCommutatorOn {a} (FreeGroup.of a)
  | comm {A B : Set α} {u v : FreeGroup α} (hAB : Disjoint A B)
      (hu : IsOuterCommutatorOn A u) (hv : IsOuterCommutatorOn B v) :
      IsOuterCommutatorOn (A ∪ B) ⁅u, v⁆

private theorem castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

/-- Every `t : OuterCommutatorTree` embedded injectively along `ι : Fin t.arity ↪ α` satisfies
`FreeGroup.IsOuterCommutatorOn (Set.range ι)`. -/
theorem isOuterCommutatorOn_toFreeGroupIn {α : Type*} :
    ∀ (t : OuterCommutatorTree) (ι : Fin t.arity ↪ α),
      IsOuterCommutatorOn (Set.range ι) (t.toFreeGroupIn ι)
  | .leaf, ι => by
    have hrange : Set.range ι = {ι 0} := by
      ext a
      simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi.symm, fun h ↦ ⟨0, h.symm⟩⟩
    rw [hrange]
    change IsOuterCommutatorOn {ι 0} (OuterCommutatorTree.toFreeGroupIn .leaf ι)
    rw [OuterCommutatorTree.toFreeGroupIn_leaf]
    exact IsOuterCommutatorOn.of (ι 0)
  | .comm l r, ι => by
    let ιl : Fin l.arity ↪ α :=
      ⟨fun j ↦ ι (Fin.castAdd r.arity j),
        fun _ _ h ↦ Fin.castAdd_injective _ _ (ι.injective h)⟩
    let ιr : Fin r.arity ↪ α :=
      ⟨fun k ↦ ι (Fin.natAdd l.arity k),
        fun _ _ h ↦ Fin.natAdd_injective _ _ (ι.injective h)⟩
    have hdisj : Disjoint (Set.range ιl) (Set.range ιr) := by
      rw [Set.disjoint_left]
      rintro a ⟨i, rfl⟩ ⟨j, hj⟩
      exact castAdd_ne_natAdd i j (ι.injective hj).symm
    have hrange : Set.range ι = Set.range ιl ∪ Set.range ιr := by
      ext a
      simp only [Set.mem_range, Set.mem_union]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, rfl⟩
        exact Fin.addCases (fun j ↦ Or.inl ⟨j, rfl⟩) (fun k ↦ Or.inr ⟨k, rfl⟩) i
      · rintro (⟨j, rfl⟩ | ⟨k, rfl⟩)
        · exact ⟨Fin.castAdd r.arity j, rfl⟩
        · exact ⟨Fin.natAdd l.arity k, rfl⟩
    have hu := isOuterCommutatorOn_toFreeGroupIn l ιl
    have hv := isOuterCommutatorOn_toFreeGroupIn r ιr
    rw [hrange]
    change IsOuterCommutatorOn (Set.range ιl ∪ Set.range ιr)
      (OuterCommutatorTree.toFreeGroupIn (.comm l r) ι)
    rw [OuterCommutatorTree.toFreeGroupIn_comm]
    exact IsOuterCommutatorOn.comm hdisj hu hv

/-- Every `t : OuterCommutatorTree` gives `IsOuterCommutatorOn Set.univ t.toFreeGroup`. -/
theorem isOuterCommutatorOn_toFreeGroup (t : OuterCommutatorTree) :
    IsOuterCommutatorOn Set.univ t.toFreeGroup := by
  have h := isOuterCommutatorOn_toFreeGroupIn t (Function.Embedding.refl (Fin t.arity))
  have hrange : Set.range (Function.Embedding.refl (Fin t.arity)) = Set.univ := Set.range_id
  have hword : t.toFreeGroupIn (Function.Embedding.refl (Fin t.arity)) = t.toFreeGroup := by
    have hhom : FreeGroup.lift (FreeGroup.of ∘ ⇑(Function.Embedding.refl (Fin t.arity))) =
        MonoidHom.id (FreeGroup (Fin t.arity)) := by
      ext i
      simp
    exact DFunLike.congr_fun hhom t.toFreeGroup
  rwa [hrange, hword] at h

/-- Every `w : FreeGroup α` satisfying `FreeGroup.IsOuterCommutatorOn A w` is represented by
an `OuterCommutatorTree` and an injective variable embedding `ι : Fin t.arity ↪ α` with
`Set.range ι = A`. -/
theorem exists_outerCommutatorTree_of_isOuterCommutatorOn {α : Type*} {A : Set α} {w : FreeGroup α}
    (hw : IsOuterCommutatorOn A w) :
    ∃ (t : OuterCommutatorTree) (ι : Fin t.arity ↪ α),
      Set.range ι = A ∧ t.toFreeGroupIn ι = w := by
  induction hw with
  | of a =>
    refine ⟨.leaf, ⟨fun _ ↦ a, fun i j _ ↦ ?_⟩, ?_, ?_⟩
    · have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
      have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
      exact Fin.ext (hi.trans hj.symm)
    · ext x
      simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
    · rw [OuterCommutatorTree.toFreeGroupIn_leaf]
      rfl
  | @comm A B u v hAB _ _ ihu ihv =>
    obtain ⟨tl, ιl, hAl, hwl⟩ := ihu
    obtain ⟨tr, ιr, hBr, hwr⟩ := ihv
    let ι : Fin (OuterCommutatorTree.comm tl tr).arity ↪ α :=
      ⟨Fin.addCases ιl ιr, fun i j hij ↦ by
        refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ hij' ↦ ?_) (fun j₂ hij' ↦ ?_) j)
          (fun i₂ ↦ Fin.addCases (fun j₁ hij' ↦ ?_) (fun j₂ hij' ↦ ?_) j) i hij
        · simp only [Fin.addCases_left] at hij'
          exact congrArg (Fin.castAdd tr.arity) (ιl.injective hij')
        · exfalso
          simp only [Fin.addCases_left, Fin.addCases_right] at hij'
          have ha : ιl i₁ ∈ A := by rw [← hAl]; exact ⟨i₁, rfl⟩
          have hb : ιl i₁ ∈ B := by rw [← hBr]; exact ⟨j₂, hij'.symm⟩
          exact Set.disjoint_left.mp hAB ha hb
        · exfalso
          simp only [Fin.addCases_right, Fin.addCases_left] at hij'
          have ha : ιr i₂ ∈ A := by rw [← hAl]; exact ⟨j₁, hij'.symm⟩
          have hb : ιr i₂ ∈ B := by rw [← hBr]; exact ⟨i₂, rfl⟩
          exact Set.disjoint_left.mp hAB ha hb
        · simp only [Fin.addCases_right] at hij'
          exact congrArg (Fin.natAdd tl.arity) (ιr.injective hij')⟩
    refine ⟨.comm tl tr, ι, ?_, ?_⟩
    · ext x
      simp only [Set.mem_range, Set.mem_union]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, rfl⟩
        refine Fin.addCases (fun j ↦ Or.inl ?_) (fun k ↦ Or.inr ?_) i
        · rw [← hAl]
          exact ⟨j, by
            change ιl j = Fin.addCases ιl ιr (Fin.castAdd tr.arity j)
            rw [Fin.addCases_left]⟩
        · rw [← hBr]
          exact ⟨k, by
            change ιr k = Fin.addCases ιl ιr (Fin.natAdd tl.arity k)
            rw [Fin.addCases_right]⟩
      · rintro (hx | hx)
        · rw [← hAl] at hx; obtain ⟨j, hj⟩ := hx
          exact ⟨Fin.castAdd tr.arity j, by
            change Fin.addCases ιl ιr (Fin.castAdd tr.arity j) = x
            rw [Fin.addCases_left, hj]⟩
        · rw [← hBr] at hx; obtain ⟨k, hk⟩ := hx
          exact ⟨Fin.natAdd tl.arity k, by
            change Fin.addCases ιl ιr (Fin.natAdd tl.arity k) = x
            rw [Fin.addCases_right, hk]⟩
    · rw [OuterCommutatorTree.toFreeGroupIn_comm]
      congr 1
      · rw [← hwl]
        congr 1
        ext j
        change Fin.addCases ιl ιr (Fin.castAdd tr.arity j) = ιl j
        exact Fin.addCases_left j
      · rw [← hwr]
        congr 1
        ext k
        change Fin.addCases ιl ιr (Fin.natAdd tl.arity k) = ιr k
        exact Fin.addCases_right k

/-- `FreeGroup.commutatorWord` is an outer commutator word on `Set.univ`. -/
theorem isOuterCommutatorOn_commutatorWord :
    IsOuterCommutatorOn Set.univ commutatorWord := by
  let e : Fin (OuterCommutatorTree.comm .leaf .leaf).arity ↪ Fin 2 :=
    Function.Embedding.refl (Fin 2)
  have h : (OuterCommutatorTree.comm .leaf .leaf).toFreeGroupIn e = commutatorWord := by
    rw [OuterCommutatorTree.toFreeGroupIn_comm, OuterCommutatorTree.toFreeGroupIn_leaf,
      OuterCommutatorTree.toFreeGroupIn_leaf, commutatorWord_def]
    rfl
  rw [← h]
  have hrange : Set.range e = Set.univ := Set.range_eq_univ.mpr fun i ↦ ⟨i, rfl⟩
  rw [← hrange]
  exact isOuterCommutatorOn_toFreeGroupIn (.comm .leaf .leaf) e

/-- Every `FreeGroup.nilpotentWord c` is an outer commutator word on `Set.univ`. -/
theorem isOuterCommutatorOn_nilpotentWord (c : ℕ) :
    IsOuterCommutatorOn Set.univ (nilpotentWord c) := by
  let e : Fin (OuterCommutatorTree.nilpotentTree c).arity ↪ Fin (c + 1) :=
    (finCongr (OuterCommutatorTree.arity_nilpotentTree c)).toEmbedding
  have hrange : Set.range e = Set.univ := by
    ext i
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨Fin.cast (OuterCommutatorTree.arity_nilpotentTree c).symm i, by simp [e]⟩
  have hword : (OuterCommutatorTree.nilpotentTree c).toFreeGroupIn e = nilpotentWord c :=
    OuterCommutatorTree.toFreeGroupIn_nilpotentTree c
  rw [← hword, ← hrange]
  exact isOuterCommutatorOn_toFreeGroupIn _ e

/-- Every `FreeGroup.solvableWord d` is an outer commutator word on `Set.univ`. -/
theorem isOuterCommutatorOn_solvableWord (d : ℕ) :
    IsOuterCommutatorOn Set.univ (solvableWord d) := by
  let e : Fin (OuterCommutatorTree.solvableTree d).arity ↪ Fin (2 ^ d) :=
    (finCongr (OuterCommutatorTree.arity_solvableTree d)).toEmbedding
  have hrange : Set.range e = Set.univ := by
    ext i
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨Fin.cast (OuterCommutatorTree.arity_solvableTree d).symm i, by simp [e]⟩
  have hword : (OuterCommutatorTree.solvableTree d).toFreeGroupIn e = solvableWord d :=
    OuterCommutatorTree.toFreeGroupIn_solvableTree d
  rw [← hword, ← hrange]
  exact isOuterCommutatorOn_toFreeGroupIn _ e

end FreeGroup

namespace Group

section WordSubgroupClosure

variable {α G : Type*} [Group G]

/-- Evaluating `Group.wordSubgroup (t.toFreeGroupIn ι)` on normal subgroups (normal on
`Set.range ι`) agrees with `OuterCommutatorTree.evalSubgroup t (N ∘ ι)`. -/
theorem wordSubgroup_eq_evalSubgroup_of_toFreeGroupIn (t : OuterCommutatorTree)
    {ι : Fin t.arity ↪ α} (N : α → Subgroup G) (hN : ∀ a ∈ Set.range ι, (N a).Normal) :
    wordSubgroup (t.toFreeGroupIn ι) (fun a ↦ (N a : Set G)) = t.evalSubgroup (N ∘ ι) := by
  have hne : ∀ a : α, ((N a : Set G)).Nonempty := fun a ↦ ⟨1, (N a).one_mem⟩
  rw [wordSubgroup_def, OuterCommutatorTree.evalSet_eq_wordSubsetValues_comp t ι.injective hne]
  exact (OuterCommutatorTree.evalSubgroup_eq_closure_evalSet t (N ∘ ι)
    fun i ↦ hN (ι i) ⟨i, rfl⟩).symm

/-- For any outer commutator word `w` on `A`, if `S a` is a normal subset for every `a ∈ A` and
nonempty outside `A`, then `w(⟨S_a⟩) = w(S)`. -/
theorem wordSubgroup_closure_eq_of_isOuterCommutatorOn {A : Set α} {w : FreeGroup α}
    (hw : FreeGroup.IsOuterCommutatorOn A w) {S : α → Set G}
    (hS : ∀ a ∈ A, IsNormalSubset (S a)) (hne : ∀ b ∉ A, (S b).Nonempty) :
    wordSubgroup w (fun a ↦ (Subgroup.closure (S a) : Set G)) = wordSubgroup w S := by
  obtain ⟨t, ι, hA, rfl⟩ := FreeGroup.exists_outerCommutatorTree_of_isOuterCommutatorOn hw
  have hN : ∀ a ∈ Set.range ι, (Subgroup.closure (S a)).Normal := fun a ha ↦
    (hS a (hA ▸ ha)).normal_closure
  rw [wordSubgroup_eq_evalSubgroup_of_toFreeGroupIn t (fun a ↦ Subgroup.closure (S a)) hN]
  by_cases hAll : ∀ a ∈ Set.range ι, (S a).Nonempty
  · have hne' : ∀ a : α, (S a).Nonempty := fun a ↦ by
      by_cases ha : a ∈ Set.range ι
      · exact hAll a ha
      · exact hne a (hA ▸ ha)
    rw [wordSubgroup_def,
      OuterCommutatorTree.evalSet_eq_wordSubsetValues_comp t ι.injective hne']
    exact OuterCommutatorTree.evalSubgroup_closure_eq_closure_evalSet t
      fun i ↦ hS (ι i) (hA ▸ ⟨i, rfl⟩)
  · push Not at hAll
    obtain ⟨a, ha, hemp⟩ := hAll
    obtain ⟨i, rfl⟩ := ha
    have hle : t.evalSubgroup ((fun a ↦ Subgroup.closure (S a)) ∘ ι) ≤
        Subgroup.closure (S (ι i)) :=
      OuterCommutatorTree.evalSubgroup_le_component t _ (fun j ↦ hN (ι j) ⟨j, rfl⟩) i
    rw [hemp, Subgroup.closure_empty, le_bot_iff] at hle
    have hvals_empty : wordSubsetValues (t.toFreeGroupIn ι) S = ∅ := by
      ext x
      simp only [mem_wordSubsetValues_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨g, hg, _⟩
      have hmem := hg (ι i)
      rw [hemp] at hmem
      exact hmem
    rw [hle, wordSubgroup_def, hvals_empty, Subgroup.closure_empty]

/-- For an outer commutator word `w` on `Set.univ` and normal subsets `S : α → Set G`,
`w(⟨S_a⟩) = w(S)`. -/
theorem wordSubgroup_closure_eq_of_isOuterCommutatorOn_univ {w : FreeGroup α}
    (hw : FreeGroup.IsOuterCommutatorOn Set.univ w) {S : α → Set G}
    (hS : ∀ a, IsNormalSubset (S a)) :
    wordSubgroup w (fun a ↦ (Subgroup.closure (S a) : Set G)) = wordSubgroup w S :=
  wordSubgroup_closure_eq_of_isOuterCommutatorOn hw (fun a _ ↦ hS a)
    fun _ hb ↦ absurd (Set.mem_univ _) hb

end WordSubgroupClosure

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- `[Nontrivial]` witness for `OuterCommutatorTree.solvableTree 2` on `Equiv.Perm (Fin 4)`:
`solvableTree 2` has arity `4` and height `2`, embeds as `FreeGroup.solvableWord 2`, evaluates
non-trivially on `(⊤, ⊤, ⊤, ⊤)` in `Equiv.Perm (Fin 4)`, and its `evalSet` is absorbed into
`subsetPow` at exponent `2 ^ 2 = 4`. -/
theorem solvableTree_two_perm_fin_four_witness :
    let t := OuterCommutatorTree.solvableTree 2
    let G := Equiv.Perm (Fin 4)
    let S : Fin t.arity → Set G := fun _ ↦ Set.univ
    let N : Fin t.arity → Subgroup G := fun _ ↦ ⊤
    Nontrivial G ∧
      t.arity = 4 ∧
      t.height = 2 ∧
      FreeGroup.IsOuterCommutatorOn Set.univ (FreeGroup.solvableWord 2) ∧
      t.evalSubgroup N ≠ ⊥ ∧
      t.evalSet S ⊆ subsetPow (t.evalSet S) (2 ^ t.height) := by
  intro t G S N
  let s01 : G := Equiv.swap 0 1
  let s12 : G := Equiv.swap 1 2
  let s23 : G := Equiv.swap 2 3
  have hmem_set : ⁅⁅s01, s12⁆, ⁅s12, s23⁆⁆ ∈ t.evalSet S :=
    ⟨⁅s01, s12⁆, ⟨s01, trivial, s12, trivial, rfl⟩,
      ⁅s12, s23⁆, ⟨s12, trivial, s23, trivial, rfl⟩, rfl⟩
  have hmem_sub : ⁅⁅s01, s12⁆, ⁅s12, s23⁆⁆ ∈ t.evalSubgroup N := by
    rw [t.evalSubgroup_eq_closure_evalSet N fun _ ↦ inferInstance]
    exact Subgroup.subset_closure hmem_set
  have hne : ⁅⁅s01, s12⁆, ⁅s12, s23⁆⁆ ≠ 1 := by
    intro h
    have h0 : ⁅⁅s01, s12⁆, ⁅s12, s23⁆⁆ 0 = (1 : G) 0 := congrArg (fun σ : G ↦ σ 0) h
    revert h0
    decide
  have hne_bot : t.evalSubgroup N ≠ ⊥ := fun hbot ↦ by
    rw [hbot] at hmem_sub
    exact hne hmem_sub
  exact ⟨inferInstance, rfl, rfl, FreeGroup.isOuterCommutatorOn_solvableWord 2, hne_bot,
    subset_subsetPow (Nat.one_le_pow _ _ (by norm_num))⟩

/-- `[Nontrivial]` witness for `OuterCommutatorTree.nilpotentTree 2` on `Equiv.Perm (Fin 3)`:
`nilpotentTree 2` has arity `3` and height `2`, embeds as `FreeGroup.nilpotentWord 2`, and
evaluates non-trivially on `(⊤, ⊤, ⊤)` in `Equiv.Perm (Fin 3)`. -/
theorem nilpotentTree_two_perm_fin_three_witness :
    let t := OuterCommutatorTree.nilpotentTree 2
    let G := Equiv.Perm (Fin 3)
    let N : Fin t.arity → Subgroup G := fun _ ↦ ⊤
    Nontrivial G ∧
      t.arity = 3 ∧
      t.height = 2 ∧
      FreeGroup.IsOuterCommutatorOn Set.univ (FreeGroup.nilpotentWord 2) ∧
      t.evalSubgroup N ≠ ⊥ := by
  intro t G N
  let s01 : G := Equiv.swap 0 1
  let s12 : G := Equiv.swap 1 2
  have hmem_set : ⁅⁅s01, s12⁆, s01⁆ ∈ t.evalSet (fun _ ↦ Set.univ) :=
    ⟨⁅s01, s12⁆, ⟨s01, trivial, s12, trivial, rfl⟩, s01, trivial, rfl⟩
  have hmem_sub : ⁅⁅s01, s12⁆, s01⁆ ∈ t.evalSubgroup N := by
    rw [t.evalSubgroup_eq_closure_evalSet N fun _ ↦ inferInstance]
    exact Subgroup.subset_closure hmem_set
  have hne : ⁅⁅s01, s12⁆, s01⁆ ≠ 1 := by
    intro h
    have h0 : ⁅⁅s01, s12⁆, s01⁆ 0 = (1 : G) 0 := congrArg (fun σ : G ↦ σ 0) h
    revert h0
    decide
  have hne_bot : t.evalSubgroup N ≠ ⊥ := fun hbot ↦ by
    rw [hbot] at hmem_sub
    exact hne hmem_sub
  exact ⟨inferInstance, rfl, rfl, FreeGroup.isOuterCommutatorOn_nilpotentWord 2, hne_bot⟩

end Witnesses

end Group

end
