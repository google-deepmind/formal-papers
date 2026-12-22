module

public import PaperLib.Order.Circular.MonotoneCircleMap

import Mathlib.Data.Finset.Sort

/-!
# Basepoint Cuts of Circular Orders and Classification of Finite Circular Orders

Cutting a circularly ordered set $\alpha$ at a chosen basepoint $o \in \alpha$ unrolls $\alpha$
clockwise into a linear order in which $o$ is the minimum element and all remaining elements are
ordered via strict cyclic betweenness `sbtw o a b`. Conversely, both non-strict cyclic betweenness
`btw` and strict cyclic betweenness `sbtw` are reconstructed from the cut linear order by their
three-case cyclic disjunctions. Applying the increasing enumeration of a finite linear order to a
basepoint cut classifies every finite `CircularOrder` up to `CircleOrderEquiv` as `Fin n` equipped
with its canonical circular order.

## Main declarations

- `Order.Circular.cutLT`, `Order.Circular.cutLE`, `Order.Circular.cutLT_iff`,
  `Order.Circular.cutLE_iff`: the strict and non-strict basepoint-cut relations on a
  `CircularOrder` making the basepoint $o$ the minimum element.
- `Order.Circular.BasepointCut`, `Order.Circular.BasepointCut.instLinearOrder`,
  `Order.Circular.BasepointCut.instOrderBot`, `Order.Circular.BasepointCut.equiv`: wrapper carrier
  equipping $\alpha$ with the `LinearOrder` and `OrderBot` induced by cutting at $o$.
- `Order.Circular.sbtw_of_cutLT_trans`, `Order.Circular.sbtw_iff_cutLT`,
  `Order.Circular.btw_iff_cutLE`: bidirectional reconstruction of `sbtw` and `btw` from `cutLT o`
  and `cutLE o`.
- `Order.Circular.preservesCyclicOrder_of_cutLT_mono`,
  `Order.Circular.cutLT_mono_of_preservesCyclicOrder`,
  `Order.Circular.preservesCyclicOrder_iff_strictMono_cut`: characterization of
  `PreservesCyclicOrder` for injective basepoint-preserving maps via strict monotonicity on cuts.
- `Order.Circular.exists_fin_circleOrderEquiv`,
  `Order.Circular.exists_fin_equiv_preservesCyclicOrder`: every finite `CircularOrder` is
  circular-order equivalent to `Fin n` for some $n \in \mathbb{N}$.
- `Order.Circular.fin_sbtw_zero_iff`, `Order.Circular.cutLT_zero_fin_iff`,
  `Order.Circular.cutLE_zero_fin_iff`, `Order.Circular.strictMono_preservesCyclicOrder_fin`,
  `Order.Circular.strictMono_of_preservesCyclicOrder_of_map_zero`: comparison between the canonical
  circular order and standard linear order on `Fin n`.
- `Order.Circular.finFourShift`, `Order.Circular.finFourReflect`: concrete clockwise shift and
  reflection witnesses on `Fin 4`.
-/

namespace Order.Circular

@[expose] public section

section BasepointCutOrder

/-- Wrapper type equipping a circularly ordered type $\alpha$ with the linear order obtained by
cutting $\alpha$ at the basepoint $o \in \alpha$ so that $o$ becomes the minimum element. -/
@[ext]
structure BasepointCut {α : Type*} (o : α) where
  /-- Underlying element of $\alpha$ in the basepoint-cut linear order at $o$. -/
  toVal : α

namespace BasepointCut

variable {α : Type*}

/-- Projection `toVal` of a `BasepointCut` constructor recovers its underlying element. -/
@[simp]
lemma mk_toVal {o : α} (a : α) : (⟨a⟩ : BasepointCut o).toVal = a := rfl

/-- Places an element $a \in \alpha$ into `BasepointCut o`. -/
def ofCut (o a : α) : BasepointCut o := ⟨a⟩

/-- Definitional formula for `BasepointCut.ofCut`. -/
lemma ofCut_def (o a : α) : ofCut o a = ⟨a⟩ := rfl

/-- Unwrapping `BasepointCut.ofCut` via `toVal` recovers the original element. -/
@[simp, grind =]
lemma toVal_ofCut (o a : α) : (ofCut o a).toVal = a := rfl

/-- Wrapping `x.toVal` via `BasepointCut.ofCut` recovers `x`. -/
@[simp, grind =]
lemma ofCut_toVal {o : α} (x : BasepointCut o) : ofCut o x.toVal = x := rfl

/-- Canonical bijection between `BasepointCut o` and the underlying type $\alpha$. -/
def equiv (o : α) : BasepointCut o ≃ α where
  toFun := toVal
  invFun := ofCut o
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional formula for `BasepointCut.equiv`. -/
lemma equiv_def (o : α) : equiv o = ⟨toVal, ofCut o, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Forward application of `BasepointCut.equiv` extracts `toVal`. -/
@[simp, grind =]
lemma equiv_apply {o : α} (x : BasepointCut o) : equiv o x = x.toVal := rfl

/-- Inverse application of `BasepointCut.equiv` wraps an element via `BasepointCut.ofCut`. -/
@[simp, grind =]
lemma equiv_symm_apply (o a : α) : (equiv o).symm a = ofCut o a := rfl

/-- `Finite` instance on `BasepointCut o` when $\alpha$ is finite. -/
instance instFinite [Finite α] (o : α) : Finite (BasepointCut o) :=
  Finite.of_equiv α (equiv o).symm

/-- `Nontrivial` instance on `BasepointCut o` when $\alpha$ is nontrivial. -/
instance instNontrivial [Nontrivial α] {o : α} : Nontrivial (BasepointCut o) :=
  (equiv o).nontrivial

end BasepointCut

variable {α : Type*} [CircularOrder α]

/-- Strict basepoint-cut relation on a `CircularOrder` $\alpha$ at $o \in \alpha$: an element $a$
strictly precedes $b$ in the cut at $o$ when either $a = o \neq b$ or `sbtw o a b`. -/
def cutLT (o a b : α) : Prop :=
  (a = o ∧ b ≠ o) ∨ sbtw o a b

/-- Definitional formula for `cutLT`. -/
lemma cutLT_def (o a b : α) : cutLT o a b = ((a = o ∧ b ≠ o) ∨ sbtw o a b) := rfl

/-- Unfolding characterization of `cutLT`. -/
@[simp, grind =]
lemma cutLT_iff {o a b : α} : cutLT o a b ↔ (a = o ∧ b ≠ o) ∨ sbtw o a b := Iff.rfl

/-- Non-strict basepoint-cut relation on a `CircularOrder` $\alpha$ at $o \in \alpha$: either
$a = b$ or `cutLT o a b`. -/
def cutLE (o a b : α) : Prop :=
  a = b ∨ cutLT o a b

/-- Definitional formula for `cutLE`. -/
lemma cutLE_def (o a b : α) : cutLE o a b = (a = b ∨ cutLT o a b) := rfl

/-- Unfolding characterization of `cutLE`. -/
@[simp, grind =]
lemma cutLE_iff {o a b : α} : cutLE o a b ↔ a = b ∨ cutLT o a b := Iff.rfl

/-- The strict basepoint-cut relation `cutLT o` is irreflexive. -/
theorem cutLT_irrefl (o a : α) : ¬ cutLT o a a := by
  rintro (⟨rfl, hne⟩ | hsbtw)
  · exact hne rfl
  · exact sbtw_irrefl_right hsbtw

/-- No element strictly precedes the basepoint $o$ in `cutLT o`. -/
theorem not_cutLT_basepoint (o a : α) : ¬ cutLT o a o := by
  rintro (⟨_, hne⟩ | hsbtw)
  · exact hne rfl
  · exact sbtw_irrefl_left_right hsbtw

/-- The basepoint $o$ strictly precedes $b$ in `cutLT o` if and only if $b \neq o$. -/
theorem cutLT_basepoint_iff {o b : α} : cutLT o o b ↔ b ≠ o := by
  rw [cutLT_iff]
  refine ⟨?_, fun hb ↦ Or.inl ⟨rfl, hb⟩⟩
  rintro (⟨_, hb⟩ | hsbtw)
  · exact hb
  · exact absurd hsbtw sbtw_irrefl_left

/-- The strict basepoint-cut relation `cutLT o` is asymmetric. -/
theorem cutLT_asymm {o a b : α} (hab : cutLT o a b) : ¬ cutLT o b a := by
  rcases hab with ⟨rfl, _⟩ | hab
  · exact not_cutLT_basepoint a b
  · rintro (⟨rfl, _⟩ | hba)
    · exact sbtw_irrefl_left_right hab
    · exact hab.cyclic_left.not_sbtw hba

/-- The strict basepoint-cut relation `cutLT o` is transitive. -/
theorem cutLT_trans {o a b c : α} (hab : cutLT o a b) (hbc : cutLT o b c) : cutLT o a c := by
  rcases hab with ⟨rfl, hb⟩ | hab
  · rcases hbc with ⟨rfl, _⟩ | hbc
    · exact absurd rfl hb
    · exact Or.inl ⟨rfl, fun hc ↦ sbtw_irrefl_left_right (hc ▸ hbc)⟩
  · rcases hbc with ⟨rfl, _⟩ | hbc
    · exact absurd hab sbtw_irrefl_left_right
    · exact Or.inr (hab.trans_right hbc)

/-- The strict basepoint-cut relation `cutLT o` is trichotomous on $\alpha$. -/
theorem cutLT_trichotomous (o a b : α) : cutLT o a b ∨ a = b ∨ cutLT o b a := by
  rcases eq_or_ne a b with rfl | hab
  · exact Or.inr (Or.inl rfl)
  rcases eq_or_ne a o with rfl | hao
  · exact Or.inl (cutLT_basepoint_iff.mpr hab.symm)
  rcases eq_or_ne b o with rfl | hbo
  · exact Or.inr (Or.inr (cutLT_basepoint_iff.mpr hao))
  rcases btw_total o a b with hoab | hboa
  · exact Or.inl (Or.inr (sbtw_iff_btw_and_ne.mpr ⟨hoab, hao.symm, hab, hbo⟩))
  · exact Or.inr (Or.inr (Or.inr (sbtw_iff_btw_and_ne.mpr
      ⟨hboa.cyclic_right, hbo.symm, hab.symm, hao⟩)))

/-- The non-strict basepoint-cut relation `cutLE o` is reflexive. -/
theorem cutLE_refl (o a : α) : cutLE o a a :=
  Or.inl rfl

/-- The basepoint $o$ is less than or equal to every element of $\alpha$ under `cutLE o`. -/
theorem cutLE_basepoint (o a : α) : cutLE o o a := by
  rcases eq_or_ne o a with rfl | hne
  · exact Or.inl rfl
  · exact Or.inr (cutLT_basepoint_iff.mpr hne.symm)

/-- The non-strict basepoint-cut relation `cutLE o` is antisymmetric. -/
theorem cutLE_antisymm {o a b : α} (hab : cutLE o a b) (hba : cutLE o b a) : a = b := by
  rcases hab with rfl | hab
  · rfl
  rcases hba with rfl | hba
  · rfl
  exact absurd hba (cutLT_asymm hab)

/-- The non-strict basepoint-cut relation `cutLE o` is transitive. -/
theorem cutLE_trans {o a b c : α} (hab : cutLE o a b) (hbc : cutLE o b c) : cutLE o a c := by
  rcases hab with rfl | hab
  · exact hbc
  rcases hbc with rfl | hbc
  · exact Or.inr hab
  exact Or.inr (cutLT_trans hab hbc)

/-- The non-strict basepoint-cut relation `cutLE o` is total on $\alpha$. -/
theorem cutLE_total (o a b : α) : cutLE o a b ∨ cutLE o b a := by
  rcases cutLT_trichotomous o a b with hab | rfl | hba
  · exact Or.inl (Or.inr hab)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inr hba)

/-- Compatibility between `cutLT o` and `cutLE o`: strict inequality holds iff `cutLE o a b` and
`¬ cutLE o b a`. -/
theorem cutLT_iff_cutLE_and_not_cutLE {o a b : α} :
    cutLT o a b ↔ cutLE o a b ∧ ¬ cutLE o b a := by
  refine ⟨fun hab ↦ ⟨Or.inr hab, ?_⟩, fun ⟨hab, hnot⟩ ↦ ?_⟩
  · rintro (rfl | hba)
    · exact cutLT_irrefl o b hab
    · exact cutLT_asymm hab hba
  · rcases hab with rfl | hab
    · exact absurd (cutLE_refl o a) hnot
    · exact hab

/-- Negation of `cutLE o a b` is equivalent to `cutLT o b a`. -/
lemma not_cutLE_iff_cutLT {o a b : α} : ¬ cutLE o a b ↔ cutLT o b a := by
  refine ⟨fun hnot ↦ ?_, fun hba hab ↦ (cutLT_iff_cutLE_and_not_cutLE.mp hba).2 hab⟩
  rcases cutLE_total o a b with hab | hba
  · exact absurd hab hnot
  · exact cutLT_iff_cutLE_and_not_cutLE.mpr ⟨hba, hnot⟩

/-- Negation of `cutLT o a b` is equivalent to `cutLE o b a`. -/
lemma not_cutLT_iff_cutLE {o a b : α} : ¬ cutLT o a b ↔ cutLE o b a := by
  rw [← not_cutLE_iff_cutLT, Classical.not_not]

/-- For any element $b \neq o$, non-strict inequality `cutLE o a b` in the cut at $o$ coincides
with clockwise cyclic betweenness `btw o a b`. -/
theorem cutLE_iff_btw {o a b : α} (hb : b ≠ o) : cutLE o a b ↔ btw o a b := by
  refine ⟨?_, fun hbtw ↦ ?_⟩
  · rintro (rfl | ⟨rfl, _⟩ | hsbtw)
    · exact btw_refl_right o a
    · exact btw_refl_left a b
    · exact hsbtw.btw
  · rcases eq_or_ne a b with rfl | hab
    · exact Or.inl rfl
    rcases eq_or_ne a o with rfl | hao
    · exact Or.inr (cutLT_basepoint_iff.mpr hb)
    exact Or.inr (Or.inr (sbtw_iff_btw_and_ne.mpr ⟨hbtw, hao.symm, hab, hb⟩))

namespace BasepointCut

/-- `LinearOrder` on `BasepointCut o` induced by cutting the circular order on $\alpha$ at the
basepoint $o$. -/
noncomputable instance instLinearOrder (o : α) : LinearOrder (BasepointCut o) where
  le x y := cutLE o x.toVal y.toVal
  lt x y := cutLT o x.toVal y.toVal
  le_refl x := cutLE_refl o x.toVal
  le_trans x y z := cutLE_trans (o := o) (a := x.toVal) (b := y.toVal) (c := z.toVal)
  lt_iff_le_not_ge x y := cutLT_iff_cutLE_and_not_cutLE (o := o) (a := x.toVal) (b := y.toVal)
  le_antisymm _ _ hxy hyx := BasepointCut.ext (cutLE_antisymm hxy hyx)
  le_total x y := cutLE_total o x.toVal y.toVal
  toDecidableLE _ _ := Classical.propDecidable _
  toDecidableLT _ _ := Classical.propDecidable _
  toDecidableEq _ _ := Classical.propDecidable _

/-- Characterization of `≤` on `BasepointCut o` in terms of `cutLE o`. -/
lemma le_def {o : α} {x y : BasepointCut o} : x ≤ y ↔ cutLE o x.toVal y.toVal := Iff.rfl

/-- Characterization of `<` on `BasepointCut o` in terms of `cutLT o`. -/
lemma lt_def {o : α} {x y : BasepointCut o} : x < y ↔ cutLT o x.toVal y.toVal := Iff.rfl

/-- Order comparison on `BasepointCut.ofCut o` reduces to `cutLE o`. -/
@[simp, grind =]
lemma ofCut_le_ofCut {o a b : α} : ofCut o a ≤ ofCut o b ↔ cutLE o a b := Iff.rfl

/-- Strict order comparison on `BasepointCut.ofCut o` reduces to `cutLT o`. -/
@[simp, grind =]
lemma ofCut_lt_ofCut {o a b : α} : ofCut o a < ofCut o b ↔ cutLT o a b := Iff.rfl

/-- `OrderBot` structure on `BasepointCut o`, making `ofCut o o` the minimum element. -/
instance instOrderBot (o : α) : OrderBot (BasepointCut o) where
  bot := ofCut o o
  bot_le x := cutLE_basepoint o x.toVal

/-- The bottom element of `BasepointCut o` is `ofCut o o`. -/
lemma bot_def (o : α) : (⊥ : BasepointCut o) = ofCut o o := rfl

/-- The underlying element of the bottom element `⊥ : BasepointCut o` is the basepoint `o`. -/
@[simp, grind =]
lemma toVal_bot (o : α) : (⊥ : BasepointCut o).toVal = o := rfl

end BasepointCut

end BasepointCutOrder

section CyclicReconstruction

variable {α β : Type*} [CircularOrder α] [CircularOrder β]

/-- Two consecutive strict inequalities `cutLT o x y` and `cutLT o y z` in a basepoint cut imply
strict cyclic betweenness `sbtw x y z`. -/
theorem sbtw_of_cutLT_trans {o x y z : α} (hxy : cutLT o x y) (hyz : cutLT o y z) :
    sbtw x y z := by
  have hyo : y ≠ o := fun hy ↦ not_cutLT_basepoint o x (hy ▸ hxy)
  have hyz_sbtw : sbtw o y z := hyz.resolve_left fun h ↦ hyo h.1
  rcases hxy with ⟨rfl, _⟩ | hxy_sbtw
  · exact hyz_sbtw
  · exact (hyz_sbtw.cyclic_right.trans_left hxy_sbtw).cyclic_left

/-- Bidirectional reconstruction of strict cyclic betweenness `sbtw x y z` from the strict
basepoint-cut order `cutLT o` at any basepoint $o \in \alpha$. -/
theorem sbtw_iff_cutLT (o x y z : α) :
    sbtw x y z ↔
      (cutLT o x y ∧ cutLT o y z) ∨
      (cutLT o y z ∧ cutLT o z x) ∨
      (cutLT o z x ∧ cutLT o x y) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hxy_ne : x ≠ y := ne_left_of_sbtw h
    have hyz_ne : y ≠ z := ne_right_of_sbtw h
    have hzx_ne : z ≠ x := (ne_endpoints_of_sbtw h).symm
    rcases cutLT_trichotomous o x y with hxy | h_eq | hyx
    · rcases cutLT_trichotomous o y z with hyz | h_eq | hzy
      · exact Or.inl ⟨hxy, hyz⟩
      · exact absurd h_eq hyz_ne
      · rcases cutLT_trichotomous o z x with hzx | h_eq | hxz
        · exact Or.inr (Or.inr ⟨hzx, hxy⟩)
        · exact absurd h_eq hzx_ne
        · exact absurd (sbtw_of_cutLT_trans hxz hzy).cyclic_left h.not_sbtw
    · exact absurd h_eq hxy_ne
    · rcases cutLT_trichotomous o y z with hyz | h_eq | hzy
      · rcases cutLT_trichotomous o z x with hzx | h_eq | hxz
        · exact Or.inr (Or.inl ⟨hyz, hzx⟩)
        · exact absurd h_eq hzx_ne
        · exact absurd (sbtw_of_cutLT_trans hyx hxz).cyclic_right h.not_sbtw
      · exact absurd h_eq hyz_ne
      · exact absurd (sbtw_of_cutLT_trans hzy hyx) h.not_sbtw
  · rintro (⟨hxy, hyz⟩ | ⟨hyz, hzx⟩ | ⟨hzx, hxy⟩)
    · exact sbtw_of_cutLT_trans hxy hyz
    · exact (sbtw_of_cutLT_trans hyz hzx).cyclic_right
    · exact (sbtw_of_cutLT_trans hzx hxy).cyclic_left

/-- Bidirectional reconstruction of non-strict cyclic betweenness `btw x y z` from the non-strict
basepoint-cut order `cutLE o` at any basepoint $o \in \alpha$. -/
theorem btw_iff_cutLE (o x y z : α) :
    btw x y z ↔
      (cutLE o x y ∧ cutLE o y z) ∨
      (cutLE o y z ∧ cutLE o z x) ∨
      (cutLE o z x ∧ cutLE o x y) := by
  rw [btw_iff_not_sbtw, sbtw_iff_cutLT o z y x]
  simp only [not_or, not_and_or, not_cutLT_iff_cutLE]
  tauto

/-- Any map $f : \alpha \to \beta$ between circular orders that is strictly monotone from `cutLT o`
to `cutLT o'` (for chosen basepoints $o \in \alpha$ and $o' \in \beta$) preserves the cyclic
order. -/
theorem preservesCyclicOrder_of_cutLT_mono {o : α} {o' : β} {f : α → β}
    (hmono : ∀ ⦃a b : α⦄, cutLT o a b → cutLT o' (f a) (f b)) :
    PreservesCyclicOrder f := by
  have hle : ∀ ⦃a b : α⦄, cutLE o a b → cutLE o' (f a) (f b) := by
    rintro a b (rfl | hab)
    · exact cutLE_refl o' (f a)
    · exact Or.inr (hmono hab)
  rw [preservesCyclicOrder_iff]
  intro x y z hxyz
  rw [btw_iff_cutLE o x y z] at hxyz
  rw [btw_iff_cutLE o' (f x) (f y) (f z)]
  rcases hxyz with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hle h1, hle h2⟩
  · exact Or.inr (Or.inl ⟨hle h1, hle h2⟩)
  · exact Or.inr (Or.inr ⟨hle h1, hle h2⟩)

/-- An injective cyclic-order-preserving map $f : \alpha \to \beta$ sending $f(o) = o'$ is strictly
monotone from `cutLT o` to `cutLT o'`. -/
theorem cutLT_mono_of_preservesCyclicOrder {o : α} {o' : β} {f : α → β}
    (hf : PreservesCyclicOrder f) (hinj : Function.Injective f) (ho : f o = o')
    {a b : α} (hab : cutLT o a b) : cutLT o' (f a) (f b) := by
  have hne : ∀ {x y : α}, x ≠ y → f x ≠ f y := fun h hfeq ↦ h (hinj hfeq)
  rcases hab with ⟨rfl, hb⟩ | hsbtw
  · exact Or.inl ⟨ho, ho ▸ hne hb⟩
  · refine Or.inr ?_
    rw [← ho]
    rw [sbtw_iff_btw_and_ne] at hsbtw ⊢
    exact ⟨preservesCyclicOrder_iff.mp hf hsbtw.1, hne hsbtw.2.1, hne hsbtw.2.2.1, hne hsbtw.2.2.2⟩

/-- For an injective map $f : \alpha \to \beta$ sending $f(o) = o'$, `PreservesCyclicOrder f` holds
if and only if $f$ is strictly monotone from `BasepointCut o` into `BasepointCut o'`. -/
theorem preservesCyclicOrder_iff_strictMono_cut {o : α} {o' : β} {f : α → β}
    (hinj : Function.Injective f) (ho : f o = o') :
    PreservesCyclicOrder f ↔
      StrictMono (fun x : BasepointCut o ↦ BasepointCut.ofCut o' (f x.toVal)) := by
  refine ⟨fun hf x y hxy ↦ ?_, fun hmono ↦ ?_⟩
  · rw [BasepointCut.ofCut_lt_ofCut]
    exact cutLT_mono_of_preservesCyclicOrder hf hinj ho hxy
  · exact preservesCyclicOrder_of_cutLT_mono (o := o) (o' := o') fun a b hab ↦
      hmono (a := BasepointCut.ofCut o a) (b := BasepointCut.ofCut o b) hab

end CyclicReconstruction

section FiniteClassification

/-- On `Fin n` with its canonical cyclic order (`[NeZero n]`), strict cyclic betweenness
`sbtw 0 i j` between two nonzero indices $i, j$ holds if and only if $i < j$ in the standard
linear order on `Fin n`. -/
theorem fin_sbtw_zero_iff {n : ℕ} [NeZero n] {i j : Fin n} (hi : i.val ≠ 0) (hj : j.val ≠ 0) :
    sbtw (0 : Fin n) i j ↔ i < j := by
  have h0i : (0 : Fin n) < i := by
    rw [Fin.lt_def, Fin.val_zero n]
    exact Nat.pos_of_ne_zero hi
  have h0j : (0 : Fin n) < j := by
    rw [Fin.lt_def, Fin.val_zero n]
    exact Nat.pos_of_ne_zero hj
  rw [Fin.sbtw_iff]
  refine ⟨?_, fun hij ↦ Or.inl ⟨h0i, hij⟩⟩
  rintro (⟨_, hij⟩ | ⟨_, hj0⟩ | ⟨hj0, _⟩)
  · exact hij
  · exact absurd hj0 (not_lt_of_gt h0j)
  · exact absurd hj0 (not_lt_of_gt h0j)

/-- For any $n \ge 1$ (`[NeZero n]`) and any $i, j \in \mathrm{Fin}\,n$, the basepoint-cut strict
order `cutLT 0 i j` coincides with the standard strict order `i < j` on `Fin n`. -/
theorem cutLT_zero_fin_iff {n : ℕ} [NeZero n] {i j : Fin n} :
    cutLT (0 : Fin n) i j ↔ i < j := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [cutLT_basepoint_iff]
    refine ⟨fun hj ↦ ?_, ne_of_gt⟩
    exact Nat.pos_of_ne_zero fun hval ↦ hj (Fin.ext (hval.trans (Fin.val_zero n).symm))
  · rcases eq_or_ne j 0 with rfl | hj
    · exact ⟨fun h ↦ absurd h (not_cutLT_basepoint 0 i),
        fun hi0 ↦ absurd hi0 (not_lt_of_ge (Fin.zero_le i))⟩
    · have hi' : i.val ≠ 0 := fun hval ↦ hi (Fin.ext (hval.trans (Fin.val_zero n).symm))
      have hj' : j.val ≠ 0 := fun hval ↦ hj (Fin.ext (hval.trans (Fin.val_zero n).symm))
      rw [cutLT_iff, fin_sbtw_zero_iff hi' hj']
      exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd h1.1 hi) id, Or.inr⟩

/-- For any $n \ge 1$ (`[NeZero n]`) and any $i, j \in \mathrm{Fin}\,n$, the basepoint-cut
non-strict order `cutLE 0 i j` coincides with the standard non-strict order `i ≤ j` on `Fin n`. -/
theorem cutLE_zero_fin_iff {n : ℕ} [NeZero n] {i j : Fin n} :
    cutLE (0 : Fin n) i j ↔ i ≤ j := by
  rw [cutLE_iff, cutLT_zero_fin_iff, le_iff_eq_or_lt]

/-- Every strictly monotone map $f : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$ preserves the canonical
cyclic order. -/
theorem strictMono_preservesCyclicOrder_fin {m n : ℕ} {f : Fin m → Fin n}
    (hf : StrictMono f) : PreservesCyclicOrder f := by
  rw [preservesCyclicOrder_iff]
  intro a b c habc
  have hmono : Monotone f := hf.monotone
  rw [Fin.btw_iff] at habc ⊢
  rcases habc with ⟨hab, hbc⟩ | ⟨hbc, hca⟩ | ⟨hca, hab⟩
  · exact Or.inl ⟨hmono hab, hmono hbc⟩
  · exact Or.inr (Or.inl ⟨hmono hbc, hmono hca⟩)
  · exact Or.inr (Or.inr ⟨hmono hca, hmono hab⟩)

/-- Any injective cyclic-order-preserving map $f : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$ (with
`[NeZero m]` and `[NeZero n]`) sending $f(0) = 0$ is strictly monotone with respect to the
standard linear orders on `Fin m` and `Fin n`. -/
theorem strictMono_of_preservesCyclicOrder_of_map_zero {m n : ℕ} [NeZero m] [NeZero n]
    {f : Fin m → Fin n} (hf : PreservesCyclicOrder f) (hinj : Function.Injective f)
    (h0 : f 0 = 0) : StrictMono f := by
  intro i j hij
  rw [← cutLT_zero_fin_iff] at hij ⊢
  exact cutLT_mono_of_preservesCyclicOrder hf hinj h0 hij

/-- Every finite `CircularOrder` $V$ admits a `CircleOrderEquiv` to `Fin n` for some
$n \in \mathbb{N}$ equipped with its canonical cyclic order. -/
theorem exists_fin_circleOrderEquiv (V : Type*) [Finite V] [CircularOrder V] :
    ∃ n : ℕ, Nonempty (CircleOrderEquiv V (Fin n)) := by
  rcases isEmpty_or_nonempty V with hEmpty | ⟨⟨o⟩⟩
  · refine ⟨0, ⟨{ toEquiv := Equiv.equivOfIsEmpty V (Fin 0), map_btw' := ?_ }⟩⟩
    intro a
    exact hEmpty.elim a
  · cases nonempty_fintype (BasepointCut o)
    let iso : Fin (Fintype.card (BasepointCut o)) ≃o BasepointCut o :=
      Fintype.orderIsoFinOfCardEq (BasepointCut o) rfl
    let e : V ≃ Fin (Fintype.card (BasepointCut o)) :=
      (BasepointCut.equiv o).symm.trans iso.symm.toEquiv
    have he_inv : PreservesCyclicOrder e.symm := by
      rw [preservesCyclicOrder_iff]
      intro i j k hijk
      rw [Fin.btw_iff] at hijk
      rw [btw_iff_cutLE o (e.symm i) (e.symm j) (e.symm k)]
      have hle : ∀ {x y : Fin (Fintype.card (BasepointCut o))},
          x ≤ y → cutLE o (e.symm x) (e.symm y) := fun hxy ↦ iso.monotone hxy
      rcases hijk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hle h1, hle h2⟩
      · exact Or.inr (Or.inl ⟨hle h1, hle h2⟩)
      · exact Or.inr (Or.inr ⟨hle h1, hle h2⟩)
    have he : PreservesCyclicOrder e :=
      PreservesCyclicOrder.symm_of_equiv (e := e.symm) he_inv
    exact ⟨Fintype.card (BasepointCut o), ⟨⟨e, fun h ↦ preservesCyclicOrder_iff.mp he h⟩⟩⟩

/-- Every finite `CircularOrder` $V$ admits a bijection $e : V \simeq \mathrm{Fin}\,n$ whose
forward and inverse maps both satisfy `PreservesCyclicOrder`. -/
theorem exists_fin_equiv_preservesCyclicOrder (V : Type*) [Finite V] [CircularOrder V] :
    ∃ (n : ℕ) (e : V ≃ Fin n), PreservesCyclicOrder e ∧ PreservesCyclicOrder e.symm := by
  obtain ⟨n, ⟨E⟩⟩ := exists_fin_circleOrderEquiv V
  exact ⟨n, E.toEquiv, E.preservesCyclicOrder,
    PreservesCyclicOrder.symm_of_equiv E.preservesCyclicOrder⟩

end FiniteClassification

section NonVacuityWitnesses

attribute [local instance] decidableBtwFin decidableSbtwFin

@[instance_reducible]
private def decidableCutLTFin {n : ℕ} (o a b : Fin n) : Decidable (cutLT o a b) :=
  decidable_of_iff ((a = o ∧ b ≠ o) ∨ sbtw o a b) cutLT_iff.symm

attribute [local instance] decidableCutLTFin

@[instance_reducible]
private def decidableCutLEFin {n : ℕ} (o a b : Fin n) : Decidable (cutLE o a b) :=
  decidable_of_iff (a = b ∨ cutLT o a b) cutLE_iff.symm

attribute [local instance] decidableCutLEFin

/-- Clockwise unit shift $i \mapsto i + 1$ on `Fin 4`. -/
def finFourShift (i : Fin 4) : Fin 4 := i + 1

/-- Definitional unfolding of `finFourShift`. -/
lemma finFourShift_def : finFourShift = fun i : Fin 4 ↦ i + 1 := rfl

/-- Evaluating `finFourShift` adds `1` modulo `4`. -/
@[simp, grind =]
lemma finFourShift_apply (i : Fin 4) : finFourShift i = i + 1 := rfl

/-- The clockwise shift on `Fin 4` preserves the canonical cyclic order. -/
theorem preservesCyclicOrder_finFourShift : PreservesCyclicOrder finFourShift := by
  simp only [preservesCyclicOrder_iff]; decide

/-- The clockwise shift on `Fin 4` is not strictly monotone in the standard linear order, because
$2 < 3$ while $2 + 1 = 3 \not< 0 = 3 + 1$. -/
theorem not_strictMono_finFourShift : ¬ StrictMono finFourShift := by
  intro hmono
  have hlt : finFourShift 2 < finFourShift 3 := hmono (by decide : (2 : Fin 4) < 3)
  revert hlt; decide

/-- Orientation-reversing reflection $i \mapsto -i$ on `Fin 4`. -/
def finFourReflect (i : Fin 4) : Fin 4 := -i

/-- Definitional unfolding of `finFourReflect`. -/
lemma finFourReflect_def : finFourReflect = fun i : Fin 4 ↦ -i := rfl

/-- Evaluating `finFourReflect` negates modulo `4`. -/
@[simp, grind =]
lemma finFourReflect_apply (i : Fin 4) : finFourReflect i = -i := rfl

/-- The orientation-reversing reflection $i \mapsto -i$ on `Fin 4` does not preserve the canonical
cyclic order. -/
theorem not_preservesCyclicOrder_finFourReflect : ¬ PreservesCyclicOrder finFourReflect := by
  simp only [preservesCyclicOrder_iff]; decide

/-- Positive `[Nontrivial]` witness for `cutLT` on `Fin 4` at the non-zero basepoint $o = 2$,
exhibiting wrap-around $3 <_2 1$. -/
theorem cutLT_finFour_two_three_one : cutLT (2 : Fin 4) 3 1 := by
  decide

/-- Negative `[Nontrivial]` witness for `cutLT` on `Fin 4` at the non-zero basepoint $o = 2$:
$\neg (1 <_2 3)$. -/
theorem not_cutLT_finFour_two_one_three : ¬ cutLT (2 : Fin 4) 1 3 := by
  decide

/-- Positive `[Nontrivial]` witness for `cutLE` on distinct elements of `Fin 4` at basepoint
$o = 2$: $2 \le_2 0$. -/
theorem cutLE_finFour_two_two_zero : cutLE (2 : Fin 4) 2 0 := by
  decide

/-- Negative `[Nontrivial]` witness for `cutLE` on `Fin 4` at basepoint $o = 2$:
$\neg (0 \le_2 2)$. -/
theorem not_cutLE_finFour_two_zero_two : ¬ cutLE (2 : Fin 4) 0 2 := by
  decide

/-- Wrap-around witness in the induced `LinearOrder` on `BasepointCut (2 : Fin 4)`:
`ofCut 2 3 < ofCut 2 1`. -/
theorem ofCut_lt_finFour_two_three_one :
    BasepointCut.ofCut (2 : Fin 4) 3 < BasepointCut.ofCut (2 : Fin 4) 1 := by
  rw [BasepointCut.ofCut_lt_ofCut]; decide

end NonVacuityWitnesses

end

end Order.Circular
