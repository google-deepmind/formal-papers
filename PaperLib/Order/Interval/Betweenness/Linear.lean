module

public import PaperLib.Order.Interval.Betweenness.Defs

import Mathlib.Data.Finset.Sort

/-!
# Huntington's Linear-Order Representation Theorem for Strict Betweenness

Unoriented strict-order betweenness induced by a binary relation, Huntington--Kline and Huntington's
representation theorem characterizing abstract betweenness relations on arbitrary types via strict
linear orders (unique up to global orientation reversal), finite classification up to ternary
relation isomorphism as `Fin (Nat.card V)`, and Huntington's four-point splitting characterizations
via Postulate **9** for both betweenness relations and strict cycle orders.

## Main declarations

- `Order.Betweenness.strictOrderBetweenness`, `Order.Betweenness.strictOrderBetweenness_flip`,
  `OrderIso.relIsoStrictOrderBetweenness`: unoriented strict-order betweenness induced by a binary
  relation, invariance under `flip`, and functorial transport along order isomorphisms.
- `Order.Betweenness.isBetweenness_strictOrderBetweenness`,
  `Order.Betweenness.IsBetweenness.exists_linearOrder_of_ne`,
  `Order.Betweenness.IsBetweenness.exists_linearOrder`,
  `Order.Betweenness.isBetweenness_iff_exists_linearOrder`: Huntington--Kline linear-order
  representation theorem on arbitrary types via basepoint-ray decomposition.
- `Order.Betweenness.strictOrderBetweenness_lt_eq_of_lt`,
  `Order.Betweenness.strictOrderBetweenness_le_eq_of_lt`,
  `Order.Betweenness.strictOrderBetweenness_lt_eq_or_eq_flip`,
  `Order.Betweenness.strictOrderBetweenness_le_eq_or_eq_flip`: uniqueness of the representing
  linear order given one oriented pair and global orientation dichotomy.
- `Order.Betweenness.IsBetweenness.exists_fin_relIso`,
  `Order.Betweenness.isBetweenness_iff_nonempty_fin_relIso`: classification of finite betweenness
  relations up to `RelIso` as `strictOrderBetweenness (· < ·)` on `Fin (Nat.card V)`.
- `Order.Betweenness.IsBetweenness.isPointSplit`,
  `Order.Betweenness.isBetweenness_iff_isPointSplit`,
  `Order.Betweenness.isStrictCycleOrder_iff_isPointSplit`: Huntington's Postulate **9**
  characterizations of betweenness relations and strict cycle orders.

## References

* Guillermo Gamboa Quintero, Martín Matamala, Juan Pablo Peña, *A characterization of locally
  ordered ternary relations in terms of digraphs*, arXiv:2509.11956 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Order.Betweenness

section StrictOrderBetweenness

/-- Strict-order betweenness $\mathcal{B}_<$ induced by a binary relation `lt` on $V$: $b$ lies
strictly between $a$ and $c$ when either `lt a b ∧ lt b c` or `lt c b ∧ lt b a`. -/
def strictOrderBetweenness {V : Type*} (lt : V → V → Prop) (a b c : V) : Prop :=
  (lt a b ∧ lt b c) ∨ (lt c b ∧ lt b a)

lemma strictOrderBetweenness_def {V : Type*} (lt : V → V → Prop) :
    strictOrderBetweenness lt = fun a b c ↦ (lt a b ∧ lt b c) ∨ (lt c b ∧ lt b a) := rfl

@[simp, grind =]
lemma strictOrderBetweenness_iff {V : Type*} {lt : V → V → Prop} {a b c : V} :
    strictOrderBetweenness lt a b c ↔ (lt a b ∧ lt b c) ∨ (lt c b ∧ lt b a) := Iff.rfl

/-- Reversing a binary relation via `flip` leaves `strictOrderBetweenness` unchanged. -/
@[simp]
theorem strictOrderBetweenness_flip {V : Type*} (lt : V → V → Prop) :
    strictOrderBetweenness (flip lt) = strictOrderBetweenness lt := by
  ext a b c
  simp only [strictOrderBetweenness_iff, flip, and_comm, or_comm]

/-- For every binary relation `lt`, `strictOrderBetweenness lt` satisfies endpoint symmetry
(`IsSymmetricEnds`). -/
theorem isSymmetricEnds_strictOrderBetweenness {V : Type*} (lt : V → V → Prop) :
    IsSymmetricEnds (strictOrderBetweenness lt) :=
  fun _ _ _ h ↦ h.symm

end StrictOrderBetweenness

end Order.Betweenness

namespace OrderIso

/-- An order isomorphism `e : V ≃o W` between preorders induces a ternary relation isomorphism
between their strict-order betweenness relations. -/
def relIsoStrictOrderBetweenness {V W : Type*} [Preorder V] [Preorder W]
    (e : V ≃o W) :
    Order.Betweenness.RelIso (Order.Betweenness.strictOrderBetweenness (V := V) (· < ·))
      (Order.Betweenness.strictOrderBetweenness (V := W) (· < ·)) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    simp only [Order.Betweenness.strictOrderBetweenness_iff, OrderIso.coe_toEquiv,
      OrderIso.lt_iff_lt, implies_true]

lemma relIsoStrictOrderBetweenness_def {V W : Type*} [Preorder V] [Preorder W]
    (e : V ≃o W) : e.relIsoStrictOrderBetweenness.toEquiv = e.toEquiv := rfl

@[simp, grind =]
lemma relIsoStrictOrderBetweenness_apply {V W : Type*} [Preorder V] [Preorder W]
    (e : V ≃o W) (x : V) : e.relIsoStrictOrderBetweenness x = e x := rfl

@[simp]
lemma relIsoStrictOrderBetweenness_symm {V W : Type*} [Preorder V] [Preorder W]
    (e : V ≃o W) :
    e.relIsoStrictOrderBetweenness.symm = e.symm.relIsoStrictOrderBetweenness := rfl

@[simp]
lemma relIsoStrictOrderBetweenness_refl (V : Type*) [Preorder V] :
    (OrderIso.refl V).relIsoStrictOrderBetweenness =
      Order.Betweenness.RelIso.refl
        (Order.Betweenness.strictOrderBetweenness (V := V) (· < ·)) := rfl

@[simp]
lemma relIsoStrictOrderBetweenness_trans {U V W : Type*} [Preorder U]
    [Preorder V] [Preorder W] (e₁ : U ≃o V) (e₂ : V ≃o W) :
    (e₁.trans e₂).relIsoStrictOrderBetweenness =
      e₁.relIsoStrictOrderBetweenness.trans e₂.relIsoStrictOrderBetweenness := rfl

end OrderIso

namespace Order.Betweenness

section LinearRepresentation

/-- On any `LinearOrder`, `strictOrderBetweenness (· < ·)` is a Huntington--Kline betweenness. -/
theorem isBetweenness_strictOrderBetweenness {V : Type*} [LinearOrder V] :
    IsBetweenness (strictOrderBetweenness (V := V) (· < ·)) := by
  refine ⟨isSymmetricEnds_strictOrderBetweenness _, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c hab hbc hac
    rcases lt_or_gt_of_ne hab with hab' | hba'
    · rcases lt_or_gt_of_ne hbc with hbc' | hcb'
      · exact Or.inl (Or.inl ⟨hab', hbc'⟩)
      · rcases lt_or_gt_of_ne hac with hac' | hca'
        · exact Or.inr (Or.inl (Or.inl ⟨hac', hcb'⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨hca', hab'⟩)))))
    · rcases lt_or_gt_of_ne hbc with hbc' | hcb'
      · rcases lt_or_gt_of_ne hac with hac' | hca'
        · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hba', hac'⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨hbc', hca'⟩))))
      · exact Or.inl (Or.inr ⟨hcb', hba'⟩)
  · rintro a b c (⟨hab, hbc⟩ | ⟨hcb, hba⟩) (⟨hac, hcb'⟩ | ⟨hbc', hca⟩)
    · exact lt_asymm hbc hcb'
    · exact lt_asymm (hab.trans hbc) hca
    · exact lt_asymm (hcb.trans hba) hac
    · exact lt_asymm hcb hbc'
  · rintro a b c (⟨hab, hbc⟩ | ⟨hcb, hba⟩)
    · exact ⟨hab.ne, hbc.ne, (hab.trans hbc).ne⟩
    · exact ⟨hba.ne', hcb.ne', (hcb.trans hba).ne'⟩
  · rintro a b c x (⟨hab, hbc⟩ | ⟨hcb, hba⟩) (⟨hbc', hcx⟩ | ⟨hxc, hcb'⟩)
    · exact Or.inl ⟨hab, hbc.trans hcx⟩
    · exact (lt_asymm hbc hcb').elim
    · exact (lt_asymm hcb hbc').elim
    · exact Or.inr ⟨hxc.trans hcb, hba⟩
  · rintro a b c x (⟨hab, hbc⟩ | ⟨hcb, hba⟩) (⟨hbx, _⟩ | ⟨hcx, hxb⟩)
    · exact Or.inl ⟨hab, hbx⟩
    · exact (lt_asymm hbc (hcx.trans hxb)).elim
    · exact (lt_asymm hcb (hbx.trans ‹_›)).elim
    · exact Or.inr ⟨hxb, hba⟩

private def leftRay {V : Type*} (r : V → V → V → Prop) (p q x : V) : Prop :=
  r x p q

private def rightRay {V : Type*} (r : V → V → V → Prop) (p q x : V) : Prop :=
  r p x q ∨ x = q ∨ r p q x

private lemma ray_cover {V : Type*} {r : V → V → V → Prop} (hr : IsBetweenness r) {p q : V}
    (hpq : p ≠ q) (x : V) : leftRay r p q x ∨ x = p ∨ rightRay r p q x := by
  have hx := mem_line_iff.mp (hr.isPreBetweenness.hasUniqueLine.mem_line hpq x)
  dsimp only [leftRay, rightRay]
  tauto

private lemma not_leftRay_self {V : Type*} {r : V → V → V → Prop} (hr : IsBetweenness r)
    {p q : V} : ¬ leftRay r p q p :=
  hr.isStrictTriple.not_self_left

private lemma not_rightRay_self {V : Type*} {r : V → V → V → Prop} (hr : IsBetweenness r)
    {p q : V} (hpq : p ≠ q) : ¬ rightRay r p q p := by
  rintro (h | h | h)
  · exact hr.isStrictTriple.not_self_left h
  · exact hpq h
  · exact hr.isStrictTriple.not_self_ends h

private lemma not_leftRay_and_rightRay {V : Type*} {r : V → V → V → Prop} (hr : IsBetweenness r)
    {p q x : V} (hxL : leftRay r p q x) : ¬ rightRay r p q x := by
  rintro (hpxq | rfl | hpqx)
  · exact hr.isPreBetweenness.isLeftAsymm hxL hpxq
  · exact hr.isStrictTriple.not_self_ends hxL
  · exact hr.isStrictTriple.not_self_ends (hr.isOuterTrans hxL hpqx)

private lemma between_of_leftRay_rightRay {V : Type*} {r : V → V → V → Prop}
    (hr : IsBetweenness r) {p q x y : V} (hx : leftRay r p q x) (hy : rightRay r p q y) :
    r x p y := by
  rcases hy with hpyq | rfl | hpqy
  · exact hr.isInnerRightTrans hx hpyq
  · exact hx
  · exact hr.isOuterTrans hx hpqy

private lemma leftRay_of_rightRay_between {V : Type*} {r : V → V → V → Prop}
    (hr : IsBetweenness r) {p q x y : V} (hx : rightRay r p q x) (hxpy : r x p y) :
    leftRay r p q y := by
  have hypx : r y p x := hr.isSymmetricEnds hxpy
  rcases hx with hpxq | rfl | hpqx
  · exact hr.isOuterTrans hypx hpxq
  · exact hypx
  · exact hr.isInnerRightTrans hypx hpqx

private lemma not_between_of_rightRay {V : Type*} {r : V → V → V → Prop} (hr : IsBetweenness r)
    {p q x y : V} (hx : rightRay r p q x) (hy : rightRay r p q y) : ¬ r x p y :=
  fun hxpy ↦ not_leftRay_and_rightRay hr (leftRay_of_rightRay_between hr hx hxpy) hy

private lemma not_between_of_leftRay {V : Type*} {r : V → V → V → Prop} (hr : IsBetweenness r)
    {p q x y : V} (hx : leftRay r p q x) (hy : leftRay r p q y) : ¬ r x p y := by
  intro hxpy
  have hp := hr.isPreBetweenness
  have hxy : x ≠ y := hr.isStrictTriple.ne_ends hxpy
  have hyq : y ≠ q := fun h ↦ hr.isStrictTriple.not_self_ends (h ▸ hy)
  have hxq : x ≠ q := fun h ↦ hr.isStrictTriple.not_self_ends (h ▸ hx)
  rcases hp.trichotomy hxy hyq hxq with hxyq | hyxq | hxqy
  · exact hp.isLeftAsymm hy (hp.isInnerShiftTrans hxyq hxpy)
  · exact hp.isLeftAsymm hx (hp.isInnerShiftTrans hyxq (hr.isSymmetricEnds hxpy))
  · exact hr.isRightAsymm hy (hr.isSymmetricEnds (hp.isInnerShiftTrans hxqy hx))

private def rayLT {V : Type*} (r : V → V → V → Prop) (p q x y : V) : Prop :=
  (leftRay r p q x ∧ leftRay r p q y ∧ r x y p) ∨
  (leftRay r p q x ∧ (y = p ∨ rightRay r p q y)) ∨
  (x = p ∧ rightRay r p q y) ∨
  (rightRay r p q x ∧ rightRay r p q y ∧ r p x y)

private def rayLE {V : Type*} (r : V → V → V → Prop) (p q x y : V) : Prop :=
  x = y ∨ rayLT r p q x y

private lemma rayLT_irrefl {V : Type*} {r : V → V → V → Prop} (hr : IsBetweenness r) {p q : V}
    (hpq : p ≠ q) (x : V) : ¬ rayLT r p q x x := by
  rintro (⟨_, _, h⟩ | ⟨hxL, rfl | hxR⟩ | ⟨rfl, hxR⟩ | ⟨_, _, h⟩)
  · exact hr.isStrictTriple.not_self_left h
  · exact not_leftRay_self hr hxL
  · exact not_leftRay_and_rightRay hr hxL hxR
  · exact not_rightRay_self hr hpq hxR
  · exact hr.isStrictTriple.not_self_right h

private lemma rayLT_asymm {V : Type*} {r : V → V → V → Prop} (hr : IsBetweenness r) {p q : V}
    (hpq : p ≠ q) {x y : V} (hxy : rayLT r p q x y) (hyx : rayLT r p q y x) : False := by
  rcases hxy with ⟨hxL, hyL, hxyp⟩ | ⟨hxL, rfl | hyR⟩ | ⟨rfl, hyR⟩ | ⟨hxR, hyR, hpxy⟩
  · rcases hyx with ⟨_, _, hyxp⟩ | ⟨_, rfl | hxR⟩ | ⟨rfl, _⟩ | ⟨_, _, _⟩
    · exact hr.isRightAsymm (hr.isSymmetricEnds hxyp) (hr.isSymmetricEnds hyxp)
    · exact not_leftRay_self hr hxL
    · exact not_leftRay_and_rightRay hr hxL hxR
    · exact not_leftRay_self hr hyL
    · exact not_leftRay_and_rightRay hr hyL ‹_›
  · rcases hyx with ⟨hyL, _, _⟩ | ⟨hyL, _⟩ | ⟨_, hxR⟩ | ⟨hyR, _, _⟩
    · exact not_leftRay_self hr hyL
    · exact not_leftRay_self hr hyL
    · exact not_leftRay_and_rightRay hr hxL hxR
    · exact not_rightRay_self hr hpq hyR
  · rcases hyx with ⟨hyL, _, _⟩ | ⟨hyL, _⟩ | ⟨rfl, _⟩ | ⟨_, hxR, _⟩
    · exact not_leftRay_and_rightRay hr hyL hyR
    · exact not_leftRay_and_rightRay hr hyL hyR
    · exact not_rightRay_self hr hpq hyR
    · exact not_leftRay_and_rightRay hr hxL hxR
  · rcases hyx with ⟨hyL, _, _⟩ | ⟨hyL, _⟩ | ⟨rfl, hxR⟩ | ⟨_, hxR, _⟩
    · exact not_leftRay_and_rightRay hr hyL hyR
    · exact not_leftRay_and_rightRay hr hyL hyR
    · exact not_rightRay_self hr hpq hxR
    · exact not_rightRay_self hr hpq hxR
  · rcases hyx with ⟨hyL, _, _⟩ | ⟨hyL, _⟩ | ⟨rfl, _⟩ | ⟨_, _, hpyx⟩
    · exact not_leftRay_and_rightRay hr hyL hyR
    · exact not_leftRay_and_rightRay hr hyL hyR
    · exact not_rightRay_self hr hpq hyR
    · exact hr.isRightAsymm hpxy hpyx

private lemma rayLT_trans {V : Type*} {r : V → V → V → Prop} (hr : IsBetweenness r) {p q : V}
    (hpq : p ≠ q) {x y z : V} (hxy : rayLT r p q x y) (hyz : rayLT r p q y z) :
    rayLT r p q x z := by
  have hp := hr.isPreBetweenness
  rcases hxy with ⟨hxL, hyL, hxyp⟩ | ⟨hxL, rfl | hyR⟩ | ⟨rfl, hyR⟩ | ⟨hxR, hyR, hpxy⟩
  · rcases hyz with ⟨_, hzL, hyzp⟩ | ⟨_, hz⟩ | ⟨rfl, _⟩ | ⟨hyR, _, _⟩
    · exact Or.inl ⟨hxL, hzL,
        hr.isSymmetricEnds (hp.isInnerLeftTrans (hr.isSymmetricEnds hxyp)
          (hr.isSymmetricEnds hyzp))⟩
    · exact Or.inr (Or.inl ⟨hxL, hz⟩)
    · exact (not_leftRay_self hr hyL).elim
    · exact (not_leftRay_and_rightRay hr hyL hyR).elim
  · rcases hyz with ⟨hyL, _, _⟩ | ⟨hyL, _⟩ | ⟨_, hzR⟩ | ⟨hyR, _, _⟩
    · exact (not_leftRay_self hr hyL).elim
    · exact (not_leftRay_self hr hyL).elim
    · exact Or.inr (Or.inl ⟨hxL, Or.inr hzR⟩)
    · exact (not_rightRay_self hr hpq hyR).elim
  · rcases hyz with ⟨hyL, _, _⟩ | ⟨hyL, _⟩ | ⟨rfl, _⟩ | ⟨_, hzR, _⟩
    · exact (not_leftRay_and_rightRay hr hyL hyR).elim
    · exact (not_leftRay_and_rightRay hr hyL hyR).elim
    · exact (not_rightRay_self hr hpq hyR).elim
    · exact Or.inr (Or.inl ⟨hxL, Or.inr hzR⟩)
  · rcases hyz with ⟨hyL, _, _⟩ | ⟨hyL, _⟩ | ⟨rfl, _⟩ | ⟨_, hzR, _⟩
    · exact (not_leftRay_and_rightRay hr hyL hyR).elim
    · exact (not_leftRay_and_rightRay hr hyL hyR).elim
    · exact (not_rightRay_self hr hpq hyR).elim
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hzR⟩))
  · rcases hyz with ⟨hyL, _, _⟩ | ⟨hyL, _⟩ | ⟨rfl, _⟩ | ⟨_, hzR, hpyz⟩
    · exact (not_leftRay_and_rightRay hr hyL hyR).elim
    · exact (not_leftRay_and_rightRay hr hyL hyR).elim
    · exact (not_rightRay_self hr hpq hyR).elim
    · exact Or.inr (Or.inr (Or.inr ⟨hxR, hzR, hp.isInnerLeftTrans hpyz hpxy⟩))

private lemma rayLT_trichotomous {V : Type*} {r : V → V → V → Prop} (hr : IsBetweenness r)
    {p q : V} (hpq : p ≠ q) (x y : V) : rayLT r p q x y ∨ x = y ∨ rayLT r p q y x := by
  rcases eq_or_ne x y with rfl | hxy
  · exact Or.inr (Or.inl rfl)
  have hp := hr.isPreBetweenness
  rcases ray_cover hr hpq x with hxL | rfl | hxR <;>
    rcases ray_cover hr hpq y with hyL | rfl | hyR
  · have hxp : x ≠ p := fun h ↦ not_leftRay_self hr (h ▸ hxL)
    have hyp : y ≠ p := fun h ↦ not_leftRay_self hr (h ▸ hyL)
    rcases hp.trichotomy hxy hyp hxp with hxyp | hyxp | hxpy
    · exact Or.inl (Or.inl ⟨hxL, hyL, hxyp⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hyL, hxL, hyxp⟩))
    · exact (not_between_of_leftRay hr hxL hyL hxpy).elim
  · exact Or.inl (Or.inr (Or.inl ⟨hxL, Or.inl rfl⟩))
  · exact Or.inl (Or.inr (Or.inl ⟨hxL, Or.inr hyR⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hyL, Or.inl rfl⟩)))
  · exact (hxy rfl).elim
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, hyR⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hyL, Or.inr hxR⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hxR⟩))))
  · have hpx : p ≠ x := fun h ↦ not_rightRay_self hr hpq (h.symm ▸ hxR)
    have hpy : p ≠ y := fun h ↦ not_rightRay_self hr hpq (h.symm ▸ hyR)
    rcases hp.trichotomy hpx hxy hpy with hpxy | hxpy | hpyx
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hxR, hyR, hpxy⟩)))
    · exact (not_between_of_rightRay hr hxR hyR hxpy).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hyR, hxR, hpyx⟩))))

private lemma rayLE_trans {V : Type*} {r : V → V → V → Prop} (hr : IsBetweenness r) {p q : V}
    (hpq : p ≠ q) {x y z : V} (hxy : rayLE r p q x y) (hyz : rayLE r p q y z) :
    rayLE r p q x z := by
  rcases hxy with rfl | hxy
  · exact hyz
  rcases hyz with rfl | hyz
  · exact Or.inr hxy
  exact Or.inr (rayLT_trans hr hpq hxy hyz)

private lemma rayLE_antisymm {V : Type*} {r : V → V → V → Prop} (hr : IsBetweenness r) {p q : V}
    (hpq : p ≠ q) {x y : V} (hxy : rayLE r p q x y) (hyx : rayLE r p q y x) : x = y := by
  rcases hxy with rfl | hxy
  · rfl
  rcases hyx with rfl | hyx
  · rfl
  exact (rayLT_asymm hr hpq hxy hyx).elim

private lemma rayLE_total {V : Type*} {r : V → V → V → Prop} (hr : IsBetweenness r) {p q : V}
    (hpq : p ≠ q) (x y : V) : rayLE r p q x y ∨ rayLE r p q y x := by
  rcases rayLT_trichotomous hr hpq x y with hxy | rfl | hyx
  · exact Or.inl (Or.inr hxy)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inr hyx)

private lemma rayLT_iff_rayLE_and_not_rayLE {V : Type*} {r : V → V → V → Prop}
    (hr : IsBetweenness r) {p q : V} (hpq : p ≠ q) {x y : V} :
    rayLT r p q x y ↔ rayLE r p q x y ∧ ¬ rayLE r p q y x := by
  refine ⟨fun hxy ↦ ⟨Or.inr hxy, ?_⟩, fun ⟨hxy, hnot⟩ ↦ ?_⟩
  · rintro (rfl | hyx)
    · exact rayLT_irrefl hr hpq _ hxy
    · exact rayLT_asymm hr hpq hxy hyx
  · rcases hxy with rfl | hxy
    · exact (hnot (Or.inl rfl)).elim
    · exact hxy

@[instance_reducible]
private noncomputable def rayLinearOrder {V : Type*} {r : V → V → V → Prop}
    (hr : IsBetweenness r) {p q : V} (hpq : p ≠ q) : LinearOrder V where
  le := rayLE r p q
  lt := rayLT r p q
  le_refl _ := Or.inl rfl
  le_trans _ _ _ := rayLE_trans hr hpq
  lt_iff_le_not_ge _ _ := rayLT_iff_rayLE_and_not_rayLE hr hpq
  le_antisymm _ _ := rayLE_antisymm hr hpq
  le_total := rayLE_total hr hpq
  toDecidableLE := Classical.decRel _
  toDecidableLT := Classical.decRel _
  toDecidableEq := Classical.decEq _

private lemma rel_of_rayLT_chain {V : Type*} {r : V → V → V → Prop} (hr : IsBetweenness r)
    {p q : V} (hpq : p ≠ q) {a b c : V} (hab : rayLT r p q a b) (hbc : rayLT r p q b c) :
    r a b c := by
  have hp := hr.isPreBetweenness
  rcases hab with ⟨haL, hbL, habp⟩ | ⟨haL, rfl | hbR⟩ | ⟨rfl, hbR⟩ | ⟨haR, hbR, hpab⟩
  · rcases hbc with ⟨_, _, hbcp⟩ | ⟨_, rfl | hcR⟩ | ⟨rfl, _⟩ | ⟨hbR, _, _⟩
    · exact hr.isSymmetricEnds (hp.isInnerShiftTrans (hr.isSymmetricEnds habp)
        (hr.isSymmetricEnds hbcp))
    · exact habp
    · exact hr.isOuterTrans habp (between_of_leftRay_rightRay hr hbL hcR)
    · exact (not_leftRay_self hr hbL).elim
    · exact (not_leftRay_and_rightRay hr hbL hbR).elim
  · rcases hbc with ⟨hbL, _, _⟩ | ⟨hbL, _⟩ | ⟨_, hcR⟩ | ⟨hbR, _, _⟩
    · exact (not_leftRay_self hr hbL).elim
    · exact (not_leftRay_self hr hbL).elim
    · exact between_of_leftRay_rightRay hr haL hcR
    · exact (not_rightRay_self hr hpq hbR).elim
  · rcases hbc with ⟨hbL, _, _⟩ | ⟨hbL, _⟩ | ⟨rfl, _⟩ | ⟨_, hcR, hpbc⟩
    · exact (not_leftRay_and_rightRay hr hbL hbR).elim
    · exact (not_leftRay_and_rightRay hr hbL hbR).elim
    · exact (not_rightRay_self hr hpq hbR).elim
    · exact hp.isInnerMidTrans (between_of_leftRay_rightRay hr haL hcR) hpbc
  · rcases hbc with ⟨hbL, _, _⟩ | ⟨hbL, _⟩ | ⟨rfl, _⟩ | ⟨_, _, hpbc⟩
    · exact (not_leftRay_and_rightRay hr hbL hbR).elim
    · exact (not_leftRay_and_rightRay hr hbL hbR).elim
    · exact (not_rightRay_self hr hpq hbR).elim
    · exact hpbc
  · rcases hbc with ⟨hbL, _, _⟩ | ⟨hbL, _⟩ | ⟨rfl, _⟩ | ⟨_, _, hpbc⟩
    · exact (not_leftRay_and_rightRay hr hbL hbR).elim
    · exact (not_leftRay_and_rightRay hr hbL hbR).elim
    · exact (not_rightRay_self hr hpq hbR).elim
    · exact hp.isInnerShiftTrans hpbc hpab

private lemma eq_strictOrderBetweenness_rayLT {V : Type*} {r : V → V → V → Prop}
    (hr : IsBetweenness r) {p q : V} (hpq : p ≠ q) :
    r = strictOrderBetweenness (rayLT r p q) := by
  ext a b c
  rw [strictOrderBetweenness_iff]
  refine ⟨fun habc ↦ ?_, ?_⟩
  · obtain ⟨hab, hbc, hac⟩ := hr.isStrictTriple habc
    rcases (rayLT_trichotomous hr hpq a b).imp_right fun h ↦ h.resolve_left hab with hab' | hba' <;>
      rcases (rayLT_trichotomous hr hpq b c).imp_right fun h ↦ h.resolve_left hbc with hbc' | hcb'
    · exact Or.inl ⟨hab', hbc'⟩
    · rcases (rayLT_trichotomous hr hpq a c).imp_right fun h ↦ h.resolve_left hac with hac' | hca'
      · exact (hr.isRightAsymm habc (rel_of_rayLT_chain hr hpq hac' hcb')).elim
      · exact (hr.isPreBetweenness.isLeftAsymm habc
          (hr.isSymmetricEnds (rel_of_rayLT_chain hr hpq hca' hab'))).elim
    · rcases (rayLT_trichotomous hr hpq a c).imp_right fun h ↦ h.resolve_left hac with hac' | hca'
      · exact (hr.isPreBetweenness.isLeftAsymm habc (rel_of_rayLT_chain hr hpq hba' hac')).elim
      · exact (hr.isRightAsymm habc
          (hr.isSymmetricEnds (rel_of_rayLT_chain hr hpq hbc' hca'))).elim
    · exact Or.inr ⟨hcb', hba'⟩
  · rintro (⟨hab, hbc⟩ | ⟨hcb, hba⟩)
    · exact rel_of_rayLT_chain hr hpq hab hbc
    · exact hr.isSymmetricEnds (rel_of_rayLT_chain hr hpq hcb hba)

/-- Given a betweenness $r$ on $V$ and any two distinct elements $p \neq q$, there exists a
`LinearOrder` on $V$ representing $r$ via `strictOrderBetweenness` with $p < q$. -/
theorem IsBetweenness.exists_linearOrder_of_ne {V : Type*} {r : V → V → V → Prop}
    (hr : IsBetweenness r) {p q : V} (hpq : p ≠ q) :
    ∃ l : LinearOrder V, r = @strictOrderBetweenness V l.lt ∧ l.lt p q :=
  ⟨rayLinearOrder hr hpq, eq_strictOrderBetweenness_rayLT hr hpq,
    Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩))⟩

@[instance_reducible]
private noncomputable def subsingletonLinearOrder (V : Type*) [Subsingleton V] : LinearOrder V where
  le _ _ := True
  lt _ _ := False
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
  lt_iff_le_not_ge _ _ := ⟨False.elim, fun ⟨_, h⟩ ↦ h trivial⟩
  le_antisymm x y _ _ := Subsingleton.elim x y
  le_total _ _ := Or.inl trivial
  toDecidableLE := Classical.decRel _
  toDecidableLT := Classical.decRel _
  toDecidableEq := Classical.decEq _

/-- Every betweenness $r$ on an arbitrary type $V$ is represented by `strictOrderBetweenness` for
some `LinearOrder` on $V$. -/
theorem IsBetweenness.exists_linearOrder {V : Type*} {r : V → V → V → Prop}
    (hr : IsBetweenness r) : ∃ l : LinearOrder V, r = @strictOrderBetweenness V l.lt := by
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · refine ⟨subsingletonLinearOrder V, ?_⟩
    ext a b c
    exact ⟨fun h ↦ ((hr.isStrictTriple h).1 (Subsingleton.elim a b)).elim, fun h ↦ by
      rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact False.elim h⟩
  · obtain ⟨p, q, hpq⟩ := exists_pair_ne V
    obtain ⟨l, hr_eq, -⟩ := hr.exists_linearOrder_of_ne hpq
    exact ⟨l, hr_eq⟩

/-- Huntington--Kline representation theorem: a ternary relation $r$ on $V$ satisfies
`IsBetweenness r` if and only if $r$ equals `strictOrderBetweenness l.lt` for some
`LinearOrder` $l$ on $V$. -/
theorem isBetweenness_iff_exists_linearOrder {V : Type*} {r : V → V → V → Prop} :
    IsBetweenness r ↔ ∃ l : LinearOrder V, r = @strictOrderBetweenness V l.lt :=
  ⟨IsBetweenness.exists_linearOrder, fun ⟨l, hr⟩ ↦ hr ▸ @isBetweenness_strictOrderBetweenness V l⟩

private lemma lt_imp_of_strictOrderBetweenness_eq {V : Type*} {l₁ l₂ : LinearOrder V} {p q : V}
    (h : @strictOrderBetweenness V l₁.lt = @strictOrderBetweenness V l₂.lt)
    (h₁ : l₁.lt p q) (h₂ : l₂.lt p q) : ∀ ⦃x y : V⦄, l₁.lt x y → l₂.lt x y := by
  have hrel : ∀ {a b c : V},
      @strictOrderBetweenness V l₁.lt a b c ↔ @strictOrderBetweenness V l₂.lt a b c :=
    fun {a b c} ↦ by rw [h]
  have hL : ∀ {z : V}, l₁.lt z p → l₂.lt z p := fun {z} hzp ↦ by
    have hzpq : @strictOrderBetweenness V l₂.lt z p q := hrel.mp (Or.inl ⟨hzp, h₁⟩)
    rcases hzpq with ⟨hzp₂, _⟩ | ⟨hqp₂, _⟩
    · exact hzp₂
    · exact (@lt_asymm V l₂.toPreorder p q h₂ hqp₂).elim
  have hR : ∀ {z : V}, l₁.lt p z → l₂.lt p z := fun {z} hpz ↦ by
    rcases @lt_trichotomy V l₁ z q with hzq | rfl | hqz
    · rcases hrel.mp (Or.inl ⟨hpz, hzq⟩) with ⟨hpz₂, _⟩ | ⟨hqz₂, hzp₂⟩
      · exact hpz₂
      · exact (@lt_asymm V l₂.toPreorder p q h₂ (@lt_trans V l₂.toPreorder q z p hqz₂ hzp₂)).elim
    · exact h₂
    · rcases hrel.mp (Or.inl ⟨h₁, hqz⟩) with ⟨_, hqz₂⟩ | ⟨_, hqp₂⟩
      · exact @lt_trans V l₂.toPreorder p q z h₂ hqz₂
      · exact (@lt_asymm V l₂.toPreorder p q h₂ hqp₂).elim
  intro x y hxy
  rcases @lt_trichotomy V l₁ x p with hxp | rfl | hpx
  · rcases @lt_trichotomy V l₁ y p with hyp | rfl | hpy
    · rcases hrel.mp (Or.inl ⟨hxy, hyp⟩) with ⟨hxy₂, _⟩ | ⟨hpy₂, _⟩
      · exact hxy₂
      · exact (@lt_asymm V l₂.toPreorder y p (hL hyp) hpy₂).elim
    · exact hL hxp
    · exact @lt_trans V l₂.toPreorder x p y (hL hxp) (hR hpy)
  · exact hR hxy
  · rcases hrel.mp (Or.inl ⟨hpx, hxy⟩) with ⟨_, hxy₂⟩ | ⟨_, hxp₂⟩
    · exact hxy₂
    · exact (@lt_asymm V l₂.toPreorder p x (hR hpx) hxp₂).elim

/-- Two linear orders on $V$ inducing the same `strictOrderBetweenness` and agreeing on a single
strict inequality `p < q` have identical strict order relations `l₁.lt = l₂.lt`. -/
theorem strictOrderBetweenness_lt_eq_of_lt {V : Type*} {l₁ l₂ : LinearOrder V} {p q : V}
    (h : @strictOrderBetweenness V l₁.lt = @strictOrderBetweenness V l₂.lt)
    (h₁ : l₁.lt p q) (h₂ : l₂.lt p q) : l₁.lt = l₂.lt := by
  ext x y
  exact ⟨fun hxy ↦ lt_imp_of_strictOrderBetweenness_eq h h₁ h₂ hxy,
    fun hxy ↦ lt_imp_of_strictOrderBetweenness_eq h.symm h₂ h₁ hxy⟩

/-- Two linear orders on $V$ inducing the same `strictOrderBetweenness` and agreeing on a single
strict inequality `p < q` have identical non-strict order relations `l₁.le = l₂.le`. -/
theorem strictOrderBetweenness_le_eq_of_lt {V : Type*} {l₁ l₂ : LinearOrder V} {p q : V}
    (h : @strictOrderBetweenness V l₁.lt = @strictOrderBetweenness V l₂.lt)
    (h₁ : l₁.lt p q) (h₂ : l₂.lt p q) : l₁.le = l₂.le := by
  have hlt := strictOrderBetweenness_lt_eq_of_lt h h₁ h₂
  ext x y
  rw [← @not_lt V l₁ y x, ← @not_lt V l₂ y x]
  exact not_congr (Eq.to_iff (congrFun (congrFun hlt y) x))

@[instance_reducible]
private noncomputable def dualLinearOrder {V : Type*} (l : LinearOrder V) : LinearOrder V :=
  let decLE : DecidableRel (flip l.le) := Classical.decRel _
  let decLT : DecidableRel (flip l.lt) := Classical.decRel _
  let decEq : DecidableEq V := Classical.decEq _
  { le := flip l.le
    lt := flip l.lt
    le_refl x := @le_refl V l.toPreorder x
    le_trans _ _ _ hxy hyz := @le_trans V l.toPreorder _ _ _ hyz hxy
    lt_iff_le_not_ge x y := @lt_iff_le_not_ge V l.toPreorder y x
    le_antisymm _ _ hxy hyx := @le_antisymm V l.toPartialOrder _ _ hyx hxy
    le_total x y := @le_total V l y x
    toDecidableLE := decLE
    toDecidableLT := decLT
    toDecidableEq := decEq
    min a b := @ite _ (flip l.le a b) (decLE a b) a b
    max a b := @ite _ (flip l.le a b) (decLE a b) b a
    min_def _ _ := rfl
    max_def _ _ := rfl
    compare a b := @compareOfLessAndEq V a b ⟨flip l.lt⟩ (decLT a b) decEq
    compare_eq_compareOfLessAndEq _ _ := rfl }

/-- Global orientation dichotomy: any two linear orders on $V$ inducing the same
`strictOrderBetweenness` have strict order relations that are either equal or global reversals of
one another (`l₁.lt = l₂.lt ∨ l₁.lt = flip l₂.lt`). -/
theorem strictOrderBetweenness_lt_eq_or_eq_flip {V : Type*} {l₁ l₂ : LinearOrder V}
    (h : @strictOrderBetweenness V l₁.lt = @strictOrderBetweenness V l₂.lt) :
    l₁.lt = l₂.lt ∨ l₁.lt = flip l₂.lt := by
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · refine Or.inl ?_
    ext x y
    obtain rfl := Subsingleton.elim x y
    exact ⟨fun hx ↦ (@lt_irrefl V l₁.toPreorder x hx).elim,
      fun hx ↦ (@lt_irrefl V l₂.toPreorder x hx).elim⟩
  · obtain ⟨p, q, hpq⟩ := exists_pair_ne V
    have hflip : @strictOrderBetweenness V l₁.lt =
        @strictOrderBetweenness V (dualLinearOrder l₂).lt :=
      h.trans (strictOrderBetweenness_flip l₂.lt).symm
    rcases @lt_or_gt_of_ne V l₁ p q hpq with h₁ | h₁ <;>
      rcases @lt_or_gt_of_ne V l₂ p q hpq with h₂ | h₂
    · exact Or.inl (strictOrderBetweenness_lt_eq_of_lt (l₁ := l₁) (l₂ := l₂) h h₁ h₂)
    · exact Or.inr
        (strictOrderBetweenness_lt_eq_of_lt (l₁ := l₁) (l₂ := dualLinearOrder l₂) hflip h₁ h₂)
    · exact Or.inr
        (strictOrderBetweenness_lt_eq_of_lt (l₁ := l₁) (l₂ := dualLinearOrder l₂) hflip h₁ h₂)
    · exact Or.inl (strictOrderBetweenness_lt_eq_of_lt (l₁ := l₁) (l₂ := l₂) h h₁ h₂)

/-- Global orientation dichotomy for non-strict orders: any two linear orders on $V$ inducing the
same `strictOrderBetweenness` satisfy `l₁.le = l₂.le ∨ l₁.le = flip l₂.le`. -/
theorem strictOrderBetweenness_le_eq_or_eq_flip {V : Type*} {l₁ l₂ : LinearOrder V}
    (h : @strictOrderBetweenness V l₁.lt = @strictOrderBetweenness V l₂.lt) :
    l₁.le = l₂.le ∨ l₁.le = flip l₂.le := by
  rcases strictOrderBetweenness_lt_eq_or_eq_flip h with hlt | hlt
  · refine Or.inl ?_
    ext x y
    rw [← @not_lt V l₁ y x, ← @not_lt V l₂ y x]
    exact not_congr (Eq.to_iff (congrFun (congrFun hlt y) x))
  · refine Or.inr ?_
    ext x y
    change l₁.le x y ↔ l₂.le y x
    rw [← @not_lt V l₁ y x, ← @not_lt V l₂ x y]
    exact not_congr (Eq.to_iff (congrFun (congrFun hlt y) x))

end LinearRepresentation

section FiniteClassification

/-- Every betweenness on a finite type $V$ is isomorphic via `RelIso` to the standard strict-order
betweenness on `Fin (Nat.card V)`. -/
theorem IsBetweenness.exists_fin_relIso {V : Type*} [Finite V] {r : V → V → V → Prop}
    (hr : IsBetweenness r) :
    Nonempty (RelIso r (strictOrderBetweenness (V := Fin (Nat.card V)) (· < ·))) := by
  obtain ⟨l, rfl⟩ := hr.exists_linearOrder
  let : LinearOrder V := l
  let : Fintype V := Fintype.ofFinite V
  have hcard : Fintype.card V = Nat.card V := (Nat.card_eq_fintype_card (α := V)).symm
  exact ⟨(Fintype.orderIsoFinOfCardEq V hcard).symm.relIsoStrictOrderBetweenness⟩

/-- On a finite type $V$, a ternary relation $r$ is a betweenness if and only if $r$ is isomorphic
via `RelIso` to the standard strict-order betweenness on `Fin (Nat.card V)`. -/
theorem isBetweenness_iff_nonempty_fin_relIso {V : Type*} [Finite V] {r : V → V → V → Prop} :
    IsBetweenness r ↔
      Nonempty (RelIso r (strictOrderBetweenness (V := Fin (Nat.card V)) (· < ·))) :=
  ⟨IsBetweenness.exists_fin_relIso,
    fun ⟨e⟩ ↦ e.isBetweenness_iff.mpr isBetweenness_strictOrderBetweenness⟩

end FiniteClassification

section PointSplitCharacterizations

/-- Every betweenness relation satisfies Huntington's four-point splitting Postulate **9**
(`IsPointSplit`). -/
theorem IsBetweenness.isPointSplit {V : Type*} {r : V → V → V → Prop}
    (hr : IsBetweenness r) : IsPointSplit r := by
  obtain ⟨l, rfl⟩ := hr.exists_linearOrder
  let : LinearOrder V := l
  rintro a b c x hxb (⟨hab, hbc⟩ | ⟨hcb, hba⟩)
  · rcases lt_or_gt_of_ne hxb with hxb' | hbx'
    · exact Or.inr (Or.inl ⟨hxb', hbc⟩)
    · exact Or.inl (Or.inl ⟨hab, hbx'⟩)
  · rcases lt_or_gt_of_ne hxb with hxb' | hbx'
    · exact Or.inl (Or.inr ⟨hxb', hba⟩)
    · exact Or.inr (Or.inr ⟨hcb, hbx'⟩)

/-- Huntington's Postulate **9** characterization of betweenness: a ternary relation $r$ is a
betweenness (**A**, **B**, **C**, **D**, **1**, **2**) if and only if it satisfies **A**, **B**,
**C**, **D**, and **9** (`IsPointSplit`). -/
theorem isBetweenness_iff_isPointSplit {V : Type*} {r : V → V → V → Prop} :
    IsBetweenness r ↔
      IsSymmetricEnds r ∧ IsTripleTotal r ∧ IsRightAsymm r ∧ IsStrictTriple r ∧ IsPointSplit r := by
  refine ⟨fun hr ↦ ⟨hr.isSymmetricEnds, hr.isTripleTotal, hr.isRightAsymm, hr.isStrictTriple,
    hr.isPointSplit⟩, ?_⟩
  rintro ⟨ha, hb, hc, hd, hp⟩
  have hc' : IsLeftAsymm r := fun _ _ _ huvw hvuw ↦ hc (ha huvw) (ha hvuw)
  refine ⟨ha, hb, hc, hd, ?_, ?_⟩
  · intro a b c x habc hbcx
    rcases hp (hd hbcx).2.2.symm habc with habx | hxbc
    · exact habx
    · exact (hc' hbcx (ha hxbc)).elim
  · intro a b c x habc hbxc
    rcases hp (hd hbxc).1.symm habc with habx | hxbc
    · exact habx
    · exact (hc' hbxc hxbc).elim

/-- Huntington's Postulate **9** characterization of strict cycle orders: a ternary relation $r$ is
a strict cycle order (**B**, **C**, **D**, **E**, **2**) if and only if it satisfies **B**, **C**,
**D**, **E**, and **9** (`IsPointSplit`). -/
theorem isStrictCycleOrder_iff_isPointSplit {V : Type*} {r : V → V → V → Prop} :
    IsStrictCycleOrder r ↔
      IsTripleTotal r ∧ IsRightAsymm r ∧ IsStrictTriple r ∧ IsCyclicShift r ∧ IsPointSplit r := by
  refine ⟨fun hr ↦ ⟨hr.isTripleTotal, hr.isRightAsymm, hr.isStrictTriple, hr.isCyclicShift,
    hr.isPointSplit⟩, ?_⟩
  rintro ⟨hb, hc, hd, he, hp⟩
  have hc' : IsLeftAsymm r := fun _ _ _ huvw hvuw ↦ hc (he huvw) hvuw
  refine ⟨hb, hc, hd, he, fun a b c x habc hbxc ↦ ?_⟩
  rcases hp (hd hbxc).1.symm habc with habx | hxbc
  · exact habx
  · exact (hc' hbxc hxbc).elim

end PointSplitCharacterizations

section NonVacuityWitnesses

/-- Non-vacuity witness on an infinite carrier: standard strict-order betweenness on `ℤ` satisfies
`IsBetweenness`. -/
theorem isBetweenness_strictOrderBetweenness_int :
    IsBetweenness (strictOrderBetweenness (V := ℤ) (· < ·)) :=
  isBetweenness_strictOrderBetweenness

/-- Positive forward witness on `ℤ`: `1` lies strictly between `0` and `2`. -/
theorem strictOrderBetweenness_int_zero_one_two :
    strictOrderBetweenness (V := ℤ) (· < ·) 0 1 2 :=
  Or.inl ⟨by omega, by omega⟩

/-- Positive reversed witness on `ℤ`: `1` lies strictly between `2` and `0`. -/
theorem strictOrderBetweenness_int_two_one_zero :
    strictOrderBetweenness (V := ℤ) (· < ·) 2 1 0 :=
  Or.inr ⟨by omega, by omega⟩

/-- Negative witness on `ℤ`: `2` does not lie strictly between `0` and `1`. -/
theorem not_strictOrderBetweenness_int_zero_two_one :
    ¬ strictOrderBetweenness (V := ℤ) (· < ·) 0 2 1 := by
  simp only [strictOrderBetweenness_iff]
  omega

end NonVacuityWitnesses

end Order.Betweenness
