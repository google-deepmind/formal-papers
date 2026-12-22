module

public import PaperLib.Topology.Order.ScottLawson
public import Mathlib.Order.UpperLower.CompleteLattice

/-!
# Auxiliary Relations and Approximation Operators on Posets

This module develops the general theory of auxiliary relations (`Order.IsAuxiliaryRel`,
`Order.AuxRel`), pre-approximating and approximating relations (`Order.IsPreApproxRel`,
`Order.IsApproxRel`), interpolation (`Order.IsInterpolatingRel`), rough-set-inspired lower and
upper approximation operators (`Order.lowerApprox`, `Order.upperApprox`), their adjunction and
partition properties, and the characterization of interpolation via idempotence on upper and lower
sets.

## Main declarations

- `Order.IsAuxiliaryRel`, `Order.IsPreApproxRel`, `Order.IsApproxRel`, `Order.IsInterpolatingRel`:
  auxiliary, pre-approximating, approximating, and interpolating binary relations on a poset `P`,
  with lower and upper $\prec$-sections `Order.auxLowerSection` ($s_\prec(x)$) and
  `Order.auxUpperSection` ($s_\succ(x)$), complete-lattice structure on `Order.AuxRel P`, and
  instances for `(· ≤ ·)` and `Order.WayBelow`.
- `Order.isContinuousPreorder_of_exists_directed_subset_wayBelow`: basis lemma for continuous
  posets.
- `Order.wayBelow_le_of_isApproxRel`, `Order.isContinuousPreorder_iff_wayBelow_smallest_approx`:
  minimality of `Order.WayBelow` among approximating auxiliary relations and its characterization
  of continuous posets.
- `Order.lowerApprox`, `Order.upperApprox`: lower and upper approximation operators
  $A^{\downarrow \prec}$ and $A^{\uparrow \prec}$ with full simplification, monotonicity,
  inclusion, emptiness, intersection/union preservation, Galois-connection (adjunction), partition,
  and relation-order lattice homomorphism APIs.
- `Order.isInterpolatingRel_iff_lowerApprox_idempotent`,
  `Order.isInterpolatingRel_iff_upperApprox_idempotent`,
  `Order.isInterpolatingRel_iff_isClosureOperator_upperApprox`,
  `Order.isInterpolatingRel_iff_isKernelOperator_lowerApprox`: characterization of interpolation
  via idempotence / closure / kernel operators on upper and lower sets.

## References

* Zhiwei Zou, Qingguo Li, Weng Kin Ho, *Domains via approximation operators*, arXiv:1607.01164
  (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace Order

section RelationSections

variable {P : Type*}

/-- The lower section $s_\prec(x) = \{y \in P \mid y \prec x\}$ of an element `x` under a relation
`r`. -/
def auxLowerSection (r : P → P → Prop) (x : P) : Set P :=
  {y : P | r y x}

/-- Unfolding equation for `Order.auxLowerSection`. -/
theorem auxLowerSection_def (r : P → P → Prop) (x : P) :
    auxLowerSection r x = {y : P | r y x} := rfl

/-- Membership in `Order.auxLowerSection`. -/
@[simp, grind =]
theorem mem_auxLowerSection_iff {r : P → P → Prop} {x y : P} :
    y ∈ auxLowerSection r x ↔ r y x := Iff.rfl

/-- The upper section $s_\succ(x) = \{y \in P \mid x \prec y\}$ of an element `x` under a relation
`r`. -/
def auxUpperSection (r : P → P → Prop) (x : P) : Set P :=
  {y : P | r x y}

/-- Unfolding equation for `Order.auxUpperSection`. -/
theorem auxUpperSection_def (r : P → P → Prop) (x : P) :
    auxUpperSection r x = {y : P | r x y} := rfl

/-- Membership in `Order.auxUpperSection`. -/
@[simp, grind =]
theorem mem_auxUpperSection_iff {r : P → P → Prop} {x y : P} :
    y ∈ auxUpperSection r x ↔ r x y := Iff.rfl

/-- A binary relation `r` satisfies the *interpolation property* (INT) if whenever `r x z`, there
exists `y` with `r x y` and `r y z`. -/
def IsInterpolatingRel (r : P → P → Prop) : Prop :=
  ∀ ⦃x z : P⦄, r x z → ∃ y : P, r x y ∧ r y z

/-- Unfolding equation for `Order.IsInterpolatingRel`. -/
theorem isInterpolatingRel_def (r : P → P → Prop) :
    IsInterpolatingRel r = (∀ ⦃x z : P⦄, r x z → ∃ y : P, r x y ∧ r y z) := rfl

/-- Characterization of `Order.IsInterpolatingRel`. -/
@[grind =]
theorem isInterpolatingRel_iff {r : P → P → Prop} :
    IsInterpolatingRel r ↔ ∀ ⦃x z : P⦄, r x z → ∃ y : P, r x y ∧ r y z := Iff.rfl

/-- The *lower approximation* $A^{\downarrow \prec} = \{x \in P \mid x \in A \land
s_\prec(x) \cap A \neq \emptyset\}$ of a subset `A` with respect to a relation `r`. -/
def lowerApprox (r : P → P → Prop) (A : Set P) : Set P :=
  {x : P | x ∈ A ∧ (auxLowerSection r x ∩ A).Nonempty}

/-- Unfolding equation for `Order.lowerApprox`. -/
theorem lowerApprox_def (r : P → P → Prop) (A : Set P) :
    lowerApprox r A = {x : P | x ∈ A ∧ (auxLowerSection r x ∩ A).Nonempty} := rfl

/-- Membership in `Order.lowerApprox`. -/
@[simp, grind =]
theorem mem_lowerApprox_iff {r : P → P → Prop} {A : Set P} {x : P} :
    x ∈ lowerApprox r A ↔ x ∈ A ∧ ∃ y ∈ A, r y x := by
  simp only [lowerApprox, mem_ofPred_eq, Set.Nonempty, mem_inter_iff, mem_auxLowerSection_iff]
  constructor
  · rintro ⟨hx, y, hyx, hyA⟩
    exact ⟨hx, y, hyA, hyx⟩
  · rintro ⟨hx, y, hyA, hyx⟩
    exact ⟨hx, y, hyx, hyA⟩

/-- `lowerApprox r` is monotone in the subset argument. -/
theorem lowerApprox_mono (r : P → P → Prop) : Monotone (lowerApprox r) := by
  intro A B hAB x hx
  rw [mem_lowerApprox_iff] at hx ⊢
  obtain ⟨hxA, y, hyA, hyx⟩ := hx
  exact ⟨hAB hxA, y, hAB hyA, hyx⟩

/-- For any relation `r` and subset `A`, `lowerApprox r A ⊆ A`. -/
theorem lowerApprox_subset (r : P → P → Prop) (A : Set P) : lowerApprox r A ⊆ A :=
  fun _ hx ↦ hx.1

/-- `lowerApprox r ∅ = ∅`. -/
@[simp]
theorem lowerApprox_empty (r : P → P → Prop) : lowerApprox r ∅ = ∅ :=
  subset_empty_iff.mp (lowerApprox_subset r ∅)

/-- `lowerApprox` is monotone in the relation argument. -/
theorem lowerApprox_mono_rel {r₁ r₂ : P → P → Prop} (h : ∀ x y, r₁ x y → r₂ x y) (A : Set P) :
    lowerApprox r₁ A ⊆ lowerApprox r₂ A := by
  intro x hx
  rw [mem_lowerApprox_iff] at hx ⊢
  obtain ⟨hxA, y, hyA, hyx⟩ := hx
  exact ⟨hxA, y, hyA, h y x hyx⟩

/-- Every lower section $s_\prec(x)$ is nonempty if and only if `lowerApprox r univ = univ`. -/
theorem nonempty_auxLowerSection_iff_lowerApprox_univ (r : P → P → Prop) :
    (∀ x : P, (auxLowerSection r x).Nonempty) ↔ lowerApprox r univ = univ := by
  constructor
  · intro h
    ext x
    simp only [mem_lowerApprox_iff, mem_univ, true_and, iff_true]
    exact h x
  · intro h x
    have hx : x ∈ lowerApprox r univ := by rw [h]; trivial
    rw [mem_lowerApprox_iff] at hx
    obtain ⟨_, y, _, hyx⟩ := hx
    exact ⟨y, hyx⟩

end RelationSections

section AuxiliaryRelationDefs

variable {P : Type*} [PartialOrder P]

/-- A binary relation `r` on a poset `P` is an *auxiliary relation* if:
1. `r x y → x ≤ y`;
2. `u ≤ x → r x y → y ≤ z → r u z`;
3. for any least element `b` of `P` (`∀ w, b ≤ w`), `r b x` holds for every `x : P`. -/
structure IsAuxiliaryRel (r : P → P → Prop) : Prop where
  /-- Auxiliary relations are contained in the underlying partial order. -/
  le_of_rel : ∀ ⦃x y : P⦄, r x y → x ≤ y
  /-- Auxiliary relations are closed under composition with `≤` on both sides. -/
  mono : ∀ ⦃u x y z : P⦄, u ≤ x → r x y → y ≤ z → r u z
  /-- Any least element of `P` is related to every element of `P`. -/
  isBot_rel : ∀ ⦃b : P⦄, IsBot b → ∀ x : P, r b x

/-- Unfolding characterization of `Order.IsAuxiliaryRel`. -/
@[grind =]
theorem isAuxiliaryRel_iff {r : P → P → Prop} :
    IsAuxiliaryRel r ↔
      (∀ ⦃x y : P⦄, r x y → x ≤ y) ∧
      (∀ ⦃u x y z : P⦄, u ≤ x → r x y → y ≤ z → r u z) ∧
      (∀ ⦃b : P⦄, IsBot b → ∀ x : P, r b x) :=
  ⟨fun h ↦ ⟨h.le_of_rel, h.mono, h.isBot_rel⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- For an auxiliary relation `r`, every lower section $s_\prec(x)$ is a lower set. -/
theorem IsAuxiliaryRel.isLowerSet_auxLowerSection {r : P → P → Prop} (hr : IsAuxiliaryRel r)
    (x : P) : IsLowerSet (auxLowerSection r x) :=
  fun _ _ hab hbx ↦ hr.mono hab hbx le_rfl

/-- For an auxiliary relation `r`, every upper section $s_\succ(x)$ is an upper set. -/
theorem IsAuxiliaryRel.isUpperSet_auxUpperSection {r : P → P → Prop} (hr : IsAuxiliaryRel r)
    (x : P) : IsUpperSet (auxUpperSection r x) :=
  fun _ _ hab hxa ↦ hr.mono le_rfl hxa hab

/-- For an auxiliary relation `r`, `auxLowerSection r` is monotone. -/
theorem IsAuxiliaryRel.auxLowerSection_mono {r : P → P → Prop} (hr : IsAuxiliaryRel r) :
    Monotone (auxLowerSection r) :=
  fun _ _ hxy _ hzx ↦ hr.mono le_rfl hzx hxy

/-- For an auxiliary relation `r`, `auxUpperSection r` is antitone. -/
theorem IsAuxiliaryRel.auxUpperSection_anti {r : P → P → Prop} (hr : IsAuxiliaryRel r) :
    Antitone (auxUpperSection r) :=
  fun _ _ hxy _ hyz ↦ hr.mono hxy hyz le_rfl

/-- Every lower section $s_\prec(x)$ of an auxiliary relation is contained in `Set.Iic x`. -/
theorem IsAuxiliaryRel.auxLowerSection_subset_Iic {r : P → P → Prop} (hr : IsAuxiliaryRel r)
    (x : P) : auxLowerSection r x ⊆ Iic x :=
  fun _ hyx ↦ hr.le_of_rel hyx

/-- Every upper section $s_\succ(x)$ of an auxiliary relation is contained in `Set.Ici x`. -/
theorem IsAuxiliaryRel.auxUpperSection_subset_Ici {r : P → P → Prop} (hr : IsAuxiliaryRel r)
    (x : P) : auxUpperSection r x ⊆ Ici x :=
  fun _ hxy ↦ hr.le_of_rel hxy

/-- An auxiliary relation `r` is *pre-approximating* ($\prec \in \mathrm{PApp}(P)$) if every lower
section $s_\prec(x)$ is nonempty and upward-directed. -/
structure IsPreApproxRel (r : P → P → Prop) : Prop extends IsAuxiliaryRel r where
  /-- Every lower section $s_\prec(x)$ is nonempty. -/
  nonempty_section : ∀ x : P, (auxLowerSection r x).Nonempty
  /-- Every lower section $s_\prec(x)$ is upward-directed. -/
  directedOn_section : ∀ x : P, DirectedOn (· ≤ ·) (auxLowerSection r x)

/-- Unfolding characterization of `Order.IsPreApproxRel`. -/
@[grind =]
theorem isPreApproxRel_iff {r : P → P → Prop} :
    IsPreApproxRel r ↔
      IsAuxiliaryRel r ∧
      (∀ x : P, (auxLowerSection r x).Nonempty) ∧
      (∀ x : P, DirectedOn (· ≤ ·) (auxLowerSection r x)) :=
  ⟨fun h ↦ ⟨h.toIsAuxiliaryRel, h.nonempty_section, h.directedOn_section⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- An auxiliary relation `r` is *approximating* ($\prec \in \mathrm{App}(P)$) if it is
pre-approximating and every element `x : P` is the least upper bound of $s_\prec(x)$. -/
structure IsApproxRel (r : P → P → Prop) : Prop extends IsPreApproxRel r where
  /-- Every element is the least upper bound of its lower section $s_\prec(x)$. -/
  isLUB_section : ∀ x : P, IsLUB (auxLowerSection r x) x

/-- Unfolding characterization of `Order.IsApproxRel`. -/
@[grind =]
theorem isApproxRel_iff {r : P → P → Prop} :
    IsApproxRel r ↔ IsPreApproxRel r ∧ ∀ x : P, IsLUB (auxLowerSection r x) x :=
  ⟨fun h ↦ ⟨h.toIsPreApproxRel, h.isLUB_section⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- The underlying partial order `(· ≤ ·)` is an auxiliary relation. -/
theorem isAuxiliaryRel_le : IsAuxiliaryRel (· ≤ · : P → P → Prop) where
  le_of_rel _ _ h := h
  mono _ _ _ _ hux hxy hyz := (hux.trans hxy).trans hyz
  isBot_rel _ hb x := hb x

/-- The underlying partial order `(· ≤ ·)` is an approximating relation. -/
theorem isApproxRel_le : IsApproxRel (· ≤ · : P → P → Prop) where
  toIsAuxiliaryRel := isAuxiliaryRel_le
  nonempty_section x := ⟨x, le_rfl⟩
  directedOn_section x _ hy _ hz := ⟨x, le_rfl, hy, hz⟩
  isLUB_section _ := ⟨fun _ hy ↦ hy, fun _ hb ↦ hb le_rfl⟩

/-- The way-below relation `Order.WayBelow` is an auxiliary relation on any poset `P`. -/
theorem isAuxiliaryRel_wayBelow : IsAuxiliaryRel (WayBelow : P → P → Prop) where
  le_of_rel _ _ h := h.le_of_preorder
  mono _ _ _ _ hux hxy hyz := hxy.mono hux hyz
  isBot_rel := fun _ hb _ _ _ ⟨d, hd⟩ _ _ _ ↦ ⟨d, hd, hb d⟩

/-- The way-below relation is approximating if and only if `P` is a continuous poset. -/
theorem isApproxRel_wayBelow_iff_isContinuousPreorder :
    IsApproxRel (WayBelow : P → P → Prop) ↔ IsContinuousPreorder P := by
  constructor
  · intro h
    exact ⟨h.nonempty_section, h.directedOn_section, h.isLUB_section⟩
  · intro h
    exact ⟨⟨isAuxiliaryRel_wayBelow, h.nonempty_wayBelow, h.directedOn_wayBelow⟩,
      h.isLUB_wayBelow⟩

/-- In a continuous poset, `Order.WayBelow` satisfies the interpolation property. -/
theorem isInterpolatingRel_wayBelow [IsContinuousPreorder P] :
    IsInterpolatingRel (WayBelow : P → P → Prop) :=
  fun _ _ hxz ↦ hxz.exists_between

end AuxiliaryRelationDefs

/-- The bundled type $\mathrm{Aux}(P)$ of auxiliary relations on a poset `P`, ordered by
graph inclusion. -/
@[ext]
structure AuxRel (P : Type*) [PartialOrder P] where
  /-- The underlying binary relation. -/
  rel : P → P → Prop
  /-- Proof that `rel` is an auxiliary relation. -/
  isAuxiliary : IsAuxiliaryRel rel

namespace AuxRel

/-- The way-below relation as an element of `AuxRel P`. -/
def wayBelow (P : Type*) [PartialOrder P] : AuxRel P :=
  ⟨WayBelow, isAuxiliaryRel_wayBelow⟩

section AuxRelLattice

variable {P : Type*} [PartialOrder P]

instance : FunLike (AuxRel P) P (P → Prop) where
  coe r := r.rel
  coe_injective _ _ h := AuxRel.ext h

@[simp]
theorem rel_eq_coe (r : AuxRel P) : r.rel = r := rfl

instance : PartialOrder (AuxRel P) :=
  PartialOrder.lift (fun r : AuxRel P ↦ r.rel) fun _ _ h ↦ AuxRel.ext h

@[simp]
theorem le_iff {r₁ r₂ : AuxRel P} : r₁ ≤ r₂ ↔ ∀ x y : P, r₁ x y → r₂ x y :=
  Iff.rfl

/-- Arbitrary unions and intersections of auxiliary relations remain auxiliary, making
`AuxRel P` a complete lattice. -/
instance instCompleteLattice : CompleteLattice (AuxRel P) where
  top := ⟨(· ≤ ·), isAuxiliaryRel_le⟩
  le_top r _ _ h := r.isAuxiliary.le_of_rel h
  bot := ⟨fun x _ ↦ IsBot x,
    { le_of_rel := fun _ _ h ↦ h _
      mono := fun _ _ _ _ hux hx _ w ↦ hux.trans (hx w)
      isBot_rel := fun _ hb _ ↦ hb }⟩
  bot_le r _ _ h := r.isAuxiliary.isBot_rel h _
  sup r₁ r₂ := ⟨fun x y ↦ r₁ x y ∨ r₂ x y,
    { le_of_rel := fun _ _ h ↦ h.elim (r₁.isAuxiliary.le_of_rel ·) (r₂.isAuxiliary.le_of_rel ·)
      mono := fun _ _ _ _ hux hxy hyz ↦
        hxy.elim (fun h ↦ Or.inl (r₁.isAuxiliary.mono hux h hyz))
          (fun h ↦ Or.inr (r₂.isAuxiliary.mono hux h hyz))
      isBot_rel := fun _ hb x ↦ Or.inl (r₁.isAuxiliary.isBot_rel hb x) }⟩
  le_sup_left _ _ _ _ h := Or.inl h
  le_sup_right _ _ _ _ h := Or.inr h
  sup_le _ _ _ h₁ h₂ x y h := h.elim (h₁ x y) (h₂ x y)
  inf r₁ r₂ := ⟨fun x y ↦ r₁ x y ∧ r₂ x y,
    { le_of_rel := fun _ _ h ↦ r₁.isAuxiliary.le_of_rel h.1
      mono := fun _ _ _ _ hux hxy hyz ↦
        ⟨r₁.isAuxiliary.mono hux hxy.1 hyz, r₂.isAuxiliary.mono hux hxy.2 hyz⟩
      isBot_rel := fun _ hb x ↦ ⟨r₁.isAuxiliary.isBot_rel hb x, r₂.isAuxiliary.isBot_rel hb x⟩ }⟩
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ x y h := ⟨h₁ x y h, h₂ x y h⟩
  sSup S := ⟨fun x y ↦ IsBot x ∨ ∃ r ∈ S, r x y,
    { le_of_rel := fun _ _ h ↦ h.elim (fun hb ↦ hb _) fun ⟨r, _, hxy⟩ ↦ r.isAuxiliary.le_of_rel hxy
      mono := fun _ _ _ _ hux hxy hyz ↦
        hxy.elim (fun hb ↦ Or.inl fun w ↦ hux.trans (hb w))
          fun ⟨r, hrS, h⟩ ↦ Or.inr ⟨r, hrS, r.isAuxiliary.mono hux h hyz⟩
      isBot_rel := fun _ hb _ ↦ Or.inl hb }⟩
  isLUB_sSup _ :=
    ⟨fun r hr _ _ h ↦ Or.inr ⟨r, hr, h⟩,
      fun r hr _ _ h ↦ h.elim (fun hb ↦ r.isAuxiliary.isBot_rel hb _)
        fun ⟨_, hs, hxy⟩ ↦ hr hs _ _ hxy⟩
  sInf S := ⟨fun x y ↦ x ≤ y ∧ ∀ r ∈ S, r x y,
    { le_of_rel := fun _ _ h ↦ h.1
      mono := fun _ _ _ _ hux hxy hyz ↦
        ⟨(hux.trans hxy.1).trans hyz, fun r hr ↦ r.isAuxiliary.mono hux (hxy.2 r hr) hyz⟩
      isBot_rel := fun _ hb x ↦ ⟨hb x, fun r _ ↦ r.isAuxiliary.isBot_rel hb x⟩ }⟩
  isGLB_sInf _ :=
    ⟨fun r hr _ _ h ↦ h.2 r hr,
      fun r hr _ _ h ↦ ⟨r.isAuxiliary.le_of_rel h, fun _ hs ↦ hr hs _ _ h⟩⟩

@[simp]
theorem coe_top : ((⊤ : AuxRel P) : P → P → Prop) = (· ≤ ·) := rfl

@[simp]
theorem bot_apply (x y : P) : (⊥ : AuxRel P) x y ↔ IsBot x := Iff.rfl

@[simp]
theorem sup_apply (r₁ r₂ : AuxRel P) (x y : P) : (r₁ ⊔ r₂) x y ↔ r₁ x y ∨ r₂ x y := Iff.rfl

@[simp]
theorem inf_apply (r₁ r₂ : AuxRel P) (x y : P) : (r₁ ⊓ r₂) x y ↔ r₁ x y ∧ r₂ x y := Iff.rfl

@[simp]
theorem sSup_apply (S : Set (AuxRel P)) (x y : P) :
    sSup S x y ↔ IsBot x ∨ ∃ r ∈ S, r x y := Iff.rfl

@[simp]
theorem sInf_apply (S : Set (AuxRel P)) (x y : P) :
    sInf S x y ↔ x ≤ y ∧ ∀ r ∈ S, r x y := Iff.rfl

@[simp]
theorem wayBelow_apply (x y : P) : wayBelow P x y ↔ WayBelow x y := Iff.rfl

end AuxRelLattice

end AuxRel

section BasisAndMinimality

variable {P : Type*} [PartialOrder P]

/-- **Basis Lemma**: if for each `x : P` there exists a nonempty directed subset
`D ⊆ {y | WayBelow y x}` with `IsLUB D x`, then `{y | WayBelow y x}` is nonempty, directed, and
has least upper bound `x`; in particular `P` is a continuous poset. -/
theorem isContinuousPreorder_of_exists_directed_subset_wayBelow
    (h : ∀ x : P, ∃ D : Set P, D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧
      D ⊆ {y : P | WayBelow y x} ∧ IsLUB D x) :
    IsContinuousPreorder P := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨D, ⟨d, hd⟩, _, hsub, _⟩ := h x
    exact ⟨d, hsub hd⟩
  · obtain ⟨D, hne, hdir, hsub, hlub⟩ := h x
    intro a ha b hb
    obtain ⟨d₁, hd₁, had₁⟩ := (wayBelow_iff.mp ha) x hne hdir hlub le_rfl
    obtain ⟨d₂, hd₂, hbd₂⟩ := (wayBelow_iff.mp hb) x hne hdir hlub le_rfl
    obtain ⟨d, hd, hd₁d, hd₂d⟩ := hdir d₁ hd₁ d₂ hd₂
    exact ⟨d, hsub hd, had₁.trans hd₁d, hbd₂.trans hd₂d⟩
  · obtain ⟨D, _, _, hsub, hlub⟩ := h x
    exact ⟨fun _ hy ↦ hy.le_of_preorder, fun b hb ↦ hlub.2 fun d hd ↦ hb (hsub hd)⟩

/-- In any poset `P`, the way-below relation is contained in every approximating auxiliary relation
`r`. -/
theorem wayBelow_le_of_isApproxRel {r : P → P → Prop} (hr : IsApproxRel r) {x y : P}
    (hxy : WayBelow x y) : r x y := by
  obtain ⟨d, hd, hxd⟩ := (wayBelow_iff.mp hxy) y (hr.nonempty_section y)
    (hr.directedOn_section y) (hr.isLUB_section y) le_rfl
  exact hr.mono hxd hd le_rfl

/-- In any poset `P`, `WayBelow x y` implies `r x y` for every `r ∈ App(P)`. -/
theorem wayBelow_le_sInf_isApproxRel :
    AuxRel.wayBelow P ≤ sInf {r : AuxRel P | IsApproxRel r} :=
  le_sInf fun _ hr _ _ hxy ↦ wayBelow_le_of_isApproxRel hr hxy

/-- In a continuous poset `P`, the way-below relation equals the intersection of all approximating
auxiliary relations on `P`. -/
theorem wayBelow_eq_sInf_isApproxRel [IsContinuousPreorder P] :
    AuxRel.wayBelow P = sInf {r : AuxRel P | IsApproxRel r} :=
  le_antisymm wayBelow_le_sInf_isApproxRel
    (sInf_le (isApproxRel_wayBelow_iff_isContinuousPreorder.mpr ‹_›))

/-- A poset `P` is continuous if and only if the way-below relation is the smallest approximating
auxiliary relation on `P`. -/
theorem isContinuousPreorder_iff_wayBelow_smallest_approx :
    IsContinuousPreorder P ↔
      IsApproxRel (WayBelow : P → P → Prop) ∧
        ∀ r : P → P → Prop, IsApproxRel r → ∀ x y : P, WayBelow x y → r x y :=
  ⟨fun h ↦ ⟨isApproxRel_wayBelow_iff_isContinuousPreorder.mpr h,
      fun _ hr _ _ hxy ↦ wayBelow_le_of_isApproxRel hr hxy⟩,
    fun h ↦ isApproxRel_wayBelow_iff_isContinuousPreorder.mp h.1⟩

end BasisAndMinimality

section ApproxOperators

variable {P : Type*} [PartialOrder P]

/-- The *upper approximation* $A^{\uparrow \prec} = \{x \in P \mid s_\prec(x) \subseteq
\downarrow A\}$ of a subset `A` with respect to a relation `r`. -/
def upperApprox (r : P → P → Prop) (A : Set P) : Set P :=
  {x : P | auxLowerSection r x ⊆ (lowerClosure A : Set P)}

/-- Unfolding equation for `Order.upperApprox`. -/
theorem upperApprox_def (r : P → P → Prop) (A : Set P) :
    upperApprox r A = {x : P | auxLowerSection r x ⊆ (lowerClosure A : Set P)} := rfl

/-- Membership in `Order.upperApprox`. -/
@[simp, grind =]
theorem mem_upperApprox_iff {r : P → P → Prop} {A : Set P} {x : P} :
    x ∈ upperApprox r A ↔ ∀ y : P, r y x → y ∈ (lowerClosure A : Set P) := Iff.rfl

/-- `upperApprox r` is monotone in the subset argument. -/
theorem upperApprox_mono (r : P → P → Prop) : Monotone (upperApprox r) := by
  intro A B hAB x hx y hyx
  exact lowerClosure_mono hAB (hx hyx)

/-- For any auxiliary relation `r` and subset `A`, `A ⊆ upperApprox r A`. -/
theorem subset_upperApprox {r : P → P → Prop} (hr : IsAuxiliaryRel r) (A : Set P) :
    A ⊆ upperApprox r A :=
  fun _ hxA _ hyx ↦ ⟨_, hxA, hr.le_of_rel hyx⟩

/-- `upperApprox r univ = univ` for any auxiliary relation `r`. -/
@[simp]
theorem upperApprox_univ {r : P → P → Prop} (hr : IsAuxiliaryRel r) : upperApprox r univ = univ :=
  univ_subset_iff.mp (subset_upperApprox hr univ)

/-- Replacing `A` by its lower closure does not change `upperApprox r A`. -/
@[simp]
theorem upperApprox_lowerClosure (r : P → P → Prop) (A : Set P) :
    upperApprox r (lowerClosure A : Set P) = upperApprox r A := by
  have hcl : (lowerClosure (lowerClosure A : Set P) : Set P) = (lowerClosure A : Set P) :=
    Subset.antisymm (fun _ ⟨_, ha, hya⟩ ↦ (lowerClosure A).lower hya ha) subset_lowerClosure
  ext x
  simp only [mem_upperApprox_iff, hcl]

/-- For the partial order `(· ≤ ·)`, `upperApprox (· ≤ ·) A = ↓A`. -/
@[simp]
theorem upperApprox_le_eq (A : Set P) :
    upperApprox (· ≤ ·) A = (lowerClosure A : Set P) := by
  ext x
  refine ⟨fun hx ↦ hx le_rfl, fun hx y hyx ↦ (lowerClosure A).lower hyx hx⟩

/-- For the partial order `(· ≤ ·)`, `lowerApprox (· ≤ ·) A = A`. -/
@[simp]
theorem lowerApprox_le_eq (A : Set P) : lowerApprox (· ≤ ·) A = A := by
  ext x
  simp only [mem_lowerApprox_iff]
  exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, x, hx, le_rfl⟩⟩

/-- For an auxiliary relation `r` and `a : P`, `lowerApprox r (Ici a) = auxUpperSection r a`. -/
@[simp]
theorem lowerApprox_Ici {r : P → P → Prop} (hr : IsAuxiliaryRel r) (a : P) :
    lowerApprox r (Ici a) = auxUpperSection r a := by
  ext x
  simp only [mem_lowerApprox_iff, mem_Ici, mem_auxUpperSection_iff]
  exact ⟨fun ⟨_, y, hay, hyx⟩ ↦ hr.mono hay hyx le_rfl,
    fun hax ↦ ⟨hr.le_of_rel hax, a, le_rfl, hax⟩⟩

/-- For an upper set `A` and an auxiliary relation `r`, `x ∈ lowerApprox r A ↔ ∃ y ∈ A, r y x`. -/
theorem mem_lowerApprox_iff_of_isUpperSet {r : P → P → Prop} (hr : IsAuxiliaryRel r)
    {A : Set P} (hA : IsUpperSet A) {x : P} :
    x ∈ lowerApprox r A ↔ ∃ y ∈ A, r y x := by
  rw [mem_lowerApprox_iff]
  exact ⟨fun h ↦ h.2, fun ⟨y, hyA, hyx⟩ ↦ ⟨hA (hr.le_of_rel hyx) hyA, y, hyA, hyx⟩⟩

/-- For any auxiliary relation `r` and subset `A`, `upperApprox r A` is a lower set. -/
theorem isLowerSet_upperApprox {r : P → P → Prop} (hr : IsAuxiliaryRel r) (A : Set P) :
    IsLowerSet (upperApprox r A) :=
  fun _ _ hab hb _ hy ↦ hb (hr.mono le_rfl hy hab)

/-- For any auxiliary relation `r` and upper set `A`, `lowerApprox r A` is an upper set. -/
theorem isUpperSet_lowerApprox {r : P → P → Prop} (hr : IsAuxiliaryRel r) {A : Set P}
    (hA : IsUpperSet A) : IsUpperSet (lowerApprox r A) := by
  intro a b hab ha
  rw [mem_lowerApprox_iff_of_isUpperSet hr hA] at ha ⊢
  obtain ⟨y, hyA, hya⟩ := ha
  exact ⟨y, hyA, hr.mono le_rfl hya hab⟩

/-- For any relation `r` and lower set `B`, `x ∈ upperApprox r B ↔ ∀ y, r y x → y ∈ B`. -/
theorem mem_upperApprox_iff_of_isLowerSet {r : P → P → Prop} {B : Set P} (hB : IsLowerSet B)
    {x : P} : x ∈ upperApprox r B ↔ ∀ y : P, r y x → y ∈ B := by
  have hcl : (lowerClosure B : Set P) = B :=
    Subset.antisymm (fun _ ⟨_, haB, hya⟩ ↦ hB hya haB) subset_lowerClosure
  simp only [mem_upperApprox_iff, hcl]

/-- Every lower section $s_\prec(x)$ is nonempty if and only if `upperApprox r ∅ = ∅`. -/
theorem nonempty_auxLowerSection_iff_upperApprox_empty (r : P → P → Prop) :
    (∀ x : P, (auxLowerSection r x).Nonempty) ↔ upperApprox r ∅ = ∅ := by
  constructor
  · intro h
    ext x
    simp only [mem_upperApprox_iff, lowerClosure_empty, LowerSet.coe_bot, mem_empty_iff_false,
      iff_false]
    obtain ⟨y, hyx⟩ := h x
    exact fun hx ↦ hx y hyx
  · intro h x
    by_contra hne
    have hmem : x ∈ upperApprox r ∅ := by
      intro y hyx
      exact absurd ⟨y, hyx⟩ hne
    rw [h] at hmem
    exact hmem

/-- `upperApprox r` preserves arbitrary intersections of lower sets. -/
theorem upperApprox_iInter_of_isLowerSet (r : P → P → Prop) {ι : Sort*} (A : ι → Set P)
    (hA : ∀ i, IsLowerSet (A i)) :
    upperApprox r (⋂ i, A i) = ⋂ i, upperApprox r (A i) := by
  have hInter : IsLowerSet (⋂ i, A i) := isLowerSet_iInter hA
  ext x
  simp only [mem_upperApprox_iff_of_isLowerSet hInter, mem_iInter,
    mem_upperApprox_iff_of_isLowerSet (hA _)]
  exact ⟨fun h i y hyx ↦ h y hyx i, fun h y hyx i ↦ h i y hyx⟩

/-- `lowerApprox r` preserves arbitrary unions of upper sets. -/
theorem lowerApprox_iUnion_of_isUpperSet {r : P → P → Prop} (hr : IsAuxiliaryRel r) {ι : Sort*}
    (B : ι → Set P) (hB : ∀ i, IsUpperSet (B i)) :
    lowerApprox r (⋃ i, B i) = ⋃ i, lowerApprox r (B i) := by
  have hUnion : IsUpperSet (⋃ i, B i) := isUpperSet_iUnion hB
  ext x
  simp only [mem_lowerApprox_iff_of_isUpperSet hr hUnion, mem_iUnion,
    mem_lowerApprox_iff_of_isUpperSet hr (hB _)]
  constructor
  · rintro ⟨y, ⟨i, hyi⟩, hyx⟩
    exact ⟨i, y, hyi, hyx⟩
  · rintro ⟨i, y, hyi, hyx⟩
    exact ⟨y, ⟨i, hyi⟩, hyx⟩

/-- The upper approximation operator as a self-map on `LowerSet P`. -/
def upperApproxLowerSet {r : P → P → Prop} (hr : IsAuxiliaryRel r) (A : LowerSet P) :
    LowerSet P :=
  ⟨upperApprox r A, isLowerSet_upperApprox hr A⟩

@[simp]
theorem coe_upperApproxLowerSet {r : P → P → Prop} (hr : IsAuxiliaryRel r) (A : LowerSet P) :
    (upperApproxLowerSet hr A : Set P) = upperApprox r A := rfl

/-- The lower approximation operator as a self-map on `UpperSet P`. -/
def lowerApproxUpperSet {r : P → P → Prop} (hr : IsAuxiliaryRel r) (A : UpperSet P) :
    UpperSet P :=
  ⟨lowerApprox r A, isUpperSet_lowerApprox hr A.upper⟩

@[simp]
theorem coe_lowerApproxUpperSet {r : P → P → Prop} (hr : IsAuxiliaryRel r) (A : UpperSet P) :
    (lowerApproxUpperSet hr A : Set P) = lowerApprox r A := rfl

/-- Adjoint functor theorem for complete lattices (inf-preserving case): a map `f : S → T` from a
complete lattice `S` into a partial order `T` preserves arbitrary infima if and only if `f` admits
a lower adjoint `g : T → S` (`GaloisConnection g f`). -/
theorem exists_lowerAdjoint_iff_preserves_sInf {S T : Type*} [CompleteLattice S] [PartialOrder T]
    {f : S → T} :
    (∃ g : T → S, GaloisConnection g f) ↔
      ∀ (A : Set S), IsGLB (f '' A) (f (sInf A)) := by
  constructor
  · rintro ⟨g, hgc⟩ A
    exact hgc.isGLB_u_image (isGLB_sInf A)
  · intro hglb
    let g : T → S := fun t ↦ sInf {s : S | t ≤ f s}
    refine ⟨g, fun t s ↦ ⟨fun hgs ↦ ?_, fun htfs ↦ sInf_le htfs⟩⟩
    have hfmono : Monotone f := by
      intro a b hab
      have hpair := hglb {a, b}
      have hsInf : sInf ({a, b} : Set S) = a := by
        rw [sInf_pair, inf_eq_left.mpr hab]
      rw [hsInf] at hpair
      exact hpair.1 ⟨b, by simp, rfl⟩
    have h1 := (hglb {u : S | t ≤ f u}).2 (by
      rintro _ ⟨u, hu, rfl⟩
      exact hu)
    exact h1.trans (hfmono hgs)

/-- Adjoint functor theorem for complete lattices (sup-preserving case): a map `g : T → S` from a
complete lattice `T` into a partial order `S` preserves arbitrary suprema if and only if `g` admits
an upper adjoint `f : S → T` (`GaloisConnection g f`). -/
theorem exists_upperAdjoint_iff_preserves_sSup {T S : Type*} [CompleteLattice T] [PartialOrder S]
    {g : T → S} :
    (∃ f : S → T, GaloisConnection g f) ↔
      ∀ (A : Set T), IsLUB (g '' A) (g (sSup A)) := by
  constructor
  · rintro ⟨f, hgc⟩ A
    exact hgc.isLUB_l_image (isLUB_sSup A)
  · intro hlub
    let f : S → T := fun s ↦ sSup {t : T | g t ≤ s}
    refine ⟨f, fun t s ↦ ⟨fun hgts ↦ le_sSup hgts, fun htf ↦ ?_⟩⟩
    have hgmono : Monotone g := by
      intro a b hab
      have hpair := hlub {a, b}
      have hsSup : sSup ({a, b} : Set T) = b := by
        rw [sSup_pair, sup_eq_right.mpr hab]
      rw [hsSup] at hpair
      exact hpair.1 ⟨a, by simp, rfl⟩
    have h1 := (hlub {u : T | g u ≤ s}).2 (by
      rintro _ ⟨u, hu, rfl⟩
      exact hu)
    exact (hgmono htf).trans h1

/-- The monotone map `upperApproxLowerSet hr : LowerSet P → LowerSet P` admits a lower adjoint. -/
theorem exists_lowerAdjoint_upperApprox {r : P → P → Prop} (hr : IsAuxiliaryRel r) :
    ∃ g : LowerSet P → LowerSet P, GaloisConnection g (upperApproxLowerSet hr) := by
  rw [exists_lowerAdjoint_iff_preserves_sInf]
  intro S
  have heq : upperApproxLowerSet hr (sInf S) = sInf (upperApproxLowerSet hr '' S) := by
    apply LowerSet.ext
    change upperApprox r (⋂ A ∈ S, (A : Set P)) = ⋂ B ∈ upperApproxLowerSet hr '' S, (B : Set P)
    rw [biInter_image]
    have h1 : (⋂ A ∈ S, (A : Set P)) = ⋂ A : S, (A.val : Set P) := by
      ext x; simp
    have h2 : (⋂ A ∈ S, (upperApproxLowerSet hr A : Set P)) =
        ⋂ A : S, upperApprox r (A.val : Set P) := by
      ext x; simp
    rw [h1, h2]
    exact upperApprox_iInter_of_isLowerSet r (fun A : S ↦ (A.val : Set P)) (fun A ↦ A.val.lower)
  rw [heq]
  exact isGLB_sInf _

/-- The monotone map `lowerApproxUpperSet hr` on upper sets ordered by inclusion
(`(UpperSet P)ᵒᵈ`, where `A ≤ B ↔ (A : Set P) ⊆ B`) admits an upper adjoint. -/
theorem exists_upperAdjoint_lowerApprox {r : P → P → Prop} (hr : IsAuxiliaryRel r) :
    ∃ f : (UpperSet P)ᵒᵈ → (UpperSet P)ᵒᵈ,
      GaloisConnection
        (fun A : (UpperSet P)ᵒᵈ ↦ OrderDual.toDual (lowerApproxUpperSet hr (OrderDual.ofDual A)))
        f := by
  let g : (UpperSet P)ᵒᵈ → (UpperSet P)ᵒᵈ :=
    fun A ↦ OrderDual.toDual (lowerApproxUpperSet hr (OrderDual.ofDual A))
  change ∃ f : (UpperSet P)ᵒᵈ → (UpperSet P)ᵒᵈ, GaloisConnection g f
  rw [exists_upperAdjoint_iff_preserves_sSup]
  intro S
  have heq : g (sSup S) = sSup (g '' S) := by
    apply OrderDual.ofDual.injective
    apply UpperSet.ext
    have hL : ((OrderDual.ofDual (g (sSup S)) : UpperSet P) : Set P) =
        lowerApprox r (⋃ A : S, ((OrderDual.ofDual A.val : UpperSet P) : Set P)) := by
      have hsup : OrderDual.ofDual (sSup S) = sInf (OrderDual.toDual ⁻¹' S) := rfl
      change lowerApprox r ((OrderDual.ofDual (sSup S) : UpperSet P) : Set P) = _
      rw [hsup, UpperSet.coe_sInf]
      congr 1
      ext x
      simp only [mem_iUnion, mem_preimage]
      constructor
      · rintro ⟨U, hU, hx⟩; exact ⟨⟨OrderDual.toDual U, hU⟩, hx⟩
      · rintro ⟨⟨A, hAS⟩, hx⟩; exact ⟨OrderDual.ofDual A, hAS, hx⟩
    have hR : ((OrderDual.ofDual (sSup (g '' S)) : UpperSet P) : Set P) =
        ⋃ A : S, lowerApprox r ((OrderDual.ofDual A.val : UpperSet P) : Set P) := by
      have hsup : OrderDual.ofDual (sSup (g '' S)) = sInf (OrderDual.toDual ⁻¹' (g '' S)) := rfl
      rw [hsup, UpperSet.coe_sInf]
      ext x
      simp only [mem_iUnion, mem_preimage, mem_image]
      constructor
      · rintro ⟨U, ⟨A, hAS, hAU⟩, hx⟩
        have hUeq : U = lowerApproxUpperSet hr (OrderDual.ofDual A) :=
          congrArg OrderDual.ofDual hAU.symm
        subst hUeq
        exact ⟨⟨A, hAS⟩, hx⟩
      · rintro ⟨⟨A, hAS⟩, hx⟩
        exact ⟨lowerApproxUpperSet hr (OrderDual.ofDual A), ⟨A, hAS, rfl⟩, hx⟩
    rw [hL, hR]
    exact lowerApprox_iUnion_of_isUpperSet hr
      (fun A : S ↦ ((OrderDual.ofDual A.val : UpperSet P) : Set P))
      (fun A ↦ (OrderDual.ofDual A.val).upper)
  rw [heq]
  exact isLUB_sSup _

/-- For any auxiliary relation `r` and subset `A`, `lowerApprox r A ∪ upperApprox r Aᶜ = univ`. -/
theorem lowerApprox_union_upperApprox_compl {r : P → P → Prop} (hr : IsAuxiliaryRel r) (A : Set P) :
    lowerApprox r A ∪ upperApprox r Aᶜ = univ := by
  ext x
  simp only [mem_union, mem_univ, iff_true]
  by_cases hx : x ∈ lowerApprox r A
  · exact Or.inl hx
  · right
    rw [mem_lowerApprox_iff] at hx
    by_cases hxA : x ∈ A
    · intro y hyx
      have hyAc : y ∈ Aᶜ := fun hyA ↦ hx ⟨hxA, y, hyA, hyx⟩
      exact subset_lowerClosure hyAc
    · exact subset_upperApprox hr Aᶜ hxA

/-- For any auxiliary relation `r` and upper set `A`, `lowerApprox r A` and `upperApprox r Aᶜ` are
disjoint (hence form a partition of `P`). -/
theorem disjoint_lowerApprox_upperApprox_compl {r : P → P → Prop} (hr : IsAuxiliaryRel r)
    {A : Set P} (hA : IsUpperSet A) :
    Disjoint (lowerApprox r A) (upperApprox r Aᶜ) := by
  rw [Set.disjoint_left]
  intro x hxL hxU
  rw [mem_lowerApprox_iff_of_isUpperSet hr hA] at hxL
  rw [mem_upperApprox_iff_of_isLowerSet hA.compl] at hxU
  obtain ⟨y, hyA, hyx⟩ := hxL
  exact hxU y hyx hyA

/-- For an auxiliary relation `r` and upper set `A`, `(lowerApprox r A)ᶜ = upperApprox r Aᶜ`. -/
theorem compl_lowerApprox_of_isUpperSet {r : P → P → Prop} (hr : IsAuxiliaryRel r)
    {A : Set P} (hA : IsUpperSet A) :
    (lowerApprox r A)ᶜ = upperApprox r Aᶜ := by
  ext x
  constructor
  · intro hx
    have hmem : x ∈ lowerApprox r A ∪ upperApprox r Aᶜ := by
      rw [lowerApprox_union_upperApprox_compl hr A]; trivial
    exact hmem.resolve_left hx
  · intro hx hxL
    exact Set.disjoint_left.mp (disjoint_lowerApprox_upperApprox_compl hr hA) hxL hx

/-- For an auxiliary relation `r` and lower set `B`, `(upperApprox r B)ᶜ = lowerApprox r Bᶜ`. -/
theorem compl_upperApprox_of_isLowerSet {r : P → P → Prop} (hr : IsAuxiliaryRel r)
    {B : Set P} (hB : IsLowerSet B) :
    (upperApprox r B)ᶜ = lowerApprox r Bᶜ := by
  have h := compl_lowerApprox_of_isUpperSet hr hB.compl
  rw [compl_compl] at h
  rw [← h, compl_compl]

/-- **Characterization of Interpolation (lower approximation form)**: an auxiliary relation `r`
satisfies (INT) if and only if `lowerApprox r` is idempotent on all upper sets. -/
theorem isInterpolatingRel_iff_lowerApprox_idempotent {r : P → P → Prop} (hr : IsAuxiliaryRel r) :
    IsInterpolatingRel r ↔
      ∀ A : Set P, IsUpperSet A → lowerApprox r (lowerApprox r A) = lowerApprox r A := by
  constructor
  · intro hint A hA
    refine Subset.antisymm (lowerApprox_subset r _) fun x hx ↦ ?_
    have hLA : IsUpperSet (lowerApprox r A) := isUpperSet_lowerApprox hr hA
    rw [mem_lowerApprox_iff_of_isUpperSet hr hLA]
    rw [mem_lowerApprox_iff_of_isUpperSet hr hA] at hx
    obtain ⟨y, hyA, hyx⟩ := hx
    obtain ⟨z, hyz, hzx⟩ := hint hyx
    exact ⟨z, (mem_lowerApprox_iff_of_isUpperSet hr hA).mpr ⟨y, hyA, hyz⟩, hzx⟩
  · intro hid x y hxy
    have hy : y ∈ lowerApprox r (Ici x) := by
      rw [lowerApprox_Ici hr]
      exact hxy
    rw [← hid (Ici x) (IsUpperSet.Ici x)] at hy
    rw [mem_lowerApprox_iff_of_isUpperSet hr (isUpperSet_lowerApprox hr (IsUpperSet.Ici x))] at hy
    obtain ⟨z, hz, hzy⟩ := hy
    rw [lowerApprox_Ici hr] at hz
    exact ⟨z, hz, hzy⟩

/-- **Characterization of Interpolation (upper approximation form)**: an auxiliary relation `r`
satisfies (INT) if and only if `upperApprox r` is idempotent on all lower sets. -/
theorem isInterpolatingRel_iff_upperApprox_idempotent {r : P → P → Prop} (hr : IsAuxiliaryRel r) :
    IsInterpolatingRel r ↔
      ∀ B : Set P, IsLowerSet B → upperApprox r (upperApprox r B) = upperApprox r B := by
  rw [isInterpolatingRel_iff_lowerApprox_idempotent hr]
  constructor
  · intro h B hB
    have h1 := h Bᶜ hB.compl
    have h2 : (lowerApprox r (lowerApprox r Bᶜ))ᶜ = (lowerApprox r Bᶜ)ᶜ := congrArg compl h1
    rw [compl_lowerApprox_of_isUpperSet hr (isUpperSet_lowerApprox hr hB.compl),
      compl_lowerApprox_of_isUpperSet hr hB.compl, compl_compl] at h2
    exact h2
  · intro h A hA
    have h1 := h Aᶜ hA.compl
    have h2 : (upperApprox r (upperApprox r Aᶜ))ᶜ = (upperApprox r Aᶜ)ᶜ := congrArg compl h1
    rw [compl_upperApprox_of_isLowerSet hr (isLowerSet_upperApprox hr Aᶜ),
      compl_upperApprox_of_isLowerSet hr hA.compl, compl_compl] at h2
    exact h2

/-- An auxiliary relation `r` satisfies (INT) if and only if `upperApproxLowerSet hr` is a closure
operator (monotone, extensive, idempotent) on `LowerSet P`. -/
theorem isInterpolatingRel_iff_isClosureOperator_upperApprox {r : P → P → Prop}
    (hr : IsAuxiliaryRel r) :
    IsInterpolatingRel r ↔
      Monotone (upperApproxLowerSet hr) ∧
      (∀ B : LowerSet P, B ≤ upperApproxLowerSet hr B) ∧
      (∀ B : LowerSet P, upperApproxLowerSet hr (upperApproxLowerSet hr B) =
        upperApproxLowerSet hr B) := by
  rw [isInterpolatingRel_iff_upperApprox_idempotent hr]
  constructor
  · intro hid
    refine ⟨fun _ _ hAB ↦ upperApprox_mono r hAB,
      fun B ↦ subset_upperApprox hr B,
      fun B ↦ LowerSet.ext (hid B B.lower)⟩
  · rintro ⟨_, _, hid⟩ B hB
    exact congrArg SetLike.coe (hid ⟨B, hB⟩)

/-- An auxiliary relation `r` satisfies (INT) if and only if `lowerApproxUpperSet hr` is a kernel
(interior) operator on `(UpperSet P)ᵒᵈ` (upper sets ordered by inclusion `⊆`). -/
theorem isInterpolatingRel_iff_isKernelOperator_lowerApprox {r : P → P → Prop}
    (hr : IsAuxiliaryRel r) :
    IsInterpolatingRel r ↔
      (∀ A B : UpperSet P, (A : Set P) ⊆ B →
        (lowerApproxUpperSet hr A : Set P) ⊆ lowerApproxUpperSet hr B) ∧
      (∀ A : UpperSet P, (lowerApproxUpperSet hr A : Set P) ⊆ A) ∧
      (∀ A : UpperSet P, lowerApproxUpperSet hr (lowerApproxUpperSet hr A) =
        lowerApproxUpperSet hr A) := by
  rw [isInterpolatingRel_iff_lowerApprox_idempotent hr]
  constructor
  · intro hid
    refine ⟨fun _ _ hAB ↦ lowerApprox_mono r hAB,
      fun A ↦ lowerApprox_subset r A,
      fun A ↦ UpperSet.ext (hid A A.upper)⟩
  · rintro ⟨_, _, hid⟩ A hA
    exact congrArg SetLike.coe (hid ⟨A, hA⟩)

/-- `upperApprox` is antitone in the auxiliary relation. -/
theorem upperApprox_anti_rel {r₁ r₂ : P → P → Prop} (h : ∀ x y, r₁ x y → r₂ x y) (A : Set P) :
    upperApprox r₂ A ⊆ upperApprox r₁ A :=
  fun x hx y hyx ↦ hx (h y x hyx)

/-- Upper approximation maps binary joins in `AuxRel P` to binary intersections. -/
theorem upperApprox_sup_rel (r₁ r₂ : AuxRel P) (A : Set P) :
    upperApprox r₁ A ∩ upperApprox r₂ A = upperApprox (r₁ ⊔ r₂) A := by
  ext x
  simp only [mem_inter_iff, mem_upperApprox_iff]
  constructor
  · rintro ⟨h₁, h₂⟩ y (hy₁ | hy₂)
    · exact h₁ y hy₁
    · exact h₂ y hy₂
  · intro h
    exact ⟨fun y hy ↦ h y (Or.inl hy), fun y hy ↦ h y (Or.inr hy)⟩

/-- Lower approximation maps binary joins in `AuxRel P` to binary unions. -/
theorem lowerApprox_sup_rel (r₁ r₂ : AuxRel P) (A : Set P) :
    lowerApprox r₁ A ∪ lowerApprox r₂ A = lowerApprox (r₁ ⊔ r₂) A := by
  ext x
  simp only [mem_union, mem_lowerApprox_iff]
  constructor
  · rintro (⟨hxA, y, hyA, hyx⟩ | ⟨hxA, y, hyA, hyx⟩)
    · exact ⟨hxA, y, hyA, Or.inl hyx⟩
    · exact ⟨hxA, y, hyA, Or.inr hyx⟩
  · rintro ⟨hxA, y, hyA, hyx | hyx⟩
    · exact Or.inl ⟨hxA, y, hyA, hyx⟩
    · exact Or.inr ⟨hxA, y, hyA, hyx⟩

/-- Lower approximation maps binary meets in `AuxRel P` to binary intersections on
downward-directed subsets `A`. -/
theorem lowerApprox_inf_rel_of_directedOn (r₁ r₂ : AuxRel P) {A : Set P}
    (hfilt : DirectedOn (· ≥ ·) A) :
    lowerApprox r₁ A ∩ lowerApprox r₂ A = lowerApprox (r₁ ⊓ r₂) A := by
  refine Subset.antisymm ?_
    (subset_inter (lowerApprox_mono_rel (fun _ _ h ↦ h.1) A)
      (lowerApprox_mono_rel (fun _ _ h ↦ h.2) A))
  intro x hx
  simp only [mem_inter_iff, mem_lowerApprox_iff] at hx ⊢
  obtain ⟨⟨hxA, y₁, hy₁A, hy₁x⟩, ⟨_, y₂, hy₂A, hy₂x⟩⟩ := hx
  obtain ⟨z, hzA, hzy₁, hzy₂⟩ := hfilt y₁ hy₁A y₂ hy₂A
  exact ⟨hxA, z, hzA, r₁.isAuxiliary.mono hzy₁ hy₁x le_rfl, r₂.isAuxiliary.mono hzy₂ hy₂x le_rfl⟩

end ApproxOperators

end Order
