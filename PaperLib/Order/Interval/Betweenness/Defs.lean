module

public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Strict Ternary Betweenness Postulates, Segments, and Lines

Axiomatic foundations of strict ternary betweenness relations, closed segments, and Chen--Chvátal
lines on arbitrary types, including postulates **A**--**E**, **B'**, **1**, **2**, **3**, **2'**,
**3'**, and **9**, the composite classes of Huntington--Kline betweennesses, pre-betweennesses,
pseudometric betweennesses, and strict cycle orders, their invariance under ternary relation
isomorphism, and basic derived transitivity and single-line properties.

## Main declarations

- `Order.Betweenness.RelIso`: ternary relation isomorphism with `refl`, `symm`, and `trans`.
- `Order.Betweenness.IsSymmetricEnds`, `Order.Betweenness.IsTripleTotal`,
  `Order.Betweenness.IsRightAsymm`, `Order.Betweenness.IsLeftAsymm`,
  `Order.Betweenness.IsStrictTriple`, `Order.Betweenness.IsCyclicShift`,
  `Order.Betweenness.IsOuterTrans`, `Order.Betweenness.IsInnerRightTrans`,
  `Order.Betweenness.IsInnerMidTrans`, `Order.Betweenness.IsInnerLeftTrans`,
  `Order.Betweenness.IsInnerShiftTrans`, `Order.Betweenness.IsPointSplit`: postulates **A**--**E**,
  **1**, **2**, **3**, **2'**, **3'**, and **9**.
- `Order.Betweenness.IsBetweenness`, `Order.Betweenness.IsPreBetweenness`,
  `Order.Betweenness.IsPseudometricBetweenness`, `Order.Betweenness.IsStrictCycleOrder`: composite
  betweenness and strict cycle order classes, plus `closedSegment`, `line`, and `HasUniqueLine`.

## References

* Guillermo Gamboa Quintero, Martín Matamala, Juan Pablo Peña, *A characterization of locally
  ordered ternary relations in terms of digraphs*, arXiv:2509.11956 (2025) (source licensed
  under CC BY 4.0).
-/

namespace Order.Betweenness

@[expose] public section

section RelIso

/-- Bundled isomorphism between ternary relations $r_1$ on $\alpha$ and $r_2$ on $\beta$. -/
@[ext]
structure RelIso {α β : Type*} (r₁ : α → α → α → Prop) (r₂ : β → β → β → Prop)
    extends α ≃ β where
  /-- Preservation and reflection of the ternary relation across `toEquiv`. -/
  map_rel_iff' : ∀ {a b c : α}, r₂ (toEquiv a) (toEquiv b) (toEquiv c) ↔ r₁ a b c

namespace RelIso

variable {α β γ : Type*} {r₁ : α → α → α → Prop} {r₂ : β → β → β → Prop}
  {r₃ : γ → γ → γ → Prop}

/-- Function coercion of a ternary relation isomorphism via its underlying `Equiv`. -/
instance instCoeFun : CoeFun (RelIso r₁ r₂) (fun _ ↦ α → β) := ⟨fun e ↦ e.toEquiv⟩

@[simp] lemma mk_apply (e : α ≃ β) (h : ∀ {a b c : α}, r₂ (e a) (e b) (e c) ↔ r₁ a b c)
    (a : α) : (⟨e, h⟩ : RelIso r₁ r₂) a = e a := rfl

lemma map_rel_iff (e : RelIso r₁ r₂) {a b c : α} : r₂ (e a) (e b) (e c) ↔ r₁ a b c :=
  e.map_rel_iff'

@[simp] lemma injective (e : RelIso r₁ r₂) : Function.Injective e := e.toEquiv.injective

@[simp] lemma surjective (e : RelIso r₁ r₂) : Function.Surjective e := e.toEquiv.surjective

@[simp] lemma bijective (e : RelIso r₁ r₂) : Function.Bijective e := e.toEquiv.bijective

lemma apply_eq_iff_eq (e : RelIso r₁ r₂) {x y : α} : e x = e y ↔ x = y :=
  e.toEquiv.apply_eq_iff_eq

/-- Identity isomorphism of a ternary relation `r`. -/
def refl (r : α → α → α → Prop) : RelIso r r := ⟨Equiv.refl α, Iff.rfl⟩

lemma refl_def (r : α → α → α → Prop) : refl r = ⟨Equiv.refl α, Iff.rfl⟩ := rfl

@[simp, grind =] lemma refl_apply {r : α → α → α → Prop} (a : α) : refl r a = a := rfl

/-- Inverse of a ternary relation isomorphism. -/
def symm (e : RelIso r₁ r₂) : RelIso r₂ r₁ where
  toEquiv := e.toEquiv.symm
  map_rel_iff' {a b c} := by
    rw [← e.map_rel_iff, e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply,
      e.toEquiv.apply_symm_apply]

lemma symm_def (e : RelIso r₁ r₂) : e.symm.toEquiv = e.toEquiv.symm := rfl

@[simp, grind =] lemma symm_apply_apply (e : RelIso r₁ r₂) (a : α) : e.symm (e a) = a :=
  e.toEquiv.symm_apply_apply a

@[simp, grind =] lemma apply_symm_apply (e : RelIso r₁ r₂) (b : β) : e (e.symm b) = b :=
  e.toEquiv.apply_symm_apply b

@[simp] lemma symm_symm (e : RelIso r₁ r₂) : e.symm.symm = e := rfl

lemma symm_map_rel_iff (e : RelIso r₁ r₂) {a b c : β} :
    r₁ (e.symm a) (e.symm b) (e.symm c) ↔ r₂ a b c := e.symm.map_rel_iff

/-- Composition of two ternary relation isomorphisms. -/
def trans (e₁ : RelIso r₁ r₂) (e₂ : RelIso r₂ r₃) : RelIso r₁ r₃ :=
  ⟨e₁.toEquiv.trans e₂.toEquiv, e₂.map_rel_iff.trans e₁.map_rel_iff⟩

lemma trans_def (e₁ : RelIso r₁ r₂) (e₂ : RelIso r₂ r₃) :
    (e₁.trans e₂).toEquiv = e₁.toEquiv.trans e₂.toEquiv := rfl

@[simp, grind =] lemma trans_apply (e₁ : RelIso r₁ r₂) (e₂ : RelIso r₂ r₃) (a : α) :
    e₁.trans e₂ a = e₂ (e₁ a) := rfl

end RelIso

end RelIso

section Postulates

variable {V W : Type*} {r : V → V → V → Prop} {r₁ : V → V → V → Prop} {r₂ : W → W → W → Prop}

/-- Huntington--Kline Postulate **A** (endpoint symmetry): $r(a, b, c) \implies r(c, b, a)$. -/
def IsSymmetricEnds (r : V → V → V → Prop) : Prop := ∀ ⦃a b c : V⦄, r a b c → r c b a

lemma isSymmetricEnds_def (r : V → V → V → Prop) :
    IsSymmetricEnds r = ∀ ⦃a b c : V⦄, r a b c → r c b a := rfl

@[simp, grind =] lemma isSymmetricEnds_iff :
    IsSymmetricEnds r ↔ ∀ ⦃a b c : V⦄, r a b c → r c b a := Iff.rfl

lemma IsSymmetricEnds.symm (hr : IsSymmetricEnds r) {a b c : V} (h : r a b c) : r c b a := hr h

lemma IsSymmetricEnds.comm (hr : IsSymmetricEnds r) {a b c : V} : r a b c ↔ r c b a :=
  ⟨fun h ↦ hr h, fun h ↦ hr h⟩

/-- Invariance of `IsSymmetricEnds` under ternary relation isomorphism. -/
theorem RelIso.isSymmetricEnds_iff (e : RelIso r₁ r₂) : IsSymmetricEnds r₁ ↔ IsSymmetricEnds r₂ :=
  ⟨fun hr _ _ _ h ↦ e.symm.map_rel_iff.mp (hr (e.symm.map_rel_iff.mpr h)),
    fun hr _ _ _ h ↦ e.map_rel_iff.mp (hr (e.map_rel_iff.mpr h))⟩

/-- Huntington--Kline Postulate **B** (triple totality on pairwise distinct points). -/
def IsTripleTotal (r : V → V → V → Prop) : Prop :=
  ∀ ⦃a b c : V⦄, a ≠ b → b ≠ c → a ≠ c →
    r a b c ∨ r a c b ∨ r b a c ∨ r b c a ∨ r c a b ∨ r c b a

lemma isTripleTotal_def (r : V → V → V → Prop) :
    IsTripleTotal r = ∀ ⦃a b c : V⦄, a ≠ b → b ≠ c → a ≠ c →
      r a b c ∨ r a c b ∨ r b a c ∨ r b c a ∨ r c a b ∨ r c b a := rfl

@[simp, grind =] lemma isTripleTotal_iff :
    IsTripleTotal r ↔ ∀ ⦃a b c : V⦄, a ≠ b → b ≠ c → a ≠ c →
      r a b c ∨ r a c b ∨ r b a c ∨ r b c a ∨ r c a b ∨ r c b a := Iff.rfl

lemma IsTripleTotal.total (hr : IsTripleTotal r) {a b c : V} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) : r a b c ∨ r a c b ∨ r b a c ∨ r b c a ∨ r c a b ∨ r c b a := hr hab hbc hac

private lemma RelIso.isTripleTotal_imp {A B : Type*} {s₁ : A → A → A → Prop}
    {s₂ : B → B → B → Prop} (e : RelIso s₁ s₂) (hr : IsTripleTotal s₁) : IsTripleTotal s₂ := by
  intro a b c hab hbc hac; simpa only [e.symm.map_rel_iff] using
    hr (e.symm.injective.ne hab) (e.symm.injective.ne hbc) (e.symm.injective.ne hac)

/-- Invariance of `IsTripleTotal` under ternary relation isomorphism. -/
theorem RelIso.isTripleTotal_iff (e : RelIso r₁ r₂) : IsTripleTotal r₁ ↔ IsTripleTotal r₂ :=
  ⟨e.isTripleTotal_imp, e.symm.isTripleTotal_imp⟩

/-- Huntington--Kline Postulate **C** (right asymmetry): $r(a, b, c) \implies \neg r(a, c, b)$. -/
def IsRightAsymm (r : V → V → V → Prop) : Prop := ∀ ⦃a b c : V⦄, r a b c → ¬ r a c b

lemma isRightAsymm_def (r : V → V → V → Prop) :
    IsRightAsymm r = ∀ ⦃a b c : V⦄, r a b c → ¬ r a c b := rfl

@[simp, grind =] lemma isRightAsymm_iff :
    IsRightAsymm r ↔ ∀ ⦃a b c : V⦄, r a b c → ¬ r a c b := Iff.rfl

lemma IsRightAsymm.asymm (hr : IsRightAsymm r) {a b c : V} (h : r a b c) : ¬ r a c b := hr h

/-- Invariance of `IsRightAsymm` under ternary relation isomorphism. -/
theorem RelIso.isRightAsymm_iff (e : RelIso r₁ r₂) : IsRightAsymm r₁ ↔ IsRightAsymm r₂ :=
  ⟨fun hr _ _ _ h₁ h₂ ↦ hr (e.symm.map_rel_iff.mpr h₁) (e.symm.map_rel_iff.mpr h₂),
    fun hr _ _ _ h₁ h₂ ↦ hr (e.map_rel_iff.mpr h₁) (e.map_rel_iff.mpr h₂)⟩

/-- Dual Postulate **C'** (left asymmetry): $r(a, b, c) \implies \neg r(b, a, c)$. -/
def IsLeftAsymm (r : V → V → V → Prop) : Prop := ∀ ⦃a b c : V⦄, r a b c → ¬ r b a c

lemma isLeftAsymm_def (r : V → V → V → Prop) :
    IsLeftAsymm r = ∀ ⦃a b c : V⦄, r a b c → ¬ r b a c := rfl

@[simp, grind =] lemma isLeftAsymm_iff :
    IsLeftAsymm r ↔ ∀ ⦃a b c : V⦄, r a b c → ¬ r b a c := Iff.rfl

lemma IsLeftAsymm.asymm (hr : IsLeftAsymm r) {a b c : V} (h : r a b c) : ¬ r b a c := hr h

/-- Invariance of `IsLeftAsymm` under ternary relation isomorphism. -/
theorem RelIso.isLeftAsymm_iff (e : RelIso r₁ r₂) : IsLeftAsymm r₁ ↔ IsLeftAsymm r₂ :=
  ⟨fun hr _ _ _ h₁ h₂ ↦ hr (e.symm.map_rel_iff.mpr h₁) (e.symm.map_rel_iff.mpr h₂),
    fun hr _ _ _ h₁ h₂ ↦ hr (e.map_rel_iff.mpr h₁) (e.map_rel_iff.mpr h₂)⟩

/-- Huntington--Kline Postulate **D** (strictness): $r(a, b, c)$ forces pairwise distinctness. -/
def IsStrictTriple (r : V → V → V → Prop) : Prop :=
  ∀ ⦃a b c : V⦄, r a b c → a ≠ b ∧ b ≠ c ∧ a ≠ c

lemma isStrictTriple_def (r : V → V → V → Prop) :
    IsStrictTriple r = ∀ ⦃a b c : V⦄, r a b c → a ≠ b ∧ b ≠ c ∧ a ≠ c := rfl

@[simp, grind =] lemma isStrictTriple_iff :
    IsStrictTriple r ↔ ∀ ⦃a b c : V⦄, r a b c → a ≠ b ∧ b ≠ c ∧ a ≠ c := Iff.rfl

lemma IsStrictTriple.pairwise_ne (hr : IsStrictTriple r) {a b c : V} (h : r a b c) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c := hr h

lemma IsStrictTriple.ne_left (hr : IsStrictTriple r) {a b c : V} (h : r a b c) : a ≠ b := (hr h).1

lemma IsStrictTriple.ne_right (hr : IsStrictTriple r) {a b c : V} (h : r a b c) : b ≠ c :=
  (hr h).2.1

lemma IsStrictTriple.ne_ends (hr : IsStrictTriple r) {a b c : V} (h : r a b c) : a ≠ c := (hr h).2.2

lemma IsStrictTriple.not_self_left (hr : IsStrictTriple r) {a c : V} : ¬ r a a c :=
  fun h ↦ (hr h).1 rfl

lemma IsStrictTriple.not_self_right (hr : IsStrictTriple r) {a c : V} : ¬ r a c c :=
  fun h ↦ (hr h).2.1 rfl

lemma IsStrictTriple.not_self_ends (hr : IsStrictTriple r) {a b : V} : ¬ r a b a :=
  fun h ↦ (hr h).2.2 rfl

/-- Invariance of `IsStrictTriple` under ternary relation isomorphism. -/
theorem RelIso.isStrictTriple_iff (e : RelIso r₁ r₂) : IsStrictTriple r₁ ↔ IsStrictTriple r₂ :=
  ⟨fun hr _ _ _ h ↦ by
      simpa only [ne_eq, e.symm.apply_eq_iff_eq] using hr (e.symm.map_rel_iff.mpr h),
    fun hr _ _ _ h ↦ by simpa only [ne_eq, e.apply_eq_iff_eq] using hr (e.map_rel_iff.mpr h)⟩

/-- Huntington Postulate **E** (cyclic shift): $r(a, b, c) \implies r(b, c, a)$. -/
def IsCyclicShift (r : V → V → V → Prop) : Prop := ∀ ⦃a b c : V⦄, r a b c → r b c a

lemma isCyclicShift_def (r : V → V → V → Prop) :
    IsCyclicShift r = ∀ ⦃a b c : V⦄, r a b c → r b c a := rfl

@[simp, grind =] lemma isCyclicShift_iff :
    IsCyclicShift r ↔ ∀ ⦃a b c : V⦄, r a b c → r b c a := Iff.rfl

lemma IsCyclicShift.cyclic_left (hr : IsCyclicShift r) {a b c : V} (h : r a b c) : r b c a := hr h

lemma IsCyclicShift.cyclic_right (hr : IsCyclicShift r) {a b c : V} (h : r a b c) : r c a b :=
  hr (hr h)

lemma IsCyclicShift.cyclic_iff (hr : IsCyclicShift r) {a b c : V} : r a b c ↔ r b c a :=
  ⟨fun h ↦ hr h, fun h ↦ hr.cyclic_right h⟩

/-- Invariance of `IsCyclicShift` under ternary relation isomorphism. -/
theorem RelIso.isCyclicShift_iff (e : RelIso r₁ r₂) : IsCyclicShift r₁ ↔ IsCyclicShift r₂ :=
  ⟨fun hr _ _ _ h ↦ e.symm.map_rel_iff.mp (hr (e.symm.map_rel_iff.mpr h)),
    fun hr _ _ _ h ↦ e.map_rel_iff.mp (hr (e.map_rel_iff.mpr h))⟩

/-- Postulate **1** (outer transitivity): $r(a, b, c) \wedge r(b, c, x) \implies r(a, b, x)$. -/
def IsOuterTrans (r : V → V → V → Prop) : Prop := ∀ ⦃a b c x : V⦄, r a b c → r b c x → r a b x

lemma isOuterTrans_def (r : V → V → V → Prop) :
    IsOuterTrans r = ∀ ⦃a b c x : V⦄, r a b c → r b c x → r a b x := rfl

@[simp, grind =] lemma isOuterTrans_iff :
    IsOuterTrans r ↔ ∀ ⦃a b c x : V⦄, r a b c → r b c x → r a b x := Iff.rfl

lemma IsOuterTrans.outer_trans (hr : IsOuterTrans r) {a b c x : V} (h₁ : r a b c) (h₂ : r b c x) :
    r a b x := hr h₁ h₂

/-- Invariance of `IsOuterTrans` under ternary relation isomorphism. -/
theorem RelIso.isOuterTrans_iff (e : RelIso r₁ r₂) : IsOuterTrans r₁ ↔ IsOuterTrans r₂ :=
  ⟨fun hr _ _ _ _ h₁ h₂ ↦
      e.symm.map_rel_iff.mp (hr (e.symm.map_rel_iff.mpr h₁) (e.symm.map_rel_iff.mpr h₂)),
    fun hr _ _ _ _ h₁ h₂ ↦ e.map_rel_iff.mp (hr (e.map_rel_iff.mpr h₁) (e.map_rel_iff.mpr h₂))⟩

/-- Postulate **2** (inner-right trans): $r(a, b, c) \wedge r(b, x, c) \implies r(a, b, x)$. -/
def IsInnerRightTrans (r : V → V → V → Prop) : Prop := ∀ ⦃a b c x : V⦄, r a b c → r b x c → r a b x

lemma isInnerRightTrans_def (r : V → V → V → Prop) :
    IsInnerRightTrans r = ∀ ⦃a b c x : V⦄, r a b c → r b x c → r a b x := rfl

@[simp, grind =] lemma isInnerRightTrans_iff :
    IsInnerRightTrans r ↔ ∀ ⦃a b c x : V⦄, r a b c → r b x c → r a b x := Iff.rfl

lemma IsInnerRightTrans.inner_right_trans (hr : IsInnerRightTrans r) {a b c x : V}
    (h₁ : r a b c) (h₂ : r b x c) : r a b x := hr h₁ h₂

/-- Invariance of `IsInnerRightTrans` under ternary relation isomorphism. -/
theorem RelIso.isInnerRightTrans_iff (e : RelIso r₁ r₂) :
    IsInnerRightTrans r₁ ↔ IsInnerRightTrans r₂ :=
  ⟨fun hr _ _ _ _ h₁ h₂ ↦
      e.symm.map_rel_iff.mp (hr (e.symm.map_rel_iff.mpr h₁) (e.symm.map_rel_iff.mpr h₂)),
    fun hr _ _ _ _ h₁ h₂ ↦ e.map_rel_iff.mp (hr (e.map_rel_iff.mpr h₁) (e.map_rel_iff.mpr h₂))⟩

/-- Menger Postulate **3** (inner-mid trans): $r(a, b, c) \wedge r(b, x, c) \implies r(a, x, c)$. -/
def IsInnerMidTrans (r : V → V → V → Prop) : Prop := ∀ ⦃a b c x : V⦄, r a b c → r b x c → r a x c

lemma isInnerMidTrans_def (r : V → V → V → Prop) :
    IsInnerMidTrans r = ∀ ⦃a b c x : V⦄, r a b c → r b x c → r a x c := rfl

@[simp, grind =] lemma isInnerMidTrans_iff :
    IsInnerMidTrans r ↔ ∀ ⦃a b c x : V⦄, r a b c → r b x c → r a x c := Iff.rfl

lemma IsInnerMidTrans.inner_mid_trans (hr : IsInnerMidTrans r) {a b c x : V}
    (h₁ : r a b c) (h₂ : r b x c) : r a x c := hr h₁ h₂

/-- Invariance of `IsInnerMidTrans` under ternary relation isomorphism. -/
theorem RelIso.isInnerMidTrans_iff (e : RelIso r₁ r₂) : IsInnerMidTrans r₁ ↔ IsInnerMidTrans r₂ :=
  ⟨fun hr _ _ _ _ h₁ h₂ ↦
      e.symm.map_rel_iff.mp (hr (e.symm.map_rel_iff.mpr h₁) (e.symm.map_rel_iff.mpr h₂)),
    fun hr _ _ _ _ h₁ h₂ ↦ e.map_rel_iff.mp (hr (e.map_rel_iff.mpr h₁) (e.map_rel_iff.mpr h₂))⟩

/-- Postulate **2'** (inner-left trans): $r(a, b, c) \wedge r(a, x, b) \implies r(a, x, c)$. -/
def IsInnerLeftTrans (r : V → V → V → Prop) : Prop := ∀ ⦃a b c x : V⦄, r a b c → r a x b → r a x c

lemma isInnerLeftTrans_def (r : V → V → V → Prop) :
    IsInnerLeftTrans r = ∀ ⦃a b c x : V⦄, r a b c → r a x b → r a x c := rfl

@[simp, grind =] lemma isInnerLeftTrans_iff :
    IsInnerLeftTrans r ↔ ∀ ⦃a b c x : V⦄, r a b c → r a x b → r a x c := Iff.rfl

lemma IsInnerLeftTrans.inner_left_trans (hr : IsInnerLeftTrans r) {a b c x : V}
    (h₁ : r a b c) (h₂ : r a x b) : r a x c := hr h₁ h₂

/-- Invariance of `IsInnerLeftTrans` under ternary relation isomorphism. -/
theorem RelIso.isInnerLeftTrans_iff (e : RelIso r₁ r₂) :
    IsInnerLeftTrans r₁ ↔ IsInnerLeftTrans r₂ :=
  ⟨fun hr _ _ _ _ h₁ h₂ ↦
      e.symm.map_rel_iff.mp (hr (e.symm.map_rel_iff.mpr h₁) (e.symm.map_rel_iff.mpr h₂)),
    fun hr _ _ _ _ h₁ h₂ ↦ e.map_rel_iff.mp (hr (e.map_rel_iff.mpr h₁) (e.map_rel_iff.mpr h₂))⟩

/-- Postulate **3'** (inner-shift trans): $r(a, b, c) \wedge r(a, x, b) \implies r(x, b, c)$. -/
def IsInnerShiftTrans (r : V → V → V → Prop) : Prop :=
  ∀ ⦃a b c x : V⦄, r a b c → r a x b → r x b c

lemma isInnerShiftTrans_def (r : V → V → V → Prop) :
    IsInnerShiftTrans r = ∀ ⦃a b c x : V⦄, r a b c → r a x b → r x b c := rfl

@[simp, grind =] lemma isInnerShiftTrans_iff :
    IsInnerShiftTrans r ↔ ∀ ⦃a b c x : V⦄, r a b c → r a x b → r x b c := Iff.rfl

lemma IsInnerShiftTrans.inner_shift_trans (hr : IsInnerShiftTrans r) {a b c x : V}
    (h₁ : r a b c) (h₂ : r a x b) : r x b c := hr h₁ h₂

/-- Invariance of `IsInnerShiftTrans` under ternary relation isomorphism. -/
theorem RelIso.isInnerShiftTrans_iff (e : RelIso r₁ r₂) :
    IsInnerShiftTrans r₁ ↔ IsInnerShiftTrans r₂ :=
  ⟨fun hr _ _ _ _ h₁ h₂ ↦
      e.symm.map_rel_iff.mp (hr (e.symm.map_rel_iff.mpr h₁) (e.symm.map_rel_iff.mpr h₂)),
    fun hr _ _ _ _ h₁ h₂ ↦ e.map_rel_iff.mp (hr (e.map_rel_iff.mpr h₁) (e.map_rel_iff.mpr h₂))⟩

/-- Postulate **9**: for $x \neq b$, $r(a, b, c) \implies r(a, b, x) \vee r(x, b, c)$. -/
def IsPointSplit (r : V → V → V → Prop) : Prop :=
  ∀ ⦃a b c x : V⦄, x ≠ b → r a b c → r a b x ∨ r x b c

lemma isPointSplit_def (r : V → V → V → Prop) :
    IsPointSplit r = ∀ ⦃a b c x : V⦄, x ≠ b → r a b c → r a b x ∨ r x b c := rfl

@[simp, grind =] lemma isPointSplit_iff :
    IsPointSplit r ↔ ∀ ⦃a b c x : V⦄, x ≠ b → r a b c → r a b x ∨ r x b c := Iff.rfl

lemma IsPointSplit.point_split (hr : IsPointSplit r) {a b c x : V} (hxb : x ≠ b) (habc : r a b c) :
    r a b x ∨ r x b c := hr hxb habc

private lemma RelIso.isPointSplit_imp {A B : Type*} {s₁ : A → A → A → Prop}
    {s₂ : B → B → B → Prop} (e : RelIso s₁ s₂) (hr : IsPointSplit s₁) : IsPointSplit s₂ := by
  intro a b c x hxb habc
  simpa only [e.symm.map_rel_iff] using hr (e.symm.injective.ne hxb) (e.symm.map_rel_iff.mpr habc)

/-- Invariance of `IsPointSplit` under ternary relation isomorphism. -/
theorem RelIso.isPointSplit_iff (e : RelIso r₁ r₂) : IsPointSplit r₁ ↔ IsPointSplit r₂ :=
  ⟨e.isPointSplit_imp, e.symm.isPointSplit_imp⟩

/-- Under `IsStrictTriple r`, `IsPointSplit r` is equivalent to its restriction to four pairwise
distinct points $a, b, c, x$. -/
theorem IsStrictTriple.isPointSplit_iff_distinct (hd : IsStrictTriple r) :
    IsPointSplit r ↔ ∀ ⦃a b c x : V⦄, a ≠ b → b ≠ c → a ≠ c → x ≠ a → x ≠ b → x ≠ c →
      r a b c → r a b x ∨ r x b c := by
  refine ⟨fun hp a b c x _ _ _ _ hxb _ habc ↦ hp hxb habc, fun h a b c x hxb habc ↦ ?_⟩
  rcases eq_or_ne x a with rfl | hxa; · exact Or.inr habc
  rcases eq_or_ne x c with rfl | hxc; · exact Or.inl habc
  exact h (hd habc).1 (hd habc).2.1 (hd habc).2.2 hxa hxb hxc habc

end Postulates

section CompositeClasses

variable {V W : Type*} {r : V → V → V → Prop} {r₁ : V → V → V → Prop} {r₂ : W → W → W → Prop}

/-- Huntington--Kline strict linear betweenness (**A**, **B**, **C**, **D**, **1**, **2**). -/
def IsBetweenness (r : V → V → V → Prop) : Prop :=
  IsSymmetricEnds r ∧ IsTripleTotal r ∧ IsRightAsymm r ∧ IsStrictTriple r ∧
    IsOuterTrans r ∧ IsInnerRightTrans r

lemma isBetweenness_def (r : V → V → V → Prop) :
    IsBetweenness r = (IsSymmetricEnds r ∧ IsTripleTotal r ∧ IsRightAsymm r ∧ IsStrictTriple r ∧
      IsOuterTrans r ∧ IsInnerRightTrans r) := rfl

@[simp, grind =] lemma isBetweenness_iff :
    IsBetweenness r ↔ IsSymmetricEnds r ∧ IsTripleTotal r ∧ IsRightAsymm r ∧ IsStrictTriple r ∧
      IsOuterTrans r ∧ IsInnerRightTrans r := Iff.rfl

lemma IsBetweenness.isSymmetricEnds (hr : IsBetweenness r) : IsSymmetricEnds r := hr.1

lemma IsBetweenness.isTripleTotal (hr : IsBetweenness r) : IsTripleTotal r := hr.2.1

lemma IsBetweenness.isRightAsymm (hr : IsBetweenness r) : IsRightAsymm r := hr.2.2.1

lemma IsBetweenness.isStrictTriple (hr : IsBetweenness r) : IsStrictTriple r := hr.2.2.2.1

lemma IsBetweenness.isOuterTrans (hr : IsBetweenness r) : IsOuterTrans r := hr.2.2.2.2.1

lemma IsBetweenness.isInnerRightTrans (hr : IsBetweenness r) : IsInnerRightTrans r := hr.2.2.2.2.2

/-- Invariance of `IsBetweenness` under ternary relation isomorphism. -/
theorem RelIso.isBetweenness_iff (e : RelIso r₁ r₂) : IsBetweenness r₁ ↔ IsBetweenness r₂ := by
  simp only [Order.Betweenness.isBetweenness_iff, e.isSymmetricEnds_iff, e.isTripleTotal_iff,
    e.isRightAsymm_iff, e.isStrictTriple_iff, e.isOuterTrans_iff, e.isInnerRightTrans_iff]

/-- Pre-betweenness (**A**, **B**, **C**, **D**, **2**), omitting outer transitivity **1**. -/
def IsPreBetweenness (r : V → V → V → Prop) : Prop :=
  IsSymmetricEnds r ∧ IsTripleTotal r ∧ IsRightAsymm r ∧ IsStrictTriple r ∧ IsInnerRightTrans r

lemma isPreBetweenness_def (r : V → V → V → Prop) :
    IsPreBetweenness r = (IsSymmetricEnds r ∧ IsTripleTotal r ∧ IsRightAsymm r ∧
      IsStrictTriple r ∧ IsInnerRightTrans r) := rfl

@[simp, grind =] lemma isPreBetweenness_iff :
    IsPreBetweenness r ↔ IsSymmetricEnds r ∧ IsTripleTotal r ∧ IsRightAsymm r ∧
      IsStrictTriple r ∧ IsInnerRightTrans r := Iff.rfl

lemma IsPreBetweenness.isSymmetricEnds (hr : IsPreBetweenness r) : IsSymmetricEnds r := hr.1

lemma IsPreBetweenness.isTripleTotal (hr : IsPreBetweenness r) : IsTripleTotal r := hr.2.1

lemma IsPreBetweenness.isRightAsymm (hr : IsPreBetweenness r) : IsRightAsymm r := hr.2.2.1

lemma IsPreBetweenness.isStrictTriple (hr : IsPreBetweenness r) : IsStrictTriple r := hr.2.2.2.1

lemma IsPreBetweenness.isInnerRightTrans (hr : IsPreBetweenness r) : IsInnerRightTrans r :=
  hr.2.2.2.2

/-- Every betweenness is a pre-betweenness. -/
theorem IsBetweenness.isPreBetweenness (hr : IsBetweenness r) : IsPreBetweenness r :=
  ⟨hr.isSymmetricEnds, hr.isTripleTotal, hr.isRightAsymm, hr.isStrictTriple, hr.isInnerRightTrans⟩

/-- Invariance of `IsPreBetweenness` under ternary relation isomorphism. -/
theorem RelIso.isPreBetweenness_iff (e : RelIso r₁ r₂) :
    IsPreBetweenness r₁ ↔ IsPreBetweenness r₂ := by
  simp only [Order.Betweenness.isPreBetweenness_iff, e.isSymmetricEnds_iff, e.isTripleTotal_iff,
    e.isRightAsymm_iff, e.isStrictTriple_iff, e.isInnerRightTrans_iff]

/-- Menger--Beaudou pseudometric betweenness (**A**, **C**, **D**, **2**, **3**). -/
def IsPseudometricBetweenness (r : V → V → V → Prop) : Prop :=
  IsSymmetricEnds r ∧ IsRightAsymm r ∧ IsStrictTriple r ∧ IsInnerRightTrans r ∧ IsInnerMidTrans r

lemma isPseudometricBetweenness_def (r : V → V → V → Prop) :
    IsPseudometricBetweenness r = (IsSymmetricEnds r ∧ IsRightAsymm r ∧ IsStrictTriple r ∧
      IsInnerRightTrans r ∧ IsInnerMidTrans r) := rfl

@[simp, grind =] lemma isPseudometricBetweenness_iff :
    IsPseudometricBetweenness r ↔ IsSymmetricEnds r ∧ IsRightAsymm r ∧ IsStrictTriple r ∧
      IsInnerRightTrans r ∧ IsInnerMidTrans r := Iff.rfl

lemma IsPseudometricBetweenness.isSymmetricEnds (hr : IsPseudometricBetweenness r) :
    IsSymmetricEnds r := hr.1

lemma IsPseudometricBetweenness.isRightAsymm (hr : IsPseudometricBetweenness r) :
    IsRightAsymm r := hr.2.1

lemma IsPseudometricBetweenness.isStrictTriple (hr : IsPseudometricBetweenness r) :
    IsStrictTriple r := hr.2.2.1

lemma IsPseudometricBetweenness.isInnerRightTrans (hr : IsPseudometricBetweenness r) :
    IsInnerRightTrans r := hr.2.2.2.1

lemma IsPseudometricBetweenness.isInnerMidTrans (hr : IsPseudometricBetweenness r) :
    IsInnerMidTrans r := hr.2.2.2.2

/-- Invariance of `IsPseudometricBetweenness` under ternary relation isomorphism. -/
theorem RelIso.isPseudometricBetweenness_iff (e : RelIso r₁ r₂) :
    IsPseudometricBetweenness r₁ ↔ IsPseudometricBetweenness r₂ := by
  simp only [Order.Betweenness.isPseudometricBetweenness_iff, e.isSymmetricEnds_iff,
    e.isRightAsymm_iff, e.isStrictTriple_iff, e.isInnerRightTrans_iff, e.isInnerMidTrans_iff]

/-- Huntington strict cycle order (**B**, **C**, **D**, **E**, **2**). -/
def IsStrictCycleOrder (r : V → V → V → Prop) : Prop :=
  IsTripleTotal r ∧ IsRightAsymm r ∧ IsStrictTriple r ∧ IsCyclicShift r ∧ IsInnerRightTrans r

lemma isStrictCycleOrder_def (r : V → V → V → Prop) :
    IsStrictCycleOrder r = (IsTripleTotal r ∧ IsRightAsymm r ∧ IsStrictTriple r ∧
      IsCyclicShift r ∧ IsInnerRightTrans r) := rfl

@[simp, grind =] lemma isStrictCycleOrder_iff :
    IsStrictCycleOrder r ↔ IsTripleTotal r ∧ IsRightAsymm r ∧ IsStrictTriple r ∧
      IsCyclicShift r ∧ IsInnerRightTrans r := Iff.rfl

lemma IsStrictCycleOrder.isTripleTotal (hr : IsStrictCycleOrder r) : IsTripleTotal r := hr.1

lemma IsStrictCycleOrder.isRightAsymm (hr : IsStrictCycleOrder r) : IsRightAsymm r := hr.2.1

lemma IsStrictCycleOrder.isStrictTriple (hr : IsStrictCycleOrder r) : IsStrictTriple r := hr.2.2.1

lemma IsStrictCycleOrder.isCyclicShift (hr : IsStrictCycleOrder r) : IsCyclicShift r := hr.2.2.2.1

lemma IsStrictCycleOrder.isInnerRightTrans (hr : IsStrictCycleOrder r) : IsInnerRightTrans r :=
  hr.2.2.2.2

/-- Invariance of `IsStrictCycleOrder` under ternary relation isomorphism. -/
theorem RelIso.isStrictCycleOrder_iff (e : RelIso r₁ r₂) :
    IsStrictCycleOrder r₁ ↔ IsStrictCycleOrder r₂ := by
  simp only [Order.Betweenness.isStrictCycleOrder_iff, e.isTripleTotal_iff, e.isRightAsymm_iff,
    e.isStrictTriple_iff, e.isCyclicShift_iff, e.isInnerRightTrans_iff]

private lemma false_of_pairwise_ne_of_natCard_le_two [Finite V] (hcard : Nat.card V ≤ 2)
    {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : False := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have hcard' : Fintype.card V ≤ 2 := Nat.card_eq_fintype_card (α := V) ▸ hcard
  have h3 : 3 ≤ ({a, b, c} : Finset V).card := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  exact absurd (h3.trans (Finset.card_le_univ _)) (by omega)

/-- On any finite type $V$ with `Nat.card V ≤ 2`, `⊥` satisfies `IsTripleTotal`. -/
theorem isTripleTotal_bot_of_natCard_le_two [Finite V] (hcard : Nat.card V ≤ 2) :
    IsTripleTotal (⊥ : V → V → V → Prop) :=
  fun _ _ _ hab hbc hac ↦ (false_of_pairwise_ne_of_natCard_le_two hcard hab hbc hac).elim

/-- On any finite type $V$ with `Nat.card V ≤ 2`, every `IsStrictTriple` relation equals `⊥`. -/
theorem IsStrictTriple.eq_bot_of_natCard_le_two [Finite V] (hcard : Nat.card V ≤ 2)
    (hr : IsStrictTriple r) : r = ⊥ :=
  funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ propext
    ⟨fun h ↦ false_of_pairwise_ne_of_natCard_le_two hcard (hr h).1 (hr h).2.1 (hr h).2.2,
      False.elim⟩

/-- The empty ternary relation `⊥` on any type satisfies `IsPseudometricBetweenness`. -/
theorem isPseudometricBetweenness_bot : IsPseudometricBetweenness (⊥ : V → V → V → Prop) :=
  ⟨fun _ _ _ ↦ id, fun _ _ _ h _ ↦ h, fun _ _ _ h ↦ h.elim, fun _ _ _ _ h _ ↦ h,
    fun _ _ _ _ h _ ↦ h⟩

/-- On any finite type $V$ with `Nat.card V ≤ 2`, `⊥` satisfies `IsBetweenness`. -/
theorem isBetweenness_bot_of_natCard_le_two [Finite V] (hcard : Nat.card V ≤ 2) :
    IsBetweenness (⊥ : V → V → V → Prop) :=
  ⟨fun _ _ _ ↦ id, isTripleTotal_bot_of_natCard_le_two hcard, fun _ _ _ h _ ↦ h,
    fun _ _ _ h ↦ h.elim, fun _ _ _ _ h _ ↦ h, fun _ _ _ _ h _ ↦ h⟩

/-- On any finite type $V$ with `Nat.card V ≤ 2`, every `IsBetweenness` equals `⊥`. -/
theorem IsBetweenness.eq_bot_of_natCard_le_two [Finite V] (hcard : Nat.card V ≤ 2)
    (hr : IsBetweenness r) : r = ⊥ := hr.isStrictTriple.eq_bot_of_natCard_le_two hcard

/-- On any finite type $V$ with `Nat.card V ≤ 2`, `⊥` satisfies `IsPreBetweenness`. -/
theorem isPreBetweenness_bot_of_natCard_le_two [Finite V] (hcard : Nat.card V ≤ 2) :
    IsPreBetweenness (⊥ : V → V → V → Prop) :=
  (isBetweenness_bot_of_natCard_le_two hcard).isPreBetweenness

/-- On any finite type $V$ with `Nat.card V ≤ 2`, every `IsPreBetweenness` equals `⊥`. -/
theorem IsPreBetweenness.eq_bot_of_natCard_le_two [Finite V] (hcard : Nat.card V ≤ 2)
    (hr : IsPreBetweenness r) : r = ⊥ := hr.isStrictTriple.eq_bot_of_natCard_le_two hcard

/-- On any finite type $V$ with `Nat.card V ≤ 2`, every `IsPseudometricBetweenness` equals `⊥`. -/
theorem IsPseudometricBetweenness.eq_bot_of_natCard_le_two [Finite V] (hcard : Nat.card V ≤ 2)
    (hr : IsPseudometricBetweenness r) : r = ⊥ := hr.isStrictTriple.eq_bot_of_natCard_le_two hcard

/-- On any finite type $V$ with `Nat.card V ≤ 2`, `⊥` satisfies `IsStrictCycleOrder`. -/
theorem isStrictCycleOrder_bot_of_natCard_le_two [Finite V] (hcard : Nat.card V ≤ 2) :
    IsStrictCycleOrder (⊥ : V → V → V → Prop) :=
  ⟨isTripleTotal_bot_of_natCard_le_two hcard, fun _ _ _ h _ ↦ h, fun _ _ _ h ↦ h.elim,
    fun _ _ _ ↦ id, fun _ _ _ _ h _ ↦ h⟩

/-- On any finite type $V$ with `Nat.card V ≤ 2`, every `IsStrictCycleOrder` equals `⊥`. -/
theorem IsStrictCycleOrder.eq_bot_of_natCard_le_two [Finite V] (hcard : Nat.card V ≤ 2)
    (hr : IsStrictCycleOrder r) : r = ⊥ := hr.isStrictTriple.eq_bot_of_natCard_le_two hcard

end CompositeClasses

section SegmentsAndLines

variable {V W : Type*} {r : V → V → V → Prop} {r₁ : V → V → V → Prop} {r₂ : W → W → W → Prop}

/-- The closed segment $[a, b]_r = \{z \in V \mid r(a, z, b) \vee z = a \vee z = b\}$. -/
def closedSegment (r : V → V → V → Prop) (a b : V) : Set V := {z | r a z b ∨ z = a ∨ z = b}

lemma closedSegment_def (r : V → V → V → Prop) (a b : V) :
    closedSegment r a b = {z | r a z b ∨ z = a ∨ z = b} := rfl

@[simp, grind =] lemma mem_closedSegment_iff {a b z : V} :
    z ∈ closedSegment r a b ↔ r a z b ∨ z = a ∨ z = b := Iff.rfl

lemma left_mem_closedSegment (r : V → V → V → Prop) (a b : V) : a ∈ closedSegment r a b :=
  Or.inr (Or.inl rfl)

lemma right_mem_closedSegment (r : V → V → V → Prop) (a b : V) : b ∈ closedSegment r a b :=
  Or.inr (Or.inr rfl)

/-- Under `IsSymmetricEnds`, `closedSegment r a b` is symmetric in $a$ and $b$. -/
theorem IsSymmetricEnds.closedSegment_comm (hr : IsSymmetricEnds r) (a b : V) :
    closedSegment r a b = closedSegment r b a := by
  ext z; simp only [mem_closedSegment_iff]; have := @hr a z b; have := @hr b z a; tauto

/-- The Chen--Chvátal line $\overrightarrow{ab}$ generated by an ordered pair $(a, b)$. -/
def line (r : V → V → V → Prop) (a b : V) : Set V :=
  {x | r x a b ∨ r a x b ∨ r a b x} ∪ {a, b}

lemma line_def (r : V → V → V → Prop) (a b : V) :
    line r a b = {x | r x a b ∨ r a x b ∨ r a b x} ∪ {a, b} := rfl

@[simp, grind =] lemma mem_line_iff {a b x : V} :
    x ∈ line r a b ↔ r x a b ∨ r a x b ∨ r a b x ∨ x = a ∨ x = b := by
  simp only [line, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

lemma left_mem_line (r : V → V → V → Prop) (a b : V) : a ∈ line r a b :=
  mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

lemma right_mem_line (r : V → V → V → Prop) (a b : V) : b ∈ line r a b :=
  mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private lemma line_subset_symm {s : V → V → V → Prop} (hs : IsSymmetricEnds s) (a b : V) :
    line s a b ⊆ line s b a := by
  intro x hx; rw [mem_line_iff] at hx ⊢
  have := @hs x a b; have := @hs a x b; have := @hs a b x; tauto

/-- Under `IsSymmetricEnds`, the line $\overrightarrow{ab}$ equals $\overrightarrow{ba}$. -/
theorem IsSymmetricEnds.line_comm (hr : IsSymmetricEnds r) (a b : V) :
    line r a b = line r b a :=
  Set.Subset.antisymm (line_subset_symm hr a b) (line_subset_symm hr b a)

/-- Postulate **B'** (unique Chen--Chvátal line): $\overrightarrow{ab} = V$ whenever $a \neq b$. -/
def HasUniqueLine (r : V → V → V → Prop) : Prop := ∀ ⦃a b : V⦄, a ≠ b → line r a b = Set.univ

lemma hasUniqueLine_def (r : V → V → V → Prop) :
    HasUniqueLine r = ∀ ⦃a b : V⦄, a ≠ b → line r a b = Set.univ := rfl

@[simp, grind =] lemma hasUniqueLine_iff :
    HasUniqueLine r ↔ ∀ ⦃a b : V⦄, a ≠ b → line r a b = Set.univ := Iff.rfl

lemma HasUniqueLine.line_eq_univ (hr : HasUniqueLine r) {a b : V} (hab : a ≠ b) :
    line r a b = Set.univ := hr hab

lemma HasUniqueLine.mem_line (hr : HasUniqueLine r) {a b : V} (hab : a ≠ b) (x : V) :
    x ∈ line r a b := by rw [hr hab]; trivial

private lemma RelIso.hasUniqueLine_imp {A B : Type*} {s₁ : A → A → A → Prop}
    {s₂ : B → B → B → Prop} (e : RelIso s₁ s₂) (hr : HasUniqueLine s₁) : HasUniqueLine s₂ := by
  intro a b hab; ext x; simp only [Set.mem_univ, iff_true, mem_line_iff]
  simpa only [e.symm.map_rel_iff, e.symm.apply_eq_iff_eq] using
    mem_line_iff.mp (hr.mem_line (e.symm.injective.ne hab) (e.symm x))

/-- Invariance of `HasUniqueLine` under ternary relation isomorphism. -/
theorem RelIso.hasUniqueLine_iff (e : RelIso r₁ r₂) : HasUniqueLine r₁ ↔ HasUniqueLine r₂ :=
  ⟨e.hasUniqueLine_imp, e.symm.hasUniqueLine_imp⟩

/-- Postulate **B'** implies Postulate **B** (`HasUniqueLine r → IsTripleTotal r`). -/
theorem HasUniqueLine.isTripleTotal (hr : HasUniqueLine r) : IsTripleTotal r := by
  intro a b c hab hbc hac
  have := mem_line_iff.mp (hr.mem_line hab c); have := hac.symm; have := hbc.symm; tauto

/-- Postulates **B** and **A** imply Postulate **B'**. -/
theorem IsTripleTotal.hasUniqueLine_of_isSymmetricEnds (hb : IsTripleTotal r)
    (ha : IsSymmetricEnds r) : HasUniqueLine r := by
  intro a b hab; ext x; simp only [Set.mem_univ, iff_true, mem_line_iff]
  rcases eq_or_ne x a with rfl | hxa; · tauto
  rcases eq_or_ne x b with rfl | hxb; · tauto
  have := hb hab hxb.symm hxa.symm
  have := @ha b a x; have := @ha b x a; have := @ha x b a; tauto

/-- Postulates **B** and **E** imply Postulate **B'**. -/
theorem IsTripleTotal.hasUniqueLine_of_isCyclicShift (hb : IsTripleTotal r)
    (he : IsCyclicShift r) : HasUniqueLine r := by
  intro a b hab; ext x; simp only [Set.mem_univ, iff_true, mem_line_iff]
  rcases eq_or_ne x a with rfl | hxa; · tauto
  rcases eq_or_ne x b with rfl | hxb; · tauto
  have := hb hab hxb.symm hxa.symm
  have := @he b a x; have := @he b x a; have := he.cyclic_right (a := x) (b := b) (c := a); tauto

/-- Every pre-betweenness satisfies left two-point asymmetry **C'**. -/
theorem IsPreBetweenness.isLeftAsymm (hr : IsPreBetweenness r) : IsLeftAsymm r :=
  fun _ _ _ habc hbac ↦ hr.isRightAsymm (hr.isSymmetricEnds habc) (hr.isSymmetricEnds hbac)

/-- Unique-middle trichotomy of a pre-betweenness on pairwise distinct points $a, b, c$. -/
theorem IsPreBetweenness.trichotomy (hr : IsPreBetweenness r) {a b c : V} (hab : a ≠ b)
    (hbc : b ≠ c) (hac : a ≠ c) : r a b c ∨ r b a c ∨ r a c b := by
  have ha := hr.isSymmetricEnds; have := hr.isTripleTotal hab hbc hac
  have := @ha b c a; have := @ha c a b; have := @ha c b a; tauto

/-- Mutual-exclusivity refinement of `IsPreBetweenness.trichotomy` on pairwise distinct points. -/
theorem IsPreBetweenness.exact_trichotomy (hr : IsPreBetweenness r) {a b c : V} (hab : a ≠ b)
    (hbc : b ≠ c) (hac : a ≠ c) :
    (r a b c ∧ ¬ r b a c ∧ ¬ r a c b) ∨ (r b a c ∧ ¬ r a b c ∧ ¬ r a c b) ∨
      (r a c b ∧ ¬ r a b c ∧ ¬ r b a c) := by
  rcases hr.trichotomy hab hbc hac with h | h | h
  · exact Or.inl ⟨h, hr.isLeftAsymm h, hr.isRightAsymm h⟩
  · exact Or.inr (Or.inl ⟨h, hr.isLeftAsymm h,
      fun hacb ↦ hr.isLeftAsymm hacb (hr.isSymmetricEnds h)⟩)
  · exact Or.inr (Or.inr ⟨h, hr.isRightAsymm h,
      fun hbac ↦ hr.isLeftAsymm h (hr.isSymmetricEnds hbac)⟩)

/-- Every pre-betweenness satisfies inner-middle transitivity **3**. -/
theorem IsPreBetweenness.isInnerMidTrans (hr : IsPreBetweenness r) : IsInnerMidTrans r := by
  intro a b c x habc hbxc
  have habx : r a b x := hr.isInnerRightTrans habc hbxc
  rcases hr.trichotomy (hr.isStrictTriple.ne_ends habx) (hr.isStrictTriple.ne_right hbxc)
    (hr.isStrictTriple.ne_ends habc) with haxc | hxac | hacx
  · exact haxc
  · exact absurd (hr.isSymmetricEnds (hr.isInnerRightTrans hxac habc)) (hr.isLeftAsymm habx)
  · have hxcb := hr.isInnerRightTrans (hr.isSymmetricEnds hacx) (hr.isSymmetricEnds habc)
    exact absurd (hr.isSymmetricEnds hxcb) (hr.isRightAsymm hbxc)

/-- Every pre-betweenness satisfies inner-left transitivity **2'**. -/
theorem IsPreBetweenness.isInnerLeftTrans (hr : IsPreBetweenness r) : IsInnerLeftTrans r :=
  fun _ _ _ _ habc haxb ↦ hr.isSymmetricEnds
    (hr.isInnerMidTrans (hr.isSymmetricEnds habc) (hr.isSymmetricEnds haxb))

/-- Every pre-betweenness satisfies inner-shift transitivity **3'**. -/
theorem IsPreBetweenness.isInnerShiftTrans (hr : IsPreBetweenness r) : IsInnerShiftTrans r :=
  fun _ _ _ _ habc haxb ↦ hr.isSymmetricEnds
    (hr.isInnerRightTrans (hr.isSymmetricEnds habc) (hr.isSymmetricEnds haxb))

/-- Every pre-betweenness is a pseudometric betweenness. -/
theorem IsPreBetweenness.isPseudometricBetweenness (hr : IsPreBetweenness r) :
    IsPseudometricBetweenness r :=
  ⟨hr.isSymmetricEnds, hr.isRightAsymm, hr.isStrictTriple, hr.isInnerRightTrans,
    hr.isInnerMidTrans⟩

/-- Every pre-betweenness has a unique Chen--Chvátal line (**B'**). -/
theorem IsPreBetweenness.hasUniqueLine (hr : IsPreBetweenness r) : HasUniqueLine r :=
  hr.isTripleTotal.hasUniqueLine_of_isSymmetricEnds hr.isSymmetricEnds

/-- Every strict cycle order satisfies left two-point asymmetry **C'**. -/
theorem IsStrictCycleOrder.isLeftAsymm (hr : IsStrictCycleOrder r) : IsLeftAsymm r :=
  fun _ _ _ habc hbac ↦ hr.isRightAsymm (hr.isCyclicShift habc) hbac

/-- Endpoint anti-symmetry of a strict cycle order: $r(a, b, c) \implies \neg r(c, b, a)$. -/
theorem IsStrictCycleOrder.not_symm_ends (hr : IsStrictCycleOrder r) {a b c : V}
    (habc : r a b c) : ¬ r c b a :=
  fun hcba ↦ hr.isLeftAsymm habc (hr.isCyclicShift hcba)

/-- Exact cyclic dichotomy of a strict cycle order on pairwise distinct points $a, b, c$. -/
theorem IsStrictCycleOrder.dichotomy (hr : IsStrictCycleOrder r) {a b c : V} (hab : a ≠ b)
    (hbc : b ≠ c) (hac : a ≠ c) :
    (r a b c ∧ r b c a ∧ r c a b) ∨ (r a c b ∧ r c b a ∧ r b a c) := by
  have he := hr.isCyclicShift; have := hr.isTripleTotal hab hbc hac
  have := @he a b c; have := @he b c a; have := @he c a b
  have := @he a c b; have := @he c b a; have := @he b a c; tauto

/-- Every strict cycle order satisfies inner-middle transitivity **3**. -/
theorem IsStrictCycleOrder.isInnerMidTrans (hr : IsStrictCycleOrder r) : IsInnerMidTrans r := by
  intro a b c x habc hbxc
  have habx : r a b x := hr.isInnerRightTrans habc hbxc
  rcases hr.dichotomy (hr.isStrictTriple.ne_ends habx) (hr.isStrictTriple.ne_right hbxc)
    (hr.isStrictTriple.ne_ends habc) with ⟨haxc, _, _⟩ | ⟨hacx, _, _⟩
  · exact haxc
  · exact absurd (hr.isInnerRightTrans hacx (hr.isCyclicShift.cyclic_right hbxc))
      (hr.isRightAsymm habc)

/-- Every strict cycle order satisfies inner-left transitivity **2'**. -/
theorem IsStrictCycleOrder.isInnerLeftTrans (hr : IsStrictCycleOrder r) : IsInnerLeftTrans r :=
  fun _ _ _ _ habc haxb ↦
    hr.isCyclicShift (hr.isInnerRightTrans (hr.isCyclicShift.cyclic_right habc) haxb)

/-- Every strict cycle order satisfies inner-shift transitivity **3'**. -/
theorem IsStrictCycleOrder.isInnerShiftTrans (hr : IsStrictCycleOrder r) : IsInnerShiftTrans r :=
  fun _ _ _ _ habc haxb ↦
    hr.isCyclicShift (hr.isInnerMidTrans (hr.isCyclicShift.cyclic_right habc) haxb)

/-- Every strict cycle order satisfies point splitting **9**. -/
theorem IsStrictCycleOrder.isPointSplit (hr : IsStrictCycleOrder r) : IsPointSplit r := by
  intro a b c x hxb habc
  rcases eq_or_ne x a with rfl | hxa; · exact Or.inr habc
  rcases hr.dichotomy (hr.isStrictTriple.ne_left habc) hxb.symm hxa.symm with
    ⟨habx, _, _⟩ | ⟨haxb, _, _⟩
  · exact Or.inl habx
  · exact Or.inr (hr.isInnerShiftTrans habc haxb)

/-- Every strict cycle order has a unique Chen--Chvátal line (**B'**). -/
theorem IsStrictCycleOrder.hasUniqueLine (hr : IsStrictCycleOrder r) : HasUniqueLine r :=
  hr.isTripleTotal.hasUniqueLine_of_isCyclicShift hr.isCyclicShift

/-- Non-vacuity witness: `Fin 3` admits a betweenness relation with `r 0 1 2`. -/
theorem exists_isBetweenness_finThree :
    ∃ r : Fin 3 → Fin 3 → Fin 3 → Prop, IsBetweenness r ∧ r 0 1 2 :=
  ⟨fun a b c ↦ (a < b ∧ b < c) ∨ (c < b ∧ b < a),
    ⟨by intro a b c; omega, by intro a b c; omega, by intro a b c; omega, by intro a b c; omega,
      by intro a b c x; omega, by intro a b c x; omega⟩, Or.inl ⟨by decide, by decide⟩⟩

end SegmentsAndLines

end
end Order.Betweenness
