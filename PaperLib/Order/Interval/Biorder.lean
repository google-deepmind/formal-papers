module

public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.RelClasses

/-!
# Biorders, Dual Complements, and Trace Preorders

This module develops the foundational order-theoretic theory of biorders (Ferrers relations)
between arbitrary types $A$ and $X$, their transposed and direct complements, strict and weak left
and right traces, trace equivalences and induced `Setoid` structures, and the
Doignon--Ducamp--Falmagne characterizations of the Ferrers biorder condition via totality of the
weak traces. All results are proved under standard Lean axioms.

## Main declarations

- `Order.IsBiorder`: the Ferrers biorder condition
  $\forall a, b \in A,\, \forall x, y \in X,\, r(a, x) \to r(b, y) \to r(a, y) \vee r(b, x)$, with
  converse duality (`Order.isBiorder_flip_iff`), pullbacks (`Order.IsBiorder.comap`,
  `Order.isBiorder_comap_iff`), and specializations to `<` and `≤` on linear orders
  (`Order.isBiorder_lt`, `Order.isBiorder_le`).
- `Order.biorderDualCompl`, `Order.biorderCompl`: transposed and direct complements
  $x \precsim a \leftrightarrow \neg r(a, x)$ and $a \succsim x \leftrightarrow \neg r(a, x)$,
  together with double-complement involutions and biorder invariance
  (`Order.isBiorder_biorderDualCompl_iff`, `Order.isBiorder_biorderCompl_iff`).
- `Order.leftTrace`, `Order.rightTrace`, `Order.weakLeftTrace`, `Order.weakRightTrace`,
  `Order.leftTraceEquiv`, `Order.rightTraceEquiv`: strict traces, weak traces, and trace
  equivalences on $A$ and $X$, together with `flip` dualities, contour-inclusion characterizations
  (`Order.weakLeftTrace_iff_forall`, `Order.weakRightTrace_iff_forall`), and two-sided
  compatibility of $r$ with weak traces and trace equivalences.
- `Order.leftTraceSetoid`, `Order.rightTraceSetoid`, `Order.isBiorder_iff_total_weakLeftTrace`,
  `Order.isBiorder_iff_total_weakRightTrace`,
  `Order.total_weakLeftTrace_iff_total_weakRightTrace`, `Order.isBiorder_iff_total_traces`:
  unconditional preorder and `Setoid` structures on traces, strict-weak-order properties under
  `Order.IsBiorder`, and the Doignon--Ducamp--Falmagne equivalence between the Ferrers condition
  and totality of the weak traces.

## References

* Asier Estevan Muguerza, *A new approach on distributed systems: orderings and
  representability*, arXiv:2306.16888 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Order

section BiorderDefs

variable {A X A' X' : Type*}

/-- A heterogeneous binary relation $r : A \to X \to \mathrm{Prop}$ is a *biorder* (or *Ferrers
relation*) if $\forall a, b \in A,\, \forall x, y \in X,\, r(a, x) \to r(b, y) \to r(a, y) \vee
r(b, x)$. -/
def IsBiorder (r : A → X → Prop) : Prop := ∀ ⦃a b : A⦄ ⦃x y : X⦄, r a x → r b y → r a y ∨ r b x

/-- Definitional equality expanding `Order.IsBiorder`. -/
theorem isBiorder_def (r : A → X → Prop) :
    IsBiorder r = ∀ ⦃a b : A⦄ ⦃x y : X⦄, r a x → r b y → r a y ∨ r b x :=
  propext Iff.rfl

/-- Characterization of `Order.IsBiorder` by the four-point Ferrers disjunction. -/
@[grind =] theorem isBiorder_iff {r : A → X → Prop} :
    IsBiorder r ↔ ∀ ⦃a b : A⦄ ⦃x y : X⦄, r a x → r b y → r a y ∨ r b x := Iff.rfl

/-- Four-point Ferrers elimination for a biorder $r$. -/
theorem IsBiorder.ferrers {r : A → X → Prop} (hr : IsBiorder r) {a b : A} {x y : X}
    (hax : r a x) (hby : r b y) : r a y ∨ r b x := hr hax hby

/-- Flipping the arguments of a biorder yields a biorder from $X$ to $A$. -/
theorem IsBiorder.flip {r : A → X → Prop} (hr : IsBiorder r) : IsBiorder (flip r) :=
  fun _ _ _ _ hxa hyb ↦ hr hyb hxa

/-- Converse invariance of the biorder condition under `flip`. -/
@[simp, grind =] theorem isBiorder_flip_iff {r : A → X → Prop} :
    IsBiorder (flip r) ↔ IsBiorder r := ⟨fun h ↦ h.flip, fun h ↦ h.flip⟩

/-- The empty relation from $A$ to $X$ is a biorder. -/
@[simp] theorem isBiorder_empty : IsBiorder (fun (_ : A) (_ : X) ↦ False) :=
  fun _ _ _ _ h ↦ False.elim h

/-- The universal relation from $A$ to $X$ is a biorder. -/
@[simp] theorem isBiorder_top : IsBiorder (fun (_ : A) (_ : X) ↦ True) :=
  fun _ _ _ _ h _ ↦ Or.inl h

/-- Pulling back a biorder $r$ along $f : A' \to A$ and $g : X' \to X$ yields a biorder. -/
theorem IsBiorder.comap {r : A → X → Prop} (hr : IsBiorder r) (f : A' → A) (g : X' → X) :
    IsBiorder (fun a' x' ↦ r (f a') (g x')) := fun _ _ _ _ h₁ h₂ ↦ hr h₁ h₂

/-- Along surjective maps $f : A' \to A$ and $g : X' \to X$, the pulled-back relation is a biorder
if and only if $r$ is a biorder. -/
theorem isBiorder_comap_iff {r : A → X → Prop} {f : A' → A} {g : X' → X}
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    IsBiorder (fun a' x' ↦ r (f a') (g x')) ↔ IsBiorder r := by
  refine ⟨fun h a b x y hax hby ↦ ?_, fun hr ↦ hr.comap f g⟩
  obtain ⟨a', rfl⟩ := hf a; obtain ⟨b', rfl⟩ := hf b
  obtain ⟨x', rfl⟩ := hg x; obtain ⟨y', rfl⟩ := hg y
  exact h hax hby

end BiorderDefs

section LinearOrderBiorders

variable {α : Type*} [LinearOrder α]

/-- On any linearly ordered type, strict inequality `(<)` is a biorder. -/
theorem isBiorder_lt : IsBiorder (· < · : α → α → Prop) := fun a b _ _ hax hby ↦
  (le_total a b).imp (fun hab ↦ lt_of_le_of_lt hab hby) (fun hba ↦ lt_of_le_of_lt hba hax)

/-- On any linearly ordered type, weak inequality `(≤)` is a biorder. -/
theorem isBiorder_le : IsBiorder (· ≤ · : α → α → Prop) := fun a b _ _ hax hby ↦
  (le_total a b).imp (fun hab ↦ le_trans hab hby) (fun hba ↦ le_trans hba hax)

end LinearOrderBiorders

section DualComplements

variable {A X : Type*}

/-- The dual (transposed) complement $x \precsim a \leftrightarrow \neg r(a, x)$ of
$r : A \to X \to \mathrm{Prop}$, viewed as a relation from $X$ to $A$. -/
def biorderDualCompl (r : A → X → Prop) (x : X) (a : A) : Prop := ¬ r a x

/-- Definitional equality expanding `Order.biorderDualCompl`. -/
theorem biorderDualCompl_def (r : A → X → Prop) (x : X) (a : A) :
    biorderDualCompl r x a = ¬ r a x := propext Iff.rfl

/-- Evaluation of `Order.biorderDualCompl` as negated relation membership. -/
@[simp, grind =] theorem biorderDualCompl_iff {r : A → X → Prop} {x : X} {a : A} :
    biorderDualCompl r x a ↔ ¬ r a x := Iff.rfl

/-- The direct complement $a \succsim x \leftrightarrow \neg r(a, x)$ of
$r : A \to X \to \mathrm{Prop}$, viewed as a relation from $A$ to $X$. -/
def biorderCompl (r : A → X → Prop) (a : A) (x : X) : Prop := ¬ r a x

/-- Definitional equality expanding `Order.biorderCompl`. -/
theorem biorderCompl_def (r : A → X → Prop) (a : A) (x : X) :
    biorderCompl r a x = ¬ r a x := propext Iff.rfl

/-- Evaluation of `Order.biorderCompl` as negated relation membership. -/
@[simp, grind =] theorem biorderCompl_iff {r : A → X → Prop} {a : A} {x : X} :
    biorderCompl r a x ↔ ¬ r a x := Iff.rfl

/-- Flipping the dual complement recovers the direct complement. -/
@[simp, grind =] theorem flip_biorderDualCompl (r : A → X → Prop) :
    flip (biorderDualCompl r) = biorderCompl r := by ext; rfl

/-- Flipping the direct complement gives the dual complement. -/
@[simp, grind =] theorem flip_biorderCompl (r : A → X → Prop) :
    flip (biorderCompl r) = biorderDualCompl r := by ext; rfl

/-- Applying `Order.biorderDualCompl` twice recovers the original relation. -/
@[simp, grind =] theorem biorderDualCompl_biorderDualCompl (r : A → X → Prop) :
    biorderDualCompl (biorderDualCompl r) = r := by ext; exact Classical.not_not

/-- Applying `Order.biorderCompl` twice recovers the original relation. -/
@[simp, grind =] theorem biorderCompl_biorderCompl (r : A → X → Prop) :
    biorderCompl (biorderCompl r) = r := by ext; exact Classical.not_not

/-- The dual complement `biorderDualCompl r` is a biorder if and only if $r$ is a biorder. -/
@[simp, grind =] theorem isBiorder_biorderDualCompl_iff {r : A → X → Prop} :
    IsBiorder (biorderDualCompl r) ↔ IsBiorder r := by
  refine ⟨fun h a b x y hax hby ↦ Classical.byContradiction fun hnor ↦ ?_,
    fun h x y a b hxa hyb ↦ Classical.byContradiction fun hnor ↦ ?_⟩
  · exact (h (fun hay ↦ hnor (Or.inl hay)) (fun hbx ↦ hnor (Or.inr hbx))).elim
      (fun hbx' ↦ hbx' hby) (fun hay' ↦ hay' hax)
  · exact (h (Classical.byContradiction fun hay ↦ hnor (Or.inr hay))
      (Classical.byContradiction fun hbx ↦ hnor (Or.inl hbx))).elim hxa hyb

/-- The direct complement `biorderCompl r` is a biorder if and only if $r$ is a biorder. -/
@[simp, grind =] theorem isBiorder_biorderCompl_iff {r : A → X → Prop} :
    IsBiorder (biorderCompl r) ↔ IsBiorder r := by
  rw [← flip_biorderDualCompl, isBiorder_flip_iff, isBiorder_biorderDualCompl_iff]

end DualComplements

section Traces

variable {A X : Type*}

/-- The strict left trace $a \prec^* b$ of $r : A \to X \to \mathrm{Prop}$ on $A$, holding when
there exists $z \in X$ with $r(a, z)$ and $\neg r(b, z)$. -/
def leftTrace (r : A → X → Prop) (a b : A) : Prop := ∃ z : X, r a z ∧ ¬ r b z

/-- Definitional equality expanding `Order.leftTrace`. -/
theorem leftTrace_def (r : A → X → Prop) (a b : A) :
    leftTrace r a b = ∃ z : X, r a z ∧ ¬ r b z := propext Iff.rfl

/-- Existential characterization of `Order.leftTrace`. -/
@[grind =] theorem leftTrace_iff {r : A → X → Prop} {a b : A} :
    leftTrace r a b ↔ ∃ z : X, r a z ∧ ¬ r b z := Iff.rfl

/-- The strict right trace $x \prec^{**} y$ of $r : A \to X \to \mathrm{Prop}$ on $X$, holding
when there exists $c \in A$ with $\neg r(c, x)$ and $r(c, y)$. -/
def rightTrace (r : A → X → Prop) (x y : X) : Prop := ∃ c : A, ¬ r c x ∧ r c y

/-- Definitional equality expanding `Order.rightTrace`. -/
theorem rightTrace_def (r : A → X → Prop) (x y : X) :
    rightTrace r x y = ∃ c : A, ¬ r c x ∧ r c y := propext Iff.rfl

/-- Existential characterization of `Order.rightTrace`. -/
@[grind =] theorem rightTrace_iff {r : A → X → Prop} {x y : X} :
    rightTrace r x y ↔ ∃ c : A, ¬ r c x ∧ r c y := Iff.rfl

/-- The weak left trace $a \precsim^* b \leftrightarrow \neg (b \prec^* a)$ of
$r : A \to X \to \mathrm{Prop}$ on $A$. -/
def weakLeftTrace (r : A → X → Prop) (a b : A) : Prop := ¬ leftTrace r b a

/-- Definitional equality expanding `Order.weakLeftTrace`. -/
theorem weakLeftTrace_def (r : A → X → Prop) (a b : A) :
    weakLeftTrace r a b = ¬ leftTrace r b a := propext Iff.rfl

/-- Characterization of `Order.weakLeftTrace` as negated reversed `Order.leftTrace`. -/
@[grind =] theorem weakLeftTrace_iff {r : A → X → Prop} {a b : A} :
    weakLeftTrace r a b ↔ ¬ leftTrace r b a := Iff.rfl

/-- Negating `Order.weakLeftTrace r a b` recovers `Order.leftTrace r b a`. -/
@[simp, grind =] theorem not_weakLeftTrace_iff {r : A → X → Prop} {a b : A} :
    ¬ weakLeftTrace r a b ↔ leftTrace r b a := Classical.not_not

/-- The weak right trace $x \precsim^{**} y \leftrightarrow \neg (y \prec^{**} x)$ of
$r : A \to X \to \mathrm{Prop}$ on $X$. -/
def weakRightTrace (r : A → X → Prop) (x y : X) : Prop := ¬ rightTrace r y x

/-- Definitional equality expanding `Order.weakRightTrace`. -/
theorem weakRightTrace_def (r : A → X → Prop) (x y : X) :
    weakRightTrace r x y = ¬ rightTrace r y x := propext Iff.rfl

/-- Characterization of `Order.weakRightTrace` as negated reversed `Order.rightTrace`. -/
@[grind =] theorem weakRightTrace_iff {r : A → X → Prop} {x y : X} :
    weakRightTrace r x y ↔ ¬ rightTrace r y x := Iff.rfl

/-- Negating `Order.weakRightTrace r x y` recovers `Order.rightTrace r y x`. -/
@[simp, grind =] theorem not_weakRightTrace_iff {r : A → X → Prop} {x y : X} :
    ¬ weakRightTrace r x y ↔ rightTrace r y x := Classical.not_not

/-- Left trace equivalence $a \sim^* b \leftrightarrow a \precsim^* b \wedge b \precsim^* a$ on
$A$. -/
def leftTraceEquiv (r : A → X → Prop) (a b : A) : Prop :=
  weakLeftTrace r a b ∧ weakLeftTrace r b a

/-- Definitional equality expanding `Order.leftTraceEquiv`. -/
theorem leftTraceEquiv_def (r : A → X → Prop) (a b : A) :
    leftTraceEquiv r a b = (weakLeftTrace r a b ∧ weakLeftTrace r b a) := propext Iff.rfl

/-- Conjunction characterization of `Order.leftTraceEquiv`. -/
@[grind =] theorem leftTraceEquiv_iff {r : A → X → Prop} {a b : A} :
    leftTraceEquiv r a b ↔ weakLeftTrace r a b ∧ weakLeftTrace r b a := Iff.rfl

/-- Right trace equivalence
$x \sim^{**} y \leftrightarrow x \precsim^{**} y \wedge y \precsim^{**} x$ on $X$. -/
def rightTraceEquiv (r : A → X → Prop) (x y : X) : Prop :=
  weakRightTrace r x y ∧ weakRightTrace r y x

/-- Definitional equality expanding `Order.rightTraceEquiv`. -/
theorem rightTraceEquiv_def (r : A → X → Prop) (x y : X) :
    rightTraceEquiv r x y = (weakRightTrace r x y ∧ weakRightTrace r y x) := propext Iff.rfl

/-- Conjunction characterization of `Order.rightTraceEquiv`. -/
@[grind =] theorem rightTraceEquiv_iff {r : A → X → Prop} {x y : X} :
    rightTraceEquiv r x y ↔ weakRightTrace r x y ∧ weakRightTrace r y x := Iff.rfl

/-- Strict left trace of `flip r` equals the reversed strict right trace of $r$. -/
@[simp, grind =] theorem leftTrace_flip {r : A → X → Prop} {x y : X} :
    leftTrace (flip r) x y ↔ rightTrace r y x := exists_congr fun _ ↦ and_comm

/-- Strict right trace of `flip r` equals the reversed strict left trace of $r$. -/
@[simp, grind =] theorem rightTrace_flip {r : A → X → Prop} {a b : A} :
    rightTrace (flip r) a b ↔ leftTrace r b a := exists_congr fun _ ↦ and_comm

/-- Weak left trace of `flip r` equals the reversed weak right trace of $r$. -/
@[simp, grind =] theorem weakLeftTrace_flip {r : A → X → Prop} {x y : X} :
    weakLeftTrace (flip r) x y ↔ weakRightTrace r y x := not_congr leftTrace_flip

/-- Weak right trace of `flip r` equals the reversed weak left trace of $r$. -/
@[simp, grind =] theorem weakRightTrace_flip {r : A → X → Prop} {a b : A} :
    weakRightTrace (flip r) a b ↔ weakLeftTrace r b a := not_congr rightTrace_flip

/-- Left trace equivalence of `flip r` coincides with right trace equivalence of $r$. -/
@[simp, grind =] theorem leftTraceEquiv_flip {r : A → X → Prop} {x y : X} :
    leftTraceEquiv (flip r) x y ↔ rightTraceEquiv r x y := by
  rw [leftTraceEquiv_iff, rightTraceEquiv_iff, weakLeftTrace_flip, weakLeftTrace_flip, and_comm]

/-- Right trace equivalence of `flip r` coincides with left trace equivalence of $r$. -/
@[simp, grind =] theorem rightTraceEquiv_flip {r : A → X → Prop} {a b : A} :
    rightTraceEquiv (flip r) a b ↔ leftTraceEquiv r a b := by
  rw [rightTraceEquiv_iff, leftTraceEquiv_iff, weakRightTrace_flip, weakRightTrace_flip, and_comm]

/-- Contour-inclusion characterization of `Order.weakLeftTrace`: $a \precsim^* b$ holds if and
only if every $x \in X$ satisfying $r(b, x)$ also satisfies $r(a, x)$. -/
theorem weakLeftTrace_iff_forall {r : A → X → Prop} {a b : A} :
    weakLeftTrace r a b ↔ ∀ x : X, r b x → r a x :=
  ⟨fun h x hbx ↦ Classical.byContradiction fun hax ↦ h ⟨x, hbx, hax⟩,
    fun h ⟨x, hbx, hax⟩ ↦ hax (h x hbx)⟩

/-- Contour-inclusion characterization of `Order.weakRightTrace`: $x \precsim^{**} y$ holds if and
only if every $a \in A$ satisfying $r(a, x)$ also satisfies $r(a, y)$. -/
theorem weakRightTrace_iff_forall {r : A → X → Prop} {x y : X} :
    weakRightTrace r x y ↔ ∀ a : A, r a x → r a y :=
  ⟨fun h a hax ↦ Classical.byContradiction fun hay ↦ h ⟨a, hay, hax⟩,
    fun h ⟨a, hay, hax⟩ ↦ hay (h a hax)⟩

/-- Contour-equality characterization of `Order.leftTraceEquiv`: $a \sim^* b$ holds if and only if
$a$ and $b$ have identical upper contours in $X$. -/
theorem leftTraceEquiv_iff_forall {r : A → X → Prop} {a b : A} :
    leftTraceEquiv r a b ↔ ∀ x : X, r a x ↔ r b x := by
  rw [leftTraceEquiv_iff, weakLeftTrace_iff_forall, weakLeftTrace_iff_forall]
  exact ⟨fun ⟨hba, hab⟩ x ↦ ⟨hab x, hba x⟩, fun h ↦ ⟨fun x ↦ (h x).mpr, fun x ↦ (h x).mp⟩⟩

/-- Contour-equality characterization of `Order.rightTraceEquiv`: $x \sim^{**} y$ holds if and
only if $x$ and $y$ have identical lower contours in $A$. -/
theorem rightTraceEquiv_iff_forall {r : A → X → Prop} {x y : X} :
    rightTraceEquiv r x y ↔ ∀ a : A, r a x ↔ r a y := by
  rw [rightTraceEquiv_iff, weakRightTrace_iff_forall, weakRightTrace_iff_forall]
  exact ⟨fun ⟨hxy, hyx⟩ a ↦ ⟨hxy a, hyx a⟩, fun h ↦ ⟨fun a ↦ (h a).mp, fun a ↦ (h a).mpr⟩⟩

/-- Left compatibility of $r$ with `Order.weakLeftTrace`: $a \precsim^* b$ and $r(b, x)$ imply
$r(a, x)$. -/
theorem r_of_weakLeftTrace_of_r {r : A → X → Prop} {a b : A} {x : X}
    (hab : weakLeftTrace r a b) (hbx : r b x) : r a x :=
  weakLeftTrace_iff_forall.mp hab x hbx

/-- Right compatibility of $r$ with `Order.weakRightTrace`: $r(a, x)$ and $x \precsim^{**} y$
imply $r(a, y)$. -/
theorem r_of_r_of_weakRightTrace {r : A → X → Prop} {a : A} {x y : X}
    (hax : r a x) (hxy : weakRightTrace r x y) : r a y :=
  weakRightTrace_iff_forall.mp hxy a hax

/-- Two-sided compatibility of $r$ with weak traces: $a \precsim^* b$, $r(b, x)$, and
$x \precsim^{**} y$ imply $r(a, y)$. -/
theorem r_of_weakLeftTrace_of_r_of_weakRightTrace {r : A → X → Prop} {a b : A} {x y : X}
    (hab : weakLeftTrace r a b) (hbx : r b x) (hxy : weakRightTrace r x y) : r a y :=
  r_of_r_of_weakRightTrace (r_of_weakLeftTrace_of_r hab hbx) hxy

/-- Joint invariance of $r$ under `Order.leftTraceEquiv` on $A$ and `Order.rightTraceEquiv` on
$X$. -/
theorem r_iff_of_leftTraceEquiv_of_rightTraceEquiv {r : A → X → Prop} {a b : A} {x y : X}
    (hab : leftTraceEquiv r a b) (hxy : rightTraceEquiv r x y) : r a x ↔ r b y :=
  (leftTraceEquiv_iff_forall.mp hab x).trans (rightTraceEquiv_iff_forall.mp hxy b)

end Traces

section PreorderSetoidAndTotality

variable {A X : Type*}

/-- Reflexivity of `Order.weakLeftTrace` for any binary relation $r$. -/
@[simp] theorem weakLeftTrace_refl (r : A → X → Prop) (a : A) : weakLeftTrace r a a :=
  fun ⟨_, haz, hnaz⟩ ↦ hnaz haz

/-- Transitivity of `Order.weakLeftTrace` for any binary relation $r$. -/
theorem weakLeftTrace_trans {r : A → X → Prop} {a b c : A}
    (hab : weakLeftTrace r a b) (hbc : weakLeftTrace r b c) : weakLeftTrace r a c :=
  weakLeftTrace_iff_forall.mpr fun _ hcx ↦
    r_of_weakLeftTrace_of_r hab (r_of_weakLeftTrace_of_r hbc hcx)

/-- For every relation $r : A \to X \to \mathrm{Prop}$, `Order.weakLeftTrace r` is a preorder on
$A$. -/
theorem isPreorder_weakLeftTrace (r : A → X → Prop) : IsPreorder A (weakLeftTrace r) where
  refl := weakLeftTrace_refl r
  trans _ _ _ := weakLeftTrace_trans

/-- `IsPreorder` instance for `Order.weakLeftTrace r`. -/
instance instIsPreorderWeakLeftTrace (r : A → X → Prop) : IsPreorder A (weakLeftTrace r) :=
  isPreorder_weakLeftTrace r

/-- Reflexivity of `Order.leftTraceEquiv`. -/
@[simp] theorem leftTraceEquiv_refl (r : A → X → Prop) (a : A) : leftTraceEquiv r a a :=
  ⟨weakLeftTrace_refl r a, weakLeftTrace_refl r a⟩

/-- Symmetry of `Order.leftTraceEquiv`. -/
@[symm] theorem leftTraceEquiv_symm {r : A → X → Prop} {a b : A}
    (hab : leftTraceEquiv r a b) : leftTraceEquiv r b a := ⟨hab.2, hab.1⟩

/-- Transitivity of `Order.leftTraceEquiv`. -/
theorem leftTraceEquiv_trans {r : A → X → Prop} {a b c : A}
    (hab : leftTraceEquiv r a b) (hbc : leftTraceEquiv r b c) : leftTraceEquiv r a c :=
  ⟨weakLeftTrace_trans hab.1 hbc.1, weakLeftTrace_trans hbc.2 hab.2⟩

/-- `Order.leftTraceEquiv r` is an equivalence relation on $A$. -/
theorem equivalence_leftTraceEquiv (r : A → X → Prop) : Equivalence (leftTraceEquiv r) :=
  ⟨leftTraceEquiv_refl r, leftTraceEquiv_symm, leftTraceEquiv_trans⟩

/-- `IsEquiv` instance for `Order.leftTraceEquiv r`. -/
instance instIsEquivLeftTraceEquiv (r : A → X → Prop) : IsEquiv A (leftTraceEquiv r) :=
  IsEquiv.of_equivalence (equivalence_leftTraceEquiv r)

/-- The `Setoid` on $A$ induced by left trace equivalence $a \sim^* b$. -/
def leftTraceSetoid (r : A → X → Prop) : Setoid A :=
  ⟨leftTraceEquiv r, equivalence_leftTraceEquiv r⟩

/-- Definitional equality expanding `Order.leftTraceSetoid`. -/
theorem leftTraceSetoid_def (r : A → X → Prop) :
    leftTraceSetoid r = ⟨leftTraceEquiv r, equivalence_leftTraceEquiv r⟩ :=
  Setoid.ext fun _ _ ↦ Iff.rfl

/-- The underlying relation of `Order.leftTraceSetoid r` is `Order.leftTraceEquiv r`. -/
@[simp] theorem leftTraceSetoid_rel {r : A → X → Prop} {a b : A} :
    (leftTraceSetoid r).r a b ↔ leftTraceEquiv r a b := Iff.rfl

/-- Reflexivity of `Order.weakRightTrace` for any binary relation $r$. -/
@[simp] theorem weakRightTrace_refl (r : A → X → Prop) (x : X) : weakRightTrace r x x :=
  fun ⟨_, hncx, hcx⟩ ↦ hncx hcx

/-- Transitivity of `Order.weakRightTrace` for any binary relation $r$. -/
theorem weakRightTrace_trans {r : A → X → Prop} {x y z : X}
    (hxy : weakRightTrace r x y) (hyz : weakRightTrace r y z) : weakRightTrace r x z :=
  weakRightTrace_iff_forall.mpr fun _ hax ↦
    r_of_r_of_weakRightTrace (r_of_r_of_weakRightTrace hax hxy) hyz

/-- For every relation $r : A \to X \to \mathrm{Prop}$, `Order.weakRightTrace r` is a preorder on
$X$. -/
theorem isPreorder_weakRightTrace (r : A → X → Prop) : IsPreorder X (weakRightTrace r) where
  refl := weakRightTrace_refl r
  trans _ _ _ := weakRightTrace_trans

/-- `IsPreorder` instance for `Order.weakRightTrace r`. -/
instance instIsPreorderWeakRightTrace (r : A → X → Prop) : IsPreorder X (weakRightTrace r) :=
  isPreorder_weakRightTrace r

/-- Reflexivity of `Order.rightTraceEquiv`. -/
@[simp] theorem rightTraceEquiv_refl (r : A → X → Prop) (x : X) : rightTraceEquiv r x x :=
  ⟨weakRightTrace_refl r x, weakRightTrace_refl r x⟩

/-- Symmetry of `Order.rightTraceEquiv`. -/
@[symm] theorem rightTraceEquiv_symm {r : A → X → Prop} {x y : X}
    (hxy : rightTraceEquiv r x y) : rightTraceEquiv r y x := ⟨hxy.2, hxy.1⟩

/-- Transitivity of `Order.rightTraceEquiv`. -/
theorem rightTraceEquiv_trans {r : A → X → Prop} {x y z : X}
    (hxy : rightTraceEquiv r x y) (hyz : rightTraceEquiv r y z) : rightTraceEquiv r x z :=
  ⟨weakRightTrace_trans hxy.1 hyz.1, weakRightTrace_trans hyz.2 hxy.2⟩

/-- `Order.rightTraceEquiv r` is an equivalence relation on $X$. -/
theorem equivalence_rightTraceEquiv (r : A → X → Prop) : Equivalence (rightTraceEquiv r) :=
  ⟨rightTraceEquiv_refl r, rightTraceEquiv_symm, rightTraceEquiv_trans⟩

/-- `IsEquiv` instance for `Order.rightTraceEquiv r`. -/
instance instIsEquivRightTraceEquiv (r : A → X → Prop) : IsEquiv X (rightTraceEquiv r) :=
  IsEquiv.of_equivalence (equivalence_rightTraceEquiv r)

/-- The `Setoid` on $X$ induced by right trace equivalence $x \sim^{**} y$. -/
def rightTraceSetoid (r : A → X → Prop) : Setoid X :=
  ⟨rightTraceEquiv r, equivalence_rightTraceEquiv r⟩

/-- Definitional equality expanding `Order.rightTraceSetoid`. -/
theorem rightTraceSetoid_def (r : A → X → Prop) :
    rightTraceSetoid r = ⟨rightTraceEquiv r, equivalence_rightTraceEquiv r⟩ :=
  Setoid.ext fun _ _ ↦ Iff.rfl

/-- The underlying relation of `Order.rightTraceSetoid r` is `Order.rightTraceEquiv r`. -/
@[simp] theorem rightTraceSetoid_rel {r : A → X → Prop} {x y : X} :
    (rightTraceSetoid r).r x y ↔ rightTraceEquiv r x y := Iff.rfl

/-- Irreflexivity of `Order.leftTrace` for any binary relation $r$. -/
@[simp] theorem leftTrace_irrefl (r : A → X → Prop) (a : A) : ¬ leftTrace r a a :=
  fun ⟨_, haz, hnaz⟩ ↦ hnaz haz

/-- Irreflexivity of `Order.rightTrace` for any binary relation $r$. -/
@[simp] theorem rightTrace_irrefl (r : A → X → Prop) (x : X) : ¬ rightTrace r x x :=
  fun ⟨_, hncx, hcx⟩ ↦ hncx hcx

/-- `Std.Irrefl` instance for `Order.leftTrace r`. -/
instance instStdIrreflLeftTrace (r : A → X → Prop) : Std.Irrefl (leftTrace r) :=
  ⟨leftTrace_irrefl r⟩

/-- `Std.Irrefl` instance for `Order.rightTrace r`. -/
instance instStdIrreflRightTrace (r : A → X → Prop) : Std.Irrefl (rightTrace r) :=
  ⟨rightTrace_irrefl r⟩

/-- Mixed weak-strict transitivity for `Order.leftTrace`: $a \precsim^* b$ and $b \prec^* c$ imply
$a \prec^* c$. -/
theorem leftTrace_of_weakLeftTrace_of_leftTrace {r : A → X → Prop} {a b c : A}
    (hab : weakLeftTrace r a b) (hbc : leftTrace r b c) : leftTrace r a c := by
  obtain ⟨z, hbz, hncz⟩ := hbc; exact ⟨z, r_of_weakLeftTrace_of_r hab hbz, hncz⟩

/-- Mixed strict-weak transitivity for `Order.leftTrace`: $a \prec^* b$ and $b \precsim^* c$ imply
$a \prec^* c$. -/
theorem leftTrace_of_leftTrace_of_weakLeftTrace {r : A → X → Prop} {a b c : A}
    (hab : leftTrace r a b) (hbc : weakLeftTrace r b c) : leftTrace r a c := by
  obtain ⟨z, haz, hnbz⟩ := hab; exact ⟨z, haz, fun hcz ↦ hnbz (r_of_weakLeftTrace_of_r hbc hcz)⟩

/-- Mixed weak-strict transitivity for `Order.rightTrace`: $x \precsim^{**} y$ and
$y \prec^{**} z$ imply $x \prec^{**} z$. -/
theorem rightTrace_of_weakRightTrace_of_rightTrace {r : A → X → Prop} {x y z : X}
    (hxy : weakRightTrace r x y) (hyz : rightTrace r y z) : rightTrace r x z := by
  obtain ⟨c, hncy, hcz⟩ := hyz; exact ⟨c, fun hcx ↦ hncy (r_of_r_of_weakRightTrace hcx hxy), hcz⟩

/-- Mixed strict-weak transitivity for `Order.rightTrace`: $x \prec^{**} y$ and
$y \precsim^{**} z$ imply $x \prec^{**} z$. -/
theorem rightTrace_of_rightTrace_of_weakRightTrace {r : A → X → Prop} {x y z : X}
    (hxy : rightTrace r x y) (hyz : weakRightTrace r y z) : rightTrace r x z := by
  obtain ⟨c, hncx, hcy⟩ := hxy; exact ⟨c, hncx, r_of_r_of_weakRightTrace hcy hyz⟩

/-- For a biorder $r$, the strict left trace $a \prec^* b$ implies $a \precsim^* b$. -/
theorem IsBiorder.weakLeftTrace_of_leftTrace {r : A → X → Prop} (hr : IsBiorder r) {a b : A}
    (hab : leftTrace r a b) : weakLeftTrace r a b := by
  obtain ⟨z, haz, hnbz⟩ := hab
  exact weakLeftTrace_iff_forall.mpr fun x hbx ↦ (hr.ferrers haz hbx).resolve_right hnbz

/-- For a biorder $r$, the strict right trace $x \prec^{**} y$ implies $x \precsim^{**} y$. -/
theorem IsBiorder.weakRightTrace_of_rightTrace {r : A → X → Prop} (hr : IsBiorder r) {x y : X}
    (hxy : rightTrace r x y) : weakRightTrace r x y := by
  obtain ⟨c, hncx, hcy⟩ := hxy
  exact weakRightTrace_iff_forall.mpr fun a hax ↦ (hr.ferrers hax hcy).resolve_right hncx

/-- Asymmetry of `Order.leftTrace` for a biorder $r$. -/
theorem IsBiorder.leftTrace_asymm {r : A → X → Prop} (hr : IsBiorder r) {a b : A}
    (hab : leftTrace r a b) : ¬ leftTrace r b a := hr.weakLeftTrace_of_leftTrace hab

/-- Asymmetry of `Order.rightTrace` for a biorder $r$. -/
theorem IsBiorder.rightTrace_asymm {r : A → X → Prop} (hr : IsBiorder r) {x y : X}
    (hxy : rightTrace r x y) : ¬ rightTrace r y x := hr.weakRightTrace_of_rightTrace hxy

/-- For a biorder $r$, `Order.leftTrace r` is the strict asymmetric part of
`Order.weakLeftTrace r`. -/
theorem IsBiorder.leftTrace_iff_weak_and_not {r : A → X → Prop} (hr : IsBiorder r) {a b : A} :
    leftTrace r a b ↔ weakLeftTrace r a b ∧ ¬ weakLeftTrace r b a :=
  ⟨fun hab ↦ ⟨hr.weakLeftTrace_of_leftTrace hab, not_weakLeftTrace_iff.mpr hab⟩,
    fun ⟨_, hnba⟩ ↦ not_weakLeftTrace_iff.mp hnba⟩

/-- For a biorder $r$, `Order.rightTrace r` is the strict asymmetric part of
`Order.weakRightTrace r`. -/
theorem IsBiorder.rightTrace_iff_weak_and_not {r : A → X → Prop} (hr : IsBiorder r) {x y : X} :
    rightTrace r x y ↔ weakRightTrace r x y ∧ ¬ weakRightTrace r y x :=
  ⟨fun hxy ↦ ⟨hr.weakRightTrace_of_rightTrace hxy, not_weakRightTrace_iff.mpr hxy⟩,
    fun ⟨_, hnyx⟩ ↦ not_weakRightTrace_iff.mp hnyx⟩

/-- Transitivity of `Order.leftTrace` for a biorder $r$. -/
theorem IsBiorder.leftTrace_trans {r : A → X → Prop} (hr : IsBiorder r) {a b c : A}
    (hab : leftTrace r a b) (hbc : leftTrace r b c) : leftTrace r a c :=
  leftTrace_of_weakLeftTrace_of_leftTrace (hr.weakLeftTrace_of_leftTrace hab) hbc

/-- Transitivity of `Order.rightTrace` for a biorder $r$. -/
theorem IsBiorder.rightTrace_trans {r : A → X → Prop} (hr : IsBiorder r) {x y z : X}
    (hxy : rightTrace r x y) (hyz : rightTrace r y z) : rightTrace r x z :=
  rightTrace_of_weakRightTrace_of_rightTrace (hr.weakRightTrace_of_rightTrace hxy) hyz

/-- For a biorder $r$, `Order.leftTrace r` is a strict partial order (`IsStrictOrder`) on $A$. -/
theorem IsBiorder.isStrictOrder_leftTrace {r : A → X → Prop} (hr : IsBiorder r) :
    IsStrictOrder A (leftTrace r) where
  irrefl := leftTrace_irrefl r
  trans _ _ _ := hr.leftTrace_trans

/-- For a biorder $r$, `Order.leftTrace r` is a strict weak order (`IsStrictWeakOrder`) on $A$. -/
theorem IsBiorder.isStrictWeakOrder_leftTrace {r : A → X → Prop} (hr : IsBiorder r) :
    IsStrictWeakOrder A (leftTrace r) where
  toIsStrictOrder := hr.isStrictOrder_leftTrace
  incomp_trans _ _ _ h₁ h₂ := ⟨weakLeftTrace_trans h₂.1 h₁.1, weakLeftTrace_trans h₁.2 h₂.2⟩

/-- For a biorder $r$, `Order.rightTrace r` is a strict partial order (`IsStrictOrder`) on $X$. -/
theorem IsBiorder.isStrictOrder_rightTrace {r : A → X → Prop} (hr : IsBiorder r) :
    IsStrictOrder X (rightTrace r) where
  irrefl := rightTrace_irrefl r
  trans _ _ _ := hr.rightTrace_trans

/-- For a biorder $r$, `Order.rightTrace r` is a strict weak order (`IsStrictWeakOrder`) on
$X$. -/
theorem IsBiorder.isStrictWeakOrder_rightTrace {r : A → X → Prop} (hr : IsBiorder r) :
    IsStrictWeakOrder X (rightTrace r) where
  toIsStrictOrder := hr.isStrictOrder_rightTrace
  incomp_trans _ _ _ h₁ h₂ := ⟨weakRightTrace_trans h₂.1 h₁.1, weakRightTrace_trans h₁.2 h₂.2⟩

/-- For a biorder $r$, the weak left trace `Order.weakLeftTrace r` is total on $A$. -/
theorem IsBiorder.total_weakLeftTrace {r : A → X → Prop} (hr : IsBiorder r) :
    Std.Total (weakLeftTrace r) :=
  ⟨fun a b ↦ by
    by_cases h : leftTrace r b a
    · exact Or.inr (hr.weakLeftTrace_of_leftTrace h)
    · exact Or.inl h⟩

/-- For a biorder $r$, the weak right trace `Order.weakRightTrace r` is total on $X$. -/
theorem IsBiorder.total_weakRightTrace {r : A → X → Prop} (hr : IsBiorder r) :
    Std.Total (weakRightTrace r) :=
  ⟨fun x y ↦ by
    by_cases h : rightTrace r y x
    · exact Or.inr (hr.weakRightTrace_of_rightTrace h)
    · exact Or.inl h⟩

/-- **Doignon--Ducamp--Falmagne left-trace totality theorem**: $r : A \to X \to \mathrm{Prop}$ is
a biorder if and only if its weak left trace `Order.weakLeftTrace r` is total on $A$. -/
theorem isBiorder_iff_total_weakLeftTrace {r : A → X → Prop} :
    IsBiorder r ↔ Std.Total (weakLeftTrace r) :=
  ⟨IsBiorder.total_weakLeftTrace, fun htot a b _ _ hax hby ↦
    (htot.total a b).imp (fun hab ↦ r_of_weakLeftTrace_of_r hab hby)
      (fun hba ↦ r_of_weakLeftTrace_of_r hba hax)⟩

/-- **Doignon--Ducamp--Falmagne right-trace totality theorem**: $r : A \to X \to \mathrm{Prop}$ is
a biorder if and only if its weak right trace `Order.weakRightTrace r` is total on $X$. -/
theorem isBiorder_iff_total_weakRightTrace {r : A → X → Prop} :
    IsBiorder r ↔ Std.Total (weakRightTrace r) :=
  ⟨IsBiorder.total_weakRightTrace, fun htot _ _ x y hax hby ↦
    (htot.total x y).imp (fun hxy ↦ r_of_r_of_weakRightTrace hax hxy)
      (fun hyx ↦ r_of_r_of_weakRightTrace hby hyx)⟩

/-- Totality of `Order.weakLeftTrace r` on $A$ is equivalent to totality of
`Order.weakRightTrace r` on $X$. -/
theorem total_weakLeftTrace_iff_total_weakRightTrace {r : A → X → Prop} :
    Std.Total (weakLeftTrace r) ↔ Std.Total (weakRightTrace r) :=
  isBiorder_iff_total_weakLeftTrace.symm.trans isBiorder_iff_total_weakRightTrace

/-- **Doignon--Ducamp--Falmagne joint trace-totality theorem**: $r : A \to X \to \mathrm{Prop}$ is
a biorder if and only if both `Order.weakLeftTrace r` and `Order.weakRightTrace r` are total. -/
theorem isBiorder_iff_total_traces {r : A → X → Prop} :
    IsBiorder r ↔ Std.Total (weakLeftTrace r) ∧ Std.Total (weakRightTrace r) :=
  ⟨fun hr ↦ ⟨hr.total_weakLeftTrace, hr.total_weakRightTrace⟩,
    fun ⟨hl, _⟩ ↦ isBiorder_iff_total_weakLeftTrace.mpr hl⟩

end PreorderSetoidAndTotality

end Order
