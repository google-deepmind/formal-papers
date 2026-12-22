module

public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.GroupTheory.Perm.Fin

import TauCeti.GroupTheory.GroupAction.FixedPoints

/-!
# Subgroup Fixed-Point Sets and the Table of Marks

This module develops the Burnside mark $\Phi_H(X) = |X^H|$ of a subgroup $H \le G$ acting on a
$G$-set $X$, canonical fixed-point bijections for $G$-equivariant equivalences, disjoint unions,
Cartesian products, indexed products, and conjugate subgroups $g H g^{-1}$, positivity and
trivial-subgroup specializations (building on `TauCeti.fixedPoints_bot`), and the resulting
additivity, multiplicativity, and conjugacy invariance identities of the table of marks.

## Main declarations

- `MulAction.mark`, `MulAction.mark_def`, `MulAction.mark_eq_fintypeCard`,
  `MulAction.mark_pos_iff`, `MulAction.mark_eq_zero_iff`, `MulAction.mark_bot`: Burnside mark
  $\Phi_H(X) = \mathrm{Nat.card}(X^H)$ of a subgroup $H \le G$ on a $G$-set $X$, its finite
  positivity and vanishing characterizations, and its evaluation on the trivial subgroup via
  `TauCeti.fixedPoints_bot`.
- `MulAction.fixedPointsCongr`, `MulAction.fixedPointsSumEquiv`, `MulAction.fixedPointsProdEquiv`,
  `MulAction.fixedPointsPiEquiv`, `MulAction.fixedPointsConjEquiv`: canonical bijections on
  $H$-fixed points across $G$-equivariant bijections, disjoint unions, Cartesian products, indexed
  products, and conjugate subgroups.
- `MulAction.mark_congr`, `MulAction.mark_of_isEmpty`, `MulAction.mark_of_subsingleton`,
  `MulAction.mark_of_unique`, `MulAction.mark_sum`, `MulAction.mark_prod`, `MulAction.mark_pi`,
  `MulAction.mark_conj`: equivariance invariance, boundary evaluations, additivity,
  multiplicativity, and conjugation invariance of Burnside marks.
- `MulAction.mark_bot_perm_fin_three`, `MulAction.mark_top_perm_fin_three`: concrete non-vacuity
  evaluations of Burnside marks on `Equiv.Perm (Fin 3)` acting on `Fin 3`.
-/

@[expose] public section

open scoped Pointwise

namespace MulAction

section BurnsideMarks

variable {G : Type*} [Group G] (H : Subgroup G)
variable (X Y : Type*) [MulAction G X] [MulAction G Y]

variable {H X} in
/-- An element $x \in X$ belongs to the $H$-fixed point set $X^H$ if and only if $h \cdot x = x$
for all $h \in H$. -/
lemma mem_fixedPoints_subgroup {x : X} :
    x ∈ fixedPoints H X ↔ ∀ h ∈ H, h • x = x :=
  mem_fixedPoints.trans Subtype.forall

/-- The Burnside mark $\Phi_H(X) = |X^H| \in \mathbb{N}$ of a subgroup $H \le G$ on a $G$-set $X$,
defined as the cardinality of the $H$-fixed point set $X^H$ (and $0$ when $X^H$ is infinite). -/
noncomputable def mark : ℕ :=
  Nat.card (fixedPoints H X)

/-- Unfolding lemma for the Burnside mark $\Phi_H(X) = \mathrm{Nat.card}(X^H)$. -/
lemma mark_def : mark H X = Nat.card (fixedPoints H X) :=
  rfl

/-- When $X^H$ is equipped with a `Fintype` instance, `MulAction.mark` agrees with `Fintype.card`
on `MulAction.fixedPoints`. -/
lemma mark_eq_fintypeCard [Fintype (fixedPoints H X)] :
    mark H X = Fintype.card (fixedPoints H X) :=
  Nat.card_eq_fintype_card

/-- For a finite $G$-set $X$, the mark $\Phi_H(X)$ is positive if and only if the $H$-fixed point
set $X^H$ is nonempty. -/
lemma mark_pos_iff [Finite X] :
    0 < mark H X ↔ (fixedPoints H X).Nonempty := by
  rw [mark, Nat.card_pos_iff, Set.nonempty_coe_sort]
  exact and_iff_left inferInstance

/-- For a finite $G$-set $X$, the mark $\Phi_H(X)$ is zero if and only if the $H$-fixed point set
$X^H$ is empty. -/
lemma mark_eq_zero_iff [Finite X] :
    mark H X = 0 ↔ fixedPoints H X = ∅ := by
  rw [← not_iff_not, ← ne_eq, ← ne_eq, ← Nat.pos_iff_ne_zero, mark_pos_iff,
    Set.ne_empty_iff_nonempty]

/-- The mark of the trivial subgroup $\bot \le G$ on $X$ equals the cardinality of $X$. -/
@[simp, grind =]
lemma mark_bot : mark (⊥ : Subgroup G) X = Nat.card X := by
  rw [mark, TauCeti.fixedPoints_bot, Nat.card_congr (Equiv.Set.univ X)]

variable {X Y} in
/-- A $G$-equivariant bijection $e : X \simeq Y$ restricts to a bijection $X^H \simeq Y^H$ on
$H$-fixed points. -/
def fixedPointsCongr (e : X ≃ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    fixedPoints H X ≃ fixedPoints H Y where
  toFun x := ⟨e x.val, fun h ↦ (he h.val x.val).symm.trans (congrArg e (x.property h))⟩
  invFun y := ⟨e.symm y.val, fun h ↦ e.injective <|
    (he h.val (e.symm y.val)).trans (by rw [e.apply_symm_apply]; exact y.property h)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

variable {X Y} in
/-- Explicit structure unfolding lemma for `MulAction.fixedPointsCongr`. -/
lemma fixedPointsCongr_def (e : X ≃ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    fixedPointsCongr H e he =
      { toFun := fun x ↦ ⟨e x.val, fun h ↦ (he h.val x.val).symm.trans (congrArg e (x.property h))⟩
        invFun := fun y ↦ ⟨e.symm y.val, fun h ↦ e.injective <|
          (he h.val (e.symm y.val)).trans (by rw [e.apply_symm_apply]; exact y.property h)⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val) } :=
  rfl

variable {X Y} in
/-- Applying `MulAction.fixedPointsCongr` to $x \in X^H$ evaluates $e$ at $x$. -/
@[simp, grind =]
lemma coe_fixedPointsCongr_apply (e : X ≃ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x)
    (x : fixedPoints H X) :
    (fixedPointsCongr H e he x : Y) = e x.val :=
  rfl

variable {X Y} in
/-- Applying the inverse of `MulAction.fixedPointsCongr` to $y \in Y^H$ evaluates $e^{-1}$ at
$y$. -/
@[simp, grind =]
lemma coe_fixedPointsCongr_symm_apply (e : X ≃ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x)
    (y : fixedPoints H Y) :
    ((fixedPointsCongr H e he).symm y : X) = e.symm y.val :=
  rfl

variable {X Y} in
/-- $G$-equivariantly bijective $G$-sets have equal marks: if $e : X \simeq Y$ commutes with the
$G$-action, then $\Phi_H(X) = \Phi_H(Y)$. -/
lemma mark_congr (e : X ≃ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    mark H X = mark H Y :=
  Nat.card_congr (fixedPointsCongr H e he)

variable {H X Y} in
/-- A left summand $\mathrm{inl}(x) \in X \sqcup Y$ is $H$-fixed if and only if $x \in X^H$. -/
lemma inl_mem_fixedPoints_iff {x : X} :
    (Sum.inl x : X ⊕ Y) ∈ fixedPoints H (X ⊕ Y) ↔ x ∈ fixedPoints H X := by
  simp

variable {H X Y} in
/-- A right summand $\mathrm{inr}(y) \in X \sqcup Y$ is $H$-fixed if and only if $y \in Y^H$. -/
lemma inr_mem_fixedPoints_iff {y : Y} :
    (Sum.inr y : X ⊕ Y) ∈ fixedPoints H (X ⊕ Y) ↔ y ∈ fixedPoints H Y := by
  simp

/-- The $H$-fixed point set of a disjoint union $X \sqcup Y$ is the union of the images of $X^H$
and $Y^H$. -/
lemma fixedPoints_sum :
    fixedPoints H (X ⊕ Y) = Sum.inl '' fixedPoints H X ∪ Sum.inr '' fixedPoints H Y := by
  ext (x | y) <;> simp

/-- The canonical bijection $(X \sqcup Y)^H \simeq X^H \sqcup Y^H$ commuting $H$-fixed points with
disjoint unions. -/
def fixedPointsSumEquiv :
    fixedPoints H (X ⊕ Y) ≃ fixedPoints H X ⊕ fixedPoints H Y where
  toFun z := match z with
    | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, inl_mem_fixedPoints_iff.mp hx⟩
    | ⟨Sum.inr y, hy⟩ => Sum.inr ⟨y, inr_mem_fixedPoints_iff.mp hy⟩
  invFun s := match s with
    | Sum.inl ⟨x, hx⟩ => ⟨Sum.inl x, inl_mem_fixedPoints_iff.mpr hx⟩
    | Sum.inr ⟨y, hy⟩ => ⟨Sum.inr y, inr_mem_fixedPoints_iff.mpr hy⟩
  left_inv := by rintro ⟨x | y, h⟩ <;> rfl
  right_inv := by rintro (⟨x, hx⟩ | ⟨y, hy⟩) <;> rfl

/-- Explicit structure unfolding lemma for `MulAction.fixedPointsSumEquiv`. -/
lemma fixedPointsSumEquiv_def :
    fixedPointsSumEquiv H X Y =
      { toFun := fun z ↦ match z with
          | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, inl_mem_fixedPoints_iff.mp hx⟩
          | ⟨Sum.inr y, hy⟩ => Sum.inr ⟨y, inr_mem_fixedPoints_iff.mp hy⟩
        invFun := fun s ↦ match s with
          | Sum.inl ⟨x, hx⟩ => ⟨Sum.inl x, inl_mem_fixedPoints_iff.mpr hx⟩
          | Sum.inr ⟨y, hy⟩ => ⟨Sum.inr y, inr_mem_fixedPoints_iff.mpr hy⟩
        left_inv := by rintro ⟨x | y, h⟩ <;> rfl
        right_inv := by rintro (⟨x, hx⟩ | ⟨y, hy⟩) <;> rfl } :=
  rfl

/-- Evaluating `MulAction.fixedPointsSumEquiv` on a left summand
$\mathrm{inl}(x) \in (X \sqcup Y)^H$. -/
@[simp, grind =]
lemma fixedPointsSumEquiv_inl (x : X) (hx : (Sum.inl x : X ⊕ Y) ∈ fixedPoints H (X ⊕ Y)) :
    fixedPointsSumEquiv H X Y ⟨Sum.inl x, hx⟩ = Sum.inl ⟨x, inl_mem_fixedPoints_iff.mp hx⟩ :=
  rfl

/-- Evaluating `MulAction.fixedPointsSumEquiv` on a right summand
$\mathrm{inr}(y) \in (X \sqcup Y)^H$. -/
@[simp, grind =]
lemma fixedPointsSumEquiv_inr (y : Y) (hy : (Sum.inr y : X ⊕ Y) ∈ fixedPoints H (X ⊕ Y)) :
    fixedPointsSumEquiv H X Y ⟨Sum.inr y, hy⟩ = Sum.inr ⟨y, inr_mem_fixedPoints_iff.mp hy⟩ :=
  rfl

/-- Evaluating the inverse of `MulAction.fixedPointsSumEquiv` on $\mathrm{inl}(x)$ for
$x \in X^H$. -/
@[simp, grind =]
lemma coe_fixedPointsSumEquiv_symm_inl (x : fixedPoints H X) :
    ((fixedPointsSumEquiv H X Y).symm (Sum.inl x) : X ⊕ Y) = (Sum.inl x.val : X ⊕ Y) :=
  rfl

/-- Evaluating the inverse of `MulAction.fixedPointsSumEquiv` on $\mathrm{inr}(y)$ for
$y \in Y^H$. -/
@[simp, grind =]
lemma coe_fixedPointsSumEquiv_symm_inr (y : fixedPoints H Y) :
    ((fixedPointsSumEquiv H X Y).symm (Sum.inr y) : X ⊕ Y) = (Sum.inr y.val : X ⊕ Y) :=
  rfl

variable {H X Y} in
/-- A pair $(x, y) \in X \times Y$ is $H$-fixed if and only if $x \in X^H$ and $y \in Y^H$. -/
lemma prod_mk_mem_fixedPoints_iff {x : X} {y : Y} :
    (x, y) ∈ fixedPoints H (X × Y) ↔ x ∈ fixedPoints H X ∧ y ∈ fixedPoints H Y := by
  simp [forall_and]

/-- Fixed points commute with Cartesian products as sets: $(X \times Y)^H = X^H \times Y^H$. -/
@[simp]
lemma fixedPoints_prod :
    fixedPoints H (X × Y) = fixedPoints H X ×ˢ fixedPoints H Y := by
  ext ⟨x, y⟩
  exact prod_mk_mem_fixedPoints_iff

/-- The canonical bijection $(X \times Y)^H \simeq X^H \times Y^H$ commuting $H$-fixed points with
Cartesian products. -/
def fixedPointsProdEquiv :
    fixedPoints H (X × Y) ≃ fixedPoints H X × fixedPoints H Y where
  toFun z :=
    (⟨z.val.1, (prod_mk_mem_fixedPoints_iff.mp z.property).1⟩,
     ⟨z.val.2, (prod_mk_mem_fixedPoints_iff.mp z.property).2⟩)
  invFun p := ⟨(p.1.val, p.2.val), prod_mk_mem_fixedPoints_iff.mpr ⟨p.1.property, p.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Explicit structure unfolding lemma for `MulAction.fixedPointsProdEquiv`. -/
lemma fixedPointsProdEquiv_def :
    fixedPointsProdEquiv H X Y =
      { toFun := fun z ↦
          (⟨z.val.1, (prod_mk_mem_fixedPoints_iff.mp z.property).1⟩,
           ⟨z.val.2, (prod_mk_mem_fixedPoints_iff.mp z.property).2⟩)
        invFun := fun p ↦ ⟨(p.1.val, p.2.val), prod_mk_mem_fixedPoints_iff.mpr ⟨p.1.property,
          p.2.property⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } :=
  rfl

/-- Evaluating `MulAction.fixedPointsProdEquiv` on $z \in (X \times Y)^H$ projects to its
coordinates in $X^H \times Y^H$. -/
@[simp, grind =]
lemma fixedPointsProdEquiv_apply (z : fixedPoints H (X × Y)) :
    fixedPointsProdEquiv H X Y z =
      (⟨z.val.1, (prod_mk_mem_fixedPoints_iff.mp z.property).1⟩,
       ⟨z.val.2, (prod_mk_mem_fixedPoints_iff.mp z.property).2⟩) :=
  rfl

/-- Evaluating the inverse of `MulAction.fixedPointsProdEquiv` on $(x, y) \in X^H \times Y^H$ forms
the pair $(x, y) \in (X \times Y)^H$. -/
@[simp, grind =]
lemma coe_fixedPointsProdEquiv_symm_apply (p : fixedPoints H X × fixedPoints H Y) :
    ((fixedPointsProdEquiv H X Y).symm p : X × Y) = (p.1.val, p.2.val) :=
  rfl

/-- Fixed points commute with indexed products: $(\prod_i X_i)^H = \prod_i X_i^H$. -/
@[simp]
lemma fixedPoints_pi {ι : Type*} (X : ι → Type*) [∀ i, MulAction G (X i)] :
    fixedPoints H (∀ i, X i) = Set.pi Set.univ (fun i ↦ fixedPoints H (X i)) := by
  ext f
  simp only [mem_fixedPoints, funext_iff, Set.mem_pi, Set.mem_univ, forall_const]
  exact forall_comm

/-- The canonical bijection $(\prod_i X_i)^H \simeq \prod_i X_i^H$ commuting $H$-fixed points with
indexed products. -/
def fixedPointsPiEquiv {ι : Type*} (X : ι → Type*) [∀ i, MulAction G (X i)] :
    fixedPoints H (∀ i, X i) ≃ ∀ i, fixedPoints H (X i) where
  toFun f i := ⟨f.val i, fun h ↦ congr_fun (f.property h) i⟩
  invFun g := ⟨fun i ↦ (g i).val, fun h ↦ funext fun i ↦ (g i).property h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Explicit structure unfolding lemma for `MulAction.fixedPointsPiEquiv`. -/
lemma fixedPointsPiEquiv_def {ι : Type*} (X : ι → Type*) [∀ i, MulAction G (X i)] :
    fixedPointsPiEquiv H X =
      { toFun := fun f i ↦ ⟨f.val i, fun h ↦ congr_fun (f.property h) i⟩
        invFun := fun g ↦ ⟨fun i ↦ (g i).val, fun h ↦ funext fun i ↦ (g i).property h⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } :=
  rfl

/-- Evaluating `MulAction.fixedPointsPiEquiv` on $f \in (\prod_i X_i)^H$ at index $i$ projects to
$f(i)$. -/
@[simp, grind =]
lemma coe_fixedPointsPiEquiv_apply {ι : Type*} (X : ι → Type*) [∀ i, MulAction G (X i)]
    (f : fixedPoints H (∀ i, X i)) (i : ι) :
    (fixedPointsPiEquiv H X f i : X i) = f.val i :=
  rfl

/-- Evaluating the inverse of `MulAction.fixedPointsPiEquiv` on $g \in \prod_i X_i^H$ at index $i$
projects to $g(i)$. -/
@[simp, grind =]
lemma coe_fixedPointsPiEquiv_symm_apply {ι : Type*} (X : ι → Type*) [∀ i, MulAction G (X i)]
    (g : ∀ i, fixedPoints H (X i)) (i : ι) :
    ((fixedPointsPiEquiv H X).symm g : ∀ i, X i) i = (g i).val :=
  rfl

/-- The mark of an empty $G$-set is zero: $\Phi_H(\emptyset) = 0$. -/
@[simp, grind =]
lemma mark_of_isEmpty [IsEmpty X] : mark H X = 0 := by
  simp [mark]

/-- The mark of any nonempty subsingleton $G$-set is one. -/
lemma mark_of_subsingleton [Subsingleton X] [Nonempty X] : mark H X = 1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have : Unique (fixedPoints H X) :=
    ⟨⟨x, fun _ ↦ Subsingleton.elim _ _⟩, fun _ ↦ Subsingleton.elim _ _⟩
  exact Nat.card_unique

/-- The mark of a singleton $G$-set is one: $\Phi_H(\{\ast\}) = 1$. -/
@[simp, grind =]
lemma mark_of_unique [Unique X] : mark H X = 1 :=
  mark_of_subsingleton H X

/-- Additivity of marks on disjoint unions of finite $G$-sets:
$\Phi_H(X \sqcup Y) = \Phi_H(X) + \Phi_H(Y)$. -/
@[simp, grind =]
lemma mark_sum [Finite X] [Finite Y] :
    mark H (X ⊕ Y) = mark H X + mark H Y := by
  rw [mark, Nat.card_congr (fixedPointsSumEquiv H X Y), Nat.card_sum, ← mark, ← mark]

/-- Multiplicativity of marks on Cartesian products of $G$-sets:
$\Phi_H(X \times Y) = \Phi_H(X) \cdot \Phi_H(Y)$. -/
@[simp, grind =]
lemma mark_prod :
    mark H (X × Y) = mark H X * mark H Y := by
  rw [mark, Nat.card_congr (fixedPointsProdEquiv H X Y), Nat.card_prod, ← mark, ← mark]

/-- Multiplicativity of marks on finite indexed products of $G$-sets:
$\Phi_H(\prod_i X_i) = \prod_i \Phi_H(X_i)$. -/
@[simp]
lemma mark_pi {ι : Type*} [Fintype ι] (X : ι → Type*) [∀ i, MulAction G (X i)] :
    mark H (∀ i, X i) = ∏ i, mark H (X i) := by
  rw [mark, Nat.card_congr (fixedPointsPiEquiv H X), Nat.card_pi]
  rfl

variable {H X} in
/-- An element $g \cdot x \in X$ is fixed by the conjugate subgroup $g H g^{-1}$ if and only if
$x \in X^H$. -/
lemma smul_mem_fixedPoints_conj_iff (g : G) {x : X} :
    g • x ∈ fixedPoints (MulAut.conj g • H : Subgroup G) X ↔ x ∈ fixedPoints H X := by
  simp only [mem_fixedPoints_subgroup, Subgroup.mem_smul_pointwise_iff_exists,
    MulAut.smul_def, MulAut.conj_apply]
  refine ⟨fun hx h hh ↦ smul_left_cancel g ?_, ?_⟩
  · simpa [mul_smul] using hx (g * h * g⁻¹) ⟨h, hh, rfl⟩
  · rintro hx _ ⟨h, hh, rfl⟩
    simp [mul_smul, hx h hh]

variable {H X} in
/-- An element $y \in X$ belongs to the conjugate fixed-point set $X^{g H g^{-1}}$ if and only if
$g^{-1} \cdot y \in X^H$. -/
lemma mem_fixedPoints_conj_iff (g : G) {y : X} :
    y ∈ fixedPoints (MulAut.conj g • H : Subgroup G) X ↔ g⁻¹ • y ∈ fixedPoints H X := by
  rw [← smul_mem_fixedPoints_conj_iff (H := H) g, smul_inv_smul]

/-- Acting by $g \in G$ maps the $H$-fixed point set $X^H$ onto the conjugate fixed point set
$X^{g H g^{-1}}$. -/
@[simp]
lemma smul_fixedPoints (g : G) :
    g • fixedPoints H X = fixedPoints (MulAut.conj g • H : Subgroup G) X := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem, mem_fixedPoints_conj_iff]

/-- For any $g \in G$, the action map $x \mapsto g \cdot x$ restricts to a bijection
$X^H \xrightarrow{\sim} X^{g H g^{-1}}$ with inverse $y \mapsto g^{-1} \cdot y$. -/
def fixedPointsConjEquiv (g : G) :
    fixedPoints H X ≃ fixedPoints (MulAut.conj g • H : Subgroup G) X where
  toFun x := ⟨g • x.val, (smul_mem_fixedPoints_conj_iff g).mpr x.property⟩
  invFun y := ⟨g⁻¹ • y.val, (mem_fixedPoints_conj_iff g).mp y.property⟩
  left_inv x := Subtype.ext (inv_smul_smul g x.val)
  right_inv y := Subtype.ext (smul_inv_smul g y.val)

/-- Explicit structure unfolding lemma for `MulAction.fixedPointsConjEquiv`. -/
lemma fixedPointsConjEquiv_def (g : G) :
    fixedPointsConjEquiv H X g =
      { toFun := fun x ↦ ⟨g • x.val, (smul_mem_fixedPoints_conj_iff g).mpr x.property⟩
        invFun := fun y ↦ ⟨g⁻¹ • y.val, (mem_fixedPoints_conj_iff g).mp y.property⟩
        left_inv := fun x ↦ Subtype.ext (inv_smul_smul g x.val)
        right_inv := fun y ↦ Subtype.ext (smul_inv_smul g y.val) } :=
  rfl

/-- Evaluating `MulAction.fixedPointsConjEquiv` on $x \in X^H$ acts by $g$ on $x$. -/
@[simp, grind =]
lemma coe_fixedPointsConjEquiv_apply (g : G) (x : fixedPoints H X) :
    (fixedPointsConjEquiv H X g x : X) = g • x.val :=
  rfl

/-- Evaluating the inverse of `MulAction.fixedPointsConjEquiv` on $y \in X^{g H g^{-1}}$ acts by
$g^{-1}$ on $y$. -/
@[simp, grind =]
lemma coe_fixedPointsConjEquiv_symm_apply (g : G)
    (y : fixedPoints (MulAut.conj g • H : Subgroup G) X) :
    ((fixedPointsConjEquiv H X g).symm y : X) = g⁻¹ • y.val :=
  rfl

/-- Conjugacy invariance of the mark function: for any $g \in G$ and subgroup $H \le G$,
$\Phi_{g H g^{-1}}(X) = \Phi_H(X)$. -/
@[simp, grind =]
lemma mark_conj (g : G) :
    mark (MulAut.conj g • H) X = mark H X :=
  Nat.card_congr (fixedPointsConjEquiv H X g).symm

end BurnsideMarks

section PermFinThreeWitnesses

/-- Non-vacuity witness on the symmetric group $S_3$ acting naturally on $\mathrm{Fin}\,3$:
the mark of the trivial subgroup $\bot$ equals $3$. -/
theorem mark_bot_perm_fin_three :
    mark (⊥ : Subgroup (Equiv.Perm (Fin 3))) (Fin 3) = 3 := by
  simp

/-- Non-tautology witness on the symmetric group $S_3$ acting naturally on $\mathrm{Fin}\,3$:
the full group $\top$ has no fixed points, so its mark is $0$. -/
theorem mark_top_perm_fin_three :
    mark (⊤ : Subgroup (Equiv.Perm (Fin 3))) (Fin 3) = 0 := by
  rw [mark_eq_zero_iff]
  ext i
  simp only [Set.mem_empty_iff_false, iff_false, mem_fixedPoints_subgroup]
  push Not
  refine ⟨Equiv.swap i (i + 1), Subgroup.mem_top _, ?_⟩
  simp

end PermFinThreeWitnesses

end MulAction
