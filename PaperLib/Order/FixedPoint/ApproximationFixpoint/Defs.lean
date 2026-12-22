module

public import PaperLib.Order.Domain.ChainComplete
public import PaperLib.Order.Lattice.ProductBilattice
public import Mathlib.Order.BourbakiWitt
public import Mathlib.Order.FixedPoints

/-!
# Approximation Spaces, CPO Least Fixpoints, and Consistent Approximators

This module lays the order-theoretic foundations of Denecker–Marek–Truszczyński **Approximation
Fixpoint Theory (AFT)** over lattices and chain-complete partial orders, proved entirely under
standard Lean axioms:

1. **CPO Least Fixpoint Theorem (`PaperLib.Order.cpoLfp`)**:
   - Every monotone endomap $f : C \to_o C$ on a chain-complete partial order with bottom element
     (`ChainCompletePartialOrder C`, `OrderBot C`) admits a least pre-fixpoint, which is also its
     least fixpoint (`PaperLib.Order.isLeast_cpoLfp_le`, `PaperLib.Order.isLeast_cpoLfp`).
   - Bridge constructor `PaperLib.Order.IsChainComplete.toChainCompletePartialOrder` from
     `Order.IsChainComplete`.
2. **Consistent Approximation Spaces (`PaperLib.Order.ConsistentPair`)**:
   - Given a preorder or complete lattice $L$, the consistent approximation space
     $L^c = \{ \langle x, y \rangle \in L \times_{\preceq} L \mid x \le y \}$ inside
     `ProductBilattice L L`, equipped with the precision partial order $\le_p$, the pointwise
     truth preorder $\le_\tau$ (`PaperLib.Order.ConsistentPair.trLE`), the bottom element
     $\langle \bot, \top \rangle$, meets (`SemilatticeInf`), nonempty infima, chain completeness
     (`ChainCompletePartialOrder`, `Order.IsChainComplete`), and exact diagonal embedding
     `PaperLib.Order.ConsistentPair.exact`.
3. **Consistent Approximators (`PaperLib.Order.IsExactApproximator`,
   `PaperLib.Order.IsConsistentApproximator`)**:
   - Precision-monotone operators $A : L^c \to_o L^c$ agreeing with an (in general non-monotone)
     operator $O : L \to L$ on exact pairs $A(x, x) = (O(x), O(x))$, together with coordinatewise
     monotonicity and antitonicity of `PaperLib.Order.ConsistentPair.lowerEval` and
     `PaperLib.Order.ConsistentPair.upperEval`, and concrete witnesses on `Bool`.

## Main definitions

- `PaperLib.Order.IsChainComplete.toChainCompletePartialOrder`, `PaperLib.Order.cpoPrefixSet`,
  `PaperLib.Order.cpoLfp`: bridge from `Order.IsChainComplete` and least fixpoint operator on
  chain-complete partial orders with bottom.
- `PaperLib.Order.ConsistentPair`, `PaperLib.Order.ConsistentPair.trLE`,
  `PaperLib.Order.ConsistentPair.IsExact`, `PaperLib.Order.ConsistentPair.exact`,
  `PaperLib.Order.ConsistentPair.chainSup`, `PaperLib.Order.ConsistentPair.instPartialOrder`,
  `PaperLib.Order.ConsistentPair.instOrderBot`, `PaperLib.Order.ConsistentPair.instSemilatticeInf`,
  `PaperLib.Order.ConsistentPair.instChainCompletePartialOrder`,
  `PaperLib.Order.ConsistentPair.instIsChainComplete`: consistent approximation space $L^c$ and its
  order and completeness structure.
- `PaperLib.Order.IsExactApproximator`, `PaperLib.Order.IsConsistentApproximator`,
  `PaperLib.Order.ConsistentPair.lowerEval`, `PaperLib.Order.ConsistentPair.upperEval`: consistent
  approximators and coordinate projections.

## Main results

- `PaperLib.Order.cpoLfp_le`, `PaperLib.Order.le_cpoLfp`, `PaperLib.Order.map_cpoLfp`,
  `PaperLib.Order.isFixedPt_cpoLfp`, `PaperLib.Order.isLeast_cpoLfp_le`,
  `PaperLib.Order.isLeast_cpoLfp`, `PaperLib.Order.cpoLfp_mono`, `PaperLib.Order.cpoLfp_eq_lfp`:
  CPO least fixpoint theorem and agreement with Knaster–Tarski `OrderHom.lfp`.
- `PaperLib.Order.ConsistentPair.chain_fst_le_snd`,
  `PaperLib.Order.ConsistentPair.isGLB_sInf_of_nonempty`: chain completeness and nonempty infima in
  $L^c$.
- `PaperLib.Order.isExactApproximator_iff_exists_isConsistentApproximator`,
  `PaperLib.Order.ConsistentPair.lowerEval_mono_anti`,
  `PaperLib.Order.ConsistentPair.upperEval_anti_mono`,
  `PaperLib.Order.exists_isConsistentApproximator_not_monotone`,
  `PaperLib.Order.exists_not_isExactApproximator`: characterization of exact/consistent
  approximators, coordinate monotonicity/antitonicity, and Boolean witnesses.

## References

- G. Markowsky, *Chain-complete posets and directed sets with applications*, Algebra Universalis
  **6** (1976), 53–68. DOI: `10.1007/bf02485815`.
- A. Tarski, *A lattice-theoretical fixpoint theorem and its applications*, Pacific J. Math. **5**
  (1955), 285–309. DOI: `10.2140/pjm.1955.5.285`.
- M. Denecker, V. W. Marek, M. Truszczyński, *Ultimate approximations in nonmonotonic knowledge
  representation systems*, KR 2002 / arXiv:cs/0205014. DOI: `10.48550/arxiv.cs/0205014`.
- A. Charalambidis, P. Rondogiannis, I. Symeonidou, *Approximation Fixpoint Theory and the
  Well-Founded Semantics of Higher-Order Logic Programs*, Theory Pract. Log. Program. **18**
  (2018), 421–437. DOI: `10.1017/s1471068418000108`.
- B. A. Davey, H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge University
  Press, 2002. DOI: `10.1017/cbo9780511809088`.
* Samuele Pollaci, *Fixpoint Semantics for DatalogMTL with Negation*, arXiv:2601.03841 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Order

open _root_.Order (IsChainComplete chainSup isLUB_chainSup)

section CPOLeastFixpoint

/-- Construct a `ChainCompletePartialOrder` from `Order.IsChainComplete` on a partial order. -/
@[expose, instance_reducible]
noncomputable def IsChainComplete.toChainCompletePartialOrder {C : Type*} [PartialOrder C]
    [IsChainComplete C] : ChainCompletePartialOrder C where
  cSup c := chainSup c.carrier c.Nonempty' c.isChain'
  le_cSup c _ hx := (isLUB_chainSup c.Nonempty' c.isChain').1 hx
  cSup_le c _ hx := (isLUB_chainSup c.Nonempty' c.isChain').2 hx

/-- Definitional characterization of
`PaperLib.Order.IsChainComplete.toChainCompletePartialOrder`. -/
lemma IsChainComplete.toChainCompletePartialOrder_cSup {C : Type*} [PartialOrder C]
    [IsChainComplete C] (c : NonemptyChain C) :
    @ChainCompletePartialOrder.cSup C IsChainComplete.toChainCompletePartialOrder c =
      chainSup c.carrier c.Nonempty' c.isChain' :=
  rfl

open ChainCompletePartialOrder Function

/-- The subset of elements below `f` and below all pre-fixpoints of `f`. -/
def cpoPrefixSet {C : Type*} [PartialOrder C] (f : C →o C) : Set C :=
  { x : C | x ≤ f x ∧ ∀ y : C, f y ≤ y → x ≤ y }

lemma bot_mem_cpoPrefixSet {C : Type*} [PartialOrder C] [OrderBot C] (f : C →o C) :
    (⊥ : C) ∈ cpoPrefixSet f :=
  ⟨bot_le, fun _ _ ↦ bot_le⟩

lemma map_mem_cpoPrefixSet {C : Type*} [PartialOrder C] (f : C →o C) {x : C}
    (hx : x ∈ cpoPrefixSet f) : f x ∈ cpoPrefixSet f :=
  ⟨f.mono hx.1, fun y hy ↦ (f.mono (hx.2 y hy)).trans hy⟩

private lemma val_image_isChain {C : Type*} [PartialOrder C] {P : Set C}
    (c : NonemptyChain { x : C // x ∈ P }) :
    IsChain (· ≤ ·) ((_root_.Subtype.val : { x : C // x ∈ P } → C) '' c.carrier) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _
  exact c.isChain'.total hx hy

private def cpoChainLift {C : Type*} [PartialOrder C] {P : Set C}
    (c : NonemptyChain { x : C // x ∈ P }) : NonemptyChain C :=
  ⟨_root_.Subtype.val '' c.carrier, c.Nonempty'.image _, val_image_isChain c⟩

private lemma cSup_mem_cpoPrefixSet {C : Type*} [ChainCompletePartialOrder C] (f : C →o C)
    (c : NonemptyChain { x : C // x ∈ cpoPrefixSet f }) :
    cSup (cpoChainLift c) ∈ cpoPrefixSet f := by
  refine ⟨cSup_le (cpoChainLift c) _ ?_, fun y hy ↦ cSup_le (cpoChainLift c) y ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact x.property.1.trans (f.mono (le_cSup (cpoChainLift c) x.val ⟨x, hx, rfl⟩))
  · rintro _ ⟨x, hx, rfl⟩
    exact x.property.2 y hy

@[instance_reducible]
private def cpoPrefixChainComplete {C : Type*} [ChainCompletePartialOrder C]
    (f : C →o C) : ChainCompletePartialOrder { x : C // x ∈ cpoPrefixSet f } where
  toPartialOrder := inferInstance
  cSup c := ⟨cSup (cpoChainLift c), cSup_mem_cpoPrefixSet f c⟩
  le_cSup c x hx := le_cSup (cpoChainLift c) x.val ⟨x, hx, rfl⟩
  cSup_le c b h := cSup_le (cpoChainLift c) b.val fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ h x hx

lemma exists_least_prefixpt_cpo {C : Type*} [ChainCompletePartialOrder C] [OrderBot C]
    (f : C →o C) : ∃ u : C, f u = u ∧ ∀ y : C, f y ≤ y → u ≤ y := by
  let g : { x : C // x ∈ cpoPrefixSet f } → { x : C // x ∈ cpoPrefixSet f } :=
    fun x ↦ ⟨f x.val, map_mem_cpoPrefixSet f x.property⟩
  obtain ⟨u, hu⟩ := @nonempty_fixedPoints_of_inflationary
    { x : C // x ∈ cpoPrefixSet f } (cpoPrefixChainComplete f) g
    ⟨⟨⊥, bot_mem_cpoPrefixSet f⟩⟩ fun x ↦ x.property.1
  exact ⟨u.val, congrArg _root_.Subtype.val hu, u.property.2⟩

/-- The least fixpoint (equivalently, least pre-fixpoint) of a monotone operator `f : C →o C` on
a chain-complete partial order with bottom element. -/
noncomputable def cpoLfp {C : Type*} [ChainCompletePartialOrder C] [OrderBot C]
    (f : C →o C) : C :=
  (exists_least_prefixpt_cpo f).choose

/-- Definitional specification of `PaperLib.Order.cpoLfp`. -/
lemma cpoLfp_spec {C : Type*} [ChainCompletePartialOrder C] [OrderBot C] (f : C →o C) :
    f (cpoLfp f) = cpoLfp f ∧ ∀ y : C, f y ≤ y → cpoLfp f ≤ y :=
  (exists_least_prefixpt_cpo f).choose_spec

/-- `PaperLib.Order.cpoLfp` is a fixpoint of `f`. -/
@[simp]
theorem map_cpoLfp {C : Type*} [ChainCompletePartialOrder C] [OrderBot C] (f : C →o C) :
    f (cpoLfp f) = cpoLfp f :=
  (cpoLfp_spec f).1

/-- `PaperLib.Order.cpoLfp` satisfies `Function.IsFixedPt f`. -/
theorem isFixedPt_cpoLfp {C : Type*} [ChainCompletePartialOrder C] [OrderBot C] (f : C →o C) :
    IsFixedPt f (cpoLfp f) :=
  map_cpoLfp f

/-- Every pre-fixpoint of `f` lies above `PaperLib.Order.cpoLfp f`. -/
theorem cpoLfp_le {C : Type*} [ChainCompletePartialOrder C] [OrderBot C] (f : C →o C) {a : C}
    (h : f a ≤ a) : cpoLfp f ≤ a :=
  (cpoLfp_spec f).2 a h

/-- Every fixpoint of `f` lies above `PaperLib.Order.cpoLfp f`. -/
theorem cpoLfp_le_fixed {C : Type*} [ChainCompletePartialOrder C] [OrderBot C] (f : C →o C)
    {a : C} (h : f a = a) : cpoLfp f ≤ a :=
  cpoLfp_le f h.le

/-- Lower-bound characterization of `PaperLib.Order.cpoLfp`. -/
theorem le_cpoLfp {C : Type*} [ChainCompletePartialOrder C] [OrderBot C] (f : C →o C) {a : C}
    (h : ∀ b : C, f b ≤ b → a ≤ b) : a ≤ cpoLfp f :=
  h (cpoLfp f) (map_cpoLfp f).le

/-- `PaperLib.Order.cpoLfp f` is the least pre-fixpoint of `f`. -/
theorem isLeast_cpoLfp_le {C : Type*} [ChainCompletePartialOrder C] [OrderBot C] (f : C →o C) :
    IsLeast { a : C | f a ≤ a } (cpoLfp f) :=
  ⟨(map_cpoLfp f).le, fun _ h ↦ cpoLfp_le f h⟩

/-- `PaperLib.Order.cpoLfp f` is the least fixpoint of `f`. -/
theorem isLeast_cpoLfp {C : Type*} [ChainCompletePartialOrder C] [OrderBot C] (f : C →o C) :
    IsLeast (fixedPoints f) (cpoLfp f) :=
  ⟨isFixedPt_cpoLfp f, fun _ h ↦ cpoLfp_le_fixed f h⟩

/-- `PaperLib.Order.cpoLfp` is monotone in the operator `f`. -/
theorem cpoLfp_mono {C : Type*} [ChainCompletePartialOrder C] [OrderBot C] {f g : C →o C}
    (h : f ≤ g) : cpoLfp f ≤ cpoLfp g :=
  cpoLfp_le f ((h (cpoLfp g)).trans (map_cpoLfp g).le)

/-- On a complete lattice, `PaperLib.Order.cpoLfp` agrees with `OrderHom.lfp`. -/
@[simp]
theorem cpoLfp_eq_lfp {C : Type*} [CompleteLattice C] (f : C →o C) : cpoLfp f = f.lfp :=
  le_antisymm (cpoLfp_le f f.map_lfp.le) (f.lfp_le (map_cpoLfp f).le)

end CPOLeastFixpoint

section ConsistentPairSpace

/-- The **consistent approximation space** $L^c = \{\langle x, y \rangle \in L \times L \mid
x \le y\}$ associated to a preordered set or lattice $L$, embedded into the twisted product
bilattice `ProductBilattice L L`. -/
structure ConsistentPair (L : Type*) [LE L] where
  /-- Underlying element of the twisted product bilattice `ProductBilattice L L`. -/
  toProductBilattice : ProductBilattice L L
  /-- Consistency condition $x \le y$. -/
  fst_le_snd : toProductBilattice.fst ≤ toProductBilattice.snd

namespace ConsistentPair

variable {L : Type*}

section Basic

variable [LE L]

/-- First (lower / certain) coordinate of a consistent pair. -/
@[expose] def fst (p : ConsistentPair L) : L := p.toProductBilattice.fst

/-- Second (upper / possible) coordinate of a consistent pair. -/
@[expose] def snd (p : ConsistentPair L) : L := p.toProductBilattice.snd

/-- Construct a consistent pair directly from two coordinates satisfying `fst ≤ snd`. -/
@[expose] def mk' (x y : L) (h : x ≤ y) : ConsistentPair L := ⟨⟨x, y⟩, h⟩

/-- First coordinate of `PaperLib.Order.ConsistentPair.mk'`. -/
@[simp, grind =] lemma fst_mk' (x y : L) (h : x ≤ y) : (mk' x y h).fst = x := rfl

/-- Second coordinate of `PaperLib.Order.ConsistentPair.mk'`. -/
@[simp, grind =] lemma snd_mk' (x y : L) (h : x ≤ y) : (mk' x y h).snd = y := rfl

/-- Underlying bilattice element of `PaperLib.Order.ConsistentPair.mk'`. -/
@[simp, grind =] lemma toProductBilattice_mk' (x y : L) (h : x ≤ y) :
    (mk' x y h).toProductBilattice = ⟨x, y⟩ := rfl

/-- Consistency inequality $p.\mathrm{fst} \le p.\mathrm{snd}$. -/
lemma le_coord (p : ConsistentPair L) : p.fst ≤ p.snd := p.fst_le_snd

/-- Extensionality for `PaperLib.Order.ConsistentPair`: two consistent pairs are equal iff their
first and second coordinates coincide. -/
@[ext]
theorem ext {p q : ConsistentPair L} (h₁ : p.fst = q.fst) (h₂ : p.snd = q.snd) : p = q := by
  cases p with
  | mk bp hp =>
    cases q with
    | mk bq hq =>
      have hb : bp = bq := ProductBilattice.ext h₁ h₂
      subst hb
      rfl

/-- Canonical equivalence between `PaperLib.Order.ConsistentPair L` and the subtype
`{ p : ProductBilattice L L // p.fst ≤ p.snd }`. -/
@[expose]
def equivSubtype : ConsistentPair L ≃ { p : ProductBilattice L L // p.fst ≤ p.snd } where
  toFun p := ⟨p.toProductBilattice, p.fst_le_snd⟩
  invFun p := ⟨p.val, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `PaperLib.Order.ConsistentPair.equivSubtype`. -/
@[simp, grind =] lemma equivSubtype_apply (p : ConsistentPair L) :
    (equivSubtype p).val = p.toProductBilattice := rfl

/-- Evaluation of `PaperLib.Order.ConsistentPair.equivSubtype.symm`. -/
@[simp, grind =] lemma equivSubtype_symm_apply
    (p : { p : ProductBilattice L L // p.fst ≤ p.snd }) :
    (equivSubtype.symm p).toProductBilattice = p.val := rfl

/-- Precision order $\le_p$ on `PaperLib.Order.ConsistentPair L` inherited from
`ProductBilattice L L`:
$\langle x_1, y_1 \rangle \le_p \langle x_2, y_2 \rangle \iff x_1 \le x_2 \land y_2 \le y_1$. -/
instance instLE : LE (ConsistentPair L) where
  le p q := p.toProductBilattice ≤ q.toProductBilattice

/-- Coordinatewise characterization of the precision order $\le_p$ on
`PaperLib.Order.ConsistentPair L`. -/
@[simp, grind =]
lemma le_iff {p q : ConsistentPair L} : p ≤ q ↔ p.fst ≤ q.fst ∧ q.snd ≤ p.snd := Iff.rfl

/-- `PaperLib.Order.ConsistentPair.toProductBilattice` reflects and preserves `≤`. -/
lemma toProductBilattice_le_iff {p q : ConsistentPair L} :
    p.toProductBilattice ≤ q.toProductBilattice ↔ p ≤ q := Iff.rfl

/-- Pointwise **truth order** $\le_\tau$ on `PaperLib.Order.ConsistentPair L`:
$\langle x_1, y_1 \rangle \le_\tau \langle x_2, y_2 \rangle \iff x_1 \le x_2 \land y_1 \le y_2$. -/
@[expose] def trLE (p q : ConsistentPair L) : Prop := p.fst ≤ q.fst ∧ p.snd ≤ q.snd

/-- Definitional characterization of `PaperLib.Order.ConsistentPair.trLE`. -/
@[simp, grind =]
lemma trLE_iff {p q : ConsistentPair L} : trLE p q ↔ p.fst ≤ q.fst ∧ p.snd ≤ q.snd := Iff.rfl

/-- A consistent pair $\langle x, y \rangle \in L^c$ is **exact** if $x = y$. -/
@[expose] def IsExact (p : ConsistentPair L) : Prop := p.fst = p.snd

/-- Definitional characterization of `PaperLib.Order.ConsistentPair.IsExact`. -/
@[simp, grind =]
lemma isExact_iff {p : ConsistentPair L} : IsExact p ↔ p.fst = p.snd := Iff.rfl

/-- Explicit decidable equality on `PaperLib.Order.ConsistentPair L`. -/
@[expose, instance_reducible]
def decidableEq [DecidableEq L] : DecidableEq (ConsistentPair L) :=
  fun p q ↦ decidable_of_iff (p.fst = q.fst ∧ p.snd = q.snd)
    ⟨fun ⟨h₁, h₂⟩ ↦ ext h₁ h₂, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

attribute [instance] decidableEq

/-- Explicit decidable precision order on `PaperLib.Order.ConsistentPair L`. -/
@[expose, instance_reducible]
def decidableLE [DecidableRel (· ≤ · : L → L → Prop)] :
    DecidableRel (· ≤ · : ConsistentPair L → ConsistentPair L → Prop) :=
  fun p q ↦ decidable_of_iff (p.fst ≤ q.fst ∧ q.snd ≤ p.snd) le_iff.symm

attribute [instance] decidableLE

end Basic

section PreorderAndPartialOrder

/-- Preorder structure on `PaperLib.Order.ConsistentPair L` for the precision order $\le_p$. -/
instance instPreorder [Preorder L] : Preorder (ConsistentPair L) where
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Reflexivity of the truth order `PaperLib.Order.ConsistentPair.trLE`. -/
lemma trLE_refl [Preorder L] (p : ConsistentPair L) : trLE p p := ⟨le_rfl, le_rfl⟩

/-- Transitivity of the truth order `PaperLib.Order.ConsistentPair.trLE`. -/
lemma trLE_trans [Preorder L] {p q r : ConsistentPair L} (h₁ : trLE p q) (h₂ : trLE q r) :
    trLE p r :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- Partial order structure on `PaperLib.Order.ConsistentPair L` for the precision order
$\le_p$. -/
instance instPartialOrder [PartialOrder L] : PartialOrder (ConsistentPair L) where
  le_antisymm _ _ h₁ h₂ := ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₂.2 h₁.2)

/-- Antisymmetry of the truth order `PaperLib.Order.ConsistentPair.trLE`. -/
lemma trLE_antisymm [PartialOrder L] {p q : ConsistentPair L} (h₁ : trLE p q) (h₂ : trLE q p) :
    p = q :=
  ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₁.2 h₂.2)

/-- Canonical exact diagonal embedding $x \mapsto \langle x, x \rangle$ into
`PaperLib.Order.ConsistentPair L`. -/
@[expose] def exact [Preorder L] (x : L) : ConsistentPair L := mk' x x le_rfl

/-- First coordinate of `PaperLib.Order.ConsistentPair.exact`. -/
@[simp, grind =] lemma fst_exact [Preorder L] (x : L) : (exact x).fst = x := rfl

/-- Second coordinate of `PaperLib.Order.ConsistentPair.exact`. -/
@[simp, grind =] lemma snd_exact [Preorder L] (x : L) : (exact x).snd = x := rfl

/-- Underlying bilattice pair of `PaperLib.Order.ConsistentPair.exact`. -/
@[simp, grind =] lemma toProductBilattice_exact [Preorder L] (x : L) :
    (exact x).toProductBilattice = ⟨x, x⟩ := rfl

/-- `PaperLib.Order.ConsistentPair.exact` is injective. -/
@[simp]
lemma exact_inj [Preorder L] {x y : L} : exact x = exact y ↔ x = y :=
  ⟨fun h ↦ congrArg fst h, fun h ↦ h ▸ rfl⟩

/-- An element is exact iff it lies in the image of `PaperLib.Order.ConsistentPair.exact`. -/
lemma isExact_iff_exists_exact [Preorder L] {p : ConsistentPair L} :
    p.IsExact ↔ ∃ x : L, p = exact x :=
  ⟨fun h ↦ ⟨p.fst, ext rfl h.symm⟩, fun ⟨_, hx⟩ ↦ hx ▸ rfl⟩

/-- Every exact pair is exact. -/
lemma isExact_exact [Preorder L] (x : L) : (exact x).IsExact := rfl

/-- Under precision order $\le_p$, two exact pairs are comparable iff they are equal. -/
lemma exact_le_exact_iff [PartialOrder L] {x y : L} : exact x ≤ exact y ↔ x = y :=
  ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₁ h₂, fun h ↦ h ▸ le_rfl⟩

/-- Under truth order $\le_\tau$, `PaperLib.Order.ConsistentPair.exact` is an order embedding. -/
lemma trLE_exact_iff [Preorder L] {x y : L} : trLE (exact x) (exact y) ↔ x ≤ y :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, h⟩⟩

/-- Precision comparison against an exact pair is an interval membership test
$x \in [p.\mathrm{fst}, p.\mathrm{snd}]$. -/
lemma le_exact_iff [Preorder L] {p : ConsistentPair L} {x : L} :
    p ≤ exact x ↔ p.fst ≤ x ∧ x ≤ p.snd :=
  Iff.rfl

/-- An exact pair is $\le_p$-maximal in `PaperLib.Order.ConsistentPair L`. -/
lemma eq_of_exact_le [PartialOrder L] {x : L} {p : ConsistentPair L} (h : exact x ≤ p) :
    p = exact x :=
  ext (le_antisymm (p.le_coord.trans h.2) h.1) (le_antisymm h.2 (h.1.trans p.le_coord))

/-- The first coordinate `PaperLib.Order.ConsistentPair.fst` is $\le_p$-monotone. -/
lemma fst_mono [Preorder L] : Monotone (fst : ConsistentPair L → L) :=
  fun _ _ h ↦ h.1

/-- The second coordinate `PaperLib.Order.ConsistentPair.snd` is $\le_p$-antitone. -/
lemma snd_anti [Preorder L] : Antitone (snd : ConsistentPair L → L) :=
  fun _ _ h ↦ h.2

/-- Nonemptiness of `PaperLib.Order.ConsistentPair L` from nonemptiness of `L`. -/
instance instNonempty [Preorder L] [Nonempty L] : Nonempty (ConsistentPair L) :=
  ⟨exact (Classical.arbitrary L)⟩

/-- Inhabited instance on `PaperLib.Order.ConsistentPair L` from inhabited `L`. -/
instance instInhabited [Preorder L] [Inhabited L] : Inhabited (ConsistentPair L) :=
  ⟨exact default⟩

/-- `PaperLib.Order.ConsistentPair L` is nontrivial when `L` is nontrivial. -/
instance instNontrivial [Preorder L] [Nontrivial L] : Nontrivial (ConsistentPair L) :=
  ⟨⟨exact (exists_pair_ne L).choose, exact (exists_pair_ne L).choose_spec.choose,
    fun h ↦ (exists_pair_ne L).choose_spec.choose_spec (exact_inj.mp h)⟩⟩

end PreorderAndPartialOrder

section BoundedAndLattice

/-- Least precise element $\bot = \langle \bot, \top \rangle$ of
`PaperLib.Order.ConsistentPair L`. -/
instance instBot [Preorder L] [BoundedOrder L] : Bot (ConsistentPair L) where
  bot := mk' ⊥ ⊤ bot_le

/-- First coordinate of $\bot$ in `PaperLib.Order.ConsistentPair L`. -/
@[simp, grind =] lemma fst_bot [Preorder L] [BoundedOrder L] :
    (⊥ : ConsistentPair L).fst = ⊥ := rfl

/-- Second coordinate of $\bot$ in `PaperLib.Order.ConsistentPair L`. -/
@[simp, grind =] lemma snd_bot [Preorder L] [BoundedOrder L] :
    (⊥ : ConsistentPair L).snd = ⊤ := rfl

/-- `OrderBot` structure on `PaperLib.Order.ConsistentPair L` with
$\bot = \langle \bot, \top \rangle$. -/
instance instOrderBot [Preorder L] [BoundedOrder L] : OrderBot (ConsistentPair L) where
  bot_le _ := ⟨bot_le, le_top⟩

/-- Precision meet $\langle x_1, y_1 \rangle \sqcap_p \langle x_2, y_2 \rangle =
\langle x_1 \sqcap x_2, y_1 \sqcup y_2 \rangle$ on `PaperLib.Order.ConsistentPair L`. -/
instance instMin [Lattice L] : Min (ConsistentPair L) where
  min p q := mk' (p.fst ⊓ q.fst) (p.snd ⊔ q.snd) (inf_le_of_left_le (p.le_coord.trans le_sup_left))

/-- First coordinate of precision meet in `PaperLib.Order.ConsistentPair L`. -/
@[simp, grind =] lemma fst_inf [Lattice L] (p q : ConsistentPair L) :
    (p ⊓ q).fst = p.fst ⊓ q.fst := rfl

/-- Second coordinate of precision meet in `PaperLib.Order.ConsistentPair L`. -/
@[simp, grind =] lemma snd_inf [Lattice L] (p q : ConsistentPair L) :
    (p ⊓ q).snd = p.snd ⊔ q.snd := rfl

/-- `SemilatticeInf` structure on `PaperLib.Order.ConsistentPair L` for the precision order
$\le_p$. -/
instance instSemilatticeInf [Lattice L] : SemilatticeInf (ConsistentPair L) where
  inf := Min.min
  inf_le_left _ _ := ⟨inf_le_left, le_sup_left⟩
  inf_le_right _ _ := ⟨inf_le_right, le_sup_right⟩
  le_inf _ _ _ h₁ h₂ := ⟨le_inf h₁.1 h₂.1, sup_le h₁.2 h₂.2⟩

end BoundedAndLattice

section CompleteLatticeProperties

variable [CompleteLattice L]

lemma chain_fst_le_snd {c : Set (ConsistentPair L)}
    (hc : IsChain (· ≤ ·) c) :
    sSup (fst '' c) ≤ sInf (snd '' c) := by
  refine sSup_le ?_
  rintro _ ⟨p, hp, rfl⟩
  refine le_sInf ?_
  rintro _ ⟨q, hq, rfl⟩
  rcases eq_or_ne p q with rfl | hne
  · exact p.le_coord
  · rcases hc hp hq hne with hpq | hqp
    · exact hpq.1.trans q.le_coord
    · exact p.le_coord.trans hqp.2

/-- Precision supremum of a nonempty chain in `PaperLib.Order.ConsistentPair L`. -/
@[expose]
def chainSup (c : NonemptyChain (ConsistentPair L)) : ConsistentPair L :=
  mk' (sSup (fst '' c.carrier)) (sInf (snd '' c.carrier)) (chain_fst_le_snd c.isChain')

/-- First coordinate of `PaperLib.Order.ConsistentPair.chainSup`. -/
@[simp, grind =] lemma fst_chainSup (c : NonemptyChain (ConsistentPair L)) :
    (chainSup c).fst = sSup (fst '' c.carrier) := rfl

/-- Second coordinate of `PaperLib.Order.ConsistentPair.chainSup`. -/
@[simp, grind =] lemma snd_chainSup (c : NonemptyChain (ConsistentPair L)) :
    (chainSup c).snd = sInf (snd '' c.carrier) := rfl

/-- `ChainCompletePartialOrder` structure on `PaperLib.Order.ConsistentPair L` under precision
order. -/
instance instChainCompletePartialOrder : ChainCompletePartialOrder (ConsistentPair L) where
  cSup := chainSup
  le_cSup _ p hp := ⟨le_sSup ⟨p, hp, rfl⟩, sInf_le ⟨p, hp, rfl⟩⟩
  cSup_le _ _ h := ⟨sSup_le fun _ ⟨q, hq, hEq⟩ ↦ hEq ▸ (h q hq).1,
    le_sInf fun _ ⟨q, hq, hEq⟩ ↦ hEq ▸ (h q hq).2⟩

/-- `Order.IsChainComplete` instance on `PaperLib.Order.ConsistentPair L`. -/
instance instIsChainComplete : IsChainComplete (ConsistentPair L) where
  exists_isLUB C hne hchain := by
    let c : NonemptyChain (ConsistentPair L) := ⟨C, hne, hchain⟩
    exact ⟨chainSup c, fun _ hp ↦ ChainCompletePartialOrder.le_cSup c _ hp,
      fun _ hb ↦ ChainCompletePartialOrder.cSup_le c _ hb⟩

/-- Every nonempty subset `S` of `PaperLib.Order.ConsistentPair L` admits a greatest lower bound
in `PaperLib.Order.ConsistentPair L`, namely `⟨sInf (fst '' S), sSup (snd '' S)⟩`. -/
lemma isGLB_sInf_of_nonempty {S : Set (ConsistentPair L)} (hS : S.Nonempty) :
    ∃ hle : sInf (fst '' S) ≤ sSup (snd '' S),
      IsGLB S (mk' (sInf (fst '' S)) (sSup (snd '' S)) hle) := by
  obtain ⟨p₀, hp₀⟩ := hS
  have hle : sInf (fst '' S) ≤ sSup (snd '' S) :=
    (sInf_le (Set.mem_image_of_mem fst hp₀)).trans
      (p₀.le_coord.trans (le_sSup (Set.mem_image_of_mem snd hp₀)))
  refine ⟨hle, ⟨fun p hp ↦ ⟨sInf_le (Set.mem_image_of_mem fst hp),
      le_sSup (Set.mem_image_of_mem snd hp)⟩,
    fun b hb ↦ ⟨le_sInf fun _ ⟨p, hp, hEq⟩ ↦ hEq ▸ (hb hp).1,
      sSup_le fun _ ⟨p, hp, hEq⟩ ↦ hEq ▸ (hb hp).2⟩⟩⟩

end CompleteLatticeProperties

end ConsistentPair

section Approximators

variable {L : Type*}

/-- An operator $A : L^c \to_o L^c$ is an **exact approximator** (consistent on exact pairs)
if $A(x, x)$ is exact for every $x \in L$. -/
@[expose]
def IsExactApproximator [Preorder L] (A : ConsistentPair L →o ConsistentPair L) : Prop :=
  ∀ x : L, (A (ConsistentPair.exact x)).IsExact

/-- Unfolding characterization of `PaperLib.Order.IsExactApproximator`. -/
@[grind =]
theorem isExactApproximator_iff [Preorder L] (A : ConsistentPair L →o ConsistentPair L) :
    IsExactApproximator A ↔ ∀ x : L, (A (ConsistentPair.exact x)).fst =
      (A (ConsistentPair.exact x)).snd :=
  Iff.rfl

/-- An operator $A : L^c \to_o L^c$ is a **consistent approximator** of $O : L \to L$ if
$A(x, x) = (O(x), O(x))$ for every $x \in L$. Notice that $O$ need not be monotone. -/
@[expose]
def IsConsistentApproximator [Preorder L] (A : ConsistentPair L →o ConsistentPair L)
    (O : L → L) : Prop :=
  ∀ x : L, A (ConsistentPair.exact x) = ConsistentPair.exact (O x)

/-- Unfolding characterization of `PaperLib.Order.IsConsistentApproximator`. -/
@[grind =]
theorem isConsistentApproximator_iff [Preorder L] (A : ConsistentPair L →o ConsistentPair L)
    (O : L → L) :
    IsConsistentApproximator A O ↔
      ∀ x : L, A (ConsistentPair.exact x) = ConsistentPair.exact (O x) :=
  Iff.rfl

/-- Every consistent approximator of `O` is an exact approximator. -/
lemma IsConsistentApproximator.isExactApproximator [Preorder L]
    {A : ConsistentPair L →o ConsistentPair L} {O : L → L}
    (hA : IsConsistentApproximator A O) : IsExactApproximator A := by
  intro x
  rw [ConsistentPair.isExact_iff, hA x, ConsistentPair.fst_exact, ConsistentPair.snd_exact]

/-- If `A` is a consistent approximator of `O`, then `(A (exact x)).fst = O x`. -/
lemma IsConsistentApproximator.fst_exact [Preorder L]
    {A : ConsistentPair L →o ConsistentPair L} {O : L → L}
    (hA : IsConsistentApproximator A O) (x : L) :
    (A (ConsistentPair.exact x)).fst = O x := by
  rw [hA x, ConsistentPair.fst_exact]

/-- If `A` is a consistent approximator of `O`, then `(A (exact x)).snd = O x`. -/
lemma IsConsistentApproximator.snd_exact [Preorder L]
    {A : ConsistentPair L →o ConsistentPair L} {O : L → L}
    (hA : IsConsistentApproximator A O) (x : L) :
    (A (ConsistentPair.exact x)).snd = O x := by
  rw [hA x, ConsistentPair.snd_exact]

/-- An operator `A` is an exact approximator if and only if it consistently approximates some
operator `O : L → L`. -/
theorem isExactApproximator_iff_exists_isConsistentApproximator [Preorder L]
    (A : ConsistentPair L →o ConsistentPair L) :
    IsExactApproximator A ↔ ∃ O : L → L, IsConsistentApproximator A O := by
  refine ⟨fun hA ↦ ⟨fun x ↦ (A (ConsistentPair.exact x)).fst, fun x ↦ ?_⟩,
    fun ⟨_, hO⟩ ↦ hO.isExactApproximator⟩
  exact ConsistentPair.ext rfl (hA x).symm

namespace ConsistentPair

/-- First-component evaluation $A_1(x, y)$ of an operator $A : L^c \to_o L^c$ on a consistent pair
$x \le y$. -/
@[expose]
def lowerEval [Preorder L] (A : ConsistentPair L →o ConsistentPair L) (x y : L) (h : x ≤ y) : L :=
  (A (mk' x y h)).fst

/-- Second-component evaluation $A_2(x, y)$ of an operator $A : L^c \to_o L^c$ on a consistent pair
$x \le y$. -/
@[expose]
def upperEval [Preorder L] (A : ConsistentPair L →o ConsistentPair L) (x y : L) (h : x ≤ y) : L :=
  (A (mk' x y h)).snd

/-- Definitional formula for `PaperLib.Order.ConsistentPair.lowerEval`. -/
lemma lowerEval_def [Preorder L] (A : ConsistentPair L →o ConsistentPair L) (x y : L)
    (h : x ≤ y) :
    lowerEval A x y h = (A (mk' x y h)).fst := rfl

/-- Definitional formula for `PaperLib.Order.ConsistentPair.upperEval`. -/
lemma upperEval_def [Preorder L] (A : ConsistentPair L →o ConsistentPair L) (x y : L)
    (h : x ≤ y) :
    upperEval A x y h = (A (mk' x y h)).snd := rfl

/-- Consistency inequality $A_1(x, y) \le A_2(x, y)$ for every consistent pair $x \le y$. -/
lemma lowerEval_le_upperEval [Preorder L] (A : ConsistentPair L →o ConsistentPair L)
    {x y : L} (h : x ≤ y) : lowerEval A x y h ≤ upperEval A x y h :=
  (A (mk' x y h)).le_coord

/-- $A_1(x, y)$ is monotone in $x$ and antitone in $y$. -/
lemma lowerEval_mono_anti [Preorder L] (A : ConsistentPair L →o ConsistentPair L)
    {x₁ x₂ y₁ y₂ : L} (hx : x₁ ≤ x₂) (hy : y₂ ≤ y₁) (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂) :
    lowerEval A x₁ y₁ h₁ ≤ lowerEval A x₂ y₂ h₂ :=
  (A.mono (show mk' x₁ y₁ h₁ ≤ mk' x₂ y₂ h₂ from ⟨hx, hy⟩)).1

/-- $A_2(x, y)$ is antitone in $x$ and monotone in $y$. -/
lemma upperEval_anti_mono [Preorder L] (A : ConsistentPair L →o ConsistentPair L)
    {x₁ x₂ y₁ y₂ : L} (hx : x₁ ≤ x₂) (hy : y₂ ≤ y₁) (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂) :
    upperEval A x₂ y₂ h₂ ≤ upperEval A x₁ y₁ h₁ :=
  (A.mono (show mk' x₁ y₁ h₁ ≤ mk' x₂ y₂ h₂ from ⟨hx, hy⟩)).2

/-- On an exact pair $\langle x, x \rangle$, `lowerEval A x x le_rfl` agrees with `O x` when
`A` consistently approximates `O`. -/
lemma lowerEval_exact [Preorder L] {A : ConsistentPair L →o ConsistentPair L} {O : L → L}
    (hA : IsConsistentApproximator A O) (x : L) :
    lowerEval A x x le_rfl = O x :=
  hA.fst_exact x

/-- On an exact pair $\langle x, x \rangle$, `upperEval A x x le_rfl` agrees with `O x` when
`A` consistently approximates `O`. -/
lemma upperEval_exact [Preorder L] {A : ConsistentPair L →o ConsistentPair L} {O : L → L}
    (hA : IsConsistentApproximator A O) (x : L) :
    upperEval A x x le_rfl = O x :=
  hA.snd_exact x

end ConsistentPair

end Approximators

section NonVacuityWitnesses

/-- Positive witness: Boolean negation `Bool.not` (a non-monotone operator on `Bool`) admits a
consistent approximator $\langle x, y \rangle \mapsto \langle \neg y, \neg x \rangle$. -/
theorem exists_isConsistentApproximator_not_monotone :
    ∃ (O : Bool → Bool) (A : ConsistentPair Bool →o ConsistentPair Bool),
      ¬ Monotone O ∧ IsConsistentApproximator A O := by
  let A : ConsistentPair Bool →o ConsistentPair Bool :=
    { toFun p := ConsistentPair.mk' (!p.snd) (!p.fst) (by
        have h := p.le_coord
        cases hx : p.fst <;> cases hy : p.snd <;> simp_all)
      monotone' p q hpq := ⟨by
        have h := hpq.2
        cases hpq2 : p.snd <;> cases hq2 : q.snd <;> simp_all, by
        have h := hpq.1
        cases hpq1 : p.fst <;> cases hq1 : q.fst <;> simp_all⟩ }
  refine ⟨Bool.not, A, fun hm ↦ ?_, fun x ↦ ?_⟩
  · have h := hm (show false ≤ true by decide)
    revert h; decide
  · cases x <;> rfl

/-- Negative non-tautology witness: the constant bottom–top operator
$\langle x, y \rangle \mapsto \langle \bot, \top \rangle$ on `ConsistentPair Bool` is precision
monotone yet is not an exact approximator. -/
theorem exists_not_isExactApproximator :
    ∃ A : ConsistentPair Bool →o ConsistentPair Bool, ¬ IsExactApproximator A := by
  refine ⟨OrderHom.const (ConsistentPair Bool) ⊥, fun h ↦ ?_⟩
  have h0 := h false
  rw [ConsistentPair.isExact_iff] at h0
  revert h0
  decide

end NonVacuityWitnesses

end ConsistentPairSpace

end PaperLib.Order
