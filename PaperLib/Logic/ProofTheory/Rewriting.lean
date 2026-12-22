module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.PiLex

/-!
# Abstract Reduction Systems, Confluence, and Lexicographic Accessibility

This module develops reusable rewriting-theoretic and order-theoretic foundations on canonical
`Mathlib` relation and tuple carriers inside `namespace Relation`:

1. **Abstract reduction systems (`IsReducible`, `IsNormalForm`, `Joinable`, `HasNormalForm`,
   `IsLocallyConfluent`, `IsSemiConfluent`, `IsConfluent`, `IsChurchRosser`, `IsTerminating`)**:
   one-step reducibility, normal forms, multi-step joinability bridged directly to `Relation.Join`
   and `Relation.ReflTransGen`, local/semi/global confluence, the Church–Rosser conversion
   property, and strong normalization (well-foundedness of converse single-step reduction).
2. **The Strip Lemma, Church–Rosser equivalence, and normal-form uniqueness**:
   equivalence of the Church–Rosser property, confluence, and semi-confluence
   (`isChurchRosser_tfae`), equivalence of `Joinable r` and `EqvGen r` under confluence, and
   uniqueness of normal forms up to conversion.
3. **Strong normalization and Newman's Lemma**:
   existence and canonical choice of normal forms for terminating relations
   (`exists_hasNormalForm_of_isTerminating`, `IsTerminating.normalForm`), Newman's Lemma deducing
   global confluence from termination and local confluence
   (`isConfluent_of_isTerminating_of_isLocallyConfluent`), canonical normal-form characterization
   of conversion (`IsTerminating.eqvGen_iff_normalForm_eq`), and Hindley's four-element sharpness
   witness showing termination cannot be omitted.
4. **Well-founded parts and lexicographic tuple extensions (`wellFoundedPart`, `TupleLex`,
   `TupleLexOnWF`)**:
   accessible parts `{x | Acc r x}` of arbitrary binary relations, finite-tuple lexicographic
   extensions bridged directly to `Pi.Lex` (`tupleLex_eq_piLex`), decomposition along `Fin.snoc`
   and `Fin.cons`, strict-order inheritance, well-foundedness and transfinite induction over
   `wellFoundedPart r` (`wellFounded_tupleLexOnWF`, `tupleLex_induction_on_wellFoundedPart`),
   and preservation of `WellFounded` and `IsTerminating`.

## Main declarations

* `Relation.IsReducible`, `Relation.IsNormalForm`, `Relation.Joinable`, `Relation.HasNormalForm`:
  one-step reducibility, normal forms, multi-step joinability (`Join (ReflTransGen r)`), and normal
  forms of elements.
* `Relation.IsLocallyConfluent`, `Relation.IsSemiConfluent`, `Relation.IsConfluent`,
  `Relation.IsChurchRosser`, `Relation.IsTerminating`: confluence hierarchy and termination.
* `Relation.strip_lemma`, `Relation.isConfluent_iff_isSemiConfluent`,
  `Relation.isChurchRosser_iff_isConfluent`, `Relation.isChurchRosser_tfae`,
  `Relation.normalForm_unique_of_isConfluent`,
  `Relation.eq_of_eqvGen_of_isNormalForm_of_isConfluent`: Strip Lemma, Church–Rosser equivalence,
  and uniqueness of normal forms.
* `Relation.exists_hasNormalForm_of_isTerminating`, `Relation.IsTerminating.normalForm`,
  `Relation.isConfluent_of_isTerminating_of_isLocallyConfluent`,
  `Relation.isChurchRosser_of_isTerminating_of_isLocallyConfluent`,
  `Relation.normalForm_unique_of_isTerminating_of_isLocallyConfluent`: normal-form existence and
  Newman's Lemma.
* `Relation.wellFoundedPart`, `Relation.TupleLex`, `Relation.tupleLex_eq_piLex`,
  `Relation.TupleLexOnWF`: accessible part of a binary relation, finite-tuple lexicographic order
  bridged to `Pi.Lex`, and restriction to `wellFoundedPart`.
* `Relation.wellFounded_tupleLexOnWF`, `Relation.tupleLex_induction_on_wellFoundedPart`,
  `Relation.acc_tupleLex_of_wellFounded`, `Relation.mem_wellFoundedPart_tupleLex_of_le_one`,
  `Relation.wellFounded_tupleLex`, `Relation.IsTerminating.tupleLex`: lexicographic accessibility,
  transfinite induction, and termination preservation.

## References

* M. H. A. Newman (1942), On Theories with a Combinatorial Definition of 'Equivalence', Annals
  of Mathematics 43(2):223-243 (Newman's Lemma)
* F. Baader & T. Nipkow (1998), Term Rewriting and All That, Cambridge University Press
  (standard ARS hierarchy, Strip Lemma, Church-Rosser equivalence)
* Terese (2003), Term Rewriting Systems, Cambridge Tracts in Theoretical Computer Science 55,
  Cambridge University Press (ARS foundations and Hindley's counterexample)
* Related mechanization: Isabelle/HOL AFP: C. Sternagel & R. Thiemann, Abstract Rewriting
  (Abstract_Rewriting)
* Marius Buliga, *Chemical concrete machine*, arXiv:1309.6914 (2013) (source licensed under CC
  BY 3.0).
-/

@[expose] public section

namespace Relation

universe u

section AbstractReductionSystems

variable {α : Type u}

/-- An element `a : α` is reducible with respect to `r` if some `b : α` satisfies `r a b`. -/
def IsReducible (r : α → α → Prop) (a : α) : Prop := ∃ b, r a b

/-- Definitional expansion of `Relation.IsReducible`. -/
theorem isReducible_def (r : α → α → Prop) (a : α) : IsReducible r a = ∃ b, r a b := rfl

/-- Characterization of `Relation.IsReducible` as existence of a one-step reduct. -/
@[simp, grind =]
theorem isReducible_iff {r : α → α → Prop} {a : α} : IsReducible r a ↔ ∃ b, r a b := Iff.rfl

/-- An element `a : α` is in normal form with respect to `r` if no `b : α` satisfies `r a b`. -/
def IsNormalForm (r : α → α → Prop) (a : α) : Prop := ∀ b, ¬ r a b

/-- Definitional expansion of `Relation.IsNormalForm`. -/
theorem isNormalForm_def (r : α → α → Prop) (a : α) : IsNormalForm r a = ∀ b, ¬ r a b := rfl

/-- Characterization of `Relation.IsNormalForm` as absence of one-step reducts. -/
@[simp, grind =]
theorem isNormalForm_iff {r : α → α → Prop} {a : α} : IsNormalForm r a ↔ ∀ b, ¬ r a b := Iff.rfl

/-- An element is in normal form if and only if it is not reducible. -/
theorem isNormalForm_iff_not_isReducible (r : α → α → Prop) (a : α) :
    IsNormalForm r a ↔ ¬ IsReducible r a := by
  simp only [isNormalForm_iff, isReducible_iff, not_exists]

/-- Two elements `a, b : α` are joinable (`a ↓_r b`) with respect to `r` if they admit a common
multi-step reduct under `Relation.ReflTransGen r`, defined directly via `Relation.Join`. -/
def Joinable (r : α → α → Prop) : α → α → Prop := Join (ReflTransGen r)

/-- Definitional identification of `Relation.Joinable r` with `Relation.Join (ReflTransGen r)`. -/
theorem joinable_def (r : α → α → Prop) : Joinable r = Join (ReflTransGen r) := rfl

/-- Characterization of `Relation.Joinable r a b` as existence of a common multi-step reduct. -/
@[simp, grind =]
theorem joinable_iff {r : α → α → Prop} {a b : α} :
    Joinable r a b ↔ ∃ d, ReflTransGen r a d ∧ ReflTransGen r b d := Iff.rfl

/-- Joinability is reflexive. -/
theorem Joinable.refl (r : α → α → Prop) (a : α) : Joinable r a a := Join.refl.refl a

/-- `Std.Refl` instance for `Relation.Joinable r`. -/
instance instReflJoinable (r : α → α → Prop) : Std.Refl (Joinable r) :=
  inferInstanceAs (Std.Refl (Join (ReflTransGen r)))

/-- Joinability is symmetric. -/
theorem Joinable.symm {r : α → α → Prop} {a b : α} (h : Joinable r a b) : Joinable r b a :=
  Join.symm.symm a b h

/-- `Std.Symm` instance for `Relation.Joinable r`. -/
instance instSymmJoinable (r : α → α → Prop) : Std.Symm (Joinable r) :=
  inferInstanceAs (Std.Symm (Join (ReflTransGen r)))

/-- Multi-step reduction `ReflTransGen r a b` implies `Joinable r a b`. -/
theorem Joinable.of_reflTransGen_left {r : α → α → Prop} {a b : α}
    (h : ReflTransGen r a b) : Joinable r a b := le_join_of_refl a b h

/-- Joinable elements lie in the same conversion class under `Relation.EqvGen r`. -/
theorem Joinable.eqvGen {r : α → α → Prop} {a b : α} (h : Joinable r a b) : EqvGen r a b :=
  join_le_of_equivalence_of_le (EqvGen.equivalence r) (reflTransGen_le_eqvGen r) a b h

/-- An element `b : α` is a normal form of `a : α` under `r` if `ReflTransGen r a b` and
`IsNormalForm r b`. -/
def HasNormalForm (r : α → α → Prop) (a b : α) : Prop := ReflTransGen r a b ∧ IsNormalForm r b

/-- Definitional expansion of `Relation.HasNormalForm`. -/
theorem hasNormalForm_def (r : α → α → Prop) (a b : α) :
    HasNormalForm r a b = (ReflTransGen r a b ∧ IsNormalForm r b) := rfl

/-- Characterization of `Relation.HasNormalForm r a b`. -/
@[simp, grind =]
theorem hasNormalForm_iff {r : α → α → Prop} {a b : α} :
    HasNormalForm r a b ↔ ReflTransGen r a b ∧ IsNormalForm r b := Iff.rfl

/-- A reduction relation `r` is locally confluent (weakly Church–Rosser) if any two one-step
reducts `b, c` of a common element `a` are joinable. -/
def IsLocallyConfluent (r : α → α → Prop) : Prop := ∀ a b c, r a b → r a c → Joinable r b c

/-- Definitional expansion of `Relation.IsLocallyConfluent`. -/
theorem isLocallyConfluent_def (r : α → α → Prop) :
    IsLocallyConfluent r = ∀ a b c, r a b → r a c → Joinable r b c := rfl

/-- Characterization of `Relation.IsLocallyConfluent r`. -/
@[simp, grind =]
theorem isLocallyConfluent_iff {r : α → α → Prop} :
    IsLocallyConfluent r ↔ ∀ a b c, r a b → r a c → Joinable r b c := Iff.rfl

/-- A reduction relation `r` is semi-confluent if any one-step reduct `b` and multi-step reduct `c`
of a common element `a` are joinable. -/
def IsSemiConfluent (r : α → α → Prop) : Prop :=
  ∀ a b c, r a b → ReflTransGen r a c → Joinable r b c

/-- Definitional expansion of `Relation.IsSemiConfluent`. -/
theorem isSemiConfluent_def (r : α → α → Prop) :
    IsSemiConfluent r = ∀ a b c, r a b → ReflTransGen r a c → Joinable r b c := rfl

/-- Characterization of `Relation.IsSemiConfluent r`. -/
@[simp, grind =]
theorem isSemiConfluent_iff {r : α → α → Prop} :
    IsSemiConfluent r ↔ ∀ a b c, r a b → ReflTransGen r a c → Joinable r b c := Iff.rfl

/-- A reduction relation `r` is confluent if any two multi-step reducts `b, c` of a common element
`a` are joinable. -/
def IsConfluent (r : α → α → Prop) : Prop :=
  ∀ a b c, ReflTransGen r a b → ReflTransGen r a c → Joinable r b c

/-- Definitional expansion of `Relation.IsConfluent`. -/
theorem isConfluent_def (r : α → α → Prop) :
    IsConfluent r = ∀ a b c, ReflTransGen r a b → ReflTransGen r a c → Joinable r b c := rfl

/-- Characterization of `Relation.IsConfluent r`. -/
@[simp, grind =]
theorem isConfluent_iff {r : α → α → Prop} :
    IsConfluent r ↔ ∀ a b c, ReflTransGen r a b → ReflTransGen r a c → Joinable r b c := Iff.rfl

/-- A reduction relation `r` has the Church–Rosser property if any two convertible elements
(`EqvGen r a b`) are joinable. -/
def IsChurchRosser (r : α → α → Prop) : Prop := ∀ a b, EqvGen r a b → Joinable r a b

/-- Definitional expansion of `Relation.IsChurchRosser`. -/
theorem isChurchRosser_def (r : α → α → Prop) :
    IsChurchRosser r = ∀ a b, EqvGen r a b → Joinable r a b := rfl

/-- Characterization of `Relation.IsChurchRosser r`. -/
@[simp, grind =]
theorem isChurchRosser_iff {r : α → α → Prop} :
    IsChurchRosser r ↔ ∀ a b, EqvGen r a b → Joinable r a b := Iff.rfl

/-- A reduction relation `r` is terminating (strongly normalizing) if its converse relation
`flip r` (`fun b a ↦ r a b`) is well-founded, ruling out infinite forward reduction sequences. -/
def IsTerminating (r : α → α → Prop) : Prop := WellFounded (flip r)

/-- Definitional expansion of `Relation.IsTerminating`. -/
theorem isTerminating_def (r : α → α → Prop) :
    IsTerminating r = WellFounded (fun b a ↦ r a b) := rfl

/-- Characterization of `Relation.IsTerminating r` as well-foundedness of the converse of `r`. -/
@[simp, grind =]
theorem isTerminating_iff {r : α → α → Prop} :
    IsTerminating r ↔ WellFounded (fun b a ↦ r a b) := Iff.rfl

end AbstractReductionSystems

section StripLemmaAndChurchRosser

variable {α : Type u}

/-- Every confluent relation is semi-confluent. -/
theorem IsConfluent.isSemiConfluent {r : α → α → Prop} (h : IsConfluent r) : IsSemiConfluent r :=
  fun a b c hab hac ↦ h a b c (.single hab) hac

/-- Every semi-confluent relation is locally confluent. -/
theorem IsSemiConfluent.isLocallyConfluent {r : α → α → Prop} (h : IsSemiConfluent r) :
    IsLocallyConfluent r := fun a b c hab hac ↦ h a b c hab (.single hac)

/-- Every confluent relation is locally confluent. -/
theorem IsConfluent.isLocallyConfluent {r : α → α → Prop} (h : IsConfluent r) :
    IsLocallyConfluent r := h.isSemiConfluent.isLocallyConfluent

/-- **Strip Lemma**: every semi-confluent reduction relation is confluent. -/
theorem strip_lemma {r : α → α → Prop} (hsemi : IsSemiConfluent r) : IsConfluent r := by
  intro a b c hab; induction hab generalizing c with
  | refl => exact fun hac ↦ .of_reflTransGen_left hac
  | tail _ hbb' ih =>
    intro hac; rcases ih c hac with ⟨d, hbd, hcd⟩
    rcases hsemi _ _ _ hbb' hbd with ⟨e, hb'e, hde⟩
    exact ⟨e, hb'e, hcd.trans hde⟩

/-- Confluence is equivalent to semi-confluence. -/
theorem isConfluent_iff_isSemiConfluent {r : α → α → Prop} : IsConfluent r ↔ IsSemiConfluent r :=
  ⟨IsConfluent.isSemiConfluent, strip_lemma⟩

/-- Every Church–Rosser relation is confluent. -/
theorem IsChurchRosser.isConfluent {r : α → α → Prop} (hcr : IsChurchRosser r) : IsConfluent r :=
  fun a b c hab hac ↦
    hcr b c (.trans b a c (.symm a b (reflTransGen_le_eqvGen r a b hab))
      (reflTransGen_le_eqvGen r a c hac))

/-- When `r` is confluent, `Joinable r` is an equivalence relation on `α`. -/
theorem IsConfluent.equivalence_joinable {r : α → α → Prop} (hconf : IsConfluent r) :
    Equivalence (Joinable r) := equivalence_join hconf

/-- Every confluent relation satisfies the Church–Rosser property. -/
theorem IsConfluent.isChurchRosser {r : α → α → Prop} (hconf : IsConfluent r) :
    IsChurchRosser r :=
  have : IsEquiv α (Joinable r) := hconf.equivalence_joinable.isEquiv
  eqvGen_le (le_trans ReflTransGen.le_reflTransGen le_join_of_refl)

/-- When `r` is confluent, `Joinable r` coincides with conversion `EqvGen r`. -/
theorem IsConfluent.joinable_iff_eqvGen {r : α → α → Prop} (hconf : IsConfluent r) {a b : α} :
    Joinable r a b ↔ EqvGen r a b := ⟨Joinable.eqvGen, hconf.isChurchRosser a b⟩

/-- Equivalence of the Church–Rosser property and confluence. -/
theorem isChurchRosser_iff_isConfluent {r : α → α → Prop} : IsChurchRosser r ↔ IsConfluent r :=
  ⟨IsChurchRosser.isConfluent, IsConfluent.isChurchRosser⟩

/-- For any binary relation `r`, the Church–Rosser property, confluence, and semi-confluence are
equivalent (`List.TFAE`). -/
theorem isChurchRosser_tfae (r : α → α → Prop) :
    List.TFAE [IsChurchRosser r, IsConfluent r, IsSemiConfluent r] := by
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    iff_self]
  exact ⟨⟨trivial, isChurchRosser_iff_isConfluent,
      isChurchRosser_iff_isConfluent.trans isConfluent_iff_isSemiConfluent⟩,
    ⟨isChurchRosser_iff_isConfluent.symm, trivial, isConfluent_iff_isSemiConfluent⟩,
    ⟨(isChurchRosser_iff_isConfluent.trans isConfluent_iff_isSemiConfluent).symm,
      isConfluent_iff_isSemiConfluent.symm, trivial⟩⟩

/-- A normal form admits no nontrivial multi-step reductions: if `IsNormalForm r a` and
`ReflTransGen r a b`, then `a = b`. -/
theorem eq_of_isNormalForm_of_reflTransGen {r : α → α → Prop} {a b : α}
    (hna : IsNormalForm r a) (hab : ReflTransGen r a b) : a = b :=
  ((reflTransGen_iff_eq hna).mp hab).symm

/-- Any two joinable normal forms are equal. -/
theorem eq_of_joinable_of_isNormalForm {r : α → α → Prop} {a b : α}
    (hj : Joinable r a b) (hna : IsNormalForm r a) (hnb : IsNormalForm r b) : a = b := by
  rcases hj with ⟨d, had, hbd⟩
  rw [eq_of_isNormalForm_of_reflTransGen hna had, eq_of_isNormalForm_of_reflTransGen hnb hbd]

/-- In a confluent abstract reduction system, every element has at most one normal form. -/
theorem normalForm_unique_of_isConfluent {r : α → α → Prop} (hconf : IsConfluent r)
    {a b c : α} (hb : HasNormalForm r a b) (hc : HasNormalForm r a c) : b = c :=
  eq_of_joinable_of_isNormalForm (hconf a b c hb.1 hc.1) hb.2 hc.2

/-- In a confluent abstract reduction system, any two convertible normal forms are equal. -/
theorem eq_of_eqvGen_of_isNormalForm_of_isConfluent {r : α → α → Prop} (hconf : IsConfluent r)
    {a b : α} (hab : EqvGen r a b) (hna : IsNormalForm r a) (hnb : IsNormalForm r b) : a = b :=
  eq_of_joinable_of_isNormalForm (hconf.isChurchRosser a b hab) hna hnb

end StripLemmaAndChurchRosser

section NewmanLemma

variable {α : Type u}

/-- Every element in a terminating abstract reduction system reduces to a normal form. -/
theorem exists_hasNormalForm_of_isTerminating {r : α → α → Prop}
    (hterm : IsTerminating r) (a : α) : ∃ b, HasNormalForm r a b := by
  classical
  refine @WellFounded.induction _ _ hterm (fun x ↦ ∃ b, HasNormalForm r x b) a fun x ih ↦ ?_
  by_cases hred : IsReducible r x
  · rcases hred with ⟨y, hxy⟩; rcases ih y hxy with ⟨b, hyb, hnb⟩
    exact ⟨b, .head hxy hyb, hnb⟩
  · exact ⟨x, .refl, (isNormalForm_iff_not_isReducible r x).mpr hred⟩

/-- Chosen normal form of `a` with respect to a terminating relation `r`. -/
noncomputable def IsTerminating.normalForm {r : α → α → Prop} (hterm : IsTerminating r)
    (a : α) : α := (exists_hasNormalForm_of_isTerminating hterm a).choose

/-- Definitional expansion of `Relation.IsTerminating.normalForm`. -/
theorem IsTerminating.normalForm_def {r : α → α → Prop} (hterm : IsTerminating r) (a : α) :
    hterm.normalForm a = (exists_hasNormalForm_of_isTerminating hterm a).choose := rfl

/-- `hterm.normalForm a` is a normal form of `a`. -/
theorem IsTerminating.hasNormalForm_normalForm {r : α → α → Prop} (hterm : IsTerminating r)
    (a : α) : HasNormalForm r a (hterm.normalForm a) :=
  (exists_hasNormalForm_of_isTerminating hterm a).choose_spec

/-- Under termination and confluence, two elements are convertible (`EqvGen r a b`) if and only if
their chosen normal forms coincide. -/
theorem IsTerminating.eqvGen_iff_normalForm_eq {r : α → α → Prop} (hterm : IsTerminating r)
    (hconf : IsConfluent r) {a b : α} :
    EqvGen r a b ↔ hterm.normalForm a = hterm.normalForm b := by
  have ha := reflTransGen_le_eqvGen r a _ (hterm.hasNormalForm_normalForm a).1
  have hb := reflTransGen_le_eqvGen r b _ (hterm.hasNormalForm_normalForm b).1
  refine ⟨fun hab ↦ eq_of_eqvGen_of_isNormalForm_of_isConfluent hconf
    (.trans _ a _ (.symm _ _ ha) (.trans _ b _ hab hb))
    (hterm.hasNormalForm_normalForm a).2 (hterm.hasNormalForm_normalForm b).2,
    fun heq ↦ .trans a (hterm.normalForm a) b ha (heq ▸ .symm b (hterm.normalForm b) hb)⟩

/-- Inductive diagram-chase step for Newman's Lemma: if `r` is locally confluent and every
one-step reduct `a₁` of `a` has confluent reductions starting at `a₁`, then any two multi-step
reducts `b, c` of `a` are joinable. -/
theorem joinable_of_step_of_reflTransGen_of_forall_reduct_confluent {r : α → α → Prop} {a : α}
    (hloc : IsLocallyConfluent r)
    (ih : ∀ a₁, r a a₁ → ∀ x y, ReflTransGen r a₁ x → ReflTransGen r a₁ y → Joinable r x y)
    {b c : α} (hab : ReflTransGen r a b) (hac : ReflTransGen r a c) : Joinable r b c := by
  rcases hab.cases_head with rfl | ⟨b₁, hab₁, hb₁b⟩
  · exact Joinable.of_reflTransGen_left hac
  · rcases hac.cases_head with rfl | ⟨c₁, hac₁, hc₁c⟩
    · exact (Joinable.of_reflTransGen_left hab).symm
    · rcases hloc a b₁ c₁ hab₁ hac₁ with ⟨d, hb₁d, hc₁d⟩
      rcases ih b₁ hab₁ b d hb₁b hb₁d with ⟨e₁, hbe₁, hde₁⟩
      rcases ih c₁ hac₁ e₁ c (hc₁d.trans hde₁) hc₁c with ⟨e, he₁e, hce⟩
      exact ⟨e, hbe₁.trans he₁e, hce⟩

/-- **Newman's Lemma**: every terminating locally confluent abstract reduction system is
confluent. -/
theorem isConfluent_of_isTerminating_of_isLocallyConfluent {r : α → α → Prop}
    (hterm : IsTerminating r) (hloc : IsLocallyConfluent r) : IsConfluent r :=
  fun a ↦ @WellFounded.induction _ _ hterm
    (fun x ↦ ∀ b c, ReflTransGen r x b → ReflTransGen r x c → Joinable r b c)
    a fun _ ih _ _ hxb hxc ↦
      joinable_of_step_of_reflTransGen_of_forall_reduct_confluent hloc ih hxb hxc

/-- Every terminating locally confluent abstract reduction system satisfies the Church–Rosser
property. -/
theorem isChurchRosser_of_isTerminating_of_isLocallyConfluent {r : α → α → Prop}
    (hterm : IsTerminating r) (hloc : IsLocallyConfluent r) : IsChurchRosser r :=
  (isConfluent_of_isTerminating_of_isLocallyConfluent hterm hloc).isChurchRosser

/-- In a terminating locally confluent abstract reduction system, normal forms are unique. -/
theorem normalForm_unique_of_isTerminating_of_isLocallyConfluent {r : α → α → Prop}
    (hterm : IsTerminating r) (hloc : IsLocallyConfluent r)
    {a b c : α} (hb : HasNormalForm r a b) (hc : HasNormalForm r a c) : b = c :=
  normalForm_unique_of_isConfluent
    (isConfluent_of_isTerminating_of_isLocallyConfluent hterm hloc) hb hc

end NewmanLemma

section WellFoundedPartAndTupleLex

variable {α : Type u}

/-- The well-founded (accessible) part $W(r) = \{x : \alpha \mid \mathrm{Acc}\;r\;x\}$ of a type
$\alpha$ with respect to a binary relation $r : \alpha \to \alpha \to \mathrm{Prop}$. -/
def wellFoundedPart (r : α → α → Prop) : Set α := {x : α | Acc r x}

/-- Definitional expansion of `Relation.wellFoundedPart`. -/
theorem wellFoundedPart_def (r : α → α → Prop) : wellFoundedPart r = {x : α | Acc r x} := rfl

/-- Membership in `Relation.wellFoundedPart r` is equivalent to `Acc r`. -/
@[simp, grind =]
theorem mem_wellFoundedPart_iff {r : α → α → Prop} {x : α} :
    x ∈ wellFoundedPart r ↔ Acc r x := Iff.rfl

/-- Fixed-point characterization of `wellFoundedPart`: `x ∈ wellFoundedPart r` if and only if
every `r`-predecessor of `x` belongs to `wellFoundedPart r`. -/
theorem mem_wellFoundedPart_iff_forall {r : α → α → Prop} {x : α} :
    x ∈ wellFoundedPart r ↔ ∀ y, r y x → y ∈ wellFoundedPart r :=
  ⟨fun hx _ hy ↦ hx.inv hy, Acc.intro x⟩

/-- Downward closure of `wellFoundedPart` along `r`. -/
theorem mem_wellFoundedPart_of_rel {r : α → α → Prop} {x y : α}
    (hx : x ∈ wellFoundedPart r) (hyx : r y x) : y ∈ wellFoundedPart r := hx.inv hyx

/-- The well-founded part equals `Set.univ` if and only if `r` is well-founded on `α`. -/
theorem wellFoundedPart_eq_univ_iff {r : α → α → Prop} :
    wellFoundedPart r = Set.univ ↔ WellFounded r := by
  simp only [Set.eq_univ_iff_forall, mem_wellFoundedPart_iff]
  exact ⟨WellFounded.intro, fun h ↦ h.apply⟩

/-- Antitonicity of `wellFoundedPart` with respect to relation inclusion. -/
theorem wellFoundedPart_anti {r r' : α → α → Prop} (h : ∀ x y, r x y → r' x y) :
    wellFoundedPart r' ⊆ wellFoundedPart r :=
  fun _ hx ↦ Subrelation.accessible (fun hxy ↦ h _ _ hxy) hx

/-- Lexicographic extension $b <_{\mathrm{lx}} a$ of a binary relation $r : \alpha \to \alpha \to
\mathrm{Prop}$ to finite tuples $b, a : \mathrm{Fin}\;n \to \alpha$, defined directly via
`Pi.Lex (· < ·)`: there exists an index $i$ such that $b\;j = a\;j$ for all $j < i$ and
$r\;(b\;i)\;(a\;i)$. -/
def TupleLex (r : α → α → Prop) {n : ℕ} : (Fin n → α) → (Fin n → α) → Prop :=
  Pi.Lex (· < ·) (@fun _ : Fin n ↦ r)

/-- Definitional expansion of `Relation.TupleLex`. -/
theorem tupleLex_def (r : α → α → Prop) {n : ℕ} (b a : Fin n → α) :
    TupleLex r b a = (∃ i : Fin n, (∀ j : Fin n, j < i → b j = a j) ∧ r (b i) (a i)) := rfl

/-- Coordinatewise existential characterization of `Relation.TupleLex`. -/
@[grind =]
theorem tupleLex_iff {r : α → α → Prop} {n : ℕ} {b a : Fin n → α} :
    TupleLex r b a ↔ ∃ i : Fin n, (∀ j : Fin n, j < i → b j = a j) ∧ r (b i) (a i) := Iff.rfl

/-- Canonical bridge identifying `Relation.TupleLex r` on `Fin n → α` with Mathlib's
`Pi.Lex (· < ·) (@fun _ : Fin n ↦ r)`. -/
theorem tupleLex_eq_piLex (r : α → α → Prop) {n : ℕ} :
    TupleLex r (n := n) = Pi.Lex (· < ·) (@fun _ : Fin n ↦ r) := rfl

/-- Decidability of `TupleLex r` when `α` has decidable equality and `r` is decidable. -/
instance instDecidableRelTupleLex {r : α → α → Prop} [DecidableEq α] [DecidableRel r] {n : ℕ} :
    DecidableRel (TupleLex r (n := n)) :=
  fun b a ↦ decidable_of_iff
    (∃ i : Fin n, (∀ j : Fin n, j < i → b j = a j) ∧ r (b i) (a i)) tupleLex_iff.symm

/-- On empty tuples `Fin 0 → α`, the lexicographic relation `TupleLex r` is empty. -/
@[simp, grind =]
theorem tupleLex_zero {r : α → α → Prop} (b a : Fin 0 → α) : TupleLex r b a ↔ False := by
  simp only [tupleLex_iff, IsEmpty.exists_iff]

/-- Rear-append (`Fin.snoc`) characterization of `TupleLex`: `Fin.snoc b s` precedes `Fin.snoc a t`
if and only if `TupleLex r b a` or (`b = a` and `r s t`). -/
@[simp, grind =]
theorem tupleLex_snoc_iff {r : α → α → Prop} {n : ℕ} (b a : Fin n → α) (s t : α) :
    TupleLex r (Fin.snoc b s) (Fin.snoc a t) ↔ TupleLex r b a ∨ (b = a ∧ r s t) := by
  simp only [tupleLex_iff, Fin.exists_iff_castSucc, Fin.forall_iff_castSucc, Fin.snoc_last,
    Fin.snoc_castSucc, lt_irrefl, false_imp_iff, true_and, Fin.castSucc_lt_last, true_imp_iff,
    Fin.castSucc_lt_castSucc_iff, not_lt_of_gt (Fin.castSucc_lt_last _), funext_iff, or_comm]

/-- Front-cons (`Fin.cons`) characterization of `TupleLex`: `Fin.cons s b` precedes `Fin.cons t a`
if and only if `r s t` or (`s = t` and `TupleLex r b a`). -/
@[simp, grind =]
theorem tupleLex_cons_iff {r : α → α → Prop} {n : ℕ} (s t : α) (b a : Fin n → α) :
    TupleLex r (Fin.cons s b) (Fin.cons t a) ↔ r s t ∨ (s = t ∧ TupleLex r b a) := by
  simp only [tupleLex_iff, Fin.exists_fin_succ, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.not_lt_zero, false_imp_iff, implies_true, true_and, Fin.succ_pos, true_imp_iff,
    Fin.succ_lt_succ_iff, and_assoc, exists_and_left]

/-- Monotonicity of `TupleLex` with respect to relation inclusion. -/
theorem tupleLex_mono_rel {r r' : α → α → Prop} (h : ∀ x y, r x y → r' x y) {n : ℕ}
    {b a : Fin n → α} (hba : TupleLex r b a) : TupleLex r' b a :=
  let ⟨i, hpre, hlt⟩ := hba; ⟨i, hpre, h _ _ hlt⟩

/-- Single-coordinate step in `TupleLex`: if `r (b i) (a i)` and `b` agrees with `a` at every
other coordinate, then `TupleLex r b a`. -/
theorem tupleLex_single_coord {r : α → α → Prop} {n : ℕ} {b a : Fin n → α} (i : Fin n)
    (hbi : r (b i) (a i)) (heq : ∀ j : Fin n, j ≠ i → b j = a j) : TupleLex r b a :=
  ⟨i, fun j hji ↦ heq j (ne_of_lt hji), hbi⟩

/-- Irreflexivity of `TupleLex r` inherited from irreflexivity of `r`. -/
theorem tupleLex_irrefl {r : α → α → Prop} (hirr : ∀ x, ¬ r x x) {n : ℕ} (a : Fin n → α) :
    ¬ TupleLex r a a := fun ⟨i, _, hlt⟩ ↦ hirr (a i) hlt

/-- Transitivity of `TupleLex r` inherited from transitivity of `r`. -/
theorem tupleLex_trans {r : α → α → Prop} (htrans : ∀ ⦃x y z⦄, r x y → r y z → r x z) {n : ℕ}
    {c b a : Fin n → α} (hcb : TupleLex r c b) (hba : TupleLex r b a) : TupleLex r c a := by
  rcases hcb with ⟨i₁, hpre₁, hlt₁⟩; rcases hba with ⟨i₂, hpre₂, hlt₂⟩
  rcases lt_trichotomy i₁ i₂ with h12 | rfl | h21
  · exact ⟨i₁, fun j hj ↦ (hpre₁ j hj).trans (hpre₂ j (hj.trans h12)), hpre₂ i₁ h12 ▸ hlt₁⟩
  · exact ⟨i₁, fun j hj ↦ (hpre₁ j hj).trans (hpre₂ j hj), htrans hlt₁ hlt₂⟩
  · exact ⟨i₂, fun j hj ↦ (hpre₁ j (hj.trans h21)).trans (hpre₂ j hj), (hpre₁ i₂ h21).symm ▸ hlt₂⟩

/-- `Std.Irrefl` instance for `TupleLex r` when `r` is irreflexive. -/
instance instIrreflTupleLex {r : α → α → Prop} [Std.Irrefl r] {n : ℕ} :
    Std.Irrefl (TupleLex r (n := n)) := ⟨tupleLex_irrefl irrefl⟩

/-- `IsTrans` instance for `TupleLex r` when `r` is transitive. -/
instance instIsTransTupleLex {r : α → α → Prop} [IsTrans α r] {n : ℕ} :
    IsTrans (Fin n → α) (TupleLex r (n := n)) :=
  ⟨fun _ _ _ ↦ tupleLex_trans fun _ _ _ ↦ IsTrans.trans _ _ _⟩

/-- `IsStrictOrder` instance for `TupleLex r` when `r` is a strict order. -/
instance instIsStrictOrderTupleLex {r : α → α → Prop} [IsStrictOrder α r] {n : ℕ} :
    IsStrictOrder (Fin n → α) (TupleLex r (n := n)) where

end WellFoundedPartAndTupleLex

section TupleLexAccessibility

variable {α : Type u}

/-- Restriction of `TupleLex r` to predecessors whose components all belong to `wellFoundedPart r`:
$b <_{\mathrm{lx}}|_{W(r)} a \iff (\forall i,\, b\;i \in W(r)) \land b <_{\mathrm{lx}} a$. -/
def TupleLexOnWF (r : α → α → Prop) {n : ℕ} (b a : Fin n → α) : Prop :=
  (∀ i : Fin n, b i ∈ wellFoundedPart r) ∧ TupleLex r b a

/-- Definitional expansion of `Relation.TupleLexOnWF`. -/
theorem tupleLexOnWF_def (r : α → α → Prop) {n : ℕ} (b a : Fin n → α) :
    TupleLexOnWF r b a = ((∀ i : Fin n, b i ∈ wellFoundedPart r) ∧ TupleLex r b a) := rfl

/-- Characterization of `Relation.TupleLexOnWF` via `wellFoundedPart` and `TupleLex`. -/
@[simp, grind =]
theorem tupleLexOnWF_iff {r : α → α → Prop} {n : ℕ} {b a : Fin n → α} :
    TupleLexOnWF r b a ↔ (∀ i : Fin n, b i ∈ wellFoundedPart r) ∧ TupleLex r b a := Iff.rfl

private lemma acc_tupleLexOnWF_snoc {r : α → α → Prop} {n : ℕ}
    {a : Fin n → α} (hacc : Acc (TupleLexOnWF r) a) :
    (∀ i, a i ∈ wellFoundedPart r) →
      ∀ {t : α}, t ∈ wellFoundedPart r →
        Acc (TupleLexOnWF r (n := n + 1)) (Fin.snoc (α := fun _ ↦ α) a t) := by
  induction hacc with
  | intro a _ iha =>
    intro _ t ht; induction ht with
    | intro t _ iht =>
      refine Acc.intro (Fin.snoc (α := fun _ ↦ α) a t) fun c ⟨hcwf, hclt⟩ ↦ ?_
      rw [← Fin.snoc_init_self c] at hcwf hclt ⊢
      have hinit : ∀ i : Fin n, Fin.init c i ∈ wellFoundedPart r := fun i ↦ by
        simpa only [Fin.snoc_castSucc] using hcwf i.castSucc
      have hlast : c (Fin.last n) ∈ wellFoundedPart r := by
        simpa only [Fin.snoc_last] using hcwf (Fin.last n)
      rcases (tupleLex_snoc_iff _ _ _ _).mp hclt with hlt | ⟨heq, hst⟩
      · exact iha (Fin.init c) ⟨hinit, hlt⟩ hinit hlast
      · exact heq ▸ iht (c (Fin.last n)) hst

/-- For any binary relation `r` and any tuple length `n`, the restricted lexicographic relation
`TupleLexOnWF r` is well-founded on `Fin n → α`. -/
theorem wellFounded_tupleLexOnWF (r : α → α → Prop) (n : ℕ) :
    WellFounded (TupleLexOnWF r (n := n)) := by
  have hmain : ∀ m : ℕ, ∀ a : Fin m → α,
      (∀ i, a i ∈ wellFoundedPart r) → Acc (TupleLexOnWF r) a := by
    intro m; induction m with
    | zero => exact fun a _ ↦ Acc.intro a fun b ⟨_, hb⟩ ↦ False.elim ((tupleLex_zero b a).mp hb)
    | succ m ih =>
      intro a ha; rw [← Fin.snoc_init_self a]
      have hinit : ∀ i : Fin m, Fin.init a i ∈ wellFoundedPart r := fun i ↦ ha i.castSucc
      exact acc_tupleLexOnWF_snoc (ih (Fin.init a) hinit) hinit (ha (Fin.last m))
  exact WellFounded.intro fun a ↦ Acc.intro a fun b ⟨hbwf, _⟩ ↦ hmain n b hbwf

/-- Transfinite induction along `TupleLex r` restricted to tuples in `wellFoundedPart r`: any
property `P` progressive over tuples in `wellFoundedPart r` holds for all such tuples. -/
theorem tupleLex_induction_on_wellFoundedPart {r : α → α → Prop} {n : ℕ}
    {P : (Fin n → α) → Prop}
    (hprog : ∀ a : Fin n → α, (∀ i, a i ∈ wellFoundedPart r) →
      (∀ b : Fin n → α, (∀ i, b i ∈ wellFoundedPart r) → TupleLex r b a → P b) → P a)
    (a : Fin n → α) (ha : ∀ i, a i ∈ wellFoundedPart r) : P a :=
  (wellFounded_tupleLexOnWF r n).induction (C := fun d ↦ (∀ i, d i ∈ wellFoundedPart r) → P d)
    a (fun d ih hd ↦ hprog d hd fun b hb hlt ↦ ih b ⟨hb, hlt⟩ hb) ha

/-- Every tuple is accessible under `TupleLex r` when `r` is well-founded on `α`. -/
theorem acc_tupleLex_of_wellFounded {r : α → α → Prop} (hwf : WellFounded r) {n : ℕ}
    (a : Fin n → α) : Acc (TupleLex r) a :=
  Subrelation.accessible (q := TupleLex r) (r := TupleLexOnWF r)
    (fun {b _} hlt ↦ ⟨fun i ↦ hwf.apply (b i), hlt⟩) ((wellFounded_tupleLexOnWF r n).apply a)

/-- Any tuple of length `n ≤ 1` whose components belong to `wellFoundedPart r` belongs to
`wellFoundedPart (TupleLex r)` without assuming global well-foundedness of `r`. -/
theorem mem_wellFoundedPart_tupleLex_of_le_one {r : α → α → Prop} {n : ℕ} (hn : n ≤ 1)
    {a : Fin n → α} (ha : ∀ i, a i ∈ wellFoundedPart r) : a ∈ wellFoundedPart (TupleLex r) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact Acc.intro a fun b hb ↦ False.elim ((tupleLex_zero b a).mp hb)
  · exact Subrelation.accessible (fun {_ _} ⟨i, _, hlt⟩ ↦ Subsingleton.elim i 0 ▸ hlt)
      (InvImage.accessible (fun c : Fin 1 → α ↦ c 0) (ha 0))

/-- Well-foundedness of `TupleLex r` on `Fin n → α` whenever `r` is well-founded on `α`. -/
theorem wellFounded_tupleLex {r : α → α → Prop} (hwf : WellFounded r) (n : ℕ) :
    WellFounded (TupleLex r (n := n)) := WellFounded.intro (acc_tupleLex_of_wellFounded hwf)

/-- If `r` is terminating on `α`, then `TupleLex r` is terminating on `Fin n → α`. -/
theorem IsTerminating.tupleLex {r : α → α → Prop} (hterm : IsTerminating r) (n : ℕ) :
    IsTerminating (TupleLex r (n := n)) :=
  Subrelation.wf (fun {_ _} ⟨i, hpre, hlt⟩ ↦ ⟨i, fun j hj ↦ (hpre j hj).symm, hlt⟩)
    (wellFounded_tupleLex hterm n)

end TupleLexAccessibility

section Witnesses

private theorem isLocallyConfluent_true_to_false :
    IsLocallyConfluent (fun x y : Bool ↦ x = true ∧ y = false) :=
  fun _ _ _ ⟨_, hb⟩ ⟨_, hc⟩ ↦ ⟨false, hb ▸ .refl, hc ▸ .refl⟩

private theorem isTerminating_true_to_false :
    IsTerminating (fun x y : Bool ↦ x = true ∧ y = false) := by
  have hf : Acc (fun b a : Bool ↦ a = true ∧ b = false) false :=
    ⟨false, fun _ ⟨h, _⟩ ↦ Bool.noConfusion h⟩
  exact ⟨fun a ↦ Bool.casesOn a hf ⟨true, fun _ ⟨_, hy⟩ ↦ hy ▸ hf⟩⟩

/-- Positive non-vacuity witness on `Bool`: a reducible element exists. -/
theorem exists_isReducible_bool : ∃ (r : Bool → Bool → Prop) (a : Bool), IsReducible r a :=
  ⟨fun x y ↦ x = true ∧ y = false, true, false, rfl, rfl⟩

/-- Negative non-tautology witness on `Bool`: a non-reducible element exists. -/
theorem exists_not_isReducible_bool : ∃ (r : Bool → Bool → Prop) (a : Bool), ¬ IsReducible r a :=
  ⟨fun x y ↦ x = true ∧ y = false, false, fun ⟨_, h, _⟩ ↦ Bool.noConfusion h⟩

/-- Positive non-vacuity witness on `Bool`: a normal form exists for a nonempty relation. -/
theorem exists_isNormalForm_bool :
    ∃ (r : Bool → Bool → Prop) (a : Bool), (∃ x y, x ≠ y ∧ r x y) ∧ IsNormalForm r a :=
  ⟨fun x y ↦ x = true ∧ y = false, false, ⟨true, false, by decide, rfl, rfl⟩,
    fun _ ⟨h, _⟩ ↦ Bool.noConfusion h⟩

/-- Negative non-tautology witness on `Bool`: an element not in normal form exists. -/
theorem exists_not_isNormalForm_bool : ∃ (r : Bool → Bool → Prop) (a : Bool), ¬ IsNormalForm r a :=
  ⟨fun x y ↦ x = true ∧ y = false, true, fun h ↦ h false ⟨rfl, rfl⟩⟩

/-- Positive non-vacuity witness on `Bool`: a nonempty locally confluent relation exists. -/
theorem exists_isLocallyConfluent_bool :
    ∃ r : Bool → Bool → Prop, (∃ x y, x ≠ y ∧ r x y) ∧ IsLocallyConfluent r :=
  ⟨_, ⟨true, false, by decide, rfl, rfl⟩, isLocallyConfluent_true_to_false⟩

/-- Positive non-vacuity witness on `Bool`: a nonempty terminating relation exists. -/
theorem exists_isTerminating_bool :
    ∃ r : Bool → Bool → Prop, (∃ x y, x ≠ y ∧ r x y) ∧ IsTerminating r :=
  ⟨_, ⟨true, false, by decide, rfl, rfl⟩, isTerminating_true_to_false⟩

/-- Positive non-vacuity witness on `Bool`: a nonempty confluent relation exists. -/
theorem exists_isConfluent_bool :
    ∃ r : Bool → Bool → Prop, (∃ x y, x ≠ y ∧ r x y) ∧ IsConfluent r :=
  ⟨_, ⟨true, false, by decide, rfl, rfl⟩, isConfluent_of_isTerminating_of_isLocallyConfluent
    isTerminating_true_to_false isLocallyConfluent_true_to_false⟩

/-- Positive non-vacuity witness on `Bool`: a nonempty semi-confluent relation exists. -/
theorem exists_isSemiConfluent_bool :
    ∃ r : Bool → Bool → Prop, (∃ x y, x ≠ y ∧ r x y) ∧ IsSemiConfluent r :=
  let ⟨r, hne, hr⟩ := exists_isConfluent_bool; ⟨r, hne, hr.isSemiConfluent⟩

/-- Positive non-vacuity witness on `Bool`: a nonempty Church–Rosser relation exists. -/
theorem exists_isChurchRosser_bool :
    ∃ r : Bool → Bool → Prop, (∃ x y, x ≠ y ∧ r x y) ∧ IsChurchRosser r :=
  let ⟨r, hne, hr⟩ := exists_isConfluent_bool; ⟨r, hne, hr.isChurchRosser⟩

/-- Negative non-tautology witness on `Fin 3`: a terminating relation `0 → 1`, `0 → 2` that fails
to be locally confluent. -/
theorem exists_not_isLocallyConfluent_fin3 :
    ∃ r : Fin 3 → Fin 3 → Prop, IsTerminating r ∧ ¬ IsLocallyConfluent r := by
  let r : Fin 3 → Fin 3 → Prop := fun x y ↦ x = 0 ∧ (y = 1 ∨ y = 2)
  have hn1 : IsNormalForm r 1 := fun _ ⟨h0, _⟩ ↦ by revert h0; decide
  have hn2 : IsNormalForm r 2 := fun _ ⟨h0, _⟩ ↦ by revert h0; decide
  have hterm : IsTerminating r := Subrelation.wf
    (fun {b a} ⟨ha, hb⟩ ↦ by
      change 3 - b.val < 3 - a.val; rcases hb with rfl | rfl <;> subst ha <;> decide)
    (InvImage.wf (fun x : Fin 3 ↦ 3 - x.val) wellFounded_lt)
  refine ⟨r, hterm, fun hloc ↦ ?_⟩
  have heq := eq_of_joinable_of_isNormalForm
    (hloc 0 1 2 ⟨rfl, Or.inl rfl⟩ ⟨rfl, Or.inr rfl⟩) hn1 hn2
  revert heq; decide

/-- Negative non-tautology witness on `Fin 3`: a relation failing semi-confluence. -/
theorem exists_not_isSemiConfluent_fin3 : ∃ r : Fin 3 → Fin 3 → Prop, ¬ IsSemiConfluent r :=
  let ⟨r, _, hr⟩ := exists_not_isLocallyConfluent_fin3; ⟨r, fun h ↦ hr h.isLocallyConfluent⟩

/-- Negative non-tautology witness on `Fin 3`: a relation failing confluence. -/
theorem exists_not_isConfluent_fin3 : ∃ r : Fin 3 → Fin 3 → Prop, ¬ IsConfluent r :=
  let ⟨r, _, hr⟩ := exists_not_isLocallyConfluent_fin3; ⟨r, fun h ↦ hr h.isLocallyConfluent⟩

/-- Negative non-tautology witness on `Fin 3`: a relation failing the Church–Rosser property. -/
theorem exists_not_isChurchRosser_fin3 : ∃ r : Fin 3 → Fin 3 → Prop, ¬ IsChurchRosser r :=
  let ⟨r, hr⟩ := exists_not_isConfluent_fin3; ⟨r, fun h ↦ hr h.isConfluent⟩

/-- Negative non-tautology witness on `Bool`: a non-terminating reduction relation. -/
theorem exists_not_isTerminating_bool : ∃ r : Bool → Bool → Prop, ¬ IsTerminating r := by
  refine ⟨fun x y ↦ x = true ∧ y = true, fun ⟨h⟩ ↦ ?_⟩
  have hloop : ∀ b : Bool, Acc (fun y x ↦ x = true ∧ y = true) b → b = true → False := by
    intro b hb; induction hb with | intro x _ ih => exact fun hx ↦ ih x ⟨hx, hx⟩ hx
  exact hloop true (h true) rfl

/-- Hindley's four-element sharpness witness on `Fin 4`: `1 → 0`, `1 → 2`, `2 → 1`, `2 → 3` is
locally confluent yet not confluent, showing `IsTerminating` cannot be omitted in Newman's Lemma. -/
theorem exists_isLocallyConfluent_and_not_isConfluent_fin4 :
    ∃ r : Fin 4 → Fin 4 → Prop, IsLocallyConfluent r ∧ ¬ IsConfluent r := by
  let r : Fin 4 → Fin 4 → Prop := fun x y ↦
    (x = 1 ∧ (y = 0 ∨ y = 2)) ∨ (x = 2 ∧ (y = 1 ∨ y = 3))
  have h10 : r 1 0 := Or.inl ⟨rfl, Or.inl rfl⟩
  have h12 : r 1 2 := Or.inl ⟨rfl, Or.inr rfl⟩
  have h21 : r 2 1 := Or.inr ⟨rfl, Or.inl rfl⟩
  have h23 : r 2 3 := Or.inr ⟨rfl, Or.inr rfl⟩
  have hloc : IsLocallyConfluent r := by
    intro a b c hab hac
    rcases hab with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · rcases hac with ⟨_, rfl | rfl⟩ | ⟨h, _⟩
      exacts [.refl r 0, ⟨0, .refl, .head h21 (.single h10)⟩, absurd h (by decide)]
    · rcases hac with ⟨_, rfl | rfl⟩ | ⟨h, _⟩
      exacts [⟨0, .head h21 (.single h10), .refl⟩, .refl r 2, absurd h (by decide)]
    · rcases hac with ⟨h, _⟩ | ⟨_, rfl | rfl⟩
      exacts [absurd h (by decide), .refl r 1, ⟨3, .head h12 (.single h23), .refl⟩]
    · rcases hac with ⟨h, _⟩ | ⟨_, rfl | rfl⟩
      exacts [absurd h (by decide), ⟨3, .refl, .head h12 (.single h23)⟩, .refl r 3]
  have hn0 : IsNormalForm r 0 := fun _ h ↦ by
    rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> revert h0 <;> decide
  have hn3 : IsNormalForm r 3 := fun _ h ↦ by
    rcases h with ⟨h3, _⟩ | ⟨h3, _⟩ <;> revert h3 <;> decide
  refine ⟨r, hloc, fun hconf ↦ ?_⟩
  have heq := eq_of_joinable_of_isNormalForm
    (hconf 1 0 3 (.single h10) (.head h12 (.single h23))) hn0 hn3
  revert heq; decide

/-- Positive non-vacuity witness on `[Nontrivial]` carrier `ℕ`: distinct pairs ordered by
`TupleLex`. -/
theorem exists_nontrivial_tupleLex :
    ∃ (X : Type) (_ : Nontrivial X) (r : X → X → Prop) (b a : Fin 2 → X),
      b ≠ a ∧ TupleLex r b a := by
  refine ⟨ℕ, inferInstance, (· < ·), Fin.cons 0 (Fin.cons 1 finZeroElim),
    Fin.cons 0 (Fin.cons 2 finZeroElim), fun h ↦ ?_, ?_⟩
  · have h1 : (1 : ℕ) = 2 := by
      simpa only [Fin.cons_succ, Fin.cons_zero] using congrFun h (Fin.succ 0)
    omega
  · rw [tupleLex_cons_iff]
    exact Or.inr ⟨rfl, (tupleLex_cons_iff 1 2 finZeroElim finZeroElim).mpr (Or.inl (by omega))⟩

/-- Negative non-tautology witness on `[Nontrivial]` carrier `ℕ`: pairs not related by
`TupleLex`. -/
theorem exists_not_tupleLex :
    ∃ (X : Type) (_ : Nontrivial X) (r : X → X → Prop) (b a : Fin 2 → X),
      ¬ TupleLex r b a :=
  ⟨ℕ, inferInstance, (· < ·), Fin.cons 2 (Fin.cons 1 finZeroElim),
    Fin.cons 0 (Fin.cons 2 finZeroElim), by simp only [tupleLex_cons_iff]; omega⟩

/-- Positive non-vacuity witness on `[Nontrivial]` carrier `ℕ`: distinct pairs ordered by
`TupleLexOnWF`. -/
theorem exists_nontrivial_tupleLexOnWF :
    ∃ (X : Type) (_ : Nontrivial X) (r : X → X → Prop) (b a : Fin 2 → X),
      b ≠ a ∧ TupleLexOnWF r b a := by
  refine ⟨ℕ, inferInstance, (· < ·), Fin.cons 0 (Fin.cons 1 finZeroElim),
    Fin.cons 0 (Fin.cons 2 finZeroElim), fun h ↦ ?_, fun _ ↦ wellFounded_lt.apply _, ?_⟩
  · have h1 : (1 : ℕ) = 2 := by
      simpa only [Fin.cons_succ, Fin.cons_zero] using congrFun h (Fin.succ 0)
    omega
  · rw [tupleLex_cons_iff]
    exact Or.inr ⟨rfl, (tupleLex_cons_iff 1 2 finZeroElim finZeroElim).mpr (Or.inl (by omega))⟩

/-- Negative non-tautology witness on `[Nontrivial]` carrier `ℕ`: pairs not related by
`TupleLexOnWF`. -/
theorem exists_not_tupleLexOnWF :
    ∃ (X : Type) (_ : Nontrivial X) (r : X → X → Prop) (b a : Fin 2 → X),
      ¬ TupleLexOnWF r b a :=
  let ⟨X, hnt, r, b, a, hnot⟩ := exists_not_tupleLex; ⟨X, hnt, r, b, a, fun ⟨_, h⟩ ↦ hnot h⟩

end Witnesses

end Relation
