module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Quotient
public import Mathlib.Order.Setoid.Basic

/-!
# Strongly Monotone Mappings and $S$-Equivalence Quotients of Posets

This module develops strongly monotone mappings between ordered sets
(`PaperLib.Order.IsStronglyMonotone`), Chajda–Länger $S$-equivalences
(`PaperLib.Order.IsSEquivalence`), and the induced quotient poset
`PaperLib.Order.SEquivQuotient Θ`, all proved under standard Lean axioms:

1. **Strongly monotone mappings**: `PaperLib.Order.IsStronglyMonotone f` requires `f : P → Q`
   to preserve `≤` and lift codomain inequalities `f a ≤ f b` to representative inequalities
   `a' ≤ b'` in the fibers of `f a` and `f b`.
2. **$S$-equivalences and kernel theorem**: `PaperLib.Order.IsSEquivalence Θ` packages the two
   relational compatibility laws (`trans_rel` and `antisymm_rel`) ensuring that the one-step
   fiber order on `P / Θ` is transitive and antisymmetric. For any strongly monotone map
   `f : P → Q` between posets, `PaperLib.Order.IsStronglyMonotone.isSEquivalence_ker` proves
   that `Setoid.ker f` is an $S$-equivalence.
3. **Quotient poset, universal property, and bridge to `Quotient Θ`**:
   `PaperLib.Order.SEquivQuotient Θ` wraps `Quotient Θ` with projection
   `PaperLib.Order.SEquivQuotient.mk Θ`, one-step lifted order
   `PaperLib.Order.SEquivQuotient.instLE`, partial order
   `PaperLib.Order.SEquivQuotient.instPartialOrder`, strong monotonicity of the
   canonical projection (`PaperLib.Order.SEquivQuotient.stronglyMonotone_mk`), minimality of the
   quotient order (`PaperLib.Order.SEquivQuotient.le_of_monotone_mk`), universal descending maps
   (`PaperLib.Order.SEquivQuotient.lift`, `PaperLib.Order.SEquivQuotient.monotone_lift`,
   `PaperLib.Order.SEquivQuotient.liftOrderHom`), and an explicit order isomorphism
   `PaperLib.Order.SEquivQuotient.orderIsoQuotient` identifying `PaperLib.Order.SEquivQuotient Θ`
   with Mathlib's quotient preorder `Quotient Θ`.
4. **Concrete separation witnesses**: positive and negative finite witnesses on `Bool × Bool`
   and `Fin 3` separating monotonicity from strong monotonicity and general equivalence
   relations from $S$-equivalences.

## Main definitions

- `PaperLib.Order.IsStronglyMonotone`: order-preserving maps whose codomain inequalities lift
  to fibers.
- `PaperLib.Order.IsSEquivalence`: Chajda–Länger $S$-equivalences on an ordered set.
- `PaperLib.Order.SEquivQuotient`: the quotient carrier `Quotient Θ` equipped with the one-step
  lifted relation `PaperLib.Order.SEquivQuotient.instLE`, canonical projection
  `PaperLib.Order.SEquivQuotient.mk` (and `PaperLib.Order.SEquivQuotient.mkOrderHom`), partial
  order `PaperLib.Order.SEquivQuotient.instPartialOrder`, universal quotient map
  `PaperLib.Order.SEquivQuotient.lift` (and `PaperLib.Order.SEquivQuotient.liftOrderHom`), and
  order isomorphism `PaperLib.Order.SEquivQuotient.orderIsoQuotient`.
- `PaperLib.Order.collapseZeroTwoSetoid`: equivalence relation on `Fin 3` collapsing `{0, 2}`.

## Main results

- `PaperLib.Order.isStronglyMonotone_id`, `PaperLib.Order.OrderIso.isStronglyMonotone`,
  `PaperLib.Order.isStronglyMonotone_prodFst`: strong monotonicity of the identity map, order
  isomorphisms, and the first product projection.
- `PaperLib.Order.IsStronglyMonotone.isSEquivalence_ker`,
  `PaperLib.Order.isSEquivalence_ker_prodFst`: the kernel of every strongly monotone map into a
  poset (in particular `Prod.fst : P × Q → P`) is an $S$-equivalence.
- `PaperLib.Order.SEquivQuotient.stronglyMonotone_mk`, `PaperLib.Order.SEquivQuotient.ker_mk`,
  `PaperLib.Order.SEquivQuotient.le_of_monotone_mk`, `PaperLib.Order.SEquivQuotient.lift_mk`,
  `PaperLib.Order.SEquivQuotient.lift_unique`, `PaperLib.Order.SEquivQuotient.lift_map_le`,
  `PaperLib.Order.SEquivQuotient.monotone_lift`,
  `PaperLib.Order.SEquivQuotient.liftOrderHom_unique`: strong monotonicity and kernel of the
  canonical projection, minimality of the quotient order, and the universal property of
  `PaperLib.Order.SEquivQuotient Θ`.
- `PaperLib.Order.IsSEquivalence.quotient_mk_le_mk_iff`,
  `PaperLib.Order.isAntisymm_quotient_of_isSEquivalence`: for an $S$-equivalence `Θ` on a
  preorder, Mathlib's transitive-closure quotient preorder `Quotient Θ` agrees with the one-step
  lifted order and is antisymmetric.
- `PaperLib.Order.isStronglyMonotone_prodFst_bool`,
  `PaperLib.Order.isSEquivalence_ker_prodFst_bool`,
  `PaperLib.Order.exists_monotone_not_isStronglyMonotone`,
  `PaperLib.Order.not_isSEquivalence_collapseZeroTwoSetoid`: concrete positive and negative
  separation witnesses.

## References

- I. Chajda and H. Länger, *Monotone and cone preserving mappings on posets*, Mathematica
  Bohemica 147 (2022), no. 4, 495–506, DOI `10.21136/mb.2022.0026-21`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, ISBN `0-521-78451-4`.
- B. S. W. Schröder, *Ordered Sets: An Introduction*, Birkhäuser, 2003,
  DOI `10.1007/978-1-4612-0053-6`.
-/

public section

namespace PaperLib.Order

/-! ### Strongly monotone mappings -/

section StronglyMonotone

/-- A map $f : P \to Q$ between ordered types is *strongly monotone* if it is order-preserving
and every codomain inequality $f(a) \le f(b)$ lifts to some $a', b' \in P$ with $f(a') = f(a)$,
$f(b') = f(b)$, and $a' \le b'$. -/
@[expose]
def IsStronglyMonotone {P Q : Type*} [LE P] [LE Q] (f : P → Q) : Prop :=
  (∀ ⦃a b : P⦄, a ≤ b → f a ≤ f b) ∧
    ∀ a b : P, f a ≤ f b → ∃ a' b' : P, f a' = f a ∧ f b' = f b ∧ a' ≤ b'

/-- Definitional unfolding of `PaperLib.Order.IsStronglyMonotone`. -/
theorem isStronglyMonotone_def {P Q : Type*} [LE P] [LE Q] (f : P → Q) :
    IsStronglyMonotone f =
      ((∀ ⦃a b : P⦄, a ≤ b → f a ≤ f b) ∧
        ∀ a b : P, f a ≤ f b → ∃ a' b' : P, f a' = f a ∧ f b' = f b ∧ a' ≤ b') :=
  rfl

/-- Characterization of `PaperLib.Order.IsStronglyMonotone` on preorders via `Monotone` and
fiber lifting. -/
theorem isStronglyMonotone_iff {P Q : Type*} [Preorder P] [Preorder Q] {f : P → Q} :
    IsStronglyMonotone f ↔
      Monotone f ∧ ∀ a b : P, f a ≤ f b → ∃ a' b' : P, f a' = f a ∧ f b' = f b ∧ a' ≤ b' :=
  Iff.rfl

/-- A strongly monotone map between preorders is monotone. -/
theorem IsStronglyMonotone.monotone {P Q : Type*} [Preorder P] [Preorder Q] {f : P → Q}
    (hf : IsStronglyMonotone f) : Monotone f :=
  hf.1

/-- A strongly monotone map preserves `≤`. -/
theorem IsStronglyMonotone.map_le {P Q : Type*} [LE P] [LE Q] {f : P → Q}
    (hf : IsStronglyMonotone f) {a b : P} (hab : a ≤ b) : f a ≤ f b :=
  hf.1 hab

/-- Fiber-lifting property of a strongly monotone map. -/
theorem IsStronglyMonotone.exists_le {P Q : Type*} [LE P] [LE Q] {f : P → Q}
    (hf : IsStronglyMonotone f) {a b : P} (hab : f a ≤ f b) :
    ∃ a' b' : P, f a' = f a ∧ f b' = f b ∧ a' ≤ b' :=
  hf.2 a b hab

/-- The identity map on any `LE` type is strongly monotone. -/
theorem isStronglyMonotone_id {P : Type*} [LE P] : IsStronglyMonotone (id : P → P) :=
  ⟨fun _ _ hab ↦ hab, fun a b hab ↦ ⟨a, b, rfl, rfl, hab⟩⟩

/-- Every order isomorphism is strongly monotone. -/
theorem OrderIso.isStronglyMonotone {P Q : Type*} [LE P] [LE Q] (e : P ≃o Q) :
    IsStronglyMonotone e :=
  ⟨fun _ _ ↦ e.map_rel_iff.mpr, fun a b hab ↦ ⟨a, b, rfl, rfl, e.map_rel_iff.mp hab⟩⟩

/-- For any ordered type `P` and preorder `Q`, the first projection `Prod.fst : P × Q → P` is
strongly monotone. -/
theorem isStronglyMonotone_prodFst {P Q : Type*} [LE P] [Preorder Q] :
    IsStronglyMonotone (Prod.fst : P × Q → P) :=
  ⟨fun _ _ hab ↦ hab.1, fun a b hab ↦ ⟨a, (b.1, a.2), rfl, rfl, ⟨hab, le_rfl⟩⟩⟩

end StronglyMonotone

/-! ### $S$-equivalences and kernel theorem -/

section SEquivalence

/-- An equivalence relation $\Theta$ on an ordered type $(P, \le)$ is an *$S$-equivalence* if it
is compatible with two-step transitivity across $\Theta$-classes (`trans_rel`) and
$\Theta$-antisymmetry (`antisymm_rel`). -/
class IsSEquivalence {P : Type*} [LE P] (Θ : Setoid P) : Prop where
  /-- If $a \le b$, $b' \le c$, and $(b, b') \in \Theta$, then some $a' \in [a]\Theta$ and
  $c' \in [c]\Theta$ satisfy $a' \le c'$. -/
  trans_rel :
    ∀ {a b b' c : P}, a ≤ b → b' ≤ c → Θ b b' → ∃ a' c' : P, Θ a a' ∧ Θ c c' ∧ a' ≤ c'
  /-- If $a \le b$, $b' \le a'$, $(a, a') \in \Theta$, and $(b, b') \in \Theta$, then
  $(a, b) \in \Theta$. -/
  antisymm_rel : ∀ {a a' b b' : P}, a ≤ b → b' ≤ a' → Θ a a' → Θ b b' → Θ a b

/-- Logical characterization of `PaperLib.Order.IsSEquivalence`. -/
theorem isSEquivalence_iff {P : Type*} [LE P] {Θ : Setoid P} :
    IsSEquivalence Θ ↔
      (∀ {a b b' c : P}, a ≤ b → b' ≤ c → Θ b b' → ∃ a' c' : P, Θ a a' ∧ Θ c c' ∧ a' ≤ c') ∧
        ∀ {a a' b b' : P}, a ≤ b → b' ≤ a' → Θ a a' → Θ b b' → Θ a b :=
  ⟨fun h ↦ ⟨h.trans_rel, h.antisymm_rel⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Definitional characterization of `PaperLib.Order.IsSEquivalence`. -/
theorem isSEquivalence_def {P : Type*} [LE P] (Θ : Setoid P) :
    IsSEquivalence Θ =
      ((∀ {a b b' c : P}, a ≤ b → b' ≤ c → Θ b b' → ∃ a' c' : P, Θ a a' ∧ Θ c c' ∧ a' ≤ c') ∧
        ∀ {a a' b b' : P}, a ≤ b → b' ≤ a' → Θ a a' → Θ b b' → Θ a b) :=
  propext isSEquivalence_iff

/-- The kernel `Setoid.ker f` of a strongly monotone map into a poset is an $S$-equivalence. -/
theorem IsStronglyMonotone.isSEquivalence_ker {P Q : Type*} [LE P] [PartialOrder Q]
    {f : P → Q} (hf : IsStronglyMonotone f) :
    IsSEquivalence (Setoid.ker f) := by
  refine ⟨fun {a b b' c} hab hb'c hbb' ↦ ?_, fun {a a' b b'} hab hb'a' haa' hbb' ↦ ?_⟩
  · have hfb : f b = f b' := hbb'
    obtain ⟨a', c', ha', hc', hac'⟩ :=
      hf.exists_le ((hf.map_le hab).trans (hfb ▸ hf.map_le hb'c))
    exact ⟨a', c', ha'.symm, hc'.symm, hac'⟩
  · have ha : f a = f a' := haa'
    have hb : f b = f b' := hbb'
    exact le_antisymm (hf.map_le hab) (hb ▸ ha ▸ hf.map_le hb'a')

/-- For any poset `P` and preorder `Q`, the kernel `Setoid.ker (Prod.fst : P × Q → P)` is an
$S$-equivalence on `P × Q`. -/
theorem isSEquivalence_ker_prodFst {P Q : Type*} [PartialOrder P] [Preorder Q] :
    IsSEquivalence (Setoid.ker (Prod.fst : P × Q → P)) :=
  isStronglyMonotone_prodFst.isSEquivalence_ker

end SEquivalence

/-! ### Quotient poset and bridge to Mathlib's `Quotient` preorder -/

section SEquivQuotientSection

/-- The quotient of an ordered set $P$ by an equivalence relation $\Theta : \mathrm{Setoid}\, P$,
equipped with its own one-step lifted order `PaperLib.Order.SEquivQuotient.instLE`. -/
@[expose]
def SEquivQuotient {P : Type*} (Θ : Setoid P) : Type _ :=
  Quotient Θ

/-- Definitional unfolding of `PaperLib.Order.SEquivQuotient`. -/
theorem sEquivQuotient_def {P : Type*} (Θ : Setoid P) :
    SEquivQuotient Θ = Quotient Θ :=
  rfl

namespace SEquivQuotient

/-- Canonical projection from $P$ to `PaperLib.Order.SEquivQuotient Θ`. -/
@[expose]
def mk {P : Type*} (Θ : Setoid P) : P → SEquivQuotient Θ :=
  Quotient.mk Θ

/-- Definitional unfolding of `PaperLib.Order.SEquivQuotient.mk`. -/
theorem mk_def {P : Type*} (Θ : Setoid P) :
    (mk Θ : P → SEquivQuotient Θ) = Quotient.mk Θ :=
  rfl

/-- Induction principle for `PaperLib.Order.SEquivQuotient Θ` along
`PaperLib.Order.SEquivQuotient.mk Θ`. -/
@[elab_as_elim]
theorem ind {P : Type*} {Θ : Setoid P} {motive : SEquivQuotient Θ → Prop}
    (h : ∀ a : P, motive (mk Θ a)) (q : SEquivQuotient Θ) : motive q :=
  Quotient.ind h q

/-- Equality of equivalence classes in `PaperLib.Order.SEquivQuotient Θ`. -/
@[simp, grind =]
theorem mk_eq_iff {P : Type*} {Θ : Setoid P} {a b : P} :
    mk Θ a = mk Θ b ↔ Θ a b :=
  Quotient.eq

/-- Surjectivity of `PaperLib.Order.SEquivQuotient.mk Θ`. -/
theorem mk_surjective {P : Type*} (Θ : Setoid P) :
    Function.Surjective (mk Θ) :=
  Quotient.mk_surjective

/-- `PaperLib.Order.SEquivQuotient Θ` is nonempty whenever `P` is nonempty. -/
instance instNonempty {P : Type*} [Nonempty P] (Θ : Setoid P) :
    Nonempty (SEquivQuotient Θ) :=
  Nonempty.map (mk Θ) ‹_›

/-- `PaperLib.Order.SEquivQuotient Θ` is finite whenever `P` is finite. -/
instance instFinite {P : Type*} [Finite P] (Θ : Setoid P) :
    Finite (SEquivQuotient Θ) :=
  Finite.of_surjective (mk Θ) (mk_surjective Θ)

/-- `Fintype` instance on `PaperLib.Order.SEquivQuotient Θ` when `P` is a `Fintype` and `Θ` is
decidable. -/
instance instFintype {P : Type*} [Fintype P] (Θ : Setoid P) [DecidableRel Θ.r] :
    Fintype (SEquivQuotient Θ) :=
  let _ : Setoid P := Θ
  Quotient.fintype Θ

/-- The one-step lifted order relation on `PaperLib.Order.SEquivQuotient Θ`:
$[a]\Theta \le [b]\Theta$ iff there exist $a' \in [a]\Theta$ and $b' \in [b]\Theta$ with
$a' \le b'$. -/
instance instLE {P : Type*} [LE P] (Θ : Setoid P) : LE (SEquivQuotient Θ) where
  le := Quotient.lift₂ (fun a b : P ↦ ∃ a' b' : P, Θ a a' ∧ Θ b b' ∧ a' ≤ b')
    fun _ _ _ _ ha hb ↦ propext
      ⟨fun ⟨a', b', ha', hb', hle⟩ ↦
        ⟨a', b', Θ.trans' (Θ.symm' ha) ha', Θ.trans' (Θ.symm' hb) hb', hle⟩,
       fun ⟨a', b', ha', hb', hle⟩ ↦
        ⟨a', b', Θ.trans' ha ha', Θ.trans' hb hb', hle⟩⟩

/-- Definitional formula for `(· ≤ ·)` on `PaperLib.Order.SEquivQuotient Θ`. -/
theorem le_def {P : Type*} [LE P] {Θ : Setoid P} (q₁ q₂ : SEquivQuotient Θ) :
    (q₁ ≤ q₂) =
      Quotient.lift₂ (fun a b : P ↦ ∃ a' b' : P, Θ a a' ∧ Θ b b' ∧ a' ≤ b')
        (fun _ _ _ _ ha hb ↦ propext
          ⟨fun ⟨a', b', ha', hb', hle⟩ ↦
            ⟨a', b', Θ.trans' (Θ.symm' ha) ha', Θ.trans' (Θ.symm' hb) hb', hle⟩,
           fun ⟨a', b', ha', hb', hle⟩ ↦
            ⟨a', b', Θ.trans' ha ha', Θ.trans' hb hb', hle⟩⟩) q₁ q₂ :=
  rfl

/-- Quotient order criterion on `PaperLib.Order.SEquivQuotient Θ`:
`mk Θ a ≤ mk Θ b ↔ ∃ a' b', Θ a a' ∧ Θ b b' ∧ a' ≤ b'`. -/
theorem mk_le_mk_iff {P : Type*} [LE P] {Θ : Setoid P} {a b : P} :
    mk Θ a ≤ mk Θ b ↔ ∃ a' b' : P, Θ a a' ∧ Θ b b' ∧ a' ≤ b' :=
  Iff.rfl

/-- Characterization of `q₁ ≤ q₂` in `PaperLib.Order.SEquivQuotient Θ` by liftable
representatives. -/
theorem le_iff_exists {P : Type*} [LE P] {Θ : Setoid P} {q₁ q₂ : SEquivQuotient Θ} :
    q₁ ≤ q₂ ↔ ∃ a b : P, mk Θ a = q₁ ∧ mk Θ b = q₂ ∧ a ≤ b := by
  induction q₁ using ind with | h x =>
  induction q₂ using ind with | h y =>
  rw [mk_le_mk_iff]
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    exact ⟨a, b, mk_eq_iff.mpr (Θ.symm' ha), mk_eq_iff.mpr (Θ.symm' hb), hab⟩
  · rintro ⟨a, b, ha, hb, hab⟩
    exact ⟨a, b, mk_eq_iff.mp ha.symm, mk_eq_iff.mp hb.symm, hab⟩

/-- Partial order on `PaperLib.Order.SEquivQuotient Θ` when $P$ is a preorder and $\Theta$ is an
$S$-equivalence. -/
instance instPartialOrder {P : Type*} [Preorder P] (Θ : Setoid P) [IsSEquivalence Θ] :
    PartialOrder (SEquivQuotient Θ) where
  __ := instLE Θ
  le_refl q := by
    induction q using ind with | h a =>
    exact mk_le_mk_iff.mpr ⟨a, a, Θ.refl' a, Θ.refl' a, le_rfl⟩
  le_trans q₁ q₂ q₃ h₁₂ h₂₃ := by
    induction q₁ using ind with | h a =>
    induction q₂ using ind with | h b =>
    induction q₃ using ind with | h c =>
    obtain ⟨a₁, b₁, ha₁, hb₁, hab₁⟩ := mk_le_mk_iff.mp h₁₂
    obtain ⟨b₂, c₁, hb₂, hc₁, hbc₁⟩ := mk_le_mk_iff.mp h₂₃
    obtain ⟨a', c', ha', hc', hac'⟩ :=
      IsSEquivalence.trans_rel hab₁ hbc₁ (Θ.trans' (Θ.symm' hb₁) hb₂)
    exact mk_le_mk_iff.mpr ⟨a', c', Θ.trans' ha₁ ha', Θ.trans' hc₁ hc', hac'⟩
  le_antisymm q₁ q₂ h₁₂ h₂₁ := by
    induction q₁ using ind with | h a =>
    induction q₂ using ind with | h b =>
    obtain ⟨a₁, b₁, ha₁, hb₁, hab₁⟩ := mk_le_mk_iff.mp h₁₂
    obtain ⟨b₂, a₂, hb₂, ha₂, hba₂⟩ := mk_le_mk_iff.mp h₂₁
    have hab_rel : Θ a₁ b₁ := IsSEquivalence.antisymm_rel hab₁ hba₂
      (Θ.trans' (Θ.symm' ha₁) ha₂) (Θ.trans' (Θ.symm' hb₁) hb₂)
    exact mk_eq_iff.mpr (Θ.trans' ha₁ (Θ.trans' hab_rel (Θ.symm' hb₁)))

/-- The canonical projection `PaperLib.Order.SEquivQuotient.mk Θ` onto
`PaperLib.Order.SEquivQuotient Θ` is strongly monotone for any equivalence relation $\Theta$ on
an `LE` type $P$ (and in particular when $P$ is a preorder and $\Theta$ is an $S$-equivalence). -/
theorem stronglyMonotone_mk {P : Type*} [LE P] (Θ : Setoid P) :
    IsStronglyMonotone (mk Θ) := by
  refine ⟨fun a b hab ↦ mk_le_mk_iff.mpr ⟨a, b, Θ.refl' a, Θ.refl' b, hab⟩, fun a b hab ↦ ?_⟩
  obtain ⟨a', b', ha', hb', hab'⟩ := mk_le_mk_iff.mp hab
  exact ⟨a', b', mk_eq_iff.mpr (Θ.symm' ha'), mk_eq_iff.mpr (Θ.symm' hb'), hab'⟩

/-- The kernel of `PaperLib.Order.SEquivQuotient.mk Θ` equals `Θ`. -/
@[simp, grind =]
theorem ker_mk {P : Type*} (Θ : Setoid P) : Setoid.ker (mk Θ) = Θ :=
  Setoid.ext fun _ _ ↦ mk_eq_iff

/-- When $P$ is a preorder and $\Theta$ is an $S$-equivalence, the canonical projection
`PaperLib.Order.SEquivQuotient.mk Θ` is monotone. -/
theorem monotone_mk {P : Type*} [Preorder P] (Θ : Setoid P) [IsSEquivalence Θ] :
    Monotone (mk Θ) :=
  (stronglyMonotone_mk Θ).monotone

/-- Canonical projection `P →o PaperLib.Order.SEquivQuotient Θ` as an order homomorphism when
$P$ is a preorder and $\Theta$ is an $S$-equivalence. -/
@[expose]
def mkOrderHom {P : Type*} [Preorder P] (Θ : Setoid P) [IsSEquivalence Θ] :
    P →o SEquivQuotient Θ where
  toFun := mk Θ
  monotone' := monotone_mk Θ

/-- Coercion of `PaperLib.Order.SEquivQuotient.mkOrderHom` to a function equals
`PaperLib.Order.SEquivQuotient.mk Θ`. -/
@[simp, norm_cast, grind =]
theorem coe_mkOrderHom {P : Type*} [Preorder P] (Θ : Setoid P) [IsSEquivalence Θ] :
    (mkOrderHom Θ : P → SEquivQuotient Θ) = mk Θ :=
  rfl

/-- Universal minimality of the quotient order `PaperLib.Order.SEquivQuotient.instLE`: any
relation `r` on `PaperLib.Order.SEquivQuotient Θ` into which `PaperLib.Order.SEquivQuotient.mk Θ`
maps `(· ≤ ·)` contains `(· ≤ ·)` on `PaperLib.Order.SEquivQuotient Θ`. In particular,
`PaperLib.Order.SEquivQuotient.instLE` is the smallest preorder on
`PaperLib.Order.SEquivQuotient Θ` making `PaperLib.Order.SEquivQuotient.mk Θ` monotone. -/
theorem le_of_monotone_mk {P : Type*} [LE P] {Θ : Setoid P}
    (r : SEquivQuotient Θ → SEquivQuotient Θ → Prop)
    (hr : ∀ ⦃a b : P⦄, a ≤ b → r (mk Θ a) (mk Θ b))
    {q₁ q₂ : SEquivQuotient Θ} (hq : q₁ ≤ q₂) : r q₁ q₂ := by
  obtain ⟨a, b, rfl, rfl, hab⟩ := le_iff_exists.mp hq
  exact hr hab

/-- Descend a map `g : P → R` that is invariant under `Θ` to
`PaperLib.Order.SEquivQuotient Θ`. -/
@[expose]
def lift {P R : Type*} (Θ : Setoid P) (g : P → R) (hg : ∀ ⦃a b : P⦄, Θ a b → g a = g b) :
    SEquivQuotient Θ → R :=
  Quotient.lift g hg

/-- Definitional unfolding of `PaperLib.Order.SEquivQuotient.lift`. -/
theorem lift_def {P R : Type*} (Θ : Setoid P) (g : P → R)
    (hg : ∀ ⦃a b : P⦄, Θ a b → g a = g b) :
    lift Θ g hg = Quotient.lift g hg :=
  rfl

/-- Evaluation of `PaperLib.Order.SEquivQuotient.lift` on canonical equivalence classes. -/
@[simp, grind =]
theorem lift_mk {P R : Type*} (Θ : Setoid P) (g : P → R)
    (hg : ∀ ⦃a b : P⦄, Θ a b → g a = g b) (a : P) :
    lift Θ g hg (mk Θ a) = g a :=
  rfl

/-- Uniqueness of `PaperLib.Order.SEquivQuotient.lift`: any map out of
`PaperLib.Order.SEquivQuotient Θ` agreeing with `g` along `PaperLib.Order.SEquivQuotient.mk Θ`
equals `PaperLib.Order.SEquivQuotient.lift Θ g hg`. -/
theorem lift_unique {P R : Type*} {Θ : Setoid P} {g : P → R}
    (hg : ∀ ⦃a b : P⦄, Θ a b → g a = g b) {h : SEquivQuotient Θ → R}
    (hh : ∀ a : P, h (mk Θ a) = g a) :
    h = lift Θ g hg := by
  funext q
  induction q using ind with | h a =>
  exact hh a

/-- Order preservation of `PaperLib.Order.SEquivQuotient.lift` on general `LE` types without
assuming `Θ` is an $S$-equivalence. -/
theorem lift_map_le {P R : Type*} [LE P] [LE R] {Θ : Setoid P} {g : P → R}
    (hg_mono : ∀ ⦃a b : P⦄, a ≤ b → g a ≤ g b)
    (hg_ker : ∀ ⦃a b : P⦄, Θ a b → g a = g b)
    {q₁ q₂ : SEquivQuotient Θ} (hq : q₁ ≤ q₂) :
    lift Θ g hg_ker q₁ ≤ lift Θ g hg_ker q₂ :=
  le_of_monotone_mk (fun x y ↦ lift Θ g hg_ker x ≤ lift Θ g hg_ker y)
    (fun _ _ hab ↦ hg_mono hab) hq

/-- Universal property of the quotient order: when $P$ is a preorder, $\Theta$ is an
$S$-equivalence, and $g : P \to R$ is a monotone map into a preorder $R$ with
`Θ ≤ Setoid.ker g`, the descended map `PaperLib.Order.SEquivQuotient.lift Θ g hg_ker` is
monotone. -/
theorem monotone_lift {P R : Type*} [Preorder P] [Preorder R] {Θ : Setoid P}
    [IsSEquivalence Θ] {g : P → R} (hg_mono : Monotone g)
    (hg_ker : ∀ ⦃a b : P⦄, Θ a b → g a = g b) :
    Monotone (lift Θ g hg_ker) :=
  fun _ _ hq ↦ lift_map_le (fun _ _ hab ↦ hg_mono hab) hg_ker hq

/-- Bundled order homomorphism `PaperLib.Order.SEquivQuotient Θ →o R` induced by a monotone map
`g : P → R` whose kernel contains an $S$-equivalence `Θ`. -/
@[expose]
def liftOrderHom {P R : Type*} [Preorder P] [Preorder R] (Θ : Setoid P) [IsSEquivalence Θ]
    (g : P → R) (hg_mono : Monotone g) (hg_ker : ∀ ⦃a b : P⦄, Θ a b → g a = g b) :
    SEquivQuotient Θ →o R where
  toFun := lift Θ g hg_ker
  monotone' := monotone_lift hg_mono hg_ker

/-- Coercion of `PaperLib.Order.SEquivQuotient.liftOrderHom` to a function equals
`PaperLib.Order.SEquivQuotient.lift`. -/
@[simp, norm_cast, grind =]
theorem coe_liftOrderHom {P R : Type*} [Preorder P] [Preorder R] (Θ : Setoid P)
    [IsSEquivalence Θ] (g : P → R) (hg_mono : Monotone g)
    (hg_ker : ∀ ⦃a b : P⦄, Θ a b → g a = g b) :
    (liftOrderHom Θ g hg_mono hg_ker : SEquivQuotient Θ → R) = lift Θ g hg_ker :=
  rfl

/-- Evaluation of `PaperLib.Order.SEquivQuotient.liftOrderHom` on canonical equivalence
classes. -/
@[grind =]
theorem liftOrderHom_mk {P R : Type*} [Preorder P] [Preorder R] (Θ : Setoid P)
    [IsSEquivalence Θ] (g : P → R) (hg_mono : Monotone g)
    (hg_ker : ∀ ⦃a b : P⦄, Θ a b → g a = g b) (a : P) :
    liftOrderHom Θ g hg_mono hg_ker (mk Θ a) = g a :=
  rfl

/-- Uniqueness of `PaperLib.Order.SEquivQuotient.liftOrderHom`: any order homomorphism out of
`PaperLib.Order.SEquivQuotient Θ` agreeing with `g` along `PaperLib.Order.SEquivQuotient.mk Θ`
equals `PaperLib.Order.SEquivQuotient.liftOrderHom Θ g hg_mono hg_ker`. -/
theorem liftOrderHom_unique {P R : Type*} [Preorder P] [Preorder R] {Θ : Setoid P}
    [IsSEquivalence Θ] {g : P → R} (hg_mono : Monotone g)
    (hg_ker : ∀ ⦃a b : P⦄, Θ a b → g a = g b) {h : SEquivQuotient Θ →o R}
    (hh : ∀ a : P, h (mk Θ a) = g a) :
    h = liftOrderHom Θ g hg_mono hg_ker :=
  OrderHom.ext h _ (lift_unique hg_ker hh)

/-- Factoring a monotone map invariant under `Θ` through
`PaperLib.Order.SEquivQuotient.mkOrderHom`. -/
theorem liftOrderHom_comp_mkOrderHom {P R : Type*} [Preorder P] [Preorder R] (Θ : Setoid P)
    [IsSEquivalence Θ] (g : P → R) (hg_mono : Monotone g)
    (hg_ker : ∀ ⦃a b : P⦄, Θ a b → g a = g b) :
    (liftOrderHom Θ g hg_mono hg_ker).comp (mkOrderHom Θ) = ⟨g, hg_mono⟩ :=
  rfl

end SEquivQuotient

/-- In Mathlib's quotient preorder `Quotient Θ`, when $P$ is a preorder and $\Theta$ is an
$S$-equivalence, the transitive-closure order coincides with the one-step fiber-lift relation. -/
theorem IsSEquivalence.quotient_mk_le_mk_iff {P : Type*} [Preorder P] {Θ : Setoid P}
    [IsSEquivalence Θ] {a b : P} :
    (Quotient.mk Θ a : Quotient Θ) ≤ Quotient.mk Θ b ↔
      ∃ a' b' : P, Θ a a' ∧ Θ b b' ∧ a' ≤ b' := by
  rw [Quotient.le_def]
  constructor
  · intro h
    induction h with
    | single hxy =>
      rcases hxy with hle | heqv
      · exact ⟨_, _, Θ.refl' _, Θ.refl' _, hle⟩
      · exact ⟨_, _, heqv, Θ.refl' _, le_rfl⟩
    | tail _ hbc ih =>
      obtain ⟨a₁, b₁, ha₁, hb₁, hab₁⟩ := ih
      rcases hbc with hle | heqv
      · obtain ⟨a', c', ha', hc', hac'⟩ :=
          IsSEquivalence.trans_rel hab₁ hle (Θ.symm' hb₁)
        exact ⟨a', c', Θ.trans' ha₁ ha', hc', hac'⟩
      · exact ⟨a₁, b₁, ha₁, Θ.trans' (Θ.symm' heqv) hb₁, hab₁⟩
  · rintro ⟨a', b', ha', hb', hle⟩
    have h₁ : Relation.TransGen (fun x y : P ↦ x ≤ y ∨ Θ x y) a a' :=
      .single (.inr ha')
    have h₂ : Relation.TransGen (fun x y : P ↦ x ≤ y ∨ Θ x y) a' b' :=
      .single (.inl hle)
    have h₃ : Relation.TransGen (fun x y : P ↦ x ≤ y ∨ Θ x y) b' b :=
      .single (.inr (Θ.symm' hb'))
    exact h₁.trans (h₂.trans h₃)

namespace SEquivQuotient

/-- Canonical order isomorphism identifying `PaperLib.Order.SEquivQuotient Θ` with Mathlib's
`Quotient Θ` preorder when $P$ is a preorder and $\Theta$ is an $S$-equivalence. -/
@[expose]
def orderIsoQuotient {P : Type*} [Preorder P] (Θ : Setoid P) [IsSEquivalence Θ] :
    SEquivQuotient Θ ≃o Quotient Θ where
  toFun q := q
  invFun q := q
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {q₁ q₂} := by
    induction q₁ using ind with | h a =>
    induction q₂ using ind with | h b =>
    exact (IsSEquivalence.quotient_mk_le_mk_iff (Θ := Θ)).trans mk_le_mk_iff.symm

/-- Definitional unfolding of `PaperLib.Order.SEquivQuotient.orderIsoQuotient`. -/
theorem orderIsoQuotient_def {P : Type*} [Preorder P] (Θ : Setoid P) [IsSEquivalence Θ]
    (q : SEquivQuotient Θ) :
    (orderIsoQuotient Θ q : Quotient Θ) = q :=
  rfl

/-- Evaluation of `PaperLib.Order.SEquivQuotient.orderIsoQuotient` on canonical classes. -/
@[simp, grind =]
theorem orderIsoQuotient_apply_mk {P : Type*} [Preorder P] (Θ : Setoid P) [IsSEquivalence Θ]
    (a : P) :
    orderIsoQuotient Θ (mk Θ a) = Quotient.mk Θ a :=
  rfl

/-- Evaluation of `(PaperLib.Order.SEquivQuotient.orderIsoQuotient Θ).symm` on canonical
classes. -/
@[simp, grind =]
theorem orderIsoQuotient_symm_apply_mk {P : Type*} [Preorder P] (Θ : Setoid P) [IsSEquivalence Θ]
    (a : P) :
    (orderIsoQuotient Θ).symm (Quotient.mk Θ a) = mk Θ a :=
  rfl

end SEquivQuotient

/-- Whenever $P$ is a preorder and $\Theta$ is an $S$-equivalence, Mathlib's quotient preorder
`Quotient Θ` is antisymmetric. -/
theorem isAntisymm_quotient_of_isSEquivalence {P : Type*} [Preorder P] (Θ : Setoid P)
    [IsSEquivalence Θ] :
    Std.Antisymm ((· ≤ ·) : Quotient Θ → Quotient Θ → Prop) where
  antisymm q₁ q₂ h₁₂ h₂₁ := by
    induction q₁ using Quotient.ind with | _ a =>
    induction q₂ using Quotient.ind with | _ b =>
    obtain ⟨a₁, b₁, ha₁, hb₁, hab₁⟩ := IsSEquivalence.quotient_mk_le_mk_iff.mp h₁₂
    obtain ⟨b₂, a₂, hb₂, ha₂, hba₂⟩ := IsSEquivalence.quotient_mk_le_mk_iff.mp h₂₁
    have hab_rel : Θ a₁ b₁ := IsSEquivalence.antisymm_rel hab₁ hba₂
      (Θ.trans' (Θ.symm' ha₁) ha₂) (Θ.trans' (Θ.symm' hb₁) hb₂)
    exact Quotient.sound (Θ.trans' ha₁ (Θ.trans' hab_rel (Θ.symm' hb₁)))

end SEquivQuotientSection

/-! ### Concrete positive and negative separation witnesses -/

section SeparationWitnesses

/-- Positive witness: `Prod.fst : Bool × Bool → Bool` is strongly monotone. -/
theorem isStronglyMonotone_prodFst_bool :
    IsStronglyMonotone (Prod.fst : Bool × Bool → Bool) :=
  isStronglyMonotone_prodFst

/-- Positive $S$-equivalence witness: `Setoid.ker (Prod.fst : Bool × Bool → Bool)` is an
$S$-equivalence on `Bool × Bool`. -/
theorem isSEquivalence_ker_prodFst_bool :
    IsSEquivalence (Setoid.ker (Prod.fst : Bool × Bool → Bool)) :=
  isSEquivalence_ker_prodFst

/-- Separating witness showing that monotonicity does not imply strong monotonicity:
the antichain `{(true, false), (false, true)} ⊆ Bool × Bool` projected via `Prod.fst` to `Bool`
is monotone yet not strongly monotone. -/
theorem exists_monotone_not_isStronglyMonotone :
    ∃ f : {x : Bool × Bool // x = (true, false) ∨ x = (false, true)} → Bool,
      Monotone f ∧ ¬ IsStronglyMonotone f := by
  refine ⟨fun x ↦ x.val.1, fun _ _ hxy ↦ hxy.1, fun hf ↦ ?_⟩
  let a : {x : Bool × Bool // x = (true, false) ∨ x = (false, true)} :=
    ⟨(false, true), Or.inr rfl⟩
  let b : {x : Bool × Bool // x = (true, false) ∨ x = (false, true)} :=
    ⟨(true, false), Or.inl rfl⟩
  obtain ⟨a', b', ha', hb', hab'⟩ := hf.exists_le (a := a) (b := b) (by decide)
  rcases a'.property with ha_eq | ha_eq
  · have htf : true = false := (congrArg Prod.fst ha_eq).symm.trans ha'
    cases htf
  · rcases b'.property with hb_eq | hb_eq
    · have ha_snd : a'.val.2 = true := congrArg Prod.snd ha_eq
      have hb_snd : b'.val.2 = false := congrArg Prod.snd hb_eq
      have hle_snd : a'.val.2 ≤ b'.val.2 := hab'.2
      rw [ha_snd, hb_snd] at hle_snd
      exact absurd hle_snd (by decide)
    · have hft : false = true := (congrArg Prod.fst hb_eq).symm.trans hb'
      cases hft

/-- Equivalence relation on `Fin 3` collapsing $\{0, 2\}$ into a single class while leaving
$1$ isolated. -/
@[expose]
def collapseZeroTwoSetoid : Setoid (Fin 3) where
  r a b := a = b ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro a b (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        exacts [Or.inl rfl, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inr (Or.inl ⟨rfl, rfl⟩)]
      trans := by
        rintro a b c (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hbc
        · exact hbc
        · rcases hbc with rfl | ⟨h0, _⟩ | ⟨_, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · cases h0
          · exact Or.inl rfl
        · rcases hbc with rfl | ⟨_, rfl⟩ | ⟨h2, _⟩
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inl rfl
          · cases h2 }

/-- Definitional unfolding of `PaperLib.Order.collapseZeroTwoSetoid`. -/
theorem collapseZeroTwoSetoid_def (a b : Fin 3) :
    collapseZeroTwoSetoid.r a b = (a = b ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) :=
  rfl

/-- Relational characterization of `PaperLib.Order.collapseZeroTwoSetoid`. -/
@[grind =]
theorem collapseZeroTwoSetoid_iff {a b : Fin 3} :
    collapseZeroTwoSetoid a b ↔ a = b ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) :=
  Iff.rfl

/-- Decidability of `PaperLib.Order.collapseZeroTwoSetoid`. -/
instance instDecidableRelCollapseZeroTwoSetoid : DecidableRel collapseZeroTwoSetoid.r :=
  fun a b ↦ inferInstanceAs (Decidable (a = b ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)))

/-- Negative $S$-equivalence witness: collapsing $\{0, 2\}$ in `Fin 3` violates antisymmetry of
the lifted quotient relation and therefore is not an $S$-equivalence. -/
theorem not_isSEquivalence_collapseZeroTwoSetoid :
    ¬ IsSEquivalence collapseZeroTwoSetoid := by
  intro h
  have h01 : collapseZeroTwoSetoid 0 1 :=
    h.antisymm_rel (a := (0 : Fin 3)) (a' := 2) (b := 1) (b' := 1)
      (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inl rfl)
  simp only [collapseZeroTwoSetoid_iff] at h01
  revert h01
  decide

end SeparationWitnesses

end PaperLib.Order
