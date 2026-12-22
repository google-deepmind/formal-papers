module

public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.Preorder.Finite

import Mathlib.Data.Finset.Fold
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Foulis–Bennett Effect Algebras: Order, Cancellation, Sharp Elements, and Homomorphisms

An *effect algebra* $(E, 0, 1, \oplus)$ in the sense of Foulis and Bennett (1994) consists of a
set $E$ with distinguished bounds $0, 1 \in E$ and a commutative, associative partial binary
addition $\oplus$ satisfying orthosupplementation ($\forall p, \exists! q,\, p \oplus q = 1$)
and the zero-unit law ($1 \perp p \implies p = 0$).

This module develops the foundational theory of effect algebras:
- `PaperLib.EffectAlgebra`: typeclass extending `PartialOrder E`, `Zero E`, and `One E` with
  partial addition `padd : E → E → Option E`, together with `PaperLib.EffectAlgebra.ofPadd`
  constructing a full `EffectAlgebra` (including the induced partial order) from the four
  Foulis–Bennett axioms.
- `PaperLib.EffectAlgebra.Orthogonal`, `PaperLib.EffectAlgebra.oadd`,
  `PaperLib.EffectAlgebra.orthCompl`: orthogonality, totalized partial sum (always guarded by
  `Orthogonal`), and unique orthosupplementation, with involution, order-reversal, boundedness
  (`0 ≤ p ≤ 1`), and cancellation laws.
- `PaperLib.EffectAlgebra.IsSharp`, `PaperLib.EffectAlgebra.sharpElements`: sharp elements
  ($a \wedge a' = 0$).
- `PaperLib.EffectAlgebra.paddNSMul`, `PaperLib.EffectAlgebra.isotropicIndex`,
  `PaperLib.EffectAlgebra.natIsotropicIndex`: iterated partial multiples $n \cdot x$ and isotropic
  index $\mathrm{i}(x) \in \mathbb{N}_\infty$.
- `PaperLib.EffectAlgebra.IsEffectAtom`, `PaperLib.EffectAlgebra.IsEffectAtomic`: atoms (minimal
  elements of $E \setminus \{0\}$) and atomicity.
- `PaperLib.EffectAlgebra.optPadd`, `PaperLib.EffectAlgebra.finsetOrthSum`,
  `PaperLib.EffectAlgebra.finsuppOrthSum`: commutative-monoidal partial summation over finite sets
  and finitely supported multiplicities.
- `PaperLib.EffectAlgebra.EffectAlgHom`, `PaperLib.EffectAlgebra.EffectAlgIso`: bundled morphisms
  and isomorphisms of effect algebras.

## Main declarations

- `PaperLib.EffectAlgebra`, `PaperLib.EffectAlgebra.ofPadd`, `PaperLib.EffectAlgebra.ext_inst`
- `PaperLib.EffectAlgebra.Orthogonal`, `PaperLib.EffectAlgebra.oadd`,
  `PaperLib.EffectAlgebra.orthCompl`, `PaperLib.EffectAlgebra.le_iff_exists_oadd`,
  `PaperLib.EffectAlgebra.padd_cancel_left`, `PaperLib.EffectAlgebra.le_of_padd_le_padd`
- `PaperLib.EffectAlgebra.IsSharp`, `PaperLib.EffectAlgebra.sharpElements`,
  `PaperLib.EffectAlgebra.paddNSMul`, `PaperLib.EffectAlgebra.isotropicIndex`,
  `PaperLib.EffectAlgebra.natIsotropicIndex`
- `PaperLib.EffectAlgebra.IsEffectAtom`, `PaperLib.EffectAlgebra.IsEffectAtomic`,
  `PaperLib.EffectAlgebra.optPadd`, `PaperLib.EffectAlgebra.finsetOrthSum`,
  `PaperLib.EffectAlgebra.finsuppOrthSum`
- `PaperLib.EffectAlgebra.EffectAlgHom`, `PaperLib.EffectAlgebra.EffectAlgIso`

## References

* Grzegorz Binczak, Joanna Kaleta, Andrzej Zembrzuski, *Joins and meets in effect algebras*,
  arXiv:2107.14141 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-- An effect algebra `(E, 0, 1, ⊕)` in the sense of Foulis and Bennett (1994), represented via
a partial binary addition `padd : E → E → Option E` inducing the partial order `≤`. -/
class EffectAlgebra (E : Type*) where
  /-- Underlying `PartialOrder` structure. -/
  toPartialOrder : PartialOrder E := by infer_instance
  /-- Underlying `Zero` structure. -/
  toZero : Zero E := by infer_instance
  /-- Underlying `One` structure. -/
  toOne : One E := by infer_instance
  /-- Partial orthogonal addition `p ⊕ q`, returning `none` when `p` and `q` are not orthogonal. -/
  padd : E → E → Option E
  /-- Commutative law: `p ⊕ q = q ⊕ p` as partial operations. -/
  padd_comm : ∀ p q : E, padd p q = padd q p
  /-- Associative law: `p ⊕ (q ⊕ r) = (p ⊕ q) ⊕ r` as partial operations. -/
  padd_assoc : ∀ p q r : E, (padd q r).bind (padd p) = (padd p q).bind fun s ↦ padd s r
  /-- Orthosupplementation law: every `p` has a unique `q` with `p ⊕ q = some 1`. -/
  existsUnique_padd_eq_one : ∀ p : E,
    ∃! q : E, padd p q = some (@OfNat.ofNat E 1 (@One.toOfNat1 E toOne))
  /-- Zero-unit law: if `1 ⊕ p` is defined, then `p = 0`. -/
  eq_zero_of_padd_one : ∀ {p : E},
    (padd (@OfNat.ofNat E 1 (@One.toOfNat1 E toOne)) p).isSome →
      p = @OfNat.ofNat E 0 (@Zero.toOfNat0 E toZero)
  /-- Induced partial order characterization: `p ≤ q ↔ ∃ r, p ⊕ r = some q`. -/
  le_iff_exists_padd : ∀ {p q : E},
    @LE.le E toPartialOrder.toLE p q ↔ ∃ r : E, padd p r = some q

/-- Underlying `PartialOrder` of an `EffectAlgebra` (scoped to `PaperLib`). -/
@[expose, instance_reducible] def EffectAlgebra.instPartialOrder
    {E : Type*} [h : EffectAlgebra E] : PartialOrder E :=
  h.toPartialOrder

scoped[PaperLib] attribute [instance 100] EffectAlgebra.instPartialOrder

/-- Underlying `Zero` of an `EffectAlgebra` (scoped to `PaperLib`). -/
@[expose, instance_reducible] def EffectAlgebra.instZero
    {E : Type*} [h : EffectAlgebra E] : Zero E :=
  h.toZero

scoped[PaperLib] attribute [instance 100] EffectAlgebra.instZero

/-- Underlying `One` of an `EffectAlgebra` (scoped to `PaperLib`). -/
@[expose, instance_reducible] def EffectAlgebra.instOne
    {E : Type*} [h : EffectAlgebra E] : One E :=
  h.toOne

scoped[PaperLib] attribute [instance 100] EffectAlgebra.instOne

namespace EffectAlgebra

section Ext
/-- Two `EffectAlgebra` instances on the same carrier `E` with the same `0`, `1`, and `padd`
are equal. -/
@[ext]
theorem ext_inst {E : Type*} {A B : EffectAlgebra E}
    (h0 : @Zero.zero E A.toZero = @Zero.zero E B.toZero)
    (h1 : @One.one E A.toOne = @One.one E B.toOne)
    (hp : ∀ x y : E, @padd E A x y = @padd E B x y) : A = B := by
  have hle : ∀ x y : E, @LE.le E A.toPartialOrder.toLE x y ↔
      @LE.le E B.toPartialOrder.toLE x y := fun x y ↦ by
    rw [@le_iff_exists_padd E A, @le_iff_exists_padd E B]
    simp only [hp]
  have hpo : A.toPartialOrder = B.toPartialOrder := PartialOrder.ext hle
  cases A with | @mk poA zA oA pA _ _ _ _ _ =>
  cases B with | @mk poB zB oB pB _ _ _ _ _ =>
  dsimp only at h0 h1 hp hpo
  subst hpo
  have hz : zA = zB := by cases zA; cases zB; exact congrArg Zero.mk h0
  have ho : oA = oB := by cases oA; cases oB; exact congrArg One.mk h1
  have hp' : pA = pB := funext₂ hp
  subst hz ho hp'
  rfl
end Ext

section Constructor
variable {E : Type*} [Zero E] [One E]

/-- Construct a full `EffectAlgebra` instance (including the induced `PartialOrder`) directly from
the four Foulis–Bennett axioms on `padd : E → E → Option E`. -/
@[expose, instance_reducible]
def ofPadd (padd : E → E → Option E)
    (hcomm : ∀ p q : E, padd p q = padd q p)
    (hassoc1 : ∀ {p q r qr s : E}, padd q r = some qr → padd p qr = some s →
      ∃ pq, padd p q = some pq ∧ padd pq r = some s)
    (hsupp : ∀ p : E, ∃! q : E, padd p q = some (1 : E))
    (hzu : ∀ {p : E}, (padd (1 : E) p).isSome → p = 0) :
    EffectAlgebra E :=
  have hassoc : ∀ p q r : E, (padd q r).bind (padd p) = (padd p q).bind fun s ↦ padd s r := by
    intro p q r
    cases hqr : padd q r with
    | none =>
      cases hpq : padd p q with
      | none => rfl
      | some pq =>
        cases hpqr : padd pq r with
        | none => simp [hpqr]
        | some s =>
          exfalso
          have hqp : padd q p = some pq := by rw [hcomm]; exact hpq
          have hrpq : padd r pq = some s := by rw [hcomm]; exact hpqr
          obtain ⟨rq, hrq', _⟩ := hassoc1 hqp hrpq
          rw [hcomm r q, hqr] at hrq'
          cases hrq'
    | some qr =>
      cases hpqr : padd p qr with
      | none =>
        cases hpq : padd p q with
        | none => simp [hpqr]
        | some pq =>
          cases hpq_r : padd pq r with
          | none => simp [hpqr, hpq_r]
          | some s =>
            exfalso
            have hqp : padd q p = some pq := by rw [hcomm]; exact hpq
            have hrpq : padd r pq = some s := by rw [hcomm]; exact hpq_r
            obtain ⟨rq, hrq', hrqp⟩ := hassoc1 hqp hrpq
            rw [hcomm r q, hqr] at hrq'
            cases hrq' with
            | refl =>
              rw [hcomm qr p, hpqr] at hrqp
              cases hrqp
      | some s =>
        obtain ⟨pq, hpq, hpqr'⟩ := hassoc1 hqr hpqr
        simp [hpq, hpqr', hpqr]
  have h10 : padd (1 : E) 0 = some (1 : E) := by
    obtain ⟨q, hq, _⟩ := hsupp 1
    have hq0 : q = 0 := hzu (by rw [hq]; rfl)
    rwa [← hq0]
  have hzero : ∀ p : E, padd 0 p = some p := by
    intro p
    have h01 : padd 0 1 = some 1 := by rw [hcomm]; exact h10
    obtain ⟨q, hq, _⟩ := hsupp p
    have hbind : (padd p q).bind (padd 0) = (padd 0 p).bind fun s ↦ padd s q := hassoc 0 p q
    rw [hq] at hbind
    dsimp only [Option.bind] at hbind
    rw [h01] at hbind
    cases h0p : padd 0 p with
    | none => rw [h0p] at hbind; cases hbind
    | some s =>
      rw [h0p] at hbind
      dsimp only [Option.bind] at hbind
      obtain ⟨_, _, huniq⟩ := hsupp q
      have hsq : padd q s = some 1 := by rw [hcomm]; exact hbind.symm
      have hpq : padd q p = some 1 := by rw [hcomm]; exact hq
      have hsp : s = p := (huniq s hsq).trans (huniq p hpq).symm
      subst hsp
      rfl
  have hpzero : ∀ p : E, padd p 0 = some p := fun p ↦ by rw [hcomm]; exact hzero p
  { toPartialOrder :=
      { le := fun p q ↦ ∃ r : E, padd p r = some q
        le_refl := fun p ↦ ⟨0, hpzero p⟩
        le_trans := fun p q s ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ ↦ by
          have hbind := hassoc p r₁ r₂
          rw [h₁] at hbind
          dsimp only [Option.bind] at hbind
          rw [h₂] at hbind
          cases hr : padd r₁ r₂ with
          | none => rw [hr] at hbind; cases hbind
          | some r =>
            rw [hr] at hbind
            dsimp only [Option.bind] at hbind
            exact ⟨r, hbind⟩
        le_antisymm := fun p q ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ ↦ by
          have hbind := hassoc p r₁ r₂
          rw [h₁] at hbind
          dsimp only [Option.bind] at hbind
          rw [h₂] at hbind
          cases hr : padd r₁ r₂ with
          | none => rw [hr] at hbind; cases hbind
          | some r =>
            rw [hr] at hbind
            dsimp only [Option.bind] at hbind
            obtain ⟨q', hq', _⟩ := hsupp p
            have hq'p : padd q' p = some 1 := by rw [hcomm]; exact hq'
            have hbind2 := hassoc q' p r
            rw [hbind] at hbind2
            dsimp only [Option.bind] at hbind2
            rw [hq'p] at hbind2
            dsimp only [Option.bind] at hbind2
            have hr0 : r = 0 := hzu (by rw [← hbind2]; rfl)
            subst hr0
            have hbind3 := hassoc 1 r₁ r₂
            rw [hr] at hbind3
            dsimp only [Option.bind] at hbind3
            rw [h10] at hbind3
            cases h1r1 : padd 1 r₁ with
            | none => rw [h1r1] at hbind3; cases hbind3
            | some s =>
              have hr10 : r₁ = 0 := hzu (by rw [h1r1]; rfl)
              subst hr10
              rw [hpzero] at h₁
              exact Option.some.inj h₁ }
    toZero := inferInstance
    toOne := inferInstance
    padd := padd
    padd_comm := hcomm
    padd_assoc := hassoc
    existsUnique_padd_eq_one := hsupp
    eq_zero_of_padd_one := hzu
    le_iff_exists_padd := Iff.rfl }

end Constructor

section Core
variable {E : Type*} [EffectAlgebra E]

/-- Two elements `p` and `q` of an effect algebra are *orthogonal* (`Orthogonal p q`) if their
partial sum `padd p q` is defined (`(padd p q).isSome`). -/
@[expose] def Orthogonal (p q : E) : Prop := (padd p q).isSome

/-- Definitional unfolding of `EffectAlgebra.Orthogonal`. -/
lemma orthogonal_def (p q : E) : Orthogonal p q = (padd p q).isSome := rfl

/-- Characterization of `Orthogonal p q` as existence of a sum `padd p q = some s`. -/
lemma orthogonal_iff_exists {p q : E} : Orthogonal p q ↔ ∃ s : E, padd p q = some s :=
  Option.isSome_iff_exists

/-- Totalized orthogonal sum `oadd p q`, equal to the unique value `s` whenever `padd p q = some s`
and defaulting to `0` otherwise. Always guard uses of `oadd` with `Orthogonal p q`. -/
@[expose] def oadd (p q : E) : E := (padd p q).getD 0

/-- Definitional unfolding of `EffectAlgebra.oadd`. -/
lemma oadd_def (p q : E) : oadd p q = (padd p q).getD 0 := rfl

/-- When `h : Orthogonal p q`, `padd p q = some (oadd p q)`. -/
@[simp, grind =]
lemma padd_eq_some_oadd {p q : E} (h : Orthogonal p q) : padd p q = some (oadd p q) := by
  obtain ⟨s, hs⟩ := orthogonal_iff_exists.mp h
  rw [oadd_def, hs]
  rfl

/-- If `padd p q = some s`, then `Orthogonal p q`. -/
lemma orthogonal_of_padd_eq_some {p q s : E} (h : padd p q = some s) : Orthogonal p q := by
  rw [orthogonal_def, h]; rfl

/-- If `padd p q = some s`, then `oadd p q = s`. -/
lemma oadd_eq_of_padd_eq_some {p q s : E} (h : padd p q = some s) : oadd p q = s := by
  rw [oadd_def, h]; rfl

/-- Equivalence `oadd p q = s ↔ padd p q = some s` when `h : Orthogonal p q`. -/
lemma oadd_eq_iff {p q s : E} (h : Orthogonal p q) : oadd p q = s ↔ padd p q = some s := by
  constructor
  · intro h1; rw [← h1]; exact padd_eq_some_oadd h
  · exact oadd_eq_of_padd_eq_some

/-- Symmetry of orthogonality in an effect algebra. -/
@[symm]
theorem Orthogonal.symm {p q : E} (h : Orthogonal p q) : Orthogonal q p := by
  rwa [orthogonal_def, padd_comm]

/-- Symmetric equivalence for orthogonality. -/
theorem orthogonal_comm {p q : E} : Orthogonal p q ↔ Orthogonal q p :=
  ⟨Orthogonal.symm, Orthogonal.symm⟩

/-- Symmetry typeclass instance for `EffectAlgebra.Orthogonal`. -/
instance instSymmOrthogonal : Std.Symm (Orthogonal (E := E)) := ⟨fun _ _ ↦ Orthogonal.symm⟩

/-- Commutativity of `oadd` (holds unconditionally, and in particular on orthogonal pairs). -/
theorem oadd_comm (p q : E) : oadd p q = oadd q p := by
  rw [oadd_def, padd_comm, ← oadd_def]

/-- Order characterization via `Orthogonal` and `oadd`:
`p ≤ q ↔ ∃ r, Orthogonal p r ∧ oadd p r = q`. -/
theorem le_iff_exists_oadd {p q : E} :
    p ≤ q ↔ ∃ r : E, Orthogonal p r ∧ oadd p r = q := by
  rw [le_iff_exists_padd]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, orthogonal_of_padd_eq_some hr, oadd_eq_of_padd_eq_some hr⟩,
    fun ⟨r, hr, heq⟩ ↦ ⟨r, heq ▸ padd_eq_some_oadd hr⟩⟩

/-- Every `p ≤ q` satisfies `padd p r = some q` for some `r`. -/
lemma exists_padd_of_le {p q : E} (h : p ≤ q) : ∃ r : E, padd p r = some q :=
  le_iff_exists_padd.mp h

/-- If `padd p q = some s`, then `p ≤ s`. -/
theorem le_of_padd_eq_some {p q s : E} (h : padd p q = some s) : p ≤ s :=
  le_iff_exists_padd.mpr ⟨q, h⟩

/-- Left summand bound `p ≤ oadd p q` whenever `Orthogonal p q`. -/
theorem le_oadd_left {p q : E} (h : Orthogonal p q) : p ≤ oadd p q :=
  le_of_padd_eq_some (padd_eq_some_oadd h)

/-- Right summand bound `q ≤ oadd p q` whenever `Orthogonal p q`. -/
theorem le_oadd_right {p q : E} (h : Orthogonal p q) : q ≤ oadd p q := by
  rw [oadd_comm]
  exact le_oadd_left h.symm

/-- Associativity of `Orthogonal` and `oadd` (right-to-left). -/
theorem orthogonal_assoc_left {p q r : E} (hqr : Orthogonal q r) (hp : Orthogonal p (oadd q r)) :
    Orthogonal p q ∧ Orthogonal (oadd p q) r ∧ oadd p (oadd q r) = oadd (oadd p q) r := by
  have h := padd_assoc p q r
  rw [padd_eq_some_oadd hqr] at h
  dsimp only [Option.bind] at h
  rw [padd_eq_some_oadd hp] at h
  cases hpq : padd p q with
  | none => rw [hpq] at h; cases h
  | some pq =>
    rw [hpq] at h
    dsimp only [Option.bind] at h
    have hpqo : Orthogonal p q := orthogonal_of_padd_eq_some hpq
    have hpq_eq : pq = oadd p q := (oadd_eq_of_padd_eq_some hpq).symm
    subst hpq_eq
    have hpqr : Orthogonal (oadd p q) r := orthogonal_of_padd_eq_some h.symm
    exact ⟨hpqo, hpqr, (oadd_eq_of_padd_eq_some h.symm).symm⟩

/-- Associativity of `Orthogonal` and `oadd` (left-to-right). -/
theorem orthogonal_assoc_right {p q r : E} (hpq : Orthogonal p q) (hr : Orthogonal (oadd p q) r) :
    Orthogonal q r ∧ Orthogonal p (oadd q r) ∧ oadd (oadd p q) r = oadd p (oadd q r) := by
  have h := (padd_assoc p q r).symm
  rw [padd_eq_some_oadd hpq] at h
  dsimp only [Option.bind] at h
  rw [padd_eq_some_oadd hr] at h
  cases hqr : padd q r with
  | none => rw [hqr] at h; cases h
  | some qr =>
    rw [hqr] at h
    dsimp only [Option.bind] at h
    have hqro : Orthogonal q r := orthogonal_of_padd_eq_some hqr
    have hqr_eq : qr = oadd q r := (oadd_eq_of_padd_eq_some hqr).symm
    subst hqr_eq
    have hpqr : Orthogonal p (oadd q r) := orthogonal_of_padd_eq_some h.symm
    exact ⟨hqro, hpqr, (oadd_eq_of_padd_eq_some h.symm).symm⟩

/-- The unique orthosupplement `p'` of `p` satisfying `padd p p' = some 1`. -/
@[expose] noncomputable def orthCompl (p : E) : E := (existsUnique_padd_eq_one p).choose

/-- `padd p (orthCompl p) = some 1`. -/
@[simp, grind =]
theorem padd_orthCompl (p : E) : padd p (orthCompl p) = some (1 : E) :=
  (existsUnique_padd_eq_one p).choose_spec.1

/-- `padd (orthCompl p) p = some 1`. -/
@[simp, grind =]
theorem orthCompl_padd (p : E) : padd (orthCompl p) p = some (1 : E) := by
  rw [padd_comm]; exact padd_orthCompl p

/-- Uniqueness of the orthosupplement: if `padd p q = some 1`, then `q = orthCompl p`. -/
theorem eq_orthCompl_of_padd_eq_one {p q : E} (h : padd p q = some (1 : E)) : q = orthCompl p :=
  (existsUnique_padd_eq_one p).choose_spec.2 q h

/-- Every element is orthogonal to its orthosupplement. -/
theorem orthogonal_orthCompl (p : E) : Orthogonal p (orthCompl p) :=
  orthogonal_of_padd_eq_some (padd_orthCompl p)

/-- Every orthosupplement is orthogonal to the original element. -/
theorem orthCompl_orthogonal (p : E) : Orthogonal (orthCompl p) p :=
  (orthogonal_orthCompl p).symm

/-- `oadd p (orthCompl p) = 1`. -/
@[simp, grind =]
theorem oadd_orthCompl (p : E) : oadd p (orthCompl p) = 1 :=
  oadd_eq_of_padd_eq_some (padd_orthCompl p)

/-- `oadd (orthCompl p) p = 1`. -/
@[simp, grind =]
theorem orthCompl_oadd (p : E) : oadd (orthCompl p) p = 1 :=
  oadd_eq_of_padd_eq_some (orthCompl_padd p)

/-- `padd 1 0 = some 1`. -/
@[grind =]
theorem one_padd_zero : padd (1 : E) 0 = some (1 : E) := by
  have h := padd_orthCompl (1 : E)
  have hz : orthCompl (1 : E) = 0 := eq_zero_of_padd_one (orthogonal_orthCompl 1)
  rwa [hz] at h

/-- `orthCompl 1 = 0`. -/
@[simp, grind =]
theorem orthCompl_one : orthCompl (1 : E) = 0 :=
  (eq_orthCompl_of_padd_eq_one one_padd_zero).symm

/-- `padd 0 1 = some 1`. -/
@[grind =]
theorem zero_padd_one : padd (0 : E) 1 = some (1 : E) := by
  rw [padd_comm]; exact one_padd_zero

/-- `orthCompl 0 = 1`. -/
@[simp, grind =]
theorem orthCompl_zero : orthCompl (0 : E) = 1 :=
  (eq_orthCompl_of_padd_eq_one zero_padd_one).symm

/-- `padd 0 p = some p` for every `p : E`. -/
@[simp, grind =]
theorem zero_padd (p : E) : padd (0 : E) p = some p := by
  have hbind := padd_assoc (0 : E) p (orthCompl p)
  rw [padd_orthCompl] at hbind
  dsimp only [Option.bind] at hbind
  rw [zero_padd_one] at hbind
  cases h0p : padd 0 p with
  | none => rw [h0p] at hbind; cases hbind
  | some s =>
    rw [h0p] at hbind
    dsimp only [Option.bind] at hbind
    have hs : padd (orthCompl p) s = some 1 := by rw [padd_comm]; exact hbind.symm
    have heq : s = p := (eq_orthCompl_of_padd_eq_one hs).trans
      (eq_orthCompl_of_padd_eq_one (orthCompl_padd p)).symm
    subst heq
    rfl

/-- `padd p 0 = some p` for every `p : E`. -/
@[simp, grind =]
theorem padd_zero (p : E) : padd p 0 = some p := by
  rw [padd_comm]; exact zero_padd p

/-- Every element is orthogonal to `0` on the left. -/
theorem orthogonal_zero_left (p : E) : Orthogonal 0 p :=
  orthogonal_of_padd_eq_some (zero_padd p)

/-- Every element is orthogonal to `0` on the right. -/
theorem orthogonal_zero_right (p : E) : Orthogonal p 0 :=
  orthogonal_of_padd_eq_some (padd_zero p)

/-- `oadd 0 p = p`. -/
@[simp, grind =]
theorem oadd_zero_left (p : E) : oadd 0 p = p :=
  oadd_eq_of_padd_eq_some (zero_padd p)

/-- `oadd p 0 = p`. -/
@[simp, grind =]
theorem oadd_zero_right (p : E) : oadd p 0 = p :=
  oadd_eq_of_padd_eq_some (padd_zero p)

/-- `0 ≤ p` for every `p : E`. -/
@[simp]
theorem zero_le (p : E) : (0 : E) ≤ p :=
  le_of_padd_eq_some (zero_padd p)

/-- `p ≤ 1` for every `p : E`. -/
@[simp]
theorem le_one (p : E) : p ≤ (1 : E) :=
  le_of_padd_eq_some (padd_orthCompl p)

/-- Characterization of `p ≤ 0` as `p = 0`. -/
@[simp]
theorem le_zero_iff {p : E} : p ≤ 0 ↔ p = 0 :=
  ⟨fun h ↦ le_antisymm h (zero_le p), fun h ↦ h ▸ le_rfl⟩

/-- Characterization of `1 ≤ p` as `p = 1`. -/
@[simp]
theorem one_le_iff {p : E} : 1 ≤ p ↔ p = 1 :=
  ⟨fun h ↦ le_antisymm (le_one p) h, fun h ↦ h ▸ le_rfl⟩

/-- Double orthosupplementation involution: `(p')' = p`. -/
@[simp, grind =]
theorem orthCompl_orthCompl (p : E) : orthCompl (orthCompl p) = p :=
  (eq_orthCompl_of_padd_eq_one (orthCompl_padd p)).symm

/-- Injectivity of `orthCompl`. -/
theorem orthCompl_injective : Function.Injective (orthCompl (E := E)) :=
  Function.LeftInverse.injective orthCompl_orthCompl

/-- Injectivity equivalence for `orthCompl`. -/
@[simp, grind =]
theorem orthCompl_inj {p q : E} : orthCompl p = orthCompl q ↔ p = q :=
  orthCompl_injective.eq_iff

/-- Symmetry of orthosupplement equality: `orthCompl p = q ↔ p = orthCompl q`. -/
theorem orthCompl_eq_iff_eq_orthCompl {p q : E} : orthCompl p = q ↔ p = orthCompl q :=
  ⟨fun h ↦ by rw [← h, orthCompl_orthCompl], fun h ↦ by rw [h, orthCompl_orthCompl]⟩

/-- Characterization of `orthCompl p = 1` as `p = 0`. -/
@[simp, grind =]
theorem orthCompl_eq_one_iff {p : E} : orthCompl p = 1 ↔ p = 0 := by
  rw [← orthCompl_zero, orthCompl_inj]

/-- Characterization of `orthCompl p = 0` as `p = 1`. -/
@[simp, grind =]
theorem orthCompl_eq_zero_iff {p : E} : orthCompl p = 0 ↔ p = 1 := by
  rw [← orthCompl_one, orthCompl_inj]

/-- Orthosupplementation reverses the partial order: `p ≤ q → q' ≤ p'`. -/
theorem orthCompl_anti {p q : E} (h : p ≤ q) : orthCompl q ≤ orthCompl p := by
  obtain ⟨r, hr⟩ := exists_padd_of_le h
  have h1 : padd q (orthCompl q) = some 1 := padd_orthCompl q
  have hbind := padd_assoc p r (orthCompl q)
  rw [hr] at hbind
  dsimp only [Option.bind] at hbind
  rw [h1] at hbind
  cases hrq : padd r (orthCompl q) with
  | none => rw [hrq] at hbind; cases hbind
  | some s =>
    rw [hrq] at hbind
    dsimp only [Option.bind] at hbind
    have hs : s = orthCompl p := eq_orthCompl_of_padd_eq_one hbind
    rw [hs, padd_comm] at hrq
    exact le_of_padd_eq_some hrq

/-- Order-reversing equivalence: `p' ≤ q' ↔ q ≤ p`. -/
@[simp, grind =]
theorem orthCompl_le_orthCompl_iff {p q : E} : orthCompl p ≤ orthCompl q ↔ q ≤ p :=
  ⟨fun h ↦ by simpa only [orthCompl_orthCompl] using orthCompl_anti h, orthCompl_anti⟩

/-- Totalized associative-commutative monoid product on `Option E` extending partial addition:
`optPadd (some p) (some q) = padd p q`, and `none` propagates. -/
@[expose] def optPadd (a b : Option E) : Option E :=
  a.bind fun p ↦ b.bind fun q ↦ padd p q

@[simp, grind =]
lemma optPadd_none_left (b : Option E) : optPadd (none : Option E) b = none := rfl

@[simp, grind =]
lemma optPadd_none_right (a : Option E) : optPadd a (none : Option E) = none := by
  cases a <;> rfl

@[simp, grind =]
lemma optPadd_some (p q : E) : optPadd (some p) (some q) = padd p q := rfl

/-- Commutativity of `optPadd`. -/
theorem optPadd_comm (a b : Option E) : optPadd a b = optPadd b a := by
  cases a <;> cases b <;> simp [padd_comm]

/-- Associativity of `optPadd`. -/
theorem optPadd_assoc (a b c : Option E) :
    optPadd (optPadd a b) c = optPadd a (optPadd b c) := by
  cases a with
  | none => rfl
  | some p =>
    cases b with
    | none => rfl
    | some q =>
      cases c with
      | none => simp
      | some r =>
        change (padd p q).bind (fun s ↦ padd s r) = (padd q r).bind (padd p)
        exact (padd_assoc p q r).symm

/-- Left identity `optPadd (some 0) a = a`. -/
@[simp, grind =]
theorem some_zero_optPadd (a : Option E) : optPadd (some (0 : E)) a = a := by
  cases a <;> simp

/-- Right identity `optPadd a (some 0) = a`. -/
@[simp, grind =]
theorem optPadd_some_zero (a : Option E) : optPadd a (some (0 : E)) = a := by
  cases a <;> simp

instance : Std.Commutative (optPadd (E := E)) := ⟨optPadd_comm⟩

instance : Std.Associative (optPadd (E := E)) := ⟨optPadd_assoc⟩

private theorem some_eq_of_optPadd_eq_some {a b : Option E} {s : E}
    (h : optPadd a b = some s) : ∃ x y : E, a = some x ∧ b = some y ∧ padd x y = some s := by
  cases a with
  | none => simp at h
  | some x =>
    cases b with
    | none => simp at h
    | some y => exact ⟨x, y, rfl, rfl, h⟩

/-- Orthogonality coincides with lying below the orthosupplement: `q ⊥ p ↔ q ≤ p'`. -/
theorem orthogonal_iff_le_orthCompl {q p : E} : Orthogonal q p ↔ q ≤ orthCompl p := by
  constructor
  · intro hqp
    obtain ⟨s, hs⟩ := orthogonal_iff_exists.mp hqp
    have htot : optPadd (optPadd (some q) (some p)) (some (orthCompl s)) = some (1 : E) := by
      simp [hs]
    rw [optPadd_assoc, optPadd_comm (some q)] at htot
    obtain ⟨t, _, ht, hq, htq⟩ := some_eq_of_optPadd_eq_some htot
    obtain rfl := Option.some.inj hq
    have ht' : t = orthCompl q := eq_orthCompl_of_padd_eq_one (by rw [padd_comm]; exact htq)
    subst ht'
    have htp : padd p (orthCompl s) = some (orthCompl q) := by simpa [optPadd_some] using ht
    exact orthCompl_le_orthCompl_iff.mp
      (by rw [orthCompl_orthCompl]; exact le_of_padd_eq_some htp)
  · intro hqp
    obtain ⟨r, hr⟩ := exists_padd_of_le hqp
    have htot : optPadd (optPadd (some q) (some r)) (some p) = some (1 : E) := by
      simp [hr]
    rw [optPadd_assoc, optPadd_comm (some r) (some p), ← optPadd_assoc] at htot
    obtain ⟨_, _, hqp', _, _⟩ := some_eq_of_optPadd_eq_some htot
    exact orthogonal_of_padd_eq_some hqp'

/-- Characterization of `Orthogonal 1 p` as `p = 0`. -/
@[simp, grind =]
theorem orthogonal_one_left_iff {p : E} : Orthogonal 1 p ↔ p = 0 :=
  ⟨eq_zero_of_padd_one, fun h ↦ h ▸ orthogonal_zero_right 1⟩

/-- Characterization of `Orthogonal p 1` as `p = 0`. -/
@[simp, grind =]
theorem orthogonal_one_right_iff {p : E} : Orthogonal p 1 ↔ p = 0 := by
  rw [orthogonal_comm, orthogonal_one_left_iff]

/-- If `p' ≤ p` and `Orthogonal p q`, then `Orthogonal p' q`. -/
theorem Orthogonal.mono_left {p p' q : E} (hp : p' ≤ p) (h : Orthogonal p q) :
    Orthogonal p' q :=
  orthogonal_iff_le_orthCompl.mpr (hp.trans (orthogonal_iff_le_orthCompl.mp h))

/-- If `q' ≤ q` and `Orthogonal p q`, then `Orthogonal p q'`. -/
theorem Orthogonal.mono_right {p q q' : E} (hq : q' ≤ q) (h : Orthogonal p q) :
    Orthogonal p q' :=
  (h.symm.mono_left hq).symm

/-- Cancellation law for partial inequality: if `p ⊕ q ≤ r ⊕ q`, then `p ≤ r`. -/
theorem le_of_padd_le_padd {p q r s t : E}
    (hpq : padd p q = some s) (hrq : padd r q = some t) (hle : s ≤ t) : p ≤ r := by
  obtain ⟨d, hd⟩ := exists_padd_of_le hle
  have h1 : optPadd (optPadd (some p) (some q)) (optPadd (some d) (some (orthCompl t))) =
      some (1 : E) := by
    rw [← optPadd_assoc, optPadd_some, hpq, optPadd_some, hd, optPadd_some, padd_orthCompl]
  have h2 : optPadd (some r) (optPadd (some q) (some (orthCompl t))) = some (1 : E) := by
    rw [← optPadd_assoc, optPadd_some, hrq, optPadd_some, padd_orthCompl]
  have h1' : optPadd (optPadd (some p) (some d)) (optPadd (some q) (some (orthCompl t))) =
      some (1 : E) := by
    have hac : optPadd (optPadd (some p) (some d)) (optPadd (some q) (some (orthCompl t))) =
        optPadd (optPadd (some p) (some q)) (optPadd (some d) (some (orthCompl t))) := by ac_rfl
    exact hac.trans h1
  obtain ⟨pd, u, hpd, hu, hpdu⟩ := some_eq_of_optPadd_eq_some h1'
  rw [hu] at h2
  have hru : padd r u = some 1 := h2
  have hpd_eq : pd = r :=
    (eq_orthCompl_of_padd_eq_one (by rw [padd_comm]; exact hpdu)).trans
      (eq_orthCompl_of_padd_eq_one (by rw [padd_comm]; exact hru)).symm
  subst hpd_eq
  exact le_of_padd_eq_some hpd

/-- Cancellation law for `oadd` inequalities: if `p ⊥ q`, `r ⊥ q`, and `oadd p q ≤ oadd r q`,
then `p ≤ r`. -/
theorem le_of_oadd_le_oadd {p q r : E} (hpq : Orthogonal p q) (hrq : Orthogonal r q)
    (hle : oadd p q ≤ oadd r q) : p ≤ r :=
  le_of_padd_le_padd (padd_eq_some_oadd hpq) (padd_eq_some_oadd hrq) hle

/-- Equality cancellation on the right: if `padd p q = some s` and `padd r q = some s`,
then `p = r`. -/
theorem eq_of_padd_eq_right {p q r s : E}
    (hpq : padd p q = some s) (hrq : padd r q = some s) : p = r :=
  le_antisymm (le_of_padd_le_padd hpq hrq le_rfl) (le_of_padd_le_padd hrq hpq le_rfl)

/-- Equality cancellation on the left: if `padd q p = some s`, `padd q r = some s`, then `p = r`. -/
theorem eq_of_padd_eq_left {p q r s : E}
    (hqp : padd q p = some s) (hqr : padd q r = some s) : p = r := by
  rw [padd_comm q p] at hqp
  rw [padd_comm q r] at hqr
  exact eq_of_padd_eq_right hqp hqr

/-- Cancellation law for `oadd` equalities on the right. -/
theorem padd_cancel_right {p q r : E} (hpq : Orthogonal p q) (hrq : Orthogonal r q)
    (heq : oadd p q = oadd r q) : p = r :=
  eq_of_padd_eq_right (padd_eq_some_oadd hpq) (heq ▸ padd_eq_some_oadd hrq)

/-- Cancellation law for `oadd` equalities on the left. -/
theorem padd_cancel_left {p q r : E} (hqp : Orthogonal q p) (hqr : Orthogonal q r)
    (heq : oadd q p = oadd q r) : p = r :=
  eq_of_padd_eq_left (padd_eq_some_oadd hqp) (heq ▸ padd_eq_some_oadd hqr)

/-- Monotonicity of `oadd` in the first argument when the second argument is orthogonal to `q`. -/
theorem oadd_le_oadd_left {p q r : E} (h : p ≤ q) (hqr : Orthogonal q r) :
    oadd p r ≤ oadd q r := by
  obtain ⟨d, hd⟩ := exists_padd_of_le h
  have hpr : Orthogonal p r := hqr.mono_left h
  have hbind : optPadd (optPadd (some p) (some r)) (some d) = some (oadd q r) := by
    rw [optPadd_assoc, optPadd_comm (some r) (some d), ← optPadd_assoc, optPadd_some, hd,
      optPadd_some, padd_eq_some_oadd hqr]
  rw [optPadd_some, padd_eq_some_oadd hpr] at hbind
  exact le_of_padd_eq_some hbind

/-- Monotonicity of `oadd` in both arguments when the upper bounds are orthogonal. -/
theorem oadd_le_oadd {p₁ p₂ q₁ q₂ : E} (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂)
    (horth : Orthogonal p₂ q₂) : oadd p₁ q₁ ≤ oadd p₂ q₂ := by
  have h1 : oadd p₁ q₁ ≤ oadd p₂ q₁ := oadd_le_oadd_left hp (horth.mono_right hq)
  have h2 : oadd p₂ q₁ ≤ oadd p₂ q₂ := by
    rw [oadd_comm p₂ q₁, oadd_comm p₂ q₂]
    exact oadd_le_oadd_left hq horth.symm
  exact h1.trans h2

/-- Relative difference characterization: whenever `p ≤ q`, the element
`orthCompl (oadd p (orthCompl q))` satisfies `padd p _ = some q`. -/
theorem orthCompl_oadd_orthCompl_padd {p q : E} (h : p ≤ q) :
    padd p (orthCompl (oadd p (orthCompl q))) = some q := by
  obtain ⟨r, hr⟩ := exists_padd_of_le h
  have hpqc : Orthogonal p (orthCompl q) := orthogonal_iff_le_orthCompl.mpr
    (by rw [orthCompl_orthCompl]; exact h)
  have htot : optPadd (optPadd (some p) (some r)) (some (orthCompl q)) = some (1 : E) := by
    simp [hr]
  rw [optPadd_assoc, optPadd_comm (some r) (some (orthCompl q)), ← optPadd_assoc,
    optPadd_some, padd_eq_some_oadd hpqc] at htot
  have hr_eq : r = orthCompl (oadd p (orthCompl q)) :=
    eq_orthCompl_of_padd_eq_one htot
  rwa [← hr_eq]

/-- Orthosupplement of a sum: if `padd p q = some s`, then `padd q (orthCompl s) = some p'`. -/
theorem padd_orthCompl_of_padd {p q s : E} (h : padd p q = some s) :
    padd q (orthCompl s) = some (orthCompl p) := by
  have htot : optPadd (optPadd (some p) (some q)) (some (orthCompl s)) = some (1 : E) := by
    simp [h]
  rw [optPadd_assoc] at htot
  obtain ⟨x, u, hx, hu, hxu⟩ := some_eq_of_optPadd_eq_some htot
  obtain rfl := Option.some.inj hx
  have hu' : u = orthCompl p := eq_orthCompl_of_padd_eq_one hxu
  rwa [← hu']

/-! ### Sharp Elements, Isotropic Index, and Atoms -/

/-- An element `a : E` of an effect algebra is *sharp* (`IsSharp a`) if `0` is the greatest lower
bound of `{a, orthCompl a}`, i.e., any `z ≤ a` and `z ≤ orthCompl a` satisfies `z = 0`. -/
@[expose] def IsSharp (a : E) : Prop := IsGLB {a, orthCompl a} (0 : E)

/-- Definitional unfolding of `EffectAlgebra.IsSharp`. -/
lemma isSharp_def (a : E) : IsSharp a = IsGLB {a, orthCompl a} (0 : E) := rfl

/-- Characterization of `IsSharp a`: every lower bound of `a` and `orthCompl a` equals `0`. -/
@[grind =]
theorem isSharp_iff {a : E} : IsSharp a ↔ ∀ z : E, z ≤ a → z ≤ orthCompl a → z = 0 := by
  constructor
  · intro h z hza hzac
    have hz : z ≤ (0 : E) := h.2 fun u hu ↦ by
      rcases Set.mem_insert_iff.mp hu with rfl | hu'
      · exact hza
      · exact Set.mem_singleton_iff.mp hu' ▸ hzac
    exact le_zero_iff.mp hz
  · intro h
    refine ⟨fun u hu ↦ ?_, fun z hz ↦ ?_⟩
    · rcases Set.mem_insert_iff.mp hu with rfl | hu'
      · exact zero_le _
      · rw [Set.mem_singleton_iff.mp hu']; exact zero_le _
    · exact (h z (hz (Set.mem_insert a {orthCompl a}))
        (hz (Set.mem_insert_of_mem a rfl))).le

end Core

section SharpAndAtoms

/-- The subtype `{a : E // IsSharp a}` of sharp elements of `E`. -/
@[expose] def sharpElements (E : Type*) [EffectAlgebra E] : Type _ := {a : E // IsSharp a}

end SharpAndAtoms

section CoreII
variable {E : Type*} [EffectAlgebra E]

/-- `0` is always sharp. -/
theorem isSharp_zero : IsSharp (0 : E) :=
  isSharp_iff.mpr fun _ hz _ ↦ le_zero_iff.mp hz

/-- `1` is always sharp. -/
theorem isSharp_one : IsSharp (1 : E) :=
  isSharp_iff.mpr fun _ _ hzc ↦ by simpa using hzc

/-- Sharpness is preserved by `orthCompl`. -/
theorem isSharp_orthCompl_iff {a : E} : IsSharp (orthCompl a) ↔ IsSharp a := by
  simp only [isSharp_iff, orthCompl_orthCompl]
  exact ⟨fun h z hza hzac ↦ h z hzac hza, fun h z hzac hza ↦ h z hza hzac⟩

/-- Iterated partial multiple `paddNSMul n x : Option E`: `0 · x = some 0` and
`(n + 1) · x = (n · x) ⊕ x`. -/
@[expose] def paddNSMul : ℕ → E → Option E
  | 0, _ => some 0
  | n + 1, x => (paddNSMul n x).bind fun s ↦ padd s x

@[simp, grind =]
lemma paddNSMul_zero (x : E) : paddNSMul 0 x = some 0 := rfl

@[simp, grind =]
lemma paddNSMul_succ (n : ℕ) (x : E) :
    paddNSMul (n + 1) x = (paddNSMul n x).bind fun s ↦ padd s x := rfl

@[grind =]
lemma paddNSMul_one (x : E) : paddNSMul 1 x = some x := by simp [paddNSMul]

/-- Addition law for `paddNSMul`: `(m + n) · x = optPadd (m · x) (n · x)`. -/
theorem paddNSMul_add (m n : ℕ) (x : E) :
    paddNSMul (m + n) x = optPadd (paddNSMul m x) (paddNSMul n x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, paddNSMul_succ, ih, paddNSMul_succ]
    change optPadd (optPadd (paddNSMul m x) (paddNSMul n x)) (some x) =
      optPadd (paddNSMul m x) (optPadd (paddNSMul n x) (some x))
    exact optPadd_assoc _ _ _

/-- Downward monotonicity of definedness of `paddNSMul`: if `(n · x).isSome` and `m ≤ n`, then
`(m · x).isSome`. -/
theorem paddNSMul_isSome_of_le {m n : ℕ} {x : E} (h : (paddNSMul n x).isSome) (hmn : m ≤ n) :
    (paddNSMul m x).isSome := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [paddNSMul_add] at h
  cases hm : paddNSMul m x with
  | none => rw [hm] at h; simp at h
  | some _ => rfl

/-- In a finite effect algebra, for `x ≠ 0`, `paddNSMul N x = none` for some `N : ℕ`. -/
theorem paddNSMul_eq_none_of_finite [Finite E] {x : E} (hx : x ≠ 0) :
    ∃ N : ℕ, paddNSMul N x = none := by
  classical
  have : Fintype E := Fintype.ofFinite E
  by_contra h
  push Not at h
  have hval : ∀ n : ℕ, ∃ y : E, paddNSMul n x = some y := fun n ↦
    Option.isSome_iff_exists.mp (Option.ne_none_iff_isSome.mp (h n))
  let f : Fin (Fintype.card E + 1) → E := fun i ↦ (hval i.val).choose
  have hf_spec : ∀ i : Fin (Fintype.card E + 1), paddNSMul i.val x = some (f i) :=
    fun i ↦ (hval i.val).choose_spec
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm heq.symm ((Nat.lt_or_gt.mp (Fin.val_ne_of_ne hij)).resolve_left hlt)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hlt.le
  have hk_pos : 0 < k := by omega
  have hbind : paddNSMul j.val x = optPadd (paddNSMul i.val x) (paddNSMul k x) := by
    rw [hk, paddNSMul_add]
  rw [hf_spec i, hf_spec j, heq] at hbind
  obtain ⟨_, z, hfi, hkz, hsum⟩ := some_eq_of_optPadd_eq_some hbind.symm
  obtain rfl := Option.some.inj hfi
  have hz0 : z = 0 := by
    have hcomp : optPadd (some (orthCompl (f j))) (optPadd (some (f j)) (some z)) =
        some (1 : E) := by
      rw [optPadd_some, hsum, optPadd_some, orthCompl_padd]
    rw [← optPadd_assoc, optPadd_some, orthCompl_padd, optPadd_some] at hcomp
    exact eq_zero_of_padd_one (orthogonal_of_padd_eq_some hcomp)
  subst hz0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  rw [paddNSMul_succ] at hkz
  cases hm : paddNSMul m x with
  | none => rw [hm] at hkz; cases hkz
  | some w =>
    rw [hm] at hkz
    dsimp only [Option.bind] at hkz
    have hwx0 : x ≤ (0 : E) := (le_of_padd_eq_some (by rw [padd_comm]; exact hkz))
    exact hx (le_zero_iff.mp hwx0)

/-- The *isotropic index* of `x : E` in `ℕ∞`: the supremum of all `n : ℕ` for which `paddNSMul n x`
is defined (`⊤` when `x = 0` or when all finite multiples exist). -/
@[expose] noncomputable def isotropicIndex (x : E) : ℕ∞ :=
  ⨆ n ∈ {n : ℕ | (paddNSMul n x).isSome}, (n : ℕ∞)

/-- `n ≤ isotropicIndex x` whenever `(paddNSMul n x).isSome`. -/
theorem coe_le_isotropicIndex {n : ℕ} {x : E} (h : (paddNSMul n x).isSome) :
    (n : ℕ∞) ≤ isotropicIndex x :=
  le_biSup (fun m : ℕ ↦ (m : ℕ∞)) h

/-- If `paddNSMul n x = none`, then `isotropicIndex x < n` (`isotropicIndex x ≠ ⊤`). -/
theorem isotropicIndex_lt_of_eq_none {n : ℕ} {x : E} (h : paddNSMul n x = none) :
    isotropicIndex x < n := by
  have hle : isotropicIndex x ≤ ((n - 1 : ℕ) : ℕ∞) := by
    refine iSup₂_le fun m hm ↦ ?_
    have hmn : m < n := by
      by_contra hge
      push Not at hge
      have := paddNSMul_isSome_of_le hm hge
      rw [h] at this
      cases this
    exact ENat.natCast_le_natCast.mpr (Nat.le_pred_of_lt hmn)
  cases n with
  | zero => simp at h
  | succ k =>
    refine lt_of_le_of_lt hle ?_
    exact ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self k)

/-- In a finite effect algebra, for `x ≠ 0`, `isotropicIndex x < ⊤`. -/
theorem isotropicIndex_ne_top_of_finite [Finite E] {x : E} (hx : x ≠ 0) :
    isotropicIndex x ≠ ⊤ := by
  obtain ⟨N, hN⟩ := paddNSMul_eq_none_of_finite hx
  exact (isotropicIndex_lt_of_eq_none hN).ne_top

/-- Natural-number isotropic index `natIsotropicIndex x : ℕ` (intended when `isotropicIndex x ≠ ⊤`,
e.g. for nonzero elements of finite effect algebras). -/
@[expose] noncomputable def natIsotropicIndex (x : E) : ℕ := (isotropicIndex x).toNat

/-- For `x ≠ 0` in a finite effect algebra, `(natIsotropicIndex x : ℕ∞) = isotropicIndex x`. -/
@[simp]
theorem coe_natIsotropicIndex [Finite E] {x : E} (hx : x ≠ 0) :
    (natIsotropicIndex x : ℕ∞) = isotropicIndex x :=
  ENat.natCast_toNat (isotropicIndex_ne_top_of_finite hx)

/-- `1 ≤ natIsotropicIndex x` for every `x ≠ 0` in a finite effect algebra. -/
theorem one_le_natIsotropicIndex [Finite E] {x : E} (hx : x ≠ 0) :
    1 ≤ natIsotropicIndex x := by
  have h1 : (1 : ℕ∞) ≤ isotropicIndex x := coe_le_isotropicIndex (by simp [paddNSMul_one])
  rw [← coe_natIsotropicIndex hx] at h1
  exact ENat.natCast_le_natCast.mp h1

/-- `paddNSMul (natIsotropicIndex x) x` is defined for `x ≠ 0` in a finite effect algebra. -/
theorem paddNSMul_natIsotropicIndex_isSome [Finite E] {x : E} (hx : x ≠ 0) :
    (paddNSMul (natIsotropicIndex x) x).isSome := by
  classical
  by_contra hnone
  have hnone' : paddNSMul (natIsotropicIndex x) x = none :=
    Option.not_isSome_iff_eq_none.mp hnone
  have hlt := isotropicIndex_lt_of_eq_none hnone'
  rw [← coe_natIsotropicIndex hx] at hlt
  exact lt_irrefl _ hlt

/-- `paddNSMul (natIsotropicIndex x + 1) x = none` for `x ≠ 0` in a finite effect algebra. -/
theorem paddNSMul_natIsotropicIndex_succ_eq_none [Finite E] {x : E} (hx : x ≠ 0) :
    paddNSMul (natIsotropicIndex x + 1) x = none := by
  by_contra hsome
  have his : (paddNSMul (natIsotropicIndex x + 1) x).isSome :=
    Option.ne_none_iff_isSome.mp hsome
  have hle := coe_le_isotropicIndex his
  rw [← coe_natIsotropicIndex hx] at hle
  have hnat : natIsotropicIndex x + 1 ≤ natIsotropicIndex x := ENat.natCast_le_natCast.mp hle
  omega

/-- An element `a : E` is an *atom* (`IsEffectAtom a`) if it is a minimal element of
`{x : E | x ≠ 0}`: `a ≠ 0` and every `x ≤ a` satisfies `x = 0` or `x = a`. -/
@[expose] def IsEffectAtom (a : E) : Prop := Minimal (· ≠ (0 : E)) a

/-- Definitional unfolding of `EffectAlgebra.IsEffectAtom`. -/
lemma isEffectAtom_def (a : E) : IsEffectAtom a = Minimal (· ≠ (0 : E)) a := rfl

/-- Characterization of `IsEffectAtom a`. -/
@[grind =]
theorem isEffectAtom_iff {a : E} :
    IsEffectAtom a ↔ a ≠ 0 ∧ ∀ x : E, x ≤ a → x = 0 ∨ x = a := by
  constructor
  · intro ⟨ha, hmin⟩
    refine ⟨ha, fun x hxa ↦ ?_⟩
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · exact Or.inr (le_antisymm hxa (hmin hx0 hxa))
  · intro ⟨ha, h⟩
    refine ⟨ha, fun x hx0 hxa ↦ ?_⟩
    rcases h x hxa with rfl | rfl
    · exact absurd rfl hx0
    · exact le_rfl

end CoreII

section AtomicDef

/-- An effect algebra `E` is *atomic* (`IsEffectAtomic E`) if every nonzero element dominates an
atom. -/
@[expose] def IsEffectAtomic (E : Type*) [EffectAlgebra E] : Prop :=
  ∀ x : E, x ≠ 0 → ∃ a : E, IsEffectAtom a ∧ a ≤ x

end AtomicDef

section AtomicAndSums
variable {E : Type*} [EffectAlgebra E]

/-- Every finite effect algebra is atomic. -/
theorem isEffectAtomic_of_finite [Finite E] : IsEffectAtomic E := by
  classical
  have : Fintype E := Fintype.ofFinite E
  intro x hx
  have hne : (Finset.univ.filter fun y : E ↦ y ≠ 0 ∧ y ≤ x).Nonempty :=
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, le_rfl⟩⟩
  obtain ⟨a, ha_mem, ha_min⟩ := Finset.exists_minimal hne
  obtain ⟨ha0, hax⟩ := (Finset.mem_filter.mp ha_mem).2
  refine ⟨a, isEffectAtom_iff.mpr ⟨ha0, fun z hza ↦ ?_⟩, hax⟩
  by_cases hz0 : z = 0
  · exact Or.inl hz0
  · have hz_mem : z ∈ Finset.univ.filter fun y : E ↦ y ≠ 0 ∧ y ≤ x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0, hza.trans hax⟩
    exact Or.inr (le_antisymm hza (ha_min hz_mem hza))

/-! ### Finite Orthogonal Sums and Finitely Supported Multiplicities -/

/-- Partial sum over a finite set `s : Finset ι` of values `f i : E`. -/
@[expose] def finsetOrthSum {ι : Type*} (s : Finset ι) (f : ι → E) : Option E :=
  s.fold optPadd (some 0) (fun i ↦ some (f i))

@[simp]
lemma finsetOrthSum_empty {ι : Type*} (f : ι → E) :
    finsetOrthSum (∅ : Finset ι) f = some 0 :=
  Finset.fold_empty

lemma finsetOrthSum_insert {ι : Type*} [DecidableEq ι] {i : ι} {s : Finset ι} (hi : i ∉ s)
    (f : ι → E) :
    finsetOrthSum (insert i s) f = optPadd (some (f i)) (finsetOrthSum s f) :=
  Finset.fold_insert hi

/-- Partial sum of a finitely supported multiplicity function `f : E →₀ ℕ`, computed as
`⨁_{x ∈ f.support} f(x) · x`. -/
@[expose] def finsuppOrthSum (f : E →₀ ℕ) : Option E :=
  f.support.fold optPadd (some 0) (fun x ↦ paddNSMul (f x) x)

@[simp]
lemma finsuppOrthSum_zero : finsuppOrthSum (0 : E →₀ ℕ) = some 0 := by
  simp [finsuppOrthSum]

/-- Extending the fold domain beyond `f.support` leaves the partial sum unchanged because
`paddNSMul 0 x = some 0` is the identity of `optPadd`. -/
theorem fold_optPadd_paddNSMul_eq_finsuppOrthSum (f : E →₀ ℕ) {s : Finset E}
    (hs : f.support ⊆ s) :
    s.fold optPadd (some 0) (fun x ↦ paddNSMul (f x) x) = finsuppOrthSum f := by
  classical
  have hsub : s = f.support.disjUnion (s \ f.support) Finset.disjoint_sdiff := by
    ext a
    simp only [Finset.mem_disjUnion, Finset.mem_sdiff]
    exact ⟨fun ha ↦ by by_cases h : a ∈ f.support <;> simp [ha, h],
      fun h ↦ h.elim (fun ha ↦ hs ha) (fun h ↦ h.1)⟩
  have hid : (some (0 : E)) = optPadd (some (0 : E)) (some (0 : E)) := (some_zero_optPadd _).symm
  rw [hsub]
  conv_lhs => arg 2; rw [hid]
  rw [Finset.fold_disjUnion]
  have hzero : ∀ t : Finset E, (∀ a ∈ t, a ∉ f.support) →
      t.fold optPadd (some 0) (fun x ↦ paddNSMul (f x) x) = some 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => exact Finset.fold_empty
    | insert a u hau ih =>
      rw [Finset.fold_insert hau, ih fun b hb ↦ ht b (Finset.mem_insert_of_mem hb)]
      have ha0 : f a = 0 := Finsupp.notMem_support_iff.mp (ht a (Finset.mem_insert_self a u))
      rw [ha0, paddNSMul_zero, some_zero_optPadd]
  rw [hzero (s \ f.support) fun _ hx ↦ (Finset.mem_sdiff.mp hx).2, optPadd_some_zero]
  rfl

/-- Additivity of `finsuppOrthSum` on finitely supported multiplicity functions:
`finsuppOrthSum (f + g) = optPadd (finsuppOrthSum f) (finsuppOrthSum g)`. -/
theorem finsuppOrthSum_add (f g : E →₀ ℕ) :
    finsuppOrthSum (f + g) = optPadd (finsuppOrthSum f) (finsuppOrthSum g) := by
  classical
  let s : Finset E := f.support ∪ g.support
  have hfg : (f + g).support ⊆ s := Finsupp.support_add
  have hf : f.support ⊆ s := Finset.subset_union_left
  have hg : g.support ⊆ s := Finset.subset_union_right
  rw [← fold_optPadd_paddNSMul_eq_finsuppOrthSum (f + g) hfg,
    ← fold_optPadd_paddNSMul_eq_finsuppOrthSum f hf,
    ← fold_optPadd_paddNSMul_eq_finsuppOrthSum g hg]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.fold_insert hat, Finset.fold_insert hat, Finset.fold_insert hat, ih,
      FunLike.coe_add, Pi.add_apply, paddNSMul_add]
    simp only [optPadd_assoc]
    congr 1
    rw [← optPadd_assoc, optPadd_comm (paddNSMul (g a) a), optPadd_assoc]

/-- Evaluation of `finsuppOrthSum` on a single point multiplicity `Finsupp.single x n`. -/
@[simp]
theorem finsuppOrthSum_single (x : E) (n : ℕ) :
    finsuppOrthSum (Finsupp.single x n) = paddNSMul n x := by
  classical
  by_cases hn : n = 0
  · subst hn; simp
  · have hsupp : (Finsupp.single x n).support = {x} := by
      ext y
      simp only [Finsupp.mem_support_iff, Finset.mem_singleton, Finsupp.single_apply]
      split_ifs with h
      · subst h; exact ⟨fun _ ↦ rfl, fun _ ↦ hn⟩
      · exact ⟨fun h0 ↦ absurd rfl h0, fun hy ↦ absurd hy h⟩
    rw [finsuppOrthSum, hsupp, Finset.fold_singleton, Finsupp.single_eq_same, optPadd_some_zero]

/-- `finsuppOrthSum f` is `some 0` if and only if every `x ∈ f.support` equals `0`. -/
theorem finsuppOrthSum_eq_some_zero_iff {f : E →₀ ℕ} :
    finsuppOrthSum f = some 0 ↔ ∀ x ∈ f.support, x = 0 := by
  classical
  constructor
  · intro h x hx
    have hf : 1 ≤ f x := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx))
    let gFun : E → ℕ := fun y ↦ if y = x then f x - 1 else f y
    let g : E →₀ ℕ :=
      ⟨f.support.filter (fun y ↦ gFun y ≠ 0), gFun, fun y ↦ by
        simp only [Finset.mem_filter, Finsupp.mem_support_iff, gFun]
        split_ifs with hy
        · subst hy; exact ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨Finsupp.mem_support_iff.mp hx, h1⟩⟩
        · exact ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨h1, h1⟩⟩⟩
    have hg : f = Finsupp.single x 1 + g := by
      ext y
      simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply]
      change f y = (if y = x then 1 else 0) + (if y = x then f x - 1 else f y)
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte]; omega
      · simp only [hyx, ↓reduceIte, Nat.zero_add]
    rw [hg, finsuppOrthSum_add, finsuppOrthSum_single, paddNSMul_one] at h
    obtain ⟨_, z, h1, _, hsum⟩ := some_eq_of_optPadd_eq_some h
    obtain rfl := Option.some.inj h1
    exact le_zero_iff.mp (le_of_padd_eq_some hsum)
  · intro h
    have hfold : ∀ s : Finset E, (∀ x ∈ s, x = 0) →
        s.fold optPadd (some 0) (fun x ↦ paddNSMul (f x) x) = some 0 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => exact Finset.fold_empty
      | insert a t hat ih =>
        rw [Finset.fold_insert hat, ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb)]
        have ha0 : a = 0 := hs a (Finset.mem_insert_self a t)
        subst ha0
        have h0n : ∀ n : ℕ, paddNSMul n (0 : E) = some 0 := fun n ↦ by
          induction n with
          | zero => rfl
          | succ k ihk => simp [paddNSMul_succ, ihk]
        rw [h0n (f 0), some_zero_optPadd]
    exact hfold f.support h

end AtomicAndSums

/-! ### Effect Algebra Morphisms and Isomorphisms -/

/-- An effect algebra morphism `φ : E₁ → E₂` preserving `1`, orthogonality, and orthogonal
sums. -/
structure EffectAlgHom (E₁ E₂ : Type*) [EffectAlgebra E₁] [EffectAlgebra E₂] where
  /-- Underlying function of the morphism. -/
  toFun : E₁ → E₂
  /-- Preservation of the unit `1`. -/
  map_one' : toFun 1 = 1
  /-- Preservation of orthogonality and partial addition. -/
  map_padd' : ∀ {a b s : E₁}, EffectAlgebra.padd a b = some s →
    EffectAlgebra.padd (toFun a) (toFun b) = some (toFun s)

/-- An effect algebra isomorphism `φ : E₁ ≃ E₂`: a bijection preserving `1` and reflecting as
well as preserving orthogonality and partial addition. -/
structure EffectAlgIso (E₁ E₂ : Type*) [EffectAlgebra E₁] [EffectAlgebra E₂]
    extends E₁ ≃ E₂ where
  /-- Preservation of the unit `1`. -/
  map_one' : toFun 1 = 1
  /-- Preservation and reflection of orthogonality (`a ⊥ b ↔ φ a ⊥ φ b`). -/
  map_orthogonal_iff' : ∀ {a b : E₁},
    EffectAlgebra.Orthogonal (toFun a) (toFun b) ↔ EffectAlgebra.Orthogonal a b
  /-- Preservation of orthogonal sums `φ (a ⊕ b) = φ a ⊕ φ b` whenever `a ⊥ b`. -/
  map_oadd' : ∀ {a b : E₁}, EffectAlgebra.Orthogonal a b →
    toFun (EffectAlgebra.oadd a b) = EffectAlgebra.oadd (toFun a) (toFun b)

namespace EffectAlgHom

section
variable {E₁ E₂ : Type*} [EffectAlgebra E₁] [EffectAlgebra E₂]

instance instFunLike : FunLike (EffectAlgHom E₁ E₂) E₁ E₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : EffectAlgHom E₁ E₂} (h : ∀ x : E₁, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem map_one (f : EffectAlgHom E₁ E₂) : f 1 = 1 := f.map_one'

theorem map_padd (f : EffectAlgHom E₁ E₂) {a b s : E₁}
    (h : EffectAlgebra.padd a b = some s) :
    EffectAlgebra.padd (f a) (f b) = some (f s) :=
  f.map_padd' h

theorem map_orthogonal (f : EffectAlgHom E₁ E₂) {a b : E₁}
    (h : EffectAlgebra.Orthogonal a b) : EffectAlgebra.Orthogonal (f a) (f b) := by
  obtain ⟨s, hs⟩ := EffectAlgebra.orthogonal_iff_exists.mp h
  exact EffectAlgebra.orthogonal_of_padd_eq_some (f.map_padd hs)

theorem map_oadd (f : EffectAlgHom E₁ E₂) {a b : E₁}
    (h : EffectAlgebra.Orthogonal a b) :
    f (EffectAlgebra.oadd a b) = EffectAlgebra.oadd (f a) (f b) :=
  (EffectAlgebra.oadd_eq_of_padd_eq_some (f.map_padd (EffectAlgebra.padd_eq_some_oadd h))).symm

@[simp, grind =]
theorem map_zero (f : EffectAlgHom E₁ E₂) : f 0 = 0 := by
  have h10 : EffectAlgebra.padd (1 : E₁) 0 = some (1 : E₁) := EffectAlgebra.one_padd_zero
  have hf := f.map_padd h10
  rw [f.map_one] at hf
  exact EffectAlgebra.eq_zero_of_padd_one (EffectAlgebra.orthogonal_of_padd_eq_some hf)

@[simp, grind =]
theorem map_orthCompl (f : EffectAlgHom E₁ E₂) (a : E₁) :
    f (EffectAlgebra.orthCompl a) = EffectAlgebra.orthCompl (f a) := by
  have h := f.map_padd (EffectAlgebra.padd_orthCompl a)
  rw [f.map_one] at h
  exact EffectAlgebra.eq_orthCompl_of_padd_eq_one h

theorem mono (f : EffectAlgHom E₁ E₂) {a b : E₁} (h : a ≤ b) : f a ≤ f b := by
  obtain ⟨r, hr⟩ := EffectAlgebra.exists_padd_of_le h
  exact EffectAlgebra.le_of_padd_eq_some (f.map_padd hr)

end

end EffectAlgHom

namespace EffectAlgIso

section
variable {E₁ E₂ : Type*} [EffectAlgebra E₁] [EffectAlgebra E₂]

instance instEquivLike : EquivLike (EffectAlgIso E₁ E₂) E₁ E₂ where
  coe f := f.toFun
  inv f := f.invFun
  left_inv f := f.left_inv
  right_inv f := f.right_inv
  coe_injective' f g h1 h2 := by
    cases f with | mk e₁ _ _ _ =>
    cases g with | mk e₂ _ _ _ =>
    congr
    exact Equiv.coe_fn_injective h1

@[ext]
theorem ext {f g : EffectAlgIso E₁ E₂} (h : ∀ x : E₁, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem map_one (f : EffectAlgIso E₁ E₂) : f 1 = 1 := f.map_one'

theorem map_orthogonal_iff (f : EffectAlgIso E₁ E₂) {a b : E₁} :
    EffectAlgebra.Orthogonal (f a) (f b) ↔ EffectAlgebra.Orthogonal a b :=
  f.map_orthogonal_iff'

theorem map_oadd (f : EffectAlgIso E₁ E₂) {a b : E₁}
    (h : EffectAlgebra.Orthogonal a b) :
    f (EffectAlgebra.oadd a b) = EffectAlgebra.oadd (f a) (f b) :=
  f.map_oadd' h

/-- Underlying `EffectAlgHom` of an `EffectAlgIso`. -/
@[expose] def toHom (f : EffectAlgIso E₁ E₂) : EffectAlgHom E₁ E₂ where
  toFun := f
  map_one' := f.map_one
  map_padd' {a b s} h := by
    have hab : EffectAlgebra.Orthogonal a b := EffectAlgebra.orthogonal_of_padd_eq_some h
    have hs : EffectAlgebra.oadd a b = s := EffectAlgebra.oadd_eq_of_padd_eq_some h
    rw [← hs, f.map_oadd hab]
    exact EffectAlgebra.padd_eq_some_oadd (f.map_orthogonal_iff.mpr hab)

@[simp, grind =]
theorem map_zero (f : EffectAlgIso E₁ E₂) : f 0 = 0 := f.toHom.map_zero

@[simp, grind =]
theorem map_orthCompl (f : EffectAlgIso E₁ E₂) (a : E₁) :
    f (EffectAlgebra.orthCompl a) = EffectAlgebra.orthCompl (f a) :=
  f.toHom.map_orthCompl a

/-- The identity isomorphism of an effect algebra. -/
@[expose] def refl (E : Type*) [EffectAlgebra E] : EffectAlgIso E E where
  toEquiv := Equiv.refl E
  map_one' := rfl
  map_orthogonal_iff' := Iff.rfl
  map_oadd' _ := rfl

/-- The inverse isomorphism `φ⁻¹ : E₂ ≃ E₁` of an effect algebra isomorphism. -/
@[expose] def symm (f : EffectAlgIso E₁ E₂) : EffectAlgIso E₂ E₁ where
  toEquiv := f.toEquiv.symm
  map_one' := f.toEquiv.injective (by
    change f.toEquiv (f.toEquiv.symm 1) = f.toEquiv 1
    rw [Equiv.apply_symm_apply]
    exact f.map_one.symm)
  map_orthogonal_iff' {x y} := by
    change EffectAlgebra.Orthogonal (f.toEquiv.symm x) (f.toEquiv.symm y) ↔
      EffectAlgebra.Orthogonal x y
    have h : EffectAlgebra.Orthogonal (f (f.toEquiv.symm x)) (f (f.toEquiv.symm y)) ↔
        EffectAlgebra.Orthogonal (f.toEquiv.symm x) (f.toEquiv.symm y) :=
      f.map_orthogonal_iff
    have hx : f (f.toEquiv.symm x) = x := f.toEquiv.apply_symm_apply x
    have hy : f (f.toEquiv.symm y) = y := f.toEquiv.apply_symm_apply y
    rw [hx, hy] at h
    exact h.symm
  map_oadd' {x y} hxy := by
    change f.toEquiv.symm (EffectAlgebra.oadd x y) =
      EffectAlgebra.oadd (f.toEquiv.symm x) (f.toEquiv.symm y)
    have hxy' : EffectAlgebra.Orthogonal (f.toEquiv.symm x) (f.toEquiv.symm y) := by
      have h : EffectAlgebra.Orthogonal (f (f.toEquiv.symm x)) (f (f.toEquiv.symm y)) ↔
          EffectAlgebra.Orthogonal (f.toEquiv.symm x) (f.toEquiv.symm y) :=
        f.map_orthogonal_iff
      have hx : f (f.toEquiv.symm x) = x := f.toEquiv.apply_symm_apply x
      have hy : f (f.toEquiv.symm y) = y := f.toEquiv.apply_symm_apply y
      rw [hx, hy] at h
      exact h.mp hxy
    apply f.toEquiv.injective
    change f (f.toEquiv.symm (EffectAlgebra.oadd x y)) =
      f (EffectAlgebra.oadd (f.toEquiv.symm x) (f.toEquiv.symm y))
    rw [f.map_oadd hxy']
    have hx : f (f.toEquiv.symm x) = x := f.toEquiv.apply_symm_apply x
    have hy : f (f.toEquiv.symm y) = y := f.toEquiv.apply_symm_apply y
    have hxy_id : f (f.toEquiv.symm (EffectAlgebra.oadd x y)) = EffectAlgebra.oadd x y :=
      f.toEquiv.apply_symm_apply _
    rw [hxy_id, hx, hy]

/-- Composition of effect algebra isomorphisms. -/
@[expose] def trans {E₃ : Type*} [EffectAlgebra E₃] (f : EffectAlgIso E₁ E₂)
    (g : EffectAlgIso E₂ E₃) : EffectAlgIso E₁ E₃ where
  toEquiv := f.toEquiv.trans g.toEquiv
  map_one' := by
    change g (f 1) = 1
    rw [f.map_one, g.map_one]
  map_orthogonal_iff' {a b} := by
    change EffectAlgebra.Orthogonal (g (f a)) (g (f b)) ↔ EffectAlgebra.Orthogonal a b
    exact (g.map_orthogonal_iff).trans f.map_orthogonal_iff
  map_oadd' {a b} hab := by
    change g (f (EffectAlgebra.oadd a b)) = EffectAlgebra.oadd (g (f a)) (g (f b))
    rw [f.map_oadd hab, g.map_oadd (f.map_orthogonal_iff.mpr hab)]

end

end EffectAlgIso

end EffectAlgebra

end PaperLib


