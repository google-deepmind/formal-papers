module

public import PaperLib.Order.Lattice.KleeneFixedPoint

/-!
# The Belnap–Dunn Four-Valued Bilattice and Paraconsistent Kleene Embedding

This module builds on the involution, De Morgan, and Kleene fixed-point hierarchy
(`InvolutionLattice`, `InvolutionLattice.DeMorganAlgebra`, `InvolutionLattice.IsKleeneRegular`,
`InvolutionLattice.IsKleeneFixedPoint`, `DeMorganDiamond`, `KleeneThreeChain`) to formalize:

1. **The Belnap–Dunn four-valued bilattice $\mathcal{FOUR}$ (`BelnapFour`)**:
   - Boolean support-pair encoding `BelnapFour.toBoolPair`, inverse `BelnapFour.ofBool`, and
     canonical equivalence `BelnapFour.equivBoolProd` with `Bool × Bool`.
   - Truth order `BelnapFour.trLE` (`≤`), truth operations `BelnapFour.trInf` (`⊓`),
     `BelnapFour.trSup` (`⊔`), and De Morgan negation `BelnapFour.neg`, equipping `BelnapFour` with
     `DistribLattice`, `BoundedOrder`, and `InvolutionLattice.DeMorganAlgebra` instances.
   - Characterization of Kleene fixed points (`BelnapFour.isKleeneFixedPoint_iff`), failure of
     Kleene regularity (`BelnapFour.not_isKleeneRegular`), and canonical order isomorphism with
     `DeMorganDiamond` (`BelnapFour.orderIsoDeMorganDiamond`).
   - Information (knowledge) order `BelnapFour.klLE`, consensus `BelnapFour.klInf`, gullibility
     `BelnapFour.klSup`, knowledge bounded distributive lattice properties, interlacing and
     distributive bilattice identities (`BelnapFour.trInf_klSup_distrib`,
     `BelnapFour.klInf_trSup_distrib`, `BelnapFour.trSup_klInf_distrib`,
     `BelnapFour.klSup_trInf_distrib`), and designated truth filter
     $\mathcal{D} = \{\mathbf{t}, \mathbf{b}\}$ (`BelnapFour.IsDesignated`,
     `BelnapFour.designatedSet`).
2. **Paraconsistent Kleene embedding (`KleeneThreeChain.toBelnapFour`)**:
   - Order- and involution-preserving embedding of `KleeneThreeChain` onto the non-gap truth values
     `{y : BelnapFour | y ≠ .n}` (`KleeneThreeChain.range_toBelnapFour`), designated values
     `KleeneThreeChain.IsDesignated`, and the three-way designated-value equivalence
     (`KleeneThreeChain.tfae_isDesignated`).

## Main declarations

- `BelnapFour`, `BelnapFour.equivBoolProd`, `BelnapFour.orderIsoDeMorganDiamond`,
  `BelnapFour.trLE`, `BelnapFour.trInf`, `BelnapFour.trSup`, `BelnapFour.klLE`,
  `BelnapFour.klInf`, `BelnapFour.klSup`, `BelnapFour.IsDesignated`,
  `BelnapFour.designatedSet`: the Belnap–Dunn four-valued bilattice $\mathcal{FOUR}$, its order
  isomorphism with `DeMorganDiamond`, truth and knowledge lattice operations, and designated truth
  filter.
- `KleeneThreeChain.toBelnapFour`, `KleeneThreeChain.range_toBelnapFour`,
  `KleeneThreeChain.IsDesignated`, `KleeneThreeChain.tfae_isDesignated`: paraconsistent non-gap
  embedding into `BelnapFour`, range equality, and designated-value equivalence on $\mathcal{K}_3$.

## References

* Marta Bílková, Sabine Frittella, Daniil Kozhemiachenko, Ondrej Majer, *Qualitative reasoning
  in a two-layered framework*, arXiv:2210.09095 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

section BelnapFour

/-- The **Belnap–Dunn four-valued truth lattice** $\mathcal{FOUR} = \{\mathbf{t}, \mathbf{b},
\mathbf{n}, \mathbf{f}\}$:
- `BelnapFour.f`: told False only $(\mathrm{false}, \mathrm{true})$
- `BelnapFour.n`: told Neither $(\mathrm{false}, \mathrm{false})$
- `BelnapFour.b`: told Both True and False $(\mathrm{true}, \mathrm{true})$
- `BelnapFour.t`: told True only $(\mathrm{true}, \mathrm{false})$ -/
inductive BelnapFour : Type
  /-- Truth value $\mathbf{f}$ (told False only). -/
  | f : BelnapFour
  /-- Truth value $\mathbf{n}$ (told Neither). -/
  | n : BelnapFour
  /-- Truth value $\mathbf{b}$ (told Both True and False). -/
  | b : BelnapFour
  /-- Truth value $\mathbf{t}$ (told True only). -/
  | t : BelnapFour
  deriving DecidableEq, Repr

namespace BelnapFour

/- Safe global instance: `BelnapFour` is a finite 4-element inductive type introduced here. -/
/-- Finite enumeration of the four Belnap–Dunn truth values. -/
instance instFintype : Fintype BelnapFour where
  elems := {.f, .n, .b, .t}
  complete x := by cases x <;> simp

/- Safe global instance: `BelnapFour` has distinct elements `BelnapFour.t` and `BelnapFour.f`. -/
/-- `BelnapFour` has at least two distinct elements ($\mathbf{t} \neq \mathbf{f}$). -/
instance instNontrivial : Nontrivial BelnapFour :=
  ⟨⟨.t, .f, by decide⟩⟩

/-- Representation of a Belnap–Dunn truth value as a support pair $(p^+, p^-)$ in `Bool` $\times$
`Bool`, where $p^+$ records positive support (told true) and $p^-$ records negative support (told
false). -/
def toBoolPair : BelnapFour → Bool × Bool
  | .f => (false, true)
  | .n => (false, false)
  | .b => (true, true)
  | .t => (true, false)

/-- `BelnapFour.toBoolPair` maps `BelnapFour.f` to `(false, true)`. -/
@[simp, grind =] lemma toBoolPair_f : toBoolPair .f = (false, true) := rfl

/-- `BelnapFour.toBoolPair` maps `BelnapFour.n` to `(false, false)`. -/
@[simp, grind =] lemma toBoolPair_n : toBoolPair .n = (false, false) := rfl

/-- `BelnapFour.toBoolPair` maps `BelnapFour.b` to `(true, true)`. -/
@[simp, grind =] lemma toBoolPair_b : toBoolPair .b = (true, true) := rfl

/-- `BelnapFour.toBoolPair` maps `BelnapFour.t` to `(true, false)`. -/
@[simp, grind =] lemma toBoolPair_t : toBoolPair .t = (true, false) := rfl

/-- Reconstruction of a Belnap–Dunn truth value from its $(p^+, p^-)$ Boolean support pair. -/
def ofBool : Bool → Bool → BelnapFour
  | true, false => .t
  | true, true => .b
  | false, false => .n
  | false, true => .f

/-- `BelnapFour.ofBool` maps `(true, false)` to `BelnapFour.t`. -/
@[simp, grind =] lemma ofBool_true_false : ofBool true false = .t := rfl

/-- `BelnapFour.ofBool` maps `(true, true)` to `BelnapFour.b`. -/
@[simp, grind =] lemma ofBool_true_true : ofBool true true = .b := rfl

/-- `BelnapFour.ofBool` maps `(false, false)` to `BelnapFour.n`. -/
@[simp, grind =] lemma ofBool_false_false : ofBool false false = .n := rfl

/-- `BelnapFour.ofBool` maps `(false, true)` to `BelnapFour.f`. -/
@[simp, grind =] lemma ofBool_false_true : ofBool false true = .f := rfl

/-- Reconstructing a Belnap–Dunn truth value from its `BelnapFour.toBoolPair` components is the
identity. -/
@[simp, grind =]
theorem ofBool_toBoolPair (x : BelnapFour) :
    ofBool (toBoolPair x).1 (toBoolPair x).2 = x := by
  cases x <;> rfl

/-- Applying `BelnapFour.toBoolPair` to `BelnapFour.ofBool` on $(p, q)$ recovers $(p, q)$. -/
@[simp, grind =]
theorem toBoolPair_ofBool (p q : Bool) :
    toBoolPair (ofBool p q) = (p, q) := by
  cases p <;> cases q <;> rfl

/-- Canonical equivalence between `BelnapFour` ($\mathcal{FOUR}$) and `Bool` $\times$ `Bool`. -/
def equivBoolProd : BelnapFour ≃ Bool × Bool where
  toFun := toBoolPair
  invFun p := ofBool p.1 p.2
  left_inv := ofBool_toBoolPair
  right_inv p := toBoolPair_ofBool p.1 p.2

/-- Definitional unfolding of `BelnapFour.equivBoolProd`. -/
lemma equivBoolProd_def :
    equivBoolProd =
      { toFun := toBoolPair
        invFun := fun p ↦ ofBool p.1 p.2
        left_inv := ofBool_toBoolPair
        right_inv := fun p ↦ toBoolPair_ofBool p.1 p.2 } :=
  rfl

/-- Applying `BelnapFour.equivBoolProd` to $x$ evaluates to `BelnapFour.toBoolPair` at $x$. -/
@[simp, grind =]
theorem equivBoolProd_apply (x : BelnapFour) :
    equivBoolProd x = toBoolPair x :=
  rfl

/-- Applying the inverse of `BelnapFour.equivBoolProd` to $p$ evaluates via `BelnapFour.ofBool` on
the components of $p$. -/
@[simp, grind =]
theorem equivBoolProd_symm_apply (p : Bool × Bool) :
    equivBoolProd.symm p = ofBool p.1 p.2 :=
  rfl

/-- Truth-order meet $\sqcap$ on `BelnapFour` ($\mathcal{FOUR}$). -/
def trInf (x y : BelnapFour) : BelnapFour :=
  ofBool ((toBoolPair x).1 && (toBoolPair y).1) ((toBoolPair x).2 || (toBoolPair y).2)

/-- Definitional unfolding of `BelnapFour.trInf`. -/
lemma trInf_def (x y : BelnapFour) :
    trInf x y =
      ofBool ((toBoolPair x).1 && (toBoolPair y).1) ((toBoolPair x).2 || (toBoolPair y).2) :=
  rfl

/-- Truth-order join $\sqcup$ on `BelnapFour` ($\mathcal{FOUR}$). -/
def trSup (x y : BelnapFour) : BelnapFour :=
  ofBool ((toBoolPair x).1 || (toBoolPair y).1) ((toBoolPair x).2 && (toBoolPair y).2)

/-- Definitional unfolding of `BelnapFour.trSup`. -/
lemma trSup_def (x y : BelnapFour) :
    trSup x y =
      ofBool ((toBoolPair x).1 || (toBoolPair y).1) ((toBoolPair x).2 && (toBoolPair y).2) :=
  rfl

/-- De Morgan negation `BelnapFour.neg` on $\mathcal{FOUR}$: swaps `BelnapFour.t` and
`BelnapFour.f`, and fixes `BelnapFour.b` and `BelnapFour.n`. -/
def neg : BelnapFour → BelnapFour
  | .f => .t
  | .n => .n
  | .b => .b
  | .t => .f

/-- De Morgan negation on $\mathcal{FOUR}$ maps `BelnapFour.f` to `BelnapFour.t`. -/
@[simp, grind =] theorem neg_f : neg .f = .t := rfl

/-- De Morgan negation on $\mathcal{FOUR}$ fixes `BelnapFour.n`. -/
@[simp, grind =] theorem neg_n : neg .n = .n := rfl

/-- De Morgan negation on $\mathcal{FOUR}$ fixes `BelnapFour.b`. -/
@[simp, grind =] theorem neg_b : neg .b = .b := rfl

/-- De Morgan negation on $\mathcal{FOUR}$ maps `BelnapFour.t` to `BelnapFour.f`. -/
@[simp, grind =] theorem neg_t : neg .t = .f := rfl

/-- De Morgan negation `BelnapFour.neg` is involutive: $\neg(\neg x) = x$. -/
@[simp, grind =]
lemma neg_neg (x : BelnapFour) : neg (neg x) = x := by
  cases x <;> rfl

/-- Under `BelnapFour.toBoolPair`, De Morgan negation swaps the positive and negative support
coordinates. -/
@[simp, grind =]
theorem toBoolPair_neg (x : BelnapFour) :
    toBoolPair (neg x) = ((toBoolPair x).2, (toBoolPair x).1) := by
  cases x <;> rfl

/-- Truth order $\le_t$ on $\mathcal{FOUR}$: $x \le_t y$ holds if and only if positive support
increases and negative support decreases ($\mathbf{f} \le_t \mathbf{n}, \mathbf{b} \le_t
\mathbf{t}$). -/
def trLE (x y : BelnapFour) : Prop :=
  ((toBoolPair x).1 → (toBoolPair y).1) ∧ ((toBoolPair y).2 → (toBoolPair x).2)

/-- Definitional unfolding of `BelnapFour.trLE`. -/
@[simp, grind =]
theorem trLE_iff (x y : BelnapFour) :
    trLE x y ↔ ((toBoolPair x).1 → (toBoolPair y).1) ∧ ((toBoolPair y).2 → (toBoolPair x).2) :=
  Iff.rfl

/- Safe global instance: decidability of `BelnapFour.trLE` on `BelnapFour`. -/
/-- Decidability of the truth order `BelnapFour.trLE` on `BelnapFour`. -/
instance instDecidableTrLE : DecidableRel trLE :=
  fun x y ↦ inferInstanceAs
    (Decidable (((toBoolPair x).1 → (toBoolPair y).1) ∧ ((toBoolPair y).2 → (toBoolPair x).2)))

/-- Concrete satisfiability witness for `BelnapFour.trLE` on distinct elements:
$\mathbf{f} \le_t \mathbf{t}$. -/
theorem trLE_f_t : trLE .f .t := by decide

/-- Concrete non-tautology witness for `BelnapFour.trLE`: $\neg(\mathbf{t} \le_t \mathbf{f})$. -/
theorem not_trLE_t_f : ¬trLE .t .f := by decide

/- Safe global instance: canonical truth order on `BelnapFour`. -/
/-- `LE` instance on `BelnapFour` given by the truth order `BelnapFour.trLE`. -/
instance instLE : LE BelnapFour := ⟨trLE⟩

/-- Characterization of $x \le y$ in `BelnapFour` in terms of `BelnapFour.toBoolPair`. -/
@[simp, grind =]
theorem le_iff (x y : BelnapFour) :
    x ≤ y ↔ ((toBoolPair x).1 → (toBoolPair y).1) ∧ ((toBoolPair y).2 → (toBoolPair x).2) :=
  Iff.rfl

/- Safe global instance: decidability of `LE.le` on `BelnapFour`. -/
/-- Decidability of the truth order $x \le y$ on `BelnapFour`. -/
instance instDecidableLE : DecidableRel (· ≤ · : BelnapFour → BelnapFour → Prop) :=
  instDecidableTrLE

/- Safe global instance: `BelnapFour` has a canonical distributive truth lattice structure. -/
/-- `BelnapFour` ($\mathcal{FOUR}$) under the truth order $\le_t$ forms a distributive lattice. -/
instance instDistribLattice : DistribLattice BelnapFour where
  le := trLE
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := trSup
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := trInf
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide
  le_sup_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- `BelnapFour.trInf` agrees with the lattice meet `⊓` on `BelnapFour`. -/
@[simp, grind =]
lemma trInf_eq_inf (x y : BelnapFour) : trInf x y = x ⊓ y := rfl

/-- `BelnapFour.trSup` agrees with the lattice join `⊔` on `BelnapFour`. -/
@[simp, grind =]
lemma trSup_eq_sup (x y : BelnapFour) : trSup x y = x ⊔ y := rfl

/-- Support-pair coordinates of a truth-order meet $x \sqcap y$ in `BelnapFour`. -/
@[simp, grind =]
lemma toBoolPair_inf (x y : BelnapFour) :
    toBoolPair (x ⊓ y) =
      ((toBoolPair x).1 && (toBoolPair y).1, (toBoolPair x).2 || (toBoolPair y).2) := by
  cases x <;> cases y <;> rfl

/-- Support-pair coordinates of a truth-order join $x \sqcup y$ in `BelnapFour`. -/
@[simp, grind =]
lemma toBoolPair_sup (x y : BelnapFour) :
    toBoolPair (x ⊔ y) =
      ((toBoolPair x).1 || (toBoolPair y).1, (toBoolPair x).2 && (toBoolPair y).2) := by
  cases x <;> cases y <;> rfl

/- Safe global instance: `BelnapFour` has top `BelnapFour.t` and bottom `BelnapFour.f`. -/
/-- `BelnapFour` ($\mathcal{FOUR}$) under the truth order has top element `BelnapFour.t` and bottom
element `BelnapFour.f`. -/
instance instBoundedOrder : BoundedOrder BelnapFour where
  top := .t
  le_top x := by cases x <;> decide
  bot := .f
  bot_le x := by cases x <;> decide

/- Safe global instance: `Inv` on `BelnapFour` is De Morgan negation `BelnapFour.neg`. -/
/-- `Inv` instance on `BelnapFour` given by De Morgan negation `BelnapFour.neg`. -/
instance instInv : Inv BelnapFour := ⟨neg⟩

/-- In `BelnapFour`, $x^{-1}$ equals `BelnapFour.neg` applied to $x$. -/
@[simp, grind =]
theorem inv_def (x : BelnapFour) : x⁻¹ = neg x := rfl

/- Safe global instance: `BelnapFour` is an `InvolutionLattice.DeMorganAlgebra`. -/
/-- `BelnapFour` ($\mathcal{FOUR}$) equipped with $\le_t$ and `BelnapFour.neg` is an
`InvolutionLattice.DeMorganAlgebra`. -/
instance instDeMorganAlgebra : InvolutionLattice.DeMorganAlgebra BelnapFour where
  inv := neg
  inv_antitone x y := by cases x <;> cases y <;> decide
  inv_inv := neg_neg

/-- The involution `InvolutionLattice.inv` on `BelnapFour` agrees with `BelnapFour.neg`. -/
@[simp, grind =]
lemma involution_eq_neg (x : BelnapFour) : InvolutionLattice.inv x = neg x := rfl

/-- In `BelnapFour`, an element $x$ is a Kleene fixed point (`InvolutionLattice.IsKleeneFixedPoint`)
if and only if $x = \mathbf{b}$ or $x = \mathbf{n}$. -/
@[grind =]
theorem isKleeneFixedPoint_iff (x : BelnapFour) :
    InvolutionLattice.IsKleeneFixedPoint x ↔ x = .b ∨ x = .n := by
  rw [InvolutionLattice.isKleeneFixedPoint_iff, involution_eq_neg]
  cases x <;> decide

/-- The truth glut `BelnapFour.b` is a Kleene fixed point of `BelnapFour`. -/
theorem isKleeneFixedPoint_b : InvolutionLattice.IsKleeneFixedPoint BelnapFour.b :=
  rfl

/-- The truth gap `BelnapFour.n` is a Kleene fixed point of `BelnapFour`. -/
theorem isKleeneFixedPoint_n : InvolutionLattice.IsKleeneFixedPoint BelnapFour.n :=
  rfl

/-- `BelnapFour` ($\mathcal{FOUR}$) fails the Kleene regularity inequality
$x \sqcap x' \le y \sqcup y'$ (`InvolutionLattice.IsKleeneRegular`), since $\mathbf{b}$ and
$\mathbf{n}$ are distinct Kleene fixed points ($\mathbf{b} \sqcap \neg\mathbf{b} = \mathbf{b}
\not\le_t \mathbf{n} = \mathbf{n} \sqcup \neg\mathbf{n}$). -/
theorem not_isKleeneRegular : ¬InvolutionLattice.IsKleeneRegular BelnapFour :=
  InvolutionLattice.not_isKleeneRegular_of_ne_of_isKleeneFixedPoint
    isKleeneFixedPoint_b isKleeneFixedPoint_n (by decide)

/-- Canonical map from `BelnapFour` to `DeMorganDiamond` negating the second support coordinate. -/
@[grind =]
def toDeMorganDiamond (x : BelnapFour) : DeMorganDiamond :=
  ⟨(toBoolPair x).1, !(toBoolPair x).2⟩

/-- Definitional unfolding of `BelnapFour.toDeMorganDiamond`. -/
lemma toDeMorganDiamond_def (x : BelnapFour) :
    toDeMorganDiamond x = ⟨(toBoolPair x).1, !(toBoolPair x).2⟩ :=
  rfl

/-- First coordinate of `BelnapFour.toDeMorganDiamond x`. -/
@[simp, grind =]
lemma toDeMorganDiamond_fst (x : BelnapFour) :
    (toDeMorganDiamond x).fst = (toBoolPair x).1 :=
  rfl

/-- Second coordinate of `BelnapFour.toDeMorganDiamond x`. -/
@[simp, grind =]
lemma toDeMorganDiamond_snd (x : BelnapFour) :
    (toDeMorganDiamond x).snd = !(toBoolPair x).2 :=
  rfl

/-- Canonical inverse map from `DeMorganDiamond` to `BelnapFour`. -/
@[grind =]
def ofDeMorganDiamond (d : DeMorganDiamond) : BelnapFour :=
  ofBool d.fst (!d.snd)

/-- Definitional unfolding of `BelnapFour.ofDeMorganDiamond`. -/
lemma ofDeMorganDiamond_def (d : DeMorganDiamond) :
    ofDeMorganDiamond d = ofBool d.fst (!d.snd) :=
  rfl

/-- Support-pair coordinates of `BelnapFour.ofDeMorganDiamond d`. -/
@[simp, grind =]
lemma toBoolPair_ofDeMorganDiamond (d : DeMorganDiamond) :
    toBoolPair (ofDeMorganDiamond d) = (d.fst, !d.snd) := by
  rcases d with ⟨p, q⟩
  cases p <;> cases q <;> rfl

/-- Canonical order isomorphism $\mathcal{FOUR} \simeq_o \mathcal{L}_2^2$ between `BelnapFour` and
`DeMorganDiamond`. -/
def orderIsoDeMorganDiamond : BelnapFour ≃o DeMorganDiamond where
  toFun := toDeMorganDiamond
  invFun := ofDeMorganDiamond
  left_inv x := by cases x <;> rfl
  right_inv d := by
    rcases d with ⟨p, q⟩
    cases p <;> cases q <;> rfl
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> decide

/-- Definitional unfolding of the equivalence underlying `BelnapFour.orderIsoDeMorganDiamond`. -/
lemma orderIsoDeMorganDiamond_def :
    orderIsoDeMorganDiamond.toEquiv =
      { toFun := toDeMorganDiamond
        invFun := ofDeMorganDiamond
        left_inv := orderIsoDeMorganDiamond.left_inv
        right_inv := orderIsoDeMorganDiamond.right_inv } :=
  rfl

/-- Forward evaluation of `BelnapFour.orderIsoDeMorganDiamond` is given by
`BelnapFour.toDeMorganDiamond`. -/
@[simp, grind =]
theorem orderIsoDeMorganDiamond_apply (x : BelnapFour) :
    orderIsoDeMorganDiamond x = toDeMorganDiamond x :=
  rfl

/-- Inverse evaluation of `BelnapFour.orderIsoDeMorganDiamond` is given by
`BelnapFour.ofDeMorganDiamond`. -/
@[simp, grind =]
theorem orderIsoDeMorganDiamond_symm_apply (d : DeMorganDiamond) :
    orderIsoDeMorganDiamond.symm d = ofDeMorganDiamond d :=
  rfl

/-- The canonical map `BelnapFour.toDeMorganDiamond` intertwines De Morgan negation
`BelnapFour.neg` on `BelnapFour` with `InvolutionLattice.inv` on `DeMorganDiamond`. -/
@[simp, grind =]
theorem toDeMorganDiamond_neg (x : BelnapFour) :
    toDeMorganDiamond (neg x) = InvolutionLattice.inv (toDeMorganDiamond x) := by
  cases x <;> rfl

/-- The **information (knowledge) order** $\le_k$ on $\mathcal{FOUR}$: $\mathbf{n} \le_k
\mathbf{t}, \mathbf{f} \le_k \mathbf{b}$. -/
def klLE (x y : BelnapFour) : Prop :=
  ((toBoolPair x).1 → (toBoolPair y).1) ∧ ((toBoolPair x).2 → (toBoolPair y).2)

/-- Definitional unfolding of the knowledge order `BelnapFour.klLE` on `BelnapFour`. -/
@[simp, grind =]
theorem klLE_iff (x y : BelnapFour) :
    klLE x y ↔ ((toBoolPair x).1 → (toBoolPair y).1) ∧ ((toBoolPair x).2 → (toBoolPair y).2) :=
  Iff.rfl

/- Safe global instance: decidability of `BelnapFour.klLE` on `BelnapFour`. -/
/-- Decidability of the knowledge order `BelnapFour.klLE` on `BelnapFour`. -/
instance instDecidableKlLE : DecidableRel klLE :=
  fun x y ↦ inferInstanceAs (Decidable (((toBoolPair x).1 → (toBoolPair y).1) ∧ _))

/-- Concrete satisfiability witness for `BelnapFour.klLE`: $\mathbf{n} \le_k \mathbf{t}$. -/
theorem klLE_n_t : klLE .n .t := by decide

/-- Concrete non-tautology witness for `BelnapFour.klLE`: $\neg(\mathbf{t} \le_k \mathbf{f})$. -/
theorem not_klLE_t_f : ¬klLE .t .f := by decide

/-- Consensus (information meet) $\otimes$ on `BelnapFour` ($\mathcal{FOUR}$). -/
def klInf (x y : BelnapFour) : BelnapFour :=
  ofBool ((toBoolPair x).1 && (toBoolPair y).1) ((toBoolPair x).2 && (toBoolPair y).2)

/-- Definitional unfolding of `BelnapFour.klInf`. -/
lemma klInf_def (x y : BelnapFour) :
    klInf x y =
      ofBool ((toBoolPair x).1 && (toBoolPair y).1) ((toBoolPair x).2 && (toBoolPair y).2) :=
  rfl

/-- Support-pair coordinates of consensus `BelnapFour.klInf x y`. -/
@[simp, grind =]
lemma toBoolPair_klInf (x y : BelnapFour) :
    toBoolPair (klInf x y) =
      ((toBoolPair x).1 && (toBoolPair y).1, (toBoolPair x).2 && (toBoolPair y).2) := by
  cases x <;> cases y <;> rfl

/-- Gullibility (information join) $\oplus$ on `BelnapFour` ($\mathcal{FOUR}$). -/
def klSup (x y : BelnapFour) : BelnapFour :=
  ofBool ((toBoolPair x).1 || (toBoolPair y).1) ((toBoolPair x).2 || (toBoolPair y).2)

/-- Definitional unfolding of `BelnapFour.klSup`. -/
lemma klSup_def (x y : BelnapFour) :
    klSup x y =
      ofBool ((toBoolPair x).1 || (toBoolPair y).1) ((toBoolPair x).2 || (toBoolPair y).2) :=
  rfl

/-- Support-pair coordinates of gullibility `BelnapFour.klSup x y`. -/
@[simp, grind =]
lemma toBoolPair_klSup (x y : BelnapFour) :
    toBoolPair (klSup x y) =
      ((toBoolPair x).1 || (toBoolPair y).1, (toBoolPair x).2 || (toBoolPair y).2) := by
  cases x <;> cases y <;> rfl

/-- Greatest-lower-bound property of consensus `BelnapFour.klInf` in the knowledge order
`BelnapFour.klLE`. -/
theorem le_klInf_iff (x y z : BelnapFour) :
    klLE z (klInf x y) ↔ klLE z x ∧ klLE z y := by
  cases x <;> cases y <;> cases z <;> decide

/-- Least-upper-bound property of gullibility `BelnapFour.klSup` in the knowledge order
`BelnapFour.klLE`. -/
theorem klSup_le_iff (x y z : BelnapFour) :
    klLE (klSup x y) z ↔ klLE x z ∧ klLE y z := by
  cases x <;> cases y <;> cases z <;> decide

/-- De Morgan negation `BelnapFour.neg` preserves the knowledge order $\le_k$. -/
theorem klLE_neg_iff (x y : BelnapFour) :
    klLE (neg x) (neg y) ↔ klLE x y := by
  cases x <;> cases y <;> decide

/-- Interlacing distributive law of truth meet over knowledge join in the bilattice
$\mathcal{FOUR}$. -/
theorem trInf_klSup_distrib (x y z : BelnapFour) :
    (klSup x y) ⊓ z = klSup (x ⊓ z) (y ⊓ z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- Interlacing distributive law of knowledge meet over truth join in the bilattice
$\mathcal{FOUR}$. -/
theorem klInf_trSup_distrib (x y z : BelnapFour) :
    klInf (x ⊔ y) z = (klInf x z) ⊔ (klInf y z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- Distributive bilattice law of truth join over knowledge meet in $\mathcal{FOUR}$. -/
theorem trSup_klInf_distrib (x y z : BelnapFour) :
    (klInf x y) ⊔ z = klInf (x ⊔ z) (y ⊔ z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- Distributive bilattice law of knowledge join over truth meet in $\mathcal{FOUR}$. -/
theorem klSup_trInf_distrib (x y z : BelnapFour) :
    klSup (x ⊓ y) z = (klSup x z) ⊓ (klSup y z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- The predicate of **designated truth values** $\mathcal{D} = \{\mathbf{t}, \mathbf{b}\}$ in
Belnap–Dunn semantics, consisting of truth values with positive truth support $p^+ =
\mathrm{true}$ under `BelnapFour.toBoolPair`. -/
@[simp]
def IsDesignated (x : BelnapFour) : Prop :=
  (toBoolPair x).1 = true

/- Safe global instance: decidability of `BelnapFour.IsDesignated`. -/
/-- Decidability of `BelnapFour.IsDesignated`. -/
instance instDecidableIsDesignated (x : BelnapFour) : Decidable (IsDesignated x) :=
  inferInstanceAs (Decidable ((toBoolPair x).1 = true))

/-- Definitional unfolding of `BelnapFour.IsDesignated`. -/
@[grind =]
theorem isDesignated_iff_toBoolPair_fst (x : BelnapFour) :
    IsDesignated x ↔ (toBoolPair x).1 = true :=
  Iff.rfl

/-- A Belnap–Dunn value $x$ is designated if and only if $x = \mathbf{t}$ or $x = \mathbf{b}$. -/
@[grind =]
theorem isDesignated_iff (x : BelnapFour) :
    IsDesignated x ↔ x = .t ∨ x = .b := by
  cases x <;> decide

/-- The explicit finite set $\mathcal{D} = \{\mathbf{t}, \mathbf{b}\}$ of designated values in
`BelnapFour`. -/
def designatedSet : Finset BelnapFour := {.t, .b}

/-- Definitional unfolding of `BelnapFour.designatedSet`. -/
lemma designatedSet_def : designatedSet = ({.t, .b} : Finset BelnapFour) := rfl

/-- Membership in `BelnapFour.designatedSet` is equivalent to `BelnapFour.IsDesignated`. -/
@[simp, grind =]
theorem mem_designatedSet_iff (x : BelnapFour) :
    x ∈ designatedSet ↔ IsDesignated x := by
  cases x <;> decide

/-- Satisfiability witness for `BelnapFour.IsDesignated`: `BelnapFour.t` is designated. -/
theorem isDesignated_t : IsDesignated .t := rfl

/-- Non-tautology witness for `BelnapFour.IsDesignated`: `BelnapFour.n` is not designated. -/
theorem not_isDesignated_n : ¬IsDesignated .n := by decide

/-- A meet $x \sqcap y$ in $\mathcal{FOUR}$ is designated if and only if both $x$ and $y$ are
designated. -/
@[grind =]
theorem isDesignated_inf_iff (x y : BelnapFour) :
    IsDesignated (x ⊓ y) ↔ IsDesignated x ∧ IsDesignated y := by
  cases x <;> cases y <;> decide

/-- A join $x \sqcup y$ in $\mathcal{FOUR}$ is designated if and only if $x$ is designated or $y$ is
designated. -/
@[grind =]
theorem isDesignated_sup_iff (x y : BelnapFour) :
    IsDesignated (x ⊔ y) ↔ IsDesignated x ∨ IsDesignated y := by
  cases x <;> cases y <;> decide

/-- Double negation $\neg\neg x$ in $\mathcal{FOUR}$ is designated if and only if $x$ is
designated. -/
@[grind =]
theorem isDesignated_neg_neg_iff (x : BelnapFour) :
    IsDesignated (neg (neg x)) ↔ IsDesignated x := by
  cases x <;> decide

/-- A negated meet $\neg(x \sqcap y)$ in $\mathcal{FOUR}$ is designated if and only if $\neg x$ is
designated or $\neg y$ is designated. -/
@[grind =]
theorem isDesignated_neg_inf_iff (x y : BelnapFour) :
    IsDesignated (neg (x ⊓ y)) ↔ IsDesignated (neg x) ∨ IsDesignated (neg y) := by
  cases x <;> cases y <;> decide

/-- A negated join $\neg(x \sqcup y)$ in $\mathcal{FOUR}$ is designated if and only if both $\neg x$
and $\neg y$ are designated. -/
@[grind =]
theorem isDesignated_neg_sup_iff (x y : BelnapFour) :
    IsDesignated (neg (x ⊔ y)) ↔ IsDesignated (neg x) ∧ IsDesignated (neg y) := by
  cases x <;> cases y <;> decide

end BelnapFour

end BelnapFour

section KleeneThreeChain

namespace KleeneThreeChain

/-- Paraconsistent embedding of `KleeneThreeChain` into `BelnapFour` onto the three non-gap truth
values $\{\mathbf{f}, \mathbf{b}, \mathbf{t}\}$. -/
@[grind =]
def toBelnapFour : KleeneThreeChain → BelnapFour
  | .bot => .f
  | .mid => .b
  | .top => .t

/-- `KleeneThreeChain.toBelnapFour` maps `KleeneThreeChain.bot` to `BelnapFour.f`. -/
@[simp, grind =] lemma toBelnapFour_bot : toBelnapFour .bot = .f := rfl

/-- `KleeneThreeChain.toBelnapFour` maps `KleeneThreeChain.mid` to `BelnapFour.b`. -/
@[simp, grind =] lemma toBelnapFour_mid : toBelnapFour .mid = .b := rfl

/-- `KleeneThreeChain.toBelnapFour` maps `KleeneThreeChain.top` to `BelnapFour.t`. -/
@[simp, grind =] lemma toBelnapFour_top : toBelnapFour .top = .t := rfl

/-- The paraconsistent embedding `KleeneThreeChain.toBelnapFour` is injective. -/
theorem toBelnapFour_injective : Function.Injective toBelnapFour := by
  intro x y
  cases x <;> cases y <;> decide

/-- Every element in the image of `KleeneThreeChain.toBelnapFour` is distinct from the truth gap
`BelnapFour.n`. -/
theorem toBelnapFour_ne_n (x : KleeneThreeChain) : x.toBelnapFour ≠ .n := by
  cases x <;> decide

/-- A Belnap–Dunn truth value $y$ lies in the range of `KleeneThreeChain.toBelnapFour` if and only
if $y$ is distinct from the truth gap `BelnapFour.n`. -/
@[grind =]
theorem mem_range_toBelnapFour_iff (y : BelnapFour) :
    y ∈ Set.range toBelnapFour ↔ y ≠ .n := by
  constructor
  · rintro ⟨x, rfl⟩
    exact toBelnapFour_ne_n x
  · intro hy
    cases y with
    | f => exact ⟨.bot, rfl⟩
    | n => exact absurd rfl hy
    | b => exact ⟨.mid, rfl⟩
    | t => exact ⟨.top, rfl⟩

/-- The image of the paraconsistent embedding `KleeneThreeChain.toBelnapFour` is the set of non-gap
Belnap–Dunn truth values $\{y \in \mathcal{FOUR} \mid y \neq \mathbf{n}\}$. -/
@[simp, grind =]
theorem range_toBelnapFour :
    Set.range toBelnapFour = {y : BelnapFour | y ≠ .n} := by
  ext y
  exact mem_range_toBelnapFour_iff y

/-- `KleeneThreeChain.toBelnapFour` reflects and preserves the truth order $\le$. -/
@[grind =]
theorem toBelnapFour_le_iff (x y : KleeneThreeChain) :
    x.toBelnapFour ≤ y.toBelnapFour ↔ x ≤ y := by
  cases x <;> cases y <;> decide

/-- `KleeneThreeChain.toBelnapFour` preserves binary meets. -/
@[simp, grind =]
theorem toBelnapFour_inf (x y : KleeneThreeChain) :
    (x ⊓ y).toBelnapFour = x.toBelnapFour ⊓ y.toBelnapFour := by
  cases x <;> cases y <;> rfl

/-- `KleeneThreeChain.toBelnapFour` preserves binary joins. -/
@[simp, grind =]
theorem toBelnapFour_sup (x y : KleeneThreeChain) :
    (x ⊔ y).toBelnapFour = x.toBelnapFour ⊔ y.toBelnapFour := by
  cases x <;> cases y <;> rfl

/-- The embedding `KleeneThreeChain.toBelnapFour` intertwines the Kleene involution
`KleeneThreeChain.inv` with De Morgan negation `BelnapFour.neg`. -/
@[simp, grind =]
theorem toBelnapFour_inv (x : KleeneThreeChain) :
    (inv x).toBelnapFour = BelnapFour.neg x.toBelnapFour := by
  cases x <;> rfl

/-- Designated truth values $\{\top, \mathbf{u}\}$ on `KleeneThreeChain` (consistent and
paraconsistent truth), matching the pullback of `BelnapFour.IsDesignated` along
`KleeneThreeChain.toBelnapFour`. -/
def IsDesignated (x : KleeneThreeChain) : Prop :=
  x = .top ∨ x = .mid

/- Safe global instance: decidability of `KleeneThreeChain.IsDesignated`. -/
/-- Decidability of `KleeneThreeChain.IsDesignated`. -/
instance instDecidableIsDesignated : DecidablePred IsDesignated :=
  fun x ↦ inferInstanceAs (Decidable (x = .top ∨ x = .mid))

/-- Definitional unfolding of `KleeneThreeChain.IsDesignated`. -/
@[simp, grind =]
theorem isDesignated_iff (x : KleeneThreeChain) :
    x.IsDesignated ↔ x = .top ∨ x = .mid :=
  Iff.rfl

/-- An element of `KleeneThreeChain` is designated if and only if it is not
`KleeneThreeChain.bot`. -/
@[grind =]
theorem isDesignated_iff_ne_bot (x : KleeneThreeChain) :
    x.IsDesignated ↔ x ≠ .bot := by
  cases x <;> decide

/-- An element of `KleeneThreeChain` is designated if and only if its image under
`KleeneThreeChain.toBelnapFour` is designated in `BelnapFour`. -/
@[grind =]
theorem isDesignated_toBelnapFour_iff (x : KleeneThreeChain) :
    x.toBelnapFour.IsDesignated ↔ x.IsDesignated := by
  cases x <;> decide

/-- For any $x$ in `KleeneThreeChain`, being designated in `KleeneThreeChain`, being distinct from
`KleeneThreeChain.bot`, and having designated image under `KleeneThreeChain.toBelnapFour` in
`BelnapFour` are equivalent. -/
theorem tfae_isDesignated (x : KleeneThreeChain) :
    [x.IsDesignated, x ≠ .bot, x.toBelnapFour.IsDesignated].TFAE := by
  tfae_have 1 ↔ 2 := x.isDesignated_iff_ne_bot
  tfae_have 1 ↔ 3 := x.isDesignated_toBelnapFour_iff.symm
  tfae_finish

/-- Satisfiability witness for `KleeneThreeChain.IsDesignated`: `KleeneThreeChain.top` is
designated. -/
theorem isDesignated_top : IsDesignated .top :=
  Or.inl rfl

/-- The paraconsistent fixed point `KleeneThreeChain.mid` is designated in `KleeneThreeChain`. -/
theorem isDesignated_mid : IsDesignated .mid :=
  Or.inr rfl

/-- Non-tautology witness for `KleeneThreeChain.IsDesignated`: `KleeneThreeChain.bot` is not
designated. -/
theorem not_isDesignated_bot : ¬IsDesignated .bot := by
  decide

end KleeneThreeChain

end KleeneThreeChain
