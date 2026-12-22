/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Frame.Regular
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Directed
public import Mathlib.Order.Lattice

/-!
# Information Algebras and Compact Information Algebras

This module formalizes Kohlas's algebraic theory of information algebras and compact information
algebras (`PaperLib.Order.InformationAlgebra`, `PaperLib.Order.CompactInformationAlgebra`, and
`PaperLib.Order.BoundedCompactInformationAlgebra`) under standard Lean axioms, together with the
induced information order, fixed-domain fibers (`PaperLib.Order.InformationAlgebra.Fiber`), the
canonical lattice information algebra (`PaperLib.Order.LatticeInfo`), and Kohlas's characterization
of finite elements as compact (way-below-self) elements of their domain fibers
(`PaperLib.Order.CompactInformationAlgebra.mem_finitePart_iff_wayBelow_self`).

## Main definitions

- `PaperLib.Order.InformationAlgebra`: typeclass equipping a carrier `Φ` over a lattice of domains
  `D` with labeling (`label`), combination (`combine`), partial marginalization (`marginalize` for
  `x ≤ label φ`), and neutral elements (`neutral`), satisfying Kohlas's axioms.
- `PaperLib.Order.InformationAlgebra.infoLe`, `PaperLib.Order.InformationAlgebra.partialOrder`:
  the partial order on `Φ` induced by combination (`φ ≤ ψ ↔ combine φ ψ = ψ`).
- `PaperLib.Order.InformationAlgebra.Fiber`: fixed-domain fiber `{φ : Φ // label φ = x}`, carrying
  `SemilatticeSup` (given by `combine`) and `OrderBot` (given by `neutral x`).
- `PaperLib.Order.LatticeInfo`: canonical information algebra structure on any lattice `L` over
  itself.
- `PaperLib.Order.CompactInformationAlgebra`,
  `PaperLib.Order.BoundedCompactInformationAlgebra`: information algebras equipped with
  domain-indexed finite elements `finitePart : D → Set Φ` satisfying fiberwise closure,
  convergence, density, and compactness axioms sufficient for `mem_finitePart_iff_wayBelow_self`
  (with `BoundedCompactInformationAlgebra` additionally requiring `OrderTop D`).
- `PaperLib.Order.CompactInformationAlgebra.totalFinitePart`,
  `PaperLib.Order.CompactInformationAlgebra.fiberFinitePart`: the total set of finite elements
  across all domains and its restriction to a domain fiber `Fiber Φ x`.

## Main results

- `PaperLib.Order.InformationAlgebra.marginalize_label`,
  `PaperLib.Order.InformationAlgebra.combine_idem`,
  `PaperLib.Order.InformationAlgebra.neutral_unique`,
  `PaperLib.Order.InformationAlgebra.label_mono_of_infoLe`,
  `PaperLib.Order.InformationAlgebra.marginalize_mono_of_infoLe`: core algebraic and
  order-theoretic laws of information algebras.
- `PaperLib.Order.InformationAlgebra.Fiber.isLUB_iff_val_of_nonempty`,
  `PaperLib.Order.InformationAlgebra.Fiber.label_isLUB_of_nonempty`: correspondence between least
  upper bounds in `Fiber Φ x` and least upper bounds in `(Φ, infoLe)`.
- `PaperLib.Order.CompactInformationAlgebra.mem_finitePart_iff_wayBelow_self`,
  `PaperLib.Order.CompactInformationAlgebra.mem_finitePart_iff_isCompactElement`: an element `φ`
  with domain `x` lies in `finitePart x` if and only if `_root_.Order.WayBelow φ φ` holds in
  `Fiber Φ x` (equivalently, `IsCompactElement φ`).

## References

- Jürg Kohlas and Jürg Schmid, *Commutative Information Algebras: Representation and Duality
  Theory*, 2020.
- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, and D. S. Scott, *A Compendium
  of Continuous Lattices*, Springer-Verlag, Berlin–New York, 1980,
  doi:10.1007/978-3-642-67678-9, ISBN 3-540-10111-X, MR614752.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, doi:10.1017/cbo9780511809088, ISBN 0-521-78451-4, MR1902334.
* Xuechong Guan, Yongming Li, *Information algebra system of soft sets*, arXiv:1201.2980 (2012)
  (source licensed under CC BY 3.0).
-/

public section

universe u v

namespace PaperLib.Order

/-- An *information algebra* `(Φ, D)` over a lattice `(D, ≤)` in the sense of Kohlas, equipped with
labeling `label : Φ → D`, combination `combine : Φ → Φ → Φ`, partial marginalization
`marginalize φ x hx` defined whenever `x ≤ label φ`, and neutral elements `neutral : D → Φ`. -/
class InformationAlgebra (Φ : Type u) (D : outParam (Type v)) [Lattice D] where
  /-- Domain labeling map `d : Φ → D`. -/
  label : Φ → D
  /-- Binary combination operation `⊗ : Φ → Φ → Φ`. -/
  combine : Φ → Φ → Φ
  /-- Marginalization (projection) `φ^{\downarrow x}` onto a subdomain `x ≤ label φ`. -/
  marginalize : (φ : Φ) → (x : D) → x ≤ label φ → Φ
  /-- Neutral element `e_s` for each domain `s : D`. -/
  neutral : D → Φ
  /-- Combination is associative. -/
  combine_assoc : ∀ φ ψ χ : Φ, combine (combine φ ψ) χ = combine φ (combine ψ χ)
  /-- Combination is commutative. -/
  combine_comm : ∀ φ ψ : Φ, combine φ ψ = combine ψ φ
  /-- The neutral element for domain `s` has label `s`. -/
  label_neutral : ∀ s : D, label (neutral s) = s
  /-- Neutrality of `neutral s` for elements with label `s`. -/
  neutral_combine : ∀ {φ : Φ} {s : D}, label φ = s → combine (neutral s) φ = φ
  /-- Label of a combination is the join of the labels. -/
  label_combine : ∀ φ ψ : Φ, label (combine φ ψ) = label φ ⊔ label ψ
  /-- Label of a marginalization onto `x ≤ label φ` is `x`. -/
  label_marginalize : ∀ (φ : Φ) (x : D) (hx : x ≤ label φ), label (marginalize φ x hx) = x
  /-- Transitivity of iterated marginalization for `x ≤ y ≤ label φ`. -/
  marginalize_trans : ∀ (φ : Φ) (x y : D) (hxy : x ≤ y) (hy : y ≤ label φ),
    marginalize (marginalize φ y hy) x (by rw [label_marginalize]; exact hxy) =
      marginalize φ x (hxy.trans hy)
  /-- Combination axiom: `(φ ⊗ ψ)^{\downarrow label φ} = φ ⊗ ψ^{\downarrow (label φ ⊓ label ψ)}`. -/
  marginalize_combine : ∀ φ ψ : Φ,
    marginalize (combine φ ψ) (label φ) (by rw [label_combine]; exact le_sup_left) =
      combine φ (marginalize ψ (label φ ⊓ label ψ) inf_le_right)
  /-- Stability of neutral elements under marginalization. -/
  marginalize_neutral : ∀ {x y : D} (hxy : x ≤ y),
    marginalize (neutral y) x (by rw [label_neutral]; exact hxy) = neutral x
  /-- Idempotency axiom: `φ ⊗ φ^{\downarrow x} = φ` for `x ≤ label φ`. -/
  combine_marginalize : ∀ (φ : Φ) (x : D) (hx : x ≤ label φ),
    combine φ (marginalize φ x hx) = φ

attribute [simp]
  InformationAlgebra.label_neutral
  InformationAlgebra.label_combine
  InformationAlgebra.label_marginalize
  InformationAlgebra.marginalize_neutral
  InformationAlgebra.combine_marginalize

namespace InformationAlgebra

section Basic

variable {Φ : Type u} {D : Type v} [Lattice D] [InformationAlgebra Φ D]

/-- Congruence for `marginalize` across equal elements and domains. -/
theorem marginalize_congr {φ₁ φ₂ : Φ} {x₁ x₂ : D} (hφ : φ₁ = φ₂) (hx : x₁ = x₂)
    (h₁ : x₁ ≤ label φ₁) (h₂ : x₂ ≤ label φ₂) :
    marginalize φ₁ x₁ h₁ = marginalize φ₂ x₂ h₂ := by
  subst hφ hx
  rfl

/-- Right neutrality of `neutral s` for elements with label `s`. -/
@[simp]
theorem combine_neutral_right {φ : Φ} {s : D} (h : label φ = s) :
    combine φ (neutral s) = φ := by
  rw [combine_comm, neutral_combine h]

/-- Uniqueness of the neutral element on domain `s`. -/
theorem neutral_unique {s : D} {e : Φ} (hd : label e = s)
    (he : ∀ φ : Φ, label φ = s → combine e φ = φ) : e = neutral s := by
  have h1 : combine e (neutral s) = neutral s := he (neutral s) (label_neutral s)
  have h2 : combine e (neutral s) = e := combine_neutral_right hd
  exact h2.symm.trans h1

/-- Marginalizing `φ` onto its full domain `label φ` returns `φ`. -/
@[simp]
theorem marginalize_label (φ : Φ) : marginalize φ (label φ) le_rfl = φ := by
  have hcomb := marginalize_combine φ (neutral (Φ := Φ) (label φ))
  have hneut : combine φ (neutral (Φ := Φ) (label φ)) = φ := combine_neutral_right rfl
  have hmin : label φ ⊓ label (neutral (Φ := Φ) (label φ)) = label φ := by
    rw [label_neutral (Φ := Φ), inf_idem]
  have h1 : marginalize (combine φ (neutral (Φ := Φ) (label φ))) (label φ)
      (by rw [label_combine]; exact le_sup_left) = marginalize φ (label φ) le_rfl :=
    marginalize_congr hneut rfl _ _
  have h2 : marginalize (neutral (Φ := Φ) (label φ))
      (label φ ⊓ label (neutral (Φ := Φ) (label φ))) inf_le_right =
      neutral (Φ := Φ) (label φ) := by
    calc
      marginalize (neutral (Φ := Φ) (label φ))
          (label φ ⊓ label (neutral (Φ := Φ) (label φ))) inf_le_right
          = marginalize (neutral (Φ := Φ) (label φ)) (label φ)
              (by rw [label_neutral (Φ := Φ)]) :=
        marginalize_congr rfl hmin _ _
      _ = neutral (Φ := Φ) (label φ) := marginalize_neutral le_rfl
  rw [h1, h2, hneut] at hcomb
  exact hcomb

/-- Combination is idempotent on every element `φ : Φ`. -/
@[simp]
theorem combine_idem (φ : Φ) : combine φ φ = φ := by
  calc
    combine φ φ = combine φ (marginalize φ (label φ) le_rfl) := by rw [marginalize_label]
    _ = φ := combine_marginalize φ (label φ) le_rfl

/-- The information order induced by combination: `φ ≤ ψ` iff `combine φ ψ = ψ`. -/
@[expose]
def infoLe (φ ψ : Φ) : Prop := combine φ ψ = ψ

/-- Unfolding equation for `PaperLib.Order.InformationAlgebra.infoLe`. -/
theorem infoLe_def (φ ψ : Φ) : infoLe φ ψ = (combine φ ψ = ψ) := rfl

/-- Characterization of `infoLe` as `combine φ ψ = ψ`. -/
theorem infoLe_iff {φ ψ : Φ} : infoLe φ ψ ↔ combine φ ψ = ψ := Iff.rfl

/-- Reflexivity of `infoLe`. -/
theorem infoLe_refl (φ : Φ) : infoLe φ φ := combine_idem φ

/-- Transitivity of `infoLe`. -/
theorem infoLe_trans {φ ψ χ : Φ} (h₁ : infoLe φ ψ) (h₂ : infoLe ψ χ) : infoLe φ χ := by
  rw [infoLe_iff] at h₁ h₂ ⊢
  rw [← h₂, ← combine_assoc, h₁]

/-- Antisymmetry of `infoLe`. -/
theorem infoLe_antisymm {φ ψ : Φ} (h₁ : infoLe φ ψ) (h₂ : infoLe ψ φ) : φ = ψ := by
  rw [infoLe_iff] at h₁ h₂
  rw [← h₁, combine_comm, h₂]

end Basic

/-- The partial order on `Φ` induced by `combine`. -/
@[expose, instance_reducible]
def partialOrder (Φ : Type u) (D : Type v) [Lattice D] [InformationAlgebra Φ D] :
    PartialOrder Φ where
  le := infoLe
  lt φ ψ := infoLe φ ψ ∧ ¬ infoLe ψ φ
  le_refl := infoLe_refl
  le_trans _ _ _ := infoLe_trans
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ := infoLe_antisymm

section OrderProps

variable {Φ : Type u} {D : Type v} [Lattice D] [InformationAlgebra Φ D]

/-- Labeling is monotone with respect to `infoLe`. -/
theorem label_mono_of_infoLe {φ ψ : Φ} (h : infoLe φ ψ) : label φ ≤ label ψ := by
  have hl : label (combine φ ψ) = label ψ := congrArg label h
  rw [label_combine] at hl
  exact hl ▸ le_sup_left

/-- The neutral element `neutral s` lies below every element with label `s`. -/
theorem neutral_infoLe_of_label_eq {φ : Φ} {s : D} (h : label φ = s) :
    infoLe (neutral s) φ :=
  neutral_combine h

/-- Left argument of a combination lies below the combination in `infoLe`. -/
theorem infoLe_combine_left (φ ψ : Φ) : infoLe φ (combine φ ψ) := by
  rw [infoLe_iff, ← combine_assoc, combine_idem]

/-- Right argument of a combination lies below the combination in `infoLe`. -/
theorem infoLe_combine_right (φ ψ : Φ) : infoLe ψ (combine φ ψ) := by
  rw [combine_comm]
  exact infoLe_combine_left ψ φ

/-- Combination is the least upper bound of its arguments with respect to `infoLe`. -/
theorem combine_infoLe {φ ψ χ : Φ} (hφ : infoLe φ χ) (hψ : infoLe ψ χ) :
    infoLe (combine φ ψ) χ := by
  rw [infoLe_iff] at hφ hψ ⊢
  rw [combine_assoc, hψ, hφ]

/-- Marginalizing `φ` onto `x ≤ label φ` yields an element below `φ`. -/
theorem marginalize_infoLe (φ : Φ) (x : D) (hx : x ≤ label φ) :
    infoLe (marginalize φ x hx) φ := by
  rw [infoLe_iff, combine_comm]
  exact combine_marginalize φ x hx

/-- Marginalizing onto a smaller domain yields a smaller element in `infoLe`. -/
theorem marginalize_infoLe_marginalize (φ : Φ) {x y : D} (hxy : x ≤ y) (hy : y ≤ label φ) :
    infoLe (marginalize φ x (hxy.trans hy)) (marginalize φ y hy) := by
  have h := marginalize_infoLe (marginalize φ y hy) x (by rw [label_marginalize]; exact hxy)
  rwa [marginalize_trans] at h

/-- Marginalization is monotone in both arguments under `infoLe`. -/
theorem marginalize_mono_of_infoLe {φ ψ : Φ} (hφψ : infoLe φ ψ) {x y : D} (hxy : x ≤ y)
    (hx : x ≤ label φ) (hy : y ≤ label ψ) :
    infoLe (marginalize φ x hx) (marginalize ψ y hy) := by
  have hxψ : x ≤ label ψ := hx.trans (label_mono_of_infoLe hφψ)
  have hstep1 : infoLe (marginalize φ x hx) (marginalize ψ x hxψ) := by
    have hcomb := marginalize_combine (marginalize φ x hx) ψ
    have hlbl : label (marginalize φ x hx) = x := label_marginalize φ x hx
    have hmin : label (marginalize φ x hx) ⊓ label ψ = x := by
      rw [hlbl]
      exact inf_of_le_left hxψ
    have hle : combine (marginalize φ x hx) ψ = ψ :=
      infoLe_trans (marginalize_infoLe φ x hx) hφψ
    have hlhs : marginalize (combine (marginalize φ x hx) ψ) (label (marginalize φ x hx))
        (by rw [label_combine]; exact le_sup_left) = marginalize ψ x hxψ :=
      marginalize_congr hle hlbl _ _
    have hrhs : marginalize ψ (label (marginalize φ x hx) ⊓ label ψ) inf_le_right =
        marginalize ψ x hxψ :=
      marginalize_congr rfl hmin _ _
    rw [hlhs, hrhs] at hcomb
    exact hcomb.symm
  exact infoLe_trans hstep1 (marginalize_infoLe_marginalize ψ hxy hy)

private theorem infoLe_marginalize_of_infoLe {φ ψ : Φ} {x : D} (hφψ : infoLe φ ψ)
    (hφ : label φ = x) (hx : x ≤ label ψ) :
    infoLe φ (marginalize ψ x hx) := by
  have hmarg := marginalize_mono_of_infoLe hφψ le_rfl hφ.symm.le hx
  rwa [marginalize_congr rfl hφ.symm hφ.symm.le le_rfl, marginalize_label] at hmarg

end OrderProps

/-- The fixed-domain fiber `Φ_x = {φ : Φ // label φ = x}` of an information algebra. -/
@[ext]
structure Fiber (Φ : Type u) {D : Type v} [Lattice D] [InformationAlgebra Φ D] (x : D) where
  /-- Underlying element of `Φ`. -/
  val : Φ
  /-- Proof that `label val = x`. -/
  label_eq : label val = x

namespace Fiber

section FiberOps

variable {Φ : Type u} {D : Type v} [Lattice D] [InformationAlgebra Φ D] {x : D}

/-- The label of any element in `Fiber Φ x` equals `x`. -/
@[simp]
theorem label_val (φ : Fiber Φ x) : label φ.val = x := φ.label_eq

/-- Combination of two elements in the same fiber `Fiber Φ x`. -/
@[expose]
def combine (φ ψ : Fiber Φ x) : Fiber Φ x where
  val := InformationAlgebra.combine φ.val ψ.val
  label_eq := by rw [label_combine, φ.label_eq, ψ.label_eq, sup_idem]

/-- Underlying value of `Fiber.combine`. -/
@[simp]
theorem val_combine (φ ψ : Fiber Φ x) :
    (combine φ ψ).val = InformationAlgebra.combine φ.val ψ.val := rfl

end FiberOps

/-- The neutral element of `Fiber Φ x`. -/
@[expose]
def neutral (Φ : Type u) {D : Type v} [Lattice D] [InformationAlgebra Φ D] (x : D) :
    Fiber Φ x where
  val := InformationAlgebra.neutral x
  label_eq := label_neutral x

section FiberOrder

variable {Φ : Type u} {D : Type v} [Lattice D] [InformationAlgebra Φ D] {x : D}

/-- Underlying value of `Fiber.neutral`. -/
@[simp]
theorem val_neutral : (neutral Φ x).val = InformationAlgebra.neutral x := rfl

instance instPartialOrder : PartialOrder (Fiber Φ x) where
  le φ ψ := infoLe φ.val ψ.val
  lt φ ψ := infoLe φ.val ψ.val ∧ ¬ infoLe ψ.val φ.val
  le_refl φ := infoLe_refl φ.val
  le_trans _ _ _ := infoLe_trans
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h₁ h₂ := Fiber.ext (infoLe_antisymm h₁ h₂)

/-- The partial order on `Fiber Φ x` agrees with `infoLe` on underlying elements. -/
theorem le_iff {φ ψ : Fiber Φ x} : φ ≤ ψ ↔ infoLe φ.val ψ.val := Iff.rfl

instance instSemilatticeSup : SemilatticeSup (Fiber Φ x) where
  sup := combine
  le_sup_left φ ψ := infoLe_combine_left φ.val ψ.val
  le_sup_right φ ψ := infoLe_combine_right φ.val ψ.val
  sup_le _ _ _ := combine_infoLe

/-- Join in `Fiber Φ x` coincides with `Fiber.combine`. -/
@[simp]
theorem sup_eq_combine (φ ψ : Fiber Φ x) : φ ⊔ ψ = combine φ ψ := rfl

instance instOrderBot : OrderBot (Fiber Φ x) where
  bot := neutral Φ x
  bot_le φ := neutral_infoLe_of_label_eq φ.label_eq

/-- Bottom element in `Fiber Φ x` coincides with `Fiber.neutral Φ x`. -/
@[simp]
theorem bot_eq_neutral : (⊥ : Fiber Φ x) = neutral Φ x := rfl

/-- Equivalence between `IsLUB` in `Fiber Φ x` and `IsLUB` in `(Φ, partialOrder Φ D)` for
nonempty sets `S : Set (Fiber Φ x)`. -/
theorem isLUB_iff_val_of_nonempty {S : Set (Fiber Φ x)} (hSne : S.Nonempty) {u : Fiber Φ x} :
    IsLUB S u ↔
      @IsLUB Φ (partialOrder Φ D).toLE (Fiber.val '' S) u.val := by
  let _ : PartialOrder Φ := partialOrder Φ D
  constructor
  · rintro ⟨hub, hlub⟩
    refine ⟨?_, fun y hy ↦ ?_⟩
    · rintro _ ⟨φ, hφ, rfl⟩
      exact hub hφ
    · obtain ⟨φ₀, hφ₀⟩ := hSne
      have hyx : x ≤ label y := by
        calc
          x = label φ₀.val := φ₀.label_eq.symm
          _ ≤ label y := label_mono_of_infoLe (hy ⟨φ₀, hφ₀, rfl⟩)
      let ym : Fiber Φ x := ⟨marginalize y x hyx, label_marginalize y x hyx⟩
      have hym_ub : ym ∈ upperBounds S := fun ψ hψ ↦
        infoLe_marginalize_of_infoLe (hy ⟨ψ, hψ, rfl⟩) ψ.label_eq hyx
      have hu_le : infoLe u.val ym.val := hlub hym_ub
      exact infoLe_trans hu_le (marginalize_infoLe y x hyx)
  · rintro ⟨hub, hlub⟩
    refine ⟨fun φ hφ ↦ hub ⟨φ, hφ, rfl⟩, fun ψ hψ ↦ hlub ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    exact hψ hφ

/-- A nonempty subset of `Fiber Φ x` whose image in `Φ` has a least upper bound in `Φ`
has that least upper bound inside `Fiber Φ x`. -/
theorem label_isLUB_of_nonempty {S : Set (Fiber Φ x)} (hSne : S.Nonempty) {u : Φ}
    (hu : @IsLUB Φ (partialOrder Φ D).toLE (Fiber.val '' S) u) :
    label u = x := by
  let _ : PartialOrder Φ := partialOrder Φ D
  obtain ⟨φ₀, hφ₀⟩ := hSne
  have hxu : x ≤ label u := by
    calc
      x = label φ₀.val := φ₀.label_eq.symm
      _ ≤ label u := label_mono_of_infoLe (hu.1 ⟨φ₀, hφ₀, rfl⟩)
  have hle : infoLe (marginalize u x hxu) u := marginalize_infoLe u x hxu
  have hub : marginalize u x hxu ∈ upperBounds (Fiber.val '' S) := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact infoLe_marginalize_of_infoLe (hu.1 ⟨φ, hφ, rfl⟩) φ.label_eq hxu
  have hge : infoLe u (marginalize u x hxu) := hu.2 hub
  have heq : marginalize u x hxu = u := infoLe_antisymm hle hge
  calc
    label u = label (marginalize u x hxu) := by rw [heq]
    _ = x := label_marginalize u x hxu

end FiberOrder

end Fiber

end InformationAlgebra

/-- Type wrapper equipping any lattice `L` with its canonical information algebra structure over `L`
itself (`label x = x`, `combine x y = x ⊔ y`, `marginalize x y _ = x ⊓ y`, `neutral x = x`). -/
@[ext]
structure LatticeInfo (L : Type u) where
  /-- Underlying lattice element. -/
  val : L

namespace LatticeInfo

section

variable {L : Type u} [Lattice L]

instance instInformationAlgebra : InformationAlgebra (LatticeInfo L) L where
  label x := x.val
  combine x y := ⟨x.val ⊔ y.val⟩
  marginalize x y _ := ⟨x.val ⊓ y⟩
  neutral s := ⟨s⟩
  combine_assoc x y z := by ext; exact sup_assoc x.val y.val z.val
  combine_comm x y := by ext; exact sup_comm x.val y.val
  label_neutral _ := rfl
  neutral_combine h := by ext; dsimp; rw [h, sup_idem]
  label_combine _ _ := rfl
  label_marginalize x y hy := inf_eq_right.mpr hy
  marginalize_trans x a b hab _ := by
    ext
    dsimp
    rw [inf_assoc, inf_eq_right.mpr hab]
  marginalize_combine x y := by
    ext
    dsimp
    have h : x.val ⊓ (x.val ⊔ y.val) = x.val := inf_sup_self
    have h1 : (x.val ⊔ y.val) ⊓ x.val = x.val := by rw [inf_comm, h]
    have h2 : x.val ⊔ (y.val ⊓ (x.val ⊓ y.val)) = x.val := by
      have : y.val ⊓ (x.val ⊓ y.val) ≤ x.val := inf_le_right.trans inf_le_left
      exact sup_eq_left.mpr this
    rw [h1, h2]
  marginalize_neutral hxy := by ext; exact inf_eq_right.mpr hxy
  combine_marginalize x y _ := by
    ext
    dsimp
    exact sup_inf_self

/-- Underlying value of combination in `LatticeInfo L`. -/
@[simp]
theorem val_combine (x y : LatticeInfo L) :
    (InformationAlgebra.combine x y).val = x.val ⊔ y.val := rfl

/-- Label of `x : LatticeInfo L` is `x.val`. -/
@[simp]
theorem label_eq (x : LatticeInfo L) : InformationAlgebra.label x = x.val := rfl

/-- Underlying value of the neutral element in `LatticeInfo L`. -/
@[simp]
theorem val_neutral (s : L) :
    (InformationAlgebra.neutral (Φ := LatticeInfo L) s).val = s := rfl

/-- The induced information order on `LatticeInfo L` agrees with the lattice order on `L`. -/
theorem infoLe_iff {x y : LatticeInfo L} : InformationAlgebra.infoLe x y ↔ x.val ≤ y.val := by
  rw [InformationAlgebra.infoLe_iff, LatticeInfo.ext_iff, val_combine, sup_eq_right]

end

end LatticeInfo

/-- A *compact information algebra* `(Φ, Φ_f, D)` in the sense of Kohlas, where `finitePart x`
is the set of finite elements on domain `x : D`.

This class axiomatizes the fiberwise closure, convergence, density, and compactness properties on
each domain `x : D` needed for Kohlas's compactness characterization
(`CompactInformationAlgebra.mem_finitePart_iff_wayBelow_self`); it does not impose cross-domain
combination or marginalization closure on `totalFinitePart`. -/
class CompactInformationAlgebra (Φ : Type u) (D : outParam (Type v)) [Lattice D] extends
    InformationAlgebra Φ D where
  /-- Domain-indexed finite elements `Φ_{f, x} ⊆ Φ_x`. -/
  finitePart : D → Set Φ
  /-- Every finite element in `finitePart x` has domain `x`. -/
  label_eq_of_mem_finitePart : ∀ {x : D} {φ : Φ}, φ ∈ finitePart x → label φ = x
  /-- Neutral elements belong to `finitePart`. -/
  neutral_mem_finitePart : ∀ x : D, neutral x ∈ finitePart x
  /-- `finitePart x` is closed under combination. -/
  combine_mem_finitePart : ∀ {x : D} {φ ψ : Φ},
    φ ∈ finitePart x → ψ ∈ finitePart x → combine φ ψ ∈ finitePart x
  /-- *Convergency*: every nonempty directed subset `X ⊆ Φ_{f,x}` has a supremum in `Φ`
  (with respect to `infoLe`), and that supremum has domain `x`. -/
  directed_finitePart_has_lub : ∀ {x : D} {X : Set Φ},
    X.Nonempty → X ⊆ finitePart x →
    @DirectedOn Φ (InformationAlgebra.partialOrder Φ D).le X →
    ∃ u : Φ, label u = x ∧ @IsLUB Φ (InformationAlgebra.partialOrder Φ D).toLE X u
  /-- *Density*: every element `φ` with domain `x` is the supremum in `Φ` of the finite elements
  below `φ` in domain `x`. -/
  isLUB_finitePart_below : ∀ {x : D} {φ : Φ}, label φ = x →
    @IsLUB Φ (InformationAlgebra.partialOrder Φ D).toLE
      {ψ : Φ | ψ ∈ finitePart x ∧ InformationAlgebra.infoLe ψ φ} φ
  /-- *Compactness*: if `X ⊆ Φ_{f,x}` is nonempty and directed with supremum `u`, and `φ ∈ Φ_{f,x}`
  satisfies `φ ≤ u`, then `φ ≤ ψ` for some `ψ ∈ X`. -/
  compact_finitePart : ∀ {x : D} {X : Set Φ} {u φ : Φ},
    X.Nonempty → X ⊆ finitePart x →
    @DirectedOn Φ (InformationAlgebra.partialOrder Φ D).le X →
    @IsLUB Φ (InformationAlgebra.partialOrder Φ D).toLE X u →
    φ ∈ finitePart x → InformationAlgebra.infoLe φ u → ∃ ψ ∈ X, InformationAlgebra.infoLe φ ψ

/-- A *bounded compact information algebra* additionally requires the domain lattice `D` to have a
top element `⊤` (as in Kohlas's Lecture Notes definition). -/
class BoundedCompactInformationAlgebra (Φ : Type u) (D : outParam (Type v)) [Lattice D]
    [OrderTop D] extends CompactInformationAlgebra Φ D

namespace LatticeInfo

instance instCompactInformationAlgebra {L : Type u} [Lattice L] :
    CompactInformationAlgebra (LatticeInfo L) L where
  finitePart x := {⟨x⟩}
  label_eq_of_mem_finitePart := by rintro _ _ rfl; rfl
  neutral_mem_finitePart _ := rfl
  combine_mem_finitePart hφ hψ := by
    rcases hφ with rfl
    rcases hψ with rfl
    change (⟨_ ⊔ _⟩ : LatticeInfo L) ∈ ({⟨_⟩} : Set (LatticeInfo L))
    rw [Set.mem_singleton_iff, LatticeInfo.ext_iff, sup_idem]
  directed_finitePart_has_lub {x X} hXne hXsub _ := by
    refine ⟨⟨x⟩, rfl, fun φ hφ ↦ ?_, fun y hy ↦ ?_⟩
    · rcases hXsub hφ with rfl
      exact InformationAlgebra.infoLe_refl _
    · obtain ⟨φ, hφ⟩ := hXne
      rcases hXsub hφ with rfl
      exact hy hφ
  isLUB_finitePart_below {x φ} hφ := by
    have hφeq : φ = ⟨x⟩ := LatticeInfo.ext hφ
    subst hφeq
    refine ⟨fun ψ hψ ↦ hψ.2, fun y hy ↦ hy ⟨rfl, InformationAlgebra.infoLe_refl _⟩⟩
  compact_finitePart {x X u φ} hXne hXsub _ _ hφ _ := by
    obtain ⟨ψ, hψ⟩ := hXne
    rcases hXsub hψ with rfl
    rcases hφ with rfl
    exact ⟨⟨x⟩, hψ, InformationAlgebra.infoLe_refl _⟩

instance instBoundedCompactInformationAlgebra {L : Type u} [Lattice L] [OrderTop L] :
    BoundedCompactInformationAlgebra (LatticeInfo L) L where

end LatticeInfo

namespace CompactInformationAlgebra

open InformationAlgebra

/-- The total set of finite elements `Φ_f = ⋃_{x : D} Φ_{f, x}` across all domains. -/
@[expose]
def totalFinitePart (Φ : Type u) {D : Type v} [Lattice D] [CompactInformationAlgebra Φ D] :
    Set Φ :=
  ⋃ x : D, finitePart x

/-- Unfolding equation for `PaperLib.Order.CompactInformationAlgebra.totalFinitePart`. -/
theorem totalFinitePart_def (Φ : Type u) {D : Type v} [Lattice D]
    [CompactInformationAlgebra Φ D] :
    totalFinitePart Φ = ⋃ x : D, finitePart x := rfl

/-- Membership in `totalFinitePart Φ` holds iff `φ ∈ finitePart x` for some domain `x : D`. -/
theorem mem_totalFinitePart_iff {Φ : Type u} {D : Type v} [Lattice D]
    [CompactInformationAlgebra Φ D] {φ : Φ} :
    φ ∈ totalFinitePart Φ ↔ ∃ x : D, φ ∈ finitePart x := by
  simp [totalFinitePart]

section FiberCharacterization

variable {Φ : Type u} {D : Type v} [Lattice D] [CompactInformationAlgebra Φ D]

/-- Membership of `φ : Fiber Φ x` in `finitePart x` viewed in the fiber subtype. -/
@[expose]
def fiberFinitePart (x : D) : Set (Fiber Φ x) :=
  {ψ : Fiber Φ x | ψ.val ∈ finitePart x}

/-- Unfolding equation for `PaperLib.Order.CompactInformationAlgebra.fiberFinitePart`. -/
theorem fiberFinitePart_def (x : D) :
    fiberFinitePart (Φ := Φ) x = {ψ : Fiber Φ x | ψ.val ∈ finitePart x} := rfl

/-- Membership in `fiberFinitePart x` agrees with membership of `ψ.val` in `finitePart x`. -/
theorem mem_fiberFinitePart_iff {x : D} {ψ : Fiber Φ x} :
    ψ ∈ fiberFinitePart x ↔ ψ.val ∈ finitePart x := Iff.rfl

/-- The neutral element of `Fiber Φ x` belongs to `fiberFinitePart x`. -/
theorem neutral_mem_fiberFinitePart (x : D) : Fiber.neutral Φ x ∈ fiberFinitePart x :=
  neutral_mem_finitePart x

/-- `fiberFinitePart x` is closed under binary joins in `Fiber Φ x`. -/
theorem combine_mem_fiberFinitePart {x : D} {φ ψ : Fiber Φ x}
    (hφ : φ ∈ fiberFinitePart x) (hψ : ψ ∈ fiberFinitePart x) :
    φ ⊔ ψ ∈ fiberFinitePart x := by
  change InformationAlgebra.combine φ.val ψ.val ∈ finitePart x
  exact combine_mem_finitePart hφ hψ

/-- The finite elements below any element `φ : Fiber Φ x` form an upward-directed set. -/
theorem directedOn_finitePart_below {x : D} (φ : Fiber Φ x) :
    DirectedOn (· ≤ ·) {ψ : Fiber Φ x | ψ ∈ fiberFinitePart x ∧ ψ ≤ φ} := by
  rintro ψ₁ ⟨hψ₁f, hψ₁le⟩ ψ₂ ⟨hψ₂f, hψ₂le⟩
  refine ⟨ψ₁ ⊔ ψ₂, ⟨combine_mem_fiberFinitePart hψ₁f hψ₂f, sup_le hψ₁le hψ₂le⟩, ?_, ?_⟩
  · exact le_sup_left
  · exact le_sup_right

private theorem isLUB_fiberFinitePart_below {x : D} (φ : Fiber Φ x) :
    IsLUB {ψ : Fiber Φ x | ψ ∈ fiberFinitePart x ∧ ψ ≤ φ} φ := by
  have hraw := isLUB_finitePart_below (x := x) φ.label_eq
  refine ⟨fun ψ hψ ↦ hψ.2, fun c hc ↦ hraw.2 ?_⟩
  rintro ψ ⟨hψf, hψφ⟩
  exact hc (a := ⟨ψ, label_eq_of_mem_finitePart hψf⟩) ⟨hψf, hψφ⟩

/-- **Kohlas's Compactness Characterization**: in a compact information algebra `(Φ, Φ_f, D)`, an
element `φ` of domain `x` is finite (`φ.val ∈ finitePart x`) if and only if `φ` is way below
itself in the domain fiber `Fiber Φ x`. -/
theorem mem_finitePart_iff_wayBelow_self {x : D} (φ : Fiber Φ x) :
    φ.val ∈ finitePart x ↔ _root_.Order.WayBelow φ φ := by
  let _ : PartialOrder Φ := partialOrder Φ D
  constructor
  · intro hφf X u hXne hXdir hXlub hφu
    -- Step 1: Collect finite elements lying below elements of `X` and check directedness.
    let Y : Set (Fiber Φ x) :=
      {ψ : Fiber Φ x | ∃ d ∈ X, ψ ∈ fiberFinitePart x ∧ ψ ≤ d}
    have hYne : Y.Nonempty := by
      obtain ⟨d, hd⟩ := hXne
      exact ⟨Fiber.neutral Φ x, d, hd, neutral_mem_fiberFinitePart x, bot_le⟩
    have hYdir : DirectedOn (· ≤ ·) Y := by
      rintro ψ₁ ⟨d₁, hd₁, hψ₁f, hψ₁d₁⟩ ψ₂ ⟨d₂, hd₂, hψ₂f, hψ₂d₂⟩
      obtain ⟨d, hdX, hd₁d, hd₂d⟩ := hXdir d₁ hd₁ d₂ hd₂
      refine ⟨ψ₁ ⊔ ψ₂, ⟨d, hdX, combine_mem_fiberFinitePart hψ₁f hψ₂f,
        sup_le (hψ₁d₁.trans hd₁d) (hψ₂d₂.trans hd₂d)⟩, ?_, ?_⟩
      · exact le_sup_left
      · exact le_sup_right
    -- Step 2: Take the supremum `vf` of `Y` via convergency and show `u ≤ vf` via density.
    have hYval_sub : Fiber.val '' Y ⊆ finitePart x := by
      rintro _ ⟨ψ, ⟨_, _, hψf, _⟩, rfl⟩
      exact hψf
    have hYval_dir : DirectedOn infoLe (Fiber.val '' Y) := by
      rintro _ ⟨ψ₁, hψ₁, rfl⟩ _ ⟨ψ₂, hψ₂, rfl⟩
      obtain ⟨ψ, hψ, h₁, h₂⟩ := hYdir ψ₁ hψ₁ ψ₂ hψ₂
      exact ⟨ψ.val, ⟨ψ, hψ, rfl⟩, h₁, h₂⟩
    obtain ⟨v, hvlbl, hvlub⟩ :=
      directed_finitePart_has_lub (hYne.image Fiber.val) hYval_sub hYval_dir
    let vf : Fiber Φ x := ⟨v, hvlbl⟩
    have hv_lub_fiber : IsLUB Y vf :=
      (Fiber.isLUB_iff_val_of_nonempty hYne).mpr hvlub
    have huv : u ≤ vf := by
      apply hXlub.2
      intro d hdX
      apply (isLUB_fiberFinitePart_below d).2
      intro ψ ⟨hψf, hψd⟩
      exact hv_lub_fiber.1 ⟨d, hdX, hψf, hψd⟩
    -- Step 3: Apply compactness of `φ` at `vf` and lift the witness back to `X`.
    have hφvf : infoLe φ.val v := hφu.trans huv
    obtain ⟨w, hwY, hφw⟩ := compact_finitePart (hYne.image Fiber.val) hYval_sub hYval_dir
      hvlub hφf hφvf
    rcases hwY with ⟨ψ, ⟨d, hdX, _, hψd⟩, rfl⟩
    exact ⟨d, hdX, infoLe_trans hφw hψd⟩
  · intro hwb
    let X : Set (Fiber Φ x) := {ψ : Fiber Φ x | ψ ∈ fiberFinitePart x ∧ ψ ≤ φ}
    have hXne : X.Nonempty := ⟨Fiber.neutral Φ x, neutral_mem_fiberFinitePart x, bot_le⟩
    have hXdir : DirectedOn (· ≤ ·) X := directedOn_finitePart_below φ
    have hXlub : IsLUB X φ := isLUB_fiberFinitePart_below φ
    obtain ⟨ψ, ⟨hψf, hψφ⟩, hφψ⟩ := hwb φ hXne hXdir hXlub le_rfl
    have heq : φ = ψ := le_antisymm hφψ hψφ
    exact heq ▸ hψf

/-- **Kohlas's Compactness Characterization** (compact-element form): `φ.val ∈ finitePart x` if
and only if `φ` is a compact element of `Fiber Φ x`. -/
theorem mem_finitePart_iff_isCompactElement {x : D} (φ : Fiber Φ x) :
    φ.val ∈ finitePart x ↔ IsCompactElement φ := by
  rw [mem_finitePart_iff_wayBelow_self, _root_.Order.wayBelow_self_iff_isCompactElement]

end FiberCharacterization

end CompactInformationAlgebra

private noncomputable example : InformationAlgebra (LatticeInfo Bool) Bool := inferInstance

end PaperLib.Order
