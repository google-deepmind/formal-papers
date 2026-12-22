module

public import PaperLib.ModelTheory.Algebra.Ring
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.ModelTheory.Semantics.Preservation

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Positive-Existential First-Order Definability and the Addition–Divisibility Language

This module develops general positive-existential first-order definability over arbitrary
first-order languages together with the first-order language of addition and divisibility
`FirstOrder.Language.addDvd` ($\mathcal{L}_{\mathrm{div}} = \{=, 0, 1, +, \mid\}$), its integer
affine combinators, the squaring–multiplication equivalence, and positive-existential translation
from `FirstOrder.Language.ring` to `FirstOrder.Language.addDvd` under standard Lean axioms:

1. **Positive-existential definability (`Set.PosExistDefinable`, `PosExistDefinable₁`,
   `PosExistDefinable₂`, `PosExistDefinable₃`)**: parameter-free characterization, monotonicity in
   parameter sets, inclusion into `Set.Definable`, closure under `∅`, `Set.univ`, `∩`, `∪`,
   `biInter_finset`, `biUnion_finset`, coordinate pullback, finite existential projections, and
   transport along `FirstOrder.Language.Equiv` and `RingEquiv`.
2. **The addition–divisibility language `FirstOrder.Language.addDvd`**: function symbols `0, 1, +`,
   binary divisibility relation `∣`, closed natural-number numeral terms `natAddDvdTerm`, canonical
   structure `instStructureAddDvd`, `RingEquiv` transport `RingEquiv.toAddDvdEquiv`, and computable
   syntax `instComputableLanguageAddDvd`.
3. **Affine combinators, squaring–multiplication equivalence, and $\mathcal{L}_{\mathrm{ring}} \to
   \mathcal{L}_{\mathrm{div}}$ translation**: parameter-free positive-existential definability of
   inhomogeneous integer affine equations and divisibilities (with unary, binary, ternary, unit,
   and associate specializations), equivalence between positive-existential definability of
   squaring and multiplication over $2$-torsion-free commutative rings, and full parameter-free
   positive-existential translation from `Language.ring` to `Language.addDvd`.

## Main declarations

- `Set.PosExistDefinable`, `Set.PosExistDefinable₁`, `Set.PosExistDefinable₂`,
  `Set.PosExistDefinable₃`, `Set.empty_posExistDefinable_iff`, `Set.PosExistDefinable.definable`,
  `Set.PosExistDefinable.mono`, `Set.PosExistDefinable.inter`, `Set.PosExistDefinable.union`,
  `Set.posExistDefinable_biInter_finset`, `Set.posExistDefinable_biUnion_finset`,
  `Set.PosExistDefinable.preimage_comp`, `Set.PosExistDefinable.exists_of_finite`,
  `Set.PosExistDefinable.exists_option`, `Set.PosExistDefinable.of_equiv`,
  `Set.PosExistDefinable.preimage_equiv_eq`, `Set.PosExistDefinable.of_ringEquiv`,
  `Set.PosExistDefinable.of_ringEquiv_addDvd`.
- `FirstOrder.AddDvdFunc`, `FirstOrder.AddDvdRel`, `FirstOrder.Language.addDvd`,
  `FirstOrder.AddDvd.natAddDvdTerm`, `FirstOrder.AddDvd.addDvdRelFormula`,
  `FirstOrder.AddDvd.instStructureAddDvd`, `FirstOrder.AddDvd.instComputableLanguageAddDvd`,
  `RingEquiv.toAddDvdEquiv`.
- `FirstOrder.AddDvd.empty_posExistDefinable_intAffineEq`,
  `FirstOrder.AddDvd.empty_posExistDefinable_intAffineDvd`,
  `FirstOrder.AddDvd.empty_posExistDefinable₁_isUnit`,
  `FirstOrder.AddDvd.empty_posExistDefinable₂_dvd_and_dvd`,
  `FirstOrder.AddDvd.empty_posExistDefinable₂_sq_of_mul`,
  `FirstOrder.AddDvd.empty_posExistDefinable₃_mul_of_sq`,
  `FirstOrder.AddDvd.empty_posExistDefinable₃_mul_of_sq_of_isAddTorsionFree`,
  `FirstOrder.AddDvd.empty_posExistDefinable₂_sq_iff_empty_posExistDefinable₃_mul`,
  `FirstOrder.AddDvd.posExistDefinable_addDvd_of_ring`,
  `FirstOrder.AddDvd.posExistDefinable₁_addDvd_of_ring`.

## References

* Natalia Hormazábal, Carlos Martínez-Ranero, *The Diophantine problem for addition and
  divisibility for rings of $S$-integers of quadratic imaginary extensions of $\mathbb{Q}$*,
  arXiv:2510.15758 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

/-! ### 1. Positive-Existential First-Order Definability -/

namespace Set

section PosExistDefinable

variable {M : Type*} (A : Set M) (L : FirstOrder.Language) [L.Structure M]
variable {α : Type*} {β : Type*}

/-- A subset `s : Set (α → M)` is *positive-existentially definable over `A`* in `L` if it is cut
out by a positive-existential formula `φ : L[[A]].Formula α`. -/
def PosExistDefinable (s : Set (α → M)) : Prop :=
  ∃ φ : L[[A]].Formula α, φ.IsPositiveExistential ∧ s = Set.ofPred φ.Realize

/-- Definitional equation for `Set.PosExistDefinable`. -/
theorem posExistDefinable_def (s : Set (α → M)) :
    A.PosExistDefinable L s =
      (∃ φ : L[[A]].Formula α, φ.IsPositiveExistential ∧ s = Set.ofPred φ.Realize) := rfl

omit [L.Structure M] in
/-- Membership characterization of `Set.PosExistDefinable`. -/
@[simp, grind =]
theorem posExistDefinable_iff {A : Set M} {L : FirstOrder.Language} [L.Structure M]
    {s : Set (α → M)} :
    A.PosExistDefinable L s ↔
      ∃ φ : L[[A]].Formula α, φ.IsPositiveExistential ∧ s = Set.ofPred φ.Realize := Iff.rfl

/-- Unary positive-existential definability for `s : Set M`. -/
def PosExistDefinable₁ (s : Set M) : Prop :=
  A.PosExistDefinable L {x : Fin 1 → M | x 0 ∈ s}

/-- Definitional equation for `Set.PosExistDefinable₁`. -/
theorem posExistDefinable₁_def (s : Set M) :
    A.PosExistDefinable₁ L s = A.PosExistDefinable L {x : Fin 1 → M | x 0 ∈ s} := rfl

omit [L.Structure M] in
/-- Unfolding equivalence for `Set.PosExistDefinable₁`. -/
@[simp, grind =]
theorem posExistDefinable₁_iff {A : Set M} {L : FirstOrder.Language} [L.Structure M]
    {s : Set M} :
    A.PosExistDefinable₁ L s ↔ A.PosExistDefinable L {x : Fin 1 → M | x 0 ∈ s} := Iff.rfl

/-- Binary positive-existential definability for `s : Set (M × M)`. -/
def PosExistDefinable₂ (s : Set (M × M)) : Prop :=
  A.PosExistDefinable L {x : Fin 2 → M | (x 0, x 1) ∈ s}

/-- Definitional equation for `Set.PosExistDefinable₂`. -/
theorem posExistDefinable₂_def (s : Set (M × M)) :
    A.PosExistDefinable₂ L s = A.PosExistDefinable L {x : Fin 2 → M | (x 0, x 1) ∈ s} := rfl

omit [L.Structure M] in
/-- Unfolding equivalence for `Set.PosExistDefinable₂`. -/
@[simp, grind =]
theorem posExistDefinable₂_iff {A : Set M} {L : FirstOrder.Language} [L.Structure M]
    {s : Set (M × M)} :
    A.PosExistDefinable₂ L s ↔ A.PosExistDefinable L {x : Fin 2 → M | (x 0, x 1) ∈ s} := Iff.rfl

/-- Ternary positive-existential definability for `s : Set (M × M × M)`. -/
def PosExistDefinable₃ (s : Set (M × M × M)) : Prop :=
  A.PosExistDefinable L {x : Fin 3 → M | (x 0, x 1, x 2) ∈ s}

/-- Definitional equation for `Set.PosExistDefinable₃`. -/
theorem posExistDefinable₃_def (s : Set (M × M × M)) :
    A.PosExistDefinable₃ L s = A.PosExistDefinable L {x : Fin 3 → M | (x 0, x 1, x 2) ∈ s} := rfl

omit [L.Structure M] in
/-- Unfolding equivalence for `Set.PosExistDefinable₃`. -/
@[simp, grind =]
theorem posExistDefinable₃_iff {A : Set M} {L : FirstOrder.Language} [L.Structure M]
    {s : Set (M × M × M)} :
    A.PosExistDefinable₃ L s ↔
      A.PosExistDefinable L {x : Fin 3 → M | (x 0, x 1, x 2) ∈ s} := Iff.rfl

variable {A L}

/-- Every positive-existentially definable set is first-order definable (`Set.Definable`). -/
theorem PosExistDefinable.definable {s : Set (α → M)} (hs : A.PosExistDefinable L s) :
    A.Definable L s :=
  let ⟨φ, _, hφ⟩ := hs
  ⟨φ, hφ⟩

/-- Every unary positive-existentially definable set is `Set.Definable₁`. -/
theorem PosExistDefinable₁.definable₁ {s : Set M} (hs : A.PosExistDefinable₁ L s) :
    A.Definable₁ L s := hs.definable

/-- Every binary positive-existentially definable set is `Set.Definable₂`. -/
theorem PosExistDefinable₂.definable₂ {s : Set (M × M)} (hs : A.PosExistDefinable₂ L s) :
    A.Definable₂ L s := hs.definable

/-- Congruence rewriting for `Set.PosExistDefinable`. -/
theorem PosExistDefinable.congr {s t : Set (α → M)} (hs : A.PosExistDefinable L s) (hst : s = t) :
    A.PosExistDefinable L t := hst ▸ hs

/-- Congruence rewriting for `Set.PosExistDefinable₁`. -/
theorem PosExistDefinable₁.congr {s t : Set M} (hs : A.PosExistDefinable₁ L s) (hst : s = t) :
    A.PosExistDefinable₁ L t := hst ▸ hs

/-- Congruence rewriting for `Set.PosExistDefinable₂`. -/
theorem PosExistDefinable₂.congr {s t : Set (M × M)} (hs : A.PosExistDefinable₂ L s)
    (hst : s = t) : A.PosExistDefinable₂ L t := hst ▸ hs

/-- Congruence rewriting for `Set.PosExistDefinable₃`. -/
theorem PosExistDefinable₃.congr {s t : Set (M × M × M)} (hs : A.PosExistDefinable₃ L s)
    (hst : s = t) : A.PosExistDefinable₃ L t := hst ▸ hs

end PosExistDefinable

/-- Positive-existential definability pushes forward along language expansions on `M`. -/
theorem PosExistDefinable.map_expansion {M α : Type*} {A : Set M} {L : FirstOrder.Language}
    {L' : FirstOrder.Language} [L.Structure M] (sL' : L'.Structure M)
    {s : Set (α → M)} (h : A.PosExistDefinable L s) (ϕ : L →ᴸ L')
    [@LHom.IsExpansionOn L L' ϕ M _ sL'] :
    @PosExistDefinable M A L' sL' α s := by
  let _ := sL'
  obtain ⟨ψ, hψ, rfl⟩ := h
  refine ⟨(ϕ.addConstants A).onFormula ψ, hψ.onBoundedFormula _, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, LHom.realize_onFormula]

section PosExistDefinable

variable {M : Type*} {A : Set M} {L : FirstOrder.Language} [L.Structure M]
variable {α : Type*} {β : Type*}

/-- Parameter-free positive-existential definability is equivalent to definability by a
positive-existential formula in `L` itself. -/
theorem empty_posExistDefinable_iff {s : Set (α → M)} :
    (∅ : Set M).PosExistDefinable L s ↔
      ∃ φ : L.Formula α, φ.IsPositiveExistential ∧ s = Set.ofPred φ.Realize := by
  rw [posExistDefinable_iff]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    let ϕ : L[[(∅ : Set M)]] →ᴸ L :=
      LHom.sumElim (LHom.id L) (LHom.ofIsEmpty (Language.constantsOn (∅ : Set M)) L)
    let _ : ϕ.IsExpansionOn M :=
      ⟨fun {n} f x ↦ by
        rcases f with f | f
        · rfl
        · cases n <;> exact isEmptyElim f,
       fun {n} R x ↦ by
        rcases R with R | R
        · rfl
        · exact isEmptyElim R⟩
    exact ⟨ϕ.onFormula ψ, hψ.onBoundedFormula ϕ, (LHom.setOfPred_realize_onFormula ϕ ψ).symm⟩
  · rintro ⟨φ, hφ, rfl⟩
    let ι : L →ᴸ L[[(∅ : Set M)]] := L.lhomWithConstants (∅ : Set M)
    exact ⟨ι.onFormula φ, hφ.onBoundedFormula ι, (LHom.setOfPred_realize_onFormula ι φ).symm⟩

/-- Unfolding characterization of parameter-free unary positive-existential definability. -/
theorem empty_posExistDefinable₁_iff {s : Set M} :
    (∅ : Set M).PosExistDefinable₁ L s ↔
      ∃ φ : L.Formula (Fin 1), φ.IsPositiveExistential ∧ ∀ x : M, x ∈ s ↔ φ.Realize ![x] := by
  rw [posExistDefinable₁_iff, empty_posExistDefinable_iff]
  refine ⟨fun ⟨φ, hφ, h⟩ ↦ ⟨φ, hφ, fun x ↦ ?_⟩, fun ⟨φ, hφ, h⟩ ↦ ⟨φ, hφ, ?_⟩⟩
  · have hx := Set.ext_iff.mp h ![x]
    simpa only [Set.mem_ofPred_eq, Matrix.cons_val_zero] using hx
  · ext v
    have hv : ![v 0] = v := funext fun i ↦ by fin_cases i; rfl
    change v 0 ∈ s ↔ φ.Realize v
    rw [h (v 0), hv]

/-- Unfolding characterization of parameter-free binary positive-existential definability. -/
theorem empty_posExistDefinable₂_iff {s : Set (M × M)} :
    (∅ : Set M).PosExistDefinable₂ L s ↔
      ∃ φ : L.Formula (Fin 2), φ.IsPositiveExistential ∧
        ∀ x y : M, (x, y) ∈ s ↔ φ.Realize ![x, y] := by
  rw [posExistDefinable₂_iff, empty_posExistDefinable_iff]
  refine ⟨fun ⟨φ, hφ, h⟩ ↦ ⟨φ, hφ, fun x y ↦ ?_⟩, fun ⟨φ, hφ, h⟩ ↦ ⟨φ, hφ, ?_⟩⟩
  · have hx := Set.ext_iff.mp h ![x, y]
    simpa only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] using hx
  · ext v
    have hv : ![v 0, v 1] = v := funext fun i ↦ by fin_cases i <;> rfl
    change (v 0, v 1) ∈ s ↔ φ.Realize v
    rw [h (v 0) (v 1), hv]

/-- Unfolding characterization of parameter-free ternary positive-existential definability. -/
theorem empty_posExistDefinable₃_iff {s : Set (M × M × M)} :
    (∅ : Set M).PosExistDefinable₃ L s ↔
      ∃ φ : L.Formula (Fin 3), φ.IsPositiveExistential ∧
        ∀ x y z : M, (x, y, z) ∈ s ↔ φ.Realize ![x, y, z] := by
  rw [posExistDefinable₃_iff, empty_posExistDefinable_iff]
  refine ⟨fun ⟨φ, hφ, h⟩ ↦ ⟨φ, hφ, fun x y z ↦ ?_⟩, fun ⟨φ, hφ, h⟩ ↦ ⟨φ, hφ, ?_⟩⟩
  · have hx := Set.ext_iff.mp h ![x, y, z]
    simpa only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] using hx
  · ext v
    have hv : ![v 0, v 1, v 2] = v := funext fun i ↦ by fin_cases i <;> rfl
    change (v 0, v 1, v 2) ∈ s ↔ φ.Realize v
    rw [h (v 0) (v 1) (v 2), hv]

/-- Positive-existential definability over `A` coincides with parameter-free positive-existential
definability in `L[[A]]`. -/
theorem posExistDefinable_iff_empty_posExistDefinable_with_params {s : Set (α → M)} :
    A.PosExistDefinable L s ↔ (∅ : Set M).PosExistDefinable L[[A]] s :=
  empty_posExistDefinable_iff.symm

/-- Monotonicity of positive-existential definability with respect to parameter sets. -/
theorem PosExistDefinable.mono {B : Set M} {s : Set (α → M)} (hAs : A.PosExistDefinable L s)
    (hAB : A ⊆ B) : B.PosExistDefinable L s := by
  rw [posExistDefinable_iff_empty_posExistDefinable_with_params] at *
  exact hAs.map_expansion inferInstance (L.lhomWithConstantsMap (Set.inclusion hAB))

/-- Parameter-free positive-existentially definable sets are positive-existentially definable over
any parameter set `A`. -/
theorem PosExistDefinable.of_empty {s : Set (α → M)} (hs : (∅ : Set M).PosExistDefinable L s) :
    A.PosExistDefinable L s := hs.mono (Set.empty_subset A)

/-- The empty subset is positive-existentially definable. -/
theorem posExistDefinable_empty : A.PosExistDefinable L (∅ : Set (α → M)) :=
  ⟨⊥, .bot, by ext; simp⟩

/-- The full space `Set.univ` is positive-existentially definable. -/
theorem posExistDefinable_univ : A.PosExistDefinable L (Set.univ : Set (α → M)) :=
  ⟨⊤, .top, by ext; simp⟩

/-- Binary intersection preserves positive-existential definability. -/
theorem PosExistDefinable.inter {f g : Set (α → M)} (hf : A.PosExistDefinable L f)
    (hg : A.PosExistDefinable L g) : A.PosExistDefinable L (f ∩ g) := by
  rcases hf with ⟨φ, hφ, rfl⟩
  rcases hg with ⟨θ, hθ, rfl⟩
  exact ⟨φ ⊓ θ, hφ.inf hθ, by ext; simp⟩

/-- Binary union preserves positive-existential definability. -/
theorem PosExistDefinable.union {f g : Set (α → M)} (hf : A.PosExistDefinable L f)
    (hg : A.PosExistDefinable L g) : A.PosExistDefinable L (f ∪ g) := by
  rcases hf with ⟨φ, hφ, rfl⟩
  rcases hg with ⟨θ, hθ, rfl⟩
  exact ⟨φ ⊔ θ, hφ.sup hθ, by ext; simp⟩

/-- Finite `Finset` intersections preserve positive-existential definability. -/
theorem posExistDefinable_biInter_finset {ι : Type*} {f : ι → Set (α → M)}
    (hf : ∀ i, A.PosExistDefinable L (f i)) (s : Finset ι) :
    A.PosExistDefinable L (⋂ i ∈ s, f i) := by
  classical
  refine Finset.induction ?_ (fun i s _ h ↦ ?_) s
  · simpa only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ] using
      (posExistDefinable_univ : A.PosExistDefinable L Set.univ)
  · simpa only [Finset.set_biInter_insert] using (hf i).inter h

/-- Finite `Finset` unions preserve positive-existential definability. -/
theorem posExistDefinable_biUnion_finset {ι : Type*} {f : ι → Set (α → M)}
    (hf : ∀ i, A.PosExistDefinable L (f i)) (s : Finset ι) :
    A.PosExistDefinable L (⋃ i ∈ s, f i) := by
  classical
  refine Finset.induction ?_ (fun i s _ h ↦ ?_) s
  · simpa only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] using
      (posExistDefinable_empty : A.PosExistDefinable L ∅)
  · simpa only [Finset.set_biUnion_insert] using (hf i).union h

/-- Coordinate pullback along `f : α → β` preserves positive-existential definability. -/
theorem PosExistDefinable.preimage_comp (f : α → β) {s : Set (α → M)}
    (h : A.PosExistDefinable L s) :
    A.PosExistDefinable L ((fun g : β → M ↦ g ∘ f) ⁻¹' s) := by
  obtain ⟨φ, hφ, rfl⟩ := h
  refine ⟨φ.relabel f, hφ.relabel _, ?_⟩
  ext
  simp only [Set.preimage_ofPred_eq, Set.mem_ofPred_eq, Formula.realize_relabel]

private lemma isPositiveExistential_iExs [Finite β] {L₀ : FirstOrder.Language}
    {φ : L₀.Formula (α ⊕ β)} (hφ : φ.IsPositiveExistential) :
    (φ.iExs β).IsPositiveExistential := by
  unfold Formula.iExs
  exact (hφ.relabel _).exs

/-- Finite existential projections preserve positive-existential definability. -/
theorem PosExistDefinable.exists_of_finite [Finite β] {S : Set ((α ⊕ β) → M)}
    (hS : A.PosExistDefinable L S) :
    A.PosExistDefinable L {v : α → M | ∃ u : β → M, Sum.elim v u ∈ S} := by
  obtain ⟨φ, hφ, rfl⟩ := hS
  refine ⟨φ.iExs β, isPositiveExistential_iExs hφ, ?_⟩
  ext v
  simp [Formula.realize_iExs]

/-- Single-witness existential projection along `Option α` preserves positive-existential
definability. -/
theorem PosExistDefinable.exists_option {S : Set (Option α → M)} (hS : A.PosExistDefinable L S) :
    A.PosExistDefinable L {v : α → M | ∃ y : M, Option.elim' y v ∈ S} := by
  let e : α ⊕ Unit ≃ Option α :=
    { toFun := fun | .inl a => some a | .inr () => none
      invFun := fun | none => .inr () | some a => .inl a
      left_inv := fun | .inl _ => rfl | .inr () => rfl
      right_inv := fun | none => rfl | some _ => rfl }
  have hPre : A.PosExistDefinable L ((fun g : α ⊕ Unit → M ↦ g ∘ e.symm) ⁻¹' S) :=
    hS.preimage_comp e.symm
  refine (hPre.exists_of_finite).congr ?_
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u (), ?_⟩, fun ⟨y, hy⟩ ↦ ⟨fun _ ↦ y, ?_⟩⟩
  · convert hu using 1
    ext x
    cases x <;> rfl
  · convert hy using 1
    ext x
    cases x <;> rfl

/-- Unary `PosExistDefinable₁` sets are closed under intersection. -/
theorem PosExistDefinable₁.inter {s t : Set M} (hs : A.PosExistDefinable₁ L s)
    (ht : A.PosExistDefinable₁ L t) : A.PosExistDefinable₁ L (s ∩ t) :=
  (PosExistDefinable.inter hs ht).congr (by ext x; rfl)

/-- Unary `PosExistDefinable₁` sets are closed under union. -/
theorem PosExistDefinable₁.union {s t : Set M} (hs : A.PosExistDefinable₁ L s)
    (ht : A.PosExistDefinable₁ L t) : A.PosExistDefinable₁ L (s ∪ t) :=
  (PosExistDefinable.union hs ht).congr (by ext x; rfl)

/-- Binary `PosExistDefinable₂` sets are closed under intersection. -/
theorem PosExistDefinable₂.inter {s t : Set (M × M)} (hs : A.PosExistDefinable₂ L s)
    (ht : A.PosExistDefinable₂ L t) : A.PosExistDefinable₂ L (s ∩ t) :=
  (PosExistDefinable.inter hs ht).congr (by ext x; rfl)

/-- Binary `PosExistDefinable₂` sets are closed under union. -/
theorem PosExistDefinable₂.union {s t : Set (M × M)} (hs : A.PosExistDefinable₂ L s)
    (ht : A.PosExistDefinable₂ L t) : A.PosExistDefinable₂ L (s ∪ t) :=
  (PosExistDefinable.union hs ht).congr (by ext x; rfl)

/-- Ternary `PosExistDefinable₃` sets are closed under intersection. -/
theorem PosExistDefinable₃.inter {s t : Set (M × M × M)} (hs : A.PosExistDefinable₃ L s)
    (ht : A.PosExistDefinable₃ L t) : A.PosExistDefinable₃ L (s ∩ t) :=
  (PosExistDefinable.inter hs ht).congr (by ext x; rfl)

/-- Ternary `PosExistDefinable₃` sets are closed under union. -/
theorem PosExistDefinable₃.union {s t : Set (M × M × M)} (hs : A.PosExistDefinable₃ L s)
    (ht : A.PosExistDefinable₃ L t) : A.PosExistDefinable₃ L (s ∪ t) :=
  (PosExistDefinable.union hs ht).congr (by ext x; rfl)

/-- Parameter-free `PosExistDefinable` is transported along any `L`-equivalence `e : M ≃[L] N`. -/
theorem PosExistDefinable.of_equiv {N : Type*} [L.Structure N] (e : M ≃[L] N)
    {s : Set (α → M)} (hs : (∅ : Set M).PosExistDefinable L s) :
    (∅ : Set N).PosExistDefinable L {v : α → N | e.symm ∘ v ∈ s} := by
  rw [empty_posExistDefinable_iff] at hs ⊢
  obtain ⟨φ, hφ, rfl⟩ := hs
  refine ⟨φ, hφ, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, StrongHomClass.realize_formula]

/-- Parameter-free `PosExistDefinable₁` is transported along any `L`-equivalence `e : M ≃[L] N`. -/
theorem PosExistDefinable₁.of_equiv {N : Type*} [L.Structure N] (e : M ≃[L] N)
    {s : Set M} (hs : (∅ : Set M).PosExistDefinable₁ L s) :
    (∅ : Set N).PosExistDefinable₁ L {y : N | e.symm y ∈ s} :=
  (PosExistDefinable.of_equiv e hs).congr (by ext x; rfl)

/-- Parameter-free `PosExistDefinable₂` is transported along any `L`-equivalence `e : M ≃[L] N`. -/
theorem PosExistDefinable₂.of_equiv {N : Type*} [L.Structure N] (e : M ≃[L] N)
    {s : Set (M × M)} (hs : (∅ : Set M).PosExistDefinable₂ L s) :
    (∅ : Set N).PosExistDefinable₂ L {p : N × N | (e.symm p.1, e.symm p.2) ∈ s} :=
  (PosExistDefinable.of_equiv e hs).congr (by ext x; rfl)

/-- Parameter-free `PosExistDefinable₃` is transported along any `L`-equivalence `e : M ≃[L] N`. -/
theorem PosExistDefinable₃.of_equiv {N : Type*} [L.Structure N] (e : M ≃[L] N)
    {s : Set (M × M × M)} (hs : (∅ : Set M).PosExistDefinable₃ L s) :
    (∅ : Set N).PosExistDefinable₃ L
      {t : N × N × N | (e.symm t.1, e.symm t.2.1, e.symm t.2.2) ∈ s} :=
  (PosExistDefinable.of_equiv e hs).congr (by ext x; rfl)

/-- Automorphism invariance for parameter-free positive-existential definability. -/
theorem PosExistDefinable.preimage_equiv_eq {s : Set (α → M)}
    (hs : (∅ : Set M).PosExistDefinable L s) (e : M ≃[L] M) :
    {v : α → M | e ∘ v ∈ s} = s := by
  rw [empty_posExistDefinable_iff] at hs
  obtain ⟨φ, _, rfl⟩ := hs
  ext v
  simp only [Set.mem_ofPred_eq, StrongHomClass.realize_formula]

end PosExistDefinable

end Set

/-! ### 2. The First-Order Language of Addition and Divisibility -/

namespace FirstOrder

/-- Function symbols for the language of addition and divisibility: `0`, `1`, and `+`. -/
inductive AddDvdFunc : ℕ → Type
  /-- Nullary constant `0`. -/
  | zero : AddDvdFunc 0
  /-- Nullary constant `1`. -/
  | one : AddDvdFunc 0
  /-- Binary addition `+`. -/
  | add : AddDvdFunc 2
  deriving DecidableEq

/-- Relation symbols for the language of addition and divisibility: binary divisibility `∣`. -/
inductive AddDvdRel : ℕ → Type
  /-- Binary divisibility relation `∣`. -/
  | dvd : AddDvdRel 2
  deriving DecidableEq

/-- The first-order language $\mathcal{L}_{\mathrm{div}} = \{=, 0, 1, +, \mid\}$ of addition and
divisibility. -/
def Language.addDvd : Language.{0, 0} where
  Functions := AddDvdFunc
  Relations := AddDvdRel

/-- Definitional equation for `FirstOrder.Language.addDvd`. -/
theorem Language.addDvd_def :
    Language.addDvd = ⟨AddDvdFunc, AddDvdRel⟩ := rfl

namespace AddDvd

open Language Structure BoundedFormula

/-- `0` symbol viewed as a `Language.addDvd.Functions 0` constant. -/
abbrev zeroFunc : Language.addDvd.Functions 0 := AddDvdFunc.zero

/-- `1` symbol viewed as a `Language.addDvd.Functions 0` constant. -/
abbrev oneFunc : Language.addDvd.Functions 0 := AddDvdFunc.one

/-- `+` symbol viewed as a `Language.addDvd.Functions 2` operation. -/
abbrev addFunc : Language.addDvd.Functions 2 := AddDvdFunc.add

/-- `∣` symbol viewed as a `Language.addDvd.Relations 2` relation. -/
abbrev dvdRel : Language.addDvd.Relations 2 := AddDvdRel.dvd

instance instZeroTerm (α : Type*) : Zero (Language.addDvd.Term α) :=
  ⟨Constants.term zeroFunc⟩

/-- Definitional equation for `0 : Language.addDvd.Term α`. -/
theorem zero_term_def (α : Type*) :
    (0 : Language.addDvd.Term α) = Constants.term zeroFunc := rfl

instance instOneTerm (α : Type*) : One (Language.addDvd.Term α) :=
  ⟨Constants.term oneFunc⟩

/-- Definitional equation for `1 : Language.addDvd.Term α`. -/
theorem one_term_def (α : Type*) :
    (1 : Language.addDvd.Term α) = Constants.term oneFunc := rfl

instance instAddTerm (α : Type*) : Add (Language.addDvd.Term α) :=
  ⟨addFunc.apply₂⟩

/-- Definitional equation for `t₁ + t₂` in `Language.addDvd.Term α`. -/
theorem add_term_def (α : Type*) (t₁ t₂ : Language.addDvd.Term α) :
    t₁ + t₂ = addFunc.apply₂ t₁ t₂ := rfl

/-- Closed numeral term in `Language.addDvd` representing a natural number `n : ℕ`. -/
def natAddDvdTerm {α : Type*} : ℕ → Language.addDvd.Term α
  | 0 => 0
  | n + 1 => natAddDvdTerm n + 1

/-- Definitional characterization of `natAddDvdTerm` at `0`. -/
@[simp, grind =]
theorem natAddDvdTerm_zero {α : Type*} : (natAddDvdTerm 0 : Language.addDvd.Term α) = 0 := rfl

/-- Definitional recurrence for `natAddDvdTerm` at `n + 1`. -/
@[simp, grind =]
theorem natAddDvdTerm_succ {α : Type*} (n : ℕ) :
    (natAddDvdTerm (n + 1) : Language.addDvd.Term α) = natAddDvdTerm n + 1 := rfl

/-- Atomic divisibility bounded formula `t₁ ∣ t₂` in `Language.addDvd`. -/
def addDvdRelFormula {α : Type*} {n : ℕ} (t₁ t₂ : Language.addDvd.Term (α ⊕ Fin n)) :
    Language.addDvd.BoundedFormula α n :=
  dvdRel.boundedFormula₂ t₁ t₂

/-- Definitional equation for `addDvdRelFormula`. -/
theorem addDvdRelFormula_def {α : Type*} {n : ℕ} (t₁ t₂ : Language.addDvd.Term (α ⊕ Fin n)) :
    addDvdRelFormula t₁ t₂ = dvdRel.boundedFormula₂ t₁ t₂ := rfl

/-- Atomic divisibility formula `t₁ ∣ t₂` is atomic. -/
theorem isAtomic_addDvdRelFormula {α : Type*} {n : ℕ}
    (t₁ t₂ : Language.addDvd.Term (α ⊕ Fin n)) : (addDvdRelFormula t₁ t₂).IsAtomic :=
  .rel _ _

/-- Atomic divisibility formula `t₁ ∣ t₂` is positive existential. -/
theorem isPositiveExistential_addDvdRelFormula {α : Type*} {n : ℕ}
    (t₁ t₂ : Language.addDvd.Term (α ⊕ Fin n)) :
    (addDvdRelFormula t₁ t₂).IsPositiveExistential :=
  (isAtomic_addDvdRelFormula t₁ t₂).isPositiveExistential

/-- Canonical `Language.addDvd.Structure` on any type equipped with `0, 1, +, ∣`. -/
instance instStructureAddDvd (M : Type*) [Zero M] [One M] [Add M] [Dvd M] :
    Language.addDvd.Structure M where
  funMap {n} f :=
    match n, f with
    | _, .zero => fun _ ↦ 0
    | _, .one => fun _ ↦ 1
    | _, .add => fun x ↦ x 0 + x 1
  RelMap {n} r :=
    match n, r with
    | _, .dvd => fun x ↦ x 0 ∣ x 1

/-- Realization of `0 : Language.addDvd.Term α` evaluates to `0`. -/
@[simp, grind =]
theorem realize_zero {M α : Type*} [Zero M] [One M] [Add M] [Dvd M] (v : α → M) :
    (0 : Language.addDvd.Term α).realize v = 0 := rfl

/-- Realization of `1 : Language.addDvd.Term α` evaluates to `1`. -/
@[simp, grind =]
theorem realize_one {M α : Type*} [Zero M] [One M] [Add M] [Dvd M] (v : α → M) :
    (1 : Language.addDvd.Term α).realize v = 1 := rfl

/-- Realization of `t₁ + t₂` in `Language.addDvd` evaluates to addition in `M`. -/
@[simp, grind =]
theorem realize_add {M α : Type*} [Zero M] [One M] [Add M] [Dvd M]
    (t₁ t₂ : Language.addDvd.Term α) (v : α → M) :
    (t₁ + t₂).realize v = t₁.realize v + t₂.realize v := by
  simp [add_term_def, funMap]

/-- Realization of `natAddDvdTerm n` evaluates to `(n : M)` in any `AddMonoidWithOne M`. -/
@[simp, grind =]
theorem realize_natAddDvdTerm {M α : Type*} [AddMonoidWithOne M] [Dvd M]
    (n : ℕ) (v : α → M) : (natAddDvdTerm n).realize v = (n : M) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Realization of `addDvdRelFormula t₁ t₂` evaluates to `t₁.realize ∣ t₂.realize`. -/
@[simp, grind =]
theorem realize_addDvdRelFormula {M α : Type*} [Zero M] [One M] [Add M] [Dvd M]
    {n : ℕ} (t₁ t₂ : Language.addDvd.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (addDvdRelFormula t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) ∣ t₂.realize (Sum.elim v xs) := by
  simp [addDvdRelFormula, RelMap]

/-- `Language.addDvd` is a computable first-order language with explicit symbol codes. -/
instance instComputableLanguageAddDvd : ComputableLanguage Language.addDvd where
  encodeFunc f := AddDvdFunc.casesOn f 0 1 2
  encodeRel r := AddDvdRel.casesOn r 0
  encodeFunc_injective {_} f g h := by
    cases (f : AddDvdFunc _) <;> cases (g : AddDvdFunc _) <;> first | rfl | cases h
  encodeRel_injective {_} r s _ := by
    cases (r : AddDvdRel _)
    cases (s : AddDvdRel _)
    rfl
  computablePred_funcRange := by
    have hp : PrimrecPred fun p : ℕ × ℕ ↦
        (p.1 = 0 ∧ (p.2 = 0 ∨ p.2 = 1)) ∨ (p.1 = 2 ∧ p.2 = 2) :=
      ((Primrec.eq.comp Primrec.fst (Primrec.const 0)).and
        ((Primrec.eq.comp Primrec.snd (Primrec.const 0)).or
          (Primrec.eq.comp Primrec.snd (Primrec.const 1)))).or
        ((Primrec.eq.comp Primrec.fst (Primrec.const 2)).and
          (Primrec.eq.comp Primrec.snd (Primrec.const 2)))
    refine hp.computablePred.of_eq fun ⟨n, c⟩ ↦ ⟨?_, ?_⟩
    · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨AddDvdFunc.zero, rfl⟩
      · exact ⟨AddDvdFunc.one, rfl⟩
      · exact ⟨AddDvdFunc.add, rfl⟩
    · rintro ⟨f, hc⟩
      dsimp at f hc ⊢
      subst hc
      cases (f : AddDvdFunc n) <;> simp
  computablePred_relRange := by
    have hp : PrimrecPred fun p : ℕ × ℕ ↦ p.1 = 2 ∧ p.2 = 0 :=
      (Primrec.eq.comp Primrec.fst (Primrec.const 2)).and
        (Primrec.eq.comp Primrec.snd (Primrec.const 0))
    refine hp.computablePred.of_eq fun ⟨n, c⟩ ↦ ⟨?_, ?_⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨AddDvdRel.dvd, rfl⟩
    · rintro ⟨r, hc⟩
      dsimp at r hc ⊢
      subst hc
      cases (r : AddDvdRel n); simp

end AddDvd

end FirstOrder

/-- Every ring isomorphism `e : R ≃+* S` induces a `Language.addDvd`-equivalence `R ≃[addDvd] S`. -/
def RingEquiv.toAddDvdEquiv {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) : R ≃[Language.addDvd] S where
  toEquiv := e.toEquiv
  map_fun' {n} f x := by
    cases f with
    | zero => exact map_zero e
    | one => exact map_one e
    | add => exact map_add e (x 0) (x 1)
  map_rel' {n} r x := by
    cases r with
    | dvd =>
      change e (x 0) ∣ e (x 1) ↔ x 0 ∣ x 1
      exact ⟨fun ⟨c, hc⟩ ↦ ⟨e.symm c, e.injective (by simp [hc])⟩,
        fun ⟨c, hc⟩ ↦ ⟨e c, by simp [hc]⟩⟩

/-- Underlying function of `e.toAddDvdEquiv` is `e`. -/
@[simp, grind =]
theorem RingEquiv.toAddDvdEquiv_apply {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) (x : R) : e.toAddDvdEquiv x = e x := rfl

/-- Symmetric inverse of `e.toAddDvdEquiv` applies `e.symm`. -/
@[simp, grind =]
theorem RingEquiv.toAddDvdEquiv_symm_apply {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) (y : S) : e.toAddDvdEquiv.symm y = e.symm y := rfl

/-! ### 3. Transport, `Language.addDvd` Combinators, and Squaring–Multiplication Equivalence -/

namespace Set

/-- Parameter-free `Language.ring` positive-existential definability transports along
`RingEquiv`. -/
theorem PosExistDefinable.of_ringEquiv {R S α : Type*} [NonAssocRing R] [NonAssocRing S]
    [FirstOrder.Ring.CompatibleRing R] [FirstOrder.Ring.CompatibleRing S]
    (e : R ≃+* S) {s : Set (α → R)} (hs : (∅ : Set R).PosExistDefinable Language.ring s) :
    (∅ : Set S).PosExistDefinable Language.ring {v : α → S | e.symm ∘ v ∈ s} :=
  hs.of_equiv (FirstOrder.Ring.languageEquivEquivRingEquiv.symm e)

/-- Parameter-free `Language.addDvd` positive-existential definability transports along
`RingEquiv`. -/
theorem PosExistDefinable.of_ringEquiv_addDvd {R S α : Type*} [Semiring R]
    [Semiring S] (e : R ≃+* S) {s : Set (α → R)}
    (hs : (∅ : Set R).PosExistDefinable Language.addDvd s) :
    (∅ : Set S).PosExistDefinable Language.addDvd {v : α → S | e.symm ∘ v ∈ s} :=
  hs.of_equiv e.toAddDvdEquiv

end Set

namespace FirstOrder.AddDvd

open Language Structure BoundedFormula

section AffineCombinators

private def nsmulTerm {α : Type*} (t : Language.addDvd.Term α) : ℕ → Language.addDvd.Term α
  | 0 => 0
  | n + 1 => nsmulTerm t n + t

private lemma realize_nsmulTerm {M α : Type*} [AddCommMonoidWithOne M] [Dvd M]
    (t : Language.addDvd.Term α) (n : ℕ) (v : α → M) :
    (nsmulTerm t n).realize v = n • t.realize v := by
  induction n with
  | zero => simp [nsmulTerm]
  | succ n ih => simp [nsmulTerm, ih, add_nsmul]

private def listSumTerm {α : Type*} : List (Language.addDvd.Term α) → Language.addDvd.Term α
  | [] => 0
  | t :: ts => t + listSumTerm ts

private lemma realize_listSumTerm {M α : Type*} [AddCommMonoidWithOne M] [Dvd M]
    (ts : List (Language.addDvd.Term α)) (v : α → M) :
    (listSumTerm ts).realize v = (ts.map fun t ↦ t.realize v).sum := by
  induction ts with
  | nil => simp [listSumTerm]
  | cons t ts ih => simp [listSumTerm, ih]

private def posCoeffSumTerm {α : Type*} (as : List α) (c : α → ℤ) :
    Language.addDvd.Term α :=
  listSumTerm (as.map fun i ↦ if 0 ≤ c i then nsmulTerm (Term.var i) (c i).toNat else 0)

private def negCoeffSumTerm {α : Type*} (as : List α) (c : α → ℤ) :
    Language.addDvd.Term α :=
  listSumTerm (as.map fun i ↦ if c i < 0 then nsmulTerm (Term.var i) (-c i).toNat else 0)

private lemma realize_pos_sub_neg_coeffSumTerm {R α : Type*} [Ring R]
    (as : List α) (c : α → ℤ) (v : α → R) :
    (posCoeffSumTerm as c).realize v - (negCoeffSumTerm as c).realize v =
      (as.map fun i ↦ c i • v i).sum := by
  induction as with
  | nil => simp [posCoeffSumTerm, negCoeffSumTerm, listSumTerm]
  | cons a as ih =>
    simp only [posCoeffSumTerm, negCoeffSumTerm, List.map_cons, realize_listSumTerm] at ih ⊢
    simp only [List.sum_cons]
    have hsplit : ((if 0 ≤ c a then nsmulTerm (Term.var a) (c a).toNat else 0).realize v : R) -
        (if c a < 0 then nsmulTerm (Term.var a) (-c a).toNat else 0).realize v = c a • v a := by
      split_ifs with h1 h2
      · omega
      · rw [realize_nsmulTerm, Term.realize_var, realize_zero, sub_zero,
          ← natCast_zsmul, Int.toNat_of_nonneg h1]
      · rw [realize_zero, zero_sub, realize_nsmulTerm, Term.realize_var, ← natCast_zsmul,
          Int.toNat_of_nonneg (by omega), neg_smul, neg_neg]
      · omega
    rw [← ih, ← hsplit]
    abel

private def intAffineEqFormula {α : Type*} (as : List α) (c : α → ℤ) (c₀ : ℤ) :
    Language.addDvd.Formula α :=
  Term.equal
    (posCoeffSumTerm as c + (if 0 ≤ c₀ then natAddDvdTerm c₀.toNat else 0))
    (negCoeffSumTerm as c + (if c₀ < 0 then natAddDvdTerm (-c₀).toNat else 0))

private lemma realize_intAffineEqFormula {R α : Type*} [Ring R]
    (as : List α) (c : α → ℤ) (c₀ : ℤ) (v : α → R) :
    (intAffineEqFormula as c c₀).Realize v ↔
      (as.map fun i ↦ c i • v i).sum + (c₀ : R) = 0 := by
  rw [intAffineEqFormula, Formula.realize_equal, realize_add, realize_add, ← sub_eq_zero]
  have hc0 : ((if 0 ≤ c₀ then natAddDvdTerm c₀.toNat else 0).realize v : R) -
      (if c₀ < 0 then natAddDvdTerm (-c₀).toNat else 0).realize v = (c₀ : R) := by
    split_ifs with h1 h2
    · omega
    · rw [realize_natAddDvdTerm, realize_zero, sub_zero, ← Int.cast_natCast,
        Int.toNat_of_nonneg h1]
    · rw [realize_zero, zero_sub, realize_natAddDvdTerm, ← Int.cast_natCast,
        Int.toNat_of_nonneg (by omega), Int.cast_neg, neg_neg]
    · omega
  have hdiff := realize_pos_sub_neg_coeffSumTerm as c v
  have hlhs :
      ((posCoeffSumTerm as c).realize v +
          (if 0 ≤ c₀ then natAddDvdTerm c₀.toNat else 0).realize v) -
        ((negCoeffSumTerm as c).realize v +
          (if c₀ < 0 then natAddDvdTerm (-c₀).toNat else 0).realize v) =
      (as.map fun i ↦ c i • v i).sum + (c₀ : R) := by
    rw [← hdiff, ← hc0]
    abel
  rw [hlhs]

/-- Over any ring `R` and `[Fintype α]`, every inhomogeneous integer affine equation
$\sum_i c_i v_i + c_0 = 0$ is parameter-free positive-existentially definable in
`Language.addDvd`. -/
theorem empty_posExistDefinable_intAffineEq {R α : Type*} [Ring R] [Fintype α]
    (c : α → ℤ) (c₀ : ℤ) :
    (∅ : Set R).PosExistDefinable Language.addDvd
      {v : α → R | ∑ i : α, c i • v i + (c₀ : R) = 0} := by
  classical
  refine Set.empty_posExistDefinable_iff.mpr
    ⟨intAffineEqFormula Finset.univ.toList c c₀,
      (BoundedFormula.IsAtomic.equal _ _).isPositiveExistential, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, realize_intAffineEqFormula]
  have hsum : (Finset.univ.toList.map fun i ↦ c i • v i).sum = ∑ i : α, c i • v i := by
    simp
  rw [hsum]

/-- Over any ring `R` and `[Fintype α]`, every inhomogeneous integer affine divisibility
$(\sum_i a_i v_i + a_0) \mid (\sum_i b_i v_i + b_0)$ is parameter-free positive-existentially
definable in `Language.addDvd`. -/
theorem empty_posExistDefinable_intAffineDvd {R α : Type*} [Ring R] [Fintype α]
    (a b : α → ℤ) (a₀ b₀ : ℤ) :
    (∅ : Set R).PosExistDefinable Language.addDvd
      {v : α → R | (∑ i : α, a i • v i + (a₀ : R)) ∣ (∑ i : α, b i • v i + (b₀ : R))} := by
  let S₁ : Set (α ⊕ Fin 2 → R) :=
    {u | ∑ j : α ⊕ Fin 2, (Sum.elim a ![(-1 : ℤ), 0] j) • u j + (a₀ : R) = 0}
  let S₂ : Set (α ⊕ Fin 2 → R) :=
    {u | ∑ j : α ⊕ Fin 2, (Sum.elim b ![0, (-1 : ℤ)] j) • u j + (b₀ : R) = 0}
  let S₃ : Set (α ⊕ Fin 2 → R) := {u | u (.inr 0) ∣ u (.inr 1)}
  have hS₁ : (∅ : Set R).PosExistDefinable Language.addDvd S₁ :=
    empty_posExistDefinable_intAffineEq _ a₀
  have hS₂ : (∅ : Set R).PosExistDefinable Language.addDvd S₂ :=
    empty_posExistDefinable_intAffineEq _ b₀
  have hS₃ : (∅ : Set R).PosExistDefinable Language.addDvd S₃ :=
    Set.empty_posExistDefinable_iff.mpr
      ⟨addDvdRelFormula (Term.var (.inl (.inr 0))) (Term.var (.inl (.inr 1))),
        isPositiveExistential_addDvdRelFormula _ _, by
          ext u
          simp [S₃, Formula.Realize]⟩
  refine ((hS₁.inter hS₂ |>.inter hS₃).exists_of_finite).congr (Eq.symm ?_)
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, S₁, S₂, S₃, Fintype.sum_sum_type,
    Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    neg_smul, one_smul, zero_smul, add_zero, zero_add]
  constructor
  · intro h
    refine ⟨![∑ i : α, a i • v i + (a₀ : R), ∑ i : α, b i • v i + (b₀ : R)], ⟨⟨?_, ?_⟩, h⟩⟩
    · simp only [Matrix.cons_val_zero]; abel
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; abel
  · rintro ⟨w, ⟨hw0, hw1⟩, hdvd⟩
    have hw0' : w 0 = ∑ i : α, a i • v i + (a₀ : R) := by
      rw [← sub_zero (∑ i : α, a i • v i + (a₀ : R)), ← hw0]; abel
    have hw1' : w 1 = ∑ i : α, b i • v i + (b₀ : R) := by
      rw [← sub_zero (∑ i : α, b i • v i + (b₀ : R)), ← hw1]; abel
    rwa [← hw0', ← hw1']

/-- Unary affine equation `a • x + c = 0` is parameter-free positive-existentially definable in
`Language.addDvd`. -/
theorem empty_posExistDefinable₁_affineEq {R : Type*} [Ring R] (a c : ℤ) :
    (∅ : Set R).PosExistDefinable₁ Language.addDvd {x : R | a • x + (c : R) = 0} := by
  refine (empty_posExistDefinable_intAffineEq ![a] c).congr ?_
  ext v
  simp

/-- Binary affine equation `a₁ • x + a₂ • y + c = 0` is parameter-free positive-existentially
definable in `Language.addDvd`. -/
theorem empty_posExistDefinable₂_affineEq {R : Type*} [Ring R] (a₁ a₂ c : ℤ) :
    (∅ : Set R).PosExistDefinable₂ Language.addDvd
      {p : R × R | a₁ • p.1 + a₂ • p.2 + (c : R) = 0} := by
  refine (empty_posExistDefinable_intAffineEq ![a₁, a₂] c).congr ?_
  ext v
  simp [Fin.sum_univ_two, add_assoc]

/-- Ternary affine equation `a₁ • x + a₂ • y + a₃ • z + c = 0` is parameter-free
positive-existentially definable in `Language.addDvd`. -/
theorem empty_posExistDefinable₃_affineEq {R : Type*} [Ring R] (a₁ a₂ a₃ c : ℤ) :
    (∅ : Set R).PosExistDefinable₃ Language.addDvd
      {t : R × R × R | a₁ • t.1 + a₂ • t.2.1 + a₃ • t.2.2 + (c : R) = 0} := by
  refine (empty_posExistDefinable_intAffineEq ![a₁, a₂, a₃] c).congr ?_
  ext v
  simp [Fin.sum_univ_three, add_assoc]

/-- Binary affine divisibility `(a₁ • x + c₁) ∣ (b₁ • y + c₂)` is parameter-free
positive-existentially definable in `Language.addDvd`. -/
theorem empty_posExistDefinable₂_affineDvd {R : Type*} [Ring R] (a₁ c₁ b₁ c₂ : ℤ) :
    (∅ : Set R).PosExistDefinable₂ Language.addDvd
      {p : R × R | (a₁ • p.1 + (c₁ : R)) ∣ (b₁ • p.2 + (c₂ : R))} := by
  refine (empty_posExistDefinable_intAffineDvd ![a₁, 0] ![0, b₁] c₁ c₂).congr ?_
  ext v
  simp [Fin.sum_univ_two]

/-- The unit group `{x : R | IsUnit x}` is parameter-free positive-existentially definable in
`Language.addDvd` over any commutative ring `R`. -/
theorem empty_posExistDefinable₁_isUnit {R : Type*} [CommRing R] :
    (∅ : Set R).PosExistDefinable₁ Language.addDvd {x : R | IsUnit x} := by
  refine (empty_posExistDefinable_intAffineDvd ![1] ![0] 0 1).congr ?_
  ext v
  simp [isUnit_iff_dvd_one]

/-- The associate relation `x ∣ y ∧ y ∣ x` is parameter-free positive-existentially definable in
`Language.addDvd` over any ring `R`. -/
theorem empty_posExistDefinable₂_dvd_and_dvd {R : Type*} [Ring R] :
    (∅ : Set R).PosExistDefinable₂ Language.addDvd {p : R × R | p.1 ∣ p.2 ∧ p.2 ∣ p.1} := by
  have h₁ : (∅ : Set R).PosExistDefinable₂ Language.addDvd {p : R × R | p.1 ∣ p.2} :=
    (empty_posExistDefinable₂_affineDvd 1 0 1 0).congr (by ext v; simp)
  have h₂ : (∅ : Set R).PosExistDefinable₂ Language.addDvd {p : R × R | p.2 ∣ p.1} :=
    (empty_posExistDefinable_intAffineDvd ![0, 1] ![1, 0] 0 0).congr
      (by ext v; simp [Fin.sum_univ_two])
  exact h₁.inter h₂

end AffineCombinators

section SquaringAndMultiplication

/-- In any commutative ring `R`, parameter-free positive-existential definability of multiplication
in `Language.addDvd` implies parameter-free positive-existential definability of squaring. -/
theorem empty_posExistDefinable₂_sq_of_mul {R : Type*} [CommRing R]
    (hmul : (∅ : Set R).PosExistDefinable₃ Language.addDvd {t : R × R × R | t.2.2 = t.1 * t.2.1}) :
    (∅ : Set R).PosExistDefinable₂ Language.addDvd {p : R × R | p.2 = p.1 ^ 2} := by
  refine (hmul.preimage_comp (![0, 0, 1] : Fin 3 → Fin 2)).congr ?_
  ext v
  simp [sq]

/-- Conversely, in any commutative ring `R` where multiplication by `2` is injective (in particular,
any `[IsAddTorsionFree R]` ring), parameter-free positive-existential definability of squaring in
`Language.addDvd` implies that of multiplication. -/
theorem empty_posExistDefinable₃_mul_of_sq {R : Type*} [CommRing R]
    (h2 : ∀ a b : R, (2 : R) * a = (2 : R) * b → a = b)
    (hsq : (∅ : Set R).PosExistDefinable₂ Language.addDvd {p : R × R | p.2 = p.1 ^ 2}) :
    (∅ : Set R).PosExistDefinable₃ Language.addDvd {t : R × R × R | t.2.2 = t.1 * t.2.1} := by
  let idxSum : Fin 2 → Fin 3 ⊕ Fin 4 := ![Sum.inl 0, Sum.inr 0]
  let idxSy : Fin 2 → Fin 3 ⊕ Fin 4 := ![Sum.inl 1, Sum.inr 1]
  let idxAdd : Fin 2 → Fin 3 ⊕ Fin 4 := ![Sum.inr 3, Sum.inr 2]
  have h1 : (∅ : Set R).PosExistDefinable Language.addDvd
      {u : Fin 3 ⊕ Fin 4 → R | u (.inr 0) = u (.inl 0) ^ 2} :=
    (hsq.preimage_comp idxSum).congr (by ext u; rfl)
  have h2sq : (∅ : Set R).PosExistDefinable Language.addDvd
      {u : Fin 3 ⊕ Fin 4 → R | u (.inr 1) = u (.inl 1) ^ 2} :=
    (hsq.preimage_comp idxSy).congr (by ext u; rfl)
  have h3sq : (∅ : Set R).PosExistDefinable Language.addDvd
      {u : Fin 3 ⊕ Fin 4 → R | u (.inr 2) = u (.inr 3) ^ 2} :=
    (hsq.preimage_comp idxAdd).congr (by ext u; rfl)
  have h4add : (∅ : Set R).PosExistDefinable Language.addDvd
      {u : Fin 3 ⊕ Fin 4 → R | u (.inl 0) + u (.inl 1) - u (.inr 3) = 0} := by
    refine (empty_posExistDefinable_intAffineEq
      (Sum.elim ![1, 1, 0] ![0, 0, 0, -1]) 0).congr ?_
    ext u
    simp only [Set.mem_ofPred_eq, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_four,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_smul, zero_smul, neg_smul, add_zero, zero_add, Int.cast_zero]
    abel_nf
  have h5id : (∅ : Set R).PosExistDefinable Language.addDvd
      {u : Fin 3 ⊕ Fin 4 → R | u (.inr 0) + u (.inr 1) + 2 • u (.inl 2) - u (.inr 2) = 0} := by
    refine (empty_posExistDefinable_intAffineEq
      (Sum.elim ![0, 0, 2] ![1, 1, -1, 0]) 0).congr ?_
    ext u
    simp only [Set.mem_ofPred_eq, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_four,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_smul, zero_smul, neg_smul, add_zero, zero_add, Int.cast_zero]
    have hs : (2 : ℤ) • u (.inl 2) = 2 • u (.inl 2) := ofNat_zsmul (u (.inl 2)) 2
    rw [hs]
    abel_nf
  refine ((h1.inter h2sq |>.inter h3sq |>.inter h4add |>.inter h5id).exists_of_finite).congr
    (Eq.symm ?_)
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · intro hv
    refine ⟨![v 0 ^ 2, v 1 ^ 2, (v 0 + v 1) ^ 2, v 0 + v 1], ?_⟩
    simp only [Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, sub_self, true_and, and_true]
    rw [hv]
    ring
  · rintro ⟨w, ⟨⟨⟨⟨h1', h2'⟩, h3'⟩, h4'⟩, h5'⟩⟩
    simp only [Sum.elim_inr, Sum.elim_inl] at h1' h2' h3' h4' h5'
    have hsum : w 3 = v 0 + v 1 := sub_eq_zero.mp (by linear_combination -h4')
    have heq2 : (2 : R) * v 2 = (2 : R) * (v 0 * v 1) := by
      have hid : (v 0 + v 1) ^ 2 = v 0 ^ 2 + v 1 ^ 2 + 2 * (v 0 * v 1) := by ring
      have h5'' : w 0 + w 1 + (2 : R) * v 2 - w 2 = 0 := by
        simpa [two_nsmul, two_mul] using h5'
      linear_combination h5'' - h1' - h2' + h3' + (congrArg (· ^ 2) hsum) + hid
    exact h2 _ _ heq2

/-- Specialization of `empty_posExistDefinable₃_mul_of_sq` for `[IsAddTorsionFree R]` rings. -/
theorem empty_posExistDefinable₃_mul_of_sq_of_isAddTorsionFree {R : Type*} [CommRing R]
    [IsAddTorsionFree R]
    (hsq : (∅ : Set R).PosExistDefinable₂ Language.addDvd {p : R × R | p.2 = p.1 ^ 2}) :
    (∅ : Set R).PosExistDefinable₃ Language.addDvd {t : R × R × R | t.2.2 = t.1 * t.2.1} := by
  refine empty_posExistDefinable₃_mul_of_sq (fun a b hab ↦ ?_) hsq
  by_contra hab_ne
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab_ne
  have hsmul : (2 : ℕ) • (a - b) = (0 : ℕ) • (a - b) := by
    rw [two_nsmul, zero_nsmul]
    linear_combination hab
  exact absurd (IsAddTorsionFree.nsmul_left_injective hsub hsmul) (by decide)

/-- Over any `[IsAddTorsionFree R]` commutative ring, parameter-free positive-existential
definability of squaring in `Language.addDvd` is equivalent to that of multiplication. -/
theorem empty_posExistDefinable₂_sq_iff_empty_posExistDefinable₃_mul {R : Type*} [CommRing R]
    [IsAddTorsionFree R] :
    (∅ : Set R).PosExistDefinable₂ Language.addDvd {p : R × R | p.2 = p.1 ^ 2} ↔
      (∅ : Set R).PosExistDefinable₃ Language.addDvd {t : R × R × R | t.2.2 = t.1 * t.2.1} :=
  ⟨empty_posExistDefinable₃_mul_of_sq_of_isAddTorsionFree, empty_posExistDefinable₂_sq_of_mul⟩

end SquaringAndMultiplication

section RingToAddDvdTranslation

private lemma posExistDefinable_ringTermGraph {R α : Type*} [CommRing R] [Ring.CompatibleRing R]
    (hmul : (∅ : Set R).PosExistDefinable₃ Language.addDvd
      {t : R × R × R | t.2.2 = t.1 * t.2.1})
    (t : Language.ring.Term α) :
    (∅ : Set R).PosExistDefinable Language.addDvd
      {u : α ⊕ Fin 1 → R | u (.inr 0) = t.realize (u ∘ Sum.inl)} := by
  induction t with
  | var a =>
    let p : Fin 2 → α ⊕ Fin 1 := ![.inl a, .inr 0]
    have hbase := (empty_posExistDefinable₂_affineEq (R := R) 1 (-1) 0).preimage_comp p
    refine hbase.congr ?_
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, p, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_smul, neg_smul, Int.cast_zero, add_zero, Term.realize_var, Function.comp_apply]
    exact ⟨fun h ↦ sub_eq_zero.mp (by linear_combination -h), fun h ↦ by linear_combination -h⟩
  | func f ts ih =>
    cases f with
    | zero =>
      refine ((empty_posExistDefinable₁_affineEq (R := R) 1 0).preimage_comp
        (![.inr 0] : Fin 1 → α ⊕ Fin 1)).congr ?_
      ext u
      have hr : (Term.func ringFunc.zero ts).realize (u ∘ Sum.inl) = 0 :=
        Ring.CompatibleRing.funMap_zero _
      simp [hr]
    | one =>
      refine ((empty_posExistDefinable₁_affineEq (R := R) 1 (-1)).preimage_comp
        (![.inr 0] : Fin 1 → α ⊕ Fin 1)).congr ?_
      ext u
      have hr : (Term.func ringFunc.one ts).realize (u ∘ Sum.inl) = 1 :=
        Ring.CompatibleRing.funMap_one _
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Matrix.cons_val_zero, Function.comp_apply,
        one_smul, Int.cast_neg, Int.cast_one, hr]
      exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    | neg =>
      have ih0 := ih 0
      let p : α ⊕ Fin 1 → (α ⊕ Fin 1) ⊕ Fin 1 :=
        Sum.elim (fun a ↦ .inl (.inl a)) (fun _ ↦ .inr 0)
      have h1 : (∅ : Set R).PosExistDefinable Language.addDvd
          {w : (α ⊕ Fin 1) ⊕ Fin 1 → R |
            w (.inr 0) = (ts 0).realize (fun a ↦ w (.inl (.inl a)))} :=
        (ih0.preimage_comp p).congr (by ext w; simp [p, Function.comp_def])
      have h2 : (∅ : Set R).PosExistDefinable Language.addDvd
          {w : (α ⊕ Fin 1) ⊕ Fin 1 → R | w (.inl (.inr 0)) + w (.inr 0) = 0} := by
        refine ((empty_posExistDefinable₂_affineEq (R := R) 1 1 0).preimage_comp
          (![.inl (.inr 0), .inr 0] : Fin 2 → (α ⊕ Fin 1) ⊕ Fin 1)).congr ?_
        ext w
        simp
      refine ((h1.inter h2).exists_of_finite).congr (Eq.symm ?_)
      ext u
      have hr : (Term.func ringFunc.neg ts).realize (u ∘ Sum.inl) =
          -((ts 0).realize (u ∘ Sum.inl)) :=
        Ring.CompatibleRing.funMap_neg _
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, hr]
      constructor
      · intro hu
        refine ⟨fun _ ↦ (ts 0).realize (u ∘ Sum.inl), rfl, ?_⟩
        simp only [Sum.elim_inl, Sum.elim_inr, hu]
        ring
      · rintro ⟨w, hw1, hw2⟩
        simp only [Sum.elim_inl, Sum.elim_inr] at hw1 hw2
        change w 0 = (ts 0).realize (u ∘ Sum.inl) at hw1
        linear_combination hw2 - hw1
    | add =>
      have ih0 := ih 0
      have ih1 := ih 1
      let p0 : α ⊕ Fin 1 → (α ⊕ Fin 1) ⊕ Fin 2 :=
        Sum.elim (fun a ↦ .inl (.inl a)) (fun _ ↦ .inr 0)
      let p1 : α ⊕ Fin 1 → (α ⊕ Fin 1) ⊕ Fin 2 :=
        Sum.elim (fun a ↦ .inl (.inl a)) (fun _ ↦ .inr 1)
      have h0 : (∅ : Set R).PosExistDefinable Language.addDvd
          {w : (α ⊕ Fin 1) ⊕ Fin 2 → R |
            w (.inr 0) = (ts 0).realize (fun a ↦ w (.inl (.inl a)))} :=
        (ih0.preimage_comp p0).congr (by ext w; simp [p0, Function.comp_def])
      have h1 : (∅ : Set R).PosExistDefinable Language.addDvd
          {w : (α ⊕ Fin 1) ⊕ Fin 2 → R |
            w (.inr 1) = (ts 1).realize (fun a ↦ w (.inl (.inl a)))} :=
        (ih1.preimage_comp p1).congr (by ext w; simp [p1, Function.comp_def])
      have hsum : (∅ : Set R).PosExistDefinable Language.addDvd
          {w : (α ⊕ Fin 1) ⊕ Fin 2 → R |
            w (.inr 0) + w (.inr 1) - w (.inl (.inr 0)) = 0} := by
        refine ((empty_posExistDefinable₃_affineEq (R := R) 1 1 (-1) 0).preimage_comp
          (![.inr 0, .inr 1, .inl (.inr 0)] : Fin 3 → (α ⊕ Fin 1) ⊕ Fin 2)).congr ?_
        ext w
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Function.comp_apply, one_smul, neg_smul, Int.cast_zero, add_zero]
        abel_nf
      refine ((h0.inter h1 |>.inter hsum).exists_of_finite).congr (Eq.symm ?_)
      ext u
      have hr : (Term.func ringFunc.add ts).realize (u ∘ Sum.inl) =
          (ts 0).realize (u ∘ Sum.inl) + (ts 1).realize (u ∘ Sum.inl) :=
        Ring.CompatibleRing.funMap_add _
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, hr]
      constructor
      · intro hu
        refine ⟨![(ts 0).realize (u ∘ Sum.inl), (ts 1).realize (u ∘ Sum.inl)], ⟨rfl, rfl⟩, ?_⟩
        simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, hu]
        ring
      · rintro ⟨w, ⟨hw0, hw1⟩, hs⟩
        simp only [Sum.elim_inl, Sum.elim_inr] at hw0 hw1 hs
        change w 0 = (ts 0).realize (u ∘ Sum.inl) at hw0
        change w 1 = (ts 1).realize (u ∘ Sum.inl) at hw1
        linear_combination -hs + hw0 + hw1
    | mul =>
      have ih0 := ih 0
      have ih1 := ih 1
      let p0 : α ⊕ Fin 1 → (α ⊕ Fin 1) ⊕ Fin 2 :=
        Sum.elim (fun a ↦ .inl (.inl a)) (fun _ ↦ .inr 0)
      let p1 : α ⊕ Fin 1 → (α ⊕ Fin 1) ⊕ Fin 2 :=
        Sum.elim (fun a ↦ .inl (.inl a)) (fun _ ↦ .inr 1)
      have h0 : (∅ : Set R).PosExistDefinable Language.addDvd
          {w : (α ⊕ Fin 1) ⊕ Fin 2 → R |
            w (.inr 0) = (ts 0).realize (fun a ↦ w (.inl (.inl a)))} :=
        (ih0.preimage_comp p0).congr (by ext w; simp [p0, Function.comp_def])
      have h1 : (∅ : Set R).PosExistDefinable Language.addDvd
          {w : (α ⊕ Fin 1) ⊕ Fin 2 → R |
            w (.inr 1) = (ts 1).realize (fun a ↦ w (.inl (.inl a)))} :=
        (ih1.preimage_comp p1).congr (by ext w; simp [p1, Function.comp_def])
      have hprod : (∅ : Set R).PosExistDefinable Language.addDvd
          {w : (α ⊕ Fin 1) ⊕ Fin 2 → R |
            w (.inl (.inr 0)) = w (.inr 0) * w (.inr 1)} := by
        refine (hmul.preimage_comp
          (![.inr 0, .inr 1, .inl (.inr 0)] : Fin 3 → (α ⊕ Fin 1) ⊕ Fin 2)).congr ?_
        ext w
        rfl
      refine ((h0.inter h1 |>.inter hprod).exists_of_finite).congr (Eq.symm ?_)
      ext u
      have hr : (Term.func ringFunc.mul ts).realize (u ∘ Sum.inl) =
          (ts 0).realize (u ∘ Sum.inl) * (ts 1).realize (u ∘ Sum.inl) :=
        Ring.CompatibleRing.funMap_mul _
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, hr]
      constructor
      · intro hu
        refine ⟨![(ts 0).realize (u ∘ Sum.inl), (ts 1).realize (u ∘ Sum.inl)], ⟨rfl, rfl⟩, ?_⟩
        simpa only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] using hu
      · rintro ⟨w, ⟨hw0, hw1⟩, hp⟩
        simp only [Sum.elim_inl, Sum.elim_inr] at hw0 hw1 hp
        rw [hp, hw0, hw1]; rfl

private lemma posExistDefinable_ringBoundedFormula {R : Type*} [CommRing R] [Ring.CompatibleRing R]
    (hmul : (∅ : Set R).PosExistDefinable₃ Language.addDvd
      {t : R × R × R | t.2.2 = t.1 * t.2.1})
    {α : Type*} {n : ℕ} {φ : Language.ring.BoundedFormula α n}
    (hφ : φ.IsPositiveExistential) :
    (∅ : Set R).PosExistDefinable Language.addDvd
      {u : α ⊕ Fin n → R | φ.Realize (u ∘ Sum.inl) (u ∘ Sum.inr)} := by
  induction hφ with
  | bot =>
    refine (Set.posExistDefinable_empty :
      (∅ : Set R).PosExistDefinable Language.addDvd ∅).congr ?_
    ext u
    simp
  | top =>
    refine (Set.posExistDefinable_univ :
      (∅ : Set R).PosExistDefinable Language.addDvd Set.univ).congr ?_
    ext u
    simp
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      have h1 := posExistDefinable_ringTermGraph hmul t₁
      have h2 := posExistDefinable_ringTermGraph hmul t₂
      refine ((h1.inter h2).exists_of_finite).congr (Eq.symm ?_)
      ext u
      have hu_elim : Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u :=
        funext fun x ↦ by cases x <;> rfl
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, BoundedFormula.realize_bdEqual, hu_elim]
      constructor
      · intro h
        refine ⟨fun _ ↦ t₁.realize u, ?_, ?_⟩
        · simp only [Sum.elim_inr]
          exact congrArg (t₁.realize ·) rfl
        · simp only [Sum.elim_inr]
          exact h
      · rintro ⟨w, hw1, hw2⟩
        simp only [Sum.elim_inr] at hw1 hw2
        have hcomp : ∀ w' : Fin 1 → R, (Sum.elim u w' ∘ Sum.inl) = u := fun _ ↦ rfl
        rw [hcomp] at hw1 hw2
        exact hw1.symm.trans hw2
    | rel r _ => exact r.elim
  | inf _ _ ih₁ ih₂ =>
    refine (ih₁.inter ih₂).congr ?_
    ext u
    simp [BoundedFormula.realize_inf]
  | sup _ _ ih₁ ih₂ =>
    refine (ih₁.union ih₂).congr ?_
    ext u
    simp [BoundedFormula.realize_sup]
  | @ex m ψ _ ih =>
    let e : (α ⊕ Fin m) ⊕ Fin 1 ≃ α ⊕ Fin (m + 1) :=
      { toFun := fun | .inl (.inl a) => .inl a | .inl (.inr i) => .inr i.castSucc
                     | .inr _ => .inr (Fin.last m)
        invFun := fun | .inl a => .inl (.inl a)
                      | .inr j => Fin.lastCases (.inr 0) (fun i ↦ .inl (.inr i)) j
        left_inv := fun
          | .inl (.inl _) => rfl
          | .inl (.inr i) => by simp [Fin.lastCases_castSucc]
          | .inr j => by
            have hj : j = 0 := Subsingleton.elim j 0
            subst hj; simp [Fin.lastCases_last]
        right_inv := fun
          | .inl _ => rfl
          | .inr j => by
            refine Fin.lastCases ?_ (fun i ↦ ?_) j
            · simp [Fin.lastCases_last]
            · simp [Fin.lastCases_castSucc] }
    have hPre : (∅ : Set R).PosExistDefinable Language.addDvd
        {w : (α ⊕ Fin m) ⊕ Fin 1 → R | ψ.Realize (fun a ↦ w (.inl (.inl a)))
          (Fin.snoc (fun i ↦ w (.inl (.inr i))) (w (.inr 0)))} :=
      (ih.preimage_comp e.symm).congr (by
        ext w
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        have hv : ((w ∘ e.symm) ∘ Sum.inl) = fun a ↦ w (.inl (.inl a)) := rfl
        have hxs : ((w ∘ e.symm) ∘ Sum.inr) =
            Fin.snoc (fun i ↦ w (.inl (.inr i))) (w (.inr 0)) := by
          funext j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp [e, Fin.lastCases_last]
          · simp [e, Fin.lastCases_castSucc]
        rw [hv, hxs])
    refine (hPre.exists_of_finite).congr (Eq.symm ?_)
    ext u
    simp only [Set.mem_ofPred_eq, BoundedFormula.realize_ex]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨fun _ ↦ x, hx⟩, fun ⟨w, hw⟩ ↦ ⟨w 0, hw⟩⟩

/-- If multiplication is parameter-free positive-existentially definable in `(R, Language.addDvd)`,
then every parameter-free positive-existentially definable subset in `(R, Language.ring)` is also
parameter-free positive-existentially definable in `(R, Language.addDvd)`. -/
theorem posExistDefinable_addDvd_of_ring {R α : Type*} [CommRing R] [Ring.CompatibleRing R]
    (hmul : (∅ : Set R).PosExistDefinable₃ Language.addDvd
      {t : R × R × R | t.2.2 = t.1 * t.2.1})
    {s : Set (α → R)} (hs : (∅ : Set R).PosExistDefinable Language.ring s) :
    (∅ : Set R).PosExistDefinable Language.addDvd s := by
  rw [Set.empty_posExistDefinable_iff] at hs
  obtain ⟨φ, hφ, rfl⟩ := hs
  have h0 := posExistDefinable_ringBoundedFormula hmul hφ
  refine (h0.preimage_comp (Sum.elim id Fin.elim0 : α ⊕ Fin 0 → α)).congr ?_
  ext v
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Formula.Realize]
  have hcomp : ((v ∘ Sum.elim id Fin.elim0) ∘ (Sum.inl : α → α ⊕ Fin 0)) = v := rfl
  rw [hcomp, iff_iff_eq]
  congr 1
  exact funext fun x ↦ x.elim0

/-- Parameter-free unary version of `posExistDefinable_addDvd_of_ring`. -/
theorem posExistDefinable₁_addDvd_of_ring {R : Type*} [CommRing R] [Ring.CompatibleRing R]
    (hmul : (∅ : Set R).PosExistDefinable₃ Language.addDvd
      {t : R × R × R | t.2.2 = t.1 * t.2.1})
    {s : Set R} (hs : (∅ : Set R).PosExistDefinable₁ Language.ring s) :
    (∅ : Set R).PosExistDefinable₁ Language.addDvd s :=
  posExistDefinable_addDvd_of_ring hmul hs

end RingToAddDvdTranslation

end FirstOrder.AddDvd
