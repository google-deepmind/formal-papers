module

public import PaperLib.KnotTheory.PDCode.RegularIsotopy
public import PaperLib.KnotTheory.FloerHomology.PretzelLSpace.LSpacePoly
public import TauCeti.KnotTheory.PDCode.ResolvedCircle.Adjacent

import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.KnotTheory.PDCode.ResolvedCircle.Transport
/-!
# Adequate PD-Codes, Complementary-State Circle Bounds, and Kauffman Bracket Spread

Evaluated at $T \in \mathbb{Z}[T, T^{-1}]^\times$, the Kauffman bracket of `D : TauCeti.PDCode n`
is a Laurent polynomial `D.intKauffmanBracket` whose extremal $T$-powers and span (defined via
canonical `PaperLib.LaurentPolynomial.minExp`, `PaperLib.LaurentPolynomial.maxExp`, and
`PaperLib.LaurentPolynomial.expSpan`)
are governed by the all-`A` state (`fun _ ↦ true`) and the all-`B` state (`fun _ ↦ false`). This
module develops plus-adequate, minus-adequate, and adequate PD-codes, universal complementary-state
circle bounds for arbitrary (not necessarily planar) PD-codes, general and adequate Kauffman bracket
degree and spread formulas, unoriented Reidemeister spread invariance, the factor-of-two comparison
with the Jones $T$-spread, and non-degenerate positive and negative adequacy witnesses on
`TauCeti.rightHandedTrefoilPDCode` (`n = 3`) and `TauCeti.PDCode.kink` (`n = 1`).

## Main declarations

* `TauCeti.PDCode.allALoopCount`, `TauCeti.PDCode.allBLoopCount`, `TauCeti.PDCode.IsPlusAdequate`,
  `TauCeti.PDCode.IsMinusAdequate`, `TauCeti.PDCode.IsAdequate`,
  `TauCeti.PDCode.intKauffmanBracket`, `TauCeti.PDCode.kauffmanMinExp`,
  `TauCeti.PDCode.kauffmanMaxExp`, `TauCeti.PDCode.kauffmanSpread`,
  `TauCeti.OrientedPDCode.jonesMinExp`, `TauCeti.OrientedPDCode.jonesMaxExp`,
  `TauCeti.OrientedPDCode.jonesSpread`.
* `TauCeti.PDCode.card_monodromyOrbit_le_crossingComponentCount`,
  `TauCeti.PDCode.stateLoopCount_add_stateLoopCount_not_le_componentCount`,
  `TauCeti.PDCode.stateLoopCount_add_stateLoopCount_not_le_monodromyOrbit`,
  `TauCeti.PDCode.kauffmanSpread_le_add_componentCount`,
  `TauCeti.PDCode.kauffmanSpread_le_add_monodromyOrbit`,
  `TauCeti.PDCode.IsAdequate.kauffmanSpread_eq`,
  `TauCeti.PDCode.ReidemeisterEquiv.kauffmanSpread_eq`,
  `TauCeti.OrientedPDCode.kauffmanSpread_toPDCode`,
  `TauCeti.OrientedPDCode.ReidemeisterEquiv.jonesSpread_eq`.
* `TauCeti.PDCode.isAdequate_rightHandedTrefoilPDCode`, `TauCeti.PDCode.isPlusAdequate_kink`,
  `TauCeti.PDCode.not_isMinusAdequate_kink`, `TauCeti.PDCode.not_isAdequate_kink`,
  `TauCeti.PDCode.kauffmanSpread_kink`.
-/
public section
open scoped Finset LaurentPolynomial
namespace TauCeti
open Equiv Equiv.Perm Finset LaurentPolynomial PaperLib.LaurentPolynomial TemperleyLieb
namespace PDCode
section Definitions
variable {n m : ℕ}
/-- The circle count $s_A(D) = \ell_D(s_+)$ of the all-`A` smoothing (`fun _ ↦ true`). -/
noncomputable def allALoopCount (D : PDCode n) : ℕ := D.stateLoopCount (fun _ ↦ true)

/-- Definitional unfolding of `TauCeti.PDCode.allALoopCount` as `stateLoopCount (fun _ ↦ true)`. -/
theorem allALoopCount_def (D : PDCode n) :
    D.allALoopCount = D.stateLoopCount (fun _ ↦ true) := (rfl)

/-- The circle count $s_B(D) = \ell_D(s_-)$ of the all-`B` smoothing (`fun _ ↦ false`). -/
noncomputable def allBLoopCount (D : PDCode n) : ℕ := D.stateLoopCount (fun _ ↦ false)

/-- Definitional unfolding of `TauCeti.PDCode.allBLoopCount` as `stateLoopCount (fun _ ↦ false)`. -/
theorem allBLoopCount_def (D : PDCode n) :
    D.allBLoopCount = D.stateLoopCount (fun _ ↦ false) := (rfl)

/-- Mirror reflection sends the all-`A` smoothing circle count to the all-`B` circle count. -/
@[simp] theorem allALoopCount_mirror (D : PDCode n) : D.mirror.allALoopCount = D.allBLoopCount := by
  simp [allALoopCount_def, allBLoopCount_def]

/-- Mirror reflection sends the all-`B` smoothing circle count to the all-`A` circle count. -/
@[simp] theorem allBLoopCount_mirror (D : PDCode n) : D.mirror.allBLoopCount = D.allALoopCount := by
  simp [allALoopCount_def, allBLoopCount_def]

/-- Relabelling half-edges and crossings preserves the all-`A` smoothing circle count. -/
@[simp] theorem allALoopCount_relabel (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) : (D.relabel half cross).allALoopCount = D.allALoopCount := by
  simp [allALoopCount_def, Function.comp_def]

/-- Relabelling half-edges and crossings preserves the all-`B` smoothing circle count. -/
@[simp] theorem allBLoopCount_relabel (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) : (D.relabel half cross).allBLoopCount = D.allBLoopCount := by
  simp [allBLoopCount_def, Function.comp_def]

/-- Rotating the starting slot of a crossing preserves the all-`A` smoothing circle count. -/
@[simp] theorem allALoopCount_rotateCrossing (D : PDCode n) (i : Fin n) :
    (D.rotateCrossing i).allALoopCount = D.allALoopCount := by simp [allALoopCount_def]

/-- Rotating the starting slot of a crossing preserves the all-`B` smoothing circle count. -/
@[simp] theorem allBLoopCount_rotateCrossing (D : PDCode n) (i : Fin n) :
    (D.rotateCrossing i).allBLoopCount = D.allBLoopCount := by simp [allBLoopCount_def]

/-- A PD-code is **plus-adequate** when `#(D.circlesAt (fun _ ↦ true) c) = 2` for all `c`. -/
def IsPlusAdequate (D : PDCode n) : Prop := ∀ c : Fin n, #(D.circlesAt (fun _ ↦ true) c) = 2

/-- Definitional equality characterizing `TauCeti.PDCode.IsPlusAdequate`. -/
theorem isPlusAdequate_def (D : PDCode n) :
    D.IsPlusAdequate = ∀ c : Fin n, #(D.circlesAt (fun _ ↦ true) c) = 2 := (rfl)

/-- A PD-code is plus-adequate iff every crossing touches two distinct all-`A` circles. -/
@[grind =] theorem isPlusAdequate_iff {D : PDCode n} :
    D.IsPlusAdequate ↔ ∀ c : Fin n, #(D.circlesAt (fun _ ↦ true) c) = 2 := Iff.rfl

/-- Decidability of `TauCeti.PDCode.IsPlusAdequate`. -/
instance instDecidablePredIsPlusAdequate : DecidablePred (IsPlusAdequate (n := n)) :=
  fun D ↦ inferInstanceAs (Decidable (∀ c : Fin n, #(D.circlesAt (fun _ ↦ true) c) = 2))

/-- A PD-code is **minus-adequate** when `#(D.circlesAt (fun _ ↦ false) c) = 2` for all `c`. -/
def IsMinusAdequate (D : PDCode n) : Prop := ∀ c : Fin n, #(D.circlesAt (fun _ ↦ false) c) = 2

/-- Definitional equality characterizing `TauCeti.PDCode.IsMinusAdequate`. -/
theorem isMinusAdequate_def (D : PDCode n) :
    D.IsMinusAdequate = ∀ c : Fin n, #(D.circlesAt (fun _ ↦ false) c) = 2 := (rfl)

/-- A PD-code is minus-adequate iff every crossing touches two distinct all-`B` circles. -/
@[grind =] theorem isMinusAdequate_iff {D : PDCode n} :
    D.IsMinusAdequate ↔ ∀ c : Fin n, #(D.circlesAt (fun _ ↦ false) c) = 2 := Iff.rfl

/-- Decidability of `TauCeti.PDCode.IsMinusAdequate`. -/
instance instDecidablePredIsMinusAdequate : DecidablePred (IsMinusAdequate (n := n)) :=
  fun D ↦ inferInstanceAs (Decidable (∀ c : Fin n, #(D.circlesAt (fun _ ↦ false) c) = 2))

/-- A PD-code is **adequate** when it is both plus-adequate and minus-adequate. -/
def IsAdequate (D : PDCode n) : Prop := D.IsPlusAdequate ∧ D.IsMinusAdequate

/-- Definitional equality characterizing `TauCeti.PDCode.IsAdequate`. -/
theorem isAdequate_def (D : PDCode n) :
    D.IsAdequate = (D.IsPlusAdequate ∧ D.IsMinusAdequate) := (rfl)

/-- A PD-code is adequate iff it is both plus-adequate and minus-adequate. -/
@[grind =] theorem isAdequate_iff {D : PDCode n} :
    D.IsAdequate ↔ D.IsPlusAdequate ∧ D.IsMinusAdequate := Iff.rfl

/-- Decidability of `TauCeti.PDCode.IsAdequate`. -/
instance instDecidablePredIsAdequate : DecidablePred (IsAdequate (n := n)) :=
  fun D ↦ inferInstanceAs (Decidable (D.IsPlusAdequate ∧ D.IsMinusAdequate))

/-- Every crossing-free PD-code is vacuously plus-adequate. -/
@[simp] theorem isPlusAdequate_of_zero (D : PDCode 0) : D.IsPlusAdequate := fun c ↦ c.elim0

/-- Every crossing-free PD-code is vacuously minus-adequate. -/
@[simp] theorem isMinusAdequate_of_zero (D : PDCode 0) : D.IsMinusAdequate := fun c ↦ c.elim0

/-- Every crossing-free PD-code is vacuously adequate. -/
@[simp] theorem isAdequate_of_zero (D : PDCode 0) : D.IsAdequate := ⟨(·.elim0), (·.elim0)⟩

private theorem card_circlesAt_mirror (D : PDCode n) {s t : Fin n → Bool}
    (h : ∀ i, t i = !s i) (c : Fin n) : #(D.mirror.circlesAt s c) = #(D.circlesAt t c) :=
  ((SmoothingEquiv.mirror D h).card_circlesAt_eq (Equiv.refl _) fun k ↦ by
    rw [SmoothingEquiv.mirror_halfEdgeEquiv, crossing_mirror, refl_apply, refl_apply]).symm

/-- A mirrored PD-code is plus-adequate iff the original diagram is minus-adequate. -/
@[simp] theorem isPlusAdequate_mirror_iff (D : PDCode n) :
    D.mirror.IsPlusAdequate ↔ D.IsMinusAdequate := by
  simp only [isPlusAdequate_iff, isMinusAdequate_iff,
    card_circlesAt_mirror D (s := fun _ ↦ true) (t := fun _ ↦ false) (fun _ ↦ rfl)]

/-- A mirrored PD-code is minus-adequate iff the original diagram is plus-adequate. -/
@[simp] theorem isMinusAdequate_mirror_iff (D : PDCode n) :
    D.mirror.IsMinusAdequate ↔ D.IsPlusAdequate := by
  simp only [isMinusAdequate_iff, isPlusAdequate_iff,
    card_circlesAt_mirror D (s := fun _ ↦ false) (t := fun _ ↦ true) (fun _ ↦ rfl)]

/-- Mirror reflection preserves and reflects adequacy of a PD-code. -/
@[simp] theorem isAdequate_mirror_iff (D : PDCode n) : D.mirror.IsAdequate ↔ D.IsAdequate := by
  simp [isAdequate_iff, and_comm]

private theorem card_circlesAt_relabel_iff (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) (b : Bool) :
    (∀ c' : Fin m, #((D.relabel half cross).circlesAt (fun _ ↦ b) c') = 2) ↔
      ∀ c : Fin n, #(D.circlesAt (fun _ ↦ b) c) = 2 := by
  have hrel (c : Fin n) :
      #((D.relabel half cross).circlesAt (fun _ ↦ b) (cross c)) = #(D.circlesAt (fun _ ↦ b) c) :=
    ((SmoothingEquiv.relabel D half cross (fun _ ↦ b)).card_circlesAt_eq (Equiv.refl _) fun k ↦ by
      rw [SmoothingEquiv.relabel_halfEdgeEquiv, crossing_relabel, symm_apply_apply,
        refl_apply]).symm
  exact ⟨fun h c ↦ (hrel c).symm.trans (h (cross c)),
    fun h c' ↦ by obtain ⟨c, rfl⟩ := cross.surjective c'; exact (hrel c).trans (h c)⟩

/-- Relabelling half-edges and crossings preserves and reflects plus-adequacy. -/
@[simp] theorem isPlusAdequate_relabel_iff (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) : (D.relabel half cross).IsPlusAdequate ↔ D.IsPlusAdequate :=
  card_circlesAt_relabel_iff D half cross true

/-- Relabelling half-edges and crossings preserves and reflects minus-adequacy. -/
@[simp] theorem isMinusAdequate_relabel_iff (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) : (D.relabel half cross).IsMinusAdequate ↔ D.IsMinusAdequate :=
  card_circlesAt_relabel_iff D half cross false

/-- Relabelling half-edges and crossings preserves and reflects adequacy. -/
@[simp] theorem isAdequate_relabel_iff (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) : (D.relabel half cross).IsAdequate ↔ D.IsAdequate := by
  simp [isAdequate_iff]

private theorem card_circlesAt_rotateCrossing (D : PDCode n) (i : Fin n) (s : Fin n → Bool)
    (c : Fin n) : #((D.rotateCrossing i).circlesAt s c) = #(D.circlesAt s c) := by
  by_cases hci : c = i
  · subst hci
    exact ((SmoothingEquiv.rotateCrossing D c s).card_circlesAt_eq (finRotate 4)⁻¹ fun k ↦ by
      simp [Perm.inv_def, finRotate_symm_apply]).symm
  · exact ((SmoothingEquiv.rotateCrossing D i s).card_circlesAt_eq (Equiv.refl _) fun k ↦ by
      simp [hci]).symm

/-- Rotating the starting slot of a crossing preserves and reflects plus-adequacy. -/
@[simp] theorem isPlusAdequate_rotateCrossing_iff (D : PDCode n) (i : Fin n) :
    (D.rotateCrossing i).IsPlusAdequate ↔ D.IsPlusAdequate := by
  simp only [isPlusAdequate_iff, card_circlesAt_rotateCrossing]

/-- Rotating the starting slot of a crossing preserves and reflects minus-adequacy. -/
@[simp] theorem isMinusAdequate_rotateCrossing_iff (D : PDCode n) (i : Fin n) :
    (D.rotateCrossing i).IsMinusAdequate ↔ D.IsMinusAdequate := by
  simp only [isMinusAdequate_iff, card_circlesAt_rotateCrossing]

/-- Rotating the starting slot of a crossing preserves and reflects adequacy. -/
@[simp] theorem isAdequate_rotateCrossing_iff (D : PDCode n) (i : Fin n) :
    (D.rotateCrossing i).IsAdequate ↔ D.IsAdequate := by simp [isAdequate_iff]

/-- Universal integer Kauffman bracket $\langle D \rangle_{\mathbb{Z}}$ in `ℤ[T;T⁻¹]`. -/
noncomputable def intKauffmanBracket (D : PDCode n) : ℤ[T;T⁻¹] :=
  D.kauffmanBracket (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit

/-- Definitional unfolding of `TauCeti.PDCode.intKauffmanBracket`. -/
theorem intKauffmanBracket_def (D : PDCode n) :
    D.intKauffmanBracket = D.kauffmanBracket (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit := (rfl)

/-- Relabelling half-edges and crossings preserves the universal integer Kauffman bracket. -/
@[simp] theorem intKauffmanBracket_relabel (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) : (D.relabel half cross).intKauffmanBracket = D.intKauffmanBracket := by
  simp [intKauffmanBracket_def]

/-- Rotating the starting slot of a crossing preserves the universal integer Kauffman bracket. -/
@[simp] theorem intKauffmanBracket_rotateCrossing (D : PDCode n) (i : Fin n) :
    (D.rotateCrossing i).intKauffmanBracket = D.intKauffmanBracket := by
  simp [intKauffmanBracket_def]

/-- Mirror reflection inverts the indeterminate in the universal integer Kauffman bracket. -/
@[simp] theorem intKauffmanBracket_mirror (D : PDCode n) :
    D.mirror.intKauffmanBracket = LaurentPolynomial.invert D.intKauffmanBracket := by
  rw [intKauffmanBracket_def, intKauffmanBracket_def, kauffmanBracket_mirror, kauffmanBracket_def,
    kauffmanBracket_def, map_sum]
  have hu_inv : (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    simpa using val_isUnit_T_unit_inv_pow (R := ℤ) 1 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_mul, map_pow, stateWeight_def, stateWeight_def, Units.coe_prod, Units.coe_prod, map_prod,
    jonesDelta_inv, jonesDelta_def]
  exact congrArg₂ _ (Finset.prod_congr rfl fun i _ ↦ by cases s i <;> simp [hu_inv])
    (congrArg (· ^ _) (by simp [hu_inv, add_comm]))

/-- Minimum Laurent exponent $E_{\min}(D) \in \mathbb{Z}$ (`0` if `intKauffmanBracket = 0`). -/
noncomputable def kauffmanMinExp (D : PDCode n) : ℤ :=
  PaperLib.LaurentPolynomial.minExp D.intKauffmanBracket

/-- Definitional unfolding of `TauCeti.PDCode.kauffmanMinExp`. -/
theorem kauffmanMinExp_def (D : PDCode n) :
    D.kauffmanMinExp = PaperLib.LaurentPolynomial.minExp D.intKauffmanBracket := (rfl)

/-- Maximum Laurent exponent $E_{\max}(D) \in \mathbb{Z}$ (`0` if `intKauffmanBracket = 0`). -/
noncomputable def kauffmanMaxExp (D : PDCode n) : ℤ :=
  PaperLib.LaurentPolynomial.maxExp D.intKauffmanBracket

/-- Definitional unfolding of `TauCeti.PDCode.kauffmanMaxExp`. -/
theorem kauffmanMaxExp_def (D : PDCode n) :
    D.kauffmanMaxExp = PaperLib.LaurentPolynomial.maxExp D.intKauffmanBracket := (rfl)

/-- For every PD-code `D`, `D.kauffmanMinExp ≤ D.kauffmanMaxExp`. -/
theorem kauffmanMinExp_le_kauffmanMaxExp (D : PDCode n) : D.kauffmanMinExp ≤ D.kauffmanMaxExp :=
  PaperLib.LaurentPolynomial.minExp_le_maxExp D.intKauffmanBracket

/-- Relabelling half-edges and crossings preserves the minimum Kauffman bracket exponent. -/
@[simp] theorem kauffmanMinExp_relabel (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) : (D.relabel half cross).kauffmanMinExp = D.kauffmanMinExp := by
  simp [kauffmanMinExp_def]

/-- Relabelling half-edges and crossings preserves the maximum Kauffman bracket exponent. -/
@[simp] theorem kauffmanMaxExp_relabel (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) : (D.relabel half cross).kauffmanMaxExp = D.kauffmanMaxExp := by
  simp [kauffmanMaxExp_def]

/-- Rotating the starting slot of a crossing preserves the minimum Kauffman bracket exponent. -/
@[simp] theorem kauffmanMinExp_rotateCrossing (D : PDCode n) (i : Fin n) :
    (D.rotateCrossing i).kauffmanMinExp = D.kauffmanMinExp := by simp [kauffmanMinExp_def]

/-- Rotating the starting slot of a crossing preserves the maximum Kauffman bracket exponent. -/
@[simp] theorem kauffmanMaxExp_rotateCrossing (D : PDCode n) (i : Fin n) :
    (D.rotateCrossing i).kauffmanMaxExp = D.kauffmanMaxExp := by simp [kauffmanMaxExp_def]

/-- Mirror reflection sends the minimum Kauffman bracket exponent to the negated maximum. -/
@[simp] theorem kauffmanMinExp_mirror (D : PDCode n) :
    D.mirror.kauffmanMinExp = -D.kauffmanMaxExp := by
  simp [kauffmanMinExp_def, kauffmanMaxExp_def]

/-- Mirror reflection sends the maximum Kauffman bracket exponent to the negated minimum. -/
@[simp] theorem kauffmanMaxExp_mirror (D : PDCode n) :
    D.mirror.kauffmanMaxExp = -D.kauffmanMinExp := by
  simp [kauffmanMaxExp_def, kauffmanMinExp_def]

/-- Kauffman bracket spread $\mathrm{sp}_{\langle \cdot \rangle}(D) \in \mathbb{N}$ of `D`. -/
noncomputable def kauffmanSpread (D : PDCode n) : ℕ :=
  PaperLib.LaurentPolynomial.expSpan D.intKauffmanBracket

/-- Definitional unfolding of `TauCeti.PDCode.kauffmanSpread`. -/
theorem kauffmanSpread_def (D : PDCode n) :
    D.kauffmanSpread = PaperLib.LaurentPolynomial.expSpan D.intKauffmanBracket := (rfl)

/-- Casting the Kauffman bracket spread to `ℤ` equals `kauffmanMaxExp - kauffmanMinExp`. -/
@[simp] theorem natCast_kauffmanSpread (D : PDCode n) :
    (D.kauffmanSpread : ℤ) = D.kauffmanMaxExp - D.kauffmanMinExp :=
  PaperLib.LaurentPolynomial.coe_expSpan D.intKauffmanBracket

/-- Relabelling half-edges and crossings preserves the Kauffman bracket spread. -/
@[simp] theorem kauffmanSpread_relabel (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) : (D.relabel half cross).kauffmanSpread = D.kauffmanSpread := by
  simp [kauffmanSpread_def]

/-- Rotating the starting slot of a crossing preserves the Kauffman bracket spread. -/
@[simp] theorem kauffmanSpread_rotateCrossing (D : PDCode n) (i : Fin n) :
    (D.rotateCrossing i).kauffmanSpread = D.kauffmanSpread := by simp [kauffmanSpread_def]

/-- Mirror reflection preserves the Kauffman bracket spread. -/
@[simp] theorem kauffmanSpread_mirror (D : PDCode n) :
    D.mirror.kauffmanSpread = D.kauffmanSpread := by
  simp [kauffmanSpread_def]
end Definitions
end PDCode
namespace OrientedPDCode
section JonesSpread
variable {n m : ℕ}
/-- Minimum Jones $T$-exponent of `D.jonesPolynomial` (`0` if `D.jonesPolynomial = 0`). -/
noncomputable def jonesMinExp (D : OrientedPDCode n) : ℤ :=
  PaperLib.LaurentPolynomial.minExp D.jonesPolynomial

/-- Definitional unfolding of `TauCeti.OrientedPDCode.jonesMinExp`. -/
theorem jonesMinExp_def (D : OrientedPDCode n) :
    D.jonesMinExp = PaperLib.LaurentPolynomial.minExp D.jonesPolynomial := (rfl)

/-- Maximum Jones $T$-exponent of `D.jonesPolynomial` (`0` if `D.jonesPolynomial = 0`). -/
noncomputable def jonesMaxExp (D : OrientedPDCode n) : ℤ :=
  PaperLib.LaurentPolynomial.maxExp D.jonesPolynomial

/-- Definitional unfolding of `TauCeti.OrientedPDCode.jonesMaxExp`. -/
theorem jonesMaxExp_def (D : OrientedPDCode n) :
    D.jonesMaxExp = PaperLib.LaurentPolynomial.maxExp D.jonesPolynomial := (rfl)

/-- For every oriented PD-code `D`, `D.jonesMinExp ≤ D.jonesMaxExp`. -/
theorem jonesMinExp_le_jonesMaxExp (D : OrientedPDCode n) : D.jonesMinExp ≤ D.jonesMaxExp :=
  PaperLib.LaurentPolynomial.minExp_le_maxExp D.jonesPolynomial

/-- Jones $T$-spread $\mathrm{sp}_T(\vec{D}) \in \mathbb{N}$ of an oriented PD-code `D`. -/
noncomputable def jonesSpread (D : OrientedPDCode n) : ℕ :=
  PaperLib.LaurentPolynomial.expSpan D.jonesPolynomial

/-- Definitional unfolding of `TauCeti.OrientedPDCode.jonesSpread`. -/
theorem jonesSpread_def (D : OrientedPDCode n) :
    D.jonesSpread = PaperLib.LaurentPolynomial.expSpan D.jonesPolynomial := (rfl)

/-- Casting the Jones $T$-spread to `ℤ` equals `jonesMaxExp - jonesMinExp`. -/
@[simp] theorem natCast_jonesSpread (D : OrientedPDCode n) :
    (D.jonesSpread : ℤ) = D.jonesMaxExp - D.jonesMinExp :=
  PaperLib.LaurentPolynomial.coe_expSpan D.jonesPolynomial

/-- Relabelling half-edges and crossings preserves the Jones $T$-spread. -/
@[simp] theorem jonesSpread_relabel (D : OrientedPDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) : (D.relabel half cross).jonesSpread = D.jonesSpread := by
  simp [jonesSpread_def]

/-- Rotating the starting slot of a crossing preserves the Jones $T$-spread. -/
@[simp] theorem jonesSpread_rotateCrossing (D : OrientedPDCode n) (i : Fin n) :
    (D.rotateCrossing i).jonesSpread = D.jonesSpread := by
  simp [jonesSpread_def]

/-- Global orientation reversal preserves the Jones $T$-spread. -/
@[simp] theorem jonesSpread_reverse (D : OrientedPDCode n) :
    D.reverse.jonesSpread = D.jonesSpread := by
  simp [jonesSpread_def]

/-- Mirror reflection preserves the Jones $T$-spread. -/
@[simp] theorem jonesSpread_mirror (D : OrientedPDCode n) :
    D.mirror.jonesSpread = D.jonesSpread := by
  simp [jonesSpread_def]
end JonesSpread
end OrientedPDCode
namespace PDCode
section ComplementaryStateBounds
private theorem card_orbitRelQuotient_le_two_mul_closure_insert {α : Type*} [Finite α]
    (H : Subgroup (Perm α)) (α₀ : Perm α) (hinv : α₀ * α₀ = 1)
    (hnorm : ∀ g ∈ H, α₀ * g * α₀⁻¹ ∈ H) :
    Nat.card (MulAction.orbitRel.Quotient H α) ≤
      2 * Nat.card
        (MulAction.orbitRel.Quotient (Subgroup.closure (insert α₀ (H : Set (Perm α)))) α) := by
  let K := Subgroup.closure (insert α₀ (H : Set (Perm α)))
  have hinv_eq : α₀⁻¹ = α₀ := inv_eq_of_mul_eq_one_right hinv
  have hcoset_inv {f : Perm α} (hf : α₀ * f ∈ H) : α₀ * f⁻¹ ∈ H := by
    have h1 := hnorm (α₀ * f)⁻¹ (H.inv_mem hf)
    rwa [mul_inv_rev, hinv_eq, show α₀ * (f⁻¹ * α₀) * α₀ = α₀ * f⁻¹ * (α₀ * α₀) by group,
      hinv, mul_one] at h1
  have hK_le {g : Perm α} (hg : g ∈ K) : g ∈ H ∨ α₀ * g ∈ H := by
    refine Subgroup.closure_induction (p := fun f _ ↦ f ∈ H ∨ α₀ * f ∈ H) ?_ (Or.inl H.one_mem)
      ?_ (fun f _ hf ↦ hf.elim (Or.inl ∘ H.inv_mem) (Or.inr ∘ hcoset_inv)) hg
    · rintro f (rfl | hf); exacts [Or.inr (hinv.symm ▸ H.one_mem), Or.inl hf]
    · rintro f₁ f₂ _ _ (hf₁ | hf₁) (hf₂ | hf₂)
      · exact Or.inl (H.mul_mem hf₁ hf₂)
      · right; have h1 := H.mul_mem (hnorm f₁ hf₁) hf₂
        rwa [show (α₀ * f₁ * α₀⁻¹) * (α₀ * f₂) = α₀ * (f₁ * f₂) by group] at h1
      · exact Or.inr (by rw [← mul_assoc]; exact H.mul_mem hf₁ hf₂)
      · left; have h1 := H.mul_mem (hnorm (α₀ * f₁) hf₁) hf₂
        rwa [← mul_assoc α₀ α₀ f₁, hinv, one_mul,
          show (f₁ * α₀⁻¹) * (α₀ * f₂) = f₁ * f₂ by group] at h1
  let rep : MulAction.orbitRel.Quotient K α → α := Quotient.out
  let φ : Fin 2 × MulAction.orbitRel.Quotient K α → MulAction.orbitRel.Quotient H α :=
    fun p ↦ Quotient.mk'' (if p.1 = 0 then rep p.2 else α₀ (rep p.2))
  have hφ_surj : Function.Surjective φ := Quotient.ind fun y ↦ by
    let qK : MulAction.orbitRel.Quotient K α := Quotient.mk'' y
    obtain ⟨⟨g, hg⟩, hy⟩ : ∃ k : K, (k : Perm α) • rep qK = y := MulAction.exists_smul_out_eq rfl
    rcases hK_le hg with hgH | hgHA
    · exact ⟨(0, qK), Quotient.sound ⟨⟨g⁻¹, H.inv_mem hgH⟩, by simp [Subgroup.smul_def, ← hy]⟩⟩
    · refine ⟨(1, qK), Quotient.sound ⟨⟨α₀ * g⁻¹, hcoset_inv hgHA⟩, ?_⟩⟩
      have hy' : g (rep qK) = y := hy; change (α₀ * g⁻¹) y = α₀ (rep qK)
      rw [← hy', Perm.mul_apply, Perm.inv_def, symm_apply_apply]
  simpa only [Nat.card_prod, Nat.card_fin] using Nat.card_le_card_of_surjective φ hφ_surj

/-- Each connected component of the crossing graph of `D` contains at least one crossing-bearing
link component, so `Nat.card D.toPermutationTriple.MonodromyOrbit ≤ D.crossingComponentCount`. -/
theorem card_monodromyOrbit_le_crossingComponentCount {n : ℕ} (D : PDCode n) :
    Nat.card D.toPermutationTriple.MonodromyOrbit ≤ D.crossingComponentCount := by
  by_cases hn : n = 0
  · subst hn; have : IsEmpty D.toPermutationTriple.MonodromyOrbit := ⟨Quotient.ind (·.elim0)⟩
    simp
  · let rComp : Fin (4 * n) → Fin (4 * n) → Prop :=
      fun a b ↦ b = D.edgePair.val a ∨ b = D.crossingTurn a
    have htwo := D.isPerfectMatching_crossingTurn.two_mul_card_quotient_eqvGen D.edgePair.prop
    rw [← D.componentPerm_def] at htwo
    let ψ : Quotient (Relation.EqvGen.setoid rComp) → D.toPermutationTriple.MonodromyOrbit :=
      Quotient.lift (fun x ↦ Quotient.mk _ x) fun x y hxy ↦ by
        induction hxy with
        | rel a b hab =>
          rcases hab with rfl | rfl
          · simpa [toPermutationTriple_σ1] using (D.toPermutationTriple.mk_σ1_apply a).symm
          · obtain ⟨z, rfl⟩ := D.halfEdge.surjective a
            obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective z
            have hr1 := D.toPermutationTriple.mk_σ0_apply (D.halfEdge (crossingSlotEquiv n (i, s)))
            have hr2 := D.toPermutationTriple.mk_σ0_apply
              (D.halfEdge (crossingSlotEquiv n (i, s + 1)))
            rw [toPermutationTriple_σ0, crossingRotation_crossing, crossing_apply] at hr1 hr2
            rw [crossingTurn_crossing, crossing_apply, oppositeCrossingSlot_apply,
              ← show s + 1 + 1 = s + 2 by abel]; exact (hr2.trans hr1).symm
        | refl => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    have hcard : Nat.card D.toPermutationTriple.MonodromyOrbit ≤
        Nat.card (Quotient (Relation.EqvGen.setoid rComp)) :=
      Nat.card_le_card_of_surjective ψ (Quotient.ind fun x ↦ ⟨⟦x⟧, rfl⟩)
    rwa [crossingComponentCount_def, ← htwo, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private theorem stateLoopCount_add_stateLoopCount_not_le_both {n : ℕ} (D : PDCode n)
    (s : Fin n → Bool) :
    D.stateLoopCount s + D.stateLoopCount (fun i ↦ !s i) ≤ n + 2 * D.componentCount ∧
      D.stateLoopCount s + D.stateLoopCount (fun i ↦ !s i) ≤
        n + 2 * Nat.card D.toPermutationTriple.MonodromyOrbit +
          2 * D.crossinglessComponentCount := by
  let sbar : Fin n → Bool := fun i ↦ !s i
  let τ₁ := D.smoothingTurn (D.smoothingChoice s)
  let τ₂ := D.smoothingTurn (D.smoothingChoice sbar)
  let α₀ := D.edgePair.val; let σ := τ₁ * α₀; let τ := α₀ * τ₂
  have hα₀_sq : α₀ * α₀ = 1 := Equiv.ext fun x ↦ D.edgePair.apply_apply x
  have hτ₁_sq : τ₁ * τ₁ = 1 := Equiv.ext fun x ↦ D.smoothingTurn_apply_apply _ x
  have hτ₂_sq : τ₂ * τ₂ = 1 := Equiv.ext fun x ↦ D.smoothingTurn_apply_apply _ x
  have hinv_α : α₀⁻¹ = α₀ := inv_eq_of_mul_eq_one_right hα₀_sq
  have hτ₂_τ₁ : τ₂ * τ₁ = D.crossingTurn := Equiv.ext fun h ↦ by
    obtain ⟨z, rfl⟩ := D.halfEdge.surjective h
    obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective z
    have hnot : D.smoothingChoice sbar i = !D.smoothingChoice s i :=
      D.smoothingChoice_eq_not_smoothingChoice (by simp [sbar])
    rw [Perm.mul_apply, smoothingTurn_crossing, crossing_apply, smoothingTurn_crossing,
      crossingTurn_crossing, hnot]
    congr 1; generalize D.smoothingChoice s i = b
    revert k; cases b <;> simp only [Bool.not_true, Bool.not_false, slotSmoothing_true,
      slotSmoothing_false, oppositeCrossingSlot_eq_swap_mul_swap] <;> decide
  have horb_mul : orbitCount (τ * σ) = 2 * n := by
    have hmul : τ * σ = α₀ * D.crossingTurn * α₀⁻¹ := by
      dsimp [σ, τ]; rw [← mul_assoc, mul_assoc α₀ τ₂ τ₁, hτ₂_τ₁, hinv_α]
    have hm := D.isPerfectMatching_crossingTurn.two_mul_orbitCount
    rw [hmul, orbitCount_conj]; rw [Nat.card_fin] at hm; omega
  have hσ_eq : σ = D.statePerm s := (D.statePerm_def s).symm
  have horb_σ : orbitCount σ = 2 * (D.stateLoopCount s - D.crossinglessComponentCount) := by
    obtain ⟨k, hk⟩ := D.even_orbitCount_statePerm s; rw [hσ_eq, stateLoopCount_def, hk]; omega
  have horb_τ : orbitCount τ = 2 * (D.stateLoopCount sbar - D.crossinglessComponentCount) := by
    have hτ_inv : τ = (D.statePerm sbar)⁻¹ := by
      rw [statePerm_def, mul_inv_rev, hinv_α, inv_eq_of_mul_eq_one_right hτ₂_sq]
    obtain ⟨k, hk⟩ := D.even_orbitCount_statePerm sbar
    rw [hτ_inv, orbitCount_inv, stateLoopCount_def, hk]; omega
  have hge (u) : D.crossinglessComponentCount ≤ D.stateLoopCount u := by
    rw [stateLoopCount_def]; omega
  let H := Subgroup.closure ({σ, τ} : Set (Perm (Fin (4 * n))))
  let K := Subgroup.closure (insert α₀ (H : Set (Perm (Fin (4 * n)))))
  have heuler : 2 * (D.stateLoopCount s - D.crossinglessComponentCount) +
      2 * (D.stateLoopCount sbar - D.crossinglessComponentCount) + 2 * n ≤
        4 * n + 2 * Nat.card (MulAction.orbitRel.Quotient H (Fin (4 * n))) := by
    have h := σ.orbitCount_add_orbitCount_add_orbitCount_mul_le τ
    rwa [Nat.card_fin, horb_σ, horb_τ, horb_mul] at h
  have hnorm : ∀ g ∈ H, α₀ * g * α₀⁻¹ ∈ H := fun g hg ↦ by
    refine Subgroup.closure_induction (p := fun g _ ↦ α₀ * g * α₀⁻¹ ∈ H) ?_ (by simp [H.one_mem])
      (fun a b _ _ ha hb ↦ by
        rw [show α₀ * (a * b) * α₀⁻¹ = (α₀ * a * α₀⁻¹) * (α₀ * b * α₀⁻¹) by group]
        exact H.mul_mem ha hb)
      (fun a _ ha ↦ by
        rw [show α₀ * a⁻¹ * α₀⁻¹ = (α₀ * a * α₀⁻¹)⁻¹ by group]; exact H.inv_mem ha) hg
    rintro x (rfl | rfl)
    · have h1 : α₀ * σ * α₀⁻¹ = σ⁻¹ := by
        dsimp [σ]; rw [hinv_α, mul_inv_rev, hinv_α, inv_eq_of_mul_eq_one_right hτ₁_sq,
          mul_assoc, mul_assoc, hα₀_sq, mul_one]
      rw [h1]; exact H.inv_mem (Subgroup.subset_closure (by simp))
    · have h2 : α₀ * τ * α₀⁻¹ = τ⁻¹ := by
        dsimp [τ]; rw [hinv_α, mul_inv_rev, hinv_α, inv_eq_of_mul_eq_one_right hτ₂_sq,
          ← mul_assoc α₀ α₀ τ₂, hα₀_sq, one_mul]
      rw [h2]; exact H.inv_mem (Subgroup.subset_closure (by simp))
  have hHK : Nat.card (MulAction.orbitRel.Quotient H (Fin (4 * n))) ≤
      2 * Nat.card (MulAction.orbitRel.Quotient K (Fin (4 * n))) :=
    card_orbitRelQuotient_le_two_mul_closure_insert H α₀ hα₀_sq hnorm
  have hαK : α₀ ∈ K := Subgroup.subset_closure (Set.mem_insert _ _)
  have hσK : σ ∈ K := Subgroup.subset_closure (.inr (Subgroup.subset_closure (.inl rfl)))
  have hτK : τ ∈ K := Subgroup.subset_closure (.inr (Subgroup.subset_closure (.inr rfl)))
  have hτ₁K : τ₁ ∈ K := by simpa only [σ, mul_assoc, hα₀_sq, mul_one] using K.mul_mem hσK hαK
  have hτ₂K : τ₂ ∈ K := by simpa only [τ, ← mul_assoc, hα₀_sq, one_mul] using K.mul_mem hαK hτK
  have hK_mono : Nat.card (MulAction.orbitRel.Quotient K (Fin (4 * n))) ≤
      Nat.card D.toPermutationTriple.MonodromyOrbit := by
    let f : Fin (4 * n) → MulAction.orbitRel.Quotient K (Fin (4 * n)) := Quotient.mk''
    have hf0 (x : Fin (4 * n)) : f (D.toPermutationTriple.σ0 x) = f x := by
      obtain ⟨z, rfl⟩ := D.halfEdge.surjective x
      obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective z
      rw [toPermutationTriple_σ0, crossingRotation_crossing, ← crossing_apply]
      apply Quotient.sound; change D.crossing i (k + 1) ∈ MulAction.orbit K (D.crossing i k)
      have hkey : ∀ (b : Bool) (t : Fin 4),
          slotSmoothing b t = t + 1 ∨ slotSmoothing (!b) t = t + 1 := by
        intro b; cases b <;> simp only [Bool.not_true, Bool.not_false, slotSmoothing_true,
          slotSmoothing_false] <;> decide
      have hnot : D.smoothingChoice sbar i = !D.smoothingChoice s i :=
        D.smoothingChoice_eq_not_smoothingChoice (by simp [sbar])
      rcases hkey (D.smoothingChoice s i) k with h1 | h2
      · exact ⟨⟨τ₁, hτ₁K⟩, by change τ₁ _ = _; rw [crossing_apply, smoothingTurn_crossing, h1]⟩
      · exact ⟨⟨τ₂, hτ₂K⟩, by
          change τ₂ _ = _; rw [crossing_apply, smoothingTurn_crossing, hnot, h2]⟩
    have hf1 (x : Fin (4 * n)) : f (D.toPermutationTriple.σ1 x) = f x := by
      rw [toPermutationTriple_σ1]; exact Quotient.sound ⟨⟨α₀, hαK⟩, rfl⟩
    let μ : D.toPermutationTriple.MonodromyOrbit → MulAction.orbitRel.Quotient K (Fin (4 * n)) :=
      Quotient.lift f fun x y hxy ↦ by
        obtain ⟨⟨g, hg⟩, rfl⟩ := hxy
        exact D.toPermutationTriple.apply_eq_of_mem_monodromyGroup hf0 hf1 hg y
    exact Nat.card_le_card_of_surjective μ (Quotient.ind fun x ↦ ⟨⟦x⟧, rfl⟩)
  have hmono_comp := card_monodromyOrbit_le_crossingComponentCount D
  have hge_s := hge s; have hge_sb := hge sbar; rw [componentCount_eq]
  exact ⟨by change D.stateLoopCount s + D.stateLoopCount sbar ≤ _; omega,
    by change D.stateLoopCount s + D.stateLoopCount sbar ≤ _; omega⟩

/-- **Universal complementary-state circle bound (link-component form)**: for any PD-code `D` and
state `s`, `D.stateLoopCount s + D.stateLoopCount (fun i ↦ !s i) ≤ n + 2 * D.componentCount`. -/
theorem stateLoopCount_add_stateLoopCount_not_le_componentCount {n : ℕ} (D : PDCode n)
    (s : Fin n → Bool) :
    D.stateLoopCount s + D.stateLoopCount (fun i ↦ !s i) ≤ n + 2 * D.componentCount :=
  (stateLoopCount_add_stateLoopCount_not_le_both D s).1

/-- **Universal complementary-state circle bound (graph-component form)**: for any PD-code `D` and
state `s`, `ℓ_D(s) + ℓ_D(!s) ≤ n + 2 * c_gr(D) + 2 * c₀(D)`. -/
theorem stateLoopCount_add_stateLoopCount_not_le_monodromyOrbit {n : ℕ} (D : PDCode n)
    (s : Fin n → Bool) :
    D.stateLoopCount s + D.stateLoopCount (fun i ↦ !s i) ≤
      n + 2 * Nat.card D.toPermutationTriple.MonodromyOrbit + 2 * D.crossinglessComponentCount :=
  (stateLoopCount_add_stateLoopCount_not_le_both D s).2

/-- For every PD-code `D`, `D.allALoopCount + D.allBLoopCount ≤ n + 2 * D.componentCount`. -/
theorem allALoopCount_add_allBLoopCount_le_componentCount {n : ℕ} (D : PDCode n) :
    D.allALoopCount + D.allBLoopCount ≤ n + 2 * D.componentCount :=
  stateLoopCount_add_stateLoopCount_not_le_componentCount D (fun _ ↦ true)

/-- For every PD-code `D`, `s_A(D) + s_B(D) ≤ n + 2 * c_gr(D) + 2 * c₀(D)`. -/
theorem allALoopCount_add_allBLoopCount_le_monodromyOrbit {n : ℕ} (D : PDCode n) :
    D.allALoopCount + D.allBLoopCount ≤
      n + 2 * Nat.card D.toPermutationTriple.MonodromyOrbit + 2 * D.crossinglessComponentCount :=
  stateLoopCount_add_stateLoopCount_not_le_monodromyOrbit D (fun _ ↦ true)
end ComplementaryStateBounds
section DegreeAndAdequacyBounds
variable {n : ℕ}
private theorem coeff_jonesDelta_pow_succ (k : ℕ) (d : ℤ) :
    (jonesDelta (isUnit_T (R := ℤ) 1).unit ^ (k + 1)).coeff d =
      -((jonesDelta (isUnit_T (R := ℤ) 1).unit ^ k).coeff (d - 2) +
        (jonesDelta (isUnit_T (R := ℤ) 1).unit ^ k).coeff (d + 2)) := by
  have hu : ((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have hu_inv : (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    simpa using val_isUnit_T_unit_inv_pow (R := ℤ) 1 1
  have hδ : jonesDelta (isUnit_T (R := ℤ) 1).unit = -(T 2 + T (-2)) := by
    rw [jonesDelta_def, hu, hu_inv, T_pow, T_pow]; rfl
  rw [pow_succ', hδ, neg_mul, add_mul, AddMonoidAlgebra.coeff_neg, _root_.neg_apply,
    AddMonoidAlgebra.coeff_add, add_apply, LaurentPolynomial.T_mul,
    LaurentPolynomial.coeff_mul_T, LaurentPolynomial.T_mul, LaurentPolynomial.coeff_mul_T,
    sub_neg_eq_add]

private theorem coeff_jonesDelta_pow_eq_zero {k : ℕ} {d : ℤ}
    (hd : 2 * (k : ℤ) < d ∨ d < -2 * (k : ℤ)) :
    (jonesDelta (isUnit_T (R := ℤ) 1).unit ^ k).coeff d = 0 := by
  induction k generalizing d with
  | zero => rw [pow_zero, ← T_zero, T_apply, ite_eq_right_iff]; omega
  | succ k ih => rw [coeff_jonesDelta_pow_succ, ih (by omega), ih (by omega)]; simp

private theorem coeff_jonesDelta_pow_max (k : ℕ) :
    (jonesDelta (isUnit_T (R := ℤ) 1).unit ^ k).coeff (2 * (k : ℤ)) = (-1 : ℤ) ^ k := by
  induction k with
  | zero => simp [← T_zero]
  | succ k ih =>
    rw [coeff_jonesDelta_pow_succ,
      coeff_jonesDelta_pow_eq_zero (k := k) (d := 2 * ((k + 1 : ℕ) : ℤ) + 2) (.inl (by omega)),
      add_zero, show 2 * ((k + 1 : ℕ) : ℤ) - 2 = 2 * (k : ℤ) by omega, ih, pow_succ', neg_one_mul]

private theorem stateWeight_unit_T_eq (s : Fin n → Bool) :
    (stateWeight s (isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) =
      T ((n : ℤ) - 2 * (#{i : Fin n | s i = false} : ℤ)) := by
  have hu_inv : (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    simpa using val_isUnit_T_unit_inv_pow (R := ℤ) 1 1
  rw [stateWeight_def, Units.coe_prod]
  have hterm (i : Fin n) :
      ((bif s i then (isUnit_T (R := ℤ) 1).unit else (isUnit_T (R := ℤ) 1).unit⁻¹ :
        ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (if s i = false then -1 else 1) := by
    cases s i <;> simp [hu_inv]
  simp_rw [hterm, ← LaurentPolynomial.T_sum]; congr 1
  rw [Finset.natCast_card_filter, Finset.mul_sum, show (n : ℤ) = ∑ _ : Fin n, (1 : ℤ) by simp,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by cases s i <;> simp

private theorem stateLoopCount_le_allA_and_allB (D : PDCode n) (s : Fin n → Bool) :
    D.stateLoopCount s ≤ D.allALoopCount + #{i : Fin n | s i = false} ∧
      D.stateLoopCount s + #{i : Fin n | s i = false} ≤ D.allBLoopCount + n := by
  have hA := D.stateLoopCount_le_add_card_filter_ne (fun _ ↦ true) s
  have hB := D.stateLoopCount_le_add_card_filter_ne (fun _ ↦ false) s
  have hfA : (univ.filter fun i : Fin n ↦ true ≠ s i) =
      univ.filter fun i : Fin n ↦ s i = false := by ext i; cases s i <;> simp
  have hfB : (univ.filter fun i : Fin n ↦ false ≠ s i) =
      univ.filter fun i : Fin n ↦ ¬ s i = false := by ext i; cases s i <;> simp
  rw [hfA, ← allALoopCount_def] at hA; rw [hfB, ← allBLoopCount_def] at hB
  have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i : Fin n ↦ s i = false)
  rw [Finset.card_univ, Fintype.card_fin] at hsum; exact ⟨hA, by omega⟩

/-- **Upper degree bound**: if `0 < D.componentCount`, exponents `> n + 2 * (s_A(D) - 1)` vanish. -/
theorem coeff_intKauffmanBracket_eq_zero_of_gt {D : PDCode n} (hc : 0 < D.componentCount) {d : ℤ}
    (hd : (n : ℤ) + 2 * ((D.allALoopCount : ℤ) - 1) < d) :
    D.intKauffmanBracket.coeff d = 0 := by
  rw [intKauffmanBracket_def, kauffmanBracket_def, AddMonoidAlgebra.coeff_sum, sum_apply]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hpos := D.one_le_stateLoopCount_of_componentCount_pos hc s
  have hA : 1 ≤ D.allALoopCount := D.one_le_stateLoopCount_of_componentCount_pos hc (fun _ ↦ true)
  have hle := (stateLoopCount_le_allA_and_allB D s).1
  rw [stateWeight_unit_T_eq, LaurentPolynomial.T_mul, LaurentPolynomial.coeff_mul_T,
    coeff_jonesDelta_pow_eq_zero (.inl (by omega))]

/-- **Lower degree bound**: if `0 < D.componentCount`, every exponent strictly below
`-n - 2 * (s_B(D) - 1)` has zero coefficient in `D.intKauffmanBracket`. -/
theorem coeff_intKauffmanBracket_eq_zero_of_lt {D : PDCode n} (hc : 0 < D.componentCount) {d : ℤ}
    (hd : d < -(n : ℤ) - 2 * ((D.allBLoopCount : ℤ) - 1)) :
    D.intKauffmanBracket.coeff d = 0 := by
  rw [intKauffmanBracket_def, kauffmanBracket_def, AddMonoidAlgebra.coeff_sum, sum_apply]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hpos := D.one_le_stateLoopCount_of_componentCount_pos hc s
  have hB : 1 ≤ D.allBLoopCount := D.one_le_stateLoopCount_of_componentCount_pos hc (fun _ ↦ false)
  have hle := (stateLoopCount_le_allA_and_allB D s).2
  rw [stateWeight_unit_T_eq, LaurentPolynomial.T_mul, LaurentPolynomial.coeff_mul_T,
    coeff_jonesDelta_pow_eq_zero (.inr (by omega))]

/-- If `0 < D.componentCount`, `D.kauffmanSpread ≤ 2 * n + 2 * (s_A(D) + s_B(D) - 2)`. -/
theorem kauffmanSpread_le_of_componentCount_pos {D : PDCode n} (hc : 0 < D.componentCount) :
    D.kauffmanSpread ≤ 2 * n + 2 * (D.allALoopCount + D.allBLoopCount - 2) := by
  have hA : 1 ≤ D.allALoopCount := D.one_le_stateLoopCount_of_componentCount_pos hc (fun _ ↦ true)
  have hB : 1 ≤ D.allBLoopCount := D.one_le_stateLoopCount_of_componentCount_pos hc (fun _ ↦ false)
  rcases eq_or_ne D.intKauffmanBracket 0 with h0 | hne
  · simp [kauffmanSpread_def, h0]
  · have hmax_le : D.kauffmanMaxExp ≤ (n : ℤ) + 2 * ((D.allALoopCount : ℤ) - 1) := by
      by_contra hgt
      exact PaperLib.LaurentPolynomial.coeff_maxExp_ne_zero hne
        (coeff_intKauffmanBracket_eq_zero_of_gt hc (lt_of_not_ge hgt))
    have hmin_ge : -(n : ℤ) - 2 * ((D.allBLoopCount : ℤ) - 1) ≤ D.kauffmanMinExp := by
      by_contra hlt
      exact ((PaperLib.LaurentPolynomial.minExp_eq_iff hne _).mp rfl).1
        (coeff_intKauffmanBracket_eq_zero_of_lt hc (lt_of_not_ge hlt))
    apply Int.ofNat_le.mp; rw [natCast_kauffmanSpread]; omega

/-- Whenever `D.intKauffmanBracket = 1`, its Kauffman bracket spread vanishes. -/
theorem kauffmanSpread_of_intKauffmanBracket_eq_one {D : PDCode n}
    (h1 : D.intKauffmanBracket = 1) : D.kauffmanSpread = 0 := by
  simp [kauffmanSpread_def, h1]

/-- An empty PD-code (`D.componentCount = 0`) has `D.kauffmanSpread = 0`. -/
theorem kauffmanSpread_eq_zero_of_componentCount_eq_zero {D : PDCode n}
    (hc : D.componentCount = 0) : D.kauffmanSpread = 0 := by
  have hn : n = 0 := by by_contra hn; have := D.componentCount_pos hn; omega
  subst hn; have hc0 : D.crossinglessComponentCount = 0 := by simpa [componentCount_eq] using hc
  exact kauffmanSpread_of_intKauffmanBracket_eq_one (by
    rw [intKauffmanBracket_def, kauffmanBracket_eq_jonesDelta_pow, hc0]; rfl)

/-- Unconditional link-component bound: `D.kauffmanSpread ≤ 4 * n + 4 * (D.componentCount - 1)`. -/
theorem kauffmanSpread_le_add_componentCount (D : PDCode n) :
    D.kauffmanSpread ≤ 4 * n + 4 * (D.componentCount - 1) := by
  by_cases hc : D.componentCount = 0
  · rw [kauffmanSpread_eq_zero_of_componentCount_eq_zero hc]; exact Nat.zero_le _
  · have hsp := kauffmanSpread_le_of_componentCount_pos (Nat.pos_of_ne_zero hc)
    have hsum := D.allALoopCount_add_allBLoopCount_le_componentCount; omega

/-- Unconditional graph-component bound on `D.kauffmanSpread`. -/
theorem kauffmanSpread_le_add_monodromyOrbit (D : PDCode n) :
    D.kauffmanSpread ≤ 4 * n +
      4 * (Nat.card D.toPermutationTriple.MonodromyOrbit + D.crossinglessComponentCount - 1) := by
  by_cases hc : D.componentCount = 0
  · rw [kauffmanSpread_eq_zero_of_componentCount_eq_zero hc]; exact Nat.zero_le _
  · have hc_pos := Nat.pos_of_ne_zero hc
    have hsp := kauffmanSpread_le_of_componentCount_pos hc_pos
    have hsum := D.allALoopCount_add_allBLoopCount_le_monodromyOrbit
    have hmono_pos : 0 < Nat.card D.toPermutationTriple.MonodromyOrbit +
        D.crossinglessComponentCount := by
      by_cases hn : n = 0
      · subst hn; simpa [componentCount_eq] using hc_pos
      · have : Nonempty D.toPermutationTriple.MonodromyOrbit := ⟨Quotient.mk'' ⟨0, by omega⟩⟩
        have hcard_pos : 0 < Nat.card D.toPermutationTriple.MonodromyOrbit := Nat.card_pos; omega
    omega

/-- Whenever `D.componentCount ≤ 1`, `D.kauffmanSpread ≤ 4 * n`. -/
theorem kauffmanSpread_le_four_mul_of_componentCount_le_one {D : PDCode n}
    (hc : D.componentCount ≤ 1) : D.kauffmanSpread ≤ 4 * n := by
  have h := D.kauffmanSpread_le_add_componentCount; omega

/-- Whenever `c_gr(D) + c₀(D) ≤ 1`, `D.kauffmanSpread ≤ 4 * n`. -/
theorem kauffmanSpread_le_four_mul_of_monodromyOrbit_add_le_one {D : PDCode n}
    (hm : Nat.card D.toPermutationTriple.MonodromyOrbit + D.crossinglessComponentCount ≤ 1) :
    D.kauffmanSpread ≤ 4 * n := by
  have h := D.kauffmanSpread_le_add_monodromyOrbit; omega

/-- Leading coefficient `(-1) ^ (s_A(D) - 1)` at `n + 2 * (s_A(D) - 1)` for plus-adequate `D`. -/
theorem IsPlusAdequate.coeff_intKauffmanBracket_max {D : PDCode n} (hD : D.IsPlusAdequate)
    (hc : 0 < D.componentCount) :
    D.intKauffmanBracket.coeff ((n : ℤ) + 2 * ((D.allALoopCount : ℤ) - 1)) =
      (-1 : ℤ) ^ (D.allALoopCount - 1) := by
  have hA : 1 ≤ D.allALoopCount := D.one_le_stateLoopCount_of_componentCount_pos hc (fun _ ↦ true)
  rw [intKauffmanBracket_def, kauffmanBracket_def, AddMonoidAlgebra.coeff_sum, sum_apply,
    Finset.sum_eq_single (fun _ : Fin n ↦ true)]
  · have hfilt : (univ.filter fun _ : Fin n ↦ true = false) = ∅ := by ext; simp
    rw [stateWeight_unit_T_eq, hfilt, card_empty, Nat.cast_zero, mul_zero, sub_zero,
      ← allALoopCount_def, LaurentPolynomial.T_mul, LaurentPolynomial.coeff_mul_T,
      show (n : ℤ) + 2 * ((D.allALoopCount : ℤ) - 1) - (n : ℤ) =
        2 * (((D.allALoopCount - 1 : ℕ) : ℤ)) by omega,
      coeff_jonesDelta_pow_max]
  · intro s _ hs
    obtain ⟨c, hsc⟩ := Function.ne_iff.mp hs
    have hsc_false : s c = false := Bool.eq_false_iff.mpr hsc
    let s₁ : Fin n → Bool := Function.update (fun _ ↦ true) c false
    have hst : ∀ j, j ≠ c → (fun _ : Fin n ↦ true) j = s₁ j := fun j hj ↦ by simp [s₁, hj]
    have h2 : #(D.circlesAt (fun _ ↦ true) c) = 2 := hD c
    have h1 := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst (by simp [s₁]) h2
    have hadd := D.stateLoopCount_add_card_circlesAt hst
    rw [← allALoopCount_def, h1, h2] at hadd
    have hle_loops := D.stateLoopCount_le_add_card_filter_ne s₁ s
    have hpos_s := D.one_le_stateLoopCount_of_componentCount_pos hc s
    have hfilt_eq : (univ.filter fun j : Fin n ↦ s j = false) =
        insert c (univ.filter fun j : Fin n ↦ s₁ j ≠ s j) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_insert]
      by_cases hj : j = c
      · subst hj; simp [s₁, hsc_false]
      · simp only [s₁, hj, Function.update_of_ne hj, false_or]; cases s j <;> decide
    have hcard_f : #{j : Fin n | s j = false} = #{j : Fin n | s₁ j ≠ s j} + 1 :=
      (congrArg Finset.card hfilt_eq).trans (Finset.card_insert_of_notMem (by simp [s₁, hsc_false]))
    rw [stateWeight_unit_T_eq, LaurentPolynomial.T_mul, LaurentPolynomial.coeff_mul_T,
      coeff_jonesDelta_pow_eq_zero (.inl (by omega))]
  · intro hmem; exact absurd (mem_univ _) hmem

/-- Every plus-adequate PD-code with `0 < D.componentCount` has nonzero integer Kauffman bracket. -/
theorem IsPlusAdequate.intKauffmanBracket_ne_zero {D : PDCode n} (hD : D.IsPlusAdequate)
    (hc : 0 < D.componentCount) : D.intKauffmanBracket ≠ 0 := fun h0 ↦
  pow_ne_zero _ (by decide : (-1 : ℤ) ≠ 0) ((hD.coeff_intKauffmanBracket_max hc).symm.trans
    (by simp [h0]))

/-- For plus-adequate `D` (`0 < D.componentCount`), `D.kauffmanMaxExp = n + 2 * (s_A(D) - 1)`. -/
theorem IsPlusAdequate.kauffmanMaxExp_eq {D : PDCode n} (hD : D.IsPlusAdequate)
    (hc : 0 < D.componentCount) :
    D.kauffmanMaxExp = (n : ℤ) + 2 * ((D.allALoopCount : ℤ) - 1) :=
  (PaperLib.LaurentPolynomial.maxExp_eq_iff (hD.intKauffmanBracket_ne_zero hc) _).mpr
    ⟨(hD.coeff_intKauffmanBracket_max hc).trans_ne (pow_ne_zero _ (by decide)),
      fun _ hgt ↦ coeff_intKauffmanBracket_eq_zero_of_gt hc hgt⟩

/-- Lowest coefficient `(-1) ^ (s_B(D) - 1)` at `-n - 2 * (s_B(D) - 1)` for minus-adequate `D`. -/
theorem IsMinusAdequate.coeff_intKauffmanBracket_min {D : PDCode n} (hD : D.IsMinusAdequate)
    (hc : 0 < D.componentCount) :
    D.intKauffmanBracket.coeff (-(n : ℤ) - 2 * ((D.allBLoopCount : ℤ) - 1)) =
      (-1 : ℤ) ^ (D.allBLoopCount - 1) := by
  have hm : D.mirror.IsPlusAdequate := (isPlusAdequate_mirror_iff D).mpr hD
  have hmax := hm.coeff_intKauffmanBracket_max (by simpa using hc)
  rw [intKauffmanBracket_mirror, LaurentPolynomial.invert_apply, allALoopCount_mirror] at hmax
  rwa [show -((n : ℤ) + 2 * ((D.allBLoopCount : ℤ) - 1)) =
    -(n : ℤ) - 2 * ((D.allBLoopCount : ℤ) - 1) by ring] at hmax

/-- Every minus-adequate PD-code with `0 < D.componentCount` has `D.intKauffmanBracket ≠ 0`. -/
theorem IsMinusAdequate.intKauffmanBracket_ne_zero {D : PDCode n} (hD : D.IsMinusAdequate)
    (hc : 0 < D.componentCount) : D.intKauffmanBracket ≠ 0 := fun h0 ↦
  pow_ne_zero _ (by decide : (-1 : ℤ) ≠ 0) ((hD.coeff_intKauffmanBracket_min hc).symm.trans
    (by simp [h0]))

/-- For minus-adequate `D` (`0 < D.componentCount`), `D.kauffmanMinExp = -n - 2 * (s_B(D) - 1)`. -/
theorem IsMinusAdequate.kauffmanMinExp_eq {D : PDCode n} (hD : D.IsMinusAdequate)
    (hc : 0 < D.componentCount) :
    D.kauffmanMinExp = -(n : ℤ) - 2 * ((D.allBLoopCount : ℤ) - 1) := by
  have hm : D.mirror.IsPlusAdequate := (isPlusAdequate_mirror_iff D).mpr hD
  have hmax := hm.kauffmanMaxExp_eq (by simpa using hc)
  rw [kauffmanMaxExp_mirror, allALoopCount_mirror] at hmax; omega

/-- Every adequate PD-code with `0 < D.componentCount` has nonzero integer Kauffman bracket. -/
theorem IsAdequate.intKauffmanBracket_ne_zero {D : PDCode n} (hD : D.IsAdequate)
    (hc : 0 < D.componentCount) : D.intKauffmanBracket ≠ 0 :=
  hD.1.intKauffmanBracket_ne_zero hc

/-- **Exact Kauffman bracket spread of an adequate diagram**:
`D.kauffmanSpread = 2 * n + 2 * (D.allALoopCount + D.allBLoopCount - 2)`. -/
theorem IsAdequate.kauffmanSpread_eq {D : PDCode n} (hD : D.IsAdequate)
    (hc : 0 < D.componentCount) :
    D.kauffmanSpread = 2 * n + 2 * (D.allALoopCount + D.allBLoopCount - 2) := by
  have hA : 1 ≤ D.allALoopCount := D.one_le_stateLoopCount_of_componentCount_pos hc (fun _ ↦ true)
  have hB : 1 ≤ D.allBLoopCount := D.one_le_stateLoopCount_of_componentCount_pos hc (fun _ ↦ false)
  exact Int.ofNat_inj.mp (by
    rw [natCast_kauffmanSpread, hD.1.kauffmanMaxExp_eq hc, hD.2.kauffmanMinExp_eq hc]; omega)
end DegreeAndAdequacyBounds
section SpreadInvariance
private theorem neg_unit_T_cube_zpow (k : ℤ) :
    (((-((isUnit_T (R := ℤ) 1).unit ^ 3)) ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      C ((-1 : ℤ) ^ k.natAbs) * T (3 * k) := by
  have hu : ((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have hu_inv : (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    simpa using val_isUnit_T_unit_inv_pow (R := ℤ) 1 1
  have hbase : ((-((isUnit_T (R := ℤ) 1).unit ^ 3) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = C (-1) * T 3 := by
    rw [Units.val_neg, Units.val_pow_eq_pow_val, hu, T_pow, map_neg, map_one, neg_one_mul]; rfl
  have hbase_inv : (((-((isUnit_T (R := ℤ) 1).unit ^ 3))⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      C (-1) * T (-3) := by
    rw [inv_neg, Units.val_neg, Units.inv_pow_eq_pow_inv, hu_inv, T_pow, map_neg, map_one,
      neg_one_mul]; rfl
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, Units.val_one, Int.natAbs_zero, pow_zero, map_one, one_mul, mul_zero,
      T_zero]
  | succ m ih =>
    rw [zpow_add_one, Units.val_mul, ih, hbase, show ((m : ℤ) + 1).natAbs = m + 1 by omega,
      Int.natAbs_natCast, pow_succ, map_mul,
      show (C ((-1 : ℤ) ^ m) * T (3 * (m : ℤ))) * (C (-1) * T 3) =
        (C ((-1 : ℤ) ^ m) * C (-1)) * (T (3 * (m : ℤ)) * T 3) by ring, ← T_add]
    exact congrArg (_ * T ·) (by ring)
  | pred m ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, ih, hbase_inv, ← sub_eq_add_neg,
      show (-(m : ℤ) - 1).natAbs = m + 1 by omega, show (-(m : ℤ)).natAbs = m by omega,
      pow_succ, map_mul, show (C ((-1 : ℤ) ^ m) * T (3 * -(m : ℤ))) * (C (-1) * T (-3)) =
        (C ((-1 : ℤ) ^ m) * C (-1)) * (T (3 * -(m : ℤ)) * T (-3)) by ring, ← T_add]
    exact congrArg (_ * T ·) (by ring)

private theorem expSpan_neg (p : ℤ[T;T⁻¹]) : expSpan (-p) = expSpan p := by
  have hmax (q : ℤ[T;T⁻¹]) : maxExp (-q) = maxExp q := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · exact (maxExp_eq_iff (neg_ne_zero.mpr hq) _).mpr
        ⟨by simpa using coeff_maxExp_ne_zero hq,
          fun m hm ↦ by simpa using coeff_eq_zero_of_maxExp_lt q hm⟩
  rw [expSpan_def, expSpan_def, hmax, minExp_def, minExp_def, map_neg, hmax]

private theorem expSpan_C_mul_T_mul {s : ℤ} (hs : s = 1 ∨ s = -1) (e : ℤ) (p : ℤ[T;T⁻¹]) :
    expSpan ((C s * T e) * p) = expSpan p := by
  rcases hs with rfl | rfl
  · rw [map_one, one_mul, expSpan_T_mul]
  · rw [map_neg, map_one, neg_one_mul, neg_mul, expSpan_neg, expSpan_T_mul]

/-- **Unoriented Reidemeister invariance of the Kauffman bracket spread**: if
`PDCode.ReidemeisterEquiv D D'`, then `D.kauffmanSpread = D'.kauffmanSpread`. -/
theorem ReidemeisterEquiv.kauffmanSpread_eq {n m : ℕ} {D : PDCode n} {D' : PDCode m}
    (h : ReidemeisterEquiv D D') : D.kauffmanSpread = D'.kauffmanSpread := by
  obtain ⟨k, hk⟩ := h.exists_kauffmanBracket_eq
  have hEq : D'.intKauffmanBracket =
      (C ((-1 : ℤ) ^ k.natAbs) * T (3 * k)) * D.intKauffmanBracket := by
    rw [intKauffmanBracket_def, intKauffmanBracket_def, hk (isUnit_T (R := ℤ) 1).unit,
      neg_unit_T_cube_zpow]
  rw [kauffmanSpread_def, kauffmanSpread_def, hEq,
    expSpan_C_mul_T_mul (neg_one_pow_eq_or ℤ k.natAbs)]
end SpreadInvariance
end PDCode
namespace OrientedPDCode
private theorem coeff_eval₂_C_T_neg_two (f : ℤ[T;T⁻¹]) (d : ℤ) :
    (eval₂ C ((isUnit_T (R := ℤ) 1).unit⁻¹ ^ 2) f).coeff d =
      if Even d then f.coeff (-(d / 2)) else 0 := by
  have hu : (((isUnit_T (R := ℤ) 1).unit⁻¹ ^ 2 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-2) := by
    simpa using val_isUnit_T_unit_inv_pow (R := ℤ) 1 2
  have hC : (C : ℤ →+* ℤ[T;T⁻¹]) = algebraMap ℤ ℤ[T;T⁻¹] := RingHom.ext C_eq_algebraMap
  have heval (g : ℤ[T;T⁻¹]) : eval₂ C ((isUnit_T (R := ℤ) 1).unit⁻¹ ^ 2) g =
      AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight (-2)) g := by
    rw [hC, ← laurentEval_eq_eval₂,
      laurentEval_unique _ (AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight (-2)))
        (by rw [mapDomainAlgHom_mulRight_T, one_mul, hu])]
  rw [heval f]; clear heval
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      add_apply, add_apply, hp, hq]; split_ifs <;> simp
  | C_mul_T n a =>
    rw [map_mul, mapDomainAlgHom_mulRight_T, show (AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ
      (AddMonoidHom.mulRight (-2))) (C a) = C a by simp,
      ← single_eq_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases he : Even d
    · obtain ⟨k, rfl⟩ := he; have hk : Even (k + k) := ⟨k, rfl⟩
      simp only [hk, ↓reduceIte, show (k + k) / 2 = k by omega]; split_ifs <;> omega
    · simp only [he, ↓reduceIte]; split_ifs with h1
      · exfalso; exact he ⟨-n, by omega⟩
      · rfl

/-- **Comparison between the Kauffman bracket spread and Jones $T$-spread**:
`D.toPDCode.kauffmanSpread = 2 * D.jonesSpread`. -/
theorem kauffmanSpread_toPDCode {n : ℕ} (D : OrientedPDCode n) :
    D.toPDCode.kauffmanSpread = 2 * D.jonesSpread := by
  let u := (isUnit_T (R := ℤ) 1).unit; let q := eval₂ C (u⁻¹ ^ 2) D.jonesPolynomial
  have hnorm : q = D.normalizedKauffmanBracket u := by
    simpa only [q, Subsingleton.elim (Int.castRingHom ℤ[T;T⁻¹]) C] using D.eval₂_jonesPolynomial u
  have hint : D.toPDCode.intKauffmanBracket =
      (C ((-1 : ℤ) ^ D.writhe.natAbs) * T (3 * D.writhe)) * q := by
    rw [hnorm, normalizedKauffmanBracket_def, PDCode.intKauffmanBracket_def, ← mul_assoc]
    have hinv : (C ((-1 : ℤ) ^ D.writhe.natAbs) * T (3 * D.writhe)) *
        (((-u ^ 3) ^ (-D.writhe) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = 1 := by
      rw [← PDCode.neg_unit_T_cube_zpow D.writhe, ← Units.val_mul, ← zpow_add, add_neg_cancel,
        zpow_zero, Units.val_one]
    rw [hinv, one_mul]
  rw [PDCode.kauffmanSpread_def, hint, PDCode.expSpan_C_mul_T_mul (neg_one_pow_eq_or ℤ _),
    jonesSpread_def]
  rcases eq_or_ne D.jonesPolynomial 0 with hj | hj
  · simp [q, hj]
  · have hq_coeff (r : ℤ) : q.coeff (-2 * r) = D.jonesPolynomial.coeff r := by
      rw [coeff_eval₂_C_T_neg_two, ite_eq_left_iff.mpr fun h ↦ absurd ⟨-r, by ring⟩ h,
        show -((-2 * r) / 2) = r by omega]
    obtain ⟨hmax_ne, hmax_gt⟩ := (maxExp_eq_iff hj (maxExp D.jonesPolynomial)).mp rfl
    obtain ⟨hmin_ne, hmin_lt⟩ := (minExp_eq_iff hj (minExp D.jonesPolynomial)).mp rfl
    have hq_ne : q ≠ 0 := fun h0 ↦ hmax_ne (by simpa [h0] using (hq_coeff _).symm)
    have hmax_q : maxExp q = -2 * minExp D.jonesPolynomial := by
      refine (maxExp_eq_iff hq_ne _).mpr ⟨by rwa [hq_coeff], fun m hm ↦ ?_⟩
      rw [coeff_eval₂_C_T_neg_two]
      split_ifs with he
      · obtain ⟨k, rfl⟩ := he; exact hmin_lt _ (by omega)
      · rfl
    have hmin_q : minExp q = -2 * maxExp D.jonesPolynomial := by
      refine (minExp_eq_iff hq_ne _).mpr ⟨by rwa [hq_coeff], fun m hm ↦ ?_⟩
      rw [coeff_eval₂_C_T_neg_two]
      split_ifs with he
      · obtain ⟨k, rfl⟩ := he; exact hmax_gt _ (by omega)
      · rfl
    apply Int.ofNat_inj.mp
    rw [coe_expSpan, Nat.cast_mul, Nat.cast_ofNat, coe_expSpan, hmax_q, hmin_q]; omega

/-- Oriented Reidemeister equivalence preserves the Jones $T$-spread. -/
theorem ReidemeisterEquiv.jonesSpread_eq {n m : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (h : ReidemeisterEquiv D D') : D.jonesSpread = D'.jonesSpread := by
  simp only [jonesSpread_def, h.jonesPolynomial_eq]
end OrientedPDCode
namespace PDCode
section Witnesses
/-- The standard `3`-crossing right-handed trefoil PD-code is adequate. -/
theorem isAdequate_rightHandedTrefoilPDCode : rightHandedTrefoilPDCode.toPDCode.IsAdequate := by
  let D := rightHandedTrefoilPDCode.toPDCode
  have hcr (c : Fin 3) (k : Fin 4) : D.crossing c k = crossingSlotEquiv 3 (c, k) := by
    rw [crossing_apply]; simp [D]
  have hedge (i : Fin 3) (s : Fin 4) :
      D.edgePair.val (crossingSlotEquiv 3 (i, s)) =
        crossingSlotEquiv 3 (rightHandedTrefoilArcPair.val (i, s)) :=
    rightHandedTrefoilPDCode_edgePair_apply i s
  have hst (b : Bool) : D.statePerm (fun _ ↦ b) =
      (crossingSlotEquiv 3).permCongr
        ((prodCongrRight fun _ : Fin 3 ↦ slotSmoothing (!b)) *
          rightHandedTrefoilArcPair.val) := by
    refine Equiv.ext fun x ↦ ?_
    obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv 3).surjective x
    let q := rightHandedTrefoilArcPair.val (i, s)
    have hover : D.overPair q.1 = false := rightHandedTrefoilPDCode_overPair q.1
    have hch : D.smoothingChoice (fun _ ↦ b) q.1 = !b := by
      cases b
      · rw [D.smoothingChoice_of_false rfl, hover]
      · rw [D.smoothingChoice_of_true rfl, hover]; rfl
    have hturn := D.smoothingTurn_crossing (D.smoothingChoice (fun _ ↦ b)) q.1 q.2
    rw [rightHandedTrefoilPDCode_halfEdge, Perm.coe_one, id_eq, hcr, hch] at hturn
    rwa [statePerm_apply, hedge, permCongr_apply, symm_apply_apply, Perm.mul_apply,
      prodCongrRight_apply]
  have hnot_same {β : Type} (σ : Perm (Fin 3 × Fin 4)) (f : Fin 3 × Fin 4 → β)
      (hf : ∀ p, f (σ p) = f p) {x y : Fin 3 × Fin 4} (hxy : f x ≠ f y) : ¬ σ.SameCycle x y := by
    rintro ⟨k, rfl⟩
    have hinv (p : Fin 3 × Fin 4) : f (σ⁻¹ p) = f p := by simpa using (hf (σ⁻¹ p)).symm
    have hzpow : ∀ (m : ℤ) (p : Fin 3 × Fin 4), f ((σ ^ m) p) = f p := fun m ↦ by
      induction m using Int.induction_on with
      | zero => intro p; rfl
      | succ n ih => intro p; rw [zpow_add_one, Perm.mul_apply, ih, hf]
      | pred n ih => intro p; rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Perm.mul_apply, ih, hinv]
    exact hxy (hzpow k x).symm
  refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
  · rw [card_circlesAt_eq_two_iff, ne_eq, CrossingCircle.mk_eq_mk_iff, hcr, hcr, hedge,
      hst true, sameCycle_permCongr, sameCycle_permCongr, not_or]
    have hinv : ∀ p : Fin 3 × Fin 4,
        (((prodCongrRight fun _ : Fin 3 ↦ slotSmoothing (!true)) *
          rightHandedTrefoilArcPair.val) p).2 = p.2 := by
      rintro ⟨i, s⟩; fin_cases i <;> fin_cases s <;>
        simp [slotSmoothing_false, Equiv.swap_apply_def]
    refine ⟨hnot_same _ Prod.snd hinv (by simp), hnot_same _ Prod.snd hinv ?_⟩
    fin_cases c <;> simp
  · rw [card_circlesAt_eq_two_iff, ne_eq, CrossingCircle.mk_eq_mk_iff, hcr, hcr, hedge,
      hst false, sameCycle_permCongr, sameCycle_permCongr, not_or]
    let g : Fin 3 × Fin 4 → Fin 3 := fun p ↦ if p.2 = 0 ∨ p.2 = 1 then p.1 else p.1 + 1
    have hinv : ∀ p : Fin 3 × Fin 4,
        g (((prodCongrRight fun _ : Fin 3 ↦ slotSmoothing (!false)) *
          rightHandedTrefoilArcPair.val) p) = g p := by
      rintro ⟨i, s⟩; fin_cases i <;> fin_cases s <;>
        simp [g, slotSmoothing_true, Equiv.swap_apply_def]
    refine ⟨hnot_same _ g hinv ?_, hnot_same _ g hinv ?_⟩ <;> (fin_cases c <;> simp [g])

/-- The `1`-crossing kink `PDCode.kink` is plus-adequate (`s_A = 2`, `s_B = 1`). -/
theorem isPlusAdequate_kink : kink.IsPlusAdequate := by
  intro c; obtain rfl : c = 0 := Subsingleton.elim c 0
  have h1 := kink.stateLoopCount_add_card_circlesAt (s := fun _ ↦ true) (t := fun _ ↦ false)
    (c := 0) (fun j hj ↦ absurd (Subsingleton.elim j 0) hj)
  have h2 := kink.card_circlesAt_le_two (fun _ ↦ true) 0
  have h3 := (kink.circlesAt_nonempty (fun _ ↦ false) 0).card_pos
  rw [stateLoopCount_kink_true, stateLoopCount_kink_false] at h1; omega

/-- The `1`-crossing kink `PDCode.kink` is not minus-adequate. -/
theorem not_isMinusAdequate_kink : ¬ kink.IsMinusAdequate := by
  intro h; have h0 := h 0
  have h1 := kink.stateLoopCount_add_card_circlesAt (s := fun _ ↦ true) (t := fun _ ↦ false)
    (c := 0) (fun j hj ↦ absurd (Subsingleton.elim j 0) hj)
  have h2 := kink.card_circlesAt_le_two (fun _ ↦ true) 0
  rw [stateLoopCount_kink_true, stateLoopCount_kink_false, h0] at h1; omega

/-- The mirrored `1`-crossing kink `PDCode.kink.mirror` is not plus-adequate. -/
theorem not_isPlusAdequate_kink_mirror : ¬ kink.mirror.IsPlusAdequate := by
  rw [isPlusAdequate_mirror_iff]; exact not_isMinusAdequate_kink

/-- The `1`-crossing kink `PDCode.kink` is not adequate. -/
theorem not_isAdequate_kink : ¬ kink.IsAdequate := fun h ↦ not_isMinusAdequate_kink h.2

/-- The `1`-crossing kink `PDCode.kink` has `kauffmanSpread = 0 < 4 * 1`. -/
@[simp] theorem kauffmanSpread_kink : kink.kauffmanSpread = 0 := by
  rw [reidemeisterEquiv_kink_unknot.kauffmanSpread_eq]
  refine kauffmanSpread_of_intKauffmanBracket_eq_one ?_
  rw [intKauffmanBracket_def, kauffmanBracket_eq_jonesDelta_pow,
    ← (OrientedPDCode.unknot true).card_crossinglessComponents,
    OrientedPDCode.crossinglessComponents_unknot]; simp
end Witnesses
end PDCode
end TauCeti
