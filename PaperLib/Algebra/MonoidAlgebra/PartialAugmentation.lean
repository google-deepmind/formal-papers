module

public import PaperLib.Algebra.MonoidAlgebra.ClassTrace
public import TauCeti.RepresentationTheory.CharacterTable.Table

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Algebra.Group.Conj
import TauCeti.Algebra.Group.ConjFinite
import TauCeti.Algebra.MonoidAlgebra.Trace
import TauCeti.LinearAlgebra.End.FiniteOrder
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Partial Augmentations, Luthar–Passi Character Expansion, and Torsion/Idempotent Bounds

This module develops the conjugacy-class partial augmentation calculus on group rings
`MonoidAlgebra R G`, together with the Luthar–Passi character expansion, the weighted Parseval
identity, the Hales–Luthar–Passi bounds on finite-order elements, and the Zalesskii and Weiss
bounds on group-ring idempotents over finite groups under standard Lean axioms:

1. **Partial augmentations (`def:pa-partial-augmentation`, `lem:pa-basic-properties`)**: defines
   `MonoidAlgebra.partialAugmentation y u` via `MonoidAlgebra.classTraceLinearMap`, proving its
   support-sum formula, conjugacy invariance, basis evaluations, linearity, traciality, ring-map
   functoriality, and augmentation decomposition.
2. **Luthar–Passi formula and Parseval identity (`thm:pa-luthar-passi-parseval`)**: extends
   irreducible complex characters to `ℂ[G]` via `MonoidAlgebra.irreducibleCharEval` and proves
   the Luthar–Passi character expansion and weighted Parseval identity.
3. **Hales–Luthar–Passi torsion bounds (`thm:pa-torsion-bounds`)**: bounds character norms and
   partial augmentations of finite-order elements in `ℂ[G]` and `ℤ[G]`.
4. **Zalesskii, Weiss, and Cauchy–Schwarz idempotent bounds (`thm:pa-idempotent-bounds`)**:
   relates `ε_1(e)` to `finrank_ℂ (ℂ[G] e)`, proves Zalesskii's rationality and strict `[0, 1]`
   theorem, establishes the idempotent Parseval and Weiss bounds, and proves the Cauchy–Schwarz
   conjugacy-class subset-sum bound `(∑_{C ∈ S} ε_C(e))² ≤ |G|` in `ℚ[G]`.
5. **Symmetric-group witness (`rem:pa-s3-witness`)**: exhibits the non-central idempotent
   `(1 / 2) • (1 + (0 1))` in `ℚ[S₃]` with partial augmentations `1 / 2` at `1` and `(0 1)`.

## Main declarations

* `MonoidAlgebra.partialAugmentation`, `MonoidAlgebra.partialAugmentation_eq_sum`,
  `MonoidAlgebra.partialAugmentation_mul_comm`, `MonoidAlgebra.partialAugmentation_mapRingHom`,
  `MonoidAlgebra.sum_classTrace_conjClasses_eq_augmentation`.
* `MonoidAlgebra.irreducibleCharEval`, `MonoidAlgebra.irreducibleCharEval_eq_sum_conjClasses`,
  `MonoidAlgebra.card_mul_partialAugmentation_eq_sum_characterTable`,
  `MonoidAlgebra.card_mul_sum_norm_sq_classTrace_div_eq_sum_norm_sq_char`.
* `MonoidAlgebra.norm_irreducibleCharEval_le_characterDegree`,
  `MonoidAlgebra.sum_norm_sq_classTrace_div_le_one_of_pow_eq_one`,
  `MonoidAlgebra.norm_sq_partialAugmentation_le_card_conjClass_of_pow_eq_one`,
  `MonoidAlgebra.sq_partialAugmentation_int_le_card_conjClass_of_isOfFinOrder`,
  `MonoidAlgebra.sq_partialAugmentation_int_le_card_of_isOfFinOrder`.
* `MonoidAlgebra.card_mul_partialAugmentation_one_eq_finrank_of_isIdempotentElem`,
  `MonoidAlgebra.exists_rat_partialAugmentation_one_of_isIdempotentElem`,
  `MonoidAlgebra.sum_norm_sq_classTrace_div_le_of_isIdempotentElem`,
  `MonoidAlgebra.norm_sq_partialAugmentation_le_of_isIdempotentElem`,
  `MonoidAlgebra.sq_sum_classTrace_rat_le_card_of_isIdempotentElem`,
  `MonoidAlgebra.sq_partialAugmentation_rat_le_card_of_isIdempotentElem`.
* `MonoidAlgebra.permFinThreeSwapIdempotent`,
  `MonoidAlgebra.isIdempotentElem_permFinThreeSwapIdempotent`.

## References

* Victor Bovdi, Attila Maroti, *On partial augmentations of elements in integral group rings*,
  arXiv:2108.06977 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace MonoidAlgebra

/-! ### 1. Partial Augmentations on Arbitrary Group Rings -/

section Basic

variable {R G : Type*} [Semiring R] [Group G]

/-- The **partial augmentation** `ε_y(u)` of `u : MonoidAlgebra R G` at the conjugacy class of
`y : G`, defined as the `(ConjClasses.mk y)`-coordinate of `classTraceLinearMap R G u`. -/
noncomputable def partialAugmentation (y : G) (u : MonoidAlgebra R G) : R :=
  classTraceLinearMap R G u (ConjClasses.mk y)

/-- Explicit `classTraceLinearMap` evaluation formula for `MonoidAlgebra.partialAugmentation`. -/
theorem partialAugmentation_def (y : G) (u : MonoidAlgebra R G) :
    partialAugmentation y u = classTraceLinearMap R G u (ConjClasses.mk y) := by
  rfl

/-- Explicit support-sum formula for `partialAugmentation y u`: the sum of `u.coeff g` over all
`g ∈ u.coeff.support` conjugate to `y`. -/
theorem partialAugmentation_eq_sum (y : G) [DecidablePred (IsConj y)] (u : MonoidAlgebra R G) :
    partialAugmentation y u = ∑ g ∈ u.coeff.support with IsConj y g, u.coeff g := by
  let _ : DecidableEq (ConjClasses G) := Classical.decEq (ConjClasses G)
  rw [partialAugmentation_def, classTraceLinearMap_apply]
  refine Finset.sum_congr (Finset.filter_congr fun g _ ↦ ?_) fun _ _ ↦ rfl
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]

/-- Conjugacy invariance of `partialAugmentation`: conjugate elements `y` and `z` define equal
partial augmentations on `MonoidAlgebra R G`. -/
theorem partialAugmentation_eq_of_isConj {y z : G} (hyz : IsConj y z) (u : MonoidAlgebra R G) :
    partialAugmentation y u = partialAugmentation z u := by
  rw [partialAugmentation_def, partialAugmentation_def, ConjClasses.mk_eq_mk_iff_isConj.mpr hyz]

/-- The partial augmentation of `u` at `1 : G` equals the identity coefficient `u.coeff 1`. -/
@[simp]
theorem partialAugmentation_one (u : MonoidAlgebra R G) :
    partialAugmentation (1 : G) u = u.coeff 1 := by
  rw [partialAugmentation_def, classTraceLinearMap_mk_one]

/-- Evaluating `partialAugmentation y` on `single g r` returns `r` if `IsConj y g` and `0`
otherwise. -/
@[simp, grind =]
theorem partialAugmentation_single (y g : G) [Decidable (IsConj y g)] (r : R) :
    partialAugmentation y (single g r) = if IsConj y g then r else 0 := by
  classical
  rw [partialAugmentation_def, classTraceLinearMap_single, Finsupp.single_apply]
  exact if_congr ConjClasses.mk_eq_mk_iff_isConj rfl rfl

/-- Evaluating `partialAugmentation y` on a group basis element `of R G g` returns `1` if
`IsConj y g` and `0` otherwise. -/
theorem partialAugmentation_of (y g : G) [Decidable (IsConj y g)] :
    partialAugmentation y (of R G g) = if IsConj y g then 1 else 0 := by
  rw [of_apply, partialAugmentation_single]

@[simp, grind =]
theorem partialAugmentation_zero (y : G) :
    partialAugmentation y (0 : MonoidAlgebra R G) = 0 := by
  simp [partialAugmentation_def]

@[simp, grind =]
theorem partialAugmentation_add (y : G) (u v : MonoidAlgebra R G) :
    partialAugmentation y (u + v) = partialAugmentation y u + partialAugmentation y v := by
  simp [partialAugmentation_def]

@[simp, grind =]
theorem partialAugmentation_smul (y : G) (r : R) (u : MonoidAlgebra R G) :
    partialAugmentation y (r • u) = r • partialAugmentation y u := by
  simp [partialAugmentation_def]

/-- Evaluating `classTraceLinearMap` after `mapRingHom G f` applies `f` coordinatewise. -/
theorem classTraceLinearMap_mapRingHom_apply {S : Type*} [Semiring S] (f : R →+* S)
    (u : MonoidAlgebra R G) (C : ConjClasses G) :
    classTraceLinearMap S G (mapRingHom G f u) C = f (classTraceLinearMap R G u C) := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u₁ u₂ hu₁ hu₂ =>
    rw [map_add, map_add, add_apply, map_add, add_apply, map_add, hu₁, hu₂]
  | single g r =>
    classical
    simp [Finsupp.single_apply, apply_ite f]

/-- Functoriality of `partialAugmentation` under coefficient ring homomorphisms `f : R →+* S`. -/
theorem partialAugmentation_mapRingHom {S : Type*} [Semiring S] (f : R →+* S) (y : G)
    (u : MonoidAlgebra R G) :
    partialAugmentation y (mapRingHom G f u) = f (partialAugmentation y u) :=
  classTraceLinearMap_mapRingHom_apply f u (ConjClasses.mk y)

/-- When `G` has finitely many conjugacy classes, summing `classTraceLinearMap R G u` over all
conjugacy classes recovers `TauCeti.MonoidAlgebra.augmentation R G u`. -/
theorem sum_classTrace_conjClasses_eq_augmentation [Fintype (ConjClasses G)]
    (u : MonoidAlgebra R G) :
    ∑ C : ConjClasses G, classTraceLinearMap R G u C =
      MonoidAlgebra.augmentation R G u := by
  rw [← sum_classTraceLinearMap_eq_augmentation u, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]

end Basic

section RingAndComm

@[simp]
theorem partialAugmentation_neg {R G : Type*} [Ring R] [Group G] (y : G) (u : MonoidAlgebra R G) :
    partialAugmentation y (-u) = -partialAugmentation y u := by
  simp [partialAugmentation_def]

@[simp]
theorem partialAugmentation_sub {R G : Type*} [Ring R] [Group G] (y : G)
    (u v : MonoidAlgebra R G) :
    partialAugmentation y (u - v) = partialAugmentation y u - partialAugmentation y v := by
  simp [partialAugmentation_def]

/-- Over a commutative semiring `R₀`, `partialAugmentation y` is tracial:
`partialAugmentation y (u * v) = partialAugmentation y (v * u)`. -/
theorem partialAugmentation_mul_comm {R₀ G : Type*} [CommSemiring R₀] [Group G] (y : G)
    (u v : MonoidAlgebra R₀ G) :
    partialAugmentation y (u * v) = partialAugmentation y (v * u) := by
  rw [partialAugmentation_def, classTraceLinearMap_mul_comm, ← partialAugmentation_def]

/-- Conjugating `u : MonoidAlgebra R₀ G` by `single g 1` preserves all partial augmentations. -/
@[simp]
theorem partialAugmentation_conj {R₀ G : Type*} [CommSemiring R₀] [Group G] (y g : G)
    (u : MonoidAlgebra R₀ G) :
    partialAugmentation y (single g 1 * u * single g⁻¹ 1) = partialAugmentation y u := by
  rw [partialAugmentation_def, classTraceLinearMap_conj, ← partialAugmentation_def]

end RingAndComm

/-! ### 2. Luthar–Passi Character Formula and Parseval Identity -/

section CharacterFormula

variable {G : Type*} [Group G] [Finite G]

/-- Linear extension of the `i`-th complex irreducible character of a finite group `G` to
`MonoidAlgebra ℂ G`, defined via the trace of `(TauCeti.irreducibleRepresentation ℂ i)`. -/
noncomputable def irreducibleCharEval (i : Fin (Nat.card (ConjClasses G)))
    (x : MonoidAlgebra ℂ G) : ℂ :=
  LinearMap.trace ℂ (Fin (TauCeti.characterDegree ℂ i) → ℂ)
    ((TauCeti.irreducibleRepresentation ℂ i).asAlgebraHom x)

/-- Explicit trace definition of `MonoidAlgebra.irreducibleCharEval`. -/
theorem irreducibleCharEval_def (i : Fin (Nat.card (ConjClasses G))) (x : MonoidAlgebra ℂ G) :
    irreducibleCharEval i x =
      LinearMap.trace ℂ (Fin (TauCeti.characterDegree ℂ i) → ℂ)
        ((TauCeti.irreducibleRepresentation ℂ i).asAlgebraHom x) := by
  rfl

@[simp]
theorem irreducibleCharEval_single (i : Fin (Nat.card (ConjClasses G))) (g : G) (c : ℂ) :
    irreducibleCharEval i (single g c) = c * TauCeti.irreducibleCharacter ℂ i g := by
  rw [irreducibleCharEval_def, Representation.asAlgebraHom_single, map_smul, smul_eq_mul,
    ← TauCeti.character_irreducibleRepresentation]
  rfl

@[simp]
theorem irreducibleCharEval_zero (i : Fin (Nat.card (ConjClasses G))) :
    irreducibleCharEval i (0 : MonoidAlgebra ℂ G) = 0 := by
  simp [irreducibleCharEval_def]

@[simp]
theorem irreducibleCharEval_add (i : Fin (Nat.card (ConjClasses G))) (x y : MonoidAlgebra ℂ G) :
    irreducibleCharEval i (x + y) = irreducibleCharEval i x + irreducibleCharEval i y := by
  simp [irreducibleCharEval_def]

@[simp]
theorem irreducibleCharEval_smul (i : Fin (Nat.card (ConjClasses G))) (c : ℂ)
    (x : MonoidAlgebra ℂ G) :
    irreducibleCharEval i (c • x) = c * irreducibleCharEval i x := by
  simp [irreducibleCharEval_def]

@[simp]
theorem irreducibleCharEval_one (i : Fin (Nat.card (ConjClasses G))) :
    irreducibleCharEval i (1 : MonoidAlgebra ℂ G) = (TauCeti.characterDegree ℂ i : ℂ) := by
  rw [one_def, irreducibleCharEval_single, one_mul, TauCeti.irreducibleCharacter_one]

/-- Class-function expansion of `irreducibleCharEval i x` over conjugacy classes:
`χ_i(x) = ∑_C ε_C(x) χ_i(C)`. -/
theorem irreducibleCharEval_eq_sum_conjClasses [Fintype (ConjClasses G)]
    (i : Fin (Nat.card (ConjClasses G))) (x : MonoidAlgebra ℂ G) :
    irreducibleCharEval i x =
      ∑ C : ConjClasses G, classTraceLinearMap ℂ G x C * TauCeti.characterTable ℂ G i C := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [irreducibleCharEval_add, map_add, add_apply, add_mul,
      Finset.sum_add_distrib, hx₁, hx₂]
  | single g c =>
    classical
    simp [Finsupp.single_apply]

/-- **Luthar–Passi Character Expansion**: for any finite group `G`, `y : G`, and
`x : MonoidAlgebra ℂ G`, `|G| · ε_y(x) = |y^G| · ∑_i χ_i(x) · conj(χ_i(y))`. -/
theorem card_mul_partialAugmentation_eq_sum_characterTable (y : G) (x : MonoidAlgebra ℂ G) :
    (Nat.card G : ℂ) * partialAugmentation y x =
      (Nat.card (ConjClasses.mk y).carrier : ℂ) *
        ∑ i : Fin (Nat.card (ConjClasses G)),
          irreducibleCharEval i x *
            starRingEnd ℂ (TauCeti.characterTable ℂ G i (ConjClasses.mk y)) := by
  classical
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  have hsum :
      ∑ i : Fin (Nat.card (ConjClasses G)),
          irreducibleCharEval i x *
            starRingEnd ℂ (TauCeti.characterTable ℂ G i (ConjClasses.mk y)) =
        partialAugmentation y x *
          ((Nat.card G : ℂ) / (Nat.card (ConjClasses.mk y).carrier : ℂ)) := by
    simp_rw [irreducibleCharEval_eq_sum_conjClasses, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, TauCeti.sum_characterTable_mul_conj, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, partialAugmentation_def]
  rw [hsum]
  have hC_ne : (Nat.card (ConjClasses.mk y).carrier : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ConjClasses.card_carrier_pos _).ne'
  calc
    (Nat.card G : ℂ) * partialAugmentation y x =
        partialAugmentation y x * ((Nat.card (ConjClasses.mk y).carrier : ℂ) *
          ((Nat.card G : ℂ) / (Nat.card (ConjClasses.mk y).carrier : ℂ))) := by
      rw [mul_div_cancel₀ _ hC_ne, mul_comm]
    _ = _ := by ring

/-- **Parseval Identity for Partial Augmentations**: for any finite group `G` and
`x : MonoidAlgebra ℂ G`, `|G| · ∑_C ‖ε_C(x)‖² / |C| = ∑_i ‖χ_i(x)‖²`. -/
theorem card_mul_sum_norm_sq_classTrace_div_eq_sum_norm_sq_char [Fintype (ConjClasses G)]
    (x : MonoidAlgebra ℂ G) :
    (Nat.card G : ℝ) *
        ∑ C : ConjClasses G, ‖classTraceLinearMap ℂ G x C‖ ^ 2 / (Nat.card C.carrier : ℝ) =
      ∑ i : Fin (Nat.card (ConjClasses G)), ‖irreducibleCharEval i x‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := fun z ↦ by
    rw [Complex.mul_conj']
  simp_rw [hnorm_sq]
  conv_rhs =>
    arg 2; ext i; rw [irreducibleCharEval_eq_sum_conjClasses i x, map_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum, map_mul]
  rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext C; rw [Finset.sum_comm]
  have hinter : ∀ C C' : ConjClasses G,
      (∑ i : Fin (Nat.card (ConjClasses G)),
        (classTraceLinearMap ℂ G x C * TauCeti.characterTable ℂ G i C) *
          (starRingEnd ℂ (classTraceLinearMap ℂ G x C') *
            starRingEnd ℂ (TauCeti.characterTable ℂ G i C'))) =
        (classTraceLinearMap ℂ G x C * starRingEnd ℂ (classTraceLinearMap ℂ G x C')) *
          ∑ i : Fin (Nat.card (ConjClasses G)),
            TauCeti.characterTable ℂ G i C *
              starRingEnd ℂ (TauCeti.characterTable ℂ G i C') := fun C C' ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hinter, TauCeti.sum_characterTable_mul_conj, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end CharacterFormula

/-! ### 3. Hales–Luthar–Passi Torsion Partial-Augmentation Bounds -/

section TorsionBounds

variable {G : Type*} [Group G] [Finite G]

/-- For any finite-order element `u : MonoidAlgebra ℂ G` satisfying `u ^ d = 1` with `d ≠ 0`,
`‖irreducibleCharEval i u‖ ≤ TauCeti.characterDegree ℂ i`. -/
theorem norm_irreducibleCharEval_le_characterDegree {u : MonoidAlgebra ℂ G} {d : ℕ}
    (hd : d ≠ 0) (hu : u ^ d = 1) (i : Fin (Nat.card (ConjClasses G))) :
    ‖irreducibleCharEval i u‖ ≤ TauCeti.characterDegree ℂ i := by
  let f := (TauCeti.irreducibleRepresentation ℂ i).asAlgebraHom u
  have hf : f ^ d = 1 := by rw [← map_pow, hu, map_one]
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have htr1 := Module.End.trace_pow_eq_sum_eigenvalue_pow hdC hf 1
  rw [pow_one] at htr1
  have htr0 := Module.End.trace_pow_eq_sum_eigenvalue_pow hdC hf 0
  rw [pow_zero, LinearMap.trace_one, Module.finrank_fin_fun] at htr0
  have hdim_sum :
      ∑ μ ∈ (Module.End.finite_hasEigenvalue f).toFinset,
        (Module.finrank ℂ (f.eigenspace μ) : ℝ) = (TauCeti.characterDegree ℂ i : ℝ) := by
    have hnat : ∑ μ ∈ (Module.End.finite_hasEigenvalue f).toFinset,
        Module.finrank ℂ (f.eigenspace μ) = TauCeti.characterDegree ℂ i :=
      Nat.cast_injective (R := ℂ) (by simpa using htr0.symm)
    exact_mod_cast hnat
  rw [irreducibleCharEval_def]
  change ‖LinearMap.trace ℂ _ f‖ ≤ _
  rw [htr1, ← hdim_sum]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun μ hμ ↦ ?_))
  have hμ_pow : μ ^ d = 1 :=
    Module.End.pow_eq_one_of_hasEigenvalue hf
      ((Module.End.finite_hasEigenvalue f).mem_toFinset.mp hμ)
  rw [pow_one, norm_mul, Complex.norm_natCast, Complex.norm_eq_one_of_pow_eq_one hμ_pow hd,
    mul_one]

/-- **Hales–Luthar–Passi Torsion Parseval Inequality**: if `u : MonoidAlgebra ℂ G` satisfies
`u ^ d = 1` with `d ≠ 0`, then `∑_C ‖ε_C(u)‖² / |C| ≤ 1`. -/
theorem sum_norm_sq_classTrace_div_le_one_of_pow_eq_one [Fintype (ConjClasses G)]
    {u : MonoidAlgebra ℂ G} {d : ℕ} (hd : d ≠ 0) (hu : u ^ d = 1) :
    ∑ C : ConjClasses G, ‖classTraceLinearMap ℂ G u C‖ ^ 2 / (Nat.card C.carrier : ℝ) ≤ 1 := by
  have hGpos : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  refine le_of_mul_le_mul_left ?_ hGpos
  rw [card_mul_sum_norm_sq_classTrace_div_eq_sum_norm_sq_char u, mul_one]
  have hdeg : (Nat.card G : ℝ) =
      ∑ i : Fin (Nat.card (ConjClasses G)), (TauCeti.characterDegree ℂ i : ℝ) ^ 2 := by
    exact_mod_cast (TauCeti.sum_characterDegree_sq_eq_card (k := ℂ) (G := G)).symm
  rw [hdeg]
  exact Finset.sum_le_sum fun i _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_irreducibleCharEval_le_characterDegree hd hu i) 2

/-- **Hales–Luthar–Passi Torsion Class Bound**: if `u : MonoidAlgebra ℂ G` satisfies `u ^ d = 1`
with `d ≠ 0`, then `‖ε_y(u)‖² ≤ |y^G|` for every `y : G`. -/
theorem norm_sq_partialAugmentation_le_card_conjClass_of_pow_eq_one
    {u : MonoidAlgebra ℂ G} {d : ℕ} (hd : d ≠ 0) (hu : u ^ d = 1) (y : G) :
    ‖partialAugmentation y u‖ ^ 2 ≤ (Nat.card (ConjClasses.mk y).carrier : ℝ) := by
  classical
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  have hCpos : (0 : ℝ) < Nat.card (ConjClasses.mk y).carrier :=
    Nat.cast_pos.mpr (ConjClasses.card_carrier_pos _)
  rw [← div_le_one hCpos, partialAugmentation_def]
  refine (Finset.single_le_sum (fun C _ ↦ ?_) (Finset.mem_univ (ConjClasses.mk y))).trans
    (sum_norm_sq_classTrace_div_le_one_of_pow_eq_one hd hu)
  exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- **Integral Torsion Class Bound**: for any finite-order element `u : MonoidAlgebra ℤ G` and
`y : G`, `(partialAugmentation y u)² ≤ |y^G|`. -/
theorem sq_partialAugmentation_int_le_card_conjClass_of_isOfFinOrder
    {u : MonoidAlgebra ℤ G} (hu : IsOfFinOrder u) (y : G) :
    partialAugmentation y u ^ 2 ≤ (Nat.card (ConjClasses.mk y).carrier : ℤ) := by
  obtain ⟨d, hd_pos, hud⟩ := isOfFinOrder_iff_pow_eq_one.mp hu
  have huC : (mapRingHom G (Int.castRingHom ℂ) u) ^ d = 1 := by rw [← map_pow, hud, map_one]
  have hbound := norm_sq_partialAugmentation_le_card_conjClass_of_pow_eq_one hd_pos.ne' huC y
  rw [partialAugmentation_mapRingHom, eq_intCast, Complex.norm_intCast, sq_abs] at hbound
  exact_mod_cast hbound

/-- **Integral Torsion Group-Order Bound**: for any finite-order element `u : MonoidAlgebra ℤ G`
and `y : G`, `(partialAugmentation y u)² ≤ |G|`. -/
theorem sq_partialAugmentation_int_le_card_of_isOfFinOrder
    {u : MonoidAlgebra ℤ G} (hu : IsOfFinOrder u) (y : G) :
    partialAugmentation y u ^ 2 ≤ (Nat.card G : ℤ) :=
  (sq_partialAugmentation_int_le_card_conjClass_of_isOfFinOrder hu y).trans
    (Nat.cast_le.mpr (Nat.le_of_dvd Nat.card_pos (ConjClasses.card_carrier_dvd_card _)))

end TorsionBounds

/-! ### 4. Zalesskii, Weiss, and Hales–Luthar–Passi Idempotent Bounds -/

section IdempotentBounds

variable {G : Type*} [Group G] [Finite G]

/-- For an idempotent `e : MonoidAlgebra ℂ G`, `|G| · ε_1(e)` equals the complex dimension of the
left ideal `ℂ[G] e` (`LinearMap.range (LinearMap.mulLeft ℂ e)`). -/
theorem card_mul_partialAugmentation_one_eq_finrank_of_isIdempotentElem
    {e : MonoidAlgebra ℂ G} (he : IsIdempotentElem e) :
    (Nat.card G : ℂ) * partialAugmentation (1 : G) e =
      (Module.finrank ℂ (LinearMap.range (LinearMap.mulLeft ℂ e)) : ℂ) := by
  have hmul : LinearMap.mulLeft ℂ e * LinearMap.mulLeft ℂ e = (1 : ℂ) • LinearMap.mulLeft ℂ e := by
    ext x; simp [← mul_assoc, he.eq]
  have htr := TauCeti.LinearMap.trace_eq_mul_finrank_range hmul
  rwa [MonoidAlgebra.trace_mulLeft, one_mul, ← partialAugmentation_one] at htr

/-- **Zalesskii's Theorem on Group-Ring Idempotents**: for any finite group `G` and idempotent
`e : MonoidAlgebra ℂ G`, `partialAugmentation 1 e` is a rational number `q ∈ [0, 1]`, with
`q = 0 ↔ e = 0`, `q = 1 ↔ e = 1`, and `0 < q < 1` whenever `e ≠ 0` and `e ≠ 1`. -/
theorem exists_rat_partialAugmentation_one_of_isIdempotentElem
    {e : MonoidAlgebra ℂ G} (he : IsIdempotentElem e) :
    ∃ q : ℚ, (q : ℂ) = partialAugmentation (1 : G) e ∧ 0 ≤ q ∧ q ≤ 1 ∧
      (q = 0 ↔ e = 0) ∧ (q = 1 ↔ e = 1) ∧ (e ≠ 0 → e ≠ 1 → 0 < q ∧ q < 1) := by
  let _ : Fintype G := Fintype.ofFinite G
  have hfinrank_ambient : Module.finrank ℂ (MonoidAlgebra ℂ G) = Nat.card G := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G ℂ), Nat.card_eq_fintype_card]
  have hr_le : Module.finrank ℂ (LinearMap.range (LinearMap.mulLeft ℂ e)) ≤ Nat.card G :=
    hfinrank_ambient ▸ Submodule.finrank_le _
  have hGpos_rat : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  have hGne_rat : (Nat.card G : ℚ) ≠ 0 := hGpos_rat.ne'
  have hGne_complex : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hq0_iff :
      ((Module.finrank ℂ (LinearMap.range (LinearMap.mulLeft ℂ e)) : ℚ) / (Nat.card G : ℚ) = 0) ↔
        e = 0 := by
    rw [div_eq_zero_iff, or_iff_left hGne_rat, Nat.cast_eq_zero, Submodule.finrank_eq_zero]
    refine ⟨fun hbot ↦ ?_, fun he0 ↦ by simp [he0]⟩
    have hmem : e ∈ LinearMap.range (LinearMap.mulLeft ℂ e) := ⟨1, by simp⟩
    rwa [hbot, Submodule.mem_bot] at hmem
  have hq1_iff :
      ((Module.finrank ℂ (LinearMap.range (LinearMap.mulLeft ℂ e)) : ℚ) / (Nat.card G : ℚ) = 1) ↔
        e = 1 := by
    rw [div_eq_one_iff_eq hGne_rat, Nat.cast_inj]
    refine ⟨fun hr_eq ↦ ?_, fun he1 ↦ ?_⟩
    · have htop : LinearMap.range (LinearMap.mulLeft ℂ e) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (hr_eq.trans hfinrank_ambient.symm)
      obtain ⟨x, hx⟩ : (1 : MonoidAlgebra ℂ G) ∈ LinearMap.range (LinearMap.mulLeft ℂ e) :=
        htop ▸ Submodule.mem_top
      change e * x = 1 at hx
      rw [← mul_one e, ← hx, ← mul_assoc, he.eq, hx]
    · subst he1
      have hid : LinearMap.mulLeft ℂ (1 : MonoidAlgebra ℂ G) = LinearMap.id := by ext x; simp
      rw [hid, LinearMap.range_id, finrank_top, hfinrank_ambient]
  have hq_nonneg :
      0 ≤ (Module.finrank ℂ (LinearMap.range (LinearMap.mulLeft ℂ e)) : ℚ) / (Nat.card G : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hq_le_one :
      (Module.finrank ℂ (LinearMap.range (LinearMap.mulLeft ℂ e)) : ℚ) / (Nat.card G : ℚ) ≤ 1 :=
    (div_le_one hGpos_rat).mpr (Nat.cast_le.mpr hr_le)
  refine ⟨_, ?_, hq_nonneg, hq_le_one, hq0_iff, hq1_iff, fun he0 he1 ↦
    ⟨lt_of_le_of_ne hq_nonneg (Ne.symm (mt hq0_iff.mp he0)),
      lt_of_le_of_ne hq_le_one (mt hq1_iff.mp he1)⟩⟩
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_eq_iff hGne_complex, mul_comm]
  exact (card_mul_partialAugmentation_one_eq_finrank_of_isIdempotentElem he).symm

/-- For any idempotent `e : MonoidAlgebra ℂ G`, `(partialAugmentation 1 e).re ≤ 1`. -/
theorem partialAugmentation_one_re_le_one_of_isIdempotentElem
    {e : MonoidAlgebra ℂ G} (he : IsIdempotentElem e) :
    (partialAugmentation (1 : G) e).re ≤ 1 := by
  obtain ⟨q, hq, _, hq1, -⟩ := exists_rat_partialAugmentation_one_of_isIdempotentElem he
  rw [← hq, Complex.ratCast_re]
  exact_mod_cast hq1

/-- **Hales–Luthar–Passi Idempotent Parseval Bound**: for any finite group `G` and idempotent
`e : MonoidAlgebra ℂ G`, `∑_C ‖ε_C(e)‖² / |C| ≤ Re(ε_1(e))`. -/
theorem sum_norm_sq_classTrace_div_le_of_isIdempotentElem [Fintype (ConjClasses G)]
    {e : MonoidAlgebra ℂ G} (he : IsIdempotentElem e) :
    ∑ C : ConjClasses G, ‖classTraceLinearMap ℂ G e C‖ ^ 2 / (Nat.card C.carrier : ℝ) ≤
      (partialAugmentation (1 : G) e).re := by
  let f := fun i : Fin (Nat.card (ConjClasses G)) ↦
    (TauCeti.irreducibleRepresentation ℂ i).asAlgebraHom e
  let r := fun i : Fin (Nat.card (ConjClasses G)) ↦ Module.finrank ℂ (LinearMap.range (f i))
  have hchar_eq : ∀ i, irreducibleCharEval i e = (r i : ℂ) := fun i ↦ by
    have hff : f i * f i = (1 : ℂ) • f i := by
      rw [one_smul]
      exact ((TauCeti.irreducibleRepresentation ℂ i).asAlgebraHom.map_mul e e).symm.trans
        (congrArg _ he.eq)
    simpa [irreducibleCharEval_def, f, r] using TauCeti.LinearMap.trace_eq_mul_finrank_range hff
  have hr_le : ∀ i, r i ≤ TauCeti.characterDegree ℂ i := fun i ↦ by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range (f i))
  have hlp := congrArg Complex.re (card_mul_partialAugmentation_eq_sum_characterTable (1 : G) e)
  simp only [ConjClasses.card_carrier_mk_one, Nat.cast_one, one_mul, TauCeti.characterTable_one,
    map_natCast, hchar_eq] at hlp
  have hlp_re : (Nat.card G : ℝ) * (partialAugmentation (1 : G) e).re =
      ∑ i : Fin (Nat.card (ConjClasses G)), (r i : ℝ) * (TauCeti.characterDegree ℂ i : ℝ) := by
    simpa [Complex.re_sum] using hlp
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr (Nat.card_pos (α := G)))
  rw [card_mul_sum_norm_sq_classTrace_div_eq_sum_norm_sq_char e, hlp_re]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hchar_eq i, Complex.norm_natCast, sq]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hr_le i)) (Nat.cast_nonneg _)

/-- **Weiss's Idempotent Partial-Augmentation Bound**: for any finite group `G`, idempotent
`e : MonoidAlgebra ℂ G`, and `y : G`, `‖ε_y(e)‖² ≤ |y^G| · Re(ε_1(e))`. -/
theorem norm_sq_partialAugmentation_le_of_isIdempotentElem
    {e : MonoidAlgebra ℂ G} (he : IsIdempotentElem e) (y : G) :
    ‖partialAugmentation y e‖ ^ 2 ≤
      (Nat.card (ConjClasses.mk y).carrier : ℝ) * (partialAugmentation (1 : G) e).re := by
  classical
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  have hCpos : (0 : ℝ) < Nat.card (ConjClasses.mk y).carrier :=
    Nat.cast_pos.mpr (ConjClasses.card_carrier_pos _)
  rw [mul_comm, ← div_le_iff₀ hCpos, partialAugmentation_def]
  refine (Finset.single_le_sum (fun C _ ↦ ?_) (Finset.mem_univ (ConjClasses.mk y))).trans
    (sum_norm_sq_classTrace_div_le_of_isIdempotentElem he)
  exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

private theorem sum_card_carrier_conjClasses_eq_card [Fintype (ConjClasses G)] :
    ∑ C : ConjClasses G, Nat.card C.carrier = Nat.card G := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hpart := Finset.card_eq_sum_card_fiberwise (f := (ConjClasses.mk : G → ConjClasses G))
    (s := (Finset.univ : Finset G)) (t := (Finset.univ : Finset (ConjClasses G)))
    (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hpart
  rw [hpart]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  exact ConjClasses.card_carrier_mk_eq_card_filter g

/-- **Cauchy–Schwarz Conjugacy-Class Subset-Sum Bound**: for any finite group `G`, idempotent
`e : MonoidAlgebra ℚ G`, and `S : Finset (ConjClasses G)`, `(∑_{C ∈ S} ε_C(e))² ≤ |G|`. -/
theorem sq_sum_classTrace_rat_le_card_of_isIdempotentElem
    {e : MonoidAlgebra ℚ G} (he : IsIdempotentElem e) (S : Finset (ConjClasses G)) :
    (∑ C ∈ S, classTraceLinearMap ℚ G e C) ^ 2 ≤ (Nat.card G : ℚ) := by
  classical
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  let eC : MonoidAlgebra ℂ G := mapRingHom G (algebraMap ℚ ℂ) e
  have heC : IsIdempotentElem eC := he.map (mapRingHom G (algebraMap ℚ ℂ))
  have hw_pos : ∀ C : ConjClasses G, (0 : ℝ) < Nat.card C.carrier :=
    fun C ↦ Nat.cast_pos.mpr (ConjClasses.card_carrier_pos C)
  have hcs : (∑ C ∈ S, (classTraceLinearMap ℚ G e C : ℝ)) ^ 2 ≤
      (∑ C ∈ S, (classTraceLinearMap ℚ G e C : ℝ) ^ 2 / (Nat.card C.carrier : ℝ)) *
        (∑ C ∈ S, (Nat.card C.carrier : ℝ)) := by
    calc
      (∑ C ∈ S, (classTraceLinearMap ℚ G e C : ℝ)) ^ 2 =
          (∑ C ∈ S, ((classTraceLinearMap ℚ G e C : ℝ) / Real.sqrt (Nat.card C.carrier)) *
            Real.sqrt (Nat.card C.carrier)) ^ 2 := by
        congr 1
        exact Finset.sum_congr rfl fun C _ ↦
          (div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (hw_pos C))).symm
      _ ≤ (∑ C ∈ S, ((classTraceLinearMap ℚ G e C : ℝ) / Real.sqrt (Nat.card C.carrier)) ^ 2) *
            (∑ C ∈ S, Real.sqrt (Nat.card C.carrier) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq S _ _
      _ = _ := by
        congr 1
        · refine Finset.sum_congr rfl fun C _ ↦ ?_
          rw [div_pow, Real.sq_sqrt (hw_pos C).le]
        · exact Finset.sum_congr rfl fun C _ ↦ Real.sq_sqrt (hw_pos C).le
  have hfirst : ∑ C ∈ S, (classTraceLinearMap ℚ G e C : ℝ) ^ 2 / (Nat.card C.carrier : ℝ) ≤ 1 := by
    have huniv : ∑ C ∈ S, (classTraceLinearMap ℚ G e C : ℝ) ^ 2 / (Nat.card C.carrier : ℝ) ≤
        ∑ C : ConjClasses G, (classTraceLinearMap ℚ G e C : ℝ) ^ 2 / (Nat.card C.carrier : ℝ) :=
      Finset.sum_le_univ_sum_of_nonneg fun C ↦ div_nonneg (sq_nonneg _) (hw_pos C).le
    have hnorm : ∀ C : ConjClasses G,
        ‖classTraceLinearMap ℂ G eC C‖ ^ 2 = (classTraceLinearMap ℚ G e C : ℝ) ^ 2 := fun C ↦ by
      have hval : classTraceLinearMap ℂ G eC C = (classTraceLinearMap ℚ G e C : ℂ) := by
        simp [eC, classTraceLinearMap_mapRingHom_apply]
      rw [hval, Complex.norm_ratCast, sq_abs]
    refine huniv.trans ?_
    simp_rw [← hnorm]
    exact (sum_norm_sq_classTrace_div_le_of_isIdempotentElem heC).trans
      (partialAugmentation_one_re_le_one_of_isIdempotentElem heC)
  have hsecond : ∑ C ∈ S, (Nat.card C.carrier : ℝ) ≤ (Nat.card G : ℝ) := by
    refine (Finset.sum_le_univ_sum_of_nonneg fun C ↦ (hw_pos C).le).trans ?_
    exact_mod_cast (sum_card_carrier_conjClasses_eq_card (G := G)).le
  have hreal : (∑ C ∈ S, (classTraceLinearMap ℚ G e C : ℝ)) ^ 2 ≤ (Nat.card G : ℝ) := by
    refine hcs.trans ?_
    have hmul := mul_le_mul hfirst hsecond (Finset.sum_nonneg fun C _ ↦ (hw_pos C).le) zero_le_one
    rwa [one_mul] at hmul
  exact_mod_cast hreal

/-- For any finite group `G`, idempotent `e : MonoidAlgebra ℚ G`, and `y : G`,
`(partialAugmentation y e)² ≤ |G|`. -/
theorem sq_partialAugmentation_rat_le_card_of_isIdempotentElem
    {e : MonoidAlgebra ℚ G} (he : IsIdempotentElem e) (y : G) :
    partialAugmentation y e ^ 2 ≤ (Nat.card G : ℚ) := by
  simpa [partialAugmentation_def] using
    sq_sum_classTrace_rat_le_card_of_isIdempotentElem he {ConjClasses.mk y}

end IdempotentBounds

/-! ### 5. Non-Abelian Symmetric-Group Witness -/

section Witness

/-- Explicit non-central idempotent `(1 / 2) • (1 + (0 1))` in the rational group algebra
`MonoidAlgebra ℚ (Equiv.Perm (Fin 3))` of `S₃`. -/
noncomputable def permFinThreeSwapIdempotent : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) :=
  (2⁻¹ : ℚ) • (1 + single (Equiv.swap (0 : Fin 3) 1) 1)

/-- Explicit definition of `MonoidAlgebra.permFinThreeSwapIdempotent`. -/
theorem permFinThreeSwapIdempotent_def :
    permFinThreeSwapIdempotent =
      (2⁻¹ : ℚ) • (1 + single (Equiv.swap (0 : Fin 3) 1) (1 : ℚ)) := by
  rfl

/-- Non-abelian `S₃` witness: `permFinThreeSwapIdempotent` is an idempotent in
`MonoidAlgebra ℚ (Equiv.Perm (Fin 3))` with partial augmentations `1 / 2` at `1` and `(0 1)`. -/
theorem isIdempotentElem_permFinThreeSwapIdempotent :
    IsIdempotentElem permFinThreeSwapIdempotent ∧
      partialAugmentation (1 : Equiv.Perm (Fin 3)) permFinThreeSwapIdempotent = 1 / 2 ∧
      partialAugmentation (Equiv.swap (0 : Fin 3) 1) permFinThreeSwapIdempotent = 1 / 2 := by
  have hτ_sq : Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 1 = 1 :=
    Equiv.swap_mul_self 0 1
  have hτ_ne : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by
    intro h
    have h0 := Equiv.Perm.ext_iff.mp h 0
    simp at h0
  refine ⟨?_, ?_, ?_⟩
  · rw [IsIdempotentElem, permFinThreeSwapIdempotent_def, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, smul_smul]
    have hadd_sq :
        (1 + single (Equiv.swap (0 : Fin 3) 1) (1 : ℚ)) *
          (1 + single (Equiv.swap (0 : Fin 3) 1) (1 : ℚ)) =
          (2 : ℚ) • (1 + single (Equiv.swap (0 : Fin 3) 1) (1 : ℚ)) := by
      rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, single_mul_single, hτ_sq, mul_one,
        ← one_def, two_smul]
      abel
    rw [hadd_sq, smul_smul]
    norm_num
  · rw [permFinThreeSwapIdempotent_def, partialAugmentation_smul, partialAugmentation_add,
      one_def, partialAugmentation_single, partialAugmentation_single]
    have hrefl : IsConj (1 : Equiv.Perm (Fin 3)) 1 := IsConj.refl 1
    have hnot : ¬ IsConj (1 : Equiv.Perm (Fin 3)) (Equiv.swap (0 : Fin 3) 1) := by
      rw [isConj_one_right]; exact hτ_ne
    rw [ite_eq_left_iff.mpr fun h ↦ (h hrefl).elim, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
    norm_num
  · rw [permFinThreeSwapIdempotent_def, partialAugmentation_smul, partialAugmentation_add,
      one_def, partialAugmentation_single, partialAugmentation_single]
    have hnot : ¬ IsConj (Equiv.swap (0 : Fin 3) 1) 1 := by
      rw [isConj_one_left]; exact hτ_ne
    have hrefl : IsConj (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (0 : Fin 3) 1) := IsConj.refl _
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, ite_eq_left_iff.mpr fun h ↦ (h hrefl).elim]
    norm_num

end Witness

end MonoidAlgebra
