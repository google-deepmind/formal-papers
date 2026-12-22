/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Set.Card
public import TauCeti.Analysis.MvPolynomial.Jacobian
public import TauCeti.Topology.Algebra.MvPolynomial.ZeroLocus

import PaperLib.Geometry.RealAlgebraic.CompleteIntersectionComponents
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.Analysis.Calculus.Sard.OutermostStratum
import TauCeti.Geometry.Manifold.RegularValue.Polynomial
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components
import TauCeti.Topology.ConnectedComponents

/-!
# Strict Sign Patterns of Real Polynomial Families and Warren's Theorem

This module defines strict sign patterns of finite families of real multivariate polynomials and
proves Warren's sign-pattern bound under standard Lean axioms, via Sard perturbation to general
position, an elementary hypersurface-cutting connected-component bound, Morse theory on smooth
affine complete intersections, and the exact affine Bézout bound.

## Main declarations

- `PaperLib.MvPolynomial.strictSignVector`: the strict `{-1, 1}`-valued sign vector at a point `x`,
  with `strictSignVector_apply`, `strictSignVector_eq_one_iff`, `strictSignVector_eq_neg_one_iff`,
  and `strictSignVector_mem_pair`.
- `PaperLib.MvPolynomial.strictSignPatterns`: the set of strict sign vectors in `Fin m → ℤ`
  realized by points `x : Fin n → ℝ` where every polynomial of the family is nonzero, with
  `mem_strictSignPatterns_iff`, `strictSignPatterns_finite`, and the Boolean counterpart
  `strictBoolSignPatterns` with equivalence `strictSignPatternsEquivBool`.
- `PaperLib.MvPolynomial.IsInGeneralPosition`: Jacobian-surjectivity general-position predicate on
  polynomial families, with `exists_shift_isInGeneralPosition` (Sard perturbation) and
  `card_components_sdiff_finset_le` (inductive hypersurface-cutting bound).
- `PaperLib.MvPolynomial.card_strictSignPatterns_le_sum_choose`: the exact binomial-sum bound
  `Nat.card (strictSignPatterns P) ≤ ∑ j ∈ Finset.range (n + 1), m.choose j * d ^ (n + j)` for
  `1 ≤ d` and `∀ i, (P i).totalDegree ≤ d`.
- `PaperLib.MvPolynomial.card_strictSignPatterns_le_warren`,
  `PaperLib.MvPolynomial.finset_card_strictSignPatterns_le_warren`, and
  `PaperLib.MvPolynomial.card_strictBoolSignPatterns_le_warren`: Warren's exponential bound
  `(Nat.card (strictSignPatterns P) : ℝ) ≤ (Real.exp 1 * d ^ 2 * m / n) ^ n` for `1 ≤ d`,
  `1 ≤ n`, `n ≤ m`.

## References

- H. E. Warren (1968), *Lower Bounds for Approximation by Nonlinear Manifolds*, Transactions of
  the American Mathematical Society 133, 167–178, `doi:10.1090/s0002-9947-1968-0226281-1`.
- S. Basu, R. Pollack, and M.-F. Roy (2006), *Algorithms in Real Algebraic Geometry*, Springer,
  `doi:10.1007/3-540-33099-2`.
- J. Milnor (1964), *On the Betti Numbers of Real Varieties*, Proceedings of the American
  Mathematical Society 15, 275–280, `doi:10.1090/s0002-9939-1964-0161339-9`.
- J. Matoušek (2002), *Lectures on Discrete Geometry*, Springer,
  `doi:10.1007/978-1-4613-0039-7`.
-/

public section

open Set Filter Topology MeasureTheory MvPolynomial
open scoped ContDiff Manifold

namespace PaperLib.MvPolynomial

/-! ### 1. Strict Sign Vectors and Strict Sign Patterns -/

section SignPatternsDef

variable {m n : ℕ}

/-- The strict `{-1, 1}`-valued sign vector of a polynomial family
`P : Fin m → MvPolynomial (Fin n) ℝ` at `x : Fin n → ℝ`, assigning `1` when `0 < eval x (P i)` and
`-1` otherwise. On points where no `P i` vanishes, this records the exact sign of every `P i` at
`x`. -/
@[expose] noncomputable def strictSignVector (P : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : Fin m → ℤ :=
  fun i ↦ if 0 < eval x (P i) then 1 else -1

/-- Coordinate evaluation of `strictSignVector`. -/
@[simp]
theorem strictSignVector_apply (P : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin m) :
    strictSignVector P x i = if 0 < eval x (P i) then 1 else -1 :=
  rfl

/-- Characterization of coordinates where `strictSignVector` equals `1`. -/
theorem strictSignVector_eq_one_iff (P : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ)
    (i : Fin m) : strictSignVector P x i = 1 ↔ 0 < eval x (P i) := by
  simp [strictSignVector]

/-- Characterization of coordinates where `strictSignVector` equals `-1`. -/
theorem strictSignVector_eq_neg_one_iff (P : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ)
    (i : Fin m) : strictSignVector P x i = -1 ↔ eval x (P i) ≤ 0 := by
  simp [strictSignVector, not_lt]

/-- Every coordinate of `strictSignVector` lies in `{1, -1}`. -/
theorem strictSignVector_mem_pair (P : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ)
    (i : Fin m) : strictSignVector P x i = 1 ∨ strictSignVector P x i = -1 := by
  by_cases h : 0 < eval x (P i) <;> simp [strictSignVector, h]

/-- The set of strict `{-1, 1}`-valued sign patterns realized by a real polynomial family
`P : Fin m → MvPolynomial (Fin n) ℝ` over all points `x : Fin n → ℝ` where no `P i` vanishes. -/
@[expose] def strictSignPatterns (P : Fin m → MvPolynomial (Fin n) ℝ) : Set (Fin m → ℤ) :=
  {σ | ∃ x : Fin n → ℝ, (∀ i, eval x (P i) ≠ 0) ∧ strictSignVector P x = σ}

/-- Membership characterization for `strictSignPatterns`. -/
theorem mem_strictSignPatterns_iff (P : Fin m → MvPolynomial (Fin n) ℝ) (σ : Fin m → ℤ) :
    σ ∈ strictSignPatterns P ↔
      ∃ x : Fin n → ℝ, (∀ i, eval x (P i) ≠ 0) ∧ strictSignVector P x = σ :=
  Iff.rfl

/-- Every realized strict sign pattern takes values in `{1, -1}` coordinatewise. -/
theorem strictSignPatterns_subset_pi_pair (P : Fin m → MvPolynomial (Fin n) ℝ) :
    strictSignPatterns P ⊆ Set.univ.pi fun _ ↦ ({1, -1} : Set ℤ) := by
  rintro σ ⟨x, -, rfl⟩ i -
  exact strictSignVector_mem_pair P x i

/-- The set of strict sign patterns of a finite real polynomial family is finite (of cardinality
at most `2 ^ m`). -/
theorem strictSignPatterns_finite (P : Fin m → MvPolynomial (Fin n) ℝ) :
    (strictSignPatterns P).Finite := by
  refine (Set.Finite.pi fun _ ↦ ?_).subset (strictSignPatterns_subset_pi_pair P)
  exact (Set.finite_singleton (-1 : ℤ)).insert 1

/-- The Boolean-valued strict sign patterns of a polynomial family `P`, sending `i` to
`decide (0 < eval x (P i))` over all points `x` where no `P i` vanishes. -/
@[expose] def strictBoolSignPatterns (P : Fin m → MvPolynomial (Fin n) ℝ) : Set (Fin m → Bool) :=
  {σ | ∃ x : Fin n → ℝ, (∀ i, eval x (P i) ≠ 0) ∧ (fun i ↦ decide (0 < eval x (P i))) = σ}

/-- Membership characterization for `strictBoolSignPatterns`. -/
theorem mem_strictBoolSignPatterns_iff (P : Fin m → MvPolynomial (Fin n) ℝ) (σ : Fin m → Bool) :
    σ ∈ strictBoolSignPatterns P ↔
      ∃ x : Fin n → ℝ, (∀ i, eval x (P i) ≠ 0) ∧ (fun i ↦ decide (0 < eval x (P i))) = σ :=
  Iff.rfl

/-- Canonical equivalence between `{-1, 1}`-valued and `Bool`-valued strict sign patterns of a
real polynomial family. -/
@[expose] noncomputable def strictSignPatternsEquivBool (P : Fin m → MvPolynomial (Fin n) ℝ) :
    strictSignPatterns P ≃ strictBoolSignPatterns P where
  toFun σ := ⟨fun i ↦ decide (0 < σ.val i), by
    obtain ⟨x, hx, hσ⟩ := σ.property
    refine ⟨x, hx, funext fun i ↦ ?_⟩
    rw [← hσ, strictSignVector_apply]
    by_cases h : 0 < eval x (P i) <;> simp [h]⟩
  invFun τ := ⟨fun i ↦ if τ.val i then 1 else -1, by
    obtain ⟨x, hx, hτ⟩ := τ.property
    refine ⟨x, hx, funext fun i ↦ ?_⟩
    rw [← hτ, strictSignVector_apply]
    by_cases h : 0 < eval x (P i) <;> simp [h]⟩
  left_inv σ := Subtype.ext <| funext fun i ↦ by
    obtain ⟨x, -, hσ⟩ := σ.property
    have hi : σ.val i = if 0 < eval x (P i) then 1 else -1 := by
      rw [← hσ, strictSignVector_apply]
    by_cases h : 0 < eval x (P i)
    · simp [hi, h]
    · simp [hi, h]
  right_inv τ := Subtype.ext <| funext fun i ↦ by
    cases h : τ.val i
    · simp [h]
    · simp [h]

/-- Forward action of `strictSignPatternsEquivBool`. -/
@[simp]
theorem strictSignPatternsEquivBool_apply (P : Fin m → MvPolynomial (Fin n) ℝ)
    (σ : strictSignPatterns P) (i : Fin m) :
    (strictSignPatternsEquivBool P σ).val i = decide (0 < σ.val i) :=
  rfl

/-- Inverse action of `strictSignPatternsEquivBool`. -/
@[simp]
theorem strictSignPatternsEquivBool_symm_apply (P : Fin m → MvPolynomial (Fin n) ℝ)
    (τ : strictBoolSignPatterns P) (i : Fin m) :
    ((strictSignPatternsEquivBool P).symm τ).val i = if τ.val i then 1 else -1 :=
  rfl

/-- Cardinality equality between Boolean-valued and `{-1, 1}`-valued strict sign patterns. -/
theorem natCard_strictBoolSignPatterns (P : Fin m → MvPolynomial (Fin n) ℝ) :
    Nat.card (strictBoolSignPatterns P) = Nat.card (strictSignPatterns P) :=
  (Nat.card_congr (strictSignPatternsEquivBool P)).symm

end SignPatternsDef

/-! ### 2. Perturbation to General Position via Sard's Theorem -/

section SardPerturbation

/-- Regularity predicate for a real polynomial family `Q : Fin k → MvPolynomial (Fin n) ℝ`:
for every subset `S : Finset (Fin k)`, the Jacobian matrix of the subfamily `(Q i)_{i ∈ S}` is
surjective at every common zero of that subfamily. -/
@[expose] def IsInGeneralPosition {n k : ℕ} (Q : Fin k → MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ S : Finset (Fin k),
    let qS : S → MvPolynomial (Fin n) ℝ := fun i ↦ Q i.val
    ∀ x ∈ TauCeti.affineZeroLocus qS, Function.Surjective (TauCeti.jacobiMatrixAt qS x).mulVec

/-- Unfolding characterization of `IsInGeneralPosition`. -/
@[grind =]
theorem isInGeneralPosition_iff {n k : ℕ} (Q : Fin k → MvPolynomial (Fin n) ℝ) :
    IsInGeneralPosition Q ↔
      ∀ S : Finset (Fin k),
        let qS : S → MvPolynomial (Fin n) ℝ := fun i ↦ Q i.val
        ∀ x ∈ TauCeti.affineZeroLocus qS,
          Function.Surjective (TauCeti.jacobiMatrixAt qS x).mulVec :=
  Iff.rfl

/-- Applying `IsInGeneralPosition` to a subfamily `S` and common zero `x` yields surjectivity of
the Jacobian matrix at `x`. -/
theorem IsInGeneralPosition.surjective {n k : ℕ} {Q : Fin k → MvPolynomial (Fin n) ℝ}
    (hQ : IsInGeneralPosition Q) (S : Finset (Fin k)) {x : Fin n → ℝ}
    (hx : x ∈ TauCeti.affineZeroLocus (fun i : S ↦ Q i.val)) :
    Function.Surjective (TauCeti.jacobiMatrixAt (fun i : S ↦ Q i.val) x).mulVec :=
  hQ S x hx

-- Non-vacuity check: `X 0 ^ 2 - 1` on `ℝ¹` has simple roots `±1`, hence is in general position.
example : IsInGeneralPosition (fun _ : Fin 1 ↦ (X 0 ^ 2 - C 1 : MvPolynomial (Fin 1) ℝ)) := by
  intro S qS x hx y
  by_cases h0 : (0 : Fin 1) ∈ S
  · have hx_eq : x 0 ^ 2 - 1 = 0 := by
      simpa [qS] using TauCeti.mem_affineZeroLocus.mp hx ⟨0, h0⟩
    have hx_ne : 2 * x 0 ≠ 0 := by
      intro h2x
      have hx0 : x 0 = 0 := by linarith
      rw [hx0] at hx_eq
      norm_num at hx_eq
    refine ⟨fun _ ↦ y ⟨0, h0⟩ / (2 * x 0), funext fun ⟨i, hi⟩ ↦ ?_⟩
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    have hd : eval x (pderiv 0 (X 0 ^ 2 - C 1 : MvPolynomial (Fin 1) ℝ)) = 2 * x 0 := by
      simp [sq, Derivation.leibniz]; ring
    simpa [qS, Matrix.mulVec, dotProduct, Fin.sum_univ_one, TauCeti.jacobiMatrixAt_apply, hd] using
      mul_div_cancel₀ (y ⟨0, h0⟩) hx_ne
  · exact ⟨0, funext fun ⟨i, hi⟩ ↦ False.elim (h0 (Fin.eq_zero i ▸ hi))⟩

-- Sharpness check: the double root `X 0 ^ 2` on `ℝ¹` fails general position at `0`.
example : ¬ IsInGeneralPosition (fun _ : Fin 1 ↦ (X 0 ^ 2 : MvPolynomial (Fin 1) ℝ)) := by
  intro hgp
  have h0 : (0 : Fin 1 → ℝ) ∈ TauCeti.affineZeroLocus
      (fun _ : (Finset.univ : Finset (Fin 1)) ↦ (X 0 ^ 2 : MvPolynomial (Fin 1) ℝ)) :=
    TauCeti.mem_affineZeroLocus.mpr fun _ ↦ by simp
  obtain ⟨v, hv⟩ := hgp.surjective Finset.univ h0 (fun _ ↦ 1)
  have h := congrFun hv ⟨0, Finset.mem_univ 0⟩
  simp [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, sq] at h

/-- The evaluation map of a polynomial family is `C^∞` on `Fin n → ℝ`. -/
private lemma contDiff_eval_family {n : ℕ} {ι : Type*} [Fintype ι]
    (P : ι → MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun x : Fin n → ℝ ↦ fun i ↦ eval x (P i)) :=
  (TauCeti.analyticOnNhd_eval_family P).contDiff.of_le le_top

/-- Subtracting constants from a polynomial family does not change its Jacobian matrix. -/
private lemma jacobiMatrixAt_sub_C {n : ℕ} {ι : Type*} (P : ι → MvPolynomial (Fin n) ℝ)
    (δ : ι → ℝ) (x : Fin n → ℝ) :
    TauCeti.jacobiMatrixAt (fun i ↦ P i - C (δ i)) x = TauCeti.jacobiMatrixAt P x := by
  ext i j
  simp [TauCeti.jacobiMatrixAt_apply, map_sub]

/-- For a fixed subset `S : Finset (Fin m)`, almost every shift `δ : Fin m → ℝ` (with respect to
Lebesgue measure) is a regular value of the subfamily `(P i)_{i ∈ S}`. -/
private lemma ae_regularValue_subfamily {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℝ)
    (S : Finset (Fin m)) :
    ∀ᵐ δ : Fin m → ℝ ∂volume,
      ∀ x : Fin n → ℝ, (∀ i : S, eval x (P i.val) = δ i.val) →
        Function.Surjective (TauCeti.jacobiMatrixAt (fun i : S ↦ P i.val) x).mulVec := by
  let p : Fin m → Prop := fun i ↦ i ∈ S
  let fS : (Fin n → ℝ) → (Subtype p → ℝ) := fun x i ↦ eval x (P i.val)
  have hfS : ContDiff ℝ (⊤ : ℕ∞ω) fS := contDiff_eval_family (fun i : Subtype p ↦ P i.val)
  have hmp := MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : Fin m ↦ ℝ) p
  have hqmp := MeasureTheory.Measure.quasiMeasurePreserving_fst.comp hmp.quasiMeasurePreserving
  have hft_eq : (Finset.Subtype.fintype S : Fintype (Subtype p)) = Subtype.fintype p :=
    Subsingleton.elim _ _
  have haeS : ∀ᵐ y : Subtype p → ℝ ∂(@MeasureSpace.volume (Subtype p → ℝ)
      (@MeasureSpace.pi (Subtype p) (Subtype.fintype p) _ _)),
      ∀ x, fS x = y → Function.Surjective (fderiv ℝ fS x) := by
    rw [← hft_eq]
    exact hfS.ae_forall_surjective_fderiv volume (by simp)
  filter_upwards [hqmp.ae haeS] with δ hδ x hx
  have hsurj : Function.Surjective (fderiv ℝ fS x) := hδ x (funext fun i ↦ hx i)
  exact (TauCeti.surjective_fderiv_eval_family_iff (fun i : S ↦ P i.val) x).mp hsurj

/-- Given any finite family `P : Fin m → MvPolynomial (Fin n) ℝ` and any `η > 0`, there exists a
constant shift `δ : Fin m → ℝ` with `|δ i| < η` for all `i` such that the shifted family
`i ↦ P i - C (δ i)` is in general position. -/
theorem exists_shift_isInGeneralPosition {n m : ℕ}
    (P : Fin m → MvPolynomial (Fin n) ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : Fin m → ℝ, (∀ i, |δ i| < η) ∧ IsInGeneralPosition (fun i ↦ P i - C (δ i)) := by
  have hae_all : ∀ᵐ δ : Fin m → ℝ ∂volume, ∀ S : Finset (Fin m),
      ∀ x : Fin n → ℝ, (∀ i : S, eval x (P i.val) = δ i.val) →
        Function.Surjective (TauCeti.jacobiMatrixAt (fun i : S ↦ P i.val) x).mulVec :=
    ae_all_iff.mpr fun S ↦ ae_regularValue_subfamily P S
  let box : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo (-η) η
  have hbox_pos : volume box ≠ 0 := by
    rw [volume_pi_pi]
    refine Finset.prod_ne_zero_iff.mpr fun _ _ ↦ ?_
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hnonempty : (box ∩ {δ | ∀ S : Finset (Fin m), ∀ x : Fin n → ℝ,
      (∀ i : S, eval x (P i.val) = δ i.val) →
        Function.Surjective (TauCeti.jacobiMatrixAt (fun i : S ↦ P i.val) x).mulVec}).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hsub : box ⊆ {δ | ∀ S : Finset (Fin m), ∀ x : Fin n → ℝ,
        (∀ i : S, eval x (P i.val) = δ i.val) →
          Function.Surjective (TauCeti.jacobiMatrixAt (fun i : S ↦ P i.val) x).mulVec}ᶜ :=
      Set.subset_compl_iff_disjoint_right.mpr (Set.disjoint_iff_inter_eq_empty.mpr h)
    exact hbox_pos (measure_mono_null hsub (ae_iff.mp hae_all))
  obtain ⟨δ, hδ_box, hδ_reg⟩ := hnonempty
  refine ⟨δ, fun i ↦ abs_lt.mpr (hδ_box i (Set.mem_univ i)), fun S x hx ↦ ?_⟩
  rw [jacobiMatrixAt_sub_C (fun i : S ↦ P i.val) (fun i : S ↦ δ i.val) x]
  refine hδ_reg S x fun i ↦ ?_
  have hi := (TauCeti.mem_affineZeroLocus.mp hx) i
  simp only [map_sub, eval_C, sub_eq_zero] at hi
  exact hi

/-- Strict sign patterns are bounded by the number of connected components of the complement of the
zero locus of a small general-position perturbation `Q i = P i - C (δ i)`. -/
private lemma card_strictSignPatterns_le_components_compl {n m : ℕ}
    (P : Fin m → MvPolynomial (Fin n) ℝ) :
    ∃ δ : Fin m → ℝ, IsInGeneralPosition (fun i ↦ P i - C (δ i)) ∧
      Nat.card (strictSignPatterns P) ≤
        Nat.card (ConnectedComponents
          (⋂ i : Fin m, {x : Fin n → ℝ | eval x (P i - C (δ i)) ≠ 0})) := by
  classical
  have hfin := strictSignPatterns_finite P
  let sigFin := hfin.toFinset
  -- Choose one point `x_σ` for each realized sign pattern `σ ∈ sigFin`.
  have hpick : ∀ σ : sigFin,
      ∃ x : Fin n → ℝ, (∀ i, eval x (P i) ≠ 0) ∧ strictSignVector P x = σ.val :=
    fun σ ↦ (mem_strictSignPatterns_iff P σ.val).mp (hfin.mem_toFinset.mp σ.property)
  choose wit hwit_ne hwit_sig using hpick
  -- Choose `η > 0` strictly smaller than `|eval (wit σ) (P i)|` for all `σ ∈ sigFin` and `i`.
  have hη_exists :
      ∃ η : ℝ, 0 < η ∧ ∀ (σ : sigFin) (i : Fin m), η < |eval (wit σ) (P i)| := by
    by_cases hne : (Finset.univ : Finset (sigFin × Fin m)).Nonempty
    · obtain ⟨p₀, -, hp₀⟩ :=
        Finset.exists_min_image Finset.univ
          (fun p : sigFin × Fin m ↦ |eval (wit p.1) (P p.2)|) hne
      have hpos : 0 < |eval (wit p₀.1) (P p₀.2)| := abs_pos.mpr (hwit_ne p₀.1 p₀.2)
      refine ⟨|eval (wit p₀.1) (P p₀.2)| / 2, by linarith, fun σ i ↦ ?_⟩
      have hle := hp₀ (σ, i) (Finset.mem_univ _)
      linarith
    · refine ⟨1, zero_lt_one, fun σ i ↦ (hne ⟨(σ, i), Finset.mem_univ _⟩).elim⟩
  obtain ⟨η, hη, hη_lt⟩ := hη_exists
  obtain ⟨δ, hδ_lt, hδ_gp⟩ := exists_shift_isInGeneralPosition P hη
  refine ⟨δ, hδ_gp, ?_⟩
  let Q : Fin m → MvPolynomial (Fin n) ℝ := fun i ↦ P i - C (δ i)
  let U : Set (Fin n → ℝ) := ⋂ i : Fin m, {x | eval x (Q i) ≠ 0}
  have hsign_eq : ∀ (σ : sigFin) (i : Fin m),
      (0 < eval (wit σ) (Q i) ↔ 0 < eval (wit σ) (P i)) ∧ eval (wit σ) (Q i) ≠ 0 := by
    intro σ i
    have h1 : |δ i| < |eval (wit σ) (P i)| := (hδ_lt i).trans (hη_lt σ i)
    have hval : eval (wit σ) (Q i) = eval (wit σ) (P i) - δ i := by simp [Q]
    rw [hval]
    rcases lt_or_gt_of_ne (hwit_ne σ i) with hlt | hgt
    · have habs : |eval (wit σ) (P i)| = -eval (wit σ) (P i) := abs_of_neg hlt
      have hδb := (abs_lt.mp (habs ▸ h1)).1
      have hneg : eval (wit σ) (P i) - δ i < 0 := by linarith
      exact ⟨by simp [not_lt.mpr hneg.le, not_lt.mpr hlt.le], hneg.ne⟩
    · have habs : |eval (wit σ) (P i)| = eval (wit σ) (P i) := abs_of_pos hgt
      have hδb := (abs_lt.mp (habs ▸ h1)).2
      have hpos : 0 < eval (wit σ) (P i) - δ i := by linarith
      exact ⟨by simp [hpos, hgt], hpos.ne'⟩
  -- `U` is semialgebraic, hence has finitely many connected components.
  have hU_sa : TauCeti.IsSemialgebraic U := by
    refine TauCeti.IsSemialgebraic.iInter fun i ↦ ?_
    exact TauCeti.isSemialgebraic_eval_ne_zero (Q i)
  have hU_fin_img : (connectedComponentIn U '' U).Finite := hU_sa.finite_image_connectedComponentIn
  have hU_fin : Finite (ConnectedComponents U) := by
    let j : ConnectedComponents U → Set (Fin n → ℝ) :=
      fun C ↦ connectedComponentIn U (Quotient.out C).val
    have hj : Function.Injective j := by
      intro C D hCD
      have h := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
        (Quotient.out C).property (Quotient.out D).property).2 hCD
      exact (Quotient.out_eq' C).symm.trans (h.trans (Quotient.out_eq' D))
    exact (Set.finite_range_iff hj).mp <| hU_fin_img.subset <| by
      rintro _ ⟨C, rfl⟩
      exact ⟨(Quotient.out C).val, (Quotient.out C).property, rfl⟩
  -- Map each `σ : sigFin` to the connected component of `wit σ` in `U`.
  let φ : sigFin → ConnectedComponents U := fun σ ↦
    ConnectedComponents.mk ⟨wit σ, Set.mem_iInter.mpr fun i ↦ (hsign_eq σ i).2⟩
  have hφ_inj : Function.Injective φ := by
    intro σ₁ σ₂ hEq
    have hcc : connectedComponentIn U (wit σ₁) = connectedComponentIn U (wit σ₂) :=
      (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
        (Set.mem_iInter.mpr fun i ↦ (hsign_eq σ₁ i).2)
        (Set.mem_iInter.mpr fun i ↦ (hsign_eq σ₂ i).2)).mp hEq
    apply Subtype.ext
    rw [← hwit_sig σ₁, ← hwit_sig σ₂]
    funext i
    rw [strictSignVector_apply, strictSignVector_apply]
    -- `eval · (Q i)` is continuous and nonzero on `connectedComponentIn U (wit σ₁)`.
    have hpre : IsPreconnected (connectedComponentIn U (wit σ₁)) :=
      isPreconnected_connectedComponentIn
    have hmem1 : wit σ₁ ∈ connectedComponentIn U (wit σ₁) :=
      mem_connectedComponentIn (Set.mem_iInter.mpr fun j ↦ (hsign_eq σ₁ j).2)
    have hmem2 : wit σ₂ ∈ connectedComponentIn U (wit σ₁) := by
      rw [hcc]
      exact mem_connectedComponentIn (Set.mem_iInter.mpr fun j ↦ (hsign_eq σ₂ j).2)
    have hiff : 0 < eval (wit σ₁) (Q i) ↔ 0 < eval (wit σ₂) (Q i) := by
      have hcont : ContinuousOn (fun x : Fin n → ℝ ↦ eval x (Q i))
          (connectedComponentIn U (wit σ₁)) := (continuous_eval (Q i)).continuousOn
      have hne_all : ∀ x ∈ connectedComponentIn U (wit σ₁), eval x (Q i) ≠ 0 := fun x hx ↦
        (Set.mem_iInter.mp (connectedComponentIn_subset U (wit σ₁) hx)) i
      constructor
      · intro h1
        by_contra h2
        have h2' : eval (wit σ₂) (Q i) < 0 := lt_of_le_of_ne (not_lt.mp h2) (hsign_eq σ₂ i).2
        obtain ⟨z, hz, hz0⟩ :=
          hpre.intermediate_value hmem2 hmem1 hcont ⟨h2'.le, h1.le⟩
        exact hne_all z hz hz0
      · intro h2
        by_contra h1
        have h1' : eval (wit σ₁) (Q i) < 0 := lt_of_le_of_ne (not_lt.mp h1) (hsign_eq σ₁ i).2
        obtain ⟨z, hz, hz0⟩ :=
          hpre.intermediate_value hmem1 hmem2 hcont ⟨h1'.le, h2.le⟩
        exact hne_all z hz hz0
    have hiffP : 0 < eval (wit σ₁) (P i) ↔ 0 < eval (wit σ₂) (P i) :=
      (hsign_eq σ₁ i).1.symm.trans (hiff.trans (hsign_eq σ₂ i).1)
    by_cases h1 : 0 < eval (wit σ₁) (P i)
    · simp [h1, hiffP.mp h1]
    · simp [h1, mt hiffP.mpr h1]
  have hcard_eq : Nat.card (strictSignPatterns P) = Nat.card sigFin := by
    refine Nat.card_congr
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, hfin.mem_toFinset.mpr hσ⟩
        invFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, hfin.mem_toFinset.mp hσ⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hcard_eq]
  exact Nat.card_le_card_of_injective φ hφ_inj

end SardPerturbation

/-! ### 3. Hypersurface-Cutting Bound on Connected Components -/

section HypersurfaceCutting

/-- Every semialgebraic subset of `Fin n → ℝ` has finitely many connected components. -/
private lemma finite_connectedComponents_of_isSemialgebraic {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) : Finite (ConnectedComponents s) := by
  let j : ConnectedComponents s → Set (Fin n → ℝ) :=
    fun C ↦ connectedComponentIn s (Quotient.out C).val
  have hj : Function.Injective j := by
    intro C D hCD
    have h := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
      (Quotient.out C).property (Quotient.out D).property).2 hCD
    exact (Quotient.out_eq' C).symm.trans (h.trans (Quotient.out_eq' D))
  exact (Set.finite_range_iff hj).mp <| hs.finite_image_connectedComponentIn.subset <| by
    rintro _ ⟨C, rfl⟩
    exact ⟨(Quotient.out C).val, (Quotient.out C).property, rfl⟩

/-- Adding `E.card` undirected edges to a finite vertex set `V` decreases the number of equivalence
classes by at most `E.card`: `Fintype.card V ≤ Nat.card (Quotient (edgeSetoid E)) + E.card`. -/
private lemma card_le_card_quotient_edgeSetoid_add {V : Type*} [Fintype V]
    (E : Finset (V × V)) :
    let edgeSetoid : Finset (V × V) → Setoid V := fun F ↦
      Setoid.mk (Relation.EqvGen fun a b ↦ (a, b) ∈ F ∨ (b, a) ∈ F)
        (Relation.EqvGen.equivalence _)
    Fintype.card V ≤ Nat.card (Quotient (edgeSetoid E)) + E.card := by
  classical
  dsimp only
  let edgeSetoid : Finset (V × V) → Setoid V := fun F ↦
    Setoid.mk (Relation.EqvGen fun a b ↦ (a, b) ∈ F ∨ (b, a) ∈ F)
      (Relation.EqvGen.equivalence _)
  induction E using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, add_zero]
    have hcard : Nat.card (Quotient (edgeSetoid ∅)) = Fintype.card V := by
      rw [← Nat.card_eq_fintype_card]
      refine Nat.card_congr
        { toFun := Quotient.out, invFun := Quotient.mk (edgeSetoid ∅), left_inv := Quotient.out_eq
          right_inv := fun a ↦ by
            have hEq : ∀ x y : V, (edgeSetoid ∅).r x y → x = y := fun x y hrel ↦ by
              induction hrel with
              | rel _ _ h => simp at h
              | refl _ => rfl
              | symm _ _ _ ih => exact ih.symm
              | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
            exact hEq _ _ (Quotient.exact (Quotient.out_eq (Quotient.mk (edgeSetoid ∅) a))) }
    exact hcard.ge
  | @insert e E he ih =>
    let S0 : Setoid V := edgeSetoid E
    let S1 : Setoid V := edgeSetoid (insert e E)
    let π : Quotient S0 → Quotient S1 := Quotient.map id fun a b hab ↦ by
      induction hab with
      | rel x y h =>
        exact Relation.EqvGen.rel x y (h.imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem)
      | refl x => exact Relation.EqvGen.refl x
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have hmerge : ∀ x y : V,
        S1.r x y → S0.r x y ∨ (S0.r x e.1 ∧ S0.r e.2 y) ∨ (S0.r x e.2 ∧ S0.r e.1 y) := by
      intro x y hxy
      induction hxy with
      | rel a b h =>
        rcases h with h | h <;> rcases Finset.mem_insert.mp h with hab | hab
        · cases hab; exact Or.inr (Or.inl ⟨Relation.EqvGen.refl _, Relation.EqvGen.refl _⟩)
        · exact Or.inl (Relation.EqvGen.rel _ _ (Or.inl hab))
        · cases hab; exact Or.inr (Or.inr ⟨Relation.EqvGen.refl _, Relation.EqvGen.refl _⟩)
        · exact Or.inl (Relation.EqvGen.rel _ _ (Or.inr hab))
      | refl _ => exact Or.inl (Relation.EqvGen.refl _)
      | symm _ _ _ ih =>
        rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Relation.EqvGen.symm _ _ h)
        · exact Or.inr (Or.inr ⟨Relation.EqvGen.symm _ _ h2, Relation.EqvGen.symm _ _ h1⟩)
        · exact Or.inr (Or.inl ⟨Relation.EqvGen.symm _ _ h2, Relation.EqvGen.symm _ _ h1⟩)
      | trans _ _ _ _ _ ih1 ih2 =>
        rcases ih1 with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
        rcases ih2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h2)
        · exact Or.inr (Or.inl ⟨Relation.EqvGen.trans _ _ _ h1 h2a, h2b⟩)
        · exact Or.inr (Or.inr ⟨Relation.EqvGen.trans _ _ _ h1 h2a, h2b⟩)
        · exact Or.inr (Or.inl ⟨h1a, Relation.EqvGen.trans _ _ _ h1b h2⟩)
        · exact Or.inr (Or.inl ⟨h1a, h2b⟩)
        · exact Or.inl (Relation.EqvGen.trans _ _ _ h1a h2b)
        · exact Or.inr (Or.inr ⟨h1a, Relation.EqvGen.trans _ _ _ h1b h2⟩)
        · exact Or.inl (Relation.EqvGen.trans _ _ _ h1a h2b)
        · exact Or.inr (Or.inr ⟨h1a, h2b⟩)
    let q0 : Quotient S0 := Quotient.mk S0 e.1
    have hπ_inj : ∀ q₁ q₂ : {q : Quotient S0 // q ≠ q0}, π q₁.val = π q₂.val → q₁ = q₂ := by
      intro q₁ q₂ hEq
      obtain ⟨a, ha⟩ := Quotient.exists_rep q₁.val
      obtain ⟨b, hb⟩ := Quotient.exists_rep q₂.val
      have hrel : S1.r a b := Quotient.exact (by simpa [π, ← ha, ← hb] using hEq)
      apply Subtype.ext; rw [← ha, ← hb]
      rcases hmerge a b hrel with h | ⟨h1, -⟩ | ⟨-, h2⟩
      · exact Quotient.sound h
      · exact absurd (ha.symm.trans (Quotient.sound h1)) q₁.property
      · exact absurd (hb.symm.trans (Quotient.sound (Relation.EqvGen.symm _ _ h2))) q₂.property
    have _ : Finite (Quotient S0) := Quotient.finite S0
    have _ : Finite (Quotient S1) := Quotient.finite S1
    have hdrop : Nat.card (Quotient S0) ≤ Nat.card (Quotient S1) + 1 := by
      have h1 : Nat.card {q : Quotient S0 // q ≠ q0} ≤ Nat.card (Quotient S1) :=
        Nat.card_le_card_of_injective (fun q ↦ π q.val) hπ_inj
      have h2 : Nat.card (Quotient S0) = Nat.card {q : Quotient S0 // q ≠ q0} + 1 := by
        have : Fintype (Quotient S0) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
          Fintype.card_subtype_eq]
        have : 0 < Fintype.card (Quotient S0) := Fintype.card_pos_iff.mpr ⟨q0⟩
        omega
      omega
    rw [Finset.card_insert_of_notMem he]
    change Fintype.card V ≤ Nat.card (Quotient S1) + (E.card + 1)
    have ih' : Fintype.card V ≤ Nat.card (Quotient S0) + E.card := ih
    omega

/-- Abstract connected-component cutting inequality: in a locally connected space `X`, let
`f : X → ℝ` be continuous and `Z = f ⁻¹' {0}` its zero locus. Suppose every point `p ∈ Z` has an
open neighborhood `V` such that `V ∩ {f > 0}` and `V ∩ {f < 0}` are preconnected and every point of
`V ∩ Z` lies in the closure of both `V ∩ {f > 0}` and `V ∩ {f < 0}`. If `X`, `Z`, and `Zᶜ` all
have finitely many connected components, then
`Nat.card (ConnectedComponents (Zᶜ : Set X)) ≤
  Nat.card (ConnectedComponents X) + Nat.card (ConnectedComponents Z)`. -/
private lemma card_connectedComponents_compl_le {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {f : X → ℝ} (hf : Continuous f)
    (hX_fin : Finite (ConnectedComponents X))
    (hZ_fin : Finite (ConnectedComponents (f ⁻¹' {0} : Set X)))
    (hU_fin : Finite (ConnectedComponents ((f ⁻¹' {0})ᶜ : Set X)))
    (hcollar : ∀ p : X, f p = 0 →
      ∃ V : Set X, IsOpen V ∧ p ∈ V ∧
        IsPreconnected (V ∩ {x | 0 < f x}) ∧ IsPreconnected (V ∩ {x | f x < 0}) ∧
        ∀ q ∈ V, f q = 0 →
          q ∈ closure (V ∩ {x | 0 < f x}) ∧ q ∈ closure (V ∩ {x | f x < 0})) :
    Nat.card (ConnectedComponents ((f ⁻¹' {0})ᶜ : Set X)) ≤
      Nat.card (ConnectedComponents X) +
        Nat.card (ConnectedComponents (f ⁻¹' {0} : Set X)) := by
  classical
  let Z : Set X := f ⁻¹' {0}
  let U : Set X := Zᶜ
  have hU_open : IsOpen U := (isClosed_singleton.preimage hf).isOpen_compl
  have : Fintype (ConnectedComponents X) := Fintype.ofFinite _
  have : Fintype (ConnectedComponents Z) := Fintype.ofFinite _
  have : Fintype (ConnectedComponents U) := Fintype.ofFinite _
  choose V hV_open hpV hV_pos hV_neg hV_cl using hcollar
  let Cset : ConnectedComponents U → Set X := fun C ↦
    (Subtype.val : U → X) '' (ConnectedComponents.mk ⁻¹' {C})
  have hCset_eq : ∀ u : U, Cset (ConnectedComponents.mk u) = connectedComponentIn U u.val := by
    intro u
    rw [connectedComponentIn_eq_image u.property]; ext x
    simp only [Cset, Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff,
      ConnectedComponents.coe_eq_coe']
  have hCset_sub : ∀ C, Cset C ⊆ U := by rintro C _ ⟨u, -, rfl⟩; exact u.property
  have hCset_pre : ∀ C, IsPreconnected (Cset C) := fun C ↦ by
    obtain ⟨u, rfl⟩ := ConnectedComponents.surjective_coe C
    rw [hCset_eq]; exact isPreconnected_connectedComponentIn
  have hCset_open : ∀ C, IsOpen (Cset C) := fun C ↦ by
    obtain ⟨u, rfl⟩ := ConnectedComponents.surjective_coe C
    rw [hCset_eq]; exact hU_open.connectedComponentIn
  have hCset_disj : Pairwise (Function.onFun Disjoint Cset) := fun C₁ C₂ hne ↦
    Set.disjoint_left.mpr fun _ ⟨u₁, hu₁, hu1Eq⟩ ⟨u₂, hu₂, hu2Eq⟩ ↦ by
      have : u₁ = u₂ := Subtype.ext (hu1Eq.trans hu2Eq.symm)
      subst this; exact hne (hu₁.symm.trans hu₂)
  have hCset_sign : ∀ C, (∀ x ∈ Cset C, 0 < f x) ∨ (∀ x ∈ Cset C, f x < 0) := fun C ↦ by
    obtain ⟨u, rfl⟩ := ConnectedComponents.surjective_coe C
    have hu_mem : u.val ∈ Cset (ConnectedComponents.mk u) := ⟨u, rfl, rfl⟩
    rcases lt_or_gt_of_ne (u.property : f u.val ≠ 0) with hlt | hgt
    · refine Or.inr fun y hy ↦ by_contra fun hy' ↦ ?_
      have hy_ne : f y ≠ 0 := hCset_sub _ hy
      have hy_pos : 0 < f y := lt_of_le_of_ne (not_lt.mp hy') hy_ne.symm
      obtain ⟨z, hz, hz0⟩ :=
        (hCset_pre _).intermediate_value hu_mem hy hf.continuousOn ⟨hlt.le, hy_pos.le⟩
      exact hCset_sub _ hz hz0
    · refine Or.inl fun y hy ↦ by_contra fun hy' ↦ ?_
      have hy_ne : f y ≠ 0 := hCset_sub _ hy
      have hy_neg : f y < 0 := lt_of_le_of_ne (not_lt.mp hy') hy_ne
      obtain ⟨z, hz, hz0⟩ :=
        (hCset_pre _).intermediate_value hy hu_mem hf.continuousOn ⟨hy_neg.le, hgt.le⟩
      exact hCset_sub _ hz hz0
  have hV_sub_side : ∀ (C : ConnectedComponents U) (p : Z), (p : X) ∈ closure (Cset C) →
      ((∀ x ∈ Cset C, 0 < f x) → V p.val p.property ∩ {x | 0 < f x} ⊆ Cset C) ∧
      ((∀ x ∈ Cset C, f x < 0) → V p.val p.property ∩ {x | f x < 0} ⊆ Cset C) := by
    intro C p hp
    obtain ⟨y, hyV, hyC⟩ :=
        mem_closure_iff.mp hp (V p.val p.property) (hV_open p.val p.property) (hpV p.val p.property)
    obtain ⟨u, huC, huy⟩ := hyC
    have hEq : Cset C = connectedComponentIn U y := by
      have hC_eq : C = ConnectedComponents.mk u := huC.symm
      subst hC_eq; subst huy; exact hCset_eq u
    refine ⟨fun hC ↦ ?_, fun hC ↦ ?_⟩
    · rw [hEq]
      exact (hV_pos p.val p.property).subset_connectedComponentIn ⟨hyV, hC y ⟨u, huC, huy⟩⟩
        fun _ hz h0 ↦ (ne_of_gt hz.2) h0
    · rw [hEq]
      exact (hV_neg p.val p.property).subset_connectedComponentIn ⟨hyV, hC y ⟨u, huC, huy⟩⟩
        fun _ hz h0 ↦ (ne_of_lt hz.2) h0
  have hclopen_Z : ∀ C : ConnectedComponents U,
      IsClopen ({p : Z | (p : X) ∈ closure (Cset C)} : Set Z) := fun C ↦ by
    refine ⟨isClosed_closure.preimage continuous_subtypeVal, isOpen_iff_mem_nhds.mpr fun p hp ↦ ?_⟩
    refine Filter.mem_of_superset
      (((hV_open p.val p.property).preimage continuous_subtypeVal).mem_nhds
          (hpV p.val p.property)) fun q hq ↦ ?_
    rcases hCset_sign C with hpos | hneg
    · exact closure_mono ((hV_sub_side C p hp).1 hpos)
        (hV_cl p.val p.property q.val hq q.property).1
    · exact closure_mono ((hV_sub_side C p hp).2 hneg)
        (hV_cl p.val p.property q.val hq q.property).2
  have hside_unique : ∀ K : ConnectedComponents Z,
      ∃ cPos cNeg : ConnectedComponents U,
        ∀ (p : Z), ConnectedComponents.mk p = K →
          V p.val p.property ∩ {x | 0 < f x} ⊆ Cset cPos ∧
          V p.val p.property ∩ {x | f x < 0} ⊆ Cset cNeg ∧
          ∀ C : ConnectedComponents U, (p : X) ∈ closure (Cset C) → C = cPos ∨ C = cNeg := by
    intro K
    obtain ⟨p₀, hp₀K⟩ := ConnectedComponents.surjective_coe K
    obtain ⟨yPos, -, hyPos⟩ := mem_closure_iff.mp
      (hV_cl p₀.val p₀.property p₀.val
          (hpV p₀.val p₀.property) p₀.property).1 Set.univ isOpen_univ (Set.mem_univ _)
    obtain ⟨yNeg, -, hyNeg⟩ := mem_closure_iff.mp
      (hV_cl p₀.val p₀.property p₀.val
          (hpV p₀.val p₀.property) p₀.property).2 Set.univ isOpen_univ (Set.mem_univ _)
    let cPos : ConnectedComponents U :=
      ConnectedComponents.mk ⟨yPos, fun h0 ↦ (ne_of_gt hyPos.2) h0⟩
    let cNeg : ConnectedComponents U :=
      ConnectedComponents.mk ⟨yNeg, fun h0 ↦ (ne_of_lt hyNeg.2) h0⟩
    have hcPos_sign : ∀ x ∈ Cset cPos, 0 < f x := (hCset_sign cPos).resolve_right fun h ↦
      not_lt.mpr hyPos.2.le (h yPos ⟨⟨yPos, _⟩, rfl, rfl⟩)
    have hcNeg_sign : ∀ x ∈ Cset cNeg, f x < 0 := (hCset_sign cNeg).resolve_left fun h ↦
      not_lt.mpr hyNeg.2.le (h yNeg ⟨⟨yNeg, _⟩, rfl, rfl⟩)
    have hsub_pos : V p₀.val p₀.property ∩ {x | 0 < f x} ⊆ Cset cPos := by
      dsimp only [cPos]
      rw [hCset_eq]
      exact (hV_pos p₀.val p₀.property).subset_connectedComponentIn hyPos fun _ hz h0 ↦
          (ne_of_gt hz.2) h0
    have hp₀_cl_pos : (p₀ : X) ∈ closure (Cset cPos) :=
      closure_mono hsub_pos (hV_cl p₀.val p₀.property p₀.val (hpV p₀.val p₀.property) p₀.property).1
    have hsub_neg : V p₀.val p₀.property ∩ {x | f x < 0} ⊆ Cset cNeg := by
      dsimp only [cNeg]
      rw [hCset_eq]
      exact (hV_neg p₀.val p₀.property).subset_connectedComponentIn hyNeg fun _ hz h0 ↦
          (ne_of_lt hz.2) h0
    have hp₀_cl_neg : (p₀ : X) ∈ closure (Cset cNeg) :=
      closure_mono hsub_neg (hV_cl p₀.val p₀.property p₀.val (hpV p₀.val p₀.property) p₀.property).2
    refine ⟨cPos, cNeg, fun p hpK ↦ ?_⟩
    have hp_cc : p ∈ connectedComponent p₀ :=
      ConnectedComponents.coe_eq_coe'.mp (hpK.trans hp₀K.symm)
    have hVp_pos : V p.val p.property ∩ {x | 0 < f x} ⊆ Cset cPos :=
      (hV_sub_side cPos p ((hclopen_Z cPos).connectedComponent_subset hp₀_cl_pos hp_cc)).1
        hcPos_sign
    have hVp_neg : V p.val p.property ∩ {x | f x < 0} ⊆ Cset cNeg :=
      (hV_sub_side cNeg p ((hclopen_Z cNeg).connectedComponent_subset hp₀_cl_neg hp_cc)).2
        hcNeg_sign
    refine ⟨hVp_pos, hVp_neg, fun C hpC ↦ ?_⟩
    obtain ⟨y, hyV, hyC⟩ :=
        mem_closure_iff.mp hpC (V p.val p.property) (hV_open p.val p.property)
            (hpV p.val p.property)
    rcases lt_or_gt_of_ne (hCset_sub C hyC) with hlt | hgt
    · exact Or.inr (by_contra fun hne ↦
        Set.disjoint_left.mp (hCset_disj hne) hyC (hVp_neg ⟨hyV, hlt⟩))
    · exact Or.inl (by_contra fun hne ↦
        Set.disjoint_left.mp (hCset_disj hne) hyC (hVp_pos ⟨hyV, hgt⟩))
  choose cPos cNeg hside using hside_unique
  let E : Finset (ConnectedComponents U × ConnectedComponents U) :=
    Finset.univ.image fun K ↦ (cPos K, cNeg K)
  let S : Setoid (ConnectedComponents U) :=
    Setoid.mk (Relation.EqvGen fun a b ↦ (a, b) ∈ E ∨ (b, a) ∈ E)
      (Relation.EqvGen.equivalence _)
  have hK_rel : ∀ K : ConnectedComponents Z, S.r (cPos K) (cNeg K) := fun K ↦
    Relation.EqvGen.rel _ _ (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ K)))
  let W : Quotient S → Set X := fun α ↦
    (⋃ (C : ConnectedComponents U) (_ : Quotient.mk S C = α), Cset C) ∪
    {x : X | ∃ hx : x ∈ Z, Quotient.mk S (cPos (ConnectedComponents.mk ⟨x, hx⟩)) = α}
  have hW_ne : ∀ α : Quotient S, (W α).Nonempty := fun α ↦ by
    obtain ⟨C, rfl⟩ := Quotient.exists_rep α
    obtain ⟨u, rfl⟩ := ConnectedComponents.surjective_coe C
    exact ⟨u.val, Or.inl (Set.mem_iUnion₂.mpr ⟨ConnectedComponents.mk u, rfl, ⟨u, rfl, rfl⟩⟩)⟩
  have hW_disj : Pairwise (Function.onFun Disjoint W) := fun α β hne ↦
    Set.disjoint_left.mpr fun x hxα hxβ ↦ hne <| by
      rcases hxα with hxα | ⟨hxZ, hα⟩ <;> rcases hxβ with hxβ | ⟨hxZ', hβ⟩
      · obtain ⟨C₁, hC₁, hxC₁⟩ := Set.mem_iUnion₂.mp hxα
        obtain ⟨C₂, hC₂, hxC₂⟩ := Set.mem_iUnion₂.mp hxβ
        have hCeq : C₁ = C₂ := by_contra fun h ↦ Set.disjoint_left.mp (hCset_disj h) hxC₁ hxC₂
        rw [← hC₁, ← hC₂, hCeq]
      · obtain ⟨C₁, -, hxC₁⟩ := Set.mem_iUnion₂.mp hxα; exact (hCset_sub C₁ hxC₁ hxZ').elim
      · obtain ⟨C₂, -, hxC₂⟩ := Set.mem_iUnion₂.mp hxβ; exact (hCset_sub C₂ hxC₂ hxZ).elim
      · exact hα.symm.trans hβ
  have hW_cover : ⋃ α : Quotient S, W α = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hxZ : x ∈ Z
    · exact ⟨Quotient.mk S (cPos (ConnectedComponents.mk ⟨x, hxZ⟩)), Or.inr ⟨hxZ, rfl⟩⟩
    · exact ⟨Quotient.mk S (ConnectedComponents.mk ⟨x, hxZ⟩),
        Or.inl (Set.mem_iUnion₂.mpr ⟨ConnectedComponents.mk ⟨x, hxZ⟩, rfl, ⟨⟨x, hxZ⟩, rfl, rfl⟩⟩)⟩
  have hW_open : ∀ α : Quotient S, IsOpen (W α) := fun α ↦
    isOpen_iff_mem_nhds.mpr fun x hx ↦ by
      rcases hx with hxU | ⟨hxZ, hα⟩
      · obtain ⟨C, hCα, hxC⟩ := Set.mem_iUnion₂.mp hxU
        exact Filter.mem_of_superset ((hCset_open C).mem_nhds hxC) fun _ hy ↦
          Or.inl (Set.mem_iUnion₂.mpr ⟨C, hCα, hy⟩)
      · refine Filter.mem_of_superset ((hV_open x hxZ).mem_nhds (hpV x hxZ)) fun y hyV ↦ ?_
        let K : ConnectedComponents Z := ConnectedComponents.mk ⟨x, hxZ⟩
        have hKside := hside K ⟨x, hxZ⟩ rfl
        by_cases hyZ : y ∈ Z
        · have hy_cl : y ∈ closure (Cset (cPos K)) :=
            closure_mono hKside.1 (hV_cl x hxZ y hyV hyZ).1
          have hy_side := (hside (ConnectedComponents.mk ⟨y, hyZ⟩) ⟨y, hyZ⟩ rfl).2.2 (cPos K) hy_cl
          refine Or.inr ⟨hyZ, ?_⟩
          rcases hy_side with heq | heq
          · rw [← heq, hα]
          · rw [Quotient.sound (hK_rel (ConnectedComponents.mk ⟨y, hyZ⟩)), ← heq, hα]
        · rcases lt_or_gt_of_ne hyZ with hlt | hgt
          · refine Or.inl (Set.mem_iUnion₂.mpr ⟨cNeg K, ?_, hKside.2.1 ⟨hyV, hlt⟩⟩)
            rw [← Quotient.sound (hK_rel K), hα]
          · exact Or.inl (Set.mem_iUnion₂.mpr ⟨cPos K, hα, hKside.1 ⟨hyV, hgt⟩⟩)
  choose w hw using hW_ne
  let ψ : Quotient S → ConnectedComponents X := fun α ↦ ConnectedComponents.mk (w α)
  have hψ_inj : Function.Injective ψ := fun α β hEq ↦ by_contra fun hne ↦ by
    have hW_closed : IsClosed (W α) := by
      rw [← isOpen_compl_iff]
      have hcompl : (W α)ᶜ = ⋃ (γ : Quotient S) (_ : γ ≠ α), W γ := by
        ext x; simp only [Set.mem_compl_iff, Set.mem_iUnion]
        refine ⟨fun hx ↦ ?_, fun ⟨γ, hne, hγ⟩ hxα ↦ Set.disjoint_left.mp (hW_disj hne) hγ hxα⟩
        obtain ⟨γ, hγ⟩ := Set.mem_iUnion.mp (hW_cover.symm ▸ Set.mem_univ x)
        exact ⟨γ, fun h ↦ hx (h ▸ hγ), hγ⟩
      rw [hcompl]; exact isOpen_iUnion fun γ ↦ isOpen_iUnion fun _ ↦ hW_open γ
    have hwβ : w β ∈ W α := IsClopen.connectedComponent_subset ⟨hW_closed, hW_open α⟩ (hw α)
      (ConnectedComponents.coe_eq_coe'.mp hEq.symm)
    exact Set.disjoint_left.mp (hW_disj hne) hwβ (hw β)
  have hE_card : E.card ≤ Fintype.card (ConnectedComponents Z) :=
    Finset.card_image_le.trans_eq Finset.card_univ
  calc Nat.card (ConnectedComponents U)
      = Fintype.card (ConnectedComponents U) := Nat.card_eq_fintype_card
    _ ≤ Nat.card (Quotient S) + E.card := card_le_card_quotient_edgeSetoid_add E
    _ ≤ Nat.card (ConnectedComponents X) + Fintype.card (ConnectedComponents Z) :=
        add_le_add (Nat.card_le_card_of_injective ψ hψ_inj) hE_card
    _ = Nat.card (ConnectedComponents X) + Nat.card (ConnectedComponents Z) := by
        rw [Nat.card_eq_fintype_card (α := ConnectedComponents Z)]

/-- Local two-sided collar on a smooth real manifold: if `g : E → ℝ` is `C¹` at `a` with `g a = 0`
and nonzero Fréchet derivative `fderiv ℝ g a ≠ 0`, then `a` admits an open neighborhood `V` inside
any prescribed open neighborhood `W` of `a` such that `V ∩ {g > 0}` and `V ∩ {g < 0}` are
preconnected and every `q ∈ V ∩ {g = 0}` lies in the closure of both `V ∩ {g > 0}` and
`V ∩ {g < 0}`. -/
private lemma exists_collar_of_fderiv_ne_zero {d : ℕ} {g : (Fin d → ℝ) → ℝ} {W : Set (Fin d → ℝ)}
    {a : Fin d → ℝ} (hW : IsOpen W) (haW : a ∈ W) (hg : ContDiffAt ℝ 1 g a)
    (hga : g a = 0) (hdg : fderiv ℝ g a ≠ 0) :
    ∃ V : Set (Fin d → ℝ), IsOpen V ∧ a ∈ V ∧ V ⊆ W ∧
      IsPreconnected (V ∩ {x | 0 < g x}) ∧ IsPreconnected (V ∩ {x | g x < 0}) ∧
      ∀ q ∈ V, g q = 0 →
        q ∈ closure (V ∩ {x | 0 < g x}) ∧ q ∈ closure (V ∩ {x | g x < 0}) := by
  classical
  have hex : ∃ v₀ : Fin d → ℝ, fderiv ℝ g a v₀ ≠ 0 := by_contra fun h ↦ by
    push Not at h; exact hdg (ContinuousLinearMap.ext h)
  obtain ⟨v₁, hv₁⟩ := hex
  let v₀ : Fin d → ℝ := (fderiv ℝ g a v₁)⁻¹ • v₁
  have hv₀ : fderiv ℝ g a v₀ = 1 := by simp [v₀, map_smul, smul_eq_mul, inv_mul_cancel₀ hv₁]
  let L : (Fin d → ℝ) →L[ℝ] ℝ := fderiv ℝ g a
  let sE : ℝ →L[ℝ] (Fin d → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight v₀
  have hsE : Function.RightInverse sE L := fun t ↦ by simp [sE, L, hv₀]
  let π := L.projKerOfRightInverse sE hsE
  let eE := ContinuousLinearEquiv.equivOfRightInverse L sE hsE
  let hmap : (Fin d → ℝ) → ℝ × LinearMap.ker (L : (Fin d → ℝ) →ₗ[ℝ] ℝ) := fun x ↦ (g x, π x)
  have hgd : HasStrictFDerivAt g L a :=
    hg.hasStrictFDerivAt (hg.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have hmapd : HasStrictFDerivAt hmap (eE : (Fin d → ℝ) →L[ℝ] _) a := by
    have heE' : (eE : (Fin d → ℝ) →L[ℝ] _) = L.prod π := ContinuousLinearMap.ext fun _ ↦ rfl
    rw [heE']; exact hgd.prodMk π.hasStrictFDerivAt
  let φ := hmapd.toOpenPartialHomeomorph hmap
  have ha_src : a ∈ φ.source := hmapd.mem_toOpenPartialHomeomorph_source
  have ha_tgt : hmap a ∈ φ.target := hmapd.image_mem_toOpenPartialHomeomorph_target
  have hT_open : IsOpen (φ.target ∩ φ.symm ⁻¹' W) :=
    φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hW
  have ha_in_T : hmap a ∈ φ.target ∩ φ.symm ⁻¹' W :=
    ⟨ha_tgt, by change φ.symm (φ a) ∈ W; rw [φ.left_inv ha_src]; exact haW⟩
  obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp hT_open (hmap a) ha_in_T
  let B : Set (ℝ × LinearMap.ker (L : (Fin d → ℝ) →ₗ[ℝ] ℝ)) :=
    Set.Ioo (-ε) ε ×ˢ Metric.ball (π a) ε
  have hB_sub : B ⊆ φ.target ∩ φ.symm ⁻¹' W := fun z hz ↦ hball_sub <| by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, hz.2⟩
    rw [show (hmap a).1 = 0 from hga, Real.dist_eq, sub_zero, abs_lt]; exact hz.1
  have hB_tgt : B ⊆ φ.target := hB_sub.trans Set.inter_subset_left
  have ha_in_B : hmap a ∈ B :=
    ⟨⟨by linarith [hga], by linarith [hga]⟩, Metric.mem_ball_self hε_pos⟩
  have hgz_eq : ∀ z ∈ B, g (φ.symm z) = z.1 := fun z hzB ↦ by
    simpa [φ, hmap] using congrArg Prod.fst (φ.right_inv (hB_tgt hzB))
  let V : Set (Fin d → ℝ) := φ.symm '' B
  have hV_open : IsOpen V := by
    have hV_eq : V = φ.source ∩ φ ⁻¹' B := by
      ext x; refine ⟨fun ⟨z, hzB, hx⟩ ↦ hx ▸ ⟨φ.map_target (hB_tgt hzB),
          by change φ (φ.symm z) ∈ B; rw [φ.right_inv (hB_tgt hzB)]; exact hzB⟩,
        fun ⟨hx_src, hxB⟩ ↦ ⟨φ x, hxB, φ.left_inv hx_src⟩⟩
    rw [hV_eq]; exact φ.continuousOn.isOpen_inter_preimage φ.open_source
      (isOpen_Ioo.prod Metric.isOpen_ball)
  have hV_pos_eq : V ∩ {x | 0 < g x} = φ.symm '' (Set.Ioo 0 ε ×ˢ Metric.ball (π a) ε) := by
    ext x; constructor
    · rintro ⟨⟨z, hzB, rfl⟩, hx_pos⟩
      have hpos : 0 < g (φ.symm z) := hx_pos
      rw [hgz_eq z hzB] at hpos; exact ⟨z, ⟨⟨hpos, hzB.1.2⟩, hzB.2⟩, rfl⟩
    · rintro ⟨z, ⟨⟨hz1, hz2⟩, hz_ball⟩, rfl⟩
      have hzB : z ∈ B := ⟨⟨by linarith, hz2⟩, hz_ball⟩
      exact ⟨⟨z, hzB, rfl⟩, by change 0 < g (φ.symm z); rw [hgz_eq z hzB]; exact hz1⟩
  have hV_neg_eq : V ∩ {x | g x < 0} = φ.symm '' (Set.Ioo (-ε) 0 ×ˢ Metric.ball (π a) ε) := by
    ext x; constructor
    · rintro ⟨⟨z, hzB, rfl⟩, hx_neg⟩
      have hneg : g (φ.symm z) < 0 := hx_neg
      rw [hgz_eq z hzB] at hneg; exact ⟨z, ⟨⟨hzB.1.1, hneg⟩, hzB.2⟩, rfl⟩
    · rintro ⟨z, ⟨⟨hz1, hz2⟩, hz_ball⟩, rfl⟩
      have hzB : z ∈ B := ⟨⟨hz1, by linarith⟩, hz_ball⟩
      exact ⟨⟨z, hzB, rfl⟩, by change g (φ.symm z) < 0; rw [hgz_eq z hzB]; exact hz2⟩
  have hball_pre : IsPreconnected (Metric.ball (π a) ε) := (convex_ball (π a) ε).isPreconnected
  refine ⟨V, hV_open, ⟨hmap a, ha_in_B, φ.left_inv ha_src⟩,
    fun _ ⟨z, hzB, hx⟩ ↦ hx ▸ (hB_sub hzB).2, ?_, ?_, fun q ⟨z, hzB, hqz⟩ hgq ↦ ?_⟩
  · rw [hV_pos_eq]
    exact (isPreconnected_Ioo.prod hball_pre).image φ.symm
      (φ.continuousOn_symm.mono fun z hz ↦ hB_tgt ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩)
  · rw [hV_neg_eq]
    exact (isPreconnected_Ioo.prod hball_pre).image φ.symm
      (φ.continuousOn_symm.mono fun z hz ↦ hB_tgt ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, hz.2⟩)
  · subst hqz
    have hgz : z.1 = 0 := (hgz_eq z hzB).symm.trans hgq
    have hcont_at : ContinuousAt φ.symm z :=
      φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds (hB_tgt hzB))
    have hcl_side : ∀ (s : ℝ), |s| = 1 →
        φ.symm z ∈ closure (φ.symm '' ({t : ℝ | 0 < s * t ∧ |t| < ε} ×ˢ Metric.ball (π a) ε)) := by
      intro s hs; rw [mem_closure_iff]; intro O hO hqO
      obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
        Metric.mem_nhds_iff.mp (hcont_at.preimage_mem_nhds (hO.mem_nhds hqO))
      let t : ℝ := min (ε / 2) (δ / 2)
      have ht_pos : 0 < t := lt_min (by linarith) (by linarith)
      have ht_lt_ε : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      let w : ℝ × LinearMap.ker (L : (Fin d → ℝ) →ₗ[ℝ] ℝ) := (s * t, z.2)
      have hw_ball : w ∈ Metric.ball z δ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨?_, by simp [w, hδ_pos]⟩
        rw [hgz, Real.dist_eq, sub_zero, abs_mul, hs, one_mul, abs_of_pos ht_pos]; exact ht_lt_δ
      refine ⟨φ.symm w, hδ_sub hw_ball, w, ⟨⟨?_, ?_⟩, hzB.2⟩, rfl⟩
      · have hs2 : s * s = 1 := by
          have h := congrArg (fun r : ℝ ↦ r ^ 2) hs
          simpa [sq, sq_abs] using h
        calc 0 < t := ht_pos
          _ = (s * s) * t := by rw [hs2, one_mul]
          _ = s * (s * t) := by ring
      · rw [abs_mul, hs, one_mul, abs_of_pos ht_pos]; exact ht_lt_ε
    refine ⟨?_, ?_⟩
    · rw [hV_pos_eq]
      have hsub : {t : ℝ | 0 < 1 * t ∧ |t| < ε} ⊆ Set.Ioo 0 ε := fun t ⟨h1, h2⟩ ↦
        ⟨by linarith, (abs_lt.mp h2).2⟩
      exact closure_mono (Set.image_mono (Set.prod_mono_left hsub)) (hcl_side 1 (by norm_num))
    · rw [hV_neg_eq]
      have hsub : {t : ℝ | 0 < (-1) * t ∧ |t| < ε} ⊆ Set.Ioo (-ε) 0 := fun t ⟨h1, h2⟩ ↦
        ⟨(abs_lt.mp h2).1, by linarith⟩
      exact closure_mono (Set.image_mono (Set.prod_mono_left hsub)) (hcl_side (-1) (by norm_num))

/-- A homeomorphism induces an equivalence on `ConnectedComponents`. -/
private def connectedComponentsEquivOfHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : ConnectedComponents X ≃ ConnectedComponents Y where
  toFun := Quotient.lift (fun x ↦ (e x : ConnectedComponents Y)) fun a b h ↦ by
    rw [ConnectedComponents.coe_eq_coe]
    exact (connectedComponent_eq
      (e.continuous.image_connectedComponent_subset b ⟨a, h ▸ mem_connectedComponent, rfl⟩)).symm
  invFun := Quotient.lift (fun y ↦ (e.symm y : ConnectedComponents X)) fun a b h ↦ by
    rw [ConnectedComponents.coe_eq_coe]
    exact (connectedComponent_eq
      (e.symm.continuous.image_connectedComponent_subset b
        ⟨a, h ▸ mem_connectedComponent, rfl⟩)).symm
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    change (e.symm (e x) : ConnectedComponents X) = (x : ConnectedComponents X)
    rw [e.symm_apply_apply]
  right_inv c := by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    change (e (e.symm y) : ConnectedComponents Y) = (y : ConnectedComponents Y)
    rw [e.apply_symm_apply]

/-- Cutting any open semialgebraic subset `W` of the smooth complete intersection `M_S` by
`Q a = 0` (`a ∉ S`) satisfies `b₀(W \ {Q a = 0}) ≤ b₀(W) + b₀(W ∩ {Q a = 0})`. -/
private lemma card_components_sdiff_hypersurface_le {n m : ℕ}
    {Q : Fin m → MvPolynomial (Fin n) ℝ} (hQ : IsInGeneralPosition Q)
    (S : Finset (Fin m)) (a : Fin m) (haS : a ∉ S)
    (W : Set (Fin n → ℝ)) (hW_open : IsOpen W) (hW_sa : TauCeti.IsSemialgebraic W) :
    Nat.card (ConnectedComponents
      ((TauCeti.affineZeroLocus (fun i : S ↦ Q i.val) ∩ W ∩ {x | eval x (Q a) ≠ 0} :
        Set (Fin n → ℝ)))) ≤
      Nat.card (ConnectedComponents
        ((TauCeti.affineZeroLocus (fun i : S ↦ Q i.val) ∩ W : Set (Fin n → ℝ)))) +
        Nat.card (ConnectedComponents
          ((TauCeti.affineZeroLocus (fun i : S ↦ Q i.val) ∩ W ∩ {x | eval x (Q a) = 0} :
            Set (Fin n → ℝ)))) := by
  classical
  let qS : S → MvPolynomial (Fin n) ℝ := fun i ↦ Q i.val
  let MS : Set (Fin n → ℝ) := TauCeti.affineZeroLocus qS
  have hpS : ∀ x ∈ MS, Function.Surjective (TauCeti.jacobiMatrixAt qS x).mulVec := hQ S
  let _ := TauCeti.affineZeroLocusChartedSpace hpS
  have _ : IsManifold 𝓘(ℝ, Fin (Fintype.card (Fin n) - Fintype.card S) → ℝ) 2 MS :=
    TauCeti.isManifold_affineZeroLocus hpS 2
  have _ : LocallyConnectedSpace MS :=
    ChartedSpace.locallyConnectedSpace (Fin (Fintype.card (Fin n) - Fintype.card S) → ℝ) MS
  let Xset : Set MS := Subtype.val ⁻¹' W
  have hXset_open : IsOpen Xset := hW_open.preimage continuous_subtypeVal
  have _ : LocallyConnectedSpace Xset := hXset_open.locallyConnectedSpace
  let f : Xset → ℝ := fun x ↦ eval x.val.val (Q a)
  have hf_cont : Continuous f :=
    (continuous_eval (Q a)).comp (continuous_subtypeVal.comp continuous_subtypeVal)
  let eX : Xset ≃ₜ (MS ∩ W : Set (Fin n → ℝ)) :=
    { toFun := fun x ↦ ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun y ↦ ⟨⟨y.val, y.property.1⟩, y.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun :=
        (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
  let eZ : (f ⁻¹' {0} : Set Xset) ≃ₜ (MS ∩ W ∩ {x | eval x (Q a) = 0} : Set (Fin n → ℝ)) :=
    { toFun := fun x ↦ ⟨x.val.val.val, ⟨x.val.val.property, x.val.property⟩, x.property⟩
      invFun := fun y ↦ ⟨⟨⟨y.val, y.property.1.1⟩, y.property.1.2⟩, y.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        ((continuous_subtypeVal.comp continuous_subtypeVal).comp
          continuous_subtypeVal).subtype_mk _
      continuous_invFun :=
        ((continuous_subtypeVal.subtype_mk _).subtype_mk _).subtype_mk _ }
  let eU : ((f ⁻¹' {0})ᶜ : Set Xset) ≃ₜ (MS ∩ W ∩ {x | eval x (Q a) ≠ 0} : Set (Fin n → ℝ)) :=
    { toFun := fun x ↦ ⟨x.val.val.val, ⟨x.val.val.property, x.val.property⟩, x.property⟩
      invFun := fun y ↦ ⟨⟨⟨y.val, y.property.1.1⟩, y.property.1.2⟩, y.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        ((continuous_subtypeVal.comp continuous_subtypeVal).comp
          continuous_subtypeVal).subtype_mk _
      continuous_invFun :=
        ((continuous_subtypeVal.subtype_mk _).subtype_mk _).subtype_mk _ }
  have hMS_sa : TauCeti.IsSemialgebraic MS := by
    have hEq : MS = ⋂ i : S, {x : Fin n → ℝ | eval x (Q i.val) = 0} := by
      ext x; simp [MS, qS, TauCeti.mem_affineZeroLocus]
    rw [hEq]
    exact TauCeti.IsSemialgebraic.iInter fun i ↦ TauCeti.isSemialgebraic_eval_eq_zero (Q i.val)
  have hX_fin : Finite (ConnectedComponents Xset) :=
    Finite.of_equiv _ (connectedComponentsEquivOfHomeomorph eX.symm)
      (h := finite_connectedComponents_of_isSemialgebraic (hMS_sa.inter hW_sa))
  have hZ_fin : Finite (ConnectedComponents (f ⁻¹' {0} : Set Xset)) :=
    Finite.of_equiv _ (connectedComponentsEquivOfHomeomorph eZ.symm)
      (h := finite_connectedComponents_of_isSemialgebraic
        ((hMS_sa.inter hW_sa).inter (TauCeti.isSemialgebraic_eval_eq_zero (Q a))))
  have hU_fin : Finite (ConnectedComponents ((f ⁻¹' {0})ᶜ : Set Xset)) :=
    Finite.of_equiv _ (connectedComponentsEquivOfHomeomorph eU.symm)
      (h := finite_connectedComponents_of_isSemialgebraic
        ((hMS_sa.inter hW_sa).inter (TauCeti.isSemialgebraic_eval_ne_zero (Q a))))
  have hcollar : ∀ p : Xset, f p = 0 →
      ∃ V : Set Xset, IsOpen V ∧ p ∈ V ∧
        IsPreconnected (V ∩ {x | 0 < f x}) ∧ IsPreconnected (V ∩ {x | f x < 0}) ∧
        ∀ q ∈ V, f q = 0 →
          q ∈ closure (V ∩ {x | 0 < f x}) ∧ q ∈ closure (V ∩ {x | f x < 0}) := by
    intro p hfp
    let d := Fintype.card (Fin n) - Fintype.card S
    let φ := chartAt (Fin d → ℝ) p.val
    let g : (Fin d → ℝ) → ℝ := fun u ↦ eval (φ.symm u).val (Q a)
    have hp_src : p.val ∈ φ.source := mem_chart_source _ p.val
    have hp_tgt : φ p.val ∈ φ.target := φ.map_source hp_src
    have hφ_inv_contMDiff :
        ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → ℝ) 2 (Subtype.val : MS → Fin n → ℝ) :=
      TauCeti.contMDiff_coe_affineZeroLocus hpS 2
    have hQa_contDiff : ContDiff ℝ 2 (fun z : Fin n → ℝ ↦ eval z (Q a)) := by
      have hfam : ContDiff ℝ 2 (fun z : Fin n → ℝ ↦ fun _ : Unit ↦ eval z (Q a)) :=
        ((TauCeti.analyticOnNhd_eval_family (fun _ : Unit ↦ Q a)).contDiff (n := (2 : ℕ)))
      exact (ContinuousLinearMap.proj (R := ℝ) ()).contDiff.comp hfam
    have hQa_contMDiff :
        ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℝ) 2 (fun y : MS ↦ eval y.val (Q a)) :=
      hQa_contDiff.contMDiff.comp hφ_inv_contMDiff
    have hg_cd : ContDiffAt ℝ 1 g (φ p.val) := by
      have h2 := (contMDiffAt_iff.mp (hQa_contMDiff p.val)).2
      rw [modelWithCornersSelf_coe, Set.range_id] at h2
      exact (h2.contDiffAt Filter.univ_mem).of_le one_le_two
    have hdg_ne : fderiv ℝ g (φ p.val) ≠ 0 := by
      let S' : Finset (Fin m) := insert a S
      let qS' : S' → MvPolynomial (Fin n) ℝ := fun i ↦ Q i.val
      have hp_S' : p.val.val ∈ TauCeti.affineZeroLocus qS' := by
        rw [TauCeti.mem_affineZeroLocus]
        intro ⟨i, hi⟩
        rcases Finset.mem_insert.mp hi with rfl | hiS
        · exact hfp
        · exact (TauCeti.mem_affineZeroLocus.mp p.val.property) ⟨i, hiS⟩
      obtain ⟨w, hw⟩ := hQ S' p.val.val hp_S' (fun i : S' ↦ if i.val = a then 1 else 0)
      have hw_ker : w ∈ LinearMap.ker (TauCeti.jacobiMatrixAt qS p.val.val).mulVecLin := by
        rw [LinearMap.mem_ker]
        ext ⟨i, hiS⟩
        have hi_ne : i ≠ a := fun h ↦ haS (h ▸ hiS)
        simpa [hi_ne, Matrix.mulVec, dotProduct, qS, qS', TauCeti.jacobiMatrixAt_apply] using
          congrFun hw ⟨i, Finset.mem_insert_of_mem hiS⟩
      have hw_a : ∑ j : Fin n, eval p.val.val (pderiv j (Q a)) * w j = 1 := by
        simpa [Matrix.mulVec, dotProduct, qS', TauCeti.jacobiMatrixAt_apply] using
          congrFun hw ⟨a, Finset.mem_insert_self a S⟩
      obtain ⟨v, hv⟩ : w ∈ (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → ℝ)
          (Subtype.val : MS → Fin n → ℝ) p.val).range :=
        (TauCeti.range_mfderiv_coe_affineZeroLocus hpS p.val).symm ▸ hw_ker
      intro hzero
      have hmf_eq : mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℝ) (fun y : MS ↦ eval y.val (Q a)) p.val = 0 := by
        rw [← TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero,
          TauCeti.mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero]
        exact hzero
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℝ)) (I' := 𝓘(ℝ, Fin n → ℝ)) (I'' := 𝓘(ℝ, ℝ))
        p.val (((Q a).hasFDerivAt_eval p.val.val).differentiableAt.mdifferentiableAt)
        ((hφ_inv_contMDiff p.val).mdifferentiableAt two_ne_zero)
      have h1 := congrArg (fun L ↦ NormedSpace.fromTangentSpace (eval p.val.val (Q a)) (L v)) hcomp
      change NormedSpace.fromTangentSpace (eval p.val.val (Q a))
          ((mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℝ) (fun y : MS ↦ eval y.val (Q a)) p.val) v) = _ at h1
      rw [hmf_eq, zero_apply, map_zero, ContinuousLinearMap.comp_apply,
        mfderiv_eq_fderiv, ((Q a).hasFDerivAt_eval p.val.val).fderiv] at h1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply] at h1
      have h2 : NormedSpace.fromTangentSpace p.val.val
          ((mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → ℝ) (Subtype.val : MS → Fin n → ℝ) p.val) v) = w :=
        hv
      rw [h2] at h1
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul] at h1
      exact zero_ne_one (h1.trans hw_a)
    let W_tgt : Set (Fin d → ℝ) := φ.target ∩ φ.symm ⁻¹' Xset
    have hW_tgt_open : IsOpen W_tgt :=
      φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hXset_open
    have hp_in_W_tgt : φ p.val ∈ W_tgt := ⟨hp_tgt, by simp [φ.left_inv hp_src]⟩
    have hga0 : g (φ p.val) = 0 := by simpa [g, φ.left_inv hp_src] using hfp
    obtain ⟨V_tgt, hV_tgt_open, hp_V_tgt, hV_tgt_sub, hV_tgt_pos, hV_tgt_neg, hV_tgt_cl⟩ :=
      exists_collar_of_fderiv_ne_zero hW_tgt_open hp_in_W_tgt hg_cd hga0 hdg_ne
    let V : Set Xset := Subtype.val ⁻¹' (φ.source ∩ φ ⁻¹' V_tgt)
    have hV_open : IsOpen V :=
      (φ.continuousOn.isOpen_inter_preimage φ.open_source hV_tgt_open).preimage
        continuous_subtypeVal
    have hpV : p ∈ V := ⟨hp_src, hp_V_tgt⟩
    let ι : V_tgt → Xset := fun u ↦ ⟨φ.symm u.val, (hV_tgt_sub u.property).2⟩
    have hι_cont : Continuous ι :=
      (φ.continuousOn_symm.comp_continuous continuous_subtypeVal
        fun u ↦ (hV_tgt_sub u.property).1).subtype_mk _
    have h_side_pre : ∀ (P : ℝ → Prop), IsPreconnected (V_tgt ∩ {u | P (g u)}) →
        IsPreconnected (V ∩ {x | P (f x)}) := fun P hP ↦ by
      have himg : V ∩ {x | P (f x)} = ι '' {u : V_tgt | P (g u.val)} := by
        ext x
        constructor
        · rintro ⟨⟨hx_src, hx_V⟩, hxP⟩
          exact ⟨⟨φ x.val, hx_V⟩, by simpa [g, f, φ.left_inv hx_src] using hxP,
            Subtype.ext (φ.left_inv hx_src)⟩
        · rintro ⟨u, huP, rfl⟩
          exact ⟨⟨φ.map_target (hV_tgt_sub u.property).1,
            by change φ (φ.symm u.val) ∈ V_tgt; rw [φ.right_inv
                (hV_tgt_sub u.property).1]; exact u.property⟩, huP⟩
      rw [himg]
      refine IsPreconnected.image ?_ _ hι_cont.continuousOn
      exact (Topology.IsInducing.subtypeVal.isPreconnected_image (s :=
          {u : V_tgt | P (g u.val)})).mp
        (by
          have : Subtype.val '' {u : V_tgt | P (g u.val)} = V_tgt ∩ {u | P (g u)} := by
            ext u; exact ⟨fun ⟨v, hv, h⟩ ↦ h ▸ ⟨v.property, hv⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨u, h1⟩, h2, rfl⟩⟩
          rw [this]; exact hP)
    refine ⟨V, hV_open, hpV, h_side_pre (0 < ·) hV_tgt_pos, h_side_pre (· < 0) hV_tgt_neg,
      fun q hqV hfq ↦ ?_⟩
    have hq_src : q.val ∈ φ.source := hqV.1
    have hq_Vtgt : φ q.val ∈ V_tgt := hqV.2
    have hcl := hV_tgt_cl (φ q.val) hq_Vtgt (by simpa [g, φ.left_inv hq_src] using hfq)
    have hcont_at : ContinuousAt (fun u : Fin d → ℝ ↦ φ.symm u) (φ q.val) :=
      φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds (hV_tgt_sub hq_Vtgt).1)
    have hlift_cl : ∀ (P : ℝ → Prop), φ q.val ∈ closure (V_tgt ∩ {u | P (g u)}) →
        q ∈ closure (V ∩ {x | P (f x)}) := fun P hP ↦ by
      rw [mem_closure_iff]
      intro O hO hqO
      obtain ⟨O_MS, hO_MS_open, hO_eq⟩ := isOpen_induced_iff.mp hO
      have hq_OMS : φ.symm (φ q.val) ∈ O_MS := by
        rw [φ.left_inv hq_src]
        have hq' : q ∈ Subtype.val ⁻¹' O_MS := by rwa [hO_eq]
        exact hq'
      obtain ⟨U_tgt, hU_sub, hU_tgt_open, hq_Utgt⟩ :=
        mem_nhds_iff.mp (hcont_at.preimage_mem_nhds (hO_MS_open.mem_nhds hq_OMS))
      obtain ⟨u, huU, huV, hug⟩ := mem_closure_iff.mp hP U_tgt hU_tgt_open hq_Utgt
      refine ⟨⟨φ.symm u, (hV_tgt_sub huV).2⟩, by rw [← hO_eq]; exact hU_sub huU,
        ⟨⟨φ.map_target (hV_tgt_sub huV).1,
          by change φ (φ.symm u) ∈ V_tgt; rw [φ.right_inv (hV_tgt_sub huV).1]; exact huV⟩, hug⟩⟩
    exact ⟨hlift_cl (0 < ·) hcl.1, hlift_cl (· < 0) hcl.2⟩
  have hmain := card_connectedComponents_compl_le hf_cont hX_fin hZ_fin hU_fin hcollar
  rw [Nat.card_congr (connectedComponentsEquivOfHomeomorph eU),
    Nat.card_congr (connectedComponentsEquivOfHomeomorph eX),
    Nat.card_congr (connectedComponentsEquivOfHomeomorph eZ)] at hmain
  exact hmain

/-- Inductive hypersurface-cutting bound for a polynomial family in general position:
for disjoint `S, T : Finset (Fin m)`, the number of connected components of
`M_S ∩ ⋂_{i ∈ T} {Q i ≠ 0}` is bounded by `∑_{R ⊆ T} b₀(M_{S ∪ R})`. -/
theorem card_components_sdiff_finset_le {n m : ℕ}
    {Q : Fin m → MvPolynomial (Fin n) ℝ} (hQ : IsInGeneralPosition Q) :
    ∀ (T S : Finset (Fin m)), Disjoint S T →
      Nat.card (ConnectedComponents
        ((TauCeti.affineZeroLocus (fun i : S ↦ Q i.val) ∩
          ⋂ i ∈ T, {x : Fin n → ℝ | eval x (Q i) ≠ 0} : Set (Fin n → ℝ)))) ≤
        ∑ R ∈ T.powerset,
          Nat.card (ConnectedComponents
            (TauCeti.affineZeroLocus (fun i : (S ∪ R : Finset (Fin m)) ↦ Q i.val))) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro S _
    simp only [Finset.powerset_empty, Finset.sum_singleton]
    have hset : TauCeti.affineZeroLocus (fun i : S ↦ Q i.val) ∩
        ⋂ i ∈ (∅ : Finset (Fin m)), {x : Fin n → ℝ | eval x (Q i) ≠ 0} =
        TauCeti.affineZeroLocus (fun i : (S ∪ ∅ : Finset (Fin m)) ↦ Q i.val) := by
      ext x; simp [TauCeti.mem_affineZeroLocus]
    rw [hset]
  | @insert a T haT ih =>
    intro S hdisj
    have haS : a ∉ S := fun h ↦ Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self a T)
    have hdisj_ST : Disjoint S T := hdisj.mono_right (Finset.subset_insert a T)
    have hdisj_ins : Disjoint (insert a S) T :=
      Finset.disjoint_insert_left.mpr ⟨haT, hdisj_ST⟩
    let W : Set (Fin n → ℝ) := ⋂ i ∈ T, {x : Fin n → ℝ | eval x (Q i) ≠ 0}
    have hW_open : IsOpen W := isOpen_biInter_finset fun i _ ↦
      isClosed_singleton.isOpen_compl.preimage (continuous_eval (Q i))
    have hW_sa : TauCeti.IsSemialgebraic W :=
      TauCeti.IsSemialgebraic.biInter T.finite_toSet fun i _ ↦
        TauCeti.isSemialgebraic_eval_ne_zero (Q i)
    have hcut := card_components_sdiff_hypersurface_le hQ S a haS W hW_open hW_sa
    have hlhs : TauCeti.affineZeroLocus (fun i : S ↦ Q i.val) ∩
        ⋂ i ∈ insert a T, {x : Fin n → ℝ | eval x (Q i) ≠ 0} =
        TauCeti.affineZeroLocus (fun i : S ↦ Q i.val) ∩ W ∩ {x | eval x (Q a) ≠ 0} := by
      ext x
      simp only [W, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_insert, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hS, hall⟩ ↦ ⟨⟨hS, fun i hi ↦ hall i (Or.inr hi)⟩, hall a (Or.inl rfl)⟩,
        fun ⟨⟨hS, hT⟩, ha⟩ ↦ ⟨hS, fun i hi ↦ hi.elim (fun h ↦ h ▸ ha) (hT i)⟩⟩
    have hcut_Z : TauCeti.affineZeroLocus (fun i : S ↦ Q i.val) ∩ W ∩ {x | eval x (Q a) = 0} =
        TauCeti.affineZeroLocus (fun i : (insert a S : Finset (Fin m)) ↦ Q i.val) ∩ W := by
      ext x
      simp only [Set.mem_inter_iff, TauCeti.mem_affineZeroLocus, Subtype.forall, Finset.mem_insert,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨hS, hW⟩, ha⟩ ↦ ⟨fun i hi ↦ hi.elim (fun h ↦ h ▸ ha) (hS i), hW⟩,
        fun ⟨hins, hW⟩ ↦ ⟨⟨fun i hiS ↦ hins i (Or.inr hiS), hW⟩, hins a (Or.inl rfl)⟩⟩
    rw [hcut_Z] at hcut
    rw [hlhs]
    have h1 := ih S hdisj_ST
    have h2 := ih (insert a S) hdisj_ins
    have hsum_eq : ∑ R ∈ (insert a T).powerset,
          Nat.card (ConnectedComponents
            (TauCeti.affineZeroLocus (fun i : (S ∪ R : Finset (Fin m)) ↦ Q i.val))) =
        ∑ R ∈ T.powerset,
          Nat.card (ConnectedComponents
            (TauCeti.affineZeroLocus (fun i : (S ∪ R : Finset (Fin m)) ↦ Q i.val))) +
        ∑ R ∈ T.powerset,
          Nat.card (ConnectedComponents
            (TauCeti.affineZeroLocus (fun i : (insert a S ∪ R : Finset (Fin m)) ↦ Q i.val))) := by
      rw [Finset.powerset_insert, Finset.sum_union]
      · congr 1
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun R _ ↦ ?_
          have hU : S ∪ insert a R = insert a S ∪ R := by
            rw [Finset.union_insert, Finset.insert_union]
          congr 1
          exact congrArg (fun A : Finset (Fin m) ↦
            ConnectedComponents (TauCeti.affineZeroLocus (fun i : A ↦ Q i.val))) hU
        · intro R₁ hR₁ R₂ hR₂ heq
          have ha1 : a ∉ R₁ := fun h ↦ haT (Finset.mem_powerset.mp hR₁ h)
          have ha2 : a ∉ R₂ := fun h ↦ haT (Finset.mem_powerset.mp hR₂ h)
          have := congrArg (fun A ↦ A.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      · rw [Finset.disjoint_left]
        intro R hR hmem
        obtain ⟨R', -, rfl⟩ := Finset.mem_image.mp hmem
        exact haT (Finset.mem_powerset.mp hR (Finset.mem_insert_self a R'))
    rw [hsum_eq]
    exact hcut.trans (add_le_add h1 h2)

/-- Specialization of `card_components_sdiff_finset_le` to `S = ∅`, `T = Finset.univ`:
for a family `Q : Fin m → MvPolynomial (Fin n) ℝ` in general position, the complement
`⋂ i, {Q i ≠ 0}` has at most `∑_{|S| ≤ n} b₀(M_S)` connected components. -/
private lemma card_components_compl_le_sum_subfamilies {n m : ℕ}
    {Q : Fin m → MvPolynomial (Fin n) ℝ} (hQ : IsInGeneralPosition Q) :
    Nat.card (ConnectedComponents (⋂ i : Fin m, {x : Fin n → ℝ | eval x (Q i) ≠ 0})) ≤
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun S ↦ S.card ≤ n),
        Nat.card (ConnectedComponents (TauCeti.affineZeroLocus (fun i : S ↦ Q i.val))) := by
  have h := card_components_sdiff_finset_le hQ Finset.univ ∅ (Finset.disjoint_empty_left _)
  have hlhs : TauCeti.affineZeroLocus (fun i : (∅ : Finset (Fin m)) ↦ Q i.val) ∩
      ⋂ i ∈ (Finset.univ : Finset (Fin m)), {x : Fin n → ℝ | eval x (Q i) ≠ 0} =
      ⋂ i : Fin m, {x : Fin n → ℝ | eval x (Q i) ≠ 0} := by
    ext x
    simp [TauCeti.mem_affineZeroLocus]
  rw [hlhs] at h
  have hpow : (Finset.univ : Finset (Fin m)).powerset = Finset.univ := by ext S; simp
  rw [hpow] at h
  have hsimp : ∀ S : Finset (Fin m),
      Nat.card (ConnectedComponents
        (TauCeti.affineZeroLocus (fun i : (∅ ∪ S : Finset (Fin m)) ↦ Q i.val))) =
      Nat.card (ConnectedComponents (TauCeti.affineZeroLocus (fun i : S ↦ Q i.val))) := fun S ↦ by
    congr 1
    exact congrArg (fun A : Finset (Fin m) ↦
      ConnectedComponents (TauCeti.affineZeroLocus (fun i : A ↦ Q i.val))) (Finset.empty_union S)
  simp_rw [hsimp] at h
  refine h.trans_eq ?_
  symm
  refine Finset.sum_subset (Finset.filter_subset (fun S : Finset (Fin m) ↦ S.card ≤ n) Finset.univ)
    fun S _ hS_gt ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hS_gt
  have hempty : IsEmpty (TauCeti.affineZeroLocus (fun i : S ↦ Q i.val)) := by
    refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
    have hsurj : Function.Surjective (TauCeti.jacobiMatrixAt (fun i : S ↦ Q i.val) x).mulVecLin :=
      hQ S x hx
    have hle : Module.finrank ℝ (S → ℝ) ≤ Module.finrank ℝ (Fin n → ℝ) :=
      LinearMap.finrank_le_finrank_of_surjective hsurj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin] at hle
    omega
  have _ : IsEmpty (ConnectedComponents (TauCeti.affineZeroLocus (fun i : S ↦ Q i.val))) :=
    ⟨fun C ↦ let ⟨x, _⟩ := ConnectedComponents.surjective_coe C; hempty.false x⟩
  exact Nat.card_eq_zero.mpr (Or.inl ‹_›)

end HypersurfaceCutting

/-! ### 4. Warren's Theorem -/

section Warren

/-- Elementary binomial tail bound: for `1 ≤ n ≤ m`,
`∑_{j = 0}^n C(m, j) ≤ (e * m / n) ^ n`. -/
private lemma sum_choose_le_exp_div {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    (∑ j ∈ Finset.range (n + 1), (m.choose j : ℝ)) ≤
      (Real.exp 1 * (m : ℝ) / (n : ℝ)) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hn_pos (Nat.cast_le.mpr hnm)
  set r : ℝ := (n : ℝ) / (m : ℝ)
  have hr_pos : 0 < r := div_pos hn_pos hm_pos
  have hr_le1 : r ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr hnm)
  have h1 : r ^ n * ∑ j ∈ Finset.range (n + 1), (m.choose j : ℝ) ≤
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * r ^ j := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hnm 1))
        fun j _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr_pos.le j))
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr_pos.le hr_le1 hjn) (Nat.cast_nonneg _)
  have hbinom : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * r ^ j = (r + 1) ^ m := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hexp : (r + 1) ^ m ≤ Real.exp (n : ℝ) := by
    calc (r + 1) ^ m ≤ (Real.exp r) ^ m :=
          pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp r) m
      _ = Real.exp ((m : ℝ) * r) := by rw [← Real.exp_natCast_mul]
      _ = Real.exp (n : ℝ) := by
          congr 1
          simp [r, mul_div_cancel₀ _ hm_pos.ne']
  have hprod : r ^ n * ∑ j ∈ Finset.range (n + 1), (m.choose j : ℝ) ≤ Real.exp 1 ^ n := by
    calc r ^ n * ∑ j ∈ Finset.range (n + 1), (m.choose j : ℝ)
        ≤ Real.exp (n : ℝ) := h1.trans (hbinom ▸ hexp)
      _ = Real.exp 1 ^ n := by rw [← Real.exp_natCast_mul, mul_one]
  have hrn_pos : 0 < r ^ n := pow_pos hr_pos n
  have hdiv : (∑ j ∈ Finset.range (n + 1), (m.choose j : ℝ)) ≤ Real.exp 1 ^ n / r ^ n :=
    (le_div_iff₀' hrn_pos).mpr hprod
  refine hdiv.trans_eq ?_
  rw [← div_pow]
  congr 1
  simp only [r]
  field_simp [hn_pos.ne', hm_pos.ne']

/-- **Warren's exact binomial-sum bound**: for a family `P : Fin m → MvPolynomial (Fin n) ℝ` of
polynomials of total degree at most `d ≥ 1`, the number of strict sign patterns realized by `P`
satisfies
`Nat.card (strictSignPatterns P) ≤ ∑ j ∈ Finset.range (n + 1), m.choose j * d ^ (n + j)`. -/
theorem card_strictSignPatterns_le_sum_choose {n m d : ℕ} (hd : 1 ≤ d)
    (P : Fin m → MvPolynomial (Fin n) ℝ) (hdeg : ∀ i, (P i).totalDegree ≤ d) :
    Nat.card (strictSignPatterns P) ≤
      ∑ j ∈ Finset.range (n + 1), m.choose j * d ^ (n + j) := by
  classical
  obtain ⟨δ, hgp, hcard⟩ := card_strictSignPatterns_le_components_compl P
  let Q : Fin m → MvPolynomial (Fin n) ℝ := fun i ↦ P i - C (δ i)
  have hQ_deg : ∀ i, (Q i).totalDegree ≤ d := fun i ↦
    (totalDegree_sub _ _).trans (max_le (hdeg i) (by simp))
  have hcut := card_components_compl_le_sum_subfamilies hgp
  have hsub : ∀ S : Finset (Fin m), S.card ≤ n →
      Nat.card (ConnectedComponents (TauCeti.affineZeroLocus (fun i : S ↦ Q i.val))) ≤
        d ^ (n + S.card) := by
    intro S _
    let e : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
    let qS : Fin S.card → MvPolynomial (Fin n) ℝ := fun k ↦ Q (e.symm k).val
    have hset : TauCeti.affineZeroLocus (fun i : S ↦ Q i.val) = TauCeti.affineZeroLocus qS := by
      ext x
      simp only [TauCeti.mem_affineZeroLocus, qS]
      exact ⟨fun h k ↦ h (e.symm k), fun h i ↦ by simpa using h (e i)⟩
    have hjac : ∀ x ∈ TauCeti.affineZeroLocus qS,
        Function.Surjective (TauCeti.jacobiMatrixAt qS x).mulVec := by
      intro x hx y
      obtain ⟨v, hv⟩ := hgp S x (hset.symm ▸ hx) (fun i ↦ y (e i))
      refine ⟨v, funext fun k ↦ ?_⟩
      have h1 := congrFun hv (e.symm k)
      simpa [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, qS, Q] using h1
    have hbound := card_connectedComponents_affineZeroLocus_le hd
      (fun k ↦ hQ_deg (e.symm k).val) hjac
    have hcard_eq :
        Nat.card (ConnectedComponents (TauCeti.affineZeroLocus (fun i : S ↦ Q i.val))) =
          Nat.card (ConnectedComponents (TauCeti.affineZeroLocus qS)) :=
      Nat.card_congr (connectedComponentsEquivOfHomeomorph (Homeomorph.setCongr hset))
    rwa [hcard_eq]
  have hsum_le :
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun S ↦ S.card ≤ n),
        Nat.card (ConnectedComponents (TauCeti.affineZeroLocus (fun i : S ↦ Q i.val))) ≤
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun S ↦ S.card ≤ n),
        d ^ (n + S.card) :=
    Finset.sum_le_sum fun S hS ↦ hsub S (Finset.mem_filter.mp hS).2
  have hgroup :
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun S ↦ S.card ≤ n),
        d ^ (n + S.card) =
      ∑ j ∈ Finset.range (n + 1), m.choose j * d ^ (n + j) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
      fun S hS ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hfilt : ((Finset.univ : Finset (Finset (Fin m))).filter (fun S ↦ S.card ≤ n)).filter
        (fun S ↦ S.card = j) = (Finset.univ : Finset (Fin m)).powersetCard j := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hjn, h⟩⟩
    rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]]
    rw [Finset.sum_const, hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  exact hcard.trans (hcut.trans (hsum_le.trans_eq hgroup))

/-- **Warren's Theorem (general degree `d ≥ 1`)**: for `1 ≤ d`, `1 ≤ n`, `n ≤ m`, and
`P : Fin m → MvPolynomial (Fin n) ℝ` with `∀ i, (P i).totalDegree ≤ d`, the number of strict sign
patterns satisfies
`(Nat.card (strictSignPatterns P) : ℝ) ≤ (Real.exp 1 * d ^ 2 * m / n) ^ n`. -/
theorem card_strictSignPatterns_le_warren {n m d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hnm : n ≤ m)
    (P : Fin m → MvPolynomial (Fin n) ℝ) (hdeg : ∀ i, (P i).totalDegree ≤ d) :
    (Nat.card (strictSignPatterns P) : ℝ) ≤
      (Real.exp 1 * (d : ℝ) ^ 2 * (m : ℝ) / (n : ℝ)) ^ n := by
  have h1 : (Nat.card (strictSignPatterns P) : ℝ) ≤
      ∑ j ∈ Finset.range (n + 1), (m.choose j : ℝ) * (d : ℝ) ^ (n + j) := by
    exact_mod_cast card_strictSignPatterns_le_sum_choose hd P hdeg
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have h2 : ∑ j ∈ Finset.range (n + 1), (m.choose j : ℝ) * (d : ℝ) ^ (n + j) ≤
      ((d : ℝ) ^ 2) ^ n * ∑ j ∈ Finset.range (n + 1), (m.choose j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_comm, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd1 (by omega)) (Nat.cast_nonneg _)
  have h3 : ((d : ℝ) ^ 2) ^ n * ∑ j ∈ Finset.range (n + 1), (m.choose j : ℝ) ≤
      ((d : ℝ) ^ 2) ^ n * (Real.exp 1 * (m : ℝ) / (n : ℝ)) ^ n :=
    mul_le_mul_of_nonneg_left (sum_choose_le_exp_div hn hnm) (pow_nonneg (sq_nonneg _) n)
  refine (h1.trans (h2.trans h3)).trans_eq ?_
  rw [← mul_pow]
  congr 1
  ring

/-- `Finset.card` form of Warren's bound for any finite subset of realized strict sign patterns. -/
theorem finset_card_strictSignPatterns_le_warren {n m d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hnm : n ≤ m) (P : Fin m → MvPolynomial (Fin n) ℝ) (hdeg : ∀ i, (P i).totalDegree ≤ d)
    (S : Finset (Fin m → ℤ)) (hS : (S : Set (Fin m → ℤ)) ⊆ strictSignPatterns P) :
    (S.card : ℝ) ≤ (Real.exp 1 * (d : ℝ) ^ 2 * (m : ℝ) / (n : ℝ)) ^ n := by
  have hle : S.card ≤ Nat.card (strictSignPatterns P) := by
    have _ : Finite (strictSignPatterns P) := (strictSignPatterns_finite P).to_subtype
    let f : S → strictSignPatterns P := fun σ ↦ ⟨σ.val, hS σ.property⟩
    have hf : Function.Injective f := fun a b h ↦
      Subtype.ext (congrArg (Subtype.val : strictSignPatterns P → Fin m → ℤ) h)
    have hc := Nat.card_le_card_of_injective f hf
    simpa [Nat.card_eq_fintype_card] using hc
  exact (Nat.cast_le.mpr hle).trans (card_strictSignPatterns_le_warren hd hn hnm P hdeg)

/-- Boolean-valued form of Warren's bound for any degree `d ≥ 1`. -/
theorem card_strictBoolSignPatterns_le_warren {n m d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hnm : n ≤ m) (P : Fin m → MvPolynomial (Fin n) ℝ) (hdeg : ∀ i, (P i).totalDegree ≤ d) :
    (Nat.card (strictBoolSignPatterns P) : ℝ) ≤
      (Real.exp 1 * (d : ℝ) ^ 2 * (m : ℝ) / (n : ℝ)) ^ n := by
  rw [natCard_strictBoolSignPatterns]
  exact card_strictSignPatterns_le_warren hd hn hnm P hdeg

-- Non-vacuity check on `ℝ¹`: `![X 0 - 1, X 0 + 1]` realizes exactly `3` strict sign patterns.
example : Nat.card (strictSignPatterns
    (![X 0 - C (1 : ℝ), X 0 + C (1 : ℝ)] : Fin 2 → MvPolynomial (Fin 1) ℝ)) = 3 := by
  let P : Fin 2 → MvPolynomial (Fin 1) ℝ := ![X 0 - C (1 : ℝ), X 0 + C (1 : ℝ)]
  have hset : strictSignPatterns P =
      ({(![-1, -1] : Fin 2 → ℤ), ![-1, 1], ![1, 1]} : Set (Fin 2 → ℤ)) := by
    ext σ
    simp only [mem_strictSignPatterns_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases h1 : 0 < x 0 - 1
      · right; right; funext i; fin_cases i
        · simp [P, strictSignVector, h1]
        · have h2 : 0 < x 0 + 1 := by linarith
          simp [P, strictSignVector, h2]
      · by_cases h2 : 0 < x 0 + 1
        · right; left; funext i; fin_cases i
          · simp [P, strictSignVector, h1]
          · simp [P, strictSignVector, h2]
        · left; funext i; fin_cases i
          · simp [P, strictSignVector, h1]
          · simp [P, strictSignVector, h2]
    · rintro (rfl | rfl | rfl)
      · refine ⟨fun _ ↦ -2, fun i ↦ by fin_cases i <;> norm_num [P], ?_⟩
        funext i; fin_cases i <;> norm_num [P, strictSignVector]
      · refine ⟨fun _ ↦ 0, fun i ↦ by fin_cases i <;> norm_num [P], ?_⟩
        funext i; fin_cases i <;> norm_num [P, strictSignVector]
      · refine ⟨fun _ ↦ 2, fun i ↦ by fin_cases i <;> norm_num [P], ?_⟩
        funext i; fin_cases i <;> norm_num [P, strictSignVector]
  change Nat.card (strictSignPatterns P) = 3
  rw [hset]
  have hfin : ({(![-1, -1] : Fin 2 → ℤ), ![-1, 1], ![1, 1]} : Set (Fin 2 → ℤ)) =
      (({![-1, -1], ![-1, 1], ![1, 1]} : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) := by
    simp
  rw [hfin, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

end Warren

end PaperLib.MvPolynomial
