module

public import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.ShimuraDimensionCore
public import Mathlib.NumberTheory.ModularForms.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.Zero

import Mathlib.Tactic.LinearCombination
import TauCeti.AlgebraicGeometry.WeilDivisor.FiniteSum
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index

/-!
# Shimura's Dimension Formula for $S_{2k}(\Gamma_0(N))$

Proves Shimura's closed-form dimension formula for the space $S_{2k}(\Gamma_0(N))$ of holomorphic
cusp forms of even weight $2k \ge 2$ on $\Gamma_0(N)$ ($N \ge 1$, $k \ge 1$) under standard Lean
axioms, using the isomorphism $S_{2k}(\Gamma_0(N)) \simeq_{\mathbb{C}} L(D_{2k})$,
`TauCeti.dim_weilDifferentialDivisor` (at $k = 1$), high-degree Riemann--Roch (at $k \ge 2$),
and `PaperLib.ModularCurve.twelve_mul_genus_meromorphicFunction_X0_sub_one`.

## Main results

* `PaperLib.ModularForm.degree_cuspDivisorX0`: degree of the canonical-twist divisor $D_{2k}$ on
  $\mathcal{M}(X_0(N)) / \mathbb{C}$.
* `PaperLib.ModularForm.finrank_cuspForm_gamma0_core`: Shimura's dimension formula for
  $S_{2k}(\Gamma_0(N))$ ($N \ge 1$, $k \ge 1$).
* `PaperLib.ModularForm.finrank_cuspForm_gamma0_eleven_two`,
  `PaperLib.ModularForm.finrank_cuspForm_gamma0_one_twelve`: non-degenerate one-dimensional
  witnesses for $S_2(\Gamma_0(11))$ and $S_{12}(\Gamma_0(1))$.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Springer, 2005.
-/

public noncomputable section

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup MulAction PaperLib.ModularCurve
  Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
  UpperHalfPlane
open scoped MatrixGroups ModularForm PaperLib.ModularCurve

namespace PaperLib.ModularForm

private abbrev gamma0PSL (N : ℕ) : Subgroup PSL(2, ℝ) :=
  (Gamma0 N).map _root_.sl2zToPSL2R

private def cuspPlaceSet (N : ℕ) [NeZero N] :
    Set (TauCeti.Place ℂ (MeromorphicFunction (X0 N))) :=
  Set.range fun C : (gamma0PSL N).CuspOrbit ↦ placeEquivX0 N (.ofCusp C)

private def ell2PlaceSet (N : ℕ) [NeZero N] :
    Set (TauCeti.Place ℂ (MeromorphicFunction (X0 N))) :=
  Set.range fun q : {q : orbitRel.Quotient (gamma0PSL N) ℍ //
      TauCeti.cardStabilizerOnOrbit q = 2} ↦ placeEquivX0 N (.ofQuotient q.val)

private def ell3PlaceSet (N : ℕ) [NeZero N] :
    Set (TauCeti.Place ℂ (MeromorphicFunction (X0 N))) :=
  Set.range fun q : {q : orbitRel.Quotient (gamma0PSL N) ℍ //
      TauCeti.cardStabilizerOnOrbit q = 3} ↦ placeEquivX0 N (.ofQuotient q.val)

private lemma finite_cuspPlaceSet (N : ℕ) [NeZero N] : (cuspPlaceSet N).Finite :=
  Set.finite_range _

private lemma finite_ell2PlaceSet (N : ℕ) [NeZero N] : (ell2PlaceSet N).Finite := by
  have hfin : Finite {q : orbitRel.Quotient (gamma0PSL N) ℍ //
      TauCeti.cardStabilizerOnOrbit q = 2} :=
    Finite.of_equiv _ (TauCeti.gamma0OrderTwoEllipticEquiv N)
  exact Set.finite_range _

private lemma finite_ell3PlaceSet (N : ℕ) [NeZero N] : (ell3PlaceSet N).Finite := by
  have hfin : Finite {q : orbitRel.Quotient (gamma0PSL N) ℍ //
      TauCeti.cardStabilizerOnOrbit q = 3} :=
    Finite.of_equiv _ (TauCeti.gamma0OrderThreeEllipticEquiv N)
  exact Set.finite_range _

private def cuspPlaceDiv (N : ℕ) [NeZero N] :
    TauCeti.Divisor ℂ (MeromorphicFunction (X0 N)) :=
  WeilDivisor.ofFinset (finite_cuspPlaceSet N).toFinset

private def ell2PlaceDiv (N : ℕ) [NeZero N] :
    TauCeti.Divisor ℂ (MeromorphicFunction (X0 N)) :=
  WeilDivisor.ofFinset (finite_ell2PlaceSet N).toFinset

private def ell3PlaceDiv (N : ℕ) [NeZero N] :
    TauCeti.Divisor ℂ (MeromorphicFunction (X0 N)) :=
  WeilDivisor.ofFinset (finite_ell3PlaceSet N).toFinset

private lemma cuspPlaceMap_injective (N : ℕ) [NeZero N] :
    Function.Injective (fun C : (gamma0PSL N).CuspOrbit ↦ placeEquivX0 N (.ofCusp C)) :=
  fun _ _ h ↦ by
    have h1 := (placeEquivX0 N).injective h
    cases h1
    rfl

private lemma ell2PlaceMap_injective (N : ℕ) [NeZero N] :
    Function.Injective (fun q : {q : orbitRel.Quotient (gamma0PSL N) ℍ //
        TauCeti.cardStabilizerOnOrbit q = 2} ↦ placeEquivX0 N (.ofQuotient q.val)) :=
  fun _ _ h ↦ Subtype.ext (ofQuotient_injective ((placeEquivX0 N).injective h))

private lemma ell3PlaceMap_injective (N : ℕ) [NeZero N] :
    Function.Injective (fun q : {q : orbitRel.Quotient (gamma0PSL N) ℍ //
        TauCeti.cardStabilizerOnOrbit q = 3} ↦ placeEquivX0 N (.ofQuotient q.val)) :=
  fun _ _ h ↦ Subtype.ext (ofQuotient_injective ((placeEquivX0 N).injective h))

private lemma cuspDivisorX0_eq (N k : ℕ) [NeZero N] :
    cuspDivisorX0 N k =
      (k : ℤ) • cuspDivisorX0 N 1 +
        ((k : ℤ) - 1) • cuspPlaceDiv N +
        ((k / 2 : ℕ) : ℤ) • ell2PlaceDiv N +
        ((2 * k / 3 : ℕ) : ℤ) • ell3PlaceDiv N := by
  classical
  apply WeilDivisor.ext
  intro P
  obtain ⟨x, rfl⟩ := (placeEquivX0 N).surjective P
  simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, cuspPlaceDiv, ell2PlaceDiv,
    ell3PlaceDiv, WeilDivisor.coeff_ofFinset]
  cases x with
  | ofCusp C =>
    have h1 : placeEquivX0 N (.ofCusp C) ∈ (finite_cuspPlaceSet N).toFinset :=
      (finite_cuspPlaceSet N).mem_toFinset.mpr ⟨C, rfl⟩
    have h2 : placeEquivX0 N (.ofCusp C) ∉ (finite_ell2PlaceSet N).toFinset := by
      rw [(finite_ell2PlaceSet N).mem_toFinset]
      rintro ⟨q, hq⟩
      have h' := (placeEquivX0 N).injective hq
      cases h'
    have h3 : placeEquivX0 N (.ofCusp C) ∉ (finite_ell3PlaceSet N).toFinset := by
      rw [(finite_ell3PlaceSet N).mem_toFinset]
      rintro ⟨q, hq⟩
      have h' := (placeEquivX0 N).injective hq
      cases h'
    rw [coeff_cuspDivisorX0_ofCusp, coeff_cuspDivisorX0_ofCusp,
      ite_eq_left_iff.mpr fun h ↦ (h h1).elim,
      ite_eq_right_iff.mpr fun h ↦ (h2 h).elim,
      ite_eq_right_iff.mpr fun h ↦ (h3 h).elim]
    push_cast
    ring
  | ofQuotient q =>
    induction q using Quotient.inductionOn with
    | h z =>
      have h1 : placeEquivX0 N (.ofQuotient (Quotient.mk'' z)) ∉
          (finite_cuspPlaceSet N).toFinset := by
        rw [(finite_cuspPlaceSet N).mem_toFinset]
        rintro ⟨C, hC⟩
        have h' := (placeEquivX0 N).injective hC
        cases h'
      have h2 : placeEquivX0 N (.ofQuotient (Quotient.mk'' z)) ∈
          (finite_ell2PlaceSet N).toFinset ↔ Nat.card (stabilizer (gamma0PSL N) z) = 2 := by
        rw [(finite_ell2PlaceSet N).mem_toFinset]
        constructor
        · rintro ⟨⟨q', hq'⟩, hqq⟩
          have hqeq : q' = Quotient.mk'' z := ofQuotient_injective ((placeEquivX0 N).injective hqq)
          rw [← cardStabilizerOnOrbit_mk, ← hqeq]
          exact hq'
        · intro hz
          refine ⟨⟨Quotient.mk'' z, ?_⟩, rfl⟩
          rwa [cardStabilizerOnOrbit_mk]
      have h3 : placeEquivX0 N (.ofQuotient (Quotient.mk'' z)) ∈
          (finite_ell3PlaceSet N).toFinset ↔ Nat.card (stabilizer (gamma0PSL N) z) = 3 := by
        rw [(finite_ell3PlaceSet N).mem_toFinset]
        constructor
        · rintro ⟨⟨q', hq'⟩, hqq⟩
          have hqeq : q' = Quotient.mk'' z := ofQuotient_injective ((placeEquivX0 N).injective hqq)
          rw [← cardStabilizerOnOrbit_mk, ← hqeq]
          exact hq'
        · intro hz
          refine ⟨⟨Quotient.mk'' z, ?_⟩, rfl⟩
          rwa [cardStabilizerOnOrbit_mk]
      rw [coeff_cuspDivisorX0_ofQuotient, coeff_cuspDivisorX0_ofQuotient,
        ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
        ite_congr (propext h2) (fun _ ↦ rfl) (fun _ ↦ rfl),
        ite_congr (propext h3) (fun _ ↦ rfl) (fun _ ↦ rfl)]
      split_ifs <;> norm_num

private lemma degree_ofFinset_eq_card {N : ℕ} [NeZero N] {α : Type*} (hα : Finite α)
    {f : α → TauCeti.Place ℂ (MeromorphicFunction (X0 N))}
    (hf : Function.Injective f) {S : Set (TauCeti.Place ℂ (MeromorphicFunction (X0 N)))}
    (hfin : S.Finite) (hS : S = Set.range f) :
    TauCeti.Divisor.degree (WeilDivisor.ofFinset hfin.toFinset) = (Nat.card α : ℤ) := by
  classical
  let _ := hα
  let _ := Fintype.ofFinite α
  have hcard : hfin.toFinset.card = Fintype.card α := by
    rw [← Finset.card_univ, ← Finset.card_image_of_injective Finset.univ hf]
    congr 1
    ext y
    simp [hS]
  rw [TauCeti.Divisor.degree_eq_weilDivisorDegree_of_isAlgClosed (isFunctionField_X0 N),
    WeilDivisor.degree_ofFinset, hcard, Nat.card_eq_fintype_card]

/-- Degree of the canonical-twist divisor `cuspDivisorX0 N k` on
$\mathcal{M}(X_0(N)) / \mathbb{C}$. -/
theorem degree_cuspDivisorX0 (N k : ℕ) [NeZero N] :
    TauCeti.Divisor.degree (cuspDivisorX0 N k) =
      (k : ℤ) * (2 * (TauCeti.genus ℂ (MeromorphicFunction (X0 N)) : ℤ) - 2) +
        ((k : ℤ) - 1) *
          (Nat.card ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R).CuspOrbit : ℤ) +
        ((k / 2 : ℕ) : ℤ) *
          (Nat.card {q : MulAction.orbitRel.Quotient
              ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
            TauCeti.cardStabilizerOnOrbit q = 2} : ℤ) +
        ((2 * k / 3 : ℕ) : ℤ) *
          (Nat.card {q : MulAction.orbitRel.Quotient
              ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
            TauCeti.cardStabilizerOnOrbit q = 3} : ℤ) := by
  rw [cuspDivisorX0_eq N k]
  simp only [TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul]
  rw [cuspDivisorX0_one N,
    TauCeti.degree_weilDifferentialDivisor (isFunctionField_X0 N) (isIntegrallyClosedIn_X0 N) _ _,
    cuspPlaceDiv, degree_ofFinset_eq_card inferInstance (cuspPlaceMap_injective N)
      (finite_cuspPlaceSet N) rfl,
    ell2PlaceDiv,
      degree_ofFinset_eq_card (Finite.of_equiv _ (TauCeti.gamma0OrderTwoEllipticEquiv N))
      (ell2PlaceMap_injective N) (finite_ell2PlaceSet N) rfl,
    ell3PlaceDiv, degree_ofFinset_eq_card
      (Finite.of_equiv _ (TauCeti.gamma0OrderThreeEllipticEquiv N))
      (ell3PlaceMap_injective N) (finite_ell3PlaceSet N) rfl]

private lemma twelve_mul_genus_sub_one_eq_cards (N : ℕ) [NeZero N] :
    12 * ((TauCeti.genus ℂ (MeromorphicFunction (X0 N)) : ℤ) - 1) =
      ((Gamma0 N).index : ℤ) -
        3 * (Nat.card {q : orbitRel.Quotient (gamma0PSL N) ℍ //
          TauCeti.cardStabilizerOnOrbit q = 2} : ℤ) -
        4 * (Nat.card {q : orbitRel.Quotient (gamma0PSL N) ℍ //
          TauCeti.cardStabilizerOnOrbit q = 3} : ℤ) -
        6 * (Nat.card (gamma0PSL N).CuspOrbit : ℤ) := by
  rw [TauCeti.card_orderTwoElliptic_Gamma0, TauCeti.card_orderThreeElliptic_Gamma0,
    TauCeti.card_cuspOrbit_Gamma0, Nat.cast_sum]
  exact twelve_mul_genus_meromorphicFunction_X0_sub_one N

private lemma two_mul_genus_sub_one_le_degree_cuspDivisorX0 (N k : ℕ) [NeZero N] (hk : 2 ≤ k) :
    2 * (TauCeti.genus ℂ (MeromorphicFunction (X0 N)) : ℤ) - 1 ≤
      TauCeti.Divisor.degree (cuspDivisorX0 N k) := by
  have hdeg := degree_cuspDivisorX0 N k
  have h12 := twelve_mul_genus_sub_one_eq_cards N
  have hidx_pos : (1 : ℤ) ≤ ((Gamma0 N).index : ℤ) := by
    exact_mod_cast Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hk_pos : (1 : ℤ) ≤ (k : ℤ) - 1 := by omega
  have hterm1 : (1 : ℤ) ≤ ((k : ℤ) - 1) * ((Gamma0 N).index : ℤ) :=
    one_le_mul_of_one_le_of_one_le hk_pos hidx_pos
  have hk2 : 3 * ((k : ℤ) - 1) ≤ 6 * ((k / 2 : ℕ) : ℤ) := by omega
  have hk3 : 4 * ((k : ℤ) - 1) ≤ 6 * ((2 * k / 3 : ℕ) : ℤ) := by omega
  have hterm2 : (0 : ℤ) ≤
      (6 * ((k / 2 : ℕ) : ℤ) - 3 * ((k : ℤ) - 1)) *
        (Nat.card {q : orbitRel.Quotient (gamma0PSL N) ℍ //
          TauCeti.cardStabilizerOnOrbit q = 2} : ℤ) :=
    mul_nonneg (sub_nonneg.mpr hk2) (Int.natCast_nonneg _)
  have hterm3 : (0 : ℤ) ≤
      (6 * ((2 * k / 3 : ℕ) : ℤ) - 4 * ((k : ℤ) - 1)) *
        (Nat.card {q : orbitRel.Quotient (gamma0PSL N) ℍ //
          TauCeti.cardStabilizerOnOrbit q = 3} : ℤ) :=
    mul_nonneg (sub_nonneg.mpr hk3) (Int.natCast_nonneg _)
  have h6 : 6 * (TauCeti.Divisor.degree (cuspDivisorX0 N k) -
      (2 * (TauCeti.genus ℂ (MeromorphicFunction (X0 N)) : ℤ) - 2)) =
      ((k : ℤ) - 1) * ((Gamma0 N).index : ℤ) +
        (6 * ((k / 2 : ℕ) : ℤ) - 3 * ((k : ℤ) - 1)) *
          (Nat.card {q : orbitRel.Quotient (gamma0PSL N) ℍ //
            TauCeti.cardStabilizerOnOrbit q = 2} : ℤ) +
        (6 * ((2 * k / 3 : ℕ) : ℤ) - 4 * ((k : ℤ) - 1)) *
          (Nat.card {q : orbitRel.Quotient (gamma0PSL N) ℍ //
            TauCeti.cardStabilizerOnOrbit q = 3} : ℤ) := by
    linear_combination 6 * hdeg + ((k : ℤ) - 1) * h12
  omega

/-- **Shimura's Cusp-Form Dimension Formula** for $S_{2k}(\Gamma_0(N))$ ($N \ge 1$, $k \ge 1$)
proved under standard Lean axioms via `cuspFormEquivRiemannRochSpace` and Riemann--Roch on
$\mathcal{M}(X_0(N)) / \mathbb{C}$. -/
theorem finrank_cuspForm_gamma0_core (N k : ℕ) [NeZero N] (hk : 1 ≤ k) :
    ((Module.finrank ℂ
        (CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
          (2 * (k : ℤ))) : ℕ) : ℚ) =
      ((2 * (k : ℚ) - 1) / 12) * ((CongruenceSubgroup.Gamma0 N).index : ℚ) -
        (1 / 2 : ℚ) *
          (Nat.card ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R).CuspOrbit : ℚ) +
        (((2 * k / 4 : ℕ) : ℚ) - (2 * (k : ℚ) - 1) / 4) *
          (Nat.card {q : MulAction.orbitRel.Quotient
              ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
            TauCeti.cardStabilizerOnOrbit q = 2} : ℚ) +
        (((2 * k / 3 : ℕ) : ℚ) - (2 * (k : ℚ) - 1) / 3) *
          (Nat.card {q : MulAction.orbitRel.Quotient
              ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) ℍ //
            TauCeti.cardStabilizerOnOrbit q = 3} : ℚ) +
        (if k = 1 then 1 else 0) := by
  have hfin :
      Module.finrank ℂ
          (CuspForm ((Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) (2 * (k : ℤ))) =
        TauCeti.Divisor.dim (cuspDivisorX0 N k) := by
    rw [TauCeti.Divisor.dim_def]
    exact (cuspFormEquivRiemannRochSpace N k).finrank_eq
  have h12q :
      12 * ((TauCeti.genus ℂ (MeromorphicFunction (X0 N)) : ℚ) - 1) =
        ((Gamma0 N).index : ℚ) -
          3 * (Nat.card {q : orbitRel.Quotient (gamma0PSL N) ℍ //
            TauCeti.cardStabilizerOnOrbit q = 2} : ℚ) -
          4 * (Nat.card {q : orbitRel.Quotient (gamma0PSL N) ℍ //
            TauCeti.cardStabilizerOnOrbit q = 3} : ℚ) -
          6 * (Nat.card (gamma0PSL N).CuspOrbit : ℚ) := by
    have h := congrArg (Int.cast (R := ℚ)) (twelve_mul_genus_sub_one_eq_cards N)
    push_cast at h
    exact h
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hdim1 :
        TauCeti.Divisor.dim (cuspDivisorX0 N 1) =
          TauCeti.genus ℂ (MeromorphicFunction (X0 N)) := by
      rw [cuspDivisorX0_one N]
      exact TauCeti.dim_weilDifferentialDivisor (isFunctionField_X0 N)
        (isIntegrallyClosedIn_X0 N) _ _
    have hdimq :
        ((Module.finrank ℂ
            (CuspForm ((Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
              (2 * ((1 : ℕ) : ℤ))) : ℕ) : ℚ) =
          (TauCeti.genus ℂ (MeromorphicFunction (X0 N)) : ℚ) := by
      exact_mod_cast hfin.trans hdim1
    rw [hdimq]
    simp only [Nat.cast_one, ↓reduceIte]
    norm_num [show (2 * 1 / 4 : ℕ) = 0 from rfl, show (2 * 1 / 3 : ℕ) = 0 from rfl]
    linear_combination (1 / 12 : ℚ) * h12q
  · have hhigh := two_mul_genus_sub_one_le_degree_cuspDivisorX0 N k hk2
    have hrr :=
      TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
        (isFunctionField_X0 N) (isIntegrallyClosedIn_X0 N) hhigh
    have hdim_int :
        (Module.finrank ℂ
            (CuspForm ((Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
              (2 * (k : ℤ))) : ℤ) =
          TauCeti.Divisor.degree (cuspDivisorX0 N k) + 1 -
            (TauCeti.genus ℂ (MeromorphicFunction (X0 N)) : ℤ) := by
      exact_mod_cast (congrArg (Nat.cast (R := ℤ)) hfin).trans hrr
    have hdim_q :
        ((Module.finrank ℂ
            (CuspForm ((Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
              (2 * (k : ℤ))) : ℕ) : ℚ) =
          (TauCeti.Divisor.degree (cuspDivisorX0 N k) : ℚ) + 1 -
            (TauCeti.genus ℂ (MeromorphicFunction (X0 N)) : ℚ) := by
      have h := congrArg (Int.cast (R := ℚ)) hdim_int
      push_cast at h
      exact h
    have hdeg_q :
        (TauCeti.Divisor.degree (cuspDivisorX0 N k) : ℚ) =
          (k : ℚ) * (2 * (TauCeti.genus ℂ (MeromorphicFunction (X0 N)) : ℚ) - 2) +
            ((k : ℚ) - 1) * (Nat.card (gamma0PSL N).CuspOrbit : ℚ) +
            ((k / 2 : ℕ) : ℚ) *
              (Nat.card {q : orbitRel.Quotient (gamma0PSL N) ℍ //
                TauCeti.cardStabilizerOnOrbit q = 2} : ℚ) +
            ((2 * k / 3 : ℕ) : ℚ) *
              (Nat.card {q : orbitRel.Quotient (gamma0PSL N) ℍ //
                TauCeti.cardStabilizerOnOrbit q = 3} : ℚ) := by
      have h := congrArg (Int.cast (R := ℚ)) (degree_cuspDivisorX0 N k)
      push_cast at h
      exact h
    have h24 : 2 * k / 4 = k / 2 := by omega
    have hk1 : k ≠ 1 := by omega
    rw [hdim_q, hdeg_q, h24, ite_eq_right_iff.mpr fun h ↦ (hk1 h).elim]
    linear_combination ((2 * (k : ℚ) - 1) / 12) * h12q

/-- Non-degenerate level-$11$ weight-$2$ witness: $\dim_{\mathbb{C}} S_2(\Gamma_0(11)) = 1$. -/
theorem finrank_cuspForm_gamma0_eleven_two :
    Module.finrank ℂ
        (CuspForm ((CongruenceSubgroup.Gamma0 11).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) =
      1 := by
  have hp11 : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hform := finrank_cuspForm_gamma0_core 11 1 (le_refl 1)
  have hidx : (Gamma0 11).index = 12 := by
    simpa using Gamma0_prime_index 11 hp11.out
  have hcusp : Nat.card (gamma0PSL 11).CuspOrbit = 2 :=
    TauCeti.card_cuspOrbit_Gamma0_of_prime
  have hell2 :
      Nat.card {q : orbitRel.Quotient (gamma0PSL 11) ℍ //
        TauCeti.cardStabilizerOnOrbit q = 2} = 0 := by
    rw [TauCeti.card_orderTwoElliptic_Gamma0 11, Nat.card_eq_fintype_card]
    decide
  have hell3 :
      Nat.card {q : orbitRel.Quotient (gamma0PSL 11) ℍ //
        TauCeti.cardStabilizerOnOrbit q = 3} = 0 := by
    rw [TauCeti.card_orderThreeElliptic_Gamma0 11, Nat.card_eq_fintype_card]
    decide
  change ((Module.finrank ℂ
      (CuspForm ((Gamma0 11).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) : ℕ) : ℚ) = _ at hform
  rw [hidx, hcusp, hell2, hell3] at hform
  norm_num at hform
  exact_mod_cast hform

/-- Non-degenerate level-$1$ weight-$12$ witness ($k = 6 \ge 2$):
$\dim_{\mathbb{C}} S_{12}(\Gamma_0(1)) = 1$. -/
theorem finrank_cuspForm_gamma0_one_twelve :
    Module.finrank ℂ
        (CuspForm ((CongruenceSubgroup.Gamma0 1).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 12) =
      1 := by
  have hform := finrank_cuspForm_gamma0_core 1 6 (by decide)
  have hidx : (Gamma0 1).index = 1 := by
    rw [Gamma0_one_top, Subgroup.index_top]
  have hcusp : Nat.card (gamma0PSL 1).CuspOrbit = 1 := by
    rw [TauCeti.card_cuspOrbit_Gamma0]
    decide
  have hell2 :
      Nat.card {q : orbitRel.Quotient (gamma0PSL 1) ℍ //
        TauCeti.cardStabilizerOnOrbit q = 2} = 1 := by
    rw [TauCeti.card_orderTwoElliptic_Gamma0 1, Nat.card_eq_fintype_card]
    decide
  have hell3 :
      Nat.card {q : orbitRel.Quotient (gamma0PSL 1) ℍ //
        TauCeti.cardStabilizerOnOrbit q = 3} = 1 := by
    rw [TauCeti.card_orderThreeElliptic_Gamma0 1, Nat.card_eq_fintype_card]
    decide
  change ((Module.finrank ℂ
      (CuspForm ((Gamma0 1).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 12) : ℕ) : ℚ) = _ at hform
  rw [hidx, hcusp, hell2, hell3] at hform
  norm_num at hform
  exact_mod_cast hform

end PaperLib.ModularForm
