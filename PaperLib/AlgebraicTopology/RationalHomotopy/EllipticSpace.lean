module

public import PaperLib.AlgebraicTopology.Homotopy.SimpleSpace.Basic
public import PaperLib.AlgebraicTopology.RationalHomotopy.PoincareSeries
public import PaperLib.AlgebraicTopology.RationalHomotopy.Rationalization.FieldEquiv

import PaperLib.AlgebraicTopology.RationalHomotopy.Rationalization.Basic
import PaperLib.AlgebraicTopology.RationalHomotopy.Rationalization.Hurewicz
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.Topology.Homotopy.HomotopyGroup.Product

/-!
# Rational Homotopy Invariants, Rationally Elliptic Spaces, and the Hilali Conjecture

Topological rational homotopy invariants of spaces `X : Type`: homotopical Betti numbers
`dim_ℚ (π_n(X) ⊗ ℚ)` (`π₁` abelianized), finite rational homology/homotopy predicates, rationally
elliptic spaces (path-connected, homotopy-simple, with finite rational homology and finite
rational homotopy), Poincaré and homotopical Poincaré polynomials, total Betti numbers, rational
and homotopical Euler characteristics, weak-homotopy invariance, product/power formulas,
contractible evaluations, positive/negative witnesses, and the canonical open `HilaliConjecture`.

## Main definitions

* `PaperLib.AlgebraicTopology.RationalHomotopy.homotopicalBettiNumber`: degreewise rational
  homotopy dimension.
* `PaperLib.AlgebraicTopology.RationalHomotopy.HasFiniteRationalHomology`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.HasFiniteRationalHomotopy`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.IsRationallyElliptic`: rational finiteness
  predicates and rational ellipticity.
* `PaperLib.AlgebraicTopology.RationalHomotopy.poincarePoly`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.homotopicalPoincarePoly`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.totalRationalBetti`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.totalHomotopicalBetti`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.rationalEulerChar`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.homotopicalEulerChar`: global rational invariants.
* `PaperLib.AlgebraicTopology.RationalHomotopy.HilaliConjectureFor`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.StrictHilaliConjectureFor`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.HilaliConjecture`: open Hilali conjecture
  predicates.

## Main results

* `PaperLib.AlgebraicTopology.RationalHomotopy.homotopicalBettiNumber_one_eq_bettiNumber`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.homotopicalBettiNumber_pi`: Hurewicz degree-`1`
  agreement and binary/finite product additivity.
* `PaperLib.AlgebraicTopology.RationalHomotopy.IsRationallyElliptic.comm_fundamentalGroup`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.IsRationallyElliptic.pi`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.poincarePoly_pi`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.homotopicalPoincarePoly_pi`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.rationalEulerChar_pi`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.homotopicalEulerChar_pi`: abelian fundamental group,
  weak-homotopy invariance, product/power formulas, contractible evaluations, and positive/negative
  witnesses.
* `PaperLib.AlgebraicTopology.RationalHomotopy.hilaliConjecture_homotopyRatio_mem_Icc`:
  conditional `[0, 1]` containment of the homotopical-to-homological Betti ratio.

## References

* Y. Félix, S. Halperin, and J.-C. Thomas, *Rational Homotopy Theory*, Graduate Texts in
  Mathematics, vol. 205, Springer-Verlag, New York, 2001, Chapter 32,
  `DOI: 10.1007/978-1-4613-0105-9`, `ISBN: 978-0-387-95068-6`.
* M. R. Hilali and M. I. Mamouni, *A lower bound of cohomologic dimension for an elliptic space*,
  Topology Appl. **156** (2008), no. 2, 274–283, `DOI: 10.1016/j.topol.2008.07.011`.
* M. Amann, *A note on the Hilali conjecture*, Forum Math. **29** (2017), no. 2, 251–257,
  `DOI: 10.1515/forum-2015-0078`.

## Tags

rational homotopy, elliptic space, Poincaré polynomial, Euler characteristic, Hilali conjecture
-/

public section
noncomputable section
open CategoryTheory AlgebraicTopology
open scoped DirectSum TensorProduct Topology

namespace PaperLib.AlgebraicTopology.RationalHomotopy
open TauCeti
section PrivateHelpers
private def additiveProdAddEquiv (G H : Type*) [Mul G] [Mul H] :
    Additive (G × H) ≃+ Additive G × Additive H :=
  { toFun := fun z ↦ (Additive.ofMul z.toMul.1, Additive.ofMul z.toMul.2)
    invFun := fun z ↦ Additive.ofMul (z.1.toMul, z.2.toMul)
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

private def piOptionHomeomorph {α : Type} (Z : Option α → Type) [∀ i, TopologicalSpace (Z i)] :
    (∀ i : Option α, Z i) ≃ₜ Z none × (∀ i : α, Z (some i)) where
  toEquiv := Equiv.piOptionEquivProd
  continuous_toFun :=
    (continuous_apply none).prodMk (continuous_pi fun i ↦ continuous_apply (some i))
  continuous_invFun := continuous_pi fun i ↦
    Option.casesOn i continuous_fst fun a ↦ (continuous_apply a).comp continuous_snd

private theorem piInduction {P : ∀ (X : Type) [TopologicalSpace X], Prop}
    (hequiv : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y],
      ContinuousMap.HomotopyEquiv X Y → P X → P Y)
    (hempty : ∀ (Z : PEmpty → Type) [∀ i, TopologicalSpace (Z i)], P (∀ i, Z i))
    (hprod : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y], P X → P Y → P (X × Y))
    {ι : Type} [Finite ι] (Z : ι → Type) [∀ i, TopologicalSpace (Z i)]
    (hZ : ∀ i, P (Z i)) : P (∀ i, Z i) := by
  have := Fintype.ofFinite ι
  exact Fintype.induction_empty_option (P := fun β _ ↦
    ∀ (W : β → Type) [∀ i, TopologicalSpace (W i)], (∀ i, P (W i)) → P (∀ i, W i))
    (fun β γ _ e ih W _ hW ↦ hequiv (Homeomorph.piCongrLeft (Y := W) e).toHomotopyEquiv
      (ih (fun i ↦ W (e i)) fun i ↦ hW (e i))) (fun W _ _ ↦ hempty W)
    (fun β _ ih W _ hW ↦ hequiv (piOptionHomeomorph W).symm.toHomotopyEquiv
      (hprod (hW none) (ih (fun i ↦ W (some i)) fun i ↦ hW (some i)))) ι Z hZ

private theorem subsingleton_additive_abelianization {G : Type*} [Group G] [Subsingleton G] :
    Subsingleton (Additive (Group.Abelianization G)) := by
  refine Additive.toMul.subsingleton_congr.mpr ⟨fun a b ↦ ?_⟩
  obtain ⟨g, hg⟩ := Group.Abelianization.exists_eq_ofMul_of (Additive.ofMul a)
  obtain ⟨h, hh⟩ := Group.Abelianization.exists_eq_ofMul_of (Additive.ofMul b)
  exact (congrArg Additive.toMul hg).trans
    ((congrArg Group.Abelianization.of (Subsingleton.elim g h)).trans
      (congrArg Additive.toMul hh).symm)

private theorem finite_support_of_exists_bound {b : ℕ → ℕ} (hb : ∃ N : ℕ, ∀ n > N, b n = 0) :
    (Function.support b).Finite := by
  obtain ⟨N, hN⟩ := hb; refine (Finset.range (N + 1)).finite_toSet.subset fun n hn ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]; by_contra! hle; exact hn (hN n (by omega))

private theorem exists_bound_of_finite_support {b : ℕ → ℕ} (hb : (Function.support b).Finite) :
    ∃ N : ℕ, ∀ n > N, b n = 0 := ⟨hb.toFinset.sup id, fun _ hn ↦ by
  by_contra hne; exact not_le_of_gt hn (Finset.le_sup (f := id) (hb.mem_toFinset.mpr hne))⟩

private theorem finsum_monomial_eq_sum_range {b : ℕ → ℕ} {N : ℕ} (hN : ∀ n > N, b n = 0) :
    (∑ᶠ n : ℕ, Polynomial.monomial n (b n : ℤ)) =
      ∑ n ∈ Finset.range (N + 1), Polynomial.monomial n (b n : ℤ) :=
  finsum_eq_sum_of_support_subset _ fun n hn ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra! hle; exact hn (by simp [hN n (by omega)])

private theorem finsum_nat_eq_sum_range {b : ℕ → ℕ} {N : ℕ} (hN : ∀ n > N, b n = 0) :
    (∑ᶠ n : ℕ, b n) = ∑ n ∈ Finset.range (N + 1), b n :=
  finsum_eq_sum_of_support_subset _ fun n hn ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra! hle; exact hn (hN n (by omega))

private theorem coeff_finsum_monomial {b : ℕ → ℕ} (hb : (Function.support b).Finite) (n : ℕ) :
    (∑ᶠ k : ℕ, Polynomial.monomial k (b k : ℤ)).coeff n = (b n : ℤ) := by
  obtain ⟨N, hN⟩ := exists_bound_of_finite_support hb
  rw [finsum_monomial_eq_sum_range hN, Polynomial.finsetSum_coeff]
  by_cases hn : n < N + 1
  · exact (Finset.sum_eq_single n (fun k _ hkn ↦ Polynomial.coeff_monomial_of_ne _ hkn.symm)
      fun hn' ↦ absurd (Finset.mem_range.mpr hn) hn').trans (by simp)
  · rw [hN n (by omega), Nat.cast_zero]; exact Finset.sum_eq_zero fun k hk ↦
      Polynomial.coeff_monomial_of_ne (b k : ℤ) (by have := Finset.mem_range.mp hk; omega)

private theorem eval_one_finsum_monomial {b : ℕ → ℕ} (hb : (Function.support b).Finite) :
    (∑ᶠ k : ℕ, Polynomial.monomial k (b k : ℤ)).eval 1 = (((∑ᶠ k : ℕ, b k) : ℕ) : ℤ) := by
  obtain ⟨N, hN⟩ := exists_bound_of_finite_support hb
  rw [finsum_monomial_eq_sum_range hN, finsum_nat_eq_sum_range hN,
    Polynomial.eval_finsetSum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

private def piOneRatTensorEquivOfPath {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (x y : X) : (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup X x))) ≃ₗ[ℚ]
      (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup X y))) :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x
    y).abelianizationCongr.toAdditive.ratTensorEquiv

private theorem nonempty_piHigherRatTensorEquivOfPath {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] (x y : X) (m : ℕ) :
    Nonempty ((ℚ ⊗[ℤ] Additive (π_ (m + 2) X x)) ≃ₗ[ℚ] (ℚ ⊗[ℤ] Additive (π_ (m + 2) X y))) :=
  let ⟨e⟩ := nonempty_homotopyGroupMulEquiv (N := Fin (m + 2)) (X := X) (x := x) (y := y)
  ⟨e.toAdditive.ratTensorEquiv⟩

private def piOneProdRatTensorEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) : (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup (X × Y) (x,
      y)))) ≃ₗ[ℚ]
      (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup X x))) ×
        (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup Y y))) :=
  ((((FundamentalGroup.prodMulEquiv x y).abelianizationCongr.trans
    Group.Abelianization.prodMulEquiv).toAdditive.trans
      (additiveProdAddEquiv _ _)).ratTensorEquiv).trans (TensorProduct.ratTensorProdEquiv _ _)

private def piHigherProdRatTensorEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) (m : ℕ) : (ℚ ⊗[ℤ] Additive (π_ (m + 2) (X × Y) (x, y))) ≃ₗ[ℚ]
      (ℚ ⊗[ℤ] Additive (π_ (m + 2) X x)) × (ℚ ⊗[ℤ] Additive (π_ (m + 2) Y y)) :=
  (((HomotopyGroup.prodMulEquiv (N := Fin (m + 2)) x y).toAdditive.trans
    (additiveProdAddEquiv _ _)).ratTensorEquiv).trans (TensorProduct.ratTensorProdEquiv _ _)

private theorem pathConnectedSpace_iff_of_weakEquiv {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} (hf : f.IsWeakHomotopyEquivalence) :
    PathConnectedSpace X ↔ PathConnectedSpace Y := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨x₀⟩ := (inferInstance : Nonempty X); refine ⟨⟨f x₀⟩, fun y₁ y₂ ↦ ?_⟩
    obtain ⟨x₁, hx₁⟩ := hf.exists_joined y₁; obtain ⟨x₂, hx₂⟩ := hf.exists_joined y₂
    exact hx₁.symm.trans (((PathConnectedSpace.joined x₁ x₂).map f.continuous).trans hx₂)
  · obtain ⟨y₀⟩ := (inferInstance : Nonempty Y); obtain ⟨x₀, _⟩ := hf.exists_joined y₀
    exact ⟨⟨x₀⟩, fun x₁ x₂ ↦ hf.joined_iff.mp (PathConnectedSpace.joined (f x₁) (f x₂))⟩
end PrivateHelpers

/-! ### Degree-Zero, Contractible, and Homotopical Betti Numbers -/
section HomotopicalBetti
@[simp] theorem bettiNumber_zero_of_pathConnectedSpace (X : Type) [TopologicalSpace X]
    [PathConnectedSpace X] : bettiNumber ℚ X 0 = 1 :=
  (bettiNumber_def ℚ X 0).trans <|
    ((asIso ((TopCat.of X).singularHomology₀ε (ModuleCat.of ℚ ℚ))).toLinearEquiv.finrank_eq).trans
      (Module.finrank_self ℚ)

@[simp] theorem bettiNumber_of_contractibleSpace (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] (n : ℕ) : bettiNumber ℚ X n = if n = 0 then 1 else 0 := by
  rw [bettiNumber_def, ModuleCat.finrank_singularHomology_of_contractibleSpace, Module.finrank_self]

/-- The `n`-th homotopical Betti number of `X : Type` (`0` at `0`, `dim_ℚ (ℚ ⊗[ℤ] π₁(X, x)^ab)` at
`1`, and `dim_ℚ (ℚ ⊗[ℤ] π_n(X, x))` for `n ≥ 2`, or `0` if `X` is empty). -/
def homotopicalBettiNumber (X : Type) [TopologicalSpace X] : ℕ → ℕ
  | 0 => 0
  | 1 => by
    classical exact if h : Nonempty X then
      Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup X h.some))) else 0
  | m + 2 => by
    classical exact if h : Nonempty X then
      Module.finrank ℚ (ℚ ⊗[ℤ] Additive (π_ (m + 2) X h.some)) else 0

/-- Definitional expansion of `PaperLib.AlgebraicTopology.RationalHomotopy.homotopicalBettiNumber`.
-/
theorem homotopicalBettiNumber_def (X : Type) [TopologicalSpace X] [Decidable (Nonempty X)] :
    ∀ n : ℕ, homotopicalBettiNumber X n = match n with
      | 0 => 0
      | 1 => if h : Nonempty X then
          Module.finrank ℚ
            (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup X h.some))) else 0
      | m + 2 => if h : Nonempty X then
          Module.finrank ℚ (ℚ ⊗[ℤ] Additive (π_ (m + 2) X h.some)) else 0
  | 0 => rfl
  | 1 => by change @dite _ (Nonempty X) (Classical.propDecidable _) _ _ = _; congr
  | _ + 2 => by change @dite _ (Nonempty X) (Classical.propDecidable _) _ _ = _; congr

@[simp, grind =] theorem homotopicalBettiNumber_zero (X : Type) [TopologicalSpace X] :
    homotopicalBettiNumber X 0 = 0 := by rfl

/-- Definitional expansion of `PaperLib.AlgebraicTopology.RationalHomotopy.homotopicalBettiNumber`
in degree `1`. -/
theorem homotopicalBettiNumber_one_def (X : Type) [TopologicalSpace X] [Decidable (Nonempty X)] :
    homotopicalBettiNumber X 1 = if h : Nonempty X then
      Module.finrank ℚ
        (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup X h.some))) else 0 :=
  homotopicalBettiNumber_def X 1

/-- Definitional expansion of `PaperLib.AlgebraicTopology.RationalHomotopy.homotopicalBettiNumber`
in degrees `m + 2`. -/
theorem homotopicalBettiNumber_add_two_def (X : Type) [TopologicalSpace X]
    [Decidable (Nonempty X)] (m : ℕ) : homotopicalBettiNumber X (m + 2) = if h : Nonempty X then
      Module.finrank ℚ (ℚ ⊗[ℤ] Additive (π_ (m + 2) X h.some)) else 0 :=
  homotopicalBettiNumber_def X (m + 2)

/-- On a path-connected space, `homotopicalBettiNumber X 1` is independent of `x : X`. -/
theorem homotopicalBettiNumber_one_eq_finrank {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) : homotopicalBettiNumber X 1 =
      Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup X x))) := by
  classical
  have hne : Nonempty X := ⟨x⟩; rw [homotopicalBettiNumber_one_def, dite_eq_left hne]
  exact (piOneRatTensorEquivOfPath hne.some x).finrank_eq

/-- On a path-connected space, `homotopicalBettiNumber X (m + 2)` is independent of `x : X`. -/
theorem homotopicalBettiNumber_add_two_eq_finrank {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) (m : ℕ) : homotopicalBettiNumber X (m + 2) =
      Module.finrank ℚ (ℚ ⊗[ℤ] Additive (π_ (m + 2) X x)) := by
  classical
  have hne : Nonempty X := ⟨x⟩; rw [homotopicalBettiNumber_add_two_def, dite_eq_left hne]
  obtain ⟨e⟩ := nonempty_piHigherRatTensorEquivOfPath hne.some x m; exact e.finrank_eq

/-- On any path-connected space `X`, `homotopicalBettiNumber X 1 = bettiNumber ℚ X 1`. -/
theorem homotopicalBettiNumber_one_eq_bettiNumber (X : Type) [TopologicalSpace X]
    [PathConnectedSpace X] : homotopicalBettiNumber X 1 = bettiNumber ℚ X 1 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  rw [homotopicalBettiNumber_one_eq_finrank x, bettiNumber_def]
  exact (HurewiczOne.rationalHurewiczOneEquiv X x).finrank_eq

@[simp] theorem homotopicalBettiNumber_one_eq_zero_of_simplyConnectedSpace (X : Type)
    [TopologicalSpace X] [SimplyConnectedSpace X] : homotopicalBettiNumber X 1 = 0 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X); rw [homotopicalBettiNumber_one_eq_finrank x]
  have := subsingleton_additive_abelianization (G := FundamentalGroup X x)
  exact Module.finrank_zero_of_subsingleton

@[simp] theorem homotopicalBettiNumber_eq_zero_of_contractibleSpace (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] : ∀ n : ℕ, homotopicalBettiNumber X n = 0
  | 0 => rfl
  | 1 => homotopicalBettiNumber_one_eq_zero_of_simplyConnectedSpace X
  | m + 2 => by
    obtain ⟨x⟩ := (inferInstance : Nonempty X); rw [homotopicalBettiNumber_add_two_eq_finrank x m]
    have : Subsingleton (Additive (π_ (m + 2) X x)) :=
      Additive.toMul.subsingleton_congr.mpr inferInstance
    exact Module.finrank_zero_of_subsingleton

/-- Additivity of homotopical Betti numbers on binary products of path-connected spaces, guarded by
finite-dimensionality of rationalized homotopy groups at basepoints `x : X` and `y : Y`. -/
theorem homotopicalBettiNumber_prod {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] {x : X} {y : Y}
    (hX1 : Module.Finite ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup X x))))
    (hY1 : Module.Finite ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup Y y))))
    (hXh : ∀ m : ℕ, Module.Finite ℚ (ℚ ⊗[ℤ] Additive (π_ (m + 2) X x)))
    (hYh : ∀ m : ℕ, Module.Finite ℚ (ℚ ⊗[ℤ] Additive (π_ (m + 2) Y y))) :
    ∀ n : ℕ, homotopicalBettiNumber (X × Y) n =
      homotopicalBettiNumber X n + homotopicalBettiNumber Y n
  | 0 => by simp
  | 1 => by
    rw [homotopicalBettiNumber_one_eq_finrank (x, y), homotopicalBettiNumber_one_eq_finrank x,
      homotopicalBettiNumber_one_eq_finrank y, (piOneProdRatTensorEquiv x y).finrank_eq,
      Module.finrank_prod]
  | m + 2 => by
    have := hXh m; have := hYh m
    rw [homotopicalBettiNumber_add_two_eq_finrank (x, y) m,
      homotopicalBettiNumber_add_two_eq_finrank x m,
      homotopicalBettiNumber_add_two_eq_finrank y m,
      (piHigherProdRatTensorEquiv x y m).finrank_eq, Module.finrank_prod]
end HomotopicalBetti

/-- A weak homotopy equivalence between path-connected spaces preserves homotopical Betti numbers.
-/
theorem homotopicalBettiNumber_eq_of_isWeakHomotopyEquivalence {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y]
    {f : C(X, Y)} (hf : f.IsWeakHomotopyEquivalence) (n : ℕ) :
    homotopicalBettiNumber X n = homotopicalBettiNumber Y n := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  match n with
  | 0 => rfl
  | 1 =>
    rw [homotopicalBettiNumber_one_eq_finrank x,
      homotopicalBettiNumber_one_eq_finrank (f x)]
    exact (MulEquiv.ofBijective (FundamentalGroup.mapOfEq f (rfl : f x = f x))
      (hf.mapOfEq_bijective rfl)).abelianizationCongr.toAdditive.finrank_ratTensor_eq
  | m + 2 =>
    rw [homotopicalBettiNumber_add_two_eq_finrank x m,
      homotopicalBettiNumber_add_two_eq_finrank (f x) m]
    exact (MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin (m + 2)) f (rfl : f x = f x))
      (hf.bijective (m + 2) x)).toAdditive.finrank_ratTensor_eq

/-- A homotopy equivalence between path-connected spaces preserves homotopical Betti numbers. -/
theorem homotopicalBettiNumber_eq_of_homotopyEquiv {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    homotopicalBettiNumber X n = homotopicalBettiNumber Y n :=
  homotopicalBettiNumber_eq_of_isWeakHomotopyEquivalence e.isWeakHomotopyEquivalence n

section HomotopicalBettiPi
/-- Finite product additivity of homotopical Betti numbers on path-connected spaces with degreewise
finite-dimensional rational homotopy groups. -/
theorem homotopicalBettiNumber_pi {ι : Type} [Fintype ι] {Z : ι → Type}
    [∀ i, TopologicalSpace (Z i)] [∀ i, PathConnectedSpace (Z i)] {z : ∀ i, Z i}
    (hZ1 : ∀ i,
      Module.Finite ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup (Z i) (z i)))))
    (hZh : ∀ i m, Module.Finite ℚ (ℚ ⊗[ℤ] Additive (π_ (m + 2) (Z i) (z i)))) (n : ℕ) :
    homotopicalBettiNumber (∀ i, Z i) n = ∑ i : ι, homotopicalBettiNumber (Z i) n := by
  have h1_fin : ∀ {α : Type} [Finite α] (W : α → Type) [∀ i, TopologicalSpace (W i)]
      [∀ i, PathConnectedSpace (W i)],
      (∀ i (w : W i),
        Module.Finite ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup (W i) w)))) →
      PathConnectedSpace (∀ i, W i) ∧ ∀ w : ∀ i, W i,
        Module.Finite ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup (∀ i,
          W i) w))) := by
    intro α _ W _ _ hW
    exact piInduction (P := fun X _ ↦ PathConnectedSpace X ∧ ∀ x : X,
        Module.Finite ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup X x))))
      (fun e ⟨hXpc, hXfin⟩ ↦ by
        have : PathConnectedSpace _ := e.pathConnectedSpace
        refine ⟨this, fun y ↦ ?_⟩; obtain ⟨x⟩ := hXpc.nonempty; have := hXfin x
        exact Module.Finite.equiv
          (((e.fundamentalGroupMulEquiv x).abelianizationCongr.toAdditive).ratTensorEquiv.trans
            (piOneRatTensorEquivOfPath (e.toFun x) y)))
      (fun U _ ↦ ⟨inferInstance, fun u ↦ by
        have := subsingleton_additive_abelianization (G := FundamentalGroup (∀ i : PEmpty, U i) u)
        infer_instance⟩)
      (fun ⟨_, hXf⟩ ⟨_, hYf⟩ ↦ ⟨inferInstance, fun xy ↦ by
        have := hXf xy.1; have := hYf xy.2
        exact Module.Finite.equiv (piOneProdRatTensorEquiv xy.1 xy.2).symm⟩)
      W (fun i ↦ ⟨inferInstance, hW i⟩)
  exact Fintype.induction_empty_option (P := fun α _ ↦
    ∀ (W : α → Type) [∀ i, TopologicalSpace (W i)] [∀ i, PathConnectedSpace (W i)] (w : ∀ i, W i),
      (∀ i,
        Module.Finite ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup (W i) (w i))))) →
      (∀ i m, Module.Finite ℚ (ℚ ⊗[ℤ] Additive (π_ (m + 2) (W i) (w i)))) →
      homotopicalBettiNumber (∀ i, W i) n = ∑ i : α, homotopicalBettiNumber (W i) n)
    (fun β γ _ e ih W _ _ w hW1 hWh ↦ by
      let _ : Fintype β := Fintype.ofEquiv γ e.symm
      rw [← homotopicalBettiNumber_eq_of_homotopyEquiv
          (Homeomorph.piCongrLeft (Y := W) e).toHomotopyEquiv n,
        ih (fun i ↦ W (e i)) (fun i ↦ w (e i)) (fun i ↦ hW1 (e i)) (fun i m ↦ hWh (e i) m),
        Fintype.sum_equiv e (fun i ↦ homotopicalBettiNumber (W (e i)) n)
          (fun j ↦ homotopicalBettiNumber (W j) n) (fun _ ↦ rfl)])
    (fun _ _ _ _ _ _ ↦ by simp)
    (fun β _ ih W _ _ w hW1 hWh ↦ by
      have hfin1 := (h1_fin (fun i : β ↦ W (some i)) fun i y ↦ by
        have := hW1 (some i)
        exact Module.Finite.equiv (piOneRatTensorEquivOfPath (w (some i)) y)).2
          (fun i ↦ w (some i))
      have hfinh : ∀ m : ℕ, Module.Finite ℚ
          (ℚ ⊗[ℤ] Additive (π_ (m + 2) (∀ i : β, W (some i)) (fun i ↦ w (some i)))) := fun m ↦ by
        let eM := HomotopyGroup.piMulEquiv (N := Fin (m + 2)) (fun j : β ↦ w (some j))
        let ePi : Additive (π_ (m + 2) (∀ i : β, W (some i)) (fun i ↦ w (some i))) ≃+
            (∀ i : β, Additive (π_ (m + 2) (W (some i)) (w (some i)))) :=
          { toFun := fun a i ↦ Additive.ofMul (eM a.toMul i)
            invFun := fun a ↦ Additive.ofMul (eM.symm fun i ↦ (a i).toMul)
            left_inv := fun a ↦ congrArg Additive.ofMul (eM.symm_apply_apply a.toMul)
            right_inv := fun a ↦ funext fun i ↦ congrArg Additive.ofMul
              (congrFun (eM.apply_symm_apply fun j ↦ (a j).toMul) i)
            map_add' := fun a b ↦ funext fun i ↦ congrArg Additive.ofMul
              (congrFun (eM.map_mul a.toMul b.toMul) i) }
        exact ePi.finite_ratTensor_iff.mpr
          ((TensorProduct.finite_ratTensor_pi_iff _).mpr fun i ↦ hWh (some i) m)
      rw [homotopicalBettiNumber_eq_of_homotopyEquiv (piOptionHomeomorph W).toHomotopyEquiv n,
        homotopicalBettiNumber_prod (hW1 none) hfin1 (hWh none) hfinh n,
        ih (fun i ↦ W (some i)) (fun i ↦ w (some i)) (fun i ↦ hW1 (some i))
          (fun i m ↦ hWh (some i) m), Fintype.sum_option]) ι Z z hZ1 hZh
end HomotopicalBettiPi

/-! ### Finite Rational Homology, Finite Rational Homotopy, and Rationally Elliptic Spaces -/
section FinitenessPredicates
/-- `X : Type` has *finite rational homology* if `H_n(X; ℚ)` is finite-dimensional over `ℚ` in
every degree and `bettiNumber ℚ X n = 0` for all sufficiently large `n`. -/
@[expose] def HasFiniteRationalHomology (X : Type) [TopologicalSpace X] : Prop :=
  (∀ n : ℕ, Module.Finite ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))) ∧
    (∃ N : ℕ, ∀ n > N, bettiNumber ℚ X n = 0)

/-- Definitional expansion of
`PaperLib.AlgebraicTopology.RationalHomotopy.HasFiniteRationalHomology`. -/
theorem hasFiniteRationalHomology_def (X : Type) [TopologicalSpace X] :
    HasFiniteRationalHomology X =
      ((∀ n : ℕ, Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
          (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))) ∧
        (∃ N : ℕ, ∀ n > N, bettiNumber ℚ X n = 0)) := rfl

@[grind =] theorem hasFiniteRationalHomology_iff (X : Type) [TopologicalSpace X] :
    HasFiniteRationalHomology X ↔
      (∀ n : ℕ, Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
          (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))) ∧
        (∃ N : ℕ, ∀ n > N, bettiNumber ℚ X n = 0) := Iff.rfl

/-- Equivalence between `HasFiniteRationalHomology X` and `HasFiniteGradedDim ℚ` on `H_*(X; ℚ)`. -/
theorem hasFiniteRationalHomology_iff_hasFiniteGradedDim (X : Type) [TopologicalSpace X] :
    HasFiniteRationalHomology X ↔ HasFiniteGradedDim ℚ fun n : ℕ ↦
      ((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X) := by
  rw [hasFiniteRationalHomology_iff, hasFiniteGradedDim_def,
    show (fun n : ℕ ↦ Module.finrank ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))) =
      bettiNumber ℚ X from funext fun n ↦ (bettiNumber_def ℚ X n).symm]
  exact and_congr_right fun _ ↦ ⟨finite_support_of_exists_bound, exists_bound_of_finite_support⟩

/-- Degreewise finite-dimensionality of `H_n(X; ℚ)` under `HasFiniteRationalHomology`. -/
theorem HasFiniteRationalHomology.finite {X : Type} [TopologicalSpace X]
    (hX : HasFiniteRationalHomology X) (n : ℕ) : Module.Finite ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)) :=
  hX.1 n

/-- Vanishing bound for rational Betti numbers under `HasFiniteRationalHomology`. -/
theorem HasFiniteRationalHomology.exists_bound {X : Type} [TopologicalSpace X]
    (hX : HasFiniteRationalHomology X) : ∃ N : ℕ, ∀ n > N, bettiNumber ℚ X n = 0 := hX.2

/-- Finiteness of `Function.support (bettiNumber ℚ X)` under `HasFiniteRationalHomology`. -/
theorem HasFiniteRationalHomology.finite_support_bettiNumber {X : Type} [TopologicalSpace X]
    (hX : HasFiniteRationalHomology X) : (Function.support (bettiNumber ℚ X)).Finite :=
  finite_support_of_exists_bound hX.2

/-- Every contractible space has finite rational homology. -/
theorem hasFiniteRationalHomology_of_contractibleSpace (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] : HasFiniteRationalHomology X :=
  ⟨fun n ↦ ModuleCat.finite_singularHomology_of_contractibleSpace (ModuleCat.of ℚ ℚ)
    (TopCat.of X) n, 0, fun n hn ↦ by simp [show n ≠ 0 by omega]⟩

/-- `HasFiniteRationalHomology` is closed under binary products. -/
theorem HasFiniteRationalHomology.prod {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : HasFiniteRationalHomology X) (hY : HasFiniteRationalHomology Y) :
    HasFiniteRationalHomology (X × Y) := by
  obtain ⟨M, hM⟩ := hX.2; obtain ⟨N, hN⟩ := hY.2
  exact ⟨TopCat.finite_singularHomology_prod hX.1 hY.1, M + N, fun n hn ↦ by
    rw [bettiNumber_prod ℚ X Y hX.1 hY.1 n]; exact kunnethConv_eq_zero_of_gt hM hN hn⟩

/-- `X : Type` has *finite rational homotopy* if all rationalized homotopy groups at every
basepoint `x : X` are finite-dimensional over `ℚ` and there is a uniform degree bound above which
`ℚ ⊗[ℤ] π_n(X, x)` vanishes at every basepoint `x : X`. -/
@[expose] def HasFiniteRationalHomotopy (X : Type) [TopologicalSpace X] : Prop :=
  (∀ x : X, Module.Finite ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup X x))) ∧
    ∀ m : ℕ, Module.Finite ℚ (ℚ ⊗[ℤ] Additive (π_ (m + 2) X x))) ∧
    (∃ N : ℕ, ∀ (x : X) (m : ℕ), N < m + 2 → Subsingleton (ℚ ⊗[ℤ] Additive (π_ (m + 2) X x)))

/-- Definitional expansion of
`PaperLib.AlgebraicTopology.RationalHomotopy.HasFiniteRationalHomotopy`. -/
theorem hasFiniteRationalHomotopy_def (X : Type) [TopologicalSpace X] :
    HasFiniteRationalHomotopy X =
      ((∀ x : X,
          Module.Finite ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup X x))) ∧
            ∀ m : ℕ, Module.Finite ℚ (ℚ ⊗[ℤ] Additive (π_ (m + 2) X x))) ∧
        (∃ N : ℕ, ∀ (x : X) (m : ℕ), N < m + 2 →
          Subsingleton (ℚ ⊗[ℤ] Additive (π_ (m + 2) X x)))) := rfl

@[grind =] theorem hasFiniteRationalHomotopy_iff (X : Type) [TopologicalSpace X] :
    HasFiniteRationalHomotopy X ↔
      (∀ x : X,
        Module.Finite ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup X x))) ∧
          ∀ m : ℕ, Module.Finite ℚ (ℚ ⊗[ℤ] Additive (π_ (m + 2) X x))) ∧
        (∃ N : ℕ, ∀ (x : X) (m : ℕ), N < m + 2 →
          Subsingleton (ℚ ⊗[ℤ] Additive (π_ (m + 2) X x))) := Iff.rfl

/-- Finite-dimensionality of `ℚ ⊗[ℤ] π₁(X, x)^ab` under `HasFiniteRationalHomotopy`. -/
theorem HasFiniteRationalHomotopy.finite_piOne {X : Type} [TopologicalSpace X]
    (hX : HasFiniteRationalHomotopy X) (x : X) :
    Module.Finite ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup X x))) := (hX.1 x).1

/-- Finite-dimensionality of `ℚ ⊗[ℤ] π_{m+2}(X, x)` under `HasFiniteRationalHomotopy`. -/
theorem HasFiniteRationalHomotopy.finite_pi {X : Type} [TopologicalSpace X]
    (hX : HasFiniteRationalHomotopy X) (x : X) (m : ℕ) :
    Module.Finite ℚ (ℚ ⊗[ℤ] Additive (π_ (m + 2) X x)) := (hX.1 x).2 m

/-- Uniform vanishing bound for rationalized higher homotopy groups at every basepoint under
`HasFiniteRationalHomotopy`. -/
theorem HasFiniteRationalHomotopy.exists_bound_forall {X : Type} [TopologicalSpace X]
    (hX : HasFiniteRationalHomotopy X) :
    ∃ N : ℕ, ∀ (x : X) (m : ℕ), N < m + 2 → Subsingleton (ℚ ⊗[ℤ] Additive (π_ (m + 2) X x)) :=
  hX.2

/-- Vanishing bound for homotopical Betti numbers under `HasFiniteRationalHomotopy`. -/
theorem HasFiniteRationalHomotopy.exists_bound {X : Type} [TopologicalSpace X]
    (hX : HasFiniteRationalHomotopy X) : ∃ N : ℕ, ∀ n > N, homotopicalBettiNumber X n = 0 := by
  classical
  obtain ⟨N, hN⟩ := hX.exists_bound_forall
  refine ⟨max 1 N, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [homotopicalBettiNumber_add_two_def]
  by_cases hne : Nonempty X
  · rw [dite_eq_left hne]
    have : Subsingleton (ℚ ⊗[ℤ] Additive (π_ (m + 2) X hne.some)) := hN hne.some m (by omega)
    exact Module.finrank_zero_of_subsingleton
  · rw [dite_eq_right hne]

/-- Finiteness of `Function.support (homotopicalBettiNumber X)` under `HasFiniteRationalHomotopy`.
-/
theorem HasFiniteRationalHomotopy.finite_support_homotopicalBettiNumber {X : Type}
    [TopologicalSpace X] (hX : HasFiniteRationalHomotopy X) :
    (Function.support (homotopicalBettiNumber X)).Finite :=
  finite_support_of_exists_bound hX.exists_bound

/-- Single-basepoint characterization of `HasFiniteRationalHomotopy` on path-connected spaces. -/
theorem hasFiniteRationalHomotopy_iff_at {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) : HasFiniteRationalHomotopy X ↔
      Module.Finite ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup X x))) ∧
        (∀ m : ℕ, Module.Finite ℚ (ℚ ⊗[ℤ] Additive (π_ (m + 2) X x))) ∧
        (∃ N : ℕ, ∀ n > N, homotopicalBettiNumber X n = 0) := by
  refine ⟨fun hX ↦ ⟨(hX.1 x).1, (hX.1 x).2, hX.exists_bound⟩, fun ⟨h1, hh, N, hN⟩ ↦ ?_⟩
  have hfin : ∀ y : X,
      Module.Finite ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup X y))) ∧
        ∀ m : ℕ, Module.Finite ℚ (ℚ ⊗[ℤ] Additive (π_ (m + 2) X y)) := fun y ↦
    ⟨Module.Finite.equiv (piOneRatTensorEquivOfPath x y), fun m ↦ by
      have := hh m; obtain ⟨e⟩ := nonempty_piHigherRatTensorEquivOfPath x y m
      exact Module.Finite.equiv e⟩
  refine ⟨hfin, N, fun y m hm ↦ ?_⟩
  have := (hfin y).2 m
  have h0 : Module.finrank ℚ (ℚ ⊗[ℤ] Additive (π_ (m + 2) X y)) = 0 :=
    (homotopicalBettiNumber_add_two_eq_finrank y m).symm.trans (hN (m + 2) hm)
  exact Module.finrank_zero_iff.mp h0

/-- Every contractible space has finite rational homotopy. -/
theorem hasFiniteRationalHomotopy_of_contractibleSpace (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] : HasFiniteRationalHomotopy X := by
  refine ⟨fun x ↦ ⟨?_, fun m ↦ ?_⟩, 0, fun x m _ ↦ ?_⟩
  · have := subsingleton_additive_abelianization (G := FundamentalGroup X x); infer_instance
  · have : Subsingleton (Additive (π_ (m + 2) X x)) :=
      Additive.toMul.subsingleton_congr.mpr inferInstance
    infer_instance
  · have : Subsingleton (Additive (π_ (m + 2) X x)) :=
      Additive.toMul.subsingleton_congr.mpr inferInstance
    infer_instance

/-- `HasFiniteRationalHomotopy` is closed under binary products. -/
theorem HasFiniteRationalHomotopy.prod {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : HasFiniteRationalHomotopy X) (hY : HasFiniteRationalHomotopy Y) :
    HasFiniteRationalHomotopy (X × Y) := by
  obtain ⟨M, hM⟩ := hX.exists_bound_forall; obtain ⟨N, hN⟩ := hY.exists_bound_forall
  refine ⟨fun xy ↦ ⟨?_, fun m ↦ ?_⟩, max M N, fun xy m hm ↦ ?_⟩
  · have := hX.finite_piOne xy.1; have := hY.finite_piOne xy.2
    exact Module.Finite.equiv (piOneProdRatTensorEquiv xy.1 xy.2).symm
  · have := hX.finite_pi xy.1 m; have := hY.finite_pi xy.2 m
    exact Module.Finite.equiv (piHigherProdRatTensorEquiv xy.1 xy.2 m).symm
  · have : Subsingleton (ℚ ⊗[ℤ] Additive (π_ (m + 2) X xy.1)) :=
      hM xy.1 m (lt_of_le_of_lt (le_max_left M N) hm)
    have : Subsingleton (ℚ ⊗[ℤ] Additive (π_ (m + 2) Y xy.2)) :=
      hN xy.2 m (lt_of_le_of_lt (le_max_right M N) hm)
    exact (piHigherProdRatTensorEquiv xy.1 xy.2 m).toEquiv.subsingleton

/-- `X : Type` is *rationally elliptic* if it is path-connected, homotopy-simple, and has finite
rational homology and finite rational homotopy. -/
@[expose] def IsRationallyElliptic (X : Type) [TopologicalSpace X] : Prop :=
  PathConnectedSpace X ∧ _root_.TopologicalSpace.IsHomotopySimple X ∧
    HasFiniteRationalHomology X ∧ HasFiniteRationalHomotopy X

/-- Definitional expansion of `PaperLib.AlgebraicTopology.RationalHomotopy.IsRationallyElliptic`.
-/
theorem isRationallyElliptic_def (X : Type) [TopologicalSpace X] :
    IsRationallyElliptic X =
      (PathConnectedSpace X ∧ _root_.TopologicalSpace.IsHomotopySimple X ∧
        HasFiniteRationalHomology X ∧ HasFiniteRationalHomotopy X) := rfl

@[grind =] theorem isRationallyElliptic_iff (X : Type) [TopologicalSpace X] :
    IsRationallyElliptic X ↔
      PathConnectedSpace X ∧ _root_.TopologicalSpace.IsHomotopySimple X ∧
        HasFiniteRationalHomology X ∧ HasFiniteRationalHomotopy X := Iff.rfl

/-- Every rationally elliptic space is path-connected. -/
theorem IsRationallyElliptic.pathConnectedSpace {X : Type} [TopologicalSpace X]
    (hX : IsRationallyElliptic X) : PathConnectedSpace X := hX.1

/-- Every rationally elliptic space is homotopy-simple. -/
theorem IsRationallyElliptic.isHomotopySimple {X : Type} [TopologicalSpace X]
    (hX : IsRationallyElliptic X) : _root_.TopologicalSpace.IsHomotopySimple X := hX.2.1

/-- The fundamental group of a rationally elliptic space at any basepoint is abelian. -/
theorem IsRationallyElliptic.comm_fundamentalGroup {X : Type} [TopologicalSpace X]
    (hX : IsRationallyElliptic X) (x : X) (a b : FundamentalGroup X x) : a * b = b * a :=
  _root_.TopologicalSpace.isNSimpleAt_one_iff_mul_comm.1 (hX.isHomotopySimple 1 x) a b

/-- Every rationally elliptic space has finite rational homology. -/
theorem IsRationallyElliptic.hasFiniteRationalHomology {X : Type} [TopologicalSpace X]
    (hX : IsRationallyElliptic X) : HasFiniteRationalHomology X := hX.2.2.1

/-- Every rationally elliptic space has finite rational homotopy. -/
theorem IsRationallyElliptic.hasFiniteRationalHomotopy {X : Type} [TopologicalSpace X]
    (hX : IsRationallyElliptic X) : HasFiniteRationalHomotopy X := hX.2.2.2

/-- Every contractible space is rationally elliptic. -/
theorem isRationallyElliptic_of_contractibleSpace (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] : IsRationallyElliptic X :=
  ⟨inferInstance, _root_.TopologicalSpace.isHomotopySimple_of_simplyConnectedSpace,
    hasFiniteRationalHomology_of_contractibleSpace X,
    hasFiniteRationalHomotopy_of_contractibleSpace X⟩

/-- Rationally elliptic spaces are closed under binary products. -/
theorem IsRationallyElliptic.prod {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsRationallyElliptic X) (hY : IsRationallyElliptic Y) :
    IsRationallyElliptic (X × Y) := by
  have := hX.pathConnectedSpace; have := hY.pathConnectedSpace
  exact ⟨inferInstance, hX.isHomotopySimple.prod hY.isHomotopySimple,
    hX.hasFiniteRationalHomology.prod hY.hasFiniteRationalHomology,
    hX.hasFiniteRationalHomotopy.prod hY.hasFiniteRationalHomotopy⟩
end FinitenessPredicates

/-- A rational homology equivalence preserves `HasFiniteRationalHomology`. -/
theorem hasFiniteRationalHomology_iff_of_isFieldHomologyEquiv {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} (hf : f.IsFieldHomologyEquiv ℚ) :
    HasFiniteRationalHomology X ↔ HasFiniteRationalHomology Y := by
  simp only [PaperLib.AlgebraicTopology.RationalHomotopy.hasFiniteRationalHomology_iff,
    hf.finite_singularHomology_iff, hf.bettiNumber_eq]

/-- A weak homotopy equivalence preserves `HasFiniteRationalHomology`. -/
theorem hasFiniteRationalHomology_iff_of_isWeakHomotopyEquivalence {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} (hf : f.IsWeakHomotopyEquivalence) :
    HasFiniteRationalHomology X ↔ HasFiniteRationalHomology Y :=
  hasFiniteRationalHomology_iff_of_isFieldHomologyEquiv (hf.isFieldHomologyEquiv ℚ)

/-- A homotopy equivalence preserves `HasFiniteRationalHomology`. -/
theorem hasFiniteRationalHomology_iff_of_homotopyEquiv {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    HasFiniteRationalHomology X ↔ HasFiniteRationalHomology Y :=
  hasFiniteRationalHomology_iff_of_isFieldHomologyEquiv (e.isFieldHomologyEquiv ℚ)

/-- A weak homotopy equivalence preserves `HasFiniteRationalHomotopy`. -/
theorem hasFiniteRationalHomotopy_iff_of_isWeakHomotopyEquivalence {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} (hf : f.IsWeakHomotopyEquivalence) :
    HasFiniteRationalHomotopy X ↔ HasFiniteRationalHomotopy Y := by
  have h1_pt : ∀ x : X, Module.Finite ℚ
      (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup X x))) ↔
      Module.Finite ℚ
        (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup Y (f x)))) := fun x ↦
    (MulEquiv.ofBijective (FundamentalGroup.mapOfEq f (rfl : f x = f x))
      (hf.mapOfEq_bijective rfl)).abelianizationCongr.toAdditive.finite_ratTensor_iff
  have hh_pt : ∀ (x : X) (m : ℕ),
      (ℚ ⊗[ℤ] Additive (π_ (m + 2) X x)) ≃ₗ[ℚ] (ℚ ⊗[ℤ] Additive (π_ (m + 2) Y (f x))) :=
    fun x m ↦ (MulEquiv.ofBijective
      (HomotopyGroup.mapHom (N := Fin (m + 2)) f (rfl : f x = f x))
      (hf.bijective (m + 2) x)).toAdditive.ratTensorEquiv
  refine ⟨fun hX ↦ ⟨fun y ↦ ?_, ?_⟩, fun hY ↦ ⟨fun x ↦ ?_, ?_⟩⟩
  · obtain ⟨x, hx⟩ := hf.exists_joined y; obtain ⟨γ⟩ := hx
    refine ⟨?_, fun m ↦ ?_⟩
    · have := (h1_pt x).mp (hX.finite_piOne x)
      exact Module.Finite.equiv (FundamentalGroup.fundamentalGroupMulEquivOfPath
        γ).abelianizationCongr.toAdditive.ratTensorEquiv
    · have := hX.finite_pi x m; have := Module.Finite.equiv (hh_pt x m)
      exact Module.Finite.equiv
        (TauCeti.homotopyGroupMulEquivOfPath (N := Fin (m + 2)) γ).toAdditive.ratTensorEquiv
  · obtain ⟨N, hN⟩ := hX.exists_bound_forall
    refine ⟨N, fun y m hm ↦ ?_⟩
    obtain ⟨x, hx⟩ := hf.exists_joined y; obtain ⟨γ⟩ := hx
    have : Subsingleton (ℚ ⊗[ℤ] Additive (π_ (m + 2) X x)) := hN x m hm
    have e := (hh_pt x m).trans
      (TauCeti.homotopyGroupMulEquivOfPath (N := Fin (m + 2)) γ).toAdditive.ratTensorEquiv
    exact e.symm.toEquiv.subsingleton
  · refine ⟨(h1_pt x).mpr (hY.finite_piOne (f x)), fun m ↦ ?_⟩
    have := hY.finite_pi (f x) m
    exact Module.Finite.equiv (hh_pt x m).symm
  · obtain ⟨N, hN⟩ := hY.exists_bound_forall
    refine ⟨N, fun x m hm ↦ ?_⟩
    have : Subsingleton (ℚ ⊗[ℤ] Additive (π_ (m + 2) Y (f x))) := hN (f x) m hm
    exact (hh_pt x m).toEquiv.subsingleton

/-- A homotopy equivalence preserves `HasFiniteRationalHomotopy`. -/
theorem hasFiniteRationalHomotopy_iff_of_homotopyEquiv {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    HasFiniteRationalHomotopy X ↔ HasFiniteRationalHomotopy Y :=
  hasFiniteRationalHomotopy_iff_of_isWeakHomotopyEquivalence e.isWeakHomotopyEquivalence

/-- A weak homotopy equivalence preserves `IsRationallyElliptic`. -/
theorem isRationallyElliptic_iff_of_isWeakHomotopyEquivalence {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} (hf : f.IsWeakHomotopyEquivalence) :
    IsRationallyElliptic X ↔ IsRationallyElliptic Y := by
  refine ⟨fun hX ↦ ?_, fun hY ↦ ?_⟩
  · have := hX.pathConnectedSpace
    have := (pathConnectedSpace_iff_of_weakEquiv hf).mp hX.pathConnectedSpace
    exact ⟨inferInstance,
      (ContinuousMap.IsWeakHomotopyEquivalence.isHomotopySimple_iff hf).mp hX.isHomotopySimple,
      (hasFiniteRationalHomology_iff_of_isWeakHomotopyEquivalence hf).mp
        hX.hasFiniteRationalHomology,
      (hasFiniteRationalHomotopy_iff_of_isWeakHomotopyEquivalence hf).mp
        hX.hasFiniteRationalHomotopy⟩
  · have := hY.pathConnectedSpace
    have := (pathConnectedSpace_iff_of_weakEquiv hf).mpr hY.pathConnectedSpace
    exact ⟨inferInstance,
      (ContinuousMap.IsWeakHomotopyEquivalence.isHomotopySimple_iff hf).mpr hY.isHomotopySimple,
      (hasFiniteRationalHomology_iff_of_isWeakHomotopyEquivalence hf).mpr
        hY.hasFiniteRationalHomology,
      (hasFiniteRationalHomotopy_iff_of_isWeakHomotopyEquivalence hf).mpr
        hY.hasFiniteRationalHomotopy⟩

/-- A homotopy equivalence preserves `IsRationallyElliptic`. -/
theorem isRationallyElliptic_iff_of_homotopyEquiv {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    IsRationallyElliptic X ↔ IsRationallyElliptic Y :=
  isRationallyElliptic_iff_of_isWeakHomotopyEquivalence e.isWeakHomotopyEquivalence

section FiniteProductClosure
/-- `HasFiniteRationalHomology` is closed under finite indexed products. -/
theorem HasFiniteRationalHomology.pi {ι : Type} [Finite ι] {Z : ι → Type}
    [∀ i, TopologicalSpace (Z i)] (hZ : ∀ i, HasFiniteRationalHomology (Z i)) :
    HasFiniteRationalHomology (∀ i, Z i) :=
  piInduction (fun e ↦ (hasFiniteRationalHomology_iff_of_homotopyEquiv e).mp)
    (fun W _ ↦ hasFiniteRationalHomology_of_contractibleSpace (∀ i : PEmpty, W i))
    (fun hX hY ↦ hX.prod hY) Z hZ

/-- `HasFiniteRationalHomology` is closed under finite powers `Fin n → X`. -/
theorem HasFiniteRationalHomology.fin_fun {X : Type} [TopologicalSpace X]
    (hX : HasFiniteRationalHomology X) (n : ℕ) : HasFiniteRationalHomology (Fin n → X) :=
  HasFiniteRationalHomology.pi fun _ : Fin n ↦ hX

/-- `HasFiniteRationalHomotopy` is closed under finite indexed products. -/
theorem HasFiniteRationalHomotopy.pi {ι : Type} [Finite ι] {Z : ι → Type}
    [∀ i, TopologicalSpace (Z i)] (hZ : ∀ i, HasFiniteRationalHomotopy (Z i)) :
    HasFiniteRationalHomotopy (∀ i, Z i) :=
  piInduction (fun e ↦ (hasFiniteRationalHomotopy_iff_of_homotopyEquiv e).mp)
    (fun W _ ↦ hasFiniteRationalHomotopy_of_contractibleSpace (∀ i : PEmpty, W i))
    (fun hX hY ↦ hX.prod hY) Z hZ

/-- `HasFiniteRationalHomotopy` is closed under finite powers `Fin n → X`. -/
theorem HasFiniteRationalHomotopy.fin_fun {X : Type} [TopologicalSpace X]
    (hX : HasFiniteRationalHomotopy X) (n : ℕ) : HasFiniteRationalHomotopy (Fin n → X) :=
  HasFiniteRationalHomotopy.pi fun _ : Fin n ↦ hX

/-- Rationally elliptic spaces are closed under finite indexed products. -/
theorem IsRationallyElliptic.pi {ι : Type} [Finite ι] {Z : ι → Type}
    [∀ i, TopologicalSpace (Z i)] (hZ : ∀ i, IsRationallyElliptic (Z i)) :
    IsRationallyElliptic (∀ i, Z i) := by
  have : ∀ i, PathConnectedSpace (Z i) := fun i ↦ (hZ i).pathConnectedSpace
  exact ⟨inferInstance, _root_.TopologicalSpace.IsHomotopySimple.pi fun i ↦
    (hZ i).isHomotopySimple,
    HasFiniteRationalHomology.pi fun i ↦ (hZ i).hasFiniteRationalHomology,
    HasFiniteRationalHomotopy.pi fun i ↦ (hZ i).hasFiniteRationalHomotopy⟩

/-- Rationally elliptic spaces are closed under finite powers `Fin n → X`. -/
theorem IsRationallyElliptic.fin_fun {X : Type} [TopologicalSpace X]
    (hX : IsRationallyElliptic X) (n : ℕ) : IsRationallyElliptic (Fin n → X) :=
  IsRationallyElliptic.pi fun _ : Fin n ↦ hX
end FiniteProductClosure

/-! ### Poincaré Polynomials, Total Betti Numbers, and Euler Characteristics -/
section GlobalInvariantsDefs
variable (X : Type) [TopologicalSpace X]
/-- The rational Poincaré polynomial `P_X(t) = ∑ᶠ n : ℕ, b_n(X; ℚ) t^n ∈ ℤ[t]` of `X : Type`. -/
def poincarePoly : Polynomial ℤ :=
  hilbertPoincarePoly ℚ fun n : ℕ ↦
    ((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)

/-- Definitional expansion of `PaperLib.AlgebraicTopology.RationalHomotopy.poincarePoly`. -/
theorem poincarePoly_def : poincarePoly X = hilbertPoincarePoly ℚ fun n : ℕ ↦
    ((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X) := by
  rfl

/-- The homotopical Poincaré polynomial `P^π_X(t) = ∑ᶠ n : ℕ, (dim_ℚ π_n(X) ⊗ ℚ) t^n ∈ ℤ[t]`. -/
def homotopicalPoincarePoly : Polynomial ℤ :=
  ∑ᶠ n : ℕ, Polynomial.monomial n (homotopicalBettiNumber X n : ℤ)

/-- Definitional expansion of
`PaperLib.AlgebraicTopology.RationalHomotopy.homotopicalPoincarePoly`. -/
theorem homotopicalPoincarePoly_def : homotopicalPoincarePoly X =
    ∑ᶠ n : ℕ, Polynomial.monomial n (homotopicalBettiNumber X n : ℤ) := by rfl

/-- The total rational Betti number `∑ᶠ n : ℕ, bettiNumber ℚ X n` of `X : Type`. -/
def totalRationalBetti : ℕ := ∑ᶠ n : ℕ, bettiNumber ℚ X n

/-- Definitional expansion of `PaperLib.AlgebraicTopology.RationalHomotopy.totalRationalBetti`. -/
theorem totalRationalBetti_def : totalRationalBetti X = ∑ᶠ n : ℕ, bettiNumber ℚ X n := by rfl

/-- The total homotopical Betti number `∑ᶠ n : ℕ, homotopicalBettiNumber X n` of `X : Type`. -/
def totalHomotopicalBetti : ℕ := ∑ᶠ n : ℕ, homotopicalBettiNumber X n

/-- Definitional expansion of `PaperLib.AlgebraicTopology.RationalHomotopy.totalHomotopicalBetti`.
-/
theorem totalHomotopicalBetti_def :
    totalHomotopicalBetti X = ∑ᶠ n : ℕ, homotopicalBettiNumber X n := by rfl

/-- The rational Euler characteristic `χ_ℚ(X) = P_X(-1) ∈ ℤ` of `X : Type`. -/
@[expose] def rationalEulerChar : ℤ := (poincarePoly X).eval (-1)

/-- Definitional expansion of `PaperLib.AlgebraicTopology.RationalHomotopy.rationalEulerChar`. -/
theorem rationalEulerChar_def : rationalEulerChar X = (poincarePoly X).eval (-1) := rfl

/-- The homotopical Euler characteristic `χ^π(X) = P^π_X(-1) ∈ ℤ` of `X : Type`. -/
@[expose] def homotopicalEulerChar : ℤ := (homotopicalPoincarePoly X).eval (-1)

/-- Definitional expansion of `PaperLib.AlgebraicTopology.RationalHomotopy.homotopicalEulerChar`.
-/
theorem homotopicalEulerChar_def :
    homotopicalEulerChar X = (homotopicalPoincarePoly X).eval (-1) := rfl

@[simp] theorem eval_zero_homotopicalPoincarePoly : (homotopicalPoincarePoly X).eval 0 = 0 := by
  rw [homotopicalPoincarePoly_def]
  by_cases hfin :
      (Function.support fun n : ℕ ↦ Polynomial.monomial n (homotopicalBettiNumber X n : ℤ)).Finite
  · rw [finsum_eq_sum _ hfin, Polynomial.eval_finsetSum]
    exact Finset.sum_eq_zero fun n _ ↦ by cases n <;> simp
  · rw [finsum_of_infinite_support hfin, Polynomial.eval_zero]
end GlobalInvariantsDefs

section GlobalInvariantsBasic
variable {X : Type} [TopologicalSpace X]
@[simp, grind =] theorem coeff_poincarePoly (hX : HasFiniteRationalHomology X) (n : ℕ) :
    (poincarePoly X).coeff n = (bettiNumber ℚ X n : ℤ) := by
  rw [poincarePoly_def, coeff_hilbertPoincarePoly
    ((hasFiniteRationalHomology_iff_hasFiniteGradedDim X).mp hX) n, bettiNumber_def]

@[simp, grind =] theorem coeff_homotopicalPoincarePoly (hX : HasFiniteRationalHomotopy X) (n : ℕ) :
    (homotopicalPoincarePoly X).coeff n = (homotopicalBettiNumber X n : ℤ) :=
  coeff_finsum_monomial hX.finite_support_homotopicalBettiNumber n

@[simp] theorem eval_one_poincarePoly (hX : HasFiniteRationalHomology X) :
    (poincarePoly X).eval 1 = (totalRationalBetti X : ℤ) := by
  rw [poincarePoly_def, hilbertPoincarePoly_def, totalRationalBetti_def]
  simp only [← bettiNumber_def]; exact eval_one_finsum_monomial hX.finite_support_bettiNumber

@[simp] theorem eval_one_homotopicalPoincarePoly (hX : HasFiniteRationalHomotopy X) :
    (homotopicalPoincarePoly X).eval 1 = (totalHomotopicalBetti X : ℤ) := by
  rw [homotopicalPoincarePoly_def, totalHomotopicalBetti_def]
  exact eval_one_finsum_monomial hX.finite_support_homotopicalBettiNumber

@[simp] theorem eval_zero_poincarePoly [PathConnectedSpace X] (hX : HasFiniteRationalHomology X) :
    (poincarePoly X).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_poincarePoly hX 0,
    bettiNumber_zero_of_pathConnectedSpace, Nat.cast_one]

/-- A path-connected space with finite rational homology has `totalRationalBetti X ≥ 1`. -/
theorem one_le_totalRationalBetti [PathConnectedSpace X] (hX : HasFiniteRationalHomology X) :
    1 ≤ totalRationalBetti X := by
  obtain ⟨N, hN⟩ := hX.2; rw [totalRationalBetti_def, finsum_nat_eq_sum_range hN]
  exact (bettiNumber_zero_of_pathConnectedSpace X).symm.trans_le <|
    Finset.single_le_sum (f := bettiNumber ℚ X) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.zero_lt_succ N))

/-- A path-connected space with finite rational homology has `(poincarePoly X).eval 1 ≥ 1`. -/
theorem one_le_eval_one_poincarePoly [PathConnectedSpace X] (hX : HasFiniteRationalHomology X) :
    1 ≤ (poincarePoly X).eval 1 := by
  rw [eval_one_poincarePoly hX]; exact_mod_cast one_le_totalRationalBetti hX

/-- For a path-connected space with finite rational homology, `totalRationalBetti X = 1` iff all
positive-degree rational Betti numbers vanish. -/
theorem totalRationalBetti_eq_one_iff [PathConnectedSpace X] (hX : HasFiniteRationalHomology X) :
    totalRationalBetti X = 1 ↔ ∀ n ≥ 1, bettiNumber ℚ X n = 0 := by
  obtain ⟨N, hN⟩ := hX.2
  rw [totalRationalBetti_def, finsum_nat_eq_sum_range hN, Finset.sum_range_succ',
    bettiNumber_zero_of_pathConnectedSpace]
  refine ⟨fun hsum n hn ↦ ?_, fun hzero ↦ ?_⟩
  · have hpos : ∑ k ∈ Finset.range N, bettiNumber ℚ X (k + 1) = 0 := by omega
    rw [Finset.sum_eq_zero_iff] at hpos
    by_cases hnN : n ≤ N
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact hpos k (Finset.mem_range.mpr (by omega))
    · exact hN n (by omega)
  · have := Finset.sum_eq_zero (s := Finset.range N) fun k _ ↦ hzero (k + 1) (by omega); omega

/-- For a space with finite rational homotopy, `totalHomotopicalBetti X = 0` iff every homotopical
Betti number vanishes. -/
theorem totalHomotopicalBetti_eq_zero_iff (hX : HasFiniteRationalHomotopy X) :
    totalHomotopicalBetti X = 0 ↔ ∀ n : ℕ, homotopicalBettiNumber X n = 0 := by
  obtain ⟨N, hN⟩ := hX.exists_bound
  rw [totalHomotopicalBetti_def, finsum_nat_eq_sum_range hN, Finset.sum_eq_zero_iff]
  refine ⟨fun h n ↦ ?_, fun h n _ ↦ h n⟩
  by_cases hn : n < N + 1
  · exact h n (Finset.mem_range.mpr hn)
  · exact hN n (by omega)
end GlobalInvariantsBasic

section ContractibleEvaluations
variable (X : Type) [TopologicalSpace X] [ContractibleSpace X]
@[simp] theorem poincarePoly_of_contractibleSpace : poincarePoly X = 1 := by
  ext n; rw [coeff_poincarePoly (hasFiniteRationalHomology_of_contractibleSpace X),
    bettiNumber_of_contractibleSpace, Polynomial.coeff_one]; split_ifs <;> simp

@[simp] theorem homotopicalPoincarePoly_of_contractibleSpace : homotopicalPoincarePoly X = 0 := by
  ext n; rw [coeff_homotopicalPoincarePoly (hasFiniteRationalHomotopy_of_contractibleSpace X),
    homotopicalBettiNumber_eq_zero_of_contractibleSpace]; simp

@[simp] theorem totalRationalBetti_of_contractibleSpace : totalRationalBetti X = 1 := by
  have h := eval_one_poincarePoly (hasFiniteRationalHomology_of_contractibleSpace X)
  rw [poincarePoly_of_contractibleSpace, Polynomial.eval_one] at h; exact_mod_cast h.symm

@[simp] theorem totalHomotopicalBetti_of_contractibleSpace : totalHomotopicalBetti X = 0 :=
  (totalHomotopicalBetti_eq_zero_iff (hasFiniteRationalHomotopy_of_contractibleSpace X)).mpr
    (homotopicalBettiNumber_eq_zero_of_contractibleSpace X)

@[simp] theorem rationalEulerChar_of_contractibleSpace : rationalEulerChar X = 1 := by
  rw [rationalEulerChar_def, poincarePoly_of_contractibleSpace, Polynomial.eval_one]

@[simp] theorem homotopicalEulerChar_of_contractibleSpace : homotopicalEulerChar X = 0 := by
  rw [homotopicalEulerChar_def, homotopicalPoincarePoly_of_contractibleSpace, Polynomial.eval_zero]
end ContractibleEvaluations

/-! ### Homotopy and Weak Homotopy Invariance of Global Invariants -/
section HomologyInvariance
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
/-- A rational homology equivalence preserves the rational Poincaré polynomial. -/
theorem poincarePoly_eq_of_isFieldHomologyEquiv {f : C(X, Y)} (hf : f.IsFieldHomologyEquiv ℚ) :
    poincarePoly X = poincarePoly Y :=
  TauCeti.hilbertPoincarePoly_congr_equiv fun n ↦ hf.singularHomologyLinearEquiv n

/-- A rational homology equivalence preserves the total rational Betti number. -/
theorem totalRationalBetti_eq_of_isFieldHomologyEquiv {f : C(X, Y)}
    (hf : f.IsFieldHomologyEquiv ℚ) :
    totalRationalBetti X = totalRationalBetti Y :=
  finsum_congr fun n ↦ hf.bettiNumber_eq n

/-- A rational homology equivalence preserves the rational Euler characteristic. -/
theorem rationalEulerChar_eq_of_isFieldHomologyEquiv {f : C(X, Y)}
    (hf : f.IsFieldHomologyEquiv ℚ) :
    rationalEulerChar X = rationalEulerChar Y :=
  congrArg (Polynomial.eval (-1)) (poincarePoly_eq_of_isFieldHomologyEquiv hf)

/-- A weak homotopy equivalence preserves the rational Poincaré polynomial. -/
theorem poincarePoly_eq_of_isWeakHomotopyEquivalence {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquivalence) : poincarePoly X = poincarePoly Y :=
  poincarePoly_eq_of_isFieldHomologyEquiv (hf.isFieldHomologyEquiv ℚ)

/-- A weak homotopy equivalence preserves the total rational Betti number. -/
theorem totalRationalBetti_eq_of_isWeakHomotopyEquivalence {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquivalence) :
    totalRationalBetti X = totalRationalBetti Y :=
  totalRationalBetti_eq_of_isFieldHomologyEquiv (hf.isFieldHomologyEquiv ℚ)

/-- A weak homotopy equivalence preserves the rational Euler characteristic. -/
theorem rationalEulerChar_eq_of_isWeakHomotopyEquivalence {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquivalence) :
    rationalEulerChar X = rationalEulerChar Y :=
  rationalEulerChar_eq_of_isFieldHomologyEquiv (hf.isFieldHomologyEquiv ℚ)

/-- A homotopy equivalence preserves the rational Poincaré polynomial. -/
theorem poincarePoly_eq_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) :
    poincarePoly X = poincarePoly Y :=
  poincarePoly_eq_of_isFieldHomologyEquiv (e.isFieldHomologyEquiv ℚ)

/-- A homotopy equivalence preserves the total rational Betti number. -/
theorem totalRationalBetti_eq_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) :
    totalRationalBetti X = totalRationalBetti Y :=
  totalRationalBetti_eq_of_isFieldHomologyEquiv (e.isFieldHomologyEquiv ℚ)

/-- A homotopy equivalence preserves the rational Euler characteristic. -/
theorem rationalEulerChar_eq_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) :
    rationalEulerChar X = rationalEulerChar Y :=
  rationalEulerChar_eq_of_isFieldHomologyEquiv (e.isFieldHomologyEquiv ℚ)
end HomologyInvariance
section HomotopyInvariance
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [PathConnectedSpace X] [PathConnectedSpace Y]
/-- A weak homotopy equivalence between path-connected spaces preserves `homotopicalPoincarePoly`.
-/
theorem homotopicalPoincarePoly_eq_of_isWeakHomotopyEquivalence {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquivalence) :
    homotopicalPoincarePoly X = homotopicalPoincarePoly Y :=
  finsum_congr fun n ↦ by
    rw [homotopicalBettiNumber_eq_of_isWeakHomotopyEquivalence hf n]

/-- A weak homotopy equivalence between path-connected spaces preserves `totalHomotopicalBetti`. -/
theorem totalHomotopicalBetti_eq_of_isWeakHomotopyEquivalence {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquivalence) :
    totalHomotopicalBetti X = totalHomotopicalBetti Y :=
  finsum_congr fun n ↦ homotopicalBettiNumber_eq_of_isWeakHomotopyEquivalence hf n

/-- A weak homotopy equivalence between path-connected spaces preserves `homotopicalEulerChar`. -/
theorem homotopicalEulerChar_eq_of_isWeakHomotopyEquivalence {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquivalence) :
    homotopicalEulerChar X = homotopicalEulerChar Y :=
  congrArg (Polynomial.eval (-1)) (homotopicalPoincarePoly_eq_of_isWeakHomotopyEquivalence hf)

/-- A homotopy equivalence between path-connected spaces preserves `homotopicalPoincarePoly`. -/
theorem homotopicalPoincarePoly_eq_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) :
    homotopicalPoincarePoly X = homotopicalPoincarePoly Y :=
  homotopicalPoincarePoly_eq_of_isWeakHomotopyEquivalence e.isWeakHomotopyEquivalence

/-- A homotopy equivalence between path-connected spaces preserves `totalHomotopicalBetti`. -/
theorem totalHomotopicalBetti_eq_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) :
    totalHomotopicalBetti X = totalHomotopicalBetti Y :=
  totalHomotopicalBetti_eq_of_isWeakHomotopyEquivalence e.isWeakHomotopyEquivalence

/-- A homotopy equivalence between path-connected spaces preserves `homotopicalEulerChar`. -/
theorem homotopicalEulerChar_eq_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) :
    homotopicalEulerChar X = homotopicalEulerChar Y :=
  homotopicalEulerChar_eq_of_isWeakHomotopyEquivalence e.isWeakHomotopyEquivalence
end HomotopyInvariance

/-! ### Binary, Finite Indexed Product, and Power-Space Formulas -/
section BinaryProducts
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
/-- Multiplicativity of rational Poincaré polynomials on binary products. -/
theorem poincarePoly_prod (hX : HasFiniteRationalHomology X) (hY : HasFiniteRationalHomology Y) :
    poincarePoly (X × Y) = poincarePoly X * poincarePoly Y := by
  ext n
  rw [coeff_poincarePoly (hX.prod hY), bettiNumber_prod_eq_sum_antidiagonal ℚ X Y hX.1 hY.1 n,
    Polynomial.coeff_mul, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [coeff_poincarePoly hX, coeff_poincarePoly hY, Nat.cast_mul]

/-- Multiplicativity of `eval 1` of rational Poincaré polynomials on binary products. -/
theorem eval_one_poincarePoly_prod (hX : HasFiniteRationalHomology X)
    (hY : HasFiniteRationalHomology Y) :
    (poincarePoly (X × Y)).eval 1 = (poincarePoly X).eval 1 * (poincarePoly Y).eval 1 := by
  rw [poincarePoly_prod hX hY, Polynomial.eval_mul]

/-- Multiplicativity of total rational Betti numbers on binary products. -/
theorem totalRationalBetti_prod (hX : HasFiniteRationalHomology X)
    (hY : HasFiniteRationalHomology Y) :
    totalRationalBetti (X × Y) = totalRationalBetti X * totalRationalBetti Y := by
  have h := eval_one_poincarePoly_prod hX hY
  rw [eval_one_poincarePoly (hX.prod hY), eval_one_poincarePoly hX,
    eval_one_poincarePoly hY, ← Nat.cast_mul] at h; exact_mod_cast h

/-- Multiplicativity of rational Euler characteristics on binary products. -/
theorem rationalEulerChar_prod (hX : HasFiniteRationalHomology X)
    (hY : HasFiniteRationalHomology Y) :
    rationalEulerChar (X × Y) = rationalEulerChar X * rationalEulerChar Y := by
  simp only [rationalEulerChar_def, poincarePoly_prod hX hY, Polynomial.eval_mul]
variable [PathConnectedSpace X] [PathConnectedSpace Y]
/-- Additivity of homotopical Poincaré polynomials on binary products of path-connected spaces. -/
theorem homotopicalPoincarePoly_prod (hX : HasFiniteRationalHomotopy X)
    (hY : HasFiniteRationalHomotopy Y) :
    homotopicalPoincarePoly (X × Y) = homotopicalPoincarePoly X + homotopicalPoincarePoly Y := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X); obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  ext n
  rw [coeff_homotopicalPoincarePoly (hX.prod hY), Polynomial.coeff_add,
    coeff_homotopicalPoincarePoly hX, coeff_homotopicalPoincarePoly hY,
    homotopicalBettiNumber_prod (hX.finite_piOne x) (hY.finite_piOne y)
      (hX.finite_pi x) (hY.finite_pi y) n, Nat.cast_add]

/-- Additivity of `eval 1` of homotopical Poincaré polynomials on binary products. -/
theorem eval_one_homotopicalPoincarePoly_prod (hX : HasFiniteRationalHomotopy X)
    (hY : HasFiniteRationalHomotopy Y) : (homotopicalPoincarePoly (X × Y)).eval 1 =
      (homotopicalPoincarePoly X).eval 1 + (homotopicalPoincarePoly Y).eval 1 := by
  rw [homotopicalPoincarePoly_prod hX hY, Polynomial.eval_add]

/-- Additivity of total homotopical Betti numbers on binary products of path-connected spaces. -/
theorem totalHomotopicalBetti_prod (hX : HasFiniteRationalHomotopy X)
    (hY : HasFiniteRationalHomotopy Y) :
    totalHomotopicalBetti (X × Y) = totalHomotopicalBetti X + totalHomotopicalBetti Y := by
  have h := eval_one_homotopicalPoincarePoly_prod hX hY
  rw [eval_one_homotopicalPoincarePoly (hX.prod hY), eval_one_homotopicalPoincarePoly hX,
    eval_one_homotopicalPoincarePoly hY, ← Nat.cast_add] at h; exact_mod_cast h

/-- Additivity of homotopical Euler characteristics on binary products of path-connected spaces. -/
theorem homotopicalEulerChar_prod (hX : HasFiniteRationalHomotopy X)
    (hY : HasFiniteRationalHomotopy Y) :
    homotopicalEulerChar (X × Y) = homotopicalEulerChar X + homotopicalEulerChar Y := by
  simp only [homotopicalEulerChar_def, homotopicalPoincarePoly_prod hX hY, Polynomial.eval_add]
end BinaryProducts

section FiniteIndexedProducts
variable {ι : Type} [Fintype ι] {Z : ι → Type} [∀ i, TopologicalSpace (Z i)]
/-- Multiplicativity of rational Poincaré polynomials on finite indexed products. -/
theorem poincarePoly_pi (hZ : ∀ i, HasFiniteRationalHomology (Z i)) :
    poincarePoly (∀ i, Z i) = ∏ i : ι, poincarePoly (Z i) :=
  Fintype.induction_empty_option (P := fun α _ ↦
    ∀ (W : α → Type) [∀ i, TopologicalSpace (W i)], (∀ i, HasFiniteRationalHomology (W i)) →
      poincarePoly (∀ i, W i) = ∏ i : α, poincarePoly (W i))
    (fun β γ _ e ih W _ hW ↦ by
      let _ : Fintype β := Fintype.ofEquiv γ e.symm
      rw [← poincarePoly_eq_of_homotopyEquiv (Homeomorph.piCongrLeft (Y := W) e).toHomotopyEquiv,
        ih (fun i ↦ W (e i)) (fun i ↦ hW (e i)),
        Fintype.prod_equiv e (fun i ↦ poincarePoly (W (e i))) (fun j ↦ poincarePoly (W j))
          (fun _ ↦ rfl)])
    (fun _ _ _ ↦ by simp)
    (fun β _ ih W _ hW ↦ by
      rw [poincarePoly_eq_of_homotopyEquiv (piOptionHomeomorph W).toHomotopyEquiv,
        poincarePoly_prod (hW none) (HasFiniteRationalHomology.pi fun i ↦ hW (some i)),
        ih (fun i ↦ W (some i)) (fun i ↦ hW (some i)), Fintype.prod_option]) ι Z hZ

/-- Multiplicativity of `eval 1` of rational Poincaré polynomials on finite indexed products. -/
theorem eval_one_poincarePoly_pi (hZ : ∀ i, HasFiniteRationalHomology (Z i)) :
    (poincarePoly (∀ i, Z i)).eval 1 = ∏ i : ι, (poincarePoly (Z i)).eval 1 := by
  rw [poincarePoly_pi hZ, Polynomial.eval_prod]

/-- Multiplicativity of total rational Betti numbers on finite indexed products. -/
theorem totalRationalBetti_pi (hZ : ∀ i, HasFiniteRationalHomology (Z i)) :
    totalRationalBetti (∀ i, Z i) = ∏ i : ι, totalRationalBetti (Z i) := by
  have h := eval_one_poincarePoly_pi hZ
  rw [eval_one_poincarePoly (HasFiniteRationalHomology.pi hZ), show
    (∏ i : ι, (poincarePoly (Z i)).eval 1) = ((∏ i : ι, totalRationalBetti (Z i) : ℕ) : ℤ) by
      rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun i _ ↦ eval_one_poincarePoly (hZ i)] at h
  exact_mod_cast h

/-- Multiplicativity of rational Euler characteristics on finite indexed products. -/
theorem rationalEulerChar_pi (hZ : ∀ i, HasFiniteRationalHomology (Z i)) :
    rationalEulerChar (∀ i, Z i) = ∏ i : ι, rationalEulerChar (Z i) := by
  simp only [rationalEulerChar_def, poincarePoly_pi hZ, Polynomial.eval_prod]
variable [∀ i, PathConnectedSpace (Z i)]
/-- Additivity of homotopical Poincaré polynomials on finite indexed products of path-connected
spaces. -/
theorem homotopicalPoincarePoly_pi (hZ : ∀ i, HasFiniteRationalHomotopy (Z i)) :
    homotopicalPoincarePoly (∀ i, Z i) = ∑ i : ι, homotopicalPoincarePoly (Z i) :=
  Fintype.induction_empty_option (P := fun α _ ↦
    ∀ (W : α → Type) [∀ i, TopologicalSpace (W i)] [∀ i, PathConnectedSpace (W i)],
      (∀ i, HasFiniteRationalHomotopy (W i)) →
        homotopicalPoincarePoly (∀ i, W i) = ∑ i : α, homotopicalPoincarePoly (W i))
    (fun β γ _ e ih W _ _ hW ↦ by
      let _ : Fintype β := Fintype.ofEquiv γ e.symm
      rw [← homotopicalPoincarePoly_eq_of_homotopyEquiv
          (Homeomorph.piCongrLeft (Y := W) e).toHomotopyEquiv,
        ih (fun i ↦ W (e i)) (fun i ↦ hW (e i)),
        Fintype.sum_equiv e (fun i ↦ homotopicalPoincarePoly (W (e i)))
          (fun j ↦ homotopicalPoincarePoly (W j)) (fun _ ↦ rfl)])
    (fun _ _ _ _ ↦ by simp)
    (fun β _ ih W _ _ hW ↦ by
      rw [homotopicalPoincarePoly_eq_of_homotopyEquiv (piOptionHomeomorph W).toHomotopyEquiv,
        homotopicalPoincarePoly_prod (hW none) (HasFiniteRationalHomotopy.pi fun i ↦ hW (some i)),
        ih (fun i ↦ W (some i)) (fun i ↦ hW (some i)), Fintype.sum_option]) ι Z hZ

/-- Additivity of `eval 1` of homotopical Poincaré polynomials on finite indexed products. -/
theorem eval_one_homotopicalPoincarePoly_pi (hZ : ∀ i, HasFiniteRationalHomotopy (Z i)) :
    (homotopicalPoincarePoly (∀ i, Z i)).eval 1 =
      ∑ i : ι, (homotopicalPoincarePoly (Z i)).eval 1 := by
  rw [homotopicalPoincarePoly_pi hZ, Polynomial.eval_finsetSum]

/-- Additivity of total homotopical Betti numbers on finite indexed products. -/
theorem totalHomotopicalBetti_pi (hZ : ∀ i, HasFiniteRationalHomotopy (Z i)) :
    totalHomotopicalBetti (∀ i, Z i) = ∑ i : ι, totalHomotopicalBetti (Z i) := by
  have h := eval_one_homotopicalPoincarePoly_pi hZ
  rw [eval_one_homotopicalPoincarePoly (HasFiniteRationalHomotopy.pi hZ), show
    (∑ i : ι, (homotopicalPoincarePoly (Z i)).eval 1) =
      ((∑ i : ι, totalHomotopicalBetti (Z i) : ℕ) : ℤ) by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ eval_one_homotopicalPoincarePoly (hZ i)] at h
  exact_mod_cast h

/-- Additivity of homotopical Euler characteristics on finite indexed products. -/
theorem homotopicalEulerChar_pi (hZ : ∀ i, HasFiniteRationalHomotopy (Z i)) :
    homotopicalEulerChar (∀ i, Z i) = ∑ i : ι, homotopicalEulerChar (Z i) := by
  simp only [homotopicalEulerChar_def, homotopicalPoincarePoly_pi hZ, Polynomial.eval_finsetSum]
end FiniteIndexedProducts

section PowerSpaces
variable {X : Type} [TopologicalSpace X]
/-- Rational Poincaré polynomial of `Fin n → X`. -/
theorem poincarePoly_fin_fun (hX : HasFiniteRationalHomology X) (n : ℕ) :
    poincarePoly (Fin n → X) = (poincarePoly X) ^ n := by
  rw [poincarePoly_pi fun _ : Fin n ↦ hX, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Total rational Betti number of `Fin n → X`. -/
theorem totalRationalBetti_fin_fun (hX : HasFiniteRationalHomology X) (n : ℕ) :
    totalRationalBetti (Fin n → X) = (totalRationalBetti X) ^ n := by
  rw [totalRationalBetti_pi fun _ : Fin n ↦ hX, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Rational Euler characteristic of `Fin n → X`. -/
theorem rationalEulerChar_fin_fun (hX : HasFiniteRationalHomology X) (n : ℕ) :
    rationalEulerChar (Fin n → X) = (rationalEulerChar X) ^ n := by
  rw [rationalEulerChar_pi fun _ : Fin n ↦ hX, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
variable [PathConnectedSpace X]
/-- Homotopical Poincaré polynomial of `Fin n → X`. -/
theorem homotopicalPoincarePoly_fin_fun (hX : HasFiniteRationalHomotopy X) (n : ℕ) :
    homotopicalPoincarePoly (Fin n → X) = (n : Polynomial ℤ) * homotopicalPoincarePoly X := by
  rw [homotopicalPoincarePoly_pi fun _ : Fin n ↦ hX, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- Total homotopical Betti number of `Fin n → X`. -/
theorem totalHomotopicalBetti_fin_fun (hX : HasFiniteRationalHomotopy X) (n : ℕ) :
    totalHomotopicalBetti (Fin n → X) = n * totalHomotopicalBetti X := by
  rw [totalHomotopicalBetti_pi fun _ : Fin n ↦ hX, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Homotopical Euler characteristic of `Fin n → X`. -/
theorem homotopicalEulerChar_fin_fun (hX : HasFiniteRationalHomotopy X) (n : ℕ) :
    homotopicalEulerChar (Fin n → X) = (n : ℤ) * homotopicalEulerChar X := by
  rw [homotopicalEulerChar_pi fun _ : Fin n ↦ hX, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
end PowerSpaces

/-! ### Non-Vacuity and Separation Witnesses -/
section Witnesses
/-- Positive witness on `PUnit` for `IsRationallyElliptic` and its global invariants. -/
theorem isRationallyElliptic_punit :
    IsRationallyElliptic PUnit ∧ poincarePoly PUnit = 1 ∧ homotopicalPoincarePoly PUnit = 0 ∧
      totalRationalBetti PUnit = 1 ∧ totalHomotopicalBetti PUnit = 0 :=
  ⟨isRationallyElliptic_of_contractibleSpace PUnit, poincarePoly_of_contractibleSpace PUnit,
    homotopicalPoincarePoly_of_contractibleSpace PUnit,
    totalRationalBetti_of_contractibleSpace PUnit,
    totalHomotopicalBetti_of_contractibleSpace PUnit⟩

/-- Positive non-vacuity witness on a `[Nontrivial]` topological space: `ℝ` is rationally
elliptic. -/
theorem isRationallyElliptic_real : IsRationallyElliptic ℝ :=
  isRationallyElliptic_of_contractibleSpace ℝ

/-- Negative non-vacuity witness: the discrete space `ℕ` does not have finite rational homology. -/
theorem not_hasFiniteRationalHomology_nat : ¬HasFiniteRationalHomology ℕ := by
  classical
  intro h; have := h.1 0
  have : Module.Finite ℚ (⨁ _ : ZerothHomotopy (TopCat.of ℕ), ℚ) := Module.Finite.equiv
    (((TopCat.of ℕ).singularHomology₀Iso (ModuleCat.of ℚ ℚ) ≪≫
      ModuleCat.coprodIsoDirectSum _).toLinearEquiv)
  have hlt := Module.rank_lt_aleph0 ℚ (⨁ _ : ZerothHomotopy (TopCat.of ℕ), ℚ)
  rw [rank_directSum, Module.rank_self, Cardinal.sum_const', mul_one] at hlt
  have : TotallyDisconnectedSpace (TopCat.of ℕ) := inferInstanceAs (TotallyDisconnectedSpace ℕ)
  exact not_lt_of_ge (Cardinal.mk_nat ▸ Cardinal.mk_le_of_injective
    (ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace (X := TopCat.of ℕ))) hlt

/-- Negative non-vacuity witness: the discrete space `ℕ` is not rationally elliptic. -/
theorem not_isRationallyElliptic_nat : ¬IsRationallyElliptic ℕ :=
  fun h ↦ not_hasFiniteRationalHomology_nat h.hasFiniteRationalHomology

/-- Negative witness criterion: a space with a non-abelian fundamental group at some basepoint is
not rationally elliptic. -/
theorem not_isRationallyElliptic_of_mul_comm_false {X : Type} [TopologicalSpace X]
    (x : X) (a b : FundamentalGroup X x) (hab : a * b ≠ b * a) : ¬IsRationallyElliptic X :=
  fun hX ↦ hab (hX.comm_fundamentalGroup x a b)
end Witnesses

/-! ### The Hilali Conjecture -/
section HilaliConjecture
/-- Object-wise Hilali inequality `totalHomotopicalBetti X ≤ totalRationalBetti X`. -/
def HilaliConjectureFor (X : Type) [TopologicalSpace X] : Prop :=
  totalHomotopicalBetti X ≤ totalRationalBetti X

/-- Definitional expansion of `PaperLib.AlgebraicTopology.RationalHomotopy.HilaliConjectureFor`.
-/
theorem hilaliConjectureFor_def (X : Type) [TopologicalSpace X] :
    HilaliConjectureFor X = (totalHomotopicalBetti X ≤ totalRationalBetti X) := by rfl

@[grind =] theorem hilaliConjectureFor_iff (X : Type) [TopologicalSpace X] :
    HilaliConjectureFor X ↔ totalHomotopicalBetti X ≤ totalRationalBetti X := by exact Iff.rfl

/-- Strict object-wise Hilali inequality `totalHomotopicalBetti X < totalRationalBetti X`. -/
def StrictHilaliConjectureFor (X : Type) [TopologicalSpace X] : Prop :=
  totalHomotopicalBetti X < totalRationalBetti X

/-- Definitional expansion of
`PaperLib.AlgebraicTopology.RationalHomotopy.StrictHilaliConjectureFor`. -/
theorem strictHilaliConjectureFor_def (X : Type) [TopologicalSpace X] :
    StrictHilaliConjectureFor X = (totalHomotopicalBetti X < totalRationalBetti X) := by rfl

@[grind =] theorem strictHilaliConjectureFor_iff (X : Type) [TopologicalSpace X] :
    StrictHilaliConjectureFor X ↔ totalHomotopicalBetti X < totalRationalBetti X := by exact Iff.rfl

/-- The strict Hilali inequality implies the non-strict Hilali inequality. -/
theorem StrictHilaliConjectureFor.hilaliConjectureFor {X : Type} [TopologicalSpace X]
    (hX : StrictHilaliConjectureFor X) : HilaliConjectureFor X := le_of_lt hX

/-- **The Hilali Conjecture**: every simply connected rationally elliptic topological space `X`
satisfies `∑_n dim_ℚ (π_n(X) ⊗ ℚ) ≤ ∑_n dim_ℚ H_n(X; ℚ)`. -/
def HilaliConjecture : Prop :=
  ∀ (X : Type) [TopologicalSpace X],
    SimplyConnectedSpace X → IsRationallyElliptic X → HilaliConjectureFor X

/-- Definitional expansion of `PaperLib.AlgebraicTopology.RationalHomotopy.HilaliConjecture`. -/
theorem hilaliConjecture_def :
    HilaliConjecture = ∀ (X : Type) [TopologicalSpace X],
      SimplyConnectedSpace X → IsRationallyElliptic X → HilaliConjectureFor X := by rfl

@[grind =] theorem hilaliConjecture_iff :
    HilaliConjecture ↔ ∀ (X : Type) [TopologicalSpace X],
      SimplyConnectedSpace X → IsRationallyElliptic X → HilaliConjectureFor X := by exact Iff.rfl

/-- Polynomial `eval 1` reformulation of `HilaliConjectureFor`. -/
theorem hilaliConjectureFor_iff_eval_one_le {X : Type} [TopologicalSpace X]
    (hH : HasFiniteRationalHomology X) (hπ : HasFiniteRationalHomotopy X) :
    HilaliConjectureFor X ↔ (homotopicalPoincarePoly X).eval 1 ≤ (poincarePoly X).eval 1 := by
  rw [hilaliConjectureFor_iff, eval_one_homotopicalPoincarePoly hπ, eval_one_poincarePoly hH]
  exact_mod_cast Iff.rfl

/-- Polynomial `eval 1` reformulation of `StrictHilaliConjectureFor`. -/
theorem strictHilaliConjectureFor_iff_eval_one_lt {X : Type} [TopologicalSpace X]
    (hH : HasFiniteRationalHomology X) (hπ : HasFiniteRationalHomotopy X) :
    StrictHilaliConjectureFor X ↔ (homotopicalPoincarePoly X).eval 1 < (poincarePoly X).eval 1 := by
  rw [strictHilaliConjectureFor_iff, eval_one_homotopicalPoincarePoly hπ, eval_one_poincarePoly hH]
  exact_mod_cast Iff.rfl

/-- A weak homotopy equivalence between path-connected spaces preserves `HilaliConjectureFor`. -/
theorem hilaliConjectureFor_iff_of_isWeakHomotopyEquivalence {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y]
    {f : C(X, Y)} (hf : f.IsWeakHomotopyEquivalence) :
    HilaliConjectureFor X ↔ HilaliConjectureFor Y := by
  rw [hilaliConjectureFor_iff, hilaliConjectureFor_iff,
    totalHomotopicalBetti_eq_of_isWeakHomotopyEquivalence hf,
    totalRationalBetti_eq_of_isWeakHomotopyEquivalence hf]

/-- A homotopy equivalence between path-connected spaces preserves `HilaliConjectureFor`. -/
theorem hilaliConjectureFor_iff_of_homotopyEquiv {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) : HilaliConjectureFor X ↔ HilaliConjectureFor Y :=
  hilaliConjectureFor_iff_of_isWeakHomotopyEquivalence e.isWeakHomotopyEquivalence

/-- A weak homotopy equivalence between path-connected spaces preserves
`StrictHilaliConjectureFor`. -/
theorem strictHilaliConjectureFor_iff_of_isWeakHomotopyEquivalence {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y]
    {f : C(X, Y)} (hf : f.IsWeakHomotopyEquivalence) :
    StrictHilaliConjectureFor X ↔ StrictHilaliConjectureFor Y := by
  rw [strictHilaliConjectureFor_iff, strictHilaliConjectureFor_iff,
    totalHomotopicalBetti_eq_of_isWeakHomotopyEquivalence hf,
    totalRationalBetti_eq_of_isWeakHomotopyEquivalence hf]

/-- A homotopy equivalence between path-connected spaces preserves `StrictHilaliConjectureFor`. -/
theorem strictHilaliConjectureFor_iff_of_homotopyEquiv {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    StrictHilaliConjectureFor X ↔ StrictHilaliConjectureFor Y :=
  strictHilaliConjectureFor_iff_of_isWeakHomotopyEquivalence e.isWeakHomotopyEquivalence

/-- Every contractible space satisfies `StrictHilaliConjectureFor`. -/
theorem strictHilaliConjectureFor_of_contractibleSpace (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] : StrictHilaliConjectureFor X := by
  rw [strictHilaliConjectureFor_iff, totalHomotopicalBetti_of_contractibleSpace,
    totalRationalBetti_of_contractibleSpace]; omega

/-- Every contractible space satisfies `HilaliConjectureFor`. -/
theorem hilaliConjectureFor_of_contractibleSpace (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] : HilaliConjectureFor X :=
  (strictHilaliConjectureFor_of_contractibleSpace X).hilaliConjectureFor

/-- The strict Hilali inequality is closed under binary products of rationally elliptic spaces. -/
theorem StrictHilaliConjectureFor.prod {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsRationallyElliptic X) (hY : IsRationallyElliptic Y)
    (hSX : StrictHilaliConjectureFor X) (hSY : StrictHilaliConjectureFor Y) :
    StrictHilaliConjectureFor (X × Y) := by
  have := hX.pathConnectedSpace; have := hY.pathConnectedSpace
  rw [strictHilaliConjectureFor_iff,
    totalHomotopicalBetti_prod hX.hasFiniteRationalHomotopy hY.hasFiniteRationalHomotopy,
    totalRationalBetti_prod hX.hasFiniteRationalHomology hY.hasFiniteRationalHomology]
  have := one_le_totalRationalBetti hX.hasFiniteRationalHomology
  have := one_le_totalRationalBetti hY.hasFiniteRationalHomology
  rw [strictHilaliConjectureFor_iff] at hSX hSY; nlinarith

/-- Conditional consequence of `HilaliConjecture`: for every simply connected rationally elliptic
space `X`, `(totalRationalBetti X : ℝ) ≠ 0` and the homotopical-to-homological ratio lies in
`Set.Icc (0 : ℝ) 1`. -/
theorem hilaliConjecture_homotopyRatio_mem_Icc (hHil : HilaliConjecture)
    (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] (hX : IsRationallyElliptic X) :
    ((totalHomotopicalBetti X : ℝ) / (totalRationalBetti X : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ∧
      (totalRationalBetti X : ℝ) ≠ 0 := by
  have hle : totalHomotopicalBetti X ≤ totalRationalBetti X := hHil X inferInstance hX
  have h1 : 1 ≤ totalRationalBetti X := one_le_totalRationalBetti hX.hasFiniteRationalHomology
  have hpos : (0 : ℝ) < (totalRationalBetti X : ℝ) := by exact_mod_cast (by omega : 0 < _)
  refine ⟨⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hpos), (div_le_one hpos).mpr ?_⟩,
    ne_of_gt hpos⟩
  exact_mod_cast hle
end HilaliConjecture
end PaperLib.AlgebraicTopology.RationalHomotopy
