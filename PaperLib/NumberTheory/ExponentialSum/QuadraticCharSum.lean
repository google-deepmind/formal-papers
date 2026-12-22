/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.FunctionFieldWeil
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.Extension.Radical
import TauCeti.FieldTheory.FunctionField.Radical.Genus
import TauCeti.FieldTheory.Kummer.Extension

/-!
# Weil's Bound for Quadratic Character Sums over Finite Fields

This module proves Weil's square-root cancellation bound for polynomial character sums of the
quadratic character over an arbitrary finite field `F` of odd characteristic, established
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via the
Hasse--Weil theorem for algebraic function fields
(`TauCeti.abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt`) and the Kummer superelliptic
genus formula (`TauCeti.two_mul_genus_eq_of_pow_eq_of_squarefree`).

For a finite field `F` with `ringChar F ≠ 2` and a polynomial `f ∈ F[X]` of positive degree `d ≥ 1`:
1. If `f` is squarefree, adjoining `y` with `y^2 = f(X)` to `F(X)` defines a geometric quadratic
   function field extension `K / F` of genus `g` satisfying `2g = d - gcd(2, d)`. Counting rational
   places of `K` over finite degree-1 places `X - x` via Kummer's theorem matches
   `|F| + ∑_{x ∈ F} χ_F(f(x))`, and controlling the fibre over `∞` yields
   `|∑_{x ∈ F} χ_F(f(x))| ≤ (d - 1) √|F|`.
2. More generally, whenever the monic normalization `C f.leadingCoeff⁻¹ * f` is not a square in
   `F[X]`, factoring `C f.leadingCoeff⁻¹ * f = g^2 * f₁` with `f₁` squarefree of degree `d₁ ≥ 1`
   and bounding the at most `deg g` roots of `g` yields the full Weil bound
   `|∑_{x ∈ F} χ_F(f(x))| ≤ (d - 1) √|F|`, together with the affine plane double-cover corollary
   `||{(x, y) ∈ F × F | y^2 = f(x)}| - |F|| ≤ (d - 1) √|F|`.

## Main results

* `PaperLib.Polynomial.abs_sum_quadraticChar_eval_le_of_squarefree`: Weil's bound
  `|(∑ x : F, quadraticChar F (f.eval x) : ℝ)| ≤ (f.natDegree - 1 : ℝ) * Real.sqrt (Nat.card F)`
  for squarefree `f ∈ F[X]` with `1 ≤ f.natDegree` and `ringChar F ≠ 2`.
* `PaperLib.Polynomial.abs_sum_quadraticChar_eval_le`: Weil's bound for any `f ∈ F[X]` with
  `1 ≤ f.natDegree` and `¬ IsSquare (C f.leadingCoeff⁻¹ * f)` (with `Nat.card F`).
* `PaperLib.Polynomial.abs_fintype_sum_quadraticChar_eval_le`: `Fintype.card F` form of
  `PaperLib.Polynomial.abs_sum_quadraticChar_eval_le`.
* `PaperLib.Polynomial.abs_natCard_doubleCover_sub_card_le`: sharp Hasse--Weil point-count bound
  `|(Nat.card {p : F × F // p.2 ^ 2 = f.eval p.1} : ℝ) - Nat.card F| ≤ (f.natDegree - 1) * √|F|`
  for affine hyperelliptic/double-cover plane curves over `[Field F] [Finite F]`.
* `PaperLib.Polynomial.counterexample_square_poly_quadraticChar_sum_zmod_five`: sharpness
  counterexample over `ZMod 5` showing that the non-square hypothesis on `C f.leadingCoeff⁻¹ * f`
  cannot be dropped.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997, Theorem 5.41,
  `doi:10.1017/cbo9780511525926`.
* W. M. Schmidt, *Equations over Finite Fields: An Elementary Approach*, Lecture Notes in
  Mathematics 536, Springer, 1976, `doi:10.1007/bfb0080437`.
* A. Weil, *On Some Exponential Sums*, Proc. Natl. Acad. Sci. USA **34** (1948), no. 5,
  204–207, `doi:10.1073/pnas.34.5.204`.
* Bence Csajbók, Zoltán Lóránt Nagy, *Small complete 3-term progression free sets in cyclic
  groups and vector spaces*, arXiv:2606.30186 (2026) (source licensed under CC BY 4.0).

## Tags

quadratic character, Weil bound, character sum, finite field, hyperelliptic curve
-/

public section

open Polynomial TauCeti
open scoped BigOperators IntermediateField

namespace PaperLib.Polynomial

section Helpers

private lemma card_degOneFibre_adicOfIrreducible_X_sub_C
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    [Algebra F K] [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K]
    [FiniteDimensional (RatFunc F) K] [DecidableEq (Place F (RatFunc F))]
    (hchar : ringChar F ≠ 2) {f : F[X]} (hf : Squarefree f)
    {y : K} (hgen : (RatFunc F)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) f))
    (hmin : minpoly (RatFunc F) y = X ^ 2 - C (algebraMap F[X] (RatFunc F) f))
    (hfin : Module.finrank (RatFunc F) K = 2)
    (S₁ : Finset (Place F K)) (hS₁ : ∀ Q : Place F K, Q ∈ S₁ ↔ Q.degree = 1) (x : F) :
    ((S₁.filter (fun Q : Place F K ↦ Q.restrict F (RatFunc F) =
        Place.adicOfIrreducible (irreducible_X_sub_C x))).card : ℤ) =
      quadraticChar F (f.eval x) + 1 := by
  classical
  have h2F : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  have hK : IsFunctionField F K := hF.finite_extension
  set u : RatFunc F := algebraMap F[X] (RatFunc F) f
  set P := Place.adicOfIrreducible (irreducible_X_sub_C x)
  have hP_deg : P.degree = 1 := Place.degree_adicOfIrreducible_X_sub_C x
  have hQ_deg_iff : ∀ Q : Place F K, Q.restrict F (RatFunc F) = P →
      (Q.degree = 1 ↔ Place.relativeDegree F (RatFunc F) Q = 1) := fun Q hQr ↦ by
    rw [Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q, hQr, hP_deg, one_mul]
  -- Case 1: `f(x) = 0`, so `P` is totally ramified with a unique degree-1 place above it.
  by_cases hfx0 : f.eval x = 0
  · rw [hfx0, quadraticChar_zero, zero_add]
    have hdvd : X - C x ∣ f := dvd_iff_isRoot.mpr hfx0
    have hPord : P.ord u = 1 := by
      change (Place.adicOfIrreducible (irreducible_X_sub_C x)).ord
        (algebraMap F[X] (RatFunc F) f) = 1
      rw [Place.ord_adicOfIrreducible_algebraMap_of_squarefree (irreducible_X_sub_C x) hf,
        ite_eq_left_iff.mpr fun hnd ↦ absurd hdvd hnd]
    obtain ⟨Q₀, hQ₀⟩ := Place.restrict_surjective_of_finiteDimensional (k' := F) (F' := K) hF hK P
    have hQ₀' : Q₀.restrict F (RatFunc F) = P := hQ₀
    have hram := Place.isTotallyRamified_of_pow_eq_of_gcd_ord_eq_one (P' := Q₀) F (RatFunc F)
      hfin hy (by decide) (by rw [hQ₀', hPord]; rfl)
    have hQ₀_deg : Q₀.degree = 1 :=
      (hQ_deg_iff Q₀ hQ₀').mpr (Place.relativeDegree_eq_one_of_isTotallyRamified F (RatFunc F) hram)
    have hfil_eq : S₁.filter (fun Q : Place F K ↦ Q.restrict F (RatFunc F) = P) = {Q₀} := by
      ext Q
      simp only [Finset.mem_filter, hS₁, Finset.mem_singleton]
      exact ⟨fun ⟨_, hQr⟩ ↦ Place.eq_of_isTotallyRamified F (RatFunc F) hram (hQr.trans hQ₀'.symm),
        fun hQ ↦ hQ ▸ ⟨hQ₀_deg, hQ₀'⟩⟩
    rw [hfil_eq, Finset.card_singleton, Nat.cast_one]
  · set u_int : P.integers :=
      aeval ⟨RatFunc.X, Place.X_mem_integers_adicOfIrreducible (irreducible_X_sub_C x)⟩ f
    have hu_coe : (u_int : RatFunc F) = u := by
      rw [Place.coe_aeval_integers]
      change aeval RatFunc.X f = u
      rw [← RatFunc.algebraMap_X]
      exact (aeval_algHom_apply (IsScalarTower.toAlgHom F F[X] (RatFunc F)) X f).trans
        (by rw [aeval_X_left]; rfl)
    set φ : P.integers[X] := X ^ 2 - C u_int
    have hφ_min : φ.map (algebraMap P.integers (RatFunc F)) = minpoly (RatFunc F) y := by
      rw [hmin]
      simp only [φ, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
      change X ^ 2 - C (u_int : RatFunc F) = X ^ 2 - C u
      rw [hu_coe]
    set a_res : P.ResidueField := algebraMap F P.ResidueField (f.eval x)
    have hu_res : IsLocalRing.residue P.integers u_int = a_res := by
      dsimp only [u_int]
      rw [Place.residue_aeval]
      dsimp only [P]
      rw [Place.residue_X_adicOfIrreducible_X_sub_C, aeval_algebraMap_apply_eq_algebraMap_eval]
    have hφ_res : φ.map (IsLocalRing.residue P.integers) = X ^ 2 - C a_res := by
      simp only [φ, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, hu_res]
    -- Case 2: `f(x) ∈ (Fˣ)²`, so `Y^2 - f(x)` splits into two distinct linear factors.
    by_cases hsq : IsSquare (f.eval x)
    · rw [(quadraticChar_one_iff_isSquare hfx0).mpr hsq]
      obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := fun h0 ↦ hfx0 (by rw [hr, h0, zero_mul])
      set r_res : P.ResidueField := algebraMap F P.ResidueField r
      have hr_sq : r_res ^ 2 = a_res := by
        rw [sq, ← map_mul, ← hr]
      have hr_ne_neg : r_res ≠ -r_res := fun heq ↦ by
        have h2r : (2 : F) * r = 0 := (algebraMap F P.ResidueField).injective <| by
          rw [map_mul, map_ofNat, map_zero]
          linear_combination heq
        exact mul_ne_zero h2F hr0 h2r
      let γ : Bool → P.ResidueField[X] := fun b ↦ if b then X - C r_res else X - C (-r_res)
      have hγ_mon : ∀ b : Bool, (γ b).Monic := fun b ↦ by cases b <;> exact monic_X_sub_C _
      have hγ_irr : ∀ b : Bool, Irreducible (γ b) := fun b ↦ by
        cases b <;> exact irreducible_X_sub_C _
      have hγ_inj : Function.Injective γ := by
        intro b₁ b₂ hb
        cases b₁ <;> cases b₂
        · rfl
        · exfalso
          have hev := congrArg (eval r_res) hb
          simp only [γ, Bool.false_eq_true, ↓reduceIte, eval_sub, eval_X, eval_C, sub_self] at hev
          exact hr_ne_neg (by linear_combination hev)
        · exfalso
          have hev := congrArg (eval r_res) hb
          simp only [γ, Bool.false_eq_true, ↓reduceIte, eval_sub, eval_X, eval_C, sub_self] at hev
          exact hr_ne_neg (by linear_combination -hev)
        · rfl
      have hγ_prod : (∏ b : Bool, γ b) = φ.map (IsLocalRing.residue P.integers) := by
        rw [Fintype.prod_bool, hφ_res, ← hr_sq]
        simp only [γ, Bool.false_eq_true, ↓reduceIte, map_neg, map_pow]
        ring
      obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k := F) (k' := F)
        hF P hgen hφ_min hγ_mon hγ_irr hγ_inj hγ_prod
      have hne_tf : (e true).val ≠ (e false).val := fun h ↦
        Bool.noConfusion (e.injective (Subtype.ext h))
      have hfil_card : (S₁.filter (fun Q : Place F K ↦ Q.restrict F (RatFunc F) = P)).card = 2 := by
        refine Finset.card_eq_two.mpr ⟨(e true).val, (e false).val, hne_tf, ?_⟩
        ext Q
        simp only [Finset.mem_filter, hS₁, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hQr⟩
          obtain ⟨b, hb⟩ := e.surjective ⟨Q, hQr⟩
          cases b
          · exact Or.inr (congrArg Subtype.val hb).symm
          · exact Or.inl (congrArg Subtype.val hb).symm
        · have hdeg_b : ∀ b : Bool, (e b).val.degree = 1 := fun b ↦ by
            rw [(hQ_deg_iff (e b).val (e b).property), he b]
            cases b <;> exact natDegree_X_sub_C _
          rintro (rfl | rfl)
          · exact ⟨hdeg_b true, (e true).property⟩
          · exact ⟨hdeg_b false, (e false).property⟩
      rw [hfil_card]; rfl
    -- Case 3: `f(x) ∉ (Fˣ)²`, so `Y^2 - f(x)` stays irreducible of degree 2 over `κ(P)`.
    · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
      have hnsq_res : ¬ IsSquare a_res := by
        rintro ⟨z, hz⟩
        let e_res := P.residueFieldEquivOfDegreeEqOne hP_deg
        refine hsq ⟨e_res.symm z, e_res.injective ?_⟩
        rw [map_mul, e_res.apply_symm_apply, ← hz, Place.residueFieldEquivOfDegreeEqOne_apply]
      let γ : Unit → P.ResidueField[X] := fun _ ↦ X ^ 2 - C a_res
      have hγ_mon : ∀ u : Unit, (γ u).Monic := fun _ ↦ monic_X_pow_sub_C a_res (by decide)
      have hγ_irr : ∀ u : Unit, Irreducible (γ u) := fun _ ↦
        irreducible_X_pow_sub_C_of_prime Nat.prime_two
          (fun b hb ↦ hnsq_res ⟨b, by rw [← sq]; exact hb.symm⟩)
      have hγ_inj : Function.Injective γ := fun _ _ _ ↦ Subsingleton.elim _ _
      have hγ_prod : (∏ u : Unit, γ u) = φ.map (IsLocalRing.residue P.integers) := by
        rw [Fintype.prod_unique, hφ_res]
      obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k := F) (k' := F)
        hF P hgen hφ_min hγ_mon hγ_irr hγ_inj hγ_prod
      have hfil_empty : S₁.filter (fun Q : Place F K ↦ Q.restrict F (RatFunc F) = P) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro Q hQ
        obtain ⟨hQd, hQr⟩ := Finset.mem_filter.mp hQ
        have hQd1 : Q.degree = 1 := (hS₁ Q).mp hQd
        obtain ⟨⟨⟩, hb⟩ := e.surjective ⟨Q, hQr⟩
        have hrel1 : Place.relativeDegree F (RatFunc F) (e ()).val = 1 := by
          rw [congrArg Subtype.val hb]
          exact (hQ_deg_iff Q hQr).mp hQd1
        have hrel2 : Place.relativeDegree F (RatFunc F) (e ()).val = 2 := by
          rw [he ()]; exact natDegree_X_pow_sub_C (n := 2) (a := a_res)
        omega
      rw [hfil_empty, Finset.card_empty]; rfl

end Helpers

section MainBounds

/-- **Weil's bound for quadratic character sums (squarefree case)** (Lidl & Niederreiter 1997,
Theorem 5.41): over a finite field `F` with `ringChar F ≠ 2`, for every squarefree polynomial
`f ∈ F[X]` of positive degree `1 ≤ f.natDegree`,
`|(∑ x : F, quadraticChar F (f.eval x) : ℝ)| ≤ (f.natDegree - 1 : ℝ) * Real.sqrt (Nat.card F)`. -/
theorem abs_sum_quadraticChar_eval_le_of_squarefree {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F ≠ 2) {f : F[X]} (hf : Squarefree f)
    (hdeg : 1 ≤ f.natDegree) :
    |(∑ x : F, quadraticChar F (f.eval x) : ℝ)| ≤
      (f.natDegree - 1 : ℝ) * Real.sqrt (Nat.card F) := by
  classical
  -- Step 1: Adjoin `√f` to `RatFunc F` and compute its genus and Hasse--Weil bound.
  have h2F : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  set u : RatFunc F := algebraMap F[X] (RatFunc F) f
  obtain ⟨q, hq, hqf⟩ := WfDvdMonoid.exists_irreducible_factor
    (not_isUnit_of_natDegree_pos f hdeg) hf.ne_zero
  set P₀ := Place.adicOfIrreducible hq
  have hP₀_ord : P₀.ord u = 1 := by
    change (Place.adicOfIrreducible hq).ord (algebraMap F[X] (RatFunc F) f) = 1
    rw [Place.ord_adicOfIrreducible_algebraMap_of_squarefree hq hf,
      ite_eq_left_iff.mpr fun hnd ↦ absurd hqf hnd]
  have hP₀_gcd : Int.gcd 2 (P₀.ord u) = 1 := by rw [hP₀_ord]; rfl
  have hirr : Irreducible (X ^ 2 - C u : (RatFunc F)[X]) :=
    Valuation.X_pow_sub_C_irreducible_of_gcd_ord_eq_one P₀.valuation (by decide)
      (by rwa [Valuation.ord_def, ← Place.ord_def])
  have _ : Fact (Irreducible (X ^ 2 - C u : (RatFunc F)[X])) := ⟨hirr⟩
  let K := AdjoinRoot (X ^ 2 - C u : (RatFunc F)[X])
  set y : K := AdjoinRoot.root (X ^ 2 - C u : (RatFunc F)[X])
  have hmon : (X ^ 2 - C u : (RatFunc F)[X]).Monic := monic_X_pow_sub_C u (by decide)
  let _ : FiniteDimensional (RatFunc F) K := (AdjoinRoot.powerBasis hmon.ne_zero).finite
  have hfin : Module.finrank (RatFunc F) K = 2 := by
    rw [(AdjoinRoot.powerBasis hmon.ne_zero).finrank, AdjoinRoot.powerBasis_dim hmon.ne_zero,
      natDegree_X_pow_sub_C (n := 2) (a := u)]
  have hgen : (RatFunc F)⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  have hy : y ^ 2 = algebraMap (RatFunc F) K u := by
    have h0 := AdjoinRoot.eval₂_root (X ^ 2 - C u : (RatFunc F)[X])
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h0
    exact sub_eq_zero.mp h0
  have hmin : minpoly (RatFunc F) y = X ^ 2 - C u :=
    (minpoly.eq_of_irreducible_of_monic hirr
      (by rw [aeval_def]; exact AdjoinRoot.eval₂_root _) hmon).symm
  have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  have hK : IsFunctionField F K := hF.finite_extension
  have hex : IsIntegrallyClosedIn F K :=
    isIntegrallyClosedIn_of_pow_eq_of_gcd_ord_eq_one hF inferInstance hgen hy h2F P₀ hP₀_gcd
  have hgenus : 2 * (genus F K : ℤ) = (f.natDegree : ℤ) - (Nat.gcd 2 f.natDegree : ℤ) := by
    have hg := two_mul_genus_eq_of_pow_eq_of_squarefree hgen hy h2F hf hdeg
    push_cast at hg ⊢
    linear_combination hg
  have hweil := abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt hK hex
  -- Step 2: Split degree-1 places of `K` into `S_inf` and `S_fin`, matching the character sum.
  set S₁ : Finset (Place F K) := (Place.finite_setOf_degree_le hK 1).toFinset
  have hS₁ : ∀ Q : Place F K, Q ∈ S₁ ↔ Q.degree = 1 := fun Q ↦ by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have h1 := Q.one_le_degree_of_isFunctionField hK
    omega
  have hS₁_card : Nat.card {Q : Place F K | Q.degree = 1} = S₁.card := by
    have hset : {Q : Place F K | Q.degree = 1} = (S₁ : Set (Place F K)) := by
      ext Q; simp only [Set.mem_ofPred_eq, Finset.mem_coe, hS₁]
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hS₁_card] at hweil
  set S_inf := S₁.filter (fun Q ↦ Q.restrict F (RatFunc F) = Place.infty F)
  set S_fin := S₁.filter (fun Q ↦ Q.restrict F (RatFunc F) ≠ Place.infty F)
  have hpart_S₁ : S_inf.card + S_fin.card = S₁.card :=
    Finset.card_filter_add_card_filter_not _
  let fib : F → Finset (Place F K) := fun x ↦
    S₁.filter (fun Q ↦ Q.restrict F (RatFunc F) =
      Place.adicOfIrreducible (irreducible_X_sub_C x))
  have hS_fin_eq : S_fin = Finset.univ.biUnion fib := by
    ext Q
    simp only [S_fin, fib, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hQ1, hQne⟩
      have hQd1 : Q.degree = 1 := (hS₁ Q).mp hQ1
      have hPdeg1 : (Q.restrict F (RatFunc F)).degree = 1 := by
        have hm := Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q
        have hpos := Place.one_le_relativeDegree F (RatFunc F) Q
        have hPpos := (Q.restrict F (RatFunc F)).one_le_degree_of_isFunctionField hF
        nlinarith
      obtain ⟨x, hx⟩ :=
        (Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hPdeg1).resolve_left hQne
      exact ⟨x, hQ1, hx⟩
    · rintro ⟨x, hQ1, hQr⟩
      exact ⟨hQ1, hQr ▸ Place.adicOfIrreducible_ne_infty (irreducible_X_sub_C x)⟩
  have hS_fin_card : S_fin.card = ∑ x : F, (fib x).card := by
    rw [hS_fin_eq, Finset.card_biUnion]
    intro x₁ _ x₂ _ hne
    refine Finset.disjoint_left.mpr fun Q hQ1 hQ2 ↦ hne ?_
    have h1 := (Finset.mem_filter.mp hQ1).2
    have h2 := (Finset.mem_filter.mp hQ2).2
    exact Place.adicOfIrreducible_X_sub_C_injective (h1.symm.trans h2)
  have hsum_eq : (∑ x : F, quadraticChar F (f.eval x) : ℤ) = (S_fin.card : ℤ) - Nat.card F := by
    have h1 : (S_fin.card : ℤ) = ∑ x : F, ((fib x).card : ℤ) := by
      rw [hS_fin_card, Nat.cast_sum]
    have hfib_x : ∀ x : F, ((fib x).card : ℤ) = quadraticChar F (f.eval x) + 1 :=
      card_degOneFibre_adicOfIrreducible_X_sub_C hchar hf hgen hy hmin hfin S₁ hS₁
    rw [h1, Finset.sum_congr rfl fun x _ ↦ hfib_x x, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card]
    ring
  have hsum_real : (∑ x : F, quadraticChar F (f.eval x) : ℝ) = (S_fin.card : ℝ) - Nat.card F := by
    simpa only [Int.cast_sum, Int.cast_sub, Int.cast_natCast] using
      congrArg (Int.cast (R := ℝ)) hsum_eq
  rw [hsum_real]
  -- Step 3: Control the infinite places `S_inf` according to the parity of `f.natDegree`.
  rcases Nat.even_or_odd f.natDegree with heven | hodd
  · have hg2 : Nat.gcd 2 f.natDegree = 2 :=
      Nat.gcd_eq_left (even_iff_two_dvd.mp heven)
    have h2g_real : 2 * (genus F K : ℝ) = (f.natDegree : ℝ) - 2 := by
      have hg' : 2 * (genus F K : ℤ) = (f.natDegree : ℤ) - 2 := by
        rw [hgenus, hg2]; norm_num
      exact_mod_cast hg'
    have hS_inf_le : S_inf.card ≤ 2 := by
      calc S_inf.card
          = ∑ _ ∈ S_inf, 1 := by simp
        _ ≤ ∑ Q ∈ S_inf, Place.ramificationIdx (RatFunc F) Q *
              Place.relativeDegree F (RatFunc F) Q :=
            Finset.sum_le_sum fun Q _ ↦
              Nat.mul_pos (Place.ramificationIdx_pos (RatFunc F) Q)
                (Place.one_le_relativeDegree F (RatFunc F) Q)
        _ ≤ Module.finrank (RatFunc F) K :=
            Place.sum_ramificationIdx_mul_relativeDegree_le_finrank F (RatFunc F) (Place.infty F)
              S_inf fun Q hQ ↦ (Finset.mem_filter.mp hQ).2
        _ = 2 := hfin
    have hinf_abs : |(S_inf.card : ℝ) - 1| ≤ 1 := by
      rw [abs_le]
      have hle2 : (S_inf.card : ℝ) ≤ 2 := by exact_mod_cast hS_inf_le
      constructor <;> linarith [show (0 : ℝ) ≤ S_inf.card from Nat.cast_nonneg _]
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Nat.card F) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Finite.one_lt_card (α := F).le)
    have hS1_real : (S₁.card : ℝ) = (S_inf.card : ℝ) + S_fin.card := by
      exact_mod_cast hpart_S₁.symm
    rw [h2g_real, hS1_real] at hweil
    have htri : |(S_fin.card : ℝ) - Nat.card F| ≤
        |((S_inf.card : ℝ) + S_fin.card) - ((Nat.card F : ℝ) + 1)| + |(S_inf.card : ℝ) - 1| := by
      have hid : (S_fin.card : ℝ) - Nat.card F =
          (((S_inf.card : ℝ) + S_fin.card) - ((Nat.card F : ℝ) + 1)) -
            ((S_inf.card : ℝ) - 1) := by ring
      rw [hid]
      exact abs_sub _ _
    linarith
  · have hg1 : Nat.gcd 2 f.natDegree = 1 :=
      Nat.Coprime.gcd_eq_one (Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun hdvd ↦ Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hdvd)))
    have h2g_real : 2 * (genus F K : ℝ) = (f.natDegree : ℝ) - 1 := by
      have hg' : 2 * (genus F K : ℤ) = (f.natDegree : ℤ) - 1 := by
        rw [hgenus, hg1]; norm_num
      exact_mod_cast hg'
    have hinf_ord : (Place.infty F).ord u = -(f.natDegree : ℤ) := by
      rw [Place.ord_infty, RatFunc.intDegree_polynomial]
    have hinf_gcd : Int.gcd 2 ((Place.infty F).ord u) = 1 := by
      rw [hinf_ord, Int.gcd_neg]
      exact hg1
    obtain ⟨Q_inf, hQ_inf⟩ := Place.restrict_surjective_of_finiteDimensional (k' := F) (F' := K)
      hF hK (Place.infty F)
    have hQ_inf' : Q_inf.restrict F (RatFunc F) = Place.infty F := hQ_inf
    have hram_inf := Place.isTotallyRamified_of_pow_eq_of_gcd_ord_eq_one (P' := Q_inf) F
      (RatFunc F) hfin hy (by decide) (by rw [hQ_inf']; exact hinf_gcd)
    have hQ_inf_deg : Q_inf.degree = 1 := by
      rw [Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q_inf, hQ_inf',
        Place.degree_infty, one_mul]
      exact Place.relativeDegree_eq_one_of_isTotallyRamified F (RatFunc F) hram_inf
    have hS_inf_eq : S_inf = {Q_inf} := by
      ext Q
      simp only [S_inf, Finset.mem_filter, hS₁, Finset.mem_singleton]
      exact ⟨fun ⟨_, hQr⟩ ↦
          Place.eq_of_isTotallyRamified F (RatFunc F) hram_inf (hQr.trans hQ_inf'.symm),
        fun hQ ↦ hQ ▸ ⟨hQ_inf_deg, hQ_inf'⟩⟩
    have hS_inf_card : S_inf.card = 1 := by rw [hS_inf_eq, Finset.card_singleton]
    have hS1_real : (S₁.card : ℝ) = (S_fin.card : ℝ) + 1 := by
      have h1 : S₁.card = S_fin.card + 1 := by omega
      exact_mod_cast h1
    rw [h2g_real, hS1_real] at hweil
    have hid : (S_fin.card : ℝ) + 1 - ((Nat.card F : ℝ) + 1) = (S_fin.card : ℝ) - Nat.card F := by
      ring
    rwa [hid] at hweil

/-- **Weil's bound for quadratic character sums** (Lidl & Niederreiter 1997, Theorem 5.41):
over a finite field `F` with `ringChar F ≠ 2`, for every polynomial `f ∈ F[X]` with
`1 ≤ f.natDegree` whose monic normalization `C f.leadingCoeff⁻¹ * f` is not a square in `F[X]`,
`|(∑ x : F, quadraticChar F (f.eval x) : ℝ)| ≤ (f.natDegree - 1 : ℝ) * Real.sqrt (Nat.card F)`. -/
theorem abs_sum_quadraticChar_eval_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {f : F[X]} (hdeg : 1 ≤ f.natDegree)
    (hnsq : ¬ IsSquare (C f.leadingCoeff⁻¹ * f)) :
    |(∑ x : F, quadraticChar F (f.eval x) : ℝ)| ≤
      (f.natDegree - 1 : ℝ) * Real.sqrt (Nat.card F) := by
  classical
  -- Step 1: Normalize `f` to its monic associate `f₀`, preserving `|∑ x, χ(f(x))|`.
  have hf0 : f ≠ 0 := by rintro rfl; simp at hdeg
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  set f₀ : F[X] := C f.leadingCoeff⁻¹ * f
  have hf₀_monic : f₀.Monic := by
    rw [Monic, leadingCoeff, natDegree_C_mul (inv_ne_zero hlc), coeff_C_mul]
    exact inv_mul_cancel₀ hlc
  have hf₀_deg : f₀.natDegree = f.natDegree := natDegree_C_mul (inv_ne_zero hlc)
  have habs_f₀ : |(∑ x : F, quadraticChar F (f.eval x) : ℝ)| =
      |(∑ x : F, quadraticChar F (f₀.eval x) : ℝ)| := by
    have hsum_lc : (∑ x : F, quadraticChar F (f.eval x)) =
        quadraticChar F f.leadingCoeff * ∑ x : F, quadraticChar F (f₀.eval x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← map_mul, show f.leadingCoeff * f₀.eval x = f.eval x by
        simp [f₀, mul_inv_cancel_left₀ hlc]]
    have hlc_abs : |(quadraticChar F f.leadingCoeff : ℝ)| = 1 := by
      rcases quadraticChar_dichotomy hlc with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    rw [← Int.cast_sum, ← Int.cast_sum, hsum_lc, Int.cast_mul, abs_mul, hlc_abs, one_mul]
  rw [habs_f₀]
  -- Step 2: Factor `f₀ = g^2 * f₁` with `f₁` squarefree of degree `≥ 1`.
  obtain ⟨g, f₁, hgf, hf₁_sqf⟩ := exists_sq_mul_squarefree f₀
  have hg0 : g ≠ 0 := fun h0 ↦
    hf₀_monic.ne_zero (by rw [← hgf, h0, zero_pow (by decide), zero_mul])
  have hf₁0 : f₁ ≠ 0 := fun h0 ↦ hf₀_monic.ne_zero (by rw [← hgf, h0, mul_zero])
  have hf₁_deg : 1 ≤ f₁.natDegree := by
    by_contra hlt
    have hf₁_deg0 : f₁.natDegree = 0 := by omega
    have hlc_prod : g.leadingCoeff ^ 2 * f₁.leadingCoeff = 1 := by
      rw [← leadingCoeff_pow, ← leadingCoeff_mul, hgf, hf₀_monic.leadingCoeff]
    have hg_lc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
    have hf₁_lc : f₁.leadingCoeff = (g.leadingCoeff⁻¹) ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hg_lc)
      rw [hlc_prod, ← mul_pow, mul_inv_cancel₀ hg_lc, one_pow]
    have hf₁_eq : f₁ = C ((g.leadingCoeff⁻¹) ^ 2) := by
      rw [eq_C_of_natDegree_eq_zero hf₁_deg0]
      congr 1
      rwa [leadingCoeff, hf₁_deg0] at hf₁_lc
    refine hnsq ⟨C g.leadingCoeff⁻¹ * g, ?_⟩
    rw [← hgf, hf₁_eq, C_pow]
    ring
  have hdeg_split : f.natDegree = 2 * g.natDegree + f₁.natDegree := by
    rw [← hf₀_deg, ← hgf, natDegree_mul (pow_ne_zero 2 hg0) hf₁0, natDegree_pow]
  -- Step 3: Compare `∑ χ(f₀(x))` with `∑ χ(f₁(x))` off the root set `Rg` of `g`.
  set Rg := Finset.univ.filter (fun x : F ↦ g.eval x = 0)
  have hRg_card : Rg.card ≤ g.natDegree := by
    have hsub : Rg ⊆ g.roots.toFinset := fun x hx ↦ by
      rw [Finset.mem_filter] at hx
      rw [Multiset.mem_toFinset, mem_roots hg0, IsRoot.def]
      exact hx.2
    exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' g))
  have hdiff_le : |(∑ x : F, quadraticChar F (f₀.eval x) : ℝ) -
      (∑ x : F, quadraticChar F (f₁.eval x) : ℝ)| ≤ Rg.card := by
    have hsub_sum : (∑ x : F, quadraticChar F (f₀.eval x) : ℝ) -
        (∑ x : F, quadraticChar F (f₁.eval x) : ℝ) =
        ∑ x ∈ Rg, ((quadraticChar F (f₀.eval x) : ℝ) - quadraticChar F (f₁.eval x)) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ ?_).symm
      have hgx : g.eval x ≠ 0 := fun h0 ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h0⟩)
      have hev : f₀.eval x = (g.eval x) ^ 2 * f₁.eval x := by
        rw [← hgf, eval_mul, eval_pow]
      rw [hev, map_mul, quadraticChar_sq_one' hgx, one_mul, sub_self]
    rw [hsub_sum]
    calc |∑ x ∈ Rg, ((quadraticChar F (f₀.eval x) : ℝ) - quadraticChar F (f₁.eval x))|
        ≤ ∑ x ∈ Rg, |(quadraticChar F (f₀.eval x) : ℝ) - quadraticChar F (f₁.eval x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Rg, (1 : ℝ) := Finset.sum_le_sum fun x hx ↦ by
          have hgx0 : g.eval x = 0 := (Finset.mem_filter.mp hx).2
          have hf0x : f₀.eval x = 0 := by
            rw [← hgf, eval_mul, eval_pow, hgx0, zero_pow (by decide), zero_mul]
          rw [hf0x, quadraticChar_zero, Int.cast_zero, zero_sub, abs_neg]
          rcases quadraticChar_isQuadratic F (f₁.eval x) with h0 | h1 | hm1
          · rw [h0]; norm_num
          · rw [h1]; norm_num
          · rw [hm1]; norm_num
      _ = Rg.card := by simp
  have hsqf_bound := abs_sum_quadraticChar_eval_le_of_squarefree hchar hf₁_sqf hf₁_deg
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Nat.card F) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Finite.one_lt_card (α := F).le)
  have hRg_bound : (Rg.card : ℝ) ≤ (2 * g.natDegree : ℝ) * Real.sqrt (Nat.card F) := by
    have h1 : (Rg.card : ℝ) ≤ 2 * g.natDegree := by
      exact_mod_cast (by omega : Rg.card ≤ 2 * g.natDegree)
    calc (Rg.card : ℝ) = (Rg.card : ℝ) * 1 := (mul_one _).symm
      _ ≤ (2 * g.natDegree : ℝ) * Real.sqrt (Nat.card F) :=
          mul_le_mul h1 hsqrt_ge1 zero_le_one (by positivity)
  have htri : |(∑ x : F, quadraticChar F (f₀.eval x) : ℝ)| ≤
      |(∑ x : F, quadraticChar F (f₀.eval x) : ℝ) -
        (∑ x : F, quadraticChar F (f₁.eval x) : ℝ)| +
      |(∑ x : F, quadraticChar F (f₁.eval x) : ℝ)| := by
    simpa only [sub_add_cancel] using
      abs_add_le ((∑ x : F, quadraticChar F (f₀.eval x) : ℝ) -
        (∑ x : F, quadraticChar F (f₁.eval x) : ℝ))
        (∑ x : F, quadraticChar F (f₁.eval x) : ℝ)
  have hdeg_real : (f.natDegree - 1 : ℝ) = (f₁.natDegree - 1 : ℝ) + 2 * g.natDegree := by
    have : (f.natDegree : ℝ) = 2 * (g.natDegree : ℝ) + f₁.natDegree := by
      exact_mod_cast hdeg_split
    linarith
  rw [hdeg_real, add_mul]
  linarith

/-- `Fintype.card` form of `PaperLib.Polynomial.abs_sum_quadraticChar_eval_le`. -/
theorem abs_fintype_sum_quadraticChar_eval_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {f : F[X]} (hdeg : 1 ≤ f.natDegree)
    (hnsq : ¬ IsSquare (C f.leadingCoeff⁻¹ * f)) :
    |(∑ x : F, quadraticChar F (f.eval x) : ℝ)| ≤
      (f.natDegree - 1 : ℝ) * Real.sqrt (Fintype.card F) := by
  simpa only [Nat.card_eq_fintype_card] using abs_sum_quadraticChar_eval_le hchar hdeg hnsq

/-- **Sharp Hasse--Weil bound for affine plane double-cover curves `y^2 = f(x)`**:
over a finite field `F` with `ringChar F ≠ 2`, for every polynomial `f ∈ F[X]` with
`1 ≤ f.natDegree` and `¬ IsSquare (C f.leadingCoeff⁻¹ * f)`,
`|(Nat.card {p : F × F // p.2 ^ 2 = f.eval p.1} : ℝ) - Nat.card F| ≤ (f.natDegree - 1) * √|F|`. -/
theorem abs_natCard_doubleCover_sub_card_le {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) {f : F[X]} (hdeg : 1 ≤ f.natDegree)
    (hnsq : ¬ IsSquare (C f.leadingCoeff⁻¹ * f)) :
    |(Nat.card {p : F × F // p.2 ^ 2 = f.eval p.1} : ℝ) - Nat.card F| ≤
      (f.natDegree - 1 : ℝ) * Real.sqrt (Nat.card F) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hcard_curve : (Nat.card {p : F × F // p.2 ^ 2 = f.eval p.1} : ℤ) - Nat.card F =
      ∑ x : F, quadraticChar F (f.eval x) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hsigma : Fintype.card {p : F × F // p.2 ^ 2 = f.eval p.1} =
        ∑ x : F, Fintype.card {y : F // y ^ 2 = f.eval x} := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr
        { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨x, ⟨y, h⟩⟩
          invFun := fun ⟨x, ⟨y, h⟩⟩ ↦ ⟨(x, y), h⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    have hfib : ∀ x : F, (Fintype.card {y : F // y ^ 2 = f.eval x} : ℤ) =
        quadraticChar F (f.eval x) + 1 := fun x ↦ by
      have hsq := quadraticChar_card_sqrts hchar (f.eval x)
      have hc : ({y : F | y ^ 2 = f.eval x}.toFinset).card =
          Fintype.card {y : F // y ^ 2 = f.eval x} := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Set.mem_toFinset)
      rwa [hc] at hsq
    rw [hsigma, Nat.cast_sum, Finset.sum_congr rfl fun x _ ↦ hfib x, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ]
    ring
  have hreal : (Nat.card {p : F × F // p.2 ^ 2 = f.eval p.1} : ℝ) - Nat.card F =
      (∑ x : F, quadraticChar F (f.eval x) : ℝ) := by
    simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_sum] using
      congrArg (Int.cast (R := ℝ)) hcard_curve
  rw [hreal]
  exact abs_sum_quadraticChar_eval_le hchar hdeg hnsq

end MainBounds

section Witnesses

local instance instFactPrimeFiveQuadraticCharSum : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private lemma sum_zmod_five_eq (g : ZMod 5 → ℤ) :
    ∑ x : ZMod 5, g x = g 0 + g 1 + g 2 + g 3 + g 4 := by
  have huniv : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

private lemma quadraticChar_zmod_five_four : quadraticChar (ZMod 5) 4 = 1 :=
  (quadraticChar_one_iff_isSquare (by decide)).mpr ⟨2, by decide⟩

private theorem nonvacuity_quadraticChar_sum_zmod_five :
    ∃ f : (ZMod 5)[X], ringChar (ZMod 5) ≠ 2 ∧ Squarefree f ∧ 1 ≤ f.natDegree ∧
      ¬ IsSquare (C f.leadingCoeff⁻¹ * f) ∧
      ∑ x : ZMod 5, quadraticChar (ZMod 5) (f.eval x) = 4 ∧
      |(∑ x : ZMod 5, quadraticChar (ZMod 5) (f.eval x) : ℝ)| ≤
        (f.natDegree - 1 : ℝ) * Real.sqrt (Nat.card (ZMod 5)) := by
  let f : (ZMod 5)[X] := X ^ 3 - 2 * X
  have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hdeg : f.natDegree = 3 := by
    change (X ^ 3 - (2 : (ZMod 5)[X]) * X).natDegree = 3
    compute_degree!
  have hmon : f.Monic := monic_X_pow_sub (by
    change ((2 : (ZMod 5)[X]) * X).degree < 3
    compute_degree!)
  have hlc : f.leadingCoeff = 1 := hmon.leadingCoeff
  have hderiv : f.derivative = 3 * X ^ 2 - 2 := by
    change derivative (X ^ 3 - (2 : (ZMod 5)[X]) * X) = 3 * X ^ 2 - 2
    simp only [derivative_sub, derivative_X_pow, derivative_mul, derivative_ofNat, zero_mul,
      derivative_X, mul_one, zero_add]
    norm_num
    rw [map_ofNat]
  have hsep : f.Separable := by
    change IsCoprime f f.derivative
    rw [hderiv]
    refine ⟨2 * X, X ^ 2 + 2, ?_⟩
    have h5 : (5 : (ZMod 5)[X]) = 0 := by
      rw [← map_ofNat C 5]
      have : (5 : ZMod 5) = 0 := rfl
      rw [this, map_zero]
    have h4 : (4 : (ZMod 5)[X]) = -1 := by
      rw [← map_ofNat C 4, ← map_one C, ← map_neg]
      rfl
    calc 2 * X * f + (X ^ 2 + 2) * (3 * X ^ 2 - 2)
        = 2 * X * (X ^ 3 - 2 * X) + (X ^ 2 + 2) * (3 * X ^ 2 - 2) := rfl
      _ = 5 * X ^ 4 - 4 := by ring
      _ = 1 := by rw [h5, h4]; ring
  have hnsq : ¬ IsSquare (C f.leadingCoeff⁻¹ * f) := by
    have hf_eq : C f.leadingCoeff⁻¹ * f = f := by rw [hlc, inv_one, map_one, one_mul]
    rw [hf_eq]
    rintro ⟨g, hg⟩
    have hg0 : g ≠ 0 := fun h0 ↦ by
      have hf0 : f = 0 := by rw [hg, h0, zero_mul]
      rw [hf0, natDegree_zero] at hdeg
      omega
    have h2 : f.natDegree = g.natDegree + g.natDegree := by
      rw [hg, natDegree_mul hg0 hg0]
    omega
  have hsum : ∑ x : ZMod 5, quadraticChar (ZMod 5) (f.eval x) = 4 := by
    rw [sum_zmod_five_eq]
    have he0 : f.eval (0 : ZMod 5) = 0 := by
      simp only [f, eval_sub, eval_pow, eval_mul, eval_X, eval_ofNat]; decide
    have he1 : f.eval (1 : ZMod 5) = 4 := by
      simp only [f, eval_sub, eval_pow, eval_mul, eval_X, eval_ofNat]; decide
    have he2 : f.eval (2 : ZMod 5) = 4 := by
      simp only [f, eval_sub, eval_pow, eval_mul, eval_X, eval_ofNat]; decide
    have he3 : f.eval (3 : ZMod 5) = 1 := by
      simp only [f, eval_sub, eval_pow, eval_mul, eval_X, eval_ofNat]; decide
    have he4 : f.eval (4 : ZMod 5) = 1 := by
      simp only [f, eval_sub, eval_pow, eval_mul, eval_X, eval_ofNat]; decide
    rw [he0, he1, he2, he3, he4, quadraticChar_zero, quadraticChar_zmod_five_four, map_one]
    norm_num
  refine ⟨f, hchar, hsep.squarefree, by omega, hnsq, hsum, ?_⟩
  exact abs_sum_quadraticChar_eval_le hchar (by omega) hnsq

/-- **Sharpness counterexample to dropping `¬ IsSquare (C f.leadingCoeff⁻¹ * f)`**: for
`f(X) = X^2 ∈ (ZMod 5)[X]`, `ringChar (ZMod 5) ≠ 2` and `1 ≤ f.natDegree` hold, while `f` is a
monic square and `|∑_{x ∈ ZMod 5} χ(f(x))| = 4 > (2 - 1) √5`. -/
theorem counterexample_square_poly_quadraticChar_sum_zmod_five :
    ringChar (ZMod 5) ≠ 2 ∧ 1 ≤ (X ^ 2 : (ZMod 5)[X]).natDegree ∧
      IsSquare (C (X ^ 2 : (ZMod 5)[X]).leadingCoeff⁻¹ * (X ^ 2 : (ZMod 5)[X])) ∧
      |(∑ x : ZMod 5, quadraticChar (ZMod 5) ((X ^ 2 : (ZMod 5)[X]).eval x) : ℝ)| >
        ((X ^ 2 : (ZMod 5)[X]).natDegree - 1 : ℝ) * Real.sqrt (Nat.card (ZMod 5)) := by
  have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hdeg : (X ^ 2 : (ZMod 5)[X]).natDegree = 2 := natDegree_X_pow 2
  have hlc : (X ^ 2 : (ZMod 5)[X]).leadingCoeff = 1 := (monic_X_pow 2).leadingCoeff
  have hsq : IsSquare (C (X ^ 2 : (ZMod 5)[X]).leadingCoeff⁻¹ * (X ^ 2 : (ZMod 5)[X])) := by
    have hf_eq : C (X ^ 2 : (ZMod 5)[X]).leadingCoeff⁻¹ * (X ^ 2 : (ZMod 5)[X]) = X ^ 2 := by
      rw [hlc, inv_one, map_one, one_mul]
    rw [hf_eq]
    exact ⟨X, sq X⟩
  have hsum : ∑ x : ZMod 5, quadraticChar (ZMod 5) ((X ^ 2 : (ZMod 5)[X]).eval x) = 4 := by
    rw [sum_zmod_five_eq]
    simp only [eval_pow, eval_X]
    have hs0 : (0 : ZMod 5) ^ 2 = 0 := by decide
    have hs1 : (1 : ZMod 5) ^ 2 = 1 := by decide
    have hs2 : (2 : ZMod 5) ^ 2 = 4 := by decide
    have hs3 : (3 : ZMod 5) ^ 2 = 4 := by decide
    have hs4 : (4 : ZMod 5) ^ 2 = 1 := by decide
    rw [hs0, hs1, hs2, hs3, hs4, quadraticChar_zero, map_one, quadraticChar_zmod_five_four]
    norm_num
  refine ⟨hchar, by omega, hsq, ?_⟩
  rw [← Int.cast_sum, hsum, hdeg, Nat.card_zmod]
  norm_num
  exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

end Witnesses

end PaperLib.Polynomial
