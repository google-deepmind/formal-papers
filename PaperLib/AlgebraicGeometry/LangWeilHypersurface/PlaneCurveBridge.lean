module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AffineHypersurface
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProgressionFourier

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ArtinSchreierWeil
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.Polynomial.Bivariate.Basic
import TauCeti.Algebra.Polynomial.Bivariate.Evaluation
import TauCeti.Algebra.Polynomial.Bivariate.PowerGraphs
import TauCeti.Algebra.Polynomial.Bivariate.SchwartzZippel
import TauCeti.Algebra.Polynomial.Bivariate.Specialization
import TauCeti.Algebra.Polynomial.Bivariate.Vanishing
import TauCeti.FieldTheory.FunctionField.Consequences.PlaneModel
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.PlaneCurve.Basic
import TauCeti.FieldTheory.FunctionField.PlaneCurve.ConstantField

/-!
# Smooth-Point-to-Place Bridge, Plane Curve Point Counts, and Exponential Sums

This module connects affine plane curves over $\mathbb{F}_p$ to algebraic function fields in one
variable and establishes (under standard Lean axioms) point-count and exponential-sum bounds for
geometrically
irreducible plane curves:

1. **Exponential sum bound**: for a geometrically irreducible bivariate polynomial
   $f \in (\mathbb{Z}/p\mathbb{Z})[X_0, X_1]$ with $2 \le d = \deg(f)$ and $4 d^2 < p$,
   $\bigl\|\sum_{x \in V_{\mathbb{F}_p}(f)} \psi_p(x_0)\bigr\| \le \frac{3}{2} d^2 \sqrt{p}$.
2. **Hasse--Weil--Serre point-count bridge**: using the exact same smooth-point-to-rational-place
   bijection and `TauCeti.abs_natCard_rationalPlaces_sub_le_genus_mul_natSqrt_four_mul`
   (without importing any conflicting zeta-series modules), for $d = \deg(f) < p$ we obtain
   $\bigl|N_{\mathbb{F}_p}(f) - p\bigr| \le (d - 1)(d - 2)\sqrt{p} + d^3 + d + 1$.
3. **Uniform prime-field point-count bound**: combining the $d < p$ bridge with exact line
   counting ($d = 1$) and the affine Schwartz--Zippel bound $N_F(f) \le d |F|$ ($p < d^2$),
   every prime $p$ and geometrically irreducible $f \in (\mathbb{Z}/p\mathbb{Z})[X_0, X_1]$
   satisfies $\bigl|N_{\mathbb{F}_p}(f) - p\bigr| \le 2 d^2 \sqrt{p}$.

## Main declarations

* `MvPolynomial.norm_sum_stdAddChar_le_of_isAbsolutelyIrreducible`: Bombieri--Chalk--Smith
  exponential sum bound $\bigl\|\sum_{x \in V_{\mathbb{F}_p}(f)} \psi_p(x_0)\bigr\| \le
  \frac{3}{2} d^2 \sqrt{p}$ for $2 \le d$ and $4 d^2 < p$.
* `MvPolynomial.affineHypersurfaceCard_le_totalDegree_mul_card`: Schwartz--Zippel upper bound
  $N_F(f) \le \deg(f) \cdot |F|$ for any nonzero bivariate polynomial over a finite integral domain.
* `MvPolynomial.abs_affineHypersurfaceCard_sub_card_le_of_lt_prime`: Hasse--Weil--Serre bridge
  bound $\bigl|N_{\mathbb{F}_p}(f) - p\bigr| \le (d - 1)(d - 2)\sqrt{p} + d^3 + d + 1$ for
  geometrically irreducible $f$ with $\deg(f) < p$.
* `MvPolynomial.abs_affineHypersurfaceCard_sub_card_le_two_mul_sq_sqrt`: uniform prime-field bound
  $\bigl|N_{\mathbb{F}_p}(f) - p\bigr| \le 2 d^2 \sqrt{p}$ for every prime $p$ and every
  geometrically irreducible $f \in (\mathbb{Z}/p\mathbb{Z})[X_0, X_1]$.
* `MvPolynomial.nonvacuity_planeCurveBridge_parabola_mod_seventeen`,
  `MvPolynomial.counterexample_affineHypersurfaceCard_zero_mod_five`,
  `MvPolynomial.counterexample_abs_affineHypersurfaceCard_reducible_mod_seventeen`: concrete
  positive non-vacuity and hypothesis-sharpness witnesses over prime fields.
-/

open scoped IntermediateField

namespace MvPolynomial

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-! ### 1. Smooth-point-to-rational-place bridge -/

section SmoothPointPlaceBridge

/-- First-order bivariate Taylor expansion around `(a, b)`. -/
private lemma exists_taylor_fin_two {k : Type*} [CommRing k]
    (h : MvPolynomial (Fin 2) k) (a b : k) :
    ∃ q₀ q₁ : MvPolynomial (Fin 2) k,
      h - C (eval ![a, b] h) = (X 0 - C a) * q₀ + (X 1 - C b) * q₁ ∧
      eval ![a, b] q₀ = eval ![a, b] (pderiv 0 h) ∧
      eval ![a, b] q₁ = eval ![a, b] (pderiv 1 h) := by
  have hex : ∀ g : MvPolynomial (Fin 2) k, ∃ q₀ q₁ : MvPolynomial (Fin 2) k,
      g - C (eval ![a, b] g) = (X 0 - C a) * q₀ + (X 1 - C b) * q₁ := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c => exact ⟨0, 0, by simp⟩
    | add f₁ f₂ ih₁ ih₂ =>
      obtain ⟨q₀₁, q₁₁, h₁⟩ := ih₁
      obtain ⟨q₀₂, q₁₂, h₂⟩ := ih₂
      refine ⟨q₀₁ + q₀₂, q₁₁ + q₁₂, ?_⟩
      rw [map_add, map_add]
      linear_combination h₁ + h₂
    | mul_X g i ih =>
      obtain ⟨q₀, q₁, hg⟩ := ih
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · refine ⟨q₀ * X 0 + C (eval ![a, b] g), q₁ * X 0, ?_⟩
        rw [map_mul, eval_X, Matrix.cons_val_zero, map_mul]
        linear_combination hg * X 0
      · refine ⟨q₀ * X 1, q₁ * X 1 + C (eval ![a, b] g), ?_⟩
        rw [map_mul, eval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul]
        linear_combination hg * X 1
  obtain ⟨q₀, q₁, hq⟩ := hex h
  refine ⟨q₀, q₁, hq, ?_, ?_⟩
  · have hd := congrArg (fun p ↦ eval ![a, b] (pderiv 0 p)) hq
    simp only [map_sub, pderiv_C, sub_zero, map_add, Derivation.leibniz, pderiv_X, smul_eq_mul,
      Pi.single_eq_same, Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      map_mul, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_self, zero_mul, mul_zero, mul_one, add_zero, zero_add] at hd
    exact hd.symm
  · have hd := congrArg (fun p ↦ eval ![a, b] (pderiv 1 p)) hq
    simp only [map_sub, pderiv_C, sub_zero, map_add, Derivation.leibniz, pderiv_X, smul_eq_mul,
      Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      map_mul, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_self, zero_mul, mul_zero, mul_one, add_zero, zero_add] at hd
    exact hd.symm

private lemma residue_eq_algebraMap_of_valuation_sub_lt_one {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Algebra (ZMod p) K] {P : TauCeti.Place (ZMod p) K}
    {x : K} (hx : x ∈ P.integers) {c : ZMod p}
    (hlt : P.valuation (x - algebraMap (ZMod p) K c) < 1) :
    IsLocalRing.residue P.integers ⟨x, hx⟩ = algebraMap (ZMod p) P.ResidueField c := by
  have hsub : ((⟨x, hx⟩ - algebraMap (ZMod p) P.integers c : P.integers) : K) =
      x - algebraMap (ZMod p) K c := by
    rw [← ValuationSubring.algebraMap_apply P.integers, _root_.map_sub,
      ← IsScalarTower.algebraMap_apply (ZMod p) P.integers K, ValuationSubring.algebraMap_apply]
  have h0 : IsLocalRing.residue P.integers (⟨x, hx⟩ - algebraMap (ZMod p) P.integers c) = 0 :=
    P.residue_eq_zero_iff_valuation_lt_one.mpr (by rwa [hsub])
  rw [map_sub, sub_eq_zero] at h0
  rw [IsScalarTower.algebraMap_apply (ZMod p) P.integers P.ResidueField,
    IsLocalRing.ResidueField.algebraMap_eq]
  exact h0

private lemma valuation_sub_placeTraceEval_lt_one {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Algebra (ZMod p) K] {P : TauCeti.Place (ZMod p) K}
    (hP : P.degree = 1) {x : K} (hx : x ∈ P.integers) :
    P.valuation (x - algebraMap (ZMod p) K (TauCeti.placeTraceEval P x)) < 1 := by
  obtain ⟨c, hc⟩ := (P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one).mp hP x hx
  have htr : TauCeti.placeTraceEval P x = c :=
    TauCeti.placeTraceEval_eq_of_degree_eq_one hP hx c
      (residue_eq_algebraMap_of_valuation_sub_lt_one hx hc)
  rwa [htr]

/-- Regularity, vanishing, and unit properties of polynomial images at a place specializing to
`pt`. -/
private lemma place_properties_of_eval_coords {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Algebra (ZMod p) K]
    (ι : MvPolynomial (Fin 2) (ZMod p) →ₐ[ZMod p] K) (pt : Fin 2 → ZMod p)
    {Q : TauCeti.Place (ZMod p) K}
    (hQ0 : ι (X 0) ∈ Q.integers) (hQ1 : ι (X 1) ∈ Q.integers)
    (hQv0 : Q.valuation (ι (X 0) - algebraMap (ZMod p) K (pt 0)) < 1)
    (hQv1 : Q.valuation (ι (X 1) - algebraMap (ZMod p) K (pt 1)) < 1) :
    (∀ h, ι h ∈ Q.integers) ∧
    (∀ h, eval pt h = 0 → Q.valuation (ι h) < 1) ∧
    (∀ h, eval pt h ≠ 0 → ι h ≠ 0 ∧ Q.ord (ι h) = 0 ∧ Q.valuation (ι h) = 1) := by
  have hιC (c : ZMod p) : ι (C c) = algebraMap (ZMod p) K c := AlgHom.commutes ι c
  have hpt_eq : ![pt 0, pt 1] = pt := by
    ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> rfl
  have hQint : ∀ h, ι h ∈ Q.integers := fun h ↦ by
    induction h using MvPolynomial.induction_on with
    | C c =>
      rw [hιC]
      exact Q.algebraMap_mem_integers c
    | add g₁ g₂ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
    | mul_X g i ih =>
      rw [map_mul]
      refine mul_mem ih ?_
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · exact hQ0
      · exact hQ1
  have hQval : ∀ h, eval pt h = 0 → Q.valuation (ι h) < 1 := fun h hh ↦ by
    obtain ⟨q₀, q₁, hq, -, -⟩ := exists_taylor_fin_two h (pt 0) (pt 1)
    rw [hpt_eq, hh, map_zero, sub_zero] at hq
    rw [hq, map_add, map_mul, map_mul, map_sub, map_sub, hιC, hιC]
    refine (Valuation.map_add_le_max' Q.valuation _ _).trans_lt (max_lt ?_ ?_)
    · change Q.valuation ((ι (X 0) - algebraMap (ZMod p) K (pt 0)) * ι q₀) < 1
      rw [map_mul]
      calc Q.valuation (ι (X 0) - algebraMap (ZMod p) K (pt 0)) * Q.valuation (ι q₀)
          ≤ Q.valuation (ι (X 0) - algebraMap (ZMod p) K (pt 0)) * 1 :=
            mul_le_mul_right ((Q.mem_integers_iff).mp (hQint q₀)) _
        _ = Q.valuation (ι (X 0) - algebraMap (ZMod p) K (pt 0)) := mul_one _
        _ < 1 := hQv0
    · change Q.valuation ((ι (X 1) - algebraMap (ZMod p) K (pt 1)) * ι q₁) < 1
      rw [map_mul]
      calc Q.valuation (ι (X 1) - algebraMap (ZMod p) K (pt 1)) * Q.valuation (ι q₁)
          ≤ Q.valuation (ι (X 1) - algebraMap (ZMod p) K (pt 1)) * 1 :=
            mul_le_mul_right ((Q.mem_integers_iff).mp (hQint q₁)) _
        _ = Q.valuation (ι (X 1) - algebraMap (ZMod p) K (pt 1)) := mul_one _
        _ < 1 := hQv1
  have hQunit : ∀ h, eval pt h ≠ 0 → ι h ≠ 0 ∧ Q.ord (ι h) = 0 ∧ Q.valuation (ι h) = 1 := by
    intro h hh
    have hc_ne : algebraMap (ZMod p) K (eval pt h) ≠ 0 := (_root_.map_ne_zero _).mpr hh
    have hc_val : Q.valuation (algebraMap (ZMod p) K (eval pt h)) = 1 := by
      have hle : Q.valuation (algebraMap (ZMod p) K (eval pt h)) ≤ 1 :=
        (Q.mem_integers_iff).mp (Q.algebraMap_mem_integers _)
      have hinv_le : Q.valuation (algebraMap (ZMod p) K (eval pt h))⁻¹ ≤ 1 := by
        rw [← map_inv₀]
        exact (Q.mem_integers_iff).mp (Q.algebraMap_mem_integers _)
      rw [map_inv₀] at hinv_le
      have hge : 1 ≤ Q.valuation (algebraMap (ZMod p) K (eval pt h)) := by
        have hpos : 0 < Q.valuation (algebraMap (ZMod p) K (eval pt h)) :=
          pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hc_ne)
        rwa [inv_le_one₀ hpos] at hinv_le
      exact le_antisymm hle hge
    have hdiff_lt : Q.valuation (ι h - algebraMap (ZMod p) K (eval pt h)) < 1 := by
      have heq : ι h - algebraMap (ZMod p) K (eval pt h) = ι (h - C (eval pt h)) := by
        rw [map_sub, hιC]
      rw [heq]
      exact hQval _ (by simp)
    have hnot_lt : ¬ Q.valuation (ι h) < 1 := by
      intro hlt
      have h1 : Q.valuation (algebraMap (ZMod p) K (eval pt h)) < 1 := by
        have heq : algebraMap (ZMod p) K (eval pt h) =
            ι h - (ι h - algebraMap (ZMod p) K (eval pt h)) := by ring
        rw [heq]
        exact (Q.valuation.map_sub_le (le_max_left _ _) (le_max_right _ _)).trans_lt
          (max_lt hlt hdiff_lt)
      rw [hc_val] at h1
      exact lt_irrefl 1 h1
    have hne : ι h ≠ 0 := fun h0 ↦ hnot_lt (by rw [h0, map_zero]; exact zero_lt_one)
    have hord0 : Q.ord (ι h) = 0 := by
      have hge : 0 ≤ Q.ord (ι h) := Q.mem_integers_iff_ord_nonneg.mp (hQint h)
      have hnotpos : ¬ 0 < Q.ord (ι h) :=
        fun hpos ↦ hnot_lt ((Q.valuation_lt_one_iff_ord_pos hne).mpr hpos)
      omega
    have hval1 : Q.valuation (ι h) = 1 :=
      le_antisymm ((Q.mem_integers_iff).mp (hQint h)) (not_lt.mp hnot_lt)
    exact ⟨hne, hord0, hval1⟩
  exact ⟨hQint, hQval, hQunit⟩

/-- Residue of `ι h` at a place where `ι (X 0)` and `ι (X 1)` are regular and have residues
`pt 0, pt 1`. -/
private lemma residue_eval_of_place_integers {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Algebra (ZMod p) K] {P : TauCeti.Place (ZMod p) K}
    (ι : MvPolynomial (Fin 2) (ZMod p) →ₐ[ZMod p] K) (pt : Fin 2 → ZMod p)
    (hx0 : ι (X 0) ∈ P.integers) (hx1 : ι (X 1) ∈ P.integers)
    (hres0 : IsLocalRing.residue P.integers ⟨ι (X 0), hx0⟩ =
      algebraMap (ZMod p) P.ResidueField (pt 0))
    (hres1 : IsLocalRing.residue P.integers ⟨ι (X 1), hx1⟩ =
      algebraMap (ZMod p) P.ResidueField (pt 1))
    (h : MvPolynomial (Fin 2) (ZMod p)) :
    ∃ hh : ι h ∈ P.integers,
      IsLocalRing.residue P.integers ⟨ι h, hh⟩ =
        algebraMap (ZMod p) P.ResidueField (eval pt h) := by
  have hιC (c : ZMod p) : ι (C c) = algebraMap (ZMod p) K c := AlgHom.commutes ι c
  induction h using MvPolynomial.induction_on with
  | C c =>
    have hc_int : ι (C c) ∈ P.integers := by rw [hιC]; exact P.algebraMap_mem_integers c
    refine ⟨hc_int, ?_⟩
    have heq : (⟨ι (C c), hc_int⟩ : P.integers) = algebraMap (ZMod p) P.integers c :=
      Subtype.ext (hιC c)
    rw [heq, eval_C, ← IsLocalRing.ResidueField.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply (ZMod p) P.integers P.ResidueField]
  | add g₁ g₂ ih₁ ih₂ =>
    obtain ⟨hg₁, hr₁⟩ := ih₁
    obtain ⟨hg₂, hr₂⟩ := ih₂
    have hadd_int : ι (g₁ + g₂) ∈ P.integers := by rw [map_add]; exact add_mem hg₁ hg₂
    refine ⟨hadd_int, ?_⟩
    have heq : (⟨ι (g₁ + g₂), hadd_int⟩ : P.integers) = ⟨ι g₁, hg₁⟩ + ⟨ι g₂, hg₂⟩ :=
      Subtype.ext (map_add ι g₁ g₂)
    rw [heq, map_add, hr₁, hr₂, _root_.map_add (eval pt), map_add]
  | mul_X g i ih =>
    obtain ⟨hg, hrg⟩ := ih
    have hXi : ι (X i) ∈ P.integers := by
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · exact hx0
      · exact hx1
    have hmul_int : ι (g * X i) ∈ P.integers := by rw [map_mul]; exact mul_mem hg hXi
    refine ⟨hmul_int, ?_⟩
    have heq : (⟨ι (g * X i), hmul_int⟩ : P.integers) = ⟨ι g, hg⟩ * ⟨ι (X i), hXi⟩ :=
      Subtype.ext (map_mul ι g (X i))
    rw [heq, map_mul, hrg, map_mul, eval_X, map_mul]
    congr 1
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · exact hres0
    · exact hres1

/-- Every smooth $\mathbb{F}_p$-point `pt` on an irreducible plane curve `f = 0` determines a
unique place `P` of its function field `K` at which `x₀, x₁` are regular and evaluate to
`pt 0, pt 1`; moreover `P` has degree `1` and `placeTraceEval P (ι (X i)) = pt i`. -/
private lemma existsUnique_place_of_smooth_point {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Algebra (ZMod p) K] (hK : TauCeti.IsFunctionField (ZMod p) K)
    {f : MvPolynomial (Fin 2) (ZMod p)} (hf_irr : Irreducible f)
    (ι : MvPolynomial (Fin 2) (ZMod p) →ₐ[ZMod p] K)
    (hker : ∀ h, ι h = 0 ↔ f ∣ h)
    (hfrac : ∀ z : K, ∃ h₁ h₂ : MvPolynomial (Fin 2) (ZMod p), ι h₂ ≠ 0 ∧ z = ι h₁ / ι h₂)
    {pt : Fin 2 → ZMod p} (hpt : eval pt f = 0)
    (hsm : eval pt (pderiv 0 f) ≠ 0 ∨ eval pt (pderiv 1 f) ≠ 0) :
    ∃! P : TauCeti.Place (ZMod p) K,
      ι (X 0) ∈ P.integers ∧ ι (X 1) ∈ P.integers ∧
      P.valuation (ι (X 0) - algebraMap (ZMod p) K (pt 0)) < 1 ∧
      P.valuation (ι (X 1) - algebraMap (ZMod p) K (pt 1)) < 1 ∧
      P.degree = 1 ∧
      TauCeti.placeTraceEval P (ι (X 0)) = pt 0 ∧
      TauCeti.placeTraceEval P (ι (X 1)) = pt 1 := by
  have hιC (c : ZMod p) : ι (C c) = algebraMap (ZMod p) K c := AlgHom.commutes ι c
  have hpt_eq : ![pt 0, pt 1] = pt := by
    ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> rfl
  -- Choose the uniformizer variable `X_oth - pt oth` where `∂_{piv} f (pt) ≠ 0`.
  have hlin_pivot : ∃ (piv oth : Fin 2), piv ≠ oth ∧ eval pt (pderiv piv f) ≠ 0 := by
    rcases hsm with h0 | h1
    · exact ⟨0, 1, by decide, h0⟩
    · exact ⟨1, 0, by decide, h1⟩
  obtain ⟨piv, oth, hne_idx, hpiv_ne⟩ := hlin_pivot
  let t : K := ι (X oth - C (pt oth))
  let zp : K := ι (X piv - C (pt piv))
  have ht_ne : t ≠ 0 := by
    intro ht0
    obtain ⟨q, hq⟩ := (hker _).mp ht0
    have hd := congrArg (pderiv piv) hq
    simp only [map_sub, pderiv_X, pderiv_C, sub_zero, Pi.single_eq_of_ne hne_idx.symm,
      Derivation.leibniz, smul_eq_mul] at hd
    have hq_ev := congrArg (eval pt) hd
    simp only [map_zero, map_add, map_mul, hpt, zero_mul, zero_add] at hq_ev
    have hq_ne : eval pt q ≠ 0 := by
      have htot := congrArg totalDegree hq
      have hX_deg : (X oth - C (pt oth) : MvPolynomial (Fin 2) (ZMod p)).totalDegree = 1 := by
        have hle : (X oth - C (pt oth) : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1 := by
          rw [sub_eq_add_neg]
          exact (totalDegree_add _ _).trans (max_le (totalDegree_X _).le (by simp))
        have hge : 1 ≤ (X oth - C (pt oth) : MvPolynomial (Fin 2) (ZMod p)).totalDegree := by
          have hmem : Finsupp.single oth 1 ∈
              (X oth - C (pt oth) : MvPolynomial (Fin 2) (ZMod p)).support := by
            rw [mem_support_iff, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_X, coeff_C]
            simp
          simpa [Finsupp.sum_single_index] using le_totalDegree hmem
        exact le_antisymm hle hge
      have hf_ne : f ≠ 0 := hf_irr.ne_zero
      have hq0 : q ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero, totalDegree_zero] at htot; omega
      rw [hX_deg, totalDegree_mul_of_isDomain hf_ne hq0] at htot
      have hf_pos : 1 ≤ f.totalDegree := by
        by_contra hlt
        have hf0 : f.totalDegree = 0 := by omega
        have hfC : f = C (f.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hf0
        have hc0 : f.coeff 0 ≠ 0 := fun hc ↦ hf_ne (by rw [hfC, hc, map_zero])
        exact hf_irr.not_isUnit (hfC ▸ hc0.isUnit.map C)
      have hq_deg : q.totalDegree = 0 := by omega
      have hqC : q = C (q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hq_deg
      rw [hqC, eval_C]
      exact fun hc ↦ hq0 (by rw [hqC, hc, map_zero])
    exact (mul_ne_zero hq_ne hpiv_ne) hq_ev.symm
  -- Taylor expansion along `(oth, piv)`.
  have htaylor : ∀ h : MvPolynomial (Fin 2) (ZMod p),
      ∃ q_oth q_piv : MvPolynomial (Fin 2) (ZMod p),
        h - C (eval pt h) = (X oth - C (pt oth)) * q_oth + (X piv - C (pt piv)) * q_piv ∧
        eval pt q_piv = eval pt (pderiv piv h) := fun h ↦ by
    obtain ⟨q₀, q₁, hq, hq₀, hq₁⟩ := exists_taylor_fin_two h (pt 0) (pt 1)
    rw [hpt_eq] at hq hq₀ hq₁
    rcases fin2_eq_zero_or_one piv with rfl | rfl <;>
      rcases fin2_eq_zero_or_one oth with rfl | rfl
    · exact (hne_idx rfl).elim
    · exact ⟨q₁, q₀, by linear_combination hq, hq₀⟩
    · exact ⟨q₀, q₁, hq, hq₁⟩
    · exact (hne_idx rfl).elim
  -- Existence of a place `P` dominating `ι.range` with maximal ideal containing `ker (eval pt)`.
  let R : Subring K := ι.range.toSubring
  have hkR : ∀ c : ZMod p, algebraMap (ZMod p) K c ∈ R := fun c ↦ ⟨C c, hιC c⟩
  let I : Ideal R :=
    { carrier := {r : R | ∀ h : MvPolynomial (Fin 2) (ZMod p), ι h = r.val → eval pt h = 0}
      zero_mem' := fun h hh ↦ by
        obtain ⟨q, hq⟩ := (hker h).mp hh
        rw [hq, map_mul, hpt, zero_mul]
      add_mem' := fun {r₁ r₂} hr₁ hr₂ h hh ↦ by
        obtain ⟨h₁, hh₁⟩ := r₁.property
        obtain ⟨h₂, hh₂⟩ := r₂.property
        change ι h₁ = r₁.val at hh₁
        change ι h₂ = r₂.val at hh₂
        have hdiff : ι (h - (h₁ + h₂)) = 0 := by
          rw [map_sub, map_add, hh, hh₁, hh₂, Subring.coe_add, sub_self]
        obtain ⟨q, hq⟩ := (hker _).mp hdiff
        have hev := congrArg (eval pt) hq
        rw [map_sub, map_add, map_mul, hpt, zero_mul, hr₁ h₁ hh₁, hr₂ h₂ hh₂, add_zero,
          sub_zero] at hev
        exact hev
      smul_mem' := fun r₁ {r₂} hr₂ h hh ↦ by
        obtain ⟨h₁, hh₁⟩ := r₁.property
        obtain ⟨h₂, hh₂⟩ := r₂.property
        change ι h₁ = r₁.val at hh₁
        change ι h₂ = r₂.val at hh₂
        have hdiff : ι (h - h₁ * h₂) = 0 := by
          rw [map_sub, map_mul, hh, hh₁, hh₂, smul_eq_mul, Subring.coe_mul, sub_self]
        obtain ⟨q, hq⟩ := (hker _).mp hdiff
        have hev := congrArg (eval pt) hq
        rw [map_sub, map_mul, map_mul, hpt, zero_mul, hr₂ h₂ hh₂, mul_zero, sub_zero] at hev
        exact hev }
  have hI_top : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
    have h0 : eval pt (1 : MvPolynomial (Fin 2) (ZMod p)) = 0 := h1 1 (map_one ι)
    rw [map_one] at h0
    exact one_ne_zero h0
  have hI_bot : I ≠ ⊥ := by
    intro hbot
    have htR : t ∈ R := ⟨X oth - C (pt oth), rfl⟩
    have htI : (⟨t, htR⟩ : R) ∈ I := fun h hh ↦ by
      have hdiff : ι (h - (X oth - C (pt oth))) = 0 := by rw [map_sub, hh]; exact sub_self _
      obtain ⟨q, hq⟩ := (hker _).mp hdiff
      have hev := congrArg (eval pt) hq
      rw [map_sub, map_sub, eval_X, eval_C, sub_self, sub_zero, map_mul, hpt, zero_mul] at hev
      exact hev
    rw [hbot, Submodule.mem_bot] at htI
    exact ht_ne (congrArg Subtype.val htI)
  obtain ⟨P, hP_intR, hP_valI⟩ :=
    TauCeti.Place.exists_forall_mem_integers_and_valuation_lt_one hK hkR hI_top hI_bot
  -- Check `P` satisfies the initial valuation bounds.
  have hP0_int : ι (X 0) ∈ P.integers := hP_intR ⟨ι (X 0), ⟨X 0, rfl⟩⟩
  have hP1_int : ι (X 1) ∈ P.integers := hP_intR ⟨ι (X 1), ⟨X 1, rfl⟩⟩
  have hPval_zero : ∀ h, eval pt h = 0 → P.valuation (ι h) < 1 := fun h hh ↦ by
    have hr : (⟨ι h, ⟨h, rfl⟩⟩ : R) ∈ I := fun h' hh' ↦ by
      have hdiff : ι (h' - h) = 0 := by rw [map_sub, hh', sub_self]
      obtain ⟨q, hq⟩ := (hker _).mp hdiff
      have hev := congrArg (eval pt) hq
      rw [map_sub, hh, sub_zero, map_mul, hpt, zero_mul] at hev
      exact hev
    exact hP_valI ⟨ι h, ⟨h, rfl⟩⟩ hr
  have hPv0 : P.valuation (ι (X 0) - algebraMap (ZMod p) K (pt 0)) < 1 := by
    rw [← hιC (pt 0), ← map_sub]
    exact hPval_zero _ (by simp)
  have hPv1 : P.valuation (ι (X 1) - algebraMap (ZMod p) K (pt 1)) < 1 := by
    rw [← hιC (pt 1), ← map_sub]
    exact hPval_zero _ (by simp)
  obtain ⟨hPint, hPval, hPunit⟩ :=
    place_properties_of_eval_coords ι pt hP0_int hP1_int hPv0 hPv1
  -- Taylor expand `f` to express `zp = -t * (ι g_oth / ι g_piv)`.
  obtain ⟨g_oth, g_piv, hf_tay, hgpiv_ev⟩ := htaylor f
  rw [hpt, map_zero, sub_zero] at hf_tay
  have hgpiv_ev_ne : eval pt g_piv ≠ 0 := hgpiv_ev ▸ hpiv_ne
  obtain ⟨hgpiv_ne, hgpiv_ordP, -⟩ := hPunit g_piv hgpiv_ev_ne
  have hzp_eq : zp = -(t * (ι g_oth / ι g_piv)) := by
    have hf0 : ι f = 0 := (hker f).mpr dvd_rfl
    have hf0' : t * ι g_oth + zp * ι g_piv = 0 := by
      have h1 := congrArg ι hf_tay
      rw [hf0, map_add, map_mul, map_mul] at h1
      exact h1.symm
    have hmul : zp * ι g_piv = -(t * ι g_oth) := by linear_combination hf0'
    rw [← mul_div_assoc, eq_neg_iff_add_eq_zero]
    apply mul_right_cancel₀ hgpiv_ne
    rw [add_mul, div_mul_cancel₀ _ hgpiv_ne, zero_mul]
    linear_combination hmul
  have ht_ordP_pos : 0 < P.ord t :=
    (P.valuation_lt_one_iff_ord_pos ht_ne).mp (hPval _ (by simp))
  -- Key factorization: every nonzero `ι h` equals `t^k * (ι u / ι w)` with `u(pt), w(pt) ≠ 0`.
  have hfac : ∀ n : ℕ, ∀ h : MvPolynomial (Fin 2) (ZMod p),
      ι h ≠ 0 → (P.ord (ι h)).toNat = n →
      ∃ (k : ℕ) (u w : MvPolynomial (Fin 2) (ZMod p)),
        eval pt u ≠ 0 ∧ eval pt w ≠ 0 ∧ ι h = t ^ k * (ι u / ι w) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro h hh_ne hn
      by_cases hev : eval pt h = 0
      · obtain ⟨q_oth, q_piv, hq, -⟩ := htaylor h
        rw [hev, map_zero, sub_zero] at hq
        let h' : MvPolynomial (Fin 2) (ZMod p) := q_oth * g_piv - g_oth * q_piv
        have hh_eq : ι h = t * (ι h' / ι g_piv) := by
          have hq_ι : ι h = t * ι q_oth + zp * ι q_piv := by
            have := congrArg ι hq
            simpa only [map_add, map_mul] using this
          rw [hq_ι, hzp_eq]
          field_simp [hgpiv_ne]
          simp only [h', map_sub, map_mul]
          ring
        have hh'_ne : ι h' ≠ 0 := by
          intro h0; rw [h0, zero_div, mul_zero] at hh_eq; exact hh_ne hh_eq
        have hord_eq : P.ord (ι h) = P.ord t + P.ord (ι h') := by
          rw [hh_eq, P.ord_mul ht_ne (div_ne_zero hh'_ne hgpiv_ne),
            P.ord_div hh'_ne hgpiv_ne, hgpiv_ordP, sub_zero]
        have hord_h'_nonneg : 0 ≤ P.ord (ι h') := P.mem_integers_iff_ord_nonneg.mp (hPint h')
        have hlt : (P.ord (ι h')).toNat < n := by omega
        obtain ⟨k', u, w, hu, hw, hh'_fac⟩ := ih _ hlt h' hh'_ne rfl
        have hwg : eval pt (w * g_piv) ≠ 0 := by
          rw [map_mul]; exact mul_ne_zero hw hgpiv_ev_ne
        refine ⟨k' + 1, u, w * g_piv, hu, hwg, ?_⟩
        rw [hh_eq, hh'_fac, map_mul, pow_succ']
        have hw_ne : ι w ≠ 0 := (hPunit w hw).1
        field_simp [hw_ne, hgpiv_ne]
      · refine ⟨0, h, 1, hev, by rw [map_one]; exact one_ne_zero, by simp⟩
  -- Deduce `P.degree = 1`.
  have hP_deg1 : P.degree = 1 := by
    rw [P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one]
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz_ne
    · exact ⟨0, by simp⟩
    obtain ⟨h₁, h₂, hh₂_ne, rfl⟩ := hfrac z
    have hh₁_ne : ι h₁ ≠ 0 := fun h0 ↦ hz_ne (by rw [h0, zero_div])
    obtain ⟨k₁, u₁, w₁, hu₁, hw₁, hh₁_fac⟩ := hfac _ h₁ hh₁_ne rfl
    obtain ⟨k₂, u₂, w₂, hu₂, hw₂, hh₂_fac⟩ := hfac _ h₂ hh₂_ne rfl
    obtain ⟨hu₁_ne, hu₁_ord, -⟩ := hPunit u₁ hu₁
    obtain ⟨hw₁_ne, hw₁_ord, -⟩ := hPunit w₁ hw₁
    obtain ⟨hu₂_ne, hu₂_ord, -⟩ := hPunit u₂ hu₂
    obtain ⟨hw₂_ne, hw₂_ord, -⟩ := hPunit w₂ hw₂
    have hord₁ : P.ord (ι h₁) = (k₁ : ℤ) * P.ord t := by
      rw [hh₁_fac, P.ord_mul (pow_ne_zero k₁ ht_ne) (div_ne_zero hu₁_ne hw₁_ne),
        P.ord_pow, P.ord_div hu₁_ne hw₁_ne, hu₁_ord, hw₁_ord, sub_self, add_zero]
    have hord₂ : P.ord (ι h₂) = (k₂ : ℤ) * P.ord t := by
      rw [hh₂_fac, P.ord_mul (pow_ne_zero k₂ ht_ne) (div_ne_zero hu₂_ne hw₂_ne),
        P.ord_pow, P.ord_div hu₂_ne hw₂_ne, hu₂_ord, hw₂_ord, sub_self, add_zero]
    have hord_z : P.ord (ι h₁ / ι h₂) = ((k₁ : ℤ) - (k₂ : ℤ)) * P.ord t := by
      rw [P.ord_div hh₁_ne hh₂_ne, hord₁, hord₂]; ring
    have hge : 0 ≤ P.ord (ι h₁ / ι h₂) := P.mem_integers_iff_ord_nonneg.mp hz
    have hk_le : k₂ ≤ k₁ := by nlinarith
    rcases eq_or_lt_of_le hk_le with rfl | hlt
    · let num : MvPolynomial (Fin 2) (ZMod p) := u₁ * w₂
      let den : MvPolynomial (Fin 2) (ZMod p) := w₁ * u₂
      have hden_ev : eval pt den ≠ 0 := by
        dsimp only [den]; rw [map_mul]; exact mul_ne_zero hw₁ hu₂
      obtain ⟨hden_ne, -, hden_val⟩ := hPunit den hden_ev
      let c : ZMod p := eval pt num / eval pt den
      refine ⟨c, ?_⟩
      have hquot : ι h₁ / ι h₂ = ι num / ι den := by
        rw [hh₁_fac, hh₂_fac]
        simp only [num, den, map_mul]
        have htk : t ^ k₂ ≠ 0 := pow_ne_zero k₂ ht_ne
        field_simp [htk, hw₁_ne, hw₂_ne, hu₂_ne]
      have hsub_eq : ι h₁ / ι h₂ - algebraMap (ZMod p) K c =
          ι (num - C c * den) / ι den := by
        rw [hquot, map_sub, map_mul ι (C c) den, hιC]
        field_simp [hden_ne]
      rw [hsub_eq, map_div₀, hden_val, div_one]
      apply hPval
      simp only [c, map_sub, map_mul, eval_C]
      rw [div_mul_cancel₀ _ hden_ev, sub_self]
    · refine ⟨0, ?_⟩
      rw [map_zero, sub_zero]
      refine (P.valuation_lt_one_iff_ord_pos hz_ne).mpr ?_
      rw [hord_z]
      exact mul_pos (by omega) ht_ordP_pos
  -- Trace evaluations at `P`.
  have htr0 : TauCeti.placeTraceEval P (ι (X 0)) = pt 0 :=
    TauCeti.placeTraceEval_eq_of_degree_eq_one hP_deg1 hP0_int (pt 0)
      (residue_eq_algebraMap_of_valuation_sub_lt_one hP0_int hPv0)
  have htr1 : TauCeti.placeTraceEval P (ι (X 1)) = pt 1 :=
    TauCeti.placeTraceEval_eq_of_degree_eq_one hP_deg1 hP1_int (pt 1)
      (residue_eq_algebraMap_of_valuation_sub_lt_one hP1_int hPv1)
  -- Uniqueness: any such `Q` satisfies `P.integers ≤ Q.integers`, hence `Q = P`.
  refine ⟨P, ⟨hP0_int, hP1_int, hPv0, hPv1, hP_deg1, htr0, htr1⟩, ?_⟩
  rintro Q ⟨hQ0, hQ1, hQv0, hQv1, -, -, -⟩
  obtain ⟨-, hQval, hQunit⟩ := place_properties_of_eval_coords ι pt hQ0 hQ1 hQv0 hQv1
  have ht_ordQ_pos : 0 < Q.ord t :=
    (Q.valuation_lt_one_iff_ord_pos ht_ne).mp (hQval _ (by simp))
  symm
  refine TauCeti.Place.eq_of_integers_le fun z hz ↦ ?_
  rcases eq_or_ne z 0 with rfl | hz_ne
  · exact Q.integers.zero_mem
  obtain ⟨h₁, h₂, hh₂_ne, rfl⟩ := hfrac z
  have hh₁_ne : ι h₁ ≠ 0 := fun h0 ↦ hz_ne (by rw [h0, zero_div])
  obtain ⟨k₁, u₁, w₁, hu₁, hw₁, hh₁_fac⟩ := hfac _ h₁ hh₁_ne rfl
  obtain ⟨k₂, u₂, w₂, hu₂, hw₂, hh₂_fac⟩ := hfac _ h₂ hh₂_ne rfl
  have hord_of : ∀ R : TauCeti.Place (ZMod p) K,
      (∀ u, eval pt u ≠ 0 → ι u ≠ 0 ∧ R.ord (ι u) = 0 ∧ R.valuation (ι u) = 1) →
      R.ord (ι h₁ / ι h₂) = ((k₁ : ℤ) - (k₂ : ℤ)) * R.ord t := fun R hRunit ↦ by
    obtain ⟨hu₁_ne, hu₁_ord, -⟩ := hRunit u₁ hu₁
    obtain ⟨hw₁_ne, hw₁_ord, -⟩ := hRunit w₁ hw₁
    obtain ⟨hu₂_ne, hu₂_ord, -⟩ := hRunit u₂ hu₂
    obtain ⟨hw₂_ne, hw₂_ord, -⟩ := hRunit w₂ hw₂
    have h1 : R.ord (ι h₁) = (k₁ : ℤ) * R.ord t := by
      rw [hh₁_fac, R.ord_mul (pow_ne_zero k₁ ht_ne) (div_ne_zero hu₁_ne hw₁_ne),
        R.ord_pow, R.ord_div hu₁_ne hw₁_ne, hu₁_ord, hw₁_ord, sub_self, add_zero]
    have h2 : R.ord (ι h₂) = (k₂ : ℤ) * R.ord t := by
      rw [hh₂_fac, R.ord_mul (pow_ne_zero k₂ ht_ne) (div_ne_zero hu₂_ne hw₂_ne),
        R.ord_pow, R.ord_div hu₂_ne hw₂_ne, hu₂_ord, hw₂_ord, sub_self, add_zero]
    rw [R.ord_div hh₁_ne hh₂_ne, h1, h2]; ring
  have hP_ord : P.ord (ι h₁ / ι h₂) = ((k₁ : ℤ) - (k₂ : ℤ)) * P.ord t := hord_of P hPunit
  have hQ_ord : Q.ord (ι h₁ / ι h₂) = ((k₁ : ℤ) - (k₂ : ℤ)) * Q.ord t := hord_of Q hQunit
  have hgeP : 0 ≤ P.ord (ι h₁ / ι h₂) := P.mem_integers_iff_ord_nonneg.mp hz
  have hk_le : (k₂ : ℤ) ≤ (k₁ : ℤ) := by nlinarith
  exact Q.mem_integers_iff_ord_nonneg.mpr (by rw [hQ_ord]; nlinarith)

end SmoothPointPlaceBridge

/-! ### 2. Geometrically irreducible curves with `2 ≤ d` and `4 * d^2 < p` -/

section GeometricallyIrreducibleCurve

private lemma card_support_le_degree_of_nonneg {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) {D : TauCeti.Divisor k F} (hD : 0 ≤ D) :
    (D.support.card : ℤ) ≤ TauCeti.Divisor.degree D := by
  rw [TauCeti.Divisor.degree_apply]
  calc (D.support.card : ℤ) = ∑ _P ∈ D.support, (1 : ℤ) := by simp
    _ ≤ ∑ P ∈ D.support, D.coeff P * (P.degree : ℤ) := by
      refine Finset.sum_le_sum fun P hP ↦ ?_
      have hne : D.coeff P ≠ 0 := TauCeti.AlgebraicGeometry.WeilDivisor.mem_support_iff.mp hP
      have hge0 : 0 ≤ D.coeff P := hD P
      have _ : FiniteDimensional k P.ResidueField := P.finiteDimensional_residueField hF
      have hdeg1 : 1 ≤ P.degree := P.one_le_degree
      have h1 : (1 : ℤ) ≤ D.coeff P := by omega
      have h2 : (1 : ℤ) ≤ (P.degree : ℤ) := by exact_mod_cast hdeg1
      nlinarith

private lemma natDegree_bivariate_symm_le_totalDegree {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin 2) R) :
    ((Polynomial.Bivariate.equivMvPolynomial R).symm f).natDegree ≤ f.totalDegree := by
  classical
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr ↦ ?_
  rw [f.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hs_tot : s 0 + s 1 ≤ f.totalDegree := by
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using le_totalDegree hs
  have hmon : (Polynomial.Bivariate.equivMvPolynomial R).symm (monomial s (f.coeff s)) =
      Polynomial.C (Polynomial.C (f.coeff s) * Polynomial.X ^ s 0) * Polynomial.X ^ s 1 := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, map_mul, map_mul,
      map_pow, map_pow, Polynomial.Bivariate.equivMvPolynomial_symm_C,
      Polynomial.Bivariate.equivMvPolynomial_symm_X_0,
      Polynomial.Bivariate.equivMvPolynomial_symm_X_1, ← mul_assoc, ← Polynomial.C_pow,
      ← Polynomial.C_mul]
  rw [hmon, Polynomial.coeff_C_mul_X_pow]
  simp only [show r ≠ s 1 by omega, ↓reduceIte]

private lemma finiteDimensional_and_finrank_adjoin_le_totalDegree {k K : Type*}
    [Field k] [Field K] [Algebra k K] {g : MvPolynomial (Fin 2) k} (hg : g ≠ 0) {u v : K}
    (hu : Transcendental k u) (hgen : k⟮u, v⟯ = ⊤) (heval : aeval ![u, v] g = 0) :
    FiniteDimensional k⟮u⟯ K ∧ Module.finrank k⟮u⟯ K ≤ g.totalDegree := by
  set q := (Polynomial.Bivariate.equivMvPolynomial k).symm g
  have hq : q ≠ 0 := (map_ne_zero_iff _ (AlgEquiv.injective _)).mpr hg
  set u' := IntermediateField.AdjoinSimple.gen k u
  have hu' : Transcendental k u' :=
    (transcendental_algebraMap_iff (algebraMap k⟮u⟯ K).injective).mp
      (by rwa [IntermediateField.AdjoinSimple.algebraMap_gen])
  let _ : Algebra (Polynomial k) k⟮u⟯ := (Polynomial.aeval u').toRingHom.toAlgebra
  have _ : IsScalarTower k (Polynomial k) k⟮u⟯ := .of_algebraMap_eq fun c ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  let q_u := q.map (algebraMap (Polynomial k) k⟮u⟯)
  have hqu_ne : q_u ≠ 0 :=
    (Polynomial.map_ne_zero_iff (transcendental_iff_injective.mp hu')).mpr hq
  have hqu_eval : Polynomial.aeval v q_u = 0 := by
    rw [Polynomial.Bivariate.aeval_map_eq_aeval_equivMvPolynomial, AlgEquiv.apply_symm_apply]
    convert heval using 2
    ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      simp [RingHom.algebraMap_toAlgebra, u']
  have hv_int : IsIntegral k⟮u⟯ v := IsAlgebraic.isIntegral ⟨q_u, hqu_ne, hqu_eval⟩
  have htop : k⟮u⟯⟮v⟯ = ⊤ := IntermediateField.restrictScalars_injective k <| by
    rw [IntermediateField.adjoin_simple_adjoin_simple, hgen, IntermediateField.restrictScalars_top]
  have he := ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv
  have _ : FiniteDimensional k⟮u⟯ k⟮u⟯⟮v⟯ := IntermediateField.adjoin.finiteDimensional hv_int
  refine ⟨he.finiteDimensional, ?_⟩
  have hfr_eq : Module.finrank k⟮u⟯ K = (minpoly k⟮u⟯ v).natDegree := by
    rw [← LinearEquiv.finrank_eq he, IntermediateField.adjoin.finrank hv_int]
  rw [hfr_eq]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd k⟮u⟯ v hqu_eval) hqu_ne).trans
    (Polynomial.natDegree_map_le.trans (natDegree_bivariate_symm_le_totalDegree g))

private lemma exists_pderiv_ne_zero_of_lt_char {p : ℕ} [Fact p.Prime]
    {f : MvPolynomial (Fin 2) (ZMod p)} (hd1 : 1 ≤ f.totalDegree) (hdp : f.totalDegree < p) :
    ∃ i : Fin 2, pderiv i f ≠ 0 := by
  classical
  have hne : f ≠ 0 := fun h0 ↦ by rw [h0, totalDegree_zero] at hd1; omega
  have hsupp_ne : f.support.Nonempty := support_nonempty.mpr hne
  obtain ⟨s, hs, hs_max⟩ := Finset.exists_mem_eq_sup f.support hsupp_ne (fun m ↦ m.sum fun _ e ↦ e)
  have htot : s 0 + s 1 = f.totalDegree := by
    have h1 : f.totalDegree = s.sum fun _ e ↦ e := by rw [totalDegree, ← hs_max]
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using h1.symm
  have hpos : ∃ i : Fin 2, 1 ≤ s i := by
    by_contra! hall
    have h0 := hall 0
    have h1 := hall 1
    omega
  obtain ⟨i, hi_pos⟩ := hpos
  refine ⟨i, fun h0 ↦ ?_⟩
  have hsi_lt : s i < p := by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> omega
  have hcast_ne : ((s i : ℕ) : ZMod p) ≠ 0 := by
    intro hc
    have hdvd : p ∣ s i := (ZMod.natCast_eq_zero_iff (s i) p).mp hc
    exact Nat.not_dvd_of_pos_of_lt hi_pos hsi_lt hdvd
  have hcoeff := congrArg (fun g ↦ g.coeff (s - Finsupp.single i 1)) h0
  rw [show (0 : MvPolynomial (Fin 2) (ZMod p)).coeff (s - Finsupp.single i 1) = 0 from rfl,
    coeff_pderiv] at hcoeff
  have hadd : s - Finsupp.single i 1 + Finsupp.single i 1 = s := by
    ext j
    simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hji
    · subst hji; omega
    · simp
  have hval : (s - Finsupp.single i 1 : Fin 2 →₀ ℕ) i + 1 = s i := by
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
  rw [hadd, ← Nat.cast_add_one, hval] at hcoeff
  exact (mul_ne_zero (mem_support_iff.mp hs) hcast_ne) hcoeff

private lemma not_dvd_aeval_X_of_irreducible_deg_ge_two {L : Type*} [Field L] [IsAlgClosed L]
    {g : MvPolynomial (Fin 2) L} (hg_irr : Irreducible g) (hg_deg : 2 ≤ g.totalDegree)
    (i : Fin 2) :
    ∀ q : Polynomial L, q ≠ 0 → ¬ (g ∣ Polynomial.aeval (X i : MvPolynomial (Fin 2) L) q) := by
  intro q
  induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
  | ind n ih =>
    intro hq0 hdvd
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hn] at hq0 hdvd
      rw [Polynomial.aeval_C] at hdvd
      have hc0 : q.coeff 0 ≠ 0 := fun hc ↦ hq0 (by rw [hc, map_zero])
      have hcu : IsUnit (C (q.coeff 0) : MvPolynomial (Fin 2) L) := hc0.isUnit.map C
      exact hg_irr.not_isUnit (isUnit_of_dvd_unit hdvd hcu)
    · have hdeg_ne : q.degree ≠ 0 := by
        intro h0
        have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
        omega
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hdeg_ne
      obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hq'_ne : q' ≠ 0 := right_ne_zero_of_mul (hq' ▸ hq0)
      have hdeg_q' : q'.natDegree < n := by
        have h1 := congrArg Polynomial.natDegree hq'
        rw [hn, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq'_ne,
          Polynomial.natDegree_X_sub_C] at h1
        omega
      rw [hq', map_mul] at hdvd
      rcases hg_irr.prime.dvd_or_dvd hdvd with hlin | hrem
      · obtain ⟨u, hu⟩ := hlin
        have hX_eq : Polynomial.aeval (X i : MvPolynomial (Fin 2) L)
            (Polynomial.X - Polynomial.C r) = X i - C r := by simp
        rw [hX_eq] at hu
        have hu_ne : u ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hu
          have hcf := congrArg (fun p ↦ p.coeff (Finsupp.single i 1)) hu
          simp [coeff_X, coeff_C] at hcf
        have htot := congrArg totalDegree hu
        rw [totalDegree_mul_of_isDomain hg_irr.ne_zero hu_ne] at htot
        have hle : (X i - C r : MvPolynomial (Fin 2) L).totalDegree ≤ 1 := by
          rw [sub_eq_add_neg]
          exact (totalDegree_add _ _).trans (max_le (totalDegree_X _).le (by simp))
        omega
      · exact ih q'.natDegree hdeg_q' q' rfl hq'_ne hrem

/-- Abstract function-field core of the geometrically irreducible plane-curve point-count and
Bombieri--Chalk--Smith exponential-sum bounds. -/
private lemma pointCount_and_expSum_of_functionField {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Algebra (ZMod p) K]
    (hK : TauCeti.IsFunctionField (ZMod p) K) (hex : IsIntegrallyClosedIn (ZMod p) K)
    {f : MvPolynomial (Fin 2) (ZMod p)} (hf_irr : Irreducible f)
    (hd2 : 2 ≤ f.totalDegree) (hdp : f.totalDegree < p)
    (ι : MvPolynomial (Fin 2) (ZMod p) →ₐ[ZMod p] K)
    (hker : ∀ h, ι h = 0 ↔ f ∣ h)
    (hfrac : ∀ z : K, ∃ h₁ h₂ : MvPolynomial (Fin 2) (ZMod p), ι h₂ ≠ 0 ∧ z = ι h₁ / ι h₂)
    (hgenus : TauCeti.genus (ZMod p) K ≤ (f.totalDegree - 1) * (f.totalDegree - 2) / 2)
    (hx₀_trans : Transcendental (ZMod p) (ι (X 0)))
    (hx₁_trans : Transcendental (ZMod p) (ι (X 1)))
    (hfd_x₀ : FiniteDimensional (ZMod p)⟮ι (X 0)⟯ K)
    (hdeg_x₀ : Module.finrank (ZMod p)⟮ι (X 0)⟯ K ≤ f.totalDegree)
    (hdeg_x₁ : Module.finrank (ZMod p)⟮ι (X 1)⟯ K ≤ f.totalDegree) :
    |(affineHypersurfaceCard (ZMod p) f : ℝ) - p| ≤
        ((f.totalDegree : ℝ) - 1) * ((f.totalDegree : ℝ) - 2) * Real.sqrt p +
          (f.totalDegree : ℝ) ^ 3 + f.totalDegree + 1 ∧
      (4 * f.totalDegree ^ 2 < p →
        ‖∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) f, (ZMod.stdAddChar (x 0) : ℂ)‖ ≤
          (3 / 2 : ℝ) * (f.totalDegree : ℝ) ^ 2 * Real.sqrt p) := by
  classical
  set d : ℕ := f.totalDegree
  let x₀ : K := ι (X 0)
  let x₁ : K := ι (X 1)
  have hx₀_ne : x₀ ≠ 0 := hx₀_trans.ne_zero
  have hx₁_ne : x₁ ≠ 0 := hx₁_trans.ne_zero
  -- Set up the pole divisor `S` of `x₀` and apply the Bombieri--Weil Artin--Schreier bound.
  let u₀ : Kˣ := Units.mk0 x₀ hx₀_ne
  let S : Finset (TauCeti.Place (ZMod p) K) := (TauCeti.Divisor.poles hK u₀).support
  let m : TauCeti.Place (ZMod p) K → ℕ := fun P ↦ (-P.ord x₀).toNat
  have hdeg_poles_x₀ : TauCeti.Divisor.degree (TauCeti.Divisor.poles hK u₀) =
      (Module.finrank (ZMod p)⟮x₀⟯ K : ℤ) :=
    TauCeti.Divisor.degree_poles hK u₀ hx₀_trans
  have hord : ∀ P ∈ S, P.ord x₀ = -(m P : ℤ) := fun P hP ↦ by
    have hlt : P.ord x₀ < 0 := (TauCeti.Divisor.mem_support_poles_iff hK).mp hP
    have hcast : ((m P : ℕ) : ℤ) = -P.ord x₀ := Int.toNat_of_nonneg (by omega)
    omega
  have hsum_mp : ∑ P ∈ S, m P * P.degree = Module.finrank (ZMod p)⟮x₀⟯ K := by
    have hcast : ((∑ P ∈ S, m P * P.degree : ℕ) : ℤ) =
        (Module.finrank (ZMod p)⟮x₀⟯ K : ℤ) := by
      rw [← hdeg_poles_x₀, TauCeti.Divisor.degree_apply, Nat.cast_sum]
      refine Finset.sum_congr rfl fun P hP ↦ ?_
      change ((m P * P.degree : ℕ) : ℤ) =
        (TauCeti.Divisor.poles hK u₀).coeff P * (P.degree : ℤ)
      rw [TauCeti.Divisor.coeff_poles, Units.val_mk0, hord P hP, neg_neg,
        max_eq_left (Int.natCast_nonneg (m P)), Nat.cast_mul]
    exact_mod_cast hcast
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := hsum_mp
    rw [hemp, Finset.sum_empty] at h0
    have hpos : 0 < Module.finrank (ZMod p)⟮x₀⟯ K := Module.finrank_pos
    omega
  have hprime : ∀ P ∈ S, ¬ p ∣ m P := fun P hP ↦ by
    have hlt : P.ord x₀ < 0 := (TauCeti.Divisor.mem_support_poles_iff hK).mp hP
    have hm_pos : 0 < m P := by
      have hcast : ((m P : ℕ) : ℤ) = -P.ord x₀ := Int.toNat_of_nonneg (by omega)
      omega
    have _ : FiniteDimensional (ZMod p) P.ResidueField := P.finiteDimensional_residueField hK
    have hPdeg : 1 ≤ P.degree := P.one_le_degree
    have hm_le : m P ≤ d := by
      calc m P = m P * 1 := (mul_one _).symm
        _ ≤ m P * P.degree := Nat.mul_le_mul_left _ hPdeg
        _ ≤ ∑ Q ∈ S, m Q * Q.degree :=
          Finset.single_le_sum (f := fun Q ↦ m Q * Q.degree) (fun _ _ ↦ Nat.zero_le _) hP
        _ = Module.finrank (ZMod p)⟮x₀⟯ K := hsum_mp
        _ ≤ d := hdeg_x₀
    exact Nat.not_dvd_of_pos_of_lt hm_pos (lt_of_le_of_lt hm_le hdp)
  have hreg : ∀ P : TauCeti.Place (ZMod p) K, P ∉ S → x₀ ∈ P.integers := fun P hP ↦ by
    rw [P.mem_integers_iff_ord_nonneg]
    have hnot := (TauCeti.Divisor.mem_support_poles_iff hK).not.mp hP
    simpa [u₀] using not_lt.mp hnot
  let U : Finset (TauCeti.Place (ZMod p) K) :=
    (TauCeti.finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S)
  have h2g : 2 * (TauCeti.genus (ZMod p) K : ℤ) ≤ ((d : ℤ) - 1) * ((d : ℤ) - 2) := by
    have hnat : 2 * TauCeti.genus (ZMod p) K ≤ (d - 1) * (d - 2) :=
      (Nat.mul_le_mul_left 2 hgenus).trans (Nat.mul_div_le _ 2)
    have hcast : (2 * TauCeti.genus (ZMod p) K : ℤ) ≤ (((d - 1) * (d - 2) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    have hsub1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
    have hsub2 : ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 := by omega
    push_cast at hcast
    rw [hsub1, hsub2] at hcast
    exact hcast
  have hweil_raw := TauCeti.norm_sum_stdAddChar_placeTraceEval_le hK hex S m hS_ne hord hprime hreg
  have hdeg_bound : (2 * (TauCeti.genus (ZMod p) K : ℤ) - 2 +
      ∑ P ∈ S, ((m P : ℤ) + 1) * (P.degree : ℤ)) ≤ (d : ℤ) ^ 2 - (d : ℤ) := by
    have hcond : ∑ P ∈ S, ((m P : ℤ) + 1) * (P.degree : ℤ) ≤ 2 * (d : ℤ) := by
      calc ∑ P ∈ S, ((m P : ℤ) + 1) * (P.degree : ℤ)
          ≤ ∑ P ∈ S, (2 * (m P : ℤ)) * (P.degree : ℤ) := by
            refine Finset.sum_le_sum fun P hP ↦ ?_
            have hlt : P.ord x₀ < 0 := (TauCeti.Divisor.mem_support_poles_iff hK).mp hP
            have hm1 : (1 : ℤ) ≤ (m P : ℤ) := by
              have hcast : ((m P : ℕ) : ℤ) = -P.ord x₀ := Int.toNat_of_nonneg (by omega)
              omega
            exact mul_le_mul_of_nonneg_right (by linarith) (Int.natCast_nonneg _)
        _ = 2 * ((∑ P ∈ S, m P * P.degree : ℕ) : ℤ) := by
            rw [Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun P _ ↦ by push_cast; ring
        _ ≤ 2 * (d : ℤ) := by
            rw [hsum_mp]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdeg_x₀) (by norm_num)
    linarith
  have hweil : ‖∑ P ∈ U, (ZMod.stdAddChar (TauCeti.placeTraceEval P x₀) : ℂ)‖ ≤
      ((d : ℝ) ^ 2 - (d : ℝ)) * Real.sqrt p := by
    refine hweil_raw.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg p))
    exact_mod_cast hdeg_bound
  -- Compare `∑_{P ∈ U}` with `∑_{z ∈ V(f)}` via the smooth-point-to-rational-place bijection.
  let V_f : Finset (Fin 2 → ZMod p) := affineHypersurfaceZeroFinset (ZMod p) f
  let V_sing : Finset (Fin 2 → ZMod p) :=
    V_f.filter fun z ↦ eval z (pderiv 0 f) = 0 ∧ eval z (pderiv 1 f) = 0
  let V_sm : Finset (Fin 2 → ZMod p) :=
    V_f.filter fun z ↦ ¬ (eval z (pderiv 0 f) = 0 ∧ eval z (pderiv 1 f) = 0)
  have hVsing_card : V_sing.card ≤ d * (d - 1) := by
    obtain ⟨i₀, hi₀⟩ := exists_pderiv_ne_zero_of_lt_char (by omega) hdp
    have hbez := Irreducible.natCard_singularAffineZeros_le (ZMod p) hf_irr (by omega) hi₀
    have hcard_eq : V_sing.card =
        Nat.card {z : Fin 2 → ZMod p // aeval z f = 0 ∧ ∀ j : Fin 2, aeval z (pderiv j f) = 0} := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ ?_)
      simp only [V_sing, V_f, Finset.mem_filter, mem_affineHypersurfaceZeroFinset_iff,
        aeval_eq_eval]
      constructor
      · rintro ⟨hf0, h0, h1⟩
        exact ⟨hf0, fun j ↦ by rcases fin2_eq_zero_or_one j with rfl | rfl <;> assumption⟩
      · rintro ⟨hf0, hall⟩
        exact ⟨hf0, hall 0, hall 1⟩
    rw [hcard_eq]; exact hbez
  -- Map each smooth point `z ∈ V_sm` to its unique rational place `placeOf z ∈ U`.
  have hsm_ex : ∀ z : Fin 2 → ZMod p, z ∈ V_sm →
      ∃! P : TauCeti.Place (ZMod p) K,
        x₀ ∈ P.integers ∧ x₁ ∈ P.integers ∧
        P.valuation (x₀ - algebraMap (ZMod p) K (z 0)) < 1 ∧
        P.valuation (x₁ - algebraMap (ZMod p) K (z 1)) < 1 ∧
        P.degree = 1 ∧
        TauCeti.placeTraceEval P x₀ = z 0 ∧
        TauCeti.placeTraceEval P x₁ = z 1 := fun z hz ↦ by
    obtain ⟨hzf, hzsm⟩ := Finset.mem_filter.mp hz
    rw [mem_affineHypersurfaceZeroFinset_iff] at hzf
    have hor : eval z (pderiv 0 f) ≠ 0 ∨ eval z (pderiv 1 f) ≠ 0 := by
      by_contra h; push Not at h; exact hzsm h
    exact existsUnique_place_of_smooth_point hK hf_irr ι hker hfrac hzf hor
  let placeOf : (Fin 2 → ZMod p) → TauCeti.Place (ZMod p) K := fun z ↦
    if hz : z ∈ V_sm then (hsm_ex z hz).choose else hS_ne.choose
  have hplaceOf_spec : ∀ z (hz : z ∈ V_sm),
      x₀ ∈ (placeOf z).integers ∧ x₁ ∈ (placeOf z).integers ∧
      (placeOf z).valuation (x₀ - algebraMap (ZMod p) K (z 0)) < 1 ∧
      (placeOf z).valuation (x₁ - algebraMap (ZMod p) K (z 1)) < 1 ∧
      (placeOf z).degree = 1 ∧
      TauCeti.placeTraceEval (placeOf z) x₀ = z 0 ∧
      TauCeti.placeTraceEval (placeOf z) x₁ = z 1 := fun z hz ↦ by
    dsimp only [placeOf]; simp only [hz, ↓reduceDIte]; exact (hsm_ex z hz).choose_spec.1
  let U_sm : Finset (TauCeti.Place (ZMod p) K) := V_sm.image placeOf
  have hUsm_sub : U_sm ⊆ U := by
    intro P hP
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨hx0, -, -, -, hdeg1, -, -⟩ := hplaceOf_spec z hz
    simp only [U, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨hdeg1, fun hPS ↦ ?_⟩
    have hlt := (TauCeti.Divisor.mem_support_poles_iff hK).mp hPS
    have hge := (placeOf z).mem_integers_iff_ord_nonneg.mp hx0
    simp only [u₀, Units.val_mk0] at hlt
    omega
  have hplaceOf_inj : Set.InjOn placeOf (V_sm : Set (Fin 2 → ZMod p)) := by
    intro z₁ hz₁ z₂ hz₂ heq
    obtain ⟨-, -, -, -, -, h01, h11⟩ := hplaceOf_spec z₁ hz₁
    obtain ⟨-, -, -, -, -, h02, h12⟩ := hplaceOf_spec z₂ hz₂
    ext i; rcases fin2_eq_zero_or_one i with rfl | rfl
    · rw [← h01, heq, h02]
    · rw [← h11, heq, h12]
  have hsum_sm : ∑ P ∈ U_sm, (ZMod.stdAddChar (TauCeti.placeTraceEval P x₀) : ℂ) =
      ∑ z ∈ V_sm, (ZMod.stdAddChar (z 0) : ℂ) := by
    rw [Finset.sum_image hplaceOf_inj]
    exact Finset.sum_congr rfl fun z hz ↦ by rw [(hplaceOf_spec z hz).2.2.2.2.2.1]
  -- Bound the extra places `U \ U_sm` (poles of `x₁` plus places above `V_sing`).
  let U_pole : Finset (TauCeti.Place (ZMod p) K) := (U \ U_sm).filter fun P ↦ x₁ ∉ P.integers
  let U_sing : Finset (TauCeti.Place (ZMod p) K) := (U \ U_sm).filter fun P ↦ x₁ ∈ P.integers
  have hUpole_card : U_pole.card ≤ d := by
    let u₁ : Kˣ := Units.mk0 x₁ hx₁_ne
    have hsub : U_pole ⊆ (TauCeti.Divisor.poles hK u₁).support := fun P hP ↦ by
      have hx1 : x₁ ∉ P.integers := (Finset.mem_filter.mp hP).2
      rw [TauCeti.Divisor.mem_support_poles_iff hK, Units.val_mk0]
      exact not_le.mp (fun h ↦ hx1 (P.mem_integers_iff_ord_nonneg.mpr h))
    have hcard_le : (U_pole.card : ℤ) ≤ (d : ℤ) := by
      calc (U_pole.card : ℤ) ≤ ((TauCeti.Divisor.poles hK u₁).support.card : ℤ) :=
            Int.ofNat_le.mpr (Finset.card_le_card hsub)
        _ ≤ TauCeti.Divisor.degree (TauCeti.Divisor.poles hK u₁) :=
            card_support_le_degree_of_nonneg hK (TauCeti.Divisor.poles_nonneg hK u₁)
        _ = (Module.finrank (ZMod p)⟮x₁⟯ K : ℤ) :=
            TauCeti.Divisor.degree_poles hK u₁ hx₁_trans
        _ ≤ (d : ℤ) := Int.ofNat_le.mpr hdeg_x₁
    exact_mod_cast hcard_le
  have hUsing_card : U_sing.card ≤ V_sing.card * d := by
    let ptOf : TauCeti.Place (ZMod p) K → (Fin 2 → ZMod p) :=
      fun P ↦ ![TauCeti.placeTraceEval P x₀, TauCeti.placeTraceEval P x₁]
    have hmaps : ∀ P ∈ U_sing, ptOf P ∈ V_sing := fun P hP ↦ by
      obtain ⟨hdiff, hx1_int⟩ := Finset.mem_filter.mp hP
      obtain ⟨hPU, hP_not_sm⟩ := Finset.mem_sdiff.mp hdiff
      obtain ⟨hPdeg, hP_notS⟩ := Finset.mem_filter.mp hPU
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hPdeg
      have hx0_int : x₀ ∈ P.integers := hreg P hP_notS
      have hv0 : P.valuation (x₀ - algebraMap (ZMod p) K (ptOf P 0)) < 1 :=
        valuation_sub_placeTraceEval_lt_one hPdeg hx0_int
      have hv1 : P.valuation (x₁ - algebraMap (ZMod p) K (ptOf P 1)) < 1 :=
        valuation_sub_placeTraceEval_lt_one hPdeg hx1_int
      have hres0 : IsLocalRing.residue P.integers ⟨x₀, hx0_int⟩ =
          algebraMap (ZMod p) P.ResidueField (ptOf P 0) :=
        residue_eq_algebraMap_of_valuation_sub_lt_one hx0_int hv0
      have hres1 : IsLocalRing.residue P.integers ⟨x₁, hx1_int⟩ =
          algebraMap (ZMod p) P.ResidueField (ptOf P 1) :=
        residue_eq_algebraMap_of_valuation_sub_lt_one hx1_int hv1
      obtain ⟨hf_int, hres_f⟩ :=
        residue_eval_of_place_integers ι (ptOf P) hx0_int hx1_int hres0 hres1 f
      have hf_zero : eval (ptOf P) f = 0 := by
        apply (algebraMap (ZMod p) P.ResidueField).injective
        rw [← hres_f, map_zero]
        have hf0 : (⟨ι f, hf_int⟩ : P.integers) = 0 := Subtype.ext ((hker f).mpr dvd_rfl)
        rw [hf0, map_zero]
      have hmem_Vf : ptOf P ∈ V_f := (mem_affineHypersurfaceZeroFinset_iff f _).mpr hf_zero
      refine Finset.mem_filter.mpr ⟨hmem_Vf, ?_⟩
      by_contra hnot_sing
      have hmem_Vsm : ptOf P ∈ V_sm := Finset.mem_filter.mpr ⟨hmem_Vf, hnot_sing⟩
      have hP_eq : P = placeOf (ptOf P) := by
        have huniq := (hsm_ex (ptOf P) hmem_Vsm).choose_spec.2
        have h1 : P = (hsm_ex (ptOf P) hmem_Vsm).choose :=
          huniq P ⟨hx0_int, hx1_int, hv0, hv1, hPdeg, rfl, rfl⟩
        dsimp only [placeOf]; simp only [hmem_Vsm, ↓reduceDIte]; exact h1
      exact hP_not_sm (Finset.mem_image.mpr ⟨ptOf P, hmem_Vsm, hP_eq.symm⟩)
    have hfib : ∀ z ∈ V_sing, (U_sing.filter fun P ↦ ptOf P = z).card ≤ d := fun z _ ↦ by
      let y : K := x₀ - algebraMap (ZMod p) K (z 0)
      have hy_trans : Transcendental (ZMod p) y := fun halg ↦ by
        have hx0_alg : IsAlgebraic (ZMod p) x₀ := by
          have : x₀ = y + algebraMap (ZMod p) K (z 0) := by simp [y]
          rw [this]
          exact halg.add (isAlgebraic_algebraMap (z 0))
        exact hx₀_trans hx0_alg
      have hy_ne : y ≠ 0 := hy_trans.ne_zero
      have hadj_eq : (ZMod p)⟮y⟯ = (ZMod p)⟮x₀⟯ := by
        refine le_antisymm ?_ ?_
        · rw [IntermediateField.adjoin_simple_le_iff]
          exact sub_mem (IntermediateField.mem_adjoin_simple_self _ _) (algebraMap_mem _ _)
        · rw [IntermediateField.adjoin_simple_le_iff]
          have : x₀ = y + algebraMap (ZMod p) K (z 0) := by simp [y]
          rw [this]
          exact add_mem (IntermediateField.mem_adjoin_simple_self _ _) (algebraMap_mem _ _)
      let uy : Kˣ := Units.mk0 y hy_ne
      have hsub : U_sing.filter (fun P ↦ ptOf P = z) ⊆ (TauCeti.Divisor.zeros hK uy).support := by
        intro P hP
        obtain ⟨hPU, hpt⟩ := Finset.mem_filter.mp hP
        obtain ⟨hdiff, -⟩ := Finset.mem_filter.mp hPU
        obtain ⟨hPU', -⟩ := Finset.mem_sdiff.mp hdiff
        obtain ⟨hPdeg, hP_notS⟩ := Finset.mem_filter.mp hPU'
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hPdeg
        have htr0 : TauCeti.placeTraceEval P x₀ = z 0 := congrArg (fun v ↦ v 0) hpt
        have hv : P.valuation y < 1 := by
          simpa only [y, ← htr0] using valuation_sub_placeTraceEval_lt_one hPdeg (hreg P hP_notS)
        rw [TauCeti.Divisor.mem_support_zeros_iff hK, Units.val_mk0]
        exact (P.valuation_lt_one_iff_ord_pos hy_ne).mp hv
      have hle : ((U_sing.filter fun P ↦ ptOf P = z).card : ℤ) ≤ (d : ℤ) := by
        calc ((U_sing.filter fun P ↦ ptOf P = z).card : ℤ)
            ≤ ((TauCeti.Divisor.zeros hK uy).support.card : ℤ) :=
              Int.ofNat_le.mpr (Finset.card_le_card hsub)
          _ ≤ TauCeti.Divisor.degree (TauCeti.Divisor.zeros hK uy) :=
              card_support_le_degree_of_nonneg hK (TauCeti.Divisor.zeros_nonneg hK uy)
          _ = (Module.finrank (ZMod p)⟮y⟯ K : ℤ) :=
              TauCeti.Divisor.degree_zeros hK uy hy_trans
          _ = (Module.finrank (ZMod p)⟮x₀⟯ K : ℤ) := by rw [hadj_eq]
          _ ≤ (d : ℤ) := Int.ofNat_le.mpr hdeg_x₀
      exact_mod_cast hle
    calc U_sing.card = ∑ z ∈ V_sing, (U_sing.filter fun P ↦ ptOf P = z).card :=
          Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ _z ∈ V_sing, d := Finset.sum_le_sum hfib
      _ = V_sing.card * d := by simp
  have hUextra_card : (U \ U_sm).card ≤ U_pole.card + U_sing.card := by
    dsimp only [U_pole, U_sing]
    rw [add_comm, Finset.card_filter_add_card_filter_not]
  have hdiscr_nat : V_sing.card + (U \ U_sm).card ≤ d ^ 3 := by
    have h1 : V_sing.card + (U \ U_sm).card ≤ V_sing.card + d + V_sing.card * d := by omega
    have h2 : V_sing.card + d + V_sing.card * d ≤ d * (d - 1) + d + d * (d - 1) * d := by
      have hmul : V_sing.card * d ≤ d * (d - 1) * d := Nat.mul_le_mul_right d hVsing_card
      omega
    have h3 : d * (d - 1) + d + d * (d - 1) * d = d ^ 3 := by
      zify [show 1 ≤ d by omega]
      ring
    omega
  have hdiscr_real : (V_sing.card : ℝ) + ((U \ U_sm).card : ℝ) ≤ (d : ℝ) ^ 3 := by
    exact_mod_cast hdiscr_nat
  refine ⟨?_, fun hp ↦ ?_⟩
  · -- Part 1: Hasse--Weil--Serre point-count bound via `U_sm.card = V_sm.card`.
    have hVf_card : affineHypersurfaceCard (ZMod p) f = V_f.card :=
      (card_affineHypersurfaceZeroFinset (ZMod p) f).symm
    have hUsm_card : U_sm.card = V_sm.card := Finset.card_image_of_injOn hplaceOf_inj
    have hVf_split_card : V_f.card = V_sm.card + V_sing.card := by
      rw [add_comm]
      exact (Finset.card_filter_add_card_filter_not (s := V_f) _).symm
    have hU_split_card : U.card = U_sm.card + (U \ U_sm).card := by
      rw [add_comm]
      exact (Finset.card_sdiff_add_card_eq_card hUsm_sub).symm
    have habs_Vf_U : |(V_f.card : ℝ) - (U.card : ℝ)| ≤ (d : ℝ) ^ 3 := by
      have hdiff : (V_f.card : ℝ) - (U.card : ℝ) =
          (V_sing.card : ℝ) - ((U \ U_sm).card : ℝ) := by
        have h1 : (V_f.card : ℝ) = (V_sm.card : ℝ) + (V_sing.card : ℝ) := by
          exact_mod_cast hVf_split_card
        have h2 : (U.card : ℝ) = (V_sm.card : ℝ) + ((U \ U_sm).card : ℝ) := by
          rw [← hUsm_card]; exact_mod_cast hU_split_card
        linarith
      rw [hdiff, abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) V_sing.card,
        Nat.cast_nonneg (α := ℝ) (U \ U_sm).card]
    let U_all : Finset (TauCeti.Place (ZMod p) K) :=
      (TauCeti.finite_setOf_degree_eq_one hK).toFinset
    have hS_card : S.card ≤ d := by
      have hle : (S.card : ℤ) ≤ (d : ℤ) :=
        calc (S.card : ℤ) ≤ TauCeti.Divisor.degree (TauCeti.Divisor.poles hK u₀) :=
              card_support_le_degree_of_nonneg hK (TauCeti.Divisor.poles_nonneg hK u₀)
          _ = (Module.finrank (ZMod p)⟮x₀⟯ K : ℤ) := hdeg_poles_x₀
          _ ≤ (d : ℤ) := Int.ofNat_le.mpr hdeg_x₀
      exact_mod_cast hle
    have hUall_split : (U_all.filter (· ∈ S)).card + U.card = U_all.card :=
      Finset.card_filter_add_card_filter_not (s := U_all) (· ∈ S)
    have hUall_S_le : (U_all.filter (· ∈ S)).card ≤ d :=
      (Finset.card_le_card fun P hP ↦ (Finset.mem_filter.mp hP).2).trans hS_card
    have habs_U_Uall : |(U.card : ℝ) - (U_all.card : ℝ)| ≤ (d : ℝ) := by
      have h1 : (U.card : ℝ) ≤ (U_all.card : ℝ) := by
        exact_mod_cast (show U.card ≤ U_all.card by omega)
      have h2 : (U_all.card : ℝ) ≤ (U.card : ℝ) + (d : ℝ) := by
        exact_mod_cast (show U_all.card ≤ U.card + d by omega)
      rw [abs_le]
      constructor <;> linarith
    have hdiv1 : TauCeti.placeDegreeDivSum (ZMod p) K 1 = U_all.card := by
      rw [TauCeti.placeDegreeDivSum_def,
        finsum_eq_sum_of_support_subset _ (s := U_all) fun P hP ↦ by
          simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hP
          exact Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr (Nat.dvd_one.mp hP.1))]
      calc ∑ P ∈ U_all, (if P.degree ∣ 1 then P.degree else 0)
          = ∑ _P ∈ U_all, 1 := Finset.sum_congr rfl fun P hP ↦ by
              have h1 : P.degree = 1 := (Set.Finite.mem_toFinset _).mp hP
              simp [h1]
        _ = U_all.card := by simp
    obtain ⟨R, hRcard, hRne, hRprod, htrace⟩ :=
      TauCeti.exists_reciprocalRoots_and_trace_formula hK hex
    have htr1 := htrace 1 Nat.one_pos
    rw [hdiv1, Nat.card_zmod p, pow_one, show R.map (· ^ 1) = R by simp] at htr1
    have hdiff_C : (((U_all.card : ℝ) - ((p : ℝ) + 1) : ℝ) : ℂ) = -R.sum := by
      push_cast; linear_combination htr1
    have habs_eq_norm : |(U_all.card : ℝ) - ((p : ℝ) + 1)| = ‖R.sum‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff_C, norm_neg]
    have h2g_real : 2 * (TauCeti.genus (ZMod p) K : ℝ) ≤ ((d : ℝ) - 1) * ((d : ℝ) - 2) := by
      exact_mod_cast h2g
    have hhw : |(U_all.card : ℝ) - ((p : ℝ) + 1)| ≤
        ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt p := by
      rw [habs_eq_norm]
      calc ‖R.sum‖ ≤ (R.map norm).sum := Multiset.induction_on R (by simp) fun z s ih ↦ by
            simpa only [Multiset.sum_cons, Multiset.map_cons] using
              (norm_add_le z s.sum).trans (add_le_add le_rfl ih)
        _ = (R.card : ℝ) * Real.sqrt p := by
            rw [show R.map norm = Multiset.replicate R.card (Real.sqrt p) by
              rw [← Multiset.map_const']
              exact Multiset.map_congr rfl fun ω hω ↦ by
                simpa [Nat.card_zmod p] using
                  TauCeti.norm_eq_sqrt_of_mem_reciprocalRoots hK hex hRprod hω (hRne ω hω),
              Multiset.sum_replicate, nsmul_eq_mul]
        _ = (2 * (TauCeti.genus (ZMod p) K : ℝ)) * Real.sqrt p := by
            rw [hRcard]; push_cast; ring
        _ ≤ (((d : ℝ) - 1) * ((d : ℝ) - 2)) * Real.sqrt p :=
            mul_le_mul_of_nonneg_right h2g_real (Real.sqrt_nonneg _)
    rw [hVf_card, abs_le]
    rw [abs_le] at habs_Vf_U habs_U_Uall hhw
    constructor <;> linarith
  · -- Part 2: Combine the Bombieri--Weil bound with the total discrepancy `≤ d^3 < (1/2) d^2 √p`.
    have hVf_split : ∑ z ∈ V_f, (ZMod.stdAddChar (z 0) : ℂ) =
        ∑ z ∈ V_sm, (ZMod.stdAddChar (z 0) : ℂ) + ∑ z ∈ V_sing, (ZMod.stdAddChar (z 0) : ℂ) := by
      rw [add_comm]
      exact (Finset.sum_filter_add_sum_filter_not V_f _ _).symm
    have hU_split : ∑ P ∈ U, (ZMod.stdAddChar (TauCeti.placeTraceEval P x₀) : ℂ) =
        ∑ P ∈ U_sm, (ZMod.stdAddChar (TauCeti.placeTraceEval P x₀) : ℂ) +
        ∑ P ∈ U \ U_sm, (ZMod.stdAddChar (TauCeti.placeTraceEval P x₀) : ℂ) :=
      (Finset.sum_sdiff hUsm_sub).symm.trans (add_comm _ _)
    have hdiff_eq : ∑ z ∈ V_f, (ZMod.stdAddChar (z 0) : ℂ) -
          ∑ P ∈ U, (ZMod.stdAddChar (TauCeti.placeTraceEval P x₀) : ℂ) =
        ∑ z ∈ V_sing, (ZMod.stdAddChar (z 0) : ℂ) -
          ∑ P ∈ U \ U_sm, (ZMod.stdAddChar (TauCeti.placeTraceEval P x₀) : ℂ) := by
      rw [hVf_split, hU_split, hsum_sm]; ring
    have hnorm_diff : ‖∑ z ∈ V_f, (ZMod.stdAddChar (z 0) : ℂ) -
        ∑ P ∈ U, (ZMod.stdAddChar (TauCeti.placeTraceEval P x₀) : ℂ)‖ ≤ (d : ℝ) ^ 3 := by
      rw [hdiff_eq]
      have h1 : ‖∑ z ∈ V_sing, (ZMod.stdAddChar (z 0) : ℂ)‖ ≤ (V_sing.card : ℝ) := by
        calc ‖∑ z ∈ V_sing, (ZMod.stdAddChar (z 0) : ℂ)‖
            ≤ ∑ z ∈ V_sing, ‖(ZMod.stdAddChar (z 0) : ℂ)‖ := norm_sum_le _ _
          _ = ∑ _z ∈ V_sing, (1 : ℝ) := Finset.sum_congr rfl fun _ _ ↦ Circle.norm_coe _
          _ = (V_sing.card : ℝ) := by simp
      have h2 : ‖∑ P ∈ U \ U_sm, (ZMod.stdAddChar (TauCeti.placeTraceEval P x₀) : ℂ)‖ ≤
          ((U \ U_sm).card : ℝ) := by
        calc ‖∑ P ∈ U \ U_sm, (ZMod.stdAddChar (TauCeti.placeTraceEval P x₀) : ℂ)‖
            ≤ ∑ P ∈ U \ U_sm, ‖(ZMod.stdAddChar (TauCeti.placeTraceEval P x₀) : ℂ)‖ :=
              norm_sum_le _ _
          _ = ∑ _P ∈ U \ U_sm, (1 : ℝ) := Finset.sum_congr rfl fun _ _ ↦ Circle.norm_coe _
          _ = ((U \ U_sm).card : ℝ) := by simp
      exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans hdiscr_real)
    have h2d_lt_sqrt : 2 * (d : ℝ) ≤ Real.sqrt p := by
      have hsq : (2 * (d : ℝ)) ^ 2 ≤ (p : ℝ) := by
        have : (4 * d ^ 2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.le
        linarith
      exact (Real.sqrt_sq (by positivity)).symm.le.trans (Real.sqrt_le_sqrt hsq)
    have hd3_le : (d : ℝ) ^ 3 ≤ (1 / 2 : ℝ) * (d : ℝ) ^ 2 * Real.sqrt p := by
      nlinarith [sq_nonneg (d : ℝ)]
    have htri : ‖∑ z ∈ V_f, (ZMod.stdAddChar (z 0) : ℂ)‖ ≤
        ‖∑ P ∈ U, (ZMod.stdAddChar (TauCeti.placeTraceEval P x₀) : ℂ)‖ +
        ‖∑ z ∈ V_f, (ZMod.stdAddChar (z 0) : ℂ) -
          ∑ P ∈ U, (ZMod.stdAddChar (TauCeti.placeTraceEval P x₀) : ℂ)‖ := by
      simpa [add_sub_cancel] using
        norm_add_le (∑ P ∈ U, (ZMod.stdAddChar (TauCeti.placeTraceEval P x₀) : ℂ))
          (∑ z ∈ V_f, (ZMod.stdAddChar (z 0) : ℂ) -
            ∑ P ∈ U, (ZMod.stdAddChar (TauCeti.placeTraceEval P x₀) : ℂ))
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) * Real.sqrt p := by positivity
    linarith [htri, hweil, hnorm_diff, hd3_le]

/-- Shared function-field setup producing both the Hasse--Weil--Serre point-count bound (for
`d < p`) and the conditional Bombieri--Chalk--Smith exponential-sum bound (for `4 * d^2 < p`). -/
private lemma pointCount_and_expSum_of_isAbsolutelyIrreducible {p : ℕ} [Fact p.Prime]
    {f : MvPolynomial (Fin 2) (ZMod p)} (hf_abs : f.IsAbsolutelyIrreducible)
    (hd2 : 2 ≤ f.totalDegree) (hdp : f.totalDegree < p) :
    |(affineHypersurfaceCard (ZMod p) f : ℝ) - p| ≤
        ((f.totalDegree : ℝ) - 1) * ((f.totalDegree : ℝ) - 2) * Real.sqrt p +
          (f.totalDegree : ℝ) ^ 3 + f.totalDegree + 1 ∧
      (4 * f.totalDegree ^ 2 < p →
        ‖∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) f, (ZMod.stdAddChar (x 0) : ℂ)‖ ≤
          (3 / 2 : ℝ) * (f.totalDegree : ℝ) ^ 2 * Real.sqrt p) := by
  classical
  set d : ℕ := f.totalDegree
  have hf_irr : Irreducible f := hf_abs.irreducible
  have hf_ne : f ≠ 0 := hf_irr.ne_zero
  let L := AlgebraicClosure (ZMod p)
  have hf_bar : Irreducible (f.map (algebraMap (ZMod p) L)) :=
    (isAbsolutelyIrreducible_iff_of_isAlgClosed L).mp hf_abs
  have hf_bar_deg : (f.map (algebraMap (ZMod p) L)).totalDegree = d := by
    rw [totalDegree_map_algebraMap]
  -- Construct the function field `K = Frac((ZMod p)[X₀, X₁] / (f))`.
  have _ : (Ideal.span ({f} : Set (MvPolynomial (Fin 2) (ZMod p)))).IsPrime :=
    (Ideal.span_singleton_prime hf_ne).mpr hf_irr.prime
  let A := MvPolynomial (Fin 2) (ZMod p) ⧸ Ideal.span ({f} : Set (MvPolynomial (Fin 2) (ZMod p)))
  have _ : IsDomain A := Ideal.Quotient.isDomain _
  let K := FractionRing A
  let ι : MvPolynomial (Fin 2) (ZMod p) →ₐ[ZMod p] K :=
    (IsScalarTower.toAlgHom (ZMod p) A K).comp (Ideal.Quotient.mkₐ (ZMod p) _)
  let x₀ : K := ι (X 0)
  let x₁ : K := ι (X 1)
  have hker : ∀ h, ι h = 0 ↔ f ∣ h := fun h ↦ by
    change algebraMap A K (Ideal.Quotient.mk _ h) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective A K), Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
  have haeval_eq : ∀ h, aeval ![x₀, x₁] h = ι h := fun h ↦ by
    have hcomp : aeval ![x₀, x₁] = ι := by
      apply algHom_ext
      intro i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [x₀, x₁]
    exact congrArg (fun φ ↦ φ h) hcomp
  have hf_aeval : aeval ![x₀, x₁] f = 0 := by
    rw [haeval_eq, (hker f).mpr dvd_rfl]
  have hfrac : ∀ z : K, ∃ h₁ h₂ : MvPolynomial (Fin 2) (ZMod p), ι h₂ ≠ 0 ∧ z = ι h₁ / ι h₂ := by
    intro z
    obtain ⟨a, b, hb, hz⟩ := IsFractionRing.div_surjective (A := A) z
    obtain ⟨h₁, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨h₂, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hb_ne : Ideal.Quotient.mk _ h₂ ≠ (0 : A) := nonZeroDivisors.ne_zero hb
    refine ⟨h₁, h₂, ?_, hz.symm⟩
    change algebraMap A K (Ideal.Quotient.mk _ h₂) ≠ 0
    exact (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hb_ne
  have hgen : (ZMod p)⟮x₀, x₁⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨h₁, h₂, -, rfl⟩ := hfrac z
    have hmem : ∀ h : MvPolynomial (Fin 2) (ZMod p), ι h ∈ (ZMod p)⟮x₀, x₁⟯ := fun h ↦ by
      rw [← haeval_eq]
      induction h using MvPolynomial.induction_on with
      | C c => simp
      | add g₁ g₂ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
      | mul_X g i ih =>
        rw [map_mul, aeval_X]
        refine mul_mem ih ?_
        rcases fin2_eq_zero_or_one i with rfl | rfl
        · exact IntermediateField.subset_adjoin _ _ (by simp)
        · exact IntermediateField.subset_adjoin _ _ (by simp)
    exact div_mem (hmem h₁) (hmem h₂)
  -- Both coordinate functions `x₀` and `x₁` are transcendental over `ZMod p`.
  have htrans : ∀ i : Fin 2, Transcendental (ZMod p) (ι (X i)) := fun i halg ↦ by
    obtain ⟨q, hq0, hq_ev⟩ := halg
    have hmv : ι (Polynomial.aeval (X i : MvPolynomial (Fin 2) (ZMod p)) q) = 0 := by
      have hcomp := Polynomial.aeval_algHom_apply ι (X i : MvPolynomial (Fin 2) (ZMod p)) q
      rw [← hcomp, hq_ev]
    have hdvd : f ∣ Polynomial.aeval (X i : MvPolynomial (Fin 2) (ZMod p)) q := (hker _).mp hmv
    have hdvd_L : f.map (algebraMap (ZMod p) L) ∣
        Polynomial.aeval (X i : MvPolynomial (Fin 2) L) (q.map (algebraMap (ZMod p) L)) := by
      obtain ⟨w, hw⟩ := hdvd
      refine ⟨w.map (algebraMap (ZMod p) L), ?_⟩
      have hmap := congrArg (MvPolynomial.map (algebraMap (ZMod p) L)) hw
      rw [map_mul] at hmap
      rw [← hmap, Polynomial.aeval_map_algebraMap]
      have heq : (MvPolynomial.mapAlgHom (Algebra.ofId (ZMod p) L))
          (Polynomial.aeval (X i : MvPolynomial (Fin 2) (ZMod p)) q) =
          Polynomial.aeval (X i : MvPolynomial (Fin 2) L) q := by
        rw [← Polynomial.aeval_algHom_apply]
        simp
      exact heq.symm
    have hqL_ne : q.map (algebraMap (ZMod p) L) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap (ZMod p) L).injective).mpr hq0
    exact not_dvd_aeval_X_of_irreducible_deg_ge_two hf_bar (hf_bar_deg.symm ▸ hd2) i _ hqL_ne hdvd_L
  have hx₀_trans : Transcendental (ZMod p) x₀ := htrans 0
  have hx₁_trans : Transcendental (ZMod p) x₁ := htrans 1
  -- Function field structure, exact constants, genus bound, and extension degrees.
  have hK : TauCeti.IsFunctionField (ZMod p) K :=
    TauCeti.isFunctionField_of_aeval_eq_zero hf_ne hx₀_trans hgen hf_aeval
  have _ : IsDomain (TensorProduct (ZMod p) K L) :=
    TauCeti.isDomain_tensorProduct_of_irreducible_map L hf_bar hx₀_trans hgen hf_aeval
  have hex : IsIntegrallyClosedIn (ZMod p) K :=
    TauCeti.algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mp
      (TauCeti.algebraicClosure_eq_bot_of_isDomain_tensorProduct L)
  have hgenus : TauCeti.genus (ZMod p) K ≤ (d - 1) * (d - 2) / 2 :=
    TauCeti.genus_le_totalDegree_sub_one_mul_totalDegree_sub_two_div_two hK hex hgen hf_ne hf_aeval
  obtain ⟨hfd_x₀, hdeg_x₀⟩ :=
    finiteDimensional_and_finrank_adjoin_le_totalDegree hf_ne hx₀_trans hgen hf_aeval
  have hdeg_x₁ : Module.finrank (ZMod p)⟮x₁⟯ K ≤ d := by
    let sw : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    let f_sw : MvPolynomial (Fin 2) (ZMod p) := rename sw f
    have hfsw_ne : f_sw ≠ 0 :=
      fun h0 ↦ hf_ne (rename_injective sw sw.injective (by simpa [f_sw] using h0))
    have hfsw_deg : f_sw.totalDegree = d := totalDegree_renameEquiv sw f
    have hgen_sw : (ZMod p)⟮x₁, x₀⟯ = ⊤ := by rwa [Set.pair_comm]
    have hfsw_ev : aeval ![x₁, x₀] f_sw = 0 := by
      dsimp only [f_sw]
      rw [aeval_rename]
      convert hf_aeval using 2
      ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [sw]
    simpa only [hfsw_deg] using
      (finiteDimensional_and_finrank_adjoin_le_totalDegree hfsw_ne hx₁_trans hgen_sw hfsw_ev).2
  exact pointCount_and_expSum_of_functionField hK hex hf_irr hd2 hdp ι hker hfrac hgenus
    hx₀_trans hx₁_trans hfd_x₀ hdeg_x₀ hdeg_x₁

/-- **Geometrically irreducible Bombieri--Chalk--Smith bound** for `2 ≤ d`, `4 * d^2 < p`, and
frequency `(1, 0)`: `‖∑_{f(x) = 0} ψ_p(x 0)‖ ≤ (3 / 2) * d^2 * √p`. -/
public theorem norm_sum_stdAddChar_le_of_isAbsolutelyIrreducible {p : ℕ} [Fact p.Prime]
    {f : MvPolynomial (Fin 2) (ZMod p)} (hf_abs : f.IsAbsolutelyIrreducible)
    (hd2 : 2 ≤ f.totalDegree) (hp : 4 * f.totalDegree ^ 2 < p) :
    ‖∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) f, (ZMod.stdAddChar (x 0) : ℂ)‖ ≤
      (3 / 2 : ℝ) * (f.totalDegree : ℝ) ^ 2 * Real.sqrt p :=
  (pointCount_and_expSum_of_isAbsolutelyIrreducible hf_abs hd2 (by nlinarith)).2 hp

/-- **Affine Schwartz--Zippel plane curve upper bound**: every nonzero bivariate polynomial
`f ∈ F[X₀, X₁]` over a finite integral domain `F` has at most `f.totalDegree * Fintype.card F`
rational zeros. -/
public theorem affineHypersurfaceCard_le_totalDegree_mul_card {F : Type*} [CommRing F]
    [IsDomain F] [Fintype F] {f : MvPolynomial (Fin 2) F} (hf : f ≠ 0) :
    affineHypersurfaceCard F f ≤ f.totalDegree * Fintype.card F := by
  rw [affineHypersurfaceCard_eq_natCard]
  simpa [Nat.card_eq_fintype_card] using natCard_affineZero_le_totalDegree_mul_pow (L := F) hf

/-- **Hasse--Weil--Serre plane curve point-count bound (`deg f < p`)**: for every prime `p` and
every geometrically irreducible bivariate polynomial `f ∈ (ZMod p)[X₀, X₁]` with
`f.totalDegree < p`,
`|(affineHypersurfaceCard (ZMod p) f : ℝ) - p| ≤ (d - 1) * (d - 2) * √p + d^3 + d + 1`. -/
public theorem abs_affineHypersurfaceCard_sub_card_le_of_lt_prime {p : ℕ} [Fact p.Prime]
    {f : MvPolynomial (Fin 2) (ZMod p)} (hf_abs : f.IsAbsolutelyIrreducible)
    (hdp : f.totalDegree < p) :
    |(affineHypersurfaceCard (ZMod p) f : ℝ) - p| ≤
      ((f.totalDegree : ℝ) - 1) * ((f.totalDegree : ℝ) - 2) * Real.sqrt p +
        (f.totalDegree : ℝ) ^ 3 + f.totalDegree + 1 := by
  have hd1 : 1 ≤ f.totalDegree := hf_abs.totalDegree_pos
  rcases eq_or_lt_of_le hd1 with hdeg1 | hdeg2
  · have hcard : affineHypersurfaceCard (ZMod p) f = p := by
      simpa [ZMod.card] using affineHypersurfaceCard_of_totalDegree_eq_one hdeg1.symm
    rw [hcard, sub_self, abs_zero, ← hdeg1]
    norm_num
  · exact (pointCount_and_expSum_of_isAbsolutelyIrreducible hf_abs hdeg2 hdp).1

/-- **Uniform (under standard Lean axioms) plane curve point-count bound over `ZMod p`**: for every
prime `p` and
every geometrically irreducible bivariate polynomial `f ∈ (ZMod p)[X₀, X₁]`,
`|(affineHypersurfaceCard (ZMod p) f : ℝ) - p| ≤ 2 * (f.totalDegree : ℝ) ^ 2 * Real.sqrt p`. -/
public theorem abs_affineHypersurfaceCard_sub_card_le_two_mul_sq_sqrt {p : ℕ} [Fact p.Prime]
    {f : MvPolynomial (Fin 2) (ZMod p)} (hf_abs : f.IsAbsolutelyIrreducible) :
    |(affineHypersurfaceCard (ZMod p) f : ℝ) - p| ≤
      2 * (f.totalDegree : ℝ) ^ 2 * Real.sqrt p := by
  set d : ℕ := f.totalDegree
  have hd1 : 1 ≤ d := hf_abs.totalDegree_pos
  rcases eq_or_lt_of_le hd1 with hdeg1 | hdeg2
  · have hcard : affineHypersurfaceCard (ZMod p) f = p := by
      simpa [ZMod.card] using affineHypersurfaceCard_of_totalDegree_eq_one hdeg1.symm
    rw [hcard, sub_self, abs_zero]
    positivity
  · rcases lt_or_ge p (d ^ 2) with hp_lt | hp_ge
    · have hle : affineHypersurfaceCard (ZMod p) f ≤ d * p := by
        simpa [ZMod.card] using
          affineHypersurfaceCard_le_totalDegree_mul_card hf_abs.irreducible.ne_zero
      have hcard_le : (affineHypersurfaceCard (ZMod p) f : ℝ) ≤ (d : ℝ) * (p : ℝ) := by
        exact_mod_cast hle
      have habs_dp : |(affineHypersurfaceCard (ZMod p) f : ℝ) - p| ≤ (d : ℝ) * (p : ℝ) := by
        rw [abs_le]
        have hp_nonneg : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
        constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (affineHypersurfaceCard (ZMod p) f)]
      have hsqrt_le : Real.sqrt p ≤ (d : ℝ) := by
        have hp_le : (p : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hp_lt.le
        exact (Real.sqrt_le_sqrt hp_le).trans (Real.sqrt_sq (Nat.cast_nonneg d)).le
      have hsq : (p : ℝ) = Real.sqrt p * Real.sqrt p :=
        (Real.mul_self_sqrt (Nat.cast_nonneg p)).symm
      calc |(affineHypersurfaceCard (ZMod p) f : ℝ) - p|
          ≤ (d : ℝ) * (p : ℝ) := habs_dp
        _ = (d : ℝ) * Real.sqrt p * Real.sqrt p := by rw [mul_assoc, ← hsq]
        _ ≤ (d : ℝ) * Real.sqrt p * (d : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = (d : ℝ) ^ 2 * Real.sqrt p := by ring
        _ ≤ 2 * (d : ℝ) ^ 2 * Real.sqrt p := by nlinarith [sq_nonneg (d : ℝ), Real.sqrt_nonneg p]
    · have hdp : d < p := by nlinarith
      have hbridge := abs_affineHypersurfaceCard_sub_card_le_of_lt_prime hf_abs hdp
      have hd_le_sqrt : (d : ℝ) ≤ Real.sqrt p := by
        have hsq : (d : ℝ) ^ 2 ≤ (p : ℝ) := by exact_mod_cast hp_ge
        exact (Real.sqrt_sq (Nat.cast_nonneg d)).symm.le.trans (Real.sqrt_le_sqrt hsq)
      have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdeg2
      have hd3_le : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 2 * Real.sqrt p := by
        have h := mul_le_mul_of_nonneg_left hd_le_sqrt (sq_nonneg (d : ℝ))
        linarith
      have hrem : (d : ℝ) + 1 ≤ (3 * (d : ℝ) - 2) * Real.sqrt p := by nlinarith
      calc |(affineHypersurfaceCard (ZMod p) f : ℝ) - p|
          ≤ ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt p + (d : ℝ) ^ 3 + (d : ℝ) + 1 := hbridge
        _ ≤ 2 * (d : ℝ) ^ 2 * Real.sqrt p := by linarith

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

/-- Concrete positive non-vacuity witness at $p = 17$ on the parabola $X_0^2 - X_1$: simultaneously
satisfies `IsAbsolutelyIrreducible`, `totalDegree = 2`, `4 * d^2 = 16 < 17`, and instantiates all
four public bounds in this module. -/
public theorem nonvacuity_planeCurveBridge_parabola_mod_seventeen :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let f : MvPolynomial (Fin 2) (ZMod 17) := X 0 ^ 2 - X 1
    f.IsAbsolutelyIrreducible ∧ f.totalDegree = 2 ∧ 4 * f.totalDegree ^ 2 < 17 ∧
      affineHypersurfaceCard (ZMod 17) f = 17 ∧
      ‖∑ x ∈ affineHypersurfaceZeroFinset (ZMod 17) f, (ZMod.stdAddChar (x 0) : ℂ)‖ ≤
        (3 / 2 : ℝ) * (f.totalDegree : ℝ) ^ 2 * Real.sqrt 17 ∧
      affineHypersurfaceCard (ZMod 17) f ≤ f.totalDegree * Fintype.card (ZMod 17) ∧
      |(affineHypersurfaceCard (ZMod 17) f : ℝ) - 17| ≤
        ((f.totalDegree : ℝ) - 1) * ((f.totalDegree : ℝ) - 2) * Real.sqrt 17 +
          (f.totalDegree : ℝ) ^ 3 + f.totalDegree + 1 ∧
      |(affineHypersurfaceCard (ZMod 17) f : ℝ) - 17| ≤
        2 * (f.totalDegree : ℝ) ^ 2 * Real.sqrt 17 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  set f : MvPolynomial (Fin 2) (ZMod 17) := X 0 ^ 2 - X 1
  have habs : f.IsAbsolutelyIrreducible := isAbsolutelyIrreducible_X_zero_sq_sub_X_one (ZMod 17)
  have hdeg : f.totalDegree = 2 := totalDegree_X_zero_sq_sub_X_one (ZMod 17)
  have hcard : affineHypersurfaceCard (ZMod 17) f = 17 := by
    simpa [ZMod.card] using affineHypersurfaceCard_X_zero_sq_sub_X_one (ZMod 17)
  exact ⟨habs, hdeg, by rw [hdeg]; norm_num, hcard,
    norm_sum_stdAddChar_le_of_isAbsolutelyIrreducible habs (by rw [hdeg])
      (by rw [hdeg]; norm_num),
    affineHypersurfaceCard_le_totalDegree_mul_card habs.irreducible.ne_zero,
    abs_affineHypersurfaceCard_sub_card_le_of_lt_prime habs (by rw [hdeg]; norm_num),
    abs_affineHypersurfaceCard_sub_card_le_two_mul_sq_sqrt habs⟩

/-- Sharpness witness for `hf : f ≠ 0` in `affineHypersurfaceCard_le_totalDegree_mul_card`: at
$p = 5$ and $f = 0$, $N_{\mathbb{F}_5}(0) = 25 > 0 = \deg(0) \cdot 5$. -/
public theorem counterexample_affineHypersurfaceCard_zero_mod_five :
    (0 : MvPolynomial (Fin 2) (ZMod 5)).totalDegree * Fintype.card (ZMod 5) <
      affineHypersurfaceCard (ZMod 5) (0 : MvPolynomial (Fin 2) (ZMod 5)) := by
  rw [affineHypersurfaceCard_zero, totalDegree_zero, zero_mul, ZMod.card, Fintype.card_fin]
  decide

/-- Sharpness witness for `hf_abs : f.IsAbsolutelyIrreducible` in
`abs_affineHypersurfaceCard_sub_card_le_of_lt_prime`: at $p = 17$, the reducible polynomial
$f = X_0 (X_0 - 1)$ has $\deg(f) = 2 < 17$ and $N_{\mathbb{F}_{17}}(f) = 34$, violating
$|N_{\mathbb{F}_{17}}(f) - 17| \le (d - 1)(d - 2)\sqrt{17} + d^3 + d + 1$ since $17 > 11$. -/
public theorem counterexample_abs_affineHypersurfaceCard_reducible_mod_seventeen :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let f : MvPolynomial (Fin 2) (ZMod 17) := X 0 * (X 0 - 1)
    ¬ f.IsAbsolutelyIrreducible ∧ f.totalDegree < 17 ∧
      ((f.totalDegree : ℝ) - 1) * ((f.totalDegree : ℝ) - 2) * Real.sqrt 17 +
          (f.totalDegree : ℝ) ^ 3 + f.totalDegree + 1 <
        |(affineHypersurfaceCard (ZMod 17) f : ℝ) - 17| := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  set f : MvPolynomial (Fin 2) (ZMod 17) := X 0 * (X 0 - 1)
  have hdeg : f.totalDegree = 2 := totalDegree_X_zero_mul_X_zero_sub_one (ZMod 17)
  have hcard : affineHypersurfaceCard (ZMod 17) f = 34 := by
    simpa [ZMod.card] using affineHypersurfaceCard_X_zero_mul_X_zero_sub_one (ZMod 17)
  refine ⟨not_isAbsolutelyIrreducible_X_zero_mul_X_zero_sub_one (ZMod 17),
    by rw [hdeg]; norm_num, ?_⟩
  rw [hdeg, hcard]
  norm_num

end GeometricallyIrreducibleCurve

end MvPolynomial
