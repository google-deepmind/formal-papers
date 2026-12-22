/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.AlgebraicGeometry.Toric.PolygonCurveBertini.GenusCharts
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Degree

/-!
# Baker–Khovanskii Genus Formula via Canonical Differentials

Given a planar lattice polygon with `PlanarLatticePolygon S L` and an irreducible, torus- and
edge-nondegenerate Laurent polynomial `f = ∑_{m ∈ L} c_m χ^m`, this module computes the genus of
the algebraic function field `F ≃ₐ[ℂ] FractionRing (ℂ[ℤ²] ⧸ (f))` and proves the Baker–Khovanskii
formula:
`genus ℂ F = {m : Fin 2 → ℤ | intCastVec m ∈ interior (newtonPolygonHull S)}.ncard`.

## Strategy

We consider the canonical Kähler differential
`ω₀ = (D₁ f)⁻¹ • (x⁻¹ • d x) = -(D₀ f)⁻¹ • (y⁻¹ • d y)` in `Ω[F⁄ℂ]`, transferred to a nonzero
Weil differential `ω` via `TauCeti.kaehlerDifferentialEquivWeilDifferentialOfSeparating`.
Every place `P : Place ℂ F` falls into one of two classes according to `m ↦ P.ord (χ^m)`:
1. **Torus places** (`∀ m, P.ord (χ^m) = 0`): smooth nondegeneracy on `(ℂˣ)²` gives `v_P(ω) = 0`.
2. **Ray places on edge `i`** (`∀ m, P.ord (χ^m) = planarDot m (D.n i)`): edge nondegeneracy gives
   a bijection with the `D.ℓ i` distinct nonzero simple roots of `edgePoly D c i`, at each of which
   `χ (D.rayBasisVec i)` is a uniformizer and `v_P(ω) = -D.hmin i - 1`.

Summing `v_P(ω)` over all places and applying `TauCeti.degree_weilDifferentialDivisor` together
with Pick's canonical identity `D.h_pick` yields `2 g - 2 = 2 I - 2`, hence `g = I`.

## References

* H. F. Baker, *Examples of applications of Newton's polygon to the theory of singular points of
  algebraic functions*, Trans. Cambridge Philos. Soc. **15** (1893), 403–450.
* A. G. Khovanskii, *Newton polyhedra and the genus of complete intersections*, Functional Analysis
  and Its Applications **12** (1978), 38–46.
* D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties*, Graduate Studies in Mathematics
  **124**, AMS, 2011, Section 10.5, Proposition 10.5.8.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer, 2009.
-/

public section

open MvPolynomial TauCeti TauCeti.Toric
open scoped KaehlerDifferential WithZero

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Torus Places Have Zero Canonical Differential Order -/

/-- Every torus place (`P.ord (χ ![1, 0]) = 0` and `P.ord (χ ![0, 1]) = 0`) has zero differential
order `v_P(ω₀) = 0`. -/
private lemma torus_place_order_zero {S L : Finset (Fin 2 → ℤ)}
    (D : PlanarLatticePolygon S L) {c : L → ℂ} (hc_vert : ∀ i : Fin D.r, c ⟨D.z i, D.hz_mem i⟩ ≠ 0)
    (hf_irr : Irreducible (∑ m : L, AddMonoidAlgebra.single m.val (c m)))
    (h_torus_nd : ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
      (∑ m : L, c m * a ^ m.val 0 * b ^ m.val 1) = 0 →
      (∑ m : L, c m * (m.val 0 : ℂ) * a ^ m.val 0 * b ^ m.val 1) ≠ 0 ∨
        (∑ m : L, c m * (m.val 1 : ℂ) * a ^ m.val 0 * b ^ m.val 1) ≠ 0)
    {F : Type*} [Field F] [Algebra ℂ F] (hF : IsFunctionField ℂ F)
    (hex : IsIntegrallyClosedIn ℂ F)
    (eF : let _ : (Ideal.span {∑ m : L, AddMonoidAlgebra.single m.val (c m)}).IsPrime :=
        isPrime_span_laurent_of_irreducible hf_irr
      F ≃ₐ[ℂ] FractionRing
        (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸
          Ideal.span {∑ m : L, AddMonoidAlgebra.single m.val (c m)}))
    (P : Place ℂ F) :
    let _ : (Ideal.span {∑ m : L, AddMonoidAlgebra.single m.val (c m)}).IsPrime :=
      isPrime_span_laurent_of_irreducible hf_irr
    let χ : (Fin 2 → ℤ) → F := fun m ↦ eF.symm (algebraMap _ _
      (Ideal.Quotient.mk (Ideal.span {∑ m : L, AddMonoidAlgebra.single m.val (c m)})
        (AddMonoidAlgebra.single m 1)))
    let hx_tr : Transcendental ℂ (χ ![1, 0]) :=
      char_transcendental_of_ne_zero D hc_vert rfl hf_irr eF (by decide)
    let _ : Algebra.IsSeparable (IntermediateField.adjoin ℂ {χ ![1, 0]}) F :=
      isSeparable_adjoin_complex hF hx_tr
    let D₁f : F := ∑ m : L, (c m * (m.val 1 : ℂ)) • χ m.val
    let ω₀ : Ω[F⁄ℂ] := D₁f⁻¹ • ((χ ![1, 0])⁻¹ • KaehlerDifferential.D ℂ F (χ ![1, 0]))
    ∀ (hω_ne : (kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx_tr ω₀ :
        Module.Dual ℂ ↥(repartitionSpace ℂ F)) ≠ 0),
      P.ord (χ ![1, 0]) = 0 → P.ord (χ ![0, 1]) = 0 →
      weilDifferentialOrder hF hex
        (kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx_tr ω₀).property hω_ne P =
            0 := by
  let f : AddMonoidAlgebra ℂ (Fin 2 → ℤ) := ∑ m : L, AddMonoidAlgebra.single m.val (c m)
  intro _ χ hx_tr _ D₁f ω₀ hω_ne hordx hordy
  let toF : AddMonoidAlgebra ℂ (Fin 2 → ℤ) →ₐ[ℂ] F :=
    eF.symm.toAlgHom.comp ((IsScalarTower.toAlgHom ℂ
      (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f}) _).comp
      (Ideal.Quotient.mkₐ ℂ (Ideal.span {f})))
  have hχ0 : χ 0 = 1 := by
    change eF.symm (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {f}) 1)) = 1
    rw [map_one, map_one, map_one]
  have hχ_add (u v : Fin 2 → ℤ) : χ (u + v) = χ u * χ v := by
    have h1 : AddMonoidAlgebra.single (u + v) (1 : ℂ) =
        AddMonoidAlgebra.single u 1 * AddMonoidAlgebra.single v 1 := by
      rw [AddMonoidAlgebra.single_mul_single, mul_one]
    simp only [χ, h1, map_mul]
  have hχ_ne (m : Fin 2 → ℤ) : χ m ≠ 0 := fun h0 ↦ by
    have h1 : χ m * χ (-m) = 1 := by rw [← hχ_add, add_neg_cancel, hχ0]
    rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hχ_zsmul (k : ℤ) (m : Fin 2 → ℤ) : χ (k • m) = (χ m) ^ k := by
    have hnat (n : ℕ) : χ (n • m) = (χ m) ^ n := by
      induction n with
      | zero => simp [hχ0]
      | succ n ih => rw [succ_nsmul, hχ_add, ih, pow_succ]
    cases k with
    | ofNat n => simpa using hnat n
    | negSucc n =>
      have hmul : χ (Int.negSucc n • m) * χ ((n + 1) • m) = 1 := by
        rw [← hχ_add, ← natCast_zsmul, ← add_smul]
        have : Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 := by omega
        rw [this, zero_smul, hχ0]
      rw [hnat (n + 1)] at hmul
      rw [Int.negSucc_eq, zpow_neg]
      have hpow : (χ m) ^ ((n + 1 : ℕ) : ℤ) = (χ m) ^ (n + 1) := zpow_natCast _ _
      push_cast at hpow
      rw [hpow]
      exact eq_inv_of_mul_eq_one_left hmul
  have hf0 : ∑ m : L, c m • χ m.val = 0 := by
    have hsum : toF f = ∑ m : L, c m • χ m.val := by
      simp only [f, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have h1 : AddMonoidAlgebra.single m.val (c m) =
          c m • AddMonoidAlgebra.single m.val (1 : ℂ) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [h1, map_smul]; rfl
    rw [← hsum]
    change eF.symm (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {f}) f)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero, map_zero]
  have hx_int : χ ![1, 0] ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
  have hy_int : χ ![0, 1] ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
  have hdeg1 : P.degree = 1 := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  obtain ⟨a, hva⟩ := (P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hdeg1) _ hx_int
  obtain ⟨b, hvb⟩ := (P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hdeg1) _ hy_int
  have ha0 : a ≠ 0 := fun h0 ↦ by
    subst h0; simp only [map_zero, sub_zero] at hva
    have := (P.valuation_lt_one_iff_ord_pos (hχ_ne ![1, 0])).mp hva; omega
  have hb0 : b ≠ 0 := fun h0 ↦ by
    subst h0; simp only [map_zero, sub_zero] at hvb
    have := (P.valuation_lt_one_iff_ord_pos (hχ_ne ![0, 1])).mp hvb; omega
  have hord_m (m : Fin 2 → ℤ) : P.ord (χ m) = 0 := by
    have hm : m = m 0 • ![1, 0] + m 1 • ![0, 1] := by ext j; fin_cases j <;> simp
    conv_lhs => rw [hm]
    rw [hχ_add, hχ_zsmul, hχ_zsmul, P.ord_mul (zpow_ne_zero _ (hχ_ne _)) (zpow_ne_zero _ (hχ_ne _)),
      P.ord_zpow, P.ord_zpow, hordx, hordy]; ring
  have hval_m (m : Fin 2 → ℤ) :
      P.valuation (χ m - algebraMap ℂ F (a ^ m 0 * b ^ m 1)) < 1 := by
    have hzpow_sub {z : F} {u : ℂ} (hu : u ≠ 0)
        (hzu : P.valuation (z - algebraMap ℂ F u) < 1) (k : ℤ) :
        P.valuation (z ^ k - algebraMap ℂ F (u ^ k)) < 1 := by
      have hz0 : z ≠ 0 := fun h0 ↦ by
        rw [h0, zero_sub, P.valuation.map_neg, P.valuation_eq_one_of_isAlgebraic
          (isAlgebraic_algebraMap u)
          ((map_ne_zero_iff (algebraMap ℂ F) (algebraMap ℂ F).injective).mpr hu)] at hzu
        exact lt_irrefl 1 hzu
      have hnat (n : ℕ) : P.valuation (z ^ n - algebraMap ℂ F (u ^ n)) < 1 := by
        induction n with
        | zero => simp
        | succ n ih =>
          have hdecomp : z ^ (n + 1) - algebraMap ℂ F (u ^ (n + 1)) =
              (z - algebraMap ℂ F u) * z ^ n +
                algebraMap ℂ F u * (z ^ n - algebraMap ℂ F (u ^ n)) := by
            rw [pow_succ, pow_succ, map_mul]; ring
          rw [hdecomp]
          have h1 : P.valuation ((z - algebraMap ℂ F u) * z ^ n) < 1 := by
            rw [map_mul, map_pow]
            have hz1 : P.valuation z = 1 := (valuation_eq_one_of_sub_lt_one P hu hzu).1
            simpa [hz1] using hzu
          have h2 : P.valuation (algebraMap ℂ F u * (z ^ n - algebraMap ℂ F (u ^ n))) < 1 := by
            rw [map_mul, P.valuation_eq_one_of_isAlgebraic (isAlgebraic_algebraMap u)
              ((map_ne_zero_iff (algebraMap ℂ F) (algebraMap ℂ F).injective).mpr hu), one_mul]
            exact ih
          exact (P.valuation.map_add _ _).trans_lt (max_lt h1 h2)
      cases k with
      | ofNat n => simpa using hnat n
      | negSucc n =>
        rw [Int.negSucc_eq, zpow_neg, zpow_neg]
        have hpowz : z ^ ((n + 1 : ℕ) : ℤ) = z ^ (n + 1) := zpow_natCast _ _
        have hpowu : u ^ ((n + 1 : ℕ) : ℤ) = u ^ (n + 1) := zpow_natCast _ _
        push_cast at hpowz hpowu
        rw [hpowz, hpowu]
        have hau_ne : algebraMap ℂ F (u ^ (n + 1)) ≠ 0 :=
          (map_ne_zero_iff (algebraMap ℂ F) (algebraMap ℂ F).injective).mpr (pow_ne_zero (n + 1) hu)
        have heq : (z ^ (n + 1))⁻¹ - algebraMap ℂ F (u ^ (n + 1))⁻¹ =
            -(z ^ (n + 1))⁻¹ * (algebraMap ℂ F (u ^ (n + 1)))⁻¹ *
              (z ^ (n + 1) - algebraMap ℂ F (u ^ (n + 1))) := by
          rw [map_inv₀]; field_simp [pow_ne_zero (n + 1) hz0, hau_ne]; ring
        rw [heq, map_mul, map_mul, P.valuation.map_neg, map_inv₀, map_inv₀, map_pow,
          (valuation_eq_one_of_sub_lt_one P hu hzu).1, one_pow, inv_one, one_mul,
          P.valuation_eq_one_of_isAlgebraic (isAlgebraic_algebraMap (u ^ (n + 1))) hau_ne,
          inv_one, one_mul]
        exact hnat (n + 1)
    have hm : m = m 0 • ![1, 0] + m 1 • ![0, 1] := by ext j; fin_cases j <;> simp
    have hχm : χ m = χ ![1, 0] ^ m 0 * χ ![0, 1] ^ m 1 := by
      conv_lhs => rw [hm]; rw [hχ_add, hχ_zsmul, hχ_zsmul]
    rw [hχm, map_mul]
    have hdecomp : χ ![1, 0] ^ m 0 * χ ![0, 1] ^ m 1 -
        algebraMap ℂ F (a ^ m 0) * algebraMap ℂ F (b ^ m 1) =
        (χ ![1, 0] ^ m 0 - algebraMap ℂ F (a ^ m 0)) * χ ![0, 1] ^ m 1 +
          algebraMap ℂ F (a ^ m 0) * (χ ![0, 1] ^ m 1 - algebraMap ℂ F (b ^ m 1)) := by ring
    rw [hdecomp]
    have ht1 : P.valuation ((χ ![1, 0] ^ m 0 - algebraMap ℂ F (a ^ m 0)) *
        χ ![0, 1] ^ m 1) < 1 := by
      rw [map_mul, map_zpow₀ P.valuation, (valuation_eq_one_of_sub_lt_one P hb0 hvb).1,
        one_zpow, mul_one]
      exact hzpow_sub ha0 hva (m 0)
    have ht2 : P.valuation (algebraMap ℂ F (a ^ m 0) *
        (χ ![0, 1] ^ m 1 - algebraMap ℂ F (b ^ m 1))) < 1 := by
      rw [map_mul, P.valuation_eq_one_of_isAlgebraic (isAlgebraic_algebraMap (a ^ m 0))
        ((map_ne_zero_iff (algebraMap ℂ F) (algebraMap ℂ F).injective).mpr
          (zpow_ne_zero _ ha0)), one_mul]
      exact hzpow_sub hb0 hvb (m 1)
    exact (P.valuation.map_add _ _).trans_lt (max_lt ht1 ht2)
  have hsum_val (w : L → ℂ) :
      P.valuation ((∑ m : L, w m • χ m.val) -
        algebraMap ℂ F (∑ m : L, w m * a ^ m.val 0 * b ^ m.val 1)) < 1 := by
    have heq : (∑ m : L, w m • χ m.val) -
        algebraMap ℂ F (∑ m : L, w m * a ^ m.val 0 * b ^ m.val 1) =
        ∑ m : L, algebraMap ℂ F (w m) * (χ m.val - algebraMap ℂ F (a ^ m.val 0 * b ^ m.val 1)) := by
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Algebra.smul_def, map_mul]; ring
    rw [heq]
    refine valuation_sum_lt P Finset.univ _ zero_lt_one fun m _ ↦ ?_
    rw [map_mul]
    by_cases hw : w m = 0
    · simp [hw]
    · rw [P.valuation_eq_one_of_isAlgebraic (isAlgebraic_algebraMap (w m))
        ((map_ne_zero_iff (algebraMap ℂ F) (algebraMap ℂ F).injective).mpr hw), one_mul]
      exact hval_m m.val
  have hfab : (∑ m : L, c m * a ^ m.val 0 * b ^ m.val 1) = 0 := by
    by_contra hne
    have hlt := hsum_val c
    rw [hf0, zero_sub, P.valuation.map_neg, P.valuation_eq_one_of_isAlgebraic
      (isAlgebraic_algebraMap _)
      ((map_ne_zero_iff (algebraMap ℂ F) (algebraMap ℂ F).injective).mpr hne)] at hlt
    exact lt_irrefl 1 hlt
  have hD1_ne : D₁f ≠ 0 := eulerDeriv_ne_zero D hc_vert rfl hf_irr eF 1
  have hchart_case (E : (Fin 2 → ℤ) ≃+ ℤ × ℤ) (u₀ u₁ : ℂ)
      (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ≠ 0)
      (he0_int : χ (E.symm (1, 0)) ∈ P.integers) (he1_int : χ (E.symm (0, 1)) ∈ P.integers)
      (hvu₀ : P.valuation (χ (E.symm (1, 0)) - algebraMap ℂ F u₀) < 1)
      (hvu₁ : P.valuation (χ (E.symm (0, 1)) - algebraMap ℂ F u₁) < 1)
      (hsum_eq : ∀ m : L, u₀ ^ (E m.val).1 * u₁ ^ (E m.val).2 = a ^ m.val 0 * b ^ m.val 1)
      (hpd_sum_ne : (∑ m : L, c m * ((E m.val).2 : ℂ) * a ^ m.val 0 * b ^ m.val 1) ≠ 0)
      (hord_det :
        P.ord (∑ m : L, (c m * ((finTwoDet (E.symm (1, 0)) m.val : ℤ) : ℂ)) • χ m.val) = 0) :
      weilDifferentialOrder hF hex
        (kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx_tr ω₀).property hω_ne P =
            0 := by
    obtain ⟨Q, a₀, b₀, hge, _, _, hQ_def, hψQ, hsupp0, hsupp1⟩ :=
      exists_shifted_bivPoly D hc_vert E
    have hQ_eval : aeval ![u₀, u₁] Q =
        u₀ ^ (-a₀) * u₁ ^ (-b₀) * (∑ m : L, c m * a ^ m.val 0 * b ^ m.val 1) := by
      rw [hQ_def, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm := hge m.val m.property
      simp only [map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [← zpow_natCast u₀, ← zpow_natCast u₁, Int.toNat_of_nonneg (by omega),
        Int.toNat_of_nonneg (by omega), zpow_sub₀ hu₀, zpow_sub₀ hu₁, zpow_neg, zpow_neg]
      have := hsum_eq m
      linear_combination (c m * (u₀ ^ a₀)⁻¹ * (u₁ ^ b₀)⁻¹) * this
    have hQ0 : aeval ![u₀, u₁] Q = 0 := by rw [hQ_eval, hfab, mul_zero]
    have hQ_pd1 : u₁ * aeval ![u₀, u₁] (pderiv 1 Q) =
        u₀ ^ (-a₀) * u₁ ^ (-b₀) * (∑ m : L, c m *
            ((E m.val).2 : ℂ) * a ^ m.val 0 * b ^ m.val 1) := by
      have hterm : u₁ * aeval ![u₀, u₁] (pderiv 1 Q) =
          u₀ ^ (-a₀) * u₁ ^ (-b₀) *
            (∑ m : L, c m * (((E m.val).2 - b₀ : ℤ) : ℂ) * a ^ m.val 0 * b ^ m.val 1) := by
        rw [hQ_def, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hm := hge m.val m.property
        set α := ((E m.val).1 - a₀).toNat
        set β := ((E m.val).2 - b₀).toNat
        simp only [Derivation.leibniz, pderiv_C, pderiv_pow, pderiv_X, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero, mul_zero, add_zero, mul_one]
        have hβ_cast : ((E m.val).2 - b₀ : ℤ) = (β : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
        rw [hβ_cast, Int.cast_natCast]
        cases hβ0 : β with
        | zero => simp
        | succ k =>
          simp only [Nat.add_sub_cancel, smul_eq_mul, map_mul, map_pow, aeval_C, aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_natCast]
          have hu₀_eq : u₀ ^ α = u₀ ^ (-a₀) * u₀ ^ (E m.val).1 := by
            rw [← zpow_natCast u₀, Int.toNat_of_nonneg (by omega), ← zpow_add₀ hu₀]; congr 1; ring
          have hu₁_eq : u₁ * u₁ ^ k = u₁ ^ (-b₀) * u₁ ^ (E m.val).2 := by
            rw [← pow_succ', ← hβ0, ← zpow_natCast u₁, Int.toNat_of_nonneg (by omega),
              ← zpow_add₀ hu₁]
            congr 1; ring
          have hse := hsum_eq m
          calc u₁ * (c m * u₀ ^ α * (((k + 1 : ℕ) : ℂ) * u₁ ^ k))
              = c m * ((k + 1 : ℕ) : ℂ) * u₀ ^ α * (u₁ * u₁ ^ k) := by ring
            _ = c m * ((k + 1 : ℕ) : ℂ) * (u₀ ^ (-a₀) * u₀ ^ (E m.val).1) *
                  (u₁ ^ (-b₀) * u₁ ^ (E m.val).2) := by rw [hu₀_eq, hu₁_eq]
            _ = u₀ ^ (-a₀) * u₁ ^ (-b₀) * (c m * ((k +
                1 : ℕ) : ℂ) * (a ^ m.val 0 * b ^ m.val 1)) := by
                rw [← hse]; ring
            _ = u₀ ^ (-a₀) * u₁ ^ (-b₀) * (c m * ((k +
                1 : ℕ) : ℂ) * a ^ m.val 0 * b ^ m.val 1) := by
                ring
      rw [hterm]
      have hsplit : (∑ m : L, c m * (((E m.val).2 - b₀ : ℤ) : ℂ) * a ^ m.val 0 * b ^ m.val 1) =
          (∑ m : L, c m * ((E m.val).2 : ℂ) * a ^ m.val 0 * b ^ m.val 1) -
            (b₀ : ℂ) * (∑ m : L, c m * a ^ m.val 0 * b ^ m.val 1) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        push_cast; ring
      rw [hsplit, hfab, mul_zero, sub_zero]
    have hpd1_ne : aeval ![u₀, u₁] (pderiv 1 Q) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hQ_pd1
      exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hu₀) (zpow_ne_zero _ hu₁)) hpd_sum_ne
        hQ_pd1.symm
    obtain ⟨P₀, _, _, _, _, hord_u₀, huniq⟩ :=
      smooth_bivPoly_place D hc_vert rfl hf_irr hF eF E Q (E.symm (-a₀, -b₀)) hψQ hsupp0 hsupp1
        u₀ u₁ hQ0 hpd1_ne
    have hPeq : P = P₀ := huniq P he0_int he1_int hvu₀ hvu₁
    have hord_t : P.ord (χ (E.symm (1, 0)) - algebraMap ℂ F u₀) = 1 := hPeq ▸ hord_u₀
    have hDt : KaehlerDifferential.D ℂ F (χ (E.symm (1, 0)) - algebraMap ℂ F u₀) =
        (χ (E.symm (1, 0)) *
          ∑ m : L, (c m * ((finTwoDet (E.symm (1, 0)) m.val : ℤ) : ℂ)) • χ m.val) • ω₀ := by
      rw [map_sub, Derivation.map_algebraMap, sub_zero]
      exact kaehler_D_char_eq_det_smul χ hχ0 hχ_add hf0 hD1_ne (E.symm (1, 0))
    rw [weilDifferentialOrder_of_D_eq hF hex hx_tr hω_ne hord_t hDt]
    have hdet_ne :
        (∑ m : L, (c m * ((finTwoDet (E.symm (1, 0)) m.val : ℤ) : ℂ)) • χ m.val) ≠ 0 := by
      intro h0
      have hDt0 : KaehlerDifferential.D ℂ F (χ (E.symm (1, 0)) - algebraMap ℂ F u₀) = 0 := by
        rw [hDt, h0, mul_zero, zero_smul]
      have ht_tr := transcendental_of_ord_eq_one hord_t
      let _ : Algebra.IsSeparable
          (IntermediateField.adjoin ℂ {χ (E.symm (1, 0)) - algebraMap ℂ F u₀}) F :=
        isSeparable_adjoin_complex hF ht_tr
      have h1 := congrArg (kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex ht_tr) hDt0
      rw [kaehlerDifferentialEquivWeilDifferentialOfSeparating_D_self, map_zero] at h1
      exact weilDifferentialOfSeparating_ne_zero hF ht_tr h1
    rw [P.ord_mul (hχ_ne _) hdet_ne, hord_m, hord_det]; ring
  rcases h_torus_nd a b ha0 hb0 hfab with hD0_ne | hD1_ab_ne
  · let E_swap : (Fin 2 → ℤ) ≃+ ℤ × ℤ :=
      { toFun := fun m ↦ (m 1, m 0)
        invFun := fun p ↦ ![p.2, p.1]
        left_inv := fun m ↦ by ext j; fin_cases j <;> rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    have hsymm10 : E_swap.symm (1, 0) = ![0, 1] := rfl
    have hord_det :
        P.ord (∑ m : L, (c m * ((finTwoDet (E_swap.symm (1, 0)) m.val : ℤ) : ℂ)) • χ m.val) =
            0 := by
      have hdet_eq (m : L) : ((finTwoDet (E_swap.symm (1, 0)) m.val : ℤ) : ℂ) = -(m.val 0 : ℂ) := by
        simp [hsymm10, finTwoDet_apply]
      have hlt := hsum_val (fun m : L ↦ c m * ((finTwoDet (E_swap.symm (1, 0)) m.val : ℤ) : ℂ))
      have hne :
          (∑ m : L, c m * ((finTwoDet (E_swap.symm (1, 0)) m.val : ℤ) : ℂ) *
            a ^ m.val 0 * b ^ m.val 1) ≠ 0 := by
        have hneg :
            (∑ m : L, c m * ((finTwoDet (E_swap.symm (1, 0)) m.val : ℤ) : ℂ) *
              a ^ m.val 0 * b ^ m.val 1) =
            -(∑ m : L, c m * (m.val 0 : ℂ) * a ^ m.val 0 * b ^ m.val 1) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ by rw [hdet_eq m]; ring
        rw [hneg]; exact neg_ne_zero.mpr hD0_ne
      exact (valuation_eq_one_of_sub_lt_one P hne hlt).2
    exact hchart_case E_swap b a hb0 ha0 hy_int hx_int hvb hva
      (fun m ↦ by change b ^ m.val 1 * a ^ m.val 0 =
          a ^ m.val 0 * b ^ m.val 1; ring) hD0_ne hord_det
  · let E_std : (Fin 2 → ℤ) ≃+ ℤ × ℤ :=
      { toFun := fun m ↦ (m 0, m 1)
        invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun m ↦ by ext j; fin_cases j <;> rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    have hsymm10 : E_std.symm (1, 0) = ![1, 0] := rfl
    have hord_det :
        P.ord (∑ m : L, (c m * ((finTwoDet (E_std.symm (1, 0)) m.val : ℤ) : ℂ)) • χ m.val) = 0 := by
      have hdet_eq (m : L) : ((finTwoDet (E_std.symm (1, 0)) m.val : ℤ) : ℂ) = (m.val 1 : ℂ) := by
        simp [hsymm10, finTwoDet_apply]
      have hlt := hsum_val (fun m : L ↦ c m * ((finTwoDet (E_std.symm (1, 0)) m.val : ℤ) : ℂ))
      have hne :
          (∑ m : L, c m * ((finTwoDet (E_std.symm (1, 0)) m.val : ℤ) : ℂ) *
            a ^ m.val 0 * b ^ m.val 1) ≠ 0 := by
        have heq :
            (∑ m : L, c m * ((finTwoDet (E_std.symm (1, 0)) m.val : ℤ) : ℂ) *
              a ^ m.val 0 * b ^ m.val 1) =
            ∑ m : L, c m * (m.val 1 : ℂ) * a ^ m.val 0 * b ^ m.val 1 :=
          Finset.sum_congr rfl fun m _ ↦ by rw [hdet_eq m]
        rwa [heq]
      exact (valuation_eq_one_of_sub_lt_one P hne hlt).2
    exact hchart_case E_std a b ha0 hb0 hx_int hy_int hva hvb
      (fun _ ↦ rfl) hD1_ab_ne hord_det

/-! ### 2. Main Theorem: Baker–Khovanskii Genus Formula -/

/-- **Baker–Khovanskii Genus Formula** (Baker 1893; Khovanskii 1978; Cox–Little–Schenck 2011,
Proposition 10.5.8): for an irreducible, torus- and edge-nondegenerate planar Laurent polynomial
supported in `L = P ∩ ℤ²`, the genus of `F ≃ₐ[ℂ] Frac(ℂ[ℤ²] ⧸ (f))` equals the number of
interior lattice points of `P`. -/
theorem genus_toricCurve_eq_interior_card {S L : Finset (Fin 2 → ℤ)}
    (D : PlanarLatticePolygon S L) {c : L → ℂ}
    (hc_vert : ∀ i : Fin D.r, c ⟨D.z i, D.hz_mem i⟩ ≠ 0)
    (hf_irr : Irreducible (∑ m : L, AddMonoidAlgebra.single m.val (c m)))
    (h_torus_nd : ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
      (∑ m : L, c m * a ^ m.val 0 * b ^ m.val 1) = 0 →
      (∑ m : L, c m * (m.val 0 : ℂ) * a ^ m.val 0 * b ^ m.val 1) ≠ 0 ∨
        (∑ m : L, c m * (m.val 1 : ℂ) * a ^ m.val 0 * b ^ m.val 1) ≠ 0)
    (h_edge_nd : ∀ (i : Fin D.r) (b : ℂ), b ≠ 0 →
      aeval ![0, b] (rayChartPoly D c i) = 0 →
      aeval ![0, b] (pderiv 1 (rayChartPoly D c i)) ≠ 0)
    {F : Type*} [Field F] [Algebra ℂ F] (hF : IsFunctionField ℂ F)
    (eF : let _ : (Ideal.span {∑ m : L, AddMonoidAlgebra.single m.val (c m)}).IsPrime :=
        isPrime_span_laurent_of_irreducible hf_irr
      F ≃ₐ[ℂ] FractionRing
        (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸
          Ideal.span {∑ m : L, AddMonoidAlgebra.single m.val (c m)})) :
    genus ℂ F = {m : Fin 2 → ℤ | intCastVec m ∈ interior (newtonPolygonHull S)}.ncard := by
  classical
  let f : AddMonoidAlgebra ℂ (Fin 2 → ℤ) := ∑ m : L, AddMonoidAlgebra.single m.val (c m)
  let _ : (Ideal.span {f}).IsPrime := isPrime_span_laurent_of_irreducible hf_irr
  let toF : AddMonoidAlgebra ℂ (Fin 2 → ℤ) →ₐ[ℂ] F :=
    eF.symm.toAlgHom.comp ((IsScalarTower.toAlgHom ℂ
      (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f}) _).comp
      (Ideal.Quotient.mkₐ ℂ (Ideal.span {f})))
  let χ : (Fin 2 → ℤ) → F := fun m ↦ eF.symm (algebraMap _ _
    (Ideal.Quotient.mk (Ideal.span {f}) (AddMonoidAlgebra.single m 1)))
  have hχ0 : χ 0 = 1 := by
    change eF.symm (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {f}) 1)) = 1
    rw [map_one, map_one, map_one]
  have hχ_add (u v : Fin 2 → ℤ) : χ (u + v) = χ u * χ v := by
    have h1 : AddMonoidAlgebra.single (u + v) (1 : ℂ) =
        AddMonoidAlgebra.single u 1 * AddMonoidAlgebra.single v 1 := by
      rw [AddMonoidAlgebra.single_mul_single, mul_one]
    simp only [χ, h1, map_mul]
  have hχ_ne (m : Fin 2 → ℤ) : χ m ≠ 0 := fun h0 ↦ by
    have h1 : χ m * χ (-m) = 1 := by rw [← hχ_add, add_neg_cancel, hχ0]
    rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hχ_zsmul (k : ℤ) (m : Fin 2 → ℤ) : χ (k • m) = (χ m) ^ k := by
    have hnat (n : ℕ) : χ (n • m) = (χ m) ^ n := by
      induction n with
      | zero => simp [hχ0]
      | succ n ih => rw [succ_nsmul, hχ_add, ih, pow_succ]
    cases k with
    | ofNat n => simpa using hnat n
    | negSucc n =>
      have hmul : χ (Int.negSucc n • m) * χ ((n + 1) • m) = 1 := by
        rw [← hχ_add, ← natCast_zsmul, ← add_smul]
        have : Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 := by omega
        rw [this, zero_smul, hχ0]
      rw [hnat (n + 1)] at hmul
      rw [Int.negSucc_eq, zpow_neg]
      have hpow : (χ m) ^ ((n + 1 : ℕ) : ℤ) = (χ m) ^ (n + 1) := zpow_natCast _ _
      push_cast at hpow
      rw [hpow]
      exact eq_inv_of_mul_eq_one_left hmul
  have hf0 : ∑ m : L, c m • χ m.val = 0 := by
    have hsum : toF f = ∑ m : L, c m • χ m.val := by
      simp only [f, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have h1 : AddMonoidAlgebra.single m.val (c m) =
          c m • AddMonoidAlgebra.single m.val (1 : ℂ) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [h1, map_smul]; rfl
    rw [← hsum]
    change eF.symm (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {f}) f)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero, map_zero]
  have hex : IsIntegrallyClosedIn ℂ F := isIntegrallyClosedIn_of_isAlgClosed
  have hx_tr : Transcendental ℂ (χ ![1, 0]) :=
    char_transcendental_of_ne_zero D hc_vert rfl hf_irr eF (by decide)
  let _ : Algebra.IsSeparable (IntermediateField.adjoin ℂ {χ ![1, 0]}) F :=
    isSeparable_adjoin_complex hF hx_tr
  let D₁f : F := ∑ m : L, (c m * (m.val 1 : ℂ)) • χ m.val
  have hD1_ne : D₁f ≠ 0 := eulerDeriv_ne_zero D hc_vert rfl hf_irr eF 1
  let ω₀ : Ω[F⁄ℂ] := D₁f⁻¹ • ((χ ![1, 0])⁻¹ • KaehlerDifferential.D ℂ F (χ ![1, 0]))
  let Φx := kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx_tr
  have hω_ne : (Φx ω₀ : Module.Dual ℂ ↥(repartitionSpace ℂ F)) ≠ 0 := by
    intro h0
    have hω0 : Φx ω₀ = 0 := Subtype.ext h0
    have hω_zero : ω₀ = 0 := Φx.injective (hω0.trans (map_zero Φx).symm)
    have hDx : KaehlerDifferential.D ℂ F (χ ![1, 0]) = (χ ![1, 0] * D₁f) • ω₀ := by
      dsimp only [ω₀]; rw [smul_smul, smul_smul]
      have : χ ![1, 0] * D₁f * D₁f⁻¹ * (χ ![1, 0])⁻¹ = 1 := by field_simp [hD1_ne, hχ_ne ![1, 0]]
      rw [this, one_smul]
    have h1 : Φx (KaehlerDifferential.D ℂ F (χ ![1, 0])) = 0 := by
      rw [hDx, hω_zero, smul_zero, map_zero]
    rw [kaehlerDifferentialEquivWeilDifferentialOfSeparating_D_self] at h1
    exact weilDifferentialOfSeparating_ne_zero hF hx_tr h1
  have hedge_info (i : Fin D.r) := edgePoly_roots_card_and_pderiv_ne D i hc_vert (h_edge_nd i)
  have hray_exists (i : Fin D.r) (b : ℂ) (hb : b ∈ (edgePoly D c i).roots.toFinset) :
      ∃ P₀ : Place ℂ F,
        (∀ m : Fin 2 → ℤ, P₀.ord (χ m) = planarDot m (D.n i)) ∧
        P₀.valuation (χ (D.w i) - algebraMap ℂ F b) < 1 ∧
        weilDifferentialOrder hF hex (Φx ω₀).property hω_ne P₀ = -D.hmin i - 1 ∧
        ∀ Q : Place ℂ F,
          χ (D.rayBasisVec i) ∈ Q.integers → χ (D.w i) ∈ Q.integers →
          Q.valuation (χ (D.rayBasisVec i)) < 1 →
          Q.valuation (χ (D.w i) - algebraMap ℂ F b) < 1 → Q = P₀ := by
    obtain ⟨hb0, hP0, hpd1⟩ := (hedge_info i).2 b hb
    obtain ⟨Q, a₀, b₀, hge, ⟨k₀, hk₀⟩, _, hQ_def, hψQ, hsupp0, hsupp1⟩ :=
      exists_shifted_bivPoly D hc_vert (D.rayCoordEquiv i)
    have ha₀_eq : a₀ = D.hmin i := by
      have hle1 : a₀ ≤ D.hmin i := by
        rw [D.hmin_def i]
        simpa [D.rayCoordEquiv_apply] using (hge (D.z i) (D.hz_mem i)).1
      have hle2 : D.hmin i ≤ a₀ := by
        rw [← hk₀, D.rayCoordEquiv_apply]; exact D.h_le_dot i (D.z k₀) (D.hz_mem k₀)
      omega
    have he0 : (D.rayCoordEquiv i).symm (1, 0) = D.rayBasisVec i := rayCoordEquiv_symm_one_zero D i
    have he1 : (D.rayCoordEquiv i).symm (0, 1) = D.w i := rayCoordEquiv_symm_zero_one D i
    have hQ_0X : aeval ![(0 : Polynomial ℂ), Polynomial.X] Q =
        Polynomial.X ^ (finTwoDet (D.z i) (D.rayBasisVec i) - b₀).toNat * edgePoly D c i := by
      have hmul : aeval ![(0 : Polynomial ℂ), Polynomial.X] Q * Polynomial.X ^ rayChartShift D i =
          Polynomial.X ^ (finTwoDet (D.z i) (D.rayBasisVec i) - b₀).toNat *
            aeval ![(0 : Polynomial ℂ), Polynomial.X] (rayChartPoly D c i) := by
        rw [hQ_def, rayChartPoly_def, map_sum, map_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hdot_eq : planarDot (m.val - D.z i) (D.n i) = planarDot m.val (D.n i) - a₀ := by
          rw [planarDot_sub_left, ← D.hmin_def i, ha₀_eq]
        have hdet_eq : finTwoDet (m.val - D.z i) (D.rayBasisVec i) =
            finTwoDet m.val (D.rayBasisVec i) - finTwoDet (D.z i) (D.rayBasisVec i) := by
          simp [finTwoDet_apply]; ring
        have h1 := (hge m.val m.property).2
        have h2 := (hge (D.z i) (D.hz_mem i)).2
        have h3 := rayChartShift_add_nonneg D i m.property
        simp only [D.rayCoordEquiv_apply] at h1 h2 ⊢
        have hexp : (finTwoDet m.val (D.rayBasisVec i) - b₀).toNat + rayChartShift D i =
            (finTwoDet (D.z i) (D.rayBasisVec i) - b₀).toNat +
              (finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ)).toNat := by
          omega
        simp only [map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, hdot_eq]
        calc Polynomial.C (c m) * 0 ^ (planarDot m.val (D.n i) - a₀).toNat *
              Polynomial.X ^ (finTwoDet m.val (D.rayBasisVec i) - b₀).toNat *
              Polynomial.X ^ rayChartShift D i
            = Polynomial.C (c m) * 0 ^ (planarDot m.val (D.n i) - a₀).toNat *
                Polynomial.X ^ ((finTwoDet m.val (D.rayBasisVec i) - b₀).toNat +
                  rayChartShift D i) := by rw [pow_add]; ring
          _ = Polynomial.C (c m) * 0 ^ (planarDot m.val (D.n i) - a₀).toNat *
                Polynomial.X ^ ((finTwoDet (D.z i) (D.rayBasisVec i) - b₀).toNat +
                  (finTwoDet (m.val - D.z i) (D.rayBasisVec i) +
                    (rayChartShift D i : ℤ)).toNat) := by rw [hexp]
          _ = Polynomial.X ^ (finTwoDet (D.z i) (D.rayBasisVec i) - b₀).toNat *
                (Polynomial.C (c m) * 0 ^ (planarDot m.val (D.n i) - a₀).toNat *
                  Polynomial.X ^ (finTwoDet (m.val - D.z i) (D.rayBasisVec i) +
                    (rayChartShift D i : ℤ)).toNat) := by rw [pow_add]; ring
      rw [aeval_zero_X_rayChartPoly] at hmul
      have hmul' : aeval ![(0 : Polynomial ℂ), Polynomial.X] Q * Polynomial.X ^ rayChartShift D i =
          (Polynomial.X ^ (finTwoDet (D.z i) (D.rayBasisVec i) - b₀).toNat * edgePoly D c i) *
            Polynomial.X ^ rayChartShift D i := by rw [hmul]; ring
      exact mul_right_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) hmul'
    have hev_b (R : MvPolynomial (Fin 2) ℂ) :
        aeval ![0, b] R = Polynomial.eval b (aeval ![(0 : Polynomial ℂ), Polynomial.X] R) := by
      have hcomp : (Polynomial.aeval b).comp (aeval ![(0 : Polynomial ℂ), Polynomial.X]) =
          (aeval ![0, b] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ) := by
        apply MvPolynomial.algHom_ext; intro j; fin_cases j <;> simp
      simpa [Polynomial.coe_aeval_eq_eval] using (AlgHom.congr_fun hcomp R).symm
    have hpd_0X (R : MvPolynomial (Fin 2) ℂ) :
        aeval ![(0 : Polynomial ℂ), Polynomial.X] (pderiv 1 R) =
          (aeval ![(0 : Polynomial ℂ), Polynomial.X] R).derivative := by
      induction R using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p j hp =>
        fin_cases j
        · simp [Derivation.leibniz, pderiv_X, aeval_X]
        · simp only [Fin.mk_one, Derivation.leibniz, pderiv_X, Pi.single_eq_same, mul_one,
            smul_eq_mul, map_add, map_mul, aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Polynomial.derivative_mul, Polynomial.derivative_X, hp]
          ring
    have hb_root : (edgePoly D c i).eval b = 0 := by
      have h1 := hev_b (rayChartPoly D c i)
      rw [hP0, aeval_zero_X_rayChartPoly, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hb0)
    have hb_deriv : (edgePoly D c i).derivative.eval b ≠ 0 := by
      intro h0
      apply hpd1
      rw [hev_b, hpd_0X, aeval_zero_X_rayChartPoly, Polynomial.derivative_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, hb_root, h0, mul_zero, mul_zero, add_zero]
    have hQ0b : aeval ![0, b] Q = 0 := by
      rw [hev_b, hQ_0X, Polynomial.eval_mul, hb_root, mul_zero]
    have hQpd1 : aeval ![0, b] (pderiv 1 Q) ≠ 0 := by
      rw [hev_b, hpd_0X, hQ_0X, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hb_root, mul_zero, zero_add]
      exact mul_ne_zero (pow_ne_zero _ hb0) hb_deriv
    obtain ⟨P₀, hrb_int, hw_int, hrb_lt, hw_lt, hrb_ord, huniq⟩ :=
      smooth_bivPoly_place D hc_vert rfl hf_irr hF eF (D.rayCoordEquiv i) Q
        ((D.rayCoordEquiv i).symm (-a₀, -b₀)) hψQ hsupp0 hsupp1 0 b hQ0b hQpd1
    rw [he0] at hrb_int hrb_lt hrb_ord
    rw [he1] at hw_int hw_lt
    have hrb_lt' : P₀.valuation (χ (D.rayBasisVec i) - algebraMap ℂ F 0) < 1 := hrb_lt
    rw [map_zero, sub_zero] at hrb_lt hrb_ord
    have hw_ord : P₀.ord (χ (D.w i)) = 0 := (valuation_eq_one_of_sub_lt_one P₀ hb0 hw_lt).2
    have hord_all (m : Fin 2 → ℤ) : P₀.ord (χ m) = planarDot m (D.n i) := by
      conv_lhs => rw [rayBasis_decomp D i m]
      rw [hχ_add, hχ_zsmul, hχ_zsmul,
        P₀.ord_mul (zpow_ne_zero _ (hχ_ne _)) (zpow_ne_zero _ (hχ_ne _)),
        P₀.ord_zpow, P₀.ord_zpow, hrb_ord, hw_ord]
      ring
    have hpd_ord :
        P₀.ord (aeval ![χ (D.rayBasisVec i), χ (D.w i)] (pderiv 1 (rayChartPoly D c i))) = 0 := by
      have hlt := (valuation_aeval_sub_lt_one P₀ hrb_int hw_int hrb_lt' hw_lt
        (pderiv 1 (rayChartPoly D c i))).2
      exact (valuation_eq_one_of_sub_lt_one P₀ hpd1 hlt).2
    have hpd_ne :
        aeval ![χ (D.rayBasisVec i), χ (D.w i)] (pderiv 1 (rayChartPoly D c i)) ≠ 0 := by
      intro h0
      have hlt := (valuation_aeval_sub_lt_one P₀ hrb_int hw_int hrb_lt' hw_lt
        (pderiv 1 (rayChartPoly D c i))).2
      rw [h0, zero_sub, P₀.valuation.map_neg, P₀.valuation_eq_one_of_isAlgebraic
        (isAlgebraic_algebraMap _)
        ((map_ne_zero_iff (algebraMap ℂ F) (algebraMap ℂ F).injective).mpr hpd1)] at hlt
      exact lt_irrefl 1 hlt
    have hord_ω : weilDifferentialOrder hF hex (Φx ω₀).property hω_ne P₀ = -D.hmin i - 1 := by
      rw [weilDifferentialOrder_of_D_eq hF hex hx_tr hω_ne hrb_ord
        (kaehler_D_rayBasisVec D χ hχ0 hχ_add hf0 hD1_ne i)]
      rw [P₀.ord_neg, P₀.ord_mul (mul_ne_zero (mul_ne_zero (hχ_ne _) (hχ_ne _))
        (zpow_ne_zero _ (hχ_ne _))) hpd_ne,
        P₀.ord_mul (mul_ne_zero (hχ_ne _) (hχ_ne _)) (zpow_ne_zero _ (hχ_ne _)),
        P₀.ord_mul (hχ_ne _) (hχ_ne _), P₀.ord_zpow, hrb_ord, hord_all (D.z i), ← D.hmin_def i,
        hw_ord, hpd_ord]
      ring
    refine ⟨P₀, hord_all, hw_lt, hord_ω, fun Q hQ1 hQ2 hQ3 hQ4 ↦
      huniq Q (by rwa [he0]) (by rwa [he1]) (by rw [he0, map_zero, sub_zero]; exact hQ3)
        (by rwa [he1])⟩
  choose rayPlace hray_ord hray_val hray_ω hray_uniq using hray_exists
  have hray_inj (i₁ i₂ : Fin D.r) (b₁ : ℂ) (hb₁ : b₁ ∈ (edgePoly D c i₁).roots.toFinset)
      (b₂ : ℂ) (hb₂ : b₂ ∈ (edgePoly D c i₂).roots.toFinset)
      (heq : rayPlace i₁ b₁ hb₁ = rayPlace i₂ b₂ hb₂) : i₁ = i₂ ∧ b₁ = b₂ := by
    have hn_eq : D.n i₁ = D.n i₂ := by
      ext j; fin_cases j
      · have h := congrArg (fun P : Place ℂ F ↦ P.ord (χ ![1, 0])) heq
        rw [hray_ord, hray_ord] at h; simpa [planarDot_def] using h
      · have h := congrArg (fun P : Place ℂ F ↦ P.ord (χ ![0, 1])) heq
        rw [hray_ord, hray_ord] at h; simpa [planarDot_def] using h
    have hi : i₁ = i₂ := by
      have hne_n : D.n i₁ ≠ 0 := fun h0 ↦ by
        have := D.h_det_pos i₁; rw [h0, finTwoDet_apply] at this; simp at this
      have hmin_pts : ∃ m₁ ∈ L, ∃ m₂ ∈ L, m₁ ≠ m₂ ∧
          (∀ m ∈ L, planarDot m₁ (D.n i₁) ≤ planarDot m (D.n i₁)) ∧
          (∀ m ∈ L, planarDot m₂ (D.n i₁) ≤ planarDot m (D.n i₁)) := by
        refine ⟨D.z i₁, D.hz_mem i₁, D.z (finRotate D.r i₁), D.hz_mem _, ?_,
          fun m hm ↦ by rw [← D.hmin_def i₁]; exact D.h_le_dot i₁ m hm,
          fun m hm ↦ ?_⟩
        · intro h
          have hzw := D.hzw i₁
          rw [← h, sub_self] at hzw
          have hdet := congrArg (fun v ↦ finTwoDet v (D.rayBasisVec i₁)) hzw
          simp only [finTwoDet_zero_left, finTwoDet_smul_left, D.finTwoDet_w_rayBasisVec,
            mul_one] at hdet
          have := D.hℓ_pos i₁; omega
        · have hdot : planarDot (D.z (finRotate D.r i₁)) (D.n i₁) = D.hmin i₁ := by
            have h1 : D.z (finRotate D.r i₁) = D.z i₁ + (D.ℓ i₁ : ℤ) • D.w i₁ := by
              have := D.hzw i₁; rw [← this]; abel
            have hwn : planarDot (D.w i₁) (D.n i₁) = 0 := by
              rw [planarDot_comm, D.hn_def i₁, planarDot_planarPerp_self]
            rw [h1, planarDot_add_left, planarDot_smul_left, hwn, mul_zero, add_zero, D.hmin_def i₁]
          rw [hdot]; exact D.h_le_dot i₁ m hm
      obtain ⟨i₀, _, hi₀_uniq⟩ := D.h_unique_min_edge (D.n i₁) hne_n hmin_pts
      have h1 : i₁ = i₀ := hi₀_uniq i₁ ⟨1, one_pos, by simp⟩
      have h2 : i₂ = i₀ := hi₀_uniq i₂ ⟨1, one_pos, by simp [hn_eq]⟩
      exact h1.trans h2.symm
    subst hi
    have hb : b₁ = b₂ := by
      by_contra hne
      have h1 := hray_val i₁ b₁ hb₁
      have h2 := hray_val i₁ b₂ hb₂
      rw [← heq] at h2
      have hsub : algebraMap ℂ F (b₂ - b₁) =
          (χ (D.w i₁) - algebraMap ℂ F b₁) - (χ (D.w i₁) - algebraMap ℂ F b₂) := by
        rw [map_sub]; ring
      have hlt : (rayPlace i₁ b₁ hb₁).valuation (algebraMap ℂ F (b₂ - b₁)) < 1 := by
        rw [hsub]
        exact ((rayPlace i₁ b₁ hb₁).valuation.map_sub _ _).trans_lt (max_lt h1 h2)
      rw [(rayPlace i₁ b₁ hb₁).valuation_eq_one_of_isAlgebraic (isAlgebraic_algebraMap _)
        ((map_ne_zero_iff (algebraMap ℂ F) (algebraMap ℂ F).injective).mpr
          (sub_ne_zero.mpr (Ne.symm hne)))] at hlt
      exact lt_irrefl 1 hlt
    exact ⟨rfl, hb⟩
  have hclassify (P : Place ℂ F)
      (hnt : P.ord (χ ![1, 0]) ≠ 0 ∨ P.ord (χ ![0, 1]) ≠ 0) :
      ∃ (i : Fin D.r) (b : ℂ) (hb : b ∈ (edgePoly D c i).roots.toFinset),
        P = rayPlace i b hb := by
    let v : Fin 2 → ℤ := ![P.ord (χ ![1, 0]), P.ord (χ ![0, 1])]
    have hv : v ≠ 0 := fun h0 ↦ by
      rcases hnt with h | h
      · exact h (congrArg (fun w : Fin 2 → ℤ ↦ w 0) h0)
      · exact h (congrArg (fun w : Fin 2 → ℤ ↦ w 1) h0)
    have hP_ord (m : Fin 2 → ℤ) : P.ord (χ m) = planarDot m v := by
      have hm : m = m 0 • ![1, 0] + m 1 • ![0, 1] := by ext j; fin_cases j <;> simp
      conv_lhs => rw [hm]
      rw [hχ_add, hχ_zsmul, hχ_zsmul,
        P.ord_mul (zpow_ne_zero _ (hχ_ne _)) (zpow_ne_zero _ (hχ_ne _)),
        P.ord_zpow, P.ord_zpow]
      simp [planarDot_def, v]
    have hr_ne : (Finset.univ : Finset (Fin D.r)).Nonempty :=
      ⟨⟨0, by have := D.hr; omega⟩, Finset.mem_univ _⟩
    obtain ⟨k₀, _, hk₀⟩ :=
      Finset.exists_min_image Finset.univ (fun k : Fin D.r ↦ planarDot (D.z k) v) hr_ne
    have hmin_all (m : Fin 2 → ℤ) (hm : m ∈ L) : planarDot (D.z k₀) v ≤ planarDot m v :=
      min_dot_of_vertices_genus D v _ (fun k ↦ hk₀ k (Finset.mem_univ k)) hm
    have htwo_min : ∃ m₁ ∈ L, D.z k₀ ≠ m₁ ∧ ∀ m ∈ L, planarDot m₁ v ≤ planarDot m v := by
      by_contra hno
      push Not at hno
      let m₀ : L := ⟨D.z k₀, D.hz_mem k₀⟩
      have hstrict : ∀ m : L, m ≠ m₀ → planarDot (D.z k₀) v < planarDot m.val v := by
        intro m hm
        have hle := hmin_all m.val m.property
        have hne : planarDot (D.z k₀) v ≠ planarDot m.val v := fun heq ↦ by
          obtain ⟨m', hm', hlt⟩ := hno m.val m.property (fun h ↦ hm (Subtype.ext h.symm))
          linarith [hmin_all m' hm']
        omega
      have hterm_eq : -(c m₀ • χ m₀.val) = ∑ m ∈ Finset.univ.erase m₀, c m • χ m.val := by
        have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset L))
          (f := fun m : L ↦ c m • χ m.val) (Finset.mem_univ m₀)
        rw [hf0] at hsplit
        exact (eq_neg_of_add_eq_zero_right hsplit).symm
      have hm₀_ne : c m₀ • χ m₀.val ≠ 0 := by
        rw [Algebra.smul_def]
        exact mul_ne_zero (by simpa using hc_vert k₀) (hχ_ne m₀.val)
      have hm₀_ord : P.ord (c m₀ • χ m₀.val) = planarDot (D.z k₀) v := by
        rw [Algebra.smul_def, P.ord_mul (by simpa using hc_vert k₀) (hχ_ne _),
          P.ord_algebraMap, zero_add, hP_ord]
      have hpos_r : 0 < P.valuation (c m₀ • χ m₀.val) :=
        pos_iff_ne_zero.mpr (P.valuation.ne_zero_iff.mpr hm₀_ne)
      have hlt_sum : P.valuation (∑ m ∈ Finset.univ.erase m₀, c m • χ m.val) <
          P.valuation (c m₀ • χ m₀.val) := by
        refine valuation_sum_lt P _ _ hpos_r fun m hm ↦ ?_
        by_cases hcm : c m = 0
        · simpa [hcm] using hpos_r
        · have hterm_ne : c m • χ m.val ≠ 0 := by
            rw [Algebra.smul_def]; exact mul_ne_zero (by simpa using hcm) (hχ_ne _)
          have hord_gt : P.ord (c m₀ • χ m₀.val) < P.ord (c m • χ m.val) := by
            rw [hm₀_ord, Algebra.smul_def, P.ord_mul (by simpa using hcm) (hχ_ne _),
              P.ord_algebraMap, zero_add, hP_ord]
            exact hstrict m (Finset.ne_of_mem_erase hm)
          rw [P.valuation_eq_exp_neg_ord hterm_ne, P.valuation_eq_exp_neg_ord hm₀_ne]
          exact WithZero.exp_lt_exp.mpr (by omega)
      rw [← hterm_eq, P.valuation.map_neg] at hlt_sum
      exact lt_irrefl _ hlt_sum
    obtain ⟨m₁, hm₁, hne01, hmin1⟩ := htwo_min
    obtain ⟨i, ⟨k, hk_pos, hv_eq⟩, _⟩ :=
      D.h_unique_min_edge v hv ⟨D.z k₀, D.hz_mem k₀, m₁, hm₁, hne01, hmin_all, hmin1⟩
    have hord_rb : P.ord (χ (D.rayBasisVec i)) = (k : ℤ) := by
      rw [hP_ord, hv_eq, planarDot_smul_right, D.planarDot_rayBasisVec_n, mul_one]
    have hord_w : P.ord (χ (D.w i)) = 0 := by
      rw [hP_ord, hv_eq, planarDot_smul_right, planarDot_comm, D.hn_def i,
        planarDot_planarPerp_self, mul_zero]
    have hrb_int : χ (D.rayBasisVec i) ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
    have hw_int : χ (D.w i) ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
    have hrb_lt : P.valuation (χ (D.rayBasisVec i)) < 1 :=
      (P.valuation_lt_one_iff_ord_pos (hχ_ne _)).mpr (by omega)
    have hdeg1 : P.degree = 1 := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
    obtain ⟨b, hvb⟩ := (P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hdeg1) _ hw_int
    have hb0 : b ≠ 0 := fun h0 ↦ by
      subst h0; simp only [map_zero, sub_zero] at hvb
      have := (P.valuation_lt_one_iff_ord_pos (hχ_ne _)).mp hvb; omega
    have hP_eval0 : aeval ![χ (D.rayBasisVec i), χ (D.w i)] (rayChartPoly D c i) = 0 := by
      rw [rayChartPoly_def, map_sum]
      have hmul : ∑ m : L, aeval ![χ (D.rayBasisVec i), χ (D.w i)]
            (C (c m) * X 0 ^ (planarDot (m.val - D.z i) (D.n i)).toNat *
              X 1 ^ (finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ)).toNat) =
          χ (-D.z i + (rayChartShift D i : ℤ) • D.w i) * ∑ m : L, c m • χ m.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hnn0 : 0 ≤ planarDot (m.val - D.z i) (D.n i) := by
          rw [planarDot_sub_left, ← D.hmin_def i]; linarith [D.h_le_dot i m.val m.property]
        have hnn1 : 0 ≤ finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ) :=
          rayChartShift_add_nonneg D i m.property
        simp only [map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Algebra.smul_def]
        rw [← zpow_natCast (χ (D.rayBasisVec i)), ← zpow_natCast (χ (D.w i)),
          Int.toNat_of_nonneg hnn0, Int.toNat_of_nonneg hnn1, ← hχ_zsmul, ← hχ_zsmul]
        have hsum_v : planarDot (m.val - D.z i) (D.n i) • D.rayBasisVec i +
            (finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ)) • D.w i =
            (-D.z i + (rayChartShift D i : ℤ) • D.w i) + m.val := by
          rw [add_smul, ← add_assoc, ← rayBasis_decomp D i (m.val - D.z i)]; abel
        calc algebraMap ℂ F (c m) * χ (planarDot (m.val - D.z i) (D.n i) • D.rayBasisVec i) *
              χ ((finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ)) • D.w i)
            = algebraMap ℂ F (c m) *
                (χ (planarDot (m.val - D.z i) (D.n i) • D.rayBasisVec i) *
                  χ ((finTwoDet (m.val - D.z i) (D.rayBasisVec i) +
                    (rayChartShift D i : ℤ)) • D.w i)) := by ring
          _ = algebraMap ℂ F (c m) * χ ((-D.z i + (rayChartShift D i : ℤ) • D.w i) + m.val) := by
              rw [← hχ_add, hsum_v]
          _ = χ (-D.z i + (rayChartShift D i : ℤ) • D.w i) * (algebraMap ℂ F (c m) * χ m.val) := by
              rw [hχ_add]; ring
      rw [hmul, hf0, mul_zero]
    have hP0b : aeval ![0, b] (rayChartPoly D c i) = 0 := by
      by_contra hne
      have hrb_lt0 : P.valuation (χ (D.rayBasisVec i) - algebraMap ℂ F 0) < 1 := by
        simpa only [map_zero, sub_zero] using hrb_lt
      have hlt := (valuation_aeval_sub_lt_one P hrb_int hw_int hrb_lt0 hvb
        (rayChartPoly D c i)).2
      rw [hP_eval0, zero_sub, P.valuation.map_neg, P.valuation_eq_one_of_isAlgebraic
        (isAlgebraic_algebraMap _)
        ((map_ne_zero_iff (algebraMap ℂ F) (algebraMap ℂ F).injective).mpr hne)] at hlt
      exact lt_irrefl 1 hlt
    have hb_root : (edgePoly D c i).eval b = 0 := by
      have hcomp : (Polynomial.aeval b).comp (aeval ![(0 : Polynomial ℂ), Polynomial.X]) =
          (aeval ![0, b] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ) := by
        apply MvPolynomial.algHom_ext; intro j; fin_cases j <;> simp
      have h1 : Polynomial.eval b
          (aeval ![(0 : Polynomial ℂ), Polynomial.X] (rayChartPoly D c i)) =
          aeval ![0, b] (rayChartPoly D c i) := by
        simpa [Polynomial.coe_aeval_eq_eval] using AlgHom.congr_fun hcomp (rayChartPoly D c i)
      rw [aeval_zero_X_rayChartPoly, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, hP0b] at h1
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hb0)
    have hE_ne : edgePoly D c i ≠ 0 := fun h0 ↦ by
      have hcard := (hedge_info i).1
      rw [h0, Polynomial.roots_zero, Multiset.toFinset_zero, Finset.card_empty] at hcard
      have := D.hℓ_pos i; omega
    have hb_mem : b ∈ (edgePoly D c i).roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hE_ne).mpr hb_root)
    exact ⟨i, b, hb_mem, hray_uniq i b hb_mem P hrb_int hw_int hrb_lt hvb⟩
  let K : Divisor ℂ F := weilDifferentialDivisor hF hex (Φx ω₀).property hω_ne
  let rayFinset (i : Fin D.r) : Finset (Place ℂ F) :=
    (edgePoly D c i).roots.toFinset.attach.image fun b ↦ rayPlace i b.val b.property
  let S_ray : Finset (Place ℂ F) := Finset.univ.biUnion rayFinset
  have hK_sub : K.support ⊆ S_ray := by
    intro P hP
    have hord_ne : weilDifferentialOrder hF hex (Φx ω₀).property hω_ne P ≠ 0 := by
      have hcoeff : K.coeff P ≠ 0 := Finsupp.mem_support_iff.mp hP
      rwa [show K.coeff P = weilDifferentialOrder hF hex (Φx ω₀).property hω_ne P from
        coeff_weilDifferentialDivisor hF hex (Φx ω₀).property hω_ne P] at hcoeff
    have hnt : P.ord (χ ![1, 0]) ≠ 0 ∨ P.ord (χ ![0, 1]) ≠ 0 := by
      by_contra h
      push Not at h
      exact hord_ne (torus_place_order_zero D hc_vert hf_irr h_torus_nd hF hex eF P hω_ne h.1 h.2)
    obtain ⟨i, b, hb, rfl⟩ := hclassify P hnt
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin D.r)) : Set (Fin D.r))
      rayFinset := by
    intro i₁ _ i₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro P hP1 hP2
    obtain ⟨⟨b₁, hb₁⟩, _, rfl⟩ := Finset.mem_image.mp hP1
    obtain ⟨⟨b₂, hb₂⟩, _, hEq⟩ := Finset.mem_image.mp hP2
    exact hne (hray_inj i₁ i₂ b₁ hb₁ b₂ hb₂ hEq.symm).1
  have hdeg_eq : Divisor.degree K = ∑ i : Fin D.r, (-D.hmin i - 1) * (D.ℓ i : ℤ) := by
    rw [Divisor.degree_eq_sum_support K]
    have hdeg1_sum : ∑ P ∈ K.support, K P * (P.degree : ℤ) = ∑ P ∈ K.support, K P :=
      Finset.sum_congr rfl fun P _ ↦ by
        rw [P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF, Nat.cast_one, mul_one]
    rw [hdeg1_sum, Finset.sum_subset hK_sub (fun P _ hnot ↦ Finsupp.notMem_support_iff.mp hnot),
      Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_image (fun b₁ _ b₂ _ h ↦ Subtype.ext
        (hray_inj i i b₁.val b₁.property b₂.val b₂.property h).2)]
    have hterm : ∑ b ∈ (edgePoly D c i).roots.toFinset.attach, K (rayPlace i b.val b.property) =
        ∑ _b ∈ (edgePoly D c i).roots.toFinset.attach, (-D.hmin i - 1) :=
      Finset.sum_congr rfl fun b _ ↦ by
        change K.coeff (rayPlace i b.val b.property) = -D.hmin i - 1
        rw [show K.coeff (rayPlace i b.val b.property) =
          weilDifferentialOrder hF hex (Φx ω₀).property hω_ne (rayPlace i b.val b.property) from
          coeff_weilDifferentialDivisor hF hex (Φx ω₀).property hω_ne _]
        exact hray_ω i b.val b.property
    rw [hterm, Finset.sum_const, Finset.card_attach, (hedge_info i).1, nsmul_eq_mul, mul_comm]
  have hcanon := degree_weilDifferentialDivisor hF hex (Φx ω₀).property hω_ne
  change Divisor.degree K = 2 * (genus ℂ F : ℤ) - 2 at hcanon
  rw [hdeg_eq, D.h_pick] at hcanon
  omega

end PaperLib.AlgebraicGeometry
