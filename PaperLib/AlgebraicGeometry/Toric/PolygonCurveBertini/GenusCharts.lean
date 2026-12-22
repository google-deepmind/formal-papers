/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.AlgebraicGeometry.Toric.PolygonCurveBertini.CurvePlaces
public import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
public import TauCeti.FieldTheory.FunctionField.Differential.Comparison

import TauCeti.FieldTheory.FunctionField.Differential.Independence
import TauCeti.FieldTheory.FunctionField.Place.Degree

/-!
# Chart Embeddings, Smooth Places, and Differential Orders for Toric Curves

This module supplies the local chart and differential infrastructure used in
`PaperLib.AlgebraicGeometry.Toric.PolygonCurveBertini.Genus`:
- Unimodular ray-basis decompositions (`rayBasis_decomp`, `rayCoordEquiv_symm_one_zero`,
  `rayCoordEquiv_symm_zero_one`).
- Place valuation stability under bivariate polynomial evaluation (`valuation_aeval_sub_lt_one`),
  unit-order detection (`valuation_eq_one_of_sub_lt_one`), and finite-sum bounds
  (`valuation_sum_lt`) over an arbitrary base field `K`.
- Embedding of bivariate coordinate rings `ℂ[X₀, X₁] ⧸ (P)` into `F ≃ₐ[ℂ] Frac(ℂ[ℤ²] ⧸ (f))`
  (`bivPoly_quot_embed`) and shifted chart models (`exists_shifted_bivPoly`).
- Transcendence of nontrivial characters (`char_transcendental_of_ne_zero`) and nonvanishing of
  Euler derivatives (`eulerDeriv_ne_zero`).
- Universal logarithmic Kähler differential formulas (`kaehler_D_char_eq_det_smul`,
  `kaehler_D_rayBasisVec`) and Weil differential order evaluation (`weilDifferentialOrder_of_D_eq`).
- Unified smooth-point place construction on bivariate charts (`smooth_bivPoly_place`).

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

/-! ### 1. Ray-Basis Decomposition & Valuation Helpers -/

/-- Decomposition of any `m : Fin 2 → ℤ` in the unimodular ray basis `(D.rayBasisVec i, D.w i)`. -/
lemma rayBasis_decomp {S L : Finset (Fin 2 → ℤ)} (D : PlanarLatticePolygon S L) (i : Fin D.r)
    (m : Fin 2 → ℤ) :
    m = planarDot m (D.n i) • D.rayBasisVec i + finTwoDet m (D.rayBasisVec i) • D.w i := by
  apply (D.rayCoordEquiv i).injective
  rw [D.rayCoordEquiv_apply, map_add, map_zsmul, map_zsmul, D.rayCoordEquiv_apply,
    D.rayCoordEquiv_apply]
  have h1 : planarDot (D.rayBasisVec i) (D.n i) = 1 := D.planarDot_rayBasisVec_n i
  have h2 : planarDot (D.w i) (D.n i) = 0 := by
    rw [planarDot_comm, D.hn_def i, planarDot_planarPerp_self]
  have h4 : finTwoDet (D.w i) (D.rayBasisVec i) = 1 := D.finTwoDet_w_rayBasisVec i
  simp [h1, h2, h4]

/-- The first standard basis vector under `(D.rayCoordEquiv i).symm` is `D.rayBasisVec i`. -/
lemma rayCoordEquiv_symm_one_zero {S L : Finset (Fin 2 → ℤ)} (D : PlanarLatticePolygon S L)
    (i : Fin D.r) : (D.rayCoordEquiv i).symm (1, 0) = D.rayBasisVec i := by
  apply (D.rayCoordEquiv i).injective
  rw [(D.rayCoordEquiv i).apply_symm_apply, D.rayCoordEquiv_apply, D.planarDot_rayBasisVec_n i]
  simp

/-- The second standard basis vector under `(D.rayCoordEquiv i).symm` is `D.w i`. -/
lemma rayCoordEquiv_symm_zero_one {S L : Finset (Fin 2 → ℤ)} (D : PlanarLatticePolygon S L)
    (i : Fin D.r) : (D.rayCoordEquiv i).symm (0, 1) = D.w i := by
  apply (D.rayCoordEquiv i).injective
  rw [(D.rayCoordEquiv i).apply_symm_apply, D.rayCoordEquiv_apply, D.finTwoDet_w_rayBasisVec i,
    planarDot_comm, D.hn_def i, planarDot_planarPerp_self]

/-- Valuation stability under bivariate polynomial evaluation over an arbitrary base field `K`:
if `x, y ∈ P.integers` satisfy `v(x - a) < 1` and `v(y - b) < 1`, then
`q(x, y) ∈ P.integers` and `v(q(x, y) - q(a, b)) < 1` for every `q ∈ K[X₀, X₁]`. -/
lemma valuation_aeval_sub_lt_one {K F : Type*} [Field K] [Field F] [Algebra K F]
    (P : Place K F) {x y : F} {a b : K} (hx : x ∈ P.integers) (hy : y ∈ P.integers)
    (hvx : P.valuation (x - algebraMap K F a) < 1)
    (hvy : P.valuation (y - algebraMap K F b) < 1) (q : MvPolynomial (Fin 2) K) :
    aeval ![x, y] q ∈ P.integers ∧
      P.valuation (aeval ![x, y] q - algebraMap K F (aeval ![a, b] q)) < 1 := by
  have hint : ∀ p : MvPolynomial (Fin 2) K, aeval ![x, y] p ∈ P.integers := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r => rw [aeval_C]; exact P.algebraMap_mem_integers r
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | mul_X p₁ j h₁ =>
      rw [map_mul, aeval_X]
      fin_cases j
      · exact mul_mem h₁ hx
      · exact mul_mem h₁ hy
  refine ⟨hint q, ?_⟩
  induction q using MvPolynomial.induction_on with
  | C r =>
    simp only [aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_self, map_zero]
    exact zero_lt_one
  | add p₁ p₂ h₁ h₂ =>
    have hsub : aeval ![x, y] (p₁ + p₂) - algebraMap K F (aeval ![a, b] (p₁ + p₂)) =
        (aeval ![x, y] p₁ - algebraMap K F (aeval ![a, b] p₁)) +
          (aeval ![x, y] p₂ - algebraMap K F (aeval ![a, b] p₂)) := by
      simp only [map_add]; ring
    rw [hsub]
    exact (P.valuation.map_add _ _).trans_lt (max_lt h₁ h₂)
  | mul_X p₁ j h₁ =>
    have hstep (v_coord : F) (c_coord : K) (hv_int : v_coord ∈ P.integers)
        (hv_lt : P.valuation (v_coord - algebraMap K F c_coord) < 1) :
        P.valuation (aeval ![x, y] p₁ * v_coord -
          algebraMap K F (aeval ![a, b] p₁ * c_coord)) < 1 := by
      have hsub : aeval ![x, y] p₁ * v_coord -
          algebraMap K F (aeval ![a, b] p₁ * c_coord) =
          (aeval ![x, y] p₁ - algebraMap K F (aeval ![a, b] p₁)) * v_coord +
            algebraMap K F (aeval ![a, b] p₁) * (v_coord - algebraMap K F c_coord) := by
        rw [map_mul]; ring
      rw [hsub]
      have ht1 : P.valuation ((aeval ![x, y] p₁ - algebraMap K F (aeval ![a, b] p₁)) *
          v_coord) < 1 := by
        rw [map_mul]
        calc P.valuation (aeval ![x, y] p₁ - algebraMap K F (aeval ![a, b] p₁)) *
              P.valuation v_coord
            ≤ P.valuation (aeval ![x, y] p₁ - algebraMap K F (aeval ![a, b] p₁)) * 1 :=
              mul_le_mul_of_nonneg_left (P.mem_integers_iff.mp hv_int) zero_le
          _ < 1 := by simpa using h₁
      have ht2 : P.valuation (algebraMap K F (aeval ![a, b] p₁) *
          (v_coord - algebraMap K F c_coord)) < 1 := by
        rw [map_mul]
        calc P.valuation (algebraMap K F (aeval ![a, b] p₁)) *
              P.valuation (v_coord - algebraMap K F c_coord)
            ≤ 1 * P.valuation (v_coord - algebraMap K F c_coord) :=
              mul_le_mul_of_nonneg_right
                (P.mem_integers_iff.mp (P.algebraMap_mem_integers _)) zero_le
          _ < 1 := by simpa using hv_lt
      exact (P.valuation.map_add _ _).trans_lt (max_lt ht1 ht2)
    fin_cases j
    · simpa [map_mul, aeval_X] using hstep x a hx hvx
    · simpa [map_mul, aeval_X] using hstep y b hy hvy

/-- If `v(z - c) < 1` and `c ≠ 0` over an arbitrary base field `K`, then `v(z) = 1` and
`P.ord z = 0`. -/
lemma valuation_eq_one_of_sub_lt_one {K F : Type*} [Field K] [Field F] [Algebra K F]
    (P : Place K F) {z : F} {c : K} (hc : c ≠ 0)
    (hlt : P.valuation (z - algebraMap K F c) < 1) :
    P.valuation z = 1 ∧ P.ord z = 0 := by
  have hc1 : P.valuation (algebraMap K F c) = 1 :=
    P.valuation_eq_one_of_isAlgebraic (isAlgebraic_algebraMap c)
      ((map_ne_zero_iff (algebraMap K F) (algebraMap K F).injective).mpr hc)
  have hv1 : P.valuation z = 1 := by
    have hz : z = (z - algebraMap K F c) + algebraMap K F c := by ring
    rw [hz, P.valuation.map_add_eq_of_lt_right (by rwa [hc1]), hc1]
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hv1; exact zero_ne_one hv1
  have hord0 : P.ord z = 0 := by
    rw [P.ord_eq_iff_valuation_eq_exp_neg hz0]
    simpa using hv1
  exact ⟨hv1, hord0⟩

/-- Valuation of a finite sum is strictly bounded by `r > 0` whenever each summand is. -/
lemma valuation_sum_lt {ι K F : Type*} [Field K] [Field F] [Algebra K F] (P : Place K F)
    (s : Finset ι) (g : ι → F) {r : ℤᵐ⁰} (hr : 0 < r)
    (h : ∀ i ∈ s, P.valuation (g i) < r) : P.valuation (∑ i ∈ s, g i) < r :=
  P.valuation.map_sum_lt hr.ne' h

private lemma finset_sum_finsupp_apply {α ι β : Type*} [AddCommMonoid β]
    (s : Finset ι) (g : ι → α →₀ β) (x : α) :
    (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma char_ne_zero {F : Type*} [Field F] (χ : (Fin 2 → ℤ) → F)
    (hχ0 : χ 0 = 1) (hχ_add : ∀ a b, χ (a + b) = χ a * χ b) (m : Fin 2 → ℤ) : χ m ≠ 0 := by
  intro h0
  have h1 : χ m * χ (-m) = 1 := by rw [← hχ_add, add_neg_cancel, hχ0]
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

private lemma char_zsmul_eq_zpow {F : Type*} [Field F] (χ : (Fin 2 → ℤ) → F)
    (hχ0 : χ 0 = 1) (hχ_add : ∀ a b, χ (a + b) = χ a * χ b)
    (k : ℤ) (m : Fin 2 → ℤ) : χ (k • m) = (χ m) ^ k := by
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

/-! ### 2. Coordinate Ring Embeddings, Transcendence, and Euler Derivatives -/

/-- Given an irreducible Laurent polynomial `f`, a unimodular coordinate equivalence
`E : (Fin 2 → ℤ) ≃+ ℤ × ℤ`, and `P ∈ ℂ[X₀, X₁]` whose Laurent image equals `single s 1 * f`
and whose support touches both axes, `ℂ[X₀, X₁] ⧸ (P)` embeds into `F` with fraction field `F`. -/
lemma bivPoly_quot_embed {f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)}
    (hf_irr : Irreducible f)
    {F : Type*} [Field F] [Algebra ℂ F]
    (eF : F ≃ₐ[ℂ] FractionRing (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f}))
    (E : (Fin 2 → ℤ) ≃+ ℤ × ℤ) (P : MvPolynomial (Fin 2) ℂ) (s : Fin 2 → ℤ)
    (hψP : MvPolynomial.aeval
        ![AddMonoidAlgebra.single (E.symm (1, 0)) (1 : ℂ),
          AddMonoidAlgebra.single (E.symm (0, 1)) (1 : ℂ)] P =
        AddMonoidAlgebra.single s 1 * f)
    (hsupp0 : ∃ d ∈ P.support, d 0 = 0) (hsupp1 : ∃ d ∈ P.support, d 1 = 0) :
    let χ : (Fin 2 → ℤ) → F := fun m ↦ eF.symm (algebraMap _ _
      (Ideal.Quotient.mk (Ideal.span {f}) (AddMonoidAlgebra.single m 1)))
    ∃ ι : (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {P}) →ₐ[ℂ] F,
      (∀ q : MvPolynomial (Fin 2) ℂ,
        ι (Ideal.Quotient.mk (Ideal.span {P}) q) =
          aeval ![χ (E.symm (1, 0)), χ (E.symm (0, 1))] q) ∧
      Function.Injective ι ∧
      ∀ z : F, ∃ (r s : MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {P}),
        s ≠ 0 ∧ z = ι r / ι s := by
  have _ : (Ideal.span {f}).IsPrime := isPrime_span_laurent_of_irreducible hf_irr
  intro χ
  let e₀ : Fin 2 → ℤ := E.symm (1, 0)
  let e₁ : Fin 2 → ℤ := E.symm (0, 1)
  let ψ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin 2 → ℤ) :=
    aeval ![AddMonoidAlgebra.single e₀ (1 : ℂ), AddMonoidAlgebra.single e₁ (1 : ℂ)]
  let toF : AddMonoidAlgebra ℂ (Fin 2 → ℤ) →ₐ[ℂ] F :=
    eF.symm.toAlgHom.comp ((IsScalarTower.toAlgHom ℂ
      (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f}) _).comp
      (Ideal.Quotient.mkₐ ℂ (Ideal.span {f})))
  have hcomp_toF : toF.comp ψ = aeval ![χ e₀, χ e₁] := by
    apply MvPolynomial.algHom_ext; intro j; fin_cases j <;> simp [toF, ψ, χ]
  have hP0 : aeval ![χ e₀, χ e₁] P = 0 := by
    rw [← AlgHom.congr_fun hcomp_toF P, AlgHom.comp_apply, hψP, map_mul]
    have hf0 : toF f = 0 := by
      change eF.symm (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {f}) f)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero, map_zero]
    rw [hf0, mul_zero]
  let ι : (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {P}) →ₐ[ℂ] F :=
    Ideal.Quotient.liftₐ (Ideal.span {P}) (aeval ![χ e₀, χ e₁]) fun q hq ↦ by
      rw [Ideal.mem_span_singleton] at hq
      obtain ⟨r, rfl⟩ := hq
      rw [map_mul, hP0, zero_mul]
  have hψ_mon (d : Fin 2 →₀ ℕ) (a : ℂ) :
      ψ (monomial d a) = AddMonoidAlgebra.single (E.symm (d 0, d 1)) a := by
    rw [monomial_eq, map_mul, aeval_C, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [map_mul, map_pow, ψ, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, AddMonoidAlgebra.single_pow, one_pow,
      AddMonoidAlgebra.single_mul_single, mul_one, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, AddMonoidAlgebra.smul_single, smul_eq_mul]
    congr 1
    apply E.injective
    rw [map_add, map_nsmul, map_nsmul, E.apply_symm_apply, E.apply_symm_apply,
      E.apply_symm_apply]
    simp
  have hψ_coeff (q : MvPolynomial (Fin 2) ℂ) (m : Fin 2 → ℤ) :
      (ψ q).coeff m =
        if 0 ≤ (E m).1 ∧ 0 ≤ (E m).2 then
          q.coeff (Finsupp.single 0 (E m).1.toNat + Finsupp.single 1 (E m).2.toNat)
        else 0 := by
    conv_lhs => rw [q.as_sum]
    rw [map_sum, AddMonoidAlgebra.coeff_sum, finset_sum_finsupp_apply]
    have hterm (d : Fin 2 →₀ ℕ) :
        (ψ (monomial d (q.coeff d))).coeff m =
          if E.symm (d 0, d 1) = m then q.coeff d else 0 := by
      rw [hψ_mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl
    simp_rw [hterm]
    split_ifs with hnn
    · let d₀ : Fin 2 →₀ ℕ := Finsupp.single 0 (E m).1.toNat + Finsupp.single 1 (E m).2.toNat
      have hd₀_eq : E.symm (d₀ 0, d₀ 1) = m := by
        apply E.injective
        simp [d₀, Int.toNat_of_nonneg hnn.1, Int.toNat_of_nonneg hnn.2]
      have hd_iff (d : Fin 2 →₀ ℕ) : E.symm (d 0, d 1) = m ↔ d = d₀ := by
        constructor
        · intro h
          have hE := congrArg E h
          rw [E.apply_symm_apply] at hE
          ext j; fin_cases j
          · have h0 : (d 0 : ℤ) = (E m).1 := congrArg Prod.fst hE
            simp [d₀]; omega
          · have h1 : (d 1 : ℤ) = (E m).2 := congrArg Prod.snd hE
            simp [d₀]; omega
        · rintro rfl; exact hd₀_eq
      simp_rw [hd_iff]
      change _ = q.coeff d₀
      by_cases hmem : d₀ ∈ q.support
      · rw [Finset.sum_eq_single d₀]
        · simp
        · intro d _ hne; simp [hne]
        · intro h; exact absurd hmem h
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        exact Finset.sum_eq_zero fun d hd ↦ by simp [show d ≠ d₀ from fun h ↦ hmem (h ▸ hd)]
    · refine Finset.sum_eq_zero fun d _ ↦ ?_
      split_ifs with heq
      · exfalso; apply hnn
        have hE := congrArg E heq
        rw [E.apply_symm_apply] at hE
        exact ⟨(congrArg Prod.fst hE).symm ▸ Nat.cast_nonneg _,
          (congrArg Prod.snd hE).symm ▸ Nat.cast_nonneg _⟩
      · rfl
  have hψ_support_nn (q : MvPolynomial (Fin 2) ℂ) {m : Fin 2 → ℤ} (hm : m ∈ (ψ q).coeff.support) :
      0 ≤ (E m).1 ∧ 0 ≤ (E m).2 := by
    by_contra h
    have h0 := hψ_coeff q m
    simp only [h, ↓reduceIte] at h0
    exact (Finsupp.mem_support_iff.mp hm) h0
  have hψ_surj_of_nn (h : AddMonoidAlgebra ℂ (Fin 2 → ℤ))
      (hnn : ∀ m ∈ h.coeff.support, 0 ≤ (E m).1 ∧ 0 ≤ (E m).2) :
      ∃ q : MvPolynomial (Fin 2) ℂ, ψ q = h := by
    refine ⟨∑ m ∈ h.coeff.support,
      monomial (Finsupp.single 0 (E m).1.toNat + Finsupp.single 1 (E m).2.toNat) (h.coeff m), ?_⟩
    apply AddMonoidAlgebra.coeff_injective
    ext m
    rw [map_sum, AddMonoidAlgebra.coeff_sum, finset_sum_finsupp_apply]
    have hterm (a : Fin 2 → ℤ) (ha : a ∈ h.coeff.support) :
        (ψ (monomial (Finsupp.single 0 (E a).1.toNat + Finsupp.single 1 (E a).2.toNat)
          (h.coeff a))).coeff m = if a = m then h.coeff a else 0 := by
      rw [hψ_mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      have ha_eq : E.symm ((Finsupp.single 0 (E a).1.toNat +
          Finsupp.single 1 (E a).2.toNat : Fin 2 →₀ ℕ) 0,
          (Finsupp.single 0 (E a).1.toNat +
          Finsupp.single 1 (E a).2.toNat : Fin 2 →₀ ℕ) 1) = a := by
        apply E.injective
        simp [Int.toNat_of_nonneg (hnn a ha).1, Int.toNat_of_nonneg (hnn a ha).2]
      rw [ha_eq]
      exact if_congr eq_comm rfl rfl
    rw [Finset.sum_congr rfl fun a ha ↦ hterm a ha]
    by_cases hm : m ∈ h.coeff.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro a _ hne; simp [hne]
      · intro hn; exact absurd hm hn
    · rw [Finsupp.notMem_support_iff.mp hm]
      exact Finset.sum_eq_zero fun a ha ↦ by simp [show a ≠ m from fun h0 ↦ hm (h0 ▸ ha)]
  have hψ_inj : Function.Injective ψ := by
    intro q₁ q₂ hq
    ext d
    have := congrArg (fun g : AddMonoidAlgebra ℂ (Fin 2 → ℤ) ↦ g.coeff (E.symm (d 0, d 1))) hq
    rw [hψ_coeff, hψ_coeff] at this
    have hnn : 0 ≤ (E (E.symm (d 0, d 1))).1 ∧ 0 ≤ (E (E.symm (d 0, d 1))).2 := by simp
    simp only [hnn] at this
    have hd_eq : Finsupp.single 0 (E (E.symm (d 0, d 1))).1.toNat +
        Finsupp.single 1 (E (E.symm (d 0, d 1))).2.toNat = d := by
      ext j; fin_cases j <;> simp
    rwa [hd_eq] at this
  have hψP_mem_of_P (d : Fin 2 →₀ ℕ) (hd : d ∈ P.support) :
      E.symm (d 0, d 1) ∈ (ψ P).coeff.support := by
    rw [Finsupp.mem_support_iff, hψ_coeff]
    have hnn : 0 ≤ (E (E.symm (d 0, d 1))).1 ∧ 0 ≤ (E (E.symm (d 0, d 1))).2 := by simp
    simp only [hnn]
    have hd_eq : Finsupp.single 0 (E (E.symm (d 0, d 1))).1.toNat +
        Finsupp.single 1 (E (E.symm (d 0, d 1))).2.toNat = d := by
      ext j; fin_cases j <;> simp
    rw [hd_eq]; exact MvPolynomial.mem_support_iff.mp hd
  have hinj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have htoF0 : toF (ψ q) = 0 := by
      change (toF.comp ψ) q = 0; rw [hcomp_toF]; exact hx
    have hmk0 : Ideal.Quotient.mk (Ideal.span {f}) (ψ q) = 0 := by
      apply (IsFractionRing.injective (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f})
        (FractionRing (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f})))
      rw [map_zero]
      exact eF.symm.injective (by simpa [toF] using htoF0)
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)
    let h : AddMonoidAlgebra ℂ (Fin 2 → ℤ) := g * AddMonoidAlgebra.single (-s) 1
    have hψq_eq : ψ q = h * ψ P := by
      rw [hψP, hg]
      have h1 : AddMonoidAlgebra.single (-s) (1 : ℂ) * AddMonoidAlgebra.single s 1 = 1 := by
        rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]; rfl
      calc f * g = g * 1 * f := by ring
        _ = g * (AddMonoidAlgebra.single (-s) 1 * AddMonoidAlgebra.single s 1) * f := by rw [h1]
        _ = h * (AddMonoidAlgebra.single s 1 * f) := by dsimp [h]; ring
    have hcoord_nn (φ : (Fin 2 → ℤ) →+ ℤ) (hP0 : ∃ m₀ ∈ (ψ P).coeff.support, φ m₀ = 0)
        (hq_nn : ∀ m ∈ (ψ q).coeff.support, 0 ≤ φ m) :
        ∀ m ∈ h.coeff.support, 0 ≤ φ m := by
      by_contra hneg
      push Not at hneg
      obtain ⟨m_bad, hm_bad, hlt⟩ := hneg
      obtain ⟨m₀, hm₀, hm₀0⟩ := hP0
      have hh0 : h ≠ 0 := fun h0 ↦ (Finsupp.mem_support_iff.mp hm_bad) (by simp [h0])
      have hP0' : ψ P ≠ 0 := fun h0 ↦ (Finsupp.mem_support_iff.mp hm₀) (by simp [h0])
      obtain ⟨_, _, np, nq, _, _, _, _, _, _, hnp_min, hnq_min, _, hmin_mem⟩ :=
        mul_hom_extremes_mem_support φ hh0 hP0'
      rw [← hψq_eq] at hmin_mem
      have h1 : φ np ≤ φ m_bad := hnp_min m_bad hm_bad
      have h2 : φ nq ≤ φ m₀ := hnq_min m₀ hm₀
      have h3 : 0 ≤ φ (np + nq) := hq_nn (np + nq) hmin_mem
      rw [map_add] at h3
      omega
    have hh_nn : ∀ m ∈ h.coeff.support, 0 ≤ (E m).1 ∧ 0 ≤ (E m).2 := by
      obtain ⟨d₀, hd₀, hd₀0⟩ := hsupp0
      obtain ⟨d₁, hd₁, hd₁1⟩ := hsupp1
      intro m hm
      refine ⟨hcoord_nn ((AddMonoidHom.fst ℤ ℤ).comp E.toAddMonoidHom)
          ⟨E.symm (d₀ 0, d₀ 1), hψP_mem_of_P d₀ hd₀, by simp [hd₀0]⟩
          (fun m' hm' ↦ (hψ_support_nn q hm').1) m hm,
        hcoord_nn ((AddMonoidHom.snd ℤ ℤ).comp E.toAddMonoidHom)
          ⟨E.symm (d₁ 0, d₁ 1), hψP_mem_of_P d₁ hd₁, by simp [hd₁1]⟩
          (fun m' hm' ↦ (hψ_support_nn q hm').2) m hm⟩
    obtain ⟨q', hq'⟩ := hψ_surj_of_nn h hh_nn
    refine ⟨q', hψ_inj ?_⟩
    rw [map_mul, hq', mul_comm, hψq_eq]
  refine ⟨ι, fun _ ↦ rfl, hinj, fun z ↦ ?_⟩
  obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.surj
    (nonZeroDivisors (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f})) (eF z)
  obtain ⟨pa, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨pb, hpb⟩ := Ideal.Quotient.mk_surjective b.val
  let N : ℕ :=
    max (pa.coeff.support.sup fun m ↦ max (-(E m).1).toNat (-(E m).2).toNat)
      (pb.coeff.support.sup fun m ↦ max (-(E m).1).toNat (-(E m).2).toNat)
  let shift : Fin 2 → ℤ := E.symm ((N : ℤ), (N : ℤ))
  have hshift_nn (p : AddMonoidAlgebra ℂ (Fin 2 → ℤ))
      (hN : ∀ m ∈ p.coeff.support, (-(E m).1).toNat ≤ N ∧ (-(E m).2).toNat ≤ N) :
      ∀ m ∈ (AddMonoidAlgebra.single shift (1 : ℂ) * p).coeff.support,
        0 ≤ (E m).1 ∧ 0 ≤ (E m).2 := by
    intro m hm
    have hcoeff : (AddMonoidAlgebra.single shift (1 : ℂ) * p).coeff m = p.coeff (m - shift) := by
      rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (by simp), Finsupp.sum]
      by_cases hm' : m - shift ∈ p.coeff.support
      · rw [Finset.sum_eq_single (m - shift)]
        · simp
        · intro b _ hne
          simp [show shift + b ≠ m from fun h ↦ hne (by rw [← h]; abel)]
        · intro hn; exact absurd hm' hn
      · rw [Finsupp.notMem_support_iff.mp hm']
        exact Finset.sum_eq_zero fun b hb ↦ by
          simp [show shift + b ≠ m from fun h ↦ hm' (by
            have : m - shift = b := by rw [← h]; abel
            rwa [this])]
    have hm' : m - shift ∈ p.coeff.support := by
      rw [Finsupp.mem_support_iff, ← hcoeff]
      exact Finsupp.mem_support_iff.mp hm
    have ⟨h1, h2⟩ := hN (m - shift) hm'
    have hEsub : E (m - shift) = ((E m).1 - N, (E m).2 - N) := by
      rw [map_sub, E.apply_symm_apply]; rfl
    rw [hEsub] at h1 h2
    dsimp only at h1 h2
    omega
  obtain ⟨qa, hqa⟩ := hψ_surj_of_nn (AddMonoidAlgebra.single shift 1 * pa)
    (hshift_nn pa fun m hm ↦ by
      have hle := Finset.le_sup (f := fun m' ↦ max (-(E m').1).toNat (-(E m').2).toNat) hm
      exact ⟨(le_max_left _ _).trans (hle.trans (le_max_left _ _)),
        (le_max_right _ _).trans (hle.trans (le_max_left _ _))⟩)
  obtain ⟨qb, hqb⟩ := hψ_surj_of_nn (AddMonoidAlgebra.single shift 1 * pb)
    (hshift_nn pb fun m hm ↦ by
      have hle := Finset.le_sup (f := fun m' ↦ max (-(E m').1).toNat (-(E m').2).toNat) hm
      exact ⟨(le_max_left _ _).trans (hle.trans (le_max_right _ _)),
        (le_max_right _ _).trans (hle.trans (le_max_right _ _))⟩)
  have hχ_ne (m : Fin 2 → ℤ) : toF (AddMonoidAlgebra.single m 1) ≠ 0 := by
    intro h0
    have h1 : toF (AddMonoidAlgebra.single m 1 * AddMonoidAlgebra.single (-m) 1) = 1 := by
      rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
      exact map_one toF
    rw [map_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hι_qb_ne : ι (Ideal.Quotient.mk _ qb) ≠ 0 := by
    have hval : ι (Ideal.Quotient.mk _ qb) = toF (AddMonoidAlgebra.single shift 1) * toF pb := by
      change aeval ![χ e₀, χ e₁] qb = _
      rw [← AlgHom.congr_fun hcomp_toF qb, AlgHom.comp_apply, hqb, map_mul]
    rw [hval]
    have htoF_pb : toF pb ≠ 0 := by
      intro h0
      have hb0 : b.val = 0 := by
        rw [← hpb]
        apply IsFractionRing.injective (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f})
          (FractionRing (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f}))
        rw [map_zero]
        exact eF.symm.injective (by simpa [toF] using h0)
      exact nonZeroDivisors.ne_zero b.property hb0
    exact mul_ne_zero (hχ_ne shift) htoF_pb
  refine ⟨Ideal.Quotient.mk _ qa, Ideal.Quotient.mk _ qb,
    fun h0 ↦ hι_qb_ne (by rw [h0, map_zero]), ?_⟩
  have hqa_val : ι (Ideal.Quotient.mk _ qa) = toF (AddMonoidAlgebra.single shift 1) * toF pa := by
    change aeval ![χ e₀, χ e₁] qa = _
    rw [← AlgHom.congr_fun hcomp_toF qa, AlgHom.comp_apply, hqa, map_mul]
  have hqb_val : ι (Ideal.Quotient.mk _ qb) = toF (AddMonoidAlgebra.single shift 1) * toF pb := by
    change aeval ![χ e₀, χ e₁] qb = _
    rw [← AlgHom.congr_fun hcomp_toF qb, AlgHom.comp_apply, hqb, map_mul]
  have hmul : z * toF pb = toF pa := by
    have := congrArg eF.symm hz
    rw [map_mul, eF.symm_apply_apply] at this
    simpa [toF, ← hpb] using this
  rw [eq_div_iff hι_qb_ne, hqa_val, hqb_val]
  linear_combination toF (AddMonoidAlgebra.single shift 1) * hmul

/-- Every nontrivial character `χ v` (`v ≠ 0`) is transcendental over `ℂ`. -/
lemma char_transcendental_of_ne_zero {S L : Finset (Fin 2 → ℤ)}
    (D : PlanarLatticePolygon S L) {c : L → ℂ} (hc_vert : ∀ i : Fin D.r, c ⟨D.z i, D.hz_mem i⟩ ≠ 0)
    {f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)}
    (hf : f = ∑ m : L, AddMonoidAlgebra.single m.val (c m))
    (hf_irr : Irreducible f)
    {F : Type*} [Field F] [Algebra ℂ F]
    (eF : F ≃ₐ[ℂ] FractionRing (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f}))
    {v : Fin 2 → ℤ} (hv : v ≠ 0) :
    Transcendental ℂ (eF.symm (algebraMap _ _
      (Ideal.Quotient.mk (Ideal.span {f}) (AddMonoidAlgebra.single v 1)))) := by
  have _ : (Ideal.span {f}).IsPrime := isPrime_span_laurent_of_irreducible hf_irr
  intro halg
  obtain ⟨P, hP_ne, hP0⟩ := halg
  let g : AddMonoidAlgebra ℂ (Fin 2 → ℤ) :=
    ∑ k ∈ P.support, AddMonoidAlgebra.single ((k : ℤ) • v) (P.coeff k)
  have hg_ne : g ≠ 0 := by
    obtain ⟨k, hk⟩ := Polynomial.support_nonempty.mpr hP_ne
    intro h0
    have hc := congrArg (fun a : AddMonoidAlgebra ℂ (Fin 2 → ℤ) ↦ a.coeff ((k : ℤ) • v)) h0
    rw [AddMonoidAlgebra.coeff_zero, zero_apply, AddMonoidAlgebra.coeff_sum,
      finset_sum_finsupp_apply] at hc
    rw [Finset.sum_eq_single k] at hc
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hc
      exact (Polynomial.mem_support_iff.mp hk) hc
    · intro k' _ hne
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
      intro heq
      have hsub : ((k' : ℤ) - (k : ℤ)) • v = 0 := by rw [sub_smul, heq, sub_self]
      have h0' : (k' : ℤ) - (k : ℤ) = 0 := by
        by_contra hnz
        apply hv; ext j
        have := congrArg (fun w : Fin 2 → ℤ ↦ w j) hsub
        exact (mul_eq_zero.mp this).resolve_left hnz
      exact hne (by omega)
    · intro h; exact absurd hk h
  have hfdvd : f ∣ g := by
    let toF : AddMonoidAlgebra ℂ (Fin 2 → ℤ) →ₐ[ℂ] F :=
      eF.symm.toAlgHom.comp ((IsScalarTower.toAlgHom ℂ
        (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f}) _).comp
        (Ideal.Quotient.mkₐ ℂ (Ideal.span {f})))
    have htoF : toF g = 0 := by
      have hpow (k : ℕ) :
          toF (AddMonoidAlgebra.single ((k : ℤ) • v) (P.coeff k)) =
            algebraMap ℂ F (P.coeff k) * (toF (AddMonoidAlgebra.single v 1)) ^ k := by
        have h1 : AddMonoidAlgebra.single ((k : ℤ) • v) (P.coeff k) =
            P.coeff k • (AddMonoidAlgebra.single v (1 : ℂ)) ^ k := by
          rw [AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.smul_single, smul_eq_mul,
            mul_one, natCast_zsmul]
        rw [h1, map_smul, map_pow, Algebra.smul_def]
      have hsum : toF g = Polynomial.aeval (toF (AddMonoidAlgebra.single v 1)) P := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
        simp only [g, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ hpow k
      rw [hsum]; exact hP0
    have hmk0 : Ideal.Quotient.mk (Ideal.span {f}) g = 0 := by
      apply IsFractionRing.injective (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f})
        (FractionRing (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f}))
      rw [map_zero]
      exact eF.symm.injective (by rw [map_zero]; exact htoF)
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)
  have hline : ∀ m ∈ g.coeff.support, planarDot m (planarPerp v) = 0 := by
    intro m hm
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sum, finset_sum_finsupp_apply] at hm
    obtain ⟨k, _, hmk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hmk
    split_ifs at hmk with heq
    · rw [heq, planarDot_smul_left, planarDot_comm, planarDot_planarPerp_self, mul_zero]
    · exact absurd rfl hmk
  rw [hf] at hfdvd
  exact not_dvd_of_support_on_line D hc_vert hv hg_ne hline hfdvd

/-- Both Euler derivatives `D₀ f` and `D₁ f` are nonzero in `F`. -/
lemma eulerDeriv_ne_zero {S L : Finset (Fin 2 → ℤ)}
    (D : PlanarLatticePolygon S L) {c : L → ℂ} (hc_vert : ∀ i : Fin D.r, c ⟨D.z i, D.hz_mem i⟩ ≠ 0)
    {f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)}
    (hf : f = ∑ m : L, AddMonoidAlgebra.single m.val (c m))
    (hf_irr : Irreducible f)
    {F : Type*} [Field F] [Algebra ℂ F]
    (eF : F ≃ₐ[ℂ] FractionRing (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f}))
    (j : Fin 2) :
    let χ : (Fin 2 → ℤ) → F := fun m ↦ eF.symm (algebraMap _ _
      (Ideal.Quotient.mk (Ideal.span {f}) (AddMonoidAlgebra.single m 1)))
    (∑ m : L, (c m * (m.val j : ℂ)) • χ m.val) ≠ 0 := by
  have _ : (Ideal.span {f}).IsPrime := isPrime_span_laurent_of_irreducible hf_irr
  intro χ h0
  let df : AddMonoidAlgebra ℂ (Fin 2 → ℤ) :=
    ∑ m : L, AddMonoidAlgebra.single m.val (c m * (m.val j : ℂ))
  let toF : AddMonoidAlgebra ℂ (Fin 2 → ℤ) →ₐ[ℂ] F :=
    eF.symm.toAlgHom.comp ((IsScalarTower.toAlgHom ℂ
      (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f}) _).comp
      (Ideal.Quotient.mkₐ ℂ (Ideal.span {f})))
  have hmk0 : Ideal.Quotient.mk (Ideal.span {f}) df = 0 := by
    apply IsFractionRing.injective (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f})
      (FractionRing (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f}))
    rw [map_zero]
    apply eF.symm.injective
    rw [map_zero]
    have hsum : toF df = ∑ m : L, (c m * (m.val j : ℂ)) • χ m.val := by
      simp only [df, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have h1 : AddMonoidAlgebra.single m.val (c m * (m.val j : ℂ)) =
          (c m * (m.val j : ℂ)) • AddMonoidAlgebra.single m.val (1 : ℂ) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [h1, map_smul]; rfl
    exact hsum.trans h0
  have hdvd : (∑ m : L, AddMonoidAlgebra.single m.val (c m)) ∣ df :=
    hf ▸ Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)
  have hcf (g_val : L → ℂ) (m : Fin 2 → ℤ) :
      (∑ a : L, AddMonoidAlgebra.single a.val (g_val a)).coeff m =
        if h : m ∈ L then g_val ⟨m, h⟩ else 0 := by
    rw [AddMonoidAlgebra.coeff_sum, finset_sum_finsupp_apply]
    split_ifs with hL
    · rw [Finset.sum_eq_single (⟨m, hL⟩ : L)]
      · simp [AddMonoidAlgebra.coeff_single]
      · intro a _ hne
        simp [AddMonoidAlgebra.coeff_single, show a.val ≠ m from fun h ↦ hne (Subtype.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact Finset.sum_eq_zero fun a _ ↦ by
        simp [AddMonoidAlgebra.coeff_single, show a.val ≠ m from fun h ↦ hL (h ▸ a.property)]
  have hsupp_sub :
      df.coeff.support ⊆ (∑ m : L, AddMonoidAlgebra.single m.val (c m)).coeff.support := by
    intro m hm
    rw [Finsupp.mem_support_iff, hcf] at hm ⊢
    split_ifs at hm ⊢ with hL
    · exact left_ne_zero_of_mul hm
    · exact hm
  obtain ⟨a, ha⟩ := eq_smul_of_dvd_of_support_subset D hc_vert hdvd hsupp_sub
  have hconst (i : Fin D.r) : (D.z i j : ℂ) = a := by
    have hcoeff := congrArg (fun g : AddMonoidAlgebra ℂ (Fin 2 → ℤ) ↦ g.coeff (D.z i)) ha
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hcf, hcf] at hcoeff
    simp only [D.hz_mem i, ↓reduceDIte] at hcoeff
    exact mul_left_cancel₀ (hc_vert i) (hcoeff.trans (mul_comm _ _))
  let i₀ : Fin D.r := ⟨0, by have := D.hr; omega⟩
  let j₀ : Fin D.r := (finRotate D.r).symm i₀
  let k₀ : Fin D.r := finRotate D.r i₀
  have hEq1 : D.z k₀ j = D.z i₀ j := Int.cast_injective ((hconst k₀).trans (hconst i₀).symm)
  have hEq2 : D.z j₀ j = D.z i₀ j := Int.cast_injective ((hconst j₀).trans (hconst i₀).symm)
  have hdet0 : finTwoDet (D.z k₀ - D.z i₀) (D.z j₀ - D.z i₀) = 0 := by
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, finTwoDet_apply, Pi.sub_apply] at hEq1 hEq2 ⊢ <;>
      rw [hEq1, hEq2] <;> ring
  have h1 : D.z k₀ - D.z i₀ = (D.ℓ i₀ : ℤ) • D.w i₀ := D.hzw i₀
  have h2 : D.z j₀ - D.z i₀ = -((D.ℓ j₀ : ℤ) • D.w j₀) := by
    have := D.hzw j₀
    rw [(finRotate D.r).apply_symm_apply i₀] at this
    ext c; have hc := congrArg (fun q : Fin 2 → ℤ ↦ q c) this
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hc ⊢
    linarith
  rw [h1, h2, finTwoDet_neg_right, finTwoDet_smul_left, finTwoDet_smul_right] at hdet0
  have hdet_w : finTwoDet (D.w i₀) (D.w j₀) = -finTwoDet (D.n j₀) (D.n i₀) := by
    simp only [finTwoDet_apply, D.hn_def j₀, D.hn_def i₀, planarPerp_zero_coord,
      planarPerp_one_coord]; ring
  rw [hdet_w] at hdet0
  have hpos1 : (0 : ℤ) < D.ℓ i₀ := Int.natCast_pos.mpr (D.hℓ_pos i₀)
  have hpos2 : (0 : ℤ) < D.ℓ j₀ := Int.natCast_pos.mpr (D.hℓ_pos j₀)
  have hpos3 : 0 < finTwoDet (D.n j₀) (D.n i₀) := D.h_det_pos i₀
  have hprod : 0 < (D.ℓ i₀ : ℤ) * ((D.ℓ j₀ : ℤ) * finTwoDet (D.n j₀) (D.n i₀)) :=
    mul_pos hpos1 (mul_pos hpos2 hpos3)
  have heq0 : (D.ℓ i₀ : ℤ) * ((D.ℓ j₀ : ℤ) * finTwoDet (D.n j₀) (D.n i₀)) = 0 := by
    linear_combination hdet0
  omega

/-! ### 3. Kähler Differential Formulas & Weil Differential Orders -/

/-- Universal Kähler differential formula on `F`: if `ω₀ = D₁ f⁻¹ • (x⁻¹ • dx)`, then
`D ℂ F (χ v) = (χ v * ∑ m, (c m * det(v, m)) • χ m) • ω₀` for every `v : Fin 2 → ℤ`. -/
lemma kaehler_D_char_eq_det_smul {L : Finset (Fin 2 → ℤ)} {c : L → ℂ}
    {F : Type*} [Field F] [Algebra ℂ F] (χ : (Fin 2 → ℤ) → F)
    (hχ0 : χ 0 = 1) (hχ_add : ∀ a b, χ (a + b) = χ a * χ b)
    (hf0 : ∑ m : L, c m • χ m.val = 0)
    (hD1_ne : (∑ m : L, (c m * (m.val 1 : ℂ)) • χ m.val) ≠ 0) (v : Fin 2 → ℤ) :
    let x := χ ![1, 0]
    let D₁f := ∑ m : L, (c m * (m.val 1 : ℂ)) • χ m.val
    let ω₀ : Ω[F⁄ℂ] := D₁f⁻¹ • (x⁻¹ • KaehlerDifferential.D ℂ F x)
    KaehlerDifferential.D ℂ F (χ v) =
      (χ v * ∑ m : L, (c m * ((finTwoDet v m.val : ℤ) : ℂ)) • χ m.val) • ω₀ := by
  intro x D₁f ω₀
  let y := χ ![0, 1]
  have hχ_ne := char_ne_zero χ hχ0 hχ_add
  have hχ_zsmul := char_zsmul_eq_zpow χ hχ0 hχ_add
  have hχ_xy (m : Fin 2 → ℤ) : χ m = x ^ (m 0) * y ^ (m 1) := by
    have hm : m = m 0 • ![1, 0] + m 1 • ![0, 1] := by ext j; fin_cases j <;> simp
    conv_lhs => rw [hm]
    rw [hχ_add, hχ_zsmul, hχ_zsmul]
  let δx : Ω[F⁄ℂ] := x⁻¹ • KaehlerDifferential.D ℂ F x
  let δy : Ω[F⁄ℂ] := y⁻¹ • KaehlerDifferential.D ℂ F y
  have hD_χ (m : Fin 2 → ℤ) :
      KaehlerDifferential.D ℂ F (χ m) =
        (χ m * algebraMap ℂ F (m 0 : ℂ)) • δx + (χ m * algebraMap ℂ F (m 1 : ℂ)) • δy := by
    rw [hχ_xy m, Derivation.leibniz, kaehler_D_zpow (hχ_ne ![1, 0]),
      kaehler_D_zpow (hχ_ne ![0, 1]), smul_smul, smul_smul]
    have hx_id : y ^ (m 1) * ((m 0 : ℂ) • x ^ (m 0 - 1)) =
        (x ^ (m 0) * y ^ (m 1) * algebraMap ℂ F (m 0 : ℂ)) * x⁻¹ := by
      rw [Algebra.smul_def, zpow_sub₀ (hχ_ne ![1, 0]), zpow_one]; ring
    have hy_id : x ^ (m 0) * ((m 1 : ℂ) • y ^ (m 1 - 1)) =
        (x ^ (m 0) * y ^ (m 1) * algebraMap ℂ F (m 1 : ℂ)) * y⁻¹ := by
      rw [Algebra.smul_def, zpow_sub₀ (hχ_ne ![0, 1]), zpow_one]; ring
    rw [hx_id, hy_id, mul_smul (x ^ (m 0) * y ^ (m 1) * algebraMap ℂ F (m 0 : ℂ)) x⁻¹,
      mul_smul (x ^ (m 0) * y ^ (m 1) * algebraMap ℂ F (m 1 : ℂ)) y⁻¹, add_comm]
  let D₀f : F := ∑ m : L, (c m * (m.val 0 : ℂ)) • χ m.val
  have hrel : D₀f • δx + D₁f • δy = 0 := by
    have hDf := congrArg (KaehlerDifferential.D ℂ F) hf0
    rw [map_zero, map_sum] at hDf
    have hterm (m : L) :
        KaehlerDifferential.D ℂ F (c m • χ m.val) =
          ((c m * (m.val 0 : ℂ)) • χ m.val) • δx + ((c m * (m.val 1 : ℂ)) • χ m.val) • δy := by
      rw [Algebra.smul_def, Derivation.leibniz, Derivation.map_algebraMap, smul_zero,
        add_zero, hD_χ m.val, smul_add,
        smul_smul (algebraMap ℂ F (c m)) (χ m.val * algebraMap ℂ F (m.val 0 : ℂ)) δx,
        smul_smul (algebraMap ℂ F (c m)) (χ m.val * algebraMap ℂ F (m.val 1 : ℂ)) δy]
      congr 1
      · congr 1; simp only [Algebra.smul_def, map_mul]; ring
      · congr 1; simp only [Algebra.smul_def, map_mul]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul] at hDf
    exact hDf
  have hδx : δx = D₁f • ω₀ := by
    dsimp only [ω₀]; rw [smul_smul, mul_inv_cancel₀ hD1_ne, one_smul]
  have hδy : δy = (-D₀f) • ω₀ := by
    have h1 : D₁f • δy = (-(D₀f * D₁f)) • ω₀ := by
      have := eq_neg_of_add_eq_zero_right hrel
      rw [this, hδx, smul_smul, neg_smul]
    have h2 := congrArg (D₁f⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hD1_ne, one_smul, smul_smul] at h2
    rw [h2]; congr 1
    rw [mul_neg, ← mul_assoc, mul_comm D₁f⁻¹ D₀f, mul_assoc, inv_mul_cancel₀ hD1_ne, mul_one]
  rw [hD_χ v, hδx, hδy, smul_smul (χ v * algebraMap ℂ F (v 0)) D₁f ω₀,
    smul_smul (χ v * algebraMap ℂ F (v 1)) (-D₀f) ω₀, ← add_smul]
  congr 1
  dsimp only [D₀f, D₁f]
  rw [mul_neg, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [finTwoDet_apply, Int.cast_sub, Int.cast_mul, Algebra.smul_def, map_mul, map_sub]
  ring

/-- On each ray `i`, `D ℂ F (χ (D.rayBasisVec i))` equals
`-(χ (D.rayBasisVec i) * χ (D.z i) * χ (D.w i)^(1 - B_i) * (∂₁ P_i)(X₀, X₁)) • ω₀`. -/
lemma kaehler_D_rayBasisVec {S L : Finset (Fin 2 → ℤ)}
    (D : PlanarLatticePolygon S L) {c : L → ℂ} {F : Type*} [Field F] [Algebra ℂ F]
    (χ : (Fin 2 → ℤ) → F) (hχ0 : χ 0 = 1) (hχ_add : ∀ a b, χ (a + b) = χ a * χ b)
    (hf0 : ∑ m : L, c m • χ m.val = 0)
    (hD1_ne : (∑ m : L, (c m * (m.val 1 : ℂ)) • χ m.val) ≠ 0) (i : Fin D.r) :
    let x := χ ![1, 0]
    let D₁f := ∑ m : L, (c m * (m.val 1 : ℂ)) • χ m.val
    let ω₀ : Ω[F⁄ℂ] := D₁f⁻¹ • (x⁻¹ • KaehlerDifferential.D ℂ F x)
    KaehlerDifferential.D ℂ F (χ (D.rayBasisVec i)) =
      (-(χ (D.rayBasisVec i) * χ (D.z i) * χ (D.w i) ^ (1 - (rayChartShift D i : ℤ)) *
        aeval ![χ (D.rayBasisVec i), χ (D.w i)] (pderiv 1 (rayChartPoly D c i)))) • ω₀ := by
  intro x D₁f ω₀
  rw [kaehler_D_char_eq_det_smul χ hχ0 hχ_add hf0 hD1_ne (D.rayBasisVec i)]
  congr 1
  have hχ_ne := char_ne_zero χ hχ0 hχ_add
  have hχ_zsmul := char_zsmul_eq_zpow χ hχ0 hχ_add
  have hconst_sum :
      (∑ m : L, (c m * ((finTwoDet (D.rayBasisVec i) m.val : ℤ) : ℂ)) • χ m.val) =
        -(∑ m : L, (c m * ((finTwoDet (m.val - D.z i) (D.rayBasisVec i) +
          (rayChartShift D i : ℤ) : ℤ) : ℂ)) • χ m.val) := by
    let K : ℂ := ((finTwoDet (D.rayBasisVec i) (D.z i) + (rayChartShift D i : ℤ) : ℤ) : ℂ)
    have hK0 : K • (∑ m : L, c m • χ m.val) = 0 := by rw [hf0, smul_zero]
    rw [Finset.smul_sum] at hK0
    apply eq_neg_of_add_eq_zero_left
    rw [← Finset.sum_add_distrib]
    have heq : ∑ m : L, ((c m * ((finTwoDet (D.rayBasisVec i) m.val : ℤ) : ℂ)) • χ m.val +
        (c m * ((finTwoDet (m.val - D.z i) (D.rayBasisVec i) +
          (rayChartShift D i : ℤ) : ℤ) : ℂ)) • χ m.val) =
        ∑ m : L, K • (c m • χ m.val) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← add_smul, smul_smul]
      congr 1
      have hdet : finTwoDet (D.rayBasisVec i) m.val + finTwoDet (m.val - D.z i) (D.rayBasisVec i) =
          finTwoDet (D.rayBasisVec i) (D.z i) := by
        simp only [finTwoDet_apply, Pi.sub_apply]; ring
      dsimp only [K]
      have hdetC : ((finTwoDet (D.rayBasisVec i) m.val : ℤ) : ℂ) +
          ((finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ) : ℤ) : ℂ) =
          ((finTwoDet (D.rayBasisVec i) (D.z i) + (rayChartShift D i : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast (by linarith : finTwoDet (D.rayBasisVec i) m.val +
          (finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ)) =
          finTwoDet (D.rayBasisVec i) (D.z i) + (rayChartShift D i : ℤ))
      linear_combination c m * hdetC
    rw [heq, hK0]
  rw [hconst_sum, mul_neg, neg_inj, mul_assoc, mul_assoc]
  congr 1
  rw [rayChartPoly_def, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  set a := (planarDot (m.val - D.z i) (D.n i)).toNat
  set b := (finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ)).toNat
  have ha_nn : 0 ≤ planarDot (m.val - D.z i) (D.n i) := by
    rw [planarDot_sub_left, ← D.hmin_def i]; linarith [D.h_le_dot i m.val m.property]
  have hb_nn : 0 ≤ finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ) :=
    rayChartShift_add_nonneg D i m.property
  have hb_cast : ((finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ) : ℤ) : ℂ) =
      (b : ℂ) := by
    exact_mod_cast (Int.toNat_of_nonneg hb_nn).symm
  have hχm : χ m.val = χ (D.z i) * χ (D.rayBasisVec i) ^ a *
      χ (D.w i) ^ (finTwoDet (m.val - D.z i) (D.rayBasisVec i)) := by
    have hm_eq : m.val = D.z i +
        (planarDot (m.val - D.z i) (D.n i) • D.rayBasisVec i +
          finTwoDet (m.val - D.z i) (D.rayBasisVec i) • D.w i) := by
      rw [← rayBasis_decomp D i (m.val - D.z i)]; abel
    conv_lhs => rw [hm_eq]
    rw [hχ_add, hχ_add, hχ_zsmul, hχ_zsmul, ← Int.toNat_of_nonneg ha_nn, zpow_natCast, mul_assoc]
  have hpd_term :
      aeval ![χ (D.rayBasisVec i), χ (D.w i)]
          (pderiv 1 (C (c m) * X 0 ^ a * X 1 ^ b)) =
        algebraMap ℂ F (c m * (b : ℂ)) * χ (D.rayBasisVec i) ^ a *
          (if b = 0 then 0 else χ (D.w i) ^ (b - 1)) := by
    simp only [Derivation.leibniz, pderiv_C, pderiv_pow, pderiv_X, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero, mul_zero, add_zero, mul_one]
    cases b with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, smul_eq_mul, map_mul, map_pow,
        aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        map_natCast]
      ring
  rw [hpd_term, hb_cast]
  cases hb0 : b with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Algebra.smul_def, hχm]
    have hw_exp : χ (D.w i) ^ (1 - (rayChartShift D i : ℤ)) * χ (D.w i) ^ k =
        χ (D.w i) ^ (finTwoDet (m.val - D.z i) (D.rayBasisVec i)) := by
      rw [← zpow_natCast (χ (D.w i)) k, ← zpow_add₀ (hχ_ne (D.w i))]
      congr 1
      have : ((k + 1 : ℕ) : ℤ) =
          finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ) := by
        rw [← hb0]; exact Int.toNat_of_nonneg hb_nn
      push_cast at this; linarith
    calc algebraMap ℂ F (c m * ((k + 1 : ℕ) : ℂ)) *
          (χ (D.z i) * χ (D.rayBasisVec i) ^ a *
            χ (D.w i) ^ finTwoDet (m.val - D.z i) (D.rayBasisVec i))
        = algebraMap ℂ F (c m * ((k + 1 : ℕ) : ℂ)) *
          (χ (D.z i) * χ (D.rayBasisVec i) ^ a *
            (χ (D.w i) ^ (1 - (rayChartShift D i : ℤ)) * χ (D.w i) ^ k)) := by rw [hw_exp]
      _ = χ (D.z i) * (χ (D.w i) ^ (1 - (rayChartShift D i : ℤ)) *
          (algebraMap ℂ F (c m * ((k + 1 : ℕ) : ℂ)) * χ (D.rayBasisVec i) ^ a *
            χ (D.w i) ^ k)) := by ring

/-- Order computation for a Weil differential from `D ℂ F t = g • ω₀` at a place `P` where
`P.ord t = 1`. -/
lemma weilDifferentialOrder_of_D_eq {F : Type*} [Field F] [Algebra ℂ F]
    (hF : IsFunctionField ℂ F) (hex : IsIntegrallyClosedIn ℂ F)
    {x₀ : F} (hx₀ : Transcendental ℂ x₀) [Algebra.IsSeparable (IntermediateField.adjoin ℂ {x₀}) F]
    {ω₀ : Ω[F⁄ℂ]}
    (hω_ne : (kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx₀ ω₀ :
        Module.Dual ℂ ↥(repartitionSpace ℂ F)) ≠ 0)
    {P : Place ℂ F} {t g : F} (htP : P.ord t = 1)
    (hDt : KaehlerDifferential.D ℂ F t = g • ω₀) :
    weilDifferentialOrder hF hex
      (kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx₀ ω₀).property hω_ne P =
      -P.ord g := by
  let _ := weilDifferentialSpaceModule hF
  let _ : Algebra.IsSeparable ℂ P.ResidueField := isSeparable_residueField_complex hF P
  have ht : Transcendental ℂ t := transcendental_of_ord_eq_one htP
  let _ : Algebra.IsSeparable (IntermediateField.adjoin ℂ ({t} : Set F)) F :=
    isSeparable_adjoin_complex hF ht
  set Φx := kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx₀
  set Φt := kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex ht
  have hΦeq : Φx = Φt := kaehlerDifferentialEquivWeilDifferentialOfSeparating_eq hF hex hx₀ ht
  have hdt_eq : (weilDifferentialOfSeparating hF ht : Module.Dual ℂ ↥(repartitionSpace ℂ F)) =
      repartitionDualMul hF g (Φx ω₀ : Module.Dual ℂ ↥(repartitionSpace ℂ F)) := by
    have h1 : Φt (KaehlerDifferential.D ℂ F t) = g • Φx ω₀ := by
      rw [hDt, map_smul, hΦeq]
    rw [kaehlerDifferentialEquivWeilDifferentialOfSeparating_D_self] at h1
    have h2 := congrArg Subtype.val h1
    rw [coe_weilDifferentialSpaceModule_smul] at h2
    exact h2
  have hord_dt := weilDifferentialOrder_eq_ord_add_of_eq_repartitionDualMul hF hex
    (weilDifferentialOfSeparating hF ht).property
    (by simpa using weilDifferentialOfSeparating_ne_zero hF ht)
    (Φx ω₀).property hω_ne hdt_eq P
  rw [weilDifferentialOrder_weilDifferentialOfSeparating_eq_zero hF hex ht htP] at hord_dt
  linarith

/-! ### 4. Unified Smooth-Point Place Construction & Shifted Chart Polynomials -/

/-- A smooth point `(a, b)` of a bivariate polynomial model `P(X₀, X₁) = 0` of `f = 0` with
`(∂₁ P)(a, b) ≠ 0` determines a unique place `P₀ : Place ℂ F` with uniformizer `χ e₀ - a`. -/
lemma smooth_bivPoly_place {S L : Finset (Fin 2 → ℤ)}
    (D : PlanarLatticePolygon S L) {c : L → ℂ} (hc_vert : ∀ i : Fin D.r, c ⟨D.z i, D.hz_mem i⟩ ≠ 0)
    {f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)}
    (hf : f = ∑ m : L, AddMonoidAlgebra.single m.val (c m))
    (hf_irr : Irreducible f)
    {F : Type*} [Field F] [Algebra ℂ F] (hF : IsFunctionField ℂ F)
    (eF : F ≃ₐ[ℂ] FractionRing (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f}))
    (E : (Fin 2 → ℤ) ≃+ ℤ × ℤ) (P : MvPolynomial (Fin 2) ℂ) (s : Fin 2 → ℤ)
    (hψP : MvPolynomial.aeval
        ![AddMonoidAlgebra.single (E.symm (1, 0)) (1 : ℂ),
          AddMonoidAlgebra.single (E.symm (0, 1)) (1 : ℂ)] P =
        AddMonoidAlgebra.single s 1 * f)
    (hsupp0 : ∃ d ∈ P.support, d 0 = 0) (hsupp1 : ∃ d ∈ P.support, d 1 = 0)
    (a b : ℂ) (hP0 : aeval ![a, b] P = 0) (hpd1 : aeval ![a, b] (pderiv 1 P) ≠ 0) :
    let χ : (Fin 2 → ℤ) → F := fun m ↦ eF.symm (algebraMap _ _
      (Ideal.Quotient.mk (Ideal.span {f}) (AddMonoidAlgebra.single m 1)))
    ∃ P₀ : Place ℂ F,
      χ (E.symm (1, 0)) ∈ P₀.integers ∧ χ (E.symm (0, 1)) ∈ P₀.integers ∧
      P₀.valuation (χ (E.symm (1, 0)) - algebraMap ℂ F a) < 1 ∧
      P₀.valuation (χ (E.symm (0, 1)) - algebraMap ℂ F b) < 1 ∧
      P₀.ord (χ (E.symm (1, 0)) - algebraMap ℂ F a) = 1 ∧
      ∀ Q : Place ℂ F,
        χ (E.symm (1, 0)) ∈ Q.integers → χ (E.symm (0, 1)) ∈ Q.integers →
        Q.valuation (χ (E.symm (1, 0)) - algebraMap ℂ F a) < 1 →
        Q.valuation (χ (E.symm (0, 1)) - algebraMap ℂ F b) < 1 →
        Q = P₀ := by
  intro χ
  let R := MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {P}
  let mk : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] R := Ideal.Quotient.mkₐ ℂ (Ideal.span {P})
  obtain ⟨ι, hι_mk, hι_inj, hι_frac⟩ := bivPoly_quot_embed hf_irr eF E P s hψP hsupp0 hsupp1
  have _ : IsDomain R := Function.Injective.isDomain ι.toRingHom hι_inj
  let ev : R →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ (Ideal.span {P}) (aeval ![a, b]) fun q hq ↦ by
    rw [Ideal.mem_span_singleton] at hq; obtain ⟨r, rfl⟩ := hq; rw [map_mul, hP0, zero_mul]
  have hev_mk (q : MvPolynomial (Fin 2) ℂ) : ev (mk q) = aeval ![a, b] q := rfl
  have hι_mk' (q : MvPolynomial (Fin 2) ℂ) :
      ι (mk q) = aeval ![χ (E.symm (1, 0)), χ (E.symm (0, 1))] q := hι_mk q
  have he0_ne : E.symm (1, 0) ≠ 0 := fun h ↦ by
    have := congrArg E h
    rw [E.apply_symm_apply, map_zero] at this
    exact one_ne_zero (congrArg Prod.fst this)
  have hx_ne : ι (mk (X 0)) ≠ algebraMap ℂ F a := by
    intro heq
    have htr : Transcendental ℂ (χ (E.symm (1, 0))) :=
      char_transcendental_of_ne_zero D hc_vert hf hf_irr eF he0_ne
    have hEq : χ (E.symm (1, 0)) = algebraMap ℂ F a := by simpa [hι_mk'] using heq
    exact htr (hEq ▸ isAlgebraic_algebraMap a)
  have hgen : ∀ r : R, ∃ t u v : R, ev t ≠ 0 ∧
      t * (r - algebraMap ℂ R (ev r)) =
        (mk (X 0) - algebraMap ℂ R a) * u + (mk (X 1) - algebraMap ℂ R b) * v := by
    intro r
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨Q₁, Q₂, hdecomp, _⟩ := mvPoly_taylor_fin2 q a b
    refine ⟨1, mk Q₁, mk (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) Q₂),
      by simp, ?_⟩
    have hmk := congrArg mk hdecomp
    simp only [map_add, map_mul, map_sub] at hmk
    have hC (z : ℂ) : mk (C z) = algebraMap ℂ R z := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rw [hC, hC, hC] at hmk
    change 1 * (mk q - algebraMap ℂ R (aeval ![a, b] q)) = _
    linear_combination hmk
  have hrel : ∃ u v : R, ev v ≠ 0 ∧
      (mk (X 0) - algebraMap ℂ R a) * u + (mk (X 1) - algebraMap ℂ R b) * v = 0 := by
    obtain ⟨Q₁, Q₂, hdecomp, hQ₂⟩ := mvPoly_taylor_fin2 P a b
    have hmkP : mk P = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hmk := congrArg mk hdecomp
    simp only [hmkP, hP0, map_zero, zero_add, map_add, map_mul, map_sub] at hmk
    have hC (z : ℂ) : mk (C z) = algebraMap ℂ R z := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rw [hC, hC] at hmk
    have hev_poly : ∀ q : Polynomial ℂ,
        aeval ![a, b] (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) q) =
          q.eval b := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | monomial n r => simp [Polynomial.eval_monomial]
    have hev_Q2 : ev (mk (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) Q₂)) =
        Q₂.eval b := by
      rw [hev_mk]; exact hev_poly Q₂
    refine ⟨mk Q₁, mk (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) Q₂),
      by rw [hev_Q2, hQ₂]; exact hpd1, hmk.symm⟩
  obtain ⟨P₀, hP₀_int, hP₀_val, hP₀_ord, hP₀_uniq⟩ :=
    smooth_point_place hF ι hι_inj hι_frac ev (by simp [hev_mk]) hx_ne hgen hrel
  refine ⟨P₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hι_mk'] using hP₀_int (mk (X 0))
  · simpa [hι_mk'] using hP₀_int (mk (X 1))
  · simpa [hι_mk', hev_mk] using hP₀_val (mk (X 0))
  · simpa [hι_mk', hev_mk] using hP₀_val (mk (X 1))
  · simpa [hι_mk'] using hP₀_ord
  · intro Q hQx hQy hQvx hQvy
    refine hP₀_uniq Q (fun r ↦ ?_) (fun r hr ↦ ?_)
    · obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [hι_mk q]
      exact (valuation_aeval_sub_lt_one Q hQx hQy hQvx hQvy q).1
    · obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
      change aeval ![a, b] q ≠ 0 at hr
      rw [hι_mk q]
      have hlt := (valuation_aeval_sub_lt_one Q hQx hQy hQvx hQvy q).2
      exact (valuation_eq_one_of_sub_lt_one Q hr hlt).1

/-- For any unimodular `E : (Fin 2 → ℤ) ≃+ ℤ × ℤ`, shifting `f` into the nonnegative quadrant
produces a bivariate polynomial `P_E` whose support touches both coordinate axes. -/
lemma exists_shifted_bivPoly {S L : Finset (Fin 2 → ℤ)}
    (D : PlanarLatticePolygon S L) {c : L → ℂ} (hc_vert : ∀ i : Fin D.r, c ⟨D.z i, D.hz_mem i⟩ ≠ 0)
    (E : (Fin 2 → ℤ) ≃+ ℤ × ℤ) :
    ∃ (P : MvPolynomial (Fin 2) ℂ) (a₀ b₀ : ℤ),
      (∀ m ∈ L, a₀ ≤ (E m).1 ∧ b₀ ≤ (E m).2) ∧
      (∃ k₀ : Fin D.r, (E (D.z k₀)).1 = a₀) ∧
      (∃ k₁ : Fin D.r, (E (D.z k₁)).2 = b₀) ∧
      P = ∑ m : L, C (c m) * X 0 ^ ((E m).1 - a₀).toNat * X 1 ^ ((E m).2 - b₀).toNat ∧
      MvPolynomial.aeval
          ![AddMonoidAlgebra.single (E.symm (1, 0)) (1 : ℂ),
            AddMonoidAlgebra.single (E.symm (0, 1)) (1 : ℂ)] P =
        AddMonoidAlgebra.single (E.symm (-a₀, -b₀)) 1 *
          (∑ m : L, AddMonoidAlgebra.single m.val (c m)) ∧
      (∃ d ∈ P.support, d 0 = 0) ∧ (∃ d ∈ P.support, d 1 = 0) := by
  have hr_ne : (Finset.univ : Finset (Fin D.r)).Nonempty :=
    ⟨⟨0, by have := D.hr; omega⟩, Finset.mem_univ _⟩
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_min_image Finset.univ (fun k : Fin D.r ↦ (E (D.z k)).1) hr_ne
  obtain ⟨k₁, _, hk₁⟩ := Finset.exists_min_image Finset.univ (fun k : Fin D.r ↦ (E (D.z k)).2) hr_ne
  let a₀ : ℤ := (E (D.z k₀)).1
  let b₀ : ℤ := (E (D.z k₁)).2
  have hE_dot1 (m : Fin 2 → ℤ) : (E m).1 = planarDot m ![(E ![1, 0]).1, (E ![0, 1]).1] := by
    have hm : m = m 0 • ![1, 0] + m 1 • ![0, 1] := by ext j; fin_cases j <;> simp
    conv_lhs => rw [hm]
    rw [map_add, map_zsmul, map_zsmul]
    simp [planarDot_def]
  have hE_dot2 (m : Fin 2 → ℤ) : (E m).2 = planarDot m ![(E ![1, 0]).2, (E ![0, 1]).2] := by
    have hm : m = m 0 • ![1, 0] + m 1 • ![0, 1] := by ext j; fin_cases j <;> simp
    conv_lhs => rw [hm]
    rw [map_add, map_zsmul, map_zsmul]
    simp [planarDot_def]
  have hge : ∀ m ∈ L, a₀ ≤ (E m).1 ∧ b₀ ≤ (E m).2 := by
    intro m hm
    refine ⟨?_, ?_⟩
    · rw [hE_dot1]
      exact min_dot_of_vertices_genus D _ a₀
        (fun k ↦ by rw [← hE_dot1]; exact hk₀ k (Finset.mem_univ k)) hm
    · rw [hE_dot2]
      exact min_dot_of_vertices_genus D _ b₀
        (fun k ↦ by rw [← hE_dot2]; exact hk₁ k (Finset.mem_univ k)) hm
  let P : MvPolynomial (Fin 2) ℂ :=
    ∑ m : L, C (c m) * X 0 ^ ((E m.val).1 - a₀).toNat * X 1 ^ ((E m.val).2 - b₀).toNat
  have hdeg_inj : Function.Injective (fun m : L ↦
      Finsupp.single (0 : Fin 2) ((E m.val).1 - a₀).toNat +
        Finsupp.single (1 : Fin 2) ((E m.val).2 - b₀).toNat) := by
    intro m₁ m₂ h
    have h0 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
    have h1 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h
    simp only [add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
      zero_ne_one, one_ne_zero, add_zero, zero_add] at h0 h1
    have h1' : (E m₁.val).1 = (E m₂.val).1 := by
      have hm1 := (hge m₁.val m₁.property).1; have hm2 := (hge m₂.val m₂.property).1; omega
    have h2' : (E m₁.val).2 = (E m₂.val).2 := by
      have hm1 := (hge m₁.val m₁.property).2; have hm2 := (hge m₂.val m₂.property).2; omega
    exact Subtype.ext (E.injective (Prod.ext h1' h2'))
  have hP_coeff (m : L) :
      P.coeff (Finsupp.single 0 ((E m.val).1 - a₀).toNat +
        Finsupp.single 1 ((E m.val).2 - b₀).toNat) = c m := by
    dsimp only [P]
    rw [coeff_sum, Finset.sum_eq_single m]
    · have hterm : C (c m) * X (0 : Fin 2) ^ ((E m.val).1 - a₀).toNat *
          X (1 : Fin 2) ^ ((E m.val).2 - b₀).toNat =
          monomial (Finsupp.single 0 ((E m.val).1 - a₀).toNat +
            Finsupp.single 1 ((E m.val).2 - b₀).toNat) (c m) := by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
        simp [mul_assoc]
      rw [hterm, coeff_monomial]; simp
    · intro m' _ hne
      have hterm : C (c m') * X (0 : Fin 2) ^ ((E m'.val).1 - a₀).toNat *
          X (1 : Fin 2) ^ ((E m'.val).2 - b₀).toNat =
          monomial (Finsupp.single 0 ((E m'.val).1 - a₀).toNat +
            Finsupp.single 1 ((E m'.val).2 - b₀).toNat) (c m') := by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
        simp [mul_assoc]
      rw [hterm, coeff_monomial]
      exact ite_eq_right fun h ↦ hne (hdeg_inj h).symm
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨P, a₀, b₀, hge, ⟨k₀, rfl⟩, ⟨k₁, rfl⟩, rfl, ?_, ?_, ?_⟩
  · rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, AddMonoidAlgebra.single_pow, one_pow,
      AddMonoidAlgebra.single_mul_single, mul_one, one_mul, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, AddMonoidAlgebra.smul_single, smul_eq_mul]
    congr 1
    apply E.injective
    have hm := hge m.val m.property
    rw [map_add, map_add, map_nsmul, map_nsmul, E.apply_symm_apply, E.apply_symm_apply,
      E.apply_symm_apply]
    ext <;> simp <;> omega
  · refine ⟨Finsupp.single 0 ((E (D.z k₀)).1 - a₀).toNat +
        Finsupp.single 1 ((E (D.z k₀)).2 - b₀).toNat, ?_, by simp [a₀]⟩
    rw [MvPolynomial.mem_support_iff, hP_coeff ⟨D.z k₀, D.hz_mem k₀⟩]
    exact hc_vert k₀
  · refine ⟨Finsupp.single 0 ((E (D.z k₁)).1 - a₀).toNat +
        Finsupp.single 1 ((E (D.z k₁)).2 - b₀).toNat, ?_, by simp [b₀]⟩
    rw [MvPolynomial.mem_support_iff, hP_coeff ⟨D.z k₁, D.hz_mem k₁⟩]
    exact hc_vert k₁

end PaperLib.AlgebraicGeometry
