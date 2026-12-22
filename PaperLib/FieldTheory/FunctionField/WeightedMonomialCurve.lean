module

public import PaperLib.FieldTheory.FunctionField.GoppaCode
public import TauCeti.FieldTheory.FunctionField.Divisor.Automorphism
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Weighted Monomial Curves, Coprime-Pole Generators, and High-Degree Point Separation

This module establishes algebraic function-field infrastructure for weighted monomial curves
and rational-place separation under standard Lean axioms.

## Main results

- `PaperLib.IntermediateField.exists_algEquiv_of_adjoin_eq_top`: lifting a base-field isomorphism
  `K₁ ≃ₐ[k] K₂` to a `k`-automorphism of `F` when `K₁⟮y₁⟯ = ⊤` and `y₂` is a root of the
  transported minimal polynomial of `y₁` with `[F : K₂] = deg(minpoly K₁ y₁)`.
- `PaperLib.FunctionField.linearIndependent_pow_of_poles_coprime` and
  `PaperLib.FunctionField.adjoin_pair_eq_top_of_poles_coprime`: if `x` and `y` have poles only at a
  rational place `P₀` of coprime orders `A > 0` and `B`, then `1, y, …, y^(A - 1)` are linearly
  independent over `k⟮x⟯` and `k⟮x⟯⟮y⟯ = ⊤`.
- `PaperLib.FunctionField.exists_algEquiv_of_bivariate_poly_eq_zero`: constructing a
  `k`-automorphism of `F` fixing `P₀` and sending `(x, y)` to another curve solution `(x', y')`
  whose `x'`-pole at `P₀` has order strictly below `2 * A`.
- `PaperLib.FunctionField.eq_of_forall_evalAtRational_riemannRochSpace_eq`: rational places away
  from `P₀` are separated by evaluations of sections in `L((2g + 1) P₀)`.
- `PaperLib.FunctionField.adjoin_X_sq_X_cube_eq_top_ratFunc_rat`,
  `PaperLib.FunctionField.exists_algEquiv_cuspidal_shift_ratFunc_rat`, and
  `PaperLib.FunctionField.exists_evalAtRational_riemannRochSpace_ne_X_and_X_sub_one_rat`:
  concrete witnesses on `RatFunc ℚ`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  254, Springer, 2009.
* S. Wesemeyer, *On the automorphism group of various Goppa codes*, IEEE Trans. Inform. Theory 44
  (1998), no. 2, 630–643.
-/

public section

noncomputable section

open scoped IntermediateField Polynomial WithZero

/-! ### Lifting an isomorphism along a simple algebraic generator -/

namespace PaperLib.IntermediateField

/-- Given an isomorphism `e : K₁ ≃ₐ[k] K₂` between subfields of `F / k`, a simple generator
`y₁` of `F / K₁`, and a root `y₂ ∈ F` of the `e`-transported minimal polynomial of `y₁` with
`[F : K₂] = deg(minpoly K₁ y₁)`, there exists `σ : F ≃ₐ[k] F` extending `e` and sending `y₁` to
`y₂`. -/
theorem exists_algEquiv_of_adjoin_eq_top
    {k K₁ K₂ F : Type*} [Field k] [Field K₁] [Field K₂] [Field F]
    [Algebra k K₁] [Algebra k K₂] [Algebra k F]
    [Algebra K₁ F] [Algebra K₂ F] [IsScalarTower k K₁ F] [IsScalarTower k K₂ F]
    (e : K₁ ≃ₐ[k] K₂) {y₁ y₂ : F}
    (hy₁ : IsIntegral K₁ y₁) (hgen₁ : K₁⟮y₁⟯ = ⊤)
    (hdeg₂ : Module.finrank K₂ F = (minpoly K₁ y₁).natDegree)
    (hroot : Polynomial.aeval y₂ ((minpoly K₁ y₁).map (e : K₁ →+* K₂)) = 0) :
    ∃ σ : F ≃ₐ[k] F,
      (∀ a : K₁, σ (algebraMap K₁ F a) = algebraMap K₂ F (e a)) ∧ σ y₁ = y₂ := by
  let p : Polynomial K₁ := minpoly K₁ y₁
  let q : Polynomial K₂ := p.map (e : K₁ →+* K₂)
  have hp_mon : p.Monic := minpoly.monic hy₁
  have hp_irr : Irreducible p := minpoly.irreducible hy₁
  have hp_pos : 0 < p.natDegree := minpoly.natDegree_pos hy₁
  have hq_mon : q.Monic := hp_mon.map (e : K₁ →+* K₂)
  have hq_eq_map : Polynomial.mapAlgEquiv e p = q := by
    ext n; simp [q]
  have hq_irr : Irreducible q := by
    rw [← hq_eq_map]
    exact (MulEquiv.irreducible_iff (Polynomial.mapAlgEquiv e).toMulEquiv).mpr hp_irr
  have hq_deg : q.natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective e.injective p
  have hy₂ : IsIntegral K₂ y₂ := ⟨q, hq_mon, hroot⟩
  have hq_min : q = minpoly K₂ y₂ := minpoly.eq_of_irreducible_of_monic hq_irr hroot hq_mon
  have hfin₂ : FiniteDimensional K₂ F :=
    Module.finite_of_finrank_pos (hdeg₂.symm ▸ hp_pos)
  have hrank_adjoin₂ : Module.finrank K₂ (K₂⟮y₂⟯).toSubmodule = Module.finrank K₂ F := by
    change Module.finrank K₂ K₂⟮y₂⟯ = Module.finrank K₂ F
    rw [IntermediateField.adjoin.finrank hy₂, ← hq_min, hq_deg, hdeg₂]
  have htop_sub : (K₂⟮y₂⟯).toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq hrank_adjoin₂
  have hgen₂ : K₂⟮y₂⟯ = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    change z ∈ (K₂⟮y₂⟯).toSubmodule
    rw [htop_sub]
    exact Submodule.mem_top
  let φ₁ : AdjoinRoot p ≃ₐ[K₁] F :=
    (IntermediateField.adjoinRootEquivAdjoin K₁ hy₁).trans
      ((IntermediateField.equivOfEq hgen₁).trans IntermediateField.topEquiv)
  let ψ : AdjoinRoot p ≃ₐ[k] AdjoinRoot q :=
    AdjoinRoot.mapAlgEquiv e p q (by
      change Associated (p.map (e : K₁ →+* K₂)) q
      exact Associated.refl q)
  let φ₂ : AdjoinRoot q ≃ₐ[K₂] F :=
    (AdjoinRoot.algEquivOfEq K₂ q (minpoly K₂ y₂) hq_min).trans
      ((IntermediateField.adjoinRootEquivAdjoin K₂ hy₂).trans
        ((IntermediateField.equivOfEq hgen₂).trans IntermediateField.topEquiv))
  let σ : F ≃ₐ[k] F :=
    (φ₁.restrictScalars k).symm.trans (ψ.trans (φ₂.restrictScalars k))
  refine ⟨σ, fun a ↦ ?_, ?_⟩
  · have ha₁ : φ₁ (AdjoinRoot.of p a) = algebraMap K₁ F a := φ₁.commutes a
    have hψa : ψ (AdjoinRoot.of p a) = AdjoinRoot.of q (e a) := by
      change AdjoinRoot.map (e : K₁ →+* K₂) p q dvd_rfl (AdjoinRoot.of p a) =
        AdjoinRoot.of q (e a)
      exact AdjoinRoot.map_of (e : K₁ →+* K₂) p q dvd_rfl a
    have ha₂ : φ₂ (AdjoinRoot.of q (e a)) = algebraMap K₂ F (e a) := φ₂.commutes (e a)
    change φ₂ (ψ (φ₁.symm (algebraMap K₁ F a))) = algebraMap K₂ F (e a)
    rw [← ha₁, φ₁.symm_apply_apply, hψa, ha₂]
  · have hy₁_eq : φ₁ (AdjoinRoot.root p) = y₁ := by
      dsimp [φ₁]
      rw [IntermediateField.adjoinRootEquivAdjoin_apply_root]
      rfl
    have hψr : ψ (AdjoinRoot.root p) = AdjoinRoot.root q := by
      change AdjoinRoot.map (e : K₁ →+* K₂) p q dvd_rfl (AdjoinRoot.root p) = AdjoinRoot.root q
      exact AdjoinRoot.map_root _ _ _ _
    have hy₂_eq : φ₂ (AdjoinRoot.root q) = y₂ := by
      dsimp [φ₂]
      rw [AdjoinRoot.algEquivOfEq_root, IntermediateField.adjoinRootEquivAdjoin_apply_root]
      rfl
    change φ₂ (ψ (φ₁.symm y₁)) = y₂
    rw [← hy₁_eq, φ₁.symm_apply_apply, hψr, hy₂_eq]

end PaperLib.IntermediateField

/-! ### Weighted monomial generators and curve automorphisms -/

namespace PaperLib.FunctionField

open TauCeti TauCeti.AlgebraicGeometry

section WeightedMonomialCurve

open TauCeti.Divisor

private lemma ord_eq_neg_of_poles_eq_natCast_zsmul_ofPoint {k F : Type*} [Field k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) {P₀ : Place k F} {z : Fˣ} {n : ℕ}
    (hz : poles hF z = (n : ℤ) • WeilDivisor.ofPoint P₀) :
    P₀.ord (z : F) = -(n : ℤ) := by
  by_cases hn : n = 0
  · subst hn
    have hp0 : poles hF z = 0 := by simpa using hz
    have hdeg_z : degree (zeros hF z) = 0 := by
      rw [degree_zeros_eq_degree_poles hF z, hp0, degree_zero]
    have hz0 : zeros hF z = 0 := (degree_eq_zero_iff hF (zeros_nonneg hF z)).mp hdeg_z
    have hprinc : principal hF z = 0 := by
      rw [← zeros_sub_poles hF z, hz0, hp0, sub_zero]
    have hcoeff := congrArg (fun D : Divisor k F ↦ D.coeff P₀) hprinc
    rw [coeff_principal] at hcoeff
    simpa using hcoeff
  · have hcoeff := congrArg (fun D : Divisor k F ↦ D.coeff P₀) hz
    rw [coeff_poles, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one] at hcoeff
    have hn_pos : (0 : ℤ) < n := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hn)
    omega

private lemma ord_aeval_polynomial_of_ord_eq_neg {k F : Type*} [Field k] [Field F]
    [Algebra k F] {P₀ : Place k F} {x : F} {A : ℕ} (hA : 0 < A)
    (hx : P₀.ord x = -(A : ℤ)) {p : Polynomial k} (hp : p ≠ 0) :
    Polynomial.aeval x p ≠ 0 ∧ P₀.ord (Polynomial.aeval x p) = -(p.natDegree : ℤ) * A := by
  classical
  let term : ℕ → F := fun i ↦ algebraMap k F (p.coeff i) * x ^ i
  have hsum : Polynomial.aeval x p = ∑ i ∈ p.support, term i := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
    rfl
  have hx0 : x ≠ 0 := by
    intro hx0
    rw [hx0, Place.ord_zero] at hx
    omega
  have hdeg_mem : p.natDegree ∈ p.support :=
    Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hterm_ne : ∀ i ∈ p.support, term i ≠ 0 := by
    intro i hi
    have hci : p.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
    exact mul_ne_zero ((map_ne_zero (algebraMap k F)).mpr hci) (pow_ne_zero i hx0)
  have hterm_ord : ∀ i ∈ p.support, P₀.ord (term i) = -(i : ℤ) * A := by
    intro i hi
    have hci : p.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
    rw [P₀.ord_mul ((map_ne_zero (algebraMap k F)).mpr hci) (pow_ne_zero i hx0),
      P₀.ord_algebraMap, zero_add, P₀.ord_pow, hx]
    ring
  have hlt : ∀ i ∈ p.support, i ≠ p.natDegree →
      P₀.ord (term p.natDegree) < P₀.ord (term i) := by
    intro i hi hne
    have hle : i ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
    have hlt_nat : i < p.natDegree := lt_of_le_of_ne hle hne
    rw [hterm_ord p.natDegree hdeg_mem, hterm_ord i hi]
    have hA_pos : (0 : ℤ) < A := Int.natCast_pos.mpr hA
    have hlt_int : (i : ℤ) < p.natDegree := Int.ofNat_lt.mpr hlt_nat
    nlinarith
  rw [hsum]
  refine ⟨P₀.sum_ne_zero_of_forall_ord_lt hdeg_mem (hterm_ne p.natDegree hdeg_mem) hlt, ?_⟩
  rw [P₀.ord_sum_eq_of_forall_lt hdeg_mem (hterm_ne p.natDegree hdeg_mem) hlt,
    hterm_ord p.natDegree hdeg_mem]

private lemma eq_of_mul_add_mul_eq_of_coprime {A B d₁ d₂ l₁ l₂ : ℕ}
    (hA : 0 < A) (hcop : Nat.Coprime A B) (hl₁ : l₁ < A) (hl₂ : l₂ < A)
    (heq : d₁ * A + l₁ * B = d₂ * A + l₂ * B) : l₁ = l₂ := by
  wlog hle : l₁ ≤ l₂ generalizing d₁ d₂ l₁ l₂
  · exact (this hl₂ hl₁ heq.symm (le_of_not_ge hle)).symm
  have hmul_le : l₁ * B ≤ l₂ * B := Nat.mul_le_mul_right B hle
  have hd_le : d₂ ≤ d₁ := Nat.le_of_mul_le_mul_right (by omega) hA
  have hdiv : A ∣ (l₂ - l₁) * B := ⟨d₁ - d₂, by zify [hle, hd_le] at heq ⊢; linarith⟩
  have hdvd : A ∣ l₂ - l₁ := hcop.dvd_of_dvd_mul_right hdiv
  have hzero : l₂ - l₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (lt_of_le_of_lt (Nat.sub_le l₂ l₁) hl₂)
  omega

/-- If `x` and `y` have poles only at a place `P₀` of coprime orders `A > 0` and `B`,
then the powers `1, y, …, y^(A - 1)` are linearly independent over `k⟮x⟯`. -/
theorem linearIndependent_pow_of_poles_coprime {k F : Type*} [Field k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) {P₀ : Place k F}
    {x y : Fˣ} {A B : ℕ} (hA : 0 < A) (hcop : Nat.Coprime A B)
    (hx : poles hF x = (A : ℤ) • WeilDivisor.ofPoint P₀)
    (hy : poles hF y = (B : ℤ) • WeilDivisor.ofPoint P₀) :
    LinearIndependent k⟮(x : F)⟯ (fun l : Fin A ↦ (y : F) ^ (l : ℕ)) := by
  classical
  have hx_ord : P₀.ord (x : F) = -(A : ℤ) :=
    ord_eq_neg_of_poles_eq_natCast_zsmul_ofPoint hF hx
  have hy_ord : P₀.ord (y : F) = -(B : ℤ) :=
    ord_eq_neg_of_poles_eq_natCast_zsmul_ofPoint hF hy
  have hx_ord_ne : P₀.ord (x : F) ≠ 0 := by omega
  have hxtr : Transcendental k (x : F) := P₀.transcendental_of_ord_ne_zero hx_ord_ne
  let e : RatFunc k ≃ₐ[k] k⟮(x : F)⟯ := RatFunc.algEquivOfTranscendental (x : F) hxtr
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  by_contra hne
  push Not at hne
  obtain ⟨l₁, hl₁_ne⟩ := hne
  let u : Fin A → RatFunc k := fun l ↦ e.symm (c l)
  let D : Polynomial k := ∏ l : Fin A, (u l).denom
  have hD_ne : D ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro l _
    exact RatFunc.denom_ne_zero (u l)
  let p : Fin A → Polynomial k := fun l ↦
    (u l).num * ∏ j ∈ Finset.univ.erase l, (u j).denom
  have haeval_coe : ∀ q : Polynomial k,
      (algebraMap k⟮(x : F)⟯ F) (e (algebraMap (Polynomial k) (RatFunc k) q)) =
        Polynomial.aeval (x : F) q := by
    intro q
    rw [RatFunc.algEquivOfTranscendental_algebraMap]
    rw [← Polynomial.aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen]
  have hp_eq : ∀ l : Fin A,
      Polynomial.aeval (x : F) (p l) = Polynomial.aeval (x : F) D * (c l : F) := by
    intro l
    have hprod : D = (u l).denom * ∏ j ∈ Finset.univ.erase l, (u j).denom := by
      simpa [D] using (Finset.mul_prod_erase Finset.univ (fun j ↦ (u j).denom)
        (Finset.mem_univ l)).symm
    have hden : algebraMap (Polynomial k) (RatFunc k) (u l).denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (u l))
    have hnum : algebraMap (Polynomial k) (RatFunc k) (u l).num =
        u l * algebraMap (Polynomial k) (RatFunc k) (u l).denom := by
      conv_rhs =>
        enter [1]
        rw [← RatFunc.num_div_denom (u l)]
      rw [div_mul_cancel₀ _ hden]
    have hrat : algebraMap (Polynomial k) (RatFunc k) (p l) =
        algebraMap (Polynomial k) (RatFunc k) D * u l := by
      dsimp [p]
      rw [map_mul, hnum, hprod, map_mul]
      ring
    calc Polynomial.aeval (x : F) (p l)
        = (algebraMap k⟮(x : F)⟯ F) (e (algebraMap (Polynomial k) (RatFunc k) (p l))) :=
          (haeval_coe (p l)).symm
      _ = (algebraMap k⟮(x : F)⟯ F) (e (algebraMap (Polynomial k) (RatFunc k) D * u l)) := by
          rw [hrat]
      _ = (algebraMap k⟮(x : F)⟯ F) (e (algebraMap (Polynomial k) (RatFunc k) D)) *
            (algebraMap k⟮(x : F)⟯ F) (e (u l)) := by
          rw [map_mul, map_mul]
      _ = Polynomial.aeval (x : F) D * (c l : F) := by
          rw [haeval_coe D, e.apply_symm_apply]
          rfl
  have hp_ne_iff : ∀ l : Fin A, p l ≠ 0 ↔ c l ≠ 0 := by
    intro l
    have hprod_ne : (∏ j ∈ Finset.univ.erase l, (u j).denom) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _
      exact RatFunc.denom_ne_zero (u j)
    constructor
    · intro hp0 hc0
      apply hp0
      have hu0 : u l = 0 := by simp [u, hc0]
      simp [p, hu0]
    · intro hc0 hp0
      apply hc0
      have hnum0 : (u l).num = 0 := (mul_eq_zero.mp hp0).resolve_right hprod_ne
      have hu0 : u l = 0 := by
        rw [← RatFunc.num_div_denom (u l), hnum0, map_zero, zero_div]
      exact (e.symm.map_eq_zero_iff).mp hu0
  let s : Finset (Fin A) := Finset.univ.filter (fun l ↦ p l ≠ 0)
  have hl₁_mem : l₁ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ l₁, (hp_ne_iff l₁).mpr hl₁_ne⟩
  let g : Fin A → F := fun l ↦ Polynomial.aeval (x : F) (p l) * (y : F) ^ (l : ℕ)
  have hg_sum : ∑ l ∈ s, g l = 0 := by
    have hmul : Polynomial.aeval (x : F) D * (∑ l : Fin A, c l • (y : F) ^ (l : ℕ)) = 0 := by
      rw [hsum, mul_zero]
    rw [Finset.mul_sum] at hmul
    have hconv : ∑ l : Fin A, Polynomial.aeval (x : F) D * (c l • (y : F) ^ (l : ℕ)) =
        ∑ l : Fin A, g l := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change Polynomial.aeval (x : F) D * ((c l : F) * (y : F) ^ (l : ℕ)) = g l
      rw [← mul_assoc, ← hp_eq l]
    rw [hconv] at hmul
    rw [← hmul]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl_not ↦ ?_
    have hp0 : p l = 0 := by
      by_contra hne0
      exact hl_not (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne0⟩)
    simp [g, hp0]
  obtain ⟨l₀, hl₀_mem, hl₀_max⟩ :=
    Finset.exists_max_image s (fun l ↦ (p l).natDegree * A + (l : ℕ) * B) ⟨l₁, hl₁_mem⟩
  have hg_ne : ∀ l ∈ s, g l ≠ 0 := by
    intro l hl
    have hpl : p l ≠ 0 := (Finset.mem_filter.mp hl).2
    have hae := (ord_aeval_polynomial_of_ord_eq_neg hA hx_ord hpl).1
    exact mul_ne_zero hae (pow_ne_zero (l : ℕ) y.ne_zero)
  have hg_ord : ∀ l ∈ s,
      P₀.ord (g l) = -(((p l).natDegree * A + (l : ℕ) * B : ℕ) : ℤ) := by
    intro l hl
    have hpl : p l ≠ 0 := (Finset.mem_filter.mp hl).2
    have hae := ord_aeval_polynomial_of_ord_eq_neg hA hx_ord hpl
    rw [P₀.ord_mul hae.1 (pow_ne_zero (l : ℕ) y.ne_zero), hae.2, P₀.ord_pow, hy_ord]
    push_cast
    ring
  have hlt : ∀ l ∈ s, l ≠ l₀ → P₀.ord (g l₀) < P₀.ord (g l) := by
    intro l hl hne_l
    have hle : (p l).natDegree * A + (l : ℕ) * B ≤ (p l₀).natDegree * A + (l₀ : ℕ) * B :=
      hl₀_max l hl
    have hlt_nat :
        (p l).natDegree * A + (l : ℕ) * B < (p l₀).natDegree * A + (l₀ : ℕ) * B := by
      refine lt_of_le_of_ne hle fun heq ↦ hne_l ?_
      exact Fin.ext (eq_of_mul_add_mul_eq_of_coprime hA hcop l.isLt l₀.isLt heq)
    rw [hg_ord l₀ hl₀_mem, hg_ord l hl]
    exact Int.neg_lt_neg (Int.ofNat_lt.mpr hlt_nat)
  exact P₀.sum_ne_zero_of_forall_ord_lt hl₀_mem (hg_ne l₀ hl₀_mem) hlt hg_sum

/-- If `x` and `y` have poles only at a rational place `P₀` of coprime orders `A > 0` and `B`,
then `x` and `y` generate `F / k`, i.e., `k⟮x⟯⟮y⟯ = ⊤`. -/
theorem adjoin_pair_eq_top_of_poles_coprime {k F : Type*} [Field k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    {x y : Fˣ} {A B : ℕ} (hA : 0 < A) (hcop : Nat.Coprime A B)
    (hx : poles hF x = (A : ℤ) • WeilDivisor.ofPoint P₀)
    (hy : poles hF y = (B : ℤ) • WeilDivisor.ofPoint P₀) :
    k⟮(x : F)⟯⟮(y : F)⟯ = ⊤ := by
  have hx_ord : P₀.ord (x : F) = -(A : ℤ) :=
    ord_eq_neg_of_poles_eq_natCast_zsmul_ofPoint hF hx
  have hxtr : Transcendental k (x : F) := P₀.transcendental_of_ord_ne_zero (by omega)
  have hdeg_poles : degree (poles hF x) = (Module.finrank k⟮(x : F)⟯ F : ℤ) :=
    degree_poles hF x hxtr
  have hfinrank : Module.finrank k⟮(x : F)⟯ F = A := by
    have hdeg_rhs : degree ((A : ℤ) • WeilDivisor.ofPoint P₀) = (A : ℤ) := by
      rw [degree_zsmul, degree_ofPoint, hP₀]
      norm_cast
      ring
    rw [hx, hdeg_rhs] at hdeg_poles
    omega
  have : Nonempty (Fin A) := ⟨⟨0, hA⟩⟩
  have hli := linearIndependent_pow_of_poles_coprime hF hA hcop hx hy
  have hspan : Submodule.span k⟮(x : F)⟯ (Set.range (fun l : Fin A ↦ (y : F) ^ (l : ℕ))) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hfinrank])
  refine eq_top_iff.mpr fun z _ ↦ ?_
  have hz : z ∈ (⊤ : Submodule k⟮(x : F)⟯ F) := Submodule.mem_top
  rw [← hspan] at hz
  change z ∈ (k⟮(x : F)⟯⟮(y : F)⟯).toSubmodule
  refine Submodule.span_le.mpr ?_ hz
  rintro _ ⟨l, rfl⟩
  exact pow_mem (IntermediateField.mem_adjoin_simple_self k⟮(x : F)⟯ (y : F)) (l : ℕ)

private lemma poles_smul {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (σ : F ≃ₐ[k] F) (x : Fˣ) :
    poles hF (Units.map (σ : F →* F) x) = σ • poles hF x := by
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [coeff_poles, WeilDivisor.coeff_smul, coeff_poles]
  have hord : (σ⁻¹ • Q).ord (x : F) = Q.ord (σ (x : F)) := by
    calc (σ⁻¹ • Q).ord (x : F) = (σ • (σ⁻¹ • Q)).ord (σ (x : F)) :=
          (Place.ord_smul_apply (σ := σ) (P := σ⁻¹ • Q) (x : F)).symm
      _ = Q.ord (σ (x : F)) := by rw [smul_inv_smul]
  change -Q.ord (σ (x : F)) ⊔ 0 = -(σ⁻¹ • Q).ord (x : F) ⊔ 0
  rw [hord]

/-- Given `x, y` generating `F / k` with coprime pole orders `A, B` at a rational place `P₀`
and satisfying a monic bivariate polynomial `P(x, y) = 0` of `y`-degree `A`, any other solution
`(x', y')` with `x' ∈ L(m P₀)` and `0 < -P₀.ord x' < 2A` is carried from `(x, y)` by a
`k`-automorphism `σ : F ≃ₐ[k] F` fixing `P₀`. -/
theorem exists_algEquiv_of_bivariate_poly_eq_zero {k F : Type*} [Field k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F)
    {P₀ : Place k F} (hP₀ : P₀.degree = 1) {x y : Fˣ} {A B m : ℕ}
    (hA : 0 < A) (hcop : Nat.Coprime A B)
    (hx : poles hF x = (A : ℤ) • WeilDivisor.ofPoint P₀)
    (hy : poles hF y = (B : ℤ) • WeilDivisor.ofPoint P₀)
    {P : Polynomial (Polynomial k)} (hPmon : P.Monic) (hPdeg : P.natDegree = A)
    (hPxy : Polynomial.aeval (y : F) (P.map (Polynomial.aeval (x : F)).toRingHom) = 0)
    {x' y' : F}
    (hx'_mem : x' ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P₀))
    (hx'_ord : P₀.ord x' < 0)
    (hx'_bound : (-P₀.ord x').toNat < 2 * A)
    (hPx'y' : Polynomial.aeval y' (P.map (Polynomial.aeval x').toRingHom) = 0) :
    ∃ σ : F ≃ₐ[k] F, σ (x : F) = x' ∧ σ (y : F) = y' ∧ σ • P₀ = P₀ := by
  have hx'0 : x' ≠ 0 := by
    intro h0
    rw [h0, Place.ord_zero] at hx'_ord
    exact (lt_irrefl 0) hx'_ord
  have hx'tr : Transcendental k x' := P₀.transcendental_of_ord_ne_zero hx'_ord.ne
  let dx : ℕ := (-P₀.ord x').toNat
  have hdx_pos : 0 < dx := by omega
  have hdx_ord : P₀.ord x' = -(dx : ℤ) := by omega
  let x'u : Fˣ := Units.mk0 x' hx'0
  have hx'_other : ∀ Q : Place k F, Q ≠ P₀ → 0 ≤ Q.ord x' := by
    intro Q hQ
    exact ((mem_riemannRochSpace_zsmul_ofPoint_iff hx'0).mp hx'_mem).2 Q hQ
  have hx'_poles : poles hF x'u = (dx : ℤ) • WeilDivisor.ofPoint P₀ :=
    poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg hF hdx_ord hx'_other
  have hfinrank_x' : Module.finrank k⟮x'⟯ F = dx := by
    have h := Place.finrank_adjoin_eq_mul_degree_of_ord_eq_neg hF hdx_ord hx'_other
    simpa [hP₀] using h
  have hx_ord : P₀.ord (x : F) = -(A : ℤ) :=
    ord_eq_neg_of_poles_eq_natCast_zsmul_ofPoint hF hx
  have hxtr : Transcendental k (x : F) := P₀.transcendental_of_ord_ne_zero (by omega)
  have hfinrank_x : Module.finrank k⟮(x : F)⟯ F = A := by
    have hdeg_poles := degree_poles hF x hxtr
    have hdeg_rhs : degree ((A : ℤ) • WeilDivisor.ofPoint P₀) = (A : ℤ) := by
      rw [degree_zsmul, degree_ofPoint, hP₀]
      norm_cast
      ring
    rw [hx, hdeg_rhs] at hdeg_poles
    omega
  have : FiniteDimensional k⟮(x : F)⟯ F := Module.finite_of_finrank_pos (by omega)
  have hy_int : IsIntegral k⟮(x : F)⟯ (y : F) := Algebra.IsIntegral.isIntegral (y : F)
  have hgen₁ : k⟮(x : F)⟯⟮(y : F)⟯ = ⊤ :=
    adjoin_pair_eq_top_of_poles_coprime hF hP₀ hA hcop hx hy
  have hmin_deg : (minpoly k⟮(x : F)⟯ (y : F)).natDegree = A := by
    have htop_rank : Module.finrank k⟮(x : F)⟯ k⟮(x : F)⟯⟮(y : F)⟯ = Module.finrank k⟮(x : F)⟯ F :=
      LinearEquiv.finrank_eq
        ((IntermediateField.equivOfEq hgen₁).trans IntermediateField.topEquiv).toLinearEquiv
    rw [← IntermediateField.adjoin.finrank hy_int, htop_rank, hfinrank_x]
  let φx : Polynomial k →ₐ[k] k⟮(x : F)⟯ :=
    Polynomial.aeval (IntermediateField.AdjoinSimple.gen k (x : F))
  let Q₁ : Polynomial k⟮(x : F)⟯ := P.map φx.toRingHom
  have hQ₁_mon : Q₁.Monic := hPmon.map φx.toRingHom
  have hQ₁_deg : Q₁.natDegree = A := by
    rw [hPmon.natDegree_map φx.toRingHom, hPdeg]
  have hφx_comp : (algebraMap k⟮(x : F)⟯ F).comp φx.toRingHom =
      (Polynomial.aeval (x : F)).toRingHom := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · simp [φx]
    · simp [φx]
  have hQ₁_root : Polynomial.aeval (y : F) Q₁ = 0 := by
    have hPxy' : P.eval₂ (Polynomial.aeval (x : F)).toRingHom (y : F) = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_map] using hPxy
    change Polynomial.aeval (y : F) (P.map φx.toRingHom) = 0
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφx_comp]
    exact hPxy'
  have hmin_dvd : minpoly k⟮(x : F)⟯ (y : F) ∣ Q₁ := minpoly.dvd k⟮(x : F)⟯ (y : F) hQ₁_root
  have hmin_eq : minpoly k⟮(x : F)⟯ (y : F) = Q₁ := by
    refine Polynomial.eq_of_monic_of_associated (minpoly.monic hy_int) hQ₁_mon ?_
    exact Polynomial.associated_of_dvd_of_natDegree_le hmin_dvd hQ₁_mon.ne_zero
      (by rw [hQ₁_deg, hmin_deg])
  let e : k⟮(x : F)⟯ ≃ₐ[k] k⟮x'⟯ :=
    (RatFunc.algEquivOfTranscendental (x : F) hxtr).symm.trans
      (RatFunc.algEquivOfTranscendental x' hx'tr)
  let φx' : Polynomial k →ₐ[k] k⟮x'⟯ :=
    Polynomial.aeval (IntermediateField.AdjoinSimple.gen k x')
  have he_comp : (e : k⟮(x : F)⟯ →+* k⟮x'⟯).comp φx.toRingHom = φx'.toRingHom := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · simp [φx, φx']
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φx, φx', e,
        AlgEquiv.trans_apply, Polynomial.aeval_X, RatFunc.algEquivOfTranscendental_symm_gen]
      apply Subtype.ext
      simp
  let Q₂ : Polynomial k⟮x'⟯ := (minpoly k⟮(x : F)⟯ (y : F)).map (e : k⟮(x : F)⟯ →+* k⟮x'⟯)
  have hQ₂_eq : Q₂ = P.map φx'.toRingHom := by
    change (minpoly k⟮(x : F)⟯ (y : F)).map (e : k⟮(x : F)⟯ →+* k⟮x'⟯) = P.map φx'.toRingHom
    rw [hmin_eq]
    dsimp [Q₁]
    rw [Polynomial.map_map]
    exact congrArg (fun f : Polynomial k →+* k⟮x'⟯ ↦ P.map f) he_comp
  have hQ₂_mon : Q₂.Monic := (minpoly.monic hy_int).map (e : k⟮(x : F)⟯ →+* k⟮x'⟯)
  have hQ₂_irr : Irreducible Q₂ := by
    have heq_map : Polynomial.mapAlgEquiv e (minpoly k⟮(x : F)⟯ (y : F)) = Q₂ := by
      ext n; simp [Q₂]
    rw [← heq_map]
    exact (MulEquiv.irreducible_iff (Polynomial.mapAlgEquiv e).toMulEquiv).mpr
      (minpoly.irreducible hy_int)
  have hφx'_comp : (algebraMap k⟮x'⟯ F).comp φx'.toRingHom =
      (Polynomial.aeval x').toRingHom := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · simp [φx']
    · simp [φx']
  have hQ₂_root : Polynomial.aeval y' Q₂ = 0 := by
    have hPx'y'' : P.eval₂ (Polynomial.aeval x').toRingHom y' = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_map] using hPx'y'
    rw [hQ₂_eq, Polynomial.aeval_def, Polynomial.eval₂_map, hφx'_comp]
    exact hPx'y''
  have hy'_int : IsIntegral k⟮x'⟯ y' := ⟨Q₂, hQ₂_mon, hQ₂_root⟩
  have hQ₂_min : Q₂ = minpoly k⟮x'⟯ y' :=
    minpoly.eq_of_irreducible_of_monic hQ₂_irr hQ₂_root hQ₂_mon
  have hmin'_deg : (minpoly k⟮x'⟯ y').natDegree = A := by
    rw [← hQ₂_min, hQ₂_eq, hPmon.natDegree_map φx'.toRingHom, hPdeg]
  have hA_dvd_dx : A ∣ dx := by
    let _ := Module.Free.of_divisionRing k⟮x'⟯ k⟮x'⟯⟮y'⟯
    let _ := Module.Free.of_divisionRing k⟮x'⟯⟮y'⟯ F
    refine ⟨Module.finrank k⟮x'⟯⟮y'⟯ F, ?_⟩
    rw [← hmin'_deg, ← IntermediateField.adjoin.finrank hy'_int,
      Module.finrank_mul_finrank k⟮x'⟯ k⟮x'⟯⟮y'⟯ F, hfinrank_x']
  have hdx_eq : dx = A := by
    obtain ⟨c, hc⟩ := hA_dvd_dx
    have hc_pos : 0 < c := by
      by_contra h0
      have hc0 : c = 0 := by omega
      rw [hc0, mul_zero] at hc
      omega
    have hc_lt : c < 2 := by
      have : A * c < A * 2 := by
        calc A * c = dx := hc.symm
          _ < 2 * A := hx'_bound
          _ = A * 2 := mul_comm 2 A
      exact Nat.lt_of_mul_lt_mul_left this
    have hc1 : c = 1 := by omega
    rw [hc, hc1, mul_one]
  have hdeg₂ : Module.finrank k⟮x'⟯ F = (minpoly k⟮(x : F)⟯ (y : F)).natDegree := by
    rw [hfinrank_x', hdx_eq, hmin_deg]
  obtain ⟨σ, hσ_map, hσ_y⟩ :=
    PaperLib.IntermediateField.exists_algEquiv_of_adjoin_eq_top e hy_int hgen₁ hdeg₂ hQ₂_root
  have hσ_x : σ (x : F) = x' := by
    have h := hσ_map (IntermediateField.AdjoinSimple.gen k (x : F))
    rw [IntermediateField.AdjoinSimple.algebraMap_gen] at h
    have he_gen : e (IntermediateField.AdjoinSimple.gen k (x : F)) =
        IntermediateField.AdjoinSimple.gen k x' := by
      dsimp [e]
      rw [RatFunc.algEquivOfTranscendental_symm_gen]
      apply Subtype.ext
      simp
    rw [he_gen, IntermediateField.AdjoinSimple.algebraMap_gen] at h
    exact h
  have hσ_P₀ : σ • P₀ = P₀ := by
    have hx_units : Units.map (σ : F →* F) x = x'u := Units.ext hσ_x
    have hpoles_eq : (A : ℤ) • WeilDivisor.ofPoint (σ • P₀) = (A : ℤ) • WeilDivisor.ofPoint P₀ := by
      calc (A : ℤ) • WeilDivisor.ofPoint (σ • P₀)
          = (A : ℤ) • (σ • WeilDivisor.ofPoint P₀) := by rw [WeilDivisor.smul_ofPoint]
        _ = σ • ((A : ℤ) • WeilDivisor.ofPoint P₀) := (smul_comm _ _ _).symm
        _ = σ • poles hF x := by rw [hx]
        _ = poles hF (Units.map (σ : F →* F) x) := (poles_smul hF σ x).symm
        _ = poles hF x'u := by rw [hx_units]
        _ = (A : ℤ) • WeilDivisor.ofPoint P₀ := by rw [hx'_poles, hdx_eq]
    have hcoeff := congrArg (fun D : Divisor k F ↦ D.coeff (σ • P₀)) hpoles_eq
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self,
      mul_one] at hcoeff
    by_contra hne_P₀
    rw [WeilDivisor.coeff_ofPoint_of_ne hne_P₀, mul_zero] at hcoeff
    omega
  exact ⟨σ, hσ_x, hσ_y, hσ_P₀⟩

end WeightedMonomialCurve

/-! ### Point separation by high-degree Riemann–Roch spaces -/

section PointSeparation

open TauCeti.Place

/-- Two distinct rational places `Q₁, Q₂` different from `P₀` are separated by evaluating sections
of `L((2g + 1) P₀)`. -/
theorem eq_of_forall_evalAtRational_riemannRochSpace_eq {k F : Type*} [Field k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P₀ Q₁ Q₂ : Place k F} (hP₀ : P₀.degree = 1)
    (hQ₁ : Q₁.degree = 1) (hQ₂ : Q₂.degree = 1)
    (hQ₁ne : Q₁ ≠ P₀) (hQ₂ne : Q₂ ≠ P₀)
    (heq : ∀ f : riemannRochSpace (((2 * genus k F + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P₀),
      Q₁.evalAtRational hQ₁ ⟨f.val, Divisor.mem_integers_of_mem_riemannRochSpace
        (by simp [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQ₁ne]) f.property⟩ =
      Q₂.evalAtRational hQ₂ ⟨f.val, Divisor.mem_integers_of_mem_riemannRochSpace
        (by simp [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQ₂ne]) f.property⟩) :
    Q₁ = Q₂ := by
  by_contra hne
  let G : Divisor k F := ((2 * genus k F + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P₀
  let D : Divisor k F := G - WeilDivisor.ofPoint Q₁
  have hD_deg : Divisor.degree D = 2 * (genus k F : ℤ) := by
    dsimp [D, G]
    rw [Divisor.degree_sub, Divisor.degree_zsmul, Divisor.degree_ofPoint,
      Divisor.degree_ofPoint, hP₀, hQ₁]
    push_cast
    ring
  have hD_dim : (Divisor.dim D : ℤ) = (genus k F : ℤ) + 1 := by
    have h := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      hF hex (D := D) (by omega)
    omega
  have hDsub_deg : Divisor.degree (D - WeilDivisor.ofPoint Q₂) = 2 * (genus k F : ℤ) - 1 := by
    rw [Divisor.degree_sub, Divisor.degree_ofPoint, hQ₂, hD_deg]
    ring
  have hDsub_dim : (Divisor.dim (D - WeilDivisor.ofPoint Q₂) : ℤ) = (genus k F : ℤ) := by
    have h := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      hF hex (D := D - WeilDivisor.ofPoint Q₂) (by omega)
    omega
  have hne_space : riemannRochSpace (D - WeilDivisor.ofPoint Q₂) ≠ riemannRochSpace D := by
    intro heq_sp
    have hdim_eq : Divisor.dim (D - WeilDivisor.ofPoint Q₂) = Divisor.dim D := by
      rw [Divisor.dim_def, Divisor.dim_def, heq_sp]
    omega
  have hle_space : riemannRochSpace (D - WeilDivisor.ofPoint Q₂) ≤ riemannRochSpace D :=
    riemannRochSpace_mono (sub_le_self D (WeilDivisor.ofPoint_nonneg Q₂))
  have hex_f : ∃ f ∈ riemannRochSpace D, f ∉ riemannRochSpace (D - WeilDivisor.ofPoint Q₂) := by
    by_contra hsub
    push Not at hsub
    exact hne_space (le_antisymm hle_space hsub)
  obtain ⟨f, hfD, hf_not⟩ := hex_f
  have hf0 : f ≠ 0 := fun h0 ↦ hf_not (h0 ▸ Submodule.zero_mem _)
  have hord₂ : Q₂.ord f = -D.coeff Q₂ :=
    Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hfD hf_not
  have hD_coeff₂ : D.coeff Q₂ = 0 := by
    change (G - WeilDivisor.ofPoint Q₁).coeff Q₂ = 0
    rw [WeilDivisor.coeff_sub]
    dsimp [G]
    rw [WeilDivisor.coeff_ofPoint_of_ne hQ₂ne, WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hne)]
    ring
  rw [hD_coeff₂, neg_zero] at hord₂
  have hD_le : D ≤ G := sub_le_self G (WeilDivisor.ofPoint_nonneg Q₁)
  have hfG : f ∈ riemannRochSpace G := riemannRochSpace_mono hD_le hfD
  have hD_coeff₁ : D.coeff Q₁ = -1 := by
    change (G - WeilDivisor.ofPoint Q₁).coeff Q₁ = -1
    rw [WeilDivisor.coeff_sub]
    dsimp [G]
    rw [WeilDivisor.coeff_ofPoint_of_ne hQ₁ne, WeilDivisor.coeff_ofPoint_self]
    ring
  have hord₁ : 1 ≤ Q₁.ord f := by
    have hbound := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hfD Q₁
    rw [hD_coeff₁] at hbound
    omega
  have heval₁ : Q₁.evalAtRational hQ₁ ⟨f, Divisor.mem_integers_of_mem_riemannRochSpace
      (by simp [G, WeilDivisor.coeff_ofPoint_of_ne hQ₁ne]) hfG⟩ = 0 := by
    rw [Q₁.evalAtRational_eq_zero_iff_valuation_lt_one hQ₁, Q₁.valuation_eq_exp_neg_ord hf0]
    exact WithZero.exp_lt_exp.mpr (by omega)
  have heval₂ : Q₂.evalAtRational hQ₂ ⟨f, Divisor.mem_integers_of_mem_riemannRochSpace
      (by simp [G, WeilDivisor.coeff_ofPoint_of_ne hQ₂ne]) hfG⟩ ≠ 0 := by
    rw [ne_eq, Q₂.evalAtRational_eq_zero_iff_valuation_lt_one hQ₂,
      Q₂.valuation_eq_exp_neg_ord hf0, hord₂, neg_zero, WithZero.exp_zero]
    exact lt_irrefl 1
  exact heval₂ (heval₁ ▸ (heq ⟨f, hfG⟩).symm)

end PointSeparation

/-! ### Concrete `[Nontrivial]` witnesses on `RatFunc ℚ` -/

section ConcreteWitness

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

section ConcreteWitnessDivisor

open TauCeti.Divisor

/-- Concrete witness of `adjoin_pair_eq_top_of_poles_coprime` on `RatFunc ℚ` for `x = X^2` and
`y = X^3` at `Place.infty ℚ`. -/
theorem adjoin_X_sq_X_cube_eq_top_ratFunc_rat :
    ℚ⟮(RatFunc.X : RatFunc ℚ) ^ 2⟯⟮(RatFunc.X : RatFunc ℚ) ^ 3⟯ = ⊤ := by
  let hF := IsFunctionField.ratFunc ℚ
  let xu : (RatFunc ℚ)ˣ := Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero
  have hx2 : poles hF (xu ^ 2) = (2 : ℤ) • WeilDivisor.ofPoint (Place.infty ℚ) := by
    rw [poles_pow, poles_X]
    norm_cast
  have hy3 : poles hF (xu ^ 3) = (3 : ℤ) • WeilDivisor.ofPoint (Place.infty ℚ) := by
    rw [poles_pow, poles_X]
    norm_cast
  have htop := adjoin_pair_eq_top_of_poles_coprime hF (Place.degree_infty ℚ)
    (by decide : 0 < 2) (by decide : Nat.Coprime 2 3) hx2 hy3
  have hxu2 : ((xu ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) = RatFunc.X ^ 2 := by simp [xu]
  have hxu3 : ((xu ^ 3 : (RatFunc ℚ)ˣ) : RatFunc ℚ) = RatFunc.X ^ 3 := by simp [xu]
  rw [eq_top_iff]
  intro z _
  have hz :
      z ∈ ℚ⟮((xu ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ)⟯⟮((xu ^ 3 : (RatFunc ℚ)ˣ) : RatFunc ℚ)⟯ := by
    rw [htop]
    trivial
  let K₁ : IntermediateField ℚ (RatFunc ℚ) := ℚ⟮(RatFunc.X : RatFunc ℚ) ^ 2⟯
  let K₂ : IntermediateField K₁ (RatFunc ℚ) := K₁⟮(RatFunc.X : RatFunc ℚ) ^ 3⟯
  let T : Subfield (RatFunc ℚ) := K₂.toSubfield
  have hmem_x : ((xu ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ T := by
    change ((xu ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ K₂
    rw [hxu2]
    exact IntermediateField.algebraMap_mem K₂
      ⟨(RatFunc.X : RatFunc ℚ) ^ 2, IntermediateField.mem_adjoin_simple_self _ _⟩
  have hmem_y : ((xu ^ 3 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ T := by
    change ((xu ^ 3 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ K₂
    rw [hxu3]
    exact IntermediateField.mem_adjoin_simple_self K₁ ((RatFunc.X : RatFunc ℚ) ^ 3)
  have hle1 : ∀ w ∈ ℚ⟮((xu ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ)⟯, w ∈ T := by
    intro w hw
    induction hw using IntermediateField.adjoin_induction with
    | mem _ h => rcases h with rfl; exact hmem_x
    | algebraMap r =>
      exact IntermediateField.algebraMap_mem K₂ ⟨algebraMap ℚ (RatFunc ℚ) r, K₁.algebraMap_mem r⟩
    | add _ _ _ _ ha hb => exact T.add_mem ha hb
    | inv _ _ ha => exact T.inv_mem ha
    | mul _ _ _ _ ha hb => exact T.mul_mem ha hb
  have hle2 :
      ∀ w ∈ ℚ⟮((xu ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ)⟯⟮((xu ^ 3 : (RatFunc ℚ)ˣ) : RatFunc ℚ)⟯,
        w ∈ T := by
    intro w hw
    induction hw using IntermediateField.adjoin_induction with
    | mem _ h => rcases h with rfl; exact hmem_y
    | algebraMap r => exact hle1 r r.property
    | add _ _ _ _ ha hb => exact T.add_mem ha hb
    | inv _ _ ha => exact T.inv_mem ha
    | mul _ _ _ _ ha hb => exact T.mul_mem ha hb
  exact hle2 z hz

/-- Concrete witness of `exists_algEquiv_of_bivariate_poly_eq_zero` on `RatFunc ℚ` realizing
the translation `X ↦ X + 1` from `(X^2, X^3)` to `((X + 1)^2, (X + 1)^3)`. -/
theorem exists_algEquiv_cuspidal_shift_ratFunc_rat :
    ∃ σ : RatFunc ℚ ≃ₐ[ℚ] RatFunc ℚ,
      σ (RatFunc.X ^ 2) = (RatFunc.X + 1) ^ 2 ∧
      σ (RatFunc.X ^ 3) = (RatFunc.X + 1) ^ 3 ∧
      σ • Place.infty ℚ = Place.infty ℚ ∧
      σ RatFunc.X = RatFunc.X + 1 := by
  let hF := IsFunctionField.ratFunc ℚ
  let xu : (RatFunc ℚ)ˣ := Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero
  have hx2 : poles hF (xu ^ 2) = (2 : ℤ) • WeilDivisor.ofPoint (Place.infty ℚ) := by
    rw [poles_pow, poles_X]; norm_cast
  have hy3 : poles hF (xu ^ 3) = (3 : ℤ) • WeilDivisor.ofPoint (Place.infty ℚ) := by
    rw [poles_pow, poles_X]; norm_cast
  let P : Polynomial (Polynomial ℚ) := Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3)
  have hPmon : P.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have hPdeg : P.natDegree = 2 := by
    dsimp [P]
    compute_degree!
  have hPxy : Polynomial.aeval ((xu ^ 3 : (RatFunc ℚ)ˣ) : RatFunc ℚ)
      (P.map (Polynomial.aeval ((xu ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ)).toRingHom) = 0 := by
    simp [P, xu]
    ring
  let x' : RatFunc ℚ := (RatFunc.X + 1) ^ 2
  let y' : RatFunc ℚ := (RatFunc.X + 1) ^ 3
  have hx'_eq : algebraMap (Polynomial ℚ) (RatFunc ℚ) ((Polynomial.X + 1) ^ 2) = x' := by
    simp [x', RatFunc.algebraMap_X]
  have hx'_mem : x' ∈ riemannRochSpace ((2 : ℤ) • WeilDivisor.ofPoint (Place.infty ℚ)) := by
    refine mem_riemannRochSpace_zsmul_ofPoint_infty_iff.mpr ⟨(Polynomial.X + 1) ^ 2, ?_, hx'_eq⟩
    compute_degree!
  have hx'_deg : x'.intDegree = 2 := by
    rw [← hx'_eq, RatFunc.intDegree_polynomial]
    have hnat : ((Polynomial.X + 1 : Polynomial ℚ) ^ 2).natDegree = 2 := by compute_degree!
    rw [hnat]
    rfl
  have hx'_ord : (Place.infty ℚ).ord x' = -2 := by
    rw [Place.ord_infty, hx'_deg]
  have hPx'y' : Polynomial.aeval y' (P.map (Polynomial.aeval x').toRingHom) = 0 := by
    simp [P, x', y']
    ring
  obtain ⟨σ, hσ2, hσ3, hσP⟩ :=
    exists_algEquiv_of_bivariate_poly_eq_zero hF (Place.degree_infty ℚ)
    (m := 2) (by decide : 0 < 2) (by decide : Nat.Coprime 2 3) hx2 hy3 hPmon hPdeg hPxy
    hx'_mem (by omega) (by rw [hx'_ord]; decide) hPx'y'
  have hσ2' : σ (RatFunc.X ^ 2) = (RatFunc.X + 1) ^ 2 := by simpa [xu] using hσ2
  have hσ3' : σ (RatFunc.X ^ 3) = (RatFunc.X + 1) ^ 3 := by simpa [xu] using hσ3
  have hX1_ne : (RatFunc.X + 1 : RatFunc ℚ) ≠ 0 := by
    intro h0
    have h0' : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X + 1) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) 0 := by
      simpa [RatFunc.algebraMap_X] using h0
    have hp0 : (Polynomial.X + 1 : Polynomial ℚ) = 0 := RatFunc.algebraMap_injective ℚ h0'
    have hdeg := congrArg Polynomial.natDegree hp0
    have hdeg1 : (Polynomial.X + 1 : Polynomial ℚ).natDegree = 1 := by compute_degree!
    rw [hdeg1, Polynomial.natDegree_zero] at hdeg
    exact one_ne_zero hdeg
  have hσX_ne : σ RatFunc.X ≠ 0 := by
    intro h0
    have : (RatFunc.X + 1 : RatFunc ℚ) ^ 2 = 0 := by
      rw [← hσ2', map_pow, h0, zero_pow (by decide)]
    exact hX1_ne (sq_eq_zero_iff.mp this)
  have hσX : σ RatFunc.X = RatFunc.X + 1 := by
    calc σ RatFunc.X = σ (RatFunc.X ^ 3) / σ (RatFunc.X ^ 2) := by
          rw [map_pow, map_pow, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero 2 hσX_ne)]
      _ = (RatFunc.X + 1) ^ 3 / (RatFunc.X + 1) ^ 2 := by rw [hσ3', hσ2']
      _ = RatFunc.X + 1 := by
          rw [pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero 2 hX1_ne)]
  exact ⟨σ, hσ2', hσ3', hσP, hσX⟩

end ConcreteWitnessDivisor

section ConcreteWitnessPlace

open TauCeti.Place

/-- Concrete witness of `eq_of_forall_evalAtRational_riemannRochSpace_eq` on `RatFunc ℚ`:
sections of `L((2g + 1) P_∞)` separate the places `P_{X}` and `P_{X - 1}`. -/
theorem exists_evalAtRational_riemannRochSpace_ne_X_and_X_sub_one_rat :
    let P₀ : Place ℚ (RatFunc ℚ) := infty ℚ
    let Q₁ : Place ℚ (RatFunc ℚ) := adicOfIrreducible (Polynomial.irreducible_X (R := ℚ))
    let Q₂ : Place ℚ (RatFunc ℚ) :=
      adicOfIrreducible (Polynomial.irreducible_X_sub_C (1 : ℚ))
    have hQ₁ : Q₁.degree = 1 := by simp [Q₁]
    have hQ₂ : Q₂.degree = 1 := degree_adicOfIrreducible_X_sub_C (1 : ℚ)
    have hQ₁ne : Q₁ ≠ P₀ := adicOfIrreducible_ne_infty _
    have hQ₂ne : Q₂ ≠ P₀ := adicOfIrreducible_ne_infty _
    ∃ f : riemannRochSpace (((2 * genus ℚ (RatFunc ℚ) + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P₀),
      Q₁.evalAtRational hQ₁ ⟨f.val, Divisor.mem_integers_of_mem_riemannRochSpace
        (by simp [WeilDivisor.coeff_ofPoint_of_ne hQ₁ne]) f.property⟩ ≠
      Q₂.evalAtRational hQ₂ ⟨f.val, Divisor.mem_integers_of_mem_riemannRochSpace
        (by simp [WeilDivisor.coeff_ofPoint_of_ne hQ₂ne]) f.property⟩ := by
  intro P₀ Q₁ Q₂ hQ₁ hQ₂ hQ₁ne hQ₂ne
  have hex : IsIntegrallyClosedIn ℚ (RatFunc ℚ) :=
    algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mp (algebraicClosure_ratFunc ℚ)
  have hne : Q₁ ≠ Q₂ := by
    intro heq
    have hassoc : Associated (Polynomial.X : ℚ[X]) (Polynomial.X - Polynomial.C 1) :=
      (adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mp heq
    have hdvd : (Polynomial.X : ℚ[X]) ∣ Polynomial.X - Polynomial.C 1 := hassoc.dvd
    have heval := Polynomial.eval_dvd (x := (0 : ℚ)) hdvd
    norm_num at heval
  by_contra hnot
  push Not at hnot
  exact hne (eq_of_forall_evalAtRational_riemannRochSpace_eq (IsFunctionField.ratFunc ℚ) hex
    (degree_infty ℚ) hQ₁ hQ₂ hQ₁ne hQ₂ne hnot)

end ConcreteWitnessPlace

end ConcreteWitness

end PaperLib.FunctionField
