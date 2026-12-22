module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import PaperLib.FieldTheory.Galois.LaurentIntegerValues
import PaperLib.FieldTheory.Galois.SmoothBranchConvergence
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import TauCeti.Algebra.Polynomial.Bivariate.Basic
import TauCeti.Algebra.Polynomial.Bivariate.Evaluation
import TauCeti.Algebra.Polynomial.Bivariate.PowerGraphs
import TauCeti.Algebra.Polynomial.Bivariate.SchwartzZippel
import TauCeti.Algebra.Polynomial.Bivariate.Specialization
import TauCeti.Algebra.Polynomial.Bivariate.Vanishing

/-!
# Hilbert's Irreducibility Theorem over `ℚ`

This module proves Hilbert's irreducibility theorem over `ℚ`
(`PaperLib.FieldTheory.Galois.exists_irreducible_eval_rat`)
entirely under standard Lean axioms, via the analytic power-series and divided-difference method of
Hilbert (1892), Dörge (1926), and Fried–Jarden (*Field Arithmetic*, Chapter 13).

## Main declarations

- `PaperLib.FieldTheory.Galois.exists_irreducible_eval_rat`: for any monic polynomial `G ∈ ℚ[T][Y]`
  that is irreducible over `RatFunc ℚ` and any nonzero `R ∈ ℚ[T]`, there exists `a : ℚ` with
  `R.eval a ≠ 0` such that `G(a, Y) ∈ Polynomial ℚ` is irreducible over `ℚ`.
-/

public section

open Polynomial
open scoped Polynomial.Bivariate

namespace PaperLib.FieldTheory.Galois

/-! ### 3. Hilbert's Irreducibility Theorem over `ℚ` -/

section HilbertRat

private lemma coeff_finset_sum_eq {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]

private lemma eval_finset_sum_eq {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R[X])
    (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  rw [← coe_evalRingHom, map_sum]

private noncomputable def affineAlgEquiv {F : Type*} [Field F] {c : F} (hc : c ≠ 0) (t : F) :
    F[X] ≃ₐ[F] F[X] :=
  AlgEquiv.ofAlgHom
    (Polynomial.aeval (C c * X + C t))
    (Polynomial.aeval (C c⁻¹ * (X - C t)))
    (by
      apply Polynomial.algHom_ext
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, aeval_X, map_mul,
        aeval_C, algebraMap_eq, map_sub]
      rw [add_sub_cancel_right, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul])
    (by
      apply Polynomial.algHom_ext
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, aeval_X, map_add,
        map_mul, aeval_C, algebraMap_eq]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul, sub_add_cancel])

private lemma affineAlgEquiv_apply {F : Type*} [Field F] {c : F} (hc : c ≠ 0) (t : F)
    (p : F[X]) : affineAlgEquiv hc t p = p.comp (C c * X + C t) := by
  change aeval (C c * X + C t) p = p.comp (C c * X + C t)
  rw [Polynomial.aeval_def, Polynomial.comp]
  rfl

private lemma exists_eval_separable_of_irreducible_ratFunc {G : ℚ[X][Y]}
    (_hG_monic : G.Monic) (hG_irr : Irreducible (G.map (algebraMap ℚ[X] (RatFunc ℚ)))) :
    ∃ t₀ : ℚ, (G.map (evalRingHom t₀)).Separable := by
  set φ := algebraMap ℚ[X] (RatFunc ℚ)
  have hsep : (G.map φ).Separable := hG_irr.separable
  have hcop : IsCoprime (G.map φ) (derivative (G.map φ)) := hsep
  rcases hcop with ⟨U, V, hUV⟩
  -- Clear denominators of `U` and `V` in `ℚ[X]`
  let denomPoly : Polynomial (RatFunc ℚ) → ℚ[X] :=
    fun P ↦ ∏ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).denom
  have hdenom_ne : ∀ P : Polynomial (RatFunc ℚ), denomPoly P ≠ 0 := fun P ↦
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ RatFunc.denom_ne_zero (P.coeff i)
  let liftClear : ∀ P : Polynomial (RatFunc ℚ),
      ∃ P₀ : ℚ[X][Y], P₀.map φ = C (φ (denomPoly P)) * P := fun P ↦ by
    have hcoeff : ∀ i, ∃ c : ℚ[X], φ c = φ (denomPoly P) * P.coeff i := fun i ↦ by
      by_cases hi : i ≤ P.natDegree
      · have hdvd : (P.coeff i).denom ∣ denomPoly P :=
          Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))
        rcases hdvd with ⟨q, hq⟩
        refine ⟨q * (P.coeff i).num, ?_⟩
        rw [map_mul, hq, map_mul, mul_comm (φ (P.coeff i).denom), mul_assoc]
        congr 1
        have hnd := (RatFunc.num_div_denom (P.coeff i)).symm
        have hd0 : φ (P.coeff i).denom ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr
            (RatFunc.denom_ne_zero _)
        conv_rhs => arg 2; rw [hnd]
        rw [mul_div_cancel₀ _ hd0]
      · refine ⟨0, ?_⟩
        rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, map_zero]
    choose c hc using hcoeff
    refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), monomial i (c i), ?_⟩
    ext k
    rw [coeff_map, coeff_C_mul, coeff_finset_sum_eq]
    by_cases hk : k ≤ P.natDegree
    · rw [Finset.sum_eq_single k]
      · simp [hc k]
      · intro j _ hne; simp [coeff_monomial, hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [Finset.sum_eq_zero (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]),
        map_zero, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  obtain ⟨U₀, hU₀⟩ := liftClear U
  obtain ⟨V₀, hV₀⟩ := liftClear V
  set d : ℚ[X] := denomPoly U * denomPoly V
  have hd_ne : d ≠ 0 := mul_ne_zero (hdenom_ne U) (hdenom_ne V)
  have hbez : (C (denomPoly V) * U₀) * G + (C (denomPoly U) * V₀) * derivative G = C d := by
    have hmap : ((C (denomPoly V) * U₀) * G + (C (denomPoly U) * V₀) * derivative G).map φ =
        (C d).map φ := by
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hU₀, hV₀,
        ← derivative_map]
      have : C (φ (denomPoly V)) * (C (φ (denomPoly U)) * U) * G.map φ +
          C (φ (denomPoly U)) * (C (φ (denomPoly V)) * V) * derivative (G.map φ) =
          C (φ (denomPoly U * denomPoly V)) * (U * G.map φ + V * derivative (G.map φ)) := by
        rw [map_mul, map_mul]; ring
      rw [this, hUV, mul_one]
    exact Polynomial.map_injective φ (IsFractionRing.injective ℚ[X] (RatFunc ℚ)) hmap
  -- Pick `t₀ : ℚ` with `d.eval t₀ ≠ 0`
  have hinf : (Set.univ : Set ℚ).Infinite := Set.infinite_univ
  obtain ⟨t₀, -, ht₀⟩ := (hinf.sdiff (d.roots.toFinset.finite_toSet)).nonempty
  have hdt₀ : d.eval t₀ ≠ 0 := by
    intro h0
    exact ht₀ (Multiset.mem_toFinset.mpr ((mem_roots hd_ne).mpr h0))
  refine ⟨t₀, ?_⟩
  have hev := congrArg (Polynomial.map (evalRingHom t₀)) hbez
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map,
    coe_evalRingHom] at hev
  refine ⟨C (d.eval t₀)⁻¹ * ((C (denomPoly V) * U₀).map (evalRingHom t₀)),
    C (d.eval t₀)⁻¹ * ((C (denomPoly U) * V₀).map (evalRingHom t₀)), ?_⟩
  have : C (d.eval t₀)⁻¹ * (C (denomPoly V) * U₀).map (evalRingHom t₀) * G.map (evalRingHom t₀) +
      C (d.eval t₀)⁻¹ * (C (denomPoly U) * V₀).map (evalRingHom t₀) *
        derivative (G.map (evalRingHom t₀)) =
      C (d.eval t₀)⁻¹ * ((C (denomPoly V) * U₀).map (evalRingHom t₀) * G.map (evalRingHom t₀) +
        (C (denomPoly U) * V₀).map (evalRingHom t₀) * derivative (G.map (evalRingHom t₀))) := by
    ring
  rw [this, show (C (denomPoly V) * U₀).map (evalRingHom t₀) =
      C ((denomPoly V).eval t₀) * U₀.map (evalRingHom t₀) by simp,
    show (C (denomPoly U) * V₀).map (evalRingHom t₀) =
      C ((denomPoly U).eval t₀) * V₀.map (evalRingHom t₀) by simp,
    hev, ← C_mul, inv_mul_cancel₀ hdt₀, C_1]

/-- Integral scaling of a monic polynomial `G₁ ∈ ℚ[X][Y]` by `c ∈ ℕ⁺`:
`(scalePoly G₁ c).coeff j = c ^ (G₁.natDegree - j) * G₁.coeff j`. -/
private noncomputable def scaleBiv (G₁ : ℚ[X][Y]) (c : ℕ) : ℚ[X][Y] :=
  ∑ j ∈ Finset.range (G₁.natDegree + 1),
    monomial j (C ((c : ℚ) ^ (G₁.natDegree - j)) * G₁.coeff j)

private lemma coeff_scaleBiv (G₁ : ℚ[X][Y]) (c j : ℕ) :
    (scaleBiv G₁ c).coeff j =
      if j ≤ G₁.natDegree then C ((c : ℚ) ^ (G₁.natDegree - j)) * G₁.coeff j else 0 := by
  simp only [scaleBiv, coeff_finset_sum_eq, coeff_monomial]
  by_cases hj : j ≤ G₁.natDegree
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    exact Finsupp.single_eq_of_ne (by omega)

private lemma natDegree_scaleBiv {G₁ : ℚ[X][Y]} (hG₁ : G₁.Monic) (c : ℕ) :
    (scaleBiv G₁ c).natDegree = G₁.natDegree := by
  have hle : (scaleBiv G₁ c).natDegree ≤ G₁.natDegree := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [coeff_scaleBiv]
    simp only [show ¬ k ≤ G₁.natDegree by omega, ↓reduceIte]
  have hlead : (scaleBiv G₁ c).coeff G₁.natDegree = 1 := by
    rw [coeff_scaleBiv]; simp [hG₁.coeff_natDegree]
  exact le_antisymm hle (le_natDegree_of_ne_zero (by rw [hlead]; exact one_ne_zero))

private lemma monic_scaleBiv {G₁ : ℚ[X][Y]} (hG₁ : G₁.Monic) (c : ℕ) :
    (scaleBiv G₁ c).Monic := by
  rw [Monic, leadingCoeff, natDegree_scaleBiv hG₁ c, coeff_scaleBiv]; simp [hG₁.coeff_natDegree]

private lemma comp_C_mul_X_scaleBiv {R : Type*} [CommRing R] (f : R[X]) (c : R) (n : ℕ)
    (hdeg : f.natDegree ≤ n) :
    (∑ j ∈ Finset.range (n + 1), monomial j (c ^ (n - j) * f.coeff j)).comp (C c * X) =
      C (c ^ n) * f := by
  ext k
  rw [Polynomial.sum_comp]
  simp only [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_finset_sum_eq,
    coeff_C_mul, coeff_X_pow]
  by_cases hk : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, mul_one]
      rw [mul_comm (c ^ (n - k)), mul_assoc, ← pow_add, Nat.sub_add_cancel hk, mul_comm]
    · intro j _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [Finset.sum_eq_zero (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        simp only [show k ≠ j by omega, ↓reduceIte, mul_zero]),
      coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

private lemma irreducible_scale_iff {F : Type*} [Field F] {p : F[X]} {c : F} (hc : c ≠ 0)
    (n : ℕ) (hdeg : p.natDegree ≤ n) :
    Irreducible (∑ j ∈ Finset.range (n + 1), monomial j (c ^ (n - j) * p.coeff j)) ↔
      Irreducible p := by
  set q := ∑ j ∈ Finset.range (n + 1), monomial j (c ^ (n - j) * p.coeff j)
  let σ : F[X] ≃ₐ[F] F[X] := affineAlgEquiv hc 0
  have hσ : ∀ g : F[X], σ g = g.comp (C c * X) := fun g ↦ by
    rw [affineAlgEquiv_apply, C_0, add_zero]
  have hqσ : σ q = C (c ^ n) * p := by
    rw [hσ, comp_C_mul_X_scaleBiv p c n hdeg]
  have hu : IsUnit (C (c ^ n)) := isUnit_C.mpr (pow_ne_zero n hc).isUnit
  rw [← MulEquiv.irreducible_iff σ.toMulEquiv (x := q)]
  change Irreducible (σ q) ↔ Irreducible p
  rw [hqσ, mul_comm]
  exact (associated_mul_unit_left p (C (c ^ n)) hu).irreducible_iff

private lemma separable_scale_iff {F : Type*} [Field F] {p : F[X]} {c : F} (hc : c ≠ 0)
    (n : ℕ) (hdeg : p.natDegree ≤ n) :
    (∑ j ∈ Finset.range (n + 1), monomial j (c ^ (n - j) * p.coeff j)).Separable ↔
      p.Separable := by
  set q := ∑ j ∈ Finset.range (n + 1), monomial j (c ^ (n - j) * p.coeff j)
  let σ : F[X] ≃ₐ[F] F[X] := affineAlgEquiv hc 0
  have hσ : ∀ g : F[X], σ g = g.comp (C c * X) := fun g ↦ by
    rw [affineAlgEquiv_apply, C_0, add_zero]
  have hqσ : σ q = C (c ^ n) * p := by
    rw [hσ, comp_C_mul_X_scaleBiv p c n hdeg]
  have hderiv : ∀ g : F[X], derivative (σ g) = C c * σ (derivative g) := fun g ↦ by
    rw [hσ, hσ, derivative_comp, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X, mul_one, mul_comm]
  constructor
  · rintro ⟨a, b, hab⟩
    have h1 := congrArg σ hab
    rw [map_add, map_mul, map_mul, map_one, hqσ] at h1
    have h2 : derivative (C (c ^ n) * p) = C (c ^ n) * derivative p := by
      rw [derivative_mul, derivative_C, zero_mul, zero_add]
    have h3 : σ (derivative q) = C c⁻¹ * C (c ^ n) * derivative p := by
      have hd := hderiv q
      rw [hqσ, h2] at hd
      have := congrArg (C c⁻¹ * ·) hd
      simpa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc] using this.symm
    rw [h3] at h1
    exact ⟨σ a * C (c ^ n), σ b * (C c⁻¹ * C (c ^ n)), by linear_combination h1⟩
  · rintro ⟨a, b, hab⟩
    have h1 : (σ.symm (C (c ^ n)⁻¹ * a)) * q +
        (σ.symm (C (c ^ n)⁻¹ * C c * b)) * derivative q = 1 := by
      apply σ.injective
      simp only [map_add, map_mul, map_one, σ.apply_symm_apply, hqσ]
      have hd := hderiv q
      rw [hqσ, derivative_mul, derivative_C, zero_mul, zero_add] at hd
      have h3 : C c * σ (derivative q) = C (c ^ n) * derivative p := hd.symm
      have hinv : C (c ^ n)⁻¹ * C (c ^ n) = (1 : F[X]) := by
        rw [← C_mul, inv_mul_cancel₀ (pow_ne_zero n hc), C_1]
      calc C (c ^ n)⁻¹ * a * (C (c ^ n) * p) +
            C (c ^ n)⁻¹ * C c * b * σ (derivative q)
          = (C (c ^ n)⁻¹ * C (c ^ n)) * (a * p) +
            C (c ^ n)⁻¹ * b * (C c * σ (derivative q)) := by ring
        _ = 1 * (a * p) + C (c ^ n)⁻¹ * b * (C (c ^ n) * derivative p) := by rw [hinv, h3]
        _ = a * p + (C (c ^ n)⁻¹ * C (c ^ n)) * (b * derivative p) := by ring
        _ = a * p + b * derivative p := by rw [hinv, one_mul]
        _ = 1 := hab
    exact ⟨_, _, h1⟩

private lemma exists_shift_int_model {G : ℚ[X][Y]} (hG_monic : G.Monic)
    (hG_irr : Irreducible (G.map (algebraMap ℚ[X] (RatFunc ℚ)))) (t₀ : ℚ)
    (ht₀_sep : (G.map (evalRingHom t₀)).Separable) :
    ∃ (G₂ : ℤ[X][Y]) (c : ℕ), 0 < c ∧ G₂.Monic ∧ G₂.natDegree = G.natDegree ∧
      Irreducible ((G₂.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).map
        (algebraMap ℚ[X] (RatFunc ℚ))) ∧
      ((G₂.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).map (evalRingHom 0)).Separable ∧
      (∀ u : ℚ,
        Irreducible ((G₂.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).map (evalRingHom u)) ↔
          Irreducible (G.map (evalRingHom (t₀ + u)))) := by
  -- Step 1: shift `T ↦ t₀ + U` via `σ_shift : ℚ[X] ≃ₐ[ℚ] ℚ[X]`
  let σ : ℚ[X] ≃ₐ[ℚ] ℚ[X] := affineAlgEquiv one_ne_zero t₀
  have hσ_apply : ∀ p : ℚ[X], σ p = p.comp (X + C t₀) := fun p ↦ by
    rw [affineAlgEquiv_apply, C_1, one_mul]
  have heval_σ : ∀ (p : ℚ[X]) (u : ℚ), (σ p).eval u = p.eval (t₀ + u) := fun p u ↦ by
    rw [hσ_apply, eval_comp, eval_add, eval_X, eval_C, add_comm]
  let G₁ : ℚ[X][Y] := G.map σ.toRingHom
  have hG₁_monic : G₁.Monic := hG_monic.map σ.toRingHom
  have hG₁_deg : G₁.natDegree = G.natDegree := hG_monic.natDegree_map σ.toRingHom
  have hG₁_eval : ∀ u : ℚ, G₁.map (evalRingHom u) = G.map (evalRingHom (t₀ + u)) := fun u ↦ by
    dsimp only [G₁]
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext fun p ↦ heval_σ p u
  -- Irreducibility of `G₁` over `RatFunc ℚ`
  have hG₁_irr : Irreducible (G₁.map (algebraMap ℚ[X] (RatFunc ℚ))) := by
    have hmem : ∀ y : nonZeroDivisors ℚ[X],
        IsUnit (((algebraMap ℚ[X] (RatFunc ℚ)).comp σ.toRingHom) y) := fun y ↦
      IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr
        ((map_ne_zero_iff σ.toRingHom σ.injective).mpr (nonZeroDivisors.ne_zero y.property)))
    have hmem' : ∀ y : nonZeroDivisors ℚ[X],
        IsUnit (((algebraMap ℚ[X] (RatFunc ℚ)).comp σ.symm.toRingHom) y) := fun y ↦
      IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr
        ((map_ne_zero_iff σ.symm.toRingHom σ.symm.injective).mpr
            (nonZeroDivisors.ne_zero y.property)))
    let fRF : RatFunc ℚ →+* RatFunc ℚ := IsLocalization.lift hmem
    let gRF : RatFunc ℚ →+* RatFunc ℚ := IsLocalization.lift hmem'
    have hfg : fRF.comp gRF = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors ℚ[X])
      apply RingHom.ext; intro p
      simp [fRF, gRF, IsLocalization.lift_eq]
    have hgf : gRF.comp fRF = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors ℚ[X])
      apply RingHom.ext; intro p
      simp [fRF, gRF, IsLocalization.lift_eq]
    let σRF : RatFunc ℚ ≃+* RatFunc ℚ := RingEquiv.ofRingHom fRF gRF hfg hgf
    have hcomm : σRF.toRingHom.comp (algebraMap ℚ[X] (RatFunc ℚ)) =
        (algebraMap ℚ[X] (RatFunc ℚ)).comp σ.toRingHom :=
      RingHom.ext fun p ↦ IsLocalization.lift_eq hmem p
    have hmap : G₁.map (algebraMap ℚ[X] (RatFunc ℚ)) =
        (G.map (algebraMap ℚ[X] (RatFunc ℚ))).map σRF.toRingHom := by
      dsimp only [G₁]
      rw [Polynomial.map_map, Polynomial.map_map, hcomm]
    rw [hmap]
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv σRF).toMulEquiv).mpr hG_irr
  -- Step 2: pick `c > 0` clearing all denominators of all coefficients of `G₁`
  set D := G₁.natDegree
  set N := (Finset.range (D + 1)).sup fun j ↦ (G₁.coeff j).natDegree
  let c : ℕ := ∏ j ∈ Finset.range (D + 1), ∏ i ∈ Finset.range (N + 1), ((G₁.coeff j).coeff i).den
  have hc_pos : 0 < c := by
    refine Finset.prod_pos fun j _ ↦ Finset.prod_pos fun i _ ↦ Rat.den_pos _
  have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  have hc_int : ∀ j i, ∃ z : ℤ, (c : ℚ) * (G₁.coeff j).coeff i = (z : ℚ) := fun j i ↦ by
    by_cases hj : j ≤ D
    · by_cases hi : i ≤ N
      · have hdvd1 : ((G₁.coeff j).coeff i).den ∣
            ∏ i' ∈ Finset.range (N + 1), ((G₁.coeff j).coeff i').den :=
          Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))
        have hdvd2 : (∏ i' ∈ Finset.range (N + 1), ((G₁.coeff j).coeff i').den) ∣ c :=
          Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))
        obtain ⟨k, hk⟩ := dvd_trans hdvd1 hdvd2
        refine ⟨(k : ℤ) * ((G₁.coeff j).coeff i).num, ?_⟩
        rw [hk, Nat.cast_mul, mul_comm _ (k : ℚ), mul_assoc, Int.cast_mul, Int.cast_natCast]
        congr 1
        rw [mul_comm]
        exact Rat.mul_den_eq_num _
      · have hdegj : (G₁.coeff j).natDegree ≤ N :=
          Finset.le_sup (f := fun k ↦ (G₁.coeff k).natDegree) (Finset.mem_range.mpr (by omega))
        rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
        exact ⟨0, by simp⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : G₁.natDegree < j), coeff_zero, mul_zero]
      exact ⟨0, by simp⟩
  -- Build `G₂ : ℤ[X][Y]` lifting `scaleBiv G₁ c`
  have hlift_coeff : ∀ j, ∃ q : ℤ[X],
      q.map (Int.castRingHom ℚ) = (scaleBiv G₁ c).coeff j := fun j ↦ by
    rw [coeff_scaleBiv]
    by_cases hj : j ≤ D
    · simp only [D, hj, ↓reduceIte]
      rcases eq_or_ne j D with rfl | hne
      · refine ⟨1, ?_⟩
        rw [Nat.sub_self, pow_zero, C_1, one_mul, hG₁_monic.coeff_natDegree, Polynomial.map_one]
      · have hpos : 1 ≤ D - j := by omega
        have hlift_i : ∀ i, ∃ z : ℤ,
            (C ((c : ℚ) ^ (D - j)) * G₁.coeff j).coeff i = (z : ℚ) := fun i ↦ by
          rw [coeff_C_mul]
          obtain ⟨z, hz⟩ := hc_int j i
          refine ⟨(c : ℤ) ^ (D - j - 1) * z, ?_⟩
          rw [show D - j = (D - j - 1) + 1 by omega, pow_succ, mul_assoc, hz]
          push_cast; ring
        choose z hz using hlift_i
        refine ⟨∑ i ∈ Finset.range (N + 1), monomial i (z i), ?_⟩
        ext i
        rw [coeff_map, coeff_finset_sum_eq]
        by_cases hi : i ≤ N
        · rw [Finset.sum_eq_single i]
          · rw [coeff_monomial, Finsupp.single_eq_same]
            exact (hz i).symm
          · intro k _ hnek; rw [coeff_monomial, Finsupp.single_eq_of_ne hnek.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [Finset.sum_eq_zero (fun k hk ↦ by
              rw [Finset.mem_range] at hk
              rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]),
            map_zero]
          have hdegj : (G₁.coeff j).natDegree ≤ N :=
            Finset.le_sup (f := fun k ↦ (G₁.coeff k).natDegree) (Finset.mem_range.mpr (by omega))
          rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    · simp only [D, hj, ↓reduceIte]
      exact ⟨0, Polynomial.map_zero _⟩
  choose g₂ hg₂ using hlift_coeff
  let G₂ : ℤ[X][Y] := ∑ j ∈ Finset.range (D + 1), monomial j (g₂ j)
  have hG₂_map : G₂.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) = scaleBiv G₁ c := by
    ext j
    rw [coeff_map]
    simp only [G₂, coeff_finset_sum_eq]
    by_cases hj : j ≤ D
    · rw [Finset.sum_eq_single j]
      · simp [hg₂ j]
      · intro k _ hne; rw [coeff_monomial, Finsupp.single_eq_of_ne hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [Finset.sum_eq_zero (fun k hk ↦ by
          rw [Finset.mem_range] at hk
          rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]),
        map_zero, coeff_scaleBiv]
      simp only [D, hj, ↓reduceIte]
  have hinj_Z : Function.Injective (Polynomial.mapRingHom (Int.castRingHom ℚ)) :=
    Polynomial.map_injective _ Int.cast_injective
  have hG₂_monic : G₂.Monic := by
    have hmap_monic : (G₂.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).Monic := by
      rw [hG₂_map]; exact monic_scaleBiv hG₁_monic c
    rw [Monic, leadingCoeff]
    have hdeg : (G₂.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).natDegree = G₂.natDegree :=
      natDegree_map_eq_of_injective hinj_Z G₂
    apply hinj_Z
    rw [map_one, ← coeff_map, ← hdeg]
    exact hmap_monic.coeff_natDegree
  have hG₂_deg : G₂.natDegree = G.natDegree := by
    have h1 := natDegree_map_eq_of_injective hinj_Z G₂
    rw [← h1, hG₂_map, natDegree_scaleBiv hG₁_monic c]
    exact hG₁_deg
  have hscale_eval : ∀ u : ℚ,
      (scaleBiv G₁ c).map (evalRingHom u) =
        ∑ j ∈ Finset.range (D + 1),
          monomial j ((c : ℚ) ^ (D - j) * (G₁.map (evalRingHom u)).coeff j) := fun u ↦ by
    ext j
    rw [coeff_map, coeff_scaleBiv, coeff_finset_sum_eq]
    by_cases hj : j ≤ D
    · simp only [D, hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp [coeff_map]
      · intro k _ hne; rw [coeff_monomial, Finsupp.single_eq_of_ne hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [D, hj, ↓reduceIte, map_zero]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]
  have hscale_RF : (scaleBiv G₁ c).map (algebraMap ℚ[X] (RatFunc ℚ)) =
      ∑ j ∈ Finset.range (D + 1),
        monomial j ((algebraMap ℚ (RatFunc ℚ) (c : ℚ)) ^ (D - j) *
          (G₁.map (algebraMap ℚ[X] (RatFunc ℚ))).coeff j) := by
    ext j
    rw [coeff_map, coeff_scaleBiv, coeff_finset_sum_eq]
    by_cases hj : j ≤ D
    · simp only [D, hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp [coeff_map, IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ)]
      · intro k _ hne; rw [coeff_monomial, Finsupp.single_eq_of_ne hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [D, hj, ↓reduceIte, map_zero]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]
  refine ⟨G₂, c, hc_pos, hG₂_monic, hG₂_deg, ?_, ?_, ?_⟩
  · rw [hG₂_map, hscale_RF]
    have hcRF : (algebraMap ℚ (RatFunc ℚ) (c : ℚ)) ≠ 0 := by
      simpa using hc_ne
    have hdegRF : (G₁.map (algebraMap ℚ[X] (RatFunc ℚ))).natDegree ≤ D := natDegree_map_le
    exact (irreducible_scale_iff hcRF D hdegRF).mpr hG₁_irr
  · rw [hG₂_map, hscale_eval 0]
    have hdeg0 : (G₁.map (evalRingHom 0)).natDegree ≤ D := natDegree_map_le
    rw [separable_scale_iff hc_ne D hdeg0, hG₁_eval 0, add_zero]
    exact ht₀_sep
  · intro u
    rw [hG₂_map, hscale_eval u]
    have hdegu : (G₁.map (evalRingHom u)).natDegree ≤ D := natDegree_map_le
    rw [irreducible_scale_iff hc_ne D hdegu, hG₁_eval u]

/-- Gauss's lemma for `G₂(1/n, Y)`: if `G₂ ∈ ℤ[X][Y]` is monic with `X`-degree `≤ N`, and
`G₂(1/n, Y) = H₁(Y) * H₂(Y)` for monic `H₁, H₂ ∈ Polynomial ℚ` of degrees `r, D - r`, then for
every `k ≤ r`, `(n : ℚ) ^ (N * (r - k)) * H₁.coeff k` is an integer. -/
private lemma exists_int_pow_mul_coeff_of_dvd_eval_inv {G₂ : ℤ[X][Y]} (hG₂_monic : G₂.Monic)
    {N : ℕ} (hN : ∀ j, (G₂.coeff j).natDegree ≤ N) {n : ℕ} (hn : 1 ≤ n)
    {H₁ : Polynomial ℚ} (hH₁_monic : H₁.Monic)
    (hdvd : H₁ ∣ (G₂.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).map
      (evalRingHom ((n : ℚ)⁻¹))) :
    ∀ k ≤ H₁.natDegree, ∃ z : ℤ, ((n : ℚ) ^ (N * (H₁.natDegree - k))) * H₁.coeff k = (z : ℚ) := by
  set D := G₂.natDegree
  set r := H₁.natDegree
  set G_n : Polynomial ℚ := (G₂.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).map
    (evalRingHom ((n : ℚ)⁻¹))
  have hG_n_monic : G_n.Monic :=
    (hG₂_monic.map _).map _
  have hG_n_deg : G_n.natDegree = D := by
    rw [Monic.natDegree_map (hG₂_monic.map _), Monic.natDegree_map hG₂_monic]
  set c : ℚ := (n : ℚ) ^ N
  have hc_ne : c ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr (by omega))
  -- Build scaled polynomial `G_scaled ∈ Polynomial ℤ` lifting `∑ j ≤ D, c^{D-j} G_n.coeff j Y^j`
  have hG_int : ∀ j ≤ D, ∃ z : ℤ, c ^ (D - j) * G_n.coeff j = (z : ℚ) := fun j hj ↦ by
    rcases eq_or_ne j D with rfl | hne
    · refine ⟨1, ?_⟩
      rw [Nat.sub_self, pow_zero, one_mul, ← hG_n_deg, hG_n_monic.coeff_natDegree, Int.cast_one]
    · have h1 : 1 ≤ D - j := by omega
      have hcoeff : G_n.coeff j = ((G₂.coeff j).map (Int.castRingHom ℚ)).eval ((n : ℚ)⁻¹) := by
        simp [G_n, coeff_map]
      rw [hcoeff, eval_eq_sum_range' (lt_of_le_of_lt natDegree_map_le
        (Nat.lt_succ_of_le (hN j))), Nat.succ_eq_add_one]
      have hpow_split : c ^ (D - j) = c ^ (D - j - 1) * (n : ℚ) ^ N := by
        dsimp only [c]
        conv_lhs => rw [show D - j = (D - j - 1) + 1 by omega, pow_succ]
      rw [hpow_split, mul_assoc, Finset.mul_sum]
      refine ⟨((n : ℤ) ^ N) ^ (D - j - 1) *
        ∑ i ∈ Finset.range (N + 1), (G₂.coeff j).coeff i * (n : ℤ) ^ (N - i), ?_⟩
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [coeff_map, inv_pow, ← mul_assoc, mul_comm ((n : ℚ) ^ N), mul_assoc]
      have hsub : (n : ℚ) ^ N * ((n : ℚ) ^ i)⁻¹ = (n : ℚ) ^ (N - i) := by
        conv_lhs => rw [show N = (N - i) + i by omega, pow_add]
        rw [mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero i (Nat.cast_ne_zero.mpr (by omega))), mul_one]
      rw [hsub]
      simp
  choose gZ hgZ using hG_int
  let G_Z : Polynomial ℤ := ∑ j ∈ Finset.range (D + 1), monomial j (if h : j ≤ D then gZ j h else 0)
  have hGZ_map : G_Z.map (algebraMap ℤ ℚ) =
      ∑ j ∈ Finset.range (D + 1), monomial j (c ^ (D - j) * G_n.coeff j) := by
    ext j
    rw [coeff_map, coeff_finset_sum_eq, coeff_finset_sum_eq]
    by_cases hj : j ≤ D
    · rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
      · simp [hj, hgZ j hj]
      · intro k _ hne; rw [coeff_monomial, Finsupp.single_eq_of_ne hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · intro k _ hne; rw [coeff_monomial, Finsupp.single_eq_of_ne hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [Finset.sum_eq_zero (fun k hk ↦ by
            rw [Finset.mem_range] at hk
            rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]),
        Finset.sum_eq_zero (fun k hk ↦ by
            rw [Finset.mem_range] at hk
            rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]),
        map_zero]
  have hGZ_monic : G_Z.Monic := by
    have hmap_monic : (G_Z.map (algebraMap ℤ ℚ)).Monic := by
      rw [hGZ_map]
      have hdeg_eq : (∑ j ∈ Finset.range (D + 1), monomial j (c ^ (D - j) * G_n.coeff j)).natDegree
          = D := by
        refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
          (le_natDegree_of_ne_zero ?_)
        · rw [coeff_finset_sum_eq]
          exact Finset.sum_eq_zero fun j hj ↦ by
            rw [Finset.mem_range] at hj
            rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]
        · rw [coeff_finset_sum_eq, Finset.sum_eq_single D]
          · simp [← hG_n_deg, hG_n_monic.coeff_natDegree]
          · intro k _ hne; rw [coeff_monomial, Finsupp.single_eq_of_ne hne.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self D)) hnot
      rw [Monic, leadingCoeff, hdeg_eq, coeff_finset_sum_eq, Finset.sum_eq_single D]
      · simp [← hG_n_deg, hG_n_monic.coeff_natDegree]
      · intro k _ hne; rw [coeff_monomial, Finsupp.single_eq_of_ne hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self D)) hnot
    rw [Monic, leadingCoeff]
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_one, ← show (algebraMap ℤ ℚ) (G_Z.coeff G_Z.natDegree) =
        (G_Z.coeff G_Z.natDegree : ℚ) from rfl, ← coeff_map,
      ← natDegree_map_eq_of_injective (f := algebraMap ℤ ℚ) (Int.cast_injective (α := ℚ)) G_Z]
    exact hmap_monic.coeff_natDegree
  -- Scale `H₁` similarly and show it divides `G_Z.map (algebraMap ℤ ℚ)`
  let H_sc : Polynomial ℚ := ∑ j ∈ Finset.range (r + 1), monomial j (c ^ (r - j) * H₁.coeff j)
  have hH_sc_monic : H_sc.Monic := by
    have hdeg_eq : H_sc.natDegree = r := by
      refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
        (le_natDegree_of_ne_zero ?_)
      · rw [coeff_finset_sum_eq]
        exact Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_range] at hj
          rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]
      · rw [coeff_finset_sum_eq, Finset.sum_eq_single r]
        · simp [r, hH₁_monic.coeff_natDegree]
        · intro k _ hne; rw [coeff_monomial, Finsupp.single_eq_of_ne hne.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hnot
    rw [Monic, leadingCoeff, hdeg_eq, coeff_finset_sum_eq, Finset.sum_eq_single r]
    · simp [r, hH₁_monic.coeff_natDegree]
    · intro k _ hne; rw [coeff_monomial, Finsupp.single_eq_of_ne hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hnot
  have hH_sc_dvd : H_sc ∣ G_Z.map (algebraMap ℤ ℚ) := by
    let σ : Polynomial ℚ ≃ₐ[ℚ] Polynomial ℚ := affineAlgEquiv hc_ne 0
    have hσ : ∀ g : Polynomial ℚ, σ g = g.comp (C c * X) := fun g ↦ by
      rw [affineAlgEquiv_apply, C_0, add_zero]
    have hdvd_iff : H_sc ∣ G_Z.map (algebraMap ℤ ℚ) ↔ σ H_sc ∣ σ (G_Z.map (algebraMap ℤ ℚ)) :=
      ⟨fun h ↦ _root_.map_dvd σ h, fun ⟨u, hu⟩ ↦ ⟨σ.symm u, by
        apply σ.injective; rw [map_mul, σ.apply_symm_apply, hu]⟩⟩
    rw [hdvd_iff, hσ, hσ, hGZ_map,
      comp_C_mul_X_scaleBiv G_n c D hG_n_deg.le, comp_C_mul_X_scaleBiv H₁ c r le_rfl]
    rcases hdvd with ⟨H₂, hH₂⟩
    refine ⟨C (c ^ D * (c ^ r)⁻¹) * H₂, ?_⟩
    rw [hH₂]
    have hcr : C (c ^ r) * C ((c ^ r)⁻¹) = (1 : Polynomial ℚ) := by
      rw [← C_mul, mul_inv_cancel₀ (pow_ne_zero r hc_ne), C_1]
    calc C (c ^ D) * (H₁ * H₂)
        = C (c ^ D) * 1 * (H₁ * H₂) := by rw [mul_one]
      _ = C (c ^ D) * (C (c ^ r) * C ((c ^ r)⁻¹)) * (H₁ * H₂) := by rw [hcr]
      _ = C (c ^ r) * H₁ * (C (c ^ D * (c ^ r)⁻¹) * H₂) := by rw [C_mul]; ring
  -- Apply Gauss's lemma (`IsIntegrallyClosed.eq_map_mul_C_of_dvd`)!
  obtain ⟨H_Z, hHZ⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hGZ_monic hH_sc_dvd
  rw [hH_sc_monic.leadingCoeff, C_1, mul_one] at hHZ
  intro k hk
  refine ⟨H_Z.coeff k, ?_⟩
  have hck := congrArg (fun P : Polynomial ℚ ↦ P.coeff k) hHZ
  rw [coeff_map] at hck
  simp only [H_sc, coeff_finset_sum_eq] at hck
  rw [Finset.sum_eq_single k] at hck
  · rw [coeff_monomial, Finsupp.single_eq_same] at hck
    rw [show (n : ℚ) ^ (N * (r - k)) = c ^ (r - k) by dsimp only [c]; rw [pow_mul], ← hck]
    rfl
  · intro j _ hne; rw [coeff_monomial, Finsupp.single_eq_of_ne hne.symm]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma eval_zero_eval_C (P : ℂ[X][Y]) (z : ℂ) :
    (P.eval (C z)).eval 0 = (P.map (evalRingHom 0)).eval z := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb => simp [ha, hb]
  | monomial n c => simp [eval_monomial, Polynomial.map_monomial]

/-- **Hilbert's Irreducibility Theorem over `ℚ`** (proved 100% under standard Lean axioms):
for any monic polynomial `G ∈ ℚ[T][Y]` that is irreducible over `RatFunc ℚ` and any nonzero
polynomial `R ∈ ℚ[T]`, there exists `a : ℚ` with `R.eval a ≠ 0` such that `G(a, Y) ∈ Polynomial ℚ`
is irreducible over `ℚ`. -/
theorem exists_irreducible_eval_rat (G : ℚ[X][Y]) (hG_monic : G.Monic)
    (hG_irr : Irreducible (G.map (algebraMap ℚ[X] (RatFunc ℚ))))
    (R : ℚ[X]) (hR : R ≠ 0) :
    ∃ a : ℚ, R.eval a ≠ 0 ∧ Irreducible (G.map (evalRingHom a)) := by
  classical
  set D := G.natDegree
  have hD_pos : 1 ≤ D := by
    by_contra h0
    have hD0 : D = 0 := by omega
    have hG1 : G = 1 := Polynomial.eq_one_of_monic_natDegree_zero hG_monic hD0
    exact hG_irr.not_isUnit (by rw [hG1, Polynomial.map_one]; exact isUnit_one)
  rcases eq_or_lt_of_le hD_pos with hD1 | hD2
  · -- Degree-1 case: every `a` with `R.eval a ≠ 0` works
    obtain ⟨a, -, ha⟩ := ((Set.infinite_univ (α := ℚ)).sdiff R.roots.toFinset.finite_toSet).nonempty
    have hRa : R.eval a ≠ 0 := fun h0 ↦ ha (Multiset.mem_toFinset.mpr ((mem_roots hR).mpr h0))
    refine ⟨a, hRa, Polynomial.irreducible_of_degree_eq_one ?_⟩
    rw [degree_eq_natDegree (hG_monic.map _).ne_zero, hG_monic.natDegree_map,
      show G.natDegree = 1 from hD1.symm]
    rfl
  · -- Degree `D ≥ 2`: analytic power-series + divided-difference proof
    obtain ⟨t₀, ht₀_sep⟩ := exists_eval_separable_of_irreducible_ratFunc hG_monic hG_irr
    obtain ⟨G₂, c, hc_pos, hG₂_monic, hG₂_deg, hG₂_irr, hG₂_sep0, hG₂_iff⟩ :=
      exists_shift_int_model hG_monic hG_irr t₀ ht₀_sep
    set G₂Q : ℚ[X][Y] := G₂.map (Polynomial.mapRingHom (Int.castRingHom ℚ))
    set G₂C : ℂ[X][Y] := G₂Q.map (Polynomial.mapRingHom (algebraMap ℚ ℂ))
    have hG₂Q_monic : G₂Q.Monic := hG₂_monic.map _
    have hG₂C_monic : G₂C.Monic := hG₂Q_monic.map _
    have hG₂Q_deg : G₂Q.natDegree = D := (hG₂_monic.natDegree_map _).trans hG₂_deg
    have hG₂C_deg : G₂C.natDegree = D := (hG₂Q_monic.natDegree_map _).trans hG₂Q_deg
    -- Step 1: Extract the `D` distinct complex roots `β : Fin D → ℂ` of `G₂C(0, Y)`
    set G₂C0 : Polynomial ℂ := G₂C.map (evalRingHom 0)
    have hG₂C0_eq : G₂C0 = (G₂Q.map (evalRingHom 0)).map (algebraMap ℚ ℂ) := by
      ext k
      simp only [G₂C0, G₂C, coeff_map, coe_evalRingHom, coe_mapRingHom]
      rw [← map_zero (algebraMap ℚ ℂ), eval_map_apply]
    have hG₂C0_monic : G₂C0.Monic := hG₂C_monic.map _
    have hG₂C0_deg : G₂C0.natDegree = D := (hG₂C_monic.natDegree_map _).trans hG₂C_deg
    have hG₂C0_sep : G₂C0.Separable := by
      rw [hG₂C0_eq]
      exact hG₂_sep0.map
    have hG₂C0_splits : G₂C0.Splits := IsAlgClosed.splits G₂C0
    have hroots_card : G₂C0.roots.card = D := by
      rw [← hG₂C0_deg]; exact Polynomial.Splits.natDegree_eq_card_roots hG₂C0_splits |>.symm
    have hroots_nodup : G₂C0.roots.Nodup := Polynomial.nodup_roots hG₂C0_sep
    let β_list : List ℂ := G₂C0.roots.toList
    have hlen : β_list.length = D := by rw [Multiset.length_toList, hroots_card]
    let β : Fin D → ℂ := fun i ↦ β_list.get (i.cast hlen.symm)
    have hβ_inj : Function.Injective β := by
      intro i j hij
      have hnd : β_list.Nodup :=
        Multiset.coe_nodup.mp (by rw [Multiset.coe_toList]; exact hroots_nodup)
      have hidx := (List.nodup_iff_injective_get.mp hnd) hij
      exact Fin.ext (by simpa using congrArg Fin.val hidx)
    have hβ_root : ∀ i : Fin D, G₂C0.eval (β i) = 0 := fun i ↦ by
      have hmem : β i ∈ G₂C0.roots :=
        Multiset.mem_toList.mp (List.get_mem β_list (i.cast hlen.symm))
      exact (mem_roots hG₂C0_monic.ne_zero).mp hmem
    have hβ_deriv_ne : ∀ i : Fin D, (derivative G₂C0).eval (β i) ≠ 0 := fun i ↦ by
      have hnd := hroots_nodup
      intro h0
      have hmul : 2 ≤ G₂C0.rootMultiplicity (β i) := by
        rw [Polynomial.le_rootMultiplicity_iff hG₂C0_monic.ne_zero]
        have hdvd1 : (X - C (β i)) ∣ G₂C0 := dvd_iff_isRoot.mpr (hβ_root i)
        rcases hdvd1 with ⟨q, hq⟩
        have hq0 : q.eval (β i) = 0 := by
          have hd := congrArg (fun P ↦ (derivative P).eval (β i)) hq
          simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
            one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
            add_zero] at hd
          rw [h0] at hd
          exact hd.symm
        obtain ⟨q', hq'⟩ := dvd_iff_isRoot.mpr hq0
        exact ⟨q', by rw [hq, hq']; ring⟩
      have hcount : G₂C0.roots.count (β i) ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnd (β i)
      rw [Polynomial.count_roots] at hcount
      omega
    -- Step 2: Construct the `D` formal Newton–Hensel branches `φ : Fin D → PowerSeries ℂ`
    let shifted : Fin D → ℂ[X][Y] := fun i ↦ G₂C.comp (X + C (C (β i)))
    have hsh0 : ∀ i : Fin D, (shifted i).evalEval 0 0 = 0 := fun i ↦ by
      dsimp only [shifted, evalEval]
      rw [eval_comp, eval_add, eval_X, eval_C, C_0, zero_add, eval_zero_eval_C]
      exact hβ_root i
    have hsh1 : ∀ i : Fin D, (derivative (shifted i)).evalEval 0 0 ≠ 0 := fun i ↦ by
      dsimp only [shifted, evalEval]
      rw [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul,
        eval_comp, eval_add, eval_X, eval_C, C_0, zero_add, eval_zero_eval_C, ← derivative_map]
      exact hβ_deriv_ne i
    let φ : Fin D → PowerSeries ℂ := fun i ↦ PowerSeries.C (β i) + smoothBranchSeries (shifted i)
    have hφ_gb_ex : ∀ i : Fin D, ∃ R_i : ℝ, HasGeomBound (φ i) R_i := fun i ↦ by
      obtain ⟨R_i, hRi⟩ := hasGeomBound_smoothBranchSeries (hsh0 i) (hsh1 i)
      exact ⟨R_i, (hasGeomBound_C (β i) hRi.1).add hRi⟩
    choose R_arr hR_arr using hφ_gb_ex
    set R₀ : ℝ := max 1 ((Finset.univ : Finset (Fin D)).sup'
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ R_arr)
    have hR₀_pos : 0 < R₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hφ_gb : ∀ i : Fin D, HasGeomBound (φ i) R₀ := fun i ↦
      (hR_arr i).mono ((Finset.le_sup' R_arr (Finset.mem_univ i)).trans (le_max_right _ _))
    -- Factor `G₂C` in `Polynomial (PowerSeries ℂ)` as `∏ i : Fin D, (Y - C (φ i))`
    let ιPS : ℂ[X] →+* PowerSeries ℂ :=
      (Polynomial.aeval (PowerSeries.X : PowerSeries ℂ)).toRingHom
    have hφ_root : ∀ i : Fin D, (G₂C.map ιPS).eval (φ i) = 0 := fun i ↦ by
      have haev := aevalAeval_smoothBranchSeries (hsh0 i) (hsh1 i)
      have hcomp : aevalAeval (PowerSeries.X : PowerSeries ℂ) (smoothBranchSeries (shifted i))
          (shifted i) = (G₂C.map ιPS).eval (φ i) := by
        dsimp only [shifted, φ, ιPS]
        rw [aevalAeval_eq_eval₂, eval_map, eval₂_comp]
        congr 1
        simp [eval₂_add, eval₂_X, eval₂_C, aeval_C, PowerSeries.algebraMap_eq, add_comm]
      rw [← hcomp, haev]
    have hφ_inj : Function.Injective φ := fun i j hij ↦ hβ_inj (by
      have := congrArg PowerSeries.constantCoeff hij
      simp only [φ, map_add, PowerSeries.constantCoeff_C, constantCoeff_smoothBranchSeries,
        add_zero] at this
      exact this)
    have hG₂C_factor : G₂C.map ιPS = ∏ i : Fin D, (X - C (φ i)) := by
      have hprod_dvd_gen : ∀ s : Finset (Fin D), (∏ i ∈ s, (X - C (φ i))) ∣ G₂C.map ιPS := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rcases ih with ⟨Q, hQ⟩
          have hQa : Q.eval (φ a) = 0 := by
            have hev := congrArg (Polynomial.eval (φ a)) hQ
            rw [hφ_root a, eval_mul, eval_prod] at hev
            have hprod_ne : ∏ x ∈ s, (X - C (φ x)).eval (φ a) ≠ 0 := by
              refine Finset.prod_ne_zero_iff.mpr fun x hx ↦ ?_
              simp only [eval_sub, eval_X, eval_C]
              exact sub_ne_zero.mpr (fun h ↦ ha (hφ_inj h ▸ hx))
            exact (mul_eq_zero.mp hev.symm).resolve_left hprod_ne
          obtain ⟨Q', hQ'⟩ := dvd_iff_isRoot.mpr hQa
          refine ⟨Q', ?_⟩
          rw [Finset.prod_insert ha, hQ, hQ']
          ring
      rcases hprod_dvd_gen Finset.univ with ⟨Q, hQ⟩
      have hP_monic : (∏ i : Fin D, (X - C (φ i))).Monic :=
        monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
      have hG_monic' : (G₂C.map ιPS).Monic := hG₂C_monic.map _
      have hP_deg : (∏ i : Fin D, (X - C (φ i))).natDegree = D := by
        rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
        simp
      have hG_deg' : (G₂C.map ιPS).natDegree = D :=
        (hG₂C_monic.natDegree_map _).trans hG₂C_deg
      have hQ_ne : Q ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hQ
        exact hG_monic'.ne_zero hQ
      have hQ_deg : Q.natDegree = 0 := by
        have hd := congrArg Polynomial.natDegree hQ
        rw [hG_deg', hP_monic.natDegree_mul' hQ_ne, hP_deg] at hd
        omega
      have hQ_lc : Q.leadingCoeff = 1 := by
        have hlc := congrArg Polynomial.leadingCoeff hQ
        rw [hG_monic'.leadingCoeff, leadingCoeff_mul, hP_monic.leadingCoeff, one_mul] at hlc
        exact hlc.symm
      have hQ_one : Q = 1 := by
        rw [eq_C_of_natDegree_eq_zero hQ_deg, show Q.coeff 0 = Q.leadingCoeff by
          rw [leadingCoeff, hQ_deg], hQ_lc, C_1]
      rw [hQ, hQ_one, mul_one]
    -- Step 3: For each proper nonempty `I ⊂ Fin D`, find an irrational/non-polynomial coeff `k_I`
    let ιQ : ℚ[X] →+* PowerSeries ℂ := ιPS.comp (Polynomial.mapRingHom (algebraMap ℚ ℂ))
    have hιQ_inj : Function.Injective ιQ := by
      intro p q hpq
      ext n
      have hcn := congrArg (PowerSeries.coeff n) hpq
      have hcoeff_ιPS : ∀ f : ℂ[X], PowerSeries.coeff n (ιPS f) = f.coeff n := fun f ↦ by
        induction f using Polynomial.induction_on' with
        | add a b ha hb => simp [map_add, ha, hb]
        | monomial m c =>
          dsimp only [ιPS]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_monomial,
            PowerSeries.algebraMap_eq, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
            coeff_monomial]
          split_ifs <;> grind
      simp only [ιQ, RingHom.comp_apply] at hcn
      rw [hcoeff_ιPS, hcoeff_ιPS] at hcn
      change (p.map (algebraMap ℚ ℂ)).coeff n = (q.map (algebraMap ℚ ℂ)).coeff n at hcn
      rw [coeff_map, coeff_map] at hcn
      exact (algebraMap ℚ ℂ).injective hcn
    let J : Finset (Finset (Fin D)) :=
      Finset.univ.filter fun I : Finset (Fin D) ↦ 1 ≤ I.card ∧ I.card < D
    have hI_nonrat : ∀ I ∈ J, ∃ k < I.card,
        ¬ ∃ p : ℚ[X], (∏ i ∈ I, (X - C (φ i))).coeff k =
          Polynomial.aeval (PowerSeries.X : PowerSeries ℂ) (p.map (algebraMap ℚ ℂ)) := by
      intro I hI
      rcases (Finset.mem_filter.mp hI).2 with ⟨hI1, hID⟩
      by_contra hall
      push Not at hall
      set H_I : Polynomial (PowerSeries ℂ) := ∏ i ∈ I, (X - C (φ i))
      have hHI_monic : H_I.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
      have hHI_deg : H_I.natDegree = I.card := by
        rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
        simp
      choose p hp using fun k : Fin I.card ↦ hall k.val k.isLt
      let P_Q : ℚ[X][Y] := X ^ I.card + ∑ k : Fin I.card, monomial k.val (p k)
      have hPQ_map : P_Q.map ιQ = H_I := by
        apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro n
        rw [coeff_map]
        dsimp only [P_Q]
        rw [coeff_add, coeff_X_pow, coeff_finset_sum_eq]
        by_cases hn : n < I.card
        · simp only [show n ≠ I.card by omega, ↓reduceIte, zero_add]
          rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin I.card)]
          · rw [coeff_monomial, Finsupp.single_eq_same]
            exact (hp ⟨n, hn⟩).symm
          · intro j _ hne
            have hne' : j.val ≠ n := fun h ↦ hne (Fin.ext h)
            rw [coeff_monomial, Finsupp.single_eq_of_ne hne'.symm]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · rcases eq_or_lt_of_le (not_lt.mp hn) with rfl | hgt
          · simp only [↓reduceIte]
            rw [Finset.sum_eq_zero (fun j _ ↦ by
                have hj := j.isLt
                rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]),
              add_zero, map_one, ← hHI_deg, hHI_monic.coeff_natDegree]
          · simp only [show n ≠ I.card by omega, ↓reduceIte]
            rw [Finset.sum_eq_zero (fun j _ ↦ by
                have hj := j.isLt
                rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]),
              add_zero, map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
      have hPQ_monic : P_Q.Monic := by
        have hdeg : P_Q.natDegree = I.card := by
          rw [← natDegree_map_eq_of_injective hιQ_inj P_Q, hPQ_map, hHI_deg]
        rw [Monic, leadingCoeff]
        apply hιQ_inj
        rw [map_one, ← coeff_map, hPQ_map, hdeg, ← hHI_deg, hHI_monic.coeff_natDegree]
      have hPQ_deg : P_Q.natDegree = I.card := by
        rw [← natDegree_map_eq_of_injective hιQ_inj P_Q, hPQ_map, hHI_deg]
      have hHI_dvd : H_I ∣ G₂Q.map ιQ := by
        have hG₂Q_map : G₂Q.map ιQ = G₂C.map ιPS := by
          apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro k
          simp [G₂C, ιQ, coeff_map]
        rw [hG₂Q_map, hG₂C_factor]
        refine ⟨∏ i ∈ Iᶜ, (X - C (φ i)), ?_⟩
        rw [← Finset.prod_union (disjoint_compl_right (a := I)), Finset.union_compl]
      -- Euclidean division by monic `P_Q` in `ℚ[X][Y]`
      have hdiv := Polynomial.modByMonic_add_div G₂Q P_Q
      have hrem0 : G₂Q %ₘ P_Q = 0 := by
        by_contra hrem_ne
        have hrem_lt : (G₂Q %ₘ P_Q).natDegree < P_Q.natDegree := by
          have hlt := Polynomial.degree_modByMonic_lt G₂Q hPQ_monic
          exact (Polynomial.natDegree_lt_iff_degree_lt hrem_ne).mpr
            (lt_of_lt_of_le hlt degree_le_natDegree)
        have hdvd_rem : H_I ∣ (G₂Q %ₘ P_Q).map ιQ := by
          rcases hHI_dvd with ⟨W, hW⟩
          have hmap_div := congrArg (Polynomial.map ιQ) hdiv
          rw [Polynomial.map_add, Polynomial.map_mul, hPQ_map] at hmap_div
          refine ⟨W - (G₂Q /ₘ P_Q).map ιQ, ?_⟩
          rw [mul_sub, ← hW]
          exact eq_sub_of_add_eq hmap_div
        rcases hdvd_rem with ⟨U, hU⟩
        have hrem_map_ne : (G₂Q %ₘ P_Q).map ιQ ≠ 0 := fun h0 ↦ hrem_ne (by
          apply Polynomial.map_injective ιQ hιQ_inj
          rw [h0, Polynomial.map_zero])
        have hU_ne : U ≠ 0 := fun h0 ↦ hrem_map_ne (by rw [hU, h0, mul_zero])
        have hdeg_ge : H_I.natDegree ≤ ((G₂Q %ₘ P_Q).map ιQ).natDegree := by
          rw [hU, hHI_monic.natDegree_mul' hU_ne]
          omega
        rw [natDegree_map_eq_of_injective hιQ_inj, hHI_deg] at hdeg_ge
        omega
      rw [hrem0, zero_add] at hdiv
      -- Map factorization `G₂Q = P_Q * (G₂Q /ₘ P_Q)` to `(RatFunc ℚ)[Y]`
      let ιRF : ℚ[X] →+* RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ)
      have hfac_RF : G₂Q.map ιRF = (P_Q.map ιRF) * ((G₂Q /ₘ P_Q).map ιRF) := by
        rw [← Polynomial.map_mul, hdiv]
      have hP_RF_deg : (P_Q.map ιRF).natDegree = I.card :=
        (hPQ_monic.natDegree_map ιRF).trans hPQ_deg
      have hG_RF_deg : (G₂Q.map ιRF).natDegree = D :=
        (hG₂Q_monic.natDegree_map ιRF).trans hG₂Q_deg
      have hP_not_unit : ¬ IsUnit (P_Q.map ιRF) := fun hu ↦ by
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      have hQ_not_unit : ¬ IsUnit ((G₂Q /ₘ P_Q).map ιRF) := fun hu ↦ by
        have hq0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hqne : (G₂Q /ₘ P_Q).map ιRF ≠ 0 := hu.ne_zero
        have hd := congrArg Polynomial.natDegree hfac_RF
        rw [hG_RF_deg, (hPQ_monic.map ιRF).natDegree_mul' hqne, hP_RF_deg, hq0, add_zero] at hd
        omega
      rcases hG₂_irr.isUnit_or_isUnit hfac_RF with h1 | h2
      · exact hP_not_unit h1
      · exact hQ_not_unit h2
    -- Step 4: Assemble bounds for all `I ∈ J` and apply pigeonhole on `[A, A + H]`
    set N : ℕ := (Finset.range (D + 1)).sup (fun j ↦ (G₂.coeff j).natDegree)
    have hN : ∀ j, (G₂.coeff j).natDegree ≤ N := fun j ↦ by
      by_cases hj : j ≤ D
      · exact Finset.le_sup (f := fun k ↦ (G₂.coeff k).natDegree)
          (Finset.mem_range.mpr (by omega))
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), natDegree_zero]; omega
    choose k_arr hk_lt hk_nonrat using fun I : J ↦ hI_nonrat I.val I.property
    have hgb_I : ∀ I : J, ∃ R_I : ℝ, R₀ ≤ R_I ∧
        (∀ k, HasGeomBound ((∏ i ∈ I.val, (X - C (φ i))).coeff k) R_I) ∧
        (∀ u : ℂ, ‖u‖ * R_I < 1 → ∀ k,
          evalPS ((∏ i ∈ I.val, (X - C (φ i))).coeff k) u =
            (∏ i ∈ I.val, (X - C (evalPS (φ i) u))).coeff k) := fun I ↦
      exists_geomBound_prod_X_sub_C I.val φ hR₀_pos (fun i _ ↦ hφ_gb i)
    choose R_I hR_I_ge hR_I_gb hR_I_ev using hgb_I
    obtain ⟨R_all, hR_all_ge, hR_all_gb, hR_all_ev⟩ :=
      exists_geomBound_prod_X_sub_C (Finset.univ : Finset (Fin D)) φ hR₀_pos (fun i _ ↦ hφ_gb i)
    let M_arr : J → ℕ := fun I ↦ N * (I.val.card - k_arr I)
    let H : ℕ := (∑ I : J, (M_arr I + 1)) + 1
    have hA_I_ex : ∀ I : J, ∃ A_I : ℕ, ∀ A ≥ A_I, ∀ S : Finset ℕ,
        (∀ n ∈ S, A ≤ n ∧ n ≤ A + H) →
        (∀ n ∈ S, ∃ z : ℤ, (n : ℂ) ^ (M_arr I) *
          evalPS ((∏ i ∈ I.val, (X - C (φ i))).coeff (k_arr I)) ((n : ℂ)⁻¹) = (z : ℂ)) →
        S.card ≤ M_arr I + 1 := fun I ↦
      exists_bound_card_int_values_of_not_rat_poly (hR_I_gb I (k_arr I)) (M_arr I)
        (hk_nonrat I) H
    choose A_I hA_I using hA_I_ex
    -- Bound on `R.eval (t₀ + n⁻¹) ≠ 0`
    have hR_bound : ∃ A_R : ℕ, ∀ n ≥ A_R, 1 ≤ n → R.eval (t₀ + (n : ℚ)⁻¹) ≠ 0 := by
      let S_R : Finset ℚ := R.roots.toFinset.filter (fun r ↦ r ≠ t₀)
      obtain ⟨A_R, hA_R⟩ := exists_nat_gt (∑ r ∈ S_R, |(r - t₀)⁻¹|)
      refine ⟨A_R + 1, fun n hn hn1 h0 ↦ ?_⟩
      have hmem : t₀ + (n : ℚ)⁻¹ ∈ R.roots.toFinset :=
        Multiset.mem_toFinset.mpr ((mem_roots hR).mpr h0)
      have hne_t0 : t₀ + (n : ℚ)⁻¹ ≠ t₀ := by
        intro h
        have : (n : ℚ)⁻¹ = 0 := by linarith
        exact inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)) this
      have hmemS : t₀ + (n : ℚ)⁻¹ ∈ S_R := Finset.mem_filter.mpr ⟨hmem, hne_t0⟩
      have hle : |((t₀ + (n : ℚ)⁻¹) - t₀)⁻¹| ≤ ∑ r ∈ S_R, |(r - t₀)⁻¹| :=
        Finset.single_le_sum (f := fun r ↦ |(r - t₀)⁻¹|) (fun r _ ↦ abs_nonneg _) hmemS
      have heq : |((t₀ + (n : ℚ)⁻¹) - t₀)⁻¹| = (n : ℚ) := by
        rw [add_sub_cancel_left, inv_inv, abs_of_nonneg (Nat.cast_nonneg n)]
      rw [heq] at hle
      have hlt : (A_R : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : A_R < n)
      linarith
    obtain ⟨A_R, hA_R⟩ := hR_bound
    let R_max : ℝ := R_all + ∑ I : J, R_I I
    have hR_all_le_max : R_all ≤ R_max :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun I _ ↦ le_trans hR₀_pos.le (hR_I_ge I))
    have hR_I_le_max : ∀ I : J, R_I I ≤ R_max := fun I ↦
      le_trans (Finset.single_le_sum (fun K _ ↦ le_trans hR₀_pos.le (hR_I_ge K))
        (Finset.mem_univ I)) (le_add_of_nonneg_left (le_trans hR₀_pos.le hR_all_ge))
    obtain ⟨A_rad, hA_rad⟩ := exists_nat_gt R_max
    let A : ℕ := max (max 1 A_R) (max (A_rad + 1) (Finset.univ.sup (fun I : J ↦ A_I I)))
    have hA_1 : 1 ≤ A := (le_max_left 1 A_R).trans (le_max_left _ _)
    have hA_R_le : A_R ≤ A := (le_max_right 1 A_R).trans (le_max_left _ _)
    have hA_rad_le : A_rad + 1 ≤ A := (le_max_left _ _).trans (le_max_right _ _)
    have hA_I_le : ∀ I : J, A_I I ≤ A := fun I ↦
      (Finset.le_sup (f := fun K : J ↦ A_I K) (Finset.mem_univ I)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    -- Pigeonhole on `Finset.Icc A (A + H)`
    let bad : J → Finset ℕ := fun I ↦
      (Finset.Icc A (A + H)).filter fun n ↦
        ∃ z : ℤ, (n : ℂ) ^ (M_arr I) *
          evalPS ((∏ i ∈ I.val, (X - C (φ i))).coeff (k_arr I)) ((n : ℂ)⁻¹) = (z : ℂ)
    have hbad_card : ∀ I : J, (bad I).card ≤ M_arr I + 1 := fun I ↦
      hA_I I A (hA_I_le I) (bad I)
        (fun n hn ↦ Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1)
        (fun n hn ↦ (Finset.mem_filter.mp hn).2)
    have hunion_lt : (Finset.univ.biUnion bad).card < (Finset.Icc A (A + H)).card := by
      calc (Finset.univ.biUnion bad).card
          ≤ ∑ I : J, (bad I).card := Finset.card_biUnion_le
        _ ≤ ∑ I : J, (M_arr I + 1) := Finset.sum_le_sum fun I _ ↦ hbad_card I
        _ < H + 1 := by dsimp only [H]; omega
        _ = (Finset.Icc A (A + H)).card := by rw [Nat.card_Icc]; omega
    have hdiff_nonempty : ((Finset.Icc A (A + H)) \ (Finset.univ.biUnion bad)).Nonempty :=
      Finset.card_pos.mp (by
        have hsub : Finset.univ.biUnion bad ⊆ Finset.Icc A (A + H) := by
          intro n hn
          rcases Finset.mem_biUnion.mp hn with ⟨I, -, hI⟩
          exact (Finset.mem_filter.mp hI).1
        rw [Finset.card_sdiff_of_subset hsub]
        omega)
    obtain ⟨n, hn_sdiff⟩ := hdiff_nonempty
    rcases Finset.mem_sdiff.mp hn_sdiff with ⟨hn_Icc, hn_not_bad⟩
    have hn_ge_A : A ≤ n := (Finset.mem_Icc.mp hn_Icc).1
    have hn1 : 1 ≤ n := hA_1.trans hn_ge_A
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hRn : R.eval (t₀ + (n : ℚ)⁻¹) ≠ 0 := hA_R n (hA_R_le.trans hn_ge_A) hn1
    refine ⟨t₀ + (n : ℚ)⁻¹, hRn, (hG₂_iff ((n : ℚ)⁻¹)).mp ?_⟩
    -- Prove `G₂Q(n⁻¹, Y)` is irreducible over `ℚ`
    set G_n : Polynomial ℚ := G₂Q.map (evalRingHom ((n : ℚ)⁻¹))
    have hG_n_monic : G_n.Monic := hG₂Q_monic.map _
    have hG_n_deg : G_n.natDegree = D := (hG₂Q_monic.natDegree_map _).trans hG₂Q_deg
    by_contra hnot_irr
    have hnot_unit : ¬ IsUnit G_n := fun hu ↦ by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    have hreducible : ∃ H₁ : Polynomial ℚ,
        H₁.Monic ∧ 1 ≤ H₁.natDegree ∧ H₁.natDegree < D ∧ H₁ ∣ G_n := by
      have hdef := (irreducible_iff.mpr).mt hnot_irr
      push Not at hdef
      obtain ⟨A₁, B₁, hAB, hA₁_nu, hB₁_nu⟩ := hdef hnot_unit
      have hA₁_ne : A₁ ≠ 0 := fun h0 ↦ hG_n_monic.ne_zero (by rw [hAB, h0, zero_mul])
      have hB₁_ne : B₁ ≠ 0 := fun h0 ↦ hG_n_monic.ne_zero (by rw [hAB, h0, mul_zero])
      have hA₁_pos : 1 ≤ A₁.natDegree := by
        by_contra h0
        have hdeg0 : A₁.natDegree = 0 := by omega
        exact hA₁_nu (Polynomial.isUnit_iff.mpr ⟨A₁.coeff 0,
          isUnit_iff_ne_zero.mpr (by
            intro hc0; exact hA₁_ne (by rw [eq_C_of_natDegree_eq_zero hdeg0, hc0, C_0])),
          (eq_C_of_natDegree_eq_zero hdeg0).symm⟩)
      have hB₁_pos : 1 ≤ B₁.natDegree := by
        by_contra h0
        have hdeg0 : B₁.natDegree = 0 := by omega
        exact hB₁_nu (Polynomial.isUnit_iff.mpr ⟨B₁.coeff 0,
          isUnit_iff_ne_zero.mpr (by
            intro hc0; exact hB₁_ne (by rw [eq_C_of_natDegree_eq_zero hdeg0, hc0, C_0])),
          (eq_C_of_natDegree_eq_zero hdeg0).symm⟩)
      have hdeg_sum : A₁.natDegree + B₁.natDegree = D := by
        rw [← hG_n_deg, hAB, natDegree_mul hA₁_ne hB₁_ne]
      let H₁ : Polynomial ℚ := C (A₁.leadingCoeff⁻¹) * A₁
      have hlc_ne : A₁.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hA₁_ne
      have hH₁_monic : H₁.Monic := by
        rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc_ne]
      have hH₁_deg : H₁.natDegree = A₁.natDegree :=
        natDegree_C_mul (inv_ne_zero hlc_ne)
      refine ⟨H₁, hH₁_monic, by omega, by omega, ⟨C A₁.leadingCoeff * B₁, ?_⟩⟩
      dsimp only [H₁]
      rw [hAB]
      have : C (A₁.leadingCoeff⁻¹) * C A₁.leadingCoeff = 1 := by
        rw [← C_mul, inv_mul_cancel₀ hlc_ne, C_1]
      calc A₁ * B₁ = 1 * (A₁ * B₁) := (one_mul _).symm
        _ = (C (A₁.leadingCoeff⁻¹) * C A₁.leadingCoeff) * (A₁ * B₁) := by rw [this]
        _ = C (A₁.leadingCoeff⁻¹) * A₁ * (C A₁.leadingCoeff * B₁) := by ring
    obtain ⟨H₁, hH₁_monic, hH₁_pos, hH₁_lt, hH₁_dvd⟩ := hreducible
    -- Over `ℂ`, `G_n` splits into `∏ i : Fin D, (X - C (evalPS (φ i) (n⁻¹)))`
    have hu_all : ‖((n : ℂ)⁻¹)‖ * R_all < 1 := by
      rw [norm_inv, Complex.norm_natCast, inv_mul_lt_iff₀ hn_pos, mul_one]
      have h2 : R_max < (A_rad : ℝ) := hA_rad
      have h3 : (A_rad : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : A_rad < n)
      linarith
    have hGnC_eq : G_n.map (algebraMap ℚ ℂ) =
        ∏ i : Fin D, (X - C (evalPS (φ i) ((n : ℂ)⁻¹))) := by
      ext k
      have hlhs : (G_n.map (algebraMap ℚ ℂ)).coeff k =
          evalPS ((G₂C.map ιPS).coeff k) ((n : ℂ)⁻¹) := by
        dsimp only [G_n, G₂C, ιPS]
        conv_lhs => rw [coeff_map, coeff_map]
        conv_rhs => rw [coeff_map, coeff_map]
        change algebraMap ℚ ℂ ((G₂Q.coeff k).eval ((n : ℚ)⁻¹)) =
          evalPS (aeval (PowerSeries.X : PowerSeries ℂ)
            ((G₂Q.coeff k).map (algebraMap ℚ ℂ))) ((n : ℂ)⁻¹)
        rw [evalPS_aeval_polynomial]
        have hnQ : ((n : ℂ)⁻¹) = algebraMap ℚ ℂ ((n : ℚ)⁻¹) := by simp
        rw [hnQ, Polynomial.eval_map_apply]
      rw [hlhs, hG₂C_factor, hR_all_ev ((n : ℂ)⁻¹) hu_all k]
    -- Match `H₁.map (algebraMap ℚ ℂ)` to a subproduct over some `I : J`
    have hH₁C_dvd : H₁.map (algebraMap ℚ ℂ) ∣
        ∏ i : Fin D, (X - C (evalPS (φ i) ((n : ℂ)⁻¹))) := by
      rw [← hGnC_eq]
      exact Polynomial.map_dvd (algebraMap ℚ ℂ) hH₁_dvd
    have hH₁C_monic : (H₁.map (algebraMap ℚ ℂ)).Monic := hH₁_monic.map _
    have hH₁C_splits : (H₁.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
    have hroots_sub : (H₁.map (algebraMap ℚ ℂ)).roots ≤
        (∏ i : Fin D, (X - C (evalPS (φ i) ((n : ℂ)⁻¹)))).roots := by
      refine Polynomial.roots.le_of_dvd ?_ hH₁C_dvd
      exact (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _).ne_zero
    have hprod_roots : (∏ i : Fin D, (X - C (evalPS (φ i) ((n : ℂ)⁻¹)))).roots =
        (Finset.univ : Finset (Fin D)).val.map (fun i ↦ evalPS (φ i) ((n : ℂ)⁻¹)) := by
      rw [Polynomial.roots_prod (fun i ↦ X - C (evalPS (φ i) ((n : ℂ)⁻¹))) Finset.univ
        (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _)]
      simp [Polynomial.roots_X_sub_C]
    rw [hprod_roots] at hroots_sub
    have hex_sub : ∀ (s : Finset (Fin D)) (m : Multiset ℂ),
        m ≤ s.val.map (fun i ↦ evalPS (φ i) ((n : ℂ)⁻¹)) →
        ∃ I_s : Finset (Fin D), I_s ⊆ s ∧ m = I_s.val.map (fun i ↦ evalPS (φ i) ((n : ℂ)⁻¹)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro m hm
        exact ⟨∅, Finset.Subset.refl _, Multiset.le_zero.mp (by simpa using hm)⟩
      | insert a s ha ih =>
        intro m hm
        rw [Finset.insert_val_of_notMem ha, Multiset.map_cons] at hm
        by_cases hmem : evalPS (φ a) ((n : ℂ)⁻¹) ∈ m
        · obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem hmem
          have hm' : m' ≤ s.val.map (fun i ↦ evalPS (φ i) ((n : ℂ)⁻¹)) :=
            (Multiset.cons_le_cons_iff _).mp hm
          obtain ⟨I_s, hsub, hm'_eq⟩ := ih m' hm'
          refine ⟨insert a I_s, Finset.insert_subset_insert a hsub, ?_⟩
          rw [Finset.insert_val_of_notMem (fun h ↦ ha (hsub h)), Multiset.map_cons, hm'_eq]
        · have hm' : m ≤ s.val.map (fun i ↦ evalPS (φ i) ((n : ℂ)⁻¹)) := by
            rw [Multiset.le_iff_count] at hm ⊢
            intro x
            have hcx := hm x
            rw [Multiset.count_cons] at hcx
            by_cases hxa : x = evalPS (φ a) ((n : ℂ)⁻¹)
            · subst hxa
              rw [Multiset.count_eq_zero.mpr hmem]
              exact Nat.zero_le _
            · simpa [hxa] using hcx
          obtain ⟨I_s, hsub, hm_eq⟩ := ih m hm'
          exact ⟨I_s, hsub.trans (Finset.subset_insert a s), hm_eq⟩
    obtain ⟨I_fin, -, hm_map⟩ := hex_sub Finset.univ _ hroots_sub
    have hI_card : I_fin.card = H₁.natDegree := by
      have hc := congrArg Multiset.card hm_map
      rw [Multiset.card_map, ← Polynomial.Splits.natDegree_eq_card_roots hH₁C_splits,
        hH₁_monic.natDegree_map] at hc
      exact hc.symm
    have hI_mem : I_fin ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
    let I : J := ⟨I_fin, hI_mem⟩
    have hH₁C_eq : H₁.map (algebraMap ℚ ℂ) = ∏ i ∈ I.val, (X - C (evalPS (φ i) ((n : ℂ)⁻¹))) := by
      rw [Polynomial.Splits.eq_prod_roots hH₁C_splits, hH₁C_monic.leadingCoeff, C_1, one_mul,
        hm_map, Multiset.map_map]
      rfl
    have hu_I : ‖((n : ℂ)⁻¹)‖ * R_I I < 1 := by
      rw [norm_inv, Complex.norm_natCast, inv_mul_lt_iff₀ hn_pos, mul_one]
      have h1 : R_I I ≤ R_max := hR_I_le_max I
      have h2 : R_max < (A_rad : ℝ) := hA_rad
      have h3 : (A_rad : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : A_rad < n)
      linarith
    have hcoeff_eq : evalPS ((∏ i ∈ I.val, (X - C (φ i))).coeff (k_arr I)) ((n : ℂ)⁻¹) =
        algebraMap ℚ ℂ (H₁.coeff (k_arr I)) := by
      rw [hR_I_ev I ((n : ℂ)⁻¹) hu_I (k_arr I), ← hH₁C_eq, coeff_map]
    obtain ⟨z, hz⟩ := exists_int_pow_mul_coeff_of_dvd_eval_inv hG₂_monic hN hn1 hH₁_monic hH₁_dvd
      (k_arr I) (by have hlt := hk_lt I; change k_arr I < I_fin.card at hlt; omega)
    have hn_bad : n ∈ bad I := by
      refine Finset.mem_filter.mpr ⟨hn_Icc, z, ?_⟩
      rw [hcoeff_eq]
      have hzC := congrArg (algebraMap ℚ ℂ) hz
      simp only [map_mul, map_pow, map_natCast, map_intCast] at hzC
      rw [show M_arr I = N * (H₁.natDegree - k_arr I) by dsimp only [M_arr, I]; rw [hI_card]]
      exact hzC
    exact hn_not_bad (Finset.mem_biUnion.mpr ⟨I, Finset.mem_univ I, hn_bad⟩)

end HilbertRat

end PaperLib.FieldTheory.Galois
