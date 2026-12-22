module

public import PaperLib.NumberTheory.ExponentialSum.ArtinSchreierField

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import TauCeti.FieldTheory.FunctionField.Different.ArtinSchreier.Basic
import TauCeti.FieldTheory.FunctionField.Differential.Independence

/-!
# Polynomiality of Artin–Schreier $L$-Series and Bombieri–Weil Curve Bounds over Finite Fields

Continuing `PaperLib.NumberTheory.ExponentialSum.ArtinSchreierField`, for an algebraic function
field $K / k$ over an arbitrary finite field $k$ of prime characteristic $p$ with exact constant
field $k$ (`TauCeti.IsIntegrallyClosedIn k K`) and $x \in K$ whose poles form a nonempty finite set
$S$ of orders $m_P$ prime to $p$, this module proves:

1. **Polynomiality** (`ExponentialSum.coeff_artinSchreierFieldLSeries_eq_zero_of_gt`): for
   $a \in \mathbb{F}_p^\times$ and $n > 2 g(K) - 2 + \sum_{P \in S} (m_P + 1) \deg P$,
   $[T^n] L(K, \psi_a, T) = 0$.
2. **Bombieri–Weil curve bound for `FiniteField.traceAddChar`**
   (`ExponentialSum.norm_sum_traceAddChar_placeFieldTraceEval_le`): combining polynomiality,
   zeta-polynomial factorization, and the curve Riemann Hypothesis yields
   $$
     \left\| \sum_{\substack{P \notin S \\ \deg P = 1}} \psi_0(x(P)) \right\|
       \le \left(2 g(K) - 2 + \sum_{P \in S} (m_P + 1) \deg P\right) \sqrt{|k|}.
   $$
3. **Finite-field additive character classification and general Bombieri–Weil bound**: every
   $\psi \in \widehat{k}$ has the unique form `(FiniteField.traceAddChar p k).mulShift c` with
   `c ≠ 0 ↔ ψ ≠ 1` (`ExponentialSum.existsUnique_mulShift_traceAddChar_eq`,
   `ExponentialSum.exists_mulShift_traceAddChar_eq`), yielding the Bombieri–Weil bound for every
   nontrivial $\psi : k \to \mathbb{C}^\times$
   (`ExponentialSum.norm_sum_addChar_placeFieldTraceEval_le`).

## Main declarations

- `ExponentialSum.coeff_artinSchreierFieldLSeries_eq_zero_of_gt`
- `ExponentialSum.norm_sum_traceAddChar_placeFieldTraceEval_le`
- `ExponentialSum.mulShift_traceAddChar_eq_one_iff`
- `ExponentialSum.existsUnique_mulShift_traceAddChar_eq`
- `ExponentialSum.exists_mulShift_traceAddChar_eq`
- `ExponentialSum.norm_sum_addChar_placeFieldTraceEval_le`
-/

@[expose] public section

open TauCeti AlgebraicGeometry.WeilDivisor
open scoped BigOperators IntermediateField PowerSeries

namespace ExponentialSum

/-! ### 1. Power-series logarithmic-derivative truncation and shear -/

section PowerSeriesShear

private lemma coeff_mul_eq_sum_range {R : Type*} [CommRing R] (f g : PowerSeries R) (k : ℕ) :
    PowerSeries.coeff k (f * g) =
      ∑ i ∈ Finset.range (k + 1), PowerSeries.coeff i f * PowerSeries.coeff (k - i) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ PowerSeries.coeff a f * PowerSeries.coeff b g)]

private lemma coeff_inv_eq_of_coeff_eq {R : Type*} [CommRing R]
    {g₁ h₁ g₂ h₂ : PowerSeries R} (hh₁ : g₁ * h₁ = 1) (hh₂ : g₂ * h₂ = 1)
    {m : ℕ} (hcoeff : ∀ i ≤ m, PowerSeries.coeff i g₁ = PowerSeries.coeff i g₂) :
    ∀ k ≤ m, PowerSeries.coeff k h₁ = PowerSeries.coeff k h₂ := by
  have hu : IsUnit (PowerSeries.coeff 0 g₁) := by
    have h0 := congrArg PowerSeries.constantCoeff hh₁; rw [map_mul, map_one] at h0
    exact isUnit_iff_exists_inv.mpr ⟨_, by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]⟩
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have heq : PowerSeries.coeff k (g₁ * h₁) = PowerSeries.coeff k (g₂ * h₂) := by rw [hh₁, hh₂]
    rw [coeff_mul_eq_sum_range, coeff_mul_eq_sum_range,
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos k)),
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos k)),
      Finset.sum_congr rfl fun i hi ↦ by
        have hi0 := (Finset.mem_erase.mp hi).1
        have hik := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hi).2)
        rw [hcoeff i (hik.trans hk), ih (k - i) (by omega) (by omega)],
      Nat.sub_zero, hcoeff 0 (Nat.zero_le m)] at heq
    have hmul := add_right_cancel heq; rw [← hcoeff 0 (Nat.zero_le m)] at hmul
    exact hu.mul_left_cancel hmul

private lemma coeff_logDeriv_mul_eq_of_coeff_eq {R : Type*} [CommRing R]
    (U : PowerSeries R) {g₁ h₁ g₂ h₂ : PowerSeries R} (hh₁ : g₁ * h₁ = 1) (hh₂ : g₂ * h₂ = 1)
    {m : ℕ} (hm : 1 ≤ m) (hcoeff : ∀ i ≤ m, PowerSeries.coeff i g₁ = PowerSeries.coeff i g₂) :
    PowerSeries.coeff (m - 1) (U * (h₁ * d⁄dX g₁)) =
      PowerSeries.coeff (m - 1) (U * (h₂ * d⁄dX g₂)) := by
  have hinv := coeff_inv_eq_of_coeff_eq hh₁ hh₂ hcoeff
  rw [coeff_mul_eq_sum_range, coeff_mul_eq_sum_range]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  congr 1; rw [coeff_mul_eq_sum_range, coeff_mul_eq_sum_range]
  exact Finset.sum_congr rfl fun j hj ↦ by
    have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hinv j (by omega), PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
      hcoeff (m - 1 - i - j + 1) (by omega)]

private lemma coeff_logDeriv_mul_shear {R : Type*} [CommRing R]
    (U : PowerSeries R) {g h : PowerSeries R} (hh : g * h = 1)
    {m : ℕ} (hm : 1 ≤ m) (α : R) :
    let s : PowerSeries R := 1 + PowerSeries.C α * PowerSeries.X ^ m
    ∃ h' : PowerSeries R, (g * s) * h' = 1 ∧
      (∀ i < m, PowerSeries.coeff i (g * s) = PowerSeries.coeff i g) ∧
      PowerSeries.coeff m (g * s) = PowerSeries.coeff m g + α * PowerSeries.coeff 0 g ∧
      PowerSeries.coeff (m - 1) (U * (h' * d⁄dX (g * s))) =
        PowerSeries.coeff (m - 1) (U * (h * d⁄dX g)) +
          PowerSeries.constantCoeff U * ((m : R) * α) := by
  intro s
  have hs0 : PowerSeries.constantCoeff s = 1 := by simp [s, zero_pow (by omega : m ≠ 0)]
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hs0]; exact isUnit_one)
  set sinv : PowerSeries R := (u⁻¹ : (PowerSeries R)ˣ).val
  have hssinv : s * sinv = 1 := by rw [← hu]; exact Units.mul_inv u
  have hsinv0 : PowerSeries.constantCoeff sinv = 1 := by
    have h0 := congrArg PowerSeries.constantCoeff hssinv
    rwa [map_mul, hs0, one_mul, map_one] at h0
  have hcomm : g * (PowerSeries.C α * PowerSeries.X ^ m) =
      PowerSeries.C α * (PowerSeries.X ^ m * g) := by ring
  refine ⟨h * sinv, by calc (g * s) * (h * sinv) = (g * h) * (s * sinv) := by ring
      _ = 1 := by rw [hh, hssinv, one_mul],
    fun i hi ↦ by simp only [s, mul_add, mul_one, map_add, hcomm, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', not_le.mpr hi, ↓reduceIte, mul_zero, add_zero],
    by simp only [s, mul_add, mul_one, map_add, hcomm, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', le_rfl, ↓reduceIte, Nat.sub_self], ?_⟩
  have hds : d⁄dX s = PowerSeries.C ((m : R) * α) * PowerSeries.X ^ (m - 1) := by
    simp only [s, map_add, PowerSeries.derivative_one, zero_add, Derivation.leibniz,
      PowerSeries.derivative_C, PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one,
      map_mul, map_natCast]; ring
  have hprod : (h * sinv) * d⁄dX (g * s) =
      h * d⁄dX g + sinv * (PowerSeries.C ((m : R) * α) * PowerSeries.X ^ (m - 1)) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hds]
    calc h * sinv * (g * (PowerSeries.C ((m : R) * α) * PowerSeries.X ^ (m - 1)) + s * d⁄dX g)
        = (g * h) * (sinv * (PowerSeries.C ((m : R) * α) * PowerSeries.X ^ (m - 1))) +
            (s * sinv) * (h * d⁄dX g) := by ring
      _ = _ := by rw [hh, hssinv]; ring
  rw [hprod, mul_add, map_add]; congr 1
  rw [show U * (sinv * (PowerSeries.C ((m : R) * α) * PowerSeries.X ^ (m - 1))) =
      PowerSeries.X ^ (m - 1) * (U * sinv * PowerSeries.C ((m : R) * α)) by ring,
    PowerSeries.coeff_X_pow_mul']
  simp only [le_rfl, ↓reduceIte, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_mul, PowerSeries.constantCoeff_C, hsinv0, mul_one]

private lemma coeff_jetPoly {R : Type*} [CommRing R] (m : ℕ) (v : Fin (m + 1) → R)
    (i : ℕ) (hi : i ≤ m) :
    PowerSeries.coeff i (∑ j : Fin (m + 1), PowerSeries.C (v j) * PowerSeries.X ^ j.val) =
      v ⟨i, Nat.lt_succ_of_le hi⟩ := by
  simp only [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  rw [Finset.sum_eq_single ⟨i, Nat.lt_succ_of_le hi⟩]
  · simp
  · intro j _ hj; simp [show i ≠ j.val from fun h ↦ hj (Fin.ext h.symm)]
  · intro h; exact (h (Finset.mem_univ _)).elim

private noncomputable def jetLogDerivCoeff {R : Type*} [Field R]
    (m : ℕ) (U : PowerSeries R) (v : Fin (m + 1) → R) : R :=
  let _ := Classical.propDecidable
  let g : PowerSeries R := ∑ i : Fin (m + 1), PowerSeries.C (v i) * PowerSeries.X ^ i.val
  if hv : v ⟨0, Nat.succ_pos m⟩ ≠ 0 then
    have hu : IsUnit g := PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_jetPoly m v 0 (Nat.zero_le m)]
      exact hv.isUnit)
    PowerSeries.coeff (m - 1) (U * (hu.unit⁻¹.val * d⁄dX g))
  else 0

private lemma jetLogDerivCoeff_eq_of_powerSeries {R : Type*} [Field R]
    {m : ℕ} (hm : 1 ≤ m) (U g h : PowerSeries R) (hh : g * h = 1) (v : Fin (m + 1) → R)
    (hv : ∀ i : Fin (m + 1), PowerSeries.coeff i.val g = v i) :
    jetLogDerivCoeff m U v = PowerSeries.coeff (m - 1) (U * (h * d⁄dX g)) := by
  have hv0 : v ⟨0, Nat.succ_pos m⟩ ≠ 0 := by
    rw [← hv ⟨0, Nat.succ_pos m⟩]; intro h0
    have h1 := congrArg (PowerSeries.coeff 0) hh
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, zero_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one] at h1
    exact zero_ne_one h1
  unfold jetLogDerivCoeff; dsimp only; split_ifs
  have hu : IsUnit (∑ i : Fin (m + 1), PowerSeries.C (v i) * PowerSeries.X ^ i.val) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_jetPoly m v 0 (Nat.zero_le m)]
      exact hv0.isUnit)
  exact coeff_logDeriv_mul_eq_of_coeff_eq U
    (by have := Units.mul_inv hu.unit; rwa [hu.unit_spec] at this) hh hm
    fun i hi ↦ by rw [coeff_jetPoly m v i hi, hv ⟨i, Nat.lt_succ_of_le hi⟩]

private lemma jetLogDerivCoeff_shear {R : Type*} [Field R]
    {m : ℕ} (hm : 1 ≤ m) (U : PowerSeries R) (v : Fin (m + 1) → R)
    (hv0 : v ⟨0, Nat.succ_pos m⟩ ≠ 0) (α : R) :
    let v' : Fin (m + 1) → R := fun i ↦
      if i.val = m then v i + α * v ⟨0, Nat.succ_pos m⟩ else v i
    jetLogDerivCoeff m U v' =
      jetLogDerivCoeff m U v + PowerSeries.constantCoeff U * ((m : R) * α) := by
  intro v'
  set g₁ : PowerSeries R := ∑ i : Fin (m + 1), PowerSeries.C (v i) * PowerSeries.X ^ i.val
  obtain ⟨u, hu_eq⟩ : IsUnit g₁ := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_jetPoly m v 0 (Nat.zero_le m)]
    exact hv0.isUnit)
  have hh₁ : g₁ * (u⁻¹ : (PowerSeries R)ˣ).val = 1 := by rw [← hu_eq]; exact Units.mul_inv u
  obtain ⟨h', hh', hlt, hm_eq, hshear⟩ := coeff_logDeriv_mul_shear U hh₁ hm α
  have h1 := jetLogDerivCoeff_eq_of_powerSeries hm U g₁ u⁻¹.val hh₁ v fun i ↦
    coeff_jetPoly m v i.val (Nat.lt_succ_iff.mp i.isLt)
  have h2 : jetLogDerivCoeff m U v' =
      PowerSeries.coeff (m - 1)
        (U * (h' * d⁄dX (g₁ * (1 + PowerSeries.C α * PowerSeries.X ^ m)))) := by
    refine jetLogDerivCoeff_eq_of_powerSeries hm U _ h' hh' v' fun i ↦ ?_
    by_cases him : i.val = m
    · simp only [v', him, ↓reduceIte]
      rw [hm_eq, coeff_jetPoly m v m le_rfl, coeff_jetPoly m v 0 (Nat.zero_le m)]
      congr 1; exact congrArg v (Fin.ext him.symm)
    · have hilt : i.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) him
      simp only [v', him, ↓reduceIte]; rw [hlt i.val hilt, coeff_jetPoly m v i.val hilt.le]
  rw [h2, hshear, ← h1]

end PowerSeriesShear

/-! ### 2. Residue-theorem reciprocity and polynomiality over an arbitrary finite field -/

section Polynomiality

private lemma divFieldTraceEval_principal_add_eq_sub_sum_jet (p : ℕ)
    {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
    [∀ P : Place k K, Algebra.IsSeparable k P.ResidueField]
    (hK : IsFunctionField k K) (hex : IsIntegrallyClosedIn k K)
    (S : Finset (Place k K)) (m : Place k K → ℕ)
    {x : K} (hprime : ∀ P ∈ S, ¬ p ∣ m P) (hreg : ∀ P : Place k K, P ∉ S → x ∈ P.integers)
    (t : Place k K → K) (ht : ∀ P, P.ord (t P) = 1)
    (uS : ∀ P : S, P.val.integers) (huS : ∀ P : S, (uS P : K) = t P.val ^ m P.val * x)
    (D₀ : Divisor k K) {h : K} (hh0 : h ≠ 0) (hhS : ∀ P ∈ S, P.ord h = 0) :
    divFieldTraceEval x (Divisor.principal hK (Units.mk0 h hh0) + D₀) =
      divFieldTraceEval x D₀ -
        ∑ P : S,
          Algebra.trace k P.val.ResidueField
            (jetLogDerivCoeff (m P.val)
              (P.val.powerSeriesExpansionResidueField (ht P.val) (uS P))
              (fun i : Fin (m P.val + 1) ↦
                PowerSeries.coeff i.val (P.val.powerSeriesExpansionResidueField (ht P.val)
                  ⟨h, P.val.mem_integers_iff_ord_nonneg.mpr (by rw [hhS P.val P.property])⟩))) := by
  classical
  have htr : ∀ P : Place k K, Transcendental k (t P) :=
    fun P ↦ (P.transcendental_and_isSeparable_adjoin_of_ord_eq_one hK (ht P)).1
  have _ : ∀ P : Place k K, Algebra.IsSeparable k⟮t P⟯ K :=
    fun P ↦ (P.transcendental_and_isSeparable_adjoin_of_ord_eq_one hK (ht P)).2
  set ω : KaehlerDifferential k K := (x * h⁻¹) • KaehlerDifferential.D k K h
  have hcoord : ∀ P : Place k K,
      (kaehlerBasisOfSeparating (htr P)).coord () ω =
        x * h⁻¹ * derivativeOfSeparating (htr P) h := fun P ↦ by
    simp only [ω, LinearMap.map_smul, smul_eq_mul, Module.Basis.coord_apply,
      kaehlerBasisOfSeparating_repr_D]
  have hres0 := finsum_traceResidue_kaehlerBasisOfSeparating_coord_eq_zero hK hex t ht ω
  dsimp only at hres0
  have hterm_not_mem : ∀ P : Place k K, P ∉ S →
      P.traceResidue (ht P) ((kaehlerBasisOfSeparating (htr P)).coord () ω) =
        (P.ord h : k) * placeFieldTraceEval P x := fun P hPS ↦ by
    rw [hcoord P]
    have hxint : x ∈ P.integers := hreg P hPS
    have hdiff : x * h⁻¹ * derivativeOfSeparating (htr P) h -
        (P.ord h) • (x * (t P)⁻¹) ∈ P.integers := by
      have hmul := P.mul_mem_filtration
        (show x * h⁻¹ ∈ P.filtration (-P.ord h) by
          simpa [P.ord_inv] using P.mul_mem_filtration (P.mem_filtration_zero_iff.mpr hxint)
            (P.mem_filtration_ord h⁻¹))
        (P.derivativeOfSeparating_sub_zsmul_mem_filtration (ht P) (htr P) (P.mem_filtration_ord h))
      rw [neg_add_cancel, P.mem_filtration_zero_iff] at hmul
      rwa [show (x * h⁻¹) * (derivativeOfSeparating (htr P) h - (P.ord h) • ((t P)⁻¹ * h)) =
          x * h⁻¹ * derivativeOfSeparating (htr P) h - (P.ord h) • (x * (t P)⁻¹) by
        rw [mul_sub, mul_smul_comm]; congr 2
        calc x * h⁻¹ * ((t P)⁻¹ * h) = x * (h⁻¹ * h) * (t P)⁻¹ := by ring
          _ = x * (t P)⁻¹ := by rw [inv_mul_cancel₀ hh0, mul_one]] at hmul
    rw [Place.traceResidue_apply, P.residueResidueField_eq_of_sub_mem_integers (ht P) hdiff,
      map_zsmul, map_zsmul, ← Place.traceResidue_apply,
      show x * (t P)⁻¹ = ((⟨x, hxint⟩ : P.integers) : K) * (t P)⁻¹ from rfl,
      P.traceResidue_mul_inv_uniformizer (ht P), ← placeFieldTraceEval_of_mem_integers hxint,
      zsmul_eq_mul]
  have hterm_mem : ∀ P : S,
      P.val.traceResidue (ht P.val) ((kaehlerBasisOfSeparating (htr P.val)).coord () ω) =
        Algebra.trace k P.val.ResidueField
          (jetLogDerivCoeff (m P.val)
            (P.val.powerSeriesExpansionResidueField (ht P.val) (uS P))
            (fun i : Fin (m P.val + 1) ↦
              PowerSeries.coeff i.val (P.val.powerSeriesExpansionResidueField (ht P.val)
                ⟨h, P.val.mem_integers_iff_ord_nonneg.mpr (by rw [hhS P.val P.property])⟩))) :=
                    fun P ↦ by
    rw [hcoord P.val, Place.traceResidue_apply]; congr 1
    have hmpos : 1 ≤ m P.val :=
        Nat.pos_of_ne_zero fun h0 ↦ hprime P.val P.property (h0 ▸ dvd_zero p)
    have hh_mem : h ∈ P.val.integers :=
        P.val.mem_integers_iff_ord_nonneg.mpr (by rw [hhS P.val P.property])
    let hP : P.val.integers := ⟨h, hh_mem⟩
    let hinvP : P.val.integers :=
      ⟨h⁻¹, P.val.mem_integers_iff_ord_nonneg.mpr
          (by rw [P.val.ord_inv, hhS P.val P.property, neg_zero])⟩
    let dhP : P.val.integers :=
      ⟨derivativeOfSeparating (htr P.val) h,
        P.val.derivativeOfSeparating_mem_integers (ht P.val) (htr P.val) hh_mem⟩
    have hprod_eq : t P.val ^ (m P.val - 1 + 1) * (x * h⁻¹ * derivativeOfSeparating (htr P.val) h) =
        ((uS P * (hinvP * dhP) : P.val.integers) : K) := by
      rw [Nat.sub_add_cancel hmpos]; change _ = (uS P : K) * (h⁻¹ * _); rw [huS P]; ring
    have hprod_mem : t P.val ^ (m P.val - 1 +
        1) * (x * h⁻¹ * derivativeOfSeparating (htr P.val) h) ∈
        P.val.integers := hprod_eq ▸ (uS P * (hinvP * dhP)).property
    rw [P.val.residueResidueField_eq_coeff_powerSeriesExpansionResidueField (ht P.val) (m P.val - 1)
      hprod_mem, show (⟨_, hprod_mem⟩ : P.val.integers) = uS P * (hinvP * dhP) from
        Subtype.ext hprod_eq,
      map_mul (P.val.powerSeriesExpansionResidueField (ht P.val)),
      map_mul (P.val.powerSeriesExpansionResidueField (ht P.val))]
    set U := P.val.powerSeriesExpansionResidueField (ht P.val) (uS P)
    set G := P.val.powerSeriesExpansionResidueField (ht P.val) hP
    set Hinv := P.val.powerSeriesExpansionResidueField (ht P.val) hinvP
    set dH := P.val.powerSeriesExpansionResidueField (ht P.val) dhP
    have hGH : G * Hinv = 1 := by
      rw [← map_mul, show hP * hinvP = 1 from Subtype.ext (mul_inv_cancel₀ hh0), map_one]
    have hdH : dH = d⁄dX G := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := P.val.ResidueField)
      (by rw [PowerSeries.coe_derivative, ← P.val.laurentSeriesExpansionResidueField_coe
          (ht P.val) dhP,
            ← P.val.laurentSeriesExpansionResidueField_coe (ht P.val) hP]
          exact P.val.laurentSeriesExpansionResidueField_derivativeOfSeparating (ht P.val)
              (htr P.val) h)
    rw [hdH]; exact (jetLogDerivCoeff_eq_of_powerSeries hmpos U G Hinv hGH _ fun _ ↦ rfl).symm
  set Dp : Divisor k K := Divisor.principal hK (Units.mk0 h hh0)
  have hdisj : Disjoint S Dp.support := Finset.disjoint_left.mpr fun P hPS hPD ↦ by
    have hne := mem_support_iff.mp hPD; simp [Dp, Divisor.coeff_principal, hhS P hPS] at hne
  rw [finsum_eq_sum_of_support_subset _ (s := S ∪ Dp.support) fun P hP ↦ by
      rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe]
      by_cases hPS : P ∈ S
      · exact Or.inl hPS
      · rw [Function.mem_support, hterm_not_mem P hPS] at hP
        exact Or.inr (mem_support_iff.mpr (by
          simpa [Dp, Divisor.coeff_principal] using fun h0 ↦ hP (by simp [h0]))),
    Finset.sum_union hdisj,
    show ∑ P ∈ Dp.support, P.traceResidue (ht P) ((kaehlerBasisOfSeparating (htr P)).coord () ω) =
        divFieldTraceEval x Dp by
      rw [divFieldTraceEval_def, Finsupp.sum]
      exact Finset.sum_congr rfl fun P hPD ↦ by
        rw [hterm_not_mem P (Finset.disjoint_right.mp hdisj hPD)]
        change ((P.ord h : ℤ) : k) * placeFieldTraceEval P x = ((coeff Dp P : ℤ) : k) * _
        rw [show coeff Dp P = P.ord h from Divisor.coeff_principal hK _ P],
    ← Finset.sum_coe_sort S, Finset.sum_congr rfl fun P _ ↦ hterm_mem P] at hres0
  rw [divFieldTraceEval_add]; linear_combination hres0

private lemma sum_completeLinearSystemDisjoint_eq_zero (p : ℕ) [Fact p.Prime]
    {k K : Type*} [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (hex : IsIntegrallyClosedIn k K)
    (S : Finset (Place k K)) (m : Place k K → ℕ)
    (hS : S.Nonempty) {x : K} (hord : ∀ P ∈ S, P.ord x = -(m P : ℤ))
    (hprime : ∀ P ∈ S, ¬ p ∣ m P) (hreg : ∀ P : Place k K, P ∉ S → x ∈ P.integers)
    {D₀ : Divisor k K} (hD₀_disj : ∀ P ∈ S, coeff D₀ P = 0)
    (hdeg : 2 * (genus k K : ℤ) - 2 + ∑ P ∈ S, ((m P : ℤ) + 1) * (P.degree : ℤ) <
      Divisor.degree D₀)
    {a : ZMod p} (ha : a ≠ 0) :
    ∑ D ∈ (Divisor.finite_completeLinearSystem hK hex D₀).toFinset.filter
        (fun D ↦ ∀ P ∈ S, coeff D P = 0),
      (FiniteField.traceAddChar p k (divFieldTraceEval x D)) ^ a.val = 0 := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  have _ : ∀ P : Place k K, Algebra.IsSeparable k P.ResidueField :=
    fun P ↦ P.isSeparable_residueField_of_perfectField hK
  have _ : ∀ P : Place k K, FiniteDimensional k P.ResidueField :=
    fun P ↦ P.finiteDimensional_residueField hK
  have _ : ∀ P : Place k K, Finite P.ResidueField := fun P ↦ Module.finite_of_finite k
  have _ : FiniteDimensional k ↥(riemannRochSpace D₀) := finiteDimensional_riemannRochSpace hK D₀
  have _ : Finite ↥(riemannRochSpace D₀) := Module.finite_of_finite k
  choose t ht0 ht using fun P : Place k K ↦ P.exists_ne_zero_ord_eq 1
  obtain ⟨P₀, hP₀⟩ := hS
  have hx0 : x ≠ 0 := by
    rintro rfl
    have hm0 : 0 < m P₀ := Nat.pos_of_ne_zero fun h0 ↦ hprime P₀ hP₀ (h0 ▸ dvd_zero p)
    have := hord P₀ hP₀; rw [P₀.ord_zero] at this; omega
  let uS : ∀ P : S, P.val.integers := fun P ↦
    ⟨t P.val ^ m P.val * x, by
      rw [P.val.mem_integers_iff_ord_nonneg, P.val.ord_mul (pow_ne_zero _ (ht0 P.val)) hx0,
        P.val.ord_pow, ht P.val, mul_one, hord P.val P.property, add_neg_cancel]⟩
  have hmem_int : ∀ (h : ↥(riemannRochSpace D₀)) (P : Place k K), P ∈ S → (h : K) ∈ P.integers :=
    fun h P hPS ↦ by
      rcases eq_or_ne (h : K) 0 with h0 | hne
      · rw [h0]; exact P.integers.zero_mem
      · rw [P.mem_integers_iff_ord_nonneg]
        simpa [hD₀_disj P hPS] using (mem_riemannRochSpace_iff_neg_le_ord hne).mp h.property P
  let V := ∀ P : S, Fin (m P.val + 1) → P.val.ResidueField
  have _ : FiniteDimensional k V := inferInstance
  have _ : Finite V := Module.finite_of_finite k
  let ev : ↥(riemannRochSpace D₀) →ₗ[k] V :=
    { toFun := fun h P i ↦
        PowerSeries.coeff i.val
          (P.val.powerSeriesExpansionResidueField (ht P.val) ⟨(h : K), hmem_int h P.val P.property⟩)
      map_add' := fun h₁ h₂ ↦ by
        ext P i
        rw [show (⟨((h₁ +
            h₂ : ↥(riemannRochSpace D₀)) : K), hmem_int _ P.val P.property⟩ : P.val.integers) =
          ⟨h₁.val, hmem_int h₁ P.val P.property⟩ +
              ⟨h₂.val, hmem_int h₂ P.val P.property⟩ from rfl, map_add, map_add]; rfl
      map_smul' := fun c h ↦ by
        ext P i
        rw [show (⟨((c • h : ↥(riemannRochSpace D₀)) : K), hmem_int _ P.val P.property⟩ :
            P.val.integers) =
          algebraMap k P.val.integers c * ⟨h.val, hmem_int h P.val P.property⟩ from
            Subtype.ext (Algebra.smul_def c h.val),
          map_mul, AlgHom.commutes,
          IsScalarTower.algebraMap_apply k P.val.ResidueField (P.val.ResidueField⟦X⟧) c]
        change PowerSeries.coeff i.val (PowerSeries.C (algebraMap k P.val.ResidueField c) * _) = _
        rw [PowerSeries.coeff_C_mul, ← Algebra.smul_def]; rfl }
  set D_cond : Divisor k K := ∑ P ∈ S, ((m P : ℤ) + 1) • ofPoint P
  have hdeg_cond : Divisor.degree D_cond = ∑ P ∈ S, ((m P : ℤ) + 1) * (P.degree : ℤ) := by
    simp [D_cond, map_sum, Divisor.degree_zsmul, Divisor.degree_ofPoint]
  have hcoeff_Dcond : ∀ P, coeff D_cond P = if P ∈ S then (m P : ℤ) + 1 else 0 := fun P ↦ by
    have hsum : ∀ T : Finset (Place k K),
        coeff (∑ Q ∈ T, ((m Q : ℤ) + 1) • ofPoint Q) P =
          ∑ Q ∈ T, coeff (((m Q : ℤ) + 1) • ofPoint Q) P := fun T ↦
      Finset.induction_on T (by simp) fun Q T hQT ih ↦ by
        simp [Finset.sum_insert hQT, coeff_add, ih]
    rw [show coeff D_cond P = ∑ Q ∈ S, coeff (((m Q : ℤ) + 1) • ofPoint Q) P from hsum S]
    by_cases hPS : P ∈ S
    · simp only [hPS, ↓reduceIte]
      rw [Finset.sum_eq_single P (fun Q _ hQP ↦ by
          rw [coeff_zsmul, coeff_ofPoint_of_ne (Ne.symm hQP), mul_zero])
        (fun h ↦ (h hPS).elim), coeff_zsmul, coeff_ofPoint_self, mul_one]
    · simp only [hPS, ↓reduceIte]
      exact Finset.sum_eq_zero fun Q hQ ↦ by
        have hQP : Q ≠ P := fun h ↦ hPS (h ▸ hQ)
        rw [coeff_zsmul, coeff_ofPoint_of_ne hQP.symm, mul_zero]
  have hker_iff : ∀ h : ↥(riemannRochSpace D₀),
      h ∈ LinearMap.ker ev ↔ (h : K) ∈ riemannRochSpace (D₀ - D_cond) := fun h ↦ by
    rw [LinearMap.mem_ker]; refine ⟨fun hev ↦ ?_, fun hmem ↦ ?_⟩
    · rcases eq_or_ne (h : K) 0 with h0 | hne
      · rw [h0]; exact zero_mem _
      refine (mem_riemannRochSpace_iff_neg_le_ord hne).mpr fun P ↦ ?_
      by_cases hPS : P ∈ S
      · have hfilt : (h : K) ∈ P.filtration ((m P + 1 : ℕ) : ℤ) := by
          rw [P.mem_filtration_iff_le_order_powerSeriesExpansionResidueField (ht P) (m P + 1)
            ⟨h.val, hmem_int h P hPS⟩, PowerSeries.nat_le_order_iff]
          exact fun i hi ↦ congrFun (congrFun hev ⟨P, hPS⟩) ⟨i, hi⟩
        have hord_ge := (P.mem_filtration_iff_le_ord hne).mp hfilt
        rw [coeff_sub, hD₀_disj P hPS, hcoeff_Dcond P]; simp only [hPS, ↓reduceIte]
        push_cast at hord_ge; omega
      · rw [coeff_sub, hcoeff_Dcond P]; simp only [hPS, ↓reduceIte, sub_zero]
        exact (mem_riemannRochSpace_iff_neg_le_ord hne).mp h.property P
    · ext P i; change ev h P i = 0
      rcases eq_or_ne (h : K) 0 with h0 | hne
      · simp only [ev, LinearMap.coe_mk, AddHom.coe_mk,
          show (⟨(h : K), hmem_int h P.val P.property⟩ : P.val.integers) =
              0 from Subtype.ext h0, map_zero]
      · have hord_le := (mem_riemannRochSpace_iff_neg_le_ord hne).mp hmem P.val
        rw [coeff_sub, hD₀_disj P.val P.property, hcoeff_Dcond P.val] at hord_le
        simp only [P.property, ↓reduceIte] at hord_le
        have hfilt := (P.val.mem_filtration_iff_le_ord hne).mpr (by push_cast; omega :
          ((m P.val + 1 : ℕ) : ℤ) ≤ P.val.ord (h : K))
        exact (PowerSeries.nat_le_order_iff.mp
          ((P.val.mem_filtration_iff_le_order_powerSeriesExpansionResidueField (ht P.val)
              (m P.val + 1)
            ⟨h.val, hmem_int h P.val P.property⟩).mp hfilt)) i.val i.isLt
  have hfin_ker : Module.finrank k (LinearMap.ker ev) = Divisor.dim (D₀ - D_cond) := by
    have hle_sub : riemannRochSpace (D₀ - D_cond) ≤ riemannRochSpace D₀ := by
      refine riemannRochSpace_mono ?_; rw [sub_le_self_iff]
      exact le_iff.mpr fun P ↦ by rw [coeff_zero, hcoeff_Dcond P]; split_ifs <;> positivity
    let e_ker : LinearMap.ker ev ≃ₗ[k] ↥(riemannRochSpace (D₀ - D_cond)) :=
      { toFun := fun ⟨h, hh⟩ ↦ ⟨h.val, (hker_iff h).mp hh⟩, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl,
        invFun := fun ⟨z, hz⟩ ↦ ⟨⟨z, hle_sub hz⟩, (hker_iff ⟨z, hle_sub hz⟩).mpr hz⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [e_ker.finrank_eq, Divisor.dim_def]
  have hdeg_cond_nonneg : 0 ≤ Divisor.degree D_cond :=
    hdeg_cond ▸ Finset.sum_nonneg fun P _ ↦ mul_nonneg (by positivity) (Nat.cast_nonneg _)
  have hdim_D₀ : (Divisor.dim D₀ : ℤ) = Divisor.degree D₀ + 1 - genus k K :=
    Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hK hex
      (by rw [hdeg_cond] at hdeg_cond_nonneg; omega)
  have hdim_sub : (Divisor.dim (D₀ - D_cond) : ℤ) =
      Divisor.degree (D₀ - D_cond) + 1 - genus k K :=
    Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hK hex
      (by rw [map_sub, hdeg_cond]; omega)
  have hfin_V : (Module.finrank k V : ℤ) = Divisor.degree D_cond := by
    rw [hdeg_cond]
    change (Module.finrank k (∀ P : S, Fin (m P.val + 1) → P.val.ResidueField) : ℤ) = _
    rw [Module.finrank_pi_fintype]
    simp_rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Place.degree_eq_finrank]
    rw [Finset.sum_coe_sort S (fun P ↦ (m P + 1) * P.degree)]; push_cast; rfl
  have hev_surj : Function.Surjective ev := by
    rw [← LinearMap.range_eq_top]; refine Submodule.eq_top_of_finrank_eq ?_
    have hrn := LinearMap.finrank_range_add_finrank_ker ev
    rw [hfin_ker, ← Divisor.dim_def D₀] at hrn
    have hrnZ : (Module.finrank k (LinearMap.range ev) : ℤ) +
        (Divisor.dim (D₀ - D_cond) : ℤ) = (Divisor.dim D₀ : ℤ) := by exact_mod_cast hrn
    rw [hdim_D₀, hdim_sub, map_sub] at hrnZ
    exact_mod_cast (by linarith : (Module.finrank k (LinearMap.range ev) : ℤ) =
      (Module.finrank k V : ℤ))
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype ↥(riemannRochSpace D₀) := Fintype.ofFinite ↥(riemannRochSpace D₀)
  let _ : Fintype (LinearMap.ker ev) := Fintype.ofFinite (LinearMap.ker ev)
  let V_unit : Finset V := Finset.univ.filter fun v ↦ ∀ P : S, v P ⟨0, Nat.succ_pos _⟩ ≠ 0
  let L_unit : Finset ↥(riemannRochSpace D₀) := Finset.univ.filter fun h ↦ ev h ∈ V_unit
  set C_disj : Finset (Divisor k K) :=
    (Divisor.finite_completeLinearSystem hK hex D₀).toFinset.filter (fun D ↦ ∀ P ∈ S, coeff D P = 0)
  have hmem_L_unit : ∀ h : ↥(riemannRochSpace D₀),
      h ∈ L_unit ↔ (h : K) ≠ 0 ∧ ∀ P ∈ S, P.ord (h : K) = 0 := fun h ↦ by
    simp only [L_unit, V_unit, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.forall]
    have hpt : ∀ (P : Place k K) (hPS : P ∈ S),
        ev h ⟨P, hPS⟩ ⟨0, Nat.succ_pos _⟩ ≠ 0 ↔ IsUnit (⟨h.val, hmem_int h P hPS⟩ : P.integers) :=
      fun P hPS ↦ by
        change PowerSeries.coeff 0 (P.powerSeriesExpansionResidueField (ht P) _) ≠ 0 ↔ _
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
          P.constantCoeff_powerSeriesExpansionResidueField (ht P),
          IsLocalRing.residue_ne_zero_iff_isUnit]
    refine ⟨fun hall ↦ ?_, fun ⟨hne0, hord0⟩ P hPS ↦ (hpt P hPS).mpr <|
      isUnit_iff_exists_inv.mpr ⟨⟨h.val⁻¹, P.mem_integers_iff_ord_nonneg.mpr
        (by rw [P.ord_inv, hord0 P hPS, neg_zero])⟩, Subtype.ext (mul_inv_cancel₀ hne0)⟩⟩
    have hne0 : (h : K) ≠ 0 := fun h0 ↦ ((hpt P₀ hP₀).mp (hall P₀ hP₀)).ne_zero (Subtype.ext h0)
    refine ⟨hne0, fun P hPS ↦ ?_⟩
    obtain ⟨w, hw⟩ := (hpt P hPS).mp (hall P hPS)
    have hge : 0 ≤ P.ord (h : K) := P.mem_integers_iff_ord_nonneg.mp (hmem_int h P hPS)
    have hinv_eq : (h : K)⁻¹ = (((w⁻¹ : (P.integers)ˣ) : P.integers) : K) :=
      mul_left_cancel₀ hne0 (by
        have hmul : ((w : P.integers) : K) * (((w⁻¹ : (P.integers)ˣ) : P.integers) : K) = 1 :=
          congrArg Subtype.val (Units.mul_inv w)
        rw [show ((w : P.integers) : K) = (h : K) from congrArg Subtype.val hw] at hmul
        rw [mul_inv_cancel₀ hne0, hmul])
    have hle : P.ord (h : K) ≤ 0 := by
      have := P.mem_integers_iff_ord_nonneg.mp (hinv_eq ▸ ((w⁻¹ :
          (P.integers)ˣ) : P.integers).property)
      rw [P.ord_inv] at this; omega
    omega
  let φ : ↥(riemannRochSpace D₀) → Divisor k K := fun h ↦
    if hh : (h : K) ≠ 0 then Divisor.principal hK (Units.mk0 h.val hh) + D₀ else 0
  have hφ_of : ∀ (h : ↥(riemannRochSpace D₀)) (hh : (h : K) ≠ 0),
      φ h = Divisor.principal hK (Units.mk0 h.val hh) + D₀ := fun h hh ↦ by
    dsimp only [φ]; split_ifs; rfl
  have hφ_maps : ∀ h ∈ L_unit, φ h ∈ C_disj := fun h hh ↦ by
    obtain ⟨hne0, hord0⟩ := (hmem_L_unit h).mp hh
    rw [hφ_of h hne0]; simp only [C_disj, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨((Place.orderSystem hK).mem_completeLinearSystem).mpr
      ⟨(mem_riemannRochSpace_units_iff hK).mp h.property, (Divisor.linearlyEquivalent_iff hK).mpr
        ⟨(Units.mk0 h.val hne0)⁻¹, by rw [Divisor.principal_inv]; abel⟩⟩, fun P hPS ↦ by
      rw [coeff_add, Divisor.coeff_principal, Units.val_mk0, hord0 P hPS, hD₀_disj P hPS, add_zero]⟩
  have hφ_fiber_card : ∀ D ∈ C_disj,
      (L_unit.filter fun h ↦ φ h = D).card = Fintype.card k - 1 := fun D hD ↦ by
    simp only [C_disj, Finset.mem_filter, Set.Finite.mem_toFinset] at hD
    obtain ⟨h0_eff, hlin⟩ := ((Place.orderSystem hK).mem_completeLinearSystem).mp hD.1
    obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hK).mp hlin.symm
    have hzD : Divisor.principal hK z + D₀ = D := by rw [hz]; abel
    let h₀ : ↥(riemannRochSpace D₀) :=
      ⟨(z : K), (mem_riemannRochSpace_units_iff hK).mpr (hzD.symm ▸ h0_eff)⟩
    have hh₀_ne : (h₀ : K) ≠ 0 := Units.ne_zero z
    have hφh₀ : φ h₀ = D := by
      rw [hφ_of h₀ hh₀_ne, show Units.mk0 (z : K) hh₀_ne = z from Units.ext rfl, hzD]
    have hord_h₀ : ∀ P ∈ S, P.ord (h₀ : K) = 0 := fun P hPS ↦ by
      have h := congrArg (fun E ↦ coeff E P) hzD
      rwa [coeff_add, Divisor.coeff_principal, hD₀_disj P hPS, add_zero, hD.2 P hPS] at h
    have hfilt_eq : L_unit.filter (fun h ↦ φ h = D) =
        Finset.univ.image (fun c : kˣ ↦ (c : k) • h₀) := by
      ext h; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hhL, hφh⟩ ↦ ?_, ?_⟩
      · obtain ⟨hne, -⟩ := (hmem_L_unit h).mp hhL
        rw [hφ_of h hne, ← hφh₀, hφ_of h₀ hh₀_ne] at hφh
        obtain ⟨c, hc⟩ :=
          Divisor.exists_units_algebraMap_mul_of_principal_eq hK hex (add_right_cancel hφh)
        exact ⟨c, Subtype.ext (by
          rw [Submodule.coe_smul_of_tower, Algebra.smul_def]; exact hc.symm)⟩
      · rintro ⟨c, rfl⟩
        have hc_ne : algebraMap k K (c : k) ≠ 0 := (_root_.map_ne_zero _).mpr c.ne_zero
        have hch_ne : (((c : k) • h₀ : ↥(riemannRochSpace D₀)) : K) ≠ 0 := by
          rw [Submodule.coe_smul_of_tower, Algebra.smul_def]; exact mul_ne_zero hc_ne hh₀_ne
        have hprinc : Divisor.principal hK (Units.mk0 _ hch_ne) =
            Divisor.principal hK (Units.mk0 (h₀ : K) hh₀_ne) := by
          rw [show Units.mk0 _ hch_ne = Units.mk0 (algebraMap k K (c : k)) hc_ne *
              Units.mk0 (h₀ : K) hh₀_ne from Units.ext (by simp [Algebra.smul_def]),
            Divisor.principal_mul, (Divisor.principal_eq_zero_iff hK hex _).mpr ⟨(c : k), rfl⟩,
            zero_add]
        exact ⟨(hmem_L_unit _).mpr ⟨hch_ne, fun P hPS ↦ by
            simpa [Divisor.coeff_principal, hord_h₀ P hPS] using
              congrArg (fun E ↦ coeff E P) hprinc⟩,
          by rw [hφ_of _ hch_ne, hprinc, ← hφh₀, hφ_of h₀ hh₀_ne]⟩
    rw [hfilt_eq, Finset.card_image_of_injective _ fun c₁ c₂ heq ↦ Units.ext <|
      (algebraMap k K).injective <| mul_right_cancel₀ hh₀_ne <| by
        simpa only [Submodule.coe_smul_of_tower, Algebra.smul_def] using congrArg Subtype.val heq,
      Finset.card_univ, Fintype.card_units]
  suffices hL0 : ∑ h ∈ L_unit,
      (FiniteField.traceAddChar p k (divFieldTraceEval x (φ h))) ^ a.val = 0 by
    have hsum_L_eq : ∑ h ∈ L_unit,
          (FiniteField.traceAddChar p k (divFieldTraceEval x (φ h))) ^ a.val =
        ((Fintype.card k - 1 : ℕ) : ℂ) * ∑ D ∈ C_disj,
          (FiniteField.traceAddChar p k (divFieldTraceEval x D)) ^ a.val := by
      rw [← Finset.sum_fiberwise_of_maps_to hφ_maps, Finset.mul_sum]
      exact Finset.sum_congr rfl fun D hD ↦ by
        rw [Finset.sum_congr rfl (fun h hh ↦ by rw [(Finset.mem_filter.mp hh).2]),
          Finset.sum_const, nsmul_eq_mul, hφ_fiber_card D hD]
    rw [hL0] at hsum_L_eq
    have := Fintype.one_lt_card (α := k)
    exact (mul_eq_zero.mp hsum_L_eq.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  let Ψ : V → k := fun v ↦
    ∑ P : S, Algebra.trace k P.val.ResidueField
      (jetLogDerivCoeff (m P.val) (P.val.powerSeriesExpansionResidueField (ht P.val) (uS P)) (v P))
  have hrec : ∀ h ∈ L_unit, divFieldTraceEval x (φ h) = divFieldTraceEval x D₀ - Ψ (ev h) :=
    fun h hh ↦ by
      obtain ⟨hne, hord0⟩ := (hmem_L_unit h).mp hh
      rw [hφ_of h hne]
      exact divFieldTraceEval_principal_add_eq_sub_sum_jet p hK hex S m hprime hreg t ht uS
        (fun _ ↦ rfl) D₀ hne hord0
  have hev_fiber_card : ∀ v ∈ V_unit,
      (L_unit.filter fun h ↦ ev h = v).card = Fintype.card (LinearMap.ker ev) := fun v hv ↦ by
    obtain ⟨h_v, hh_v⟩ := hev_surj v
    have hbij : L_unit.filter (fun h ↦ ev h = v) =
        Finset.univ.image (fun z : LinearMap.ker ev ↦ h_v + z.val) := by
      ext h; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, hevh⟩ ↦ ⟨⟨h - h_v, by rw [LinearMap.mem_ker, map_sub, hevh, hh_v, sub_self]⟩,
          add_sub_cancel h_v h⟩, ?_⟩
      rintro ⟨z, rfl⟩
      have hevz : ev (h_v + z.val) = v := by
          rw [map_add, hh_v, LinearMap.mem_ker.mp z.property, add_zero]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hevz ▸ hv⟩, hevz⟩
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (add_left_cancel h)),
      Finset.card_univ]
  have hsum_V : ∑ h ∈ L_unit,
        (FiniteField.traceAddChar p k (divFieldTraceEval x (φ h))) ^ a.val =
      (Fintype.card (LinearMap.ker ev) : ℂ) *
        (FiniteField.traceAddChar p k (divFieldTraceEval x D₀)) ^ a.val *
        ∑ v ∈ V_unit, (FiniteField.traceAddChar p k (-(Ψ v))) ^ a.val := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun h hh ↦ (Finset.mem_filter.mp hh).2),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun v hv ↦ by
      rw [Finset.sum_congr rfl (fun h hh ↦ by
          obtain ⟨hhL, hevh⟩ := Finset.mem_filter.mp hh
          rw [hrec h hhL, hevh, sub_eq_add_neg, AddChar.map_add_eq_mul, mul_pow]),
        Finset.sum_const, nsmul_eq_mul, hev_fiber_card v hv, mul_assoc]
  rw [hsum_V]
  suffices hV0 : ∑ v ∈ V_unit, (FiniteField.traceAddChar p k (-(Ψ v))) ^ a.val = 0 by
    rw [hV0, mul_zero]
  let P₀S : S := ⟨P₀, hP₀⟩
  have hm₀_pos : 1 ≤ m P₀ := Nat.pos_of_ne_zero fun h0 ↦ hprime P₀ hP₀ (h0 ▸ dvd_zero p)
  set U₀ := P₀.powerSeriesExpansionResidueField (ht P₀) (uS P₀S)
  have hU₀_ne : PowerSeries.constantCoeff U₀ ≠ 0 := by
    rw [P₀.constantCoeff_powerSeriesExpansionResidueField (ht P₀),
      IsLocalRing.residue_ne_zero_iff_isUnit]
    have hu_ne : (uS P₀S : K) ≠ 0 := mul_ne_zero (pow_ne_zero _ (ht0 P₀)) hx0
    exact isUnit_iff_exists_inv.mpr ⟨⟨(uS P₀S : K)⁻¹, by
        rw [P₀.mem_integers_iff_ord_nonneg, P₀.ord_inv]
        change -(P₀.ord (t P₀ ^ m P₀ * x)) ≥ 0
        rw [P₀.ord_mul (pow_ne_zero _ (ht0 P₀)) hx0, P₀.ord_pow, ht P₀, mul_one, hord P₀ hP₀,
          add_neg_cancel, neg_zero]⟩, Subtype.ext (mul_inv_cancel₀ hu_ne)⟩
  have _ : CharP P₀.ResidueField p :=
    charP_of_injective_algebraMap (algebraMap k P₀.ResidueField).injective p
  have hm₀_ne : ((m P₀ : ℕ) : P₀.ResidueField) ≠ 0 := fun h0 ↦
    hprime P₀ hP₀ ((CharP.cast_eq_zero_iff P₀.ResidueField p (m P₀)).mp h0)
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  let _ : Algebra (ZMod p) P₀.ResidueField := ZMod.algebra P₀.ResidueField p
  have _ : IsScalarTower (ZMod p) k P₀.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      DFunLike.congr_fun (Subsingleton.elim (algebraMap (ZMod p) P₀.ResidueField)
        ((algebraMap k P₀.ResidueField).comp (algebraMap (ZMod p) k))) r
  have _ : FiniteDimensional (ZMod p) k := Module.Finite.of_finite
  obtain ⟨β, hβ⟩ := FiniteField.trace_zmod_surjective p P₀.ResidueField 1
  set α : P₀.ResidueField := (PowerSeries.constantCoeff U₀ * (m P₀ : P₀.ResidueField))⁻¹ * β
  set δk : k := Algebra.trace k P₀.ResidueField
    (PowerSeries.constantCoeff U₀ * ((m P₀ : P₀.ResidueField) * α))
  have hδk_trace : Algebra.trace (ZMod p) k δk = 1 := by
    have hmul : PowerSeries.constantCoeff U₀ * ((m P₀ : P₀.ResidueField) * α) = β := by
      simp only [α, ← mul_assoc]; rw [mul_inv_cancel₀ (mul_ne_zero hU₀_ne hm₀_ne), one_mul]
    rw [show δk = Algebra.trace k P₀.ResidueField β by simp only [δk, hmul],
      Algebra.trace_trace (R := ZMod p) (S := k) (T := P₀.ResidueField) β, hβ]
  let shearJet : P₀.ResidueField → (Fin (m P₀ + 1) → P₀.ResidueField) →
      (Fin (m P₀ + 1) → P₀.ResidueField) :=
    fun c w i ↦ if i.val = m P₀ then w i + c * w ⟨0, Nat.succ_pos _⟩ else w i
  let σ : V → V := fun v ↦ Function.update v P₀S (shearJet α (v P₀S))
  let σinv : V → V := fun v ↦ Function.update v P₀S (shearJet (-α) (v P₀S))
  have hshear_zero : ∀ c w, shearJet c w ⟨0, Nat.succ_pos _⟩ = w ⟨0, Nat.succ_pos _⟩ :=
    fun _ _ ↦ by simp only [shearJet, show (0 : ℕ) ≠ m P₀ by omega, ↓reduceIte]
  have hshear_inv : ∀ c w, shearJet (-c) (shearJet c w) = w := fun _ _ ↦ by
    ext i; simp only [shearJet, hshear_zero]; split_ifs <;> ring
  have hmem_upd : ∀ c v, v ∈ V_unit → Function.update v P₀S (shearJet c (v P₀S)) ∈ V_unit :=
    fun c v hv ↦ by
      simp only [V_unit, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      intro P; by_cases hP : P = P₀S
      · subst hP; simp only [Function.update_self, hshear_zero]; exact hv P₀S
      · simp only [Function.update_of_ne hP]; exact hv P
  have hσ_left : ∀ v, σinv (σ v) = v := fun v ↦ by
    simp only [σ, σinv, Function.update_idem, Function.update_self, hshear_inv,
      Function.update_eq_self]
  have hσ_right : ∀ v, σ (σinv v) = v := fun v ↦ by
    simp only [σ, σinv, Function.update_idem, Function.update_self,
      show ∀ w, shearJet α (shearJet (-α) w) = w from fun w ↦ by simpa using hshear_inv (-α) w,
      Function.update_eq_self]
  have hΨ_shift : ∀ v ∈ V_unit, Ψ (σ v) = Ψ v + δk := fun v hv ↦ by
    have hv₀ : v P₀S ⟨0, Nat.succ_pos _⟩ ≠ 0 := (Finset.mem_filter.mp hv).2 P₀S
    simp only [Ψ]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P₀S),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ P₀S),
      Finset.sum_congr rfl fun P hP ↦ by
        rw [show σ v P = v P from Function.update_of_ne (Finset.mem_erase.mp hP).1 _ _],
      show σ v P₀S = shearJet α (v P₀S) from Function.update_self P₀S _ v]
    have hsh := jetLogDerivCoeff_shear hm₀_pos U₀ (v P₀S) hv₀ α
    dsimp only at hsh
    rw [show jetLogDerivCoeff (m P₀S.val)
          (P₀S.val.powerSeriesExpansionResidueField (ht P₀S.val) (uS P₀S)) (shearJet α (v P₀S)) =
        jetLogDerivCoeff (m P₀) U₀ (v P₀S) +
          PowerSeries.constantCoeff U₀ * ((m P₀ : P₀.ResidueField) * α) from hsh, map_add]
    ring
  set S_val : ℂ := ∑ v ∈ V_unit, (FiniteField.traceAddChar p k (-(Ψ v))) ^ a.val
  have hS_eq : S_val = (FiniteField.traceAddChar p k (-δk)) ^ a.val * S_val := by
    have hreidx : S_val = ∑ v ∈ V_unit, (FiniteField.traceAddChar p k (-(Ψ (σ v)))) ^ a.val :=
      Finset.sum_nbij' σinv σ (fun v hv ↦ hmem_upd (-α) v hv) (fun v hv ↦ hmem_upd α v hv)
        (fun v _ ↦ hσ_right v) (fun v _ ↦ hσ_left v) (fun v _ ↦ by rw [hσ_right v])
    conv_lhs => rw [hreidx]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v hv ↦ by
      rw [hΨ_shift v hv, neg_add, AddChar.map_add_eq_mul, mul_pow, mul_comm]
  have hchar_ne : (FiniteField.traceAddChar p k (-δk)) ^ a.val ≠ 1 := by
    have hpow : (FiniteField.traceAddChar p k (-δk)) ^ a.val = ZMod.stdAddChar (-a) := by
      simpa only [mul_one, Nat.cast_one, map_neg, hδk_trace, mul_neg] using
        traceAddChar_pow_val_mul p a 1 (-δk)
    rw [hpow]; intro h1
    exact ha <| neg_eq_zero.mp <|
      ZMod.injective_stdAddChar (h1.trans (AddChar.map_zero_eq_one _).symm)
  exact (mul_eq_zero.mp (by linear_combination hS_eq :
    (1 - (FiniteField.traceAddChar p k (-δk)) ^ a.val) * S_val = 0)).resolve_left
    (sub_ne_zero.mpr hchar_ne.symm)

/-- **Polynomiality of the Artin–Schreier $L$-series over an arbitrary finite field $k$**: for
$a \in \mathbb{F}_p^\times$ and $n > 2 g(K) - 2 + \sum_{P \in S} (m_P + 1) \deg P$, the $n$-th
coefficient of `artinSchreierFieldLSeries p S x a` vanishes. -/
theorem coeff_artinSchreierFieldLSeries_eq_zero_of_gt (p : ℕ) [Fact p.Prime]
    {k K : Type*} [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (hex : IsIntegrallyClosedIn k K)
    (S : Finset (Place k K)) (m : Place k K → ℕ)
    (hS : S.Nonempty) {x : K} (hord : ∀ P ∈ S, P.ord x = -(m P : ℤ))
    (hprime : ∀ P ∈ S, ¬ p ∣ m P) (hreg : ∀ P : Place k K, P ∉ S → x ∈ P.integers)
    {a : ZMod p} (ha : a ≠ 0) {n : ℕ}
    (hn : 2 * (genus k K : ℤ) - 2 + ∑ P ∈ S, ((m P : ℤ) + 1) * (P.degree : ℤ) < (n : ℤ)) :
    PowerSeries.coeff n (artinSchreierFieldLSeries p S x a) = 0 := by
  classical
  rw [coeff_artinSchreierFieldLSeries p hK S x a n]
  set E_set : Finset (Divisor k K) := (finite_effFieldDivsDisjoint hK S n).toFinset
  rw [← Finset.sum_fiberwise_of_maps_to (g := (Place.orderSystem hK).divisorClass)
    (t := E_set.image (Place.orderSystem hK).divisorClass) fun _ hD ↦ Finset.mem_image_of_mem _ hD]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  obtain ⟨D₀, hD₀_mem, rfl⟩ := Finset.mem_image.mp hc
  have hD₀_spec := (Set.Finite.mem_toFinset _).mp hD₀_mem
  rw [show E_set.filter (fun D ↦ (Place.orderSystem hK).divisorClass D =
        (Place.orderSystem hK).divisorClass D₀) =
      (Divisor.finite_completeLinearSystem hK hex D₀).toFinset.filter
        (fun D ↦ ∀ P ∈ S, coeff D P = 0) by
    ext D; simp only [E_set, Finset.mem_filter, Set.Finite.mem_toFinset, mem_effFieldDivsDisjoint,
      (Place.orderSystem hK).mem_completeLinearSystem_iff_divisorClass]
    refine ⟨fun ⟨⟨hD0, _, hDdisj⟩, hcl⟩ ↦ ⟨⟨hD0, hcl.symm⟩, hDdisj⟩,
      fun ⟨⟨hD0, hcl⟩, hDdisj⟩ ↦ ?_⟩
    obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hK).mp
      (((Place.orderSystem hK).divisorClass_eq_iff).mp hcl)
    have h1 := congrArg Divisor.degree hz; rw [map_sub, Divisor.degree_principal hK z] at h1
    exact ⟨⟨hD0, (by linarith : Divisor.degree D = Divisor.degree D₀).trans hD₀_spec.2.1, hDdisj⟩,
      hcl.symm⟩]
  exact sum_completeLinearSystemDisjoint_eq_zero p hK hex S m hS hord hprime hreg hD₀_spec.2.2
    (by rwa [hD₀_spec.2.1]) ha

end Polynomiality

/-! ### 3. Bombieri–Weil curve exponential sum bound over an arbitrary finite field -/

section BombieriWeilCurveBound

open Polynomial

private lemma coeff_one_prod_one_sub_C_mul_X (R : Multiset ℂ) :
    ((R.map fun α ↦ 1 - C α * X).prod : ℂ[X]).coeff 1 = -R.sum := by
  induction R using Multiset.induction with
  | empty => simp [Polynomial.coeff_one]
  | cons α S ih =>
    have h0 : ((S.map fun β ↦ 1 - C β * X).prod : ℂ[X]).coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero, Polynomial.eval_multiset_prod,
        show (S.map fun β ↦ 1 - C β * X).map (Polynomial.eval 0) = Multiset.replicate S.card (1 : ℂ)
          by rw [Multiset.map_map, ← Multiset.map_const']
             exact Multiset.map_congr rfl fun _ _ ↦ by simp,
        Multiset.prod_replicate, one_pow]
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, sub_mul, one_mul,
      Polynomial.coeff_sub, show C α * X * (S.map fun β ↦ 1 - C β * X).prod =
        C α * ((S.map fun β ↦ 1 - C β * X).prod * X) by ring,
      coeff_C_mul, coeff_mul_X, h0, mul_one, ih]; ring

/-- **Bombieri–Weil exponential sum bound for `FiniteField.traceAddChar` on a function field over an
arbitrary finite field $k$**: if $K / k$ has exact constant field $k$ of characteristic $p$ and
$x \in K$ has a nonempty finite pole locus $S$ where each pole order $m_P$ is prime to $p$, then
$$
  \left\| \sum_{\substack{P \notin S \\ \deg P = 1}} \psi_0(x(P)) \right\|
    \le \left(2 g(K) - 2 + \sum_{P \in S} (m_P + 1) \deg P\right) \sqrt{|k|}.
$$ -/
theorem norm_sum_traceAddChar_placeFieldTraceEval_le (p : ℕ) [Fact p.Prime]
    {k K : Type*} [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K]
    [DecidableEq (Place k K)]
    (hK : IsFunctionField k K) (hex : IsIntegrallyClosedIn k K)
    (S : Finset (Place k K)) (m : Place k K → ℕ)
    (hS : S.Nonempty) {x : K} (hord : ∀ P ∈ S, P.ord x = -(m P : ℤ))
    (hprime : ∀ P ∈ S, ¬ p ∣ m P) (hreg : ∀ P : Place k K, P ∉ S → x ∈ P.integers) :
    ‖∑ P ∈ (finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S),
        (FiniteField.traceAddChar p k (placeFieldTraceEval P x) : ℂ)‖ ≤
      ((2 * (genus k K : ℤ) - 2 +
          ∑ P ∈ S, ((m P : ℤ) + 1) * (P.degree : ℤ) : ℤ) : ℝ) *
        Real.sqrt (Nat.card k) := by
  classical
  have _ : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  set M_int : ℤ := 2 * (genus k K : ℤ) - 2 + ∑ P ∈ S, ((m P : ℤ) + 1) * (P.degree : ℤ)
  obtain ⟨P₀, hP₀⟩ := hS
  have hm₀_pos : 1 ≤ m P₀ := Nat.pos_of_ne_zero fun h0 ↦ hprime P₀ hP₀ (h0 ▸ dvd_zero p)
  have hM_nonneg : 0 ≤ M_int := by
    have hterm := Finset.single_le_sum (f := fun P ↦ ((m P : ℤ) + 1) * (P.degree : ℤ))
      (fun P _ ↦ mul_nonneg (by positivity) (Nat.cast_nonneg _)) hP₀
    have h2 : (2 : ℤ) ≤ ((m P₀ : ℤ) + 1) * (P₀.degree : ℤ) := by
      nlinarith [P₀.one_le_degree_of_isFunctionField hK]
    omega
  set M : ℕ := M_int.toNat
  have hM_cast : (M : ℤ) = M_int := Int.toNat_of_nonneg hM_nonneg
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hord₀_neg : P₀.ord x < 0 := by rw [hord P₀ hP₀]; omega
  have hord₀_ndvd : ¬ (p : ℤ) ∣ P₀.ord x := by
    rw [hord P₀ hP₀, dvd_neg]; exact_mod_cast hprime P₀ hP₀
  have _ : Fact (Irreducible (X ^ p - X - C x : K[X])) :=
    ⟨ArtinSchreier.irreducible_X_pow_sub_X_sub_C p <|
      ne_pow_sub_self_of_exists_reduced_artinSchreier_pole (v := P₀.valuation) p
        ⟨0, by simpa only [zero_pow hp0, sub_self, sub_zero, Place.ord_valuation] using hord₀_neg,
          by simpa only [zero_pow hp0, sub_self, sub_zero, Place.ord_valuation] using hord₀_ndvd⟩⟩
  let E := AdjoinRoot (X ^ p - X - C x : K[X])
  set y : E := AdjoinRoot.root (X ^ p - X - C x : K[X])
  have hy : y ^ p - y = algebraMap K E x := ArtinSchreier.root_pow_sub_root_of_dvd dvd_rfl
  have hgen : K⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top (X ^ p - X - C x : K[X])
  let _ := ArtinSchreier.isSplittingField hy hgen
  have _ : FiniteDimensional K E :=
    Polynomial.IsSplittingField.finiteDimensional E (X ^ p - X - C x)
  have hE : IsFunctionField k E := hK.finite_extension
  have hexE : IsIntegrallyClosedIn k E :=
    isIntegrallyClosedIn_of_exists_reduced_artinSchreier_pole hK hex p hgen hy P₀
      ⟨0, by simpa only [zero_pow hp0, sub_self, sub_zero] using hord₀_neg,
        by simpa only [zero_pow hp0, sub_self, sub_zero] using hord₀_ndvd⟩
  let Pa : ZMod p → ℂ[X] := fun a ↦
    ∑ i ∈ Finset.range (M + 1),
      Polynomial.monomial i (PowerSeries.coeff i (artinSchreierFieldLSeries p S x a))
  have hPa_coe : ∀ a : ZMod p, a ≠ 0 →
      ((Pa a : ℂ[X]) : PowerSeries ℂ) = artinSchreierFieldLSeries p S x a := fun a ha ↦ by
    ext n; rw [Polynomial.coeff_coe]
    simp only [Pa, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
      Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
    split_ifs with hle
    · rfl
    · exact (coeff_artinSchreierFieldLSeries_eq_zero_of_gt p hK hex S m ⟨P₀, hP₀⟩ hord hprime hreg
        ha (by omega)).symm
  have hPa_deg : ∀ a : ZMod p, (Pa a).natDegree ≤ M := fun a ↦
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
      simp only [Pa, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
        Finset.sum_ite_eq, Finset.mem_range, show ¬ n < M + 1 by omega, ↓reduceIte]
  have hpoly : (TauCeti.zetaPolynomial k E).map (Int.castRingHom ℂ) =
      (TauCeti.zetaPolynomial k K).map (Int.castRingHom ℂ) *
        ∏ a ∈ Finset.univ.erase (0 : ZMod p), Pa a :=
    Polynomial.coe_injective ℂ <| by
      rw [zetaPolynomial_artinSchreierField_eq_prod p hK hex hgen hy S m ⟨P₀, hP₀⟩ hord hprime hreg]
      change _ = Polynomial.coeToPowerSeries.ringHom _
      rw [map_mul, map_prod]
      exact congrArg _
        (Finset.prod_congr rfl fun a ha ↦ (hPa_coe a (Finset.mem_erase.mp ha).1).symm)
  have hPa1_dvd : Pa 1 ∣ (TauCeti.zetaPolynomial k E).map (Int.castRingHom ℂ) :=
    hpoly ▸ (Finset.dvd_prod_of_mem Pa
      (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩)).mul_left _
  have hPa1_c0 : (Pa 1).coeff 0 = 1 := by
    have h0 := congrArg (PowerSeries.coeff 0) (hPa_coe 1 one_ne_zero)
    rwa [Polynomial.coeff_coe, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_artinSchreierFieldLSeries] at h0
  obtain ⟨R, hR_card, hR_ne, hR_prod⟩ := exists_multiset_one_sub_mul_X_eq hPa1_c0
  have hR_norm : ∀ ω ∈ R, ‖ω‖ = Real.sqrt (Nat.card k) := fun ω hω ↦ by
    have hPa1_eval : (Pa 1).eval ω⁻¹ = 0 := by
      rw [hR_prod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
      exact Multiset.mem_map.mpr ⟨1 - C ω * X, Multiset.mem_map_of_mem _ hω, by
        simp [mul_inv_cancel₀ (hR_ne ω hω)]⟩
    have hLE_zero : Polynomial.aeval ω⁻¹ (TauCeti.zetaPolynomial k E) = 0 := by
      obtain ⟨Q, hQ⟩ := hPa1_dvd
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      change ((TauCeti.zetaPolynomial k E).map (Int.castRingHom ℂ)).eval ω⁻¹ = 0
      rw [hQ, Polynomial.eval_mul, hPa1_eval, zero_mul]
    have hnorm := norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero hE hexE hLE_zero
    rwa [norm_inv, inv_inj] at hnorm
  have hcoeff1_sum : (Pa 1).coeff 1 =
      ∑ P ∈ (finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S),
        (FiniteField.traceAddChar p k (placeFieldTraceEval P x) : ℂ) := by
    have h1 := congrArg (PowerSeries.coeff 1) (hPa_coe 1 one_ne_zero)
    rw [Polynomial.coeff_coe] at h1
    have hode := congrArg (PowerSeries.coeff 0)
      (PowerSeries.mk_succ_mul_seqZeta (artinSchreierFieldTraceSum p S x 1))
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      PowerSeries.constantCoeff_seqZeta] at hode
    simp only [Nat.cast_zero, zero_add, mul_one] at hode
    rw [h1, artinSchreierFieldLSeries_def, ← hode, artinSchreierFieldTraceSum_def,
      finsum_eq_sum_of_support_subset _
        (s := (finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S)) fun P hP ↦ by
          simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hP
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨(Set.Finite.mem_toFinset _).mpr (Set.mem_ofPred_eq.mpr (Nat.dvd_one.mp hP.1.2)),
              hP.1.1⟩)]
    have _ : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
    exact Finset.sum_congr rfl fun P hP ↦ by
      obtain ⟨hdeg1, hPS⟩ := Finset.mem_filter.mp hP
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hdeg1
      simp [hPS, hdeg1, ZMod.val_one]
  rw [show ‖∑ P ∈ (finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S),
      (FiniteField.traceAddChar p k (placeFieldTraceEval P x) : ℂ)‖ = ‖R.sum‖ by
    rw [← hcoeff1_sum, hR_prod, coeff_one_prod_one_sub_C_mul_X, norm_neg]]
  calc ‖R.sum‖ ≤ (R.map norm).sum := Multiset.induction_on R (by simp) fun z s ih ↦ by
        simpa only [Multiset.sum_cons, Multiset.map_cons] using
          (norm_add_le z s.sum).trans (add_le_add le_rfl ih)
    _ = (R.card : ℝ) * Real.sqrt (Nat.card k) := by
        rw [show R.map norm = Multiset.replicate R.card (Real.sqrt (Nat.card k)) by
          rw [← Multiset.map_const']; exact Multiset.map_congr rfl fun ω hω ↦ hR_norm ω hω,
          Multiset.sum_replicate, nsmul_eq_mul]
    _ ≤ (M : ℝ) * Real.sqrt (Nat.card k) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (hR_card.trans_le (hPa_deg 1)))
          (Real.sqrt_nonneg _)
    _ = (M_int : ℝ) * Real.sqrt (Nat.card k) := by rw [← hM_cast, Int.cast_natCast]

/-- On a finite field `k` of prime characteristic `p`, `(FiniteField.traceAddChar p k).mulShift c`
is trivial if and only if `c = 0`. -/
@[simp, grind =]
theorem mulShift_traceAddChar_eq_one_iff (p : ℕ) [Fact p.Prime]
    {k : Type*} [Field k] [Finite k] [CharP k p] (c : k) :
    (FiniteField.traceAddChar p k).mulShift c = 1 ↔ c = 0 :=
  ⟨fun h ↦ by by_contra hc; exact FiniteField.isPrimitive_traceAddChar p k hc h,
   fun h ↦ by subst h; exact AddChar.mulShift_zero _⟩

/-- **Unique classification of additive characters of a finite field**: every additive character
`ψ : AddChar k ℂ` of a finite field `k` of prime characteristic `p` is uniquely expressible as
`(FiniteField.traceAddChar p k).mulShift c` for a unique `c : k`, with `c ≠ 0 ↔ ψ ≠ 1`. -/
theorem existsUnique_mulShift_traceAddChar_eq (p : ℕ) [Fact p.Prime]
    {k : Type*} [Field k] [Finite k] [CharP k p] (ψ : AddChar k ℂ) :
    ∃! c : k, ψ = (FiniteField.traceAddChar p k).mulShift c ∧ (c ≠ 0 ↔ ψ ≠ 1) := by
  let _ : Fintype k := Fintype.ofFinite k
  have hinj := AddChar.to_mulShift_inj_of_isPrimitive (FiniteField.isPrimitive_traceAddChar p k)
  obtain ⟨c, hc⟩ :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, AddChar.card_eq.symm⟩).2 ψ
  exact ⟨c, ⟨hc.symm, by rw [← hc, ne_eq, ne_eq, mulShift_traceAddChar_eq_one_iff]⟩,
    fun c' ⟨hc', _⟩ ↦ hinj (hc'.symm.trans hc.symm)⟩

/-- **Classification of additive characters of a finite field**: every additive character
`ψ : AddChar k ℂ` of a finite field `k` of prime characteristic `p` is a multiplicative shift
`(FiniteField.traceAddChar p k).mulShift c` for some `c : k`, with `c ≠ 0 ↔ ψ ≠ 1`. -/
theorem exists_mulShift_traceAddChar_eq (p : ℕ) [Fact p.Prime]
    {k : Type*} [Field k] [Finite k] [CharP k p] (ψ : AddChar k ℂ) :
    ∃ c : k, ψ = (FiniteField.traceAddChar p k).mulShift c ∧ (c ≠ 0 ↔ ψ ≠ 1) :=
  (existsUnique_mulShift_traceAddChar_eq p ψ).exists

/-- **Bombieri–Weil exponential sum bound for an arbitrary nontrivial additive character**
`ψ : AddChar k ℂ` (`ψ ≠ 1`) on $K / k$ over a finite field $k$ of prime characteristic $p$:
$$
  \left\| \sum_{\substack{P \notin S \\ \deg P = 1}} \psi(x(P)) \right\|
    \le \left(2 g(K) - 2 + \sum_{P \in S} (m_P + 1) \deg P\right) \sqrt{|k|}.
$$ -/
theorem norm_sum_addChar_placeFieldTraceEval_le (p : ℕ) [Fact p.Prime]
    {k K : Type*} [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K]
    [DecidableEq (Place k K)]
    (hK : IsFunctionField k K) (hex : IsIntegrallyClosedIn k K)
    (S : Finset (Place k K)) (m : Place k K → ℕ)
    (hS : S.Nonempty) {x : K} (hord : ∀ P ∈ S, P.ord x = -(m P : ℤ))
    (hprime : ∀ P ∈ S, ¬ p ∣ m P) (hreg : ∀ P : Place k K, P ∉ S → x ∈ P.integers)
    {ψ : AddChar k ℂ} (hψ : ψ ≠ 1) :
    ‖∑ P ∈ (finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S),
        (ψ (placeFieldTraceEval P x) : ℂ)‖ ≤
      ((2 * (genus k K : ℤ) - 2 +
          ∑ P ∈ S, ((m P : ℤ) + 1) * (P.degree : ℤ) : ℤ) : ℝ) *
        Real.sqrt (Nat.card k) := by
  obtain ⟨c, rfl, hc⟩ := exists_mulShift_traceAddChar_eq p ψ
  obtain ⟨P₀, hP₀⟩ := hS
  have hx0 : x ≠ 0 := by
    rintro rfl
    have hm0 : 0 < m P₀ := Nat.pos_of_ne_zero fun h0 ↦ hprime P₀ hP₀ (h0 ▸ dvd_zero p)
    have := hord P₀ hP₀; rw [P₀.ord_zero] at this; omega
  rw [Finset.sum_congr rfl fun P _ ↦ by
    rw [AddChar.mulShift_apply, ← placeFieldTraceEval_smul P c x]]
  exact norm_sum_traceAddChar_placeFieldTraceEval_le p hK hex S m ⟨P₀, hP₀⟩
    (fun P hPS ↦ by
      rw [P.ord_mul ((_root_.map_ne_zero _).mpr (hc.mpr hψ)) hx0, P.ord_algebraMap c, zero_add,
        hord P hPS])
    hprime (fun P hPS ↦ mul_mem (P.algebraMap_mem_integers c) (hreg P hPS))

end BombieriWeilCurveBound

/-! ### 4. Non-vacuity witness over $\mathbb{F}_4$ -/

section NonVacuityWitness

/-- Non-vacuity witness over `k = GaloisField 2 2` ($\mathbb{F}_4$) on $K = \mathbb{F}_4(X)$ with
$x = X$, $S = \{P_\infty\}$, $m(P_\infty) = 1$, and any nontrivial character $\psi$. -/
example (ψ : AddChar (GaloisField 2 2) ℂ) (hψ : ψ ≠ 1) :
    let _ := Classical.decEq (Place (GaloisField 2 2) (RatFunc (GaloisField 2 2)))
    ∑ P ∈ (finite_setOf_degree_eq_one (IsFunctionField.ratFunc (GaloisField 2 2))).toFinset.filter
        (· ∉ ({Place.infty (GaloisField 2 2)} : Finset _)),
      (ψ (placeFieldTraceEval P (RatFunc.X : RatFunc (GaloisField 2 2))) : ℂ) = 0 := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set k := GaloisField 2 2
  have hbound := norm_sum_addChar_placeFieldTraceEval_le 2
    (IsFunctionField.ratFunc k) isIntegrallyClosedIn_ratFunc {Place.infty k} (fun _ ↦ 1)
    ⟨Place.infty k, Finset.mem_singleton_self _⟩ (x := (RatFunc.X : RatFunc k))
    (fun P hP ↦ by rw [Finset.mem_singleton.mp hP, Place.ord_infty]; simp) (fun _ _ ↦ by decide)
    (fun P hP ↦ by
      by_contra hnot
      exact hP (Finset.mem_singleton.mpr ((Place.X_notMem_integers_iff_eq_infty (k := k)).mp hnot)))
    hψ
  rw [genus_ratFunc, Finset.sum_singleton, Place.degree_infty] at hbound
  simpa only [Finset.mem_singleton] using (by norm_num at hbound; exact hbound)

end NonVacuityWitness

end ExponentialSum
