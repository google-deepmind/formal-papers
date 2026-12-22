module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ArtinSchreierEuler
public import TauCeti.FieldTheory.FunctionField.Differential.Independence

import Mathlib.RingTheory.Trace.Basic
import TauCeti.FieldTheory.FunctionField.Different.ArtinSchreier.Basic

/-!
# Polynomiality of Artin–Schreier $L$-Series and Bombieri–Weil Curve Bounds

Continuing `ArtinSchreierEuler.lean`, for an algebraic function field $K / \mathbb{F}_p$ with exact
constant field $\mathbb{F}_p$ and $x \in K$ whose poles form a nonempty finite set $S$ of orders
$m_P$ prime to $p$, this module proves:

1. **Power-series logarithmic-derivative truncation and shear** (`jetLogDerivCoeff_shear`): for a
   power series $g \in R\llbracket X \rrbracket^\times$, $[X^{m-1}](U g^{-1} g')$ depends only on
   the coefficients of $g$ through degree $m$, and multiplying $g$ by $1 + \alpha X^m$ shifts it by
   $U(0) \cdot m \alpha$.
2. **Polynomiality of $L(K, \psi_a, T)$** (`coeff_artinSchreierLSeries_eq_zero_of_gt`): for every
   $a \in \mathbb{F}_p^\times$ and $n > 2 g(K) - 2 + \sum_{P \in S} (m_P + 1) \deg P$,
   $[T^n] L(K, \psi_a, T) = 0$, via the residue theorem for Kähler differentials and Riemann–Roch
   surjectivity of jet evaluation.
3. **Bombieri–Weil curve exponential sum bound** (`norm_sum_stdAddChar_placeTraceEval_le`):
   applying the curve Riemann Hypothesis (`norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero`) to
   the Artin–Schreier cover $E = K(y)$ ($y^p - y = x$) yields
   $$
     \left\| \sum_{\substack{P \notin S \\ \deg P = 1}} e_p(x(P)) \right\|
       \le \left(2 g(K) - 2 + \sum_{P \in S} (m_P + 1) \deg P\right) \sqrt{p}.
   $$
-/

@[expose] public section

open Polynomial
open scoped BigOperators IntermediateField PowerSeries

namespace TauCeti

/-! ### 1. Power-series logarithmic-derivative truncation and shear -/

section PowerSeriesShear

/-- Two power series agreeing through degree `m` with constant term a unit have inverses agreeing
through degree `m`. -/
private lemma coeff_inv_eq_of_coeff_eq {R : Type*} [CommRing R]
    {g₁ h₁ g₂ h₂ : PowerSeries R} (hh₁ : g₁ * h₁ = 1) (hh₂ : g₂ * h₂ = 1)
    {m : ℕ} (hcoeff : ∀ i ≤ m, PowerSeries.coeff i g₁ = PowerSeries.coeff i g₂) :
    ∀ k ≤ m, PowerSeries.coeff k h₁ = PowerSeries.coeff k h₂ := by
  have hu : IsUnit (PowerSeries.coeff 0 g₁) := by
    have h0 := congrArg PowerSeries.constantCoeff hh₁
    rw [map_mul, map_one] at h0
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact isUnit_iff_exists_inv.mpr ⟨_, h0⟩
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have h1 := congrArg (PowerSeries.coeff k) hh₁
    have h2 := congrArg (PowerSeries.coeff k) hh₂
    have heq : PowerSeries.coeff k (g₁ * h₁) = PowerSeries.coeff k (g₂ * h₂) := by rw [h1, h2]
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
        PowerSeries.coeff a g₁ * PowerSeries.coeff b h₁),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
        PowerSeries.coeff a g₂ * PowerSeries.coeff b h₂)] at heq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos k)),
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos k))] at heq
    have hrest : ∑ i ∈ (Finset.range (k + 1)).erase 0,
          PowerSeries.coeff i g₁ * PowerSeries.coeff (k - i) h₁ =
        ∑ i ∈ (Finset.range (k + 1)).erase 0,
          PowerSeries.coeff i g₂ * PowerSeries.coeff (k - i) h₂ := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hi).2)
      rw [hcoeff i (hik.trans hk), ih (k - i) (by omega) (by omega)]
    rw [hrest, Nat.sub_zero, hcoeff 0 (Nat.zero_le m)] at heq
    have hmul : PowerSeries.coeff 0 g₂ * PowerSeries.coeff k h₁ =
        PowerSeries.coeff 0 g₂ * PowerSeries.coeff k h₂ := add_right_cancel heq
    rw [← hcoeff 0 (Nat.zero_le m)] at hmul
    exact hu.mul_left_cancel hmul

/-- Truncation invariance of `[X^{m-1}] (U * g⁻¹ * g')`: it depends only on `coeff i g` for
`i ≤ m`. -/
private lemma coeff_logDeriv_mul_eq_of_coeff_eq {R : Type*} [CommRing R]
    (U : PowerSeries R) {g₁ h₁ g₂ h₂ : PowerSeries R} (hh₁ : g₁ * h₁ = 1) (hh₂ : g₂ * h₂ = 1)
    {m : ℕ} (hm : 1 ≤ m) (hcoeff : ∀ i ≤ m, PowerSeries.coeff i g₁ = PowerSeries.coeff i g₂) :
    PowerSeries.coeff (m - 1) (U * (h₁ * d⁄dX g₁)) =
      PowerSeries.coeff (m - 1) (U * (h₂ * d⁄dX g₂)) := by
  have hinv := coeff_inv_eq_of_coeff_eq hh₁ hh₂ hcoeff
  have hhd : ∀ k ≤ m - 1, PowerSeries.coeff k (h₁ * d⁄dX g₁) =
      PowerSeries.coeff k (h₂ * d⁄dX g₂) := fun k hk ↦ by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
        PowerSeries.coeff a h₁ * PowerSeries.coeff b (d⁄dX g₁)),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
        PowerSeries.coeff a h₂ * PowerSeries.coeff b (d⁄dX g₂))]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hinv i (by omega), PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
      hcoeff (k - i + 1) (by omega)]
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
      PowerSeries.coeff a U * PowerSeries.coeff b (h₁ * d⁄dX g₁)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
      PowerSeries.coeff a U * PowerSeries.coeff b (h₂ * d⁄dX g₂))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hhd (m - 1 - i) (by omega)]

/-- Shear shift identity: multiplying `g` by `1 + α X^m` (`1 ≤ m`) preserves `coeff i g` for
`i < m`, adds `α * coeff 0 g` to `coeff m g`, and adds `U.constantCoeff * (m * α)` to
`coeff (m - 1) (U * g⁻¹ * g')`. -/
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
  have hs0 : PowerSeries.constantCoeff s = 1 := by
    simp [s, zero_pow (by omega : m ≠ 0)]
  have hs_unit : IsUnit s :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hs0]; exact isUnit_one)
  obtain ⟨u, hu⟩ := hs_unit
  set sinv : PowerSeries R := (u⁻¹ : (PowerSeries R)ˣ).val
  have hssinv : s * sinv = 1 := by rw [← hu]; exact Units.mul_inv u
  have hsinv0 : PowerSeries.constantCoeff sinv = 1 := by
    have h0 := congrArg PowerSeries.constantCoeff hssinv
    rw [map_mul, hs0, one_mul, map_one] at h0
    exact h0
  refine ⟨h * sinv, ?_, ?_, ?_, ?_⟩
  · calc (g * s) * (h * sinv) = (g * h) * (s * sinv) := by ring
      _ = 1 * 1 := by rw [hh, hssinv]
      _ = 1 := one_mul 1
  · intro i hi
    simp only [s, mul_add, mul_one, map_add]
    have hcomm : g * (PowerSeries.C α * PowerSeries.X ^ m) =
        PowerSeries.C α * (PowerSeries.X ^ m * g) := by ring
    rw [hcomm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp only [not_le.mpr hi, ↓reduceIte, mul_zero, add_zero]
  · simp only [s, mul_add, mul_one, map_add]
    have hcomm : g * (PowerSeries.C α * PowerSeries.X ^ m) =
        PowerSeries.C α * (PowerSeries.X ^ m * g) := by ring
    rw [hcomm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp only [le_rfl, ↓reduceIte, Nat.sub_self]
  · have hds : d⁄dX s = PowerSeries.C ((m : R) * α) * PowerSeries.X ^ (m - 1) := by
      simp only [s, map_add, PowerSeries.derivative_one, zero_add, Derivation.leibniz,
        PowerSeries.derivative_C, PowerSeries.derivative_pow,
        PowerSeries.derivative_X, mul_one, map_mul, map_natCast]
      ring
    have hprod : (h * sinv) * d⁄dX (g * s) =
        h * d⁄dX g + sinv * (PowerSeries.C ((m : R) * α) * PowerSeries.X ^ (m - 1)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hds]
      calc h * sinv * (g * (PowerSeries.C ((m : R) * α) * PowerSeries.X ^ (m - 1)) +
              s * d⁄dX g)
          = (g * h) * (sinv * (PowerSeries.C ((m : R) * α) * PowerSeries.X ^ (m - 1))) +
              (s * sinv) * (h * d⁄dX g) := by ring
        _ = 1 * (sinv * (PowerSeries.C ((m : R) * α) * PowerSeries.X ^ (m - 1))) +
              1 * (h * d⁄dX g) := by rw [hh, hssinv]
        _ = h * d⁄dX g + sinv * (PowerSeries.C ((m : R) * α) * PowerSeries.X ^ (m - 1)) := by ring
    rw [hprod, mul_add, map_add]
    congr 1
    have hrearr : U * (sinv * (PowerSeries.C ((m : R) * α) * PowerSeries.X ^ (m - 1))) =
        PowerSeries.X ^ (m - 1) * (U * sinv * PowerSeries.C ((m : R) * α)) := by ring
    rw [hrearr, PowerSeries.coeff_X_pow_mul']
    simp only [le_rfl, ↓reduceIte, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, PowerSeries.constantCoeff_C, hsinv0, mul_one]

/-- Jet functional `Φ_{m, U}(v)` defined from a truncated jet `v : Fin (m + 1) → R` with
`v 0 ≠ 0` by evaluating `[X^{m-1}] (U * g⁻¹ * g')` on the polynomial `g = ∑ v_i X^i`. -/
private noncomputable def jetLogDerivCoeff {R : Type*} [Field R]
    (m : ℕ) (U : PowerSeries R) (v : Fin (m + 1) → R) : R :=
  let _ := Classical.propDecidable
  let g : PowerSeries R := ∑ i : Fin (m + 1), PowerSeries.C (v i) * PowerSeries.X ^ i.val
  if hv : v ⟨0, Nat.succ_pos m⟩ ≠ 0 then
    have hu : IsUnit g := PowerSeries.isUnit_iff_constantCoeff.mpr (by
      have h0 : PowerSeries.constantCoeff g = v ⟨0, Nat.succ_pos m⟩ := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
        simp only [g, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        rw [Finset.sum_eq_single ⟨0, Nat.succ_pos m⟩]
        · simp
        · intro i _ hi
          have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
          simp [Ne.symm hi0]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h0]; exact hv.isUnit)
    PowerSeries.coeff (m - 1) (U * (hu.unit⁻¹.val * d⁄dX g))
  else 0

private lemma coeff_jetPoly {R : Type*} [CommRing R] (m : ℕ) (v : Fin (m + 1) → R)
    (i : ℕ) (hi : i ≤ m) :
    PowerSeries.coeff i
        (∑ j : Fin (m + 1), PowerSeries.C (v j) * PowerSeries.X ^ j.val) =
      v ⟨i, Nat.lt_succ_of_le hi⟩ := by
  simp only [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  rw [Finset.sum_eq_single ⟨i, Nat.lt_succ_of_le hi⟩]
  · simp
  · intro j _ hj
    have hne : i ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma jetLogDerivCoeff_eq_of_powerSeries {R : Type*} [Field R]
    {m : ℕ} (hm : 1 ≤ m) (U g h : PowerSeries R) (hh : g * h = 1) (v : Fin (m + 1) → R)
    (hv : ∀ i : Fin (m + 1), PowerSeries.coeff i.val g = v i) :
    jetLogDerivCoeff m U v = PowerSeries.coeff (m - 1) (U * (h * d⁄dX g)) := by
  have hv0 : v ⟨0, Nat.succ_pos m⟩ ≠ 0 := by
    rw [← hv ⟨0, Nat.succ_pos m⟩]
    intro h0
    have h1 := congrArg (PowerSeries.coeff 0) hh
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, zero_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one] at h1
    exact zero_ne_one h1
  unfold jetLogDerivCoeff
  dsimp only
  split_ifs
  set g₁ : PowerSeries R := ∑ i : Fin (m + 1), PowerSeries.C (v i) * PowerSeries.X ^ i.val
  have hu : IsUnit g₁ := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_jetPoly m v 0 (Nat.zero_le m)]
    exact hv0.isUnit)
  refine coeff_logDeriv_mul_eq_of_coeff_eq U ?_ hh hm fun i hi ↦ ?_
  · exact Units.mul_inv hu.unit
  · rw [coeff_jetPoly m v i hi, hv ⟨i, Nat.lt_succ_of_le hi⟩]

private lemma jetLogDerivCoeff_shear {R : Type*} [Field R]
    {m : ℕ} (hm : 1 ≤ m) (U : PowerSeries R) (v : Fin (m + 1) → R)
    (hv0 : v ⟨0, Nat.succ_pos m⟩ ≠ 0) (α : R) :
    let v' : Fin (m + 1) → R := fun i ↦
      if i.val = m then v i + α * v ⟨0, Nat.succ_pos m⟩ else v i
    jetLogDerivCoeff m U v' =
      jetLogDerivCoeff m U v + PowerSeries.constantCoeff U * ((m : R) * α) := by
  intro v'
  set g₁ : PowerSeries R := ∑ i : Fin (m + 1), PowerSeries.C (v i) * PowerSeries.X ^ i.val
  have hu : IsUnit g₁ := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_jetPoly m v 0 (Nat.zero_le m)]
    exact hv0.isUnit)
  obtain ⟨u, hu_eq⟩ := hu
  have hh₁ : g₁ * (u⁻¹ : (PowerSeries R)ˣ).val = 1 := by rw [← hu_eq]; exact Units.mul_inv u
  obtain ⟨h', hh', hlt, hm_eq, hshear⟩ := coeff_logDeriv_mul_shear U hh₁ hm α
  have h1 : jetLogDerivCoeff m U v = PowerSeries.coeff (m - 1) (U * (u⁻¹.val * d⁄dX g₁)) :=
    jetLogDerivCoeff_eq_of_powerSeries hm U g₁ u⁻¹.val hh₁ v fun i ↦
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
      simp only [v', him, ↓reduceIte]
      rw [hlt i.val hilt, coeff_jetPoly m v i.val hilt.le]
  rw [h2, hshear, ← h1]

end PowerSeriesShear

/-! ### 2. Residue-theorem reciprocity and polynomiality of `artinSchreierLSeries` -/

section Polynomiality

variable {p : ℕ} [Fact p.Prime]

/-- **Trace-residue reciprocity for a function `h ∈ L(D₀)`**: when `h` is a unit at every `P ∈ S`,
the divisor trace evaluation of `principal h + D₀` differs from `divTraceEval x D₀` by minus the
sum over `P ∈ S` of the local jet functionals at `P`. -/
private lemma divTraceEval_principal_add_eq_sub_sum_jet {K : Type*} [Field K]
    [Algebra (ZMod p) K] (hK : IsFunctionField (ZMod p) K) (hex : IsIntegrallyClosedIn (ZMod p) K)
    (S : Finset (Place (ZMod p) K)) (m : Place (ZMod p) K → ℕ)
    {x : K} (_hord : ∀ P ∈ S, P.ord x = -(m P : ℤ))
    (hprime : ∀ P ∈ S, ¬ p ∣ m P)
    (hreg : ∀ P : Place (ZMod p) K, P ∉ S → x ∈ P.integers)
    (t : Place (ZMod p) K → K) (ht : ∀ P, P.ord (t P) = 1)
    (uS : ∀ P : S, P.val.integers)
    (huS : ∀ P : S, (uS P : K) = t P.val ^ m P.val * x)
    (D₀ : Divisor (ZMod p) K)
    {h : K} (hh0 : h ≠ 0) (hhS : ∀ P ∈ S, P.ord h = 0) :
    let _ : ∀ P : Place (ZMod p) K, Algebra.IsSeparable (ZMod p) P.ResidueField :=
      fun P ↦ P.isSeparable_residueField_of_perfectField hK
    divTraceEval x (Divisor.principal hK (Units.mk0 h hh0) + D₀) =
      divTraceEval x D₀ -
        ∑ P : S,
          Algebra.trace (ZMod p) P.val.ResidueField
            (jetLogDerivCoeff (m P.val)
              (P.val.powerSeriesExpansionResidueField (ht P.val) (uS P))
              (fun i : Fin (m P.val + 1) ↦
                PowerSeries.coeff i.val (P.val.powerSeriesExpansionResidueField (ht P.val)
                  ⟨h, P.val.mem_integers_iff_ord_nonneg.mpr (by rw [hhS P.val P.property])⟩))) := by
  classical
  have _ : ∀ P : Place (ZMod p) K, Algebra.IsSeparable (ZMod p) P.ResidueField :=
    fun P ↦ P.isSeparable_residueField_of_perfectField hK
  have htr : ∀ P : Place (ZMod p) K, Transcendental (ZMod p) (t P) :=
    fun P ↦ (P.transcendental_and_isSeparable_adjoin_of_ord_eq_one hK (ht P)).1
  have _ : ∀ P : Place (ZMod p) K, Algebra.IsSeparable (ZMod p)⟮t P⟯ K :=
    fun P ↦ (P.transcendental_and_isSeparable_adjoin_of_ord_eq_one hK (ht P)).2
  set ω : KaehlerDifferential (ZMod p) K := (x * h⁻¹) • KaehlerDifferential.D (ZMod p) K h
  have hcoord : ∀ P : Place (ZMod p) K,
      (kaehlerBasisOfSeparating (htr P)).coord () ω =
        x * h⁻¹ * derivativeOfSeparating (htr P) h := fun P ↦ by
    simp only [ω, LinearMap.map_smul, smul_eq_mul]
    congr 1
    exact kaehlerBasisOfSeparating_repr_D (htr P) h
  have hres0 := finsum_traceResidue_kaehlerBasisOfSeparating_coord_eq_zero hK hex t ht ω
  dsimp only at hres0
  -- Evaluate the trace residue at `P ∉ S`.
  have hterm_not_mem : ∀ P : Place (ZMod p) K, P ∉ S →
      P.traceResidue (ht P) ((kaehlerBasisOfSeparating (htr P)).coord () ω) =
        (P.ord h : ZMod p) * placeTraceEval P x := fun P hPS ↦ by
    rw [hcoord P]
    have hxint : x ∈ P.integers := hreg P hPS
    have hdiff : x * h⁻¹ * derivativeOfSeparating (htr P) h -
        (P.ord h) • (x * (t P)⁻¹) ∈ P.integers := by
      have h1 := P.derivativeOfSeparating_sub_zsmul_mem_filtration (ht P) (htr P)
        (P.mem_filtration_ord h)
      have hhinv : h⁻¹ ∈ P.filtration (-P.ord h) := by
        simpa [P.ord_inv] using P.mem_filtration_ord h⁻¹
      have hxhinv : x * h⁻¹ ∈ P.filtration (-P.ord h) := by
        simpa using P.mul_mem_filtration (P.mem_filtration_zero_iff.mpr hxint) hhinv
      have hmul := P.mul_mem_filtration hxhinv h1
      rw [neg_add_cancel, P.mem_filtration_zero_iff] at hmul
      have halg : (x * h⁻¹) * (derivativeOfSeparating (htr P) h -
          (P.ord h) • ((t P)⁻¹ * h)) =
          x * h⁻¹ * derivativeOfSeparating (htr P) h - (P.ord h) • (x * (t P)⁻¹) := by
        rw [mul_sub, mul_smul_comm]
        congr 2
        calc x * h⁻¹ * ((t P)⁻¹ * h) = x * (h⁻¹ * h) * (t P)⁻¹ := by ring
          _ = x * 1 * (t P)⁻¹ := by rw [inv_mul_cancel₀ hh0]
          _ = x * (t P)⁻¹ := by rw [mul_one]
      rwa [halg] at hmul
    rw [Place.traceResidue_apply, P.residueResidueField_eq_of_sub_mem_integers (ht P) hdiff,
      map_zsmul, map_zsmul, ← Place.traceResidue_apply,
      show x * (t P)⁻¹ = ((⟨x, hxint⟩ : P.integers) : K) * (t P)⁻¹ from rfl,
      P.traceResidue_mul_inv_uniformizer (ht P), ← placeTraceEval_of_mem_integers hxint,
      zsmul_eq_mul]
  -- Evaluate the trace residue at `P ∈ S`.
  have hterm_mem : ∀ P : S,
      P.val.traceResidue (ht P.val) ((kaehlerBasisOfSeparating (htr P.val)).coord () ω) =
        Algebra.trace (ZMod p) P.val.ResidueField
          (jetLogDerivCoeff (m P.val)
            (P.val.powerSeriesExpansionResidueField (ht P.val) (uS P))
            (fun i : Fin (m P.val + 1) ↦
              PowerSeries.coeff i.val (P.val.powerSeriesExpansionResidueField (ht P.val)
                ⟨h, P.val.mem_integers_iff_ord_nonneg.mpr (by rw [hhS P.val P.property])⟩))) :=
                    fun P ↦ by
    rw [hcoord P.val, Place.traceResidue_apply]
    congr 1
    have hmpos : 1 ≤ m P.val :=
        Nat.pos_of_ne_zero fun h0 ↦ hprime P.val P.property (h0 ▸ dvd_zero p)
    have hh_mem : h ∈ P.val.integers :=
        P.val.mem_integers_iff_ord_nonneg.mpr (by rw [hhS P.val P.property])
    have hhinv_mem : h⁻¹ ∈ P.val.integers :=
      P.val.mem_integers_iff_ord_nonneg.mpr (by rw [P.val.ord_inv, hhS P.val P.property, neg_zero])
    have hdh_mem : derivativeOfSeparating (htr P.val) h ∈ P.val.integers :=
      P.val.derivativeOfSeparating_mem_integers (ht P.val) (htr P.val) hh_mem
    let hP : P.val.integers := ⟨h, hh_mem⟩
    let hinvP : P.val.integers := ⟨h⁻¹, hhinv_mem⟩
    let dhP : P.val.integers := ⟨derivativeOfSeparating (htr P.val) h, hdh_mem⟩
    have hprod_eq : t P.val ^ (m P.val - 1 + 1) * (x * h⁻¹ * derivativeOfSeparating (htr P.val) h) =
        ((uS P * (hinvP * dhP) : P.val.integers) : K) := by
      rw [Nat.sub_add_cancel hmpos]
      change t P.val ^ m P.val * (x * h⁻¹ * derivativeOfSeparating (htr P.val) h) =
        (uS P : K) * (h⁻¹ * derivativeOfSeparating (htr P.val) h)
      rw [huS P]; ring
    have hprod_mem : t P.val ^ (m P.val - 1 +
        1) * (x * h⁻¹ * derivativeOfSeparating (htr P.val) h) ∈
        P.val.integers := hprod_eq ▸ (uS P * (hinvP * dhP)).property
    have hsub : (⟨t P.val ^ (m P.val - 1 + 1) * (x * h⁻¹ * derivativeOfSeparating (htr P.val) h),
        hprod_mem⟩ : P.val.integers) = uS P * (hinvP * dhP) := Subtype.ext hprod_eq
    rw [P.val.residueResidueField_eq_coeff_powerSeriesExpansionResidueField (ht P.val) (m P.val - 1)
      hprod_mem, hsub, map_mul (P.val.powerSeriesExpansionResidueField (ht P.val)),
      map_mul (P.val.powerSeriesExpansionResidueField (ht P.val))]
    set U := P.val.powerSeriesExpansionResidueField (ht P.val) (uS P)
    set G := P.val.powerSeriesExpansionResidueField (ht P.val) hP
    set Hinv := P.val.powerSeriesExpansionResidueField (ht P.val) hinvP
    set dH := P.val.powerSeriesExpansionResidueField (ht P.val) dhP
    have hGH : G * Hinv = 1 := by
      rw [← map_mul, show hP * hinvP = 1 from Subtype.ext (mul_inv_cancel₀ hh0), map_one]
    have hdH : dH = d⁄dX G := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := P.val.ResidueField)
      rw [PowerSeries.coe_derivative, ← P.val.laurentSeriesExpansionResidueField_coe (ht P.val) dhP,
        ← P.val.laurentSeriesExpansionResidueField_coe (ht P.val) hP]
      exact P.val.laurentSeriesExpansionResidueField_derivativeOfSeparating (ht P.val) (htr P.val) h
    rw [hdH]
    exact (jetLogDerivCoeff_eq_of_powerSeries hmpos U G Hinv hGH _ fun _ ↦ rfl).symm
  -- Split `finsum` into `S` and `Dp.support`.
  set Dp : Divisor (ZMod p) K := Divisor.principal hK (Units.mk0 h hh0)
  have hsupp_all : (Function.support fun P : Place (ZMod p) K ↦
      P.traceResidue (ht P) ((kaehlerBasisOfSeparating (htr P)).coord () ω)) ⊆
      (((S ∪ Dp.support : Finset (Place (ZMod p) K)) : Set (Place (ZMod p) K))) := by
    intro P hP
    rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe]
    by_cases hPS : P ∈ S
    · exact Or.inl hPS
    · refine Or.inr ?_
      rw [Function.mem_support, hterm_not_mem P hPS] at hP
      have hord_ne : P.ord h ≠ 0 := by intro h0; simp [h0] at hP
      exact AlgebraicGeometry.WeilDivisor.mem_support_iff.mpr (by
        simpa [Dp, Divisor.coeff_principal] using hord_ne)
  have hdisj : Disjoint S Dp.support := by
    rw [Finset.disjoint_left]
    intro P hPS hPD
    have hne := AlgebraicGeometry.WeilDivisor.mem_support_iff.mp hPD
    simp [Dp, Divisor.coeff_principal, hhS P hPS] at hne
  rw [finsum_eq_sum_of_support_subset _ hsupp_all, Finset.sum_union hdisj] at hres0
  have hsum_Dp : ∑ P ∈ Dp.support,
      P.traceResidue (ht P) ((kaehlerBasisOfSeparating (htr P)).coord () ω) =
      divTraceEval x Dp := by
    rw [divTraceEval_def, Finsupp.sum]
    refine Finset.sum_congr rfl fun P hPD ↦ ?_
    have hPS : P ∉ S := Finset.disjoint_right.mp hdisj hPD
    rw [hterm_not_mem P hPS]
    change ((P.ord h : ℤ) : ZMod p) * placeTraceEval P x =
      ((AlgebraicGeometry.WeilDivisor.coeff Dp P : ℤ) : ZMod p) * placeTraceEval P x
    rw [show AlgebraicGeometry.WeilDivisor.coeff Dp P = P.ord h from Divisor.coeff_principal hK _ P]
  have hsum_S : ∑ P ∈ S,
      P.traceResidue (ht P) ((kaehlerBasisOfSeparating (htr P)).coord () ω) =
      ∑ P : S,
        Algebra.trace (ZMod p) P.val.ResidueField
          (jetLogDerivCoeff (m P.val)
            (P.val.powerSeriesExpansionResidueField (ht P.val) (uS P))
            (fun i : Fin (m P.val + 1) ↦
              PowerSeries.coeff i.val (P.val.powerSeriesExpansionResidueField (ht P.val)
                ⟨h, P.val.mem_integers_iff_ord_nonneg.mpr (by rw [hhS P.val P.property])⟩))) := by
    rw [← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun P _ ↦ hterm_mem P
  rw [hsum_Dp, hsum_S] at hres0
  rw [divTraceEval_add]
  linear_combination hres0

/-- Vanishing of the character sum over effective divisors disjoint from `S` within a single
divisor class, when `deg D₀ > 2 g - 2 + ∑ P ∈ S, (m P + 1) deg P`. -/
private lemma sum_completeLinearSystemDisjoint_eq_zero {K : Type*} [Field K]
    [Algebra (ZMod p) K] (hK : IsFunctionField (ZMod p) K) (hex : IsIntegrallyClosedIn (ZMod p) K)
    (S : Finset (Place (ZMod p) K)) (m : Place (ZMod p) K → ℕ)
    (hS : S.Nonempty)
    {x : K} (hord : ∀ P ∈ S, P.ord x = -(m P : ℤ))
    (hprime : ∀ P ∈ S, ¬ p ∣ m P)
    (hreg : ∀ P : Place (ZMod p) K, P ∉ S → x ∈ P.integers)
    {D₀ : Divisor (ZMod p) K} (hD₀_disj : ∀ P ∈ S, AlgebraicGeometry.WeilDivisor.coeff D₀ P = 0)
    (hdeg : 2 * (genus (ZMod p) K : ℤ) - 2 + ∑ P ∈ S, ((m P : ℤ) + 1) * (P.degree : ℤ) <
      Divisor.degree D₀)
    {a : ZMod p} (ha : a ≠ 0) :
    ∑ D ∈ (Divisor.finite_completeLinearSystem hK hex D₀).toFinset.filter
        (fun D ↦ ∀ P ∈ S, AlgebraicGeometry.WeilDivisor.coeff D P = 0),
      (ZMod.stdAddChar (a * divTraceEval x D) : ℂ) = 0 := by
  classical
  have _ : ∀ P : Place (ZMod p) K, Algebra.IsSeparable (ZMod p) P.ResidueField :=
    fun P ↦ P.isSeparable_residueField_of_perfectField hK
  have _ : ∀ P : Place (ZMod p) K, FiniteDimensional (ZMod p) P.ResidueField :=
    fun P ↦ P.finiteDimensional_residueField hK
  have _ : ∀ P : Place (ZMod p) K, Finite P.ResidueField :=
    fun P ↦ Module.finite_of_finite (ZMod p)
  have _ : FiniteDimensional (ZMod p) ↥(riemannRochSpace D₀) :=
    finiteDimensional_riemannRochSpace hK D₀
  have _ : Finite ↥(riemannRochSpace D₀) := Module.finite_of_finite (ZMod p)
  -- Choose uniformizers `t P` at every place `P`, and local units `uS P = t P ^ m P * x` on `S`.
  choose t ht0 ht using fun P : Place (ZMod p) K ↦ P.exists_ne_zero_ord_eq 1
  obtain ⟨P₀, hP₀⟩ := hS
  have hx0 : x ≠ 0 := by
    rintro rfl
    have hm0 : 0 < m P₀ := Nat.pos_of_ne_zero fun h0 ↦ hprime P₀ hP₀ (h0 ▸ dvd_zero p)
    have := hord P₀ hP₀; rw [P₀.ord_zero] at this; omega
  let uS : ∀ P : S, P.val.integers := fun P ↦
    ⟨t P.val ^ m P.val * x, by
      rw [P.val.mem_integers_iff_ord_nonneg, P.val.ord_mul (pow_ne_zero _ (ht0 P.val)) hx0,
        P.val.ord_pow, ht P.val, mul_one, hord P.val P.property, add_neg_cancel]⟩
  -- Every `h ∈ L(D₀)` is integral at every `P ∈ S` since `D₀(P) = 0`.
  have hmem_int : ∀ (h : ↥(riemannRochSpace D₀)) (P : Place (ZMod p) K), P ∈ S →
      (h : K) ∈ P.integers := fun h P hPS ↦ by
    rcases eq_or_ne (h : K) 0 with h0 | hne
    · rw [h0]; exact P.integers.zero_mem
    · rw [P.mem_integers_iff_ord_nonneg]
      have hord_le := (mem_riemannRochSpace_iff_neg_le_ord hne).mp h.property P
      rw [hD₀_disj P hPS, neg_zero] at hord_le
      exact hord_le
  -- Jet evaluation map `ev : L(D₀) →ₗ[ZMod p] Π P : S, Fin (m P + 1) → F_P`.
  let V := ∀ P : S, Fin (m P.val + 1) → P.val.ResidueField
  have _ : FiniteDimensional (ZMod p) V := inferInstance
  have _ : Finite V := Module.finite_of_finite (ZMod p)
  let ev : ↥(riemannRochSpace D₀) →ₗ[ZMod p] V :=
    { toFun := fun h P i ↦
        PowerSeries.coeff i.val
          (P.val.powerSeriesExpansionResidueField (ht P.val) ⟨(h : K), hmem_int h P.val P.property⟩)
      map_add' := fun h₁ h₂ ↦ by
        ext P i
        have hsum : (⟨((h₁ + h₂ : ↥(riemannRochSpace D₀)) : K),
            hmem_int (h₁ + h₂) P.val P.property⟩ : P.val.integers) =
            ⟨h₁.val, hmem_int h₁ P.val P.property⟩ + ⟨h₂.val, hmem_int h₂ P.val P.property⟩ := rfl
        change PowerSeries.coeff i.val
            (P.val.powerSeriesExpansionResidueField (ht P.val)
              ⟨((h₁ + h₂ : ↥(riemannRochSpace D₀)) : K), hmem_int (h₁ + h₂) P.val P.property⟩) =
          PowerSeries.coeff i.val
            (P.val.powerSeriesExpansionResidueField
                (ht P.val) ⟨h₁.val, hmem_int h₁ P.val P.property⟩) +
          PowerSeries.coeff i.val
            (P.val.powerSeriesExpansionResidueField
                (ht P.val) ⟨h₂.val, hmem_int h₂ P.val P.property⟩)
        rw [hsum, map_add, map_add]
      map_smul' := fun c h ↦ by
        ext P i
        have hsm : (⟨((c • h : ↥(riemannRochSpace D₀)) : K),
            hmem_int (c • h) P.val P.property⟩ : P.val.integers) =
            algebraMap (ZMod p) P.val.integers c * ⟨h.val, hmem_int h P.val P.property⟩ :=
          Subtype.ext (Algebra.smul_def c h.val)
        change PowerSeries.coeff i.val
            (P.val.powerSeriesExpansionResidueField (ht P.val)
              ⟨((c • h : ↥(riemannRochSpace D₀)) : K), hmem_int (c • h) P.val P.property⟩) =
          c • PowerSeries.coeff i.val
            (P.val.powerSeriesExpansionResidueField (ht P.val) ⟨h.val, hmem_int h P.val P.property⟩)
        rw [hsm, map_mul, AlgHom.commutes,
          IsScalarTower.algebraMap_apply (ZMod p) P.val.ResidueField (P.val.ResidueField⟦X⟧) c]
        change PowerSeries.coeff i.val
            (PowerSeries.C (algebraMap (ZMod p) P.val.ResidueField c) *
              P.val.powerSeriesExpansionResidueField
                  (ht P.val) ⟨h.val, hmem_int h P.val P.property⟩) = _
        rw [PowerSeries.coeff_C_mul, ← Algebra.smul_def] }
  -- Identify `ker ev` with `L(D₀ - D_cond)` and prove surjectivity of `ev` by Riemann–Roch.
  set D_cond : Divisor (ZMod p) K :=
    ∑ P ∈ S, ((m P : ℤ) + 1) • AlgebraicGeometry.WeilDivisor.ofPoint P
  have hdeg_cond : Divisor.degree D_cond = ∑ P ∈ S, ((m P : ℤ) + 1) * (P.degree : ℤ) := by
    simp [D_cond, map_sum, Divisor.degree_zsmul, Divisor.degree_ofPoint]
  have hcoeff_sum : ∀ (T : Finset (Place (ZMod p) K))
      (f : Place (ZMod p) K → Divisor (ZMod p) K) (P : Place (ZMod p) K),
      AlgebraicGeometry.WeilDivisor.coeff (∑ Q ∈ T, f Q) P =
        ∑ Q ∈ T, AlgebraicGeometry.WeilDivisor.coeff (f Q) P := by
    intro T f P
    induction T using Finset.cons_induction with
    | empty => simp [AlgebraicGeometry.WeilDivisor.coeff_zero]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, AlgebraicGeometry.WeilDivisor.coeff_add, ih]
  have hDcond_mem : ∀ P ∈ S, AlgebraicGeometry.WeilDivisor.coeff D_cond P = (m P : ℤ) + 1 := by
    intro P hPS
    rw [hcoeff_sum]
    rw [Finset.sum_eq_single P]
    · simp [AlgebraicGeometry.WeilDivisor.coeff_zsmul]
    · intro Q _ hQP
      rw [AlgebraicGeometry.WeilDivisor.coeff_zsmul,
        AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hQP), mul_zero]
    · intro h; exact (h hPS).elim
  have hDcond_nmem : ∀ P, P ∉ S → AlgebraicGeometry.WeilDivisor.coeff D_cond P = 0 := by
    intro P hPS
    rw [hcoeff_sum]
    exact Finset.sum_eq_zero fun Q hQ ↦ by
      have hne : P ≠ Q := fun hPQ ↦ hPS (hPQ ▸ hQ)
      rw [AlgebraicGeometry.WeilDivisor.coeff_zsmul,
        AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero]
  have hker_iff : ∀ h : ↥(riemannRochSpace D₀),
      h ∈ LinearMap.ker ev ↔ (h : K) ∈ riemannRochSpace (D₀ - D_cond) := fun h ↦ by
    rw [LinearMap.mem_ker]
    constructor
    · intro hev
      rcases eq_or_ne (h : K) 0 with h0 | hne
      · rw [h0]; exact zero_mem _
      rw [mem_riemannRochSpace_iff_neg_le_ord hne]
      intro P
      by_cases hPS : P ∈ S
      · have hfilt : (h : K) ∈ P.filtration ((m P + 1 : ℕ) : ℤ) := by
          rw [P.mem_filtration_iff_le_order_powerSeriesExpansionResidueField (ht P) (m P + 1)
            ⟨h.val, hmem_int h P hPS⟩, PowerSeries.nat_le_order_iff]
          intro i hi
          exact congrFun (congrFun hev ⟨P, hPS⟩) ⟨i, hi⟩
        have hord_ge : ((m P + 1 : ℕ) : ℤ) ≤ P.ord (h : K) :=
          (P.mem_filtration_iff_le_ord hne).mp hfilt
        rw [AlgebraicGeometry.WeilDivisor.coeff_sub, hD₀_disj P hPS, hDcond_mem P hPS]
        push_cast at hord_ge; omega
      · rw [AlgebraicGeometry.WeilDivisor.coeff_sub, hDcond_nmem P hPS, sub_zero]
        exact (mem_riemannRochSpace_iff_neg_le_ord hne).mp h.property P
    · intro hmem
      ext P i
      change ev h P i = 0
      rcases eq_or_ne (h : K) 0 with h0 | hne
      · have hz : (⟨(h : K), hmem_int h P.val P.property⟩ : P.val.integers) = 0 := Subtype.ext h0
        simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, hz, map_zero]
      · have hord_ge : ((m P.val + 1 : ℕ) : ℤ) ≤ P.val.ord (h : K) := by
          have hord_le := (mem_riemannRochSpace_iff_neg_le_ord hne).mp hmem P.val
          rw [AlgebraicGeometry.WeilDivisor.coeff_sub, hD₀_disj P.val P.property,
            hDcond_mem P.val P.property] at hord_le
          push_cast; omega
        have hfilt : (h : K) ∈ P.val.filtration ((m P.val + 1 : ℕ) : ℤ) :=
          (P.val.mem_filtration_iff_le_ord hne).mpr hord_ge
        have hle := (P.val.mem_filtration_iff_le_order_powerSeriesExpansionResidueField
          (ht P.val) (m P.val + 1) ⟨h.val, hmem_int h P.val P.property⟩).mp hfilt
        exact (PowerSeries.nat_le_order_iff.mp hle) i.val i.isLt
  have hfin_ker : Module.finrank (ZMod p) (LinearMap.ker ev) = Divisor.dim (D₀ - D_cond) := by
    have hle_sub : riemannRochSpace (D₀ - D_cond) ≤ riemannRochSpace D₀ := by
      refine riemannRochSpace_mono ?_
      rw [sub_le_self_iff]
      refine AlgebraicGeometry.WeilDivisor.le_iff.mpr fun P ↦ ?_
      rw [AlgebraicGeometry.WeilDivisor.coeff_zero]
      by_cases hPS : P ∈ S
      · rw [hDcond_mem P hPS]; positivity
      · rw [hDcond_nmem P hPS]
    let e_ker : LinearMap.ker ev ≃ₗ[ZMod p] ↥(riemannRochSpace (D₀ - D_cond)) :=
      { toFun := fun ⟨h, hh⟩ ↦ ⟨h.val, (hker_iff h).mp hh⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun ⟨z, hz⟩ ↦ ⟨⟨z, hle_sub hz⟩, (hker_iff ⟨z, hle_sub hz⟩).mpr hz⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [e_ker.finrank_eq, Divisor.dim_def]
  have hdeg_cond_nonneg : 0 ≤ Divisor.degree D_cond := by
    rw [hdeg_cond]
    exact Finset.sum_nonneg fun P _ ↦ mul_nonneg (by positivity) (Nat.cast_nonneg _)
  have hdim_D₀ : (Divisor.dim D₀ : ℤ) = Divisor.degree D₀ + 1 - genus (ZMod p) K :=
    Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hK hex
      (by rw [hdeg_cond] at hdeg_cond_nonneg; omega)
  have hdim_sub : (Divisor.dim (D₀ - D_cond) : ℤ) =
      Divisor.degree (D₀ - D_cond) + 1 - genus (ZMod p) K :=
    Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hK hex
      (by rw [map_sub, hdeg_cond]; omega)
  have hfin_V : (Module.finrank (ZMod p) V : ℤ) = Divisor.degree D_cond := by
    rw [hdeg_cond]
    change (Module.finrank (ZMod p) (∀ P : S, Fin (m P.val + 1) → P.val.ResidueField) : ℤ) = _
    rw [Module.finrank_pi_fintype]
    simp_rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Place.degree_eq_finrank]
    rw [Finset.sum_coe_sort S (fun P ↦ (m P + 1) * P.degree)]
    push_cast; rfl
  have hev_surj : Function.Surjective ev := by
    rw [← LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq ?_
    have hrn := LinearMap.finrank_range_add_finrank_ker ev
    rw [hfin_ker, ← Divisor.dim_def D₀] at hrn
    have hrnZ : (Module.finrank (ZMod p) (LinearMap.range ev) : ℤ) +
        (Divisor.dim (D₀ - D_cond) : ℤ) = (Divisor.dim D₀ : ℤ) := by exact_mod_cast hrn
    rw [hdim_D₀, hdim_sub, map_sub] at hrnZ
    exact_mod_cast (by linarith : (Module.finrank (ZMod p) (LinearMap.range ev) : ℤ) =
      (Module.finrank (ZMod p) V : ℤ))
  -- Define `V_unit`, `L_unit`, and `C_disj`.
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype ↥(riemannRochSpace D₀) := Fintype.ofFinite ↥(riemannRochSpace D₀)
  let _ : Fintype (LinearMap.ker ev) := Fintype.ofFinite (LinearMap.ker ev)
  let V_unit : Finset V := Finset.univ.filter fun v ↦ ∀ P : S, v P ⟨0, Nat.succ_pos _⟩ ≠ 0
  let L_unit : Finset ↥(riemannRochSpace D₀) := Finset.univ.filter fun h ↦ ev h ∈ V_unit
  set C_disj : Finset (Divisor (ZMod p) K) :=
    (Divisor.finite_completeLinearSystem hK hex D₀).toFinset.filter
      (fun D ↦ ∀ P ∈ S, AlgebraicGeometry.WeilDivisor.coeff D P = 0)
  have hmem_L_unit : ∀ h : ↥(riemannRochSpace D₀),
      h ∈ L_unit ↔ (h : K) ≠ 0 ∧ ∀ P ∈ S, P.ord (h : K) = 0 := fun h ↦ by
    simp only [L_unit, V_unit, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.forall]
    have hpt : ∀ (P : Place (ZMod p) K) (hPS : P ∈ S),
        ev h ⟨P, hPS⟩ ⟨0, Nat.succ_pos _⟩ ≠ 0 ↔
            IsUnit (⟨h.val, hmem_int h P hPS⟩ : P.integers) := by
      intro P hPS
      change PowerSeries.coeff 0 (P.powerSeriesExpansionResidueField (ht P)
        ⟨h.val, hmem_int h P hPS⟩) ≠ 0 ↔ _
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        P.constantCoeff_powerSeriesExpansionResidueField (ht P),
        IsLocalRing.residue_ne_zero_iff_isUnit]
    constructor
    · intro hall
      have hu₀ := (hpt P₀ hP₀).mp (hall P₀ hP₀)
      have hne0 : (h : K) ≠ 0 := fun h0 ↦ hu₀.ne_zero (Subtype.ext h0)
      refine ⟨hne0, fun P hPS ↦ ?_⟩
      have hu := (hpt P hPS).mp (hall P hPS)
      have hge : 0 ≤ P.ord (h : K) := P.mem_integers_iff_ord_nonneg.mp (hmem_int h P hPS)
      obtain ⟨w, hw⟩ := hu
      have hinv_mem : (h : K)⁻¹ ∈ P.integers := by
        have hmul : ((w : P.integers) : K) * (((w⁻¹ : (P.integers)ˣ) : P.integers) : K) = 1 :=
          congrArg Subtype.val (Units.mul_inv w)
        have hweq : ((w : P.integers) : K) = (h : K) := congrArg Subtype.val hw
        rw [hweq] at hmul
        have hinv_eq : (h : K)⁻¹ = (((w⁻¹ : (P.integers)ˣ) : P.integers) : K) := by
          apply mul_left_cancel₀ hne0; rw [mul_inv_cancel₀ hne0, hmul]
        rw [hinv_eq]; exact ((w⁻¹ : (P.integers)ˣ) : P.integers).property
      have hle : P.ord (h : K) ≤ 0 := by
        have := P.mem_integers_iff_ord_nonneg.mp hinv_mem
        rw [P.ord_inv] at this; omega
      omega
    · rintro ⟨hne0, hord0⟩ P hPS
      rw [hpt P hPS]
      have hinv_mem : (h : K)⁻¹ ∈ P.integers :=
        P.mem_integers_iff_ord_nonneg.mpr (by rw [P.ord_inv, hord0 P hPS, neg_zero])
      exact isUnit_iff_exists_inv.mpr ⟨⟨h.val⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hne0)⟩
  -- Map `L_unit → C_disj` with every fiber of size `p - 1`.
  let φ : ↥(riemannRochSpace D₀) → Divisor (ZMod p) K := fun h ↦
    if hh : (h : K) ≠ 0 then Divisor.principal hK (Units.mk0 h.val hh) + D₀ else 0
  have hφ_maps : ∀ h ∈ L_unit, φ h ∈ C_disj := fun h hh ↦ by
    obtain ⟨hne0, hord0⟩ := (hmem_L_unit h).mp hh
    have hφ_eq : φ h = Divisor.principal hK (Units.mk0 h.val hne0) + D₀ := by
      dsimp only [φ]; split_ifs; rfl
    rw [hφ_eq]
    simp only [C_disj, Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨((Place.orderSystem hK).mem_completeLinearSystem).mpr
      ⟨(mem_riemannRochSpace_units_iff hK).mp h.property, (Divisor.linearlyEquivalent_iff hK).mpr
        ⟨(Units.mk0 h.val hne0)⁻¹, by rw [Divisor.principal_inv]; abel⟩⟩, fun P hPS ↦ ?_⟩
    rw [AlgebraicGeometry.WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0,
      hord0 P hPS, hD₀_disj P hPS, add_zero]
  have hφ_fiber_card : ∀ D ∈ C_disj, (L_unit.filter fun h ↦ φ h = D).card = p - 1 := fun D hD ↦ by
    simp only [C_disj, Finset.mem_filter, Set.Finite.mem_toFinset] at hD
    obtain ⟨hD_lin, hD_disj⟩ := hD
    obtain ⟨h0_eff, hlin⟩ := ((Place.orderSystem hK).mem_completeLinearSystem).mp hD_lin
    obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hK).mp hlin.symm
    have hzD : Divisor.principal hK z + D₀ = D := by rw [hz]; abel
    have hzmem : (z : K) ∈ riemannRochSpace D₀ :=
      (mem_riemannRochSpace_units_iff hK).mpr (hzD.symm ▸ h0_eff)
    let h₀ : ↥(riemannRochSpace D₀) := ⟨(z : K), hzmem⟩
    have hh₀_ne : (h₀ : K) ≠ 0 := Units.ne_zero z
    have hφh₀ : φ h₀ = D := by
      rw [show φ h₀ = Divisor.principal hK (Units.mk0 (z : K) hh₀_ne) + D₀ from by
        dsimp only [φ]; split_ifs; rfl,
        show Units.mk0 (z : K) hh₀_ne = z from Units.ext rfl, hzD]
    have hord_h₀ : ∀ P ∈ S, P.ord (h₀ : K) = 0 := fun P hPS ↦ by
      have h := congrArg (fun E ↦ AlgebraicGeometry.WeilDivisor.coeff E P) hzD
      rw [AlgebraicGeometry.WeilDivisor.coeff_add, Divisor.coeff_principal, hD₀_disj P hPS,
        add_zero, hD_disj P hPS] at h
      exact h
    have hfilt_eq : L_unit.filter (fun h ↦ φ h = D) =
        Finset.univ.image (fun c : (ZMod p)ˣ ↦ (c : ZMod p) • h₀) := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hhL, hφh⟩
        obtain ⟨hne, -⟩ := (hmem_L_unit h).mp hhL
        rw [show φ h = Divisor.principal hK (Units.mk0 h.val hne) + D₀ from by
            dsimp only [φ]; split_ifs; rfl,
          ← hφh₀, show φ h₀ = Divisor.principal hK (Units.mk0 h₀.val hh₀_ne) + D₀ from by
            dsimp only [φ]; split_ifs; rfl] at hφh
        obtain ⟨c, hc⟩ := Divisor.exists_units_algebraMap_mul_of_principal_eq hK hex
          (add_right_cancel hφh)
        exact ⟨c, Subtype.ext (by
          rw [Submodule.coe_smul_of_tower, Algebra.smul_def]; exact hc.symm)⟩
      · rintro ⟨c, rfl⟩
        have hc_ne : algebraMap (ZMod p) K (c : ZMod p) ≠ 0 :=
          (_root_.map_ne_zero _).mpr c.ne_zero
        have hch_ne : (((c : ZMod p) • h₀ : ↥(riemannRochSpace D₀)) : K) ≠ 0 := by
          rw [Submodule.coe_smul_of_tower, Algebra.smul_def]
          exact mul_ne_zero hc_ne hh₀_ne
        have hprinc : Divisor.principal hK (Units.mk0 _ hch_ne) =
            Divisor.principal hK (Units.mk0 (h₀ : K) hh₀_ne) := by
          have hu : Units.mk0 (((c : ZMod p) • h₀ : ↥(riemannRochSpace D₀)) : K) hch_ne =
              Units.mk0 (algebraMap (ZMod p) K (c : ZMod p)) hc_ne *
                Units.mk0 (h₀ : K) hh₀_ne := Units.ext (by simp [Algebra.smul_def])
          rw [hu, Divisor.principal_mul,
            (Divisor.principal_eq_zero_iff hK hex _).mpr ⟨(c : ZMod p), rfl⟩, zero_add]
        refine ⟨(hmem_L_unit _).mpr ⟨hch_ne, fun P hPS ↦ ?_⟩, ?_⟩
        · have h := congrArg (fun E ↦ AlgebraicGeometry.WeilDivisor.coeff E P) hprinc
          simpa [Divisor.coeff_principal, hord_h₀ P hPS] using h
        · rw [show φ ((c : ZMod p) • h₀) = Divisor.principal hK (Units.mk0 _ hch_ne) + D₀ from by
            dsimp only [φ]; split_ifs; rfl, hprinc, ← hφh₀,
            show φ h₀ = Divisor.principal hK (Units.mk0 h₀.val hh₀_ne) + D₀ from by
              dsimp only [φ]; split_ifs; rfl]
    rw [hfilt_eq, Finset.card_image_of_injective _ (fun c₁ c₂ heq ↦ by
      have h1 : algebraMap (ZMod p) K (c₁ : ZMod p) * (h₀ : K) =
          algebraMap (ZMod p) K (c₂ : ZMod p) * (h₀ : K) := by
        simpa only [Submodule.coe_smul_of_tower, Algebra.smul_def] using congrArg Subtype.val heq
      exact Units.ext ((algebraMap (ZMod p) K).injective (mul_right_cancel₀ hh₀_ne h1)))]
    rw [Finset.card_univ, Fintype.card_units, ZMod.card]
  -- Relating the sum over `C_disj` to the sum over `L_unit`.
  have hsum_L_eq : ∑ h ∈ L_unit, (ZMod.stdAddChar (a * divTraceEval x (φ h)) : ℂ) =
      ((p - 1 : ℕ) : ℂ) * ∑ D ∈ C_disj, (ZMod.stdAddChar (a * divTraceEval x D) : ℂ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hφ_maps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    have hconst : ∑ h ∈ L_unit.filter (fun h ↦ φ h = D),
        (ZMod.stdAddChar (a * divTraceEval x (φ h)) : ℂ) =
        ∑ _h ∈ L_unit.filter (fun h ↦ φ h = D), (ZMod.stdAddChar (a * divTraceEval x D) : ℂ) :=
      Finset.sum_congr rfl fun h hh ↦ by rw [(Finset.mem_filter.mp hh).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, hφ_fiber_card D hD]
  have hp1_ne : ((p - 1 : ℕ) : ℂ) ≠ 0 := by
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    exact Nat.cast_ne_zero.mpr (by omega)
  suffices hL0 : ∑ h ∈ L_unit, (ZMod.stdAddChar (a * divTraceEval x (φ h)) : ℂ) = 0 by
    rw [hL0] at hsum_L_eq
    exact (mul_eq_zero.mp hsum_L_eq.symm).resolve_left hp1_ne
  -- Factor `∑ h ∈ L_unit` through `ev : L_unit → V_unit` via trace-residue reciprocity.
  let Ψ : V → ZMod p := fun v ↦
    ∑ P : S, Algebra.trace (ZMod p) P.val.ResidueField
      (jetLogDerivCoeff (m P.val) (P.val.powerSeriesExpansionResidueField (ht P.val) (uS P)) (v P))
  have hrec : ∀ h ∈ L_unit, divTraceEval x (φ h) = divTraceEval x D₀ - Ψ (ev h) := fun h hh ↦ by
    obtain ⟨hne, hord0⟩ := (hmem_L_unit h).mp hh
    rw [show φ h = Divisor.principal hK (Units.mk0 h.val hne) + D₀ from by
      dsimp only [φ]; split_ifs; rfl]
    exact divTraceEval_principal_add_eq_sub_sum_jet hK hex S m hord hprime hreg t ht uS
      (fun _ ↦ rfl) D₀ hne hord0
  have hev_maps : ∀ h ∈ L_unit, ev h ∈ V_unit := fun h hh ↦ (Finset.mem_filter.mp hh).2
  have hev_fiber_card : ∀ v ∈ V_unit,
      (L_unit.filter fun h ↦ ev h = v).card = Fintype.card (LinearMap.ker ev) := fun v hv ↦ by
    obtain ⟨h_v, hh_v⟩ := hev_surj v
    have hbij : L_unit.filter (fun h ↦ ev h = v) =
        Finset.univ.image (fun k : LinearMap.ker ev ↦ h_v + k.val) := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hevh⟩
        refine ⟨⟨h - h_v, ?_⟩, add_sub_cancel h_v h⟩
        rw [LinearMap.mem_ker, map_sub, hevh, hh_v, sub_self]
      · rintro ⟨k, rfl⟩
        have hevk : ev (h_v + k.val) = v := by
          rw [map_add, hh_v, LinearMap.mem_ker.mp k.property, add_zero]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hevk ▸ hv⟩, hevk⟩
    rw [hbij, Finset.card_image_of_injective _ (fun k₁ k₂ h ↦ Subtype.ext (add_left_cancel h)),
      Finset.card_univ]
  have hsum_V : ∑ h ∈ L_unit, (ZMod.stdAddChar (a * divTraceEval x (φ h)) : ℂ) =
      (Fintype.card (LinearMap.ker ev) : ℂ) * (ZMod.stdAddChar (a * divTraceEval x D₀) : ℂ) *
        ∑ v ∈ V_unit, (ZMod.stdAddChar (-(a * Ψ v)) : ℂ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hev_maps]
    have hinner : ∀ v ∈ V_unit,
        ∑ h ∈ L_unit.filter (fun h ↦ ev h = v),
          (ZMod.stdAddChar (a * divTraceEval x (φ h)) : ℂ) =
        (Fintype.card (LinearMap.ker ev) : ℂ) * (ZMod.stdAddChar (a * divTraceEval x D₀) : ℂ) *
          (ZMod.stdAddChar (-(a * Ψ v)) : ℂ) := fun v hv ↦ by
      have hterm : ∑ h ∈ L_unit.filter (fun h ↦ ev h = v),
          (ZMod.stdAddChar (a * divTraceEval x (φ h)) : ℂ) =
          ∑ _h ∈ L_unit.filter (fun h ↦ ev h = v),
            (ZMod.stdAddChar (a * divTraceEval x D₀) : ℂ) *
              (ZMod.stdAddChar (-(a * Ψ v)) : ℂ) := by
        refine Finset.sum_congr rfl fun h hh ↦ ?_
        obtain ⟨hhL, hevh⟩ := Finset.mem_filter.mp hh
        rw [hrec h hhL, hevh, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
      rw [hterm, Finset.sum_const, nsmul_eq_mul, hev_fiber_card v hv, mul_assoc]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  rw [hsum_V]
  suffices hV0 : ∑ v ∈ V_unit, (ZMod.stdAddChar (-(a * Ψ v)) : ℂ) = 0 by rw [hV0, mul_zero]
  -- Shear bijection on `V_unit` at the place `P₀ ∈ S`.
  let P₀S : S := ⟨P₀, hP₀⟩
  have hm₀_pos : 1 ≤ m P₀ := Nat.pos_of_ne_zero fun h0 ↦ hprime P₀ hP₀ (h0 ▸ dvd_zero p)
  set U₀ := P₀.powerSeriesExpansionResidueField (ht P₀) (uS P₀S)
  have hU₀_ne : PowerSeries.constantCoeff U₀ ≠ 0 := by
    rw [P₀.constantCoeff_powerSeriesExpansionResidueField (ht P₀),
      IsLocalRing.residue_ne_zero_iff_isUnit]
    have hu_ne : (uS P₀S : K) ≠ 0 := mul_ne_zero (pow_ne_zero _ (ht0 P₀)) hx0
    have hinv_mem : (uS P₀S : K)⁻¹ ∈ P₀.integers := by
      rw [P₀.mem_integers_iff_ord_nonneg, P₀.ord_inv]
      change -(P₀.ord (t P₀ ^ m P₀ * x)) ≥ 0
      rw [P₀.ord_mul (pow_ne_zero _ (ht0 P₀)) hx0, P₀.ord_pow, ht P₀, mul_one, hord P₀ hP₀,
        add_neg_cancel, neg_zero]
    exact isUnit_iff_exists_inv.mpr
      ⟨⟨(uS P₀S : K)⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hu_ne)⟩
  have _ : CharP P₀.ResidueField p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) P₀.ResidueField).injective p
  have hm₀_ne : ((m P₀ : ℕ) : P₀.ResidueField) ≠ 0 := by
    intro h0
    exact hprime P₀ hP₀ ((CharP.cast_eq_zero_iff P₀.ResidueField p (m P₀)).mp h0)
  have htr_ne : Algebra.trace (ZMod p) P₀.ResidueField ≠ 0 :=
    Algebra.trace_ne_zero (ZMod p) P₀.ResidueField
  obtain ⟨β, hβ⟩ : ∃ β : P₀.ResidueField, Algebra.trace (ZMod p) P₀.ResidueField β ≠ 0 := by
    by_contra h; push Not at h; exact htr_ne (LinearMap.ext h)
  set α : P₀.ResidueField := (PowerSeries.constantCoeff U₀ * (m P₀ : P₀.ResidueField))⁻¹ * β
  set δ : ZMod p := Algebra.trace (ZMod p) P₀.ResidueField β
  have hα_trace : Algebra.trace (ZMod p) P₀.ResidueField
      (PowerSeries.constantCoeff U₀ * ((m P₀ : P₀.ResidueField) * α)) = δ := by
    have hmul : PowerSeries.constantCoeff U₀ * ((m P₀ : P₀.ResidueField) * α) = β := by
      simp only [α, ← mul_assoc]
      rw [mul_inv_cancel₀ (mul_ne_zero hU₀_ne hm₀_ne), one_mul]
    rw [hmul]
  let shearJet : P₀.ResidueField → (Fin (m P₀ + 1) → P₀.ResidueField) →
      (Fin (m P₀ + 1) → P₀.ResidueField) :=
    fun c w i ↦ if i.val = m P₀ then w i + c * w ⟨0, Nat.succ_pos _⟩ else w i
  let σ : V → V := fun v ↦ Function.update v P₀S (shearJet α (v P₀S))
  let σinv : V → V := fun v ↦ Function.update v P₀S (shearJet (-α) (v P₀S))
  have hshear_zero : ∀ c w, shearJet c w ⟨0, Nat.succ_pos _⟩ = w ⟨0, Nat.succ_pos _⟩ := by
    intro c w
    have h0ne : (0 : ℕ) ≠ m P₀ := by omega
    simp only [shearJet, h0ne, ↓reduceIte]
  have hshear_inv : ∀ c w, shearJet (-c) (shearJet c w) = w := fun c w ↦ by
    ext i
    simp only [shearJet, hshear_zero]
    split_ifs <;> ring
  have hσ_mem : ∀ v ∈ V_unit, σ v ∈ V_unit := fun v hv ↦ by
    simp only [V_unit, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    intro P
    by_cases hP : P = P₀S
    · subst hP; simp only [σ, Function.update_self, hshear_zero]; exact hv P₀S
    · simp only [σ, Function.update_of_ne hP]; exact hv P
  have hσinv_mem : ∀ v ∈ V_unit, σinv v ∈ V_unit := fun v hv ↦ by
    simp only [V_unit, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    intro P
    by_cases hP : P = P₀S
    · subst hP; simp only [σinv, Function.update_self, hshear_zero]; exact hv P₀S
    · simp only [σinv, Function.update_of_ne hP]; exact hv P
  have hσ_left : ∀ v, σinv (σ v) = v := fun v ↦ by
    simp only [σ, σinv, Function.update_idem, Function.update_self, hshear_inv,
      Function.update_eq_self]
  have hσ_right : ∀ v, σ (σinv v) = v := fun v ↦ by
    have h : ∀ w, shearJet α (shearJet (-α) w) = w := fun w ↦ by
      simpa using hshear_inv (-α) w
    simp only [σ, σinv, Function.update_idem, Function.update_self, h, Function.update_eq_self]
  have hΨ_shift : ∀ v ∈ V_unit, Ψ (σ v) = Ψ v + δ := fun v hv ↦ by
    have hv₀ : v P₀S ⟨0, Nat.succ_pos _⟩ ≠ 0 := (Finset.mem_filter.mp hv).2 P₀S
    simp only [Ψ]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P₀S),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ P₀S)]
    have hrest : ∑ P ∈ Finset.univ.erase P₀S,
          Algebra.trace (ZMod p) P.val.ResidueField
            (jetLogDerivCoeff (m P.val) (P.val.powerSeriesExpansionResidueField (ht P.val) (uS P))
              (σ v P)) =
        ∑ P ∈ Finset.univ.erase P₀S,
          Algebra.trace (ZMod p) P.val.ResidueField
            (jetLogDerivCoeff (m P.val) (P.val.powerSeriesExpansionResidueField (ht P.val) (uS P))
              (v P)) :=
      Finset.sum_congr rfl fun P hP ↦ by
        rw [show σ v P = v P from Function.update_of_ne (Finset.mem_erase.mp hP).1 _ _]
    rw [hrest, show σ v P₀S = shearJet α (v P₀S) from Function.update_self P₀S _ v]
    have hsh := jetLogDerivCoeff_shear hm₀_pos U₀ (v P₀S) hv₀ α
    dsimp only at hsh
    rw [show jetLogDerivCoeff (m P₀S.val)
          (P₀S.val.powerSeriesExpansionResidueField (ht P₀S.val) (uS P₀S)) (shearJet α (v P₀S)) =
        jetLogDerivCoeff (m P₀) U₀ (v P₀S) +
          PowerSeries.constantCoeff U₀ * ((m P₀ : P₀.ResidueField) * α) from hsh,
      map_add, hα_trace]
    ring
  -- Reindex the sum over `V_unit` along `σ` to obtain `(1 - e_p(-a δ)) * sum = 0`.
  set S_val : ℂ := ∑ v ∈ V_unit, (ZMod.stdAddChar (-(a * Ψ v)) : ℂ)
  have hS_eq : S_val = (ZMod.stdAddChar (-(a * δ)) : ℂ) * S_val := by
    have hreidx : S_val = ∑ v ∈ V_unit, (ZMod.stdAddChar (-(a * Ψ (σ v))) : ℂ) :=
      Finset.sum_nbij' σinv σ (fun v hv ↦ hσinv_mem v hv) (fun v hv ↦ hσ_mem v hv)
        (fun v _ ↦ hσ_right v) (fun v _ ↦ hσ_left v) (fun v _ ↦ by rw [hσ_right v])
    conv_lhs => rw [hreidx]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [hΨ_shift v hv, mul_add, neg_add, AddChar.map_add_eq_mul, mul_comm]
  have hchar_ne : (ZMod.stdAddChar (-(a * δ)) : ℂ) ≠ 1 := by
    intro h1
    have h0 : -(a * δ) = 0 := by
      apply ZMod.injective_stdAddChar
      rw [AddChar.map_zero_eq_one]; exact h1
    rw [neg_eq_zero] at h0
    exact (mul_ne_zero ha hβ) h0
  have hfac : (1 - (ZMod.stdAddChar (-(a * δ)) : ℂ)) * S_val = 0 := by linear_combination hS_eq
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hchar_ne.symm)

/-- **Polynomiality of the Artin–Schreier $L$-series**: for $a \in \mathbb{F}_p^\times$ and
$n > 2 g(K) - 2 + \sum_{P \in S} (m_P + 1) \deg P$, the $n$-th coefficient of
`artinSchreierLSeries S x a` vanishes. -/
theorem coeff_artinSchreierLSeries_eq_zero_of_gt {K : Type*} [Field K]
    [Algebra (ZMod p) K] (hK : IsFunctionField (ZMod p) K) (hex : IsIntegrallyClosedIn (ZMod p) K)
    (S : Finset (Place (ZMod p) K)) (m : Place (ZMod p) K → ℕ)
    (hS : S.Nonempty)
    {x : K} (hord : ∀ P ∈ S, P.ord x = -(m P : ℤ))
    (hprime : ∀ P ∈ S, ¬ p ∣ m P)
    (hreg : ∀ P : Place (ZMod p) K, P ∉ S → x ∈ P.integers)
    {a : ZMod p} (ha : a ≠ 0) {n : ℕ}
    (hn : 2 * (genus (ZMod p) K : ℤ) - 2 + ∑ P ∈ S, ((m P : ℤ) + 1) * (P.degree : ℤ) <
      (n : ℤ)) :
    PowerSeries.coeff n (artinSchreierLSeries S x a) = 0 := by
  classical
  rw [coeff_artinSchreierLSeries hK S x a n]
  set E_set : Finset (Divisor (ZMod p) K) := (finite_effDivsDisjoint hK S n).toFinset
  set Cl := E_set.image (Place.orderSystem hK).divisorClass
  rw [← Finset.sum_fiberwise_of_maps_to (g := (Place.orderSystem hK).divisorClass)
    (t := Cl) (fun D hD ↦ Finset.mem_image_of_mem _ hD)]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  obtain ⟨D₀, hD₀_mem, rfl⟩ := Finset.mem_image.mp hc
  have hD₀_spec := (Set.Finite.mem_toFinset _).mp hD₀_mem
  have hfiber_eq : E_set.filter (fun D ↦ (Place.orderSystem hK).divisorClass D =
        (Place.orderSystem hK).divisorClass D₀) =
      (Divisor.finite_completeLinearSystem hK hex D₀).toFinset.filter
        (fun D ↦ ∀ P ∈ S, AlgebraicGeometry.WeilDivisor.coeff D P = 0) := by
    ext D
    simp only [E_set, Finset.mem_filter, Set.Finite.mem_toFinset, mem_effDivsDisjoint,
      (Place.orderSystem hK).mem_completeLinearSystem_iff_divisorClass]
    constructor
    · rintro ⟨⟨hD0, _, hDdisj⟩, hcl⟩
      exact ⟨⟨hD0, hcl.symm⟩, hDdisj⟩
    · rintro ⟨⟨hD0, hcl⟩, hDdisj⟩
      have hlin := ((Place.orderSystem hK).divisorClass_eq_iff).mp hcl
      have hdeg_eq : Divisor.degree D = Divisor.degree D₀ := by
        obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hK).mp hlin
        have h1 := congrArg Divisor.degree hz
        rw [map_sub, Divisor.degree_principal hK z] at h1
        linarith
      exact ⟨⟨hD0, hdeg_eq.trans hD₀_spec.2.1, hDdisj⟩, hcl.symm⟩
  rw [hfiber_eq]
  exact sum_completeLinearSystemDisjoint_eq_zero hK hex S m hS hord hprime hreg hD₀_spec.2.2
    (by rwa [hD₀_spec.2.1]) ha

end Polynomiality

/-! ### 3. Bombieri–Weil curve exponential sum bound -/

section BombieriWeilCurveBound

variable {p : ℕ} [Fact p.Prime]

/-- Helper: `[X^1] (∏ α ∈ R, (1 - C α * X)) = -R.sum`. -/
private lemma coeff_one_prod_one_sub_C_mul_X (R : Multiset ℂ) :
    ((R.map fun α ↦ 1 - C α * X).prod : ℂ[X]).coeff 1 = -R.sum := by
  induction R using Multiset.induction with
  | empty => simp [Polynomial.coeff_one]
  | cons α S ih =>
    have h0 : ((S.map fun β ↦ 1 - C β * X).prod : ℂ[X]).coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero, Polynomial.eval_multiset_prod]
      have hmap : (S.map fun β ↦ 1 - C β * X).map (Polynomial.eval 0) =
          Multiset.replicate S.card (1 : ℂ) := by
        rw [Multiset.map_map, ← Multiset.map_const']
        exact Multiset.map_congr rfl fun β _ ↦ by simp
      rw [hmap, Multiset.prod_replicate, one_pow]
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, sub_mul, one_mul, coeff_sub,
      show C α * X * (S.map fun β ↦ 1 - C β * X).prod =
        C α * ((S.map fun β ↦ 1 - C β * X).prod * X) by ring,
      coeff_C_mul, coeff_mul_X, h0, mul_one, ih]
    ring

/-- **Bombieri–Weil exponential sum bound for a function field over $\mathbb{F}_p$**: if
$K / \mathbb{F}_p$ is an algebraic function field with exact constant field $\mathbb{F}_p$, and
$x \in K$ has a nonempty finite pole locus $S$ where each pole order $m_P$ is prime to $p$, then
$$
  \left\| \sum_{\substack{P \notin S \\ \deg P = 1}} e_p\bigl(\mathrm{Tr}_{F_P/\mathbb{F}_p}(x(P))
    \bigr) \right\|
    \le \left(2 g(K) - 2 + \sum_{P \in S} (m_P + 1) \deg P\right) \sqrt{p}.
$$ -/
theorem norm_sum_stdAddChar_placeTraceEval_le {K : Type*} [Field K] [Algebra (ZMod p) K]
    [DecidableEq (Place (ZMod p) K)]
    (hK : IsFunctionField (ZMod p) K) (hex : IsIntegrallyClosedIn (ZMod p) K)
    (S : Finset (Place (ZMod p) K)) (m : Place (ZMod p) K → ℕ)
    (hS : S.Nonempty)
    {x : K} (hord : ∀ P ∈ S, P.ord x = -(m P : ℤ))
    (hprime : ∀ P ∈ S, ¬ p ∣ m P)
    (hreg : ∀ P : Place (ZMod p) K, P ∉ S → x ∈ P.integers) :
    ‖∑ P ∈ (finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S),
        (ZMod.stdAddChar (placeTraceEval P x) : ℂ)‖ ≤
      ((2 * (genus (ZMod p) K : ℤ) - 2 +
          ∑ P ∈ S, ((m P : ℤ) + 1) * (P.degree : ℤ) : ℤ) : ℝ) * Real.sqrt p := by
  classical
  have _ : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  -- Conductor degree bound `M ≥ 0`.
  set M_int : ℤ := 2 * (genus (ZMod p) K : ℤ) - 2 + ∑ P ∈ S, ((m P : ℤ) + 1) * (P.degree : ℤ)
  obtain ⟨P₀, hP₀⟩ := hS
  have hm₀_pos : 1 ≤ m P₀ := Nat.pos_of_ne_zero fun h0 ↦ hprime P₀ hP₀ (h0 ▸ dvd_zero p)
  have hM_nonneg : 0 ≤ M_int := by
    have hterm : ((m P₀ : ℤ) + 1) * (P₀.degree : ℤ) ≤
        ∑ P ∈ S, ((m P : ℤ) + 1) * (P.degree : ℤ) :=
      Finset.single_le_sum (f := fun P ↦ ((m P : ℤ) + 1) * (P.degree : ℤ))
        (fun P _ ↦ mul_nonneg (by positivity) (Nat.cast_nonneg _)) hP₀
    have hP₀_deg : 1 ≤ P₀.degree := P₀.one_le_degree_of_isFunctionField hK
    have h2 : (2 : ℤ) ≤ ((m P₀ : ℤ) + 1) * (P₀.degree : ℤ) := by nlinarith
    omega
  set M : ℕ := M_int.toNat
  have hM_cast : (M : ℤ) = M_int := Int.toNat_of_nonneg hM_nonneg
  -- Construct the Artin–Schreier cover `E = AdjoinRoot (X ^ p - X - C x)`.
  have hord₀_neg : P₀.ord x < 0 := by rw [hord P₀ hP₀]; omega
  have hord₀_ndvd : ¬ (p : ℤ) ∣ P₀.ord x := by
    rw [hord P₀ hP₀, dvd_neg]; exact_mod_cast hprime P₀ hP₀
  have hx_ne : ∀ w : K, w ^ p - w ≠ x :=
    ne_pow_sub_self_of_exists_reduced_artinSchreier_pole (v := P₀.valuation) p
      ⟨0, by simpa only [zero_pow (Fact.out : p.Prime).ne_zero, sub_self, sub_zero,
        Place.ord_valuation] using hord₀_neg,
        by simpa only [zero_pow (Fact.out : p.Prime).ne_zero, sub_self, sub_zero,
          Place.ord_valuation] using hord₀_ndvd⟩
  have _ : Fact (Irreducible (X ^ p - X - C x : K[X])) :=
    ⟨ArtinSchreier.irreducible_X_pow_sub_X_sub_C p hx_ne⟩
  let E := AdjoinRoot (X ^ p - X - C x : K[X])
  set y : E := AdjoinRoot.root (X ^ p - X - C x : K[X])
  have hy : y ^ p - y = algebraMap K E x := ArtinSchreier.root_pow_sub_root_of_dvd dvd_rfl
  have hgen : K⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top (X ^ p - X - C x : K[X])
  let _ := ArtinSchreier.isSplittingField hy hgen
  have _ : FiniteDimensional K E :=
    Polynomial.IsSplittingField.finiteDimensional E (X ^ p - X - C x)
  have hE : IsFunctionField (ZMod p) E := hK.finite_extension
  have hexE : IsIntegrallyClosedIn (ZMod p) E :=
    isIntegrallyClosedIn_of_exists_reduced_artinSchreier_pole hK hex p hgen hy P₀
      ⟨0, by simpa only [zero_pow (Fact.out : p.Prime).ne_zero, sub_self, sub_zero] using hord₀_neg,
        by simpa only [zero_pow (Fact.out : p.Prime).ne_zero, sub_self, sub_zero] using hord₀_ndvd⟩
  -- Truncate each `artinSchreierLSeries S x a` (`a ≠ 0`) to a polynomial `Pa a` of degree ≤ `M`.
  let Pa : ZMod p → ℂ[X] := fun a ↦
    ∑ i ∈ Finset.range (M + 1),
      Polynomial.monomial i (PowerSeries.coeff i (artinSchreierLSeries S x a))
  have hPa_coe : ∀ a : ZMod p, a ≠ 0 →
      ((Pa a : ℂ[X]) : PowerSeries ℂ) = artinSchreierLSeries S x a := by
    intro a ha
    ext n
    rw [Polynomial.coeff_coe]
    simp only [Pa, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
      Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
    split_ifs with hle
    · rfl
    · symm
      exact coeff_artinSchreierLSeries_eq_zero_of_gt hK hex S m ⟨P₀, hP₀⟩ hord hprime hreg ha
        (by omega)
  have hPa_deg : ∀ a : ZMod p, (Pa a).natDegree ≤ M := fun a ↦
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
      simp only [Pa, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
        Finset.sum_ite_eq, Finset.mem_range]
      simp only [show ¬ n < M + 1 by omega, ↓reduceIte]
  -- Polynomial factorization `L_E = L_K * ∏_{a ≠ 0} Pa a` in `ℂ[X]`.
  have hpoly_ps :
      (((TauCeti.zetaPolynomial (ZMod p) E).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
      (((TauCeti.zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) *
          ∏ a ∈ Finset.univ.erase (0 : ZMod p), Pa a : ℂ[X]) : PowerSeries ℂ) := by
    rw [zetaPolynomial_artinSchreier_eq_prod hK hex hgen hy S m ⟨P₀, hP₀⟩ hord hprime hreg]
    change _ = Polynomial.coeToPowerSeries.ringHom
      ((TauCeti.zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) *
        ∏ a ∈ Finset.univ.erase (0 : ZMod p), Pa a)
    rw [map_mul, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun a ha ↦ (hPa_coe a (Finset.mem_erase.mp ha).1).symm
  have hpoly :
      (TauCeti.zetaPolynomial (ZMod p) E).map (Int.castRingHom ℂ) =
      (TauCeti.zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) *
        ∏ a ∈ Finset.univ.erase (0 : ZMod p), Pa a :=
    Polynomial.coe_injective ℂ hpoly_ps
  -- Extract `Pa 1 ∣ L_E` and factor `Pa 1 = ∏ ω ∈ R, (1 - C ω * X)`.
  have h1_mem : (1 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
    Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩
  have hPa1_dvd : Pa 1 ∣ (TauCeti.zetaPolynomial (ZMod p) E).map (Int.castRingHom ℂ) := by
    rw [hpoly]
    exact (Finset.dvd_prod_of_mem Pa h1_mem).mul_left _
  have hPa1_c0 : (Pa 1).coeff 0 = 1 := by
    have h0 := congrArg (PowerSeries.coeff 0) (hPa_coe 1 one_ne_zero)
    rw [Polynomial.coeff_coe, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_artinSchreierLSeries] at h0
    exact h0
  obtain ⟨R, hR_card, hR_ne, hR_prod⟩ := exists_multiset_one_sub_mul_X_eq hPa1_c0
  -- Every reciprocal root `ω ∈ R` satisfies `‖ω‖ = √p` by Curve RH on `E`.
  have hR_norm : ∀ ω ∈ R, ‖ω‖ = Real.sqrt p := fun ω hω ↦ by
    have hω0 : ω ≠ 0 := hR_ne ω hω
    have hPa1_eval : (Pa 1).eval ω⁻¹ = 0 := by
      rw [hR_prod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
      exact Multiset.mem_map.mpr ⟨1 - C ω * X, Multiset.mem_map_of_mem _ hω, by
        simp [mul_inv_cancel₀ hω0]⟩
    have hLE_zero : Polynomial.aeval ω⁻¹ (TauCeti.zetaPolynomial (ZMod p) E) = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      obtain ⟨Q, hQ⟩ := hPa1_dvd
      change ((TauCeti.zetaPolynomial (ZMod p) E).map (Int.castRingHom ℂ)).eval ω⁻¹ = 0
      rw [hQ, Polynomial.eval_mul, hPa1_eval, zero_mul]
    have hnorm := norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero hE hexE hLE_zero
    rw [Nat.card_zmod, norm_inv, inv_inj] at hnorm
    exact hnorm
  -- Identify `(Pa 1).coeff 1` with both `-R.sum` and the rational-place exponential sum.
  have hcoeff1_R : (Pa 1).coeff 1 = -R.sum := by
    rw [hR_prod, coeff_one_prod_one_sub_C_mul_X]
  have hcoeff1_sum : (Pa 1).coeff 1 =
      ∑ P ∈ (finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S),
        (ZMod.stdAddChar (placeTraceEval P x) : ℂ) := by
    have h1 := congrArg (PowerSeries.coeff 1) (hPa_coe 1 one_ne_zero)
    rw [Polynomial.coeff_coe] at h1
    rw [h1, artinSchreierLSeries_def]
    have hode := congrArg (PowerSeries.coeff 0)
      (PowerSeries.mk_succ_mul_seqZeta (artinSchreierTraceSum S x 1))
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      PowerSeries.constantCoeff_seqZeta] at hode
    simp only [Nat.cast_zero, zero_add, mul_one] at hode
    rw [← hode, artinSchreierTraceSum_def]
    have hsupp : (Function.support fun P : Place (ZMod p) K ↦
        if P ∉ S ∧ P.degree ∣ 1 then
          (P.degree : ℂ) *
            (ZMod.stdAddChar (1 * ((1 / P.degree : ℕ) : ZMod p) * placeTraceEval P x) : ℂ)
        else 0) ⊆
        (((finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S)) : Set (Place (ZMod p) K)) := by
      intro P hP
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hP
      rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨Nat.dvd_one.mp hP.1.2, hP.1.1⟩
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    obtain ⟨hdeg1, hPS⟩ := Finset.mem_filter.mp hP
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hdeg1
    simp [hPS, hdeg1]
  -- Conclude by triangle inequality.
  have hnorm_sum : ‖∑ P ∈ (finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S),
        (ZMod.stdAddChar (placeTraceEval P x) : ℂ)‖ = ‖R.sum‖ := by
    rw [← hcoeff1_sum, hcoeff1_R, norm_neg]
  have hmultiset_norm : ∀ T : Multiset ℂ, ‖T.sum‖ ≤ (T.map norm).sum := fun T ↦
    Multiset.induction_on T (by simp) fun z s ih ↦ by
      simpa only [Multiset.sum_cons, Multiset.map_cons] using
        (norm_add_le z s.sum).trans (add_le_add le_rfl ih)
  rw [hnorm_sum]
  calc ‖R.sum‖ ≤ (R.map norm).sum := hmultiset_norm R
    _ = (R.card : ℝ) * Real.sqrt p := by
        have hrep : R.map norm = Multiset.replicate R.card (Real.sqrt p) := by
          rw [← Multiset.map_const']
          exact Multiset.map_congr rfl fun ω hω ↦ hR_norm ω hω
        rw [hrep, Multiset.sum_replicate, nsmul_eq_mul]
    _ ≤ (M : ℝ) * Real.sqrt p := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg p)
        exact_mod_cast (hR_card.trans_le (hPa_deg 1))
    _ = (M_int : ℝ) * Real.sqrt p := by
        rw [← hM_cast, Int.cast_natCast]

end BombieriWeilCurveBound

end TauCeti
