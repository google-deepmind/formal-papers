module

public import PaperLib.FieldTheory.Separable.SeparatingElement
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Polynomial.Radical
public import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
public import TauCeti.FieldTheory.FunctionField.Differential.Comparison
public import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

import TauCeti.FieldTheory.FunctionField.Differential.Independence
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Derivative
import TauCeti.FieldTheory.RatFunc.Kaehler
import TauCeti.FieldTheory.RatFunc.NumDenom
import TauCeti.FieldTheory.Separable.SimpleRoot

/-!
# Separating Logarithmic Derivatives and the Function-Field Mason–Stothers Inequality

Over an algebraic function field `F / k` of genus `g` with exact constant field `k`
(`IsIntegrallyClosedIn k F`), we define `TauCeti.functionFieldHeight`,
`TauCeti.Divisor.placeSetDegree`, `TauCeti.divisorSupport`, and `TauCeti.radicalDegree`; establish
local Weil differential valuation bounds for separating elements over perfect `k`; and prove the
function-field Mason–Stothers $abc$ inequality, Fermat–Catalan bound `(n - 3) H_{F/k}(u) ≤ 2g - 2`
(`char(k) ∤ n`), positive-characteristic sharpness witnesses in `𝔽_p(X)`, and the polynomial
Mason–Stothers inequality over perfect fields.

## Main declarations

* `TauCeti.Place.instDecidableEq`, `TauCeti.functionFieldHeight`, `TauCeti.Divisor.placeSetDegree`,
  `TauCeti.divisorSupport`, `TauCeti.radicalDegree`, `TauCeti.weilDifferentialDivisorOfSeparating`.
* `TauCeti.functionFieldHeight_le_two_mul_genus_sub_two_add_placeSetDegree`,
  `TauCeti.functionFieldHeight_div_le_two_mul_genus_sub_two_add_placeSetDegree`,
  `TauCeti.mul_functionFieldHeight_le_two_mul_genus_sub_two`,
  `Polynomial.natDegree_max_le_natDegree_radical_sub_one`,
  `Polynomial.exists_quadratic_sharp_mason_stothers_rat`.
-/

@[expose] public section

open scoped IntermediateField Polynomial
open Polynomial UniqueFactorizationMonoid KaehlerDifferential

section SeparatingBridge

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- In an algebraic function field `F / k`, `u : F` is separating over `k` if and only if `u` is
transcendental over `k` and `F / k⟮u⟯` is finite and separable. -/
theorem Algebra.isSeparatingElement_iff_transcendental_and_finiteDimensional_and_isSeparable
    (hF : TauCeti.IsFunctionField k F) {u : F} :
    Algebra.IsSeparatingElement k u ↔
      Transcendental k u ∧ FiniteDimensional k⟮u⟯ F ∧ Algebra.IsSeparable k⟮u⟯ F := by
  have := hF.essFiniteType
  exact ⟨fun hu ↦ ⟨hu.transcendental, hu.finiteDimensional_adjoin, hu.isSeparable_adjoin⟩,
    fun ⟨htr, _, hsep⟩ ↦ ⟨htr, hsep⟩⟩

/-- If `u` is separating over `k` and `n ≥ 1` satisfies `(n : k) ≠ 0`, then `u ^ n` is separating
over `k`. -/
theorem Algebra.IsSeparatingElement.pow {u : F} {n : ℕ} (hn : 1 ≤ n) (hnchar : (n : k) ≠ 0)
    (hu : Algebra.IsSeparatingElement k u) : Algebra.IsSeparatingElement k (u ^ n) := by
  refine Algebra.isSeparatingElement_iff.mpr ⟨fun h ↦ hu.transcendental (h.of_pow hn), ?_⟩
  have hle : k⟮u ^ n⟯ ≤ k⟮u⟯ := IntermediateField.adjoin_simple_le_iff.mpr
    (pow_mem (IntermediateField.mem_adjoin_simple_self k u) n)
  let _ : Algebra k⟮u ^ n⟯ k⟮u⟯ := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower k k⟮u ^ n⟯ k⟮u⟯ := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k⟮u ^ n⟯ k⟮u⟯ F := .of_algebraMap_eq fun _ ↦ rfl
  let u₀ : k⟮u⟯ := IntermediateField.AdjoinSimple.gen k u
  let p : k⟮u ^ n⟯[X] := X ^ n - C (IntermediateField.AdjoinSimple.gen k (u ^ n))
  have hgen : (k⟮u ^ n⟯)⟮u₀⟯ = ⊤ :=
    IntermediateField.adjoin_eq_top_of_adjoin_eq_top k <| top_unique fun x _ ↦ by
      have hsub : k⟮u⟯ ≤ k⟮u₀⟯.map (IntermediateField.val k⟮u⟯) :=
        IntermediateField.adjoin_simple_le_iff.mpr
          ⟨u₀, IntermediateField.mem_adjoin_simple_self k u₀, rfl⟩
      obtain ⟨y, hy, hyx⟩ := hsub x.property; exact Subtype.ext hyx ▸ hy
  have hp_eval : aeval u₀ p = 0 := Subtype.ext <| by
    simp only [p, map_sub, map_pow, aeval_X, aeval_C]; exact sub_self (u ^ n)
  have hp_deriv : aeval u₀ (derivative p) ≠ 0 := by
    rw [show derivative p = C (n : k⟮u ^ n⟯) * X ^ (n - 1) by simp [p, derivative_X_pow],
      map_mul, map_pow, aeval_C, aeval_X, map_natCast]
    refine mul_ne_zero (fun hn0 ↦ hnchar ((algebraMap k F).injective ?_))
      (pow_ne_zero _ fun h0 ↦ hu.transcendental.ne_zero (congrArg Subtype.val h0))
    rw [map_zero, map_natCast]; exact congrArg Subtype.val hn0
  have : Algebra.IsSeparable k⟮u ^ n⟯ k⟮u⟯ :=
    TauCeti.algebra_isSeparable_of_aeval_derivative_ne_zero hgen hp_eval hp_deriv
  have : Algebra.IsSeparable k⟮u⟯ F := hu.isSeparable_adjoin
  exact Algebra.IsSeparable.trans k⟮u ^ n⟯ k⟮u⟯ F

/-- Negating an element preserves `Algebra.IsSeparatingElement`. -/
theorem Algebra.isSeparatingElement_neg_iff {u : F} :
    Algebra.IsSeparatingElement k (-u) ↔ Algebra.IsSeparatingElement k u := by
  have hadj : k⟮-u⟯ = k⟮u⟯ := le_antisymm
    (IntermediateField.adjoin_simple_le_iff.mpr
      (neg_mem (IntermediateField.mem_adjoin_simple_self k u)))
    (IntermediateField.adjoin_simple_le_iff.mpr
      (by simpa only [neg_neg] using neg_mem (IntermediateField.mem_adjoin_simple_self k (-u))))
  have htr : Transcendental k (-u) ↔ Transcendental k u :=
    ⟨fun h halg ↦ h halg.neg, fun h halg ↦ h (by simpa only [neg_neg] using halg.neg)⟩
  rw [Algebra.isSeparatingElement_iff, Algebra.isSeparatingElement_iff, htr, hadj]

end SeparatingBridge

namespace TauCeti

open AlgebraicGeometry

section HeightAndSupport

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

namespace Place

/-- Classical decidable equality on normalized places `Place k F`. -/
noncomputable instance instDecidableEq : DecidableEq (Place k F) := Classical.decEq _

end Place

/-- Total degree `deg(S) = ∑_{P ∈ S} deg(P) ∈ ℕ` of a finite set of places `S` of `F / k`. -/
noncomputable def Divisor.placeSetDegree (S : Finset (Place k F)) : ℕ := ∑ P ∈ S, P.degree

/-- Definitional unfolding of `Divisor.placeSetDegree`. -/
theorem Divisor.placeSetDegree_def (S : Finset (Place k F)) :
    Divisor.placeSetDegree S = ∑ P ∈ S, P.degree := rfl

/-- The empty set of places has total degree `0`. -/
@[simp, grind =] theorem Divisor.placeSetDegree_empty :
    Divisor.placeSetDegree (∅ : Finset (Place k F)) = 0 := rfl

/-- A singleton set of places `{P}` has total degree `P.degree`. -/
@[simp, grind =] theorem Divisor.placeSetDegree_singleton (P : Place k F) :
    Divisor.placeSetDegree ({P} : Finset (Place k F)) = P.degree := Finset.sum_singleton _ P

/-- Monotonicity of `Divisor.placeSetDegree` under subset inclusion. -/
theorem Divisor.placeSetDegree_mono {S T : Finset (Place k F)} (hST : S ⊆ T) :
    Divisor.placeSetDegree S ≤ Divisor.placeSetDegree T := Finset.sum_le_sum_of_subset hST

/-- Subadditivity `deg(S ∪ T) ≤ deg(S) + deg(T)` for finite sets of places. -/
theorem Divisor.placeSetDegree_union_le (S T : Finset (Place k F)) :
    Divisor.placeSetDegree (S ∪ T) ≤ Divisor.placeSetDegree S + Divisor.placeSetDegree T := by
  have h := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := fun P ↦ P.degree)
  rw [Divisor.placeSetDegree_def, Divisor.placeSetDegree_def, Divisor.placeSetDegree_def]; omega

/-- Additivity of `Divisor.placeSetDegree` on disjoint unions `S ∪ T`. -/
theorem Divisor.placeSetDegree_union_of_disjoint {S T : Finset (Place k F)} (hST : Disjoint S T) :
    Divisor.placeSetDegree (S ∪ T) = Divisor.placeSetDegree S + Divisor.placeSetDegree T :=
  Finset.sum_union hST

/-- Additivity of `Divisor.placeSetDegree` on `Finset.disjUnion`. -/
theorem Divisor.placeSetDegree_disjUnion (S T : Finset (Place k F)) (hST : Disjoint S T) :
    Divisor.placeSetDegree (S.disjUnion T hST) =
      Divisor.placeSetDegree S + Divisor.placeSetDegree T := Finset.sum_disjUnion hST

private theorem Divisor.natCast_placeSetDegree_support_le_degree {D : Divisor k F} (hD : 0 ≤ D) :
    (Divisor.placeSetDegree D.support : ℤ) ≤ Divisor.degree D := by
  rw [Divisor.placeSetDegree_def, Nat.cast_sum, Divisor.degree_eq_sum_support]
  refine Finset.sum_le_sum fun P hP ↦ le_mul_of_one_le_left (Int.natCast_nonneg _) ?_
  exact lt_of_le_of_ne (WeilDivisor.coeff_le_coeff hD P)
    (Ne.symm (WeilDivisor.mem_support_iff.mp hP))

/-- The divisor support `supp(u) = {P ∈ ℙ_F : ord_P(u) ≠ 0}` of a nonzero element `u : Fˣ`. -/
noncomputable def divisorSupport (hF : IsFunctionField k F) (u : Fˣ) : Finset (Place k F) :=
  (Divisor.principal hF u).support

/-- Definitional unfolding of `divisorSupport`. -/
theorem divisorSupport_def (hF : IsFunctionField k F) (u : Fˣ) :
    divisorSupport hF u = (Divisor.principal hF u).support := rfl

/-- A place `P` lies in `divisorSupport hF u` iff `P.ord u ≠ 0`. -/
@[simp, grind =]
theorem mem_divisorSupport_iff (hF : IsFunctionField k F) {u : Fˣ} {P : Place k F} :
    P ∈ divisorSupport hF u ↔ P.ord (u : F) ≠ 0 := Divisor.mem_support_principal_iff hF

/-- The divisor support of `1` is empty. -/
@[simp, grind =] theorem divisorSupport_one (hF : IsFunctionField k F) :
    divisorSupport hF 1 = ∅ := by ext P; simp

/-- Negation preserves `divisorSupport`. -/
@[simp] theorem divisorSupport_neg (hF : IsFunctionField k F) (u : Fˣ) :
    divisorSupport hF (-u) = divisorSupport hF u := by ext P; simp

/-- Inversion preserves `divisorSupport`. -/
@[simp] theorem divisorSupport_inv (hF : IsFunctionField k F) (u : Fˣ) :
    divisorSupport hF u⁻¹ = divisorSupport hF u := by ext P; simp

/-- Nonzero powers preserve `divisorSupport`. -/
theorem divisorSupport_pow (hF : IsFunctionField k F) (u : Fˣ) {n : ℕ} (hn : n ≠ 0) :
    divisorSupport hF (u ^ n) = divisorSupport hF u := by ext P; simp [Units.val_pow_eq_pow_val, hn]

/-- The radical degree `N_{F/k}(u) = deg(supp(u))` of a nonzero function `u : Fˣ`. -/
noncomputable def radicalDegree (hF : IsFunctionField k F) (u : Fˣ) : ℕ :=
  Divisor.placeSetDegree (divisorSupport hF u)

/-- Definitional unfolding of `radicalDegree`. -/
theorem radicalDegree_def (hF : IsFunctionField k F) (u : Fˣ) :
    radicalDegree hF u = Divisor.placeSetDegree (divisorSupport hF u) := rfl

/-- The radical degree of `1` is `0`. -/
@[simp, grind =] theorem radicalDegree_one (hF : IsFunctionField k F) : radicalDegree hF 1 = 0 := by
  simp [radicalDegree_def]

/-- Negation preserves `radicalDegree`. -/
@[simp] theorem radicalDegree_neg (hF : IsFunctionField k F) (u : Fˣ) :
    radicalDegree hF (-u) = radicalDegree hF u := by simp [radicalDegree_def]

/-- Inversion preserves `radicalDegree`. -/
@[simp] theorem radicalDegree_inv (hF : IsFunctionField k F) (u : Fˣ) :
    radicalDegree hF u⁻¹ = radicalDegree hF u := by simp [radicalDegree_def]

/-- Nonzero powers preserve `radicalDegree`: `N_{F/k}(u ^ n) = N_{F/k}(u)` for `n ≠ 0`. -/
theorem radicalDegree_pow (hF : IsFunctionField k F) (u : Fˣ) {n : ℕ} (hn : n ≠ 0) :
    radicalDegree hF (u ^ n) = radicalDegree hF u := by
  rw [radicalDegree_def, divisorSupport_pow hF u hn, ← radicalDegree_def]

/-- The function-field height `H_{F/k}(z) ∈ ℕ` of `z : F`: `0` at `z = 0`, and
`deg((z)₀) = deg((z)_∞)` at `z ≠ 0` (guarded by effectivity of `Divisor.zeros`). -/
noncomputable def functionFieldHeight (hF : IsFunctionField k F) (z : F) : ℕ :=
  @dite _ (z = 0) (Classical.propDecidable (z = 0)) (fun _ ↦ 0)
    (fun hz ↦ (Divisor.degree (Divisor.zeros hF (Units.mk0 z hz))).toNat)

/-- Definitional unfolding of `functionFieldHeight`. -/
theorem functionFieldHeight_def (hF : IsFunctionField k F) (z : F) :
    functionFieldHeight hF z =
      @dite _ (z = 0) (Classical.propDecidable (z = 0)) (fun _ ↦ 0)
        (fun hz ↦ (Divisor.degree (Divisor.zeros hF (Units.mk0 z hz))).toNat) := rfl

/-- The function-field height of `0` is `0`. -/
@[simp, grind =] theorem functionFieldHeight_zero (hF : IsFunctionField k F) :
    functionFieldHeight hF (0 : F) = 0 := by
  rw [functionFieldHeight_def,
    @dite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true rfl)]

/-- For `z ≠ 0`, `functionFieldHeight hF z` equals `(deg((z)₀)).toNat`. -/
theorem functionFieldHeight_of_ne_zero (hF : IsFunctionField k F) {z : F} (hz : z ≠ 0) :
    functionFieldHeight hF z = (Divisor.degree (Divisor.zeros hF (Units.mk0 z hz))).toNat := by
  rw [functionFieldHeight_def,
    @dite_eq_right_of_eq_false _ _ (Classical.propDecidable _) _ _ (eq_false hz)]

/-- Evaluation of `functionFieldHeight` on a unit `u : Fˣ`. -/
theorem functionFieldHeight_units (hF : IsFunctionField k F) (u : Fˣ) :
    functionFieldHeight hF (u : F) = (Divisor.degree (Divisor.zeros hF u)).toNat := by
  rw [functionFieldHeight_of_ne_zero hF u.ne_zero]
  exact congrArg (fun v ↦ (Divisor.degree (Divisor.zeros hF v)).toNat) (Units.ext rfl)

/-- Exact integer-cast bridge from `functionFieldHeight` on `u : Fˣ` to `deg((u)₀)`. -/
@[simp]
theorem natCast_functionFieldHeight_units_eq_degree_zeros (hF : IsFunctionField k F) (u : Fˣ) :
    (functionFieldHeight hF (u : F) : ℤ) = Divisor.degree (Divisor.zeros hF u) := by
  rw [functionFieldHeight_units]
  exact Int.toNat_of_nonneg (Divisor.degree_nonneg (Divisor.zeros_nonneg hF u))

/-- Exact integer-cast bridge from `functionFieldHeight` on `u : Fˣ` to `deg((u)_∞)`. -/
theorem natCast_functionFieldHeight_units_eq_degree_poles (hF : IsFunctionField k F) (u : Fˣ) :
    (functionFieldHeight hF (u : F) : ℤ) = Divisor.degree (Divisor.poles hF u) :=
  (natCast_functionFieldHeight_units_eq_degree_zeros hF u).trans
    (Divisor.degree_zeros_eq_degree_poles hF u)

/-- For `z : F` transcendental over `k`, `H_{F/k}(z) = [F : k⟮z⟯]`. -/
theorem functionFieldHeight_eq_finrank_adjoin (hF : IsFunctionField k F) {z : F}
    (hz : Transcendental k z) : functionFieldHeight hF z = Module.finrank k⟮z⟯ F := by
  let u := Units.mk0 z hz.ne_zero
  have hdeg := natCast_functionFieldHeight_units_eq_degree_zeros hF u
  rw [Divisor.degree_zeros hF u hz] at hdeg; exact_mod_cast hdeg

/-- The function-field height of `1` is `0`. -/
@[simp] theorem functionFieldHeight_one (hF : IsFunctionField k F) :
    functionFieldHeight hF (1 : F) = 0 := by
  have hdeg := natCast_functionFieldHeight_units_eq_degree_zeros hF 1
  rw [Units.val_one, show Divisor.zeros hF (1 : Fˣ) = 0 from WeilDivisor.ext fun P ↦ by simp,
    Divisor.degree_zero] at hdeg; exact_mod_cast hdeg

private theorem functionFieldHeight_units_eq_zero_iff_isAlgebraic (hF : IsFunctionField k F)
    (u : Fˣ) : functionFieldHeight hF (u : F) = 0 ↔ IsAlgebraic k (u : F) := by
  refine ⟨fun h0 ↦ by_contra fun htr ↦ ?_, fun hz ↦ ?_⟩
  · have : FiniteDimensional k⟮(u : F)⟯ F := hF.finiteDimensional_adjoin htr
    have hpos : 0 < Module.finrank k⟮(u : F)⟯ F := Module.finrank_pos
    rw [functionFieldHeight_eq_finrank_adjoin hF htr] at h0; omega
  · have hdeg := natCast_functionFieldHeight_units_eq_degree_zeros hF u
    rw [show Divisor.zeros hF u = 0 from
      WeilDivisor.ext fun P ↦ by simp [P.ord_eq_zero_of_isAlgebraic hz],
      Divisor.degree_zero] at hdeg; exact_mod_cast hdeg

/-- A unit `u : Fˣ` satisfies `1 ≤ H_{F/k}(u)` if and only if `u` is transcendental over `k`. -/
theorem one_le_functionFieldHeight_units_iff (hF : IsFunctionField k F) (u : Fˣ) :
    1 ≤ functionFieldHeight hF (u : F) ↔ Transcendental k (u : F) := by
  rw [Transcendental, ← functionFieldHeight_units_eq_zero_iff_isAlgebraic hF u]; omega

/-- Over an exact constant field `k`, `H_{F/k}(u) = 0` for `u : Fˣ` if and only if
`u ∈ Set.range (algebraMap k F)`. -/
theorem functionFieldHeight_units_eq_zero_iff (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (u : Fˣ) :
    functionFieldHeight hF (u : F) = 0 ↔ (u : F) ∈ Set.range (algebraMap k F) := by
  rw [functionFieldHeight_units_eq_zero_iff_isAlgebraic hF u,
    hF.isAlgebraic_iff_mem_range_algebraMap hF hex]

/-- Inversion preserves `functionFieldHeight`: `H_{F/k}(z⁻¹) = H_{F/k}(z)`. -/
@[simp] theorem functionFieldHeight_inv (hF : IsFunctionField k F) (z : F) :
    functionFieldHeight hF z⁻¹ = functionFieldHeight hF z := by
  rcases eq_or_ne z 0 with rfl | hz; · simp
  apply Nat.cast_injective (R := ℤ); let u := Units.mk0 z hz
  change (functionFieldHeight hF ((u⁻¹ : Fˣ) : F) : ℤ) = functionFieldHeight hF (u : F)
  rw [natCast_functionFieldHeight_units_eq_degree_zeros hF u⁻¹,
    ← Divisor.poles_eq_zeros_inv hF u, natCast_functionFieldHeight_units_eq_degree_poles hF u]

/-- Negation preserves `functionFieldHeight`: `H_{F/k}(-z) = H_{F/k}(z)`. -/
@[simp] theorem functionFieldHeight_neg (hF : IsFunctionField k F) (z : F) :
    functionFieldHeight hF (-z) = functionFieldHeight hF z := by
  rcases eq_or_ne z 0 with rfl | hz; · simp
  apply Nat.cast_injective (R := ℤ); let u := Units.mk0 z hz
  change (functionFieldHeight hF ((-u : Fˣ) : F) : ℤ) = functionFieldHeight hF (u : F)
  rw [natCast_functionFieldHeight_units_eq_degree_zeros,
    natCast_functionFieldHeight_units_eq_degree_zeros,
    show Divisor.zeros hF (-u) = Divisor.zeros hF u from WeilDivisor.ext fun P ↦ by simp]

/-- Power scaling `H_{F/k}(z ^ n) = n * H_{F/k}(z)` for all `z : F` and `n : ℕ`. -/
@[simp] theorem functionFieldHeight_pow (hF : IsFunctionField k F) (z : F) (n : ℕ) :
    functionFieldHeight hF (z ^ n) = n * functionFieldHeight hF z := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rcases eq_or_ne z 0 with rfl | hz; · simp [zero_pow hn]
  apply Nat.cast_injective (R := ℤ)
  let u := Units.mk0 z hz
  have hpow : z ^ n = ((u ^ n : Fˣ) : F) := (Units.val_pow_eq_pow_val u n).symm
  have hz' : z = (u : F) := rfl
  rw [Nat.cast_mul, hpow, hz', natCast_functionFieldHeight_units_eq_degree_poles,
    Divisor.poles_pow, map_nsmul, nsmul_eq_mul, natCast_functionFieldHeight_units_eq_degree_poles]

/-- Ultrametric subadditivity `H_{F/k}(u * v) ≤ H_{F/k}(u) + H_{F/k}(v)` for nonzero `u, v : F`. -/
theorem functionFieldHeight_mul_le (hF : IsFunctionField k F) {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) :
    functionFieldHeight hF (u * v) ≤ functionFieldHeight hF u + functionFieldHeight hF v := by
  let uu := Units.mk0 u hu; let vv := Units.mk0 v hv
  have hdeg_le : Divisor.degree (Divisor.zeros hF (uu * vv)) ≤
      Divisor.degree (Divisor.zeros hF uu + Divisor.zeros hF vv) :=
    Divisor.degree_le_of_le <| WeilDivisor.le_iff.mpr fun P ↦ by
      rw [WeilDivisor.coeff_add, Divisor.coeff_zeros, Divisor.coeff_zeros, Divisor.coeff_zeros,
        Units.val_mul, Units.val_mk0, Units.val_mk0, P.ord_mul hu hv]; omega
  rw [Divisor.degree_add, ← natCast_functionFieldHeight_units_eq_degree_zeros hF (uu * vv),
    ← natCast_functionFieldHeight_units_eq_degree_zeros hF uu,
    ← natCast_functionFieldHeight_units_eq_degree_zeros hF vv] at hdeg_le
  exact_mod_cast hdeg_le

/-- If `u, v : Fˣ` satisfy `u + v = 1`, then `(u)_∞ = (v)_∞`. -/
theorem Divisor.poles_eq_of_add_eq_one (hF : IsFunctionField k F) {u v : Fˣ}
    (huv : (u : F) + (v : F) = 1) : Divisor.poles hF u = Divisor.poles hF v := by
  have hpole {a b : Fˣ} (hab : (a : F) + (b : F) = 1) (P : Place k F) (ha : P.ord (a : F) < 0) :
      P.ord (b : F) = P.ord (a : F) := by
    have hsub : (b : F) = 1 + -(a : F) := by linear_combination hab
    rw [hsub, P.ord_add_eq_min_of_ord_ne one_ne_zero (neg_ne_zero.mpr a.ne_zero)
      (by rw [P.ord_one, P.ord_neg]; omega), P.ord_one, P.ord_neg]; omega
  refine WeilDivisor.ext fun P ↦ ?_
  rw [Divisor.coeff_poles, Divisor.coeff_poles]
  by_cases hu : P.ord (u : F) < 0
  · rw [hpole huv P hu]
  · have hv : ¬ P.ord (v : F) < 0 := fun hv ↦ hu (hpole (add_comm (u : F) v ▸ huv) P hv ▸ hv)
    omega

/-- If `u, v : Fˣ` satisfy `u + v = 1`, then `H_{F/k}(u) = H_{F/k}(v)`. -/
theorem functionFieldHeight_eq_of_add_eq_one (hF : IsFunctionField k F) {u v : Fˣ}
    (huv : (u : F) + (v : F) = 1) :
    functionFieldHeight hF (u : F) = functionFieldHeight hF (v : F) := by
  apply Nat.cast_injective (R := ℤ)
  rw [natCast_functionFieldHeight_units_eq_degree_poles hF u,
    natCast_functionFieldHeight_units_eq_degree_poles hF v, Divisor.poles_eq_of_add_eq_one hF huv]

/-- For `u, v : Fˣ` satisfying `u + v = 1`, the supports `Z(u)`, `Z(v)`, and `P_∞(u) = P_∞(v)` are
pairwise disjoint and their union equals `supp(u) ∪ supp(v)`. -/
theorem support_zeros_poles_disjoint_and_union_eq_of_add_eq_one (hF : IsFunctionField k F)
    {u v : Fˣ} (huv : (u : F) + (v : F) = 1) :
    Disjoint (Divisor.zeros hF u).support (Divisor.zeros hF v).support ∧
      Disjoint (Divisor.zeros hF u).support (Divisor.poles hF u).support ∧
      Disjoint (Divisor.zeros hF v).support (Divisor.poles hF u).support ∧
      (Divisor.zeros hF u).support ∪ (Divisor.zeros hF v).support ∪
          (Divisor.poles hF u).support =
        divisorSupport hF u ∪ divisorSupport hF v := by
  have hpoles : Divisor.poles hF u = Divisor.poles hF v := Divisor.poles_eq_of_add_eq_one hF huv
  have hdisj_uv : Disjoint (Divisor.zeros hF u).support (Divisor.zeros hF v).support :=
    Finset.disjoint_left.mpr fun P hPu hPv ↦ by
      rw [Divisor.mem_support_zeros_iff] at hPu hPv
      have hmin := P.min_ord_le_ord_add (f := (u : F)) (g := (v : F)) (huv ▸ one_ne_zero)
      rw [huv, P.ord_one] at hmin; omega
  refine ⟨hdisj_uv, Divisor.support_zeros_disjoint_poles hF u,
    hpoles ▸ Divisor.support_zeros_disjoint_poles hF v, Finset.ext fun P ↦ ?_⟩
  simp only [Finset.mem_union, Divisor.mem_support_zeros_iff, Divisor.mem_support_poles_iff,
    mem_divisorSupport_iff]
  have hpole_iff : P.ord (u : F) < 0 ↔ P.ord (v : F) < 0 := by
    rw [← Divisor.mem_support_poles_iff hF, ← Divisor.mem_support_poles_iff hF, hpoles]
  omega

/-- The canonical divisor `W = div(du)` of the nonzero Weil differential `du` attached to a
separating element `u` of `F / k` over an exact constant field `k`. -/
noncomputable def weilDifferentialDivisorOfSeparating (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {u : F} (hu : Algebra.IsSeparatingElement k u) :
    Divisor k F :=
  have := hu.isSeparable_adjoin
  weilDifferentialDivisor hF hex (weilDifferentialOfSeparating hF hu.transcendental).property
    (coe_weilDifferentialOfSeparating_ne_zero hF hu.transcendental)

/-- Definitional unfolding of `weilDifferentialDivisorOfSeparating`. -/
theorem weilDifferentialDivisorOfSeparating_def (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {u : F} (hu : Algebra.IsSeparatingElement k u) :
    weilDifferentialDivisorOfSeparating hF hex hu =
      (have := hu.isSeparable_adjoin
      weilDifferentialDivisor hF hex (weilDifferentialOfSeparating hF hu.transcendental).property
        (coe_weilDifferentialOfSeparating_ne_zero hF hu.transcendental)) := rfl

/-- For separating `u` over an exact constant field `k`, `deg(div(du)) = 2g - 2`. -/
@[simp] theorem degree_weilDifferentialDivisorOfSeparating (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {u : F} (hu : Algebra.IsSeparatingElement k u) :
    Divisor.degree (weilDifferentialDivisorOfSeparating hF hex hu) =
      2 * (genus k F : ℤ) - 2 := by
  have := hu.isSeparable_adjoin; exact degree_weilDifferentialDivisor hF hex _ _

private theorem exists_local_derivative_eq_coeff_weilDifferentialDivisor [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {u : F}
    (hu : Algebra.IsSeparatingElement k u) (P : Place k F) :
    ∃ (t : F) (_ : P.ord t = 1) (htr : Transcendental k t),
      ∃ (_ : Algebra.IsSeparable k⟮t⟯ F) (_ : Algebra.IsSeparable k P.ResidueField),
        derivativeOfSeparating htr u ≠ 0 ∧ P.ord (derivativeOfSeparating htr u) =
          (weilDifferentialDivisorOfSeparating hF hex hu).coeff P := by
  have := hu.isSeparable_adjoin
  have hres : Algebra.IsSeparable k P.ResidueField := P.isSeparable_residueField_of_perfectField hF
  obtain ⟨t, ht, -⟩ := P.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
  obtain ⟨htr, htsep⟩ := P.transcendental_and_isSeparable_adjoin_of_ord_eq_one hF ht
  refine ⟨t, ht, htr, htsep, hres, derivativeOfSeparating_ne_zero htr, ?_⟩
  have hdt0 := weilDifferentialOrder_weilDifferentialOfSeparating_eq_zero hF hex htr ht
  have hsub := P.ord_derivativeOfSeparating_eq_sub hF hex htr hu.transcendental
  rwa [hdt0, sub_zero, ← coeff_weilDifferentialDivisor,
    ← weilDifferentialDivisorOfSeparating_def] at hsub

/-- Over a perfect exact constant field `k`, for separating `u` and any place `P` (in particular
when `ord_P(u) ≠ 0`), `ord_P(u) - 1 ≤ (div(du))(P)`. -/
theorem ord_sub_one_le_coeff_weilDifferentialDivisorOfSeparating [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {u : F}
    (hu : Algebra.IsSeparatingElement k u) (P : Place k F) :
    P.ord u - 1 ≤ (weilDifferentialDivisorOfSeparating hF hex hu).coeff P := by
  obtain ⟨t, ht, htr, _, _, hne, hord⟩ :=
    exists_local_derivative_eq_coeff_weilDifferentialDivisor hF hex hu P
  exact hord ▸ (P.mem_filtration_iff_le_ord hne).mp
    (P.derivativeOfSeparating_mem_filtration ht htr (P.mem_filtration_ord u))

/-- Over a perfect exact constant field `k`, if `u` is separating and `ord_P(u) = 0`, then
`0 ≤ (div(du))(P)`. -/
theorem coeff_weilDifferentialDivisorOfSeparating_nonneg_of_ord_eq_zero [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {u : F}
    (hu : Algebra.IsSeparatingElement k u) {P : Place k F} (hPu : P.ord u = 0) :
    0 ≤ (weilDifferentialDivisorOfSeparating hF hex hu).coeff P := by
  obtain ⟨t, ht, htr, _, _, _, hord⟩ :=
    exists_local_derivative_eq_coeff_weilDifferentialDivisor hF hex hu P
  exact hord ▸ P.mem_integers_iff_ord_nonneg.mp
    (P.derivativeOfSeparating_mem_integers ht htr (P.mem_integers_iff_ord_nonneg.mpr hPu.ge))

/-- Over a perfect exact constant field `k`, if `u` is separating and `u + v = 1`, then at every
place `P` (in particular when `ord_P(v) > 0`), `ord_P(v) - 1 ≤ (div(du))(P)`. -/
theorem ord_sub_one_le_coeff_weilDifferentialDivisorOfSeparating_of_add_eq_one [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {u v : F}
    (hu : Algebra.IsSeparatingElement k u) (huv : u + v = 1) (P : Place k F) :
    P.ord v - 1 ≤ (weilDifferentialDivisorOfSeparating hF hex hu).coeff P := by
  obtain ⟨t, ht, htr, _, _, hne, hord⟩ :=
    exists_local_derivative_eq_coeff_weilDifferentialDivisor hF hex hu P
  have hduv : derivativeOfSeparating htr v = -derivativeOfSeparating htr u := by
    rw [eq_sub_of_add_eq' huv, map_sub, Derivation.map_one_eq_zero, zero_sub]
  have hle : P.ord v - 1 ≤ P.ord (derivativeOfSeparating htr v) :=
    (P.mem_filtration_iff_le_ord (hduv ▸ neg_ne_zero.mpr hne)).mp
      (P.derivativeOfSeparating_mem_filtration ht htr (P.mem_filtration_ord v))
  rwa [hduv, P.ord_neg, hord] at hle

/-- **Function-field Mason–Stothers $abc$ / $S$-unit inequality (unit-sum support form)**:
over a perfect exact constant field `k`, if `u, v : Fˣ` satisfy `u + v = 1` and `u` is separating,
then `H_{F/k}(u) ≤ 2g - 2 + deg(supp(u) ∪ supp(v))` in `ℤ`. -/
theorem functionFieldHeight_le_two_mul_genus_sub_two_add_placeSetDegree_union [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {u v : Fˣ}
    (huv : (u : F) + (v : F) = 1) (hu : Algebra.IsSeparatingElement k (u : F)) :
    (functionFieldHeight hF (u : F) : ℤ) ≤
      2 * (genus k F : ℤ) - 2 +
        (Divisor.placeSetDegree (divisorSupport hF u ∪ divisorSupport hF v) : ℤ) := by
  set W := weilDifferentialDivisorOfSeparating hF hex hu
  set S₀ := divisorSupport hF u ∪ divisorSupport hF v with hS₀_def
  obtain ⟨hdisj_uv, hdisj_up, hdisj_vp, hunion⟩ :=
    support_zeros_poles_disjoint_and_union_eq_of_add_eq_one hF huv
  have hdisj_uv_p := Finset.disjoint_union_left.mpr ⟨hdisj_up, hdisj_vp⟩
  have hsum_le_degW : ∑ P ∈ S₀, W.coeff P * (P.degree : ℤ) ≤ Divisor.degree W := by
    rw [Divisor.degree_eq_sum_support, ← Finset.sum_subset Finset.inter_subset_left
      (f := fun P ↦ W.coeff P * (P.degree : ℤ)) fun P hPS hnot ↦ by
        have hnotW : P ∉ W.support := fun hW ↦ hnot (Finset.mem_inter.mpr ⟨hPS, hW⟩)
        rw [(WeilDivisor.mem_support_iff.not.mp hnotW |> not_not.mp), zero_mul]]
    refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun P hPW hnot ↦ ?_
    have hPu0 : P.ord (u : F) = 0 := by_contra fun hne ↦ hnot
      (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ((mem_divisorSupport_iff hF).mpr hne), hPW⟩)
    exact mul_nonneg
      (coeff_weilDifferentialDivisorOfSeparating_nonneg_of_ord_eq_zero hF hex hu hPu0)
      (Int.natCast_nonneg _)
  have hzeros_bound {w : Fˣ} (hW_le : ∀ P : Place k F, P.ord (w : F) - 1 ≤ W.coeff P) :
      (functionFieldHeight hF (w : F) : ℤ) -
        ∑ P ∈ (Divisor.zeros hF w).support, (P.degree : ℤ) ≤
        ∑ P ∈ (Divisor.zeros hF w).support, W.coeff P * (P.degree : ℤ) := by
    rw [natCast_functionFieldHeight_units_eq_degree_zeros, Divisor.degree_eq_sum_support,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP ↦ ?_
    have hpos := (Divisor.mem_support_zeros_iff hF).mp hP
    rw [show (Divisor.zeros hF w) P = P.ord (w : F) by
      change (Divisor.zeros hF w).coeff P = P.ord (w : F); rw [Divisor.coeff_zeros]; omega,
      ← sub_one_mul]
    exact mul_le_mul_of_nonneg_right (hW_le P) (Int.natCast_nonneg _)
  have hZu_bound :=
    hzeros_bound (ord_sub_one_le_coeff_weilDifferentialDivisorOfSeparating hF hex hu)
  have hZv_bound := hzeros_bound
    (ord_sub_one_le_coeff_weilDifferentialDivisorOfSeparating_of_add_eq_one hF hex hu huv)
  rw [← functionFieldHeight_eq_of_add_eq_one hF huv] at hZv_bound
  have hPinf_bound : -(functionFieldHeight hF (u : F) : ℤ) -
      ∑ P ∈ (Divisor.poles hF u).support, (P.degree : ℤ) ≤
      ∑ P ∈ (Divisor.poles hF u).support, W.coeff P * (P.degree : ℤ) := by
    rw [natCast_functionFieldHeight_units_eq_degree_poles, Divisor.degree_eq_sum_support,
      ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP ↦ ?_
    have hneg := (Divisor.mem_support_poles_iff hF).mp hP
    have hcoeff : (Divisor.poles hF u) P = -P.ord (u : F) := by
      change (Divisor.poles hF u).coeff P = -P.ord (u : F); rw [Divisor.coeff_poles]; omega
    rw [show -((Divisor.poles hF u) P * (P.degree : ℤ)) - (P.degree : ℤ) =
      (P.ord (u : F) - 1) * (P.degree : ℤ) by rw [hcoeff]; ring]
    exact mul_le_mul_of_nonneg_right
      (ord_sub_one_le_coeff_weilDifferentialDivisorOfSeparating hF hex hu P) (Int.natCast_nonneg _)
  have hS₀_sum : ∑ P ∈ S₀, W.coeff P * (P.degree : ℤ) =
      ∑ P ∈ (Divisor.zeros hF u).support, W.coeff P * (P.degree : ℤ) +
        ∑ P ∈ (Divisor.zeros hF v).support, W.coeff P * (P.degree : ℤ) +
        ∑ P ∈ (Divisor.poles hF u).support, W.coeff P * (P.degree : ℤ) := by
    rw [hS₀_def, ← hunion, Finset.sum_union hdisj_uv_p, Finset.sum_union hdisj_uv]
  have hS₀_deg : (Divisor.placeSetDegree S₀ : ℤ) =
      ∑ P ∈ (Divisor.zeros hF u).support, (P.degree : ℤ) +
        ∑ P ∈ (Divisor.zeros hF v).support, (P.degree : ℤ) +
        ∑ P ∈ (Divisor.poles hF u).support, (P.degree : ℤ) := by
    rw [Divisor.placeSetDegree_def, Nat.cast_sum, hS₀_def, ← hunion,
      Finset.sum_union hdisj_uv_p, Finset.sum_union hdisj_uv]
  have hdeg_W := degree_weilDifferentialDivisorOfSeparating hF hex hu
  linarith

/-- **Function-field $S$-unit / Mason–Stothers $abc$ inequality**:
for any finite set of places `S` containing `supp(u) ∪ supp(v)` where `u + v = 1` and `u` is
separating over the perfect exact constant field `k`, `H_{F/k}(u) ≤ 2g - 2 + deg(S)`. -/
theorem functionFieldHeight_le_two_mul_genus_sub_two_add_placeSetDegree [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {u v : Fˣ}
    (huv : (u : F) + (v : F) = 1) (hu : Algebra.IsSeparatingElement k (u : F))
    {S : Finset (Place k F)} (hS : divisorSupport hF u ∪ divisorSupport hF v ⊆ S) :
    (functionFieldHeight hF (u : F) : ℤ) ≤
      2 * (genus k F : ℤ) - 2 + (Divisor.placeSetDegree S : ℤ) := by
  have h1 := functionFieldHeight_le_two_mul_genus_sub_two_add_placeSetDegree_union hF hex huv hu
  have h2 : (Divisor.placeSetDegree (divisorSupport hF u ∪ divisorSupport hF v) : ℤ) ≤
      Divisor.placeSetDegree S := by exact_mod_cast Divisor.placeSetDegree_mono hS
  linarith

/-- **Function-field Mason–Stothers $abc$ inequality (homogeneous form `a + b + c = 0`)**:
if `a, b, c : Fˣ` satisfy `a + b + c = 0` and `a / c` is separating over the perfect exact constant
field `k`, then `H_{F/k}(a / c) ≤ 2g - 2 + deg(supp(a / c) ∪ supp(b / c))`. -/
theorem functionFieldHeight_div_le_two_mul_genus_sub_two_add_placeSetDegree [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {a b c : Fˣ}
    (habc : (a : F) + (b : F) + (c : F) = 0)
    (hac : Algebra.IsSeparatingElement k ((a / c : Fˣ) : F)) :
    (functionFieldHeight hF ((a / c : Fˣ) : F) : ℤ) ≤
      2 * (genus k F : ℤ) - 2 +
        (Divisor.placeSetDegree (divisorSupport hF (a / c) ∪ divisorSupport hF (b / c)) : ℤ) := by
  let u : Fˣ := -(a / c); let v : Fˣ := -(b / c)
  have huv : (u : F) + (v : F) = 1 := by
    simp only [u, v, Units.val_neg, Units.val_div_eq_div_val]
    have hc0 : (c : F) ≠ 0 := c.ne_zero
    field_simp; linear_combination -habc
  have hbound := functionFieldHeight_le_two_mul_genus_sub_two_add_placeSetDegree_union hF hex huv
    (Algebra.isSeparatingElement_neg_iff.mpr hac)
  simpa only [u, v, Units.val_neg, functionFieldHeight_neg, divisorSupport_neg] using hbound

/-- **Function-field Fermat–Catalan bound**:
over a perfect exact constant field `k`, if `n ≥ 1`, `(n : k) ≠ 0`, and `u, v : Fˣ` satisfy
`u ^ n + v ^ n = 1` with `u` separating over `k`, then `(n - 3) * H_{F/k}(u) ≤ 2g - 2` in `ℤ`. -/
theorem mul_functionFieldHeight_le_two_mul_genus_sub_two [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {n : ℕ} (hn : 1 ≤ n)
    (hnchar : (n : k) ≠ 0) {u v : Fˣ} (huv : (u : F) ^ n + (v : F) ^ n = 1)
    (hu : Algebra.IsSeparatingElement k (u : F)) :
    ((n : ℤ) - 3) * (functionFieldHeight hF (u : F) : ℤ) ≤ 2 * (genus k F : ℤ) - 2 := by
  have hn0 : n ≠ 0 := by omega
  have hun_sep : Algebra.IsSeparatingElement k (((u ^ n : Fˣ) : F)) := by
    rw [Units.val_pow_eq_pow_val]; exact hu.pow hn hnchar
  have huv_units : ((u ^ n : Fˣ) : F) + ((v ^ n : Fˣ) : F) = 1 := by
    simpa only [Units.val_pow_eq_pow_val] using huv
  have habc :=
    functionFieldHeight_le_two_mul_genus_sub_two_add_placeSetDegree_union hF hex huv_units hun_sep
  rw [Units.val_pow_eq_pow_val, functionFieldHeight_pow, Nat.cast_mul,
    divisorSupport_pow hF u hn0, divisorSupport_pow hF v hn0] at habc
  have hHv : functionFieldHeight hF (v : F) = functionFieldHeight hF (u : F) := by
    have hpow_eq := functionFieldHeight_eq_of_add_eq_one hF huv_units
    simp only [Units.val_pow_eq_pow_val, functionFieldHeight_pow] at hpow_eq
    exact Nat.eq_of_mul_eq_mul_left (by omega) hpow_eq.symm
  obtain ⟨_, _, _, hunion_un⟩ :=
    support_zeros_poles_disjoint_and_union_eq_of_add_eq_one hF huv_units
  rw [divisorSupport_pow hF u hn0, divisorSupport_pow hF v hn0] at hunion_un
  have hZ_pow (w : Fˣ) : (Divisor.zeros hF (w ^ n)).support = (Divisor.zeros hF w).support :=
    Finset.ext fun P ↦ by
      rw [Divisor.mem_support_zeros_iff, Divisor.mem_support_zeros_iff, Units.val_pow_eq_pow_val,
        Place.ord_pow]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_pos (by omega) h⟩
  have hPu_eq : (Divisor.poles hF (u ^ n)).support = (Divisor.poles hF u).support :=
    Finset.ext fun P ↦ by
      rw [Divisor.mem_support_poles_iff, Divisor.mem_support_poles_iff, Units.val_pow_eq_pow_val,
        Place.ord_pow]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg (by omega) h⟩
  rw [hZ_pow u, hZ_pow v, hPu_eq] at hunion_un
  have h1 := Divisor.placeSetDegree_union_le
    ((Divisor.zeros hF u).support ∪ (Divisor.zeros hF v).support) (Divisor.poles hF u).support
  have h2 := Divisor.placeSetDegree_union_le
    (Divisor.zeros hF u).support (Divisor.zeros hF v).support
  have hz_u := Divisor.natCast_placeSetDegree_support_le_degree (Divisor.zeros_nonneg hF u)
  have hz_v := Divisor.natCast_placeSetDegree_support_le_degree (Divisor.zeros_nonneg hF v)
  have hp_u := Divisor.natCast_placeSetDegree_support_le_degree (Divisor.poles_nonneg hF u)
  rw [← natCast_functionFieldHeight_units_eq_degree_zeros hF u] at hz_u
  rw [← natCast_functionFieldHeight_units_eq_degree_zeros hF v, hHv] at hz_v
  rw [← natCast_functionFieldHeight_units_eq_degree_poles hF u] at hp_u
  rw [← hunion_un] at habc
  have hdeg3 : (Divisor.placeSetDegree ((Divisor.zeros hF u).support ∪
      (Divisor.zeros hF v).support ∪ (Divisor.poles hF u).support) : ℤ) ≤
      3 * (functionFieldHeight hF (u : F) : ℤ) := by omega
  linarith

/-- In genus `0` over a perfect exact constant field `k`, `u ^ n + v ^ n = 1` has no separating
solution in `Fˣ` for `n ≥ 3` not divisible by `char(k)`. -/
theorem not_exists_pow_add_pow_eq_one_of_genus_eq_zero [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 0)
    {n : ℕ} (hn : 3 ≤ n) (hnchar : (n : k) ≠ 0) :
    ¬ ∃ u v : Fˣ, (u : F) ^ n + (v : F) ^ n = 1 ∧ Algebra.IsSeparatingElement k (u : F) := by
  rintro ⟨u, v, huv, hu⟩
  have hbound := mul_functionFieldHeight_le_two_mul_genus_sub_two hF hex (by omega) hnchar huv hu
  have hpos : 1 ≤ (functionFieldHeight hF (u : F) : ℤ) := by
    exact_mod_cast (one_le_functionFieldHeight_units_iff hF u).mpr hu.transcendental
  have hnonneg : (0 : ℤ) ≤ ((n : ℤ) - 3) * (functionFieldHeight hF (u : F) : ℤ) :=
    mul_nonneg (by omega) (by omega)
  rw [hg, Nat.cast_zero] at hbound; omega

/-- In genus `1` over a perfect exact constant field `k`, `u ^ n + v ^ n = 1` has no separating
solution in `Fˣ` for `n ≥ 4` not divisible by `char(k)`. -/
theorem not_exists_pow_add_pow_eq_one_of_genus_eq_one [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1)
    {n : ℕ} (hn : 4 ≤ n) (hnchar : (n : k) ≠ 0) :
    ¬ ∃ u v : Fˣ, (u : F) ^ n + (v : F) ^ n = 1 ∧ Algebra.IsSeparatingElement k (u : F) := by
  rintro ⟨u, v, huv, hu⟩
  have hbound := mul_functionFieldHeight_le_two_mul_genus_sub_two hF hex (by omega) hnchar huv hu
  have hpos : 1 ≤ (functionFieldHeight hF (u : F) : ℤ) := by
    exact_mod_cast (one_le_functionFieldHeight_units_iff hF u).mpr hu.transcendental
  have hge1 : (1 : ℤ) ≤ ((n : ℤ) - 3) * (functionFieldHeight hF (u : F) : ℤ) := by nlinarith
  rw [hg, Nat.cast_one] at hbound; omega

end HeightAndSupport

section RatFuncAndSharpness

private theorem one_sub_X_ne_zero {k : Type*} [Field k] : (1 - RatFunc.X : RatFunc k) ≠ 0 := by
  rw [show (1 - RatFunc.X : RatFunc k) = -(RatFunc.X - RatFunc.C 1) by rw [map_one]; ring,
    neg_ne_zero]
  exact TauCeti.RatFunc.X_sub_C_ne_zero 1

private theorem inseparable_unit_sum_ratFunc_aux {k : Type*} [Field k] [PerfectField k] {n : ℕ}
    (hn2 : 2 ≤ n) {v : (RatFunc k)ˣ}
    (hv_supp : divisorSupport (IsFunctionField.ratFunc k) v =
      divisorSupport (IsFunctionField.ratFunc k)
        (Units.mk0 ((1 - RatFunc.X) ^ n) (pow_ne_zero n one_sub_X_ne_zero)))
    (huv : ((Units.mk0 (RatFunc.X ^ n) (pow_ne_zero n RatFunc.X_ne_zero) : (RatFunc k)ˣ) :
      RatFunc k) + (v : RatFunc k) = 1) :
    let hF := IsFunctionField.ratFunc k
    let u : (RatFunc k)ˣ := Units.mk0 (RatFunc.X ^ n) (pow_ne_zero n RatFunc.X_ne_zero)
    ¬ Algebra.IsSeparatingElement k (u : RatFunc k) ∧ functionFieldHeight hF (u : RatFunc k) = n ∧
      2 * (genus k (RatFunc k) : ℤ) - 2 +
        (Divisor.placeSetDegree (divisorSupport hF u ∪ divisorSupport hF v) : ℤ) = 1 ∧
      2 * (genus k (RatFunc k) : ℤ) - 2 +
        (Divisor.placeSetDegree (divisorSupport hF u ∪ divisorSupport hF v) : ℤ) <
        (functionFieldHeight hF (u : RatFunc k) : ℤ) := by
  dsimp only
  let hF := IsFunctionField.ratFunc k
  have hn : n ≠ 0 := by omega
  let u : (RatFunc k)ˣ := Units.mk0 (RatFunc.X ^ n) (pow_ne_zero n RatFunc.X_ne_zero)
  let v0 : (RatFunc k)ˣ := Units.mk0 ((1 - RatFunc.X) ^ n) (pow_ne_zero n one_sub_X_ne_zero)
  have hX : functionFieldHeight hF (RatFunc.X : RatFunc k) = 1 := by
    apply Nat.cast_injective (R := ℤ)
    let uX := Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero
    change (functionFieldHeight hF (uX : RatFunc k) : ℤ) = (1 : ℕ)
    rw [natCast_functionFieldHeight_units_eq_degree_poles, Divisor.poles_X,
      Divisor.degree_ofPoint, Place.degree_infty, Nat.cast_one]
  have hHu : functionFieldHeight hF (u : RatFunc k) = n := by
    change functionFieldHeight hF (RatFunc.X ^ n) = n; rw [functionFieldHeight_pow, hX, mul_one]
  have h1X_eq : (1 - RatFunc.X : RatFunc k) = -(RatFunc.X - RatFunc.C 1) := by rw [map_one]; ring
  let P0 : Place k (RatFunc k) := Place.adicOfIrreducible (Polynomial.irreducible_X (R := k))
  let P1 : Place k (RatFunc k) := Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (1 : k))
  let Pinf : Place k (RatFunc k) := Place.infty k
  have hne01 : P0 ≠ P1 := by
    rw [show P0 = Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (0 : k)) from
      (Place.adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mpr (by simp)]
    exact fun h ↦ zero_ne_one (Place.adicOfIrreducible_X_sub_C_injective h)
  have hne0i : P0 ≠ Pinf := Place.adicOfIrreducible_ne_infty _
  have hne1i : P1 ≠ Pinf := Place.adicOfIrreducible_ne_infty _
  have hunion : divisorSupport hF u ∪ divisorSupport hF v0 = ({P0, P1, Pinf} : Finset _) := by
    ext P
    simp only [Finset.mem_union, mem_divisorSupport_iff, u, v0, Units.val_mk0, Place.ord_pow,
      mul_ne_zero_iff, Int.natCast_ne_zero, h1X_eq, Place.ord_neg, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨_, hX⟩ | ⟨_, hX1⟩
      · exact (eq_or_ne P P0).imp id fun hP0 ↦
          Or.inr (by_contra fun hPi ↦ hX (Place.ord_X_eq_zero_of_ne hP0 hPi))
      · exact Or.inr <| (eq_or_ne P P1).imp id fun hP1 ↦
          by_contra fun hPi ↦ hX1 (Place.ord_X_sub_C_eq_zero_of_ne 1 hP1 hPi)
    · rcases h with rfl | rfl | rfl
      · exact Or.inl ⟨hn, by rw [Place.ord_adicOfIrreducible_X_self]; exact one_ne_zero⟩
      · exact Or.inr ⟨hn, by rw [Place.ord_adicOfIrreducible_X_sub_C_self]; exact one_ne_zero⟩
      · exact Or.inl
          ⟨hn, by rw [Place.ord_infty, RatFunc.intDegree_X]; exact neg_ne_zero.mpr one_ne_zero⟩
  have hsupp : Divisor.placeSetDegree (divisorSupport hF u ∪ divisorSupport hF v) = 3 := by
    rw [hv_supp, Divisor.placeSetDegree_def, hunion, Finset.sum_insert (by simp [hne01, hne0i]),
      Finset.sum_insert (by simp [hne1i]), Finset.sum_singleton]
    have hd0 : P0.degree = 1 := by simp [P0]
    have hd1 : P1.degree = 1 := Place.degree_adicOfIrreducible_X_sub_C 1
    have hdi : Pinf.degree = 1 := Place.degree_infty k; omega
  have hrhs : 2 * (genus k (RatFunc k) : ℤ) - 2 +
      (Divisor.placeSetDegree (divisorSupport hF u ∪ divisorSupport hF v) : ℤ) = 1 := by
    rw [genus_ratFunc, hsupp]; norm_num
  have hlt : 2 * (genus k (RatFunc k) : ℤ) - 2 +
      (Divisor.placeSetDegree (divisorSupport hF u ∪ divisorSupport hF v) : ℤ) <
      (functionFieldHeight hF (u : RatFunc k) : ℤ) := by rw [hrhs, hHu]; omega
  exact ⟨fun hsep ↦ not_le_of_gt hlt
    (functionFieldHeight_le_two_mul_genus_sub_two_add_placeSetDegree_union
      hF isIntegrallyClosedIn_ratFunc huv hsep), hHu, hrhs, hlt⟩

/-- **Necessity of the separating hypothesis in odd prime characteristic `p ≥ 3`**:
in `RatFunc (ZMod p)` (`g = 0`), `u = X ^ p` and `v = (1 - X) ^ p` satisfy `u + v = 1`, `H(u) = p`,
and `2g - 2 + deg(supp(u) ∪ supp(v)) = 1 < p`. -/
theorem exists_inseparable_unit_sum_ratFunc_zmod_prime (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∃ u v : (RatFunc (ZMod p))ˣ, (u : RatFunc (ZMod p)) = RatFunc.X ^ p ∧
      (v : RatFunc (ZMod p)) = (1 - RatFunc.X) ^ p ∧
      (u : RatFunc (ZMod p)) + (v : RatFunc (ZMod p)) = 1 ∧
      ¬ Algebra.IsSeparatingElement (ZMod p) (u : RatFunc (ZMod p)) ∧
      functionFieldHeight (IsFunctionField.ratFunc (ZMod p)) (u : RatFunc (ZMod p)) = p ∧
      2 * (genus (ZMod p) (RatFunc (ZMod p)) : ℤ) - 2 +
        (Divisor.placeSetDegree (divisorSupport (IsFunctionField.ratFunc (ZMod p)) u ∪
          divisorSupport (IsFunctionField.ratFunc (ZMod p)) v) : ℤ) = 1 ∧
      2 * (genus (ZMod p) (RatFunc (ZMod p)) : ℤ) - 2 +
        (Divisor.placeSetDegree (divisorSupport (IsFunctionField.ratFunc (ZMod p)) u ∪
          divisorSupport (IsFunctionField.ratFunc (ZMod p)) v) : ℤ) <
        (functionFieldHeight (IsFunctionField.ratFunc (ZMod p)) (u : RatFunc (ZMod p)) : ℤ) := by
  have : CharP (RatFunc (ZMod p)) p := CharP.of_ringHom_of_ne_zero
    (algebraMap (ZMod p) (RatFunc (ZMod p))) p (Fact.out : p.Prime).ne_zero
  let u : (RatFunc (ZMod p))ˣ := Units.mk0 (RatFunc.X ^ p) (pow_ne_zero p RatFunc.X_ne_zero)
  let v : (RatFunc (ZMod p))ˣ := Units.mk0 ((1 - RatFunc.X) ^ p) (pow_ne_zero p one_sub_X_ne_zero)
  have huv : (u : RatFunc (ZMod p)) + (v : RatFunc (ZMod p)) = 1 := by
    change (RatFunc.X : RatFunc (ZMod p)) ^ p + (1 - RatFunc.X) ^ p = 1; rw [← add_pow_char]; simp
  exact ⟨u, v, rfl, rfl, huv, inseparable_unit_sum_ratFunc_aux (by omega) rfl huv⟩

/-- **Necessity of the separating hypothesis in characteristic `2`**:
in `RatFunc (ZMod 2)` (`g = 0`), `u = X ^ 4` and `v = (1 + X) ^ 4` satisfy `u + v = 1`, `H(u) = 4`,
and `2g - 2 + deg(supp(u) ∪ supp(v)) = 1 < 4`. -/
theorem exists_inseparable_unit_sum_ratFunc_zmod_two :
    ∃ u v : (RatFunc (ZMod 2))ˣ, (u : RatFunc (ZMod 2)) = RatFunc.X ^ 4 ∧
      (v : RatFunc (ZMod 2)) = (1 + RatFunc.X) ^ 4 ∧
      (u : RatFunc (ZMod 2)) + (v : RatFunc (ZMod 2)) = 1 ∧
      ¬ Algebra.IsSeparatingElement (ZMod 2) (u : RatFunc (ZMod 2)) ∧
      functionFieldHeight (IsFunctionField.ratFunc (ZMod 2)) (u : RatFunc (ZMod 2)) = 4 ∧
      2 * (genus (ZMod 2) (RatFunc (ZMod 2)) : ℤ) - 2 +
        (Divisor.placeSetDegree (divisorSupport (IsFunctionField.ratFunc (ZMod 2)) u ∪
          divisorSupport (IsFunctionField.ratFunc (ZMod 2)) v) : ℤ) = 1 ∧
      2 * (genus (ZMod 2) (RatFunc (ZMod 2)) : ℤ) - 2 +
        (Divisor.placeSetDegree (divisorSupport (IsFunctionField.ratFunc (ZMod 2)) u ∪
          divisorSupport (IsFunctionField.ratFunc (ZMod 2)) v) : ℤ) <
        (functionFieldHeight (IsFunctionField.ratFunc (ZMod 2)) (u : RatFunc (ZMod 2)) : ℤ) := by
  have : CharP (RatFunc (ZMod 2)) 2 :=
    CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 2) (RatFunc (ZMod 2))) 2 (by decide)
  have h2 : (2 : RatFunc (ZMod 2)) = 0 := CharP.cast_eq_zero (RatFunc (ZMod 2)) 2
  have h1addX_eq : (1 + RatFunc.X : RatFunc (ZMod 2)) = 1 - RatFunc.X := by
    linear_combination RatFunc.X * h2
  let u : (RatFunc (ZMod 2))ˣ := Units.mk0 (RatFunc.X ^ 4) (pow_ne_zero 4 RatFunc.X_ne_zero)
  let v : (RatFunc (ZMod 2))ˣ :=
    Units.mk0 ((1 + RatFunc.X) ^ 4) (pow_ne_zero 4 (h1addX_eq ▸ one_sub_X_ne_zero))
  have huv : (u : RatFunc (ZMod 2)) + (v : RatFunc (ZMod 2)) = 1 := by
    change (RatFunc.X : RatFunc (ZMod 2)) ^ 4 + (1 + RatFunc.X) ^ 4 = 1
    linear_combination (RatFunc.X ^ 4 + 2 * RatFunc.X ^ 3 + 3 * RatFunc.X ^ 2 + 2 * RatFunc.X) * h2
  have hv_eq : v = Units.mk0 ((1 - RatFunc.X) ^ 4) (pow_ne_zero 4 one_sub_X_ne_zero) :=
    Units.ext (by simp [v, h1addX_eq])
  exact ⟨u, v, rfl, rfl, huv, inseparable_unit_sum_ratFunc_aux (by decide) (congrArg _ hv_eq) huv⟩

/-- For nonzero coprime polynomials `A, C ∈ k[X]`, the function-field height of `A / C` in
`RatFunc k` equals `max (deg A) (deg C)`. -/
theorem functionFieldHeight_ratFunc_div_of_isCoprime {k : Type*} [Field k] {A C : k[X]}
    (hA : A ≠ 0) (hC : C ≠ 0) (hcop : IsCoprime A C) :
    functionFieldHeight (IsFunctionField.ratFunc k)
      (algebraMap k[X] (RatFunc k) A / algebraMap k[X] (RatFunc k) C) =
      max A.natDegree C.natDegree := by
  let z : RatFunc k := algebraMap k[X] (RatFunc k) A / algebraMap k[X] (RatFunc k) C
  have hz : z ≠ 0 := div_ne_zero (RatFunc.algebraMap_ne_zero hA) (RatFunc.algebraMap_ne_zero hC)
  have hcross : z.num * C = A * z.denom := (RatFunc.num_mul_eq_mul_denom_iff hC).mpr rfl
  have hnum_deg : z.num.natDegree = A.natDegree :=
    le_antisymm (Polynomial.natDegree_le_of_dvd (RatFunc.num_div_dvd A hC) hA)
      (Polynomial.natDegree_le_of_dvd
        (hcop.dvd_of_dvd_mul_right (hcross ▸ dvd_mul_right A z.denom)) (RatFunc.num_ne_zero hz))
  have hden_deg : z.denom.natDegree = C.natDegree :=
    le_antisymm (Polynomial.natDegree_le_of_dvd (RatFunc.denom_div_dvd A C) hC)
      (Polynomial.natDegree_le_of_dvd
        (hcop.symm.dvd_of_dvd_mul_left (hcross ▸ dvd_mul_left C z.num)) z.denom_ne_zero)
  apply Nat.cast_injective (R := ℤ)
  have hdeg := natCast_functionFieldHeight_units_eq_degree_poles (IsFunctionField.ratFunc k)
    (Units.mk0 z hz)
  rwa [Divisor.degree_poles_eq_max_natDegree, Units.val_mk0, hnum_deg, hden_deg] at hdeg

end RatFuncAndSharpness

end TauCeti

namespace Polynomial

open UniqueFactorizationMonoid KaehlerDifferential

section PolynomialMasonStothers

private theorem isSeparatingElement_ratFunc_div_of_sum_eq_zero {k : Type*} [Field k]
    [PerfectField k] {A B C : k[X]} (hC : C ≠ 0) (hAC : IsCoprime A C) (hsum : A + B + C = 0)
    (hderiv : ¬ (derivative A = 0 ∧ derivative B = 0 ∧ derivative C = 0)) :
    Algebra.IsSeparatingElement k
      (algebraMap k[X] (RatFunc k) A / algebraMap k[X] (RatFunc k) C) := by
  set z : RatFunc k := algebraMap k[X] (RatFunc k) A / algebraMap k[X] (RatFunc k) C
  have hC_rf : algebraMap k[X] (RatFunc k) C ≠ 0 := RatFunc.algebraMap_ne_zero hC
  have hDz : D k (RatFunc k) z ≠ 0 := fun hDz0 ↦ by
    have hmul : algebraMap k[X] (RatFunc k) A = z * algebraMap k[X] (RatFunc k) C :=
      (div_mul_cancel₀ _ hC_rf).symm
    have hDpoly (P : k[X]) : D k (RatFunc k) (algebraMap k[X] (RatFunc k) P) =
        algebraMap k[X] (RatFunc k) (derivative P) • D k (RatFunc k) RatFunc.X := by
      rw [← RatFunc.algebraMap_X, ← aeval_X_left_apply P]
      simpa [RatFunc.algebraMap_X, Algebra.smul_def] using
        (D k (RatFunc k)).map_aeval P (RatFunc.X : RatFunc k)
    have hleib := (D k (RatFunc k)).leibniz z (algebraMap k[X] (RatFunc k) C)
    rw [← hmul, hDz0, smul_zero, add_zero, hDpoly A, hDpoly C, smul_smul] at hleib
    have heq_poly : derivative A * C = A * derivative C :=
      IsFractionRing.injective k[X] (RatFunc k) <| by
        rw [map_mul, map_mul, smul_left_injective (RatFunc k) (TauCeti.RatFunc.D_X_ne_zero k) hleib,
          div_mul_eq_mul_div, div_mul_cancel₀ _ hC_rf]
    have hzero_of_dvd {P : k[X]} (hdvd : P ∣ derivative P) : derivative P = 0 := by
      by_contra hP'0
      have hdeg : P.natDegree ≠ 0 := fun hd0 ↦
        hP'0 (by rw [eq_C_of_natDegree_eq_zero hd0, derivative_C])
      have := natDegree_le_of_dvd hdvd hP'0; have := natDegree_derivative_lt hdeg; omega
    have hA' := hzero_of_dvd (hAC.dvd_of_dvd_mul_right ⟨derivative C, heq_poly⟩)
    have hC' := hzero_of_dvd
      (hAC.symm.dvd_of_dvd_mul_left ⟨derivative A, heq_poly.symm.trans (mul_comm _ _)⟩)
    have hB_eq : B = -(A + C) := eq_neg_of_add_eq_zero_left (by linear_combination hsum)
    exact hderiv ⟨hA', by rw [hB_eq, map_neg, map_add, hA', hC', add_zero, neg_zero], hC'⟩
  refine ⟨fun halg ↦ ?_,
    (TauCeti.IsFunctionField.ratFunc k).isSeparable_adjoin_iff_D_ne_zero.mpr hDz⟩
  obtain ⟨c, hc⟩ := ((TauCeti.IsFunctionField.ratFunc k).isAlgebraic_iff_mem_range_algebraMap
    (TauCeti.IsFunctionField.ratFunc k) TauCeti.isIntegrallyClosedIn_ratFunc).mp halg
  exact hDz (hc ▸ (D k (RatFunc k)).map_algebraMap c)

/-- **Classical Polynomial Mason–Stothers Inequality over Perfect Fields** (deduced from the
global genus-`g` Mason–Stothers theorem on `RatFunc k` at `g = 0` without `[DecidableEq k]`,
complementing Mathlib's univariate Wronskian theorem `Polynomial.abc`):
for nonzero `A, B, C ∈ k[X]` over a perfect field `k` with `IsCoprime A B`, `A + B + C = 0`, and
`(A', B', C') ≠ (0, 0, 0)`, `max (deg A, deg B, deg C) ≤ deg(rad(A * B * C)) - 1` in `ℤ`. -/
theorem natDegree_max_le_natDegree_radical_sub_one {k : Type*} [Field k] [PerfectField k]
    [NormalizationMonoid k[X]] {A B C : k[X]} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hAB : IsCoprime A B) (hsum : A + B + C = 0)
    (hderiv : ¬ (derivative A = 0 ∧ derivative B = 0 ∧ derivative C = 0)) :
    (max A.natDegree (max B.natDegree C.natDegree) : ℤ) ≤
      ((radical (A * B * C)).natDegree : ℤ) - 1 := by
  have hC_eq : C = -(A + B) := eq_neg_of_add_eq_zero_right hsum
  have hBC : IsCoprime B C := by
    rw [hC_eq, IsCoprime.neg_right_iff]; simpa only [mul_one] using hAB.symm.add_mul_left_right 1
  have hCA : IsCoprime C A := by
    rw [show C = -(B + A) by rw [add_comm]; exact hC_eq, IsCoprime.neg_left_iff]
    simpa only [one_mul] using hAB.symm.add_mul_right_left 1
  let hF := TauCeti.IsFunctionField.ratFunc k
  let a : (RatFunc k)ˣ := Units.mk0 (algebraMap k[X] (RatFunc k) A) (RatFunc.algebraMap_ne_zero hA)
  let b : (RatFunc k)ˣ := Units.mk0 (algebraMap k[X] (RatFunc k) B) (RatFunc.algebraMap_ne_zero hB)
  let c : (RatFunc k)ˣ := Units.mk0 (algebraMap k[X] (RatFunc k) C) (RatFunc.algebraMap_ne_zero hC)
  have habc : (a : RatFunc k) + (b : RatFunc k) + (c : RatFunc k) = 0 := by
    change algebraMap k[X] _ A + algebraMap k[X] _ B + algebraMap k[X] _ C = 0
    rw [← map_add, ← map_add, hsum, map_zero]
  have hbac : (b : RatFunc k) + (a : RatFunc k) + (c : RatFunc k) = 0 := by linear_combination habc
  have hac_sep : Algebra.IsSeparatingElement k ((a / c : (RatFunc k)ˣ) : RatFunc k) := by
    rw [Units.val_div_eq_div_val]
    exact isSeparatingElement_ratFunc_div_of_sum_eq_zero hC hCA.symm hsum hderiv
  have hbc_sep : Algebra.IsSeparatingElement k ((b / c : (RatFunc k)ˣ) : RatFunc k) := by
    rw [Units.val_div_eq_div_val]
    exact isSeparatingElement_ratFunc_div_of_sum_eq_zero hC hBC (by linear_combination hsum)
      fun ⟨hb', ha', hc'⟩ ↦ hderiv ⟨ha', hb', hc'⟩
  let R := radical (A * B * C)
  let zR := Units.mk0 (algebraMap k[X] (RatFunc k) R) (RatFunc.algebraMap_ne_zero radical_ne_zero)
  let S := TauCeti.divisorSupport hF (a / c) ∪ TauCeti.divisorSupport hF (b / c)
  have hABC_ne : A * B * C ≠ 0 := mul_ne_zero (mul_ne_zero hA hB) hC
  have hmemZ : S.erase (TauCeti.Place.infty k) ⊆ (TauCeti.Divisor.zeros hF zR).support :=
    fun P hP ↦ by
      rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
      · exact False.elim ((Finset.mem_erase.mp hP).1 rfl)
      have hdvd_div {X₁ X₂ : k[X]} (hX₁ : X₁ ≠ 0) (hX₂ : X₂ ≠ 0)
          (hord : (TauCeti.Place.adicOfIrreducible hq).ord
            (algebraMap k[X] (RatFunc k) X₁ / algebraMap k[X] (RatFunc k) X₂) ≠ 0) :
          q ∣ X₁ ∨ q ∣ X₂ := by
        rw [(TauCeti.Place.adicOfIrreducible hq).ord_div (RatFunc.algebraMap_ne_zero hX₁)
          (RatFunc.algebraMap_ne_zero hX₂), TauCeti.Place.ord_adicOfIrreducible_algebraMap hq,
          TauCeti.Place.ord_adicOfIrreducible_algebraMap hq] at hord
        by_contra hnot; push Not at hnot
        exact hord (by rw [multiplicity_eq_zero_of_not_dvd hnot.1,
          multiplicity_eq_zero_of_not_dvd hnot.2, sub_self])
      have hqABC : q ∣ A * B * C := by
        rcases Finset.mem_union.mp (Finset.mem_erase.mp hP).2 with hPa | hPb
        · rw [TauCeti.mem_divisorSupport_iff, Units.val_div_eq_div_val] at hPa
          exact (hdvd_div hA hC hPa).elim (fun hqA ↦ (hqA.mul_right B).mul_right C)
            fun hqC ↦ dvd_mul_of_dvd_right hqC (A * B)
        · rw [TauCeti.mem_divisorSupport_iff, Units.val_div_eq_div_val] at hPb
          exact (hdvd_div hB hC hPb).elim (fun hqB ↦ (dvd_mul_of_dvd_right hqB A).mul_right C)
            fun hqC ↦ dvd_mul_of_dvd_right hqC (A * B)
      have hqR := (dvd_radical_iff_of_irreducible hq hABC_ne).mpr hqABC
      rw [TauCeti.Divisor.mem_support_zeros_iff, Units.val_mk0,
        TauCeti.Place.ord_adicOfIrreducible_algebraMap_of_squarefree hq squarefree_radical,
        ite_eq_left hqR]
      exact one_pos
  have hle_deg : (TauCeti.Divisor.placeSetDegree (S.erase (TauCeti.Place.infty k)) : ℤ) ≤
      TauCeti.Divisor.degree (TauCeti.Divisor.zeros hF zR) :=
    (Int.ofNat_le.mpr (TauCeti.Divisor.placeSetDegree_mono hmemZ)).trans
      (TauCeti.Divisor.natCast_placeSetDegree_support_le_degree
        (TauCeti.Divisor.zeros_nonneg hF zR))
  rw [TauCeti.Divisor.degree_zeros_algebraMap radical_ne_zero] at hle_deg
  have herase_le : TauCeti.Divisor.placeSetDegree (S.erase (TauCeti.Place.infty k)) ≤ R.natDegree :=
    Int.ofNat_le.mp hle_deg
  have hdegS_nat : TauCeti.Divisor.placeSetDegree S ≤ R.natDegree + 1 := by
    rw [TauCeti.Divisor.placeSetDegree_def] at herase_le ⊢
    by_cases hinf : TauCeti.Place.infty k ∈ S
    · have hsplit := Finset.add_sum_erase S (fun P ↦ P.degree) hinf
      rw [TauCeti.Place.degree_infty] at hsplit; omega
    · rw [Finset.erase_eq_of_notMem hinf] at herase_le; omega
  have hdegS_int : (TauCeti.Divisor.placeSetDegree
      (TauCeti.divisorSupport hF (a / c) ∪ TauCeti.divisorSupport hF (b / c)) : ℤ) ≤
      ((radical (A * B * C)).natDegree : ℤ) + 1 := by exact_mod_cast hdegS_nat
  have hbound1 := TauCeti.functionFieldHeight_div_le_two_mul_genus_sub_two_add_placeSetDegree
    hF TauCeti.isIntegrallyClosedIn_ratFunc habc hac_sep
  have hbound2 := TauCeti.functionFieldHeight_div_le_two_mul_genus_sub_two_add_placeSetDegree
    hF TauCeti.isIntegrallyClosedIn_ratFunc hbac hbc_sep
  rw [Finset.union_comm] at hbound2
  have hHa : TauCeti.functionFieldHeight hF ((a / c : (RatFunc k)ˣ) : RatFunc k) =
      max A.natDegree C.natDegree := by
    rw [Units.val_div_eq_div_val]
    exact TauCeti.functionFieldHeight_ratFunc_div_of_isCoprime hA hC hCA.symm
  have hHb : TauCeti.functionFieldHeight hF ((b / c : (RatFunc k)ˣ) : RatFunc k) =
      max B.natDegree C.natDegree := by
    rw [Units.val_div_eq_div_val]
    exact TauCeti.functionFieldHeight_ratFunc_div_of_isCoprime hB hC hBC
  rw [TauCeti.genus_ratFunc, hHa, Nat.cast_max] at hbound1
  rw [TauCeti.genus_ratFunc, hHb, Nat.cast_max] at hbound2; omega

/-- **Quadratic sharp witness for Polynomial Mason–Stothers over `ℚ[X]`**:
the non-linear coprime triple `A = X ^ 2`, `B = 2 X + 1`, `C = -(X + 1) ^ 2` in `ℚ[X]` satisfies
`A + B + C = 0` with nonvanishing derivatives and achieves equality `2 = 3 - 1` in
`Polynomial.natDegree_max_le_natDegree_radical_sub_one`. -/
theorem exists_quadratic_sharp_mason_stothers_rat :
    Nontrivial ℚ[X] ∧ ∃ A B C : ℚ[X], A = X ^ 2 ∧ B = 2 * X + 1 ∧ C = -(X + 1) ^ 2 ∧
      A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ IsCoprime A B ∧ IsCoprime B C ∧ IsCoprime C A ∧
      A + B + C = 0 ∧ ¬ (derivative A = 0 ∧ derivative B = 0 ∧ derivative C = 0) ∧
      2 ≤ A.natDegree ∧ (max A.natDegree (max B.natDegree C.natDegree) : ℤ) = 2 ∧
      ((radical (A * B * C)).natDegree : ℤ) - 1 = 2 := by
  refine ⟨inferInstance, X ^ 2, 2 * X + 1, -(X + 1) ^ 2, rfl, rfl, rfl, ?_⟩
  have hA_deg : (X ^ 2 : ℚ[X]).natDegree = 2 := by compute_degree!
  have hB_deg : (2 * X + 1 : ℚ[X]).natDegree = 1 := by compute_degree!
  have hC_deg : (-(X + 1) ^ 2 : ℚ[X]).natDegree = 2 := by compute_degree!
  have hX1_deg : (X + 1 : ℚ[X]).natDegree = 1 := by compute_degree!
  have ⟨hA0, hB0⟩ : (X ^ 2 : ℚ[X]) ≠ 0 ∧ (2 * X + 1 : ℚ[X]) ≠ 0 :=
    ⟨fun h ↦ by simp [h] at hA_deg, fun h ↦ by simp [h] at hB_deg⟩
  have ⟨hC0, hX10⟩ : (-(X + 1) ^ 2 : ℚ[X]) ≠ 0 ∧ (X + 1 : ℚ[X]) ≠ 0 :=
    ⟨fun h ↦ by simp [h] at hC_deg, fun h ↦ by simp [h] at hX1_deg⟩
  have hderiv : ¬ (derivative (X ^ 2 : ℚ[X]) = 0 ∧ derivative (2 * X + 1 : ℚ[X]) = 0 ∧
      derivative (-(X + 1) ^ 2 : ℚ[X]) = 0) := fun ⟨_, hB', _⟩ ↦ by
    have := congrArg (fun p : ℚ[X] ↦ p.coeff 0) hB'; simp at this
  let P3 : ℚ[X] := X * (2 * X + 1) * (X + 1)
  have hP3_ne : P3 ≠ 0 := mul_ne_zero (mul_ne_zero X_ne_zero hB0) hX10
  have hABC_ne := mul_ne_zero (mul_ne_zero hA0 hB0) hC0
  have h2X1_irr : Irreducible (2 * X + 1 : ℚ[X]) :=
    irreducible_of_degree_eq_one (by rw [degree_eq_natDegree hB0, hB_deg]; rfl)
  have hX1_irr : Irreducible (X + 1 : ℚ[X]) :=
    irreducible_of_degree_eq_one (by rw [degree_eq_natDegree hX10, hX1_deg]; rfl)
  have hcop1 : IsCoprime (X : ℚ[X]) (2 * X + 1) := ⟨-2, 1, by ring⟩
  have hcop23 : IsCoprime ((X : ℚ[X]) * (2 * X + 1)) (X + 1) :=
    IsCoprime.mul_left ⟨-1, 1, by ring⟩ ⟨-1, 2, by ring⟩
  have hP3_sqfree : Squarefree P3 := squarefree_mul_iff.mpr ⟨hcop23.isRelPrime,
    squarefree_mul_iff.mpr ⟨hcop1.isRelPrime, irreducible_X.squarefree, h2X1_irr.squarefree⟩,
    hX1_irr.squarefree⟩
  have hdvd1 : P3 ∣ radical ((X ^ 2 : ℚ[X]) * (2 * X + 1) * -(X + 1) ^ 2) :=
    (dvd_radical_iff hP3_sqfree.isRadical hABC_ne).mpr ⟨-X * (X + 1), by dsimp [P3]; ring⟩
  have hdvd2 : radical ((X ^ 2 : ℚ[X]) * (2 * X + 1) * -(X + 1) ^ 2) ∣ P3 :=
    (exists_dvd_pow_iff_radical_dvd hABC_ne).mp ⟨2, -(2 * X + 1), by dsimp [P3]; ring⟩
  have hP3_deg : P3.natDegree = 3 := by
    rw [natDegree_mul (mul_ne_zero X_ne_zero hB0) hX10, natDegree_mul X_ne_zero hB0, natDegree_X,
      hB_deg, hX1_deg]
  have hrad_deg : (radical ((X ^ 2 : ℚ[X]) * (2 * X + 1) * -(X + 1) ^ 2)).natDegree = 3 :=
    hP3_deg ▸ le_antisymm (natDegree_le_of_dvd hdvd2 hP3_ne)
      (natDegree_le_of_dvd hdvd1 radical_ne_zero)
  exact ⟨hA0, hB0, hC0, ⟨4, -(2 * X - 1), by ring⟩, ⟨-(2 * X + 3), -4, by ring⟩,
    ⟨2 * X - 1, 2 * X + 3, by ring⟩, by ring, hderiv, by omega,
    by rw [hA_deg, hB_deg, hC_deg]; decide, by rw [hrad_deg]; decide⟩

end PolynomialMasonStothers

end Polynomial
