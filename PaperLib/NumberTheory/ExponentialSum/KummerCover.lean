module

public import PaperLib.NumberTheory.ExponentialSum.ArtinSchreierField
public import PaperLib.NumberTheory.ExponentialSum.KummerCount
public import PaperLib.NumberTheory.ExponentialSum.MixedLPoly

import Mathlib.RingTheory.Trace.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Radical
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Residue
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.Kummer.Extension

/-!
# Kummer Cover of `F(X)` for $X^{c_1 - c_2}(X^2 + 1)^{c_2}$ and Local Fibre Trace Sums

Building on `PaperLib.NumberTheory.ExponentialSum.KummerCount`, this module constructs
the geometric Kummer cover of $F(X)$ over an arbitrary finite field $F$ needed for sharp mixed
multiplicative-additive rational character sum bounds:

1. **Kummer cover `AdjoinRoot (X ^ d - C u)` with exact constant field $F$**:
   for $u = X^{c_1 - c_2} (X^2 + 1)^{c_2} \in F(X)$ with $d \mid |F| - 1$ and
   $\gcd(d, c_1, c_2) = 1$, proves irreducibility of $X^d - u$ over $F(X)$ and
   `IsIntegrallyClosedIn F K` via `TauCeti.exists_pow_finrank_eq_algebraMap` and unramifiedness of
   constant extensions.
2. **Local place-trace & residue-norm identities and Kummer fibre trace sums**:
   computes `placeFieldTraceEval P_q (u * X + v * X⁻¹)` (via the reciprocal polynomial for
   `X⁻¹`), the residue-field norm of $u$ at $P_q$, and decomposes the fibre trace sum over all
   good places $Q$ of $K$ into the untwisted sum plus $\sum_{j=1}^{d-1} \mathrm{monicTraceSum}$ of
   `ratMixedWeight (ψ₁ ^ j) (ψ₂ ^ j)`.

## Main declarations

- `ExponentialSum.ratFuncKummerElement`, `ExponentialSum.irreducible_X_pow_sub_C_ratFuncKummer`,
  `ExponentialSum.isIntegrallyClosedIn_adjoinRoot_ratFuncKummer`
- `ExponentialSum.placeFieldTraceEval_linear_inv_adicOfIrreducible`
- `ExponentialSum.ratFuncBadPlaces`, `ExponentialSum.kummer_good_finite_place_trace_sum`
-/

@[expose] public section

open Polynomial Finset TauCeti
open scoped BigOperators IntermediateField PowerSeries

namespace ExponentialSum

/-! ### 1. Kummer cover of `F(X)` for `X ^ (c₁ - c₂) * (X ^ 2 + 1) ^ c₂` -/

section RatFuncKummerElement

/-- The rational function $u_{c_1, c_2} = X^{c_1 - c_2} (X^2 + 1)^{c_2} \in F(X)$ whose residue
norm at a good finite place $P_q$ is $((-1)^{\deg q} q(0))^{c_1 - c_2} \cdot
\mathrm{evalXSqAddOneNorm}(q)^{c_2}$. -/
noncomputable def ratFuncKummerElement (F : Type*) [Field F] (c₁ c₂ : ℕ) : RatFunc F :=
  (RatFunc.X : RatFunc F) ^ ((c₁ : ℤ) - (c₂ : ℤ)) *
    (algebraMap F[X] (RatFunc F) (X ^ 2 + 1 : F[X])) ^ c₂

lemma ratFuncKummerElement_def {F : Type*} [Field F] (c₁ c₂ : ℕ) :
    ratFuncKummerElement F c₁ c₂ =
      (RatFunc.X : RatFunc F) ^ ((c₁ : ℤ) - (c₂ : ℤ)) *
        (algebraMap F[X] (RatFunc F) (X ^ 2 + 1 : F[X])) ^ c₂ := rfl

lemma ratFuncKummerElement_ne_zero {F : Type*} [Field F] (c₁ c₂ : ℕ) :
    ratFuncKummerElement F c₁ c₂ ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ RatFunc.X_ne_zero)
    (pow_ne_zero _ (RatFunc.algebraMap_ne_zero monic_X_sq_add_one.ne_zero))

end RatFuncKummerElement

section KummerCover

variable {F : Type*} [Field F] [Fintype F]

private lemma exists_place_ord_not_dvd {d c₁ c₂ ℓ : ℕ}
    (hd : d ∣ Fintype.card F - 1) (hgcd : Nat.gcd d (Nat.gcd c₁ c₂) = 1)
    (hℓ : ℓ.Prime) (hℓd : ℓ ∣ d) :
    ∃ P : Place F (RatFunc F), ¬ (ℓ : ℤ) ∣ P.ord (ratFuncKummerElement F c₁ c₂) := by
  have hX_ne : (RatFunc.X : RatFunc F) ≠ 0 := RatFunc.X_ne_zero
  have hX2_ne : algebraMap F[X] (RatFunc F) (X ^ 2 + 1 : F[X]) ≠ 0 :=
    RatFunc.algebraMap_ne_zero monic_X_sq_add_one.ne_zero
  by_contra hall; push Not at hall
  set P₀ := Place.adicOfIrreducible (irreducible_X (R := F))
  have h0_ord : P₀.ord (ratFuncKummerElement F c₁ c₂) = (c₁ : ℤ) - (c₂ : ℤ) := by
    rw [ratFuncKummerElement_def, P₀.ord_mul (zpow_ne_zero _ hX_ne) (pow_ne_zero _ hX2_ne),
      P₀.ord_zpow, P₀.ord_pow, Place.ord_adicOfIrreducible_X_self,
      Place.ord_adicOfIrreducible_algebraMap irreducible_X]
    have hnd : ¬ (X : F[X]) ∣ (X ^ 2 + 1 : F[X]) := fun hdvd ↦ by
      have := congrArg (eval 0) (dvd_iff_exists_eq_mul_left.mp hdvd).choose_spec
      simp at this
    rw [multiplicity_eq_zero_of_not_dvd hnd]; simp
  have hℓ_sub : (ℓ : ℤ) ∣ (c₁ : ℤ) - (c₂ : ℤ) := h0_ord ▸ hall P₀
  have hnu : ¬ IsUnit (X ^ 2 + 1 : F[X]) := by
    rw [isUnit_iff_degree_eq_zero, degree_X_sq_add_one]; decide
  obtain ⟨q, hqi, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hnu monic_X_sq_add_one.ne_zero
  have hnqX : ¬ Associated q (X : F[X]) := fun hass ↦ by
    have hdvdX : (X : F[X]) ∣ (X ^ 2 + 1 : F[X]) := hass.dvd_iff_dvd_left.mp hqd
    have := congrArg (eval 0) (dvd_iff_exists_eq_mul_left.mp hdvdX).choose_spec
    simp at this
  set Pq := Place.adicOfIrreducible hqi
  have hq_ord : Pq.ord (ratFuncKummerElement F c₁ c₂) =
      (c₂ : ℤ) * (multiplicity q (X ^ 2 + 1 : F[X]) : ℤ) := by
    rw [ratFuncKummerElement_def, Pq.ord_mul (zpow_ne_zero _ hX_ne) (pow_ne_zero _ hX2_ne),
      Pq.ord_zpow, Pq.ord_pow, Place.ord_adicOfIrreducible_X_of_not_associated hqi hnqX,
      mul_zero, zero_add, Place.ord_adicOfIrreducible_algebraMap hqi]
  have hℓ_c2m : (ℓ : ℤ) ∣ (c₂ : ℤ) * (multiplicity q (X ^ 2 + 1 : F[X]) : ℤ) :=
    hq_ord ▸ hall Pq
  have hmult_pos : 0 < multiplicity q (X ^ 2 + 1 : F[X]) :=
    (FiniteMultiplicity.of_not_isUnit hqi.not_isUnit
      monic_X_sq_add_one.ne_zero).le_multiplicity_of_pow_dvd
        (by simpa using hqd : q ^ 1 ∣ X ^ 2 + 1)
  have hmult_le : multiplicity q (X ^ 2 + 1 : F[X]) ≤ 2 := by
    have hdeg := natDegree_le_of_dvd (pow_multiplicity_dvd q (X ^ 2 + 1 : F[X]))
      monic_X_sq_add_one.ne_zero
    rw [natDegree_pow, natDegree_X_sq_add_one] at hdeg
    have hqp : 1 ≤ q.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hqi)
    nlinarith
  have hℓ_c2 : ℓ ∣ c₂ := by
    have hnat : ℓ ∣ c₂ * multiplicity q (X ^ 2 + 1 : F[X]) := by exact_mod_cast hℓ_c2m
    rcases hℓ.dvd_mul.mp hnat with hc2 | hm
    · exact hc2
    · have hm2 : multiplicity q (X ^ 2 + 1 : F[X]) = 2 := by
        have := Nat.le_of_dvd hmult_pos hm; have := hℓ.two_le; omega
      have hℓ2 : ℓ = 2 := by
        have := Nat.le_of_dvd (by omega) (hm2 ▸ hm); have := hℓ.two_le; omega
      exfalso
      have h2q : 2 ∣ Fintype.card F - 1 := hℓ2 ▸ hℓd.trans hd
      have hchar2 : ringChar F = 2 := by
        by_contra hc2
        have h2ne : (2 : F) ≠ 0 := fun h0 ↦ hc2 <|
          (Nat.prime_dvd_prime_iff_eq (CharP.char_is_prime F (ringChar F)) Nat.prime_two).mp
            ((ringChar.spec F 2).mp (by simpa using h0))
        have hsqf : Squarefree (X ^ 2 + 1 : F[X]) := by
          have hsep : (X ^ 2 + 1 : F[X]).Separable := by
            rw [show (X ^ 2 + 1 : F[X]) = X ^ 2 - C (-1 : F) by simp]
            exact separable_X_pow_sub_C (-1 : F) (by simpa using h2ne) (neg_ne_zero.mpr one_ne_zero)
          exact hsep.squarefree
        have hq2 : q * q ∣ (X ^ 2 + 1 : F[X]) := by
          have h := pow_multiplicity_dvd q (X ^ 2 + 1 : F[X])
          rwa [hm2, sq] at h
        exact hqi.not_isUnit (hsqf q hq2)
      have _ : CharP F 2 := hchar2 ▸ ringChar.charP F
      exact natCast_ne_zero_of_dvd_card_sub_one h2q (by simpa using CharP.cast_eq_zero F 2)
  have hℓ_c1 : ℓ ∣ c₁ := by
    have : (ℓ : ℤ) ∣ (c₁ : ℤ) := by
      have := dvd_add hℓ_sub (by exact_mod_cast hℓ_c2 : (ℓ : ℤ) ∣ (c₂ : ℤ))
      rwa [sub_add_cancel] at this
    exact_mod_cast this
  exact hℓ.not_dvd_one (hgcd ▸ Nat.dvd_gcd hℓd (Nat.dvd_gcd hℓ_c1 hℓ_c2))

/-- **Irreducibility of $X^d - X^{c_1 - c_2}(X^2 + 1)^{c_2}$ over $F(X)$** when
$d \mid |F| - 1$ and $\gcd(d, c_1, c_2) = 1$. -/
theorem irreducible_X_pow_sub_C_ratFuncKummer {d c₁ c₂ : ℕ}
    (hd_pos : 0 < d) (hd : d ∣ Fintype.card F - 1) (hgcd : Nat.gcd d (Nat.gcd c₁ c₂) = 1) :
    Irreducible (X ^ d - C (ratFuncKummerElement F c₁ c₂) : (RatFunc F)[X]) := by
  have _ : NeZero d := ⟨hd_pos.ne'⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_dvd_card_sub_one (F := F) hd_pos hd
  have hζ_rf : IsPrimitiveRoot (algebraMap F (RatFunc F) ζ) d :=
    hζ.map_of_injective (algebraMap F (RatFunc F)).injective
  refine TauCeti.X_pow_sub_C_irreducible_of_isPrimitiveRoot hζ_rf fun ℓ hℓ hℓd c hc ↦ ?_
  obtain ⟨P, hP⟩ := exists_place_ord_not_dvd (F := F) hd hgcd hℓ hℓd
  have hord : P.ord (ratFuncKummerElement F c₁ c₂) = (ℓ : ℤ) * P.ord c := by
    rw [← hc, P.ord_pow]
  exact hP ⟨P.ord c, hord⟩

/-- **Exact constant field of the Kummer cover** $K = F(X)[Y]/(Y^d - X^{c_1 - c_2}(X^2 + 1)^{c_2})$:
$F$ is algebraically closed in $K$ (`TauCeti.IsIntegrallyClosedIn F K`). -/
theorem isIntegrallyClosedIn_adjoinRoot_ratFuncKummer {d c₁ c₂ : ℕ}
    (hd_pos : 0 < d) (hd : d ∣ Fintype.card F - 1) (hgcd : Nat.gcd d (Nat.gcd c₁ c₂) = 1)
    [Fact (Irreducible (X ^ d - C (ratFuncKummerElement F c₁ c₂) : (RatFunc F)[X]))] :
    IsIntegrallyClosedIn F
      (AdjoinRoot (X ^ d - C (ratFuncKummerElement F c₁ c₂) : (RatFunc F)[X])) := by
  set u := ratFuncKummerElement F c₁ c₂
  let K := AdjoinRoot (X ^ d - C u : (RatFunc F)[X])
  set y : K := AdjoinRoot.root (X ^ d - C u : (RatFunc F)[X])
  have _ : NeZero d := ⟨hd_pos.ne'⟩
  have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  have hmon : (X ^ d - C u : (RatFunc F)[X]).Monic := monic_X_pow_sub_C u hd_pos.ne'
  have hy_pow : y ^ d = algebraMap (RatFunc F) K u := by
    have h0 := AdjoinRoot.eval₂_root (X ^ d - C u : (RatFunc F)[X])
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h0
    exact sub_eq_zero.mp h0
  have hgen : (RatFunc F)⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  let _ : FiniteDimensional (RatFunc F) K := (AdjoinRoot.powerBasis hmon.ne_zero).finite
  have hfin : Module.finrank (RatFunc F) K = d := by
    rw [(AdjoinRoot.powerBasis hmon.ne_zero).finrank, AdjoinRoot.powerBasis_dim hmon.ne_zero,
      natDegree_X_pow_sub_C]
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_dvd_card_sub_one (F := F) hd_pos hd
  refine isIntegrallyClosedIn_iff_forall_isAlgebraic.mpr fun c hc ↦ ?_
  let k' := F⟮c⟯
  let E := constantCompositum (RatFunc F) k' K
  let _ : FiniteDimensional F k' := IntermediateField.adjoin.finiteDimensional hc.isIntegral
  have _ : Finite k' := Module.finite_of_finite F
  let _ : Algebra.IsSeparable F k' := inferInstance
  let _ : Algebra k' E := constantCompositumAlgebra (RatFunc F) k' K
  have _ : IsScalarTower F k' E := isScalarTower_base_constantCompositum F (RatFunc F) k' K
  have _ : IsScalarTower k' E K := isScalarTower_constantCompositum (RatFunc F) k' K
  have hcomp : constantCompositum (RatFunc F) k' E = ⊤ :=
    (constantCompositum_eq_top_iff (RatFunc F) k' K E).mpr rfl
  let _ : FiniteDimensional (RatFunc F) E :=
    finiteDimensional_of_constantCompositum_eq_top (k := F) hcomp
  let _ : FiniteDimensional E K := FiniteDimensional.right (RatFunc F) E K
  have hK_gen : E⟮y⟯ = ⊤ := by
    refine top_unique fun z _ ↦ ?_
    have hz : z ∈ (RatFunc F)⟮y⟯ := by rw [hgen]; trivial
    exact (IntermediateField.adjoin_le_iff.mpr fun w hw ↦ by
      simp only [Set.mem_singleton_iff] at hw; subst hw
      exact IntermediateField.mem_adjoin_simple_self E y :
        (RatFunc F)⟮y⟯ ≤ (E⟮y⟯).restrictScalars _) hz
  have hζE : IsPrimitiveRoot (algebraMap (RatFunc F) E (algebraMap F (RatFunc F) ζ)) d :=
    (hζ.map_of_injective (algebraMap F (RatFunc F)).injective).map_of_injective
      (algebraMap (RatFunc F) E).injective
  have hy_powE : y ^ d = algebraMap E K (algebraMap (RatFunc F) E u) := by
    rw [hy_pow, ← IsScalarTower.algebraMap_apply (RatFunc F) E K]
  obtain ⟨w, _, hw_pow⟩ := TauCeti.exists_pow_finrank_eq_algebraMap hζE hy_powE hK_gen
  set m := Module.finrank E K
  set r := Module.finrank (RatFunc F) E
  have hrm : r * m = d := (Module.finrank_mul_finrank (RatFunc F) E K).trans hfin
  have hdiv : d / m = r := by rw [← hrm, Nat.mul_div_cancel _ Module.finrank_pos]
  rw [hdiv] at hw_pow
  have hr1 : r = 1 := by
    by_contra hrne1
    obtain ⟨ℓ, hℓ, hℓr⟩ := Nat.exists_prime_and_dvd hrne1
    have hℓd : ℓ ∣ d := hℓr.trans ⟨m, hrm.symm⟩
    obtain ⟨P, hP⟩ := exists_place_ord_not_dvd (F := F) hd hgcd hℓ hℓd
    have hE_F : IsFunctionField F E := hF.finite_extension
    obtain ⟨Q_F, hQF⟩ :=
      Place.restrict_surjective_of_finiteDimensional (k' := F) (F' := E) hF hE_F P
    let Q : Place k' E := Place.constantsEquiv F k' E Q_F
    have he1_Q : Q.ramificationIdx (RatFunc F) = 1 :=
      Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := F) hcomp Q
    have he1 : Q_F.ramificationIdx (RatFunc F) = 1 := by
      simpa only [Q, Place.ramificationIdx_def, Place.valuation_constantsEquiv] using he1_Q
    have hord_eq : Q_F.ord (algebraMap (RatFunc F) E u) = P.ord u := by
      have h := Place.ord_algebraMap_restrict (k := F) (k' := F) (F := RatFunc F) (F' := E) Q_F u
      change Q_F.restrict F (RatFunc F) = P at hQF
      rwa [he1, hQF, Nat.cast_one, one_mul] at h
    have hord_pow : P.ord u = (r : ℤ) * Q_F.ord w := by rw [← hord_eq, ← hw_pow, Q_F.ord_pow]
    exact hP (dvd_trans (by exact_mod_cast hℓr) ⟨Q_F.ord w, hord_pow⟩)
  have hE_bot : E = ⊥ := IntermediateField.finrank_eq_one_iff.mp hr1
  have hcE : c ∈ E := algebraMap_mem_constantCompositum (RatFunc F) k' K
    ⟨c, IntermediateField.mem_adjoin_simple_self F c⟩
  rw [hE_bot, IntermediateField.mem_bot] at hcE
  obtain ⟨f, hf⟩ := hcE
  have hf_int : IsIntegral F f := isIntegral_algebraMap_iff.mp (hf ▸ hc.isIntegral)
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hf_int
  exact ⟨a, by rw [IsScalarTower.algebraMap_apply F (RatFunc F) K, ha, hf]⟩

end KummerCover

/-! ### 3. Local trace/norm formulas and Kummer fibre trace-sum decomposition -/

section LocalFibreHelpers

variable {F : Type*} [Field F]

private lemma algebraMap_mem_integers_adicOfIrreducible {q : F[X]} (hq : Irreducible q)
    (r : F[X]) : algebraMap F[X] (RatFunc F) r ∈ (Place.adicOfIrreducible hq).integers := by
  rw [Place.mem_integers_iff_ord_nonneg, Place.ord_adicOfIrreducible_algebraMap hq]
  exact Nat.cast_nonneg _

private lemma X_inv_mem_integers_adicOfIrreducible {q : F[X]} (hq : Irreducible q)
    (hq0 : q.coeff 0 ≠ 0) : (RatFunc.X⁻¹ : RatFunc F) ∈ (Place.adicOfIrreducible hq).integers := by
  rw [Place.mem_integers_iff_ord_nonneg, Place.ord_inv]
  have hnqX : ¬ Associated q (X : F[X]) := fun hass ↦ hq0 <| by
    obtain ⟨g, rfl⟩ := hass.dvd_iff_dvd_left.mp dvd_rfl; simp
  rw [Place.ord_adicOfIrreducible_X_of_not_associated hq hnqX, neg_zero]

private lemma trace_adjoinRoot_root_inv {q : F[X]} (hqi : Irreducible q)
    (hq0 : q.coeff 0 ≠ 0) :
    have _ : Fact (Irreducible q) := ⟨hqi⟩
    Algebra.trace F (AdjoinRoot q) (AdjoinRoot.root q)⁻¹ = -(q.coeff 1) * (q.coeff 0)⁻¹ := by
  have _ : Fact (Irreducible q) := ⟨hqi⟩
  let _ : FiniteDimensional F (AdjoinRoot q) := (AdjoinRoot.powerBasis hqi.ne_zero).finite
  set α : AdjoinRoot q := AdjoinRoot.root q
  have hα0 : α ≠ 0 := fun h0 ↦ by
    have hq_eval : eval₂ (algebraMap F (AdjoinRoot q)) α q = 0 := AdjoinRoot.eval₂_root q
    rw [h0, eval₂_at_zero] at hq_eval
    exact hq0 ((algebraMap F (AdjoinRoot q)).injective (hq_eval.trans (map_zero _).symm))
  have htr : q.trailingCoeff = q.coeff 0 := by
    rw [trailingCoeff, natTrailingDegree_eq_zero.mpr (Or.inr hq0)]
  have hrev_deg : q.reverse.natDegree = q.natDegree := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr hq0), Nat.sub_zero]
  set qrev : F[X] := C (q.coeff 0)⁻¹ * q.reverse
  have hqrev_deg : qrev.natDegree = q.natDegree := by
    rw [natDegree_C_mul (inv_ne_zero hq0), hrev_deg]
  have hqrev_mon : qrev.Monic := by
    rw [Polynomial.Monic, leadingCoeff, hqrev_deg, coeff_C_mul,
      ← hrev_deg, ← leadingCoeff, reverse_leadingCoeff, htr, inv_mul_cancel₀ hq0]
  have hqrev_eval : aeval α⁻¹ qrev = 0 := by
    let _ : Invertible α := invertibleOfNonzero hα0
    rw [aeval_def, eval₂_mul, eval₂_C,
      show α⁻¹ = ⅟α from (invOf_eq_inv α).symm,
      (eval₂_reverse_eq_zero_iff (algebraMap F (AdjoinRoot q)) α q).mpr (AdjoinRoot.eval₂_root q),
      mul_zero]
  have htop : F⟮α⁻¹⟯ = ⊤ := by
    refine top_unique fun z _ ↦ ?_
    have hz : z ∈ F⟮α⟯ := by rw [IntermediateField.adjoin_root_eq_top q]; trivial
    exact (IntermediateField.adjoin_le_iff.mpr fun w hw ↦ by
      simp only [Set.mem_singleton_iff] at hw; subst hw
      have hmem : α⁻¹ ∈ F⟮α⁻¹⟯ := IntermediateField.mem_adjoin_simple_self F α⁻¹
      have hinv : (α⁻¹)⁻¹ ∈ F⟮α⁻¹⟯ := inv_mem hmem
      rwa [inv_inv] at hinv) hz
  have hint : IsIntegral F α⁻¹ := Algebra.IsIntegral.isIntegral α⁻¹
  have hdeg_min : (minpoly F α⁻¹).natDegree = q.natDegree := by
    have h1 := IntermediateField.adjoin.finrank hint
    rw [htop, IntermediateField.finrank_top'] at h1
    have h2 := (AdjoinRoot.powerBasis hqi.ne_zero).finrank
    rw [AdjoinRoot.powerBasis_dim hqi.ne_zero] at h2; omega
  have hmin_eq : minpoly F α⁻¹ = qrev := by
    obtain ⟨g, hg⟩ := minpoly.dvd F α⁻¹ hqrev_eval
    have hg0 : g ≠ 0 := fun h0 ↦ hqrev_mon.ne_zero (by rw [hg, h0, mul_zero])
    have hgdeg : g.natDegree = 0 := by
      have := congrArg natDegree hg
      rw [natDegree_mul (minpoly.ne_zero hint) hg0, hqrev_deg, hdeg_min] at this; omega
    have hgmon : g.Monic := by
      have hlc : qrev.leadingCoeff = (minpoly F α⁻¹ * g).leadingCoeff := congrArg leadingCoeff hg
      rw [hqrev_mon.leadingCoeff, leadingCoeff_mul, (minpoly.monic hint).leadingCoeff, one_mul]
        at hlc
      exact hlc.symm
    rw [hg, eq_one_of_monic_natDegree_zero hgmon hgdeg, mul_one]
  let pb := IntermediateField.adjoin.powerBasis hint
  have htr_eq : Algebra.trace F (AdjoinRoot q) α⁻¹ = Algebra.trace F F⟮α⁻¹⟯ pb.gen := by
    have h1 := trace_eq_trace_adjoin F α⁻¹
    have hfr1 : Module.finrank F⟮α⁻¹⟯ (AdjoinRoot q) = 1 := by
      have hm := Module.finrank_mul_finrank F F⟮α⁻¹⟯ (AdjoinRoot q)
      have hfrF : Module.finrank F F⟮α⁻¹⟯ = Module.finrank F (AdjoinRoot q) := by
        rw [htop, IntermediateField.finrank_top']
      rw [hfrF] at hm
      exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (hm.trans (mul_one _).symm)
    rw [hfr1, one_smul] at h1; exact h1
  have hpb := pb.trace_gen_eq_nextCoeff_minpoly
  have hmin_pb : minpoly F pb.gen = minpoly F α⁻¹ :=
    (minpoly.algHom_eq F⟮α⁻¹⟯.val F⟮α⁻¹⟯.val.injective pb.gen).symm
  have hqpos : 0 < q.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hqi)
  dsimp only
  rw [htr_eq, hpb, hmin_pb, hmin_eq, nextCoeff_of_natDegree_pos (hqrev_deg ▸ hqpos), hqrev_deg,
    coeff_C_mul, coeff_reverse, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hqpos]; ring

/-- **Local place-trace formula at a finite place $P_q$ ($q(0) \ne 0$)**:
$\mathrm{Tr}_{F_{P_q} / F}((u X + v X^{-1})(P_q)) = u \cdot (-q.\mathrm{nextCoeff}) +
v \cdot (-q.\mathrm{coeff}\ 1 \cdot (q.\mathrm{coeff}\ 0)^{-1})$. -/
theorem placeFieldTraceEval_linear_inv_adicOfIrreducible {q : F[X]} (hqm : q.Monic)
    (hqi : Irreducible q) (hq0 : q.coeff 0 ≠ 0) (u v : F) :
    placeFieldTraceEval (Place.adicOfIrreducible hqi)
        (RatFunc.C u * RatFunc.X + RatFunc.C v * RatFunc.X⁻¹) =
      u * (-q.nextCoeff) + v * (-(q.coeff 1) * (q.coeff 0)⁻¹) := by
  set P := Place.adicOfIrreducible hqi
  have hX_mem : (RatFunc.X : RatFunc F) ∈ P.integers :=
    algebraMap_mem_integers_adicOfIrreducible hqi X
  have hXi_mem : (RatFunc.X⁻¹ : RatFunc F) ∈ P.integers :=
    X_inv_mem_integers_adicOfIrreducible hqi hq0
  have hsum_mem : (RatFunc.C u * RatFunc.X + RatFunc.C v * RatFunc.X⁻¹ : RatFunc F) ∈ P.integers :=
    add_mem (mul_mem (P.algebraMap_mem_integers u) hX_mem)
      (mul_mem (P.algebraMap_mem_integers v) hXi_mem)
  have hadd : placeFieldTraceEval P (RatFunc.C u * RatFunc.X + RatFunc.C v * RatFunc.X⁻¹) =
      u * placeFieldTraceEval P RatFunc.X + v * placeFieldTraceEval P RatFunc.X⁻¹ := by
    rw [placeFieldTraceEval_of_mem_integers hsum_mem,
      ← placeFieldTraceEval_smul P u RatFunc.X, ← placeFieldTraceEval_smul P v RatFunc.X⁻¹,
      placeFieldTraceEval_of_mem_integers (mul_mem (P.algebraMap_mem_integers u) hX_mem),
      placeFieldTraceEval_of_mem_integers (mul_mem (P.algebraMap_mem_integers v) hXi_mem),
      ← map_add, ← map_add]; rfl
  rw [hadd]
  have htrX : placeFieldTraceEval P RatFunc.X = -q.nextCoeff := by
    rw [placeFieldTraceEval_of_mem_integers hX_mem]
    revert hX_mem
    rw [show P = Place.adicOfIrreducible hqi from rfl, Place.adicOfIrreducible_def hqi]
    intro hX_mem
    set P' := Place.ofPrime F (RatFunc F) (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hqi)
    rw [show IsLocalRing.residue P'.integers ⟨RatFunc.X, hX_mem⟩ =
        algebraMap F[X] P'.ResidueField X by rw [Place.algebraMap_residueField]; congr 1,
      ← Place.quotientAlgEquivResidueFieldOfPrime_mk, Algebra.trace_eq_of_algEquiv,
      ← Ideal.quotientEquivAlgOfEq_mk F
        (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hqi).symm,
      Algebra.trace_eq_of_algEquiv]
    change Algebra.trace F (AdjoinRoot q) (AdjoinRoot.root q) = -q.nextCoeff
    have _ : Fact (Irreducible q) := ⟨hqi⟩
    have hpb := (AdjoinRoot.powerBasis hqi.ne_zero).trace_gen_eq_nextCoeff_minpoly
    change Algebra.trace F (AdjoinRoot q) (AdjoinRoot.root q) =
      -(minpoly F (AdjoinRoot.root q)).nextCoeff at hpb
    have hm : minpoly F (AdjoinRoot.root q) = q :=
      (minpoly.eq_of_irreducible_of_monic hqi
        (by rw [aeval_def]; exact AdjoinRoot.eval₂_root q) hqm).symm
    rw [hpb, hm]
  have htrXi : placeFieldTraceEval P RatFunc.X⁻¹ = -(q.coeff 1) * (q.coeff 0)⁻¹ := by
    rw [placeFieldTraceEval_of_mem_integers hXi_mem]
    have hres_inv : IsLocalRing.residue P.integers ⟨RatFunc.X⁻¹, hXi_mem⟩ =
        (IsLocalRing.residue P.integers ⟨RatFunc.X, hX_mem⟩)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left; rw [← map_mul]
      have hmul1 : (⟨RatFunc.X⁻¹, hXi_mem⟩ : P.integers) * ⟨RatFunc.X, hX_mem⟩ = 1 :=
        Subtype.ext (inv_mul_cancel₀ (RatFunc.X_ne_zero (K := F)))
      rw [hmul1, map_one]
    rw [hres_inv]; clear hres_inv hXi_mem hsum_mem hadd htrX
    revert hX_mem
    rw [show P = Place.adicOfIrreducible hqi from rfl, Place.adicOfIrreducible_def hqi]
    intro hX_mem
    set P' := Place.ofPrime F (RatFunc F) (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hqi)
    have _ : Fact (Irreducible q) := ⟨hqi⟩
    let e : AdjoinRoot q ≃ₐ[F] P'.ResidueField :=
      (Ideal.quotientEquivAlgOfEq F
        (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hqi).symm).trans
        (Place.quotientAlgEquivResidueFieldOfPrime F (RatFunc F)
          (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hqi))
    have he_root : e (AdjoinRoot.root q) = IsLocalRing.residue P'.integers ⟨RatFunc.X, hX_mem⟩ := by
      change Place.quotientAlgEquivResidueFieldOfPrime F (RatFunc F)
          (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hqi)
          (Ideal.quotientEquivAlgOfEq F
            (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hqi).symm
            (Ideal.Quotient.mk (Ideal.span {q}) X)) = _
      rw [Ideal.quotientEquivAlgOfEq_mk, Place.quotientAlgEquivResidueFieldOfPrime_mk,
        Place.algebraMap_residueField]; congr 1
    rw [← he_root, ← map_inv₀, Algebra.trace_eq_of_algEquiv]
    exact trace_adjoinRoot_root_inv hqi hq0
  rw [htrX, htrXi]

private lemma norm_residue_X_adicOfIrreducible {q : F[X]} (hqm : q.Monic) (hqi : Irreducible q)
    (hmem : (RatFunc.X : RatFunc F) ∈ (Place.adicOfIrreducible hqi).integers) :
    Algebra.norm F (IsLocalRing.residue (Place.adicOfIrreducible hqi).integers ⟨_, hmem⟩) =
      (-1 : F) ^ q.natDegree * q.coeff 0 := by
  revert hmem; rw [Place.adicOfIrreducible_def hqi]; intro hmem
  set P := Place.ofPrime F (RatFunc F) (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hqi)
  rw [show IsLocalRing.residue P.integers ⟨_, hmem⟩ = algebraMap F[X] P.ResidueField X by
      rw [Place.algebraMap_residueField]; congr 1,
    ← Place.quotientAlgEquivResidueFieldOfPrime_mk, Algebra.norm_eq_of_algEquiv,
    ← Ideal.quotientEquivAlgOfEq_mk F
      (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hqi).symm,
    Algebra.norm_eq_of_algEquiv]
  change Algebra.norm F (AdjoinRoot.mk q X) = (-1 : F) ^ q.natDegree * q.coeff 0
  have _ : Fact (Irreducible q) := ⟨hqi⟩
  have hfr : Module.finrank F (AdjoinRoot q) = q.natDegree := by
    rw [(AdjoinRoot.powerBasis hqi.ne_zero).finrank, AdjoinRoot.powerBasis_dim hqi.ne_zero]
  rw [show AdjoinRoot.mk q X =
        algebraMap F (AdjoinRoot q) (-1) * (AdjoinRoot.of q 0 - AdjoinRoot.root q) by
      rw [AdjoinRoot.mk_X, map_zero, zero_sub, map_neg, map_one]; ring,
    map_mul, Algebra.norm_algebraMap, hfr, AdjoinRoot.norm_algebraMap_sub_root hqm 0,
    coeff_zero_eq_eval_zero]

private lemma norm_residue_ratFuncKummerElement {q : F[X]} (hqm : q.Monic) (hqi : Irreducible q)
    (hq0 : q.coeff 0 ≠ 0) (c₁ c₂ : ℕ)
    (hmem : ratFuncKummerElement F c₁ c₂ ∈ (Place.adicOfIrreducible hqi).integers) :
    Algebra.norm F (IsLocalRing.residue (Place.adicOfIrreducible hqi).integers ⟨_, hmem⟩) =
      ((-1 : F) ^ q.natDegree * q.coeff 0) ^ ((c₁ : ℤ) - (c₂ : ℤ)) *
        (evalXSqAddOneNorm q) ^ c₂ := by
  set P := Place.adicOfIrreducible hqi
  have hX_mem : (RatFunc.X : RatFunc F) ∈ P.integers :=
    algebraMap_mem_integers_adicOfIrreducible hqi X
  have hXi_mem : (RatFunc.X⁻¹ : RatFunc F) ∈ P.integers :=
    X_inv_mem_integers_adicOfIrreducible hqi hq0
  have hX2_mem : algebraMap F[X] (RatFunc F) (X ^ 2 + 1 : F[X]) ∈ P.integers :=
    algebraMap_mem_integers_adicOfIrreducible hqi (X ^ 2 + 1)
  have _ : FiniteDimensional F P.ResidueField :=
    P.finiteDimensional_residueField (IsFunctionField.ratFunc F)
  have hresX_ne : IsLocalRing.residue P.integers ⟨RatFunc.X, hX_mem⟩ ≠ 0 := by
    intro h0
    have hnorm0 := congrArg (Algebra.norm F) h0
    rw [Algebra.norm_zero, norm_residue_X_adicOfIrreducible hqm hqi hX_mem] at hnorm0
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hq0 hnorm0
  have hXz_mem : (RatFunc.X : RatFunc F) ^ ((c₁ : ℤ) - (c₂ : ℤ)) ∈ P.integers := by
    rw [Place.mem_integers_iff_ord_nonneg, P.ord_zpow]
    have hnqX : ¬ Associated q (X : F[X]) := fun hass ↦ hq0 <| by
      obtain ⟨g, rfl⟩ := hass.dvd_iff_dvd_left.mp dvd_rfl; simp
    rw [Place.ord_adicOfIrreducible_X_of_not_associated hqi hnqX, mul_zero]
  have hinv : IsLocalRing.residue P.integers ⟨RatFunc.X⁻¹, hXi_mem⟩ =
      (IsLocalRing.residue P.integers ⟨RatFunc.X, hX_mem⟩)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left; rw [← map_mul]
    have hmul1 : (⟨RatFunc.X⁻¹, hXi_mem⟩ : P.integers) * ⟨RatFunc.X, hX_mem⟩ = 1 :=
      Subtype.ext (inv_mul_cancel₀ (RatFunc.X_ne_zero (K := F)))
    rw [hmul1, map_one]
  have hXz_sub : (⟨(RatFunc.X : RatFunc F) ^ ((c₁ : ℤ) - (c₂ : ℤ)), hXz_mem⟩ : P.integers) =
      (⟨RatFunc.X, hX_mem⟩ : P.integers) ^ c₁ * (⟨RatFunc.X⁻¹, hXi_mem⟩ : P.integers) ^ c₂ := by
    apply Subtype.ext
    change (RatFunc.X : RatFunc F) ^ ((c₁ : ℤ) - (c₂ : ℤ)) =
      (RatFunc.X : RatFunc F) ^ c₁ * (RatFunc.X⁻¹ : RatFunc F) ^ c₂
    rw [zpow_sub₀ RatFunc.X_ne_zero, zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]
  have hres_zpow : IsLocalRing.residue P.integers
      ⟨(RatFunc.X : RatFunc F) ^ ((c₁ : ℤ) - (c₂ : ℤ)), hXz_mem⟩ =
      (IsLocalRing.residue P.integers ⟨RatFunc.X, hX_mem⟩) ^ ((c₁ : ℤ) - (c₂ : ℤ)) := by
    rw [hXz_sub, map_mul, map_pow, map_pow, hinv, zpow_sub₀ hresX_ne, zpow_natCast, zpow_natCast,
      div_eq_mul_inv, inv_pow]
  have hres_mul : IsLocalRing.residue P.integers ⟨ratFuncKummerElement F c₁ c₂, hmem⟩ =
      (IsLocalRing.residue P.integers ⟨RatFunc.X, hX_mem⟩) ^ ((c₁ : ℤ) - (c₂ : ℤ)) *
        (IsLocalRing.residue P.integers
          ⟨algebraMap F[X] (RatFunc F) (X ^ 2 + 1), hX2_mem⟩) ^ c₂ := by
    rw [← hres_zpow, ← map_pow, ← map_mul]; rfl
  have hnorm_inv : Algebra.norm F (IsLocalRing.residue P.integers ⟨RatFunc.X, hX_mem⟩)⁻¹ =
      (Algebra.norm F (IsLocalRing.residue P.integers ⟨RatFunc.X, hX_mem⟩))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, inv_mul_cancel₀ hresX_ne, map_one]
  rw [hres_mul, map_mul, zpow_sub₀ hresX_ne, zpow_natCast, zpow_natCast, div_eq_mul_inv,
    ← inv_pow, map_mul, map_pow, map_pow, map_pow, hnorm_inv,
    norm_residue_X_adicOfIrreducible hqm hqi hX_mem,
    norm_residue_X_sq_add_one_adicOfIrreducible hqm hqi hX2_mem,
    zpow_sub₀ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hq0),
    zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]

end LocalFibreHelpers

section LocalFibreTrace

/-- The bad places of $F(X)$ for the mixed rational character sum: $\{P_\infty, P_0\} \cup
\{P_q : q \mid X^2 + 1\}$. -/
def ratFuncBadPlaces (F : Type*) [Field F] : Set (Place F (RatFunc F)) :=
  {P | P = Place.infty F ∨ P = Place.adicOfIrreducible (irreducible_X (R := F)) ∨
    ∃ (q : F[X]) (hqi : Irreducible q), q ∣ (X ^ 2 + 1 : F[X]) ∧ P = Place.adicOfIrreducible hqi}

@[simp, grind =]
theorem mem_ratFuncBadPlaces_iff {F : Type*} [Field F] {P : Place F (RatFunc F)} :
    P ∈ ratFuncBadPlaces F ↔
      P = Place.infty F ∨ P = Place.adicOfIrreducible (irreducible_X (R := F)) ∨
        ∃ (q : F[X]) (hqi : Irreducible q),
          q ∣ (X ^ 2 + 1 : F[X]) ∧ P = Place.adicOfIrreducible hqi := Iff.rfl

variable {F : Type*} [Field F] [Fintype F]

/-- **Kummer fibre trace-sum decomposition over all good finite places of $K / F$**:
for $K = F(X)[Y]/(Y^d - X^{c_1 - c_2}(X^2 + 1)^{c_2})$ with $\psi_1 = \eta^{c_1}, \psi_2 =
\eta^{c_2}$ and $d = \mathrm{orderOf}(\eta)$, the degree-$n$ trace sum over good places of $K$
decomposes as the untwisted sum over $F(X)$ plus $\sum_{j=1}^{d-1} \mathrm{monicTraceSum}
(\mathrm{ratMixedWeight}\, (\psi_1^j)\, (\psi_2^j)\, \chi\, u\, v)\, n$. -/
theorem kummer_good_finite_place_trace_sum
    {η : MulChar F ℂ} {c₁ c₂ : ℕ}
    [Fact (Irreducible (X ^ orderOf η - C (ratFuncKummerElement F c₁ c₂) : (RatFunc F)[X]))]
    (χ : AddChar F ℂ) (u v : F) {n : ℕ} (hn : 0 < n) :
    let d := orderOf η
    let uK := ratFuncKummerElement F c₁ c₂
    let K := AdjoinRoot (X ^ d - C uK : (RatFunc F)[X])
    let _ : FiniteDimensional (RatFunc F) K :=
      (AdjoinRoot.powerBasis (monic_X_pow_sub_C uK (orderOf_mulChar_pos η).ne').ne_zero).finite
    let hK : IsFunctionField F K := (IsFunctionField.ratFunc F).finite_extension
    let fF : RatFunc F := RatFunc.C u * RatFunc.X + RatFunc.C v * RatFunc.X⁻¹
    let _ := Classical.decPred (fun Q : Place F K ↦ Q.restrict F (RatFunc F) ∉ ratFuncBadPlaces F)
    (∑ Q ∈ (Place.finite_setOf_degree_le hK n).toFinset.filter
        (fun Q ↦ Q.restrict F (RatFunc F) ∉ ratFuncBadPlaces F),
      if Q.degree ∣ n then
        (Q.degree : ℂ) * (χ (((n / Q.degree : ℕ) : F) *
          placeFieldTraceEval Q (algebraMap (RatFunc F) K fF)) : ℂ) else 0) =
    monicTraceSum (ratMixedWeight 1 1 χ u v) n +
      ∑ j ∈ Ico 1 d, monicTraceSum (ratMixedWeight ((η ^ c₁) ^ j) ((η ^ c₂) ^ j) χ u v) n := by
  intro d uK K hfinK hK fF hdec
  classical
  have hd_pos := orderOf_mulChar_pos η
  have hd_dvd := orderOf_mulChar_dvd_card_sub_one η
  have hmonK : (X ^ d - C uK : (RatFunc F)[X]).Monic := monic_X_pow_sub_C uK hd_pos.ne'
  have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  set y : K := AdjoinRoot.root (X ^ d - C uK : (RatFunc F)[X])
  have hgen : (RatFunc F)⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  have hmin : minpoly (RatFunc F) y = X ^ d - C uK :=
    (minpoly.eq_of_irreducible_of_monic Fact.out
      (by rw [aeval_def]; exact AdjoinRoot.eval₂_root _) hmonK).symm
  let _ : DecidablePred (fun Q : Place F K ↦ Q.restrict F (RatFunc F) ∉ ratFuncBadPlaces F) := hdec
  set T_K := (Place.finite_setOf_degree_le hK n).toFinset.filter
    (fun Q ↦ Q.restrict F (RatFunc F) ∉ ratFuncBadPlaces F)
  let toPoly : Place F K → F[X] := fun Q ↦
    match (Place.ratFuncEquivMonicIrreducible F).symm (Q.restrict F (RatFunc F)) with
    | none => 0 | some q => q.val
  have htoPoly : ∀ Q : Place F K, Q.restrict F (RatFunc F) ∉ ratFuncBadPlaces F →
      ∃ (q : F[X]) (_ : q.Monic) (hqi : Irreducible q),
        toPoly Q = q ∧ Q.restrict F (RatFunc F) = Place.adicOfIrreducible hqi := fun Q hQ ↦ by
    have hne : Q.restrict F (RatFunc F) ≠ Place.infty F := fun h ↦ hQ (Or.inl h)
    rcases hopt : (Place.ratFuncEquivMonicIrreducible F).symm (Q.restrict F (RatFunc F))
      with _ | ⟨q, hqm, hqi⟩
    · have := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
      rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_none] at this
      exact absurd this hne
    · have := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
      rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_some] at this
      exact ⟨q, hqm, hqi, by simp [toPoly, hopt], this⟩
  have hfibre : ∀ q ∈ monicIrredsLe F n,
      (∑ Q ∈ T_K.filter (fun Q ↦ toPoly Q = q),
        if Q.degree ∣ n then
          (Q.degree : ℂ) * (χ (((n / Q.degree : ℕ) : F) *
            placeFieldTraceEval Q (algebraMap (RatFunc F) K fF)) : ℂ) else 0) =
      (if q.natDegree ∣ n then (q.natDegree : ℂ) * (ratMixedWeight 1 1 χ u v q) ^ (n / q.natDegree)
        else 0) +
      ∑ j ∈ Ico 1 d,
        if q.natDegree ∣ n then
          (q.natDegree : ℂ) *
            (ratMixedWeight ((η ^ c₁) ^ j) ((η ^ c₂) ^ j) χ u v q) ^ (n / q.natDegree) else 0 := by
    intro q hq; obtain ⟨hqm, hqi, _⟩ := mem_monicIrredsLe.mp hq
    set P := Place.adicOfIrreducible hqi
    have hP_deg : P.degree = q.natDegree := Place.degree_adicOfIrreducible hqi
    have hq_pos : 0 < q.natDegree :=
      natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hqi)
    by_cases hbad : q.coeff 0 = 0 ∨ q ∣ (X ^ 2 + 1 : F[X])
    · have hPbad : P ∈ ratFuncBadPlaces F := by
        rcases hbad with h0 | hdvd
        · refine Or.inr (Or.inl ?_)
          have hXdvd : (X : F[X]) ∣ q := by
            simpa only [map_zero, sub_zero] using
              dvd_iff_isRoot.mpr (show q.IsRoot 0 by rwa [IsRoot, ← coeff_zero_eq_eval_zero])
          have hqX : q = X := eq_of_monic_of_associated hqm monic_X
            ((irreducible_X.associated_of_dvd hqi hXdvd).symm)
          subst hqX; rfl
        · exact Or.inr (Or.inr ⟨q, hqi, hdvd, rfl⟩)
      have hfil_empty : T_K.filter (fun Q ↦ toPoly Q = q) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro Q hQ
        obtain ⟨hQT, hto⟩ := mem_filter.mp hQ
        have hQgood : Q.restrict F (RatFunc F) ∉ ratFuncBadPlaces F := (mem_filter.mp hQT).2
        obtain ⟨q', _, _, hto', hQr⟩ := htoPoly Q hQgood
        have : q' = q := hto'.symm.trans hto; subst this
        exact hQgood (hQr ▸ hPbad)
      have hzero : ∀ ψ₁ ψ₂ : MulChar F ℂ, ratMixedWeight ψ₁ ψ₂ χ u v q = 0 := fun ψ₁ ψ₂ ↦ by
        rcases hbad with h0 | hdvd
        · rw [ratMixedWeight_def, ite_eq_left h0]
        · exact ratMixedWeight_of_dvd_X_sq_add_one ψ₁ ψ₂ χ u v hqm hqi hdvd
      rw [hfil_empty, sum_empty]
      by_cases hqn : q.natDegree ∣ n
      · have hpos : 0 < n / q.natDegree := Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos
        simp [hqn, hzero, zero_pow hpos.ne']
      · simp [hqn]
    · push Not at hbad; obtain ⟨hq0, hqX2⟩ := hbad
      have hPgood : P ∉ ratFuncBadPlaces F := by
        rintro (hinf | h0 | ⟨q', hq'i, hq'd, hq'eq⟩)
        · exact Place.adicOfIrreducible_ne_infty hqi hinf
        · have hass := (Place.adicOfIrreducible_eq_adicOfIrreducible_iff hqi irreducible_X).mp h0
          have hqX : q = X := eq_of_monic_of_associated hqm monic_X hass
          exact hq0 (by simp [hqX])
        · have hass := (Place.adicOfIrreducible_eq_adicOfIrreducible_iff hqi hq'i).mp hq'eq
          exact hqX2 (hass.dvd_iff_dvd_left.mpr hq'd)
      set fib := (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset
      have hsub_fib : T_K.filter (fun Q ↦ toPoly Q = q) ⊆ fib := fun Q hQ ↦ by
        obtain ⟨hQT, hto⟩ := mem_filter.mp hQ
        have hQgood : Q.restrict F (RatFunc F) ∉ ratFuncBadPlaces F := (mem_filter.mp hQT).2
        obtain ⟨q', _, _, hto', hQr⟩ := htoPoly Q hQgood
        have : q' = q := hto'.symm.trans hto; subst this; exact (Set.Finite.mem_toFinset _).mpr hQr
      rw [show (∑ Q ∈ T_K.filter (fun Q ↦ toPoly Q = q),
            if Q.degree ∣ n then (Q.degree : ℂ) * (χ (((n / Q.degree : ℕ) : F) *
              placeFieldTraceEval Q (algebraMap (RatFunc F) K fF)) : ℂ) else 0) =
          ∑ Q ∈ fib, if Q.degree ∣ n then (Q.degree : ℂ) * (χ (((n / Q.degree : ℕ) : F) *
            placeFieldTraceEval Q (algebraMap (RatFunc F) K fF)) : ℂ) else 0 by
        refine sum_subset hsub_fib fun Q hQ hnot ↦ ?_
        by_cases hdvd : Q.degree ∣ n
        · exfalso; apply hnot
          have hQr : Q.restrict F (RatFunc F) = P := (Set.Finite.mem_toFinset _).mp hQ
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
            (Nat.le_of_dvd hn hdvd), hQr ▸ hPgood⟩, ?_⟩
          simp only [toPoly, hQr]
          rw [show P = Place.adicOfIrreducible hqi from rfl,
            Place.ratFuncEquivMonicIrreducible_symm_adicOfIrreducible F ⟨q, hqm, hqi⟩]
        · simp [hdvd]]
      by_cases hqn : q.natDegree ∣ n
      · simp only [hqn, ↓reduceIte]; set k := n / q.natDegree
        have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos
        have hk_mul : q.natDegree * k = n := Nat.mul_div_cancel' hqn
        have hP_tr := placeFieldTraceEval_linear_inv_adicOfIrreducible hqm hqi hq0 u v
        have htriv_q : ratMixedWeight 1 1 χ u v q =
            (χ (u * (-q.nextCoeff) + v * (-(q.coeff 1) * (q.coeff 0)⁻¹)) : ℂ) := by
          have h1 : (-1 : F) ^ q.natDegree * q.coeff 0 ≠ 0 :=
            mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hq0
          have h2 : evalXSqAddOneNorm q ≠ 0 :=
            mt (evalXSqAddOneNorm_eq_zero_iff_dvd hqm hqi).mp hqX2
          rw [ratMixedWeight_def, ite_eq_right hq0, inv_one, mul_one,
            MulChar.one_apply (isUnit_iff_ne_zero.mpr h1),
            MulChar.one_apply (isUnit_iff_ne_zero.mpr h2), one_mul, one_mul]
        have hterm : ∀ Q ∈ fib,
            (if Q.degree ∣ n then (Q.degree : ℂ) * (χ (((n / Q.degree : ℕ) : F) *
                placeFieldTraceEval Q (algebraMap (RatFunc F) K fF)) : ℂ) else 0) =
            (q.natDegree : ℂ) * (ratMixedWeight 1 1 χ u v q) ^ k *
              (if Place.relativeDegree F (RatFunc F) Q ∣ k then
                (Place.relativeDegree F (RatFunc F) Q : ℂ) else 0) := by
          intro Q hQ; have hQr : Q.restrict F (RatFunc F) = P := (Set.Finite.mem_toFinset _).mp hQ
          have hQdeg : Q.degree = q.natDegree * Place.relativeDegree F (RatFunc F) Q := by
            rw [Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q, hQr, hP_deg]
          have hdvd_iff : Q.degree ∣ n ↔ Place.relativeDegree F (RatFunc F) Q ∣ k := by
            rw [hQdeg, ← hk_mul, mul_dvd_mul_iff_left hq_pos.ne']
          by_cases hdiv : Place.relativeDegree F (RatFunc F) Q ∣ k
          · simp only [hdvd_iff.mpr hdiv, hdiv, ↓reduceIte]
            have htr := placeFieldTraceEval_algebraMap_restrict hF Q fF
            rw [hQr] at htr
            have hdiv_mul : (n / Q.degree) * Place.relativeDegree F (RatFunc F) Q = k := by
              obtain ⟨t, ht⟩ := hdiv
              have hQpos := hQdeg ▸ mul_pos hq_pos (Place.one_le_relativeDegree F (RatFunc F) Q)
              rw [show n = Q.degree * t by rw [hQdeg, ← hk_mul, ht]; ring,
                Nat.mul_div_cancel_left t hQpos, ht, mul_comm]
            rw [htr, hP_tr, ← mul_assoc, ← Nat.cast_mul, hdiv_mul, hQdeg, Nat.cast_mul, htriv_q,
              ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]; ring
          · simp [hdiv, mt hdvd_iff.mp hdiv]
        rw [sum_congr rfl hterm, ← mul_sum]
        have hu_ord0 : P.ord uK = 0 := by
          rw [show uK = ratFuncKummerElement F c₁ c₂ from rfl, ratFuncKummerElement_def,
            P.ord_mul (zpow_ne_zero _ RatFunc.X_ne_zero)
              (pow_ne_zero _ (RatFunc.algebraMap_ne_zero monic_X_sq_add_one.ne_zero)),
            P.ord_zpow, P.ord_pow]
          have hnqX : ¬ Associated q (X : F[X]) := fun hass ↦ hq0 <| by
            obtain ⟨g, rfl⟩ := hass.dvd_iff_dvd_left.mp dvd_rfl; simp
          rw [Place.ord_adicOfIrreducible_X_of_not_associated hqi hnqX,
            Place.ord_adicOfIrreducible_algebraMap hqi, multiplicity_eq_zero_of_not_dvd hqX2]; simp
        have hu_mem : uK ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
        set c₀ : P.ResidueField := IsLocalRing.residue P.integers ⟨uK, hu_mem⟩
        have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
          have hpos := (P.mem_maximalIdeal_iff_ord_pos
            (ratFuncKummerElement_ne_zero (F := F) c₁ c₂)).mp
            ((IsLocalRing.residue_eq_zero_iff _).mp h0)
          change 0 < P.ord uK at hpos; omega
        set φ : P.integers[X] := X ^ d - C ⟨uK, hu_mem⟩
        have hφ_min : φ.map (algebraMap P.integers (RatFunc F)) = minpoly (RatFunc F) y := by
          rw [hmin]; simp only [φ, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]; rfl
        have _ := P.finiteDimensional_residueField hF
        have _ : Finite P.ResidueField := Module.finite_of_finite F
        have hdL : (d : P.ResidueField) ≠ 0 := by
          rw [← map_natCast (algebraMap F P.ResidueField)]
          exact (_root_.map_ne_zero _).mpr (natCast_ne_zero_of_dvd_card_sub_one hd_dvd)
        have hsep := separable_X_pow_sub_C c₀ hdL hc₀_ne
        have hmonP : (X ^ d - C c₀ : P.ResidueField[X]).Monic := monic_X_pow_sub_C c₀ hd_pos.ne'
        let _ : DecidableEq P.ResidueField := Classical.decEq _
        set Sfac := (UniqueFactorizationMonoid.normalizedFactors
          (X ^ d - C c₀ : P.ResidueField[X])).toFinset
        have hprod_fac : ∏ γ : Sfac, (γ : P.ResidueField[X]) =
            φ.map (IsLocalRing.residue P.integers) := by
          rw [show φ.map (IsLocalRing.residue P.integers) = X ^ d - C c₀ by simp [φ, c₀],
            show (∏ γ : Sfac, (γ : P.ResidueField[X])) = ∏ γ ∈ Sfac, γ from
              prod_coe_sort Sfac (fun γ ↦ γ),
            prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr
              ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hmonP.ne_zero).mp
                hsep.squarefree),
            Multiset.map_id', UniqueFactorizationMonoid.prod_normalizedFactors_eq hmonP.ne_zero,
            hmonP.normalize_eq_self]
        obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k := F) (k' := F)
          hF P hgen hφ_min (ι := Sfac) (γ := Subtype.val)
          (fun i ↦ ((Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp
            (Multiset.mem_toFinset.mp i.property)).2.1)
          (fun i ↦ ((Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp
            (Multiset.mem_toFinset.mp i.property)).1)
          Subtype.val_injective hprod_fac
        have hsum_fib : (∑ Q ∈ fib, if Place.relativeDegree F (RatFunc F) Q ∣ k then
            (Place.relativeDegree F (RatFunc F) Q : ℂ) else 0) =
            ∑ γ ∈ Sfac, if γ.natDegree ∣ k then (γ.natDegree : ℂ) else 0 :=
          (Finset.sum_bij (fun γ hγ ↦ (e ⟨γ, hγ⟩).val)
            (fun γ hγ ↦ (Set.Finite.mem_toFinset _).mpr (e ⟨γ, hγ⟩).property)
            (fun _ _ _ _ h ↦ congrArg Subtype.val (e.injective (Subtype.ext h)))
            (fun Q hQ ↦ ⟨(e.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).val,
              (e.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).property, by simp⟩)
            fun γ hγ ↦ by rw [he ⟨γ, hγ⟩]).symm
        rw [hsum_fib, sum_natDegree_factors_X_pow_sub_C η hc₀_ne hk_pos, mul_add, mul_one, mul_sum]
        congr 1; refine sum_congr rfl fun j hj ↦ ?_
        have hj0 : j ≠ 0 := by have := (mem_Ico.mp hj).1; omega
        have hη_match : (η ^ j) (Algebra.norm F c₀) * ratMixedWeight 1 1 χ u v q =
            ratMixedWeight ((η ^ c₁) ^ j) ((η ^ c₂) ^ j) χ u v q := by
          rw [norm_residue_ratFuncKummerElement hqm hqi hq0 c₁ c₂ hu_mem, htriv_q,
            ratMixedWeight_def, ite_eq_right hq0]
          set a : F := (-1 : F) ^ q.natDegree * q.coeff 0
          set b : F := evalXSqAddOneNorm q
          have ha : a ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hq0
          have hb : b ≠ 0 := mt (evalXSqAddOneNorm_eq_zero_iff_dvd hqm hqi).mp hqX2
          have h1 : (η ^ j) (a ^ ((c₁ : ℤ) - (c₂ : ℤ)) * b ^ c₂) =
              (((η ^ c₁) ^ j) * ((η ^ c₂) ^ j)⁻¹) a * ((η ^ c₂) ^ j) b := by
            have haU : IsUnit a := isUnit_iff_ne_zero.mpr ha
            have hbU : IsUnit b := isUnit_iff_ne_zero.mpr hb
            rw [map_mul, MulChar.mul_apply, MulChar.inv_apply, ← haU.unit_spec, Ring.inverse_unit,
              Units.val_inv_eq_inv_val]
            have hinv_η : ∀ ξ : MulChar F ℂ, ξ (haU.unit : F)⁻¹ = (ξ (haU.unit : F))⁻¹ := fun ξ ↦ by
              apply eq_inv_of_mul_eq_one_left
              rw [← map_mul, inv_mul_cancel₀ haU.unit.ne_zero, map_one]
            rw [hinv_η, zpow_sub₀ haU.unit.ne_zero, zpow_natCast, zpow_natCast, div_eq_mul_inv,
              map_mul, map_pow, ← inv_pow, ← Units.val_inv_eq_inv_val, map_pow,
              Units.val_inv_eq_inv_val, hinv_η, map_pow,
              MulChar.pow_apply' η hj0, MulChar.pow_apply' η hj0,
              show ((η ^ c₁) ^ j) (haU.unit : F) = (η (haU.unit : F)) ^ (c₁ * j) by
                rw [← pow_mul, MulChar.pow_apply_coe],
              show ((η ^ c₂) ^ j) (haU.unit : F) = (η (haU.unit : F)) ^ (c₂ * j) by
                rw [← pow_mul, MulChar.pow_apply_coe],
              show ((η ^ c₂) ^ j) b = (η b) ^ (c₂ * j) by
                rw [← pow_mul, ← hbU.unit_spec, MulChar.pow_apply_coe],
              inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm c₁ j, mul_comm c₂ j]
          rw [h1]
        rw [← hη_match, mul_pow]; ring
      · simp only [hqn, ↓reduceIte, sum_const_zero, add_zero]
        refine sum_eq_zero fun Q hQ ↦ by
          have hnd : ¬ Q.degree ∣ n := fun hdvd ↦ hqn <| by
            rw [Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q,
              (Set.Finite.mem_toFinset _).mp hQ, hP_deg] at hdvd
            exact dvd_trans (dvd_mul_right _ _) hdvd
          simp [hnd]
  rw [← sum_fiberwise_of_maps_to (t := monicIrredsLe F n) (g := toPoly) (fun Q hQ ↦ by
      obtain ⟨hQdeg, hQnot⟩ := mem_filter.mp hQ
      have hQgood : Q.restrict F (RatFunc F) ∉ ratFuncBadPlaces F := hQnot
      obtain ⟨q, hqm, hqi, hto, hQr⟩ := htoPoly Q hQgood; rw [hto, mem_monicIrredsLe]
      have hle : q.natDegree ≤ Q.degree := by
        rw [← Place.degree_adicOfIrreducible hqi, ← hQr,
          Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q]
        exact Nat.le_mul_of_pos_right _ (Place.one_le_relativeDegree F (RatFunc F) Q)
      exact ⟨hqm, hqi, hle.trans ((Set.Finite.mem_toFinset _).mp hQdeg)⟩),
    sum_congr rfl hfibre, sum_add_distrib, sum_comm]
  simp only [monicTraceSum_def]

end LocalFibreTrace

end ExponentialSum
