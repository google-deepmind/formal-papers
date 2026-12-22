module

public import PaperLib.FieldTheory.RatFunc.LocalResidue
public import PaperLib.NumberTheory.Transcendental.NilssonSector
public import PaperLib.RingTheory.LaurentSeries.NilssonRing

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.HahnSeries.PowerSeries
import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Formal Nilsson Expansions, Oscillatory Lemma, and Exact Growth Order

Develops the formal expansion machinery linking sectorial Nilsson data on `OnePoint ℂ`
(`NilssonSector`) with `HahnSeries.NilssonRing`:
1. `laurentAt`, `dzFormalNilsson`, and `dzFormalNilsson_laurentToNilsson`.
2. `hahnOfAnalyticAt`, its algebraic and polynomial-embedding API, `formalNilssonOfData`, and
   normal-form grouping by `(log-power, fract (Re α), Im α)`.
3. `tendsto_oscillatory_sum_zero_imp`, `formalNilssonOfData_eq_zero_iff`, and
   `nilssonOrder_eq_nilssonValReal_of_rep`.

All results are proved under standard Lean axioms.
-/

public section

open scoped Polynomial LaurentSeries PowerSeries Topology

namespace PaperLib.SiegelShidlovsky

open Sector

/-! ### 1. Local Laurent Embeddings and Formal `d/dz` Derivation -/

/-- Local Laurent series embedding `RatFunc ℂ →+* LaurentSeries ℂ` at `σ : OnePoint ℂ`. -/
noncomputable def laurentAt (σ : OnePoint ℂ) : RatFunc ℂ →+* LaurentSeries ℂ :=
  match σ with | some σ₀ => RatFunc.laurentAtFinite σ₀ | none => RatFunc.laurentAtInfty

/-- Definitional equality for `laurentAt`. -/
theorem laurentAt_def (σ : OnePoint ℂ) : laurentAt σ =
    match σ with | some σ₀ => RatFunc.laurentAtFinite σ₀ | none => RatFunc.laurentAtInfty := by rfl

/-- Evaluation of `laurentAt` at a finite point `some σ₀`. -/
@[simp, grind =]
theorem laurentAt_some (σ₀ : ℂ) : laurentAt (some σ₀) = RatFunc.laurentAtFinite σ₀ := by rfl

/-- Evaluation of `laurentAt` at infinity `none`. -/
@[simp, grind =]
theorem laurentAt_none : laurentAt (none : OnePoint ℂ) = RatFunc.laurentAtInfty := by rfl

private noncomputable def mulDerivNilsson (P : HahnSeries.NilssonRing)
    (D : Derivation ℂ HahnSeries.NilssonRing HahnSeries.NilssonRing) :
    Derivation ℂ HahnSeries.NilssonRing HahnSeries.NilssonRing where
  toFun Q := P * D Q
  map_add' Q₁ Q₂ := by rw [map_add, mul_add]
  map_smul' _ _ := by simp
  map_one_eq_zero' := by change P * D 1 = 0; rw [D.map_one_eq_zero, mul_zero]
  leibniz' Q₁ Q₂ := by simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, D.leibniz]; ring

/-- Formal `d/dz` derivation on `HahnSeries.NilssonRing` at `σ : OnePoint ℂ`:
`t⁻¹ * eulerDerivNilsson` at finite points and `(-t) * eulerDerivNilsson` at `∞`. -/
noncomputable def dzFormalNilsson (σ : OnePoint ℂ) :
    Derivation ℂ HahnSeries.NilssonRing HahnSeries.NilssonRing :=
  match σ with
  | some _ => mulDerivNilsson
      (Polynomial.C (HahnSeries.single (HahnSeries.toLexComplex (-1)) (1 : ℂ)))
      HahnSeries.eulerDerivNilsson
  | none => mulDerivNilsson
      (Polynomial.C (HahnSeries.single (HahnSeries.toLexComplex 1) (-1 : ℂ)))
      HahnSeries.eulerDerivNilsson

/-- Evaluation of `dzFormalNilsson` at a finite point `some σ₀`. -/
@[simp, grind =]
theorem dzFormalNilsson_some_apply (σ₀ : ℂ) (P : HahnSeries.NilssonRing) :
    dzFormalNilsson (some σ₀) P =
      Polynomial.C (HahnSeries.single (HahnSeries.toLexComplex (-1)) (1 : ℂ)) *
        HahnSeries.eulerDerivNilsson P := by rfl

/-- Evaluation of `dzFormalNilsson` at infinity `none`. -/
@[simp, grind =]
theorem dzFormalNilsson_none_apply (P : HahnSeries.NilssonRing) :
    dzFormalNilsson (none : OnePoint ℂ) P =
      Polynomial.C (HahnSeries.single (HahnSeries.toLexComplex 1) (-1 : ℂ)) *
        HahnSeries.eulerDerivNilsson P := by rfl

private lemma toLexComplex_intCast (n : ℤ) :
    HahnSeries.toLexComplex (n : ℂ) = HahnSeries.intToLexComplex n := by ext <;> simp

private lemma toLexComplex_natCast (n : ℕ) :
    HahnSeries.toLexComplex (n : ℂ) = HahnSeries.intToLexComplex (n : ℤ) := by ext <;> simp

private lemma poly_sum_coeff {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

/-- `dzFormalNilsson σ` intertwines `RatFunc.deriv` along `laurentToNilsson ∘ laurentAt σ`. -/
theorem dzFormalNilsson_laurentToNilsson (σ : OnePoint ℂ) (r : RatFunc ℂ) :
    dzFormalNilsson σ (HahnSeries.laurentToNilsson (laurentAt σ r)) =
      HahnSeries.laurentToNilsson (laurentAt σ (RatFunc.deriv r)) := by
  cases σ with
  | coe σ₀ =>
    change dzFormalNilsson (some σ₀) (HahnSeries.laurentToNilsson (laurentAt (some σ₀) r)) = _
    rw [dzFormalNilsson_some_apply, laurentAt_some, HahnSeries.eulerDerivNilsson_laurentToNilsson,
      show Polynomial.C (HahnSeries.single (HahnSeries.toLexComplex (-1)) (1 : ℂ)) =
        HahnSeries.laurentToNilsson (HahnSeries.single (-1 : ℤ) (1 : ℂ)) by
          rw [HahnSeries.laurentToNilsson_apply, HahnSeries.laurentToComplexHahn_single]
          exact congrArg Polynomial.C (congrArg (fun x ↦ HahnSeries.single x 1) (by ext <;> simp)),
      ← map_mul, ← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
      HahnSeries.single_zero_one, one_mul, RatFunc.laurentAtFinite_deriv]; rfl
  | infty =>
    change dzFormalNilsson (none : OnePoint ℂ)
      (HahnSeries.laurentToNilsson (laurentAt (none : OnePoint ℂ) r)) = _
    rw [dzFormalNilsson_none_apply, laurentAt_none, HahnSeries.eulerDerivNilsson_laurentToNilsson,
      show Polynomial.C (HahnSeries.single (HahnSeries.toLexComplex 1) (-1 : ℂ)) =
        HahnSeries.laurentToNilsson (HahnSeries.single (1 : ℤ) (-1 : ℂ)) by
          rw [HahnSeries.laurentToNilsson_apply, HahnSeries.laurentToComplexHahn_single]
          exact congrArg Polynomial.C
            (congrArg (fun x ↦ HahnSeries.single x (-1)) (by ext <;> simp)),
      ← map_mul, ← mul_assoc, HahnSeries.single_mul_single,
      show HahnSeries.single ((1 : ℤ) + 1) ((-1 : ℂ) * 1) = -(HahnSeries.single (2 : ℤ) (1 : ℂ)) by
        ext m; by_cases hm : m = 2 <;> simp [hm],
      RatFunc.laurentAtInfty_deriv]; rfl

/-! ### 2. Analytic-to-Formal Nilsson Expansion and Normal-Form Grouping -/

private noncomputable def taylorPS (g : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ iteratedDeriv n g 0 / (n.factorial : ℂ)

private lemma taylorPS_pow (d : ℕ) : taylorPS (fun u : ℂ ↦ u ^ d) = PowerSeries.X ^ d := by
  ext n; simp only [taylorPS, PowerSeries.coeff_mk, iteratedDeriv_pow, PowerSeries.coeff_X_pow]
  by_cases hdn : n = d
  · subst hdn; simp only [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one, ↓reduceIte]
    exact div_self ((Nat.cast_ne_zero (R := ℂ)).mpr (Nat.factorial_ne_zero n))
  · simp only [hdn, ↓reduceIte]
    by_cases hlt : d < n
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul, zero_div]
    · rw [zero_pow (by omega), mul_zero, zero_div]

private lemma taylorPS_polynomial_eval (p : ℂ[X]) :
    taylorPS (fun u : ℂ ↦ p.eval u) = (p : PowerSeries ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have han (r : ℂ[X]) : AnalyticAt ℂ (fun u ↦ r.eval u) 0 :=
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) r) 0 trivial
    ext n
    have hcoeff : (taylorPS (fun u : ℂ ↦ (p + q).eval u)).coeff n =
        (taylorPS (fun u : ℂ ↦ p.eval u)).coeff n +
          (taylorPS (fun u : ℂ ↦ q.eval u)).coeff n := by
      simp only [taylorPS, PowerSeries.coeff_mk, Polynomial.eval_add,
        iteratedDeriv_fun_add ((han p).contDiffAt.of_le le_top)
          ((han q).contDiffAt.of_le le_top), add_div]
    rw [hcoeff, hp, hq, Polynomial.coe_add, map_add]
  | monomial d a =>
    ext n
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.coeff_C_mul, ← taylorPS_pow d]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      taylorPS, PowerSeries.coeff_mk, iteratedDeriv_const_mul_field, mul_div_assoc]

/-- Formal complex Hahn series `∑_{n ≥ 0} (g^{(n)}(0) / n!) t^{α + n}`. -/
noncomputable def hahnOfAnalyticAt (α : ℂ) (g : ℂ → ℂ) : HahnSeries.ComplexHahn :=
  HahnSeries.single (HahnSeries.toLexComplex α) (1 : ℂ) *
    HahnSeries.laurentToComplexHahn (HahnSeries.ofPowerSeries ℤ ℂ (taylorPS g))

/-- Definitional equality for `hahnOfAnalyticAt`. -/
theorem hahnOfAnalyticAt_def (α : ℂ) (g : ℂ → ℂ) :
    hahnOfAnalyticAt α g = HahnSeries.single (HahnSeries.toLexComplex α) (1 : ℂ) *
      HahnSeries.laurentToComplexHahn (HahnSeries.ofPowerSeries ℤ ℂ
        (PowerSeries.mk fun n ↦ iteratedDeriv n g 0 / (n.factorial : ℂ))) := by rfl

/-- Coefficient of `hahnOfAnalyticAt α g` at `α + n` (`n : ℕ`). -/
@[grind =]
theorem coeff_hahnOfAnalyticAt_add_nat (α : ℂ) (g : ℂ → ℂ) (n : ℕ) :
    (hahnOfAnalyticAt α g).coeff (HahnSeries.toLexComplex (α + (n : ℂ))) =
      iteratedDeriv n g 0 / (n.factorial : ℂ) := by
  rw [hahnOfAnalyticAt_def, HahnSeries.coeff_single_mul, one_mul,
    show HahnSeries.toLexComplex (α + (n : ℂ)) - HahnSeries.toLexComplex α =
      HahnSeries.intToLexComplex (n : ℤ) by
        rw [← map_sub, add_sub_cancel_left, toLexComplex_natCast],
    HahnSeries.coeff_laurentToComplexHahn_intToLexComplex, PowerSeries.coeff_coe]
  simp

/-- Coefficients of `hahnOfAnalyticAt α g` vanish outside `{α + n | n : ℕ}`. -/
theorem coeff_hahnOfAnalyticAt_of_not_exists (α : ℂ) (g : ℂ → ℂ) {p : HahnSeries.LexComplex}
    (hp : ¬ ∃ n : ℕ, p = HahnSeries.toLexComplex (α + (n : ℂ))) :
    (hahnOfAnalyticAt α g).coeff p = 0 := by
  rw [hahnOfAnalyticAt_def, HahnSeries.coeff_single_mul, one_mul]
  by_cases hmem : p - HahnSeries.toLexComplex α ∈ Set.range HahnSeries.intToLexComplex
  · rcases hmem with ⟨k, hk⟩
    rw [← hk, HahnSeries.coeff_laurentToComplexHahn_intToLexComplex, PowerSeries.coeff_coe]
    have hk_neg : k < 0 := by_contra fun hge ↦ by
      push Not at hge
      exact hp ⟨k.toNat, by
        rw [eq_add_of_sub_eq' hk.symm,
          show HahnSeries.intToLexComplex k = HahnSeries.toLexComplex (k.toNat : ℂ) by
            rw [toLexComplex_natCast, Int.toNat_of_nonneg hge], ← map_add]⟩
    simp [hk_neg]
  · exact HahnSeries.coeff_laurentToComplexHahn_of_notMem_range _ hmem

private lemma analyticAt_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℂ → ℂ)
    (hg : ∀ i ∈ s, AnalyticAt ℂ (g i) 0) : AnalyticAt ℂ (fun u ↦ ∑ i ∈ s, g i u) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- `hahnOfAnalyticAt` sends the zero function to `0`. -/
@[simp, grind =]
theorem hahnOfAnalyticAt_zero (α : ℂ) : hahnOfAnalyticAt α (fun _ ↦ 0) = 0 := by
  rw [hahnOfAnalyticAt, show taylorPS (fun _ ↦ 0) = 0 by ext n; simp [taylorPS],
    map_zero, map_zero, mul_zero]

/-- `hahnOfAnalyticAt` depends only on the germ of `g` at `0`. -/
theorem hahnOfAnalyticAt_congr_nhds (α : ℂ) {g₁ g₂ : ℂ → ℂ} (h : g₁ =ᶠ[𝓝 0] g₂) :
    hahnOfAnalyticAt α g₁ = hahnOfAnalyticAt α g₂ := by
  rw [hahnOfAnalyticAt, hahnOfAnalyticAt,
    show taylorPS g₁ = taylorPS g₂ by ext n; simp [taylorPS, h.iteratedDeriv_eq n]]

/-- Additivity of `hahnOfAnalyticAt` on analytic germs at `0`. -/
theorem hahnOfAnalyticAt_add (α : ℂ) {g₁ g₂ : ℂ → ℂ}
    (hg₁ : AnalyticAt ℂ g₁ 0) (hg₂ : AnalyticAt ℂ g₂ 0) :
    hahnOfAnalyticAt α (fun u ↦ g₁ u + g₂ u) = hahnOfAnalyticAt α g₁ + hahnOfAnalyticAt α g₂ := by
  rw [hahnOfAnalyticAt, hahnOfAnalyticAt, hahnOfAnalyticAt,
    show taylorPS (fun u ↦ g₁ u + g₂ u) = taylorPS g₁ + taylorPS g₂ by
      ext n; simp [taylorPS, iteratedDeriv_fun_add (hg₁.contDiffAt.of_le le_top)
        (hg₂.contDiffAt.of_le le_top), add_div],
    map_add, map_add, mul_add]

private lemma hahnOfAnalyticAt_sum {ι : Type*} (α : ℂ) (s : Finset ι) (g : ι → ℂ → ℂ)
    (hg : ∀ i ∈ s, AnalyticAt ℂ (g i) 0) :
    hahnOfAnalyticAt α (fun u ↦ ∑ i ∈ s, g i u) = ∑ i ∈ s, hahnOfAnalyticAt α (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hgs : ∀ i ∈ s, AnalyticAt ℂ (g i) 0 := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [hahnOfAnalyticAt_add α (hg a (Finset.mem_insert_self a s)) (analyticAt_finset_sum s g hgs),
      ih hgs]

/-- `ℂ`-scalar homogeneity of `hahnOfAnalyticAt`. -/
theorem hahnOfAnalyticAt_const_mul (α c : ℂ) (g : ℂ → ℂ) :
    hahnOfAnalyticAt α (fun u ↦ c * g u) = c • hahnOfAnalyticAt α g := by
  ext p; rw [HahnSeries.coeff_smul, smul_eq_mul]
  by_cases hp : ∃ n : ℕ, p = HahnSeries.toLexComplex (α + (n : ℂ))
  · rcases hp with ⟨n, rfl⟩
    rw [coeff_hahnOfAnalyticAt_add_nat, coeff_hahnOfAnalyticAt_add_nat,
      iteratedDeriv_const_mul_field, mul_div_assoc]
  · rw [coeff_hahnOfAnalyticAt_of_not_exists _ _ hp, coeff_hahnOfAnalyticAt_of_not_exists _ _ hp,
      mul_zero]

/-- Multiplicativity of `hahnOfAnalyticAt` on analytic germs at `0`. -/
theorem hahnOfAnalyticAt_mul (α β : ℂ) {g₁ g₂ : ℂ → ℂ}
    (hg₁ : AnalyticAt ℂ g₁ 0) (hg₂ : AnalyticAt ℂ g₂ 0) :
    hahnOfAnalyticAt (α + β) (fun u ↦ g₁ u * g₂ u) =
      hahnOfAnalyticAt α g₁ * hahnOfAnalyticAt β g₂ := by
  have hps : taylorPS (fun u ↦ g₁ u * g₂ u) = taylorPS g₁ * taylorPS g₂ := by
    ext n; rw [taylorPS, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ (taylorPS g₁).coeff i * (taylorPS g₂).coeff j) n,
      iteratedDeriv_fun_mul (hg₁.contDiffAt.of_le le_top) (hg₂.contDiffAt.of_le le_top),
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hfac : (n.factorial : ℂ) =
        (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi_le).symm
    have h1 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have h2 : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
    have h3 : (n.choose i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hi_le).ne'
    simp only [taylorPS, PowerSeries.coeff_mk]; rw [hfac]; field_simp [h1, h2, h3]
  rw [hahnOfAnalyticAt, hahnOfAnalyticAt, hahnOfAnalyticAt, hps, map_mul, map_mul,
    mul_mul_mul_comm, HahnSeries.single_mul_single, ← map_add, mul_one]

/-- Left multiplication of `hahnOfAnalyticAt` by a Hahn monomial shifts the exponent. -/
theorem single_mul_hahnOfAnalyticAt (α β c : ℂ) (g : ℂ → ℂ) :
    HahnSeries.single (HahnSeries.toLexComplex β) c * hahnOfAnalyticAt α g =
      c • hahnOfAnalyticAt (α + β) g := by
  rw [hahnOfAnalyticAt, hahnOfAnalyticAt, ← mul_assoc, HahnSeries.single_mul_single, mul_one,
    ← map_add, add_comm β α, ← HahnSeries.C_mul_eq_smul, ← mul_assoc, HahnSeries.C_apply,
    HahnSeries.single_mul_single, zero_add, mul_one]

/-- Multiplying an analytic germ by `u ^ d` shifts the formal exponent by `d`. -/
theorem hahnOfAnalyticAt_pow_mul (α : ℂ) (d : ℕ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    hahnOfAnalyticAt α (fun u ↦ u ^ d * g u) = hahnOfAnalyticAt (α + (d : ℂ)) g := by
  have h0 : hahnOfAnalyticAt 0 (fun u : ℂ ↦ u ^ d) =
      HahnSeries.single (HahnSeries.toLexComplex (d : ℂ)) (1 : ℂ) := by
    rw [hahnOfAnalyticAt, taylorPS_pow, map_pow, HahnSeries.ofPowerSeries_X, map_pow,
      HahnSeries.laurentToComplexHahn_single, HahnSeries.single_pow, one_pow,
      HahnSeries.single_mul_single, map_zero, zero_add, one_mul, ← map_nsmul, nsmul_eq_mul,
      mul_one, toLexComplex_natCast]
  have hmul := hahnOfAnalyticAt_mul (0 : ℂ) α
    (show AnalyticAt ℂ (fun u : ℂ ↦ u ^ d) 0 from analyticAt_id.pow d) hg
  rw [zero_add, h0, single_mul_hahnOfAnalyticAt, one_smul] at hmul; exact hmul

/-- Action of the formal Euler derivation `t d/dt` on `hahnOfAnalyticAt α g`. -/
theorem eulerDerivHahn_hahnOfAnalyticAt (α : ℂ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    HahnSeries.eulerDerivHahn (hahnOfAnalyticAt α g) =
      hahnOfAnalyticAt α (fun u ↦ u * deriv g u + α * g u) := by
  rw [hahnOfAnalyticAt_add α
      (show AnalyticAt ℂ (fun u ↦ u * deriv g u) 0 from analyticAt_id.mul hg.deriv)
      (show AnalyticAt ℂ (fun u ↦ α * g u) 0 from analyticAt_const.mul hg),
    hahnOfAnalyticAt_const_mul,
    show hahnOfAnalyticAt α (fun u ↦ u * deriv g u) = hahnOfAnalyticAt (α + (1 : ℕ)) (deriv g) from
      by simpa [pow_one] using hahnOfAnalyticAt_pow_mul α 1 hg.deriv]
  ext p
  rw [HahnSeries.coeff_eulerDerivHahn, HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul]
  by_cases hp : ∃ n : ℕ, p = HahnSeries.toLexComplex (α + (n : ℂ))
  · rcases hp with ⟨n, rfl⟩
    rw [HahnSeries.ofLexComplex_toLexComplex, coeff_hahnOfAnalyticAt_add_nat]
    cases n with
    | zero =>
      have hno : ¬ ∃ m : ℕ, HahnSeries.toLexComplex (α + ((0 : ℕ) : ℂ)) =
          HahnSeries.toLexComplex (α + ((1 : ℕ) : ℂ) + (m : ℂ)) := by
        rintro ⟨m, hm⟩
        have hre := congrArg (fun x ↦ (HahnSeries.ofLexComplex x).re) hm
        simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [coeff_hahnOfAnalyticAt_of_not_exists _ _ hno]; simp
    | succ m =>
      have heq : HahnSeries.toLexComplex (α + ((m + 1 : ℕ) : ℂ)) =
          HahnSeries.toLexComplex (α + ((1 : ℕ) : ℂ) + (m : ℂ)) := by congr 1; push_cast; ring
      rw [heq, coeff_hahnOfAnalyticAt_add_nat, ← iteratedDeriv_succ', Nat.factorial_succ,
        Nat.cast_mul]
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hm1, hmf]; ring
  · have hp1 : ¬ ∃ m : ℕ, p = HahnSeries.toLexComplex (α + ((1 : ℕ) : ℂ) + (m : ℂ)) := by
      rintro ⟨m, rfl⟩; exact hp ⟨m + 1, by congr 1; push_cast; ring⟩
    rw [coeff_hahnOfAnalyticAt_of_not_exists _ _ hp,
      coeff_hahnOfAnalyticAt_of_not_exists _ _ hp1]; simp

/-- Compatibility of `hahnOfAnalyticAt` with `RatFunc.laurentAtFinite` on polynomials. -/
theorem hahnOfAnalyticAt_polynomial_shift (σ₀ : ℂ) (p : ℂ[X]) :
    hahnOfAnalyticAt 0 (fun u ↦ p.eval (σ₀ + u)) =
      HahnSeries.laurentToComplexHahn (RatFunc.laurentAtFinite σ₀
        (algebraMap ℂ[X] (RatFunc ℂ) p)) := by
  rw [show (fun u ↦ p.eval (σ₀ + u)) = fun u ↦ (p.taylor σ₀).eval u from
      funext fun u ↦ by rw [Polynomial.taylor_eval, add_comm],
    hahnOfAnalyticAt, taylorPS_polynomial_eval, RatFunc.laurentAtFinite_algebraMap,
    map_zero, HahnSeries.single_zero_one, one_mul]

/-- Compatibility of `hahnOfAnalyticAt` with `RatFunc.laurentAtInfty` on polynomials. -/
theorem hahnOfAnalyticAt_polynomial_rev (p : ℂ[X]) :
    hahnOfAnalyticAt (-(p.natDegree : ℤ) : ℂ)
        (fun u ↦ (∑ i ∈ Finset.range (p.natDegree + 1),
          Polynomial.monomial (p.natDegree - i) (p.coeff i)).eval u) =
      HahnSeries.laurentToComplexHahn (RatFunc.laurentAtInfty
        (algebraMap ℂ[X] (RatFunc ℂ) p)) := by
  set d := p.natDegree
  rw [hahnOfAnalyticAt, taylorPS_polynomial_eval, RatFunc.laurentAtInfty_algebraMap,
    show ((∑ i ∈ Finset.range (d + 1), Polynomial.monomial (d - i) (p.coeff i) : ℂ[X]) :
        PowerSeries ℂ) = ∑ i ∈ Finset.range (d + 1),
        (Polynomial.monomial (d - i) (p.coeff i) : PowerSeries ℂ) from
      map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) _ _,
    map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X, map_mul, map_pow, HahnSeries.ofPowerSeries_C,
    HahnSeries.ofPowerSeries_X, map_mul, map_pow, HahnSeries.C_apply,
    HahnSeries.laurentToComplexHahn_single, HahnSeries.laurentToComplexHahn_single,
    HahnSeries.single_pow, one_pow, HahnSeries.single_mul_single, HahnSeries.single_mul_single,
    one_mul, mul_one, map_zero, zero_add, ← map_nsmul, nsmul_eq_mul, mul_one,
    HahnSeries.laurentToComplexHahn_single,
    show HahnSeries.toLexComplex (-(d : ℤ) : ℂ) = HahnSeries.intToLexComplex (-(d : ℤ)) by
      simpa using toLexComplex_intCast (-(d : ℤ)), ← map_add]
  exact congrArg (fun x ↦ HahnSeries.single x (p.coeff i))
    (congrArg HahnSeries.intToLexComplex (by omega))

/-- Formal Nilsson polynomial attached to `∑ l, g l (exp w) * exp (α l * w) * w ^ k l`. -/
noncomputable def formalNilssonOfData (m : ℕ) (α : Fin m → ℂ) (k : Fin m → ℕ)
    (g : Fin m → ℂ → ℂ) : HahnSeries.NilssonRing :=
  ∑ l : Fin m, Polynomial.monomial (k l) (hahnOfAnalyticAt (α l) (g l))

/-- Definitional equality for `formalNilssonOfData`. -/
theorem formalNilssonOfData_def (m : ℕ) (α : Fin m → ℂ) (k : Fin m → ℕ) (g : Fin m → ℂ → ℂ) :
    formalNilssonOfData m α k g =
      ∑ l : Fin m, Polynomial.monomial (k l) (hahnOfAnalyticAt (α l) (g l)) := by rfl

/-- Concatenating two Nilsson representation tuples adds their formal Nilsson series. -/
theorem formalNilssonOfData_append {m₁ m₂ : ℕ}
    (α₁ : Fin m₁ → ℂ) (k₁ : Fin m₁ → ℕ) (g₁ : Fin m₁ → ℂ → ℂ)
    (α₂ : Fin m₂ → ℂ) (k₂ : Fin m₂ → ℕ) (g₂ : Fin m₂ → ℂ → ℂ) :
    formalNilssonOfData (m₁ + m₂) (Fin.append α₁ α₂) (Fin.append k₁ k₂) (Fin.append g₁ g₂) =
      formalNilssonOfData m₁ α₁ k₁ g₁ + formalNilssonOfData m₂ α₂ k₂ g₂ := by
  simp only [formalNilssonOfData_def, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- Scaling all analytic coefficient germs in `formalNilssonOfData` scales the formal series. -/
theorem formalNilssonOfData_const_mul {m : ℕ} (c : ℂ) (α : Fin m → ℂ) (k : Fin m → ℕ)
    (g : Fin m → ℂ → ℂ) :
    formalNilssonOfData m α k (fun l u ↦ c * g l u) = c • formalNilssonOfData m α k g := by
  simp only [formalNilssonOfData_def, hahnOfAnalyticAt_const_mul, Polynomial.smul_monomial,
    Finset.smul_sum]

private lemma exists_common_pos_of_finset {ι : Type*} (s : Finset ι) (P : ι → ℝ → Prop)
    (hmono : ∀ i ∈ s, ∀ δ₁ δ₂, δ₁ ≤ δ₂ → P i δ₂ → P i δ₁)
    (hex : ∀ i ∈ s, ∃ δ > 0, P i δ) : ∃ δ > 0, ∀ i ∈ s, P i δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | insert a s ha ih =>
    obtain ⟨δ₁, hδ₁, h1⟩ := hex a (Finset.mem_insert_self a s)
    obtain ⟨δ₂, hδ₂, h2⟩ := ih (fun i hi ↦ hmono i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hex i (Finset.mem_insert_of_mem hi))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hmono i (Finset.mem_insert_self i s) _ _ (min_le_left _ _) h1
    · exact hmono i (Finset.mem_insert_of_mem his) _ _ (min_le_right _ _) (h2 i his)

private lemma exists_normalForm_grouping {m : ℕ} (α : Fin m → ℂ) (k : Fin m → ℕ)
    (g : Fin m → ℂ → ℂ) (hg : ∀ l, AnalyticAt ℂ (g l) 0) :
    ∃ (keys : Finset (ℕ × ℝ × ℝ)) (α_base : (ℕ × ℝ × ℝ) → ℂ) (G : (ℕ × ℝ × ℝ) → ℂ → ℂ),
      (∀ c ∈ keys, AnalyticAt ℂ (G c) 0) ∧
      (∀ c ∈ keys, (Int.fract (α_base c).re, (α_base c).im) = c.2) ∧
      (∀ w : ℂ, ∑ l : Fin m, g l (Complex.exp w) * Complex.exp (α l * w) * w ^ k l =
        ∑ c ∈ keys, G c (Complex.exp w) * Complex.exp (α_base c * w) * w ^ c.1) ∧
      formalNilssonOfData m α k g =
        ∑ c ∈ keys, Polynomial.monomial c.1 (hahnOfAnalyticAt (α_base c) (G c)) ∧
      (∀ c ∈ keys, ∀ n : ℕ, ((formalNilssonOfData m α k g).coeff c.1).coeff
          (HahnSeries.toLexComplex (α_base c + (n : ℂ))) =
        iteratedDeriv n (G c) 0 / (n.factorial : ℂ)) := by
  classical
  let key (l : Fin m) : ℕ × ℝ × ℝ := (k l, Int.fract (α l).re, (α l).im)
  let keys : Finset (ℕ × ℝ × ℝ) := Finset.univ.image key
  let fiber (c : ℕ × ℝ × ℝ) : Finset (Fin m) := Finset.univ.filter (fun l ↦ key l = c)
  have hfib (c : ℕ × ℝ × ℝ) (hc : c ∈ keys) : (fiber c).Nonempty := by
    rcases Finset.mem_image.mp hc with ⟨l, _, rfl⟩
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, rfl⟩⟩
  let m₀ (c : ℕ × ℝ × ℝ) : ℤ :=
    if h : (fiber c).Nonempty then ((fiber c).image (fun l ↦ ⌊(α l).re⌋)).min' (h.image _) else 0
  let α_base (c : ℕ × ℝ × ℝ) : ℂ := ⟨(m₀ c : ℝ) + c.2.1, c.2.2⟩
  let shift (c : ℕ × ℝ × ℝ) (l : Fin m) : ℕ := (⌊(α l).re⌋ - m₀ c).toNat
  let G (c : ℕ × ℝ × ℝ) (u : ℂ) : ℂ := ∑ l ∈ fiber c, u ^ shift c l * g l u
  have hkey_prop (c : ℕ × ℝ × ℝ) (hc : c ∈ keys) :
      (Int.fract (α_base c).re, (α_base c).im) = c.2 := by
    rcases hfib c hc with ⟨l, hl⟩
    have hfr : c.2.1 = Int.fract (α l).re := by rw [← (Finset.mem_filter.mp hl).2]
    exact Prod.ext (by dsimp [α_base]; rw [Int.fract_intCast_add,
      Int.fract_eq_self.mpr ⟨hfr ▸ Int.fract_nonneg _, hfr ▸ Int.fract_lt_one _⟩]) rfl
  have hshift_eq (c : ℕ × ℝ × ℝ) (hc : c ∈ keys) (l : Fin m) (hl : l ∈ fiber c) :
      α l = α_base c + (shift c l : ℂ) := by
    have hm_le : m₀ c ≤ ⌊(α l).re⌋ := by
      simp only [m₀, hfib c hc, ↓reduceDIte]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hl)
    have hnat : ((shift c l : ℕ) : ℝ) = (⌊(α l).re⌋ : ℝ) - (m₀ c : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hm_le)
    have hfr : c.2.1 = Int.fract (α l).re := by rw [← (Finset.mem_filter.mp hl).2]
    have him : c.2.2 = (α l).im := by rw [← (Finset.mem_filter.mp hl).2]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.natCast_re, α_base, hnat, hfr, Int.fract]; ring
    · simp [α_base, him]
  have hform_eq : formalNilssonOfData m α k g =
      ∑ c ∈ keys, Polynomial.monomial c.1 (hahnOfAnalyticAt (α_base c) (G c)) := by
    rw [formalNilssonOfData_def, ← Finset.sum_fiberwise_of_maps_to (g := key) (t := keys)
      (fun l _ ↦ Finset.mem_image_of_mem key (Finset.mem_univ l))]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hmon : ∑ l ∈ fiber c, Polynomial.monomial (k l) (hahnOfAnalyticAt (α l) (g l)) =
        Polynomial.monomial c.1 (∑ l ∈ fiber c, hahnOfAnalyticAt (α l) (g l)) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun l hl ↦ by
        rw [show k l = c.1 by rw [← (Finset.mem_filter.mp hl).2]]
    rw [hmon, hahnOfAnalyticAt_sum (α_base c) (fiber c) (fun l u ↦ u ^ shift c l * g l u)
      (fun l _ ↦ (analyticAt_id.pow _).mul (hg l))]
    exact congrArg _ (Finset.sum_congr rfl fun l hl ↦ by
      rw [hahnOfAnalyticAt_pow_mul (α_base c) (shift c l) (hg l), ← hshift_eq c hc l hl])
  refine ⟨keys, α_base, G,
    fun c _ ↦ analyticAt_finset_sum (fiber c) _ fun l _ ↦ (analyticAt_id.pow _).mul (hg l),
    hkey_prop, fun w ↦ ?_, hform_eq, fun c hc n ↦ ?_⟩
  · rw [← Finset.sum_fiberwise_of_maps_to (g := key) (t := keys)
      (fun l _ ↦ Finset.mem_image_of_mem key (Finset.mem_univ l))]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    dsimp [G]; rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [show k l = c.1 by rw [← (Finset.mem_filter.mp hl).2], hshift_eq c hc l hl, add_mul,
      Complex.exp_add, Complex.exp_natCast_mul]; ring
  · rw [hform_eq, poly_sum_coeff, HahnSeries.coeff_sum, Finset.sum_eq_single c]
    · rw [Polynomial.coeff_monomial_same, coeff_hahnOfAnalyticAt_add_nat]
    · intro c' hc' hne
      by_cases hk : c'.1 = c.1
      · rw [hk, Polynomial.coeff_monomial_same]
        refine coeff_hahnOfAnalyticAt_of_not_exists (α_base c') (G c') ?_
        rintro ⟨n', hn'⟩; apply hne
        have heq := congrArg HahnSeries.ofLexComplex hn'
        simp only [HahnSeries.ofLexComplex_toLexComplex] at heq
        have hre : (α_base c).re + ((n : ℤ) : ℝ) = (α_base c').re + ((n' : ℤ) : ℝ) := by
          simpa using congrArg Complex.re heq
        have him : (α_base c).im = (α_base c').im := by simpa using congrArg Complex.im heq
        have hfr : Int.fract (α_base c).re = Int.fract (α_base c').re := by
          rw [← Int.fract_add_intCast _ n, hre, Int.fract_add_intCast]
        exact Prod.ext hk (by
          rw [← hkey_prop c' hc', ← hkey_prop c hc]; exact Prod.ext hfr.symm him.symm)
      · rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm hk), HahnSeries.coeff_zero]
    · intro hnot; exact (hnot hc).elim

/-! ### 3. Finite-Difference Oscillatory Lemma and Exact Order Equality -/

/-- **Finite-Difference Oscillatory Lemma**: if `∑ β ∈ s, c β * exp (I * (β * x)) → 0` as
`x → -∞`, then every coefficient `c β` vanishes. -/
theorem tendsto_oscillatory_sum_zero_imp (s : Finset ℝ) (c : ℝ → ℂ)
    (hlim : Filter.Tendsto
      (fun x : ℝ ↦ ∑ β ∈ s, c β * Complex.exp (Complex.I * ((β : ℂ) * (x : ℂ))))
      Filter.atBot (nhds 0)) :
    ∀ β ∈ s, c β = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => intro β hβ; exact (Finset.notMem_empty β hβ).elim
  | insert β₀ s' hβ₀ ih =>
    let h (x : ℝ) : ℂ :=
      ∑ β ∈ insert β₀ s', c β * Complex.exp (Complex.I * ((β : ℂ) * (x : ℂ)))
    let δ : ℝ := Real.pi / (1 + ∑ β ∈ s', |β - β₀|)
    have hden_pos : 0 < 1 + ∑ β ∈ s', |β - β₀| := by
      linarith [Finset.sum_nonneg fun β (_ : β ∈ s') ↦ abs_nonneg (β - β₀)]
    have hδ_pos : 0 < δ := div_pos Real.pi_pos hden_pos
    have hshift : Filter.Tendsto (fun x : ℝ ↦ x - δ) Filter.atBot Filter.atBot :=
      Filter.tendsto_atBot.mpr fun b ↦
        (Filter.eventually_le_atBot (b + δ)).mono fun x hx ↦ by linarith
    let α₀ : ℂ := Complex.exp (-Complex.I * ((β₀ : ℂ) * (δ : ℂ)))
    have hdiff_lim : Filter.Tendsto (fun x : ℝ ↦ h (x - δ) - α₀ * h x) Filter.atBot (nhds 0) := by
      have hsub := (hlim.comp hshift).sub (hlim.const_mul α₀)
      rwa [mul_zero, sub_zero] at hsub
    let c' (β : ℝ) : ℂ := (Complex.exp (-Complex.I * ((β : ℂ) * (δ : ℂ))) - α₀) * c β
    have hdiff_eq (x : ℝ) : h (x - δ) - α₀ * h x =
        ∑ β ∈ s', c' β * Complex.exp (Complex.I * ((β : ℂ) * (x : ℂ))) := by
      have hexp_s (β : ℝ) : Complex.exp (Complex.I * ((β : ℂ) * ((x - δ : ℝ) : ℂ))) =
          Complex.exp (-Complex.I * ((β : ℂ) * (δ : ℂ))) *
            Complex.exp (Complex.I * ((β : ℂ) * (x : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      dsimp [h, c', α₀]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hβ₀,
        hexp_s β₀, show c β₀ * _ - _ = 0 by ring, zero_add]
      exact Finset.sum_congr rfl fun β _ ↦ by rw [hexp_s β]; ring
    have hc'_zero := ih c' (by simpa only [hdiff_eq] using hdiff_lim)
    have hs'_zero : ∀ β ∈ s', c β = 0 := fun β hβ ↦ by
      refine (mul_eq_zero.mp (hc'_zero β hβ)).resolve_left fun heq ↦ ?_
      rcases Complex.exp_eq_exp_iff_exists_int.mp (sub_eq_zero.mp heq) with ⟨n, hn⟩
      have him : -(β * δ) = -(β₀ * δ) + (n : ℝ) * (2 * Real.pi) := by
        have h' := congrArg Complex.im hn; simp at h'; linarith
      have habs_eq : |β - β₀| * δ = |(n : ℝ)| * (2 * Real.pi) := by
        have h1 := congrArg abs (show (β₀ - β) * δ = (n : ℝ) * (2 * Real.pi) by linarith)
        rwa [abs_mul, abs_mul, abs_of_pos hδ_pos, abs_of_pos (by positivity : 0 < 2 * Real.pi),
          abs_sub_comm] at h1
      have hpos : 0 < |β - β₀| * δ :=
        mul_pos (abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hβ₀ (h ▸ hβ))) hδ_pos
      have hlt_pi : |β - β₀| * δ < Real.pi := by
        have hle := Finset.single_le_sum (fun b _ ↦ abs_nonneg (b - β₀)) hβ
        dsimp [δ]; rw [mul_div_assoc', div_lt_iff₀ hden_pos]; nlinarith [Real.pi_pos]
      have h1 : (0 : ℤ) < |n| := by
        have hr : (0 : ℝ) < ((|n| : ℤ) : ℝ) := by rw [Int.cast_abs]; nlinarith [Real.pi_pos]
        exact_mod_cast hr
      have h2 : |n| < (1 : ℤ) := by
        have hr : ((|n| : ℤ) : ℝ) < (1 : ℝ) := by rw [Int.cast_abs]; nlinarith [Real.pi_pos]
        exact_mod_cast hr
      omega
    have hβ₀_zero : c β₀ = 0 := by
      have hnorm0 : Filter.Tendsto (fun x : ℝ ↦ ‖h x‖) Filter.atBot (nhds 0) := by
        simpa [h] using hlim.norm
      have hnorm : Filter.Tendsto (fun _ : ℝ ↦ ‖c β₀‖) Filter.atBot (nhds 0) :=
        hnorm0.congr fun x ↦ by
          dsimp [h]; rw [Finset.sum_insert hβ₀,
            Finset.sum_eq_zero (fun β hβ ↦ by rw [hs'_zero β hβ, zero_mul]), add_zero, norm_mul,
            Complex.norm_exp, show (Complex.I * ((β₀ : ℂ) * (x : ℂ))).re = 0 by simp,
            Real.exp_zero, mul_one]
      exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hnorm)
    intro β hβ
    rcases Finset.mem_insert.mp hβ with rfl | hβ'
    · exact hβ₀_zero
    · exact hs'_zero β hβ'

private lemma norm_exp_lt_of_mem_strip {R' θ₁ θ₂ δ : ℝ} (hδ : 0 < δ) {w : ℂ}
    (hw : w ∈ sectorStrip (min R' (Real.log (δ / 2))) θ₁ θ₂) : ‖Complex.exp w‖ < δ := by
  rw [mem_sectorStrip] at hw; rw [Complex.norm_exp]
  have h1 := Real.exp_lt_exp.mpr (lt_of_lt_of_le hw.1 (min_le_right _ _))
  rw [Real.exp_log (by positivity)] at h1; linarith

private lemma pow_norm_le_exp_bound {ε Θ : ℝ} (hε : 0 < ε) (hΘ : 0 ≤ Θ) (k : ℕ) {w : ℂ}
    (hre : w.re ≤ 0) (him : |w.im| ≤ Θ) :
    ‖w‖ ^ k ≤ (((k.factorial : ℝ) / ε ^ k) * Real.exp (ε * Θ)) * Real.exp (-ε * w.re) := by
  have hnorm_w : ‖w‖ ≤ -w.re + Θ := by
    linarith [Complex.norm_le_abs_re_add_abs_im w, abs_of_nonpos hre]
  have hfact := Real.pow_div_factorial_le_exp (ε * (-w.re + Θ))
    (mul_nonneg hε.le (by linarith)) k
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)), mul_pow] at hfact
  calc ‖w‖ ^ k ≤ (-w.re + Θ) ^ k := pow_le_pow_left₀ (norm_nonneg w) hnorm_w k
    _ = ε ^ k * (-w.re + Θ) ^ k / ε ^ k := (mul_div_cancel_left₀ _ (pow_pos hε k).ne').symm
    _ ≤ Real.exp (ε * (-w.re + Θ)) * (k.factorial : ℝ) / ε ^ k := by gcongr
    _ = _ := by rw [show ε * (-w.re + Θ) = ε * Θ + (-ε * w.re) by ring, Real.exp_add]; ring

private lemma analyticOrderAt_eq_nat_of_ne_top {g : ℂ → ℂ} (h : analyticOrderAt g 0 ≠ ⊤) :
    analyticOrderAt g 0 = (analyticOrderNatAt g 0 : ℕ∞) := by
  simp [analyticOrderNatAt, ENat.natCast_toNat h]

private lemma lex_le_re {a b : HahnSeries.LexComplex} (h : a ≤ b) :
    (HahnSeries.ofLexComplex a).re ≤ (HahnSeries.ofLexComplex b).re := by
  rcases HahnSeries.LexAddPair.le_iff.mp h with h | ⟨h, _⟩
  · exact le_of_lt (by simpa using h)
  · exact le_of_eq (by simpa using h)

private lemma exists_radius_of_eventually_nhds {P : ℂ → Prop} (h : ∀ᶠ u in 𝓝 (0 : ℂ), P u) :
    ∃ δ > 0, ∀ u : ℂ, ‖u‖ < δ → P u := by
  rcases Metric.eventually_nhds_iff.mp h with ⟨δ, hδ, H⟩
  exact ⟨δ, hδ, fun u hu ↦ H (by simpa [dist_zero_right] using hu)⟩

private lemma hahnOfAnalyticAt_eq_zero_iff_analyticOrderAt_top {α : ℂ} {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0) : hahnOfAnalyticAt α g = 0 ↔ analyticOrderAt g 0 = ⊤ := by
  refine ⟨fun h0 ↦ by_contra fun hne ↦ ?_,
    fun htop ↦ by rw [hahnOfAnalyticAt_congr_nhds α (analyticOrderAt_eq_top.mp htop),
      hahnOfAnalyticAt_zero]⟩
  set d := analyticOrderNatAt g 0
  have hd_ne := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hg).mp
    (analyticOrderAt_eq_nat_of_ne_top hne)).2
  have hc := congrArg (fun x : HahnSeries.ComplexHahn ↦
    x.coeff (HahnSeries.toLexComplex (α + (d : ℂ)))) h0
  rw [coeff_hahnOfAnalyticAt_add_nat, HahnSeries.coeff_zero, div_eq_zero_iff] at hc
  exact hd_ne (hc.resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)))

private lemma order_hahnOfAnalyticAt {α : ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hne : hahnOfAnalyticAt α g ≠ 0) :
    (hahnOfAnalyticAt α g).order = HahnSeries.toLexComplex (α + (analyticOrderNatAt g 0 : ℂ)) := by
  have hnot : analyticOrderAt g 0 ≠ ⊤ :=
    fun htop ↦ hne ((hahnOfAnalyticAt_eq_zero_iff_analyticOrderAt_top hg).mpr htop)
  set d := analyticOrderNatAt g 0
  obtain ⟨hzero, hd_ne⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hg).mp
    (analyticOrderAt_eq_nat_of_ne_top hnot)
  have htop_eq : (hahnOfAnalyticAt α g).orderTop =
      (HahnSeries.toLexComplex (α + (d : ℂ)) : WithTop HahnSeries.LexComplex) := by
    refine le_antisymm
      (HahnSeries.orderTop_le_of_coeff_ne_zero <| by
        rw [coeff_hahnOfAnalyticAt_add_nat]
        exact div_ne_zero hd_ne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)))
      (HahnSeries.le_orderTop_iff_forall.mpr fun p hp ↦ ?_)
    have hp_lt : p < HahnSeries.toLexComplex (α + (d : ℂ)) := by exact_mod_cast hp
    by_cases hex : ∃ n : ℕ, p = HahnSeries.toLexComplex (α + (n : ℂ))
    · rcases hex with ⟨n, rfl⟩; rw [coeff_hahnOfAnalyticAt_add_nat]
      have hlt : n < d := by
        rcases HahnSeries.LexAddPair.lt_iff.mp hp_lt with h1 | ⟨_, h2⟩
        · have hre : α.re + (n : ℝ) < α.re + (d : ℝ) := by simpa using h1
          exact (Nat.cast_lt (α := ℝ)).mp (by linarith)
        · exfalso; simp at h2
      rw [hzero n hlt, zero_div]
    · exact coeff_hahnOfAnalyticAt_of_not_exists α g hex
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne] at htop_eq
  exact WithTop.coe_injective htop_eq

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, Filter.Tendsto (F i) Filter.atBot (nhds 0)) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, F i x) Filter.atBot (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma exists_active_reduced_rep {σ : OnePoint ℂ} {R' θ₁ θ₂ : ℝ} {f : ℂ → ℂ}
    {m : ℕ} {α : Fin m → ℂ} {k : Fin m → ℕ} {g : Fin m → ℂ → ℂ}
    (hg : ∀ l, AnalyticAt ℂ (g l) 0)
    (hrep : ∀ w ∈ sectorStrip R' θ₁ θ₂,
      f (sectorMap σ w) = ∑ l : Fin m, g l (Complex.exp w) * Complex.exp (α l * w) * w ^ k l)
    (hP : formalNilssonOfData m α k g ≠ 0) :
    ∃ (active : Finset (ℕ × ℝ × ℝ)) (γ : (ℕ × ℝ × ℝ) → ℂ) (H : (ℕ × ℝ × ℝ) → ℂ → ℂ)
      (R₁ : ℝ), active.Nonempty ∧ R₁ ≤ R' ∧
      (∀ c ∈ active, AnalyticAt ℂ (H c) 0 ∧ H c 0 ≠ 0) ∧
      (∀ c₁ ∈ active, ∀ c₂ ∈ active, c₁.1 = c₂.1 → γ c₁ = γ c₂ → c₁ = c₂) ∧
      (∀ c ∈ active, HahnSeries.nilssonValReal (formalNilssonOfData m α k g) ≤ (γ c).re) ∧
      (∃ c₀ ∈ active, (γ c₀).re = HahnSeries.nilssonValReal (formalNilssonOfData m α k g)) ∧
      (∀ w ∈ sectorStrip R₁ θ₁ θ₂,
        f (sectorMap σ w) =
          ∑ c ∈ active, H c (Complex.exp w) * Complex.exp (γ c * w) * w ^ c.1) := by
  classical
  set P := formalNilssonOfData m α k g with hP_def
  obtain ⟨keys, α_base, G, hG_an, hkey_prop, hfun_eq, hform_eq, hcoeff_eq⟩ :=
    exists_normalForm_grouping α k g hg
  let active := keys.filter (fun c ↦ hahnOfAnalyticAt (α_base c) (G c) ≠ 0)
  have hactive_ne : active.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; apply hP; rw [hP_def, hform_eq]
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    have h0 : hahnOfAnalyticAt (α_base c) (G c) = 0 := by
      by_contra hne; exact Finset.notMem_empty c (hemp ▸ Finset.mem_filter.mpr ⟨hc, hne⟩)
    rw [h0, Polynomial.monomial_zero_right]
  let d (c : ℕ × ℝ × ℝ) : ℕ := analyticOrderNatAt (G c) 0
  let γ (c : ℕ × ℝ × ℝ) : ℂ := α_base c + (d c : ℂ)
  have hex_H (c : ℕ × ℝ × ℝ) : ∃ Hc : ℂ → ℂ, (c ∈ active →
      AnalyticAt ℂ Hc 0 ∧ Hc 0 ≠ 0 ∧ ∀ᶠ u in 𝓝 (0 : ℂ), G c u = u ^ d c * Hc u) := by
    by_cases hc : c ∈ active
    · have hnot : analyticOrderAt (G c) 0 ≠ ⊤ := fun htop ↦ (Finset.mem_filter.mp hc).2
        ((hahnOfAnalyticAt_eq_zero_iff_analyticOrderAt_top
          (hG_an c (Finset.mem_filter.mp hc).1)).mpr htop)
      obtain ⟨Hc, h1, h2, h3⟩ :=
        ((hG_an c (Finset.mem_filter.mp hc).1).analyticOrderNatAt_eq_iff hnot).mp rfl
      exact ⟨Hc, fun _ ↦ ⟨h1, h2, h3.mono fun u hu ↦ by simpa [sub_zero, smul_eq_mul] using hu⟩⟩
    · exact ⟨0, fun h ↦ (hc h).elim⟩
  let H (c : ℕ × ℝ × ℝ) : ℂ → ℂ := Classical.choose (hex_H c)
  have hH_spec (c : ℕ × ℝ × ℝ) (hc : c ∈ active) := Classical.choose_spec (hex_H c) hc
  obtain ⟨δ, hδ, hδ_all⟩ := exists_common_pos_of_finset keys
    (fun c δ ↦ ∀ u : ℂ, ‖u‖ < δ → if c ∈ active then G c u = u ^ d c * H c u else G c u = 0)
    (fun _ _ _ _ hle h u hu ↦ h u (lt_of_lt_of_le hu hle))
    (fun c hc ↦ by
      by_cases hca : c ∈ active
      · obtain ⟨δ, hδ, H⟩ := exists_radius_of_eventually_nhds (hH_spec c hca).2.2
        exact ⟨δ, hδ, fun u hu ↦ by simp only [hca, ↓reduceIte]; exact H u hu⟩
      · have h0 : hahnOfAnalyticAt (α_base c) (G c) = 0 :=
          by_contra fun hne ↦ hca (Finset.mem_filter.mpr ⟨hc, hne⟩)
        obtain ⟨δ, hδ, H⟩ := exists_radius_of_eventually_nhds (analyticOrderAt_eq_top.mp
          ((hahnOfAnalyticAt_eq_zero_iff_analyticOrderAt_top (hG_an c hc)).mp h0))
        exact ⟨δ, hδ, fun u hu ↦ by simp only [hca, ↓reduceIte]; exact H u hu⟩)
  have hval_le (c : ℕ × ℝ × ℝ) (hc : c ∈ active) : HahnSeries.nilssonValReal P ≤ (γ c).re := by
    have hc_keys := (Finset.mem_filter.mp hc).1
    have hnot : analyticOrderAt (G c) 0 ≠ ⊤ := fun htop ↦ (Finset.mem_filter.mp hc).2
      ((hahnOfAnalyticAt_eq_zero_iff_analyticOrderAt_top (hG_an c hc_keys)).mpr htop)
    have hd_ne := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hG_an c hc_keys)).mp
      (analyticOrderAt_eq_nat_of_ne_top hnot)).2
    have hPcoeff_ne : ((P.coeff c.1).coeff (HahnSeries.toLexComplex (γ c))) ≠ 0 := by
      dsimp [γ]; rw [hP_def, hcoeff_eq c hc_keys (d c)]
      exact div_ne_zero hd_ne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d c)))
    have hk_supp : c.1 ∈ P.support :=
      Polynomial.mem_support_iff.mpr fun h0 ↦ hPcoeff_ne (by simp [h0])
    have hord2 : (P.coeff c.1).order ≤ HahnSeries.toLexComplex (γ c) := by
      have htop := HahnSeries.orderTop_le_of_coeff_ne_zero hPcoeff_ne
      rwa [← HahnSeries.order_eq_orderTop_of_ne_zero (Polynomial.mem_support_iff.mp hk_supp),
        WithTop.coe_le_coe] at htop
    simpa [HahnSeries.nilssonValReal_def] using
      lex_le_re ((HahnSeries.nilssonLexOrder_le_order hk_supp).trans hord2)
  refine ⟨active, γ, H, min R' (Real.log (δ / 2)), hactive_ne, min_le_left _ _,
    fun c hc ↦ ⟨(hH_spec c hc).1, (hH_spec c hc).2.1⟩, fun c₁ hc₁ c₂ hc₂ hk hγ ↦ ?_, hval_le, ?_,
    fun w hw ↦ ?_⟩
  · have hre : (α_base c₁).re + ((d c₁ : ℤ) : ℝ) = (α_base c₂).re + ((d c₂ : ℤ) : ℝ) := by
      simpa [γ] using congrArg Complex.re hγ
    have him : (α_base c₁).im = (α_base c₂).im := by simpa [γ] using congrArg Complex.im hγ
    have hfr : Int.fract (α_base c₁).re = Int.fract (α_base c₂).re := by
      rw [← Int.fract_add_intCast _ (d c₁), hre, Int.fract_add_intCast]
    exact Prod.ext hk (by
      rw [← hkey_prop c₁ (Finset.mem_filter.mp hc₁).1, ← hkey_prop c₂ (Finset.mem_filter.mp hc₂).1]
      exact Prod.ext hfr him)
  · obtain ⟨k₀, hk₀_supp, hk₀_ord⟩ := HahnSeries.exists_mem_support_order_eq_nilssonLexOrder hP
    have hlead_ne : (P.coeff k₀).coeff (HahnSeries.nilssonLexOrder P) ≠ 0 := by
      rw [← hk₀_ord]
      exact HahnSeries.coeff_order_eq_zero.not.mpr (Polynomial.mem_support_iff.mp hk₀_supp)
    rw [hP_def, hform_eq, poly_sum_coeff, HahnSeries.coeff_sum] at hlead_ne
    obtain ⟨c₀, hc₀_keys, hc₀_term⟩ := Finset.exists_ne_zero_of_sum_ne_zero hlead_ne
    have hk_eq : c₀.1 = k₀ := by_contra fun hne ↦ hc₀_term <| by
      rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm hne), HahnSeries.coeff_zero]
    rw [hk_eq, Polynomial.coeff_monomial_same] at hc₀_term
    have hc₀_act : c₀ ∈ active :=
      Finset.mem_filter.mpr ⟨hc₀_keys, fun h0 ↦ hc₀_term (by simp [h0])⟩
    have hle_lex : HahnSeries.toLexComplex (γ c₀) ≤ HahnSeries.nilssonLexOrder P := by
      have htop := HahnSeries.orderTop_le_of_coeff_ne_zero hc₀_term
      rwa [← HahnSeries.order_eq_orderTop_of_ne_zero (Finset.mem_filter.mp hc₀_act).2,
        order_hahnOfAnalyticAt (hG_an c₀ hc₀_keys) (Finset.mem_filter.mp hc₀_act).2,
        ← hform_eq, ← hP_def, WithTop.coe_le_coe] at htop
    exact ⟨c₀, hc₀_act, le_antisymm
      (by simpa [HahnSeries.nilssonValReal_def] using lex_le_re hle_lex) (hval_le c₀ hc₀_act)⟩
  · have hexp_lt : ‖Complex.exp w‖ < δ := norm_exp_lt_of_mem_strip hδ hw
    rw [hrep w (sectorStrip_mono (min_le_left _ _) hw), hfun_eq w,
      show ∑ c ∈ keys, G c (Complex.exp w) * Complex.exp (α_base c * w) * w ^ c.1 =
          ∑ c ∈ active, G c (Complex.exp w) * Complex.exp (α_base c * w) * w ^ c.1 from
        (Finset.sum_subset (Finset.filter_subset _ _) fun c hc hnot ↦ by
          have h0 := hδ_all c hc (Complex.exp w) hexp_lt
          split_ifs at h0 with hca
          · exact (hnot hca).elim
          · simp [h0]).symm]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hGeq := hδ_all c (Finset.mem_filter.mp hc).1 (Complex.exp w) hexp_lt
    simp only [hc, ↓reduceIte] at hGeq
    rw [hGeq]; dsimp [γ]; rw [add_mul, Complex.exp_add, Complex.exp_natCast_mul]; ring

private lemma not_tendsto_dom_ratio_zero_of_formalNilssonOfData_ne_zero
    {σ : OnePoint ℂ} {R' θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) {f : ℂ → ℂ}
    {m : ℕ} {α : Fin m → ℂ} {k : Fin m → ℕ} {g : Fin m → ℂ → ℂ}
    (hg : ∀ l, AnalyticAt ℂ (g l) 0)
    (hrep : ∀ w ∈ sectorStrip R' θ₁ θ₂,
      f (sectorMap σ w) = ∑ l : Fin m, g l (Complex.exp w) * Complex.exp (α l * w) * w ^ k l)
    (hP : formalNilssonOfData m α k g ≠ 0) :
    ∃ k_max : ℕ, ¬ Filter.Tendsto
      (fun x : ℝ ↦ f (sectorMap σ ⟨x, (θ₁ + θ₂) / 2⟩) /
        ((Real.exp (HahnSeries.nilssonValReal (formalNilssonOfData m α k g) * x) : ℂ) *
          (⟨x, (θ₁ + θ₂) / 2⟩ : ℂ) ^ k_max))
      Filter.atBot (nhds 0) := by
  classical
  set r₀ := HahnSeries.nilssonValReal (formalNilssonOfData m α k g)
  set θ₀ := (θ₁ + θ₂) / 2
  obtain ⟨active, γ, H, R₁, _, _, hH_an, hinj, hval_le, ⟨c₀, hc₀, hc₀_re⟩, hrep1⟩ :=
    exists_active_reduced_rep hg hrep hP
  let active_re := active.filter (fun c ↦ (γ c).re = r₀)
  have hactive_re_ne : active_re.Nonempty := ⟨c₀, Finset.mem_filter.mpr ⟨hc₀, hc₀_re⟩⟩
  let k_max : ℕ := (active_re.image Prod.fst).max' (hactive_re_ne.image _)
  let dom := active_re.filter (fun c ↦ c.1 = k_max)
  have hdom_sub : dom ⊆ active := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hdom_ne : dom.Nonempty := by
    obtain ⟨c, hc, hck⟩ := Finset.mem_image.mp
      (Finset.max'_mem (active_re.image Prod.fst) (hactive_re_ne.image _))
    exact ⟨c, Finset.mem_filter.mpr ⟨hc, hck⟩⟩
  refine ⟨k_max, fun hlim ↦ ?_⟩
  let w (x : ℝ) : ℂ := ⟨x, θ₀⟩
  have hw_mem : ∀ᶠ x : ℝ in Filter.atBot, w x ∈ sectorStrip R₁ θ₁ θ₂ :=
    (Filter.eventually_lt_atBot R₁).mono fun x hx ↦
      mem_sectorStrip.mpr ⟨hx, by dsimp [w, θ₀]; linarith, by dsimp [w, θ₀]; linarith⟩
  have hw_norm_ge : ∀ᶠ x : ℝ in Filter.atBot, 1 ≤ ‖w x‖ :=
    (Filter.eventually_le_atBot (-1 : ℝ)).mono fun x hx ↦
      (by rw [abs_of_nonpos (by linarith)]; linarith : (1 : ℝ) ≤ |x|).trans
        (Complex.abs_re_le_norm (w x))
  have hw_exp_zero : Filter.Tendsto (fun x : ℝ ↦ Complex.exp (w x)) Filter.atBot (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (by simpa [w, Complex.norm_exp] using Real.tendsto_exp_atBot)
  let osc (x : ℝ) : ℂ := ∑ c ∈ dom,
    (H c 0 * Complex.exp (γ c * (Complex.I * (θ₀ : ℂ)))) *
      Complex.exp (Complex.I * (((γ c).im : ℂ) * (x : ℂ)))
  have hterm_factor (c : ℕ × ℝ × ℝ) (x : ℝ) :
      (H c (Complex.exp (w x)) * Complex.exp (γ c * w x) * (w x) ^ c.1) /
        ((Real.exp (r₀ * x) : ℂ) * (w x) ^ k_max) =
      H c (Complex.exp (w x)) * ((Real.exp (((γ c).re - r₀) * x) : ℂ) *
        Complex.exp (γ c * (Complex.I * (θ₀ : ℂ))) *
        Complex.exp (Complex.I * (((γ c).im : ℂ) * (x : ℂ)))) *
        ((w x) ^ c.1 / (w x) ^ k_max) := by
    have hexp : Complex.exp (γ c * w x) / (Real.exp (r₀ * x) : ℂ) =
        (Real.exp (((γ c).re - r₀) * x) : ℂ) * Complex.exp (γ c * (Complex.I * (θ₀ : ℂ))) *
          Complex.exp (Complex.I * (((γ c).im : ℂ) * (x : ℂ))) := by
      rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_sub, ← Complex.exp_add,
        ← Complex.exp_add]; congr 1
      have hw_sp : w x = (x : ℂ) + Complex.I * (θ₀ : ℂ) := by apply Complex.ext <;> simp [w]
      conv_lhs => rw [hw_sp, mul_add]; arg 1; arg 1; arg 1; rw [← Complex.re_add_im (γ c)]
      push_cast; ring
    calc _ = H c (Complex.exp (w x)) * (Complex.exp (γ c * w x) / (Real.exp (r₀ * x) : ℂ)) *
            ((w x) ^ c.1 / (w x) ^ k_max) := by ring
      _ = _ := by rw [hexp]
  have hnorm_I (c : ℕ × ℝ × ℝ) (x : ℝ) :
      ‖Complex.exp (Complex.I * (((γ c).im : ℂ) * (x : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp, show (Complex.I * (((γ c).im : ℂ) * (x : ℂ))).re = 0 by simp,
      Real.exp_zero]
  have hdom_diff : Filter.Tendsto (fun x : ℝ ↦ ∑ c ∈ dom,
      ((H c (Complex.exp (w x)) * Complex.exp (γ c * w x) * (w x) ^ c.1) /
          ((Real.exp (r₀ * x) : ℂ) * (w x) ^ k_max) -
        (H c 0 * Complex.exp (γ c * (Complex.I * (θ₀ : ℂ)))) *
          Complex.exp (Complex.I * (((γ c).im : ℂ) * (x : ℂ))))) Filter.atBot (nhds 0) := by
    refine tendsto_finset_sum_zero dom _ fun c hcd ↦ ?_
    have hre_eq : (γ c).re = r₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hcd).1).2
    have hk_eq : c.1 = k_max := (Finset.mem_filter.mp hcd).2
    have hsub0 : Filter.Tendsto (fun x : ℝ ↦ ‖H c (Complex.exp (w x)) - H c 0‖ *
        ‖Complex.exp (γ c * (Complex.I * (θ₀ : ℂ)))‖) Filter.atBot (nhds (0 : ℝ)) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp (by
        simpa using ((hH_an c (hdom_sub hcd)).1.continuousAt.tendsto.comp hw_exp_zero).sub_const
          (H c 0))).mul_const ‖Complex.exp (γ c * (Complex.I * (θ₀ : ℂ)))‖
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (hsub0.congr' (hw_norm_ge.mono fun x hx ↦ ?_))
    dsimp only; rw [hterm_factor c x, hre_eq, sub_self, zero_mul, Real.exp_zero,
      Complex.ofReal_one, one_mul, hk_eq,
      div_self (pow_ne_zero k_max (norm_pos_iff.mp (by linarith))), mul_one,
      show H c (Complex.exp (w x)) * (Complex.exp (γ c * (Complex.I * (θ₀ : ℂ))) *
          Complex.exp (Complex.I * (((γ c).im : ℂ) * (x : ℂ)))) -
        H c 0 * Complex.exp (γ c * (Complex.I * (θ₀ : ℂ))) *
          Complex.exp (Complex.I * (((γ c).im : ℂ) * (x : ℂ))) =
        (H c (Complex.exp (w x)) - H c 0) * Complex.exp (γ c * (Complex.I * (θ₀ : ℂ))) *
          Complex.exp (Complex.I * (((γ c).im : ℂ) * (x : ℂ))) by ring,
      norm_mul, norm_mul, hnorm_I, mul_one]
  have hrest_zero : Filter.Tendsto (fun x : ℝ ↦ ∑ c ∈ active \ dom,
      (H c (Complex.exp (w x)) * Complex.exp (γ c * w x) * (w x) ^ c.1) /
        ((Real.exp (r₀ * x) : ℂ) * (w x) ^ k_max)) Filter.atBot (nhds 0) := by
    refine tendsto_finset_sum_zero (active \ dom) _ fun c hcr ↦ ?_
    obtain ⟨hc, hcd⟩ := Finset.mem_sdiff.mp hcr
    have hH_bdd : ∀ᶠ x : ℝ in Filter.atBot, ‖H c (Complex.exp (w x))‖ ≤ ‖H c 0‖ + 1 :=
      (((hH_an c hc).1.continuousAt.tendsto.comp hw_exp_zero).eventually
        (Metric.ball_mem_nhds (H c 0) zero_lt_one)).mono fun x hx ↦ by
          change dist _ _ < 1 at hx; rw [dist_eq_norm] at hx
          dsimp only [Function.comp_apply] at hx
          linarith [norm_sub_norm_le (H c (Complex.exp (w x))) (H c 0)]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    by_cases hre_eq : (γ c).re = r₀
    · have hcar : c ∈ active_re := Finset.mem_filter.mpr ⟨hc, hre_eq⟩
      have hk_lt : c.1 < k_max :=
        lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.fst hcar))
          fun heq ↦ hcd (Finset.mem_filter.mpr ⟨hcar, heq⟩)
      have hinv0 : Filter.Tendsto (fun x : ℝ ↦
          ((‖H c 0‖ + 1) * ‖Complex.exp (γ c * (Complex.I * (θ₀ : ℂ)))‖) * (-x)⁻¹)
          Filter.atBot (nhds 0) := by
        simpa using (tendsto_inv_atTop_zero.comp Filter.tendsto_neg_atBot_atTop).const_mul
          ((‖H c 0‖ + 1) * ‖Complex.exp (γ c * (Complex.I * (θ₀ : ℂ)))‖)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv0
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [hw_norm_ge, hH_bdd, Filter.eventually_le_atBot (-1 : ℝ)] with x hx hHx hx1
      rw [hterm_factor c x, hre_eq, sub_self, zero_mul, Real.exp_zero, Complex.ofReal_one,
        one_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_pow, norm_pow, hnorm_I, mul_one]
      have hpow_div : ‖w x‖ ^ c.1 / ‖w x‖ ^ k_max ≤ (-x)⁻¹ := by
        have hpos : 0 < ‖w x‖ := by linarith
        have hwx_ge : -x ≤ ‖w x‖ := by
          have h1 := Complex.abs_re_le_norm (w x); rwa [abs_of_nonpos (by linarith)] at h1
        refine (div_le_iff₀ (pow_pos hpos k_max) |>.mpr ?_).trans (inv_anti₀ (by linarith) hwx_ge)
        calc ‖w x‖ ^ c.1 = ‖w x‖⁻¹ * ‖w x‖ ^ (c.1 + 1) := by
              rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
          _ ≤ ‖w x‖⁻¹ * ‖w x‖ ^ k_max :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hk_lt) (inv_nonneg.mpr hpos.le)
      gcongr
    · have hδ : 0 < (γ c).re - r₀ := sub_pos.mpr (lt_of_le_of_ne (hval_le c hc) (Ne.symm hre_eq))
      let M : ℝ := (‖H c 0‖ + 1) * ‖Complex.exp (γ c * (Complex.I * (θ₀ : ℂ)))‖ *
        (((c.1.factorial : ℝ) / (((γ c).re - r₀) / 2) ^ c.1) *
          Real.exp ((((γ c).re - r₀) / 2) * |θ₀|))
      have hup : Filter.Tendsto (fun x : ℝ ↦ M * Real.exp ((((γ c).re - r₀) / 2) * x))
          Filter.atBot (nhds 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atBot (half_pos hδ) Filter.tendsto_id)).const_mul M
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [hw_norm_ge, hH_bdd, Filter.eventually_le_atBot (0 : ℝ)] with x hx hHx hx0
      rw [hterm_factor c x, norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_pow,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hnorm_I, mul_one]
      have hpb := pow_norm_le_exp_bound (half_pos hδ) (abs_nonneg θ₀) c.1
        (w := w x) hx0 (le_refl |θ₀|)
      calc _ ≤ (‖H c 0‖ + 1) * (Real.exp (((γ c).re - r₀) * x) *
              ‖Complex.exp (γ c * (Complex.I * (θ₀ : ℂ)))‖) *
              ((((c.1.factorial : ℝ) / (((γ c).re - r₀) / 2) ^ c.1) *
                Real.exp ((((γ c).re - r₀) / 2) * |θ₀|)) *
                Real.exp (-(((γ c).re - r₀) / 2) * x)) := by
            gcongr; exact (div_le_self (pow_nonneg (norm_nonneg _) _) (one_le_pow₀ hx)).trans
              (by simpa [w] using hpb)
        _ = M * (Real.exp (((γ c).re - r₀) * x) * Real.exp (-(((γ c).re - r₀) / 2) * x)) := by
            dsimp [M]; ring
        _ = M * Real.exp ((((γ c).re - r₀) / 2) * x) := by rw [← Real.exp_add]; congr 2; ring
  have hdiff : Filter.Tendsto
      (fun x : ℝ ↦ f (sectorMap σ (w x)) / ((Real.exp (r₀ * x) : ℂ) * (w x) ^ k_max) - osc x)
      Filter.atBot (nhds 0) := by
    have hadd := hdom_diff.add hrest_zero; rw [add_zero] at hadd
    refine hadd.congr' (hw_mem.mono fun x hx ↦ ?_); dsimp only [osc]
    rw [hrep1 (w x) hx, Finset.sum_div, ← Finset.sum_sdiff hdom_sub, Finset.sum_sub_distrib]; ring
  have hlim' : Filter.Tendsto
      (fun x : ℝ ↦ f (sectorMap σ (w x)) / ((Real.exp (r₀ * x) : ℂ) * (w x) ^ k_max))
      Filter.atBot (nhds 0) := hlim
  have hosc_lim : Filter.Tendsto osc Filter.atBot (nhds 0) := by
    simpa only [sub_sub_cancel, sub_self] using hlim'.sub hdiff
  have hfreq_inj : Set.InjOn (fun c ↦ (γ c).im) (dom : Set (ℕ × ℝ × ℝ)) := fun c₁ hc₁ c₂ hc₂ him ↦
    hinj c₁ (hdom_sub hc₁) c₂ (hdom_sub hc₂)
      ((Finset.mem_filter.mp hc₁).2.trans (Finset.mem_filter.mp hc₂).2.symm)
      (Complex.ext ((Finset.mem_filter.mp (Finset.mem_filter.mp hc₁).1).2.trans
        (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).1).2.symm) him)
  let coeff_f (β : ℝ) : ℂ :=
    if h : ∃ c ∈ dom, (γ c).im = β then
      H (Classical.choose h) 0 * Complex.exp (γ (Classical.choose h) * (Complex.I * (θ₀ : ℂ)))
    else 0
  let freqs : Finset ℝ := dom.image (fun c ↦ (γ c).im)
  have hosc_eq : osc = fun x : ℝ ↦
      ∑ β ∈ freqs, coeff_f β * Complex.exp (Complex.I * ((β : ℂ) * (x : ℂ))) := funext fun x ↦ by
    dsimp [osc, freqs]; rw [Finset.sum_image hfreq_inj]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hex : ∃ c' ∈ dom, (γ c').im = (γ c).im := ⟨c, hc, rfl⟩
    simp only [coeff_f, hex, ↓reduceDIte]
    rw [hfreq_inj (Classical.choose_spec hex).1 hc (Classical.choose_spec hex).2]
  obtain ⟨c_d, hc_d⟩ := hdom_ne
  have hc0 := tendsto_oscillatory_sum_zero_imp freqs coeff_f (hosc_eq ▸ hosc_lim)
    (γ c_d).im (Finset.mem_image_of_mem (fun c ↦ (γ c).im) hc_d)
  have hex : ∃ c' ∈ dom, (γ c').im = (γ c_d).im := ⟨c_d, hc_d, rfl⟩
  simp only [coeff_f, hex, ↓reduceDIte] at hc0
  rw [hfreq_inj (Classical.choose_spec hex).1 hc_d (Classical.choose_spec hex).2] at hc0
  exact mul_ne_zero (hH_an c_d (hdom_sub hc_d)).2 (Complex.exp_ne_zero _) hc0

/-- Exact vanishing criterion for `formalNilssonOfData` on a nonempty-angle strip (`θ₁ < θ₂`). -/
theorem formalNilssonOfData_eq_zero_iff {σ : OnePoint ℂ} {R' θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂)
    {f : ℂ → ℂ} {m : ℕ} {α : Fin m → ℂ} {k : Fin m → ℕ} {g : Fin m → ℂ → ℂ}
    (hg : ∀ l, AnalyticAt ℂ (g l) 0)
    (hrep : ∀ w ∈ sectorStrip R' θ₁ θ₂,
      f (sectorMap σ w) = ∑ l : Fin m, g l (Complex.exp w) * Complex.exp (α l * w) * w ^ k l) :
    formalNilssonOfData m α k g = 0 ↔
      ∃ R'' ≤ R', ∀ w ∈ sectorStrip R'' θ₁ θ₂, f (sectorMap σ w) = 0 := by
  constructor
  · intro h0
    obtain ⟨keys, α_base, G, hG_an, _, hfun_eq, _, hcoeff_eq⟩ :=
      exists_normalForm_grouping α k g hg
    obtain ⟨δ, hδ, hδ_eq⟩ := exists_common_pos_of_finset keys
      (fun c δ ↦ ∀ u : ℂ, ‖u‖ < δ → G c u = 0)
      (fun _ _ _ _ hle h u hu ↦ h u (lt_of_lt_of_le hu hle))
      (fun c hc ↦ exists_radius_of_eventually_nhds <| analyticOrderAt_eq_top.mp <|
        by_contra fun hne ↦ by
          set d := analyticOrderNatAt (G c) 0
          have hd_ne := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hG_an c hc)).mp
            (analyticOrderAt_eq_nat_of_ne_top hne)).2
          have hci := hcoeff_eq c hc d
          rw [h0, Polynomial.coeff_zero, HahnSeries.coeff_zero, eq_comm, div_eq_zero_iff] at hci
          exact hd_ne (hci.resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))))
    refine ⟨min R' (Real.log (δ / 2)), min_le_left _ _, fun w hw ↦ ?_⟩
    rw [hrep w (sectorStrip_mono (min_le_left _ _) hw), hfun_eq w]
    exact Finset.sum_eq_zero fun c hc ↦ by
      rw [hδ_eq c hc (Complex.exp w) (norm_exp_lt_of_mem_strip hδ hw), zero_mul, zero_mul]
  · rintro ⟨R'', _, hzero⟩; by_contra hP
    obtain ⟨k_max, hnot⟩ := not_tendsto_dom_ratio_zero_of_formalNilssonOfData_ne_zero hθ hg hrep hP
    refine hnot (tendsto_const_nhds.congr' ((Filter.eventually_lt_atBot R'').mono fun x hx ↦ ?_))
    dsimp only
    rw [hzero _ (mem_sectorStrip.mpr ⟨hx, by simp; linarith, by simp; linarith⟩), zero_div]

/-- Exact equality `nilssonOrder = HahnSeries.nilssonValReal` for nonzero Nilsson expansions. -/
theorem nilssonOrder_eq_nilssonValReal_of_rep {σ : OnePoint ℂ} {R R' θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂)
    (hR' : R' ≤ R) {f : ℂ → ℂ} {m : ℕ} {α : Fin m → ℂ} {k : Fin m → ℕ} {g : Fin m → ℂ → ℂ}
    (hg : ∀ l, AnalyticAt ℂ (g l) 0)
    (hrep : ∀ w ∈ sectorStrip R' θ₁ θ₂,
      f (sectorMap σ w) = ∑ l : Fin m, g l (Complex.exp w) * Complex.exp (α l * w) * w ^ k l)
    (hP : formalNilssonOfData m α k g ≠ 0) :
    nilssonOrder σ R θ₁ θ₂ f = HahnSeries.nilssonValReal (formalNilssonOfData m α k g) := by
  classical
  set r₀ := HahnSeries.nilssonValReal (formalNilssonOfData m α k g)
  have hub : ∀ ν ∈ nilssonGrowthSet σ R θ₁ θ₂ f, ν ≤ r₀ := fun ν hν ↦ by_contra fun hlt ↦ by
    push Not at hlt; rcases mem_nilssonGrowthSet.mp hν with ⟨R_ν, _, C, _, hbound⟩
    obtain ⟨k_max, hnot⟩ := not_tendsto_dom_ratio_zero_of_formalNilssonOfData_ne_zero hθ hg hrep hP
    apply hnot; rw [tendsto_zero_iff_norm_tendsto_zero]
    have hup : Filter.Tendsto (fun x : ℝ ↦ C * Real.exp ((ν - r₀) * x)) Filter.atBot (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atBot (sub_pos.mpr hlt) Filter.tendsto_id)).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Filter.eventually_lt_atBot R_ν, Filter.eventually_le_atBot (-1 : ℝ)] with
        x hxR hx1
    set w : ℂ := ⟨x, (θ₁ + θ₂) / 2⟩
    have hpow_ge : 1 ≤ ‖w‖ ^ k_max := one_le_pow₀ <|
      (by rw [abs_of_nonpos (by linarith)]; linarith : (1 : ℝ) ≤ |x|).trans
        (Complex.abs_re_le_norm w)
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow]
    calc ‖f (sectorMap σ w)‖ / (Real.exp (r₀ * x) * ‖w‖ ^ k_max)
        ≤ (C * Real.exp (ν * x)) / (Real.exp (r₀ * x) * 1) := by
          gcongr; simpa [w] using hbound w
            (mem_sectorStrip.mpr ⟨hxR, by dsimp [w]; linarith, by dsimp [w]; linarith⟩)
      _ = C * Real.exp ((ν - r₀) * x) := by
          rw [mul_one, mul_div_assoc, ← Real.exp_sub]; congr 2; ring
  have hmem_eps : ∀ ε > 0, r₀ - ε ∈ nilssonGrowthSet σ R θ₁ θ₂ f := fun ε hε ↦ by
    obtain ⟨active, γ, H, R₁, _, hR₁, hH_an, _, hval_le, _, hrep1⟩ :=
      exists_active_reduced_rep hg hrep hP
    let Θ : ℝ := max |θ₁| |θ₂|
    have hΘ_nn : 0 ≤ Θ := le_max_of_le_left (abs_nonneg θ₁)
    have hterm_b : ∀ c ∈ active, ∃ R_c ≤ R₁, ∃ C_c > 0, ∀ w ∈ sectorStrip R_c θ₁ θ₂,
        ‖H c (Complex.exp w) * Complex.exp (γ c * w) * w ^ c.1‖ ≤
          C_c * Real.exp ((r₀ - ε) * w.re) := fun c hc ↦ by
      obtain ⟨δ, hδ, hδ_b⟩ := exists_radius_of_eventually_nhds
        ((hH_an c hc).1.continuousAt.tendsto.eventually (Metric.ball_mem_nhds (H c 0) zero_lt_one))
      let M : ℝ := (‖H c 0‖ + 1) * Real.exp (|(γ c).im| * Θ) *
        (((c.1.factorial : ℝ) / ε ^ c.1) * Real.exp (ε * Θ))
      refine ⟨min (min R₁ 0) (Real.log (δ / 2)), le_trans (min_le_left _ _) (min_le_left _ _), M,
        by dsimp [M]; positivity, fun w hw ↦ ?_⟩
      have hw' := mem_sectorStrip.mp hw
      have hw_neg : w.re < 0 := lt_of_lt_of_le hw'.1 (le_trans (min_le_left _ _) (min_le_right _ _))
      have hH_le : ‖H c (Complex.exp w)‖ ≤ ‖H c 0‖ + 1 := by
        have hlt := hδ_b (Complex.exp w) (norm_exp_lt_of_mem_strip hδ hw)
        change dist _ _ < 1 at hlt; rw [dist_eq_norm] at hlt
        linarith [norm_sub_norm_le (H c (Complex.exp w)) (H c 0)]
      have him_abs : |w.im| ≤ Θ := abs_le.mpr
        ⟨by linarith [neg_le_neg (le_max_left |θ₁| |θ₂|), neg_abs_le θ₁, hw'.2.1],
         by linarith [le_max_right |θ₁| |θ₂|, le_abs_self θ₂, hw'.2.2]⟩
      have hexp_b : ‖Complex.exp (γ c * w)‖ ≤
          Real.exp (|(γ c).im| * Θ) * Real.exp (r₀ * w.re) := by
        rw [Complex.norm_exp, Complex.mul_re, ← Real.exp_add]; apply Real.exp_le_exp.mpr
        have h1 : -((γ c).im * w.im) ≤ |(γ c).im| * |w.im| := by
          simpa [abs_mul] using neg_le_abs ((γ c).im * w.im)
        linarith [mul_le_mul_of_nonneg_left him_abs (abs_nonneg (γ c).im),
          mul_le_mul_of_nonpos_right (hval_le c hc) hw_neg.le]
      have hpow_b := pow_norm_le_exp_bound hε hΘ_nn c.1 hw_neg.le him_abs
      calc ‖H c (Complex.exp w) * Complex.exp (γ c * w) * w ^ c.1‖
          = ‖H c (Complex.exp w)‖ * ‖Complex.exp (γ c * w)‖ * ‖w‖ ^ c.1 := by
            rw [norm_mul, norm_mul, norm_pow]
        _ ≤ (‖H c 0‖ + 1) * (Real.exp (|(γ c).im| * Θ) * Real.exp (r₀ * w.re)) *
              ((((c.1.factorial : ℝ) / ε ^ c.1) * Real.exp (ε * Θ)) * Real.exp (-ε * w.re)) := by
            gcongr
        _ = M * (Real.exp (r₀ * w.re) * Real.exp (-ε * w.re)) := by dsimp [M]; ring
        _ = M * Real.exp ((r₀ - ε) * w.re) := by rw [← Real.exp_add]; congr 2; ring
    have hsum_b : ∀ s : Finset (ℕ × ℝ × ℝ), s ⊆ active → ∃ R_s ≤ R₁, ∃ C_s > 0,
        ∀ w ∈ sectorStrip R_s θ₁ θ₂,
          ‖∑ c ∈ s, H c (Complex.exp w) * Complex.exp (γ c * w) * w ^ c.1‖ ≤
            C_s * Real.exp ((r₀ - ε) * w.re) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty =>
        exact fun _ ↦ ⟨R₁, le_rfl, 1, zero_lt_one, fun _ _ ↦ by simp [(Real.exp_pos _).le]⟩
      | insert a s ha ih =>
        intro hs
        obtain ⟨Ra, hRa, Ca, hCa, hba⟩ := hterm_b a (hs (Finset.mem_insert_self a s))
        obtain ⟨Rs, hRs, Cs, hCs, hbs⟩ := ih fun c hc ↦ hs (Finset.mem_insert_of_mem hc)
        refine ⟨min Ra Rs, le_trans (min_le_left _ _) hRa, Ca + Cs, add_pos hCa hCs, fun w hw ↦ ?_⟩
        rw [Finset.sum_insert ha, add_mul]
        exact (norm_add_le _ _).trans (add_le_add (hba w (sectorStrip_mono (min_le_left _ _) hw))
          (hbs w (sectorStrip_mono (min_le_right _ _) hw)))
    obtain ⟨R_all, hR_all, C_all, hC_all, hball⟩ := hsum_b active (Finset.Subset.refl _)
    exact mem_nilssonGrowthSet.mpr ⟨R_all, le_trans hR_all (le_trans hR₁ hR'), C_all, hC_all,
      fun w hw ↦ by rw [hrep1 w (sectorStrip_mono hR_all hw)]; exact hball w hw⟩
  rw [nilssonOrder_def]
  refine le_antisymm (csSup_le ⟨r₀ - 1, hmem_eps 1 zero_lt_one⟩ hub) (by_contra fun hlt ↦ ?_)
  push Not at hlt
  linarith [le_csSup ⟨r₀, hub⟩
    (hmem_eps ((r₀ - sSup (nilssonGrowthSet σ R θ₁ θ₂ f)) / 2) (half_pos (sub_pos.mpr hlt)))]

end PaperLib.SiegelShidlovsky
