module

public import PaperLib.Analysis.SpecialFunctions.HolderGamma.DiffAlg
public import Mathlib.Analysis.Calculus.LogDeriv

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Algebraic Transfer of Differential Algebraicity and Transcendence

Building on `PaperLib.Analysis.SpecialFunctions.HolderGamma.DiffAlg`, this module embeds
holomorphic germs on a connected open domain `U ⊆ ℂ` into `FractionRing (PowerSeries ℂ)` via formal
Taylor series and establishes transfer of differential algebraicity and transcendence under
nontrivial bivariate polynomial composition, inversion, and logarithmic differentiation.

## Main declarations

* `Complex.IsDiffAlgOn.of_mvPolynomial_comp`, `Complex.IsDiffTransOn.mvPolynomial_comp`.
* `Complex.isDiffAlgOn_inv_iff`, `Complex.isDiffTransOn_inv_iff`, `Complex.IsDiffTransOn.inv`.
* `Complex.isDiffAlgOn_logDeriv_iff`, `Complex.isDiffTransOn_logDeriv_iff`,
  `Complex.IsDiffTransOn.logDeriv`.

## References

* Sebastian Eterović, Adele Padgett, *Some equations involving the gamma function*,
  arXiv:2310.01658 (2023) (source licensed under CC BY 4.0).
-/
public section
open Filter Set Topology
open scoped Polynomial PowerSeries
namespace Complex
private abbrev PS := PowerSeries ℂ

private abbrev FK := FractionRing (PowerSeries ℂ)

private theorem ps_algebraMap_ne_zero {b : PS} (hb : b ≠ 0) : algebraMap PS FK b ≠ 0 := by
  rw [← map_zero (algebraMap PS FK)]; exact (IsFractionRing.injective PS FK).ne hb

private theorem ratFunc_algebraMap_ne_zero {p : Polynomial ℂ} (hp : p ≠ 0) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) p ≠ 0 := by
  rw [← map_zero (algebraMap (Polynomial ℂ) (RatFunc ℂ))]
  exact (RatFunc.algebraMap_injective ℂ).ne hp

private theorem exists_mul_C_eq_map {n : ℕ} (Q : MvPolynomial (Fin (n + 1)) (RatFunc ℂ)) :
    ∃ (D : Polynomial ℂ) (P : MvPolynomial (Fin (n + 1)) (Polynomial ℂ)),
      D ≠ 0 ∧ MvPolynomial.map (algebraMap (Polynomial ℂ) (RatFunc ℂ)) P =
        MvPolynomial.C (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) * Q := by
  classical
  let D : Polynomial ℂ := ∏ d ∈ Q.support, (Q.coeff d).denom
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ RatFunc.denom_ne_zero _
  have hdvd : ∀ d ∈ Q.support, (Q.coeff d).denom ∣ D := fun _ hd ↦ Finset.dvd_prod_of_mem _ hd
  let q : (Fin (n + 1) →₀ ℕ) → Polynomial ℂ :=
    fun d ↦ if hd : d ∈ Q.support then (hdvd d hd).choose else 0
  have hq : ∀ d ∈ Q.support, D = (Q.coeff d).denom * q d := fun d hd ↦ by
    simp only [q, dite_eq_left hd]; exact (hdvd d hd).choose_spec
  let P := ∑ d ∈ Q.support, MvPolynomial.monomial d ((Q.coeff d).num * q d)
  refine ⟨D, P, hD, ?_⟩; ext d; rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
  by_cases hd : d ∈ Q.support
  · have hc : P.coeff d = (Q.coeff d).num * q d := by
      simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single d (fun _ _ h ↦ ite_eq_right h.symm) (fun h ↦ False.elim (h hd)),
        ite_eq_left rfl]
    have hne := ratFunc_algebraMap_ne_zero (RatFunc.denom_ne_zero (Q.coeff d))
    rw [hc, map_mul, hq d hd, map_mul]
    calc algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q.coeff d).num *
            algebraMap (Polynomial ℂ) (RatFunc ℂ) (q d)
        = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q.coeff d).denom *
            (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q.coeff d).num /
              algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q.coeff d).denom) *
            algebraMap (Polynomial ℂ) (RatFunc ℂ) (q d) := by rw [mul_div_cancel₀ _ hne]
      _ = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q.coeff d).denom *
            algebraMap (Polynomial ℂ) (RatFunc ℂ) (q d) * Q.coeff d := by
            rw [RatFunc.num_div_denom]; ring
  · have hc : P.coeff d = 0 := by
      simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      exact Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun h : d = b ↦ hd (h.symm ▸ hb)
    rw [hc, MvPolynomial.notMem_support_iff.mp hd, map_zero, mul_zero]

private noncomputable def fracDeriv (x : FK) : FK :=
  Localization.liftOn x
    (fun a b ↦
      algebraMap PS FK (PowerSeries.derivative a * b.val - a * PowerSeries.derivative b.val) /
        (algebraMap PS FK b.val) ^ 2)
    (by
      intro a₁ a₂ b₁ b₂ h; rw [Localization.r_iff_exists] at h; obtain ⟨c, hc⟩ := h
      have heq : a₁ * b₂.val = a₂ * b₁.val :=
        mul_left_cancel₀ (nonZeroDivisors.ne_zero c.property) (by linear_combination hc)
      have hd : PowerSeries.derivative a₁ * b₂.val + a₁ * PowerSeries.derivative b₂.val =
          PowerSeries.derivative a₂ * b₁.val + a₂ * PowerSeries.derivative b₁.val := by
        have h1 := congrArg PowerSeries.derivative heq
        simp only [Derivation.leibniz, smul_eq_mul] at h1; linear_combination h1
      have hnum :
          (PowerSeries.derivative a₁ * b₁.val - a₁ * PowerSeries.derivative b₁.val) * b₂.val ^ 2 =
          (PowerSeries.derivative a₂ * b₂.val - a₂ * PowerSeries.derivative b₂.val) *
            b₁.val ^ 2 := by
        linear_combination b₁.val * b₂.val * hd - PowerSeries.derivative b₁.val * b₂.val * heq -
          PowerSeries.derivative b₂.val * b₁.val * heq
      rw [div_eq_div_iff
        (pow_ne_zero 2 (ps_algebraMap_ne_zero (nonZeroDivisors.ne_zero b₁.property)))
        (pow_ne_zero 2 (ps_algebraMap_ne_zero (nonZeroDivisors.ne_zero b₂.property)))]
      simpa only [map_mul, map_pow] using congrArg (algebraMap PS FK) hnum)

private theorem fracDeriv_algebraMap (a : PS) :
    fracDeriv (algebraMap PS FK a) = algebraMap PS FK (PowerSeries.derivative a) := by
  change Localization.liftOn (Localization.mk a 1) _ _ = _; rw [Localization.liftOn_mk]; simp

private theorem fracDeriv_zero : fracDeriv 0 = 0 := by simpa using fracDeriv_algebraMap 0

private theorem fracDeriv_one : fracDeriv 1 = 0 := by
  simpa [PowerSeries.derivative_one] using fracDeriv_algebraMap 1

private theorem fracDeriv_add (x y : FK) : fracDeriv (x + y) = fracDeriv x + fracDeriv y := by
  induction x, y using Localization.induction_on₂ with | H p q =>
  rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩; rw [Localization.add_mk]
  have hb₁ := ps_algebraMap_ne_zero (nonZeroDivisors.ne_zero b₁.property)
  have hb₂ := ps_algebraMap_ne_zero (nonZeroDivisors.ne_zero b₂.property)
  simp only [fracDeriv, Localization.liftOn_mk, Submonoid.coe_mul, map_add, map_sub, map_mul,
    Derivation.leibniz, smul_eq_mul]; field_simp [hb₁, hb₂]; ring

private theorem fracDeriv_mul (x y : FK) :
    fracDeriv (x * y) = x * fracDeriv y + y * fracDeriv x := by
  induction x, y using Localization.induction_on₂ with | H p q =>
  rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩; rw [Localization.mk_mul]
  have hb₁ := ps_algebraMap_ne_zero (nonZeroDivisors.ne_zero b₁.property)
  have hb₂ := ps_algebraMap_ne_zero (nonZeroDivisors.ne_zero b₂.property)
  have h1 : Localization.mk a₁ b₁ = algebraMap PS FK a₁ / algebraMap PS FK b₁.val := by
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
  have h2 : Localization.mk a₂ b₂ = algebraMap PS FK a₂ / algebraMap PS FK b₂.val := by
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
  simp only [fracDeriv, Localization.liftOn_mk]; rw [h1, h2]
  simp only [Submonoid.coe_mul, map_add, map_sub, map_mul, Derivation.leibniz, smul_eq_mul]
  field_simp [hb₁, hb₂]; ring

private theorem fracDeriv_inv (x : FK) : fracDeriv x⁻¹ = -(x⁻¹ ^ 2) * fracDeriv x := by
  by_cases hx : x = 0; · simp [hx, fracDeriv_zero]
  have h := fracDeriv_mul x x⁻¹; rw [mul_inv_cancel₀ hx, fracDeriv_one] at h
  rw [show fracDeriv x⁻¹ = x⁻¹ * (x * fracDeriv x⁻¹) by
    rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul], eq_neg_of_add_eq_zero_left h.symm]; ring

private theorem fracDeriv_pow (x : FK) (n : ℕ) :
    fracDeriv (x ^ n) = (n : FK) * x ^ (n - 1) * fracDeriv x := by
  induction n with
  | zero => simp [fracDeriv_one]
  | succ n ih =>
    rw [pow_succ, fracDeriv_mul, ih]; cases n with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; rw [pow_succ x k]; ring

private def closedSubfield (M : IntermediateField ℂ FK) : IntermediateField ℂ FK where
  carrier := {a : FK | a ∈ M ∧ fracDeriv a ∈ M}
  mul_mem' ha hb := ⟨M.mul_mem ha.1 hb.1, by
    rw [fracDeriv_mul]; exact M.add_mem (M.mul_mem ha.1 hb.2) (M.mul_mem hb.1 ha.2)⟩
  one_mem' := ⟨M.one_mem, by rw [fracDeriv_one]; exact M.zero_mem⟩
  add_mem' ha hb := ⟨M.add_mem ha.1 hb.1, by rw [fracDeriv_add]; exact M.add_mem ha.2 hb.2⟩
  zero_mem' := ⟨M.zero_mem, by rw [fracDeriv_zero]; exact M.zero_mem⟩
  inv_mem' _ ha := ⟨M.inv_mem ha.1, by
    rw [fracDeriv_inv]; exact M.mul_mem (M.neg_mem (M.pow_mem (M.inv_mem ha.1) 2)) ha.2⟩
  algebraMap_mem' c := ⟨M.algebraMap_mem c, by
    rw [IsScalarTower.algebraMap_apply ℂ PS FK, fracDeriv_algebraMap]
    change algebraMap PS FK (PowerSeries.derivative (PowerSeries.C c)) ∈ M; simp⟩

private theorem fracDeriv_mem_of_isAlgebraic {M₁ M₂ : IntermediateField ℂ FK}
    (hM : ∀ a ∈ M₁, a ∈ M₂ ∧ fracDeriv a ∈ M₂) {u : FK} (hu₂ : u ∈ M₂) (halg : IsAlgebraic M₁ u) :
    fracDeriv u ∈ M₂ := by
  let μ : Polynomial M₁ := minpoly M₁ u
  have hpos : 0 < μ.natDegree := minpoly.natDegree_pos halg.isIntegral
  have hne : μ.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr hpos.ne'
  have hlt : μ.derivative.natDegree < μ.natDegree := Polynomial.natDegree_derivative_lt hpos.ne'
  have haeval_zero : Polynomial.aeval u (μ.map (algebraMap M₁ FK)) = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_map] using minpoly.aeval M₁ u
  have hderiv_ne : Polynomial.aeval u (μ.derivative.map (algebraMap M₁ FK)) ≠ 0 := fun h0 ↦
    hlt.not_ge (Polynomial.natDegree_le_of_dvd
      (minpoly.dvd M₁ u (by simpa [Polynomial.aeval_def, Polynomial.eval₂_map] using h0)) hne)
  have hdiff : fracDeriv (Polynomial.aeval u (μ.map (algebraMap M₁ FK))) =
      (∑ i ∈ μ.support, fracDeriv (μ.coeff i : FK) * u ^ i) +
        Polynomial.aeval u (μ.derivative.map (algebraMap M₁ FK)) * fracDeriv u := by
    have heq : Polynomial.aeval u (μ.map (algebraMap M₁ FK)) =
        ∑ i ∈ μ.support, (μ.coeff i : FK) * u ^ i := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum]
      simp [Polynomial.sum_def]
    have hderiv : Polynomial.aeval u (μ.derivative.map (algebraMap M₁ FK)) =
        ∑ i ∈ μ.support, (μ.coeff i : FK) * ((i : FK) * u ^ (i - 1)) := by
      have hmap : μ.map (algebraMap M₁ FK) =
          ∑ i ∈ μ.support, Polynomial.monomial i (μ.coeff i : FK) := by
        conv_lhs => rw [μ.as_sum_support_C_mul_X_pow]; rw [Polynomial.map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Polynomial.C_mul_X_pow_eq_monomial]
      rw [← Polynomial.derivative_map, hmap, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [Polynomial.derivative_monomial, Polynomial.aeval_monomial]; ring
    have hsum_d : ∀ (s : Finset ℕ) (f : ℕ → FK),
        fracDeriv (∑ i ∈ s, f i) = ∑ i ∈ s, fracDeriv (f i) := fun s f ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp [fracDeriv_zero]
      | insert i s hi ih => rw [Finset.sum_insert hi, fracDeriv_add, ih, Finset.sum_insert hi]
    rw [heq, hderiv, hsum_d, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [fracDeriv_mul, fracDeriv_pow]; ring
  rw [haeval_zero, fracDeriv_zero] at hdiff
  have hsum_mem : (∑ i ∈ μ.support, fracDeriv (μ.coeff i : FK) * u ^ i) ∈ M₂ :=
    M₂.sum_mem fun i _ ↦ M₂.mul_mem (hM (μ.coeff i) (μ.coeff i).property).2 (M₂.pow_mem hu₂ i)
  have hderiv_mem : Polynomial.aeval u (μ.derivative.map (algebraMap M₁ FK)) ∈ M₂ := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    exact M₂.sum_mem fun i _ ↦
      M₂.mul_mem (hM (μ.derivative.coeff i) (μ.derivative.coeff i).property).1 (M₂.pow_mem hu₂ i)
  rw [show fracDeriv u = -(∑ i ∈ μ.support, fracDeriv (μ.coeff i : FK) * u ^ i) /
      Polynomial.aeval u (μ.derivative.map (algebraMap M₁ FK)) by
    rw [eq_div_iff hderiv_ne]; linear_combination hdiff.symm]
  exact M₂.div_mem (M₂.neg_mem hsum_mem) hderiv_mem

private theorem analyticAt_iteratedDeriv {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) (k : ℕ) :
    AnalyticAt ℂ (iteratedDeriv k f) z₀ := by
  induction k with | zero => simpa using hf | succ _ ih => simpa [iteratedDeriv_succ] using ih.deriv

private noncomputable def taylorSeries (z₀ : ℂ) (f : ℂ → ℂ) : PS :=
  PowerSeries.mk fun n ↦ iteratedDeriv n f z₀ / (n.factorial : ℂ)

private noncomputable def taylorK (z₀ : ℂ) (f : ℂ → ℂ) : FK := algebraMap PS FK (taylorSeries z₀ f)

private theorem taylorSeries_const (z₀ c : ℂ) : taylorSeries z₀ (fun _ ↦ c) = PowerSeries.C c := by
  ext n; cases n <;> simp [taylorSeries, PowerSeries.coeff_C, iteratedDeriv_const]

private theorem taylorSeries_id (z₀ : ℂ) :
    taylorSeries z₀ id = PowerSeries.C z₀ + PowerSeries.X := by
  ext n; simp only [taylorSeries, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C,
    PowerSeries.coeff_X]
  match n with
  | 0 | 1 => simp
  | n + 2 =>
    rw [show n + 2 = (n + 1) + 1 by omega, iteratedDeriv_succ',
      show deriv (id : ℂ → ℂ) = fun _ ↦ 1 by ext; simp, iteratedDeriv_const]; simp

private theorem taylorSeries_add {z₀ : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀)
    (hg : AnalyticAt ℂ g z₀) :
    taylorSeries z₀ (fun z ↦ f z + g z) = taylorSeries z₀ f + taylorSeries z₀ g := by
  ext n; simp only [taylorSeries, map_add, PowerSeries.coeff_mk]
  change iteratedDeriv n (f + g) z₀ / (n.factorial : ℂ) = _
  rw [iteratedDeriv_add (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top), add_div]

private theorem taylorSeries_mul {z₀ : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀)
    (hg : AnalyticAt ℂ g z₀) :
    taylorSeries z₀ (fun z ↦ f z * g z) = taylorSeries z₀ f * taylorSeries z₀ g := by
  ext n; simp only [taylorSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  change iteratedDeriv n (f * g) z₀ / (n.factorial : ℂ) = _
  rw [iteratedDeriv_mul (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top), Finset.sum_div,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      (iteratedDeriv i f z₀ / (i.factorial : ℂ)) * (iteratedDeriv j g z₀ / (j.factorial : ℂ)))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hbin : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) = (n.factorial : ℂ) :=
    by exact_mod_cast
      Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnkf : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hnf, hkf, hnkf]
  linear_combination iteratedDeriv k f z₀ * iteratedDeriv (n - k) g z₀ * hbin

private theorem derivative_taylorSeries (z₀ : ℂ) (f : ℂ → ℂ) :
    PowerSeries.derivative (taylorSeries z₀ f) = taylorSeries z₀ (deriv f) := by
  ext n; simp only [taylorSeries, PowerSeries.coeff_derivative, PowerSeries.coeff_mk,
    iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [h1, (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : ℂ) ≠ 0)]

private theorem iterate_fracDeriv_taylorK (z₀ : ℂ) (f : ℂ → ℂ) (k : ℕ) :
    fracDeriv^[k] (taylorK z₀ f) = taylorK z₀ (iteratedDeriv k f) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, taylorK, fracDeriv_algebraMap,
      derivative_taylorSeries, ← taylorK, ih, iteratedDeriv_succ']

private theorem analyticAt_mvPolynomial_eval {ι : Type*} {z₀ : ℂ} {v : ι → ℂ → ℂ}
    (hv : ∀ i, AnalyticAt ℂ (v i) z₀) (P : MvPolynomial ι ℂ) :
    AnalyticAt ℂ (fun z ↦ MvPolynomial.eval (fun i ↦ v i z) P) z₀ := by
  induction P using MvPolynomial.induction_on with
  | C _ => simpa using analyticAt_const
  | add _ _ ha hb => exact (ha.add hb).congr (Eventually.of_forall fun _ ↦ by simp)
  | mul_X _ i ha => exact (ha.mul (hv i)).congr (Eventually.of_forall fun _ ↦ by simp)

private theorem analyticAt_eval_option {z₀ : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) {n : ℕ}
    (P : MvPolynomial (Option (Fin (n + 1))) ℂ) :
    AnalyticAt ℂ (fun z ↦ MvPolynomial.eval (Option.elim' z fun k : Fin (n + 1) ↦
      iteratedDeriv k.val f z) P) z₀ :=
  (analyticAt_mvPolynomial_eval (v := Option.elim' id fun k : Fin (n + 1) ↦ iteratedDeriv k.val f)
    (fun i ↦ by cases i with | none => exact analyticAt_id
                             | some k => exact analyticAt_iteratedDeriv hf k.val) P).congr
    (Eventually.of_forall fun z ↦ congrArg (MvPolynomial.eval · P) (by ext (_ | _) <;> rfl))

private theorem taylorK_mvPolynomial_eval {ι : Type*} {z₀ : ℂ} {v : ι → ℂ → ℂ}
    (hv : ∀ i, AnalyticAt ℂ (v i) z₀) (P : MvPolynomial ι ℂ) :
    taylorK z₀ (fun z ↦ MvPolynomial.eval (fun i ↦ v i z) P) =
      MvPolynomial.aeval (fun i ↦ taylorK z₀ (v i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [taylorK, taylorSeries_const, IsScalarTower.algebraMap_apply ℂ PS FK]
  | add a b ha hb =>
    simp only [map_add]; rw [taylorK, taylorSeries_add (analyticAt_mvPolynomial_eval hv a)
      (analyticAt_mvPolynomial_eval hv b), map_add, ← taylorK, ← taylorK, ha, hb]
  | mul_X a i ha =>
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_X]
    rw [taylorK, taylorSeries_mul (analyticAt_mvPolynomial_eval hv a) (hv i),
      map_mul, ← taylorK, ← taylorK, ha]

private theorem taylorK_eq_zero_iff {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h U) :
    taylorK z₀ h = 0 ↔ ∀ z ∈ U, h z = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hvan ↦ ?_⟩
  · have hps : taylorSeries z₀ h = 0 := IsFractionRing.injective PS FK (by simpa [taylorK] using h0)
    have hiter (n : ℕ) : iteratedDeriv n h z₀ = 0 := by
      have hc := congrArg (PowerSeries.coeff n) hps
      simp only [taylorSeries, PowerSeries.coeff_mk, map_zero, div_eq_zero_iff] at hc
      exact hc.resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    exact hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn.isPreconnected hz₀
      (analyticOrderAt_eq_top.mp (ENat.eq_top_iff_forall_ge.mpr fun n ↦
        (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hh z₀ hz₀)).mpr fun m _ ↦ hiter m))
  · have hev : h =ᶠ[𝓝 z₀] 0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hz₀, hvan⟩
    simp [taylorK, show taylorSeries z₀ h = 0 by
      ext n; simp [taylorSeries, (hev.iteratedDeriv n).eq_of_nhds]]

private theorem transcendental_taylorK_id (z₀ : ℂ) : Transcendental ℂ (taylorK z₀ id) := by
  rw [transcendental_iff_injective]; intro p q hpq
  have h0 : Polynomial.aeval (taylorK z₀ id) (p - q) = 0 := by simp [hpq]
  have h1 : algebraMap PS FK (Polynomial.aeval (PowerSeries.C z₀ + PowerSeries.X) (p - q)) = 0 := by
    rw [← Polynomial.aeval_algebraMap_apply]; simpa [taylorK, taylorSeries_id] using h0
  have h2 : Polynomial.aeval (PowerSeries.C z₀ + PowerSeries.X) (p - q) = 0 :=
    IsFractionRing.injective PS FK (by simpa using h1)
  have h4 : (p - q).comp (Polynomial.X + Polynomial.C z₀) = 0 :=
    Polynomial.coe_injective (R := ℂ) (by
      rw [Polynomial.coe_zero, ← h2]; induction (p - q) using Polynomial.induction_on' with
      | add _ _ ha hb => simp [Polynomial.add_comp, ha, hb]
      | monomial _ _ => simp [Polynomial.monomial_comp, Polynomial.aeval_monomial, add_comm])
  have h5 : (p - q).comp ((Polynomial.X + Polynomial.C z₀).comp
      (Polynomial.X - Polynomial.C z₀)) = 0 := by
    rw [← Polynomial.comp_assoc, h4, Polynomial.zero_comp]
  have h6 : (Polynomial.X + Polynomial.C z₀).comp (Polynomial.X - Polynomial.C z₀) = Polynomial.X :=
    by simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
  rw [h6, Polynomial.comp_X] at h5; exact sub_eq_zero.mp h5

private noncomputable def baseField (z₀ : ℂ) : IntermediateField ℂ FK :=
  IntermediateField.adjoin ℂ {taylorK z₀ id}

private noncomputable def ratEmbed (z₀ : ℂ) : RatFunc ℂ →+* FK :=
  (algebraMap (baseField z₀) FK).comp
    (RatFunc.algEquivOfTranscendental (taylorK z₀ id) (transcendental_taylorK_id z₀)).toRingHom

private theorem ratEmbed_algebraMap (z₀ : ℂ) (p : Polynomial ℂ) :
    ratEmbed z₀ (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) = Polynomial.aeval (taylorK z₀ id) p := by
  change ((RatFunc.algEquivOfTranscendental (taylorK z₀ id) (transcendental_taylorK_id z₀))
    (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) : FK) = _
  rw [RatFunc.algEquivOfTranscendental_algebraMap]
  induction p using Polynomial.induction_on' with
  | add _ _ ha hb => rw [map_add, map_add, IntermediateField.coe_add, ha, hb]
  | monomial _ _ => simp [Polynomial.aeval_monomial]

private theorem baseField_le_closedSubfield {z₀ : ℂ} {M : IntermediateField ℂ FK}
    (hx : taylorK z₀ id ∈ M) : baseField z₀ ≤ closedSubfield M := by
  rw [baseField, IntermediateField.adjoin_le_iff]; intro y hy; rw [Set.mem_singleton_iff] at hy
  subst hy; refine ⟨hx, ?_⟩
  rw [taylorK, taylorSeries_id, fracDeriv_algebraMap, map_add, PowerSeries.derivative_C,
    PowerSeries.derivative_X, zero_add, map_one]; exact M.one_mem

private def subfieldIncl {A B : IntermediateField ℂ FK} (h : A ≤ B) : A →+* B where
  toFun a := ⟨a.val, h a.property⟩
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl

private theorem eval_ratPoly_eq_taylorK {z₀ : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀)
    {n : ℕ} (P : MvPolynomial (Fin (n + 1)) (Polynomial ℂ)) :
    MvPolynomial.eval₂ (ratEmbed z₀) (fun k : Fin (n + 1) ↦ fracDeriv^[k.val] (taylorK z₀ f))
        (MvPolynomial.map (algebraMap (Polynomial ℂ) (RatFunc ℂ)) P) =
      taylorK z₀ (fun z ↦ MvPolynomial.eval (Option.elim' z fun k : Fin (n + 1) ↦
        iteratedDeriv k.val f z) ((MvPolynomial.optionEquivRight ℂ (Fin (n + 1))).symm P)) := by
  let v : Option (Fin (n + 1)) → ℂ → ℂ :=
    Option.elim' id fun k : Fin (n + 1) ↦ iteratedDeriv k.val f
  have hv : ∀ i, AnalyticAt ℂ (v i) z₀ := fun i ↦ by
    cases i with | none => exact analyticAt_id | some k => exact analyticAt_iteratedDeriv hf k.val
  have hfun : ∀ R : MvPolynomial (Option (Fin (n + 1))) ℂ,
      (fun z ↦ MvPolynomial.eval (Option.elim' z fun k : Fin (n + 1) ↦
        iteratedDeriv k.val f z) R) = fun z ↦ MvPolynomial.eval (fun i ↦ v i z) R := fun R ↦ by
    funext z; rw [show (Option.elim' z fun k : Fin (n + 1) ↦ iteratedDeriv k.val f z) =
      fun i ↦ v i z by ext i; cases i <;> rfl]
  rw [hfun, taylorK_mvPolynomial_eval hv]
  induction P using MvPolynomial.induction_on with
  | C p =>
    rw [MvPolynomial.map_C, MvPolynomial.eval₂_C, ratEmbed_algebraMap,
      MvPolynomial.optionEquivRight_symm_apply, MvPolynomial.aevalTower_C]
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | monomial k a => simp [Polynomial.aeval_monomial, v]
  | add a b ha hb => rw [map_add, map_add, map_add, MvPolynomial.eval₂_add, ha, hb]
  | mul_X a k ha =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.eval₂_mul, MvPolynomial.map_X,
      MvPolynomial.eval₂_X, ha]; congr 1
    simp [MvPolynomial.optionEquivRight, v, iterate_fracDeriv_taylorK]

private theorem exists_finTrdeg_closed_of_isDiffAlgOn {U : Set ℂ} (hU_open : IsOpen U)
    (hU_conn : IsConnected U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g U)
    (halg : IsDiffAlgOn U g) : ∃ M : IntermediateField ℂ FK, baseField z₀ ≤ M ∧ taylorK z₀ g ∈ M ∧
      (∀ a ∈ M, fracDeriv a ∈ M) ∧ ∃ s : Set FK, s.Finite ∧
      M = IntermediateField.adjoin ℂ ({taylorK z₀ id} ∪ s) := by
  classical
  let x₀ := taylorK z₀ id; let G := taylorK z₀ g; let E₀ := baseField z₀
  have hdep_exists : ∃ m : ℕ,
      ¬ AlgebraicIndependent E₀ (fun k : Fin (m + 1) ↦ fracDeriv^[k.val] G) := by
    obtain ⟨n, P₀, hP₀, hvan⟩ := (isDiffAlgOn_def U g).mp halg
    let P := MvPolynomial.optionEquivRight ℂ (Fin (n + 1)) P₀
    have hP : P ≠ 0 := fun h0 ↦
      hP₀ ((MvPolynomial.optionEquivRight ℂ (Fin (n + 1))).injective (by simpa [P] using h0))
    let eRat := RatFunc.algEquivOfTranscendental x₀ (transcendental_taylorK_id z₀)
    let φ : Polynomial ℂ →+* E₀ := eRat.toRingHom.comp (algebraMap (Polynomial ℂ) (RatFunc ℂ))
    have hφ_inj : Function.Injective φ := eRat.injective.comp (RatFunc.algebraMap_injective ℂ)
    let Q : MvPolynomial (Fin (n + 1)) E₀ := MvPolynomial.map φ P
    have hQ : Q ≠ 0 := fun h0 ↦ hP (MvPolynomial.map_injective φ hφ_inj (by simpa [Q] using h0))
    have hP0 : MvPolynomial.aeval (fun k : Fin (n + 1) ↦ fracDeriv^[k.val] G) Q = 0 := by
      rw [show MvPolynomial.aeval (fun k : Fin (n + 1) ↦ fracDeriv^[k.val] G) Q =
          MvPolynomial.eval₂ (ratEmbed z₀) (fun k : Fin (n + 1) ↦ fracDeriv^[k.val] G)
            (MvPolynomial.map (algebraMap (Polynomial ℂ) (RatFunc ℂ)) P) by
        simp only [Q, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]; rfl,
        eval_ratPoly_eq_taylorK (hg z₀ hz₀), AlgEquiv.symm_apply_apply]
      exact (taylorK_eq_zero_iff hU_open hU_conn hz₀
        (fun z hz ↦ analyticAt_eval_option (hg z hz) P₀)).mpr hvan
    exact ⟨n, fun hind ↦ hQ (hind.eq_zero_of_aeval_eq_zero _ hP0)⟩
  let m := Nat.find hdep_exists; have hm_dep := Nat.find_spec hdep_exists
  have hm_ind : AlgebraicIndependent E₀ (fun k : Fin m ↦ fracDeriv^[k.val] G) := by
    cases hm : m with
    | zero =>
      rw [algebraicIndependent_iff]; intro p hp
      have hC : p = MvPolynomial.C (p.coeff 0) := by
        ext d; rw [show d = 0 by ext i; exact Fin.elim0 i]; simp
      rw [hC, MvPolynomial.aeval_C, map_eq_zero] at hp; rw [hC, hp, map_zero]
    | succ k =>
      have hnot := Nat.find_min hdep_exists (by omega : k < m)
      push Not at hnot; simpa [hm] using hnot
  let M₁ := IntermediateField.adjoin ℂ ({x₀} ∪ Set.range fun k : Fin m ↦ fracDeriv^[k.val] G)
  let M₂ := IntermediateField.adjoin ℂ ({x₀} ∪ Set.range fun k : Fin (m + 1) ↦ fracDeriv^[k.val] G)
  have hE₀_M₁ : E₀ ≤ M₁ := IntermediateField.adjoin_le_iff.mpr fun _ h ↦
    IntermediateField.subset_adjoin _ _ (Or.inl h)
  have hE₀_M₂ : E₀ ≤ M₂ := IntermediateField.adjoin_le_iff.mpr fun _ h ↦
    IntermediateField.subset_adjoin _ _ (Or.inl h)
  have hG_M₂ : ∀ k : Fin (m + 1), fracDeriv^[k.val] G ∈ M₂ := fun k ↦
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨k, rfl⟩)
  have hM₁_closed : M₁ ≤ closedSubfield M₂ := by
    rw [IntermediateField.adjoin_le_iff]; rintro y (hy | ⟨k, rfl⟩)
    · exact baseField_le_closedSubfield (IntermediateField.subset_adjoin _ _ (Or.inl rfl))
        (IntermediateField.subset_adjoin _ _ hy)
    · exact ⟨hG_M₂ k.castSucc, by
        rw [show fracDeriv (fracDeriv^[k.val] G) = fracDeriv^[k.succ.val] G by
          rw [Fin.val_succ, Function.iterate_succ_apply']]; exact hG_M₂ k.succ⟩
  have halg_top : IsAlgebraic M₁ (fracDeriv^[m] G) := by
    rw [algebraicIndependent_iff] at hm_dep; push Not at hm_dep; obtain ⟨P, hP0, hPne⟩ := hm_dep
    let e : Fin (m + 1) ≃ Option (Fin m) :=
      { toFun := fun i ↦ if h : i.val < m then some ⟨i.val, h⟩ else none
        invFun := Option.elim' (Fin.last m) Fin.castSucc
        left_inv := fun i ↦ by
          by_cases h : i.val < m
          · simp [h]
          · simp [Fin.ext_iff, show i.val = m by omega]
        right_inv := fun o ↦ by cases o with | none => simp | some j => simp [j.isLt] }
    let Q := MvPolynomial.optionEquivLeft E₀ (Fin m) (MvPolynomial.rename e P)
    have hQne : Q ≠ 0 := fun h0 ↦ hPne ((MvPolynomial.rename_injective e e.injective)
      ((MvPolynomial.optionEquivLeft E₀ (Fin m)).injective (by simpa [Q] using h0)))
    let ev : MvPolynomial (Fin m) E₀ →+* M₁ := MvPolynomial.eval₂Hom (subfieldIncl hE₀_M₁)
      (fun j : Fin m ↦
        ⟨fracDeriv^[j.val] G, IntermediateField.subset_adjoin _ _ (Or.inr ⟨j, rfl⟩)⟩)
    have hev_inj : Function.Injective ev := fun a b hab ↦ by
      have hsub : MvPolynomial.aeval (fun j : Fin m ↦ fracDeriv^[j.val] G) (a - b) = 0 := by
        rw [← show (ev (a - b) : FK) = 0 by simp [hab]]
        induction (a - b) using MvPolynomial.induction_on with
        | C c => simp [ev, subfieldIncl]
        | add r₁ r₂ h₁ h₂ => rw [map_add, map_add, M₁.coe_add, h₁, h₂]
        | mul_X r j hr => rw [map_mul, map_mul, M₁.coe_mul, hr]; simp [ev]
      exact sub_eq_zero.mp (hm_ind.eq_zero_of_aeval_eq_zero _ hsub)
    refine ⟨Q.map ev, (Polynomial.map_ne_zero_iff hev_inj).mpr hQne, ?_⟩
    have heq_eval : ∀ R : MvPolynomial (Fin (m + 1)) E₀,
        Polynomial.aeval (fracDeriv^[m] G)
          ((MvPolynomial.optionEquivLeft E₀ (Fin m) (MvPolynomial.rename e R)).map ev) =
          MvPolynomial.aeval (fun i : Fin (m + 1) ↦ fracDeriv^[i.val] G) R := fun R ↦ by
      induction R using MvPolynomial.induction_on with
      | C c => simp [ev, subfieldIncl, Polynomial.aeval_def]
      | add a b ha hb => rw [map_add, map_add, Polynomial.map_add, map_add, map_add, ha, hb]
      | mul_X R i hR =>
        rw [map_mul, map_mul, Polynomial.map_mul, map_mul, map_mul, MvPolynomial.rename_X,
          MvPolynomial.aeval_X, hR]; congr 1; by_cases h : i.val < m
        · simp [e, h, ev, Polynomial.aeval_def]
        · simp [e, show i.val = m by omega]
    rw [heq_eval, hP0]
  have hderiv_top :=
    fracDeriv_mem_of_isAlgebraic (fun a ha ↦ hM₁_closed ha) (hG_M₂ (Fin.last m)) halg_top
  have hM₂_closed : M₂ ≤ closedSubfield M₂ := by
    rw [IntermediateField.adjoin_le_iff]; rintro y (hy | ⟨k, rfl⟩)
    · exact baseField_le_closedSubfield (IntermediateField.subset_adjoin _ _ (Or.inl rfl))
        (IntermediateField.subset_adjoin _ _ hy)
    · refine ⟨hG_M₂ k, ?_⟩; by_cases hk : k.val < m
      · simpa only [← Function.iterate_succ_apply'] using hG_M₂ ⟨k.val + 1, by omega⟩
      · simpa [show k.val = m by omega] using hderiv_top
  exact ⟨M₂, hE₀_M₂, hG_M₂ 0, fun a ha ↦ (hM₂_closed ha).2,
    Set.range fun k : Fin (m + 1) ↦ fracDeriv^[k.val] G, Set.finite_range _, rfl⟩

private theorem isDiffAlgOn_of_mem_finTrdeg_closed {U : Set ℂ} (hU_open : IsOpen U)
    (hU_conn : IsConnected U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {M : IntermediateField ℂ FK} (hE₀ : baseField z₀ ≤ M) (hfM : taylorK z₀ f ∈ M)
    (hclosed : ∀ a ∈ M, fracDeriv a ∈ M) (hfin : ∃ s : Set FK, s.Finite ∧ s ⊆ (M : Set FK) ∧
      M ≤ IntermediateField.adjoin ℂ ({taylorK z₀ id} ∪ s)) : IsDiffAlgOn U f := by
  classical
  let x₀ := taylorK z₀ id; let F := taylorK z₀ f; let E₀ := baseField z₀
  let : Algebra E₀ M := RingHom.toAlgebra (subfieldIncl hE₀)
  have hiter_mem : ∀ k : ℕ, fracDeriv^[k] F ∈ M := fun k ↦ by
    induction k with
    | zero => simpa using hfM
    | succ k ih => simpa only [Function.iterate_succ_apply'] using hclosed _ ih
  obtain ⟨s, hs_fin, hs_sub, hM_le⟩ := hfin
  let M₀ : IntermediateField E₀ M := IntermediateField.adjoin E₀ {y : M | y.val ∈ s}
  have hM₀_top : M₀ = ⊤ := by
    rw [eq_top_iff]; intro y _
    let N : IntermediateField ℂ FK :=
      { carrier := {a : FK | ∃ ha : a ∈ M, (⟨a, ha⟩ : M) ∈ M₀}
        mul_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ ↦ ⟨M.mul_mem ha hb, M₀.mul_mem ha' hb'⟩
        one_mem' := ⟨M.one_mem, M₀.one_mem⟩, zero_mem' := ⟨M.zero_mem, M₀.zero_mem⟩
        add_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ ↦ ⟨M.add_mem ha hb, M₀.add_mem ha' hb'⟩
        inv_mem' := fun _ ⟨ha, ha'⟩ ↦ ⟨M.inv_mem ha, M₀.inv_mem ha'⟩
        algebraMap_mem' := fun c ↦
          ⟨M.algebraMap_mem c, M₀.algebraMap_mem ⟨algebraMap ℂ FK c, E₀.algebraMap_mem c⟩⟩ }
    have hAN : IntermediateField.adjoin ℂ ({x₀} ∪ s) ≤ N := by
      rw [IntermediateField.adjoin_le_iff]; rintro a (ha | ha)
      · rw [Set.mem_singleton_iff] at ha; subst ha
        exact ⟨hE₀ (IntermediateField.mem_adjoin_simple_self ℂ x₀),
          M₀.algebraMap_mem ⟨x₀, IntermediateField.mem_adjoin_simple_self ℂ x₀⟩⟩
      · exact ⟨hs_sub ha, IntermediateField.subset_adjoin _ _ ha⟩
    exact (hAN (hM_le y.property)).2
  have : FinTrdeg E₀ M :=
    ⟨⟨M₀, IntermediateField.fg_adjoin_of_finite (hs_fin.preimage Subtype.val_injective.injOn),
      ⟨fun y ↦ isAlgebraic_algebraMap (⟨y, hM₀_top.symm ▸ trivial⟩ : M₀)⟩⟩⟩
  have hnot_ind : ¬ AlgebraicIndependent E₀ (fun k : ℕ ↦ (⟨fracDeriv^[k] F, hiter_mem k⟩ : M)) :=
    fun hind ↦ by have : Finite ℕ := finite_of_algebraicIndependent hind; exact not_finite ℕ
  rw [algebraicIndependent_iff] at hnot_ind; push Not at hnot_ind; obtain ⟨P, hP0, hPne⟩ := hnot_ind
  let n : ℕ := P.vars.sup id
  let φ : ℕ → Fin (n + 1) := fun k ↦ if h : k < n + 1 then ⟨k, h⟩ else ⟨0, Nat.succ_pos n⟩
  let Q₁ : MvPolynomial (Fin (n + 1)) E₀ := MvPolynomial.rename φ P
  have hren : MvPolynomial.rename Fin.val Q₁ = P := by
    rw [MvPolynomial.rename_rename]
    conv_rhs => rw [← AlgHom.id_apply (R := E₀) P, ← MvPolynomial.rename_id]
    simp only [MvPolynomial.rename_eq_aeval, MvPolynomial.aeval_def]
    refine MvPolynomial.eval₂Hom_congr' rfl (fun k hk _ ↦ ?_) rfl
    have hlt : k < n + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
    simp only [Function.comp_apply, id_eq, φ, dite_eq_left hlt]
  have hQ₁_ne : Q₁ ≠ 0 := fun h0 ↦ hPne (by rw [← hren, h0, map_zero])
  have hQ₁_zero : MvPolynomial.aeval (fun k : Fin (n + 1) ↦ fracDeriv^[k.val] F) Q₁ = 0 := by
    rw [← show (MvPolynomial.aeval (fun k : ℕ ↦ (⟨fracDeriv^[k] F, hiter_mem k⟩ : M)) P : FK) = 0
      from congrArg Subtype.val hP0, ← hren]
    induction Q₁ using MvPolynomial.induction_on with
    | C c => simp; rfl
    | add a b ha hb => rw [map_add, map_add, map_add, M.coe_add, ha, hb]
    | mul_X a k ha => rw [map_mul, map_mul, map_mul, M.coe_mul, MvPolynomial.rename_X,
        MvPolynomial.aeval_X, MvPolynomial.aeval_X, ha]
  let eRat : E₀ ≃ₐ[ℂ] RatFunc ℂ :=
    (RatFunc.algEquivOfTranscendental x₀ (transcendental_taylorK_id z₀)).symm
  let Q₂ : MvPolynomial (Fin (n + 1)) (RatFunc ℂ) := MvPolynomial.map eRat.toRingHom Q₁
  have hQ₂_ne : Q₂ ≠ 0 := fun h0 ↦ hQ₁_ne
    (MvPolynomial.map_injective eRat.toRingHom eRat.injective (by rw [map_zero]; exact h0))
  obtain ⟨D, Ppoly, hD, hmap⟩ := exists_mul_C_eq_map Q₂
  have hPpoly_ne : Ppoly ≠ 0 := fun h0 ↦ (mul_eq_zero.mp (by rw [← hmap, h0, map_zero])).elim
    (fun hc ↦ ratFunc_algebraMap_ne_zero hD (by simpa using congrArg (fun r ↦ r.coeff 0) hc)) hQ₂_ne
  let Popt := (MvPolynomial.optionEquivRight ℂ (Fin (n + 1))).symm Ppoly
  have hPopt_ne : Popt ≠ 0 := fun h0 ↦ hPpoly_ne
    ((MvPolynomial.optionEquivRight ℂ (Fin (n + 1))).symm.injective (by simp [Popt, h0]))
  have h2 : MvPolynomial.eval₂ (ratEmbed z₀) (fun k : Fin (n + 1) ↦ fracDeriv^[k.val] F) Q₂ =
      MvPolynomial.aeval (fun k : Fin (n + 1) ↦ fracDeriv^[k.val] F) Q₁ := by
    simp only [Q₂, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
    rw [show (ratEmbed z₀).comp eRat.toRingHom = algebraMap E₀ FK by
      ext c; exact congrArg Subtype.val (eRat.symm_apply_apply c)]
  rw [isDiffAlgOn_def]; refine ⟨n, Popt, hPopt_ne,
    (taylorK_eq_zero_iff hU_open hU_conn hz₀
      (fun z hz ↦ analyticAt_eval_option (hf z hz) Popt)).mp ?_⟩
  rw [← eval_ratPoly_eq_taylorK (hf z₀ hz₀), hmap, MvPolynomial.eval₂_mul, h2, hQ₁_zero, mul_zero]

private theorem adjoin_union_le_of_eq {z₀ : ℂ} {M : IntermediateField ℂ FK} {s : Set FK}
    (hMs : M = IntermediateField.adjoin ℂ ({taylorK z₀ id} ∪ s)) (u : FK) :
    IntermediateField.adjoin ℂ ((M : Set FK) ∪ {u}) ≤
      IntermediateField.adjoin ℂ ({taylorK z₀ id} ∪ (s ∪ {u})) := by
  rw [IntermediateField.adjoin_le_iff]; rintro b (hb | hb)
  · rw [hMs] at hb; refine IntermediateField.adjoin.mono _ _ _ (fun y hy ↦ ?_) hb
    exact hy.elim Or.inl (Or.inr ∘ Or.inl)
  · rw [Set.mem_singleton_iff] at hb; subst hb
    exact IntermediateField.subset_adjoin _ _ (Or.inr (Or.inr rfl))

private theorem isDiffAlgOn_of_adjoin_closed {U : Set ℂ} (hU_open : IsOpen U)
    (hU_conn : IsConnected U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {M : IntermediateField ℂ FK} (hE₀ : baseField z₀ ≤ M) (hM_closed : ∀ a ∈ M, fracDeriv a ∈ M)
    {s : Set FK} (hs_fin : s.Finite) (hMs : M = IntermediateField.adjoin ℂ ({taylorK z₀ id} ∪ s))
    (hderiv : fracDeriv (taylorK z₀ f) ∈
      IntermediateField.adjoin ℂ ((M : Set FK) ∪ {taylorK z₀ f})) : IsDiffAlgOn U f := by
  let M' : IntermediateField ℂ FK := IntermediateField.adjoin ℂ ((M : Set FK) ∪ {taylorK z₀ f})
  have hM_le_M' : M ≤ M' := fun _ ha ↦ IntermediateField.subset_adjoin _ _ (Or.inl ha)
  have hF_M' : taylorK z₀ f ∈ M' := IntermediateField.subset_adjoin _ _ (Or.inr rfl)
  have hM'_closed : M' ≤ closedSubfield M' := by
    rw [IntermediateField.adjoin_le_iff]; rintro a (ha | ha)
    · exact ⟨hM_le_M' ha, hM_le_M' (hM_closed a ha)⟩
    · rw [Set.mem_singleton_iff] at ha; exact ha ▸ ⟨hF_M', hderiv⟩
  refine isDiffAlgOn_of_mem_finTrdeg_closed hU_open hU_conn hz₀ hf (hE₀.trans hM_le_M') hF_M'
    (fun a ha ↦ (hM'_closed ha).2) ⟨s ∪ {taylorK z₀ f}, hs_fin.union (Set.finite_singleton _), ?_,
      adjoin_union_le_of_eq hMs _⟩
  rintro y (hy | hy)
  · exact hM_le_M' (hMs ▸ IntermediateField.subset_adjoin _ _ (Or.inr hy))
  · rw [Set.mem_singleton_iff] at hy; exact hy ▸ hF_M'

/-- **Algebraic-composition transfer of differential algebraicity.** If `f` is holomorphic on an
open connected set `U`, `p ∈ ℂ[X, Y]` depends on `Y`, and `z ↦ p(z, f(z))` is differentially
algebraic on `U`, then `f` is differentially algebraic on `U`. -/
theorem IsDiffAlgOn.of_mvPolynomial_comp {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {p : MvPolynomial (Fin 2) ℂ}
    (hp : p.degreeOf 1 ≠ 0) (hg : IsDiffAlgOn U fun z ↦ MvPolynomial.eval ![z, f z] p) :
    IsDiffAlgOn U f := by
  classical
  obtain ⟨z₀, hz₀⟩ := hU_conn.nonempty; have hf_an : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU_open
  let v : Fin 2 → ℂ → ℂ := fun i ↦ if i = 0 then id else f
  have hv_an : ∀ z ∈ U, ∀ i, AnalyticAt ℂ (v i) z := fun z hz i ↦ by
    fin_cases i
    · exact analyticAt_id
    · exact hf_an z hz
  let g : ℂ → ℂ := fun z ↦ MvPolynomial.eval ![z, f z] p
  have hfun : g = fun w ↦ MvPolynomial.eval (fun i ↦ v i w) p := by
    funext w; dsimp only [g]; rw [show (![w, f w] : Fin 2 → ℂ) = fun i ↦ v i w by
      ext i; fin_cases i <;> rfl]
  have hg_an : AnalyticOnNhd ℂ g U := fun z hz ↦ by
    rw [hfun]; exact analyticAt_mvPolynomial_eval (hv_an z hz) p
  obtain ⟨M, hE₀, hgM, hM_closed, s, hs_fin, hMs⟩ :=
    exists_finTrdeg_closed_of_isDiffAlgOn hU_open hU_conn hz₀ hg_an hg
  have hG_eq : taylorK z₀ g = MvPolynomial.aeval ![taylorK z₀ id, taylorK z₀ f] p := by
    rw [hfun, taylorK_mvPolynomial_eval (hv_an z₀ hz₀),
      show (fun i : Fin 2 ↦ taylorK z₀ (v i)) = ![taylorK z₀ id, taylorK z₀ f] by
        ext i; fin_cases i <;> rfl]
  have halg_F : IsAlgebraic M (taylorK z₀ f) := by
    let eSwap : Fin 2 ≃ Option (Fin 1) :=
      { toFun := fun i ↦ if i = 0 then some 0 else none, invFun := Option.elim' 1 (fun _ ↦ 0)
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun o ↦ by cases o with | none => rfl | some j => fin_cases j; rfl }
    let pY := MvPolynomial.optionEquivLeft ℂ (Fin 1) (MvPolynomial.rename eSwap p)
    let evX : MvPolynomial (Fin 1) ℂ →+* M := (MvPolynomial.aeval (fun _ : Fin 1 ↦
      (⟨taylorK z₀ id, hE₀ (IntermediateField.mem_adjoin_simple_self ℂ _)⟩ : M))).toRingHom
    let q : Polynomial M := pY.map evX - Polynomial.C ⟨taylorK z₀ g, hgM⟩
    have hq_ne : q ≠ 0 := by
      let d := p.degreeOf 1; have hd_pos : 0 < d := Nat.pos_of_ne_zero hp
      have hdeg_pY : pY.natDegree = d := by
        rw [MvPolynomial.natDegree_optionEquivLeft, MvPolynomial.degreeOf_eq_sup,
          show d = p.support.sup (fun m ↦ m 1) from MvPolynomial.degreeOf_eq_sup 1 p]
        have hsupp : (MvPolynomial.rename eSwap p).support =
            p.support.image (Finsupp.mapDomain eSwap) := by
          ext m; simp only [MvPolynomial.mem_support_iff, Finset.mem_image]; constructor
          · intro hm
            have hinv : Finsupp.mapDomain eSwap (Finsupp.mapDomain eSwap.symm m) = m := by
              rw [← Finsupp.mapDomain_comp]; ext x; simp
            refine ⟨Finsupp.mapDomain eSwap.symm m, ?_, hinv⟩
            rwa [← show (MvPolynomial.rename eSwap p).coeff m =
                p.coeff (Finsupp.mapDomain eSwap.symm m) by
              conv_lhs => rw [← hinv]
              exact MvPolynomial.coeff_rename_mapDomain eSwap eSwap.injective p _]
          · rintro ⟨m', hm', rfl⟩
            rwa [MvPolynomial.coeff_rename_mapDomain eSwap eSwap.injective p m']
        rw [hsupp, Finset.sup_image]
        exact Finset.sup_congr rfl fun m _ ↦
          Finsupp.mapDomain_apply_of_injective eSwap.injective m 1
      have hlead_ne : pY.coeff d ≠ 0 := fun h0 ↦ by
        rw [← hdeg_pY] at h0; have : pY.natDegree = 0 := by
          rw [Polynomial.leadingCoeff_eq_zero.mp h0]; simp
        omega
      let toPoly : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] Polynomial ℂ :=
        AlgEquiv.ofAlgHom (MvPolynomial.aeval fun _ : Fin 1 ↦ Polynomial.X)
          (Polynomial.aeval (MvPolynomial.X 0)) (by ext; simp) (by ext i; fin_cases i; simp)
      have hevX_inj : Function.Injective evX := fun a b hab ↦ by
        have htoPoly : ∀ r : MvPolynomial (Fin 1) ℂ,
            (evX r : FK) = Polynomial.aeval (taylorK z₀ id) (toPoly r) := fun r ↦ by
          induction r using MvPolynomial.induction_on with
          | C c => simp [evX, toPoly]
          | add r₁ r₂ h₁ h₂ => rw [map_add, map_add, map_add, M.coe_add, h₁, h₂]
          | mul_X r i hr =>
            fin_cases i; rw [map_mul, map_mul, map_mul, M.coe_mul, hr]; simp [evX, toPoly]
        exact toPoly.injective ((transcendental_iff_injective.mp (transcendental_taylorK_id z₀))
          (by rw [← htoPoly a, ← htoPoly b, hab]))
      intro hq0; have hc := congrArg (fun r : Polynomial M ↦ r.coeff d) hq0
      rw [Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_C, ite_eq_right hd_pos.ne',
        sub_zero, Polynomial.coeff_zero] at hc
      exact hlead_ne (hevX_inj (by simpa using hc))
    refine ⟨q, hq_ne, ?_⟩
    have hval : ∀ r : MvPolynomial (Fin 2) ℂ, Polynomial.aeval (taylorK z₀ f)
        ((MvPolynomial.optionEquivLeft ℂ (Fin 1) (MvPolynomial.rename eSwap r)).map evX) =
        MvPolynomial.aeval ![taylorK z₀ id, taylorK z₀ f] r := fun r ↦ by
      induction r using MvPolynomial.induction_on with
      | C c => simp [evX, Polynomial.aeval_def]
      | add r₁ r₂ h₁ h₂ => rw [map_add, map_add, Polynomial.map_add, map_add, map_add, h₁, h₂]
      | mul_X r i hr =>
        rw [map_mul, map_mul, Polynomial.map_mul, map_mul, map_mul, MvPolynomial.rename_X,
          MvPolynomial.aeval_X, hr]
        congr 1; fin_cases i <;> simp [eSwap, evX, Polynomial.aeval_def]
    change Polynomial.aeval (taylorK z₀ f) (pY.map evX - Polynomial.C ⟨taylorK z₀ g, hgM⟩) = 0
    rw [map_sub, Polynomial.aeval_C, hval p, ← hG_eq]; exact sub_self _
  exact isDiffAlgOn_of_adjoin_closed hU_open hU_conn hz₀ hf_an hE₀ hM_closed hs_fin hMs
    (fracDeriv_mem_of_isAlgebraic
      (fun a ha ↦ ⟨IntermediateField.subset_adjoin _ _ (Or.inl ha),
        IntermediateField.subset_adjoin _ _ (Or.inl (hM_closed a ha))⟩)
      (IntermediateField.subset_adjoin _ _ (Or.inr rfl)) halg_F)

/-- If `f` is holomorphic and differentially transcendental on an open connected set `U` and
`p ∈ ℂ[X, Y]` depends on `Y`, then `z ↦ p(z, f(z))` is differentially transcendental on `U`. -/
theorem IsDiffTransOn.mvPolynomial_comp {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {p : MvPolynomial (Fin 2) ℂ}
    (hp : p.degreeOf 1 ≠ 0) (htrans : IsDiffTransOn U f) :
    IsDiffTransOn U fun z ↦ MvPolynomial.eval ![z, f z] p := by
  rw [isDiffTransOn_iff_not_isDiffAlgOn] at htrans ⊢
  exact fun hg ↦ htrans (hg.of_mvPolynomial_comp hU_open hU_conn hf hp)

/-- On an open connected set `U`, a nonvanishing holomorphic function is differentially algebraic
if and only if its reciprocal is differentially algebraic. -/
theorem isDiffAlgOn_inv_iff {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hf0 : ∀ z ∈ U, f z ≠ 0) :
    IsDiffAlgOn U (fun z ↦ (f z)⁻¹) ↔ IsDiffAlgOn U f := by
  have hdir : ∀ {g : ℂ → ℂ}, DifferentiableOn ℂ g U → (∀ z ∈ U, g z ≠ 0) →
      IsDiffAlgOn U g → IsDiffAlgOn U (fun z ↦ (g z)⁻¹) := fun {g} hg hg0 halg ↦ by
    obtain ⟨z₀, hz₀⟩ := hU_conn.nonempty; have hg_an := hg.analyticOnNhd hU_open
    have hginv_an : AnalyticOnNhd ℂ (fun z ↦ (g z)⁻¹) U := fun z hz ↦ (hg_an z hz).inv (hg0 z hz)
    obtain ⟨M, hE₀, hgM, hM_closed, s, hs_fin, hMs⟩ :=
      exists_finTrdeg_closed_of_isDiffAlgOn hU_open hU_conn hz₀ hg_an halg
    have hmul : taylorK z₀ g * taylorK z₀ (fun z ↦ (g z)⁻¹) = 1 := by
      rw [taylorK, taylorK, ← map_mul, ← taylorSeries_mul (hg_an z₀ hz₀) (hginv_an z₀ hz₀)]
      have hev : (fun z ↦ g z * (g z)⁻¹) =ᶠ[𝓝 z₀] fun _ ↦ 1 :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hz₀,
          fun z hz ↦ mul_inv_cancel₀ (hg0 z hz)⟩
      rw [show taylorSeries z₀ (fun z ↦ g z * (g z)⁻¹) = taylorSeries z₀ (fun _ ↦ 1) by
        ext n; simp only [taylorSeries, PowerSeries.coeff_mk, (hev.iteratedDeriv n).eq_of_nhds],
        taylorSeries_const, map_one, map_one]
    exact isDiffAlgOn_of_mem_finTrdeg_closed hU_open hU_conn hz₀ hginv_an hE₀
      ((eq_inv_of_mul_eq_one_right hmul) ▸ M.inv_mem hgM) hM_closed
      ⟨s, hs_fin, fun _ hy ↦ hMs ▸ IntermediateField.subset_adjoin _ _ (Or.inr hy), hMs.le⟩
  refine ⟨fun h ↦ ?_, hdir hf hf0⟩
  simpa only [inv_inv] using
    hdir (g := fun z ↦ (f z)⁻¹) (hf.inv hf0) (fun z hz ↦ inv_ne_zero (hf0 z hz)) h

/-- On an open connected set `U`, a nonvanishing holomorphic function is differentially
transcendental if and only if its reciprocal is differentially transcendental. -/
theorem isDiffTransOn_inv_iff {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hf0 : ∀ z ∈ U, f z ≠ 0) :
    IsDiffTransOn U (fun z ↦ (f z)⁻¹) ↔ IsDiffTransOn U f := by
  simp [isDiffAlgOn_inv_iff hU_open hU_conn hf hf0]

/-- If `f` is holomorphic, nonvanishing, and differentially transcendental on an open connected
set `U`, then `z ↦ (f z)⁻¹` is differentially transcendental on `U`. -/
theorem IsDiffTransOn.inv {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hf0 : ∀ z ∈ U, f z ≠ 0)
    (htrans : IsDiffTransOn U f) : IsDiffTransOn U (fun z ↦ (f z)⁻¹) :=
  (isDiffTransOn_inv_iff hU_open hU_conn hf hf0).mpr htrans

/-- On an open connected set `U`, a nonvanishing holomorphic function is differentially algebraic
if and only if its logarithmic derivative is differentially algebraic. -/
theorem isDiffAlgOn_logDeriv_iff {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hf0 : ∀ z ∈ U, f z ≠ 0) :
    IsDiffAlgOn U (logDeriv f) ↔ IsDiffAlgOn U f := by
  obtain ⟨z₀, hz₀⟩ := hU_conn.nonempty; have hf_an := hf.analyticOnNhd hU_open
  have hld_an : AnalyticOnNhd ℂ (logDeriv f) U := fun z hz ↦
    ((hf_an z hz).deriv).div (hf_an z hz) (hf0 z hz)
  have hprod : taylorK z₀ (logDeriv f) * taylorK z₀ f = fracDeriv (taylorK z₀ f) := by
    rw [taylorK, taylorK, ← map_mul, ← taylorSeries_mul (hld_an z₀ hz₀) (hf_an z₀ hz₀),
      fracDeriv_algebraMap, derivative_taylorSeries]
    congr 1; ext n; simp only [taylorSeries, PowerSeries.coeff_mk]
    have hev : (fun z ↦ logDeriv f z * f z) =ᶠ[𝓝 z₀] deriv f :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hz₀,
        fun z hz ↦ by simp [logDeriv_apply, div_mul_cancel₀ _ (hf0 z hz)]⟩
    rw [(hev.iteratedDeriv n).eq_of_nhds]
  have hf_ne : taylorK z₀ f ≠ 0 := fun h0 ↦
    hf0 z₀ hz₀ ((taylorK_eq_zero_iff hU_open hU_conn hz₀ hf_an).mp h0 z₀ hz₀)
  refine ⟨fun hld ↦ ?_, fun hf_alg ↦ ?_⟩
  · obtain ⟨M, hE₀, hldM, hM_closed, s, hs_fin, hMs⟩ :=
      exists_finTrdeg_closed_of_isDiffAlgOn hU_open hU_conn hz₀ hld_an hld
    refine isDiffAlgOn_of_adjoin_closed hU_open hU_conn hz₀ hf_an hE₀ hM_closed hs_fin hMs ?_
    rw [← hprod]; exact (IntermediateField.adjoin ℂ ((M : Set FK) ∪ {taylorK z₀ f})).mul_mem
      (IntermediateField.subset_adjoin _ _ (Or.inl hldM))
      (IntermediateField.subset_adjoin _ _ (Or.inr rfl))
  · obtain ⟨M, hE₀, hfM, hM_closed, s, hs_fin, hMs⟩ :=
      exists_finTrdeg_closed_of_isDiffAlgOn hU_open hU_conn hz₀ hf_an hf_alg
    exact isDiffAlgOn_of_mem_finTrdeg_closed hU_open hU_conn hz₀ hld_an hE₀
      ((eq_div_of_mul_eq hf_ne hprod) ▸ M.div_mem (hM_closed _ hfM) hfM) hM_closed
      ⟨s, hs_fin, fun _ hy ↦ hMs ▸ IntermediateField.subset_adjoin _ _ (Or.inr hy), hMs.le⟩

/-- On an open connected set `U`, a nonvanishing holomorphic function is differentially
transcendental if and only if its logarithmic derivative is differentially transcendental. -/
theorem isDiffTransOn_logDeriv_iff {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hf0 : ∀ z ∈ U, f z ≠ 0) :
    IsDiffTransOn U (logDeriv f) ↔ IsDiffTransOn U f := by
  simp [isDiffAlgOn_logDeriv_iff hU_open hU_conn hf hf0]

/-- If `f` is holomorphic, nonvanishing, and differentially transcendental on an open connected
set `U`, then `logDeriv f` is differentially transcendental on `U`. -/
theorem IsDiffTransOn.logDeriv {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hf0 : ∀ z ∈ U, f z ≠ 0)
    (htrans : IsDiffTransOn U f) : IsDiffTransOn U (logDeriv f) :=
  (isDiffTransOn_logDeriv_iff hU_open hU_conn hf hf0).mpr htrans

end Complex
