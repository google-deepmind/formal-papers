module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalized Degeneracy-Free Bateman Solver on Finite Directed Acyclic Graphs

This module develops reusable theory for polynomial-exponential integrals and the generalized
degeneracy-free Bateman closed-form solution for continuous-time linear master equations on
arbitrary finite directed acyclic graphs (`Digraph V`), building on
`PaperLib.Combinatorics.Digraph.Acyclic` and `Mathlib`:

1. **Polynomial-exponential integrals `J_k(a, t)`** (`namespace Real`):
   `Real.polyExpIntegral k a t = ∫ s in (0 : ℝ)..t, s ^ k * Real.exp (a * s)` together with
   its exact closed-form antiderivative evaluation `Real.polyExpIntegral_eq` (proved via
   `intervalIntegral.integral_eq_sub_of_hasDerivAt` and telescoping differentiation) and
   monomial-indexed representation `Real.polyExpIntegral_ne_eq_sum_range`.
2. **Ancestors, exit-rate multiplicities, and variation of constants on finite DAGs**:
   `Digraph.ancestors` and `Digraph.ancestorRateMult` with depth-monotonicity and strict
   multiplicity growth `Digraph.ancestorRateMult_lt_of_adj_of_eq` along resonant arcs; scalar
   integrating-factor differentiation `Digraph.hasDerivAt_exp_neg_mul_integral` and variation of
   constants `Digraph.eq_exp_neg_mul_integral_of_hasDerivAt`; and DAG variation of constants
   `Digraph.variationOfConstants_of_masterEq`.
3. **Degeneracy-free generalized Bateman polynomial recursion**:
   non-resonant and resonant polynomial operators `Digraph.nonResonantPoly`,
   `Digraph.nonResonantConst`, and `Digraph.resonantPoly` with exact interval-integral evaluations
   and degree bounds; recursive Bateman polynomials `Digraph.batemanPoly` by well-founded depth
   descent on `Finset.univ.sup Φ - Φ u`; exact coefficient recurrences
   `Digraph.batemanPoly_coeff_ne`, `Digraph.batemanPoly_coeff_self_zero`, and
   `Digraph.batemanPoly_coeff_self_succ`; the sharp secular degree bound
   `Digraph.natDegree_batemanPoly_le` (`≤ ancestorRateMult D r u (r v) - 1`); the closed-form
   master-equation solution theorem `Digraph.masterEq_eq_sum_batemanPoly` without any
   non-degeneracy assumption on exit rates; and direct ODE verification
   `Digraph.hasDerivAt_sum_batemanPoly`.
4. **Concrete non-vacuity and secular-degeneracy witnesses on `Fin 3`**:
   explicit 3-state directed cascades `0 → 1 → 2` realizing double resonance (`r 0 = r 1 = 2`,
   producing secular `t * Real.exp (-2 * t)`), triple resonance (`r 0 = r 1 = r 2 = 2`,
   producing `(t ^ 2 / 2) * Real.exp (-2 * t)`), and distinct exit rates (`r 0 = 3, r 1 = 2,
   r 2 = 1`).

## Main declarations

- `Real.polyExpIntegral`, `Real.polyExpIntegral_def`, `Real.polyExpIntegral_zero_right`,
  `Real.polyExpIntegral_eq`, `Real.polyExpIntegral_ne_eq_sum_range`
- `Digraph.ancestors`, `Digraph.ancestors_def`, `Digraph.mem_ancestors_iff`,
  `Digraph.self_mem_ancestors`, `Digraph.ancestors_subset_of_adj`,
  `Digraph.not_mem_ancestors_of_adj_of_depth`, `Digraph.ancestorRateMult`,
  `Digraph.ancestorRateMult_def`, `Digraph.ancestorRateMult_apply`,
  `Digraph.ancestorRateMult_pos_of_mem`, `Digraph.ancestorRateMult_lt_of_adj_of_eq`
- `Digraph.hasDerivAt_exp_neg_mul_integral`, `Digraph.eq_exp_neg_mul_integral_of_hasDerivAt`,
  `Digraph.variationOfConstants_of_masterEq`
- `Digraph.nonResonantPoly`, `Digraph.nonResonantConst`, `Digraph.resonantPoly`,
  `Digraph.natDegree_nonResonantPoly_le`, `Digraph.natDegree_resonantPoly_le`,
  `Digraph.integral_exp_mul_eval_exp_of_ne`, `Digraph.integral_exp_mul_eval_exp_of_eq`
- `Digraph.batemanPoly`, `Digraph.batemanPoly_source`, `Digraph.batemanPoly_ne_source`,
  `Digraph.batemanPoly_eq_zero_of_not_mem_ancestors`, `Digraph.batemanPoly_coeff_ne`,
  `Digraph.batemanPoly_coeff_self_zero`, `Digraph.batemanPoly_coeff_self_succ`,
  `Digraph.natDegree_batemanPoly_le`, `Digraph.masterEq_eq_sum_batemanPoly`,
  `Digraph.hasDerivAt_sum_batemanPoly`
- `Digraph.chainDigraph3`, `Digraph.chainDepth3`, `Digraph.unitChainWeights3`,
  `Digraph.batemanPoly_doubleDegenerate_one_one`, `Digraph.batemanPoly_tripleDegenerate_two_two`,
  `Digraph.doubleDegenerate_masterEq_sol`, `Digraph.tripleDegenerate_masterEq_sol`,
  `Digraph.distinctRates_masterEq_sol`

## References

* Gombojav O Ariunbold, Vaidyanathan Sivaraman, *Time-Resolved Edge Flux on the SU(3) Triangle:
  A Cooperative-Decay Graph Framework with Exact Bateman Solutions*, arXiv:2608.22664 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation

private lemma continuous_exp_mul (c : ℝ) : Continuous (fun s : ℝ ↦ Real.exp (c * s)) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

private lemma continuous_poly_eval (Q : Polynomial ℝ) : Continuous (fun x : ℝ ↦ Q.eval x) := by
  simp_rw [Polynomial.eval_eq_sum, Polynomial.sum_def]; fun_prop

private lemma continuous_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_volume {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable f MeasureTheory.volume a b := hf.intervalIntegrable a b

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).exp

private lemma exp_neg_mul_self (c t : ℝ) : Real.exp (-c * t) * Real.exp (c * t) = 1 := by
  rw [← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero]

private lemma exp_sub_mul_exp_neg (a b t tau : ℝ) :
    Real.exp (-a * (t - tau)) * Real.exp (-b * tau) =
      Real.exp (-a * t) * Real.exp ((a - b) * tau) := by
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

private lemma smul_poly_eval (c : ℝ) (Q : Polynomial ℝ) (t : ℝ) :
    (c • Q).eval t = c * Q.eval t := by
  rw [Algebra.smul_def, Polynomial.eval_mul, ← Polynomial.C_eq_algebraMap, Polynomial.eval_C]

private lemma finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (n : ℕ) :
    (∑ x ∈ s, f x).coeff n = ∑ x ∈ s, (f x).coeff n := map_sum (Polynomial.lcoeff ℝ n) f s

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (t : ℝ) :
    (∑ x ∈ s, f x).eval t = ∑ x ∈ s, (f x).eval t := map_sum (Polynomial.evalRingHom t) f s

/-! ### Polynomial-Exponential Integrals -/

namespace Real

/-- The polynomial-exponential interval integral
`J_k(a, t) = ∫ s in (0 : ℝ)..t, s ^ k * Real.exp (a * s)`. -/
noncomputable def polyExpIntegral (k : ℕ) (a t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, s ^ k * Real.exp (a * s)

/-- Definitional unfolding of `Real.polyExpIntegral`. -/
lemma polyExpIntegral_def (k : ℕ) (a t : ℝ) :
    polyExpIntegral k a t = ∫ s in (0 : ℝ)..t, s ^ k * Real.exp (a * s) := rfl

/-- At `t = 0`, `Real.polyExpIntegral k a 0` vanishes. -/
@[simp] theorem polyExpIntegral_zero_right (k : ℕ) (a : ℝ) :
    polyExpIntegral k a 0 = 0 := by
  simp [polyExpIntegral_def]

/-- Closed-form antiderivative formula for `Real.polyExpIntegral k a t` across both `a = 0` and
`a ≠ 0`, proved by differentiating the explicit antiderivative and telescoping. -/
theorem polyExpIntegral_eq (k : ℕ) (a t : ℝ) :
    polyExpIntegral k a t =
      if a = 0 then t ^ (k + 1) / ((k + 1 : ℕ) : ℝ)
      else
        Real.exp (a * t) *
          (∑ j ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ j * ((Nat.factorial k : ℝ) / (Nat.factorial (k - j) : ℝ)) *
              (t ^ (k - j) / a ^ (j + 1))) +
          (-1 : ℝ) ^ (k + 1) * ((Nat.factorial k : ℝ) / a ^ (k + 1)) := by
  by_cases ha : a = 0
  · subst ha; rw [ite_eq_left rfl, polyExpIntegral_def]
    simp only [zero_mul, Real.exp_zero, mul_one, integral_pow]
    rw [zero_pow (Nat.succ_ne_zero k), sub_zero]; push_cast; rfl
  · rw [ite_eq_right ha, polyExpIntegral_def]
    let c : ℕ → ℝ := fun j ↦
      (-1 : ℝ) ^ j * ((Nat.factorial k : ℝ) / (Nat.factorial (k - j) : ℝ)) / a ^ (j + 1)
    let F : ℝ → ℝ := fun x ↦ Real.exp (a * x) * ∑ j ∈ Finset.range (k + 1), c j * x ^ (k - j)
    have hderiv : ∀ x : ℝ, HasDerivAt F (x ^ k * Real.exp (a * x)) x := fun x ↦ by
      have hterm : ∀ j ∈ Finset.range (k + 1),
          HasDerivAt (fun s : ℝ ↦ Real.exp (a * s) * (c j * s ^ (k - j)))
            (a * Real.exp (a * x) * (c j * x ^ (k - j)) +
              Real.exp (a * x) * (c j * (((k - j : ℕ) : ℝ) * x ^ (k - j - 1)))) x :=
        fun j _ ↦ (hasDerivAt_exp_mul a x).mul ((hasDerivAt_pow (k - j) x).const_mul (c j))
      have hsum := HasDerivAt.fun_sum hterm
      rw [← (funext fun s ↦ by simp only [F, Finset.mul_sum] :
        F = fun s ↦ ∑ j ∈ Finset.range (k + 1), Real.exp (a * s) * (c j * s ^ (k - j)))] at hsum
      let g : ℕ → ℝ := fun j ↦ a * Real.exp (a * x) * (c j * x ^ (k - j))
      have h2 :
          (∑ j ∈ Finset.range (k + 1),
            Real.exp (a * x) * (c j * (((k - j : ℕ) : ℝ) * x ^ (k - j - 1)))) =
            ∑ j ∈ Finset.range k, - g (j + 1) := by
        rw [Finset.sum_range_succ, show Real.exp (a * x) *
            (c k * (((k - k : ℕ) : ℝ) * x ^ (k - k - 1))) = 0 by simp, add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have hkj_ne : ((k - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hjk).ne'
        have hfac : (Nat.factorial (k - j) : ℝ) =
            ((k - j : ℕ) : ℝ) * (Nat.factorial (k - (j + 1)) : ℝ) := by
          rw [show k - j = (k - (j + 1)) + 1 by omega, Nat.factorial_succ]; push_cast; ring
        simp only [g, c, show k - j - 1 = k - (j + 1) by omega, hfac]; field_simp; ring
      have hg0 : g 0 = x ^ k * Real.exp (a * x) := by
        simp only [g, c, Nat.sub_zero, pow_zero, one_mul, zero_add, pow_one]
        have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp
      rwa [show (∑ j ∈ Finset.range (k + 1), (a * Real.exp (a * x) * (c j * x ^ (k - j)) +
          Real.exp (a * x) * (c j * (((k - j : ℕ) : ℝ) * x ^ (k - j - 1))))) =
          x ^ k * Real.exp (a * x) by
        rw [Finset.sum_add_distrib, show (∑ j ∈ Finset.range (k + 1),
          a * Real.exp (a * x) * (c j * x ^ (k - j))) = ∑ j ∈ Finset.range (k + 1), g j from rfl,
          Finset.sum_range_succ' g k, h2, Finset.sum_neg_distrib, hg0]; ring] at hsum
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      (intervalIntegrable_volume ((continuous_pow k).mul (continuous_exp_mul a)) 0 t),
      show F t = Real.exp (a * t) * (∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * ((Nat.factorial k : ℝ) / (Nat.factorial (k - j) : ℝ)) *
          (t ^ (k - j) / a ^ (j + 1))) by
        simp only [F, c]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring,
      show F 0 = (-1 : ℝ) ^ k * ((Nat.factorial k : ℝ) / a ^ (k + 1)) by
        simp only [F, mul_zero, Real.exp_zero, one_mul, Finset.sum_range_succ]
        rw [Finset.sum_eq_zero fun j hj ↦ by
          rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hj)), mul_zero], zero_add]
        simp only [c, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
        ring]
    ring

/-- Monomial-indexed form of `Real.polyExpIntegral k a t` for `a ≠ 0`, reindexing `l = k - j`. -/
theorem polyExpIntegral_ne_eq_sum_range (k : ℕ) {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    polyExpIntegral k a t =
      Real.exp (a * t) *
        (∑ l ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - l) *
            ((Nat.factorial k : ℝ) / ((Nat.factorial l : ℝ) * a ^ (k - l + 1))) * t ^ l) +
        (-1 : ℝ) ^ (k + 1) * ((Nat.factorial k : ℝ) / a ^ (k + 1)) := by
  rw [polyExpIntegral_eq k a t, ite_eq_right ha]
  congr 2
  let f : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j *
    ((Nat.factorial k : ℝ) / (Nat.factorial (k - j) : ℝ)) * (t ^ (k - j) / a ^ (j + 1))
  rw [← Finset.sum_range_reflect f (k + 1)]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  simp only [f, show k + 1 - 1 - l = k - l by omega,
    Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]; ring

end Real

/-! ### Ancestors, Exit-Rate Multiplicities, and Variation of Constants on Finite DAGs -/

namespace Digraph

section AncestorsAndMultiplicities

variable {V : Type*}

/-- The finite set of ancestors of `u` in `D` (vertices reaching `u` in zero or more steps). -/
noncomputable def ancestors [Fintype V] (D : Digraph V) (u : V) : Finset V := by
  classical exact Finset.univ.filter fun w ↦ ReflTransGen D.Adj w u

/-- Definitional unfolding of `Digraph.ancestors`. -/
lemma ancestors_def [Fintype V] (D : Digraph V) (u : V) :
    D.ancestors u = by classical exact Finset.univ.filter fun w ↦ ReflTransGen D.Adj w u := rfl

/-- Membership in `D.ancestors u` is reflexive-transitive reachability to `u`. -/
@[simp, grind =] theorem mem_ancestors_iff [Fintype V] {D : Digraph V} {u w : V} :
    w ∈ D.ancestors u ↔ ReflTransGen D.Adj w u := by classical simp [ancestors_def]

/-- Every vertex is an ancestor of itself. -/
theorem self_mem_ancestors [Fintype V] (D : Digraph V) (u : V) :
    u ∈ D.ancestors u := mem_ancestors_iff.mpr .refl

/-- Along any arc `D.Adj p u`, every ancestor of `p` is an ancestor of `u`. -/
theorem ancestors_subset_of_adj [Fintype V] {D : Digraph V} {p u : V} (hpu : D.Adj p u) :
    D.ancestors p ⊆ D.ancestors u :=
  fun _ hw ↦ mem_ancestors_iff.mpr ((mem_ancestors_iff.mp hw).tail hpu)

private lemma depth_le_of_reflTransGen {D : Digraph V} {Φ : V → ℕ}
    (hΦ : ∀ ⦃x y : V⦄, D.Adj x y → Φ y < Φ x) {a b : V} (hab : ReflTransGen D.Adj a b) :
    Φ b ≤ Φ a := by
  induction hab with | refl => exact le_rfl | tail _ hbc ih => exact (hΦ hbc).le.trans ih

/-- Along any arc `D.Adj p u` in a depth-equipped digraph, `u` is not an ancestor of `p` and
`D.ancestors p ⊆ D.ancestors u \ {u}`. -/
theorem not_mem_ancestors_of_adj_of_depth [Fintype V] [DecidableEq V] {D : Digraph V}
    {Φ : V → ℕ} (hΦ : ∀ ⦃x y : V⦄, D.Adj x y → Φ y < Φ x) {p u : V} (hpu : D.Adj p u) :
    u ∉ D.ancestors p ∧ D.ancestors p ⊆ D.ancestors u \ {u} := by
  have hnot : u ∉ D.ancestors p := fun hu ↦ by
    have := depth_le_of_reflTransGen hΦ (mem_ancestors_iff.mp hu); have := hΦ hpu; omega
  exact ⟨hnot, Finset.subset_sdiff.mpr
    ⟨ancestors_subset_of_adj hpu, Finset.disjoint_singleton_right.mpr hnot⟩⟩

/-- Multiplicity of exit rate `lam` among the ancestors of `u` in `D`. -/
noncomputable def ancestorRateMult [Fintype V] (D : Digraph V) (r : V → ℝ) (u : V)
    (lam : ℝ) : ℕ := by
  classical exact ((D.ancestors u).filter fun v ↦ r v = lam).card

/-- Definitional unfolding of `Digraph.ancestorRateMult`. -/
lemma ancestorRateMult_def [Fintype V] (D : Digraph V) (r : V → ℝ) (u : V) (lam : ℝ) :
    D.ancestorRateMult r u lam =
      by classical exact ((D.ancestors u).filter fun v ↦ r v = lam).card := rfl

/-- Evaluation of `Digraph.ancestorRateMult` as a filtered ancestor cardinality. -/
@[simp] theorem ancestorRateMult_apply [Fintype V] (D : Digraph V) (r : V → ℝ) (u : V)
    (lam : ℝ) :
    D.ancestorRateMult r u lam =
      by classical exact ((D.ancestors u).filter fun v ↦ r v = lam).card := rfl

/-- Every ancestor `v` of `u` contributes positively to `D.ancestorRateMult r u (r v)`. -/
theorem ancestorRateMult_pos_of_mem [Fintype V] {D : Digraph V} (r : V → ℝ) {u v : V}
    (hv : v ∈ D.ancestors u) : 0 < D.ancestorRateMult r u (r v) := by
  classical rw [ancestorRateMult_def, Finset.card_pos]; exact ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩

/-- Along a resonant arc `D.Adj p u` (`r v = r u`), the exit-rate multiplicity strictly increases
from `p` to `u`. -/
theorem ancestorRateMult_lt_of_adj_of_eq [Fintype V] {D : Digraph V} (r : V → ℝ) {Φ : V → ℕ}
    (hΦ : ∀ ⦃x y : V⦄, D.Adj x y → Φ y < Φ x) {p u v : V} (hpu : D.Adj p u) (hrv : r v = r u) :
    D.ancestorRateMult r p (r v) + 1 ≤ D.ancestorRateMult r u (r u) := by
  classical
  rw [hrv, ancestorRateMult_def, ancestorRateMult_def]
  obtain ⟨hnot, hsub⟩ := not_mem_ancestors_of_adj_of_depth hΦ hpu
  let Sp : Finset V := (D.ancestors p).filter fun w ↦ r w = r u
  let Su : Finset V := (D.ancestors u).filter fun w ↦ r w = r u
  have hu_not : u ∉ Sp := fun h ↦ hnot (Finset.mem_filter.mp h).1
  have hins_sub : insert u Sp ⊆ Su := by
    intro w hw
    rcases Finset.mem_insert.mp hw with hwu | hwSp
    · rw [hwu]; exact Finset.mem_filter.mpr ⟨self_mem_ancestors D u, rfl⟩
    · obtain ⟨hwp, hrw⟩ := Finset.mem_filter.mp hwSp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hsub hwp)).1, hrw⟩
  exact (Finset.card_insert_of_notMem hu_not).symm ▸ Finset.card_le_card hins_sub

end AncestorsAndMultiplicities

section VariationOfConstants

/-- Scalar integrating-factor derivative identity: for continuous `g`,
`s ↦ Real.exp (-c * s) * ∫ tau in (0 : ℝ)..s, Real.exp (c * tau) * g tau` solves `y' = g - c y`.
-/
theorem hasDerivAt_exp_neg_mul_integral {g : ℝ → ℝ} (hg : Continuous g) (c t : ℝ) :
    HasDerivAt
      (fun s ↦ Real.exp (-c * s) * ∫ tau in (0 : ℝ)..s, Real.exp (c * tau) * g tau)
      (g t - c * (Real.exp (-c * t) * ∫ tau in (0 : ℝ)..t, Real.exp (c * tau) * g tau)) t := by
  have hcont : Continuous (fun tau : ℝ ↦ Real.exp (c * tau) * g tau) :=
    (continuous_exp_mul c).mul hg
  have hI : HasDerivAt (fun s ↦ ∫ tau in (0 : ℝ)..s, Real.exp (c * tau) * g tau)
      (Real.exp (c * t) * g t) t :=
    intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_volume hcont 0 t)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hmul := (hasDerivAt_exp_mul (-c) t).mul hI
  rwa [show (-c * Real.exp (-c * t)) * (∫ tau in (0 : ℝ)..t, Real.exp (c * tau) * g tau) +
      Real.exp (-c * t) * (Real.exp (c * t) * g t) =
      g t - c * (Real.exp (-c * t) * ∫ tau in (0 : ℝ)..t, Real.exp (c * tau) * g tau) by
    rw [show (-c * Real.exp (-c * t)) * (∫ tau in (0 : ℝ)..t, Real.exp (c * tau) * g tau) +
        Real.exp (-c * t) * (Real.exp (c * t) * g t) =
        (Real.exp (-c * t) * Real.exp (c * t)) * g t -
          c * (Real.exp (-c * t) * ∫ tau in (0 : ℝ)..t, Real.exp (c * tau) * g tau) by ring,
      exp_neg_mul_self, one_mul]] at hmul

/-- Scalar variation-of-constants identity: any global solution `f` of `f' = g - c f` satisfies
`f t = f 0 * Real.exp (-c * t) + ∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s)) * g s`. -/
theorem eq_exp_neg_mul_integral_of_hasDerivAt {f g : ℝ → ℝ} {c : ℝ} (hg : Continuous g)
    (hf : ∀ t, HasDerivAt f (g t - c * f t) t) (t : ℝ) :
    f t = f 0 * Real.exp (-c * t) + ∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s)) * g s := by
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun tau ↦ Real.exp (c * tau) * f tau) (Real.exp (c * s) * g s) s := fun s ↦ by
    have hmul := (hasDerivAt_exp_mul c s).mul (hf s)
    rwa [show (c * Real.exp (c * s)) * f s + Real.exp (c * s) * (g s - c * f s) =
      Real.exp (c * s) * g s by ring] at hmul
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    (intervalIntegrable_volume ((continuous_exp_mul c).mul hg) 0 t)
  simp only [mul_zero, Real.exp_zero, one_mul] at hftc
  have hmul :
      Real.exp (-c * t) * (∫ s in (0 : ℝ)..t, Real.exp (c * s) * g s) =
        f t - f 0 * Real.exp (-c * t) := by
    rw [hftc, show Real.exp (-c * t) * (Real.exp (c * t) * f t - f 0) =
      (Real.exp (-c * t) * Real.exp (c * t)) * f t - f 0 * Real.exp (-c * t) by ring,
      exp_neg_mul_self, one_mul]
  have hint_shift :
      Real.exp (-c * t) * (∫ s in (0 : ℝ)..t, Real.exp (c * s) * g s) =
        ∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s)) * g s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add, show -c * t + c * s = -c * (t - s) by ring]
  linarith

/-- Variation-of-constants integral representation for a master-equation solution `P` on a digraph
`D` initialized at `1` on a source `s` and `0` elsewhere. -/
theorem variationOfConstants_of_masterEq {V : Type*} [Fintype V] {D : Digraph V}
    [DecidableRel D.Adj] {s : V} (hs : D.IsSource s) (w : V → V → ℝ) (r : V → ℝ)
    {P : V → ℝ → ℝ}
    (hP : ∀ u t, HasDerivAt (P u)
      ((∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u), w p u * P p t) - r u * P u t) t)
    (hPs : P s 0 = 1) (hPu0 : ∀ u ≠ s, P u 0 = 0) (t : ℝ) :
    P s t = Real.exp (-r s * t) ∧
      ∀ u ≠ s, P u t =
        ∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u),
          w p u * ∫ tau in (0 : ℝ)..t, Real.exp (-r u * (t - tau)) * P p tau := by
  have hcontP : ∀ u : V, Continuous (P u) :=
    fun u ↦ Differentiable.continuous fun tau ↦ (hP u tau).differentiableAt
  have hvoc : ∀ u : V, P u t = P u 0 * Real.exp (-r u * t) +
      ∫ tau in (0 : ℝ)..t, Real.exp (-r u * (t - tau)) *
        (∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u), w p u * P p tau) := fun u ↦
    eq_exp_neg_mul_integral_of_hasDerivAt
      (continuous_finset_sum _ _ fun p _ ↦ continuous_const.mul (hcontP p)) (hP u) t
  constructor
  · have hfilt : Finset.univ.filter (fun p ↦ D.Adj p s) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun p _ ↦ hs p
    have hs_eq := hvoc s; rw [hPs, one_mul, hfilt] at hs_eq; simpa using hs_eq
  · intro u hu
    have hu_eq := hvoc u; rw [hPu0 u hu, zero_mul, zero_add] at hu_eq
    rw [hu_eq, show (fun tau : ℝ ↦ Real.exp (-r u * (t - tau)) *
        (∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u), w p u * P p tau)) =
        fun tau ↦ ∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u),
          w p u * (Real.exp (-r u * (t - tau)) * P p tau) from
      funext fun tau ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring,
      intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun p _ ↦ intervalIntegral.integral_const_mul _ _
    · intro p _
      exact intervalIntegrable_volume (continuous_const.mul ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).mul (hcontP p))) 0 t

end VariationOfConstants

/-! ### Non-Resonant and Resonant Polynomial Operators -/

section BatemanOperators

/-- Non-resonant polynomial operator updating the polynomial multiplier of `exp (-r v * t)` across
an arc `p → u` with rate difference `a = r u - r v ≠ 0`. -/
noncomputable def nonResonantPoly (a : ℝ) (Q : Polynomial ℝ) : Polynomial ℝ :=
  Q.sum fun k c ↦ ∑ l ∈ Finset.range (k + 1),
    Polynomial.C (c * (-1 : ℝ) ^ (k - l) *
      ((Nat.factorial k : ℝ) / ((Nat.factorial l : ℝ) * a ^ (k - l + 1)))) * Polynomial.X ^ l

/-- Definitional unfolding of `Digraph.nonResonantPoly`. -/
lemma nonResonantPoly_def (a : ℝ) (Q : Polynomial ℝ) :
    nonResonantPoly a Q = Q.sum fun k c ↦ ∑ l ∈ Finset.range (k + 1),
      Polynomial.C (c * (-1 : ℝ) ^ (k - l) *
        ((Nat.factorial k : ℝ) / ((Nat.factorial l : ℝ) * a ^ (k - l + 1)))) *
        Polynomial.X ^ l := rfl

/-- `Digraph.nonResonantPoly` sends `0` to `0`. -/
@[simp] theorem nonResonantPoly_zero (a : ℝ) : nonResonantPoly a 0 = 0 := by
  simp [nonResonantPoly_def]

/-- Non-resonant constant contribution added to the target vertex's own exponential mode
`exp (-r u * t)` across an arc `p → u` with `a = r u - r v ≠ 0`. -/
noncomputable def nonResonantConst (a : ℝ) (Q : Polynomial ℝ) : ℝ :=
  Q.sum fun k c ↦ c * (-1 : ℝ) ^ (k + 1) * ((Nat.factorial k : ℝ) / a ^ (k + 1))

/-- Definitional unfolding of `Digraph.nonResonantConst`. -/
lemma nonResonantConst_def (a : ℝ) (Q : Polynomial ℝ) :
    nonResonantConst a Q =
      Q.sum fun k c ↦ c * (-1 : ℝ) ^ (k + 1) * ((Nat.factorial k : ℝ) / a ^ (k + 1)) := rfl

/-- `Digraph.nonResonantConst` sends `0` to `0`. -/
@[simp] theorem nonResonantConst_zero (a : ℝ) : nonResonantConst a 0 = 0 := by
  simp [nonResonantConst_def]

/-- Resonant polynomial integration operator `∫_0^t Q(τ) dτ` updating the polynomial multiplier of
`exp (-r u * t)` when `r v = r u`. -/
noncomputable def resonantPoly (Q : Polynomial ℝ) : Polynomial ℝ :=
  Q.sum fun k c ↦ Polynomial.C (c / ((k + 1 : ℕ) : ℝ)) * Polynomial.X ^ (k + 1)

/-- Definitional unfolding of `Digraph.resonantPoly`. -/
lemma resonantPoly_def (Q : Polynomial ℝ) :
    resonantPoly Q =
      Q.sum fun k c ↦ Polynomial.C (c / ((k + 1 : ℕ) : ℝ)) * Polynomial.X ^ (k + 1) := rfl

/-- `Digraph.resonantPoly` sends `0` to `0`. -/
@[simp] theorem resonantPoly_zero : resonantPoly 0 = 0 := by simp [resonantPoly_def]

/-- The constant coefficient of `Digraph.resonantPoly Q` vanishes. -/
@[simp] theorem resonantPoly_coeff_zero (Q : Polynomial ℝ) : (resonantPoly Q).coeff 0 = 0 := by
  rw [resonantPoly_def, Polynomial.coeff_sum]; exact Finset.sum_eq_zero fun k _ ↦ by simp

/-- The `(m + 1)`-st coefficient of `Digraph.resonantPoly Q` equals `Q.coeff m / (m + 1)`. -/
@[simp] theorem resonantPoly_coeff_succ (Q : Polynomial ℝ) (m : ℕ) :
    (resonantPoly Q).coeff (m + 1) = Q.coeff m / ((m + 1 : ℕ) : ℝ) := by
  rw [resonantPoly_def, Q.sum_over_range' (fun k ↦ by simp) (max Q.natDegree m + 1) (by omega),
    finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, add_left_inj]
  rw [Finset.sum_eq_single m (fun k _ hkm ↦ ite_eq_right hkm.symm)
    (fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm), ite_eq_left rfl]

private lemma nonResonantPoly_coeff (a : ℝ) (Q : Polynomial ℝ) (m : ℕ) :
    (nonResonantPoly a Q).coeff m =
      ∑ k ∈ Finset.Icc m Q.natDegree,
        Q.coeff k * (-1 : ℝ) ^ (k - m) *
          ((Nat.factorial k : ℝ) / ((Nat.factorial m : ℝ) * a ^ (k - m + 1))) := by
  rw [nonResonantPoly_def,
    Q.sum_over_range' (fun k ↦ by simp) (max Q.natDegree m + 1) (by omega), finset_sum_coeff]
  simp only [finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  have hinner : ∀ k : ℕ,
      (∑ l ∈ Finset.range (k + 1), if m = l then Q.coeff k * (-1 : ℝ) ^ (k - l) *
          ((Nat.factorial k : ℝ) / ((Nat.factorial l : ℝ) * a ^ (k - l + 1))) else 0) =
      if m ≤ k then Q.coeff k * (-1 : ℝ) ^ (k - m) *
          ((Nat.factorial k : ℝ) / ((Nat.factorial m : ℝ) * a ^ (k - m + 1))) else 0 := fun k ↦ by
    by_cases hmk : m ≤ k
    · rw [ite_eq_left hmk, Finset.sum_eq_single m (fun l _ hlm ↦ ite_eq_right hlm.symm)
          (fun hm ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmk)) hm), ite_eq_left rfl]
    · rw [ite_eq_right hmk]
      exact Finset.sum_eq_zero fun l hl ↦ ite_eq_right (by have := Finset.mem_range.mp hl; omega)
  simp_rw [hinner]
  rw [← Finset.sum_filter, show (Finset.range (max Q.natDegree m + 1)).filter (fun k ↦ m ≤ k) =
      Finset.Icc m (max Q.natDegree m) by ext k; simp; omega]
  by_cases hmq : m ≤ Q.natDegree
  · rw [max_eq_left hmq]
  · rw [max_eq_right (by omega), Finset.Icc_self, Finset.Icc_eq_empty (by omega),
      Finset.sum_singleton, Finset.sum_empty]
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < m)]

private lemma nonResonantConst_eq_sum_range (a : ℝ) (Q : Polynomial ℝ) :
    nonResonantConst a Q =
      ∑ k ∈ Finset.range (Q.natDegree + 1),
        Q.coeff k * (-1 : ℝ) ^ (k + 1) * ((Nat.factorial k : ℝ) / a ^ (k + 1)) :=
  Q.sum_over_range fun k ↦ by simp

/-- Degree bound for `Digraph.nonResonantPoly`: `(nonResonantPoly a Q).natDegree ≤ Q.natDegree`. -/
theorem natDegree_nonResonantPoly_le (a : ℝ) (Q : Polynomial ℝ) :
    (nonResonantPoly a Q).natDegree ≤ Q.natDegree := by
  rw [nonResonantPoly_def, Polynomial.sum_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun l hl ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ l).trans
        ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans
          (Polynomial.le_natDegree_of_mem_supp k hk))

/-- Degree bound for `Digraph.resonantPoly`: `(resonantPoly Q).natDegree ≤ Q.natDegree + 1`. -/
theorem natDegree_resonantPoly_le (Q : Polynomial ℝ) :
    (resonantPoly Q).natDegree ≤ Q.natDegree + 1 := by
  rw [resonantPoly_def, Polynomial.sum_def]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ (k + 1)).trans
      (Nat.add_le_add_right (Polynomial.le_natDegree_of_mem_supp k hk) 1)

/-- Exact interval-integral evaluation against `nonResonantPoly` and `nonResonantConst` in the
non-resonant regime `r_v ≠ r_u`. -/
theorem integral_exp_mul_eval_exp_of_ne {r_u r_v : ℝ} (hr : r_v ≠ r_u)
    (Q : Polynomial ℝ) (t : ℝ) :
    (∫ tau in (0 : ℝ)..t, Real.exp (-r_u * (t - tau)) * (Q.eval tau * Real.exp (-r_v * tau))) =
      (nonResonantPoly (r_u - r_v) Q).eval t * Real.exp (-r_v * t) +
        nonResonantConst (r_u - r_v) Q * Real.exp (-r_u * t) := by
  have ha : r_u - r_v ≠ 0 := sub_ne_zero.mpr hr.symm
  simp_rw [show ∀ tau : ℝ, Real.exp (-r_u * (t - tau)) * (Q.eval tau * Real.exp (-r_v * tau)) =
      ∑ k ∈ Q.support, Q.coeff k *
        (Real.exp (-r_u * t) * (tau ^ k * Real.exp ((r_u - r_v) * tau))) from fun tau ↦ by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show Real.exp (-r_u * (t - tau)) * (Q.coeff k * tau ^ k * Real.exp (-r_v * tau)) =
      Q.coeff k * (tau ^ k * (Real.exp (-r_u * (t - tau)) * Real.exp (-r_v * tau))) by ring,
      exp_sub_mul_exp_neg]; ring]
  rw [intervalIntegral.integral_finsetSum]
  · have hterm : ∀ k ∈ Q.support,
        (∫ tau in (0 : ℝ)..t,
          Q.coeff k * (Real.exp (-r_u * t) * (tau ^ k * Real.exp ((r_u - r_v) * tau)))) =
          Q.coeff k * (∑ l ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - l) *
            ((Nat.factorial k : ℝ) / ((Nat.factorial l : ℝ) * (r_u - r_v) ^ (k - l + 1))) *
            t ^ l) * Real.exp (-r_v * t) + Q.coeff k * (-1 : ℝ) ^ (k + 1) *
            ((Nat.factorial k : ℝ) / (r_u - r_v) ^ (k + 1)) * Real.exp (-r_u * t) := fun k _ ↦ by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        ← Real.polyExpIntegral_def, Real.polyExpIntegral_ne_eq_sum_range k ha t, mul_add,
        ← mul_assoc (Real.exp (-r_u * t)),
        show Real.exp (-r_u * t) * Real.exp ((r_u - r_v) * t) = Real.exp (-r_v * t) by
          rw [← Real.exp_add]; congr 1; ring]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    congr 2; rw [nonResonantPoly_def, Polynomial.eval_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eval_finset_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
  · intro k _; exact intervalIntegrable_volume (continuous_const.mul (continuous_const.mul
      ((continuous_pow k).mul (continuous_exp_mul (r_u - r_v))))) 0 t

/-- Exact interval-integral evaluation against `resonantPoly` in the resonant regime `r_v = r_u`. -/
theorem integral_exp_mul_eval_exp_of_eq {r_u r_v : ℝ} (hr : r_v = r_u)
    (Q : Polynomial ℝ) (t : ℝ) :
    (∫ tau in (0 : ℝ)..t, Real.exp (-r_u * (t - tau)) * (Q.eval tau * Real.exp (-r_v * tau))) =
      (resonantPoly Q).eval t * Real.exp (-r_u * t) := by
  rw [hr]
  simp_rw [show ∀ tau : ℝ, Real.exp (-r_u * (t - tau)) * (Q.eval tau * Real.exp (-r_u * tau)) =
      ∑ k ∈ Q.support, Q.coeff k * (Real.exp (-r_u * t) * (tau ^ k * Real.exp (0 * tau))) from
    fun tau ↦ by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show Real.exp (-r_u * (t - tau)) * (Q.coeff k * tau ^ k * Real.exp (-r_u * tau)) =
        Q.coeff k * (tau ^ k * (Real.exp (-r_u * (t - tau)) * Real.exp (-r_u * tau))) by ring,
        exp_sub_mul_exp_neg, sub_self, zero_mul, Real.exp_zero, mul_one]; ring]
  rw [intervalIntegral.integral_finsetSum]
  · have hterm : ∀ k ∈ Q.support,
        (∫ tau in (0 : ℝ)..t,
          Q.coeff k * (Real.exp (-r_u * t) * (tau ^ k * Real.exp (0 * tau)))) =
          (Q.coeff k / ((k + 1 : ℕ) : ℝ)) * t ^ (k + 1) * Real.exp (-r_u * t) := fun k _ ↦ by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        ← Real.polyExpIntegral_def, Real.polyExpIntegral_eq k 0 t, ite_eq_left rfl]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    congr 1; rw [resonantPoly_def, Polynomial.eval_sum, Polynomial.sum_def]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  · intro k _; exact intervalIntegrable_volume (continuous_const.mul (continuous_const.mul
      ((continuous_pow k).mul (continuous_exp_mul 0)))) 0 t

end BatemanOperators

/-! ### Degeneracy-Free Generalized Bateman Polynomials and Master Equation Solution -/

section BatemanPolynomial

/-- Generalized degeneracy-free Bateman polynomial `batemanPoly D Φ hΦ w r s u v` multiplying
`exp (-r v * t)` in the closed-form solution of the continuous-time master equation on a finite
DAG `D` initialized at source `s`. -/
noncomputable def batemanPoly {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (Φ : V → ℕ) (hΦ : ∀ ⦃u v : V⦄, D.Adj u v → Φ v < Φ u)
    (w : V → V → ℝ) (r : V → ℝ) (s : V) (u v : V) : Polynomial ℝ := by
  classical
  exact if hus : u = s then if v = s then 1 else 0
  else Finset.univ.sum fun p ↦ if hp : D.Adj p u then
      (if r v ≠ r u then w p u • nonResonantPoly (r u - r v) (batemanPoly D Φ hΦ w r s p v)
      else 0) + (if v = u then Finset.univ.sum fun v' ↦
          if r v' ≠ r u then
            Polynomial.C (w p u * nonResonantConst (r u - r v') (batemanPoly D Φ hΦ w r s p v'))
          else w p u • resonantPoly (batemanPoly D Φ hΦ w r s p v')
      else 0)
    else 0
termination_by Finset.univ.sup Φ - Φ u
decreasing_by
  all_goals
    exact Nat.sub_lt_sub_left
      (lt_of_lt_of_le (hΦ hp) (Finset.le_sup (Finset.mem_univ p))) (hΦ hp)

/-- Base-case evaluation of `Digraph.batemanPoly` at the initial source vertex `s`. -/
@[simp] theorem batemanPoly_source {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (Φ : V → ℕ) (hΦ : ∀ ⦃u v : V⦄, D.Adj u v → Φ v < Φ u)
    (w : V → V → ℝ) (r : V → ℝ) (s v : V) :
    batemanPoly D Φ hΦ w r s s v = if v = s then 1 else 0 := by rw [batemanPoly]; simp

/-- Recursive expansion of `Digraph.batemanPoly` at any non-source vertex `u ≠ s`. -/
theorem batemanPoly_ne_source {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (Φ : V → ℕ)
    (hΦ : ∀ ⦃u v : V⦄, D.Adj u v → Φ v < Φ u)
    (w : V → V → ℝ) (r : V → ℝ) {s u : V} (hu : u ≠ s) (v : V) :
    batemanPoly D Φ hΦ w r s u v =
      ∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u),
        ((if r v ≠ r u then
          w p u • nonResonantPoly (r u - r v) (batemanPoly D Φ hΦ w r s p v)
        else 0) +
        (if v = u then
          Finset.univ.sum fun v' ↦
            if r v' ≠ r u then
              Polynomial.C
                (w p u * nonResonantConst (r u - r v') (batemanPoly D Φ hΦ w r s p v'))
            else
              w p u • resonantPoly (batemanPoly D Φ hΦ w r s p v')
        else 0)) := by
  classical
  conv_lhs => rw [batemanPoly]
  rw [dite_eq_right hu, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : D.Adj p u <;> simp [hp]

/-- `Digraph.batemanPoly D Φ hΦ w r s u v` vanishes whenever `v` is not an ancestor of `u`. -/
theorem batemanPoly_eq_zero_of_not_mem_ancestors {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (Φ : V → ℕ) (hΦ : ∀ ⦃u v : V⦄, D.Adj u v → Φ v < Φ u)
    (w : V → V → ℝ) (r : V → ℝ) (s u v : V) (hv : v ∉ D.ancestors u) :
    batemanPoly D Φ hΦ w r s u v = 0 := by
  classical
  induction hmeas : Finset.univ.sup Φ - Φ u using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    by_cases hus : u = s
    · subst hus; rw [batemanPoly_source]
      simp [show v ≠ u from fun h ↦ hv (h ▸ self_mem_ancestors D u)]
    · rw [batemanPoly_ne_source D Φ hΦ w r hus v]
      have hvu : v ≠ u := fun h ↦ hv (h ▸ self_mem_ancestors D u)
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hpu : D.Adj p u := (Finset.mem_filter.mp hp).2
      have hlt : Finset.univ.sup Φ - Φ p < m := by
        rw [← hmeas]; exact Nat.sub_lt_sub_left
          (lt_of_lt_of_le (hΦ hpu) (Finset.le_sup (Finset.mem_univ p))) (hΦ hpu)
      simp [hvu, ih (Finset.univ.sup Φ - Φ p) hlt p
        (fun h ↦ hv (ancestors_subset_of_adj hpu h)) rfl]

/-- Coefficient update of `Digraph.batemanPoly` at off-diagonal exponential modes `v ≠ u`. -/
theorem batemanPoly_coeff_ne {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (Φ : V → ℕ)
    (hΦ : ∀ ⦃u v : V⦄, D.Adj u v → Φ v < Φ u)
    (w : V → V → ℝ) (r : V → ℝ) {s u v : V} (hu : u ≠ s) (hvu : v ≠ u) (m : ℕ) :
    (batemanPoly D Φ hΦ w r s u v).coeff m =
      if r v = r u then 0
      else
        ∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u),
          w p u * ∑ k ∈ Finset.Icc m (batemanPoly D Φ hΦ w r s p v).natDegree,
            (batemanPoly D Φ hΦ w r s p v).coeff k * (-1 : ℝ) ^ (k - m) *
              ((Nat.factorial k : ℝ) / ((Nat.factorial m : ℝ) * (r u - r v) ^ (k - m + 1))) := by
  rw [batemanPoly_ne_source D Φ hΦ w r hu v, finset_sum_coeff]
  by_cases hrv : r v = r u
  · rw [ite_eq_left hrv]; exact Finset.sum_eq_zero fun p _ ↦ by simp [hrv, hvu]
  · rw [ite_eq_right hrv]
    exact Finset.sum_congr rfl fun p _ ↦ by
      simp [hrv, hvu, smul_eq_mul, nonResonantPoly_coeff]

/-- Constant-term (`m = 0`) coefficient update of `Digraph.batemanPoly` at the target vertex `u`.
-/
theorem batemanPoly_coeff_self_zero {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (Φ : V → ℕ)
    (hΦ : ∀ ⦃u v : V⦄, D.Adj u v → Φ v < Φ u)
    (w : V → V → ℝ) (r : V → ℝ) {s u : V} (hu : u ≠ s) :
    (batemanPoly D Φ hΦ w r s u u).coeff 0 =
      ∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u),
        w p u * ∑ v' ∈ Finset.univ.filter (fun v' ↦ r v' ≠ r u),
          ∑ k ∈ Finset.range ((batemanPoly D Φ hΦ w r s p v').natDegree + 1),
            (batemanPoly D Φ hΦ w r s p v').coeff k * (-1 : ℝ) ^ (k + 1) *
              ((Nat.factorial k : ℝ) / (r u - r v') ^ (k + 1)) := by
  rw [batemanPoly_ne_source D Φ hΦ w r hu u, finset_sum_coeff]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [ite_eq_right (not_not.mpr rfl), ite_eq_left rfl, zero_add, finset_sum_coeff,
    Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v' _ ↦ ?_
  by_cases hrv' : r v' = r u
  · rw [ite_eq_right (not_not.mpr hrv'), ite_eq_right (not_not.mpr hrv'),
      AddMonoidAlgebra.coeff_smul_apply, resonantPoly_coeff_zero, smul_zero]
  · rw [ite_eq_left hrv', ite_eq_left hrv', Polynomial.coeff_C_zero,
      nonResonantConst_eq_sum_range, Finset.mul_sum]

/-- Secular (`m + 1`) coefficient update of `Digraph.batemanPoly` at the target vertex `u`. -/
theorem batemanPoly_coeff_self_succ {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (Φ : V → ℕ)
    (hΦ : ∀ ⦃u v : V⦄, D.Adj u v → Φ v < Φ u)
    (w : V → V → ℝ) (r : V → ℝ) {s u : V} (hu : u ≠ s) (m : ℕ) :
    (batemanPoly D Φ hΦ w r s u u).coeff (m + 1) =
      ∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u),
        w p u * ∑ v' ∈ Finset.univ.filter (fun v' ↦ r v' = r u),
          (batemanPoly D Φ hΦ w r s p v').coeff m / ((m + 1 : ℕ) : ℝ) := by
  rw [batemanPoly_ne_source D Φ hΦ w r hu u, finset_sum_coeff]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [ite_eq_right (not_not.mpr rfl), ite_eq_left rfl, zero_add, finset_sum_coeff,
    Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v' _ ↦ ?_
  by_cases hrv' : r v' = r u
  · rw [ite_eq_right (not_not.mpr hrv'), ite_eq_left hrv', AddMonoidAlgebra.coeff_smul_apply,
      resonantPoly_coeff_succ, smul_eq_mul]
  · rw [ite_eq_left hrv', ite_eq_right hrv', Polynomial.coeff_C_succ]

/-- Sharp secular degree bound: the polynomial multiplying `exp (-r v * t)` at vertex `u` has
degree at most `D.ancestorRateMult r u (r v) - 1`. -/
theorem natDegree_batemanPoly_le {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (Φ : V → ℕ) (hΦ : ∀ ⦃u v : V⦄, D.Adj u v → Φ v < Φ u)
    (w : V → V → ℝ) (r : V → ℝ) (s u v : V) :
    (batemanPoly D Φ hΦ w r s u v).natDegree ≤ D.ancestorRateMult r u (r v) - 1 := by
  classical
  induction hmeas : Finset.univ.sup Φ - Φ u using Nat.strong_induction_on generalizing u v with
  | ind m ih =>
    by_cases hus : u = s
    · subst hus; rw [batemanPoly_source]; split_ifs <;> simp
    · rw [batemanPoly_ne_source D Φ hΦ w r hus v]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun p hp ↦ ?_
      have hpu : D.Adj p u := (Finset.mem_filter.mp hp).2
      have hlt : Finset.univ.sup Φ - Φ p < m := by
        rw [← hmeas]; exact Nat.sub_lt_sub_left
          (lt_of_lt_of_le (hΦ hpu) (Finset.le_sup (Finset.mem_univ p))) (hΦ hpu)
      by_cases hvu : v = u
      · subst hvu
        rw [ite_eq_right (not_not.mpr rfl), ite_eq_left rfl, zero_add]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun v' _ ↦ ?_
        by_cases hrv' : r v' = r v
        · rw [ite_eq_right (not_not.mpr hrv')]
          by_cases hzero : batemanPoly D Φ hΦ w r s p v' = 0
          · simp [hzero]
          · have := ancestorRateMult_pos_of_mem r (by
              by_contra hnot
              exact hzero (batemanPoly_eq_zero_of_not_mem_ancestors D Φ hΦ w r s p v' hnot))
            have := ih (Finset.univ.sup Φ - Φ p) hlt p v' rfl
            have := ancestorRateMult_lt_of_adj_of_eq r hΦ hpu hrv'
            exact (Polynomial.natDegree_smul_le _ _).trans
              ((natDegree_resonantPoly_le _).trans (by omega))
        · rw [ite_eq_left hrv', Polynomial.natDegree_C]; exact Nat.zero_le _
      · by_cases hrv : r v = r u
        · simp [hvu, hrv]
        · rw [ite_eq_left hrv, ite_eq_right hvu, add_zero]
          exact (Polynomial.natDegree_smul_le _ _).trans
            ((natDegree_nonResonantPoly_le _ _).trans
              ((ih (Finset.univ.sup Φ - Φ p) hlt p v rfl).trans
                (Nat.sub_le_sub_right (by
                  rw [ancestorRateMult_def, ancestorRateMult_def]
                  exact Finset.card_le_card
                    (Finset.filter_subset_filter _ (ancestors_subset_of_adj hpu))) 1)))

private lemma sum_batemanPoly_eq_sum_univ {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (Φ : V → ℕ) (hΦ : ∀ ⦃u v : V⦄, D.Adj u v → Φ v < Φ u)
    (w : V → V → ℝ) (r : V → ℝ) (s u : V) (t : ℝ) :
    (∑ v ∈ D.ancestors u, (batemanPoly D Φ hΦ w r s u v).eval t * Real.exp (-r v * t)) =
      ∑ v : V, (batemanPoly D Φ hΦ w r s u v).eval t * Real.exp (-r v * t) := by
  refine Finset.sum_subset (Finset.subset_univ (D.ancestors u)) fun v _ hv ↦ ?_
  rw [batemanPoly_eq_zero_of_not_mem_ancestors D Φ hΦ w r s u v hv, Polynomial.eval_zero, zero_mul]

private lemma sum_batemanPoly_ne_source_eq_integral {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (Φ : V → ℕ)
    (hΦ : ∀ ⦃u v : V⦄, D.Adj u v → Φ v < Φ u)
    (w : V → V → ℝ) (r : V → ℝ) {s u : V} (hu : u ≠ s) (t : ℝ) :
    (∑ v ∈ D.ancestors u, (batemanPoly D Φ hΦ w r s u v).eval t * Real.exp (-r v * t)) =
      ∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u),
        w p u * ∫ tau in (0 : ℝ)..t, Real.exp (-r u * (t - tau)) *
          (∑ v ∈ D.ancestors p,
            (batemanPoly D Φ hΦ w r s p v).eval tau * Real.exp (-r v * tau)) := by
  rw [sum_batemanPoly_eq_sum_univ]
  simp_rw [show ∀ v : V, (batemanPoly D Φ hΦ w r s u v).eval t * Real.exp (-r v * t) =
      ∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u),
        ((if r v ≠ r u then
          w p u * ((nonResonantPoly (r u - r v) (batemanPoly D Φ hΦ w r s p v)).eval t *
            Real.exp (-r v * t)) else 0) +
        (if v = u then
          ∑ v' : V, if r v' ≠ r u then
              w p u * (nonResonantConst (r u - r v') (batemanPoly D Φ hΦ w r s p v') *
                Real.exp (-r u * t))
            else w p u * ((resonantPoly (batemanPoly D Φ hΦ w r s p v')).eval t *
                Real.exp (-r u * t)) else 0)) from fun v ↦ by
    rw [batemanPoly_ne_source D Φ hΦ w r hu v, eval_finset_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Polynomial.eval_add, add_mul]
    congr 1
    · by_cases hrv : r v = r u
      · simp [hrv]
      · rw [ite_eq_left hrv, ite_eq_left hrv, smul_poly_eval]; ring
    · by_cases hvu : v = u
      · rw [hvu, ite_eq_left rfl, ite_eq_left rfl, eval_finset_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v' _ ↦ ?_
        by_cases hrv' : r v' = r u
        · rw [ite_eq_right (not_not.mpr hrv'), ite_eq_right (not_not.mpr hrv'), smul_poly_eval]
          ring
        · rw [ite_eq_left hrv', ite_eq_left hrv', Polynomial.eval_C]; ring
      · simp [hvu]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, ← Finset.sum_add_distrib]
  simp_rw [show ∀ v' : V,
      ((if r v' ≠ r u then
        w p u * ((nonResonantPoly (r u - r v') (batemanPoly D Φ hΦ w r s p v')).eval t *
          Real.exp (-r v' * t)) else 0) +
      (if r v' ≠ r u then
        w p u * (nonResonantConst (r u - r v') (batemanPoly D Φ hΦ w r s p v') *
          Real.exp (-r u * t))
      else
        w p u * ((resonantPoly (batemanPoly D Φ hΦ w r s p v')).eval t *
          Real.exp (-r u * t)))) =
      w p u * ∫ tau in (0 : ℝ)..t, Real.exp (-r u * (t - tau)) *
        ((batemanPoly D Φ hΦ w r s p v').eval tau * Real.exp (-r v' * tau)) from fun v' ↦ by
    by_cases hrv' : r v' = r u
    · rw [ite_eq_right (not_not.mpr hrv'), ite_eq_right (not_not.mpr hrv'), zero_add,
        integral_exp_mul_eval_exp_of_eq hrv']
    · rw [ite_eq_left hrv', ite_eq_left hrv', integral_exp_mul_eval_exp_of_ne hrv', mul_add],
    ← Finset.mul_sum]
  congr 1; simp_rw [sum_batemanPoly_eq_sum_univ, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  intro v' _; exact intervalIntegrable_volume
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
      ((continuous_poly_eval _).mul (continuous_exp_mul (-r v')))) 0 t

/-- **Generalized degeneracy-free Bateman closed-form solution**: for any master-equation solution
`P` on a finite depth-equipped digraph `D` initialized at `1` on a source `s` and `0` elsewhere,
`P u t = ∑ v ∈ D.ancestors u, (batemanPoly D Φ hΦ w r s u v).eval t * Real.exp (-r v * t)`
for all `u : V` and `t : ℝ`, with zero non-degeneracy assumption on `r`. -/
theorem masterEq_eq_sum_batemanPoly {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (Φ : V → ℕ)
    (hΦ : ∀ ⦃u v : V⦄, D.Adj u v → Φ v < Φ u)
    (w : V → V → ℝ) (r : V → ℝ) {s : V} (hs : D.IsSource s) {P : V → ℝ → ℝ}
    (hP : ∀ u t, HasDerivAt (P u)
      ((∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u), w p u * P p t) - r u * P u t) t)
    (hPs : P s 0 = 1) (hPu0 : ∀ u ≠ s, P u 0 = 0) (u : V) (t : ℝ) :
    P u t = ∑ v ∈ D.ancestors u, (batemanPoly D Φ hΦ w r s u v).eval t * Real.exp (-r v * t) := by
  have hvoc := variationOfConstants_of_masterEq hs w r hP hPs hPu0
  induction hmeas : Finset.univ.sup Φ - Φ u using Nat.strong_induction_on generalizing u t with
  | ind m ih =>
    by_cases hus : u = s
    · subst hus; rw [(hvoc t).1, sum_batemanPoly_eq_sum_univ]
      conv_rhs =>
        rw [Finset.sum_eq_single u (fun v _ hvu ↦ by
            rw [batemanPoly_source, ite_eq_right hvu, Polynomial.eval_zero, zero_mul])
          (fun hu ↦ absurd (Finset.mem_univ u) hu)]
      rw [batemanPoly_source, ite_eq_left rfl, Polynomial.eval_one, one_mul]
    · rw [(hvoc t).2 u hus, sum_batemanPoly_ne_source_eq_integral D Φ hΦ w r hus t]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpu : D.Adj p u := (Finset.mem_filter.mp hp).2
      have hlt : Finset.univ.sup Φ - Φ p < m := by
        rw [← hmeas]; exact Nat.sub_lt_sub_left
          (lt_of_lt_of_le (hΦ hpu) (Finset.le_sup (Finset.mem_univ p))) (hΦ hpu)
      congr 1
      exact intervalIntegral.integral_congr fun tau _ ↦
        congrArg _ (ih (Finset.univ.sup Φ - Φ p) hlt p tau rfl)

/-- Direct ODE and initial-condition verification for the generalized Bateman closed-form formula:
for any source `s` of a finite depth-equipped digraph `D`,
`P u t = ∑ v ∈ D.ancestors u, (batemanPoly D Φ hΦ w r s u v).eval t * Real.exp (-r v * t)`
satisfies the master equation ODE at every `u : V`, `t : ℝ` and initial condition
`if u = s then 1 else 0`. -/
theorem hasDerivAt_sum_batemanPoly {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (Φ : V → ℕ)
    (hΦ : ∀ ⦃u v : V⦄, D.Adj u v → Φ v < Φ u)
    (w : V → V → ℝ) (r : V → ℝ) {s : V} (hs : D.IsSource s) :
    let P : V → ℝ → ℝ := fun u t ↦
      ∑ v ∈ D.ancestors u, (batemanPoly D Φ hΦ w r s u v).eval t * Real.exp (-r v * t)
    (∀ u, P u 0 = if u = s then 1 else 0) ∧
      (∀ u t, HasDerivAt (P u)
        ((∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u), w p u * P p t) - r u * P u t) t) := by
  intro P
  have hP_source : ∀ t : ℝ, P s t = Real.exp (-r s * t) := fun t ↦ by
    dsimp only [P]
    rw [sum_batemanPoly_eq_sum_univ, Finset.sum_eq_single s
      (fun v _ hvs ↦ by rw [batemanPoly_source, ite_eq_right hvs, Polynomial.eval_zero, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ s) h),
      batemanPoly_source, ite_eq_left rfl, Polynomial.eval_one, one_mul]
  have hP_ne : ∀ {u : V}, u ≠ s → ∀ t : ℝ,
      P u t = ∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u),
        w p u * (Real.exp (-r u * t) * ∫ tau in (0 : ℝ)..t, Real.exp (r u * tau) * P p tau) := by
    intro u hu t; dsimp only [P]
    rw [sum_batemanPoly_ne_source_eq_integral D Φ hΦ w r hu t]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun tau _ ↦ by
      rw [show Real.exp (-r u * (t - tau)) = Real.exp (-r u * t) * Real.exp (r u * tau) by
        rw [← Real.exp_add]; congr 1; ring, mul_assoc]
  constructor
  · intro u; by_cases hus : u = s
    · subst hus; rw [ite_eq_left rfl, hP_source 0]; simp
    · rw [ite_eq_right hus, hP_ne hus 0]; simp
  · intro u t; by_cases hus : u = s
    · subst hus
      have hfilt : Finset.univ.filter (fun p ↦ D.Adj p u) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun p _ ↦ hs p
      rw [show P u = fun tau ↦ Real.exp (-r u * tau) from funext hP_source,
        hfilt, Finset.sum_empty, zero_sub]
      simpa using hasDerivAt_exp_mul (-r u) t
    · rw [show P u = fun s' ↦ ∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u),
          w p u * (Real.exp (-r u * s') * ∫ tau in (0 : ℝ)..s', Real.exp (r u * tau) * P p tau)
        from funext (hP_ne hus)]
      have hcontP : ∀ p : V, Continuous (P p) := fun p ↦
        continuous_finset_sum _ _ fun v _ ↦ (continuous_poly_eval _).mul (continuous_exp_mul (-r v))
      have hsum := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ.filter (fun p ↦ D.Adj p u)) ↦
        (hasDerivAt_exp_neg_mul_integral (hcontP p) (r u) t).const_mul (w p u)
      rwa [show (∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u),
          w p u * (P p t - r u * (Real.exp (-r u * t) *
            ∫ tau in (0 : ℝ)..t, Real.exp (r u * tau) * P p tau))) =
          (∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u), w p u * P p t) -
            r u * (∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u),
              w p u * (Real.exp (-r u * t) *
                ∫ tau in (0 : ℝ)..t, Real.exp (r u * tau) * P p tau)) by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun p _ ↦ by ring] at hsum

end BatemanPolynomial

/-! ### Concrete Non-Vacuity and Secular-Degeneracy Witnesses on `Fin 3` -/

section Witnesses

/-- Three-state directed cascade `0 → 1 → 2` on `Fin 3`. -/
def chainDigraph3 : Digraph (Fin 3) where Adj u v := u.val + 1 = v.val

instance : DecidableRel chainDigraph3.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.val + 1 = v.val))

/-- Depth function `Φ u = 2 - u` on `Fin 3` strictly decreasing along `chainDigraph3`. -/
def chainDepth3 (u : Fin 3) : ℕ := 2 - u.val

/-- `chainDepth3` strictly decreases along every arc of `chainDigraph3`. -/
theorem chainDepth3_spec :
    ∀ ⦃u v : Fin 3⦄, chainDigraph3.Adj u v → chainDepth3 v < chainDepth3 u := by
  intro u v huv; change u.val + 1 = v.val at huv; simp only [chainDepth3]; omega

/-- Vertex `0` is a source of `chainDigraph3`. -/
theorem isSource_chainDigraph3_zero : chainDigraph3.IsSource 0 := by
  intro u hu; change u.val + 1 = (0 : Fin 3).val at hu; omega

/-- Unit transition weights along the arcs of `chainDigraph3`. -/
def unitChainWeights3 (u v : Fin 3) : ℝ := if u.val + 1 = v.val then 1 else 0

private lemma filter_chainDigraph3_one :
    Finset.univ.filter (fun p : Fin 3 ↦ chainDigraph3.Adj p 1) = {0} := by
  ext p; fin_cases p <;> simp [chainDigraph3]

private lemma filter_chainDigraph3_two :
    Finset.univ.filter (fun p : Fin 3 ↦ chainDigraph3.Adj p 2) = {1} := by
  ext p; fin_cases p <;> simp [chainDigraph3]

private lemma resonantPoly_one : resonantPoly 1 = Polynomial.X := by
  ext n; rcases n with _ | _ | k <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]

private lemma resonantPoly_X :
    resonantPoly Polynomial.X = Polynomial.C (1 / 2) * Polynomial.X ^ 2 := by
  ext n; rcases n with _ | _ | _ | k <;> simp [Polynomial.coeff_X]

private lemma hasDerivAt_tau_exp_neg2 (tau : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s * Real.exp (-2 * s))
      (1 * Real.exp (-2 * tau) + tau * (-2 * Real.exp (-2 * tau))) tau :=
  (hasDerivAt_id tau).mul (hasDerivAt_exp_mul (-2) tau)

private lemma chainDigraph3_masterEq_sol (r : Fin 3 → ℝ) (P : Fin 3 → ℝ → ℝ)
    (hP0 : P 0 0 = 1) (hP1 : P 1 0 = 0) (hP2 : P 2 0 = 0)
    (hd0 : ∀ tau, HasDerivAt (P 0) (-r 0 * P 0 tau) tau)
    (hd1 : ∀ tau, HasDerivAt (P 1) (P 0 tau - r 1 * P 1 tau) tau)
    (hd2 : ∀ tau, HasDerivAt (P 2) (P 1 tau - r 2 * P 2 tau) tau) (t : ℝ) :
    P 1 t = ∑ v ∈ chainDigraph3.ancestors 1,
      (batemanPoly chainDigraph3 chainDepth3 chainDepth3_spec
        unitChainWeights3 r 0 1 v).eval t * Real.exp (-r v * t) ∧
    P 2 t = ∑ v ∈ chainDigraph3.ancestors 2,
      (batemanPoly chainDigraph3 chainDepth3 chainDepth3_spec
        unitChainWeights3 r 0 2 v).eval t * Real.exp (-r v * t) := by
  have h0 : Finset.univ.filter (fun p : Fin 3 ↦ chainDigraph3.Adj p 0) = ∅ := by
    ext p; fin_cases p <;> simp [chainDigraph3]
  have hP : ∀ u tau, HasDerivAt (P u)
      ((∑ p ∈ Finset.univ.filter (fun p ↦ chainDigraph3.Adj p u),
        unitChainWeights3 p u * P p tau) - r u * P u tau) tau
    | 0, tau => by rw [h0, Finset.sum_empty, zero_sub]; simpa using hd0 tau
    | 1, tau => by
      rw [filter_chainDigraph3_one, Finset.sum_singleton]; simpa [unitChainWeights3] using hd1 tau
    | 2, tau => by
      rw [filter_chainDigraph3_two, Finset.sum_singleton]; simpa [unitChainWeights3] using hd2 tau
  exact ⟨masterEq_eq_sum_batemanPoly chainDigraph3 chainDepth3 chainDepth3_spec unitChainWeights3 r
      isSource_chainDigraph3_zero hP hP0 (fun u hu ↦ by fin_cases u <;> simp_all) 1 t,
    masterEq_eq_sum_batemanPoly chainDigraph3 chainDepth3 chainDepth3_spec unitChainWeights3 r
      isSource_chainDigraph3_zero hP hP0 (fun u hu ↦ by fin_cases u <;> simp_all) 2 t⟩

private lemma batemanPoly_chain3_one_of_eq (r : Fin 3 → ℝ) (hr : r 0 = r 1) :
    batemanPoly chainDigraph3 chainDepth3 chainDepth3_spec unitChainWeights3 r 0 1 0 = 0 ∧
      batemanPoly chainDigraph3 chainDepth3 chainDepth3_spec unitChainWeights3 r 0 1 1 =
        Polynomial.X ∧
      batemanPoly chainDigraph3 chainDepth3 chainDepth3_spec unitChainWeights3 r 0 1 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [batemanPoly_ne_source _ _ _ _ _ (by decide : (1 : Fin 3) ≠ 0) 0,
      filter_chainDigraph3_one, Finset.sum_singleton]; simp [hr]
  · rw [batemanPoly_ne_source _ _ _ _ _ (by decide : (1 : Fin 3) ≠ 0) 1,
      filter_chainDigraph3_one, Finset.sum_singleton]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add, Fin.sum_univ_three]
    simp [batemanPoly_source, hr, unitChainWeights3, resonantPoly_one]
  · rw [batemanPoly_ne_source _ _ _ _ _ (by decide : (1 : Fin 3) ≠ 0) 2,
      filter_chainDigraph3_one, Finset.sum_singleton]
    simp [batemanPoly_source]

/-- Double-degenerate exit rates on `Fin 3`: `r 0 = r 1 = 2` and `r 2 = 5`. -/
def doubleDegenerateRates3 : Fin 3 → ℝ | 0 => 2 | 1 => 2 | 2 => 5

/-- Triple-degenerate exit rates on `Fin 3`: `r 0 = r 1 = r 2 = 2`. -/
def tripleDegenerateRates3 : Fin 3 → ℝ := fun _ ↦ 2

/-- Distinct exit rates on `Fin 3`: `r 0 = 3, r 1 = 2, r 2 = 1`. -/
def distinctRates3 : Fin 3 → ℝ | 0 => 3 | 1 => 2 | 2 => 1

/-- Under double resonance `r 0 = r 1 = 2`, `batemanPoly` at `(1, 1)` equals `Polynomial.X`,
saturating `natDegree_batemanPoly_le` (`1 = 2 - 1`) and giving the secular `t * exp (-2 * t)` term.
-/
theorem batemanPoly_doubleDegenerate_one_one :
    batemanPoly chainDigraph3 chainDepth3 chainDepth3_spec
      unitChainWeights3 doubleDegenerateRates3 0 1 1 = Polynomial.X ∧
      (batemanPoly chainDigraph3 chainDepth3 chainDepth3_spec
        unitChainWeights3 doubleDegenerateRates3 0 1 1).natDegree = 1 ∧
      chainDigraph3.ancestorRateMult doubleDegenerateRates3 1 2 = 2 := by
  have h11 := (batemanPoly_chain3_one_of_eq doubleDegenerateRates3 rfl).2.1
  refine ⟨h11, by rw [h11, Polynomial.natDegree_X], ?_⟩
  classical
  rw [ancestorRateMult_def, show (chainDigraph3.ancestors 1).filter
      (fun v ↦ doubleDegenerateRates3 v = 2) = {0, 1} by
    ext v; rw [Finset.mem_filter, mem_ancestors_iff]; fin_cases v
    · simp only [doubleDegenerateRates3, Finset.mem_insert, Finset.mem_singleton, Fin.isValue,
        and_true]
      exact ⟨fun _ ↦ Or.inl rfl,
        fun _ ↦ Relation.ReflTransGen.single (by decide : chainDigraph3.Adj 0 1)⟩
    · simp only [doubleDegenerateRates3, Finset.mem_insert, Finset.mem_singleton, Fin.isValue,
        and_true]
      exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ Relation.ReflTransGen.refl⟩
    · simp [doubleDegenerateRates3], Finset.card_pair (by decide)]

/-- Under triple resonance `r 0 = r 1 = r 2 = 2`, `batemanPoly` at `(2, 2)` equals
`Polynomial.C (1 / 2) * Polynomial.X ^ 2`, saturating `natDegree_batemanPoly_le` (`2 = 3 - 1`) and
producing the quadratic secular `(t ^ 2 / 2) * exp (-2 * t)` term. -/
theorem batemanPoly_tripleDegenerate_two_two :
    batemanPoly chainDigraph3 chainDepth3 chainDepth3_spec
      unitChainWeights3 tripleDegenerateRates3 0 2 2 =
      Polynomial.C (1 / 2) * Polynomial.X ^ 2 ∧
      (batemanPoly chainDigraph3 chainDepth3 chainDepth3_spec
        unitChainWeights3 tripleDegenerateRates3 0 2 2).natDegree = 2 ∧
      chainDigraph3.ancestorRateMult tripleDegenerateRates3 2 2 = 3 := by
  obtain ⟨h10, h11, h12⟩ := batemanPoly_chain3_one_of_eq tripleDegenerateRates3 rfl
  have h22 : batemanPoly chainDigraph3 chainDepth3 chainDepth3_spec
      unitChainWeights3 tripleDegenerateRates3 0 2 2 =
      Polynomial.C (1 / 2) * Polynomial.X ^ 2 := by
    rw [batemanPoly_ne_source _ _ _ _ _ (by decide : (2 : Fin 3) ≠ 0) 2,
      filter_chainDigraph3_two, Finset.sum_singleton]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add, Fin.sum_univ_three]
    rw [h10, h11, h12]; simp [tripleDegenerateRates3, unitChainWeights3, resonantPoly_X]
  refine ⟨h22, by rw [h22, Polynomial.natDegree_C_mul_X_pow 2 (1 / 2) (by norm_num)], ?_⟩
  classical
  rw [ancestorRateMult_def, show (chainDigraph3.ancestors 2).filter
      (fun v ↦ tripleDegenerateRates3 v = 2) = Finset.univ by
    ext v; rw [Finset.mem_filter, mem_ancestors_iff]; fin_cases v
    · simp only [tripleDegenerateRates3, Finset.mem_univ, iff_true, and_true]
      exact (Relation.ReflTransGen.single (by decide : chainDigraph3.Adj 0 1)).tail
        (by decide : chainDigraph3.Adj 1 2)
    · simp only [tripleDegenerateRates3, Finset.mem_univ, iff_true, and_true]
      exact Relation.ReflTransGen.single (by decide : chainDigraph3.Adj 1 2)
    · simp only [tripleDegenerateRates3, Finset.mem_univ, iff_true, and_true]
      exact Relation.ReflTransGen.refl, Finset.card_fin]

private lemma hasDerivAt_eq_of_eq {f : ℝ → ℝ} {a b t : ℝ}
    (h : HasDerivAt f a t) (hab : a = b) : HasDerivAt f b t := hab ▸ h

/-- Explicit closed-form master-equation trajectory on `Fin 3` with double exit-rate degeneracy
`r 0 = r 1 = 2` and `r 2 = 5`, exhibiting `t * Real.exp (-2 * t)` at state `1` and
`(t / 3 - 1 / 9) * Real.exp (-2 * t) + (1 / 9) * Real.exp (-5 * t)` at state `2`. -/
theorem doubleDegenerate_masterEq_sol (t : ℝ) :
    let P : Fin 3 → ℝ → ℝ
      | 0, tau => Real.exp (-2 * tau)
      | 1, tau => tau * Real.exp (-2 * tau)
      | 2, tau => (tau / 3 - 1 / 9) * Real.exp (-2 * tau) + (1 / 9) * Real.exp (-5 * tau)
    P 1 t = ∑ v ∈ chainDigraph3.ancestors 1,
      (batemanPoly chainDigraph3 chainDepth3 chainDepth3_spec
        unitChainWeights3 doubleDegenerateRates3 0 1 v).eval t *
        Real.exp (-doubleDegenerateRates3 v * t) ∧
    P 2 t = ∑ v ∈ chainDigraph3.ancestors 2,
      (batemanPoly chainDigraph3 chainDepth3 chainDepth3_spec
        unitChainWeights3 doubleDegenerateRates3 0 2 v).eval t *
        Real.exp (-doubleDegenerateRates3 v * t) := by
  intro P
  refine chainDigraph3_masterEq_sol doubleDegenerateRates3 P (by simp [P]) (by simp [P])
    (by simp [P])
    (fun tau ↦ hasDerivAt_eq_of_eq (hasDerivAt_exp_mul (-2) tau)
      (by simp [P, doubleDegenerateRates3]))
    (fun tau ↦ hasDerivAt_eq_of_eq (hasDerivAt_tau_exp_neg2 tau)
      (by simp only [P, doubleDegenerateRates3]; ring))
    (fun tau ↦ hasDerivAt_eq_of_eq
      ((by simpa using ((hasDerivAt_id tau).div_const (3 : ℝ)).sub_const (1 / 9 : ℝ) :
          HasDerivAt (fun s : ℝ ↦ s / 3 - 1 / 9) (1 / 3 : ℝ) tau).mul
        (hasDerivAt_exp_mul (-2) tau) |>.add ((hasDerivAt_exp_mul (-5) tau).const_mul (1 / 9 : ℝ)))
      (by simp only [P, doubleDegenerateRates3]; ring)) t

/-- Explicit closed-form master-equation trajectory on `Fin 3` with triple exit-rate degeneracy
`r 0 = r 1 = r 2 = 2`, exhibiting `t * Real.exp (-2 * t)` at state `1` and
`(t ^ 2 / 2) * Real.exp (-2 * t)` at state `2`. -/
theorem tripleDegenerate_masterEq_sol (t : ℝ) :
    let P : Fin 3 → ℝ → ℝ
      | 0, tau => Real.exp (-2 * tau)
      | 1, tau => tau * Real.exp (-2 * tau)
      | 2, tau => (tau ^ 2 / 2) * Real.exp (-2 * tau)
    P 1 t = ∑ v ∈ chainDigraph3.ancestors 1,
      (batemanPoly chainDigraph3 chainDepth3 chainDepth3_spec
        unitChainWeights3 tripleDegenerateRates3 0 1 v).eval t *
        Real.exp (-tripleDegenerateRates3 v * t) ∧
    P 2 t = ∑ v ∈ chainDigraph3.ancestors 2,
      (batemanPoly chainDigraph3 chainDepth3 chainDepth3_spec
        unitChainWeights3 tripleDegenerateRates3 0 2 v).eval t *
        Real.exp (-tripleDegenerateRates3 v * t) := by
  intro P
  refine chainDigraph3_masterEq_sol tripleDegenerateRates3 P (by simp [P]) (by simp [P])
    (by simp [P])
    (fun tau ↦ hasDerivAt_eq_of_eq (hasDerivAt_exp_mul (-2) tau)
      (by simp [P, tripleDegenerateRates3]))
    (fun tau ↦ hasDerivAt_eq_of_eq (hasDerivAt_tau_exp_neg2 tau)
      (by simp only [P, tripleDegenerateRates3]; ring))
    (fun tau ↦ hasDerivAt_eq_of_eq
      ((by simpa using (hasDerivAt_pow 2 tau).div_const (2 : ℝ) :
          HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) tau tau).mul (hasDerivAt_exp_mul (-2) tau))
      (by simp only [P, tripleDegenerateRates3]; ring)) t

/-- Explicit classical Bateman exponential trajectory on `Fin 3` with distinct exit rates
`r 0 = 3, r 1 = 2, r 2 = 1`, where all `batemanPoly` multipliers have degree `0`. -/
theorem distinctRates_masterEq_sol (t : ℝ) :
    let P : Fin 3 → ℝ → ℝ
      | 0, tau => Real.exp (-3 * tau)
      | 1, tau => Real.exp (-2 * tau) - Real.exp (-3 * tau)
      | 2, tau =>
          (1 / 2) * Real.exp (-1 * tau) - Real.exp (-2 * tau) + (1 / 2) * Real.exp (-3 * tau)
    P 1 t = ∑ v ∈ chainDigraph3.ancestors 1,
      (batemanPoly chainDigraph3 chainDepth3 chainDepth3_spec
        unitChainWeights3 distinctRates3 0 1 v).eval t *
        Real.exp (-distinctRates3 v * t) ∧
    P 2 t = ∑ v ∈ chainDigraph3.ancestors 2,
      (batemanPoly chainDigraph3 chainDepth3 chainDepth3_spec
        unitChainWeights3 distinctRates3 0 2 v).eval t *
        Real.exp (-distinctRates3 v * t) := by
  intro P
  refine chainDigraph3_masterEq_sol distinctRates3 P (by simp [P]) (by simp [P])
    (by simp [P]; norm_num)
    (fun tau ↦ hasDerivAt_eq_of_eq (hasDerivAt_exp_mul (-3) tau) (by simp [P, distinctRates3]))
    (fun tau ↦ hasDerivAt_eq_of_eq ((hasDerivAt_exp_mul (-2) tau).sub (hasDerivAt_exp_mul (-3) tau))
      (by simp only [P, distinctRates3]; ring))
    (fun tau ↦ hasDerivAt_eq_of_eq (((hasDerivAt_exp_mul (-1) tau).const_mul (1 / 2 : ℝ)).sub
        (hasDerivAt_exp_mul (-2) tau) |>.add ((hasDerivAt_exp_mul (-3) tau).const_mul (1 / 2 : ℝ)))
      (by simp only [P, distinctRates3]; ring)) t
end Witnesses
end Digraph
