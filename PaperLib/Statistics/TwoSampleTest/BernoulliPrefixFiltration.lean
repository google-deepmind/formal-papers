module

public import PaperLib.Statistics.TwoSampleTest.CoupledBernoulliPerm
public import Mathlib.Probability.Process.Filtration

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ConditionalExpectation

/-!
# Centered Bernoulli Indicators, Multilinear Moments, and Prefix Filtration

Martingale-filtration and multilinear moment toolkit on the finite homogeneous product Bernoulli
space `bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩`:
1. **Centered Bernoulli indicators and single-coordinate integration**: centered indicator
   `bernoulliCentered p x = 1_{x = true} - p`, quadratic identity, unit bound, and vanishing /
   variance factorization for integrals against coordinate-update-invariant functions.
2. **Multilinear orthogonality and quadratic/quartic moments**: pair, off-diagonal triple, and
   off-diagonal quadruple expectations; `bernoulliTrueFinset` deviation and variance; linear,
   matrix-vector, and quartic bounds; and mean, linear-quadratic orthogonality, and exact second
   moment of hollow symmetric quadratic forms.
3. **Prefix projection filtration and conditional expectations**: coordinate truncation
   `bernoulliPrefixProj`, canonical prefix filtration `bernoulliPrefixFiltration N`, prefix strong
   measurability, coordinate independence, and conditional expectation / variance pull-out laws.

## Main declarations (in `ProbabilityTheory`)

- `bernoulliCentered`, `bernoulliCentered_sq_eq`, `abs_bernoulliCentered_le_one`,
  `integral_bernoulliCentered_mul`, `integral_bernoulliCentered_sq_mul`.
- `integral_bernoulliCentered_pair`, `integral_bernoulliCentered_triple_of_ne`,
  `integral_bernoulliCentered_quadruple_offDiag`,
  `sum_bernoulliCentered_eq_card_bernoulliTrueFinset_sub`,
  `integral_sum_mul_bernoulliCentered_sq`, `integral_bernoulliTrueFinset_card_sub_sq`,
  `integral_sum_sq_mulVec_bernoulliCentered`, `integral_sum_mul_bernoulliCentered_pow_four_eq`,
  `integral_sum_mul_bernoulliCentered_pow_four_le`, `integral_quadratic_bernoulliCentered_eq_zero`,
  `integral_linear_mul_quadratic_bernoulliCentered_eq_zero`,
  `integral_quadratic_bernoulliCentered_sq`.
- `bernoulliPrefixProj`, `bernoulliPrefixFiltration`,
  `stronglyMeasurable_bernoulliPrefixFiltration_of_prefix`,
  `indep_comap_eval_bernoulliPrefixFiltration_of_le`, `condExp_bernoulliPrefixFiltration_mul`,
  `condExp_bernoulliPrefixFiltration_mul_centered_eq_zero`,
  `condExp_bernoulliPrefixFiltration_mul_centered_sq`.

## References

* Zexi Cai, Wenbo Fei, Doudou Zhou, *MATES: Multi-view Aggregated Two-Sample Test*,
  arXiv:2412.16684 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Finset Matrix NNReal

namespace ProbabilityTheory

/-! ### 1. Centered Bernoulli Indicators and Single-Coordinate Integration -/

section CenteredBernoulli

/-- Centered Bernoulli indicator `(if x = true then 1 else 0) - p` of mean `0` under `Ber(p)`. -/
def bernoulliCentered (p : ℝ) (x : Bool) : ℝ :=
  (if x = true then 1 else 0) - p

/-- Definitional unfolding of `bernoulliCentered`. -/
theorem bernoulliCentered_def :
    bernoulliCentered = fun (p : ℝ) (x : Bool) ↦ (if x = true then 1 else 0) - p := by rfl

/-- Pointwise evaluation of `bernoulliCentered`. -/
theorem bernoulliCentered_apply (p : ℝ) (x : Bool) :
    bernoulliCentered p x = (if x = true then 1 else 0) - p := by rfl

/-- Evaluation of `bernoulliCentered` at `true`. -/
@[simp, grind =]
theorem bernoulliCentered_true (p : ℝ) : bernoulliCentered p true = 1 - p := by
  simp [bernoulliCentered]

/-- Evaluation of `bernoulliCentered` at `false`. -/
@[simp, grind =]
theorem bernoulliCentered_false (p : ℝ) : bernoulliCentered p false = -p := by
  simp [bernoulliCentered]

/-- For `p ∈ [0, 1]`, the centered Bernoulli indicator satisfies `|bernoulliCentered p x| ≤ 1`. -/
theorem abs_bernoulliCentered_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Bool) :
    |bernoulliCentered p x| ≤ 1 := by
  cases x
  · rw [bernoulliCentered_false, abs_neg, abs_of_nonneg hp0]; exact hp1
  · rw [bernoulliCentered_true, abs_of_nonneg (sub_nonneg.mpr hp1)]; linarith

/-- Quadratic relation `(bernoulliCentered p x) ^ 2 = (1 - 2 * p) * bernoulliCentered p x +
p * (1 - p)` satisfied by centered Boolean indicators. -/
theorem bernoulliCentered_sq_eq (p : ℝ) (x : Bool) :
    (bernoulliCentered p x) ^ 2 = (1 - 2 * p) * bernoulliCentered p x + p * (1 - p) := by
  cases x <;> simp only [bernoulliCentered_false, bernoulliCentered_true] <;> ring

private lemma bernoulliProdWeight_update_split {N : ℕ} (p : ℝ) (j : Fin N)
    (b : Fin N → Bool) (x : Bool) :
    bernoulliProdWeight N p (Function.update b j x) =
      (if x = true then p else 1 - p) *
        ∏ u ∈ Finset.univ.erase j, if b u = true then p else 1 - p := by
  rw [bernoulliProdWeight_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun u hu ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hu).1]

private lemma sum_bernoulliProdWeight_mul_pair {N : ℕ} (p : ℝ) (j : Fin N)
    (g : (Fin N → Bool) → ℝ) :
    ∑ b : Fin N → Bool, bernoulliProdWeight N p b * g b =
      ∑ b ∈ Finset.univ.filter (fun b : Fin N → Bool ↦ b j = false),
        (∏ u ∈ Finset.univ.erase j, if b u = true then p else 1 - p) *
          ((1 - p) * g b + p * g (Function.update b j true)) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin N → Bool ↦ b j = false)
    (fun b ↦ bernoulliProdWeight N p b * g b)]
  have hbij :
      ∑ b ∈ Finset.univ.filter (fun b : Fin N → Bool ↦ ¬b j = false),
          bernoulliProdWeight N p b * g b =
        ∑ b ∈ Finset.univ.filter (fun b : Fin N → Bool ↦ b j = false),
          bernoulliProdWeight N p (Function.update b j true) * g (Function.update b j true) := by
    symm
    refine Finset.sum_bij (fun b _ ↦ Function.update b j true) (fun _ _ ↦ by simp) ?_ ?_
      (fun _ _ ↦ rfl)
    · intro b₁ hb₁ b₂ hb₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
      ext u; by_cases huj : u = j
      · subst huj; rw [hb₁, hb₂]
      · simpa [Function.update_of_ne huj] using congrFun heq u
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false] at hb
      refine ⟨Function.update b j false, by simp, ?_⟩
      ext u; by_cases huj : u = j <;> simp [huj, hb, Function.update_of_ne]
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb0 : b j = false := (Finset.mem_filter.mp hb).2
  have hupd0 : Function.update b j false = b := Function.update_eq_self_iff.mpr hb0.symm
  have hw0 : bernoulliProdWeight N p b =
      (1 - p) * ∏ u ∈ Finset.univ.erase j, if b u = true then p else 1 - p := by
    simpa [hupd0] using bernoulliProdWeight_update_split p j b false
  have hw1 : bernoulliProdWeight N p (Function.update b j true) =
      p * ∏ u ∈ Finset.univ.erase j, if b u = true then p else 1 - p := by
    simpa using bernoulliProdWeight_update_split p j b true
  rw [hw0, hw1]; ring

private lemma integral_eval_mul_of_update_eq {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (j : Fin N) (h : Bool → ℝ) {f : (Fin N → Bool) → ℝ}
    (hf : ∀ b x, f (Function.update b j x) = f b) :
    ∫ b, h (b j) * f b ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ =
      (p * h true + (1 - p) * h false) *
        ∫ b, f b ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ := by
  rw [integral_bernoulliHomMeasure hp0 hp1, integral_bernoulliHomMeasure hp0 hp1,
    sum_bernoulliProdWeight_mul_pair p j (fun b ↦ h (b j) * f b),
    sum_bernoulliProdWeight_mul_pair p j f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [(Finset.mem_filter.mp hb).2, Function.update_self, hf b true]; ring

/-- Single-coordinate centering orthogonality: if `f` is invariant under changing coordinate `j`,
then `∫ b, bernoulliCentered p (b j) * f b ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ = 0`. -/
theorem integral_bernoulliCentered_mul {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (j : Fin N) {f : (Fin N → Bool) → ℝ}
    (hf : ∀ b x, f (Function.update b j x) = f b) :
    ∫ b, bernoulliCentered p (b j) * f b ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ = 0 := by
  rw [integral_eval_mul_of_update_eq hp0 hp1 j (bernoulliCentered p) hf]
  have hzero : p * bernoulliCentered p true + (1 - p) * bernoulliCentered p false = 0 := by
    simp only [bernoulliCentered_true, bernoulliCentered_false]; ring
  rw [hzero, zero_mul]

/-- Single-coordinate conditional variance factorization: if `f` is invariant under changing
coordinate `j`, then `∫ b, (bernoulliCentered p (b j)) ^ 2 * f b` equals
`p * (1 - p) * ∫ b, f b`. -/
theorem integral_bernoulliCentered_sq_mul {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (j : Fin N) {f : (Fin N → Bool) → ℝ}
    (hf : ∀ b x, f (Function.update b j x) = f b) :
    ∫ b, (bernoulliCentered p (b j)) ^ 2 * f b ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ =
      p * (1 - p) * ∫ b, f b ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ := by
  rw [integral_eval_mul_of_update_eq hp0 hp1 j (fun x ↦ (bernoulliCentered p x) ^ 2) hf]
  simp only [bernoulliCentered_true, bernoulliCentered_false]; congr 1; ring

private lemma integral_bernoulliCentered_pow_four_mul {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (j : Fin N) {f : (Fin N → Bool) → ℝ}
    (hf : ∀ b x, f (Function.update b j x) = f b) :
    ∫ b, (bernoulliCentered p (b j)) ^ 4 * f b ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ =
      p * (1 - p) * (1 - 3 * p * (1 - p)) *
        ∫ b, f b ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ := by
  rw [integral_eval_mul_of_update_eq hp0 hp1 j (fun x ↦ (bernoulliCentered p x) ^ 4) hf]
  simp only [bernoulliCentered_true, bernoulliCentered_false]; congr 1; ring

end CenteredBernoulli

/-! ### 2. Multilinear Orthogonality and Moments -/

section MultilinearMoments

/-- Pair covariance of centered Bernoulli coordinates under
`bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩`. -/
theorem integral_bernoulliCentered_pair {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i j : Fin N) :
    ∫ b, bernoulliCentered p (b i) * bernoulliCentered p (b j)
        ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ =
      if i = j then p * (1 - p) else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    rw [show (fun b : Fin N → Bool ↦ bernoulliCentered p (b i) * bernoulliCentered p (b i)) =
        fun b ↦ (bernoulliCentered p (b i)) ^ 2 * 1 by ext b; ring,
      integral_bernoulliCentered_sq_mul hp0 hp1 i (fun _ _ ↦ rfl)]
    simp [integral_const]
  · simp only [hij, ↓reduceIte]
    exact integral_bernoulliCentered_mul hp0 hp1 i fun b x ↦ by
      rw [Function.update_of_ne (Ne.symm hij)]

/-- Vanishing of the triple moment of centered Bernoulli coordinates whenever not all three
indices are equal. -/
theorem integral_bernoulliCentered_triple_of_ne {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {i j k : Fin N} (h : i ≠ j ∨ i ≠ k ∨ j ≠ k) :
    ∫ b, bernoulliCentered p (b i) * bernoulliCentered p (b j) * bernoulliCentered p (b k)
        ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ = 0 := by
  have hfirst {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) :
      ∫ ω, bernoulliCentered p (ω a) * bernoulliCentered p (ω b) * bernoulliCentered p (ω c)
          ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ = 0 := by
    rw [show (fun ω : Fin N → Bool ↦
        bernoulliCentered p (ω a) * bernoulliCentered p (ω b) * bernoulliCentered p (ω c)) =
        fun ω ↦ bernoulliCentered p (ω a) * (bernoulliCentered p (ω b) * bernoulliCentered p (ω c))
        by ext ω; ring]
    exact integral_bernoulliCentered_mul hp0 hp1 a fun ω x ↦ by
      rw [Function.update_of_ne hab.symm, Function.update_of_ne hac.symm]
  by_cases hi : i ≠ j ∧ i ≠ k
  · exact hfirst hi.1 hi.2
  · by_cases hj : j ≠ i ∧ j ≠ k
    · convert hfirst hj.1 hj.2 using 2; ext ω; ring
    · have hk : k ≠ i ∧ k ≠ j := by
        rcases h with h1 | h1 | h1 <;> constructor <;> intro heq <;> simp_all
      convert hfirst hk.1 hk.2 using 2; ext ω; ring

private lemma integral_bernoulliCentered_sq_pair {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {u v : Fin N} (huv : u ≠ v) :
    ∫ b, (bernoulliCentered p (b u)) ^ 2 * (bernoulliCentered p (b v)) ^ 2
        ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ = (p * (1 - p)) ^ 2 := by
  rw [show (fun b : Fin N → Bool ↦
      (bernoulliCentered p (b u)) ^ 2 * (bernoulliCentered p (b v)) ^ 2) =
      fun b ↦ (bernoulliCentered p (b u)) ^ 2 * ((bernoulliCentered p (b v)) ^ 2 * 1) by
      ext b; ring,
    integral_bernoulliCentered_sq_mul hp0 hp1 u fun b x ↦ by rw [Function.update_of_ne huv.symm],
    integral_bernoulliCentered_sq_mul hp0 hp1 v fun _ _ ↦ rfl]
  simp [integral_const]; ring

private lemma integral_bernoulliCentered_quadruple {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (u v r l : Fin N) :
    ∫ b, bernoulliCentered p (b u) * bernoulliCentered p (b v) *
        bernoulliCentered p (b r) * bernoulliCentered p (b l)
        ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ =
      if u = v ∧ v = r ∧ r = l then p * (1 - p) * (1 - 3 * p * (1 - p))
      else if (u = v ∧ r = l ∧ u ≠ r) ∨ (u = r ∧ v = l ∧ u ≠ v) ∨
          (u = l ∧ v = r ∧ u ≠ v) then (p * (1 - p)) ^ 2
      else 0 := by
  have hfirst {a b c d : Fin N} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
      ∫ ω, bernoulliCentered p (ω a) * bernoulliCentered p (ω b) *
          bernoulliCentered p (ω c) * bernoulliCentered p (ω d)
          ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ = 0 := by
    rw [show (fun ω : Fin N → Bool ↦ bernoulliCentered p (ω a) * bernoulliCentered p (ω b) *
        bernoulliCentered p (ω c) * bernoulliCentered p (ω d)) = fun ω ↦ bernoulliCentered p (ω a)
        * (bernoulliCentered p (ω b) * bernoulliCentered p (ω c) * bernoulliCentered p (ω d)) by
        ext ω; ring]
    exact integral_bernoulliCentered_mul hp0 hp1 a fun ω x ↦ by
      rw [Function.update_of_ne hab.symm, Function.update_of_ne hac.symm,
        Function.update_of_ne had.symm]
  by_cases h0 : u = v ∧ v = r ∧ r = l
  · rcases h0 with ⟨rfl, rfl, rfl⟩; simp only [and_self, ↓reduceIte]
    rw [show (fun b : Fin N → Bool ↦ bernoulliCentered p (b u) * bernoulliCentered p (b u) *
        bernoulliCentered p (b u) * bernoulliCentered p (b u)) =
        fun b ↦ (bernoulliCentered p (b u)) ^ 4 * 1 by ext b; ring,
      integral_bernoulliCentered_pow_four_mul hp0 hp1 u fun _ _ ↦ rfl]; simp [integral_const]
  · by_cases h2 : (u = v ∧ r = l ∧ u ≠ r) ∨ (u = r ∧ v = l ∧ u ≠ v) ∨
        (u = l ∧ v = r ∧ u ≠ v)
    · simp only [h0, ↓reduceIte, h2]
      rcases h2 with ⟨rfl, rfl, hne⟩ | ⟨rfl, rfl, hne⟩ | ⟨rfl, rfl, hne⟩ <;>
        · convert integral_bernoulliCentered_sq_pair hp0 hp1 hne using 2; ext b; ring
    · simp only [h0, ↓reduceIte, h2]
      have hiso : (u ≠ v ∧ u ≠ r ∧ u ≠ l) ∨ (v ≠ u ∧ v ≠ r ∧ v ≠ l) ∨
          (r ≠ u ∧ r ≠ v ∧ r ≠ l) ∨ (l ≠ u ∧ l ≠ v ∧ l ≠ r) := by
        by_cases huv : u = v
        · by_cases hur : u = r
          · by_cases hul : u = l
            · exact absurd ⟨huv, huv.symm.trans hur, hur.symm.trans hul⟩ h0
            · exact Or.inr (Or.inr (Or.inr ⟨Ne.symm hul, huv ▸ Ne.symm hul, hur ▸ Ne.symm hul⟩))
          · by_cases hrl : r = l
            · exact absurd (Or.inl ⟨huv, hrl, hur⟩) h2
            · exact Or.inr (Or.inr (Or.inl ⟨Ne.symm hur, huv ▸ Ne.symm hur, hrl⟩))
        · by_cases hur : u = r
          · by_cases hvl : v = l
            · exact absurd (Or.inr (Or.inl ⟨hur, hvl, huv⟩)) h2
            · exact Or.inr (Or.inl ⟨Ne.symm huv, hur ▸ Ne.symm huv, hvl⟩)
          · by_cases hul : u = l
            · by_cases hvr : v = r
              · exact absurd (Or.inr (Or.inr ⟨hul, hvr, huv⟩)) h2
              · exact Or.inr (Or.inl ⟨Ne.symm huv, hvr, hul ▸ Ne.symm huv⟩)
            · exact Or.inl ⟨huv, hur, hul⟩
      rcases hiso with ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩
      · exact hfirst h1 h2' h3
      · convert hfirst h1 h2' h3 using 2; ext b; ring
      · convert hfirst h1 h2' h3 using 2; ext b; ring
      · convert hfirst h1 h2' h3 using 2; ext b; ring

/-- Off-diagonal quadruple moment of centered Bernoulli coordinates when `i ≠ j` and `r ≠ l`. -/
theorem integral_bernoulliCentered_quadruple_offDiag {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {i j r l : Fin N} (hij : i ≠ j) (hrl : r ≠ l) :
    ∫ b, bernoulliCentered p (b i) * bernoulliCentered p (b j) *
        bernoulliCentered p (b r) * bernoulliCentered p (b l)
        ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ =
      if (i = r ∧ j = l) ∨ (i = l ∧ j = r) then (p * (1 - p)) ^ 2 else 0 := by
  rw [integral_bernoulliCentered_quadruple hp0 hp1 i j r l]
  simp only [↓reduceIte, hij, hrl, eq_true hij, and_true, false_and, false_or]

/-- Sum of centered Bernoulli indicators equals `#(bernoulliTrueFinset b) - N * p`. -/
theorem sum_bernoulliCentered_eq_card_bernoulliTrueFinset_sub {N : ℕ} (p : ℝ)
    (b : Fin N → Bool) :
    (∑ u : Fin N, bernoulliCentered p (b u)) = (#(bernoulliTrueFinset b) : ℝ) - (N : ℝ) * p := by
  simp only [bernoulliCentered_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  congr 1; rw [bernoulliTrueFinset_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_; cases b u <;> simp

/-- Exact second moment of a weighted linear sum of centered Bernoulli indicators. -/
theorem integral_sum_mul_bernoulliCentered_sq {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a : Fin N → ℝ) :
    ∫ b, (∑ u : Fin N, a u * bernoulliCentered p (b u)) ^ 2
        ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ =
      p * (1 - p) * ∑ u : Fin N, (a u) ^ 2 := by
  have hexp (b : Fin N → Bool) : (∑ u : Fin N, a u * bernoulliCentered p (b u)) ^ 2 =
      ∑ u : Fin N, ∑ v : Fin N,
        (a u * a v) * (bernoulliCentered p (b u) * bernoulliCentered p (b v)) := by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
  simp_rw [hexp]; rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  have hinner (u : Fin N) :
      (∫ b, ∑ v : Fin N, (a u * a v) * (bernoulliCentered p (b u) * bernoulliCentered p (b v))
          ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩) = p * (1 - p) * (a u) ^ 2 := by
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    have hterm (v : Fin N) :
        (∫ b, (a u * a v) * (bernoulliCentered p (b u) * bernoulliCentered p (b v))
            ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩) =
          if u = v then p * (1 - p) * (a u) ^ 2 else 0 := by
      rw [integral_const_mul, integral_bernoulliCentered_pair hp0 hp1 u v]
      split_ifs with huv
      · subst huv; ring
      · simp
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_congr rfl fun u _ ↦ hinner u, ← Finset.mul_sum]

/-- Exact binomial variance `∫ b, (#(bernoulliTrueFinset b) - N * p) ^ 2 = N * p * (1 - p)`. -/
theorem integral_bernoulliTrueFinset_card_sub_sq (N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ b, ((#(bernoulliTrueFinset b) : ℝ) - (N : ℝ) * p) ^ 2
        ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ = (N : ℝ) * p * (1 - p) := by
  rw [show (fun b : Fin N → Bool ↦ ((#(bernoulliTrueFinset b) : ℝ) - (N : ℝ) * p) ^ 2) =
      fun b ↦ (∑ u : Fin N, (1 : ℝ) * bernoulliCentered p (b u)) ^ 2 by
      ext b; simp only [one_mul, sum_bernoulliCentered_eq_card_bernoulliTrueFinset_sub],
    integral_sum_mul_bernoulliCentered_sq hp0 hp1 (fun _ ↦ 1)]
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- Second moment of the Euclidean squared norm of `W *ᵥ (fun j ↦ bernoulliCentered p (b j))`. -/
theorem integral_sum_sq_mulVec_bernoulliCentered {ι : Type*} [Fintype ι] {N : ℕ}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (W : Matrix ι (Fin N) ℝ) :
    ∫ b, ∑ i : ι, (W *ᵥ (fun j ↦ bernoulliCentered p (b j))) i ^ 2
        ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ =
      p * (1 - p) * ∑ i : ι, ∑ j : Fin N, (W i j) ^ 2 := by
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  have hrow (i : ι) :
      (∫ b, (W *ᵥ (fun j ↦ bernoulliCentered p (b j))) i ^ 2
          ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩) =
        p * (1 - p) * ∑ j : Fin N, (W i j) ^ 2 := by
    rw [show (fun b : Fin N → Bool ↦ (W *ᵥ (fun j ↦ bernoulliCentered p (b j))) i ^ 2) =
        fun b ↦ (∑ j : Fin N, W i j * bernoulliCentered p (b j)) ^ 2 by
        ext b; simp [Matrix.mulVec, dotProduct],
      integral_sum_mul_bernoulliCentered_sq hp0 hp1 (fun j ↦ W i j)]
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i, ← Finset.mul_sum]

/-- Exact fourth-moment identity for a weighted linear sum of centered Bernoulli indicators. -/
theorem integral_sum_mul_bernoulliCentered_pow_four_eq {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (a : Fin N → ℝ) :
    ∫ b, (∑ u : Fin N, a u * bernoulliCentered p (b u)) ^ 4
        ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ =
      p * (1 - p) * (1 - 3 * p * (1 - p)) * (∑ u : Fin N, (a u) ^ 4) +
        3 * (p * (1 - p)) ^ 2 *
          ∑ u : Fin N, ∑ v ∈ Finset.univ.erase u, (a u) ^ 2 * (a v) ^ 2 := by
  have hexp (b : Fin N → Bool) :
      (∑ u : Fin N, a u * bernoulliCentered p (b u)) ^ 4 =
        ∑ u : Fin N, ∑ v : Fin N, ∑ r : Fin N, ∑ l : Fin N, (a u * a v * a r * a l) *
          (bernoulliCentered p (b u) * bernoulliCentered p (b v) *
            bernoulliCentered p (b r) * bernoulliCentered p (b l)) := by
    have h2 : (∑ u : Fin N, a u * bernoulliCentered p (b u)) ^ 2 = ∑ u : Fin N, ∑ v : Fin N,
        (a u * bernoulliCentered p (b u)) * (a v * bernoulliCentered p (b v)) := by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ ↦ Finset.mul_sum _ _ _
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, h2]; simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexp]; rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  simp_rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  let c₁ := p * (1 - p) * (1 - 3 * p * (1 - p))
  let c₂ := (p * (1 - p)) ^ 2
  have hterm (u v r l : Fin N) :
      (∫ b, (a u * a v * a r * a l) * (bernoulliCentered p (b u) * bernoulliCentered p (b v) *
          bernoulliCentered p (b r) * bernoulliCentered p (b l))
          ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩) =
        (if u = v ∧ v = r ∧ r = l then c₁ * (a u) ^ 4 else 0) +
        (if u = v ∧ r = l ∧ u ≠ r then c₂ * ((a u) ^ 2 * (a r) ^ 2) else 0) +
        (if u = r ∧ v = l ∧ u ≠ v then c₂ * ((a u) ^ 2 * (a v) ^ 2) else 0) +
        (if u = l ∧ v = r ∧ u ≠ v then c₂ * ((a u) ^ 2 * (a v) ^ 2) else 0) := by
    rw [integral_const_mul, integral_bernoulliCentered_quadruple hp0 hp1 u v r l]
    by_cases h0 : u = v ∧ v = r ∧ r = l
    · rcases h0 with ⟨rfl, rfl, rfl⟩; simp [c₁]; ring
    · by_cases h1 : u = v ∧ r = l ∧ u ≠ r
      · rcases h1 with ⟨rfl, rfl, hur⟩; simp [hur, c₂]; ring
      · by_cases h2 : u = r ∧ v = l ∧ u ≠ v
        · rcases h2 with ⟨rfl, rfl, huv⟩; simp [huv, Ne.symm huv, c₂]; ring
        · by_cases h3 : u = l ∧ v = r ∧ u ≠ v
          · rcases h3 with ⟨rfl, rfl, huv⟩; simp [huv, Ne.symm huv, c₂]; ring
          · simp [h0, h1, h2, h3]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hoff_sum :
      (∑ u : Fin N, ∑ v : Fin N, if u ≠ v then c₂ * ((a u) ^ 2 * (a v) ^ 2) else 0) =
        c₂ * ∑ u : Fin N, ∑ v ∈ Finset.univ.erase u, (a u) ^ 2 * (a v) ^ 2 := by
    simp_rw [← Finset.sum_filter]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr (by ext v; simp [ne_comm]) fun _ _ ↦ rfl
  have hs0 : (∑ u : Fin N, ∑ v : Fin N, ∑ r : Fin N, ∑ l : Fin N,
      if u = v ∧ v = r ∧ r = l then c₁ * (a u) ^ 4 else 0) = c₁ * ∑ u : Fin N, (a u) ^ 4 := by
    have hin (u : Fin N) : (∑ v : Fin N, ∑ r : Fin N, ∑ l : Fin N,
        if u = v ∧ v = r ∧ r = l then c₁ * (a u) ^ 4 else 0) = c₁ * (a u) ^ 4 := by
      rw [Finset.sum_eq_single u (fun v _ hvu ↦ by simp [hvu.symm]) (by simp),
        Finset.sum_eq_single u (fun r _ hru ↦ by simp [hru.symm]) (by simp)]; simp
    simp_rw [hin, ← Finset.mul_sum]
  have hs1 : (∑ u : Fin N, ∑ v : Fin N, ∑ r : Fin N, ∑ l : Fin N,
      if u = v ∧ r = l ∧ u ≠ r then c₂ * ((a u) ^ 2 * (a r) ^ 2) else 0) =
      c₂ * ∑ u : Fin N, ∑ v ∈ Finset.univ.erase u, (a u) ^ 2 * (a v) ^ 2 := by
    have hin (u : Fin N) : (∑ v : Fin N, ∑ r : Fin N, ∑ l : Fin N,
        if u = v ∧ r = l ∧ u ≠ r then c₂ * ((a u) ^ 2 * (a r) ^ 2) else 0) =
        ∑ r : Fin N, if u ≠ r then c₂ * ((a u) ^ 2 * (a r) ^ 2) else 0 := by
      rw [Finset.sum_eq_single u (fun v _ hvu ↦ by simp [hvu.symm]) (by simp)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; by_cases hur : u = r <;> simp [hur]
    simp_rw [hin]; exact hoff_sum
  have hs2 : (∑ u : Fin N, ∑ v : Fin N, ∑ r : Fin N, ∑ l : Fin N,
      if u = r ∧ v = l ∧ u ≠ v then c₂ * ((a u) ^ 2 * (a v) ^ 2) else 0) =
      c₂ * ∑ u : Fin N, ∑ v ∈ Finset.univ.erase u, (a u) ^ 2 * (a v) ^ 2 := by
    have hin (u v : Fin N) : (∑ r : Fin N, ∑ l : Fin N, if u = r ∧ v = l ∧ u ≠ v then
        c₂ * ((a u) ^ 2 * (a v) ^ 2) else 0) =
        if u ≠ v then c₂ * ((a u) ^ 2 * (a v) ^ 2) else 0 := by
      by_cases huv : u = v
      · simp [huv]
      · rw [Finset.sum_eq_single u (fun r _ hru ↦ by simp [hru.symm]) (by simp)]; simp [huv]
    simp_rw [hin]; exact hoff_sum
  have hs3 : (∑ u : Fin N, ∑ v : Fin N, ∑ r : Fin N, ∑ l : Fin N,
      if u = l ∧ v = r ∧ u ≠ v then c₂ * ((a u) ^ 2 * (a v) ^ 2) else 0) =
      c₂ * ∑ u : Fin N, ∑ v ∈ Finset.univ.erase u, (a u) ^ 2 * (a v) ^ 2 := by
    have hin (u v : Fin N) : (∑ r : Fin N, ∑ l : Fin N, if u = l ∧ v = r ∧ u ≠ v then
        c₂ * ((a u) ^ 2 * (a v) ^ 2) else 0) =
        if u ≠ v then c₂ * ((a u) ^ 2 * (a v) ^ 2) else 0 := by
      by_cases huv : u = v
      · simp [huv]
      · rw [Finset.sum_eq_single v (fun r _ hrv ↦ by simp [hrv.symm]) (by simp)]; simp [huv]
    simp_rw [hin]; exact hoff_sum
  rw [hs0, hs1, hs2, hs3]; dsimp only [c₁, c₂]; ring

/-- Fourth-moment upper bound `p * (1 - p) * (∑ u, a u ^ 2) ^ 2` for a weighted linear sum of
centered Bernoulli indicators. -/
theorem integral_sum_mul_bernoulliCentered_pow_four_le {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (a : Fin N → ℝ) :
    ∫ b, (∑ u : Fin N, a u * bernoulliCentered p (b u)) ^ 4
        ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ ≤
      p * (1 - p) * (∑ u : Fin N, (a u) ^ 2) ^ 2 := by
  rw [integral_sum_mul_bernoulliCentered_pow_four_eq hp0 hp1 a]
  have hp_nn : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
  have h4_le_1 : 4 * (p * (1 - p)) ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * p)]
  have hcoeff1 : p * (1 - p) * (1 - 3 * p * (1 - p)) ≤ p * (1 - p) := by nlinarith
  have hcoeff2 : 3 * (p * (1 - p)) ^ 2 ≤ p * (1 - p) := by nlinarith
  have hdiag_nn : 0 ≤ ∑ u : Fin N, (a u) ^ 4 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hoff_nn : 0 ≤ ∑ u : Fin N, ∑ v ∈ Finset.univ.erase u, (a u) ^ 2 * (a v) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsplit_sq : (∑ u : Fin N, (a u) ^ 4) +
      ∑ u : Fin N, ∑ v ∈ Finset.univ.erase u, (a u) ^ 2 * (a v) ^ 2 =
      (∑ u : Fin N, (a u) ^ 2) ^ 2 := by
    rw [sq, Finset.sum_mul]
    have hrow (u : Fin N) : (a u) ^ 4 + ∑ v ∈ Finset.univ.erase u, (a u) ^ 2 * (a v) ^ 2 =
        (a u) ^ 2 * ∑ v : Fin N, (a v) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]; ring
    simp_rw [← Finset.sum_add_distrib, hrow]
  calc p * (1 - p) * (1 - 3 * p * (1 - p)) * (∑ u : Fin N, (a u) ^ 4) +
        3 * (p * (1 - p)) ^ 2 * ∑ u : Fin N, ∑ v ∈ Finset.univ.erase u, (a u) ^ 2 * (a v) ^ 2
      ≤ p * (1 - p) * (∑ u : Fin N, (a u) ^ 4) +
          p * (1 - p) * ∑ u : Fin N, ∑ v ∈ Finset.univ.erase u, (a u) ^ 2 * (a v) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hcoeff1 hdiag_nn)
          (mul_le_mul_of_nonneg_right hcoeff2 hoff_nn)
    _ = p * (1 - p) * (∑ u : Fin N, (a u) ^ 2) ^ 2 := by rw [← mul_add, hsplit_sq]

/-- Mean-zero property of hollow quadratic forms in centered Bernoulli indicators. -/
theorem integral_quadratic_bernoulliCentered_eq_zero {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : IsHollowMatrix M) :
    ∫ b, ∑ i : Fin N, ∑ j : Fin N, M i j * bernoulliCentered p (b i) * bernoulliCentered p (b j)
        ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ = 0 := by
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [show (fun b : Fin N → Bool ↦ M i j * bernoulliCentered p (b i) * bernoulliCentered p (b j)) =
      fun b ↦ M i j * (bernoulliCentered p (b i) * bernoulliCentered p (b j)) by ext b; ring,
    integral_const_mul, integral_bernoulliCentered_pair hp0 hp1 i j]
  split_ifs with hij
  · subst hij; simp [hM i]
  · simp

/-- Orthogonality between linear forms and hollow quadratic forms in centered Bernoulli
indicators. -/
theorem integral_linear_mul_quadratic_bernoulliCentered_eq_zero {N : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : Fin N → ℝ)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : IsHollowMatrix M) :
    ∫ b, (∑ i : Fin N, a i * bernoulliCentered p (b i)) *
        (∑ j : Fin N, ∑ k : Fin N, M j k * bernoulliCentered p (b j) * bernoulliCentered p (b k))
        ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ = 0 := by
  have hexp (b : Fin N → Bool) :
      (∑ i : Fin N, a i * bernoulliCentered p (b i)) * (∑ j : Fin N, ∑ k : Fin N,
          M j k * bernoulliCentered p (b j) * bernoulliCentered p (b k)) =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (a i * M j k) *
          (bernoulliCentered p (b i) * bernoulliCentered p (b j) * bernoulliCentered p (b k)) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hexp]; rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_const_mul]
  by_cases hjk : j = k
  · subst hjk; simp [hM j]
  · rw [integral_bernoulliCentered_triple_of_ne hp0 hp1 (Or.inr (Or.inr hjk)), mul_zero]

/-- Exact second moment of a hollow symmetric quadratic form in centered Bernoulli indicators. -/
theorem integral_quadratic_bernoulliCentered_sq {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM_symm : M.IsSymm) (hM_hollow : IsHollowMatrix M) :
    ∫ b, (∑ i : Fin N, ∑ j : Fin N,
        M i j * bernoulliCentered p (b i) * bernoulliCentered p (b j)) ^ 2
        ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ =
      2 * (p * (1 - p)) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, (M i j) ^ 2 := by
  have hexp (b : Fin N → Bool) :
      (∑ i : Fin N, ∑ j : Fin N, M i j * bernoulliCentered p (b i) * bernoulliCentered p (b j)) ^ 2
        = ∑ i : Fin N, ∑ j : Fin N, ∑ r : Fin N, ∑ l : Fin N, (M i j * M r l) *
          (bernoulliCentered p (b i) * bernoulliCentered p (b j) *
            bernoulliCentered p (b r) * bernoulliCentered p (b l)) := by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  by_cases hij : i = j
  · subst hij; simp [hM_hollow i]
  · have hinner (r : Fin N) :
        (∫ b, ∑ l : Fin N, (M i j * M r l) * (bernoulliCentered p (b i) *
            bernoulliCentered p (b j) * bernoulliCentered p (b r) * bernoulliCentered p (b l))
            ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩) =
          (if r = i then (p * (1 - p)) ^ 2 * (M i j) ^ 2 else 0) +
            if r = j then (p * (1 - p)) ^ 2 * (M i j) ^ 2 else 0 := by
      rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
      have hterm (l : Fin N) :
          (∫ b, (M i j * M r l) * (bernoulliCentered p (b i) * bernoulliCentered p (b j) *
              bernoulliCentered p (b r) * bernoulliCentered p (b l))
              ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩) =
            (if r = i ∧ l = j then (p * (1 - p)) ^ 2 * (M i j) ^ 2 else 0) +
              if r = j ∧ l = i then (p * (1 - p)) ^ 2 * (M i j) ^ 2 else 0 := by
        by_cases hrl : r = l
        · subst hrl
          simp [hM_hollow r, show ¬(r = i ∧ r = j) from fun h ↦ hij (h.1.symm.trans h.2),
            show ¬(r = j ∧ r = i) from fun h ↦ hij (h.2.symm.trans h.1)]
        · rw [integral_const_mul, integral_bernoulliCentered_quadruple_offDiag hp0 hp1 hij hrl]
          by_cases hmatch : (i = r ∧ j = l) ∨ (i = l ∧ j = r)
          · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp [show ¬(i = j ∧ j = i) from fun h ↦ hij h.1]; ring
            · simp [show ¬(j = i ∧ i = j) from fun h ↦ hij h.2, hM_symm.apply j i]; ring
          · simp [hmatch, show ¬(r = i ∧ l = j) from fun h ↦ hmatch (Or.inl ⟨h.1.symm, h.2.symm⟩),
              show ¬(r = j ∧ l = i) from fun h ↦ hmatch (Or.inr ⟨h.2.symm, h.1.symm⟩)]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1 <;> [by_cases h : r = i <;> simp [h]; by_cases h : r = j <;> simp [h]]
    simp_rw [hinner, Finset.sum_add_distrib]; simp; ring

end MultilinearMoments

/-! ### 3. Prefix Projection Filtration and Conditional Expectations -/

section PrefixFiltration

/-- Coordinate truncation projection keeping coordinates `i` with `i.val < j` and setting all
later coordinates to `false`. -/
def bernoulliPrefixProj (N j : ℕ) (b : Fin N → Bool) : Fin N → Bool :=
  fun i ↦ if i.val < j then b i else false

/-- Function-level definitional unfolding of `bernoulliPrefixProj`. -/
theorem bernoulliPrefixProj_def (N j : ℕ) :
    bernoulliPrefixProj N j = fun b i ↦ if i.val < j then b i else false := by rfl

/-- Pointwise evaluation of `bernoulliPrefixProj`. -/
@[simp, grind =]
theorem bernoulliPrefixProj_apply (N j : ℕ) (b : Fin N → Bool) (i : Fin N) :
    bernoulliPrefixProj N j b i = if i.val < j then b i else false := by rfl

/-- Projecting to prefix length `j` then `k ≤ j` coincides with projecting directly to `k`. -/
theorem bernoulliPrefixProj_idempotent_le {N k j : ℕ} (hkj : k ≤ j) (b : Fin N → Bool) :
    bernoulliPrefixProj N k (bernoulliPrefixProj N j b) = bernoulliPrefixProj N k b := by
  ext i; by_cases hik : i.val < k <;> simp [bernoulliPrefixProj_apply, hik,
    fun h ↦ lt_of_lt_of_le h hkj]

/-- Projecting to prefix length `k ≤ j` and then to `j` coincides with projecting to `k`. -/
theorem bernoulliPrefixProj_comp_of_le {N k j : ℕ} (hkj : k ≤ j) (b : Fin N → Bool) :
    bernoulliPrefixProj N j (bernoulliPrefixProj N k b) = bernoulliPrefixProj N k b := by
  ext i; by_cases hij : i.val < j
  · simp [bernoulliPrefixProj_apply, hij]
  · simp [bernoulliPrefixProj_apply, hij, show ¬(i.val < k) by omega]

/-- For `N ≤ j`, the prefix projection `bernoulliPrefixProj N j` is the identity. -/
theorem bernoulliPrefixProj_of_le {N j : ℕ} (hNj : N ≤ j) (b : Fin N → Bool) :
    bernoulliPrefixProj N j b = b := by
  ext i; simp [bernoulliPrefixProj_apply, lt_of_lt_of_le i.isLt hNj]

/-- Canonical coordinate-prefix filtration on `Fin N → Bool` generated by
`bernoulliPrefixProj N j`. -/
def bernoulliPrefixFiltration (N : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin N → Bool)) where
  seq j := MeasurableSpace.comap (bernoulliPrefixProj N j) inferInstance
  mono' k j hkj := by
    dsimp only
    have hcomp : bernoulliPrefixProj N k = bernoulliPrefixProj N k ∘ bernoulliPrefixProj N j :=
      funext fun b ↦ (bernoulliPrefixProj_idempotent_le hkj b).symm
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
  le' _ := Measurable.of_discrete.comap_le

/-- Characterization of the `j`-th $\sigma$-algebra of `bernoulliPrefixFiltration N`. -/
@[simp, grind =]
theorem bernoulliPrefixFiltration_apply (N j : ℕ) :
    bernoulliPrefixFiltration N j =
      MeasurableSpace.comap (bernoulliPrefixProj N j) inferInstance := by rfl

/-- At time `0`, `bernoulliPrefixFiltration N 0` is the trivial $\sigma$-algebra `⊥`. -/
theorem bernoulliPrefixFiltration_zero (N : ℕ) : bernoulliPrefixFiltration N 0 = ⊥ := by
  have hconst : bernoulliPrefixProj N 0 = fun _ (_ : Fin N) ↦ false := by
    funext b i; simp [bernoulliPrefixProj_apply]
  rw [bernoulliPrefixFiltration_apply, hconst]
  exact MeasurableSpace.comap_const (fun _ : Fin N ↦ false)

/-- For `N ≤ j`, `bernoulliPrefixFiltration N j` equals the full ambient $\sigma$-algebra. -/
theorem bernoulliPrefixFiltration_of_le {N j : ℕ} (hNj : N ≤ j) :
    bernoulliPrefixFiltration N j = (inferInstance : MeasurableSpace (Fin N → Bool)) := by
  have hid : bernoulliPrefixProj N j = id := funext (bernoulliPrefixProj_of_le hNj)
  rw [bernoulliPrefixFiltration_apply, hid, MeasurableSpace.comap_id]

/-- Any function invariant under `bernoulliPrefixProj N j` is strongly measurable with respect
to `bernoulliPrefixFiltration N j`. -/
theorem stronglyMeasurable_bernoulliPrefixFiltration_of_prefix {N j : ℕ}
    {E : Type*} [TopologicalSpace E] {f : (Fin N → Bool) → E}
    (hf : ∀ b, f (bernoulliPrefixProj N j b) = f b) :
    StronglyMeasurable[bernoulliPrefixFiltration N j] f := by
  have hfac : f = f ∘ bernoulliPrefixProj N j := funext fun b ↦ (hf b).symm
  let sf : SimpleFunc (Fin N → Bool) E :=
    ⟨f, fun _ ↦ MeasurableSet.of_discrete, Set.finite_range f⟩
  have hsm : StronglyMeasurable f := ⟨fun _ ↦ sf, fun _ ↦ tendsto_const_nhds⟩
  rw [hfac, bernoulliPrefixFiltration_apply]
  exact hsm.comp_measurable (comap_measurable (bernoulliPrefixProj N j))

/-- Any function on `Fin N → Bool` depending only on coordinates `i.val < j` is strongly
measurable with respect to `bernoulliPrefixFiltration N j`. -/
theorem stronglyMeasurable_bernoulliPrefixFiltration_of_eq_on_lt {N j : ℕ}
    {E : Type*} [TopologicalSpace E] {f : (Fin N → Bool) → E}
    (hf : ∀ b₁ b₂, (∀ i : Fin N, i.val < j → b₁ i = b₂ i) → f b₁ = f b₂) :
    StronglyMeasurable[bernoulliPrefixFiltration N j] f :=
  stronglyMeasurable_bernoulliPrefixFiltration_of_prefix fun b ↦
    hf (bernoulliPrefixProj N j b) b fun i hi ↦ by simp [bernoulliPrefixProj_apply, hi]

/-- For `k ≤ j.val`, coordinate `b j` is independent of `bernoulliPrefixFiltration N k` under
`bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩`. -/
theorem indep_comap_eval_bernoulliPrefixFiltration_of_le {N k : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {j : Fin N} (hkj : k ≤ j.val) :
    Indep (MeasurableSpace.comap (fun b : Fin N → Bool ↦ b j) inferInstance)
      (bernoulliPrefixFiltration N k) (bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩) := by
  let S : Set (Fin N) := {j}
  let T : Set (Fin N) := {i : Fin N | i.val < k}
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]; intro i hiS hiT
    simp only [S, Set.mem_singleton_iff] at hiS
    simp only [T, Set.mem_ofPred_eq] at hiT; subst hiS; omega
  have hind := indep_comap_domRestrict_bernoulliProdMeasure
    (fun _ : Fin N ↦ (⟨p, hp0, hp1⟩ : unitInterval)) hdisj
  rw [← bernoulliHomMeasure_def] at hind
  have hleS : MeasurableSpace.comap (fun b : Fin N → Bool ↦ b j) inferInstance ≤
      MeasurableSpace.comap (fun b : Fin N → Bool ↦ S.domRestrict b) MeasurableSpace.pi := by
    have hcomp : (fun b : Fin N → Bool ↦ b j) =
        (fun r : S → Bool ↦ r ⟨j, Set.mem_singleton j⟩) ∘ (fun b ↦ S.domRestrict b) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
  have hleT : bernoulliPrefixFiltration N k ≤
      MeasurableSpace.comap (fun b : Fin N → Bool ↦ T.domRestrict b) MeasurableSpace.pi := by
    let projT : (T → Bool) → (Fin N → Bool) := fun r i ↦
      if hi : i.val < k then r ⟨i, hi⟩ else false
    have hcomp : bernoulliPrefixProj N k = projT ∘ (fun b ↦ T.domRestrict b) := by
      funext b i; by_cases hi : i.val < k <;> simp [bernoulliPrefixProj_apply, projT, hi]
    rw [bernoulliPrefixFiltration_apply, hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind hleS) hleT

/-- Prefix conditional expectation of `f b * h (b j)` at filtration time `k ≤ j.val` when `f`
is `bernoulliPrefixFiltration N k`-measurable. -/
theorem condExp_bernoulliPrefixFiltration_mul_of_le {N k : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {j : Fin N} (hkj : k ≤ j.val) {f : (Fin N → Bool) → ℝ}
    (hf : StronglyMeasurable[bernoulliPrefixFiltration N k] f) (h : Bool → ℝ) :
    (bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩)[
        fun b ↦ f b * h (b j) | bernoulliPrefixFiltration N k]
      =ᵐ[bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩]
      fun b ↦ (p * h true + (1 - p) * h false) * f b := by
  let m₁ := MeasurableSpace.comap (fun b : Fin N → Bool ↦ b j) inferInstance
  have hle₁ : m₁ ≤ MeasurableSpace.pi :=
    (measurable_pi_apply (X := fun _ : Fin N ↦ Bool) j).comap_le
  have hle₂ : bernoulliPrefixFiltration N k ≤ MeasurableSpace.pi :=
    (bernoulliPrefixFiltration N).le k
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (μ := bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩)
    (g := fun b ↦ h (b j)) hf Integrable.of_finite Integrable.of_finite
  have hsm_h : StronglyMeasurable[m₁] (fun b : Fin N → Bool ↦ h (b j)) :=
    (Measurable.of_discrete (f := h)).stronglyMeasurable.comp_measurable (comap_measurable _)
  have hcond_ind := condExp_indep_eq hle₁ hle₂ hsm_h
    (indep_comap_eval_bernoulliPrefixFiltration_of_le hp0 hp1 hkj)
  have hint_h : ∫ b, h (b j) ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ =
      p * h true + (1 - p) * h false := by
    rw [show (fun b : Fin N → Bool ↦ h (b j)) = fun b ↦ h (b j) * 1 by ext b; simp,
      integral_eval_mul_of_update_eq hp0 hp1 j h fun _ _ ↦ rfl]
    simp [integral_const]
  filter_upwards [hpull, hcond_ind] with b hpb hcb
  change (bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩)[
      f * fun b ↦ h (b j) | bernoulliPrefixFiltration N k] b = _
  rw [hpb, Pi.mul_apply, hcb, hint_h, mul_comm]

/-- Prefix conditional expectation of `f b * h (b j)` given `bernoulliPrefixFiltration N j.val`
when `f` is `bernoulliPrefixFiltration N j.val`-measurable. -/
theorem condExp_bernoulliPrefixFiltration_mul {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (j : Fin N) {f : (Fin N → Bool) → ℝ}
    (hf : StronglyMeasurable[bernoulliPrefixFiltration N j.val] f) (h : Bool → ℝ) :
    (bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩)[
        fun b ↦ f b * h (b j) | bernoulliPrefixFiltration N j.val]
      =ᵐ[bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩]
      fun b ↦ (p * h true + (1 - p) * h false) * f b :=
  condExp_bernoulliPrefixFiltration_mul_of_le hp0 hp1 le_rfl hf h

/-- Martingale difference property: for `f` measurable with respect to
`bernoulliPrefixFiltration N j.val`, the conditional expectation of
`f b * bernoulliCentered p (b j)` given `bernoulliPrefixFiltration N j.val` vanishes a.s. -/
theorem condExp_bernoulliPrefixFiltration_mul_centered_eq_zero {N : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin N) {f : (Fin N → Bool) → ℝ}
    (hf : StronglyMeasurable[bernoulliPrefixFiltration N j.val] f) :
    (bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩)[
        fun b ↦ f b * bernoulliCentered p (b j) | bernoulliPrefixFiltration N j.val]
      =ᵐ[bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩] 0 := by
  have hce := condExp_bernoulliPrefixFiltration_mul hp0 hp1 j hf (bernoulliCentered p)
  filter_upwards [hce] with b hb
  rw [hb, bernoulliCentered_true, bernoulliCentered_false]
  change (p * (1 - p) + (1 - p) * -p) * f b = 0; ring

/-- Conditional variance factorization: for `f` measurable with respect to
`bernoulliPrefixFiltration N j.val`, the conditional expectation of
`f b * (bernoulliCentered p (b j)) ^ 2` given `bernoulliPrefixFiltration N j.val` equals
`p * (1 - p) * f b` almost surely. -/
theorem condExp_bernoulliPrefixFiltration_mul_centered_sq {N : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin N) {f : (Fin N → Bool) → ℝ}
    (hf : StronglyMeasurable[bernoulliPrefixFiltration N j.val] f) :
    (bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩)[
        fun b ↦ f b * (bernoulliCentered p (b j)) ^ 2 | bernoulliPrefixFiltration N j.val]
      =ᵐ[bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩]
      fun b ↦ p * (1 - p) * f b := by
  have hce :=
    condExp_bernoulliPrefixFiltration_mul hp0 hp1 j hf fun x ↦ (bernoulliCentered p x) ^ 2
  filter_upwards [hce] with b hb
  rw [hb, bernoulliCentered_true, bernoulliCentered_false]; ring

end PrefixFiltration

end ProbabilityTheory

end
