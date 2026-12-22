module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.Independence.Tuplewise
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Probability.Moments.Variance

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# $k$-Wise Independent Hash Families, Polynomial Constructions, and Preimage Moments

A $k$-wise independent hash family is a random function $H : \Omega \to (\alpha \to \beta)$ into a
finite codomain $\beta$ whose evaluations $(H(\cdot, x))_{x \in \alpha}$ are $k$-tuplewise
independent (`ProbabilityTheory.IsTuplewiseIndepFun`) and marginally uniform on $\beta$. Evaluating
degree-$< k$ polynomials over a finite field $K$ with uniformly random coefficients produces a
canonical $k$-wise independent family, and postcomposing by any balanced projection $K \to \beta$
preserves $k$-wise independence and uniformity. Identifying $\{0, 1\}^n$ with the Galois field
$\mathbb{F}_{2^n}$ (`GaloisField 2 n`) and projecting onto the first $m \le n$ bits yields the
standard Boolean-cube hash family $H(n, m, k)$ from $\{0, 1\}^n$ to $\{0, 1\}^m$.

For any $k$-wise independent hash family with measurable evaluations on a probability space, target
indicators are $k$-tuplewise independent, the expected size of a preimage in a finite subset $S$ is
$|S| / |\beta|$, and for $2 \le k \le |\alpha|$ the variance of the preimage count is bounded above
by $|S| / |\beta|$.

## Main declarations

- `ProbabilityTheory.IsKWiseIndepHashFamily`, `ProbabilityTheory.isKWiseIndepHashFamily_def`,
  `ProbabilityTheory.isKWiseIndepHashFamily_iff`,
  `ProbabilityTheory.IsKWiseIndepHashFamily.isTuplewiseIndepFun`,
  `ProbabilityTheory.IsKWiseIndepHashFamily.measure_eval_eq_inv_card`,
  `ProbabilityTheory.IsKWiseIndepHashFamily.mono_of_forall_exists_superset`,
  `ProbabilityTheory.IsKWiseIndepHashFamily.mono_of_le_card`:
  definition, unfolding, projections, and downward monotonicity of $k$-wise independent hash
  families.
- `ProbabilityTheory.polyEvalHash`, `ProbabilityTheory.polyEvalHash_bijective`,
  `ProbabilityTheory.polyHashFamily`, `ProbabilityTheory.isKWiseIndepHashFamily_polyHashFamily`:
  polynomial evaluation hash families over finite fields and their $k$-wise independence under
  balanced projections.
- `ProbabilityTheory.boolVecEquivGaloisField`, `ProbabilityTheory.boolKWiseHash`,
  `ProbabilityTheory.isKWiseIndepHashFamily_boolKWiseHash`:
  canonical Boolean-cube $k$-wise independent hash family $H(n, m, k)$ via `GaloisField 2 n`.
- `ProbabilityTheory.IsKWiseIndepHashFamily.isTuplewiseIndepFun_indicator`,
  `ProbabilityTheory.IsKWiseIndepHashFamily.integral_indicator`,
  `ProbabilityTheory.IsKWiseIndepHashFamily.integral_card_preimage`,
  `ProbabilityTheory.IsKWiseIndepHashFamily.variance_card_preimage_le`:
  indicator tuplewise independence and preimage count mean and variance bounds.

## References

* Diptarka Chakraborty, Sourav Chakraborty, Gunjan Kumar, Kuldeep S. Meel, *Approximate Model
  Counting: Is SAT Oracle More Powerful than NP Oracle?*, arXiv:2306.10281 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal Polynomial

namespace ProbabilityTheory

/-! ### $k$-wise independent hash families -/

section Basic

/-- A random function `H : Ω → α → β` into a finite measurable space `β` is a
**$k$-wise independent hash family** under a measure `μ` if the evaluation family
`fun x ω ↦ H ω x` is $k$-tuplewise independent (`ProbabilityTheory.IsTuplewiseIndepFun`) under `μ`
and each marginal `fun ω ↦ H ω x` assigns mass `(Fintype.card β : ℝ≥0∞)⁻¹` to every `y : β`. -/
def IsKWiseIndepHashFamily (k : ℕ) {Ω α β : Type*} [MeasurableSpace Ω] [Fintype β]
    [MeasurableSpace β] (H : Ω → α → β) (μ : Measure Ω := by volume_tac) : Prop :=
  IsTuplewiseIndepFun k (fun x ω ↦ H ω x) μ ∧
    ∀ x : α, ∀ y : β, μ {ω | H ω x = y} = (Fintype.card β : ℝ≥0∞)⁻¹

variable {Ω α β : Type*} [MeasurableSpace Ω] [Fintype β] [MeasurableSpace β]

/-- Definitional expansion of `ProbabilityTheory.IsKWiseIndepHashFamily`. -/
lemma isKWiseIndepHashFamily_def (k : ℕ) (H : Ω → α → β) (μ : Measure Ω) :
    IsKWiseIndepHashFamily k H μ =
      (IsTuplewiseIndepFun k (fun x ω ↦ H ω x) μ ∧
        ∀ x : α, ∀ y : β, μ {ω | H ω x = y} = (Fintype.card β : ℝ≥0∞)⁻¹) := by rfl

/-- Characterization of `ProbabilityTheory.IsKWiseIndepHashFamily` via $k$-tuplewise independence
and uniform single-point marginals. -/
lemma isKWiseIndepHashFamily_iff {k : ℕ} {H : Ω → α → β} {μ : Measure Ω} :
    IsKWiseIndepHashFamily k H μ ↔
      IsTuplewiseIndepFun k (fun x ω ↦ H ω x) μ ∧
        ∀ x : α, ∀ y : β, μ {ω | H ω x = y} = (Fintype.card β : ℝ≥0∞)⁻¹ := by rfl

/-- Extract $k$-tuplewise independence of evaluations from a $k$-wise independent hash family. -/
theorem IsKWiseIndepHashFamily.isTuplewiseIndepFun {k : ℕ} {H : Ω → α → β} {μ : Measure Ω}
    (h : IsKWiseIndepHashFamily k H μ) :
    IsTuplewiseIndepFun k (fun x ω ↦ H ω x) μ := h.1

/-- Extract marginal uniformity `μ {ω | H ω x = y} = (Fintype.card β : ℝ≥0∞)⁻¹` from a $k$-wise
independent hash family. -/
theorem IsKWiseIndepHashFamily.measure_eval_eq_inv_card {k : ℕ} {H : Ω → α → β} {μ : Measure Ω}
    (h : IsKWiseIndepHashFamily k H μ) (x : α) (y : β) :
    μ {ω | H ω x = y} = (Fintype.card β : ℝ≥0∞)⁻¹ := h.2 x y

/-- Downward monotonicity of $k$-wise independent hash families: if every $k'$-element finite
subset of `α` extends to a $k$-element finite subset of `α`, then `IsKWiseIndepHashFamily k H μ`
implies `IsKWiseIndepHashFamily k' H μ`. -/
theorem IsKWiseIndepHashFamily.mono_of_forall_exists_superset {k' k : ℕ} {H : Ω → α → β}
    {μ : Measure Ω} (h : IsKWiseIndepHashFamily k H μ)
    (hext : ∀ s : Finset α, s.card = k' → ∃ t : Finset α, s ⊆ t ∧ t.card = k) :
    IsKWiseIndepHashFamily k' H μ :=
  ⟨h.1.mono_of_forall_exists_superset hext, h.2⟩

/-- On a finite domain `α`, if `k' ≤ k ≤ Fintype.card α`, then `IsKWiseIndepHashFamily k H μ`
implies `IsKWiseIndepHashFamily k' H μ`. -/
theorem IsKWiseIndepHashFamily.mono_of_le_card {k' k : ℕ} [Fintype α] {H : Ω → α → β}
    {μ : Measure Ω} (h : IsKWiseIndepHashFamily k H μ) (hk' : k' ≤ k) (hk : k ≤ Fintype.card α) :
    IsKWiseIndepHashFamily k' H μ :=
  ⟨h.1.mono_of_le_card hk' hk, h.2⟩

/-- Precomposition of a $k$-wise independent hash family by an injective domain map `g : γ → α`
remains a $k$-wise independent hash family. -/
theorem IsKWiseIndepHashFamily.precomp {k : ℕ} {γ : Type*} {H : Ω → α → β} {μ : Measure Ω}
    (h : IsKWiseIndepHashFamily k H μ) {g : γ → α} (hg : Function.Injective g) :
    IsKWiseIndepHashFamily k (fun ω x ↦ H ω (g x)) μ :=
  ⟨h.1.precomp hg, fun x y ↦ h.2 (g x) y⟩

end Basic

/-! ### Polynomial $k$-wise independent hash families over finite fields -/

section PolynomialHash

/-- Polynomial evaluation hash function over a commutative semiring `K`: evaluates the degree-$< k$
polynomial with coefficients `c : Fin k → K` at `x : K`, namely `∑ j : Fin k, c j * x ^ (j : ℕ)`. -/
def polyEvalHash {K : Type*} [CommSemiring K] (k : ℕ) (c : Fin k → K) (x : K) : K :=
  ∑ j : Fin k, c j * x ^ (j : ℕ)

/-- Definitional expansion of `ProbabilityTheory.polyEvalHash`. -/
lemma polyEvalHash_def {K : Type*} [CommSemiring K] (k : ℕ) (c : Fin k → K) (x : K) :
    polyEvalHash k c x = ∑ j : Fin k, c j * x ^ (j : ℕ) := by rfl

/-- Evaluating the degree-$< 0$ polynomial hash gives `0`. -/
@[simp, grind =]
lemma polyEvalHash_zero {K : Type*} [CommSemiring K] (c : Fin 0 → K) (x : K) :
    polyEvalHash 0 c x = 0 := by
  simp [polyEvalHash_def]

/-- Evaluating `polyEvalHash (k + 1) c` at `0` recovers the constant coefficient `c 0`. -/
@[simp, grind =]
lemma polyEvalHash_apply_zero {K : Type*} [CommSemiring K] {k : ℕ} (c : Fin (k + 1) → K) :
    polyEvalHash (k + 1) c 0 = c 0 := by
  rw [polyEvalHash_def, Fin.sum_univ_succ]
  simp

private noncomputable def coeffToPoly {K : Type*} [CommSemiring K] {k : ℕ} (c : Fin k → K) :
    K[X] :=
  ∑ j : Fin k, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)

private lemma coeff_coeffToPoly {K : Type*} [CommSemiring K] {k : ℕ} (c : Fin k → K) (n : ℕ) :
    (coeffToPoly c).coeff n = if h : n < k then c ⟨n, h⟩ else 0 := by
  classical
  rw [coeffToPoly, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hn : n < k
  · rw [dite_eq_left hn, Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro j _ hjn
      have hne : n ≠ (j : ℕ) := fun h ↦ hjn (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hn]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : n ≠ (j : ℕ) := fun h ↦ hn (h ▸ j.isLt)
    simp [hne]

private lemma eval_coeffToPoly {K : Type*} [CommSemiring K] {k : ℕ} (c : Fin k → K) (x : K) :
    (coeffToPoly c).eval x = polyEvalHash k c x := by
  rw [coeffToPoly, polyEvalHash_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

private lemma coeffToPoly_sub {K : Type*} [CommRing K] {k : ℕ} (c₁ c₂ : Fin k → K) :
    coeffToPoly (fun j ↦ c₁ j - c₂ j) = coeffToPoly c₁ - coeffToPoly c₂ := by
  ext n
  rw [Polynomial.coeff_sub, coeff_coeffToPoly, coeff_coeffToPoly, coeff_coeffToPoly]
  split_ifs <;> simp

private lemma natDegree_coeffToPoly_lt {K : Type*} [CommSemiring K] {k : ℕ} (c : Fin k → K)
    (hk : 1 ≤ k) : (coeffToPoly c).natDegree < k := by
  by_cases h0 : coeffToPoly c = 0
  · rw [h0, Polynomial.natDegree_zero]; omega
  · rw [Polynomial.natDegree_lt_iff_degree_lt h0, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_coeffToPoly, dite_eq_right (not_lt.mpr hm)]

/-- Over a finite field `K`, multi-point evaluation of degree-$< k$ polynomials at any $k$ pairwise
distinct points `xs : Fin k → K` is a bijection `(Fin k → K) → (Fin k → K)`. -/
theorem polyEvalHash_bijective {K : Type*} [Field K] [Finite K] {k : ℕ} {xs : Fin k → K}
    (hxs : Function.Injective xs) :
    Function.Bijective (fun (c : Fin k → K) (i : Fin k) ↦ polyEvalHash k c (xs i)) := by
  classical
  refine (Finite.injective_iff_bijective).mp ?_
  intro c₁ c₂ hEq
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Subsingleton.elim c₁ c₂
  set p : K[X] := coeffToPoly (fun j ↦ c₁ j - c₂ j)
  have hp_zero : p = 0 := by
    by_contra hp_ne
    have hroots : ∀ i : Fin k, xs i ∈ p.roots := fun i ↦ by
      have hi : polyEvalHash k c₁ (xs i) = polyEvalHash k c₂ (xs i) := congrFun hEq i
      rw [Polynomial.mem_roots hp_ne, Polynomial.IsRoot,
        show p = coeffToPoly c₁ - coeffToPoly c₂ from coeffToPoly_sub c₁ c₂,
        Polynomial.eval_sub, eval_coeffToPoly, eval_coeffToPoly, hi, sub_self]
    have hsub : (Finset.univ.image xs).val ⊆ p.roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      rcases hx with ⟨i, _, rfl⟩
      exact hroots i
    have hcard_le : (Finset.univ.image xs).card ≤ p.natDegree :=
      Polynomial.card_le_degree_of_subset_roots hsub
    rw [Finset.card_image_of_injective _ hxs, Finset.card_univ, Fintype.card_fin] at hcard_le
    exact absurd (lt_of_le_of_lt hcard_le (natDegree_coeffToPoly_lt _ hk)) (lt_irrefl k)
  funext j
  have hcoeff : p.coeff (j : ℕ) = 0 := by rw [hp_zero, Polynomial.coeff_zero]
  rw [coeff_coeffToPoly, dite_eq_left j.isLt] at hcoeff
  exact sub_eq_zero.mp hcoeff

/-- Projected polynomial hash family: evaluates `polyEvalHash k c x` in `K` and applies a
projection `proj : K → β`. -/
def polyHashFamily {K β : Type*} [CommSemiring K] (k : ℕ) (proj : K → β) (c : Fin k → K)
    (x : K) : β :=
  proj (polyEvalHash k c x)

/-- Definitional expansion of `ProbabilityTheory.polyHashFamily`. -/
lemma polyHashFamily_def {K β : Type*} [CommSemiring K] (k : ℕ) (proj : K → β) (c : Fin k → K)
    (x : K) : polyHashFamily k proj c x = proj (polyEvalHash k c x) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.polyHashFamily`. -/
@[simp, grind =]
lemma polyHashFamily_apply {K β : Type*} [CommSemiring K] (k : ℕ) (proj : K → β) (c : Fin k → K)
    (x : K) : polyHashFamily k proj c x = proj (polyEvalHash k c x) := by rfl

private lemma uniformFintype_toMeasure_apply {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (s : Set Ω) [DecidablePred (· ∈ s)] :
    (@PMF.toMeasure Ω ⊤ (PMF.uniformFintype Ω)) s =
      ((Finset.univ.filter fun ω : Ω ↦ ω ∈ s).card : ℝ≥0∞) * (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
  let _ : MeasurableSpace Ω := ⊤
  rw [PMF.toMeasure_apply_fintype]
  have hsum :
      (∑ ω : Ω, s.indicator (PMF.uniformFintype Ω) ω) =
        ∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ ω ∈ s), (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : ω ∈ s
    · rw [Set.indicator_of_mem hω, ite_eq_left hω, PMF.uniformFintype_apply]
    · rw [Set.indicator_of_notMem hω, ite_eq_right hω]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]

private lemma card_filter_proj_mem {K β : Type*} [Fintype K] [Nonempty K] [Fintype β] [Nonempty β]
    [DecidableEq β] (proj : K → β)
    (hbal : ∀ y : β, (Finset.univ.filter fun z : K ↦ proj z = y).card * Fintype.card β =
      Fintype.card K) (A : Finset β) :
    ((Finset.univ.filter fun z : K ↦ proj z ∈ A).card : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ =
      (A.card : ℝ≥0∞) * (Fintype.card β : ℝ≥0∞)⁻¹ := by
  have hcard_eq : (Finset.univ.filter fun z : K ↦ proj z ∈ A).card * Fintype.card β =
      A.card * Fintype.card K := by
    have hdisj : (Finset.univ.filter fun z : K ↦ proj z ∈ A).card =
        ∑ y ∈ A, (Finset.univ.filter fun z : K ↦ proj z = y).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      trans ∑ z : K, ∑ y ∈ A, if proj z = y then 1 else 0
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hz : proj z ∈ A
        · rw [ite_eq_left hz, Finset.sum_ite_eq A (proj z), ite_eq_left hz]
        · rw [ite_eq_right hz, Finset.sum_ite_eq A (proj z), ite_eq_right hz]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.card_filter]
    rw [hdisj, Finset.sum_mul]
    simp_rw [hbal, Finset.sum_const, smul_eq_mul]
  have hK_ne0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hK_top : (Fintype.card K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hβ_ne0 : (Fintype.card β : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hβ_top : (Fintype.card β : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcast : ((Finset.univ.filter fun z : K ↦ proj z ∈ A).card : ℝ≥0∞) *
      (Fintype.card β : ℝ≥0∞) = (A.card : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞) := by
    exact_mod_cast hcard_eq
  calc ((Finset.univ.filter fun z : K ↦ proj z ∈ A).card : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹
      = (((Finset.univ.filter fun z : K ↦ proj z ∈ A).card : ℝ≥0∞) * (Fintype.card β : ℝ≥0∞)) *
          ((Fintype.card β : ℝ≥0∞)⁻¹ * (Fintype.card K : ℝ≥0∞)⁻¹) := by
          rw [mul_assoc, ← mul_assoc (Fintype.card β : ℝ≥0∞),
            ENNReal.mul_inv_cancel hβ_ne0 hβ_top, one_mul]
    _ = ((A.card : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)) *
          ((Fintype.card β : ℝ≥0∞)⁻¹ * (Fintype.card K : ℝ≥0∞)⁻¹) := by rw [hcast]
    _ = (A.card : ℝ≥0∞) * (Fintype.card β : ℝ≥0∞)⁻¹ *
          ((Fintype.card K : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹) := by ring
    _ = (A.card : ℝ≥0∞) * (Fintype.card β : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hK_ne0 hK_top, mul_one]

private lemma polyEvalHash_single_card_fiber {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {k : ℕ} (hk : 1 ≤ k) (x : K) (a : K) :
    (Finset.univ.filter fun c : Fin k → K ↦ polyEvalHash k c x = a).card * Fintype.card K =
      Fintype.card (Fin k → K) := by
  let i₀ : Fin k := ⟨0, hk⟩
  let shift (b : K) (c : Fin k → K) : Fin k → K := Function.update c i₀ (c i₀ + b)
  have hshift_eval (b : K) (c : Fin k → K) :
      polyEvalHash k (shift b c) x = polyEvalHash k c x + b := by
    rw [polyEvalHash_def, polyEvalHash_def,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ (fun j : Fin k ↦ c j * x ^ (j : ℕ)) (Finset.mem_univ i₀)]
    have her : ∑ j ∈ Finset.univ.erase i₀, shift b c j * x ^ (j : ℕ) =
        ∑ j ∈ Finset.univ.erase i₀, c j * x ^ (j : ℕ) :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [shift, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [her]
    have hi0 : (i₀ : ℕ) = 0 := rfl
    simp [shift, hi0]
    ring
  have hfiber_eq (b : K) :
      (Finset.univ.filter fun c : Fin k → K ↦ polyEvalHash k c x = b).card =
        (Finset.univ.filter fun c : Fin k → K ↦ polyEvalHash k c x = a).card := by
    refine Finset.card_bij (fun c _ ↦ shift (a - b) c) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rw [hshift_eval, hc]; ring
    · intro c₁ _ c₂ _ hEq
      funext j
      by_cases hj : j = i₀
      · subst hj
        have h0 := congrFun hEq i₀
        simp only [shift, Function.update_self] at h0
        exact add_right_cancel h0
      · have h0 := congrFun hEq j
        simpa [shift, Function.update_of_ne hj] using h0
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      refine ⟨shift (b - a) c, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hshift_eval, hc]; ring
      · funext j
        by_cases hj : j = i₀
        · subst hj; simp [shift]; ring
        · simp [shift, Function.update_of_ne hj]
  have hsum : Fintype.card (Fin k → K) =
      ∑ b : K, (Finset.univ.filter fun c : Fin k → K ↦ polyEvalHash k c x = b).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_ones]
    trans ∑ c : Fin k → K, ∑ b : K, if polyEvalHash k c x = b then 1 else 0
    · refine Finset.sum_congr rfl fun c _ ↦ by simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ by rw [Finset.card_filter]
  rw [hsum]
  simp_rw [hfiber_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Over a finite field `K`, if `1 ≤ k` and `proj : K → β` is balanced (every fiber has cardinality
`|K| / |β|`), then `polyHashFamily k proj` is a $k$-wise independent hash family under the uniform
probability measure `(PMF.uniformFintype (Fin k → K)).toMeasure` on the discrete measurable space
`(Fin k → K, ⊤)`. -/
theorem isKWiseIndepHashFamily_polyHashFamily {K β : Type*} [Field K] [Fintype K]
    [Fintype β] [Nonempty β] [DecidableEq β] [MeasurableSpace β]
    {k : ℕ} (hk : 1 ≤ k) (proj : K → β)
    (hbal : ∀ y : β, (Finset.univ.filter fun z : K ↦ proj z = y).card * Fintype.card β =
      Fintype.card K) :
    @IsKWiseIndepHashFamily k (Fin k → K) K β ⊤ _ _ (polyHashFamily k proj)
      (@PMF.toMeasure (Fin k → K) ⊤ (PMF.uniformFintype (Fin k → K))) := by
  classical
  let _ : MeasurableSpace (Fin k → K) := ⊤
  let μ : Measure (Fin k → K) := (PMF.uniformFintype (Fin k → K)).toMeasure
  have hmeas_set : ∀ (x : K) (A : Set β),
      μ {c | polyHashFamily k proj c x ∈ A} =
        ((Finset.univ.filter fun y : β ↦ y ∈ A).card : ℝ≥0∞) * (Fintype.card β : ℝ≥0∞)⁻¹ := by
    intro x A
    let Af : Finset β := Finset.univ.filter fun y : β ↦ y ∈ A
    have hcard_total :
        (Finset.univ.filter fun c : Fin k → K ↦ polyHashFamily k proj c x ∈ A).card *
            Fintype.card K =
          (Finset.univ.filter fun z : K ↦ proj z ∈ Af).card * Fintype.card (Fin k → K) := by
      have hdecomp :
          (Finset.univ.filter fun c : Fin k → K ↦ polyHashFamily k proj c x ∈ A).card =
            ∑ z ∈ Finset.univ.filter (fun z : K ↦ proj z ∈ Af),
              (Finset.univ.filter fun c : Fin k → K ↦ polyEvalHash k c x = z).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        trans ∑ c : Fin k → K, ∑ z ∈ Finset.univ.filter (fun z : K ↦ proj z ∈ Af),
            if polyEvalHash k c x = z then 1 else 0
        · refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases hc : proj (polyEvalHash k c x) ∈ A
          · have hmem : polyEvalHash k c x ∈ Finset.univ.filter (fun z : K ↦ proj z ∈ Af) := by
              simp [Af, hc]
            rw [polyHashFamily_apply, ite_eq_left hc, Finset.sum_ite_eq, ite_eq_left hmem]
          · have hmem : polyEvalHash k c x ∉ Finset.univ.filter (fun z : K ↦ proj z ∈ Af) := by
              simp [Af, hc]
            rw [polyHashFamily_apply, ite_eq_right hc, Finset.sum_ite_eq, ite_eq_right hmem]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ ↦ by rw [Finset.card_filter]
      rw [hdecomp, Finset.sum_mul]
      simp_rw [polyEvalHash_single_card_fiber hk x, Finset.sum_const, smul_eq_mul]
    have hK_ne0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hK_top : (Fintype.card K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hC_ne0 : (Fintype.card (Fin k → K) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hC_top : (Fintype.card (Fin k → K) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hcast :
        ((Finset.univ.filter fun c : Fin k → K ↦ polyHashFamily k proj c x ∈ A).card : ℝ≥0∞) *
            (Fintype.card K : ℝ≥0∞) =
          ((Finset.univ.filter fun z : K ↦ proj z ∈ Af).card : ℝ≥0∞) *
            (Fintype.card (Fin k → K) : ℝ≥0∞) := by
      exact_mod_cast hcard_total
    have hμA : μ {c | polyHashFamily k proj c x ∈ A} =
        ((Finset.univ.filter fun c : Fin k → K ↦ polyHashFamily k proj c x ∈ A).card : ℝ≥0∞) *
          (Fintype.card (Fin k → K) : ℝ≥0∞)⁻¹ :=
      uniformFintype_toMeasure_apply {c | polyHashFamily k proj c x ∈ A}
    rw [hμA]
    calc ((Finset.univ.filter fun c : Fin k → K ↦ polyHashFamily k proj c x ∈ A).card : ℝ≥0∞) *
            (Fintype.card (Fin k → K) : ℝ≥0∞)⁻¹
        = (((Finset.univ.filter fun c : Fin k → K ↦ polyHashFamily k proj c x ∈ A).card : ℝ≥0∞) *
            (Fintype.card K : ℝ≥0∞)) *
            ((Fintype.card K : ℝ≥0∞)⁻¹ * (Fintype.card (Fin k → K) : ℝ≥0∞)⁻¹) := by
            rw [mul_assoc, ← mul_assoc (Fintype.card K : ℝ≥0∞),
              ENNReal.mul_inv_cancel hK_ne0 hK_top, one_mul]
      _ = (((Finset.univ.filter fun z : K ↦ proj z ∈ Af).card : ℝ≥0∞) *
            (Fintype.card (Fin k → K) : ℝ≥0∞)) *
            ((Fintype.card K : ℝ≥0∞)⁻¹ * (Fintype.card (Fin k → K) : ℝ≥0∞)⁻¹) := by rw [hcast]
      _ = ((Finset.univ.filter fun z : K ↦ proj z ∈ Af).card : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ *
            ((Fintype.card (Fin k → K) : ℝ≥0∞) * (Fintype.card (Fin k → K) : ℝ≥0∞)⁻¹) := by ring
      _ = ((Finset.univ.filter fun z : K ↦ proj z ∈ Af).card : ℝ≥0∞) *
            (Fintype.card K : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.mul_inv_cancel hC_ne0 hC_top, mul_one]
      _ = (Af.card : ℝ≥0∞) * (Fintype.card β : ℝ≥0∞)⁻¹ := card_filter_proj_mem proj hbal Af
  rw [isKWiseIndepHashFamily_iff]
  refine ⟨?_, ?_⟩
  · rw [isTuplewiseIndepFun_iff]
    intro s hs
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro t sets _
    let e : Fin k ≃ s := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hs])).symm
    let xs : Fin k → K := fun i ↦ (e i).val
    have hxs : Function.Injective xs := Subtype.val_injective.comp e.injective
    let ev : (Fin k → K) ≃ (Fin k → K) := Equiv.ofBijective _ (polyEvalHash_bijective hxs)
    let S (i : Fin k) : Finset K :=
      if e i ∈ t then Finset.univ.filter fun z : K ↦ proj z ∈ sets (e i) else Finset.univ
    have hpre_eq :
        (⋂ x ∈ t, (fun c : Fin k → K ↦ polyHashFamily k proj c x.val) ⁻¹' sets x) =
          {c : Fin k → K | ∀ i : Fin k, ev c i ∈ S i} := by
      ext c
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, S]
      constructor
      · intro hc i
        by_cases hi : e i ∈ t
        · rw [ite_eq_left hi, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hc (e i) hi⟩
        · rw [ite_eq_right hi]; exact Finset.mem_univ _
      · intro hc x hx
        have hxi := hc (e.symm x)
        simp only [Equiv.apply_symm_apply, ite_eq_left hx, Finset.mem_filter, Finset.mem_univ,
          true_and] at hxi
        simpa [ev, xs, polyHashFamily_apply] using hxi
    have hcard_inter :
        (Finset.univ.filter fun c : Fin k → K ↦ ∀ i : Fin k, ev c i ∈ S i).card =
          ∏ i : Fin k, (S i).card := by
      rw [← Fintype.card_piFinset S]
      refine Finset.card_bij (fun c _ ↦ ev c) ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        exact Fintype.mem_piFinset.mpr hc
      · intro c₁ _ c₂ _ hEq
        exact ev.injective hEq
      · intro v hv
        refine ⟨ev.symm v, ?_, ev.apply_symm_apply v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        exact Fintype.mem_piFinset.mp hv
    have hcard_pow : (Fintype.card (Fin k → K) : ℝ≥0∞)⁻¹ =
        ∏ _ : Fin k, (Fintype.card K : ℝ≥0∞)⁻¹ := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have hprod_S :
        (∏ i : Fin k, ((S i).card : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹) =
          ∏ x ∈ t, μ ((fun c : Fin k → K ↦ polyHashFamily k proj c x.val) ⁻¹' sets x) := by
      have hterm : ∀ i : Fin k,
          ((S i).card : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ =
            if e i ∈ t then μ ((fun c : Fin k →
                K ↦ polyHashFamily k proj c (e i).val) ⁻¹' sets (e i))
            else 1 := fun i ↦ by
        by_cases hi : e i ∈ t
        · rw [ite_eq_left hi]
          have hSi : S i = Finset.univ.filter fun z : K ↦
              proj z ∈ Finset.univ.filter (fun y : β ↦ y ∈ sets (e i)) := by
            ext z; simp [S, hi]
          rw [hSi, card_filter_proj_mem proj hbal, ← hmeas_set (e i).val (sets (e i))]
          rfl
        · rw [ite_eq_right hi]
          have hSi : S i = Finset.univ := by simp [S, hi]
          rw [hSi, Finset.card_univ,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
              (ENNReal.natCast_ne_top _)]
      simp_rw [hterm]
      rw [← Finset.prod_filter]
      refine Finset.prod_bij (fun i _ ↦ e i) ?_ ?_ ?_ ?_
      · intro i hi; exact (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ hEq; exact e.injective hEq
      · intro x hx
        refine ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩,
          e.apply_symm_apply x⟩
      · intro _ _; rfl
    rw [hpre_eq]
    have hμ_inter :
        μ {c : Fin k → K | ∀ i : Fin k, ev c i ∈ S i} =
          ((Finset.univ.filter fun c : Fin k → K ↦ ∀ i : Fin k, ev c i ∈ S i).card : ℝ≥0∞) *
            (Fintype.card (Fin k → K) : ℝ≥0∞)⁻¹ :=
      uniformFintype_toMeasure_apply {c : Fin k → K | ∀ i : Fin k, ev c i ∈ S i}
    rw [hμ_inter, hcard_inter, hcard_pow, Nat.cast_prod, ← Finset.prod_mul_distrib, hprod_S]
  · intro x y
    have hset : ({c : Fin k → K | polyHashFamily k proj c x = y} : Set (Fin k → K)) =
        {c : Fin k → K | polyHashFamily k proj c x ∈ ({y} : Set β)} := rfl
    change μ {c : Fin k → K | polyHashFamily k proj c x = y} = (Fintype.card β : ℝ≥0∞)⁻¹
    rw [hset, hmeas_set x {y}]
    have hcard_sing : (Finset.univ.filter fun z : β ↦ z ∈ ({y} : Set β)).card = 1 := by
      have hf : (Finset.univ.filter fun z : β ↦ z ∈ ({y} : Set β)) = {y} := by ext z; simp
      rw [hf, Finset.card_singleton]
    convert one_mul (Fintype.card β : ℝ≥0∞)⁻¹
    norm_cast
    convert hcard_sing

end PolynomialHash

/-! ### Canonical Boolean-cube $k$-wise independent hash family $H(n, m, k)$ -/

section BooleanHash

/-- Bijection between Boolean $n$-tuples `Fin n → Bool` and the Galois field `GaloisField 2 n` of
cardinality $2^n$ (for $1 \le n$). -/
noncomputable def boolVecEquivGaloisField (n : ℕ) (hn : 1 ≤ n) :
    (Fin n → Bool) ≃ GaloisField 2 n :=
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_eq_nat_card,
      GaloisField.card 2 n (by omega)])

/-- Canonical $k$-wise independent hash family $H(n, m, k)$ from `{0, 1}^n` (`Fin n → Bool`) to
`{0, 1}^m` (`Fin m → Bool`) for $1 \le n$ and $m \le n$, realized by degree-$< k$ polynomials over
`GaloisField 2 n` followed by projection onto the first $m$ coordinates. -/
noncomputable def boolKWiseHash (n m k : ℕ) (hn : 1 ≤ n) (hmn : m ≤ n) :
    (Fin k → GaloisField 2 n) → (Fin n → Bool) → (Fin m → Bool) :=
  fun c x ↦
    polyHashFamily k
      (fun z i ↦ (boolVecEquivGaloisField n hn).symm z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩)
      c (boolVecEquivGaloisField n hn x)

/-- Definitional expansion of `ProbabilityTheory.boolKWiseHash`. -/
lemma boolKWiseHash_def (n m k : ℕ) (hn : 1 ≤ n) (hmn : m ≤ n)
    (c : Fin k → GaloisField 2 n) (x : Fin n → Bool) :
    boolKWiseHash n m k hn hmn c x =
      polyHashFamily k
        (fun z i ↦ (boolVecEquivGaloisField n hn).symm z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩)
        c (boolVecEquivGaloisField n hn x) := by rfl

/-- Pointwise coordinate evaluation of `ProbabilityTheory.boolKWiseHash`. -/
@[simp, grind =]
lemma boolKWiseHash_apply (n m k : ℕ) (hn : 1 ≤ n) (hmn : m ≤ n)
    (c : Fin k → GaloisField 2 n) (x : Fin n → Bool) (i : Fin m) :
    boolKWiseHash n m k hn hmn c x i =
      (boolVecEquivGaloisField n hn).symm
        (polyEvalHash k c (boolVecEquivGaloisField n hn x))
        ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ := by rfl

private lemma card_prefix_fiber_bool (n m : ℕ) (hmn : m ≤ n) (y : Fin m → Bool) :
    (Finset.univ.filter fun v : Fin n → Bool ↦
        (fun i : Fin m ↦ v ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) = y).card *
      Fintype.card (Fin m → Bool) = Fintype.card (Fin n → Bool) := by
  let fiber := Finset.univ.filter fun v : Fin n → Bool ↦
    (fun i : Fin m ↦ v ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) = y
  have hcard : fiber.card = 2 ^ (n - m) := by
    have hbij : fiber.card = Fintype.card (Fin (n - m) → Bool) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun v _ (j : Fin (n - m)) ↦ v ⟨m + j.val, by omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro v₁ hv₁ v₂ hv₂ hEq
        have hv₁' := (Finset.mem_filter.mp hv₁).2
        have hv₂' := (Finset.mem_filter.mp hv₂).2
        funext i
        by_cases hi : i.val < m
        · have h1 := congrFun hv₁' ⟨i.val, hi⟩
          have h2 := congrFun hv₂' ⟨i.val, hi⟩
          exact h1.trans h2.symm
        · have hj : i.val - m < n - m := by omega
          have h0 := congrFun hEq ⟨i.val - m, hj⟩
          have hidx : (⟨m + (i.val - m), by omega⟩ : Fin n) = i := by
            apply Fin.ext
            dsimp
            omega
          simpa [hidx] using h0
      · intro w _
        let v : Fin n → Bool := fun i ↦
          if h : i.val < m then y ⟨i.val, h⟩ else w ⟨i.val - m, by omega⟩
        refine ⟨v, ?_, ?_⟩
        · simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
          funext i
          simp [v, i.isLt]
        · funext j
          have hnot : ¬ (m + j.val < m) := by omega
          have hsub : m + j.val - m = j.val := by omega
          simp [v, hnot, hsub]
    rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hcard, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_fin, ← pow_add, Nat.sub_add_cancel hmn]

/-- For $1 \le n$, $m \le n$, and $1 \le k$, the Boolean-cube hash family `boolKWiseHash n m k` is
a $k$-wise independent hash family under the uniform probability measure on
`(Fin k → GaloisField 2 n, ⊤)`. -/
theorem isKWiseIndepHashFamily_boolKWiseHash (n m k : ℕ) (hn : 1 ≤ n) (hmn : m ≤ n)
    (hk : 1 ≤ k) :
    let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
    @IsKWiseIndepHashFamily k (Fin k → GaloisField 2 n) (Fin n → Bool) (Fin m → Bool) ⊤ _ _
      (boolKWiseHash n m k hn hmn)
      (@PMF.toMeasure (Fin k → GaloisField 2 n) ⊤
        (PMF.uniformFintype (Fin k → GaloisField 2 n))) := by
  classical
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  let _ : MeasurableSpace (Fin k → GaloisField 2 n) := ⊤
  let e : (Fin n → Bool) ≃ GaloisField 2 n := boolVecEquivGaloisField n hn
  let proj : GaloisField 2 n → (Fin m → Bool) :=
    fun z i ↦ e.symm z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
  have hbal : ∀ y : Fin m → Bool,
      (Finset.univ.filter fun z : GaloisField 2 n ↦ proj z = y).card *
        Fintype.card (Fin m → Bool) = Fintype.card (GaloisField 2 n) := by
    intro y
    have hcard_eq : (Finset.univ.filter fun z : GaloisField 2 n ↦ proj z = y).card =
        (Finset.univ.filter fun v : Fin n → Bool ↦
          (fun i : Fin m ↦ v ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) = y).card := by
      refine Finset.card_bij (fun z _ ↦ e.symm z) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact hz
      · intro z₁ _ z₂ _ hEq; exact e.symm.injective hEq
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨e v, ?_, e.symm_apply_apply v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj, e.symm_apply_apply]
        exact hv
    rw [hcard_eq, card_prefix_fiber_bool n m hmn y, Fintype.card_congr e]
  have hpoly := isKWiseIndepHashFamily_polyHashFamily hk proj hbal
  exact hpoly.precomp e.injective

end BooleanHash

/-! ### Indicator tuplewise independence and preimage moment bounds -/

section PreimageMoments

private lemma measurable_indicator_eq {Ω α β : Type*} [MeasurableSpace Ω] [Finite β]
    [DecidableEq β] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    {H : Ω → α → β} (hH : ∀ x, Measurable (fun ω ↦ H ω x))
    (x : α) (y : β) : Measurable (fun ω ↦ if H ω x = y then (1 : ℝ) else 0) := by
  have hfn : (fun ω ↦ if H ω x = y then (1 : ℝ) else 0) =
      (fun b : β ↦ if b = y then (1 : ℝ) else 0) ∘ (fun ω ↦ H ω x) := rfl
  rw [hfn]
  exact (measurable_of_countable _).comp (hH x)

variable {Ω α β : Type*} [MeasurableSpace Ω] [Fintype β] [DecidableEq β]
  [MeasurableSpace β] [DiscreteMeasurableSpace β]

/-- For any $k$-wise independent hash family `H` and target `y : β`, the target indicator family
`fun x ω ↦ if H ω x = y then (1 : ℝ) else 0` is $k$-tuplewise independent under `μ`. -/
theorem IsKWiseIndepHashFamily.isTuplewiseIndepFun_indicator {k : ℕ} {H : Ω → α → β}
    {μ : Measure Ω} (h : IsKWiseIndepHashFamily k H μ) (y : β) :
    IsTuplewiseIndepFun k (fun x ω ↦ if H ω x = y then (1 : ℝ) else 0) μ :=
  h.isTuplewiseIndepFun.comp (fun _ b ↦ if b = y then (1 : ℝ) else 0)
    (fun _ ↦ measurable_of_countable _)

/-- For a $k$-wise independent hash family `H` with measurable evaluations on a measure space
`(Ω, μ)`, the expected value of the target indicator `if H ω x = y then 1 else 0` is
`(Fintype.card β : ℝ)⁻¹`. -/
theorem IsKWiseIndepHashFamily.integral_indicator {k : ℕ} {H : Ω → α → β} {μ : Measure Ω}
    (h : IsKWiseIndepHashFamily k H μ)
    (hH : ∀ x, Measurable (fun ω ↦ H ω x)) (x : α) (y : β) :
    ∫ ω, (if H ω x = y then (1 : ℝ) else 0) ∂μ = (Fintype.card β : ℝ)⁻¹ := by
  have hmeas_set : MeasurableSet {ω | H ω x = y} :=
    hH x (measurableSet_singleton y)
  have hfun : (fun ω ↦ if H ω x = y then (1 : ℝ) else 0) =
      Set.indicator {ω | H ω x = y} (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases hω : H ω x = y <;> simp [hω]
  rw [hfun, integral_indicator_const _ hmeas_set, smul_eq_mul, mul_one, Measure.real,
    h.measure_eval_eq_inv_card x y, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- For a $k$-wise independent hash family `H` with measurable evaluations on a probability space
`(Ω, μ)`, the expected number of elements of a finite set `S : Finset α` hashed to `y : β` is
`(S.card : ℝ) / (Fintype.card β : ℝ)`. -/
theorem IsKWiseIndepHashFamily.integral_card_preimage {k : ℕ} {H : Ω → α → β}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h : IsKWiseIndepHashFamily k H μ)
    (hH : ∀ x, Measurable (fun ω ↦ H ω x)) (S : Finset α) (y : β) :
    ∫ ω, ((S.filter fun x ↦ H ω x = y).card : ℝ) ∂μ = (S.card : ℝ) / (Fintype.card β : ℝ) := by
  have hsum_eq : (fun ω ↦ ((S.filter fun x ↦ H ω x = y).card : ℝ)) =
      fun ω ↦ ∑ x ∈ S, (if H ω x = y then (1 : ℝ) else 0) := by
    funext ω
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  have hint : ∀ x ∈ S, Integrable (fun ω ↦ if H ω x = y then (1 : ℝ) else 0) μ := fun x _ ↦
    Integrable.of_bound (measurable_indicator_eq hH x y).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by split_ifs <;> simp)
  rw [hsum_eq, integral_finsetSum S hint]
  simp_rw [h.integral_indicator hH _ y, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- For a $k$-wise independent hash family `H` with measurable evaluations on a probability space
`(Ω, μ)` with finite domain `α` and `2 ≤ k ≤ Fintype.card α`, the variance of the preimage count
`|(S.filter (H ω · = y))|` is bounded above by `(S.card : ℝ) / (Fintype.card β : ℝ)`. -/
theorem IsKWiseIndepHashFamily.variance_card_preimage_le {k : ℕ} [Fintype α]
    {H : Ω → α → β} {μ : Measure Ω} [IsProbabilityMeasure μ] (h : IsKWiseIndepHashFamily k H μ)
    (hH : ∀ x, Measurable (fun ω ↦ H ω x)) (hk : 2 ≤ k) (hkα : k ≤ Fintype.card α)
    (S : Finset α) (y : β) :
    variance (fun ω ↦ ((S.filter fun x ↦ H ω x = y).card : ℝ)) μ ≤
      (S.card : ℝ) / (Fintype.card β : ℝ) := by
  let f : α → Ω → ℝ := fun x ω ↦ if H ω x = y then (1 : ℝ) else 0
  have hsum_eq : (fun ω ↦ ((S.filter fun x ↦ H ω x = y).card : ℝ)) = ∑ x ∈ S, f x := by
    funext ω
    rw [Finset.sum_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [f]
    split_ifs <;> simp
  have hmem : ∀ x ∈ S, MemLp (f x) 2 μ := fun x _ ↦
    MemLp.of_bound (measurable_indicator_eq hH x y).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by simp only [f]; split_ifs <;> simp)
  have hpair : Pairwise (fun x₁ x₂ ↦ IndepFun (f x₁) (f x₂) μ) :=
    ((h.isTuplewiseIndepFun_indicator y).mono_of_le_card hk hkα).pairwise_indepFun
  rw [hsum_eq, IndepFun.variance_sum hmem (fun x₁ _ x₂ _ hne ↦ hpair hne)]
  have hterm : ∀ x ∈ S, variance (f x) μ ≤ (Fintype.card β : ℝ)⁻¹ := fun x _ ↦ by
    calc variance (f x) μ
        ≤ ∫ ω, (f x ω) ^ 2 ∂μ :=
          variance_le_expectation_sq (measurable_indicator_eq hH x y).aestronglyMeasurable
      _ = ∫ ω, f x ω ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
          simp only [f]; split_ifs <;> norm_num
      _ = (Fintype.card β : ℝ)⁻¹ := h.integral_indicator hH x y
  calc ∑ x ∈ S, variance (f x) μ
      ≤ ∑ _ ∈ S, (Fintype.card β : ℝ)⁻¹ := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) / (Fintype.card β : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

end PreimageMoments

end ProbabilityTheory
