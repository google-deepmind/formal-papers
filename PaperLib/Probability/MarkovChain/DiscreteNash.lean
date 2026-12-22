module

public import PaperLib.Probability.MarkovChain.LazyKernel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Defs

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Discrete-Time Reversible Markov Chains: Dirichlet Energy and Nash Inequalities

Under standard Lean axioms, discrete-time Coulhon–Grigor'yan–Tessera toolkit for a reversible
Markov kernel $\kappa$
on a countable space $\alpha$ with positive weight $\pi$: transition probabilities, weighted
$\ell^1$/$\ell^2$ and Dirichlet energy on `α →₀ ℝ`, even-step $L^2$ monotonicity and two-sided
`stdLazyKernel` comparisons, logarithmic Nash $\leftrightarrow$ diagonal decay equivalence, and
polynomial Nash $\Rightarrow$ ultracontractivity ($p_n(x, x) / \pi(x) \le C n^{-D / 2}$).

## Main declarations

- Transition probabilities & reversibility: `ProbabilityTheory.Kernel.transProb`,
  `transProbPow`, `transProbPow_add`, `transProbPow_stdLazyKernel`,
  `isReversible_withDensity_count_iff`, `transProbPow_reversible`, `tsum_mul_transProbPow`.
- Weighted functional analysis & Dirichlet energy: `weightedL1Norm`, `weightedL2NormSq`,
  `weightedL2Inner`, `markovOp`, `weightedDirichletEnergy`,
  `weightedDirichletEnergy_stdLazyKernel`, `weightedDirichletEnergy_eq_half_tsum`,
  `weightedDirichletEnergy_mono_edge`.
- Diagonal monotonicity & lazy comparisons: `transProbPow_two_mul_self_div`,
  `transProbPow_add_div_le`, `transProbPow_two_mul_anti`, `transProbPow_self_le_two_mul`,
  `transProbPow_two_mul_le_two_mul_stdLazyKernel`, `transProbPow_stdLazyKernel_two_mul_le`.
- Nash $\leftrightarrow$ decay: `weightedL2NormSq_le_mul_l1_add_dirichlet`,
  `logNash_of_transProbPow_diag_le`, `logNash_of_stdLazyKernel_diag_le`,
  `transProbPow_stdLazyKernel_diag_le_of_logNash`, `transProbPow_diag_le_of_logNash`,
  `transProbPow_stdLazyKernel_diag_le_of_polyNash`, `transProbPow_diag_le_of_polyNash`.
- `Fin 2` witnesses: `cycleKernel_two_reversible_const`,
  `weightedDirichletEnergy_cycleKernel_two_single`,
  `transProbPow_stdLazyKernel_cycleKernel_two_two`.

## References

* Kazuki Okamura, *Asymptotic estimates for multiple point ranges of transient random walks on
  graphs*, arXiv:2606.00648 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory.Kernel

/-! ### 1. Private summation helpers -/

private lemma tsum_comm_of_nonneg {α β : Type*}
    {f : α → β → ℝ} (hf : ∀ x y, 0 ≤ f x y)
    (hinner : ∀ x, Summable (fun y ↦ f x y)) (houter : Summable (fun x ↦ ∑' y, f x y)) :
    (∀ y, Summable (fun x ↦ f x y)) ∧ Summable (fun y ↦ ∑' x, f x y) ∧
      ∑' x, ∑' y, f x y = ∑' y, ∑' x, f x y := by
  have hcomm : ∑' y, ∑' x, ENNReal.ofReal (f x y) = ENNReal.ofReal (∑' x, ∑' y, f x y) := by
    rw [tsum_comm]; simp_rw [(ENNReal.ofReal_tsum_of_nonneg (hf _) (hinner _)).symm]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun x ↦ tsum_nonneg (hf x)) houter).symm
  have hlt : ∀ y, ∑' x, ENNReal.ofReal (f x y) ≠ ⊤ := fun y ↦ ne_top_of_le_ne_top
    (hcomm ▸ ENNReal.ofReal_ne_top) (le_tsum (fun y' ↦ ∑' x, ENNReal.ofReal (f x y')) y)
  have hconv : ∀ y, (∑' x, ENNReal.ofReal (f x y)).toReal = ∑' x, f x y := fun y ↦ by
    rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
    exact tsum_congr fun x ↦ ENNReal.toReal_ofReal (hf x y)
  refine ⟨fun y ↦ by simpa only [ENNReal.toReal_ofReal (hf _ y)] using
      ENNReal.summable_toReal (hlt y),
    (ENNReal.summable_toReal (hcomm ▸ ENNReal.ofReal_ne_top :
      (∑' y, ∑' x, ENNReal.ofReal (f x y)) ≠ ⊤)).congr hconv, ?_⟩
  have hto := congrArg ENNReal.toReal hcomm
  rw [ENNReal.toReal_ofReal (tsum_nonneg fun x ↦ tsum_nonneg (hf x)),
    ENNReal.tsum_toReal_eq hlt] at hto
  rw [← hto]; exact tsum_congr hconv

private lemma tsum_mul_le_sqrt_mul_sqrt {α : Type*} {a b : α → ℝ}
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (ha2 : Summable (fun x ↦ (a x) ^ 2)) (hb2 : Summable (fun x ↦ (b x) ^ 2)) :
    Summable (fun x ↦ a x * b x) ∧
      ∑' x, a x * b x ≤ Real.sqrt (∑' x, (a x) ^ 2) * Real.sqrt (∑' x, (b x) ^ 2) := by
  have hab : Summable (fun x ↦ a x * b x) :=
    Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (ha x) (hb x))
      (fun x ↦ by nlinarith [sq_nonneg (a x - b x)]) ((ha2.add hb2).mul_left (1 / 2 : ℝ))
  refine ⟨hab, le_of_tendsto hab.hasSum (Eventually.of_forall fun s ↦ ?_)⟩
  rw [← Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _),
    ← Real.sqrt_sq (Finset.sum_nonneg fun x _ ↦ mul_nonneg (ha x) (hb x))]
  exact Real.sqrt_le_sqrt ((Finset.sum_mul_sq_le_sq_mul_sq s a b).trans (mul_le_mul
    (ha2.sum_le_tsum s fun _ _ ↦ sq_nonneg _) (hb2.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)))

/-! ### 2. Transition probabilities, powers, and reversibility bridge -/

section TransProb

variable {α : Type*} [MeasurableSpace α]

/-- One-step real-valued transition probability $p(x, y) = \kappa(x, \{y\}) \in [0, 1]$. -/
noncomputable def transProb (κ : Kernel α α) (x y : α) : ℝ := (κ x {y}).toReal

lemma transProb_def (κ : Kernel α α) (x y : α) : κ.transProb x y = (κ x {y}).toReal := rfl
lemma transProb_nonneg (κ : Kernel α α) (x y : α) : 0 ≤ κ.transProb x y := ENNReal.toReal_nonneg
lemma transProb_le_one (κ : Kernel α α) [IsMarkovKernel κ] (x y : α) : κ.transProb x y ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := κ x) (s := {y}))

lemma transProb_stdLazyKernel [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ]
    (x y : α) [Decidable (x = y)] :
    κ.stdLazyKernel.transProb x y = (if x = y then 1 / 2 else 0) + (1 / 2) * κ.transProb x y := by
  rw [transProb_def, stdLazyKernel_apply_singleton,
    ENNReal.toReal_add (by split_ifs <;> simp) (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)),
    ENNReal.toReal_mul, show ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num, ← transProb_def]
  split_ifs <;> simp

/-- The $n$-step real-valued transition probability $p_n(x, y) = (\kappa^n)(x, \{y\})$. -/
noncomputable def transProbPow (κ : Kernel α α) (n : ℕ) (x y : α) : ℝ := ((κ ^ n) x {y}).toReal

lemma transProbPow_def (κ : Kernel α α) (n : ℕ) (x y : α) :
    κ.transProbPow n x y = ((κ ^ n) x {y}).toReal := rfl
@[simp, grind =] lemma transProbPow_one (κ : Kernel α α) (x y : α) :
    κ.transProbPow 1 x y = κ.transProb x y := by rw [transProbPow_def, pow_one, transProb_def]
lemma transProbPow_zero [MeasurableSingletonClass α] (κ : Kernel α α) (x y : α)
    [Decidable (x = y)] : κ.transProbPow 0 x y = if x = y then 1 else 0 := by
  rw [transProbPow_def, pow_zero, one_def, Kernel.id_apply,
    Measure.dirac_apply' x (measurableSet_singleton y)]
  by_cases hxy : x = y <;> simp [hxy]
lemma transProbPow_nonneg (κ : Kernel α α) (n : ℕ) (x y : α) : 0 ≤ κ.transProbPow n x y :=
  ENNReal.toReal_nonneg
lemma transProbPow_le_one (κ : Kernel α α) [IsMarkovKernel κ] (n : ℕ) (x y : α) :
    κ.transProbPow n x y ≤ 1 := transProb_le_one (κ ^ n) x y

/-- Binomial expansion of $n$-step transition probabilities for `stdLazyKernel`. -/
theorem transProbPow_stdLazyKernel (κ : Kernel α α) [IsMarkovKernel κ] (n : ℕ) (x y : α) :
    κ.stdLazyKernel.transProbPow n x y =
      (1 / 2 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * κ.transProbPow k x y := by
  rw [transProbPow_def, stdLazyKernel_pow_apply_set, ENNReal.toReal_mul, ENNReal.toReal_pow,
    show ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (measure_ne_top _ _))]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, transProbPow_def])

section CountableTransProb
variable [Countable α] [MeasurableSingletonClass α]

private lemma tsum_apply_singleton_eq_one (κ : Kernel α α) [IsMarkovKernel κ] (x : α) :
    ∑' y, κ x {y} = 1 := by
  simpa [one_mul, measure_univ] using (lintegral_countable' (μ := κ x) (f := fun _ ↦ 1)).symm

lemma summable_transProb (κ : Kernel α α) [IsMarkovKernel κ] (x : α) :
    Summable (fun y ↦ κ.transProb x y) :=
  ENNReal.summable_toReal (by rw [tsum_apply_singleton_eq_one]; exact ENNReal.one_ne_top)

/-- The row transition probabilities of a Markov kernel on a countable space sum to $1$. -/
theorem transProb_tsum_eq_one (κ : Kernel α α) [IsMarkovKernel κ] (x : α) :
    ∑' y, κ.transProb x y = 1 := by
  simp only [transProb_def]
  rw [← ENNReal.tsum_toReal_eq (fun y ↦ measure_ne_top (κ x) {y}),
    tsum_apply_singleton_eq_one, ENNReal.toReal_one]

lemma summable_transProbPow (κ : Kernel α α) [IsMarkovKernel κ] (n : ℕ) (x : α) :
    Summable (fun y ↦ κ.transProbPow n x y) := summable_transProb (κ ^ n) x
theorem transProbPow_tsum_eq_one (κ : Kernel α α) [IsMarkovKernel κ] (n : ℕ) (x : α) :
    ∑' y, κ.transProbPow n x y = 1 := transProb_tsum_eq_one (κ ^ n) x

lemma summable_transProbPow_mul (κ : Kernel α α) [IsMarkovKernel κ] (m n : ℕ) (x z : α) :
    Summable (fun y ↦ κ.transProbPow m x y * κ.transProbPow n y z) :=
  (ENNReal.summable_toReal
    (by rw [← pow_add_apply_eq_tsum κ m n x {z}]; exact measure_ne_top _ _))
    |>.congr fun _ ↦ by rw [ENNReal.toReal_mul, transProbPow_def, transProbPow_def]

/-- Real-valued Chapman–Kolmogorov identity $p_{m + n}(x, z) = \sum_y p_m(x, y) p_n(y, z)$. -/
theorem transProbPow_add (κ : Kernel α α) [IsMarkovKernel κ] (m n : ℕ) (x z : α) :
    κ.transProbPow (m + n) x z = ∑' y, κ.transProbPow m x y * κ.transProbPow n y z := by
  rw [transProbPow_def, pow_add_apply_eq_tsum,
    ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  exact tsum_congr fun _ ↦ by rw [ENNReal.toReal_mul, transProbPow_def, transProbPow_def]
end CountableTransProb

variable {κ : Kernel α α} [IsMarkovKernel κ] {π : α → ℝ}

lemma transProb_stdLazyKernel_reversible [MeasurableSingletonClass α]
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x) (x y : α) :
    π x * κ.stdLazyKernel.transProb x y = π y * κ.stdLazyKernel.transProb y x := by
  classical
  rw [transProb_stdLazyKernel, transProb_stdLazyKernel]
  by_cases hxy : x = y
  · subst hxy; rfl
  · simp only [hxy, Ne.symm hxy, ↓reduceIte, zero_add]; linarith [hrev x y]

variable [Countable α] [MeasurableSingletonClass α]

/-- Detailed balance for a positive weight $\pi$ is equivalent to `IsReversible` for the weighted
counting measure `Measure.count.withDensity (fun x ↦ ENNReal.ofReal (π x))`. -/
theorem isReversible_withDensity_count_iff (hπ : ∀ x, 0 < π x) :
    κ.IsReversible (Measure.count.withDensity (fun x ↦ ENNReal.ofReal (π x))) ↔
      ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x := by
  rw [isReversible_iff_singleton]
  refine forall₂_congr fun x y ↦ ?_
  simp only [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton,
    Measure.count_singleton, mul_one, transProb_def]
  rw [← ENNReal.toReal_eq_toReal_iff'
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hπ x).le,
    ENNReal.toReal_ofReal (hπ y).le]

/-- Detailed balance is preserved by every power $\kappa^n$. -/
theorem transProbPow_reversible (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x)
    (n : ℕ) (x y : α) : π x * κ.transProbPow n x y = π y * κ.transProbPow n y x := by
  induction n generalizing x y with
  | zero =>
    classical
    rw [transProbPow_zero, transProbPow_zero]; by_cases hxy : x = y <;> simp [hxy, Ne.symm]
  | succ n ih =>
    rw [transProbPow_add, Nat.add_comm n 1, transProbPow_add, ← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr fun z ↦ by
      simp only [transProbPow_one]
      linear_combination κ.transProb z y * ih x z + κ.transProbPow n z x * hrev z y

/-- Stationarity of the reversible weight $\pi$: $\sum_x \pi(x) p_n(x, y) = \pi(y)$. -/
theorem tsum_mul_transProbPow (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x)
    (n : ℕ) (y : α) : ∑' x, π x * κ.transProbPow n x y = π y := by
  simp_rw [transProbPow_reversible hrev n _ y, tsum_mul_left, transProbPow_tsum_eq_one, mul_one]

lemma summable_mul_transProbPow (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x)
    (n : ℕ) (y : α) : Summable (fun x ↦ π x * κ.transProbPow n x y) := by
  simpa only [transProbPow_reversible hrev n _ y] using
    (summable_transProbPow κ n y).mul_left (π y)

end TransProb

/-! ### 3. Finitely supported weighted $\ell^1$/$\ell^2$ spaces and Dirichlet energy -/

section WeightedFinsupp
variable {α : Type*}

/-- Weighted $\ell^1(\pi)$-norm $\sum_{x \in \mathrm{supp}(f)} \pi(x) |f(x)|$ on `α →₀ ℝ`. -/
def weightedL1Norm (π : α → ℝ) (f : α →₀ ℝ) : ℝ := ∑ x ∈ f.support, π x * |f x|
lemma weightedL1Norm_def (π : α → ℝ) (f : α →₀ ℝ) :
    weightedL1Norm π f = ∑ x ∈ f.support, π x * |f x| := rfl
@[simp, grind =] lemma weightedL1Norm_zero (π : α → ℝ) : weightedL1Norm π 0 = 0 := by
  simp [weightedL1Norm_def]
lemma weightedL1Norm_eq_sum_of_subset (π : α → ℝ) {f : α →₀ ℝ} {s : Finset α}
    (hs : f.support ⊆ s) : weightedL1Norm π f = ∑ x ∈ s, π x * |f x| :=
  Finset.sum_subset hs fun _ _ hx ↦ by simp [Finsupp.notMem_support_iff.mp hx]
lemma weightedL1Norm_nonneg {π : α → ℝ} (hπ : ∀ x, 0 ≤ π x) (f : α →₀ ℝ) :
    0 ≤ weightedL1Norm π f := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hπ x) (abs_nonneg _)
lemma weightedL1Norm_pos {π : α → ℝ} (hπ : ∀ x, 0 < π x) {f : α →₀ ℝ} (hf : f ≠ 0) :
    0 < weightedL1Norm π f := by
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hf
  exact Finset.sum_pos' (fun y _ ↦ mul_nonneg (hπ y).le (abs_nonneg _))
    ⟨x, hx, mul_pos (hπ x) (abs_pos.mpr (Finsupp.mem_support_iff.mp hx))⟩
lemma weightedL1Norm_smul (π : α → ℝ) (c : ℝ) (f : α →₀ ℝ) :
    weightedL1Norm π (c • f) = |c| * weightedL1Norm π f := by
  rw [weightedL1Norm_eq_sum_of_subset π Finsupp.support_smul, weightedL1Norm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_apply, smul_eq_mul, abs_mul]; ring

/-- Weighted squared $\ell^2(\pi)$-norm $\sum_{x \in \mathrm{supp}(f)} \pi(x) f(x)^2$. -/
def weightedL2NormSq (π : α → ℝ) (f : α →₀ ℝ) : ℝ := ∑ x ∈ f.support, π x * (f x) ^ 2
lemma weightedL2NormSq_def (π : α → ℝ) (f : α →₀ ℝ) :
    weightedL2NormSq π f = ∑ x ∈ f.support, π x * (f x) ^ 2 := rfl
@[simp, grind =] lemma weightedL2NormSq_zero (π : α → ℝ) : weightedL2NormSq π 0 = 0 := by
  simp [weightedL2NormSq_def]
lemma weightedL2NormSq_eq_sum_of_subset (π : α → ℝ) {f : α →₀ ℝ} {s : Finset α}
    (hs : f.support ⊆ s) : weightedL2NormSq π f = ∑ x ∈ s, π x * (f x) ^ 2 :=
  Finset.sum_subset hs fun _ _ hx ↦ by simp [Finsupp.notMem_support_iff.mp hx]
lemma weightedL2NormSq_nonneg {π : α → ℝ} (hπ : ∀ x, 0 ≤ π x) (f : α →₀ ℝ) :
    0 ≤ weightedL2NormSq π f := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hπ x) (sq_nonneg _)
lemma weightedL2NormSq_pos {π : α → ℝ} (hπ : ∀ x, 0 < π x) {f : α →₀ ℝ} (hf : f ≠ 0) :
    0 < weightedL2NormSq π f := by
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hf
  exact Finset.sum_pos' (fun y _ ↦ mul_nonneg (hπ y).le (sq_nonneg _))
    ⟨x, hx, mul_pos (hπ x) (sq_pos_of_ne_zero (Finsupp.mem_support_iff.mp hx))⟩
lemma weightedL2NormSq_smul (π : α → ℝ) (c : ℝ) (f : α →₀ ℝ) :
    weightedL2NormSq π (c • f) = c ^ 2 * weightedL2NormSq π f := by
  rw [weightedL2NormSq_eq_sum_of_subset π Finsupp.support_smul, weightedL2NormSq_def,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_apply, smul_eq_mul]; ring

/-- Lower-bounded weights satisfy $\|f\|_{\ell^2(\pi)}^2 \le c^{-1} \|f\|_{\ell^1(\pi)}^2$. -/
theorem weightedL2NormSq_le_mul_sq_weightedL1Norm {π : α → ℝ} {c : ℝ} (hc : 0 < c)
    (hπ : ∀ x, c ≤ π x) (f : α →₀ ℝ) :
    weightedL2NormSq π f ≤ (1 / c) * (weightedL1Norm π f) ^ 2 := by
  rw [weightedL2NormSq_def, weightedL1Norm_def]
  have h1 : ∀ x ∈ f.support, π x * (f x) ^ 2 ≤ (1 / c) * (π x * |f x|) ^ 2 := fun x _ ↦ by
    have hpx : 0 < π x := hc.trans_le (hπ x)
    rw [show π x * (f x) ^ 2 = (1 / π x) * (π x * |f x|) ^ 2 by rw [mul_pow, sq_abs]; field_simp]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hc (hπ x)) (sq_nonneg _)
  have h2 : ∑ x ∈ f.support, (π x * |f x|) ^ 2 ≤ (∑ x ∈ f.support, π x * |f x|) ^ 2 := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_le_sum fun x hx ↦ by
      rw [sq]; exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun y _ ↦ mul_nonneg (hc.le.trans (hπ y)) (abs_nonneg _)) hx)
        (mul_nonneg (hc.le.trans (hπ x)) (abs_nonneg _))
  exact (Finset.sum_le_sum h1).trans (by rw [← Finset.mul_sum]; gcongr)

/-- Weighted $\ell^2(\pi)$ inner product $\sum_x \pi(x) f(x) g(x)$ on `α →₀ ℝ`. -/
def weightedL2Inner (π : α → ℝ) (f g : α →₀ ℝ) : ℝ := ∑ x ∈ f.support, π x * f x * g x
lemma weightedL2Inner_def (π : α → ℝ) (f g : α →₀ ℝ) :
    weightedL2Inner π f g = ∑ x ∈ f.support, π x * f x * g x := rfl
lemma weightedL2Inner_eq_sum_of_subset (π : α → ℝ) {f g : α →₀ ℝ} {s : Finset α}
    (hf : f.support ⊆ s) : weightedL2Inner π f g = ∑ x ∈ s, π x * f x * g x :=
  Finset.sum_subset hf fun _ _ hx ↦ by simp [Finsupp.notMem_support_iff.mp hx]
@[simp, grind =] lemma weightedL2Inner_self (π : α → ℝ) (f : α →₀ ℝ) :
    weightedL2Inner π f f = weightedL2NormSq π f := Finset.sum_congr rfl fun _ _ ↦ by ring
lemma weightedL2Inner_symm (π : α → ℝ) (f g : α →₀ ℝ) :
    weightedL2Inner π f g = weightedL2Inner π g f := by
  classical
  rw [weightedL2Inner_eq_sum_of_subset π (Finset.subset_union_left (s₂ := g.support)),
    weightedL2Inner_eq_sum_of_subset π (Finset.subset_union_right (s₁ := f.support))]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

variable [MeasurableSpace α]
/-- Pointwise Markov transition operator $(P_\kappa f)(x) = \sum_y p(x, y) f(y)$. -/
noncomputable def markovOp (κ : Kernel α α) (f : α → ℝ) (x : α) : ℝ := ∑' y, κ.transProb x y * f y
lemma markovOp_def (κ : Kernel α α) (f : α → ℝ) (x : α) :
    κ.markovOp f x = ∑' y, κ.transProb x y * f y := rfl
lemma markovOp_finsupp (κ : Kernel α α) (f : α →₀ ℝ) (x : α) :
    κ.markovOp f x = ∑ y ∈ f.support, κ.transProb x y * f y :=
  tsum_eq_sum fun _ hy ↦ by simp [Finsupp.notMem_support_iff.mp hy]

/-- Weighted Dirichlet energy $\mathcal{E}_{\kappa, \pi}(f) =
\langle f, (I - P_\kappa) f \rangle_{\ell^2(\pi)}$ for finitely supported $f$. -/
noncomputable def weightedDirichletEnergy (κ : Kernel α α) (π : α → ℝ) (f : α →₀ ℝ) : ℝ :=
  weightedL2NormSq π f - ∑ x ∈ f.support, ∑ y ∈ f.support, π x * κ.transProb x y * f x * f y
lemma weightedDirichletEnergy_def (κ : Kernel α α) (π : α → ℝ) (f : α →₀ ℝ) :
    κ.weightedDirichletEnergy π f = weightedL2NormSq π f -
      ∑ x ∈ f.support, ∑ y ∈ f.support, π x * κ.transProb x y * f x * f y := rfl
@[simp, grind =] lemma weightedDirichletEnergy_zero (κ : Kernel α α) (π : α → ℝ) :
    κ.weightedDirichletEnergy π 0 = 0 := by simp [weightedDirichletEnergy_def]
lemma weightedDirichletEnergy_smul (κ : Kernel α α) (π : α → ℝ) (c : ℝ) (f : α →₀ ℝ) :
    κ.weightedDirichletEnergy π (c • f) = c ^ 2 * κ.weightedDirichletEnergy π f := by
  rw [weightedDirichletEnergy_def, weightedDirichletEnergy_def, weightedL2NormSq_smul]
  simp_rw [show ∀ x, ∑ y ∈ (c • f).support, π x * κ.transProb x y * (c • f) x * (c • f) y =
      ∑ y ∈ f.support, π x * κ.transProb x y * (c • f) x * (c • f) y from fun _ ↦
    Finset.sum_subset Finsupp.support_smul fun _ _ hy ↦ by simp [Finsupp.notMem_support_iff.mp hy]]
  rw [Finset.sum_subset Finsupp.support_smul fun _ _ hx ↦ by
      simp [Finsupp.notMem_support_iff.mp hx],
    show ∑ x ∈ f.support, ∑ y ∈ f.support, π x * κ.transProb x y * (c • f) x * (c • f) y =
        c ^ 2 * ∑ x ∈ f.support, ∑ y ∈ f.support, π x * κ.transProb x y * f x * f y by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
          simp only [smul_apply, smul_eq_mul]; ring]; ring

/-- Standard lazy damping halves the weighted Dirichlet energy. -/
theorem weightedDirichletEnergy_stdLazyKernel [MeasurableSingletonClass α]
    (κ : Kernel α α) [IsMarkovKernel κ] (π : α → ℝ) (f : α →₀ ℝ) :
    κ.stdLazyKernel.weightedDirichletEnergy π f = (1 / 2) * κ.weightedDirichletEnergy π f := by
  classical
  rw [weightedDirichletEnergy_def, weightedDirichletEnergy_def]
  have hpt : ∀ x ∈ f.support,
      ∑ y ∈ f.support, π x * κ.stdLazyKernel.transProb x y * f x * f y =
        (1 / 2) * (π x * (f x) ^ 2) +
          (1 / 2) * ∑ y ∈ f.support, π x * κ.transProb x y * f x * f y := fun x hx ↦ by
    simp_rw [show ∀ y, π x * κ.stdLazyKernel.transProb x y * f x * f y =
        (if x = y then (1 / 2) * (π x * (f x) ^ 2) else 0) +
          (1 / 2) * (π x * κ.transProb x y * f x * f y) from fun y ↦ by
      rw [transProb_stdLazyKernel]; split_ifs with hxy <;> [subst hxy; skip] <;> ring]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hx, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    weightedL2NormSq_def]; ring

section DirichletTsum

variable [Countable α] [MeasurableSingletonClass α] {κ : Kernel α α} [IsMarkovKernel κ] {π : α → ℝ}

private lemma tsum_dirichlet_inner_eq (π : α → ℝ) (f : α →₀ ℝ) (x : α) :
    Summable (fun y ↦ π x * κ.transProb x y * (f x - f y) ^ 2) ∧
      ∑' y, π x * κ.transProb x y * (f x - f y) ^ 2 =
        π x * (f x) ^ 2 - 2 * ∑ y ∈ f.support, π x * κ.transProb x y * f x * f y +
          ∑ y ∈ f.support, π x * κ.transProb x y * (f y) ^ 2 := by
  have h1 := (summable_transProb κ x).mul_left (π x * (f x) ^ 2)
  have h2 : Summable (fun y ↦ -2 * (π x * κ.transProb x y * f x * f y)) :=
    summable_of_ne_finset_zero (s := f.support) fun _ hy ↦ by
      simp [Finsupp.notMem_support_iff.mp hy]
  have h3 : Summable (fun y ↦ π x * κ.transProb x y * (f y) ^ 2) :=
    summable_of_ne_finset_zero (s := f.support) fun _ hy ↦ by
      simp [Finsupp.notMem_support_iff.mp hy]
  have heq : (fun y ↦ π x * κ.transProb x y * (f x - f y) ^ 2) =
      fun y ↦ (π x * (f x) ^ 2 * κ.transProb x y + -2 * (π x * κ.transProb x y * f x * f y)) +
        π x * κ.transProb x y * (f y) ^ 2 := funext fun _ ↦ by ring
  refine ⟨heq ▸ (h1.add h2).add h3, ?_⟩
  rw [heq, (h1.add h2).tsum_add h3, h1.tsum_add h2, tsum_mul_left, transProb_tsum_eq_one, mul_one,
    tsum_eq_sum (s := f.support) (fun _ hy ↦ by simp [Finsupp.notMem_support_iff.mp hy]),
    tsum_eq_sum (s := f.support) (fun _ hy ↦ by simp [Finsupp.notMem_support_iff.mp hy]),
    ← Finset.mul_sum]; ring

lemma summable_dirichlet_inner (π : α → ℝ) (f : α →₀ ℝ) (x : α) :
    Summable (fun y ↦ π x * κ.transProb x y * (f x - f y) ^ 2) := (tsum_dirichlet_inner_eq π f x).1

private lemma dirichlet_outer_summable_and_eq
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x) (f : α →₀ ℝ) :
    Summable (fun x ↦ ∑' y, π x * κ.transProb x y * (f x - f y) ^ 2) ∧
      κ.weightedDirichletEnergy π f =
        (1 / 2) * ∑' x, ∑' y, π x * κ.transProb x y * (f x - f y) ^ 2 := by
  have hs1 : Summable (fun x ↦ π x * (f x) ^ 2) :=
    summable_of_ne_finset_zero (s := f.support) fun _ hx ↦ by
      simp [Finsupp.notMem_support_iff.mp hx]
  have hs2 : Summable (fun x ↦ 2 * ∑ y ∈ f.support, π x * κ.transProb x y * f x * f y) :=
    summable_of_ne_finset_zero (s := f.support) fun _ hx ↦ by
      simp [Finsupp.notMem_support_iff.mp hx]
  have hs3_y : ∀ y ∈ f.support, Summable (fun x ↦ π x * κ.transProb x y * (f y) ^ 2) :=
    fun y _ ↦ ((summable_mul_transProbPow hrev 1 y).mul_right ((f y) ^ 2)).congr fun _ ↦ by
      simp [transProbPow_one]
  have hs3 := summable_sum hs3_y
  simp_rw [(tsum_dirichlet_inner_eq π f _).2]
  refine ⟨(hs1.sub hs2).add hs3, ?_⟩
  rw [(hs1.sub hs2).tsum_add hs3, hs1.tsum_sub hs2,
    tsum_eq_sum (s := f.support) (fun _ hx ↦ by simp [Finsupp.notMem_support_iff.mp hx]),
    tsum_eq_sum (s := f.support) (fun _ hx ↦ by simp [Finsupp.notMem_support_iff.mp hx]),
    ← Finset.mul_sum, Summable.tsum_finsetSum hs3_y,
    show ∑ y ∈ f.support, ∑' x, π x * κ.transProb x y * (f y) ^ 2 = weightedL2NormSq π f from
      Finset.sum_congr rfl fun y _ ↦ by
        rw [tsum_mul_right, show ∑' x, π x * κ.transProb x y = π y by
          simpa [transProbPow_one] using tsum_mul_transProbPow hrev 1 y],
    ← weightedL2NormSq_def, weightedDirichletEnergy_def]; ring

lemma summable_dirichlet_outer
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x) (f : α →₀ ℝ) :
    Summable (fun x ↦ ∑' y, π x * κ.transProb x y * (f x - f y) ^ 2) :=
  (dirichlet_outer_summable_and_eq hrev f).1

/-- Pairwise squared-difference formula:
$\mathcal{E}_{\kappa, \pi}(f) = \frac{1}{2} \sum_x \sum_y \pi(x) p(x, y) (f(x) - f(y))^2$. -/
theorem weightedDirichletEnergy_eq_half_tsum
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x) (f : α →₀ ℝ) :
    κ.weightedDirichletEnergy π f =
      (1 / 2) * ∑' x, ∑' y, π x * κ.transProb x y * (f x - f y) ^ 2 :=
  (dirichlet_outer_summable_and_eq hrev f).2

/-- Nonnegativity of the weighted Dirichlet energy for a reversible kernel. -/
theorem weightedDirichletEnergy_nonneg (hπ : ∀ x, 0 ≤ π x)
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x) (f : α →₀ ℝ) :
    0 ≤ κ.weightedDirichletEnergy π f := by
  rw [weightedDirichletEnergy_eq_half_tsum hrev]
  exact mul_nonneg (by norm_num) (tsum_nonneg fun x ↦ tsum_nonneg fun y ↦
    mul_nonneg (mul_nonneg (hπ x) (transProb_nonneg κ x y)) (sq_nonneg _))

/-- Finite-set restriction bound for `weightedDirichletEnergy`. -/
theorem half_sum_sq_sub_le_weightedDirichletEnergy (hπ : ∀ x, 0 ≤ π x)
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x) (f : α →₀ ℝ) (s : Finset α) :
    (1 / 2) * ∑ x ∈ s, ∑ y ∈ s, π x * κ.transProb x y * (f x - f y) ^ 2 ≤
      κ.weightedDirichletEnergy π f := by
  rw [weightedDirichletEnergy_eq_half_tsum hrev]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun x _ ↦
    (summable_dirichlet_inner π f x).sum_le_tsum s fun y _ ↦
      mul_nonneg (mul_nonneg (hπ x) (transProb_nonneg κ x y)) (sq_nonneg _)).trans
    ((summable_dirichlet_outer hrev f).sum_le_tsum s fun x _ ↦ tsum_nonneg fun y ↦
      mul_nonneg (mul_nonneg (hπ x) (transProb_nonneg κ x y)) (sq_nonneg _))) (by norm_num)

/-- Edge-conductance comparison for Dirichlet energies of two reversible Markov kernels. -/
theorem weightedDirichletEnergy_mono_edge {κ₁ κ₂ : Kernel α α} [IsMarkovKernel κ₁]
    [IsMarkovKernel κ₂] {π₁ π₂ : α → ℝ}
    (hrev₁ : ∀ x y, π₁ x * κ₁.transProb x y = π₁ y * κ₁.transProb y x)
    (hrev₂ : ∀ x y, π₂ x * κ₂.transProb x y = π₂ y * κ₂.transProb y x)
    {C : ℝ} (hedge : ∀ x y, π₁ x * κ₁.transProb x y ≤ C * (π₂ x * κ₂.transProb x y))
    (f : α →₀ ℝ) :
    κ₁.weightedDirichletEnergy π₁ f ≤ C * κ₂.weightedDirichletEnergy π₂ f := by
  rw [weightedDirichletEnergy_eq_half_tsum hrev₁, weightedDirichletEnergy_eq_half_tsum hrev₂,
    mul_left_comm C (1 / 2)]
  refine mul_le_mul_of_nonneg_left (by
    rw [← tsum_mul_left]
    refine (summable_dirichlet_outer hrev₁ f).tsum_le_tsum (fun x ↦ ?_)
      ((summable_dirichlet_outer hrev₂ f).mul_left C)
    rw [← tsum_mul_left]
    exact (summable_dirichlet_inner π₁ f x).tsum_le_tsum
      (fun y ↦ by linarith [mul_le_mul_of_nonneg_right (hedge x y) (sq_nonneg (f x - f y))])
      ((summable_dirichlet_inner π₂ f x).mul_left C)) (by norm_num)

end DirichletTsum

end WeightedFinsupp

/-! ### 4. Diagonal $L^2$ identity, monotonicity, and lazy comparisons -/

section DiagonalAndLazy

variable {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
variable {κ : Kernel α α} [IsMarkovKernel κ] {π : α → ℝ}

private lemma sq_tsum_transProb_mul_le {g : α → ℝ}
    (hg : ∀ y, 0 ≤ g y) (z : α) (hsum : Summable (fun y ↦ κ.transProb z y * (g y) ^ 2)) :
    Summable (fun y ↦ κ.transProb z y * g y) ∧
      (∑' y, κ.transProb z y * g y) ^ 2 ≤ ∑' y, κ.transProb z y * (g y) ^ 2 := by
  have hcs := tsum_mul_le_sqrt_mul_sqrt
    (a := fun y ↦ Real.sqrt (κ.transProb z y)) (b := fun y ↦ Real.sqrt (κ.transProb z y) * g y)
    (fun _ ↦ Real.sqrt_nonneg _) (fun y ↦ mul_nonneg (Real.sqrt_nonneg _) (hg y))
    ((summable_transProb κ z).congr fun y ↦ (Real.sq_sqrt (transProb_nonneg κ z y)).symm)
    (hsum.congr fun y ↦ by rw [mul_pow, Real.sq_sqrt (transProb_nonneg κ z y)])
  have hmul : (fun y ↦ Real.sqrt (κ.transProb z y) * (Real.sqrt (κ.transProb z y) * g y)) =
      fun y ↦ κ.transProb z y * g y :=
    funext fun y ↦ by rw [← mul_assoc, Real.mul_self_sqrt (transProb_nonneg κ z y)]
  refine ⟨hmul ▸ hcs.1, ?_⟩
  have h2 := hcs.2; simp_rw [hmul, mul_pow, Real.sq_sqrt (transProb_nonneg κ z _)] at h2
  rw [transProb_tsum_eq_one, Real.sqrt_one, one_mul] at h2
  exact (pow_le_pow_left₀ (tsum_nonneg fun y ↦ mul_nonneg (transProb_nonneg ..) (hg y)) h2 2).trans
    (le_of_eq (Real.sq_sqrt (tsum_nonneg fun y ↦ mul_nonneg (transProb_nonneg ..) (sq_nonneg _))))

/-- Even-step diagonal $L^2$ identity:
$p_{2m}(x, x) / \pi(x) = \sum_y \pi(y) (p_m(x, y) / \pi(y))^2$. -/
theorem transProbPow_two_mul_self_div (hπ : ∀ x, 0 < π x)
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x) (m : ℕ) (x : α) :
    Summable (fun y ↦ π y * (κ.transProbPow m x y / π y) ^ 2) ∧
      κ.transProbPow (2 * m) x x / π x = ∑' y, π y * (κ.transProbPow m x y / π y) ^ 2 := by
  have hpt : ∀ y, κ.transProbPow m x y * κ.transProbPow m y x =
      π x * (π y * (κ.transProbPow m x y / π y) ^ 2) := fun y ↦ by
    field_simp [(hπ y).ne']
    linear_combination κ.transProbPow m x y * transProbPow_reversible hrev m y x
  refine ⟨(((summable_transProbPow_mul κ m m x x).congr hpt).mul_left (π x)⁻¹).congr
    fun _ ↦ by field_simp [(hπ x).ne'], ?_⟩
  rw [two_mul, transProbPow_add]; simp_rw [hpt]
  rw [tsum_mul_left, mul_div_cancel_left₀ _ (hπ x).ne']

/-- Off-diagonal Cauchy–Schwarz inequality for reversible kernels:
$p_{m + n}(x, z) / \pi(z) \le \sqrt{p_{2m}(x, x) / \pi(x)} \sqrt{p_{2n}(z, z) / \pi(z)}$. -/
theorem transProbPow_add_div_le (hπ : ∀ x, 0 < π x)
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x) (m n : ℕ) (x z : α) :
    κ.transProbPow (m + n) x z / π z ≤
      Real.sqrt (κ.transProbPow (2 * m) x x / π x) *
        Real.sqrt (κ.transProbPow (2 * n) z z / π z) := by
  let a : α → ℝ := fun y ↦ Real.sqrt (π y) * (κ.transProbPow m x y / π y)
  let b : α → ℝ := fun y ↦ Real.sqrt (π y) * (κ.transProbPow n z y / π y)
  have ha2 : (fun y ↦ (a y) ^ 2) = fun y ↦ π y * (κ.transProbPow m x y / π y) ^ 2 :=
    funext fun y ↦ by rw [mul_pow, Real.sq_sqrt (hπ y).le]
  have hb2 : (fun y ↦ (b y) ^ 2) = fun y ↦ π y * (κ.transProbPow n z y / π y) ^ 2 :=
    funext fun y ↦ by rw [mul_pow, Real.sq_sqrt (hπ y).le]
  have hm := transProbPow_two_mul_self_div hπ hrev m x
  have hn := transProbPow_two_mul_self_div hπ hrev n z
  have hcs := tsum_mul_le_sqrt_mul_sqrt
    (fun y ↦ mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (transProbPow_nonneg ..) (hπ y).le))
    (fun y ↦ mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (transProbPow_nonneg ..) (hπ y).le))
    (ha2 ▸ hm.1) (hb2 ▸ hn.1)
  have heq : κ.transProbPow (m + n) x z / π z = ∑' y, a y * b y := by
    rw [transProbPow_add, ← tsum_div_const]
    exact tsum_congr fun y ↦ by
      dsimp [a, b]; rw [show Real.sqrt (π y) * (κ.transProbPow m x y / π y) *
        (Real.sqrt (π y) * (κ.transProbPow n z y / π y)) = (Real.sqrt (π y) * Real.sqrt (π y)) *
          (κ.transProbPow m x y / π y * (κ.transProbPow n z y / π y)) by ring,
        Real.mul_self_sqrt (hπ y).le]; field_simp [(hπ y).ne', (hπ z).ne']
      linear_combination κ.transProbPow m x y * transProbPow_reversible hrev n y z
  rw [heq, hm.2, hn.2, ← ha2, ← hb2]; exact hcs.2

private lemma transProbPow_succ_div_eq (hπ : ∀ x, 0 < π x)
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x) (m : ℕ) (x z : α) :
    κ.transProbPow (m + 1) x z / π z = ∑' y, κ.transProb z y * (κ.transProbPow m x y / π y) := by
  rw [transProbPow_add, ← tsum_div_const]
  exact tsum_congr fun y ↦ by
    simp only [transProbPow_one]; field_simp [(hπ y).ne', (hπ z).ne']
    linear_combination κ.transProbPow m x y * hrev y z

private lemma tsum_transProb_sq_eq (hπ : ∀ x, 0 < π x)
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x)
    {g : α → ℝ} (hg2 : Summable (fun y ↦ π y * (g y) ^ 2)) :
    (∀ z, Summable (fun y ↦ π z * κ.transProb z y * (g y) ^ 2)) ∧
      Summable (fun z ↦ ∑' y, π z * κ.transProb z y * (g y) ^ 2) ∧
      ∑' z, ∑' y, π z * κ.transProb z y * (g y) ^ 2 = ∑' y, π y * (g y) ^ 2 := by
  have hcomm := tsum_comm_of_nonneg (f := fun y z ↦ π y * κ.transProb y z * (g y) ^ 2)
    (fun y z ↦ mul_nonneg (mul_nonneg (hπ y).le (transProb_nonneg ..)) (sq_nonneg _))
    (fun y ↦ (((summable_transProb κ y).mul_left (π y)).mul_right ((g y) ^ 2)).congr
      fun _ ↦ by ring)
    (hg2.congr fun y ↦ by rw [tsum_mul_right, tsum_mul_left, transProb_tsum_eq_one, mul_one])
  refine ⟨fun z ↦ (hcomm.1 z).congr fun y ↦ by rw [hrev y z],
    hcomm.2.1.congr fun z ↦ tsum_congr fun y ↦ by rw [hrev y z], ?_⟩
  rw [show (∑' z, ∑' y, π z * κ.transProb z y * (g y) ^ 2) =
      ∑' z, ∑' y, π y * κ.transProb y z * (g y) ^ 2 from
    tsum_congr fun z ↦ tsum_congr fun y ↦ by rw [hrev z y], ← hcomm.2.2]
  exact tsum_congr fun y ↦ by rw [tsum_mul_right, tsum_mul_left, transProb_tsum_eq_one, mul_one]

/-- One-step monotonicity of even-step diagonal return probabilities:
$p_{2(m + 1)}(x, x) \le p_{2m}(x, x)$. -/
theorem transProbPow_two_mul_succ_le (hπ : ∀ x, 0 < π x)
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x) (m : ℕ) (x : α) :
    κ.transProbPow (2 * (m + 1)) x x ≤ κ.transProbPow (2 * m) x x := by
  suffices h : κ.transProbPow (2 * (m + 1)) x x / π x ≤ κ.transProbPow (2 * m) x x / π x from
    (div_le_div_iff_of_pos_right (hπ x)).mp h
  have hm := transProbPow_two_mul_self_div hπ hrev m x
  have hm1 := transProbPow_two_mul_self_div hπ hrev (m + 1) x
  have hts := tsum_transProb_sq_eq hπ hrev hm.1
  rw [hm1.2, hm.2, ← hts.2.2]
  refine hm1.1.tsum_le_tsum (fun z ↦ ?_) hts.2.1
  have hjs := (sq_tsum_transProb_mul_le (fun y ↦ div_nonneg (transProbPow_nonneg ..) (hπ y).le) z
    (((hts.1 z).mul_left (π z)⁻¹).congr fun _ ↦ by field_simp [(hπ z).ne'])).2
  rw [← transProbPow_succ_div_eq hπ hrev m x z] at hjs
  exact (mul_le_mul_of_nonneg_left hjs (hπ z).le).trans
    (le_of_eq (by rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring))

/-- Antitonicity of even-step diagonal return probabilities $m \mapsto p_{2m}(x, x)$. -/
theorem transProbPow_two_mul_anti (hπ : ∀ x, 0 < π x)
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x) (x : α) :
    Antitone (fun m ↦ κ.transProbPow (2 * m) x x) :=
  antitone_nat_of_succ_le fun m ↦ transProbPow_two_mul_succ_le hπ hrev m x

/-- Odd-step diagonal return probabilities satisfy $p_{2m + 1}(x, x) \le p_{2m}(x, x)$. -/
theorem transProbPow_two_mul_add_one_self_le (hπ : ∀ x, 0 < π x)
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x) (m : ℕ) (x : α) :
    κ.transProbPow (2 * m + 1) x x ≤ κ.transProbPow (2 * m) x x := by
  suffices h : κ.transProbPow (2 * m + 1) x x / π x ≤ κ.transProbPow (2 * m) x x / π x from
    (div_le_div_iff_of_pos_right (hπ x)).mp h
  have hcs := transProbPow_add_div_le hπ hrev m (m + 1) x x
  rw [show m + (m + 1) = 2 * m + 1 by omega] at hcs
  have hle := (div_le_div_iff_of_pos_right (hπ x)).mpr (transProbPow_two_mul_succ_le hπ hrev m x)
  exact (hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _))).trans
    (le_of_eq (Real.mul_self_sqrt (div_nonneg (transProbPow_nonneg ..) (hπ x).le)))

/-- Every $k$-step diagonal return probability with $k \ge 2m$ satisfies
$p_k(x, x) \le p_{2m}(x, x)$. -/
theorem transProbPow_self_le_two_mul (hπ : ∀ x, 0 < π x)
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x) {m k : ℕ} (hk : 2 * m ≤ k)
    (x : α) : κ.transProbPow k x x ≤ κ.transProbPow (2 * m) x x := by
  rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
  · exact transProbPow_two_mul_anti hπ hrev x (by omega)
  · exact (transProbPow_two_mul_add_one_self_le hπ hrev r x).trans
      (transProbPow_two_mul_anti hπ hrev x (by omega))

/-- Lower comparison with the standard lazy kernel: $p_{2m}(x, x) \le 2\,q_{2m}(x, x)$. -/
theorem transProbPow_two_mul_le_two_mul_stdLazyKernel (hπ : ∀ x, 0 < π x)
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x) (m : ℕ) (x : α) :
    κ.transProbPow (2 * m) x x ≤ 2 * κ.stdLazyKernel.transProbPow (2 * m) x x := by
  rcases eq_or_ne m 0 with rfl | hm
  · classical simp [transProbPow_zero]
  rw [transProbPow_stdLazyKernel]
  let S := Finset.range (2 * m + 1)
  have heven : 2 * ∑ k ∈ S.filter Even, ((2 * m).choose k : ℝ) = (2 : ℝ) ^ (2 * m) := by
    have hplus : (2 : ℝ) ^ (2 * m) = ∑ k ∈ S, ((2 * m).choose k : ℝ) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, add_pow]; simp [S]
    have hminus : (0 : ℝ) = ∑ k ∈ S, ((2 * m).choose k : ℝ) * (-1 : ℝ) ^ k := by
      have h := add_pow (-1 : ℝ) 1 (2 * m)
      rw [show (-1 : ℝ) + 1 = 0 by norm_num, zero_pow (by omega)] at h; simpa [S, mul_comm] using h
    rw [Finset.mul_sum, Finset.sum_filter, show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 * m) + 0 by ring,
      hplus]; conv_rhs => rw [hminus]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rcases Nat.even_or_odd k with hk | hk
      · rw [ite_eq_left hk, hk.neg_one_pow]; ring
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hk), hk.neg_one_pow]; ring
  have hge : (∑ k ∈ S.filter Even, ((2 * m).choose k : ℝ)) * κ.transProbPow (2 * m) x x ≤
      ∑ k ∈ S, ((2 * m).choose k : ℝ) * κ.transProbPow k x x := by
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum fun k hk ↦ by
      rcases (Finset.mem_filter.mp hk).2 with ⟨r, rfl⟩
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; rw [← two_mul]
      exact mul_le_mul_of_nonneg_left (transProbPow_two_mul_anti hπ hrev x (by omega))
        (Nat.cast_nonneg _)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (transProbPow_nonneg ..))
  have h1 : (1 / 2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (2 * m) = 1 := by rw [← mul_pow]; norm_num
  calc κ.transProbPow (2 * m) x x
      = (1 / 2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (2 * m) * κ.transProbPow (2 * m) x x := by
          rw [h1, one_mul]
    _ = 2 * ((1 / 2 : ℝ) ^ (2 * m) * ((∑ k ∈ S.filter Even, ((2 * m).choose k : ℝ)) *
          κ.transProbPow (2 * m) x x)) := by rw [← heven]; ring
    _ ≤ _ := by gcongr

/-- Upper comparison for the standard lazy kernel via an elementary Chernoff tail bound:
$q_{2m}(x, x) \le e^{-m / 8} + p_{2 \lfloor m / 4 \rfloor}(x, x)$. -/
theorem transProbPow_stdLazyKernel_two_mul_le (hπ : ∀ x, 0 < π x)
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x) (m : ℕ) (x : α) :
    κ.stdLazyKernel.transProbPow (2 * m) x x ≤
      Real.exp (-(m : ℝ) / 8) + κ.transProbPow (2 * (m / 4)) x x := by
  let S := Finset.range (2 * m + 1)
  let w : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (2 * m) * ((2 * m).choose k : ℝ)
  have hw_nn : ∀ k, 0 ≤ w k := fun _ ↦ by positivity
  rw [transProbPow_stdLazyKernel, Finset.mul_sum,
    show ∑ k ∈ S, (1 / 2 : ℝ) ^ (2 * m) * (((2 * m).choose k : ℝ) * κ.transProbPow k x x) =
      ∑ k ∈ S, w k * κ.transProbPow k x x from Finset.sum_congr rfl fun _ _ ↦ by dsimp [w]; ring,
    ← Finset.sum_filter_add_sum_filter_not S (fun k ↦ 2 * k ≤ m)]
  refine add_le_add ?_ ?_
  · have h1 : ∑ k ∈ S.filter (fun k ↦ 2 * k ≤ m), w k * κ.transProbPow k x x ≤
        ∑ k ∈ S, w k * ((2 : ℝ) ^ m * (1 / 4 : ℝ) ^ k) :=
      (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
        ((transProbPow_le_one κ k x x).trans (by
          have hkm : 2 * k ≤ m := (Finset.mem_filter.mp hk).2
          rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity),
            show (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) by rw [pow_mul]; norm_num]
          exact pow_le_pow_right₀ (by norm_num) hkm)) (hw_nn k)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
          mul_nonneg (hw_nn k) (by positivity))
    have h2 : ∑ k ∈ S, w k * ((2 : ℝ) ^ m * (1 / 4 : ℝ) ^ k) = (25 / 32 : ℝ) ^ m := by
      rw [Finset.sum_congr rfl fun k _ ↦ show w k * ((2 : ℝ) ^ m * (1 / 4 : ℝ) ^ k) =
            ((1 / 2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ m) *
            ((1 / 4 : ℝ) ^ k * (1 : ℝ) ^ (2 * m - k) * ((2 * m).choose k : ℝ)) by
          dsimp [w]; simp only [one_pow, mul_one]; ring, ← Finset.mul_sum,
        ← add_pow (1 / 4 : ℝ) 1 (2 * m), show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num,
        pow_mul, pow_mul, ← mul_pow, ← mul_pow]; norm_num
    exact h1.trans (h2.le.trans ((pow_le_pow_left₀ (b := Real.exp (-(1 / 8 : ℝ))) (by norm_num)
      (by linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]) m).trans
      (by rw [← Real.exp_natCast_mul]; exact le_of_eq (congrArg Real.exp (by ring)))))
  · have hsum_one : ∑ k ∈ S, w k = 1 := by
      dsimp [w]; rw [← Finset.mul_sum, ← show (2 : ℝ) ^ (2 * m) = ∑ k ∈ S, ((2 * m).choose k : ℝ)
        by rw [show (2 : ℝ) = 1 + 1 by norm_num, add_pow]; simp [S], ← mul_pow]; norm_num
    have hle1 : ∑ k ∈ S.filter (fun k ↦ ¬ 2 * k ≤ m), w k * κ.transProbPow k x x ≤
        (∑ k ∈ S.filter (fun k ↦ ¬ 2 * k ≤ m), w k) * κ.transProbPow (2 * (m / 4)) x x := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
        (transProbPow_self_le_two_mul hπ hrev (by have := (Finset.mem_filter.mp hk).2; omega) x)
        (hw_nn k)
    exact hle1.trans ((mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦ hw_nn k)
      (transProbPow_nonneg ..)).trans (by rw [hsum_one, one_mul]))

/-- Every $n$-step diagonal return probability is at most twice the $\lfloor n / 2 \rfloor$-step
even diagonal return probability of `stdLazyKernel`. -/
theorem transProbPow_le_two_mul_stdLazyKernel (hπ : ∀ x, 0 < π x)
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x) (n : ℕ) (x : α) :
    κ.transProbPow n x x ≤ 2 * κ.stdLazyKernel.transProbPow (2 * (n / 2)) x x :=
  (transProbPow_self_le_two_mul hπ hrev (by omega) x).trans
    (transProbPow_two_mul_le_two_mul_stdLazyKernel hπ hrev (n / 2) x)

end DiagonalAndLazy

/-! ### 5. Energy telescoping and Direction 1: Diagonal decay $\Rightarrow$ Logarithmic Nash -/

section DecayToNash

variable {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
variable {κ : Kernel α α} [IsMarkovKernel κ] {π : α → ℝ}

private lemma tsum_mul_iterOp_eq
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x) (f : α →₀ ℝ) (j k : ℕ) :
    Summable (fun z ↦ π z * (∑ x ∈ f.support, κ.transProbPow j z x * f x) *
        (∑ y ∈ f.support, κ.transProbPow k z y * f y)) ∧
      ∑' z, π z * (∑ x ∈ f.support, κ.transProbPow j z x * f x) *
          (∑ y ∈ f.support, κ.transProbPow k z y * f y) =
        ∑ x ∈ f.support, ∑ y ∈ f.support, π x * κ.transProbPow (j + k) x y * f x * f y := by
  have hexp : ∀ z, π z * (∑ x ∈ f.support, κ.transProbPow j z x * f x) *
        (∑ y ∈ f.support, κ.transProbPow k z y * f y) =
      ∑ x ∈ f.support, ∑ y ∈ f.support,
        π x * (κ.transProbPow j x z * κ.transProbPow k z y) * f x * f y := fun z ↦ by
    rw [Finset.mul_sum (s := f.support) (a := π z), Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by
        linear_combination -κ.transProbPow k z y * f x * f y * transProbPow_reversible hrev j x z
  have hterm : ∀ x ∈ f.support, ∀ y ∈ f.support,
      Summable (fun z ↦ π x * (κ.transProbPow j x z * κ.transProbPow k z y) * f x * f y) :=
    fun x _ y _ ↦ (((summable_transProbPow_mul κ j k x y).mul_left (π x)).mul_right
      (f x * f y)).congr fun _ ↦ by ring
  have hsum_x : ∀ x ∈ f.support, Summable (fun z ↦ ∑ y ∈ f.support,
      π x * (κ.transProbPow j x z * κ.transProbPow k z y) * f x * f y) :=
    fun x hx ↦ summable_sum (hterm x hx)
  simp_rw [hexp]
  refine ⟨summable_sum hsum_x, ?_⟩
  rw [Summable.tsum_finsetSum hsum_x]
  exact Finset.sum_congr rfl fun x hx ↦ by
    rw [Summable.tsum_finsetSum (hterm x hx)]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [transProbPow_add, ← tsum_mul_left, ← tsum_mul_right, ← tsum_mul_right]

/-- Telescoping energy-ultracontractivity interpolation for any reversible Markov kernel:
if $p_{2m}(z, z) / \pi(z) \le M$ for all $z$, then
$\|f\|_{\ell^2(\pi)}^2 \le M \|f\|_{\ell^1(\pi)}^2 + 2m\,\mathcal{E}_{\kappa, \pi}(f)$. -/
theorem weightedL2NormSq_le_mul_l1_add_dirichlet (hπ : ∀ x, 0 < π x)
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x)
    (f : α →₀ ℝ) (m : ℕ) {M : ℝ} (hM : ∀ z, κ.transProbPow (2 * m) z z / π z ≤ M) :
    weightedL2NormSq π f ≤
      M * (weightedL1Norm π f) ^ 2 + 2 * (m : ℝ) * κ.weightedDirichletEnergy π f := by
  let a : ℕ → ℝ := fun r ↦
    ∑ x ∈ f.support, ∑ y ∈ f.support, π x * κ.transProbPow r x y * f x * f y
  have ha0 : a 0 = weightedL2NormSq π f := by
    classical
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp_rw [show ∀ y, π x * κ.transProbPow 0 x y * f x * f y =
      if x = y then π x * (f x) ^ 2 else 0 from fun y ↦ by
        rw [transProbPow_zero]; split_ifs with hxy <;> [subst hxy; skip] <;> ring]
    rw [Finset.sum_ite_eq, ite_eq_left hx]
  have ha1 : a 0 - a 1 = κ.weightedDirichletEnergy π f := by
    rw [ha0, weightedDirichletEnergy_def]; dsimp [a]; simp only [transProbPow_one]
  have hconv : ∀ j k : ℕ, 0 ≤ a (2 * j) - 2 * a (j + k) + a (2 * k) := fun j k ↦ by
    have hjj := tsum_mul_iterOp_eq hrev f j j
    have hjk := tsum_mul_iterOp_eq hrev f j k
    have hkk := tsum_mul_iterOp_eq hrev f k k
    have hsum : a (2 * j) - 2 * a (j + k) + a (2 * k) =
        ∑' z, π z * ((∑ x ∈ f.support, κ.transProbPow j z x * f x) -
          (∑ y ∈ f.support, κ.transProbPow k z y * f y)) ^ 2 := by
      dsimp [a]
      rw [two_mul j, two_mul k, ← hjj.2, ← hjk.2, ← hkk.2, ← tsum_mul_left,
        ← hjj.1.tsum_sub (hjk.1.mul_left 2), ← (hjj.1.sub (hjk.1.mul_left 2)).tsum_add hkk.1]
      exact tsum_congr fun _ ↦ by ring
    rw [hsum]; exact tsum_nonneg fun z ↦ mul_nonneg (hπ z).le (sq_nonneg _)
  have hstep0 : a 0 - a 2 ≤ 2 * (a 0 - a 1) := by linarith [hconv 0 1]
  have hdec : ∀ k : ℕ, a (2 * k) - a (2 * (k + 1)) ≤ a 0 - a 2 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hc := hconv k (k + 2); rw [show k + (k + 2) = 2 * (k + 1) by omega] at hc; linarith
  have htele : a 0 - a (2 * m) ≤ (m : ℝ) * (a 0 - a 2) := by
    rw [← Finset.sum_range_sub' (fun k ↦ a (2 * k)) m]
    exact (Finset.sum_le_sum fun k _ ↦ hdec k).trans (by simp; ring_nf; rfl)
  have ha2m : a (2 * m) ≤ M * (weightedL1Norm π f) ^ 2 := by
    have hdiag : ∀ x y, κ.transProbPow (2 * m) x y / π y ≤ M := fun x y ↦ by
      have hcs := transProbPow_add_div_le hπ hrev m m x y; rw [← two_mul] at hcs
      exact (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt (hM x)) (Real.sqrt_le_sqrt (hM y))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans (le_of_eq (Real.mul_self_sqrt
          ((div_nonneg (transProbPow_nonneg ..) (hπ x).le).trans (hM x))))
    have hsum_le : a (2 * m) ≤
        ∑ x ∈ f.support, ∑ y ∈ f.support, M * ((π x * |f x|) * (π y * |f y|)) :=
      Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by
        rw [show π x * κ.transProbPow (2 * m) x y * f x * f y =
          (κ.transProbPow (2 * m) x y / π y) * (π x * f x * (π y * f y)) by
          field_simp [(hπ y).ne']]
        have habs : π x * f x * (π y * f y) ≤ (π x * |f x|) * (π y * |f y|) := by
          simpa [abs_mul, abs_of_pos (hπ x), abs_of_pos (hπ y)] using
            le_abs_self (π x * f x * (π y * f y))
        exact (mul_le_mul_of_nonneg_left habs
          (div_nonneg (transProbPow_nonneg ..) (hπ y).le)).trans
          (mul_le_mul_of_nonneg_right (hdiag x y) (mul_nonneg
            (mul_nonneg (hπ x).le (abs_nonneg _)) (mul_nonneg (hπ y).le (abs_nonneg _))))
    exact hsum_le.trans (le_of_eq (by
      rw [weightedL1Norm_def, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]))
  nlinarith [mul_le_mul_of_nonneg_left hstep0 (Nat.cast_nonneg m)]

private lemma rpow_log_le_mul_sqrt {γ y : ℝ} (hγ : 0 ≤ γ) (hy : 1 ≤ y) :
    (Real.log y) ^ γ ≤ (2 * γ + 1) ^ γ * Real.sqrt y := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · simp [Real.one_le_sqrt.mpr hy]
  · have hy_pos : 0 < y := by linarith
    have hlog := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos (1 / (2 * γ)))).trans
      (by linarith : y ^ (1 / (2 * γ)) - 1 ≤ y ^ (1 / (2 * γ)))
    rw [Real.log_rpow hy_pos] at hlog
    have hle : Real.log y ≤ (2 * γ + 1) * y ^ (1 / (2 * γ)) := by
      have h1 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * γ by linarith)
      rw [← mul_assoc, mul_one_div_cancel (by linarith), one_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hy_pos.le _))
    exact (Real.rpow_le_rpow (Real.log_nonneg hy) hle hγ_pos.le).trans (le_of_eq (by
      rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hy_pos.le _),
        ← Real.rpow_mul hy_pos.le, show 1 / (2 * γ) * γ = 1 / 2 by field_simp, Real.sqrt_eq_rpow]))

private lemma logNash_of_energy_interp (hπ : ∀ x, 0 < π x)
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x)
    {C γ M A : ℝ} (hC : 0 < C) (hγ : 0 ≤ γ) (hM : 0 < M) (hA : 0 < A)
    (hinterp : ∀ f : α →₀ ℝ, ∀ m : ℕ, 1 ≤ m →
      weightedL2NormSq π f ≤
        C / ((m : ℝ) * (Real.log ((m : ℝ) + 1)) ^ γ) * (weightedL1Norm π f) ^ 2 +
          A * (m : ℝ) * κ.weightedDirichletEnergy π f) :
    ∃ c > 0, ∀ f : α →₀ ℝ, f ≠ 0 →
      weightedL2NormSq π f ≤ M * (weightedL1Norm π f) ^ 2 →
      c * ((weightedL2NormSq π f) ^ 2 / (weightedL1Norm π f) ^ 2) *
          (Real.log (2 + M * (weightedL1Norm π f) ^ 2 / weightedL2NormSq π f)) ^ γ ≤
        κ.weightedDirichletEnergy π f := by
  let K : ℝ := max (3 * M * (2 * γ + 1) ^ γ) (2 ^ γ * (2 * C))
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨1 / (4 * A * K), by positivity, fun f hf hle ↦ ?_⟩
  let L1 := weightedL1Norm π f; let L2 := weightedL2NormSq π f
  let E := κ.weightedDirichletEnergy π f
  have hl1 : 0 < L1 := weightedL1Norm_pos hπ hf
  have hl2 : 0 < L2 := weightedL2NormSq_pos hπ hf
  have hE_nn : 0 ≤ E := weightedDirichletEnergy_nonneg (fun x ↦ (hπ x).le) hrev f
  let u : ℝ := L2 / L1 ^ 2
  have hu_pos : 0 < u := div_pos hl2 (sq_pos_of_pos hl1)
  have hu_le : u ≤ M := (div_le_iff₀ (sq_pos_of_pos hl1)).mpr hle
  let y : ℝ := 2 + M / u
  have hy3 : 3 ≤ y := by linarith [(one_le_div hu_pos).mpr hu_le]
  have hlog_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hpow_pos : 0 < (Real.log y) ^ γ := Real.rpow_pos_of_pos hlog_pos γ
  let R : ℝ := K / (u * (Real.log y) ^ γ)
  have hR_ge_sqrt : Real.sqrt y ≤ R := by
    have h3Mu : y ≤ 3 * M / u := by
      dsimp [y]; linarith [(one_le_div hu_pos).mpr hu_le, show 3 * M / u = 3 * (M / u) by ring]
    rw [le_div_iff₀ (mul_pos hu_pos hpow_pos)]
    exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (rpow_log_le_mul_sqrt hγ (by linarith)) hu_pos.le) (Real.sqrt_nonneg _)).trans
      (le_of_eq (by rw [show Real.sqrt y * (u * ((2 * γ + 1) ^ γ * Real.sqrt y)) =
        u * (Real.sqrt y * Real.sqrt y) * (2 * γ + 1) ^ γ by ring,
        Real.mul_self_sqrt (by linarith)]))).trans
      (((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3Mu hu_pos.le)
        (by positivity)).trans (le_of_eq (by field_simp [hu_pos.ne']))).trans (le_max_left _ _))
  have hR_ge1 : 1 ≤ R := (Real.one_le_sqrt.mpr (by linarith)).trans hR_ge_sqrt
  let m : ℕ := ⌈R⌉₊
  have hm_ge : R ≤ (m : ℝ) := Nat.le_ceil R
  have hm1 : 1 ≤ m := by exact_mod_cast (hR_ge1.trans hm_ge)
  have hm_le : (m : ℝ) ≤ 2 * R := by linarith [Nat.ceil_lt_add_one (show 0 ≤ R by linarith)]
  have hdenom : 2 * C / u ≤ (m : ℝ) * (Real.log ((m : ℝ) + 1)) ^ γ := by
    have hpow_m : (1 / 2 : ℝ) ^ γ * (Real.log y) ^ γ ≤ (Real.log ((m : ℝ) + 1)) ^ γ := by
      rw [← Real.mul_rpow (by norm_num) hlog_pos.le]
      exact Real.rpow_le_rpow (by positivity) (by
        rw [show (1 / 2) * Real.log y = Real.log (Real.sqrt y) by
          rw [Real.log_sqrt (by linarith)]; ring]
        exact Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) (by linarith)) hγ
    calc 2 * C / u = (1 / 2 : ℝ) ^ γ * (2 ^ γ * (2 * C)) / u := by
            rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      _ ≤ (1 / 2 : ℝ) ^ γ * K / u := by gcongr; exact le_max_right _ _
      _ = R * ((1 / 2 : ℝ) ^ γ * (Real.log y) ^ γ) := by
            dsimp [R]; field_simp [hu_pos.ne', hpow_pos.ne']
      _ ≤ (m : ℝ) * (Real.log ((m : ℝ) + 1)) ^ γ :=
            mul_le_mul hm_ge hpow_m (by positivity) (by linarith)
  have hfirst : C / ((m : ℝ) * (Real.log ((m : ℝ) + 1)) ^ γ) ≤ u / 2 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hdenom) (by norm_num)]
    have := mul_le_mul_of_nonneg_left hdenom hu_pos.le
    rw [mul_div_cancel₀ _ hu_pos.ne'] at this; linarith
  have hu_step : u ≤ C / ((m : ℝ) * (Real.log ((m : ℝ) + 1)) ^ γ) + A * (m : ℝ) * (E / L1 ^ 2) := by
    have hi : L2 ≤ C / ((m : ℝ) * (Real.log ((m : ℝ) + 1)) ^ γ) * L1 ^ 2 + A * (m : ℝ) * E :=
      hinterp f m hm1
    dsimp [u]; rw [div_le_iff₀ (sq_pos_of_pos hl1)]
    exact hi.trans (le_of_eq (by field_simp [hl1.ne']))
  have hu2 : u / 2 ≤ 2 * A * R * (E / L1 ^ 2) := by
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le hA.le)
      (div_nonneg hE_nn (sq_nonneg L1))]
  have hgoal : u / 2 * (u * (Real.log y) ^ γ) ≤ 2 * A * K * (E / L1 ^ 2) :=
    (mul_le_mul_of_nonneg_right hu2 (mul_nonneg hu_pos.le hpow_pos.le)).trans
      (le_of_eq (by dsimp [R]; field_simp [hu_pos.ne', hpow_pos.ne']))
  have hmul := mul_le_mul_of_nonneg_right hgoal (sq_nonneg L1)
  rw [mul_assoc (2 * A * K), div_mul_cancel₀ _ (sq_pos_of_pos hl1).ne',
    show y = 2 + M * L1 ^ 2 / L2 by dsimp [y, u]; field_simp [hl1.ne', hl2.ne']] at hmul
  change 1 / (4 * A * K) * (L2 ^ 2 / L1 ^ 2) * (Real.log (2 + M * L1 ^ 2 / L2)) ^ γ ≤ E
  rw [show 1 / (4 * A * K) * (L2 ^ 2 / L1 ^ 2) * (Real.log (2 + M * L1 ^ 2 / L2)) ^ γ =
      (u / 2 * (u * (Real.log (2 + M * L1 ^ 2 / L2)) ^ γ) * L1 ^ 2) / (2 * A * K) by
      dsimp [u]; field_simp [hl1.ne']; ring, div_le_iff₀ (by positivity : 0 < 2 * A * K)]
  linarith

/-- **Coulhon–Grigor'yan–Tessera (Direction 1)**: Logarithmic on-diagonal decay
$p_n(x, x) / \pi(x) \le C / (n (\log(n + 1))^\gamma)$ implies the logarithmic discrete
$L^1$–$L^2$ Nash inequality on `α →₀ ℝ`. -/
theorem logNash_of_transProbPow_diag_le (hπ : ∀ x, 0 < π x)
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x)
    {C γ M : ℝ} (hC : 0 < C) (hγ : 0 ≤ γ) (hM : 0 < M)
    (hdiag : ∀ x : α, ∀ n : ℕ, 1 ≤ n →
      κ.transProbPow n x x / π x ≤ C / ((n : ℝ) * (Real.log ((n : ℝ) + 1)) ^ γ)) :
    ∃ c > 0, ∀ f : α →₀ ℝ, f ≠ 0 →
      weightedL2NormSq π f ≤ M * (weightedL1Norm π f) ^ 2 →
      c * ((weightedL2NormSq π f) ^ 2 / (weightedL1Norm π f) ^ 2) *
          (Real.log (2 + M * (weightedL1Norm π f) ^ 2 / weightedL2NormSq π f)) ^ γ ≤
        κ.weightedDirichletEnergy π f :=
  logNash_of_energy_interp hπ hrev hC hγ hM (by norm_num : (0 : ℝ) < 2) fun f m hm ↦
    weightedL2NormSq_le_mul_l1_add_dirichlet hπ hrev f m fun z ↦ by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log ((m : ℝ) + 1) := Real.log_pos (by linarith)
      exact (hdiag z (2 * m) (by omega)).trans (div_le_div_of_nonneg_left hC.le (by positivity) (by
        push_cast; exact mul_le_mul (by linarith)
          (Real.rpow_le_rpow hlog_pos.le (Real.log_le_log (by linarith) (by linarith)) hγ)
          (by positivity) (by linarith)))

/-- Lazy-kernel version of Direction 1: logarithmic even-step diagonal decay of `stdLazyKernel`
implies the logarithmic discrete $L^1$–$L^2$ Nash inequality for $\kappa$. -/
theorem logNash_of_stdLazyKernel_diag_le (hπ : ∀ x, 0 < π x)
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x)
    {C γ M : ℝ} (hC : 0 < C) (hγ : 0 ≤ γ) (hM : 0 < M)
    (hdiag : ∀ x : α, ∀ m : ℕ, 1 ≤ m →
      κ.stdLazyKernel.transProbPow (2 * m) x x / π x ≤
        C / ((m : ℝ) * (Real.log ((m : ℝ) + 1)) ^ γ)) :
    ∃ c > 0, ∀ f : α →₀ ℝ, f ≠ 0 →
      weightedL2NormSq π f ≤ M * (weightedL1Norm π f) ^ 2 →
      c * ((weightedL2NormSq π f) ^ 2 / (weightedL1Norm π f) ^ 2) *
          (Real.log (2 + M * (weightedL1Norm π f) ^ 2 / weightedL2NormSq π f)) ^ γ ≤
        κ.weightedDirichletEnergy π f :=
  logNash_of_energy_interp hπ hrev hC hγ hM zero_lt_one fun f m hm ↦ by
    have hL2 := weightedL2NormSq_le_mul_l1_add_dirichlet hπ
      (transProb_stdLazyKernel_reversible hrev) f m (fun z ↦ hdiag z m hm)
    rw [weightedDirichletEnergy_stdLazyKernel] at hL2; linarith

end DecayToNash

/-! ### 6. Lazy dissipation, truncation, discrete ODEs, and Direction 2: Nash $\Rightarrow$ Decay -/

section NashToDecay

variable {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
variable {κ : Kernel α α} [IsMarkovKernel κ] {π : α → ℝ}

private lemma lazy_dissipation_dominates_dirichlet (hπ : ∀ x, 0 < π x)
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x)
    (m : ℕ) (x : α) (h : α →₀ ℝ)
    (hlip : ∀ y z, |h y - h z| ≤
      |κ.stdLazyKernel.transProbPow m x y / π y - κ.stdLazyKernel.transProbPow m x z / π z|) :
    κ.weightedDirichletEnergy π h ≤
      2 * (κ.stdLazyKernel.transProbPow (2 * m) x x / π x -
        κ.stdLazyKernel.transProbPow (2 * (m + 1)) x x / π x) := by
  have hrev_q := transProb_stdLazyKernel_reversible hrev
  let g : α → ℝ := fun y ↦ κ.stdLazyKernel.transProbPow m x y / π y
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ div_nonneg (transProbPow_nonneg ..) (hπ y).le
  have hm := transProbPow_two_mul_self_div hπ hrev_q m x
  have hm1 := transProbPow_two_mul_self_div hπ hrev_q (m + 1) x
  have hts := tsum_transProb_sq_eq hπ hrev hm.1
  let Pg : α → ℝ := fun z ↦ ∑' y, κ.transProb z y * g y
  have hPg_js : ∀ z, Summable (fun y ↦ κ.transProb z y * g y) ∧
      (Pg z) ^ 2 ≤ ∑' y, κ.transProb z y * (g y) ^ 2 := fun z ↦
    sq_tsum_transProb_mul_le hg_nn z
      (((hts.1 z).mul_left (π z)⁻¹).congr fun _ ↦ by dsimp [g]; field_simp [(hπ z).ne'])
  have hPg_sq_le : ∀ z, π z * (Pg z) ^ 2 ≤ ∑' y, π z * κ.transProb z y * (g y) ^ 2 := fun z ↦
    (mul_le_mul_of_nonneg_left (hPg_js z).2 (hπ z).le).trans
      (le_of_eq (by rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring))
  have hQg_eq : ∀ z, κ.stdLazyKernel.transProbPow (m + 1) x z / π z =
      (1 / 2) * g z + (1 / 2) * Pg z := fun z ↦ by
    classical
    rw [transProbPow_succ_div_eq hπ hrev_q m x z]
    change ∑' y, κ.stdLazyKernel.transProb z y * g y = _
    have hsplit : ∀ y, κ.stdLazyKernel.transProb z y * g y =
        (if y = z then (1 / 2) * g z else 0) + (1 / 2) * (κ.transProb z y * g y) := fun y ↦ by
      by_cases hyz : y = z
      · subst hyz; simp [transProb_stdLazyKernel]; ring
      · simp [transProb_stdLazyKernel, hyz, Ne.symm hyz]; ring
    simp_rw [hsplit]
    have h1 : Summable (fun y ↦ if y = z then (1 / 2) * g z else 0) :=
      summable_of_ne_finset_zero (s := {z}) fun y hy ↦ ite_eq_right (Finset.mem_singleton.not.mp hy)
    rw [h1.tsum_add ((hPg_js z).1.mul_left (1 / 2)), tsum_ite_eq, tsum_mul_left]
  have hI_sum : Summable (fun z ↦ π z * g z * Pg z) :=
    Summable.of_nonneg_of_le (fun z ↦ mul_nonneg (mul_nonneg (hπ z).le (hg_nn z))
      (tsum_nonneg fun y ↦ mul_nonneg (transProb_nonneg κ z y) (hg_nn y))) (fun z ↦ by
        nlinarith [mul_le_mul_of_nonneg_left (show g z * Pg z ≤ (1 / 2) * ((g z) ^ 2 + (Pg z) ^ 2)
          by nlinarith [sq_nonneg (g z - Pg z)]) (hπ z).le, hPg_sq_le z])
      ((hm.1.add hts.2.1).mul_left (1 / 2 : ℝ))
  have hu_bound : κ.stdLazyKernel.transProbPow (2 * (m + 1)) x x / π x ≤
      (1 / 2) * (κ.stdLazyKernel.transProbPow (2 * m) x x / π x) +
        (1 / 2) * ∑' z, π z * g z * Pg z := by
    rw [hm1.2]
    have hR := hm1.1.tsum_le_tsum (fun z ↦ by rw [hQg_eq z]; nlinarith [hPg_sq_le z])
      (((hm.1.mul_left (1 / 4)).add (hI_sum.mul_left (1 / 2))).add (hts.2.1.mul_left (1 / 4)))
    rw [((hm.1.mul_left (1 / 4)).add (hI_sum.mul_left (1 / 2))).tsum_add (hts.2.1.mul_left (1 / 4)),
      (hm.1.mul_left (1 / 4)).tsum_add (hI_sum.mul_left (1 / 2)),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, hts.2.2, ← hm.2] at hR; linarith
  have hEg_inner : ∀ z, Summable (fun y ↦ π z * κ.transProb z y * (g z - g y) ^ 2) ∧
      ∑' y, π z * κ.transProb z y * (g z - g y) ^ 2 =
        π z * (g z) ^ 2 + (∑' y, π z * κ.transProb z y * (g y) ^ 2) - 2 * (π z * g z * Pg z) :=
    fun z ↦ by
      have hs1 := (summable_transProb κ z).mul_left (π z * (g z) ^ 2)
      have hs2 := ((hPg_js z).1.mul_left (π z * g z)).mul_left (-2)
      have heq : (fun y ↦ π z * κ.transProb z y * (g z - g y) ^ 2) =
          fun y ↦ (π z * (g z) ^ 2 * κ.transProb z y + π z * κ.transProb z y * (g y) ^ 2) +
            -2 * (π z * g z * (κ.transProb z y * g y)) := funext fun _ ↦ by ring
      refine ⟨heq ▸ (hs1.add (hts.1 z)).add hs2, ?_⟩
      rw [heq, (hs1.add (hts.1 z)).tsum_add hs2, hs1.tsum_add (hts.1 z), tsum_mul_left,
        transProb_tsum_eq_one, mul_one, tsum_mul_left, tsum_mul_left]; ring
  have hEg_outer : Summable (fun z ↦ ∑' y, π z * κ.transProb z y * (g z - g y) ^ 2) ∧
      (1 / 2) * ∑' z, ∑' y, π z * κ.transProb z y * (g z - g y) ^ 2 =
        κ.stdLazyKernel.transProbPow (2 * m) x x / π x - ∑' z, π z * g z * Pg z := by
    simp_rw [(hEg_inner _).2]
    refine ⟨(hm.1.add hts.2.1).sub (hI_sum.mul_left 2), ?_⟩
    rw [(hm.1.add hts.2.1).tsum_sub (hI_sum.mul_left 2), hm.1.tsum_add hts.2.1,
      tsum_mul_left, hts.2.2, ← hm.2]; ring
  have hEh_le : κ.weightedDirichletEnergy π h ≤
      (1 / 2) * ∑' z, ∑' y, π z * κ.transProb z y * (g z - g y) ^ 2 := by
    rw [weightedDirichletEnergy_eq_half_tsum hrev]
    exact mul_le_mul_of_nonneg_left ((summable_dirichlet_outer hrev h).tsum_le_tsum (fun z ↦
      (summable_dirichlet_inner π h z).tsum_le_tsum (fun y ↦ mul_le_mul_of_nonneg_left
        (by rw [← sq_abs (h z - h y), ← sq_abs (g z - g y)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hlip z y) 2)
        (mul_nonneg (hπ z).le (transProb_nonneg ..))) (hEg_inner z).1) hEg_outer.1) (by norm_num)
  linarith [hEg_outer.2]

private lemma exists_truncation_witness {M : ℝ} (hM : 0 < M) (hπ_lb : ∀ x, 1 / M ≤ π x)
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x) (m : ℕ) (x : α) :
    let u := κ.stdLazyKernel.transProbPow (2 * m) x x / π x
    0 < u ∧ u ≤ M ∧ ∃ h : α →₀ ℝ, h ≠ 0 ∧ weightedL1Norm π h ≤ 1 ∧
      u / 2 ≤ weightedL2NormSq π h ∧ weightedL2NormSq π h ≤ u ∧
      κ.weightedDirichletEnergy π h ≤
        2 * (u - κ.stdLazyKernel.transProbPow (2 * (m + 1)) x x / π x) := by
  have hπ : ∀ y, 0 < π y := fun y ↦ lt_of_lt_of_le (by positivity) (hπ_lb y)
  have hrev_q := transProb_stdLazyKernel_reversible hrev
  let g : α → ℝ := fun y ↦ κ.stdLazyKernel.transProbPow m x y / π y
  let u : ℝ := κ.stdLazyKernel.transProbPow (2 * m) x x / π x
  have hu_pos : 0 < u := div_pos (by
    rw [transProbPow_stdLazyKernel]
    exact mul_pos (by positivity) (lt_of_lt_of_le (by classical simp [transProbPow_zero])
      (Finset.single_le_sum (f := fun k ↦ ((2 * m).choose k : ℝ) * κ.transProbPow k x x)
        (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (transProbPow_nonneg ..))
        (Finset.mem_range.mpr (Nat.succ_pos _))))) (hπ x)
  have hu_le : u ≤ M :=
    (div_le_div₀ zero_le_one (transProbPow_le_one ..) (by positivity) (hπ_lb x)).trans
      (le_of_eq (one_div_one_div M))
  let ε : ℝ := u / 4
  have hε_pos : 0 < ε := by positivity
  have hpg : ∀ y, π y * g y = κ.stdLazyKernel.transProbPow m x y := fun y ↦ by
    dsimp [g]; field_simp [(hπ y).ne']
  have hfin : (Function.support fun y ↦ max (g y - ε) 0).Finite := by
    have hev := (summable_transProbPow κ.stdLazyKernel m x).tendsto_cofinite_zero.eventually
      (gt_mem_nhds (by positivity : 0 < (1 / M) * ε))
    refine (Filter.mem_cofinite.mp hev).subset fun y hy ↦ ?_
    simp only [Function.mem_support, ne_eq, max_eq_right_iff, not_le, sub_pos] at hy
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    rw [← hpg y]; exact mul_le_mul (hπ_lb y) hy.le hε_pos.le (hπ y).le
  let h : α →₀ ℝ := Finsupp.ofSupportFinite (fun y ↦ max (g y - ε) 0) hfin
  have hh_nn : ∀ y, 0 ≤ h y := fun _ ↦ le_max_right _ _
  have hh_le : ∀ y, h y ≤ g y := fun y ↦
    max_le (by linarith) (div_nonneg (transProbPow_nonneg ..) (hπ y).le)
  have hl1 : weightedL1Norm π h ≤ 1 := by
    calc weightedL1Norm π h = ∑ y ∈ h.support, π y * h y :=
          Finset.sum_congr rfl fun y _ ↦ by rw [abs_of_nonneg (hh_nn y)]
      _ ≤ ∑ y ∈ h.support, κ.stdLazyKernel.transProbPow m x y := Finset.sum_le_sum fun y _ ↦ by
          rw [← hpg y]; exact mul_le_mul_of_nonneg_left (hh_le y) (hπ y).le
      _ ≤ ∑' y, κ.stdLazyKernel.transProbPow m x y :=
          (summable_transProbPow _ m x).sum_le_tsum h.support fun _ _ ↦ transProbPow_nonneg ..
      _ = 1 := transProbPow_tsum_eq_one _ m x
  have hm := transProbPow_two_mul_self_div hπ hrev_q m x
  have hh_sum : Summable (fun y ↦ π y * (h y) ^ 2) :=
    summable_of_ne_finset_zero (s := h.support) fun _ hy ↦ by
      simp [Finsupp.notMem_support_iff.mp hy]
  have hL2_eq : weightedL2NormSq π h = ∑' y, π y * (h y) ^ 2 :=
    (tsum_eq_sum fun _ hy ↦ by simp [Finsupp.notMem_support_iff.mp hy]).symm
  have hL2_le : weightedL2NormSq π h ≤ u := by
    rw [hL2_eq, show u = ∑' y, π y * (g y) ^ 2 from hm.2]
    exact hh_sum.tsum_le_tsum (fun y ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hh_nn y) (hh_le y) 2) (hπ y).le) hm.1
  have hL2_ge : u / 2 ≤ weightedL2NormSq π h := by
    have hdiff : u - weightedL2NormSq π h ≤ 2 * ε := by
      rw [hL2_eq, show u = ∑' y, π y * (g y) ^ 2 from hm.2, ← hm.1.tsum_sub hh_sum]
      exact ((hm.1.sub hh_sum).tsum_le_tsum (fun y ↦ by
        have hgn : 0 ≤ g y := div_nonneg (transProbPow_nonneg ..) (hπ y).le
        have hpt : (g y) ^ 2 - (h y) ^ 2 ≤ 2 * ε * g y := by
          change (g y) ^ 2 - (max (g y - ε) 0) ^ 2 ≤ 2 * ε * g y
          cases le_total (g y) ε with
          | inl hle => rw [max_eq_right (by linarith)]; nlinarith
          | inr hge => rw [max_eq_left (by linarith)]; nlinarith
        have := mul_le_mul_of_nonneg_left hpt (hπ y).le
        rw [show π y * (2 * ε * g y) = 2 * ε * (π y * g y) by ring, hpg y] at this; linarith)
        ((summable_transProbPow _ m x).mul_left (2 * ε))).trans
        (le_of_eq (by rw [tsum_mul_left, transProbPow_tsum_eq_one, mul_one]))
    dsimp [ε] at hdiff; linarith
  have hlip : ∀ y z, |h y - h z| ≤ |g y - g z| := fun y z ↦ by
    change |max (g y - ε) 0 - max (g z - ε) 0| ≤ |g y - g z|
    exact (abs_max_sub_max_le_abs (g y - ε) (g z - ε) 0).trans (by rw [sub_sub_sub_cancel_right])
  exact ⟨hu_pos, hu_le, h, fun h0 ↦ by rw [h0, weightedL2NormSq_zero] at hL2_ge; linarith,
    hl1, hL2_ge, hL2_le, lazy_dissipation_dominates_dirichlet hπ hrev m x h hlip⟩

private lemma exists_log_scale_lower {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ c₀ > 0, ∀ A : ℝ, 1 ≤ A → ∀ t : ℝ, 0 < t → t ≤ 1 →
      c₀ * (Real.log (2 + A)) ^ γ ≤ (1 / t) * (Real.log (2 + A * t)) ^ γ := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · exact ⟨1, zero_lt_one, fun _ _ t ht ht1 ↦ by simpa using (one_le_div ht).mpr ht1⟩
  · let c₀ : ℝ := min ((1 / 2) ^ γ) ((Real.log 2 / (2 * γ + 1)) ^ γ)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨c₀, lt_min (by positivity) (by positivity), fun A hA t ht ht1 ↦ ?_⟩
    let y : ℝ := 2 + A
    have hlog_y : 0 < Real.log y := Real.log_pos (by linarith)
    by_cases hcase : 1 / Real.sqrt y ≤ t
    · have harg : Real.sqrt y ≤ 2 + A * t := by
        have h1 : Real.sqrt y = (1 / Real.sqrt y) * y := by
          rw [one_div_mul_eq_div, eq_div_iff (Real.sqrt_pos.mpr (by linarith)).ne',
            Real.mul_self_sqrt (by linarith)]
        have h2 := mul_le_mul_of_nonneg_right hcase (show 0 ≤ y by linarith)
        dsimp [y] at h2 ⊢; nlinarith
      have hlog : (1 / 2) * Real.log y ≤ Real.log (2 + A * t) := by
        rw [show (1 / 2) * Real.log y = Real.log (Real.sqrt y) by
          rw [Real.log_sqrt (by linarith)]; ring]
        exact Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) harg
      exact ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (le_of_eq (Real.mul_rpow (by norm_num) hlog_y.le).symm)).trans
        ((Real.rpow_le_rpow (by positivity) hlog hγ_pos.le).trans
          (le_mul_of_one_le_left (Real.rpow_nonneg (Real.log_nonneg (by nlinarith)) γ)
            ((one_le_div ht).mpr ht1)))
    · push Not at hcase
      have hinv : Real.sqrt y ≤ 1 / t := (le_div_iff₀ ht).mpr (by
        have := mul_le_mul_of_nonneg_left hcase.le (Real.sqrt_nonneg y)
        rwa [mul_one_div_cancel (Real.sqrt_pos.mpr (by linarith)).ne'] at this)
      calc c₀ * (Real.log y) ^ γ
          ≤ (Real.log 2 / (2 * γ + 1)) ^ γ * ((2 * γ + 1) ^ γ * Real.sqrt y) :=
            mul_le_mul (min_le_right _ _) (rpow_log_le_mul_sqrt hγ_pos.le (by linarith))
              (by positivity) (by positivity)
        _ = Real.sqrt y * (Real.log 2) ^ γ := by
            rw [Real.div_rpow hlog2.le (by linarith)]
            field_simp [(by positivity : (2 * γ + 1) ^ γ ≠ 0)]
        _ ≤ (1 / t) * (Real.log (2 + A * t)) ^ γ :=
            mul_le_mul hinv (Real.rpow_le_rpow hlog2.le
              (Real.log_le_log (by norm_num) (by nlinarith)) hγ_pos.le)
              (by positivity) (by positivity)

private lemma discrete_ode_log_decay_uniform {c M γ : ℝ} (hc : 0 < c) (hM : 0 < M) (hγ : 0 ≤ γ) :
    ∃ C > 0, ∀ (u : ℕ → ℝ), (∀ m, 0 < u m) → (∀ m, u (m + 1) ≤ u m) →
      (∀ m, c * (u m) ^ 2 * (Real.log (2 + M / u m)) ^ γ ≤ u m - u (m + 1)) →
      ∀ m : ℕ, 1 ≤ m → u m ≤ C / ((m : ℝ) * (Real.log ((m : ℝ) + 1)) ^ γ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c₁ : ℝ := c * (Real.log 2) ^ γ; have hc₁ : 0 < c₁ := by positivity
  let α' : ℝ := M * c₁ / 4; have hα' : 0 < α' := by positivity
  let c₂ : ℝ := min (1 / 2) (Real.log 2 / (2 * Real.log (max 2 (2 / α'))))
  have hlog_max : 0 < Real.log (max 2 (2 / α')) :=
    Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  have hc₂ : 0 < c₂ := lt_min (by norm_num) (by positivity)
  have hlog_c₂ : ∀ y : ℝ, 2 ≤ y → c₂ * Real.log y ≤ Real.log (2 + α' * y) := fun y hy ↦ by
    by_cases hy_le : y ≤ (max 2 (2 / α')) ^ 2
    · have hly : Real.log y ≤ 2 * Real.log (max 2 (2 / α')) :=
        (Real.log_le_log (by linarith) hy_le).trans (by rw [Real.log_pow, Nat.cast_ofNat])
      exact (mul_le_mul (min_le_right _ _) hly (Real.log_nonneg (by linarith))
        (by positivity)).trans (by rw [div_mul_cancel₀ _ (by positivity)]
                                   exact Real.log_le_log (by norm_num) (by nlinarith))
    · push Not at hy_le
      have hsqrt : 2 / α' < Real.sqrt y := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / α')]
        exact Real.sqrt_lt_sqrt (by positivity)
          (lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (le_max_right 2 (2 / α')) 2) hy_le)
      have harg : Real.sqrt y ≤ 2 + α' * y := by
        have hmul := mul_lt_mul_of_pos_left hsqrt hα'; rw [mul_div_cancel₀ _ hα'.ne'] at hmul
        have h1 := mul_lt_mul_of_pos_right hmul (Real.sqrt_pos.mpr (by linarith : 0 < y))
        rw [mul_assoc, Real.mul_self_sqrt (by linarith)] at h1
        linarith [Real.sqrt_pos.mpr (by linarith : 0 < y)]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.log_nonneg (by linarith))).trans
        (by rw [show (1 / 2) * Real.log y = Real.log (Real.sqrt y) by
              rw [Real.log_sqrt (by linarith)]; ring]
            exact Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) harg)
  refine ⟨max (2 / (c * c₂ ^ γ)) ((Real.log 2) ^ γ / c₁),
    lt_of_lt_of_le (by positivity) (le_max_left _ _), fun u hu_pos hu_anti hst m hm ↦ ?_⟩
  have hinv : ∀ k, c * (Real.log (2 + M / u k)) ^ γ ≤ 1 / u (k + 1) - 1 / u k := fun k ↦ by
    rw [show 1 / u (k + 1) - 1 / u k = (u k - u (k + 1)) / (u k * u (k + 1)) by
      field_simp [(hu_pos k).ne', (hu_pos (k + 1)).ne']]
    exact ((le_div_iff₀ (sq_pos_of_pos (hu_pos k))).mpr (by linarith [hst k])).trans
      (div_le_div_of_nonneg_left (by linarith [hu_anti k]) (mul_pos (hu_pos k) (hu_pos (k + 1)))
        (by rw [sq]; exact mul_le_mul_of_nonneg_left (hu_anti k) (hu_pos k).le))
  have hlin : ∀ n : ℕ, c₁ * (n : ℝ) ≤ 1 / u n := fun n ↦ by
    have hsum := Finset.sum_range_sub (fun k ↦ 1 / u k) n
    have hge : c₁ * (n : ℝ) ≤ ∑ k ∈ Finset.range n, (1 / u (k + 1) - 1 / u k) :=
      (le_of_eq (by rw [show ∑ _ ∈ Finset.range n, c₁ = c₁ * (n : ℝ) by simp [mul_comm]])).trans
        (Finset.sum_le_sum fun k _ ↦ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlog2.le
          (Real.log_le_log (by norm_num) (by linarith [div_pos hM (hu_pos k)])) hγ) hc.le).trans
          (hinv k))
    linarith [one_div_pos.mpr (hu_pos 0)]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp only [Nat.cast_one, one_mul, show (1 : ℝ) + 1 = 2 by norm_num]
    have h1 := hlin 1; rw [Nat.cast_one, mul_one] at h1
    have hu1 : u 1 ≤ 1 / c₁ := (le_div_iff₀ hc₁).mpr (by linarith [(le_div_iff₀ (hu_pos 1)).mp h1])
    exact hu1.trans ((le_of_eq (by field_simp [(by positivity : (Real.log 2) ^ γ ≠ 0)])).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))
  · let a : ℕ := m / 2
    have h4a : (m : ℝ) + 1 ≤ 4 * (a : ℝ) := by exact_mod_cast (show m + 1 ≤ 4 * a by omega)
    have hsub : (m : ℝ) / 2 ≤ ((m - a : ℕ) : ℝ) := by
      linarith [show (m : ℝ) ≤ 2 * ((m - a : ℕ) : ℝ) from by
        exact_mod_cast (show m ≤ 2 * (m - a) by omega)]
    have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hlog_m : 0 < Real.log ((m : ℝ) + 1) := Real.log_pos (by linarith)
    have hsum_le : ((m - a : ℕ) : ℝ) * (c * (c₂ * Real.log ((m : ℝ) + 1)) ^ γ) ≤
        1 / u m - 1 / u a := by
      rw [← Finset.sum_Ico_sub (fun k ↦ 1 / u k) (show a ≤ m by omega),
        ← show ∑ _ ∈ Finset.Ico a m, c * (c₂ * Real.log ((m : ℝ) + 1)) ^ γ =
          ((m - a : ℕ) : ℝ) * (c * (c₂ * Real.log ((m : ℝ) + 1)) ^ γ) by simp]
      exact Finset.sum_le_sum fun k hk ↦ by
        have hka : (a : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hk).1
        have h1 : M * c₁ * (a : ℝ) ≤ M / u k := by
          rw [show M / u k = M * (1 / u k) by ring]
          exact (mul_le_mul_of_nonneg_left hka (mul_nonneg hM.le hc₁.le)).trans
            (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hlin k) hM.le)
        have h2 : α' * ((m : ℝ) + 1) ≤ M * c₁ * (a : ℝ) := by
          dsimp [α']; linarith [mul_le_mul_of_nonneg_left h4a (show 0 ≤ M * c₁ / 4 by positivity)]
        have hl := (hlog_c₂ ((m : ℝ) + 1) (by linarith)).trans (Real.log_le_log
          (by positivity : 0 < 2 + α' * ((m : ℝ) + 1))
          (by linarith : 2 + α' * ((m : ℝ) + 1) ≤ 2 + M / u k))
        exact (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (mul_nonneg hc₂.le hlog_m.le) hl hγ) hc.le).trans (hinv k)
    rw [Real.mul_rpow hc₂.le hlog_m.le] at hsum_le
    have hlower : (c * c₂ ^ γ / 2) * ((m : ℝ) * (Real.log ((m : ℝ) + 1)) ^ γ) ≤ 1 / u m := by
      have := mul_le_mul_of_nonneg_right hsub
        (by positivity : 0 ≤ c * (c₂ ^ γ * (Real.log ((m : ℝ) + 1)) ^ γ))
      linarith [one_div_pos.mpr (hu_pos a)]
    have hm_pos : (0 : ℝ) < m := by linarith
    have hden : 0 < (m : ℝ) * (Real.log ((m : ℝ) + 1)) ^ γ := by positivity
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_left _ _) hden.le)
    rw [le_div_iff₀ hden, le_div_iff₀ (by positivity : 0 < c * c₂ ^ γ)]
    have := mul_le_mul_of_nonneg_right hlower (hu_pos m).le
    rw [one_div_mul_cancel (hu_pos m).ne'] at this; nlinarith

private lemma discrete_ode_poly_decay {u : ℕ → ℝ} (hu_pos : ∀ m, 0 < u m)
    {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hstep : ∀ m, c * (u m) ^ (1 + 2 / D) ≤ u m - u (m + 1)) :
    ∀ m : ℕ, 1 ≤ m → u m ≤ (D / (2 * c)) ^ (D / 2) * (m : ℝ) ^ (-(D / 2)) := by
  let p : ℝ := 2 / D; have hp : 0 < p := by positivity
  have hdiff : ∀ k, p * c ≤ (u (k + 1)) ^ (-p) - (u k) ^ (-p) := fun k ↦ by
    have hr_pos : 0 < u (k + 1) / u k := div_pos (hu_pos (k + 1)) (hu_pos k)
    have hexp : 1 + p * (1 - u (k + 1) / u k) ≤ (u (k + 1) / u k) ^ (-p) :=
      (show 1 + p * (1 - u (k + 1) / u k) ≤ Real.exp (-p * Real.log (u (k + 1) / u k)) by
        nlinarith [Real.log_le_sub_one_of_pos hr_pos,
          Real.add_one_le_exp (-p * Real.log (u (k + 1) / u k))]).trans
        (le_of_eq (by rw [Real.rpow_def_of_pos hr_pos]; congr 1; ring))
    have hmul := mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (hu_pos k).le (-p))
    rw [Real.div_rpow (hu_pos (k + 1)).le (hu_pos k).le,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hu_pos k) (-p)).ne'] at hmul
    have halg : (u k) ^ (-p) * (1 - u (k + 1) / u k) = (u k) ^ (-p - 1) * (u k - u (k + 1)) := by
      rw [show -p - 1 = -p + (-1) by ring, Real.rpow_add (hu_pos k), Real.rpow_neg_one]
      field_simp [(hu_pos k).ne']
    have h2 := mul_le_mul_of_nonneg_left (hstep k) (Real.rpow_nonneg (hu_pos k).le (-p - 1))
    rw [mul_left_comm, ← Real.rpow_add (hu_pos k), show -p - 1 + (1 + p) = 0 by ring,
      Real.rpow_zero, mul_one] at h2
    nlinarith [hmul, halg, mul_le_mul_of_nonneg_left h2 hp.le]
  intro m hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsum : p * c * (m : ℝ) ≤ (u m) ^ (-p) := by
    have htele := Finset.sum_range_sub (fun k ↦ (u k) ^ (-p)) m
    have hge : p * c * (m : ℝ) ≤ ∑ k ∈ Finset.range m, ((u (k + 1)) ^ (-p) - (u k) ^ (-p)) :=
      (le_of_eq (by
        rw [show ∑ _ ∈ Finset.range m, p * c = p * c * (m : ℝ) by simp [mul_comm]])).trans
        (Finset.sum_le_sum fun k _ ↦ hdiff k)
    linarith [Real.rpow_pos_of_pos (hu_pos 0) (-p)]
  have hinv := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < p * c * (m : ℝ)) hsum
    (show -(D / 2) ≤ 0 by linarith)
  rw [← Real.rpow_mul (hu_pos m).le, show -p * -(D / 2) = 1 by dsimp [p]; field_simp [hD.ne'],
    Real.rpow_one, Real.mul_rpow (by positivity) hm_pos.le] at hinv
  rwa [show (p * c) ^ (-(D / 2)) = (D / (2 * c)) ^ (D / 2) by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    congr 1; dsimp [p]; field_simp [hD.ne', hc.ne']] at hinv

/-- **Coulhon–Grigor'yan–Tessera (Direction 2, lazy)**: Logarithmic discrete $L^1$–$L^2$ Nash
inequality implies logarithmic on-diagonal decay for `stdLazyKernel`. -/
theorem transProbPow_stdLazyKernel_diag_le_of_logNash {c γ M : ℝ} (hc : 0 < c) (hγ : 0 ≤ γ)
    (hM : 0 < M) (hπ_lb : ∀ x, 1 / M ≤ π x)
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x)
    (hnash : ∀ f : α →₀ ℝ, f ≠ 0 →
      weightedL2NormSq π f ≤ M * (weightedL1Norm π f) ^ 2 →
      c * ((weightedL2NormSq π f) ^ 2 / (weightedL1Norm π f) ^ 2) *
          (Real.log (2 + M * (weightedL1Norm π f) ^ 2 / weightedL2NormSq π f)) ^ γ ≤
        κ.weightedDirichletEnergy π f) :
    ∃ C > 0, ∀ x : α, ∀ m : ℕ, 1 ≤ m →
      κ.stdLazyKernel.transProbPow (2 * m) x x / π x ≤
        C / ((m : ℝ) * (Real.log ((m : ℝ) + 1)) ^ γ) := by
  have hπ : ∀ x, 0 < π x := fun x ↦ lt_of_lt_of_le (by positivity) (hπ_lb x)
  have hrev_q := transProb_stdLazyKernel_reversible hrev
  obtain ⟨c₀, hc₀, hscale⟩ := exists_log_scale_lower hγ
  obtain ⟨C, hC, hbound⟩ := discrete_ode_log_decay_uniform (by positivity : 0 < c * c₀ / 8) hM hγ
  refine ⟨C, hC, fun x m hm ↦ hbound (fun k ↦ κ.stdLazyKernel.transProbPow (2 * k) x x / π x)
    (fun k ↦ (exists_truncation_witness hM hπ_lb hrev k x).1)
    (fun k ↦ (div_le_div_iff_of_pos_right (hπ x)).mpr (transProbPow_two_mul_succ_le hπ hrev_q k x))
    (fun k ↦ ?_) m hm⟩
  obtain ⟨hu_pos, hu_le, h, hh_ne, hl1_le, hL2_ge, hL2_le, hE_le⟩ :=
    exists_truncation_witness hM hπ_lb hrev k x
  set u := κ.stdLazyKernel.transProbPow (2 * k) x x / π x
  have hl1_pos := weightedL1Norm_pos hπ hh_ne
  have hl2_pos := weightedL2NormSq_pos hπ hh_ne
  have hL2_l1 : weightedL2NormSq π h ≤ M * (weightedL1Norm π h) ^ 2 := by
    simpa [one_div_one_div] using weightedL2NormSq_le_mul_sq_weightedL1Norm (by positivity) hπ_lb h
  have hsc := hscale (M / weightedL2NormSq π h) ((one_le_div hl2_pos).mpr (hL2_le.trans hu_le))
    ((weightedL1Norm π h) ^ 2) (sq_pos_of_pos hl1_pos) (by nlinarith)
  rw [show M / weightedL2NormSq π h * (weightedL1Norm π h) ^ 2 =
    M * (weightedL1Norm π h) ^ 2 / weightedL2NormSq π h by ring] at hsc
  have hlog_nn : 0 ≤ Real.log (2 + M / u) := Real.log_nonneg (by linarith [div_pos hM hu_pos])
  have hlog_mono : (Real.log (2 + M / u)) ^ γ ≤ (Real.log (2 + M / weightedL2NormSq π h)) ^ γ :=
    Real.rpow_le_rpow hlog_nn (Real.log_le_log (by linarith [div_pos hM hu_pos])
      (by linarith [div_le_div_of_nonneg_left hM.le hl2_pos hL2_le])) hγ
  have hmid : (c * c₀ / 4) * u ^ 2 * (Real.log (2 + M / u)) ^ γ ≤
      κ.weightedDirichletEnergy π h := by
    refine ((le_of_eq (by ring)).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hL2_ge 2) hc.le)
      ((mul_le_mul_of_nonneg_left hlog_mono hc₀.le).trans hsc)
      (mul_nonneg hc₀.le (Real.rpow_nonneg hlog_nn γ)) (by positivity))).trans ?_
    exact (le_of_eq (by ring)).trans (hnash h hh_ne hL2_l1)
  linarith

/-- **Coulhon–Grigor'yan–Tessera (Direction 2)**: Logarithmic discrete $L^1$–$L^2$ Nash
inequality implies logarithmic on-diagonal decay for $\kappa$ itself. -/
theorem transProbPow_diag_le_of_logNash {c γ M : ℝ} (hc : 0 < c) (hγ : 0 ≤ γ) (hM : 0 < M)
    (hπ_lb : ∀ x, 1 / M ≤ π x) (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x)
    (hnash : ∀ f : α →₀ ℝ, f ≠ 0 →
      weightedL2NormSq π f ≤ M * (weightedL1Norm π f) ^ 2 →
      c * ((weightedL2NormSq π f) ^ 2 / (weightedL1Norm π f) ^ 2) *
          (Real.log (2 + M * (weightedL1Norm π f) ^ 2 / weightedL2NormSq π f)) ^ γ ≤
        κ.weightedDirichletEnergy π f) :
    ∃ C > 0, ∀ x : α, ∀ n : ℕ, 1 ≤ n →
      κ.transProbPow n x x / π x ≤ C / ((n : ℝ) * (Real.log ((n : ℝ) + 1)) ^ γ) := by
  have hπ : ∀ x, 0 < π x := fun x ↦ lt_of_lt_of_le (by positivity) (hπ_lb x)
  obtain ⟨C, hC, hlazy⟩ :=
    transProbPow_stdLazyKernel_diag_le_of_logNash hc hγ hM hπ_lb hrev hnash
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max (M * (Real.log 2) ^ γ) (6 * 2 ^ γ * C),
    lt_of_lt_of_le (by positivity) (le_max_left _ _), fun x n hn ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Nat.cast_one, one_mul, show (1 : ℝ) + 1 = 2 by norm_num]
    exact ((div_le_div₀ zero_le_one (transProbPow_le_one ..) (by positivity) (hπ_lb x)).trans
      (le_of_eq (by rw [one_div_one_div]; field_simp [(by positivity : (Real.log 2) ^ γ ≠ 0)])))
      |>.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · let m : ℕ := n / 2
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_n_pos : 0 < Real.log ((n : ℝ) + 1) :=
      Real.log_pos (by linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn])
    have hlog_m : 0 < Real.log ((m : ℝ) + 1) :=
      Real.log_pos (by linarith [show (1 : ℝ) ≤ m from by exact_mod_cast hm1])
    have hsq : (n : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 2 := by
      nlinarith [sq_nonneg ((m : ℝ) - 1),
        show (n : ℝ) + 1 ≤ 4 * (m : ℝ) from by exact_mod_cast (show n + 1 ≤ 4 * m by omega)]
    have hlog_n : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log ((m : ℝ) + 1) :=
      (Real.log_le_log (by positivity) hsq).trans (by rw [Real.log_pow, Nat.cast_ofNat])
    have hden_le : (n : ℝ) * (Real.log ((n : ℝ) + 1)) ^ γ ≤
        (3 * 2 ^ γ) * ((m : ℝ) * (Real.log ((m : ℝ) + 1)) ^ γ) := by
      have hpow_le : (Real.log ((n : ℝ) + 1)) ^ γ ≤ 2 ^ γ * (Real.log ((m : ℝ) + 1)) ^ γ := by
        rw [← Real.mul_rpow (by norm_num) hlog_m.le]
        exact Real.rpow_le_rpow hlog_n_pos.le hlog_n hγ
      have hn3m : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (show n ≤ 3 * m by omega)
      linarith [mul_le_mul hn3m hpow_le (by positivity) (by positivity)]
    have hcmp : κ.transProbPow n x x / π x ≤
        2 * (κ.stdLazyKernel.transProbPow (2 * m) x x / π x) := by
      rw [← mul_div_assoc]; exact (div_le_div_iff_of_pos_right (hπ x)).mpr
        (transProbPow_le_two_mul_stdLazyKernel hπ hrev n x)
    exact ((hcmp.trans (mul_le_mul_of_nonneg_left (hlazy x m hm1) (by norm_num))).trans
      (le_of_eq (by
        field_simp [(by positivity : (2 : ℝ) ^ γ ≠ 0), hm_pos.ne',
          (by positivity : (Real.log ((m : ℝ) + 1)) ^ γ ≠ 0)]; ring))).trans
      ((div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- **Polynomial Nash $\Rightarrow$ ultracontractivity (lazy)**: a discrete $D$-dimensional Nash
inequality implies $q_{2m}(x, x) / \pi(x) \le C\,m^{-D / 2}$ for all $m \ge 1$. -/
theorem transProbPow_stdLazyKernel_diag_le_of_polyNash {c D M : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hM : 0 < M) (hπ_lb : ∀ x, 1 / M ≤ π x)
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x)
    (hnash : ∀ f : α →₀ ℝ, f ≠ 0 →
      c * (weightedL2NormSq π f) ^ (1 + 2 / D) / (weightedL1Norm π f) ^ (4 / D) ≤
        κ.weightedDirichletEnergy π f) :
    ∃ C > 0, ∀ x : α, ∀ m : ℕ, 1 ≤ m →
      κ.stdLazyKernel.transProbPow (2 * m) x x / π x ≤ C * (m : ℝ) ^ (-(D / 2)) := by
  have hπ : ∀ x, 0 < π x := fun x ↦ lt_of_lt_of_le (by positivity) (hπ_lb x)
  let c₁ : ℝ := c / (2 * 2 ^ (1 + 2 / D))
  refine ⟨(D / (2 * c₁)) ^ (D / 2), by positivity, fun x m hm ↦ discrete_ode_poly_decay
    (fun k ↦ (exists_truncation_witness hM hπ_lb hrev k x).1) (by positivity) hD (fun k ↦ ?_) m hm⟩
  obtain ⟨hu_pos, _, h, hh_ne, hl1_le, hL2_ge, _, hE_le⟩ :=
    exists_truncation_witness hM hπ_lb hrev k x
  set u := κ.stdLazyKernel.transProbPow (2 * k) x x / π x
  have hl1_pos := weightedL1Norm_pos hπ hh_ne
  have hmid : c * (u / 2) ^ (1 + 2 / D) ≤ κ.weightedDirichletEnergy π h :=
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hL2_ge (by positivity))
        hc.le).trans
      ((le_div_iff₀ (Real.rpow_pos_of_pos hl1_pos _)).mpr (mul_le_of_le_one_right
        (mul_nonneg hc.le (Real.rpow_nonneg (weightedL2NormSq_nonneg (fun y ↦ (hπ y).le) h) _))
        (Real.rpow_le_one hl1_pos.le hl1_le (by positivity))))).trans (hnash h hh_ne)
  rw [Real.div_rpow hu_pos.le (by norm_num)] at hmid
  have hring : c₁ * u ^ (1 + 2 / D) = (1 / 2) * (c * (u ^ (1 + 2 / D) / 2 ^ (1 + 2 / D))) := by
    dsimp [c₁]; ring
  linarith

/-- **Polynomial Nash $\Rightarrow$ ultracontractivity**: a discrete $D$-dimensional Nash
inequality implies $p_n(x, x) / \pi(x) \le C\,n^{-D / 2}$ for all $n \ge 1$. -/
theorem transProbPow_diag_le_of_polyNash {c D M : ℝ} (hc : 0 < c) (hD : 0 < D) (hM : 0 < M)
    (hπ_lb : ∀ x, 1 / M ≤ π x) (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x)
    (hnash : ∀ f : α →₀ ℝ, f ≠ 0 →
      c * (weightedL2NormSq π f) ^ (1 + 2 / D) / (weightedL1Norm π f) ^ (4 / D) ≤
        κ.weightedDirichletEnergy π f) :
    ∃ C > 0, ∀ x : α, ∀ n : ℕ, 1 ≤ n →
      κ.transProbPow n x x / π x ≤ C * (n : ℝ) ^ (-(D / 2)) := by
  have hπ : ∀ x, 0 < π x := fun x ↦ lt_of_lt_of_le (by positivity) (hπ_lb x)
  obtain ⟨C, hC, hlazy⟩ :=
    transProbPow_stdLazyKernel_diag_le_of_polyNash hc hD hM hπ_lb hrev hnash
  refine ⟨max M (2 * 3 ^ (D / 2) * C), lt_of_lt_of_le hM (le_max_left _ _), fun x n hn ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Nat.cast_one, Real.one_rpow, mul_one]
    exact (div_le_div₀ zero_le_one (transProbPow_le_one ..) (by positivity) (hπ_lb x)).trans
      (by rw [one_div_one_div]; exact le_max_left _ _)
  · let m : ℕ := n / 2
    have hpow : (m : ℝ) ^ (-(D / 2)) ≤ 3 ^ (D / 2) * (n : ℝ) ^ (-(D / 2)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (n : ℝ) / 3)
        (show (n : ℝ) / 3 ≤ (m : ℝ) by
          linarith [show (n : ℝ) ≤ 3 * (m : ℝ) from by exact_mod_cast (show n ≤ 3 * m by omega)])
        (show -(D / 2) ≤ 0 by linarith)
      rw [Real.div_rpow (Nat.cast_nonneg n) (by norm_num)] at h1
      exact h1.trans (le_of_eq (by
        rw [show (3 : ℝ) ^ (-(D / 2)) = (3 ^ (D / 2))⁻¹ from Real.rpow_neg (by norm_num) (D / 2),
          div_inv_eq_mul, mul_comm]))
    have hcmp : κ.transProbPow n x x / π x ≤
        2 * (κ.stdLazyKernel.transProbPow (2 * m) x x / π x) := by
      rw [← mul_div_assoc]; exact (div_le_div_iff_of_pos_right (hπ x)).mpr
        (transProbPow_le_two_mul_stdLazyKernel hπ hrev n x)
    exact ((hcmp.trans (mul_le_mul_of_nonneg_left (hlazy x m (by omega)) (by norm_num))).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC.le) (by norm_num))).trans
      (by rw [show 2 * (C * (3 ^ (D / 2) * (n : ℝ) ^ (-(D / 2)))) =
            (2 * 3 ^ (D / 2) * C) * (n : ℝ) ^ (-(D / 2)) by ring]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg (Nat.cast_nonneg n) _))

end NashToDecay

/-! ### 7. Nontrivial witnesses on `Fin 2` -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: `TauCeti.Probability.cycleKernel 2` satisfies detailed balance
with respect to $\pi \equiv 1$. -/
theorem cycleKernel_two_reversible_const (x y : Fin 2) :
    (1 : ℝ) * (TauCeti.Probability.cycleKernel 2).transProb x y =
      (1 : ℝ) * (TauCeti.Probability.cycleKernel 2).transProb y x := by
  simp only [one_mul, transProb_def, TauCeti.Probability.cycleKernel_apply]
  fin_cases x <;> fin_cases y <;> simp

/-- Non-vacuity witness on `Fin 2`: `Finsupp.single (0 : Fin 2) 1` has Dirichlet energy $1$. -/
theorem weightedDirichletEnergy_cycleKernel_two_single :
    (TauCeti.Probability.cycleKernel 2).weightedDirichletEnergy (fun _ ↦ (1 : ℝ))
      (Finsupp.single (0 : Fin 2) 1) = 1 := by
  rw [weightedDirichletEnergy_def, weightedL2NormSq_def, Finsupp.support_single 0 one_ne_zero]
  simp [transProb_def, TauCeti.Probability.cycleKernel_apply]

/-- Even-step diagonal return probability witness on `Fin 2`:
$q_2(0, 0) / 1 = 1 / 2$ for `(TauCeti.Probability.cycleKernel 2).stdLazyKernel`. -/
theorem transProbPow_stdLazyKernel_cycleKernel_two_two :
    (TauCeti.Probability.cycleKernel 2).stdLazyKernel.transProbPow 2 (0 : Fin 2) 0 / 1 = 1 / 2 := by
  rw [div_one, transProbPow_stdLazyKernel, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have hp0 : (TauCeti.Probability.cycleKernel 2).transProbPow 0 (0 : Fin 2) 0 = 1 := by
    simp [transProbPow_zero]
  have hp1 : (TauCeti.Probability.cycleKernel 2).transProbPow 1 (0 : Fin 2) 0 = 0 := by
    simp [transProbPow_one, transProb_def, TauCeti.Probability.cycleKernel_apply]
  have hp2 : (TauCeti.Probability.cycleKernel 2).transProbPow (1 + 1) (0 : Fin 2) 0 = 1 := by
    rw [transProbPow_add, tsum_fintype, Fin.sum_univ_two]
    simp [transProbPow_one, transProb_def, TauCeti.Probability.cycleKernel_apply]
  change (1 / 2 : ℝ) ^ 2 * _ = 1 / 2
  rw [hp0, hp1, hp2]; norm_num

end Witnesses

end ProbabilityTheory.Kernel
