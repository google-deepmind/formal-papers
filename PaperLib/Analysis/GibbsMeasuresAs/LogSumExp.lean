module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import TauCeti.Analysis.SpecialFunctions.Log.SumExp.Basic

import TauCeti.Analysis.SpecialFunctions.Log.SumExp.Convexity

/-!
# Finite Log-Sum-Exp Duality, Softmax Weights, and Zero-Temperature Ground-State Limits

This module develops the finite-set variational and zero-temperature theory of the log-sum-exp,
softmax (Gibbs–Boltzmann), and softmin (free-energy) functionals on `Finset ι`:

1. **Log-sum-exp, softmax, and simplex weights**: basic evaluation, exponential recovery, additive
   shift invariance, uniform sandwich bounds against `Finset.sup'`, monotonicity, softmax
   normalization, two-element simplex witnesses, and global convexity of `Finset.logSumExp` on
   `Set.univ`.
2. **Gibbs variational duality on the finite simplex**: exact Kullback–Leibler gap identity via
   `InformationTheory.klFun`, the sharp Legendre–Fenchel inequalities and `IsGreatest`/`IsLeast`
   characterizations for `Finset.logSumExp` and `Finset.softmin` over `Finset.IsSimplexWeightOn`,
   and strict equality characterizations at `Finset.softmax`.
3. **Softmin bounds and zero- and high-temperature limits**: inverse-temperature free-energy
   sandwich bounds incorporating exact ground-state multiplicity `Set.ncard`, convergence of
   `Finset.softmin` to `Finset.inf'` as `β → +∞`, multiplicity-sharpened exponential suppression of
   excited states, concentration of Boltzmann weights onto the uniform measure over ground states
   as `β → +∞`, and convergence to the uniform measure over `s` as `β → 0`.

## Main declarations

- `Finset.logSumExp`, `Finset.logSumExp_def`, `Finset.logSumExp_empty`,
  `Finset.logSumExp_singleton`, `Finset.exp_logSumExp`,
  `Finset.logSumExp_const`, `Finset.logSumExp_add_const`, `Finset.le_logSumExp`,
  `Finset.sup'_le_logSumExp`, `Finset.logSumExp_le_sup'_add_log_card`, `Finset.logSumExp_mono`,
  `Finset.convexOn_univ_logSumExp`: finite log-sum-exp functional, exponential recovery, shift
  identities, maximum sandwich bounds, monotonicity, and convexity.
- `Finset.softmax`, `Finset.softmax_def`, `Finset.softmax_apply`, `Finset.softmax_empty`,
  `Finset.softmax_singleton_self`, `Finset.softmax_nonneg`, `Finset.softmax_pos`,
  `Finset.softmax_le_one`, `Finset.sum_softmax`, `Finset.log_softmax`, `Finset.softmax_add_const`,
  `Finset.softmax_const`: finite Gibbs–Boltzmann probability weights and shift/constant formulas.
- `Finset.IsSimplexWeightOn`, `Finset.isSimplexWeightOn_def`, `Finset.isSimplexWeightOn_iff`,
  `Finset.IsSimplexWeightOn.nonempty`, `Finset.isSimplexWeightOn_softmax`,
  `Finset.isSimplexWeightOn_const_inv_two`, `Finset.isSimplexWeightOn_of_two_mem`,
  `Finset.not_isSimplexWeightOn_of_lt_zero`,
  `Finset.sum_eq_one_and_not_isSimplexWeightOn_of_neg_one_two`,
  `Finset.not_isSimplexWeightOn_const_one`, `Finset.not_isSimplexWeightOn_of_eq_one_of_ne`,
  `Finset.exists_isSimplexWeightOn_fin2`, `Finset.exists_not_isSimplexWeightOn_fin2`: probability
  simplex weights on a finite set and two-element and `Fin 2` positive/negative witnesses.
- `Finset.logSumExp_sub_sum_mul_sub_entropy_eq_sum_klFun`,
  `Finset.sum_mul_sub_sum_mul_log_le_logSumExp`,
  `Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff`,
  `Finset.isGreatest_sum_mul_sub_entropy`,
  `Finset.softmin_le_sum_mul_add_inv_mul_sum_mul_log`,
  `Finset.sum_mul_add_inv_mul_sum_mul_log_eq_softmin_iff`,
  `Finset.isLeast_sum_mul_add_inv_mul_entropy`: exact Kullback–Leibler variational gap identity,
  Gibbs–Shannon variational bounds, uniqueness of the softmax optimizer, and `IsGreatest`/`IsLeast`
  simplex duality for `Finset.logSumExp` and `Finset.softmin`.
- `Finset.softmin`, `Finset.softmin_def`, `Finset.softmin_add_const`,
  `Finset.groundState_ncard_pos`, `Finset.groundState_ncard_le_card`,
  `Finset.inf'_sub_log_card_div_le_softmin`, `Finset.softmin_le_inf'_sub_log_ncard_div`,
  `Finset.softmin_le_inf'`, `Finset.tendsto_softmin_atTop`,
  `Finset.softmax_neg_mul_le_inv_ncard_mul_exp_neg`, `Finset.softmax_neg_mul_le_exp_neg`,
  `Finset.sum_softmax_neg_mul_le_card_div_ncard_mul_exp`,
  `Finset.sum_softmax_neg_mul_le_card_mul_exp`, `Finset.tendsto_softmax_neg_mul_atTop_of_gt`,
  `Finset.tendsto_softmax_neg_mul_atTop_of_eq_inf'`,
  `Finset.tendsto_softmax_neg_mul_nhds_zero`: softmin free-energy bounds and zero- and
  high-temperature asymptotics of Boltzmann weights.

## References

* Marie Siew, Kun Guo, Desmond Cai, Lingxiang Li, Tony Q. S. Quek, *Let's Share VMs: Optimal
  Placement and Pricing across Base Stations in MEC Systems*, arXiv:2101.06129 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finset

section General

variable {ι : Type*}

/-! ### Core definitions: log-sum-exp, softmax, softmin, and simplex weights -/

/-- The finite log-sum-exp functional $\log \sum_{i \in s} \exp(f(i))$ of `f : ι → ℝ` over a
finite set `s : Finset ι`. On `s = ∅` it evaluates to `Real.log 0 = 0`; shift, monotonicity, and
convexity statements guard against this boundary with `s.Nonempty`. -/
noncomputable def logSumExp (s : Finset ι) (f : ι → ℝ) : ℝ :=
  Real.log (∑ i ∈ s, Real.exp (f i))

/-- The softmax (Gibbs–Boltzmann) weight $\exp(f(i)) / \sum_{j \in s} \exp(f(j))$ associated with
potential `f : ι → ℝ` on `s : Finset ι`. On `s = ∅` it evaluates to `0`. -/
noncomputable def softmax (s : Finset ι) (f : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (f i) / ∑ j ∈ s, Real.exp (f j)

/-- The inverse-temperature `β` softmin (finite free-energy) functional
$-\beta^{-1} \log \sum_{i \in s} \exp(-\beta H(i))$ of an energy function `H : ι → ℝ` on `s`. -/
noncomputable def softmin (s : Finset ι) (β : ℝ) (H : ι → ℝ) : ℝ :=
  -s.logSumExp (fun i ↦ -(β * H i)) / β

/-- `s.IsSimplexWeightOn p` states that `p : ι → ℝ` restricts on `s` to a probability weight
vector: `0 ≤ p i` for every `i ∈ s` and `∑ i ∈ s, p i = 1`. -/
def IsSimplexWeightOn (s : Finset ι) (p : ι → ℝ) : Prop :=
  (∀ i ∈ s, 0 ≤ p i) ∧ ∑ i ∈ s, p i = 1

/-! ### Basic API, bounds, and convexity of `logSumExp` and `softmax` -/

/-- Definitional expansion of `Finset.logSumExp`. -/
lemma logSumExp_def (s : Finset ι) (f : ι → ℝ) :
    s.logSumExp f = Real.log (∑ i ∈ s, Real.exp (f i)) :=
  rfl

/-- On the empty `Finset`, `Finset.logSumExp` evaluates to `0`. -/
@[simp, grind =]
lemma logSumExp_empty (f : ι → ℝ) : (∅ : Finset ι).logSumExp f = 0 := by
  simp [logSumExp_def]

/-- On a singleton `{a}`, `Finset.logSumExp f` evaluates to `f a`. -/
@[simp, grind =]
lemma logSumExp_singleton (a : ι) (f : ι → ℝ) : ({a} : Finset ι).logSumExp f = f a := by
  simp [logSumExp_def]

/-- Exponential recovery for `Finset.logSumExp`: on a nonempty finite set `s`,
`Real.exp (s.logSumExp f) = ∑ i ∈ s, Real.exp (f i)`. -/
theorem exp_logSumExp {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    Real.exp (s.logSumExp f) = ∑ i ∈ s, Real.exp (f i) :=
  Real.exp_log (s.sum_exp_pos hs f)

/-- On a nonempty finite set `s`, `logSumExp` of the constant function `c` equals
`c + Real.log s.card`. -/
theorem logSumExp_const {s : Finset ι} (hs : s.Nonempty) (c : ℝ) :
    s.logSumExp (fun _ ↦ c) = c + Real.log s.card := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  rw [logSumExp_def, sum_const, nsmul_eq_mul, Real.log_mul hcard (Real.exp_ne_zero c),
    Real.log_exp, add_comm]

/-- Adding a constant `c` to every value of `f` shifts `s.logSumExp` by `c` when `s` is nonempty. -/
theorem logSumExp_add_const {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) (c : ℝ) :
    s.logSumExp (fun i ↦ f i + c) = s.logSumExp f + c := by
  rw [logSumExp_def, logSumExp_def,
    s.log_sum_exp_eq_add_log_sum_exp_sub hs (fun i ↦ f i + c) c]
  simp only [add_sub_cancel_right, add_comm c]

/-- Every value `f i` at a member `i ∈ s` is bounded above by `s.logSumExp f`. -/
theorem le_logSumExp {s : Finset ι} (f : ι → ℝ) {i : ι} (hi : i ∈ s) :
    f i ≤ s.logSumExp f := by
  rw [logSumExp_def, ← Real.log_exp (f i)]
  exact Real.log_le_log (Real.exp_pos (f i))
    (single_le_sum (fun j _ ↦ Real.exp_nonneg (f j)) hi)

/-- On a nonempty finite set `s`, the finite maximum `s.sup' hs f` is at most `s.logSumExp f`. -/
theorem sup'_le_logSumExp {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    s.sup' hs f ≤ s.logSumExp f :=
  s.sup'_le hs f fun _ hi ↦ le_logSumExp f hi

/-- On a nonempty finite set `s`, `s.logSumExp f` exceeds `s.sup' hs f` by at most
`Real.log s.card`. -/
theorem logSumExp_le_sup'_add_log_card {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    s.logSumExp f ≤ s.sup' hs f + Real.log s.card := by
  rw [logSumExp_def, s.log_sum_exp_eq_add_log_sum_exp_sub hs f (s.sup' hs f)]
  exact add_le_add_right
    (Real.log_le_log (zero_lt_one.trans_le (s.one_le_sum_exp_sub_sup' hs f))
      (s.sum_exp_sub_sup'_le_card hs f))
    (s.sup' hs f)

/-- Pointwise dominance `f ≤ g` on a nonempty finite set `s` implies
`s.logSumExp f ≤ s.logSumExp g`. -/
theorem logSumExp_mono {s : Finset ι} (hs : s.Nonempty) {f g : ι → ℝ}
    (hfg : ∀ i ∈ s, f i ≤ g i) :
    s.logSumExp f ≤ s.logSumExp g :=
  Real.log_le_log (s.sum_exp_pos hs f) (sum_le_sum fun i hi ↦ Real.exp_le_exp.mpr (hfg i hi))

/-- Function-level definitional expansion of `Finset.softmax`. -/
lemma softmax_def (s : Finset ι) (f : ι → ℝ) :
    s.softmax f = fun i ↦ Real.exp (f i) / ∑ j ∈ s, Real.exp (f j) :=
  rfl

/-- Pointwise evaluation formula for `Finset.softmax`. -/
lemma softmax_apply (s : Finset ι) (f : ι → ℝ) (i : ι) :
    s.softmax f i = Real.exp (f i) / ∑ j ∈ s, Real.exp (f j) :=
  rfl

/-- On the empty `Finset`, `Finset.softmax` is identically `0`. -/
@[simp, grind =]
lemma softmax_empty (f : ι → ℝ) : (∅ : Finset ι).softmax f = 0 := by
  ext i
  simp [softmax_apply]

/-- On a singleton `{a}`, `({a} : Finset ι).softmax f a` equals `1`. -/
@[simp, grind =]
lemma softmax_singleton_self (a : ι) (f : ι → ℝ) :
    ({a} : Finset ι).softmax f a = 1 := by
  simp [softmax_apply, Real.exp_ne_zero]

/-- Softmax weights are nonnegative for all `s`, `f`, and `i`. -/
theorem softmax_nonneg (s : Finset ι) (f : ι → ℝ) (i : ι) :
    0 ≤ s.softmax f i :=
  div_nonneg (Real.exp_nonneg (f i)) (sum_nonneg fun j _ ↦ Real.exp_nonneg (f j))

/-- On a nonempty finite set `s`, every softmax value `s.softmax f i` is strictly positive. -/
theorem softmax_pos {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) (i : ι) :
    0 < s.softmax f i :=
  div_pos (Real.exp_pos (f i)) (s.sum_exp_pos hs f)

/-- At every member `i ∈ s`, the softmax weight `s.softmax f i` is at most `1`. -/
theorem softmax_le_one {s : Finset ι} (f : ι → ℝ) {i : ι} (hi : i ∈ s) :
    s.softmax f i ≤ 1 :=
  div_le_one_of_le₀ (single_le_sum (fun j _ ↦ Real.exp_nonneg (f j)) hi)
    (sum_nonneg fun j _ ↦ Real.exp_nonneg (f j))

/-- Softmax weights sum to `1` over any nonempty finite set `s`. -/
@[simp, grind =]
theorem sum_softmax {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    ∑ i ∈ s, s.softmax f i = 1 := by
  simp_rw [softmax_apply, ← sum_div]
  exact div_self (s.sum_exp_pos hs f).ne'

/-- On a nonempty finite set `s`, `Real.log (s.softmax f i)` equals `f i - s.logSumExp f`. -/
theorem log_softmax {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) (i : ι) :
    Real.log (s.softmax f i) = f i - s.logSumExp f := by
  rw [softmax_apply, logSumExp_def,
    Real.log_div (Real.exp_ne_zero (f i)) (s.sum_exp_pos hs f).ne', Real.log_exp]

/-- `Finset.softmax` is invariant under adding a constant shift `c` to every value of `f`. -/
@[simp]
theorem softmax_add_const (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    s.softmax (fun j ↦ f j + c) = s.softmax f := by
  ext i
  simp only [softmax_apply, Real.exp_add, ← sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_ne_zero c)

/-- On a nonempty finite set `s`, the softmax of a constant potential `c` is the uniform weight
`(s.card : ℝ)⁻¹`. -/
theorem softmax_const {s : Finset ι} (hs : s.Nonempty) (c : ℝ) (i : ι) :
    s.softmax (fun _ ↦ c) i = (s.card : ℝ)⁻¹ := by
  have hsum : ∑ j ∈ s, s.softmax (fun _ ↦ c) j = 1 := sum_softmax hs (fun _ ↦ c)
  have hconst : ∀ j ∈ s, s.softmax (fun _ ↦ c) j = s.softmax (fun _ ↦ c) i := fun _ _ ↦ rfl
  rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul] at hsum
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  calc
    s.softmax (fun _ ↦ c) i = (s.card : ℝ)⁻¹ * ((s.card : ℝ) * s.softmax (fun _ ↦ c) i) := by
      rw [inv_mul_cancel_left₀ hcard]
    _ = (s.card : ℝ)⁻¹ := by rw [hsum, mul_one]

/-- Definitional equality for `Finset.IsSimplexWeightOn`. -/
lemma isSimplexWeightOn_def (s : Finset ι) (p : ι → ℝ) :
    s.IsSimplexWeightOn p = ((∀ i ∈ s, 0 ≤ p i) ∧ ∑ i ∈ s, p i = 1) :=
  rfl

/-- Unfolding equivalence characterizing `Finset.IsSimplexWeightOn`. -/
@[simp, grind =]
lemma isSimplexWeightOn_iff {s : Finset ι} {p : ι → ℝ} :
    s.IsSimplexWeightOn p ↔ (∀ i ∈ s, 0 ≤ p i) ∧ ∑ i ∈ s, p i = 1 :=
  Iff.rfl

/-- Any finite set supporting a probability simplex weight is nonempty. -/
theorem IsSimplexWeightOn.nonempty {s : Finset ι} {p : ι → ℝ} (hp : s.IsSimplexWeightOn p) :
    s.Nonempty := by
  refine ne_empty_iff_nonempty.mp ?_
  rintro rfl
  have h01 : (0 : ℝ) = 1 := by simpa using hp.2
  exact one_ne_zero h01.symm

/-- On a nonempty finite set `s`, `s.softmax f` is a probability simplex weight on `s`. -/
theorem isSimplexWeightOn_softmax {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    s.IsSimplexWeightOn (s.softmax f) :=
  ⟨fun i _ ↦ s.softmax_nonneg f i, sum_softmax hs f⟩

/-- On any two-element finite set (`s.card = 2`), the constant weight `fun _ ↦ (2 : ℝ)⁻¹` is a
probability simplex weight on `s`. -/
theorem isSimplexWeightOn_const_inv_two {s : Finset ι} (hcard : s.card = 2) :
    s.IsSimplexWeightOn (fun _ ↦ (2 : ℝ)⁻¹) := by
  refine ⟨fun _ _ ↦ by norm_num, ?_⟩
  rw [sum_const, hcard]
  norm_num

private lemma eq_pair_of_two_mem [DecidableEq ι] {s : Finset ι} {i₀ i₁ : ι}
    (hi₀ : i₀ ∈ s) (hi₁ : i₁ ∈ s) (hs : ∀ i ∈ s, i = i₀ ∨ i = i₁) :
    s = {i₀, i₁} := by
  ext i
  simp only [mem_insert, mem_singleton]
  exact ⟨hs i, by rintro (rfl | rfl) <;> assumption⟩

/-- On a two-element set `s` consisting of distinct `i₀, i₁ ∈ s`, any `p : ι → ℝ` with
`p i₀ = 2⁻¹` and `p i₁ = 2⁻¹` is a probability simplex weight on `s`. -/
theorem isSimplexWeightOn_of_two_mem {s : Finset ι} {i₀ i₁ : ι} {p : ι → ℝ}
    (hi₀ : i₀ ∈ s) (hi₁ : i₁ ∈ s) (hne : i₀ ≠ i₁) (hs : ∀ i ∈ s, i = i₀ ∨ i = i₁)
    (hp₀ : p i₀ = (2 : ℝ)⁻¹) (hp₁ : p i₁ = (2 : ℝ)⁻¹) :
    s.IsSimplexWeightOn p := by
  classical
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rcases hs i hi with rfl | rfl <;> norm_num [hp₀, hp₁]
  · rw [eq_pair_of_two_mem hi₀ hi₁ hs, sum_pair hne, hp₀, hp₁]
    norm_num

/-- Any weight vector `p : ι → ℝ` taking a strictly negative value at some `i ∈ s` fails to be a
probability simplex weight on `s`. -/
theorem not_isSimplexWeightOn_of_lt_zero {s : Finset ι} {p : ι → ℝ} {i : ι}
    (hi : i ∈ s) (hpi : p i < 0) :
    ¬ s.IsSimplexWeightOn p :=
  fun hp ↦ not_le_of_gt hpi (hp.1 i hi)

/-- On a two-element set `s` consisting of distinct `i₀, i₁ ∈ s`, any `q : ι → ℝ` with
`q i₀ = -1` and `q i₁ = 2` sums to `1` on `s` yet is not a probability simplex weight on `s`. -/
theorem sum_eq_one_and_not_isSimplexWeightOn_of_neg_one_two {s : Finset ι} {i₀ i₁ : ι}
    {q : ι → ℝ} (hi₀ : i₀ ∈ s) (hi₁ : i₁ ∈ s) (hne : i₀ ≠ i₁)
    (hs : ∀ i ∈ s, i = i₀ ∨ i = i₁) (hq₀ : q i₀ = -1) (hq₁ : q i₁ = 2) :
    ∑ i ∈ s, q i = 1 ∧ ¬ s.IsSimplexWeightOn q := by
  classical
  refine ⟨?_, not_isSimplexWeightOn_of_lt_zero hi₀ (by linarith)⟩
  rw [eq_pair_of_two_mem hi₀ hi₁ hs, sum_pair hne, hq₀, hq₁]
  norm_num

/-- On any two-element finite set (`s.card = 2`), the constant weight `fun _ ↦ (1 : ℝ)` is not a
probability simplex weight on `s`. -/
theorem not_isSimplexWeightOn_const_one {s : Finset ι} (hcard : s.card = 2) :
    ¬ s.IsSimplexWeightOn (fun _ ↦ (1 : ℝ)) := by
  intro hr
  have hsum := hr.2
  rw [sum_const, hcard] at hsum
  norm_num at hsum

/-- On any finite set `s` containing distinct elements `i₀, i₁ ∈ s`, any `r : ι → ℝ` with
`r i₀ = 1` and `r i₁ = 1` is not a probability simplex weight on `s`. -/
theorem not_isSimplexWeightOn_of_eq_one_of_ne {s : Finset ι} {i₀ i₁ : ι} {r : ι → ℝ}
    (hi₀ : i₀ ∈ s) (hi₁ : i₁ ∈ s) (hne : i₀ ≠ i₁) (hr₀ : r i₀ = 1) (hr₁ : r i₁ = 1) :
    ¬ s.IsSimplexWeightOn r := by
  intro hr
  classical
  have hsub : ({i₀, i₁} : Finset ι) ⊆ s := by
    intro j hj
    rcases mem_insert.mp hj with rfl | hj₁
    · exact hi₀
    · exact mem_singleton.mp hj₁ ▸ hi₁
  have hle : ∑ j ∈ ({i₀, i₁} : Finset ι), r j ≤ ∑ j ∈ s, r j :=
    sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦ hr.1 j hj
  rw [sum_pair hne, hr₀, hr₁, hr.2] at hle
  norm_num at hle

/-- On a nonempty finite set `s`, the log-sum-exp functional `s.logSumExp : (ι → ℝ) → ℝ` is
convex on `Set.univ`. -/
theorem convexOn_univ_logSumExp {s : Finset ι} (hs : s.Nonempty) :
    ConvexOn ℝ Set.univ s.logSumExp := by
  refine ⟨convex_univ, fun f _ g _ a b ha hb hab ↦ ?_⟩
  have hexp_f (i : ι) : Real.exp (f i - s.logSumExp f) = s.softmax f i := by
    rw [← log_softmax hs f i, Real.exp_log (softmax_pos hs f i)]
  have hexp_g (i : ι) : Real.exp (g i - s.logSumExp g) = s.softmax g i := by
    rw [← log_softmax hs g i, Real.exp_log (softmax_pos hs g i)]
  have hterm (i : ι) :
      Real.exp (a * f i + b * g i - (a * s.logSumExp f + b * s.logSumExp g)) ≤
        a * s.softmax f i + b * s.softmax g i := by
    have hsplit :
        Real.exp (a * f i + b * g i - (a * s.logSumExp f + b * s.logSumExp g)) =
          (s.softmax f i) ^ a * (s.softmax g i) ^ b := by
      rw [← hexp_f i, ← hexp_g i, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      congr 1
      ring
    rw [hsplit]
    exact Real.geom_mean_le_arith_mean2_weighted ha hb (s.softmax_nonneg f i)
      (s.softmax_nonneg g i) hab
  have hsum :
      ∑ i ∈ s, Real.exp (a * f i + b * g i - (a * s.logSumExp f + b * s.logSumExp g)) ≤ 1 := by
    calc
      ∑ i ∈ s, Real.exp (a * f i + b * g i - (a * s.logSumExp f + b * s.logSumExp g))
        ≤ ∑ i ∈ s, (a * s.softmax f i + b * s.softmax g i) := sum_le_sum fun i _ ↦ hterm i
      _ = a * (∑ i ∈ s, s.softmax f i) + b * (∑ i ∈ s, s.softmax g i) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ = 1 := by rw [sum_softmax hs f, sum_softmax hs g, mul_one, mul_one, hab]
  have hlog := Real.log_le_log (s.sum_exp_pos hs _) hsum
  rw [Real.log_one, ← logSumExp_def] at hlog
  have hshift :=
    logSumExp_add_const hs (a • f + b • g) (-(a * s.logSumExp f + b * s.logSumExp g))
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← sub_eq_add_neg] at hshift
  simp only [smul_eq_mul]
  linarith [hlog, hshift]

/-! ### Finite Legendre–Fenchel / Gibbs variational duality on the simplex -/

/-- Exact Kullback–Leibler variational gap identity on the finite simplex: for any simplex weight
`p` on `s` and potential `f : ι → ℝ`, the gap between `s.logSumExp f` and the Gibbs–Shannon
functional $\sum_{i \in s} p_i f_i - \sum_{i \in s} p_i \log p_i$ equals the `s.softmax f`-weighted
sum of `InformationTheory.klFun (p i / s.softmax f i)`. -/
theorem logSumExp_sub_sum_mul_sub_entropy_eq_sum_klFun {s : Finset ι} {p : ι → ℝ}
    (hp : s.IsSimplexWeightOn p) (f : ι → ℝ) :
    s.logSumExp f - (∑ i ∈ s, p i * f i - ∑ i ∈ s, p i * Real.log (p i)) =
      ∑ i ∈ s, s.softmax f i * InformationTheory.klFun (p i / s.softmax f i) := by
  have hs : s.Nonempty := hp.nonempty
  have hpt (i : ι) :
      s.softmax f i * InformationTheory.klFun (p i / s.softmax f i) =
        p i * Real.log (p i) - p i * f i + p i * s.logSumExp f + s.softmax f i - p i := by
    have hq_ne : s.softmax f i ≠ 0 := (softmax_pos hs f i).ne'
    rw [InformationTheory.klFun_apply]
    have hmul_div : s.softmax f i * (p i / s.softmax f i) = p i := mul_div_cancel₀ (p i) hq_ne
    have hlog_div :
        p i * Real.log (p i / s.softmax f i) =
          p i * Real.log (p i) - p i * (f i - s.logSumExp f) := by
      by_cases hp0 : p i = 0
      · simp [hp0]
      · rw [Real.log_div hp0 hq_ne, log_softmax hs f i, mul_sub]
    calc
      s.softmax f i *
          (p i / s.softmax f i * Real.log (p i / s.softmax f i) + 1 - p i / s.softmax f i)
        = s.softmax f i * (p i / s.softmax f i) * Real.log (p i / s.softmax f i) +
            s.softmax f i - s.softmax f i * (p i / s.softmax f i) := by ring
      _ = p i * Real.log (p i / s.softmax f i) + s.softmax f i - p i := by rw [hmul_div]
      _ = p i * Real.log (p i) - p i * f i + p i * s.logSumExp f + s.softmax f i - p i := by
          rw [hlog_div]
          ring
  simp_rw [hpt]
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, hp.2, sum_softmax hs f, one_mul]
  ring

/-- Gibbs variational inequality on the finite simplex: for every simplex weight `p` on `s`,
$\sum_{i \in s} p_i f_i - \sum_{i \in s} p_i \log p_i \le s.\mathrm{logSumExp}\, f$. -/
theorem sum_mul_sub_sum_mul_log_le_logSumExp {s : Finset ι} {p : ι → ℝ}
    (hp : s.IsSimplexWeightOn p) (f : ι → ℝ) :
    ∑ i ∈ s, p i * f i - ∑ i ∈ s, p i * Real.log (p i) ≤ s.logSumExp f := by
  refine sub_nonneg.mp ?_
  rw [logSumExp_sub_sum_mul_sub_entropy_eq_sum_klFun hp f]
  exact sum_nonneg fun i hi ↦ mul_nonneg (s.softmax_nonneg f i)
    (InformationTheory.klFun_nonneg (div_nonneg (hp.1 i hi) (s.softmax_nonneg f i)))

/-- Equality in the Gibbs variational bound holds for a simplex weight `p` on `s` if and only if
`p` agrees on `s` with the Boltzmann weight `s.softmax f`. -/
theorem sum_mul_sub_sum_mul_log_eq_logSumExp_iff {s : Finset ι} {p : ι → ℝ}
    (hp : s.IsSimplexWeightOn p) (f : ι → ℝ) :
    ∑ i ∈ s, p i * f i - ∑ i ∈ s, p i * Real.log (p i) = s.logSumExp f ↔
      ∀ i ∈ s, p i = s.softmax f i := by
  have hs : s.Nonempty := hp.nonempty
  rw [← sub_eq_zero, ← neg_eq_zero, neg_sub,
    logSumExp_sub_sum_mul_sub_entropy_eq_sum_klFun hp f,
    sum_eq_zero_iff_of_nonneg (fun i hi ↦ mul_nonneg (s.softmax_nonneg f i)
      (InformationTheory.klFun_nonneg (div_nonneg (hp.1 i hi) (s.softmax_nonneg f i))))]
  refine forall₂_congr fun i hi ↦ ?_
  have hq_pos : 0 < s.softmax f i := softmax_pos hs f i
  rw [mul_eq_zero, or_iff_right hq_pos.ne',
    InformationTheory.klFun_eq_zero_iff (div_nonneg (hp.1 i hi) hq_pos.le),
    div_eq_one_iff_eq hq_pos.ne']

/-- Finite Legendre–Fenchel duality: on a nonempty finite set `s`, `s.logSumExp f` is the greatest
value of $\sum_{i \in s} p_i f_i - \sum_{i \in s} p_i \log p_i$ over all simplex weights `p` on
`s`. -/
theorem isGreatest_sum_mul_sub_entropy {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    IsGreatest
      ((fun p : ι → ℝ ↦ ∑ i ∈ s, p i * f i - ∑ i ∈ s, p i * Real.log (p i)) ''
        {p | s.IsSimplexWeightOn p})
      (s.logSumExp f) := by
  refine ⟨⟨s.softmax f, isSimplexWeightOn_softmax hs f, ?_⟩, ?_⟩
  · exact (sum_mul_sub_sum_mul_log_eq_logSumExp_iff (isSimplexWeightOn_softmax hs f) f).mpr
      fun _ _ ↦ rfl
  · rintro _ ⟨p, hp, rfl⟩
    exact sum_mul_sub_sum_mul_log_le_logSumExp hp f

/-- Definitional expansion of `Finset.softmin`. -/
lemma softmin_def (s : Finset ι) (β : ℝ) (H : ι → ℝ) :
    s.softmin β H = -s.logSumExp (fun i ↦ -(β * H i)) / β :=
  rfl

private lemma sum_mul_add_inv_mul_sum_mul_log_eq_neg_div (s : Finset ι) (p : ι → ℝ) {β : ℝ}
    (hβ : β ≠ 0) (H : ι → ℝ) :
    ∑ i ∈ s, p i * H i + β⁻¹ * ∑ i ∈ s, p i * Real.log (p i) =
      -(∑ i ∈ s, p i * -(β * H i) - ∑ i ∈ s, p i * Real.log (p i)) / β := by
  have hmul : ∑ i ∈ s, p i * -(β * H i) = -(β * ∑ i ∈ s, p i * H i) := by
    calc
      ∑ i ∈ s, p i * -(β * H i) = ∑ i ∈ s, -(β * (p i * H i)) :=
        sum_congr rfl fun _ _ ↦ by ring
      _ = -(β * ∑ i ∈ s, p i * H i) := by rw [sum_neg_distrib, ← mul_sum]
  rw [hmul]
  calc
    ∑ i ∈ s, p i * H i + β⁻¹ * ∑ i ∈ s, p i * Real.log (p i)
      = β * (∑ i ∈ s, p i * H i) / β + (∑ i ∈ s, p i * Real.log (p i)) / β := by
        rw [mul_div_cancel_left₀ _ hβ, div_eq_inv_mul]
    _ = -(-(β * ∑ i ∈ s, p i * H i) - ∑ i ∈ s, p i * Real.log (p i)) / β := by ring

/-- Finite free-energy variational bound on the simplex: for any simplex weight `p` on `s` and
inverse temperature `β > 0`, `s.softmin β H` is bounded above by the expected energy plus `β⁻¹`
times negative Shannon entropy. -/
theorem softmin_le_sum_mul_add_inv_mul_sum_mul_log {s : Finset ι} {p : ι → ℝ}
    (hp : s.IsSimplexWeightOn p) {β : ℝ} (hβ : 0 < β) (H : ι → ℝ) :
    s.softmin β H ≤ ∑ i ∈ s, p i * H i + β⁻¹ * ∑ i ∈ s, p i * Real.log (p i) := by
  rw [softmin_def, sum_mul_add_inv_mul_sum_mul_log_eq_neg_div s p hβ.ne' H]
  exact div_le_div_of_nonneg_right
    (neg_le_neg (sum_mul_sub_sum_mul_log_le_logSumExp hp fun j ↦ -(β * H j))) hβ.le

/-- Equality in the finite free-energy simplex variational bound at `β > 0` holds if and only if
`p` agrees on `s` with the Boltzmann weight `s.softmax (fun j ↦ -(β * H j))`. -/
theorem sum_mul_add_inv_mul_sum_mul_log_eq_softmin_iff {s : Finset ι} {p : ι → ℝ}
    (hp : s.IsSimplexWeightOn p) {β : ℝ} (hβ : 0 < β) (H : ι → ℝ) :
    ∑ i ∈ s, p i * H i + β⁻¹ * ∑ i ∈ s, p i * Real.log (p i) = s.softmin β H ↔
      ∀ i ∈ s, p i = s.softmax (fun j ↦ -(β * H j)) i := by
  rw [softmin_def, sum_mul_add_inv_mul_sum_mul_log_eq_neg_div s p hβ.ne' H,
    div_left_inj₀ hβ.ne', neg_inj]
  exact sum_mul_sub_sum_mul_log_eq_logSumExp_iff hp fun j ↦ -(β * H j)

/-- Finite Gibbs variational principle on the simplex: on a nonempty finite set `s` at `β > 0`,
`s.softmin β H` is the least value of
`∑ i ∈ s, p i * H i + β⁻¹ * ∑ i ∈ s, p i * Real.log (p i)` over all simplex weights `p` on `s`. -/
theorem isLeast_sum_mul_add_inv_mul_entropy {s : Finset ι} (hs : s.Nonempty) {β : ℝ}
    (hβ : 0 < β) (H : ι → ℝ) :
    IsLeast
      ((fun p : ι → ℝ ↦ ∑ i ∈ s, p i * H i + β⁻¹ * ∑ i ∈ s, p i * Real.log (p i)) ''
        {p | s.IsSimplexWeightOn p})
      (s.softmin β H) := by
  refine ⟨⟨s.softmax (fun j ↦ -(β * H j)), isSimplexWeightOn_softmax hs _, ?_⟩, ?_⟩
  · exact (sum_mul_add_inv_mul_sum_mul_log_eq_softmin_iff
      (isSimplexWeightOn_softmax hs _) hβ H).mpr fun _ _ ↦ rfl
  · rintro _ ⟨p, hp, rfl⟩
    exact softmin_le_sum_mul_add_inv_mul_sum_mul_log hp hβ H

/-! ### Softmin bounds and zero- and high-temperature ground-state limits -/

/-- Shifting the energy function `H` by a constant `c` shifts `s.softmin β` by `c` whenever `s` is
nonempty and `β ≠ 0`. -/
theorem softmin_add_const {s : Finset ι} (hs : s.Nonempty) {β : ℝ} (hβ : β ≠ 0) (H : ι → ℝ)
    (c : ℝ) :
    s.softmin β (fun i ↦ H i + c) = s.softmin β H + c := by
  have hshift :
      (fun i ↦ -(β * (H i + c))) = fun i ↦ -(β * H i) + -(β * c) := by
    ext i
    ring
  rw [softmin_def, softmin_def, hshift, logSumExp_add_const hs (fun i ↦ -(β * H i)) (-(β * c))]
  have hlin :
      -(s.logSumExp (fun i ↦ -(β * H i)) + -(β * c)) =
        -s.logSumExp (fun i ↦ -(β * H i)) + β * c := by ring
  rw [hlin, add_div, mul_div_cancel_left₀ c hβ]

/-- On a nonempty finite set `s`, the set of ground states attaining `s.inf' hs H` has strictly
positive `Set.ncard` multiplicity. -/
theorem groundState_ncard_pos {s : Finset ι} (hs : s.Nonempty) (H : ι → ℝ) :
    0 < Set.ncard {i ∈ (s : Set ι) | H i = s.inf' hs H} := by
  obtain ⟨i₀, hi₀, hmin⟩ := s.exists_mem_eq_inf' hs H
  exact (Set.ncard_pos (s.finite_toSet.subset (Set.sep_subset _ _))).mpr
    ⟨i₀, mem_coe.mpr hi₀, hmin.symm⟩

/-- On a nonempty finite set `s`, the `Set.ncard` multiplicity of ground states attaining
`s.inf' hs H` is at most `s.card`. -/
theorem groundState_ncard_le_card {s : Finset ι} (hs : s.Nonempty) (H : ι → ℝ) :
    Set.ncard {i ∈ (s : Set ι) | H i = s.inf' hs H} ≤ s.card := by
  simpa only [Set.ncard_coe_finset] using
    Set.ncard_le_ncard (Set.sep_subset (s : Set ι) fun i ↦ H i = s.inf' hs H) s.finite_toSet

private lemma ncard_groundState_mul_exp_le_sum_exp {s : Finset ι} (hs : s.Nonempty) (β : ℝ)
    (H : ι → ℝ) :
    (Set.ncard {j ∈ (s : Set ι) | H j = s.inf' hs H} : ℝ) *
        Real.exp (-(β * s.inf' hs H)) ≤
      ∑ j ∈ s, Real.exp (-(β * H j)) := by
  classical
  let s₀ := s.filter (fun j ↦ H j = s.inf' hs H)
  have hncard : Set.ncard {j ∈ (s : Set ι) | H j = s.inf' hs H} = s₀.card := by
    simp only [s₀, ← Set.ncard_coe_finset, coe_filter, mem_coe]
  calc
    (Set.ncard {j ∈ (s : Set ι) | H j = s.inf' hs H} : ℝ) * Real.exp (-(β * s.inf' hs H))
      = ∑ _ ∈ s₀, Real.exp (-(β * s.inf' hs H)) := by rw [hncard, sum_const, nsmul_eq_mul]
    _ = ∑ j ∈ s₀, Real.exp (-(β * H j)) :=
        sum_congr rfl fun j hj ↦ by rw [(mem_filter.mp hj).2]
    _ ≤ ∑ j ∈ s, Real.exp (-(β * H j)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ s) fun _ _ _ ↦ Real.exp_nonneg _

private lemma sup'_neg_mul_eq_neg_mul_inf' {s : Finset ι} (hs : s.Nonempty) {β : ℝ}
    (hβ : 0 ≤ β) (H : ι → ℝ) :
    s.sup' hs (fun i ↦ -(β * H i)) = -(β * s.inf' hs H) := by
  refine le_antisymm (s.sup'_le hs _ fun i hi ↦ ?_) ?_
  · exact neg_le_neg (mul_le_mul_of_nonneg_left (s.inf'_le H hi) hβ)
  · obtain ⟨i₀, hi₀, hmin⟩ := s.exists_mem_eq_inf' hs H
    simpa only [hmin] using s.le_sup' (fun i ↦ -(β * H i)) hi₀

/-- Lower sandwich bound for `Finset.softmin` at positive inverse temperature `β > 0`:
`s.inf' hs H - Real.log s.card / β ≤ s.softmin β H`. -/
theorem inf'_sub_log_card_div_le_softmin {s : Finset ι} (hs : s.Nonempty) {β : ℝ}
    (hβ : 0 < β) (H : ι → ℝ) :
    s.inf' hs H - Real.log s.card / β ≤ s.softmin β H := by
  have hbound := logSumExp_le_sup'_add_log_card hs (fun i ↦ -(β * H i))
  rw [sup'_neg_mul_eq_neg_mul_inf' hs hβ.le H] at hbound
  rw [softmin_def, le_div_iff₀ hβ, sub_mul, div_mul_cancel₀ _ hβ.ne']
  linarith

/-- Sharp upper sandwich bound for `Finset.softmin` at positive inverse temperature `β > 0`,
accounting for the ground-state degeneracy `Set.ncard {i ∈ (s : Set ι) | H i = s.inf' hs H}`. -/
theorem softmin_le_inf'_sub_log_ncard_div {s : Finset ι} (hs : s.Nonempty) {β : ℝ}
    (hβ : 0 < β) (H : ι → ℝ) :
    s.softmin β H ≤
      s.inf' hs H - Real.log (Set.ncard {i ∈ (s : Set ι) | H i = s.inf' hs H}) / β := by
  set g : ℝ := (Set.ncard {i ∈ (s : Set ι) | H i = s.inf' hs H} : ℝ)
  have hg_pos : 0 < g := Nat.cast_pos.mpr (groundState_ncard_pos hs H)
  have hlog : Real.log g + -(β * s.inf' hs H) ≤ s.logSumExp (fun i ↦ -(β * H i)) := by
    have h1 := Real.log_le_log (mul_pos hg_pos (Real.exp_pos _))
      (ncard_groundState_mul_exp_le_sum_exp hs β H)
    rwa [Real.log_mul hg_pos.ne' (Real.exp_ne_zero _), Real.log_exp, ← logSumExp_def] at h1
  rw [softmin_def, div_le_iff₀ hβ, sub_mul, div_mul_cancel₀ _ hβ.ne']
  linarith

/-- For every nonempty finite set `s` and `β > 0`, `s.softmin β H ≤ s.inf' hs H`. -/
theorem softmin_le_inf' {s : Finset ι} (hs : s.Nonempty) {β : ℝ} (hβ : 0 < β) (H : ι → ℝ) :
    s.softmin β H ≤ s.inf' hs H := by
  have hpos : 1 ≤ Set.ncard {i ∈ (s : Set ι) | H i = s.inf' hs H} :=
    Nat.one_le_iff_ne_zero.mpr (groundState_ncard_pos hs H).ne'
  have hdiv : 0 ≤ Real.log (Set.ncard {i ∈ (s : Set ι) | H i = s.inf' hs H}) / β :=
    div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hpos)) hβ.le
  linarith [softmin_le_inf'_sub_log_ncard_div hs hβ H]

/-- Zero-temperature free-energy limit: as `β → +∞`, `s.softmin β H` converges to the ground-state
energy `s.inf' hs H`. -/
theorem tendsto_softmin_atTop {s : Finset ι} (hs : s.Nonempty) (H : ι → ℝ) :
    Filter.Tendsto (fun β : ℝ ↦ s.softmin β H) Filter.atTop (nhds (s.inf' hs H)) := by
  have hdiv0 :
      Filter.Tendsto (fun β : ℝ ↦ Real.log s.card / β) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hlow :
      Filter.Tendsto (fun β : ℝ ↦ s.inf' hs H - Real.log s.card / β) Filter.atTop
        (nhds (s.inf' hs H)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hdiv0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    exact inf'_sub_log_card_div_le_softmin hs hβ H
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    exact softmin_le_inf' hs hβ H

/-- Multiplicity-sharpened exponential Boltzmann bound relative to the ground-state energy: on any
nonempty finite set `s` and for any real `β`, the Boltzmann weight at `i` is bounded above by the
reciprocal ground-state multiplicity times `Real.exp (-(β * (H i - s.inf' hs H)))`. -/
theorem softmax_neg_mul_le_inv_ncard_mul_exp_neg {s : Finset ι} (hs : s.Nonempty) (β : ℝ)
    (H : ι → ℝ) (i : ι) :
    s.softmax (fun j ↦ -(β * H j)) i ≤
      (Set.ncard {j ∈ (s : Set ι) | H j = s.inf' hs H} : ℝ)⁻¹ *
        Real.exp (-(β * (H i - s.inf' hs H))) := by
  set g : ℝ := (Set.ncard {j ∈ (s : Set ι) | H j = s.inf' hs H} : ℝ)
  have hg : 0 < g := Nat.cast_pos.mpr (groundState_ncard_pos hs H)
  calc
    s.softmax (fun j ↦ -(β * H j)) i
      = Real.exp (-(β * H i)) / ∑ j ∈ s, Real.exp (-(β * H j)) := rfl
    _ ≤ Real.exp (-(β * H i)) / (g * Real.exp (-(β * s.inf' hs H))) :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _) (mul_pos hg (Real.exp_pos _))
          (ncard_groundState_mul_exp_le_sum_exp hs β H)
    _ = g⁻¹ * (Real.exp (-(β * H i)) / Real.exp (-(β * s.inf' hs H))) := by
        rw [div_mul_eq_div_div_swap, inv_eq_one_div, one_div_mul_eq_div]
    _ = g⁻¹ * Real.exp (-(β * (H i - s.inf' hs H))) := by
        rw [← Real.exp_sub]
        congr 2
        ring

/-- Exponential Boltzmann bound relative to the ground-state energy: on any nonempty finite set `s`
and for any real `β`, the Boltzmann weight at `i` is bounded above by
`Real.exp (-(β * (H i - s.inf' hs H)))`. -/
theorem softmax_neg_mul_le_exp_neg {s : Finset ι} (hs : s.Nonempty) (β : ℝ) (H : ι → ℝ)
    (i : ι) :
    s.softmax (fun j ↦ -(β * H j)) i ≤ Real.exp (-(β * (H i - s.inf' hs H))) := by
  have hg : 1 ≤ (Set.ncard {j ∈ (s : Set ι) | H j = s.inf' hs H} : ℝ) :=
    Nat.one_le_cast.mpr (groundState_ncard_pos hs H)
  exact (softmax_neg_mul_le_inv_ncard_mul_exp_neg hs β H i).trans
    (mul_le_of_le_one_left (Real.exp_nonneg _) (inv_le_one_of_one_le₀ hg))

/-- Multiplicity-sharpened exponential tail bound for Boltzmann mass on any finite set `t` whose
elements satisfy `s.inf' hs H + Δ ≤ H i` for `0 ≤ β`. -/
theorem sum_softmax_neg_mul_le_card_div_ncard_mul_exp {s : Finset ι} (hs : s.Nonempty) {β : ℝ}
    (hβ : 0 ≤ β) (H : ι → ℝ) (t : Finset ι) {Δ : ℝ}
    (hΔ : ∀ i ∈ t, s.inf' hs H + Δ ≤ H i) :
    ∑ i ∈ t, s.softmax (fun j ↦ -(β * H j)) i ≤
      (t.card / (Set.ncard {j ∈ (s : Set ι) | H j = s.inf' hs H} : ℝ)) *
        Real.exp (-(β * Δ)) := by
  set g : ℝ := (Set.ncard {j ∈ (s : Set ι) | H j = s.inf' hs H} : ℝ)
  calc
    ∑ i ∈ t, s.softmax (fun j ↦ -(β * H j)) i
      ≤ ∑ _ ∈ t, g⁻¹ * Real.exp (-(β * Δ)) := by
        refine sum_le_sum fun i hi ↦
          (softmax_neg_mul_le_inv_ncard_mul_exp_neg hs β H i).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_))
          (inv_nonneg.mpr (Nat.cast_nonneg _))
        exact mul_le_mul_of_nonneg_left (by linarith [hΔ i hi]) hβ
    _ = (t.card / g) * Real.exp (-(β * Δ)) := by
        rw [sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_assoc]

/-- Uniform exponential tail bound for Boltzmann mass on any finite set `t` whose elements satisfy
`s.inf' hs H + Δ ≤ H i` for `0 ≤ β`. -/
theorem sum_softmax_neg_mul_le_card_mul_exp {s : Finset ι} (hs : s.Nonempty) {β : ℝ}
    (hβ : 0 ≤ β) (H : ι → ℝ) (t : Finset ι) {Δ : ℝ}
    (hΔ : ∀ i ∈ t, s.inf' hs H + Δ ≤ H i) :
    ∑ i ∈ t, s.softmax (fun j ↦ -(β * H j)) i ≤ t.card * Real.exp (-(β * Δ)) := by
  have hg : 1 ≤ (Set.ncard {j ∈ (s : Set ι) | H j = s.inf' hs H} : ℝ) :=
    Nat.one_le_cast.mpr (groundState_ncard_pos hs H)
  exact (sum_softmax_neg_mul_le_card_div_ncard_mul_exp hs hβ H t hΔ).trans
    (mul_le_mul_of_nonneg_right (div_le_self (Nat.cast_nonneg _) hg) (Real.exp_nonneg _))

private lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun β : ℝ ↦ Real.exp (-(β * c))) Filter.atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp
    (Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.atTop_mul_const hc))

private lemma tendsto_sum_zero {α : Type*} (t : Finset α) (g : α → ℝ → ℝ)
    (hg : ∀ j ∈ t, Filter.Tendsto (g j) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun β ↦ ∑ j ∈ t, g j β) Filter.atTop (nhds 0) := by
  classical
  induction t using Finset.induction with
  | empty => exact tendsto_const_nhds
  | insert a u ha ih =>
    simp_rw [sum_insert ha]
    simpa only [add_zero] using
      (hg a (mem_insert_self a u)).add (ih fun j hj ↦ hg j (mem_insert_of_mem hj))

/-- Excited-state Boltzmann suppression: if `s.inf' hs H < H i`, then the Boltzmann weight at `i`
tends to `0` as `β → +∞`. -/
theorem tendsto_softmax_neg_mul_atTop_of_gt {s : Finset ι} (hs : s.Nonempty) (H : ι → ℝ)
    {i : ι} (hi : s.inf' hs H < H i) :
    Filter.Tendsto (fun β : ℝ ↦ s.softmax (fun j ↦ -(β * H j)) i) Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_exp_neg_mul_atTop (sub_pos.mpr hi))
    (fun _ ↦ s.softmax_nonneg _ i)
    (fun β ↦ softmax_neg_mul_le_exp_neg hs β H i)

/-- Ground-state Boltzmann concentration: if `H i = s.inf' hs H`, then as `β → +∞` the Boltzmann
weight at `i` converges to the reciprocal ground-state multiplicity
`(Set.ncard {j ∈ (s : Set ι) | H j = s.inf' hs H} : ℝ)⁻¹`. -/
theorem tendsto_softmax_neg_mul_atTop_of_eq_inf' {s : Finset ι} (hs : s.Nonempty) (H : ι → ℝ)
    {i : ι} (hmin : H i = s.inf' hs H) :
    Filter.Tendsto (fun β : ℝ ↦ s.softmax (fun j ↦ -(β * H j)) i) Filter.atTop
      (nhds ((Set.ncard {j ∈ (s : Set ι) | H j = s.inf' hs H} : ℝ)⁻¹)) := by
  classical
  let E₀ := s.inf' hs H
  have hmin' : H i = E₀ := hmin
  let s₀ := s.filter (fun j ↦ H j = E₀)
  let s₁ := s.filter (fun j ↦ ¬ H j = E₀)
  have hncard : Set.ncard {j ∈ (s : Set ι) | H j = E₀} = s₀.card := by
    simp only [s₀, ← Set.ncard_coe_finset, coe_filter, mem_coe]
  have hcard_ne : (Set.ncard {j ∈ (s : Set ι) | H j = E₀} : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (groundState_ncard_pos hs H).ne'
  have hrew (β : ℝ) :
      s.softmax (fun j ↦ -(β * H j)) i = (∑ j ∈ s, Real.exp (-(β * (H j - E₀))))⁻¹ := by
    have hsplit (j : ι) :
        Real.exp (-(β * H j)) =
          Real.exp (-(β * (H j - E₀))) * Real.exp (-(β * E₀)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      s.softmax (fun j ↦ -(β * H j)) i
        = 1 * Real.exp (-(β * E₀)) /
            ((∑ j ∈ s, Real.exp (-(β * (H j - E₀)))) * Real.exp (-(β * E₀))) := by
          simp_rw [softmax_apply, hmin', one_mul, hsplit, ← sum_mul]
      _ = (∑ j ∈ s, Real.exp (-(β * (H j - E₀))))⁻¹ := by
          rw [mul_div_mul_right _ _ (Real.exp_ne_zero _), one_div]
  simp_rw [hrew]
  refine Filter.Tendsto.inv₀ ?_ hcard_ne
  have hpart (β : ℝ) :
      ∑ j ∈ s, Real.exp (-(β * (H j - E₀))) =
        (Set.ncard {j ∈ (s : Set ι) | H j = E₀} : ℝ) +
          ∑ j ∈ s₁, Real.exp (-(β * (H j - E₀))) := by
    rw [← sum_filter_add_sum_filter_not s (fun j ↦ H j = E₀)]
    congr 1
    calc
      ∑ j ∈ s₀, Real.exp (-(β * (H j - E₀)))
        = ∑ _ ∈ s₀, (1 : ℝ) := by
            refine sum_congr rfl fun j hj ↦ ?_
            rw [(mem_filter.mp hj).2, sub_self, mul_zero, neg_zero, Real.exp_zero]
      _ = s₀.card := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ = (Set.ncard {j ∈ (s : Set ι) | H j = E₀} : ℝ) := by rw [hncard]
  simp_rw [hpart]
  have hs₁ :
      Filter.Tendsto (fun β : ℝ ↦ ∑ j ∈ s₁, Real.exp (-(β * (H j - E₀))))
        Filter.atTop (nhds 0) :=
    tendsto_sum_zero s₁ (fun j β ↦ Real.exp (-(β * (H j - E₀)))) fun j hj ↦
      tendsto_exp_neg_mul_atTop (sub_pos.mpr
        (lt_of_le_of_ne (s.inf'_le H (mem_filter.mp hj).1) (Ne.symm (mem_filter.mp hj).2)))
  simpa only [add_zero] using tendsto_const_nhds.add hs₁

/-- High-temperature Boltzmann limit: on a nonempty finite set `s`, as `β → 0` every Boltzmann
weight `s.softmax (fun j ↦ -(β * H j)) i` converges to the uniform weight `(s.card : ℝ)⁻¹`. -/
theorem tendsto_softmax_neg_mul_nhds_zero {s : Finset ι} (hs : s.Nonempty) (H : ι → ℝ)
    (i : ι) :
    Filter.Tendsto (fun β : ℝ ↦ s.softmax (fun j ↦ -(β * H j)) i)
      (nhds 0) (nhds ((s.card : ℝ)⁻¹)) := by
  have hcont : ContinuousAt (fun β : ℝ ↦ s.softmax (fun j ↦ -(β * H j)) i) 0 := by
    simp only [softmax_apply]
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (s.sum_exp_pos hs _).ne'
  simpa only [zero_mul, neg_zero, softmax_const hs 0 i] using hcont.tendsto

end General

section Witnesses

/-! ### Non-vacuity and separation witnesses on `Fin 2` -/

/-- Positive non-vacuity witness on the nontrivial carrier `Fin 2`: `Finset.univ` admits a
probability simplex weight. -/
theorem exists_isSimplexWeightOn_fin2 :
    ∃ p : Fin 2 → ℝ, (univ : Finset (Fin 2)).IsSimplexWeightOn p :=
  ⟨(univ : Finset (Fin 2)).softmax 0, isSimplexWeightOn_softmax univ_nonempty 0⟩

/-- Negative non-tautology separation witness on the nontrivial carrier `Fin 2`: there exists a
vector `p : Fin 2 → ℝ` that is not a probability simplex weight on `Finset.univ`. -/
theorem exists_not_isSimplexWeightOn_fin2 :
    ∃ p : Fin 2 → ℝ, ¬ (univ : Finset (Fin 2)).IsSimplexWeightOn p :=
  ⟨0, fun h ↦ by
    have h01 : (0 : ℝ) = 1 := by simpa using h.2
    exact one_ne_zero h01.symm⟩

end Witnesses

end Finset
