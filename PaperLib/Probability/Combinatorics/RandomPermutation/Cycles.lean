module

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Moments.Variance

import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Fixed-Point Moments, Uniform Cycle-Length Law, and Harmonic Cycle Expectations

Distributional laws and moments of fixed points, cycle lengths, and total cycle counts for a
uniformly distributed random permutation $\sigma \in \mathfrak{S}_\alpha = \mathrm{Perm}(\alpha)$
under `Equiv.Perm.uniformMeasure α`:

1. **Fixed-point rencontre law and moments**: Normalized rencontre point masses, alternating-sum
   and derangement formulas, mean $1$ on nonempty types ($0$ when empty), and second moment $2$ and
   variance $1$ on nontrivial types ($0$ variance on singletons and empty types).
2. **Uniform cycle-length law and harmonic cycle-count expectation**: Explicit cycle-contraction
   equivalence `Equiv.Perm.cycleLengthSuccEquiv`, $(|\alpha| - 1)!$ fiber count and uniform
   $1 / |\alpha|$ cycle-length law, linear upper tail, mean cycle length $(|\alpha| + 1) / 2$,
   unconditional harmonic expectation $\mathbb{E}[\mathrm{totalCycleCount}] = H_{|\alpha|}$, and
   logarithmic upper and lower bounds.
3. **Concrete `Fin 3` witnesses**: Explicit cycle-count separation between `1` and `finRotate 3`
   and an active probability-space witness realizing mean total cycle count $11 / 6$, mean cycle
   length $2$, and fixed-point variance $1$.

## Main declarations

- `Equiv.Perm.card_rencontres_eq_rencontreNumber`,
  `Equiv.Perm.uniformMeasure_real_fixedPointCount_eq`,
  `Equiv.Perm.uniformMeasure_real_fixedPointCount_eq_altSum`,
  `Equiv.Perm.uniformMeasure_real_derangements`,
  `Equiv.Perm.uniformMeasure_real_derangements_eq_altSum`,
  `Equiv.Perm.integral_fixedPointCount_uniformMeasure`,
  `Equiv.Perm.integral_sq_fixedPointCount_uniformMeasure`,
  `Equiv.Perm.variance_fixedPointCount_uniformMeasure`.
- `Equiv.Perm.cycleLengthSuccEquiv`, `Equiv.Perm.card_filter_cycleLength_eq`,
  `Equiv.Perm.uniformMeasure_real_cycleLength_eq`,
  `Equiv.Perm.uniformMeasure_real_lt_cycleLength`,
  `Equiv.Perm.integral_cycleLength_uniformMeasure`,
  `Equiv.Perm.integral_inv_cycleLength_uniformMeasure`,
  `Equiv.Perm.integral_totalCycleCount_uniformMeasure`,
  `Equiv.Perm.log_add_one_le_integral_totalCycleCount_uniformMeasure`,
  `Equiv.Perm.integral_totalCycleCount_uniformMeasure_le_one_add_log`.
- `Equiv.Perm.exists_totalCycleCount_ne_fin_three`,
  `Equiv.Perm.exists_measurableSpace_perm_fin_three_moments`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

namespace Equiv.Perm

section FixedPointMoments

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- On any finite type $\alpha$, `#(rencontres α k) = Nat.rencontreNumber (Fintype.card α) k`. -/
theorem card_rencontres_eq_rencontreNumber (k : ℕ) :
    #(rencontres α k) = Nat.rencontreNumber (Fintype.card α) k := by
  rw [card_rencontres_eq_choose_mul_numDerangements,
    ← Nat.rencontreNumber_eq_choose_mul_numDerangements]

private lemma fixedPointCount_cast_eq_sum_ite (σ : Perm α) :
    (σ.fixedPointCount : ℝ) = ∑ x : α, if σ x = x then (1 : ℝ) else 0 := by
  rw [fixedPointCount_eq_card_filter, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp

private lemma integral_ite_one_uniformMeasure {β : Type*} [Finite β]
    [MeasurableSpace (Perm β)] [MeasurableSingletonClass (Perm β)] (P : Perm β → Prop)
    [DecidablePred P] :
    ∫ σ, (if P σ then (1 : ℝ) else 0) ∂uniformMeasure β =
      (uniformMeasure β).real {σ : Perm β | P σ} := by
  classical
  let _ : Fintype (Perm β) := Fintype.ofFinite (Perm β)
  have heq : (fun σ : Perm β ↦ if P σ then (1 : ℝ) else 0) =
      {σ : Perm β | P σ}.indicator (1 : Perm β → ℝ) := by
    ext σ
    by_cases h : P σ <;> simp [h]
  rw [heq, integral_indicator_one (_root_.Set.Finite.measurableSet (_root_.Set.toFinite _))]

section WithMeasure

variable [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)]

/-- Exact rencontre point masses under `uniformMeasure α`:
$\mathbb{P}(\mathrm{fixedPointCount}(\sigma) = k) = e_k(|\alpha|) / |\alpha|!$. -/
theorem uniformMeasure_real_fixedPointCount_eq (k : ℕ) :
    (uniformMeasure α).real {σ : Perm α | σ.fixedPointCount = k} =
      (Nat.rencontreNumber (Fintype.card α) k : ℝ) / ((Fintype.card α).factorial : ℝ) := by
  have heq : {σ : Perm α | σ.fixedPointCount = k} = (rencontres α k : _root_.Set (Perm α)) := by
    ext σ
    simp
  rw [heq, uniformMeasure_real_finset, card_rencontres_eq_rencontreNumber]

/-- Alternating-sum formula for the fixed-point distribution ($k \le |\alpha|$):
$\mathbb{P}(\mathrm{fixedPointCount}(\sigma) = k) =
\frac{1}{k!} \sum_{j=0}^{|\alpha|-k} \frac{(-1)^j}{j!}$. -/
theorem uniformMeasure_real_fixedPointCount_eq_altSum {k : ℕ} (hk : k ≤ Fintype.card α) :
    (uniformMeasure α).real {σ : Perm α | σ.fixedPointCount = k} =
      (1 / (k.factorial : ℝ)) *
        ∑ j ∈ Finset.range (Fintype.card α - k + 1), (-1 : ℝ) ^ j / (j.factorial : ℝ) := by
  rw [uniformMeasure_real_fixedPointCount_eq,
    Nat.rencontreNumber_eq_factorial_div_mul_altSum_real hk]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (Fintype.card α))]

omit [DecidableEq α] in
/-- Derangement probability under `uniformMeasure α`:
$\mathbb{P}(\sigma \in \mathrm{derangements}(\alpha)) = d_{|\alpha|} / |\alpha|!$. -/
theorem uniformMeasure_real_derangements :
    (uniformMeasure α).real (derangements α) =
      (numDerangements (Fintype.card α) : ℝ) / ((Fintype.card α).factorial : ℝ) := by
  classical
  have heq : (derangements α : _root_.Set (Perm α)) = {σ : Perm α | σ.fixedPointCount = 0} := by
    ext σ
    exact mem_derangements_iff_fixedPointCount_eq_zero
  rw [heq, uniformMeasure_real_fixedPointCount_eq, Nat.rencontreNumber_zero]

omit [DecidableEq α] in
/-- Alternating-sum formula for the derangement probability:
$\mathbb{P}(\sigma \in \mathrm{derangements}(\alpha)) = \sum_{j=0}^{|\alpha|} \frac{(-1)^j}{j!}$. -/
theorem uniformMeasure_real_derangements_eq_altSum :
    (uniformMeasure α).real (derangements α) =
      ∑ j ∈ Finset.range (Fintype.card α + 1), (-1 : ℝ) ^ j / (j.factorial : ℝ) := by
  classical
  have heq : (derangements α : _root_.Set (Perm α)) = {σ : Perm α | σ.fixedPointCount = 0} := by
    ext σ
    exact mem_derangements_iff_fixedPointCount_eq_zero
  rw [heq]
  simpa using uniformMeasure_real_fixedPointCount_eq_altSum (Nat.zero_le (Fintype.card α))

/-- On any nonempty finite type $\alpha$, the expected number of fixed points under
`uniformMeasure α` equals $1$. -/
theorem integral_fixedPointCount_uniformMeasure [Nonempty α] :
    ∫ σ, (σ.fixedPointCount : ℝ) ∂uniformMeasure α = 1 := by
  simp_rw [fixedPointCount_cast_eq_sum_ite]
  rw [integral_finsetSum _ (fun x _ ↦ integrable_uniformMeasure _)]
  have hterm (x : α) :
      ∫ σ, (if σ x = x then (1 : ℝ) else 0) ∂uniformMeasure α = (Fintype.card α : ℝ)⁻¹ := by
    rw [integral_ite_one_uniformMeasure, uniformMeasure_real_apply_eq]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

omit [MeasurableSingletonClass (Perm α)] in
/-- On an empty type $\alpha$, the expected fixed-point count under `uniformMeasure α` is $0$. -/
theorem integral_fixedPointCount_uniformMeasure_of_isEmpty [IsEmpty α] :
    ∫ σ, (σ.fixedPointCount : ℝ) ∂uniformMeasure α = 0 := by
  simp_rw [fixedPointCount_cast_eq_sum_ite]
  simp

omit [MeasurableSingletonClass (Perm α)] in
/-- On an empty type $\alpha$, the second moment of `fixedPointCount` under `uniformMeasure α` is
$0$. -/
theorem integral_sq_fixedPointCount_uniformMeasure_of_isEmpty [IsEmpty α] :
    ∫ σ, (σ.fixedPointCount : ℝ) ^ 2 ∂uniformMeasure α = 0 := by
  simp_rw [fixedPointCount_cast_eq_sum_ite]
  simp

omit [MeasurableSingletonClass (Perm α)] in
/-- On an empty type $\alpha$, the variance of `fixedPointCount` under `uniformMeasure α` is $0$. -/
theorem variance_fixedPointCount_uniformMeasure_of_isEmpty [IsEmpty α] :
    ProbabilityTheory.variance (fun σ : Perm α ↦ (σ.fixedPointCount : ℝ))
      (uniformMeasure α) = 0 := by
  have hzero : (fun σ : Perm α ↦ (σ.fixedPointCount : ℝ)) = 0 := by
    ext σ
    simp [fixedPointCount_cast_eq_sum_ite]
  rw [hzero, ProbabilityTheory.variance_zero]

/-- On any nontrivial finite type $\alpha$ ($|\alpha| \ge 2$), the second moment of
`fixedPointCount` under `uniformMeasure α` equals $2$. -/
theorem integral_sq_fixedPointCount_uniformMeasure [Nontrivial α] :
    ∫ σ, (σ.fixedPointCount : ℝ) ^ 2 ∂uniformMeasure α = 2 := by
  have hsq (σ : Perm α) : (σ.fixedPointCount : ℝ) ^ 2 =
      ∑ x : α, ∑ y : α, if σ x = x ∧ σ y = y then (1 : ℝ) else 0 := by
    rw [fixedPointCount_cast_eq_sum_ite, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hx : σ x = x <;> by_cases hy : σ y = y <;> simp [hx, hy]
  simp_rw [hsq]
  rw [integral_finsetSum _ (fun x _ ↦ integrable_uniformMeasure _)]
  have hn2 : 2 ≤ Fintype.card α := Fintype.one_lt_card
  have hn0 : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (Fintype.card α : ℝ) - 1 ≠ 0 := by
    have h1 : (2 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hn2
    linarith
  have hrow (x : α) :
      (∫ σ, (∑ y : α, if σ x = x ∧ σ y = y then (1 : ℝ) else 0) ∂uniformMeasure α) =
        (Fintype.card α : ℝ)⁻¹ + ((Fintype.card α : ℝ) - 1) *
          (1 / ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))) := by
    rw [integral_finsetSum _ (fun y _ ↦ integrable_uniformMeasure _),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have hdiag : (∫ σ, (if σ x = x ∧ σ x = x then (1 : ℝ) else 0) ∂uniformMeasure α) =
        (Fintype.card α : ℝ)⁻¹ := by
      simp only [and_self]
      rw [integral_ite_one_uniformMeasure, uniformMeasure_real_apply_eq]
    have hoff : ∀ y ∈ Finset.univ.erase x,
        (∫ σ, (if σ x = x ∧ σ y = y then (1 : ℝ) else 0) ∂uniformMeasure α) =
          1 / ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1)) := fun y hy ↦ by
      have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
      rw [integral_ite_one_uniformMeasure, uniformMeasure_real_apply_pair_eq hne hne]
    rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_one]
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hn0, hn1]
  ring

/-- On any nontrivial finite type $\alpha$ ($|\alpha| \ge 2$), the variance of `fixedPointCount`
under `uniformMeasure α` equals $1$. -/
theorem variance_fixedPointCount_uniformMeasure [Nontrivial α] :
    ProbabilityTheory.variance (fun σ : Perm α ↦ (σ.fixedPointCount : ℝ))
      (uniformMeasure α) = 1 := by
  rw [ProbabilityTheory.variance_eq_sub MemLp.of_discrete]
  change (∫ σ, (σ.fixedPointCount : ℝ) ^ 2 ∂uniformMeasure α) -
    (∫ σ, (σ.fixedPointCount : ℝ) ∂uniformMeasure α) ^ 2 = 1
  rw [integral_sq_fixedPointCount_uniformMeasure, integral_fixedPointCount_uniformMeasure]
  norm_num

/-- On a singleton type $\alpha$, the second moment of `fixedPointCount` equals $1$. -/
theorem integral_sq_fixedPointCount_uniformMeasure_of_unique [Unique α] :
    ∫ σ, (σ.fixedPointCount : ℝ) ^ 2 ∂uniformMeasure α = 1 := by
  have hconst (σ : Perm α) : (σ.fixedPointCount : ℝ) ^ 2 = 1 := by
    rw [Subsingleton.elim σ 1, fixedPointCount_one, Fintype.card_unique]
    norm_num
  simp_rw [hconst]
  simp

/-- On a singleton type $\alpha$, the variance of `fixedPointCount` under `uniformMeasure α`
vanishes. -/
theorem variance_fixedPointCount_uniformMeasure_of_unique [Unique α] :
    ProbabilityTheory.variance (fun σ : Perm α ↦ (σ.fixedPointCount : ℝ))
      (uniformMeasure α) = 0 := by
  rw [ProbabilityTheory.variance_eq_sub MemLp.of_discrete]
  change (∫ σ, (σ.fixedPointCount : ℝ) ^ 2 ∂uniformMeasure α) -
    (∫ σ, (σ.fixedPointCount : ℝ) ∂uniformMeasure α) ^ 2 = 0
  rw [integral_sq_fixedPointCount_uniformMeasure_of_unique, integral_fixedPointCount_uniformMeasure]
  norm_num

end WithMeasure

end FixedPointMoments

section CycleLengthLawAndHarmonic

section CycleContraction

private lemma cycleLength_subtypePerm {α : Type*} {p : α → Prop} {σ : Perm α}
    (h : ∀ z, p (σ z) ↔ p z) (y : {z : α // p z}) :
    (σ.subtypePerm h).cycleLength y = σ.cycleLength y.val := by
  have hiff (m : ℕ) : (σ.subtypePerm h).cycleLength y ∣ m ↔ σ.cycleLength y.val ∣ m := by
    rw [← pow_apply_eq_self_iff_cycleLength_dvd, ← pow_apply_eq_self_iff_cycleLength_dvd,
      Subtype.ext_iff, subtypePerm_pow, subtypePerm_apply]
  exact Nat.dvd_antisymm ((hiff _).mpr dvd_rfl) ((hiff _).mp dvd_rfl)

variable {α : Type*} [DecidableEq α]

private lemma pow_swap_mul_apply_of_lt {σ : Perm α} {x : α} {k : ℕ}
    (hσ : σ.cycleLength x = k + 1) :
    ∀ m ≤ k, ((Equiv.swap x (σ x) * σ) ^ m) (σ x) =
      if m = k then σ x else (σ ^ (m + 1)) x := by
  have ⟨hper, hmin⟩ := (cycleLength_eq_iff (Nat.succ_pos k)).mp hσ
  intro m hm
  induction m with
  | zero => rcases eq_or_ne 0 k with rfl | hk0 <;> simp [*]
  | succ m ih =>
    have hm_lt : m < k := Nat.lt_of_succ_le hm
    have ih' : ((Equiv.swap x (σ x) * σ) ^ m) (σ x) = (σ ^ (m + 1)) x := by
      simpa [hm_lt.ne] using ih hm_lt.le
    have hstep : σ ((σ ^ (m + 1)) x) = (σ ^ (m + 2)) x := by
      rw [← mul_apply, ← pow_succ' σ (m + 1)]
    rw [pow_succ', mul_apply, ih', mul_apply, hstep]
    rcases eq_or_lt_of_le hm with rfl | hmk
    · simp [hper]
    · rw [ite_eq_right hmk.ne]
      have hne_sx : (σ ^ (m + 2)) x ≠ σ x := fun heq ↦
        hmin (m + 1) (by omega) (by omega) (σ.injective (by simpa [← hstep] using heq))
      exact Equiv.swap_apply_of_ne_of_ne (hmin (m + 2) (by omega) (by omega)) hne_sx

private lemma pow_swap_ofSubtype_apply {x : α} (y : {z : α // z ≠ x})
    (τ : Perm {z : α // z ≠ x}) {k : ℕ} (hk : 1 ≤ k) (hτ : τ.cycleLength y = k) :
    ∀ m ≤ k, ((Equiv.swap x y.val * ofSubtype τ) ^ (m + 1)) x =
      if m = k then x else ((τ ^ m) y).val := by
  have ⟨hper, hmin⟩ := (cycleLength_eq_iff hk).mp hτ
  intro m hm
  induction m with
  | zero =>
    rw [ite_eq_right (by omega), zero_add, pow_one, pow_zero, one_apply, mul_apply,
      ofSubtype_apply_of_not_mem (p := (· ≠ x)) τ (not_not.mpr rfl), Equiv.swap_apply_left]
  | succ m ih =>
    have hm_lt : m < k := Nat.lt_of_succ_le hm
    have ih' : ((Equiv.swap x y.val * ofSubtype τ) ^ (m + 1)) x = ((τ ^ m) y).val := by
      simpa [hm_lt.ne] using ih hm_lt.le
    rw [pow_succ' _ (m + 1), mul_apply, ih', mul_apply,
      ofSubtype_apply_of_mem (p := (· ≠ x)) τ ((τ ^ m) y).property,
      show (τ ((τ ^ m) y)).val = ((τ ^ (m + 1)) y).val by rw [← mul_apply, ← pow_succ']]
    rcases eq_or_lt_of_le hm with rfl | hmk
    · simp [hper]
    · rw [ite_eq_right hmk.ne]
      exact Equiv.swap_apply_of_ne_of_ne ((τ ^ (m + 1)) y).property
        (Subtype.coe_ne_coe.mpr (hmin (m + 1) (by omega) hmk))

/-- Canonical cycle-contraction equivalence between permutations $\sigma \in \mathrm{Perm}(\alpha)$
with `σ.cycleLength x = k + 1` ($k \ge 1$) and pairs $(y, \tau)$ consisting of $y = \sigma(x) \ne x$
and a permutation $\tau$ of $\{z : \alpha \mid z \ne x\}$ with `τ.cycleLength y = k`. -/
def cycleLengthSuccEquiv (x : α) {k : ℕ} (hk : 1 ≤ k) :
    {σ : Perm α // σ.cycleLength x = k + 1} ≃
      (y : {z : α // z ≠ x}) × {τ : Perm {z : α // z ≠ x} // τ.cycleLength y = k} where
  toFun σ :=
    have hne : σ.val x ≠ x := fun heq ↦ by
      have h1 : σ.val.cycleLength x = 1 := (cycleLength_eq_one_iff σ.val x).mpr heq
      omega
    have hfix : (Equiv.swap x (σ.val x) * σ.val) x = x := by simp
    have hmem : ∀ z : α, ((Equiv.swap x (σ.val x) * σ.val) z ≠ x) ↔ (z ≠ x) :=
      fun z ↦ ⟨fun hz hzx ↦ hz (hzx ▸ hfix),
        fun hz htz ↦ hz ((Equiv.swap x (σ.val x) * σ.val).injective (htz.trans hfix.symm))⟩
    ⟨⟨σ.val x, hne⟩, ⟨(Equiv.swap x (σ.val x) * σ.val).subtypePerm hmem, by
      rw [cycleLength_subtypePerm, cycleLength_eq_iff hk]
      refine ⟨by simpa using pow_swap_mul_apply_of_lt σ.property k le_rfl, fun m hm0 hmk ↦ ?_⟩
      rw [pow_swap_mul_apply_of_lt σ.property m hmk.le, ite_eq_right hmk.ne]
      exact fun heq ↦ ((cycleLength_eq_iff (Nat.succ_pos k)).mp σ.property).2 m hm0 (by omega)
        (σ.val.injective (by simpa [pow_succ'] using heq))⟩⟩
  invFun p :=
    ⟨Equiv.swap x p.1.val * ofSubtype p.2.val, by
      rw [cycleLength_eq_iff (Nat.succ_pos k)]
      refine ⟨by simpa using pow_swap_ofSubtype_apply p.1 p.2.val hk p.2.property k le_rfl,
        fun m hm0 hmk ↦ ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'
      have hj : j < k := by omega
      rw [pow_swap_ofSubtype_apply p.1 p.2.val hk p.2.property j hj.le, ite_eq_right hj.ne]
      exact ((p.2.val ^ j) p.1).property⟩
  left_inv σ := by
    ext z
    by_cases hz : z = x
    · subst hz
      simp [ofSubtype_apply_of_not_mem (p := (· ≠ z)) _ (not_not.mpr rfl)]
    · simp [ofSubtype_apply_of_mem (p := (· ≠ x)) _ hz]
  right_inv p := by
    rcases p with ⟨y, τ, hτ⟩
    have hsx : (Equiv.swap x y.val * ofSubtype τ) x = y.val := by
      rw [mul_apply, ofSubtype_apply_of_not_mem (p := (· ≠ x)) τ (not_not.mpr rfl),
        Equiv.swap_apply_left]
    have hy : (⟨(Equiv.swap x y.val * ofSubtype τ) x,
        by intro h; exact y.property (hsx.symm.trans h)⟩ : {z : α // z ≠ x}) = y :=
      Subtype.ext hsx
    refine Sigma.ext hy ((Subtype.heq_iff_coe_eq fun _ ↦ by dsimp only; rw [hy]).mpr ?_)
    ext ⟨z, hz⟩
    simp [hsx]

/-- The first component of `cycleLengthSuccEquiv x hk σ` is `σ x`. -/
@[simp, grind =]
theorem cycleLengthSuccEquiv_apply_fst (x : α) {k : ℕ} (hk : 1 ≤ k)
    (σ : {σ : Perm α // σ.cycleLength x = k + 1}) :
    ((cycleLengthSuccEquiv x hk σ).1 : α) = σ.val x :=
  rfl

/-- The underlying permutation of `(cycleLengthSuccEquiv x hk).symm ⟨y, τ⟩` is
`Equiv.swap x y * ofSubtype τ`. -/
@[simp, grind =]
theorem cycleLengthSuccEquiv_symm_apply_coe (x : α) {k : ℕ} (hk : 1 ≤ k)
    (p : (y : {z : α // z ≠ x}) × {τ : Perm {z : α // z ≠ x} // τ.cycleLength y = k}) :
    ((cycleLengthSuccEquiv x hk).symm p : Perm α) = Equiv.swap x p.1.val * ofSubtype p.2.val :=
  rfl

end CycleContraction

section CycleLengthCounts

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Combinatorial cycle-length uniformity: for $x \in \alpha$ and $1 \le k \le |\alpha|$,
`#{σ : Perm α | σ.cycleLength x = k} = (Fintype.card α - 1).factorial`. -/
theorem card_filter_cycleLength_eq (x : α) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card α) :
    #{σ : Perm α | σ.cycleLength x = k} = (Fintype.card α - 1).factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  induction m generalizing α with
  | zero =>
    have heq : Finset.univ.filter (fun σ : Perm α ↦ σ.cycleLength x = 0 + 1) =
        Finset.univ.filter (fun σ : Perm α ↦ ∀ z ∈ ({x} : Finset α), σ z = id z) := by
      ext σ
      simp
    rw [heq, card_filter_eqOn_finset ({x} : Finset α) id (_root_.Set.injOn_id _),
      Finset.card_singleton]
  | succ m ih =>
    rw [← Fintype.card_subtype,
      Fintype.card_congr (cycleLengthSuccEquiv x (Nat.succ_pos m)), Fintype.card_sigma]
    have hcard_ne : Fintype.card {z : α // z ≠ x} = Fintype.card α - 1 := by
      rw [Fintype.card_of_subtype ({x}ᶜ : Finset α) (by simp), Finset.card_compl,
        Finset.card_singleton]
    have hstep (y : {z : α // z ≠ x}) :
        Fintype.card {τ : Perm {z : α // z ≠ x} // τ.cycleLength y = m + 1} =
          (Fintype.card α - 2).factorial := by
      rw [Fintype.card_subtype, ih y (Nat.succ_pos m) (by omega), hcard_ne, Nat.sub_sub]
    simp_rw [hstep]
    rw [Finset.sum_const, Finset.card_univ, hcard_ne, smul_eq_mul]
    simpa [Nat.sub_sub] using Nat.mul_factorial_pred (n := Fintype.card α - 1) (by omega)

/-- No permutation on a finite type $\alpha$ has cycle length $0$ at `x`. -/
@[simp]
theorem filter_cycleLength_eq_zero (x : α) :
    Finset.univ.filter (fun σ : Perm α ↦ σ.cycleLength x = 0) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  exact fun σ hσ ↦ (σ.cycleLength_pos x).ne' (Finset.mem_filter.mp hσ).2

/-- No permutation on $\alpha$ has cycle length strictly exceeding $|\alpha|$. -/
theorem filter_cycleLength_eq_of_lt (x : α) {k : ℕ} (hk : Fintype.card α < k) :
    Finset.univ.filter (fun σ : Perm α ↦ σ.cycleLength x = k) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  exact fun σ hσ ↦ (not_le_of_gt hk) ((Finset.mem_filter.mp hσ).2 ▸ σ.cycleLength_le_card x)

end CycleLengthCounts

/-- Out-of-range value $k = 0$: $\mathbb{P}(\mathrm{cycleLength}(\sigma, x) = 0) = 0$. -/
@[simp]
theorem uniformMeasure_real_cycleLength_eq_zero {α : Type*} [Finite α]
    [MeasurableSpace (Perm α)] (x : α) :
    (uniformMeasure α).real {σ : Perm α | σ.cycleLength x = 0} = 0 := by
  have heq : {σ : Perm α | σ.cycleLength x = 0} = ∅ := by
    ext σ
    simp only [_root_.Set.mem_ofPred_eq, _root_.Set.mem_empty_iff_false, iff_false]
    exact Nat.ne_of_gt (one_le_cycleLength σ x)
  rw [heq, measureReal_empty]

private lemma factorial_card_div_pred_factorial {α : Type*} [Fintype α] [Nonempty α] :
    ((Fintype.card α - 1).factorial : ℝ) / ((Fintype.card α).factorial : ℝ) =
      (Fintype.card α : ℝ)⁻¹ := by
  have hfac : (Fintype.card α).factorial = Fintype.card α * (Fintype.card α - 1).factorial :=
    (Nat.mul_factorial_pred (Fintype.card_ne_zero (α := α))).symm
  have hne : ((Fintype.card α - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac, Nat.cast_mul, mul_comm (Fintype.card α : ℝ), div_mul_eq_div_div, div_self hne, one_div]

section MeasureAndExpectations

variable {α : Type*} [Fintype α] [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)]

/-- Exact uniform $1 / |\alpha|$ cycle-length law: for $x \in \alpha$ and $1 \le k \le |\alpha|$,
$\mathbb{P}(\mathrm{cycleLength}(\sigma, x) = k) = |\alpha|^{-1}$. -/
theorem uniformMeasure_real_cycleLength_eq (x : α) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ Fintype.card α) :
    (uniformMeasure α).real {σ : Perm α | σ.cycleLength x = k} = (Fintype.card α : ℝ)⁻¹ := by
  classical
  have _ : Nonempty α := ⟨x⟩
  rw [uniformMeasure_real_setOf, card_filter_cycleLength_eq x hk1 hkn,
    factorial_card_div_pred_factorial]

/-- Out-of-range value $k > |\alpha|$: $\mathbb{P}(\mathrm{cycleLength}(\sigma, x) = k) = 0$. -/
theorem uniformMeasure_real_cycleLength_eq_of_lt (x : α) {k : ℕ} (hk : Fintype.card α < k) :
    (uniformMeasure α).real {σ : Perm α | σ.cycleLength x = k} = 0 := by
  classical
  rw [uniformMeasure_real_setOf, filter_cycleLength_eq_of_lt x hk, Finset.card_empty,
    Nat.cast_zero, zero_div]

/-- Upper-tail probability of cycle length: for $x \in \alpha$,
$\mathbb{P}(\mathrm{cycleLength}(\sigma, x) > m) = (|\alpha| - m) / |\alpha|$ (clamping to $0$
when $m \ge |\alpha|$). -/
theorem uniformMeasure_real_lt_cycleLength (x : α) (m : ℕ) :
    (uniformMeasure α).real {σ : Perm α | m < σ.cycleLength x} =
      ((Fintype.card α - m : ℕ) : ℝ) / (Fintype.card α : ℝ) := by
  classical
  have _ : Nonempty α := ⟨x⟩
  rw [uniformMeasure_real_setOf]
  have hmaps : _root_.Set.MapsTo (fun σ : Perm α ↦ σ.cycleLength x)
      (Finset.univ.filter (fun σ : Perm α ↦ m < σ.cycleLength x))
      (Finset.Ioc m (Fintype.card α)) := fun σ hσ ↦
    Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hσ).2, σ.cycleLength_le_card x⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ k ∈ Finset.Ioc m (Fintype.card α),
      #(Finset.filter (fun σ : Perm α ↦ σ.cycleLength x = k)
        (Finset.univ.filter (fun σ : Perm α ↦ m < σ.cycleLength x))) =
          (Fintype.card α - 1).factorial := fun k hk ↦ by
    have hk' := Finset.mem_Ioc.mp hk
    have heq : Finset.filter (fun σ : Perm α ↦ σ.cycleLength x = k)
        (Finset.univ.filter (fun σ : Perm α ↦ m < σ.cycleLength x)) =
        Finset.univ.filter (fun σ : Perm α ↦ σ.cycleLength x = k) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      omega
    rw [heq]
    exact card_filter_cycleLength_eq x (by omega) hk'.2
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Nat.card_Ioc, smul_eq_mul, Nat.cast_mul,
    mul_div_assoc, factorial_card_div_pred_factorial, div_eq_mul_inv]

private lemma sum_cycleLength_fiberwise {g : ℕ → ℝ} (x : α) :
    ∫ σ, g (σ.cycleLength x) ∂uniformMeasure α =
      (Fintype.card α : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 (Fintype.card α), g k := by
  classical
  have _ : Nonempty α := ⟨x⟩
  rw [integral_uniformMeasure, smul_eq_mul]
  have hmaps : _root_.Set.MapsTo (fun σ : Perm α ↦ σ.cycleLength x)
      (Finset.univ : Finset (Perm α)) (Finset.Icc 1 (Fintype.card α)) :=
    fun σ _ ↦ Finset.mem_Icc.mpr ⟨σ.one_le_cycleLength x, σ.cycleLength_le_card x⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hterm : ∀ k ∈ Finset.Icc 1 (Fintype.card α),
      (∑ σ ∈ Finset.univ.filter (fun σ : Perm α ↦ σ.cycleLength x = k), g (σ.cycleLength x)) =
        ((Fintype.card α - 1).factorial : ℝ) * g k := fun k hk ↦ by
    have hk' := Finset.mem_Icc.mp hk
    have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : Perm α ↦ σ.cycleLength x = k),
        g (σ.cycleLength x) = g k := fun σ hσ ↦ congrArg g (Finset.mem_filter.mp hσ).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_filter_cycleLength_eq x hk'.1 hk'.2,
      nsmul_eq_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc]
  congr 1
  rw [← div_eq_inv_mul, factorial_card_div_pred_factorial]

/-- Expected cycle length: for $x \in \alpha$,
$\int \mathrm{cycleLength}(\sigma, x)\,d\mathrm{uniformMeasure}(\alpha) = (|\alpha| + 1) / 2$. -/
theorem integral_cycleLength_uniformMeasure (x : α) :
    ∫ σ, (σ.cycleLength x : ℝ) ∂uniformMeasure α = ((Fintype.card α : ℝ) + 1) / 2 := by
  have _ : Nonempty α := ⟨x⟩
  rw [sum_cycleLength_fiberwise (g := fun k : ℕ ↦ (k : ℝ)) x]
  have hsum (n : ℕ) : 2 * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), mul_add, ih, Nat.cast_add, Nat.cast_one]
      ring
  have hn0 : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ (two_ne_zero' ℝ)
  calc
    2 * ((Fintype.card α : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 (Fintype.card α), (k : ℝ)) =
        (Fintype.card α : ℝ)⁻¹ * (2 * ∑ k ∈ Finset.Icc 1 (Fintype.card α), (k : ℝ)) := by ring
    _ = (Fintype.card α : ℝ)⁻¹ * ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) + 1)) := by
        rw [hsum]
    _ = 2 * (((Fintype.card α : ℝ) + 1) / 2) := by field_simp [hn0]

/-- Expected reciprocal cycle length at $x \in \alpha$:
$\int \mathrm{cycleLength}(\sigma, x)^{-1}\,d\mathrm{uniformMeasure}(\alpha) =
H_{|\alpha|} / |\alpha|$. -/
theorem integral_inv_cycleLength_uniformMeasure (x : α) :
    ∫ σ, (σ.cycleLength x : ℝ)⁻¹ ∂uniformMeasure α =
      (harmonic (Fintype.card α) : ℝ) / (Fintype.card α : ℝ) := by
  rw [sum_cycleLength_fiberwise (g := fun k : ℕ ↦ (k : ℝ)⁻¹) x, harmonic_eq_sum_Icc, Rat.cast_sum]
  simp [div_eq_inv_mul]

/-- Unconditionally for any finite type $\alpha$ (even empty $\alpha$, where both sides are $0$),
the expected total number of cycle orbits under `uniformMeasure α` equals $H_{|\alpha|}$. -/
theorem integral_totalCycleCount_uniformMeasure [DecidableEq α] :
    ∫ σ, (σ.totalCycleCount : ℝ) ∂uniformMeasure α = (harmonic (Fintype.card α) : ℝ) := by
  simp_rw [← sum_inv_cycleLength_eq_totalCycleCount]
  rw [integral_finsetSum _ (fun x _ ↦ integrable_uniformMeasure _)]
  by_cases hα : Nonempty α
  · simp_rw [integral_inv_cycleLength_uniformMeasure]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · have _ : IsEmpty α := not_nonempty_iff.mp hα
    simp

/-- Lower logarithmic bound:
$\log(|\alpha| + 1) \le \mathbb{E}[\mathrm{totalCycleCount}(\sigma)]$. -/
theorem log_add_one_le_integral_totalCycleCount_uniformMeasure [DecidableEq α] :
    Real.log (Fintype.card α + 1) ≤ ∫ σ, (σ.totalCycleCount : ℝ) ∂uniformMeasure α := by
  rw [integral_totalCycleCount_uniformMeasure]
  simpa using log_add_one_le_harmonic (Fintype.card α)

/-- Upper logarithmic bound on any nonempty finite type $\alpha$:
$\mathbb{E}[\mathrm{totalCycleCount}(\sigma)] \le 1 + \log |\alpha|$. -/
theorem integral_totalCycleCount_uniformMeasure_le_one_add_log [DecidableEq α] [Nonempty α] :
    ∫ σ, (σ.totalCycleCount : ℝ) ∂uniformMeasure α ≤ 1 + Real.log (Fintype.card α) := by
  rw [integral_totalCycleCount_uniformMeasure]
  have h1 : (1 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  simpa using harmonic_floor_le_one_add_log (Fintype.card α : ℝ) h1

end MeasureAndExpectations

end CycleLengthLawAndHarmonic

section FinThreeWitnesses

/-- On `Fin 3`, the identity permutation decomposes into $3$ singleton cycles. -/
theorem totalCycleCount_one_fin_three : (1 : Perm (Fin 3)).totalCycleCount = 3 := by simp

/-- On `Fin 3`, the cyclic shift `finRotate 3` consists of $1$ orbit of length $3$. -/
@[simp]
theorem totalCycleCount_finRotate_three : (finRotate 3).totalCycleCount = 1 := by decide

/-- Nontrivial separation witness on `Fin 3`: `1` and `finRotate 3` have distinct total cycle
counts ($3$ vs. $1$) and distinct cycle lengths at `0`. -/
theorem exists_totalCycleCount_ne_fin_three :
    ∃ σ τ : Perm (Fin 3),
      σ.totalCycleCount = 3 ∧ τ.totalCycleCount = 1 ∧ σ.cycleLength 0 ≠ τ.cycleLength 0 := by
  refine ⟨1, finRotate 3, totalCycleCount_one_fin_three, totalCycleCount_finRotate_three, ?_⟩
  rw [cycleLength_one]
  exact fun h ↦ absurd ((cycleLength_eq_one_iff (finRotate 3) 0).mp h.symm) (by decide)

/-- Active probability-space witness on the nontrivial group `Perm (Fin 3)` equipped locally with
`⊤`, simultaneously realizing a probability measure with expected total cycle count $11 / 6$,
expected cycle length $2$ at `0`, and fixed-point variance $1$. -/
theorem exists_measurableSpace_perm_fin_three_moments :
    ∃ (m : MeasurableSpace (Perm (Fin 3))),
      @IsProbabilityMeasure (Perm (Fin 3)) m (@uniformMeasure (Fin 3) m) ∧
      (∫ σ, (σ.totalCycleCount : ℝ) ∂@uniformMeasure (Fin 3) m) = 11 / 6 ∧
      (∫ σ, (σ.cycleLength 0 : ℝ) ∂@uniformMeasure (Fin 3) m) = 2 ∧
      @ProbabilityTheory.variance (Perm (Fin 3)) m
        (fun σ : Perm (Fin 3) ↦ (σ.fixedPointCount : ℝ)) (@uniformMeasure (Fin 3) m) = 1 := by
  let _ : MeasurableSpace (Perm (Fin 3)) := ⊤
  have _ : MeasurableSingletonClass (Perm (Fin 3)) := ⟨fun _ ↦ trivial⟩
  refine ⟨⊤, inferInstance, ?_, ?_, variance_fixedPointCount_uniformMeasure⟩
  · rw [integral_totalCycleCount_uniformMeasure, Fintype.card_fin]
    norm_num [harmonic_succ]
  · rw [integral_cycleLength_uniformMeasure, Fintype.card_fin]
    norm_num

end FinThreeWitnesses

end Equiv.Perm
