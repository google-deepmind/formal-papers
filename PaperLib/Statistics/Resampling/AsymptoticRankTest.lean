module

public import PaperLib.Probability.FunctionalLimit.ContinuousMapping
public import PaperLib.Statistics.Resampling.PermutationTest
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Asymptotic Rank Tests, Boundary Nullity, and Gaussian Maximum Atomlessness

This module establishes finite-sample and asymptotic Type-I error calibration for rank tests
comparing a distinguished coordinate $X_0$ against $w - 1$ exchangeable or asymptotically
exchangeable reference coordinates $(X_1, \dots, X_{w-1})$ via the upper order-statistic cutoff
`ProbabilityTheory.rankTestCutoff`:

1. **Rank-test cutoff index** (`ProbabilityTheory.rankTestCutoff`): maps nominal level
   $\alpha \in [0, 1)$ and window size $w \ge 1$ to
   $k_\alpha = \min(\lceil (1 - \alpha) w \rceil - 1, w - 1) = w - 1 - \lfloor \alpha w \rfloor$.
2. **Continuity and rejection-region frontier** (`ProbabilityTheory.continuous_orderStatistic`,
   `ProbabilityTheory.rankRejectSet`, `ProbabilityTheory.frontier_rankRejectSet_subset`): order
   statistics are continuous on $\mathrm{Fin}\,w \to \alpha$ in any order topology, the rejection
   event $\{x : \tau_k(x) < x_0\}$ is open, and its topological frontier is contained in the tie
   locus $\{x : \exists j \neq 0,\, x_0 = x_j\}$.
3. **Deterministic counting and finite-sample exchangeable bounds**: deterministic upper bounds
   and injective equalities for $|\{j : \tau_k(x) < x_j\}|$, yielding finite-sample Type-I error
   control $\le \lfloor \alpha w \rfloor / w \le \alpha$ (and equality a.s. without ties) under
   coordinatewise permutation invariance and product laws with atomless marginals.
4. **Asymptotic rank-test convergence**
   (`ProbabilityTheory.tendsto_measureReal_orderStatistic_lt_of_tendstoInDistribution`,
   `ProbabilityTheory.tendsto_measureReal_rankTestCutoff_lt_eq_of_tendstoInDistribution_pi`): weak
   convergence $T_n \Rightarrow Z$ transfers rejection probabilities whenever $Z_0$ has no ties
   against $Z_j$ ($j \neq 0$), giving asymptotic level
   $\le \lfloor \alpha w \rfloor / w \le \alpha$ under exchangeable limits and exact limit
   $\lfloor \alpha w \rfloor / w$ under tie-free or i.i.d. atomless limits.
5. **Gaussian maximum atomlessness and concrete example**
   (`ProbabilityTheory.nullSingletonClass_sup'_abs_multivariateGaussian`,
   `ProbabilityTheory.rankTest_gaussianReal_fin3_witness`): the $\ell^\infty$ norm
   $\max_i |Z_i|$ of a centered multivariate Gaussian vector $Z \sim \mathcal{N}(0, S)$ has no
   atoms whenever $\exists i,\, S_{ii} > 0$, together with a concrete `Fin 3` standard Gaussian
   example achieving exact rejection probability $1 / 3$ at level $\alpha = 1 / 3$.

## Main declarations

- `ProbabilityTheory.rankTestCutoff`, `ProbabilityTheory.rankTestCutoff_def`,
  `ProbabilityTheory.rankTestCutoff_val`, `ProbabilityTheory.rankTestCutoff_val_of_nonneg`,
  `ProbabilityTheory.rankTestCutoff_val_eq_sub`,
  `ProbabilityTheory.sub_one_sub_rankTestCutoff_eq_floor`,
  `ProbabilityTheory.rankTestCutoff_zero`, `ProbabilityTheory.rankTestCutoff_zero_succ`.
- `ProbabilityTheory.continuous_orderStatistic`, `ProbabilityTheory.rankRejectSet`,
  `ProbabilityTheory.rankRejectSet_def`, `ProbabilityTheory.mem_rankRejectSet_iff`,
  `ProbabilityTheory.isOpen_rankRejectSet`, `ProbabilityTheory.measurableSet_rankRejectSet`,
  `ProbabilityTheory.frontier_rankRejectSet_subset`.
- `ProbabilityTheory.card_filter_orderStatistic_lt_le`,
  `ProbabilityTheory.card_filter_orderStatistic_lt_eq_of_injective`.
- `ProbabilityTheory.measureReal_orderStatistic_lt_le_of_exchangeable`,
  `ProbabilityTheory.measureReal_orderStatistic_lt_eq_of_exchangeable`,
  `ProbabilityTheory.measureReal_rankTestCutoff_lt_le_of_exchangeable`,
  `ProbabilityTheory.measureReal_rankTestCutoff_lt_eq_of_exchangeable`,
  `ProbabilityTheory.ae_injective_of_pi_nullSingletonClass`.
- `ProbabilityTheory.tendsto_measureReal_orderStatistic_lt_of_tendstoInDistribution`,
  `ProbabilityTheory.limsup_measureReal_orderStatistic_lt_le_of_tendstoInDistribution`,
  `ProbabilityTheory.limsup_measureReal_rankTestCutoff_lt_le_of_tendstoInDistribution`,
  `ProbabilityTheory.tendsto_measureReal_rankTestCutoff_lt_eq_of_tendstoInDistribution`,
  `ProbabilityTheory.tendsto_measureReal_rankTestCutoff_lt_eq_of_tendstoInDistribution_pi`.
- `ProbabilityTheory.nullSingletonClass_sup'_abs_multivariateGaussian`,
  `ProbabilityTheory.rankTest_gaussianReal_fin3_witness`.

## References

* Riccardo De Santis, Jelle J. Goeman, Samuel Davenport, Jesse Hemerik, Livio Finos,
  *Permutation-based multiple testing when fitting many generalized linear models*,
  arXiv:2403.02065 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Rank test cutoff index -/

section RankTestCutoff

/-- Upper order-statistic cutoff index $k_\alpha \in \mathrm{Fin}\,w$ for a rank test at nominal
level $\alpha$ on a window of size $w \ge 1$, defined as
$\min(\lceil (1 - \alpha) w \rceil - 1, w - 1)$. For $\alpha \in [0, 1)$, this equals
$w - 1 - \lfloor \alpha w \rfloor$, leaving $\lfloor \alpha w \rfloor$ entries strictly above the
cutoff among $w$ distinct observations. -/
noncomputable def rankTestCutoff (w : ℕ) [NeZero w] (α : ℝ) : Fin w :=
  ⟨min (⌈(1 - α) * (w : ℝ)⌉₊ - 1) (w - 1),
    Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (NeZero.pos w) zero_lt_one)⟩

/-- Definitional natural-number value of `ProbabilityTheory.rankTestCutoff`. -/
theorem rankTestCutoff_def (w : ℕ) [NeZero w] (α : ℝ) :
    (rankTestCutoff w α : ℕ) = min (⌈(1 - α) * (w : ℝ)⌉₊ - 1) (w - 1) := by
  dsimp [rankTestCutoff]

/-- Explicit `.val` characterization of `ProbabilityTheory.rankTestCutoff`. -/
theorem rankTestCutoff_val (w : ℕ) [NeZero w] (α : ℝ) :
    (rankTestCutoff w α).val = min (⌈(1 - α) * (w : ℝ)⌉₊ - 1) (w - 1) := by
  dsimp [rankTestCutoff]

/-- For $\alpha \ge 0$, the rank-test cutoff index simplifies to
$\lceil (1 - \alpha) w \rceil - 1$. -/
theorem rankTestCutoff_val_of_nonneg {w : ℕ} [NeZero w] {α : ℝ} (hα0 : 0 ≤ α) :
    (rankTestCutoff w α : ℕ) = ⌈(1 - α) * (w : ℝ)⌉₊ - 1 := by
  have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
  have hle : ⌈(1 - α) * (w : ℝ)⌉₊ ≤ w :=
    Nat.ceil_le.mpr (mul_le_of_le_one_left hw (by linarith))
  rw [rankTestCutoff_def]
  exact Nat.min_eq_left (Nat.sub_le_sub_right hle 1)

private lemma ceil_one_sub_mul_add_floor_mul (w : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ⌈(1 - α) * (w : ℝ)⌉₊ + ⌊α * (w : ℝ)⌋₊ = w := by
  have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
  have hmul0 : 0 ≤ α * (w : ℝ) := mul_nonneg hα0 hw0
  rcases eq_or_ne w 0 with rfl | hw_ne
  · simp
  · have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw_ne)
    have hfloor_lt_w : ⌊α * (w : ℝ)⌋₊ < w :=
      (Nat.floor_lt hmul0).mpr (mul_lt_of_lt_one_left hw_pos hα1)
    have hfloor_le_sub : ⌊α * (w : ℝ)⌋₊ ≤ w - 1 := Nat.le_sub_one_of_lt hfloor_lt_w
    have h1 : (w - 1 - ⌊α * (w : ℝ)⌋₊ : ℕ) < ⌈(1 - α) * (w : ℝ)⌉₊ := by
      have hfloor_gt : α * (w : ℝ) - 1 < (⌊α * (w : ℝ)⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (α * (w : ℝ))]
      have hlt_sub : ((w : ℝ) - 1 - (⌊α * (w : ℝ)⌋₊ : ℝ)) < (1 - α) * (w : ℝ) := by linarith
      have hcast : ((w - 1 - ⌊α * (w : ℝ)⌋₊ : ℕ) : ℝ) =
          (w : ℝ) - 1 - (⌊α * (w : ℝ)⌋₊ : ℝ) := by
        rw [Nat.cast_sub hfloor_le_sub, Nat.cast_sub (Nat.pos_of_ne_zero hw_ne), Nat.cast_one]
      rw [Nat.lt_ceil, hcast]
      exact hlt_sub
    have h2 : ⌈(1 - α) * (w : ℝ)⌉₊ ≤ w - ⌊α * (w : ℝ)⌋₊ := by
      refine Nat.ceil_le.mpr ?_
      rw [Nat.cast_sub hfloor_lt_w.le]
      have hfloor_le : (⌊α * (w : ℝ)⌋₊ : ℝ) ≤ α * (w : ℝ) := Nat.floor_le hmul0
      linarith
    omega

/-- For $\alpha \in [0, 1)$, the rank-test cutoff index equals $w - 1 - \lfloor \alpha w \rfloor$.
-/
theorem rankTestCutoff_val_eq_sub {w : ℕ} [NeZero w] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (rankTestCutoff w α : ℕ) = w - 1 - ⌊α * (w : ℝ)⌋₊ := by
  rw [rankTestCutoff_val_of_nonneg hα0]
  have hsum := ceil_one_sub_mul_add_floor_mul w hα0 hα1
  omega

/-- For $\alpha \in [0, 1)$, the number of upper exceedances $w - 1 - k_\alpha$ equals
$\lfloor \alpha w \rfloor$. -/
theorem sub_one_sub_rankTestCutoff_eq_floor {w : ℕ} [NeZero w] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    w - 1 - (rankTestCutoff w α : ℕ) = ⌊α * (w : ℝ)⌋₊ := by
  rw [rankTestCutoff_val_eq_sub hα0 hα1]
  have hw : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (NeZero.pos w)
  have hfloor : ⌊α * (w : ℝ)⌋₊ ≤ w - 1 :=
    Nat.le_sub_one_of_lt
      ((Nat.floor_lt (mul_nonneg hα0 hw.le)).mpr (mul_lt_of_lt_one_left hw hα1))
  omega

/-- At nominal level $\alpha = 0$ and window size $w \ge 1$, the rank-test cutoff equals the top
element `⊤ : Fin w`. -/
@[simp] theorem rankTestCutoff_zero (w : ℕ) [NeZero w] :
    rankTestCutoff w 0 = (⊤ : Fin w) := by
  ext
  rw [rankTestCutoff_def, Fin.val_top]
  simp [Nat.ceil_natCast]

/-- At nominal level $\alpha = 0$ and window size $n + 1$, the rank-test cutoff equals
`Fin.last n`. -/
theorem rankTestCutoff_zero_succ (n : ℕ) :
    rankTestCutoff (n + 1) 0 = Fin.last n := by
  rw [rankTestCutoff_zero, Fin.top_eq_last]

end RankTestCutoff

/-! ### Continuity of order statistics and rejection-set frontier -/

section ContinuityAndFrontier

/-- Every order statistic `TauCeti.orderStatistic k : (Fin n → α) → α` is continuous in any
linearly ordered topological space carrying the order topology. -/
theorem continuous_orderStatistic {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] {n : ℕ} (k : Fin n) :
    Continuous (TauCeti.orderStatistic k : (Fin n → α) → α) := by
  cases n with
  | zero => exact k.elim0
  | succ n =>
    let p := (Finset.univ : Finset (Fin (n + 1))).powersetCard ((k : ℕ) + 1)
    have hkle : (k : ℕ) + 1 ≤ (Finset.univ : Finset (Fin (n + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact k.isLt
    have hp : p.Nonempty := Finset.powersetCard_nonempty.mpr hkle
    have hpa : p.attach.Nonempty := by simpa using hp
    have hs : ∀ s : p, s.val.Nonempty := fun s ↦ Finset.card_pos.mp (by
      rw [(Finset.mem_powersetCard.mp s.property).2]
      omega)
    have hrepr : (TauCeti.orderStatistic k : (Fin (n + 1) → α) → α) =
        p.attach.inf' hpa fun s ↦ s.val.sup' (hs s) fun i (x : Fin (n + 1) → α) ↦ x i := by
      funext x
      simp only [Finset.inf'_apply, Finset.sup'_apply]
      refine eq_of_forall_ge_iff fun t ↦ ?_
      rw [TauCeti.orderStatistic_le_iff, Nat.lt_iff_add_one_le]
      simp only [Finset.inf'_le_iff, Finset.sup'_le_iff]
      constructor
      · intro h
        obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq h
        have hsp : s ∈ p := Finset.mem_powersetCard.mpr ⟨by simp, hcard⟩
        refine ⟨⟨s, hsp⟩, by simp, fun i hi ↦ ?_⟩
        exact (Finset.mem_filter.mp (hsub hi)).2
      · rintro ⟨s, -, hsle⟩
        rw [← (Finset.mem_powersetCard.mp s.property).2]
        exact Finset.card_le_card fun i hi ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsle i hi⟩
    rw [hrepr]
    refine Finset.inf'_induction hpa _ (p := Continuous)
      (fun _ hf _ hg ↦ hf.min hg) fun s _ ↦ ?_
    exact Finset.sup'_induction (hs s) _ (p := Continuous)
      (fun _ hf _ hg ↦ hf.max hg) fun i _ ↦ continuous_apply i

/-- The rank-test rejection region $\{x \in \mathbb{R}^w : \tau_k(x) < x_0\}$ at order-statistic
cutoff `k : Fin w`. -/
def rankRejectSet {w : ℕ} [NeZero w] (k : Fin w) : Set (Fin w → ℝ) :=
  {x | TauCeti.orderStatistic k x < x 0}

/-- Definitional equation for `ProbabilityTheory.rankRejectSet`. -/
theorem rankRejectSet_def {w : ℕ} [NeZero w] (k : Fin w) :
    rankRejectSet k = {x | TauCeti.orderStatistic k x < x 0} := by
  dsimp [rankRejectSet]

/-- Membership characterization for `ProbabilityTheory.rankRejectSet`. -/
@[simp, grind =] theorem mem_rankRejectSet_iff {w : ℕ} [NeZero w] (k : Fin w)
    (x : Fin w → ℝ) :
    x ∈ rankRejectSet k ↔ TauCeti.orderStatistic k x < x 0 :=
  Iff.rfl

/-- The rank-test rejection region `ProbabilityTheory.rankRejectSet k` is open in
$\mathrm{Fin}\,w \to \mathbb{R}$. -/
theorem isOpen_rankRejectSet {w : ℕ} [NeZero w] (k : Fin w) : IsOpen (rankRejectSet k) := by
  rw [rankRejectSet_def]
  exact isOpen_lt (continuous_orderStatistic k) (continuous_apply 0)

/-- The rank-test rejection region `ProbabilityTheory.rankRejectSet k` is Borel measurable. -/
theorem measurableSet_rankRejectSet {w : ℕ} [NeZero w] (k : Fin w) :
    MeasurableSet (rankRejectSet k) :=
  (isOpen_rankRejectSet k).measurableSet

/-- The topological frontier of `ProbabilityTheory.rankRejectSet k` is contained in the locus of
tuples having a tie with coordinate $0$. -/
theorem frontier_rankRejectSet_subset {w : ℕ} [NeZero w] (k : Fin w) :
    frontier (rankRejectSet k) ⊆ {x : Fin w → ℝ | ∃ j : Fin w, j ≠ 0 ∧ x 0 = x j} := by
  intro x hx
  by_contra hnotie
  simp only [Set.mem_ofPred_eq, not_exists, not_and] at hnotie
  let U : Set (Fin w → ℝ) := ⋂ j : Fin w,
    if j = 0 then Set.univ else if x j < x 0 then {y | y j < y 0} else {y | y 0 < y j}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun j ↦ by
    split_ifs
    · exact isOpen_univ
    · exact isOpen_lt (continuous_apply j) (continuous_apply 0)
    · exact isOpen_lt (continuous_apply 0) (continuous_apply j)
  have hxU : x ∈ U := by
    refine Set.mem_iInter.mpr fun j ↦ ?_
    split_ifs with hj hlt
    · exact Set.mem_univ x
    · exact hlt
    · exact lt_of_le_of_ne (not_lt.mp hlt) (hnotie j hj)
  have hlt_iff : ∀ y ∈ U, ∀ j : Fin w, y j < y 0 ↔ x j < x 0 := by
    intro y hy j
    have hyj := Set.mem_iInter.mp hy j
    by_cases hj : j = 0
    · subst hj; simp
    · simp only [hj, ↓reduceIte] at hyj
      split_ifs at hyj with hxj
      · exact ⟨fun _ ↦ hxj, fun _ ↦ hyj⟩
      · exact ⟨fun hy0 ↦ absurd hy0 (not_lt.mpr hyj.le), fun hx0 ↦ absurd hx0 hxj⟩
  have heq_mem : ∀ y ∈ U, y ∈ rankRejectSet k ↔ x ∈ rankRejectSet k := fun y hy ↦ by
    simp only [mem_rankRejectSet_iff, TauCeti.orderStatistic_lt_iff]
    have hcard : (Finset.univ.filter fun j : Fin w ↦ y j < y 0).card =
        (Finset.univ.filter fun j : Fin w ↦ x j < x 0).card := by
      congr 1; ext j; simp [hlt_iff y hy j]
    rw [hcard]
  by_cases hx_mem : x ∈ rankRejectSet k
  · have hsub : U ⊆ rankRejectSet k := fun y hy ↦ (heq_mem y hy).mpr hx_mem
    have hx_int : x ∈ interior (rankRejectSet k) :=
      mem_interior.mpr ⟨U, hsub, hU_open, hxU⟩
    exact hx.2 hx_int
  · have hsub : U ⊆ (rankRejectSet k)ᶜ := fun y hy ↦ by
      rw [Set.mem_compl_iff, heq_mem y hy]
      exact hx_mem
    have hx_int_compl : x ∈ interior (rankRejectSet k)ᶜ :=
      mem_interior.mpr ⟨U, hsub, hU_open, hxU⟩
    rw [interior_compl] at hx_int_compl
    exact hx_int_compl hx.1

end ContinuityAndFrontier

/-! ### Deterministic tuple counting bounds -/

section DeterministicCounting

/-- For any tuple $x : \mathrm{Fin}\,w \to \alpha$ in a linear order and cutoff index `k : Fin w`,
at most $w - 1 - k$ coordinates lie strictly above `TauCeti.orderStatistic k x`. -/
theorem card_filter_orderStatistic_lt_le {w : ℕ} {α : Type*} [LinearOrder α]
    (k : Fin w) (x : Fin w → α) :
    (Finset.univ.filter fun j : Fin w ↦ TauCeti.orderStatistic k x < x j).card ≤
      w - 1 - (k : ℕ) := by
  have hle :
      (k : ℕ) < (Finset.univ.filter fun j : Fin w ↦ x j ≤ TauCeti.orderStatistic k x).card :=
    (TauCeti.orderStatistic_le_iff k x (TauCeti.orderStatistic k x)).mp le_rfl
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin w)))
    (fun j ↦ x j ≤ TauCeti.orderStatistic k x)
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at hsum
  omega

/-- For an injective tuple $x : \mathrm{Fin}\,w \to \alpha$ in a linear order and cutoff index
`k : Fin w`, exactly $w - 1 - k$ coordinates lie strictly above `TauCeti.orderStatistic k x`. -/
theorem card_filter_orderStatistic_lt_eq_of_injective {w : ℕ} {α : Type*} [LinearOrder α]
    (k : Fin w) {x : Fin w → α} (hx : Function.Injective x) :
    (Finset.univ.filter fun j : Fin w ↦ TauCeti.orderStatistic k x < x j).card =
      w - 1 - (k : ℕ) := by
  have hle := card_filter_orderStatistic_lt_le k x
  have hlt_le :
      (Finset.univ.filter fun j : Fin w ↦ x j < TauCeti.orderStatistic k x).card ≤ (k : ℕ) := by
    by_contra h
    exact (lt_irrefl (TauCeti.orderStatistic k x))
      ((TauCeti.orderStatistic_lt_iff k x (TauCeti.orderStatistic k x)).mpr (Nat.lt_of_not_ge h))
  have heq_card :
      (Finset.univ.filter fun j : Fin w ↦ x j = TauCeti.orderStatistic k x).card = 1 := by
    have hfilt : Finset.univ.filter (fun j : Fin w ↦ x j = TauCeti.orderStatistic k x) =
        {Tuple.sort x k} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hj ↦ hx (hj.trans (TauCeti.orderStatistic_def k x)),
        fun hj ↦ hj ▸ (TauCeti.orderStatistic_def k x).symm⟩
    rw [hfilt, Finset.card_singleton]
  have hdisj : Disjoint
      (Finset.univ.filter fun j : Fin w ↦ x j < TauCeti.orderStatistic k x)
      (Finset.univ.filter fun j : Fin w ↦ x j = TauCeti.orderStatistic k x) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.ne h2
  have hunion :
      (Finset.univ.filter fun j : Fin w ↦ x j ≤ TauCeti.orderStatistic k x) =
        (Finset.univ.filter fun j : Fin w ↦ x j < TauCeti.orderStatistic k x) ∪
          (Finset.univ.filter fun j : Fin w ↦ x j = TauCeti.orderStatistic k x) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact le_iff_lt_or_eq
  have hle_card :
      (Finset.univ.filter fun j : Fin w ↦ x j ≤ TauCeti.orderStatistic k x).card ≤
        (k : ℕ) + 1 := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, heq_card]; omega
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin w)))
    (fun j ↦ x j ≤ TauCeti.orderStatistic k x)
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at hsum
  omega

end DeterministicCounting

/-! ### Finite-sample exchangeable rejection probability bounds -/

section ExchangeableFiniteSample

private lemma measurable_comp_perm {w : ℕ} (σ : Equiv.Perm (Fin w)) :
    Measurable fun x : Fin w → ℝ ↦ x ∘ σ :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i)

private lemma rankRejectSet_swap_preimage {w : ℕ} [NeZero w] (k : Fin w) (j : Fin w) :
    (fun x : Fin w → ℝ ↦ x ∘ Equiv.swap 0 j) ⁻¹' rankRejectSet k =
      {x : Fin w → ℝ | TauCeti.orderStatistic k x < x j} := by
  ext x
  simp only [Set.mem_preimage, mem_rankRejectSet_iff, TauCeti.orderStatistic_comp_perm,
    Function.comp_apply, Equiv.swap_apply_left, Set.mem_ofPred_eq]

private lemma measurableSet_orderStatistic_lt_coord {w : ℕ} (k : Fin w) (j : Fin w) :
    MeasurableSet {x : Fin w → ℝ | TauCeti.orderStatistic k x < x j} :=
  (isOpen_lt (continuous_orderStatistic k) (continuous_apply j)).measurableSet

private lemma measurableSet_injective_fin (w : ℕ) :
    MeasurableSet {x : Fin w → ℝ | Function.Injective x} := by
  have heq : {x : Fin w → ℝ | Function.Injective x} =
      ⋂ (i : Fin w) (j : Fin w), if i = j then Set.univ else {x : Fin w → ℝ | x i ≠ x j} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hx i j
      split_ifs with hij
      · exact Set.mem_univ x
      · exact fun heq ↦ hij (hx heq)
    · intro h i j hij
      by_contra hne
      have := h i j
      simp only [hne, ↓reduceIte, Set.mem_ofPred_eq] at this
      exact this hij
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ by
    split_ifs
    · exact MeasurableSet.univ
    · exact (isOpen_ne_fun (continuous_apply i) (continuous_apply j)).measurableSet

private lemma measureReal_orderStatistic_lt_coord_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {w : ℕ} [NeZero w] {Z : Ω → Fin w → ℝ} (hZm : AEMeasurable Z P)
    (hexch : ∀ σ : Equiv.Perm (Fin w), P.map (fun ω ↦ Z ω ∘ σ) = P.map Z)
    (k : Fin w) (j : Fin w) :
    (P.map Z).real {x : Fin w → ℝ | TauCeti.orderStatistic k x < x j} =
      (P.map Z).real (rankRejectSet k) := by
  have hmeas_swap := measurable_comp_perm (Equiv.swap (0 : Fin w) j)
  have hmap : (P.map Z).map (fun x : Fin w → ℝ ↦ x ∘ Equiv.swap 0 j) = P.map Z := by
    rw [AEMeasurable.map_map_of_aemeasurable hmeas_swap.aemeasurable hZm]
    exact hexch (Equiv.swap 0 j)
  rw [← rankRejectSet_swap_preimage k j, Measure.real, Measure.real,
    ← Measure.map_apply hmeas_swap (measurableSet_rankRejectSet k), hmap]

private lemma measureReal_orderStatistic_lt_sum_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {w : ℕ} [NeZero w] {Z : Ω → Fin w → ℝ}
    (hZm : AEMeasurable Z P)
    (hexch : ∀ σ : Equiv.Perm (Fin w), P.map (fun ω ↦ Z ω ∘ σ) = P.map Z)
    (k : Fin w) :
    (w : ℝ) * (P.map Z).real (rankRejectSet k) =
      ∫ x, ∑ j : Fin w,
        ({y : Fin w → ℝ | TauCeti.orderStatistic k y < y j}.indicator
          (1 : (Fin w → ℝ) → ℝ) x) ∂(P.map Z) := by
  have hconst : (w : ℝ) * (P.map Z).real (rankRejectSet k) =
      ∑ j : Fin w, (P.map Z).real {x : Fin w → ℝ | TauCeti.orderStatistic k x < x j} := by
    simp only [measureReal_orderStatistic_lt_coord_eq hZm hexch k, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hint : ∀ j : Fin w, Integrable
      ({x : Fin w → ℝ | TauCeti.orderStatistic k x < x j}.indicator (1 : (Fin w → ℝ) → ℝ))
      (P.map Z) :=
    fun j ↦ (integrable_const (1 : ℝ)).indicator (measurableSet_orderStatistic_lt_coord k j)
  rw [hconst, Finset.sum_congr rfl fun j _ ↦
      (integral_indicator_one (measurableSet_orderStatistic_lt_coord k j)).symm,
    ← integral_finsetSum Finset.univ fun j _ ↦ hint j]

/-- Under coordinatewise permutation invariance of `Z : Ω → Fin w → ℝ`, the finite-sample
rejection probability $P(\tau_k(Z) < Z_0)$ is at most $(w - 1 - k) / w$. -/
theorem measureReal_orderStatistic_lt_le_of_exchangeable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {w : ℕ} [NeZero w]
    {Z : Ω → Fin w → ℝ} (hZm : AEMeasurable Z P)
    (hexch : ∀ σ : Equiv.Perm (Fin w), P.map (fun ω ↦ Z ω ∘ σ) = P.map Z)
    (k : Fin w) :
    P.real {ω | TauCeti.orderStatistic k (Z ω) < Z ω 0} ≤
      ((w - 1 - (k : ℕ) : ℕ) : ℝ) / (w : ℝ) := by
  let ν : Measure (Fin w → ℝ) := P.map Z
  have : IsProbabilityMeasure ν := inferInstance
  have hlhs : P.real {ω | TauCeti.orderStatistic k (Z ω) < Z ω 0} = ν.real (rankRejectSet k) := by
    rw [show {ω | TauCeti.orderStatistic k (Z ω) < Z ω 0} = Z ⁻¹' rankRejectSet k by ext ω; simp,
      Measure.real, Measure.real,
      ← Measure.map_apply_of_aemeasurable hZm (measurableSet_rankRejectSet k)]
  rw [hlhs]
  have hwpos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (NeZero.pos w)
  have hint : ∀ j : Fin w, Integrable
      ({x : Fin w → ℝ | TauCeti.orderStatistic k x < x j}.indicator (1 : (Fin w → ℝ) → ℝ)) ν :=
    fun j ↦ (integrable_const (1 : ℝ)).indicator (measurableSet_orderStatistic_lt_coord k j)
  have hsum := measureReal_orderStatistic_lt_sum_eq hZm hexch k
  have hpt : ∫ x, ∑ j : Fin w,
        ({y : Fin w → ℝ | TauCeti.orderStatistic k y < y j}.indicator
          (1 : (Fin w → ℝ) → ℝ) x) ∂ν ≤
      ((w - 1 - (k : ℕ) : ℕ) : ℝ) := by
    refine (integral_mono (integrable_finsetSum Finset.univ fun j _ ↦ hint j)
      (integrable_const (((w - 1 - (k : ℕ) : ℕ) : ℝ))) fun x ↦ ?_).trans
      (le_of_eq (by rw [integral_const, probReal_univ, one_smul]))
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, Finset.sum_boole]
    exact_mod_cast card_filter_orderStatistic_lt_le k x
  rw [le_div_iff₀ hwpos, mul_comm]
  exact hsum ▸ hpt

/-- Under coordinatewise permutation invariance and almost-sure injectivity of
`Z : Ω → Fin w → ℝ`, the finite-sample rejection probability $P(\tau_k(Z) < Z_0)$ equals
$(w - 1 - k) / w$. -/
theorem measureReal_orderStatistic_lt_eq_of_exchangeable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {w : ℕ} [NeZero w]
    {Z : Ω → Fin w → ℝ} (hZm : AEMeasurable Z P)
    (hexch : ∀ σ : Equiv.Perm (Fin w), P.map (fun ω ↦ Z ω ∘ σ) = P.map Z)
    (hinj : ∀ᵐ ω ∂P, Function.Injective (Z ω))
    (k : Fin w) :
    P.real {ω | TauCeti.orderStatistic k (Z ω) < Z ω 0} =
      ((w - 1 - (k : ℕ) : ℕ) : ℝ) / (w : ℝ) := by
  let ν : Measure (Fin w → ℝ) := P.map Z
  have : IsProbabilityMeasure ν := inferInstance
  have hlhs : P.real {ω | TauCeti.orderStatistic k (Z ω) < Z ω 0} = ν.real (rankRejectSet k) := by
    rw [show {ω | TauCeti.orderStatistic k (Z ω) < Z ω 0} = Z ⁻¹' rankRejectSet k by ext ω; simp,
      Measure.real, Measure.real,
      ← Measure.map_apply_of_aemeasurable hZm (measurableSet_rankRejectSet k)]
  rw [hlhs]
  have hwpos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (NeZero.pos w)
  have hsum := measureReal_orderStatistic_lt_sum_eq hZm hexch k
  have hν_inj : ∀ᵐ x ∂ν, Function.Injective x :=
    (ae_map_iff hZm (measurableSet_injective_fin w)).mpr hinj
  have hae_eq :
      (fun x ↦ ∑ j : Fin w,
        ({y : Fin w → ℝ | TauCeti.orderStatistic k y < y j}.indicator
          (1 : (Fin w → ℝ) → ℝ) x))
        =ᵐ[ν] fun _ ↦ ((w - 1 - (k : ℕ) : ℕ) : ℝ) := by
    filter_upwards [hν_inj] with x hx
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, Finset.sum_boole]
    exact_mod_cast card_filter_orderStatistic_lt_eq_of_injective k hx
  rw [integral_congr_ae hae_eq, integral_const, probReal_univ, one_smul] at hsum
  exact (eq_div_iff hwpos.ne').mpr (by linarith)

/-- Grid and nominal-level finite-sample Type-I error bound for `ProbabilityTheory.rankTestCutoff`
under coordinatewise permutation invariance: for $\alpha \in [0, 1)$,
$P(\tau_{k_\alpha}(Z) < Z_0) \le \lfloor \alpha w \rfloor / w \le \alpha$. -/
theorem measureReal_rankTestCutoff_lt_le_of_exchangeable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {w : ℕ} [NeZero w]
    {Z : Ω → Fin w → ℝ} (hZm : AEMeasurable Z P)
    (hexch : ∀ σ : Equiv.Perm (Fin w), P.map (fun ω ↦ Z ω ∘ σ) = P.map Z)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    P.real {ω | TauCeti.orderStatistic (rankTestCutoff w α) (Z ω) < Z ω 0} ≤
        (⌊α * (w : ℝ)⌋₊ : ℝ) / (w : ℝ) ∧
      P.real {ω | TauCeti.orderStatistic (rankTestCutoff w α) (Z ω) < Z ω 0} ≤ α := by
  have hgrid :
      P.real {ω | TauCeti.orderStatistic (rankTestCutoff w α) (Z ω) < Z ω 0} ≤
        (⌊α * (w : ℝ)⌋₊ : ℝ) / (w : ℝ) := by
    simpa [sub_one_sub_rankTestCutoff_eq_floor hα0 hα1] using
      measureReal_orderStatistic_lt_le_of_exchangeable hZm hexch (rankTestCutoff w α)
  have hwpos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (NeZero.pos w)
  have hα : (⌊α * (w : ℝ)⌋₊ : ℝ) / (w : ℝ) ≤ α :=
    (div_le_iff₀ hwpos).mpr (Nat.floor_le (mul_nonneg hα0 hwpos.le))
  exact ⟨hgrid, hgrid.trans hα⟩

/-- Exact finite-sample Type-I error formula for `ProbabilityTheory.rankTestCutoff` under
coordinatewise permutation invariance and almost-sure injectivity: for $\alpha \in [0, 1)$,
$P(\tau_{k_\alpha}(Z) < Z_0) = \lfloor \alpha w \rfloor / w$. -/
theorem measureReal_rankTestCutoff_lt_eq_of_exchangeable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {w : ℕ} [NeZero w]
    {Z : Ω → Fin w → ℝ} (hZm : AEMeasurable Z P)
    (hexch : ∀ σ : Equiv.Perm (Fin w), P.map (fun ω ↦ Z ω ∘ σ) = P.map Z)
    (hinj : ∀ᵐ ω ∂P, Function.Injective (Z ω))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    P.real {ω | TauCeti.orderStatistic (rankTestCutoff w α) (Z ω) < Z ω 0} =
      (⌊α * (w : ℝ)⌋₊ : ℝ) / (w : ℝ) := by
  simpa [sub_one_sub_rankTestCutoff_eq_floor hα0 hα1] using
    measureReal_orderStatistic_lt_eq_of_exchangeable hZm hexch hinj (rankTestCutoff w α)

/-- Under an i.i.d. product law $\nu^{\otimes w}$ on $\mathrm{Fin}\,w \to \mathbb{R}$ whose
common marginal $\nu$ has no atoms (`NullSingletonClass ν`), tuples are almost surely injective.
-/
theorem ae_injective_of_pi_nullSingletonClass {w : ℕ} (ν : Measure ℝ)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin w ↦ ν), Function.Injective x := by
  let μ : Measure (Fin w → ℝ) := Measure.pi fun _ : Fin w ↦ ν
  have hpair : ∀ i j : Fin w, i ≠ j → μ {x : Fin w → ℝ | x i = x j} = 0 := by
    intro i j hij
    let f : (Fin w → ℝ) → ℝ × ℝ := fun x ↦ (x i, x j)
    have hf_meas : Measurable f := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    have hdiag_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet
    have hset : {x : Fin w → ℝ | x i = x j} = f ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
    have heq_map : μ.map f = ν.prod ν := by
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      rw [Measure.map_apply hf_meas (hs.prod ht)]
      have hpre : f ⁻¹' (s ×ˢ t) =
          Set.univ.pi fun k : Fin w ↦ if k = i then s else if k = j then t else Set.univ := by
        ext x
        simp only [f, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left]
        refine ⟨fun ⟨hxi, hxj⟩ k ↦ ?_,
          fun hx ↦ ⟨by simpa using hx i, by simpa [hij.symm] using hx j⟩⟩
        split_ifs with hki hkj
        · exact hki ▸ hxi
        · exact hkj ▸ hxj
        · trivial
      rw [hpre, Measure.pi_pi]
      have hi_mem : i ∈ (Finset.univ : Finset (Fin w)) := Finset.mem_univ i
      have hj_mem : j ∈ (Finset.univ : Finset (Fin w)).erase i :=
        Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase _ _ hi_mem, ← Finset.mul_prod_erase _ _ hj_mem]
      have hrest : ∏ k ∈ ((Finset.univ : Finset (Fin w)).erase i).erase j,
          ν (if k = i then s else if k = j then t else Set.univ) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hki, hkj]
      simp [hij.symm, hrest]
    rw [hset, ← Measure.map_apply hf_meas hdiag_meas, heq_map, Measure.prod_apply hdiag_meas]
    simp [measure_singleton]
  have hnull : μ {x : Fin w → ℝ | ¬ Function.Injective x} = 0 := by
    have hsub : {x : Fin w → ℝ | ¬ Function.Injective x} ⊆
        ⋃ i : Fin w, ⋃ j : Fin w, if i = j then ∅ else {x : Fin w → ℝ | x i = x j} := by
      intro x hx
      by_contra hmem
      apply hx
      intro i j heq
      by_contra hij
      apply hmem
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
      simp [hij, heq]
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ ?_)
    split_ifs with hij
    · exact measure_empty
    · exact hpair i j hij
  exact ae_iff.mpr hnull

end ExchangeableFiniteSample

/-! ### Asymptotic rank-test convergence -/

section AsymptoticConvergence

/-- Weak convergence $T_n \Rightarrow Z$ transfers rank-test rejection probabilities
$P_n(\tau_k(T_n) < (T_n)_0) \to P'(\tau_k(Z) < Z_0)$ whenever coordinate $0$ of the limit
vector $Z$ has $P'$-almost surely no ties with any other coordinate $Z_j$ ($j \neq 0$). -/
theorem tendsto_measureReal_orderStatistic_lt_of_tendstoInDistribution
    {J Ω' : Type*} {Ω : J → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : J) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter J} {w : ℕ} [NeZero w]
    {T : (n : J) → Ω n → Fin w → ℝ} {Z : Ω' → Fin w → ℝ}
    (hT : TendstoInDistribution T l Z P P')
    (hnotie : ∀ j : Fin w, j ≠ 0 → P' {ω' | Z ω' 0 = Z ω' j} = 0)
    (k : Fin w) :
    Filter.Tendsto
      (fun n ↦ (P n).real {ω | TauCeti.orderStatistic k (T n ω) < T n ω 0}) l
      (𝓝 (P'.real {ω' | TauCeti.orderStatistic k (Z ω') < Z ω' 0})) := by
  have hfront : (P'.map Z) (frontier (rankRejectSet k)) = 0 := by
    have hsub : frontier (rankRejectSet k) ⊆
        ⋃ j : Fin w, if j = 0 then ∅ else {x : Fin w → ℝ | x 0 = x j} := by
      intro x hx
      obtain ⟨j, hj, heq⟩ := frontier_rankRejectSet_subset k hx
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      simp [hj, heq]
    refine measure_mono_null hsub (measure_iUnion_null fun j ↦ ?_)
    split_ifs with hj
    · exact measure_empty
    · have hmeas : MeasurableSet {x : Fin w → ℝ | x 0 = x j} :=
        (isClosed_eq (continuous_apply 0) (continuous_apply j)).measurableSet
      rw [Measure.map_apply_of_aemeasurable hT.aemeasurable_limit hmeas]
      exact hnotie j hj
  have htend := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hT.tendsto
    (by simpa [ProbabilityMeasure.toMeasure_map] using hfront)
  have htend_real := NNReal.tendsto_coe.mpr htend
  refine htend_real.congr' (Filter.Eventually.of_forall fun n ↦ ?_) |>.trans ?_
  · rw [Measure.real, show {ω | TauCeti.orderStatistic k (T n ω) < T n ω 0} =
        T n ⁻¹' rankRejectSet k by ext ω; simp,
      ← Measure.map_apply_of_aemeasurable (hT.forall_aemeasurable n)
        (measurableSet_rankRejectSet k)]
    rfl
  · rw [Measure.real, show {ω' | TauCeti.orderStatistic k (Z ω') < Z ω' 0} =
        Z ⁻¹' rankRejectSet k by ext ω'; simp,
      ← Measure.map_apply_of_aemeasurable hT.aemeasurable_limit
        (measurableSet_rankRejectSet k)]
    rfl

/-- Under weak convergence $T_n \Rightarrow Z$ to a coordinatewise permutation-invariant limit $Z$
having no ties with coordinate $0$, the asymptotic rejection probability is bounded above by
$(w - 1 - k) / w$. -/
theorem limsup_measureReal_orderStatistic_lt_le_of_tendstoInDistribution
    {J Ω' : Type*} {Ω : J → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : J) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter J} [l.NeBot] {w : ℕ} [NeZero w]
    {T : (n : J) → Ω n → Fin w → ℝ} {Z : Ω' → Fin w → ℝ}
    (hT : TendstoInDistribution T l Z P P')
    (hnotie : ∀ j : Fin w, j ≠ 0 → P' {ω' | Z ω' 0 = Z ω' j} = 0)
    (hexch : ∀ σ : Equiv.Perm (Fin w), P'.map (fun ω' ↦ Z ω' ∘ σ) = P'.map Z)
    (k : Fin w) :
    Filter.limsup
        (fun n ↦ (P n).real {ω | TauCeti.orderStatistic k (T n ω) < T n ω 0}) l ≤
      ((w - 1 - (k : ℕ) : ℕ) : ℝ) / (w : ℝ) := by
  have htend := tendsto_measureReal_orderStatistic_lt_of_tendstoInDistribution hT hnotie k
  rw [htend.limsup_eq]
  exact measureReal_orderStatistic_lt_le_of_exchangeable hT.aemeasurable_limit hexch k

/-- Asymptotic level validity for `ProbabilityTheory.rankTestCutoff`: under weak convergence
$T_n \Rightarrow Z$ to a permutation-invariant, tie-free limit $Z$, for $\alpha \in [0, 1)$,
the asymptotic $\limsup$ rejection probability is at most
$\lfloor \alpha w \rfloor / w \le \alpha$. -/
theorem limsup_measureReal_rankTestCutoff_lt_le_of_tendstoInDistribution
    {J Ω' : Type*} {Ω : J → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : J) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter J} [l.NeBot] {w : ℕ} [NeZero w]
    {T : (n : J) → Ω n → Fin w → ℝ} {Z : Ω' → Fin w → ℝ}
    (hT : TendstoInDistribution T l Z P P')
    (hnotie : ∀ j : Fin w, j ≠ 0 → P' {ω' | Z ω' 0 = Z ω' j} = 0)
    (hexch : ∀ σ : Equiv.Perm (Fin w), P'.map (fun ω' ↦ Z ω' ∘ σ) = P'.map Z)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Filter.limsup (fun n ↦ (P n).real
        {ω | TauCeti.orderStatistic (rankTestCutoff w α) (T n ω) < T n ω 0}) l ≤
        (⌊α * (w : ℝ)⌋₊ : ℝ) / (w : ℝ) ∧
      Filter.limsup (fun n ↦ (P n).real
        {ω | TauCeti.orderStatistic (rankTestCutoff w α) (T n ω) < T n ω 0}) l ≤ α := by
  have hgrid : Filter.limsup (fun n ↦ (P n).real
      {ω | TauCeti.orderStatistic (rankTestCutoff w α) (T n ω) < T n ω 0}) l ≤
      (⌊α * (w : ℝ)⌋₊ : ℝ) / (w : ℝ) := by
    simpa [sub_one_sub_rankTestCutoff_eq_floor hα0 hα1] using
      limsup_measureReal_orderStatistic_lt_le_of_tendstoInDistribution hT hnotie hexch
        (rankTestCutoff w α)
  have hwpos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (NeZero.pos w)
  have hα : (⌊α * (w : ℝ)⌋₊ : ℝ) / (w : ℝ) ≤ α :=
    (div_le_iff₀ hwpos).mpr (Nat.floor_le (mul_nonneg hα0 hwpos.le))
  exact ⟨hgrid, hgrid.trans hα⟩

/-- Under weak convergence $T_n \Rightarrow Z$ to a permutation-invariant, almost-surely injective
limit $Z$, the rank test with cutoff `rankTestCutoff w α` ($\alpha \in [0, 1)$) has asymptotic
rejection probability exactly $\lfloor \alpha w \rfloor / w$. -/
theorem tendsto_measureReal_rankTestCutoff_lt_eq_of_tendstoInDistribution
    {J Ω' : Type*} {Ω : J → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : J) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter J} {w : ℕ} [NeZero w]
    {T : (n : J) → Ω n → Fin w → ℝ} {Z : Ω' → Fin w → ℝ}
    (hT : TendstoInDistribution T l Z P P')
    (hexch : ∀ σ : Equiv.Perm (Fin w), P'.map (fun ω' ↦ Z ω' ∘ σ) = P'.map Z)
    (hinj : ∀ᵐ ω' ∂P', Function.Injective (Z ω'))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Filter.Tendsto
      (fun n ↦ (P n).real
        {ω | TauCeti.orderStatistic (rankTestCutoff w α) (T n ω) < T n ω 0}) l
      (𝓝 ((⌊α * (w : ℝ)⌋₊ : ℝ) / (w : ℝ))) := by
  have hnotie : ∀ j : Fin w, j ≠ 0 → P' {ω' | Z ω' 0 = Z ω' j} = 0 := fun j hj ↦ by
    refine measure_mono_null (fun ω' hω' ↦ ?_) (ae_iff.mp hinj)
    intro h_inj
    exact hj (h_inj hω').symm
  have htend := tendsto_measureReal_orderStatistic_lt_of_tendstoInDistribution hT hnotie
    (rankTestCutoff w α)
  have heq := measureReal_rankTestCutoff_lt_eq_of_exchangeable hT.aemeasurable_limit hexch hinj
    hα0 hα1
  rwa [heq] at htend

/-- Specialized asymptotic rank-test convergence for i.i.d. atomless limits: if
$T_n \Rightarrow Z$ where $Z$ has product law $\nu^{\otimes w}$ with `NullSingletonClass ν`, then
the rejection probability at cutoff `rankTestCutoff w α` ($\alpha \in [0, 1)$) converges to
$\lfloor \alpha w \rfloor / w$. -/
theorem tendsto_measureReal_rankTestCutoff_lt_eq_of_tendstoInDistribution_pi
    {J Ω' : Type*} {Ω : J → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : J) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter J} {w : ℕ} [NeZero w]
    {T : (n : J) → Ω n → Fin w → ℝ} {Z : Ω' → Fin w → ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hT : TendstoInDistribution T l Z P P')
    (hZ : HasLaw Z (Measure.pi fun _ : Fin w ↦ ν) P')
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Filter.Tendsto
      (fun n ↦ (P n).real
        {ω | TauCeti.orderStatistic (rankTestCutoff w α) (T n ω) < T n ω 0}) l
      (𝓝 ((⌊α * (w : ℝ)⌋₊ : ℝ) / (w : ℝ))) := by
  have hexch : ∀ σ : Equiv.Perm (Fin w), P'.map (fun ω' ↦ Z ω' ∘ σ) = P'.map Z := fun σ ↦ by
    have hinv := isGroupInvariantLaw_domMulAct_pi (n := w) ν (DomMulAct.mk σ)
    have hmeas : Measurable (fun x : Fin w → ℝ ↦ DomMulAct.mk σ • x) :=
      measurable_const_smul (DomMulAct.mk σ)
    have hcomp : (fun ω' ↦ Z ω' ∘ σ) = (fun x : Fin w → ℝ ↦ DomMulAct.mk σ • x) ∘ Z := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hZ.aemeasurable,
      hZ.map_eq, hinv]
  have hinj : ∀ᵐ ω' ∂P', Function.Injective (Z ω') := by
    have hpi := ae_injective_of_pi_nullSingletonClass (w := w) ν
    rw [← hZ.map_eq, ae_map_iff hZ.aemeasurable (measurableSet_injective_fin w)] at hpi
    exact hpi
  exact tendsto_measureReal_rankTestCutoff_lt_eq_of_tendstoInDistribution hT hexch hinj hα0 hα1

end AsymptoticConvergence

/-! ### Gaussian maximum atomlessness and concrete example -/

section GaussianMaximumAndWitness

/-- The $\ell^\infty$ maximum $\max_{i \in \iota} |Z_i|$ of a centered multivariate Gaussian
random vector $Z \sim \mathcal{N}(0, S)$ on `EuclideanSpace ℝ ι` has an atomless distribution
(`NullSingletonClass`) whenever at least one coordinate has strictly positive variance
($\exists i,\, 0 < S_{ii}$). -/
theorem nullSingletonClass_sup'_abs_multivariateGaussian
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hpos : ∃ i : ι, 0 < S i i) :
    NullSingletonClass
      ((multivariateGaussian 0 S).map
        fun z : EuclideanSpace ℝ ι ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ |z i|) := by
  refine ⟨fun c ↦ ?_⟩
  let g : EuclideanSpace ℝ ι → ℝ := fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ |z i|
  have hg_cont : Continuous g :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
      continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i)
  rw [Measure.map_apply hg_cont.measurable (MeasurableSet.singleton c)]
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · have hempty : g ⁻¹' {c} = ∅ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have h0 : 0 ≤ g z := le_trans (abs_nonneg (z i₀))
        (Finset.le_sup' (fun i ↦ |z i|) (Finset.mem_univ i₀))
      linarith
    rw [hempty, measure_empty]
  · obtain ⟨i₀, hi₀⟩ := hpos
    have hsub : g ⁻¹' {0} ⊆ {z : EuclideanSpace ℝ ι | z i₀ = 0} := by
      intro z hz
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
      have hle : |z i₀| ≤ 0 := hz ▸ Finset.le_sup' (fun i ↦ |z i|) (Finset.mem_univ i₀)
      exact abs_nonpos_iff.mp hle
    have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i₀)
    have hv : (S i₀ i₀).toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hi₀)
    have : NullSingletonClass (gaussianReal 0 (S i₀ i₀).toNNReal) :=
      nullSingletonClass_gaussianReal hv
    have hzero : multivariateGaussian (0 : EuclideanSpace ℝ ι) S
        {z : EuclideanSpace ℝ ι | z i₀ = 0} = 0 := by
      rw [show {z : EuclideanSpace ℝ ι | z i₀ = 0} = (fun z : EuclideanSpace ℝ ι ↦ z i₀) ⁻¹' {0}
          from rfl,
        ← Measure.map_apply hmp.measurable (MeasurableSet.singleton 0), hmp.map_eq]
      have h0 : WithLp.ofLp (0 : EuclideanSpace ℝ ι) i₀ = 0 := rfl
      rw [h0]
      exact measure_singleton 0
    exact measure_mono_null hsub hzero
  · have hsub : g ⁻¹' {c} ⊆
        ⋃ i : ι, {z : EuclideanSpace ℝ ι | z i = c} ∪ {z : EuclideanSpace ℝ ι | z i = -c} := by
      intro z hz
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ |z i|)
      have hzg : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |z j|) = c := hz
      rw [hzg] at hi
      rcases (abs_eq hc_pos.le).mp hi.symm with hpos_eq | hneg_eq
      · exact Set.mem_iUnion.mpr ⟨i, Or.inl hpos_eq⟩
      · exact Set.mem_iUnion.mpr ⟨i, Or.inr hneg_eq⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
    have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)
    have hval : ∀ t : ℝ, t ≠ 0 →
        multivariateGaussian (0 : EuclideanSpace ℝ ι) S
          {z : EuclideanSpace ℝ ι | z i = t} = 0 := fun t ht ↦ by
      rw [show {z : EuclideanSpace ℝ ι | z i = t} = (fun z : EuclideanSpace ℝ ι ↦ z i) ⁻¹' {t}
          from rfl,
        ← Measure.map_apply hmp.measurable (MeasurableSet.singleton t), hmp.map_eq]
      have h0 : WithLp.ofLp (0 : EuclideanSpace ℝ ι) i = 0 := rfl
      rw [h0]
      by_cases hvar : (S i i).toNNReal = 0
      · rw [hvar, gaussianReal_zero_var]
        simp [ht.symm]
      · have : NullSingletonClass (gaussianReal 0 (S i i).toNNReal) :=
          nullSingletonClass_gaussianReal hvar
        exact measure_singleton t
    exact measure_union_null (hval c hc_pos.ne') (hval (-c) (neg_ne_zero.mpr hc_pos.ne'))

/-- Concrete example: for i.i.d. standard Gaussian variables `gaussianReal 0 1` on `Fin 3` and
nominal level $\alpha = 1 / 3$, the rank-test cutoff equals `1 : Fin 3` and the rejection
probability equals $1 / 3$ both in finite samples and along the constant limit sequence. -/
theorem rankTest_gaussianReal_fin3_witness :
    let ν : Measure ℝ := gaussianReal 0 1
    let P : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ ν
    (rankTestCutoff 3 (1 / 3 : ℝ) : ℕ) = 1 ∧
      P.real {x : Fin 3 → ℝ | TauCeti.orderStatistic (rankTestCutoff 3 (1 / 3 : ℝ)) x < x 0} =
        1 / 3 ∧
      Filter.Tendsto
        (fun _ : ℕ ↦ P.real
          {x : Fin 3 → ℝ | TauCeti.orderStatistic (rankTestCutoff 3 (1 / 3 : ℝ)) x < x 0})
        atTop (𝓝 (1 / 3 : ℝ)) := by
  intro ν P
  have : NullSingletonClass ν := nullSingletonClass_gaussianReal one_ne_zero
  have hα0 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hα1 : (1 / 3 : ℝ) < 1 := by norm_num
  have hfloor : ⌊(1 / 3 : ℝ) * (3 : ℕ)⌋₊ = 1 := by norm_num
  have hcut : (rankTestCutoff 3 (1 / 3 : ℝ) : ℕ) = 1 := by
    rw [rankTestCutoff_val_eq_sub hα0 hα1]
    simp only [Nat.cast_ofNat] at hfloor ⊢
    rw [hfloor]
  have hexch : ∀ σ : Equiv.Perm (Fin 3), P.map (fun x ↦ x ∘ σ) = P.map id := fun σ ↦ by
    rw [Measure.map_id]
    exact isGroupInvariantLaw_domMulAct_pi (n := 3) ν (DomMulAct.mk σ)
  have hinj : ∀ᵐ x ∂P, Function.Injective x := ae_injective_of_pi_nullSingletonClass ν
  have hprob : P.real
      {x : Fin 3 → ℝ |
        TauCeti.orderStatistic (rankTestCutoff 3 (1 / 3 : ℝ)) x < x 0} = 1 / 3 := by
    have heq := measureReal_rankTestCutoff_lt_eq_of_exchangeable (Z := id)
      aemeasurable_id hexch hinj hα0 hα1
    simp only [Nat.cast_ofNat] at hfloor heq
    simpa [hfloor] using heq
  refine ⟨hcut, hprob, ?_⟩
  rw [hprob]
  exact tendsto_const_nhds

end GaussianMaximumAndWitness

end ProbabilityTheory
