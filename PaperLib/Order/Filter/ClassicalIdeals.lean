module

public import PaperLib.MeasureTheory.Constructions.BinaryExpansion
public import PaperLib.Order.Filter.FreeIdeal
public import PaperLib.Probability.Exchangeability.AsymptoticDensity

import Mathlib.Analysis.PSeries
import Mathlib.Topology.ClopenBox

/-!
# Classical Free Ideals on `ℕ` and Solecki's Ideal on Cantor Space

This module develops four benchmark free set ideals on countable infinite carriers, realizing the
classical structural separations among tallness (`Order.Ideal.IsTall`), the $P$-ideal property
(`Order.Ideal.IsPIdeal`), and countable generation (`Order.Ideal.IsCountablyGenerated`):

1. **Fréchet ideal `Order.Ideal.finite ℕ` and its Fubini square**: free, non-tall, a $P$-ideal,
   and countably generated, whereas `Order.Ideal.fubiniProd (Order.Ideal.finite ℕ)
   (Order.Ideal.finite ℕ)` is tall.
2. **Harmonic summable ideal `Order.Ideal.harmonicSummableIdeal`** ($\mathcal{I}_{1/n}$): free,
   tall, a $P$-ideal, and not countably generated, coinciding with
   `Order.Ideal.summableIdeal (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))`.
3. **Asymptotic natural density-zero ideal `Order.Ideal.asymptoticDensityIdeal`**
   ($\mathcal{I}_d$): coincides with `Order.Ideal.densityZero`, satisfies
   $\mathcal{I}_{1/n} \le \mathcal{I}_d$, and is free, tall, a $P$-ideal, and not countably
   generated.
4. **Solecki's clopen-half ideal `Order.Ideal.soleckiIdeal`** ($\mathcal{S}$) on
   `Order.Ideal.soleckiOmega`: free, tall, not a $P$-ideal, and not countably generated.

## Main declarations

- `Order.Ideal.isFree_finite_nat`, `Order.Ideal.not_isTall_finite_nat`,
  `Order.Ideal.isPIdeal_finite_nat`, `Order.Ideal.isCountablyGenerated_finite_nat`,
  `Order.Ideal.isTall_fubiniProd_finite_nat`.
- `Order.Ideal.harmonicSummableIdeal`, `Order.Ideal.harmonicSummableIdeal_def`,
  `Order.Ideal.mem_harmonicSummableIdeal_iff`,
  `Order.Ideal.harmonicSummableIdeal_eq_summableIdeal`,
  `Order.Ideal.finite_le_harmonicSummableIdeal`,
  `Order.Ideal.isFree_harmonicSummableIdeal`, `Order.Ideal.isTall_harmonicSummableIdeal`,
  `Order.Ideal.isPIdeal_harmonicSummableIdeal`,
  `Order.Ideal.not_isCountablyGenerated_harmonicSummableIdeal`.
- `Order.Ideal.asymptoticDensityIdeal`, `Order.Ideal.asymptoticDensityIdeal_def`,
  `Order.Ideal.mem_asymptoticDensityIdeal_iff`,
  `Order.Ideal.asymptoticDensityIdeal_eq_densityZero`,
  `Order.Ideal.harmonicSummableIdeal_le_asymptoticDensityIdeal`,
  `Order.Ideal.isFree_asymptoticDensityIdeal`, `Order.Ideal.isTall_asymptoticDensityIdeal`,
  `Order.Ideal.isPIdeal_asymptoticDensityIdeal`,
  `Order.Ideal.not_isCountablyGenerated_asymptoticDensityIdeal`.
- `Order.Ideal.soleckiOmega`, `Order.Ideal.instCountableSoleckiOmega`,
  `Order.Ideal.instInfiniteSoleckiOmega`, `Order.Ideal.soleckiGenerator`,
  `Order.Ideal.soleckiGenerator_def`, `Order.Ideal.mem_soleckiGenerator_iff`,
  `Order.Ideal.soleckiIdeal`, `Order.Ideal.soleckiIdeal_def`,
  `Order.Ideal.mem_soleckiIdeal_iff`, `Order.Ideal.isFree_soleckiIdeal`,
  `Order.Ideal.isTall_soleckiIdeal`, `Order.Ideal.not_isPIdeal_soleckiIdeal`,
  `Order.Ideal.not_isCountablyGenerated_soleckiIdeal`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Order.Ideal

/-! ### Section 1: The Fréchet ideal on `ℕ` and its Fubini square -/

/-- The Fréchet ideal `Order.Ideal.finite ℕ` of finite subsets of $\mathbb{N}$ is free. -/
theorem isFree_finite_nat : (PaperLib.Order.Ideal.finite ℕ).IsFree := isFree_finite ℕ

/-- The Fréchet ideal `Order.Ideal.finite ℕ` is not tall. -/
theorem not_isTall_finite_nat : ¬ (PaperLib.Order.Ideal.finite ℕ).IsTall := fun htall ↦
  let ⟨_, hBmem, hBinf, _⟩ := isTall_iff.mp htall univ infinite_univ
  hBinf (PaperLib.Order.Ideal.mem_finite.mp hBmem)

/-- The Fréchet ideal `Order.Ideal.finite ℕ` is a $P$-ideal. -/
theorem isPIdeal_finite_nat : (PaperLib.Order.Ideal.finite ℕ).IsPIdeal :=
  isPIdeal_iff.mpr fun 𝒜 h𝒜 ↦
    ⟨∅, (PaperLib.Order.Ideal.finite ℕ).bot_mem,
      fun n ↦ by simpa using PaperLib.Order.Ideal.mem_finite.mp (h𝒜 n)⟩

/-- The Fréchet ideal `Order.Ideal.finite ℕ` is countably generated. -/
theorem isCountablyGenerated_finite_nat :
    (PaperLib.Order.Ideal.finite ℕ).IsCountablyGenerated :=
  isCountablyGenerated_finite ℕ

/-- The Fubini product $\mathrm{Fin}(\mathbb{N}) \times \mathrm{Fin}(\mathbb{N})$ on
$\mathbb{N} \times \mathbb{N}$ is tall. -/
theorem isTall_fubiniProd_finite_nat :
    (fubiniProd (PaperLib.Order.Ideal.finite ℕ) (PaperLib.Order.Ideal.finite ℕ)).IsTall :=
  isTall_fubiniProd_finite ℕ ℕ

/-! ### Section 2: The harmonic summable ideal $\mathcal{I}_{1/n}$ on `ℕ` -/

/-- The *harmonic summable ideal* $\mathcal{I}_{1/n}$ on $\mathbb{N}$, consisting of all subsets
$A \subseteq \mathbb{N}$ for which $\sum_{n=0}^\infty \mathbf{1}_A(n) / (n + 1) < \infty$. -/
def harmonicSummableIdeal : Order.Ideal (Set ℕ) where
  toLowerSet :=
    ⟨{A : Set ℕ | Summable fun n : ℕ ↦ A.indicator (fun k ↦ (1 : ℝ) / (k + 1)) n},
      fun _ _ hBA hA ↦ Summable.of_nonneg_of_le
        (fun n ↦ indicator_nonneg (fun _ _ ↦ by positivity) n)
        (fun n ↦ indicator_le_indicator_of_subset hBA (fun _ ↦ by positivity) n) hA⟩
  nonempty' := ⟨∅, by simp⟩
  directed' A hA B hB := ⟨A ∪ B, Summable.of_nonneg_of_le
    (fun n ↦ indicator_nonneg (fun _ _ ↦ by positivity) n)
    (fun n ↦ by
      have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      by_cases hnA : n ∈ A <;> by_cases hnB : n ∈ B <;>
        simp only [mem_union, hnA, hnB, or_true, or_false, indicator_of_mem, indicator_of_notMem,
          not_false_eq_true] <;> linarith)
    (hA.add hB), subset_union_left, subset_union_right⟩

/-- Definitional unfolding of `Order.Ideal.harmonicSummableIdeal`. -/
lemma harmonicSummableIdeal_def :
    (harmonicSummableIdeal : Set (Set ℕ)) =
      {A : Set ℕ | Summable fun n : ℕ ↦ A.indicator (fun k ↦ (1 : ℝ) / (k + 1)) n} := by rfl

/-- Membership characterization for `Order.Ideal.harmonicSummableIdeal`. -/
@[simp, grind =]
lemma mem_harmonicSummableIdeal_iff {A : Set ℕ} :
    A ∈ harmonicSummableIdeal ↔
      Summable fun n : ℕ ↦ A.indicator (fun k ↦ (1 : ℝ) / (k + 1)) n := Iff.rfl

/-- Identification of `Order.Ideal.harmonicSummableIdeal` with the weighted summable ideal
`Order.Ideal.summableIdeal (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))`. -/
theorem harmonicSummableIdeal_eq_summableIdeal :
    harmonicSummableIdeal = summableIdeal (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) := by
  ext A
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_harmonicSummableIdeal_iff, mem_summableIdeal_iff]
  exact (summable_subtype_iff_indicator (s := A)
    (f := fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1))).symm

/-- Every finite subset of $\mathbb{N}$ belongs to `Order.Ideal.harmonicSummableIdeal`. -/
theorem finite_le_harmonicSummableIdeal :
    PaperLib.Order.Ideal.finite ℕ ≤ harmonicSummableIdeal :=
  fun A hA ↦ by
    have hfin : A.Finite := PaperLib.Order.Ideal.mem_finite.mp hA
    exact mem_harmonicSummableIdeal_iff.mpr <|
      summable_of_ne_finset_zero (s := hfin.toFinset) fun _ hn ↦
        indicator_of_notMem (fun hnA ↦ hn (hfin.mem_toFinset.mpr hnA)) _

/-- The harmonic summable ideal `Order.Ideal.harmonicSummableIdeal` is free. -/
theorem isFree_harmonicSummableIdeal : harmonicSummableIdeal.IsFree := by
  refine { toIsProper := isProper_iff_top_notMem.mpr ?_
           finite_le := finite_le_harmonicSummableIdeal }
  rw [top_eq_univ, mem_harmonicSummableIdeal_iff, indicator_univ]
  intro hsum
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff 1).mp (by simpa [one_div] using hsum))

private noncomputable def lacunaryNext {A : Set ℕ} (hA : A.Infinite) (M : ℕ) : ℕ :=
  (infinite_iff_exists_gt.mp hA M).choose

private lemma lacunaryNext_spec {A : Set ℕ} (hA : A.Infinite) (M : ℕ) :
    lacunaryNext hA M ∈ A ∧ M < lacunaryNext hA M :=
  (infinite_iff_exists_gt.mp hA M).choose_spec

/-- The harmonic summable ideal `Order.Ideal.harmonicSummableIdeal` is tall. -/
theorem isTall_harmonicSummableIdeal : harmonicSummableIdeal.IsTall :=
  isTall_iff.mpr fun A hA ↦ by
    let seq : ℕ → ℕ := fun k ↦
      Nat.rec (lacunaryNext hA 1) (fun m prev ↦ lacunaryNext hA (max prev (2 ^ (m + 1)))) k
    have hseq_mem : ∀ k, seq k ∈ A := fun k ↦ by cases k <;> simp [seq, (lacunaryNext_spec hA _).1]
    have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ fun _ ↦
      lt_of_le_of_lt (le_max_left _ _) (lacunaryNext_spec hA _).2
    have hseq_pow : ∀ k, 2 ^ k ≤ seq k := fun k ↦ by
      cases k with
      | zero => exact le_of_lt (lacunaryNext_spec hA 1).2
      | succ m => exact le_of_lt (lt_of_le_of_lt (le_max_right _ _) (lacunaryNext_spec hA _).2)
    refine ⟨range seq, ?_, infinite_range_of_injective hseq_mono.injective,
      by rintro _ ⟨k, rfl⟩; exact hseq_mem k⟩
    rw [mem_harmonicSummableIdeal_iff,
      ← hseq_mono.injective.summable_iff (fun _ hn ↦ indicator_of_notMem hn _)]
    refine Summable.of_nonneg_of_le
      (fun k ↦ by
        dsimp only [Function.comp_apply]
        exact indicator_nonneg (fun _ _ ↦ by positivity) (seq k))
      (fun k ↦ ?_) summable_geometric_two
    dsimp only [Function.comp_apply]
    rw [indicator_of_mem (mem_range_self k), one_div_pow]
    have hle : (2 : ℝ) ^ k ≤ (Nat.cast (seq k) : ℝ) + 1 := by
      have hcast : ((2 ^ k : ℕ) : ℝ) ≤ ((seq k + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (le_trans (hseq_pow k) (Nat.le_succ _))
      simpa using hcast
    exact one_div_le_one_div_of_le (by positivity) hle

/-- The harmonic summable ideal `Order.Ideal.harmonicSummableIdeal` is a $P$-ideal. -/
theorem isPIdeal_harmonicSummableIdeal : harmonicSummableIdeal.IsPIdeal :=
  isPIdeal_iff.mpr fun 𝒜 h𝒜 ↦ by
    classical
    let w : ℕ → ℝ := fun k ↦ (1 : ℝ) / (k + 1)
    have hw : ∀ k, 0 ≤ w k := fun _ ↦ by positivity
    let f : ℕ → ℕ → ℝ := fun m n ↦ (𝒜 m).indicator w n
    have hf_sum : ∀ m, Summable (f m) := fun m ↦ mem_harmonicSummableIdeal_iff.mp (h𝒜 m)
    have hex_N : ∀ m : ℕ, ∃ N : ℕ, m ≤ N ∧
        ∀ s : Finset ℕ, ∑ k ∈ s, (𝒜 m ∩ Ici N).indicator w k ≤ (1 / 2 : ℝ) ^ m := fun m ↦ by
      have hgt : (∑' k, f m k) - (1 / 2 : ℝ) ^ m < ∑' k, f m k := sub_lt_self _ (by positivity)
      obtain ⟨N₀, hN₀⟩ :=
        eventually_atTop.mp ((hf_sum m).hasSum.tendsto_sum_nat.eventually (lt_mem_nhds hgt))
      refine ⟨max m N₀, le_max_left m N₀, fun s ↦ ?_⟩
      let N := max m N₀
      have hN := hN₀ N (le_max_right m N₀)
      let s' := s.filter (N ≤ ·)
      have hdisj : Disjoint (Finset.range N) s' := Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
        have := Finset.mem_range.mp hk₁; have := (Finset.mem_filter.mp hk₂).2; omega
      have hle : (∑ k ∈ Finset.range N, f m k) + ∑ k ∈ s', f m k ≤ ∑' k, f m k := by
        rw [← Finset.sum_union hdisj]
        exact (hf_sum m).sum_le_tsum _ fun k _ ↦ indicator_nonneg (fun i _ ↦ hw i) k
      have heq : ∑ k ∈ s, (𝒜 m ∩ Ici N).indicator w k = ∑ k ∈ s', f m k := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun k _ ↦ by
          by_cases hkN : N ≤ k <;> by_cases hkA : k ∈ 𝒜 m <;> simp [f, hkN, hkA]
      linarith
    choose N hNm hNtail using hex_N
    let B : Set ℕ := ⋃ m : ℕ, 𝒜 m ∩ Ici (N m)
    refine ⟨B, ?_, fun m ↦ (finite_lt_nat (N m)).subset fun k ⟨hkA, hkB⟩ ↦ ?_⟩
    · rw [mem_harmonicSummableIdeal_iff]
      refine summable_of_sum_le (fun n ↦ indicator_nonneg (fun i _ ↦ hw i) n) (c := 2) fun s ↦ ?_
      let M : ℕ := s.sup id + 1
      have hpt : ∀ k ∈ s, B.indicator w k ≤
          ∑ m ∈ Finset.range M, (𝒜 m ∩ Ici (N m)).indicator w k := fun k hks ↦ by
        by_cases hkB : k ∈ B
        · obtain ⟨m, hmA, hmN⟩ := mem_iUnion.mp hkB
          have hm_lt : m < M := by
            have hk_le : k ≤ s.sup id := Finset.le_sup (f := id) hks
            have h1 := hNm m
            have h2 : N m ≤ k := hmN
            dsimp only [M]
            omega
          have heq_w : w k = (𝒜 m ∩ Ici (N m)).indicator w k :=
            (indicator_of_mem (⟨hmA, hmN⟩ : k ∈ 𝒜 m ∩ Ici (N m)) w).symm
          rw [indicator_of_mem hkB, heq_w]
          exact Finset.single_le_sum (f := fun j ↦ (𝒜 j ∩ Ici (N j)).indicator w k)
            (fun _ _ ↦ indicator_nonneg (fun i _ ↦ hw i) k) (Finset.mem_range.mpr hm_lt)
        · rw [indicator_of_notMem hkB]
          exact Finset.sum_nonneg fun _ _ ↦ indicator_nonneg (fun i _ ↦ hw i) k
      calc ∑ k ∈ s, B.indicator w k
          ≤ ∑ k ∈ s, ∑ m ∈ Finset.range M, (𝒜 m ∩ Ici (N m)).indicator w k :=
            Finset.sum_le_sum hpt
        _ = ∑ m ∈ Finset.range M, ∑ k ∈ s, (𝒜 m ∩ Ici (N m)).indicator w k := Finset.sum_comm
        _ ≤ ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m := Finset.sum_le_sum fun m _ ↦ hNtail m s
        _ ≤ 2 := sum_geometric_two_le M
    · change k < N m; by_contra! hge; exact hkB (mem_iUnion.mpr ⟨m, hkA, hge⟩)

/-- Negative witness: `Order.Ideal.harmonicSummableIdeal` is not countably generated. -/
theorem not_isCountablyGenerated_harmonicSummableIdeal :
    ¬ harmonicSummableIdeal.IsCountablyGenerated :=
  not_isCountablyGenerated_of_isFree_of_isTall
    isFree_harmonicSummableIdeal isTall_harmonicSummableIdeal

/-! ### Section 3: The asymptotic density-zero ideal $\mathcal{I}_d$ on `ℕ` -/

/-- The *asymptotic density-zero ideal* $\mathcal{I}_d$ on $\mathbb{N}$, consisting of all subsets
$A \subseteq \mathbb{N}$ having asymptotic natural density $0$. -/
def asymptoticDensityIdeal : Order.Ideal (Set ℕ) where
  toLowerSet := ⟨{A : Set ℕ | HasAsymptoticDensity A 0},
    fun _ B hBA hA ↦
      squeeze_zero (natInitialDensity_nonneg B) (natInitialDensity_mono_set hBA) hA⟩
  nonempty' := ⟨∅, hasAsymptoticDensity_empty⟩
  directed' A hA B hB :=
    ⟨A ∪ B, by
      change HasAsymptoticDensity (A ∪ B) 0
      simpa only [union_sdiff_self, add_zero] using hA.union_disjoint disjoint_sdiff_right
        (squeeze_zero (natInitialDensity_nonneg (B \ A))
          (natInitialDensity_mono_set sdiff_subset) hB),
      subset_union_left, subset_union_right⟩

/-- Definitional unfolding of `Order.Ideal.asymptoticDensityIdeal`. -/
lemma asymptoticDensityIdeal_def :
    (asymptoticDensityIdeal : Set (Set ℕ)) = {A : Set ℕ | HasAsymptoticDensity A 0} := by rfl

/-- Membership characterization for `Order.Ideal.asymptoticDensityIdeal`. -/
@[simp, grind =]
lemma mem_asymptoticDensityIdeal_iff {A : Set ℕ} :
    A ∈ asymptoticDensityIdeal ↔ HasAsymptoticDensity A 0 := Iff.rfl

/-- Identification of `Order.Ideal.asymptoticDensityIdeal` with `Order.Ideal.densityZero`. -/
theorem asymptoticDensityIdeal_eq_densityZero : asymptoticDensityIdeal = densityZero := by
  ext A
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_asymptoticDensityIdeal_iff,
    mem_densityZero_iff_hasAsymptoticDensity]

/-- Classical inclusion $\mathcal{I}_{1/n} \le \mathcal{I}_d$: every subset of $\mathbb{N}$ with
convergent reciprocal series has asymptotic natural density $0$. -/
theorem harmonicSummableIdeal_le_asymptoticDensityIdeal :
    harmonicSummableIdeal ≤ asymptoticDensityIdeal := by
  intro A hA
  rw [mem_harmonicSummableIdeal_iff] at hA
  rw [mem_asymptoticDensityIdeal_iff, hasAsymptoticDensity_iff, Metric.tendsto_atTop]
  let f : ℕ → ℝ := fun k ↦ A.indicator (fun m ↦ (1 : ℝ) / (m + 1)) k
  have hf_nn : ∀ k, 0 ≤ f k := fun k ↦ indicator_nonneg (fun _ _ ↦ by positivity) k
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hA.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε))))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_const_div_atTop_nhds_zero_nat (N₀ : ℝ)).eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨max (max N₀ N₁) 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn)
  have hn_N₀ : N₀ ≤ n := le_trans (le_max_left N₀ N₁) (le_trans (le_max_left _ _) hn)
  have hn_N₁ : N₁ ≤ n := le_trans (le_max_right N₀ N₁) (le_trans (le_max_left _ _) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (natInitialDensity_nonneg A n)]
  have hdisj : Disjoint (Finset.range N₀) (Finset.Ico N₀ n) := Finset.disjoint_left.mpr
    fun _ hk₁ hk₂ ↦ by
      have := Finset.mem_range.mp hk₁; have := (Finset.mem_Ico.mp hk₂).1; omega
  have htail : ∑ k ∈ Finset.Ico N₀ n, f k < ε / 2 := by
    have hsum_le : (∑ k ∈ Finset.range N₀, f k) + ∑ k ∈ Finset.Ico N₀ n, f k ≤ ∑' k, f k := by
      rw [← Finset.sum_union hdisj]; exact hA.sum_le_tsum _ fun k _ ↦ hf_nn k
    linarith [hN₀ N₀ le_rfl]
  have hsplit : Finset.range n = Finset.range N₀ ∪ Finset.Ico N₀ n := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hcount : (natInitialCount A n : ℝ) ≤ (N₀ : ℝ) + (n : ℝ) * ∑ k ∈ Finset.Ico N₀ n, f k := by
    rw [natInitialCount_def, hsplit, Finset.sum_union hdisj, Nat.cast_add, ← natInitialCount_def,
      Nat.cast_sum, Finset.mul_sum]
    refine add_le_add (by exact_mod_cast natInitialCount_le A N₀)
      (Finset.sum_le_sum fun k hk ↦ ?_)
    have hk_lt : k < n := (Finset.mem_Ico.mp hk).2
    by_cases hkA : k ∈ A
    · simp only [f, hkA, indicator_of_mem, Pi.one_apply, Nat.cast_one, mul_one_div]
      have hk1 : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk_lt
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    · simp [f, hkA]
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hdens : natInitialDensity A n ≤ (N₀ : ℝ) / (n : ℝ) + ∑ k ∈ Finset.Ico N₀ n, f k := by
    calc natInitialDensity A n
        ≤ ((N₀ : ℝ) + (n : ℝ) * ∑ k ∈ Finset.Ico N₀ n, f k) / (n : ℝ) :=
          div_le_div_of_nonneg_right hcount hn_real.le
      _ = (N₀ : ℝ) / (n : ℝ) + ∑ k ∈ Finset.Ico N₀ n, f k := by
          rw [add_div, mul_div_cancel_left₀ _ hn_real.ne']
  linarith [hN₁ n hn_N₁]

/-- The asymptotic density-zero ideal `Order.Ideal.asymptoticDensityIdeal` is free. -/
theorem isFree_asymptoticDensityIdeal : asymptoticDensityIdeal.IsFree :=
  { toIsProper := isProper_iff_top_notMem.mpr fun h0 ↦
      one_ne_zero (hasAsymptoticDensity_univ.unique (mem_asymptoticDensityIdeal_iff.mp h0))
    finite_le := fun _ hA ↦ (PaperLib.Order.Ideal.mem_finite.mp hA).hasAsymptoticDensity_zero }

/-- The asymptotic density-zero ideal `Order.Ideal.asymptoticDensityIdeal` is tall. -/
theorem isTall_asymptoticDensityIdeal : asymptoticDensityIdeal.IsTall :=
  isTall_harmonicSummableIdeal.mono harmonicSummableIdeal_le_asymptoticDensityIdeal

/-- The asymptotic density-zero ideal `Order.Ideal.asymptoticDensityIdeal` is a $P$-ideal. -/
theorem isPIdeal_asymptoticDensityIdeal : asymptoticDensityIdeal.IsPIdeal :=
    isPIdeal_iff.mpr fun 𝒜 h𝒜 ↦ by
  classical
  let C : ℕ → Set ℕ := fun m ↦ (Finset.range (m + 1)).sup 𝒜
  have hCI : ∀ m, HasAsymptoticDensity (C m) 0 := fun m ↦
    mem_asymptoticDensityIdeal_iff.mp
      (asymptoticDensityIdeal.finsetSup_mem_iff.mpr fun j _ ↦ h𝒜 j)
  have hCmono : Monotone C := fun _ _ hij ↦
    Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hij 1))
  have hAC : ∀ m, 𝒜 m ⊆ C m := fun m ↦
    Finset.le_sup (f := 𝒜) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  choose K hK using fun m : ℕ ↦
    show ∃ K : ℕ, ∀ n ≥ K, natInitialDensity (C m) n ≤ 1 / ((m : ℝ) + 1) from
      eventually_atTop.mp
        ((hasAsymptoticDensity_iff.mp (hCI m)).eventually (Iic_mem_nhds (by positivity)))
  let N : ℕ → ℕ := fun m ↦ Nat.rec (max (K 0) 1) (fun j prev ↦ max (prev + 1) (K (j + 1))) m
  have hN_mono : StrictMono N := strictMono_nat_of_lt_succ fun _ ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_K : ∀ m, K m ≤ N m := fun m ↦ by cases m <;> simp [N]
  let B : Set ℕ := ⋃ j : ℕ, C j ∩ Ico (N j) (N (j + 1))
  have hex_gt : ∀ k : ℕ, ∃ r : ℕ, k < N (r + 1) := fun k ↦
    ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (hN_mono.id_le (k + 1))⟩
  have hfind_bounds : ∀ {i k : ℕ}, N i ≤ k →
      i ≤ Nat.find (hex_gt k) ∧ N (Nat.find (hex_gt k)) ≤ k ∧
        k < N (Nat.find (hex_gt k) + 1) := fun {i k} hge ↦ by
    have hlt : k < N (Nat.find (hex_gt k) + 1) := Nat.find_spec (hex_gt k)
    have hij : i ≤ Nat.find (hex_gt k) := by
      by_contra! hji
      have hle : N (Nat.find (hex_gt k) + 1) ≤ N i := hN_mono.monotone (Nat.succ_le_of_lt hji)
      omega
    have hNj : N (Nat.find (hex_gt k)) ≤ k := by
      rcases eq_or_ne (Nat.find (hex_gt k)) 0 with hj0 | hj0
      · rw [hj0]; exact le_trans (hN_mono.monotone (Nat.zero_le i)) hge
      · obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hlt_find : j' < Nat.find (hex_gt k) := by omega
        have hmin := not_lt.mp (Nat.find_min (hex_gt k) hlt_find)
        rwa [hj']
    exact ⟨hij, hNj, hlt⟩
  refine ⟨B, ?_, fun i ↦ (finite_lt_nat (N i)).subset fun k ⟨hkA, hkB⟩ ↦ ?_⟩
  · rw [mem_asymptoticDensityIdeal_iff, hasAsymptoticDensity_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨N M, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (natInitialDensity_nonneg B n)]
    obtain ⟨hMm, hNm_le, hn_lt⟩ := hfind_bounds hn
    have hB_le : natInitialDensity B n ≤ natInitialDensity (C (Nat.find (hex_gt n))) n := by
      refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.sum_le_sum fun k hk ↦ ?_))
        (Nat.cast_nonneg _)
      have hk_lt : k < n := Finset.mem_range.mp hk
      by_cases hkB : k ∈ B
      · obtain ⟨j, hkjC, hkjN, _⟩ := mem_iUnion.mp hkB
        have hjm : j ≤ Nat.find (hex_gt n) := by
          by_contra! hm_lt_j
          have hle : N (Nat.find (hex_gt n) + 1) ≤ N j :=
            hN_mono.monotone (Nat.succ_le_of_lt hm_lt_j)
          omega
        simp [hkB, hCmono hjm hkjC]
      · simp [hkB]
    have hle1 : natInitialDensity (C (Nat.find (hex_gt n))) n ≤
        1 / ((Nat.find (hex_gt n) : ℝ) + 1) :=
      hK _ n (le_trans (hN_K _) hNm_le)
    have hle2 : 1 / ((Nat.find (hex_gt n) : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hMm 1)
    linarith
  · change k < N i
    by_contra! hge
    obtain ⟨hij, hNj, hk_lt⟩ := hfind_bounds hge
    exact hkB (mem_iUnion.mpr ⟨_, hCmono hij (hAC i hkA), hNj, hk_lt⟩)

/-- Negative witness: `Order.Ideal.asymptoticDensityIdeal` is not countably generated. -/
theorem not_isCountablyGenerated_asymptoticDensityIdeal :
    ¬ asymptoticDensityIdeal.IsCountablyGenerated :=
  not_isCountablyGenerated_of_isFree_of_isTall
    isFree_asymptoticDensityIdeal isTall_asymptoticDensityIdeal

/-! ### Section 4: Solecki's ideal on Cantor space -/

/-- Carrier `Order.Ideal.soleckiOmega` consisting of all clopen subsets
$A \subseteq (\mathbb{N} \to \mathrm{Bool})$ of fair coin-tossing measure
`MeasureTheory.cantorUniformMeasure A = 2⁻¹`. -/
@[expose]
def soleckiOmega : Type :=
  {A : Set (ℕ → Bool) // IsClopen A ∧ MeasureTheory.cantorUniformMeasure A = (2⁻¹ : ℝ≥0∞)}

private def cantTrunc (N : ℕ) (x : ℕ → Bool) : Fin N → Bool := fun i ↦ x i.val

private def finPrefixCylUnion {N : ℕ} (S : Finset (Fin N → Bool)) : Set (ℕ → Bool) :=
  ⋃ u ∈ S, PiNat.wordCylinder (List.ofFn u)

private lemma mem_finPrefixCylUnion_iff {N : ℕ} {S : Finset (Fin N → Bool)} {x : ℕ → Bool} :
    x ∈ finPrefixCylUnion S ↔ cantTrunc N x ∈ S := by
  simp only [finPrefixCylUnion, mem_iUnion, PiNat.mem_wordCylinder_iff, List.length_ofFn,
    List.getElem_ofFn, exists_prop]
  exact ⟨fun ⟨u, huS, hxu⟩ ↦ (funext fun i ↦ hxu i.val i.isLt : cantTrunc N x = u) ▸ huS,
    fun hxS ↦ ⟨cantTrunc N x, hxS, fun _ _ ↦ rfl⟩⟩

private lemma cantorUniformMeasure_finPrefixCylUnion {N : ℕ} (S : Finset (Fin N → Bool)) :
    MeasureTheory.cantorUniformMeasure (finPrefixCylUnion S) =
      (S.card : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ N := by
  have hdisj : (S : Set (Fin N → Bool)).PairwiseDisjoint
      fun u ↦ PiNat.wordCylinder (List.ofFn u) := fun u _ v _ huv ↦
    disjoint_left.mpr fun x hxu hxv ↦ huv <| funext fun i ↦ by
      simpa using (PiNat.mem_wordCylinder_iff.mp hxu i.val (by simp)).symm.trans
        (PiNat.mem_wordCylinder_iff.mp hxv i.val (by simp))
  rw [finPrefixCylUnion,
    measure_biUnion_finset hdisj fun u _ ↦ PiNat.measurableSet_wordCylinder (List.ofFn u)]
  simp [cantorUniformMeasure_wordCylinder]

private noncomputable def mkSoleckiOmega {M : ℕ} (S : Finset (Fin (M + 1) → Bool))
    (hcard : S.card = 2 ^ M) : soleckiOmega :=
  ⟨finPrefixCylUnion S,
    S.finite_toSet.isClopen_biUnion fun u _ ↦ PiNat.isClopen_wordCylinder (List.ofFn u), by
    have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    rw [cantorUniformMeasure_finPrefixCylUnion, hcard, Nat.cast_pow, Nat.cast_ofNat, pow_succ,
      ← mul_assoc, ← mul_pow, h2, one_pow, one_mul]⟩

/-- The carrier `Order.Ideal.soleckiOmega` of clopen subsets of `ℕ → Bool` of measure $2^{-1}$ is
countable. -/
instance instCountableSoleckiOmega : Countable soleckiOmega := by
  have : Countable (TopologicalSpace.Clopens (ℕ → Bool)) :=
    (TopologicalSpace.Clopens.countable_iff_secondCountable (X := ℕ → Bool)).mpr inferInstance
  exact Injective.countable (f := fun A : soleckiOmega ↦ (⟨A.val, A.property.1⟩ :
    TopologicalSpace.Clopens (ℕ → Bool))) fun _ _ h ↦ Subtype.ext (congrArg SetLike.coe h)

/-- The carrier `Order.Ideal.soleckiOmega` is infinite. -/
instance instInfiniteSoleckiOmega : Infinite soleckiOmega := by
  let halfSet : ∀ M : ℕ, Finset (Fin (M + 1) → Bool) :=
    fun M ↦ Finset.univ.filter fun u ↦ u (Fin.last M) = true
  have hcard : ∀ M : ℕ, (halfSet M).card = 2 ^ M := fun M ↦ by
    let invLast : (Fin (M + 1) → Bool) ≃ (Fin (M + 1) → Bool) :=
      { toFun := fun u ↦ Function.update u (Fin.last M) (!u (Fin.last M))
        invFun := fun u ↦ Function.update u (Fin.last M) (!u (Fin.last M))
        left_inv := fun _ ↦ by simp
        right_inv := fun _ ↦ by simp }
    have hcompl : (halfSet M)ᶜ = (halfSet M).map invLast.toEmbedding := by
      ext u
      simp [halfSet, invLast, Finset.mem_map_equiv]
    have hsum := Finset.card_add_card_compl (halfSet M)
    rw [hcompl, Finset.card_map, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      pow_succ] at hsum
    omega
  refine Infinite.of_injective (fun M : ℕ ↦ mkSoleckiOmega (halfSet M) (hcard M)) fun m n hmn ↦ ?_
  by_contra hne
  have hset : finPrefixCylUnion (halfSet m) = finPrefixCylUnion (halfSet n) :=
    congrArg Subtype.val hmn
  let x : ℕ → Bool := fun k ↦ decide (k = m)
  have hxm : x ∈ finPrefixCylUnion (halfSet m) := by
    rw [mem_finPrefixCylUnion_iff]; simp [halfSet, cantTrunc, x]
  have hxn : x ∈ finPrefixCylUnion (halfSet n) := hset ▸ hxm
  rw [mem_finPrefixCylUnion_iff] at hxn
  simp [halfSet, cantTrunc, x, Ne.symm hne] at hxn

/-- Basic generator `soleckiGenerator x = {A : soleckiOmega | x ∈ A.1}` of Solecki's ideal
associated to a point `x : ℕ → Bool`. -/
def soleckiGenerator (x : ℕ → Bool) : Set soleckiOmega := {A : soleckiOmega | x ∈ A.val}

/-- Definitional unfolding of `Order.Ideal.soleckiGenerator`. -/
lemma soleckiGenerator_def (x : ℕ → Bool) :
    soleckiGenerator x = {A : soleckiOmega | x ∈ A.val} := by rfl

/-- Membership characterization for `Order.Ideal.soleckiGenerator`. -/
@[simp, grind =]
lemma mem_soleckiGenerator_iff {x : ℕ → Bool} {A : soleckiOmega} :
    A ∈ soleckiGenerator x ↔ x ∈ A.val := Iff.rfl

/-- *Solecki's ideal* $\mathcal{S}$ on `Order.Ideal.soleckiOmega`, generated by the
point-evaluation sets `soleckiGenerator x` ($x \in \mathbb{N} \to \mathrm{Bool}$). -/
def soleckiIdeal : Order.Ideal (Set soleckiOmega) where
  toLowerSet :=
    ⟨{S : Set soleckiOmega | ∃ F : Finset (ℕ → Bool), S ⊆ ⋃ x ∈ F, soleckiGenerator x},
      fun _ _ hTS ⟨F, hF⟩ ↦ ⟨F, hTS.trans hF⟩⟩
  nonempty' := ⟨∅, ∅, empty_subset _⟩
  directed' S₁ h₁ S₂ h₂ := by
    classical
    obtain ⟨F₁, h₁⟩ := h₁; obtain ⟨F₂, h₂⟩ := h₂
    exact ⟨S₁ ∪ S₂, ⟨F₁ ∪ F₂, union_subset
      (h₁.trans (biUnion_mono Finset.subset_union_left fun _ _ ↦ Subset.rfl))
      (h₂.trans (biUnion_mono Finset.subset_union_right fun _ _ ↦ Subset.rfl))⟩,
      subset_union_left, subset_union_right⟩

/-- Definitional unfolding of `Order.Ideal.soleckiIdeal`. -/
lemma soleckiIdeal_def :
    (soleckiIdeal : Set (Set soleckiOmega)) =
      {S : Set soleckiOmega | ∃ F : Finset (ℕ → Bool), S ⊆ ⋃ x ∈ F, soleckiGenerator x} := by rfl

/-- Membership characterization for `Order.Ideal.soleckiIdeal`. -/
@[simp, grind =]
lemma mem_soleckiIdeal_iff {S : Set soleckiOmega} :
    S ∈ soleckiIdeal ↔ ∃ F : Finset (ℕ → Bool), S ⊆ ⋃ x ∈ F, soleckiGenerator x := Iff.rfl

/-- Solecki's ideal `Order.Ideal.soleckiIdeal` is free. -/
theorem isFree_soleckiIdeal : soleckiIdeal.IsFree := by
  classical
  rw [isFree_iff_forall_singleton_mem]
  refine ⟨isProper_iff_top_notMem.mpr ?_, fun A ↦ ?_⟩
  · rw [top_eq_univ, mem_soleckiIdeal_iff]
    rintro ⟨F, hF⟩
    let M : ℕ := F.card
    let bad : Finset (Fin (M + 1) → Bool) := F.image (cantTrunc (M + 1))
    have hbad_lt : bad.card < 2 ^ M := lt_of_le_of_lt Finset.card_image_le Nat.lt_two_pow_self
    have hrem : 2 ^ M ≤ (Finset.univ \ bad).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool, pow_succ]
      omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hrem
    obtain ⟨x, hxF, hxA₀⟩ := mem_iUnion₂.mp (hF (mem_univ (mkSoleckiOmega S hScard)))
    exact (Finset.mem_sdiff.mp (hSsub (mem_finPrefixCylUnion_iff.mp hxA₀))).2
      (Finset.mem_image_of_mem _ hxF)
  · have hne : A.val.Nonempty := ne_empty_iff_nonempty.mp fun hem ↦ by
      have hm := A.property.2; rw [hem, measure_empty] at hm
      exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top hm.symm
    obtain ⟨x, hx⟩ := hne
    exact mem_soleckiIdeal_iff.mpr ⟨{x}, singleton_subset_iff.mpr (by simp [hx])⟩

/-- Solecki's ideal `Order.Ideal.soleckiIdeal` is tall. -/
theorem isTall_soleckiIdeal : soleckiIdeal.IsTall := isTall_iff.mpr fun 𝒜 h𝒜 ↦ by
  have : Infinite 𝒜 := h𝒜.to_subtype
  let e : ℕ ↪ 𝒜 := Infinite.natEmbedding 𝒜
  let A : ℕ → soleckiOmega := fun n ↦ (e n).val
  let U : ℕ → Set (ℕ → Bool) := fun m ↦ ⋃ n ≥ m, (A n).val
  have hU_meas : ∀ m, MeasurableSet (U m) := fun m ↦
    MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ (A n).property.1.isOpen.measurableSet
  have hU_anti : Antitone U := fun _ _ hm _ hx ↦
    let ⟨n, hnm, hxn⟩ := mem_iUnion₂.mp hx; mem_iUnion₂.mpr ⟨n, le_trans hm hnm, hxn⟩
  have hU_ge : ∀ m, (2⁻¹ : ℝ≥0∞) ≤ cantorUniformMeasure (U m) := fun m ↦
    (A m).property.2 ▸ measure_mono (subset_iUnion₂_of_subset m le_rfl Subset.rfl)
  have htend := tendsto_measure_iInter_atTop (μ := cantorUniformMeasure)
    (fun m ↦ (hU_meas m).nullMeasurableSet) hU_anti ⟨0, measure_ne_top cantorUniformMeasure _⟩
  have hlim_ge : (2⁻¹ : ℝ≥0∞) ≤ cantorUniformMeasure (⋂ m, U m) := ge_of_tendsto' htend hU_ge
  have hne : (⋂ m, U m).Nonempty := ne_empty_iff_nonempty.mp fun hem ↦ by
    rw [hem, measure_empty] at hlim_ge
    exact (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) (le_antisymm (by norm_num) hlim_ge).symm
  obtain ⟨x₀, hx₀⟩ := hne
  have hidx_inf : {n : ℕ | x₀ ∈ (A n).val}.Infinite := infinite_iff_exists_gt.mpr fun m ↦
    let ⟨n, hnm, hxn⟩ := mem_iUnion₂.mp (mem_iInter.mp hx₀ (m + 1)); ⟨n, hxn, by omega⟩
  have hA_inj : Injective A := fun _ _ h ↦ e.injective (Subtype.ext h)
  exact ⟨𝒜 ∩ soleckiGenerator x₀, mem_soleckiIdeal_iff.mpr ⟨{x₀}, fun _ h ↦ by simp [h.2]⟩,
    (hidx_inf.image hA_inj.injOn).mono (by rintro _ ⟨n, hxn, rfl⟩; exact ⟨(e n).property, hxn⟩),
    inter_subset_left⟩

/-- **Solecki's Non-$P$-Ideal Theorem**: `Order.Ideal.soleckiIdeal` is not a $P$-ideal. -/
theorem not_isPIdeal_soleckiIdeal : ¬ soleckiIdeal.IsPIdeal := by
  classical
  obtain ⟨w, hw⟩ := exists_surjective_nat (List Bool)
  let xseq : ℕ → ℕ → Bool := fun n ↦ PiNat.prependWord (w n) fun _ ↦ false
  let 𝒜 : ℕ → Set soleckiOmega := fun n ↦ soleckiGenerator (xseq n)
  have h𝒜 : ∀ n, 𝒜 n ∈ soleckiIdeal := fun n ↦
    mem_soleckiIdeal_iff.mpr ⟨{xseq n}, fun _ h ↦ mem_iUnion₂.mpr ⟨xseq n, by simp, h⟩⟩
  intro hp
  obtain ⟨ℬ, hℬI, hℬfin⟩ := isPIdeal_iff.mp hp 𝒜 h𝒜
  obtain ⟨F, hFsub⟩ := mem_soleckiIdeal_iff.mp hℬI
  have hF_pow : F.card + 2 ≤ 2 ^ (F.card + 1) := Nat.lt_two_pow_self
  let bad₀ : Finset (Fin (F.card + 2) → Bool) := F.image (cantTrunc (F.card + 2))
  have hbad₀_lt : bad₀.card < (Finset.univ : Finset (Fin (F.card + 2) → Bool)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    have h1 : bad₀.card ≤ F.card := Finset.card_image_le
    have h2 : 2 ^ (F.card + 1) < 2 ^ (F.card + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hne_u₀ : (Finset.univ \ bad₀).Nonempty := Finset.ne_empty_iff_nonempty.mp fun hem ↦ by
    have hcard := Finset.card_sdiff_of_subset (Finset.subset_univ bad₀)
    rw [hem, Finset.card_empty] at hcard; omega
  obtain ⟨u₀, hu₀⟩ := hne_u₀
  have hu₀_not : u₀ ∉ bad₀ := (Finset.mem_sdiff.mp hu₀).2
  obtain ⟨n₀, hn₀⟩ := hw (List.ofFn u₀)
  have hx₀_trunc : cantTrunc (F.card + 2) (xseq n₀) = u₀ := funext fun i ↦ by
    change PiNat.prependWord (w n₀) (fun _ ↦ false) i.val = u₀ i
    rw [hn₀, PiNat.prependWord_apply_of_lt (by rw [List.length_ofFn]; exact i.isLt),
      List.getElem_ofFn]
  let z : ℕ → ℕ → Bool := fun k ↦ PiNat.flipAt (F.card + 2 + k) (xseq n₀)
  let v : ∀ k : ℕ, Fin (F.card + 2 + k + 1) → Bool :=
    fun k ↦ cantTrunc (F.card + 2 + k + 1) (xseq n₀)
  let v' : ∀ k : ℕ, Fin (F.card + 2 + k + 1) → Bool :=
    fun k ↦ cantTrunc (F.card + 2 + k + 1) (z k)
  let bad : ∀ k : ℕ, Finset (Fin (F.card + 2 + k + 1) → Bool) :=
    fun k ↦ F.image (cantTrunc (F.card + 2 + k + 1))
  let forbid : ∀ k : ℕ, Finset (Fin (F.card + 2 + k + 1) → Bool) :=
    fun k ↦ insert (v k) (insert (v' k) (bad k))
  have hv_not_bad : ∀ k, v k ∉ bad k := fun k hmem ↦ by
    obtain ⟨y, hyF, hy⟩ := Finset.mem_image.mp hmem
    exact hu₀_not (Finset.mem_image.mpr ⟨y, hyF,
      hx₀_trunc ▸ funext fun i ↦ congrFun hy ⟨i.val, by have := i.isLt; omega⟩⟩)
  have hv'_not_bad : ∀ k, v' k ∉ bad k := fun k hmem ↦ by
    obtain ⟨y, hyF, hy⟩ := Finset.mem_image.mp hmem
    refine hu₀_not (Finset.mem_image.mpr ⟨y, hyF, hx₀_trunc ▸ funext fun i ↦ ?_⟩)
    have hi_ne : i.val ≠ F.card + 2 + k := by have := i.isLt; omega
    simpa [v', z, cantTrunc, PiNat.coe_flipAt, TauCeti.bitFlip_apply_of_ne hi_ne] using
      congrFun hy ⟨i.val, by have := i.isLt; omega⟩
  have hv_ne_v' : ∀ k, v k ≠ v' k := fun k heq ↦ by
    have hlast := congrFun heq (Fin.last (F.card + 2 + k))
    simp [v, v', z, cantTrunc] at hlast
  choose T hTsub hTcard using fun k : ℕ ↦
    show ∃ T : Finset (Fin (F.card + 2 + k + 1) → Bool),
        T ⊆ Finset.univ \ forbid k ∧ T.card = 2 ^ (F.card + 2 + k) - 1 from
      Finset.exists_subset_card_eq (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_succ]
        have hc1 : (forbid k).card ≤ (bad k).card + 2 :=
          le_trans (Finset.card_insert_le (v k) _)
            (Nat.add_le_add_right (Finset.card_insert_le (v' k) (bad k)) 1)
        have hc2 : (bad k).card ≤ F.card := Finset.card_image_le
        have hc3 : 2 ^ (F.card + 1) ≤ 2 ^ (F.card + 2 + k) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega)
  let S : ∀ k : ℕ, Finset (Fin (F.card + 2 + k + 1) → Bool) := fun k ↦ insert (v k) (T k)
  have hScard : ∀ k, (S k).card = 2 ^ (F.card + 2 + k) := fun k ↦ by
    have hv_not : v k ∉ T k := fun hm ↦
      (Finset.mem_sdiff.mp (hTsub k hm)).2 (Finset.mem_insert_self _ _)
    rw [Finset.card_insert_of_notMem hv_not, hTcard k]
    have : 1 ≤ 2 ^ (F.card + 2 + k) := Nat.one_le_two_pow; omega
  let D : ℕ → soleckiOmega := fun k ↦ mkSoleckiOmega (S k) (hScard k)
  have hD_diff : ∀ k, D k ∈ 𝒜 n₀ \ ℬ := fun k ↦ ⟨mem_finPrefixCylUnion_iff.mpr
      (Finset.mem_insert_self _ _), fun hmemℬ ↦ by
    obtain ⟨y, hyF, hyDk⟩ := mem_iUnion₂.mp (hFsub hmemℬ)
    rcases Finset.mem_insert.mp (mem_finPrefixCylUnion_iff.mp hyDk) with heq | hyT
    · exact hv_not_bad k (heq ▸ Finset.mem_image_of_mem _ hyF)
    · exact (Finset.mem_sdiff.mp (hTsub k hyT)).2
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hyF)))⟩
  have hzk_not : ∀ k, z k ∉ (D k).val := fun k hz ↦ by
    rcases Finset.mem_insert.mp (mem_finPrefixCylUnion_iff.mp hz) with heq | hzT
    · exact hv_ne_v' k heq.symm
    · exact (Finset.mem_sdiff.mp (hTsub k hzT)).2
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hzk_mem : ∀ {j k : ℕ}, j < k → z k ∈ (D j).val := fun {j k} hjk ↦ by
    refine mem_finPrefixCylUnion_iff.mpr ?_
    have heq : cantTrunc (F.card + 2 + j + 1) (z k) = v j := funext fun i ↦ by
      have hi_ne : i.val ≠ F.card + 2 + k := by have := i.isLt; omega
      simp [cantTrunc, v, z, PiNat.coe_flipAt, TauCeti.bitFlip_apply_of_ne hi_ne]
    exact heq ▸ Finset.mem_insert_self _ _
  have hD_inj : Injective D := fun j k hjk ↦ by
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact False.elim (hzk_not k (hjk ▸ hzk_mem hlt))
    · rfl
    · exact False.elim (hzk_not j (hjk.symm ▸ hzk_mem hgt))
  exact (infinite_range_of_injective hD_inj)
    ((hℬfin n₀).subset (by rintro _ ⟨k, rfl⟩; exact hD_diff k))

/-- Negative witness: `Order.Ideal.soleckiIdeal` is not countably generated. -/
theorem not_isCountablyGenerated_soleckiIdeal : ¬ soleckiIdeal.IsCountablyGenerated :=
  not_isCountablyGenerated_of_isFree_of_isTall isFree_soleckiIdeal isTall_soleckiIdeal

end Order.Ideal
