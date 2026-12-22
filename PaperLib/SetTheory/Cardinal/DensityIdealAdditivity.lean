module

public import PaperLib.Order.Filter.ClassicalIdeals
public import PaperLib.SetTheory.Cardinal.NullAdditivity
public import PaperLib.SetTheory.Cardinal.SlalomLocalization

import PaperLib.Probability.Exchangeability.AsymptoticDensity
import PaperLib.Topology.SelectionPrinciples.BaireCardinals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing

/-!
# Bartoszyński–Hrušák Localization Identifications for Summable and Density Ideals

This module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) that the pseudo-union additivity numbers `Order.Ideal.addStar` of the harmonic
summable ideal $\mathcal{I}_{1/n}$ (`Order.Ideal.harmonicSummableIdeal`) and the asymptotic
density-zero ideal $\mathcal{I}_d$ (`Order.Ideal.asymptoticDensityIdeal`) both coincide with
Bartoszyński's localization cardinal `PaperLib.Cardinal.localizationNumber h` ($\mathfrak{loc}(h)$)
for every unbounded growth bound $h : \mathbb{N} \to \mathbb{N}$ with $h(n) \to \infty$:

1. **Harmonic summable ideal**:
   - `PaperLib.Order.Ideal.localizationNumber_le_addStar_harmonicSummableIdeal`:
     $\mathfrak{loc}(2^n) \le \mathrm{add}^*(\mathcal{I}_{1/n})$ via tail partitioning and
     countable-codomain slalom localization on $\mathrm{Finset}(\mathbb{N})$.
   - `PaperLib.Order.Ideal.addStar_harmonicSummableIdeal_le_localizationNumber`:
     $\mathrm{add}^*(\mathcal{I}_{1/n}) \le \mathfrak{loc}(2^{n+1})$ via pairwise disjoint paired
     dyadic harmonic blocks.
   - `PaperLib.Order.Ideal.addStar_harmonicSummableIdeal_eq_localizationNumber`:
     $\mathrm{add}^*(\mathcal{I}_{1/n}) = \mathfrak{loc}(h)$ for every $h(n) \to \infty$.
2. **Asymptotic density-zero ideal**:
   - `PaperLib.Order.Ideal.localizationNumber_le_addStar_asymptoticDensityIdeal`:
     $\mathfrak{loc}(n + 1) \le \mathrm{add}^*(\mathcal{I}_d)$ via dyadic block density
     characterization and $(n+1)$-slalom localization on finite blocks.
   - `PaperLib.Order.Ideal.addStar_asymptoticDensityIdeal_le_localizationNumber`:
     $\mathrm{add}^*(\mathcal{I}_d) \le \mathfrak{loc}(2^{n+1})$ via $\mathrm{add}^*(\mathcal{I}_d)
     \le \mathfrak{b}$ and independent bit-block events inside dyadic intervals.
   - `PaperLib.Order.Ideal.addStar_asymptoticDensityIdeal_eq_localizationNumber`:
     $\mathrm{add}^*(\mathcal{I}_d) = \mathfrak{loc}(h)$ for every $h(n) \to \infty$.

## Main results

- `PaperLib.Order.Ideal.localizationNumber_le_addStar_harmonicSummableIdeal`
- `PaperLib.Order.Ideal.addStar_harmonicSummableIdeal_le_localizationNumber`
- `PaperLib.Order.Ideal.addStar_harmonicSummableIdeal_eq_localizationNumber`
- `PaperLib.Order.Ideal.localizationNumber_le_addStar_asymptoticDensityIdeal`
- `PaperLib.Order.Ideal.addStar_asymptoticDensityIdeal_le_localizationNumber`
- `PaperLib.Order.Ideal.addStar_asymptoticDensityIdeal_eq_localizationNumber`

## References

- Tomek Bartoszyński, *Additivity of measure implies additivity of category*, Trans. Amer. Math.
  Soc. **281** (1984), no. 1, 209--213.
- Tomek Bartoszyński and Haim Judah, *Set Theory: On the Structure of the Real Line*, A K Peters,
  1995, Theorem 2.1.9.
- Michael Hrušák, *Combinatorics of filters and ideals*, Contemp. Math. **533**, Amer. Math. Soc.,
  2011, p. 38.
* Rafał Filipów, Adam Kwela, *Spaces not distinguishing ideal pointwise and $\sigma$-uniform
  convergence*, arXiv:2308.09557 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set ProbabilityTheory _root_.Order.Ideal
open scoped Cardinal Topology

namespace PaperLib.Order.Ideal

/-! ### 1. Shared Combinatorial and Analytic Helpers -/

private lemma coe_le_addStar_of_forall_lt {α : Type} {I : Order.Ideal (Set α)}
    {κ₀ : Cardinal.{0}} (h : ∀ μ : Cardinal.{0}, μ < κ₀ → (μ : WithTop Cardinal.{0}) < addStar I) :
    (κ₀ : WithTop Cardinal.{0}) ≤ addStar I := by
  by_contra! hlt
  cases hval : addStar I with
  | top => rw [hval] at hlt; exact not_top_lt hlt
  | coe μ =>
    rw [hval, WithTop.coe_lt_coe] at hlt
    have hlt' := h μ hlt
    rw [hval] at hlt'
    exact lt_irrefl _ hlt'

private lemma exists_bracket_of_strictMono {k : ℕ → ℕ} (hk : StrictMono k) {N m : ℕ}
    (hm : k N ≤ m) : ∃ n : ℕ, N ≤ n ∧ k n ≤ m ∧ m < k (n + 1) := by
  let s : Finset ℕ := (Finset.range (m + 1)).filter (fun j ↦ k j ≤ m)
  have hNmem : N ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hk.id_le N).trans hm)), hm⟩
  let n : ℕ := s.max' ⟨N, hNmem⟩
  have hnmem : n ∈ s := Finset.max'_mem s ⟨N, hNmem⟩
  have hNn : N ≤ n := Finset.le_max' s N hNmem
  have hkn : k n ≤ m := (Finset.mem_filter.mp hnmem).2
  have hlt : m < k (n + 1) := by
    by_contra! hle
    have hmem' : n + 1 ∈ s := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hk.id_le (n + 1)).trans hle)), hle⟩
    have := Finset.le_max' s (n + 1) hmem'
    omega
  exact ⟨n, hNn, hkn, hlt⟩

private lemma tendsto_two_pow_atTop : Tendsto (fun n : ℕ ↦ 2 ^ n) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hn ↦ hn.trans (Nat.lt_two_pow_self).le⟩

private lemma tendsto_two_pow_succ_atTop : Tendsto (fun n : ℕ ↦ 2 ^ (n + 1)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦
    hn.trans (Nat.le_succ n |>.trans (Nat.lt_two_pow_self).le)⟩

private lemma tendsto_nat_succ_atTop : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hn ↦ by omega⟩

private lemma sum_Ico_half_pow_le (N M : ℕ) :
    ∑ n ∈ Finset.Ico N M, (1 / 2 : ℝ) ^ n ≤ 2 * (1 / 2 : ℝ) ^ N := by
  by_cases hNM : N ≤ M
  · have hsum : ∑ n ∈ Finset.Ico N M, (1 / 2 : ℝ) ^ n =
        (1 / 2 : ℝ) ^ N * ∑ j ∈ Finset.range (M - N), (1 / 2 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ ↦ n - N) ?_ ?_ ?_ ?_
      · intro n hn
        rw [Finset.mem_Ico] at hn
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab
        rw [Finset.mem_Ico] at ha hb
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨N + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        rw [Finset.mem_Ico] at hn
        rw [← pow_add, show N + (n - N) = n by omega]
    rw [hsum, mul_comm (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (summable_geometric_two.sum_le_tsum (Finset.range (M - N))
      fun _ _ ↦ by positivity).trans_eq tsum_geometric_two
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity

private lemma one_sub_pow_mul_one_add_le_one {p : ℝ} (hp1 : p ≤ 1) (r : ℕ) :
    (1 - p) ^ r * (1 + (r : ℝ) * p) ≤ 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hnonneg : 0 ≤ (1 - p) ^ r := pow_nonneg (by linarith) r
    have hstep : (1 - p) * (1 + ((r + 1 : ℕ) : ℝ) * p) ≤ 1 + (r : ℝ) * p := by
      push_cast
      nlinarith [sq_nonneg p]
    calc
      (1 - p) ^ (r + 1) * (1 + ((r + 1 : ℕ) : ℝ) * p)
        = (1 - p) ^ r * ((1 - p) * (1 + ((r + 1 : ℕ) : ℝ) * p)) := by ring
      _ ≤ (1 - p) ^ r * (1 + (r : ℝ) * p) :=
          mul_le_mul_of_nonneg_left hstep hnonneg
      _ ≤ 1 := ih

private noncomputable def harmonicWeight (m : ℕ) : ℝ := (1 : ℝ) / ((m : ℝ) + 1)

private lemma harmonicWeight_nonneg (m : ℕ) : 0 ≤ harmonicWeight m := by
  unfold harmonicWeight; positivity

private lemma exists_tail_harmonic_sum_le {A : Set ℕ} (hA : A ∈ harmonicSummableIdeal)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s : Finset ℕ, (∀ m ∈ s, m ∈ A ∧ N ≤ m) → ∑ m ∈ s, harmonicWeight m ≤ ε := by
  have hsumm : Summable fun m : ℕ ↦ A.indicator harmonicWeight m :=
    mem_harmonicSummableIdeal_iff.mp hA
  have hnonneg : ∀ m : ℕ, 0 ≤ A.indicator harmonicWeight m :=
    fun m ↦ Set.indicator_nonneg (fun _ _ ↦ harmonicWeight_nonneg _) m
  have htend := (hasSum_iff_tendsto_nat_of_nonneg hnonneg _).mp hsumm.hasSum
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨N, fun s hs ↦ ?_⟩
  have hdist : dist (∑ m ∈ Finset.range N, A.indicator harmonicWeight m)
      (∑' m, A.indicator harmonicWeight m) < ε := hN N le_rfl
  rw [Real.dist_eq, abs_lt] at hdist
  have hdisj : Disjoint (Finset.range N) s := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    have := (hs m hm2).2
    have := Finset.mem_range.mp hm1
    omega
  have hsum_le : (∑ m ∈ Finset.range N, A.indicator harmonicWeight m) +
      (∑ m ∈ s, A.indicator harmonicWeight m) ≤ ∑' m, A.indicator harmonicWeight m := by
    rw [← Finset.sum_union hdisj]
    exact hsumm.sum_le_tsum (Finset.range N ∪ s) fun m _ ↦ hnonneg m
  have hseq : ∑ m ∈ s, harmonicWeight m = ∑ m ∈ s, A.indicator harmonicWeight m :=
    Finset.sum_congr rfl fun m hm ↦ (Set.indicator_of_mem (hs m hm).1 _).symm
  rw [hseq]
  linarith

/-! ### 2. Harmonic Summable Ideal Localization -/

/-- Lower bound $\mathfrak{loc}(2^n) \le \mathrm{add}^*(\mathcal{I}_{1/n})$ via tail partitioning
and countable-codomain slalom localization on $\mathrm{Finset}(\mathbb{N})$. -/
theorem localizationNumber_le_addStar_harmonicSummableIdeal :
    (Cardinal.localizationNumber (fun n : ℕ ↦ 2 ^ n) : WithTop Cardinal.{0}) ≤
      addStar harmonicSummableIdeal := by
  classical
  refine coe_le_addStar_of_forall_lt fun μ hμ ↦ lt_addStar_iff.mpr fun 𝒜 h𝒜I h𝒜card ↦ ?_
  have hexk : ∀ A : Set ℕ, A ∈ harmonicSummableIdeal →
      ∃ k : ℕ → ℕ, StrictMono k ∧ k 0 = 0 ∧
        ∀ n : ℕ, 1 ≤ n → ∀ s : Finset ℕ, (∀ m ∈ s, m ∈ A ∧ k n ≤ m) →
          ∑ m ∈ s, harmonicWeight m ≤ (1 / 2 : ℝ) ^ (2 * n + 1) := by
    intro A hA
    have hthr : ∀ n : ℕ, ∃ N : ℕ, ∀ s : Finset ℕ, (∀ m ∈ s, m ∈ A ∧ N ≤ m) →
        ∑ m ∈ s, harmonicWeight m ≤ (1 / 2 : ℝ) ^ (2 * n + 1) :=
      fun n ↦ exists_tail_harmonic_sum_le hA (by positivity)
    choose t ht using hthr
    let k : ℕ → ℕ := Nat.rec 0 (fun n prev ↦ max (prev + 1) (t (n + 1)))
    have hk_mono : StrictMono k :=
      strictMono_nat_of_lt_succ fun n ↦ lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    refine ⟨k, hk_mono, rfl, fun n hn s hs ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact ht (j + 1) s fun m hm ↦ ⟨(hs m hm).1, (le_max_right _ _).trans (hs m hm).2⟩
  let kOf (A : Set ℕ) : ℕ → ℕ :=
    if hA : A ∈ harmonicSummableIdeal then (hexk A hA).choose else id
  let F (A : Set ℕ) (n : ℕ) : Finset ℕ :=
    (Finset.Ico (kOf A n) (kOf A (n + 1))).filter (· ∈ A)
  let 𝒢 : Set (ℕ → Finset ℕ) := F '' 𝒜
  have h𝒢card : #𝒢 < Cardinal.lift.{0} (Cardinal.localizationNumber (fun n : ℕ ↦ 2 ^ n)) := by
    rw [Cardinal.lift_id]
    exact (Cardinal.mk_image_le.trans h𝒜card).trans_lt hμ
  obtain ⟨S, hS_slalom, hS_loc⟩ :=
    SetTheory.isSlalomLocalized_iff.mp (Cardinal.isSlalomLocalized_of_countable h𝒢card)
  let S' (n : ℕ) : Finset (Finset ℕ) :=
    if n = 0 then ∅
    else (S n).filter (fun G ↦ ∑ m ∈ G, harmonicWeight m ≤ (1 / 2 : ℝ) ^ (2 * n + 1))
  let B : Set ℕ := ⋃ n : ℕ, ⋃ G ∈ S' n, (G : Set ℕ)
  have hBmem : B ∈ harmonicSummableIdeal := by
    rw [mem_harmonicSummableIdeal_iff]
    refine summable_of_sum_le (c := 2)
      (fun m ↦ Set.indicator_nonneg (fun _ _ ↦ harmonicWeight_nonneg _) m) fun s ↦ ?_
    let idx (m : ℕ) : ℕ := if hm : m ∈ B then (Set.mem_iUnion.mp hm).choose else 0
    let N : ℕ := s.sup idx + 1
    have hpoint : ∀ m ∈ s, B.indicator harmonicWeight m ≤
        ∑ n ∈ Finset.range N, ∑ G ∈ S' n, (G : Set ℕ).indicator harmonicWeight m := by
      intro m hms
      by_cases hmB : m ∈ B
      · have hidx_lt : idx m < N := Nat.lt_succ_of_le (Finset.le_sup (f := idx) hms)
        have hmem_idx : m ∈ ⋃ G ∈ S' (idx m), (G : Set ℕ) := by
          have := (Set.mem_iUnion.mp hmB).choose_spec
          simpa only [idx, hmB, ↓reduceDIte] using this
        obtain ⟨G₀, hG₀S, hmG₀⟩ := Set.mem_iUnion₂.mp hmem_idx
        rw [Set.indicator_of_mem hmB]
        refine le_trans ?_ (Finset.single_le_sum
          (fun n _ ↦ Finset.sum_nonneg fun G _ ↦
            Set.indicator_nonneg (fun _ _ ↦ harmonicWeight_nonneg _) m)
          (Finset.mem_range.mpr hidx_lt))
        refine le_trans ?_ (Finset.single_le_sum
          (fun G _ ↦ Set.indicator_nonneg (fun _ _ ↦ harmonicWeight_nonneg _) m) hG₀S)
        rw [Set.indicator_of_mem hmG₀]
      · rw [Set.indicator_of_notMem hmB]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Set.indicator_nonneg (fun _ _ ↦ harmonicWeight_nonneg _) m
    calc
      (∑ m ∈ s, B.indicator harmonicWeight m)
        ≤ ∑ m ∈ s, ∑ n ∈ Finset.range N, ∑ G ∈ S' n, (G : Set ℕ).indicator harmonicWeight m :=
          Finset.sum_le_sum hpoint
      _ = ∑ n ∈ Finset.range N, ∑ m ∈ s, ∑ G ∈ S' n, (G : Set ℕ).indicator harmonicWeight m :=
          Finset.sum_comm
      _ = ∑ n ∈ Finset.range N, ∑ G ∈ S' n, ∑ m ∈ s, (G : Set ℕ).indicator harmonicWeight m := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ ≤ ∑ n ∈ Finset.range N, ∑ G ∈ S' n, ∑ m ∈ G, harmonicWeight m := by
          refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun G _ ↦ ?_
          have heq : ∑ m ∈ s, (G : Set ℕ).indicator harmonicWeight m =
              ∑ m ∈ s ∩ G, harmonicWeight m := by
            simp only [Set.indicator_apply, Finset.mem_coe, ← Finset.sum_filter,
              Finset.filter_mem_eq_inter]
          rw [heq]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun _ _ _ ↦ harmonicWeight_nonneg _
      _ ≤ ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          by_cases hn0 : n = 0
          · subst hn0; simp [S']
          · have hbound : ∑ G ∈ S' n, ∑ m ∈ G, harmonicWeight m ≤
                ∑ _G ∈ S' n, (1 / 2 : ℝ) ^ (2 * n + 1) := by
              refine Finset.sum_le_sum fun G hG ↦ ?_
              have hG' : G ∈ (S n).filter
                  (fun G ↦ ∑ m ∈ G, harmonicWeight m ≤ (1 / 2 : ℝ) ^ (2 * n + 1)) := by
                simpa only [S', hn0, ↓reduceIte] using hG
              exact (Finset.mem_filter.mp hG').2
            have hcard : (S' n).card ≤ 2 ^ n := by
              have hsub : S' n ⊆ S n := by
                simp only [S', hn0, ↓reduceIte]; exact Finset.filter_subset _ _
              exact (Finset.card_le_card hsub).trans (SetTheory.isSlalom_iff.mp hS_slalom n)
            calc
              ∑ G ∈ S' n, ∑ m ∈ G, harmonicWeight m
                ≤ ((S' n).card : ℝ) * (1 / 2 : ℝ) ^ (2 * n + 1) := by
                  simpa [Finset.sum_const, nsmul_eq_mul] using hbound
              _ ≤ ((2 ^ n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * n + 1) :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
              _ = (1 / 2 : ℝ) ^ (n + 1) := by
                  push_cast
                  have hsplit : (1 / 2 : ℝ) ^ (2 * n + 1) =
                      (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n + 1) := by
                    rw [← pow_add, show n + (n + 1) = 2 * n + 1 by omega]
                  rw [hsplit, ← mul_assoc, ← mul_pow]
                  norm_num
              _ ≤ (1 / 2 : ℝ) ^ n := by
                  rw [pow_succ]; linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) n]
      _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n :=
          summable_geometric_two.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
      _ = 2 := tsum_geometric_two
  refine ⟨B, hBmem, fun A hA𝒜 ↦ ?_⟩
  have hAI : A ∈ harmonicSummableIdeal := h𝒜I hA𝒜
  have hk_spec := (hexk A hAI).choose_spec
  have hk_eq : kOf A = (hexk A hAI).choose := by simp only [kOf, hAI, ↓reduceDIte]
  have hlocA : ∀ᶠ n in atTop, F A n ∈ S n :=
    SetTheory.isLocalizedBy_iff.mp hS_loc (F A) ⟨A, hA𝒜, rfl⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hlocA
  let N : ℕ := max N₁ 1
  have hsub : A \ B ⊆ Set.Iio (kOf A N) := by
    intro m ⟨hmA, hmB⟩
    rw [Set.mem_Iio]
    by_contra! hge
    have hk_mono : StrictMono (kOf A) := hk_eq ▸ hk_spec.1
    obtain ⟨n, hNn, hkn_le, hlt⟩ := exists_bracket_of_strictMono hk_mono hge
    have hn1 : 1 ≤ n := (le_max_right N₁ 1).trans hNn
    have hnS : F A n ∈ S n := hN₁ n ((le_max_left N₁ 1).trans hNn)
    have hFsum : ∑ x ∈ F A n, harmonicWeight x ≤ (1 / 2 : ℝ) ^ (2 * n + 1) := by
      refine (hk_eq ▸ hk_spec.2.2) n hn1 (F A n) fun x hx ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Ico] at hx
      exact ⟨hx.2, hx.1.1⟩
    have hnS' : F A n ∈ S' n := by
      simp only [S', show n ≠ 0 by omega, ↓reduceIte, Finset.mem_filter]
      exact ⟨hnS, hFsum⟩
    have hmF : m ∈ F A n := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hkn_le, hlt⟩, hmA⟩
    exact hmB (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr ⟨F A n, hnS', hmF⟩⟩)
  exact (Set.finite_lt_nat (kOf A N)).subset hsub

private def pairedHarmonicBlock (n m : ℕ) : Finset ℕ :=
  Finset.Ico (2 ^ (Nat.pair n m + 1)) (2 ^ (Nat.pair n m + 1) + 2 ^ (Nat.pair n m - n + 1))

private lemma pairedHarmonicBlock_subset_dyadic (n m : ℕ) :
    pairedHarmonicBlock n m ⊆ Finset.Ico (2 ^ (Nat.pair n m + 1)) (2 ^ (Nat.pair n m + 2)) := by
  intro k hk
  rw [pairedHarmonicBlock, Finset.mem_Ico] at hk
  rw [Finset.mem_Ico]
  refine ⟨hk.1, ?_⟩
  have hle : 2 ^ (Nat.pair n m - n + 1) ≤ 2 ^ (Nat.pair n m + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpow : 2 ^ (Nat.pair n m + 2) = 2 ^ (Nat.pair n m + 1) + 2 ^ (Nat.pair n m + 1) := by
    rw [show Nat.pair n m + 2 = (Nat.pair n m + 1) + 1 by omega, pow_succ]; omega
  omega

private lemma disjoint_pairedHarmonicBlock {n₁ m₁ n₂ m₂ : ℕ}
    (hne : (n₁, m₁) ≠ (n₂, m₂)) :
    Disjoint (pairedHarmonicBlock n₁ m₁) (pairedHarmonicBlock n₂ m₂) := by
  have hpne : Nat.pair n₁ m₁ ≠ Nat.pair n₂ m₂ := by
    intro heq
    have hu := congrArg Nat.unpair heq
    rw [Nat.unpair_pair, Nat.unpair_pair] at hu
    exact hne hu
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  have h1 := Finset.mem_Ico.mp (pairedHarmonicBlock_subset_dyadic n₁ m₁ hk₁)
  have h2 := Finset.mem_Ico.mp (pairedHarmonicBlock_subset_dyadic n₂ m₂ hk₂)
  rcases lt_or_gt_of_ne hpne with hlt | hgt
  · have : 2 ^ (Nat.pair n₁ m₁ + 2) ≤ 2 ^ (Nat.pair n₂ m₂ + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have : 2 ^ (Nat.pair n₂ m₂ + 2) ≤ 2 ^ (Nat.pair n₁ m₁ + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega

private lemma sum_pairedHarmonicBlock_le (n m : ℕ) :
    ∑ k ∈ pairedHarmonicBlock n m, harmonicWeight k ≤ (1 / 2 : ℝ) ^ n := by
  have hnp : n ≤ Nat.pair n m := Nat.left_le_pair n m
  calc
    ∑ k ∈ pairedHarmonicBlock n m, harmonicWeight k
      ≤ ∑ _k ∈ pairedHarmonicBlock n m, (1 : ℝ) / ((2 ^ (Nat.pair n m + 1) : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hle : 2 ^ (Nat.pair n m + 1) ≤ k := (Finset.mem_Ico.mp hk).1
        have hpos : (0 : ℝ) < ((2 ^ (Nat.pair n m + 1) : ℕ) : ℝ) := by positivity
        exact one_div_le_one_div_of_le hpos (by exact_mod_cast hle.trans k.le_succ)
    _ = ((2 ^ (Nat.pair n m - n + 1) : ℕ) : ℝ) / ((2 ^ (Nat.pair n m + 1) : ℕ) : ℝ) := by
        simp [pairedHarmonicBlock, div_eq_mul_inv]
    _ = (1 / 2 : ℝ) ^ n := by
        push_cast
        have hpow : (2 : ℝ) ^ (Nat.pair n m + 1) =
            (2 : ℝ) ^ (Nat.pair n m - n + 1) * (2 : ℝ) ^ n := by
          rw [← pow_add, show Nat.pair n m - n + 1 + n = Nat.pair n m + 1 by omega]
        rw [hpow]
        field_simp
        rw [← mul_pow]
        norm_num

private lemma le_sum_pairedHarmonicBlock (n m : ℕ) :
    (1 / 2 : ℝ) ^ (n + 1) ≤ ∑ k ∈ pairedHarmonicBlock n m, harmonicWeight k := by
  have hnp : n ≤ Nat.pair n m := Nat.left_le_pair n m
  calc
    (1 / 2 : ℝ) ^ (n + 1)
      = ((2 ^ (Nat.pair n m - n + 1) : ℕ) : ℝ) / ((2 ^ (Nat.pair n m + 2) : ℕ) : ℝ) := by
        push_cast
        have hpow : (2 : ℝ) ^ (Nat.pair n m + 2) =
            (2 : ℝ) ^ (Nat.pair n m - n + 1) * (2 : ℝ) ^ (n + 1) := by
          rw [← pow_add, show Nat.pair n m - n + 1 + (n + 1) = Nat.pair n m + 2 by omega]
        rw [hpow]
        field_simp
        rw [← mul_pow]
        norm_num
    _ = ∑ _k ∈ pairedHarmonicBlock n m, (1 : ℝ) / ((2 ^ (Nat.pair n m + 2) : ℕ) : ℝ) := by
        simp [pairedHarmonicBlock, div_eq_mul_inv]
    _ ≤ ∑ k ∈ pairedHarmonicBlock n m, harmonicWeight k := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hlt : k < 2 ^ (Nat.pair n m + 2) :=
          (Finset.mem_Ico.mp (pairedHarmonicBlock_subset_dyadic n m hk)).2
        have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        exact one_div_le_one_div_of_le hpos (by exact_mod_cast hlt)

private lemma pairedBlockUnion_mem_harmonicSummableIdeal (f : ℕ → ℕ) :
    (⋃ n : ℕ, (pairedHarmonicBlock n (f n) : Set ℕ)) ∈ harmonicSummableIdeal := by
  let A : Set ℕ := ⋃ n : ℕ, (pairedHarmonicBlock n (f n) : Set ℕ)
  rw [mem_harmonicSummableIdeal_iff]
  refine summable_of_sum_le (c := 2)
    (fun k ↦ Set.indicator_nonneg (fun _ _ ↦ harmonicWeight_nonneg _) k) fun s ↦ ?_
  let N : ℕ := s.sup id + 1
  have hpoint : ∀ k ∈ s, A.indicator harmonicWeight k ≤
      ∑ n ∈ Finset.range N, (pairedHarmonicBlock n (f n) : Set ℕ).indicator harmonicWeight k := by
    intro k hks
    by_cases hkA : k ∈ A
    · obtain ⟨n₀, hkn₀⟩ := Set.mem_iUnion.mp hkA
      have hn₀_lt : n₀ < N := by
        have hpow : 2 ^ (Nat.pair n₀ (f n₀) + 1) ≤ k := (Finset.mem_Ico.mp hkn₀).1
        have hnp : n₀ ≤ Nat.pair n₀ (f n₀) := Nat.left_le_pair n₀ (f n₀)
        have hlt1 : n₀ < 2 ^ (Nat.pair n₀ (f n₀) + 1) :=
          Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
        have hk_le : k ≤ s.sup id := Finset.le_sup (f := id) hks
        omega
      rw [Set.indicator_of_mem hkA]
      refine le_trans ?_ (Finset.single_le_sum
        (fun n _ ↦ Set.indicator_nonneg (fun _ _ ↦ harmonicWeight_nonneg _) k)
        (Finset.mem_range.mpr hn₀_lt))
      rw [Set.indicator_of_mem (Finset.mem_coe.mpr hkn₀)]
    · rw [Set.indicator_of_notMem hkA]
      exact Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ harmonicWeight_nonneg _) k
  calc
    (∑ k ∈ s, A.indicator harmonicWeight k)
      ≤ ∑ k ∈ s, ∑ n ∈ Finset.range N,
          (pairedHarmonicBlock n (f n) : Set ℕ).indicator harmonicWeight k :=
        Finset.sum_le_sum hpoint
    _ = ∑ n ∈ Finset.range N, ∑ k ∈ s,
          (pairedHarmonicBlock n (f n) : Set ℕ).indicator harmonicWeight k := Finset.sum_comm
    _ ≤ ∑ n ∈ Finset.range N, ∑ k ∈ pairedHarmonicBlock n (f n), harmonicWeight k := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have heq : ∑ k ∈ s, (pairedHarmonicBlock n (f n) : Set ℕ).indicator harmonicWeight k =
            ∑ k ∈ s ∩ pairedHarmonicBlock n (f n), harmonicWeight k := by
          simp only [Set.indicator_apply, Finset.mem_coe, ← Finset.sum_filter,
            Finset.filter_mem_eq_inter]
        rw [heq]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun _ _ _ ↦ harmonicWeight_nonneg _
    _ ≤ ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n :=
        Finset.sum_le_sum fun n _ ↦ sum_pairedHarmonicBlock_le n (f n)
    _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n :=
        summable_geometric_two.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
    _ = 2 := tsum_geometric_two

/-- Upper bound $\mathrm{add}^*(\mathcal{I}_{1/n}) \le \mathfrak{loc}(2^{n+1})$ via pairwise
disjoint paired dyadic harmonic blocks. -/
theorem addStar_harmonicSummableIdeal_le_localizationNumber :
    addStar harmonicSummableIdeal ≤
      (Cardinal.localizationNumber (fun n : ℕ ↦ 2 ^ (n + 1)) : WithTop Cardinal.{0}) := by
  classical
  by_contra! hlt
  obtain ⟨ℱ, hnot, hcard⟩ :=
    Cardinal.exists_not_isSlalomLocalized_card_eq_localizationNumber (fun n : ℕ ↦ 2 ^ (n + 1))
  let A (f : ℕ → ℕ) : Set ℕ := ⋃ n : ℕ, (pairedHarmonicBlock n (f n) : Set ℕ)
  let 𝒜 : Set (Set ℕ) := A '' ℱ
  have h𝒜I : 𝒜 ⊆ (harmonicSummableIdeal : Set (Set ℕ)) := by
    rintro _ ⟨f, -, rfl⟩; exact pairedBlockUnion_mem_harmonicSummableIdeal f
  have h𝒜card : #𝒜 ≤ Cardinal.localizationNumber (fun n : ℕ ↦ 2 ^ (n + 1)) :=
    Cardinal.mk_image_le.trans hcard.le
  obtain ⟨B, hBI, hBfin⟩ := (lt_addStar_iff.mp hlt) 𝒜 h𝒜I h𝒜card
  obtain ⟨K, hK⟩ := exists_tail_harmonic_sum_le hBI zero_lt_one
  let B' : Set ℕ := B ∩ Set.Ici K
  let P (n : ℕ) : Set ℕ := {m : ℕ | (pairedHarmonicBlock n m : Set ℕ) ⊆ B'}
  have hTcard : ∀ n : ℕ, ∀ T : Finset ℕ, (T : Set ℕ) ⊆ P n → T.card ≤ 2 ^ (n + 1) := by
    intro n T hTP
    have hdisj : (T : Set ℕ).PairwiseDisjoint (pairedHarmonicBlock n) := fun m₁ _ m₂ _ hne ↦
      disjoint_pairedHarmonicBlock (by simp [hne])
    have hsum1 : ∑ k ∈ T.biUnion (pairedHarmonicBlock n), harmonicWeight k ≤ 1 := by
      refine hK _ fun k hk ↦ ?_
      obtain ⟨m, hmT, hkm⟩ := Finset.mem_biUnion.mp hk
      exact hTP hmT hkm
    have hsum2 : (T.card : ℝ) * (1 / 2 : ℝ) ^ (n + 1) ≤
        ∑ k ∈ T.biUnion (pairedHarmonicBlock n), harmonicWeight k := by
      rw [Finset.sum_biUnion hdisj]
      calc
        (T.card : ℝ) * (1 / 2 : ℝ) ^ (n + 1)
          = ∑ _m ∈ T, (1 / 2 : ℝ) ^ (n + 1) := by simp
        _ ≤ ∑ m ∈ T, ∑ k ∈ pairedHarmonicBlock n m, harmonicWeight k :=
            Finset.sum_le_sum fun m _ ↦ le_sum_pairedHarmonicBlock n m
    have hle_real : (T.card : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      have hmul : (T.card : ℝ) * (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := hsum2.trans hsum1
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      have hinv : (1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) = 1 := by
        rw [← mul_pow]; norm_num
      nlinarith
    exact_mod_cast hle_real
  have hPfin : ∀ n : ℕ, (P n).Finite := by
    intro n
    by_contra hinf
    obtain ⟨T, hTP, hTcard'⟩ := Set.Infinite.exists_subset_card_eq hinf (2 ^ (n + 1) + 1)
    have := hTcard n T hTP
    omega
  let S (n : ℕ) : Finset ℕ := (hPfin n).toFinset
  have hS_slalom : SetTheory.IsSlalom (fun n : ℕ ↦ 2 ^ (n + 1)) S :=
    SetTheory.isSlalom_iff.mpr fun n ↦ hTcard n (S n) (by simp [S])
  have hS_loc : SetTheory.IsLocalizedBy ℱ S := by
    refine SetTheory.isLocalizedBy_iff.mpr fun f hf ↦ ?_
    have hfinB : (A f \ B).Finite := hBfin (A f) ⟨f, hf, rfl⟩
    have hfinB' : (A f \ B').Finite := by
      refine (hfinB.union (Set.finite_lt_nat K)).subset fun k ⟨hkA, hkB'⟩ ↦ ?_
      by_cases hkB : k ∈ B
      · right; simp only [B', Set.mem_inter_iff, Set.mem_Ici] at hkB'
        exact lt_of_not_ge fun hge ↦ hkB' ⟨hkB, hge⟩
      · left; exact ⟨hkA, hkB⟩
    let L : ℕ := hfinB'.toFinset.sup id + 1
    refine eventually_atTop.mpr ⟨L, fun n hn ↦ ?_⟩
    rw [Set.Finite.mem_toFinset]
    intro k hk
    by_contra hkB'
    have hkn : n < k := by
      have hpow : 2 ^ (Nat.pair n (f n) + 1) ≤ k := (Finset.mem_Ico.mp hk).1
      have hnp : n ≤ Nat.pair n (f n) := Nat.left_le_pair n (f n)
      exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self) hpow
    have hk_mem : k ∈ hfinB'.toFinset :=
      hfinB'.mem_toFinset.mpr ⟨Set.mem_iUnion.mpr ⟨n, hk⟩, hkB'⟩
    have hk_le : k ≤ hfinB'.toFinset.sup id := Finset.le_sup (f := id) hk_mem
    omega
  exact hnot (SetTheory.isSlalomLocalized_iff.mpr ⟨S, hS_slalom, hS_loc⟩)

/-- **Bartoszyński's Localization Theorem for the Harmonic Summable Ideal**: for every unbounded
growth bound $h : \mathbb{N} \to \mathbb{N}$ with $h(n) \to \infty$,
$\mathrm{add}^*(\mathcal{I}_{1/n}) = \mathfrak{loc}(h)$. -/
theorem addStar_harmonicSummableIdeal_eq_localizationNumber {h : ℕ → ℕ}
    (hh : Filter.Tendsto h .atTop .atTop) :
    addStar harmonicSummableIdeal = (Cardinal.localizationNumber h : WithTop Cardinal.{0}) := by
  have h1 : Cardinal.localizationNumber h = Cardinal.localizationNumber (fun n : ℕ ↦ 2 ^ n) :=
    Cardinal.localizationNumber_eq_of_tendsto_atTop hh tendsto_two_pow_atTop
  have h2 : Cardinal.localizationNumber (fun n : ℕ ↦ 2 ^ (n + 1)) = Cardinal.localizationNumber h :=
    Cardinal.localizationNumber_eq_of_tendsto_atTop tendsto_two_pow_succ_atTop hh
  refine le_antisymm ?_ ?_
  · rw [← h2]; exact addStar_harmonicSummableIdeal_le_localizationNumber
  · rw [h1]; exact localizationNumber_le_addStar_harmonicSummableIdeal

/-! ### 3. Dyadic Block Density Characterization -/

private def dyadicBlock (k : ℕ) : Finset ℕ := Finset.Ico (2 ^ k) (2 ^ (k + 1))

private lemma card_dyadicBlock (k : ℕ) : (dyadicBlock k).card = 2 ^ k := by
  simp only [dyadicBlock, Nat.card_Ico, pow_succ]
  omega

private lemma disjoint_dyadicBlock {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (dyadicBlock k₁) (dyadicBlock k₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [dyadicBlock, Finset.mem_Ico] at hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by omega) hlt
    omega
  · have : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by omega) hgt
    omega

private noncomputable def dyadicDensity (A : Set ℕ) (k : ℕ) : ℝ :=
  (∑ m ∈ dyadicBlock k, A.indicator (1 : ℕ → ℝ) m) / (2 : ℝ) ^ k

private lemma dyadicDensity_nonneg (A : Set ℕ) (k : ℕ) : 0 ≤ dyadicDensity A k := by
  unfold dyadicDensity
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (by positivity)

private lemma dyadicDensity_mono {A B : Set ℕ} (h : A ⊆ B) (k : ℕ) :
    dyadicDensity A k ≤ dyadicDensity B k := by
  unfold dyadicDensity
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ ↦ ?_) (by positivity)
  by_cases hm : m ∈ A
  · simp [hm, h hm]
  · rw [Set.indicator_of_notMem hm]
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) m

private lemma dyadicDensity_eq_zero_of_disjoint {A : Set ℕ} {k : ℕ}
    (h : Disjoint (dyadicBlock k : Set ℕ) A) : dyadicDensity A k = 0 := by
  unfold dyadicDensity
  have hzero : ∑ m ∈ dyadicBlock k, A.indicator (1 : ℕ → ℝ) m = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmA : m ∉ A := Set.disjoint_left.mp h (Finset.mem_coe.mpr hm)
    simp [hmA]
  simp [hzero]

private lemma dyadicDensity_finset_subset {F : Finset ℕ} {k : ℕ} (h : F ⊆ dyadicBlock k) :
    dyadicDensity (F : Set ℕ) k = (F.card : ℝ) / (2 : ℝ) ^ k := by
  classical
  unfold dyadicDensity
  congr 1
  have heq : ∑ m ∈ dyadicBlock k, (F : Set ℕ).indicator (1 : ℕ → ℝ) m =
      ∑ _m ∈ dyadicBlock k ∩ F, (1 : ℝ) := by
    simp only [Set.indicator_apply, Pi.one_apply, Finset.mem_coe, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter]
  rw [heq, Finset.inter_eq_right.mpr h, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma sum_range_two_pow_le (K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (K + 1) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ, pow_succ (2 : ℝ) (K + 1)]
    linarith

private lemma hasAsymptoticDensity_zero_iff_dyadic (A : Set ℕ) :
    HasAsymptoticDensity A 0 ↔ Tendsto (dyadicDensity A) atTop (𝓝 0) := by
  constructor
  · intro hA
    have hle : ∀ k : ℕ, dyadicDensity A k ≤ 2 * natInitialDensity A (2 ^ (k + 1)) := by
      intro k
      have hsub : dyadicBlock k ⊆ Finset.range (2 ^ (k + 1)) := fun m hm ↦
        Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
      have hcount : ∑ m ∈ dyadicBlock k, A.indicator (1 : ℕ → ℝ) m ≤
          (natInitialCount A (2 ^ (k + 1)) : ℝ) := by
        rw [natInitialCount_def, Nat.cast_sum]
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _).trans_eq ?_
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hm : m ∈ A <;> simp [hm]
      rw [dyadicDensity, natInitialDensity_def]
      have hpow : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ k := by
        push_cast; rw [pow_succ]; ring
      rw [hpow]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      calc
        (∑ m ∈ dyadicBlock k, A.indicator (1 : ℕ → ℝ) m) / (2 : ℝ) ^ k
          ≤ (natInitialCount A (2 ^ (k + 1)) : ℝ) / (2 : ℝ) ^ k :=
            div_le_div_of_nonneg_right hcount hpos.le
        _ = 2 * ((natInitialCount A (2 ^ (k + 1)) : ℝ) / (2 * (2 : ℝ) ^ k)) := by
            field_simp
    have htend : Tendsto (fun k : ℕ ↦ 2 * natInitialDensity A (2 ^ (k + 1))) atTop (𝓝 0) := by
      simpa using (hA.comp tendsto_two_pow_succ_atTop).const_mul (2 : ℝ)
    exact squeeze_zero (dyadicDensity_nonneg A) hle htend
  · intro hdyad
    rw [hasAsymptoticDensity_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp hdyad (ε / 4) (by linarith)
    let N₀ : ℕ := max (2 ^ k₀) (Nat.ceil ((2 : ℝ) ^ k₀ / (ε / 2)) + 1)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (natInitialDensity_nonneg A n)]
    have hn_ge_pow : 2 ^ k₀ ≤ n := (le_max_left _ _).trans hn
    have hn_pos_nat : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos k₀) hn_ge_pow
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
    let K : ℕ := Nat.log 2 n
    have hk₀K : k₀ ≤ K := Nat.le_log_of_pow_le (by omega) hn_ge_pow
    have hpowK_le : 2 ^ K ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hcov : Finset.range n ⊆
        Finset.range (2 ^ k₀) ∪ (Finset.Ico k₀ (K + 1)).biUnion dyadicBlock := by
      intro m hm
      rw [Finset.mem_range] at hm
      rw [Finset.mem_union]
      by_cases hlt : m < 2 ^ k₀
      · left; exact Finset.mem_range.mpr hlt
      · right
        push Not at hlt
        refine Finset.mem_biUnion.mpr ⟨Nat.log 2 m, ?_, ?_⟩
        · rw [Finset.mem_Ico]
          exact ⟨Nat.le_log_of_pow_le (by omega) hlt,
            Nat.lt_succ_of_le (Nat.log_mono_right hm.le)⟩
        · rw [dyadicBlock, Finset.mem_Ico]
          exact ⟨Nat.pow_log_le_self 2 (by have := Nat.two_pow_pos k₀; omega),
            Nat.lt_pow_succ_log_self (by omega) m⟩
    have hcount_le : (natInitialCount A n : ℝ) ≤ (2 : ℝ) ^ k₀ + (ε / 2) * (n : ℝ) := by
      have hcast : (natInitialCount A n : ℝ) =
          ∑ m ∈ Finset.range n, A.indicator (1 : ℕ → ℝ) m := by
        rw [natInitialCount_def, Nat.cast_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hm : m ∈ A <;> simp [hm]
      rw [hcast]
      have h1 : ∑ m ∈ Finset.range n, A.indicator (1 : ℕ → ℝ) m ≤
          ∑ m ∈ Finset.range (2 ^ k₀), A.indicator (1 : ℕ → ℝ) m +
            ∑ j ∈ Finset.Ico k₀ (K + 1), ∑ m ∈ dyadicBlock j, A.indicator (1 : ℕ → ℝ) m := by
        have hdisj_u : Disjoint (Finset.range (2 ^ k₀))
            ((Finset.Ico k₀ (K + 1)).biUnion dyadicBlock) := by
          rw [Finset.disjoint_left]
          intro m hm1 hm2
          obtain ⟨j, hj, hmj⟩ := Finset.mem_biUnion.mp hm2
          have hpow : 2 ^ k₀ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (Finset.mem_Ico.mp hj).1
          have := Finset.mem_range.mp hm1
          have := (Finset.mem_Ico.mp hmj).1
          omega
        have hdisj_b : (Finset.Ico k₀ (K + 1) : Set ℕ).PairwiseDisjoint dyadicBlock :=
          fun _ _ _ _ hne ↦ disjoint_dyadicBlock hne
        calc
          ∑ m ∈ Finset.range n, A.indicator (1 : ℕ → ℝ) m
            ≤ ∑ m ∈ Finset.range (2 ^ k₀) ∪ (Finset.Ico k₀ (K + 1)).biUnion dyadicBlock,
                A.indicator (1 : ℕ → ℝ) m :=
              Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦
                Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
          _ = ∑ m ∈ Finset.range (2 ^ k₀), A.indicator (1 : ℕ → ℝ) m +
              ∑ m ∈ (Finset.Ico k₀ (K + 1)).biUnion dyadicBlock, A.indicator (1 : ℕ → ℝ) m :=
              Finset.sum_union hdisj_u
          _ = ∑ m ∈ Finset.range (2 ^ k₀), A.indicator (1 : ℕ → ℝ) m +
              ∑ j ∈ Finset.Ico k₀ (K + 1), ∑ m ∈ dyadicBlock j, A.indicator (1 : ℕ → ℝ) m := by
              rw [Finset.sum_biUnion hdisj_b]
      have hhead : ∑ m ∈ Finset.range (2 ^ k₀), A.indicator (1 : ℕ → ℝ) m ≤ (2 : ℝ) ^ k₀ := by
        calc
          ∑ m ∈ Finset.range (2 ^ k₀), A.indicator (1 : ℕ → ℝ) m
            ≤ ∑ _m ∈ Finset.range (2 ^ k₀), (1 : ℝ) :=
              Finset.sum_le_sum fun m _ ↦ by by_cases hm : m ∈ A <;> simp [hm]
          _ = (2 : ℝ) ^ k₀ := by simp
      have htail : ∑ j ∈ Finset.Ico k₀ (K + 1), ∑ m ∈ dyadicBlock j, A.indicator (1 : ℕ → ℝ) m ≤
          (ε / 2) * (n : ℝ) := by
        have hterm : ∀ j ∈ Finset.Ico k₀ (K + 1),
            ∑ m ∈ dyadicBlock j, A.indicator (1 : ℕ → ℝ) m ≤ (ε / 4) * (2 : ℝ) ^ j := by
          intro j hj
          have hdj : dyadicDensity A j < ε / 4 := by
            have hd := hk₀ j (Finset.mem_Ico.mp hj).1
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (dyadicDensity_nonneg A j)] at hd
            exact hd
          have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
          have := (div_lt_iff₀ hpos).mp hdj
          linarith
        calc
          ∑ j ∈ Finset.Ico k₀ (K + 1), ∑ m ∈ dyadicBlock j, A.indicator (1 : ℕ → ℝ) m
            ≤ ∑ j ∈ Finset.Ico k₀ (K + 1), (ε / 4) * (2 : ℝ) ^ j := Finset.sum_le_sum hterm
          _ = (ε / 4) * ∑ j ∈ Finset.Ico k₀ (K + 1), (2 : ℝ) ^ j := by rw [← Finset.mul_sum]
          _ ≤ (ε / 4) * ∑ j ∈ Finset.range (K + 1), (2 : ℝ) ^ j := by
              refine mul_le_mul_of_nonneg_left ?_ (by linarith)
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
                fun _ _ _ ↦ by positivity
          _ ≤ (ε / 4) * (2 : ℝ) ^ (K + 1) :=
              mul_le_mul_of_nonneg_left (sum_range_two_pow_le K) (by linarith)
          _ = (ε / 2) * (2 : ℝ) ^ K := by rw [pow_succ]; ring
          _ ≤ (ε / 2) * (n : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hpowK_le) (by linarith)
      linarith
    have hdiv_lt : (2 : ℝ) ^ k₀ / (n : ℝ) < ε / 2 := by
      have hceil : (2 : ℝ) ^ k₀ / (ε / 2) < (n : ℝ) := by
        have h1 : Nat.ceil ((2 : ℝ) ^ k₀ / (ε / 2)) + 1 ≤ n := (le_max_right _ _).trans hn
        have h2 : (2 : ℝ) ^ k₀ / (ε / 2) ≤ (Nat.ceil ((2 : ℝ) ^ k₀ / (ε / 2)) : ℝ) :=
          Nat.le_ceil _
        have h3 : (Nat.ceil ((2 : ℝ) ^ k₀ / (ε / 2)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
        linarith
      rw [div_lt_iff₀ hn_pos]
      have := (div_lt_iff₀ (show (0 : ℝ) < ε / 2 by linarith)).mp hceil
      linarith
    rw [natInitialDensity_def]
    calc
      (natInitialCount A n : ℝ) / (n : ℝ)
        ≤ ((2 : ℝ) ^ k₀ + (ε / 2) * (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hcount_le hn_pos.le
      _ = (2 : ℝ) ^ k₀ / (n : ℝ) + ε / 2 := by field_simp
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring

/-! ### 4. Asymptotic Density-Zero Ideal Localization -/

/-- Lower bound $\mathfrak{loc}(n + 1) \le \mathrm{add}^*(\mathcal{I}_d)$ via dyadic block
partitioning and countable-codomain $(n + 1)$-slalom localization. -/
theorem localizationNumber_le_addStar_asymptoticDensityIdeal :
    (Cardinal.localizationNumber (fun n : ℕ ↦ n + 1) : WithTop Cardinal.{0}) ≤
      addStar asymptoticDensityIdeal := by
  classical
  refine coe_le_addStar_of_forall_lt fun μ hμ ↦ lt_addStar_iff.mpr fun 𝒜 h𝒜I h𝒜card ↦ ?_
  have hexm : ∀ A : Set ℕ, A ∈ asymptoticDensityIdeal →
      ∃ m : ℕ → ℕ, StrictMono m ∧ m 0 = 0 ∧
        ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, m n ≤ k →
          dyadicDensity A k ≤ (1 : ℝ) / (((n : ℝ) + 1) * (2 : ℝ) ^ n) := by
    intro A hA
    have hdyad : Tendsto (dyadicDensity A) atTop (𝓝 0) :=
      (hasAsymptoticDensity_zero_iff_dyadic A).mp (mem_asymptoticDensityIdeal_iff.mp hA)
    have hthr : ∀ n : ℕ, ∃ M : ℕ, ∀ k ≥ M,
        dyadicDensity A k ≤ (1 : ℝ) / (((n : ℝ) + 1) * (2 : ℝ) ^ n) := by
      intro n
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hdyad
        ((1 : ℝ) / (((n : ℝ) + 1) * (2 : ℝ) ^ n)) (by positivity)
      refine ⟨M, fun k hk ↦ ?_⟩
      have hd := hM k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (dyadicDensity_nonneg A k)] at hd
      exact hd.le
    choose t ht using hthr
    let m : ℕ → ℕ := Nat.rec 0 (fun n prev ↦ max (prev + 1) (t (n + 1)))
    have hm_mono : StrictMono m :=
      strictMono_nat_of_lt_succ fun n ↦ lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    refine ⟨m, hm_mono, rfl, fun n hn k hk ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact ht (j + 1) k ((le_max_right _ _).trans hk)
  let mOf (A : Set ℕ) : ℕ → ℕ :=
    if hA : A ∈ asymptoticDensityIdeal then (hexm A hA).choose else id
  let F (A : Set ℕ) (n : ℕ) : Finset ℕ :=
    (Finset.Ico (2 ^ (mOf A n)) (2 ^ (mOf A (n + 1)))).filter (· ∈ A)
  let 𝒢 : Set (ℕ → Finset ℕ) := F '' 𝒜
  have h𝒢card : #𝒢 < Cardinal.lift.{0} (Cardinal.localizationNumber (fun n : ℕ ↦ n + 1)) := by
    rw [Cardinal.lift_id]
    exact (Cardinal.mk_image_le.trans h𝒜card).trans_lt hμ
  obtain ⟨S, hS_slalom, hS_loc⟩ :=
    SetTheory.isSlalomLocalized_iff.mp (Cardinal.isSlalomLocalized_of_countable h𝒢card)
  let S' (n : ℕ) : Finset (Finset ℕ) :=
    if n = 0 then ∅
    else (S n).filter (fun G ↦
      ∀ k : ℕ, dyadicDensity (G : Set ℕ) k ≤ (1 : ℝ) / (((n : ℝ) + 1) * (2 : ℝ) ^ n))
  let B : Set ℕ := ⋃ n : ℕ, ⋃ G ∈ S' n, (G : Set ℕ)
  have hBmem : B ∈ asymptoticDensityIdeal := by
    rw [mem_asymptoticDensityIdeal_iff, hasAsymptoticDensity_zero_iff_dyadic, Metric.tendsto_atTop]
    intro ε hε
    have htend2 : Tendsto (fun N : ℕ ↦ 2 * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          (by norm_num)).const_mul (2 : ℝ)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htend2 ε hε
    let N : ℕ := max N₁ 1
    have hN_eps : 2 * (1 / 2 : ℝ) ^ N < ε := by
      have hd := hN₁ N (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
      exact hd
    let Usmall : Finset ℕ := (Finset.range N).biUnion fun n ↦ (S' n).biUnion id
    let k₀ : ℕ := Usmall.sup id + 1
    refine ⟨k₀, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (dyadicDensity_nonneg B k)]
    let idx (x : ℕ) : ℕ := if hx : x ∈ B then (Set.mem_iUnion.mp hx).choose else 0
    let Nmax : ℕ := max N ((dyadicBlock k).sup idx + 1)
    have hpoint : ∀ x ∈ dyadicBlock k, B.indicator (1 : ℕ → ℝ) x ≤
        ∑ n ∈ Finset.Ico N Nmax, ∑ G ∈ S' n, (G : Set ℕ).indicator (1 : ℕ → ℝ) x := by
      intro x hxk
      by_cases hxB : x ∈ B
      · have hmem_idx : x ∈ ⋃ G ∈ S' (idx x), (G : Set ℕ) := by
          have := (Set.mem_iUnion.mp hxB).choose_spec
          simpa only [idx, hxB, ↓reduceDIte] using this
        obtain ⟨G₀, hG₀S, hxG₀⟩ := Set.mem_iUnion₂.mp hmem_idx
        have hidx_ge : N ≤ idx x := by
          by_contra! hlt
          have hxU : x ∈ Usmall :=
            Finset.mem_biUnion.mpr ⟨idx x, Finset.mem_range.mpr hlt,
              Finset.mem_biUnion.mpr ⟨G₀, hG₀S, hxG₀⟩⟩
          have hx_le : x ≤ Usmall.sup id := Finset.le_sup (f := id) hxU
          have hx_ge : 2 ^ k ≤ x := (Finset.mem_Ico.mp hxk).1
          have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
          omega
        have hidx_lt : idx x < Nmax :=
          lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := idx) hxk)) (le_max_right _ _)
        rw [Set.indicator_of_mem hxB]
        refine le_trans ?_ (Finset.single_le_sum
          (fun n _ ↦ Finset.sum_nonneg fun G _ ↦
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
          (Finset.mem_Ico.mpr ⟨hidx_ge, hidx_lt⟩))
        refine le_trans ?_ (Finset.single_le_sum
          (fun G _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x) hG₀S)
        rw [Set.indicator_of_mem hxG₀]
        exact le_rfl
      · rw [Set.indicator_of_notMem hxB]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    have hbound : dyadicDensity B k ≤ 2 * (1 / 2 : ℝ) ^ N := by
      calc
        dyadicDensity B k
          = (∑ x ∈ dyadicBlock k, B.indicator (1 : ℕ → ℝ) x) / (2 : ℝ) ^ k := rfl
        _ ≤ (∑ x ∈ dyadicBlock k, ∑ n ∈ Finset.Ico N Nmax,
              ∑ G ∈ S' n, (G : Set ℕ).indicator (1 : ℕ → ℝ) x) / (2 : ℝ) ^ k :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hpoint) (by positivity)
        _ = ∑ n ∈ Finset.Ico N Nmax, ∑ G ∈ S' n, dyadicDensity (G : Set ℕ) k := by
            rw [Finset.sum_comm, Finset.sum_div]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Finset.sum_comm, Finset.sum_div]
            rfl
        _ ≤ ∑ n ∈ Finset.Ico N Nmax, (1 / 2 : ℝ) ^ n := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hn0 : n ≠ 0 := by
              have := (Finset.mem_Ico.mp hn).1
              have := le_max_right N₁ 1
              omega
            have hGbound : ∑ G ∈ S' n, dyadicDensity (G : Set ℕ) k ≤
                ∑ _G ∈ S' n, (1 : ℝ) / (((n : ℝ) + 1) * (2 : ℝ) ^ n) := by
              refine Finset.sum_le_sum fun G hG ↦ ?_
              have hG' : G ∈ (S n).filter (fun G : Finset ℕ ↦
                  ∀ k : ℕ, dyadicDensity (G : Set ℕ) k ≤
                    (1 : ℝ) / (((n : ℝ) + 1) * (2 : ℝ) ^ n)) := by
                simpa only [S', hn0, ↓reduceIte] using hG
              exact (Finset.mem_filter.mp hG').2 k
            have hcard : (S' n).card ≤ n + 1 := by
              have hsub : S' n ⊆ S n := by
                simp only [S', hn0, ↓reduceIte]; exact Finset.filter_subset _ _
              exact (Finset.card_le_card hsub).trans (SetTheory.isSlalom_iff.mp hS_slalom n)
            calc
              ∑ G ∈ S' n, dyadicDensity (G : Set ℕ) k
                ≤ ((S' n).card : ℝ) * ((1 : ℝ) / (((n : ℝ) + 1) * (2 : ℝ) ^ n)) := by
                  simpa [Finset.sum_const, nsmul_eq_mul] using hGbound
              _ ≤ ((n + 1 : ℕ) : ℝ) * ((1 : ℝ) / (((n : ℝ) + 1) * (2 : ℝ) ^ n)) :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
              _ = (1 / 2 : ℝ) ^ n := by
                  push_cast
                  have hn_pos : (n : ℝ) + 1 ≠ 0 := by positivity
                  rw [one_div_pow]
                  field_simp
        _ ≤ 2 * (1 / 2 : ℝ) ^ N := sum_Ico_half_pow_le N Nmax
    exact hbound.trans_lt hN_eps
  refine ⟨B, hBmem, fun A hA𝒜 ↦ ?_⟩
  have hAI : A ∈ asymptoticDensityIdeal := h𝒜I hA𝒜
  have hm_spec := (hexm A hAI).choose_spec
  have hm_eq : mOf A = (hexm A hAI).choose := by simp only [mOf, hAI, ↓reduceDIte]
  have hlocA : ∀ᶠ n in atTop, F A n ∈ S n :=
    SetTheory.isLocalizedBy_iff.mp hS_loc (F A) ⟨A, hA𝒜, rfl⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hlocA
  let N : ℕ := max N₁ 1
  have hsub : A \ B ⊆ Set.Iio (2 ^ (mOf A N)) := by
    intro x ⟨hxA, hxB⟩
    rw [Set.mem_Iio]
    by_contra! hge
    have hlog_ge : mOf A N ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by omega) hge
    have hm_mono : StrictMono (mOf A) := hm_eq ▸ hm_spec.1
    obtain ⟨n, hNn, hmn_le, hlt⟩ := exists_bracket_of_strictMono hm_mono hlog_ge
    have hn1 : 1 ≤ n := (le_max_right N₁ 1).trans hNn
    have hnS : F A n ∈ S n := hN₁ n ((le_max_left N₁ 1).trans hNn)
    have hFdens : ∀ k : ℕ, dyadicDensity (F A n : Set ℕ) k ≤
        (1 : ℝ) / (((n : ℝ) + 1) * (2 : ℝ) ^ n) := by
      intro k
      by_cases hk : mOf A n ≤ k
      · have hFA : (F A n : Set ℕ) ⊆ A := fun y hy ↦ (Finset.mem_filter.mp hy).2
        exact (dyadicDensity_mono hFA k).trans ((hm_eq ▸ hm_spec.2.2) n hn1 k hk)
      · push Not at hk
        have hdisj : Disjoint (dyadicBlock k : Set ℕ) (F A n : Set ℕ) := by
          rw [Set.disjoint_left]
          intro y hy1 hy2
          have hy_lt : y < 2 ^ (k + 1) := (Finset.mem_Ico.mp (Finset.mem_coe.mp hy1)).2
          have hy_ge : 2 ^ (mOf A n) ≤ y :=
            (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hy2)).1).1
          have hpow : 2 ^ (k + 1) ≤ 2 ^ (mOf A n) := Nat.pow_le_pow_right (by omega) hk
          omega
        rw [dyadicDensity_eq_zero_of_disjoint hdisj]
        positivity
    have hnS' : F A n ∈ S' n := by
      simp only [S', show n ≠ 0 by omega, ↓reduceIte, Finset.mem_filter]
      exact ⟨hnS, hFdens⟩
    have hx_ge_mn : 2 ^ (mOf A n) ≤ x :=
      (Nat.pow_le_pow_right (by omega) hmn_le).trans
        (Nat.pow_log_le_self 2 (by have := Nat.two_pow_pos (mOf A N); omega))
    have hx_lt_mn : x < 2 ^ (mOf A (n + 1)) :=
      (Nat.lt_pow_succ_log_self (by omega) x).trans_le
        (Nat.pow_le_pow_right (by omega) hlt)
    have hxF : x ∈ F A n := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hx_ge_mn, hx_lt_mn⟩, hxA⟩
    exact hxB (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr ⟨F A n, hnS', hxF⟩⟩)
  exact (Set.finite_lt_nat (2 ^ (mOf A N))).subset hsub

private lemma addStar_asymptoticDensityIdeal_le_boundingNumber :
    addStar asymptoticDensityIdeal ≤ (Cardinal.boundingNumber : WithTop Cardinal.{0}) := by
  classical
  by_contra! hlt
  obtain ⟨ℱ, hnot, hcard⟩ := Cardinal.exists_not_isEventuallyBoundedSeq_card_eq_boundingNumber
  let kIdx (n m : ℕ) : ℕ := Nat.pair n m + 1
  let E (n m : ℕ) : Finset ℕ :=
    Finset.Ico (2 ^ (kIdx n m)) (2 ^ (kIdx n m) + 2 ^ (kIdx n m - (n + 1)))
  have hE_sub : ∀ n m : ℕ, E n m ⊆ dyadicBlock (kIdx n m) := by
    intro n m x hx
    rw [Finset.mem_Ico] at hx
    rw [dyadicBlock, Finset.mem_Ico]
    refine ⟨hx.1, ?_⟩
    have hle : 2 ^ (kIdx n m - (n + 1)) ≤ 2 ^ (kIdx n m) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : 2 ^ (kIdx n m + 1) = 2 ^ (kIdx n m) + 2 ^ (kIdx n m) := by rw [pow_succ]; omega
    omega
  have hE_dens : ∀ n m : ℕ, dyadicDensity (E n m : Set ℕ) (kIdx n m) = (1 / 2 : ℝ) ^ (n + 1) := by
    intro n m
    rw [dyadicDensity_finset_subset (hE_sub n m)]
    have hcardE : (E n m).card = 2 ^ (kIdx n m - (n + 1)) := by simp [E]
    have hnp : n + 1 ≤ kIdx n m := Nat.succ_le_succ (Nat.left_le_pair n m)
    rw [hcardE]
    push_cast
    have hpow : (2 : ℝ) ^ (kIdx n m) = (2 : ℝ) ^ (kIdx n m - (n + 1)) * (2 : ℝ) ^ (n + 1) := by
      rw [← pow_add, show kIdx n m - (n + 1) + (n + 1) = kIdx n m by omega]
    rw [hpow]
    field_simp
    rw [← mul_pow]
    norm_num
  let A (f : ℕ → ℕ) : Set ℕ := ⋃ n : ℕ, (E n (f n) : Set ℕ)
  have hA_mem : ∀ f : ℕ → ℕ, A f ∈ asymptoticDensityIdeal := by
    intro f
    rw [mem_asymptoticDensityIdeal_iff, hasAsymptoticDensity_zero_iff_dyadic, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)) ε hε
    let Jmax : ℕ := (Finset.range N).sup (fun n ↦ kIdx n (f n)) + 1
    refine ⟨Jmax, fun j hj ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (dyadicDensity_nonneg (A f) j)]
    by_cases hex : ∃ n : ℕ, kIdx n (f n) = j
    · obtain ⟨n, hnj⟩ := hex
      have hn_ge : N ≤ n := by
        by_contra! hltN
        have hle : kIdx n (f n) ≤ (Finset.range N).sup (fun m ↦ kIdx m (f m)) :=
          Finset.le_sup (f := fun m ↦ kIdx m (f m)) (Finset.mem_range.mpr hltN)
        omega
      have heq_dens : dyadicDensity (A f) j = dyadicDensity (E n (f n) : Set ℕ) j := by
        unfold dyadicDensity
        congr 1
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hiff : x ∈ A f ↔ x ∈ (E n (f n) : Set ℕ) := by
          constructor
          · intro hxA
            obtain ⟨n', hxn'⟩ := Set.mem_iUnion.mp hxA
            have hne : n' = n := by
              by_contra hneq
              have hkneq : kIdx n' (f n') ≠ kIdx n (f n) := by
                intro heq
                have hp : Nat.pair n' (f n') = Nat.pair n (f n) := by
                  dsimp only [kIdx] at heq; omega
                have hu := congrArg Nat.unpair hp
                rw [Nat.unpair_pair, Nat.unpair_pair] at hu
                exact hneq (congrArg Prod.fst hu)
              have hdisj := disjoint_dyadicBlock hkneq
              rw [hnj] at hdisj
              exact Finset.disjoint_left.mp hdisj (hE_sub n' (f n') hxn') hx
            exact hne ▸ hxn'
          · intro hxn; exact Set.mem_iUnion.mpr ⟨n, hxn⟩
        by_cases hxn : x ∈ (E n (f n) : Set ℕ) <;> simp [hiff, hxn]
      rw [heq_dens, ← hnj, hE_dens]
      have hd := hN (n + 1) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
      exact hd
    · have hdisj : Disjoint (dyadicBlock j : Set ℕ) (A f) := by
        rw [Set.disjoint_left]
        intro x hxj hxA
        obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hxA
        have hkne : kIdx n (f n) ≠ j := fun heq ↦ hex ⟨n, heq⟩
        exact Finset.disjoint_left.mp (disjoint_dyadicBlock hkne)
          (hE_sub n (f n) hxn) (Finset.mem_coe.mp hxj)
      rw [dyadicDensity_eq_zero_of_disjoint hdisj]
      exact hε
  let 𝒜 : Set (Set ℕ) := A '' ℱ
  have h𝒜I : 𝒜 ⊆ (asymptoticDensityIdeal : Set (Set ℕ)) := by
    rintro _ ⟨f, -, rfl⟩; exact hA_mem f
  obtain ⟨B, hBI, hBfin⟩ :=
    (lt_addStar_iff.mp hlt) 𝒜 h𝒜I (Cardinal.mk_image_le.trans hcard.le)
  have hBdyad : Tendsto (dyadicDensity B) atTop (𝓝 0) :=
    (hasAsymptoticDensity_zero_iff_dyadic B).mp (mem_asymptoticDensityIdeal_iff.mp hBI)
  have hexg : ∀ n : ℕ, ∃ g : ℕ, ∀ j ≥ g, dyadicDensity B j < (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    obtain ⟨g, hg⟩ := Metric.tendsto_atTop.mp hBdyad ((1 / 2 : ℝ) ^ (n + 1)) (by positivity)
    refine ⟨g, fun j hj ↦ ?_⟩
    have hd := hg j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (dyadicDensity_nonneg B j)] at hd
    exact hd
  choose g hg using hexg
  refine hnot (Topology.isEventuallyBoundedSeq_iff.mpr ⟨g, fun f hf ↦ ?_⟩)
  have hfin : (A f \ B).Finite := hBfin (A f) ⟨f, hf, rfl⟩
  let L : ℕ := hfin.toFinset.sup id + 1
  refine eventually_atTop.mpr ⟨L, fun n hn ↦ ?_⟩
  have hEsubB : (E n (f n) : Set ℕ) ⊆ B := by
    intro x hx
    by_contra hxB
    have hxn : n < x := by
      have hpow : 2 ^ (kIdx n (f n)) ≤ x := (Finset.mem_Ico.mp hx).1
      have hnp : n + 1 ≤ kIdx n (f n) := Nat.succ_le_succ (Nat.left_le_pair n (f n))
      exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self) hpow
    have hx_mem : x ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨Set.mem_iUnion.mpr ⟨n, hx⟩, hxB⟩
    have hx_le : x ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hx_mem
    omega
  have hge : (1 / 2 : ℝ) ^ (n + 1) ≤ dyadicDensity B (kIdx n (f n)) := by
    rw [← hE_dens n (f n)]
    exact dyadicDensity_mono hEsubB (kIdx n (f n))
  have hklt : kIdx n (f n) < g n := by
    by_contra! hge_g
    exact not_lt.mpr hge (hg n (kIdx n (f n)) hge_g)
  have hfn_le : f n ≤ Nat.pair n (f n) := Nat.right_le_pair n (f n)
  dsimp only [kIdx] at hklt
  omega

/-! ### 5. Independent Bit-Block Counting in Dyadic Intervals -/

private noncomputable def bitVecEquiv (K : ℕ) : Fin (2 ^ K) ≃ (Fin K → Bool) := by
  let toBits : Fin (2 ^ K) → (Fin K → Bool) := fun x i ↦ Nat.testBit x.val i.val
  have hinj : Function.Injective toBits := by
    intro x y hxy
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < K
    · exact congr_fun hxy ⟨i, hi⟩
    · have hx : x.val < 2 ^ i := lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega))
      have hy : y.val < 2 ^ i := lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow hx, Nat.testBit_lt_two_pow hy]
  have hcard : Fintype.card (Fin (2 ^ K)) = Fintype.card (Fin K → Bool) := by simp
  exact Equiv.ofBijective toBits
    ((Fintype.bijective_iff_injective_and_card toBits).mpr ⟨hinj, hcard⟩)

private lemma bitVecEquiv_apply (K : ℕ) (x : Fin (2 ^ K)) (i : Fin K) :
    bitVecEquiv K x i = Nat.testBit x.val i.val := rfl

private def finBlockEquiv {K d : ℕ} (hd : 0 < d) (T : Finset ℕ)
    (hT : ∀ m ∈ T, (m + 1) * d ≤ K) :
    Fin K ≃ (T × Fin d) ⊕ {i : Fin K // i.val / d ∉ T} where
  toFun i :=
    if h : i.val / d ∈ T then
      Sum.inl (⟨i.val / d, h⟩, ⟨i.val % d, Nat.mod_lt _ hd⟩)
    else
      Sum.inr ⟨i, h⟩
  invFun
    | Sum.inl (⟨m, hm⟩, r) =>
      ⟨m * d + r.val, by
        have := hT m hm
        have := r.isLt
        nlinarith⟩
    | Sum.inr ⟨i, _⟩ => i
  left_inv i := by
    by_cases h : i.val / d ∈ T
    · simp only [h, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      rw [mul_comm, Nat.div_add_mod]
    · simp [h]
  right_inv x := by
    rcases x with ⟨⟨m, hm⟩, r⟩ | ⟨i, hi⟩
    · have hdiv : (m * d + r.val) / d = m := by
        rw [mul_comm m d, Nat.mul_add_div hd, Nat.div_eq_of_lt r.isLt, add_zero]
      have hmod : (m * d + r.val) % d = r.val := by
        rw [mul_comm m d, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      simp only [hdiv, hm, ↓reduceDIte, hmod]
    · simp [hi]

private def densityBlock (K d m : ℕ) : Finset ℕ :=
  (dyadicBlock K).filter fun x ↦
    ∀ r : Fin d, Nat.testBit (x - 2 ^ K) (m * d + r.val) = false

private lemma densityBlock_subset (K d m : ℕ) : densityBlock K d m ⊆ dyadicBlock K :=
  Finset.filter_subset _ _

private lemma card_dyadicBlock_sdiff_biUnion_densityBlock {K d : ℕ} (hd : 0 < d)
    (T : Finset ℕ) (hT : ∀ m ∈ T, (m + 1) * d ≤ K) :
    (dyadicBlock K \ T.biUnion (densityBlock K d)).card =
      (2 ^ d - 1) ^ T.card * 2 ^ (K - T.card * d) := by
  classical
  let eBlock := finBlockEquiv hd T hT
  have hcardR : Fintype.card {i : Fin K // i.val / d ∉ T} = K - T.card * d := by
    have htot := Fintype.card_congr eBlock
    simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe] at htot
    omega
  let S_bits : Type :=
    {v : Fin K → Bool // ∀ m : T, ∃ r : Fin d, v (eBlock.symm (Sum.inl (m, r))) = true}
  let e1 : {x // x ∈ dyadicBlock K \ T.biUnion (densityBlock K d)} ≃ S_bits :=
    { toFun := fun ⟨x, hx⟩ ↦
        have hxD : x ∈ dyadicBlock K := (Finset.mem_sdiff.mp hx).1
        have hxU : x ∉ T.biUnion (densityBlock K d) := (Finset.mem_sdiff.mp hx).2
        have hxlt : x - 2 ^ K < 2 ^ K := by
          rw [dyadicBlock, Finset.mem_Ico] at hxD
          have hpow : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by rw [pow_succ]; omega
          omega
        ⟨bitVecEquiv K ⟨x - 2 ^ K, hxlt⟩, by
          intro ⟨m, hm⟩
          have hxm : x ∉ densityBlock K d m := fun hmem ↦
            hxU (Finset.mem_biUnion.mpr ⟨m, hm, hmem⟩)
          rw [densityBlock, Finset.mem_filter, not_and] at hxm
          have hnotall := hxm hxD
          push Not at hnotall
          obtain ⟨r, hr⟩ := hnotall
          refine ⟨r, ?_⟩
          rw [bitVecEquiv_apply]
          change Nat.testBit (x - 2 ^ K) (m * d + r.val) = true
          cases hbit : Nat.testBit (x - 2 ^ K) (m * d + r.val)
          · exact absurd hbit hr
          · rfl⟩
      invFun := fun ⟨v, hv⟩ ↦
        let y := (bitVecEquiv K).symm v
        ⟨2 ^ K + y.val, by
          have hyD : 2 ^ K + y.val ∈ dyadicBlock K := by
            rw [dyadicBlock, Finset.mem_Ico]
            have hpow : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by rw [pow_succ]; omega
            exact ⟨Nat.le_add_right _ _, by omega⟩
          refine Finset.mem_sdiff.mpr ⟨hyD, ?_⟩
          intro hmem
          obtain ⟨m, hmT, hxm⟩ := Finset.mem_biUnion.mp hmem
          have hall := (Finset.mem_filter.mp hxm).2
          obtain ⟨r, hr⟩ := hv ⟨m, hmT⟩
          have hbit : Nat.testBit y.val (m * d + r.val) = true := by
            have h1 : bitVecEquiv K y (eBlock.symm (Sum.inl (⟨m, hmT⟩, r))) = true := by
              dsimp only [y]
              rw [(bitVecEquiv K).apply_symm_apply v]
              exact hr
            rw [bitVecEquiv_apply] at h1
            exact h1
          have hfalse : Nat.testBit y.val (m * d + r.val) = false := by
            simpa [Nat.add_sub_cancel_left] using hall r
          rw [hfalse] at hbit
          exact Bool.false_ne_true hbit⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        have hxD : x ∈ dyadicBlock K := (Finset.mem_sdiff.mp hx).1
        have hxge : 2 ^ K ≤ x := (Finset.mem_Ico.mp hxD).1
        have hsymm := (bitVecEquiv K).symm_apply_apply
          ⟨x - 2 ^ K, by
            rw [dyadicBlock, Finset.mem_Ico] at hxD
            have hpow : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by rw [pow_succ]; omega
            omega⟩
        dsimp only
        rw [hsymm]
        exact Nat.add_sub_cancel' hxge
      right_inv := fun ⟨v, _⟩ ↦ by
        apply Subtype.ext
        dsimp only
        let y := (bitVecEquiv K).symm v
        have hfin : (⟨2 ^ K + y.val - 2 ^ K, by omega⟩ : Fin (2 ^ K)) = y :=
          Fin.ext (Nat.add_sub_cancel_left (2 ^ K) y.val)
        exact (congrArg (bitVecEquiv K) hfin).trans ((bitVecEquiv K).apply_symm_apply v) }
  let e2 : S_bits ≃
      ((m : T) → {w : Fin d → Bool // ∃ r : Fin d, w r = true}) ×
        ({i : Fin K // i.val / d ∉ T} → Bool) :=
    { toFun := fun ⟨v, hv⟩ ↦
        (fun m ↦ ⟨fun r ↦ v (eBlock.symm (Sum.inl (m, r))), hv m⟩,
         fun j ↦ v (eBlock.symm (Sum.inr j)))
      invFun := fun ⟨f, g⟩ ↦
        ⟨fun i ↦ match eBlock i with
          | Sum.inl (m, r) => (f m).val r
          | Sum.inr j => g j,
         fun m ↦ by
           obtain ⟨r, hr⟩ := (f m).property
           refine ⟨r, ?_⟩
           simp [hr]⟩
      left_inv := fun ⟨v, _⟩ ↦ by
        apply Subtype.ext
        funext i
        cases h : eBlock i with
        | inl p =>
          have hi : eBlock.symm (Sum.inl p) = i := by rw [← h, Equiv.symm_apply_apply]
          dsimp only; rw [h]; exact congrArg v hi
        | inr j =>
          have hi : eBlock.symm (Sum.inr j) = i := by rw [← h, Equiv.symm_apply_apply]
          dsimp only; rw [h]; exact congrArg v hi
      right_inv := fun ⟨f, g⟩ ↦ by
        ext m r <;> simp }
  have hcard_block : Fintype.card {w : Fin d → Bool // ∃ r : Fin d, w r = true} = 2 ^ d - 1 := by
    have hcompl := Fintype.card_subtype_compl (fun w : Fin d → Bool ↦ ∃ r : Fin d, w r = true)
    have hle := Fintype.card_subtype_le (fun w : Fin d → Bool ↦ ∃ r : Fin d, w r = true)
    have huniq : Fintype.card {w : Fin d → Bool // ¬ ∃ r : Fin d, w r = true} = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ ↦ false, by simp⟩, fun ⟨w, hw⟩ ↦ ?_⟩
      apply Subtype.ext
      funext r
      by_contra hne
      have htrue : w r = true := by cases h : w r <;> simp_all
      exact hw ⟨r, htrue⟩
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcompl hle
    omega
  calc
    (dyadicBlock K \ T.biUnion (densityBlock K d)).card
      = Fintype.card {x // x ∈ dyadicBlock K \ T.biUnion (densityBlock K d)} :=
        (Fintype.card_coe _).symm
    _ = Fintype.card (((m : T) → {w : Fin d → Bool // ∃ r : Fin d, w r = true}) ×
          ({i : Fin K // i.val / d ∉ T} → Bool)) := Fintype.card_congr (e1.trans e2)
    _ = (2 ^ d - 1) ^ T.card * 2 ^ (K - T.card * d) := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe,
          Fintype.card_bool, hcard_block, hcardR]

private lemma dyadicDensity_biUnion_densityBlock {K d : ℕ} (hd : 0 < d)
    (T : Finset ℕ) (hT : ∀ m ∈ T, (m + 1) * d ≤ K) (hTK : T.card * d ≤ K) :
    dyadicDensity ((T.biUnion (densityBlock K d) : Finset ℕ) : Set ℕ) K =
      1 - (1 - (1 / 2 : ℝ) ^ d) ^ T.card := by
  have hsub : T.biUnion (densityBlock K d) ⊆ dyadicBlock K :=
    Finset.biUnion_subset.mpr fun m _ ↦ densityBlock_subset K d m
  rw [dyadicDensity_finset_subset hsub]
  have hcard_add : (T.biUnion (densityBlock K d)).card +
      (dyadicBlock K \ T.biUnion (densityBlock K d)).card = 2 ^ K := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card hsub, card_dyadicBlock]
  have hsdiff := card_dyadicBlock_sdiff_biUnion_densityBlock hd T hT
  have hcast_add : ((T.biUnion (densityBlock K d)).card : ℝ) +
      (((2 ^ d - 1) ^ T.card * 2 ^ (K - T.card * d) : ℕ) : ℝ) = (2 : ℝ) ^ K := by
    have : (T.biUnion (densityBlock K d)).card +
        (2 ^ d - 1) ^ T.card * 2 ^ (K - T.card * d) = 2 ^ K := by
      rw [← hsdiff]; exact hcard_add
    exact_mod_cast this
  have hpowK : (2 : ℝ) ^ K = (2 : ℝ) ^ (K - T.card * d) * ((2 : ℝ) ^ d) ^ T.card := by
    rw [← pow_mul, ← pow_add, show K - T.card * d + d * T.card = K by
      rw [mul_comm d T.card]; omega]
  have hratio : (((2 ^ d - 1) ^ T.card * 2 ^ (K - T.card * d) : ℕ) : ℝ) / (2 : ℝ) ^ K =
      (1 - (1 / 2 : ℝ) ^ d) ^ T.card := by
    have h1le : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    push_cast [Nat.cast_sub h1le]
    rw [hpowK]
    have hpos1 : (2 : ℝ) ^ (K - T.card * d) ≠ 0 := by positivity
    have hpos2 : (2 : ℝ) ^ d ≠ 0 := by positivity
    calc
      ((2 : ℝ) ^ d - 1) ^ T.card * (2 : ℝ) ^ (K - T.card * d) /
          ((2 : ℝ) ^ (K - T.card * d) * ((2 : ℝ) ^ d) ^ T.card)
        = (((2 : ℝ) ^ d - 1) / (2 : ℝ) ^ d) ^ T.card := by
            rw [div_pow]; field_simp
      _ = (1 - (1 / 2 : ℝ) ^ d) ^ T.card := by
            congr 1; rw [sub_div, div_self hpos2, one_div_pow]
  have hposK : (2 : ℝ) ^ K ≠ 0 := by positivity
  calc
    ((T.biUnion (densityBlock K d)).card : ℝ) / (2 : ℝ) ^ K
      = ((2 : ℝ) ^ K - (((2 ^ d - 1) ^ T.card * 2 ^ (K - T.card * d) : ℕ) : ℝ)) / (2 : ℝ) ^ K := by
        congr 1; linarith
    _ = 1 - (((2 ^ d - 1) ^ T.card * 2 ^ (K - T.card * d) : ℕ) : ℝ) / (2 : ℝ) ^ K := by
        rw [sub_div, div_self hposK]
    _ = 1 - (1 - (1 / 2 : ℝ) ^ d) ^ T.card := by rw [hratio]

private lemma dyadicDensity_densityBlock {K d m : ℕ} (hd : 0 < d) (hm : (m + 1) * d ≤ K) :
    dyadicDensity (densityBlock K d m : Set ℕ) K = (1 / 2 : ℝ) ^ d := by
  have h := dyadicDensity_biUnion_densityBlock (K := K) hd ({m} : Finset ℕ)
    (fun m' hm' ↦ by rw [Finset.mem_singleton.mp hm']; exact hm)
    (by simp only [Finset.card_singleton, one_mul]; nlinarith)
  simpa using h

/-- Upper bound $\mathrm{add}^*(\mathcal{I}_d) \le \mathfrak{loc}(2^{n+1})$ via bounding by
$\mathfrak{b}$ and independent bit-block events inside dyadic intervals. -/
theorem addStar_asymptoticDensityIdeal_le_localizationNumber :
    addStar asymptoticDensityIdeal ≤
      (Cardinal.localizationNumber (fun n : ℕ ↦ 2 ^ (n + 1)) : WithTop Cardinal.{0}) := by
  classical
  by_contra! hlt
  obtain ⟨ℱ, hnot, hcard⟩ :=
    Cardinal.exists_not_isSlalomLocalized_card_eq_localizationNumber (fun n : ℕ ↦ 2 ^ (n + 1))
  have hlt_b : Cardinal.localizationNumber (fun n : ℕ ↦ 2 ^ (n + 1)) < Cardinal.boundingNumber := by
    have hlt_w : (Cardinal.localizationNumber (fun n : ℕ ↦ 2 ^ (n + 1)) : WithTop Cardinal.{0}) <
        (Cardinal.boundingNumber : WithTop Cardinal.{0}) :=
      lt_of_lt_of_le hlt addStar_asymptoticDensityIdeal_le_boundingNumber
    exact WithTop.coe_lt_coe.mp hlt_w
  obtain ⟨g, hg⟩ :=
    Topology.isEventuallyBoundedSeq_iff.mp ((Cardinal.lt_boundingNumber_iff.mp hlt_b) ℱ hcard.le)
  let M (n : ℕ) : ℕ := g n + 1
  let K : ℕ → ℕ := Nat.rec (M 0 * 1) (fun n prev ↦ max (prev + 1) (M (n + 1) * (n + 2)))
  have hK_mono : StrictMono K :=
    strictMono_nat_of_lt_succ fun n ↦ lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hK_ge : ∀ n : ℕ, M n * (n + 1) ≤ K n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  let D (n m : ℕ) : Finset ℕ := densityBlock (K n) (n + 1) m
  let trunc (f : ℕ → ℕ) (n : ℕ) : ℕ := if f n < M n then f n else 0
  have htrunc_lt : ∀ f n, trunc f n < M n := fun f n ↦ by
    dsimp only [trunc]
    split_ifs with h
    · exact h
    · exact Nat.succ_pos (g n)
  let A (f : ℕ → ℕ) : Set ℕ := ⋃ n : ℕ, (D n (trunc f n) : Set ℕ)
  have hA_mem : ∀ f : ℕ → ℕ, A f ∈ asymptoticDensityIdeal := by
    intro f
    rw [mem_asymptoticDensityIdeal_iff, hasAsymptoticDensity_zero_iff_dyadic, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)) ε hε
    refine ⟨K N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (dyadicDensity_nonneg (A f) k)]
    rcases Classical.em (∃ n : ℕ, K n = k) with ⟨n, hnk⟩ | hex
    · have hn_ge : N ≤ n := by
        by_contra! hltN
        have := hK_mono hltN
        omega
      have heq_dens : dyadicDensity (A f) k = dyadicDensity (D n (trunc f n) : Set ℕ) k := by
        unfold dyadicDensity
        congr 1
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hiff : x ∈ A f ↔ x ∈ (D n (trunc f n) : Set ℕ) := by
          constructor
          · intro hxA
            obtain ⟨n', hxn'⟩ := Set.mem_iUnion.mp hxA
            have hne : n' = n := by
              by_contra hneq
              have hkneq : K n' ≠ K n := hK_mono.injective.ne hneq
              have hdisj := disjoint_dyadicBlock hkneq
              rw [hnk] at hdisj
              exact Finset.disjoint_left.mp hdisj (densityBlock_subset _ _ _ hxn') hx
            exact hne ▸ hxn'
          · intro hxn; exact Set.mem_iUnion.mpr ⟨n, hxn⟩
        by_cases hxn : x ∈ (D n (trunc f n) : Set ℕ) <;> simp [hiff, hxn]
      have hmul : (trunc f n + 1) * (n + 1) ≤ K n :=
        (Nat.mul_le_mul_right (n + 1) (htrunc_lt f n)).trans (hK_ge n)
      rw [heq_dens, ← hnk, dyadicDensity_densityBlock (Nat.succ_pos n) hmul]
      have hd := hN (n + 1) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
      exact hd
    · have hdisj : Disjoint (dyadicBlock k : Set ℕ) (A f) := by
        rw [Set.disjoint_left]
        intro x hxk hxA
        obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hxA
        have hkne : K n ≠ k := fun heq ↦ hex ⟨n, heq⟩
        exact Finset.disjoint_left.mp (disjoint_dyadicBlock hkne)
          (densityBlock_subset _ _ _ hxn) (Finset.mem_coe.mp hxk)
      rw [dyadicDensity_eq_zero_of_disjoint hdisj]
      exact hε
  let 𝒜 : Set (Set ℕ) := A '' ℱ
  have h𝒜I : 𝒜 ⊆ (asymptoticDensityIdeal : Set (Set ℕ)) := by
    rintro _ ⟨f, -, rfl⟩; exact hA_mem f
  obtain ⟨B, hBI, hBfin⟩ :=
    (lt_addStar_iff.mp hlt) 𝒜 h𝒜I (Cardinal.mk_image_le.trans hcard.le)
  have hBdyad : Tendsto (dyadicDensity B) atTop (𝓝 0) :=
    (hasAsymptoticDensity_zero_iff_dyadic B).mp (mem_asymptoticDensityIdeal_iff.mp hBI)
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hBdyad (1 / 2 : ℝ) (by norm_num)
  let N₀ : ℕ := K₀
  let S (n : ℕ) : Finset ℕ :=
    if n < N₀ then ∅ else (Finset.range (M n)).filter fun m ↦ (D n m : Set ℕ) ⊆ B
  have hS_slalom : SetTheory.IsSlalom (fun n : ℕ ↦ 2 ^ (n + 1)) S := by
    refine SetTheory.isSlalom_iff.mpr fun n ↦ ?_
    by_cases hn : n < N₀
    · simp [S, hn]
    · push Not at hn
      have hSn_eq : S n = (Finset.range (M n)).filter fun m ↦ (D n m : Set ℕ) ⊆ B := by
        simp [S, not_lt.mpr hn]
      have hTbound : ∀ m ∈ S n, (m + 1) * (n + 1) ≤ K n := by
        intro m hm
        rw [hSn_eq, Finset.mem_filter, Finset.mem_range] at hm
        exact (Nat.mul_le_mul_right (n + 1) hm.1).trans (hK_ge n)
      have hTK : (S n).card * (n + 1) ≤ K n := by
        have hcle : (S n).card ≤ M n := by
          rw [hSn_eq]
          exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range (M n))
        exact (Nat.mul_le_mul_right (n + 1) hcle).trans (hK_ge n)
      have hsubB : (((S n).biUnion (D n) : Finset ℕ) : Set ℕ) ⊆ B := by
        intro x hx
        obtain ⟨m, hmS, hxm⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
        rw [hSn_eq, Finset.mem_filter] at hmS
        exact hmS.2 hxm
      have hdens_lt : dyadicDensity B (K n) < 1 / 2 := by
        have hd := hK₀ (K n) (hn.trans (hK_mono.id_le n))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (dyadicDensity_nonneg B (K n))] at hd
        exact hd
      have hunion_lt : 1 - (1 - (1 / 2 : ℝ) ^ (n + 1)) ^ (S n).card < 1 / 2 := by
        rw [← dyadicDensity_biUnion_densityBlock (Nat.succ_pos n) (S n) hTbound hTK]
        exact (dyadicDensity_mono hsubB (K n)).trans_lt hdens_lt
      have hp1 : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      have hbern := one_sub_pow_mul_one_add_le_one hp1 (S n).card
      have hpos_fac : 0 < 1 + ((S n).card : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by positivity
      have hlt1 : ((S n).card : ℝ) * (1 / 2 : ℝ) ^ (n + 1) < 1 := by nlinarith
      have hinv : (1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) = 1 := by
        rw [← mul_pow]; norm_num
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      have hle_real : ((S n).card : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by nlinarith
      exact_mod_cast hle_real
  have hS_loc : SetTheory.IsLocalizedBy ℱ S := by
    refine SetTheory.isLocalizedBy_iff.mpr fun f hf ↦ ?_
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hg f hf)
    have hfin : (A f \ B).Finite := hBfin (A f) ⟨f, hf, rfl⟩
    let N₂ : ℕ := hfin.toFinset.sup id + 1
    refine eventually_atTop.mpr ⟨max N₀ (max N₁ N₂), fun n hn ↦ ?_⟩
    have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
    have hn1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hn2 : N₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hfn_lt : f n < M n := Nat.lt_succ_of_le (hN₁ n hn1)
    have htrunc_eq : trunc f n = f n := by simp [trunc, hfn_lt]
    simp only [S, not_lt.mpr hn0, ↓reduceIte, Finset.mem_filter, Finset.mem_range]
    refine ⟨hfn_lt, fun x hx ↦ ?_⟩
    by_contra hxB
    have hx_gt : n < x := by
      have hpow : 2 ^ (K n) ≤ x := (Finset.mem_Ico.mp (densityBlock_subset _ _ _ hx)).1
      have hkn : n ≤ K n := hK_mono.id_le n
      exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hkn Nat.lt_two_pow_self) hpow
    have hxA : x ∈ A f := Set.mem_iUnion.mpr ⟨n, htrunc_eq ▸ hx⟩
    have hx_le : x ≤ hfin.toFinset.sup id :=
      Finset.le_sup (f := id) (hfin.mem_toFinset.mpr ⟨hxA, hxB⟩)
    omega
  exact hnot (SetTheory.isSlalomLocalized_iff.mpr ⟨S, hS_slalom, hS_loc⟩)

/-- **Bartoszyński–Hrušák Localization Theorem for the Asymptotic Density-Zero Ideal**: for every
unbounded growth bound $h : \mathbb{N} \to \mathbb{N}$ with $h(n) \to \infty$,
$\mathrm{add}^*(\mathcal{I}_d) = \mathfrak{loc}(h)$. -/
theorem addStar_asymptoticDensityIdeal_eq_localizationNumber {h : ℕ → ℕ}
    (hh : Filter.Tendsto h .atTop .atTop) :
    addStar asymptoticDensityIdeal = (Cardinal.localizationNumber h : WithTop Cardinal.{0}) := by
  have h1 : Cardinal.localizationNumber h = Cardinal.localizationNumber (fun n : ℕ ↦ n + 1) :=
    Cardinal.localizationNumber_eq_of_tendsto_atTop hh tendsto_nat_succ_atTop
  have h2 : Cardinal.localizationNumber (fun n : ℕ ↦ 2 ^ (n + 1)) = Cardinal.localizationNumber h :=
    Cardinal.localizationNumber_eq_of_tendsto_atTop tendsto_two_pow_succ_atTop hh
  refine le_antisymm ?_ ?_
  · rw [← h2]; exact addStar_asymptoticDensityIdeal_le_localizationNumber
  · rw [h1]; exact localizationNumber_le_addStar_asymptoticDensityIdeal

end PaperLib.Order.Ideal
