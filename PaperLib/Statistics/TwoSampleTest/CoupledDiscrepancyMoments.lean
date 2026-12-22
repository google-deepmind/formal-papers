module

public import PaperLib.Statistics.TwoSampleTest.CoupledBernoulliPerm

/-!
# Moment Bounds for Hypergeometric Discrepancy Sums

Exact $L^2$ expectation bounds over the coupled permutation support `coupledPermSet N m b`
for linear vertex discrepancy sums and hollow symmetric quadratic discrepancy sums,
eliminating the naive factor-$N$ Cauchy–Schwarz blowup in de-Poissonization arguments:
1. **Linear discrepancy moment (`avg_sum_discrepancy_sq_le`)**: expresses the conditional
   second moment of $\sum_{u \in D(\mathbf{b}, \sigma)} h(u)$ via the first two descending
   factorial ratios and bounds it in terms of $d(\mathbf{b}) / |A(\mathbf{b})|$.
2. **Quadratic discrepancy moment (`avg_sum_sum_discrepancy_sq_le`)**: expands the conditional
   second moment of $\sum_{u, v \in D(\mathbf{b}, \sigma)} M_{uv}$ for hollow symmetric
   `M` over subsets of cardinality $2$, $3$, and $4$ and bounds it by
   $(d(\mathbf{b}) / |A(\mathbf{b})|)^2 (4 Q_2 + 4 Q_1 + Q_0)$.

## Main declarations

- `ProbabilityTheory.avg_sum_discrepancy_sq_le`,
  `ProbabilityTheory.avg_sum_sum_discrepancy_sq_le`.

## References

* Zexi Cai, Wenbo Fei, Doudou Zhou, *MATES: Multi-view Aggregated Two-Sample Test*,
  arXiv:2412.16684 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Real Set
open scoped BigOperators Finset

namespace ProbabilityTheory

section DiscrepancyMoments

variable {N : ℕ}

private lemma descFactorial_div_descFactorial_le_div_pow (d K : ℕ) (hdK : d ≤ K) (r : ℕ)
    (hrK : r ≤ K) :
    ((d.descFactorial r : ℝ) / (K.descFactorial r : ℝ)) ≤ ((d : ℝ) / (K : ℝ)) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrK_le : r ≤ K := Nat.le_of_succ_le hrK
    have hstep : ((d - r : ℕ) : ℝ) / ((K - r : ℕ) : ℝ) ≤ (d : ℝ) / (K : ℝ) := by
      rcases Nat.eq_zero_or_pos K with rfl | hKpos
      · omega
      · by_cases hdr : r ≤ d
        · have hKr : 0 < ((K - r : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < K - r)
          have hK0 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
          rw [div_le_div_iff₀ hKr hK0, Nat.cast_sub hdr, Nat.cast_sub hrK_le]
          have hKd : 0 ≤ (r : ℝ) * ((K : ℝ) - (d : ℝ)) := by
            have : (d : ℝ) ≤ (K : ℝ) := by exact_mod_cast hdK
            positivity
          linarith
        · have hd0 : d - r = 0 := by omega
          simp only [hd0, Nat.cast_zero, zero_div]; positivity
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ']
    push_cast
    rw [mul_div_mul_comm]
    exact mul_le_mul hstep (ih hrK_le) (by positivity) (by positivity)

private lemma sum_indicator_discrepancy_subset_eq {m : ℕ} (hm : m ≤ N) (b : Fin N → Bool)
    {T : Finset (Fin N)} (hT : T ⊆ coupledActiveSet N m b) :
    (#(coupledPermSet N m b) : ℝ)⁻¹ *
        ∑ σ ∈ coupledPermSet N m b, (if T ⊆ coupledDiscrepancySet N m b σ then (1 : ℝ) else 0) =
      ((coupledDiscrepancyCount N m b).descFactorial #T : ℝ) /
        ((#(coupledActiveSet N m b)).descFactorial #T : ℝ) := by
  have hsum : (∑ σ ∈ coupledPermSet N m b,
        if T ⊆ coupledDiscrepancySet N m b σ then (1 : ℝ) else 0) =
      (#((coupledPermSet N m b).filter fun σ ↦ T ⊆ coupledDiscrepancySet N m b σ) : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ by split_ifs <;> simp
  rw [hsum, inv_mul_eq_div, ratio_card_filter_subset_coupledDiscrepancySet_eq hm b hT]

/-- Exact $L^2$ expectation bound over `coupledPermSet N m b` for linear discrepancy sums
$\sum_{u \in D(\mathbf{b}, \sigma)} h(u)$ without Cauchy–Schwarz factor-$N$ blowup. -/
theorem avg_sum_discrepancy_sq_le {m : ℕ} (hm : m ≤ N) (b : Fin N → Bool) (h : Fin N → ℝ) :
    (#(coupledPermSet N m b) : ℝ)⁻¹ *
        ∑ σ ∈ coupledPermSet N m b,
          (∑ u ∈ coupledDiscrepancySet N m b σ, h u) ^ 2 ≤
      ((coupledDiscrepancyCount N m b : ℝ) / (#(coupledActiveSet N m b) : ℝ)) *
          (∑ u ∈ coupledActiveSet N m b, (h u) ^ 2) +
        ((coupledDiscrepancyCount N m b : ℝ) / (#(coupledActiveSet N m b) : ℝ)) ^ 2 *
          (∑ u ∈ coupledActiveSet N m b, h u) ^ 2 := by
  let A := coupledActiveSet N m b
  let S := coupledPermSet N m b
  let D := coupledDiscrepancySet N m b
  let p₁ : ℝ := ((coupledDiscrepancyCount N m b).descFactorial 1 : ℝ) / ((#A).descFactorial 1 : ℝ)
  let p₂ : ℝ := ((coupledDiscrepancyCount N m b).descFactorial 2 : ℝ) / ((#A).descFactorial 2 : ℝ)
  have hexp (σ : Equiv.Perm (Fin N)) :
      (∑ u ∈ D σ, h u) ^ 2 =
        (∑ u ∈ A, (h u) ^ 2 * (if {u} ⊆ D σ then (1 : ℝ) else 0)) +
          ∑ u ∈ A, ∑ v ∈ A.erase u, h u * h v * (if {u, v} ⊆ D σ then (1 : ℝ) else 0) := by
    have hD : (∑ u ∈ D σ, h u) = ∑ u ∈ A, h u * (if u ∈ D σ then (1 : ℝ) else 0) := by
      have hite (u : Fin N) : h u * (if u ∈ D σ then (1 : ℝ) else 0) =
          if u ∈ D σ then h u else 0 := by split_ifs <;> ring
      simp_rw [hite]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by
        ext u
        simp only [Finset.mem_filter]
        exact ⟨fun hu ↦ ⟨coupledDiscrepancySet_subset_coupledActiveSet N m b σ hu, hu⟩,
          fun h ↦ h.2⟩) (fun _ _ ↦ rfl)
    rw [hD, sq, Finset.sum_mul]
    have hsplit : (∑ u ∈ A, (h u * (if u ∈ D σ then (1 : ℝ) else 0)) *
        ∑ v ∈ A, h v * (if v ∈ D σ then (1 : ℝ) else 0)) =
        ∑ u ∈ A, ∑ v ∈ A,
          (h u * h v) * ((if u ∈ D σ then (1 : ℝ) else 0) *
            (if v ∈ D σ then (1 : ℝ) else 0)) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hsplit]
    have hdiag_off (u : Fin N) (hu : u ∈ A) :
        (∑ v ∈ A, (h u * h v) * ((if u ∈ D σ then (1 : ℝ) else 0) *
            (if v ∈ D σ then (1 : ℝ) else 0))) =
          (h u) ^ 2 * (if {u} ⊆ D σ then (1 : ℝ) else 0) +
            ∑ v ∈ A.erase u, h u * h v * (if {u, v} ⊆ D σ then (1 : ℝ) else 0) := by
      rw [← Finset.add_sum_erase _ _ hu]
      congr 1
      · by_cases hmem : u ∈ D σ <;> simp [hmem, sq]
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases h1 : u ∈ D σ <;> by_cases h2 : v ∈ D σ <;>
          simp [h1, h2, Finset.insert_subset_iff]
    rw [Finset.sum_congr rfl hdiag_off, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun σ _ ↦ hexp σ), Finset.sum_add_distrib, mul_add]
  have h1_eq : (#S : ℝ)⁻¹ * ∑ σ ∈ S, ∑ u ∈ A, (h u) ^ 2 * (if {u} ⊆ D σ then (1 : ℝ) else 0) =
      p₁ * ∑ u ∈ A, (h u) ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm (u : Fin N) (hu : u ∈ A) :
        (#S : ℝ)⁻¹ * ∑ σ ∈ S, (h u) ^ 2 * (if {u} ⊆ D σ then (1 : ℝ) else 0) =
          p₁ * (h u) ^ 2 := by
      rw [← Finset.mul_sum, mul_left_comm,
        sum_indicator_discrepancy_subset_eq hm b (Finset.singleton_subset_iff.mpr hu)]
      dsimp only [p₁, A]
      rw [Finset.card_singleton, Nat.descFactorial_one, Nat.descFactorial_one, mul_comm]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have h2_eq : (#S : ℝ)⁻¹ * ∑ σ ∈ S, ∑ u ∈ A, ∑ v ∈ A.erase u,
        h u * h v * (if {u, v} ⊆ D σ then (1 : ℝ) else 0) =
      p₂ * ((∑ u ∈ A, h u) ^ 2 - ∑ u ∈ A, (h u) ^ 2) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm (u : Fin N) (hu : u ∈ A) :
        (#S : ℝ)⁻¹ * ∑ σ ∈ S, ∑ v ∈ A.erase u,
            h u * h v * (if {u, v} ⊆ D σ then (1 : ℝ) else 0) =
          p₂ * ∑ v ∈ A.erase u, h u * h v := by
      rw [Finset.sum_comm, Finset.mul_sum]
      have hinner (v : Fin N) (hv : v ∈ A.erase u) :
          (#S : ℝ)⁻¹ * ∑ σ ∈ S, h u * h v * (if {u, v} ⊆ D σ then (1 : ℝ) else 0) =
            p₂ * (h u * h v) := by
        rw [← Finset.mul_sum, mul_left_comm]
        have hsub : ({u, v} : Finset (Fin N)) ⊆ A :=
          Finset.insert_subset_iff.mpr
            ⟨hu, Finset.singleton_subset_iff.mpr (Finset.mem_erase.mp hv).2⟩
        have hratio := sum_indicator_discrepancy_subset_eq hm b hsub
        have hcard2 : #({u, v} : Finset (Fin N)) = 2 :=
          Finset.card_pair (Finset.mem_erase.mp hv).1.symm
        rw [hcard2] at hratio
        rw [hratio]; dsimp only [p₂]; ring
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    have hsub_sq : (∑ u ∈ A, ∑ v ∈ A.erase u, h u * h v) =
        (∑ u ∈ A, h u) ^ 2 - ∑ u ∈ A, (h u) ^ 2 := by
      have hexpA (u : Fin N) (hu : u ∈ A) :
          (∑ v ∈ A.erase u, h u * h v) = (∑ v ∈ A, h u * h v) - (h u) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ hu, sq]; ring
      rw [Finset.sum_congr rfl hexpA, Finset.sum_sub_distrib]
      congr 1
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [Finset.mul_sum]
    rw [hsub_sq]
  rw [h1_eq, h2_eq]
  have hp1_le : p₁ ≤ (coupledDiscrepancyCount N m b : ℝ) / (#A : ℝ) := by
    by_cases hA0 : #A = 0
    · simp [p₁, hA0]
    · exact descFactorial_div_descFactorial_le_div_pow (coupledDiscrepancyCount N m b) (#A)
        (coupledDiscrepancyCount_le_card_coupledActiveSet hm b) 1 (by omega) |>.trans_eq (pow_one _)
  have hp2_nn : 0 ≤ p₂ := by dsimp only [p₂]; positivity
  have hp2_le : p₂ ≤ ((coupledDiscrepancyCount N m b : ℝ) / (#A : ℝ)) ^ 2 := by
    by_cases hA2 : 2 ≤ #A
    · exact descFactorial_div_descFactorial_le_div_pow (coupledDiscrepancyCount N m b) (#A)
        (coupledDiscrepancyCount_le_card_coupledActiveSet hm b) 2 hA2
    · have hzero : (#A).descFactorial 2 = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      dsimp only [p₂]; rw [hzero]; simp only [Nat.cast_zero, div_zero]; positivity
  have hsplit : p₁ * (∑ u ∈ A, (h u) ^ 2) + p₂ * ((∑ u ∈ A, h u) ^ 2 - ∑ u ∈ A, (h u) ^ 2) =
      (p₁ - p₂) * (∑ u ∈ A, (h u) ^ 2) + p₂ * (∑ u ∈ A, h u) ^ 2 := by ring
  rw [hsplit]
  have hsum_sq_nn : 0 ≤ ∑ u ∈ A, (h u) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right hp2_le (sq_nonneg _))
  exact mul_le_mul_of_nonneg_right (by linarith) hsum_sq_nn

private lemma ind_subset_insert_right {N : ℕ} (D : Finset (Fin N)) (u v r l : Fin N) :
    (if u ∈ D then (1 : ℝ) else 0) * (if v ∈ D then (1 : ℝ) else 0) *
        ((if r ∈ D then (1 : ℝ) else 0) * (if l ∈ D then (1 : ℝ) else 0)) =
      if ({u, v, r, l} : Finset (Fin N)) ⊆ D then 1 else 0 := by
  by_cases hu : u ∈ D <;> by_cases hv : v ∈ D <;>
    by_cases hr : r ∈ D <;> by_cases hl : l ∈ D <;>
    simp [hu, hv, hr, hl, Finset.insert_subset_iff]

/-- Exact $L^2$ expectation bound over `coupledPermSet N m b` for hollow symmetric quadratic
discrepancy sums $\sum_{u, v \in D(\mathbf{b}, \sigma)} M_{uv}$. -/
theorem avg_sum_sum_discrepancy_sq_le {m : ℕ} (hm : m ≤ N) (b : Fin N → Bool)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM_symm : M.IsSymm) (hM_hollow : IsHollowMatrix M) :
    (#(coupledPermSet N m b) : ℝ)⁻¹ *
        ∑ σ ∈ coupledPermSet N m b,
          (∑ u ∈ coupledDiscrepancySet N m b σ,
            ∑ v ∈ coupledDiscrepancySet N m b σ, M u v) ^ 2 ≤
      ((coupledDiscrepancyCount N m b : ℝ) / (#(coupledActiveSet N m b) : ℝ)) ^ 2 *
        (4 * (∑ u ∈ coupledActiveSet N m b, ∑ v ∈ coupledActiveSet N m b, (M u v) ^ 2) +
          4 * (∑ u ∈ coupledActiveSet N m b, (∑ v ∈ coupledActiveSet N m b, M u v) ^ 2) +
          (∑ u ∈ coupledActiveSet N m b, ∑ v ∈ coupledActiveSet N m b, M u v) ^ 2) := by
  let A := coupledActiveSet N m b
  let S := coupledPermSet N m b
  let D := coupledDiscrepancySet N m b
  let d := coupledDiscrepancyCount N m b
  let p₂ : ℝ := (d.descFactorial 2 : ℝ) / ((#A).descFactorial 2 : ℝ)
  let p₃ : ℝ := (d.descFactorial 3 : ℝ) / ((#A).descFactorial 3 : ℝ)
  let p₄ : ℝ := (d.descFactorial 4 : ℝ) / ((#A).descFactorial 4 : ℝ)
  let Q₂ : ℝ := ∑ u ∈ A, ∑ v ∈ A, (M u v) ^ 2
  let Q₁ : ℝ := ∑ u ∈ A, (∑ v ∈ A, M u v) ^ 2
  let Q₀ : ℝ := (∑ u ∈ A, ∑ v ∈ A, M u v) ^ 2
  have hQ₂_eq : Q₂ = ∑ u ∈ A, ∑ v ∈ A.erase u, (M u v) ^ 2 := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [← Finset.add_sum_erase _ _ hu, hM_hollow u, zero_pow two_ne_zero, zero_add]
  have hrow_eq (u : Fin N) (hu : u ∈ A) : (∑ v ∈ A, M u v) = ∑ v ∈ A.erase u, M u v := by
    rw [← Finset.add_sum_erase _ _ hu, hM_hollow u, zero_add]
  have hQ₀_linear : (∑ u ∈ A, ∑ v ∈ A, M u v) = ∑ u ∈ A, ∑ v ∈ A.erase u, M u v :=
    Finset.sum_congr rfl fun u hu ↦ hrow_eq u hu
  let ind (σ : Equiv.Perm (Fin N)) (T : Finset (Fin N)) : ℝ :=
    if T ⊆ D σ then 1 else 0
  have hdouble (σ : Equiv.Perm (Fin N)) :
      (∑ u ∈ D σ, ∑ v ∈ D σ, M u v) =
        ∑ u ∈ A, ∑ v ∈ A.erase u, M u v * ind σ {u, v} := by
    have hDA : D σ ⊆ A := coupledDiscrepancySet_subset_coupledActiveSet N m b σ
    have houter : (∑ u ∈ D σ, ∑ v ∈ D σ, M u v) =
        ∑ u ∈ A, (if u ∈ D σ then (1 : ℝ) else 0) * ∑ v ∈ D σ, M u v := by
      have hite (u : Fin N) :
          (if u ∈ D σ then (1 : ℝ) else 0) * (∑ v ∈ D σ, M u v) =
            if u ∈ D σ then ∑ v ∈ D σ, M u v else 0 := by split_ifs <;> simp
      simp_rw [hite]
      rw [← Finset.sum_filter]
      have hf : A.filter (fun u ↦ u ∈ D σ) = D σ := by
        ext u; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun hu ↦ ⟨hDA hu, hu⟩⟩
      rw [hf]
    rw [houter]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hinner : (∑ v ∈ D σ, M u v) =
        ∑ v ∈ A.erase u, (if v ∈ D σ then (1 : ℝ) else 0) * M u v := by
      have hf : (A.erase u).filter (fun v ↦ v ∈ D σ) = (D σ).erase u := by
        ext v; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨hne, _⟩, hvD⟩ ↦ ⟨hne, hvD⟩, fun ⟨hne, hvD⟩ ↦ ⟨⟨hne, hDA hvD⟩, hvD⟩⟩
      have hD_erase : (∑ v ∈ D σ, M u v) = ∑ v ∈ (D σ).erase u, M u v := by
        by_cases huD : u ∈ D σ
        · rw [← Finset.add_sum_erase _ _ huD, hM_hollow u, zero_add]
        · rw [Finset.erase_eq_of_notMem huD]
      rw [hD_erase, ← hf, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ by by_cases hvD : v ∈ D σ <;> simp [hvD]
    rw [hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huD : u ∈ D σ <;> by_cases hvD : v ∈ D σ <;>
      simp [ind, huD, hvD, Finset.insert_subset_iff]
  have hsq_exp (σ : Equiv.Perm (Fin N)) :
      (∑ u ∈ D σ, ∑ v ∈ D σ, M u v) ^ 2 =
        ∑ u ∈ A, ∑ v ∈ A.erase u, ∑ r ∈ A, ∑ l ∈ A.erase r,
          M u v * M r l * ind σ {u, v, r, l} := by
    rw [hdouble σ, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hind2 : ind σ {u, v} * ind σ {r, l} = ind σ {u, v, r, l} := by
      have heq1 : ind σ {u, v} = (if u ∈ D σ then (1 : ℝ) else 0) *
          (if v ∈ D σ then (1 : ℝ) else 0) := by
        by_cases hu : u ∈ D σ <;> by_cases hv : v ∈ D σ <;>
          simp [ind, hu, hv, Finset.insert_subset_iff]
      have heq2 : ind σ {r, l} = (if r ∈ D σ then (1 : ℝ) else 0) *
          (if l ∈ D σ then (1 : ℝ) else 0) := by
        by_cases hr : r ∈ D σ <;> by_cases hl : l ∈ D σ <;>
          simp [ind, hr, hl, Finset.insert_subset_iff]
      rw [heq1, heq2]
      dsimp only [ind]
      exact ind_subset_insert_right (D σ) u v r l
    rw [← hind2]; ring
  have hsplit_inner (σ : Equiv.Perm (Fin N)) (u : Fin N) (hu : u ∈ A)
      (v : Fin N) (hv : v ∈ A.erase u) :
      (∑ r ∈ A, ∑ l ∈ A.erase r, M u v * M r l * ind σ {u, v, r, l}) =
        2 * (M u v) ^ 2 * ind σ {u, v} +
          (M u v * ∑ l ∈ (A.erase u).erase v, M u l * ind σ {u, v, l} +
            M u v * ∑ r ∈ (A.erase u).erase v, M r u * ind σ {u, v, r} +
            M u v * ∑ l ∈ (A.erase u).erase v, M v l * ind σ {u, v, l} +
            M u v * ∑ r ∈ (A.erase u).erase v, M r v * ind σ {u, v, r}) +
          ∑ r ∈ (A.erase u).erase v, ∑ l ∈ ((A.erase u).erase v).erase r,
            M u v * M r l * ind σ {u, v, r, l} := by
    have huv : v ≠ u := (Finset.mem_erase.mp hv).1
    have hvA : v ∈ A := (Finset.mem_erase.mp hv).2
    have hu_ev : u ∈ A.erase v := Finset.mem_erase.mpr ⟨huv.symm, hu⟩
    have hB_comm : (A.erase v).erase u = (A.erase u).erase v := Finset.erase_right_comm
    have set_uvuv : ({u, v, u, v} : Finset (Fin N)) = {u, v} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have set_uvvu : ({u, v, v, u} : Finset (Fin N)) = {u, v} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have set_uvul (l : Fin N) : ({u, v, u, l} : Finset (Fin N)) = {u, v, l} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have set_uvvl (l : Fin N) : ({u, v, v, l} : Finset (Fin N)) = {u, v, l} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have set_uvru (r : Fin N) : ({u, v, r, u} : Finset (Fin N)) = {u, v, r} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have set_uvrv (r : Fin N) : ({u, v, r, v} : Finset (Fin N)) = {u, v, r} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hsplit_r := (Finset.add_sum_erase A
      (fun r ↦ ∑ l ∈ A.erase r, M u v * M r l * ind σ {u, v, r, l}) hu).symm
    have hsplit_r2 := (Finset.add_sum_erase (A.erase u)
      (fun r ↦ ∑ l ∈ A.erase r, M u v * M r l * ind σ {u, v, r, l}) hv).symm
    have hru_piece : (∑ l ∈ A.erase u, M u v * M u l * ind σ {u, v, u, l}) =
        (M u v) ^ 2 * ind σ {u, v} +
          M u v * ∑ l ∈ (A.erase u).erase v, M u l * ind σ {u, v, l} := by
      rw [← Finset.add_sum_erase _ _ hv, set_uvuv, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [set_uvul l]; ring
    have hrv_piece : (∑ l ∈ A.erase v, M u v * M v l * ind σ {u, v, v, l}) =
        (M u v) ^ 2 * ind σ {u, v} +
          M u v * ∑ l ∈ (A.erase u).erase v, M v l * ind σ {u, v, l} := by
      rw [← Finset.add_sum_erase _ _ hu_ev, set_uvvu, hB_comm, Finset.mul_sum]
      congr 1
      · rw [hM_symm.apply u v]; ring
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [set_uvvl l]; ring
    have hrest_piece (r : Fin N) (hr : r ∈ (A.erase u).erase v) :
        (∑ l ∈ A.erase r, M u v * M r l * ind σ {u, v, r, l}) =
          M u v * M r u * ind σ {u, v, r} + M u v * M r v * ind σ {u, v, r} +
            ∑ l ∈ ((A.erase u).erase v).erase r, M u v * M r l * ind σ {u, v, r, l} := by
      have hrv : r ≠ v := (Finset.mem_erase.mp hr).1
      have hru : r ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      have hu_r : u ∈ A.erase r := Finset.mem_erase.mpr ⟨hru.symm, hu⟩
      have hv_ru : v ∈ (A.erase r).erase u :=
        Finset.mem_erase.mpr ⟨huv, Finset.mem_erase.mpr ⟨hrv.symm, hvA⟩⟩
      have hset_eq : ((A.erase r).erase u).erase v = ((A.erase u).erase v).erase r := by
        ext x; simp only [Finset.mem_erase]; tauto
      rw [← Finset.add_sum_erase _ _ hu_r, ← Finset.add_sum_erase _ _ hv_ru, hset_eq,
        set_uvru r, set_uvrv r]
      ring
    rw [hsplit_r, hsplit_r2, hru_piece, hrv_piece, Finset.sum_congr rfl hrest_piece]
    simp only [Finset.sum_add_distrib]
    have hmul_ru : (∑ r ∈ (A.erase u).erase v, M u v * M r u * ind σ {u, v, r}) =
        M u v * ∑ r ∈ (A.erase u).erase v, M r u * ind σ {u, v, r} := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hmul_rv : (∑ r ∈ (A.erase u).erase v, M u v * M r v * ind σ {u, v, r}) =
        M u v * ∑ r ∈ (A.erase u).erase v, M r v * ind σ {u, v, r} := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul_ru, hmul_rv]
    ring
  have hexpect_eq :
      (#S : ℝ)⁻¹ * ∑ σ ∈ S, (∑ u ∈ D σ, ∑ v ∈ D σ, M u v) ^ 2 =
        2 * p₂ * Q₂ + 4 * p₃ * (Q₁ - Q₂) + p₄ * (Q₀ - 4 * Q₁ + 2 * Q₂) := by
    have hterm_exp (σ : Equiv.Perm (Fin N)) :
        (∑ u ∈ D σ, ∑ v ∈ D σ, M u v) ^ 2 =
          (∑ u ∈ A, ∑ v ∈ A.erase u, 2 * (M u v) ^ 2 * ind σ {u, v}) +
            ((∑ u ∈ A, ∑ v ∈ A.erase u, ∑ l ∈ (A.erase u).erase v,
                M u v * M u l * ind σ {u, v, l}) +
              (∑ u ∈ A, ∑ v ∈ A.erase u, ∑ r ∈ (A.erase u).erase v,
                M u v * M r u * ind σ {u, v, r}) +
              (∑ u ∈ A, ∑ v ∈ A.erase u, ∑ l ∈ (A.erase u).erase v,
                M u v * M v l * ind σ {u, v, l}) +
              (∑ u ∈ A, ∑ v ∈ A.erase u, ∑ r ∈ (A.erase u).erase v,
                M u v * M r v * ind σ {u, v, r})) +
            ∑ u ∈ A, ∑ v ∈ A.erase u, ∑ r ∈ (A.erase u).erase v,
              ∑ l ∈ ((A.erase u).erase v).erase r, M u v * M r l * ind σ {u, v, r, l} := by
      rw [hsq_exp σ]
      have h1 : ∀ u ∈ A,
          (∑ v ∈ A.erase u, ∑ r ∈ A, ∑ l ∈ A.erase r, M u v * M r l * ind σ {u, v, r, l}) =
            (∑ v ∈ A.erase u, 2 * (M u v) ^ 2 * ind σ {u, v}) +
              ((∑ v ∈ A.erase u, ∑ l ∈ (A.erase u).erase v, M u v * M u l * ind σ {u, v, l}) +
                (∑ v ∈ A.erase u, ∑ r ∈ (A.erase u).erase v, M u v * M r u * ind σ {u, v, r}) +
                (∑ v ∈ A.erase u, ∑ l ∈ (A.erase u).erase v, M u v * M v l * ind σ {u, v, l}) +
                (∑ v ∈ A.erase u, ∑ r ∈ (A.erase u).erase v, M u v * M r v * ind σ {u, v, r})) +
              ∑ v ∈ A.erase u, ∑ r ∈ (A.erase u).erase v,
                ∑ l ∈ ((A.erase u).erase v).erase r, M u v * M r l * ind σ {u, v, r, l} := by
        intro u hu
        have hcongr_v : (∑ v ∈ A.erase u, ∑ r ∈ A, ∑ l ∈ A.erase r,
              M u v * M r l * ind σ {u, v, r, l}) =
            ∑ v ∈ A.erase u, (2 * (M u v) ^ 2 * ind σ {u, v} +
              (M u v * ∑ l ∈ (A.erase u).erase v, M u l * ind σ {u, v, l} +
                M u v * ∑ r ∈ (A.erase u).erase v, M r u * ind σ {u, v, r} +
                M u v * ∑ l ∈ (A.erase u).erase v, M v l * ind σ {u, v, l} +
                M u v * ∑ r ∈ (A.erase u).erase v, M r v * ind σ {u, v, r}) +
              ∑ r ∈ (A.erase u).erase v, ∑ l ∈ ((A.erase u).erase v).erase r,
                M u v * M r l * ind σ {u, v, r, l}) :=
          Finset.sum_congr rfl fun v hv ↦ hsplit_inner σ u hu v hv
        rw [hcongr_v]
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
        have hm1 : ∀ x ∈ A.erase u, (∑ l ∈ (A.erase u).erase x, M u x * (M u l * ind σ {u, x, l})) =
            ∑ l ∈ (A.erase u).erase x, M u x * M u l * ind σ {u, x, l} :=
          fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        have hm2 : ∀ x ∈ A.erase u, (∑ r ∈ (A.erase u).erase x, M u x * (M r u * ind σ {u, x, r})) =
            ∑ r ∈ (A.erase u).erase x, M u x * M r u * ind σ {u, x, r} :=
          fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        have hm3 : ∀ x ∈ A.erase u, (∑ l ∈ (A.erase u).erase x, M u x * (M x l * ind σ {u, x, l})) =
            ∑ l ∈ (A.erase u).erase x, M u x * M x l * ind σ {u, x, l} :=
          fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        have hm4 : ∀ x ∈ A.erase u, (∑ r ∈ (A.erase u).erase x, M u x * (M r x * ind σ {u, x, r})) =
            ∑ r ∈ (A.erase u).erase x, M u x * M r x * ind σ {u, x, r} :=
          fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [Finset.sum_congr rfl hm1, Finset.sum_congr rfl hm2,
          Finset.sum_congr rfl hm3, Finset.sum_congr rfl hm4]
      rw [Finset.sum_congr rfl h1]
      simp only [Finset.sum_add_distrib]
    simp_rw [hterm_exp, Finset.sum_add_distrib]
    simp only [mul_add]
    have h2_avg : (#S : ℝ)⁻¹ * ∑ σ ∈ S, ∑ u ∈ A, ∑ v ∈ A.erase u,
        2 * (M u v) ^ 2 * ind σ {u, v} = 2 * p₂ * Q₂ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      have hu_term (u : Fin N) (hu : u ∈ A) :
          (#S : ℝ)⁻¹ * ∑ σ ∈ S, ∑ v ∈ A.erase u, 2 * (M u v) ^ 2 * ind σ {u, v} =
            2 * p₂ * ∑ v ∈ A.erase u, (M u v) ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]
        have hv_term (v : Fin N) (hv : v ∈ A.erase u) :
            (#S : ℝ)⁻¹ * ∑ σ ∈ S, 2 * (M u v) ^ 2 * ind σ {u, v} =
              2 * p₂ * (M u v) ^ 2 := by
          rw [← Finset.mul_sum, mul_left_comm]
          have hsub : ({u, v} : Finset (Fin N)) ⊆ A :=
            Finset.insert_subset_iff.mpr
              ⟨hu, Finset.singleton_subset_iff.mpr (Finset.mem_erase.mp hv).2⟩
          have hrat := sum_indicator_discrepancy_subset_eq hm b hsub
          have hc2 : #({u, v} : Finset (Fin N)) = 2 :=
            Finset.card_pair (Finset.mem_erase.mp hv).1.symm
          rw [hc2] at hrat
          dsimp only [ind] at ⊢
          rw [hrat]; dsimp only [p₂]; ring
        rw [Finset.sum_congr rfl hv_term, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hu_term, ← Finset.mul_sum, ← hQ₂_eq]
    have h3_avg (F : Fin N → Fin N → Fin N → ℝ) :
        (#S : ℝ)⁻¹ * ∑ σ ∈ S, ∑ u ∈ A, ∑ v ∈ A.erase u, ∑ x ∈ (A.erase u).erase v,
          F u v x * ind σ {u, v, x} =
        p₃ * ∑ u ∈ A, ∑ v ∈ A.erase u, ∑ x ∈ (A.erase u).erase v, F u v x := by
      rw [Finset.sum_comm, Finset.mul_sum]
      have hu_term (u : Fin N) (hu : u ∈ A) :
          (#S : ℝ)⁻¹ * ∑ σ ∈ S, ∑ v ∈ A.erase u, ∑ x ∈ (A.erase u).erase v,
              F u v x * ind σ {u, v, x} =
            p₃ * ∑ v ∈ A.erase u, ∑ x ∈ (A.erase u).erase v, F u v x := by
        rw [Finset.sum_comm, Finset.mul_sum]
        have hv_term (v : Fin N) (hv : v ∈ A.erase u) :
            (#S : ℝ)⁻¹ * ∑ σ ∈ S, ∑ x ∈ (A.erase u).erase v, F u v x * ind σ {u, v, x} =
              p₃ * ∑ x ∈ (A.erase u).erase v, F u v x := by
          rw [Finset.sum_comm, Finset.mul_sum]
          have hx_term (x : Fin N) (hx : x ∈ (A.erase u).erase v) :
              (#S : ℝ)⁻¹ * ∑ σ ∈ S, F u v x * ind σ {u, v, x} = p₃ * F u v x := by
            have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
            have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            have hxA : x ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
            have hvA : v ∈ A := (Finset.mem_erase.mp hv).2
            have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
            have hsub : ({u, v, x} : Finset (Fin N)) ⊆ A :=
              Finset.insert_subset_iff.mpr ⟨hu, Finset.insert_subset_iff.mpr
                ⟨hvA, Finset.singleton_subset_iff.mpr hxA⟩⟩
            have hc3 : #({u, v, x} : Finset (Fin N)) = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [huv, hxu.symm]),
                Finset.card_pair hxv.symm]
            have hrat := sum_indicator_discrepancy_subset_eq hm b hsub
            rw [hc3] at hrat
            rw [← Finset.mul_sum, mul_left_comm]
            dsimp only [ind]
            rw [hrat]; dsimp only [p₃]; ring
          rw [Finset.sum_congr rfl hx_term, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl hv_term, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hu_term, ← Finset.mul_sum]
    have h4_avg :
        (#S : ℝ)⁻¹ * ∑ σ ∈ S, ∑ u ∈ A, ∑ v ∈ A.erase u, ∑ r ∈ (A.erase u).erase v,
          ∑ l ∈ ((A.erase u).erase v).erase r, M u v * M r l * ind σ {u, v, r, l} =
        p₄ * ∑ u ∈ A, ∑ v ∈ A.erase u, ∑ r ∈ (A.erase u).erase v,
          ∑ l ∈ ((A.erase u).erase v).erase r, M u v * M r l := by
      rw [Finset.sum_comm, Finset.mul_sum]
      have hu_term (u : Fin N) (hu : u ∈ A) :
          (#S : ℝ)⁻¹ * ∑ σ ∈ S, ∑ v ∈ A.erase u, ∑ r ∈ (A.erase u).erase v,
              ∑ l ∈ ((A.erase u).erase v).erase r, M u v * M r l * ind σ {u, v, r, l} =
            p₄ * ∑ v ∈ A.erase u, ∑ r ∈ (A.erase u).erase v,
              ∑ l ∈ ((A.erase u).erase v).erase r, M u v * M r l := by
        rw [Finset.sum_comm, Finset.mul_sum]
        have hv_term (v : Fin N) (hv : v ∈ A.erase u) :
            (#S : ℝ)⁻¹ * ∑ σ ∈ S, ∑ r ∈ (A.erase u).erase v,
                ∑ l ∈ ((A.erase u).erase v).erase r, M u v * M r l * ind σ {u, v, r, l} =
              p₄ * ∑ r ∈ (A.erase u).erase v,
                ∑ l ∈ ((A.erase u).erase v).erase r, M u v * M r l := by
          rw [Finset.sum_comm, Finset.mul_sum]
          have hr_term (r : Fin N) (hr : r ∈ (A.erase u).erase v) :
              (#S : ℝ)⁻¹ * ∑ σ ∈ S, ∑ l ∈ ((A.erase u).erase v).erase r,
                  M u v * M r l * ind σ {u, v, r, l} =
                p₄ * ∑ l ∈ ((A.erase u).erase v).erase r, M u v * M r l := by
            rw [Finset.sum_comm, Finset.mul_sum]
            have hl_term (l : Fin N) (hl : l ∈ ((A.erase u).erase v).erase r) :
                (#S : ℝ)⁻¹ * ∑ σ ∈ S, M u v * M r l * ind σ {u, v, r, l} =
                  p₄ * (M u v * M r l) := by
              have hlr : l ≠ r := (Finset.mem_erase.mp hl).1
              have hlv : l ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
              have hlu : l ≠ u :=
                (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2).1
              have hlA : l ∈ A :=
                (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2).2
              have hrv : r ≠ v := (Finset.mem_erase.mp hr).1
              have hru : r ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
              have hrA : r ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2
              have hvA : v ∈ A := (Finset.mem_erase.mp hv).2
              have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
              have hsub : ({u, v, r, l} : Finset (Fin N)) ⊆ A :=
                Finset.insert_subset_iff.mpr ⟨hu, Finset.insert_subset_iff.mpr
                  ⟨hvA, Finset.insert_subset_iff.mpr ⟨hrA, Finset.singleton_subset_iff.mpr hlA⟩⟩⟩
              have hc4 : #({u, v, r, l} : Finset (Fin N)) = 4 := by
                rw [Finset.card_insert_of_notMem (by simp [huv, hru.symm, hlu.symm]),
                  Finset.card_insert_of_notMem (by simp [hrv.symm, hlv.symm]),
                  Finset.card_pair hlr.symm]
              have hrat := sum_indicator_discrepancy_subset_eq hm b hsub
              rw [hc4] at hrat
              rw [← Finset.mul_sum, mul_left_comm]
              dsimp only [ind]
              rw [hrat]; dsimp only [p₄]; ring
            rw [Finset.sum_congr rfl hl_term, ← Finset.mul_sum]
          rw [Finset.sum_congr rfl hr_term, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl hv_term, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hu_term, ← Finset.mul_sum]
    have hsum_3u : (∑ u ∈ A, ∑ v ∈ A.erase u, ∑ l ∈ (A.erase u).erase v, M u v * M u l) =
        Q₁ - Q₂ := by
      have h1 (u : Fin N) (hu : u ∈ A) :
          (∑ v ∈ A.erase u, ∑ l ∈ (A.erase u).erase v, M u v * M u l) =
            (∑ v ∈ A, M u v) ^ 2 - ∑ v ∈ A, (M u v) ^ 2 := by
        have hv_eq (v : Fin N) (hv : v ∈ A.erase u) :
            (∑ l ∈ (A.erase u).erase v, M u v * M u l) =
              M u v * (∑ l ∈ A, M u l) - (M u v) ^ 2 := by
          rw [← Finset.mul_sum, hrow_eq u hu,
            ← Finset.add_sum_erase (A.erase u) (fun l ↦ M u l) hv]
          ring
        rw [Finset.sum_congr rfl hv_eq, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hrow_eq u hu,
          sq, ← Finset.add_sum_erase A (fun v ↦ (M u v) ^ 2) hu, hM_hollow u, zero_pow two_ne_zero,
          zero_add]
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
    have hsum_3v : (∑ u ∈ A, ∑ v ∈ A.erase u, ∑ l ∈ (A.erase u).erase v, M u v * M v l) =
        Q₁ - Q₂ := by
      have hswap : (∑ u ∈ A, ∑ v ∈ A.erase u, ∑ l ∈ (A.erase u).erase v, M u v * M v l) =
          ∑ v ∈ A, ∑ u ∈ A.erase v, ∑ l ∈ (A.erase v).erase u, M v u * M v l := by
        have h1 : (∑ u ∈ A, ∑ v ∈ A.erase u, ∑ l ∈ (A.erase u).erase v, M u v * M v l) =
            ∑ u ∈ A, ∑ v ∈ A,
              if v = u then 0 else ∑ l ∈ (A.erase u).erase v, M u v * M v l := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [← Finset.add_sum_erase A (fun v ↦
            if v = u then 0 else ∑ l ∈ (A.erase u).erase v, M u v * M v l) hu]
          have h0 : (if u = u then (0 : ℝ) else ∑ l ∈ (A.erase u).erase u, M u u * M u l) = 0 := by
            simp
          rw [h0, zero_add]
          exact Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1]
        have h2 : (∑ v ∈ A, ∑ u ∈ A.erase v, ∑ l ∈ (A.erase v).erase u, M v u * M v l) =
            ∑ v ∈ A, ∑ u ∈ A,
              if u = v then 0 else ∑ l ∈ (A.erase v).erase u, M v u * M v l := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [← Finset.add_sum_erase A (fun u ↦
            if u = v then 0 else ∑ l ∈ (A.erase v).erase u, M v u * M v l) hv]
          have h0 : (if v = v then (0 : ℝ) else ∑ l ∈ (A.erase v).erase v, M v v * M v l) = 0 := by
            simp
          rw [h0, zero_add]
          exact Finset.sum_congr rfl fun u hu ↦ by simp [(Finset.mem_erase.mp hu).1]
        rw [h1, h2, Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases huv : v = u
        · subst huv; simp
        · simp only [huv, Ne.symm huv, ↓reduceIte, hM_symm.apply u v]
          rw [Finset.erase_right_comm]
      rw [hswap, hsum_3u]
    have hsum_3ru : (∑ u ∈ A, ∑ v ∈ A.erase u, ∑ r ∈ (A.erase u).erase v, M u v * M r u) =
        Q₁ - Q₂ := by
      have hcongr : (∑ u ∈ A, ∑ v ∈ A.erase u, ∑ r ∈ (A.erase u).erase v, M u v * M r u) =
          ∑ u ∈ A, ∑ v ∈ A.erase u, ∑ r ∈ (A.erase u).erase v, M u v * M u r :=
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
          Finset.sum_congr rfl fun r _ ↦ by rw [hM_symm.apply r u]
      rw [hcongr, hsum_3u]
    have hsum_3rv : (∑ u ∈ A, ∑ v ∈ A.erase u, ∑ r ∈ (A.erase u).erase v, M u v * M r v) =
        Q₁ - Q₂ := by
      have hcongr : (∑ u ∈ A, ∑ v ∈ A.erase u, ∑ r ∈ (A.erase u).erase v, M u v * M r v) =
          ∑ u ∈ A, ∑ v ∈ A.erase u, ∑ r ∈ (A.erase u).erase v, M u v * M v r :=
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
          Finset.sum_congr rfl fun r _ ↦ by rw [hM_symm.apply r v]
      rw [hcongr, hsum_3v]
    have hsum_4 :
        (∑ u ∈ A, ∑ v ∈ A.erase u, ∑ r ∈ (A.erase u).erase v,
          ∑ l ∈ ((A.erase u).erase v).erase r, M u v * M r l) =
        Q₀ - 4 * Q₁ + 2 * Q₂ := by
      let R (u : Fin N) : ℝ := ∑ l ∈ A, M u l
      let S_tot : ℝ := ∑ u ∈ A, R u
      have hinner_B (u : Fin N) (hu : u ∈ A) (v : Fin N) (hv : v ∈ A.erase u) :
          (∑ r ∈ (A.erase u).erase v, ∑ l ∈ ((A.erase u).erase v).erase r, M u v * M r l) =
            M u v * (S_tot - 2 * R u - 2 * R v + 2 * M u v) := by
        let B := (A.erase u).erase v
        have hr_eq (r : Fin N) (hr : r ∈ B) : (∑ l ∈ B.erase r, M r l) = R r - M r u - M r v := by
          have hBr := Finset.add_sum_erase B (fun l ↦ M r l) hr
          have hAu := Finset.add_sum_erase A (fun l ↦ M r l) hu
          have hAv := Finset.add_sum_erase (A.erase u) (fun l ↦ M r l) hv
          have hrr : M r r = 0 := hM_hollow r
          dsimp only [R, B] at *
          linarith
        have hB_sum : (∑ r ∈ B, ∑ l ∈ B.erase r, M r l) =
            S_tot - 2 * R u - 2 * R v + 2 * M u v := by
          rw [Finset.sum_congr rfl hr_eq, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
          have hBR : (∑ r ∈ B, R r) = S_tot - R u - R v := by
            have h := Finset.add_sum_erase A R hu
            have h2 := Finset.add_sum_erase (A.erase u) R hv
            dsimp only [S_tot, B]; linarith
          have hBu : (∑ r ∈ B, M r u) = R u - M u v := by
            have h1 := Finset.add_sum_erase A (fun r ↦ M r u) hu
            have h2 := Finset.add_sum_erase (A.erase u) (fun r ↦ M r u) hv
            have hsym : (∑ r ∈ A, M r u) = R u :=
              Finset.sum_congr rfl fun r _ ↦ hM_symm.apply u r
            rw [hM_hollow u, zero_add] at h1
            rw [hM_symm.apply u v] at h2
            dsimp only [B]; linarith
          have hBv : (∑ r ∈ B, M r v) = R v - M u v := by
            have h1 := Finset.add_sum_erase A (fun r ↦ M r v) hu
            have h2 := Finset.add_sum_erase (A.erase u) (fun r ↦ M r v) hv
            have hsym : (∑ r ∈ A, M r v) = R v :=
              Finset.sum_congr rfl fun r _ ↦ hM_symm.apply v r
            rw [hM_hollow v, zero_add] at h2
            dsimp only [B]; linarith
          rw [hBR, hBu, hBv]; ring
        simp_rw [← Finset.mul_sum]
        rw [hB_sum]
      have hcongr : (∑ u ∈ A, ∑ v ∈ A.erase u, ∑ r ∈ (A.erase u).erase v,
            ∑ l ∈ ((A.erase u).erase v).erase r, M u v * M r l) =
          ∑ u ∈ A, ∑ v ∈ A.erase u, M u v * (S_tot - 2 * R u - 2 * R v + 2 * M u v) :=
        Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ hinner_B u hu v hv
      rw [hcongr]
      have hterm_uv (u v : Fin N) :
          M u v * (S_tot - 2 * R u - 2 * R v + 2 * M u v) =
            S_tot * M u v - 2 * (M u v * R u) - 2 * (M u v * R v) + 2 * (M u v) ^ 2 := by ring
      simp_rw [hterm_uv, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hs0 : (∑ u ∈ A, ∑ v ∈ A.erase u, M u v) = S_tot := hQ₀_linear.symm
      have hs1u : (∑ u ∈ A, ∑ v ∈ A.erase u, M u v * R u) = Q₁ := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [← Finset.sum_mul, ← hrow_eq u hu, sq]
      have hs1v : (∑ u ∈ A, ∑ v ∈ A.erase u, M u v * R v) = Q₁ := by
        have hswap : (∑ u ∈ A, ∑ v ∈ A.erase u, M u v * R v) =
            ∑ v ∈ A, ∑ u ∈ A.erase v, M v u * R v := by
          have h1 : (∑ u ∈ A, ∑ v ∈ A.erase u, M u v * R v) =
              ∑ u ∈ A, ∑ v ∈ A, if v = u then 0 else M u v * R v :=
            Finset.sum_congr rfl fun u hu ↦ by
              rw [← Finset.add_sum_erase A (fun v ↦ if v = u then 0 else M u v * R v) hu]
              have h0 : (if u = u then (0 : ℝ) else M u u * R u) = 0 := by simp
              rw [h0, zero_add]
              exact Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1]
          have h2 : (∑ v ∈ A, ∑ u ∈ A.erase v, M v u * R v) =
              ∑ v ∈ A, ∑ u ∈ A, if u = v then 0 else M v u * R v :=
            Finset.sum_congr rfl fun v hv ↦ by
              rw [← Finset.add_sum_erase A (fun u ↦ if u = v then 0 else M v u * R v) hv]
              have h0 : (if v = v then (0 : ℝ) else M v v * R v) = 0 := by simp
              rw [h0, zero_add]
              exact Finset.sum_congr rfl fun u hu ↦ by simp [(Finset.mem_erase.mp hu).1]
          rw [h1, h2, Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases huv : v = u
          · subst huv; simp
          · simp only [huv, Ne.symm huv, ↓reduceIte, hM_symm.apply u v]
        rw [hswap, hs1u]
      rw [hs0, hs1u, hs1v, ← hQ₂_eq]
      dsimp only [Q₀, S_tot, R]
      ring
    rw [h2_avg, h3_avg (fun u v l ↦ M u v * M u l), h3_avg (fun u v r ↦ M u v * M r u),
      h3_avg (fun u v l ↦ M u v * M v l), h3_avg (fun u v r ↦ M u v * M r v), h4_avg,
      hsum_3u, hsum_3ru, hsum_3v, hsum_3rv, hsum_4]
    ring
  rw [hexpect_eq]
  have hp2_nn : 0 ≤ p₂ := by dsimp only [p₂]; positivity
  have hp3_nn : 0 ≤ p₃ := by dsimp only [p₃]; positivity
  have hp4_nn : 0 ≤ p₄ := by dsimp only [p₄]; positivity
  have hr_nn : 0 ≤ (d : ℝ) / (#A : ℝ) := by positivity
  have hr_le_one : (d : ℝ) / (#A : ℝ) ≤ 1 := by
    by_cases hA0 : #A = 0
    · simp [hA0]
    · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hA0)]
      exact_mod_cast coupledDiscrepancyCount_le_card_coupledActiveSet hm b
  have hp_le {r : ℕ} :
      ((d.descFactorial r : ℝ) / ((#A).descFactorial r : ℝ)) ≤ ((d : ℝ) / (#A : ℝ)) ^ r := by
    by_cases hAr : r ≤ #A
    · exact descFactorial_div_descFactorial_le_div_pow d (#A)
        (coupledDiscrepancyCount_le_card_coupledActiveSet hm b) r hAr
    · have hzero : (#A).descFactorial r = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [hzero]; simp only [Nat.cast_zero, div_zero]; positivity
  have hp2_le : p₂ ≤ ((d : ℝ) / (#A : ℝ)) ^ 2 := hp_le (r := 2)
  have hp3_le : p₃ ≤ ((d : ℝ) / (#A : ℝ)) ^ 2 :=
    (hp_le (r := 3)).trans (by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]
      exact mul_le_of_le_one_right (sq_nonneg _) hr_le_one)
  have hp4_le : p₄ ≤ ((d : ℝ) / (#A : ℝ)) ^ 2 :=
    (hp_le (r := 4)).trans (by
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
      exact mul_le_of_le_one_right (sq_nonneg _)
        (pow_le_one₀ hr_nn hr_le_one))
  have hp4_le_p3 : p₄ ≤ p₃ := by
    by_cases hA4 : 4 ≤ #A
    · dsimp only [p₄, p₃]
      rw [Nat.descFactorial_succ d 3, Nat.descFactorial_succ (#A) 3]
      push_cast
      rw [mul_div_mul_comm]
      have hfac_le : ((d - 3 : ℕ) : ℝ) / ((#A - 3 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (by omega : 0 < #A - 3))]
        have hdA : d ≤ #A := coupledDiscrepancyCount_le_card_coupledActiveSet hm b
        exact_mod_cast (by omega : d - 3 ≤ #A - 3)
      exact mul_le_of_le_one_left (by positivity) hfac_le
    · have hzero : (#A).descFactorial 4 = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [show p₄ = 0 by dsimp only [p₄]; rw [hzero]; simp]
      exact hp3_nn
  have hQ₂_nn : 0 ≤ Q₂ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQ₁_nn : 0 ≤ Q₁ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQ₀_nn : 0 ≤ Q₀ := sq_nonneg _
  have hrearr :
      2 * p₂ * Q₂ + 4 * p₃ * (Q₁ - Q₂) + p₄ * (Q₀ - 4 * Q₁ + 2 * Q₂) =
        (2 * p₂ - 4 * p₃ + 2 * p₄) * Q₂ + (4 * p₃ - 4 * p₄) * Q₁ + p₄ * Q₀ := by ring
  rw [hrearr]
  have hc2 : (2 * p₂ - 4 * p₃ + 2 * p₄) * Q₂ ≤
      4 * ((d : ℝ) / (#A : ℝ)) ^ 2 * Q₂ :=
    mul_le_mul_of_nonneg_right (by linarith) hQ₂_nn
  have hc1 : (4 * p₃ - 4 * p₄) * Q₁ ≤ 4 * ((d : ℝ) / (#A : ℝ)) ^ 2 * Q₁ :=
    mul_le_mul_of_nonneg_right (by linarith) hQ₁_nn
  have hc0 : p₄ * Q₀ ≤ ((d : ℝ) / (#A : ℝ)) ^ 2 * Q₀ :=
    mul_le_mul_of_nonneg_right hp4_le hQ₀_nn
  dsimp only [d, A, Q₂, Q₁, Q₀] at hc2 hc1 hc0 ⊢
  linarith

end DiscrepancyMoments

end ProbabilityTheory

end
