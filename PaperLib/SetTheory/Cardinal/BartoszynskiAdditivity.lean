module

public import PaperLib.Order.Filter.ClassicalIdeals
public import PaperLib.SetTheory.Cardinal.NullAdditivity

import PaperLib.SetTheory.Cardinal.BartoszynskiLocalization
import PaperLib.SetTheory.Cardinal.DensityIdealAdditivity

/-!
# Bartoszyński--Hrušák Additivity Theorems for Classical Tall $P$-Ideals

This module proves, unconditionally under standard Lean axioms, the Bartoszyński--Hrušák identities
equating the pseudo-union additivity `Order.Ideal.addStar` of the harmonic summable ideal
`Order.Ideal.harmonicSummableIdeal` ($\mathcal{I}_{1/n}$) and of the asymptotic density-zero ideal
`Order.Ideal.asymptoticDensityIdeal` ($\mathcal{I}_d$) with the Lebesgue null-ideal additivity
`Cardinal.addLebesgueNull` ($\mathrm{add}(\mathcal{N})$), alongside unconditional bounds, the
Continuum Hypothesis base case, hypothesis-sharpness counterexamples, and Cichoń's inequality
$\mathrm{add}(\mathcal{N}) \le \mathfrak{b}$:

1. **$P$-ideal dichotomy and harmonic-block bounds**:
   - `Order.Ideal.aleph_one_le_addStar_of_isPIdeal`: $\aleph_1 \le \mathrm{add}^*(\mathcal{I})$ for
     every $P$-ideal $\mathcal{I}$.
   - `Order.Ideal.addStar_eq_aleph0_of_not_isPIdeal`: $\mathrm{add}^*(\mathcal{I}) = \aleph_0$ for
     every non-$P$-ideal $\mathcal{I}$.
   - `Order.Ideal.addStar_harmonicSummableIdeal_le_boundingNumber`: dyadic harmonic-block proof
     that $\mathrm{add}^*(\mathcal{I}_{1/n}) \le \mathfrak{b}$.
   - `Order.Ideal.continuumHypothesis_imp_addStar_harmonicSummableIdeal_eq_addLebesgueNull`:
     direct Continuum Hypothesis base case proving $\mathrm{add}^*(\mathcal{I}_{1/n}) =
     \mathrm{add}(\mathcal{N}) = \aleph_1$ under `Cardinal.ContinuumHypothesis`.
   - `Order.Ideal.addStar_finite_nat_ne_addLebesgueNull` and
     `Order.Ideal.addStar_soleckiIdeal_ne_addLebesgueNull`: hypothesis-sharpness counterexamples
     refuting $\mathrm{add}^*(\mathcal{I}) = \mathrm{add}(\mathcal{N})$ when tallness is dropped
     ($\mathrm{Fin}(\mathbb{N})$ has $\mathrm{add}^* = \top$) or when the $P$-ideal hypothesis is
     dropped (Solecki's tall ideal $\mathcal{S}$ has $\mathrm{add}^*(\mathcal{S}) = \aleph_0$).
2. **Bartoszyński--Hrušák additivity identities and corollaries**:
   - `Order.Ideal.bartoszynski_addStar_harmonicSummableIdeal_eq_addLebesgueNull`:
     $\mathrm{add}^*(\mathcal{I}_{1/n}) = \mathrm{add}(\mathcal{N})$ (Bartoszyński, *Trans. Amer.
     Math. Soc.* **281** (1984), 209--213; Bartoszyński--Judah, *Set Theory: On the Structure of the
     Real Line*, A K Peters, 1995, Theorem 2.1.9; Hrušák, *Contemp. Math.* **533**, AMS, 2011,
     p. 38), proved via Bartoszyński's localization cardinal $\mathfrak{loc}(h)$.
   - `Order.Ideal.hrusak_addStar_asymptoticDensityIdeal_eq_addLebesgueNull`:
     $\mathrm{add}^*(\mathcal{I}_d) = \mathrm{add}(\mathcal{N})$ (Bartoszyński--Judah, *Set Theory:
     On the Structure of the Real Line*, A K Peters, 1995; Hrušák, *Contemp. Math.* **533**, AMS,
     2011, p. 38), proved via Bartoszyński's localization cardinal $\mathfrak{loc}(h)$.
   - `Cardinal.addLebesgueNull_le_boundingNumber`,
     `Order.Ideal.addStar_harmonicSummableIdeal_eq_addStar_asymptoticDensityIdeal`, and
     `Order.Ideal.addStar_asymptoticDensityIdeal_le_boundingNumber`.

## Main declarations

- `Order.Ideal.aleph_one_le_addStar_of_isPIdeal`,
  `Order.Ideal.addStar_eq_aleph0_of_not_isPIdeal`,
  `Order.Ideal.addStar_harmonicSummableIdeal_le_boundingNumber`,
  `Order.Ideal.continuumHypothesis_imp_addStar_harmonicSummableIdeal_eq_addLebesgueNull`,
  `Order.Ideal.addStar_finite_nat_eq_top`,
  `Order.Ideal.addStar_finite_nat_ne_addLebesgueNull`,
  `Order.Ideal.addStar_soleckiIdeal_eq_aleph0`,
  `Order.Ideal.addStar_soleckiIdeal_ne_addLebesgueNull`.
- `Order.Ideal.bartoszynski_addStar_harmonicSummableIdeal_eq_addLebesgueNull`,
  `Order.Ideal.hrusak_addStar_asymptoticDensityIdeal_eq_addLebesgueNull`.
- `Cardinal.addLebesgueNull_le_boundingNumber`,
  `Order.Ideal.addStar_harmonicSummableIdeal_eq_addStar_asymptoticDensityIdeal`,
  `Order.Ideal.addStar_asymptoticDensityIdeal_le_boundingNumber`.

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

universe u

open Filter Function Order Set Topology
open scoped Cardinal

namespace Order.Ideal

/-! ### 1. $P$-Ideal Dichotomy and Harmonic Block Bounds Under Standard Lean Axioms -/

/-- For every $P$-ideal `I` on `α`, `ℵ₁ ≤ addStar I`. -/
theorem aleph_one_le_addStar_of_isPIdeal {α : Type u} {I : Order.Ideal (Set α)}
    (hP : I.IsPIdeal) : (Cardinal.aleph 1 : WithTop Cardinal.{u}) ≤ addStar I := by
  rw [addStar_def]
  refine le_sInf ?_
  rintro _ ⟨𝒜, ⟨hsub, hex⟩, rfl⟩
  rw [WithTop.coe_le_coe, Cardinal.aleph_one_le_iff]
  by_contra! hle
  obtain ⟨B, hBI, hfin⟩ :=
    isPIdeal_iff_countable_subset.mp hP 𝒜 (Cardinal.le_aleph0_iff_set_countable.mp hle) hsub
  obtain ⟨A, hA, hinf⟩ := hex B hBI
  exact hinf (hfin A hA)

/-- For every ideal `I` on `α` that is not a $P$-ideal, `addStar I = ℵ₀`. -/
theorem addStar_eq_aleph0_of_not_isPIdeal {α : Type u} {I : Order.Ideal (Set α)}
    (hnP : ¬ I.IsPIdeal) : addStar I = Cardinal.aleph0 := by
  refine le_antisymm ?_ (aleph0_le_addStar I)
  rw [isPIdeal_iff] at hnP
  push Not at hnP
  obtain ⟨𝒜, h𝒜I, hno⟩ := hnP
  refine (addStar_le_of_forall_exists_diff_infinite (𝒜 := Set.range 𝒜) ?_ ?_).trans
    (WithTop.coe_le_coe.mpr (Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_range 𝒜)))
  · rintro _ ⟨n, rfl⟩; exact h𝒜I n
  · intro B hBI
    obtain ⟨n, hinf⟩ := hno B hBI
    exact ⟨𝒜 n, Set.mem_range_self n, hinf⟩

/-- Dyadic harmonic block `T(k, M) = [2^{M+k+1}, 2^{M+k+1} + 2^{M+1})` of length `2^{M+1}` at scale
`2^{M+k+1}`, whose harmonic weight lies in `[2^{-(k+1)}, 2^{-k}]` uniformly in `M`. -/
private def harmonicBlock (k M : ℕ) : Finset ℕ :=
  Finset.Ico (2 ^ (M + k + 1)) (2 ^ (M + k + 1) + 2 ^ (M + 1))

private lemma sum_harmonicBlock_le (k M : ℕ) :
    (∑ n ∈ harmonicBlock k M, (1 : ℝ) / ((n : ℝ) + 1)) ≤ (1 / 2 : ℝ) ^ k := by
  have ha_pos : (0 : ℝ) < ((2 ^ (M + k + 1) : ℕ) : ℝ) := by positivity
  calc
    (∑ n ∈ harmonicBlock k M, (1 : ℝ) / ((n : ℝ) + 1))
      ≤ ∑ _n ∈ harmonicBlock k M, (1 : ℝ) / ((2 ^ (M + k + 1) : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hle : (2 ^ (M + k + 1) : ℕ) ≤ n := (Finset.mem_Ico.mp hn).1
        have hlt : ((2 ^ (M + k + 1) : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
          exact_mod_cast hle.trans n.le_succ
        exact one_div_le_one_div_of_le ha_pos hlt
    _ = ((2 ^ (M + 1) : ℕ) : ℝ) / ((2 ^ (M + k + 1) : ℕ) : ℝ) := by
        simp [harmonicBlock, div_eq_mul_inv]
    _ = (1 / 2 : ℝ) ^ k := by
        push_cast
        have hpow : (2 : ℝ) ^ (M + k + 1) = (2 : ℝ) ^ (M + 1) * (2 : ℝ) ^ k := by
          rw [← pow_add, show (M + 1) + k = M + k + 1 by omega]
        rw [hpow]
        field_simp
        rw [← mul_pow]
        norm_num

private lemma le_sum_harmonicBlock (k M : ℕ) :
    (1 / 2 : ℝ) ^ (k + 1) ≤ ∑ n ∈ harmonicBlock k M, (1 : ℝ) / ((n : ℝ) + 1) := by
  calc
    (1 / 2 : ℝ) ^ (k + 1)
      = ((2 ^ (M + 1) : ℕ) : ℝ) / ((2 ^ (M + k + 2) : ℕ) : ℝ) := by
        push_cast
        have hpow : (2 : ℝ) ^ (M + k + 2) = (2 : ℝ) ^ (M + 1) * (2 : ℝ) ^ (k + 1) := by
          rw [← pow_add, show (M + 1) + (k + 1) = M + k + 2 by omega]
        rw [hpow]
        field_simp
        rw [← mul_pow]
        norm_num
    _ = ∑ _n ∈ harmonicBlock k M, (1 : ℝ) / ((2 ^ (M + k + 2) : ℕ) : ℝ) := by
        simp [harmonicBlock, div_eq_mul_inv]
    _ ≤ ∑ n ∈ harmonicBlock k M, (1 : ℝ) / ((n : ℝ) + 1) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn_lt : n < 2 ^ (M + k + 1) + 2 ^ (M + 1) := (Finset.mem_Ico.mp hn).2
        have hlen : 2 ^ (M + 1) ≤ 2 ^ (M + k + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hle_nat : n + 1 ≤ 2 ^ (M + k + 2) := by
          have : 2 ^ (M + k + 2) = 2 ^ (M + k + 1) + 2 ^ (M + k + 1) := by
            rw [show M + k + 2 = (M + k + 1) + 1 by omega, pow_succ]; omega
          omega
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        exact one_div_le_one_div_of_le hn_pos (by exact_mod_cast hle_nat)

private lemma blockUnion_mem_harmonicSummableIdeal (f : ℕ → ℕ) :
    (⋃ k : ℕ, (harmonicBlock k (f k + k) : Set ℕ)) ∈ harmonicSummableIdeal := by
  let A : Set ℕ := ⋃ k : ℕ, (harmonicBlock k (f k + k) : Set ℕ)
  rw [mem_harmonicSummableIdeal_iff]
  refine summable_of_sum_le (c := 2) (fun n ↦ indicator_nonneg (fun _ _ ↦ by positivity) n)
    fun s ↦ ?_
  let K : ℕ := s.sup id + 1
  have hcover : ∀ n ∈ s, n ∈ A → ∃ k ∈ Finset.range K, n ∈ harmonicBlock k (f k + k) := by
    intro n hns hnA
    obtain ⟨k, hnk⟩ := Set.mem_iUnion.mp hnA
    have hk_le : k ≤ n := by
      have hpow : 2 ^ ((f k + k) + k + 1) ≤ n := (Finset.mem_Ico.mp hnk).1
      have hk_lt : k < 2 ^ ((f k + k) + k + 1) :=
        Nat.lt_of_le_of_lt (by omega : k ≤ (f k + k) + k + 1) (Nat.lt_two_pow_self)
      omega
    have hn_sup : n ≤ s.sup id := Finset.le_sup (f := id) hns
    exact ⟨k, Finset.mem_range.mpr (by omega), hnk⟩
  have hpoint : ∀ n ∈ s, A.indicator (fun m ↦ (1 : ℝ) / ((m : ℝ) + 1)) n ≤
      ∑ k ∈ Finset.range K,
        (harmonicBlock k (f k + k) : Set ℕ).indicator (fun m ↦ (1 : ℝ) / ((m : ℝ) + 1)) n := by
    intro n hns
    by_cases hnA : n ∈ A
    · obtain ⟨k₀, hk₀K, hnk₀⟩ := hcover n hns hnA
      rw [Set.indicator_of_mem hnA]
      refine le_trans ?_ (Finset.single_le_sum
        (fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) n) hk₀K)
      rw [Set.indicator_of_mem (Finset.mem_coe.mpr hnk₀)]
    · rw [Set.indicator_of_notMem hnA]
      exact Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) n
  calc
    (∑ n ∈ s, A.indicator (fun m ↦ (1 : ℝ) / ((m : ℝ) + 1)) n)
      ≤ ∑ n ∈ s, ∑ k ∈ Finset.range K,
          (harmonicBlock k (f k + k) : Set ℕ).indicator (fun m ↦ (1 : ℝ) / ((m : ℝ) + 1)) n :=
        Finset.sum_le_sum hpoint
    _ = ∑ k ∈ Finset.range K, ∑ n ∈ s,
          (harmonicBlock k (f k + k) : Set ℕ).indicator (fun m ↦ (1 : ℝ) / ((m : ℝ) + 1)) n :=
        Finset.sum_comm
    _ ≤ ∑ k ∈ Finset.range K, ∑ n ∈ harmonicBlock k (f k + k), (1 : ℝ) / ((n : ℝ) + 1) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        calc
          (∑ n ∈ s, (harmonicBlock k (f k + k) : Set ℕ).indicator
              (fun m ↦ (1 : ℝ) / ((m : ℝ) + 1)) n)
            = ∑ n ∈ s ∩ harmonicBlock k (f k + k), (1 : ℝ) / ((n : ℝ) + 1) := by
                simp only [Set.indicator_apply, Finset.mem_coe, ← Finset.sum_filter]
                rw [Finset.filter_mem_eq_inter]
          _ ≤ ∑ n ∈ harmonicBlock k (f k + k), (1 : ℝ) / ((n : ℝ) + 1) :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
                  fun _ _ _ ↦ by positivity
    _ ≤ ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k :=
        Finset.sum_le_sum fun k _ ↦ sum_harmonicBlock_le k (f k + k)
    _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k :=
        (summable_geometric_two).sum_le_tsum (Finset.range K) (fun _ _ ↦ by positivity)
    _ = 2 := tsum_geometric_two

/-- Unconditional harmonic-block bound under standard Lean axioms:
`addStar harmonicSummableIdeal ≤ boundingNumber`. -/
theorem addStar_harmonicSummableIdeal_le_boundingNumber :
    addStar harmonicSummableIdeal ≤ (Cardinal.boundingNumber : WithTop Cardinal.{0}) := by
  by_contra! hlt
  have hdom : ∀ ℱ : Set (ℕ → ℕ), #ℱ ≤ Cardinal.boundingNumber →
      Topology.IsEventuallyBoundedSeq ℱ := by
    intro ℱ hℱ
    let 𝒜 : Set (Set ℕ) := (fun f : ℕ → ℕ ↦ ⋃ k : ℕ, (harmonicBlock k (f k + k) : Set ℕ)) '' ℱ
    have h𝒜I : 𝒜 ⊆ (harmonicSummableIdeal : Set (Set ℕ)) := by
      rintro _ ⟨f, -, rfl⟩; exact blockUnion_mem_harmonicSummableIdeal f
    obtain ⟨B, hBI, hBfin⟩ :=
      (lt_addStar_iff.mp hlt) 𝒜 h𝒜I (Cardinal.mk_image_le.trans hℱ)
    have hBsumm : Summable fun n : ℕ ↦ B.indicator (fun m ↦ (1 : ℝ) / ((m : ℝ) + 1)) n :=
      mem_harmonicSummableIdeal_iff.mp hBI
    have hexN : ∀ k : ℕ, ∃ N : ℕ, ∀ M ≥ N, ¬ ((harmonicBlock k M : Set ℕ) ⊆ B) := by
      intro k
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
      have htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
          B.indicator (fun m ↦ (1 : ℝ) / ((m : ℝ) + 1)) n) atTop
          (nhds (∑' n : ℕ, B.indicator (fun m ↦ (1 : ℝ) / ((m : ℝ) + 1)) n)) :=
        hBsumm.hasSum.tendsto_sum_nat
      rw [Metric.tendsto_atTop] at htend
      obtain ⟨N, hN⟩ := htend ((1 / 2 : ℝ) ^ (k + 1)) hpos
      refine ⟨N, fun M hMN hsub ↦ ?_⟩
      have hdisj : Disjoint (Finset.range N) (harmonicBlock k M) := by
        refine Finset.disjoint_left.mpr fun n hnRange hnBlk ↦ ?_
        have hnlt : n < N := Finset.mem_range.mp hnRange
        have hge : 2 ^ (M + k + 1) ≤ n := (Finset.mem_Ico.mp hnBlk).1
        have hMlt : M < 2 ^ (M + k + 1) :=
          Nat.lt_of_le_of_lt (by omega : M ≤ M + k + 1) Nat.lt_two_pow_self
        omega
      let S : Finset ℕ := Finset.range N ∪ harmonicBlock k M
      have hSle : (∑ n ∈ S, B.indicator (fun m ↦ (1 : ℝ) / ((m : ℝ) + 1)) n) ≤
          ∑' n : ℕ, B.indicator (fun m ↦ (1 : ℝ) / ((m : ℝ) + 1)) n :=
        hBsumm.sum_le_tsum S fun _ _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) _
      have hsplit : (∑ n ∈ S, B.indicator (fun m ↦ (1 : ℝ) / ((m : ℝ) + 1)) n) =
          (∑ n ∈ Finset.range N, B.indicator (fun m ↦ (1 : ℝ) / ((m : ℝ) + 1)) n) +
            ∑ n ∈ harmonicBlock k M, B.indicator (fun m ↦ (1 : ℝ) / ((m : ℝ) + 1)) n :=
        Finset.sum_union hdisj
      have hblk_eq : (∑ n ∈ harmonicBlock k M,
            B.indicator (fun m ↦ (1 : ℝ) / ((m : ℝ) + 1)) n) =
          ∑ n ∈ harmonicBlock k M, (1 : ℝ) / ((n : ℝ) + 1) :=
        Finset.sum_congr rfl fun n hn ↦ Set.indicator_of_mem (hsub hn) _
      have hblk_ge := le_sum_harmonicBlock k M
      have hdist := hN N le_rfl
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
    choose g hg using hexN
    refine Topology.isEventuallyBoundedSeq_iff.mpr ⟨g, fun f hf ↦ ?_⟩
    have hfinf : ((⋃ k : ℕ, (harmonicBlock k (f k + k) : Set ℕ)) \ B).Finite :=
      hBfin _ ⟨f, hf, rfl⟩
    let L : ℕ := hfinf.toFinset.sup id + 1
    refine eventually_atTop.mpr ⟨L, fun k hkL ↦ ?_⟩
    by_contra! hgfk
    refine hg k (f k + k) (by omega) fun n hn ↦ ?_
    by_contra hnB
    have hmem : n ∈ hfinf.toFinset := hfinf.mem_toFinset.mpr
      ⟨Set.mem_iUnion.mpr ⟨k, hn⟩, hnB⟩
    have hn_le : n ≤ hfinf.toFinset.sup id := Finset.le_sup (f := id) hmem
    have hk_lt : k < 2 ^ ((f k + k) + k + 1) :=
      Nat.lt_of_le_of_lt (by omega : k ≤ (f k + k) + k + 1) Nat.lt_two_pow_self
    have hge : 2 ^ ((f k + k) + k + 1) ≤ n := (Finset.mem_Ico.mp hn).1
    omega
  exact lt_irrefl Cardinal.boundingNumber
    (Cardinal.lt_boundingNumber_iff.mpr hdom)

/-- **Continuum Hypothesis Base Case (under standard Lean axioms)**: under
`Cardinal.ContinuumHypothesis`, `addStar harmonicSummableIdeal = addLebesgueNull` holds
unconditionally without invoking any external megatheorem. -/
theorem continuumHypothesis_imp_addStar_harmonicSummableIdeal_eq_addLebesgueNull
    (hch : Cardinal.ContinuumHypothesis) :
    addStar harmonicSummableIdeal = (Cardinal.addLebesgueNull : WithTop Cardinal.{0}) := by
  rw [hch.addLebesgueNull_eq_aleph_one]
  refine le_antisymm ?_ (aleph_one_le_addStar_of_isPIdeal isPIdeal_harmonicSummableIdeal)
  exact addStar_harmonicSummableIdeal_le_boundingNumber.trans_eq
    (WithTop.coe_eq_coe.mpr hch.boundingNumber_eq_aleph_one)

/-! ### 2. Hypothesis-Sharpness Counterexamples Under Standard Lean Axioms -/

/-- On the non-tall Fréchet ideal `Order.Ideal.finite ℕ`, `addStar (Order.Ideal.finite ℕ) = ⊤`. -/
@[simp]
theorem addStar_finite_nat_eq_top : addStar (PaperLib.Order.Ideal.finite ℕ) = ⊤ :=
  addStar_eq_top_of_forall_finite fun _ hA ↦ PaperLib.Order.Ideal.mem_finite.mp hA

/-- **Sharpness of tallness**: dropping tallness from $\mathcal{I}_{1/n}$ to the $P$-ideal
`Order.Ideal.finite ℕ` refutes `addStar I = addLebesgueNull`. -/
theorem addStar_finite_nat_ne_addLebesgueNull :
    addStar (PaperLib.Order.Ideal.finite ℕ) ≠
      (Cardinal.addLebesgueNull : WithTop Cardinal.{0}) := by
  rw [addStar_finite_nat_eq_top]
  exact WithTop.top_ne_coe

/-- On Solecki's tall non-$P$-ideal `Order.Ideal.soleckiIdeal`, `addStar soleckiIdeal = ℵ₀`. -/
@[simp]
theorem addStar_soleckiIdeal_eq_aleph0 : addStar soleckiIdeal = Cardinal.aleph0 :=
  addStar_eq_aleph0_of_not_isPIdeal not_isPIdeal_soleckiIdeal

/-- **Sharpness of the $P$-ideal hypothesis**: dropping the $P$-ideal property from
$\mathcal{I}_{1/n}$ to Solecki's tall ideal `Order.Ideal.soleckiIdeal` refutes
`addStar I = addLebesgueNull`. -/
theorem addStar_soleckiIdeal_ne_addLebesgueNull :
    addStar soleckiIdeal ≠ (Cardinal.addLebesgueNull : WithTop Cardinal.{0}) := by
  rw [addStar_soleckiIdeal_eq_aleph0, ne_eq, WithTop.coe_eq_coe]
  exact ne_of_lt ((Cardinal.aleph0_lt_aleph_one).trans_le Cardinal.aleph_one_le_addLebesgueNull)

/-! ### 3. Bartoszyński--Hrušák Additivity Identities and Corollaries -/

/-- **Bartoszyński's Theorem for the Summable Ideal** (Tomek Bartoszyński, *Additivity of measure
implies additivity of category*, Trans. Amer. Math. Soc. **281** (1984), no. 1, 209--213; Tomek
Bartoszyński and Haim Judah, *Set Theory: On the Structure of the Real Line*, A K Peters, 1995,
Theorem 2.1.9; Michael Hrušák, *Combinatorics of filters and ideals*, Contemp. Math. **533**, Amer.
Math. Soc., 2011, p. 38): the pseudo-union additivity $\mathrm{add}^*(\mathcal{I}_{1/n})$ of the
harmonic summable ideal `Order.Ideal.harmonicSummableIdeal` equals the additivity
`Cardinal.addLebesgueNull` ($\mathrm{add}(\mathcal{N})$) of the Lebesgue null ideal. -/
theorem bartoszynski_addStar_harmonicSummableIdeal_eq_addLebesgueNull :
    Order.Ideal.addStar Order.Ideal.harmonicSummableIdeal =
      (Cardinal.addLebesgueNull : WithTop Cardinal.{0}) := by
  rw [PaperLib.Order.Ideal.addStar_harmonicSummableIdeal_eq_localizationNumber
      (tendsto_add_atTop_nat 1),
    ← PaperLib.Cardinal.addLebesgueNull_eq_localizationNumber_succ]

/-- **Bartoszyński--Hrušák Theorem for the Asymptotic Density-Zero Ideal** (Tomek Bartoszyński and
Haim Judah, *Set Theory: On the Structure of the Real Line*, A K Peters, 1995; Michael Hrušák,
*Combinatorics of filters and ideals*, Contemp. Math. **533**, Amer. Math. Soc., 2011, p. 38): the
pseudo-union additivity $\mathrm{add}^*(\mathcal{I}_d)$ of the asymptotic natural density-zero ideal
`Order.Ideal.asymptoticDensityIdeal` equals `Cardinal.addLebesgueNull`
($\mathrm{add}(\mathcal{N})$). -/
theorem hrusak_addStar_asymptoticDensityIdeal_eq_addLebesgueNull :
    Order.Ideal.addStar Order.Ideal.asymptoticDensityIdeal =
      (Cardinal.addLebesgueNull : WithTop Cardinal.{0}) := by
  rw [PaperLib.Order.Ideal.addStar_asymptoticDensityIdeal_eq_localizationNumber
      (tendsto_add_atTop_nat 1),
    ← PaperLib.Cardinal.addLebesgueNull_eq_localizationNumber_succ]

/-- Equality $\mathrm{add}^*(\mathcal{I}_{1/n}) = \mathrm{add}^*(\mathcal{I}_d)$ deduced from the
Bartoszyński--Hrušák additivity identities. -/
theorem addStar_harmonicSummableIdeal_eq_addStar_asymptoticDensityIdeal :
    addStar harmonicSummableIdeal = addStar asymptoticDensityIdeal :=
  bartoszynski_addStar_harmonicSummableIdeal_eq_addLebesgueNull.trans
    hrusak_addStar_asymptoticDensityIdeal_eq_addLebesgueNull.symm

/-- Upper bound $\mathrm{add}^*(\mathcal{I}_d) \le \mathfrak{b}$ deduced from
$\mathrm{add}^*(\mathcal{I}_{1/n}) = \mathrm{add}^*(\mathcal{I}_d)$ and
`Order.Ideal.addStar_harmonicSummableIdeal_le_boundingNumber`. -/
theorem addStar_asymptoticDensityIdeal_le_boundingNumber :
    addStar asymptoticDensityIdeal ≤ (Cardinal.boundingNumber : WithTop Cardinal.{0}) :=
  addStar_harmonicSummableIdeal_eq_addStar_asymptoticDensityIdeal ▸
    addStar_harmonicSummableIdeal_le_boundingNumber

end Order.Ideal

namespace Cardinal

/-- **Bartoszyński's Cichoń Inequality $\mathrm{add}(\mathcal{N}) \le \mathfrak{b}$**: the
additivity of the Lebesgue null ideal does not exceed the bounding number. -/
theorem addLebesgueNull_le_boundingNumber : addLebesgueNull ≤ boundingNumber := by
  rw [← WithTop.coe_le_coe,
    ← Order.Ideal.bartoszynski_addStar_harmonicSummableIdeal_eq_addLebesgueNull]
  exact Order.Ideal.addStar_harmonicSummableIdeal_le_boundingNumber

end Cardinal
