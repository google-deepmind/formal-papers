module

public import PaperLib.Analysis.NonlinearKineticDecoupling.CurveBilinearStep

/-!
# Global $L^6$ Decoupling Bound and Two-Shifted-Grid Covering Transfer

Completes the Zane Li efficient-congruencing induction for $K$-adic $\ell^2(L^6(\mathbb{R}^2))$
decoupling of curved $C^2$ planar phases via the broad–narrow inequality
`curveDec6_broad_narrow`, proving `exists_curveDec6_bound`, and provides the shared
two-shifted-grid covering transfer lemma `decoupling_of_covered_intervals` valid for all
$1 \le p \le \infty$.

## Main declarations

* `MeasureTheory.curveDec6_broad_narrow`: $D(n) \le 3 D(n - 1) + K^2 B(1, 1; n)$ for $n \ge 1$.
* `MeasureTheory.exists_curveDec6_bound`: uniform $K$-adic $L^6$ decoupling bound
  $D(n) \le C_0 K^{2 \varepsilon n}$.
* `MeasureTheory.decoupling_of_covered_intervals`: shared two-shifted-grid covering transfer from
  $K$-adic decoupling to arbitrary bounded-multiplicity interval families.

## Source correspondence

*
  `MeasureTheory.curveDec6_broad_narrow`, `MeasureTheory.exists_curveDec6_bound`,
  `MeasureTheory.decoupling_of_covered_intervals`
*
  `MeasureTheory.curveDec6_broad_narrow`, `MeasureTheory.exists_curveDec6_bound`,
  `MeasureTheory.decoupling_of_covered_intervals`
*
  `MeasureTheory.exists_curveDec6_bound`, `MeasureTheory.decoupling_of_covered_intervals`
-/

@[expose] public section

open Set Function Filter MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Broad–Narrow Reduction and Strong Induction for $L^6$ Decoupling -/

section BroadNarrowAndInduction

private lemma lintegral_Lp_finset_sum_le {ι : Type*} (s : Finset ι)
    {g : ι → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}
    (hg : ∀ i ∈ s, AEMeasurable (g i) volume) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, (∑ i ∈ s, g i x) ^ p ∂volume) ^ (1 / p) ≤
      ∑ i ∈ s, (∫⁻ x, g i x ^ p ∂volume) ^ (1 / p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
    simp [hp0]
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hsum_m : AEMeasurable (fun x ↦ ∑ i ∈ t, g i x) volume :=
      Finset.aemeasurable_fun_sum t fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hadd := ENNReal.lintegral_Lp_add_le (hg a (Finset.mem_insert_self a t)) hsum_m hp
    have hih := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    exact hadd.trans (by gcongr)

/-- Broad–narrow inequality at scale $n \ge 1$:
$D(n) \le 3 \, D(n - 1) + K^2 \, B(1, 1; n)$. -/
theorem curveDec6_broad_narrow {c_eta M : ℝ} {K n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n) :
    curveDec6 c_eta M K n ≤
      3 * curveDec6 c_eta M K (n - 1) + ((K ^ 2 : ℕ) : ℝ≥0∞) * curveBil6 c_eta M K 1 1 n hn hn := by
  rw [curveDec6_le_iff]
  intro η hη f hf
  let Fr : Fin (K ^ 1) → EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun r ↦ ∑ j ∈ kAdicSub K 1 n hn r, f j
  let Nr : Fin (K ^ 1) → ℝ≥0∞ :=
    fun r ↦ finsetLpMixedNorm (kAdicSub K 1 n hn r) 2 6 f volume
  let Nuniv : ℝ≥0∞ := finsetLpMixedNorm Finset.univ 2 6 f volume
  have hsum_eq : ∑ j : Fin (K ^ n), f j = ∑ r : Fin (K ^ 1), Fr r := by
    rw [← biUnion_kAdicSub_univ hK hn, Finset.sum_biUnion (kAdicSub_disjoint hK hn)]
  have hFr_m : ∀ r : Fin (K ^ 1), AEStronglyMeasurable (Fr r) volume := fun r ↦
    Finset.aestronglyMeasurable_sum _ fun j _ ↦ (hf j).1.aestronglyMeasurable
  let sepPairs : Finset (Fin (K ^ 1) × Fin (K ^ 1)) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦ 2 ≤ Int.natAbs ((p.1.val : ℤ) - (p.2.val : ℤ))
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖(∑ j : Fin (K ^ n), f j) x‖ₑ ≤
        3 * (∑ r : Fin (K ^ 1), ‖Fr r x‖ₑ ^ (6 : ℝ)) ^ (1 / (6 : ℝ)) +
          ∑ p ∈ sepPairs, ‖Fr p.1 x‖ₑ ^ (1 / (3 : ℝ)) * ‖Fr p.2 x‖ₑ ^ (2 / (3 : ℝ)) := by
    intro x
    have hK1_ne : (Finset.univ : Finset (Fin (K ^ 1))).Nonempty :=
      ⟨⟨0, by simp; omega⟩, Finset.mem_univ _⟩
    obtain ⟨r₀, _, hr₀_max⟩ := Finset.exists_max_image Finset.univ (fun r ↦ ‖Fr r x‖ₑ) hK1_ne
    let S₁ : Finset (Fin (K ^ 1)) :=
      Finset.univ.filter fun r ↦ Int.natAbs ((r.val : ℤ) - (r₀.val : ℤ)) ≤ 1
    let S₂ : Finset (Fin (K ^ 1)) :=
      Finset.univ.filter fun r ↦ ¬ Int.natAbs ((r.val : ℤ) - (r₀.val : ℤ)) ≤ 1
    have htri : ‖(∑ j : Fin (K ^ n), f j) x‖ₑ ≤ ∑ r : Fin (K ^ 1), ‖Fr r x‖ₑ := by
      rw [hsum_eq, Finset.sum_apply]
      exact eNorm_sum_le _ _
    have hsplit : ∑ r : Fin (K ^ 1), ‖Fr r x‖ₑ =
        ∑ r ∈ S₁, ‖Fr r x‖ₑ + ∑ r ∈ S₂, ‖Fr r x‖ₑ :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hS₁_card : S₁.card ≤ 3 := card_band_filter_le Finset.univ 1 r₀
    have hS₁_le : ∑ r ∈ S₁, ‖Fr r x‖ₑ ≤
        3 * (∑ r : Fin (K ^ 1), ‖Fr r x‖ₑ ^ (6 : ℝ)) ^ (1 / (6 : ℝ)) := by
      have h1 : ∑ r ∈ S₁, ‖Fr r x‖ₑ ≤ (S₁.card : ℝ≥0∞) * ‖Fr r₀ x‖ₑ := by
        calc ∑ r ∈ S₁, ‖Fr r x‖ₑ
            ≤ ∑ _r ∈ S₁, ‖Fr r₀ x‖ₑ := Finset.sum_le_sum fun r _ ↦ hr₀_max r (Finset.mem_univ r)
          _ = (S₁.card : ℝ≥0∞) * ‖Fr r₀ x‖ₑ := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ‖Fr r₀ x‖ₑ ≤ (∑ r : Fin (K ^ 1), ‖Fr r x‖ₑ ^ (6 : ℝ)) ^ (1 / (6 : ℝ)) := by
        have hsingle := Finset.single_le_sum (f := fun r ↦ ‖Fr r x‖ₑ ^ (6 : ℝ))
          (fun _ _ ↦ zero_le) (Finset.mem_univ r₀)
        calc ‖Fr r₀ x‖ₑ = (‖Fr r₀ x‖ₑ ^ (6 : ℝ)) ^ (1 / (6 : ℝ)) := by
              rw [← ENNReal.rpow_mul]; norm_num
          _ ≤ (∑ r : Fin (K ^ 1), ‖Fr r x‖ₑ ^ (6 : ℝ)) ^ (1 / (6 : ℝ)) :=
              ENNReal.rpow_le_rpow hsingle (by positivity)
      exact h1.trans (mul_le_mul' (by exact_mod_cast hS₁_card) h2)
    have hS₂_le : ∑ r ∈ S₂, ‖Fr r x‖ₑ ≤
        ∑ p ∈ sepPairs, ‖Fr p.1 x‖ₑ ^ (1 / (3 : ℝ)) * ‖Fr p.2 x‖ₑ ^ (2 / (3 : ℝ)) := by
      let emb : Fin (K ^ 1) ↪ Fin (K ^ 1) × Fin (K ^ 1) :=
        ⟨fun r ↦ (r, r₀), fun _ _ h ↦ (Prod.mk.inj h).1⟩
      have hsub : S₂.map emb ⊆ sepPairs := by
        intro p hp
        rcases Finset.mem_map.mp hp with ⟨r, hr, rfl⟩
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hr
        simp only [sepPairs, emb, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        change 2 ≤ Int.natAbs ((r.val : ℤ) - (r₀.val : ℤ))
        omega
      calc ∑ r ∈ S₂, ‖Fr r x‖ₑ
          ≤ ∑ r ∈ S₂, ‖Fr r x‖ₑ ^ (1 / (3 : ℝ)) * ‖Fr r₀ x‖ₑ ^ (2 / (3 : ℝ)) := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have hle : ‖Fr r x‖ₑ ≤ ‖Fr r₀ x‖ₑ := hr₀_max r (Finset.mem_univ r)
            calc ‖Fr r x‖ₑ
                = ‖Fr r x‖ₑ ^ (1 / (3 : ℝ)) * ‖Fr r x‖ₑ ^ (2 / (3 : ℝ)) := by
                  rw [← ENNReal.rpow_add_of_nonneg (1 / 3) (2 / 3) (by positivity) (by positivity)]
                  norm_num
              _ ≤ ‖Fr r x‖ₑ ^ (1 / (3 : ℝ)) * ‖Fr r₀ x‖ₑ ^ (2 / (3 : ℝ)) := by gcongr
        _ = ∑ p ∈ S₂.map emb, ‖Fr p.1 x‖ₑ ^ (1 / (3 : ℝ)) * ‖Fr p.2 x‖ₑ ^ (2 / (3 : ℝ)) := by
            rw [Finset.sum_map]; rfl
        _ ≤ ∑ p ∈ sepPairs, ‖Fr p.1 x‖ₑ ^ (1 / (3 : ℝ)) * ‖Fr p.2 x‖ₑ ^ (2 / (3 : ℝ)) :=
            Finset.sum_le_sum_of_subset hsub
    exact htri.trans (by rw [hsplit]; exact add_le_add hS₁_le hS₂_le)
  have hsum_m : AEStronglyMeasurable (∑ j : Fin (K ^ n), f j) volume :=
    Finset.aestronglyMeasurable_sum _ fun j _ ↦ (hf j).1.aestronglyMeasurable
  have hnarrow_m : AEMeasurable
      (fun x ↦ 3 * (∑ r : Fin (K ^ 1), ‖Fr r x‖ₑ ^ (6 : ℝ)) ^ (1 / (6 : ℝ))) volume :=
    ((Finset.aemeasurable_fun_sum Finset.univ fun r _ ↦
      (hFr_m r).eNorm.pow_const (6 : ℝ)).pow_const (1 / (6 : ℝ))).const_mul 3
  have hpair_m : ∀ p ∈ sepPairs, AEMeasurable
      (fun x ↦ ‖Fr p.1 x‖ₑ ^ (1 / (3 : ℝ)) * ‖Fr p.2 x‖ₑ ^ (2 / (3 : ℝ))) volume := fun p _ ↦
    ((hFr_m p.1).eNorm.pow_const (1 / (3 : ℝ))).mul ((hFr_m p.2).eNorm.pow_const (2 / (3 : ℝ)))
  have hbroad_m : AEMeasurable
      (fun x ↦ ∑ p ∈ sepPairs, ‖Fr p.1 x‖ₑ ^ (1 / (3 : ℝ)) * ‖Fr p.2 x‖ₑ ^ (2 / (3 : ℝ))) volume :=
    Finset.aemeasurable_fun_sum sepPairs hpair_m
  have hnarrow_bd : (∫⁻ x, (3 * (∑ r : Fin (K ^ 1), ‖Fr r x‖ₑ ^ (6 : ℝ)) ^ (1 / (6 : ℝ))) ^ (6 : ℝ)
        ∂volume) ^ (1 / (6 : ℝ)) ≤ 3 * curveDec6 c_eta M K (n - 1) * Nuniv := by
    have h1 : (∫⁻ x, (3 * (∑ r : Fin (K ^ 1), ‖Fr r x‖ₑ ^ (6 : ℝ)) ^ (1 / (6 : ℝ))) ^ (6 : ℝ)
          ∂volume) ^ (1 / (6 : ℝ)) =
        3 * (∑ r : Fin (K ^ 1), (eLpNorm (Fr r) 6 volume) ^ (6 : ℝ)) ^ (1 / (6 : ℝ)) := by
      have hcongr : ∀ x, (3 * (∑ r : Fin (K ^ 1), ‖Fr r x‖ₑ ^ (6 : ℝ)) ^ (1 / (6 : ℝ))) ^ (6 : ℝ) =
          3 ^ (6 : ℝ) * ∑ r : Fin (K ^ 1), ‖Fr r x‖ₑ ^ (6 : ℝ) := fun x ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]; norm_num
      simp_rw [hcongr]
      rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ fun r _ ↦
            (hFr_m r).eNorm.pow_const (6 : ℝ)),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        show (6 : ℝ) * (1 / 6) = 1 by norm_num, ENNReal.rpow_one,
        lintegral_finsetSum' _ fun r _ ↦ (hFr_m r).eNorm.pow_const (6 : ℝ)]
      congr 2
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top (hFr_m r),
        show (6 : ℝ≥0∞).toReal = 6 by simp, ← ENNReal.rpow_mul]; norm_num
    rw [h1]
    have h2 : (∑ r : Fin (K ^ 1), (eLpNorm (Fr r) 6 volume) ^ (6 : ℝ)) ^ (1 / (6 : ℝ)) ≤
        curveDec6 c_eta M K (n - 1) * (∑ r : Fin (K ^ 1), Nr r ^ (6 : ℝ)) ^ (1 / (6 : ℝ)) := by
      calc (∑ r : Fin (K ^ 1), (eLpNorm (Fr r) 6 volume) ^ (6 : ℝ)) ^ (1 / (6 : ℝ))
          ≤ (∑ r : Fin (K ^ 1), (curveDec6 c_eta M K (n - 1) * Nr r) ^ (6 : ℝ)) ^ (1 / (6 : ℝ)) :=
            ENNReal.rpow_le_rpow (Finset.sum_le_sum fun r _ ↦
              ENNReal.rpow_le_rpow (eLpNorm_kAdicSub_le_curveDec6 hK hn hη hf r) (by positivity))
              (by positivity)
        _ = curveDec6 c_eta M K (n - 1) * (∑ r : Fin (K ^ 1), Nr r ^ (6 : ℝ)) ^ (1 / (6 : ℝ)) := by
            simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 6),
              ← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / 6),
              ← ENNReal.rpow_mul]
            norm_num
    have h3 : (∑ r : Fin (K ^ 1), Nr r ^ (6 : ℝ)) ^ (1 / (6 : ℝ)) ≤ Nuniv := by
      have hsum_sq : ∑ r : Fin (K ^ 1), Nr r ^ (2 : ℝ) = Nuniv ^ (2 : ℝ) := by
        have hsq : ∀ (s' : Finset (Fin (K ^ n))),
            (finsetLpMixedNorm s' 2 6 f volume) ^ (2 : ℝ) =
              ∑ j ∈ s', eLpNorm (f j) 6 volume ^ (2 : ℝ) := fun s' ↦ by
          rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
            show (2 : ℝ≥0∞).toReal = 2 by simp, ← ENNReal.rpow_mul]; norm_num
        simp_rw [Nr, hsq]
        rw [← Finset.sum_biUnion (kAdicSub_disjoint hK hn), biUnion_kAdicSub_univ hK hn]
        exact (hsq Finset.univ).symm
      have hNr_le : ∀ r : Fin (K ^ 1), Nr r ≤ Nuniv := fun r ↦
        finsetLpMixedNorm_mono_finset (Finset.subset_univ _) 2 6 f volume
      have hsum6 : ∑ r : Fin (K ^ 1), Nr r ^ (6 : ℝ) ≤ Nuniv ^ (6 : ℝ) := by
        calc ∑ r : Fin (K ^ 1), Nr r ^ (6 : ℝ)
            = ∑ r : Fin (K ^ 1), Nr r ^ (4 : ℝ) * Nr r ^ (2 : ℝ) :=
              Finset.sum_congr rfl fun r _ ↦ by
                rw [← ENNReal.rpow_add_of_nonneg 4 2 (by norm_num) (by norm_num)]; norm_num
          _ ≤ ∑ r : Fin (K ^ 1), Nuniv ^ (4 : ℝ) * Nr r ^ (2 : ℝ) :=
              Finset.sum_le_sum fun r _ ↦
                mul_le_mul' (ENNReal.rpow_le_rpow (hNr_le r) (by norm_num)) le_rfl
          _ = Nuniv ^ (4 : ℝ) * ∑ r : Fin (K ^ 1), Nr r ^ (2 : ℝ) := (Finset.mul_sum _ _ _).symm
          _ = Nuniv ^ (4 : ℝ) * Nuniv ^ (2 : ℝ) := by rw [hsum_sq]
          _ = Nuniv ^ (6 : ℝ) := by
              rw [← ENNReal.rpow_add_of_nonneg 4 2 (by norm_num) (by norm_num)]; norm_num
      calc (∑ r : Fin (K ^ 1), Nr r ^ (6 : ℝ)) ^ (1 / (6 : ℝ))
          ≤ (Nuniv ^ (6 : ℝ)) ^ (1 / (6 : ℝ)) := ENNReal.rpow_le_rpow hsum6 (by positivity)
        _ = Nuniv := by rw [← ENNReal.rpow_mul]; norm_num
    calc 3 * (∑ r : Fin (K ^ 1), (eLpNorm (Fr r) 6 volume) ^ (6 : ℝ)) ^ (1 / (6 : ℝ))
        ≤ 3 * (curveDec6 c_eta M K (n - 1) * Nuniv) := by
          gcongr
          exact h2.trans (by gcongr)
      _ = 3 * curveDec6 c_eta M K (n - 1) * Nuniv := by ring
  have hbroad_bd : (∫⁻ x, (∑ p ∈ sepPairs, ‖Fr p.1 x‖ₑ ^ (1 / (3 : ℝ)) *
        ‖Fr p.2 x‖ₑ ^ (2 / (3 : ℝ))) ^ (6 : ℝ) ∂volume) ^ (1 / (6 : ℝ)) ≤
      ((K ^ 2 : ℕ) : ℝ≥0∞) * curveBil6 c_eta M K 1 1 n hn hn * Nuniv := by
    refine (lintegral_Lp_finset_sum_le sepPairs hpair_m (by norm_num : (1 : ℝ) ≤ 6)).trans ?_
    have hcard : sepPairs.card ≤ K ^ 2 := by
      calc sepPairs.card ≤ (Finset.univ ×ˢ Finset.univ : Finset (Fin (K ^ 1) × Fin (K ^ 1))).card :=
            Finset.card_filter_le _ _
        _ = K ^ 2 := by simp [sq]
    have hterm_le : ∀ p ∈ sepPairs,
        (∫⁻ x, (‖Fr p.1 x‖ₑ ^ (1 / (3 : ℝ)) * ‖Fr p.2 x‖ₑ ^ (2 / (3 : ℝ))) ^ (6 : ℝ) ∂volume) ^
            (1 / (6 : ℝ)) ≤
          curveBil6 c_eta M K 1 1 n hn hn * Nuniv := fun p hp ↦ by
      simp only [sepPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      have hsep_p : KAdicSeparated K 1 1 p.1 p.2 := kAdicSeparated_level_one hK hp
      have hB := hasCurveBil6_curveBil6 c_eta M K 1 1 n hn hn η hη f hf p.1 p.2 hsep_p
      have hcongr : ∀ x, (‖Fr p.1 x‖ₑ ^ (1 / (3 : ℝ)) * ‖Fr p.2 x‖ₑ ^ (2 / (3 : ℝ))) ^ (6 : ℝ) =
          ‖Fr p.1 x‖ₑ ^ (2 : ℝ) * ‖Fr p.2 x‖ₑ ^ (4 : ℝ) := fun x ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]; norm_num
      simp_rw [hcongr]
      have hN1 : Nr p.1 ≤ Nuniv := finsetLpMixedNorm_mono_finset (Finset.subset_univ _) 2 6 f volume
      have hN2 : Nr p.2 ≤ Nuniv := finsetLpMixedNorm_mono_finset (Finset.subset_univ _) 2 6 f volume
      calc (∫⁻ x, ‖Fr p.1 x‖ₑ ^ (2 : ℝ) * ‖Fr p.2 x‖ₑ ^ (4 : ℝ) ∂volume) ^ (1 / (6 : ℝ))
          ≤ curveBil6 c_eta M K 1 1 n hn hn * Nr p.1 ^ (1 / (3 : ℝ)) * Nr p.2 ^ (2 / (3 : ℝ)) := hB
        _ ≤ curveBil6 c_eta M K 1 1 n hn hn * Nuniv ^ (1 / (3 : ℝ)) * Nuniv ^ (2 / (3 : ℝ)) := by
            gcongr
        _ = curveBil6 c_eta M K 1 1 n hn hn * Nuniv := by
            rw [mul_assoc,
              ← ENNReal.rpow_add_of_nonneg (1 / 3) (2 / 3) (by positivity) (by positivity)]
            norm_num
    calc ∑ p ∈ sepPairs, (∫⁻ x, (‖Fr p.1 x‖ₑ ^ (1 / (3 : ℝ)) *
            ‖Fr p.2 x‖ₑ ^ (2 / (3 : ℝ))) ^ (6 : ℝ) ∂volume) ^ (1 / (6 : ℝ))
        ≤ ∑ _p ∈ sepPairs, curveBil6 c_eta M K 1 1 n hn hn * Nuniv := Finset.sum_le_sum hterm_le
      _ = (sepPairs.card : ℝ≥0∞) * (curveBil6 c_eta M K 1 1 n hn hn * Nuniv) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((K ^ 2 : ℕ) : ℝ≥0∞) * (curveBil6 c_eta M K 1 1 n hn hn * Nuniv) := by gcongr
      _ = ((K ^ 2 : ℕ) : ℝ≥0∞) * curveBil6 c_eta M K 1 1 n hn hn * Nuniv := by ring
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hsum_m,
    show (6 : ℝ≥0∞).toReal = 6 by simp]
  calc (∫⁻ x, ‖(∑ j : Fin (K ^ n), f j) x‖ₑ ^ (6 : ℝ) ∂volume) ^ (1 / (6 : ℝ))
      ≤ (∫⁻ x, (3 * (∑ r : Fin (K ^ 1), ‖Fr r x‖ₑ ^ (6 : ℝ)) ^ (1 / (6 : ℝ)) +
          ∑ p ∈ sepPairs, ‖Fr p.1 x‖ₑ ^ (1 / (3 : ℝ)) *
            ‖Fr p.2 x‖ₑ ^ (2 / (3 : ℝ))) ^ (6 : ℝ) ∂volume) ^ (1 / (6 : ℝ)) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hpt x) (by positivity))
          (by positivity)
    _ ≤ (∫⁻ x, (3 * (∑ r : Fin (K ^ 1), ‖Fr r x‖ₑ ^ (6 : ℝ)) ^ (1 / (6 : ℝ))) ^ (6 : ℝ)
          ∂volume) ^ (1 / (6 : ℝ)) +
        (∫⁻ x, (∑ p ∈ sepPairs, ‖Fr p.1 x‖ₑ ^ (1 / (3 : ℝ)) *
          ‖Fr p.2 x‖ₑ ^ (2 / (3 : ℝ))) ^ (6 : ℝ) ∂volume) ^ (1 / (6 : ℝ)) :=
        ENNReal.lintegral_Lp_add_le hnarrow_m hbroad_m (by norm_num)
    _ ≤ 3 * curveDec6 c_eta M K (n - 1) * Nuniv +
          ((K ^ 2 : ℕ) : ℝ≥0∞) * curveBil6 c_eta M K 1 1 n hn hn * Nuniv :=
        add_le_add hnarrow_bd hbroad_bd
    _ = (3 * curveDec6 c_eta M K (n - 1) +
          ((K ^ 2 : ℕ) : ℝ≥0∞) * curveBil6 c_eta M K 1 1 n hn hn) * Nuniv := by ring

/-- **Global $K$-adic $L^6$ decoupling bound** for curved $C^2$ planar phases:
for every $\varepsilon > 0$, $c_\eta > 0$, and $M \ge 0$, there exist $K \ge 3$ and $C_0 > 0$ such
that $D(n) \le C_0 K^{2 \varepsilon n}$ for all $n \in \mathbb{N}$. -/
theorem exists_curveDec6_bound {ε c_eta M : ℝ} (hε : 0 < ε) (hc : 0 < c_eta) (_hM : 0 ≤ M) :
    ∃ K : ℕ, 3 ≤ K ∧ ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ n : ℕ,
      curveDec6 c_eta M K n ≤ ENNReal.ofReal (C₀ * (K : ℝ) ^ (2 * ε * (n : ℝ))) := by
  let K : ℕ := max 3 ⌈(6 : ℝ) ^ (1 / (2 * ε))⌉₊
  have hK3 : 3 ≤ K := le_max_left _ _
  have hK1 : 1 ≤ K := by omega
  have hK_gt1 : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 < K)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hK_narrow : 3 * (K : ℝ) ^ (-(2 * ε)) ≤ 1 / 2 := by
    have hceil : (6 : ℝ) ^ (1 / (2 * ε)) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 ⌈(6 : ℝ) ^ (1 / (2 * ε))⌉₊)
    have hpow : (6 : ℝ) ≤ (K : ℝ) ^ (2 * ε) := by
      have h1 := Real.rpow_le_rpow (by positivity) hceil (by positivity : 0 ≤ 2 * ε)
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one] at h1
    rw [Real.rpow_neg hK_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hK_pos _)]
    linarith
  let Corth : ℝ := ((2 * orthBandWidth c_eta M K + 1 : ℕ) : ℝ)
  have hCorth_ge1 : 1 ≤ Corth := by
    dsimp only [Corth]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hCorth_pos : 0 < Corth := by linarith
  let Aconst : ℝ := 2 * (K : ℝ) ^ 2 * Corth ^ (1 / (3 : ℝ))
  have hAconst_pos : 0 < Aconst := by positivity
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos hK_gt1
  let m : ℕ := max 1 ⌈Real.log Aconst / (ε * Real.log (K : ℝ))⌉₊
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_broad : (K : ℝ) ^ 2 * Corth ^ (1 / (3 : ℝ)) * (K : ℝ) ^ (-((m : ℝ) * ε)) ≤ 1 / 2 := by
    have hm_ge : Real.log Aconst / (ε * Real.log (K : ℝ)) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have hlog_le : Real.log Aconst ≤ (m : ℝ) * ε * Real.log (K : ℝ) := by
      have := (div_le_iff₀ (mul_pos hε hlogK_pos)).mp hm_ge
      linarith
    have hexp : Aconst ≤ (K : ℝ) ^ ((m : ℝ) * ε) := by
      rw [← Real.exp_log hAconst_pos, Real.rpow_def_of_pos hK_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [Real.rpow_neg hK_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hK_pos _)]
    simp only [Aconst] at hexp
    linarith
  let C₀ : ℝ := (K : ℝ) ^ (2 ^ (m - 1) : ℕ)
  have hC₀_pos : 0 < C₀ := pow_pos hK_pos _
  refine ⟨K, hK3, C₀, hC₀_pos, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hsmall : n < 2 ^ m
    · have htriv := curveDec6_le_sqrt_card c_eta M K n
      refine htriv.trans ?_
      rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _)
        (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2m : 2 * 2 ^ (m - 1) = 2 ^ m := by
        rw [← pow_succ', Nat.sub_add_cancel hm1]
      have hn_le : (n : ℝ) / 2 ≤ (2 ^ (m - 1) : ℕ) := by
        have : n ≤ 2 * 2 ^ (m - 1) := by omega
        have hcast : (n : ℝ) ≤ 2 * ((2 ^ (m - 1) : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hbase : ((K ^ n : ℕ) : ℝ) ^ (1 / (2 : ℝ)) ≤ C₀ := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le,
          show (n : ℝ) * (1 / 2) = (n : ℝ) / 2 by ring,
          show C₀ = (K : ℝ) ^ ((2 ^ (m - 1) : ℕ) : ℝ) by rw [Real.rpow_natCast]]
        exact Real.rpow_le_rpow_of_exponent_le hK_gt1.le hn_le
      have hge1 : 1 ≤ (K : ℝ) ^ (2 * ε * (n : ℝ)) :=
        Real.one_le_rpow hK_gt1.le (by positivity)
      calc ((K ^ n : ℕ) : ℝ) ^ (1 / (2 : ℝ)) ≤ C₀ := hbase
        _ = C₀ * 1 := (mul_one _).symm
        _ ≤ C₀ * (K : ℝ) ^ (2 * ε * (n : ℝ)) := mul_le_mul_of_nonneg_left hge1 hC₀_pos.le
    · have hn_ge : 2 ^ m ≤ n := not_lt.mp hsmall
      have hn1 : 1 ≤ n := by
        have : 2 ≤ 2 ^ m := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
        omega
      have hbil : ∀ k : ℕ, ∀ a b : ℕ, 1 ≤ a → ∀ hab : a ≤ b, ∀ hkb : 2 ^ k * b ≤ n,
          curveBil6 c_eta M K a b n (by
              have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
              have : b ≤ 2 ^ k * b := Nat.le_mul_of_pos_left b (by omega)
              omega)
            (by
              have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
              have : b ≤ 2 ^ k * b := Nat.le_mul_of_pos_left b (by omega)
              omega) ≤
          ENNReal.ofReal (Corth ^ ((1 / (3 : ℝ)) * (1 - ((2 : ℝ) ^ k)⁻¹)) *
            (K : ℝ) ^ (-((k : ℝ) * (b : ℝ) * ε)) * (C₀ * (K : ℝ) ^ (2 * ε * (n : ℝ)))) := by
        intro k
        induction k with
        | zero =>
          intro a b ha1 hab hkb
          have hbn : b ≤ n := by simpa using hkb
          have han : a ≤ n := hab.trans hbn
          have hDa := ih (n - a) (by omega)
          have hDb := ih (n - b) (by omega)
          refine (curveBil6_le_curveDec6_rpow hK1 han hbn).trans ?_
          refine (mul_le_mul' (ENNReal.rpow_le_rpow hDa (by positivity))
            (ENNReal.rpow_le_rpow hDb (by positivity))).trans ?_
          rw [ENNReal.ofReal_rpow_of_pos (by positivity),
            ENNReal.ofReal_rpow_of_pos (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hcast_a : ((n - a : ℕ) : ℝ) = (n : ℝ) - (a : ℝ) := Nat.cast_sub han
          have hcast_b : ((n - b : ℕ) : ℝ) = (n : ℝ) - (b : ℝ) := Nat.cast_sub hbn
          rw [hcast_a, hcast_b,
            Real.mul_rpow hC₀_pos.le (by positivity),
            Real.mul_rpow hC₀_pos.le (by positivity),
            ← Real.rpow_mul hK_pos.le, ← Real.rpow_mul hK_pos.le]
          have hC₀_comb : C₀ ^ (1 / (3 : ℝ)) * C₀ ^ (2 / (3 : ℝ)) = C₀ := by
            rw [← Real.rpow_add hC₀_pos]; norm_num
          have hK_comb : (K : ℝ) ^ (2 * ε * ((n : ℝ) - (a : ℝ)) * (1 / 3)) *
              (K : ℝ) ^ (2 * ε * ((n : ℝ) - (b : ℝ)) * (2 / 3)) ≤
              (K : ℝ) ^ (2 * ε * (n : ℝ)) := by
            rw [← Real.rpow_add hK_pos]
            refine Real.rpow_le_rpow_of_exponent_le hK_gt1.le ?_
            have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
            have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
            nlinarith
          simp only [pow_zero, inv_one, sub_self, mul_zero, Real.rpow_zero, Nat.cast_zero,
            zero_mul, neg_zero, one_mul]
          calc C₀ ^ (1 / (3 : ℝ)) * (K : ℝ) ^ (2 * ε * ((n : ℝ) - (a : ℝ)) * (1 / 3)) *
                (C₀ ^ (2 / (3 : ℝ)) * (K : ℝ) ^ (2 * ε * ((n : ℝ) - (b : ℝ)) * (2 / 3)))
              = (C₀ ^ (1 / (3 : ℝ)) * C₀ ^ (2 / (3 : ℝ))) *
                ((K : ℝ) ^ (2 * ε * ((n : ℝ) - (a : ℝ)) * (1 / 3)) *
                  (K : ℝ) ^ (2 * ε * ((n : ℝ) - (b : ℝ)) * (2 / 3))) := by ring
            _ = C₀ * ((K : ℝ) ^ (2 * ε * ((n : ℝ) - (a : ℝ)) * (1 / 3)) *
                  (K : ℝ) ^ (2 * ε * ((n : ℝ) - (b : ℝ)) * (2 / 3))) := by rw [hC₀_comb]
            _ ≤ C₀ * (K : ℝ) ^ (2 * ε * (n : ℝ)) := mul_le_mul_of_nonneg_left hK_comb hC₀_pos.le
        | succ k ihk =>
          intro a b ha1 hab hkb
          have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
          have h2bn : 2 * b ≤ n := by
            have : 2 * b ≤ 2 ^ k * (2 * b) := Nat.le_mul_of_pos_left (2 * b) (by omega)
            have : 2 ^ (k + 1) * b = 2 ^ k * (2 * b) := by rw [pow_succ]; ring
            omega
          have hstep := curveBil6_step (M := M) hc hK1 hab h2bn
          have hih_next := ihk b (2 * b) (by omega) (by omega) (by
            have : 2 ^ (k + 1) * b = 2 ^ k * (2 * b) := by rw [pow_succ]; ring
            omega)
          have hDb := ih (n - b) (by omega)
          refine hstep.trans ?_
          have hCorth_cast : ((2 * orthBandWidth c_eta M K + 1 : ℕ) : ℝ≥0∞) =
              ENNReal.ofReal Corth := (ENNReal.ofReal_natCast _).symm
          rw [hCorth_cast]
          have hmul_step : ENNReal.ofReal Corth ^ (1 / (6 : ℝ)) *
                curveBil6 c_eta M K b (2 * b) n (by omega) h2bn ^ (1 / (2 : ℝ)) *
                curveDec6 c_eta M K (n - b) ^ (1 / (2 : ℝ)) ≤
              ENNReal.ofReal Corth ^ (1 / (6 : ℝ)) *
                ENNReal.ofReal (Corth ^ ((1 / (3 : ℝ)) * (1 - ((2 : ℝ) ^ k)⁻¹)) *
                  (K : ℝ) ^ (-((k : ℝ) * ((2 * b : ℕ) : ℝ) * ε)) *
                  (C₀ * (K : ℝ) ^ (2 * ε * (n : ℝ)))) ^ (1 / (2 : ℝ)) *
                ENNReal.ofReal (C₀ * (K : ℝ) ^ (2 * ε * ((n - b : ℕ) : ℝ))) ^ (1 / (2 : ℝ)) := by
            gcongr
          refine hmul_step.trans ?_
          rw [ENNReal.ofReal_rpow_of_pos hCorth_pos,
            ENNReal.ofReal_rpow_of_pos (by positivity),
            ENNReal.ofReal_rpow_of_pos (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hcast_b : ((n - b : ℕ) : ℝ) = (n : ℝ) - (b : ℝ) := Nat.cast_sub (by omega)
          rw [hcast_b]
          have hCorth_exp : Corth ^ (1 / (6 : ℝ)) *
              (Corth ^ ((1 / (3 : ℝ)) * (1 - ((2 : ℝ) ^ k)⁻¹))) ^ (1 / (2 : ℝ)) =
              Corth ^ ((1 / (3 : ℝ)) * (1 - ((2 : ℝ) ^ (k + 1))⁻¹)) := by
            rw [← Real.rpow_mul hCorth_pos.le, ← Real.rpow_add hCorth_pos]
            congr 1
            rw [pow_succ]; field_simp [pow_ne_zero k (two_ne_zero' ℝ)]; ring
          have hC₀_exp : C₀ ^ (1 / (2 : ℝ)) * C₀ ^ (1 / (2 : ℝ)) = C₀ := by
            rw [← Real.rpow_add hC₀_pos]; norm_num
          have hK_exp : ((K : ℝ) ^ (-((k : ℝ) * ((2 * b : ℕ) : ℝ) * ε))) ^ (1 / (2 : ℝ)) *
              ((K : ℝ) ^ (2 * ε * (n : ℝ))) ^ (1 / (2 : ℝ)) *
              ((K : ℝ) ^ (2 * ε * ((n : ℝ) - (b : ℝ)))) ^ (1 / (2 : ℝ)) =
              (K : ℝ) ^ (-((((k + 1 : ℕ) : ℝ)) * (b : ℝ) * ε)) * (K : ℝ) ^ (2 * ε * (n : ℝ)) := by
            rw [← Real.rpow_mul hK_pos.le, ← Real.rpow_mul hK_pos.le, ← Real.rpow_mul hK_pos.le,
              ← Real.rpow_add hK_pos, ← Real.rpow_add hK_pos, ← Real.rpow_add hK_pos]
            congr 1
            push_cast; ring
          have hsplit1 : (Corth ^ ((1 / (3 : ℝ)) * (1 - ((2 : ℝ) ^ k)⁻¹)) *
                (K : ℝ) ^ (-((k : ℝ) * ((2 * b : ℕ) : ℝ) * ε)) *
                (C₀ * (K : ℝ) ^ (2 * ε * (n : ℝ)))) ^ (1 / (2 : ℝ)) =
              (Corth ^ ((1 / (3 : ℝ)) * (1 - ((2 : ℝ) ^ k)⁻¹))) ^ (1 / (2 : ℝ)) *
                ((K : ℝ) ^ (-((k : ℝ) * ((2 * b : ℕ) : ℝ) * ε))) ^ (1 / (2 : ℝ)) *
                (C₀ ^ (1 / (2 : ℝ)) * ((K : ℝ) ^ (2 * ε * (n : ℝ))) ^ (1 / (2 : ℝ))) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow hC₀_pos.le (by positivity)]
          have hsplit2 : (C₀ * (K : ℝ) ^ (2 * ε * ((n : ℝ) - (b : ℝ)))) ^ (1 / (2 : ℝ)) =
              C₀ ^ (1 / (2 : ℝ)) * ((K : ℝ) ^ (2 * ε * ((n : ℝ) - (b : ℝ)))) ^ (1 / (2 : ℝ)) :=
            Real.mul_rpow hC₀_pos.le (by positivity)
          rw [hsplit1, hsplit2]
          refine le_of_eq ?_
          calc Corth ^ (1 / (6 : ℝ)) *
                ((Corth ^ ((1 / (3 : ℝ)) * (1 - ((2 : ℝ) ^ k)⁻¹))) ^ (1 / (2 : ℝ)) *
                  ((K : ℝ) ^ (-((k : ℝ) * ((2 * b : ℕ) : ℝ) * ε))) ^ (1 / (2 : ℝ)) *
                  (C₀ ^ (1 / (2 : ℝ)) * ((K : ℝ) ^ (2 * ε * (n : ℝ))) ^ (1 / (2 : ℝ)))) *
                (C₀ ^ (1 / (2 : ℝ)) * ((K : ℝ) ^ (2 * ε * ((n : ℝ) - (b : ℝ)))) ^ (1 / (2 : ℝ)))
              = (Corth ^ (1 / (6 : ℝ)) *
                  (Corth ^ ((1 / (3 : ℝ)) * (1 - ((2 : ℝ) ^ k)⁻¹))) ^ (1 / (2 : ℝ))) *
                (C₀ ^ (1 / (2 : ℝ)) * C₀ ^ (1 / (2 : ℝ))) *
                (((K : ℝ) ^ (-((k : ℝ) * ((2 * b : ℕ) : ℝ) * ε))) ^ (1 / (2 : ℝ)) *
                  ((K : ℝ) ^ (2 * ε * (n : ℝ))) ^ (1 / (2 : ℝ)) *
                  ((K : ℝ) ^ (2 * ε * ((n : ℝ) - (b : ℝ)))) ^ (1 / (2 : ℝ))) := by ring
            _ = Corth ^ ((1 / (3 : ℝ)) * (1 - ((2 : ℝ) ^ (k + 1))⁻¹)) * C₀ *
                ((K : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * (b : ℝ) * ε)) *
                  (K : ℝ) ^ (2 * ε * (n : ℝ))) := by rw [hCorth_exp, hC₀_exp, hK_exp]
            _ = Corth ^ ((1 / (3 : ℝ)) * (1 - ((2 : ℝ) ^ (k + 1))⁻¹)) *
                (K : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * (b : ℝ) * ε)) *
                (C₀ * (K : ℝ) ^ (2 * ε * (n : ℝ))) := by ring
      have hB11 := hbil m 1 1 le_rfl le_rfl (by simpa using hn_ge)
      have hDn1 := ih (n - 1) (by omega)
      refine (curveDec6_broad_narrow hK1 hn1).trans ?_
      have h1_le : 3 * curveDec6 c_eta M K (n - 1) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) * (C₀ * (K : ℝ) ^ (2 * ε * (n : ℝ)))) := by
        have hstep1 : 3 * curveDec6 c_eta M K (n - 1) ≤
            3 * ENNReal.ofReal (C₀ * (K : ℝ) ^ (2 * ε * ((n - 1 : ℕ) : ℝ))) := by gcongr
        refine hstep1.trans ?_
        rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
        rw [hcast]
        have hpow : (K : ℝ) ^ (2 * ε * ((n : ℝ) - 1)) =
            (K : ℝ) ^ (-(2 * ε)) * (K : ℝ) ^ (2 * ε * (n : ℝ)) := by
          rw [← Real.rpow_add hK_pos]; congr 1; ring
        rw [hpow]
        nlinarith [mul_pos hC₀_pos (Real.rpow_pos_of_pos hK_pos (2 * ε * (n : ℝ)))]
      have h2_le : ((K ^ 2 : ℕ) : ℝ≥0∞) * curveBil6 c_eta M K 1 1 n hn1 hn1 ≤
          ENNReal.ofReal ((1 / 2 : ℝ) * (C₀ * (K : ℝ) ^ (2 * ε * (n : ℝ)))) := by
        have hstep2 : ((K ^ 2 : ℕ) : ℝ≥0∞) * curveBil6 c_eta M K 1 1 n hn1 hn1 ≤
            ((K ^ 2 : ℕ) : ℝ≥0∞) *
              ENNReal.ofReal (Corth ^ ((1 / (3 : ℝ)) * (1 - ((2 : ℝ) ^ m)⁻¹)) *
                (K : ℝ) ^ (-((m : ℝ) * (1 : ℕ) * ε)) * (C₀ * (K : ℝ) ^ (2 * ε * (n : ℝ)))) := by
          gcongr
        refine hstep2.trans ?_
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hCorth_le : Corth ^ ((1 / (3 : ℝ)) * (1 - ((2 : ℝ) ^ m)⁻¹)) ≤
            Corth ^ (1 / (3 : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le hCorth_ge1 ?_
          have : (0 : ℝ) ≤ ((2 : ℝ) ^ m)⁻¹ := by positivity
          linarith
        have hK2 : ((K ^ 2 : ℕ) : ℝ) = (K : ℝ) ^ 2 := by push_cast; rfl
        rw [hK2, Nat.cast_one, mul_one]
        have hpos_tail : 0 ≤ C₀ * (K : ℝ) ^ (2 * ε * (n : ℝ)) := by positivity
        calc (K : ℝ) ^ 2 * (Corth ^ ((1 / (3 : ℝ)) * (1 - ((2 : ℝ) ^ m)⁻¹)) *
              (K : ℝ) ^ (-((m : ℝ) * ε)) * (C₀ * (K : ℝ) ^ (2 * ε * (n : ℝ))))
            ≤ (K : ℝ) ^ 2 * (Corth ^ (1 / (3 : ℝ)) *
              (K : ℝ) ^ (-((m : ℝ) * ε)) * (C₀ * (K : ℝ) ^ (2 * ε * (n : ℝ)))) := by
              gcongr
          _ = ((K : ℝ) ^ 2 * Corth ^ (1 / (3 : ℝ)) * (K : ℝ) ^ (-((m : ℝ) * ε))) *
              (C₀ * (K : ℝ) ^ (2 * ε * (n : ℝ))) := by ring
          _ ≤ (1 / 2 : ℝ) * (C₀ * (K : ℝ) ^ (2 * ε * (n : ℝ))) :=
              mul_le_mul_of_nonneg_right hm_broad hpos_tail
      calc 3 * curveDec6 c_eta M K (n - 1) +
            ((K ^ 2 : ℕ) : ℝ≥0∞) * curveBil6 c_eta M K 1 1 n hn1 hn1
          ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (C₀ * (K : ℝ) ^ (2 * ε * (n : ℝ)))) +
            ENNReal.ofReal ((1 / 2 : ℝ) * (C₀ * (K : ℝ) ^ (2 * ε * (n : ℝ)))) :=
            add_le_add h1_le h2_le
        _ = ENNReal.ofReal (C₀ * (K : ℝ) ^ (2 * ε * (n : ℝ))) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring

end BroadNarrowAndInduction

/-! ### Shared Two-Shifted-Grid Covering Transfer -/

section CoveringTransfer

private lemma exists_shifted_kAdic_cover {K n : ℕ} (hK : 1 ≤ K) {R a b : ℝ} (hR : 0 < R)
    (ha : -R ≤ a) (hb : b ≤ R) (hab : b - a ≤ R / (K : ℝ) ^ n) :
    (∃ j : Fin (K ^ n),
        Icc a b ⊆ (fun u : ℝ ↦ 0 + R * u) '' kAdicInterval K n j) ∨
      (∃ j : Fin (K ^ n),
        Icc a b ⊆ (fun u : ℝ ↦ R / (K : ℝ) ^ n + R * u) '' kAdicInterval K n j) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKn_pos : (0 : ℝ) < (K : ℝ) ^ n := pow_pos hKpos n
  have hKn_nat : 1 ≤ K ^ n := Nat.one_le_pow n K hK
  let L : ℝ := 2 * R / (K : ℝ) ^ n
  have hL_pos : 0 < L := by positivity
  have hhalfL : L / 2 = R / (K : ℝ) ^ n := by simp only [L]; ring
  have himage : ∀ (m : ℝ) (j : Fin (K ^ n)),
      Icc (m - R + (j : ℝ) * L) (m - R + ((j : ℝ) + 1) * L) ⊆
        (fun u : ℝ ↦ m + R * u) '' kAdicInterval K n j := by
    intro m j t ht
    refine ⟨(t - m) / R, ?_, by field_simp [hR.ne']; ring⟩
    rw [mem_kAdicInterval_iff]
    have hL1 : -1 + 2 * (j : ℝ) / (K : ℝ) ^ n = (m - R + (j : ℝ) * L - m) / R := by
      simp only [L]; field_simp [hR.ne', hKn_pos.ne']; ring
    have hR1 : -1 + 2 * ((j : ℝ) + 1) / (K : ℝ) ^ n = (m - R + ((j : ℝ) + 1) * L - m) / R := by
      simp only [L]; field_simp [hR.ne', hKn_pos.ne']; ring
    rw [hL1, hR1]
    exact ⟨div_le_div_of_nonneg_right (by linarith [ht.1]) hR.le,
      div_le_div_of_nonneg_right (by linarith [ht.2]) hR.le⟩
  let u : ℝ := (a + R) / (L / 2)
  have hu_nn : 0 ≤ u := div_nonneg (by linarith) (by positivity)
  let k : ℕ := ⌊u⌋₊
  by_cases htop : 2 * K ^ n - 1 ≤ k
  · left
    let j : Fin (K ^ n) := ⟨K ^ n - 1, by omega⟩
    refine ⟨j, (Icc_subset_Icc ?_ ?_).trans (himage 0 j)⟩
    · have hk_le : (k : ℝ) ≤ u := Nat.floor_le hu_nn
      have hge : ((2 * K ^ n - 1 : ℕ) : ℝ) ≤ u :=
        (show ((2 * K ^ n - 1 : ℕ) : ℝ) ≤ (k : ℝ) by exact_mod_cast htop).trans hk_le
      have h1 : ((2 * K ^ n - 1 : ℕ) : ℝ) * (L / 2) ≤ a + R := (le_div_iff₀ (by positivity)).mp hge
      have hcast1 : ((2 * K ^ n - 1 : ℕ) : ℝ) = 2 * ((K : ℝ) ^ n) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one]
      have hcastj : (j : ℝ) = (K : ℝ) ^ n - 1 := by
        simp only [j, Nat.cast_sub hKn_nat, Nat.cast_pow, Nat.cast_one]
      rw [hcast1] at h1
      rw [hcastj]
      have hcalc : (0 : ℝ) - R + ((K : ℝ) ^ n - 1) * L ≤ -R + (2 * (K : ℝ) ^ n - 1) * (L / 2) := by
        nlinarith
      linarith
    · have hcastj : (j : ℝ) + 1 = (K : ℝ) ^ n := by
        simp only [j, Nat.cast_sub hKn_nat, Nat.cast_pow, Nat.cast_one]; ring
      rw [hcastj, show (0 : ℝ) - R + (K : ℝ) ^ n * L = R by
        simp only [L]; field_simp [hKn_pos.ne']; ring]
      exact hb
  · have hk_lt : k < 2 * K ^ n - 1 := not_le.mp htop
    have hk_le : (k : ℝ) * (L / 2) ≤ a + R :=
      (le_div_iff₀ (by positivity)).mp (Nat.floor_le hu_nn)
    have hk_gt : a + R < ((k : ℝ) + 1) * (L / 2) :=
      (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one u)
    rcases Nat.even_or_odd k with ⟨jval, hjval⟩ | ⟨jval, hjval⟩
    · left
      let j : Fin (K ^ n) := ⟨jval, by omega⟩
      refine ⟨j, (Icc_subset_Icc ?_ ?_).trans (himage 0 j)⟩
      · have hkj : (k : ℝ) = 2 * (j : ℝ) := by simp only [j, hjval]; push_cast; ring
        rw [hkj] at hk_le
        linarith
      · have hkj : (k : ℝ) = 2 * (j : ℝ) := by simp only [j, hjval]; push_cast; ring
        rw [hkj] at hk_gt
        linarith [hhalfL]
    · right
      let j : Fin (K ^ n) := ⟨jval, by omega⟩
      refine ⟨j, (Icc_subset_Icc ?_ ?_).trans (himage (R / (K : ℝ) ^ n) j)⟩
      · have hkj : (k : ℝ) = 2 * (j : ℝ) + 1 := by simp only [j, hjval]; push_cast; ring
        rw [hkj] at hk_le
        linarith [hhalfL]
      · have hkj : (k : ℝ) = 2 * (j : ℝ) + 1 := by simp only [j, hjval]; push_cast; ring
        rw [hkj] at hk_gt
        linarith [hhalfL]

/-- **Shared two-shifted-grid covering transfer**: given uniform $K$-adic $\ell^2(L^p)$ decoupling
with constant $D$ over `IsCurvedPhase c_eta M` ($1 \le p \le \infty$), any finite family of curve
packets supported over subintervals $I_i \subseteq [-R, R]$ of width $\le R / K^n$ and vertical
thickness $\le (R / K^n)^2$ with at most $B$ intervals inside any interval of length $2 R / K^n$
satisfies $\ell^2(L^p)$ decoupling with constant $2 \sqrt{B} \, D$. -/
theorem decoupling_of_covered_intervals {ι : Type*} {c_eta M R : ℝ} {K n B : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hK : 1 ≤ K) (hR : 0 < R) {D : ℝ≥0∞}
    (hDec : ∀ η' : ℝ → ℝ, IsCurvedPhase η' c_eta M →
      ∀ g : Fin (K ^ n) → EuclideanSpace ℝ (Fin 2) → ℂ, IsKAdicSupported K η' n g →
        eLpNorm (∑ j : Fin (K ^ n), g j) p volume ≤
          D * finsetLpMixedNorm Finset.univ 2 p g volume)
    {η : ℝ → ℝ} (hη : IsCurvedPhase η c_eta M)
    (s : Finset ι) (I : ι → Set ℝ) (f : ι → EuclideanSpace ℝ (Fin 2) → ℂ)
    (hf : ∀ i ∈ s, IsCurvePacket (curveNbhd η ((R / (K : ℝ) ^ n) ^ 2) (I i)) (f i))
    (hI : ∀ i ∈ s, ∃ a b : ℝ, I i ⊆ Icc a b ∧ -R ≤ a ∧ b ≤ R ∧ b - a ≤ R / (K : ℝ) ^ n)
    (hmult : ∀ m : ℝ, ∀ t ⊆ s, (∀ i ∈ t, I i ⊆ Icc m (m + 2 * R / (K : ℝ) ^ n)) → t.card ≤ B) :
    eLpNorm (∑ i ∈ s, f i) p volume ≤
      2 * (B : ℝ≥0∞) ^ (1 / (2 : ℝ)) * D * finsetLpMixedNorm s 2 p f volume := by
  classical
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKn_pos : (0 : ℝ) < (K : ℝ) ^ n := pow_pos hKpos n
  let L : ℝ := 2 * R / (K : ℝ) ^ n
  let gridImg : Bool → Fin (K ^ n) → Set ℝ := fun b j ↦
    (fun u : ℝ ↦ (if b then R / (K : ℝ) ^ n else 0) + R * u) '' kAdicInterval K n j
  have hcov : ∀ i ∈ s, ∃ b : Bool, ∃ j : Fin (K ^ n), I i ⊆ gridImg b j := fun i hi ↦ by
    obtain ⟨a, b, hsub, ha, hb, hab⟩ := hI i hi
    rcases exists_shifted_kAdic_cover hK hR ha hb hab with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact ⟨false, j, hsub.trans hj⟩
    · exact ⟨true, j, hsub.trans hj⟩
  let assignB : ι → Bool := fun i ↦
    if h : i ∈ s then (hcov i h).choose else false
  let assignJ : ι → Fin (K ^ n) := fun i ↦
    if h : i ∈ s then (hcov i h).choose_spec.choose else ⟨0, pow_pos (by omega) n⟩
  have hassign_sub : ∀ i ∈ s, I i ⊆ gridImg (assignB i) (assignJ i) := fun i hi ↦ by
    simp only [assignB, assignJ, dite_eq_left hi]
    exact (hcov i hi).choose_spec.choose_spec
  have hgrid_bound : ∀ b : Bool,
      let sb := s.filter fun i ↦ assignB i = b
      eLpNorm (∑ i ∈ sb, f i) p volume ≤
        (B : ℝ≥0∞) ^ (1 / (2 : ℝ)) * D * finsetLpMixedNorm s 2 p f volume := by
    intro b sb
    let m : ℝ := if b then R / (K : ℝ) ^ n else 0
    let bucket : Fin (K ^ n) → Finset ι := fun j ↦ sb.filter fun i ↦ assignJ i = j
    have hpart : (Finset.univ : Finset (Fin (K ^ n))).biUnion bucket = sb := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, bucket, Finset.mem_filter]
      exact ⟨fun ⟨_, hi, _⟩ ↦ hi, fun hi ↦ ⟨assignJ i, hi, rfl⟩⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (K ^ n))) bucket := by
      intro j₁ _ j₂ _ hne
      change Disjoint (bucket j₁) (bucket j₂)
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [bucket, Finset.mem_filter] at hi₁ hi₂
      exact hne (hi₁.2.symm.trans hi₂.2)
    have hsum_sb : ∑ i ∈ sb, f i = ∑ j : Fin (K ^ n), ∑ i ∈ bucket j, f i := by
      rw [← hpart, Finset.sum_biUnion hdisj]
    let H : Fin (K ^ n) → EuclideanSpace ℝ (Fin 2) → ℂ := fun j ↦ ∑ i ∈ bucket j, f i
    let ξ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![m, η m]
    let η' : ℝ → ℝ := rescalePhase η m R
    have hη' : IsCurvedPhase η' c_eta M := hη.rescalePhase m hR.ne'
    let g : Fin (K ^ n) → EuclideanSpace ℝ (Fin 2) → ℂ :=
      fun j ↦ rescalePacket ξ₀ (deriv η m) R hR.ne' (H j)
    have hg : IsKAdicSupported K η' n g := fun j ↦ by
      have hHj : IsCurvePacket (curveNbhd η ((R / (K : ℝ) ^ n) ^ 2) (gridImg b j)) (H j) :=
        isCurvePacket_finset_sum (bucket j) fun i hi ↦ by
          simp only [bucket, sb, Finset.mem_filter] at hi
          refine (hf i hi.1.1).mono (curveNbhd_mono le_rfl ?_)
          have := hassign_sub i hi.1.1
          rwa [hi.1.2, hi.2] at this
      have hresc := hHj.rescalePacket m hR
      have hthick : (R / (K : ℝ) ^ n) ^ 2 / R ^ 2 = ((K : ℝ) ^ (2 * n))⁻¹ := by
        rw [div_pow, div_div, mul_comm, ← div_div, div_self (pow_ne_zero 2 hR.ne'), one_div,
          ← pow_mul, mul_comm n 2]
      have hpre : (fun u : ℝ ↦ m + R * u) ⁻¹' gridImg b j = kAdicInterval K n j := by
        ext u
        simp only [Set.mem_preimage, gridImg, m, Set.mem_image]
        constructor
        · rintro ⟨v, hv, heq⟩
          have : v = u := mul_left_cancel₀ hR.ne' (add_left_cancel heq)
          rwa [← this]
        · intro hu; exact ⟨u, hu, rfl⟩
      rw [hthick, hpre] at hresc
      exact hresc
    have hdec := hDec η' hη' g hg
    set c : ℝ≥0∞ := (ENNReal.ofReal |R ^ 3|) ^ (1 / p.toReal)
    have hc0 : c ≠ 0 := by
      rcases eq_or_ne p ∞ with rfl | hp_top
      · simp [c]
      · refine (ENNReal.rpow_pos ?_ ENNReal.ofReal_ne_top).ne'
        exact ENNReal.ofReal_pos.mpr (abs_pos.mpr (pow_ne_zero 3 hR.ne'))
    have hc_top : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
    have hlhs : eLpNorm (∑ j : Fin (K ^ n), g j) p volume =
        c * eLpNorm (∑ j : Fin (K ^ n), H j) p volume := by
      rw [show ∑ j : Fin (K ^ n), g j =
          rescalePacket ξ₀ (deriv η m) R hR.ne' (∑ j : Fin (K ^ n), H j) from
        (rescalePacket_sum _ _ _ _ _ _).symm]
      exact eLpNorm_rescalePacket ξ₀ (deriv η m) R hR.ne' _ p
    have hrhs : finsetLpMixedNorm Finset.univ 2 p g volume =
        c * finsetLpMixedNorm Finset.univ 2 p H volume := by
      rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
        finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
        show (2 : ℝ≥0∞).toReal = 2 by simp]
      have hterm : ∀ j : Fin (K ^ n),
          eLpNorm (g j) p volume ^ (2 : ℝ) = c ^ (2 : ℝ) * eLpNorm (H j) p volume ^ (2 : ℝ) :=
        fun j ↦ by
          rw [show eLpNorm (g j) p volume = c * eLpNorm (H j) p volume from
            eLpNorm_rescalePacket ξ₀ (deriv η m) R hR.ne' _ p,
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      simp_rw [hterm]
      rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
    rw [hlhs, hrhs, mul_left_comm] at hdec
    have hH_dec : eLpNorm (∑ j : Fin (K ^ n), H j) p volume ≤
        D * finsetLpMixedNorm Finset.univ 2 p H volume := by
      calc eLpNorm (∑ j : Fin (K ^ n), H j) p volume
          = c⁻¹ * (c * eLpNorm (∑ j : Fin (K ^ n), H j) p volume) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc_top, one_mul]
        _ ≤ c⁻¹ * (c * (D * finsetLpMixedNorm Finset.univ 2 p H volume)) := by gcongr
        _ = D * finsetLpMixedNorm Finset.univ 2 p H volume := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc_top, one_mul]
    have hbucket_card : ∀ j : Fin (K ^ n), (bucket j).card ≤ B := fun j ↦ by
      let lo : ℝ := m - R + (j : ℝ) * L
      have hsub_icc : gridImg b j ⊆ Icc lo (lo + L) := by
        rintro _ ⟨u, hu, rfl⟩
        rw [mem_kAdicInterval_iff] at hu
        have hlo : m + R * (-1 + 2 * (j : ℝ) / (K : ℝ) ^ n) = lo := by
          simp only [lo, L]; ring
        have hhi : m + R * (-1 + 2 * ((j : ℝ) + 1) / (K : ℝ) ^ n) = lo + L := by
          simp only [lo, L]; ring
        exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      refine hmult lo (bucket j)
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) fun i hi ↦ ?_
      simp only [bucket, sb, Finset.mem_filter] at hi
      have := hassign_sub i hi.1.1
      rw [hi.1.2, hi.2] at this
      exact this.trans hsub_icc
    have hH_mixed : finsetLpMixedNorm Finset.univ 2 p H volume ≤
        (B : ℝ≥0∞) ^ (1 / (2 : ℝ)) * finsetLpMixedNorm s 2 p f volume := by
      rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
        finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
        show (2 : ℝ≥0∞).toReal = 2 by simp]
      have hterm : ∀ j : Fin (K ^ n),
          eLpNorm (H j) p volume ^ (2 : ℝ) ≤
            (B : ℝ≥0∞) * ∑ i ∈ bucket j, eLpNorm (f i) p volume ^ (2 : ℝ) := fun j ↦ by
        have hcs := eLpNorm_sum_le_card_rpow_mul_finsetLpMixedNorm (bucket j)
          hp (by norm_num : (1 : ℝ≥0∞) ≤ 2) ENNReal.ofNat_ne_top f volume
        rw [show (1 : ℝ) - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 by norm_num,
          finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
          show (2 : ℝ≥0∞).toReal = 2 by simp] at hcs
        calc eLpNorm (H j) p volume ^ (2 : ℝ)
            ≤ (((bucket j).card : ℝ≥0∞) ^ (1 / (2 : ℝ)) *
                (∑ i ∈ bucket j, eLpNorm (f i) p volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) :=
              ENNReal.rpow_le_rpow hcs (by positivity)
          _ = ((bucket j).card : ℝ≥0∞) * ∑ i ∈ bucket j, eLpNorm (f i) p volume ^ (2 : ℝ) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                ← ENNReal.rpow_mul]; norm_num
          _ ≤ (B : ℝ≥0∞) * ∑ i ∈ bucket j, eLpNorm (f i) p volume ^ (2 : ℝ) := by
              gcongr
              exact_mod_cast hbucket_card j
      calc (∑ j : Fin (K ^ n), eLpNorm (H j) p volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
          ≤ (∑ j : Fin (K ^ n), (B : ℝ≥0∞) *
              ∑ i ∈ bucket j, eLpNorm (f i) p volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
            ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ ↦ hterm j) (by positivity)
        _ = (B : ℝ≥0∞) ^ (1 / (2 : ℝ)) *
              (∑ i ∈ sb, eLpNorm (f i) p volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
            rw [← Finset.mul_sum, ← Finset.sum_biUnion hdisj, hpart,
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        _ ≤ (B : ℝ≥0∞) ^ (1 / (2 : ℝ)) *
              (∑ i ∈ s, eLpNorm (f i) p volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
            mul_le_mul' le_rfl <| ENNReal.rpow_le_rpow
              (Finset.sum_le_sum_of_subset (f := fun i ↦ eLpNorm (f i) p volume ^ (2 : ℝ))
                (Finset.filter_subset (fun i ↦ assignB i = b) s))
              (by positivity)
    rw [hsum_sb]
    calc eLpNorm (∑ j : Fin (K ^ n), H j) p volume
        ≤ D * finsetLpMixedNorm Finset.univ 2 p H volume := hH_dec
      _ ≤ D * ((B : ℝ≥0∞) ^ (1 / (2 : ℝ)) * finsetLpMixedNorm s 2 p f volume) := by gcongr
      _ = (B : ℝ≥0∞) ^ (1 / (2 : ℝ)) * D * finsetLpMixedNorm s 2 p f volume := by ring
  have hsplit : ∑ i ∈ s, f i =
      (∑ i ∈ s.filter fun i ↦ assignB i = false, f i) +
        (∑ i ∈ s.filter fun i ↦ assignB i = true, f i) := by
    have hnot : (s.filter fun i ↦ ¬ assignB i = false) = s.filter fun i ↦ assignB i = true := by
      ext i
      simp only [Finset.mem_filter]
      cases assignB i <;> simp
    rw [← hnot, Finset.sum_filter_add_sum_filter_not]
  rw [hsplit]
  calc eLpNorm ((∑ i ∈ s.filter fun i ↦ assignB i = false, f i) +
          (∑ i ∈ s.filter fun i ↦ assignB i = true, f i)) p volume
      ≤ eLpNorm (∑ i ∈ s.filter fun i ↦ assignB i = false, f i) p volume +
          eLpNorm (∑ i ∈ s.filter fun i ↦ assignB i = true, f i) p volume :=
        eLpNorm_add_le hp
    _ ≤ (B : ℝ≥0∞) ^ (1 / (2 : ℝ)) * D * finsetLpMixedNorm s 2 p f volume +
          (B : ℝ≥0∞) ^ (1 / (2 : ℝ)) * D * finsetLpMixedNorm s 2 p f volume :=
        add_le_add (hgrid_bound false) (hgrid_bound true)
    _ = 2 * (B : ℝ≥0∞) ^ (1 / (2 : ℝ)) * D * finsetLpMixedNorm s 2 p f volume := by
        rw [two_mul]; ring

end CoveringTransfer

end MeasureTheory
