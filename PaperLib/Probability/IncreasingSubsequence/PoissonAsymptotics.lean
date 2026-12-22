module

public import PaperLib.Probability.IncreasingSubsequence.PoissonScaling

import PaperLib.Analysis.Subadditive.PositiveFekete
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Homogeneous Planar Poisson LIS Limit and Convergence in Probability

Unconditional proof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
exact limit $\lim_{T \to \infty} T^{-1} \mathbb{E}[\mathrm{LIS}_{\mathrm{meas}}(\Pi_{T^2})] = 2$
and convergence in probability on arbitrary non-degenerate rectangles for homogeneous planar Poisson
point processes:

1. **Fekete limit (`c ≤ 2`)**: superadditivity and the Burke upper bound from `PoissonScaling`
   combine with `PositiveFekete` (`Subadditive.tendsto_div_of_bdd`) to yield
   `homogPoissonLISMean T / T → c ∈ [0, 2]` with `homogPoissonLISMean T ≤ c * T`.
2. **Aldous–Diaconis hydrodynamic lower bound (`c = 2`)**: the coarsened Burke exit-point bound
   (`statGridAux_coarsened_exit_le`) together with Efron–Stein variance control and block-boundary
   optimization yields `2 ≤ 1 + c^2 / 4`, forcing `c = 2`.
3. **Chebyshev concentration and convergence in probability**
   (`tendstoInProb_measurePointLIS_rect`).

## Main declarations

- `ProbabilityTheory.exists_fekete_homogPoissonLISMean`,
  `ProbabilityTheory.tendsto_homogPoissonLISMean_div`,
  `ProbabilityTheory.measureReal_abs_measurePointLIS_sub_homog_le`,
  `ProbabilityTheory.tendstoInProb_measurePointLIS_rect`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Fekete Limit and Aldous–Diaconis Hydrodynamic Lower Bound (`c = 2`) -/

section FeketeAndAldousDiaconis

private lemma nsmul_homogPoissonLISMean_le {T : ℝ} (hT : 0 ≤ T) :
    ∀ k : ℕ, (k : ℝ) * homogPoissonLISMean T ≤ homogPoissonLISMean ((k : ℝ) * T)
  | 0 => by simp
  | k + 1 => by
      push_cast
      rw [add_mul, one_mul, add_mul, one_mul]
      exact (add_le_add (nsmul_homogPoissonLISMean_le hT k) le_rfl).trans
        (homogPoissonLISMean_add_le (mul_nonneg (Nat.cast_nonneg k) hT) hT)

/-- **Fekete limit for homogeneous planar Poisson LIS**: there exists a limiting slope
$c \in [0, 2]$ such that $T^{-1} \Phi_{\mathrm{hom}}(T) \to c$ as $T \to \infty$ and
$\Phi_{\mathrm{hom}}(T) \le c T$ for all $T \ge 0$. -/
lemma exists_fekete_homogPoissonLISMean :
    ∃ c ∈ Set.Icc (0 : ℝ) 2,
      Tendsto (fun T : ℝ ↦ homogPoissonLISMean T / T) atTop (𝓝 c) ∧
        ∀ T : ℝ, 0 ≤ T → homogPoissonLISMean T ≤ c * T := by
  let a : ℕ → ℝ := fun n ↦ -homogPoissonLISMean (n : ℝ)
  have ha_sub : Subadditive a := fun m n ↦ by
    dsimp [a]
    have hsup := homogPoissonLISMean_add_le (Nat.cast_nonneg m) (Nat.cast_nonneg n)
    push_cast at hsup ⊢
    linarith
  have ha_bdd : ∀ n : ℕ, 1 ≤ n → (-2 : ℝ) * (n : ℝ) ≤ a n ∧ a n ≤ 0 * (n : ℝ) := fun n _ ↦ by
    dsimp [a]
    exact ⟨by linarith [homogPoissonLISMean_le_two_mul (Nat.cast_nonneg (α := ℝ) n)],
      by linarith [homogPoissonLISMean_nonneg (n : ℝ)]⟩
  obtain ⟨L, hLmem, hLtend⟩ := Subadditive.tendsto_div_of_bdd ha_sub ha_bdd
  let c : ℝ := -L
  have hc_mem : c ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith [hLmem.2], by linarith [hLmem.1]⟩
  have hctend_nat : Tendsto (fun n : ℕ ↦ homogPoissonLISMean (n : ℝ) / (n : ℝ)) atTop (𝓝 c) := by
    have heq : (fun n : ℕ ↦ homogPoissonLISMean (n : ℝ) / (n : ℝ)) =
        fun n : ℕ ↦ -(a n / (n : ℝ)) := by funext n; dsimp [a]; ring
    rw [heq]; exact hLtend.neg
  have hnat_le : ∀ n : ℕ, 1 ≤ n → homogPoissonLISMean (n : ℝ) ≤ c * (n : ℝ) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsub : Tendsto (fun k : ℕ ↦ homogPoissonLISMean (((k + 1) * n : ℕ) : ℝ) /
        (((k + 1) * n : ℕ) : ℝ)) atTop (𝓝 c) :=
      hctend_nat.comp (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun k hk ↦ by nlinarith⟩)
    have hle_k : ∀ k : ℕ, homogPoissonLISMean (n : ℝ) / (n : ℝ) ≤
        homogPoissonLISMean (((k + 1) * n : ℕ) : ℝ) / (((k + 1) * n : ℕ) : ℝ) := fun k ↦ by
      have hk1 : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hmul := nsmul_homogPoissonLISMean_le (Nat.cast_nonneg (α := ℝ) n) (k + 1)
      push_cast at hmul ⊢
      rw [div_le_div_iff₀ hn_pos (by positivity)]
      nlinarith
    exact (div_le_iff₀ hn_pos).mp (ge_of_tendsto hsub (Filter.Eventually.of_forall hle_k))
  have hreal_le : ∀ T : ℝ, 0 ≤ T → homogPoissonLISMean T ≤ c * T := fun T hT ↦ by
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · simp
    have hk_le : ∀ k : ℕ, 1 ≤ k → homogPoissonLISMean T ≤ c * T + c / (k : ℝ) := fun k hk ↦ by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      let m : ℕ := ⌈(k : ℝ) * T⌉₊
      have hm1 : 1 ≤ m := Nat.ceil_pos.mpr (mul_pos hk_pos hTpos)
      have hm_lt : (m : ℝ) < (k : ℝ) * T + 1 := Nat.ceil_lt_add_one (mul_nonneg hk_pos.le hTpos.le)
      have h1 : (k : ℝ) * homogPoissonLISMean T ≤ homogPoissonLISMean ((k : ℝ) * T) :=
        nsmul_homogPoissonLISMean_le hTpos.le k
      have h2 : homogPoissonLISMean ((k : ℝ) * T) ≤ homogPoissonLISMean (m : ℝ) :=
        homogPoissonLISMean_mono (Nat.le_ceil _)
      have h3 : homogPoissonLISMean (m : ℝ) ≤ c * (m : ℝ) := hnat_le m hm1
      have h4 : c * (m : ℝ) ≤ c * ((k : ℝ) * T + 1) :=
        mul_le_mul_of_nonneg_left hm_lt.le hc_mem.1
      have h5 : (k : ℝ) * homogPoissonLISMean T ≤ (k : ℝ) * (c * T + c / (k : ℝ)) := by
        calc (k : ℝ) * homogPoissonLISMean T ≤ c * ((k : ℝ) * T + 1) :=
              h1.trans (h2.trans (h3.trans h4))
          _ = (k : ℝ) * (c * T + c / (k : ℝ)) := by field_simp [hk_pos.ne']
      exact le_of_mul_le_mul_left h5 hk_pos
    have htend0 : Tendsto (fun k : ℕ ↦ c * T + c / (k : ℝ)) atTop (𝓝 (c * T)) := by
      simpa using (tendsto_const_nhds (x := c * T)).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    exact ge_of_tendsto htend0 (Filter.eventually_atTop.mpr ⟨1, hk_le⟩)
  have hlow_t : Tendsto (fun T : ℝ ↦ (⌊T⌋₊ : ℝ) / T *
      (homogPoissonLISMean (⌊T⌋₊ : ℝ) / (⌊T⌋₊ : ℝ))) atTop (𝓝 c) := by
    have hfl : Tendsto (fun T : ℝ ↦ (⌊T⌋₊ : ℝ) / T) atTop (𝓝 1) :=
      tendsto_nat_floor_div_atTop
    have hcomp := hctend_nat.comp (tendsto_nat_floor_atTop (α := ℝ))
    simpa [one_mul] using hfl.mul hcomp
  have hup_t : Tendsto (fun T : ℝ ↦ (⌈T⌉₊ : ℝ) / T *
      (homogPoissonLISMean (⌈T⌉₊ : ℝ) / (⌈T⌉₊ : ℝ))) atTop (𝓝 c) := by
    have hce : Tendsto (fun T : ℝ ↦ (⌈T⌉₊ : ℝ) / T) atTop (𝓝 1) := by
      have h1add : Tendsto (fun T : ℝ ↦ (1 : ℝ) + 1 / T) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      rw [add_zero] at h1add
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1add ?_ ?_
      · refine Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
        exact (one_le_div (by linarith)).mpr (Nat.le_ceil T)
      · refine Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
        rw [div_le_iff₀ (by linarith), add_mul, one_mul, div_mul_cancel₀ _ (by linarith)]
        exact (Nat.ceil_lt_add_one (by linarith)).le
    have hceil_top : Tendsto (fun T : ℝ ↦ ⌈T⌉₊) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦
        ⟨(N : ℝ), fun T hT ↦ Nat.cast_le.mp (hT.trans (Nat.le_ceil T))⟩
    have hcomp := hctend_nat.comp hceil_top
    simpa [one_mul] using hce.mul hcomp
  refine ⟨c, hc_mem, ?_, hreal_le⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t hup_t ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
    have hfl_pos : (0 : ℝ) < (⌊T⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hT
    have hle : homogPoissonLISMean (⌊T⌋₊ : ℝ) ≤ homogPoissonLISMean T :=
      homogPoissonLISMean_mono (Nat.floor_le (by linarith))
    calc (⌊T⌋₊ : ℝ) / T * (homogPoissonLISMean (⌊T⌋₊ : ℝ) / (⌊T⌋₊ : ℝ))
        = homogPoissonLISMean (⌊T⌋₊ : ℝ) / T := by field_simp [hfl_pos.ne']
      _ ≤ homogPoissonLISMean T / T := div_le_div_of_nonneg_right hle (by linarith)
  · refine Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
    have hce_pos : (0 : ℝ) < (⌈T⌉₊ : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by linarith))
    have hle : homogPoissonLISMean T ≤ homogPoissonLISMean (⌈T⌉₊ : ℝ) :=
      homogPoissonLISMean_mono (Nat.le_ceil T)
    calc homogPoissonLISMean T / T
        ≤ homogPoissonLISMean (⌈T⌉₊ : ℝ) / T := div_le_div_of_nonneg_right hle (by linarith)
      _ = (⌈T⌉₊ : ℝ) / T * (homogPoissonLISMean (⌈T⌉₊ : ℝ) / (⌈T⌉₊ : ℝ)) := by
          field_simp [hce_pos.ne']

private lemma boxGridLIS_planarGridCell_le_measurePointLIS_sum_dirac {ι : Type*}
    (s : Finset ι) (x : ι → ℝ × ℝ) {N i₀ i₁ j₀ j₁ : ℕ} (_hi₀ : i₀ ≤ i₁) (_hi₁ : i₁ ≤ N)
    (_hj₀ : j₀ ≤ j₁) (_hj₁ : j₁ ≤ N) (hN : 1 ≤ N) :
    let μ : Measure (ℝ × ℝ) := ∑ r ∈ s, Measure.dirac (x r)
    boxGridLIS (fun i j ↦ if 1 ≤ μ (planarGridCell 0 1 0 1 N N i j) then 1 else 0)
        i₀ i₁ j₀ j₁ ≤
      measurePointLIS μ ((i₀ : ℝ) / N) ((i₁ : ℝ) / N) ((j₀ : ℝ) / N) ((j₁ : ℝ) / N) := by
  classical
  intro μ
  let W : ℕ → ℕ → ℕ := fun i j ↦ if 1 ≤ μ (planarGridCell 0 1 0 1 N N i j) then 1 else 0
  have hW : ∀ i j, W i j ≤ 1 := fun i j ↦ by dsimp [W]; split_ifs <;> norm_num
  obtain ⟨C, hCsub, hCc, hC1, hCcard⟩ := exists_isGridChain_boxGridLIS_of_le_one hW i₀ i₁ j₀ j₁
  rw [isGridChain_iff] at hCc
  have hmem_of_one_le : ∀ {A : Set (ℝ × ℝ)}, MeasurableSet A → 1 ≤ μ A → ∃ r ∈ s, x r ∈ A :=
    fun {A} hA h1 ↦ by
      by_contra hnone
      push Not at hnone
      have hzero : μ A = 0 := by
        simp only [μ, sum_apply]
        exact Finset.sum_eq_zero fun r hr ↦ by
          rw [Measure.dirac_apply' _ hA, Set.indicator_of_notMem (hnone r hr)]
      rw [hzero] at h1
      exact one_pos.not_ge h1
  have hex_pt : ∀ p ∈ C, ∃ r ∈ s, x r ∈ planarGridCell 0 1 0 1 N N p.1 p.2 := fun p hp ↦ by
    have hp1 : 1 ≤ μ (planarGridCell 0 1 0 1 N N p.1 p.2) := by
      have hp' := hC1 p hp
      dsimp [W] at hp'
      split_ifs at hp' with h
      exact h
    exact hmem_of_one_le (measurableSet_planarGridCell 0 1 0 1 N N p.1 p.2) hp1
  let pick : ℕ × ℕ → ℝ × ℝ := fun p ↦
    if hp : p ∈ C then x (Classical.choose (hex_pt p hp)) else (0, 0)
  have hpick_mem : ∀ p ∈ C, pick p ∈ planarGridCell 0 1 0 1 N N p.1 p.2 := fun p hp ↦ by
    simpa [pick, hp] using (Classical.choose_spec (hex_pt p hp)).2
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcell_sub : ∀ p ∈ C,
      planarGridCell 0 1 0 1 N N p.1 p.2 ⊆
        Ico ((i₀ : ℝ) / N) ((i₁ : ℝ) / N) ×ˢ Ico ((j₀ : ℝ) / N) ((j₁ : ℝ) / N) := by
    intro p hp
    have hp' := Finset.mem_product.mp (hCsub hp)
    simp only [Finset.mem_Ico] at hp'
    rw [planarGridCell_def]
    refine prod_mono (Ico_subset_Ico ?_ ?_) (Ico_subset_Ico ?_ ?_)
    · have : (i₀ : ℝ) ≤ p.1 := Nat.cast_le.mpr hp'.1.1
      calc (i₀ : ℝ) / N ≤ (p.1 : ℝ) / N := div_le_div_of_nonneg_right this hNpos.le
        _ = 0 + (p.1 : ℝ) * (1 - 0) / N := by ring
    · have : (p.1 : ℝ) + 1 ≤ i₁ := by exact_mod_cast hp'.1.2
      calc 0 + ((p.1 : ℝ) + 1) * (1 - 0) / N = ((p.1 : ℝ) + 1) / N := by ring
        _ ≤ (i₁ : ℝ) / N := div_le_div_of_nonneg_right this hNpos.le
    · have : (j₀ : ℝ) ≤ p.2 := Nat.cast_le.mpr hp'.2.1
      calc (j₀ : ℝ) / N ≤ (p.2 : ℝ) / N := div_le_div_of_nonneg_right this hNpos.le
        _ = 0 + (p.2 : ℝ) * (1 - 0) / N := by ring
    · have : (p.2 : ℝ) + 1 ≤ j₁ := by exact_mod_cast hp'.2.2
      calc 0 + ((p.2 : ℝ) + 1) * (1 - 0) / N = ((p.2 : ℝ) + 1) / N := by ring
        _ ≤ (j₁ : ℝ) / N := div_le_div_of_nonneg_right this hNpos.le
  have hpick_inS : ∀ p ∈ C,
      pick p ∈ (s.image x).filter
        (· ∈ Ico ((i₀ : ℝ) / N) ((i₁ : ℝ) / N) ×ˢ Ico ((j₀ : ℝ) / N) ((j₁ : ℝ) / N)) :=
    fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨Classical.choose (hex_pt p hp),
      (Classical.choose_spec (hex_pt p hp)).1, by simp [pick, hp]⟩,
      hcell_sub p hp (hpick_mem p hp)⟩
  have hpick_lt1 : ∀ p ∈ C, ∀ q ∈ C, p.1 < q.1 → (pick p).1 < (pick q).1 := fun p hp q hq hpq ↦ by
    have h1 := hpick_mem p hp
    have h2 := hpick_mem q hq
    rw [planarGridCell_def, mem_prod, mem_Ico] at h1 h2
    have hbd : ((p.1 : ℝ) + 1) * (1 - 0) / N ≤ (q.1 : ℝ) * (1 - 0) / N := by
      have hle' : ((p.1 : ℝ) + 1) ≤ (q.1 : ℝ) := by exact_mod_cast hpq
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle' (by norm_num)) hNpos.le
    linarith [h1.1.2, h2.1.1]
  have hpick_lt2 : ∀ p ∈ C, ∀ q ∈ C, p.2 < q.2 → (pick p).2 < (pick q).2 := fun p hp q hq hpq ↦ by
    have h1 := hpick_mem p hp
    have h2 := hpick_mem q hq
    rw [planarGridCell_def, mem_prod, mem_Ico] at h1 h2
    have hbd : ((p.2 : ℝ) + 1) * (1 - 0) / N ≤ (q.2 : ℝ) * (1 - 0) / N := by
      have hle' : ((p.2 : ℝ) + 1) ≤ (q.2 : ℝ) := by exact_mod_cast hpq
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle' (by norm_num)) hNpos.le
    linarith [h1.2.2, h2.2.1]
  have hpick_inj : Set.InjOn pick (C : Set (ℕ × ℕ)) := fun p hp q hq heq ↦ by
    by_contra hpq
    rcases hCc p hp q hq hpq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (hpick_lt1 p hp q hq h1).ne (congrArg Prod.fst heq)
    · exact (hpick_lt1 q hq p hp h1).ne (congrArg Prod.fst heq).symm
  have hpick_chain : IsPlanarChain (C.image pick) := by
    rw [isPlanarChain_iff]
    intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
    have hpq : p ≠ q := fun h ↦ huv (congrArg pick h)
    rcases hCc p hp q hq hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hpick_lt1 p hp q hq h1, hpick_lt2 p hp q hq h2⟩
    · exact Or.inr ⟨hpick_lt1 q hq p hp h1, hpick_lt2 q hq p hp h2⟩
  rw [measurePointLIS_sum_dirac_eq, ← hCcard, ← Finset.card_image_of_injOn hpick_inj]
  exact card_le_finsetPointLIS (Finset.image_subset_iff.mpr hpick_inS) hpick_chain

private lemma measurable_boxGridLIS_nat_sub (N i₀ i₁ j₀ j₁ : ℕ) :
    Measurable (fun μ : Measure (ℝ × ℝ) ↦
      (boxGridLIS (fun i j ↦ if 1 ≤ μ (planarGridCell 0 1 0 1 N N i j) then 1 else 0)
        i₀ i₁ j₀ j₁ : ℝ)) := by
  let Φ : Measure (ℝ × ℝ) → (Fin (i₁ - i₀) × Fin (j₁ - j₀) → Bool) := fun μ p ↦
    if 1 ≤ μ (planarGridCell 0 1 0 1 N N (i₀ + p.1.val) (j₀ + p.2.val)) then true else false
  have hΦ : Measurable Φ := by
    rw [measurable_pi_iff]
    intro p
    exact Measurable.ite
      (measurableSet_Ici.preimage (Measure.measurable_coe
        (measurableSet_planarGridCell 0 1 0 1 N N (i₀ + p.1.val) (j₀ + p.2.val))))
      measurable_const measurable_const
  have heq : (fun μ : Measure (ℝ × ℝ) ↦
      (boxGridLIS (fun i j ↦ if 1 ≤ μ (planarGridCell 0 1 0 1 N N i j) then 1 else 0)
        i₀ i₁ j₀ j₁ : ℝ)) =
      (fun Z : Fin (i₁ - i₀) × Fin (j₁ - j₀) → Bool ↦
        (boxGridLIS (fun i j ↦
          if h : i < i₁ - i₀ ∧ j < j₁ - j₀ then (Z (⟨i, h.1⟩, ⟨j, h.2⟩)).toNat else 0)
          0 (i₁ - i₀) 0 (j₁ - j₀) : ℝ)) ∘ Φ := by
    funext μ
    simp only [Function.comp_apply, Nat.cast_inj, boxGridLIS_def, Nat.sub_zero, Nat.zero_add]
    rw [gridLIS_eq_sup_chain, gridLIS_eq_sup_chain]
    refine Finset.sup_congr rfl fun S hS ↦ Finset.sum_congr rfl fun q hq ↦ ?_
    have hq' := Finset.mem_product.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hq)
    simp only [Finset.mem_range] at hq'
    simp only [hq'.1, hq'.2, and_self, ↓reduceDIte, Φ]
    split_ifs <;> rfl
  rw [heq]
  exact (measurable_boxGridLIS_bool (i₁ - i₀) (j₁ - j₀)).comp hΦ

private lemma integral_sup'_le_add_sqrt {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] (hne : Finset.univ.Nonempty (α := ι))
    (X : ι → Ω → ℝ) (hX : ∀ q : ι, MemLp (X q) 2 P) {M V : ℝ}
    (_hV : 0 ≤ V) (hmean : ∀ q : ι, ∫ ω, X q ω ∂P ≤ M)
    (hvar : ∀ q : ι, variance (X q) P ≤ V) :
    ∫ ω, Finset.univ.sup' hne (fun q ↦ X q ω) ∂P ≤ M + Real.sqrt ((Fintype.card ι : ℝ) * V) := by
  let Y : ι → Ω → ℝ := fun q ω ↦ X q ω - ∫ x, X q x ∂P
  let D : Ω → ℝ := fun ω ↦ Real.sqrt (∑ q : ι, Y q ω ^ 2)
  have hY_mem : ∀ q, MemLp (Y q) 2 P := fun q ↦ (hX q).sub (memLp_const _)
  have hS_int : Integrable (fun ω ↦ ∑ q : ι, Y q ω ^ 2) P :=
    MeasureTheory.integrable_finsetSum _ fun q _ ↦ (hY_mem q).integrable_sq
  have hD_meas : AEStronglyMeasurable D P :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum _ fun q _ ↦
        (hY_mem q).aestronglyMeasurable.pow 2)
  have hD_lp : MemLp D 2 P := by
    rw [memLp_two_iff_integrable_sq hD_meas]
    refine hS_int.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact (Real.sq_sqrt (Finset.sum_nonneg fun q _ ↦ sq_nonneg (Y q ω))).symm
  have hsup_le : ∀ ω : Ω, Finset.univ.sup' hne (fun q ↦ X q ω) ≤ M + D ω := fun ω ↦ by
    refine Finset.sup'_le hne _ fun q _ ↦ ?_
    have hsq : Y q ω ^ 2 ≤ ∑ r : ι, Y r ω ^ 2 :=
      Finset.single_le_sum (fun r _ ↦ sq_nonneg (Y r ω)) (Finset.mem_univ q)
    have hleD : Y q ω ≤ D ω := (le_abs_self _).trans (Real.abs_le_sqrt hsq)
    have hXeq : X q ω = (∫ x, X q x ∂P) + Y q ω := by dsimp [Y]; ring
    linarith [hmean q]
  have hsup_int : Integrable (fun ω ↦ Finset.univ.sup' hne (fun q ↦ X q ω)) P := by
    have : (fun ω ↦ Finset.univ.sup' hne (fun q ↦ X q ω)) = Finset.univ.sup' hne X := by
      funext ω; exact (Finset.sup'_apply hne X ω).symm
    rw [this]
    exact Finset.sup'_induction (p := fun g ↦ Integrable g P) hne X (fun _ hf _ hg ↦ hf.sup hg)
      fun q _ ↦ (hX q).integrable one_le_two
  have hvar_nonneg := variance_nonneg D P
  rw [variance_eq_sub hD_lp] at hvar_nonneg
  have hED2 : (∫ ω, D ω ∂P) ^ 2 ≤ ∫ ω, D ω ^ 2 ∂P := by
    simpa only [Pi.pow_apply, sub_nonneg] using hvar_nonneg
  have hY_int0 : ∀ q, ∫ ω, Y q ω ∂P = 0 := fun q ↦ by
    dsimp [Y]
    rw [integral_sub ((hX q).integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hED_sq : (∫ ω, D ω ∂P) ^ 2 ≤ ∑ q : ι, variance (X q) P := by
    calc (∫ ω, D ω ∂P) ^ 2
        ≤ ∫ ω, D ω ^ 2 ∂P := hED2
      _ = ∫ ω, ∑ q : ι, Y q ω ^ 2 ∂P := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
          exact Real.sq_sqrt (Finset.sum_nonneg fun q _ ↦ sq_nonneg (Y q ω))
      _ = ∑ q : ι, ∫ ω, Y q ω ^ 2 ∂P :=
          MeasureTheory.integral_finsetSum _ fun q _ ↦ (hY_mem q).integrable_sq
      _ = ∑ q : ι, variance (X q) P := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          have hv1 : variance (Y q) P = ∫ ω, Y q ω ^ 2 ∂P := by
            rw [variance_eq_sub (hY_mem q), hY_int0 q, zero_pow two_ne_zero, sub_zero]
            rfl
          have hv2 : variance (Y q) P = variance (X q) P :=
            variance_sub_const (hX q).aestronglyMeasurable _
          exact hv1.symm.trans hv2
  have hED_le : ∫ ω, D ω ∂P ≤ Real.sqrt ((Fintype.card ι : ℝ) * V) := by
    have hsum_le : ∑ q : ι, variance (X q) P ≤ (Fintype.card ι : ℝ) * V := by
      calc ∑ q : ι, variance (X q) P ≤ ∑ _q : ι, V := Finset.sum_le_sum fun q _ ↦ hvar q
        _ = (Fintype.card ι : ℝ) * V := by simp
    exact Real.le_sqrt_of_sq_le (hED_sq.trans hsum_le)
  calc ∫ ω, Finset.univ.sup' hne (fun q ↦ X q ω) ∂P
      ≤ ∫ ω, (M + D ω) ∂P :=
          integral_mono hsup_int ((integrable_const M).add (hD_lp.integrable one_le_two)) hsup_le
    _ = M + ∫ ω, D ω ∂P := by
          rw [integral_add (integrable_const M) (hD_lp.integrable one_le_two),
            integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ M + Real.sqrt ((Fintype.card ι : ℝ) * V) := by linarith [hED_le]

private lemma measurable_boolToReal : Measurable (fun b : Bool ↦ (b.toNat : ℝ)) :=
  measurable_from_top

private lemma bernoulliSum_mean_var_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {E : Fin N → Ω → Bool} {α : unitInterval}
    (hE_meas : ∀ k, Measurable (E k))
    (hE_law : ∀ k, HasLaw (E k) (bernoulliMeasure true false α) P)
    (hE_ind : iIndepFun E P) (r_bd : ℕ) (hr_bd : r_bd ≤ N) :
    let E' : Ω → ℕ → Bool := fun ω k ↦ if h : k < N then E ⟨k, h⟩ ω else false
    (∫ ω, ((∑ k ∈ Finset.range r_bd, (E' ω k).toNat : ℕ) : ℝ) ∂P = (r_bd : ℝ) * (α : ℝ)) ∧
    variance (fun ω ↦ ((∑ k ∈ Finset.range r_bd, (E' ω k).toNat : ℕ) : ℝ)) P ≤
      (r_bd : ℝ) * (α : ℝ) := by
  intro E'
  let g : ℕ → Ω → ℝ := fun k ω ↦ if h : k < N then ((E ⟨k, h⟩ ω).toNat : ℝ) else 0
  have hsum_eq : (fun ω ↦ ((∑ k ∈ Finset.range r_bd, (E' ω k).toNat : ℕ) : ℝ)) =
      ∑ k ∈ Finset.range r_bd, g k := by
    funext ω
    push_cast
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [E', g]
    split_ifs <;> simp
  have hg_mem : ∀ k ∈ Finset.range r_bd, MemLp (g k) 2 P := fun k hk ↦ by
    have hkN : k < N := (Finset.mem_range.mp hk).trans_le hr_bd
    refine MemLp.of_bound ?_ 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    · rw [show g k = (fun b : Bool ↦ (b.toNat : ℝ)) ∘ E ⟨k, hkN⟩ by
        funext ω; simp [g, hkN]]
      exact (measurable_boolToReal.comp (hE_meas ⟨k, hkN⟩)).aestronglyMeasurable
    · simp only [g, hkN, ↓reduceDIte, Real.norm_natCast]
      cases E ⟨k, hkN⟩ ω <;> norm_num
  have hg_mean : ∀ k ∈ Finset.range r_bd, ∫ ω, g k ω ∂P = (α : ℝ) := fun k hk ↦ by
    have hkN : k < N := (Finset.mem_range.mp hk).trans_le hr_bd
    have heq : g k = (fun b : Bool ↦ (b.toNat : ℝ)) ∘ E ⟨k, hkN⟩ := by
      funext ω; simp [g, hkN]
    rw [heq]
    have hc := (hE_law ⟨k, hkN⟩).integral_comp measurable_boolToReal.aestronglyMeasurable
    change ∫ ω, ((fun b : Bool ↦ (b.toNat : ℝ)) ∘ E ⟨k, hkN⟩) ω ∂P =
      ∫ b : Bool, (b.toNat : ℝ) ∂bernoulliMeasure true false α at hc
    rw [hc, integral_bernoulliMeasure]
    simp
  have hg_var : ∀ k ∈ Finset.range r_bd, variance (g k) P ≤ (α : ℝ) := fun k hk ↦ by
    rw [variance_eq_sub (hg_mem k hk)]
    have hsq_eq : (fun ω ↦ (g k ω) ^ 2) = g k := by
      funext ω
      simp only [g]
      split_ifs with h
      · cases E ⟨k, h⟩ ω <;> norm_num
      · norm_num
    have hsq2 : ∫ ω, ((g k) ^ 2) ω ∂P = (α : ℝ) := by
      simpa only [Pi.pow_apply, hsq_eq] using hg_mean k hk
    rw [hsq2, hg_mean k hk]
    nlinarith [sq_nonneg (α : ℝ)]
  have hg_pair : ((Finset.range r_bd : Set ℕ)).Pairwise fun k₁ k₂ ↦ g k₁ ⟂ᵢ[P] g k₂ := by
    intro k₁ hk₁ k₂ hk₂ hne
    have hk₁N : k₁ < N := (Finset.mem_range.mp hk₁).trans_le hr_bd
    have hk₂N : k₂ < N := (Finset.mem_range.mp hk₂).trans_le hr_bd
    have hind := hE_ind.indepFun (show (⟨k₁, hk₁N⟩ : Fin N) ≠ ⟨k₂, hk₂N⟩ from
      fun h ↦ hne (congrArg Fin.val h))
    rw [show g k₁ = (fun b : Bool ↦ (b.toNat : ℝ)) ∘ E ⟨k₁, hk₁N⟩ by
        funext ω; simp [g, hk₁N],
      show g k₂ = (fun b : Bool ↦ (b.toNat : ℝ)) ∘ E ⟨k₂, hk₂N⟩ by
        funext ω; simp [g, hk₂N]]
    exact hind.comp measurable_boolToReal measurable_boolToReal
  rw [hsum_eq]
  refine ⟨?_, ?_⟩
  · rw [show (∑ k ∈ Finset.range r_bd, g k) = fun ω ↦ ∑ k ∈ Finset.range r_bd, g k ω from
        funext fun ω ↦ Finset.sum_apply ω _ g,
      MeasureTheory.integral_finsetSum _ fun k hk ↦ (hg_mem k hk).integrable one_le_two]
    calc ∑ k ∈ Finset.range r_bd, ∫ ω, g k ω ∂P
        = ∑ _k ∈ Finset.range r_bd, (α : ℝ) := Finset.sum_congr rfl hg_mean
      _ = (r_bd : ℝ) * (α : ℝ) := by simp
  · rw [IndepFun.variance_sum hg_mem hg_pair]
    calc ∑ k ∈ Finset.range r_bd, variance (g k) P
        ≤ ∑ _k ∈ Finset.range r_bd, (α : ℝ) := Finset.sum_le_sum hg_var
      _ = (r_bd : ℝ) * (α : ℝ) := by simp

private lemma unitSquare_cell_measure_subgrid (r : ℝ≥0) (N : ℕ) (hN : 1 ≤ N) {i j : ℕ}
    (hi : i < N) (hj : j < N) :
    ((r : ℝ≥0∞) • (volume : Measure (ℝ × ℝ)).restrict (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1))
        (planarGridCell 0 1 0 1 N N i j) =
      ENNReal.ofReal ((r : ℝ) / (N : ℝ) ^ 2) := by
  have hsub := planarGridCell_subset (a := (0 : ℝ)) (b := 1) (c := 0) (d := 1) hi hj
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply' (measurableSet_Ico.prod measurableSet_Ico),
    inter_eq_left.mpr hsub, planarGridCell_def, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ico, Real.volume_Ico]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdx : 0 + ((i : ℝ) + 1) * (1 - 0) / N - (0 + (i : ℝ) * (1 - 0) / N) = (N : ℝ)⁻¹ := by
    field_simp [hNpos.ne']; ring
  have hdy : 0 + ((j : ℝ) + 1) * (1 - 0) / N - (0 + (j : ℝ) * (1 - 0) / N) = (N : ℝ)⁻¹ := by
    field_simp [hNpos.ne']; ring
  rw [hdx, hdy, ← ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul r.coe_nonneg]
  congr 1
  field_simp [hNpos.ne']

private lemma poisson_subgrid_mean_var_le {Ω : Type*} [MeasurableSpace Ω] {P' : Measure Ω}
    [IsProbabilityMeasure P'] {T : ℝ} (hT : 0 < T) {N : ℕ} (hN1 : 1 ≤ N)
    {pw : unitInterval} (hpw : (pw : ℝ) = 1 - Real.exp (-(T / N) ^ 2))
    {W : Fin N → Fin N → Ω → Bool} (hW_meas : ∀ i j, Measurable (W i j))
    (hW_law : ∀ i j, HasLaw (W i j) (bernoulliMeasure true false pw) P')
    (hW_ind : iIndepFun (fun p : Fin N × Fin N ↦ W p.1 p.2) P')
    {i₀ j₀ : ℕ} (hi₀ : i₀ < N) (hj₀ : j₀ < N) :
    let W' : Ω → ℕ → ℕ → Bool := fun ω i j ↦
      if h : i < N ∧ j < N then W ⟨i, h.1⟩ ⟨j, h.2⟩ ω else false
    let L : Ω → ℝ := fun ω ↦ (boxGridLIS (fun i j ↦ (W' ω i j).toNat) i₀ N j₀ N : ℝ)
    MemLp L 2 P' ∧
    ∫ ω, L ω ∂P' ≤ homogPoissonLISMean (T * Real.sqrt ((1 - (i₀ : ℝ) / N) * (1 - (j₀ : ℝ) / N))) ∧
    variance L P' ≤ ∫ ω, L ω ∂P' := by
  intro W' L
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  let Wsub : Fin (N - i₀) → Fin (N - j₀) → Ω → Bool := fun i j ω ↦
    W ⟨i₀ + i.val, by omega⟩ ⟨j₀ + j.val, by omega⟩ ω
  have hWsub_meas : ∀ i j, Measurable (Wsub i j) := fun i j ↦ hW_meas _ _
  have hWsub_ind : iIndepFun (fun p : Fin (N - i₀) × Fin (N - j₀) ↦ Wsub p.1 p.2) P' := by
    let e : Fin (N - i₀) × Fin (N - j₀) → Fin N × Fin N := fun p ↦
      (⟨i₀ + p.1.val, by omega⟩, ⟨j₀ + p.2.val, by omega⟩)
    have hinj : Function.Injective e := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      simp only [e, Prod.mk.injEq, Fin.ext_iff] at h
      exact Prod.ext (Fin.ext (Nat.add_left_cancel h.1)) (Fin.ext (Nat.add_left_cancel h.2))
    exact hW_ind.precomp hinj
  have hL_eq : L = fun ω ↦ (boxGridLIS (fun i j ↦
      if h : i < N - i₀ ∧ j < N - j₀ then (Wsub ⟨i, h.1⟩ ⟨j, h.2⟩ ω).toNat else 0)
      0 (N - i₀) 0 (N - j₀) : ℝ) := by
    funext ω
    simp only [L, boxGridLIS_def, Nat.sub_zero, Nat.zero_add, Nat.cast_inj]
    rw [gridLIS_eq_sup_chain, gridLIS_eq_sup_chain]
    refine Finset.sup_congr rfl fun S hS ↦ Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' := Finset.mem_product.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hp)
    simp only [Finset.mem_range] at hp'
    have hi : i₀ + p.1 < N := by omega
    have hj : j₀ + p.2 < N := by omega
    simp [W', Wsub, hp'.1, hp'.2, hi, hj]
  have hL_mem : MemLp L 2 P' := by
    rw [hL_eq]
    exact memLp_boxGridLIS_iIndepFun Wsub hWsub_meas
  have hL_var : variance L P' ≤ ∫ ω, L ω ∂P' := by
    rw [hL_eq]
    exact variance_boxGridLIS_iIndepFun_le Wsub hWsub_meas hWsub_ind
  let r : ℝ≥0 := Real.toNNReal (T ^ 2)
  have hr : (r : ℝ) = T ^ 2 := Real.coe_toNNReal (T ^ 2) (sq_nonneg T)
  let P := unitSquarePoissonLaw r
  let B₀ : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1
  have hN_prm := isPoissonRandomMeasure_unitSquarePoissonLaw r
  let Z : Fin N → Fin N → Measure (ℝ × ℝ) → Bool := fun i j μ ↦
    if 1 ≤ μ (planarGridCell 0 1 0 1 N N i.val j.val) then true else false
  have hZ_meas : ∀ i j, Measurable (Z i j) := fun i j ↦
    Measurable.ite (measurableSet_Ici.preimage (Measure.measurable_coe
      (measurableSet_planarGridCell 0 1 0 1 N N i.val j.val))) measurable_const measurable_const
  have hZ_law : ∀ i j, HasLaw (Z i j) (bernoulliMeasure true false pw) P := fun i j ↦ by
    refine hasLaw_bool_of_measureReal_true (hZ_meas i j) ?_
    have heq_set : {μ : Measure (ℝ × ℝ) | Z i j μ = true} =
        {μ : Measure (ℝ × ℝ) | 1 ≤ μ (planarGridCell 0 1 0 1 N N i.val j.val)} := by
      ext μ; simp [Z]
    have hcell := unitSquare_cell_measure_subgrid r N hN1 i.isLt j.isLt
    have hΛ_lt : ((r : ℝ≥0∞) • (volume : Measure (ℝ × ℝ)).restrict B₀)
        (planarGridCell 0 1 0 1 N N i.val j.val) < ∞ := by
      rw [hcell]; exact ENNReal.ofReal_lt_top
    rw [heq_set]
    change P.real {μ : Measure (ℝ × ℝ) | 1 ≤ id μ (planarGridCell 0 1 0 1 N N i.val j.val)} =
        (pw : ℝ)
    rw [measureReal_ge_one_of_isPoisson hN_prm
      (measurableSet_planarGridCell 0 1 0 1 N N i.val j.val) hΛ_lt, hcell,
      ENNReal.toReal_ofReal (by positivity), hr, hpw, div_pow]
  have hZ_ind : iIndepFun (fun p : Fin N × Fin N ↦ Z p.1 p.2) P := by
    have hEv := hN_prm.iIndepFun_eval
      (fun p : Fin N × Fin N ↦ measurableSet_planarGridCell 0 1 0 1 N N p.1.val p.2.val)
      (pairwise_disjoint_planarGridCell 0 1 0 1 N N)
    exact hEv.comp (fun _ ↦ fun t : ℝ≥0∞ ↦ if 1 ≤ t then true else false)
      (fun _ ↦ measurable_const.ite measurableSet_Ici measurable_const)
  have hZ_pi := hZ_ind.hasLaw_pi (fun p : Fin N × Fin N ↦ hZ_law p.1 p.2)
  have hW_pi := hW_ind.hasLaw_pi (fun p : Fin N × Fin N ↦ hW_law p.1 p.2)
  let g : (Fin N × Fin N → Bool) → ℝ := fun X ↦
    (boxGridLIS (fun i j ↦
      if h : i < N ∧ j < N then (X (⟨i, h.1⟩, ⟨j, h.2⟩)).toNat else 0) i₀ N j₀ N : ℝ)
  have hg_meas : Measurable g := measurable_of_finite _
  have hL_eq_g : L = g ∘ (fun ω (p : Fin N × Fin N) ↦ W p.1 p.2 ω) := by
    funext ω
    simp only [Function.comp_apply, L, g, Nat.cast_inj]
    refine boxGridLIS_congr_weights fun i hi j hj ↦ ?_
    have hiN : i < N := (Finset.mem_Ico.mp hi).2
    have hjN : j < N := (Finset.mem_Ico.mp hj).2
    simp only [W', hiN, hjN, and_self, ↓reduceDIte]
  have hZ_eq_g : (fun μ : Measure (ℝ × ℝ) ↦ (boxGridLIS
      (fun i j ↦ if 1 ≤ μ (planarGridCell 0 1 0 1 N N i j) then 1 else 0) i₀ N j₀ N : ℝ)) =
      g ∘ (fun μ (p : Fin N × Fin N) ↦ Z p.1 p.2 μ) := by
    funext μ
    simp only [Function.comp_apply, g, Nat.cast_inj]
    refine boxGridLIS_congr_weights fun i hi j hj ↦ ?_
    have hiN : i < N := (Finset.mem_Ico.mp hi).2
    have hjN : j < N := (Finset.mem_Ico.mp hj).2
    simp only [hiN, hjN, and_self, ↓reduceDIte, Z]
    split_ifs <;> rfl
  have hE_eq : ∫ ω, L ω ∂P' = ∫ μ, (boxGridLIS
      (fun i j ↦ if 1 ≤ μ (planarGridCell 0 1 0 1 N N i j) then 1 else 0) i₀ N j₀ N : ℝ) ∂P := by
    rw [hL_eq_g, hW_pi.integral_comp hg_meas.aestronglyMeasurable,
      hZ_eq_g, hZ_pi.integral_comp hg_meas.aestronglyMeasurable]
  let Λ := (r : ℝ≥0∞) • (volume : Measure (ℝ × ℝ)).restrict B₀
  have : IsFiniteMeasure Λ := ⟨by
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ico]
    norm_num⟩
  have hae_le : ∀ᵐ μ ∂P, (boxGridLIS (fun i j ↦
      if 1 ≤ μ (planarGridCell 0 1 0 1 N N i j) then 1 else 0) i₀ N j₀ N : ℝ) ≤
      (measurePointLIS μ ((i₀ : ℝ) / N) 1 ((j₀ : ℝ) / N) 1 : ℝ) := by
    let Q : Measure (ℝ × ℝ) → Prop := fun μ ↦
      boxGridLIS (fun i j ↦ if 1 ≤ μ (planarGridCell 0 1 0 1 N N i j) then 1 else 0)
        i₀ N j₀ N ≤ measurePointLIS μ ((i₀ : ℝ) / N) 1 ((j₀ : ℝ) / N) 1
    have hQ_meas : MeasurableSet {μ : Measure (ℝ × ℝ) | Q μ} := by
      let φ : Measure (ℝ × ℝ) → ℝ := fun μ ↦
        (boxGridLIS (fun i j ↦ if 1 ≤ μ (planarGridCell 0 1 0 1 N N i j) then 1 else 0)
          i₀ N j₀ N : ℝ) - (measurePointLIS μ ((i₀ : ℝ) / N) 1 ((j₀ : ℝ) / N) 1 : ℝ)
      have hφ : Measurable φ :=
        (measurable_boxGridLIS_nat_sub N i₀ N j₀ N).sub
          (measurable_measurePointLIS ((i₀ : ℝ) / N) 1 ((j₀ : ℝ) / N) 1)
      have heq : {μ : Measure (ℝ × ℝ) | Q μ} = φ ⁻¹' Iic 0 := by
        ext μ; simp [Q, φ]
      rw [heq]; exact measurableSet_Iic.preimage hφ
    have hraw := ae_of_forall_sum_dirac_finitePoissonLawOf Λ hQ_meas fun n x ↦ by
      have h := boxGridLIS_planarGridCell_le_measurePointLIS_sum_dirac Finset.univ x
        hi₀.le le_rfl hj₀.le le_rfl hN1
      rw [div_self hNpos.ne'] at h
      exact h
    have hraw' : ∀ᵐ μ ∂P, Q μ := by
      change ∀ᵐ μ ∂unitSquarePoissonLaw r, Q μ
      rw [unitSquarePoissonLaw_def]
      exact hraw
    refine hraw'.mono fun μ hμ ↦ ?_
    exact_mod_cast hμ
  let B' : Set (ℝ × ℝ) := Ico ((i₀ : ℝ) / N) 1 ×ˢ Ico ((j₀ : ℝ) / N) 1
  have hB'_sub : B' ⊆ B₀ := by
    refine prod_mono (Ico_subset_Ico ?_ le_rfl) (Ico_subset_Ico ?_ le_rfl) <;> positivity
  have hΛ_B' : Λ.restrict B' = ENNReal.ofReal (r : ℝ) • (volume : Measure (ℝ × ℝ)).restrict B' := by
    rw [Measure.restrict_smul, Measure.restrict_restrict_of_subset hB'_sub,
      ENNReal.ofReal_coe_nnreal]
  have hΛB'_lt : Λ B' < ∞ := lt_of_le_of_lt (measure_mono hB'_sub) (measure_lt_top Λ B₀)
  have hi₀_lt : (i₀ : ℝ) / N < 1 := (div_lt_one hNpos).mpr (by exact_mod_cast hi₀)
  have hj₀_lt : (j₀ : ℝ) / N < 1 := (div_lt_one hNpos).mpr (by exact_mod_cast hj₀)
  have hE_homog : ∫ μ, (measurePointLIS μ ((i₀ : ℝ) / N) 1 ((j₀ : ℝ) / N) 1 : ℝ) ∂P =
      homogPoissonLISMean (T * Real.sqrt ((1 - (i₀ : ℝ) / N) * (1 - (j₀ : ℝ) / N))) := by
    have h1 := integral_measurePointLIS_eq_homog hN_prm hi₀_lt hj₀_lt r.coe_nonneg hΛ_B'
    dsimp only [id_eq] at h1
    rw [h1, hr, mul_assoc, Real.sqrt_mul (sq_nonneg T), Real.sqrt_sq hT.le]
  have hint_grid : Integrable (fun μ : Measure (ℝ × ℝ) ↦ (boxGridLIS
      (fun i j ↦ if 1 ≤ μ (planarGridCell 0 1 0 1 N N i j) then 1 else 0) i₀ N j₀ N : ℝ)) P := by
    rw [hZ_eq_g]
    exact hZ_pi.integrable_comp (Integrable.of_finite (f := g))
  have hint_pts : Integrable (fun μ : Measure (ℝ × ℝ) ↦
      (measurePointLIS μ ((i₀ : ℝ) / N) 1 ((j₀ : ℝ) / N) 1 : ℝ)) P :=
    (memLp_measurePointLIS_of_isPoisson hN_prm hΛB'_lt).integrable one_le_two
  refine ⟨hL_mem, ?_, hL_var⟩
  calc ∫ ω, L ω ∂P'
      = ∫ μ, (boxGridLIS (fun i j ↦
          if 1 ≤ μ (planarGridCell 0 1 0 1 N N i j) then 1 else 0) i₀ N j₀ N : ℝ) ∂P := hE_eq
    _ ≤ ∫ μ, (measurePointLIS μ ((i₀ : ℝ) / N) 1 ((j₀ : ℝ) / N) 1 : ℝ) ∂P :=
        integral_mono_ae hint_grid hint_pts hae_le
    _ = homogPoissonLISMean (T * Real.sqrt ((1 - (i₀ : ℝ) / N) * (1 - (j₀ : ℝ) / N))) := hE_homog

private lemma aldousDiaconis_arm_mv {ι : Type*}
    {P' : Measure (ι → Bool)} [IsProbabilityMeasure P']
    {c T : ℝ} (hc2 : c ≤ 2) (hT : 0 < T)
    (hmean_le : ∀ s : ℝ, 0 ≤ s → homogPoissonLISMean s ≤ c * s)
    {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hN_eq : N = K * M)
    {α pw : unitInterval} (hα_le : (α : ℝ) ≤ T / N)
    (hpw : (pw : ℝ) = 1 - Real.exp (-(T / N) ^ 2))
    {E : Fin N → (ι → Bool) → Bool} (hE_meas : ∀ k, Measurable (E k))
    (hE_law : ∀ k, HasLaw (E k) (bernoulliMeasure true false α) P')
    (hE_ind : iIndepFun E P')
    {W : Fin N → Fin N → (ι → Bool) → Bool} (hW_meas : ∀ i j, Measurable (W i j))
    (hW_law : ∀ i j, HasLaw (W i j) (bernoulliMeasure true false pw) P')
    (hW_ind : iIndepFun (fun p : Fin N × Fin N ↦ W p.1 p.2) P')
    (q : Fin K) {i₀ j₀ : ℕ} (hi₀ : i₀ < N) (hj₀ : j₀ < N)
    (hfrac : (1 - (i₀ : ℝ) / N) * (1 - (j₀ : ℝ) / N) = 1 - (q.val : ℝ) / K)
    (hS_ind_L :
      (fun ω : ι → Bool ↦
        ((∑ k ∈ Finset.range ((q.val + 1) * M),
          ((if h : k < N then E ⟨k, h⟩ ω else false).toNat) : ℕ) : ℝ)) ⟂ᵢ[P']
      (fun ω : ι → Bool ↦
        (boxGridLIS (fun i j ↦
          ((if h : i < N ∧ j < N then W ⟨i, h.1⟩ ⟨j, h.2⟩ ω else false).toNat))
          i₀ N j₀ N : ℝ))) :
    let E' : (ι → Bool) → ℕ → Bool := fun ω k ↦ if h : k < N then E ⟨k, h⟩ ω else false
    let W' : (ι → Bool) → ℕ → ℕ → Bool := fun ω i j ↦
      if h : i < N ∧ j < N then W ⟨i, h.1⟩ ⟨j, h.2⟩ ω else false
    let X_arm : (ι → Bool) → ℝ := fun ω ↦
      ((∑ k ∈ Finset.range ((q.val + 1) * M), (E' ω k).toNat : ℕ) : ℝ) +
        (boxGridLIS (fun i j ↦ (W' ω i j).toNat) i₀ N j₀ N : ℝ)
    ∫ ω, X_arm ω ∂P' ≤ (1 / (K : ℝ) + 1 + c ^ 2 / 4) * T ∧ variance X_arm P' ≤ 3 * T := by
  intro E' W' X_arm
  have hN1 : 1 ≤ N := hN_eq ▸ Nat.mul_pos hK hM
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let rE : ℕ := (q.val + 1) * M
  have hrE : rE ≤ N := hN_eq ▸ Nat.mul_le_mul_right M q.isLt
  have hE_mv := bernoulliSum_mean_var_le hE_meas hE_law hE_ind rE hrE
  have hW_mv := poisson_subgrid_mean_var_le hT hN1 hpw hW_meas hW_law hW_ind hi₀ hj₀
  let S_E : (ι → Bool) → ℝ := fun ω ↦ ((∑ k ∈ Finset.range rE, (E' ω k).toNat : ℕ) : ℝ)
  let L_E : (ι → Bool) → ℝ := fun ω ↦ (boxGridLIS (fun i j ↦ (W' ω i j).toNat) i₀ N j₀ N : ℝ)
  have hS_bd : ∀ ω : ι → Bool, ∑ k ∈ Finset.range rE, (E' ω k).toNat ≤ N := fun ω ↦
    calc ∑ k ∈ Finset.range rE, (E' ω k).toNat
        ≤ ∑ _k ∈ Finset.range rE, 1 := Finset.sum_le_sum fun k _ ↦ by cases E' ω k <;> simp
      _ = rE := by simp
      _ ≤ N := hrE
  have hS_meas : Measurable S_E := by
    change Measurable fun ω ↦
      ((∑ k ∈ Finset.range rE, (if h : k < N then E ⟨k, h⟩ ω else false).toNat : ℕ) : ℝ)
    refine (measurable_from_top : Measurable (fun n : ℕ ↦ (n : ℝ))).comp
      (Finset.measurable_sum _ fun k _ ↦ ?_)
    split_ifs with h
    · exact (measurable_from_top : Measurable (fun b : Bool ↦ b.toNat)).comp (hE_meas ⟨k, h⟩)
    · exact measurable_const
  have hS_mem : MemLp S_E 2 P' :=
    MemLp.of_bound hS_meas.aestronglyMeasurable (N : ℝ) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hS_bd ω)
  have hL_mem : MemLp L_E 2 P' := hW_mv.1
  let θ : ℝ := (q.val : ℝ) / K
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := (div_le_one hKpos).mpr (Nat.cast_le.mpr q.isLt.le)
  have hS_mean : ∫ ω, S_E ω ∂P' ≤ (θ + 1 / (K : ℝ)) * T := by
    have heq_r : (rE : ℝ) * (T / N) = (θ + 1 / (K : ℝ)) * T := by
      dsimp [rE, θ]; rw [hN_eq]; push_cast; field_simp [hKpos.ne', hMpos.ne']
    rw [← heq_r]
    exact hE_mv.1.le.trans (mul_le_mul_of_nonneg_left hα_le (Nat.cast_nonneg _))
  have hS_var : variance S_E P' ≤ T := by
    have h1 : (rE : ℝ) * (α : ℝ) ≤ (N : ℝ) * (T / N) :=
      mul_le_mul (Nat.cast_le.mpr hrE) hα_le (unitInterval.nonneg α) hNpos.le
    exact hE_mv.2.trans (h1.trans_eq (mul_div_cancel₀ T hNpos.ne'))
  have hL_mean : ∫ ω, L_E ω ∂P' ≤ c * Real.sqrt (1 - θ) * T := by
    have hL1 := hW_mv.2.1
    rw [hfrac] at hL1
    change ∫ ω, L_E ω ∂P' ≤ homogPoissonLISMean (T * Real.sqrt (1 - θ)) at hL1
    have hL2 := hmean_le (T * Real.sqrt (1 - θ)) (mul_nonneg hT.le (Real.sqrt_nonneg (1 - θ)))
    linarith [hL1.trans hL2]
  have hL_var : variance L_E P' ≤ 2 * T := by
    have hsqrt1 : Real.sqrt (1 - θ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    have hc0 : 0 ≤ c := by
      have := homogPoissonLISMean_nonneg 1
      have h1 := hmean_le 1 zero_le_one
      linarith
    have hmul : c * Real.sqrt (1 - θ) * T ≤ 2 * T := by
      calc c * Real.sqrt (1 - θ) * T ≤ 2 * 1 * T := by gcongr
        _ = 2 * T := by ring
    exact hW_mv.2.2.trans (hL_mean.trans hmul)
  have hXeq : X_arm = S_E + L_E := rfl
  rw [hXeq]
  refine ⟨?_, ?_⟩
  · rw [Pi.add_def, integral_add (hS_mem.integrable one_le_two) (hL_mem.integrable one_le_two)]
    have htheta_quad : θ + c * Real.sqrt (1 - θ) ≤ 1 + c ^ 2 / 4 := by
      have hsq := sq_nonneg (Real.sqrt (1 - θ) - c / 2)
      nlinarith [Real.sq_sqrt (sub_nonneg.mpr hθ1)]
    calc ∫ ω, S_E ω ∂P' + ∫ ω, L_E ω ∂P'
        ≤ (θ + 1 / (K : ℝ)) * T + c * Real.sqrt (1 - θ) * T := add_le_add hS_mean hL_mean
      _ = (1 / (K : ℝ) + (θ + c * Real.sqrt (1 - θ))) * T := by ring
      _ ≤ (1 / (K : ℝ) + 1 + c ^ 2 / 4) * T := by nlinarith [hT.le]
  · rw [hS_ind_L.variance_add hS_mem hL_mem]; linarith

private lemma aldousDiaconis_block_bound {c : ℝ} (hc2 : c ≤ 2)
    (hmean_le : ∀ T : ℝ, 0 ≤ T → homogPoissonLISMean T ≤ c * T)
    {K M : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) {T : ℝ} (hT : 0 < T)
    (hTN : T ≤ ((K * M : ℕ) : ℝ)) :
    let N : ℕ := K * M
    let δ' : ℝ := Real.sqrt (1 - Real.exp (-(T / N) ^ 2))
    2 * (N : ℝ) * (δ' / (1 + δ')) ≤
      (1 / (K : ℝ) + 1 + c ^ 2 / 4) * T + Real.sqrt (2 * (K : ℝ) * (3 * T)) := by
  intro N δ'
  have hN1 : 1 ≤ N := Nat.mul_pos hK hM
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let pv : ℝ := 1 - Real.exp (-(T / N) ^ 2)
  have hp0 : 0 ≤ pv := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  have hp_le : pv ≤ (T / N) ^ 2 := by linarith [Real.add_one_le_exp (-(T / N) ^ 2)]
  have hδ0 : 0 ≤ δ' := Real.sqrt_nonneg _
  have hδ_le_TN : δ' ≤ T / N :=
    (Real.sqrt_le_sqrt hp_le).trans_eq (Real.sqrt_sq (div_nonneg hT.le hNpos.le))
  have hδ1 : δ' ≤ 1 := hδ_le_TN.trans ((div_le_one hNpos).mpr hTN)
  let δ_I : unitInterval := ⟨δ', hδ0, hδ1⟩
  let α : unitInterval := burkeEdgeProb (unitInterval.toNNReal δ_I)
  let pw : unitInterval := burkeWeightProb δ_I
  have hpw_eq : (pw : ℝ) = pv := by
    rw [coe_burkeWeightProb]; exact Real.sq_sqrt hp0
  let ι := Fin N ⊕ Fin N ⊕ (Fin N × Fin N)
  let μι : ι → Measure Bool := Sum.elim (fun _ ↦ bernoulliMeasure true false α)
    (Sum.elim (fun _ ↦ bernoulliMeasure true false α) (fun _ ↦ bernoulliMeasure true false pw))
  have : ∀ s : ι, IsProbabilityMeasure (μι s) := fun s ↦ by
    rcases s with i | j | ⟨i, j⟩ <;> dsimp [μι] <;> infer_instance
  let P' : Measure (ι → Bool) := Measure.pi μι
  let A0 : Fin N → (ι → Bool) → Bool := fun i ω ↦ ω (.inl i)
  let B0 : Fin N → (ι → Bool) → Bool := fun j ω ↦ ω (.inr (.inl j))
  let W : Fin N → Fin N → (ι → Bool) → Bool := fun i j ω ↦ ω (.inr (.inr (i, j)))
  have hInd_pi : iIndepFun (fun s (ω : ι → Bool) ↦ ω s) P' :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hA0_meas : ∀ i, Measurable (A0 i) := fun i ↦ measurable_pi_apply _
  have hB0_meas : ∀ j, Measurable (B0 j) := fun j ↦ measurable_pi_apply _
  have hW_meas : ∀ i j, Measurable (W i j) := fun i j ↦ measurable_pi_apply _
  have hA0_law : ∀ i, HasLaw (A0 i) (bernoulliMeasure true false α) P' := fun i ↦
    (measurePreserving_eval μι (.inl i)).hasLaw
  have hB0_law : ∀ j, HasLaw (B0 j) (bernoulliMeasure true false α) P' := fun j ↦
    (measurePreserving_eval μι (.inr (.inl j))).hasLaw
  have hW_law : ∀ i j, HasLaw (W i j) (bernoulliMeasure true false pw) P' := fun i j ↦
    (measurePreserving_eval μι (.inr (.inr (i, j)))).hasLaw
  have hABW_ind : iIndepFun (Sum.elim A0 (Sum.elim B0 (fun q : Fin N × Fin N ↦ W q.1 q.2))) P' := by
    convert hInd_pi using 1
    funext s ω
    rcases s with i | j | ⟨i, j⟩ <;> rfl
  have hA0_ind : iIndepFun A0 P' := hInd_pi.precomp fun _ _ h ↦ Sum.inl.inj h
  have hB0_ind : iIndepFun B0 P' := hInd_pi.precomp fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)
  have hW_ind : iIndepFun (fun p : Fin N × Fin N ↦ W p.1 p.2) P' :=
    hInd_pi.precomp fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)
  let A0' : (ι → Bool) → ℕ → Bool := fun ω i ↦ if h : i < N then A0 ⟨i, h⟩ ω else false
  let B0' : (ι → Bool) → ℕ → Bool := fun ω j ↦ if h : j < N then B0 ⟨j, h⟩ ω else false
  let W' : (ι → Bool) → ℕ → ℕ → Bool := fun ω i j ↦
    if h : i < N ∧ j < N then W ⟨i, h.1⟩ ⟨j, h.2⟩ ω else false
  let XA : Fin K → (ι → Bool) → ℝ := fun q ω ↦
    ((∑ k ∈ Finset.range ((q.val + 1) * M), (A0' ω k).toNat : ℕ) : ℝ) +
      (boxGridLIS (fun i j ↦ (W' ω i j).toNat) (q.val * M) N 0 N : ℝ)
  let XB : Fin K → (ι → Bool) → ℝ := fun q ω ↦
    ((∑ l ∈ Finset.range ((q.val + 1) * M), (B0' ω l).toNat : ℕ) : ℝ) +
      (boxGridLIS (fun i j ↦ (W' ω i j).toNat) 0 N (q.val * M) N : ℝ)
  let X : Fin K ⊕ Fin K → (ι → Bool) → ℝ := Sum.elim XA XB
  have hne : (Finset.univ : Finset (Fin K ⊕ Fin K)).Nonempty :=
    ⟨.inl ⟨0, hK⟩, Finset.mem_univ _⟩
  have hstat_le : ∀ ω : ι → Bool,
      (statGridAux (A0' ω) (B0' ω) (W' ω) N N : ℝ) ≤
        Finset.univ.sup' hne (fun s ↦ X s ω) := fun ω ↦ by
    have hce := statGridAux_coarsened_exit_le (A0' ω) (B0' ω) (W' ω) hK hM rfl
    have hK_ne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    have heq_sup : ∀ g : Fin K → ℕ, Finset.univ.sup g = Finset.univ.sup' hK_ne g := fun g ↦
      le_antisymm (Finset.sup_le fun q hq ↦ Finset.le_sup' g hq)
        (Finset.sup'_le hK_ne g fun q hq ↦ Finset.le_sup hq)
    rcases le_max_iff.mp hce with h1 | h2
    · rw [heq_sup] at h1
      obtain ⟨q, _, hle⟩ := Finset.exists_mem_eq_sup' hK_ne (fun q : Fin K ↦
        (∑ k ∈ Finset.range ((q.val + 1) * M), (A0' ω k).toNat) +
          boxGridLIS (fun i j ↦ (W' ω i j).toNat) (q.val * M) N 0 N)
      rw [hle] at h1
      calc (statGridAux (A0' ω) (B0' ω) (W' ω) N N : ℝ)
          ≤ ((∑ k ∈ Finset.range ((q.val + 1) * M), (A0' ω k).toNat : ℕ) : ℝ) +
              (boxGridLIS (fun i j ↦ (W' ω i j).toNat) (q.val * M) N 0 N : ℝ) := by
            exact_mod_cast h1
        _ = X (.inl q) ω := by simp [X, XA]
        _ ≤ Finset.univ.sup' hne (fun s ↦ X s ω) :=
            Finset.le_sup' (fun s ↦ X s ω) (Finset.mem_univ (Sum.inl q : Fin K ⊕ Fin K))
    · rw [heq_sup] at h2
      obtain ⟨q, _, hle⟩ := Finset.exists_mem_eq_sup' hK_ne (fun q : Fin K ↦
        (∑ l ∈ Finset.range ((q.val + 1) * M), (B0' ω l).toNat) +
          boxGridLIS (fun i j ↦ (W' ω i j).toNat) 0 N (q.val * M) N)
      rw [hle] at h2
      calc (statGridAux (A0' ω) (B0' ω) (W' ω) N N : ℝ)
          ≤ ((∑ l ∈ Finset.range ((q.val + 1) * M), (B0' ω l).toNat : ℕ) : ℝ) +
              (boxGridLIS (fun i j ↦ (W' ω i j).toNat) 0 N (q.val * M) N : ℝ) := by
            exact_mod_cast h2
        _ = X (.inr q) ω := by simp [X, XB]
        _ ≤ Finset.univ.sup' hne (fun s ↦ X s ω) :=
            Finset.le_sup' (fun s ↦ X s ω) (Finset.mem_univ (Sum.inr q : Fin K ⊕ Fin K))
  have hstat_eq : ∫ ω, (statGridAux (A0' ω) (B0' ω) (W' ω) N N : ℝ) ∂P' =
      2 * (N : ℝ) * (δ' / (1 + δ')) := by
    simpa [A0', B0', W', δ_I, coe_burkeEdgeProb, mul_div_assoc] using
      integral_statGridAux_burke_eq N δ_I A0 B0 W hA0_law hB0_law hW_law hABW_ind
  have hα_le : (α : ℝ) ≤ T / N := by
    have hα1 : (α : ℝ) = δ' / (1 + δ') := by simp [α, δ_I, coe_burkeEdgeProb]
    exact hα1.le.trans ((div_le_self hδ0 (by linarith)).trans hδ_le_TN)
  let SA : Finset ι := Finset.univ.image Sum.inl
  let SB : Finset ι := Finset.univ.image (Sum.inr ∘ Sum.inl)
  let TW : Finset ι := Finset.univ.image (Sum.inr ∘ Sum.inr)
  have hIndA : (fun ω (s : SA) ↦ ω s.val) ⟂ᵢ[P'] (fun ω (t : TW) ↦ ω t.val) :=
    hInd_pi.indepFun_finset SA TW (by simp [SA, TW, Finset.disjoint_left])
      (fun s ↦ measurable_pi_apply s)
  have hIndB : (fun ω (s : SB) ↦ ω s.val) ⟂ᵢ[P'] (fun ω (t : TW) ↦ ω t.val) :=
    hInd_pi.indepFun_finset SB TW
      (by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
        dsimp only [Function.comp_apply] at h
        cases h)
      (fun s ↦ measurable_pi_apply s)
  have hsum_bd : ∀ (r_bd : ℕ) (hr_bd : r_bd ≤ N) (E₀ : ℕ → Bool),
      ∑ k ∈ Finset.range r_bd, (E₀ k).toNat ≤ N := fun r_bd hr_bd E₀ ↦
    calc ∑ k ∈ Finset.range r_bd, (E₀ k).toNat
        ≤ ∑ _k ∈ Finset.range r_bd, 1 := Finset.sum_le_sum fun k _ ↦ by cases E₀ k <;> simp
      _ = r_bd := by simp
      _ ≤ N := hr_bd
  have hbox_bd : ∀ i₀ j₀ (W₀ : ℕ → ℕ → Bool),
      boxGridLIS (fun i j ↦ (W₀ i j).toNat) i₀ N j₀ N ≤ N * N := fun i₀ j₀ W₀ ↦
    calc boxGridLIS (fun i j ↦ (W₀ i j).toNat) i₀ N j₀ N
        ≤ ∑ i ∈ Finset.Ico i₀ N, ∑ j ∈ Finset.Ico j₀ N, (W₀ i j).toNat :=
          boxGridLIS_le_sum _ i₀ N j₀ N
      _ ≤ ∑ _i ∈ Finset.Ico i₀ N, ∑ _j ∈ Finset.Ico j₀ N, 1 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by cases W₀ i j <;> simp
      _ = (N - i₀) * (N - j₀) := by simp
      _ ≤ N * N := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hX_mem : ∀ s : Fin K ⊕ Fin K, MemLp (X s) 2 P' := fun s ↦
    MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable
      ((N + N * N : ℕ) : ℝ) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by rcases s with q | q <;> dsimp [X, XA, XB] <;> positivity)]
        rcases s with q | q
        · dsimp [X, XA]
          exact_mod_cast Nat.add_le_add
            (hsum_bd ((q.val + 1) * M) (Nat.mul_le_mul_right M q.isLt) (A0' ω))
            (hbox_bd (q.val * M) 0 (W' ω))
        · dsimp [X, XB]
          exact_mod_cast Nat.add_le_add
            (hsum_bd ((q.val + 1) * M) (Nat.mul_le_mul_right M q.isLt) (B0' ω))
            (hbox_bd 0 (q.val * M) (W' ω)))
  let gA_bd : Fin K → (SA → Bool) → ℝ := fun q v ↦
    ((∑ k ∈ Finset.range ((q.val + 1) * M), if h : k < N then
      (v ⟨.inl ⟨k, h⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩).toNat else 0 : ℕ) : ℝ)
  let gB_bd : Fin K → (SB → Bool) → ℝ := fun q v ↦
    ((∑ l ∈ Finset.range ((q.val + 1) * M), if h : l < N then
      (v ⟨.inr (.inl ⟨l, h⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩).toNat
      else 0 : ℕ) : ℝ)
  let gW_A : Fin K → (TW → Bool) → ℝ := fun q v ↦
    (boxGridLIS (fun i j ↦ if h : i < N ∧ j < N then
      (v ⟨.inr (.inr (⟨i, h.1⟩, ⟨j, h.2⟩)), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩).toNat
      else 0) (q.val * M) N 0 N : ℝ)
  let gW_B : Fin K → (TW → Bool) → ℝ := fun q v ↦
    (boxGridLIS (fun i j ↦ if h : i < N ∧ j < N then
      (v ⟨.inr (.inr (⟨i, h.1⟩, ⟨j, h.2⟩)), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩).toNat
      else 0) 0 N (q.val * M) N : ℝ)
  have hX_mv : ∀ s : Fin K ⊕ Fin K,
      ∫ ω, X s ω ∂P' ≤ (1 / (K : ℝ) + 1 + c ^ 2 / 4) * T ∧ variance (X s) P' ≤ 3 * T := by
    intro s
    rcases s with q | q
    · have hi0 : q.val * M < N := by
        dsimp [N]
        exact Nat.mul_lt_mul_of_pos_right q.isLt hM
      have hqN : ((q.val * M : ℕ) : ℝ) / N = (q.val : ℝ) / K := by
        dsimp [N]; push_cast; field_simp [hKpos.ne', hMpos.ne']
      have hfrac : (1 - ((q.val * M : ℕ) : ℝ) / ((K * M : ℕ) : ℝ)) *
          (1 - ((0 : ℕ) : ℝ) / ((K * M : ℕ) : ℝ)) = 1 - (q.val : ℝ) / K := by
        change (1 - ((q.val * M : ℕ) : ℝ) / N) * (1 - ((0 : ℕ) : ℝ) / N) = 1 - (q.val : ℝ) / K
        rw [hqN]; simp
      have hInd_SL :
          (fun ω : ι → Bool ↦
            ((∑ k ∈ Finset.range ((q.val + 1) * M), (A0' ω k).toNat : ℕ) : ℝ)) ⟂ᵢ[P']
          (fun ω : ι → Bool ↦
            (boxGridLIS (fun i j ↦ (W' ω i j).toNat) (q.val * M) N 0 N : ℝ)) := by
        rw [show (fun ω : ι → Bool ↦
              ((∑ k ∈ Finset.range ((q.val + 1) * M), (A0' ω k).toNat : ℕ) : ℝ)) =
            gA_bd q ∘ fun ω (s : SA) ↦ ω s.val from by
              funext ω; dsimp [gA_bd, A0', A0]; congr 2; funext k; split_ifs <;> rfl,
          show (fun ω : ι → Bool ↦
              (boxGridLIS (fun i j ↦ (W' ω i j).toNat) (q.val * M) N 0 N : ℝ)) =
            gW_A q ∘ fun ω (t : TW) ↦ ω t.val from by
              funext ω; dsimp [gW_A, W', W]
              exact congrArg Nat.cast
                (boxGridLIS_congr_weights fun _ _ _ _ ↦ by split_ifs <;> rfl)]
        exact hIndA.comp (measurable_of_finite _) (measurable_of_finite _)
      exact aldousDiaconis_arm_mv hc2 hT hmean_le hK hM rfl hα_le hpw_eq
        hA0_meas hA0_law hA0_ind hW_meas hW_law hW_ind q hi0 hN1 hfrac hInd_SL
    · have hj0 : q.val * M < N := by
        dsimp [N]
        exact Nat.mul_lt_mul_of_pos_right q.isLt hM
      have hqN : ((q.val * M : ℕ) : ℝ) / N = (q.val : ℝ) / K := by
        dsimp [N]; push_cast; field_simp [hKpos.ne', hMpos.ne']
      have hfrac : (1 - ((0 : ℕ) : ℝ) / ((K * M : ℕ) : ℝ)) *
          (1 - ((q.val * M : ℕ) : ℝ) / ((K * M : ℕ) : ℝ)) = 1 - (q.val : ℝ) / K := by
        change (1 - ((0 : ℕ) : ℝ) / N) * (1 - ((q.val * M : ℕ) : ℝ) / N) = 1 - (q.val : ℝ) / K
        rw [hqN]; simp
      have hInd_SL :
          (fun ω : ι → Bool ↦
            ((∑ l ∈ Finset.range ((q.val + 1) * M), (B0' ω l).toNat : ℕ) : ℝ)) ⟂ᵢ[P']
          (fun ω : ι → Bool ↦
            (boxGridLIS (fun i j ↦ (W' ω i j).toNat) 0 N (q.val * M) N : ℝ)) := by
        rw [show (fun ω : ι → Bool ↦
              ((∑ l ∈ Finset.range ((q.val + 1) * M), (B0' ω l).toNat : ℕ) : ℝ)) =
            gB_bd q ∘ fun ω (s : SB) ↦ ω s.val from by
              funext ω; dsimp [gB_bd, B0', B0]; congr 2; funext l; split_ifs <;> rfl,
          show (fun ω : ι → Bool ↦
              (boxGridLIS (fun i j ↦ (W' ω i j).toNat) 0 N (q.val * M) N : ℝ)) =
            gW_B q ∘ fun ω (t : TW) ↦ ω t.val from by
              funext ω; dsimp [gW_B, W', W]
              exact congrArg Nat.cast
                (boxGridLIS_congr_weights fun _ _ _ _ ↦ by split_ifs <;> rfl)]
        exact hIndB.comp (measurable_of_finite _) (measurable_of_finite _)
      exact aldousDiaconis_arm_mv hc2 hT hmean_le hK hM rfl hα_le hpw_eq
        hB0_meas hB0_law hB0_ind hW_meas hW_law hW_ind q hN1 hj0 hfrac hInd_SL
  have hsup_bd := integral_sup'_le_add_sqrt hne X hX_mem (by linarith : 0 ≤ 3 * T)
    (fun s ↦ (hX_mv s).1) (fun s ↦ (hX_mv s).2)
  have hcard : Fintype.card (Fin K ⊕ Fin K) = 2 * K := by simp [two_mul]
  rw [hcard] at hsup_bd
  push_cast at hsup_bd
  calc 2 * (N : ℝ) * (δ' / (1 + δ'))
      = ∫ ω, (statGridAux (A0' ω) (B0' ω) (W' ω) N N : ℝ) ∂P' := hstat_eq.symm
    _ ≤ ∫ ω, Finset.univ.sup' hne (fun s ↦ X s ω) ∂P' :=
        integral_mono Integrable.of_finite Integrable.of_finite hstat_le
    _ ≤ (1 / (K : ℝ) + 1 + c ^ 2 / 4) * T + Real.sqrt (2 * (K : ℝ) * (3 * T)) := hsup_bd

/-- Exact homogeneous planar Poisson LIS asymptotic constant (`c = 2`):
`homogPoissonLISMean T / T → 2` as `T → ∞`. -/
theorem tendsto_homogPoissonLISMean_div :
    Tendsto (fun T : ℝ ↦ homogPoissonLISMean T / T) atTop (𝓝 2) := by
  obtain ⟨c, hc_mem, hctend, hmean_le⟩ := exists_fekete_homogPoissonLISMean
  have hKT : ∀ K : ℕ, 1 ≤ K → ∀ T : ℝ, 0 < T →
      2 * T ≤ (1 / (K : ℝ) + 1 + c ^ 2 / 4) * T + Real.sqrt (2 * (K : ℝ) * (3 * T)) := by
    intro K hK T hT
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    let u : ℕ → ℝ := fun M ↦ T / ((K * M : ℕ) : ℝ)
    let δ' : ℕ → ℝ := fun M ↦ Real.sqrt (1 - Real.exp (-(u M) ^ 2))
    let f_low : ℕ → ℝ := fun M ↦ 2 * T / (Real.sqrt (1 + (u M) ^ 2) * (1 + u M))
    have hu_tend : Tendsto u atTop (𝓝 0) := by
      have heq : u = fun M : ℕ ↦ T / ((K : ℝ) * (M : ℝ)) := by
        funext M; simp [u]
      rw [heq]
      exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop hKpos)
    have hlow_tend : Tendsto f_low atTop (𝓝 (2 * T)) := by
      have hden : Tendsto (fun M : ℕ ↦ Real.sqrt (1 + (u M) ^ 2) * (1 + u M)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun M : ℕ ↦ Real.sqrt (1 + (u M) ^ 2))
            atTop (𝓝 (Real.sqrt (1 + 0 ^ 2))) :=
          ((tendsto_const_nhds (x := (1 : ℝ))).add (hu_tend.pow 2)).sqrt
        have h2 : Tendsto (fun M : ℕ ↦ 1 + u M) atTop (𝓝 (1 + 0)) :=
          (tendsto_const_nhds (x := (1 : ℝ))).add hu_tend
        simpa using h1.mul h2
      have hq : Tendsto (fun M : ℕ ↦ (2 * T) / (Real.sqrt (1 + (u M) ^ 2) * (1 + u M)))
          atTop (𝓝 ((2 * T) / 1)) := tendsto_const_nhds.div hden one_ne_zero
      simpa [f_low] using hq
    have hev : ∀ᶠ M : ℕ in atTop,
        f_low M ≤ (1 / (K : ℝ) + 1 + c ^ 2 / 4) * T + Real.sqrt (2 * (K : ℝ) * (3 * T)) := by
      refine Filter.eventually_atTop.mpr ⟨⌈T⌉₊ + 1, fun M hM ↦ ?_⟩
      have hM1 : 1 ≤ M := by omega
      have hTN : T ≤ ((K * M : ℕ) : ℝ) := by
        have hTM : T ≤ (M : ℝ) := (Nat.le_ceil T).trans (Nat.cast_le.mpr (by omega))
        have hMK : (M : ℝ) ≤ ((K * M : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_mul_of_pos_left M hK
        exact hTM.trans hMK
      have hblk := aldousDiaconis_block_bound hc_mem.2 hmean_le hK hM1 hT hTN
      have hNpos : (0 : ℝ) < ((K * M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hK hM1)
      have hu0 : 0 < u M := div_pos hT hNpos
      have hexp_inv : Real.exp (-(u M) ^ 2) ≤ (1 + (u M) ^ 2)⁻¹ := by
        rw [Real.exp_neg, add_comm (1 : ℝ)]
        exact inv_anti₀ (by positivity) (Real.add_one_le_exp ((u M) ^ 2))
      have hsq_low : (u M / Real.sqrt (1 + (u M) ^ 2)) ^ 2 ≤ 1 - Real.exp (-(u M) ^ 2) := by
        rw [div_pow, Real.sq_sqrt (by positivity)]
        have h2 : (u M) ^ 2 / (1 + (u M) ^ 2) = 1 - (1 + (u M) ^ 2)⁻¹ := by
          field_simp [show (1 + (u M) ^ 2) ≠ 0 by positivity]; ring
        linarith
      have hδ_low : u M / Real.sqrt (1 + (u M) ^ 2) ≤ δ' M :=
        Real.le_sqrt_of_sq_le hsq_low
      have hδ_up : δ' M ≤ u M := by
        have h1 : 1 - Real.exp (-(u M) ^ 2) ≤ (u M) ^ 2 := by
          linarith [Real.add_one_le_exp (-(u M) ^ 2)]
        exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hu0.le)
      have hδ0 : 0 ≤ δ' M := Real.sqrt_nonneg _
      have hfrac_le : f_low M ≤ 2 * ((K * M : ℕ) : ℝ) * (δ' M / (1 + δ' M)) := by
        have h1 : (u M / Real.sqrt (1 + (u M) ^ 2)) / (1 + u M) ≤ δ' M / (1 + δ' M) :=
          div_le_div₀ (by positivity) hδ_low (by positivity) (by linarith)
        have heq_f : f_low M =
            2 * ((K * M : ℕ) : ℝ) * ((u M / Real.sqrt (1 + (u M) ^ 2)) / (1 + u M)) := by
          dsimp [f_low, u]; field_simp [hNpos.ne']
        rw [heq_f]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      exact hfrac_le.trans hblk
    exact le_of_tendsto hlow_tend hev
  have hK_le : ∀ K : ℕ, 1 ≤ K → 2 ≤ 1 / (K : ℝ) + 1 + c ^ 2 / 4 := fun K hK ↦ by
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have ht_sqrt : Tendsto (fun T : ℝ ↦ Real.sqrt (2 * (K : ℝ) * (3 * T)) / T) atTop (𝓝 0) := by
      have h6 : Tendsto (fun T : ℝ ↦ 6 * (K : ℝ) / T) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hsq : Tendsto (fun T : ℝ ↦ Real.sqrt (6 * (K : ℝ) / T)) atTop (𝓝 0) := by
        simpa using h6.sqrt
      refine hsq.congr' (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩)
      have hTpos : 0 < T := by linarith
      have heq_num : Real.sqrt (6 * (K : ℝ) / T) = Real.sqrt (2 * (K : ℝ) * (3 * T)) / T := by
        rw [Real.sqrt_div (by positivity)]
        have : Real.sqrt (6 * (K : ℝ)) = Real.sqrt (2 * (K : ℝ) * (3 * T)) / Real.sqrt T := by
          rw [eq_div_iff (Real.sqrt_ne_zero'.mpr hTpos), ← Real.sqrt_mul (by positivity)]
          congr 1; ring
        rw [this, div_div, ← Real.sqrt_mul hTpos.le, Real.sqrt_mul_self hTpos.le]
      exact heq_num
    have ht_rhs : Tendsto (fun T : ℝ ↦
        1 / (K : ℝ) + 1 + c ^ 2 / 4 + Real.sqrt (2 * (K : ℝ) * (3 * T)) / T)
        atTop (𝓝 (1 / (K : ℝ) + 1 + c ^ 2 / 4)) := by
      simpa using tendsto_const_nhds.add ht_sqrt
    refine ge_of_tendsto ht_rhs (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩)
    have hTpos : 0 < T := by linarith
    have h1 := hKT K hK T hTpos
    have hdiv := div_le_div_of_nonneg_right h1 hTpos.le
    rw [mul_div_cancel_right₀ _ hTpos.ne', add_div, mul_div_cancel_right₀ _ hTpos.ne'] at hdiv
    exact hdiv
  have h1c : 2 ≤ 1 + c ^ 2 / 4 := by
    have ht1 : Tendsto (fun K : ℕ ↦ 1 / (K : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ht_k : Tendsto (fun K : ℕ ↦ 1 / (K : ℝ) + (1 + c ^ 2 / 4))
        atTop (𝓝 (0 + (1 + c ^ 2 / 4))) := ht1.add tendsto_const_nhds
    simp only [zero_add, ← add_assoc] at ht_k
    exact ge_of_tendsto ht_k (Filter.eventually_atTop.mpr ⟨1, hK_le⟩)
  have hc2 : c = 2 := by
    have hc0 : 0 ≤ c := hc_mem.1
    have hc2_le : c ≤ 2 := hc_mem.2
    nlinarith
  rwa [hc2] at hctend

end FeketeAndAldousDiaconis

/-! ### Chebyshev Concentration and Convergence in Probability on Rectangles -/

section RectangleConvergenceInProb

/-- Chebyshev tail bound for `measurePointLIS (N ω) a b c d` centered at `homogPoissonLISMean`
when `Λ` restricts to `ENNReal.ofReal r • volume` on `[a, b) × [c, d)`. -/
theorem measureReal_abs_measurePointLIS_sub_homog_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} {Λ : Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N Λ) {a b c d r : ℝ}
    (hab : a < b) (hcd : c < d) (hr : 0 ≤ r)
    (hΛ : Λ.restrict (Ico a b ×ˢ Ico c d) =
      ENNReal.ofReal r • (volume : Measure (ℝ × ℝ)).restrict (Ico a b ×ˢ Ico c d))
    {η : ℝ} (hη : 0 < η) :
    P.real {ω | η ≤ |(measurePointLIS (N ω) a b c d : ℝ) -
        homogPoissonLISMean (Real.sqrt (r * (b - a) * (d - c)))|} ≤
      2 * Real.sqrt (r * (b - a) * (d - c)) / η ^ 2 := by
  have := hN.isProbabilityMeasure
  let B := Ico a b ×ˢ Ico c d
  have hΛB : Λ B < ∞ := by
    have : Λ B = ENNReal.ofReal r * volume B := by
      rw [← Measure.restrict_apply_self, hΛ, smul_apply, Measure.restrict_apply_self, smul_eq_mul]
    rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hmem := memLp_measurePointLIS_of_isPoisson hN hΛB
  have hmean := integral_measurePointLIS_eq_homog hN hab hcd hr hΛ
  have hcheb := meas_ge_le_variance_div_sq hmem hη
  rw [hmean] at hcheb
  have hreal : P.real {ω | η ≤ |(measurePointLIS (N ω) a b c d : ℝ) -
      homogPoissonLISMean (Real.sqrt (r * (b - a) * (d - c)))|} ≤
      variance (fun ω ↦ (measurePointLIS (N ω) a b c d : ℝ)) P / η ^ 2 := by
    rw [measureReal_def]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg η))] at hto
  have hvar := variance_measurePointLIS_le_homog hN hab hcd hr hΛ
  have h2 := homogPoissonLISMean_le_two_mul (Real.sqrt_nonneg (r * (b - a) * (d - c)))
  exact hreal.trans (div_le_div_of_nonneg_right (hvar.trans h2) (sq_nonneg η))

/-- Convergence in probability on any non-degenerate half-open rectangle `[a, b) × [c, d)` as the
Poisson intensity `r n → ∞`. -/
theorem tendstoInProb_measurePointLIS_rect {ι : Type*} {l : Filter ι}
    (Ω : ι → Type*) [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (N : ∀ n, Ω n → Measure (ℝ × ℝ)) (Λ : ι → Measure (ℝ × ℝ))
    (hN : ∀ n, IsPoissonRandomMeasure (P n) (N n) (Λ n))
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (r : ι → ℝ) (hr_nonneg : ∀ᶠ n in l, 0 ≤ r n) (hr_top : Tendsto r l atTop)
    (hΛ : ∀ᶠ n in l, (Λ n).restrict (Ico a b ×ˢ Ico c d) =
      ENNReal.ofReal (r n) • (volume : Measure (ℝ × ℝ)).restrict (Ico a b ×ˢ Ico c d))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω : Ω n |
      ε ≤ |(measurePointLIS (N n ω) a b c d : ℝ) / Real.sqrt (r n * (b - a) * (d - c)) - 2|})
      l (𝓝 0) := by
  let T : ι → ℝ := fun n ↦ Real.sqrt (r n * (b - a) * (d - c))
  have harea : 0 < (b - a) * (d - c) := mul_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)
  have hT_top : Tendsto T l atTop := by
    have hr_area : Tendsto (fun n ↦ r n * ((b - a) * (d - c))) l atTop :=
      hr_top.atTop_mul_const harea
    have hsq : Tendsto (fun n ↦ Real.sqrt (r n * ((b - a) * (d - c)))) l atTop :=
      Real.tendsto_sqrt_atTop.comp hr_area
    simpa only [T, mul_assoc] using hsq
  have hmean_ev : ∀ᶠ n in l, |homogPoissonLISMean (T n) / T n - 2| ≤ ε / 2 :=
    (tendsto_homogPoissonLISMean_div.comp hT_top).eventually
      (Metric.closedBall_mem_nhds 2 (half_pos hε))
  have hT_ev : ∀ᶠ n in l, 1 ≤ T n := hT_top.eventually (Filter.eventually_ge_atTop 1)
  have h_up_tend : Tendsto (fun n ↦ 8 / (ε ^ 2 * T n)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hT_top.const_mul_atTop (sq_pos_of_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_up_tend ?_ ?_
  · exact Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg
  · filter_upwards [hr_nonneg, hΛ, hmean_ev, hT_ev] with n hrn hΛn hmn hTn1
    have hTn : 0 < T n := by linarith
    have hmean_diff : |homogPoissonLISMean (T n) - 2 * T n| ≤ (ε / 2) * T n := by
      have heq : homogPoissonLISMean (T n) - 2 * T n =
          (homogPoissonLISMean (T n) / T n - 2) * T n := by
        field_simp [hTn.ne']
      rw [heq, abs_mul, abs_of_pos hTn]
      exact mul_le_mul_of_nonneg_right hmn hTn.le
    have hsub : {ω : Ω n | ε ≤ |(measurePointLIS (N n ω) a b c d : ℝ) / T n - 2|} ⊆
        {ω : Ω n | (ε / 2) * T n ≤
          |(measurePointLIS (N n ω) a b c d : ℝ) - homogPoissonLISMean (T n)|} := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      have heq : (measurePointLIS (N n ω) a b c d : ℝ) - 2 * T n =
          ((measurePointLIS (N n ω) a b c d : ℝ) / T n - 2) * T n := by
        field_simp [hTn.ne']
      have hbig : ε * T n ≤ |(measurePointLIS (N n ω) a b c d : ℝ) - 2 * T n| := by
        rw [heq, abs_mul, abs_of_pos hTn]
        exact mul_le_mul_of_nonneg_right hω hTn.le
      have htri := abs_sub_le ((measurePointLIS (N n ω) a b c d : ℝ))
        (homogPoissonLISMean (T n)) (2 * T n)
      linarith
    have := (hN n).isProbabilityMeasure
    have hmono := measureReal_mono (μ := P n) hsub
    have hcheb := measureReal_abs_measurePointLIS_sub_homog_le (hN n) hab hcd hrn hΛn
      (mul_pos (half_pos hε) hTn)
    have hcheb_eq : 2 * T n / ((ε / 2) * T n) ^ 2 = 8 / (ε ^ 2 * T n) := by
      field_simp [hε.ne', hTn.ne']; ring
    exact hmono.trans (hcheb.trans_eq hcheb_eq)

end RectangleConvergenceInProb

end ProbabilityTheory
