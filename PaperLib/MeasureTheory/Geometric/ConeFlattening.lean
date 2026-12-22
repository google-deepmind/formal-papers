module

public import PaperLib.MeasureTheory.Geometric.MixedChainPotential

/-!
# Global Metric-Space Cone Flattening via Mixed-Edge Rising-Sun Potentials

This module establishes the global cone-flattening step of Bate (2020) for **arbitrary metric
spaces** `(X, d)` without any inner-product structure on `X` or Kirszbraun extension:

1. **Box-covering `hausdorffContent` shrink lemma
   (`hausdorffContent_image_le_of_orthonormal_inner_le`)**:
   if `h : X → EuclideanSpace ℝ (Fin m)` is `1`-Lipschitz on `F` and satisfies
   `|⟪h y - h x, v s⟫_ℝ| ≤ β * dist x y` at scale `dist x y ≤ ρ₀` along `m - n + 1`
   orthonormal directions `v`, then subdividing each cover element into `(⌈1 / β⌉)^(n - 1)`
   boxes of scale `2 √m β` yields
   `hausdorffContent n (h '' F) ≤ 2^(2 n - 1) * m^(n / 2) * β * μH[n] F`.
2. **Global multi-piece metric-space cone flattening
   (`exists_oneLipschitzMap_globalConeFlattening_on_pieces`,
   `exists_oneLipschitzMap_globalConeFlattening_of_forall_curve_null`)**:
   for any `[MetricSpace X] [MeasurableSpace X] [BorelSpace X]`, compact `K ⊆ X`, disjoint
   compact pieces `F i ⊆ K` (`i ∈ I`) avoiding `[1, 1/β]`-bi-Lipschitz curve fragments of speed
   `≥ β` along orthonormal `(m - n + 1)`-frames `v i`, combining `radialBallContraction` with
   the asymmetric global extension `extMixedPotential` produces a globally `1`-Lipschitz map
   `g : OneLipschitzMap X (EuclideanSpace ℝ (Fin m))` within `ε` of `f₀` on all of `X` whose
   `n`-dimensional Hausdorff content on `K` satisfies
   `hausdorffContent n (g '' K) ≤`
   `C(m, n) * β * ∑ i ∈ I, μH[n] (F i) + μH[n] (K \ ⋃ i ∈ I, F i)`.
3. **Planar witnesses (`coneFlattening_witness_planar_segment`,
   `coneFlattening_witness_purelyUnrectifiable`)**:
   explicit non-vacuity and content-shrinkage witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `MeasureTheory.hausdorffContent_image_le_of_orthonormal_inner_le`.
- `MeasureTheory.exists_pos_pairwise_dist_ge_of_pairwiseDisjoint_isCompact`.
- `MeasureTheory.exists_oneLipschitzMap_globalConeFlattening_on_pieces`,
  `MeasureTheory.exists_oneLipschitzMap_globalConeFlattening_of_forall_curve_null`.
- `MeasureTheory.coneFlattening_witness_planar_segment`,
  `MeasureTheory.coneFlattening_witness_purelyUnrectifiable`.

## References

* David Bate, *Characterising rectifiable metric spaces using tangent spaces*, arXiv:2109.12371
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace

namespace MeasureTheory

/-! ### Part 1: Box-Covering `hausdorffContent` Shrink Lemma -/

section BoxCovering

private lemma exists_orthonormalBasis_extension_fin {m k : ℕ} (hkm : k ≤ m)
    {v : Fin k → EuclideanSpace ℝ (Fin m)} (hv : Orthonormal ℝ v) :
    ∃ b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)),
      ∀ s : Fin k, b ⟨s.val, lt_of_lt_of_le s.isLt hkm⟩ = v s := by
  classical
  let w₀ : Fin m → EuclideanSpace ℝ (Fin m) :=
    fun i ↦ if hi : i.val < k then v ⟨i.val, hi⟩ else 0
  let S₀ : Set (Fin m) := {i | i.val < k}
  have hw₀ : Orthonormal ℝ (S₀.domRestrict w₀) := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hi : i.val.val < k := i.property
      simp only [Set.domRestrict_apply, w₀, dite_eq_left hi]
      exact hv.1 ⟨i.val.val, hi⟩
    · have hi : i.val.val < k := i.property
      have hj : j.val.val < k := j.property
      simp only [Set.domRestrict_apply, w₀, dite_eq_left hi, dite_eq_left hj]
      exact hv.2 fun hfin ↦ hij (Subtype.ext (Fin.ext (by simpa using congrArg Fin.val hfin)))
  obtain ⟨b, hb⟩ := hw₀.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b, fun s ↦ ?_⟩
  have h1 := hb ⟨s.val, lt_of_lt_of_le s.isLt hkm⟩ s.isLt
  simpa only [w₀, dite_eq_left s.isLt] using h1

private lemma exists_fin_mem_subinterval {D y : ℝ} (hD : 0 ≤ D) {N : ℕ} (hN : 1 ≤ N)
    (hy : y ∈ Icc (-D) D) :
    ∃ k : Fin N,
      y ∈ Icc (-D + (k : ℝ) * (2 * D / N)) (-D + ((k : ℝ) + 1) * (2 * D / N)) := by
  rcases eq_or_lt_of_le hD with rfl | hD_pos
  · refine ⟨⟨0, hN⟩, ?_⟩; simpa using hy
  · have hstep_pos : 0 < 2 * D / N := by positivity
    let m : ℕ := min (N - 1) (Nat.floor ((y + D) / (2 * D / N)))
    have hm_lt : m < N := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN zero_lt_one)
    refine ⟨⟨m, hm_lt⟩, ?_⟩
    dsimp only
    have hnonneg : 0 ≤ (y + D) / (2 * D / N) := div_nonneg (by linarith [hy.1]) hstep_pos.le
    have hle_N : (y + D) / (2 * D / N) ≤ N := by
      rw [div_le_iff₀ hstep_pos]
      have hNne : (N : ℝ) ≠ 0 := by positivity
      calc y + D ≤ 2 * D := by linarith [hy.2]
        _ = (N : ℝ) * (2 * D / N) := by field_simp [hNne]
    by_cases hfl : Nat.floor ((y + D) / (2 * D / N)) ≤ N - 1
    · have hm_eq : m = Nat.floor ((y + D) / (2 * D / N)) := min_eq_right hfl
      rw [hm_eq]
      have h1 : (Nat.floor ((y + D) / (2 * D / N)) : ℝ) ≤ (y + D) / (2 * D / N) :=
        Nat.floor_le hnonneg
      have h2 : (y + D) / (2 * D / N) < (Nat.floor ((y + D) / (2 * D / N)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      rw [le_div_iff₀ hstep_pos] at h1
      rw [div_lt_iff₀ hstep_pos] at h2
      exact ⟨by linarith, by linarith⟩
    · have hm_eq : m = N - 1 := min_eq_left (le_of_not_ge hfl)
      rw [hm_eq]
      have hN_le : (N : ℝ) - 1 ≤ (y + D) / (2 * D / N) := by
        have h1 : N ≤ Nat.floor ((y + D) / (2 * D / N)) := by omega
        have h2 : (N : ℝ) ≤ (Nat.floor ((y + D) / (2 * D / N)) : ℝ) := by exact_mod_cast h1
        linarith [Nat.floor_le hnonneg]
      rw [le_div_iff₀ hstep_pos] at hN_le
      have hm_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub hN, Nat.cast_one]
      rw [hm_cast]
      have hNne : (N : ℝ) ≠ 0 := by positivity
      have htop : -D + ((N : ℝ) - 1 + 1) * (2 * D / N) = D := by field_simp [hNne]; ring
      exact ⟨by linarith, by linarith [hy.2]⟩

/-- **Box-covering `hausdorffContent` shrink lemma**: if
`h : X → EuclideanSpace ℝ (Fin m)` is `1`-Lipschitz on `F` and satisfies
`|⟪h y - h x, v s⟫_ℝ| ≤ β * dist x y` for `dist x y ≤ ρ₀` along `m - n + 1`
orthonormal directions `v` (`1 ≤ n ≤ m`), then
`hausdorffContent n (h '' F) ≤ C(m, n) * β * μH[n] F`. -/
theorem hausdorffContent_image_le_of_orthonormal_inner_le {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) {F : Set X} {h : X → EuclideanSpace ℝ (Fin m)}
    (hh_lip : LipschitzOnWith 1 h F)
    {v : Fin (m - n + 1) → EuclideanSpace ℝ (Fin m)} (hv : Orthonormal ℝ v)
    {β ρ₀ : ℝ} (hβ : 0 < β) (hρ₀ : 0 < ρ₀)
    (hflat : ∀ s : Fin (m - n + 1), ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ ρ₀ →
      |⟪h y - h x, v s⟫_ℝ| ≤ β * dist x y) :
    hausdorffContent (n : ℝ) (h '' F) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * n - 1) * (m : ℝ) ^ ((n : ℝ) / 2) * β) * μH[n] F := by
  classical
  let k : ℕ := m - n + 1
  let C : ℝ := (2 : ℝ) ^ (2 * n - 1) * (m : ℝ) ^ ((n : ℝ) / 2)
  have hm1 : 1 ≤ m := hn.trans hnm
  have hC_ge_one : 1 ≤ C := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * n - 1) := one_le_pow₀ (by norm_num)
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hmn : (1 : ℝ) ≤ (m : ℝ) ^ ((n : ℝ) / 2) := Real.one_le_rpow hm_r (by positivity)
    exact (one_mul (1 : ℝ)).symm.trans_le (mul_le_mul h2 hmn zero_le_one (by positivity))
  by_cases hβ1 : 1 ≤ β
  · have hCβ : 1 ≤ ENNReal.ofReal (C * β) := by
      have h1 : 1 ≤ C * β :=
        (one_mul (1 : ℝ)).symm.trans_le (mul_le_mul hC_ge_one hβ1 zero_le_one (by positivity))
      simpa using ENNReal.ofReal_le_ofReal h1
    calc hausdorffContent (n : ℝ) (h '' F)
        ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ (n : ℝ) * hausdorffContent (n : ℝ) F :=
          hausdorffContent_image_le hh_lip (Nat.cast_nonneg n)
      _ = hausdorffContent (n : ℝ) F := by simp
      _ ≤ μH[n] F := hausdorffContent_le_hausdorffMeasure (n : ℝ) F
      _ = 1 * μH[n] F := (one_mul _).symm
      _ ≤ ENNReal.ofReal (C * β) * μH[n] F := mul_le_mul_of_nonneg_right hCβ bot_le
  · have hβ_lt : β < 1 := lt_of_not_ge hβ1
    have hkm : k ≤ m := by dsimp [k]; omega
    obtain ⟨b, hb_eq⟩ := exists_orthonormalBasis_extension_fin hkm hv
    let N : ℕ := Nat.ceil (1 / β)
    have hN_pos : 1 ≤ N := Nat.ceil_pos.mpr (by positivity)
    have hN_inv_le : (1 : ℝ) / (N : ℝ) ≤ β := by
      have h1 : (1 / β : ℝ) ≤ N := Nat.le_ceil (1 / β)
      rw [one_div, inv_le_comm₀ (by positivity) hβ]
      simpa [one_div] using h1
    have hN_le_two : (N : ℝ) ≤ 2 / β := by
      have h1 : (N : ℝ) < 1 / β + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ 1 / β := (one_le_div hβ).mpr hβ_lt.le
      have h3 : 1 / β + 1 ≤ 2 / β := by rw [show 2 / β = 1 / β + 1 / β by ring]; linarith
      linarith
    have hcov_bound : ∀ (t : ℕ → Set X), F ⊆ ⋃ i, t i →
        (∀ i, ediam (t i) ≤ ENNReal.ofReal ρ₀) →
        hausdorffContent (n : ℝ) (h '' F) ≤
          ENNReal.ofReal (C * β) * ∑' i, ⨆ _ : (t i).Nonempty, ediam (t i) ^ (n : ℝ) := by
      intro t ht_cov ht_diam
      let D : ℕ → ℝ := fun i ↦ (ediam (t i)).toReal
      have hD_nn : ∀ i, 0 ≤ D i := fun _ ↦ ENNReal.toReal_nonneg
      have hD_le : ∀ i, D i ≤ ρ₀ := fun i ↦ by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht_diam i)
        rwa [ENNReal.toReal_ofReal hρ₀.le] at h1
      let B : ℕ → (Fin (n - 1) → Fin N) → Set (EuclideanSpace ℝ (Fin m)) := fun i α ↦
        if hne : (t i ∩ F).Nonempty then
          let x₀ := hne.some
          {z : EuclideanSpace ℝ (Fin m) |
            (∀ s : Fin k, |⟪z - h x₀, v s⟫_ℝ| ≤ β * D i) ∧
            ∀ j : Fin (n - 1), ⟪z - h x₀, b ⟨k + j.val, by dsimp [k]; omega⟩⟫_ℝ ∈
              Icc (-D i + (α j : ℝ) * (2 * D i / N))
                (-D i + ((α j : ℝ) + 1) * (2 * D i / N))}
        else ∅
      have hB_cov : h '' F ⊆ ⋃ p : Σ i : ℕ, (Fin (n - 1) → Fin N), B p.1 p.2 := by
        rintro _ ⟨x, hxF, rfl⟩
        obtain ⟨i, hxi⟩ := mem_iUnion.mp (ht_cov hxF)
        have hne : (t i ∩ F).Nonempty := ⟨x, hxi, hxF⟩
        let x₀ := hne.some
        have hx₀_ti : x₀ ∈ t i := hne.some_mem.1
        have hx₀_F : x₀ ∈ F := hne.some_mem.2
        have hdist_le : dist x x₀ ≤ D i := by
          have hed : edist x x₀ ≤ ediam (t i) := edist_le_ediam_of_mem hxi hx₀_ti
          have hfin : ediam (t i) ≠ ⊤ :=
            ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht_diam i)
          rw [dist_edist]
          exact ENNReal.toReal_mono hfin hed
        have hflat_x : ∀ s : Fin k, |⟪h x - h x₀, v s⟫_ℝ| ≤ β * D i := fun s ↦ by
          have h1 :=
            hflat s x₀ hx₀_F x hxF (by rw [dist_comm]; exact hdist_le.trans (hD_le i))
          exact h1.trans
            (mul_le_mul_of_nonneg_left (by simpa [dist_comm] using hdist_le) hβ.le)
        have hcoord : ∀ j : Fin (n - 1),
            ∃ αj : Fin N, ⟪h x - h x₀, b ⟨k + j.val, by dsimp [k]; omega⟩⟫_ℝ ∈
              Icc (-D i + (αj : ℝ) * (2 * D i / N))
                (-D i + ((αj : ℝ) + 1) * (2 * D i / N)) := by
          intro j
          have hmem : ⟪h x - h x₀, b ⟨k + j.val, by dsimp [k]; omega⟩⟫_ℝ ∈
              Icc (-D i) (D i) := by
            have h1 : |⟪h x - h x₀, b ⟨k + j.val, by dsimp [k]; omega⟩⟫_ℝ| ≤ D i :=
              calc |⟪h x - h x₀, b ⟨k + j.val, by dsimp [k]; omega⟩⟫_ℝ|
                  ≤ ‖h x - h x₀‖ * ‖b ⟨k + j.val, by dsimp [k]; omega⟩‖ :=
                    abs_real_inner_le_norm _ _
                _ ≤ dist x x₀ * 1 := by
                    rw [b.orthonormal.1, mul_one, ← dist_eq_norm]
                    simpa using hh_lip.dist_le_mul x hxF x₀ hx₀_F
                _ ≤ D i := by simpa using hdist_le
            exact abs_le.mp h1
          exact exists_fin_mem_subinterval (hD_nn i) hN_pos hmem
        choose α hα using hcoord
        refine mem_iUnion.mpr ⟨⟨i, α⟩, ?_⟩
        simp only [B, dite_eq_left hne]
        exact ⟨hflat_x, hα⟩
      have hB_diam : ∀ i α,
          ediam (B i α) ≤ ENNReal.ofReal (2 * √(m : ℝ) * β) * ediam (t i) := by
        intro i α
        by_cases hne : (t i ∩ F).Nonempty
        · refine ediam_le fun z₁ hz₁ z₂ hz₂ ↦ ?_
          simp only [B, dite_eq_left hne] at hz₁ hz₂
          let x₀ := hne.some
          have hcoord_diff : ∀ q : Fin m, |⟪z₁ - z₂, b q⟫_ℝ| ≤ 2 * β * D i := by
            intro q
            by_cases hqk : q.val < k
            · have hbq : b q = v ⟨q.val, hqk⟩ := by simpa using hb_eq ⟨q.val, hqk⟩
              rw [hbq, show z₁ - z₂ = (z₁ - h x₀) - (z₂ - h x₀) by abel, inner_sub_left]
              calc |⟪z₁ - h x₀, v ⟨q.val, hqk⟩⟫_ℝ -
                    ⟪z₂ - h x₀, v ⟨q.val, hqk⟩⟫_ℝ|
                  ≤ |⟪z₁ - h x₀, v ⟨q.val, hqk⟩⟫_ℝ| +
                      |⟪z₂ - h x₀, v ⟨q.val, hqk⟩⟫_ℝ| := abs_sub _ _
                _ ≤ β * D i + β * D i :=
                    add_le_add (hz₁.1 ⟨q.val, hqk⟩) (hz₂.1 ⟨q.val, hqk⟩)
                _ = 2 * β * D i := by ring
            · let j : Fin (n - 1) := ⟨q.val - k, by dsimp [k] at *; omega⟩
              have hq_eq : q = ⟨k + j.val, by dsimp [k]; omega⟩ :=
                Fin.ext (by dsimp [j]; omega)
              rw [hq_eq, show z₁ - z₂ = (z₁ - h x₀) - (z₂ - h x₀) by abel,
                inner_sub_left]
              have h1 := hz₁.2 j
              have h2 := hz₂.2 j
              have hab : |⟪z₁ - h x₀, b ⟨k + j.val, by dsimp [k]; omega⟩⟫_ℝ -
                    ⟪z₂ - h x₀, b ⟨k + j.val, by dsimp [k]; omega⟩⟫_ℝ| ≤
                  2 * D i / N := by
                rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
              calc |⟪z₁ - h x₀, b ⟨k + j.val, by dsimp [k]; omega⟩⟫_ℝ -
                    ⟪z₂ - h x₀, b ⟨k + j.val, by dsimp [k]; omega⟩⟫_ℝ|
                  ≤ 2 * D i / N := hab
                _ = (1 / (N : ℝ)) * (2 * D i) := by ring
                _ ≤ β * (2 * D i) :=
                    mul_le_mul_of_nonneg_right hN_inv_le (by linarith [hD_nn i])
                _ = 2 * β * D i := by ring
          have hsq : ‖z₁ - z₂‖ ^ 2 ≤ (2 * √(m : ℝ) * β * D i) ^ 2 := by
            have hpars : ‖z₁ - z₂‖ ^ 2 = ∑ q : Fin m, ⟪z₁ - z₂, b q⟫_ℝ ^ 2 := by
              rw [← b.sum_sq_norm_inner_right (z₁ - z₂)]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
            rw [hpars]
            calc ∑ q : Fin m, ⟪z₁ - z₂, b q⟫_ℝ ^ 2
                ≤ ∑ _ : Fin m, (2 * β * D i) ^ 2 :=
                  Finset.sum_le_sum fun q _ ↦ sq_le_sq.mpr (by
                    rw [abs_of_nonneg
                      (mul_nonneg (mul_nonneg zero_le_two hβ.le) (hD_nn i))]
                    exact hcoord_diff q)
              _ = (m : ℝ) * (2 * β * D i) ^ 2 := by
                  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
              _ = (2 * √(m : ℝ) * β * D i) ^ 2 := by
                  ring_nf; rw [Real.sq_sqrt (Nat.cast_nonneg m)]; ring
          have hdist : dist z₁ z₂ ≤ 2 * √(m : ℝ) * β * D i := by
            rw [dist_eq_norm]
            exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
          have hfin : ediam (t i) ≠ ⊤ :=
            ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht_diam i)
          calc edist z₁ z₂ = ENNReal.ofReal (dist z₁ z₂) := edist_dist z₁ z₂
            _ ≤ ENNReal.ofReal (2 * √(m : ℝ) * β * D i) := ENNReal.ofReal_le_ofReal hdist
            _ = ENNReal.ofReal (2 * √(m : ℝ) * β) * ENNReal.ofReal (D i) :=
                ENNReal.ofReal_mul (by positivity)
            _ = ENNReal.ofReal (2 * √(m : ℝ) * β) * ediam (t i) := by
                rw [ENNReal.ofReal_toReal hfin]
        · simp only [B, dite_eq_right hne, ediam_empty]; exact bot_le
      have hterm_le : ∀ i, (∑ α : Fin (n - 1) → Fin N,
            ⨆ _ : (B i α).Nonempty, ediam (B i α) ^ (n : ℝ)) ≤
          ENNReal.ofReal (C * β) * (⨆ _ : (t i).Nonempty, ediam (t i) ^ (n : ℝ)) := by
        intro i
        by_cases hne : (t i ∩ F).Nonempty
        · have hti_ne : (t i).Nonempty := ⟨hne.some, hne.some_mem.1⟩
          rw [iSup_pos hti_ne]
          have hpow_le : ∀ α, (⨆ _ : (B i α).Nonempty, ediam (B i α) ^ (n : ℝ)) ≤
              ENNReal.ofReal (2 * √(m : ℝ) * β) ^ (n : ℝ) *
                ediam (t i) ^ (n : ℝ) := fun α ↦
            iSup_le fun _ ↦ (ENNReal.rpow_le_rpow (hB_diam i α) (Nat.cast_nonneg n)).trans_eq
              (ENNReal.mul_rpow_of_nonneg _ _ (Nat.cast_nonneg n))
          have hcard :
              (Fintype.card (Fin (n - 1) → Fin N) : ℝ≥0∞) = (N : ℝ≥0∞) ^ (n - 1) := by
            simp [Fintype.card_fin]
          have hreal_bound :
              (N : ℝ) ^ (n - 1) * (2 * √(m : ℝ) * β) ^ (n : ℝ) ≤ C * β := by
            have hN_pow : (N : ℝ) ^ (n - 1) ≤ (2 / β) ^ (n - 1) :=
              pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le_two (n - 1)
            have h2_pow : (2 * √(m : ℝ) * β) ^ (n : ℝ) =
                (2 : ℝ) ^ n * (m : ℝ) ^ ((n : ℝ) / 2) * β ^ n := by
              rw [Real.rpow_natCast, mul_pow, mul_pow, Real.sqrt_eq_rpow,
                ← Real.rpow_natCast ((m : ℝ) ^ (1 / 2 : ℝ)),
                ← Real.rpow_mul (Nat.cast_nonneg m)]
              ring_nf
            have hn_eq : (n - 1 : ℕ) + 1 = n := Nat.sub_add_cancel hn
            have hβ_pow :
                (2 / β) ^ (n - 1) * ((2 : ℝ) ^ n * (m : ℝ) ^ ((n : ℝ) / 2) * β ^ n) =
                  C * β := by
              rw [div_pow]
              have h2eq : (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ n = (2 : ℝ) ^ (2 * n - 1) := by
                rw [← pow_add]; congr 1; omega
              have hβ_pow_eq : β ^ n / β ^ (n - 1) = β := by
                nth_rw 1 [← hn_eq, pow_succ]
                exact mul_div_cancel_left₀ β (pow_ne_zero _ hβ.ne')
              calc ((2 : ℝ) ^ (n - 1) / β ^ (n - 1)) *
                    ((2 : ℝ) ^ n * (m : ℝ) ^ ((n : ℝ) / 2) * β ^ n)
                  = ((2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ n) * (m : ℝ) ^ ((n : ℝ) / 2) *
                      (β ^ n / β ^ (n - 1)) := by ring
                _ = C * β := by rw [h2eq, hβ_pow_eq]
            calc (N : ℝ) ^ (n - 1) * (2 * √(m : ℝ) * β) ^ (n : ℝ)
                ≤ (2 / β) ^ (n - 1) * (2 * √(m : ℝ) * β) ^ (n : ℝ) :=
                  mul_le_mul_of_nonneg_right hN_pow (by positivity)
              _ = C * β := by rw [h2_pow]; exact hβ_pow
          have henn_bound :
              (N : ℝ≥0∞) ^ (n - 1) * ENNReal.ofReal (2 * √(m : ℝ) * β) ^ (n : ℝ) ≤
                ENNReal.ofReal (C * β) := by
            rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (by positivity),
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg N),
              ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (by simpa [Real.rpow_natCast] using hreal_bound)
          calc (∑ α : Fin (n - 1) → Fin N,
                  ⨆ _ : (B i α).Nonempty, ediam (B i α) ^ (n : ℝ))
              ≤ ∑ _ : Fin (n - 1) → Fin N,
                  ENNReal.ofReal (2 * √(m : ℝ) * β) ^ (n : ℝ) * ediam (t i) ^ (n : ℝ) :=
                Finset.sum_le_sum fun α _ ↦ hpow_le α
            _ = (N : ℝ≥0∞) ^ (n - 1) *
                  (ENNReal.ofReal (2 * √(m : ℝ) * β) ^ (n : ℝ) *
                    ediam (t i) ^ (n : ℝ)) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
            _ = ((N : ℝ≥0∞) ^ (n - 1) * ENNReal.ofReal (2 * √(m : ℝ) * β) ^ (n : ℝ)) *
                  ediam (t i) ^ (n : ℝ) := by ring
            _ ≤ ENNReal.ofReal (C * β) * ediam (t i) ^ (n : ℝ) :=
                mul_le_mul_of_nonneg_right henn_bound bot_le
        · have hB0 : ∀ α, (⨆ _ : (B i α).Nonempty, ediam (B i α) ^ (n : ℝ)) = 0 :=
            fun α ↦ by simp [B, dite_eq_right hne]
          simp only [hB0, Finset.sum_const_zero, zero_le]
      calc hausdorffContent (n : ℝ) (h '' F)
          ≤ ∑' p : Σ i : ℕ, (Fin (n - 1) → Fin N),
              ⨆ _ : (B p.1 p.2).Nonempty, ediam (B p.1 p.2) ^ (n : ℝ) :=
            hausdorffContent_le_tsum_of_countable (n : ℝ) hB_cov
        _ = ∑' i : ℕ, ∑' α : Fin (n - 1) → Fin N,
              ⨆ _ : (B i α).Nonempty, ediam (B i α) ^ (n : ℝ) := tsum_sigma' _
        _ = ∑' i : ℕ, ∑ α : Fin (n - 1) → Fin N,
              ⨆ _ : (B i α).Nonempty, ediam (B i α) ^ (n : ℝ) :=
            tsum_congr fun i ↦ tsum_fintype _
        _ ≤ ∑' i : ℕ, ENNReal.ofReal (C * β) *
              (⨆ _ : (t i).Nonempty, ediam (t i) ^ (n : ℝ)) := tsum_le_tsum hterm_le
        _ = ENNReal.ofReal (C * β) * ∑' i, ⨆ _ : (t i).Nonempty, ediam (t i) ^ (n : ℝ) :=
            ENNReal.tsum_mul_left
    have hCβ_ne_top : ENNReal.ofReal (C * β) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hCβ_ne_zero : ENNReal.ofReal (C * β) ≠ 0 := by
      have : 0 < C * β := mul_pos (by linarith) hβ
      exact (ENNReal.ofReal_pos.mpr this).ne'
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hCβ_ne_zero) (Or.inl hCβ_ne_top)]
    refine le_trans ?_ (le_iSup₂ (ENNReal.ofReal ρ₀) (ENNReal.ofReal_pos.mpr hρ₀)
      (f := fun r (_ : 0 < r) ↦ ⨅ (t : ℕ → Set X) (_ : F ⊆ ⋃ i, t i)
        (_ : ∀ i, ediam (t i) ≤ r),
        ∑' i, ⨆ _ : (t i).Nonempty, ediam (t i) ^ (n : ℝ)) |>.trans_eq
      (Measure.hausdorffMeasure_apply (n : ℝ) F).symm)
    refine le_iInf₂ fun t ht_cov ↦ le_iInf fun ht_diam ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hCβ_ne_zero) (Or.inl hCβ_ne_top), mul_comm]
    exact hcov_bound t ht_cov ht_diam

end BoxCovering

/-! ### Part 2: Global Multi-Piece Metric-Space Cone Flattening -/

section GlobalMetricFlattening

/-- Positive separation distance between pairwise disjoint compact sets in a metric space. -/
lemma exists_pos_pairwise_dist_ge_of_pairwiseDisjoint_isCompact {X ι : Type*} [MetricSpace X]
    (I : Finset ι) (F : ι → Set X) (hF_comp : ∀ i ∈ I, IsCompact (F i))
    (hF_disj : (I : Set ι).PairwiseDisjoint F) :
    ∃ η > 0,
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ F i, ∀ y ∈ F j, η ≤ dist x y := by
  classical
  have hpair : ∀ p : ι × ι, p.1 ∈ I → p.2 ∈ I → p.1 ≠ p.2 →
      ∃ η > 0, ∀ x ∈ F p.1, ∀ y ∈ F p.2, η ≤ dist x y := by
    rintro ⟨i, j⟩ hi hj hij
    by_cases hne : (F i).Nonempty ∧ (F j).Nonempty
    · have hprod : IsCompact (F i ×ˢ F j) := (hF_comp i hi).prod (hF_comp j hj)
      obtain ⟨⟨x₀, y₀⟩, hx₀y₀, hmin⟩ :=
        hprod.exists_isMinOn (hne.1.prod hne.2) continuous_dist.continuousOn
      have hpos : 0 < dist x₀ y₀ := dist_pos.mpr fun hxy ↦
        (hF_disj hi hj hij).le_bot ⟨hx₀y₀.1, hxy ▸ hx₀y₀.2⟩
      exact ⟨dist x₀ y₀, hpos, fun x hx y hy ↦ hmin (Set.mk_mem_prod hx hy)⟩
    · refine ⟨1, one_pos, fun x hx y hy ↦ (hne ⟨⟨x, hx⟩, ⟨y, hy⟩⟩).elim⟩
  let ηp : ι × ι → ℝ := fun p ↦
    if hp : p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 ≠ p.2 then (hpair p hp.1 hp.2.1 hp.2.2).choose else 1
  have hηp_pos : ∀ p, 0 < ηp p := fun p ↦ by
    dsimp only [ηp]; split_ifs with hp
    · exact (hpair p hp.1 hp.2.1 hp.2.2).choose_spec.1
    · exact one_pos
  let S := I ×ˢ I
  by_cases hS : S.Nonempty
  · refine ⟨S.inf' hS ηp, (Finset.lt_inf'_iff _).mpr fun p _ ↦ hηp_pos p,
      fun i hi j hj hij x hx y hy ↦ ?_⟩
    have h1 : S.inf' hS ηp ≤ ηp (i, j) :=
      Finset.inf'_le ηp (Finset.mem_product.mpr ⟨hi, hj⟩)
    have h2 : ηp (i, j) ≤ dist x y := by
      dsimp only [ηp]
      split_ifs with hp
      · exact (hpair (i, j) hp.1 hp.2.1 hp.2.2).choose_spec.2 x hx y hy
      · exact (hp ⟨hi, hj, hij⟩).elim
    exact h1.trans h2
  · refine ⟨1, one_pos, fun i hi _ _ _ _ _ _ _ ↦
      (hS ⟨(i, i), Finset.mem_product.mpr ⟨hi, hi⟩⟩).elim⟩

private lemma abs_sub_le_abs_add_of_asymmetric {t d e : ℝ}
    (h1 : d ≤ max 0 t + e) (h2 : -d ≤ max 0 (-t) + e) :
    |t - d| ≤ |t| + e := by
  rw [abs_le]
  rcases le_total 0 t with ht | ht
  · rw [max_eq_right ht] at h1
    rw [max_eq_left (neg_nonpos.mpr ht)] at h2
    rw [abs_of_nonneg ht]
    constructor <;> linarith
  · rw [max_eq_left ht] at h1
    rw [max_eq_right (neg_nonneg.mpr ht)] at h2
    rw [abs_of_nonpos ht]
    constructor <;> linarith

private lemma onePiece_norm_sq_le_of_asymmetric {m k : ℕ} (hkm : k ≤ m)
    {v : Fin k → EuclideanSpace ℝ (Fin m)} (hv : Orthonormal ℝ v)
    {a b : EuclideanSpace ℝ (Fin m)} {d : Fin k → ℝ}
    (ha : a = b - ∑ s : Fin k, d s • v s)
    {β D : ℝ} (hβ : 0 ≤ β) (hD : 0 ≤ D) (hb : ‖b‖ ≤ D)
    (hd1 : ∀ s : Fin k, d s ≤ max 0 ⟪b, v s⟫_ℝ + β * D)
    (hd2 : ∀ s : Fin k, -d s ≤ max 0 (-⟪b, v s⟫_ℝ) + β * D) :
    ‖a‖ ^ 2 ≤ ‖b‖ ^ 2 + (k : ℝ) * (2 * β + β ^ 2) * D ^ 2 := by
  classical
  obtain ⟨onb, honb⟩ := exists_orthonormalBasis_extension_fin hkm hv
  have hnorm_a : ‖a‖ ^ 2 = ∑ q : Fin m, ⟪a, onb q⟫_ℝ ^ 2 := by
    rw [← onb.sum_sq_norm_inner_right a]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  have hnorm_b : ‖b‖ ^ 2 = ∑ q : Fin m, ⟪b, onb q⟫_ℝ ^ 2 := by
    rw [← onb.sum_sq_norm_inner_right b]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  let Ilt : Finset (Fin m) := Finset.univ.filter fun q ↦ q.val < k
  let Ige : Finset (Fin m) := Finset.univ.filter fun q ↦ ¬ q.val < k
  have hsplit : ∀ z : EuclideanSpace ℝ (Fin m),
      ∑ q : Fin m, ⟪z, onb q⟫_ℝ ^ 2 =
        (∑ q ∈ Ilt, ⟪z, onb q⟫_ℝ ^ 2) +
          (∑ q ∈ Ige, ⟪z, onb q⟫_ℝ ^ 2) := fun z ↦
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin m ↦ q.val < k)
      (fun q ↦ ⟪z, onb q⟫_ℝ ^ 2)).symm
  have hIge_eq : ∑ q ∈ Ige, ⟪a, onb q⟫_ℝ ^ 2 = ∑ q ∈ Ige, ⟪b, onb q⟫_ℝ ^ 2 := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq_ge : ¬ q.val < k := (Finset.mem_filter.mp hq).2
    have hinner : ⟪a, onb q⟫_ℝ = ⟪b, onb q⟫_ℝ := by
      rw [ha, inner_sub_left, sum_inner]
      have h0 : ∑ s : Fin k, ⟪d s • v s, onb q⟫_ℝ = 0 := Finset.sum_eq_zero fun s _ ↦ by
        rw [real_inner_smul_left, ← honb s,
          onb.orthonormal.2 (Fin.ne_of_val_ne (by dsimp; omega)), mul_zero]
      rw [h0, sub_zero]
    rw [hinner]
  have hIlt_le : ∑ q ∈ Ilt, ⟪a, onb q⟫_ℝ ^ 2 ≤
      (∑ q ∈ Ilt, ⟪b, onb q⟫_ℝ ^ 2) + (k : ℝ) * (2 * β + β ^ 2) * D ^ 2 := by
    have hterm : ∀ q ∈ Ilt, ⟪a, onb q⟫_ℝ ^ 2 ≤
        ⟪b, onb q⟫_ℝ ^ 2 + (2 * β + β ^ 2) * D ^ 2 := by
      intro q hq
      have hq_lt : q.val < k := (Finset.mem_filter.mp hq).2
      let s : Fin k := ⟨q.val, hq_lt⟩
      have hq_eq : onb q = v s := by simpa [s] using honb s
      rw [hq_eq]
      have hinner_a : ⟪a, v s⟫_ℝ = ⟪b, v s⟫_ℝ - d s := by
        rw [ha, inner_sub_left, sum_inner, Finset.sum_eq_single s]
        · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hv.1 s, one_pow, mul_one]
        · intro t _ hts
          rw [real_inner_smul_left, hv.2 hts, mul_zero]
        · intro hs; exact (hs (Finset.mem_univ s)).elim
      have habs : |⟪a, v s⟫_ℝ| ≤ |⟪b, v s⟫_ℝ| + β * D := by
        rw [hinner_a]
        exact abs_sub_le_abs_add_of_asymmetric (hd1 s) (hd2 s)
      have hsq1 : ⟪a, v s⟫_ℝ ^ 2 ≤ (|⟪b, v s⟫_ℝ| + β * D) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hβ hD))]
          exact habs)
      have hbv : |⟪b, v s⟫_ℝ| ≤ D := by
        calc |⟪b, v s⟫_ℝ| ≤ ‖b‖ * ‖v s‖ := abs_real_inner_le_norm b (v s)
          _ ≤ D * 1 := mul_le_mul hb (hv.1 s).le (norm_nonneg _) hD
          _ = D := mul_one D
      have hcross :
          2 * |⟪b, v s⟫_ℝ| * (β * D) + (β * D) ^ 2 ≤ (2 * β + β ^ 2) * D ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hbv (mul_nonneg hβ hD)]
      have hsq_b : |⟪b, v s⟫_ℝ| ^ 2 = ⟪b, v s⟫_ℝ ^ 2 := sq_abs _
      nlinarith
    have hIlt_card : Ilt.card ≤ k := by
      have hsub : Ilt ⊆ (Finset.univ : Finset (Fin k)).image
          (fun s ↦ ⟨s.val, lt_of_lt_of_le s.isLt hkm⟩) := fun q hq ↦ by
        have hlt : q.val < k := (Finset.mem_filter.mp hq).2
        exact Finset.mem_image.mpr ⟨⟨q.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Fintype.card_fin k))
    calc ∑ q ∈ Ilt, ⟪a, onb q⟫_ℝ ^ 2
        ≤ ∑ q ∈ Ilt, (⟪b, onb q⟫_ℝ ^ 2 + (2 * β + β ^ 2) * D ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (∑ q ∈ Ilt, ⟪b, onb q⟫_ℝ ^ 2) +
            (Ilt.card : ℝ) * ((2 * β + β ^ 2) * D ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∑ q ∈ Ilt, ⟪b, onb q⟫_ℝ ^ 2) + (k : ℝ) * (2 * β + β ^ 2) * D ^ 2 := by
          have hnn : 0 ≤ (2 * β + β ^ 2) * D ^ 2 :=
            mul_nonneg (add_nonneg (mul_nonneg zero_le_two hβ) (sq_nonneg β)) (sq_nonneg D)
          nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hIlt_card) hnn]
  rw [hnorm_a, hsplit a, hIge_eq, hnorm_b, hsplit b]
  linarith

private lemma lipschitzWith_globalConeFlatteningFun {X ι : Type*} [MetricSpace X]
    {m k : ℕ} (hkm : k ≤ m) {K : Set X} {x₀ : X}
    {I : Finset ι} {F : ι → Set X} (hF_sub : ∀ i ∈ I, F i ⊆ K)
    {v : ι → Fin k → EuclideanSpace ℝ (Fin m)} (hv : ∀ i ∈ I, Orthonormal ℝ (v i))
    (f₀ : OneLipschitzMap X (EuclideanSpace ℝ (Fin m)))
    {r R δ β η s₀ Δ : ℝ} (hr_pos : 0 < r) (hK_rad : ∀ a ∈ K, dist a x₀ + 1 ≤ r)
    (hR_eq : R = 10 * r) (hR_ge10 : 10 ≤ R)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (hβ0 : 0 < β)
    (hβ_sq : (k : ℝ) * (2 * β + β ^ 2) ≤ δ - 3 * δ ^ 2 / 4)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ a ∈ F i, ∀ b ∈ F j, η ≤ dist a b)
    (hs₀_pos : 0 < s₀) (hs₀_le_half : s₀ ≤ 1 / 2) (hs₀_le_eta : 3 * s₀ ≤ η)
    (hΔ_pos : 0 < Δ) (hΔ_δs : 2 * (k : ℝ) * Δ ≤ (δ / 2) * s₀)
    {U : ι → Fin k → X → ℝ}
    (hU_nn : ∀ i ∈ I, ∀ s : Fin k, ∀ x : X, 0 ≤ U i s x)
    (hU_le : ∀ i ∈ I, ∀ s : Fin k, ∀ x : X, U i s x ≤ Δ)
    (hU_far : ∀ i ∈ I, ∀ s : Fin k, ∀ x : X,
      (∀ a ∈ F i, s₀ ≤ dist x a) → U i s x = 0)
    (hU_sub : ∀ i ∈ I, ∀ s : Fin k, ∀ x y : X,
      U i s y - U i s x ≤
        max 0 ⟪radialBallContraction (f₀ x₀) R δ (f₀ y) -
          radialBallContraction (f₀ x₀) R δ (f₀ x), v i s⟫_ℝ + β * dist x y) :
    LipschitzWith 1 (fun x : X ↦
      radialBallContraction (f₀ x₀) R δ (f₀ x) -
        ∑ i ∈ I, ∑ s : Fin k, U i s x • v i s) := by
  let φ : X → EuclideanSpace ℝ (Fin m) :=
    fun x ↦ radialBallContraction (f₀ x₀) R δ (f₀ x)
  let gFun : X → EuclideanSpace ℝ (Fin m) := fun x ↦
    φ x - ∑ i ∈ I, ∑ s : Fin k, U i s x • v i s
  have hR_nn : 0 ≤ R := by linarith
  have hφ_lip1 : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun x y ↦ by
    have h1 := (lipschitzWith_radialBallContraction (c₀ := f₀ x₀) hR_nn hδ0.le
      (by linarith)).dist_le_mul (f₀ x) (f₀ y)
    simpa [φ] using h1.trans (mul_le_mul_of_nonneg_left (f₀.dist_le x y) zero_le_one)
  have hφ_ball : ∀ x ∈ closedBall x₀ r, f₀ x ∈ closedBall (f₀ x₀) r :=
    fun x hx ↦ by
      rw [Metric.mem_closedBall] at hx ⊢
      exact (f₀.dist_le x x₀).trans hx
  have hactive_unique : ∀ x : X, ∀ i ∈ I, ∀ j ∈ I,
      (∃ s : Fin k, U i s x ≠ 0) → (∃ t : Fin k, U j t x ≠ 0) → i = j := by
    intro x i hi j hj ⟨s, hsi⟩ ⟨t, htj⟩
    by_contra hij
    have hne_i : ¬ ∀ a ∈ F i, s₀ ≤ dist x a := fun hfar ↦ hsi (hU_far i hi s x hfar)
    have hne_j : ¬ ∀ b ∈ F j, s₀ ≤ dist x b := fun hfar ↦ htj (hU_far j hj t x hfar)
    push Not at hne_i hne_j
    obtain ⟨a, ha, _⟩ := hne_i
    obtain ⟨b, hb, _⟩ := hne_j
    have h1 := hsep i hi j hj hij a ha b hb
    have h2 := dist_triangle a x b
    rw [dist_comm a x] at h2
    linarith
  have hactive_ball : ∀ x : X, ∀ i ∈ I, (∃ s : Fin k, U i s x ≠ 0) →
      f₀ x ∈ closedBall (f₀ x₀) r := by
    intro x i hi ⟨s, hsi⟩
    have hne_i : ¬ ∀ a ∈ F i, s₀ ≤ dist x a := fun hfar ↦ hsi (hU_far i hi s x hfar)
    push Not at hne_i
    obtain ⟨a, ha, hxa⟩ := hne_i
    have hax0 : dist a x₀ + 1 ≤ r := hK_rad a (hF_sub i hi ha)
    have hdist : dist x x₀ ≤ r := by linarith [dist_triangle x a x₀]
    exact hφ_ball x (Metric.mem_closedBall.mpr hdist)
  have hsum_single : ∀ (i₀ : ι) (x : X), i₀ ∈ I →
      (∀ j ∈ I, j ≠ i₀ → ∀ s : Fin k, U j s x = 0) →
      (∑ i ∈ I, ∑ s : Fin k, U i s x • v i s) = ∑ s : Fin k, U i₀ s x • v i₀ s :=
    fun i₀ x hi₀ hzero ↦ Finset.sum_eq_single i₀
      (fun j hj hji ↦ Finset.sum_eq_zero fun s _ ↦ by rw [hzero j hj hji s, zero_smul])
      (fun h ↦ (h hi₀).elim)
  have hpiece_norm : ∀ i ∈ I, ∀ x : X,
      ‖∑ s : Fin k, U i s x • v i s‖ ≤ (k : ℝ) * Δ := by
    intro i hi x
    calc ‖∑ s : Fin k, U i s x • v i s‖
        ≤ ∑ s : Fin k, ‖U i s x • v i s‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin k, Δ := Finset.sum_le_sum fun s _ ↦ by
          rw [norm_smul, (hv i hi).1 s, mul_one, Real.norm_of_nonneg (hU_nn i hi s x)]
          exact hU_le i hi s x
      _ = (k : ℝ) * Δ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hsum_norm : ∀ x : X,
      ‖∑ i ∈ I, ∑ s : Fin k, U i s x • v i s‖ ≤ (k : ℝ) * Δ := fun x ↦ by
    by_cases hex : ∃ i₀ ∈ I, ∃ s : Fin k, U i₀ s x ≠ 0
    · obtain ⟨i₀, hi₀, s₀', hs₀'⟩ := hex
      rw [hsum_single i₀ x hi₀ fun j hj hji s ↦ by
        by_contra hne
        exact hji (hactive_unique x j hj i₀ hi₀ ⟨s, hne⟩ ⟨s₀', hs₀'⟩)]
      exact hpiece_norm i₀ hi₀ x
    · push Not at hex
      have h0 : ∑ i ∈ I, ∑ s : Fin k, U i s x • v i s = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun s _ ↦ by rw [hex i hi s, zero_smul]
      rw [h0, norm_zero]
      exact mul_nonneg (Nat.cast_nonneg k) hΔ_pos.le
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  change dist (gFun x) (gFun y) ≤ _
  rw [NNReal.coe_one, one_mul, dist_eq_norm, norm_sub_rev]
  by_cases hact : (∃ i ∈ I, ∃ s : Fin k, U i s x ≠ 0) ∨
      (∃ i ∈ I, ∃ s : Fin k, U i s y ≠ 0)
  · by_cases hxy_short : dist x y < s₀
    · have hex1 : ∃ i₀ ∈ I,
          (∀ j ∈ I, j ≠ i₀ → ∀ s : Fin k, U j s x = 0 ∧ U j s y = 0) := by
        rcases hact with ⟨i₀, hi₀, s₀', hs₀'⟩ | ⟨i₀, hi₀, s₀', hs₀'⟩
        · refine ⟨i₀, hi₀, fun j hj hji s ↦ ⟨?_, ?_⟩⟩
          · by_contra hne
            exact hji (hactive_unique x j hj i₀ hi₀ ⟨s, hne⟩ ⟨s₀', hs₀'⟩)
          · by_contra hne
            have hni : ¬ ∀ a ∈ F i₀, s₀ ≤ dist x a :=
              fun hfar ↦ hs₀' (hU_far i₀ hi₀ s₀' x hfar)
            have hnj : ¬ ∀ b ∈ F j, s₀ ≤ dist y b :=
              fun hfar ↦ hne (hU_far j hj s y hfar)
            push Not at hni hnj
            obtain ⟨a, ha, _⟩ := hni; obtain ⟨b, hb, _⟩ := hnj
            have h1 := hsep i₀ hi₀ j hj hji.symm a ha b hb
            have h2 := dist_triangle4 a x y b
            rw [dist_comm a x] at h2
            linarith
        · refine ⟨i₀, hi₀, fun j hj hji s ↦ ⟨?_, ?_⟩⟩
          · by_contra hne
            have hni : ¬ ∀ a ∈ F i₀, s₀ ≤ dist y a :=
              fun hfar ↦ hs₀' (hU_far i₀ hi₀ s₀' y hfar)
            have hnj : ¬ ∀ b ∈ F j, s₀ ≤ dist x b :=
              fun hfar ↦ hne (hU_far j hj s x hfar)
            push Not at hni hnj
            obtain ⟨a, ha, _⟩ := hni; obtain ⟨b, hb, _⟩ := hnj
            have h1 := hsep i₀ hi₀ j hj hji.symm a ha b hb
            have h2 := dist_triangle4 a y x b
            rw [dist_comm a y, dist_comm y x] at h2
            linarith
          · by_contra hne
            exact hji (hactive_unique y j hj i₀ hi₀ ⟨s, hne⟩ ⟨s₀', hs₀'⟩)
      obtain ⟨i₀, hi₀, hzero⟩ := hex1
      have hfx_R : f₀ x ∈ closedBall (f₀ x₀) R := by
        have hfx_r : f₀ x ∈ closedBall (f₀ x₀) r := by
          rcases hact with ⟨i, hi, s, hs⟩ | ⟨i, hi, s, hs⟩
          · exact hactive_ball x i hi ⟨s, hs⟩
          · have hni : ¬ ∀ a ∈ F i, s₀ ≤ dist y a :=
              fun hfar ↦ hs (hU_far i hi s y hfar)
            push Not at hni; obtain ⟨a, ha, _⟩ := hni
            have hax0 : dist a x₀ + 1 ≤ r := hK_rad a (hF_sub i hi ha)
            have hdx : dist x x₀ ≤ r := by linarith [dist_triangle4 x y a x₀]
            exact hφ_ball x (Metric.mem_closedBall.mpr hdx)
        exact Metric.closedBall_subset_closedBall (by linarith) hfx_r
      have hfy_R : f₀ y ∈ closedBall (f₀ x₀) R := by
        have hfy_r : f₀ y ∈ closedBall (f₀ x₀) r := by
          rcases hact with ⟨i, hi, s, hs⟩ | ⟨i, hi, s, hs⟩
          · have hni : ¬ ∀ a ∈ F i, s₀ ≤ dist x a :=
              fun hfar ↦ hs (hU_far i hi s x hfar)
            push Not at hni; obtain ⟨a, ha, _⟩ := hni
            have hax0 : dist a x₀ + 1 ≤ r := hK_rad a (hF_sub i hi ha)
            have hdy : dist y x₀ ≤ r := by
              have h2 := dist_triangle4 y x a x₀
              rw [dist_comm y x] at h2; linarith
            exact hφ_ball y (Metric.mem_closedBall.mpr hdy)
          · exact hactive_ball y i hi ⟨s, hs⟩
        exact Metric.closedBall_subset_closedBall (by linarith) hfy_r
      have hφ_xy : ‖φ y - φ x‖ ≤ (1 - δ) * dist x y := by
        have hloc := (lipschitzOnWith_radialBallContraction (c₀ := f₀ x₀) (R := R) (δ := δ)
          (by linarith)).dist_le_mul (f₀ y) hfy_R (f₀ x) hfx_R
        rw [dist_eq_norm, dist_eq_norm] at hloc
        change ‖φ y - φ x‖ ≤ (1 - δ) * ‖f₀ y - f₀ x‖ at hloc
        have hfxy : ‖f₀ y - f₀ x‖ ≤ dist x y := by
          rw [← dist_eq_norm, dist_comm]
          exact f₀.dist_le x y
        exact hloc.trans (mul_le_mul_of_nonneg_left hfxy (by linarith))
      have hdiff : gFun y - gFun x =
          (φ y - φ x) - ∑ s : Fin k, (U i₀ s y - U i₀ s x) • v i₀ s := by
        have hsx := hsum_single i₀ x hi₀ fun j hj hji s ↦ (hzero j hj hji s).1
        have hsy := hsum_single i₀ y hi₀ fun j hj hji s ↦ (hzero j hj hji s).2
        dsimp only [gFun]
        rw [hsx, hsy]
        simp only [sub_smul, Finset.sum_sub_distrib]
        abel
      have hsq := onePiece_norm_sq_le_of_asymmetric hkm (hv i₀ hi₀) hdiff hβ0.le dist_nonneg
        (hφ_xy.trans (mul_le_of_le_one_left dist_nonneg (by linarith)))
        (fun s ↦ hU_sub i₀ hi₀ s x y)
        (fun s ↦ by
          have h1 := hU_sub i₀ hi₀ s y x
          rw [show φ x - φ y = -(φ y - φ x) by abel, inner_neg_left, dist_comm y x] at h1
          linarith)
      have hφ_sq : ‖φ y - φ x‖ ^ 2 ≤ ((1 - δ) * dist x y) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _),
            abs_of_nonneg (mul_nonneg (by linarith) dist_nonneg)]
          exact hφ_xy)
      have halg : (1 - δ) ^ 2 + (k : ℝ) * (2 * β + β ^ 2) ≤ (1 - δ / 2) ^ 2 := by
        linarith [hβ_sq]
      have hsq_g : ‖gFun y - gFun x‖ ^ 2 ≤ ((1 - δ / 2) * dist x y) ^ 2 := by
        calc ‖gFun y - gFun x‖ ^ 2
            ≤ ‖φ y - φ x‖ ^ 2 + (k : ℝ) * (2 * β + β ^ 2) * (dist x y) ^ 2 := hsq
          _ ≤ ((1 - δ) * dist x y) ^ 2 + (k : ℝ) * (2 * β + β ^ 2) * (dist x y) ^ 2 := by
              linarith
          _ = ((1 - δ) ^ 2 + (k : ℝ) * (2 * β + β ^ 2)) * (dist x y) ^ 2 := by ring
          _ ≤ (1 - δ / 2) ^ 2 * (dist x y) ^ 2 :=
              mul_le_mul_of_nonneg_right halg (sq_nonneg _)
          _ = ((1 - δ / 2) * dist x y) ^ 2 := by ring
      have hnorm_le : ‖gFun y - gFun x‖ ≤ (1 - δ / 2) * dist x y :=
        (Real.le_sqrt_of_sq_le hsq_g).trans_eq
          (Real.sqrt_sq (mul_nonneg (by linarith) dist_nonneg))
      exact hnorm_le.trans (mul_le_of_le_one_left dist_nonneg (by linarith))
    · have hs₀_le : s₀ ≤ dist x y := le_of_not_gt hxy_short
      by_cases hboth : f₀ x ∈ closedBall (f₀ x₀) R ∧ f₀ y ∈ closedBall (f₀ x₀) R
      · have hφ_xy : ‖φ y - φ x‖ ≤ (1 - δ) * dist x y := by
          have hloc := (lipschitzOnWith_radialBallContraction (c₀ := f₀ x₀) (R := R)
            (δ := δ) (by linarith)).dist_le_mul (f₀ y) hboth.2 (f₀ x) hboth.1
          rw [dist_eq_norm, dist_eq_norm] at hloc
          change ‖φ y - φ x‖ ≤ (1 - δ) * ‖f₀ y - f₀ x‖ at hloc
          have hfxy : ‖f₀ y - f₀ x‖ ≤ dist x y := by
            rw [← dist_eq_norm, dist_comm]
            exact f₀.dist_le x y
          exact hloc.trans (mul_le_mul_of_nonneg_left hfxy (by linarith))
        have hsum_xy : ‖∑ i ∈ I, ∑ s : Fin k, U i s y • v i s -
            ∑ i ∈ I, ∑ s : Fin k, U i s x • v i s‖ ≤ 2 * (k : ℝ) * Δ := by
          calc ‖∑ i ∈ I, ∑ s : Fin k, U i s y • v i s -
                ∑ i ∈ I, ∑ s : Fin k, U i s x • v i s‖
              ≤ ‖∑ i ∈ I, ∑ s : Fin k, U i s y • v i s‖ +
                ‖∑ i ∈ I, ∑ s : Fin k, U i s x • v i s‖ := norm_sub_le _ _
            _ ≤ (k : ℝ) * Δ + (k : ℝ) * Δ := add_le_add (hsum_norm y) (hsum_norm x)
            _ = 2 * (k : ℝ) * Δ := by ring
        have hdiff : gFun y - gFun x =
            (φ y - φ x) - (∑ i ∈ I, ∑ s : Fin k, U i s y • v i s -
              ∑ i ∈ I, ∑ s : Fin k, U i s x • v i s) := by
          dsimp only [gFun]; abel
        have hs₀_dist : (δ / 2) * s₀ ≤ δ * dist x y := by
          have h1 : (δ / 2) * s₀ ≤ δ * s₀ := by nlinarith [hs₀_pos, hδ0]
          have h2 : δ * s₀ ≤ δ * dist x y := mul_le_mul_of_nonneg_left hs₀_le hδ0.le
          exact h1.trans h2
        calc ‖gFun y - gFun x‖
            ≤ ‖φ y - φ x‖ + ‖∑ i ∈ I, ∑ s : Fin k, U i s y • v i s -
                ∑ i ∈ I, ∑ s : Fin k, U i s x • v i s‖ := by
              rw [hdiff]; exact norm_sub_le _ _
          _ ≤ (1 - δ) * dist x y + 2 * (k : ℝ) * Δ := add_le_add hφ_xy hsum_xy
          _ ≤ (1 - δ) * dist x y + (δ / 2) * s₀ := by linarith
          _ ≤ (1 - δ) * dist x y + δ * dist x y := by linarith
          _ = dist x y := by ring
      · have hsub_outside : ∀ {a b : X}, f₀ a ∈ closedBall (f₀ x₀) r →
            f₀ b ∉ closedBall (f₀ x₀) R →
            (∀ i ∈ I, ∀ s : Fin k, U i s b = 0) →
            ‖gFun b - gFun a‖ ≤ dist a b := by
          intro a b ha_r hb_R hb_zero
          have hφ_gap : ‖φ b - φ a‖ ≤ ‖f₀ b - f₀ a‖ - δ * R / 3 :=
            norm_radialBallContraction_sub_le_of_not_mem_closedBall (c₀ := f₀ x₀)
              hr_pos.le (by rw [hR_eq]) hδ0.le (by linarith) hb_R ha_r
          have hf0_ab : ‖f₀ b - f₀ a‖ ≤ dist a b := by
            rw [← dist_eq_norm, dist_comm]
            exact f₀.dist_le a b
          have hsum_b : ∑ i ∈ I, ∑ s : Fin k, U i s b • v i s = 0 :=
            Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun s _ ↦ by
              rw [hb_zero i hi s, zero_smul]
          have hdiff : gFun b - gFun a =
              (φ b - φ a) + ∑ i ∈ I, ∑ s : Fin k, U i s a • v i s := by
            dsimp only [gFun]; rw [hsum_b, sub_zero]; abel
          have hkΔ_le : (k : ℝ) * Δ ≤ δ * R / 3 := by
            have h1 : (k : ℝ) * Δ ≤ (δ / 4) * s₀ := by linarith
            have h2 : (δ / 4) * s₀ ≤ δ / 8 := by nlinarith
            nlinarith
          calc ‖gFun b - gFun a‖
              ≤ ‖φ b - φ a‖ + ‖∑ i ∈ I, ∑ s : Fin k, U i s a • v i s‖ := by
                rw [hdiff]; exact norm_add_le _ _
            _ ≤ (dist a b - δ * R / 3) + (k : ℝ) * Δ :=
                add_le_add (hφ_gap.trans (sub_le_sub_right hf0_ab _)) (hsum_norm a)
            _ ≤ dist a b := by linarith
        by_cases hx_R : f₀ x ∈ closedBall (f₀ x₀) R
        · have hy_nR : f₀ y ∉ closedBall (f₀ x₀) R := fun hy_R ↦ hboth ⟨hx_R, hy_R⟩
          have hy_zero : ∀ i ∈ I, ∀ s : Fin k, U i s y = 0 := fun i hi s ↦ by
            by_contra hne
            exact hy_nR (Metric.closedBall_subset_closedBall (by linarith)
              (hactive_ball y i hi ⟨s, hne⟩))
          rcases hact with ⟨i, hi, s, hs⟩ | ⟨i, hi, s, hs⟩
          · exact hsub_outside (hactive_ball x i hi ⟨s, hs⟩) hy_nR hy_zero
          · exact absurd (hy_zero i hi s) hs
        · have hx_zero : ∀ i ∈ I, ∀ s : Fin k, U i s x = 0 := fun i hi s ↦ by
            by_contra hne
            exact hx_R (Metric.closedBall_subset_closedBall (by linarith)
              (hactive_ball x i hi ⟨s, hne⟩))
          rcases hact with ⟨i, hi, s, hs⟩ | ⟨i, hi, s, hs⟩
          · exact absurd (hx_zero i hi s) hs
          · rw [norm_sub_rev, dist_comm x y]
            exact hsub_outside (hactive_ball y i hi ⟨s, hs⟩) hx_R hx_zero
  · push Not at hact
    have hgx : gFun x = φ x := by
      dsimp only [gFun]
      rw [Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun s _ ↦ by
        rw [hact.1 i hi s, zero_smul], sub_zero]
    have hgy : gFun y = φ y := by
      dsimp only [gFun]
      rw [Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun s _ ↦ by
        rw [hact.2 i hi s, zero_smul], sub_zero]
    rw [hgx, hgy, ← dist_eq_norm, dist_comm]
    have h1 := hφ_lip1.dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at h1
    exact h1

private lemma hausdorffContent_globalConeFlattening_on_pieces {X ι : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) {K : Set X}
    {I : Finset ι} {F : ι → Set X}
    {v : ι → Fin (m - n + 1) → EuclideanSpace ℝ (Fin m)}
    (hv : ∀ i ∈ I, Orthonormal ℝ (v i))
    {β η s₀ Δ : ℝ} (hβ0 : 0 < β)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ a ∈ F i, ∀ b ∈ F j, η ≤ dist a b)
    (hs₀_le_eta : 3 * s₀ ≤ η)
    (φ : X → EuclideanSpace ℝ (Fin m)) (ρ : ι → Fin (m - n + 1) → ℝ)
    (hρ_pos : ∀ i ∈ I, ∀ s : Fin (m - n + 1), 0 < ρ i s)
    (hρ_bound : ∀ i ∈ I, ∀ s : Fin (m - n + 1), ∀ (l : ℕ) (y : Fin (l + 1) → F i),
      mixedChainGain (fun z : F i ↦ φ z) (v i s) β (ρ i s) y ≤ Δ)
    (U : ι → Fin (m - n + 1) → X → ℝ)
    (hU_mem : ∀ i ∈ I, ∀ s : Fin (m - n + 1), ∀ {x : X} (hx : x ∈ F i),
      U i s x = mixedChainPotential φ (F i) (v i s) β (ρ i s) ⟨x, hx⟩)
    (hU_far : ∀ i ∈ I, ∀ s : Fin (m - n + 1), ∀ x : X,
      (∀ a ∈ F i, s₀ ≤ dist x a) → U i s x = 0)
    (g : OneLipschitzMap X (EuclideanSpace ℝ (Fin m)))
    (hg_eq : ∀ x : X, g x = φ x - ∑ i ∈ I, ∑ s : Fin (m - n + 1), U i s x • v i s) :
    hausdorffContent (n : ℝ) (g '' K) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * n - 1) * (m : ℝ) ^ ((n : ℝ) / 2) * β) *
        (∑ i ∈ I, μH[n] (F i)) + μH[n] (K \ ⋃ i ∈ I, F i) := by
  classical
  let Uset : Set X := ⋃ i ∈ I, F i
  have hK_split : g '' K ⊆ g '' Uset ∪ g '' (K \ Uset) := by
    rintro _ ⟨x, hxK, rfl⟩
    by_cases hxU : x ∈ Uset
    · exact Or.inl ⟨x, hxU, rfl⟩
    · exact Or.inr ⟨x, ⟨hxK, hxU⟩, rfl⟩
  have hgU_le : hausdorffContent (n : ℝ) (g '' Uset) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * n - 1) * (m : ℝ) ^ ((n : ℝ) / 2) * β) *
        ∑ i ∈ I, μH[n] (F i) := by
    have hgU_eq : g '' Uset = ⋃ i ∈ I, g '' F i := by
      ext y
      exact ⟨fun ⟨x, hx, hxy⟩ ↦
          let ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx; mem_iUnion₂.mpr ⟨i, hi, x, hxi, hxy⟩,
        fun hy ↦
          let ⟨i, hi, x, hxi, hxy⟩ := mem_iUnion₂.mp hy; ⟨x, mem_biUnion hi hxi, hxy⟩⟩
    rw [hgU_eq]
    have hsub_sum : ∀ J : Finset ι,
        hausdorffContent (n : ℝ) (⋃ i ∈ J, g '' F i) ≤
          ∑ i ∈ J, hausdorffContent (n : ℝ) (g '' F i) := fun J ↦ by
      induction J using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        have hbi : (⋃ i ∈ insert a s, g '' F i) = (g '' F a) ∪ (⋃ i ∈ s, g '' F i) := by
          ext y; simp
        rw [hbi, Finset.sum_insert has]
        exact (hausdorffContent_union_le (n : ℝ) _ _).trans (add_le_add le_rfl ih)
    refine (hsub_sum I).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    let ρi : ℝ := Finset.univ.inf' ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩ (ρ i)
    have hρi_pos : 0 < ρi := (Finset.lt_inf'_iff _).mpr fun s _ ↦ hρ_pos i hi s
    have hρi_le : ∀ s : Fin (m - n + 1), ρi ≤ ρ i s :=
      fun s ↦ Finset.inf'_le (ρ i) (Finset.mem_univ s)
    have hgi_lip : LipschitzOnWith 1 g (F i) := g.lipschitzWith.lipschitzOnWith
    have hgi_flat : ∀ s : Fin (m - n + 1), ∀ x ∈ F i, ∀ y ∈ F i, dist x y ≤ ρi →
        |⟪g y - g x, v i s⟫_ℝ| ≤ β * dist x y := by
      intro s x hx y hy hxy
      have hzero_other :
          ∀ z ∈ F i, ∀ j ∈ I, j ≠ i → ∀ t : Fin (m - n + 1), U j t z = 0 :=
        fun z hz j hj hji t ↦ hU_far j hj t z fun b hb ↦ by
          have := hsep i hi j hj hji.symm z hz b hb
          linarith [dist_nonneg (x := z) (y := b)]
      have hg_on_Fi : ∀ z (hz : z ∈ F i),
          g z = φ z - ∑ t : Fin (m - n + 1),
            mixedChainPotential φ (F i) (v i t) β (ρ i t) ⟨z, hz⟩ • v i t := by
        intro z hz
        rw [hg_eq z]
        have hsum_z :
            (∑ j ∈ I, ∑ t : Fin (m - n + 1), U j t z • v j t) =
              ∑ t : Fin (m - n + 1), U i t z • v i t :=
          Finset.sum_eq_single i
            (fun j hj hji ↦ Finset.sum_eq_zero fun t _ ↦ by
              rw [hzero_other z hz j hj hji t, zero_smul])
            (fun h ↦ (h hi).elim)
        rw [hsum_z]
        congr 1
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hU_mem i hi t hz]
      have hdiff : g y - g x =
          (φ y - φ x) - ∑ t : Fin (m - n + 1),
            (mixedChainPotential φ (F i) (v i t) β (ρ i t) ⟨y, hy⟩ -
              mixedChainPotential φ (F i) (v i t) β (ρ i t) ⟨x, hx⟩) • v i t := by
        rw [hg_on_Fi y hy, hg_on_Fi x hx]
        simp only [sub_smul, Finset.sum_sub_distrib]
        abel
      have hsingle : ⟪g y - g x, v i s⟫_ℝ =
          ⟪φ y - φ x, v i s⟫_ℝ -
            (mixedChainPotential φ (F i) (v i s) β (ρ i s) ⟨y, hy⟩ -
              mixedChainPotential φ (F i) (v i s) β (ρ i s) ⟨x, hx⟩) := by
        rw [hdiff, inner_sub_left, sum_inner, Finset.sum_eq_single s]
        · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, (hv i hi).1 s, one_pow, mul_one]
        · intro t _ hts; rw [real_inner_smul_left, (hv i hi).2 hts, mul_zero]
        · intro hs; exact (hs (Finset.mem_univ s)).elim
      rw [hsingle]
      have hb1 := bddAbove_mixedChainPotentialSet_of_le (hρ_bound i hi s) ⟨x, hx⟩
      have hb2 := bddAbove_mixedChainPotentialSet_of_le (hρ_bound i hi s) ⟨y, hy⟩
      have hdist_sub : dist (⟨x, hx⟩ : F i) (⟨y, hy⟩ : F i) ≤ ρ i s := by
        change dist x y ≤ ρ i s
        exact hxy.trans (hρi_le s)
      have hflat_sub :=
        abs_inner_sub_mixedChainPotential_le φ (F i) (v i s) β (ρ i s) hb1 hb2 hdist_sub
      change |⟪φ y - φ x, v i s⟫_ℝ -
          (mixedChainPotential φ (F i) (v i s) β (ρ i s) ⟨y, hy⟩ -
            mixedChainPotential φ (F i) (v i s) β (ρ i s) ⟨x, hx⟩)| ≤ β * dist x y
        at hflat_sub
      exact hflat_sub
    exact hausdorffContent_image_le_of_orthonormal_inner_le hn hnm hgi_lip (hv i hi) hβ0 hρi_pos
      hgi_flat
  have hgDiff_le : hausdorffContent (n : ℝ) (g '' (K \ Uset)) ≤ μH[n] (K \ Uset) := by
    calc hausdorffContent (n : ℝ) (g '' (K \ Uset))
        ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ (n : ℝ) * hausdorffContent (n : ℝ) (K \ Uset) :=
          hausdorffContent_image_le g.lipschitzWith.lipschitzOnWith (Nat.cast_nonneg n)
      _ = hausdorffContent (n : ℝ) (K \ Uset) := by simp
      _ ≤ μH[n] (K \ Uset) := hausdorffContent_le_hausdorffMeasure (n : ℝ) (K \ Uset)
  exact (hausdorffContent_mono (n : ℝ) hK_split).trans
    ((hausdorffContent_union_le (n : ℝ) _ _).trans (add_le_add hgU_le hgDiff_le))

/-- **Global Multi-Piece Metric-Space Cone Flattening Theorem**: for an **arbitrary**
`[MetricSpace X]` with `[MeasurableSpace X] [BorelSpace X]` (zero inner-product or Kirszbraun
assumptions on `X`), given compact `K ⊆ X`, `x₀ ∈ K`, `1 ≤ n ≤ m`, pairwise disjoint
compact pieces `F i ⊆ K` (`i ∈ I`) each equipped with an orthonormal `(m - n + 1)`-frame `v i`
avoiding `[1, 1/β]`-curves of speed `≥ β` along `f₀`, parameters `δ ∈ (0, 1/4)` with
`δ * (10 * (diam K + 1)) ≤ ε / 2` and `(m - n + 1) * (2 * β + β ^ 2) ≤ δ - 3 * δ ^ 2 / 4`,
there exists a globally `1`-Lipschitz map `g : OneLipschitzMap X (EuclideanSpace ℝ (Fin m))`
within `ε` of `f₀` globally on `X` whose `n`-dimensional Hausdorff content on `K` is
controlled by
`C(m, n) * β * ∑ i ∈ I, μH[n] (F i) + μH[n] (K \ ⋃ i ∈ I, F i)`. -/
theorem exists_oneLipschitzMap_globalConeFlattening_on_pieces {X ι : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    {K : Set X} (hK : IsCompact K) {x₀ : X} (hx₀ : x₀ ∈ K)
    {I : Finset ι} {F : ι → Set X}
    (hF_sub : ∀ i ∈ I, F i ⊆ K) (hF_comp : ∀ i ∈ I, IsCompact (F i))
    (hF_disj : (I : Set ι).PairwiseDisjoint F)
    {v : ι → Fin (m - n + 1) → EuclideanSpace ℝ (Fin m)}
    (hv : ∀ i ∈ I, Orthonormal ℝ (v i))
    (f₀ : OneLipschitzMap X (EuclideanSpace ℝ (Fin m)))
    {ε δ β : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hδε : δ * (10 * (Metric.diam K + 1)) ≤ ε / 2)
    (hβ0 : 0 < β) (hβ_sq : ((m - n + 1 : ℕ) : ℝ) * (2 * β + β ^ 2) ≤ δ - 3 * δ ^ 2 / 4)
    (havoid : ∀ i ∈ I, ∀ s : Fin (m - n + 1),
      ∀ γ : BoundedBiLipCurve (F i) (1 / β) (Metric.diam (f₀ '' F i) + 1),
        (∀ a b : γ.dom, (a : ℝ) ≤ (b : ℝ) →
            β * ((b : ℝ) - (a : ℝ)) ≤
              ⟪f₀ (γ.toFun b) - f₀ (γ.toFun a), v i s⟫_ℝ) →
        volume γ.dom = 0) :
    ∃ g : OneLipschitzMap X (EuclideanSpace ℝ (Fin m)),
      (∀ x : X, ‖g x - f₀ x‖ < ε) ∧
      dist g f₀ < ε ∧
      hausdorffContent (n : ℝ) (g '' K) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 * n - 1) * (m : ℝ) ^ ((n : ℝ) / 2) * β) *
          (∑ i ∈ I, μH[n] (F i)) + μH[n] (K \ ⋃ i ∈ I, F i) := by
  classical
  let k : ℕ := m - n + 1
  have hkm : k ≤ m := by dsimp [k]; omega
  let r : ℝ := Metric.diam K + 1
  let R : ℝ := 10 * r
  have hr_pos : 0 < r := by dsimp [r]; linarith [Metric.diam_nonneg (s := K)]
  have hR_ge10 : 10 ≤ R := by dsimp [R, r]; linarith [Metric.diam_nonneg (s := K)]
  have hR_nn : 0 ≤ R := by linarith
  have hK_rad : ∀ a ∈ K, dist a x₀ + 1 ≤ r := fun a ha ↦ by
    have h1 := Metric.dist_le_diam_of_mem hK.isBounded ha hx₀
    dsimp [r]; linarith
  let φ : X → EuclideanSpace ℝ (Fin m) :=
    fun x ↦ radialBallContraction (f₀ x₀) R δ (f₀ x)
  have hφ_lip1 : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun x y ↦ by
    have h1 := (lipschitzWith_radialBallContraction (c₀ := f₀ x₀) hR_nn hδ0.le
      (by linarith)).dist_le_mul (f₀ x) (f₀ y)
    simpa [φ] using h1.trans (mul_le_mul_of_nonneg_left (f₀.dist_le x y) zero_le_one)
  have hφ_ball : ∀ x ∈ closedBall x₀ r, f₀ x ∈ closedBall (f₀ x₀) r :=
    fun x hx ↦ by
      rw [Metric.mem_closedBall] at hx ⊢
      exact (f₀.dist_le x x₀).trans hx
  have hφ_sub_K : ∀ x ∈ K, ∀ y ∈ K, φ y - φ x = (1 - δ) • (f₀ y - f₀ x) :=
    fun x hx y hy ↦
      radialBallContraction_sub_eq_of_mem
        (Metric.closedBall_subset_closedBall (by dsimp [R, r]; linarith)
          (hφ_ball y (Metric.mem_closedBall.mpr (by linarith [hK_rad y hy]))))
        (Metric.closedBall_subset_closedBall (by dsimp [R, r]; linarith)
          (hφ_ball x (Metric.mem_closedBall.mpr (by linarith [hK_rad x hx]))))
  obtain ⟨η, hη_pos, hsep⟩ :=
    exists_pos_pairwise_dist_ge_of_pairwiseDisjoint_isCompact I F hF_comp hF_disj
  let s₀ : ℝ := min (1 / 2) (η / 3)
  have hs₀_pos : 0 < s₀ := lt_min (by norm_num) (by positivity)
  have hs₀_le_half : s₀ ≤ 1 / 2 := min_le_left _ _
  have hs₀_le_eta : 3 * s₀ ≤ η := by linarith [min_le_right (1 / 2) (η / 3)]
  let Δ : ℝ := min (β * s₀) (min (δ * s₀ / (4 * (k : ℝ))) (ε / (4 * (k : ℝ))))
  have hΔ_pos : 0 < Δ := by positivity
  have hΔ_βs : Δ ≤ β * s₀ := min_le_left _ _
  have hΔ_δs : 2 * (k : ℝ) * Δ ≤ (δ / 2) * s₀ := by
    have h1 : Δ ≤ δ * s₀ / (4 * (k : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    calc 2 * (k : ℝ) * Δ ≤ 2 * (k : ℝ) * (δ * s₀ / (4 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (δ / 2) * s₀ := by field_simp [hk_ne]; ring
  have hΔ_eps : (k : ℝ) * Δ < ε / 2 := by
    have h1 : Δ ≤ ε / (4 * (k : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    calc (k : ℝ) * Δ ≤ (k : ℝ) * (ε / (4 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε / 4 := by field_simp [hk_ne]
      _ < ε / 2 := by linarith
  have hρ_ex : ∀ i ∈ I, ∀ s : Fin k, ∃ ρ > 0,
      ∀ (l : ℕ) (y : Fin (l + 1) → F i),
        mixedChainGain (fun z : F i ↦ φ z) (v i s) β ρ y ≤ Δ := by
    intro i hi s
    let φi : F i → EuclideanSpace ℝ (Fin m) := fun z ↦ φ z.val
    have hφi_lip : LipschitzWith 1 φi := LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [NNReal.coe_one, one_mul]
      exact (hφ_lip1.dist_le_mul a.val b.val).trans_eq (by rw [NNReal.coe_one, one_mul]; rfl)
    have hdiam_le : Metric.diam (Set.range φi) ≤ Metric.diam (f₀ '' F i) := by
      rcases (F i).eq_empty_or_nonempty with hFi_empty | ⟨_, _⟩
      · have : IsEmpty (F i) := ⟨fun x ↦ by simpa [hFi_empty] using x.property⟩
        simp [Set.range_eq_empty, Metric.diam_empty, hFi_empty]
      · refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
        dsimp only [φi]
        rw [dist_eq_norm, hφ_sub_K b.val (hF_sub i hi b.property) a.val (hF_sub i hi a.property),
          norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm]
        have hdb : dist (f₀ a.val) (f₀ b.val) ≤ Metric.diam (f₀ '' F i) :=
          Metric.dist_le_diam_of_mem ((hF_comp i hi).image (map_continuous f₀)).isBounded
            ⟨a.val, a.property, rfl⟩ ⟨b.val, b.property, rfl⟩
        exact (mul_le_of_le_one_left dist_nonneg (by linarith)).trans hdb
    refine exists_mixedChain_gain_le (hF_comp i hi) hφi_lip ((hv i hi).1 s) hβ0 hΔ_pos ?_
    intro γ hγ_spd
    let γ' : BoundedBiLipCurve (F i) (1 / β) (Metric.diam (f₀ '' F i) + 1) :=
      { dom := γ.dom
        dom_nonempty := γ.dom_nonempty
        dom_isCompact := γ.dom_isCompact
        dom_subset := γ.dom_subset.trans (Icc_subset_Icc_right (by linarith))
        toFun := γ.toFun
        dist_ge := γ.dist_ge
        dist_le := γ.dist_le }
    refine havoid i hi s γ' fun a b hab ↦ ?_
    have h1 := hγ_spd a b hab
    have hsub : φi (γ.toFun b) - φi (γ.toFun a) =
        (1 - δ) • (f₀ (γ.toFun b).val - f₀ (γ.toFun a).val) :=
      hφ_sub_K _ (hF_sub i hi (γ.toFun a).property) _ (hF_sub i hi (γ.toFun b).property)
    rw [hsub, real_inner_smul_left] at h1
    have hab0 : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab
    nlinarith [mul_nonneg hβ0.le hab0, hδ0, hδ1]
  let ρ : ι → Fin k → ℝ := fun i s ↦ if hi : i ∈ I then (hρ_ex i hi s).choose else 1
  have hρ_pos : ∀ i ∈ I, ∀ s : Fin k, 0 < ρ i s := fun i hi s ↦ by
    dsimp only [ρ]; split_ifs; exact (hρ_ex i hi s).choose_spec.1
  have hρ_bound : ∀ i ∈ I, ∀ s : Fin k, ∀ (l : ℕ) (y : Fin (l + 1) → F i),
      mixedChainGain (fun z : F i ↦ φ z) (v i s) β (ρ i s) y ≤ Δ := fun i hi s l y ↦ by
    dsimp only [ρ]; split_ifs; exact (hρ_ex i hi s).choose_spec.2 l y
  let U : ι → Fin k → X → ℝ := fun i s x ↦
    extMixedPotential φ (F i)
      (fun z : F i ↦ mixedChainPotential φ (F i) (v i s) β (ρ i s) z) (v i s) β x
  have hu_nn : ∀ i ∈ I, ∀ s : Fin k, ∀ z : F i,
      0 ≤ mixedChainPotential φ (F i) (v i s) β (ρ i s) z := fun i hi s z ↦
    mixedChainPotential_nonneg (hρ_bound i hi s) z
  have hu_le : ∀ i ∈ I, ∀ s : Fin k, ∀ z : F i,
      mixedChainPotential φ (F i) (v i s) β (ρ i s) z ≤ Δ := fun i hi s z ↦
    mixedChainPotential_le (hρ_bound i hi s) z
  have hu_lip : ∀ i ∈ I, ∀ s : Fin k, ∀ y z : F i,
      mixedChainPotential φ (F i) (v i s) β (ρ i s) y -
        mixedChainPotential φ (F i) (v i s) β (ρ i s) z ≤
          max 0 ⟪φ y.val - φ z.val, v i s⟫_ℝ + β * dist z y := fun i hi s y z ↦
    mixedChainPotential_sub_le_max_inner_add φ (F i) (v i s) β (ρ i s)
      (bddAbove_mixedChainPotentialSet_of_le (hρ_bound i hi s) z)
  have hU_nn : ∀ i ∈ I, ∀ s : Fin k, ∀ x : X, 0 ≤ U i s x := fun i hi s x ↦
    extMixedPotential_nonneg φ (F i) _ (v i s) β x
  have hU_le : ∀ i ∈ I, ∀ s : Fin k, ∀ x : X, U i s x ≤ Δ := fun i hi s x ↦
    extMixedPotential_le φ (F i) hΔ_pos.le (hu_le i hi s) (v i s) hβ0.le x
  have hU_mem : ∀ i ∈ I, ∀ s : Fin k, ∀ {x : X} (hx : x ∈ F i),
      U i s x = mixedChainPotential φ (F i) (v i s) β (ρ i s) ⟨x, hx⟩ := fun i hi s x hx ↦
    extMixedPotential_eq_of_mem φ (F i) (hu_nn i hi s) (hu_le i hi s) (v i s) hβ0.le
      (hu_lip i hi s) hx
  have hU_far : ∀ i ∈ I, ∀ s : Fin k, ∀ x : X,
      (∀ a ∈ F i, s₀ ≤ dist x a) → U i s x = 0 :=
    fun i hi s x hfar ↦ extMixedPotential_eq_zero_of_forall_dist_ge φ (F i) (hu_le i hi s)
      (v i s) x fun a ha ↦ hΔ_βs.trans (mul_le_mul_of_nonneg_left (hfar a ha) hβ0.le)
  have hU_sub : ∀ i ∈ I, ∀ s : Fin k, ∀ x y : X,
      U i s y - U i s x ≤ max 0 ⟪φ y - φ x, v i s⟫_ℝ + β * dist x y := fun i hi s x y ↦
    extMixedPotential_sub_le φ (F i) (hu_le i hi s) (v i s) hβ0.le x y
  let gFun : X → EuclideanSpace ℝ (Fin m) := fun x ↦
    φ x - ∑ i ∈ I, ∑ s : Fin k, U i s x • v i s
  have hg_lip : LipschitzWith 1 gFun :=
    lipschitzWith_globalConeFlatteningFun hkm hF_sub hv f₀ hr_pos hK_rad rfl hR_ge10
      hδ0 hδ1 hβ0 hβ_sq hsep hs₀_pos hs₀_le_half hs₀_le_eta hΔ_pos hΔ_δs
      hU_nn hU_le hU_far hU_sub
  let g : OneLipschitzMap X (EuclideanSpace ℝ (Fin m)) := ⟨gFun, hg_lip⟩
  have hsum_norm : ∀ x : X,
      ‖∑ i ∈ I, ∑ s : Fin k, U i s x • v i s‖ ≤ (k : ℝ) * Δ := fun x ↦ by
    have hactive_unique : ∀ i ∈ I, ∀ j ∈ I,
        (∃ s : Fin k, U i s x ≠ 0) → (∃ t : Fin k, U j t x ≠ 0) → i = j := by
      intro i hi j hj ⟨s, hsi⟩ ⟨t, htj⟩
      by_contra hij
      have hne_i : ¬ ∀ a ∈ F i, s₀ ≤ dist x a := fun hfar ↦ hsi (hU_far i hi s x hfar)
      have hne_j : ¬ ∀ b ∈ F j, s₀ ≤ dist x b := fun hfar ↦ htj (hU_far j hj t x hfar)
      push Not at hne_i hne_j
      obtain ⟨a, ha, _⟩ := hne_i
      obtain ⟨b, hb, _⟩ := hne_j
      have h1 := hsep i hi j hj hij a ha b hb
      have h2 := dist_triangle a x b
      rw [dist_comm a x] at h2
      linarith
    by_cases hex : ∃ i₀ ∈ I, ∃ s : Fin k, U i₀ s x ≠ 0
    · obtain ⟨i₀, hi₀, s₀', hs₀'⟩ := hex
      have hsingle : (∑ i ∈ I, ∑ s : Fin k, U i s x • v i s) =
          ∑ s : Fin k, U i₀ s x • v i₀ s :=
        Finset.sum_eq_single i₀
          (fun j hj hji ↦ Finset.sum_eq_zero fun s _ ↦ by
            have hzj : U j s x = 0 := by
              by_contra hne
              exact hji (hactive_unique j hj i₀ hi₀ ⟨s, hne⟩ ⟨s₀', hs₀'⟩)
            rw [hzj, zero_smul])
          (fun h ↦ (h hi₀).elim)
      rw [hsingle]
      calc ‖∑ s : Fin k, U i₀ s x • v i₀ s‖
          ≤ ∑ s : Fin k, ‖U i₀ s x • v i₀ s‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin k, Δ := Finset.sum_le_sum fun s _ ↦ by
            rw [norm_smul, (hv i₀ hi₀).1 s, mul_one, Real.norm_of_nonneg (hU_nn i₀ hi₀ s x)]
            exact hU_le i₀ hi₀ s x
        _ = (k : ℝ) * Δ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    · push Not at hex
      have h0 : ∑ i ∈ I, ∑ s : Fin k, U i s x • v i s = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun s _ ↦ by rw [hex i hi s, zero_smul]
      rw [h0, norm_zero]
      exact mul_nonneg (Nat.cast_nonneg k) hΔ_pos.le
  have hpt : ∀ x : X, ‖g x - f₀ x‖ ≤ (k : ℝ) * Δ + δ * R := fun x ↦ by
    have hdiff :
        g x - f₀ x = (φ x - f₀ x) - ∑ i ∈ I, ∑ s : Fin k, U i s x • v i s := by
      dsimp only [g, gFun, OneLipschitzMap.mk_apply]; abel
    rw [hdiff]
    exact (norm_sub_le _ _).trans
      ((add_le_add (norm_radialBallContraction_sub_le hR_nn hδ0.le (f₀ x))
        (hsum_norm x)).trans_eq (add_comm _ _))
  have hC_lt : (k : ℝ) * Δ + δ * R < ε := by
    have hδR : δ * R ≤ ε / 2 := by simpa [R, r] using hδε
    linarith
  refine ⟨g, fun x ↦ (hpt x).trans_lt hC_lt,
    OneLipschitzMap.dist_lt_of_forall_dist_le
      (add_nonneg (mul_nonneg (Nat.cast_nonneg k) hΔ_pos.le) (mul_nonneg hδ0.le hR_nn))
      hC_lt (fun x ↦ by simpa [dist_eq_norm] using hpt x), ?_⟩
  exact hausdorffContent_globalConeFlattening_on_pieces hn hnm hv hβ0 hsep hs₀_le_eta
    φ ρ hρ_pos hρ_bound U hU_mem hU_far g (fun _ ↦ rfl)

/-- Unconditional-`ε, β` global metric-space cone flattening when each compact piece `F i`
contains no bounded `[1, M]`-bi-Lipschitz curve fragment of positive domain Lebesgue measure
(e.g., via `exists_compact_no_boundedBiLipCurve_of_not_albertiRep`). -/
theorem exists_oneLipschitzMap_globalConeFlattening_of_forall_curve_null {X ι : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    {K : Set X} (hK : IsCompact K) {x₀ : X} (hx₀ : x₀ ∈ K)
    {I : Finset ι} {F : ι → Set X}
    (hF_sub : ∀ i ∈ I, F i ⊆ K) (hF_comp : ∀ i ∈ I, IsCompact (F i))
    (hF_disj : (I : Set ι).PairwiseDisjoint F)
    {v : ι → Fin (m - n + 1) → EuclideanSpace ℝ (Fin m)}
    (hv : ∀ i ∈ I, Orthonormal ℝ (v i))
    (f₀ : OneLipschitzMap X (EuclideanSpace ℝ (Fin m)))
    {ε β : ℝ} (hε : 0 < ε) (hβ0 : 0 < β)
    (hno_curve : ∀ i ∈ I, ∀ (M Lmax : ℝ) (γ : BoundedBiLipCurve (F i) M Lmax),
      volume γ.dom = 0) :
    ∃ g : OneLipschitzMap X (EuclideanSpace ℝ (Fin m)),
      (∀ x : X, ‖g x - f₀ x‖ < ε) ∧
      dist g f₀ < ε ∧
      hausdorffContent (n : ℝ) (g '' K) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 * n - 1) * (m : ℝ) ^ ((n : ℝ) / 2) * β) *
          (∑ i ∈ I, μH[n] (F i)) + μH[n] (K \ ⋃ i ∈ I, F i) := by
  let R : ℝ := 10 * (Metric.diam K + 1)
  have hR_pos : 0 < R := by dsimp [R]; linarith [Metric.diam_nonneg (s := K)]
  let δ : ℝ := min (1 / 8) (ε / (2 * R))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hδε : δ * R ≤ ε / 2 := by
    calc δ * R ≤ (ε / (2 * R)) * R := mul_le_mul_of_nonneg_right (min_le_right _ _) hR_pos.le
      _ = ε / 2 := by field_simp [hR_pos.ne']
  let k : ℕ := m - n + 1
  let β' : ℝ := min β ((δ / 4) / (4 * (k : ℝ)))
  have hβ'0 : 0 < β' := lt_min hβ0 (by positivity)
  have hβ'_le : β' ≤ β := min_le_left _ _
  have hβ'_le_δ : β' ≤ (δ / 4) / (4 * (k : ℝ)) := min_le_right _ _
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hβ'_1 : β' ≤ 1 := by
    refine hβ'_le_δ.trans ?_
    rw [div_le_one (by positivity)]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_pos _
    linarith
  have hβ'_sq : (k : ℝ) * (2 * β' + β' ^ 2) ≤ δ - 3 * δ ^ 2 / 4 := by
    have h2 : 2 * β' + β' ^ 2 ≤ 3 * β' := by nlinarith
    have h3 : (k : ℝ) * (3 * β') ≤ 3 * (δ / 16) := by
      have h4 : (k : ℝ) * β' ≤ (k : ℝ) * ((δ / 4) / (4 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left hβ'_le_δ (Nat.cast_nonneg k)
      have h5 : (k : ℝ) * ((δ / 4) / (4 * (k : ℝ))) = δ / 16 := by field_simp [hk_ne]; ring
      linarith
    have h6 : 3 * (δ / 16) ≤ δ - 3 * δ ^ 2 / 4 := by nlinarith
    exact (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)).trans (h3.trans h6)
  obtain ⟨g, hg_pt, hg_dist, hg_hc⟩ := exists_oneLipschitzMap_globalConeFlattening_on_pieces
    hn hnm hK hx₀ hF_sub hF_comp hF_disj hv f₀ hε hδ0 hδ1 hδε hβ'0 hβ'_sq
    (fun i hi s γ _ ↦ hno_curve i hi _ _ γ)
  refine ⟨g, hg_pt, hg_dist, hg_hc.trans ?_⟩
  refine add_le_add
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hβ'_le
      (by positivity))) bot_le)
    le_rfl

end GlobalMetricFlattening

/-! ### Part 3: Nontrivial Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitnesses

/-- Planar witness on `MeasureTheory.planarUnitSegment` (`m = 2, n = 1`): mixed-chain potential
along `e₂ = EuclideanSpace.single 1 1` and its global extension `extMixedPotential` vanish
identically, and `1`-Hausdorff content shrinks by `1 / 2`. -/
theorem coneFlattening_witness_planar_segment {β : ℝ} (hβ : 0 < β) :
    let e₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ (1 / 2 : ℝ) • x
    (∀ x : planarUnitSegment, mixedChainPotential φ planarUnitSegment e₂ β 1 x = 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2),
      extMixedPotential φ planarUnitSegment
        (mixedChainPotential φ planarUnitSegment e₂ β 1) e₂ β x = 0) ∧
    hausdorffContent (1 : ℝ) (φ '' planarUnitSegment) ≤
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) * hausdorffContent (1 : ℝ) planarUnitSegment := by
  intro e₂ φ
  have hinner0 : ∀ x y : EuclideanSpace ℝ (Fin 2),
      x ∈ planarUnitSegment → y ∈ planarUnitSegment →
      ⟪φ y - φ x, e₂⟫_ℝ = 0 := fun x y hx hy ↦ by
    rw [mem_planarUnitSegment_iff] at hx hy
    have hsub : φ y - φ x = (1 / 2 : ℝ) • (y - x) := by dsimp [φ]; module
    rw [hsub, real_inner_smul_left, PiLp.inner_apply]
    simp [e₂, PiLp.single_apply, hx.2, hy.2]
  have hbound : ∀ (k : ℕ) (y : Fin (k + 1) → planarUnitSegment),
      mixedChainGain (fun z : planarUnitSegment ↦ φ z) e₂ β 1 y ≤ 0 := fun k y ↦ by
    refine (mixedChainGain_le_chainGain (fun z : planarUnitSegment ↦ φ z) e₂ β 1 y).trans ?_
    rw [chainGain_def, hinner0 _ _ (y 0).property (y (Fin.last k)).property, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg hβ.le (chainLength_nonneg y))
  have hpot0 :
      ∀ x : planarUnitSegment, mixedChainPotential φ planarUnitSegment e₂ β 1 x = 0 :=
    fun x ↦ le_antisymm (mixedChainPotential_le hbound x) (mixedChainPotential_nonneg hbound x)
  have hlip : LipschitzOnWith (1 / 2 : ℝ≥0) φ planarUnitSegment := by
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    dsimp only [φ]
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    simp
  refine ⟨hpot0, fun x ↦ ?_, by simpa using hausdorffContent_image_le hlip zero_le_one⟩
  exact le_antisymm
    (extMixedPotential_le φ planarUnitSegment le_rfl (fun y ↦ (hpot0 y).le) e₂ hβ.le x)
    (extMixedPotential_nonneg φ planarUnitSegment _ e₂ β x)

/-- Nontrivial witness on a purely `1`-unrectifiable compact set
`S ⊆ EuclideanSpace ℝ (Fin 2)` (`m = 2, n = 1`): `S = {0, e₁}` is compact and purely
`1`-unrectifiable, admits global metric-space flattening via
`exists_oneLipschitzMap_globalConeFlattening_of_forall_curve_null` within any `ε > 0` of
`OneLipschitzMap.id`, and satisfies the `hausdorffContent` shrink bound. -/
theorem coneFlattening_witness_purelyUnrectifiable {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {0, EuclideanSpace.single 0 (1 : ℝ)}
    IsCompact S ∧ PurelyUnrectifiable 1 S ∧
    ∃ g : OneLipschitzMap (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      (∀ x, ‖g x - x‖ < ε) ∧
      dist g OneLipschitzMap.id < ε ∧
      hausdorffContent (1 : ℝ) (g '' S) ≤
        ENNReal.ofReal ((2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2) * β) * μH[1] S := by
  intro S
  have hS_comp : IsCompact S := ((Set.finite_singleton _).insert 0).isCompact
  have hS_pure : PurelyUnrectifiable 1 S :=
    (purelyUnrectifiable_singleton_euclideanSpace_fin_two 0).union
      (purelyUnrectifiable_singleton_euclideanSpace_fin_two (EuclideanSpace.single 0 (1 : ℝ)))
  let I : Finset Unit := {()}
  let F : Unit → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ S
  let v : Unit → Fin (2 - 1 + 1) → EuclideanSpace ℝ (Fin 2) := fun _ i ↦
    EuclideanSpace.single ⟨i.val, i.isLt⟩ 1
  have hv : ∀ i ∈ I, Orthonormal ℝ (v i) := fun _ _ ↦ by
    refine ⟨fun i ↦ by simp [v, PiLp.norm_single], fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [v, PiLp.inner_apply, PiLp.single_apply] at hij ⊢
  have hno : ∀ i ∈ I, ∀ (M Lmax : ℝ) (γ : BoundedBiLipCurve (F i) M Lmax),
      volume γ.dom = 0 := fun _ _ M Lmax γ ↦ by
    have : Finite (F ()) := ((Set.finite_singleton _).insert 0).to_subtype
    have : Finite γ.dom := Finite.of_injective γ.toFun γ.injective_toFun
    exact Set.Finite.measure_zero (Set.toFinite γ.dom) volume
  obtain ⟨g, hpt, hdist, hhc⟩ :=
    exists_oneLipschitzMap_globalConeFlattening_of_forall_curve_null (m := 2) (n := 1) le_rfl
      (by decide) hS_comp (x₀ := (0 : EuclideanSpace ℝ (Fin 2))) (by simp [S])
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ hS_comp) (by simp [I, Set.PairwiseDisjoint])
      hv OneLipschitzMap.id hε hβ hno
  refine ⟨hS_comp, hS_pure, g, hpt, hdist, ?_⟩
  have heq : S \ ⋃ i ∈ I, F i = ∅ := by ext x; simp [I, F]
  rw [heq, measure_empty, add_zero] at hhc
  simpa [I, F] using hhc

end PlanarWitnesses

end MeasureTheory
