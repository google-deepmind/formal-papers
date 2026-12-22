module

public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete
public import Mathlib.Order.LiminfLimsup

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# One-Dimensional Lower Uniform Density and Fekete's Convergence Theorem

For a subset $X \subseteq \mathbb{R}$ and window length $r > 0$, the *minimum interval count*
$$n^-(X, r) \coloneqq \inf_{t \in \mathbb{R}} \#\bigl(X \cap [t, t + r]\bigr)$$
(`Real.minIntervalCard X r`) is superadditive in $r > 0$:
$$n^-(X, r_1) + n^-(X, r_2) \le n^-(X, r_1 + r_2).$$
When $X$ is uniformly discrete (`Metric.IsUniformlyDiscrete X`), the ratio $n^-(X, r) / r$ is
uniformly bounded on $(0, \infty)$ and converges by Fekete's subadditive/superadditive lemma as
$r \to \infty$ to the *lower uniform Beurling density*
$$D^-(X) \coloneqq \liminf_{r \to \infty} \frac{n^-(X, r)}{r}
  = \lim_{r \to \infty} \frac{n^-(X, r)}{r}$$
(`Real.lowerUniformDensity X`).

## Main declarations

* `Real.minIntervalCard`, `Real.lowerUniformDensity`: minimum closed-interval point count and
  1D lower uniform density.
* `Metric.IsUniformlyDiscreteWith.finite_inter_Icc`,
  `Metric.IsUniformlyDiscreteWith.ncard_inter_Icc_le`,
  `Metric.IsUniformlyDiscrete.finite_inter_Icc`: finiteness and linear cardinality bounds on
  bounded intervals for uniformly discrete subsets of `ℝ`.
* `Real.minIntervalCard_add_ge`: superadditivity of `minIntervalCard X` on `(0, ∞)`.
* `Real.tendsto_minIntervalCard_div`: Fekete's convergence
  `Tendsto (fun r ↦ (minIntervalCard X r : ℝ) / r) atTop (𝓝 (lowerUniformDensity X))` for
  uniformly discrete `X`.
* `Real.lowerUniformDensity_image_add_right`, `Real.lowerUniformDensity_image_mul_left`,
  `Real.lowerUniformDensity_mono`: translation invariance, dilation covariance, and set
  monotonicity of `lowerUniformDensity`.
* `Real.lowerUniformDensity_int_mul`: exact density `D^-(b ℤ) = b⁻¹` for `0 < b`.

## References

* Matthias Wellershoff, *Injectivity of sampled Gabor phase retrieval in spaces with general
  integrability conditions*, arXiv:2112.10136 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

section UniformlyDiscreteIcc

namespace Metric

/-- Every bounded closed interval `[a, b]` meets a `δ`-uniformly discrete subset `X ⊆ ℝ` in
finitely many points, with `#(X ∩ [a, b]) * δ ≤ b - a + δ` whenever `a ≤ b`. -/
theorem IsUniformlyDiscreteWith.finset_card_mul_le_of_subset_Icc {δ a b : ℝ} {X : Set ℝ}
    (hX : IsUniformlyDiscreteWith δ X) (hab : a ≤ b) (F : Finset ℝ)
    (hF : (F : Set ℝ) ⊆ X ∩ Icc a b) :
    (F.card : ℝ) * δ ≤ b - a + δ := by
  have hδ : 0 < δ := hX.1
  let m : ℕ := Nat.floor ((b - a) / δ)
  have hcard : F.card ≤ m + 1 := by
    by_contra hgt
    push Not at hgt
    let bin : ℝ → Fin (m + 1) := fun x ↦
      ⟨min m (Nat.floor ((x - a) / δ)), Nat.lt_succ_of_le (min_le_left _ _)⟩
    obtain ⟨x, hxF, y, hyF, hxy, hbin⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := F)
        (t := (Finset.univ : Finset (Fin (m + 1)))) (f := bin)
        (by simpa using hgt) (fun _ _ ↦ Finset.mem_univ _)
    have hx := hF hxF
    have hy := hF hyF
    have hx_le_m : Nat.floor ((x - a) / δ) ≤ m :=
      Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [hx.2.2]) hδ.le)
    have hy_le_m : Nat.floor ((y - a) / δ) ≤ m :=
      Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [hy.2.2]) hδ.le)
    have hfl : Nat.floor ((x - a) / δ) = Nat.floor ((y - a) / δ) := by
      have hval := congrArg Fin.val hbin
      dsimp only [bin] at hval
      rwa [min_eq_right hx_le_m, min_eq_right hy_le_m] at hval
    set k : ℕ := Nat.floor ((x - a) / δ)
    have hk_nn : 0 ≤ (x - a) / δ := div_nonneg (by linarith [hx.2.1]) hδ.le
    have hy_nn : 0 ≤ (y - a) / δ := div_nonneg (by linarith [hy.2.1]) hδ.le
    have hx_lo : (k : ℝ) * δ ≤ x - a := (le_div_iff₀ hδ).mp (Nat.floor_le hk_nn)
    have hx_hi : x - a < (k : ℝ) * δ + δ := by
      have h1 := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((x - a) / δ))
      linarith
    have hy_lo : (k : ℝ) * δ ≤ y - a := (le_div_iff₀ hδ).mp (hfl ▸ Nat.floor_le hy_nn)
    have hy_hi : y - a < (k : ℝ) * δ + δ := by
      have h1 := (div_lt_iff₀ hδ).mp (hfl ▸ Nat.lt_floor_add_one ((y - a) / δ))
      linarith
    have hsep : δ ≤ |x - y| := by
      simpa [Real.dist_eq] using hX.2 hx.1 hy.1 hxy
    have habs : |x - y| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hcast : (F.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hcard
  have hm_le : (m : ℝ) * δ ≤ b - a :=
    (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hδ.le))
  nlinarith

/-- Every bounded closed interval `[a, b]` meets a `δ`-uniformly discrete set in finitely many
points. -/
theorem IsUniformlyDiscreteWith.finite_inter_Icc {δ : ℝ} {X : Set ℝ}
    (hX : IsUniformlyDiscreteWith δ X) (a b : ℝ) : (X ∩ Icc a b).Finite := by
  rcases lt_or_ge b a with hba | hab
  · simp [Icc_eq_empty_of_lt hba]
  · by_contra hinf
    have hδ : 0 < δ := hX.1
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ + 1)
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have hle := hX.finset_card_mul_le_of_subset_Icc hab F hFsub
    have hle' : (F.card : ℝ) ≤ (b - a) / δ + 1 :=
      ((le_div_iff₀ hδ).mpr hle).trans_eq (by field_simp [hδ.ne'])
    exact (hFcard ▸ hle').not_gt hN

/-- Every bounded closed interval `[a, b]` meets a uniformly discrete set in finitely many
points. -/
theorem IsUniformlyDiscrete.finite_inter_Icc {X : Set ℝ} (hX : IsUniformlyDiscrete X)
    (a b : ℝ) : (X ∩ Icc a b).Finite :=
  let ⟨_, hδ⟩ := hX; hδ.finite_inter_Icc a b

/-- Cardinality bound `#(X ∩ [a, b]) ≤ (b - a) / δ + 1` for `δ`-uniformly discrete `X ⊆ ℝ`
whenever `a ≤ b`. -/
theorem IsUniformlyDiscreteWith.ncard_inter_Icc_le {δ a b : ℝ} {X : Set ℝ}
    (hX : IsUniformlyDiscreteWith δ X) (hab : a ≤ b) :
    ((X ∩ Icc a b).ncard : ℝ) ≤ (b - a) / δ + 1 := by
  have hfin := hX.finite_inter_Icc a b
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hle := hX.finset_card_mul_le_of_subset_Icc hab hfin.toFinset (by simp)
  exact ((le_div_iff₀ hX.1).mpr hle).trans_eq (by field_simp [hX.1.ne'])

end Metric

end UniformlyDiscreteIcc

namespace Real

/-! ### 1. Minimum Interval Count, Superadditivity, and Lower Uniform Density -/

/-- Minimum interval point count `n^-(X, r) = inf_{t ∈ ℝ} #(X ∩ [t, t + r])`. -/
def minIntervalCard (X : Set ℝ) (r : ℝ) : ℕ :=
  sInf ((fun t : ℝ ↦ (X ∩ Icc t (t + r)).ncard) '' univ)

/-- Definitional unfolding of `Real.minIntervalCard`. -/
theorem minIntervalCard_def (X : Set ℝ) (r : ℝ) :
    minIntervalCard X r = sInf ((fun t : ℝ ↦ (X ∩ Icc t (t + r)).ncard) '' univ) := rfl

/-- One-dimensional lower uniform Beurling density
`D^-(X) = liminf_{r → ∞} minIntervalCard X r / r`. -/
def lowerUniformDensity (X : Set ℝ) : ℝ :=
  Filter.liminf (fun r : ℝ ↦ (minIntervalCard X r : ℝ) / r) Filter.atTop

/-- Definitional unfolding of `Real.lowerUniformDensity`. -/
theorem lowerUniformDensity_def (X : Set ℝ) :
    lowerUniformDensity X =
      Filter.liminf (fun r : ℝ ↦ (minIntervalCard X r : ℝ) / r) Filter.atTop := rfl

/-- The minimum interval count bounds `(X ∩ [t, t + r]).ncard` from below for all `t : ℝ`. -/
theorem minIntervalCard_le_ncard (X : Set ℝ) (r t : ℝ) :
    minIntervalCard X r ≤ (X ∩ Icc t (t + r)).ncard :=
  Nat.sInf_le ⟨t, mem_univ t, rfl⟩

/-- Characterization of `k ≤ minIntervalCard X r` via uniform interval lower bounds. -/
theorem le_minIntervalCard_iff {X : Set ℝ} {r : ℝ} {k : ℕ} :
    k ≤ minIntervalCard X r ↔ ∀ t : ℝ, k ≤ (X ∩ Icc t (t + r)).ncard := by
  rw [minIntervalCard_def, le_csInf_iff (OrderBot.bddBelow _) (univ_nonempty.image _)]
  simp

/-- Monotonicity of `minIntervalCard` in the window length `r` when `X` is uniformly discrete. -/
theorem minIntervalCard_mono_radius {X : Set ℝ} (hX : Metric.IsUniformlyDiscrete X)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) : minIntervalCard X r₁ ≤ minIntervalCard X r₂ :=
  le_minIntervalCard_iff.mpr fun t ↦ (minIntervalCard_le_ncard X r₁ t).trans
    (Set.ncard_le_ncard (inter_subset_inter_right _ (Icc_subset_Icc_right (by linarith)))
      (hX.finite_inter_Icc t (t + r₂)))

/-- Monotonicity of `minIntervalCard` with respect to set inclusion. -/
theorem minIntervalCard_mono_set {X Y : Set ℝ} (hXY : X ⊆ Y)
    (hY : Metric.IsUniformlyDiscrete Y) (r : ℝ) :
    minIntervalCard X r ≤ minIntervalCard Y r :=
  le_minIntervalCard_iff.mpr fun t ↦ (minIntervalCard_le_ncard X r t).trans
    (Set.ncard_le_ncard (inter_subset_inter_left _ hXY) (hY.finite_inter_Icc t (t + r)))

private lemma minIntervalCard_eq_zero_of_infinite_Icc {X : Set ℝ} {a b r : ℝ}
    (hr : 0 < r) (hinf : (X ∩ Icc a b).Infinite) : minIntervalCard X r = 0 := by
  have hab : a ≤ b := by
    by_contra hlt
    rw [Icc_eq_empty_of_lt (not_le.mp hlt), inter_empty] at hinf
    exact hinf Set.finite_empty
  obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / r)
  have hsub : (X ∩ Icc a b) ⊆ ⋃ j : Fin k, (X ∩ Icc (a + (j : ℝ) * r) (a + (j : ℝ) * r + r)) := by
    intro x ⟨hxX, hxa, hxb⟩
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exfalso
      have hnonneg : 0 ≤ (b - a) / r := div_nonneg (sub_nonneg.mpr hab) hr.le
      simp only [CharP.cast_eq_zero] at hk
      linarith
    · let j₀ : ℕ := min (k - 1) (Nat.floor ((x - a) / r))
      have hj₀ : j₀ < k := Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hkpos zero_lt_one)
      refine mem_iUnion.mpr ⟨⟨j₀, hj₀⟩, hxX, ?_, ?_⟩
      · have hle : (j₀ : ℝ) ≤ (x - a) / r :=
          (Nat.cast_le.mpr (min_le_right _ _)).trans
            (Nat.floor_le (div_nonneg (sub_nonneg.mpr hxa) hr.le))
        have hmul := (le_div_iff₀ hr).mp hle
        linarith
      · by_cases hmin : k - 1 ≤ Nat.floor ((x - a) / r)
        · have hj₀_eq : j₀ = k - 1 := min_eq_left hmin
          have hk_lt : b - a < (k : ℝ) * r := (div_lt_iff₀ hr).mp hk
          have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
            rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hkpos.ne'), Nat.cast_one]
            ring
          have hmul : (j₀ : ℝ) * r + r = (k : ℝ) * r := by
            rw [hj₀_eq]
            calc ((k - 1 : ℕ) : ℝ) * r + r = (((k - 1 : ℕ) : ℝ) + 1) * r := by ring
              _ = (k : ℝ) * r := by rw [hcast]
          dsimp only
          linarith
        · have hj₀_eq : j₀ = Nat.floor ((x - a) / r) := min_eq_right (le_of_not_ge hmin)
          have hlt := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one ((x - a) / r))
          have hmul : (j₀ : ℝ) * r + r = ((Nat.floor ((x - a) / r) : ℝ) + 1) * r := by
            rw [hj₀_eq]; ring
          dsimp only
          linarith
  have hex : ∃ j : Fin k, (X ∩ Icc (a + (j : ℝ) * r) (a + (j : ℝ) * r + r)).Infinite := by
    by_contra hall
    push Not at hall
    exact hinf ((Set.finite_iUnion hall).subset hsub)
  obtain ⟨j, hj⟩ := hex
  have h0 : (X ∩ Icc (a + (j : ℝ) * r) (a + (j : ℝ) * r + r)).ncard = 0 := hj.ncard
  exact Nat.eq_zero_of_le_zero (h0 ▸ minIntervalCard_le_ncard X r (a + (j : ℝ) * r))

/-- **Superadditivity of `minIntervalCard`**: for all `X : Set ℝ` and `0 < r₁, 0 < r₂`,
`minIntervalCard X r₁ + minIntervalCard X r₂ ≤ minIntervalCard X (r₁ + r₂)`. -/
theorem minIntervalCard_add_ge (X : Set ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    minIntervalCard X r₁ + minIntervalCard X r₂ ≤ minIntervalCard X (r₁ + r₂) := by
  classical
  refine le_minIntervalCard_iff.mpr fun t ↦ ?_
  by_cases h1 : (X ∩ Icc t (t + r₁)).Infinite
  · rw [minIntervalCard_eq_zero_of_infinite_Icc hr₁ h1,
      minIntervalCard_eq_zero_of_infinite_Icc hr₂ h1, add_zero]
    exact Nat.zero_le _
  by_cases h2 : (X ∩ Icc (t + r₁) (t + r₁ + r₂)).Infinite
  · rw [minIntervalCard_eq_zero_of_infinite_Icc hr₁ h2,
      minIntervalCard_eq_zero_of_infinite_Icc hr₂ h2, add_zero]
    exact Nat.zero_le _
  rw [not_infinite] at h1 h2
  by_cases h3 : (X ∩ Icc (t + r₁ + r₂) (t + r₁ + r₂ + 1)).Infinite
  · rw [minIntervalCard_eq_zero_of_infinite_Icc hr₂ h3, add_zero]
    have hsub1 : X ∩ Icc t (t + (r₁ + r₂)) ⊆
        (X ∩ Icc t (t + r₁)) ∪ (X ∩ Icc (t + r₁) (t + r₁ + r₂)) := by
      intro x hx
      rcases hx with ⟨hxX, hxa, hxb⟩
      rcases le_or_gt x (t + r₁) with hle | hgt
      · exact Or.inl ⟨hxX, hxa, hle⟩
      · exact Or.inr ⟨hxX, hgt.le, by linarith⟩
    exact (minIntervalCard_le_ncard X r₁ t).trans
      (Set.ncard_le_ncard (inter_subset_inter_right _ (Icc_subset_Icc_right (by linarith)))
        ((h1.union h2).subset hsub1))
  rw [not_infinite] at h3
  let S₁ : Finset ℝ := h2.toFinset.filter (fun x ↦ t + r₁ < x)
  let S₂ : Finset ℝ := h3.toFinset.filter (fun y ↦ t + r₁ + r₂ < y)
  let d₁ : ℝ := if hS₁ : S₁.Nonempty then
    (S₁.image fun x : ℝ ↦ x - (t + r₁)).min' (hS₁.image _) else 1
  let d₂ : ℝ := if hS₂ : S₂.Nonempty then
    (S₂.image fun y : ℝ ↦ y - (t + r₁ + r₂)).min' (hS₂.image _) else 1
  have hd₁ : 0 < d₁ := by
    dsimp only [d₁]
    split_ifs with hS₁
    · obtain ⟨w, hw, hmin⟩ := Finset.mem_image.mp
        (Finset.min'_mem (S₁.image fun x : ℝ ↦ x - (t + r₁)) (hS₁.image _))
      have hgt : t + r₁ < w := (Finset.mem_filter.mp hw).2
      linarith
    · exact zero_lt_one
  have hd₂ : 0 < d₂ := by
    dsimp only [d₂]
    split_ifs with hS₂
    · obtain ⟨w, hw, hmin⟩ := Finset.mem_image.mp
        (Finset.min'_mem (S₂.image fun y : ℝ ↦ y - (t + r₁ + r₂)) (hS₂.image _))
      have hgt : t + r₁ + r₂ < w := (Finset.mem_filter.mp hw).2
      linarith
    · exact zero_lt_one
  let δ : ℝ := min 1 (min r₂ (min (d₁ / 2) (d₂ / 2)))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min hr₂ (lt_min (half_pos hd₁) (half_pos hd₂)))
  have hgap₁ : ∀ x ∈ X, ¬ (t + r₁ < x ∧ x < t + r₁ + δ) := by
    intro x hxX ⟨hlo, hhi⟩
    have hδ_le_r₂ : δ ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
    have hxA₂ : x ∈ h2.toFinset := h2.mem_toFinset.mpr ⟨hxX, hlo.le, by linarith⟩
    have hxS₁ : x ∈ S₁ := Finset.mem_filter.mpr ⟨hxA₂, hlo⟩
    have hne : S₁.Nonempty := ⟨x, hxS₁⟩
    have hle : d₁ ≤ x - (t + r₁) := by
      simp only [d₁, hne, ↓reduceDIte]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x, hxS₁, rfl⟩)
    have hδ_le : δ ≤ d₁ / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hgap₂ : ∀ y ∈ X, ¬ (t + r₁ + r₂ < y ∧ y ≤ t + r₁ + r₂ + δ) := by
    intro y hyX ⟨hlo, hhi⟩
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hyB₂ : y ∈ h3.toFinset := h3.mem_toFinset.mpr ⟨hyX, hlo.le, by linarith⟩
    have hyS₂ : y ∈ S₂ := Finset.mem_filter.mpr ⟨hyB₂, hlo⟩
    have hne : S₂.Nonempty := ⟨y, hyS₂⟩
    have hle : d₂ ≤ y - (t + r₁ + r₂) := by
      simp only [d₂, hne, ↓reduceDIte]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨y, hyS₂, rfl⟩)
    have hδ_le : δ ≤ d₂ / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hset_eq :
      X ∩ Icc (t + r₁ + δ) (t + r₁ + δ + r₂) = X ∩ Ioc (t + r₁) (t + (r₁ + r₂)) := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Ioc]
    refine ⟨fun ⟨hxX, hlo, hhi⟩ ↦ ⟨hxX, by linarith, ?_⟩,
      fun ⟨hxX, hlo, hhi⟩ ↦ ⟨hxX, ?_, by linarith⟩⟩
    · by_contra hgt
      push Not at hgt
      exact hgap₂ x hxX ⟨by linarith, by linarith⟩
    · by_contra hlt
      push Not at hlt
      exact hgap₁ x hxX ⟨hlo, by linarith⟩
  have hunion :
      X ∩ Icc t (t + (r₁ + r₂)) = (X ∩ Icc t (t + r₁)) ∪ (X ∩ Ioc (t + r₁) (t + (r₁ + r₂))) := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Ioc, mem_union]
    refine ⟨fun ⟨hxX, hlo, hhi⟩ ↦ ?_, ?_⟩
    · rcases le_or_gt x (t + r₁) with hle | hgt
      · exact Or.inl ⟨hxX, hlo, hle⟩
      · exact Or.inr ⟨hxX, hgt, hhi⟩
    · rintro (⟨hxX, hlo, hhi⟩ | ⟨hxX, hlo, hhi⟩)
      · exact ⟨hxX, hlo, by linarith⟩
      · exact ⟨hxX, by linarith, hhi⟩
  have hdisj : Disjoint (X ∩ Icc t (t + r₁)) (X ∩ Ioc (t + r₁) (t + (r₁ + r₂))) :=
    Set.disjoint_left.mpr fun _ h1' h2' ↦ not_lt_of_ge h1'.2.2 h2'.2.1
  have hfin_right : (X ∩ Ioc (t + r₁) (t + (r₁ + r₂))).Finite :=
    h2.subset fun _ ⟨hxX, hlo, hhi⟩ ↦ ⟨hxX, hlo.le, by linarith⟩
  calc minIntervalCard X r₁ + minIntervalCard X r₂
      ≤ (X ∩ Icc t (t + r₁)).ncard + (X ∩ Icc (t + r₁ + δ) (t + r₁ + δ + r₂)).ncard :=
        Nat.add_le_add (minIntervalCard_le_ncard X r₁ t)
          (minIntervalCard_le_ncard X r₂ (t + r₁ + δ))
    _ = (X ∩ Icc t (t + r₁)).ncard + (X ∩ Ioc (t + r₁) (t + (r₁ + r₂))).ncard := by
        rw [hset_eq]
    _ = ((X ∩ Icc t (t + r₁)) ∪ (X ∩ Ioc (t + r₁) (t + (r₁ + r₂)))).ncard :=
        (Set.ncard_union_eq hdisj h1 hfin_right).symm
    _ = (X ∩ Icc t (t + (r₁ + r₂))).ncard := by rw [← hunion]

private lemma minIntervalCard_nsmul_ge (X : Set ℝ) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    k * minIntervalCard X r ≤ minIntervalCard X ((k : ℝ) * r) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hnr : 0 < (n : ℝ) * r := mul_pos (Nat.cast_pos.mpr hn) hr
      have hcast : ((n + 1 : ℕ) : ℝ) * r = (n : ℝ) * r + r := by push_cast; ring
      rw [hcast]
      calc (n + 1) * minIntervalCard X r
          = n * minIntervalCard X r + minIntervalCard X r := by ring
        _ ≤ minIntervalCard X ((n : ℝ) * r) + minIntervalCard X r :=
            Nat.add_le_add_right ih _
        _ ≤ minIntervalCard X ((n : ℝ) * r + r) := minIntervalCard_add_ge X hnr hr

private lemma minIntervalCard_div_le_of_isUniformlyDiscreteWith {δ : ℝ} {X : Set ℝ}
    (hX : Metric.IsUniformlyDiscreteWith δ X) {r : ℝ} (hr : 0 < r) :
    (minIntervalCard X r : ℝ) / r ≤ 3 / δ := by
  have hδ : 0 < δ := hX.1
  rcases lt_or_ge r (δ / 2) with hsmall | hlarge
  · have hzero : minIntervalCard X r = 0 := by
      by_contra hne
      have hpos : 1 ≤ minIntervalCard X r := Nat.one_le_iff_ne_zero.mpr hne
      have h0 : 1 ≤ (X ∩ Icc 0 (0 + r)).ncard := hpos.trans (minIntervalCard_le_ncard X r 0)
      have h1 : 1 ≤ (X ∩ Icc (δ / 2) (δ / 2 + r)).ncard :=
        hpos.trans (minIntervalCard_le_ncard X r (δ / 2))
      obtain ⟨x, hxX, hx0, hxr⟩ := Set.ncard_pos (hX.finite_inter_Icc 0 (0 + r)) |>.mp h0
      obtain ⟨y, hyX, hy0, hyr⟩ :=
        Set.ncard_pos (hX.finite_inter_Icc (δ / 2) (δ / 2 + r)) |>.mp h1
      have hxy : x ≠ y := fun h ↦ by subst h; linarith
      have hsep : δ ≤ |x - y| := by simpa [Real.dist_eq] using hX.2 hxX hyX hxy
      have habs : |x - y| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    rw [hzero, Nat.cast_zero, zero_div]
    positivity
  · have hle : (minIntervalCard X r : ℝ) ≤ r / δ + 1 := by
      have h1 : (minIntervalCard X r : ℝ) ≤ ((X ∩ Icc 0 (0 + r)).ncard : ℝ) :=
        Nat.cast_le.mpr (minIntervalCard_le_ncard X r 0)
      have h2 := hX.ncard_inter_Icc_le (a := 0) (b := 0 + r) (by linarith)
      simpa using h1.trans h2
    calc (minIntervalCard X r : ℝ) / r
        ≤ (r / δ + 1) / r := div_le_div_of_nonneg_right hle hr.le
      _ = 1 / δ + 1 / r := by field_simp [hr.ne', hδ.ne']
      _ ≤ 1 / δ + 1 / (δ / 2) := by gcongr
      _ = 3 / δ := by field_simp [hδ.ne']; ring

/-- **Fekete's convergence theorem for 1D lower uniform density**: when `X ⊆ ℝ` is uniformly
discrete, `(minIntervalCard X r : ℝ) / r` converges to `lowerUniformDensity X` as `r → ∞`. -/
theorem tendsto_minIntervalCard_div {X : Set ℝ} (hX : Metric.IsUniformlyDiscrete X) :
    Tendsto (fun r : ℝ ↦ (minIntervalCard X r : ℝ) / r) atTop (𝓝 (lowerUniformDensity X)) := by
  obtain ⟨δ, hδ⟩ := hX
  let g : ℝ → ℝ := fun r ↦ (minIntervalCard X r : ℝ) / r
  let S : Set ℝ := g '' Ioi 0
  have hS_ne : S.Nonempty := ⟨g 1, 1, zero_lt_one, rfl⟩
  have hS_bdd : BddAbove S := ⟨3 / δ, by
    rintro _ ⟨r, hr, rfl⟩
    exact minIntervalCard_div_le_of_isUniformlyDiscreteWith hδ hr⟩
  let L : ℝ := sSup S
  have htend : Tendsto g atTop (𝓝 L) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hr₀_gt⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self L (half_pos hε))
    have hr₀_pos : 0 < r₀ := hr₀
    have hL_nn : 0 ≤ L := (div_nonneg (Nat.cast_nonneg _) zero_le_one).trans
      (le_csSup hS_bdd ⟨1, zero_lt_one, rfl⟩)
    have hC_pos : 0 < L + 1 := by positivity
    let R₀ : ℝ := max (r₀ + 1) (2 * r₀ * (L + 1) / ε + 1)
    filter_upwards [eventually_gt_atTop R₀] with r hr
    have hr_gt1 : r₀ + 1 < r :=
      lt_of_le_of_lt (le_max_left (r₀ + 1) (2 * r₀ * (L + 1) / ε + 1)) hr
    have hr_pos : 0 < r := by linarith
    have h_upper : g r ≤ L := le_csSup hS_bdd ⟨r, hr_pos, rfl⟩
    let k : ℕ := Nat.floor (r / r₀)
    have hk_ge_one : 1 ≤ k := Nat.le_floor (by
      rw [Nat.cast_one, one_le_div hr₀_pos]
      linarith)
    have hk_pos : 0 < k := Nat.lt_of_lt_of_le zero_lt_one hk_ge_one
    have hkr_le : (k : ℝ) * r₀ ≤ r := (le_div_iff₀ hr₀_pos).mp
      (Nat.floor_le (div_nonneg hr_pos.le hr₀_pos.le))
    have hr_lt : r < ((k + 1 : ℕ) : ℝ) * r₀ := by
      have h1 := (div_lt_iff₀ hr₀_pos).mp (Nat.lt_floor_add_one (r / r₀))
      push_cast; linarith
    have hmono : minIntervalCard X ((k : ℝ) * r₀) ≤ minIntervalCard X r :=
      minIntervalCard_mono_radius ⟨δ, hδ⟩ hkr_le
    have hnsmul := minIntervalCard_nsmul_ge X hr₀_pos k
    have hcast_nsmul : ((k : ℝ) * (minIntervalCard X r₀ : ℝ)) ≤ (minIntervalCard X r : ℝ) := by
      exact_mod_cast hnsmul.trans hmono
    have hgr_ge : ((k : ℝ) * r₀ / r) * g r₀ ≤ g r := by
      have h1 : ((k : ℝ) * r₀ / r) * g r₀ = ((k : ℝ) * (minIntervalCard X r₀ : ℝ)) / r := by
        dsimp only [g]
        field_simp [hr₀_pos.ne', hr_pos.ne']
      rw [h1]
      exact div_le_div_of_nonneg_right hcast_nsmul hr_pos.le
    have hgr₀_le : g r₀ ≤ L + 1 := (le_csSup hS_bdd ⟨r₀, hr₀_pos, rfl⟩).trans (by linarith)
    have hgr₀_nn : 0 ≤ g r₀ := div_nonneg (Nat.cast_nonneg _) hr₀_pos.le
    have hratio : 1 - r₀ / r ≤ (k : ℝ) * r₀ / r := by
      have : r - r₀ ≤ (k : ℝ) * r₀ := by push_cast at hr_lt; linarith
      calc 1 - r₀ / r = (r - r₀) / r := by field_simp [hr_pos.ne']
        _ ≤ ((k : ℝ) * r₀) / r := div_le_div_of_nonneg_right this hr_pos.le
    have hr₀_div_r : (r₀ / r) * (L + 1) < ε / 2 := by
      have hr_gt2 : 2 * r₀ * (L + 1) / ε < r :=
        lt_of_le_of_lt (by have := le_max_right (r₀ + 1) (2 * r₀ * (L + 1) / ε + 1); linarith) hr
      have hmul := (div_lt_iff₀ hε).mp hr_gt2
      rw [div_mul_eq_mul_div, div_lt_iff₀ hr_pos]
      linarith
    have h_lower : L - ε < g r := by
      have h1 : (1 - r₀ / r) * g r₀ ≤ g r :=
        (mul_le_mul_of_nonneg_right hratio hgr₀_nn).trans hgr_ge
      have h2 : (r₀ / r) * g r₀ ≤ (r₀ / r) * (L + 1) :=
        mul_le_mul_of_nonneg_left hgr₀_le (div_nonneg hr₀_pos.le hr_pos.le)
      linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hliminf : lowerUniformDensity X = L := htend.liminf_eq
  rwa [hliminf]

/-! ### 2. Invariance, Monotonicity, and Lattice Density -/

/-- `lowerUniformDensity` is always nonnegative. -/
theorem lowerUniformDensity_nonneg (X : Set ℝ) : 0 ≤ lowerUniformDensity X := by
  rw [lowerUniformDensity_def, Filter.liminf_eq]
  have hmem : (0 : ℝ) ∈ {a : ℝ | ∀ᶠ r : ℝ in atTop, a ≤ (minIntervalCard X r : ℝ) / r} :=
    (eventually_gt_atTop 0).mono fun r hr ↦ div_nonneg (Nat.cast_nonneg _) hr.le
  by_cases hbdd : BddAbove {a : ℝ | ∀ᶠ r : ℝ in atTop, a ≤ (minIntervalCard X r : ℝ) / r}
  · exact le_csSup hbdd hmem
  · exact le_of_eq (Real.sSup_of_not_bddAbove hbdd).symm

/-- `minIntervalCard` is invariant under translation of `X`. -/
theorem minIntervalCard_image_add_right (X : Set ℝ) (a r : ℝ) :
    minIntervalCard ((fun x : ℝ ↦ x + a) '' X) r = minIntervalCard X r := by
  dsimp only [minIntervalCard]
  congr 1
  ext n
  simp only [mem_image, mem_univ, true_and]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t - a, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨t + a, ?_⟩⟩
  · have himg : (fun x : ℝ ↦ x + a) '' (X ∩ Icc (t - a) (t - a + r)) =
        ((fun x : ℝ ↦ x + a) '' X) ∩ Icc t (t + r) := by
      ext y
      simp only [mem_image, mem_inter_iff, mem_Icc]
      refine ⟨fun ⟨x, ⟨hxX, hlo, hhi⟩, hxy⟩ ↦ ⟨⟨x, hxX, hxy⟩, by linarith, by linarith⟩,
        fun ⟨⟨x, hxX, hxy⟩, hlo, hhi⟩ ↦ ⟨x, ⟨hxX, by linarith, by linarith⟩, hxy⟩⟩
    rw [← ht, ← himg, Set.ncard_image_of_injective _ (add_left_injective a)]
  · have himg : (fun x : ℝ ↦ x + a) '' (X ∩ Icc t (t + r)) =
        ((fun x : ℝ ↦ x + a) '' X) ∩ Icc (t + a) (t + a + r) := by
      ext y
      simp only [mem_image, mem_inter_iff, mem_Icc]
      refine ⟨fun ⟨x, ⟨hxX, hlo, hhi⟩, hxy⟩ ↦ ⟨⟨x, hxX, hxy⟩, by linarith, by linarith⟩,
        fun ⟨⟨x, hxX, hxy⟩, hlo, hhi⟩ ↦ ⟨x, ⟨hxX, by linarith, by linarith⟩, hxy⟩⟩
    rw [← ht, ← himg, Set.ncard_image_of_injective _ (add_left_injective a)]

/-- `lowerUniformDensity` is invariant under translation of `X`. -/
theorem lowerUniformDensity_image_add_right (X : Set ℝ) (a : ℝ) :
    lowerUniformDensity ((fun x : ℝ ↦ x + a) '' X) = lowerUniformDensity X := by
  simp only [lowerUniformDensity_def, minIntervalCard_image_add_right]

/-- Scaling `X` by `c > 0` scales the window length in `minIntervalCard` by `c`. -/
theorem minIntervalCard_image_mul_left (X : Set ℝ) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    minIntervalCard ((fun x : ℝ ↦ c * x) '' X) (c * r) = minIntervalCard X r := by
  dsimp only [minIntervalCard]
  congr 1
  ext n
  simp only [mem_image, mem_univ, true_and]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨c⁻¹ * t, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨c * t, ?_⟩⟩
  · have himg : (fun x : ℝ ↦ c * x) '' (X ∩ Icc (c⁻¹ * t) (c⁻¹ * t + r)) =
        ((fun x : ℝ ↦ c * x) '' X) ∩ Icc t (t + c * r) := by
      ext y
      simp only [mem_image, mem_inter_iff, mem_Icc]
      refine ⟨fun ⟨x, ⟨hxX, hlo, hhi⟩, hxy⟩ ↦ ⟨⟨x, hxX, hxy⟩, ?_, ?_⟩,
        fun ⟨⟨x, hxX, hxy⟩, hlo, hhi⟩ ↦ ⟨x, ⟨hxX, ?_, ?_⟩, hxy⟩⟩
      · have := mul_le_mul_of_nonneg_left hlo hc.le
        rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this
        linarith
      · have := mul_le_mul_of_nonneg_left hhi hc.le
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this
        linarith
      · have := mul_le_mul_of_nonneg_left (by linarith : t ≤ c * x) (inv_nonneg.mpr hc.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at this
      · have := mul_le_mul_of_nonneg_left (by linarith : c * x ≤ t + c * r) (inv_nonneg.mpr hc.le)
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul,
          ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at this
        exact this
    rw [← ht, ← himg, Set.ncard_image_of_injective _ (mul_right_injective₀ hc.ne')]
  · have himg : (fun x : ℝ ↦ c * x) '' (X ∩ Icc t (t + r)) =
        ((fun x : ℝ ↦ c * x) '' X) ∩ Icc (c * t) (c * t + c * r) := by
      ext y
      simp only [mem_image, mem_inter_iff, mem_Icc]
      refine ⟨fun ⟨x, ⟨hxX, hlo, hhi⟩, hxy⟩ ↦ ⟨⟨x, hxX, hxy⟩, ?_, ?_⟩,
        fun ⟨⟨x, hxX, hxy⟩, hlo, hhi⟩ ↦ ⟨x, ⟨hxX, ?_, ?_⟩, hxy⟩⟩
      · have := mul_le_mul_of_nonneg_left hlo hc.le; linarith
      · have := mul_le_mul_of_nonneg_left hhi hc.le; linarith
      · exact le_of_mul_le_mul_left (by linarith) hc
      · exact le_of_mul_le_mul_left (by linarith) hc
    rw [← ht, ← himg, Set.ncard_image_of_injective _ (mul_right_injective₀ hc.ne')]

/-- Dilation covariance of `lowerUniformDensity`: for `c > 0`,
`lowerUniformDensity ((fun x ↦ c * x) '' X) = c⁻¹ * lowerUniformDensity X`. -/
theorem lowerUniformDensity_image_mul_left (X : Set ℝ) (hX : Metric.IsUniformlyDiscrete X)
    {c : ℝ} (hc : 0 < c) :
    lowerUniformDensity ((fun x : ℝ ↦ c * x) '' X) = c⁻¹ * lowerUniformDensity X := by
  have hX' : Metric.IsUniformlyDiscrete ((fun x : ℝ ↦ c * x) '' X) := by
    obtain ⟨δ, hδ⟩ := hX
    refine ⟨c * δ, mul_pos hc hδ.1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have hxy : x ≠ y := fun h ↦ hne (congrArg (fun u ↦ c * u) h)
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hδ.2 hx hy hxy) hc.le
  have ht1 : Tendsto
      (fun r : ℝ ↦ (minIntervalCard ((fun x : ℝ ↦ c * x) '' X) (c * r) : ℝ) / (c * r))
      atTop (𝓝 (lowerUniformDensity ((fun x : ℝ ↦ c * x) '' X))) :=
    (tendsto_minIntervalCard_div hX').comp (tendsto_id.const_mul_atTop hc)
  have ht2 : Tendsto (fun r : ℝ ↦ c⁻¹ * ((minIntervalCard X r : ℝ) / r))
      atTop (𝓝 (c⁻¹ * lowerUniformDensity X)) :=
    (tendsto_minIntervalCard_div hX).const_mul c⁻¹
  have heq : (fun r : ℝ ↦ (minIntervalCard ((fun x : ℝ ↦ c * x) '' X) (c * r) : ℝ) / (c * r)) =
      fun r : ℝ ↦ c⁻¹ * ((minIntervalCard X r : ℝ) / r) := by
    ext r
    rw [minIntervalCard_image_mul_left X hc r]
    field_simp [hc.ne']
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- Monotonicity of `lowerUniformDensity`: if `X ⊆ Y` and `Y` is uniformly discrete, then
`lowerUniformDensity X ≤ lowerUniformDensity Y`. -/
theorem lowerUniformDensity_mono {X Y : Set ℝ} (hXY : X ⊆ Y)
    (hY : Metric.IsUniformlyDiscrete Y) :
    lowerUniformDensity X ≤ lowerUniformDensity Y := by
  have hX : Metric.IsUniformlyDiscrete X := hY.subset hXY
  refine le_of_tendsto_of_tendsto' (tendsto_minIntervalCard_div hX)
    (tendsto_minIntervalCard_div hY) fun r ↦ ?_
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have h0 : ∀ Z : Set ℝ, minIntervalCard Z r = 0 := fun Z ↦
      Nat.eq_zero_of_le_zero
        (Nat.sInf_le ⟨0, mem_univ 0, by simp [Icc_eq_empty_of_lt hr]⟩)
    simp [h0 X, h0 Y]
  · simp
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (minIntervalCard_mono_set hXY hY r)) hr.le

/-- `lowerUniformDensity ∅ = 0`. -/
@[simp]
theorem lowerUniformDensity_empty : lowerUniformDensity (∅ : Set ℝ) = 0 := by
  have h0 : ∀ r : ℝ, (minIntervalCard (∅ : Set ℝ) r : ℝ) / r = 0 := fun r ↦ by
    have : minIntervalCard (∅ : Set ℝ) r = 0 :=
      Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨0, mem_univ 0, by simp⟩)
    rw [this]; simp
  rw [lowerUniformDensity_def]
  simp [h0]

/-- The scaled integer lattice `b ℤ = Set.range (fun k : ℤ ↦ b * (k : ℝ))` (`0 < b`) is
`b`-uniformly discrete. -/
theorem isUniformlyDiscreteWith_int_mul {b : ℝ} (hb : 0 < b) :
    Metric.IsUniformlyDiscreteWith b (Set.range fun k : ℤ ↦ b * (k : ℝ)) := by
  refine ⟨hb, ?_⟩
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
  have hmn : m ≠ n := fun h ↦ hne (congrArg (fun k : ℤ ↦ b * (k : ℝ)) h)
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hb, ← Int.cast_sub]
  have h1 : (1 : ℝ) ≤ |(m - n : ℤ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
  rw [Int.cast_abs] at h1
  nlinarith

/-- **Lower uniform density of a scaled integer lattice**: for `0 < b`,
`lowerUniformDensity (Set.range fun k : ℤ ↦ b * (k : ℝ)) = b⁻¹`. -/
theorem lowerUniformDensity_int_mul {b : ℝ} (hb : 0 < b) :
    lowerUniformDensity (Set.range fun k : ℤ ↦ b * (k : ℝ)) = b⁻¹ := by
  let Λ : Set ℝ := Set.range fun k : ℤ ↦ b * (k : ℝ)
  have hΛ : Metric.IsUniformlyDiscrete Λ :=
    (isUniformlyDiscreteWith_int_mul hb).isUniformlyDiscrete
  have htend : Tendsto (fun r : ℝ ↦ (minIntervalCard Λ r : ℝ) / r) atTop (𝓝 b⁻¹) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let R₀ : ℝ := max 1 (2 / ε + 1)
    filter_upwards [eventually_gt_atTop R₀] with r hr
    have hr_pos : 0 < r :=
      lt_of_lt_of_le (by have := le_max_left 1 (2 / ε + 1); linarith) hr.le
    have hlow : r / b - 1 ≤ (minIntervalCard Λ r : ℝ) := by
      have hcast : ∀ t : ℝ, r / b - 1 ≤ ((Λ ∩ Icc t (t + r)).ncard : ℝ) := fun t ↦ by
        let a : ℤ := Int.ceil (t / b)
        let c : ℤ := Int.floor ((t + r) / b)
        have ha_ge : t / b ≤ (a : ℝ) := Int.le_ceil _
        have ha_lt : (a : ℝ) < t / b + 1 := Int.ceil_lt_add_one _
        have hc_le : (c : ℝ) ≤ (t + r) / b := Int.floor_le _
        have hc_gt : (t + r) / b - 1 < (c : ℝ) := by
          linarith [Int.lt_floor_add_one ((t + r) / b)]
        have hac1 : a ≤ c + 1 := by
          have h1 : (a : ℝ) < (c : ℝ) + 2 := by
            have : (t + r) / b = t / b + r / b := add_div t r b
            linarith [div_pos hr_pos hb]
          have hcast2 : (a : ℝ) < ((c + 2 : ℤ) : ℝ) := by push_cast; linarith
          have hac_lt : a < c + 2 := Int.cast_lt.mp hcast2
          omega
        let n : ℕ := (c - a + 1).toNat
        have hn_cast : (n : ℝ) = (c : ℝ) - (a : ℝ) + 1 := by
          have hnn : 0 ≤ c - a + 1 := by omega
          have htoNat : ((n : ℕ) : ℤ) = c - a + 1 := Int.toNat_of_nonneg hnn
          exact_mod_cast htoNat
        let f : Fin n → ℝ := fun j ↦ b * ((a + (j.val : ℤ) : ℤ) : ℝ)
        have hf_inj : Function.Injective f := fun i j hij ↦ by
          have hmul : b * ((a + (i.val : ℤ) : ℤ) : ℝ) = b * ((a + (j.val : ℤ) : ℤ) : ℝ) := hij
          have h1 : (a + (i.val : ℤ) : ℤ) = a + (j.val : ℤ) :=
            Int.cast_injective (mul_right_injective₀ hb.ne' hmul)
          exact Fin.ext (Int.ofNat.inj (add_left_cancel h1))
        have hf_maps : Set.MapsTo f Set.univ (Λ ∩ Icc t (t + r)) := fun j _ ↦ by
          refine ⟨⟨a + (j.val : ℤ), rfl⟩, ?_, ?_⟩
          · have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
            have h1 := (div_le_iff₀ hb).mp ha_ge
            dsimp only [f]; push_cast; nlinarith
          · have hj_lt : (j.val : ℝ) < (n : ℝ) := by exact_mod_cast j.isLt
            have hj_le : (a : ℝ) + (j.val : ℝ) ≤ (c : ℝ) := by
              have : (a : ℤ) + (j.val : ℤ) ≤ c := by omega
              exact_mod_cast this
            have h1 := (le_div_iff₀ hb).mp (hj_le.trans hc_le)
            dsimp only [f]; push_cast; linarith
        have hcard_le : n ≤ (Λ ∩ Icc t (t + r)).ncard := by
          have h1 := Set.ncard_image_of_injective (Set.univ : Set (Fin n)) hf_inj
          rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
          rw [← h1]
          exact Set.ncard_le_ncard (Set.image_subset_iff.mpr hf_maps)
            ((isUniformlyDiscreteWith_int_mul hb).finite_inter_Icc t (t + r))
        have hcast_le : (n : ℝ) ≤ ((Λ ∩ Icc t (t + r)).ncard : ℝ) := by exact_mod_cast hcard_le
        have : (t + r) / b = t / b + r / b := add_div t r b
        linarith
      have hceil : Nat.ceil (max 0 (r / b - 1)) ≤ minIntervalCard Λ r := by
        refine le_minIntervalCard_iff.mpr fun t ↦ ?_
        have h1 := hcast t
        have hmax : max 0 (r / b - 1) ≤ ((Λ ∩ Icc t (t + r)).ncard : ℝ) :=
          max_le (Nat.cast_nonneg _) h1
        exact Nat.ceil_le.mpr hmax
      have hcast2 : (Nat.ceil (max 0 (r / b - 1)) : ℝ) ≤ (minIntervalCard Λ r : ℝ) := by
        exact_mod_cast hceil
      exact ((le_max_right 0 (r / b - 1)).trans (Nat.le_ceil _)).trans hcast2
    have hhigh : (minIntervalCard Λ r : ℝ) ≤ r / b + 1 := by
      have h1 : (minIntervalCard Λ r : ℝ) ≤ ((Λ ∩ Icc (b / 2) (b / 2 + r)).ncard : ℝ) :=
        Nat.cast_le.mpr (minIntervalCard_le_ncard Λ r (b / 2))
      have h2 := (isUniformlyDiscreteWith_int_mul hb).ncard_inter_Icc_le
        (a := b / 2) (b := b / 2 + r) (by linarith)
      simpa using h1.trans h2
    have hdiv_lo : b⁻¹ - 1 / r ≤ (minIntervalCard Λ r : ℝ) / r := by
      calc b⁻¹ - 1 / r = (r / b - 1) / r := by field_simp [hb.ne', hr_pos.ne']
        _ ≤ (minIntervalCard Λ r : ℝ) / r := div_le_div_of_nonneg_right hlow hr_pos.le
    have hdiv_hi : (minIntervalCard Λ r : ℝ) / r ≤ b⁻¹ + 1 / r := by
      calc (minIntervalCard Λ r : ℝ) / r
          ≤ (r / b + 1) / r := div_le_div_of_nonneg_right hhigh hr_pos.le
        _ = b⁻¹ + 1 / r := by field_simp [hb.ne', hr_pos.ne']
    have hr_gt2 : 2 / ε < r :=
      lt_of_le_of_lt (by have := le_max_right 1 (2 / ε + 1); linarith) hr
    have h1r : 1 / r < ε := by
      have h1 : 1 < r * ε := by
        have := (div_lt_iff₀ hε).mp hr_gt2
        linarith
      exact (div_lt_iff₀ hr_pos).mpr (by linarith)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  exact tendsto_nhds_unique (tendsto_minIntervalCard_div hΛ) htend

end Real

