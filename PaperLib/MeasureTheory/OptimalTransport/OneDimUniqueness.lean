module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement

import Mathlib.Analysis.Convex.StrictConvexSpace
import TauCeti.Probability.Cdf

/-!
# Uniqueness and Cumulative Laws of One-Dimensional Monotone Couplings

This module proves cumulative distribution formulas, chain-support characterization, and strict-cost
uniqueness for `MeasureTheory.Measure.quantileCoupling` on the real line:

1. **Lower-quadrant and singleton mass formulas**:
   `MeasureTheory.Measure.quantileCoupling_Iic_prod_Iic` gives the Fréchet–Hoeffding upper bound
   `(μ.quantileCoupling ν) (Iic a ×ˢ Iic b) = min (μ (Iic a)) (ν (Iic b))`, and
   `MeasureTheory.Measure.quantileCoupling_singleton` evaluates atom masses
   `(μ.quantileCoupling ν) {(a, b)}` via the overlap of quantile intervals
   `(μ.real (Iio a), cdf μ a]` and `(ν.real (Iio b), cdf ν b]`.
2. **Extensionality on lower quadrants and chain-support uniqueness**:
   `MeasureTheory.Measure.eq_of_forall_Iic_prod_Iic` shows that finite Borel measures on `ℝ × ℝ`
   are determined by closed lower quadrants `Iic a ×ˢ Iic b`, and
   `MeasureTheory.Measure.eq_quantileCoupling_of_isChain` proves that any coupling of probability
   measures concentrated on an order chain equals `quantileCoupling`.
3. **Uniqueness for strictly convex displacement costs**:
   `MeasureTheory.Measure.eq_quantileCoupling_of_isOptimalCoupling_strictConvexOn` proves Villani's
   one-dimensional uniqueness theorem (`Topics in Optimal Transportation`, Theorem 2.18 and
   Remark 2.19; Santambrogio, Theorem 2.9): for a continuous nonnegative strictly convex
   displacement cost `h (x - y)` of finite optimal cost, `μ.quantileCoupling ν` is the unique
   optimal coupling. Specializing to `|x - y| ^ p` (`1 < p < ∞`) yields
   `MeasureTheory.Measure.eq_quantileCoupling_of_isOptimalCoupling_edist_rpow` and
   `MeasureTheory.Measure.existsUnique_isOptimalCoupling_edist_rpow`.
4. **Sharpness at `p = 1`**:
   `MeasureTheory.Measure.exists_ne_quantileCoupling_isOptimalCoupling_edist_one` exhibits two
   two-point laws on `ℝ` admitting a distinct anti-monotone optimal coupling for `W₁`.

## Main declarations

- `MeasureTheory.Measure.quantileCoupling_Iic_prod_Iic`,
  `MeasureTheory.Measure.quantileCoupling_singleton`.
- `MeasureTheory.Measure.eq_of_forall_Iic_prod_Iic`,
  `MeasureTheory.Measure.eq_quantileCoupling_of_isChain`.
- `MeasureTheory.Measure.eq_quantileCoupling_of_isOptimalCoupling_strictConvexOn`,
  `MeasureTheory.Measure.eq_quantileCoupling_of_isOptimalCoupling_edist_rpow`,
  `MeasureTheory.Measure.existsUnique_isOptimalCoupling_edist_rpow`.
- `MeasureTheory.Measure.exists_ne_quantileCoupling_isOptimalCoupling_edist_one`.

## Source correspondence

- Literature: C. Villani, *Topics in Optimal Transportation*, GSM 58, AMS (2003), Theorem 2.18 and
  Remark 2.19; F. Santambrogio, *Optimal Transport for Applied Mathematicians*, Birkhäuser (2015),
  §2.2, Theorem 2.9; F. Maggi, *Optimal Mass Transport on Euclidean Spaces*, Cambridge University
  Press (2023), Theorem 16.1.

## References

* Xinran Liu, Rocío Díaz Martín, Yikun Bai, Ashkan Shahbazi, Matthew Thorpe, et al., *Expected
  Sliced Transport Plans*, arXiv:2410.12176 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

/-! ### 1. Lower-quadrant and singleton mass formulas for `quantileCoupling` -/

/-- **Fréchet–Hoeffding cumulative distribution of the monotone coupling.** For any two probability
measures `μ` and `ν` on `ℝ` and any `a, b : ℝ`, the mass assigned by `μ.quantileCoupling ν` to the
closed lower quadrant `Iic a ×ˢ Iic b` is `min (μ (Iic a)) (ν (Iic b))`. -/
theorem quantileCoupling_Iic_prod_Iic (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (a b : ℝ) :
    μ.quantileCoupling ν (Iic a ×ˢ Iic b) = min (μ (Iic a)) (ν (Iic b)) := by
  have hπ := isCoupling_quantileCoupling μ ν
  have hunion : Iic a ×ˢ Iic b ∪ Iic a ×ˢ Ioi b = Iic a ×ˢ (univ : Set ℝ) := by
    ext z
    simp only [mem_union, mem_prod, mem_Iic, mem_Ioi, mem_univ, and_true]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun ha ↦ (le_or_gt z.2 b).imp (fun hb ↦ ⟨ha, hb⟩) (fun hb ↦ ⟨ha, hb⟩)⟩
  have hdisj : Disjoint (Iic a ×ˢ Iic b) (Iic a ×ˢ Ioi b) :=
    Set.disjoint_left.2 fun _ h₁ h₂ ↦ (not_lt_of_ge h₁.2) h₂.2
  have hsplit : μ.quantileCoupling ν (Iic a ×ˢ Iic b) + μ.quantileCoupling ν (Iic a ×ˢ Ioi b) =
      μ (Iic a) := by
    rw [← measure_union hdisj (measurableSet_Iic.prod measurableSet_Ioi), hunion,
      hπ.measure_prod_univ measurableSet_Iic]
  rw [quantileCoupling_Iic_prod_Ioi, ENNReal.ofReal_sub _ (cdf_nonneg ν b),
    ofReal_cdf, ofReal_cdf] at hsplit
  rcases le_total (μ (Iic a)) (ν (Iic b)) with hle | hle
  · rw [min_eq_left hle]
    have hzero : μ (Iic a) - ν (Iic b) = 0 := tsub_eq_zero_of_le hle
    simpa [hzero] using hsplit
  · rw [min_eq_right hle]
    have hfin : μ (Iic a) - ν (Iic b) ≠ ∞ :=
      ne_top_of_le_ne_top (measure_ne_top μ _) tsub_le_self
    have hrhs : ν (Iic b) + (μ (Iic a) - ν (Iic b)) = μ (Iic a) := add_tsub_cancel_of_le hle
    exact (ENNReal.add_left_inj hfin).1 (hsplit.trans hrhs.symm)

/-- **Atom-mass formula for the monotone coupling.** For any two probability measures `μ` and `ν`
on `ℝ` and any `(a, b) : ℝ × ℝ`, the singleton mass `μ.quantileCoupling ν {(a, b)}` equals the
overlap length `ENNReal.ofReal (min (cdf μ a) (cdf ν b) - max (μ.real (Iio a)) (ν.real (Iio b)))`
of the jump intervals `(μ.real (Iio a), cdf μ a]` and `(ν.real (Iio b), cdf ν b]`. -/
theorem quantileCoupling_singleton (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (a b : ℝ) :
    μ.quantileCoupling ν {(a, b)} =
      ENNReal.ofReal (min (cdf μ a) (cdf ν b) - max (μ.real (Iio a)) (ν.real (Iio b))) := by
  have hmeas : MeasurableSet ({(a, b)} : Set (ℝ × ℝ)) := measurableSet_singleton _
  rw [quantileCoupling_def, map_apply (by fun_prop) hmeas,
    restrict_apply (hmeas.preimage (by fun_prop))]
  set l := max (μ.real (Iio a)) (ν.real (Iio b))
  set r := min (cdf μ a) (cdf ν b)
  let S : Set ℝ := (fun t ↦ (μ.quantile t, ν.quantile t)) ⁻¹' {(a, b)} ∩ Ioo 0 1
  have hl0 : 0 ≤ l := le_trans measureReal_nonneg (le_max_left _ _)
  have hr1 : r ≤ 1 := le_trans (min_le_left _ _) (cdf_le_one μ a)
  have hsub₁ : Ioc l r \ {1} ⊆ S := by
    rintro t ⟨⟨hlt, htr⟩, ht_ne⟩
    have ht0 : 0 < t := lt_of_le_of_lt hl0 hlt
    have ht1 : t < 1 := lt_of_le_of_ne (htr.trans hr1) ht_ne
    refine ⟨Prod.ext ?_ ?_, ht0, ht1⟩
    · apply le_antisymm ((quantile_le_iff μ ht0 ht1).2 (htr.trans (min_le_left _ _)))
      by_contra hlt'
      have hlt_a : μ.quantile t < a := lt_of_not_ge hlt'
      have hle : cdf μ (μ.quantile t) < t :=
        lt_of_le_of_lt ((measureReal_Iio_le_iff_forall_cdf_le μ).1 le_rfl _ hlt_a)
          (lt_of_le_of_lt (le_max_left _ _) hlt)
      exact hle.not_ge (le_cdf_quantile μ ht1)
    · apply le_antisymm ((quantile_le_iff ν ht0 ht1).2 (htr.trans (min_le_right _ _)))
      by_contra hlt'
      have hlt_b : ν.quantile t < b := lt_of_not_ge hlt'
      have hle : cdf ν (ν.quantile t) < t :=
        lt_of_le_of_lt ((measureReal_Iio_le_iff_forall_cdf_le ν).1 le_rfl _ hlt_b)
          (lt_of_le_of_lt (le_max_right _ _) hlt)
      exact hle.not_ge (le_cdf_quantile ν ht1)
  have hsub₂ : S ⊆ Icc l r := by
    rintro t ⟨htab, ht0, ht1⟩
    simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq] at htab
    refine ⟨max_le ?_ ?_, le_min ?_ ?_⟩
    · rw [measureReal_Iio_le_iff_forall_cdf_le]
      intro y hy
      exact le_of_lt ((lt_quantile_iff μ ht0 ht1).1 (hy.trans_eq htab.1.symm))
    · rw [measureReal_Iio_le_iff_forall_cdf_le]
      intro y hy
      exact le_of_lt ((lt_quantile_iff ν ht0 ht1).1 (hy.trans_eq htab.2.symm))
    · exact (quantile_le_iff μ ht0 ht1).1 htab.1.le
    · exact (quantile_le_iff ν ht0 ht1).1 htab.2.le
  have hle₁ : ENNReal.ofReal (r - l) ≤ volume S := by
    rw [← Real.volume_Ioc, ← measure_sdiff_null (@Real.volume_singleton 1)]
    exact measure_mono hsub₁
  have hle₂ : volume S ≤ ENNReal.ofReal (r - l) := by
    rw [← Real.volume_Icc]
    exact measure_mono hsub₂
  exact le_antisymm hle₂ hle₁

/-! ### 2. Quadrant extensionality and chain-support characterization -/

/-- A finite Borel measure `π₁` and any Borel measure `π₂` on `ℝ × ℝ` that assign the same mass to
every closed lower quadrant `Iic a ×ˢ Iic b` are equal. -/
theorem eq_of_forall_Iic_prod_Iic {π₁ π₂ : Measure (ℝ × ℝ)} [IsFiniteMeasure π₁]
    (h : ∀ a b : ℝ, π₁ (Iic a ×ˢ Iic b) = π₂ (Iic a ×ˢ Iic b)) :
    π₁ = π₂ := by
  let C : Set (Set (ℝ × ℝ)) := {s | ∃ a b : ℝ, s = Iic a ×ˢ Iic b}
  have hpi : IsPiSystem C := by
    rintro s₁ ⟨a₁, b₁, rfl⟩ s₂ ⟨a₂, b₂, rfl⟩ -
    refine ⟨min a₁ a₂, min b₁ b₂, ?_⟩
    rw [prod_inter_prod, Iic_inter_Iic, Iic_inter_Iic]
  have hgen : (inferInstance : MeasurableSpace (ℝ × ℝ)) = MeasurableSpace.generateFrom C := by
    have hR : (inferInstance : MeasurableSpace ℝ) =
        MeasurableSpace.generateFrom (range (Iic : ℝ → Set ℝ)) :=
      BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic (α := ℝ))
    have hcs : IsCountablySpanning (range (Iic : ℝ → Set ℝ)) := by
      refine ⟨fun n : ℕ ↦ Iic (n : ℝ), fun n ↦ ⟨n, rfl⟩, ?_⟩
      ext x
      simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
      exact exists_nat_ge x
    have hprod : (inferInstance : MeasurableSpace (ℝ × ℝ)) =
        MeasurableSpace.generateFrom
          (Set.image2 (· ×ˢ ·) (range (Iic : ℝ → Set ℝ)) (range (Iic : ℝ → Set ℝ))) := by
      calc (inferInstance : MeasurableSpace (ℝ × ℝ))
          = (MeasurableSpace.generateFrom (range (Iic : ℝ → Set ℝ))).prod
              (MeasurableSpace.generateFrom (range (Iic : ℝ → Set ℝ))) := by
                rw [← hR]; rfl
        _ = _ := generateFrom_prod_eq hcs hcs
    rw [hprod]
    congr 1
    ext s
    simp [C, Set.mem_image2, eq_comm]
  have huniv : π₁ univ = π₂ univ := by
    have hcov : (⋃ n : ℕ, Iic (n : ℝ) ×ˢ Iic (n : ℝ)) = (univ : Set (ℝ × ℝ)) := by
      ext ⟨x, y⟩
      simp only [mem_iUnion, mem_prod, mem_Iic, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge (max x y)
      exact ⟨n, (le_max_left x y).trans hn, (le_max_right x y).trans hn⟩
    have hmono : Monotone (fun n : ℕ ↦ Iic (n : ℝ) ×ˢ Iic (n : ℝ)) := fun m n hmn ↦
      Set.prod_mono (Iic_subset_Iic.2 (Nat.cast_le.2 hmn)) (Iic_subset_Iic.2 (Nat.cast_le.2 hmn))
    rw [← hcov, hmono.measure_iUnion, hmono.measure_iUnion]
    exact iSup_congr fun n ↦ h n n
  refine ext_of_generate_finite C hgen hpi ?_ huniv
  rintro s ⟨a, b, rfl⟩
  exact h a b

/-- **Chain-supported couplings equal the monotone coupling.** Any coupling `π` of probability
measures `μ` and `ν` on `ℝ` concentrated on an order chain `S ⊆ ℝ × ℝ` (`IsChain (· ≤ ·) S` and
`π Sᶜ = 0`) equals `μ.quantileCoupling ν`. -/
theorem eq_quantileCoupling_of_isChain {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν)
    {S : Set (ℝ × ℝ)} (hchain : IsChain (· ≤ ·) S) (hS : π Sᶜ = 0) :
    π = μ.quantileCoupling ν := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  apply eq_of_forall_Iic_prod_Iic
  intro a b
  rw [quantileCoupling_Iic_prod_Iic]
  by_cases hex : ∃ z ∈ S, z.1 ≤ a ∧ b < z.2
  · obtain ⟨z₀, hz₀S, hz₀a, hz₀b⟩ := hex
    have hsub : univ ×ˢ Iic b ⊆ Iic a ×ˢ Iic b ∪ Sᶜ := by
      rintro z ⟨-, hzb⟩
      by_cases hzS : z ∈ S
      · refine Or.inl ⟨?_, hzb⟩
        by_contra hza
        have hlt_a : a < z.1 := lt_of_not_ge hza
        have hlt_b : z.2 < z₀.2 := hzb.trans_lt hz₀b
        have hne : z₀ ≠ z := fun heq ↦ hlt_b.ne (congrArg Prod.snd heq).symm
        rcases hchain hz₀S hzS hne with ⟨-, hle₂⟩ | ⟨hle₁, -⟩
        · exact hlt_b.not_ge hle₂
        · exact (hz₀a.trans_lt hlt_a).not_ge hle₁
      · exact Or.inr hzS
    have hle₁ : π (Iic a ×ˢ Iic b) ≤ ν (Iic b) := by
      rw [← hπ.measure_univ_prod measurableSet_Iic]
      exact measure_mono (Set.prod_mono (subset_univ _) Subset.rfl)
    have hle₂ : ν (Iic b) ≤ π (Iic a ×ˢ Iic b) := by
      calc ν (Iic b)
          = π (univ ×ˢ Iic b) := (hπ.measure_univ_prod measurableSet_Iic).symm
        _ ≤ π (Iic a ×ˢ Iic b ∪ Sᶜ) := measure_mono hsub
        _ ≤ π (Iic a ×ˢ Iic b) + π Sᶜ := measure_union_le _ _
        _ = π (Iic a ×ˢ Iic b) := by rw [hS, add_zero]
    have hle_μ : ν (Iic b) ≤ μ (Iic a) := by
      calc ν (Iic b)
          = π (Iic a ×ˢ Iic b) := le_antisymm hle₂ hle₁
        _ ≤ π (Iic a ×ˢ univ) := measure_mono (Set.prod_mono Subset.rfl (subset_univ _))
        _ = μ (Iic a) := hπ.measure_prod_univ measurableSet_Iic
    rw [min_eq_right hle_μ]
    exact le_antisymm hle₁ hle₂
  · push Not at hex
    have hsub : Iic a ×ˢ univ ⊆ Iic a ×ˢ Iic b ∪ Sᶜ := by
      rintro z ⟨hza, -⟩
      by_cases hzS : z ∈ S
      · exact Or.inl ⟨hza, hex z hzS hza⟩
      · exact Or.inr hzS
    have hle₁ : π (Iic a ×ˢ Iic b) ≤ μ (Iic a) := by
      rw [← hπ.measure_prod_univ measurableSet_Iic]
      exact measure_mono (Set.prod_mono Subset.rfl (subset_univ _))
    have hle₂ : μ (Iic a) ≤ π (Iic a ×ˢ Iic b) := by
      calc μ (Iic a)
          = π (Iic a ×ˢ univ) := (hπ.measure_prod_univ measurableSet_Iic).symm
        _ ≤ π (Iic a ×ˢ Iic b ∪ Sᶜ) := measure_mono hsub
        _ ≤ π (Iic a ×ˢ Iic b) + π Sᶜ := measure_union_le _ _
        _ = π (Iic a ×ˢ Iic b) := by rw [hS, add_zero]
    have hle_ν : μ (Iic a) ≤ ν (Iic b) := by
      calc μ (Iic a)
          = π (Iic a ×ˢ Iic b) := le_antisymm hle₂ hle₁
        _ ≤ π (univ ×ˢ Iic b) := measure_mono (Set.prod_mono (subset_univ _) Subset.rfl)
        _ = ν (Iic b) := hπ.measure_univ_prod measurableSet_Iic
    rw [min_eq_left hle_ν]
    exact le_antisymm hle₁ hle₂

/-! ### 3. Uniqueness for strictly convex displacement costs -/

private lemma strict_four_point_of_strictConvexOn {h : ℝ → ℝ} (hh : StrictConvexOn ℝ univ h)
    {u₁ u₂ v₁ v₂ : ℝ} (hu : u₁ < u₂) (hv : v₂ < v₁) :
    h (u₁ - v₂) + h (u₂ - v₁) < h (u₁ - v₁) + h (u₂ - v₂) := by
  set x₀ := u₁ - v₁
  set x₃ := u₂ - v₂
  set x₁ := u₁ - v₂
  set x₂ := u₂ - v₁
  have hx₀₁ : x₀ < x₁ := by dsimp [x₀, x₁]; linarith
  have hx₁₃ : x₁ < x₃ := by dsimp [x₁, x₃]; linarith
  have hx₀₃ : x₀ < x₃ := hx₀₁.trans hx₁₃
  have hsum : x₁ + x₂ = x₀ + x₃ := by dsimp [x₀, x₁, x₂, x₃]; ring
  set lam := (x₃ - x₁) / (x₃ - x₀)
  have hden : 0 < x₃ - x₀ := sub_pos.2 hx₀₃
  have hlam₀ : 0 < lam := div_pos (sub_pos.2 hx₁₃) hden
  have hlam₁ : 0 < 1 - lam := by
    have hnum : 1 - lam = (x₁ - x₀) / (x₃ - x₀) := by
      dsimp [lam]; field_simp; ring
    rw [hnum]
    exact div_pos (sub_pos.2 hx₀₁) hden
  have hcomb₁ : lam • x₀ + (1 - lam) • x₃ = x₁ := by
    simp only [smul_eq_mul, lam]
    field_simp
    ring
  have hcomb₂ : (1 - lam) • x₀ + lam • x₃ = x₂ := by
    simp only [smul_eq_mul] at hcomb₁ ⊢
    linarith
  have hin₁ := hh.2 (mem_univ x₀) (mem_univ x₃) hx₀₃.ne hlam₀ hlam₁ (by ring)
  have hin₂ := hh.2 (mem_univ x₀) (mem_univ x₃) hx₀₃.ne hlam₁ hlam₀ (by ring)
  rw [hcomb₁] at hin₁
  rw [hcomb₂] at hin₂
  simp only [smul_eq_mul] at hin₁ hin₂
  linarith

/-- **Villani's one-dimensional uniqueness theorem for strictly convex displacement costs.** Let
`h : ℝ → ℝ` be continuous, nonnegative, and strictly convex on `ℝ`. For any probability measures
`μ` and `ν` on `ℝ` whose optimal transport cost for `c(x, y) = ENNReal.ofReal (h (x - y))` is
finite, every optimal coupling `π` equals `μ.quantileCoupling ν`. -/
theorem eq_quantileCoupling_of_isOptimalCoupling_strictConvexOn {h : ℝ → ℝ} (hcont : Continuous h)
    (hnonneg : ∀ t, 0 ≤ h t) (hstrict : StrictConvexOn ℝ univ h)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : Measure (ℝ × ℝ)}
    (hopt : TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.1 - z.2))) π μ ν)
    (hfin : TauCeti.transportCost (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.1 - z.2))) μ ν ≠ ∞) :
    π = μ.quantileCoupling ν := by
  have : IsProbabilityMeasure π := hopt.toIsCoupling.isProbabilityMeasure
  have hc_cont : Continuous (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.1 - z.2))) :=
    ENNReal.continuous_ofReal.comp (hcont.comp (continuous_fst.sub continuous_snd))
  have hcm := hopt.isCyclicallyMonotone_support hc_cont hfin
  have hcm_real : TauCeti.IsCyclicallyMonotone (fun z : ℝ × ℝ ↦ h (z.1 - z.2)) π.support :=
    (TauCeti.isCyclicallyMonotone_ofReal_iff (fun z ↦ hnonneg (z.1 - z.2))).1 hcm
  have hchain : IsChain (· ≤ ·) π.support := by
    intro p hp q hq _
    rcases lt_trichotomy p.1 q.1 with h₁ | h₁ | h₁
    · refine Or.inl ⟨h₁.le, ?_⟩
      by_contra h₂
      have hv : q.2 < p.2 := lt_of_not_ge h₂
      have hswap := hcm_real.add_le_add_swap hp hq
      exact (strict_four_point_of_strictConvexOn hstrict h₁ hv).not_ge hswap
    · rcases le_total p.2 q.2 with h₂ | h₂
      · exact Or.inl ⟨h₁.le, h₂⟩
      · exact Or.inr ⟨h₁.symm.le, h₂⟩
    · refine Or.inr ⟨h₁.le, ?_⟩
      by_contra h₂
      have hv : p.2 < q.2 := lt_of_not_ge h₂
      have hswap := hcm_real.add_le_add_swap hq hp
      exact (strict_four_point_of_strictConvexOn hstrict h₁ hv).not_ge hswap
  exact eq_quantileCoupling_of_isChain hopt.toIsCoupling hchain measure_compl_support

private lemma strictConvexOn_abs_rpow {p : ℝ} (hp : 1 < p) :
    StrictConvexOn ℝ univ (fun t : ℝ ↦ |t| ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hsc_pos : StrictConvexOn ℝ (Ici 0) (fun t : ℝ ↦ t ^ p) := strictConvexOn_rpow hp
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : |a * x + b * y| ≤ a * |x| + b * |y| := by
    calc |a * x + b * y|
        ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
  by_cases heq : |x| = |y|
  · have hx_ne : x ≠ 0 := by
      intro hx0
      apply hxy
      rw [hx0, abs_zero, eq_comm, abs_eq_zero] at heq
      exact hx0.trans heq.symm
    have hy_neg : y = -x := by
      rcases abs_eq_abs.1 heq with h | h
      · exact (hxy h).elim
      · linarith
    have hstrict_tri : |a * x + b * y| < a * |x| + b * |y| := by
      subst hy_neg
      have hsub : a * x + b * (-x) = (a - b) * x := by ring
      rw [hsub, abs_mul, abs_neg]
      have hlt_ab : |a - b| < a + b := by
        rw [abs_lt]
        constructor <;> linarith
      calc |a - b| * |x|
          < (a + b) * |x| := mul_lt_mul_of_pos_right hlt_ab (abs_pos.2 hx_ne)
        _ = a * |x| + b * |x| := add_mul a b |x|
    calc |a * x + b * y| ^ p
        < (a * |x| + b * |y|) ^ p := Real.rpow_lt_rpow (abs_nonneg _) hstrict_tri hp0
      _ = (a * |x| + b * |x|) ^ p := by rw [heq]
      _ = |x| ^ p := by rw [← add_mul, hab, one_mul]
      _ = a * |x| ^ p + b * |y| ^ p := by rw [heq, ← add_mul, hab, one_mul]
  · calc |a * x + b * y| ^ p
        ≤ (a * |x| + b * |y|) ^ p := Real.rpow_le_rpow (abs_nonneg _) htri hp0.le
      _ < a * |x| ^ p + b * |y| ^ p := by
          simpa only [smul_eq_mul] using
            hsc_pos.2 (abs_nonneg x) (abs_nonneg y) heq ha hb hab

/-- **Uniqueness of the optimal coupling for `|x - y| ^ p` (`1 < p < ∞`) on `ℝ`.** When the
optimal transport cost `transportCost (fun z ↦ edist z.1 z.2 ^ p) μ ν` is finite and `1 < p`,
every optimal coupling of probability measures `μ` and `ν` on `ℝ` equals `μ.quantileCoupling ν`. -/
theorem eq_quantileCoupling_of_isOptimalCoupling_edist_rpow {p : ℝ} (hp : 1 < p)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : Measure (ℝ × ℝ)}
    (hopt : TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ p) π μ ν)
    (hfin : TauCeti.transportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ p) μ ν ≠ ∞) :
    π = μ.quantileCoupling ν := by
  have hp0 : 0 ≤ p := (zero_lt_one.trans hp).le
  have hcost_eq : (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ p) =
      fun z : ℝ × ℝ ↦ ENNReal.ofReal (|z.1 - z.2| ^ p) := by
    ext z
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0]
  rw [hcost_eq] at hopt hfin
  have hcont : Continuous (fun t : ℝ ↦ |t| ^ p) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr hp0
  exact eq_quantileCoupling_of_isOptimalCoupling_strictConvexOn hcont
    (fun t ↦ Real.rpow_nonneg (abs_nonneg t) p) (strictConvexOn_abs_rpow hp) hopt hfin

/-- **Existence and uniqueness of the one-dimensional `p`-Wasserstein optimal coupling**
(`1 < p < ∞`). For probability measures `μ, ν` on `ℝ` with finite optimal `p`-power cost,
`μ.quantileCoupling ν` is the unique optimal coupling. -/
theorem existsUnique_isOptimalCoupling_edist_rpow {p : ℝ} (hp : 1 < p)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : TauCeti.transportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ p) μ ν ≠ ∞) :
    ∃! π : Measure (ℝ × ℝ),
      TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ p) π μ ν :=
  ⟨μ.quantileCoupling ν, isOptimalCoupling_quantileCoupling μ ν hp.le,
    fun _ hπ ↦ eq_quantileCoupling_of_isOptimalCoupling_edist_rpow hp hπ hfin⟩

/-! ### 4. Sharpness at exponent `p = 1` -/

/-- **Non-uniqueness at `p = 1` (sharpness of strict convexity `1 < p`).** There exist compactly
supported two-atom probability measures `μ, ν` on `ℝ` and a coupling `π ≠ μ.quantileCoupling ν`
that is nevertheless optimal for the exponent-one cost `edist z.1 z.2`. -/
theorem exists_ne_quantileCoupling_isOptimalCoupling_edist_one :
    ∃ (μ ν : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
      (π : Measure (ℝ × ℝ)),
      TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (1 : ℝ)) π μ ν ∧
        TauCeti.transportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (1 : ℝ)) μ ν ≠ ∞ ∧
        π ≠ μ.quantileCoupling ν := by
  let μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • dirac 0 + (2⁻¹ : ℝ≥0∞) • dirac 1
  let ν : Measure ℝ := (2⁻¹ : ℝ≥0∞) • dirac 2 + (2⁻¹ : ℝ≥0∞) • dirac 3
  let π_anti : Measure (ℝ × ℝ) :=
    (2⁻¹ : ℝ≥0∞) • dirac (0, 3) + (2⁻¹ : ℝ≥0∞) • dirac (1, 2)
  let π_mono : Measure (ℝ × ℝ) :=
    (2⁻¹ : ℝ≥0∞) • dirac (0, 2) + (2⁻¹ : ℝ≥0∞) • dirac (1, 3)
  have hhalf : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := ENNReal.inv_two_add_inv_two
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, hhalf]⟩
  have hν : IsProbabilityMeasure ν := ⟨by simp [ν, hhalf]⟩
  have hcoup_anti : TauCeti.IsCoupling π_anti μ ν := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_add _ _ measurable_fst,
        Measure.map_smul _ measurable_fst.aemeasurable,
        Measure.map_smul _ measurable_fst.aemeasurable,
        Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst]
    · rw [Measure.snd, Measure.map_add _ _ measurable_snd,
        Measure.map_smul _ measurable_snd.aemeasurable,
        Measure.map_smul _ measurable_snd.aemeasurable,
        Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd]
      exact add_comm _ _
  have hcoup_mono : TauCeti.IsCoupling π_mono μ ν := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_add _ _ measurable_fst,
        Measure.map_smul _ measurable_fst.aemeasurable,
        Measure.map_smul _ measurable_fst.aemeasurable,
        Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst]
    · rw [Measure.snd, Measure.map_add _ _ measurable_snd,
        Measure.map_smul _ measurable_snd.aemeasurable,
        Measure.map_smul _ measurable_snd.aemeasurable,
        Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd]
  have hchain_mono : IsChain (· ≤ ·) ({((0 : ℝ), (2 : ℝ)), (1, 3)} : Set (ℝ × ℝ)) := by
    intro a ha b hb _
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      [exact Or.inl ⟨le_rfl, le_rfl⟩;
       exact Or.inl ⟨by norm_num, by norm_num⟩;
       exact Or.inr ⟨by norm_num, by norm_num⟩;
       exact Or.inl ⟨le_rfl, le_rfl⟩]
  have hnull_mono : π_mono ({((0 : ℝ), (2 : ℝ)), (1, 3)} : Set (ℝ × ℝ))ᶜ = 0 := by
    simp [π_mono]
  have hq_eq : π_mono = μ.quantileCoupling ν :=
    eq_quantileCoupling_of_isChain hcoup_mono hchain_mono hnull_mono
  have hcost_anti : ∫⁻ z, edist z.1 z.2 ^ (1 : ℝ) ∂π_anti = 2 := by
    simp only [π_anti, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      ENNReal.rpow_one, edist_dist, Real.dist_eq]
    norm_num
    calc (2⁻¹ : ℝ≥0∞) * 3 + 2⁻¹ = 2⁻¹ * 3 + 2⁻¹ * 1 := by rw [mul_one]
      _ = 2⁻¹ * (3 + 1) := (mul_add _ _ _).symm
      _ = 2⁻¹ * (2 * 2) := by norm_num
      _ = (2⁻¹ * 2) * 2 := (mul_assoc _ _ _).symm
      _ = 1 * 2 := by rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
      _ = 2 := one_mul 2
  have hcost_mono : ∫⁻ z, edist z.1 z.2 ^ (1 : ℝ) ∂π_mono = 2 := by
    simp only [π_mono, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      ENNReal.rpow_one, edist_dist, Real.dist_eq]
    norm_num
    calc (2⁻¹ : ℝ≥0∞) * 2 + 2⁻¹ * 2 = (2⁻¹ + 2⁻¹) * 2 := (add_mul _ _ _).symm
      _ = 1 * 2 := by rw [hhalf]
      _ = 2 := one_mul 2
  have hopt_q := isOptimalCoupling_quantileCoupling μ ν le_rfl
  have htc : TauCeti.transportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (1 : ℝ)) μ ν = 2 := by
    rw [← hopt_q.lintegral_eq, ← hq_eq, hcost_mono]
  have hopt_anti : TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (1 : ℝ))
      π_anti μ ν :=
    TauCeti.isOptimalCoupling_iff.2 ⟨hcoup_anti, fun σ hσ ↦ by
      rw [hcost_anti, ← htc]
      exact TauCeti.transportCost_le_lintegral hσ _⟩
  have hne : π_anti ≠ μ.quantileCoupling ν := by
    rw [← hq_eq]
    intro heq
    have hval := congrArg (fun m : Measure (ℝ × ℝ) ↦ m {(0, 2)}) heq
    simp [π_anti, π_mono] at hval
    exact (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top) hval.symm
  exact ⟨μ, ν, hμ, hν, π_anti, hopt_anti, by rw [htc]; exact ENNReal.ofNat_ne_top, hne⟩

end MeasureTheory.Measure
