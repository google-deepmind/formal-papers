module

public import PaperLib.Geometry.ComplexGeometricAnalysis.TangentCone
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricTree
public import PaperLib.Topology.Coarse.AssouadNagataDimension
public import PaperLib.Topology.MetricSpace.SeparatedSet

import PaperLib.Topology.Coarse.Invariance

/-!
# Geodesic Coarse Maps, Compact Packing Bounds, and Metric Scaling Permanence

This module develops four metric-coarse bridges for geodesic and proper metric spaces:
1. **Monotone control-function characterizations**: exact characterizations of metric bornologous
   maps (`CoarseSpace.isBornologous_ofPseudoMetricSpace_iff_exists_monotoneOn`) and coarse
   embeddings (`CoarseSpace.isCoarseEmbedding_ofPseudoMetricSpace_iff_exists_monotoneOn`) via
   control functions on `[0, ∞)` that are monotone on `Set.Ici 0`, preserve `Set.Ici 0`, and tend
   to `Filter.atTop`, together with unit-threshold extraction
   (`CoarseSpace.IsCoarseEmbedding.exists_nat_dist_ge_one`) and a negative antitone witness
   (`CoarseSpace.not_exists_antitoneOn_tendsto_atTop`).
2. **Geodesic metric spaces and Dranishnikov's theorem**: isometric-interval characterization of
   geodesic metric spaces (`TauCeti.isGeodesicSpace_iff_exists_isometry_Icc`), positive-offset
   characterization (`Metric.isAsymptoticallyLipschitz_iff_pos_pos`), Dranishnikov's theorem
   showing every bornologous map out of a geodesic space is asymptotically Lipschitz
   (`CoarseSpace.IsBornologous.isAsymptoticallyLipschitz_of_isGeodesicSpace`), positive witnesses
   on `ℝ` (`Metric.isAsymptoticallyLipschitz_of_isBornologous_real`,
   `Metric.isAsymptoticallyLipschitz_floor_real`), and a sharpness counterexample on
   `{2 ^ n | n : ℕ}` showing that geodesic connectedness cannot be dropped.
3. **Compact / proper separated packing bounds and `D`-discrete covers**: uniform finite packing
   bounds for `δ`-separated subsets of compact sets
   (`IsCompact.exists_nat_ncard_le_of_isSeparatedBy`) and balls in proper pseudometric spaces
   (`ProperSpace.exists_nat_ncard_le_of_isSeparatedBy_closedBall`,
   `ProperSpace.exists_nat_ncard_le_of_isSeparatedBy_ball`), together with the non-strict
   `D`-discrete coloring characterization of asymptotic dimension
   (`CoarseSpace.hasAsymptoticDimLE_ofPseudoMetricSpace_iff_dDiscrete`).
4. **Metric scaling permanence (`Metric.WithScaledDist`)**: preservation of
   `TauCeti.IsGeodesicSpace`, `Metric.IsGromovHyperbolicWith` / `Metric.IsGromovHyperbolic`,
   `Metric.IsRealTree`, coarse equivalence (`Metric.isCoarseEquiv_toWithScaledDist`), and Gromov
   asymptotic dimension (`Metric.hasAsymptoticDimLE_withScaledDist_iff`,
   `Metric.asymptoticDim_withScaledDist`).

## Main declarations

- `CoarseSpace.isBornologous_ofPseudoMetricSpace_iff_exists_monotoneOn`,
  `CoarseSpace.isCoarseEmbedding_ofPseudoMetricSpace_iff_exists_monotoneOn`,
  `CoarseSpace.IsCoarseEmbedding.exists_nat_dist_ge_one`,
  `CoarseSpace.not_exists_antitoneOn_tendsto_atTop`.
- `TauCeti.isGeodesicSpace_iff_exists_isometry_Icc`, `Metric.isAsymptoticallyLipschitz_iff_pos_pos`,
  `CoarseSpace.IsBornologous.isAsymptoticallyLipschitz_of_isGeodesicSpace`,
  `Metric.isAsymptoticallyLipschitz_of_isBornologous_real`,
  `Metric.isAsymptoticallyLipschitz_floor_real`,
  `Metric.isBornologous_sq_dyadicPow`, `Metric.not_isAsymptoticallyLipschitz_sq_dyadicPow`,
  `Metric.not_isGeodesicSpace_dyadicPow`,
  `Metric.exists_isBornologous_not_isAsymptoticallyLipschitz`.
- `IsCompact.exists_nat_ncard_le_of_isSeparatedBy`,
  `ProperSpace.exists_nat_ncard_le_of_isSeparatedBy_closedBall`,
  `ProperSpace.exists_nat_ncard_le_of_isSeparatedBy_ball`,
  `CoarseSpace.hasAsymptoticDimLE_ofPseudoMetricSpace_iff_dDiscrete`,
  `Metric.not_exists_nat_ncard_le_of_isSeparatedBy_closedBall_bcf`.
- `Metric.instIsGeodesicSpaceWithScaledDist`, `Metric.IsGromovHyperbolicWith.withScaledDist`,
  `Metric.instIsGromovHyperbolicWithScaledDist`, `Metric.instIsRealTreeWithScaledDist`,
  `Metric.isCoarseEquiv_toWithScaledDist`, `Metric.hasAsymptoticDimLE_withScaledDist_iff`,
  `Metric.asymptoticDim_withScaledDist`, `Metric.asymptoticDim_withScaledDist_real`.

## References

* Mykhailo Zarichnyi, *There is no universal proper metric spaces for asymptotic dimension 1*,
  arXiv:2211.10761 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped BoundedContinuousFunction

/-! ### 1. Monotone Control-Function Characterizations of Metric Coarse Morphisms -/

namespace CoarseSpace

section MonotoneControl

private def monotoneControlSeq (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => s 0
  | n + 1 => max (monotoneControlSeq s n + 1) (s (n + 1))

private lemma monotoneControlSeq_mono (s : ℕ → ℝ) : Monotone (monotoneControlSeq s) :=
  monotone_nat_of_le_succ fun n ↦ by
    simp only [monotoneControlSeq]
    linarith [le_max_left (monotoneControlSeq s n + 1) (s (n + 1))]

private lemma le_monotoneControlSeq (s : ℕ → ℝ) : ∀ n : ℕ, s n ≤ monotoneControlSeq s n
  | 0 => le_rfl
  | _ + 1 => le_max_right _ _

private lemma natCast_le_monotoneControlSeq {s : ℕ → ℝ} (hs₀ : 0 ≤ s 0) :
    ∀ n : ℕ, (n : ℝ) ≤ monotoneControlSeq s n
  | 0 => by simpa only [Nat.cast_zero, monotoneControlSeq] using hs₀
  | n + 1 => by
    have ih := natCast_le_monotoneControlSeq hs₀ n
    simp only [Nat.cast_add, Nat.cast_one, monotoneControlSeq]
    linarith [le_max_left (monotoneControlSeq s n + 1) (s (n + 1))]

/-- Monotone control-function characterization of `CoarseSpace.IsBornologous` for metric coarse
structures `CoarseSpace.ofPseudoMetricSpace`: `f : X → Y` is bornologous iff it admits an upper
control function `φ : ℝ → ℝ` that is monotone on `[0, ∞)`, maps `[0, ∞)` into `[0, ∞)`, and
tends to `+∞`. -/
theorem isBornologous_ofPseudoMetricSpace_iff_exists_monotoneOn {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} :
    @IsBornologous X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f ↔
      ∃ φ : ℝ → ℝ, MonotoneOn φ (Set.Ici 0) ∧ Set.MapsTo φ (Set.Ici 0) (Set.Ici 0) ∧
        Tendsto φ atTop atTop ∧ ∀ x y : X, dist (f x) (f y) ≤ φ (dist x y) := by
  refine ⟨fun hf ↦ ?_, fun ⟨φ, hmono, hmaps, _, hbd⟩ ↦ ?_⟩
  · classical
    choose s hs₀ hs using fun n : ℕ ↦
      isBornologous_ofPseudoMetricSpace_iff.mp hf n (Nat.cast_nonneg n)
    let S : ℕ → ℝ := monotoneControlSeq s
    let φ : ℝ → ℝ := fun t ↦ S ⌈t⌉₊
    have hS_mono : Monotone S := monotoneControlSeq_mono s
    have hS_nat : ∀ n : ℕ, (n : ℝ) ≤ S n := natCast_le_monotoneControlSeq (hs₀ 0)
    have hφ_mono : MonotoneOn φ (Set.Ici 0) :=
      (hS_mono.comp Nat.ceil_mono).monotoneOn (Set.Ici 0)
    have hφ_maps : Set.MapsTo φ (Set.Ici 0) (Set.Ici 0) := fun t _ ↦
      (Nat.cast_nonneg ⌈t⌉₊).trans (hS_nat ⌈t⌉₊)
    have hφ_top : Tendsto φ atTop atTop :=
      tendsto_atTop_mono (fun t ↦ (Nat.le_ceil t).trans (hS_nat ⌈t⌉₊)) tendsto_id
    refine ⟨φ, hφ_mono, hφ_maps, hφ_top, fun x y ↦ ?_⟩
    exact (hs ⌈dist x y⌉₊ x y (Nat.le_ceil (dist x y))).trans (le_monotoneControlSeq s ⌈dist x y⌉₊)
  · refine isBornologous_ofPseudoMetricSpace_iff.mpr fun R hR ↦ ⟨φ R, hmaps hR, fun x y hxy ↦ ?_⟩
    exact (hbd x y).trans (hmono dist_nonneg hR hxy)

/-- Monotone two-sided control-function characterization of `CoarseSpace.IsCoarseEmbedding` for
metric coarse structures `CoarseSpace.ofPseudoMetricSpace`: `f : X → Y` is a coarse embedding iff
both upper and lower control functions exist on `[0, ∞)` that are monotone on `[0, ∞)`, map
`[0, ∞)` into `[0, ∞)`, and tend to `+∞`. -/
theorem isCoarseEmbedding_ofPseudoMetricSpace_iff_exists_monotoneOn {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} :
    @IsCoarseEmbedding X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f ↔
      (∃ φ : ℝ → ℝ, MonotoneOn φ (Set.Ici 0) ∧ Set.MapsTo φ (Set.Ici 0) (Set.Ici 0) ∧
        Tendsto φ atTop atTop ∧ ∀ x y : X, dist (f x) (f y) ≤ φ (dist x y)) ∧
      (∃ ψ : ℝ → ℝ, MonotoneOn ψ (Set.Ici 0) ∧ Set.MapsTo ψ (Set.Ici 0) (Set.Ici 0) ∧
        Tendsto ψ atTop atTop ∧ ∀ x y : X, ψ (dist x y) ≤ dist (f x) (f y)) := by
  refine ⟨fun hf ↦ ⟨isBornologous_ofPseudoMetricSpace_iff_exists_monotoneOn.mp
      (@IsCoarseEmbedding.isBornologous X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f hf),
      ?_⟩, fun ⟨⟨φ, hφ_mono, _, _, hφ_bd⟩, ⟨ψ, hψ_mono, _, hψ_top, hψ_bd⟩⟩ ↦ ?_⟩
  · obtain ⟨ρ₁, _, hρ₁_mono, _, hρ₁_top, hbd⟩ := isCoarseEmbedding_ofPseudoMetricSpace_iff.mp hf
    let ψ : ℝ → ℝ := fun t ↦ max (ρ₁ t) 0
    have hψ_mono : Monotone ψ := fun _ _ h ↦ max_le_max (hρ₁_mono h) le_rfl
    refine ⟨ψ, hψ_mono.monotoneOn (Set.Ici 0),
      fun _ _ ↦ le_max_right _ _, tendsto_atTop_mono (fun t ↦ le_max_left _ _) hρ₁_top,
      fun x y ↦ max_le (hbd x y).1 dist_nonneg⟩
  · refine isCoarseEmbedding_ofPseudoMetricSpace_iff.mpr
      ⟨fun t ↦ ψ (max t 0), fun t ↦ φ (max t 0),
        fun _ _ h ↦ hψ_mono (le_max_right _ _) (le_max_right _ _) (max_le_max h le_rfl),
        fun _ _ h ↦ hφ_mono (le_max_right _ _) (le_max_right _ _) (max_le_max h le_rfl), ?_,
        fun x y ↦ ?_⟩
    · refine hψ_top.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
      simp only [max_eq_left ht]
    · simp only [max_eq_left (dist_nonneg : 0 ≤ dist x y)]
      exact ⟨hψ_bd x y, hφ_bd x y⟩

/-- Unit-separation threshold for metric coarse embeddings: if `f : X → Y` is a coarse embedding for
`ofPseudoMetricSpace`, there exists `k : ℕ` with `1 ≤ k` such that `k ≤ dist x y` implies
`1 ≤ dist (f x) (f y)`. -/
theorem IsCoarseEmbedding.exists_nat_dist_ge_one {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y}
    (hf : @IsCoarseEmbedding X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ x y : X, (k : ℝ) ≤ dist x y → 1 ≤ dist (f x) (f y) := by
  have hF : @IsControlled Y (ofPseudoMetricSpace Y) {q : Y × Y | dist q.1 q.2 ≤ 1} :=
    isControlled_ofPseudoMetricSpace_iff.mpr ⟨1, zero_le_one, fun _ hq ↦ hq⟩
  obtain ⟨R, _, hR⟩ := isControlled_ofPseudoMetricSpace_iff.mp
    (@IsCoarseEmbedding.preimage_isControlled X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y)
      f hf _ hF)
  refine ⟨⌈R⌉₊ + 1, Nat.le_add_left 1 ⌈R⌉₊, fun x y hxy ↦ ?_⟩
  by_contra! hlt
  have hle : dist x y ≤ R := hR (x, y) hlt.le
  have hk_gt : R < ((⌈R⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil R]
  linarith

/-- Negative witness: no function `φ : ℝ → ℝ` that is antitone on `Set.Ici 0` can tend to
`Filter.atTop` along `Filter.atTop`. -/
theorem not_exists_antitoneOn_tendsto_atTop :
    ¬ ∃ φ : ℝ → ℝ, AntitoneOn φ (Set.Ici 0) ∧ Tendsto φ atTop atTop := by
  rintro ⟨φ, hanti, htop⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp (tendsto_atTop.mp htop (φ 0 + 1))
  have hle₁ : φ 0 + 1 ≤ φ (max M 0) := hM (max M 0) (le_max_left M 0)
  have hle₂ : φ (max M 0) ≤ φ 0 :=
    hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr (le_max_right M 0)) (le_max_right M 0)
  linarith

end MonotoneControl

end CoarseSpace

/-! ### 2. Geodesic Metric Spaces and Dranishnikov's Theorem -/

namespace TauCeti

/-- A metric space `X` is a geodesic space (`TauCeti.IsGeodesicSpace X`) if and only if every pair
of points `x, y : X` is joined by an isometric embedding `α : Set.Icc (0 : ℝ) (dist x y) → X` with
endpoints `x` and `y`. -/
theorem isGeodesicSpace_iff_exists_isometry_Icc {X : Type*} [MetricSpace X] :
    IsGeodesicSpace X ↔
      ∀ x y : X, ∃ α : Set.Icc (0 : ℝ) (dist x y) → X,
        Isometry α ∧ α ⟨0, le_rfl, dist_nonneg⟩ = x ∧ α ⟨dist x y, dist_nonneg, le_rfl⟩ = y := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ ⟨fun x y ↦ ?_⟩⟩
  · by_cases hxy : dist x y = 0
    · obtain rfl : x = y := dist_eq_zero.mp hxy
      refine ⟨fun _ ↦ x, Isometry.of_dist_eq fun u v ↦ ?_, rfl, rfl⟩
      have hu : u.val = 0 := le_antisymm (u.property.2.trans (dist_self x).le) u.property.1
      have hv : v.val = 0 := le_antisymm (v.property.2.trans (dist_self x).le) v.property.1
      simp [Subtype.dist_eq, hu, hv]
    · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
      obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
      let α : Set.Icc (0 : ℝ) (dist x y) → X := fun t ↦ γ (t.val / dist x y)
      have hmem : ∀ t : Set.Icc (0 : ℝ) (dist x y), t.val / dist x y ∈ Set.Icc (0 : ℝ) 1 := fun t ↦
        ⟨div_nonneg t.property.1 hpos.le, (div_le_one hpos).mpr t.property.2⟩
      refine ⟨α, Isometry.of_dist_eq fun u v ↦ ?_, ?_, ?_⟩
      · rw [Subtype.dist_eq, Real.dist_eq]
        dsimp only [α]
        rw [hγ.dist_eq _ (hmem u) _ (hmem v), ← sub_div, abs_div, abs_of_pos hpos,
          div_mul_cancel₀ _ hpos.ne']
      · simp [α, hγ.source]
      · simp [α, div_self hpos.ne', hγ.target]
  · classical
    obtain ⟨α, hα, h0, h1⟩ := h x y
    let γ : ℝ → X := fun t ↦
      if ht : t ∈ Set.Icc (0 : ℝ) 1 then
        α ⟨t * dist x y, mul_nonneg ht.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg ht.2⟩
      else x
    refine ⟨γ, ?_, ?_, ?_⟩
    · have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
      simp only [γ, h0I, ↓reduceDIte, zero_mul]
      exact h0
    · have h1I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
      simp only [γ, h1I, ↓reduceDIte, one_mul]
      exact h1
    · intro s hs t ht
      simp only [γ, hs, ht, ↓reduceDIte]
      rw [hα.dist_eq, Subtype.dist_eq, Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]

end TauCeti

namespace Metric

/-- Characterization of `Metric.IsAsymptoticallyLipschitz` with strictly positive constants
`0 < c` and `0 < s`. -/
theorem isAsymptoticallyLipschitz_iff_pos_pos {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} :
    IsAsymptoticallyLipschitz f ↔
      ∃ c s : ℝ, 0 < c ∧ 0 < s ∧ ∀ x y : X, dist (f x) (f y) ≤ c * dist x y + s := by
  rw [isAsymptoticallyLipschitz_iff_pos]
  refine ⟨fun ⟨c, b, hc, hb, h⟩ ↦ ⟨c, b + 1, hc, by linarith, fun x y ↦ ?_⟩,
    fun ⟨c, s, hc, hs, h⟩ ↦ ⟨c, s, hc, hs.le, h⟩⟩
  linarith [h x y]

end Metric

namespace CoarseSpace

/-- **Dranishnikov's theorem**: every bornologous map from a geodesic pseudometric space
`[TauCeti.IsGeodesicSpace X]` to a pseudometric space `Y` is asymptotically Lipschitz. -/
theorem IsBornologous.isAsymptoticallyLipschitz_of_isGeodesicSpace {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [TauCeti.IsGeodesicSpace X] {f : X → Y}
    (hf : @IsBornologous X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f) :
    Metric.IsAsymptoticallyLipschitz f := by
  obtain ⟨S, hS₀, hS⟩ := isBornologous_ofPseudoMetricSpace_iff.mp hf 1 zero_le_one
  refine ⟨S, S, hS₀, hS₀, fun x y ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  let N : ℕ := ⌊dist x y⌋₊ + 1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hd_lt : dist x y < (N : ℝ) := by
    simpa only [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (dist x y)
  let t : ℕ → ℝ := fun k ↦ (k : ℝ) / (N : ℝ)
  have ht_mem : ∀ {k : ℕ}, k ≤ N → t k ∈ Set.Icc (0 : ℝ) 1 := fun {k} hk ↦
    ⟨div_nonneg (Nat.cast_nonneg k) hNpos.le, (div_le_one hNpos).mpr (Nat.cast_le.mpr hk)⟩
  have hstep : ∀ {k : ℕ}, k < N → dist (f (γ (t k))) (f (γ (t (k + 1)))) ≤ S := by
    intro k hk
    apply hS
    rw [hγ.dist_eq _ (ht_mem hk.le) _ (ht_mem (Nat.succ_le_of_lt hk))]
    have hsub : |t k - t (k + 1)| = 1 / (N : ℝ) := by
      rw [show t k - t (k + 1) = -(1 / (N : ℝ)) by
        dsimp only [t]; push_cast; ring, abs_neg, abs_of_pos (one_div_pos.mpr hNpos)]
    rw [hsub, one_div_mul_eq_div]
    exact (div_le_one hNpos).mpr hd_lt.le
  have hchain : ∀ m : ℕ, m ≤ N → dist (f (γ 0)) (f (γ (t m))) ≤ (m : ℝ) * S := by
    intro m hm
    induction m with
    | zero => simp [t]
    | succ k ih =>
      have hk : k < N := Nat.lt_of_succ_le hm
      have htri := dist_triangle (f (γ 0)) (f (γ (t k))) (f (γ (t (k + 1))))
      have ih' := ih hk.le
      have hst := hstep hk
      push_cast
      linarith
  have hN_le : (N : ℝ) ≤ dist x y + 1 := by
    dsimp only [N]
    push_cast
    linarith [Nat.floor_le (dist_nonneg : 0 ≤ dist x y)]
  have hmain := hchain N le_rfl
  have htN : t N = 1 := div_self hNpos.ne'
  rw [hγ.source, htN, hγ.target] at hmain
  exact hmain.trans (by nlinarith)

end CoarseSpace

namespace Metric

section DranishnikovWitnesses

/-- Concrete positive witness on `ℝ`: every bornologous map `f : ℝ → Y` is asymptotically
Lipschitz. -/
theorem isAsymptoticallyLipschitz_of_isBornologous_real {Y : Type*} [PseudoMetricSpace Y]
    {f : ℝ → Y}
    (hf : @CoarseSpace.IsBornologous ℝ Y (CoarseSpace.ofPseudoMetricSpace ℝ)
      (CoarseSpace.ofPseudoMetricSpace Y) f) :
    IsAsymptoticallyLipschitz f :=
  hf.isAsymptoticallyLipschitz_of_isGeodesicSpace

/-- Concrete discontinuous positive witness on `ℝ`: `x ↦ (⌊x⌋ : ℝ)` is bornologous and hence
asymptotically Lipschitz. -/
theorem isAsymptoticallyLipschitz_floor_real :
    IsAsymptoticallyLipschitz (fun x : ℝ ↦ (⌊x⌋ : ℝ)) := by
  refine isAsymptoticallyLipschitz_of_isBornologous_real ?_
  have hid : @CoarseSpace.IsBornologous ℝ ℝ (CoarseSpace.ofPseudoMetricSpace ℝ)
      (CoarseSpace.ofPseudoMetricSpace ℝ) id :=
    @CoarseSpace.IsBornologous.id ℝ (CoarseSpace.ofPseudoMetricSpace ℝ)
  exact (@CoarseSpace.IsCoarselyClose.isBornologous_iff ℝ ℝ (CoarseSpace.ofPseudoMetricSpace ℝ)
    (CoarseSpace.ofPseudoMetricSpace ℝ) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) id
    CoarseSpace.isCoarselyClose_intCast_floor_id_real).mpr hid

private lemma sq_dyadicPow_dist_le_of_dist_le {m n : ℕ} {R : ℝ}
    (hmn : |(2 : ℝ) ^ m - (2 : ℝ) ^ n| ≤ R) :
    |((2 : ℝ) ^ m) ^ 2 - ((2 : ℝ) ^ n) ^ 2| ≤ (2 * R) ^ 2 := by
  have hle_of_lt : ∀ {a b : ℕ}, a < b → |(2 : ℝ) ^ b - (2 : ℝ) ^ a| ≤ R →
      |((2 : ℝ) ^ b) ^ 2 - ((2 : ℝ) ^ a) ^ 2| ≤ (2 * R) ^ 2 := by
    intro a b hab hba
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = k + 1 := ⟨b - 1, by omega⟩
    have hak : a ≤ k := Nat.lt_succ_iff.mp hab
    have hpow_le : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hak
    have hpow_succ : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
    have hk_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    have hdiff_nonneg : 0 ≤ (2 : ℝ) ^ (k + 1) - (2 : ℝ) ^ a := by linarith
    have hk_le_R : (2 : ℝ) ^ k ≤ R := by
      rw [abs_of_nonneg hdiff_nonneg] at hba
      linarith
    have hb_le : (2 : ℝ) ^ (k + 1) ≤ 2 * R := by linarith
    have ha_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ a := by positivity
    have hsq_nonneg : 0 ≤ ((2 : ℝ) ^ (k + 1)) ^ 2 - ((2 : ℝ) ^ a) ^ 2 := by nlinarith
    rw [abs_of_nonneg hsq_nonneg]
    nlinarith
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [abs_sub_comm] at hmn ⊢
    exact hle_of_lt hlt hmn
  · simp [sq_nonneg (2 * R)]
  · exact hle_of_lt hgt hmn

/-- Sharpness witness for Dranishnikov's theorem: on the dyadic-power subspace
`{x : ℝ // ∃ n : ℕ, x = (2 : ℝ) ^ n}`, the squaring map `x ↦ (x : ℝ) ^ 2` is bornologous. -/
theorem isBornologous_sq_dyadicPow :
    @CoarseSpace.IsBornologous {x : ℝ // ∃ n : ℕ, x = (2 : ℝ) ^ n} ℝ
      (CoarseSpace.ofPseudoMetricSpace _) (CoarseSpace.ofPseudoMetricSpace ℝ)
      (fun x ↦ (x.val : ℝ) ^ 2) := by
  refine CoarseSpace.isBornologous_ofPseudoMetricSpace_iff.mpr fun R _ ↦
    ⟨(2 * R) ^ 2, sq_nonneg (2 * R), ?_⟩
  rintro ⟨_, m, rfl⟩ ⟨_, n, rfl⟩ hxy
  rw [Subtype.dist_eq, Real.dist_eq] at hxy
  rw [Real.dist_eq]
  exact sq_dyadicPow_dist_le_of_dist_le hxy

/-- Sharpness witness for Dranishnikov's theorem: on `{x : ℝ // ∃ n : ℕ, x = (2 : ℝ) ^ n}`, the
squaring map `x ↦ (x : ℝ) ^ 2` is not asymptotically Lipschitz. -/
theorem not_isAsymptoticallyLipschitz_sq_dyadicPow :
    ¬ IsAsymptoticallyLipschitz (fun x : {x : ℝ // ∃ n : ℕ, x =
        (2 : ℝ) ^ n} ↦ (x.val : ℝ) ^ 2) := by
  rintro ⟨c, b, hc, hb, h⟩
  let x₀ : {x : ℝ // ∃ n : ℕ, x = (2 : ℝ) ^ n} := ⟨(2 : ℝ) ^ 0, 0, rfl⟩
  let n : ℕ := ⌈max (c + b + 2) 0⌉₊
  let xₙ : {x : ℝ // ∃ n : ℕ, x = (2 : ℝ) ^ n} := ⟨(2 : ℝ) ^ n, n, rfl⟩
  have hle := h xₙ x₀
  have ht_ge : c + b + 2 ≤ (2 : ℝ) ^ n := by
    have h1 : c + b + 2 ≤ (n : ℝ) :=
      (le_max_left (c + b + 2) 0).trans (Nat.le_ceil _)
    have h2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    exact h1.trans h2
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hdx : dist xₙ x₀ = (2 : ℝ) ^ n - 1 := by
    rw [Subtype.dist_eq, Real.dist_eq]
    simp only [xₙ, x₀, pow_zero, abs_of_nonneg (sub_nonneg.mpr hpow1)]
  have hdf : dist ((xₙ.val : ℝ) ^ 2) ((x₀.val : ℝ) ^ 2) = ((2 : ℝ) ^ n) ^ 2 - 1 := by
    rw [Real.dist_eq]
    have hsq1 : (1 : ℝ) ≤ ((2 : ℝ) ^ n) ^ 2 := by nlinarith
    simp only [xₙ, x₀, pow_zero, one_pow, abs_of_nonneg (sub_nonneg.mpr hsq1)]
  rw [hdx, hdf] at hle
  nlinarith

/-- Consequently, the dyadic-power subspace `{x : ℝ // ∃ n : ℕ, x = (2 : ℝ) ^ n}` is not a
geodesic metric space. -/
theorem not_isGeodesicSpace_dyadicPow :
    ¬ TauCeti.IsGeodesicSpace {x : ℝ // ∃ n : ℕ, x = (2 : ℝ) ^ n} :=
  fun _ ↦ not_isAsymptoticallyLipschitz_sq_dyadicPow
    isBornologous_sq_dyadicPow.isAsymptoticallyLipschitz_of_isGeodesicSpace

/-- Sharpness of the geodesic hypothesis in Dranishnikov's theorem: there exists a metric space
`X` and a bornologous map `f : X → ℝ` that is not asymptotically Lipschitz. -/
theorem exists_isBornologous_not_isAsymptoticallyLipschitz :
    ∃ (X : Type) (_ : MetricSpace X) (f : X → ℝ),
      @CoarseSpace.IsBornologous X ℝ (CoarseSpace.ofPseudoMetricSpace X)
        (CoarseSpace.ofPseudoMetricSpace ℝ) f ∧
      ¬ IsAsymptoticallyLipschitz f :=
  ⟨{x : ℝ // ∃ n : ℕ, x = (2 : ℝ) ^ n}, inferInstance, fun x ↦ (x.val : ℝ) ^ 2,
    isBornologous_sq_dyadicPow, not_isAsymptoticallyLipschitz_sq_dyadicPow⟩

end DranishnikovWitnesses

end Metric

/-! ### 3. Compact / Proper Separated Packing Bounds and `D`-Discrete Cover Equivalence -/

namespace Metric

section CompactPacking

/-- **Compact separated packing bound**: every compact subset `K` of a pseudometric space admits
for each `δ > 0` a uniform finite upper bound `N : ℕ` on the cardinality `A.ncard` of every
`δ`-separated subset `A ⊆ K` (which is also automatically finite). -/
theorem _root_.IsCompact.exists_nat_ncard_le_of_isSeparatedBy {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ A : Set X, A ⊆ K → IsSeparatedBy δ A → A.Finite ∧ A.ncard ≤ N := by
  classical
  obtain ⟨T, hT, hTcov⟩ := totallyBounded_iff.mp hK.totallyBounded (δ / 2) (half_pos hδ)
  let _ : Finite T := hT.to_subtype
  refine ⟨T.ncard, fun A hAK hsep ↦ ?_⟩
  have hex : ∀ a : A, ∃ t : T, a.val ∈ ball (t : X) (δ / 2) := fun a ↦ by
    rcases mem_iUnion₂.mp (hTcov (hAK a.property)) with ⟨t, htT, hat⟩
    exact ⟨⟨t, htT⟩, hat⟩
  let φ : A → T := fun a ↦ Classical.choose (hex a)
  have hφ_mem : ∀ a : A, a.val ∈ ball (φ a : X) (δ / 2) := fun a ↦ Classical.choose_spec (hex a)
  have hφ_inj : Function.Injective φ := fun a₁ a₂ heq ↦ by
    by_contra hne
    have h1 : dist a₁.val (φ a₁ : X) < δ / 2 := mem_ball.mp (hφ_mem a₁)
    have h2 : dist a₂.val (φ a₁ : X) < δ / 2 := heq ▸ mem_ball.mp (hφ_mem a₂)
    have htri : dist a₁.val a₂.val ≤ dist a₁.val (φ a₁ : X) + dist (φ a₁ : X) a₂.val :=
      dist_triangle a₁.val (φ a₁ : X) a₂.val
    rw [dist_comm (φ a₁ : X) a₂.val] at htri
    have hsep' : δ ≤ dist a₁.val a₂.val :=
        hsep a₁.property a₂.property (fun h ↦ hne (Subtype.ext h))
    linarith
  have hA_fin : A.Finite := @Set.finite_coe_iff X A |>.mp (Finite.of_injective φ hφ_inj)
  have hA_card : A.ncard ≤ T.ncard := by
    rw [Set.ncard_def, Set.ncard_def]
    exact Nat.card_le_card_of_injective φ hφ_inj
  exact ⟨hA_fin, hA_card⟩

/-- **Proper closed-ball packing bound**: in a proper pseudometric space `ProperSpace X`, every
closed ball `Metric.closedBall x R` admits a uniform finite cardinality bound for `δ`-separated
subsets (`δ > 0`). -/
theorem _root_.ProperSpace.exists_nat_ncard_le_of_isSeparatedBy_closedBall {X : Type*}
    [PseudoMetricSpace X] [ProperSpace X] (x : X) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ A : Set X, A ⊆ closedBall x R → IsSeparatedBy δ A → A.Finite ∧ A.ncard ≤ N :=
  (isCompact_closedBall x R).exists_nat_ncard_le_of_isSeparatedBy hδ

/-- **Proper open-ball packing bound**: in a proper pseudometric space `ProperSpace X`, every
open ball `Metric.ball x R` admits a uniform finite cardinality bound for `δ`-separated subsets
(`δ > 0`). -/
theorem _root_.ProperSpace.exists_nat_ncard_le_of_isSeparatedBy_ball {X : Type*}
    [PseudoMetricSpace X] [ProperSpace X] (x : X) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ A : Set X, A ⊆ ball x R → IsSeparatedBy δ A → A.Finite ∧ A.ncard ≤ N := by
  obtain ⟨N, hN⟩ := ProperSpace.exists_nat_ncard_le_of_isSeparatedBy_closedBall x R hδ
  exact ⟨N, fun A hA hsep ↦ hN A (hA.trans ball_subset_closedBall) hsep⟩

/-- Sharpness witness for proper/compact packing bounds: in `ℕ →ᵇ ℝ` (`ℓ^∞(ℕ)`), no finite
bound limits the cardinality of `1`-separated subsets of `closedBall 0 1`. -/
theorem not_exists_nat_ncard_le_of_isSeparatedBy_closedBall_bcf :
    ¬ ∃ N : ℕ, ∀ A : Set (ℕ →ᵇ ℝ), A ⊆ closedBall (0 : ℕ →ᵇ ℝ) 1 → IsSeparatedBy 1 A →
      A.Finite ∧ A.ncard ≤ N := by
  rintro ⟨N, hN⟩
  let e : ℕ → (ℕ →ᵇ ℝ) := fun n ↦
    BoundedContinuousFunction.mkOfDiscrete (fun k ↦ if k = n then (1 : ℝ) else 0) 1 fun a b ↦ by
      by_cases ha : a = n <;> by_cases hb : b = n <;> simp [ha, hb]
  have he_apply : ∀ n k : ℕ, e n k = if k = n then (1 : ℝ) else 0 := fun _ _ ↦ rfl
  have he_mem : ∀ n : ℕ, e n ∈ closedBall (0 : ℕ →ᵇ ℝ) 1 := fun n ↦ by
    rw [mem_closedBall, BoundedContinuousFunction.dist_le zero_le_one]
    intro k
    rw [he_apply]
    change dist (if k = n then (1 : ℝ) else 0) 0 ≤ 1
    by_cases hk : k = n <;> simp [hk]
  have he_dist : ∀ {m n : ℕ}, m ≠ n → (1 : ℝ) ≤ dist (e m) (e n) := fun {m n} hmn ↦ by
    have h_eval := BoundedContinuousFunction.dist_coe_le_dist (f := e m) (g := e n) m
    simpa [he_apply, hmn] using h_eval
  have he_inj : Function.Injective e := fun m n hmn ↦ by
    by_contra hne
    have h1 := he_dist hne
    rw [hmn, dist_self] at h1
    linarith
  let A : Set (ℕ →ᵇ ℝ) := Set.range e
  have hA_sub : A ⊆ closedBall (0 : ℕ →ᵇ ℝ) 1 := by rintro _ ⟨n, rfl⟩; exact he_mem n
  have hA_sep : IsSeparatedBy 1 A := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    exact he_dist (fun h ↦ hne (congrArg e h))
  exact infinite_range_of_injective he_inj (hN A hA_sub hA_sep).1

end CompactPacking

end Metric

namespace CoarseSpace

/-- **`D`-discrete coloring characterization of asymptotic dimension**: on any pseudometric space
`X`, `@HasAsymptoticDimLE n X (ofPseudoMetricSpace X)` holds if and only if for every `D > 0`
there exists a covering family `𝒰 : Fin (n + 1) → Set (Set X)` of uniformly `M`-bounded (`M > 0`),
pairwise `D`-separated color classes. -/
theorem hasAsymptoticDimLE_ofPseudoMetricSpace_iff_dDiscrete {n : ℕ} {X : Type*}
    [PseudoMetricSpace X] :
    @HasAsymptoticDimLE n X (ofPseudoMetricSpace X) ↔
      ∀ D : ℝ, 0 < D → ∃ 𝒰 : Fin (n + 1) → Set (Set X),
        (∃ M : ℝ, 0 < M ∧ ∀ i, Metric.IsBoundedCover M (𝒰 i)) ∧
        (∀ i, (𝒰 i).Pairwise fun A B ↦ ∀ a ∈ A, ∀ b ∈ B, D ≤ dist a b) ∧
        Metric.IsCoverFamily (⋃ i, 𝒰 i) := by
  rw [hasAsymptoticDimLE_ofPseudoMetricSpace_iff_coloring]
  refine ⟨fun h D hD ↦ ?_, fun h r hr ↦ ?_⟩
  · obtain ⟨M, hM₀, 𝒰, hBdd, hDisj, hCov⟩ := h D hD
    exact ⟨𝒰, ⟨M + 1, by linarith, fun i ↦ (hBdd i).mono_bound (by linarith)⟩,
      fun i U hU V hV hne a ha b hb ↦ (hDisj i hU hV hne a ha b hb).le, hCov⟩
  · obtain ⟨𝒰, ⟨M, hM, hBdd⟩, hDisc, hCov⟩ := h (r + 1) (by linarith)
    exact ⟨M, hM.le, 𝒰, hBdd,
      fun i U hU V hV hne a ha b hb ↦ by linarith [hDisc i hU hV hne a ha b hb], hCov⟩

end CoarseSpace

/-! ### 4. Metric Scaling Permanence (`Metric.WithScaledDist`) -/

namespace Metric

section WithScaledDistPermanence

/-- Rescaling a geodesic pseudometric space by `s > 0` preserves `TauCeti.IsGeodesicSpace`. -/
instance instIsGeodesicSpaceWithScaledDist {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] (s : ℝ) [Fact (0 < s)] :
    TauCeti.IsGeodesicSpace (WithScaledDist s X) where
  exists_isGeodesicSegment x y := by
    obtain ⟨γ, hγ⟩ :=
      TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (ofWithScaledDist x) (ofWithScaledDist y)
    refine ⟨fun t ↦ toWithScaledDist (γ t), ?_, ?_, ?_⟩
    · simp [hγ.source]
    · simp [hγ.target]
    · intro u hu v hv
      simp only [dist_withScaledDist, ofWithScaledDist_toWithScaledDist, hγ.dist_eq u hu v hv]
      ring

/-- Rescaling a `δ`-hyperbolic pseudometric space by `s > 0` yields an `(s * δ)`-hyperbolic
space. -/
theorem IsGromovHyperbolicWith.withScaledDist {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    (h : IsGromovHyperbolicWith δ X) (s : ℝ) [Fact (0 < s)] :
    IsGromovHyperbolicWith (s * δ) (WithScaledDist s X) := by
  have hs : 0 < s := Fact.out
  obtain ⟨hδ, hfp⟩ := isGromovHyperbolicWith_iff_four_point.mp h
  refine isGromovHyperbolicWith_iff_four_point.mpr ⟨mul_nonneg hs.le hδ, fun x y z w ↦ ?_⟩
  have hmul := mul_le_mul_of_nonneg_left
    (hfp (ofWithScaledDist x) (ofWithScaledDist y) (ofWithScaledDist z) (ofWithScaledDist w))
    hs.le
  simp only [dist_withScaledDist]
  rw [mul_add, mul_add, mul_max_of_nonneg _ _ hs.le, mul_add, mul_add] at hmul
  linarith

/-- Rescaling a Gromov hyperbolic pseudometric space by `s > 0` preserves
`Metric.IsGromovHyperbolic`. -/
instance instIsGromovHyperbolicWithScaledDist {X : Type*} [PseudoMetricSpace X]
    [IsGromovHyperbolic X] (s : ℝ) [Fact (0 < s)] :
    IsGromovHyperbolic (WithScaledDist s X) :=
  let ⟨_, hδ⟩ := (isGromovHyperbolic_iff X).mp ‹IsGromovHyperbolic X›
  (hδ.withScaledDist s).isGromovHyperbolic

/-- Rescaling a metric tree by `s > 0` preserves `Metric.IsRealTree`. -/
instance instIsRealTreeWithScaledDist {X : Type*} [MetricSpace X] [IsRealTree X] (s : ℝ)
    [Fact (0 < s)] : IsRealTree (WithScaledDist s X) where
  toIsGeodesicSpace := instIsGeodesicSpaceWithScaledDist s
  isGromovHyperbolicWith_zero := by
    simpa only [mul_zero] using (IsRealTree.isGromovHyperbolicWith_zero (T := X)).withScaledDist s

/-- For `s > 0`, the canonical rescaling map `Metric.toWithScaledDist : X → WithScaledDist s X` is
a coarse equivalence for `CoarseSpace.ofPseudoMetricSpace`. -/
theorem isCoarseEquiv_toWithScaledDist (s : ℝ) (X : Type*) [Fact (0 < s)] [PseudoMetricSpace X] :
    @CoarseSpace.IsCoarseEquiv X (WithScaledDist s X)
      (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.ofPseudoMetricSpace (WithScaledDist s X))
      (toWithScaledDist (s := s) (X := X)) := by
  have hs : 0 < s := Fact.out
  refine ⟨CoarseSpace.isBornologous_ofPseudoMetricSpace_iff.mpr fun R hR ↦
      ⟨s * R, mul_nonneg hs.le hR, fun x y hxy ↦ ?_⟩,
    ofWithScaledDist, CoarseSpace.isBornologous_ofPseudoMetricSpace_iff.mpr fun R hR ↦
      ⟨s⁻¹ * R, mul_nonneg (inv_nonneg.mpr hs.le) hR, fun x y hxy ↦ ?_⟩,
    @CoarseSpace.IsCoarselyClose.refl X X (CoarseSpace.ofPseudoMetricSpace X) id,
    @CoarseSpace.IsCoarselyClose.refl (WithScaledDist s X) (WithScaledDist s X)
      (CoarseSpace.ofPseudoMetricSpace (WithScaledDist s X)) id⟩
  · rw [dist_toWithScaledDist]
    exact mul_le_mul_of_nonneg_left hxy hs.le
  · rw [dist_withScaledDist] at hxy
    have hmul := mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hs.le)
    rwa [inv_mul_cancel_left₀ hs.ne'] at hmul

/-- Rescaling by `s > 0` preserves and reflects `CoarseSpace.HasAsymptoticDimLE n`. -/
theorem hasAsymptoticDimLE_withScaledDist_iff {n : ℕ} (s : ℝ) (X : Type*) [Fact (0 < s)]
    [PseudoMetricSpace X] :
    @CoarseSpace.HasAsymptoticDimLE n (WithScaledDist s X)
      (CoarseSpace.ofPseudoMetricSpace (WithScaledDist s X)) ↔
      @CoarseSpace.HasAsymptoticDimLE n X (CoarseSpace.ofPseudoMetricSpace X) :=
  (@CoarseSpace.IsCoarseEquiv.hasAsymptoticDimLE_iff X (WithScaledDist s X)
    (CoarseSpace.ofPseudoMetricSpace X) (CoarseSpace.ofPseudoMetricSpace (WithScaledDist s X))
    (toWithScaledDist (s := s) (X := X)) (isCoarseEquiv_toWithScaledDist s X) n).symm

/-- Rescaling by `s > 0` preserves `CoarseSpace.asymptoticDim`. -/
@[simp]
theorem asymptoticDim_withScaledDist (s : ℝ) (X : Type*) [Fact (0 < s)] [PseudoMetricSpace X] :
    @CoarseSpace.asymptoticDim (WithScaledDist s X)
      (CoarseSpace.ofPseudoMetricSpace (WithScaledDist s X)) =
      @CoarseSpace.asymptoticDim X (CoarseSpace.ofPseudoMetricSpace X) :=
  (@CoarseSpace.IsCoarseEquiv.asymptoticDim_eq X (WithScaledDist s X)
    (CoarseSpace.ofPseudoMetricSpace X) (CoarseSpace.ofPseudoMetricSpace (WithScaledDist s X))
    (toWithScaledDist (s := s) (X := X)) (isCoarseEquiv_toWithScaledDist s X)).symm

/-- Concrete `[Nontrivial]` scaling witness on `ℝ`: rescaling `ℝ` by any `s > 0` yields a geodesic
metric tree of asymptotic dimension `1`. -/
theorem asymptoticDim_withScaledDist_real (s : ℝ) [Fact (0 < s)] :
    TauCeti.IsGeodesicSpace (WithScaledDist s ℝ) ∧ IsRealTree (WithScaledDist s ℝ) ∧
      @CoarseSpace.asymptoticDim (WithScaledDist s ℝ)
        (CoarseSpace.ofPseudoMetricSpace (WithScaledDist s ℝ)) = 1 :=
  ⟨inferInstance, inferInstance,
    (asymptoticDim_withScaledDist s ℝ).trans CoarseSpace.asymptoticDim_ofPseudoMetricSpace_real⟩

end WithScaledDistPermanence

end Metric
