module

public import PaperLib.Topology.MetricSpace.TameMetric.HilbertCube
public import PaperLib.Topology.MetricSpace.TameMetric.Spanning
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Tame Covering Growth and the Covering-Growth Exponent

This module formalizes tame covering growth (`PaperLib.Metric.HasTameCoveringGrowth`) and the
covering-growth exponent $\beta(X, \rho) \in [0, \infty]$ (`PaperLib.Metric.coveringGrowthExponent`)
for pseudometric spaces, establishes the basic properties of $\beta(X, \rho)$ (including the
characterization $\beta(X, \rho) = 0$ if and only if $(X, \rho)$ has tame growth of covering
numbers and monotonicity under pointwise distance domination), proves that every Hilbert-cube
induced metric on a compact nonempty space has tame covering growth, derives the dominated
tame-metric minorant lemma for compact metrizable spaces, and constructs compatible metrics on the
Cantor cube $\mathbb{N} \to \mathrm{Bool}$ realizing every prescribed positive covering-growth
exponent $b > 0$.

## Main definitions

- `PaperLib.Metric.HasTameCoveringGrowth`: tame covering growth predicate for pseudometric spaces.
- `PaperLib.Metric.coveringGrowthExponent`: covering-growth exponent
  $\beta(X, \rho) \in [0, \infty]$.
- `PaperLib.Metric.firstDiffNat`: first differing coordinate between two sequences `ℕ → Bool`.
- `PaperLib.Metric.cantorGrowthDist`: prescribed-exponent ultrametric distance on `ℕ → Bool`.
- `PaperLib.Metric.cantorGrowthMetricSpace`: explicit non-instance `MetricSpace` structure on
  `ℕ → Bool` with prescribed covering-growth exponent $b > 0$.

## Main results

- `PaperLib.Metric.hasTameCoveringGrowth_def`, `PaperLib.Metric.hasTameCoveringGrowth_iff`,
  `PaperLib.Metric.HasTameCoveringGrowth.nonempty`,
  `PaperLib.Metric.HasTameCoveringGrowth.totallyBounded`,
  `PaperLib.Metric.HasTameCoveringGrowth.tendsto`,
  `PaperLib.Metric.HasTameCoveringGrowth.of_dist_le`:
  API and downward transfer for tame covering growth.
- `PaperLib.Metric.coveringGrowthExponent_def`,
  `PaperLib.Metric.tendsto_rpow_mul_log_openSpanNumber_of_gt_coveringGrowthExponent`,
  `PaperLib.Metric.coveringGrowthExponent_eq_zero_iff_hasTameCoveringGrowth`,
  `PaperLib.Metric.coveringGrowthExponent_le_of_tendsto`,
  `PaperLib.Metric.coveringGrowthExponent_le_of_dist_le`:
  fundamental properties of the covering-growth exponent $\beta(X, \rho)$.
- `PaperLib.Metric.hilbertCubeInducedMetricSpace_hasTameCoveringGrowth`,
  `PaperLib.Metric.exists_compatible_metric_hasTameCoveringGrowth_le`:
  tame covering growth of Hilbert-cube metrics and dominated tame minorant on compact metrizable
  spaces.
- `PaperLib.Metric.cantorGrowthDist_of_ne`, `PaperLib.Metric.cantorGrowthDist_self`,
  `PaperLib.Metric.cantorGrowthDist_nonneg`, `PaperLib.Metric.cantorGrowthDist_comm`,
  `PaperLib.Metric.cantorGrowthDist_le_max`, `PaperLib.Metric.cantorGrowthDist_triangle`,
  `PaperLib.Metric.eqOn_range_iff_cantorGrowthDist_le`,
  `PaperLib.Metric.eqOn_range_iff_cantorGrowthDist_lt_of_Ioc`,
  `PaperLib.Metric.cantorGrowthMetricSpace_topology_eq`,
  `PaperLib.Metric.openSpanNumber_cantorGrowthMetricSpace`,
  `PaperLib.Metric.coveringGrowthExponent_cantorGrowthMetricSpace`:
  compatible metrics on $\mathbb{N} \to \mathrm{Bool}$ with prescribed growth exponent
  $\beta = b > 0$.
- `PaperLib.Metric.hasTameCoveringGrowth_Icc_zero_one`,
  `PaperLib.Metric.not_hasTameCoveringGrowth_real`:
  positive and negative tame-growth witnesses.

## References

- E. Lindenstrauss, *Mean dimension, small entropy factors and an embedding theorem*,
  Publ. Math. IHÉS (1999), DOI `10.1007/bf02698858`.
- E. Lindenstrauss and B. Weiss, *Mean topological dimension*,
  Israel J. Math. (2000), DOI `10.1007/bf02810577`.
- A. N. Kolmogorov and V. M. Tikhomirov, *$\varepsilon$-entropy and $\varepsilon$-capacity of sets
  in functional spaces*, Amer. Math. Soc. Transl. (1961), DOI `10.1090/trans2/017/10`.
- M. Coornaert, *Topological Dimension and Dynamical Systems*, Springer, 2015,
  DOI `10.1007/978-3-319-19794-4`.
- R. Engelking, *General Topology*, Heldermann Verlag, 1989, ISBN `3-88538-006-4`.
- A. S. Kechris, *Classical Descriptive Set Theory*, Springer, 1995,
  DOI `10.1007/978-1-4612-4190-4`.
* Xianqiang Li, Zhuowei Liu, *Equivalence of Sofic $p$-Metric Mean Dimensions and a Tame-Metric
  Variational Formula*, arXiv:2607.21376 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Set Topology
open scoped ENNReal NNReal

namespace PaperLib.Metric

section TameAndExponent

/-- A pseudometric space `(X, ρ)` has *tame growth of covering numbers* if `X` is nonempty,
totally bounded, and for every `a > 0`, `ε ^ a * log S_ε(X, ρ) → 0` as `ε → 0⁺`. -/
@[expose]
def HasTameCoveringGrowth (X : Type*) [PseudoMetricSpace X] : Prop :=
  Nonempty X ∧ TotallyBounded (Set.univ : Set X) ∧
    ∀ a : ℝ, 0 < a →
      Tendsto (fun ε : ℝ ↦ ε ^ a * Real.log ((openSpanNumber ε (Set.univ : Set X)).toNat : ℝ))
        (𝓝[>] 0) (𝓝 0)

/-- Definitional unfolding of `PaperLib.Metric.HasTameCoveringGrowth`. -/
theorem hasTameCoveringGrowth_def (X : Type*) [PseudoMetricSpace X] :
    HasTameCoveringGrowth X =
      (Nonempty X ∧ TotallyBounded (Set.univ : Set X) ∧
        ∀ a : ℝ, 0 < a →
          Tendsto
            (fun ε : ℝ ↦ ε ^ a * Real.log ((openSpanNumber ε (Set.univ : Set X)).toNat : ℝ))
            (𝓝[>] 0) (𝓝 0)) :=
  rfl

/-- Logical characterization of `PaperLib.Metric.HasTameCoveringGrowth`. -/
@[grind =]
theorem hasTameCoveringGrowth_iff (X : Type*) [PseudoMetricSpace X] :
    HasTameCoveringGrowth X ↔
      Nonempty X ∧ TotallyBounded (Set.univ : Set X) ∧
        ∀ a : ℝ, 0 < a →
          Tendsto
            (fun ε : ℝ ↦ ε ^ a * Real.log ((openSpanNumber ε (Set.univ : Set X)).toNat : ℝ))
            (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- A space with tame covering growth is nonempty. -/
theorem HasTameCoveringGrowth.nonempty {X : Type*} [PseudoMetricSpace X]
    (h : HasTameCoveringGrowth X) : Nonempty X :=
  h.1

/-- A space with tame covering growth is totally bounded. -/
theorem HasTameCoveringGrowth.totallyBounded {X : Type*} [PseudoMetricSpace X]
    (h : HasTameCoveringGrowth X) : TotallyBounded (Set.univ : Set X) :=
  h.2.1

/-- The tame covering-growth limit at every positive exponent `a > 0`. -/
theorem HasTameCoveringGrowth.tendsto {X : Type*} [PseudoMetricSpace X]
    (h : HasTameCoveringGrowth X) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : ℝ ↦ ε ^ a * Real.log ((openSpanNumber ε (Set.univ : Set X)).toNat : ℝ))
      (𝓝[>] 0) (𝓝 0) :=
  h.2.2 a ha

/-- The covering-growth exponent $\beta(X, \rho) \in [0, \infty]$ of a pseudometric space:
the infimum of `b : ℝ≥0` such that `X` is nonempty, totally bounded, and
`ε ^ a * log S_ε(X, ρ) → 0` as `ε → 0⁺` for every `a > b`. -/
@[expose]
noncomputable def coveringGrowthExponent (X : Type*) [PseudoMetricSpace X] : ℝ≥0∞ :=
  ⨅ (b : ℝ≥0) (_ : Nonempty X ∧ TotallyBounded (Set.univ : Set X) ∧
    ∀ a : ℝ, (b : ℝ) < a →
      Tendsto (fun ε : ℝ ↦ ε ^ a * Real.log ((openSpanNumber ε (Set.univ : Set X)).toNat : ℝ))
        (𝓝[>] 0) (𝓝 0)), (b : ℝ≥0∞)

/-- Definitional unfolding of `PaperLib.Metric.coveringGrowthExponent`. -/
theorem coveringGrowthExponent_def (X : Type*) [PseudoMetricSpace X] :
    coveringGrowthExponent X =
      ⨅ (b : ℝ≥0) (_ : Nonempty X ∧ TotallyBounded (Set.univ : Set X) ∧
        ∀ a : ℝ, (b : ℝ) < a →
          Tendsto
            (fun ε : ℝ ↦ ε ^ a * Real.log ((openSpanNumber ε (Set.univ : Set X)).toNat : ℝ))
            (𝓝[>] 0) (𝓝 0)), (b : ℝ≥0∞) :=
  rfl

/-- If `coveringGrowthExponent X < ENNReal.ofReal a`, then `0 < a`, `X` is nonempty, totally
bounded, and `ε ^ a * log S_ε(X, ρ) → 0` as `ε → 0⁺`. -/
theorem tendsto_rpow_mul_log_openSpanNumber_of_gt_coveringGrowthExponent {X : Type*}
    [PseudoMetricSpace X] {a : ℝ} (ha : coveringGrowthExponent X < ENNReal.ofReal a) :
    0 < a ∧ Nonempty X ∧ TotallyBounded (Set.univ : Set X) ∧
      Tendsto (fun ε : ℝ ↦ ε ^ a * Real.log ((openSpanNumber ε (Set.univ : Set X)).toNat : ℝ))
        (𝓝[>] 0) (𝓝 0) := by
  have ha_pos : 0 < a := by
    by_contra hle
    push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at ha
    exact not_lt_bot ha
  rw [coveringGrowthExponent_def, iInf_lt_iff] at ha
  rcases ha with ⟨b, hb⟩
  rw [iInf_lt_iff] at hb
  rcases hb with ⟨⟨hX, htb, hlim⟩, hba⟩
  have hba_real : (b : ℝ) < a := by
    rw [← ENNReal.ofReal_coe_nnreal] at hba
    exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).mp hba
  exact ⟨ha_pos, hX, htb, hlim a hba_real⟩

/-- Upper bound on `PaperLib.Metric.coveringGrowthExponent` from a witness exponent `b : ℝ≥0`. -/
theorem coveringGrowthExponent_le_of_tendsto {X : Type*} [PseudoMetricSpace X]
    (hX : Nonempty X) (htb : TotallyBounded (Set.univ : Set X)) (b : ℝ≥0)
    (hb : ∀ a : ℝ, (b : ℝ) < a →
      Tendsto (fun ε : ℝ ↦ ε ^ a * Real.log ((openSpanNumber ε (Set.univ : Set X)).toNat : ℝ))
        (𝓝[>] 0) (𝓝 0)) :
    coveringGrowthExponent X ≤ b :=
  iInf₂_le b ⟨hX, htb, hb⟩

/-- A pseudometric space has covering-growth exponent `0` if and only if it has tame growth of
covering numbers. -/
theorem coveringGrowthExponent_eq_zero_iff_hasTameCoveringGrowth (X : Type*)
    [PseudoMetricSpace X] :
    coveringGrowthExponent X = 0 ↔ HasTameCoveringGrowth X := by
  constructor
  · intro h0
    have hlt1 : coveringGrowthExponent X < ENNReal.ofReal 1 := by
      rw [h0]
      simp
    obtain ⟨_, hX, htb, _⟩ :=
      tendsto_rpow_mul_log_openSpanNumber_of_gt_coveringGrowthExponent hlt1
    refine ⟨hX, htb, fun a ha ↦ ?_⟩
    have hlta : coveringGrowthExponent X < ENNReal.ofReal a := by
      rw [h0]
      exact ENNReal.ofReal_pos.mpr ha
    exact (tendsto_rpow_mul_log_openSpanNumber_of_gt_coveringGrowthExponent hlta).2.2.2
  · intro htame
    exact nonpos_iff_eq_zero.mp <|
      coveringGrowthExponent_le_of_tendsto htame.nonempty htame.totallyBounded 0 fun a ha ↦
        htame.tendsto ha

private lemma totallyBounded_of_dist_le {X : Type*} (d₀ d₁ : PseudoMetricSpace X)
    (hd : ∀ x y : X, @dist X d₀.toDist x y ≤ @dist X d₁.toDist x y)
    {s : Set X} (hs : @TotallyBounded X d₁.toUniformSpace s) :
    @TotallyBounded X d₀.toUniformSpace s := by
  rw [@_root_.Metric.totallyBounded_iff X d₀]
  intro ε hε
  obtain ⟨t, ht_fin, ht_cov⟩ := (@_root_.Metric.totallyBounded_iff X d₁).mp hs ε hε
  refine ⟨t, ht_fin, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht_cov hx)
  refine Set.mem_iUnion₂.mpr ⟨y, hy, ?_⟩
  rw [@_root_.Metric.mem_ball X d₀]
  rw [@_root_.Metric.mem_ball X d₁] at hxy
  exact (hd x y).trans_lt hxy

private lemma log_openSpanNumber_nonneg {X : Type*} [PseudoMetricSpace X]
    [Nonempty X] {ε : ℝ} (hε : 0 < ε) :
    0 ≤ Real.log ((openSpanNumber ε (Set.univ : Set X)).toNat : ℝ) := by
  by_cases htop : openSpanNumber ε (Set.univ : Set X) = ⊤
  · rw [htop]
    simp
  have hge1 : (1 : ℕ∞) ≤ openSpanNumber ε (Set.univ : Set X) :=
    one_le_openSpanNumber Set.univ_nonempty hε
  lift openSpanNumber ε (Set.univ : Set X) to ℕ using htop with n hn
  have hn1 : 1 ≤ n := by exact_mod_cast hge1
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  simpa using Real.log_nonneg hn_real

private lemma log_openSpanNumber_le_of_dist_le {X : Type*} (d₀ d₁ : PseudoMetricSpace X)
    (hd : ∀ x y : X, @dist X d₀.toDist x y ≤ @dist X d₁.toDist x y)
    [Nonempty X] {ε : ℝ} (hε : 0 < ε)
    (hfin₁ : @openSpanNumber X d₁ ε Set.univ ≠ ⊤) :
    Real.log ((@openSpanNumber X d₀ ε Set.univ).toNat : ℝ) ≤
      Real.log ((@openSpanNumber X d₁ ε Set.univ).toNat : ℝ) := by
  have hle : @openSpanNumber X d₀ ε Set.univ ≤ @openSpanNumber X d₁ ε Set.univ :=
    openSpanNumber_le_of_dist_le d₀ d₁ hd
  have hfin₀ : @openSpanNumber X d₀ ε Set.univ ≠ ⊤ :=
    ne_top_of_le_ne_top hfin₁ hle
  have hge1 : (1 : ℕ∞) ≤ @openSpanNumber X d₀ ε Set.univ :=
    @one_le_openSpanNumber X d₀ ε Set.univ Set.univ_nonempty hε
  have htoNat_pos : 0 < ((@openSpanNumber X d₀ ε Set.univ).toNat : ℝ) := by
    exact_mod_cast ENat.toNat_pos (ne_of_gt (zero_lt_one.trans_le hge1)) hfin₀
  have hle_toNat : (@openSpanNumber X d₀ ε Set.univ).toNat ≤
      (@openSpanNumber X d₁ ε Set.univ).toNat :=
    ENat.toNat_le_toNat hle hfin₁
  exact Real.log_le_log htoNat_pos (by exact_mod_cast hle_toNat)

/-- Pointwise domination of pseudometrics `d₀ ≤ d₁` implies
`coveringGrowthExponent d₀ ≤ coveringGrowthExponent d₁`. -/
theorem coveringGrowthExponent_le_of_dist_le {X : Type*} (d₀ d₁ : PseudoMetricSpace X)
    (hd : ∀ x y : X, @dist X d₀.toDist x y ≤ @dist X d₁.toDist x y) :
    @coveringGrowthExponent X d₀ ≤ @coveringGrowthExponent X d₁ := by
  rw [@coveringGrowthExponent_def X d₀, @coveringGrowthExponent_def X d₁]
  refine le_iInf₂ fun b ⟨hX, htb₁, hlim₁⟩ ↦ ?_
  refine iInf₂_le b ⟨hX, totallyBounded_of_dist_le d₀ d₁ hd htb₁, fun a ha ↦ ?_⟩
  refine squeeze_zero' ?_ ?_ (hlim₁ a ha)
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact mul_nonneg (Real.rpow_nonneg hε.le a) (@log_openSpanNumber_nonneg X d₀ hX ε hε)
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hε.le a)
    exact log_openSpanNumber_le_of_dist_le d₀ d₁ hd hε
      (@openSpanNumber_ne_top_of_totallyBounded X d₁ ε Set.univ hε htb₁)

/-- Tame covering growth transfers downward along pointwise domination `d₀ ≤ d₁`. -/
theorem HasTameCoveringGrowth.of_dist_le {X : Type*} (d₀ d₁ : PseudoMetricSpace X)
    (hd : ∀ x y : X, @dist X d₀.toDist x y ≤ @dist X d₁.toDist x y)
    (h : @HasTameCoveringGrowth X d₁) : @HasTameCoveringGrowth X d₀ := by
  rw [← @coveringGrowthExponent_eq_zero_iff_hasTameCoveringGrowth X d₀]
  rw [← @coveringGrowthExponent_eq_zero_iff_hasTameCoveringGrowth X d₁] at h
  exact nonpos_iff_eq_zero.mp ((coveringGrowthExponent_le_of_dist_le d₀ d₁ hd).trans_eq h)

end TameAndExponent

section HilbertCubeTame

private lemma tendsto_rpow_mul_log_inv_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ ε ^ r * Real.log ε⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun ε : ℝ ↦ -(Real.log ε * ε ^ r)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_log_mul_rpow_nhdsGT_zero hr).neg
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (_hε : 0 < ε)
  rw [Real.log_inv]
  ring

private lemma tendsto_rpow_mul_log_inv_sq_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : ℝ ↦ ε ^ a * (Real.log ε⁻¹) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hhalf := tendsto_rpow_mul_log_inv_nhdsGT_zero (half_pos ha)
  have hsq : Tendsto (fun ε : ℝ ↦ (ε ^ (a / 2) * Real.log ε⁻¹) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sq, mul_zero] using hhalf.pow 2
  refine hsq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [mul_pow, ← Real.rpow_natCast (ε ^ (a / 2)) 2, ← Real.rpow_mul hε.le]
  ring_nf

/-- Every Hilbert-cube metric induced by a point-separating sequence `f : ℕ → C(X, [0, 1])` on a
compact nonempty topological space `X` has tame growth of covering numbers. -/
theorem hilbertCubeInducedMetricSpace_hasTameCoveringGrowth {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] (f : ℕ → C(X, Set.Icc (0 : ℝ) 1))
    (hf : ∀ ⦃x y : X⦄, x ≠ y → ∃ n, f n x ≠ f n y) :
    @HasTameCoveringGrowth X (hilbertCubeInducedMetricSpace f hf).toPseudoMetricSpace := by
  let m : MetricSpace X := hilbertCubeInducedMetricSpace f hf
  let tOrig := ‹TopologicalSpace X›
  have hid : @Continuous X X tOrig m.toUniformSpace.toTopologicalSpace id := by
    rw [@continuous_def X X tOrig m.toUniformSpace.toTopologicalSpace]
    intro U hU
    rw [@_root_.Metric.isOpen_iff X m.toPseudoMetricSpace] at hU
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    rcases hU x hx with ⟨ε, hε, hball⟩
    have hcont : @Continuous (X × X) ℝ (@instTopologicalSpaceProd X X tOrig tOrig) inferInstance
        (fun p : X × X ↦ @dist X m.toDist p.1 p.2) := continuous_hilbertCubeInducedDist f
    have hx_cont : @Continuous X ℝ tOrig inferInstance
        (fun y : X ↦ @dist X m.toDist y x) :=
      hcont.comp (continuous_id.prodMk continuous_const)
    refine ⟨(fun y ↦ @dist X m.toDist y x) ⁻¹' Set.Iio ε, hball,
      isOpen_Iio.preimage hx_cont, ?_⟩
    simpa [@dist_self X m.toPseudoMetricSpace] using hε
  have hcomp_m : @CompactSpace X m.toUniformSpace.toTopologicalSpace :=
    @CompactSpace.mk X m.toUniformSpace.toTopologicalSpace <| by
      simpa only [Set.image_id] using
        @IsCompact.image X X tOrig m.toUniformSpace.toTopologicalSpace Set.univ id
          isCompact_univ hid
  have htb : @TotallyBounded X m.toUniformSpace Set.univ :=
    (@CompactSpace.isCompact_univ X m.toUniformSpace.toTopologicalSpace hcomp_m).totallyBounded
  refine ⟨inferInstance, htb, fun a ha ↦ ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C₁ : ℝ := 1 / Real.log 2
  let C₂ : ℝ := Real.log 4 / Real.log 2 + 1
  let bound : ℝ → ℝ := fun ε ↦
    (C₁ * (ε ^ a * (Real.log ε⁻¹) ^ 2) + C₂ * (ε ^ a * Real.log ε⁻¹)) +
      (C₁ * Real.log 5 * (ε ^ a * Real.log ε⁻¹) + C₂ * Real.log 5 * ε ^ a)
  have hbound_lim : Tendsto bound (𝓝[>] 0) (𝓝 0) := by
    have h_sq := (tendsto_rpow_mul_log_inv_sq_nhdsGT_zero ha).const_mul C₁
    have h_lin := (tendsto_rpow_mul_log_inv_nhdsGT_zero ha).const_mul C₂
    have h_lin5 := (tendsto_rpow_mul_log_inv_nhdsGT_zero ha).const_mul (C₁ * Real.log 5)
    have h_pow : Tendsto (fun ε : ℝ ↦ C₂ * Real.log 5 * ε ^ a) (𝓝[>] 0) (𝓝 0) := by
      simpa only [id_eq, mul_zero] using
        ((tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero ha).const_mul
          (C₂ * Real.log 5)
    simpa only [mul_zero, add_zero] using (h_sq.add h_lin).add (h_lin5.add h_pow)
  refine squeeze_zero' ?_ ?_ hbound_lim
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact mul_nonneg (Real.rpow_nonneg hε.le a)
      (@log_openSpanNumber_nonneg X m.toPseudoMetricSpace inferInstance ε hε)
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε14 : ε < 1 / 4 := hε.2
    let N : ℕ := Nat.floor (Real.log (4 / ε) / Real.log 2) + 1
    have hN_gt : Real.log (4 / ε) / Real.log 2 < (N : ℝ) := by
      simpa [N, Nat.cast_add, Nat.cast_one] using
        Nat.lt_floor_add_one (Real.log (4 / ε) / Real.log 2)
    have hlog_lt : Real.log (4 / ε) < (N : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp hN_gt
    have hexp_lt : 4 / ε < (2 : ℝ) ^ N := by
      calc
        4 / ε = Real.exp (Real.log (4 / ε)) := (Real.exp_log (by positivity)).symm
        _ < Real.exp ((N : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr hlog_lt
        _ = (2 : ℝ) ^ N := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two, mul_comm]
    have hN_bound : (1 / 2 : ℝ) ^ N < ε / 4 := by
      rw [one_div, inv_pow, inv_lt_iff_one_lt_mul₀ (by positivity)]
      rw [div_lt_iff₀ hε0] at hexp_lt
      linarith
    obtain ⟨E, hE_span, hE_card⟩ :=
      exists_finset_openSpan_hilbertCubeInducedDist f ε hε0 hε14 N hN_bound
    have hspan_le : @openSpanNumber X m.toPseudoMetricSpace ε Set.univ ≤ (E.card : ℕ∞) := by
      refine @IsOpenSpanning.openSpanNumber_le_encard X m.toPseudoMetricSpace ε Set.univ
        (E : Set X) (Set.subset_univ _) ?_ |>.trans_eq (Set.encard_coe_eq_coe_finsetCard E)
      intro y _
      obtain ⟨x, hxE, hxy⟩ := hE_span y
      refine ⟨x, Finset.mem_coe.mpr hxE, ?_⟩
      change hilbertCubeInducedDist f y x < ε
      rw [hilbertCubeInducedDist_comm]
      exact hxy
    have htoNat_le : ((@openSpanNumber X m.toPseudoMetricSpace ε Set.univ).toNat : ℝ) ≤
        (1 + 4 / ε) ^ N := by
      have h1 : (@openSpanNumber X m.toPseudoMetricSpace ε Set.univ).toNat ≤ E.card :=
        ENat.toNat_le_of_le_natCast hspan_le
      exact (Nat.cast_le.mpr h1).trans hE_card
    have htoNat_pos : 0 < ((@openSpanNumber X m.toPseudoMetricSpace ε Set.univ).toNat : ℝ) := by
      have hge1 : (1 : ℕ∞) ≤ @openSpanNumber X m.toPseudoMetricSpace ε Set.univ :=
        @one_le_openSpanNumber X m.toPseudoMetricSpace ε Set.univ Set.univ_nonempty hε0
      have hfin : @openSpanNumber X m.toPseudoMetricSpace ε Set.univ ≠ ⊤ :=
        @openSpanNumber_ne_top_of_totallyBounded X m.toPseudoMetricSpace ε Set.univ hε0 htb
      exact_mod_cast ENat.toNat_pos (ne_of_gt (zero_lt_one.trans_le hge1)) hfin
    have hlog_le1 :
        Real.log ((@openSpanNumber X m.toPseudoMetricSpace ε Set.univ).toNat : ℝ) ≤
          (N : ℝ) * Real.log (5 / ε) := by
      have h5ε : 1 + 4 / ε ≤ 5 / ε := by
        rw [le_div_iff₀ hε0, add_mul, one_mul, div_mul_cancel₀ _ hε0.ne']
        linarith
      calc
        Real.log ((@openSpanNumber X m.toPseudoMetricSpace ε Set.univ).toNat : ℝ)
          ≤ Real.log ((1 + 4 / ε) ^ N) := Real.log_le_log htoNat_pos htoNat_le
        _ = (N : ℝ) * Real.log (1 + 4 / ε) := Real.log_pow (1 + 4 / ε) N
        _ ≤ (N : ℝ) * Real.log (5 / ε) :=
            mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h5ε) (Nat.cast_nonneg N)
    have hN_le : (N : ℝ) ≤ C₁ * Real.log ε⁻¹ + C₂ := by
      have hfl : (Nat.floor (Real.log (4 / ε) / Real.log 2) : ℝ) ≤
          Real.log (4 / ε) / Real.log 2 := Nat.floor_le (div_nonneg
            (Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)) hlog2_pos.le)
      have h4ε : Real.log (4 / ε) = Real.log 4 + Real.log ε⁻¹ := by
        rw [div_eq_mul_inv, Real.log_mul (by norm_num) (inv_ne_zero hε0.ne')]
      dsimp only [N, C₁, C₂]
      rw [Nat.cast_add, Nat.cast_one]
      rw [h4ε] at hfl ⊢
      have hlin : (Real.log 4 + Real.log ε⁻¹) / Real.log 2 =
          1 / Real.log 2 * Real.log ε⁻¹ + Real.log 4 / Real.log 2 := by ring
      linarith
    have hlog5ε : Real.log (5 / ε) = Real.log ε⁻¹ + Real.log 5 := by
      rw [div_eq_mul_inv, Real.log_mul (by norm_num) (inv_ne_zero hε0.ne'), add_comm]
    have hlog5ε_nn : 0 ≤ Real.log (5 / ε) :=
      Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
    have hlog_le2 :
        Real.log ((@openSpanNumber X m.toPseudoMetricSpace ε Set.univ).toNat : ℝ) ≤
          (C₁ * Real.log ε⁻¹ + C₂) * (Real.log ε⁻¹ + Real.log 5) := by
      calc
        Real.log ((@openSpanNumber X m.toPseudoMetricSpace ε Set.univ).toNat : ℝ)
          ≤ (N : ℝ) * Real.log (5 / ε) := hlog_le1
        _ ≤ (C₁ * Real.log ε⁻¹ + C₂) * Real.log (5 / ε) :=
            mul_le_mul_of_nonneg_right hN_le hlog5ε_nn
        _ = (C₁ * Real.log ε⁻¹ + C₂) * (Real.log ε⁻¹ + Real.log 5) := by rw [hlog5ε]
    have hεa_nn : 0 ≤ ε ^ a := Real.rpow_nonneg hε0.le a
    calc
      ε ^ a * Real.log ((@openSpanNumber X m.toPseudoMetricSpace ε Set.univ).toNat : ℝ)
        ≤ ε ^ a * ((C₁ * Real.log ε⁻¹ + C₂) * (Real.log ε⁻¹ + Real.log 5)) :=
          mul_le_mul_of_nonneg_left hlog_le2 hεa_nn
      _ = bound ε := by dsimp only [bound]; ring

/-- **Tame metric minorant (Lindenstrauss–Tsukamoto)**: for any compatible metric `m` on a
compact nonempty metrizable space `X`, there exists a compatible metric `m'` on `X` satisfying
`m' ≤ m` pointwise and having tame growth of covering numbers. -/
theorem exists_compatible_metric_hasTameCoveringGrowth_le {X : Type*} [tX : TopologicalSpace X]
    [CompactSpace X] [Nonempty X] (m : MetricSpace X)
    (hm : m.toUniformSpace.toTopologicalSpace = tX) :
    ∃ m' : MetricSpace X,
      m'.toUniformSpace.toTopologicalSpace = tX ∧
      @HasTameCoveringGrowth X m'.toPseudoMetricSpace ∧
      ∀ x y : X, @dist X m'.toDist x y ≤ @dist X m.toDist x y := by
  have hmet : TopologicalSpace.MetrizableSpace X :=
    hm ▸ @EMetricSpace.metrizableSpace X m.toEMetricSpace
  obtain ⟨f, hf_sep, hf_le⟩ := exists_hilbertCubeInducedMetricSpace_le m hm
  refine ⟨hilbertCubeInducedMetricSpace f hf_sep,
    hilbertCubeInducedMetricSpace_topology_eq f hf_sep,
    hilbertCubeInducedMetricSpace_hasTameCoveringGrowth f hf_sep, hf_le⟩

end HilbertCubeTame

section CantorGrowth

/-- First differing coordinate between two sequences `x y : ℕ → Bool` (`0` when `x = y`). -/
@[expose]
noncomputable def firstDiffNat (x y : ℕ → Bool) : ℕ :=
  by classical exact if h : x = y then 0 else Nat.find (Function.ne_iff.mp h)

/-- Prescribed-exponent ultrametric on the Cantor cube `ℕ → Bool`:
`ρ_b(x, y) = (firstDiffNat x y + 1) ^ (-1 / b)` for `x ≠ y`, and `0` for `x = y`. -/
@[expose]
noncomputable def cantorGrowthDist (b : ℝ) (x y : ℕ → Bool) : ℝ := by
  classical
  exact if x = y then 0 else ((firstDiffNat x y + 1 : ℕ) : ℝ) ^ (-1 / b)

private lemma firstDiffNat_comm (x y : ℕ → Bool) : firstDiffNat x y = firstDiffNat y x := by
  classical
  by_cases h : x = y
  · subst h; rfl
  · have h' : y ≠ x := Ne.symm h
    simp only [firstDiffNat, dite_eq_right h, dite_eq_right h']
    congr 1
    ext k
    exact ne_comm

private lemma firstDiffNat_spec {x y : ℕ → Bool} (hxy : x ≠ y) :
    x (firstDiffNat x y) ≠ y (firstDiffNat x y) := by
  classical
  have hfd : firstDiffNat x y = Nat.find (Function.ne_iff.mp hxy) := by
    dsimp only [firstDiffNat]
    rw [dite_eq_right hxy]
  rw [hfd]
  exact Nat.find_spec (Function.ne_iff.mp hxy)

private lemma firstDiffNat_le {x y : ℕ → Bool} {k : ℕ} (hk : x k ≠ y k) :
    firstDiffNat x y ≤ k := by
  classical
  have hxy : x ≠ y := fun h ↦ hk (congrFun h k)
  have hfd : firstDiffNat x y = Nat.find (Function.ne_iff.mp hxy) := by
    dsimp only [firstDiffNat]
    rw [dite_eq_right hxy]
  rw [hfd]
  exact Nat.find_min' (Function.ne_iff.mp hxy) hk

private lemma firstDiffNat_min_le {x y z : ℕ → Bool} (hxz : x ≠ z) :
    (x ≠ y ∧ firstDiffNat x y ≤ firstDiffNat x z) ∨
      (y ≠ z ∧ firstDiffNat y z ≤ firstDiffNat x z) := by
  let k := firstDiffNat x z
  have hk_ne : x k ≠ z k := firstDiffNat_spec hxz
  by_cases hxyk : x k = y k
  · have hyzk : y k ≠ z k := by rwa [← hxyk]
    exact Or.inr ⟨fun h ↦ hyzk (congrFun h k), firstDiffNat_le hyzk⟩
  · exact Or.inl ⟨fun h ↦ hxyk (congrFun h k), firstDiffNat_le hxyk⟩

/-- Evaluation of `PaperLib.Metric.cantorGrowthDist` on distinct sequences. -/
theorem cantorGrowthDist_of_ne {b : ℝ} {x y : ℕ → Bool} (h : x ≠ y) :
    cantorGrowthDist b x y = ((firstDiffNat x y + 1 : ℕ) : ℝ) ^ (-1 / b) := by
  classical
  dsimp only [cantorGrowthDist]
  exact ite_eq_right h

/-- Vanishing of `PaperLib.Metric.cantorGrowthDist` on the diagonal. -/
@[simp, grind =]
theorem cantorGrowthDist_self (b : ℝ) (x : ℕ → Bool) : cantorGrowthDist b x x = 0 := by
  classical
  simp [cantorGrowthDist]

/-- Nonnegativity of `PaperLib.Metric.cantorGrowthDist`. -/
theorem cantorGrowthDist_nonneg (b : ℝ) (x y : ℕ → Bool) : 0 ≤ cantorGrowthDist b x y := by
  by_cases h : x = y
  · subst h; simp
  · rw [cantorGrowthDist_of_ne h]
    positivity

/-- Symmetry of `PaperLib.Metric.cantorGrowthDist`. -/
theorem cantorGrowthDist_comm (b : ℝ) (x y : ℕ → Bool) :
    cantorGrowthDist b x y = cantorGrowthDist b y x := by
  by_cases h : x = y
  · subst h; simp
  · rw [cantorGrowthDist_of_ne h, cantorGrowthDist_of_ne (Ne.symm h), firstDiffNat_comm x y]

/-- Ultrametric inequality for `PaperLib.Metric.cantorGrowthDist` when `0 < b`. -/
theorem cantorGrowthDist_le_max {b : ℝ} (hb : 0 < b) (x y z : ℕ → Bool) :
    cantorGrowthDist b x z ≤ max (cantorGrowthDist b x y) (cantorGrowthDist b y z) := by
  by_cases hxz : x = z
  · subst hxz
    simp [le_max_iff, cantorGrowthDist_nonneg]
  have hneg : -1 / b < 0 := div_neg_of_neg_of_pos neg_one_lt_zero hb
  rcases firstDiffNat_min_le hxz with ⟨hxy, hle⟩ | ⟨hyz, hle⟩
  · refine le_max_of_le_left ?_
    rw [cantorGrowthDist_of_ne hxz, cantorGrowthDist_of_ne hxy]
    have hcast : ((firstDiffNat x y + 1 : ℕ) : ℝ) ≤ ((firstDiffNat x z + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ hle
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hcast hneg.le
  · refine le_max_of_le_right ?_
    rw [cantorGrowthDist_of_ne hxz, cantorGrowthDist_of_ne hyz]
    have hcast : ((firstDiffNat y z + 1 : ℕ) : ℝ) ≤ ((firstDiffNat x z + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ hle
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hcast hneg.le

/-- Triangle inequality for `PaperLib.Metric.cantorGrowthDist` when `0 < b`. -/
theorem cantorGrowthDist_triangle {b : ℝ} (hb : 0 < b) (x y z : ℕ → Bool) :
    cantorGrowthDist b x z ≤ cantorGrowthDist b x y + cantorGrowthDist b y z :=
  (cantorGrowthDist_le_max hb x y z).trans
    (max_le_add_of_nonneg (cantorGrowthDist_nonneg b x y) (cantorGrowthDist_nonneg b y z))

/-- Explicit compatible `MetricSpace` structure on `ℕ → Bool` with prescribed covering-growth
exponent `b > 0`. Marked as a non-instance definition. -/
@[expose, instance_reducible]
noncomputable def cantorGrowthMetricSpace (b : ℝ) (hb : 0 < b) : MetricSpace (ℕ → Bool) where
  dist := cantorGrowthDist b
  dist_self := cantorGrowthDist_self b
  dist_comm := cantorGrowthDist_comm b
  dist_triangle := cantorGrowthDist_triangle hb
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra hne
    rw [cantorGrowthDist_of_ne hne] at h
    exact (Real.rpow_pos_of_pos (by positivity) (-1 / b)).ne' h

/-- Cylinder characterization for closed balls of `PaperLib.Metric.cantorGrowthDist`. -/
theorem eqOn_range_iff_cantorGrowthDist_le {b : ℝ} (hb : 0 < b) (N : ℕ)
    (x y : ℕ → Bool) :
    (∀ k < N, x k = y k) ↔
      cantorGrowthDist b x y ≤ ((N + 1 : ℕ) : ℝ) ^ (-1 / b) := by
  have hneg : -1 / b < 0 := div_neg_of_neg_of_pos neg_one_lt_zero hb
  constructor
  · intro heq
    by_cases hxy : x = y
    · subst hxy
      simp only [cantorGrowthDist_self]
      positivity
    · rw [cantorGrowthDist_of_ne hxy]
      have hN_le : N ≤ firstDiffNat x y := by
        by_contra hlt
        push Not at hlt
        exact firstDiffNat_spec hxy (heq _ hlt)
      have hcast : ((N + 1 : ℕ) : ℝ) ≤ ((firstDiffNat x y + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ hN_le
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hcast hneg.le
  · intro hle k hk
    by_contra hne
    have hxy : x ≠ y := fun h ↦ hne (congrFun h k)
    have hfind_le : firstDiffNat x y ≤ k := firstDiffNat_le hne
    have hlt_N : firstDiffNat x y + 1 < N + 1 := by omega
    have hcast : ((firstDiffNat x y + 1 : ℕ) : ℝ) < ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast hlt_N
    have hgt : ((N + 1 : ℕ) : ℝ) ^ (-1 / b) < cantorGrowthDist b x y := by
      rw [cantorGrowthDist_of_ne hxy]
      exact Real.rpow_lt_rpow_of_neg (by positivity) hcast hneg
    linarith

/-- Cylinder characterization for open balls of `PaperLib.Metric.cantorGrowthDist` on the scale
interval `((N + 1) ^ (-1 / b), N ^ (-1 / b)]`. -/
theorem eqOn_range_iff_cantorGrowthDist_lt_of_Ioc {b : ℝ} (hb : 0 < b) {N : ℕ}
    (hN : 1 ≤ N) {ε : ℝ} (hlow : ((N + 1 : ℕ) : ℝ) ^ (-1 / b) < ε)
    (hhigh : ε ≤ (N : ℝ) ^ (-1 / b)) (x y : ℕ → Bool) :
    (∀ k < N, x k = y k) ↔ cantorGrowthDist b x y < ε := by
  have hneg : -1 / b < 0 := div_neg_of_neg_of_pos neg_one_lt_zero hb
  constructor
  · intro heq
    by_cases hxy : x = y
    · subst hxy
      simp only [cantorGrowthDist_self]
      exact (Real.rpow_pos_of_pos (by positivity) (-1 / b)).trans hlow
    · have hN_le : N ≤ firstDiffNat x y := by
        by_contra hlt
        push Not at hlt
        exact firstDiffNat_spec hxy (heq _ hlt)
      have hcast : ((N + 1 : ℕ) : ℝ) ≤ ((firstDiffNat x y + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ hN_le
      have hdist_le : cantorGrowthDist b x y ≤ ((N + 1 : ℕ) : ℝ) ^ (-1 / b) := by
        rw [cantorGrowthDist_of_ne hxy]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hcast hneg.le
      exact hdist_le.trans_lt hlow
  · intro hlt k hk
    by_contra hne
    have hxy : x ≠ y := fun h ↦ hne (congrFun h k)
    have hfind_le : firstDiffNat x y ≤ k := firstDiffNat_le hne
    have hle_N : firstDiffNat x y + 1 ≤ N := by omega
    have hcast : ((firstDiffNat x y + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle_N
    have hge : (N : ℝ) ^ (-1 / b) ≤ cantorGrowthDist b x y := by
      rw [cantorGrowthDist_of_ne hxy]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hcast hneg.le
    linarith

private lemma tendsto_nat_add_one_rpow_neg_div {b : ℝ} (hb : 0 < b) :
    Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ (-1 / b)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 := (tendsto_rpow_atTop (div_pos zero_lt_one hb)).comp h1
  have h3 := tendsto_inv_atTop_zero.comp h2
  refine h3.congr fun N ↦ ?_
  have hpos : 0 < (N : ℝ) + 1 := by positivity
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  rw [show -1 / b = -(1 / b) by ring, Real.rpow_neg hpos.le]

/-- The metric topology of `PaperLib.Metric.cantorGrowthMetricSpace b hb` coincides with the product
topology on `ℕ → Bool`. -/
theorem cantorGrowthMetricSpace_topology_eq (b : ℝ) (hb : 0 < b) :
    (cantorGrowthMetricSpace b hb).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ℕ → Bool)) := by
  let m := cantorGrowthMetricSpace b hb
  let tProd : TopologicalSpace (ℕ → Bool) := inferInstance
  have hle : tProd ≤ m.toUniformSpace.toTopologicalSpace := by
    rw [← @continuous_id_iff_le (ℕ → Bool) tProd m.toUniformSpace.toTopologicalSpace,
      @continuous_def (ℕ → Bool) (ℕ → Bool) tProd m.toUniformSpace.toTopologicalSpace]
    intro U hU
    rw [@_root_.Metric.isOpen_iff (ℕ → Bool) m.toPseudoMetricSpace] at hU
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    rcases hU x hx with ⟨ε, hε, hball⟩
    obtain ⟨N, hN⟩ := ((tendsto_nat_add_one_rpow_neg_div hb).eventually (gt_mem_nhds hε)).exists
    let V : Set (ℕ → Bool) := ⋂ k : Fin N, (fun y : ℕ → Bool ↦ y k.val) ⁻¹' {x k.val}
    refine ⟨V, fun y hy ↦ hball ?_, isOpen_iInter_of_finite fun k ↦ (isOpen_discrete _).preimage
      (continuous_apply k.val), ?_⟩
    · have heq : ∀ k < N, y k = x k := fun k hk ↦ by
        have hyk := Set.mem_iInter.mp hy ⟨k, hk⟩
        simpa [V] using hyk
      have hdist_le : cantorGrowthDist b y x ≤ ((N + 1 : ℕ) : ℝ) ^ (-1 / b) :=
        (eqOn_range_iff_cantorGrowthDist_le hb N y x).mp heq
      exact hdist_le.trans_lt hN
    · simp [V]
  have hid12 : @Continuous (ℕ → Bool) (ℕ → Bool) tProd m.toUniformSpace.toTopologicalSpace id :=
    (@continuous_id_iff_le (ℕ → Bool) tProd m.toUniformSpace.toTopologicalSpace).mpr hle
  have ht2 : @T2Space (ℕ → Bool) m.toUniformSpace.toTopologicalSpace := by
    let : MetricSpace (ℕ → Bool) := m
    exact inferInstance
  let he := @Continuous.homeoOfEquivCompactToT2 (ℕ → Bool) (ℕ → Bool) tProd
    m.toUniformSpace.toTopologicalSpace inferInstance ht2
    (Equiv.refl (ℕ → Bool)) hid12
  have hid21 : @Continuous (ℕ → Bool) (ℕ → Bool) m.toUniformSpace.toTopologicalSpace tProd id :=
    @Homeomorph.continuous_invFun (ℕ → Bool) (ℕ → Bool) tProd
      m.toUniformSpace.toTopologicalSpace he
  exact le_antisymm
    ((@continuous_id_iff_le (ℕ → Bool) m.toUniformSpace.toTopologicalSpace tProd).mp hid21) hle

/-- Exact open spanning number on `(ℕ → Bool, cantorGrowthMetricSpace b hb)`: for `N ≥ 1` and
`(N + 1) ^ (-1 / b) < ε ≤ N ^ (-1 / b)`, `openSpanNumber ε Set.univ = 2 ^ N`. -/
theorem openSpanNumber_cantorGrowthMetricSpace {b : ℝ} (hb : 0 < b) {N : ℕ} (hN : 1 ≤ N)
    {ε : ℝ} (hlow : ((N + 1 : ℕ) : ℝ) ^ (-1 / b) < ε) (hhigh : ε ≤ (N : ℝ) ^ (-1 / b)) :
    @openSpanNumber (ℕ → Bool) (cantorGrowthMetricSpace b hb).toPseudoMetricSpace ε Set.univ =
      (2 ^ N : ℕ) := by
  classical
  let m := cantorGrowthMetricSpace b hb
  let pad : (Fin N → Bool) → (ℕ → Bool) := fun w k ↦ if hk : k < N then w ⟨k, hk⟩ else false
  have hpad_inj : Function.Injective pad := fun w₁ w₂ heq ↦ by
    funext k
    have hk := congrFun heq k.val
    simpa [pad, k.isLt] using hk
  let E : Finset (ℕ → Bool) := Finset.univ.image pad
  have hE_card : E.card = 2 ^ N := by
    rw [Finset.card_image_of_injective _ hpad_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hE_span :
      @IsOpenSpanning (ℕ → Bool) m.toPseudoMetricSpace ε Set.univ (E : Set (ℕ → Bool)) := by
    intro y _
    let w : Fin N → Bool := fun k ↦ y k.val
    refine ⟨pad w, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ w)), ?_⟩
    change cantorGrowthDist b y (pad w) < ε
    rw [← eqOn_range_iff_cantorGrowthDist_lt_of_Ioc hb hN hlow hhigh]
    intro k hk
    simp [pad, w, hk]
  have hle : @openSpanNumber (ℕ → Bool) m.toPseudoMetricSpace ε Set.univ ≤ (2 ^ N : ℕ) := by
    calc
      @openSpanNumber (ℕ → Bool) m.toPseudoMetricSpace ε Set.univ
        ≤ (E : Set (ℕ → Bool)).encard :=
          @IsOpenSpanning.openSpanNumber_le_encard (ℕ → Bool) m.toPseudoMetricSpace ε Set.univ
            (E : Set _) (Set.subset_univ _) hE_span
      _ = (2 ^ N : ℕ) := by rw [Set.encard_coe_eq_coe_finsetCard, hE_card]
  have hge : ((2 ^ N : ℕ) : ℕ∞) ≤ @openSpanNumber (ℕ → Bool) m.toPseudoMetricSpace ε Set.univ := by
    rw [@openSpanNumber_def (ℕ → Bool) m.toPseudoMetricSpace ε Set.univ]
    refine le_iInf₂ fun S _ ↦ le_iInf fun hS_span ↦ ?_
    by_contra! hlt
    have hS_fin : S.Finite := encard_lt_top_iff.mp (hlt.trans (ENat.natCast_lt_top _))
    have hex : ∀ w : Fin N → Bool, ∃ x ∈ S, ∀ k < N, pad w k = x k := fun w ↦ by
      obtain ⟨x, hxS, hx_dist⟩ := hS_span (pad w) (Set.mem_univ _)
      change cantorGrowthDist b (pad w) x < ε at hx_dist
      exact ⟨x, hxS, (eqOn_range_iff_cantorGrowthDist_lt_of_Ioc hb hN hlow hhigh _ _).mpr hx_dist⟩
    choose f hfS hfeq using hex
    have hf_inj : Function.Injective f := fun w₁ w₂ heq ↦ by
      funext k
      have h1 := hfeq w₁ k.val k.isLt
      have h2 := hfeq w₂ k.val k.isLt
      rw [heq] at h1
      have hpad_eq : pad w₁ k.val = pad w₂ k.val := h1.trans h2.symm
      simpa [pad, k.isLt] using hpad_eq
    have hcard_le : Fintype.card (Fin N → Bool) ≤ hS_fin.toFinset.card := by
      have himg : (Finset.univ.image f) ⊆ hS_fin.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩
        exact hS_fin.mem_toFinset.mpr (hfS w)
      have := Finset.card_le_card himg
      rwa [Finset.card_image_of_injective _ hf_inj, Finset.card_univ] at this
    have h2N : (2 ^ N : ℕ∞) ≤ S.encard := by
      rw [hS_fin.encard_eq_coe_toFinset_card]
      exact_mod_cast
        (by simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hcard_le)
    exact not_lt_of_ge h2N hlt
  exact le_antisymm hle hge

/-- For every `b > 0`, `(ℕ → Bool, cantorGrowthMetricSpace b hb)` has covering-growth exponent
equal to `ENNReal.ofReal b`. -/
theorem coveringGrowthExponent_cantorGrowthMetricSpace (b : ℝ) (hb : 0 < b) :
    @coveringGrowthExponent (ℕ → Bool) (cantorGrowthMetricSpace b hb).toPseudoMetricSpace =
      ENNReal.ofReal b := by
  let m := cantorGrowthMetricSpace b hb
  have hcomp : @CompactSpace (ℕ → Bool) m.toUniformSpace.toTopologicalSpace := by
    rw [cantorGrowthMetricSpace_topology_eq b hb]
    exact inferInstance
  have htb : @TotallyBounded (ℕ → Bool) m.toUniformSpace Set.univ :=
    @IsCompact.totallyBounded (ℕ → Bool) m.toUniformSpace Set.univ
      (@CompactSpace.isCompact_univ (ℕ → Bool) m.toUniformSpace.toTopologicalSpace hcomp)
  have hle : @coveringGrowthExponent (ℕ → Bool) m.toPseudoMetricSpace ≤ ENNReal.ofReal b := by
    rw [← Real.coe_toNNReal b hb.le, ENNReal.ofReal_coe_nnreal]
    refine @coveringGrowthExponent_le_of_tendsto (ℕ → Bool) m.toPseudoMetricSpace inferInstance
      htb (Real.toNNReal b) fun a ha ↦ ?_
    have hba : b < a := by simpa [Real.coe_toNNReal b hb.le] using ha
    have hba_pos : 0 < a - b := sub_pos.mpr hba
    have hlim_zero : Tendsto (fun ε : ℝ ↦ Real.log 2 * ε ^ (a - b)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ ε ^ (a - b)) (𝓝[>] 0) (𝓝 0) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hba_pos
      simpa only [mul_zero] using h0.const_mul (Real.log 2)
    refine squeeze_zero' ?_ ?_ hlim_zero
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact mul_nonneg (Real.rpow_nonneg hε.le a)
        (@log_openSpanNumber_nonneg (ℕ → Bool) m.toPseudoMetricSpace inferInstance ε hε)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hε0 : 0 < ε := hε.1
      have hε1 : ε < 1 := hε.2
      have hεb_ge1 : 1 ≤ ε ^ (-b) := by
        rw [Real.rpow_neg hε0.le, one_le_inv₀ (Real.rpow_pos_of_pos hε0 b)]
        exact Real.rpow_le_one hε0.le hε1.le hb.le
      let N : ℕ := Nat.floor (ε ^ (-b))
      have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hεb_ge1)
      have hN_le : (N : ℝ) ≤ ε ^ (-b) := Nat.floor_le (by positivity)
      have hlt_N1 : ε ^ (-b) < (N : ℝ) + 1 := Nat.lt_floor_add_one (ε ^ (-b))
      have hneg_inv : -1 / b < 0 := div_neg_of_neg_of_pos neg_one_lt_zero hb
      have hlow : ((N + 1 : ℕ) : ℝ) ^ (-1 / b) < ε := by
        have h1 : (ε ^ (-b)) ^ (-1 / b) = ε := by
          rw [← Real.rpow_mul hε0.le]
          have hmul : -b * (-1 / b) = 1 := by field_simp
          rw [hmul, Real.rpow_one]
        rw [← h1]
        have hcast : ε ^ (-b) < ((N + 1 : ℕ) : ℝ) := by
          simpa [Nat.cast_add, Nat.cast_one] using hlt_N1
        exact Real.rpow_lt_rpow_of_neg (by positivity) hcast hneg_inv
      have hhigh : ε ≤ (N : ℝ) ^ (-1 / b) := by
        have h1 : (ε ^ (-b)) ^ (-1 / b) = ε := by
          rw [← Real.rpow_mul hε0.le]
          have hmul : -b * (-1 / b) = 1 := by field_simp
          rw [hmul, Real.rpow_one]
        rw [← h1]
        exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hN1) hN_le hneg_inv.le
      rw [openSpanNumber_cantorGrowthMetricSpace hb hN1 hlow hhigh, ENat.toNat_natCast]
      have hpow_le : (2 ^ N : ℝ) ≤ (2 : ℝ) ^ (ε ^ (-b)) := by
        rw [← Real.rpow_natCast 2 N]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two hN_le
      have hlog_le : Real.log ((2 ^ N : ℕ) : ℝ) ≤ ε ^ (-b) * Real.log 2 := by
        calc
          Real.log ((2 ^ N : ℕ) : ℝ)
            = Real.log ((2 : ℝ) ^ N) := by norm_cast
          _ ≤ Real.log ((2 : ℝ) ^ (ε ^ (-b))) := Real.log_le_log (by positivity) hpow_le
          _ = ε ^ (-b) * Real.log 2 := Real.log_rpow zero_lt_two _
      have hprod_eq : ε ^ a * (ε ^ (-b) * Real.log 2) = Real.log 2 * ε ^ (a - b) := by
        rw [← mul_assoc, ← Real.rpow_add hε0, sub_eq_add_neg, mul_comm]
      exact (mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hε0.le a)).trans_eq hprod_eq
  refine le_antisymm hle ?_
  by_contra! hlt
  obtain ⟨a, _, ha_gt, ha_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  have ha_lt_b : a < b := (ENNReal.ofReal_lt_ofReal_iff hb).mp ha_lt
  have hlim := (@tendsto_rpow_mul_log_openSpanNumber_of_gt_coveringGrowthExponent
    (ℕ → Bool) m.toPseudoMetricSpace a ha_gt).2.2.2
  let εSeq : ℕ → ℝ := fun N ↦ ((N + 1 : ℕ) : ℝ) ^ (-1 / b)
  have hεSeq_pos : ∀ N : ℕ, 0 < εSeq N := fun N ↦ by dsimp [εSeq]; positivity
  have hεSeq_tendsto : Tendsto εSeq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nat_add_one_rpow_neg_div hb, Eventually.of_forall hεSeq_pos⟩
  have hseq_lim : Tendsto (fun N : ℕ ↦
      (εSeq N) ^ a * Real.log ((@openSpanNumber (ℕ → Bool) m.toPseudoMetricSpace (εSeq N)
        Set.univ).toNat : ℝ)) atTop (𝓝 0) :=
    hlim.comp hεSeq_tendsto
  have hlow_seq : ∀ N : ℕ, 1 ≤ N →
      (Real.log 2 / 2) * ((N + 1 : ℕ) : ℝ) ^ (1 - a / b) ≤
        (εSeq N) ^ a * Real.log ((@openSpanNumber (ℕ → Bool) m.toPseudoMetricSpace (εSeq N)
          Set.univ).toNat : ℝ) := by
    intro N hN1
    have hlow : ((N + 1 + 1 : ℕ) : ℝ) ^ (-1 / b) < εSeq N := by
      dsimp only [εSeq]
      refine Real.rpow_lt_rpow_of_neg (by positivity) ?_ (div_neg_of_neg_of_pos neg_one_lt_zero hb)
      exact_mod_cast Nat.lt_succ_self (N + 1)
    have hhigh : εSeq N ≤ ((N + 1 : ℕ) : ℝ) ^ (-1 / b) := le_rfl
    rw [openSpanNumber_cantorGrowthMetricSpace hb (by omega : 1 ≤ N + 1) hlow hhigh,
      ENat.toNat_natCast]
    have hlog_eq : Real.log ((2 ^ (N + 1) : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hpow_eq : (εSeq N) ^ a * ((N + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) ^ (1 - a / b) := by
      dsimp only [εSeq]
      rw [← Real.rpow_mul (by positivity), show (-1 / b) * a = -a / b by ring]
      nth_rw 2 [← Real.rpow_one (((N + 1 : ℕ) : ℝ))]
      rw [← Real.rpow_add (by positivity)]
      congr 1
      ring
    rw [hlog_eq, ← mul_assoc, hpow_eq]
    have hhalf : Real.log 2 / 2 ≤ Real.log 2 := half_le_self (Real.log_pos one_lt_two).le
    exact (mul_le_mul_of_nonneg_right hhalf (by positivity)).trans_eq (mul_comm _ _)
  have hdiv_tendsto : Tendsto (fun N : ℕ ↦ (Real.log 2 / 2) * ((N + 1 : ℕ) : ℝ) ^ (1 - a / b))
      atTop atTop := by
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hexp_pos : 0 < 1 - a / b := sub_pos.mpr ((div_lt_one hb).mpr ha_lt_b)
    have h2 := (tendsto_rpow_atTop hexp_pos).comp h1
    refine (Tendsto.const_mul_atTop (div_pos (Real.log_pos one_lt_two) zero_lt_two) h2).congr
      fun N ↦ ?_
    simp [Nat.cast_add, Nat.cast_one]
  have hbad : Tendsto (fun N : ℕ ↦
      (εSeq N) ^ a * Real.log ((@openSpanNumber (ℕ → Bool) m.toPseudoMetricSpace (εSeq N)
        Set.univ).toNat : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨1, hlow_seq⟩) hdiv_tendsto
  exact not_tendsto_atTop_of_tendsto_nhds hseq_lim hbad

end CantorGrowth

section Witnesses

/-- Positive witness: the compact unit interval `Set.Icc (0 : ℝ) 1` has tame growth of covering
numbers (since $S_\varepsilon([0, 1]) \le 1 / \varepsilon + 2$). -/
theorem hasTameCoveringGrowth_Icc_zero_one : HasTameCoveringGrowth (Set.Icc (0 : ℝ) 1) := by
  have htb : TotallyBounded (Set.univ : Set (Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ.totallyBounded
  refine ⟨⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩⟩, htb, fun a ha ↦ ?_⟩
  have hlim : Tendsto (fun ε : ℝ ↦ ε ^ a * Real.log (2 / ε + 2)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ ε ^ a * Real.log (4 / ε)) (𝓝[>] 0) (𝓝 0) := by
      have hlog4 : Tendsto (fun ε : ℝ ↦ ε ^ a * (Real.log 4 + Real.log ε⁻¹)) (𝓝[>] 0) (𝓝 0) := by
        have ha0 : Tendsto (fun ε : ℝ ↦ ε ^ a * Real.log 4) (𝓝[>] 0) (𝓝 0) := by
          simpa only [id_eq, zero_mul] using
            ((tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero ha).mul_const
              (Real.log 4)
        simpa only [mul_add, add_zero] using ha0.add (tendsto_rpow_mul_log_inv_nhdsGT_zero ha)
      refine hlog4.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [div_eq_mul_inv, Real.log_mul (by norm_num) (inv_ne_zero hε.ne')]
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hdiv_nn : 0 ≤ 2 / ε := div_nonneg zero_le_two hε.1.le
      exact mul_nonneg (Real.rpow_nonneg hε.1.le a) (Real.log_nonneg (by linarith))
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hε0 : 0 < ε := hε.1
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_)
        (Real.rpow_nonneg hε0.le a)
      rw [le_div_iff₀ hε0, add_mul, div_mul_cancel₀ _ hε0.ne']
      linarith [hε.1, hε.2]
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact mul_nonneg (Real.rpow_nonneg hε.le a) (log_openSpanNumber_nonneg hε)
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hε0 : 0 < ε := hε.1
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hε0.le a)
    let n : ℕ := Nat.floor (1 / ε) + 1
    let grid : Fin (n + 1) → Set.Icc (0 : ℝ) 1 := fun j ↦
      ⟨min 1 ((j : ℝ) * ε), le_min zero_le_one (by positivity), min_le_left _ _⟩
    let E : Finset (Set.Icc (0 : ℝ) 1) := Finset.univ.image grid
    have hE_span : IsOpenSpanning ε (Set.univ : Set (Set.Icc (0 : ℝ) 1)) (E : Set _) := by
      intro y _
      let j₀ : ℕ := min (Nat.floor ((y : ℝ) / ε)) n
      have hj₀_lt : j₀ < n + 1 := Nat.lt_succ_of_le (min_le_right _ _)
      refine ⟨grid ⟨j₀, hj₀_lt⟩,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
      change |(y : ℝ) - min 1 ((j₀ : ℝ) * ε)| < ε
      have hy0 : (0 : ℝ) ≤ y := y.property.1
      have hy1 : (y : ℝ) ≤ 1 := y.property.2
      rcases le_total (Nat.floor ((y : ℝ) / ε)) n with hle | hge
      · have hjeq : j₀ = Nat.floor ((y : ℝ) / ε) := min_eq_left hle
        have hfl_le : (j₀ : ℝ) ≤ (y : ℝ) / ε := hjeq ▸ Nat.floor_le (div_nonneg hy0 hε0.le)
        have hlt_fl : (y : ℝ) / ε < (j₀ : ℝ) + 1 := hjeq ▸ Nat.lt_floor_add_one _
        have hmul1 : (j₀ : ℝ) * ε ≤ y := (le_div_iff₀ hε0).mp hfl_le
        have hmul2 : (y : ℝ) < ((j₀ : ℝ) + 1) * ε := (div_lt_iff₀ hε0).mp hlt_fl
        rcases le_total 1 ((j₀ : ℝ) * ε) with h1le | hle1
        · rw [min_eq_left h1le, abs_sub_lt_iff]
          constructor <;> linarith
        · rw [min_eq_right hle1, abs_sub_lt_iff]
          constructor <;> linarith
      · have hjeq : j₀ = n := min_eq_right hge
        have h1_lt : 1 < (n : ℝ) * ε := by
          have hfl_lt : 1 / ε < (n : ℝ) := by
            simpa [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (1 / ε)
          exact (div_lt_iff₀ hε0).mp hfl_lt
        have hmin1 : min 1 ((j₀ : ℝ) * ε) = 1 := min_eq_left (hjeq ▸ h1_lt.le)
        have hn_le_fl : (n : ℝ) ≤ (Nat.floor ((y : ℝ) / ε) : ℝ) := by exact_mod_cast hge
        have hfl_le : (Nat.floor ((y : ℝ) / ε) : ℝ) ≤ (y : ℝ) / ε :=
          Nat.floor_le (div_nonneg hy0 hε0.le)
        have h1_le_y : 1 ≤ (y : ℝ) := by
          have := (le_div_iff₀ hε0).mp (hn_le_fl.trans hfl_le)
          linarith
        rw [hmin1, abs_sub_lt_iff]
        constructor <;> linarith
    have hspan_le : openSpanNumber ε (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ≤ (E.card : ℕ∞) :=
      (hE_span.openSpanNumber_le_encard (Set.subset_univ _)).trans_eq
        (Set.encard_coe_eq_coe_finsetCard E)
    have htoNat_le : (openSpanNumber ε (Set.univ : Set (Set.Icc (0 : ℝ) 1))).toNat ≤ n + 1 :=
      (ENat.toNat_le_of_le_natCast hspan_le).trans
        (Finset.card_image_le.trans_eq (by simp))
    have htoNat_pos : 0 < ((openSpanNumber ε (Set.univ : Set (Set.Icc (0 : ℝ) 1))).toNat : ℝ) := by
      have hge1 := one_le_openSpanNumber (Set.univ_nonempty (α := Set.Icc (0 : ℝ) 1)) hε0
      have hfin := openSpanNumber_ne_top_of_totallyBounded hε0 htb
      exact_mod_cast ENat.toNat_pos (ne_of_gt (zero_lt_one.trans_le hge1)) hfin
    have hreal_le : ((openSpanNumber ε (Set.univ : Set (Set.Icc (0 : ℝ) 1))).toNat : ℝ) ≤
        2 / ε + 2 := by
      have h1 : ((n + 1 : ℕ) : ℝ) ≤ 1 / ε + 2 := by
        have hfl : (Nat.floor (1 / ε) : ℝ) ≤ 1 / ε := Nat.floor_le (by positivity)
        dsimp only [n]
        push_cast
        linarith
      have h2 : 1 / ε + 2 ≤ 2 / ε + 2 := by
        have : 1 / ε ≤ 2 / ε := div_le_div_of_nonneg_right one_le_two hε0.le
        linarith
      exact (Nat.cast_le.mpr htoNat_le).trans (h1.trans h2)
    exact Real.log_le_log htoNat_pos hreal_le

/-- Negative witness: the unbounded real line `ℝ` does not have tame covering growth. -/
theorem not_hasTameCoveringGrowth_real : ¬ HasTameCoveringGrowth ℝ := by
  intro h
  have htb := h.totallyBounded
  have hne := openSpanNumber_ne_top_of_totallyBounded zero_lt_one htb
  exact hne openSpanNumber_univ_real_eq_top

end Witnesses

end PaperLib.Metric

end
