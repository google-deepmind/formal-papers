module

public import PaperLib.Dynamics.InfiniteDimensional.PullbackAttractor

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Restriction of Evolution Processes and Pullback Attractors to Closed Invariant Subsets

Restricting an evolution process $U(t, s) : H \to H$ ($s \le t$) on a metric space $H$ to a
forward-invariant subset $Y \subseteq H$ ($U(t, s)(Y) \subseteq Y$ for all $s \le t$) induces an
evolution process $U_Y$ on the induced metric subspace $Y$. When $U$ admits a compact
bounded-universe pullback attractor $A$ on $H$ and $Y$ is closed in $H$ (with no boundedness
assumption on $Y$, allowing positive cones and order intervals), compactness of $A(t)$ combines
with closedness of $Y$ to show that $A(t) \cap Y$ pullback attracts every past-bounded family in $Y$
for the subspace metric, yielding a unique compact bounded-universe pullback attractor $A_Y$ on $Y$
consisting of all past-bounded complete trajectories of $U$ confined to $Y$.

## Main declarations

- `Dynamics.Semigroup.restrictProcess`,
  `Dynamics.Semigroup.IsEvolutionProcess.restrictProcess`,
  `Dynamics.Semigroup.isCompleteProcessTrajectory_restrictProcess_iff`,
  `Dynamics.Semigroup.isPastBoundedFamily_image_val_iff`.
- `Dynamics.Semigroup.IsCompactPullbackAttractor.existsUnique_restrictProcess_of_isClosed`,
  `Dynamics.Semigroup.IsCompactPullbackAttractor.image_val_restrictProcess_subset_inter`,
  `Dynamics.Semigroup.IsCompactPullbackAttractor.image_val_restrictProcess_eq_trajectories`,
  `Dynamics.Semigroup.IsCompactPullbackAttractor.nonempty_restrictProcess_of_nonempty`,
  `Dynamics.Semigroup.IsCompactPullbackAttractor.exists_completeProcessTrajectory_mem_of_isClosed`.
- `Dynamics.Semigroup.mapsTo_Ici_zero_forcedLinearProcess_two_add_sin`,
  `Dynamics.Semigroup.existsUnique_isCompactPullbackAttractor_restrictProcess_Ici_zero_two_add_sin`,
  `Dynamics.Semigroup.not_exists_isCompactPullbackAttractor_restrictProcess_Ioi_zero`.

## References

* Flank D. M. Bezerra, Silvia Sastre-Gómez, *Non-autonomous problem for a $2m$-th order
  semilinear nonlocal parabolic equation*, arXiv:2507.20257 (2025) (source licensed under CC0
  1.0).
-/

public section

namespace Dynamics.Semigroup

/-! ### Subspace restriction of evolution processes -/

section SubspaceProcess

open Set

variable {H : Type*}

/-- Pointwise forward-invariance `MapsTo (U t s) Y Y` for $s \le t$ is equivalent to process
forward-invariance of the constant family $t \mapsto Y$. -/
theorem mapsTo_iff_isProcessForwardInvariant_const {U : ℝ → ℝ → H → H} {Y : Set H} :
    (∀ ⦃s t : ℝ⦄, s ≤ t → MapsTo (U t s) Y Y) ↔ IsProcessForwardInvariant U (fun _ ↦ Y) :=
  forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ mapsTo_iff_image_subset

/-- Restriction $U_Y : \mathbb{R} \to \mathbb{R} \to Y \to Y$ of a two-parameter family
$U : \mathbb{R} \to \mathbb{R} \to H \to H$ to a subset $Y \subseteq H$ satisfying
$U(t, s)(Y) \subseteq Y$ for all $s \le t$, extending by the identity when $t < s$. -/
@[expose] noncomputable def restrictProcess (U : ℝ → ℝ → H → H) {Y : Set H}
    (hY : ∀ ⦃s t : ℝ⦄, s ≤ t → MapsTo (U t s) Y Y) (t s : ℝ) (y : Y) : Y :=
  if h : s ≤ t then ⟨U t s y.val, hY h y.property⟩ else y

/-- Unfolding identity for `restrictProcess`. -/
lemma restrictProcess_def (U : ℝ → ℝ → H → H) {Y : Set H}
    (hY : ∀ ⦃s t : ℝ⦄, s ≤ t → MapsTo (U t s) Y Y) :
    restrictProcess U hY =
        fun t s y ↦ if h : s ≤ t then ⟨U t s y.val, hY h y.property⟩ else y := rfl

@[simp, grind =]
lemma coe_restrictProcess_of_le (U : ℝ → ℝ → H → H) {Y : Set H}
    (hY : ∀ ⦃s t : ℝ⦄, s ≤ t → MapsTo (U t s) Y Y) {s t : ℝ} (hst : s ≤ t) (y : Y) :
    (restrictProcess U hY t s y : H) = U t s y := by
  simp [restrictProcess_def, hst]

@[simp, grind =]
lemma restrictProcess_of_not_le (U : ℝ → ℝ → H → H) {Y : Set H}
    (hY : ∀ ⦃s t : ℝ⦄, s ≤ t → MapsTo (U t s) Y Y) {s t : ℝ} (hst : ¬ s ≤ t) (y : Y) :
    restrictProcess U hY t s y = y := by
  simp [restrictProcess_def, hst]

/-- Ambient image of `restrictProcess U hY t s '' S` for `s ≤ t`. -/
lemma image_val_image_restrictProcess_of_le (U : ℝ → ℝ → H → H) {Y : Set H}
    (hY : ∀ ⦃s t : ℝ⦄, s ≤ t → MapsTo (U t s) Y Y) {s t : ℝ} (hst : s ≤ t) (S : Set Y) :
    Subtype.val '' (restrictProcess U hY t s '' S) = U t s '' (Subtype.val '' S) := by
  ext z
  simp only [mem_image, exists_exists_and_eq_and, coe_restrictProcess_of_le U hY hst]

/-- A curve $\gamma_Y : \mathbb{R} \to Y$ is a complete process trajectory of `restrictProcess U hY`
if and only if $\iota_Y \circ \gamma_Y : \mathbb{R} \to H$ is a complete process trajectory of $U$.
-/
theorem isCompleteProcessTrajectory_restrictProcess_iff {U : ℝ → ℝ → H → H} {Y : Set H}
    (hY : ∀ ⦃s t : ℝ⦄, s ≤ t → MapsTo (U t s) Y Y) {γ : ℝ → Y} :
    IsCompleteProcessTrajectory (restrictProcess U hY) γ ↔
      IsCompleteProcessTrajectory U (fun r ↦ (γ r : H)) := by
  refine forall₂_congr fun s t ↦ imp_congr_right fun hst ↦ ?_
  rw [← Subtype.coe_inj, coe_restrictProcess_of_le U hY hst]

/-- For an evolution process $U$ on a topological space $H$ and a subset $Y \subseteq H$ satisfying
$U(t, s)(Y) \subseteq Y$ for all $s \le t$, `restrictProcess U hY` is an evolution process on the
subspace $Y$. -/
theorem IsEvolutionProcess.restrictProcess [TopologicalSpace H] {U : ℝ → ℝ → H → H}
    (hU : IsEvolutionProcess U) {Y : Set H}
    (hY : ∀ ⦃s t : ℝ⦄, s ≤ t → MapsTo (U t s) Y Y) :
    IsEvolutionProcess (Dynamics.Semigroup.restrictProcess U hY) := by
  refine ⟨fun t y ↦ Subtype.ext (by simp [hU.map_self]),
    fun s τ t hsτ hτt y ↦ Subtype.ext ?_, fun s t hst ↦ ?_⟩
  · rw [coe_restrictProcess_of_le U hY hτt, coe_restrictProcess_of_le U hY hsτ,
      coe_restrictProcess_of_le U hY (hsτ.trans hτt), hU.map_trans hsτ hτt]
  · have hfn : Dynamics.Semigroup.restrictProcess U hY t s =
        fun y : Y ↦ ⟨U t s y.val, hY hst y.property⟩ := by
      ext y; exact coe_restrictProcess_of_le U hY hst y
    rw [hfn]
    exact ((hU.continuous_map hst).comp continuous_subtypeVal).subtype_mk _

end SubspaceProcess

/-! ### Past-boundedness and restricted compact pullback attractors -/

section RestrictedPullbackAttractor

open Set Filter Topology Bornology Metric
open scoped ENNReal

variable {H : Type*}

private lemma isBounded_image_subtype_val_iff [PseudoMetricSpace H] {Y : Set H} {S : Set Y} :
    IsBounded (Subtype.val '' S) ↔ IsBounded S := by
  simp [Metric.isBounded_iff, Subtype.dist_eq]

/-- A subset family $D_Y : \mathbb{R} \to \mathcal{P}(Y)$ in a pseudometric subspace $Y \subseteq H$
is past-bounded in $Y$ if and only if $s \mapsto \iota_Y(D_Y(s))$ is past-bounded in $H$. -/
theorem isPastBoundedFamily_image_val_iff [PseudoMetricSpace H] {Y : Set H} {D : ℝ → Set Y} :
    IsPastBoundedFamily (fun s ↦ Subtype.val '' D s) ↔ IsPastBoundedFamily D := by
  refine forall_congr' fun t ↦ ?_
  rw [← image_iUnion₂, isBounded_image_subtype_val_iff]

variable [MetricSpace H]

private lemma pullbackAttracts_preimage_val_of_isClosed {U : ℝ → ℝ → H → H} {Y : Set H}
    (hY_closed : IsClosed Y) (hY : ∀ ⦃s t : ℝ⦄, s ≤ t → MapsTo (U t s) Y Y)
    {A : ℝ → Set H} (hA : IsCompactPullbackAttractor U A)
    {D : ℝ → Set Y} (hD : IsPastBoundedFamily D) :
    PullbackAttracts (restrictProcess U hY) (fun t ↦ Subtype.val ⁻¹' A t) D := by
  intro t
  have h_amb : Tendsto
      (fun τ : ℝ ↦ hausdorffESemidist (U t (t - τ) '' (Subtype.val '' D (t - τ))) (A t))
      atTop (𝓝 0) :=
    hA.pullbackAttracts (isPastBoundedFamily_image_val_iff.mpr hD) t
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_contra h_not
  rw [eventually_atTop] at h_not
  push Not at h_not
  have h_ex : ∀ n : ℕ, ∃ τ ≥ (n : ℝ), ∃ z ∈ D (t - τ),
      ε < infEDist (restrictProcess U hY t (t - τ) z) (Subtype.val ⁻¹' A t) := fun n ↦ by
    rcases h_not n with ⟨τ, hτn, hlt⟩
    rcases lt_hausdorffESemidist_iff.mp hlt with ⟨_, ⟨z, hz, rfl⟩, hinf⟩
    exact ⟨τ, hτn, z, hz, hinf⟩
  choose τ hτn z hz h_gt using h_ex
  have hτ0 : ∀ n, 0 ≤ τ n := fun n ↦ (Nat.cast_nonneg n).trans (hτn n)
  have hτ_top : Tendsto τ atTop atTop := tendsto_atTop_mono hτn tendsto_natCast_atTop_atTop
  let y : ℕ → Y := fun n ↦ restrictProcess U hY t (t - τ n) (z n)
  have hy_coe : ∀ n, (y n : H) = U t (t - τ n) (z n : H) :=
    fun n ↦ coe_restrictProcess_of_le U hY (sub_le_self t (hτ0 n)) (z n)
  have h_inf : Tendsto (fun n ↦ infEDist (y n : H) (A t)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h_amb.comp hτ_top)
      (fun _ ↦ zero_le) fun n ↦ by
        rw [hy_coe n]
        exact infEDist_le_hausdorffESemidist ⟨(z n : H), ⟨z n, hz n, rfl⟩, rfl⟩
  have hAt_ne : (A t).Nonempty := by
    rcases (ENNReal.tendsto_nhds_zero.mp h_inf (1 / 2) (by simp)).exists with ⟨n₀, hn₀⟩
    rcases infEDist_lt_iff.mp (hn₀.trans_lt (by norm_num : (1 / 2 : ℝ≥0∞) < 1)) with ⟨a₀, ha₀, _⟩
    exact ⟨a₀, ha₀⟩
  have h_choose : ∀ n : ℕ, ∃ a ∈ A t,
      edist (y n : H) a < infEDist (y n : H) (A t) + ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
    fun n ↦ infEDist_lt_iff.mp (ENNReal.lt_add_right (infEDist_ne_top hAt_ne)
      (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity))
  choose a ha_mem ha_edist using h_choose
  rcases (hA.isCompact t).isSeqCompact ha_mem with ⟨w, hwA, φ, hφ_mono, hφ_lim⟩
  have h0 : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
  have h_pen : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((φ k : ℝ) + 1))) atTop (𝓝 0) :=
    h0 ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
  have h_sum : Tendsto
      (fun k ↦ infEDist (y (φ k) : H) (A t) + ENNReal.ofReal (1 / ((φ k : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa using (h_inf.comp hφ_mono.tendsto_atTop).add h_pen
  have h_ya : Tendsto (fun k ↦ edist (y (φ k) : H) (a (φ k))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_sum
      (fun _ ↦ zero_le) (fun k ↦ (ha_edist (φ k)).le)
  have hy_lim : Tendsto (fun k ↦ (y (φ k) : H)) atTop (𝓝 w) :=
    EMetric.tendsto_nhds.mpr fun δ hδ ↦ by
      have hδ2 : (0 : ℝ≥0∞) < δ / 2 := ENNReal.half_pos hδ.ne'
      filter_upwards [ENNReal.tendsto_nhds_zero.mp h_ya (δ / 2) hδ2,
        EMetric.tendsto_nhds.mp hφ_lim (δ / 2) hδ2] with k hk₁ hk₂
      exact (edist_triangle _ _ _).trans_lt
        ((ENNReal.add_lt_add_of_le_of_lt (edist_ne_top (y (φ k) : H) (a (φ k))) hk₁ hk₂).trans_eq
          (ENNReal.add_halves δ))
  have hwY : w ∈ Y :=
      hY_closed.mem_of_tendsto hy_lim (Eventually.of_forall fun k ↦ (y (φ k)).property)
  let wY : Y := ⟨w, hwY⟩
  have hwY_mem : wY ∈ Subtype.val ⁻¹' A t := hwA
  rcases (EMetric.tendsto_nhds.mp hy_lim ε hε).exists with ⟨k, hk⟩
  have hk_sub : edist (y (φ k)) wY < ε := hk
  exact not_lt_of_ge (infEDist_le_edist_of_mem hwY_mem) (hk_sub.trans (h_gt (φ k)))

/-- **Existence and uniqueness of the restricted compact pullback attractor**: if an evolution
process $U$ on a metric space $H$ admits a compact bounded-universe pullback attractor $A$, and
$Y \subseteq H$ is closed (not necessarily bounded) and forward-invariant under $U$, then
`restrictProcess U hY` admits a unique compact bounded-universe pullback attractor on $Y$. -/
theorem IsCompactPullbackAttractor.existsUnique_restrictProcess_of_isClosed
    {U : ℝ → ℝ → H → H} (hU : IsEvolutionProcess U) {A : ℝ → Set H}
    (hA : IsCompactPullbackAttractor U A) {Y : Set H} (hY_closed : IsClosed Y)
    (hY : ∀ ⦃s t : ℝ⦄, s ≤ t → MapsTo (U t s) Y Y) :
    ∃! A_Y : ℝ → Set Y, IsCompactPullbackAttractor (restrictProcess U hY) A_Y := by
  let B_Y : ℝ → Set Y := fun t ↦ {y : Y | ∃ a ∈ A t, dist (y : H) a ≤ 1}
  let K_Y : ℝ → Set Y := fun t ↦ Subtype.val ⁻¹' A t
  have hB_bdd : IsPastBoundedFamily B_Y := fun t ↦ by
    rcases Metric.isBounded_iff.mp (hA.isPastBoundedFamily t) with ⟨C, hC⟩
    refine Metric.isBounded_iff.mpr ⟨C + 2, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    rcases mem_iUnion₂.mp hy₁ with ⟨s₁, hs₁, a₁, ha₁, hdy₁⟩
    rcases mem_iUnion₂.mp hy₂ with ⟨s₂, hs₂, a₂, ha₂, hdy₂⟩
    have ha : dist a₁ a₂ ≤ C :=
      hC (mem_iUnion₂.mpr ⟨s₁, hs₁, ha₁⟩) (mem_iUnion₂.mpr ⟨s₂, hs₂, ha₂⟩)
    have htri₁ : dist (y₁ : H) (y₂ : H) ≤ dist (y₁ : H) a₁ + dist a₁ (y₂ : H) :=
      dist_triangle (y₁ : H) a₁ (y₂ : H)
    have htri₂ : dist a₁ (y₂ : H) ≤ dist a₁ a₂ + dist a₂ (y₂ : H) :=
      dist_triangle a₁ a₂ (y₂ : H)
    rw [Subtype.dist_eq]
    linarith [dist_comm a₂ (y₂ : H)]
  have hB_abs : ∀ D : ℝ → Set Y, IsPastBoundedFamily D →
      PullbackAbsorbs (restrictProcess U hY) B_Y D := fun D hD t ↦ by
    have h_amb := hA.pullbackAttracts (isPastBoundedFamily_image_val_iff.mpr hD) t
    rcases eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp h_amb (1 / 2) (by simp)) with ⟨T, hT⟩
    refine ⟨max T 0, le_max_right T 0, fun τ hτ ↦ ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hτ0 : 0 ≤ τ := (le_max_right T 0).trans hτ
    have hle : hausdorffESemidist (U t (t - τ) '' (Subtype.val '' D (t - τ))) (A t) ≤ 1 / 2 :=
      hT τ ((le_max_left T 0).trans hτ)
    have hinf : infEDist (U t (t - τ) (z : H)) (A t) < ENNReal.ofReal 1 := by
      refine (infEDist_le_hausdorffESemidist (t := A t)
        (mem_image_of_mem (U t (t - τ)) (mem_image_of_mem Subtype.val hz))).trans_lt ?_
      exact hle.trans_lt (by norm_num)
    rcases infEDist_lt_iff.mp hinf with ⟨a, ha, hed⟩
    rw [edist_dist] at hed
    exact ⟨a, ha, by
      rw [coe_restrictProcess_of_le U hY (sub_le_self t hτ0)]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hed |>.le⟩
  have hK_cpt : ∀ t : ℝ, IsCompact (K_Y t) := fun t ↦ by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe]
    exact (hA.isCompact t).inter_left hY_closed
  exact existsUnique_isCompactPullbackAttractor (hU.restrictProcess hY) hB_bdd hB_abs hK_cpt
    (pullbackAttracts_preimage_val_of_isClosed hY_closed hY hA hB_bdd)

/-- **Trajectory characterization of the restricted pullback attractor**: for any compact
bounded-universe pullback attractor $A_Y$ of `restrictProcess U hY` on $Y \subseteq H$, its ambient
image $\iota_Y(A_Y(t))$ consists precisely of all evaluations $\gamma(t)$ of past-bounded complete
process trajectories $\gamma$ of $U$ with $\gamma(\mathbb{R}) \subseteq Y$. -/
theorem IsCompactPullbackAttractor.image_val_restrictProcess_eq_trajectories
    {U : ℝ → ℝ → H → H} (hU : IsEvolutionProcess U) {Y : Set H}
    (hY : ∀ ⦃s t : ℝ⦄, s ≤ t → MapsTo (U t s) Y Y) {A_Y : ℝ → Set Y}
    (hA_Y : IsCompactPullbackAttractor (restrictProcess U hY) A_Y) (t : ℝ) :
    Subtype.val '' A_Y t = {x : H | ∃ γ : ℝ → H,
      IsCompleteProcessTrajectory U γ ∧ IsPastBoundedFamily (fun r ↦ {γ r}) ∧
        (∀ r : ℝ, γ r ∈ Y) ∧ γ t = x} := by
  ext x
  rw [hA_Y.eq_pastBounded_completeTrajectories (hU.restrictProcess hY) t]
  constructor
  · rintro ⟨y, ⟨γ_Y, hγ_Y, hγ_bdd, rfl⟩, rfl⟩
    refine ⟨fun r ↦ (γ_Y r : H), (isCompleteProcessTrajectory_restrictProcess_iff hY).mp hγ_Y, ?_,
      fun r ↦ (γ_Y r).property, rfl⟩
    simpa [image_singleton] using isPastBoundedFamily_image_val_iff.mpr hγ_bdd
  · rintro ⟨γ, hγ, hγ_bdd, hγY, rfl⟩
    let γ_Y : ℝ → Y := fun r ↦ ⟨γ r, hγY r⟩
    refine ⟨γ_Y t, ⟨γ_Y, (isCompleteProcessTrajectory_restrictProcess_iff hY).mpr hγ, ?_, rfl⟩,
      rfl⟩
    refine isPastBoundedFamily_image_val_iff.mp ?_
    simpa [γ_Y, image_singleton] using hγ_bdd

/-- **Ambient fiber inclusion**: if $A$ is a compact bounded-universe pullback attractor of $U$ on
$H$ and $A_Y$ is a compact bounded-universe pullback attractor of `restrictProcess U hY` on
$Y \subseteq H$, then $\iota_Y(A_Y(t)) \subseteq A(t) \cap Y$ for every $t \in \mathbb{R}$. -/
theorem IsCompactPullbackAttractor.image_val_restrictProcess_subset_inter
    {U : ℝ → ℝ → H → H} (hU : IsEvolutionProcess U) {A : ℝ → Set H}
    (hA : IsCompactPullbackAttractor U A) {Y : Set H}
    (hY : ∀ ⦃s t : ℝ⦄, s ≤ t → MapsTo (U t s) Y Y) {A_Y : ℝ → Set Y}
    (hA_Y : IsCompactPullbackAttractor (restrictProcess U hY) A_Y) (t : ℝ) :
    Subtype.val '' A_Y t ⊆ A t ∩ Y := by
  rw [hA_Y.image_val_restrictProcess_eq_trajectories hU hY t,
    hA.eq_pastBounded_completeTrajectories hU t]
  rintro x ⟨γ, hγ, hγ_bdd, hγY, rfl⟩
  exact ⟨⟨γ, hγ, hγ_bdd, rfl⟩, hγY t⟩

/-- If $Y \subseteq H$ is nonempty, every fiber $A_Y(t)$ of a compact bounded-universe pullback
attractor $A_Y$ of `restrictProcess U hY` on $Y$ is nonempty. -/
theorem IsCompactPullbackAttractor.nonempty_restrictProcess_of_nonempty
    {U : ℝ → ℝ → H → H} {Y : Set H} (hY : ∀ ⦃s t : ℝ⦄, s ≤ t → MapsTo (U t s) Y Y)
    {A_Y : ℝ → Set Y} (hA_Y : IsCompactPullbackAttractor (restrictProcess U hY) A_Y)
    (hY_ne : Y.Nonempty) (t : ℝ) :
    (A_Y t).Nonempty := by
  rcases hY_ne with ⟨y₀, hy₀⟩
  let D : ℝ → Set Y := fun _ ↦ {⟨y₀, hy₀⟩}
  have hD : IsPastBoundedFamily D := isPastBoundedFamily_const_iff.mpr isBounded_singleton
  exact (hA_Y.pullbackAttracts hD).nonempty_of_frequently_nonempty
    (Eventually.frequently (Eventually.of_forall fun _ ↦ singleton_nonempty _))

/-- **Existence of a past-bounded complete trajectory inside a nonempty closed invariant subset**:
if an evolution process $U$ on a metric space $H$ admits a compact bounded-universe pullback
attractor $A$, and $Y \subseteq H$ is nonempty, closed, and forward-invariant under $U$, then there
exists a past-bounded complete process trajectory $\xi : \mathbb{R} \to H$ of $U$ satisfying
$\xi(r) \in A(r) \cap Y$ for all $r \in \mathbb{R}$. -/
theorem IsCompactPullbackAttractor.exists_completeProcessTrajectory_mem_of_isClosed
    {U : ℝ → ℝ → H → H} (hU : IsEvolutionProcess U) {A : ℝ → Set H}
    (hA : IsCompactPullbackAttractor U A) {Y : Set H} (hY_closed : IsClosed Y)
    (hY : ∀ ⦃s t : ℝ⦄, s ≤ t → MapsTo (U t s) Y Y) (hY_ne : Y.Nonempty) :
    ∃ ξ : ℝ → H, IsCompleteProcessTrajectory U ξ ∧
      IsPastBoundedFamily (fun r ↦ {ξ r}) ∧ ∀ r : ℝ, ξ r ∈ A r ∩ Y := by
  rcases hA.existsUnique_restrictProcess_of_isClosed hU hY_closed hY with ⟨A_Y, hA_Y, _⟩
  rcases hA_Y.nonempty_restrictProcess_of_nonempty hY hY_ne 0 with ⟨y₀, hy₀⟩
  rcases (isProcessStrictlyInvariant_iff_forall_exists_trajectory
    (hU.restrictProcess hY).map_self
    (fun _ _ _ hsτ hτt y ↦ (hU.restrictProcess hY).map_trans hsτ hτt y)).mp
    hA_Y.isProcessStrictlyInvariant 0 y₀ hy₀ with ⟨γ_Y, hγ_Y, _, hγ_mem⟩
  refine ⟨fun r ↦ (γ_Y r : H), (isCompleteProcessTrajectory_restrictProcess_iff hY).mp hγ_Y, ?_,
    fun r ↦ hA.image_val_restrictProcess_subset_inter hU hY hA_Y r ⟨γ_Y r, hγ_mem r, rfl⟩⟩
  have hγ_bdd : IsPastBoundedFamily (fun r ↦ {γ_Y r}) :=
    hA_Y.isPastBoundedFamily.mono fun r ↦ singleton_subset_iff.mpr (hγ_mem r)
  simpa [image_singleton] using isPastBoundedFamily_image_val_iff.mpr hγ_bdd

end RestrictedPullbackAttractor

/-! ### Unbounded closed cone witness and sharpness of closedness -/

section Witnesses

open Set Filter Topology Bornology Metric

/-- Forward invariance of the unbounded closed positive half-line $[0, \infty) \subseteq \mathbb{R}$
under the sinusoidally forced affine process `forcedLinearProcess 1 (fun t ↦ 2 + Real.sin t)`. -/
theorem mapsTo_Ici_zero_forcedLinearProcess_two_add_sin :
    ∀ ⦃s t : ℝ⦄, s ≤ t →
      MapsTo (forcedLinearProcess 1 (fun r : ℝ ↦ 2 + Real.sin r) t s)
        (Ici (0 : ℝ)) (Ici (0 : ℝ)) := by
  let g : ℝ → ℝ := fun r ↦ Real.exp r * (2 + Real.sin r)
  have hg_mono : Monotone g := by
    refine monotone_of_deriv_nonneg ?_ fun r ↦ ?_
    · exact Real.differentiable_exp.mul ((differentiable_const 2).add Real.differentiable_sin)
    · have hd : HasDerivAt g
          (Real.exp r * (2 + Real.sin r) + Real.exp r * Real.cos r) r :=
        (Real.hasDerivAt_exp r).mul ((Real.hasDerivAt_sin r).const_add 2)
      rw [hd.deriv]
      have hexp : 0 < Real.exp r := Real.exp_pos r
      nlinarith [Real.neg_one_le_sin r, Real.neg_one_le_cos r]
  intro s t hst x hx
  rw [mem_Ici] at hx ⊢
  rw [forcedLinearProcess_apply, smul_eq_mul]
  have hgs : Real.exp s * (2 + Real.sin s) ≤ Real.exp t * (2 + Real.sin t) := hg_mono hst
  have hshift : Real.exp (-1 * (t - s)) * (2 + Real.sin s) ≤ 2 + Real.sin t := by
    have hmul := mul_le_mul_of_nonneg_left hgs (Real.exp_pos (-t)).le
    have h1 : Real.exp (-t) * (Real.exp s * (2 + Real.sin s)) =
        Real.exp (-1 * (t - s)) * (2 + Real.sin s) := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    have h2 : Real.exp (-t) * (Real.exp t * (2 + Real.sin t)) = 2 + Real.sin t := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    linarith
  have hexp_pos : 0 ≤ Real.exp (-1 * (t - s)) := (Real.exp_pos _).le
  nlinarith

/-- **Unbounded closed cone witness**: the restriction of
`forcedLinearProcess 1 (fun t ↦ 2 + Real.sin t)` to the unbounded closed cone $[0, \infty)$ admits a
unique compact bounded-universe pullback attractor $A_Y$ whose ambient fiber is $\{2 + \sin t\}$. -/
theorem existsUnique_isCompactPullbackAttractor_restrictProcess_Ici_zero_two_add_sin :
    ∃! A_Y : ℝ → Set (Ici (0 : ℝ)),
      IsCompactPullbackAttractor
        (restrictProcess (forcedLinearProcess 1 (fun r : ℝ ↦ 2 + Real.sin r))
          mapsTo_Ici_zero_forcedLinearProcess_two_add_sin) A_Y ∧
        ∀ t : ℝ, Subtype.val '' A_Y t = {2 + Real.sin t} := by
  let uStar : ℝ → ℝ := fun r ↦ 2 + Real.sin r
  have hu_bdd : IsBounded (range uStar) := by
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := 3)).subset ?_
    rintro _ ⟨r, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Real.neg_one_le_sin r, Real.sin_le_one r]
  have hA : IsCompactPullbackAttractor (forcedLinearProcess 1 uStar) (fun t ↦ {uStar t}) :=
    isCompactPullbackAttractor_forcedLinearProcess zero_lt_one hu_bdd
  have hU : IsEvolutionProcess (forcedLinearProcess 1 uStar) :=
    isEvolutionProcess_forcedLinearProcess 1 uStar
  rcases hA.existsUnique_restrictProcess_of_isClosed hU isClosed_Ici
    mapsTo_Ici_zero_forcedLinearProcess_two_add_sin with ⟨A_Y, hA_Y, huniq⟩
  have h_eq : ∀ t : ℝ, Subtype.val '' A_Y t = {uStar t} := fun t ↦ by
    refine Subset.antisymm ?_ ?_
    · exact (hA.image_val_restrictProcess_subset_inter hU
        mapsTo_Ici_zero_forcedLinearProcess_two_add_sin hA_Y t).trans inter_subset_left
    · rw [singleton_subset_iff,
        hA_Y.image_val_restrictProcess_eq_trajectories hU
          mapsTo_Ici_zero_forcedLinearProcess_two_add_sin t]
      exact ⟨uStar, isCompleteProcessTrajectory_forcedLinearProcess_self 1 uStar,
        hA.isPastBoundedFamily, fun r ↦ by
          dsimp [uStar]; rw [mem_Ici]; linarith [Real.neg_one_le_sin r], rfl⟩
  exact ⟨A_Y, ⟨hA_Y, h_eq⟩, fun A' ⟨hA', _⟩ ↦ huniq A' hA'⟩

/-- Forward invariance of the open positive half-line $(0, \infty) \subseteq \mathbb{R}$ under the
contraction process `forcedLinearProcess 1 0`. -/
theorem mapsTo_Ioi_zero_forcedLinearProcess_zero :
    ∀ ⦃s t : ℝ⦄, s ≤ t →
      MapsTo (forcedLinearProcess 1 (fun _ : ℝ ↦ (0 : ℝ)) t s)
        (Ioi (0 : ℝ)) (Ioi (0 : ℝ)) := by
  intro s t _ x hx
  rw [mem_Ioi] at hx ⊢
  rw [forcedLinearProcess_apply, sub_zero, add_zero, smul_eq_mul]
  exact mul_pos (Real.exp_pos _) hx

/-- **Sharpness of closedness (`IsClosed Y`)**: although `forcedLinearProcess 1 0` has the compact
bounded-universe pullback attractor $t \mapsto \{0\}$ on $\mathbb{R}$ and leaves the open ray
$Y = (0, \infty)$ forward-invariant, its restriction to $(0, \infty)$ admits **no** compact
bounded-universe pullback attractor. -/
theorem not_exists_isCompactPullbackAttractor_restrictProcess_Ioi_zero :
    ¬ ∃ A_Y : ℝ → Set (Ioi (0 : ℝ)),
      IsCompactPullbackAttractor
        (restrictProcess (forcedLinearProcess 1 (fun _ : ℝ ↦ (0 : ℝ)))
          mapsTo_Ioi_zero_forcedLinearProcess_zero) A_Y := by
  rintro ⟨A_Y, hA_Y⟩
  have hA : IsCompactPullbackAttractor (forcedLinearProcess 1 (fun _ : ℝ ↦ (0 : ℝ)))
      (fun _ ↦ {(0 : ℝ)}) :=
    isCompactPullbackAttractor_forcedLinearProcess zero_lt_one
      (Metric.isBounded_iff.mpr ⟨0, by simp⟩)
  have hU : IsEvolutionProcess (forcedLinearProcess 1 (fun _ : ℝ ↦ (0 : ℝ))) :=
    isEvolutionProcess_forcedLinearProcess 1 _
  rcases hA_Y.nonempty_restrictProcess_of_nonempty mapsTo_Ioi_zero_forcedLinearProcess_zero
    ⟨1, zero_lt_one⟩ 0 with ⟨y, hy⟩
  have hsub := hA.image_val_restrictProcess_subset_inter hU
    mapsTo_Ioi_zero_forcedLinearProcess_zero hA_Y 0 ⟨y, hy, rfl⟩
  have hy0 : (y : ℝ) = 0 := mem_singleton_iff.mp hsub.1
  exact (mem_Ioi.mp y.property).ne' hy0

end Witnesses

end Dynamics.Semigroup
