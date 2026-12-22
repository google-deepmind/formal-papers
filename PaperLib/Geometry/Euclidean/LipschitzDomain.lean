module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Geometry.Euclidean.ConeProperty
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

/-!
# Euclidean Lipschitz Domains and Uniform Tube Chaining

Local Lipschitz epigraph charts on boundaries of subsets of real inner product spaces
(`HasLipschitzBoundary`), closure membership in local epigraph charts, compactness-based derivation
of the uniform `(θ, ε)`-cone property for bounded open Lipschitz domains in finite dimensions
(`HasLipschitzBoundary.hasUniformConeProperty`), uniform polygonal tube chaining for bounded
connected open domains with the uniform cone property (`exists_tubeChain_of_hasUniformConeProperty`)
and bounded connected open Lipschitz domains (`HasLipschitzBoundary.exists_tubeChain`), canonical
bridges from `Set.IsLipschitzDomain`, `Set.IsLipschitzDomainWith`, and
`MeasureTheory.IsBoundedLipschitzDomain` to `EuclideanGeometry.HasLipschitzBoundary`, together with
positive (open balls) and negative (planar quadratic cusp) witnesses.

## Main declarations
- `EuclideanGeometry.HasLipschitzBoundary`: local Lipschitz graph boundary predicate on subsets of a
  real inner product space `V` (without completeness or finite-dimensionality assumptions).
- `EuclideanGeometry.hasLipschitzBoundary_def`, `EuclideanGeometry.hasLipschitzBoundary_iff`,
  `EuclideanGeometry.HasLipschitzBoundary.exists_chart`,
  `EuclideanGeometry.HasLipschitzBoundary.closure_mem_epigraph`: unfolding, chart extraction, and
  nonstrict epigraph inequality on `closure Ω`.
- `EuclideanGeometry.HasLipschitzBoundary.hasUniformConeProperty`: every bounded open set with
  Lipschitz boundary in a finite-dimensional real inner product space satisfies
  `HasUniformConeProperty Ω θ ε` for some `θ, ε`.
- `EuclideanGeometry.exists_tubeChain_of_hasUniformConeProperty`: uniform `N₀`-segment interior tube
  chaining between arbitrary boundary/closure points `x₀, y₀ ∈ closure Ω` (`x₀ ≠ y₀`) at scale
  `α ∈ (0, 1]` for bounded connected open uniform-cone domains in finite dimensions.
- `EuclideanGeometry.HasLipschitzBoundary.exists_tubeChain`: uniform tube chaining for bounded
  connected open domains with Lipschitz boundary.
- `EuclideanGeometry.hasLipschitzBoundary_ball`,
  `EuclideanGeometry.not_hasLipschitzBoundary_quadraticCusp`,
  `EuclideanGeometry.exists_tubeChain_ball_euclideanSpace_fin_two`: positive witness for arbitrary
  open balls `Metric.ball c R` (`R > 0`), negative witness for `quadraticCusp`, and joint
  tube-chaining witness on `EuclideanSpace ℝ (Fin 2)`.
- `Set.IsLipschitzDomain.hasLipschitzBoundary`,
  `Set.IsLipschitzDomainWith.hasLipschitzBoundary_preimage`,
  `MeasureTheory.HasLipschitzBoundary.euclideanHasLipschitzBoundary`,
  `MeasureTheory.IsBoundedLipschitzDomain.euclideanHasLipschitzBoundary`: bridges from upstream
  Sobolev and Maxwell boundary-chart Lipschitz domain predicates to
  `EuclideanGeometry.HasLipschitzBoundary`.

## References

* Gennaro Auricchio, Marco Veneroni, *On the Structure of Optimal Transportation Plans between
  Discrete Measures*, arXiv:2104.13106 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace NNReal

namespace EuclideanGeometry

section LipschitzBoundary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A subset `Ω` of a real inner product space `V` has Lipschitz boundary if every frontier point
`x₀ ∈ frontier Ω` admits a unit vector `u` (`‖u‖ = 1`), cylinder dimensions `r, h > 0`, and a
Lipschitz function `γ : V → ℝ` with Lipschitz constant `M` such that within the open cylinder
`‖orthComplProj u (y - x₀)‖ < r` and `|⟪u, y - x₀⟫_ℝ| < h`, membership `y ∈ Ω` coincides with the
strict epigraph inequality `γ (orthComplProj u (y - x₀)) < ⟪u, y - x₀⟫_ℝ`. -/
def HasLipschitzBoundary (Ω : Set V) : Prop :=
  ∀ x₀ ∈ frontier Ω,
    ∃ (u : V) (_ : ‖u‖ = 1) (r h : ℝ) (_ : 0 < r) (_ : 0 < h)
      (M : ℝ≥0) (γ : V → ℝ),
      LipschitzWith M γ ∧
      ∀ y : V, ‖orthComplProj u (y - x₀)‖ < r → |⟪u, y - x₀⟫_ℝ| < h →
        (y ∈ Ω ↔ γ (orthComplProj u (y - x₀)) < ⟪u, y - x₀⟫_ℝ)

/-- Definitional unfolding of `EuclideanGeometry.HasLipschitzBoundary`. -/
theorem hasLipschitzBoundary_def (Ω : Set V) :
    HasLipschitzBoundary Ω =
      (∀ x₀ ∈ frontier Ω,
        ∃ (u : V) (_ : ‖u‖ = 1) (r h : ℝ) (_ : 0 < r) (_ : 0 < h)
          (M : ℝ≥0) (γ : V → ℝ),
          LipschitzWith M γ ∧
          ∀ y : V, ‖orthComplProj u (y - x₀)‖ < r → |⟪u, y - x₀⟫_ℝ| < h →
            (y ∈ Ω ↔ γ (orthComplProj u (y - x₀)) < ⟪u, y - x₀⟫_ℝ)) := by
  rfl

/-- Equivalence unfolding of `EuclideanGeometry.HasLipschitzBoundary`. -/
@[simp, grind =]
theorem hasLipschitzBoundary_iff {Ω : Set V} :
    HasLipschitzBoundary Ω ↔
      ∀ x₀ ∈ frontier Ω,
        ∃ (u : V) (_ : ‖u‖ = 1) (r h : ℝ) (_ : 0 < r) (_ : 0 < h)
          (M : ℝ≥0) (γ : V → ℝ),
          LipschitzWith M γ ∧
          ∀ y : V, ‖orthComplProj u (y - x₀)‖ < r → |⟪u, y - x₀⟫_ℝ| < h →
            (y ∈ Ω ↔ γ (orthComplProj u (y - x₀)) < ⟪u, y - x₀⟫_ℝ) := by
  rfl

/-- Chart extraction at a boundary point `x₀ ∈ frontier Ω` from `HasLipschitzBoundary Ω`. -/
theorem HasLipschitzBoundary.exists_chart {Ω : Set V} (hΩ : HasLipschitzBoundary Ω)
    {x₀ : V} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ (u : V) (_ : ‖u‖ = 1) (r h : ℝ) (_ : 0 < r) (_ : 0 < h)
      (M : ℝ≥0) (γ : V → ℝ),
      LipschitzWith M γ ∧
      ∀ y : V, ‖orthComplProj u (y - x₀)‖ < r → |⟪u, y - x₀⟫_ℝ| < h →
        (y ∈ Ω ↔ γ (orthComplProj u (y - x₀)) < ⟪u, y - x₀⟫_ℝ) :=
  hΩ x₀ hx₀

/-- Any point `y ∈ closure Ω` lying in a continuous local epigraph chart cylinder satisfies the
nonstrict epigraph inequality `γ (orthComplProj u (y - x₀)) ≤ ⟪u, y - x₀⟫_ℝ`. -/
theorem HasLipschitzBoundary.closure_mem_epigraph
    {Ω : Set V} {x₀ u : V} {r h : ℝ} {γ : V → ℝ} (hγ : Continuous γ)
    (hchart : ∀ y : V, ‖orthComplProj u (y - x₀)‖ < r → |⟪u, y - x₀⟫_ℝ| < h →
      (y ∈ Ω ↔ γ (orthComplProj u (y - x₀)) < ⟪u, y - x₀⟫_ℝ))
    {y : V} (hy_cl : y ∈ closure Ω) (hy_orth : ‖orthComplProj u (y - x₀)‖ < r)
    (hy_ax : |⟪u, y - x₀⟫_ℝ| < h) :
    γ (orthComplProj u (y - x₀)) ≤ ⟪u, y - x₀⟫_ℝ := by
  by_contra! hlt
  let U : Set V :=
    {z : V | ‖orthComplProj u (z - x₀)‖ < r ∧ |⟪u, z - x₀⟫_ℝ| < h ∧
      ⟪u, z - x₀⟫_ℝ < γ (orthComplProj u (z - x₀))}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {z : V | ‖orthComplProj u (z - x₀)‖ < r} :=
      isOpen_lt (by fun_prop) continuous_const
    have h2 : IsOpen {z : V | |⟪u, z - x₀⟫_ℝ| < h} :=
      isOpen_lt (by fun_prop) continuous_const
    have h3 : IsOpen {z : V | ⟪u, z - x₀⟫_ℝ < γ (orthComplProj u (z - x₀))} :=
      isOpen_lt (by fun_prop) (hγ.comp (by fun_prop))
    rw [show U = ({z : V | ‖orthComplProj u (z - x₀)‖ < r} ∩
        {z : V | |⟪u, z - x₀⟫_ℝ| < h}) ∩
        {z : V | ⟪u, z - x₀⟫_ℝ < γ (orthComplProj u (z - x₀))} by ext z; simp [U, and_assoc]]
    exact (h1.inter h2).inter h3
  obtain ⟨w, hwU, hwΩ⟩ := mem_closure_iff.mp hy_cl U hU_open ⟨hy_orth, hy_ax, hlt⟩
  have hmem := (hchart w hwU.1 hwU.2.1).mp hwΩ
  linarith [hwU.2.2]

private lemma mem_chart_cylinder_of_mem_ball
    {z u : V} (hu : ‖u‖ = 1) {r h ρ : ℝ} (hρr : ρ ≤ r) (hρh : ρ ≤ h)
    {p : V} (hp : p ∈ Metric.ball z ρ) :
    ‖orthComplProj u (p - z)‖ < r ∧ |⟪u, p - z⟫_ℝ| < h := by
  rw [Metric.mem_ball, dist_eq_norm] at hp
  refine ⟨(norm_orthComplProj_apply_le u (p - z)).trans_lt (hp.trans_le hρr), ?_⟩
  have hinner : |⟪u, p - z⟫_ℝ| ≤ ‖p - z‖ := by
    simpa [hu, one_mul] using abs_real_inner_le_norm u (p - z)
  exact hinner.trans_lt (hp.trans_le hρh)

private lemma puncturedTruncatedCone_subset_of_chart_ball
    {Ω : Set V} {z u : V} (hu : ‖u‖ = 1) {r h ρ : ℝ} (hρr : ρ ≤ r) (hρh : ρ ≤ h)
    {M M_max : ℝ≥0} (hM : M ≤ M_max) {γ : V → ℝ} (hγ : LipschitzWith M γ)
    (hchart : ∀ w : V, ‖orthComplProj u (w - z)‖ < r → |⟪u, w - z⟫_ℝ| < h →
      (w ∈ Ω ↔ γ (orthComplProj u (w - z)) < ⟪u, w - z⟫_ℝ))
    {y : V} {ε : ℝ} (hball_sub : Metric.ball y (2 * ε) ⊆ Metric.ball z ρ)
    {x : V} (hx_cl : x ∈ closure Ω) (hx_ball : x ∈ Metric.ball y ε) :
    puncturedTruncatedCone x u (Real.arctan (1 / ((M_max : ℝ) + 1))) ε ⊆ Ω := by
  set θ : ℝ := Real.arctan (1 / ((M_max : ℝ) + 1))
  have hθ : θ ∈ Set.Ioo 0 (Real.pi / 2) := by
    refine ⟨?_, Real.arctan_lt_pi_div_two _⟩
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono (by positivity)
  have hx_ball2 : x ∈ Metric.ball z ρ :=
    hball_sub (Metric.ball_subset_ball
      (by linarith [dist_nonneg.trans_lt (Metric.mem_ball.mp hx_ball)]) hx_ball)
  obtain ⟨hx_orth, hx_ax⟩ := mem_chart_cylinder_of_mem_ball hu hρr hρh hx_ball2
  have hx_epi : γ (orthComplProj u (x - z)) ≤ ⟪u, x - z⟫_ℝ :=
    HasLipschitzBoundary.closure_mem_epigraph hγ.continuous hchart hx_cl hx_orth hx_ax
  intro w hw
  rcases mem_puncturedTruncatedCone_iff.mp hw with ⟨_, hw_dist, hw_cone⟩
  have hw_ball2 : w ∈ Metric.ball z ρ := by
    apply hball_sub
    rw [Metric.mem_ball] at hx_ball ⊢
    have htri : dist w y ≤ ‖w - x‖ + dist x y := by
      simpa [dist_eq_norm] using dist_triangle w x y
    linarith
  obtain ⟨hw_orth, hw_ax⟩ := mem_chart_cylinder_of_mem_ball hu hρr hρh hw_ball2
  obtain ⟨hinner_pos, horth_lt⟩ := (norm_mul_cos_lt_inner_iff hu hθ (w - x)).mp hw_cone
  rw [Real.tan_arctan] at horth_lt
  have hdiff_γ :
      γ (orthComplProj u (w - z)) - γ (orthComplProj u (x - z)) ≤
        (M : ℝ) * ‖orthComplProj u (w - x)‖ := by
    have h1 := le_abs_self (γ (orthComplProj u (w - z)) - γ (orthComplProj u (x - z)))
    have h2 : |γ (orthComplProj u (w - z)) - γ (orthComplProj u (x - z))| ≤
        (M : ℝ) * dist (orthComplProj u (w - z)) (orthComplProj u (x - z)) := by
      simpa [Real.dist_eq] using hγ.dist_le_mul (orthComplProj u (w - z)) (orthComplProj u (x - z))
    have h3 : dist (orthComplProj u (w - z)) (orthComplProj u (x - z)) =
        ‖orthComplProj u (w - x)‖ := by
      rw [dist_eq_norm, ← map_sub, sub_sub_sub_cancel_right]
    exact h1.trans (h2.trans_eq (by rw [h3]))
  have hM_le : (M : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast hM
  have hstep1 : (M : ℝ) * ‖orthComplProj u (w - x)‖ ≤
      ((M_max : ℝ) + 1) * ‖orthComplProj u (w - x)‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hstep2 : ((M_max : ℝ) + 1) * ‖orthComplProj u (w - x)‖ < ⟪u, w - x⟫_ℝ := by
    have hmul := mul_lt_mul_of_pos_left horth_lt (by positivity : (0 : ℝ) < (M_max : ℝ) + 1)
    have hne : (M_max : ℝ) + 1 ≠ 0 := by positivity
    simpa [mul_assoc, hne] using hmul
  have hinner_split : ⟪u, w - z⟫_ℝ = ⟪u, x - z⟫_ℝ + ⟪u, w - x⟫_ℝ := by
    rw [show w - z = (x - z) + (w - x) by abel, inner_add_right]
  exact (hchart w hw_orth hw_ax).mpr (by linarith)

end LipschitzBoundary

/-- Every bounded open subset `Ω` with Lipschitz boundary (`HasLipschitzBoundary Ω`) in a
finite-dimensional real inner product space `V` satisfies the uniform `(θ, ε)`-cone property for
some `θ, ε`. -/
theorem HasLipschitzBoundary.hasUniformConeProperty
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Set V} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_lip : HasLipschitzBoundary Ω) :
    ∃ θ ε : ℝ, HasUniformConeProperty Ω θ ε := by
  by_cases hfr_empty : frontier Ω = ∅
  · refine ⟨Real.pi / 4, 1, hasUniformConeProperty_iff.mpr
      ⟨by positivity, by linarith [Real.pi_pos], zero_lt_one, fun y hy ↦ ?_⟩⟩
    simp [hfr_empty] at hy
  · have hfr_ne : (frontier Ω).Nonempty := Set.ne_empty_iff_nonempty.mp hfr_empty
    have hfr_sub : frontier Ω ⊆ closure Ω := by
      rw [hΩ_open.frontier_eq]
      exact Set.sdiff_subset
    have hfr_compact : IsCompact (frontier Ω) :=
      hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier hfr_sub
    have hcharts_sub : ∀ z : frontier Ω,
        ∃ (u : V) (_ : ‖u‖ = 1) (r h : ℝ) (_ : 0 < r) (_ : 0 < h)
          (M : ℝ≥0) (γ : V → ℝ),
          LipschitzWith M γ ∧
          ∀ y : V, ‖orthComplProj u (y - z.val)‖ < r → |⟪u, y - z.val⟫_ℝ| < h →
            (y ∈ Ω ↔ γ (orthComplProj u (y - z.val)) < ⟪u, y - z.val⟫_ℝ) :=
      fun z ↦ hΩ_lip.exists_chart z.property
    classical
    choose u hu r h hr hh M γ hγ hchart using hcharts_sub
    let ρ : frontier Ω → ℝ := fun z ↦ min (r z / 2) (h z / 2)
    have hρ_pos : ∀ z : frontier Ω, 0 < ρ z := fun z ↦ lt_min (half_pos (hr z)) (half_pos (hh z))
    have hcov : frontier Ω ⊆ ⋃ z : frontier Ω, Metric.ball z.val (ρ z / 2) := fun y hy ↦
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hρ_pos ⟨y, hy⟩))⟩
    obtain ⟨t, ht_cov⟩ := hfr_compact.elim_finite_subcover
      (fun z : frontier Ω ↦ Metric.ball z.val (ρ z / 2)) (fun _ ↦ Metric.isOpen_ball) hcov
    have ht_ne : t.Nonempty := by
      rcases hfr_ne with ⟨y₀, hy₀⟩
      have hy₀_mem := ht_cov hy₀
      simp only [Set.mem_iUnion, exists_prop] at hy₀_mem
      exact ⟨hy₀_mem.choose, hy₀_mem.choose_spec.1⟩
    set M_max : ℝ≥0 := t.sup' ht_ne M
    set θ : ℝ := Real.arctan (1 / ((M_max : ℝ) + 1))
    have hθ_pos : 0 < θ := by
      rw [← Real.arctan_zero]
      exact Real.arctan_strictMono (by positivity)
    have hθ_lt : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have ht_cov' : frontier Ω ⊆ ⋃ z : t, Metric.ball z.val.val (ρ z.val / 2) := by
      intro y hy
      have hy' := ht_cov hy
      simp only [Set.mem_iUnion, exists_prop] at hy' ⊢
      obtain ⟨z, hzt, hzb⟩ := hy'
      exact ⟨⟨z, hzt⟩, hzb⟩
    obtain ⟨ε_cov, hε_cov_pos, hleb⟩ :=
      lebesgue_number_lemma_of_metric hfr_compact (fun _ : t ↦ Metric.isOpen_ball) ht_cov'
    set ε : ℝ := ε_cov / 2
    have hε_pos : 0 < ε := half_pos hε_cov_pos
    refine ⟨θ, ε, hasUniformConeProperty_iff.mpr ⟨hθ_pos, hθ_lt, hε_pos, fun y hy ↦ ?_⟩⟩
    obtain ⟨⟨z, hzt⟩, hball_cov⟩ := hleb y hy
    have hball_sub : Metric.ball y (2 * ε) ⊆ Metric.ball z.val (ρ z) := by
      have h2ε : 2 * ε = ε_cov := by dsimp [ε]; ring
      rw [h2ε]
      exact hball_cov.trans (Metric.ball_subset_ball (half_le_self (hρ_pos z).le))
    have hρr : ρ z ≤ r z := (min_le_left _ _).trans (half_le_self (hr z).le)
    have hρh : ρ z ≤ h z := (min_le_right _ _).trans (half_le_self (hh z).le)
    refine ⟨u z, hu z, fun x ⟨hx_cl, hx_ball⟩ ↦ ?_⟩
    exact puncturedTruncatedCone_subset_of_chart_ball (hu z) hρr hρh
      (Finset.le_sup' M hzt) (hγ z) (hchart z) hball_sub hx_cl hx_ball

section TubeChaining

private def chainAppend {V : Type*} {m₁ m₂ : ℕ}
    (q₁ : Fin (m₁ + 1) → V) (q₂ : Fin (m₂ + 1) → V) : Fin (m₁ + m₂ + 1) → V :=
  fun i ↦ if h : (i : ℕ) ≤ m₁ then q₁ ⟨i, Nat.lt_succ_of_le h⟩ else q₂ ⟨i - m₁, by omega⟩

private lemma chainAppend_zero {V : Type*} {m₁ m₂ : ℕ}
    (q₁ : Fin (m₁ + 1) → V) (q₂ : Fin (m₂ + 1) → V) :
    chainAppend q₁ q₂ 0 = q₁ 0 := by
  simp [chainAppend]

private lemma chainAppend_last {V : Type*} {m₁ m₂ : ℕ} (hm₂ : 1 ≤ m₂)
    (q₁ : Fin (m₁ + 1) → V) (q₂ : Fin (m₂ + 1) → V) :
    chainAppend q₁ q₂ ⟨m₁ + m₂, Nat.lt_succ_self (m₁ + m₂)⟩ =
      q₂ ⟨m₂, Nat.lt_succ_self m₂⟩ := by
  have hnot : ¬ (m₁ + m₂ ≤ m₁) := by omega
  simp [chainAppend, hnot]

private lemma chainAppend_seg {V : Type*} {m₁ m₂ : ℕ}
    {q₁ : Fin (m₁ + 1) → V} {q₂ : Fin (m₂ + 1) → V}
    (hjoin : q₁ ⟨m₁, Nat.lt_succ_self m₁⟩ = q₂ 0) :
    (∀ k : Fin m₁,
      chainAppend q₁ q₂ (k.castAdd m₂).castSucc = q₁ k.castSucc ∧
        chainAppend q₁ q₂ (k.castAdd m₂).succ = q₁ k.succ) ∧
    (∀ k : Fin m₂,
      chainAppend q₁ q₂ (k.natAdd m₁).castSucc = q₂ k.castSucc ∧
        chainAppend q₁ q₂ (k.natAdd m₁).succ = q₂ k.succ) := by
  constructor
  · intro k
    have h1 : ((k.castAdd m₂).castSucc : ℕ) ≤ m₁ := by simp
    have h2 : ((k.castAdd m₂).succ : ℕ) ≤ m₁ := by simp
    simp only [chainAppend, h1, ↓reduceDIte, h2]
    exact ⟨congrArg q₁ (by ext; simp), congrArg q₁ (by ext; simp)⟩
  · intro k
    have h2 : ¬ ((k.natAdd m₁).succ : ℕ) ≤ m₁ := by simp
    refine ⟨?_, ?_⟩
    · by_cases hk : (k : ℕ) = 0
      · have h1 : ((k.natAdd m₁).castSucc : ℕ) ≤ m₁ := by simp [hk]
        simp only [chainAppend, h1, ↓reduceDIte]
        have hidx1 : (⟨((k.natAdd m₁).castSucc : ℕ), Nat.lt_succ_of_le h1⟩ : Fin (m₁ + 1)) =
            ⟨m₁, Nat.lt_succ_self m₁⟩ := by ext; simp [hk]
        have hidx2 : k.castSucc = 0 := by ext; simp [hk]
        rw [hidx1, hidx2, hjoin]
      · have h1 : ¬ ((k.natAdd m₁).castSucc : ℕ) ≤ m₁ := by simp; omega
        simp only [chainAppend, h1, ↓reduceDIte]
        congr 1; ext; simp
    · simp only [chainAppend, h2, ↓reduceDIte]
      congr 1; ext; simp; omega

private lemma chainAppend_sum_norm_sub {V : Type*} [NormedAddCommGroup V] {m₁ m₂ : ℕ}
    {q₁ : Fin (m₁ + 1) → V} {q₂ : Fin (m₂ + 1) → V}
    (hjoin : q₁ ⟨m₁, Nat.lt_succ_self m₁⟩ = q₂ 0) :
    (∑ k : Fin (m₁ + m₂), ‖chainAppend q₁ q₂ k.succ - chainAppend q₁ q₂ k.castSucc‖) =
      (∑ k : Fin m₁, ‖q₁ k.succ - q₁ k.castSucc‖) +
        (∑ k : Fin m₂, ‖q₂ k.succ - q₂ k.castSucc‖) := by
  rw [Fin.sum_univ_add]
  obtain ⟨hL, hR⟩ := chainAppend_seg hjoin
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [(hL k).1, (hL k).2]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [(hR k).1, (hR k).2]

private lemma chainAppend_tube {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Set V} {m₁ m₂ : ℕ} {q₁ : Fin (m₁ + 1) → V} {q₂ : Fin (m₂ + 1) → V}
    (hjoin : q₁ ⟨m₁, Nat.lt_succ_self m₁⟩ = q₂ 0) {r r₁ r₂ : ℝ} (hr₁ : r ≤ r₁) (hr₂ : r ≤ r₂)
    (ht₁ : ∀ k : Fin m₁, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Metric.ball ((1 - t) • q₁ k.castSucc + t • q₁ k.succ) r₁ ⊆ Ω)
    (ht₂ : ∀ k : Fin m₂, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Metric.ball ((1 - t) • q₂ k.castSucc + t • q₂ k.succ) r₂ ⊆ Ω) :
    ∀ k : Fin (m₁ + m₂), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Metric.ball ((1 - t) • chainAppend q₁ q₂ k.castSucc +
        t • chainAppend q₁ q₂ k.succ) r ⊆ Ω := by
  obtain ⟨hL, hR⟩ := chainAppend_seg hjoin
  intro k t ht
  by_cases hk : (k : ℕ) < m₁
  · let k' : Fin m₁ := ⟨k, hk⟩
    rw [← (by ext; rfl : k'.castAdd m₂ = k), (hL k').1, (hL k').2]
    exact (Metric.ball_subset_ball hr₁).trans (ht₁ k' t ht)
  · let k' : Fin m₂ := ⟨k - m₁, by omega⟩
    rw [← (by ext; simp [k']; omega : k'.natAdd m₁ = k), (hR k').1, (hR k').2]
    exact (Metric.ball_subset_ball hr₂).trans (ht₂ k' t ht)

private def chainReverse {V : Type*} {m : ℕ} (q : Fin (m + 1) → V) : Fin (m + 1) → V :=
  fun i ↦ q ⟨m - i, by omega⟩

private lemma chainReverse_zero {V : Type*} {m : ℕ} (q : Fin (m + 1) → V) :
    chainReverse q 0 = q ⟨m, Nat.lt_succ_self m⟩ := by
  simp [chainReverse]

private lemma chainReverse_last {V : Type*} {m : ℕ} (q : Fin (m + 1) → V) :
    chainReverse q ⟨m, Nat.lt_succ_self m⟩ = q 0 := by
  simp [chainReverse]

private lemma chainReverse_seg {V : Type*} {m : ℕ} (q : Fin (m + 1) → V) (k : Fin m) :
    chainReverse q k.castSucc = q k.rev.succ ∧ chainReverse q k.succ = q k.rev.castSucc :=
  ⟨congrArg q (by ext; simp [Fin.rev]; omega), congrArg q (by ext; simp [Fin.rev])⟩

private lemma chainReverse_sum_norm_sub {V : Type*} [NormedAddCommGroup V] {m : ℕ}
    (q : Fin (m + 1) → V) :
    (∑ k : Fin m, ‖chainReverse q k.succ - chainReverse q k.castSucc‖) =
      ∑ k : Fin m, ‖q k.succ - q k.castSucc‖ := by
  have hterm : ∀ k : Fin m,
      ‖chainReverse q k.succ - chainReverse q k.castSucc‖ =
        ‖q k.rev.succ - q k.rev.castSucc‖ := fun k ↦ by
    rw [(chainReverse_seg q k).1, (chainReverse_seg q k).2, norm_sub_rev]
  simp_rw [hterm]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl

private lemma chainReverse_tube {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Set V} {m : ℕ} {q : Fin (m + 1) → V} {r : ℝ}
    (ht : ∀ k : Fin m, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Metric.ball ((1 - t) • q k.castSucc + t • q k.succ) r ⊆ Ω) :
    ∀ k : Fin m, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Metric.ball ((1 - t) • chainReverse q k.castSucc +
        t • chainReverse q k.succ) r ⊆ Ω := by
  intro k t htm
  rw [(chainReverse_seg q k).1, (chainReverse_seg q k).2]
  have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr htm.2, sub_le_self 1 htm.1⟩
  have hconv : (1 - t) • q k.rev.succ + t • q k.rev.castSucc =
      (1 - (1 - t)) • q k.rev.castSucc + (1 - t) • q k.rev.succ := by
    rw [sub_sub_cancel, add_comm]
  rw [hconv]
  exact ht k.rev (1 - t) h1t

private lemma seg_tube_of_mem_closedBall {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Set V} {a b c : V} {ρ : ℝ} (hball : Metric.ball c ρ ⊆ Ω)
    (ha : a ∈ Metric.closedBall c (ρ / 2)) (hb : b ∈ Metric.closedBall c (ρ / 2)) :
    ∀ k : Fin 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Metric.ball ((1 - t) • ![a, b] k.castSucc + t • ![a, b] k.succ) (ρ / 2) ⊆ Ω := by
  intro k t ht w hw
  fin_cases k
  apply hball
  rw [Metric.mem_closedBall, dist_eq_norm] at ha hb
  rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
  have hw' : ‖w - ((1 - t) • a + t • b)‖ < ρ / 2 := by simpa [dist_eq_norm] using hw
  have hmid : ‖((1 - t) • a + t • b) - c‖ ≤ ρ / 2 := by
    have hsub : (1 - t) • a + t • b - c = (1 - t) • (a - c) + t • (b - c) := by
      rw [smul_sub, smul_sub]
      calc
        (1 - t) • a + t • b - c = (1 - t) • a + t • b - ((1 - t) • c + t • c) := by
          rw [← add_smul, sub_add_cancel, one_smul]
        _ = ((1 - t) • a - (1 - t) • c) + (t • b - t • c) := by abel
    rw [hsub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1]
    have h1 : (1 - t) * ‖a - c‖ ≤ (1 - t) * (ρ / 2) :=
      mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2)
    have h2 : t * ‖b - c‖ ≤ t * (ρ / 2) := mul_le_mul_of_nonneg_left hb ht.1
    linarith
  have htri : ‖w - c‖ ≤ ‖w - ((1 - t) • a + t • b)‖ + ‖((1 - t) • a + t • b) - c‖ := by
    simpa [dist_eq_norm] using dist_triangle w ((1 - t) • a + t • b) c
  linarith

private lemma exists_polygonal_tube_of_isConnected
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Set V} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {p q : V} (hp : p ∈ Ω) (hq : q ∈ Ω) :
    ∃ (m : ℕ) (γ : Fin (m + 1) → V) (r : ℝ),
      1 ≤ m ∧ 0 < r ∧ γ 0 = p ∧ γ ⟨m, Nat.lt_succ_self m⟩ = q ∧
      ∀ k : Fin m, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Metric.ball ((1 - t) • γ k.castSucc + t • γ k.succ) r ⊆ Ω := by
  classical
  let S : Set V :=
    {x ∈ Ω | ∃ (m : ℕ) (γ : Fin (m + 1) → V) (r : ℝ),
      1 ≤ m ∧ 0 < r ∧ γ 0 = p ∧ γ ⟨m, Nat.lt_succ_self m⟩ = x ∧
      ∀ k : Fin m, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Metric.ball ((1 - t) • γ k.castSucc + t • γ k.succ) r ⊆ Ω}
  have hp_S : p ∈ S := by
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hΩ_open p hp
    refine ⟨hp, 1, ![p, p], r / 2, le_rfl, half_pos hr_pos, rfl, rfl,
      seg_tube_of_mem_closedBall hr_ball
        (Metric.mem_closedBall_self (half_pos hr_pos).le)
        (Metric.mem_closedBall_self (half_pos hr_pos).le)⟩
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro x ⟨hxΩ, m, γ, r, hm, hr, h0, hm_end, htube⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hΩ_open x hxΩ
    refine ⟨ρ / 2, half_pos hρ, fun y hy ↦ ⟨hball (Metric.ball_subset_ball (by linarith) hy),
      m + 1, chainAppend γ ![x, y], min r (ρ / 2), by omega, lt_min hr (half_pos hρ),
      by rw [chainAppend_zero, h0], (chainAppend_last (le_rfl : 1 ≤ 1) γ ![x, y]).trans rfl,
      chainAppend_tube (hm_end.trans rfl) (min_le_left _ _) (min_le_right _ _) htube
        (seg_tube_of_mem_closedBall hball (Metric.mem_closedBall_self (half_pos hρ).le)
          (Metric.ball_subset_closedBall hy))⟩⟩
  have hCompl_open : IsOpen (Ω \ S) := by
    rw [Metric.isOpen_iff]
    intro x ⟨hxΩ, hx_not_S⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hΩ_open x hxΩ
    refine ⟨ρ / 2, half_pos hρ, fun y hy ↦ ⟨hball (Metric.ball_subset_ball (by linarith) hy), ?_⟩⟩
    rintro ⟨_, m, γ, r, hm, hr, h0, hm_end, htube⟩
    exact hx_not_S ⟨hxΩ, m + 1, chainAppend γ ![y, x], min r (ρ / 2), by omega,
      lt_min hr (half_pos hρ), by rw [chainAppend_zero, h0],
      (chainAppend_last (le_rfl : 1 ≤ 1) γ ![y, x]).trans rfl,
      chainAppend_tube (hm_end.trans rfl) (min_le_left _ _) (min_le_right _ _) htube
        (seg_tube_of_mem_closedBall hball (Metric.ball_subset_closedBall hy)
          (Metric.mem_closedBall_self (half_pos hρ).le))⟩
  have hsub_union : Ω ⊆ S ∪ (Ω \ S) := fun x hx ↦
    if hxS : x ∈ S then Or.inl hxS else Or.inr ⟨hx, hxS⟩
  rcases hΩ_conn.isPreconnected.subset_or_subset hS_open hCompl_open
      disjoint_sdiff_self_right hsub_union with hΩ_sub_S | hΩ_sub_C
  · exact (hΩ_sub_S hq).2
  · exact False.elim ((hΩ_sub_C hp).2 hp_S)

private lemma axial_segment_tube_subset
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Ω : Set V} {x u : V} (hu : ‖u‖ = 1) {θ ε a b r_rad : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (hcone : puncturedTruncatedCone x u θ ε ⊆ Ω)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ ε / 2) (hr : r_rad ≤ a * Real.sin θ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Metric.ball ((1 - t) • (x + a • u) + t • (x + b • u)) r_rad ⊆ Ω := by
  intro t ht
  set s : ℝ := (1 - t) * a + t * b
  have hs_ge : a ≤ s := by
    calc
      a = (1 - t) * a + t * a := by ring
      _ ≤ (1 - t) * a + t * b := by gcongr; exact ht.1
  have hs_le : s ≤ b := by
    calc
      (1 - t) * a + t * b ≤ (1 - t) * b + t * b := by gcongr; exact sub_nonneg.mpr ht.2
      _ = b := by ring
  have h2s_mem : 2 * s ∈ Set.Ioc 0 ε := ⟨by linarith, by linarith⟩
  have hcenter : (1 - t) • (x + a • u) + t • (x + b • u) = x + ((2 * s) / 2) • u := by
    rw [show (2 * s) / 2 = s by ring]
    dsimp [s]
    calc
      (1 - t) • (x + a • u) + t • (x + b • u)
          = ((1 - t) • x + t • x) + (((1 - t) * a) • u + (t * b) • u) := by
            rw [smul_add, smul_add, smul_smul, smul_smul]; abel
      _ = x + ((1 - t) * a + t * b) • u := by
            rw [← add_smul, sub_add_cancel, one_smul, ← add_smul]
  have hr_le : r_rad ≤ ((2 * s) / 2) * Real.sin θ := by
    rw [show (2 * s) / 2 = s by ring]
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
    exact hr.trans (mul_le_mul_of_nonneg_right hs_ge hsin_pos.le)
  rw [hcenter]
  exact (Metric.ball_subset_ball hr_le).trans
    ((ball_add_half_smul_subset_puncturedTruncatedCone_inter_ball x hu hθ h2s_mem).trans
      ((Set.inter_subset_left).trans hcone))

private lemma bridge_segment_tube_subset
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Ω : Set V} {x y u : V} (hu : ‖u‖ = 1) {θ ε d r_rad : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (hcone : puncturedTruncatedCone x u θ ε ⊆ Ω)
    (hd_pos : 0 < d) (hyx : ‖y - x‖ ≤ d)
    (h_eps : (4 / Real.tan θ + 6) * d < ε) (hr_le : r_rad ≤ (1 / 2) * d) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Metric.ball ((1 - t) • (x + ((4 / Real.tan θ + 4) * d) • u) +
        t • (y + ((4 / Real.tan θ + 4) * d) • u)) r_rad ⊆ Ω := by
  set k₀ : ℝ := 4 / Real.tan θ + 4
  have htan_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  have hk₀_gt : 4 < k₀ := by dsimp [k₀]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) htan_pos]
  intro t ht w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  set ζ : V := w - ((1 - t) • (x + (k₀ * d) • u) + t • (y + (k₀ * d) • u))
  have hζ_norm : ‖ζ‖ < (1 / 2) * d := hw.trans_le hr_le
  have hwx : w - x = (k₀ * d) • u + t • (y - x) + ζ := by
    have hmid : (1 - t) • (x + (k₀ * d) • u) + t • (y + (k₀ * d) • u) - x =
        (k₀ * d) • u + t • (y - x) := by
      rw [smul_add, smul_add]
      calc
        ((1 - t) • x + (1 - t) • ((k₀ * d) • u)) + (t • y + t • ((k₀ * d) • u)) - x
            = ((1 - t) • x + t • x) + t • (y - x) +
                ((1 - t) • ((k₀ * d) • u) + t • ((k₀ * d) • u)) - x := by
              rw [smul_sub]; abel
        _ = (k₀ * d) • u + t • (y - x) := by
              rw [← add_smul, ← add_smul, sub_add_cancel, one_smul, one_smul]; abel
    calc
      w - x = ((1 - t) • (x + (k₀ * d) • u) + t • (y + (k₀ * d) • u) - x) + ζ := by
        dsimp [ζ]; abel
      _ = (k₀ * d) • u + t • (y - x) + ζ := by rw [hmid]
  have hty_norm : ‖t • (y - x)‖ ≤ d := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left hyx ht.1).trans (mul_le_of_le_one_left hd_pos.le ht.2)
  have hnorm_u : ‖(k₀ * d) • u‖ = k₀ * d := by
    rw [norm_smul, Real.norm_of_nonneg (by nlinarith [hk₀_gt, hd_pos]), hu, mul_one]
  have hwx_lt_ε : ‖w - x‖ < ε := by
    have h1 : ‖w - x‖ ≤ ‖(k₀ * d) • u‖ + ‖t • (y - x)‖ + ‖ζ‖ := by
      rw [hwx]
      linarith [norm_add_le ((k₀ * d) • u + t • (y - x)) ζ,
        norm_add_le ((k₀ * d) • u) (t • (y - x))]
    have h2 : ‖(k₀ * d) • u‖ + ‖t • (y - x)‖ + ‖ζ‖ < (k₀ + 2) * d := by
      nlinarith [hnorm_u, hty_norm, hζ_norm, hd_pos]
    have h3 : (k₀ + 2) * d = (4 / Real.tan θ + 6) * d := by dsimp [k₀]; ring
    linarith [h1, h2, h3, h_eps]
  have hty_inner : |⟪u, t • (y - x)⟫_ℝ| ≤ d := by
    have h1 : |⟪u, t • (y - x)⟫_ℝ| ≤ ‖u‖ * ‖t • (y - x)‖ := abs_real_inner_le_norm _ _
    rw [hu, one_mul] at h1
    exact h1.trans hty_norm
  have hζ_inner : |⟪u, ζ⟫_ℝ| < (1 / 2) * d := by
    have h1 : |⟪u, ζ⟫_ℝ| ≤ ‖u‖ * ‖ζ‖ := abs_real_inner_le_norm _ _
    rw [hu, one_mul] at h1
    exact h1.trans_lt hζ_norm
  have hinner_gt : (4 / Real.tan θ + 5 / 2) * d < ⟪u, w - x⟫_ℝ := by
    rw [hwx, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    have h1 := (abs_le.mp hty_inner).1
    have h2 := (abs_lt.mp hζ_inner).1
    dsimp [k₀] at *; linarith
  have hinner_pos : 0 < ⟪u, w - x⟫_ℝ :=
    lt_trans (mul_pos (by positivity) hd_pos) hinner_gt
  have hwx_pos : 0 < ‖w - x‖ := by
    have h1 : ⟪u, w - x⟫_ℝ ≤ ‖u‖ * ‖w - x‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    rw [hu, one_mul] at h1
    exact hinner_pos.trans_le h1
  have horth_lt : ‖orthComplProj u (w - x)‖ < (3 / 2) * d := by
    have horth_eq : orthComplProj u (w - x) = orthComplProj u (t • (y - x) + ζ) := by
      rw [hwx, add_assoc, map_add, orthComplProj_smul_self, zero_add]
    rw [horth_eq]
    exact (norm_orthComplProj_apply_le u _).trans_lt
      ((norm_add_le _ _).trans_lt (by linarith [hty_norm, hζ_norm]))
  have hslope_lt : ‖orthComplProj u (w - x)‖ < Real.tan θ * ⟪u, w - x⟫_ℝ := by
    have hmul := mul_lt_mul_of_pos_left hinner_gt htan_pos
    have htan_ne : Real.tan θ ≠ 0 := htan_pos.ne'
    have hid : Real.tan θ * ((4 / Real.tan θ + 5 / 2) * d) = (4 + (5 / 2) * Real.tan θ) * d := by
      field_simp
    rw [hid] at hmul
    have h4 : (3 / 2) * d < (4 + (5 / 2) * Real.tan θ) * d := by nlinarith [hd_pos, htan_pos]
    linarith
  exact hcone (mem_puncturedTruncatedCone_iff.mpr
    ⟨hwx_pos, hwx_lt_ε, (norm_mul_cos_lt_inner_iff hu hθ (w - x)).mpr ⟨hinner_pos, hslope_lt⟩⟩)

private lemma two_seg_hook_tube
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Ω : Set V} {x y u : V} (hu : ‖u‖ = 1) {θ ε d α : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (hcone : puncturedTruncatedCone x u θ ε ⊆ Ω)
    (hd_pos : 0 < d) (hyx : ‖y - x‖ ≤ d) (h_eps : (4 / Real.tan θ + 6) * d ≤ ε / 2)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    let k₀ : ℝ := 4 / Real.tan θ + 4
    let q : Fin 3 → V := ![x + (α * d) • u, x + (k₀ * d) • u, y + (k₀ * d) • u]
    ‖q 0 - x‖ ≤ α * d ∧ q 2 = y + (k₀ * d) • u ∧
      (∑ k : Fin 2, ‖q k.succ - q k.castSucc‖) ≤ (k₀ + 1) * d ∧
      ∀ k : Fin 2, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Metric.ball ((1 - t) • q k.castSucc + t • q k.succ)
          ((min (1 / 2) ((1 / 2) * Real.sin θ)) * α * d) ⊆ Ω := by
  set k₀ : ℝ := 4 / Real.tan θ + 4
  set r_coeff : ℝ := min (1 / 2) ((1 / 2) * Real.sin θ)
  have htan_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  have hk₀_gt : 4 < k₀ := by dsimp [k₀]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) htan_pos]
  let q : Fin 3 → V := ![x + (α * d) • u, x + (k₀ * d) • u, y + (k₀ * d) • u]
  have hq0 : q 0 = x + (α * d) • u := rfl
  have hq1 : q 1 = x + (k₀ * d) • u := rfl
  have hq2 : q 2 = y + (k₀ * d) • u := rfl
  refine ⟨?_, rfl, ?_, ?_⟩
  · change ‖q 0 - x‖ ≤ α * d
    rw [hq0, add_sub_cancel_left, norm_smul, hu, mul_one,
      Real.norm_of_nonneg (mul_pos hα_pos hd_pos).le]
  · change (∑ k : Fin 2, ‖q k.succ - q k.castSucc‖) ≤ (k₀ + 1) * d
    rw [Fin.sum_univ_two]
    have h0 : ‖q 1 - q 0‖ = (k₀ - α) * d := by
      rw [hq1, hq0, show x + (k₀ * d) • u - (x + (α * d) • u) = ((k₀ - α) * d) • u by
        rw [sub_mul, sub_smul]; abel, norm_smul, hu, mul_one,
        Real.norm_of_nonneg (by nlinarith [hk₀_gt, hα_le, hd_pos])]
    have h1 : ‖q 2 - q 1‖ = ‖y - x‖ := by
      rw [hq2, hq1, show y + (k₀ * d) • u - (x + (k₀ * d) • u) = y - x by abel]
    change ‖q 1 - q 0‖ + ‖q 2 - q 1‖ ≤ (k₀ + 1) * d
    rw [h0, h1]
    nlinarith [hα_pos, hd_pos, hyx]
  · change ∀ k : Fin 2, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Metric.ball ((1 - t) • q k.castSucc + t • q k.succ) (r_coeff * α * d) ⊆ Ω
    have hk₀d_le : k₀ * d ≤ ε / 2 := by
      have hk2 : k₀ ≤ 4 / Real.tan θ + 6 := by dsimp [k₀]; linarith
      nlinarith [hd_pos]
    have hε_pos : 0 < ε := by
      have hpos : 0 < (4 / Real.tan θ + 6) * d := mul_pos (by positivity) hd_pos
      linarith
    have h_eps_lt : (4 / Real.tan θ + 6) * d < ε := by linarith
    have hr_ax : r_coeff * α * d ≤ (α * d) * Real.sin θ := by
      have hsin_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
      calc
        r_coeff * α * d ≤ ((1 / 2) * Real.sin θ) * α * d := by gcongr; exact min_le_right _ _
        _ ≤ (1 * Real.sin θ) * α * d := by gcongr; norm_num
        _ = (α * d) * Real.sin θ := by ring
    have hr_mid : r_coeff * α * d ≤ (1 / 2) * d := by
      calc
        r_coeff * α * d ≤ (1 / 2) * 1 * d := by gcongr; exact min_le_left _ _
        _ = (1 / 2) * d := by ring
    intro k t ht
    fin_cases k
    · exact axial_segment_tube_subset hu hθ hcone (mul_pos hα_pos hd_pos)
        (by nlinarith [hk₀_gt, hα_le, hd_pos]) hk₀d_le hr_ax t ht
    · exact bridge_segment_tube_subset hu hθ hcone hd_pos hyx h_eps_lt hr_mid t ht

private lemma exists_mem_frontier_near
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    {Ω : Set V} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω ≠ Set.univ)
    {z : V} (hz_cl : z ∈ closure Ω) {r : ℝ} (hr : 0 < r) (hnot : ¬ Metric.ball z r ⊆ Ω) :
    ∃ z' ∈ frontier Ω, ‖z - z'‖ < r := by
  by_cases hzΩ : z ∈ Ω
  · have hinf : Metric.infDist z Ωᶜ < r := by
      by_contra! hle
      exact hnot ((ball_subset_iff_le_infDist_compl hΩ_ne z r).mpr hle)
    obtain ⟨z', hz'_fr, hnorm, -⟩ := exists_mem_frontier_norm_sub_eq_infDist_compl hΩ_open hΩ_ne hzΩ
    exact ⟨z', hz'_fr, hnorm ▸ hinf⟩
  · exact ⟨z, hΩ_open.frontier_eq.symm ▸ ⟨hz_cl, hzΩ⟩, by simpa using hr⟩

private lemma exists_short_tubeChain_of_hasUniformConeProperty
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace V]
    {Ω : Set V} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω ≠ Set.univ)
    {θ ε : ℝ} (hcone : HasUniformConeProperty Ω θ ε)
    {x₀ y₀ : V} (hx₀ : x₀ ∈ closure Ω) (hy₀ : y₀ ∈ closure Ω) (hL_pos : 0 < ‖x₀ - y₀‖)
    (hL_lt : ‖x₀ - y₀‖ < min (ε / (8 * (4 / Real.tan θ + 6))) (ε / 4))
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    ∃ (m : ℕ) (q : Fin (m + 1) → V),
      1 ≤ m ∧ m ≤ 3 ∧
      ‖q 0 - x₀‖ ≤ α * ‖x₀ - y₀‖ ∧
      ‖q ⟨m, Nat.lt_succ_self m⟩ - y₀‖ ≤ α * ‖x₀ - y₀‖ ∧
      (∑ k : Fin m, ‖q k.succ - q k.castSucc‖) ≤ (2 * (4 / Real.tan θ + 4) + 1) * ‖x₀ - y₀‖ ∧
      ∀ k : Fin m, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Metric.ball ((1 - t) • q k.castSucc + t • q k.succ)
          ((min (1 / 2) ((1 / 2) * Real.sin θ)) * α * ‖x₀ - y₀‖) ⊆ Ω := by
  set L : ℝ := ‖x₀ - y₀‖
  set k₀ : ℝ := 4 / Real.tan θ + 4
  set r_coeff : ℝ := min (1 / 2) ((1 / 2) * Real.sin θ)
  have hθ := hcone.angle_mem_Ioo
  have htan_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  have hk₀_gt : 4 < k₀ := by dsimp [k₀]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) htan_pos]
  by_cases hball : Metric.ball x₀ (2 * L) ⊆ Ω
  · refine ⟨1, ![x₀, y₀], le_rfl, by norm_num, by simpa using (mul_pos hα_pos hL_pos).le,
      by simpa using (mul_pos hα_pos hL_pos).le, ?_, fun k t ht w hw ↦ ?_⟩
    · simp only [Fin.sum_univ_one, Fin.succ_zero_eq_one, Fin.castSucc_zero,
        Matrix.cons_val_one, Matrix.cons_val_zero, norm_sub_rev]
      nlinarith [hk₀_gt, hL_pos]
    · have hr_le : r_coeff * α * L ≤ (2 * L) / 2 := by
        calc
          r_coeff * α * L ≤ (1 / 2) * 1 * L := by gcongr; exact min_le_left _ _
          _ ≤ (2 * L) / 2 := by linarith
      exact seg_tube_of_mem_closedBall hball
        (Metric.mem_closedBall_self (by linarith : 0 ≤ (2 * L) / 2))
        (by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; linarith)
        k t ht (Metric.ball_subset_ball hr_le hw)
  · obtain ⟨z', hz'_fr, hxz'⟩ :=
      exists_mem_frontier_near hΩ_open hΩ_ne hx₀ (mul_pos zero_lt_two hL_pos) hball
    have hL_eps4 : L < ε / 4 := hL_lt.trans_le (min_le_right _ _)
    have hx_ball : x₀ ∈ Metric.ball z' ε := by rw [Metric.mem_ball, dist_eq_norm]; linarith
    have hy_ball : y₀ ∈ Metric.ball z' ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have htri : ‖y₀ - z'‖ ≤ ‖y₀ - x₀‖ + ‖x₀ - z'‖ := by
        simpa [dist_eq_norm] using dist_triangle y₀ x₀ z'
      rw [norm_sub_rev y₀ x₀] at htri; linarith
    obtain ⟨u, hu, hcone_z'⟩ := hcone.exists_unit_cone hz'_fr
    have hL_eps2 : (4 / Real.tan θ + 6) * L ≤ ε / 2 := by
      have h1 : L < ε / (8 * (4 / Real.tan θ + 6)) := hL_lt.trans_le (min_le_left _ _)
      have hpos : 0 < 4 / Real.tan θ + 6 := by positivity
      have h8 : (4 / Real.tan θ + 6) * L < ε / 8 := by rw [← lt_div_iff₀' hpos, div_div]; exact h1
      linarith [hcone.radius_pos]
    obtain ⟨hq₁0, hq₁_end, hlen₁, htube₁⟩ := two_seg_hook_tube hu hθ (hcone_z' x₀ ⟨hx₀, hx_ball⟩)
      hL_pos (by rw [norm_sub_rev]) hL_eps2 hα_pos hα_le
    let q₁ : Fin 3 → V := ![x₀ + (α * L) • u, x₀ + (k₀ * L) • u, y₀ + (k₀ * L) • u]
    let q₂ : Fin 2 → V := ![y₀ + (k₀ * L) • u, y₀ + (α * L) • u]
    have hjoin : q₁ ⟨2, Nat.lt_succ_self 2⟩ = q₂ 0 := hq₁_end
    refine ⟨3, chainAppend q₁ q₂, by norm_num, le_rfl, ?_, ?_, ?_, ?_⟩
    · rw [chainAppend_zero]; exact hq₁0
    · rw [chainAppend_last (le_rfl : 1 ≤ 1)]
      have hq₂1 : q₂ ⟨1, Nat.lt_succ_self 1⟩ = y₀ + (α * L) • u := rfl
      rw [hq₂1, add_sub_cancel_left, norm_smul, hu, mul_one,
        Real.norm_of_nonneg (mul_pos hα_pos hL_pos).le]
    · rw [chainAppend_sum_norm_sub hjoin, Fin.sum_univ_one]
      have hq₂_len : ‖q₂ 1 - q₂ 0‖ = (k₀ - α) * L := by
        have hq₂0 : q₂ 0 = y₀ + (k₀ * L) • u := rfl
        have hq₂1 : q₂ 1 = y₀ + (α * L) • u := rfl
        rw [hq₂1, hq₂0, show y₀ + (α * L) • u - (y₀ + (k₀ * L) • u) = -(((k₀ - α) * L) • u) by
          rw [sub_mul, sub_smul]; abel, norm_neg, norm_smul, hu, mul_one,
          Real.norm_of_nonneg (by nlinarith [hk₀_gt, hα_le, hL_pos])]
      change (∑ k : Fin 2, ‖q₁ k.succ - q₁ k.castSucc‖) + ‖q₂ 1 - q₂ 0‖ ≤ (2 * k₀ + 1) * L
      rw [hq₂_len]; nlinarith [hα_pos, hL_pos, hlen₁]
    · have htube₂ : ∀ k : Fin 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          Metric.ball ((1 - t) • q₂ k.castSucc + t • q₂ k.succ) (r_coeff * α * L) ⊆ Ω := by
        intro k t ht; fin_cases k
        have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
        have hconv : (1 - t) • q₂ 0 + t • q₂ 1 =
            (1 - (1 - t)) • (y₀ + (α * L) • u) + (1 - t) • (y₀ + (k₀ * L) • u) := by
          change (1 - t) • (y₀ + (k₀ * L) • u) + t • (y₀ + (α * L) • u) = _
          rw [sub_sub_cancel, add_comm]
        change Metric.ball ((1 - t) • q₂ 0 + t • q₂ 1) _ ⊆ Ω
        rw [hconv]
        have hr_ax : r_coeff * α * L ≤ (α * L) * Real.sin θ := by
          have hsin_pos : 0 < Real.sin θ :=
            Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
          calc
            r_coeff * α * L ≤ ((1 / 2) * Real.sin θ) * α * L := by
              gcongr; exact min_le_right _ _
            _ ≤ (1 * Real.sin θ) * α * L := by gcongr; norm_num
            _ = (α * L) * Real.sin θ := by ring
        have hk₀L_le : k₀ * L ≤ ε / 2 := by
          have hk2 : k₀ ≤ 4 / Real.tan θ + 6 := by dsimp [k₀]; linarith
          nlinarith [hL_pos]
        exact axial_segment_tube_subset hu hθ (hcone_z' y₀ ⟨hy₀, hy_ball⟩) (mul_pos hα_pos hL_pos)
          (by nlinarith [hk₀_gt, hα_le, hL_pos]) hk₀L_le hr_ax (1 - t) h1t
      exact chainAppend_tube hjoin le_rfl le_rfl htube₁ htube₂

private lemma exists_anchor_tube_of_mem_closure
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace V]
    {Ω : Set V} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω ≠ Set.univ)
    {θ ε : ℝ} (hcone : HasUniformConeProperty Ω θ ε)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_le1 : δ₀ ≤ ε / (8 * (4 / Real.tan θ + 6)))
    {z : V} (hz_cl : z ∈ closure Ω) :
    ∃ p ∈ Ω, ∀ ⦃x₀ : V⦄, x₀ ∈ closure Ω → x₀ ∈ Metric.ball z (δ₀ / 2) →
      ∀ ⦃α : ℝ⦄, 0 < α → α ≤ 1 →
        ∃ (m : ℕ) (q : Fin (m + 1) → V),
          1 ≤ m ∧ m ≤ 2 ∧
          ‖q 0 - x₀‖ ≤ α * δ₀ ∧
          q ⟨m, Nat.lt_succ_self m⟩ = p ∧
          (∑ k : Fin m, ‖q k.succ - q k.castSucc‖) ≤ (2 * (4 / Real.tan θ + 4) + 1) * δ₀ ∧
          ∀ k : Fin m, ∀ t ∈ Set.Icc (0 : ℝ) 1,
            Metric.ball ((1 - t) • q k.castSucc + t • q k.succ)
              ((min (1 / 2) ((1 / 2) * Real.sin θ)) * α * δ₀) ⊆ Ω := by
  set k₀ : ℝ := 4 / Real.tan θ + 4
  set r_coeff : ℝ := min (1 / 2) ((1 / 2) * Real.sin θ)
  have hθ := hcone.angle_mem_Ioo
  have htan_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  have hk₀_gt : 4 < k₀ := by dsimp [k₀]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) htan_pos]
  have hδ₀_le2 : δ₀ ≤ ε / 4 := by
    have h1 : 8 * (4 / Real.tan θ + 6) ≥ 4 := by
      linarith [div_pos (by norm_num : (0 : ℝ) < 4) htan_pos]
    exact hδ₀_le1.trans (div_le_div_of_nonneg_left hcone.radius_pos.le (by norm_num) h1)
  by_cases hball : Metric.ball z (2 * δ₀) ⊆ Ω
  · refine ⟨z, hball (Metric.mem_ball_self (mul_pos zero_lt_two hδ₀_pos)),
      fun x₀ _ hx₀_ball α hα_pos hα_le ↦ ?_⟩
    refine ⟨1, ![x₀, z], le_rfl, by norm_num, by simpa using (mul_pos hα_pos hδ₀_pos).le,
      rfl, ?_, fun k t ht w hw ↦ ?_⟩
    · simp only [Fin.sum_univ_one, Fin.succ_zero_eq_one, Fin.castSucc_zero,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hx₀_ball
      nlinarith [hk₀_gt, hδ₀_pos]
    · have hr_le : r_coeff * α * δ₀ ≤ (2 * δ₀) / 2 := by
        calc
          r_coeff * α * δ₀ ≤ (1 / 2) * 1 * δ₀ := by gcongr; exact min_le_left _ _
          _ ≤ (2 * δ₀) / 2 := by linarith
      exact seg_tube_of_mem_closedBall hball
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx₀_ball))
        (Metric.mem_closedBall_self (by linarith : 0 ≤ (2 * δ₀) / 2))
        k t ht (Metric.ball_subset_ball hr_le hw)
  · obtain ⟨z', hz'_fr, hzz'⟩ :=
      exists_mem_frontier_near hΩ_open hΩ_ne hz_cl (mul_pos zero_lt_two hδ₀_pos) hball
    have hz_ball : z ∈ Metric.ball z' ε := by rw [Metric.mem_ball, dist_eq_norm]; linarith
    obtain ⟨u, hu, hcone_z'⟩ := hcone.exists_unit_cone hz'_fr
    have hδ_eps2 : (4 / Real.tan θ + 6) * δ₀ ≤ ε / 2 := by
      have hpos : 0 < 4 / Real.tan θ + 6 := by positivity
      have h8 : (4 / Real.tan θ + 6) * δ₀ ≤ ε / 8 := by
        rw [← le_div_iff₀' hpos, div_div]; exact hδ₀_le1
      linarith [hcone.radius_pos]
    have hp_mem : z + (k₀ * δ₀) • u ∈ Ω := by
      apply hcone_z' z ⟨hz_cl, hz_ball⟩
      rw [mem_puncturedTruncatedCone_iff, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hu, mul_one, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
      have hcos_lt : Real.cos θ < 1 := by
        rw [← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨hθ.1.le, by linarith [Real.pi_pos, hθ.2]⟩ hθ.1
      have hk2 : k₀ ≤ 4 / Real.tan θ + 6 := by dsimp [k₀]; linarith
      refine ⟨by positivity, by nlinarith [hcone.radius_pos, hδ₀_pos],
        mul_lt_of_lt_one_right (by positivity) hcos_lt⟩
    refine ⟨z + (k₀ * δ₀) • u, hp_mem, fun x₀ hx₀ hx₀_ball α hα_pos hα_le ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hx₀_ball
    have hx₀_z' : x₀ ∈ Metric.ball z' ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have htri : ‖x₀ - z'‖ ≤ ‖x₀ - z‖ + ‖z - z'‖ := by
        simpa [dist_eq_norm] using dist_triangle x₀ z z'
      linarith
    obtain ⟨hq0, hq2, hlen, htube⟩ := two_seg_hook_tube hu hθ (hcone_z' x₀ ⟨hx₀, hx₀_z'⟩)
      hδ₀_pos (by rw [norm_sub_rev]; linarith) hδ_eps2 hα_pos hα_le
    refine ⟨2, _, by norm_num, le_rfl, hq0, hq2, hlen.trans (by nlinarith [hk₀_gt, hδ₀_pos]), htube⟩

private lemma isBounded_ne_univ
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    {Ω : Set V} (hΩ_bdd : Bornology.IsBounded Ω) : Ω ≠ Set.univ := by
  intro hEq
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : V)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set w : V := ((max R 0 + 1) / ‖v‖) • v
  have hw : w ∈ Metric.closedBall (0 : V) R := hR (hEq ▸ Set.mem_univ w)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ hv_pos.ne'] at hw
  linarith [le_max_left R 0]

private lemma three_chain_glue {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Set V} {x₀ y₀ : V} {m₁ m₂ m₃ : ℕ}
    {q₁ : Fin (m₁ + 1) → V} {q₂ : Fin (m₂ + 1) → V} {q₃ : Fin (m₃ + 1) → V}
    (hm₁ : 1 ≤ m₁ ∧ m₁ ≤ 2) (hm₂ : 1 ≤ m₂) (hm₃ : 1 ≤ m₃ ∧ m₃ ≤ 2)
    (hjoin₁₂ : q₁ ⟨m₁, Nat.lt_succ_self m₁⟩ = q₂ 0)
    (hjoin₂₃ : q₂ ⟨m₂, Nat.lt_succ_self m₂⟩ = q₃ ⟨m₃, Nat.lt_succ_self m₃⟩)
    {α δ₀ L r_out r₁ r₂ len_bd : ℝ} (hα : 0 ≤ α) (hδL : δ₀ ≤ L)
    (hq₁0 : ‖q₁ 0 - x₀‖ ≤ α * δ₀) (hq₃0 : ‖q₃ 0 - y₀‖ ≤ α * δ₀)
    (hlen : (∑ k : Fin m₁, ‖q₁ k.succ - q₁ k.castSucc‖) +
      (∑ k : Fin m₂, ‖q₂ k.succ - q₂ k.castSucc‖) +
      (∑ k : Fin m₃, ‖q₃ k.succ - q₃ k.castSucc‖) ≤ len_bd)
    (hr₁ : r_out ≤ r₁) (hr₂ : r_out ≤ r₂)
    (ht₁ : ∀ k : Fin m₁, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Metric.ball ((1 - t) • q₁ k.castSucc + t • q₁ k.succ) r₁ ⊆ Ω)
    (ht₂ : ∀ k : Fin m₂, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Metric.ball ((1 - t) • q₂ k.castSucc + t • q₂ k.succ) r₂ ⊆ Ω)
    (ht₃ : ∀ k : Fin m₃, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Metric.ball ((1 - t) • q₃ k.castSucc + t • q₃ k.succ) r₁ ⊆ Ω) :
    ∃ (m : ℕ) (q : Fin (m + 1) → V), 1 ≤ m ∧ m ≤ m₂ + 4 ∧
      ‖q 0 - x₀‖ ≤ α * L ∧ ‖q ⟨m, Nat.lt_succ_self m⟩ - y₀‖ ≤ α * L ∧
      (∑ k : Fin m, ‖q k.succ - q k.castSucc‖) ≤ len_bd ∧
      ∀ k : Fin m, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Metric.ball ((1 - t) • q k.castSucc + t • q k.succ) r_out ⊆ Ω := by
  let q_rev := chainReverse q₃
  let q₁₂ := chainAppend q₁ q₂
  have hjoin : q₁₂ ⟨m₁ + m₂, Nat.lt_succ_self _⟩ = q_rev 0 := by
    dsimp [q₁₂, q_rev]; rw [chainAppend_last hm₂, chainReverse_zero, hjoin₂₃]
  refine ⟨m₁ + m₂ + m₃, chainAppend q₁₂ q_rev, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · dsimp [q₁₂]; rw [chainAppend_zero, chainAppend_zero]
    exact hq₁0.trans (mul_le_mul_of_nonneg_left hδL hα)
  · rw [chainAppend_last hm₃.1]; dsimp [q_rev]; rw [chainReverse_last]
    exact hq₃0.trans (mul_le_mul_of_nonneg_left hδL hα)
  · rw [chainAppend_sum_norm_sub hjoin, chainAppend_sum_norm_sub hjoin₁₂, chainReverse_sum_norm_sub]
    exact hlen
  · exact chainAppend_tube hjoin le_rfl hr₁
      (chainAppend_tube hjoin₁₂ hr₁ hr₂ ht₁ ht₂) (chainReverse_tube ht₃)

/-- Uniform tube chaining for bounded connected open domains with the uniform cone property:
for any `x₀, y₀ ∈ closure Ω` with `x₀ ≠ y₀` and any scale `α ∈ (0, 1]`, there exists a polygonal
chain of `1 ≤ m ≤ N₀` segments starting within `α ‖x₀ - y₀‖` of `x₀`, ending within
`α ‖x₀ - y₀‖` of `y₀`, of total length at most `c_len ‖x₀ - y₀‖`, such that the open ball of
radius `c_rad * α * ‖x₀ - y₀‖` around every point on every segment lies inside `Ω`. -/
theorem exists_tubeChain_of_hasUniformConeProperty
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Set V} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω)
    {θ ε : ℝ} (hcone : HasUniformConeProperty Ω θ ε) :
    ∃ (c_rad c_len : ℝ) (N₀ : ℕ), 0 < c_rad ∧ 0 < c_len ∧ 1 ≤ N₀ ∧
      ∀ ⦃x₀ y₀ : V⦄, x₀ ∈ closure Ω → y₀ ∈ closure Ω → 0 < ‖x₀ - y₀‖ →
        ∀ ⦃α : ℝ⦄, 0 < α → α ≤ 1 →
          ∃ (m : ℕ) (q : Fin (m + 1) → V),
            1 ≤ m ∧ m ≤ N₀ ∧
            ‖q 0 - x₀‖ ≤ α * ‖x₀ - y₀‖ ∧
            ‖q ⟨m, Nat.lt_succ_self m⟩ - y₀‖ ≤ α * ‖x₀ - y₀‖ ∧
            (∑ k : Fin m, ‖q k.succ - q k.castSucc‖) ≤ c_len * ‖x₀ - y₀‖ ∧
            ∀ k : Fin m, ∀ t ∈ Set.Icc (0 : ℝ) 1,
              Metric.ball ((1 - t) • q k.castSucc + t • q k.succ)
                (c_rad * α * ‖x₀ - y₀‖) ⊆ Ω := by
  by_cases hsub : Subsingleton V
  · refine ⟨1, 1, 1, zero_lt_one, zero_lt_one, le_rfl, fun x₀ y₀ _ _ hL _ _ ↦ ?_⟩
    rw [Subsingleton.elim x₀ y₀, sub_self, norm_zero] at hL
    exact False.elim (lt_irrefl 0 hL)
  · rw [not_subsingleton_iff_nontrivial] at hsub
    classical
    have hΩ_ne : Ω ≠ Set.univ := isBounded_ne_univ hΩ_bdd
    have hθ := hcone.angle_mem_Ioo
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
    have htan_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
    set k₀ : ℝ := 4 / Real.tan θ + 4
    set δ₀ : ℝ := min (ε / (8 * (4 / Real.tan θ + 6))) (ε / 4)
    have hk₀_gt : 4 < k₀ := by dsimp [k₀]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) htan_pos]
    have hδ₀_pos : 0 < δ₀ := lt_min (div_pos hcone.radius_pos (by positivity))
      (div_pos hcone.radius_pos (by norm_num))
    set r_coeff : ℝ := min (1 / 2) ((1 / 2) * Real.sin θ)
    have hr_coeff_pos : 0 < r_coeff := lt_min (by norm_num) (mul_pos (by norm_num) hsin_pos)
    have hcl_compact : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
    have hcov : closure Ω ⊆ ⋃ z : closure Ω, Metric.ball z.val (δ₀ / 2) := fun x hx ↦
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos hδ₀_pos)⟩
    obtain ⟨t, ht_cov⟩ := hcl_compact.elim_finite_subcover
      (fun z : closure Ω ↦ Metric.ball z.val (δ₀ / 2)) (fun _ ↦ Metric.isOpen_ball) hcov
    have ht_ne : t.Nonempty := by
      obtain ⟨w, hw⟩ := hΩ_conn.nonempty
      have hw' := ht_cov (subset_closure hw)
      simp only [Set.mem_iUnion, exists_prop] at hw'
      exact ⟨hw'.choose, hw'.choose_spec.1⟩
    have hanchor_exists : ∀ z : t,
        ∃ p ∈ Ω, ∀ ⦃x₀ : V⦄, x₀ ∈ closure Ω → x₀ ∈ Metric.ball z.val.val (δ₀ / 2) →
          ∀ ⦃α : ℝ⦄, 0 < α → α ≤ 1 →
            ∃ (m : ℕ) (q : Fin (m + 1) → V),
              1 ≤ m ∧ m ≤ 2 ∧
              ‖q 0 - x₀‖ ≤ α * δ₀ ∧
              q ⟨m, Nat.lt_succ_self m⟩ = p ∧
              (∑ k : Fin m, ‖q k.succ - q k.castSucc‖) ≤ (2 * k₀ + 1) * δ₀ ∧
              ∀ k : Fin m, ∀ t ∈ Set.Icc (0 : ℝ) 1,
                Metric.ball ((1 - t) • q k.castSucc + t • q k.succ)
                  (r_coeff * α * δ₀) ⊆ Ω :=
      fun z ↦ exists_anchor_tube_of_mem_closure hΩ_open hΩ_ne hcone hδ₀_pos
        (min_le_left _ _) z.val.property
    choose p hp_mem hanchor using hanchor_exists
    have hmid_exists : ∀ ij : t × t,
        ∃ (m : ℕ) (γ : Fin (m + 1) → V) (r : ℝ),
          1 ≤ m ∧ 0 < r ∧ γ 0 = p ij.1 ∧ γ ⟨m, Nat.lt_succ_self m⟩ = p ij.2 ∧
          ∀ k : Fin m, ∀ s ∈ Set.Icc (0 : ℝ) 1,
            Metric.ball ((1 - s) • γ k.castSucc + s • γ k.succ) r ⊆ Ω :=
      fun ij ↦ exists_polygonal_tube_of_isConnected hΩ_open hΩ_conn (hp_mem ij.1) (hp_mem ij.2)
    choose m_mid q_mid r_mid hm_mid hr_mid hq_mid0 hq_mid_end htube_mid using hmid_exists
    have ht2_ne : (Finset.univ : Finset (t × t)).Nonempty := by
      obtain ⟨z₀, hz₀⟩ := ht_ne
      exact ⟨(⟨z₀, hz₀⟩, ⟨z₀, hz₀⟩), Finset.mem_univ _⟩
    set M_mid : ℕ := (Finset.univ : Finset (t × t)).sup' ht2_ne m_mid
    let len_mid : t × t → ℝ :=
      fun ij ↦ ∑ k : Fin (m_mid ij), ‖q_mid ij k.succ - q_mid ij k.castSucc‖
    set L_mid : ℝ := (Finset.univ : Finset (t × t)).sup' ht2_ne len_mid
    set r_min : ℝ := (Finset.univ : Finset (t × t)).inf' ht2_ne r_mid
    set D : ℝ := max 1 (Metric.diam (closure Ω))
    have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff ht2_ne).mpr fun ij _ ↦ hr_mid ij
    have hD_pos : 0 < D := by linarith [le_max_left 1 (Metric.diam (closure Ω))]
    have hL_mid_nonneg : 0 ≤ L_mid := by
      obtain ⟨ij₀, hij₀⟩ := ht2_ne
      exact (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans (Finset.le_sup' len_mid hij₀)
    set c_rad : ℝ := min r_coeff (min (r_coeff * δ₀ / D) (r_min / D))
    set c_len : ℝ := max (2 * k₀ + 1) ((2 * (2 * k₀ + 1) * δ₀ + L_mid) / δ₀)
    set N₀ : ℕ := max 3 (M_mid + 4)
    have hc_rad_pos : 0 < c_rad :=
      lt_min hr_coeff_pos (lt_min (div_pos (mul_pos hr_coeff_pos hδ₀_pos) hD_pos)
        (div_pos hr_min_pos hD_pos))
    have hc_len_pos : 0 < c_len := lt_of_lt_of_le (by linarith [hk₀_gt]) (le_max_left _ _)
    have hN₀_ge : 1 ≤ N₀ := le_trans (by norm_num) (le_max_left 3 (M_mid + 4))
    refine ⟨c_rad, c_len, N₀, hc_rad_pos, hc_len_pos, hN₀_ge,
      fun x₀ y₀ hx₀ hy₀ hL_pos α hα_pos hα_le ↦ ?_⟩
    set L : ℝ := ‖x₀ - y₀‖
    by_cases hL_lt : L < δ₀
    · obtain ⟨m, q, hm_ge, hm_le, hq0, hqm, hlen, htube⟩ :=
        exists_short_tubeChain_of_hasUniformConeProperty hΩ_open hΩ_ne hcone
          hx₀ hy₀ hL_pos hL_lt hα_pos hα_le
      refine ⟨m, q, hm_ge, hm_le.trans (le_max_left _ _), hq0, hqm,
        hlen.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL_pos.le), fun k s hs ↦ ?_⟩
      have hrad_le : c_rad * α * L ≤ r_coeff * α * L := by gcongr; exact min_le_left _ _
      exact (Metric.ball_subset_ball hrad_le).trans (htube k s hs)
    · push Not at hL_lt
      have hx₀_cov := ht_cov hx₀
      simp only [Set.mem_iUnion, exists_prop] at hx₀_cov
      obtain ⟨zx, hzx_mem, hx₀_ball⟩ := hx₀_cov
      have hy₀_cov := ht_cov hy₀
      simp only [Set.mem_iUnion, exists_prop] at hy₀_cov
      obtain ⟨zy, hzy_mem, hy₀_ball⟩ := hy₀_cov
      let i : t := ⟨zx, hzx_mem⟩
      let j : t := ⟨zy, hzy_mem⟩
      obtain ⟨m₁, q₁, hm₁_ge, hm₁_le, hq₁0, hq₁_end, hlen₁, htube₁⟩ :=
        hanchor i hx₀ hx₀_ball hα_pos hα_le
      obtain ⟨m₃, q₃, hm₃_ge, hm₃_le, hq₃0, hq₃_end, hlen₃, htube₃⟩ :=
        hanchor j hy₀ hy₀_ball hα_pos hα_le
      have hlen_bd :
          (∑ k : Fin m₁, ‖q₁ k.succ - q₁ k.castSucc‖) +
            (∑ k : Fin (m_mid (i, j)), ‖q_mid (i, j) k.succ - q_mid (i, j) k.castSucc‖) +
            (∑ k : Fin m₃, ‖q₃ k.succ - q₃ k.castSucc‖) ≤ c_len * L := by
        have h1 : len_mid (i, j) ≤ L_mid := Finset.le_sup' len_mid (Finset.mem_univ (i, j))
        have h2 : (2 * (2 * k₀ + 1) * δ₀ + L_mid) / δ₀ ≤ c_len := le_max_right _ _
        calc
          _ ≤ 2 * (2 * k₀ + 1) * δ₀ + L_mid := by
                have : (∑ k : Fin (m_mid (i, j)),
                  ‖q_mid (i, j) k.succ - q_mid (i, j) k.castSucc‖) = len_mid (i, j) := rfl
                linarith
          _ = ((2 * (2 * k₀ + 1) * δ₀ + L_mid) / δ₀) * δ₀ := by field_simp [hδ₀_pos.ne']
          _ ≤ c_len * δ₀ := mul_le_mul_of_nonneg_right h2 hδ₀_pos.le
          _ ≤ c_len * L := mul_le_mul_of_nonneg_left hL_lt hc_len_pos.le
      have hL_le_D : L ≤ D := by
        dsimp [L, D]; rw [← dist_eq_norm]
        exact (Metric.dist_le_diam_of_mem hcl_compact.isBounded hx₀ hy₀).trans (le_max_right _ _)
      have hrad₁ : c_rad * α * L ≤ r_coeff * α * δ₀ := by
        have hc1 : c_rad ≤ r_coeff * δ₀ / D := (min_le_right _ _).trans (min_le_left _ _)
        calc
          c_rad * α * L ≤ (r_coeff * δ₀ / D) * α * L := by gcongr
          _ = r_coeff * α * δ₀ * (L / D) := by ring
          _ ≤ r_coeff * α * δ₀ * 1 := by gcongr; exact (div_le_one hD_pos).mpr hL_le_D
          _ = r_coeff * α * δ₀ := by ring
      have hrad₂ : c_rad * α * L ≤ r_mid (i, j) := by
        have hc2 : c_rad ≤ r_min / D := (min_le_right _ _).trans (min_le_right _ _)
        have hr_min_le : r_min ≤ r_mid (i, j) := Finset.inf'_le r_mid (Finset.mem_univ (i, j))
        calc
          c_rad * α * L ≤ (r_min / D) * 1 * D := by gcongr
          _ = r_min := by field_simp [hD_pos.ne']
          _ ≤ r_mid (i, j) := hr_min_le
      obtain ⟨m, q, hm_ge, hm_le, hq0, hqm, hlen_q, htube_q⟩ :=
        three_chain_glue ⟨hm₁_ge, hm₁_le⟩ (hm_mid (i, j)) ⟨hm₃_ge, hm₃_le⟩
          (hq₁_end.trans (hq_mid0 (i, j)).symm) ((hq_mid_end (i, j)).trans hq₃_end.symm)
          hα_pos.le hL_lt hq₁0 hq₃0 hlen_bd hrad₁ hrad₂ htube₁ (htube_mid (i, j)) htube₃
      exact ⟨m, q, hm_ge, hm_le.trans (by
        have := Finset.le_sup' m_mid (Finset.mem_univ (i, j))
        exact le_trans (by omega) (le_max_right 3 (M_mid + 4))), hq0, hqm, hlen_q, htube_q⟩

/-- Uniform tube chaining for bounded connected open domains with Lipschitz boundary
(`HasLipschitzBoundary Ω`) in a finite-dimensional real inner product space `V`. -/
theorem HasLipschitzBoundary.exists_tubeChain
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Set V} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_conn : IsConnected Ω) (hΩ_lip : HasLipschitzBoundary Ω) :
    ∃ (c_rad c_len : ℝ) (N₀ : ℕ), 0 < c_rad ∧ 0 < c_len ∧ 1 ≤ N₀ ∧
      ∀ ⦃x₀ y₀ : V⦄, x₀ ∈ closure Ω → y₀ ∈ closure Ω → 0 < ‖x₀ - y₀‖ →
        ∀ ⦃α : ℝ⦄, 0 < α → α ≤ 1 →
          ∃ (m : ℕ) (q : Fin (m + 1) → V),
            1 ≤ m ∧ m ≤ N₀ ∧
            ‖q 0 - x₀‖ ≤ α * ‖x₀ - y₀‖ ∧
            ‖q ⟨m, Nat.lt_succ_self m⟩ - y₀‖ ≤ α * ‖x₀ - y₀‖ ∧
            (∑ k : Fin m, ‖q k.succ - q k.castSucc‖) ≤ c_len * ‖x₀ - y₀‖ ∧
            ∀ k : Fin m, ∀ t ∈ Set.Icc (0 : ℝ) 1,
              Metric.ball ((1 - t) • q k.castSucc + t • q k.succ)
                (c_rad * α * ‖x₀ - y₀‖) ⊆ Ω := by
  obtain ⟨θ, ε, hcone⟩ := hΩ_lip.hasUniformConeProperty hΩ_open hΩ_bdd
  exact exists_tubeChain_of_hasUniformConeProperty hΩ_open hΩ_bdd hΩ_conn hcone

end TubeChaining

section Witnesses

private lemma abs_min_sub_min_le (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
  have hle : ∀ x y : ℝ, min x c ≤ min y c + |x - y| := fun x y ↦ by
    rcases le_total y c with hy | hy
    · rw [min_eq_left hy]
      exact (min_le_left x c).trans (by linarith [le_abs_self (x - y)])
    · rw [min_eq_right hy]
      exact (min_le_right x c).trans (by linarith [abs_nonneg (x - y)])
  exact abs_sub_le_iff.mpr ⟨by linarith [hle a b], by rw [abs_sub_comm]; linarith [hle b a]⟩

private lemma lipschitzWith_one_ball_chart_fn {V : Type*} [NormedAddCommGroup V] {R : ℝ}
    (hR : 0 < R) :
    LipschitzWith 1 (fun z : V ↦ R - Real.sqrt (R ^ 2 - (min ‖z‖ (R / 2)) ^ 2)) := by
  apply LipschitzWith.mk_one
  intro z₁ z₂
  set s₁ : ℝ := min ‖z₁‖ (R / 2)
  set s₂ : ℝ := min ‖z₂‖ (R / 2)
  set A₁ : ℝ := Real.sqrt (R ^ 2 - s₁ ^ 2)
  set A₂ : ℝ := Real.sqrt (R ^ 2 - s₂ ^ 2)
  have hs₁_nonneg : 0 ≤ s₁ := le_min (norm_nonneg _) (half_pos hR).le
  have hs₂_nonneg : 0 ≤ s₂ := le_min (norm_nonneg _) (half_pos hR).le
  have hs₁_le : s₁ ≤ R / 2 := min_le_right _ _
  have hs₂_le : s₂ ≤ R / 2 := min_le_right _ _
  have hsq₁ : R / 2 < A₁ := by
    rw [← Real.sqrt_sq (half_pos hR).le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have hsq₂ : R / 2 < A₂ := by
    rw [← Real.sqrt_sq (half_pos hR).le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have hA_sum : R < A₁ + A₂ := by linarith
  have hA₁_sq : A₁ ^ 2 = R ^ 2 - s₁ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hA₂_sq : A₂ ^ 2 = R ^ 2 - s₂ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hdiff_eq : (A₁ + A₂) * |A₂ - A₁| = (s₁ + s₂) * |s₁ - s₂| := by
    rw [← abs_of_pos (by linarith : 0 < A₁ + A₂), ← abs_mul,
      show (A₁ + A₂) * (A₂ - A₁) = A₂ ^ 2 - A₁ ^ 2 by ring, hA₂_sq, hA₁_sq,
      show R ^ 2 - s₂ ^ 2 - (R ^ 2 - s₁ ^ 2) = (s₁ + s₂) * (s₁ - s₂) by ring,
      abs_mul, abs_of_nonneg (add_nonneg hs₁_nonneg hs₂_nonneg)]
  have hs_lip : |s₁ - s₂| ≤ dist z₁ z₂ :=
    (abs_min_sub_min_le ‖z₁‖ ‖z₂‖ (R / 2)).trans
      (by simpa [dist_eq_norm] using abs_norm_sub_norm_le z₁ z₂)
  have hA_le : |A₂ - A₁| ≤ |s₁ - s₂| := by
    have hmul : (A₁ + A₂) * |A₂ - A₁| ≤ (A₁ + A₂) * |s₁ - s₂| := by
      rw [hdiff_eq]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    exact le_of_mul_le_mul_left hmul (by linarith)
  have hdist : dist (R - A₁) (R - A₂) = |A₂ - A₁| := by
    rw [Real.dist_eq, show (R - A₁) - (R - A₂) = A₂ - A₁ by ring]
  exact hdist ▸ hA_le.trans hs_lip

/-- Every open ball `Metric.ball c R` (`0 < R`) in an arbitrary real inner product space `V` has
Lipschitz boundary (`HasLipschitzBoundary (Metric.ball c R)`). -/
theorem hasLipschitzBoundary_ball {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c : V) {R : ℝ} (hR : 0 < R) :
    HasLipschitzBoundary (Metric.ball c R) := by
  intro x₀ hx₀
  rw [frontier_ball c hR.ne', Metric.mem_sphere, dist_eq_norm, norm_sub_rev] at hx₀
  set u : V := R⁻¹ • (c - x₀)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hx₀, inv_mul_cancel₀ hR.ne']
  have hRu : c - x₀ = R • u := by
    dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  let γ : V → ℝ := fun z ↦ R - Real.sqrt (R ^ 2 - (min ‖z‖ (R / 2)) ^ 2)
  refine ⟨u, hu, R / 2, R / 2, half_pos hR, half_pos hR, 1, γ,
    lipschitzWith_one_ball_chart_fn hR, fun y hy_orth hy_ax ↦ ?_⟩
  set z : V := orthComplProj u (y - x₀)
  set t : ℝ := ⟪u, y - x₀⟫_ℝ
  have hmin_eq : min ‖z‖ (R / 2) = ‖z‖ := min_eq_left hy_orth.le
  have hγ_eq : γ z = R - Real.sqrt (R ^ 2 - ‖z‖ ^ 2) := by simp [γ, hmin_eq]
  have hsq_nonneg : 0 ≤ R ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hRt_pos : 0 < R - t := by linarith [(abs_lt.mp hy_ax).2]
  have hyc_eq : y - c = (y - x₀) - R • u := by rw [← hRu]; abel
  have hyc_orth : orthComplProj u (y - c) = z := by
    rw [hyc_eq, map_sub, orthComplProj_smul_self, sub_zero]
  have hyc_inner : ⟪u, y - c⟫_ℝ = t - R := by
    rw [hyc_eq, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow,
      mul_one]
  have hyc_sq : ‖y - c‖ ^ 2 = (R - t) ^ 2 + ‖z‖ ^ 2 := by
    have hpyth := norm_sq_eq_inner_sq_add_norm_orthComplProj_sq hu (y - c)
    rw [hyc_orth, hyc_inner] at hpyth
    linarith [hpyth]
  rw [Metric.mem_ball, dist_eq_norm, hγ_eq]
  constructor
  · intro hyc_lt
    have hsq_lt : (R - t) ^ 2 < R ^ 2 - ‖z‖ ^ 2 := by
      have h1 : ‖y - c‖ ^ 2 < R ^ 2 := (sq_lt_sq₀ (norm_nonneg _) hR.le).mpr hyc_lt
      linarith
    have hrt_lt : R - t < Real.sqrt (R ^ 2 - ‖z‖ ^ 2) := (Real.lt_sqrt hRt_pos.le).mpr hsq_lt
    linarith
  · intro hlt
    have hrt_lt : R - t < Real.sqrt (R ^ 2 - ‖z‖ ^ 2) := by linarith
    have hsq_lt : (R - t) ^ 2 < R ^ 2 - ‖z‖ ^ 2 := by
      have h1 := (sq_lt_sq₀ hRt_pos.le (Real.sqrt_nonneg _)).mpr hrt_lt
      rwa [Real.sq_sqrt hsq_nonneg] at h1
    exact (sq_lt_sq₀ (norm_nonneg _) hR.le).mp (by linarith)

/-- The planar open quadratic cusp `quadraticCusp` in `EuclideanSpace ℝ (Fin 2)` fails
`HasLipschitzBoundary`. -/
theorem not_hasLipschitzBoundary_quadraticCusp : ¬ HasLipschitzBoundary quadraticCusp := by
  intro hlip
  have hbdd : Bornology.IsBounded quadraticCusp := by
    rw [Metric.isBounded_iff_subset_ball (0 : EuclideanSpace ℝ (Fin 2))]
    refine ⟨2, fun p hp ↦ ?_⟩
    rw [mem_quadraticCusp_iff] at hp
    rw [Metric.mem_ball, dist_zero_right]
    have hp_sq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
      simp [Real.norm_eq_abs]
    have hp1_sq : p 1 ^ 2 < 1 := by
      rw [← sq_abs (p 1)]
      have : |p 1| < 1 := hp.2.2.trans (by nlinarith [hp.1, hp.2.1])
      nlinarith [abs_nonneg (p 1)]
    have hnorm_sq : ‖p‖ ^ 2 < 2 ^ 2 := by nlinarith [hp.1, hp.2.1, hp1_sq]
    exact (sq_lt_sq₀ (norm_nonneg p) (by norm_num)).mp hnorm_sq
  obtain ⟨θ, ε, hcone⟩ := hlip.hasUniformConeProperty isOpen_quadraticCusp hbdd
  exact not_hasUniformConeProperty_quadraticCusp θ ε hcone

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the open unit disk `Metric.ball 0 1`
is open, bounded, connected, has Lipschitz boundary, and satisfies the uniform polygonal
tube-chaining property. -/
theorem exists_tubeChain_ball_euclideanSpace_fin_two :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧ HasLipschitzBoundary Ω ∧
      ∃ (c_rad c_len : ℝ) (N₀ : ℕ), 0 < c_rad ∧ 0 < c_len ∧ 1 ≤ N₀ ∧
        ∀ ⦃x₀ y₀ : EuclideanSpace ℝ (Fin 2)⦄,
          x₀ ∈ closure Ω → y₀ ∈ closure Ω → 0 < ‖x₀ - y₀‖ →
          ∀ ⦃α : ℝ⦄, 0 < α → α ≤ 1 →
            ∃ (m : ℕ) (q : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)),
              1 ≤ m ∧ m ≤ N₀ ∧
              ‖q 0 - x₀‖ ≤ α * ‖x₀ - y₀‖ ∧
              ‖q ⟨m, Nat.lt_succ_self m⟩ - y₀‖ ≤ α * ‖x₀ - y₀‖ ∧
              (∑ k : Fin m, ‖q k.succ - q k.castSucc‖) ≤ c_len * ‖x₀ - y₀‖ ∧
              ∀ k : Fin m, ∀ t ∈ Set.Icc (0 : ℝ) 1,
                Metric.ball ((1 - t) • q k.castSucc + t • q k.succ)
                  (c_rad * α * ‖x₀ - y₀‖) ⊆ Ω := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  have hbdd : Bornology.IsBounded Ω := Metric.isBounded_ball
  have hconn : IsConnected Ω :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPathConnected
      ⟨0, Metric.mem_ball_self zero_lt_one⟩ |>.isConnected
  have hlip : HasLipschitzBoundary Ω := hasLipschitzBoundary_ball 0 zero_lt_one
  exact ⟨Metric.isOpen_ball, hbdd, hconn, hlip,
    hlip.exists_tubeChain Metric.isOpen_ball hbdd hconn⟩

end Witnesses

end EuclideanGeometry

section UpstreamBridges

namespace Set

private lemma inner_unit_withLp_eq_fst {F E : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)) (w : F) :
    ⟪L.symm (WithLp.toLp 2 ((1 : ℝ), (0 : E))), w⟫_ℝ = (L w).fst := by
  set e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  set u : F := L.symm e₀
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  have huw : ‖u + w‖ * ‖u + w‖ = (1 + (L w).fst) ^ 2 + ‖(L w).snd‖ ^ 2 := by
    rw [← sq, ← L.norm_map (u + w), map_add, L.apply_symm_apply, WithLp.prod_norm_sq_eq_of_L2]
    simp [e₀, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs]
  have hu : ‖u‖ * ‖u‖ = 1 := by
    rw [← sq, L.symm.norm_map e₀, WithLp.prod_norm_sq_eq_of_L2]
    simp [e₀, WithLp.toLp_fst, WithLp.toLp_snd]
  have hw : ‖w‖ * ‖w‖ = (L w).fst ^ 2 + ‖(L w).snd‖ ^ 2 := by
    rw [← sq, ← L.norm_map w, WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  rw [huw, hu, hw]
  ring

private lemma withLp_orthComplProj_eq {F E : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)) (w : F) :
    ‖L.symm (WithLp.toLp 2 ((1 : ℝ), (0 : E)))‖ = 1 ∧
      (L (EuclideanGeometry.orthComplProj (L.symm (WithLp.toLp 2 ((1 : ℝ), (0 : E)))) w)).snd =
        (L w).snd ∧
      ‖EuclideanGeometry.orthComplProj (L.symm (WithLp.toLp 2 ((1 : ℝ), (0 : E)))) w‖ =
        ‖(L w).snd‖ := by
  set e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  set u : F := L.symm e₀
  have hu : ‖u‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg u) zero_le_one, one_pow, L.symm.norm_map e₀,
      WithLp.prod_norm_sq_eq_of_L2]
    simp [e₀, WithLp.toLp_fst, WithLp.toLp_snd]
  have hLproj : L (EuclideanGeometry.orthComplProj u w) = L w - (L w).fst • e₀ := by
    rw [EuclideanGeometry.orthComplProj_apply_of_norm_eq_one hu, inner_unit_withLp_eq_fst,
      map_sub, map_smul, L.apply_symm_apply]
  have hfst : (L (EuclideanGeometry.orthComplProj u w)).fst = 0 := by
    rw [hLproj]
    simp [e₀, WithLp.toLp_fst]
  have hsnd : (L (EuclideanGeometry.orthComplProj u w)).snd = (L w).snd := by
    rw [hLproj]
    simp [e₀, WithLp.toLp_snd]
  have hnorm : ‖EuclideanGeometry.orthComplProj u w‖ = ‖(L w).snd‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← L.norm_map,
      WithLp.prod_norm_sq_eq_of_L2, hfst, hsnd]
    simp
  exact ⟨hu, hsnd, hnorm⟩

/-- Any Sobolev Lipschitz domain (`Set.IsLipschitzDomain Ω E`) inside a real inner product space `F`
has Lipschitz boundary in the sense of `EuclideanGeometry.HasLipschitzBoundary`. -/
theorem IsLipschitzDomain.hasLipschitzBoundary {F E : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set F} (hΩ : Ω.IsLipschitzDomain E) :
    EuclideanGeometry.HasLipschitzBoundary Ω := by
  rw [Set.isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith] at hΩ
  intro x₀ hx₀
  obtain ⟨K, hx_at⟩ := hΩ x₀ hx₀
  rw [Set.isLipschitzDomainAtWith_iff] at hx_at
  obtain ⟨e, φ, h, r, hex, hc⟩ := hx_at
  set L : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) := e.linearIsometryEquiv
  set u : F := L.symm (WithLp.toLp 2 ((1 : ℝ), (0 : E)))
  have hu : ‖u‖ = 1 := (withLp_orthComplProj_eq L 0).1
  let γ : F → ℝ := fun z ↦ φ (L z).snd
  have hγ : LipschitzWith K γ := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    calc
      dist (γ z₁) (γ z₂) ≤ (K : ℝ) * dist (L z₁).snd (L z₂).snd := hc.lipschitzWith.dist_le_mul _ _
      _ ≤ (K : ℝ) * dist (L z₁) (L z₂) := by
          gcongr
          exact WithLp.dist_snd_le (L z₁) (L z₂)
      _ = (K : ℝ) * dist z₁ z₂ := by rw [L.dist_map]
  refine ⟨u, hu, r, h, hc.toIsLipschitzChart.radius_pos, hc.toIsLipschitzChart.height_pos,
    K, γ, hγ, fun y hy_orth hy_ax ↦ ?_⟩
  have hey : e y = L (y - x₀) := by
    have hv := e.map_vadd x₀ (y - x₀)
    rw [vadd_eq_add, sub_add_cancel, vadd_eq_add, hex, add_zero] at hv
    exact hv
  have hproj := withLp_orthComplProj_eq L (y - x₀)
  have hinner : ⟪u, y - x₀⟫_ℝ = (e y).fst := by
    rw [hey]
    exact inner_unit_withLp_eq_fst L (y - x₀)
  have hcyl : e y ∈ TauCeti.normalCylinder h r := by
    rw [TauCeti.mem_normalCylinder]
    have hlt_fst : |(e y).fst| < h := by rwa [← hinner]
    have hlt_snd : ‖(e y).snd‖ < r := by rwa [hey, ← hproj.2.2]
    exact ⟨(abs_lt.mp hlt_fst).1, (abs_lt.mp hlt_fst).2, hlt_snd⟩
  rw [hc.mem_iff hcyl, ← hinner, hey]
  dsimp only [γ]
  rw [hproj.2.1]

/-- Any set `Ω` inside a real inner product space `F` whose image under an affine isometry
`e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)` satisfies `Set.IsLipschitzDomainWith (e '' Ω) L` has Lipschitz
boundary in the sense of `EuclideanGeometry.HasLipschitzBoundary`. -/
theorem IsLipschitzDomainWith.hasLipschitzBoundary_preimage {F E : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set F} {L : ℝ≥0} (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hΩ : (e '' Ω).IsLipschitzDomainWith L) :
    EuclideanGeometry.HasLipschitzBoundary Ω := by
  have hdom : Ω.IsLipschitzDomain E :=
    Set.isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith.mpr
      fun x hx ↦ ⟨L, ((Set.isLipschitzDomainWith_image_iff e).mp hΩ).2 x hx⟩
  exact hdom.hasLipschitzBoundary

end Set

namespace MeasureTheory

private lemma inner_euclideanSplitJoin_unit {n : ℕ} (hn : 0 < n)
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) :
    ⟪Q.symm (@euclideanSplitJoin n 0 1), w⟫_ℝ = verticalCoord (Q w) := by
  set e_n : EuclideanSpace ℝ (Fin n) := @euclideanSplitJoin n 0 1
  rw [← Q.inner_map_map (Q.symm e_n) w, Q.apply_symm_apply, PiLp.inner_apply]
  let i₀ : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  rw [Finset.sum_eq_single i₀]
  · simp [e_n, i₀, euclideanSplitJoin_apply, verticalCoord_apply_of_pos hn]
  · intro i _ hi
    have hlt : (i : ℕ) < n - 1 := by
      have hi1 : (i : ℕ) < n := i.isLt
      have hi2 : (i : ℕ) ≠ n - 1 := fun heq ↦ hi (Fin.ext heq)
      omega
    simp [e_n, euclideanSplitJoin_apply, hlt]
  · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀

private lemma euclidean_orthComplProj_eq {n : ℕ} (hn : 0 < n)
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) :
    ‖Q.symm (@euclideanSplitJoin n 0 1)‖ = 1 ∧
      tangentialCoord (Q (EuclideanGeometry.orthComplProj
        (Q.symm (@euclideanSplitJoin n 0 1)) w)) = tangentialCoord (Q w) ∧
      ‖EuclideanGeometry.orthComplProj (Q.symm (@euclideanSplitJoin n 0 1)) w‖ =
        ‖tangentialCoord (Q w)‖ := by
  set e_n : EuclideanSpace ℝ (Fin n) := @euclideanSplitJoin n 0 1
  set u : EuclideanSpace ℝ (Fin n) := Q.symm e_n
  have hu : ‖u‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg u) zero_le_one, one_pow, Q.symm.norm_map e_n,
      norm_sq_euclideanSplitJoin hn]
    simp
  have hQproj : Q (EuclideanGeometry.orthComplProj u w) =
      Q w - verticalCoord (Q w) • e_n := by
    rw [EuclideanGeometry.orthComplProj_apply_of_norm_eq_one hu,
      inner_euclideanSplitJoin_unit hn Q w, map_sub, map_smul, Q.apply_symm_apply]
  have htang : tangentialCoord (Q (EuclideanGeometry.orthComplProj u w)) =
      tangentialCoord (Q w) := by
    ext i
    rw [hQproj, tangentialCoord_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      euclideanSplitJoin_apply]
    simp [i.isLt, tangentialCoord_apply]
  have hvert : verticalCoord (Q (EuclideanGeometry.orthComplProj u w)) = 0 := by
    rw [hQproj, verticalCoord_apply_of_pos hn, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      euclideanSplitJoin_apply]
    simp [verticalCoord_apply_of_pos hn]
  have hnorm : ‖EuclideanGeometry.orthComplProj u w‖ = ‖tangentialCoord (Q w)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Q.norm_map,
      ← euclideanSplitJoin_tangentialCoord_verticalCoord
        (Q (EuclideanGeometry.orthComplProj u w)), norm_sq_euclideanSplitJoin hn, htang, hvert]
    ring
  exact ⟨hu, htang, hnorm⟩

/-- Any open subset `Ω` of `EuclideanSpace ℝ (Fin n)` satisfying the uniform boundary graph chart
condition `MeasureTheory.HasLipschitzBoundary r₀ M Ω` satisfies
`EuclideanGeometry.HasLipschitzBoundary Ω`. -/
theorem HasLipschitzBoundary.euclideanHasLipschitzBoundary {n : ℕ} {r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasureTheory.HasLipschitzBoundary r₀ M Ω) :
    EuclideanGeometry.HasLipschitzBoundary Ω := by
  rw [MeasureTheory.hasLipschitzBoundary_iff] at hΩ
  rcases hΩ with ⟨hn, hr₀, hM, -, hcharts⟩
  intro x₀ hx₀
  obtain ⟨C, hcent, -, hlip, hmatch⟩ := hcharts x₀ hx₀
  rw [MeasureTheory.BoundaryGraphChart.matchesCylinder_iff] at hmatch
  set u : EuclideanSpace ℝ (Fin n) := C.rotation.symm (@euclideanSplitJoin n 0 1)
  have hu : ‖u‖ = 1 := (euclidean_orthComplProj_eq hn C.rotation 0).1
  let Mnn : ℝ≥0 := ⟨M, hM.le⟩
  let γ : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ C.profile (tangentialCoord (C.rotation v))
  have hγ : LipschitzWith Mnn γ := by
    refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
    dsimp only [γ]
    rw [Real.dist_eq]
    have hsub_tang : tangentialCoord (C.rotation v₁) - tangentialCoord (C.rotation v₂) =
        tangentialCoord (C.rotation (v₁ - v₂)) := by
      ext i
      simp [tangentialCoord_apply]
    calc
      |C.profile (tangentialCoord (C.rotation v₁)) -
          C.profile (tangentialCoord (C.rotation v₂))|
          ≤ M * ‖tangentialCoord (C.rotation v₁) - tangentialCoord (C.rotation v₂)‖ :=
          hlip _ _
      _ = M * ‖tangentialCoord (C.rotation (v₁ - v₂))‖ := by rw [hsub_tang]
      _ ≤ M * ‖C.rotation (v₁ - v₂)‖ :=
          mul_le_mul_of_nonneg_left (norm_tangentialCoord_le _) hM.le
      _ = (Mnn : ℝ) * dist v₁ v₂ := by rw [C.rotation.norm_map, dist_eq_norm]; rfl
  refine ⟨u, hu, r₀, (2 * M + 2) * r₀, hr₀, by positivity, Mnn, γ, hγ,
    fun y hy_orth hy_ax ↦ ?_⟩
  have hproj := euclidean_orthComplProj_eq hn C.rotation (y - x₀)
  have hinner : ⟪u, y - x₀⟫_ℝ = verticalCoord (C.toCoord y) := by
    rw [BoundaryGraphChart.toCoord_apply, hcent]
    exact inner_euclideanSplitJoin_unit hn C.rotation (y - x₀)
  have htang : tangentialCoord (C.rotation (EuclideanGeometry.orthComplProj u (y - x₀))) =
      tangentialCoord (C.toCoord y) := by
    rw [BoundaryGraphChart.toCoord_apply, hcent]
    exact hproj.2.1
  have hcyl : C.toCoord y ∈ boundaryCylinder n r₀ M := by
    rw [mem_boundaryCylinder]
    refine ⟨?_, ?_⟩
    · rwa [BoundaryGraphChart.toCoord_apply, hcent, ← hproj.2.2]
    · rwa [← hinner]
  have hy_img : y ∈ Ω ↔ C.toCoord y ∈ C.toCoord '' Ω ∩ boundaryCylinder n r₀ M := by
    constructor
    · intro hyΩ
      exact ⟨⟨y, hyΩ, rfl⟩, hcyl⟩
    · rintro ⟨hy_im, -⟩
      rwa [C.mem_image_toCoord, C.fromCoord_toCoord] at hy_im
  rw [hy_img, hmatch.1]
  simp only [Set.mem_ofPred_eq, hcyl, true_and, γ, htang, hinner]

/-- Every bounded Lipschitz domain (`MeasureTheory.IsBoundedLipschitzDomain Ω`) in
`EuclideanSpace ℝ (Fin n)` satisfies `EuclideanGeometry.HasLipschitzBoundary Ω`. -/
theorem IsBoundedLipschitzDomain.euclideanHasLipschitzBoundary {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) :
    EuclideanGeometry.HasLipschitzBoundary Ω := by
  rw [MeasureTheory.isBoundedLipschitzDomain_iff] at hΩ
  rcases hΩ with ⟨_, _, _, hL⟩
  exact hL.euclideanHasLipschitzBoundary

end MeasureTheory

end UpstreamBridges
