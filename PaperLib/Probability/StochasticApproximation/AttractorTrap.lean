module

public import PaperLib.Probability.StochasticApproximation.LyapunovLimit

/-!
# Attractor Recurrence, Set-Lyapunov Inclusion, Quadratic-Sink Convergence, and
  Unstable-Zero Dichotomy

Basins of attraction for continuous-time dynamical semigroups, compactness upgrade from pointwise
basin inclusion to uniform attraction, Benaïm's infinite-visits attractor theorem together with a
homoclinic unit-circle counterexample demonstrating sharpness of neighborhood uniform attraction,
Benaïm's set-Lyapunov limit-set inclusion principle, one-dimensional discrete quadratic-sink
perturbation convergence, and the Pemantle–Renlund unstable-zero trap dichotomy (both deterministic
and almost-sure formulations).

## Main declarations

* `Dynamics.Semigroup.basinOfAttraction`, `Dynamics.Semigroup.basinOfAttraction_def`,
  `Dynamics.Semigroup.mem_basinOfAttraction_iff`,
  `Dynamics.Semigroup.mem_basinOfAttraction_iff_tendsto_infDist`,
  `Dynamics.Semigroup.uniformlyAttracts_of_isCompact_subset_basinOfAttraction`,
  `Dynamics.Semigroup.uniformlyAttracts_of_isCompact_of_isOpen`: basin of attraction and compactness
  upgrade from pointwise attraction to uniform attraction.
* `Dynamics.Semigroup.basinOfAttraction_singleton_zero_expContractionFlow`,
  `Dynamics.Semigroup.basinOfAttraction_singleton_zero_expContractionFlow_zero`,
  `Dynamics.Semigroup.one_mem_and_not_mem_basinOfAttraction_singleton_zero`,
  `Dynamics.Semigroup.exists_mem_and_not_mem_basinOfAttraction_singleton_zero`: positive and
  negative witnesses for `Dynamics.Semigroup.basinOfAttraction` on `ℝ` and on nontrivial real
  normed spaces.
* `ProbabilityTheory.aptOmegaLimit_subset_of_tendsto_infEDist`,
  `ProbabilityTheory.IsAsymptoticPseudotrajectory.tendsto_infEDist_of_uniformlyAttracts`,
  `ProbabilityTheory.IsAsymptoticPseudotrajectory.tendsto_infEDist_of_isCompact_subset_basin`,
  `ProbabilityTheory.IsAsymptoticPseudotrajectory.tendsto_infDist_of_isCompact_subset_basin`,
  `ProbabilityTheory.exists_isAsymptoticPseudotrajectory_infinite_visits_not_subset_aptOmegaLimit`:
  Benaïm's infinite-visits theorem and sharpness counterexample on the unit circle.
* `ProbabilityTheory.IsAsymptoticPseudotrajectory.aptOmegaLimit_subset_of_setLyapunov`:
  Benaïm's set-Lyapunov limit-set inclusion and distance decay `infEDist (X t) Λ → 0`,
  `infDist (X t) Λ → 0`.
* `ProbabilityTheory.tendsto_zero_of_quadratic_sink_perturbation`: one-dimensional discrete
  quadratic-sink perturbation convergence `x_n → 0`.
* `ProbabilityTheory.forall_lt_eventually_le_iff_le_liminf_ereal`,
  `ProbabilityTheory.renlund_dichotomy_of_cauchySeq`,
  `ProbabilityTheory.renlund_dichotomy_of_cauchySeq_succ`,
  `ProbabilityTheory.renlund_dichotomy_ae`: deterministic and almost-sure Pemantle–Renlund
  unstable-zero trap dichotomy.
-/

public section

open Filter Finset Set
open scoped NNReal ENNReal Topology MeasureTheory

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

/-! ### Basin of attraction, compact uniform upgrade, and Benaïm's infinite-visits theorem -/

section BasinPseudoEMetric

variable {M : Type*} [PseudoEMetricSpace M]

/-- The basin of attraction `{x : M | Tendsto (fun t ↦ Metric.infEDist (S t x) A) atTop (𝓝 0)}`
of a target set `A ⊆ M` under a continuous-time family `S : ℝ → M → M`. -/
def basinOfAttraction (S : ℝ → M → M) (A : Set M) : Set M :=
  {x : M | Tendsto (fun t ↦ Metric.infEDist (S t x) A) atTop (𝓝 0)}

/-- Function-level definitional equality for `Dynamics.Semigroup.basinOfAttraction`. -/
lemma basinOfAttraction_def (S : ℝ → M → M) (A : Set M) :
    basinOfAttraction S A =
      {x : M | Tendsto (fun t ↦ Metric.infEDist (S t x) A) atTop (𝓝 0)} := by
  rfl

/-- Membership characterization for `Dynamics.Semigroup.basinOfAttraction`. -/
@[simp, grind =]
lemma mem_basinOfAttraction_iff {S : ℝ → M → M} {A : Set M} {x : M} :
    x ∈ basinOfAttraction S A ↔
      Tendsto (fun t ↦ Metric.infEDist (S t x) A) atTop (𝓝 0) := by
  rfl

/-- A forward-invariant subset `A ⊆ M` is contained in its own basin of attraction. -/
lemma subset_basinOfAttraction_of_isForwardInvariant {S : ℝ → M → M} {A : Set M}
    (hA : IsForwardInvariant S A) : A ⊆ basinOfAttraction S A := by
  intro x hx
  rw [mem_basinOfAttraction_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (Metric.infEDist_zero_of_mem (IsForwardInvariant.mem_of_mem hA ht hx)).symm

/-- Any subset `D ⊆ M` with `hausdorffESemidist (S t '' D) A → 0` lies in
`basinOfAttraction S A`. -/
lemma subset_basinOfAttraction_of_tendsto_hausdorffESemidist {S : ℝ → M → M} {A D : Set M}
    (h : Tendsto (fun t ↦ Metric.hausdorffESemidist (S t '' D) A) atTop (𝓝 0)) :
    D ⊆ basinOfAttraction S A := by
  intro x hx
  rw [mem_basinOfAttraction_iff]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ zero_le) (fun _ ↦ Metric.infEDist_le_hausdorffESemidist ⟨x, hx, rfl⟩)

end BasinPseudoEMetric

section BasinPseudoMetric

variable {M : Type*} [PseudoMetricSpace M]

/-- Real `Metric.infDist` characterization of `Dynamics.Semigroup.basinOfAttraction` when `A` is
nonempty (guarding against `Metric.infDist x ∅ = 0`). -/
theorem mem_basinOfAttraction_iff_tendsto_infDist {S : ℝ → M → M} {A : Set M}
    (hA : A.Nonempty) {x : M} :
    x ∈ basinOfAttraction S A ↔
      Tendsto (fun t ↦ Metric.infDist (S t x) A) atTop (𝓝 0) := by
  rw [mem_basinOfAttraction_iff]
  constructor
  · intro h
    simpa [Metric.infDist, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  · intro h
    have hofReal :
        Tendsto (fun t ↦ ENNReal.ofReal (Metric.infDist (S t x) A)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h
    exact hofReal.congr fun t ↦ ENNReal.ofReal_toReal (Metric.infEDist_ne_top hA)

/-- Any set `D` uniformly attracted by `A` lies in `basinOfAttraction S A`. -/
lemma UniformlyAttracts.subset_basinOfAttraction {S : ℝ → M → M} {A D : Set M}
    (h : UniformlyAttracts S A D) : D ⊆ basinOfAttraction S A :=
  subset_basinOfAttraction_of_tendsto_hausdorffESemidist h

/-- **Compactness upgrade for uniform attraction from an open neighborhood**: if `S` is a
continuous dynamical semigroup on a pseudometric space `M`, `U ⊆ M` is uniformly attracted by `A`
and contains a uniform open thickening `Metric.thickening δ A ⊆ U` (`δ > 0`), and
`K ⊆ basinOfAttraction S A` is compact, then `S` uniformly attracts `K` to `A`. -/
theorem uniformlyAttracts_of_isCompact_subset_basinOfAttraction
    {S : ℝ → M → M} (hS : IsContinuousSemigroup S) {A U K : Set M} {δ : ℝ}
    (hδ : 0 < δ) (hthick : Metric.thickening δ A ⊆ U) (hU_attr : UniformlyAttracts S A U)
    (hK : IsCompact K) (hKB : K ⊆ basinOfAttraction S A) :
    UniformlyAttracts S A K := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact uniformlyAttracts_empty S A
  have hex : ∀ x ∈ K, ∃ T ≥ (0 : ℝ), S T x ∈ Metric.thickening δ A := by
    intro x hx
    have hlim := mem_basinOfAttraction_iff.mp (hKB hx)
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
    obtain ⟨T, hT_nn, hT_lt⟩ :=
      ((eventually_ge_atTop (0 : ℝ)).and (hlim.eventually (gt_mem_nhds hpos))).exists
    exact ⟨T, hT_nn, hT_lt⟩
  choose! T hT_nn hT_mem using hex
  let V : M → Set M := fun x ↦ S (T x) ⁻¹' Metric.thickening δ A
  have hV_open : ∀ x ∈ K, IsOpen (V x) := fun x hx ↦
    Metric.isOpen_thickening.preimage (hS.continuous_map (hT_nn x hx))
  have hK_cov : K ⊆ ⋃ x ∈ K, V x := fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, hT_mem x hx⟩
  obtain ⟨F, hFK, hF_fin, hF_cov⟩ := hK.elim_finite_subcover_image hV_open hK_cov
  have hF_ne : hF_fin.toFinset.Nonempty := by
    rcases hK_ne with ⟨x₀, hx₀⟩
    obtain ⟨y, hyF, _⟩ := mem_iUnion₂.mp (hF_cov hx₀)
    exact ⟨y, hF_fin.mem_toFinset.mpr hyF⟩
  let Tmax : ℝ := hF_fin.toFinset.sup' hF_ne T
  rw [uniformlyAttracts_iff, ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp
    ((ENNReal.tendsto_nhds_zero.mp (uniformlyAttracts_iff.mp hU_attr)) ε hε)
  refine eventually_atTop.mpr ⟨Tmax + max t₁ 0, fun t ht ↦ ?_⟩
  refine Metric.hausdorffESemidist_le_iff.mpr ?_
  rintro _ ⟨z, hzK, rfl⟩
  obtain ⟨y, hyF, hzV⟩ := mem_iUnion₂.mp (hF_cov hzK)
  have hTy_nn : 0 ≤ T y := hT_nn y (hFK hyF)
  have hTy_le : T y ≤ Tmax := Finset.le_sup' T (hF_fin.mem_toFinset.mpr hyF)
  have hsub_nn : 0 ≤ t - T y := by linarith [le_max_right t₁ 0]
  have hsub_ge : t₁ ≤ t - T y := by linarith [le_max_left t₁ 0]
  have hzU : S (T y) z ∈ U := hthick hzV
  have heq : S t z = S (t - T y) (S (T y) z) := by
    rw [← hS.map_add hsub_nn hTy_nn z, sub_add_cancel]
  rw [heq]
  exact (Metric.infEDist_le_hausdorffESemidist (s := S (t - T y) '' U) ⟨S (T y) z, hzU, rfl⟩).trans
    (ht₁ (t - T y) hsub_ge)

/-- Compact-target specialization of `uniformlyAttracts_of_isCompact_subset_basinOfAttraction`:
when `A` is compact and `U` is an open set with `A ⊆ U` uniformly attracted by `A`, some positive
thickening of `A` lies in `U`, so every compact `K ⊆ basinOfAttraction S A` is uniformly attracted
by `A`. -/
theorem uniformlyAttracts_of_isCompact_of_isOpen
    {S : ℝ → M → M} (hS : IsContinuousSemigroup S) {A U K : Set M}
    (hA_comp : IsCompact A) (hU_open : IsOpen U) (hAU : A ⊆ U)
    (hU_attr : UniformlyAttracts S A U) (hK : IsCompact K) (hKB : K ⊆ basinOfAttraction S A) :
    UniformlyAttracts S A K := by
  obtain ⟨δ, hδ_pos, hcthick⟩ := hA_comp.exists_cthickening_subset_open hU_open hAU
  exact uniformlyAttracts_of_isCompact_subset_basinOfAttraction hS hδ_pos
    ((Metric.thickening_subset_cthickening δ A).trans hcthick) hU_attr hK hKB

end BasinPseudoMetric

section BasinWitnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For every contraction rate `γ > 0` on a real normed space `E`, the basin of attraction of `{0}`
under the linear exponential contraction semigroup `expContractionFlow γ` is the entire space
`Set.univ`. -/
theorem basinOfAttraction_singleton_zero_expContractionFlow {γ : ℝ} (hγ : 0 < γ) :
    basinOfAttraction (expContractionFlow γ) ({0} : Set E) = Set.univ :=
  eq_univ_iff_forall.mpr fun x ↦
    UniformlyAttracts.subset_basinOfAttraction
      (uniformlyAttracts_singleton_expContractionFlow hγ x) rfl

/-- Under the stationary semigroup `expContractionFlow 0` (`S t x = x`) on a real normed space `E`,
the basin of attraction of `{0}` equals `{0}`. -/
theorem basinOfAttraction_singleton_zero_expContractionFlow_zero :
    basinOfAttraction (expContractionFlow (E := E) 0) ({0} : Set E) = {0} := by
  ext x
  rw [mem_basinOfAttraction_iff_tendsto_infDist (Set.singleton_nonempty 0), mem_singleton_iff]
  simp only [expContractionFlow_apply, neg_zero, zero_mul, Real.exp_zero, one_smul,
    Metric.infDist_singleton, dist_zero_right]
  exact ⟨fun h ↦ norm_eq_zero.mp (tendsto_nhds_unique h tendsto_const_nhds).symm,
    fun hx ↦ by simp [hx]⟩

/-- Concrete positive and negative witness on `ℝ`: the point `1 : ℝ` lies in the basin of
attraction of `{0}` under the exponential contraction `S t x = Real.exp (-t) * x`, whereas `1 : ℝ`
does not lie in the basin of attraction of `{0}` under the constant identity flow `S t x = x`. -/
theorem one_mem_and_not_mem_basinOfAttraction_singleton_zero :
    (1 : ℝ) ∈ basinOfAttraction (fun t (x : ℝ) ↦ Real.exp (-t) * x) ({0} : Set ℝ) ∧
      (1 : ℝ) ∉ basinOfAttraction (fun (_ : ℝ) (x : ℝ) ↦ x) ({0} : Set ℝ) := by
  have h1 : (fun t (x : ℝ) ↦ Real.exp (-t) * x) = expContractionFlow (E := ℝ) 1 := by
    ext t x; simp [expContractionFlow_apply]
  have h0 : (fun (_ : ℝ) (x : ℝ) ↦ x) = expContractionFlow (E := ℝ) 0 := by
    ext t x; simp [expContractionFlow_apply]
  rw [h1, h0, basinOfAttraction_singleton_zero_expContractionFlow zero_lt_one,
    basinOfAttraction_singleton_zero_expContractionFlow_zero]
  exact ⟨trivial, one_ne_zero⟩

/-- Non-vacuity and non-tautology witness on any nontrivial real normed space `E`: there exist a
nonzero point `v ≠ 0` and two continuous dynamical semigroups on `E` (exponential contraction
`expContractionFlow 1` and stationary identity `expContractionFlow 0`) such that `v` belongs to
`basinOfAttraction (expContractionFlow 1) {0}` while `v` does not belong to
`basinOfAttraction (expContractionFlow 0) {0}`. -/
theorem exists_mem_and_not_mem_basinOfAttraction_singleton_zero [Nontrivial E] :
    ∃ v : E, v ≠ 0 ∧
      v ∈ basinOfAttraction (expContractionFlow 1) ({0} : Set E) ∧
      v ∉ basinOfAttraction (expContractionFlow 0) ({0} : Set E) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  rw [basinOfAttraction_singleton_zero_expContractionFlow zero_lt_one,
    basinOfAttraction_singleton_zero_expContractionFlow_zero]
  exact ⟨v, hv, trivial, hv⟩

end BasinWitnesses

end Dynamics.Semigroup

namespace ProbabilityTheory

/-! ### Benaïm's infinite-visits theorem and neighborhood-stability sharpness -/

section BenaimInfiniteVisits

variable {M : Type*} [PseudoMetricSpace M]

/-- If `Tendsto (fun t ↦ Metric.infEDist (X t) A) atTop (𝓝 0)` and `A ⊆ M` is closed, then
`aptOmegaLimit X ⊆ A`. -/
theorem aptOmegaLimit_subset_of_tendsto_infEDist {X : ℝ → M} {A : Set M} (hA_closed : IsClosed A)
    (htend : Tendsto (fun t ↦ Metric.infEDist (X t) A) atTop (𝓝 0)) :
    aptOmegaLimit X ⊆ A := by
  intro z hz
  obtain ⟨τ, hτ_top, hτ_lim⟩ := mem_aptOmegaLimit_iff.mp hz
  have hz_edist : Tendsto (fun k ↦ Metric.infEDist (X (τ k)) A) atTop
      (𝓝 (Metric.infEDist z A)) :=
    (Metric.continuous_infEDist.tendsto z).comp hτ_lim
  have hz_zero : Metric.infEDist z A = 0 :=
    tendsto_nhds_unique hz_edist (htend.comp hτ_top)
  exact (Metric.mem_iff_infEDist_zero_of_closed hA_closed).mpr hz_zero

/-- **Benaïm's infinite-visits theorem (uniform-attraction form)**: let `S : ℝ → M → M` be any
family of maps on a pseudometric space `M` and let `X : ℝ → M` satisfy
`IsAsymptoticPseudotrajectory S X`. Suppose `A ⊆ M` is closed, `δ > 0` satisfies
`PaperLib.Dynamics.Semigroup.UniformlyAttracts S A (Metric.thickening δ A)`, and `K ⊆ M` satisfies
`PaperLib.Dynamics.Semigroup.UniformlyAttracts S A K`. If there exists `τ : ℕ → ℝ` with
`Tendsto τ atTop atTop` and `∀ k, X (τ k) ∈ K`, then
`Tendsto (fun t ↦ Metric.infEDist (X t) A) atTop (𝓝 0)` and `aptOmegaLimit X ⊆ A`. -/
theorem IsAsymptoticPseudotrajectory.tendsto_infEDist_of_uniformlyAttracts
    {S : ℝ → M → M} {X : ℝ → M} (hAPT : IsAsymptoticPseudotrajectory S X)
    {A K : Set M} (hA_closed : IsClosed A) {δ : ℝ} (hδ : 0 < δ)
    (hU_attr : PaperLib.Dynamics.Semigroup.UniformlyAttracts S A (Metric.thickening δ A))
    (hK_attr : PaperLib.Dynamics.Semigroup.UniformlyAttracts S A K)
    {τ : ℕ → ℝ} (hτ_top : Tendsto τ atTop atTop) (hτ_mem : ∀ k, X (τ k) ∈ K) :
    Tendsto (fun t ↦ Metric.infEDist (X t) A) atTop (𝓝 0) ∧ aptOmegaLimit X ⊆ A := by
  have htend : Tendsto (fun t ↦ Metric.infEDist (X t) A) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε_enn hε_enn
    obtain ⟨ε_r, _, hε_r_pos_enn, hε_r_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε_enn
    have hε_r_pos : 0 < ε_r := ENNReal.ofReal_pos.mp hε_r_pos_enn
    let η : ℝ := min (δ / 3) (ε_r / 2)
    have hη_pos : 0 < η := lt_min (by positivity) (half_pos hε_r_pos)
    have hη_enn_pos : (0 : ℝ≥0∞) < ENNReal.ofReal η := ENNReal.ofReal_pos.mpr hη_pos
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
      ((ENNReal.tendsto_nhds_zero.mp (PaperLib.Dynamics.Semigroup.uniformlyAttracts_iff.mp hU_attr))
        (ENNReal.ofReal η) hη_enn_pos)
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
      ((ENNReal.tendsto_nhds_zero.mp (PaperLib.Dynamics.Semigroup.uniformlyAttracts_iff.mp hK_attr))
        (ENNReal.ofReal η) hη_enn_pos)
    let T : ℝ := max (max T₁ T₂) 1
    have hT_pos : 0 < T := zero_lt_one.trans_le (le_max_right _ _)
    have hT_ge₁ : T₁ ≤ T := (le_max_left T₁ T₂).trans (le_max_left _ _)
    have hT_ge₂ : T₂ ≤ T := (le_max_right T₁ T₂).trans (le_max_left _ _)
    obtain ⟨t₀, ht₀⟩ := isAsymptoticPseudotrajectory_iff.mp hAPT (2 * T) (by positivity) η hη_pos
    obtain ⟨k₀, hk₀⟩ := (hτ_top.eventually_ge_atTop t₀).exists
    have h_step_le : ∀ t_base ≥ t₀, ∀ s ∈ Set.Icc T (2 * T),
        X t_base ∈ K ∪ Metric.thickening δ A →
          Metric.infEDist (X (t_base + s)) A ≤ ENNReal.ofReal (2 * η) := by
      intro t_base ht_base s hs hmem
      have hdist : edist (X (t_base + s)) (S s (X t_base)) ≤ ENNReal.ofReal η := by
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal
          (ht₀ t_base ht_base s ⟨hT_pos.le.trans hs.1, hs.2⟩).le
      have hS_edist : Metric.infEDist (S s (X t_base)) A ≤ ENNReal.ofReal η := by
        rcases hmem with hK_in | hU_in
        · exact (Metric.infEDist_le_hausdorffESemidist (s := S s '' K) ⟨X t_base, hK_in, rfl⟩).trans
            (hT₂ s (hT_ge₂.trans hs.1))
        · exact (Metric.infEDist_le_hausdorffESemidist (s := S s '' Metric.thickening δ A)
            ⟨X t_base, hU_in, rfl⟩).trans (hT₁ s (hT_ge₁.trans hs.1))
      calc
        Metric.infEDist (X (t_base + s)) A
          ≤ Metric.infEDist (S s (X t_base)) A + edist (X (t_base + s)) (S s (X t_base)) :=
            Metric.infEDist_le_infEDist_add_edist
        _ ≤ ENNReal.ofReal η + ENNReal.ofReal η := add_le_add hS_edist hdist
        _ = ENNReal.ofReal (2 * η) := by rw [← ENNReal.ofReal_add hη_pos.le hη_pos.le, two_mul]
    have h_ind : ∀ m : ℕ, X (τ k₀ + (m : ℝ) * T) ∈ K ∪ Metric.thickening δ A := by
      intro m
      induction m with
      | zero =>
        rw [Nat.cast_zero, zero_mul, add_zero]
        exact Or.inl (hτ_mem k₀)
      | succ j ih =>
        refine Or.inr ?_
        rw [Metric.mem_thickening_iff_infEDist_lt]
        have heq : τ k₀ + ((j + 1 : ℕ) : ℝ) * T = (τ k₀ + (j : ℝ) * T) + T := by
          push_cast; ring
        rw [heq]
        have hbase : t₀ ≤ τ k₀ + (j : ℝ) * T :=
          hk₀.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hT_pos.le))
        have hle := h_step_le (τ k₀ + (j : ℝ) * T) hbase T ⟨le_rfl, by linarith⟩ ih
        have hlt : 2 * η < δ := by linarith [min_le_left (δ / 3) (ε_r / 2)]
        exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr hlt)
    refine eventually_atTop.mpr ⟨τ k₀ + T, fun t ht ↦ ?_⟩
    let m : ℕ := ⌊(t - τ k₀) / T⌋₊ - 1
    have hdiv_ge1 : 1 ≤ (t - τ k₀) / T := (one_le_div hT_pos).mpr (by linarith)
    have hfl_ge1 : 1 ≤ ⌊(t - τ k₀) / T⌋₊ := Nat.one_le_iff_ne_zero.mpr
      (Nat.floor_pos.mpr hdiv_ge1).ne'
    have hm_cast : (m : ℝ) + 1 = (⌊(t - τ k₀) / T⌋₊ : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hfl_ge1
    let s : ℝ := t - (τ k₀ + (m : ℝ) * T)
    have hs_ge : T ≤ s := by
      have hfl_le : (⌊(t - τ k₀) / T⌋₊ : ℝ) * T ≤ t - τ k₀ :=
        (le_div_iff₀ hT_pos).mp (Nat.floor_le (by positivity))
      dsimp only [s]
      nlinarith
    have hs_le : s ≤ 2 * T := by
      have hlt_fl : (t - τ k₀) / T < (⌊(t - τ k₀) / T⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlt_mul : t - τ k₀ < ((⌊(t - τ k₀) / T⌋₊ : ℝ) + 1) * T :=
        (div_lt_iff₀ hT_pos).mp hlt_fl
      dsimp only [s]
      nlinarith
    have hbase : t₀ ≤ τ k₀ + (m : ℝ) * T :=
      hk₀.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) hT_pos.le))
    have ht_eq : t = (τ k₀ + (m : ℝ) * T) + s := by dsimp only [s]; ring
    have hle := ht_eq ▸ h_step_le (τ k₀ + (m : ℝ) * T) hbase s ⟨hs_ge, hs_le⟩ (h_ind m)
    have h2η_le : ENNReal.ofReal (2 * η) ≤ ENNReal.ofReal ε_r :=
      ENNReal.ofReal_le_ofReal (by linarith [min_le_right (δ / 3) (ε_r / 2)])
    exact (hle.trans h2η_le).trans hε_r_lt.le
  exact ⟨htend, aptOmegaLimit_subset_of_tendsto_infEDist hA_closed htend⟩

/-- **Benaïm's infinite-visits / compact-attraction theorem**: let `S : ℝ → M → M` be a continuous
dynamical semigroup on a pseudometric space `M` (or metric space `M`), `X : ℝ → M` satisfy
`IsAsymptoticPseudotrajectory S X`, `A ⊆ M` be closed admitting `δ > 0` such that
`PaperLib.Dynamics.Semigroup.UniformlyAttracts S A (Metric.thickening δ A)`, and
`K ⊆ Dynamics.Semigroup.basinOfAttraction S A` be compact. If there exists `τ : ℕ → ℝ` with
`Tendsto τ atTop atTop` and `∀ k, X (τ k) ∈ K`, then
`Tendsto (fun t ↦ Metric.infEDist (X t) A) atTop (𝓝 0)` and `aptOmegaLimit X ⊆ A`. -/
theorem IsAsymptoticPseudotrajectory.tendsto_infEDist_of_isCompact_subset_basin
    {S : ℝ → M → M} (hS : PaperLib.Dynamics.Semigroup.IsContinuousSemigroup S)
    {X : ℝ → M} (hAPT : IsAsymptoticPseudotrajectory S X)
    {A K : Set M} (hA_closed : IsClosed A) {δ : ℝ} (hδ : 0 < δ)
    (hU_attr : PaperLib.Dynamics.Semigroup.UniformlyAttracts S A (Metric.thickening δ A))
    (hK : IsCompact K) (hKB : K ⊆ Dynamics.Semigroup.basinOfAttraction S A)
    {τ : ℕ → ℝ} (hτ_top : Tendsto τ atTop atTop) (hτ_mem : ∀ k, X (τ k) ∈ K) :
    Tendsto (fun t ↦ Metric.infEDist (X t) A) atTop (𝓝 0) ∧ aptOmegaLimit X ⊆ A :=
  hAPT.tendsto_infEDist_of_uniformlyAttracts hA_closed hδ hU_attr
    (Dynamics.Semigroup.uniformlyAttracts_of_isCompact_subset_basinOfAttraction
      hS hδ Subset.rfl hU_attr hK hKB) hτ_top hτ_mem

/-- Real `Metric.infDist` corollary of Benaïm's infinite-visits theorem when `A` is closed (note
`K` is nonempty via `X (τ 0) ∈ K`, forcing `A.Nonempty` from `UniformlyAttracts S A K`). -/
theorem IsAsymptoticPseudotrajectory.tendsto_infDist_of_isCompact_subset_basin
    {S : ℝ → M → M} (hS : PaperLib.Dynamics.Semigroup.IsContinuousSemigroup S)
    {X : ℝ → M} (hAPT : IsAsymptoticPseudotrajectory S X)
    {A K : Set M} (hA_closed : IsClosed A) {δ : ℝ} (hδ : 0 < δ)
    (hU_attr : PaperLib.Dynamics.Semigroup.UniformlyAttracts S A (Metric.thickening δ A))
    (hK : IsCompact K) (hKB : K ⊆ Dynamics.Semigroup.basinOfAttraction S A)
    {τ : ℕ → ℝ} (hτ_top : Tendsto τ atTop atTop) (hτ_mem : ∀ k, X (τ k) ∈ K) :
    A.Nonempty ∧ Tendsto (fun t ↦ Metric.infDist (X t) A) atTop (𝓝 0) ∧ aptOmegaLimit X ⊆ A := by
  have hK_attr := Dynamics.Semigroup.uniformlyAttracts_of_isCompact_subset_basinOfAttraction
    hS hδ Subset.rfl hU_attr hK hKB
  have hA_ne : A.Nonempty := hK_attr.nonempty_of_nonempty ⟨X (τ 0), hτ_mem 0⟩
  obtain ⟨htend_edist, hsub⟩ :=
    hAPT.tendsto_infEDist_of_uniformlyAttracts hA_closed hδ hU_attr
      hK_attr hτ_top hτ_mem
  have htend_dist : Tendsto (fun t ↦ Metric.infDist (X t) A) atTop (𝓝 0) := by
    simpa [Metric.infDist, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_edist
  exact ⟨hA_ne, htend_dist, hsub⟩

end BenaimInfiniteVisits

section HomoclinicCounterexample

private def unitCircleSet : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1}

private lemma isCompact_unitCircleSet : IsCompact unitCircleSet := by
  have hclosed : IsClosed unitCircleSet :=
    isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  refine (isCompact_closedBall ((0, 0) : ℝ × ℝ) 1).of_isClosed_subset hclosed fun p hp ↦ ?_
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
  have hp1 : |p.1| ≤ 1 := by
    nlinarith [sq_abs p.1, sq_nonneg p.2, sq_nonneg (|p.1| - 1), show p.1 ^ 2 + p.2 ^ 2 = 1 from hp]
  have hp2 : |p.2| ≤ 1 := by
    nlinarith [sq_abs p.2, sq_nonneg p.1, sq_nonneg (|p.2| - 1), show p.1 ^ 2 + p.2 ^ 2 = 1 from hp]
  exact max_le hp1 hp2

private noncomputable def stereographicPoint (u : ℝ) : ℝ × ℝ :=
  (1 - 2 / (1 + u ^ 2), 2 * u / (1 + u ^ 2))

private lemma stereographicPoint_mem_unitCircleSet (u : ℝ) :
    stereographicPoint u ∈ unitCircleSet := by
  change (1 - 2 / (1 + u ^ 2)) ^ 2 + (2 * u / (1 + u ^ 2)) ^ 2 = 1
  field_simp [show 1 + u ^ 2 ≠ 0 by positivity]; ring

private lemma continuous_stereographicPoint : Continuous stereographicPoint := by
  refine Continuous.prodMk ?_ ?_
  · exact continuous_const.sub (continuous_const.div
      (continuous_const.add (continuous_id.pow 2)) fun u ↦ by positivity)
  · exact (continuous_const.mul continuous_id).div
      (continuous_const.add (continuous_id.pow 2)) fun u ↦ by positivity

private lemma tendsto_stereographicPoint_atTop :
    Tendsto stereographicPoint atTop (𝓝 ((1, 0) : ℝ × ℝ)) := by
  have hden : Tendsto (fun u : ℝ ↦ 1 + u ^ 2) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have h1 : Tendsto (fun u : ℝ ↦ 1 - 2 / (1 + u ^ 2)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
  have h2 : Tendsto (fun u : ℝ ↦ 2 * u / (1 + u ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun u : ℝ ↦ 2 / u)
      (eventually_ge_atTop (1 : ℝ) |>.mono fun u hu ↦ ?_)
      (tendsto_const_nhds.div_atTop tendsto_id)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact h1.prodMk_nhds h2

private lemma exists_stereographicPoint_neg_dist_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ M₂ : ℝ, ∀ u ≤ M₂, dist (stereographicPoint u) (1, 0) < ε := by
  have hneg : Tendsto (fun u : ℝ ↦ stereographicPoint (-u)) atTop (𝓝 ((1, 0) : ℝ × ℝ)) := by
    have hsymm : (fun u : ℝ ↦ stereographicPoint (-u)) =
        fun u ↦ ((stereographicPoint u).1, -(stereographicPoint u).2) := by
      ext u
      · simp [stereographicPoint]
      · simp [stereographicPoint]; ring
    rw [hsymm]
    simpa using (continuous_fst.tendsto ((1, 0) : ℝ × ℝ) |>.comp
      tendsto_stereographicPoint_atTop).prodMk_nhds
      ((continuous_neg.comp continuous_snd).tendsto ((1, 0) : ℝ × ℝ) |>.comp
        tendsto_stereographicPoint_atTop)
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hneg ε hε
  exact ⟨-R, fun u hu ↦ by simpa using hR (-u) (by linarith)⟩

private noncomputable def homoclinicCircleStep (t : ℝ) (p : unitCircleSet) : unitCircleSet := by
  classical
  exact if p.val = (1, 0) then ⟨(1, 0), by norm_num [unitCircleSet]⟩
  else ⟨stereographicPoint (p.val.2 / (1 - p.val.1) + t), stereographicPoint_mem_unitCircleSet _⟩

private lemma one_sub_fst_pos_of_mem_unitCircleSet {p : ℝ × ℝ} (hp : p ∈ unitCircleSet)
    (hne : p ≠ (1, 0)) : 0 < 1 - p.1 := by
  have hp_eq : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
  rcases eq_or_lt_of_le (show p.1 ≤ 1 by nlinarith [sq_nonneg p.2, sq_nonneg (p.1 - 1)]) with
    hp1 | hlt
  · exact absurd (Prod.ext hp1 (by nlinarith)) hne
  · linarith

private lemma stereographicPoint_coord_inv {p : ℝ × ℝ} (hp : p ∈ unitCircleSet)
    (hne : p ≠ (1, 0)) : stereographicPoint (p.2 / (1 - p.1)) = p := by
  have hne0 : 1 - p.1 ≠ 0 := (one_sub_fst_pos_of_mem_unitCircleSet hp hne).ne'
  have hp_eq : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
  have hsum : 1 + (p.2 / (1 - p.1)) ^ 2 = 2 / (1 - p.1) := by field_simp [hne0]; nlinarith
  ext <;> dsimp only [stereographicPoint] <;> rw [hsum] <;> field_simp [hne0]
  ring

private lemma homoclinicCircleStep_stereographic (t u : ℝ) :
    homoclinicCircleStep t ⟨stereographicPoint u, stereographicPoint_mem_unitCircleSet u⟩ =
      ⟨stereographicPoint (u + t), stereographicPoint_mem_unitCircleSet (u + t)⟩ := by
  have hne : stereographicPoint u ≠ (1, 0) := fun h ↦ by
    have := congr_arg Prod.fst h; dsimp only [stereographicPoint] at this
    linarith [show 0 < 2 / (1 + u ^ 2) by positivity]
  have hu : (stereographicPoint u).2 / (1 - (stereographicPoint u).1) = u := by
    dsimp only [stereographicPoint]; field_simp [show 1 + u ^ 2 ≠ 0 by positivity]; ring
  classical
  ext1; rw [homoclinicCircleStep, ite_eq_right hne]; dsimp only; rw [hu]

private lemma isContinuousSemigroup_homoclinicCircleStep :
    PaperLib.Dynamics.Semigroup.IsContinuousSemigroup homoclinicCircleStep := by
  classical
  refine ⟨fun p ↦ ?_, fun t s _ _ p ↦ ?_, fun t _ ↦ continuous_iff_continuousAt.mpr fun p₀ ↦ ?_⟩
  · by_cases hp : p.val = (1, 0)
    · ext1; simp [homoclinicCircleStep, hp]
    · ext1; rw [homoclinicCircleStep, ite_eq_right hp]; dsimp only
      rw [add_zero]; exact stereographicPoint_coord_inv p.property hp
  · by_cases hp : p.val = (1, 0)
    · have hp' : homoclinicCircleStep s p = ⟨(1, 0), by norm_num [unitCircleSet]⟩ := by
        ext1; simp [homoclinicCircleStep, hp]
      rw [hp']; ext1; simp [homoclinicCircleStep, hp]
    · have hs : homoclinicCircleStep s p = ⟨stereographicPoint (p.val.2 / (1 - p.val.1) + s),
          stereographicPoint_mem_unitCircleSet _⟩ := by
        ext1; rw [homoclinicCircleStep, ite_eq_right hp]
      rw [hs, homoclinicCircleStep_stereographic]; ext1
      rw [homoclinicCircleStep, ite_eq_right hp]; dsimp only; congr 1; ring
  · by_cases hp₀ : p₀.val = (1, 0)
    · rw [Metric.continuousAt_iff]; intro ε hε
      obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp tendsto_stereographicPoint_atTop ε hε
      obtain ⟨M₂, hM₂⟩ := exists_stereographicPoint_neg_dist_lt hε
      let R : ℝ := max (|M₁ - t| + 1) (|M₂ - t| + 1)
      let δ : ℝ := min (1 / 2) (1 / (1 + R ^ 2))
      have hδ_pos : 0 < δ := by positivity
      refine ⟨δ, hδ_pos, fun p hp_dist ↦ ?_⟩
      have hp0_val : homoclinicCircleStep t p₀ = ⟨(1, 0), by norm_num [unitCircleSet]⟩ := by
        ext1; simp [homoclinicCircleStep, hp₀]
      rw [hp0_val]
      by_cases hp : p.val = (1, 0)
      · have hp_val : homoclinicCircleStep t p = ⟨(1, 0), by norm_num [unitCircleSet]⟩ := by
          ext1; simp [homoclinicCircleStep, hp]
        rw [hp_val, dist_self]; exact hε
      · change dist (homoclinicCircleStep t p).val (1, 0) < ε
        rw [show (homoclinicCircleStep t p).val =
            stereographicPoint (p.val.2 / (1 - p.val.1) + t) by
          rw [homoclinicCircleStep, ite_eq_right hp]]
        have hd1 : |p.val.1 - 1| < δ := by
          have hd : dist p.val p₀.val < δ := hp_dist
          rw [hp₀, Prod.dist_eq, Real.dist_eq] at hd; exact (le_max_left _ _).trans_lt hd
        have h1mp_pos : 0 < 1 - p.val.1 := one_sub_fst_pos_of_mem_unitCircleSet p.property hp
        have h1mp_lt : 1 - p.val.1 < δ := by linarith [abs_lt.mp hd1]
        let u : ℝ := p.val.2 / (1 - p.val.1)
        have hu_sq : 1 + u ^ 2 = 2 / (1 - p.val.1) := by
          have hp_eq : p.val.1 ^ 2 + p.val.2 ^ 2 = 1 := p.property
          dsimp only [u]; field_simp [h1mp_pos.ne']; nlinarith
        have hR_lt : R ^ 2 < u ^ 2 := by
          have h1 : 1 + R ^ 2 < 2 / δ := by
            have hmul : δ * (1 + R ^ 2) ≤ 1 :=
              (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
            rw [lt_div_iff₀ hδ_pos]; linarith
          linarith [div_lt_div_of_pos_left zero_lt_two h1mp_pos h1mp_lt]
        have hR_lt_abs : R < |u| := by
          by_contra! hle
          have hsq : |u| ^ 2 ≤ R ^ 2 := by nlinarith [abs_nonneg u]
          rw [sq_abs] at hsq; linarith
        rcases le_or_gt 0 u with hu_nn | hu_neg
        · rw [abs_of_nonneg hu_nn] at hR_lt_abs
          have hR1 : |M₁ - t| + 1 ≤ R := le_max_left _ _
          exact hM₁ (u + t) (by linarith [le_abs_self (M₁ - t)])
        · rw [abs_of_neg hu_neg] at hR_lt_abs
          have hR2 : |M₂ - t| + 1 ≤ R := le_max_right _ _
          exact hM₂ (u + t) (by linarith [neg_abs_le (M₂ - t)])
    · have h1mp_pos : 0 < 1 - p₀.val.1 := one_sub_fst_pos_of_mem_unitCircleSet p₀.property hp₀
      have hopen : IsOpen {q : unitCircleSet | q.val ≠ (1, 0)} :=
        isOpen_ne.preimage continuous_subtypeVal
      have hcont_val : ContinuousAt (fun q : unitCircleSet ↦
          (homoclinicCircleStep t q).val) p₀ := by
        have h_base : ContinuousAt (fun q : unitCircleSet ↦
            stereographicPoint (q.val.2 / (1 - q.val.1) + t)) p₀ :=
          continuous_stereographicPoint.continuousAt.comp
            (ContinuousAt.add (((continuous_snd.comp continuous_subtypeVal).continuousAt).div
              (continuousAt_const.sub (continuous_fst.comp continuous_subtypeVal).continuousAt)
              h1mp_pos.ne') continuousAt_const)
        refine h_base.congr ?_
        filter_upwards [hopen.mem_nhds hp₀] with q hq
        have hne : q.val ≠ (1, 0) := hq
        rw [homoclinicCircleStep, ite_eq_right hne]
      exact tendsto_subtype_rng.mpr hcont_val

private noncomputable def homoclinicCircleX0 : unitCircleSet :=
  ⟨(1, 0), by norm_num [unitCircleSet]⟩

private noncomputable def homoclinicCircleX1 : unitCircleSet :=
  ⟨(-1, 0), by norm_num [unitCircleSet]⟩

private lemma floor_sqrt_eq_iff {t : ℝ} {k : ℕ} (ht : 0 ≤ t) :
    ⌊Real.sqrt t⌋₊ = k ↔ (k : ℝ) ^ 2 ≤ t ∧ t < ((k : ℝ) + 1) ^ 2 := by
  rw [Nat.floor_eq_iff (Real.sqrt_nonneg t)]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · have := mul_self_le_mul_self (Nat.cast_nonneg k) h1
    rwa [← sq, Real.mul_self_sqrt ht] at this
  · have := mul_self_lt_mul_self (Real.sqrt_nonneg t) h2
    rwa [Real.mul_self_sqrt ht, ← sq] at this
  · rw [← Real.sqrt_sq (Nat.cast_nonneg k)]; exact Real.sqrt_le_sqrt h1
  · rw [← Real.sqrt_sq (by positivity : 0 ≤ (k : ℝ) + 1)]; exact Real.sqrt_lt_sqrt ht h2

private noncomputable def homoclinicCirclePseudo (t : ℝ) : unitCircleSet :=
  if t ≤ 0 then homoclinicCircleX0
  else
    let k := ⌊Real.sqrt t⌋₊
    if t = (k : ℝ) ^ 2 then homoclinicCircleX0
    else ⟨stereographicPoint ((t - (k : ℝ) ^ 2) - ((k : ℝ) + 1 / 2)),
      stereographicPoint_mem_unitCircleSet _⟩

private lemma homoclinicCircle_no_uniformlyAttracts :
    ∀ δ > 0, ¬ PaperLib.Dynamics.Semigroup.UniformlyAttracts homoclinicCircleStep
      ({homoclinicCircleX0} : Set unitCircleSet)
      (Metric.thickening δ ({homoclinicCircleX0} : Set unitCircleSet)) := by
  have hM_comp : CompactSpace unitCircleSet := isCompact_iff_compactSpace.mp isCompact_unitCircleSet
  intro δ hδ hattr
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp
    (hattr.tendsto_hausdorffSemidist.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨M₂, hM₂⟩ := exists_stereographicPoint_neg_dist_lt hδ
  let T : ℝ := max t₁ (max 1 (-M₂))
  let q : unitCircleSet := ⟨stereographicPoint (-T), stereographicPoint_mem_unitCircleSet (-T)⟩
  have hq_mem : q ∈ Metric.thickening δ ({homoclinicCircleX0} : Set unitCircleSet) := by
    rw [Metric.thickening_singleton, Metric.mem_ball]
    have hTM₂ : -M₂ ≤ T := (le_max_right 1 (-M₂)).trans (le_max_right t₁ _)
    exact hM₂ (-T) (by linarith)
  have hSq : homoclinicCircleStep T q = homoclinicCircleX1 := by
    change homoclinicCircleStep T ⟨stereographicPoint (-T), _⟩ = homoclinicCircleX1
    rw [homoclinicCircleStep_stereographic, neg_add_cancel]
    ext1; norm_num [stereographicPoint, homoclinicCircleX1]
  have hdist_x1 : dist homoclinicCircleX1 homoclinicCircleX0 = 2 := by
    rw [Subtype.dist_eq]; change dist ((-1 : ℝ), (0 : ℝ)) (1, 0) = 2
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; norm_num
  have h_bdd : Bornology.IsBounded
      (homoclinicCircleStep T '' Metric.thickening δ ({homoclinicCircleX0} : Set unitCircleSet)) :=
    isCompact_univ.isBounded.subset (Set.subset_univ _)
  have hle := Metric.infDist_le_hausdorffSemidist h_bdd
    (t := ({homoclinicCircleX0} : Set unitCircleSet)) ⟨q, hq_mem, hSq⟩
  rw [Metric.infDist_singleton, hdist_x1] at hle
  linarith [ht₁ T (le_max_left _ _)]

private lemma homoclinicCirclePseudo_of_eq_sq {t : ℝ} {k : ℕ} (ht : 0 < t)
    (hblk : ⌊Real.sqrt t⌋₊ = k) (heq : t = (k : ℝ) ^ 2) :
    homoclinicCirclePseudo t = homoclinicCircleX0 := by
  unfold homoclinicCirclePseudo
  rw [ite_eq_right (not_le_of_gt ht)]; dsimp only
  split_ifs with h
  · rfl
  · exact absurd (by simpa [hblk] using heq) h

private lemma homoclinicCirclePseudo_of_ne_sq {t : ℝ} {k : ℕ} (ht : 0 < t)
    (hblk : ⌊Real.sqrt t⌋₊ = k) (hne : t ≠ (k : ℝ) ^ 2) :
    homoclinicCirclePseudo t =
      ⟨stereographicPoint ((t - (k : ℝ) ^ 2) - ((k : ℝ) + 1 / 2)),
        stereographicPoint_mem_unitCircleSet _⟩ := by
  unfold homoclinicCirclePseudo
  rw [ite_eq_right (not_le_of_gt ht)]; dsimp only
  split_ifs with h
  · exact absurd (by simpa [hblk] using h) hne
  · ext1; simp [hblk]

private lemma isAsymptoticPseudotrajectory_homoclinicCirclePseudo :
    IsAsymptoticPseudotrajectory homoclinicCircleStep homoclinicCirclePseudo := by
  rw [isAsymptoticPseudotrajectory_iff]; intro T hT ε hε
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp tendsto_stereographicPoint_atTop (ε / 2)
    (half_pos hε)
  obtain ⟨M₂, hM₂⟩ := exists_stereographicPoint_neg_dist_lt (half_pos hε)
  let K_bound : ℝ := max 1 (max (T + 1) (max (T + M₁ + 1) (T - M₂ + 1)))
  refine ⟨K_bound ^ 2, fun t ht s hs ↦ ?_⟩
  have hK_ge1 : 1 ≤ K_bound := le_max_left _ _
  have ht_pos : 0 < t := by nlinarith
  let k := ⌊Real.sqrt t⌋₊
  obtain ⟨ht_lo, ht_hi⟩ := (floor_sqrt_eq_iff ht_pos.le).mp rfl
  have hk_gt : K_bound < (k : ℝ) + 1 := by
    have hlt : K_bound ^ 2 < ((k : ℝ) + 1) ^ 2 := ht.trans_lt ht_hi
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hk_ge_T : T ≤ (k : ℝ) := by
    have : T + 1 ≤ K_bound := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hts_pos : 0 < t + s := by linarith [hs.1]
  rcases eq_or_lt_of_le ht_lo with ht_eq | ht_gt
  · have hXt : homoclinicCirclePseudo t = homoclinicCircleX0 :=
      homoclinicCirclePseudo_of_eq_sq ht_pos rfl ht_eq.symm
    rw [show homoclinicCircleStep s (homoclinicCirclePseudo t) = homoclinicCircleX0 by
      rw [hXt]; ext1; simp [homoclinicCircleStep, homoclinicCircleX0]]
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · rw [add_zero, hXt, dist_self]; exact hε
    · have hblk_ts : ⌊Real.sqrt (t + s)⌋₊ = k :=
        (floor_sqrt_eq_iff hts_pos.le).mpr ⟨by linarith, by nlinarith [hs.2]⟩
      rw [homoclinicCirclePseudo_of_ne_sq hts_pos hblk_ts (by linarith)]
      have hTM₂ : T - M₂ + 1 ≤ K_bound :=
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact (hM₂ _ (by linarith [hs.2])).trans (half_lt_self hε)
  · let u : ℝ := (t - (k : ℝ) ^ 2) - ((k : ℝ) + 1 / 2)
    have hXt : homoclinicCirclePseudo t =
        ⟨stereographicPoint u, stereographicPoint_mem_unitCircleSet u⟩ :=
      homoclinicCirclePseudo_of_ne_sq ht_pos rfl ht_gt.ne'
    have hSXt : homoclinicCircleStep s (homoclinicCirclePseudo t) =
        ⟨stereographicPoint (u + s), stereographicPoint_mem_unitCircleSet (u + s)⟩ := by
      rw [hXt]; exact homoclinicCircleStep_stereographic s u
    rcases lt_or_ge (t + s) (((k : ℝ) + 1) ^ 2) with hts_in | hts_cross
    · have hblk_ts : ⌊Real.sqrt (t + s)⌋₊ = k :=
        (floor_sqrt_eq_iff hts_pos.le).mpr ⟨by linarith [hs.1], hts_in⟩
      have hXts : homoclinicCirclePseudo (t + s) =
          ⟨stereographicPoint (u + s), stereographicPoint_mem_unitCircleSet (u + s)⟩ := by
        rw [homoclinicCirclePseudo_of_ne_sq hts_pos hblk_ts (by linarith [hs.1])]
        ext1; dsimp only [u]; congr 1; ring
      rw [hXts, hSXt, dist_self]; exact hε
    · have hTM₁ : T + M₁ + 1 ≤ K_bound :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hd_S : dist (homoclinicCircleStep s (homoclinicCirclePseudo t)) homoclinicCircleX0 <
          ε / 2 := by
        rw [hSXt]; exact hM₁ (u + s) (by dsimp only [u]; nlinarith [hs.1, hs.2])
      have hblk_ts : ⌊Real.sqrt (t + s)⌋₊ = k + 1 := (floor_sqrt_eq_iff hts_pos.le).mpr
        ⟨by push_cast; linarith, by push_cast; nlinarith [hs.2]⟩
      have hd_X : dist (homoclinicCirclePseudo (t + s)) homoclinicCircleX0 < ε / 2 := by
        rcases eq_or_lt_of_le hts_cross with hts_eq | hts_gt
        · rw [homoclinicCirclePseudo_of_eq_sq hts_pos hblk_ts (by push_cast; exact hts_eq.symm),
            dist_self]
          exact half_pos hε
        · rw [homoclinicCirclePseudo_of_ne_sq hts_pos hblk_ts (by push_cast; exact hts_gt.ne')]
          have hTM₂ : T - M₂ + 1 ≤ K_bound :=
            (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
          exact hM₂ _ (by push_cast; nlinarith [hs.2])
      calc
        dist (homoclinicCirclePseudo (t + s)) (homoclinicCircleStep s (homoclinicCirclePseudo t))
          ≤ dist (homoclinicCirclePseudo (t + s)) homoclinicCircleX0 +
              dist (homoclinicCircleStep s (homoclinicCirclePseudo t)) homoclinicCircleX0 :=
            dist_triangle_right _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hd_X hd_S
        _ = ε := add_halves ε

/-- **Sharpness of neighborhood uniform attraction in Benaïm's infinite-visits theorem**: there
exist a nonempty compact metric space `M`, a continuous dynamical semigroup `S : ℝ → M → M`, a
nonempty compact strictly invariant equilibrium singleton `A = {x₀} ⊆ M` whose basin of attraction
is the entire space (`basinOfAttraction S A = Set.univ`), an asymptotic pseudotrajectory
`X : ℝ → M` of `S`, and a sequence `τ : ℕ → ℝ` with `Tendsto τ atTop atTop` and `∀ k, X (τ k) ∈ A`,
such that `¬ aptOmegaLimit X ⊆ A` (because `A` admits no uniformly attracted neighborhood
`Metric.thickening δ A`). -/
theorem exists_isAsymptoticPseudotrajectory_infinite_visits_not_subset_aptOmegaLimit :
    ∃ (M : Type) (_ : MetricSpace M) (_ : CompactSpace M) (_ : Nontrivial M)
      (S : ℝ → M → M) (x₀ : M) (X : ℝ → M) (τ : ℕ → ℝ),
      PaperLib.Dynamics.Semigroup.IsContinuousSemigroup S ∧
      PaperLib.Dynamics.Semigroup.IsStrictlyInvariant S ({x₀} : Set M) ∧
      Dynamics.Semigroup.basinOfAttraction S ({x₀} : Set M) = Set.univ ∧
      (∀ δ > 0, ¬ PaperLib.Dynamics.Semigroup.UniformlyAttracts S ({x₀} : Set M)
        (Metric.thickening δ ({x₀} : Set M))) ∧
      IsAsymptoticPseudotrajectory S X ∧
      Tendsto τ atTop atTop ∧
      (∀ k, X (τ k) ∈ ({x₀} : Set M)) ∧
      ¬ aptOmegaLimit X ⊆ ({x₀} : Set M) := by
  classical
  have hM_comp : CompactSpace unitCircleSet := isCompact_iff_compactSpace.mp isCompact_unitCircleSet
  have hx10 : homoclinicCircleX1 ≠ homoclinicCircleX0 := fun h ↦ by
    have h1 : (-1 : ℝ) = 1 := congr_arg (fun q : unitCircleSet ↦ q.val.1) h; linarith
  have hM_nontriv : Nontrivial unitCircleSet := ⟨⟨homoclinicCircleX1, homoclinicCircleX0, hx10⟩⟩
  have hA_inv : PaperLib.Dynamics.Semigroup.IsStrictlyInvariant homoclinicCircleStep
      ({homoclinicCircleX0} : Set unitCircleSet) := by
    rw [PaperLib.Dynamics.Semigroup.isStrictlyInvariant_iff]; intro t _; ext y
    simp only [Set.mem_image, mem_singleton_iff]
    exact ⟨by rintro ⟨_, rfl, rfl⟩; ext1; simp [homoclinicCircleStep, homoclinicCircleX0],
      by rintro rfl; exact ⟨homoclinicCircleX0, rfl, by
        ext1; simp [homoclinicCircleStep, homoclinicCircleX0]⟩⟩
  have hbasin : Dynamics.Semigroup.basinOfAttraction homoclinicCircleStep
      ({homoclinicCircleX0} : Set unitCircleSet) = Set.univ := by
    ext p; simp only [Set.mem_univ, iff_true]
    rw [Dynamics.Semigroup.mem_basinOfAttraction_iff_tendsto_infDist
      (Set.singleton_nonempty homoclinicCircleX0)]
    simp_rw [Metric.infDist_singleton]
    by_cases hp : p.val = (1, 0)
    · have hp_eq : p = homoclinicCircleX0 := Subtype.ext hp
      subst hp_eq
      exact tendsto_const_nhds.congr fun t ↦ by
        rw [show homoclinicCircleStep t homoclinicCircleX0 = homoclinicCircleX0 by
          ext1; simp [homoclinicCircleStep, homoclinicCircleX0], dist_self]
    · have hlim : Tendsto (fun t : ℝ ↦ homoclinicCircleStep t p) atTop (𝓝 homoclinicCircleX0) := by
        have heq : (fun t : ℝ ↦ homoclinicCircleStep t p) = fun t ↦
            ⟨stereographicPoint (p.val.2 / (1 - p.val.1) + t),
              stereographicPoint_mem_unitCircleSet _⟩ := by
          ext t : 1; ext1; rw [homoclinicCircleStep, ite_eq_right hp]
        rw [heq, tendsto_subtype_rng]
        exact tendsto_stereographicPoint_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id)
      exact tendsto_iff_dist_tendsto_zero.mp hlim
  let τ : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) ^ 2
  have hτ_top : Tendsto τ atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).comp
      (tendsto_add_atTop_nat 1)
  have hτ_mem : ∀ k, homoclinicCirclePseudo (τ k) ∈ ({homoclinicCircleX0} : Set unitCircleSet) :=
    fun k ↦ by
      rw [mem_singleton_iff]
      have hpos : 0 < τ k := by dsimp only [τ]; positivity
      have hblk : ⌊Real.sqrt (τ k)⌋₊ = k + 1 := (floor_sqrt_eq_iff hpos.le).mpr
        ⟨le_rfl, by dsimp only [τ]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]⟩
      exact homoclinicCirclePseudo_of_eq_sq hpos hblk rfl
  have hnot_sub : ¬ aptOmegaLimit homoclinicCirclePseudo ⊆
      ({homoclinicCircleX0} : Set unitCircleSet) := fun hsub ↦ by
    let σ : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) + 1 / 2
    have hσ_top : Tendsto σ atTop atTop := tendsto_atTop_mono
      (fun k ↦ by dsimp only [σ, τ]; linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]) hτ_top
    have hσ_eq : ∀ k, homoclinicCirclePseudo (σ k) = homoclinicCircleX1 := fun k ↦ by
      have hpos : 0 < σ k := by dsimp only [σ]; positivity
      have hblk : ⌊Real.sqrt (σ k)⌋₊ = k + 1 := (floor_sqrt_eq_iff hpos.le).mpr
        ⟨by dsimp only [σ]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k],
          by dsimp only [σ]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]⟩
      have hne_sq : σ k ≠ ((k + 1 : ℕ) : ℝ) ^ 2 := by
        dsimp only [σ]; linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
      rw [homoclinicCirclePseudo_of_ne_sq hpos hblk (by exact_mod_cast hne_sq)]
      ext1
      rw [show (σ k - ((k + 1 : ℕ) : ℝ) ^ 2) - (((k + 1 : ℕ) : ℝ) + 1 / 2) = 0 by
        dsimp only [σ]; ring]
      norm_num [stereographicPoint, homoclinicCircleX1]
    exact hx10 (mem_singleton_iff.mp (hsub (mem_aptOmegaLimit_iff.mpr
      ⟨σ, hσ_top, tendsto_const_nhds.congr fun k ↦ (hσ_eq k).symm⟩)))
  exact ⟨unitCircleSet, inferInstance, hM_comp, hM_nontriv, homoclinicCircleStep,
    homoclinicCircleX0, homoclinicCirclePseudo, τ, isContinuousSemigroup_homoclinicCircleStep,
    hA_inv, hbasin, homoclinicCircle_no_uniformlyAttracts,
    isAsymptoticPseudotrajectory_homoclinicCirclePseudo, hτ_top, hτ_mem, hnot_sub⟩

end HomoclinicCounterexample

/-! ### Set-Lyapunov limit-set inclusion -/

section SetLyapunov

variable {M : Type*} [MetricSpace M]

/-- **Set-Lyapunov limit-set inclusion**: let `S : ℝ → M → M` be a continuous dynamical semigroup
on a metric space `M` that is jointly continuous on `[0, ∞) × K`, let `X : ℝ → M` satisfy
`IsAsymptoticPseudotrajectory S X`, let `K ⊆ M` be compact with `∀ t ≥ 0, X t ∈ K`, and let
`Λ ⊆ M` be a target subset. Suppose `V : M → ℝ` is continuous on `K`, nonincreasing along forward
orbits in `K` (`∀ x ∈ K, ∀ t ≥ 0, V (S t x) ≤ V x`), strictly decreasing outside `Λ`
(`∀ x ∈ K, (∀ t ≥ 0, V (S t x) = V x) → x ∈ Λ`), and `interior (V '' Λ) = ∅`. Then every
internally chain transitive subset `L ⊆ K` satisfies `L ⊆ Λ`, `aptOmegaLimit X` is internally
chain transitive, nonempty, and contained in `Λ`, `Λ` is nonempty, and both
`Metric.infEDist (X t) Λ → 0` and `Metric.infDist (X t) Λ → 0` as `t → +∞`. -/
theorem IsAsymptoticPseudotrajectory.aptOmegaLimit_subset_of_setLyapunov
    {S : ℝ → M → M} (hS : PaperLib.Dynamics.Semigroup.IsContinuousSemigroup S)
    {K Λ : Set M} (hS_cont : ContinuousOn (Function.uncurry S) (Set.Ici 0 ×ˢ K))
    {X : ℝ → M} (hAPT : IsAsymptoticPseudotrajectory S X)
    (hK : IsCompact K) (hXK : ∀ t ≥ 0, X t ∈ K)
    {V : M → ℝ} (hV_cont : ContinuousOn V K)
    (hV_le : ∀ x ∈ K, ∀ ⦃t : ℝ⦄, 0 ≤ t → V (S t x) ≤ V x)
    (hV_strict : ∀ x ∈ K, (∀ ⦃t : ℝ⦄, 0 ≤ t → V (S t x) = V x) → x ∈ Λ)
    (hV_empty : interior (V '' Λ) = ∅) :
    (∀ L : Set M, L ⊆ K → Dynamics.Semigroup.IsInternallyChainTransitive S L → L ⊆ Λ) ∧
      Dynamics.Semigroup.IsInternallyChainTransitive S (aptOmegaLimit X) ∧
      (aptOmegaLimit X).Nonempty ∧ aptOmegaLimit X ⊆ Λ ∧ Λ.Nonempty ∧
      Tendsto (fun t ↦ Metric.infEDist (X t) Λ) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (X t) Λ) atTop (𝓝 0) := by
  have hall_L : ∀ L : Set M, L ⊆ K →
      Dynamics.Semigroup.IsInternallyChainTransitive S L → L ⊆ Λ := fun L hLK hL ↦
    (hL.const_and_subset_of_setLyapunov hS (hV_cont.mono hLK)
      (fun x hx t ht ↦ hV_le x (hLK hx) ht) (fun x hx heq ↦ hV_strict x (hLK hx) heq) hV_empty).2
  have hICT : Dynamics.Semigroup.IsInternallyChainTransitive S (aptOmegaLimit X) :=
    hAPT.isInternallyChainTransitive_aptOmegaLimit hS hS_cont hK hXK
  obtain ⟨hne, hsub_K, -⟩ :=
    aptOmegaLimit_nonempty_and_subset_of_isCompact hK ((eventually_ge_atTop (0 : ℝ)).mono hXK)
  have hsub_Λ : aptOmegaLimit X ⊆ Λ := hall_L (aptOmegaLimit X) hsub_K hICT
  obtain ⟨hΛ_ne, htend_edist, htend_dist⟩ :=
    tendsto_infDist_of_aptOmegaLimit_subset hK hXK hsub_Λ
  exact ⟨hall_L, hICT, hne, hsub_Λ, hΛ_ne, htend_edist, htend_dist⟩

end SetLyapunov

/-! ### 1D discrete quadratic-sink perturbation convergence -/

section QuadraticSink

/-- **1D discrete quadratic-sink perturbation convergence**: let `x γ f ξ r δ : ℕ → ℝ` satisfy
`0 ≤ x n`, `x (n + 1) = x n + γ n * (f n + ξ n + r n)`, `0 < γ n`, `¬ Summable γ`,
`Tendsto γ atTop (𝓝 0)`, `CauchySeq (fun n ↦ ∑ k ∈ Finset.range n, γ k * ξ k)`,
`Tendsto r atTop (𝓝 0)`, `Tendsto δ atTop (𝓝 0)`, `0 < c`, and `f n ≤ -c * (x n) ^ 2 + δ n` for all
`n : ℕ`. Then `Tendsto x atTop (𝓝 0)`. -/
theorem tendsto_zero_of_quadratic_sink_perturbation
    {x γ f ξ r δ : ℕ → ℝ} {c : ℝ}
    (hx_nn : ∀ n, 0 ≤ x n)
    (hrec : ∀ n, x (n + 1) = x n + γ n * (f n + ξ n + r n))
    (hγ_pos : ∀ n, 0 < γ n) (hγ_div : ¬ Summable γ) (hγ_zero : Tendsto γ atTop (𝓝 0))
    (hξ_cauchy : CauchySeq (fun n ↦ ∑ k ∈ Finset.range n, γ k * ξ k))
    (hr_zero : Tendsto r atTop (𝓝 0)) (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hc_pos : 0 < c) (hf_le : ∀ n, f n ≤ -c * (x n) ^ 2 + δ n) :
    Tendsto x atTop (𝓝 0) := by
  let M : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, γ k * ξ k
  have hM_step : ∀ n, γ n * ξ n = M (n + 1) - M n := fun n ↦ by
    dsimp only [M]; rw [Finset.sum_range_succ]; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / 4
  have hη_pos : 0 < η := by positivity
  let μ_sink : ℝ := 2 * c * η ^ 2
  have hμ_pos : 0 < μ_sink := by positivity
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hξ_cauchy (η / 2) (half_pos hη_pos)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hr_zero.add hδ_zero) μ_sink hμ_pos
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hγ_zero ((η / 2) / μ_sink) (by positivity)
  let N : ℕ := max N₁ (max N₂ N₃)
  have hM_diff : ∀ m ≥ N, ∀ n ≥ N, |M m - M n| < η / 2 := fun m hm n hn ↦ by
    simpa [Real.dist_eq] using hN₁ m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
  have hrδ_le : ∀ n ≥ N, r n + δ n ≤ μ_sink := fun n hn ↦ by
    have hd := hN₂ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
    rw [add_zero, Real.dist_eq, sub_zero] at hd
    exact (le_abs_self (r n + δ n)).trans hd.le
  have hγμ_lt : ∀ n ≥ N, γ n * μ_sink < η / 2 := fun n hn ↦ by
    have hd := hN₃ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hγ_pos n)] at hd
    exact (lt_div_iff₀ hμ_pos).mp hd
  have h_one_step : ∀ n ≥ N, x (n + 1) < x n + η := fun n hn ↦ by
    have hstep : x (n + 1) - x n ≤ γ n * (-c * (x n) ^ 2 + (r n + δ n)) + (M (n + 1) - M n) := by
      have := hrec n; have := hf_le n; have := hM_step n
      nlinarith [hγ_pos n]
    have hquad_nn : 0 ≤ c * (x n) ^ 2 := by positivity
    have h1 : γ n * (-c * (x n) ^ 2 + (r n + δ n)) ≤ γ n * μ_sink :=
      mul_le_mul_of_nonneg_left (by linarith [hrδ_le n hn]) (hγ_pos n).le
    have h2 : M (n + 1) - M n < η / 2 :=
      (le_abs_self _).trans_lt (hM_diff (n + 1) (hn.trans (Nat.le_succ n)) n hn)
    linarith [hγμ_lt n hn]
  have h_telescope : ∀ j ≥ N, ∀ m ≥ j, (∀ k ∈ Finset.Ico j m, 2 * η ≤ x k) →
      x m - x j ≤ -μ_sink * (∑ k ∈ Finset.Ico j m, γ k) + (M m - M j) := by
    intro j hj m hjm hhigh
    induction m, hjm using Nat.le_induction with
    | base => simp
    | succ k hjk ih =>
      have hk_in : 2 * η ≤ x k := hhigh k (Finset.mem_Ico.mpr ⟨hjk, Nat.lt_succ_self k⟩)
      have ih' := ih fun i hi ↦ hhigh i (Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2.trans (Nat.lt_succ_self k)⟩)
      have hk_ge_N : N ≤ k := hj.trans hjk
      have hsq : 4 * η ^ 2 ≤ (x k) ^ 2 := by nlinarith
      have hdrift : f k + r k ≤ -μ_sink := by
        dsimp only [μ_sink]; nlinarith [hf_le k, hrδ_le k hk_ge_N]
      have hinc : x (k + 1) - x k ≤ -μ_sink * γ k + (M (k + 1) - M k) := by
        have := hrec k; have := hM_step k; nlinarith [hγ_pos k]
      rw [Finset.sum_Ico_succ_top hjk, mul_add]
      linarith
  have hex_below : ∃ N_low ≥ N, x N_low < 2 * η := by
    by_contra! hall
    have hγ_tail_div : ¬ Summable (fun j ↦ γ (j + N)) :=
      mt (summable_nat_add_iff N).mp hγ_div
    have htop := (tendsto_stepClock_atTop_iff_not_summable (fun j ↦ (hγ_pos (j + N)).le)).mpr
      hγ_tail_div
    obtain ⟨K, hK⟩ := (htop.eventually_gt_atTop ((x N + η) / μ_sink)).exists
    have hsum_eq : stepClock (fun j ↦ γ (j + N)) K = ∑ k ∈ Finset.Ico N (N + K), γ k := by
      rw [stepClock_def, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm N j]
    have htel := h_telescope N le_rfl (N + K) (Nat.le_add_right N K) fun k hk ↦
      hall k ((Finset.mem_Ico.mp hk).1)
    have hM_bd : M (N + K) - M N < η / 2 :=
      (le_abs_self _).trans_lt (hM_diff (N + K) (Nat.le_add_right N K) N le_rfl)
    have hmul_gt : x N + η < μ_sink * ∑ k ∈ Finset.Ico N (N + K), γ k := by
      rw [← hsum_eq, mul_comm]; exact (div_lt_iff₀ hμ_pos).mp hK
    linarith [hx_nn (N + K)]
  obtain ⟨N_low, hN_low, hx_low⟩ := hex_below
  refine ⟨N_low, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx_nn m)]
  suffices hlt4 : x m < 4 * η by dsimp only [η] at hlt4; linarith
  by_contra! hge4
  let S_low : Finset ℕ := (Finset.Icc N_low m).filter fun j ↦ x j < 2 * η
  have hS_ne : S_low.Nonempty :=
    ⟨N_low, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hm⟩, hx_low⟩⟩
  let j : ℕ := S_low.max' hS_ne
  have hj_mem : j ∈ S_low := Finset.max'_mem S_low hS_ne
  obtain ⟨hj_Icc, hj_lt⟩ := Finset.mem_filter.mp hj_mem
  obtain ⟨hj_ge, hj_le⟩ := Finset.mem_Icc.mp hj_Icc
  have hj_lt_m : j < m := lt_of_le_of_ne hj_le fun h_eq ↦ by rw [h_eq] at hj_lt; linarith
  have h_all_high : ∀ k ∈ Finset.Ico (j + 1) m, 2 * η ≤ x k := by
    intro k hk
    by_contra! hk_lt
    have hk_in : k ∈ S_low := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hj_ge.trans ((Nat.le_succ j).trans (Finset.mem_Ico.mp hk).1),
        (Finset.mem_Ico.mp hk).2.le⟩, hk_lt⟩
    have hle_j : k ≤ j := Finset.le_max' S_low k hk_in
    linarith [(Finset.mem_Ico.mp hk).1]
  have hj_ge_N : N ≤ j := hN_low.trans hj_ge
  have hxj1 : x (j + 1) < 3 * η := by linarith [h_one_step j hj_ge_N]
  have htel := h_telescope (j + 1) (hj_ge_N.trans (Nat.le_succ j)) m
    (Nat.succ_le_of_lt hj_lt_m) h_all_high
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico (j + 1) m, γ k :=
    Finset.sum_nonneg fun k _ ↦ (hγ_pos k).le
  have hM_bd : M m - M (j + 1) < η / 2 :=
    (le_abs_self _).trans_lt
      (hM_diff m (hN_low.trans hm) (j + 1) (hj_ge_N.trans (Nat.le_succ j)))
  nlinarith

end QuadraticSink

/-! ### Pemantle–Renlund unstable-zero trap dichotomy -/

section RenlundDichotomy

/-- Equivalence between `∀ y < xStar, ∀ᶠ n in atTop, y ≤ X n` and the `EReal` lower-limit bound
`(xStar : EReal) ≤ Filter.liminf (fun n ↦ (X n : EReal)) atTop`. -/
theorem forall_lt_eventually_le_iff_le_liminf_ereal {X : ℕ → ℝ} {xStar : ℝ} :
    (∀ y < xStar, ∀ᶠ n in atTop, y ≤ X n) ↔
      (xStar : EReal) ≤ Filter.liminf (fun n ↦ (X n : EReal)) atTop := by
  rw [le_liminf_iff]
  constructor
  · intro h z hz
    rcases eq_bot_or_bot_lt z with rfl | hz_bot
    · exact Eventually.of_forall fun n ↦ EReal.bot_lt_coe (X n)
    · lift z to ℝ using ⟨(hz.trans_le (le_of_lt (EReal.coe_lt_top xStar))).ne, hz_bot.ne'⟩
      have hz_real : z < xStar := EReal.coe_lt_coe_iff.mp hz
      obtain ⟨y, hzy, hyx⟩ := exists_between hz_real
      exact (h y hyx).mono fun n hn ↦ EReal.coe_lt_coe_iff.mpr (hzy.trans_le hn)
  · intro h y hy
    obtain ⟨w, hyw, hwx⟩ := exists_between hy
    exact (h (w : EReal) (EReal.coe_lt_coe_iff.mpr hwx)).mono fun n hn ↦
      hyw.le.trans (EReal.coe_lt_coe_iff.mp hn).le

private lemma renlund_harmonic_tail_not_summable {γ : ℕ → ℝ} {c_l : ℝ}
    (hcl_pos : 0 < c_l) (hγ_lo : ∀ n : ℕ, 1 ≤ n → c_l / (n : ℝ) ≤ γ n)
    {j : ℕ} (hj : 1 ≤ j) : ¬ Summable (fun i : ℕ ↦ γ (i + j)) := by
  intro hsum
  have hhar : Summable (fun i : ℕ ↦ c_l * (1 / (((i + j - 1 : ℕ) : ℝ) + 1))) := by
    refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_) hsum
    have hij : 1 ≤ i + j := hj.trans (Nat.le_add_left j i)
    have hcast : ((i + j - 1 : ℕ) : ℝ) + 1 = ((i + j : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hij
    rw [hcast, mul_one_div]; exact hγ_lo (i + j) hij
  have hshift : (fun i : ℕ ↦ c_l * (1 / (((i + j - 1 : ℕ) : ℝ) + 1))) =
      fun i : ℕ ↦ c_l * (1 / (((i + (j - 1) : ℕ) : ℝ) + 1)) := by
    ext i; rw [Nat.add_sub_assoc hj]
  rw [hshift] at hhar
  have hinv : Summable (fun i : ℕ ↦ 1 / ((i : ℝ) + 1)) :=
    (summable_nat_add_iff (j - 1)).mp ((summable_mul_left_iff hcl_pos.ne').mp hhar)
  exact isRobbinsMonroStepSize_one_div_succ.not_summable hinv

private lemma renlund_excursion_lower_bound
    {X γ F ξ r : ℕ → ℝ} {xStar ε δ ε' : ℝ} {N : ℕ}
    (hrec : ∀ n, X (n + 1) - X n = γ n * (F n + ξ n + r n))
    (hγ_nn : ∀ n ≥ N, 0 ≤ γ n)
    (hF_δ : ∀ n, X n ∈ Set.Ioo ε (xStar - ε) → δ < F n)
    (hM_diff : ∀ m ≥ N, ∀ n ≥ N,
      |(∑ k ∈ Finset.range m, γ k * ξ k) - (∑ k ∈ Finset.range n, γ k * ξ k)| < ε')
    (hr_bd : ∀ n ≥ N, |r n| < δ / 2)
    {j k : ℕ} (hj : N ≤ j) (hjk : j ≤ k)
    (hin : ∀ i ∈ Finset.Ico j k, X i ∈ Set.Ioo ε (xStar - ε)) :
    (δ / 2) * (∑ i ∈ Finset.Ico j k, γ i) - ε' ≤ X k - X j := by
  let M : ℕ → ℝ := fun n ↦ ∑ l ∈ Finset.range n, γ l * ξ l
  have hM_step : ∀ n, γ n * ξ n = M (n + 1) - M n := fun n ↦ by
    dsimp only [M]; rw [Finset.sum_range_succ]; ring
  have htel : ∑ i ∈ Finset.Ico j k, γ i * (F i + r i) + (M k - M j) = X k - X j := by
    induction k, hjk using Nat.le_induction with
    | base => simp
    | succ m hjm ih =>
      have ih' := ih fun i hi ↦ hin i (Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2.trans (Nat.lt_succ_self m)⟩)
      rw [Finset.sum_Ico_succ_top hjm]
      linarith [hrec m, hM_step m]
  have hsum_ge : (δ / 2) * (∑ i ∈ Finset.Ico j k, γ i) ≤
      ∑ i ∈ Finset.Ico j k, γ i * (F i + r i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_N : N ≤ i := hj.trans (Finset.mem_Ico.mp hi).1
    have hFi : δ < F i := hF_δ i (hin i hi)
    have hri : -(δ / 2) < r i := (abs_lt.mp (hr_bd i hi_N)).1
    nlinarith [hγ_nn i hi_N]
  have hM_ge : -ε' < M k - M j := (abs_lt.mp (hM_diff k (hj.trans hjk) j hj)).1
  linarith

private lemma renlund_cross_up_of_excursion
    {X γ : ℕ → ℝ} {xStar ε δ ε' : ℝ} {N : ℕ}
    (hε_pos : 0 < ε) (hδ_pos : 0 < δ) (hε'_pos : 0 < ε')
    (hγ_nn : ∀ n ≥ N, 0 ≤ γ n)
    (hγ_tail_div : ∀ j ≥ N, ¬ Summable (fun i : ℕ ↦ γ (i + j)))
    (h_excursion : ∀ j ≥ N, ∀ k ≥ j,
      (∀ i ∈ Finset.Ico j k, X i ∈ Set.Ioo ε (xStar - ε)) →
      (δ / 2) * (∑ i ∈ Finset.Ico j k, γ i) - ε' ≤ X k - X j)
    {j : ℕ} (hj : N ≤ j) (hXj : ε + 2 * ε' ≤ X j) :
    ∃ m ≥ j, xStar - ε ≤ X m ∧ ∀ i ∈ Finset.Ico j m, X j - ε' ≤ X i := by
  by_cases h_already : xStar - ε ≤ X j
  · exact ⟨j, le_rfl, h_already, fun i hi ↦
      absurd (Finset.mem_Ico.mp hi).2 (not_lt_of_ge (Finset.mem_Ico.mp hi).1)⟩
  push Not at h_already
  have hex_exit : ∃ m ≥ j, xStar - ε ≤ X m := by
    by_contra! hall_lt
    have hall_in : ∀ k ≥ j, ∀ i ∈ Finset.Ico j k, X i ∈ Set.Ioo ε (xStar - ε) := by
      intro k hjk
      induction k, hjk using Nat.le_induction with
      | base => intro i hi; simp at hi
      | succ m hjm ih =>
        intro i hi
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2) with hi_eq | hilt
        · subst hi_eq
          refine ⟨?_, hall_lt i hjm⟩
          have hex := h_excursion j hj i hjm ih
          have hsum_nn : 0 ≤ ∑ l ∈ Finset.Ico j i, γ l :=
            Finset.sum_nonneg fun l hl ↦ hγ_nn l (hj.trans (Finset.mem_Ico.mp hl).1)
          nlinarith
        · exact ih i (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1, hilt⟩)
    have htop := (tendsto_stepClock_atTop_iff_not_summable fun i ↦
      hγ_nn (i + j) (hj.trans (Nat.le_add_left j i))).mpr (hγ_tail_div j hj)
    obtain ⟨K, hK⟩ := (htop.eventually_gt_atTop ((xStar + ε') / (δ / 2))).exists
    have hsum_eq : stepClock (fun i ↦ γ (i + j)) K = ∑ i ∈ Finset.Ico j (j + K), γ i := by
      rw [stepClock_def, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [add_comm j i]
    have hex := h_excursion j hj (j + K) (Nat.le_add_right j K)
      (hall_in (j + K) (Nat.le_add_right j K))
    have hgt : xStar + ε' < (δ / 2) * ∑ i ∈ Finset.Ico j (j + K), γ i := by
      rw [← hsum_eq, mul_comm]; exact (div_lt_iff₀ (half_pos hδ_pos)).mp hK
    linarith [hall_lt (j + K) (Nat.le_add_right j K)]
  classical
  let m₀ := Nat.find hex_exit
  obtain ⟨hm₀_ge, hm₀_up⟩ := Nat.find_spec hex_exit
  have hall_in : ∀ k ≤ m₀, j ≤ k → ∀ i ∈ Finset.Ico j k, X i ∈ Set.Ioo ε (xStar - ε) := by
    intro k hkm₀ hjk
    induction k, hjk using Nat.le_induction with
    | base => intro i hi; simp at hi
    | succ l hjl ih =>
      have hlm₀ : l < m₀ := Nat.lt_of_succ_le hkm₀
      have hl_lt : X l < xStar - ε := by
        by_contra! hge; exact Nat.find_min hex_exit hlm₀ ⟨hjl, hge⟩
      intro i hi
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2) with hi_eq | hilt
      · subst hi_eq
        refine ⟨?_, hl_lt⟩
        have hex := h_excursion j hj i hjl (ih hlm₀.le)
        have hsum_nn : 0 ≤ ∑ r_idx ∈ Finset.Ico j i, γ r_idx :=
          Finset.sum_nonneg fun r_idx hr ↦ hγ_nn r_idx (hj.trans (Finset.mem_Ico.mp hr).1)
        nlinarith
      · exact ih hlm₀.le i (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1, hilt⟩)
  refine ⟨m₀, hm₀_ge, hm₀_up, fun i hi ↦ ?_⟩
  obtain ⟨hji, him₀⟩ := Finset.mem_Ico.mp hi
  have hex := h_excursion j hj i hji (hall_in i him₀.le hji)
  have hsum_nn : 0 ≤ ∑ r_idx ∈ Finset.Ico j i, γ r_idx :=
    Finset.sum_nonneg fun r_idx hr ↦ hγ_nn r_idx (hj.trans (Finset.mem_Ico.mp hr).1)
  nlinarith

/-- **Pemantle–Renlund unstable-zero dichotomy (deterministic pathwise core)**: let
`X γ F ξ r : ℕ → ℝ` satisfy `0 ≤ X n` (or `X n ∈ Set.Icc 0 L`),
`X (n + 1) - X n = γ n * (F n + ξ n + r n)`, `0 < xStar`, positivity of `F` on interior compact
subintervals of `(0, xStar)` (`∀ ε > 0, 2 * ε < xStar → ∃ δ > 0, ∀ n, X n ∈ Set.Ioo ε (xStar - ε) →
δ < F n`), harmonic step-size bounds `c_l / n ≤ γ n ∧ γ n ≤ c_u / n` for `n ≥ 1` (`0 < c_l`,
`0 < c_u`), Cauchy convergence of `∑ k ∈ Finset.range n, γ k * ξ k`, `Tendsto r atTop (𝓝 0)`, and
`|F n| ≤ K_f`. Then either `Tendsto X atTop (𝓝 0)` or `∀ y < xStar, ∀ᶠ n in atTop, y ≤ X n`
(equivalently `(xStar : EReal) ≤ liminf (X n : EReal)`). -/
theorem renlund_dichotomy_of_cauchySeq
    {X γ F ξ r : ℕ → ℝ} {xStar c_l c_u K_f : ℝ}
    (hX_nn : ∀ n, 0 ≤ X n)
    (hrec : ∀ n, X (n + 1) - X n = γ n * (F n + ξ n + r n))
    (hxStar_pos : 0 < xStar)
    (hF_pos : ∀ ε > 0, 2 * ε < xStar → ∃ δ > 0, ∀ n, X n ∈ Set.Ioo ε (xStar - ε) → δ < F n)
    (hcl_pos : 0 < c_l) (hcu_pos : 0 < c_u)
    (hγ_bounds : ∀ n : ℕ, 1 ≤ n → c_l / (n : ℝ) ≤ γ n ∧ γ n ≤ c_u / (n : ℝ))
    (hξ_cauchy : CauchySeq (fun n ↦ ∑ k ∈ Finset.range n, γ k * ξ k))
    (hr_zero : Tendsto r atTop (𝓝 0))
    (hF_bdd : ∀ n, |F n| ≤ K_f) :
    Tendsto X atTop (𝓝 0) ∨ ∀ y < xStar, ∀ᶠ n in atTop, y ≤ X n := by
  by_cases hX0 : Tendsto X atTop (𝓝 0)
  · exact Or.inl hX0
  refine Or.inr fun y hy ↦ ?_
  rw [Metric.tendsto_atTop] at hX0; push Not at hX0
  obtain ⟨η₀, hη₀_pos, hX_freq⟩ := hX0
  let M : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, γ k * ξ k
  have hM_step : ∀ n, γ n * ξ n = M (n + 1) - M n := fun n ↦ by
    dsimp only [M]; rw [Finset.sum_range_succ]; ring
  have hγ_nn_of_ge1 : ∀ n : ℕ, 1 ≤ n → 0 ≤ γ n := fun n hn ↦
    (by positivity : 0 ≤ c_l / (n : ℝ)).trans (hγ_bounds n hn).1
  let gap : ℝ := min η₀ (min (xStar / 2) (xStar - y))
  have hgap_pos : 0 < gap := lt_min hη₀_pos (lt_min (half_pos hxStar_pos) (sub_pos.mpr hy))
  let ε : ℝ := gap / 4
  have hε_pos : 0 < ε := by positivity
  have h2ε : 2 * ε < xStar := by
    have : gap ≤ xStar / 2 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [ε]; linarith
  obtain ⟨δ, hδ_pos, hF_δ⟩ := hF_pos ε hε_pos h2ε
  let ε' : ℝ := min (gap / 8) ((xStar - 2 * ε) / 10)
  have hε'_pos : 0 < ε' := lt_min (by positivity) (by positivity)
  have hK_nn : 0 ≤ K_f := (abs_nonneg (F 0)).trans (hF_bdd 0)
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hξ_cauchy ε' hε'_pos
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hr_zero (δ / 2) (half_pos hδ_pos)
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (c_u * (K_f + δ / 2) / ε')
  let N : ℕ := max 1 (max N₁ (max N₂ N₃))
  have hN_ge1 : 1 ≤ N := le_max_left _ _
  have hM_diff : ∀ m ≥ N, ∀ n ≥ N, |M m - M n| < ε' := fun m hm n hn ↦ by
    have hN1 : N₁ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
    simpa [Real.dist_eq] using hN₁ m (hN1.trans hm) n (hN1.trans hn)
  have hr_bd : ∀ n ≥ N, |r n| < δ / 2 := fun n hn ↦ by
    have hN2 : N₂ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    simpa [Real.dist_eq] using hN₂ n (hN2.trans hn)
  have hstep_bd : ∀ n ≥ N, |X (n + 1) - X n| < 2 * ε' := fun n hn ↦ by
    have hN3_le : N₃ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hN_ge1.trans hn)
    have hγ_nn : 0 ≤ γ n := hγ_nn_of_ge1 n (hN_ge1.trans hn)
    have hγ_le : γ n ≤ c_u / (n : ℝ) := (hγ_bounds n (hN_ge1.trans hn)).2
    have hFr : |F n + r n| ≤ K_f + δ / 2 :=
      (abs_add_le _ _).trans (add_le_add (hF_bdd n) (hr_bd n hn).le)
    have h1 : |γ n * (F n + r n)| < ε' := by
      rw [abs_mul, abs_of_nonneg hγ_nn]
      have hmul : γ n * |F n + r n| ≤ c_u * (K_f + δ / 2) / (n : ℝ) := by
        calc γ n * |F n + r n| ≤ (c_u / (n : ℝ)) * (K_f + δ / 2) :=
              mul_le_mul hγ_le hFr (abs_nonneg _) (by positivity)
          _ = c_u * (K_f + δ / 2) / (n : ℝ) := by ring
      refine hmul.trans_lt ((div_lt_iff₀ hn_pos).mpr ?_)
      have hlt_N3 : c_u * (K_f + δ / 2) < (N₃ : ℝ) * ε' := (div_lt_iff₀ hε'_pos).mp hN₃
      have hle_n : (N₃ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (hN3_le.trans hn)
      nlinarith
    have heq : X (n + 1) - X n = γ n * (F n + r n) + (M (n + 1) - M n) := by
      linarith [hrec n, hM_step n]
    rw [heq]
    have h2 : |M (n + 1) - M n| < ε' := hM_diff (n + 1) (hn.trans (Nat.le_succ n)) n hn
    linarith [abs_add_le (γ n * (F n + r n)) (M (n + 1) - M n)]
  have h_cross_up : ∀ j ≥ N, ε + 2 * ε' ≤ X j → ∃ m ≥ j, xStar - ε ≤ X m ∧
      ∀ i ∈ Finset.Ico j m, X j - ε' ≤ X i := fun j hj hXj ↦
    renlund_cross_up_of_excursion hε_pos hδ_pos hε'_pos
      (fun n hn ↦ hγ_nn_of_ge1 n (hN_ge1.trans hn))
      (fun j' hj' ↦ renlund_harmonic_tail_not_summable hcl_pos (fun n hn ↦ (hγ_bounds n hn).1)
        (hN_ge1.trans hj'))
      (fun j' hj' k hjk hin ↦ renlund_excursion_lower_bound hrec
        (fun n hn ↦ hγ_nn_of_ge1 n (hN_ge1.trans hn)) hF_δ hM_diff hr_bd hj' hjk hin)
      hj hXj
  obtain ⟨n₀, hn₀_ge, hn₀_val⟩ := hX_freq N
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hX_nn n₀)] at hn₀_val
  have hn₀_mid : ε + 2 * ε' ≤ X n₀ := by
    have h1 : gap ≤ η₀ := min_le_left _ _
    have h2 : ε' ≤ gap / 8 := min_le_left _ _
    dsimp only [ε]; linarith
  obtain ⟨m₁, hm₁_ge, hm₁_top, _⟩ := h_cross_up n₀ hn₀_ge hn₀_mid
  have hm₁_N : N ≤ m₁ := hn₀_ge.trans hm₁_ge
  have h_trap_above : ∀ k ≥ m₁, xStar - ε - 3 * ε' ≤ X k := by
    intro k hk
    by_contra! hk_low
    let S_high : Finset ℕ := (Finset.Icc m₁ k).filter fun r_idx ↦ xStar - ε ≤ X r_idx
    have hS_ne : S_high.Nonempty :=
      ⟨m₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, hm₁_top⟩⟩
    let r_last := S_high.max' hS_ne
    have hr_mem : r_last ∈ S_high := Finset.max'_mem S_high hS_ne
    obtain ⟨hr_Icc, hr_top⟩ := Finset.mem_filter.mp hr_mem
    obtain ⟨hr_ge, hr_le⟩ := Finset.mem_Icc.mp hr_Icc
    have hr_lt_k : r_last < k := lt_of_le_of_ne hr_le fun heq ↦ by rw [heq] at hr_top; linarith
    have hr_N : N ≤ r_last := hm₁_N.trans hr_ge
    have hXr1 : xStar - ε - 2 * ε' < X (r_last + 1) := by
      have := (abs_lt.mp (hstep_bd r_last hr_N)).1
      linarith
    have hXr1_mid : ε + 2 * ε' ≤ X (r_last + 1) := by
      have : ε' ≤ (xStar - 2 * ε) / 10 := min_le_right _ _
      linarith
    obtain ⟨m₂, hm₂_ge, hm₂_top, hm₂_stay⟩ :=
      h_cross_up (r_last + 1) (hr_N.trans (Nat.le_succ r_last)) hXr1_mid
    rcases le_or_gt m₂ k with hm₂_le_k | hk_lt_m₂
    · have hm₂_in : m₂ ∈ S_high := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hr_ge.trans ((Nat.le_succ r_last).trans hm₂_ge), hm₂_le_k⟩, hm₂_top⟩
      have := Finset.le_max' S_high m₂ hm₂_in
      linarith
    · have hk_in : k ∈ Finset.Ico (r_last + 1) m₂ :=
        Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt hr_lt_k, hk_lt_m₂⟩
      have hge := hm₂_stay k hk_in
      linarith
  refine eventually_atTop.mpr ⟨m₁, fun k hk ↦ ?_⟩
  have hy_le : y ≤ xStar - ε - 3 * ε' := by
    have h1 : gap ≤ xStar - y := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : ε' ≤ gap / 8 := min_le_left _ _
    dsimp only [ε]; linarith
  exact hy_le.trans (h_trap_above k hk)

/-- Shifted-denominator wrapper `c_l / (n + 1) ≤ γ n ∧ γ n ≤ c_u / (n + 1)` (`∀ n : ℕ`) for
`renlund_dichotomy_of_cauchySeq`. -/
theorem renlund_dichotomy_of_cauchySeq_succ
    {X γ F ξ r : ℕ → ℝ} {xStar c_l c_u K_f : ℝ}
    (hX_nn : ∀ n, 0 ≤ X n)
    (hrec : ∀ n, X (n + 1) - X n = γ n * (F n + ξ n + r n))
    (hxStar_pos : 0 < xStar)
    (hF_pos : ∀ ε > 0, 2 * ε < xStar → ∃ δ > 0, ∀ n, X n ∈ Set.Ioo ε (xStar - ε) → δ < F n)
    (hcl_pos : 0 < c_l) (hcu_pos : 0 < c_u)
    (hγ_bounds : ∀ n : ℕ, c_l / ((n : ℝ) + 1) ≤ γ n ∧ γ n ≤ c_u / ((n : ℝ) + 1))
    (hξ_cauchy : CauchySeq (fun n ↦ ∑ k ∈ Finset.range n, γ k * ξ k))
    (hr_zero : Tendsto r atTop (𝓝 0))
    (hF_bdd : ∀ n, |F n| ≤ K_f) :
    Tendsto X atTop (𝓝 0) ∨ ∀ y < xStar, ∀ᶠ n in atTop, y ≤ X n := by
  refine renlund_dichotomy_of_cauchySeq hX_nn hrec hxStar_pos hF_pos
    (half_pos hcl_pos) hcu_pos (fun n hn ↦ ⟨?_, ?_⟩) hξ_cauchy hr_zero hF_bdd
  · refine le_trans ?_ (hγ_bounds n).1
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · refine (hγ_bounds n).2.trans ?_
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    exact div_le_div_of_nonneg_left hcu_pos.le (by positivity) (by linarith)

/-- Almost-sure version of `renlund_dichotomy_of_cauchySeq` for stochastic processes on a measure
space `(Ω, μ)`. -/
theorem renlund_dichotomy_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : MeasureTheory.Measure Ω}
    {X γ F ξ r : ℕ → Ω → ℝ} {xStar L c_l c_u K_f : ℝ}
    (hxStar_pos : 0 < xStar)
    (hcl_pos : 0 < c_l) (hcu_pos : 0 < c_u)
    (hX_bdd : ∀ᵐ ω ∂μ, ∀ n, X n ω ∈ Set.Icc 0 L)
    (hrec : ∀ᵐ ω ∂μ, ∀ n, X (n + 1) ω - X n ω = γ n ω * (F n ω + ξ n ω + r n ω))
    (hF_pos : ∀ ε > 0, 2 * ε < xStar →
      ∃ δ > 0, ∀ᵐ ω ∂μ, ∀ n, X n ω ∈ Set.Ioo ε (xStar - ε) → δ < F n ω)
    (hγ_bounds : ∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → c_l / (n : ℝ) ≤ γ n ω ∧ γ n ω ≤ c_u / (n : ℝ))
    (hξ_cauchy : ∀ᵐ ω ∂μ, CauchySeq (fun n ↦ ∑ k ∈ Finset.range n, γ k ω * ξ k ω))
    (hr_zero : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ r n ω) atTop (𝓝 0))
    (hF_bdd : ∀ᵐ ω ∂μ, ∀ n, |F n ω| ≤ K_f) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 0) ∨
      (∀ y < xStar, ∀ᶠ n in atTop, y ≤ X n ω) := by
  let ValidRat : Type := {q : ℚ // 0 < (q : ℝ) ∧ 2 * (q : ℝ) < xStar}
  choose δ_q hδ_q_pos hδ_q_ae using fun q : ValidRat ↦ hF_pos (q.val : ℝ) q.property.1 q.property.2
  have hall_q : ∀ᵐ ω ∂μ, ∀ q : ValidRat,
      ∀ n, X n ω ∈ Set.Ioo (q.val : ℝ) (xStar - (q.val : ℝ)) → δ_q q < F n ω :=
    MeasureTheory.ae_all_iff.mpr hδ_q_ae
  filter_upwards [hX_bdd, hrec, hall_q, hγ_bounds, hξ_cauchy, hr_zero, hF_bdd] with
    ω hXω hrecω hFqω hγω hξω hrω hFbω
  refine renlund_dichotomy_of_cauchySeq (fun n ↦ (hXω n).1) hrecω hxStar_pos
    (fun ε hε h2ε ↦ ?_) hcl_pos hcu_pos hγω hξω hrω hFbω
  obtain ⟨q, hq_pos_r, hq_lt_ε⟩ := exists_rat_btwn hε
  let q_val : ValidRat := ⟨q, hq_pos_r, by linarith⟩
  refine ⟨δ_q q_val, hδ_q_pos q_val, fun n hn ↦ ?_⟩
  exact hFqω q_val n ⟨hq_lt_ε.trans hn.1, hn.2.trans (by linarith)⟩

end RenlundDichotomy

end ProbabilityTheory
