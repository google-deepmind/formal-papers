module

public import PaperLib.Dynamics.Interval.UnimodalMap
public import PaperLib.Topology.Homeomorph.Conjugacy

/-!
# Sensitive Dependence, Metric Devaney Chaos, and the Banks–Brooks–Cairns–Davis–Stacey Theorem

This module develops metric sensitive dependence on initial conditions, metric Devaney chaos on
metric spaces and forward-invariant subsets (distinguished by name from the purely topological
formulation `Dynamics.IsDevaneyChaotic` in linear dynamics, and proven equivalent to it together
with continuity on infinite metric spaces), the finite-space obstruction to sensitivity and metric
Devaney chaos, the theorem of Banks, Brooks, Cairns, Davis, and Stacey (*Amer. Math. Monthly*
**99**(4), 1992, 332–334) deriving sensitive dependence from continuity, topological transitivity,
and dense periodic points on infinite metric spaces, unconditional topological conjugacy invariance
of metric Devaney chaos across all metric spaces (both finite and infinite), sharpness of the
infiniteness hypothesis on the finite two-point metric space `{0, 1} ⊆ ℝ`, non-chaotic failure on
`id : ℝ → ℝ`, and metric Devaney chaos of the canonical full symmetric tent map and full logistic
map $L_4$ on $[0, 1]$.

## Main declarations

- `Dynamics.HasSensitiveDependenceWith`, `Dynamics.HasSensitiveDependence`,
  `Dynamics.HasSensitiveDependenceWith.pos`, `Dynamics.HasSensitiveDependenceWith.mono`,
  `Dynamics.hasSensitiveDependence_iff_exists_gt`: metric sensitive dependence on initial conditions
  on pseudometric spaces, monotonicity in the sensitivity constant, and equivalence between weak and
  strict separation formulations.
- `Dynamics.not_hasSensitiveDependence_of_forall_dist_le`, `Isometry.not_hasSensitiveDependence`,
  `Dynamics.not_hasSensitiveDependence_of_finite`: obstructions to sensitive dependence for
  distance-nonincreasing maps, isometries, and arbitrary self-maps of nonempty finite metric spaces.
- `Dynamics.IsMetricDevaneyChaotic`, `Dynamics.not_isMetricDevaneyChaotic_of_finite`,
  `Dynamics.IsMetricDevaneyChaotic.infinite`, `Dynamics.IsMetricDevaneyChaoticOn`,
  `Dynamics.isMetricDevaneyChaoticOn_iff_of_mapsTo`,
  `Dynamics.isMetricDevaneyChaoticOn_univ_iff`: metric Devaney chaos on metric spaces and
  forward-invariant subsets, finite-space obstruction, and restriction APIs.
- `Dynamics.hasSensitiveDependence_of_isTopologicallyTransitive_dense_periodicPts`,
  `Dynamics.isMetricDevaneyChaotic_iff_of_infinite`: the Banks–Brooks–Cairns–Davis–Stacey redundancy
  theorem and three-axiom characterization of metric Devaney chaos on infinite metric spaces.
- `Homeomorph.IsTopologicalConjugacy.isMetricDevaneyChaotic`,
  `Homeomorph.IsTopologicalConjugacy.isMetricDevaneyChaotic_iff`,
  `Dynamics.IsTopologicallyConjugate.isMetricDevaneyChaotic_iff`,
  `Dynamics.isMetricDevaneyChaoticOn_iff_of_isTopologicalConjugacy`: topological conjugacy
  invariance of metric Devaney chaos across arbitrary metric spaces and forward-invariant subsets.
- `Dynamics.twoPointSwap`, `Dynamics.isometry_twoPointSwap`,
  `Dynamics.isTopologicallyTransitive_twoPointSwap`, `Dynamics.dense_periodicPts_twoPointSwap`,
  `Dynamics.not_hasSensitiveDependence_twoPointSwap`,
  `Dynamics.not_isMetricDevaneyChaotic_twoPointSwap`,
  `Dynamics.exists_finite_continuous_transitive_dense_periodicPts_not_sensitive`,
  `Dynamics.not_isTopologicallyTransitive_id_real`, `Dynamics.not_hasSensitiveDependence_id_real`,
  `Dynamics.not_isMetricDevaneyChaotic_id_real`: sharpness of `[Infinite X]` on `{0, 1} ⊆ ℝ` and
  non-chaotic witness on `ℝ`.
- `Dynamics.isMetricDevaneyChaotic_tentMapIcc`, `Dynamics.hasSensitiveDependence_tentMapIcc`,
  `Dynamics.isMetricDevaneyChaotic_logisticFourIcc`,
  `Dynamics.hasSensitiveDependence_logisticFourIcc`,
  `Dynamics.isMetricDevaneyChaoticOn_tentMap_Icc`,
  `Dynamics.isMetricDevaneyChaoticOn_logisticFour_Icc`: metric Devaney chaos and sensitive
  dependence of the full symmetric tent map $T(x) = 1 - |2x - 1|$ and full logistic map
  $L_4(x) = 4x(1 - x)$ on $[0, 1]$.

## References

* U. A. Rozikov, S. S. Xudayarov, *Quadratic non-stochastic operators: Examples of splitted
  chaos*, arXiv:2106.15958 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

/-! ### 1. Sensitive dependence on initial conditions -/

section PseudoMetricSensitive

variable {X : Type*} [PseudoMetricSpace X]

/-- Sensitive dependence on initial conditions with constant $\delta$: $\delta > 0$, and for every
$x \in X$ and every $\varepsilon > 0$ there exist $y \in X$ with $d(x, y) < \varepsilon$ and
$n \in \mathbb{N}$ such that $\delta \le d(f^{[n]}(x), f^{[n]}(y))$. -/
def HasSensitiveDependenceWith (δ : ℝ) (f : X → X) : Prop :=
  0 < δ ∧ ∀ x : X, ∀ ε > 0, ∃ y : X, dist x y < ε ∧ ∃ n : ℕ, δ ≤ dist (f^[n] x) (f^[n] y)

/-- Definitional unfolding of `Dynamics.HasSensitiveDependenceWith`. -/
lemma hasSensitiveDependenceWith_def (δ : ℝ) (f : X → X) :
    HasSensitiveDependenceWith δ f =
      (0 < δ ∧ ∀ x : X, ∀ ε > 0,
        ∃ y : X, dist x y < ε ∧ ∃ n : ℕ, δ ≤ dist (f^[n] x) (f^[n] y)) :=
  rfl

/-- Logical characterization of `Dynamics.HasSensitiveDependenceWith`. -/
@[simp, grind =]
lemma hasSensitiveDependenceWith_iff {δ : ℝ} {f : X → X} :
    HasSensitiveDependenceWith δ f ↔
      0 < δ ∧ ∀ x : X, ∀ ε > 0,
        ∃ y : X, dist x y < ε ∧ ∃ n : ℕ, δ ≤ dist (f^[n] x) (f^[n] y) :=
  Iff.rfl

/-- Positivity of the sensitivity constant in `Dynamics.HasSensitiveDependenceWith`. -/
lemma HasSensitiveDependenceWith.pos {δ : ℝ} {f : X → X}
    (hf : HasSensitiveDependenceWith δ f) : 0 < δ :=
  hf.1

/-- Pointwise orbital separation witness extracted from `Dynamics.HasSensitiveDependenceWith`. -/
lemma HasSensitiveDependenceWith.exists_dist_lt_and_le_dist_iterate {δ : ℝ} {f : X → X}
    (hf : HasSensitiveDependenceWith δ f) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : X, dist x y < ε ∧ ∃ n : ℕ, δ ≤ dist (f^[n] x) (f^[n] y) :=
  hf.2 x ε hε

/-- Monotonicity of `Dynamics.HasSensitiveDependenceWith` in the sensitivity constant: if
$0 < \delta_1 \le \delta_2$ and $f$ is $\delta_2$-sensitive, then $f$ is $\delta_1$-sensitive. -/
lemma HasSensitiveDependenceWith.mono {δ₁ δ₂ : ℝ} {f : X → X}
    (hf : HasSensitiveDependenceWith δ₂ f) (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) :
    HasSensitiveDependenceWith δ₁ f := by
  refine ⟨hδ₁, fun x ε hε ↦ ?_⟩
  obtain ⟨y, hxy, n, hn⟩ := hf.2 x ε hε
  exact ⟨y, hxy, n, hδ.trans hn⟩

/-- Sensitive dependence on initial conditions for $f : X \to X$: existence of a sensitivity
constant $\delta > 0$ satisfying `Dynamics.HasSensitiveDependenceWith δ f`. -/
def HasSensitiveDependence (f : X → X) : Prop :=
  ∃ δ : ℝ, HasSensitiveDependenceWith δ f

/-- Definitional unfolding of `Dynamics.HasSensitiveDependence`. -/
lemma hasSensitiveDependence_def (f : X → X) :
    HasSensitiveDependence f = ∃ δ : ℝ, HasSensitiveDependenceWith δ f :=
  rfl

/-- Logical characterization of `Dynamics.HasSensitiveDependence`. -/
@[simp, grind =]
lemma hasSensitiveDependence_iff {f : X → X} :
    HasSensitiveDependence f ↔ ∃ δ : ℝ, HasSensitiveDependenceWith δ f :=
  Iff.rfl

/-- Any map satisfying `Dynamics.HasSensitiveDependenceWith δ f` satisfies
`Dynamics.HasSensitiveDependence f`. -/
lemma HasSensitiveDependenceWith.hasSensitiveDependence {δ : ℝ} {f : X → X}
    (hf : HasSensitiveDependenceWith δ f) : HasSensitiveDependence f :=
  ⟨δ, hf⟩

/-- Equivalence between weak ($\ge \delta$) and strict ($> \delta$) formulations of
`Dynamics.HasSensitiveDependence` on any pseudometric space. -/
theorem hasSensitiveDependence_iff_exists_gt {f : X → X} :
    HasSensitiveDependence f ↔
      ∃ δ > 0, ∀ x : X, ∀ ε > 0,
        ∃ y : X, dist x y < ε ∧ ∃ n : ℕ, δ < dist (f^[n] x) (f^[n] y) := by
  refine ⟨fun ⟨δ, hδ, hf⟩ ↦ ⟨δ / 2, half_pos hδ, fun x ε hε ↦ ?_⟩,
    fun ⟨δ, hδ, hf⟩ ↦ ⟨δ, hδ, fun x ε hε ↦ ?_⟩⟩
  · obtain ⟨y, hxy, n, hn⟩ := hf x ε hε
    exact ⟨y, hxy, n, (half_lt_self hδ).trans_le hn⟩
  · obtain ⟨y, hxy, n, hn⟩ := hf x ε hε
    exact ⟨y, hxy, n, hn.le⟩

/-- On any nonempty pseudometric space, a distance-nonincreasing map ($d(f(x), f(y)) \le d(x, y)$
for all $x, y$) cannot have sensitive dependence on initial conditions. -/
theorem not_hasSensitiveDependence_of_forall_dist_le [Nonempty X] {f : X → X}
    (hle : ∀ x y : X, dist (f x) (f y) ≤ dist x y) :
    ¬ HasSensitiveDependence f := by
  rintro ⟨δ, hδ, hf⟩
  have hiter : ∀ n : ℕ, ∀ x y : X, dist (f^[n] x) (f^[n] y) ≤ dist x y := fun n ↦ by
    induction n with
    | zero => intro _ _; exact le_rfl
    | succ n ih =>
      intro x y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hle _ _).trans (ih x y)
  let x₀ : X := Classical.arbitrary X
  obtain ⟨y, hxy, n, hn⟩ := hf x₀ δ hδ
  exact not_lt_of_ge (hn.trans (hiter n x₀ y)) hxy

end PseudoMetricSensitive

end Dynamics

/-- No isometry of a nonempty pseudometric space has sensitive dependence on initial conditions. -/
theorem Isometry.not_hasSensitiveDependence {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    {f : X → X} (hf : Isometry f) : ¬ Dynamics.HasSensitiveDependence f :=
  Dynamics.not_hasSensitiveDependence_of_forall_dist_le fun x y ↦ (hf.dist_eq x y).le

namespace Dynamics

section MetricFiniteObstruction

/-- On any nonempty finite metric space, no self-map has sensitive dependence on initial
conditions. -/
theorem not_hasSensitiveDependence_of_finite {X : Type*} [MetricSpace X] [Nonempty X] [Finite X]
    (f : X → X) : ¬ HasSensitiveDependence f := by
  rintro ⟨δ, hδ, hf⟩
  let x₀ : X := Classical.arbitrary X
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({x₀} : Set X)) x₀ rfl
  obtain ⟨y, hxy, n, hn⟩ := hf x₀ ε hε
  have hy : y = x₀ := hball (by simpa [Metric.mem_ball, dist_comm] using hxy)
  rw [hy, dist_self] at hn
  exact not_lt_of_ge hn hδ

end MetricFiniteObstruction

/-! ### 2. Devaney chaos and invariant-subset Devaney chaos -/

private lemma coe_restrict_iterate {X : Type*} {f : X → X} {A : Set X} (hA : Set.MapsTo f A A)
    (n : ℕ) (x : A) : ((hA.restrict f A A)^[n] x : X) = f^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg f (ih x)

section DevaneyChaosDefs

variable {X : Type*} [MetricSpace X]

/-- A self-map $f : X \to X$ of a metric space $X$ is Devaney chaotic if $X$ is nonempty, $f$ is
continuous, $f$ is topologically transitive, `Function.periodicPts f` is dense in $X$, and $f$ has
sensitive dependence on initial conditions. -/
def IsMetricDevaneyChaotic (f : X → X) : Prop :=
  Nonempty X ∧ Continuous f ∧ IsTopologicallyTransitive f ∧
    Dense (Function.periodicPts f) ∧ HasSensitiveDependence f

/-- Definitional unfolding of `Dynamics.IsMetricDevaneyChaotic`. -/
lemma isMetricDevaneyChaotic_def (f : X → X) :
    IsMetricDevaneyChaotic f =
      (Nonempty X ∧ Continuous f ∧ IsTopologicallyTransitive f ∧
        Dense (Function.periodicPts f) ∧ HasSensitiveDependence f) :=
  rfl

/-- Logical characterization of `Dynamics.IsMetricDevaneyChaotic`. -/
@[simp, grind =]
lemma isMetricDevaneyChaotic_iff {f : X → X} :
    IsMetricDevaneyChaotic f ↔
      Nonempty X ∧ Continuous f ∧ IsTopologicallyTransitive f ∧
        Dense (Function.periodicPts f) ∧ HasSensitiveDependence f :=
  Iff.rfl

/-- The ambient metric space of a Devaney chaotic map is nonempty. -/
lemma IsMetricDevaneyChaotic.nonempty {f : X → X} (hf : IsMetricDevaneyChaotic f) : Nonempty X :=
  hf.1

/-- Every Devaney chaotic map is continuous. -/
lemma IsMetricDevaneyChaotic.continuous {f : X → X} (hf : IsMetricDevaneyChaotic f) :
    Continuous f :=
  hf.2.1

/-- Every Devaney chaotic map is topologically transitive. -/
lemma IsMetricDevaneyChaotic.isTopologicallyTransitive {f : X → X} (hf : IsMetricDevaneyChaotic f) :
    IsTopologicallyTransitive f :=
  hf.2.2.1

/-- The periodic points of any Devaney chaotic map are dense. -/
lemma IsMetricDevaneyChaotic.dense_periodicPts {f : X → X} (hf : IsMetricDevaneyChaotic f) :
    Dense (Function.periodicPts f) :=
  hf.2.2.2.1

/-- Every Devaney chaotic map has sensitive dependence on initial conditions. -/
lemma IsMetricDevaneyChaotic.hasSensitiveDependence {f : X → X} (hf : IsMetricDevaneyChaotic f) :
    HasSensitiveDependence f :=
  hf.2.2.2.2

/-- On any finite metric space (empty or nonempty), no self-map is Devaney chaotic. -/
theorem not_isMetricDevaneyChaotic_of_finite [Finite X] (f : X → X) :
    ¬ IsMetricDevaneyChaotic f := by
  intro hf
  have := hf.nonempty
  exact not_hasSensitiveDependence_of_finite f hf.hasSensitiveDependence

/-- The underlying metric space of any Devaney chaotic map is infinite. -/
theorem IsMetricDevaneyChaotic.infinite {f : X → X} (hf : IsMetricDevaneyChaotic f) :
    Infinite X := by
  by_contra h
  have : Finite X := not_infinite_iff_finite.mp h
  exact not_isMetricDevaneyChaotic_of_finite f hf

/-- A map $f : X \to X$ on a metric space $X$ is Devaney chaotic on $A \subseteq X$ if $A$ is
forward-invariant under $f$ (`Set.MapsTo f A A`) and the induced restriction `hA.restrict f A A` is
Devaney chaotic on $A$ equipped with the subspace metric. -/
def IsMetricDevaneyChaoticOn (f : X → X) (A : Set X) : Prop :=
  ∃ hA : Set.MapsTo f A A, IsMetricDevaneyChaotic (hA.restrict f A A)

/-- Definitional unfolding of `Dynamics.IsMetricDevaneyChaoticOn`. -/
lemma isMetricDevaneyChaoticOn_def (f : X → X) (A : Set X) :
    IsMetricDevaneyChaoticOn f A =
      ∃ hA : Set.MapsTo f A A, IsMetricDevaneyChaotic (hA.restrict f A A) :=
  rfl

/-- Logical characterization of `Dynamics.IsMetricDevaneyChaoticOn`. -/
@[simp, grind =]
lemma isMetricDevaneyChaoticOn_iff {f : X → X} {A : Set X} :
    IsMetricDevaneyChaoticOn f A ↔
      ∃ hA : Set.MapsTo f A A, IsMetricDevaneyChaotic (hA.restrict f A A) :=
  Iff.rfl

/-- Forward invariance `Set.MapsTo f A A` extracted from `Dynamics.IsMetricDevaneyChaoticOn f A`. -/
lemma IsMetricDevaneyChaoticOn.mapsTo {f : X → X} {A : Set X}
    (hf : IsMetricDevaneyChaoticOn f A) :
    Set.MapsTo f A A :=
  hf.1

/-- Devaney chaos of the induced restriction `hf.mapsTo.restrict f A A`. -/
lemma IsMetricDevaneyChaoticOn.isMetricDevaneyChaotic_restrict {f : X → X} {A : Set X}
    (hf : IsMetricDevaneyChaoticOn f A) : IsMetricDevaneyChaotic (hf.mapsTo.restrict f A A) :=
  hf.2

/-- Any subset $A \subseteq X$ on which $f$ is Devaney chaotic is nonempty. -/
lemma IsMetricDevaneyChaoticOn.nonempty {f : X → X} {A : Set X}
    (hf : IsMetricDevaneyChaoticOn f A) :
    A.Nonempty :=
  Set.nonempty_coe_sort.mp hf.isMetricDevaneyChaotic_restrict.nonempty

/-- Any subset $A \subseteq X$ on which $f$ is Devaney chaotic is infinite. -/
theorem IsMetricDevaneyChaoticOn.infinite {f : X → X} {A : Set X}
    (hf : IsMetricDevaneyChaoticOn f A) :
    A.Infinite :=
  Set.infinite_coe_iff.mp hf.isMetricDevaneyChaotic_restrict.infinite

/-- Given forward invariance `hA : Set.MapsTo f A A`, `Dynamics.IsMetricDevaneyChaoticOn f A`
reduces directly to `Dynamics.IsMetricDevaneyChaotic (hA.restrict f A A)`. -/
lemma isMetricDevaneyChaoticOn_iff_of_mapsTo {f : X → X} {A : Set X} (hA : Set.MapsTo f A A) :
    IsMetricDevaneyChaoticOn f A ↔ IsMetricDevaneyChaotic (hA.restrict f A A) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hA, h⟩⟩

/-- `Dynamics.IsMetricDevaneyChaoticOn f Set.univ` is equivalent to
`Dynamics.IsMetricDevaneyChaotic f`. -/
theorem isMetricDevaneyChaoticOn_univ_iff {f : X → X} :
    IsMetricDevaneyChaoticOn f Set.univ ↔ IsMetricDevaneyChaotic f := by
  let hU : Set.MapsTo f Set.univ Set.univ := Set.mapsTo_univ f Set.univ
  let fU : ↥(Set.univ : Set X) → ↥(Set.univ : Set X) := hU.restrict f Set.univ Set.univ
  let e : ↥(Set.univ : Set X) ≃ₜ X :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtypeVal
      continuous_invFun := Continuous.subtype_mk continuous_id fun _ ↦ trivial }
  have he : e.IsTopologicalConjugacy fU f := Homeomorph.isTopologicalConjugacy_iff.mpr fun _ ↦ rfl
  rw [isMetricDevaneyChaoticOn_iff_of_mapsTo hU, isMetricDevaneyChaotic_iff,
    isMetricDevaneyChaotic_iff]
  have hne : Nonempty ↥(Set.univ : Set X) ↔ Nonempty X := e.toEquiv.nonempty_congr
  have hcont : Continuous fU ↔ Continuous f := by
    refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
    · rw [Homeomorph.isTopologicalConjugacy_iff_comp_symm.mp he]
      exact e.continuous.comp (hc.comp e.symm.continuous)
    · rw [Homeomorph.isTopologicalConjugacy_iff_comp_symm.mp he.symm]
      exact e.symm.continuous.comp (hc.comp e.continuous)
  have hper : Dense (Function.periodicPts fU) ↔ Dense (Function.periodicPts f) := by
    refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
    · rw [← he.image_periodicPts]
      exact e.surjective.denseRange.dense_image e.continuous hd
    · rw [← he.symm.image_periodicPts]
      exact e.symm.surjective.denseRange.dense_image e.symm.continuous hd
  have hsens : HasSensitiveDependence fU ↔ HasSensitiveDependence f := by
    refine exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
    refine ⟨fun h x ε hε ↦ ?_, fun h x ε hε ↦ ?_⟩
    · obtain ⟨y, hxy, n, hn⟩ := h ⟨x, trivial⟩ ε hε
      refine ⟨y.val, hxy, n, ?_⟩
      simpa only [Subtype.dist_eq, fU, coe_restrict_iterate] using hn
    · obtain ⟨y, hxy, n, hn⟩ := h x.val ε hε
      refine ⟨⟨y, trivial⟩, hxy, n, ?_⟩
      simpa only [Subtype.dist_eq, fU, coe_restrict_iterate] using hn
  rw [hne, hcont, he.isTopologicallyTransitive_iff, hper, hsens]

end DevaneyChaosDefs

/-! ### 3. Banks–Brooks–Cairns–Davis–Stacey theorem and topological conjugacy invariance -/

section BanksDevaney

private lemma periodicOrbitFinset_mem_iterate {X : Type*} [DecidableEq X] {f : X → X} {p : ℕ}
    (hp : 0 < p) {q : X} (hq : Function.IsPeriodicPt f p q) (m : ℕ) :
    f^[m] q ∈ (Finset.univ : Finset (Fin p)).image (fun i : Fin p ↦ f^[i.val] q) := by
  refine Finset.mem_image.mpr ⟨⟨m % p, Nat.mod_lt m hp⟩, Finset.mem_univ _, ?_⟩
  dsimp only
  conv_rhs => rw [← Nat.mod_add_div m p, Function.iterate_add_apply, (hq.mul_const (m / p)).eq]

/-- **Banks–Brooks–Cairns–Davis–Stacey Theorem** (*Amer. Math. Monthly* **99**(4), 1992, 332–334):
on any infinite metric space $X$, every continuous, topologically transitive map $f : X \to X$ with
dense periodic points has sensitive dependence on initial conditions. -/
theorem hasSensitiveDependence_of_isTopologicallyTransitive_dense_periodicPts
    {X : Type*} [MetricSpace X] [Infinite X] {f : X → X}
    (hcont : Continuous f) (htrans : IsTopologicallyTransitive f)
    (hdense : Dense (Function.periodicPts f)) :
    HasSensitiveDependence f := by
  classical
  obtain ⟨q₁, -, p₁, hp₁, hq₁⟩ :=
    hdense.inter_open_nonempty Set.univ isOpen_univ Set.univ_nonempty
  let O₁ : Finset X := Finset.univ.image (fun i : Fin p₁ ↦ f^[i.val] q₁)
  have hO₁_orb : ∀ m : ℕ, f^[m] q₁ ∈ O₁ := periodicOrbitFinset_mem_iterate hp₁ hq₁
  have hq₁_mem : q₁ ∈ O₁ := by simpa using hO₁_orb 0
  have hO₁_inv : ∀ r : ℕ, ∀ u ∈ O₁, f^[r] u ∈ O₁ := by
    intro r u hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
    simpa only [← Function.iterate_add_apply] using hO₁_orb (r + i.val)
  have hcompl_ne : ((O₁ : Set X)ᶜ).Nonempty := O₁.finite_toSet.infinite_compl.nonempty
  obtain ⟨q₂, hq₂_notMem, p₂, hp₂, hq₂⟩ :=
    hdense.inter_open_nonempty (O₁ : Set X)ᶜ O₁.finite_toSet.isClosed.isOpen_compl hcompl_ne
  let O₂ : Finset X := Finset.univ.image (fun i : Fin p₂ ↦ f^[i.val] q₂)
  have hO₂_orb : ∀ m : ℕ, f^[m] q₂ ∈ O₂ := periodicOrbitFinset_mem_iterate hp₂ hq₂
  have hq₂_mem : q₂ ∈ O₂ := by simpa using hO₂_orb 0
  have hdisj : Disjoint O₁ O₂ := Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu₂
    have hback : f^[p₂ - i.val] (f^[i.val] q₂) = q₂ := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel i.isLt.le, hq₂.eq]
    exact hq₂_notMem (Finset.mem_coe.mpr (hback ▸ hO₁_inv (p₂ - i.val) _ hu₁))
  let P : Finset (X × X) := O₁ ×ˢ O₂
  have hP_ne : P.Nonempty := ⟨(q₁, q₂), Finset.mem_product.mpr ⟨hq₁_mem, hq₂_mem⟩⟩
  let δ₀ : ℝ := P.inf' hP_ne (fun uv ↦ dist uv.1 uv.2)
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hP_ne).mpr fun uv huv ↦ by
    obtain ⟨hu₁, hu₂⟩ := Finset.mem_product.mp huv
    exact dist_pos.mpr fun heq ↦ Finset.disjoint_left.mp hdisj hu₁ (heq ▸ hu₂)
  let δ : ℝ := δ₀ / 8
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ_pos, fun x ε hε ↦ ?_⟩
  have hfar_disj : (∀ u ∈ O₁, 4 * δ ≤ dist x u) ∨ (∀ v ∈ O₂, 4 * δ ≤ dist x v) := by
    by_contra! hboth
    obtain ⟨⟨u, hu, hxu⟩, ⟨v, hv, hxv⟩⟩ := hboth
    have hδ₀_le : δ₀ ≤ dist u v := by
      dsimp only [δ₀, P]
      exact Finset.inf'_le (fun uv : X × X ↦ dist uv.1 uv.2)
        (b := (u, v)) (Finset.mem_product.mpr ⟨hu, hv⟩)
    have htri : dist u v ≤ dist x u + dist x v := dist_triangle_left u v x
    dsimp [δ] at hxu hxv
    linarith
  obtain ⟨q, hq_far⟩ : ∃ q : X, ∀ m : ℕ, 4 * δ ≤ dist x (f^[m] q) :=
    hfar_disj.elim (fun h1 ↦ ⟨q₁, fun m ↦ h1 _ (hO₁_orb m)⟩)
      (fun h2 ↦ ⟨q₂, fun m ↦ h2 _ (hO₂_orb m)⟩)
  let η : ℝ := min ε δ
  have hη_pos : 0 < η := lt_min hε hδ_pos
  obtain ⟨p, hp_ball, n, hn_pos, hp_per⟩ :=
    hdense.inter_open_nonempty (Metric.ball x η) Metric.isOpen_ball ⟨x, Metric.mem_ball_self hη_pos⟩
  let V : Set X := ⋂ i ∈ Finset.range (n + 1), f^[i] ⁻¹' Metric.ball (f^[i] q) δ
  have hV_open : IsOpen V :=
    isOpen_biInter_finset fun i _ ↦ Metric.isOpen_ball.preimage (hcont.iterate i)
  have hq_V : q ∈ V := Set.mem_iInter₂.mpr fun i _ ↦ Metric.mem_ball_self hδ_pos
  obtain ⟨k, _, ⟨z, hz_ball, rfl⟩, hfkz_V⟩ :=
    isTopologicallyTransitive_iff.mp htrans (Metric.ball x η) V Metric.isOpen_ball
      ⟨x, Metric.mem_ball_self hη_pos⟩ hV_open ⟨q, hq_V⟩
  let c : ℕ := k / n + 1
  let j : ℕ := n * c
  let r : ℕ := j - k
  have hdiv : n * (k / n) + k % n = k := Nat.div_add_mod k n
  have hmod : k % n < n := Nat.mod_lt k hn_pos
  have hj_eq : j = n * (k / n) + n := by dsimp [j, c]; ring
  have hrk : r + k = j := Nat.sub_add_cancel (by omega)
  have hr_mem : r ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by dsimp [r]; omega)
  have hfjz : dist (f^[j] z) (f^[r] q) < δ := by
    have hmem := (Set.mem_iInter₂.mp hfkz_V) r hr_mem
    rw [Set.mem_preimage, ← Function.iterate_add_apply, hrk, Metric.mem_ball] at hmem
    exact hmem
  have hfjp_eq : f^[j] p = p := (hp_per.mul_const c).eq
  have hxp_lt : dist x p < η := by simpa [Metric.mem_ball, dist_comm] using hp_ball
  have hxz_lt : dist x z < η := by simpa [Metric.mem_ball, dist_comm] using hz_ball
  have hxp_δ : dist x (f^[j] p) < δ := by rw [hfjp_eq]; exact hxp_lt.trans_le (min_le_right ε δ)
  have h4δ : 4 * δ ≤ dist x (f^[r] q) := hq_far r
  have htri4 : dist x (f^[r] q) ≤
      dist x (f^[j] p) + dist (f^[j] x) (f^[j] p) + dist (f^[j] x) (f^[j] z) +
        dist (f^[j] z) (f^[r] q) := by
    calc dist x (f^[r] q)
        ≤ dist x (f^[j] x) + dist (f^[j] x) (f^[r] q) := dist_triangle _ _ _
      _ ≤ (dist x (f^[j] p) + dist (f^[j] p) (f^[j] x)) +
            (dist (f^[j] x) (f^[j] z) + dist (f^[j] z) (f^[r] q)) :=
          add_le_add (dist_triangle _ _ _) (dist_triangle _ _ _)
      _ = dist x (f^[j] p) + dist (f^[j] x) (f^[j] p) + dist (f^[j] x) (f^[j] z) +
            dist (f^[j] z) (f^[r] q) := by rw [dist_comm (f^[j] p) (f^[j] x)]; ring
  have hsum : 2 * δ < dist (f^[j] x) (f^[j] p) + dist (f^[j] x) (f^[j] z) := by linarith
  have hor : δ ≤ dist (f^[j] x) (f^[j] p) ∨ δ ≤ dist (f^[j] x) (f^[j] z) := by
    by_contra! hlt
    linarith
  exact hor.elim
    (fun hp_ge ↦ ⟨p, hxp_lt.trans_le (min_le_left ε δ), j, hp_ge⟩)
    (fun hz_ge ↦ ⟨z, hxz_lt.trans_le (min_le_left ε δ), j, hz_ge⟩)

/-- On an infinite metric space $X$, a self-map $f : X \to X$ is Devaney chaotic if and only if $f$
is continuous, topologically transitive, and has dense periodic points. -/
theorem isMetricDevaneyChaotic_iff_of_infinite
    {X : Type*} [MetricSpace X] [Infinite X] {f : X → X} :
    IsMetricDevaneyChaotic f ↔
      Continuous f ∧ IsTopologicallyTransitive f ∧ Dense (Function.periodicPts f) :=
  ⟨fun hf ↦ ⟨hf.continuous, hf.isTopologicallyTransitive, hf.dense_periodicPts⟩,
    fun ⟨hcont, htrans, hdense⟩ ↦
      ⟨inferInstance, hcont, htrans, hdense,
        hasSensitiveDependence_of_isTopologicallyTransitive_dense_periodicPts hcont htrans hdense⟩⟩

end BanksDevaney

end Dynamics

section ConjugacyInvariance

/-- Forward transport of `Dynamics.IsMetricDevaneyChaotic` along a topological conjugacy between
arbitrary metric spaces (finite or infinite). -/
theorem Homeomorph.IsTopologicalConjugacy.isMetricDevaneyChaotic {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hh : h.IsTopologicalConjugacy f g) (hf : Dynamics.IsMetricDevaneyChaotic f) :
    Dynamics.IsMetricDevaneyChaotic g := by
  have : Infinite X := hf.infinite
  have : Infinite Y := Infinite.of_injective h h.injective
  refine Dynamics.isMetricDevaneyChaotic_iff_of_infinite.mpr ⟨?_,
    hh.isTopologicallyTransitive_iff.mp hf.isTopologicallyTransitive, ?_⟩
  · rw [Homeomorph.isTopologicalConjugacy_iff_comp_symm.mp hh]
    exact h.continuous.comp (hf.continuous.comp h.symm.continuous)
  · rw [← hh.image_periodicPts]
    exact h.surjective.denseRange.dense_image h.continuous hf.dense_periodicPts

/-- Unconditional equivalence of `Dynamics.IsMetricDevaneyChaotic` under any topological conjugacy
$h : X \simeq_t Y$ between arbitrary metric spaces (both finite and infinite). -/
theorem Homeomorph.IsTopologicalConjugacy.isMetricDevaneyChaotic_iff {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hh : h.IsTopologicalConjugacy f g) :
    Dynamics.IsMetricDevaneyChaotic f ↔ Dynamics.IsMetricDevaneyChaotic g :=
  ⟨hh.isMetricDevaneyChaotic, hh.symm.isMetricDevaneyChaotic⟩

namespace Dynamics

/-- Unconditional equivalence of `Dynamics.IsMetricDevaneyChaotic` across
`Dynamics.IsTopologicallyConjugate` on arbitrary metric spaces. -/
theorem IsTopologicallyConjugate.isMetricDevaneyChaotic_iff {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] {f : X → X} {g : Y → Y}
    (hfg : IsTopologicallyConjugate f g) :
    IsMetricDevaneyChaotic f ↔ IsMetricDevaneyChaotic g := by
  rcases hfg with ⟨h, hh⟩
  exact hh.isMetricDevaneyChaotic_iff

/-- Invariance of `Dynamics.IsMetricDevaneyChaoticOn` between forward-invariant subsets
$A \subseteq X$ and $B \subseteq Y$ of arbitrary metric spaces conjugated by a homeomorphism
$e : A \simeq_t B$. -/
theorem isMetricDevaneyChaoticOn_iff_of_isTopologicalConjugacy {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] {f : X → X} {g : Y → Y} {A : Set X} {B : Set Y}
    (hA : Set.MapsTo f A A) (hB : Set.MapsTo g B B) {e : ↥A ≃ₜ ↥B}
    (he : e.IsTopologicalConjugacy (hA.restrict f A A) (hB.restrict g B B)) :
    IsMetricDevaneyChaoticOn f A ↔ IsMetricDevaneyChaoticOn g B := by
  rw [isMetricDevaneyChaoticOn_iff_of_mapsTo hA, isMetricDevaneyChaoticOn_iff_of_mapsTo hB]
  exact he.isMetricDevaneyChaotic_iff

end Dynamics

end ConjugacyInvariance

/-! ### 4. Sharpness of infiniteness and canonical interval witnesses -/

namespace Dynamics

section SharpnessAndWitnesses

/-- Forward invariance of `{0, 1} ⊆ ℝ` under the involution $x \mapsto 1 - x$. -/
theorem mapsTo_one_sub_pair :
    Set.MapsTo (fun x : ℝ ↦ 1 - x) ({0, 1} : Set ℝ) ({0, 1} : Set ℝ) := by
  rintro x (rfl | rfl) <;> simp

/-- The isometric involution $x \mapsto 1 - x$ on the finite two-point metric space `{0, 1} ⊆ ℝ`
(realizing the cyclic shift $x \mapsto x + 1$ on $\mathbb{Z}/2\mathbb{Z}$ with $d(0, 1) = 1$). -/
def twoPointSwap : ({0, 1} : Set ℝ) → ({0, 1} : Set ℝ) :=
  mapsTo_one_sub_pair.restrict (fun x : ℝ ↦ 1 - x) ({0, 1} : Set ℝ) ({0, 1} : Set ℝ)

/-- Definitional unfolding of `Dynamics.twoPointSwap`. -/
lemma twoPointSwap_def :
    twoPointSwap =
      mapsTo_one_sub_pair.restrict (fun x : ℝ ↦ 1 - x) ({0, 1} : Set ℝ) ({0, 1} : Set ℝ) :=
  rfl

/-- Coercion of `Dynamics.twoPointSwap x` to $\mathbb{R}$ equals $1 - x$. -/
@[simp, grind =]
lemma coe_twoPointSwap (x : ({0, 1} : Set ℝ)) : (twoPointSwap x : ℝ) = 1 - x :=
  rfl

/-- `Dynamics.twoPointSwap` is an isometry of `{0, 1} ⊆ ℝ`. -/
theorem isometry_twoPointSwap : Isometry twoPointSwap :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, coe_twoPointSwap,
      coe_twoPointSwap, show (1 - (x : ℝ)) - (1 - (y : ℝ)) = -((x : ℝ) - (y : ℝ)) by ring, abs_neg]

/-- `Dynamics.twoPointSwap` is continuous on `{0, 1} ⊆ ℝ`. -/
theorem continuous_twoPointSwap : Continuous twoPointSwap :=
  isometry_twoPointSwap.continuous

/-- The periodic points of `Dynamics.twoPointSwap` are dense in `{0, 1} ⊆ ℝ` (every point has
period $2$). -/
theorem dense_periodicPts_twoPointSwap : Dense (Function.periodicPts twoPointSwap) :=
  dense_iff_inter_open.mpr fun _ _ ⟨x, hxU⟩ ↦
    ⟨x, hxU, 2, by omega, Subtype.ext (by
      change 1 - (1 - (x : ℝ)) = (x : ℝ)
      ring)⟩

/-- `Dynamics.twoPointSwap` is topologically transitive on `{0, 1} ⊆ ℝ`. -/
theorem isTopologicallyTransitive_twoPointSwap : IsTopologicallyTransitive twoPointSwap := by
  rw [isTopologicallyTransitive_iff]
  intro U V _ ⟨u, hu⟩ _ ⟨v, hv⟩
  rcases u.property with hu0 | hu1 <;> rcases v.property with hv0 | hv1
  · refine ⟨0, v, ⟨u, hu, Subtype.ext ?_⟩, hv⟩
    simpa [hu0] using hv0.symm
  · refine ⟨1, v, ⟨u, hu, Subtype.ext ?_⟩, hv⟩
    have hv1' : (v : ℝ) = 1 := hv1
    simp [hu0, hv1']
  · refine ⟨1, v, ⟨u, hu, Subtype.ext ?_⟩, hv⟩
    have hu1' : (u : ℝ) = 1 := hu1
    simp [hu1', hv0]
  · refine ⟨0, v, ⟨u, hu, Subtype.ext ?_⟩, hv⟩
    have hu1' : (u : ℝ) = 1 := hu1
    have hv1' : (v : ℝ) = 1 := hv1
    simp [hu1', hv1']

/-- `Dynamics.twoPointSwap` fails sensitive dependence on initial conditions. -/
theorem not_hasSensitiveDependence_twoPointSwap : ¬ HasSensitiveDependence twoPointSwap := by
  have : Nonempty ({0, 1} : Set ℝ) := ⟨⟨0, Or.inl rfl⟩⟩
  have : Finite ({0, 1} : Set ℝ) := ((Set.finite_singleton (1 : ℝ)).insert 0).to_subtype
  exact not_hasSensitiveDependence_of_finite twoPointSwap

/-- `Dynamics.twoPointSwap` is not Devaney chaotic. -/
theorem not_isMetricDevaneyChaotic_twoPointSwap : ¬ IsMetricDevaneyChaotic twoPointSwap := by
  have : Finite ({0, 1} : Set ℝ) := ((Set.finite_singleton (1 : ℝ)).insert 0).to_subtype
  exact not_isMetricDevaneyChaotic_of_finite twoPointSwap

/-- The involution $x \mapsto 1 - x$ on $\mathbb{R}$ is not Devaney chaotic on the finite invariant
subset `{0, 1} ⊆ ℝ`. -/
theorem not_isMetricDevaneyChaoticOn_one_sub_pair :
    ¬ IsMetricDevaneyChaoticOn (fun x : ℝ ↦ 1 - x) ({0, 1} : Set ℝ) := by
  rw [isMetricDevaneyChaoticOn_iff_of_mapsTo mapsTo_one_sub_pair, ← twoPointSwap_def]
  exact not_isMetricDevaneyChaotic_twoPointSwap

/-- **Sharpness of `[Infinite X]` in the Banks–Brooks–Cairns–Davis–Stacey theorem**: there exists a
finite nontrivial metric space $X$ and an isometric (hence continuous), topologically transitive map
$f : X \to X$ with dense periodic points that neither has sensitive dependence on initial conditions
nor is Devaney chaotic. -/
theorem exists_finite_continuous_transitive_dense_periodicPts_not_sensitive :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Finite X) (_ : Nontrivial X) (f : X → X),
      Isometry f ∧ Continuous f ∧ IsTopologicallyTransitive f ∧
        Dense (Function.periodicPts f) ∧ ¬ HasSensitiveDependence f ∧ ¬ IsMetricDevaneyChaotic f :=
  ⟨({0, 1} : Set ℝ), inferInstance,
    ((Set.finite_singleton (1 : ℝ)).insert 0).to_subtype,
    ⟨⟨0, Or.inl rfl⟩, ⟨1, Or.inr rfl⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩,
    twoPointSwap, isometry_twoPointSwap, continuous_twoPointSwap,
    isTopologicallyTransitive_twoPointSwap, dense_periodicPts_twoPointSwap,
    not_hasSensitiveDependence_twoPointSwap, not_isMetricDevaneyChaotic_twoPointSwap⟩

/-- The identity map on $\mathbb{R}$ is not topologically transitive. -/
theorem not_isTopologicallyTransitive_id_real : ¬ IsTopologicallyTransitive (id : ℝ → ℝ) := by
  rw [isTopologicallyTransitive_iff]
  intro h
  obtain ⟨n, _, ⟨x, hx, rfl⟩, hy⟩ :=
    h (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) isOpen_Iio ⟨-1, by norm_num⟩ isOpen_Ioi ⟨1, by norm_num⟩
  simp only [Function.iterate_id, id_eq, Set.mem_Iio, Set.mem_Ioi] at hx hy
  linarith

/-- The identity map on $\mathbb{R}$ does not have sensitive dependence on initial conditions. -/
theorem not_hasSensitiveDependence_id_real : ¬ HasSensitiveDependence (id : ℝ → ℝ) :=
  isometry_id.not_hasSensitiveDependence

/-- The identity map on $\mathbb{R}$ is not Devaney chaotic. -/
theorem not_isMetricDevaneyChaotic_id_real : ¬ IsMetricDevaneyChaotic (id : ℝ → ℝ) :=
  fun hf ↦ not_isTopologicallyTransitive_id_real hf.isTopologicallyTransitive

/-- The restricted full symmetric tent map `Dynamics.tentMapIcc` on $[0, 1]$ is Devaney chaotic. -/
theorem isMetricDevaneyChaotic_tentMapIcc : IsMetricDevaneyChaotic tentMapIcc := by
  have : Infinite (Set.Icc (0 : ℝ) 1) := (Set.Icc_infinite (zero_lt_one : (0 : ℝ) < 1)).to_subtype
  refine isMetricDevaneyChaotic_iff_of_infinite.mpr
    ⟨continuous_induced_rng.mpr (continuous_tentMap.comp continuous_subtypeVal),
      isTopologicallyMixing_tentMapIcc.isTopologicallyTransitive, ?_⟩
  have hper : Function.periodicPts tentMapIcc = Subtype.val ⁻¹' Function.periodicPts tentMap := by
    ext x
    exact exists_congr fun n ↦ and_congr_right fun _ ↦ by
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, Subtype.ext_iff, coe_tentMapIcc_iterate]
  exact hper ▸ dense_periodicPts_tentMap_Icc

/-- The restricted full symmetric tent map `Dynamics.tentMapIcc` on $[0, 1]$ has sensitive
dependence on initial conditions. -/
theorem hasSensitiveDependence_tentMapIcc : HasSensitiveDependence tentMapIcc :=
  isMetricDevaneyChaotic_tentMapIcc.hasSensitiveDependence

/-- The restricted full logistic map `Dynamics.logisticFourIcc` ($L_4(x) = 4x(1 - x)$ on $[0, 1]$)
is Devaney chaotic, obtained from `Dynamics.isMetricDevaneyChaotic_tentMapIcc` via the Ulam–von
Neumann topological conjugacy `Dynamics.ulamHomeomorphIcc`. -/
theorem isMetricDevaneyChaotic_logisticFourIcc : IsMetricDevaneyChaotic logisticFourIcc :=
  (Homeomorph.isTopologicalConjugacy_iff.mpr
    semiconj_ulamHomeomorphIcc).isMetricDevaneyChaotic_iff.mp isMetricDevaneyChaotic_tentMapIcc

/-- The restricted full logistic map `Dynamics.logisticFourIcc` on $[0, 1]$ has sensitive dependence
on initial conditions. -/
theorem hasSensitiveDependence_logisticFourIcc : HasSensitiveDependence logisticFourIcc :=
  isMetricDevaneyChaotic_logisticFourIcc.hasSensitiveDependence

/-- The full symmetric tent map `Dynamics.tentMap` ($T(x) = 1 - |2x - 1|$) is Devaney chaotic on
$[0, 1]$. -/
theorem isMetricDevaneyChaoticOn_tentMap_Icc :
    IsMetricDevaneyChaoticOn tentMap (Set.Icc (0 : ℝ) 1) :=
  (isMetricDevaneyChaoticOn_iff_of_mapsTo mapsTo_tentMap_Icc).mpr
    (tentMapIcc_def ▸ isMetricDevaneyChaotic_tentMapIcc)

/-- The full logistic map `Dynamics.logisticMap 4` ($L_4(x) = 4x(1 - x)$) is Devaney chaotic on
$[0, 1]$. -/
theorem isMetricDevaneyChaoticOn_logisticFour_Icc :
    IsMetricDevaneyChaoticOn (logisticMap 4) (Set.Icc (0 : ℝ) 1) :=
  (isMetricDevaneyChaoticOn_iff_of_mapsTo mapsTo_logisticFour_Icc).mpr
    (logisticFourIcc_def ▸ isMetricDevaneyChaotic_logisticFourIcc)

end SharpnessAndWitnesses

end Dynamics
