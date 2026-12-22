module

public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism

/-!
# Metric Adjacency, Sensitivity, and Adaptive Sequential Composition

This module develops metric dataset adjacencies on real coordinate spaces, relational
measure-theoretic differential privacy, global and local $\ell_1$-sensitivity on dataset universes,
scale-rigidity impossibility theorems for Laplace laws, and Markov-kernel adaptive sequential
composition:

1. **Metric adjacencies and relational privacy**: `vecL1Dist`, `CoordAlphaAdj`, `L1BallAdj`, and
   `IsRelationDP` with monotonicity, post-processing, relation contravariance, and equivalence with
   `IsDifferentiallyPrivate` under `AdjacentDatasets`.
2. **Global and local $\ell_1$-sensitivity**: `globalL1Sensitivity` and `localL1Sensitivity` on
   $U \subseteq D$ with `Nonempty` and `BddAbove` guards, domination bounds, and strict separation.
3. **Relational Laplace mechanism and scale rigidity**: pure $(\varepsilon, 0)$ relational privacy,
   local-sensitivity calibration, and impossibility of $(\varepsilon, 0)$-indistinguishability for
   Laplace laws with distinct positive scales $b_1 \neq b_2$.
4. **Adaptive sequential composition via Markov kernels**: pure $(\varepsilon_1 + \varepsilon_2, 0)$
   composition-products (`Measure.compProd`), $T$-step adaptive transcript measures
   `adaptiveTranscriptMeasure`, adaptive vector Laplace kernels `adaptiveLaplaceKernel`, $T$-step
   budget splitting, and tight two-round genuinely adaptive Laplace benchmarks.

## Main declarations

- `InformationTheory.vecL1Dist`, `InformationTheory.CoordAlphaAdj`,
  `InformationTheory.L1BallAdj`, `InformationTheory.IsRelationDP`:
  $\ell_1$-distance, coordinate and $\ell_1$-ball adjacencies, and relational privacy.
- `InformationTheory.globalL1Sensitivity`, `InformationTheory.localL1Sensitivity`,
  `InformationTheory.localL1Sensitivity_le_globalL1Sensitivity`:
  global and local $\ell_1$-sensitivities on $U \subseteq D$ and their order calculus.
- `InformationTheory.isRelationDP_laplaceScalar`, `InformationTheory.isRelationDP_laplacePiMeasure`,
  `InformationTheory.isApproxIndistinguishable_laplacePiMeasure_of_localL1Sensitivity_le`,
  `InformationTheory.not_isApproxIndistinguishable_laplaceMeasure_of_ne_scale`,
  `InformationTheory.not_isApproxIndistinguishable_laplacePiMeasure_of_ne_scale`:
  relational Laplace privacy, local-sensitivity calibration, and unequal-scale impossibility.
- `InformationTheory.IsApproxIndistinguishable.compProd`, `InformationTheory.IsRelationDP.compProd`,
  `InformationTheory.adaptiveTranscriptMeasure`, `InformationTheory.adaptiveLaplaceKernel`,
  `InformationTheory.adaptiveLaplaceTranscript`,
  `InformationTheory.isRelationDP_adaptiveLaplaceTranscript`:
  two-step and $T$-step adaptive composition and adaptive vector Laplace transcripts.

## References

* Vladimir Dvorkin, Pascal Van Hentenryck, Jalal Kazempour, Pierre Pinson, *Differentially
  Private Distributed Optimal Power Flow*, arXiv:1910.10136 (2019) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace InformationTheory

/-! ### Vector $\ell_1$-distance, metric adjacencies, and relational differential privacy -/

section VecL1Dist
variable {ι : Type*} [Fintype ι]

/-- Vector $\ell_1$-distance $\sum_{i \in \iota} |u_i - v_i|$ on $\iota \to \mathbb{R}$. -/
def vecL1Dist (u v : ι → ℝ) : ℝ := ∑ i : ι, |u i - v i|

lemma vecL1Dist_def (u v : ι → ℝ) : vecL1Dist u v = ∑ i : ι, |u i - v i| := rfl

@[simp, grind =] lemma vecL1Dist_self (u : ι → ℝ) : vecL1Dist u u = 0 := by simp [vecL1Dist_def]

/-- Symmetry of `InformationTheory.vecL1Dist`. -/
lemma vecL1Dist_comm (u v : ι → ℝ) : vecL1Dist u v = vecL1Dist v u := by
  simp only [vecL1Dist_def, abs_sub_comm]

/-- Nonnegativity of `InformationTheory.vecL1Dist`. -/
lemma vecL1Dist_nonneg (u v : ι → ℝ) : 0 ≤ vecL1Dist u v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Triangle inequality for `InformationTheory.vecL1Dist`. -/
lemma vecL1Dist_triangle (u v w : ι → ℝ) : vecL1Dist u w ≤ vecL1Dist u v + vecL1Dist v w := by
  rw [vecL1Dist_def, vecL1Dist_def, vecL1Dist_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_sub_le (u i) (v i) (w i)

/-- Every single-coordinate absolute difference is bounded by `vecL1Dist`. -/
lemma abs_sub_le_vecL1Dist (u v : ι → ℝ) (i : ι) : |u i - v i| ≤ vecL1Dist u v :=
  Finset.single_le_sum (fun j _ ↦ abs_nonneg (u j - v j)) (Finset.mem_univ i)

/-- Definiteness of `InformationTheory.vecL1Dist`: $\mathrm{vecL1Dist}(u, v) = 0 \leftrightarrow
u = v$. -/
@[simp] lemma vecL1Dist_eq_zero_iff {u v : ι → ℝ} : vecL1Dist u v = 0 ↔ u = v := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ vecL1Dist_self u⟩
  have hi : |u i - v i| ≤ 0 := h ▸ abs_sub_le_vecL1Dist u v i
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hi (abs_nonneg _)))

end VecL1Dist

section MetricAdjacency

section CoordAlphaAdj
variable {ι : Type*}

/-- Coordinate $\alpha$-adjacency on $\iota \to \mathbb{R}$: agreement outside one coordinate $i_0$
where $|x_{i_0} - x'_{i_0}| \le \alpha$. -/
def CoordAlphaAdj (α : ℝ) (x x' : ι → ℝ) : Prop :=
  ∃ i₀ : ι, |x i₀ - x' i₀| ≤ α ∧ ∀ j : ι, j ≠ i₀ → x j = x' j

lemma coordAlphaAdj_def (α : ℝ) (x x' : ι → ℝ) :
    CoordAlphaAdj α x x' = (∃ i₀ : ι, |x i₀ - x' i₀| ≤ α ∧ ∀ j : ι, j ≠ i₀ → x j = x' j) := rfl

@[simp, grind =] lemma coordAlphaAdj_iff (α : ℝ) (x x' : ι → ℝ) :
    CoordAlphaAdj α x x' ↔ ∃ i₀ : ι, |x i₀ - x' i₀| ≤ α ∧ ∀ j : ι, j ≠ i₀ → x j = x' j := Iff.rfl

/-- Symmetry of `InformationTheory.CoordAlphaAdj`. -/
lemma CoordAlphaAdj.symm {α : ℝ} {x x' : ι → ℝ} (h : CoordAlphaAdj α x x') :
    CoordAlphaAdj α x' x := by
  rcases h with ⟨i₀, hle, hoff⟩; exact ⟨i₀, by rwa [abs_sub_comm], fun j hj ↦ (hoff j hj).symm⟩

lemma coordAlphaAdj_comm (α : ℝ) (x x' : ι → ℝ) :
    CoordAlphaAdj α x x' ↔ CoordAlphaAdj α x' x := ⟨CoordAlphaAdj.symm, CoordAlphaAdj.symm⟩

/-- Reflexivity of `InformationTheory.CoordAlphaAdj` on nonempty index types when $\alpha \ge 0$. -/
lemma coordAlphaAdj_refl [Nonempty ι] {α : ℝ} (hα : 0 ≤ α) (x : ι → ℝ) : CoordAlphaAdj α x x :=
  let ⟨i₀⟩ := ‹Nonempty ι›; ⟨i₀, by simpa using hα, fun _ _ ↦ rfl⟩

/-- Monotonicity of `InformationTheory.CoordAlphaAdj` in the threshold $\alpha$. -/
lemma CoordAlphaAdj.mono {α₁ α₂ : ℝ} {x x' : ι → ℝ} (h : CoordAlphaAdj α₁ x x') (hα : α₁ ≤ α₂) :
    CoordAlphaAdj α₂ x x' := by rcases h with ⟨i₀, hle, hoff⟩; exact ⟨i₀, hle.trans hα, hoff⟩

/-- `CoordAlphaAdj` from equality off $i_0$ and $|x_{i_0} - x'_{i_0}| \le \alpha$. -/
lemma coordAlphaAdj_of_eq_off_single {α : ℝ} {x x' : ι → ℝ} {i₀ : ι}
    (hoff : ∀ j : ι, j ≠ i₀ → x j = x' j) (hle : |x i₀ - x' i₀| ≤ α) :
    CoordAlphaAdj α x x' := ⟨i₀, hle, hoff⟩

/-- Updating coordinate $i_0$ of $x$ to $v$ with $|v - x_{i_0}| \le \alpha$ yields a neighbor. -/
lemma coordAlphaAdj_update [DecidableEq ι] {α : ℝ} {x : ι → ℝ} {i₀ : ι} {v : ℝ}
    (hv : |v - x i₀| ≤ α) : CoordAlphaAdj α x (Function.update x i₀ v) :=
  ⟨i₀, by simpa [abs_sub_comm] using hv, fun j hj ↦ (Function.update_of_ne hj v x).symm⟩

end CoordAlphaAdj

section L1BallAdj
variable {ι : Type*} [Fintype ι]

/-- $\ell_1$-ball $\alpha$-adjacency on $\iota \to \mathbb{R}$: $\mathrm{vecL1Dist}\le \alpha$. -/
def L1BallAdj (α : ℝ) (x x' : ι → ℝ) : Prop := vecL1Dist x x' ≤ α

lemma l1BallAdj_def (α : ℝ) (x x' : ι → ℝ) : L1BallAdj α x x' = (vecL1Dist x x' ≤ α) := rfl

@[simp, grind =] lemma l1BallAdj_iff (α : ℝ) (x x' : ι → ℝ) :
    L1BallAdj α x x' ↔ vecL1Dist x x' ≤ α := Iff.rfl

/-- Symmetry of `InformationTheory.L1BallAdj`. -/
lemma L1BallAdj.symm {α : ℝ} {x x' : ι → ℝ} (h : L1BallAdj α x x') : L1BallAdj α x' x := by
  rwa [l1BallAdj_iff, vecL1Dist_comm]

lemma l1BallAdj_comm (α : ℝ) (x x' : ι → ℝ) : L1BallAdj α x x' ↔ L1BallAdj α x' x :=
  ⟨L1BallAdj.symm, L1BallAdj.symm⟩

/-- Reflexivity of `InformationTheory.L1BallAdj` when $\alpha \ge 0$. -/
lemma l1BallAdj_refl {α : ℝ} (hα : 0 ≤ α) (x : ι → ℝ) : L1BallAdj α x x := by
  simpa [l1BallAdj_iff] using hα

/-- Monotonicity of `InformationTheory.L1BallAdj` in the radius $\alpha$. -/
lemma L1BallAdj.mono {α₁ α₂ : ℝ} {x x' : ι → ℝ} (h : L1BallAdj α₁ x x') (hα : α₁ ≤ α₂) :
    L1BallAdj α₂ x x' := le_trans h hα

/-- Coordinate $\alpha$-adjacency implies $\ell_1$-ball $\alpha$-adjacency on finite index types. -/
lemma CoordAlphaAdj.l1BallAdj {α : ℝ} {x x' : ι → ℝ} (h : CoordAlphaAdj α x x') :
    L1BallAdj α x x' := by
  classical
  rcases h with ⟨i₀, hle, hoff⟩
  rw [l1BallAdj_iff, vecL1Dist_def, Finset.sum_eq_single i₀]
  · exact hle
  · intro j _ hj; rw [hoff j hj, sub_self, abs_zero]
  · simp

end L1BallAdj

/-- On `Fin 2 → ℝ` with $\alpha > 0$, $(\alpha / 2, \alpha / 2)$ and $(0, 0)$ satisfy `L1BallAdj`
without satisfying `CoordAlphaAdj`. -/
lemma exists_l1BallAdj_and_not_coordAlphaAdj {α : ℝ} (hα : 0 < α) :
    ∃ x x' : Fin 2 → ℝ, L1BallAdj α x x' ∧ ¬ CoordAlphaAdj α x x' := by
  refine ⟨fun _ ↦ α / 2, 0, ?_, ?_⟩
  · rw [l1BallAdj_iff, vecL1Dist_def, Fin.sum_univ_two]; simp [abs_of_pos (half_pos hα)]
  · rintro ⟨i₀, _, hoff⟩
    fin_cases i₀
    · have h1 := hoff 1 (by decide); simp only [Pi.zero_apply] at h1; linarith
    · have h0 := hoff 0 (by decide); simp only [Pi.zero_apply] at h0; linarith

end MetricAdjacency

section RelationDP
variable {D Y : Type*} [MeasurableSpace Y]

/-- Relational $(\varepsilon, \delta)$-differential privacy of $M : D \to \mathrm{Measure}\,Y$ with
respect to a binary relation $R$ on $D$. -/
def IsRelationDP (R : D → D → Prop) (M : D → Measure Y) (ε δ : ℝ) : Prop :=
  ∀ d d' : D, R d d' → IsApproxIndistinguishable ε δ (M d) (M d')

lemma isRelationDP_def (R : D → D → Prop) (M : D → Measure Y) (ε δ : ℝ) :
    IsRelationDP R M ε δ = (∀ d d' : D, R d d' → IsApproxIndistinguishable ε δ (M d) (M d')) := rfl

@[grind =] lemma isRelationDP_iff (R : D → D → Prop) (M : D → Measure Y) (ε δ : ℝ) :
    IsRelationDP R M ε δ ↔ ∀ d d' : D, R d d' → IsApproxIndistinguishable ε δ (M d) (M d') :=
  Iff.rfl

lemma IsRelationDP.apply {R : D → D → Prop} {M : D → Measure Y} {ε δ : ℝ}
    (h : IsRelationDP R M ε δ) {d d' : D} (hd : R d d') :
    IsApproxIndistinguishable ε δ (M d) (M d') := h d d' hd

/-- Monotonicity of `InformationTheory.IsRelationDP` in the privacy parameters. -/
lemma IsRelationDP.mono {R : D → D → Prop} {M : D → Measure Y} {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (h : IsRelationDP R M ε₁ δ₁) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) : IsRelationDP R M ε₂ δ₂ :=
  fun d d' hd ↦ (h d d' hd).mono hε hδ

/-- Measurable post-processing invariance for `InformationTheory.IsRelationDP`. -/
theorem IsRelationDP.map {Y' : Type*} [MeasurableSpace Y'] {R : D → D → Prop}
    {M : D → Measure Y} {ε δ : ℝ} (h : IsRelationDP R M ε δ) {f : Y → Y'} (hf : Measurable f) :
    IsRelationDP R (fun d ↦ (M d).map f) ε δ := fun d d' hd ↦ (h d d' hd).map hf

/-- Contravariance (antitonicity) of `InformationTheory.IsRelationDP` in the adjacency relation. -/
lemma IsRelationDP.anti_rel {R₁ R₂ : D → D → Prop} {M : D → Measure Y} {ε δ : ℝ}
    (h : IsRelationDP R₂ M ε δ) (hR : ∀ d d' : D, R₁ d d' → R₂ d d') : IsRelationDP R₁ M ε δ :=
  fun d d' hd ↦ h d d' (hR d d' hd)

/-- Any constant finite-measure mechanism is relationally $(\varepsilon, \delta)$-DP for all
$\varepsilon, \delta \ge 0$. -/
lemma isRelationDP_const (R : D → D → Prop) (μ : Measure Y) [IsFiniteMeasure μ] {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : IsRelationDP R (fun _ ↦ μ) ε δ :=
  fun _ _ _ ↦ isApproxIndistinguishable_refl μ hε hδ

/-- Equivalence between `IsDifferentiallyPrivate` on `Fin n → Z` and `IsRelationDP` under
`AdjacentDatasets`. -/
lemma isDifferentiallyPrivate_iff_isRelationDP_adjacentDatasets {Z : Type*} {n : ℕ}
    (A : (Fin n → Z) → Measure Y) (ε δ : ℝ) :
    IsDifferentiallyPrivate A ε δ ↔ IsRelationDP AdjacentDatasets A ε δ := by
  rw [isDifferentiallyPrivate_iff, isRelationDP_iff]

end RelationDP

/-! ### Global and local $\ell_1$-sensitivity on dataset universes -/

section Sensitivity
variable {D ι : Type*} [Fintype ι]

/-- Set of pairwise $\ell_1$-variations $\mathrm{vecL1Dist}(q(d), q(d'))$ on $U$ under $R$. -/
def globalL1SensitivitySet (U : Set D) (R : D → D → Prop) (q : D → (ι → ℝ)) : Set ℝ :=
  {r : ℝ | ∃ d ∈ U, ∃ d' ∈ U, R d d' ∧ vecL1Dist (q d) (q d') = r}

lemma globalL1SensitivitySet_def (U : Set D) (R : D → D → Prop) (q : D → (ι → ℝ)) :
    globalL1SensitivitySet U R q =
      {r : ℝ | ∃ d ∈ U, ∃ d' ∈ U, R d d' ∧ vecL1Dist (q d) (q d') = r} := rfl

@[simp, grind =] lemma mem_globalL1SensitivitySet_iff {U : Set D} {R : D → D → Prop}
    {q : D → (ι → ℝ)} {r : ℝ} :
    r ∈ globalL1SensitivitySet U R q ↔
      ∃ d ∈ U, ∃ d' ∈ U, R d d' ∧ vecL1Dist (q d) (q d') = r := Iff.rfl

/-- Global $\ell_1$-sensitivity of $q$ on $U$ with respect to $R$. -/
noncomputable def globalL1Sensitivity (U : Set D) (R : D → D → Prop) (q : D → (ι → ℝ)) : ℝ :=
  sSup (globalL1SensitivitySet U R q)

lemma globalL1Sensitivity_def (U : Set D) (R : D → D → Prop) (q : D → (ι → ℝ)) :
    globalL1Sensitivity U R q = sSup (globalL1SensitivitySet U R q) := rfl

/-- Set of local $\ell_1$-variations $\mathrm{vecL1Dist}(q(d), q(d'))$ from $d$ to $d' \in U$. -/
def localL1SensitivitySet (U : Set D) (R : D → D → Prop) (q : D → (ι → ℝ)) (d : D) : Set ℝ :=
  {r : ℝ | ∃ d' ∈ U, R d d' ∧ vecL1Dist (q d) (q d') = r}

lemma localL1SensitivitySet_def (U : Set D) (R : D → D → Prop) (q : D → (ι → ℝ)) (d : D) :
    localL1SensitivitySet U R q d = {r : ℝ | ∃ d' ∈ U, R d d' ∧ vecL1Dist (q d) (q d') = r} := rfl

@[simp, grind =] lemma mem_localL1SensitivitySet_iff {U : Set D} {R : D → D → Prop}
    {q : D → (ι → ℝ)} {d : D} {r : ℝ} :
    r ∈ localL1SensitivitySet U R q d ↔ ∃ d' ∈ U, R d d' ∧ vecL1Dist (q d) (q d') = r := Iff.rfl

/-- Local $\ell_1$-sensitivity of $q$ at $d$ relative to $(U, R)$. -/
noncomputable def localL1Sensitivity (U : Set D) (R : D → D → Prop) (q : D → (ι → ℝ)) (d : D) :
    ℝ := sSup (localL1SensitivitySet U R q d)

lemma localL1Sensitivity_def (U : Set D) (R : D → D → Prop) (q : D → (ι → ℝ)) (d : D) :
    localL1Sensitivity U R q d = sSup (localL1SensitivitySet U R q d) := rfl

/-- For $d \in U$, the local sensitivity set at $d$ is contained in the global sensitivity set. -/
lemma localL1SensitivitySet_subset_globalL1SensitivitySet {U : Set D} {R : D → D → Prop}
    {q : D → (ι → ℝ)} {d : D} (hd : d ∈ U) :
    localL1SensitivitySet U R q d ⊆ globalL1SensitivitySet U R q := by
  rintro r ⟨d', hd', hR, rfl⟩; exact ⟨d, hd, d', hd', hR, rfl⟩

/-- Uniform coordinate bound $|q(d)_i| \le B$ on $U$ bounds `globalL1SensitivitySet` above. -/
lemma bddAbove_globalL1SensitivitySet_of_norm_le {U : Set D} {R : D → D → Prop}
    {q : D → (ι → ℝ)} {B : ℝ} (hq : ∀ d ∈ U, ∀ i : ι, |q d i| ≤ B) :
    BddAbove (globalL1SensitivitySet U R q) := by
  refine ⟨∑ _ : ι, 2 * max B 0, ?_⟩; rintro r ⟨d, hd, d', hd', _, rfl⟩
  rw [vecL1Dist_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : |q d i - q d' i| ≤ |q d i| + |q d' i| := by
    simpa [sub_eq_add_neg] using abs_add_le (q d i) (-q d' i)
  linarith [hq d hd i, hq d' hd' i, le_max_left B 0]

/-- Boundedness above of `globalL1SensitivitySet` implies boundedness above at $d \in U$. -/
lemma bddAbove_localL1SensitivitySet_of_bddAbove_global {U : Set D} {R : D → D → Prop}
    {q : D → (ι → ℝ)} {d : D} (hd : d ∈ U) (hBdd : BddAbove (globalL1SensitivitySet U R q)) :
    BddAbove (localL1SensitivitySet U R q d) :=
  hBdd.mono (localL1SensitivitySet_subset_globalL1SensitivitySet hd)

/-- Pointwise bound of $\mathrm{vecL1Dist}(q(d), q(d'))$ by `localL1Sensitivity` when bounded. -/
lemma vecL1Dist_le_localL1Sensitivity {U : Set D} {R : D → D → Prop} {q : D → (ι → ℝ)}
    {d d' : D} (hd' : d' ∈ U) (hR : R d d') (hBdd : BddAbove (localL1SensitivitySet U R q d)) :
    vecL1Dist (q d) (q d') ≤ localL1Sensitivity U R q d := le_csSup hBdd ⟨d', hd', hR, rfl⟩

/-- Pointwise bound of $\mathrm{vecL1Dist}(q(d), q(d'))$ by `globalL1Sensitivity` when bounded. -/
lemma vecL1Dist_le_globalL1Sensitivity {U : Set D} {R : D → D → Prop} {q : D → (ι → ℝ)}
    {d d' : D} (hd : d ∈ U) (hd' : d' ∈ U) (hR : R d d')
    (hBdd : BddAbove (globalL1SensitivitySet U R q)) :
    vecL1Dist (q d) (q d') ≤ globalL1Sensitivity U R q := le_csSup hBdd ⟨d, hd, d', hd', hR, rfl⟩

/-- Nonnegativity of `localL1Sensitivity` when `localL1SensitivitySet` is nonempty. -/
lemma localL1Sensitivity_nonneg_of_nonempty {U : Set D} {R : D → D → Prop} {q : D → (ι → ℝ)}
    {d : D} (hne : (localL1SensitivitySet U R q d).Nonempty) :
    0 ≤ localL1Sensitivity U R q d := by
  by_cases hBdd : BddAbove (localL1SensitivitySet U R q d)
  · rcases hne with ⟨_, d', hd', hR, rfl⟩
    exact (vecL1Dist_nonneg _ _).trans (vecL1Dist_le_localL1Sensitivity hd' hR hBdd)
  · rw [localL1Sensitivity_def, Real.sSup_of_not_bddAbove hBdd]

/-- Nonnegativity of `globalL1Sensitivity` when `globalL1SensitivitySet` is nonempty. -/
lemma globalL1Sensitivity_nonneg_of_nonempty {U : Set D} {R : D → D → Prop} {q : D → (ι → ℝ)}
    (hne : (globalL1SensitivitySet U R q).Nonempty) : 0 ≤ globalL1Sensitivity U R q := by
  by_cases hBdd : BddAbove (globalL1SensitivitySet U R q)
  · rcases hne with ⟨_, d, hd, d', hd', hR, rfl⟩
    exact (vecL1Dist_nonneg _ _).trans (vecL1Dist_le_globalL1Sensitivity hd hd' hR hBdd)
  · rw [globalL1Sensitivity_def, Real.sSup_of_not_bddAbove hBdd]

/-- Local $\ell_1$-sensitivity at $d \in U$ is at most global $\ell_1$-sensitivity on $U$. -/
theorem localL1Sensitivity_le_globalL1Sensitivity {U : Set D} {R : D → D → Prop}
    {q : D → (ι → ℝ)} {d : D} (hd : d ∈ U) (hne : (localL1SensitivitySet U R q d).Nonempty)
    (hBdd : BddAbove (globalL1SensitivitySet U R q)) :
    localL1Sensitivity U R q d ≤ globalL1Sensitivity U R q :=
  csSup_le_csSup hBdd hne (localL1SensitivitySet_subset_globalL1SensitivitySet hd)

/-- Upper-bound criterion for `localL1Sensitivity` on a nonempty local sensitivity set. -/
lemma localL1Sensitivity_le_of_forall {U : Set D} {R : D → D → Prop} {q : D → (ι → ℝ)} {d : D}
    {Δ : ℝ} (hne : (localL1SensitivitySet U R q d).Nonempty)
    (hΔ : ∀ d' ∈ U, R d d' → vecL1Dist (q d) (q d') ≤ Δ) :
    localL1Sensitivity U R q d ≤ Δ := csSup_le hne fun _ ⟨d', hd', hR, hEq⟩ ↦ hEq ▸ hΔ d' hd' hR

/-- Upper-bound criterion for `globalL1Sensitivity` on a nonempty global sensitivity set. -/
lemma globalL1Sensitivity_le_of_forall {U : Set D} {R : D → D → Prop} {q : D → (ι → ℝ)}
    {Δ : ℝ} (hne : (globalL1SensitivitySet U R q).Nonempty)
    (hΔ : ∀ d ∈ U, ∀ d' ∈ U, R d d' → vecL1Dist (q d) (q d') ≤ Δ) :
    globalL1Sensitivity U R q ≤ Δ :=
  csSup_le hne fun _ ⟨d, hd, d', hd', hR, hEq⟩ ↦ hEq ▸ hΔ d hd d' hd' hR

end Sensitivity

/-- Strict separation between local and global $\ell_1$-sensitivity on $\{0, 1, 2\} \subseteq
\mathrm{Fin}\,1 \to \mathbb{R}$ for $d \mapsto (d_0^2)$ under `CoordAlphaAdj 1`. -/
lemma localL1Sensitivity_lt_globalL1Sensitivity_sq :
    let U : Set (Fin 1 → ℝ) := {d | d 0 = 0 ∨ d 0 = 1 ∨ d 0 = 2}
    let q : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun d _ ↦ (d 0) ^ 2
    localL1Sensitivity U (CoordAlphaAdj 1) q 0 < globalL1Sensitivity U (CoordAlphaAdj 1) q := by
  intro U q
  have hne : (localL1SensitivitySet U (CoordAlphaAdj 1) q 0).Nonempty :=
    ⟨vecL1Dist (q 0) (q 0), 0, Or.inl rfl, coordAlphaAdj_refl zero_le_one 0, rfl⟩
  have hloc : localL1Sensitivity U (CoordAlphaAdj 1) q 0 ≤ 1 := by
    refine localL1Sensitivity_le_of_forall hne fun d' hd' ⟨i₀, hle, _⟩ ↦ ?_
    fin_cases i₀; simp only [Pi.zero_apply, zero_sub, abs_neg] at hle
    rw [vecL1Dist_def, Fintype.sum_unique]; rcases hd' with h | h | h <;> simp [q, h] at hle ⊢
  have hBdd : BddAbove (globalL1SensitivitySet U (CoordAlphaAdj 1) q) := by
    refine bddAbove_globalL1SensitivitySet_of_norm_le (B := 4) fun d hd i ↦ ?_
    fin_cases i; rcases hd with h | h | h <;> norm_num [q, h]
  let d₁ : Fin 1 → ℝ := fun _ ↦ 1
  let d₂ : Fin 1 → ℝ := fun _ ↦ 2
  have hadj₁₂ : CoordAlphaAdj 1 d₁ d₂ :=
    ⟨0, by norm_num [d₁, d₂], fun j hj ↦ False.elim (hj (Subsingleton.elim j 0))⟩
  have hdist₁₂ : vecL1Dist (q d₁) (q d₂) = 3 := by
    rw [vecL1Dist_def, Fintype.sum_unique]; norm_num [q, d₁, d₂]
  linarith [hdist₁₂ ▸ vecL1Dist_le_globalL1Sensitivity (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    hadj₁₂ hBdd]

/-! ### Relational Laplace mechanism and unequal-scale non-indistinguishability -/

section RelationalLaplace

/-- Relational scalar Laplace mechanism: if $|q(d) - q(d')| \le \Delta$ ($\Delta > 0$) whenever
$R(d, d')$, then $d \mapsto \mathrm{Laplace}(q(d), \Delta / \varepsilon)$ ($\varepsilon > 0$) is
relationally $(\varepsilon, 0)$-differentially private. -/
theorem isRelationDP_laplaceScalar {D : Type*} {R : D → D → Prop} {q : D → ℝ} {Δ ε : ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hq : ∀ d d' : D, R d d' → |q d - q d'| ≤ Δ) :
    IsRelationDP R (fun d ↦ TauCeti.Probability.laplaceMeasure (q d) (Δ / ε)) ε 0 := by
  rw [isRelationDP_iff]; intro d d' hR
  have hb : 0 < Δ / ε := div_pos hΔ hε
  have hle : |q d - q d'| / (Δ / ε) ≤ ε :=
    (div_le_iff₀ hb).mpr ((hq d d' hR).trans_eq (by field_simp [hε.ne']))
  exact (isApproxIndistinguishable_laplaceMeasure hb (q d) (q d')).mono hle le_rfl

/-- Relational product Laplace mechanism: if $\mathrm{vecL1Dist}(q(d), q(d')) \le \Delta$
($\Delta > 0$) whenever $R(d, d')$, then $d \mapsto \mathrm{laplacePiMeasure}(q(d), \Delta /
\varepsilon)$ ($\varepsilon > 0$) is relationally $(\varepsilon, 0)$-differentially private. -/
theorem isRelationDP_laplacePiMeasure {D ι : Type*} [Fintype ι] {R : D → D → Prop}
    {q : D → (ι → ℝ)} {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hq : ∀ d d' : D, R d d' → vecL1Dist (q d) (q d') ≤ Δ) :
    IsRelationDP R (fun d ↦ laplacePiMeasure (q d) (Δ / ε)) ε 0 := by
  rw [isRelationDP_iff]; intro d d' hR
  have hb : 0 < Δ / ε := div_pos hΔ hε
  have hle : (∑ i : ι, |q d i - q d' i|) / (Δ / ε) ≤ ε := by
    rw [← vecL1Dist_def, div_le_iff₀ hb]; exact (hq d d' hR).trans_eq (by field_simp [hε.ne'])
  exact (isApproxIndistinguishable_laplacePiMeasure hb (q d) (q d')).mono hle le_rfl

/-- Fixed-pair local-sensitivity Laplace calibration: if $d' \in U$, $R(d, d')$,
`localL1SensitivitySet U R q d` is bounded above, and `localL1Sensitivity U R q d ≤ δ` with
$\delta, \varepsilon > 0$, then product Laplace releases of scale $\delta / \varepsilon$ at $q(d)$
and $q(d')$ are $(\varepsilon, 0)$-indistinguishable. -/
theorem isApproxIndistinguishable_laplacePiMeasure_of_localL1Sensitivity_le
    {D ι : Type*} [Fintype ι] {U : Set D} {R : D → D → Prop} {q : D → (ι → ℝ)}
    {d d' : D} {δ ε : ℝ} (hd' : d' ∈ U) (hR : R d d')
    (hBdd : BddAbove (localL1SensitivitySet U R q d))
    (hloc : localL1Sensitivity U R q d ≤ δ) (hδ : 0 < δ) (hε : 0 < ε) :
    IsApproxIndistinguishable ε 0
      (laplacePiMeasure (q d) (δ / ε)) (laplacePiMeasure (q d') (δ / ε)) := by
  have hb : 0 < δ / ε := div_pos hδ hε
  have hle : (∑ i : ι, |q d i - q d' i|) / (δ / ε) ≤ ε := by
    rw [← vecL1Dist_def, div_le_iff₀ hb]
    exact ((vecL1Dist_le_localL1Sensitivity hd' hR hBdd).trans hloc).trans_eq
      (by field_simp [hε.ne'])
  exact (isApproxIndistinguishable_laplacePiMeasure hb (q d) (q d')).mono hle le_rfl

private lemma not_isApproxIndistinguishable_laplaceMeasure_of_gt_scale {b₁ b₂ : ℝ}
    (hb₂ : 0 < b₂) (hgt : b₂ < b₁) (μ₁ μ₂ ε : ℝ) :
    ¬ IsApproxIndistinguishable ε 0
      (TauCeti.Probability.laplaceMeasure μ₁ b₁)
      (TauCeti.Probability.laplaceMeasure μ₂ b₂) := by
  intro h
  have hb₁ : 0 < b₁ := hb₂.trans hgt
  set η : ℝ := b₂⁻¹ - b₁⁻¹
  have hη : 0 < η := sub_pos.mpr ((inv_lt_inv₀ hb₁ hb₂).mpr hgt)
  set c : ℝ := ε + μ₂ * b₂⁻¹ - μ₁ * b₁⁻¹
  set t : ℝ := max (max μ₁ μ₂) ((max c 0 + 1) / η)
  have hμ₁ : μ₁ ≤ t := (le_max_left μ₁ μ₂).trans (le_max_left _ _)
  have hμ₂ : μ₂ ≤ t := (le_max_right μ₁ μ₂).trans (le_max_left _ _)
  have htη : c + 1 ≤ t * η := by
    have hmul : max c 0 + 1 ≤ t * η := (div_le_iff₀ hη).mp (le_max_right _ _)
    linarith [le_max_left c 0]
  have hIoi := (h.approxIndistinguishableReal (measurableSet_Ioi (a := t))).1
  rw [TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb₁ hμ₁,
    TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb₂ hμ₂, add_zero,
    ← mul_div_assoc, ← Real.exp_add] at hIoi
  have hlin := Real.exp_le_exp.mp (show Real.exp (-(t - μ₁) / b₁) ≤
    Real.exp (ε + -(t - μ₂) / b₂) by linarith)
  rw [div_eq_mul_inv, div_eq_mul_inv] at hlin
  have halg : t * η - c = (t - μ₂) * b₂⁻¹ + -(t - μ₁) * b₁⁻¹ - ε := by dsimp [η, c]; ring
  linarith

/-- Scale rigidity of scalar Laplace laws: for any $\mu_1, \mu_2 \in \mathbb{R}$, positive scales
$b_1 \neq b_2$, and $\varepsilon \in \mathbb{R}$, $\mathrm{Laplace}(\mu_1, b_1)$ and
$\mathrm{Laplace}(\mu_2, b_2)$ are not $(\varepsilon, 0)$-indistinguishable. -/
theorem not_isApproxIndistinguishable_laplaceMeasure_of_ne_scale (μ₁ μ₂ : ℝ) {b₁ b₂ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hne : b₁ ≠ b₂) (ε : ℝ) :
    ¬ IsApproxIndistinguishable ε 0
      (TauCeti.Probability.laplaceMeasure μ₁ b₁)
      (TauCeti.Probability.laplaceMeasure μ₂ b₂) := by
  intro h; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_isApproxIndistinguishable_laplaceMeasure_of_gt_scale hb₁ hlt μ₂ μ₁ ε h.symm
  · exact not_isApproxIndistinguishable_laplaceMeasure_of_gt_scale hb₂ hgt μ₁ μ₂ ε h

/-- Scale rigidity of product Laplace laws: on any nonempty finite index type $\iota$, for any
$\mu_1, \mu_2 : \iota \to \mathbb{R}$, positive scales $b_1 \neq b_2$, and $\varepsilon \in
\mathbb{R}$, `laplacePiMeasure μ₁ b₁` and `laplacePiMeasure μ₂ b₂` are not
$(\varepsilon, 0)$-indistinguishable. -/
theorem not_isApproxIndistinguishable_laplacePiMeasure_of_ne_scale
    {ι : Type*} [Fintype ι] [Nonempty ι] (μ₁ μ₂ : ι → ℝ) {b₁ b₂ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hne : b₁ ≠ b₂) (ε : ℝ) :
    ¬ IsApproxIndistinguishable ε 0 (laplacePiMeasure μ₁ b₁) (laplacePiMeasure μ₂ b₂) := by
  intro h; obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmap : IsApproxIndistinguishable ε 0
      ((laplacePiMeasure μ₁ b₁).map (Function.eval i₀))
      ((laplacePiMeasure μ₂ b₂).map (Function.eval i₀)) := h.map (measurable_pi_apply i₀)
  rw [laplacePiMeasure_map_eval hb₁ μ₁ i₀, laplacePiMeasure_map_eval hb₂ μ₂ i₀] at hmap
  exact not_isApproxIndistinguishable_laplaceMeasure_of_ne_scale (μ₁ i₀) (μ₂ i₀) hb₁ hb₂ hne ε hmap

end RelationalLaplace

/-! ### Measure-theoretic adaptive sequential composition via Markov kernels -/

section AdaptiveComposition

section TwoStepCompProd

private lemma compProd_le_smul_of_isApproxIndistinguishable {Y₁ Y₂ : Type*}
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] {ε₁ ε₂ : ℝ}
    {P₁ Q₁ : Measure Y₁} {κ₁ κ₂ : Kernel Y₁ Y₂} [IsFiniteKernel κ₁] [IsFiniteKernel κ₂]
    (h₁ : IsApproxIndistinguishable ε₁ 0 P₁ Q₁)
    (hκ : ∀ y₁ : Y₁, IsApproxIndistinguishable ε₂ 0 (κ₁ y₁) (κ₂ y₁)) :
    P₁ ⊗ₘ κ₁ ≤ ENNReal.ofReal (Real.exp (ε₁ + ε₂)) • (Q₁ ⊗ₘ κ₂) := by
  have _ : IsFiniteMeasure P₁ := h₁.isFiniteMeasure_left
  have _ : IsFiniteMeasure Q₁ := h₁.isFiniteMeasure_right
  rw [Measure.le_iff]; intro E hE
  have hstep₁ : (P₁ ⊗ₘ κ₁) E ≤
      ENNReal.ofReal (Real.exp ε₂) * ∫⁻ y₁, κ₂ y₁ (Prod.mk y₁ ⁻¹' E) ∂P₁ := by
    rw [Measure.compProd_apply hE,
      ← lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hE)]
    exact lintegral_mono fun y₁ ↦ by
      simpa [smul_apply, smul_eq_mul] using (hκ y₁).le_smul (Prod.mk y₁ ⁻¹' E)
  have hstep₂ : ∫⁻ y₁, κ₂ y₁ (Prod.mk y₁ ⁻¹' E) ∂P₁ ≤
      ENNReal.ofReal (Real.exp ε₁) * (Q₁ ⊗ₘ κ₂) E :=
    (lintegral_mono' h₁.le_smul le_rfl).trans_eq
      (by rw [lintegral_smul_measure, smul_eq_mul, Measure.compProd_apply hE])
  calc
    (P₁ ⊗ₘ κ₁) E
        ≤ ENNReal.ofReal (Real.exp ε₂) * (ENNReal.ofReal (Real.exp ε₁) * (Q₁ ⊗ₘ κ₂) E) :=
      hstep₁.trans (mul_le_mul_of_nonneg_left hstep₂ (by positivity))
    _ = (ENNReal.ofReal (Real.exp ε₁) * ENNReal.ofReal (Real.exp ε₂)) * (Q₁ ⊗ₘ κ₂) E := by ring
    _ = (ENNReal.ofReal (Real.exp (ε₁ + ε₂)) • (Q₁ ⊗ₘ κ₂)) E := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg ε₁), ← Real.exp_add, smul_apply, smul_eq_mul]

/-- Two-step adaptive composition of pure $(\varepsilon_1, 0)$ and $(\varepsilon_2, 0)$
measure-theoretic indistinguishability under composition-products (`Measure.compProd`). -/
theorem IsApproxIndistinguishable.compProd {Y₁ Y₂ : Type*}
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] {ε₁ ε₂ : ℝ}
    {P₁ Q₁ : Measure Y₁} {κ₁ κ₂ : Kernel Y₁ Y₂} [IsFiniteKernel κ₁] [IsFiniteKernel κ₂]
    (h₁ : IsApproxIndistinguishable ε₁ 0 P₁ Q₁)
    (hκ : ∀ y₁ : Y₁, IsApproxIndistinguishable ε₂ 0 (κ₁ y₁) (κ₂ y₁)) :
    IsApproxIndistinguishable (ε₁ + ε₂) 0 (P₁ ⊗ₘ κ₁) (Q₁ ⊗ₘ κ₂) := by
  have _ : IsFiniteMeasure P₁ := h₁.isFiniteMeasure_left
  have _ : IsFiniteMeasure Q₁ := h₁.isFiniteMeasure_right
  have h12 := compProd_le_smul_of_isApproxIndistinguishable h₁ hκ
  have h21 := compProd_le_smul_of_isApproxIndistinguishable h₁.symm fun y₁ ↦ (hκ y₁).symm
  rw [isApproxIndistinguishable_iff_forall]; intro E hE
  have hleft := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (Q₁ ⊗ₘ κ₂) E)) (h12 E)
  have hright := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (P₁ ⊗ₘ κ₁) E)) (h21 E)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), ← measureReal_def]
    at hleft hright
  exact (approxIndistinguishableReal_iff _ _ _ _).mpr ⟨by simpa using hleft, by simpa using hright⟩

/-- Two-step relational differential privacy under adaptive composition-products. -/
theorem IsRelationDP.compProd {D Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {R : D → D → Prop} {M₁ : D → Measure Y₁} {κ : D → Kernel Y₁ Y₂}
    [∀ d, IsFiniteKernel (κ d)] {ε₁ ε₂ : ℝ}
    (hM₁ : IsRelationDP R M₁ ε₁ 0) (hκ : ∀ y₁ : Y₁, IsRelationDP R (fun d ↦ κ d y₁) ε₂ 0) :
    IsRelationDP R (fun d ↦ M₁ d ⊗ₘ κ d) (ε₁ + ε₂) 0 := by
  rw [isRelationDP_iff]; exact fun _ _ hR ↦ (hM₁.apply hR).compProd fun y₁ ↦ (hκ y₁).apply hR

end TwoStepCompProd

section TranscriptMeasure
variable {D Y : Type*} [MeasurableSpace Y]

/-- $T$-step adaptive transcript distribution on $\mathrm{Fin}\,T \to Y$ generated recursively via
composition-products and `Fin.snoc`. -/
noncomputable def adaptiveTranscriptMeasure :
    (T : ℕ) → (∀ t : ℕ, D → Kernel (Fin t → Y) Y) → D → Measure (Fin T → Y)
  | 0, _, _ => Measure.dirac Fin.elim0
  | T + 1, step, d =>
      ((adaptiveTranscriptMeasure T step d) ⊗ₘ (step T d)).map
        (fun p : (Fin T → Y) × Y ↦ (Fin.snoc p.1 p.2 : Fin (T + 1) → Y))

@[simp] lemma adaptiveTranscriptMeasure_zero (step : ∀ t : ℕ, D → Kernel (Fin t → Y) Y) (d : D) :
    adaptiveTranscriptMeasure 0 step d = Measure.dirac Fin.elim0 := rfl

@[simp] lemma adaptiveTranscriptMeasure_succ (T : ℕ) (step : ∀ t : ℕ, D → Kernel (Fin t → Y) Y)
    (d : D) :
    adaptiveTranscriptMeasure (T + 1) step d =
      ((adaptiveTranscriptMeasure T step d) ⊗ₘ (step T d)).map
        (fun p : (Fin T → Y) × Y ↦ (Fin.snoc p.1 p.2 : Fin (T + 1) → Y)) := rfl

/-- Uncurried `Fin.snoc` is measurable from $(\mathrm{Fin}\,T \to Y) \times Y$ to
$\mathrm{Fin}\,(T + 1) \to Y$. -/
theorem measurable_snoc_uncurry (T : ℕ) :
    Measurable (fun p : (Fin T → Y) × Y ↦ (Fin.snoc p.1 p.2 : Fin (T + 1) → Y)) := by
  rw [measurable_pi_iff]; refine Fin.lastCases ?_ fun i ↦ ?_
  · simpa using measurable_snd
  · simpa [Function.comp_def] using (measurable_pi_apply i).comp measurable_fst

/-- `adaptiveTranscriptMeasure T step d` depends only on `step t d` for $0 \le t < T$. -/
lemma adaptiveTranscriptMeasure_congr {T : ℕ}
    {step₁ step₂ : ∀ t : ℕ, D → Kernel (Fin t → Y) Y} {d : D}
    (h : ∀ t < T, step₁ t d = step₂ t d) :
    adaptiveTranscriptMeasure T step₁ d = adaptiveTranscriptMeasure T step₂ d := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [adaptiveTranscriptMeasure_succ, adaptiveTranscriptMeasure_succ,
      ih fun t ht ↦ h t (Nat.lt_succ_of_lt ht), h T (Nat.lt_succ_self T)]

/-- If `step t d` is a Markov kernel for all $0 \le t < T$, then
`adaptiveTranscriptMeasure T step d` is a probability measure. -/
theorem isProbabilityMeasure_adaptiveTranscriptMeasure_of_lt {T : ℕ}
    {step : ∀ t : ℕ, D → Kernel (Fin t → Y) Y} {d : D}
    (hMarkov : ∀ t < T, IsMarkovKernel (step t d)) :
    IsProbabilityMeasure (adaptiveTranscriptMeasure T step d) := by
  induction T with
  | zero => rw [adaptiveTranscriptMeasure_zero]; infer_instance
  | succ T ih =>
    have _ : IsProbabilityMeasure (adaptiveTranscriptMeasure T step d) :=
      ih fun t ht ↦ hMarkov t (Nat.lt_succ_of_lt ht)
    have _ : IsMarkovKernel (step T d) := hMarkov T (Nat.lt_succ_self T)
    rw [adaptiveTranscriptMeasure_succ]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_snoc_uncurry T).aemeasurable).mpr
      inferInstance

/-- When every `step t d` is a Markov kernel, `adaptiveTranscriptMeasure T step d` is a probability
measure. -/
instance isProbabilityMeasure_adaptiveTranscriptMeasure (T : ℕ)
    (step : ∀ t : ℕ, D → Kernel (Fin t → Y) Y) (d : D) [hM : ∀ t, IsMarkovKernel (step t d)] :
    IsProbabilityMeasure (adaptiveTranscriptMeasure T step d) :=
  isProbabilityMeasure_adaptiveTranscriptMeasure_of_lt fun t _ ↦ hM t

/-- $T$-step adaptive composition for `IsApproxIndistinguishable`. -/
theorem isApproxIndistinguishable_adaptiveTranscriptMeasure (T : ℕ)
    {step : ∀ t : ℕ, D → Kernel (Fin t → Y) Y} {ε : ℕ → ℝ} {d d' : D}
    (hMd : ∀ t < T, IsMarkovKernel (step t d)) (hMd' : ∀ t < T, IsMarkovKernel (step t d'))
    (hstep : ∀ t < T, ∀ hist : Fin t → Y,
      IsApproxIndistinguishable (ε t) 0 (step t d hist) (step t d' hist)) :
    IsApproxIndistinguishable (∑ t ∈ Finset.range T, ε t) 0
      (adaptiveTranscriptMeasure T step d) (adaptiveTranscriptMeasure T step d') := by
  induction T with
  | zero => simp [adaptiveTranscriptMeasure_zero]
  | succ T ih =>
    have _ : IsMarkovKernel (step T d) := hMd T (Nat.lt_succ_self T)
    have _ : IsMarkovKernel (step T d') := hMd' T (Nat.lt_succ_self T)
    have hprev := ih (fun t ht ↦ hMd t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hMd' t (Nat.lt_succ_of_lt ht)) (fun t ht ↦ hstep t (Nat.lt_succ_of_lt ht))
    rw [Finset.sum_range_succ, adaptiveTranscriptMeasure_succ, adaptiveTranscriptMeasure_succ]
    exact (hprev.compProd (hstep T (Nat.lt_succ_self T))).map (measurable_snoc_uncurry T)

/-- $T$-step adaptive sequential composition for `IsRelationDP`. -/
theorem isRelationDP_adaptiveTranscriptMeasure {R : D → D → Prop} (T : ℕ)
    {step : ∀ t : ℕ, D → Kernel (Fin t → Y) Y} {ε : ℕ → ℝ}
    (hMarkov : ∀ t < T, ∀ d : D, IsMarkovKernel (step t d))
    (hDP : ∀ t < T, ∀ hist : Fin t → Y, IsRelationDP R (fun d ↦ step t d hist) (ε t) 0) :
    IsRelationDP R (adaptiveTranscriptMeasure T step) (∑ t ∈ Finset.range T, ε t) 0 :=
  fun d d' hR ↦ isApproxIndistinguishable_adaptiveTranscriptMeasure T
    (fun t ht ↦ hMarkov t ht d) (fun t ht ↦ hMarkov t ht d')
    (fun t ht hist ↦ (hDP t ht hist).apply hR)

/-- Uniform $T$-step budget splitting: for $T > 0$, per-round $(\varepsilon / T, 0)$-DP yields
$(\varepsilon, 0)$-DP of the $T$-step adaptive transcript. -/
theorem isRelationDP_adaptiveTranscriptMeasure_uniform {R : D → D → Prop} {T : ℕ}
    {step : ∀ t : ℕ, D → Kernel (Fin t → Y) Y} {ε : ℝ} (hT : 0 < T)
    (hMarkov : ∀ t < T, ∀ d : D, IsMarkovKernel (step t d))
    (hDP : ∀ t < T, ∀ hist : Fin t → Y, IsRelationDP R (fun d ↦ step t d hist) (ε / (T : ℝ)) 0) :
    IsRelationDP R (adaptiveTranscriptMeasure T step) ε 0 := by
  have hsum : (∑ _ ∈ Finset.range T, ε / (T : ℝ)) = ε := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_pos.mpr hT).ne']
  exact hsum ▸ isRelationDP_adaptiveTranscriptMeasure T hMarkov hDP

end TranscriptMeasure

/-! ### Adaptive vector Laplace kernel, transcript mechanism, and two-round tightness -/

section AdaptiveLaplace

/-- Ergonomic kernel adding centered product Laplace noise of scale $b$ to a measurable $q$. -/
noncomputable def adaptiveLaplaceKernel {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (q : α → (ι → ℝ)) (hq : Measurable q) (b : ℝ) : Kernel α (ι → ℝ) :=
  Kernel.mapOfMeasurable
    (Kernel.id ×ₖ Kernel.const α (laplacePiMeasure (0 : ι → ℝ) b)) (fun p ↦ p.2 + q p.1)
    (measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp measurable_snd).add
      (((measurable_pi_apply i).comp hq).comp measurable_fst))

lemma adaptiveLaplaceKernel_def {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (q : α → (ι → ℝ)) (hq : Measurable q) (b : ℝ) :
    adaptiveLaplaceKernel q hq b =
      (Kernel.id ×ₖ Kernel.const α (laplacePiMeasure (0 : ι → ℝ) b)).map (fun p ↦ p.2 + q p.1) := by
  simp [adaptiveLaplaceKernel]

/-- Pointwise evaluation: $\mathcal{L}_{q, b}(a) = \mathrm{laplacePiMeasure}(q(a), b)$. -/
@[simp] lemma adaptiveLaplaceKernel_apply {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (q : α → (ι → ℝ)) (hq : Measurable q) (b : ℝ) (a : α) :
    adaptiveLaplaceKernel q hq b a = laplacePiMeasure (q a) b := by
  have hm : Measurable (fun p : α × (ι → ℝ) ↦ p.2 + q p.1) := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_snd).add
      (((measurable_pi_apply i).comp hq).comp measurable_fst)
  rw [adaptiveLaplaceKernel_def, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
  change (laplacePiMeasure (0 : ι → ℝ) b).map (· + q a) = laplacePiMeasure (q a) b
  rw [laplacePiMeasure_map_add_const, zero_add]

/-- For positive scale $b > 0$, `adaptiveLaplaceKernel q hq b` is a Markov kernel. -/
theorem isMarkovKernel_adaptiveLaplaceKernel {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (q : α → (ι → ℝ)) (hq : Measurable q) {b : ℝ} (hb : 0 < b) :
    IsMarkovKernel (adaptiveLaplaceKernel q hq b) :=
  ⟨fun a ↦ adaptiveLaplaceKernel_apply q hq b a ▸ isProbabilityMeasure_laplacePiMeasure hb (q a)⟩

/-- $T$-step adaptive Laplace transcript for measurable $q_t(d)$ ($t < T$) and scales $b_t$. -/
noncomputable def adaptiveLaplaceTranscript {D ι : Type*} [Fintype ι] (T : ℕ)
    (q : ∀ t : ℕ, D → (Fin t → (ι → ℝ)) → (ι → ℝ))
    (hq : ∀ t < T, ∀ d : D, Measurable (q t d)) (b : ℕ → ℝ) (d : D) :
    Measure (Fin T → (ι → ℝ)) :=
  adaptiveTranscriptMeasure T
    (fun t d' ↦ if ht : t < T then adaptiveLaplaceKernel (q t d') (hq t ht d') (b t) else 0) d

lemma adaptiveLaplaceTranscript_def {D ι : Type*} [Fintype ι] (T : ℕ)
    (q : ∀ t : ℕ, D → (Fin t → (ι → ℝ)) → (ι → ℝ))
    (hq : ∀ t < T, ∀ d : D, Measurable (q t d)) (b : ℕ → ℝ) (d : D) :
    adaptiveLaplaceTranscript T q hq b d = adaptiveTranscriptMeasure T
      (fun t d' ↦ if ht : t < T then adaptiveLaplaceKernel (q t d') (hq t ht d') (b t) else 0) d :=
  rfl

@[simp] lemma adaptiveLaplaceTranscript_eq_adaptiveTranscriptMeasure {D ι : Type*} [Fintype ι]
    (T : ℕ) (q : ∀ t : ℕ, D → (Fin t → (ι → ℝ)) → (ι → ℝ))
    (hq : ∀ t : ℕ, ∀ d : D, Measurable (q t d)) (b : ℕ → ℝ) :
    adaptiveLaplaceTranscript T q (fun t _ d' ↦ hq t d') b =
      adaptiveTranscriptMeasure T (fun t d' ↦ adaptiveLaplaceKernel (q t d') (hq t d') (b t)) :=
  funext fun _ ↦ adaptiveTranscriptMeasure_congr fun _ ht ↦ by simp [ht]

/-- $T$-step adaptive vector Laplace mechanism: if $T, \varepsilon > 0$ and each measurable query
$q_t(d)$ ($t < T$) has $\ell_1$-sensitivity $\le \Delta_t$ ($\Delta_t > 0$) under $R$, then scales
$T \Delta_t / \varepsilon$ achieve relational $(\varepsilon, 0)$-DP. -/
theorem isRelationDP_adaptiveLaplaceTranscript {D ι : Type*} [Fintype ι] {R : D → D → Prop}
    {T : ℕ} {ε : ℝ} {q : ∀ t : ℕ, D → (Fin t → (ι → ℝ)) → (ι → ℝ)} {Δ : ℕ → ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hq : ∀ t < T, ∀ d : D, Measurable (q t d)) (hΔ : ∀ t < T, 0 < Δ t)
    (hsens : ∀ t < T, ∀ (hist : Fin t → (ι → ℝ)) (d d' : D), R d d' →
      vecL1Dist (q t d hist) (q t d' hist) ≤ Δ t) :
    IsRelationDP R (adaptiveLaplaceTranscript T q hq (fun t ↦ (T : ℝ) * Δ t / ε)) ε 0 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  refine isRelationDP_adaptiveTranscriptMeasure_uniform hT (fun t ht d ↦ ?_) (fun t ht hist ↦ ?_)
  · simp only [ht, ↓reduceDIte]
    exact isMarkovKernel_adaptiveLaplaceKernel _ _ (div_pos (mul_pos hT_pos (hΔ t ht)) hε)
  · have hscale : (T : ℝ) * Δ t / ε = Δ t / (ε / (T : ℝ)) := by field_simp [hT_pos.ne', hε.ne']
    have hfn : (fun d ↦
        (if ht' : t < T then
          adaptiveLaplaceKernel (q t d) (hq t ht' d) ((T : ℝ) * Δ t / ε) else 0) hist) =
        (fun d ↦ laplacePiMeasure (q t d hist) (Δ t / (ε / (T : ℝ)))) := by
      ext d : 1; simp only [ht, ↓reduceDIte, adaptiveLaplaceKernel_apply, hscale]
    rw [hfn]; exact isRelationDP_laplacePiMeasure (hΔ t ht) (div_pos hε hT_pos) (hsens t ht hist)

/-- Direct `adaptiveTranscriptMeasure` specialization when $q_t(d)$ is measurable for all $t$. -/
theorem isRelationDP_adaptiveTranscriptMeasure_adaptiveLaplaceKernel
    {D ι : Type*} [Fintype ι] {R : D → D → Prop} {T : ℕ} {ε : ℝ}
    {q : ∀ t : ℕ, D → (Fin t → (ι → ℝ)) → (ι → ℝ)} {Δ : ℕ → ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hq : ∀ t : ℕ, ∀ d : D, Measurable (q t d)) (hΔ : ∀ t < T, 0 < Δ t)
    (hsens : ∀ t < T, ∀ (hist : Fin t → (ι → ℝ)) (d d' : D), R d d' →
      vecL1Dist (q t d hist) (q t d' hist) ≤ Δ t) :
    IsRelationDP R
      (adaptiveTranscriptMeasure T
        (fun t d ↦ adaptiveLaplaceKernel (q t d) (hq t d) ((T : ℝ) * Δ t / ε))) ε 0 := by
  simpa using isRelationDP_adaptiveLaplaceTranscript hT hε (fun t _ d ↦ hq t d) hΔ hsens

/-! ### Concrete genuinely adaptive two-step Laplace benchmarks -/

/-- Genuinely adaptive two-step query family on `Fin 2 → ℝ`: round $0$ queries $x_0$, and round $1$
queries $x_0$ if round $0$'s release is nonnegative and $x_1$ otherwise. -/
noncomputable def twoStepAdaptiveQuery :
    ∀ t : ℕ, (Fin 2 → ℝ) → (Fin t → (Fin 1 → ℝ)) → (Fin 1 → ℝ)
  | 0, x, _ => fun _ ↦ x 0
  | 1, x, h => if 0 ≤ h 0 0 then fun _ ↦ x 0 else fun _ ↦ x 1
  | _ + 2, _, _ => 0

lemma measurable_twoStepAdaptiveQuery (t : ℕ) (x : Fin 2 → ℝ) :
    Measurable (twoStepAdaptiveQuery t x) := by
  match t with
  | 0 | _ + 2 => exact measurable_const
  | 1 =>
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop))
      measurable_const measurable_const

private lemma vecL1Dist_twoStepAdaptiveQuery_le {t : ℕ} (ht : t < 2) (h : Fin t → (Fin 1 → ℝ))
    {x x' : Fin 2 → ℝ} (hadj : CoordAlphaAdj 1 x x') :
    vecL1Dist (twoStepAdaptiveQuery t x h) (twoStepAdaptiveQuery t x' h) ≤ 1 := by
  have hcoord : ∀ j : Fin 2, |x j - x' j| ≤ 1 := fun j ↦
    (abs_sub_le_vecL1Dist x x' j).trans hadj.l1BallAdj
  match t, ht with
  | 0, _ => rw [vecL1Dist_def, Fintype.sum_unique]; exact hcoord 0
  | 1, _ =>
    rw [vecL1Dist_def, Fintype.sum_unique]; dsimp [twoStepAdaptiveQuery]
    split_ifs <;> [exact hcoord 0; exact hcoord 1]

/-- Positive benchmark: two-step adaptive Laplace with scale $1 / \varepsilon$ ($\varepsilon > 0$)
is relationally $(2\varepsilon, 0)$-DP under `CoordAlphaAdj 1`. -/
theorem isRelationDP_twoStepAdaptiveLaplace_two_mul {ε : ℝ} (hε : 0 < ε) :
    IsRelationDP (CoordAlphaAdj 1)
      (adaptiveTranscriptMeasure 2 (fun t x ↦
        adaptiveLaplaceKernel (twoStepAdaptiveQuery t x)
          (measurable_twoStepAdaptiveQuery t x) (1 / ε))) (2 * ε) 0 := by
  have hsum : (∑ _ ∈ Finset.range 2, ε) = 2 * ε := by simp [two_mul]
  rw [← hsum]; refine isRelationDP_adaptiveTranscriptMeasure 2
    (fun _ _ _ ↦ isMarkovKernel_adaptiveLaplaceKernel _ _ (one_div_pos.mpr hε)) (fun t ht hist ↦ ?_)
  have hfn : (fun x : Fin 2 → ℝ ↦
      adaptiveLaplaceKernel (twoStepAdaptiveQuery t x)
        (measurable_twoStepAdaptiveQuery t x) (1 / ε) hist) =
      (fun x ↦ laplacePiMeasure (twoStepAdaptiveQuery t x hist) (1 / ε)) :=
    funext fun _ ↦ adaptiveLaplaceKernel_apply _ _ _ _
  rw [hfn]; exact isRelationDP_laplacePiMeasure zero_lt_one hε
    fun _ _ hadj ↦ vecL1Dist_twoStepAdaptiveQuery_le ht hist hadj

/-- Positive budget-allocated benchmark: with scale $2 / \varepsilon$ ($\varepsilon > 0$) at each
round, the two-step adaptive Laplace mechanism achieves relational $(\varepsilon, 0)$-DP under
`CoordAlphaAdj 1`. -/
theorem isRelationDP_twoStepAdaptiveLaplace_budget {ε : ℝ} (hε : 0 < ε) :
    IsRelationDP (CoordAlphaAdj 1)
      (adaptiveTranscriptMeasure 2 (fun t x ↦
        adaptiveLaplaceKernel (twoStepAdaptiveQuery t x)
          (measurable_twoStepAdaptiveQuery t x) (2 / ε))) ε 0 := by
  simpa using isRelationDP_adaptiveTranscriptMeasure_adaptiveLaplaceKernel
    (T := 2) (by decide) hε measurable_twoStepAdaptiveQuery (Δ := fun _ ↦ 1) (fun _ _ ↦ zero_lt_one)
    (fun _ ht hist _ _ hadj ↦ vecL1Dist_twoStepAdaptiveQuery_le ht hist hadj)

/-- Tightness benchmark: for $\varepsilon > 0$ and any $\varepsilon' < 2\varepsilon$, the two-step
adaptive Laplace mechanism with per-round scale $1 / \varepsilon$ fails relational
$(\varepsilon', 0)$-differential privacy under `CoordAlphaAdj 1`. -/
theorem not_isRelationDP_twoStepAdaptiveLaplace_of_lt {ε ε' : ℝ} (hε : 0 < ε)
    (hε' : ε' < 2 * ε) :
    ¬ IsRelationDP (CoordAlphaAdj 1)
      (adaptiveTranscriptMeasure 2 (fun t x ↦
        adaptiveLaplaceKernel (twoStepAdaptiveQuery t x)
          (measurable_twoStepAdaptiveQuery t x) (1 / ε))) ε' 0 := by
  intro hDP
  have hb : 0 < 1 / ε := one_div_pos.mpr hε
  let step : ∀ t : ℕ, (Fin 2 → ℝ) → Kernel (Fin t → (Fin 1 → ℝ)) (Fin 1 → ℝ) := fun t x ↦
    adaptiveLaplaceKernel (twoStepAdaptiveQuery t x) (measurable_twoStepAdaptiveQuery t x) (1 / ε)
  have _ : ∀ t x, IsMarkovKernel (step t x) := fun _ _ ↦ isMarkovKernel_adaptiveLaplaceKernel _ _ hb
  let S₂ : Set (Fin 1 → ℝ) := (Function.eval (0 : Fin 1)) ⁻¹' Set.Ioi 1
  have hS₂ : MeasurableSet S₂ := (measurable_pi_apply (0 : Fin 1)) measurableSet_Ioi
  let S₁ : Set (Fin 1 → (Fin 1 → ℝ)) := (fun h₀ ↦ h₀ 0 0) ⁻¹' Set.Ioi 1
  have hS₁ : MeasurableSet S₁ := measurableSet_Ioi.preimage (by fun_prop)
  let E : Set (Fin 2 → (Fin 1 → ℝ)) := {h | 1 < h 0 0 ∧ 1 < h 1 0}
  have hEm : MeasurableSet E :=
    (measurableSet_Ioi.preimage (f := fun h : Fin 2 → (Fin 1 → ℝ) ↦ h 0 0) (by fun_prop)).inter
      (measurableSet_Ioi.preimage (f := fun h : Fin 2 → (Fin 1 → ℝ) ↦ h 1 0) (by fun_prop))
  have hpre₁ : (fun p : (Fin 1 → (Fin 1 → ℝ)) × (Fin 1 → ℝ) ↦
      (Fin.snoc p.1 p.2 : Fin 2 → (Fin 1 → ℝ))) ⁻¹' E = S₁ ×ˢ S₂ := by
    ext ⟨h₀, v⟩; simp [E, S₁, S₂, Fin.snoc]
  have hpre₀ : (fun p : (Fin 0 → (Fin 1 → ℝ)) × (Fin 1 → ℝ) ↦
      (Fin.snoc p.1 p.2 : Fin 1 → (Fin 1 → ℝ))) ⁻¹' S₁ = Set.univ ×ˢ S₂ := by
    ext ⟨h₀, v⟩; simp [S₁, S₂, Fin.snoc]
  have heval : ∀ x : Fin 2 → ℝ, (adaptiveTranscriptMeasure 2 step x).real E =
      ((TauCeti.Probability.laplaceMeasure (x 0) (1 / ε)).real (Set.Ioi 1)) ^ 2 := fun x ↦ by
    have hc : laplacePiMeasure (fun _ : Fin 1 ↦ x 0) (1 / ε) S₂ =
        TauCeti.Probability.laplaceMeasure (x 0) (1 / ε) (Set.Ioi 1) := by
      rw [← Measure.map_apply (measurable_pi_apply (0 : Fin 1)) measurableSet_Ioi,
        laplacePiMeasure_map_eval hb (fun _ : Fin 1 ↦ x 0) 0]
    have hstep1 : adaptiveTranscriptMeasure 1 step x S₁ =
        TauCeti.Probability.laplaceMeasure (x 0) (1 / ε) (Set.Ioi 1) := by
      rw [adaptiveTranscriptMeasure_succ, Measure.map_apply (measurable_snoc_uncurry 0) hS₁,
        hpre₀, Measure.compProd_apply_prod MeasurableSet.univ hS₂, adaptiveTranscriptMeasure_zero,
        Measure.restrict_univ, lintegral_dirac]
      simpa [step, adaptiveLaplaceKernel_apply, twoStepAdaptiveQuery] using hc
    have hstep2 : adaptiveTranscriptMeasure 2 step x E =
        (TauCeti.Probability.laplaceMeasure (x 0) (1 / ε) (Set.Ioi 1)) *
          (TauCeti.Probability.laplaceMeasure (x 0) (1 / ε) (Set.Ioi 1)) := by
      rw [adaptiveTranscriptMeasure_succ, Measure.map_apply (measurable_snoc_uncurry 1) hEm,
        hpre₁, Measure.compProd_apply_prod hS₁ hS₂]
      have hcongr : ∀ h₀ ∈ S₁,
          step 1 x h₀ S₂ = TauCeti.Probability.laplaceMeasure (x 0) (1 / ε) (Set.Ioi 1) :=
        fun h₀ hh₀ ↦ by
          simpa [step, adaptiveLaplaceKernel_apply, twoStepAdaptiveQuery,
            le_of_lt (lt_trans zero_lt_one hh₀)] using hc
      rw [setLIntegral_congr_fun hS₁ hcongr, setLIntegral_const, hstep1]
    rw [measureReal_def, hstep2, ENNReal.toReal_mul, ← measureReal_def, sq]
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hInd := ((hDP.apply (d := x) (d' := 0)
    ⟨0, by simp [x], fun j hj ↦ by simp [x, hj]⟩).approxIndistinguishableReal hEm).1
  have hx0 : (TauCeti.Probability.laplaceMeasure (x 0) (1 / ε)).real (Set.Ioi 1) = 1 / 2 := by
    change (TauCeti.Probability.laplaceMeasure (1 : ℝ) (1 / ε)).real (Set.Ioi 1) = 1 / 2
    rw [TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb le_rfl]; simp
  have hx'0 : (TauCeti.Probability.laplaceMeasure ((0 : Fin 2 → ℝ) 0) (1 / ε)).real (Set.Ioi 1) =
      Real.exp (-ε) / 2 := by
    change (TauCeti.Probability.laplaceMeasure (0 : ℝ) (1 / ε)).real (Set.Ioi 1) = Real.exp (-ε) / 2
    rw [TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb zero_le_one]; simp
  rw [heval x, heval 0, add_zero, hx0, hx'0] at hInd
  have hprod : Real.exp ε' * ((Real.exp (-ε) / 2) ^ 2) = Real.exp (ε' - 2 * ε) / 4 := by
    calc
      Real.exp ε' * ((Real.exp (-ε) / 2) ^ 2)
          = (Real.exp ε' * (Real.exp (-ε) * Real.exp (-ε))) / 4 := by ring
      _ = Real.exp (ε' - 2 * ε) / 4 := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  linarith [Real.exp_le_exp.mp (show Real.exp 0 ≤ Real.exp (ε' - 2 * ε) by
    rw [Real.exp_zero]; linarith)]

/-- Sharpness corollary: for $\varepsilon > 0$, the $(2\varepsilon, 0)$-private two-step adaptive
Laplace mechanism fails $(\varepsilon / 2, 0)$-differential privacy under `CoordAlphaAdj 1`. -/
lemma not_isRelationDP_twoStepAdaptiveLaplace_half {ε : ℝ} (hε : 0 < ε) :
    ¬ IsRelationDP (CoordAlphaAdj 1)
      (adaptiveTranscriptMeasure 2 (fun t x ↦
        adaptiveLaplaceKernel (twoStepAdaptiveQuery t x)
          (measurable_twoStepAdaptiveQuery t x) (1 / ε))) (ε / 2) 0 :=
  not_isRelationDP_twoStepAdaptiveLaplace_of_lt hε (by linarith)

end AdaptiveLaplace
end AdaptiveComposition
end InformationTheory
