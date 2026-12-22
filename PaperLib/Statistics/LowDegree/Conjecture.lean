module

public import PaperLib.Statistics.LowDegree.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.KarpReduction.Basic

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Hopkins's Low-Degree Conjecture and Edge-Resampling Noise

This module develops the complexity-theoretic and noise-operator layer of the low-degree
polynomial method on finite random graphs (`SimpleGraph (Fin n)`):

1. **Polynomial-time strong detectors and low-degree hardness**:
   `SimpleGraph.HasDetPolyTimeStrongDetector` (deterministic polynomial-time graph languages via
   `Computability.InP SimpleGraph.encodeFinGraph`), `SimpleGraph.seedRejectProb`, and
   `SimpleGraph.HasPolyTimeStrongDetector` (randomized polynomial-time distinguishers with
   polynomially bounded random-seed length via `Computability.ComputableInPolyTime`), together
   with `SimpleGraph.IsLowDegreeHard`, `HasDetPolyTimeStrongDetector.hasPolyTimeStrongDetector`, and
   the self-testing impossibility theorem `not_hasPolyTimeStrongDetector_self`.
2. **Vertex-permutation invariance and $\delta$-edge resampling noise**:
   `SimpleGraph.IsVertexPermInvariant`, `SimpleGraph.edgeResampleProb`, and the $\delta$-edge
   resampling Markov kernel `SimpleGraph.edgeResampleMeasure`, together with exact action on
   inhomogeneous random graph measures (`edgeResampleMeasure_inhomogeneousRandomMeasure`,
   preserving `binomialRandomMeasure`), the Bonami–Beckner character eigenvalue identity
   $\mathbb{E}_{T_\delta(\nu)}[\chi_S] = (1 - \delta)^{|S|} \mathbb{E}_\nu[\chi_S]$
   (`integral_graphChar_edgeResampleMeasure`), norm contraction
   `probNorm_lowDegreeLikelihoodRatio_edgeResample_le`, and stability
   `IsLowDegreeHard.edgeResample`.
3. **Hopkins's Low-Degree Conjecture (`SimpleGraph.HopkinsLowDegreeConjecture`)**:
   the canonical open conjecture (`Hopkins 2018, Conjecture 2.2.4`) formalized under standard Lean
   axioms as a `Prop` predicate on $(\mu_n, T_\delta(\nu_n))$, paired with the stationary base case
   `hopkinsLowDegreeConjecture_binomialRandomMeasure` and conditional/eventual bridges.

## Main declarations

- `SimpleGraph.HasDetPolyTimeStrongDetector`, `SimpleGraph.seedRejectProb`,
  `SimpleGraph.HasPolyTimeStrongDetector`, `SimpleGraph.IsLowDegreeHard`,
  `SimpleGraph.HasDetPolyTimeStrongDetector.hasPolyTimeStrongDetector`,
  `SimpleGraph.not_hasPolyTimeStrongDetector_self`, `SimpleGraph.IsLowDegreeHard.mono`.
- `SimpleGraph.IsVertexPermInvariant`, `SimpleGraph.isVertexPermInvariant_binomialRandomMeasure`,
  `SimpleGraph.isVertexPermInvariant_uniformOn`, `SimpleGraph.edgeResampleProb`,
  `SimpleGraph.edgeResampleMeasure`, `SimpleGraph.edgeResampleMeasure_inhomogeneousRandomMeasure`,
  `SimpleGraph.edgeResampleMeasure_binomialRandomMeasure`,
  `SimpleGraph.isVertexPermInvariant_edgeResample`,
  `SimpleGraph.integral_graphChar_inhomogeneousRandomMeasure`,
  `SimpleGraph.integral_graphChar_edgeResampleMeasure`,
  `SimpleGraph.probNormSq_lowDegreeLikelihoodRatio_edgeResample_le`,
  `SimpleGraph.probNorm_lowDegreeLikelihoodRatio_edgeResample_le`,
  `SimpleGraph.IsLowDegreeHard.edgeResample`.
- `SimpleGraph.HopkinsLowDegreeConjecture`,
  `SimpleGraph.HopkinsLowDegreeConjecture.not_hasDetPolyTimeStrongDetector`,
  `SimpleGraph.HopkinsLowDegreeConjecture.of_eventually`,
  `SimpleGraph.hopkinsLowDegreeConjecture_binomialRandomMeasure`.

## References

* Asaf Rotenberg, Wasim Huleihel, Ofer Shayevitz, *Planted Bipartite Graph Detection*,
  arXiv:2302.03658 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset BigOperators

namespace SimpleGraph

open Computability MeasureTheory ProbabilityTheory

private lemma measure_eq_sum_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) {A : Set α} (hA : A.Finite) :
    μ A = ∑ x ∈ hA.toFinset, μ {x} := by
  symm
  rw [sum_measure_singleton, hA.coe_toFinset]

private lemma measure_finsetSum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih => simp [ih]

/-! ### 1. Polynomial-Time Detectors and Low-Degree Hardness -/

section Detectors

/-- Deterministic polynomial-time strong detection between graph measure sequences `μ` (null) and
`ν` (alternative): there exists a graph language `L ∈ P` (under `SimpleGraph.encodeFinGraph`) whose
$\mathrm{Type\ I} + \mathrm{Type\ II}$ risk tends to `0`. -/
def HasDetPolyTimeStrongDetector (μ ν : ∀ n : ℕ, Measure (SimpleGraph (Fin n))) : Prop :=
  ∃ L : Set FinGraph, InP encodeFinGraph L ∧
    Filter.Tendsto
      (fun n ↦ (μ n).real {G | (⟨n, G⟩ : FinGraph) ∈ L} +
        (ν n).real {G | (⟨n, G⟩ : FinGraph) ∉ L})
      Filter.atTop (nhds 0)

/-- Definitional unfolding of `SimpleGraph.HasDetPolyTimeStrongDetector`. -/
lemma hasDetPolyTimeStrongDetector_def (μ ν : ∀ n : ℕ, Measure (SimpleGraph (Fin n))) :
    HasDetPolyTimeStrongDetector μ ν =
      (∃ L : Set FinGraph, InP encodeFinGraph L ∧
        Filter.Tendsto
          (fun n ↦ (μ n).real {G | (⟨n, G⟩ : FinGraph) ∈ L} +
            (ν n).real {G | (⟨n, G⟩ : FinGraph) ∉ L})
          Filter.atTop (nhds 0)) := rfl

/-- Equivalence characterization of `SimpleGraph.HasDetPolyTimeStrongDetector`. -/
@[simp, grind =]
lemma hasDetPolyTimeStrongDetector_iff {μ ν : ∀ n : ℕ, Measure (SimpleGraph (Fin n))} :
    HasDetPolyTimeStrongDetector μ ν ↔
      ∃ L : Set FinGraph, InP encodeFinGraph L ∧
        Filter.Tendsto
          (fun n ↦ (μ n).real {G | (⟨n, G⟩ : FinGraph) ∈ L} +
            (ν n).real {G | (⟨n, G⟩ : FinGraph) ∉ L})
          Filter.atTop (nhds 0) := Iff.rfl

/-- Acceptance (alternative-rejection) probability of a seeded Boolean verifier `V` on `G` under
a uniform `m`-bit random seed `b : Fin m → Bool`. -/
noncomputable def seedRejectProb (V : FinGraph × List Bool → Bool) (m : ℕ) {n : ℕ}
    (G : SimpleGraph (Fin n)) : ℝ :=
  (((Finset.univ : Finset (Fin m → Bool)).filter (fun b ↦ V (⟨n, G⟩, List.ofFn b) = true)).card :
    ℝ) / (2 ^ m : ℝ)

/-- Definitional unfolding of `SimpleGraph.seedRejectProb`. -/
lemma seedRejectProb_def (V : FinGraph × List Bool → Bool) (m : ℕ) {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    seedRejectProb V m G =
      (((Finset.univ : Finset (Fin m → Bool)).filter
        (fun b ↦ V (⟨n, G⟩, List.ofFn b) = true)).card : ℝ) / (2 ^ m : ℝ) := rfl

@[simp]
lemma seedRejectProb_zero (V : FinGraph × List Bool → Bool) {n : ℕ} (G : SimpleGraph (Fin n)) :
    seedRejectProb V 0 G = if V (⟨n, G⟩, []) = true then 1 else 0 := by
  rw [seedRejectProb_def]
  have hSub : ∀ b : Fin 0 → Bool, List.ofFn b = [] := fun _ ↦ rfl
  simp_rw [hSub]
  by_cases hV : V (⟨n, G⟩, []) = true <;> simp [hV]

lemma seedRejectProb_nonneg (V : FinGraph × List Bool → Bool) (m : ℕ) {n : ℕ}
    (G : SimpleGraph (Fin n)) : 0 ≤ seedRejectProb V m G := by
  rw [seedRejectProb_def]
  positivity

lemma seedRejectProb_le_one (V : FinGraph × List Bool → Bool) (m : ℕ) {n : ℕ}
    (G : SimpleGraph (Fin n)) : seedRejectProb V m G ≤ 1 := by
  rw [seedRejectProb_def, div_le_one (by positivity)]
  have hle : ((Finset.univ : Finset (Fin m → Bool)).filter
      (fun b ↦ V (⟨n, G⟩, List.ofFn b) = true)).card ≤
      (Finset.univ : Finset (Fin m → Bool)).card := Finset.card_filter_le _ _
  have hcard : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by
    simp [Fintype.card_pi]
  exact_mod_cast hle.trans_eq hcard

lemma seedRejectProb_comp_fst (d : FinGraph → Bool) (m : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) :
    seedRejectProb (fun p ↦ d p.1) m G = if d ⟨n, G⟩ = true then 1 else 0 := by
  rw [seedRejectProb_def]
  have hden : (2 ^ m : ℝ) ≠ 0 := by positivity
  by_cases hd : d ⟨n, G⟩ = true
  · have hcard : ((Finset.univ : Finset (Fin m → Bool)).filter
        (fun _ ↦ d ⟨n, G⟩ = true)).card = 2 ^ m := by
      simp [hd, Fintype.card_pi]
    rw [hcard]
    simp only [hd, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
    exact div_self hden
  · simp [hd]

/-- Randomized polynomial-time strong detection between `μ` and `ν`: there exist a polynomial-time
Boolean tester `V : FinGraph × List Bool → Bool` and a polynomially bounded random-seed length
`s n ≤ rPoly.eval n` whose expected $\mathrm{Type\ I} + \mathrm{Type\ II}$ risk tends to `0`. -/
def HasPolyTimeStrongDetector (μ ν : ∀ n : ℕ, Measure (SimpleGraph (Fin n))) : Prop :=
  ∃ (V : FinGraph × List Bool → Bool) (s : ℕ → ℕ) (rPoly : Polynomial ℕ),
    ComputableInPolyTime (encodeProdList encodeFinGraph id) encodeBool V ∧
      (∀ n, s n ≤ rPoly.eval n) ∧
      Filter.Tendsto
        (fun n ↦ ∫ G, seedRejectProb V (s n) G ∂(μ n) +
          ∫ G, (1 - seedRejectProb V (s n) G) ∂(ν n))
        Filter.atTop (nhds 0)

/-- Definitional unfolding of `SimpleGraph.HasPolyTimeStrongDetector`. -/
lemma hasPolyTimeStrongDetector_def (μ ν : ∀ n : ℕ, Measure (SimpleGraph (Fin n))) :
    HasPolyTimeStrongDetector μ ν =
      (∃ (V : FinGraph × List Bool → Bool) (s : ℕ → ℕ) (rPoly : Polynomial ℕ),
        ComputableInPolyTime (encodeProdList encodeFinGraph id) encodeBool V ∧
          (∀ n, s n ≤ rPoly.eval n) ∧
          Filter.Tendsto
            (fun n ↦ ∫ G, seedRejectProb V (s n) G ∂(μ n) +
              ∫ G, (1 - seedRejectProb V (s n) G) ∂(ν n))
            Filter.atTop (nhds 0)) := rfl

/-- Equivalence characterization of `SimpleGraph.HasPolyTimeStrongDetector`. -/
@[simp, grind =]
lemma hasPolyTimeStrongDetector_iff {μ ν : ∀ n : ℕ, Measure (SimpleGraph (Fin n))} :
    HasPolyTimeStrongDetector μ ν ↔
      ∃ (V : FinGraph × List Bool → Bool) (s : ℕ → ℕ) (rPoly : Polynomial ℕ),
        ComputableInPolyTime (encodeProdList encodeFinGraph id) encodeBool V ∧
          (∀ n, s n ≤ rPoly.eval n) ∧
          Filter.Tendsto
            (fun n ↦ ∫ G, seedRejectProb V (s n) G ∂(μ n) +
              ∫ G, (1 - seedRejectProb V (s n) G) ∂(ν n))
            Filter.atTop (nhds 0) := Iff.rfl

theorem HasDetPolyTimeStrongDetector.congr_eventually
    {μ₁ μ₂ ν₁ ν₂ : ∀ n : ℕ, Measure (SimpleGraph (Fin n))}
    (hμ : ∀ᶠ n in Filter.atTop, μ₁ n = μ₂ n) (hν : ∀ᶠ n in Filter.atTop, ν₁ n = ν₂ n) :
    HasDetPolyTimeStrongDetector μ₁ ν₁ ↔ HasDetPolyTimeStrongDetector μ₂ ν₂ := by
  refine exists_congr fun L ↦ and_congr_right fun _ ↦ Filter.tendsto_congr' ?_
  filter_upwards [hμ, hν] with n hnμ hnν
  rw [hnμ, hnν]

theorem HasPolyTimeStrongDetector.congr_eventually
    {μ₁ μ₂ ν₁ ν₂ : ∀ n : ℕ, Measure (SimpleGraph (Fin n))}
    (hμ : ∀ᶠ n in Filter.atTop, μ₁ n = μ₂ n) (hν : ∀ᶠ n in Filter.atTop, ν₁ n = ν₂ n) :
    HasPolyTimeStrongDetector μ₁ ν₁ ↔ HasPolyTimeStrongDetector μ₂ ν₂ := by
  refine exists_congr fun V ↦ exists_congr fun s ↦ exists_congr fun rPoly ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ Filter.tendsto_congr' ?_
  filter_upwards [hμ, hν] with n hnμ hnν
  rw [hnμ, hnν]

/-- Every deterministic polynomial-time strong detector yields a randomized polynomial-time
strong detector (with seed length `0`). -/
theorem HasDetPolyTimeStrongDetector.hasPolyTimeStrongDetector
    {μ ν : ∀ n : ℕ, Measure (SimpleGraph (Fin n))}
    (h : HasDetPolyTimeStrongDetector μ ν)
    (hProb : ∀ᶠ n in Filter.atTop, IsProbabilityMeasure (ν n)) :
    HasPolyTimeStrongDetector μ ν := by
  rcases h with ⟨L, hL, hLim⟩
  rw [inP_iff] at hL
  rcases hL with ⟨d, hdL, hdP⟩
  let V : FinGraph × List Bool → Bool := fun p ↦ d p.1
  refine ⟨V, (fun _ ↦ 0), 0, (computableInPolyTime_fst encodeFinGraph id).comp hdP,
    (fun _ ↦ Nat.zero_le _), ?_⟩
  refine hLim.congr' ?_
  filter_upwards [hProb] with n _
  have h1 : (fun G : SimpleGraph (Fin n) ↦ seedRejectProb V 0 G) =
      ({G : SimpleGraph (Fin n) | (⟨n, G⟩ : FinGraph) ∈ L}).indicator 1 := by
    ext G
    by_cases hG : (⟨n, G⟩ : FinGraph) ∈ L
    · have hdt : d ⟨n, G⟩ = true := (hdL ⟨n, G⟩).mp hG
      simp [V, hG, hdt]
    · have hdf : d ⟨n, G⟩ ≠ true := fun hdt ↦ hG ((hdL ⟨n, G⟩).mpr hdt)
      simp [V, hG, hdf]
  have h2 : (fun G : SimpleGraph (Fin n) ↦ 1 - seedRejectProb V 0 G) =
      ({G : SimpleGraph (Fin n) | (⟨n, G⟩ : FinGraph) ∉ L}).indicator 1 := by
    ext G
    by_cases hG : (⟨n, G⟩ : FinGraph) ∈ L
    · have hdt : d ⟨n, G⟩ = true := (hdL ⟨n, G⟩).mp hG
      simp [V, hG, hdt]
    · have hdf : d ⟨n, G⟩ ≠ true := fun hdt ↦ hG ((hdL ⟨n, G⟩).mpr hdt)
      simp [V, hG, hdf]
  rw [h1, h2, integral_indicator_one (Set.toFinite _).measurableSet,
    integral_indicator_one (Set.toFinite _).measurableSet]

/-- Testing any probability measure family against an eventually equal measure family has
total expected $\mathrm{Type\ I} + \mathrm{Type\ II}$ risk equal to `1`, so no polynomial-time
strong detector exists. -/
theorem not_hasPolyTimeStrongDetector_self
    {μ ν : ∀ n : ℕ, Measure (SimpleGraph (Fin n))}
    (hProb : ∀ᶠ n in Filter.atTop, IsProbabilityMeasure (μ n))
    (hEq : ∀ᶠ n in Filter.atTop, μ n = ν n) :
    ¬ HasPolyTimeStrongDetector μ ν := by
  rintro ⟨V, s, _, _, _, hLim⟩
  have hOne : ∀ᶠ n in Filter.atTop,
      ∫ G, seedRejectProb V (s n) G ∂(μ n) +
        ∫ G, (1 - seedRejectProb V (s n) G) ∂(ν n) = (1 : ℝ) := by
    filter_upwards [hProb, hEq] with n hnProb hnEq
    rw [← hnEq, ← integral_add Integrable.of_finite Integrable.of_finite]
    have hFun : (fun G : SimpleGraph (Fin n) ↦
        seedRejectProb V (s n) G + (1 - seedRejectProb V (s n) G)) = fun _ ↦ (1 : ℝ) := by
      ext G; ring
    rw [hFun, integral_const, smul_eq_mul, mul_one, probReal_univ]
  have hConst : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) :=
    hLim.congr' hOne
  exact one_ne_zero (tendsto_const_nhds_iff.mp hConst)

/-- Boundedness of the degree-`D(n)` low-degree likelihood ratio norm
$\|L_{\le D(n)}(q_n, \nu_n)\|_{H_0} = O(1)$ as $n \to \infty$. -/
def IsLowDegreeHard (q : ℕ → unitInterval)
    (ν : ∀ n : ℕ, Measure (SimpleGraph (Fin n))) (D : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in Filter.atTop,
    probNorm (binomialRandomMeasure (Fin n) (q n))
      (lowDegreeLikelihoodRatio (q n) (ν n) (D n)) ≤ C

/-- Definitional unfolding of `SimpleGraph.IsLowDegreeHard`. -/
lemma isLowDegreeHard_def (q : ℕ → unitInterval)
    (ν : ∀ n : ℕ, Measure (SimpleGraph (Fin n))) (D : ℕ → ℕ) :
    IsLowDegreeHard q ν D =
      (∃ C : ℝ, ∀ᶠ n in Filter.atTop,
        probNorm (binomialRandomMeasure (Fin n) (q n))
          (lowDegreeLikelihoodRatio (q n) (ν n) (D n)) ≤ C) := rfl

/-- Equivalence characterization of `SimpleGraph.IsLowDegreeHard`. -/
@[simp, grind =]
lemma isLowDegreeHard_iff {q : ℕ → unitInterval}
    {ν : ∀ n : ℕ, Measure (SimpleGraph (Fin n))} {D : ℕ → ℕ} :
    IsLowDegreeHard q ν D ↔
      ∃ C : ℝ, ∀ᶠ n in Filter.atTop,
        probNorm (binomialRandomMeasure (Fin n) (q n))
          (lowDegreeLikelihoodRatio (q n) (ν n) (D n)) ≤ C := Iff.rfl

theorem IsLowDegreeHard.congr_eventually {q : ℕ → unitInterval}
    {ν₁ ν₂ : ∀ n : ℕ, Measure (SimpleGraph (Fin n))} {D : ℕ → ℕ}
    (hν : ∀ᶠ n in Filter.atTop, ν₁ n = ν₂ n) :
    IsLowDegreeHard q ν₁ D ↔ IsLowDegreeHard q ν₂ D := by
  refine exists_congr fun C ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, hν] with n hn hnEq
    rwa [← hnEq]
  · filter_upwards [h, hν] with n hn hnEq
    rwa [hnEq]

/-- Monotonicity of `IsLowDegreeHard` downward in the degree threshold `D₁ ≤ D₂`. -/
theorem IsLowDegreeHard.mono {q : ℕ → unitInterval}
    {ν : ∀ n : ℕ, Measure (SimpleGraph (Fin n))} {D₁ D₂ : ℕ → ℕ}
    (hq : ∀ᶠ n in Filter.atTop, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hProb : ∀ᶠ n in Filter.atTop, IsFiniteMeasure (ν n))
    (hD : ∀ᶠ n in Filter.atTop, D₁ n ≤ D₂ n)
    (h : IsLowDegreeHard q ν D₂) : IsLowDegreeHard q ν D₁ := by
  rcases h with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  filter_upwards [hq, hProb, hD, hC] with n hqn _ hnD hnC
  refine le_trans ?_ hnC
  rw [probNorm_def, probNorm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [probNormSq_lowDegreeLikelihoodRatio_eq_sum hqn,
    probNormSq_lowDegreeLikelihoodRatio_eq_sum hqn]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS ↦ ?_) (fun _ _ _ ↦ sq_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
  exact hS.trans hnD

end Detectors

/-! ### 2. Vertex-Permutation Invariance and $\delta$-Edge Resampling Noise -/

section VertexPermAndEdgeResampling

/-- A measure on `SimpleGraph V` is vertex-permutation invariant if it is preserved by pullback
along every vertex permutation `π : Equiv.Perm V`. -/
def IsVertexPermInvariant {V : Type*} (μ : Measure (SimpleGraph V)) : Prop :=
  ∀ π : Equiv.Perm V, μ.map (SimpleGraph.comap ⇑π) = μ

/-- Definitional unfolding of `SimpleGraph.IsVertexPermInvariant`. -/
lemma isVertexPermInvariant_def {V : Type*} (μ : Measure (SimpleGraph V)) :
    IsVertexPermInvariant μ = (∀ π : Equiv.Perm V, μ.map (SimpleGraph.comap ⇑π) = μ) := rfl

/-- Equivalence characterization of `SimpleGraph.IsVertexPermInvariant`. -/
@[simp, grind =]
lemma isVertexPermInvariant_iff {V : Type*} {μ : Measure (SimpleGraph V)} :
    IsVertexPermInvariant μ ↔ ∀ π : Equiv.Perm V, μ.map (SimpleGraph.comap ⇑π) = μ := Iff.rfl

private lemma comap_symm_eq_map {V : Type*} (π : Equiv.Perm V) (G : SimpleGraph V) :
    G.comap ⇑π.symm = G.map ⇑π := by
  ext x y
  rw [SimpleGraph.comap_adj, SimpleGraph.map_adj']
  constructor
  · intro h
    refine ⟨fun hEq ↦ G.ne_of_adj h (congrArg π.symm hEq), π.symm x, π.symm y, h,
      π.apply_symm_apply x, π.apply_symm_apply y⟩
  · rintro ⟨_, a, b, hab, rfl, rfl⟩
    simpa using hab

theorem isVertexPermInvariant_iff_map {V : Type*} {μ : Measure (SimpleGraph V)} :
    IsVertexPermInvariant μ ↔ ∀ π : Equiv.Perm V, μ.map (SimpleGraph.map ⇑π) = μ := by
  refine ⟨fun h π ↦ ?_, fun h π ↦ ?_⟩
  · have hfun : (SimpleGraph.map ⇑π : SimpleGraph V → SimpleGraph V) = SimpleGraph.comap ⇑π.symm :=
      funext fun G ↦ (comap_symm_eq_map π G).symm
    rw [hfun]; exact h π.symm
  · have hfun : (SimpleGraph.comap ⇑π : SimpleGraph V → SimpleGraph V) = SimpleGraph.map ⇑π.symm :=
      funext fun G ↦ by simpa using comap_symm_eq_map π.symm G
    rw [hfun]; exact h π.symm

private def comapPermEquiv {V : Type*} (π : Equiv.Perm V) :
    SimpleGraph V ≃ SimpleGraph V where
  toFun := SimpleGraph.comap ⇑π
  invFun := SimpleGraph.comap ⇑π.symm
  left_inv G := by ext x y; simp
  right_inv G := by ext x y; simp

private lemma edgeSet_ncard_comap {V : Type*} (π : Equiv.Perm V)
    (G : SimpleGraph V) : (G.comap ⇑π).edgeSet.ncard = G.edgeSet.ncard := by
  classical
  let e : Sym2 V ≃ Sym2 V :=
    { toFun := Sym2.map ⇑π
      invFun := Sym2.map ⇑π.symm
      left_inv := fun z ↦ by induction z using Sym2.ind with | _ a b => simp
      right_inv := fun z ↦ by induction z using Sym2.ind with | _ a b => simp }
  have himg : (G.comap ⇑π).edgeSet = e.symm '' G.edgeSet := by
    ext x
    induction x using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeSet, comap_adj, Set.mem_image, e]
      refine ⟨fun h ↦ ⟨s(π u, π v), h, by simp⟩, fun ⟨y, hy, hyEq⟩ ↦ ?_⟩
      induction y using Sym2.ind with
      | _ a b =>
        have h' : s(π.symm a, π.symm b) = s(u, v) := by simpa using hyEq
        rcases Sym2.eq_iff.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have ha : a = π u := π.symm_apply_eq.mp h1
          have hb : b = π v := π.symm_apply_eq.mp h2
          simpa [ha, hb] using hy
        · have ha : a = π v := π.symm_apply_eq.mp h1
          have hb : b = π u := π.symm_apply_eq.mp h2
          simpa [ha, hb, G.adj_comm] using hy
  rw [himg, Set.ncard_image_of_injective _ e.symm.injective]

/-- The Erdős–Rényi random graph measure `binomialRandomMeasure V q` is vertex-permutation
invariant for every finite vertex type `V`. -/
theorem isVertexPermInvariant_binomialRandomMeasure {V : Type*} [Finite V] (q : unitInterval) :
    IsVertexPermInvariant (binomialRandomMeasure V q) := by
  let _ := Fintype.ofFinite V
  classical
  intro π
  ext A _
  rw [Measure.map_apply (measurable_comap ⇑π) (Set.toFinite A).measurableSet]
  have hpre : (SimpleGraph.comap ⇑π ⁻¹' A).Finite := Set.toFinite _
  have hfinA : A.Finite := Set.toFinite _
  rw [measure_eq_sum_singleton _ hpre, measure_eq_sum_singleton _ hfinA]
  have hreal : ∀ G : SimpleGraph V,
      binomialRandomMeasure V q {G.comap ⇑π} = binomialRandomMeasure V q {G} := fun G ↦ by
    rw [← ofReal_measureReal (measure_ne_top _ _),
      ← ofReal_measureReal (measure_ne_top _ _),
      ← inhomogeneousRandomMeasure_const_eq_binomialRandomMeasure,
      inhomogeneousRandomMeasure_real_singleton, inhomogeneousRandomMeasure_real_singleton,
      inhomogeneousWeight_const, inhomogeneousWeight_const, edgeSet_ncard_comap]
  refine Finset.sum_bij (fun G _ ↦ G.comap ⇑π) ?_ ?_ ?_ ?_
  · intro G hG; simpa using hG
  · intro G₁ _ G₂ _ hEq; exact (comapPermEquiv π).injective hEq
  · intro G hG
    refine ⟨G.comap ⇑π.symm, ?_, (comapPermEquiv π).right_inv G⟩
    simpa [comapPermEquiv] using hG
  · intro G _; exact (hreal G).symm

/-- Every uniform distribution on a vertex-permutation-invariant subset of `SimpleGraph V` is
vertex-permutation invariant. -/
theorem isVertexPermInvariant_uniformOn {V : Type*} [Finite V] {S : Set (SimpleGraph V)}
    (hS : ∀ (π : Equiv.Perm V) (G : SimpleGraph V), G.comap ⇑π ∈ S ↔ G ∈ S) :
    IsVertexPermInvariant (ProbabilityTheory.uniformOn S) := by
  classical
  let _ := Fintype.ofFinite V
  intro π
  ext A _
  have hmA : MeasurableSet A := (Set.toFinite A).measurableSet
  rw [Measure.map_apply (measurable_comap ⇑π) hmA]
  change ProbabilityTheory.uniformOn S (SimpleGraph.comap ⇑π ⁻¹' A) =
    ProbabilityTheory.uniformOn S A
  have hfinS : S.Finite := Set.toFinite S
  have hfinP : (SimpleGraph.comap ⇑π ⁻¹' A).Finite := Set.toFinite _
  have hfinA : A.Finite := Set.toFinite A
  conv_lhs => rw [← Set.Finite.coe_toFinset hfinS, ← Set.Finite.coe_toFinset hfinP]
  conv_rhs => rw [← Set.Finite.coe_toFinset hfinS, ← Set.Finite.coe_toFinset hfinA]
  rw [ProbabilityTheory.uniformOn_apply_finset, ProbabilityTheory.uniformOn_apply_finset]
  congr 1
  congr 1
  refine Finset.card_bij (fun G _ ↦ G.comap ⇑π) ?_ ?_ ?_
  · intro G hG
    simp only [Set.Finite.mem_toFinset, Finset.mem_inter, Set.mem_preimage] at hG ⊢
    exact ⟨(hS π G).mpr hG.1, hG.2⟩
  · intro G₁ _ G₂ _ hEq; exact (comapPermEquiv π).injective hEq
  · intro G hG
    simp only [Set.Finite.mem_toFinset, Finset.mem_inter, Set.mem_preimage] at hG ⊢
    refine ⟨G.comap ⇑π.symm, ⟨(hS π.symm G).mpr hG.1, ?_⟩, (comapPermEquiv π).right_inv G⟩
    change (comapPermEquiv π) ((comapPermEquiv π).symm G) ∈ A
    rw [(comapPermEquiv π).apply_symm_apply G]
    exact hG.2

/-- Single-pair $\delta$-edge resampling probability relative to baseline edge density `q` given a
fixed base graph `G`: $(1 - \delta) + \delta q$ if $e \in E(G)$, and $\delta q$ otherwise. -/
noncomputable def edgeResampleProb {V : Type*} (q δ : unitInterval) (G : SimpleGraph V)
    (e : Sym2 V) : unitInterval :=
  let _ := Classical.propDecidable (e ∈ G.edgeSet)
  ⟨if e ∈ G.edgeSet then (1 - (δ : ℝ)) + (δ : ℝ) * (q : ℝ) else (δ : ℝ) * (q : ℝ),
    by split_ifs <;> nlinarith [q.property.1, q.property.2, δ.property.1, δ.property.2],
    by split_ifs <;> nlinarith [q.property.1, q.property.2, δ.property.1, δ.property.2]⟩

@[simp]
lemma edgeResampleProb_of_mem {V : Type*} (q δ : unitInterval) {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (edgeResampleProb q δ G e : ℝ) = (1 - (δ : ℝ)) + (δ : ℝ) * (q : ℝ) := by
  classical
  simp [edgeResampleProb, he]

@[simp]
lemma edgeResampleProb_of_notMem {V : Type*} (q δ : unitInterval) {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∉ G.edgeSet) :
    (edgeResampleProb q δ G e : ℝ) = (δ : ℝ) * (q : ℝ) := by
  classical
  simp [edgeResampleProb, he]

/-- The $\delta$-edge resampling noise operator $T_\delta(\nu)$ relative to null edge density `q`:
draws `G ∼ ν` and resamples each pair independently with probability `δ` from `Bernoulli(q)` while
keeping it with probability `1 - δ`. -/
noncomputable def edgeResampleMeasure {V : Type*} [Fintype V] (q δ : unitInterval)
    (ν : Measure (SimpleGraph V)) : Measure (SimpleGraph V) :=
  let _ := Classical.decEq V
  ∑ G : SimpleGraph V, ENNReal.ofReal (ν.real {G}) •
    inhomogeneousRandomMeasure V (edgeResampleProb q δ G)

/-- Definitional finite-mixture formula for `SimpleGraph.edgeResampleMeasure`. -/
lemma edgeResampleMeasure_def {V : Type*} [Fintype V] [DecidableEq V] (q δ : unitInterval)
    (ν : Measure (SimpleGraph V)) :
    edgeResampleMeasure q δ ν =
      ∑ G : SimpleGraph V, ENNReal.ofReal (ν.real {G}) •
        inhomogeneousRandomMeasure V (edgeResampleProb q δ G) := by
  unfold edgeResampleMeasure
  exact Finset.sum_congr (by ext G; simp) fun _ _ ↦ rfl

/-- `edgeResampleMeasure q δ ν` is always a finite measure. -/
instance instIsFiniteMeasureEdgeResampleMeasure {V : Type*} [Fintype V] (q δ : unitInterval)
    (ν : Measure (SimpleGraph V)) : IsFiniteMeasure (edgeResampleMeasure q δ ν) := by
  classical
  refine ⟨?_⟩
  rw [edgeResampleMeasure_def, measure_finsetSum_apply]
  refine WithTop.sum_lt_top.mpr fun G _ ↦ ?_
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- `edgeResampleMeasure q δ ν` is a probability measure whenever `ν` is a probability measure. -/
instance instIsProbabilityMeasureEdgeResampleMeasure {V : Type*} [Fintype V] (q δ : unitInterval)
    (ν : Measure (SimpleGraph V)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (edgeResampleMeasure q δ ν) := by
  classical
  refine ⟨?_⟩
  rw [edgeResampleMeasure_def, measure_finsetSum_apply]
  have h1 : ∀ G : SimpleGraph V,
      (ENNReal.ofReal (ν.real {G}) •
        inhomogeneousRandomMeasure V (edgeResampleProb q δ G)) Set.univ =
        ENNReal.ofReal (ν.real {G}) := fun G ↦ by
    simp [smul_eq_mul, measure_univ]
  simp_rw [h1, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
  have hsum : ∑ G : SimpleGraph V, ν.real {G} = 1 := by
    have hu := sum_measureReal_singleton (μ := ν) (s := Finset.univ)
    simp only [Finset.coe_univ, probReal_univ] at hu
    exact hu
  rw [hsum, ENNReal.ofReal_one]

/-- Real singleton mass under `edgeResampleMeasure q δ ν`. -/
lemma edgeResampleMeasure_real_singleton {V : Type*} [Fintype V] (q δ : unitInterval)
    (ν : Measure (SimpleGraph V)) [IsFiniteMeasure ν] (H : SimpleGraph V) :
    (edgeResampleMeasure q δ ν).real {H} =
      ∫ G, inhomogeneousWeight (edgeResampleProb q δ G) H ∂ν := by
  classical
  rw [edgeResampleMeasure_def, measureReal_def, measure_finsetSum_apply]
  have hterm : ∀ G : SimpleGraph V,
      (ENNReal.ofReal (ν.real {G}) •
        inhomogeneousRandomMeasure V (edgeResampleProb q δ G)) {H} =
        ENNReal.ofReal (ν.real {G} * inhomogeneousWeight (edgeResampleProb q δ G) H) := fun G ↦ by
    rw [smul_apply, smul_eq_mul, inhomogeneousRandomMeasure_singleton,
      ENNReal.ofReal_mul measureReal_nonneg]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun G _ ↦
      mul_nonneg measureReal_nonneg (inhomogeneousWeight_nonneg _ _),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun G _ ↦
      mul_nonneg measureReal_nonneg (inhomogeneousWeight_nonneg _ _)),
    integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun G _ ↦ rfl

/-- Tower expectation identity for `edgeResampleMeasure q δ ν`. -/
theorem integral_edgeResampleMeasure {V : Type*} [Fintype V] (q δ : unitInterval)
    (ν : Measure (SimpleGraph V)) [IsFiniteMeasure ν] (f : SimpleGraph V → ℝ) :
    ∫ H, f H ∂(edgeResampleMeasure q δ ν) =
      ∫ G, (∫ H, f H ∂(inhomogeneousRandomMeasure V (edgeResampleProb q δ G))) ∂ν := by
  classical
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  simp_rw [edgeResampleMeasure_real_singleton, integral_inhomogeneousRandomMeasure,
    integral_fintype Integrable.of_finite, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun G _ ↦ Finset.sum_congr rfl fun H _ ↦ by ring

/-- Linearity of `edgeResampleMeasure q δ` over nonnegative finite mixtures of measures. -/
theorem edgeResampleMeasure_finset_sum {V : Type*} [Fintype V] {ι : Type*} (q δ : unitInterval)
    (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (ν : ι → Measure (SimpleGraph V)) [∀ i, IsFiniteMeasure (ν i)] :
    edgeResampleMeasure q δ (∑ i ∈ s, ENNReal.ofReal (w i) • ν i) =
      ∑ i ∈ s, ENNReal.ofReal (w i) • edgeResampleMeasure q δ (ν i) := by
  classical
  have hsmulFin : ∀ i, IsFiniteMeasure (ENNReal.ofReal (w i) • ν i) := fun i ↦
    ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hfinSum : IsFiniteMeasure (∑ i ∈ s, ENNReal.ofReal (w i) • ν i) :=
    ⟨by
      rw [measure_finsetSum_apply]
      exact WithTop.sum_lt_top.mpr fun i _ ↦ (hsmulFin i).measure_univ_lt_top⟩
  ext A _
  have hfinA : A.Finite := Set.toFinite A
  rw [measure_eq_sum_singleton _ hfinA, measure_eq_sum_singleton _ hfinA]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  have hNeTopR :
      (∑ i ∈ s, ENNReal.ofReal (w i) • edgeResampleMeasure q δ (ν i)) {H} ≠ ⊤ := by
    rw [measure_finsetSum_apply]
    refine (WithTop.sum_lt_top.mpr fun i _ ↦ ?_).ne
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal hNeTopR]
  congr 1
  rw [edgeResampleMeasure_real_singleton,
    integral_finsetSum_measure (fun _ _ ↦ Integrable.of_finite),
    measureReal_def, measure_finsetSum_apply]
  have hRsum : (∑ i ∈ s, (ENNReal.ofReal (w i) • edgeResampleMeasure q δ (ν i)) {H}).toReal =
      ∑ i ∈ s, w i * (edgeResampleMeasure q δ (ν i)).real {H} := by
    have hterm : ∀ i ∈ s, (ENNReal.ofReal (w i) • edgeResampleMeasure q δ (ν i)) {H} =
        ENNReal.ofReal (w i * (edgeResampleMeasure q δ (ν i)).real {H}) := fun i hi ↦ by
      rw [smul_apply, smul_eq_mul]
      conv_lhs => rhs; rw [← ofReal_measureReal (measure_ne_top _ _)]
      rw [← ENNReal.ofReal_mul (hw i hi)]
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun i hi ↦
        mul_nonneg (hw i hi) measureReal_nonneg,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun i hi ↦
        mul_nonneg (hw i hi) measureReal_nonneg)]
  rw [hRsum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_fintype Integrable.of_finite, edgeResampleMeasure_real_singleton,
    integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [measureReal_def, smul_apply]
  simp only [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw i hi), ← measureReal_def]
  ring

private lemma sum_simpleGraph_prod {V : Type*} [Fintype V] [DecidableEq V]
    {f : SimpleGraph V → NonDiagPair V → ℝ} (a b : NonDiagPair V → ℝ)
    (hpos : ∀ G e, e.val ∈ G.edgeSet → f G e = a e)
    (hneg : ∀ G e, e.val ∉ G.edgeSet → f G e = b e) :
    ∑ G : SimpleGraph V, (∏ e : NonDiagPair V, f G e) = ∏ e : NonDiagPair V, (a e + b e) := by
  classical
  rw [Finset.prod_add]
  refine (Fintype.sum_equiv (simpleGraphEquivNonDiagSubset V) _
    (fun A : Finset (NonDiagPair V) ↦ (∏ e ∈ A, a e) * ∏ e ∈ Finset.univ \ A, b e)
    fun G ↦ ?_).trans ?_
  · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun e : NonDiagPair V ↦ e.val ∈ G.edgeSet)]
    have h1 : Finset.univ.filter (fun e : NonDiagPair V ↦ e.val ∈ G.edgeSet) =
        simpleGraphEquivNonDiagSubset V G := by
      ext e; simp [mem_simpleGraphEquivNonDiagSubset_iff]
    have h2 : Finset.univ.filter (fun e : NonDiagPair V ↦ ¬ e.val ∈ G.edgeSet) =
        Finset.univ \ simpleGraphEquivNonDiagSubset V G := by
      ext e; simp [mem_simpleGraphEquivNonDiagSubset_iff]
    have hL :
        (∏ e ∈ Finset.univ.filter (fun e : NonDiagPair V ↦ e.val ∈ G.edgeSet), f G e) *
            ∏ e ∈ Finset.univ.filter (fun e : NonDiagPair V ↦ ¬ e.val ∈ G.edgeSet), f G e =
          (∏ e ∈ Finset.univ.filter (fun e : NonDiagPair V ↦ e.val ∈ G.edgeSet), a e) *
            ∏ e ∈ Finset.univ.filter (fun e : NonDiagPair V ↦ ¬ e.val ∈ G.edgeSet), b e :=
      congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun e he ↦ hpos G e (Finset.mem_filter.mp he).2)
        (Finset.prod_congr rfl fun e he ↦ hneg G e (Finset.mem_filter.mp he).2)
    rw [hL, h1, h2]
  · rw [← Finset.powerset_univ]

private lemma prod_nonDiagSym2Finset_eq_prod_nonDiagPair {V : Type*} [Fintype V] [DecidableEq V]
    (f : Sym2 V → ℝ) :
    ∏ e ∈ nonDiagSym2Finset V, f e = ∏ e : NonDiagPair V, f e.val :=
  Finset.prod_bij (fun e he ↦ ⟨e, mem_nonDiagSym2Finset_iff.mp he⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun e _ ↦ ⟨e.val, mem_nonDiagSym2Finset_iff.mpr e.property, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Action of `edgeResampleMeasure q δ` on any inhomogeneous independent-edge random graph law
`inhomogeneousRandomMeasure V p`: each edge probability `p e` transforms affinely to
`(1 - δ) * p e + δ * q`. -/
theorem edgeResampleMeasure_inhomogeneousRandomMeasure {V : Type*} [Fintype V]
    (q δ : unitInterval) (p : Sym2 V → unitInterval) :
    edgeResampleMeasure q δ (inhomogeneousRandomMeasure V p) =
      inhomogeneousRandomMeasure V
        (fun e ↦ ⟨(1 - (δ : ℝ)) * (p e : ℝ) + (δ : ℝ) * (q : ℝ),
          by nlinarith [q.property.1, q.property.2, δ.property.1, δ.property.2,
            (p e).property.1, (p e).property.2],
          by nlinarith [q.property.1, q.property.2, δ.property.1, δ.property.2,
            (p e).property.1, (p e).property.2]⟩) := by
  classical
  let p' : Sym2 V → unitInterval := fun e ↦
    ⟨(1 - (δ : ℝ)) * (p e : ℝ) + (δ : ℝ) * (q : ℝ),
      by nlinarith [q.property.1, q.property.2, δ.property.1, δ.property.2,
        (p e).property.1, (p e).property.2],
      by nlinarith [q.property.1, q.property.2, δ.property.1, δ.property.2,
        (p e).property.1, (p e).property.2]⟩
  ext A _
  have hfinA : A.Finite := Set.toFinite A
  rw [measure_eq_sum_singleton _ hfinA, measure_eq_sum_singleton _ hfinA]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  rw [← ofReal_measureReal (measure_ne_top _ _),
    ← ofReal_measureReal (measure_ne_top _ _)]
  congr 1
  rw [edgeResampleMeasure_real_singleton, integral_inhomogeneousRandomMeasure,
    inhomogeneousRandomMeasure_real_singleton, inhomogeneousWeight_def p',
    prod_nonDiagSym2Finset_eq_prod_nonDiagPair]
  let f : SimpleGraph V → NonDiagPair V → ℝ := fun G e ↦
    (if e.val ∈ G.edgeSet then (p e.val : ℝ) else 1 - (p e.val : ℝ)) *
      if e.val ∈ H.edgeSet then (edgeResampleProb q δ G e.val : ℝ)
      else 1 - (edgeResampleProb q δ G e.val : ℝ)
  let a : NonDiagPair V → ℝ := fun e ↦
    (p e.val : ℝ) * if e.val ∈ H.edgeSet then (1 - (δ : ℝ)) + (δ : ℝ) * (q : ℝ)
      else 1 - ((1 - (δ : ℝ)) + (δ : ℝ) * (q : ℝ))
  let b : NonDiagPair V → ℝ := fun e ↦
    (1 - (p e.val : ℝ)) * if e.val ∈ H.edgeSet then (δ : ℝ) * (q : ℝ) else 1 - (δ : ℝ) * (q : ℝ)
  have hsum : (∑ G : SimpleGraph V,
      inhomogeneousWeight p G * inhomogeneousWeight (edgeResampleProb q δ G) H) =
      ∑ G : SimpleGraph V, ∏ e : NonDiagPair V, f G e := by
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    rw [inhomogeneousWeight_def p, inhomogeneousWeight_def (edgeResampleProb q δ G),
      prod_nonDiagSym2Finset_eq_prod_nonDiagPair, prod_nonDiagSym2Finset_eq_prod_nonDiagPair,
      ← Finset.prod_mul_distrib]
  rw [hsum, sum_simpleGraph_prod a b
    (fun G e heG ↦ by by_cases heH : e.val ∈ H.edgeSet <;> simp [f, a, heG, heH])
    (fun G e heG ↦ by by_cases heH : e.val ∈ H.edgeSet <;> simp [f, b, heG, heH])]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  by_cases heH : e.val ∈ H.edgeSet
  · simp [a, b, heH, p']; ring
  · simp [a, b, heH, p']; ring

/-- `binomialRandomMeasure V q` is a stationary distribution of `edgeResampleMeasure q δ`. -/
theorem edgeResampleMeasure_binomialRandomMeasure {V : Type*} [Fintype V] (q δ : unitInterval) :
    edgeResampleMeasure q δ (binomialRandomMeasure V q) = binomialRandomMeasure V q := by
  rw [← inhomogeneousRandomMeasure_const_eq_binomialRandomMeasure V q,
    edgeResampleMeasure_inhomogeneousRandomMeasure]
  congr 1
  ext e
  change (1 - (δ : ℝ)) * (q : ℝ) + (δ : ℝ) * (q : ℝ) = (q : ℝ)
  ring

/-- Vertex-permutation invariance is preserved by `edgeResampleMeasure q δ`. -/
theorem isVertexPermInvariant_edgeResample {V : Type*} [Fintype V] (q δ : unitInterval)
    {ν : Measure (SimpleGraph V)} [IsFiniteMeasure ν] (hν : IsVertexPermInvariant ν) :
    IsVertexPermInvariant (edgeResampleMeasure q δ ν) := by
  classical
  intro π
  ext A _
  have hmA : MeasurableSet A := (Set.toFinite A).measurableSet
  rw [Measure.map_apply (measurable_comap ⇑π) hmA]
  have hpre : (SimpleGraph.comap ⇑π ⁻¹' A).Finite := Set.toFinite _
  have hfinA : A.Finite := Set.toFinite A
  rw [measure_eq_sum_singleton _ hpre, measure_eq_sum_singleton _ hfinA]
  have hperm : ∀ H : SimpleGraph V,
      (edgeResampleMeasure q δ ν) {H.comap ⇑π} = (edgeResampleMeasure q δ ν) {H} := fun H ↦ by
    rw [← ofReal_measureReal (measure_ne_top _ _),
      ← ofReal_measureReal (measure_ne_top _ _)]
    congr 1
    rw [edgeResampleMeasure_real_singleton, edgeResampleMeasure_real_singleton,
      integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
    refine Fintype.sum_equiv (comapPermEquiv π).symm _ _ fun G ↦ ?_
    have hnu : ν.real {G} = ν.real {(comapPermEquiv π).symm G} := by
      exact congrArg ENNReal.toReal (by
        have hm' := congrArg (fun μ : Measure (SimpleGraph V) ↦ μ {G}) (hν π)
        have hpreG' : (SimpleGraph.comap ⇑π ⁻¹' ({G} : Set (SimpleGraph V))) =
            {(comapPermEquiv π).symm G} := by
          ext K
          exact ⟨fun hK ↦ by
            have h1 : (comapPermEquiv π).symm (K.comap ⇑π) = (comapPermEquiv π).symm G :=
              congrArg (comapPermEquiv π).symm hK
            simpa [comapPermEquiv] using h1,
            fun hK ↦ by
              rw [Set.mem_singleton_iff] at hK
              rw [Set.mem_preimage, Set.mem_singleton_iff, hK]
              exact (comapPermEquiv π).apply_symm_apply G⟩
        rw [Measure.map_apply (measurable_comap ⇑π) (Set.toFinite _).measurableSet,
          hpreG'] at hm'
        exact hm'.symm)
    rw [hnu]
    congr 1
    rw [inhomogeneousWeight_def, inhomogeneousWeight_def,
      prod_nonDiagSym2Finset_eq_prod_nonDiagPair, prod_nonDiagSym2Finset_eq_prod_nonDiagPair]
    let ePerm : NonDiagPair V ≃ NonDiagPair V :=
      { toFun := fun e ↦ ⟨Sym2.map ⇑π e.val, fun hdiag ↦ e.property (by
          rcases e with ⟨eVal, _⟩
          induction eVal using Sym2.ind with
          | _ u v =>
            simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hdiag ⊢
            exact π.injective hdiag)⟩
        invFun := fun e ↦ ⟨Sym2.map ⇑π.symm e.val, fun hdiag ↦ e.property (by
          rcases e with ⟨eVal, _⟩
          induction eVal using Sym2.ind with
          | _ u v =>
            simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hdiag ⊢
            exact π.symm.injective hdiag)⟩
        left_inv := fun e ↦ Subtype.ext (by
          rcases e with ⟨eVal, _⟩
          induction eVal using Sym2.ind with | _ u v => simp)
        right_inv := fun e ↦ Subtype.ext (by
          rcases e with ⟨eVal, _⟩
          induction eVal using Sym2.ind with | _ u v => simp) }
    refine Fintype.prod_equiv ePerm _ _ fun e ↦ ?_
    rcases e with ⟨eVal, hend⟩
    induction eVal using Sym2.ind with
    | _ u v =>
      have heG : ((comapPermEquiv π).symm G).Adj (π u) (π v) ↔ G.Adj u v := by
        simp [comapPermEquiv]
      by_cases hh : H.Adj (π u) (π v) <;> by_cases hg : G.Adj u v <;>
        simp [ePerm, edgeResampleProb, heG, hh, hg]
  refine Finset.sum_bij (fun H _ ↦ H.comap ⇑π) ?_ ?_ ?_ ?_
  · intro H hH; simpa using hH
  · intro H₁ _ H₂ _ hEq; exact (comapPermEquiv π).injective hEq
  · intro H hH
    refine ⟨H.comap ⇑π.symm, ?_, (comapPermEquiv π).right_inv H⟩
    simpa [comapPermEquiv] using hH
  · intro H _; exact (hperm H).symm

/-- Exact expectation of a Fourier–Walsh graph character `graphChar q S` under an arbitrary
inhomogeneous random graph measure `inhomogeneousRandomMeasure V p`. -/
theorem integral_graphChar_inhomogeneousRandomMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℝ) (p : Sym2 V → unitInterval) (S : Finset (NonDiagPair V)) :
    ∫ H, graphChar q S H ∂(inhomogeneousRandomMeasure V p) =
      ∏ e ∈ S, (((p e.val : ℝ) - q) / Real.sqrt (q * (1 - q))) := by
  classical
  let sd : ℝ := Real.sqrt (q * (1 - q))
  let f : SimpleGraph V → NonDiagPair V → ℝ := fun H e ↦
    (if e.val ∈ H.edgeSet then (p e.val : ℝ) else 1 - (p e.val : ℝ)) *
      if e ∈ S then ((if e.val ∈ H.edgeSet then (1 : ℝ) else 0) - q) / sd else 1
  let a : NonDiagPair V → ℝ := fun e ↦ (p e.val : ℝ) * if e ∈ S then (1 - q) / sd else 1
  let b : NonDiagPair V → ℝ := fun e ↦ (1 - (p e.val : ℝ)) * if e ∈ S then -q / sd else 1
  have hpoint : ∀ H : SimpleGraph V,
      inhomogeneousWeight p H * graphChar q S H = ∏ e : NonDiagPair V, f H e := by
    intro H
    rw [inhomogeneousWeight_def, prod_nonDiagSym2Finset_eq_prod_nonDiagPair, graphChar_eq_prod]
    have hS : (∏ e ∈ S, ((@ite ℝ (e.val ∈ H.edgeSet) (Classical.propDecidable _) 1 0 - q) / sd)) =
        ∏ e : NonDiagPair V,
          if e ∈ S then ((@ite ℝ (e.val ∈ H.edgeSet) (Classical.propDecidable _) 1 0 - q) / sd)
          else 1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      simp
    rw [hS, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    by_cases heH : e.val ∈ H.edgeSet <;> by_cases heS : e ∈ S <;>
      simp [f, heH, heS, sd]
  rw [integral_inhomogeneousRandomMeasure]
  simp_rw [hpoint]
  rw [sum_simpleGraph_prod a b
    (fun H e heH ↦ by by_cases heS : e ∈ S <;> simp [f, a, heH, heS])
    (fun H e heH ↦ by by_cases heS : e ∈ S <;> simp [f, b, heH, heS])]
  have hfactor : ∀ e : NonDiagPair V, a e + b e = if e ∈ S then ((p e.val : ℝ) - q) / sd else 1 :=
    fun e ↦ by by_cases heS : e ∈ S <;> simp [a, b, heS]; ring
  simp_rw [hfactor, Finset.prod_ite, Finset.prod_const_one, mul_one]
  simp [sd]

/-- **Bonami–Beckner noise eigenvalue identity on simple graphs**:
$\mathbb{E}_{H \sim T_\delta(\nu)}[\chi_S(H)]
  = (1 - \delta)^{|S|} \mathbb{E}_{G \sim \nu}[\chi_S(G)]$. -/
theorem integral_graphChar_edgeResampleMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (q δ : unitInterval) (ν : Measure (SimpleGraph V)) [IsFiniteMeasure ν]
    (S : Finset (NonDiagPair V)) :
    ∫ H, graphChar (q : ℝ) S H ∂(edgeResampleMeasure q δ ν) =
      (1 - (δ : ℝ)) ^ S.card * ∫ G, graphChar (q : ℝ) S G ∂ν := by
  rw [integral_edgeResampleMeasure]
  have hinner : ∀ G : SimpleGraph V,
      ∫ H, graphChar (q : ℝ) S H ∂(inhomogeneousRandomMeasure V (edgeResampleProb q δ G)) =
        (1 - (δ : ℝ)) ^ S.card * graphChar (q : ℝ) S G := fun G ↦ by
    rw [integral_graphChar_inhomogeneousRandomMeasure, graphChar_eq_prod,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    by_cases heG : e.val ∈ G.edgeSet <;> simp [heG] <;> ring
  simp_rw [hinner, integral_const_mul]

/-- $\delta$-edge resampling contracts the squared low-degree likelihood ratio norm:
$\|L_{\le D}(q, T_\delta(\nu))\|_{H_0}^2 \le \|L_{\le D}(q, \nu)\|_{H_0}^2$. -/
theorem probNormSq_lowDegreeLikelihoodRatio_edgeResample_le
    {V : Type*} [Fintype V] [DecidableEq V] {q : unitInterval} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (δ : unitInterval) (ν : Measure (SimpleGraph V)) [IsProbabilityMeasure ν] (D : ℕ) :
    probNormSq (binomialRandomMeasure V q)
        (lowDegreeLikelihoodRatio q (edgeResampleMeasure q δ ν) D) ≤
      probNormSq (binomialRandomMeasure V q) (lowDegreeLikelihoodRatio q ν D) := by
  rw [probNormSq_lowDegreeLikelihoodRatio_eq_one_add hq,
    probNormSq_lowDegreeLikelihoodRatio_eq_one_add hq]
  refine add_le_add le_rfl (Finset.sum_le_sum fun S _ ↦ ?_)
  rw [integral_graphChar_edgeResampleMeasure, mul_pow]
  have hpow : ((1 - (δ : ℝ)) ^ S.card) ^ 2 ≤ 1 := by
    have h1d0 : 0 ≤ 1 - (δ : ℝ) := sub_nonneg.mpr δ.property.2
    have h1d1 : 1 - (δ : ℝ) ≤ 1 := by linarith [δ.property.1]
    have hp1 : (1 - (δ : ℝ)) ^ S.card ≤ 1 := pow_le_one₀ h1d0 h1d1
    have hp0 : 0 ≤ (1 - (δ : ℝ)) ^ S.card := pow_nonneg h1d0 _
    nlinarith
  exact mul_le_of_le_one_left (sq_nonneg _) hpow

/-- $\delta$-edge resampling contracts the low-degree likelihood ratio norm:
$\|L_{\le D}(q, T_\delta(\nu))\|_{H_0} \le \|L_{\le D}(q, \nu)\|_{H_0}$. -/
theorem probNorm_lowDegreeLikelihoodRatio_edgeResample_le
    {V : Type*} [Fintype V] [DecidableEq V] {q : unitInterval} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (δ : unitInterval) (ν : Measure (SimpleGraph V)) [IsProbabilityMeasure ν] (D : ℕ) :
    probNorm (binomialRandomMeasure V q)
        (lowDegreeLikelihoodRatio q (edgeResampleMeasure q δ ν) D) ≤
      probNorm (binomialRandomMeasure V q) (lowDegreeLikelihoodRatio q ν D) := by
  rw [probNorm_def, probNorm_def]
  exact Real.sqrt_le_sqrt (probNormSq_lowDegreeLikelihoodRatio_edgeResample_le hq δ ν D)

/-- Low-degree hardness is preserved by $\delta$-edge resampling. -/
theorem IsLowDegreeHard.edgeResample {q : ℕ → unitInterval}
    (hq : ∀ᶠ n in Filter.atTop, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (δ : unitInterval) {ν : ∀ n : ℕ, Measure (SimpleGraph (Fin n))}
    (hProb : ∀ᶠ n in Filter.atTop, IsProbabilityMeasure (ν n))
    {D : ℕ → ℕ} (h : IsLowDegreeHard q ν D) :
    IsLowDegreeHard q (fun n ↦ edgeResampleMeasure (q n) δ (ν n)) D := by
  rcases h with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  filter_upwards [hq, hProb, hC] with n hqn _ hnC
  exact (probNorm_lowDegreeLikelihoodRatio_edgeResample_le hqn δ (ν n) (D n)).trans hnC

end VertexPermAndEdgeResampling

/-! ### 3. Hopkins's Low-Degree Conjecture -/

section HopkinsConjecture

/-- **Hopkins's Low-Degree Conjecture** (Samuel B. Hopkins, *Statistical Inference and the Sum of
Squares Method*, Ph.D. thesis, Cornell University, 2018, Conjecture 2.2.4): if `μₙ = G(n, qₙ)` is
the Erdős–Rényi null measure with `qₙ ∈ (0, 1)`, `νₙ` is a vertex-permutation-invariant family of
probability measures on `n`-vertex simple graphs, and for some `ε > 0` and degree schedule
`D(n) ≥ (log n)^{1 + ε}` the low-degree likelihood ratio norm `‖L_{≤ D(n)}(qₙ, νₙ)‖_{H₀}`
remains bounded as `n → ∞`, then for every constant edge-resampling noise rate `δ ∈ (0, 1)` no
polynomial-time randomized algorithm achieves strong detection between `μₙ` and `T_δ(νₙ)`. -/
def HopkinsLowDegreeConjecture : Prop :=
  ∀ (q : ℕ → unitInterval) (ν : ∀ n : ℕ, Measure (SimpleGraph (Fin n)))
    (δ : unitInterval) (D : ℕ → ℕ),
    (∀ n, IsProbabilityMeasure (ν n)) →
    (∀ n, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1) →
    (δ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 →
    (∀ n, IsVertexPermInvariant (ν n)) →
    (∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, (Real.log (n : ℝ)) ^ (1 + ε) ≤ (D n : ℝ)) →
    IsLowDegreeHard q ν D →
      ¬ HasPolyTimeStrongDetector (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ edgeResampleMeasure (q n) δ (ν n))

/-- Definitional unfolding of `SimpleGraph.HopkinsLowDegreeConjecture`. -/
lemma hopkinsLowDegreeConjecture_def :
    HopkinsLowDegreeConjecture =
      (∀ (q : ℕ → unitInterval) (ν : ∀ n : ℕ, Measure (SimpleGraph (Fin n)))
        (δ : unitInterval) (D : ℕ → ℕ),
        (∀ n, IsProbabilityMeasure (ν n)) →
        (∀ n, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1) →
        (δ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 →
        (∀ n, IsVertexPermInvariant (ν n)) →
        (∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, (Real.log (n : ℝ)) ^ (1 + ε) ≤ (D n : ℝ)) →
        IsLowDegreeHard q ν D →
          ¬ HasPolyTimeStrongDetector (fun n ↦ binomialRandomMeasure (Fin n) (q n))
            (fun n ↦ edgeResampleMeasure (q n) δ (ν n))) := rfl

/-- Equivalence characterization of `SimpleGraph.HopkinsLowDegreeConjecture`. -/
lemma hopkinsLowDegreeConjecture_iff :
    HopkinsLowDegreeConjecture ↔
      (∀ (q : ℕ → unitInterval) (ν : ∀ n : ℕ, Measure (SimpleGraph (Fin n)))
        (δ : unitInterval) (D : ℕ → ℕ),
        (∀ n, IsProbabilityMeasure (ν n)) →
        (∀ n, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1) →
        (δ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 →
        (∀ n, IsVertexPermInvariant (ν n)) →
        (∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, (Real.log (n : ℝ)) ^ (1 + ε) ≤ (D n : ℝ)) →
        IsLowDegreeHard q ν D →
          ¬ HasPolyTimeStrongDetector (fun n ↦ binomialRandomMeasure (Fin n) (q n))
            (fun n ↦ edgeResampleMeasure (q n) δ (ν n))) := Iff.rfl

/-- Conditional consequence of `HopkinsLowDegreeConjecture` for deterministic polynomial-time
strong detectors. -/
theorem HopkinsLowDegreeConjecture.not_hasDetPolyTimeStrongDetector
    (hConj : HopkinsLowDegreeConjecture)
    {q : ℕ → unitInterval} {ν : ∀ n : ℕ, Measure (SimpleGraph (Fin n))}
    {δ : unitInterval} {D : ℕ → ℕ}
    (hProb : ∀ n, IsProbabilityMeasure (ν n))
    (hq : ∀ n, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : (δ : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hInv : ∀ n, IsVertexPermInvariant (ν n))
    (hDeg : ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, (Real.log (n : ℝ)) ^ (1 + ε) ≤ (D n : ℝ))
    (hHard : IsLowDegreeHard q ν D) :
    ¬ HasDetPolyTimeStrongDetector (fun n ↦ binomialRandomMeasure (Fin n) (q n))
      (fun n ↦ edgeResampleMeasure (q n) δ (ν n)) := fun hDet ↦
  hConj q ν δ D hProb hq hδ hInv hDeg hHard
    (hDet.hasPolyTimeStrongDetector (Filter.Eventually.of_forall fun _ ↦ inferInstance))

/-- Eventual-hypothesis adapter for `HopkinsLowDegreeConjecture`: probability-measure, interior
density `(q n) ∈ (0, 1)`, and permutation-invariance hypotheses need only hold eventually as
`n → ∞`. -/
theorem HopkinsLowDegreeConjecture.of_eventually
    (hConj : HopkinsLowDegreeConjecture)
    {q : ℕ → unitInterval} {ν : ∀ n : ℕ, Measure (SimpleGraph (Fin n))}
    {δ : unitInterval} {D : ℕ → ℕ}
    (hProb : ∀ᶠ n in Filter.atTop, IsProbabilityMeasure (ν n))
    (hq : ∀ᶠ n in Filter.atTop, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : (δ : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hInv : ∀ᶠ n in Filter.atTop, IsVertexPermInvariant (ν n))
    (hDeg : ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, (Real.log (n : ℝ)) ^ (1 + ε) ≤ (D n : ℝ))
    (hHard : IsLowDegreeHard q ν D) :
    ¬ HasPolyTimeStrongDetector (fun n ↦ binomialRandomMeasure (Fin n) (q n))
      (fun n ↦ edgeResampleMeasure (q n) δ (ν n)) := by
  classical
  have hAll : ∀ᶠ n in Filter.atTop,
      IsProbabilityMeasure (ν n) ∧ (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ IsVertexPermInvariant (ν n) :=
    hProb.and (hq.and hInv)
  rcases Filter.eventually_atTop.mp hAll with ⟨N₀, hN₀⟩
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let q' : ℕ → unitInterval := fun n ↦ if n < N₀ then half else q n
  let ν' : ∀ n : ℕ, Measure (SimpleGraph (Fin n)) := fun n ↦
    if _ : n < N₀ then binomialRandomMeasure (Fin n) half else ν n
  have hProb' : ∀ n, IsProbabilityMeasure (ν' n) := fun n ↦ by
    dsimp only [ν']
    split_ifs with h
    · infer_instance
    · exact (hN₀ n (not_lt.mp h)).1
  have hq' : ∀ n, (q' n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    dsimp only [q']
    split_ifs with h
    · constructor <;> norm_num [half]
    · exact (hN₀ n (not_lt.mp h)).2.1
  have hInv' : ∀ n, IsVertexPermInvariant (ν' n) := fun n ↦ by
    dsimp only [ν']
    split_ifs with h
    · exact isVertexPermInvariant_binomialRandomMeasure half
    · exact (hN₀ n (not_lt.mp h)).2.2
  have hHard' : IsLowDegreeHard q' ν' D := by
    rcases hHard with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop N₀, hC] with n hn hCn
    have hqn : q' n = q n := by simp [q', not_lt.mpr hn]
    have hνn : ν' n = ν n := by simp [ν', not_lt.mpr hn]
    rwa [hqn, hνn]
  have hNot' := hConj q' ν' δ D hProb' hq' hδ hInv' hDeg hHard'
  have hμEv : ∀ᶠ n in Filter.atTop,
      binomialRandomMeasure (Fin n) (q' n) = binomialRandomMeasure (Fin n) (q n) := by
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    simp [q', not_lt.mpr hn]
  have hνEv : ∀ᶠ n in Filter.atTop,
      edgeResampleMeasure (q' n) δ (ν' n) = edgeResampleMeasure (q n) δ (ν n) := by
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    have hqn : q' n = q n := by simp [q', not_lt.mpr hn]
    have hνn : ν' n = ν n := by simp [ν', not_lt.mpr hn]
    rw [hqn, hνn]
  rwa [HasPolyTimeStrongDetector.congr_eventually hμEv hνEv] at hNot'

/-- **Stationary base case of Hopkins's Conjecture** (under standard Lean axioms): setting
`ν n = binomialRandomMeasure (Fin n) (q n)` satisfies `IsLowDegreeHard q ν D` (with norm identically
`1`) and unconditionally has no polynomial-time strong detector against `edgeResampleMeasure`. -/
theorem hopkinsLowDegreeConjecture_binomialRandomMeasure
    (q : ℕ → unitInterval) (hq : ∀ n, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (δ : unitInterval) (D : ℕ → ℕ) :
    IsLowDegreeHard q (fun n ↦ binomialRandomMeasure (Fin n) (q n)) D ∧
      ¬ HasPolyTimeStrongDetector (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ edgeResampleMeasure (q n) δ (binomialRandomMeasure (Fin n) (q n))) := by
  refine ⟨⟨1, Filter.Eventually.of_forall fun n ↦ ?_⟩, ?_⟩
  · rw [probNorm_lowDegreeLikelihoodRatio_self (hq n)]
  · refine not_hasPolyTimeStrongDetector_self
      (Filter.Eventually.of_forall fun _ ↦ inferInstance)
      (Filter.Eventually.of_forall fun n ↦ (edgeResampleMeasure_binomialRandomMeasure (q n) δ).symm)

end HopkinsConjecture

end SimpleGraph
