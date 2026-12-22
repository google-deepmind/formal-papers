module

public import PaperLib.Probability.SpinGlassConformalKPZ.CardyCrossRatio
public import PaperLib.Probability.SpinGlassConformalKPZ.LoewnerHull
public import PaperLib.Probability.SpinGlassConformalKPZ.SmirnovCardy
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Data.Int.Interval
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Critical Triangular Site Percolation and Dobrushin Planar Ising Interfaces

Under standard Lean axioms, discrete lattice structures, probability laws, Hausdorff domain and
quad approximations,
crossing events, and exploration / domain-wall interfaces for:
1. critical Bernoulli site percolation ($p_c = 1/2$) on the rescaled triangular lattice
   $\delta \mathbb{T}_{\mathrm{tri}}$ (reusing `triangularEmbed` and `triangularVoronoiCell` from
   `SmirnovCardy`), and
2. the critical planar Dobrushin ferromagnetic Ising model
   ($\beta_c = \frac{1}{2}\log(1 + \sqrt{2})$, $\sinh(2\beta_c) = 1$) on $\delta \mathbb{Z}^2$
   (reusing `isingSpin` and `isingGibbsMeasure` from `IsingModel`).

Publicly re-exports `CardyCrossRatio` (topological quads, conformal cross-ratios, Cardy
Schwarz–Christoffel ratio, Cardy triangle maps, curve reparametrization metric, and polygonal walk
interpolation).

## Main declarations

* **Triangular percolation & interfaces**: `rescaledTriangularLattice`,
  `mem_rescaledTriangularLattice_iff`, `zero_mem_rescaledTriangularLattice`,
  `exists_rescaledTriangularLattice_dist_le`, `finite_rescaledTriangularLattice_inter_closedBall`,
  `IsCriticalSitePercolationLaw`, `exists_isCriticalSitePercolationLaw`,
  `not_isCriticalSitePercolationLaw_const`, `HasOpenPlusClusterCrossing`,
  `hasOpenPlusClusterCrossing_zero_one`, `not_hasOpenPlusClusterCrossing_allMinus`,
  `pathStepMidpoint`, `IsPercolationExplorationInterface`,
  `isPercolationExplorationInterface_of_spin_zero_one`,
  `exists_isPercolationExplorationInterface_zero_one`,
  `not_isPercolationExplorationInterface_nil`, `extendTriangularSiteConfig`,
  `extendPinnedPercolationConfig`, `jordanBoundaryArc`, `triIntBoundary`,
  `IsHexPercolationDomainApprox`,
  `isHexPercolationDomainApprox_unitDisc`, `not_isHexPercolationDomainApprox_empty`,
  `not_isHexPercolationDomainApprox_empty_plusArc`,
  `not_isHexPercolationDomainApprox_singleton_zero`, `IsHexPercolationQuadApprox`,
  `isHexPercolationQuadApprox_unitDisc`, `not_isHexPercolationQuadApprox_empty`,
  `not_isHexPercolationQuadApprox_empty_arcAB`, `not_isHexPercolationQuadApprox_singleton_zero`.
* **Critical planar Dobrushin Ising model & interfaces**: `isingCriticalBeta`,
  `isingCriticalBeta_pos`, `sinh_two_mul_isingCriticalBeta`,
  `sinh_two_mul_ne_one_of_ne_isingCriticalBeta`, `squareLatticeNeighbors`, `squareLatticePoint`,
  `rescaledSquareLattice`, `squareExtBoundary`, `dobrushinBoundarySpinConfig`,
  `dobrushinCouplingMatrix`, `isFerromagnetic_dobrushinCouplingMatrix`, `dobrushinBoundaryField`,
  `dobrushinIsingMeasure`, `dobrushinIsingMeasure_zero_real_singleton`,
  `criticalDobrushinIsingMeasure`, `pastedDobrushinSpinConfig`, `IsIsingDomainWallInterface`,
  `isIsingDomainWallInterface_two_site`, `not_isIsingDomainWallInterface_nil`,
  `unitDiscSqFinset`, `IsDobrushinIsingDomainApprox`, `isDobrushinIsingDomainApprox_unitDisc`,
  `not_isDobrushinIsingDomainApprox_empty`, `not_isDobrushinIsingDomainApprox_empty_plusArc`,
  `not_isDobrushinIsingDomainApprox_singleton_zero`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Rescaled Triangular Lattice, Critical Site Percolation, and Exploration Interfaces -/

section TriangularPercolation

/-- Mesh-$\delta$ rescaled Eisenstein triangular lattice
$\delta \mathbb{T}_{\mathrm{tri}} \subseteq \mathbb{C}$ via `triangularEmbed`. -/
def rescaledTriangularLattice (δ : ℝ) : Set ℂ :=
  (fun v : ℤ × ℤ ↦ (δ : ℂ) * triangularEmbed v) '' Set.univ

theorem rescaledTriangularLattice_def (δ : ℝ) :
    rescaledTriangularLattice δ = (fun v : ℤ × ℤ ↦ (δ : ℂ) * triangularEmbed v) '' Set.univ := rfl

@[grind =]
theorem mem_rescaledTriangularLattice_iff (δ : ℝ) (z : ℂ) :
    z ∈ rescaledTriangularLattice δ ↔ ∃ v : ℤ × ℤ, (δ : ℂ) * triangularEmbed v = z := by
  simp [rescaledTriangularLattice_def]

/-- The origin belongs to `rescaledTriangularLattice δ` at every mesh $\delta \in \mathbb{R}$. -/
@[simp]
theorem zero_mem_rescaledTriangularLattice (δ : ℝ) : (0 : ℂ) ∈ rescaledTriangularLattice δ :=
  ⟨0, Set.mem_univ _, by simp⟩

/-- Every $z \in \mathbb{C}$ lies within Euclidean distance $\delta$ of a vertex of
`rescaledTriangularLattice δ` for $\delta > 0$. -/
theorem exists_rescaledTriangularLattice_dist_le {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    ∃ v ∈ rescaledTriangularLattice δ, dist z v ≤ δ := by
  have hz : z ∈ ⋃ u : ℤ × ℤ, triangularVoronoiCell δ u := by
    rw [iUnion_triangularVoronoiCell hδ]; trivial
  obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hz
  exact ⟨(δ : ℂ) * triangularEmbed u, ⟨u, Set.mem_univ _, rfl⟩,
    dist_le_of_mem_triangularVoronoiCell hδ hu⟩

/-- For $\delta > 0$, `rescaledTriangularLattice δ ∩ closedBall 0 R` is finite. -/
theorem finite_rescaledTriangularLattice_inter_closedBall {δ R : ℝ} (hδ : 0 < δ) :
    (rescaledTriangularLattice δ ∩ closedBall 0 R).Finite := by
  have hfin := finite_triangularVoronoiCell_inter_of_isBounded hδ
    (isBounded_closedBall (x := (0 : ℂ)) (r := R))
  refine (hfin.image (fun v : ℤ × ℤ ↦ (δ : ℂ) * triangularEmbed v)).subset ?_
  rintro z ⟨⟨v, _, rfl⟩, hzR⟩
  refine ⟨v, ⟨(δ : ℂ) * triangularEmbed v, ?_, hzR⟩, rfl⟩
  rw [mem_triangularVoronoiCell]; intro u; simp

/-- Critical $p_c = 1/2$ i.i.d. Bernoulli site percolation law on `rescaledTriangularLattice δ`. -/
def IsCriticalSitePercolationLaw {Ω : Type*} [MeasurableSpace Ω] (δ : ℝ) (P : Measure Ω)
    (η : rescaledTriangularLattice δ → Ω → Bool) : Prop :=
  IsProbabilityMeasure P ∧ (∀ v, AEMeasurable (η v) P) ∧
    (∀ v, P {ω | η v ω = true} = 1 / 2) ∧ iIndepFun η P

@[simp, grind =]
theorem isCriticalSitePercolationLaw_iff {Ω : Type*} [MeasurableSpace Ω] (δ : ℝ) (P : Measure Ω)
    (η : rescaledTriangularLattice δ → Ω → Bool) :
    IsCriticalSitePercolationLaw δ P η ↔
      IsProbabilityMeasure P ∧ (∀ v, AEMeasurable (η v) P) ∧
        (∀ v, P {ω | η v ω = true} = 1 / 2) ∧ iIndepFun η P := Iff.rfl

/-- Product-measure existence witness for `IsCriticalSitePercolationLaw` on
`rescaledTriangularLattice δ`. -/
theorem exists_isCriticalSitePercolationLaw (δ : ℝ) :
    ∃ P : Measure (rescaledTriangularLattice δ → Bool),
      IsCriticalSitePercolationLaw δ P (fun v ω ↦ ω v) := by
  have hsum : ∑ _ : Bool, (1 / 2 : ℝ≥0∞) = 1 := by
    simp [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  let p0 : PMF Bool := PMF.ofFintype (fun _ ↦ (1 / 2 : ℝ≥0∞)) hsum
  let μ0 : Measure Bool := p0.toMeasure
  refine ⟨Measure.infinitePi (fun _ : rescaledTriangularLattice δ ↦ μ0), inferInstance,
    fun v ↦ (measurable_pi_apply v).aemeasurable, fun v ↦ ?_,
    iIndepFun_infinitePi (P := fun _ ↦ μ0) (fun _ ↦ measurable_id)⟩
  have hm := congrArg (fun m : Measure Bool ↦ m ({true} : Set Bool))
    (Measure.infinitePi_map_eval (μ := fun _ : rescaledTriangularLattice δ ↦ μ0) v)
  rw [Measure.map_apply (measurable_pi_apply v) (MeasurableSet.singleton true)] at hm
  change Measure.infinitePi (fun _ : rescaledTriangularLattice δ ↦ μ0) {ω | ω v = true} =
    μ0 {true} at hm
  simpa [μ0, p0] using hm

/-- Negative witness: the constant all-open configuration never obeys
`IsCriticalSitePercolationLaw`. -/
theorem not_isCriticalSitePercolationLaw_const (δ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) : ¬ IsCriticalSitePercolationLaw δ P (fun _ _ ↦ true) := by
  rintro ⟨hP, _, hmarg, _⟩
  have hm : (1 : ℝ≥0∞) = 2⁻¹ := by
    simpa [hP.measure_univ] using hmarg ⟨0, zero_mem_rescaledTriangularLattice δ⟩
  have hmul := congrArg (fun x : ℝ≥0∞ ↦ (2 : ℝ≥0∞) * x) hm
  rw [mul_one, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top] at hmul
  exact (by norm_num : (2 : ℝ≥0∞) ≠ 1) hmul

/-- Open $+1$-cluster crossing event in $V \subseteq \delta\mathbb{T}_{\mathrm{tri}}$ from $A$ to
$C$. -/
def HasOpenPlusClusterCrossing (δ : ℝ) (V A C : Set ℂ) (η : ℂ → Bool) : Prop :=
  0 < δ ∧ ∃ γ : List ℂ, γ ≠ [] ∧ γ.headD 0 ∈ A ∧ γ.getLastD 0 ∈ C ∧
    (∀ v ∈ γ, v ∈ V ∧ η v = true) ∧ γ.IsChain (fun u v ↦ ‖u - v‖ = δ)

@[simp, grind =]
theorem hasOpenPlusClusterCrossing_iff (δ : ℝ) (V A C : Set ℂ) (η : ℂ → Bool) :
    HasOpenPlusClusterCrossing δ V A C η ↔
      0 < δ ∧ ∃ γ : List ℂ, γ ≠ [] ∧ γ.headD 0 ∈ A ∧ γ.getLastD 0 ∈ C ∧
        (∀ v ∈ γ, v ∈ V ∧ η v = true) ∧ γ.IsChain (fun u v ↦ ‖u - v‖ = δ) := Iff.rfl

/-- Positive witness: the unit step `[0, 1]` crosses `{0}` to `{1}` inside `{0, 1}` when all sites
are open. -/
theorem hasOpenPlusClusterCrossing_zero_one :
    HasOpenPlusClusterCrossing 1 {0, 1} {0} {1} (fun _ ↦ true) :=
  ⟨zero_lt_one, [0, 1], List.cons_ne_nil 0 [1], Set.mem_singleton 0, Set.mem_singleton 1,
    fun _ hv ↦ ⟨by simpa using hv, rfl⟩, by simp⟩

/-- Negative witness: the all-closed configuration never has an open $+1$-cluster crossing. -/
theorem not_hasOpenPlusClusterCrossing_allMinus (δ : ℝ) (V A C : Set ℂ) :
    ¬ HasOpenPlusClusterCrossing δ V A C (fun _ ↦ false) := by
  rintro ⟨_, γ, hne, _, _, hplus, _⟩
  rcases γ with _ | ⟨v, vs⟩
  · exact hne rfl
  · exact Bool.false_ne_true (hplus v List.mem_cons_self).2

/-- Midpoint $(\gamma_i + \gamma_{i+1}) / 2 \in \mathbb{C}$ of step $i$ along a polygonal walk
`γ : List ℂ` (defaulting out-of-range vertices to $0$). -/
def pathStepMidpoint (γ : List ℂ) (i : ℕ) : ℂ := (γ.getD i 0 + γ.getD (i + 1) 0) / 2

theorem pathStepMidpoint_def (γ : List ℂ) (i : ℕ) :
    pathStepMidpoint γ i = (γ.getD i 0 + γ.getD (i + 1) 0) / 2 := rfl

@[simp, grind =] theorem pathStepMidpoint_nil (i : ℕ) : pathStepMidpoint [] i = 0 := by
  simp [pathStepMidpoint_def]

@[simp, grind =] theorem pathStepMidpoint_cons_cons_zero (a b : ℂ) (γ : List ℂ) :
    pathStepMidpoint (a :: b :: γ) 0 = (a + b) / 2 := by simp [pathStepMidpoint_def]

@[simp, grind =] theorem pathStepMidpoint_cons_succ (a : ℂ) (γ : List ℂ) (i : ℕ) :
    pathStepMidpoint (a :: γ) (i + 1) = pathStepMidpoint γ i := by simp [pathStepMidpoint_def]

/-- Non-self-crossing hexagonal exploration interface from `a` to `b` separating $+1$ (`true`) on
the right and $-1$ (`false`) on the left across oriented dual hexagon edges. -/
def IsPercolationExplorationInterface (δ : ℝ) (V : Set ℂ) (a b : ℂ) (η : ℂ → Bool)
    (γ : List ℂ) : Prop :=
  0 < δ ∧ γ.Nodup ∧ γ ≠ [] ∧ γ.head? = some a ∧ γ.getLast? = some b ∧
    γ.IsChain (fun e₁ e₂ ↦ ‖e₁ - e₂‖ = δ / Real.sqrt 3) ∧
    ∀ i : Fin (γ.length - 1), ∃ vPlus vMinus : ℂ, vPlus ∈ V ∧ vMinus ∈ V ∧
      ‖vPlus - vMinus‖ = δ ∧ η vPlus = true ∧ η vMinus = false ∧
      pathStepMidpoint γ i.val = (vPlus + vMinus) / 2 ∧
      vMinus - vPlus = Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) * (γ.getD (i.val + 1) 0 - γ.getD i.val 0)

@[simp, grind =]
theorem isPercolationExplorationInterface_iff (δ : ℝ) (V : Set ℂ) (a b : ℂ) (η : ℂ → Bool)
    (γ : List ℂ) :
    IsPercolationExplorationInterface δ V a b η γ ↔
      0 < δ ∧ γ.Nodup ∧ γ ≠ [] ∧ γ.head? = some a ∧ γ.getLast? = some b ∧
        γ.IsChain (fun e₁ e₂ ↦ ‖e₁ - e₂‖ = δ / Real.sqrt 3) ∧
        ∀ i : Fin (γ.length - 1), ∃ vPlus vMinus : ℂ, vPlus ∈ V ∧ vMinus ∈ V ∧
          ‖vPlus - vMinus‖ = δ ∧ η vPlus = true ∧ η vMinus = false ∧
          pathStepMidpoint γ i.val = (vPlus + vMinus) / 2 ∧
          vMinus - vPlus =
            Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) * (γ.getD (i.val + 1) 0 - γ.getD i.val 0) := Iff.rfl

/-- Positive witness: when $\eta(0) = \mathrm{true}$ and $\eta(1) = \mathrm{false}$ on
$V = \{0, 1\}$, the downward dual hexagon edge from $\frac{1}{2} + \frac{i}{2\sqrt{3}}$ to
$\frac{1}{2} - \frac{i}{2\sqrt{3}}$ is a percolation exploration interface ($+1$ on the right,
$-1$ on the left). -/
theorem isPercolationExplorationInterface_of_spin_zero_one {η : ℂ → Bool}
    (h0 : η 0 = true) (h1 : η 1 = false) :
    IsPercolationExplorationInterface 1 ({0, 1} : Set ℂ)
      ((1 / 2 : ℂ) + ((1 / (2 * Real.sqrt 3) : ℝ) : ℂ) * I)
      ((1 / 2 : ℂ) - ((1 / (2 * Real.sqrt 3) : ℝ) : ℂ) * I) η
      [(1 / 2 : ℂ) + ((1 / (2 * Real.sqrt 3) : ℝ) : ℂ) * I,
       (1 / 2 : ℂ) - ((1 / (2 * Real.sqrt 3) : ℝ) : ℂ) * I] := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨zero_lt_one, ?_, List.cons_ne_nil _ _, rfl, rfl, ?_, fun i ↦ ?_⟩
  · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    intro h
    have hmul : ((1 / Real.sqrt 3 : ℝ) : ℂ) * I = 0 := by push_cast at h ⊢; linear_combination h
    rcases mul_eq_zero.mp hmul with hre | hI
    · exact (by positivity : (1 / Real.sqrt 3 : ℝ) ≠ 0) (Complex.ofReal_eq_zero.mp hre)
    · exact I_ne_zero hI
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    have hsub : ((1 / 2 : ℂ) + ((1 / (2 * Real.sqrt 3) : ℝ) : ℂ) * I) -
        ((1 / 2 : ℂ) - ((1 / (2 * Real.sqrt 3) : ℝ) : ℂ) * I) =
        ((1 / Real.sqrt 3 : ℝ) : ℂ) * I := by push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  · have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
    refine ⟨0, 1, Or.inl rfl, Or.inr rfl, by simp, h0, h1, by rw [hi]; simp, ?_⟩
    rw [hi]; simp only [List.getD_cons_zero, List.getD_cons_succ]
    have hs3ne : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs3.ne'
    push_cast; field_simp [hs3ne]; ring_nf; simp [Complex.I_sq]

/-- Unconditional existence witness for `IsPercolationExplorationInterface` on $V = \{0, 1\}$. -/
theorem exists_isPercolationExplorationInterface_zero_one :
    ∃ η : ℂ → Bool, IsPercolationExplorationInterface 1 ({0, 1} : Set ℂ)
      ((1 / 2 : ℂ) + ((1 / (2 * Real.sqrt 3) : ℝ) : ℂ) * I)
      ((1 / 2 : ℂ) - ((1 / (2 * Real.sqrt 3) : ℝ) : ℂ) * I) η
      [(1 / 2 : ℂ) + ((1 / (2 * Real.sqrt 3) : ℝ) : ℂ) * I,
       (1 / 2 : ℂ) - ((1 / (2 * Real.sqrt 3) : ℝ) : ℂ) * I] := by
  classical
  exact ⟨fun z ↦ decide (z = 0),
    isPercolationExplorationInterface_of_spin_zero_one (by simp) (by simp)⟩

/-- Negative witness: the empty walk is never a percolation exploration interface. -/
theorem not_isPercolationExplorationInterface_nil (δ : ℝ) (V : Set ℂ) (a b : ℂ) (η : ℂ → Bool) :
    ¬ IsPercolationExplorationInterface δ V a b η [] := by
  rintro ⟨_, _, hne, -⟩; exact hne rfl

/-- Extension of a site configuration on `rescaledTriangularLattice δ` to $\mathbb{C}$ by `false`
outside the lattice. -/
def extendTriangularSiteConfig (δ : ℝ) (η₀ : rescaledTriangularLattice δ → Bool) (z : ℂ) : Bool :=
  by classical exact if hz : z ∈ rescaledTriangularLattice δ then η₀ ⟨z, hz⟩ else false

theorem extendTriangularSiteConfig_def (δ : ℝ) (η₀ : rescaledTriangularLattice δ → Bool) (z : ℂ) :
    extendTriangularSiteConfig δ η₀ z =
      @dite _ (z ∈ rescaledTriangularLattice δ) (Classical.propDecidable _)
        (fun hz ↦ η₀ ⟨z, hz⟩) (fun _ ↦ false) := rfl

@[simp, grind =]
theorem extendTriangularSiteConfig_of_mem (δ : ℝ) (η₀ : rescaledTriangularLattice δ → Bool)
    {z : ℂ} (hz : z ∈ rescaledTriangularLattice δ) :
    extendTriangularSiteConfig δ η₀ z = η₀ ⟨z, hz⟩ := by simp [extendTriangularSiteConfig_def, hz]

@[simp, grind =]
theorem extendTriangularSiteConfig_of_notMem (δ : ℝ) (η₀ : rescaledTriangularLattice δ → Bool)
    {z : ℂ} (hz : z ∉ rescaledTriangularLattice δ) :
    extendTriangularSiteConfig δ η₀ z = false := by simp [extendTriangularSiteConfig_def, hz]

/-- Dobrushin-pinned percolation configuration on $\mathbb{C}$: pinned to `true` on `plusArc`,
`false` on `minusArc`, and equal to `extendTriangularSiteConfig δ η₀` elsewhere. -/
def extendPinnedPercolationConfig (δ : ℝ) (plusArc minusArc : Set ℂ)
    (η₀ : rescaledTriangularLattice δ → Bool) (z : ℂ) : Bool := by
  classical
  exact if z ∈ plusArc then true else if z ∈ minusArc then false else
    extendTriangularSiteConfig δ η₀ z

theorem extendPinnedPercolationConfig_def (δ : ℝ) (plusArc minusArc : Set ℂ)
    (η₀ : rescaledTriangularLattice δ → Bool) (z : ℂ) :
    extendPinnedPercolationConfig δ plusArc minusArc η₀ z =
      @ite _ (z ∈ plusArc) (Classical.propDecidable _) true
        (@ite _ (z ∈ minusArc) (Classical.propDecidable _) false
          (extendTriangularSiteConfig δ η₀ z)) := rfl

@[simp, grind =]
theorem extendPinnedPercolationConfig_of_mem_plusArc (δ : ℝ) {plusArc minusArc : Set ℂ}
    (η₀ : rescaledTriangularLattice δ → Bool) {z : ℂ} (hz : z ∈ plusArc) :
    extendPinnedPercolationConfig δ plusArc minusArc η₀ z = true := by
  simp [extendPinnedPercolationConfig_def, hz]

@[simp]
theorem extendPinnedPercolationConfig_of_mem_minusArc (δ : ℝ) {plusArc minusArc : Set ℂ}
    (hd : Disjoint plusArc minusArc) (η₀ : rescaledTriangularLattice δ → Bool) {z : ℂ}
    (hz : z ∈ minusArc) : extendPinnedPercolationConfig δ plusArc minusArc η₀ z = false := by
  simp [extendPinnedPercolationConfig_def, Set.disjoint_right.mp hd hz, hz]

@[simp, grind =]
theorem extendPinnedPercolationConfig_of_notMem (δ : ℝ) {plusArc minusArc : Set ℂ}
    (η₀ : rescaledTriangularLattice δ → Bool) {z : ℂ} (hp : z ∉ plusArc) (hm : z ∉ minusArc) :
    extendPinnedPercolationConfig δ plusArc minusArc η₀ z =
      extendTriangularSiteConfig δ η₀ z := by simp [extendPinnedPercolationConfig_def, hp, hm]

end TriangularPercolation

/-! ### 2. Carathéodory Boundary Arcs and Hexagonal Domain / Quad Approximations -/

section HexApproximations

/-- Closed boundary arc $\varphi(\{e^{i\theta} : \theta \in [\theta_1, \theta_2]\})$ of a Jordan
domain parameterized from $\overline{\mathbb{D}}$. -/
def jordanBoundaryArc (φ : ℂ → ℂ) (θ₁ θ₂ : ℝ) : Set ℂ :=
  φ '' ((fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * I)) '' Icc θ₁ θ₂)

theorem jordanBoundaryArc_def (φ : ℂ → ℂ) (θ₁ θ₂ : ℝ) :
    jordanBoundaryArc φ θ₁ θ₂ =
      φ '' ((fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * I)) '' Icc θ₁ θ₂) := rfl

@[simp, grind =]
theorem mem_jordanBoundaryArc_iff {φ : ℂ → ℂ} {θ₁ θ₂ : ℝ} {z : ℂ} :
    z ∈ jordanBoundaryArc φ θ₁ θ₂ ↔
      ∃ θ ∈ Icc θ₁ θ₂, φ (Complex.exp ((θ : ℂ) * I)) = z := by
  simp [jordanBoundaryArc_def]

/-- Points on the upper closed unit semicircle lie in `jordanBoundaryArc id 0 Real.pi`. -/
theorem mem_jordanBoundaryArc_id_upper {w : ℂ} (hn : ‖w‖ = 1) (him : 0 ≤ w.im) :
    w ∈ jordanBoundaryArc id 0 Real.pi :=
  mem_jordanBoundaryArc_iff.mpr ⟨w.arg, ⟨Complex.arg_nonneg_iff.mpr him,
    (Complex.arg_mem_Ioc w).2⟩, by simpa [hn] using Complex.norm_mul_exp_arg_mul_I w⟩

/-- Points on the lower closed unit semicircle lie in `jordanBoundaryArc id (-Real.pi) 0`. -/
theorem mem_jordanBoundaryArc_id_lower {w : ℂ} (hn : ‖w‖ = 1) (him : w.im ≤ 0) :
    w ∈ jordanBoundaryArc id (-Real.pi) 0 := by
  obtain ⟨θ, ⟨h0, hpi⟩, hθ⟩ := mem_jordanBoundaryArc_iff.mp <|
    mem_jordanBoundaryArc_id_upper (w := starRingEnd ℂ w) (by simpa using hn) (by simp [him])
  exact mem_jordanBoundaryArc_iff.mpr ⟨-θ, ⟨by linarith, by linarith⟩,
    by simpa [← Complex.exp_conj] using congrArg (starRingEnd ℂ) hθ⟩

private lemma exp_ofReal_mul_I_im_nonpos {θ : ℝ} (hθ : θ ∈ Icc (-Real.pi) 0) :
    (Complex.exp ((θ : ℂ) * I)).im ≤ 0 := by
  rw [Complex.exp_ofReal_mul_I_im, ← neg_nonneg, ← Real.sin_neg]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.2]) (by linarith [hθ.1])

private lemma exp_ofReal_mul_I_im_nonneg {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    0 ≤ (Complex.exp ((θ : ℂ) * I)).im :=
  Complex.exp_ofReal_mul_I_im θ ▸ Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2

private lemma tendsto_hausdorffDist_of_eventually_le {A : ℝ → Set ℂ} {B : Set ℂ} {C r : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C)
    (h1 : ∀ δ ∈ Ioo 0 r, ∀ x ∈ A δ, ∃ y ∈ B, dist x y ≤ C * δ)
    (h2 : ∀ δ ∈ Ioo 0 r, ∀ y ∈ B, ∃ x ∈ A δ, dist y x ≤ C * δ) :
    Tendsto (fun δ ↦ hausdorffDist (A δ) B) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun δ : ℝ ↦ C * δ) := continuous_const.mul continuous_id
  have ht : Tendsto (fun δ : ℝ ↦ C * δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦ hausdorffDist_nonneg) ?_ ht
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ
  exact hausdorffDist_le_of_mem_dist (mul_nonneg hC hδ.1.le) (h1 δ hδ) (h2 δ hδ)

private lemma tendsto_hausdorffDist_unitDisc {L : ℝ → Set ℂ}
    (hdense : ∀ δ > 0, ∀ z : ℂ, ∃ v ∈ L δ, dist z v ≤ 2 * δ) :
    Tendsto (fun δ ↦ hausdorffDist (L δ ∩ closedBall 0 1) (closure (ball (0 : ℂ) 1)))
      (𝓝[>] 0) (𝓝 0) := by
  rw [closure_ball (0 : ℂ) one_ne_zero]
  refine tendsto_hausdorffDist_of_eventually_le (r := 1 / 4) (C := 4) (by positivity)
    (by positivity) (fun δ hδ x hx ↦ ⟨x, hx.2, by simp [hδ.1.le]⟩)
    fun δ ⟨hδ, hδ4⟩ y hy ↦ ?_
  have hy1 : ‖y‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hy
  let z : ℂ := ((1 - 2 * δ : ℝ) : ℂ) * y
  have hz_norm : ‖z‖ ≤ 1 - 2 * δ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by linarith) hy1
  obtain ⟨v, hv, hzv⟩ := hdense δ hδ z
  have hv_ball : v ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall, dist_zero_right]
    have h := norm_le_insert' v z; rw [← dist_eq_norm, dist_comm] at h; linarith
  have hyz : dist y z ≤ 2 * δ := by
    rw [dist_eq_norm, show y - z = ((2 * δ : ℝ) : ℂ) * y by dsimp [z]; push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hy1
  exact ⟨v, ⟨hv, hv_ball⟩, (dist_triangle y z v).trans (by linarith)⟩

private lemma exists_mem_arcShell (L : ℝ → Set ℂ) (B P : Set ℂ) (u w : ℂ) (δ : ℝ)
    (hdense : ∀ r : ℝ, 0 < r → ∀ z : ℂ, ∃ v ∈ L r, dist z v ≤ 2 * r)
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 8)) (hu : ‖u‖ = 1) (hwB : w ∈ B) (hw : ‖w‖ = 1)
    (hP : ∀ v : ℂ, |(1 - 6 * δ) * w.re + 3 * δ * u.re - v.re| ≤ 2 * δ →
      |(1 - 6 * δ) * w.im + 3 * δ * u.im - v.im| ≤ 2 * δ → v ∈ P) :
    ∃ v ∈ L δ ∩ closedBall (0 : ℂ) 1, (∃ y ∈ B, dist v y ≤ 11 * δ) ∧ v ∈ P ∧ dist w v ≤ 11 * δ := by
  let z : ℂ := ((1 - 6 * δ : ℝ) : ℂ) * w + ((3 * δ : ℝ) : ℂ) * u
  have hsc (c : ℝ) (x : ℂ) (hx : ‖x‖ = 1) : ‖(c : ℂ) * x‖ = |c| := by
    rw [norm_mul, Complex.norm_real, hx, mul_one, Real.norm_eq_abs]
  have hz_norm : ‖z‖ ≤ 1 - 3 * δ := (norm_add_le _ _).trans <| by
    rw [hsc _ _ hw, hsc _ _ hu, abs_of_nonneg (by linarith [hδ.2]), abs_of_pos (by linarith [hδ.1])]
    linarith
  have hzw : dist w z ≤ 9 * δ := by
    rw [dist_comm, dist_eq_norm, show z - w = ((-6 * δ : ℝ) : ℂ) * w + ((3 * δ : ℝ) : ℂ) * u by
      dsimp only [z]; push_cast; ring]
    exact (norm_add_le _ _).trans <| by
      rw [hsc _ _ hw, hsc _ _ hu, abs_of_neg (by linarith [hδ.1]), abs_of_pos (by linarith [hδ.1])]
      linarith
  obtain ⟨v, hvL, hzv⟩ := hdense δ hδ.1 z
  have hv_ball : v ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall, dist_zero_right]
    have h : ‖v‖ - ‖z‖ ≤ dist z v := by rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le v z
    linarith [hδ.1]
  have hd : dist w v ≤ 11 * δ := (dist_triangle w z v).trans (by linarith)
  have hre : |(1 - 6 * δ) * w.re + 3 * δ * u.re - v.re| ≤ 2 * δ := by
    simpa only [z, sub_re, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] using
      (Complex.abs_re_le_norm (z - v)).trans (dist_eq_norm z v ▸ hzv)
  have him : |(1 - 6 * δ) * w.im + 3 * δ * u.im - v.im| ≤ 2 * δ := by
    simpa only [z, sub_im, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] using
      (Complex.abs_im_le_norm (z - v)).trans (dist_eq_norm z v ▸ hzv)
  exact ⟨v, ⟨hvL, hv_ball⟩, ⟨w, hwB, dist_comm w v ▸ hd⟩, hP v hre him, hd⟩

private lemma triArcShell_nonempty_and_tendsto {θ₁ θ₂ : ℝ} (hθ₁₂ : θ₁ ≤ θ₂)
    {P : ℂ → Prop} {u : ℂ} (hu : ‖u‖ = 1)
    (hP : ∀ δ ∈ Ioo (0 : ℝ) (1 / 8), ∀ θ ∈ Icc θ₁ θ₂, ∀ v : ℂ,
      |(1 - 6 * δ) * (Complex.exp ((θ : ℂ) * I)).re + 3 * δ * u.re - v.re| ≤ 2 * δ →
      |(1 - 6 * δ) * (Complex.exp ((θ : ℂ) * I)).im + 3 * δ * u.im - v.im| ≤ 2 * δ → P v) :
    let A : ℝ → Set ℂ := fun δ ↦ {v : ℂ | v ∈ rescaledTriangularLattice δ ∩ closedBall 0 1 ∧
      (∃ w ∈ jordanBoundaryArc id θ₁ θ₂, dist v w ≤ 11 * δ) ∧ P v}
    (∀ᶠ δ in 𝓝[>] 0, (A δ).Nonempty) ∧
      Tendsto (fun δ ↦ hausdorffDist (A δ) (jordanBoundaryArc id θ₁ θ₂)) (𝓝[>] 0) (𝓝 0) := by
  intro A
  have hdense : ∀ r : ℝ, 0 < r → ∀ z : ℂ, ∃ v ∈ rescaledTriangularLattice r, dist z v ≤ 2 * r :=
    fun r hr z ↦ let ⟨v, hv, hd⟩ := exists_rescaledTriangularLattice_dist_le hr z
      ⟨v, hv, hd.trans (by linarith)⟩
  have hcov : ∀ δ ∈ Ioo (0 : ℝ) (1 / 8), ∀ w ∈ jordanBoundaryArc id θ₁ θ₂,
      ∃ v ∈ A δ, dist w v ≤ 11 * δ := fun δ hδ w hw ↦ by
    obtain ⟨θ, hθ, rfl⟩ := mem_jordanBoundaryArc_iff.mp hw
    obtain ⟨v, hvL, hwv, hvp, hd⟩ := exists_mem_arcShell rescaledTriangularLattice
      (jordanBoundaryArc id θ₁ θ₂) {x : ℂ | P x} u (Complex.exp ((θ : ℂ) * I)) δ
      hdense hδ hu hw (Complex.norm_exp_ofReal_mul_I θ) (hP δ hδ θ hθ)
    exact ⟨v, ⟨hvL, hwv, hvp⟩, hd⟩
  refine ⟨?_, tendsto_hausdorffDist_of_eventually_le (r := 1 / 8) (C := 11) (by positivity)
    (by positivity) (fun _ _ _ h ↦ h.2.1) hcov⟩
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 8)] with δ hδ
  obtain ⟨v, hv, _⟩ := hcov δ hδ (Complex.exp ((θ₁ : ℂ) * I))
    (mem_jordanBoundaryArc_iff.mpr ⟨θ₁, ⟨le_rfl, hθ₁₂⟩, rfl⟩)
  exact ⟨v, hv⟩

private lemma not_tendsto_hausdorffDist_singleton {D : Set ℂ} {φ : ℂ → ℂ} (z₀ : ℂ)
    (hcont : ContinuousOn φ (closedBall 0 1)) (hbij : BijOn φ (closedBall 0 1) (closure D)) :
    ¬ Tendsto (fun _ : ℝ ↦ hausdorffDist ({z₀} : Set ℂ) (closure D)) (𝓝[>] 0) (𝓝 0) := fun ht ↦ by
  have h0m : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have h1m : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp [mem_closedBall]
  have hfin : hausdorffEDist ({z₀} : Set ℂ) (closure D) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (singleton_nonempty z₀) ⟨φ 0, hbij.mapsTo h0m⟩
      Bornology.isBounded_singleton
      (hbij.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hcont).isBounded
  have heq : ({z₀} : Set ℂ) = closure D := by
    simpa [closure_singleton, closure_closure] using
      (hausdorffDist_zero_iff_closure_eq_closure hfin).mp (tendsto_const_nhds_iff.mp ht)
  exact zero_ne_one (hbij.injOn h0m h1m ((mem_singleton_iff.mp (heq.symm ▸ hbij.mapsTo h0m)).trans
    (mem_singleton_iff.mp (heq.symm ▸ hbij.mapsTo h1m)).symm))

/-- Discrete interior boundary of a finite triangular-lattice vertex set
$V \subseteq \delta\Lambda_{\mathrm{tri}}$: sites in $V$ having at least one nearest lattice
neighbor outside $V$. -/
def triIntBoundary (δ : ℝ) (V : Set ℂ) : Set ℂ :=
  {v ∈ V | ∃ w ∈ rescaledTriangularLattice δ, ‖v - w‖ = δ ∧ w ∉ V}

theorem triIntBoundary_def (δ : ℝ) (V : Set ℂ) :
    triIntBoundary δ V = {v ∈ V | ∃ w ∈ rescaledTriangularLattice δ, ‖v - w‖ = δ ∧ w ∉ V} := rfl

@[simp, grind =] theorem mem_triIntBoundary_iff {δ : ℝ} {V : Set ℂ} {v : ℂ} :
    v ∈ triIntBoundary δ V ↔
      v ∈ V ∧ ∃ w ∈ rescaledTriangularLattice δ, ‖v - w‖ = δ ∧ w ∉ V := Iff.rfl

private lemma sin_ge_of_mem_Icc_sub_pi {r x : ℝ} (hr : 0 < r) (hlo : r ≤ x)
    (hhi : x ≤ Real.pi - r) : Real.sin r ≤ Real.sin x := by
  rcases le_total x (Real.pi / 2) with hx | hx
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hx hlo
  · rw [← Real.sin_pi_sub x]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
      (by linarith)

private lemma tendstoUniformlyOn_const_id (s : Set ℂ) :
    TendstoUniformlyOn (fun _ : ℝ ↦ (id : ℂ → ℂ)) id (𝓝[>] 0) s :=
  Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa using hε

private lemma unitDisc_arc_eventually_coord {θ₁ θ₂ : ℝ} (hθ₁₂ : θ₂ - θ₁ ≤ Real.pi)
    {coord : ℂ → ℝ} (hcoord : ∀ z : ℂ, |coord z| ≤ ‖z‖)
    (hsub : ∀ x y : ℂ, coord (x - y) = coord x - coord y)
    (hsin : ∀ r > 0, ∀ θ ∈ Icc (θ₁ + r) (θ₂ - r), Real.sin r ≤ coord (Complex.exp ((θ : ℂ) * I)))
    (r : ℝ) (hr : 0 < r) (hgap : θ₁ + r < θ₂ - r) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ z : ℂ,
      (∃ w ∈ jordanBoundaryArc id (θ₁ + r) (θ₂ - r), dist z w ≤ 2 * δ) → 0 < coord z := by
  have hspos : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr (by linarith)
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.sin r / 4)] with δ ⟨_, hδs⟩ z
    ⟨w, hw, hdw⟩
  obtain ⟨θ, hθ, rfl⟩ := mem_jordanBoundaryArc_iff.mp hw
  have hle : |coord z - coord (Complex.exp ((θ : ℂ) * I))| ≤ 2 * δ := by
    rw [← hsub]; exact (hcoord _).trans (dist_eq_norm z _ ▸ hdw)
  linarith [(abs_le.mp hle).1, hsin r hr θ hθ]

private lemma unitDisc_lower_arc_im_neg {r : ℝ} (hr : 0 < r) (hgap : -Real.pi + r < 0 - r) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ z : ℂ,
      (∃ w ∈ jordanBoundaryArc id (-Real.pi + r) (0 - r), dist z w ≤ 2 * δ) → z.im < 0 :=
  (unitDisc_arc_eventually_coord (θ₁ := -Real.pi) (θ₂ := 0) (by linarith)
    (coord := fun z ↦ -z.im) (fun z ↦ by simpa using Complex.abs_im_le_norm z)
    (fun x y ↦ by simp; ring) (fun r' hr' θ hθ ↦ by
      rw [Complex.exp_ofReal_mul_I_im, ← Real.sin_neg]
      exact sin_ge_of_mem_Icc_sub_pi hr' (by linarith [hθ.2]) (by linarith [hθ.1]))
    r hr hgap).mono fun _ h z hw ↦ by linarith [h z hw]

private lemma unitDisc_upper_arc_im_pos {r : ℝ} (hr : 0 < r) (hgap : 0 + r < Real.pi - r) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ z : ℂ,
      (∃ w ∈ jordanBoundaryArc id (0 + r) (Real.pi - r), dist z w ≤ 2 * δ) → 0 < z.im :=
  unitDisc_arc_eventually_coord (θ₁ := 0) (θ₂ := Real.pi) (by linarith)
    (coord := fun z ↦ z.im) (fun z ↦ Complex.abs_im_le_norm z) (fun _ _ ↦ rfl)
    (fun r' hr' θ hθ ↦ by
      rw [Complex.exp_ofReal_mul_I_im]
      exact sin_ge_of_mem_Icc_sub_pi hr' (by linarith [hθ.1]) hθ.2) r hr hgap

private lemma triIntBoundary_mem_arcShell {θ₁ θ₂ r : ℝ} (hr : 0 < r) {P : ℂ → Prop}
    (hP : ∀ᶠ δ in 𝓝[>] 0, ∀ z : ℂ,
      (∃ w ∈ jordanBoundaryArc id (θ₁ + r) (θ₂ - r), dist z w ≤ 2 * δ) → P z) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ v ∈ triIntBoundary δ (rescaledTriangularLattice δ ∩ closedBall 0 1),
      (∃ w ∈ jordanBoundaryArc id (θ₁ + r) (θ₂ - r), dist v w ≤ 2 * δ) →
        v ∈ rescaledTriangularLattice δ ∩ closedBall 0 1 ∧
        (∃ w ∈ jordanBoundaryArc id θ₁ θ₂, dist v w ≤ 11 * δ) ∧ P v := by
  filter_upwards [hP, self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ) v hv ⟨w, hw, hdw⟩
  obtain ⟨θ, hθ, rfl⟩ := mem_jordanBoundaryArc_iff.mp hw
  exact ⟨hv.1, ⟨Complex.exp ((θ : ℂ) * I), mem_jordanBoundaryArc_iff.mpr
    ⟨θ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, rfl⟩, by dsimp at hdw; linarith⟩,
    hδ v ⟨_, hw, hdw⟩⟩

/-- Hexagonal-dual Dobrushin approximation $(V_\delta; \mathrm{plusArc}_\delta,
\mathrm{minusArc}_\delta; a^\delta, b^\delta)$ of $(D, a, b)$ via full-interior Jordan domain
approximations with uniform Carathéodory convergence, Hausdorff domain/arc convergence, and full
compact-subarc boundary coverage as $\delta \downarrow 0$. -/
def IsHexPercolationDomainApprox (D : Set ℂ) (a b : ℂ) (V plusArc minusArc : ℝ → Set ℂ)
    (aMesh bMesh : ℝ → ℂ) : Prop :=
  IsChordalDomain D a b ∧
    (∀ δ > 0, (V δ).Finite ∧ (V δ).Nonempty ∧ V δ ⊆ rescaledTriangularLattice δ ∧
      plusArc δ ⊆ V δ ∧ minusArc δ ⊆ V δ ∧ Disjoint (plusArc δ) (minusArc δ)) ∧
    (∀ᶠ δ in 𝓝[>] 0, (plusArc δ).Nonempty ∧ (minusArc δ).Nonempty) ∧
    Tendsto (fun δ ↦ hausdorffDist (V δ) (closure D)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto aMesh (𝓝[>] 0) (𝓝 a) ∧ Tendsto bMesh (𝓝[>] 0) (𝓝 b) ∧
    ∃ θ₁ θ₂ : ℝ, θ₁ < θ₂ ∧ θ₂ < θ₁ + 2 * Real.pi ∧
      ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 1) ∧ ContinuousOn φ (closedBall 0 1) ∧
        BijOn φ (ball 0 1) D ∧ BijOn φ (closedBall 0 1) (closure D) ∧
        φ (Complex.exp (θ₁ * I)) = a ∧ φ (Complex.exp (θ₂ * I)) = b ∧
        Tendsto (fun δ ↦ hausdorffDist (plusArc δ) (jordanBoundaryArc φ θ₁ θ₂)) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun δ ↦ hausdorffDist (minusArc δ) (jordanBoundaryArc φ θ₂ (θ₁ + 2 * Real.pi)))
          (𝓝[>] 0) (𝓝 0) ∧
        ∃ (D_δ : ℝ → Set ℂ) (ψ_δ : ℝ → ℂ → ℂ),
          (∀ᶠ δ in 𝓝[>] 0, DifferentiableOn ℂ (ψ_δ δ) (ball 0 1) ∧
            ContinuousOn (ψ_δ δ) (closedBall 0 1) ∧ BijOn (ψ_δ δ) (ball 0 1) (D_δ δ) ∧
            BijOn (ψ_δ δ) (closedBall 0 1) (closure (D_δ δ)) ∧
            V δ = rescaledTriangularLattice δ ∩ closure (D_δ δ)) ∧
          TendstoUniformlyOn ψ_δ φ (𝓝[>] 0) (closedBall 0 1) ∧
          (∀ r : ℝ, 0 < r → θ₁ + r < θ₂ - r → ∀ᶠ δ in 𝓝[>] 0, ∀ v ∈ triIntBoundary δ (V δ),
            (∃ w ∈ jordanBoundaryArc (ψ_δ δ) (θ₁ + r) (θ₂ - r), dist v w ≤ 2 * δ) →
            v ∈ plusArc δ) ∧
          (∀ r : ℝ, 0 < r → θ₂ + r < θ₁ + 2 * Real.pi - r → ∀ᶠ δ in 𝓝[>] 0,
            ∀ v ∈ triIntBoundary δ (V δ),
              (∃ w ∈ jordanBoundaryArc (ψ_δ δ) (θ₂ + r) (θ₁ + 2 * Real.pi - r),
                dist v w ≤ 2 * δ) → v ∈ minusArc δ)

@[simp, grind =]
theorem isHexPercolationDomainApprox_iff (D : Set ℂ) (a b : ℂ) (V plusArc minusArc : ℝ → Set ℂ)
    (aMesh bMesh : ℝ → ℂ) :
    IsHexPercolationDomainApprox D a b V plusArc minusArc aMesh bMesh ↔
      IsChordalDomain D a b ∧
        (∀ δ > 0, (V δ).Finite ∧ (V δ).Nonempty ∧ V δ ⊆ rescaledTriangularLattice δ ∧
          plusArc δ ⊆ V δ ∧ minusArc δ ⊆ V δ ∧ Disjoint (plusArc δ) (minusArc δ)) ∧
        (∀ᶠ δ in 𝓝[>] 0, (plusArc δ).Nonempty ∧ (minusArc δ).Nonempty) ∧
        Tendsto (fun δ ↦ hausdorffDist (V δ) (closure D)) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto aMesh (𝓝[>] 0) (𝓝 a) ∧ Tendsto bMesh (𝓝[>] 0) (𝓝 b) ∧
        ∃ θ₁ θ₂ : ℝ, θ₁ < θ₂ ∧ θ₂ < θ₁ + 2 * Real.pi ∧
          ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 1) ∧ ContinuousOn φ (closedBall 0 1) ∧
            BijOn φ (ball 0 1) D ∧ BijOn φ (closedBall 0 1) (closure D) ∧
            φ (Complex.exp (θ₁ * I)) = a ∧ φ (Complex.exp (θ₂ * I)) = b ∧
            Tendsto (fun δ ↦ hausdorffDist (plusArc δ) (jordanBoundaryArc φ θ₁ θ₂))
              (𝓝[>] 0) (𝓝 0) ∧
            Tendsto (fun δ ↦ hausdorffDist (minusArc δ)
              (jordanBoundaryArc φ θ₂ (θ₁ + 2 * Real.pi))) (𝓝[>] 0) (𝓝 0) ∧
            ∃ (D_δ : ℝ → Set ℂ) (ψ_δ : ℝ → ℂ → ℂ),
              (∀ᶠ δ in 𝓝[>] 0, DifferentiableOn ℂ (ψ_δ δ) (ball 0 1) ∧
                ContinuousOn (ψ_δ δ) (closedBall 0 1) ∧ BijOn (ψ_δ δ) (ball 0 1) (D_δ δ) ∧
                BijOn (ψ_δ δ) (closedBall 0 1) (closure (D_δ δ)) ∧
                V δ = rescaledTriangularLattice δ ∩ closure (D_δ δ)) ∧
              TendstoUniformlyOn ψ_δ φ (𝓝[>] 0) (closedBall 0 1) ∧
              (∀ r : ℝ, 0 < r → θ₁ + r < θ₂ - r → ∀ᶠ δ in 𝓝[>] 0, ∀ v ∈ triIntBoundary δ (V δ),
                (∃ w ∈ jordanBoundaryArc (ψ_δ δ) (θ₁ + r) (θ₂ - r), dist v w ≤ 2 * δ) →
                v ∈ plusArc δ) ∧
              (∀ r : ℝ, 0 < r → θ₂ + r < θ₁ + 2 * Real.pi - r → ∀ᶠ δ in 𝓝[>] 0,
                ∀ v ∈ triIntBoundary δ (V δ),
                  (∃ w ∈ jordanBoundaryArc (ψ_δ δ) (θ₂ + r) (θ₁ + 2 * Real.pi - r),
                    dist v w ≤ 2 * δ) → v ∈ minusArc δ) := Iff.rfl

/-- Positive non-vacuity witness for `IsHexPercolationDomainApprox` on $(\mathbb{D}, -1, 1)$. -/
theorem isHexPercolationDomainApprox_unitDisc :
    IsHexPercolationDomainApprox (ball (0 : ℂ) 1) (-1) 1
      (fun δ ↦ rescaledTriangularLattice δ ∩ closedBall 0 1)
      (fun δ ↦ {v : ℂ | v ∈ rescaledTriangularLattice δ ∩ closedBall 0 1 ∧
        (∃ w ∈ jordanBoundaryArc id (-Real.pi) 0, dist v w ≤ 11 * δ) ∧ v.im ≤ 0})
      (fun δ ↦ {v : ℂ | v ∈ rescaledTriangularLattice δ ∩ closedBall 0 1 ∧
        (∃ w ∈ jordanBoundaryArc id 0 Real.pi, dist v w ≤ 11 * δ) ∧ 0 < v.im})
      (fun _ ↦ -1) (fun _ ↦ 1) := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall (0 : ℂ) 1 := closure_ball 0 one_ne_zero
  have hP := triArcShell_nonempty_and_tendsto (θ₁ := -Real.pi) (θ₂ := 0)
    (P := fun x ↦ x.im ≤ 0) (u := -I) (by linarith [Real.pi_pos]) (by simp)
    fun δ hδ θ hθ _ _ him_v ↦ by
      simp only [neg_im, I_im, mul_neg, mul_one] at him_v
      have hm := mul_nonpos_of_nonneg_of_nonpos (by linarith [hδ.2] : 0 ≤ 1 - 6 * δ)
        (exp_ofReal_mul_I_im_nonpos hθ)
      linarith [(abs_le.mp him_v).1, hδ.1]
  have hM := triArcShell_nonempty_and_tendsto (θ₁ := 0) (θ₂ := Real.pi)
    (P := fun x ↦ 0 < x.im) (u := I) Real.pi_pos.le (by simp)
    fun δ hδ θ hθ _ _ him_v ↦ by
      simp only [I_im, mul_one] at him_v
      have hm := mul_nonneg (by linarith [hδ.2] : 0 ≤ 1 - 6 * δ) (exp_ofReal_mul_I_im_nonneg hθ)
      linarith [(abs_le.mp him_v).2, hδ.1]
  exact ⟨isChordalDomain_ball, fun δ hδ ↦
    ⟨finite_rescaledTriangularLattice_inter_closedBall hδ,
      ⟨0, zero_mem_rescaledTriangularLattice δ, mem_closedBall_self zero_le_one⟩,
      inter_subset_left, fun _ h ↦ h.1, fun _ h ↦ h.1,
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2.2.not_ge h1.2.2⟩, hP.1.and hM.1,
    tendsto_hausdorffDist_unitDisc fun r hr z ↦
      let ⟨v, hv, hd⟩ := exists_rescaledTriangularLattice_dist_le hr z
      ⟨v, hv, hd.trans (by linarith)⟩,
    tendsto_const_nhds, tendsto_const_nhds, -Real.pi, 0, by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], id, differentiableOn_id, continuousOn_id, bijOn_id _,
    hcl ▸ bijOn_id _,
    by rw [ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num, by simp,
    hP.2, by rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]; exact hM.2,
    fun _ ↦ ball 0 1, fun _ ↦ id,
    Eventually.of_forall fun _ ↦
      ⟨differentiableOn_id, continuousOn_id, bijOn_id _, hcl ▸ bijOn_id _, by rw [hcl]⟩,
    tendstoUniformlyOn_const_id _,
    fun r hr hgap ↦ triIntBoundary_mem_arcShell hr
      ((unitDisc_lower_arc_im_neg hr hgap).mono fun _ h z hw ↦ (h z hw).le),
    fun r hr hgap ↦ by
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hgap ⊢
      exact triIntBoundary_mem_arcShell hr (unitDisc_upper_arc_im_pos hr hgap)⟩

/-- Negative witness: empty vertex sets never form a hexagonal domain approximation. -/
theorem not_isHexPercolationDomainApprox_empty (D : Set ℂ) (a b : ℂ)
    (plusArc minusArc : ℝ → Set ℂ) (aMesh bMesh : ℝ → ℂ) :
    ¬ IsHexPercolationDomainApprox D a b (fun _ ↦ ∅) plusArc minusArc aMesh bMesh :=
  fun h ↦ not_nonempty_empty (h.2.1 1 zero_lt_one).2.1

/-- Negative witness: an empty $+1$ boundary arc never forms a hexagonal domain approximation. -/
theorem not_isHexPercolationDomainApprox_empty_plusArc (D : Set ℂ) (a b : ℂ)
    (V minusArc : ℝ → Set ℂ) (aMesh bMesh : ℝ → ℂ) :
    ¬ IsHexPercolationDomainApprox D a b V (fun _ ↦ ∅) minusArc aMesh bMesh := fun h ↦ by
  obtain ⟨_, ⟨hp, _⟩, _⟩ := (h.2.2.1.and self_mem_nhdsWithin).exists; exact not_nonempty_empty hp

/-- Negative witness: a constant singleton $\{0\}$ never forms a hexagonal domain approximation. -/
theorem not_isHexPercolationDomainApprox_singleton_zero (D : Set ℂ) (a b : ℂ)
    (plusArc minusArc : ℝ → Set ℂ) (aMesh bMesh : ℝ → ℂ) :
    ¬ IsHexPercolationDomainApprox D a b (fun _ ↦ {0}) plusArc minusArc aMesh bMesh := by
  rintro ⟨_, _, _, ht, _, _, _, _, _, _, _, _, hcont, _, hbij, _⟩
  exact not_tendsto_hausdorffDist_singleton 0 hcont hbij ht

/-- Hexagonal-dual quad approximation $(V_\delta; \mathrm{arcAB}_\delta, \mathrm{arcCD}_\delta)$ of
$(D; a, b, c, d)$ via full-interior Jordan domain approximations with uniform Carathéodory
convergence, Hausdorff domain/arc convergence, and full compact-subarc boundary coverage as
$\delta \downarrow 0$. -/
def IsHexPercolationQuadApprox (D : Set ℂ) (a b c d : ℂ) (V arcAB arcCD : ℝ → Set ℂ) : Prop :=
  IsTopologicalQuad D a b c d ∧
    (∀ δ > 0, (V δ).Finite ∧ (V δ).Nonempty ∧ V δ ⊆ rescaledTriangularLattice δ ∧
      arcAB δ ⊆ V δ ∧ arcCD δ ⊆ V δ ∧ Disjoint (arcAB δ) (arcCD δ)) ∧
    (∀ᶠ δ in 𝓝[>] 0, (arcAB δ).Nonempty ∧ (arcCD δ).Nonempty) ∧
    Tendsto (fun δ ↦ hausdorffDist (V δ) (closure D)) (𝓝[>] 0) (𝓝 0) ∧
    ∃ θ₁ θ₂ θ₃ θ₄ : ℝ, θ₁ < θ₂ ∧ θ₂ < θ₃ ∧ θ₃ < θ₄ ∧ θ₄ < θ₁ + 2 * Real.pi ∧
      ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 1) ∧ ContinuousOn φ (closedBall 0 1) ∧
        BijOn φ (ball 0 1) D ∧ BijOn φ (closedBall 0 1) (closure D) ∧
        φ (Complex.exp (θ₁ * I)) = a ∧ φ (Complex.exp (θ₂ * I)) = b ∧
        φ (Complex.exp (θ₃ * I)) = c ∧ φ (Complex.exp (θ₄ * I)) = d ∧
        Tendsto (fun δ ↦ hausdorffDist (arcAB δ) (jordanBoundaryArc φ θ₁ θ₂)) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun δ ↦ hausdorffDist (arcCD δ) (jordanBoundaryArc φ θ₃ θ₄)) (𝓝[>] 0) (𝓝 0) ∧
        ∃ (D_δ : ℝ → Set ℂ) (ψ_δ : ℝ → ℂ → ℂ),
          (∀ᶠ δ in 𝓝[>] 0, DifferentiableOn ℂ (ψ_δ δ) (ball 0 1) ∧
            ContinuousOn (ψ_δ δ) (closedBall 0 1) ∧ BijOn (ψ_δ δ) (ball 0 1) (D_δ δ) ∧
            BijOn (ψ_δ δ) (closedBall 0 1) (closure (D_δ δ)) ∧
            V δ = rescaledTriangularLattice δ ∩ closure (D_δ δ)) ∧
          TendstoUniformlyOn ψ_δ φ (𝓝[>] 0) (closedBall 0 1) ∧
          (∀ r : ℝ, 0 < r → θ₁ + r < θ₂ - r → ∀ᶠ δ in 𝓝[>] 0, ∀ v ∈ triIntBoundary δ (V δ),
            (∃ w ∈ jordanBoundaryArc (ψ_δ δ) (θ₁ + r) (θ₂ - r), dist v w ≤ 2 * δ) →
            v ∈ arcAB δ) ∧
          (∀ r : ℝ, 0 < r → θ₃ + r < θ₄ - r → ∀ᶠ δ in 𝓝[>] 0, ∀ v ∈ triIntBoundary δ (V δ),
            (∃ w ∈ jordanBoundaryArc (ψ_δ δ) (θ₃ + r) (θ₄ - r), dist v w ≤ 2 * δ) →
            v ∈ arcCD δ)

@[simp, grind =]
theorem isHexPercolationQuadApprox_iff (D : Set ℂ) (a b c d : ℂ) (V arcAB arcCD : ℝ → Set ℂ) :
    IsHexPercolationQuadApprox D a b c d V arcAB arcCD ↔
      IsTopologicalQuad D a b c d ∧
        (∀ δ > 0, (V δ).Finite ∧ (V δ).Nonempty ∧ V δ ⊆ rescaledTriangularLattice δ ∧
          arcAB δ ⊆ V δ ∧ arcCD δ ⊆ V δ ∧ Disjoint (arcAB δ) (arcCD δ)) ∧
        (∀ᶠ δ in 𝓝[>] 0, (arcAB δ).Nonempty ∧ (arcCD δ).Nonempty) ∧
        Tendsto (fun δ ↦ hausdorffDist (V δ) (closure D)) (𝓝[>] 0) (𝓝 0) ∧
        ∃ θ₁ θ₂ θ₃ θ₄ : ℝ, θ₁ < θ₂ ∧ θ₂ < θ₃ ∧ θ₃ < θ₄ ∧ θ₄ < θ₁ + 2 * Real.pi ∧
          ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 1) ∧ ContinuousOn φ (closedBall 0 1) ∧
            BijOn φ (ball 0 1) D ∧ BijOn φ (closedBall 0 1) (closure D) ∧
            φ (Complex.exp (θ₁ * I)) = a ∧ φ (Complex.exp (θ₂ * I)) = b ∧
            φ (Complex.exp (θ₃ * I)) = c ∧ φ (Complex.exp (θ₄ * I)) = d ∧
            Tendsto (fun δ ↦ hausdorffDist (arcAB δ) (jordanBoundaryArc φ θ₁ θ₂))
              (𝓝[>] 0) (𝓝 0) ∧
            Tendsto (fun δ ↦ hausdorffDist (arcCD δ) (jordanBoundaryArc φ θ₃ θ₄))
              (𝓝[>] 0) (𝓝 0) ∧
            ∃ (D_δ : ℝ → Set ℂ) (ψ_δ : ℝ → ℂ → ℂ),
              (∀ᶠ δ in 𝓝[>] 0, DifferentiableOn ℂ (ψ_δ δ) (ball 0 1) ∧
                ContinuousOn (ψ_δ δ) (closedBall 0 1) ∧ BijOn (ψ_δ δ) (ball 0 1) (D_δ δ) ∧
                BijOn (ψ_δ δ) (closedBall 0 1) (closure (D_δ δ)) ∧
                V δ = rescaledTriangularLattice δ ∩ closure (D_δ δ)) ∧
              TendstoUniformlyOn ψ_δ φ (𝓝[>] 0) (closedBall 0 1) ∧
              (∀ r : ℝ, 0 < r → θ₁ + r < θ₂ - r → ∀ᶠ δ in 𝓝[>] 0, ∀ v ∈ triIntBoundary δ (V δ),
                (∃ w ∈ jordanBoundaryArc (ψ_δ δ) (θ₁ + r) (θ₂ - r), dist v w ≤ 2 * δ) →
                v ∈ arcAB δ) ∧
              (∀ r : ℝ, 0 < r → θ₃ + r < θ₄ - r → ∀ᶠ δ in 𝓝[>] 0, ∀ v ∈ triIntBoundary δ (V δ),
                (∃ w ∈ jordanBoundaryArc (ψ_δ δ) (θ₃ + r) (θ₄ - r), dist v w ≤ 2 * δ) →
                v ∈ arcCD δ) := Iff.rfl

/-- Positive witness for `IsHexPercolationQuadApprox` on $(\mathbb{D}; 1, i, -1, -i)$. -/
theorem isHexPercolationQuadApprox_unitDisc :
    IsHexPercolationQuadApprox (ball (0 : ℂ) 1) 1 I (-1) (-I)
      (fun δ ↦ rescaledTriangularLattice δ ∩ closedBall 0 1)
      (fun δ ↦ {v : ℂ | v ∈ rescaledTriangularLattice δ ∩ closedBall 0 1 ∧
        (∃ w ∈ jordanBoundaryArc id 0 (Real.pi / 2), dist v w ≤ 11 * δ) ∧ 0 ≤ v.re})
      (fun δ ↦ {v : ℂ | v ∈ rescaledTriangularLattice δ ∩ closedBall 0 1 ∧
        (∃ w ∈ jordanBoundaryArc id Real.pi (3 * Real.pi / 2), dist v w ≤ 11 * δ) ∧ v.re < 0}) := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall (0 : ℂ) 1 := closure_ball 0 one_ne_zero
  have hAB := triArcShell_nonempty_and_tendsto (θ₁ := 0) (θ₂ := Real.pi / 2)
    (P := fun x ↦ 0 ≤ x.re) (u := 1) (by positivity) (by simp)
    fun δ hδ θ hθ _ hre_v _ ↦ by
      simp only [Complex.exp_ofReal_mul_I_re, one_re, mul_one] at hre_v
      have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
      have hm := mul_nonneg (by linarith [hδ.2] : 0 ≤ 1 - 6 * δ) hc
      linarith [(abs_le.mp hre_v).2, hδ.1]
  have hCD := triArcShell_nonempty_and_tendsto (θ₁ := Real.pi) (θ₂ := 3 * Real.pi / 2)
    (P := fun x ↦ x.re < 0) (u := -1) (by linarith [Real.pi_pos]) (by simp)
    fun δ hδ θ hθ _ hre_v _ ↦ by
      simp only [Complex.exp_ofReal_mul_I_re, neg_re, one_re, mul_neg, mul_one] at hre_v
      have hc : Real.cos θ ≤ 0 := by
        rw [show θ = (θ - Real.pi) + Real.pi by ring, Real.cos_add_pi, neg_nonpos]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], by linarith [hθ.2]⟩
      have hm := mul_nonpos_of_nonneg_of_nonpos (by linarith [hδ.2] : 0 ≤ 1 - 6 * δ) hc
      linarith [(abs_le.mp hre_v).1, hδ.1]
  exact ⟨isConformallySymmetricQuad_unitDisc.1, fun δ hδ ↦
    ⟨finite_rescaledTriangularLattice_inter_closedBall hδ,
      ⟨0, zero_mem_rescaledTriangularLattice δ, mem_closedBall_self zero_le_one⟩,
      inter_subset_left, fun _ h ↦ h.1, fun _ h ↦ h.1,
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2.2.not_ge h1.2.2⟩, hAB.1.and hCD.1,
    tendsto_hausdorffDist_unitDisc fun r hr z ↦
      let ⟨v, hv, hd⟩ := exists_rescaledTriangularLattice_dist_le hr z
      ⟨v, hv, hd.trans (by linarith)⟩,
    0, Real.pi / 2, Real.pi, 3 * Real.pi / 2, by positivity, by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], by linarith [Real.pi_pos], id, differentiableOn_id, continuousOn_id,
    bijOn_id _, hcl ▸ bijOn_id _, by simp, by simp [Complex.exp_pi_div_two_mul_I],
    by simp [Complex.exp_pi_mul_I],
    by rw [show ((3 * Real.pi / 2 : ℝ) : ℂ) * I = Real.pi * I + Real.pi / 2 * I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; simp,
    hAB.2, hCD.2, fun _ ↦ ball 0 1, fun _ ↦ id,
    Eventually.of_forall fun _ ↦
      ⟨differentiableOn_id, continuousOn_id, bijOn_id _, hcl ▸ bijOn_id _, by rw [hcl]⟩,
    tendstoUniformlyOn_const_id _,
    fun r hr hgap ↦ triIntBoundary_mem_arcShell hr
      ((unitDisc_arc_eventually_coord (θ₁ := 0) (θ₂ := Real.pi / 2) (by linarith [Real.pi_pos])
        (coord := fun z ↦ z.re) (fun z ↦ Complex.abs_re_le_norm z) (fun _ _ ↦ rfl)
        (fun r' hr' θ hθ ↦ by
          rw [Complex.exp_ofReal_mul_I_re, ← Real.sin_pi_div_two_sub]
          exact sin_ge_of_mem_Icc_sub_pi hr' (by linarith [hθ.2])
            (by linarith [hθ.1, Real.pi_pos])) r hr hgap).mono fun _ h z hw ↦ (h z hw).le),
    fun r hr hgap ↦ triIntBoundary_mem_arcShell hr
      ((unitDisc_arc_eventually_coord (θ₁ := Real.pi) (θ₂ := 3 * Real.pi / 2)
        (by linarith [Real.pi_pos]) (coord := fun z ↦ -z.re)
        (fun z ↦ by simpa using Complex.abs_re_le_norm z) (fun x y ↦ by simp; ring)
        (fun r' hr' θ hθ ↦ by
          rw [Complex.exp_ofReal_mul_I_re, show θ = (θ - Real.pi) + Real.pi by ring,
            Real.cos_add_pi, neg_neg, ← Real.sin_pi_div_two_sub]
          exact sin_ge_of_mem_Icc_sub_pi hr' (by linarith [hθ.2])
            (by linarith [hθ.1, Real.pi_pos])) r hr hgap).mono fun _ h z hw ↦
              by linarith [h z hw])⟩

/-- Negative witness: empty vertex sets never form a hexagonal quad approximation. -/
theorem not_isHexPercolationQuadApprox_empty (D : Set ℂ) (a b c d : ℂ) (arcAB arcCD : ℝ → Set ℂ) :
    ¬ IsHexPercolationQuadApprox D a b c d (fun _ ↦ ∅) arcAB arcCD :=
  fun h ↦ not_nonempty_empty (h.2.1 1 zero_lt_one).2.1

/-- Negative witness: an empty $(ab)$ arc never forms a hexagonal quad approximation. -/
theorem not_isHexPercolationQuadApprox_empty_arcAB (D : Set ℂ) (a b c d : ℂ)
    (V arcCD : ℝ → Set ℂ) :
    ¬ IsHexPercolationQuadApprox D a b c d V (fun _ ↦ ∅) arcCD := fun h ↦ by
  obtain ⟨_, ⟨ha, _⟩, _⟩ := (h.2.2.1.and self_mem_nhdsWithin).exists; exact not_nonempty_empty ha

/-- Negative witness: a constant singleton $\{0\}$ never forms a hexagonal quad approximation. -/
theorem not_isHexPercolationQuadApprox_singleton_zero (D : Set ℂ) (a b c d : ℂ)
    (arcAB arcCD : ℝ → Set ℂ) :
    ¬ IsHexPercolationQuadApprox D a b c d (fun _ ↦ {0}) arcAB arcCD := by
  rintro ⟨_, _, _, ht, _, _, _, _, _, _, _, _, _, _, hcont, _, hbij, _⟩
  exact not_tendsto_hausdorffDist_singleton 0 hcont hbij ht

end HexApproximations

/-! ### 3. Critical Planar Dobrushin Ising Model and Domain-Wall Interfaces -/

section DobrushinIsing

/-- Onsager–Kramers–Wannier critical inverse temperature
$\beta_c(\mathbb{Z}^2) = \frac{1}{2}\log(1 + \sqrt{2})$ of the planar square-lattice Ising model.
-/
def isingCriticalBeta : ℝ := (1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2)

theorem isingCriticalBeta_def : isingCriticalBeta = (1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2) := rfl

/-- Strict positivity $\beta_c(\mathbb{Z}^2) > 0$. -/
theorem isingCriticalBeta_pos : 0 < isingCriticalBeta := by
  rw [isingCriticalBeta_def]
  have h1 : (1 : ℝ) < 1 + Real.sqrt 2 := by linarith [Real.sqrt_pos.mpr zero_lt_two]
  exact mul_pos (by norm_num) (Real.log_pos h1)

/-- Kramers–Wannier self-duality identity $\sinh(2\beta_c(\mathbb{Z}^2)) = 1$. -/
@[simp, grind =]
theorem sinh_two_mul_isingCriticalBeta : Real.sinh (2 * isingCriticalBeta) = 1 := by
  have hpos : 0 < 1 + Real.sqrt 2 := by positivity
  rw [isingCriticalBeta_def, show 2 * ((1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2)) =
    Real.log (1 + Real.sqrt 2) by ring, Real.sinh_eq, Real.exp_log hpos, Real.exp_neg,
    Real.exp_log hpos]
  field_simp [hpos.ne']
  nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]

/-- Sharpness of $\beta_c(\mathbb{Z}^2)$: $\sinh(2\beta) \ne 1$ for every
$\beta \ne \beta_c(\mathbb{Z}^2)$. -/
theorem sinh_two_mul_ne_one_of_ne_isingCriticalBeta {β : ℝ} (hβ : β ≠ isingCriticalBeta) :
    Real.sinh (2 * β) ≠ 1 := by
  have hmono : StrictMono Real.sinh := fun x y hxy ↦ by
    rw [Real.sinh_eq, Real.sinh_eq]
    have h1 : Real.exp x < Real.exp y := Real.exp_strictMono hxy
    have h2 : Real.exp (-y) < Real.exp (-x) := Real.exp_strictMono (neg_lt_neg hxy)
    linarith
  rw [← sinh_two_mul_isingCriticalBeta]
  exact hmono.injective.ne fun h ↦ hβ (mul_left_cancel₀ two_ne_zero h)

/-- Nearest-neighbor finset of a square-lattice site $p \in \mathbb{Z}^2$. -/
def squareLatticeNeighbors (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)}

theorem squareLatticeNeighbors_def (p : ℤ × ℤ) :
    squareLatticeNeighbors p =
      {(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)} := rfl

@[simp, grind =]
theorem mem_squareLatticeNeighbors_iff (p q : ℤ × ℤ) :
    q ∈ squareLatticeNeighbors p ↔ |p.1 - q.1| + |p.2 - q.2| = 1 := by
  simp only [squareLatticeNeighbors_def, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      simp [h1, h2, show p.1 - (p.1 + 1) = -1 by ring, show p.1 - (p.1 - 1) = 1 by ring,
        show p.2 - (p.2 + 1) = -1 by ring, show p.2 - (p.2 - 1) = 1 by ring]
  · have : (|p.1 - q.1| = 1 ∧ |p.2 - q.2| = 0) ∨ (|p.1 - q.1| = 0 ∧ |p.2 - q.2| = 1) := by
      have := abs_nonneg (p.1 - q.1); have := abs_nonneg (p.2 - q.2); omega
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hq2 : q.2 = p.2 := (sub_eq_zero.mp (abs_eq_zero.mp h2)).symm
      rcases eq_or_eq_neg_of_abs_eq h1 with h1' | h1'
      · exact Or.inr (Or.inl ⟨by omega, hq2⟩)
      · exact Or.inl ⟨by omega, hq2⟩
    · have hq1 : q.1 = p.1 := (sub_eq_zero.mp (abs_eq_zero.mp h1)).symm
      rcases eq_or_eq_neg_of_abs_eq h2 with h2' | h2'
      · exact Or.inr (Or.inr (Or.inr ⟨hq1, by omega⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hq1, by omega⟩))

/-- Symmetry of the nearest-neighbor relation on $\mathbb{Z}^2$. -/
theorem squareLatticeNeighbors_symm {p q : ℤ × ℤ} :
    q ∈ squareLatticeNeighbors p ↔ p ∈ squareLatticeNeighbors q := by
  simp only [mem_squareLatticeNeighbors_iff, abs_sub_comm p.1 q.1, abs_sub_comm p.2 q.2]

/-- No site is its own nearest neighbor on $\mathbb{Z}^2$. -/
theorem notMem_squareLatticeNeighbors_self (p : ℤ × ℤ) : p ∉ squareLatticeNeighbors p := by simp

/-- Planar embedding $(m, n) \mapsto \delta m + i\delta n \in \delta\mathbb{Z}^2$. -/
def squareLatticePoint (δ : ℝ) (p : ℤ × ℤ) : ℂ :=
  ((δ * (p.1 : ℝ) : ℝ) : ℂ) + ((δ * (p.2 : ℝ) : ℝ) : ℂ) * I

theorem squareLatticePoint_def (δ : ℝ) (p : ℤ × ℤ) :
    squareLatticePoint δ p = ((δ * (p.1 : ℝ) : ℝ) : ℂ) + ((δ * (p.2 : ℝ) : ℝ) : ℂ) * I := rfl

@[simp, grind =] theorem squareLatticePoint_re (δ : ℝ) (p : ℤ × ℤ) :
    (squareLatticePoint δ p).re = δ * p.1 := by simp [squareLatticePoint_def]

@[simp, grind =] theorem squareLatticePoint_im (δ : ℝ) (p : ℤ × ℤ) :
    (squareLatticePoint δ p).im = δ * p.2 := by simp [squareLatticePoint_def]

@[simp, grind =] theorem squareLatticePoint_zero (δ : ℝ) : squareLatticePoint δ (0, 0) = 0 := by
  simp [squareLatticePoint_def]

@[simp, grind =] theorem squareLatticePoint_zero_left (p : ℤ × ℤ) :
    squareLatticePoint 0 p = 0 := by simp [squareLatticePoint_def]

/-- Rescaled planar square lattice $\delta\mathbb{Z}^2 \subseteq \mathbb{C}$. -/
def rescaledSquareLattice (δ : ℝ) : Set ℂ := Set.range (squareLatticePoint δ)

theorem rescaledSquareLattice_def (δ : ℝ) :
    rescaledSquareLattice δ = Set.range (squareLatticePoint δ) := rfl

@[grind =]
theorem mem_rescaledSquareLattice_iff (δ : ℝ) (z : ℂ) :
    z ∈ rescaledSquareLattice δ ↔ ∃ m n : ℤ, (δ : ℂ) * (m : ℂ) + (δ : ℂ) * (n : ℂ) * I = z := by
  simp [rescaledSquareLattice_def, squareLatticePoint_def, Prod.exists]

@[simp]
theorem zero_mem_rescaledSquareLattice (δ : ℝ) : (0 : ℂ) ∈ rescaledSquareLattice δ :=
  ⟨(0, 0), squareLatticePoint_zero δ⟩

/-- Exterior nearest-neighbor vertex boundary $\partial_{\mathrm{ext}} V \subseteq \mathbb{Z}^2$ of
a finite square-lattice subset $V$. -/
def squareExtBoundary (V : Finset (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {q : ℤ × ℤ | q ∉ V ∧ ∃ p ∈ V, q ∈ squareLatticeNeighbors p}

theorem squareExtBoundary_def (V : Finset (ℤ × ℤ)) :
    squareExtBoundary V = {q : ℤ × ℤ | q ∉ V ∧ ∃ p ∈ V, q ∈ squareLatticeNeighbors p} := rfl

@[simp, grind =] theorem mem_squareExtBoundary_iff {V : Finset (ℤ × ℤ)} {q : ℤ × ℤ} :
    q ∈ squareExtBoundary V ↔ q ∉ V ∧ ∃ p ∈ V, q ∈ squareLatticeNeighbors p := Iff.rfl

@[simp] theorem squareExtBoundary_empty : squareExtBoundary ∅ = ∅ := by ext; simp

/-- Dobrushin $\pm 1$ boundary spin configuration equal to `true` ($+1$) on `plusArc` and `false`
($-1$) on its complement. -/
def dobrushinBoundarySpinConfig (plusArc : Set (ℤ × ℤ)) (p : ℤ × ℤ) : Bool :=
  @decide (p ∈ plusArc) (Classical.propDecidable _)

theorem dobrushinBoundarySpinConfig_def (plusArc : Set (ℤ × ℤ)) (p : ℤ × ℤ) :
    dobrushinBoundarySpinConfig plusArc p = @decide (p ∈ plusArc) (Classical.propDecidable _) := rfl

@[simp, grind =] theorem dobrushinBoundarySpinConfig_of_mem {plusArc : Set (ℤ × ℤ)} {p : ℤ × ℤ}
    (hp : p ∈ plusArc) : dobrushinBoundarySpinConfig plusArc p = true := by
  simp [dobrushinBoundarySpinConfig_def, hp]

@[simp, grind =] theorem dobrushinBoundarySpinConfig_of_notMem {plusArc : Set (ℤ × ℤ)} {p : ℤ × ℤ}
    (hp : p ∉ plusArc) : dobrushinBoundarySpinConfig plusArc p = false := by
  simp [dobrushinBoundarySpinConfig_def, hp]

/-- Nearest-neighbor ferromagnetic coupling matrix $J_{p, q} = \mathbf{1}_{p \sim q}$ on a finite
sublattice $V \subseteq \mathbb{Z}^2$. -/
def dobrushinCouplingMatrix (V : Finset (ℤ × ℤ)) : Matrix V V ℝ :=
  Matrix.of fun p q ↦ if q.val ∈ squareLatticeNeighbors p.val then 1 else 0

theorem dobrushinCouplingMatrix_def (V : Finset (ℤ × ℤ)) :
    dobrushinCouplingMatrix V =
      Matrix.of fun p q ↦ if q.val ∈ squareLatticeNeighbors p.val then 1 else 0 :=
  rfl

/-- The square-lattice nearest-neighbor coupling matrix is ferromagnetic. -/
theorem isFerromagnetic_dobrushinCouplingMatrix (V : Finset (ℤ × ℤ)) :
    IsFerromagnetic (dobrushinCouplingMatrix V) := by
  rw [isFerromagnetic_iff]; intro p q _; rw [dobrushinCouplingMatrix_def, Matrix.of_apply]
  split_ifs <;> norm_num

/-- Effective boundary magnetic field
$h_p = \sum_{q \in \partial_{\mathrm{ext}} V,\, q \sim p} \mathrm{isingSpin}(\tau(q))$ induced on
$p \in V$ by Dobrushin boundary conditions along `plusArc`. -/
def dobrushinBoundaryField (V : Finset (ℤ × ℤ)) (plusArc : Set (ℤ × ℤ)) (p : V) : ℝ :=
  ∑ q ∈ (squareLatticeNeighbors p.val).filter (· ∉ V),
    isingSpin (dobrushinBoundarySpinConfig plusArc q)

theorem dobrushinBoundaryField_def (V : Finset (ℤ × ℤ)) (plusArc : Set (ℤ × ℤ)) (p : V) :
    dobrushinBoundaryField V plusArc p =
      ∑ q ∈ (squareLatticeNeighbors p.val).filter (· ∉ V),
        isingSpin (dobrushinBoundarySpinConfig plusArc q) := rfl

/-- Finite-volume planar Ising Gibbs measure on $V \subseteq \mathbb{Z}^2$ at inverse temperature
$\beta$ with Dobrushin $\pm 1$ boundary conditions along `plusArc`, constructed via
`isingGibbsMeasure`. -/
def dobrushinIsingMeasure (V : Finset (ℤ × ℤ)) (β : ℝ) (plusArc : Set (ℤ × ℤ)) :
    Measure (V → Bool) :=
  isingGibbsMeasure β (dobrushinCouplingMatrix V) (dobrushinBoundaryField V plusArc)

theorem dobrushinIsingMeasure_def (V : Finset (ℤ × ℤ)) (β : ℝ) (plusArc : Set (ℤ × ℤ)) :
    dobrushinIsingMeasure V β plusArc =
      isingGibbsMeasure β (dobrushinCouplingMatrix V) (dobrushinBoundaryField V plusArc) := rfl

/-- `dobrushinIsingMeasure` is a probability measure for all $V, \beta, \mathrm{plusArc}$. -/
instance instIsProbabilityMeasureDobrushinIsingMeasure (V : Finset (ℤ × ℤ)) (β : ℝ)
    (plusArc : Set (ℤ × ℤ)) : IsProbabilityMeasure (dobrushinIsingMeasure V β plusArc) := by
  rw [dobrushinIsingMeasure_def]; infer_instance

/-- High-temperature ($\beta = 0$) base case: `dobrushinIsingMeasure V 0 plusArc` is the uniform
distribution on `V → Bool`, assigning mass $2^{-|V|}$ to every configuration. -/
theorem dobrushinIsingMeasure_zero_real_singleton (V : Finset (ℤ × ℤ)) (plusArc : Set (ℤ × ℤ))
    (σ : V → Bool) : (dobrushinIsingMeasure V 0 plusArc).real {σ} = ((2 : ℝ) ^ V.card)⁻¹ := by
  rw [dobrushinIsingMeasure_def, isingGibbsMeasure_real_singleton, isingBoltzmannWeight_def,
    isingPartition_def]
  have hw : ∀ ω : V → Bool, isingBoltzmannWeight 0 (dobrushinCouplingMatrix V)
      (dobrushinBoundaryField V plusArc) ω = 1 := fun _ ↦ by rw [isingBoltzmannWeight_def]; simp
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  have hpart : (@Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
      (isingBoltzmannWeight 0 (dobrushinCouplingMatrix V) (dobrushinBoundaryField V plusArc))) =
      (2 : ℝ) ^ V.card := by
    simp only [hw, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool))).card = 2 ^ V.card :=
      (@Fintype.card_congr _ _ (Fintype.ofFinite (V → Bool)) Pi.instFintype
        (Equiv.refl _)).trans (by simp [Fintype.card_bool])
    rw [hcard]; norm_cast
  rw [hpart]; simp

/-- Finite-volume critical planar Ising Gibbs measure on $V \subseteq \mathbb{Z}^2$ at
$\beta = \beta_c(\mathbb{Z}^2)$ with Dobrushin boundary conditions along `plusArc`. -/
def criticalDobrushinIsingMeasure (V : Finset (ℤ × ℤ)) (plusArc : Set (ℤ × ℤ)) :
    Measure (V → Bool) := dobrushinIsingMeasure V isingCriticalBeta plusArc

theorem criticalDobrushinIsingMeasure_def (V : Finset (ℤ × ℤ)) (plusArc : Set (ℤ × ℤ)) :
    criticalDobrushinIsingMeasure V plusArc = dobrushinIsingMeasure V isingCriticalBeta plusArc :=
  rfl

/-- `criticalDobrushinIsingMeasure` is a probability measure for all $V$ and `plusArc`. -/
instance instIsProbabilityMeasureCriticalDobrushinIsingMeasure (V : Finset (ℤ × ℤ))
    (plusArc : Set (ℤ × ℤ)) : IsProbabilityMeasure (criticalDobrushinIsingMeasure V plusArc) := by
  rw [criticalDobrushinIsingMeasure_def]; infer_instance

/-- Full planar spin configuration on $\mathbb{Z}^2$ obtained by pasting a local spin configuration
`σ : V → Bool` with the Dobrushin boundary configuration along `plusArc`. -/
def pastedDobrushinSpinConfig (V : Finset (ℤ × ℤ)) (plusArc : Set (ℤ × ℤ)) (σ : V → Bool)
    (p : ℤ × ℤ) : Bool :=
  if hp : p ∈ V then σ ⟨p, hp⟩ else dobrushinBoundarySpinConfig plusArc p

theorem pastedDobrushinSpinConfig_def (V : Finset (ℤ × ℤ)) (plusArc : Set (ℤ × ℤ)) (σ : V → Bool)
    (p : ℤ × ℤ) :
    pastedDobrushinSpinConfig V plusArc σ p =
      if hp : p ∈ V then σ ⟨p, hp⟩ else dobrushinBoundarySpinConfig plusArc p := rfl

@[simp, grind =] theorem pastedDobrushinSpinConfig_of_mem {V : Finset (ℤ × ℤ)}
    (plusArc : Set (ℤ × ℤ)) (σ : V → Bool) {p : ℤ × ℤ} (hp : p ∈ V) :
    pastedDobrushinSpinConfig V plusArc σ p = σ ⟨p, hp⟩ := by
  simp [pastedDobrushinSpinConfig_def, hp]

@[simp, grind =] theorem pastedDobrushinSpinConfig_of_notMem {V : Finset (ℤ × ℤ)}
    (plusArc : Set (ℤ × ℤ)) (σ : V → Bool) {p : ℤ × ℤ} (hp : p ∉ V) :
    pastedDobrushinSpinConfig V plusArc σ p = dobrushinBoundarySpinConfig plusArc p := by
  simp [pastedDobrushinSpinConfig_def, hp]

theorem restrict_pastedDobrushinSpinConfig (V : Finset (ℤ × ℤ)) (plusArc : Set (ℤ × ℤ))
    (σ : V → Bool) : (fun p : V ↦ pastedDobrushinSpinConfig V plusArc σ p.val) = σ := by
  funext ⟨p, hp⟩; simp [hp]

/-- Edge-simple non-self-crossing dual/medial Ising domain-wall interface from `a` to `b`
separating $+1$ on the right and $-1$ on the left across oriented dual edges of $\delta\mathbb{Z}^2$
incident to $V$, with the canonical turn-right resolution at checkerboard vertices. -/
def IsIsingDomainWallInterface (δ : ℝ) (V : Finset (ℤ × ℤ)) (plusArc : Set (ℤ × ℤ))
    (a b : ℂ) (σ : V → Bool) (γ : List ℂ) : Prop :=
  0 < δ ∧ (γ.zip γ.tail).Nodup ∧ γ ≠ [] ∧ γ.head? = some a ∧ γ.getLast? = some b ∧
    γ.IsChain (fun e₁ e₂ ↦ ‖e₁ - e₂‖ = δ) ∧
    (∀ i : Fin (γ.length - 1), ∃ pPlus pMinus : ℤ × ℤ,
      (pPlus ∈ V ∨ pMinus ∈ V) ∧ pMinus ∈ squareLatticeNeighbors pPlus ∧
      pastedDobrushinSpinConfig V plusArc σ pPlus = true ∧
      pastedDobrushinSpinConfig V plusArc σ pMinus = false ∧
      pathStepMidpoint γ i.val =
        (squareLatticePoint δ pPlus + squareLatticePoint δ pMinus) / 2 ∧
      squareLatticePoint δ pMinus - squareLatticePoint δ pPlus =
        Complex.I * (γ.getD (i.val + 1) 0 - γ.getD i.val 0)) ∧
    ∀ i : Fin (γ.length - 2),
      let d₁ := γ.getD (i.val + 1) 0 - γ.getD i.val 0
      let d₂ := γ.getD (i.val + 2) 0 - γ.getD (i.val + 1) 0
      d₂ = Complex.I * d₁ →
        ∀ pPlus pMinus : ℤ × ℤ,
          let q := (pPlus.1 - (pPlus.2 - pMinus.2), pPlus.2 + (pPlus.1 - pMinus.1))
          squareLatticePoint δ pMinus - squareLatticePoint δ pPlus = Complex.I * d₁ →
          pathStepMidpoint γ i.val =
            (squareLatticePoint δ pPlus + squareLatticePoint δ pMinus) / 2 →
          (pPlus ∈ V ∨ q ∈ V) → pastedDobrushinSpinConfig V plusArc σ q = true

@[simp, grind =]
theorem isIsingDomainWallInterface_iff (δ : ℝ) (V : Finset (ℤ × ℤ)) (plusArc : Set (ℤ × ℤ))
    (a b : ℂ) (σ : V → Bool) (γ : List ℂ) :
    IsIsingDomainWallInterface δ V plusArc a b σ γ ↔
      0 < δ ∧ (γ.zip γ.tail).Nodup ∧ γ ≠ [] ∧ γ.head? = some a ∧ γ.getLast? = some b ∧
        γ.IsChain (fun e₁ e₂ ↦ ‖e₁ - e₂‖ = δ) ∧
        (∀ i : Fin (γ.length - 1), ∃ pPlus pMinus : ℤ × ℤ,
          (pPlus ∈ V ∨ pMinus ∈ V) ∧ pMinus ∈ squareLatticeNeighbors pPlus ∧
          pastedDobrushinSpinConfig V plusArc σ pPlus = true ∧
          pastedDobrushinSpinConfig V plusArc σ pMinus = false ∧
          pathStepMidpoint γ i.val =
            (squareLatticePoint δ pPlus + squareLatticePoint δ pMinus) / 2 ∧
          squareLatticePoint δ pMinus - squareLatticePoint δ pPlus =
            Complex.I * (γ.getD (i.val + 1) 0 - γ.getD i.val 0)) ∧
        ∀ i : Fin (γ.length - 2),
          let d₁ := γ.getD (i.val + 1) 0 - γ.getD i.val 0
          let d₂ := γ.getD (i.val + 2) 0 - γ.getD (i.val + 1) 0
          d₂ = Complex.I * d₁ →
            ∀ pPlus pMinus : ℤ × ℤ,
              let q := (pPlus.1 - (pPlus.2 - pMinus.2), pPlus.2 + (pPlus.1 - pMinus.1))
              squareLatticePoint δ pMinus - squareLatticePoint δ pPlus = Complex.I * d₁ →
              pathStepMidpoint γ i.val =
                (squareLatticePoint δ pPlus + squareLatticePoint δ pMinus) / 2 →
              (pPlus ∈ V ∨ q ∈ V) → pastedDobrushinSpinConfig V plusArc σ q = true :=
  Iff.rfl

/-- Positive witness: on the two-site sublattice $V = \{(0, 0), (1, 0)\}$ with $\sigma(0, 0) = +1$
and $\sigma(1, 0) = -1$, the downward vertical dual edge from $\frac{1}{2} + \frac{i}{2}$ to
$\frac{1}{2} - \frac{i}{2}$ is an Ising domain-wall interface ($+1$ on the right, $-1$ on the
left). -/
theorem isIsingDomainWallInterface_two_site :
    IsIsingDomainWallInterface 1 {(0, 0), (1, 0)} {(0, 0)}
      ((1 / 2 : ℂ) + (1 / 2 : ℂ) * I) ((1 / 2 : ℂ) - (1 / 2 : ℂ) * I)
      (fun x ↦ decide (x.val = (0, 0)))
      [(1 / 2 : ℂ) + (1 / 2 : ℂ) * I, (1 / 2 : ℂ) - (1 / 2 : ℂ) * I] := by
  refine ⟨zero_lt_one, List.nodup_singleton _, List.cons_ne_nil _ _, rfl, rfl, ?_, fun i ↦ ?_,
    fun i ↦ i.elim0⟩
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    rw [show ((1 / 2 : ℂ) + (1 / 2 : ℂ) * I) - ((1 / 2 : ℂ) - (1 / 2 : ℂ) * I) = I by ring,
      Complex.norm_I]
  · have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
    refine ⟨(0, 0), (1, 0), Or.inl (by simp), by simp, by simp, by simp,
      by rw [hi]; simp [squareLatticePoint_def], ?_⟩
    rw [hi]; simp only [List.getD_cons_zero, List.getD_cons_succ, squareLatticePoint_def]
    push_cast; rw [show ((1 / 2 : ℂ) - (1 / 2 : ℂ) * I) - ((1 / 2 : ℂ) + (1 / 2 : ℂ) * I) = -I
      by ring, mul_neg, Complex.I_mul_I]; ring

/-- Negative witness: the empty walk is never an Ising domain-wall interface. -/
theorem not_isIsingDomainWallInterface_nil (δ : ℝ) (V : Finset (ℤ × ℤ)) (plusArc : Set (ℤ × ℤ))
    (a b : ℂ) (σ : V → Bool) :
    ¬ IsIsingDomainWallInterface δ V plusArc a b σ [] := by
  rintro ⟨_, _, hne, -⟩; exact hne rfl

end DobrushinIsing

/-! ### 4. Square-Lattice Dobrushin Domain Approximations -/

section DobrushinDomainApprox

/-- Finite rescaled square-lattice approximation $\{p \in \mathbb{Z}^2 : \|\delta p\| \le 1\}$ of
$\overline{\mathbb{D}}$. -/
def unitDiscSqFinset (δ : ℝ) : Finset (ℤ × ℤ) :=
  let N : ℤ := (⌈1 / δ⌉₊ : ℤ) + 2
  (Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N).filter (fun p ↦ ‖squareLatticePoint δ p‖ ≤ 1)

theorem unitDiscSqFinset_def (δ : ℝ) :
    unitDiscSqFinset δ =
      let N : ℤ := (⌈1 / δ⌉₊ : ℤ) + 2
      (Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N).filter (fun p ↦ ‖squareLatticePoint δ p‖ ≤ 1) := rfl

@[simp] theorem zero_mem_unitDiscSqFinset (δ : ℝ) : (0, 0) ∈ unitDiscSqFinset δ := by
  simp [unitDiscSqFinset_def]; omega

/-- Nearest-neighbor points in $\mathbb{Z}^2$ map to complex points at Euclidean distance $\delta$
for $\delta \ge 0$. -/
theorem squareLatticePoint_neighbor_norm {δ : ℝ} (hδ : 0 ≤ δ) {p q : ℤ × ℤ}
    (hq : q ∈ squareLatticeNeighbors p) :
    ‖squareLatticePoint δ q - squareLatticePoint δ p‖ = δ := by
  rw [mem_squareLatticeNeighbors_iff] at hq
  have hxy : (|p.1 - q.1| = 1 ∧ |p.2 - q.2| = 0) ∨ (|p.1 - q.1| = 0 ∧ |p.2 - q.2| = 1) := by
    have := abs_nonneg (p.1 - q.1); have := abs_nonneg (p.2 - q.2); omega
  rw [← sq_eq_sq₀ (norm_nonneg _) hδ, Complex.sq_norm, normSq_apply]
  have hsq : ((q.1 : ℝ) - p.1) ^ 2 + ((q.2 : ℝ) - p.2) ^ 2 = 1 := by
    rw [← sq_abs ((q.1 : ℝ) - p.1), ← sq_abs ((q.2 : ℝ) - p.2), abs_sub_comm (q.1 : ℝ),
      ← Int.cast_sub, ← Int.cast_abs, abs_sub_comm (q.2 : ℝ), ← Int.cast_sub, ← Int.cast_abs]
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  simp only [sub_re, sub_im, squareLatticePoint_re, squareLatticePoint_im]
  linear_combination δ ^ 2 * hsq

/-- Every $z \in \mathbb{C}$ lies within Euclidean distance $2\delta$ of its floored square-lattice
point for $\delta > 0$. -/
theorem approx_squareLatticePoint {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    dist z (squareLatticePoint δ (⌊z.re / δ⌋, ⌊z.im / δ⌋)) ≤ 2 * δ := by
  set p : ℤ × ℤ := (⌊z.re / δ⌋, ⌊z.im / δ⌋)
  have hc (x : ℝ) : |x - δ * (⌊x / δ⌋ : ℝ)| ≤ δ := by
    have := mul_le_mul_of_nonneg_left (Int.sub_one_lt_floor (x / δ)).le hδ.le
    have := mul_le_mul_of_nonneg_left (Int.floor_le (x / δ)) hδ.le
    have : δ * (x / δ) = x := mul_div_cancel₀ _ hδ.ne'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have : |(z - squareLatticePoint δ p).re| ≤ δ := by simpa [p] using hc z.re
  have : |(z - squareLatticePoint δ p).im| ≤ δ := by simpa [p] using hc z.im
  rw [dist_eq_norm]; linarith [Complex.norm_le_abs_re_add_abs_im (z - squareLatticePoint δ p)]

@[simp, grind =] theorem mem_unitDiscSqFinset_iff {δ : ℝ} (hδ : 0 < δ) {p : ℤ × ℤ} :
    p ∈ unitDiscSqFinset δ ↔ ‖squareLatticePoint δ p‖ ≤ 1 := by
  simp only [unitDiscSqFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    and_iff_right_iff_imp]; intro hp
  have hb (k : ℤ) (hk : |δ * (k : ℝ)| ≤ 1) :
      -((⌈1 / δ⌉₊ : ℤ) + 2) ≤ k ∧ k ≤ (⌈1 / δ⌉₊ : ℤ) + 2 := by
    rw [abs_mul, abs_of_pos hδ, ← le_div_iff₀' hδ] at hk
    have hk' := abs_le.mp (by linarith [Nat.le_ceil (1 / δ)] : |(k : ℝ)| ≤ (⌈1 / δ⌉₊ : ℝ) + 2)
    exact ⟨by exact_mod_cast hk'.1, by exact_mod_cast hk'.2⟩
  exact ⟨hb p.1 (by simpa using (Complex.abs_re_le_norm (squareLatticePoint δ p)).trans hp),
    hb p.2 (by simpa using (Complex.abs_im_le_norm (squareLatticePoint δ p)).trans hp)⟩

private lemma exists_int_step {Q : ℤ → Prop} : ∀ (n : ℕ) {a b : ℤ}, (b - a).natAbs = n →
    Q a → ¬ Q b →
    ∃ m : ℤ, (∃ k : ℤ, (m = k + 1 ∨ m = k - 1) ∧ Q k) ∧ ¬ Q m ∧ min a b ≤ m ∧ m ≤ max a b :=
  Nat.rec (fun {a b} hn ha hb ↦ absurd (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hn) ▸ ha) hb)
    fun _ ih {a b} hn ha hb ↦ by
      let s : ℤ := if a < b then a + 1 else a - 1
      by_cases hs : Q s
      · obtain ⟨m, hk, hm, hlo, hhi⟩ := ih (a := s) (b := b)
          (by dsimp [s]; split_ifs <;> omega) hs hb
        exact ⟨m, hk, hm, by dsimp [s] at hlo; split_ifs at hlo <;> omega,
          by dsimp [s] at hhi; split_ifs at hhi <;> omega⟩
      · exact ⟨s, ⟨a, by dsimp [s]; split_ifs <;> omega, ha⟩, hs,
          by dsimp [s]; split_ifs <;> omega, by dsimp [s]; split_ifs <;> omega⟩

private lemma exists_lattice_step {P : ℤ × ℤ → Prop} {p₀ p₁ : ℤ × ℤ} (h₀ : P p₀) (h₁ : ¬ P p₁) :
    ∃ q : ℤ × ℤ, (∃ p : ℤ × ℤ, P p ∧ q ∈ squareLatticeNeighbors p) ∧ ¬ P q ∧
      min p₀.1 p₁.1 ≤ q.1 ∧ q.1 ≤ max p₀.1 p₁.1 ∧ min p₀.2 p₁.2 ≤ q.2 ∧ q.2 ≤ max p₀.2 p₁.2 := by
  by_cases hm : P (p₁.1, p₀.2)
  · obtain ⟨m, ⟨k, hstep, hk⟩, hnq, hlo, hhi⟩ := exists_int_step (Q := fun y ↦ P (p₁.1, y))
      _ rfl hm (show ¬ P (p₁.1, p₁.2) from h₁)
    refine ⟨(p₁.1, m), ⟨(p₁.1, k), hk, ?_⟩, hnq, min_le_right _ _, le_max_right _ _, hlo, hhi⟩
    rcases hstep with rfl | rfl <;> simp [sub_add_cancel_left]
  · obtain ⟨m, ⟨k, hstep, hk⟩, hnq, hlo, hhi⟩ := exists_int_step (Q := fun x ↦ P (x, p₀.2))
      _ rfl (show P (p₀.1, p₀.2) from h₀) hm
    refine ⟨(m, p₀.2), ⟨(k, p₀.2), hk, ?_⟩, hnq, hlo, hhi, min_le_left _ _, le_max_left _ _⟩
    rcases hstep with rfl | rfl <;> simp [sub_add_cancel_left]

private lemma exists_squareExtBoundary_near {δ : ℝ} (hδ : 0 < δ) (hδ8 : δ < 1 / 8) {w : ℂ}
    (hw : ‖w‖ = 1) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (him : 0 ≤ sgn * w.im) :
    ∃ q ∈ squareExtBoundary (unitDiscSqFinset δ), 2 ≤ sgn * (q.2 : ℝ) ∧
      dist w (squareLatticePoint δ q) ≤ 22 * δ := by
  let u : ℂ := ((sgn * 3 * δ : ℝ) : ℂ) * I
  let zin : ℂ := ((1 - 6 * δ : ℝ) : ℂ) * w + u; let zout : ℂ := ((1 + 6 * δ : ℝ) : ℂ) * w + u
  have hu : ‖u‖ = 3 * δ := by
    rcases hsgn with rfl | rfl <;> simp [u, Complex.norm_real, abs_of_pos hδ]
  have hcw (c : ℝ) (hc : 0 ≤ c) : ‖(c : ℂ) * w‖ = c := by
    rw [norm_mul, Complex.norm_real, hw, mul_one, Real.norm_eq_abs, abs_of_nonneg hc]
  have hzin : ‖zin‖ ≤ 1 - 3 * δ :=
    (norm_add_le _ _).trans (by rw [hcw _ (by linarith), hu]; linarith)
  have hzout : 1 + 3 * δ ≤ ‖zout‖ := by
    have htri := norm_sub_norm_le (((1 + 6 * δ : ℝ) : ℂ) * w) (-u)
    rw [sub_neg_eq_add, hcw _ (by linarith), norm_neg, hu] at htri; dsimp only [zout]; linarith
  let p₀ : ℤ × ℤ := (⌊zin.re / δ⌋, ⌊zin.im / δ⌋); let p₁ : ℤ × ℤ := (⌊zout.re / δ⌋, ⌊zout.im / δ⌋)
  have hd₀ := approx_squareLatticePoint hδ zin; have hd₁ := approx_squareLatticePoint hδ zout
  have hp₀_norm : ‖squareLatticePoint δ p₀‖ ≤ 1 := by
    have h := norm_le_insert' (squareLatticePoint δ p₀) zin
    rw [← dist_eq_norm, dist_comm] at h; linarith
  have hp₁_norm : 1 < ‖squareLatticePoint δ p₁‖ := by
    have h := norm_le_insert' zout (squareLatticePoint δ p₁); rw [← dist_eq_norm] at h; linarith
  obtain ⟨q, ⟨p, hp, hqp⟩, hnq, hx1, hx2, hy1, hy2⟩ := exists_lattice_step
    ((mem_unitDiscSqFinset_iff hδ).mpr hp₀_norm)
    (fun h ↦ hp₁_norm.not_ge ((mem_unitDiscSqFinset_iff hδ).mp h))
  refine ⟨q, ⟨hnq, p, hp, hqp⟩, ?_, ?_⟩
  · have hi (c : ℝ) (hc : 0 ≤ c) : 2 ≤ sgn * (⌊(((c : ℝ) : ℂ) * w + u).im / δ⌋ : ℝ) := by
      have hmul : 3 * δ ≤ sgn * (((c : ℝ) : ℂ) * w + u).im := by
        rcases hsgn with rfl | rfl <;>
          (simp only [u, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, I_re, I_im,
            mul_one]; nlinarith)
      have hdiv : 3 ≤ sgn * ((((c : ℝ) : ℂ) * w + u).im / δ) := by
        rw [← mul_div_assoc]; exact (le_div_iff₀ hδ).mpr hmul
      rcases hsgn with rfl | rfl
      · linarith [Int.sub_one_lt_floor ((((c : ℝ) : ℂ) * w + u).im / δ)]
      · linarith [Int.floor_le ((((c : ℝ) : ℂ) * w + u).im / δ)]
    have h0 : 2 ≤ sgn * (p₀.2 : ℝ) := hi (1 - 6 * δ) (by linarith)
    have h1 : 2 ≤ sgn * (p₁.2 : ℝ) := hi (1 + 6 * δ) (by linarith)
    rcases hsgn with rfl | rfl
    · have : min (p₀.2 : ℝ) (p₁.2 : ℝ) ≤ q.2 := by exact_mod_cast hy1
      simp only [one_mul] at h0 h1 ⊢; linarith [le_min h0 h1]
    · have : (q.2 : ℝ) ≤ max (p₀.2 : ℝ) (p₁.2 : ℝ) := by exact_mod_cast hy2
      linarith [max_le (by linarith : (p₀.2 : ℝ) ≤ -2) (by linarith : (p₁.2 : ℝ) ≤ -2)]
  · have hdp (z : ℂ) (c : ℝ) (hc : |c| = 6 * δ) (hz : z - w = (c : ℂ) * w + u) :
        dist w (squareLatticePoint δ (⌊z.re / δ⌋, ⌊z.im / δ⌋)) ≤ 11 * δ := by
      have hwz : dist w z ≤ 9 * δ := by
        rw [dist_comm, dist_eq_norm, hz]
        have hc' : ‖(c : ℂ) * w‖ = 6 * δ := by
          rw [norm_mul, Complex.norm_real, hw, mul_one, Real.norm_eq_abs, hc]
        exact (norm_add_le _ _).trans (by linarith)
      exact (dist_triangle w z _).trans (by linarith [approx_squareLatticePoint hδ z])
    have hdp0 : dist w (squareLatticePoint δ p₀) ≤ 11 * δ :=
      hdp zin (-6 * δ) (by rw [abs_of_neg (by linarith)]; ring) (by dsimp [zin]; push_cast; ring)
    have hdp1 : dist w (squareLatticePoint δ p₁) ≤ 11 * δ :=
      hdp zout (6 * δ) (abs_of_pos (by positivity)) (by dsimp [zout]; push_cast; ring)
    have hcoord (a b k : ℤ) (hlo : min a b ≤ k) (hhi : k ≤ max a b) (x : ℝ)
        (ha : |x - δ * a| ≤ 11 * δ) (hb : |x - δ * b| ≤ 11 * δ) : |x - δ * k| ≤ 11 * δ := by
      have h1 : min (a : ℝ) (b : ℝ) ≤ k := by exact_mod_cast hlo
      have h2 : (k : ℝ) ≤ max (a : ℝ) (b : ℝ) := by exact_mod_cast hhi
      rcases le_total (a : ℝ) (b : ℝ) with hab | hab <;>
        (simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hab] at h1 h2
         have := mul_le_mul_of_nonneg_left h1 hδ.le; have := mul_le_mul_of_nonneg_left h2 hδ.le
         exact abs_le.mpr ⟨by linarith [(abs_le.mp ha).1, (abs_le.mp hb).1],
           by linarith [(abs_le.mp ha).2, (abs_le.mp hb).2]⟩)
    have hre : |(w - squareLatticePoint δ q).re| ≤ 11 * δ := by
      simpa using hcoord p₀.1 p₁.1 q.1 hx1 hx2 w.re
        (by simpa [sub_re] using (Complex.abs_re_le_norm (w - squareLatticePoint δ p₀)).trans
              (dist_eq_norm w (squareLatticePoint δ p₀) ▸ hdp0))
        (by simpa [sub_re] using (Complex.abs_re_le_norm (w - squareLatticePoint δ p₁)).trans
              (dist_eq_norm w (squareLatticePoint δ p₁) ▸ hdp1))
    have him' : |(w - squareLatticePoint δ q).im| ≤ 11 * δ := by
      simpa using hcoord p₀.2 p₁.2 q.2 hy1 hy2 w.im
        (by simpa [sub_im] using (Complex.abs_im_le_norm (w - squareLatticePoint δ p₀)).trans
              (dist_eq_norm w (squareLatticePoint δ p₀) ▸ hdp0))
        (by simpa [sub_im] using (Complex.abs_im_le_norm (w - squareLatticePoint δ p₁)).trans
              (dist_eq_norm w (squareLatticePoint δ p₁) ▸ hdp1))
    rw [dist_eq_norm]; linarith [Complex.norm_le_abs_re_add_abs_im (w - squareLatticePoint δ q)]

private lemma unitDiscSq_extBoundary_radial {δ : ℝ} (hδ : 0 < δ) {q : ℤ × ℤ}
    (hq : q ∈ squareExtBoundary (unitDiscSqFinset δ)) :
    let z := squareLatticePoint δ q; 0 < ‖z‖ ∧ ‖z / ‖z‖‖ = 1 ∧ dist z (z / ‖z‖) ≤ 22 * δ := by
  intro z; obtain ⟨hnq, p, hp, hqp⟩ := hq
  have hp1 := (mem_unitDiscSqFinset_iff hδ).mp hp
  have hdiff := squareLatticePoint_neighbor_norm hδ.le hqp
  have hle : ‖z‖ ≤ 1 + δ := by have := norm_le_insert' z (squareLatticePoint δ p); linarith
  have hgt : 1 < ‖z‖ := lt_of_not_ge fun h1 ↦ hnq ((mem_unitDiscSqFinset_iff hδ).mpr h1)
  have hz0 : 0 < ‖z‖ := by linarith
  refine ⟨hz0, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz0.le, div_self hz0.ne']
  · rw [dist_eq_norm, show z - z / ‖z‖ = ((1 - 1 / ‖z‖ : ℝ) : ℂ) * z by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv]; push_cast; ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one₀ hz0).mpr hgt.le)), sub_mul,
      div_mul_cancel₀ _ hz0.ne', one_mul]; linarith

/-- Carathéodory square-lattice Dobrushin Ising approximation of $(D, a, b)$ via full-interior
Jordan domain approximations with uniform Carathéodory convergence, Hausdorff domain/arc
convergence, and full compact-subarc exterior-boundary coverage as $\delta \downarrow 0$. -/
def IsDobrushinIsingDomainApprox (D : Set ℂ) (a b : ℂ) (V : ℝ → Finset (ℤ × ℤ))
    (plusArc : ℝ → Set (ℤ × ℤ)) (aMesh bMesh : ℝ → ℂ) : Prop :=
  IsChordalDomain D a b ∧ (∀ δ > 0, (V δ).Nonempty ∧ plusArc δ ⊆ squareExtBoundary (V δ)) ∧
    (∀ᶠ δ in 𝓝[>] 0, (squareExtBoundary (V δ) ∩ plusArc δ).Nonempty ∧
      (squareExtBoundary (V δ) \ plusArc δ).Nonempty) ∧
    Tendsto (fun δ ↦ hausdorffDist (squareLatticePoint δ '' (V δ : Set (ℤ × ℤ))) (closure D))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto aMesh (𝓝[>] 0) (𝓝 a) ∧ Tendsto bMesh (𝓝[>] 0) (𝓝 b) ∧
    ∃ θ₁ θ₂ : ℝ, θ₁ < θ₂ ∧ θ₂ < θ₁ + 2 * Real.pi ∧
      ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 1) ∧ ContinuousOn φ (closedBall 0 1) ∧
        BijOn φ (ball 0 1) D ∧ BijOn φ (closedBall 0 1) (closure D) ∧
        φ (Complex.exp (θ₁ * I)) = a ∧ φ (Complex.exp (θ₂ * I)) = b ∧
        Tendsto (fun δ ↦ hausdorffDist
          (squareLatticePoint δ '' (squareExtBoundary (V δ) ∩ plusArc δ))
          (jordanBoundaryArc φ θ₁ θ₂)) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun δ ↦ hausdorffDist
          (squareLatticePoint δ '' (squareExtBoundary (V δ) \ plusArc δ))
          (jordanBoundaryArc φ θ₂ (θ₁ + 2 * Real.pi))) (𝓝[>] 0) (𝓝 0) ∧
        ∃ (D_δ : ℝ → Set ℂ) (ψ_δ : ℝ → ℂ → ℂ),
          (∀ᶠ δ in 𝓝[>] 0, DifferentiableOn ℂ (ψ_δ δ) (ball 0 1) ∧
            ContinuousOn (ψ_δ δ) (closedBall 0 1) ∧ BijOn (ψ_δ δ) (ball 0 1) (D_δ δ) ∧
            BijOn (ψ_δ δ) (closedBall 0 1) (closure (D_δ δ)) ∧
            ∀ p : ℤ × ℤ, p ∈ V δ ↔ squareLatticePoint δ p ∈ closure (D_δ δ)) ∧
          TendstoUniformlyOn ψ_δ φ (𝓝[>] 0) (closedBall 0 1) ∧
          (∀ r : ℝ, 0 < r → θ₁ + r < θ₂ - r → ∀ᶠ δ in 𝓝[>] 0, ∀ q ∈ squareExtBoundary (V δ),
            (∃ w ∈ jordanBoundaryArc (ψ_δ δ) (θ₁ + r) (θ₂ - r),
              dist (squareLatticePoint δ q) w ≤ 2 * δ) → q ∈ plusArc δ) ∧
          (∀ r : ℝ, 0 < r → θ₂ + r < θ₁ + 2 * Real.pi - r → ∀ᶠ δ in 𝓝[>] 0,
            ∀ q ∈ squareExtBoundary (V δ),
              (∃ w ∈ jordanBoundaryArc (ψ_δ δ) (θ₂ + r) (θ₁ + 2 * Real.pi - r),
                dist (squareLatticePoint δ q) w ≤ 2 * δ) → q ∉ plusArc δ)

@[simp, grind =]
theorem isDobrushinIsingDomainApprox_iff (D : Set ℂ) (a b : ℂ) (V : ℝ → Finset (ℤ × ℤ))
    (plusArc : ℝ → Set (ℤ × ℤ)) (aMesh bMesh : ℝ → ℂ) :
    IsDobrushinIsingDomainApprox D a b V plusArc aMesh bMesh ↔
      IsChordalDomain D a b ∧ (∀ δ > 0, (V δ).Nonempty ∧ plusArc δ ⊆ squareExtBoundary (V δ)) ∧
        (∀ᶠ δ in 𝓝[>] 0, (squareExtBoundary (V δ) ∩ plusArc δ).Nonempty ∧
          (squareExtBoundary (V δ) \ plusArc δ).Nonempty) ∧
        Tendsto (fun δ ↦ hausdorffDist (squareLatticePoint δ '' (V δ : Set (ℤ × ℤ))) (closure D))
          (𝓝[>] 0) (𝓝 0) ∧
        Tendsto aMesh (𝓝[>] 0) (𝓝 a) ∧ Tendsto bMesh (𝓝[>] 0) (𝓝 b) ∧
        ∃ θ₁ θ₂ : ℝ, θ₁ < θ₂ ∧ θ₂ < θ₁ + 2 * Real.pi ∧
          ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 1) ∧ ContinuousOn φ (closedBall 0 1) ∧
            BijOn φ (ball 0 1) D ∧ BijOn φ (closedBall 0 1) (closure D) ∧
            φ (Complex.exp (θ₁ * I)) = a ∧ φ (Complex.exp (θ₂ * I)) = b ∧
            Tendsto (fun δ ↦ hausdorffDist
              (squareLatticePoint δ '' (squareExtBoundary (V δ) ∩ plusArc δ))
              (jordanBoundaryArc φ θ₁ θ₂)) (𝓝[>] 0) (𝓝 0) ∧
            Tendsto (fun δ ↦ hausdorffDist
              (squareLatticePoint δ '' (squareExtBoundary (V δ) \ plusArc δ))
              (jordanBoundaryArc φ θ₂ (θ₁ + 2 * Real.pi))) (𝓝[>] 0) (𝓝 0) ∧
            ∃ (D_δ : ℝ → Set ℂ) (ψ_δ : ℝ → ℂ → ℂ),
              (∀ᶠ δ in 𝓝[>] 0, DifferentiableOn ℂ (ψ_δ δ) (ball 0 1) ∧
                ContinuousOn (ψ_δ δ) (closedBall 0 1) ∧ BijOn (ψ_δ δ) (ball 0 1) (D_δ δ) ∧
                BijOn (ψ_δ δ) (closedBall 0 1) (closure (D_δ δ)) ∧
                ∀ p : ℤ × ℤ, p ∈ V δ ↔ squareLatticePoint δ p ∈ closure (D_δ δ)) ∧
              TendstoUniformlyOn ψ_δ φ (𝓝[>] 0) (closedBall 0 1) ∧
              (∀ r : ℝ, 0 < r → θ₁ + r < θ₂ - r → ∀ᶠ δ in 𝓝[>] 0, ∀ q ∈ squareExtBoundary (V δ),
                (∃ w ∈ jordanBoundaryArc (ψ_δ δ) (θ₁ + r) (θ₂ - r),
                  dist (squareLatticePoint δ q) w ≤ 2 * δ) → q ∈ plusArc δ) ∧
              (∀ r : ℝ, 0 < r → θ₂ + r < θ₁ + 2 * Real.pi - r → ∀ᶠ δ in 𝓝[>] 0,
                ∀ q ∈ squareExtBoundary (V δ),
                  (∃ w ∈ jordanBoundaryArc (ψ_δ δ) (θ₂ + r) (θ₁ + 2 * Real.pi - r),
                    dist (squareLatticePoint δ q) w ≤ 2 * δ) → q ∉ plusArc δ) := Iff.rfl

/-- Positive non-vacuity witness for `IsDobrushinIsingDomainApprox` on $(\mathbb{D}, -1, 1)$. -/
theorem isDobrushinIsingDomainApprox_unitDisc :
    IsDobrushinIsingDomainApprox (ball (0 : ℂ) 1) (-1) 1 unitDiscSqFinset
      (fun δ ↦ squareExtBoundary (unitDiscSqFinset δ) ∩ {p : ℤ × ℤ | p.2 ≤ 0})
      (fun _ ↦ -1) (fun _ ↦ 1) := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall (0 : ℂ) 1 := closure_ball 0 one_ne_zero
  have hdom : Tendsto (fun δ ↦ hausdorffDist
      (squareLatticePoint δ '' (unitDiscSqFinset δ : Set (ℤ × ℤ))) (closure (ball (0 : ℂ) 1)))
      (𝓝[>] 0) (𝓝 0) :=
    (tendsto_hausdorffDist_unitDisc (L := fun δ ↦ Set.range (squareLatticePoint δ)) fun δ hδ z ↦
      ⟨_, ⟨(⌊z.re / δ⌋, ⌊z.im / δ⌋), rfl⟩, approx_squareLatticePoint hδ z⟩).congr' <| by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ); congr 1; ext v
      simp only [mem_inter_iff, mem_range, mem_closedBall, dist_zero_right, mem_image,
        Finset.mem_coe, mem_unitDiscSqFinset_iff hδ]
      exact ⟨fun ⟨⟨p, hp⟩, hv⟩ ↦ ⟨p, hp.symm ▸ hv, hp⟩, fun ⟨p, hp, hpv⟩ ↦ ⟨⟨p, hpv⟩, hpv ▸ hp⟩⟩
  refine ⟨isChordalDomain_ball, fun δ _ ↦ ⟨⟨(0, 0), zero_mem_unitDiscSqFinset δ⟩,
    inter_subset_left⟩, ?_, hdom, tendsto_const_nhds, tendsto_const_nhds, -Real.pi, 0,
    by linarith [Real.pi_pos], by linarith [Real.pi_pos], id, differentiableOn_id, continuousOn_id,
    bijOn_id _, hcl ▸ bijOn_id _,
    by rw [ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num, by simp,
    ?_, ?_, fun _ ↦ ball 0 1, fun _ ↦ id, ?_, tendstoUniformlyOn_const_id _, fun r hr hgap ↦ ?_,
    fun r hr hgap ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 8)] with δ ⟨hδ, hδ8⟩
    obtain ⟨q1, hq1, hq1_im, _⟩ := exists_squareExtBoundary_near hδ hδ8 (w := -I) (by simp)
      (Or.inr rfl) (by simp)
    obtain ⟨q2, hq2, hq2_im, _⟩ := exists_squareExtBoundary_near hδ hδ8 (w := I) (by simp)
      (Or.inl rfl) (by simp)
    exact ⟨⟨q1, hq1, hq1, by exact_mod_cast (by linarith : (q1.2 : ℝ) ≤ 0)⟩,
      ⟨q2, hq2, fun h ↦ by
        have hle : (q2.2 : ℝ) ≤ 0 := by exact_mod_cast (show q2.2 ≤ 0 from h.2)
        linarith⟩⟩
  · refine tendsto_hausdorffDist_of_eventually_le (r := 1 / 8) (C := 22) (by positivity)
      (by positivity) (fun δ ⟨hδ, _⟩ _ hx ↦ ?_) fun δ ⟨hδ, hδ8⟩ w hw ↦ ?_
    · rcases hx with ⟨q, ⟨hq, _, hqp⟩, rfl⟩
      obtain ⟨hz0, hzn, hzd⟩ := unitDiscSq_extBoundary_radial hδ hq
      refine ⟨_, mem_jordanBoundaryArc_id_lower hzn ?_, hzd⟩
      rw [div_ofReal_im, squareLatticePoint_im]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hδ.le
        (by exact_mod_cast (show q.2 ≤ 0 from hqp))) hz0.le
    · obtain ⟨θ, hθ, rfl⟩ := mem_jordanBoundaryArc_iff.mp hw
      have him := exp_ofReal_mul_I_im_nonpos hθ
      obtain ⟨q, hq, hq_im, hdist⟩ := exists_squareExtBoundary_near hδ hδ8
        (Complex.norm_exp_ofReal_mul_I θ) (Or.inr rfl) (by linarith)
      exact ⟨squareLatticePoint δ q, ⟨q, ⟨hq, hq, by exact_mod_cast (by linarith : (q.2 : ℝ) ≤ 0)⟩,
        rfl⟩, hdist⟩
  · rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
    refine tendsto_hausdorffDist_of_eventually_le (r := 1 / 8) (C := 22) (by positivity)
      (by positivity) (fun δ ⟨hδ, _⟩ _ hx ↦ ?_) fun δ ⟨hδ, hδ8⟩ w hw ↦ ?_
    · rcases hx with ⟨q, ⟨hq, hqn⟩, rfl⟩
      obtain ⟨hz0, hzn, hzd⟩ := unitDiscSq_extBoundary_radial hδ hq
      refine ⟨_, mem_jordanBoundaryArc_id_upper hzn ?_, hzd⟩
      rw [div_ofReal_im, squareLatticePoint_im]
      exact div_nonneg (mul_nonneg hδ.le
        (by exact_mod_cast le_of_not_ge (show ¬ q.2 ≤ 0 from fun h ↦ hqn ⟨hq, h⟩))) hz0.le
    · obtain ⟨θ, hθ, rfl⟩ := mem_jordanBoundaryArc_iff.mp hw
      have him := exp_ofReal_mul_I_im_nonneg hθ
      obtain ⟨q, hq, hq_im, hdist⟩ := exists_squareExtBoundary_near hδ hδ8
        (Complex.norm_exp_ofReal_mul_I θ) (Or.inl rfl) (by linarith)
      exact ⟨squareLatticePoint δ q, ⟨q, ⟨hq, fun h ↦ by
        have hle : (q.2 : ℝ) ≤ 0 := by exact_mod_cast (show q.2 ≤ 0 from h.2)
        linarith⟩, rfl⟩, hdist⟩
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact ⟨differentiableOn_id, continuousOn_id, bijOn_id _, hcl ▸ bijOn_id _, fun p ↦ by
      rw [hcl, mem_closedBall, dist_zero_right]; exact mem_unitDiscSqFinset_iff hδ⟩
  · filter_upwards [unitDisc_lower_arc_im_neg hr hgap, self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ)
      q hq hw
    have him : δ * (q.2 : ℝ) < 0 := by simpa [squareLatticePoint_im] using hδ _ hw
    exact ⟨hq, by exact_mod_cast (mul_neg_iff.mp him).elim (fun h ↦ h.2.le) (fun h ↦ by linarith)⟩
  · rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hgap ⊢
    filter_upwards [unitDisc_upper_arc_im_pos hr hgap, self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ)
      q _ hw hmem
    have him : 0 < δ * (q.2 : ℝ) := by simpa [squareLatticePoint_im] using hδ _ hw
    have hle : (q.2 : ℝ) ≤ 0 := by exact_mod_cast (show q.2 ≤ 0 from hmem.2)
    nlinarith

/-- Negative witness: empty finite sublattices never form a Dobrushin Ising approximation. -/
theorem not_isDobrushinIsingDomainApprox_empty (D : Set ℂ) (a b : ℂ) (plusArc : ℝ → Set (ℤ × ℤ))
    (aMesh bMesh : ℝ → ℂ) : ¬ IsDobrushinIsingDomainApprox D a b (fun _ ↦ ∅) plusArc aMesh bMesh :=
  fun h ↦ Finset.not_nonempty_empty (h.2.1 1 zero_lt_one).1

/-- Negative witness: an empty $+1$ boundary arc never forms a Dobrushin Ising approximation. -/
theorem not_isDobrushinIsingDomainApprox_empty_plusArc (D : Set ℂ) (a b : ℂ)
    (V : ℝ → Finset (ℤ × ℤ)) (aMesh bMesh : ℝ → ℂ) :
    ¬ IsDobrushinIsingDomainApprox D a b V (fun _ ↦ ∅) aMesh bMesh := fun h ↦ by
  obtain ⟨_, ⟨hq, _⟩, _⟩ := (h.2.2.1.and self_mem_nhdsWithin).exists; simp at hq

/-- Negative witness: a constant singleton $\{(0, 0)\}$ never forms a Dobrushin Ising
approximation. -/
theorem not_isDobrushinIsingDomainApprox_singleton_zero (D : Set ℂ) (a b : ℂ)
    (plusArc : ℝ → Set (ℤ × ℤ)) (aMesh bMesh : ℝ → ℂ) :
    ¬ IsDobrushinIsingDomainApprox D a b (fun _ ↦ {(0, 0)}) plusArc aMesh bMesh := by
  rintro ⟨_, _, _, ht, _, _, _, _, _, _, _, _, hcont, _, hbij, _⟩
  exact not_tendsto_hausdorffDist_singleton 0 hcont hbij (by simpa using ht)

end DobrushinDomainApprox

end ProbabilityTheory
