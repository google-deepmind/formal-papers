module

public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Discrete and Probabilistic Frame Potentials

Discrete `p`-frame potentials over `𝕜`, unit-sphere configurations in `ℝ^d`, probabilistic
`p`-frame potentials on `S^{d-1}`, weak* continuity via Stone--Weierstrass, empirical-measure
asymptotics, second-moment matrices, minimizer characterizations for `0 < p ≤ 2`, Welch lower
bounds, and the planar odd-point threshold exponent under standard Lean axioms.

## References

* Radel Ben Av, Xuemei Chen, Assaf Goldberger, Shujie Kang, Kasso A. Okoudjou, *Phase
  transitions for the minimizers of the $p^{th}$ frame potentials in $\mathbb{R}^2$*,
  arXiv:2212.04444 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace FiniteFrame

/-! ### General Finite-Family Potentials -/

/-- Full discrete `p`-frame potential `∑ i, ∑ j, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ p` of `Φ`. -/
def pFramePotential (𝕜 : Type*) [RCLike 𝕜] {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] (p : ℝ) (Φ : ι → E) : ℝ :=
  ∑ i : ι, ∑ j : ι, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ p

/-- Definitional equation for `FiniteFrame.pFramePotential`. -/
theorem pFramePotential_def (𝕜 : Type*) [RCLike 𝕜] {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] (p : ℝ) (Φ : ι → E) :
    pFramePotential 𝕜 p Φ = ∑ i : ι, ∑ j : ι, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ p := by rfl

/-- Off-diagonal discrete `p`-frame potential `∑ i, ∑ j ≠ i, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ p`. -/
def offDiagFramePotential (𝕜 : Type*) [RCLike 𝕜] {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] (p : ℝ) (Φ : ι → E) : ℝ :=
  by classical exact ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ p

/-- Definitional equation for `FiniteFrame.offDiagFramePotential`. -/
theorem offDiagFramePotential_def (𝕜 : Type*) [RCLike 𝕜] {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] (p : ℝ) (Φ : ι → E) :
    offDiagFramePotential 𝕜 p Φ =
      ∑ i : ι, ∑ j ∈ @Finset.erase ι (Classical.decEq ι) Finset.univ i, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ p := by
  rfl

section GeneralPotentials
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- Nonnegativity of `pFramePotential`. -/
theorem pFramePotential_nonneg (p : ℝ) (Φ : ι → E) : 0 ≤ pFramePotential 𝕜 p Φ :=
  pFramePotential_def 𝕜 p Φ ▸ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Real.rpow_nonneg (norm_nonneg _) p

/-- Representation of `offDiagFramePotential` using `[DecidableEq ι]`. -/
theorem offDiagFramePotential_eq_sum_erase [DecidableEq ι] (p : ℝ) (Φ : ι → E) :
    offDiagFramePotential 𝕜 p Φ = ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ p := by
  rw [offDiagFramePotential_def]; congr with i; congr; exact Subsingleton.elim _ _

/-- Nonnegativity of `offDiagFramePotential`. -/
theorem offDiagFramePotential_nonneg (p : ℝ) (Φ : ι → E) : 0 ≤ offDiagFramePotential 𝕜 p Φ := by
  classical rw [offDiagFramePotential_eq_sum_erase]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p

/-- For unit-norm `Φ`, `pFramePotential` splits into `Fintype.card ι + offDiagFramePotential`. -/
theorem pFramePotential_eq_card_add_offDiag {Φ : ι → E} (hΦ : ∀ i, ‖Φ i‖ = 1) (p : ℝ) :
    pFramePotential 𝕜 p Φ = (Fintype.card ι : ℝ) + offDiagFramePotential 𝕜 p Φ := by
  classical
  rw [pFramePotential_def, offDiagFramePotential_eq_sum_erase]
  have hsplit (i : ι) :
      ∑ j : ι, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ p = 1 + ∑ j ∈ Finset.univ.erase i, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ p := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), inner_self_eq_norm_sq_to_K, hΦ i]; simp
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]

private lemma rpow_anti_unit {t p q : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hp : 0 < p) (hpq : p ≤ q) :
    t ^ q ≤ t ^ p :=
  ht₀.eq_or_lt.elim
    (fun h ↦ by rw [← h, Real.zero_rpow (hp.trans_le hpq).ne', Real.zero_rpow hp.ne'])
    (fun h ↦ Real.rpow_le_rpow_of_exponent_ge h ht₁ hpq)

private lemma norm_inner_le_one {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖⟪x, y⟫_𝕜‖ ≤ 1 :=
  (norm_inner_le_norm (𝕜 := 𝕜) x y).trans (by nlinarith [norm_nonneg x, norm_nonneg y])

/-- Antitonicity of `offDiagFramePotential` in `p > 0` for vectors in the closed unit ball. -/
theorem offDiagFramePotential_anti_exp {Φ : ι → E} (hΦ : ∀ i, ‖Φ i‖ ≤ 1) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) : offDiagFramePotential 𝕜 q Φ ≤ offDiagFramePotential 𝕜 p Φ := by
  classical rw [offDiagFramePotential_eq_sum_erase, offDiagFramePotential_eq_sum_erase]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    rpow_anti_unit (norm_nonneg _) (norm_inner_le_one (hΦ i) (hΦ j)) hp hpq

/-- For vectors in the closed unit ball and `0 < p < q`, `offDiagFramePotential` agrees at `p`
and `q` iff every off-diagonal inner product has modulus `0` or `1`. -/
theorem offDiagFramePotential_eq_of_lt_iff {Φ : ι → E} (hΦ : ∀ i, ‖Φ i‖ ≤ 1) {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) :
    offDiagFramePotential 𝕜 q Φ = offDiagFramePotential 𝕜 p Φ ↔
      ∀ i j, i ≠ j → ‖⟪Φ i, Φ j⟫_𝕜‖ = 0 ∨ ‖⟪Φ i, Φ j⟫_𝕜‖ = 1 := by
  classical
  rw [offDiagFramePotential_eq_sum_erase, offDiagFramePotential_eq_sum_erase]
  have hle (i j) : ‖⟪Φ i, Φ j⟫_𝕜‖ ≤ 1 := norm_inner_le_one (hΦ i) (hΦ j)
  have hterm (i j) := rpow_anti_unit (norm_nonneg _) (hle i j) hp hpq.le
  refine ⟨fun heq i j hij ↦ ?_, fun h ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl
      fun j hj ↦ ?_⟩
  · have hsum := (Finset.sum_eq_sum_iff_of_le
      (fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hterm a b)).mp heq i (Finset.mem_univ i)
    have hcell := (Finset.sum_eq_sum_iff_of_le (fun b _ ↦ hterm i b)).mp hsum j
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    rcases (norm_nonneg ⟪Φ i, Φ j⟫_𝕜).eq_or_lt with h0 | hpos
    · exact Or.inl h0.symm
    · exact (hle i j).eq_or_lt.elim Or.inr
        (fun hlt1 ↦ absurd hcell (Real.rpow_lt_rpow_of_exponent_gt hpos hlt1 hpq).ne)
  · rcases h i j (Finset.ne_of_mem_erase hj).symm with h0 | h1
    · simp [h0, Real.zero_rpow (hp.trans hpq).ne', Real.zero_rpow hp.ne']
    · simp [h1]
end GeneralPotentials

/-! ### Euclidean Unit-Sphere Configurations & Discrete Optimization -/

/-- The unit sphere `S^{d-1}` inside `EuclideanSpace ℝ (Fin d)`. -/
abbrev UnitSphereVec (d : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-- An ordered `N`-point configuration on the unit sphere `S^{d-1} ⊂ ℝ^d`. -/
abbrev SphereConfig (N d : ℕ) : Type := Fin N → UnitSphereVec d

private lemma norm_coe_sphere {d : ℕ} (x : UnitSphereVec d) :
    ‖(x : EuclideanSpace ℝ (Fin d))‖ = 1 := norm_eq_of_mem_sphere x

private def stdBasisVec {d : ℕ} (j : Fin d) : UnitSphereVec d :=
  ⟨EuclideanSpace.single j (1 : ℝ), by simp [PiLp.norm_single]⟩

private lemma compact_sphere (d : ℕ) : CompactSpace (UnitSphereVec d) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1)

private lemma int_cont {α : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
    [BorelSpace α] (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ} (hf : Continuous f) :
    Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Off-diagonal `p`-frame potential of `X : SphereConfig N d`. -/
def sphereOffDiagPotential (p : ℝ) {N d : ℕ} (X : SphereConfig N d) : ℝ :=
  offDiagFramePotential ℝ p (fun i ↦ (X i : EuclideanSpace ℝ (Fin d)))

/-- Definitional equation for `FiniteFrame.sphereOffDiagPotential`. -/
theorem sphereOffDiagPotential_def (p : ℝ) {N d : ℕ} (X : SphereConfig N d) :
    sphereOffDiagPotential p X =
      offDiagFramePotential ℝ p (fun i ↦ (X i : EuclideanSpace ℝ (Fin d))) := by rfl

/-- Explicit off-diagonal double sum formula for `sphereOffDiagPotential`. -/
theorem sphereOffDiagPotential_eq_sum_erase (p : ℝ) {N d : ℕ} (X : SphereConfig N d) :
    sphereOffDiagPotential p X = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      |⟪(X i : EuclideanSpace ℝ (Fin d)), (X j : EuclideanSpace ℝ (Fin d))⟫_ℝ| ^ p := by
  rw [sphereOffDiagPotential_def, offDiagFramePotential_eq_sum_erase]
  simp only [Real.norm_eq_abs]

/-- Nonnegativity of `sphereOffDiagPotential`. -/
theorem sphereOffDiagPotential_nonneg (p : ℝ) {N d : ℕ} (X : SphereConfig N d) :
    0 ≤ sphereOffDiagPotential p X := offDiagFramePotential_nonneg p _

/-- Continuity of `sphereOffDiagPotential p` on `(S^{d-1})^N` for `0 < p`. -/
theorem continuous_sphereOffDiagPotential {p : ℝ} (hp : 0 < p) (N d : ℕ) :
    Continuous (sphereOffDiagPotential (N := N) (d := d) p) := by
  rw [funext (sphereOffDiagPotential_eq_sum_erase p)]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_abs.comp <| (continuous_subtypeVal.comp (continuous_apply i)).inner
      (continuous_subtypeVal.comp (continuous_apply j))).rpow_const fun _ ↦ Or.inr hp.le

/-- Nonemptiness of `UnitSphereVec d` whenever `1 ≤ d`. -/
theorem nonempty_unitSphereVec {d : ℕ} (hd : 1 ≤ d) : Nonempty (UnitSphereVec d) :=
  ⟨stdBasisVec ⟨0, hd⟩⟩

/-- Nonemptiness of `SphereConfig N d` whenever `1 ≤ d`. -/
theorem nonempty_sphereConfig {N d : ℕ} (hd : 1 ≤ d) : Nonempty (SphereConfig N d) :=
  ⟨fun _ ↦ stdBasisVec ⟨0, hd⟩⟩

/-- Minimal off-diagonal `p`-frame potential over all `N`-point configurations on `S^{d-1}`. -/
def minSphereOffDiagPotential (p : ℝ) (N d : ℕ) : ℝ :=
  sInf (Set.range (sphereOffDiagPotential (N := N) (d := d) p))

/-- Definitional equation for `FiniteFrame.minSphereOffDiagPotential`. -/
theorem minSphereOffDiagPotential_def (p : ℝ) (N d : ℕ) :
    minSphereOffDiagPotential p N d =
      sInf (Set.range (sphereOffDiagPotential (N := N) (d := d) p)) := by rfl

/-- Every `X` satisfies `minSphereOffDiagPotential p N d ≤ sphereOffDiagPotential p X`. -/
theorem minSphereOffDiagPotential_le {p : ℝ} {N d : ℕ} (X : SphereConfig N d) :
    minSphereOffDiagPotential p N d ≤ sphereOffDiagPotential p X :=
  csInf_le ⟨0, by rintro _ ⟨Y, rfl⟩; exact sphereOffDiagPotential_nonneg p Y⟩ ⟨X, rfl⟩

/-- Existence of a minimizer of `sphereOffDiagPotential p` on `(S^{d-1})^N` (`1 ≤ d`, `0 < p`). -/
theorem exists_sphereOffDiagPotential_eq_min {p : ℝ} {d : ℕ} (hd : 1 ≤ d) (hp : 0 < p) (N : ℕ) :
    ∃ X : SphereConfig N d, sphereOffDiagPotential p X = minSphereOffDiagPotential p N d := by
  have := compact_sphere d; have := nonempty_sphereConfig (N := N) hd
  obtain ⟨X, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_sphereOffDiagPotential hp N d).continuousOn
  exact ⟨X, le_antisymm
    (le_csInf ⟨_, ⟨X, rfl⟩⟩ <| by rintro _ ⟨Y, rfl⟩; exact hmin (Set.mem_univ Y))
    (minSphereOffDiagPotential_le X)⟩

/-! ### Probabilistic `p`-Frame Potential & Weak* Continuity -/

section DoubleIntegralContinuity
private def dblInt {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (K : C(X × X, ℝ))
    (μ : ProbabilityMeasure X) : ℝ :=
  ∫ x, (∫ y, K (x, y) ∂(μ : Measure X)) ∂(μ : Measure X)

private def pureTensor {X : Type*} [TopologicalSpace X] (f g : C(X, ℝ)) : C(X × X, ℝ) :=
  ⟨fun z ↦ f z.1 * g z.2,
    (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)⟩

private lemma dblInt_eq_prod {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (K : C(X × X, ℝ))
    (μ : ProbabilityMeasure X) :
    dblInt K μ = ∫ z, K z ∂((μ : Measure X).prod (μ : Measure X)) :=
  (integral_prod K (int_cont _ K.continuous)).symm

private lemma cont_dblInt {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (K : C(X × X, ℝ)) :
    Continuous (dblInt K) := by
  let S : Set C(X × X, ℝ) := {F | ∃ f g : C(X, ℝ), F = pureTensor f g}
  let A : Subalgebra ℝ C(X × X, ℝ) := Algebra.adjoin ℝ S
  have hsep : A.SeparatesPoints := fun z₁ z₂ hne ↦ by
    have ury {a b : X} (hab : a ≠ b) : ∃ f : C(X, ℝ), f a = 0 ∧ f b = 1 :=
      let ⟨f, h0, h1, _⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
        isClosed_singleton (Set.disjoint_singleton.mpr hab)
      ⟨f, h0 rfl, h1 rfl⟩
    rcases not_and_or.mp (mt (fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2) hne) with h1 | h2
    · obtain ⟨f, ha, hb⟩ := ury h1
      exact ⟨pureTensor f 1, ⟨_, Algebra.subset_adjoin ⟨f, 1, rfl⟩, rfl⟩,
        by simp [pureTensor, ha, hb]⟩
    · obtain ⟨g, ha, hb⟩ := ury h2
      exact ⟨pureTensor 1 g, ⟨_, Algebra.subset_adjoin ⟨1, g, rfl⟩, rfl⟩,
        by simp [pureTensor, ha, hb]⟩
  have hmem {P : C(X × X, ℝ)} (hP : P ∈ A) : Continuous (dblInt P) := by
    have hcl {Q : C(X × X, ℝ)} (hQ : Q ∈ Submonoid.closure S) :
        ∃ f g : C(X, ℝ), Q = pureTensor f g :=
      Submonoid.closure_induction (fun _ h ↦ h) ⟨1, 1, by ext; simp [pureTensor]⟩
        (fun _ _ _ _ ⟨f₁, g₁, h1⟩ ⟨f₂, g₂, h2⟩ ↦
          ⟨f₁ * f₂, g₁ * g₂, by ext; simp [h1, h2, pureTensor]; ring⟩) hQ
    refine Submodule.span_induction (p := fun Q _ ↦ Continuous (dblInt Q)) ?_
      (by simpa [show dblInt (0 : C(X × X, ℝ)) = fun _ ↦ (0 : ℝ) by
            ext; simp [dblInt]] using continuous_const) ?_ ?_
      (show P ∈ Submodule.span ℝ ↑(Submonoid.closure S) from Algebra.adjoin_eq_span ℝ S ▸ hP)
    · intro Q hQ; obtain ⟨f, g, rfl⟩ := hcl hQ
      rw [show dblInt (pureTensor f g) = fun μ : ProbabilityMeasure X ↦
          (∫ x, f x ∂(μ : Measure X)) * (∫ y, g y ∂(μ : Measure X)) from funext fun μ ↦ by
        simp [dblInt, pureTensor, integral_const_mul, integral_mul_const]]
      exact (ProbabilityMeasure.continuous_integral_of_compactSpace f).mul
        (ProbabilityMeasure.continuous_integral_of_compactSpace g)
    · intro P₁ P₂ _ _ h₁ h₂
      rw [show dblInt (P₁ + P₂) = fun μ ↦ dblInt P₁ μ + dblInt P₂ μ from funext fun μ ↦ by
        simp only [dblInt_eq_prod]
        exact integral_add (int_cont _ P₁.continuous) (int_cont _ P₂.continuous)]
      exact h₁.add h₂
    · intro c Q _ hQ
      rw [show dblInt (c • Q) = fun μ ↦ c * dblInt Q μ from funext fun μ ↦ by
        simp [dblInt, integral_const_mul]]
      exact continuous_const.mul hQ
  have hdist (P : C(X × X, ℝ)) (μ : ProbabilityMeasure X) :
      dist (dblInt P μ) (dblInt K μ) ≤ ‖P - K‖ := by
    let ν := (μ : Measure X).prod (μ : Measure X)
    rw [dblInt_eq_prod P μ, dblInt_eq_prod K μ, dist_eq_norm,
      ← integral_sub (int_cont ν P.continuous) (int_cont ν K.continuous)]
    exact (norm_integral_le_integral_norm _).trans ((integral_mono
      (int_cont ν (P - K).continuous.norm) (integrable_const _)
      fun z ↦ ContinuousMap.norm_coe_le_norm (P - K) z).trans_eq (by simp [ν]))
  rw [continuous_iff_continuousAt]; intro μ₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨⟨P, hP⟩, hPK⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      A hsep K (ε / 3) (by linarith)
  filter_upwards [Metric.tendsto_nhds.mp ((hmem hP).continuousAt (x := μ₀))
    (ε / 3) (by linarith)] with μ hμ
  have h1 := dist_comm (dblInt K μ) (dblInt P μ) ▸ hdist P μ
  have h2 := hdist P μ₀; have h3 : ‖P - K‖ < ε / 3 := hPK
  exact (dist_triangle4 _ _ _ _).trans_lt (by linarith)
end DoubleIntegralContinuity

/-- Probabilistic `p`-frame potential `∫∫ |⟪x, y⟫_ℝ| ^ p dμ(y) dμ(x)` on `S^{d-1}`. -/
def probFramePotential (p : ℝ) {d : ℕ} (μ : ProbabilityMeasure (UnitSphereVec d)) : ℝ :=
  ∫ x : UnitSphereVec d, (∫ y : UnitSphereVec d,
    |⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ| ^ p
      ∂(μ : Measure (UnitSphereVec d))) ∂(μ : Measure (UnitSphereVec d))

/-- Definitional equation for `FiniteFrame.probFramePotential`. -/
theorem probFramePotential_def (p : ℝ) {d : ℕ} (μ : ProbabilityMeasure (UnitSphereVec d)) :
    probFramePotential p μ = ∫ x : UnitSphereVec d, (∫ y : UnitSphereVec d,
      |⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ| ^ p
        ∂(μ : Measure (UnitSphereVec d))) ∂(μ : Measure (UnitSphereVec d)) := by rfl

/-- Nonnegativity of `probFramePotential`. -/
theorem probFramePotential_nonneg (p : ℝ) {d : ℕ} (μ : ProbabilityMeasure (UnitSphereVec d)) :
    0 ≤ probFramePotential p μ :=
  probFramePotential_def p μ ▸
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p

private def sphereKernel {p : ℝ} (hp : 0 ≤ p) (d : ℕ) :
    C(UnitSphereVec d × UnitSphereVec d, ℝ) :=
  ⟨fun z ↦ |⟪(z.1 : EuclideanSpace ℝ (Fin d)), (z.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ| ^ p,
    (continuous_abs.comp ((continuous_subtypeVal.comp continuous_fst).inner
      (continuous_subtypeVal.comp continuous_snd))).rpow_const fun _ ↦ Or.inr hp⟩

private lemma probFramePotential_eq_prod {p : ℝ} (hp : 0 ≤ p) {d : ℕ}
    (μ : ProbabilityMeasure (UnitSphereVec d)) :
    probFramePotential p μ = ∫ z, sphereKernel hp d z
      ∂((μ : Measure (UnitSphereVec d)).prod (μ : Measure (UnitSphereVec d))) :=
  have := compact_sphere d
  (probFramePotential_def p μ).trans (dblInt_eq_prod (sphereKernel hp d) μ)

/-- Weak* continuity of `probFramePotential p` (`0 < p`). -/
theorem continuous_probFramePotential {p : ℝ} (hp : 0 < p) (d : ℕ) :
    Continuous (probFramePotential (d := d) p) :=
  have := compact_sphere d
  (show probFramePotential (d := d) p = dblInt (sphereKernel hp.le d) from
    funext fun μ ↦ probFramePotential_def p μ) ▸ cont_dblInt (sphereKernel hp.le d)

/-- Minimal probabilistic `p`-frame potential over Borel probability measures on `S^{d-1}`. -/
def minProbFramePotential (p : ℝ) (d : ℕ) : ℝ :=
  sInf (Set.range (probFramePotential (d := d) p))

/-- Definitional equation for `FiniteFrame.minProbFramePotential`. -/
theorem minProbFramePotential_def (p : ℝ) (d : ℕ) :
    minProbFramePotential p d = sInf (Set.range (probFramePotential (d := d) p)) := by rfl

/-- Every `μ` satisfies `minProbFramePotential p d ≤ probFramePotential p μ`. -/
theorem minProbFramePotential_le {p : ℝ} {d : ℕ} (μ : ProbabilityMeasure (UnitSphereVec d)) :
    minProbFramePotential p d ≤ probFramePotential p μ :=
  csInf_le ⟨0, by rintro _ ⟨ν, rfl⟩; exact probFramePotential_nonneg p ν⟩ ⟨μ, rfl⟩

/-- Existence of a minimizer of `probFramePotential p` (`1 ≤ d`, `0 < p`). -/
theorem exists_probFramePotential_eq_min {p : ℝ} {d : ℕ} (hd : 1 ≤ d) (hp : 0 < p) :
    ∃ μ : ProbabilityMeasure (UnitSphereVec d),
      probFramePotential p μ = minProbFramePotential p d := by
  have := compact_sphere d
  have : Nonempty (ProbabilityMeasure (UnitSphereVec d)) :=
    ⟨⟨Measure.dirac (stdBasisVec ⟨0, hd⟩), Measure.dirac.isProbabilityMeasure⟩⟩
  obtain ⟨μ, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_probFramePotential hp d).continuousOn
  exact ⟨μ, le_antisymm
    (le_csInf ⟨_, ⟨μ, rfl⟩⟩ <| by rintro _ ⟨ν, rfl⟩; exact hmin (Set.mem_univ ν))
    (minProbFramePotential_le μ)⟩

/-! ### Empirical Spherical Measure & Asymptotic Optimality -/

private lemma integral_sum_dirac {α ι : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype ι] (x : ι → α) (f : α → ℝ) :
    ∫ y, f y ∂(∑ i : ι, Measure.dirac (x i)) = ∑ i : ι, f (x i) := by
  rw [← Measure.sum_fintype,
    integral_sum_measure (integrable_sum_measure (fun _ ↦ integrable_dirac (by simp)) .of_finite)]
  simp [integral_dirac]

/-- Empirical probability measure `(1 / N) • ∑ i, δ_{X i}` of `X : SphereConfig N d`. -/
def empiricalSphereMeasure {N d : ℕ} (hN : 1 ≤ N) (X : SphereConfig N d) :
    ProbabilityMeasure (UnitSphereVec d) :=
  ⟨(N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (X i), ⟨by
    simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top N)]⟩⟩

/-- Integration against `empiricalSphereMeasure hN X` averages `f` over `X i`. -/
@[simp]
theorem integral_empiricalSphereMeasure {N d : ℕ} (hN : 1 ≤ N) (X : SphereConfig N d)
    (f : UnitSphereVec d → ℝ) :
    ∫ x, f x ∂(empiricalSphereMeasure hN X : Measure (UnitSphereVec d)) =
      (1 / (N : ℝ)) * ∑ i : Fin N, f (X i) := by
  rw [show (empiricalSphereMeasure hN X : Measure (UnitSphereVec d)) =
      (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (X i) from rfl,
    integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, one_div,
    integral_sum_dirac]

/-- Exact relation between `probFramePotential p (empiricalSphereMeasure hN X)` and
`sphereOffDiagPotential p X`. -/
theorem probFramePotential_empiricalSphereMeasure {p : ℝ} {N d : ℕ} (hN : 1 ≤ N)
    (X : SphereConfig N d) :
    probFramePotential p (empiricalSphereMeasure hN X) =
      1 / (N : ℝ) + (1 / (N : ℝ) ^ 2) * sphereOffDiagPotential p X := by
  rw [probFramePotential_def]; simp_rw [integral_empiricalSphereMeasure hN X, ← Finset.mul_sum]
  rw [show (∑ x : Fin N, ∑ y : Fin N,
      |⟪(X x : EuclideanSpace ℝ (Fin d)), (X y : EuclideanSpace ℝ (Fin d))⟫_ℝ| ^ p) =
      pFramePotential ℝ p (fun i ↦ (X i : EuclideanSpace ℝ (Fin d))) from by
    simp [pFramePotential_def, Real.norm_eq_abs],
    pFramePotential_eq_card_add_offDiag (fun i ↦ norm_coe_sphere (X i)) p,
    Fintype.card_fin, ← sphereOffDiagPotential_def]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp

/-- Product-measure bound
`minSphereOffDiagPotential p N d ≤ N * (N - 1) * minProbFramePotential p d`. -/
theorem minSphereOffDiagPotential_le_mul_minProbFramePotential {p : ℝ} (hp : 0 < p) {d : ℕ}
    (hd : 1 ≤ d) (N : ℕ) :
    minSphereOffDiagPotential p N d ≤
      (N : ℝ) * ((N : ℝ) - 1) * minProbFramePotential p d := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simpa [sphereOffDiagPotential_eq_sum_erase] using
      (minSphereOffDiagPotential_le (p := p) (d := d) Fin.elim0)
  have := compact_sphere d; obtain ⟨μ, hμ⟩ := exists_probFramePotential_eq_min hd hp; rw [← hμ]
  let π : Measure (SphereConfig N d) := Measure.pi fun _ ↦ (μ : Measure (UnitSphereVec d))
  let K := sphereKernel hp.le d
  have hint (i j : Fin N) : Integrable (fun Y : SphereConfig N d ↦ K (Y i, Y j)) π :=
    int_cont π (K.continuous.comp ((continuous_apply i).prodMk (continuous_apply j)))
  have hpair (i : Fin N) : ∀ j ∈ Finset.univ.erase i,
      (∫ Y : SphereConfig N d, K (Y i, Y j) ∂π) = probFramePotential p μ := fun j hj ↦ by
    have hmp := TauCeti.measurePreserving_eval_pair
      (fun _ : Fin N ↦ (μ : Measure (UnitSphereVec d))) (Finset.ne_of_mem_erase hj).symm
    have hmap := integral_map (μ := π) hmp.measurable.aemeasurable
      (K.continuous.aestronglyMeasurable
        (μ := Measure.map (fun x : SphereConfig N d ↦ (x i, x j)) π))
    rw [hmp.map_eq] at hmap; exact hmap.symm.trans (probFramePotential_eq_prod hp.le μ).symm
  have hle : minSphereOffDiagPotential p N d ≤
      ∫ Y : SphereConfig N d, sphereOffDiagPotential p Y ∂π := by
    simpa [π] using integral_mono (integrable_const _)
      (int_cont π (continuous_sphereOffDiagPotential hp N d))
      fun Y ↦ minSphereOffDiagPotential_le Y
  refine hle.trans_eq ?_
  rw [show (fun Y : SphereConfig N d ↦ sphereOffDiagPotential p Y) =
      fun Y ↦ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, K (Y i, Y j) from
      funext fun Y ↦ by simp [sphereOffDiagPotential_eq_sum_erase, K, sphereKernel],
    integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp_rw [fun i ↦ integral_finsetSum (Finset.univ.erase i) fun j _ ↦ hint i j,
    fun i ↦ Finset.sum_congr rfl (hpair i)]
  simp [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hN0), mul_assoc]

/-- Empirical potentials of discrete `(N + 2)`-point minimizers converge to
`minProbFramePotential p d`. -/
theorem tendsto_probFramePotential_empiricalSphereMeasure {p : ℝ} (hp : 0 < p) {d : ℕ}
    (hd : 1 ≤ d) (X : (N : ℕ) → SphereConfig (N + 2) d)
    (hopt : ∀ N, sphereOffDiagPotential p (X N) = minSphereOffDiagPotential p (N + 2) d) :
    Filter.Tendsto
      (fun N : ℕ ↦
        probFramePotential p (empiricalSphereMeasure (Nat.le_add_left 1 (N + 1)) (X N)))
      Filter.atTop (𝓝 (minProbFramePotential p d)) := by
  let inv : ℕ → ℝ := fun N ↦ 1 / ((N + 2 : ℕ) : ℝ)
  have hhi (N : ℕ) :
      probFramePotential p (empiricalSphereMeasure (Nat.le_add_left 1 (N + 1)) (X N)) ≤
        inv N + (1 - inv N) * minProbFramePotential p d := by
    rw [probFramePotential_empiricalSphereMeasure, hopt N]
    have hM0 : ((N + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul := mul_le_mul_of_nonneg_left (minSphereOffDiagPotential_le_mul_minProbFramePotential
      hp hd (N + 2)) (by positivity : 0 ≤ 1 / ((N + 2 : ℕ) : ℝ) ^ 2)
    nlinarith [show 1 / ((N + 2 : ℕ) : ℝ) + (1 / ((N + 2 : ℕ) : ℝ) ^ 2) *
        (((N + 2 : ℕ) : ℝ) * (((N + 2 : ℕ) : ℝ) - 1) * minProbFramePotential p d) =
      inv N + (1 - inv N) * minProbFramePotential p d by dsimp only [inv]; field_simp]
  have hinv : Filter.Tendsto inv Filter.atTop (𝓝 0) :=
    (show inv = fun N : ℕ ↦ 1 / (((N + 1 : ℕ) : ℝ) + 1) by ext N; dsimp [inv]; push_cast; ring) ▸
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hinv.add ((hinv.const_sub 1).mul (tendsto_const_nhds)))
    (fun _ ↦ minProbFramePotential_le _) hhi

/-- Every weak* cluster point of empirical measures of discrete minimizers minimizes
`probFramePotential p`. -/
theorem probFramePotential_eq_min_of_clusterPt {p : ℝ} (hp : 0 < p) {d : ℕ} (hd : 1 ≤ d)
    (X : (N : ℕ) → SphereConfig (N + 2) d)
    (hopt : ∀ N, sphereOffDiagPotential p (X N) = minSphereOffDiagPotential p (N + 2) d)
    {ν : ProbabilityMeasure (UnitSphereVec d)}
    (hν : ClusterPt ν (Filter.map
      (fun N : ℕ ↦ empiricalSphereMeasure (Nat.le_add_left 1 (N + 1)) (X N)) Filter.atTop)) :
    probFramePotential p ν = minProbFramePotential p d :=
  tendsto_nhds_unique' (Filter.map_map ▸
    hν.map (continuous_probFramePotential hp d).continuousAt Filter.tendsto_map :
    ClusterPt (probFramePotential p ν) (Filter.map (probFramePotential p ∘ fun N : ℕ ↦
      empiricalSphereMeasure (Nat.le_add_left 1 (N + 1)) (X N)) Filter.atTop)) (f := id)
    inf_le_left
    (inf_le_right.trans (tendsto_probFramePotential_empiricalSphereMeasure hp hd X hopt))

/-! ### Second-Moment Matrix, Moment Theorem & Welch Bound -/

/-- Second-moment matrix `M(μ)_{a, b} = ∫ x_a x_b dμ(x)` of `μ` on `S^{d-1}`. -/
def secondMomentMatrix {d : ℕ} (μ : ProbabilityMeasure (UnitSphereVec d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦ ∫ x : UnitSphereVec d,
    (x : EuclideanSpace ℝ (Fin d)) a * (x : EuclideanSpace ℝ (Fin d)) b
      ∂(μ : Measure (UnitSphereVec d))

/-- Definitional equation for `FiniteFrame.secondMomentMatrix`. -/
theorem secondMomentMatrix_def {d : ℕ} (μ : ProbabilityMeasure (UnitSphereVec d)) :
    secondMomentMatrix μ = Matrix.of fun a b ↦ ∫ x : UnitSphereVec d,
      (x : EuclideanSpace ℝ (Fin d)) a * (x : EuclideanSpace ℝ (Fin d)) b
        ∂(μ : Measure (UnitSphereVec d)) := by rfl

@[simp]
theorem secondMomentMatrix_apply {d : ℕ} (μ : ProbabilityMeasure (UnitSphereVec d))
    (a b : Fin d) :
    secondMomentMatrix μ a b = ∫ x : UnitSphereVec d,
      (x : EuclideanSpace ℝ (Fin d)) a * (x : EuclideanSpace ℝ (Fin d)) b
        ∂(μ : Measure (UnitSphereVec d)) := by rfl

private def coordProdMap {d : ℕ} (a b : Fin d) : C(UnitSphereVec d, ℝ) :=
  ⟨fun x ↦ (x : EuclideanSpace ℝ (Fin d)) a * (x : EuclideanSpace ℝ (Fin d)) b,
    ((PiLp.continuous_apply 2 _ a).comp continuous_subtypeVal).mul
      ((PiLp.continuous_apply 2 _ b).comp continuous_subtypeVal)⟩

/-- Weak* continuity of `secondMomentMatrix`. -/
theorem continuous_secondMomentMatrix (d : ℕ) : Continuous (secondMomentMatrix (d := d)) :=
  have := compact_sphere d
  continuous_matrix fun a b ↦
    ProbabilityMeasure.continuous_integral_of_compactSpace (coordProdMap a b)

/-- Second-moment matrix of `empiricalSphereMeasure hN X`. -/
theorem secondMomentMatrix_empiricalSphereMeasure {N d : ℕ} (hN : 1 ≤ N) (X : SphereConfig N d) :
    secondMomentMatrix (empiricalSphereMeasure hN X) = Matrix.of fun a b ↦
      (1 / (N : ℝ)) * ∑ i : Fin N,
        (X i : EuclideanSpace ℝ (Fin d)) a * (X i : EuclideanSpace ℝ (Fin d)) b := by
  ext a b; simp [secondMomentMatrix_apply]

/-- Trace of `secondMomentMatrix μ` equals `1`. -/
theorem trace_secondMomentMatrix {d : ℕ} (μ : ProbabilityMeasure (UnitSphereVec d)) :
    Matrix.trace (secondMomentMatrix μ) = 1 := by
  have := compact_sphere d; simp only [Matrix.trace, Matrix.diag_apply, secondMomentMatrix_apply]
  have heq := integral_finsetSum Finset.univ (μ := (μ : Measure (UnitSphereVec d)))
    (f := fun a : Fin d ↦ fun x : UnitSphereVec d ↦ coordProdMap a a x)
    fun a _ ↦ int_cont _ (coordProdMap a a).continuous
  dsimp only [coordProdMap, ContinuousMap.coe_mk] at heq; rw [← heq]
  have hunit (x : UnitSphereVec d) :
      ∑ a : Fin d, (x : EuclideanSpace ℝ (Fin d)) a * (x : EuclideanSpace ℝ (Fin d)) a = 1 := by
    have h := real_inner_self_eq_norm_sq (x : EuclideanSpace ℝ (Fin d))
    rw [norm_coe_sphere x, one_pow, PiLp.inner_apply] at h
    simpa [RCLike.inner_apply, conj_trivial, ← sq] using h
  simp_rw [hunit]; simp

/-- At `p = 2`, `probFramePotential 2 μ = ∑ a, ∑ b, (secondMomentMatrix μ a b) ^ 2`. -/
theorem probFramePotential_two_eq_sum_sq {d : ℕ} (μ : ProbabilityMeasure (UnitSphereVec d)) :
    probFramePotential 2 μ = ∑ a : Fin d, ∑ b : Fin d, (secondMomentMatrix μ a b) ^ 2 := by
  have := compact_sphere d
  let ν := (μ : Measure (UnitSphereVec d)).prod (μ : Measure (UnitSphereVec d))
  rw [probFramePotential_eq_prod (by norm_num : (0 : ℝ) ≤ 2) μ]
  have hker (z : UnitSphereVec d × UnitSphereVec d) :
      sphereKernel (by norm_num : (0 : ℝ) ≤ 2) d z =
      ∑ a : Fin d, ∑ b : Fin d, coordProdMap a b z.1 * coordProdMap a b z.2 := by
    simp only [sphereKernel, ContinuousMap.coe_mk, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, coordProdMap]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, sq,
      Fintype.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hint (a b : Fin d) : Integrable (fun z : UnitSphereVec d × UnitSphereVec d ↦
        coordProdMap a b z.1 * coordProdMap a b z.2) ν :=
    int_cont ν (((coordProdMap a b).continuous.comp continuous_fst).mul
      ((coordProdMap a b).continuous.comp continuous_snd))
  simp_rw [hker]
  rw [integral_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun b _ ↦ hint a b]
  exact Finset.sum_congr rfl fun b _ ↦
    (integral_prod_mul (coordProdMap a b) (coordProdMap a b)).trans
      (sq (secondMomentMatrix μ a b)).symm

/-- Trace-free decomposition `probFramePotential 2 μ = 1 / d + ‖M(μ) - (1 / d) I_d‖_F^2`. -/
theorem probFramePotential_two_eq_inv_add_sq {d : ℕ} (hd : 1 ≤ d)
    (μ : ProbabilityMeasure (UnitSphereVec d)) :
    probFramePotential 2 μ = 1 / (d : ℝ) + ∑ a : Fin d, ∑ b : Fin d,
      (secondMomentMatrix μ a b - (1 / (d : ℝ)) * (1 : Matrix (Fin d) (Fin d) ℝ) a b) ^ 2 := by
  rw [probFramePotential_two_eq_sum_sq]
  have htr : ∑ a : Fin d, secondMomentMatrix μ a a = 1 := by
    simpa [Matrix.trace] using trace_secondMomentMatrix μ
  have hexp (a b : Fin d) :
      (secondMomentMatrix μ a b - (1 / (d : ℝ)) * (1 : Matrix (Fin d) (Fin d) ℝ) a b) ^ 2 =
        (secondMomentMatrix μ a b) ^ 2 - (2 / (d : ℝ)) * (secondMomentMatrix μ a b *
          (1 : Matrix (Fin d) (Fin d) ℝ) a b) +
        (1 / (d : ℝ)) ^ 2 * ((1 : Matrix (Fin d) (Fin d) ℝ) a b) ^ 2 := by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [show ∑ a : Fin d, ∑ b : Fin d, secondMomentMatrix μ a b *
      (1 : Matrix (Fin d) (Fin d) ℝ) a b = 1 by simpa [Matrix.one_apply] using htr,
    show ∑ a : Fin d, ∑ b : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) a b) ^ 2 = (d : ℝ) by
      simp [Matrix.one_apply]]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp; ring

/-- Uniform probability measure `(1 / d) • ∑ j, δ_{e_j}` on the standard basis of `ℝ^d`. -/
def stdBasisProbMeasure {d : ℕ} (hd : 1 ≤ d) : ProbabilityMeasure (UnitSphereVec d) :=
  empiricalSphereMeasure hd (fun j : Fin d ↦ stdBasisVec j)

/-- For `0 < p` and `1 ≤ d`, `probFramePotential p (stdBasisProbMeasure hd) = 1 / d`. -/
theorem probFramePotential_stdBasisProbMeasure {p : ℝ} {d : ℕ} (hd : 1 ≤ d) (hp : 0 < p) :
    probFramePotential p (stdBasisProbMeasure hd) = 1 / (d : ℝ) := by
  rw [stdBasisProbMeasure, probFramePotential_empiricalSphereMeasure hd,
    show sphereOffDiagPotential p (fun j : Fin d ↦ stdBasisVec j) = 0 by
      rw [sphereOffDiagPotential_eq_sum_erase]
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
        simp [stdBasisVec, PiLp.inner_apply, (Finset.ne_of_mem_erase hj).symm,
          Real.zero_rpow hp.ne'], mul_zero, add_zero]

private lemma probFramePotential_two_le {p : ℝ} {d : ℕ} (hp₀ : 0 < p) (hp₂ : p ≤ 2)
    (μ : ProbabilityMeasure (UnitSphereVec d)) :
    probFramePotential 2 μ ≤ probFramePotential p μ := by
  have := compact_sphere d
  rw [probFramePotential_eq_prod (by norm_num : (0 : ℝ) ≤ 2) μ,
    probFramePotential_eq_prod hp₀.le μ]
  refine integral_mono (int_cont _ (sphereKernel _ d).continuous)
    (int_cont _ (sphereKernel _ d).continuous) fun z ↦ rpow_anti_unit (abs_nonneg _) ?_ hp₀ hp₂
  simpa [norm_coe_sphere] using
    abs_real_inner_le_norm (z.1 : EuclideanSpace ℝ (Fin d)) (z.2 : EuclideanSpace ℝ (Fin d))

/-- For `1 ≤ d` and `0 < p ≤ 2`, `minProbFramePotential p d = 1 / d`. -/
theorem minProbFramePotential_eq_inv {p : ℝ} {d : ℕ} (hd : 1 ≤ d) (hp₀ : 0 < p) (hp₂ : p ≤ 2) :
    minProbFramePotential p d = 1 / (d : ℝ) := by
  refine le_antisymm ((minProbFramePotential_le (stdBasisProbMeasure hd)).trans_eq
    (probFramePotential_stdBasisProbMeasure hd hp₀))
    (le_csInf ⟨probFramePotential p (stdBasisProbMeasure hd), ⟨_, rfl⟩⟩ ?_)
  rintro _ ⟨μ, rfl⟩
  refine (le_add_of_nonneg_right <| Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    sq_nonneg _).trans ((probFramePotential_two_eq_inv_add_sq hd μ).symm.trans_le
      (probFramePotential_two_le hp₀ hp₂ μ))

private lemma eq_inv_id_of_sum_sq_sub_eq_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (h : ∑ a : Fin d, ∑ b : Fin d,
      (M a b - (1 / (d : ℝ)) * (1 : Matrix (Fin d) (Fin d) ℝ) a b) ^ 2 = 0) (a b : Fin d) :
    M a b = (1 / (d : ℝ)) * (1 : Matrix (Fin d) (Fin d) ℝ) a b := by
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)).mp h a (Finset.mem_univ a)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ sq_nonneg _)).mp hrow b (Finset.mem_univ b)))

/-- Every minimizer `μ` of `probFramePotential p` (`0 < p ≤ 2`) has
`secondMomentMatrix μ = (1 / d) • 1`. -/
theorem secondMomentMatrix_eq_of_probFramePotential_eq_min {p : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hp₀ : 0 < p) (hp₂ : p ≤ 2) {μ : ProbabilityMeasure (UnitSphereVec d)}
    (hmin : probFramePotential p μ = minProbFramePotential p d) :
    secondMomentMatrix μ = (1 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hle := probFramePotential_two_le hp₀ hp₂ μ
  rw [probFramePotential_two_eq_inv_add_sq hd μ, hmin,
    minProbFramePotential_eq_inv hd hp₀ hp₂] at hle
  ext a b; exact eq_inv_id_of_sum_sq_sub_eq_zero (le_antisymm (by linarith)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) a b

/-- Off-diagonal Welch lower bound `N^2 / d - N ≤ sphereOffDiagPotential p X`
(`0 < p ≤ 2`, `1 ≤ d`). -/
theorem welch_offDiag_lower_bound {p : ℝ} {N d : ℕ} (hd : 1 ≤ d) (hp₀ : 0 < p) (hp₂ : p ≤ 2)
    (X : SphereConfig N d) : (N : ℝ) ^ 2 / (d : ℝ) - (N : ℝ) ≤ sphereOffDiagPotential p X := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [sphereOffDiagPotential_eq_sum_erase]
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
  have hprob : 1 / (d : ℝ) ≤ probFramePotential p (empiricalSphereMeasure hN X) :=
    minProbFramePotential_eq_inv hd hp₀ hp₂ ▸ minProbFramePotential_le _
  rw [probFramePotential_empiricalSphereMeasure hN X] at hprob
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hmul := mul_le_mul_of_nonneg_left hprob (sq_nonneg (N : ℝ))
  nlinarith [show (N : ℝ) ^ 2 * (1 / (d : ℝ)) = (N : ℝ) ^ 2 / (d : ℝ) by ring,
    show (N : ℝ) ^ 2 * (1 / (N : ℝ) + (1 / (N : ℝ) ^ 2) * sphereOffDiagPotential p X) =
      (N : ℝ) + sphereOffDiagPotential p X by field_simp]

/-- At `p = 2` with `1 ≤ d`, equality in the Welch bound holds iff gram-moment sums equal
`(N / d) δ_{a, b}`. -/
theorem sphereOffDiagPotential_two_eq_welch_iff {N d : ℕ} (hd : 1 ≤ d) (X : SphereConfig N d) :
    sphereOffDiagPotential 2 X = (N : ℝ) ^ 2 / (d : ℝ) - (N : ℝ) ↔ ∀ a b : Fin d,
      (∑ i : Fin N, (X i : EuclideanSpace ℝ (Fin d)) a * (X i : EuclideanSpace ℝ (Fin d)) b) =
        if a = b then (N : ℝ) / (d : ℝ) else 0 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [sphereOffDiagPotential_eq_sum_erase]
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let μ := empiricalSphereMeasure hN X
  have hid := probFramePotential_two_eq_inv_add_sq hd μ
  rw [probFramePotential_empiricalSphereMeasure hN X] at hid
  refine ⟨fun heq a b ↦ ?_, fun hcond ↦ ?_⟩
  · have hprob : 1 / (N : ℝ) + (1 / (N : ℝ) ^ 2) * sphereOffDiagPotential 2 X = 1 / (d : ℝ) := by
      rw [heq]; field_simp; ring
    have hab := eq_inv_id_of_sum_sq_sub_eq_zero (by linarith : ∑ i : Fin d, ∑ j : Fin d,
      (secondMomentMatrix μ i j - (1 / (d : ℝ)) * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2 = 0) a b
    simp only [μ, secondMomentMatrix_apply, integral_empiricalSphereMeasure,
      Matrix.one_apply] at hab
    have hmul := congrArg ((N : ℝ) * ·) hab; field_simp at hmul
    split_ifs at hmul ⊢
    · rw [eq_div_iff hd_ne]; linarith
    · exact mul_eq_zero.mp (by linarith : (∑ i : Fin N, (X i : EuclideanSpace ℝ (Fin d)) a *
        (X i : EuclideanSpace ℝ (Fin d)) b) * (d : ℝ) = 0) |>.resolve_right hd_ne
  · have hentry (a b : Fin d) :
        secondMomentMatrix μ a b - (1 / (d : ℝ)) * (1 : Matrix (Fin d) (Fin d) ℝ) a b = 0 := by
      simp only [μ, secondMomentMatrix_apply, integral_empiricalSphereMeasure, hcond a b,
        Matrix.one_apply]; split_ifs <;> · field_simp; ring
    simp only [hentry, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, add_zero] at hid
    have hmul := congrArg ((N : ℝ) ^ 2 * ·) hid; field_simp at hmul ⊢; linarith

/-- Benedetto--Fickus theorem: for `1 ≤ N, d`, `X` is an `(N / d)`-tight frame iff it attains
the off-diagonal Welch bound at `p = 2`. -/
theorem isTight_iff_sphereOffDiagPotential_two_eq_welch {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    (X : SphereConfig N d) :
    IsTight ℝ ((N : ℝ) / (d : ℝ)) (fun i : Fin N ↦ (X i : EuclideanSpace ℝ (Fin d))) ↔
      sphereOffDiagPotential 2 X = (N : ℝ) ^ 2 / (d : ℝ) - (N : ℝ) := by
  rw [sphereOffDiagPotential_two_eq_welch_iff hd X, isTight_iff_frameOp_eq_smul_one,
    and_iff_right (by positivity : (0 : ℝ) < (N : ℝ) / (d : ℝ))]
  let Φ : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦ X i
  have happly (v : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
      frameOp ℝ Φ v a = ∑ b : Fin d, v b * ∑ i : Fin N, Φ i a * Φ i b := by
    rw [frameOp_apply, show (∑ i : Fin N, ⟪Φ i, v⟫_ℝ • Φ i) a =
      ∑ i : Fin N, ⟪Φ i, v⟫_ℝ * Φ i a from by
      change (WithLp.ofLp (∑ i : Fin N, ⟪Φ i, v⟫_ℝ • Φ i)) a = _; simp]
    simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨fun hS a b ↦ ?_, fun hcond ↦ ?_⟩
  · have h := congrArg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
      T (EuclideanSpace.single b (1 : ℝ)) a) hS
    rw [happly] at h; simpa [FunLike.coe_smul, Pi.smul_apply, PiLp.single_apply, eq_comm] using h
  · ext v a; rw [happly v a]
    simp_rw [fun b ↦ show v b * (∑ i : Fin N, Φ i a * Φ i b) =
      if a = b then v b * ((N : ℝ) / (d : ℝ)) else 0 by rw [hcond a b]; split_ifs <;> ring,
      Finset.sum_ite_eq, Finset.mem_univ]; simp [mul_comm]

/-- For `1 ≤ d` and `0 < p < 2`, `X` attains the Welch bound `N^2 / d - N` iff distinct pairs are
orthogonal or collinear and second moments equal `(N / d) δ_{a, b}`. -/
theorem sphereOffDiagPotential_eq_welch_iff {p : ℝ} {N d : ℕ} (hd : 1 ≤ d) (hp₀ : 0 < p)
    (hp₂ : p < 2) (X : SphereConfig N d) :
    sphereOffDiagPotential p X = (N : ℝ) ^ 2 / (d : ℝ) - (N : ℝ) ↔
      (∀ i j, i ≠ j →
        ⟪(X i : EuclideanSpace ℝ (Fin d)), (X j : EuclideanSpace ℝ (Fin d))⟫_ℝ = 0 ∨
          |⟪(X i : EuclideanSpace ℝ (Fin d)), (X j : EuclideanSpace ℝ (Fin d))⟫_ℝ| = 1) ∧
      ∀ a b : Fin d,
        (∑ i : Fin N, (X i : EuclideanSpace ℝ (Fin d)) a * (X i : EuclideanSpace ℝ (Fin d)) b) =
          if a = b then (N : ℝ) / (d : ℝ) else 0 := by
  have hnorm_le (i : Fin N) : ‖(X i : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := (norm_coe_sphere (X i)).le
  have hanti : sphereOffDiagPotential 2 X ≤ sphereOffDiagPotential p X :=
    offDiagFramePotential_anti_exp (𝕜 := ℝ) hnorm_le hp₀ hp₂.le
  have hwelch₂ := welch_offDiag_lower_bound hd (by norm_num : (0 : ℝ) < 2) le_rfl X
  rw [show sphereOffDiagPotential p X = (N : ℝ) ^ 2 / (d : ℝ) - (N : ℝ) ↔
      sphereOffDiagPotential 2 X = sphereOffDiagPotential p X ∧
        sphereOffDiagPotential 2 X = (N : ℝ) ^ 2 / (d : ℝ) - (N : ℝ) from
      ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ h1.symm.trans h2⟩,
    sphereOffDiagPotential_def, sphereOffDiagPotential_def,
    offDiagFramePotential_eq_of_lt_iff hnorm_le hp₀ hp₂, ← sphereOffDiagPotential_def,
    sphereOffDiagPotential_two_eq_welch_iff hd X]
  simp only [Real.norm_eq_abs, abs_eq_zero]

/-! ### Canonical Planar Threshold Exponent & Odd-Point Conjecture -/

/-- Planar perpendicular configuration on `S^1 ⊂ ℝ^2`: `(N + 1) / 2` copies of `e₁` and
`N - (N + 1) / 2` copies of `e₂`. -/
def planarPerpConfig (N : ℕ) : SphereConfig N 2 :=
  fun i ↦ if (i : ℕ) < (N + 1) / 2 then stdBasisVec 0 else stdBasisVec 1

/-- Definitional equation for `FiniteFrame.planarPerpConfig`. -/
theorem planarPerpConfig_def (N : ℕ) (i : Fin N) :
    (planarPerpConfig N i : EuclideanSpace ℝ (Fin 2)) =
      if (i : ℕ) < (N + 1) / 2 then EuclideanSpace.single 0 (1 : ℝ)
      else EuclideanSpace.single 1 (1 : ℝ) := by
  simp only [planarPerpConfig, stdBasisVec]; split_ifs <;> rfl

/-- Exact off-diagonal `p`-frame potential of `planarPerpConfig N` for `0 < p`. -/
theorem sphereOffDiagPotential_planarPerpConfig {p : ℝ} (hp : 0 < p) (N : ℕ) :
    sphereOffDiagPotential p (planarPerpConfig N) =
      (((N + 1) / 2 : ℕ) * ((N + 1) / 2 - 1 : ℕ) +
        (N - (N + 1) / 2 : ℕ) * (N - (N + 1) / 2 - 1 : ℕ) : ℕ) := by
  let m := (N + 1) / 2
  let A : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < m
  have hA : A.card = m := by
    rw [show A = Finset.map (Fin.castLEEmb (by omega : m ≤ N)) Finset.univ by
      ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩,
      Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsum (s : Finset (Fin N)) :
      (∑ i ∈ s, ∑ j ∈ Finset.univ.erase i, if j ∈ s then (1 : ℝ) else 0) =
        ((s.card * (s.card - 1) : ℕ) : ℝ) := by
    have hr (i : Fin N) (hi : i ∈ s) :
        (∑ j ∈ Finset.univ.erase i, if j ∈ s then (1 : ℝ) else 0) = ((s.card - 1 : ℕ) : ℝ) := by
      rw [Finset.sum_boole, show (Finset.univ.erase i).filter (· ∈ s) = s.erase i by
        ext j; simp [Finset.mem_erase, and_comm], Finset.card_erase_of_mem hi]
    rw [Finset.sum_congr rfl hr, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
  have hinner (i j : Fin N) :
      |⟪(planarPerpConfig N i : EuclideanSpace ℝ (Fin 2)),
        (planarPerpConfig N j : EuclideanSpace ℝ (Fin 2))⟫_ℝ| ^ p =
        if (i ∈ A ↔ j ∈ A) then (1 : ℝ) else 0 := by
    rw [planarPerpConfig_def, planarPerpConfig_def]
    by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m <;>
      simp [A, m, hi, hj, PiLp.inner_apply, Real.zero_rpow hp.ne']
  rw [sphereOffDiagPotential_eq_sum_erase, ← Finset.sum_add_sum_compl A]; simp_rw [hinner]
  have h1 : (∑ i ∈ A, ∑ j ∈ Finset.univ.erase i, if (i ∈ A ↔ j ∈ A) then (1 : ℝ) else 0) =
      ((m * (m - 1) : ℕ) : ℝ) := by
    rw [← hA, ← hsum A]
    exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ by simp [hi]
  have h2 : (∑ i ∈ Aᶜ, ∑ j ∈ Finset.univ.erase i, if (i ∈ A ↔ j ∈ A) then (1 : ℝ) else 0) =
      (((N - m) * (N - m - 1) : ℕ) : ℝ) := by
    rw [show N - m = Aᶜ.card by rw [Finset.card_compl, Fintype.card_fin, hA], ← hsum Aᶜ]
    exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [Finset.mem_compl.mp hi]
  rw [h1, h2]; push_cast; rfl

/-- For odd `N` and `0 < p`, `sphereOffDiagPotential p (planarPerpConfig N) = (N - 1)^2 / 2`. -/
theorem sphereOffDiagPotential_planarPerpConfig_odd {p : ℝ} (hp : 0 < p) {N : ℕ} (hN : Odd N) :
    sphereOffDiagPotential p (planarPerpConfig N) = ((N : ℝ) - 1) ^ 2 / 2 := by
  obtain ⟨k, rfl⟩ := hN
  rw [sphereOffDiagPotential_planarPerpConfig hp (2 * k + 1),
    show (2 * k + 1 + 1) / 2 = k + 1 by omega, show 2 * k + 1 - (k + 1) = k by omega,
    Nat.add_sub_cancel]
  rcases k with _ | k <;> [simp; (rw [Nat.add_sub_cancel]; push_cast; ring)]

/-- For even `N` and `0 < p`,
`sphereOffDiagPotential p (planarPerpConfig N) = (N^2 - 2 N) / 2`. -/
theorem sphereOffDiagPotential_planarPerpConfig_even {p : ℝ} (hp : 0 < p) {N : ℕ} (hN : Even N) :
    sphereOffDiagPotential p (planarPerpConfig N) = ((N : ℝ) ^ 2 - 2 * (N : ℝ)) / 2 := by
  obtain ⟨k, rfl⟩ := hN
  rw [sphereOffDiagPotential_planarPerpConfig hp (k + k), show (k + k + 1) / 2 = k by omega,
    show k + k - k = k by omega]
  rcases k with _ | k <;> [simp; (rw [Nat.add_sub_cancel]; push_cast; ring)]

/-- Threshold exponent `p(N)` up to which `planarPerpConfig N` minimizes planar off-diagonal
`p`-frame potential on `S^1`. -/
def planarThresholdExponent (N : ℕ) : ℝ :=
  sSup {p₀ : ℝ | 0 ≤ p₀ ∧ ∀ p ∈ Set.Ioo 0 p₀,
    sphereOffDiagPotential p (planarPerpConfig N) = minSphereOffDiagPotential p N 2}

/-- Definitional equation for `FiniteFrame.planarThresholdExponent`. -/
theorem planarThresholdExponent_def (N : ℕ) :
    planarThresholdExponent N = sSup {p₀ : ℝ | 0 ≤ p₀ ∧ ∀ p ∈ Set.Ioo 0 p₀,
      sphereOffDiagPotential p (planarPerpConfig N) = minSphereOffDiagPotential p N 2} := by rfl

/-- Nonnegativity of `planarThresholdExponent N` for every `N : ℕ`. -/
theorem planarThresholdExponent_nonneg (N : ℕ) : 0 ≤ planarThresholdExponent N := by
  by_cases hbdd : BddAbove {p₀ : ℝ | 0 ≤ p₀ ∧ ∀ p ∈ Set.Ioo 0 p₀,
      sphereOffDiagPotential p (planarPerpConfig N) = minSphereOffDiagPotential p N 2}
  · exact le_csSup hbdd ⟨le_rfl, fun _ hp ↦ absurd (hp.1.trans hp.2) (lt_irrefl _)⟩
  · rw [planarThresholdExponent_def, Real.sSup_of_not_bddAbove hbdd]

/-- Open conjecture on odd-point planar threshold exponents `p(2k + 3)`: `k ↦ p(2k + 3)` is
monotone increasing and converges to `2` as `k → ∞` (Ben Av, Chen, Goldberger, Kang, Okoudjou,
2022). -/
def PlanarOddThresholdConjecture : Prop :=
  Monotone (fun k : ℕ ↦ planarThresholdExponent (2 * k + 3)) ∧
    Filter.Tendsto (fun k : ℕ ↦ planarThresholdExponent (2 * k + 3)) Filter.atTop (𝓝 2)

/-- Definitional equation for `FiniteFrame.PlanarOddThresholdConjecture`. -/
theorem planarOddThresholdConjecture_def :
    PlanarOddThresholdConjecture =
      (Monotone (fun k : ℕ ↦ planarThresholdExponent (2 * k + 3)) ∧
        Filter.Tendsto (fun k : ℕ ↦ planarThresholdExponent (2 * k + 3)) Filter.atTop (𝓝 2)) := by
  rfl

@[simp, grind =]
theorem planarOddThresholdConjecture_iff :
    PlanarOddThresholdConjecture ↔
      Monotone (fun k : ℕ ↦ planarThresholdExponent (2 * k + 3)) ∧
        Filter.Tendsto (fun k : ℕ ↦ planarThresholdExponent (2 * k + 3)) Filter.atTop (𝓝 2) :=
  Iff.rfl
end FiniteFrame
