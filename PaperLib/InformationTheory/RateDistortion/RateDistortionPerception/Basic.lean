module

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.OptimalTransport.Disintegration
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.InformationTheory.KullbackLeibler.SubSigma
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Product

/-!
# Rate–Distortion–Perception Functions, Convexity, and Product Tensorization

This module develops the general measure-theoretic rate–distortion–perception function (RDPF),
its monotonicity and joint convexity under convex perceptual divergences (including squared
quadratic Wasserstein distance), and infinite-product and Hilbert-space tensorization bounds for
relative entropy, mutual information, and squared Wasserstein-2 distance:

1. **General rate–distortion–perception function (`PaperLib.InformationTheory.rdpf`)**: defined
   over Markov kernels $\kappa : \mathcal{X} \to \mathcal{P}(\mathcal{Y})$ minimizing mutual
   information $I(P_X \otimes \kappa)$ subject to expected distortion $\int \Delta \,
   \mathrm{d}(P_X \otimes \kappa) \le D$ and perceptual divergence $d(P_X \Vert \kappa \circ P_X)
   \le P$, together with disintegration equivalences over joint probability laws and couplings on
   standard Borel spaces.
2. **Monotonicity and joint convexity**: non-increasing monotonicity in $(D, P)$, convexity of
   mutual information under fixed source marginal, and joint convexity of $(D, P) \mapsto R(D, P)$
   (including under squared quadratic Wasserstein perception via
   `TauCeti.wassersteinEDist_smul_add_smul_rpow_le`).
3. **Infinite-product and Hilbert-space tensorization**: exact unconditional additivity of
   `klDiv` on arbitrary infinite product measures `Measure.infinitePi`, coordinate superadditivity
   and product equality of mutual information when source coordinates are mutually independent, and
   orthonormal Bessel lower bounds for squared $W_2$ distance and expected squared Hilbert norms.
4. **Domain-authentic non-vacuity witnesses**: explicit evaluations of `rdpf` on a symmetric
   Bernoulli source under Hamming distortion and relative-entropy perception.

## Main definitions

* `PaperLib.InformationTheory.rdpf`: the general measure-theoretic rate–distortion–perception
  function $R(D, P)$ over Markov kernels.
* `PaperLib.InformationTheory.boolHammingCost`: binary Hamming distortion cost on `Bool`.

## Main results

* `PaperLib.InformationTheory.rdpf_def`, `PaperLib.InformationTheory.rdpf_le_of_feasible`,
  `PaperLib.InformationTheory.le_rdpf_iff`, `PaperLib.InformationTheory.rdpf_mono_left`,
  `PaperLib.InformationTheory.rdpf_mono_right`, `PaperLib.InformationTheory.rdpf_mono`,
  `PaperLib.InformationTheory.rdpf_eq_iInf_joint`,
  `PaperLib.InformationTheory.rdpf_eq_iInf_coupling`: monotonicity and coupling characterizations.
* `PaperLib.InformationTheory.mutualInfo_smul_add_smul_le`,
  `PaperLib.InformationTheory.rdpf_convex`,
  `PaperLib.InformationTheory.rdpf_wassersteinSq_convex`: mutual information convexity and joint
  convexity of the RDPF.
* `PaperLib.InformationTheory.klDiv_infinitePi_eq_tsum`,
  `PaperLib.InformationTheory.tsum_mutualInfoRV_le_of_iIndepFun`,
  `PaperLib.InformationTheory.mutualInfoRV_eq_tsum_of_iIndepFun`,
  `PaperLib.InformationTheory.tsum_wassersteinEDist_sq_inner_le`,
  `PaperLib.InformationTheory.tsum_lintegral_enorm_sq_inner_eq`,
  `PaperLib.InformationTheory.tsum_lintegral_enorm_sq_inner_le`: infinite-product KL additivity,
  independent-source mutual information tensorization, and orthonormal Hilbert $W_2^2$ and MSE
  bounds.
* `PaperLib.InformationTheory.boolHammingCost_def`,
  `PaperLib.InformationTheory.rdpf_bernoulliHalf_hamming_zero_zero`,
  `PaperLib.InformationTheory.rdpf_bernoulliHalf_hamming_half_zero`: symmetric Bernoulli
  evaluations.

## References

* Y. Blau and T. Michaeli, *Rethinking Lossy Compression: The Rate-Distortion-Perception Tradeoff*,
  ICML 2019, `arXiv:1901.07821`, DOI `10.48550/arxiv.1901.07821`.
* R. Matsumoto, *Introducing the perception-distortion tradeoff into the rate-distortion theory of
  general information sources*, IEICE Commun. Express 7 (2018), 427–431,
  DOI `10.1587/comex.2018xbl0109`.
* J. Chen, L. Yu, J. Wang, W. Shi, Y. Ge, and W. Tong, *On the Rate-Distortion-Perception
  Function*, IEEE J. Sel. Areas Inf. Theory 3 (2022), 664–673, DOI `10.1109/jsait.2022.3231820`.
* G. Zhang, J. Qian, J. Chen, and A. Khisti, *Universal Rate-Distortion-Perception Representations
  for Lossy Compression*, IEEE Trans. Inform. Theory 71 (2025), 8633–8653,
  DOI `10.1109/tit.2025.3584291`.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006, ISBN `978-0-471-24195-9`, DOI `10.1002/047174882x`.
* C. Villani, *Optimal Transport: Old and New*, Springer-Verlag, 2008,
  DOI `10.1007/978-3-540-71050-9`.
* Giuseppe Serra, Photios A. Stavrou, Marios Kountouris, *On the Rate-Distortion-Perception
  Function for Gaussian Processes*, arXiv:2501.06363 (2025) (source licensed under CC BY 4.0).
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PaperLib.InformationTheory

/-! ### General Rate–Distortion–Perception Function -/

section GeneralRDPF

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The **rate–distortion–perception function** (RDPF) $R(D, P)$ of a source measure $P_X$ under
distortion cost $\Delta : \alpha \times \beta \to [0, \infty]$ and perceptual divergence
$d : \mathcal{P}(\alpha) \times \mathcal{P}(\beta) \to [0, \infty]$, defined as the infimum of
mutual information $I(P_X \otimes \kappa)$ over all Markov kernels $\kappa$ satisfying
$\int \Delta \, \mathrm{d}(P_X \otimes \kappa) \le D$ and $d(P_X \Vert \kappa \circ P_X) \le P$. -/
noncomputable def rdpf (P_X : Measure α) (Δ : α → β → ℝ≥0∞)
    (d : Measure α → Measure β → ℝ≥0∞) (D P : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (κ : Kernel α β) (_ : IsMarkovKernel κ)
    (_ : ∫⁻ z, Function.uncurry Δ z ∂(P_X ⊗ₘ κ) ≤ D)
    (_ : d P_X (κ ∘ₘ P_X) ≤ P),
    mutualInfo (P_X ⊗ₘ κ)

/-- Definitional unfolding of `PaperLib.InformationTheory.rdpf`. -/
theorem rdpf_def (P_X : Measure α) (Δ : α → β → ℝ≥0∞)
    (d : Measure α → Measure β → ℝ≥0∞) (D P : ℝ≥0∞) :
    rdpf P_X Δ d D P =
      ⨅ (κ : Kernel α β) (_ : IsMarkovKernel κ)
        (_ : ∫⁻ z, Function.uncurry Δ z ∂(P_X ⊗ₘ κ) ≤ D)
        (_ : d P_X (κ ∘ₘ P_X) ≤ P),
        mutualInfo (P_X ⊗ₘ κ) := by
  rfl

/-- Any Markov kernel satisfying the distortion and perception constraints upper-bounds `rdpf`. -/
theorem rdpf_le_of_feasible {P_X : Measure α} {Δ : α → β → ℝ≥0∞}
    {d : Measure α → Measure β → ℝ≥0∞} {D P : ℝ≥0∞} (κ : Kernel α β) [IsMarkovKernel κ]
    (hD : ∫⁻ z, Function.uncurry Δ z ∂(P_X ⊗ₘ κ) ≤ D) (hP : d P_X (κ ∘ₘ P_X) ≤ P) :
    rdpf P_X Δ d D P ≤ mutualInfo (P_X ⊗ₘ κ) :=
  iInf₂_le_of_le κ inferInstance (iInf₂_le_of_le hD hP le_rfl)

/-- Lower-bound characterization of `PaperLib.InformationTheory.rdpf`. -/
theorem le_rdpf_iff {P_X : Measure α} {Δ : α → β → ℝ≥0∞}
    {d : Measure α → Measure β → ℝ≥0∞} {D P r : ℝ≥0∞} :
    r ≤ rdpf P_X Δ d D P ↔
      ∀ (κ : Kernel α β) [IsMarkovKernel κ],
        ∫⁻ z, Function.uncurry Δ z ∂(P_X ⊗ₘ κ) ≤ D →
        d P_X (κ ∘ₘ P_X) ≤ P →
        r ≤ mutualInfo (P_X ⊗ₘ κ) := by
  simp only [rdpf_def, le_iInf_iff]

/-- `PaperLib.InformationTheory.rdpf` is non-increasing in the distortion threshold `D`. -/
theorem rdpf_mono_left (P_X : Measure α) (Δ : α → β → ℝ≥0∞)
    (d : Measure α → Measure β → ℝ≥0∞) {D₁ D₂ : ℝ≥0∞} (hD : D₁ ≤ D₂) (P : ℝ≥0∞) :
    rdpf P_X Δ d D₂ P ≤ rdpf P_X Δ d D₁ P :=
  le_rdpf_iff.mpr fun κ _ hD₁ hP ↦ rdpf_le_of_feasible κ (hD₁.trans hD) hP

/-- `PaperLib.InformationTheory.rdpf` is non-increasing in the perception threshold `P`. -/
theorem rdpf_mono_right (P_X : Measure α) (Δ : α → β → ℝ≥0∞)
    (d : Measure α → Measure β → ℝ≥0∞) (D : ℝ≥0∞) {P₁ P₂ : ℝ≥0∞} (hP : P₁ ≤ P₂) :
    rdpf P_X Δ d D P₂ ≤ rdpf P_X Δ d D P₁ :=
  le_rdpf_iff.mpr fun κ _ hD hP₁ ↦ rdpf_le_of_feasible κ hD (hP₁.trans hP)

/-- `PaperLib.InformationTheory.rdpf` is jointly non-increasing in `(D, P)`. -/
theorem rdpf_mono (P_X : Measure α) (Δ : α → β → ℝ≥0∞)
    (d : Measure α → Measure β → ℝ≥0∞) {D₁ D₂ P₁ P₂ : ℝ≥0∞}
    (hD : D₁ ≤ D₂) (hP : P₁ ≤ P₂) :
    rdpf P_X Δ d D₂ P₂ ≤ rdpf P_X Δ d D₁ P₁ :=
  (rdpf_mono_left P_X Δ d hD P₂).trans (rdpf_mono_right P_X Δ d D₁ hP)

section CouplingEquivalence

variable [StandardBorelSpace β] [Nonempty β]

/-- On a standard Borel nonempty target space, `PaperLib.InformationTheory.rdpf` equals the infimum
of mutual information over all joint probability measures `ρ` with first marginal `P_X` satisfying
the distortion and perception bounds. -/
theorem rdpf_eq_iInf_joint (P_X : Measure α) [IsProbabilityMeasure P_X]
    (Δ : α → β → ℝ≥0∞) (d : Measure α → Measure β → ℝ≥0∞) (D P : ℝ≥0∞) :
    rdpf P_X Δ d D P =
      ⨅ (ρ : Measure (α × β)) (_ : IsProbabilityMeasure ρ) (_ : ρ.fst = P_X)
        (_ : ∫⁻ z, Function.uncurry Δ z ∂ρ ≤ D) (_ : d P_X ρ.snd ≤ P),
        mutualInfo ρ := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun ρ hρ ↦ le_iInf₂ fun hfst hD ↦ le_iInf fun hP ↦ ?_
    have hcoup : TauCeti.IsCoupling ρ P_X ρ.snd := ⟨hfst, rfl⟩
    have hcomp : P_X ⊗ₘ ρ.condKernel = ρ := hcoup.compProd_condKernel
    have hsnd : ρ.condKernel ∘ₘ P_X = ρ.snd := hcoup.condKernel_comp
    rw [← hcomp]
    exact rdpf_le_of_feasible ρ.condKernel (hcomp.symm ▸ hD) (hsnd.symm ▸ hP)
  · refine le_rdpf_iff.mpr fun κ _ hD hP ↦ ?_
    have hρ : IsProbabilityMeasure (P_X ⊗ₘ κ) := inferInstance
    have hfst : (P_X ⊗ₘ κ).fst = P_X := Measure.fst_compProd P_X κ
    have hsnd : (P_X ⊗ₘ κ).snd = κ ∘ₘ P_X := Measure.snd_compProd P_X κ
    exact iInf₂_le_of_le (P_X ⊗ₘ κ) hρ
      (iInf₂_le_of_le hfst hD (iInf_le_of_le (hsnd ▸ hP) le_rfl))

/-- Coupling form of `PaperLib.InformationTheory.rdpf`, separating the outer minimization over
target probability laws `P_Y` with `d P_X P_Y ≤ P` from the inner minimization over couplings `ρ`
of `P_X` and `P_Y` with expected distortion at most `D`. -/
theorem rdpf_eq_iInf_coupling (P_X : Measure α) [IsProbabilityMeasure P_X]
    (Δ : α → β → ℝ≥0∞) (d : Measure α → Measure β → ℝ≥0∞) (D P : ℝ≥0∞) :
    rdpf P_X Δ d D P =
      ⨅ (P_Y : Measure β) (_ : IsProbabilityMeasure P_Y) (_ : d P_X P_Y ≤ P)
        (ρ : Measure (α × β)) (_ : TauCeti.IsCoupling ρ P_X P_Y)
        (_ : ∫⁻ z, Function.uncurry Δ z ∂ρ ≤ D),
        mutualInfo ρ := by
  rw [rdpf_eq_iInf_joint]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun P_Y _ ↦ le_iInf₂ fun hP ρ ↦ le_iInf₂ fun hcoup hD ↦ ?_
    have hρ : IsProbabilityMeasure ρ :=
      ⟨by rw [← Set.preimage_univ (f := Prod.fst), ← Measure.fst_apply MeasurableSet.univ,
        hcoup.fst_eq, measure_univ]⟩
    exact iInf₂_le_of_le ρ hρ (iInf₂_le_of_le hcoup.fst_eq hD
      (iInf_le_of_le (hcoup.snd_eq.symm ▸ hP) le_rfl))
  · refine le_iInf₂ fun ρ hρ ↦ le_iInf₂ fun hfst hD ↦ le_iInf fun hP ↦ ?_
    have hsnd : IsProbabilityMeasure ρ.snd :=
      ⟨by rw [Measure.snd_apply MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    exact iInf₂_le_of_le ρ.snd hsnd (iInf₂_le_of_le hP ρ
      (iInf₂_le_of_le ⟨hfst, rfl⟩ hD le_rfl))

end CouplingEquivalence

end GeneralRDPF

/-! ### Convexity of Squared Wasserstein-2 Distance and RDPF -/

section Convexity

private lemma isProbabilityMeasure_smul_add_smul {γ : Type*} [MeasurableSpace γ]
    (μ ν : Measure γ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p q : ℝ≥0∞} (hpq : p + q = 1) :
    IsProbabilityMeasure (p • μ + q • ν) :=
  ⟨by simp [hpq]⟩

/-- Convexity of mutual information $I(\rho)$ over joint finite measures with a common first
marginal. -/
theorem mutualInfo_smul_add_smul_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ₁ ρ₂ : Measure (α × β)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (hfst : ρ₁.fst = ρ₂.fst) {p q : ℝ≥0∞} (hpq : p + q = 1) :
    mutualInfo (p • ρ₁ + q • ρ₂) ≤ p * mutualInfo ρ₁ + q * mutualInfo ρ₂ := by
  have hp_ne : p ≠ ∞ := fun h ↦ by simp [h] at hpq
  have hq_ne : q ≠ ∞ := fun h ↦ by simp [h] at hpq
  let p₀ : ℝ≥0 := p.toNNReal
  let q₀ : ℝ≥0 := q.toNNReal
  have hp₀ : (p₀ : ℝ≥0∞) = p := ENNReal.coe_toNNReal hp_ne
  have hq₀ : (q₀ : ℝ≥0∞) = q := ENNReal.coe_toNNReal hq_ne
  have hpq₀ : p₀ + q₀ = 1 := by
    exact_mod_cast (by rw [ENNReal.coe_add, hp₀, hq₀, hpq] : ((p₀ + q₀ : ℝ≥0) : ℝ≥0∞) = 1)
  have hfst_eq : (p • ρ₁ + q • ρ₂).fst = ρ₁.fst := by
    ext s hs
    rw [Measure.fst_apply hs, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ← Measure.fst_apply hs, ← Measure.fst_apply hs, ← hfst, ← add_mul, hpq, one_mul]
  have hsnd_eq : (p • ρ₁ + q • ρ₂).snd = p • ρ₁.snd + q • ρ₂.snd := by
    ext s hs
    rw [Measure.snd_apply hs, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ← Measure.snd_apply hs, ← Measure.snd_apply hs,
      FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have : IsFiniteMeasure (p • ρ₁.snd) :=
    ⟨by rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top hp_ne.lt_top (measure_lt_top _ _)⟩
  have : IsFiniteMeasure (q • ρ₂.snd) :=
    ⟨by rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top hq_ne.lt_top (measure_lt_top _ _)⟩
  have hprod_eq : (p • ρ₁ + q • ρ₂).fst.prod (p • ρ₁ + q • ρ₂).snd =
      p • (ρ₁.fst.prod ρ₁.snd) + q • (ρ₂.fst.prod ρ₂.snd) := by
    rw [hfst_eq, hsnd_eq, Measure.prod_add, Measure.prod_smul_right,
      Measure.prod_smul_right, hfst]
  rw [mutualInfo_def, mutualInfo_def, mutualInfo_def, hprod_eq, ← hp₀, ← hq₀]
  simpa only [Measure.coe_nnreal_smul] using
    (klDiv_smul_add_smul_le_add (μ₁ := ρ₁) (μ₂ := ρ₂)
      (ν₁ := ρ₁.fst.prod ρ₁.snd) (ν₂ := ρ₂.fst.prod ρ₂.snd) hpq₀)

/-- Joint convexity of $(D, P) \mapsto R(D, P)$ on standard Borel nonempty target spaces whenever
the perceptual divergence $d(P_X \Vert \cdot)$ is convex on probability measures. -/
theorem rdpf_convex {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] (P_X : Measure α) [IsProbabilityMeasure P_X]
    (Δ : α → β → ℝ≥0∞) (d : Measure α → Measure β → ℝ≥0∞)
    (hd_conv : ∀ (ν₁ ν₂ : Measure β) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
      {p q : ℝ≥0∞}, p + q = 1 → d P_X (p • ν₁ + q • ν₂) ≤ p * d P_X ν₁ + q * d P_X ν₂)
    (D₁ D₂ P₁ P₂ : ℝ≥0∞) {p q : ℝ≥0∞} (hpq : p + q = 1) :
    rdpf P_X Δ d (p * D₁ + q * D₂) (p * P₁ + q * P₂) ≤
      p * rdpf P_X Δ d D₁ P₁ + q * rdpf P_X Δ d D₂ P₂ := by
  have hp_ne_top : p ≠ ∞ := fun h ↦ by simp [h] at hpq
  have hq_ne_top : q ≠ ∞ := fun h ↦ by simp [h] at hpq
  rcases eq_or_ne p 0 with rfl | hp0
  · have hq1 : q = 1 := by simpa using hpq
    subst hq1; simp
  rcases eq_or_ne q 0 with rfl | hq0
  · have hp1 : p = 1 := by simpa using hpq
    subst hp1; simp
  rw [rdpf_eq_iInf_joint, rdpf_eq_iInf_joint, rdpf_eq_iInf_joint]
  simp_rw [ENNReal.mul_iInf_of_ne hp0 hp_ne_top, ENNReal.mul_iInf_of_ne hq0 hq_ne_top,
    ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun ρ₁ ↦ le_iInf fun hρ₁ ↦ le_iInf fun hfst₁ ↦ le_iInf fun hD₁ ↦ le_iInf fun hP₁ ↦
    le_iInf fun ρ₂ ↦ le_iInf fun hρ₂ ↦ le_iInf fun hfst₂ ↦ le_iInf fun hD₂ ↦ le_iInf fun hP₂ ↦ ?_
  have hρ : IsProbabilityMeasure (p • ρ₁ + q • ρ₂) :=
    isProbabilityMeasure_smul_add_smul ρ₁ ρ₂ hpq
  have hfst : (p • ρ₁ + q • ρ₂).fst = P_X := by
    ext s hs
    rw [Measure.fst_apply hs, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ← Measure.fst_apply hs, ← Measure.fst_apply hs, hfst₁, hfst₂, ← add_mul, hpq, one_mul]
  have hsnd₁ : IsProbabilityMeasure ρ₁.snd :=
    ⟨by rw [Measure.snd_apply MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsnd₂ : IsProbabilityMeasure ρ₂.snd :=
    ⟨by rw [Measure.snd_apply MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hD : ∫⁻ z, Function.uncurry Δ z ∂(p • ρ₁ + q • ρ₂) ≤ p * D₁ + q * D₂ := by
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul,
      smul_eq_mul]
    exact add_le_add (mul_le_mul_right hD₁ p) (mul_le_mul_right hD₂ q)
  have hP : d P_X (p • ρ₁ + q • ρ₂).snd ≤ p * P₁ + q * P₂ := by
    have hsnd_eq : (p • ρ₁ + q • ρ₂).snd = p • ρ₁.snd + q • ρ₂.snd := by
      ext s hs
      rw [Measure.snd_apply hs, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        ← Measure.snd_apply hs, ← Measure.snd_apply hs,
        FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [hsnd_eq]
    exact (hd_conv ρ₁.snd ρ₂.snd hpq).trans
      (add_le_add (mul_le_mul_right hP₁ p) (mul_le_mul_right hP₂ q))
  have hle : (⨅ (ρ : Measure (α × β)) (_ : IsProbabilityMeasure ρ) (_ : ρ.fst = P_X)
        (_ : ∫⁻ z, Function.uncurry Δ z ∂ρ ≤ p * D₁ + q * D₂)
        (_ : d P_X ρ.snd ≤ p * P₁ + q * P₂), mutualInfo ρ) ≤
      mutualInfo (p • ρ₁ + q • ρ₂) :=
    iInf₂_le_of_le (p • ρ₁ + q • ρ₂) hρ (iInf₂_le_of_le hfst hD (iInf_le_of_le hP le_rfl))
  exact hle.trans (mutualInfo_smul_add_smul_le ρ₁ ρ₂ (hfst₁.trans hfst₂.symm) hpq)

/-- Joint convexity of $(D, P) \mapsto R(D, P)$ under squared quadratic Wasserstein perception
$d(\mu, \nu) = W_2^2(\mu, \nu)$ on any standard Borel nonempty metric space. -/
theorem rdpf_wassersteinSq_convex {α : Type*} [MeasurableSpace α] [PseudoEMetricSpace α]
    [StandardBorelSpace α] [Nonempty α] (hd : Measurable fun z : α × α ↦ edist z.1 z.2)
    (P_X : Measure α) [IsProbabilityMeasure P_X] (Δ : α → α → ℝ≥0∞)
    (D₁ D₂ P₁ P₂ : ℝ≥0∞) {p q : ℝ≥0∞} (hpq : p + q = 1) :
    rdpf P_X Δ (fun μ ν ↦ TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ))
        (p * D₁ + q * D₂) (p * P₁ + q * P₂) ≤
      p * rdpf P_X Δ (fun μ ν ↦ TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ)) D₁ P₁ +
        q * rdpf P_X Δ (fun μ ν ↦ TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ)) D₂ P₂ :=
  rdpf_convex P_X Δ (fun μ ν ↦ TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ))
    (fun ν₁ ν₂ _ _ _ _ hpq' ↦ by
      simpa only [ENNReal.toReal_ofNat] using
        TauCeti.wassersteinEDist_smul_add_smul_rpow_le (p := 2) hd hpq' P_X ν₁ ν₂)
    D₁ D₂ P₁ P₂ hpq

end Convexity

/-! ### Infinite-Product and Hilbert-Space Tensorization -/

section Tensorization

section InfiniteProductKL

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

private noncomputable def finsetProjMeas (X : ι → Type*)
    (t : Finset ι) : (Π i : ι, X i) → (Π i : t, X i) :=
  fun x i ↦ x i.val

private lemma measurable_finsetProjMeas (t : Finset ι) :
    Measurable (finsetProjMeas X t) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply i.val

private lemma map_infinitePi_finsetProj (μ : (i : ι) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (t : Finset ι) :
    (Measure.infinitePi μ).map (finsetProjMeas X t) = Measure.pi (fun i : t ↦ μ i.val) := by
  exact Measure.infinitePi_map_restrict μ

private def cylinderSets (X : ι → Type*) [∀ i, MeasurableSpace (X i)] :
    Set (Set (Π i : ι, X i)) :=
  {S | ∃ (t : Finset ι) (B : Set (Π i : t, X i)),
    MeasurableSet B ∧ S = finsetProjMeas X t ⁻¹' B}

private lemma mem_cylinderSets_empty : (∅ : Set (Π i : ι, X i)) ∈ cylinderSets X :=
  ⟨∅, ∅, MeasurableSet.empty, by ext; simp⟩

private lemma mem_cylinderSets_compl {S : Set (Π i : ι, X i)} (hS : S ∈ cylinderSets X) :
    Sᶜ ∈ cylinderSets X := by
  rcases hS with ⟨t, B, hB, rfl⟩
  exact ⟨t, Bᶜ, hB.compl, rfl⟩

private lemma mem_cylinderSets_inter {S₁ S₂ : Set (Π i : ι, X i)}
    (h₁ : S₁ ∈ cylinderSets X) (h₂ : S₂ ∈ cylinderSets X) :
    S₁ ∩ S₂ ∈ cylinderSets X := by
  classical
  rcases h₁ with ⟨t₁, B₁, hB₁, rfl⟩
  rcases h₂ with ⟨t₂, B₂, hB₂, rfl⟩
  let r₁ : (Π i : (t₁ ∪ t₂ : Finset ι), X i) → (Π i : t₁, X i) :=
    fun y i ↦ y ⟨i.val, Finset.mem_union_left t₂ i.property⟩
  let r₂ : (Π i : (t₁ ∪ t₂ : Finset ι), X i) → (Π i : t₂, X i) :=
    fun y i ↦ y ⟨i.val, Finset.mem_union_right t₁ i.property⟩
  have hr₁ : Measurable r₁ := Measurable.of_eval fun i ↦ measurable_pi_apply _
  have hr₂ : Measurable r₂ := Measurable.of_eval fun i ↦ measurable_pi_apply _
  refine ⟨t₁ ∪ t₂, (r₁ ⁻¹' B₁) ∩ (r₂ ⁻¹' B₂), (hB₁.preimage hr₁).inter (hB₂.preimage hr₂), ?_⟩
  ext x
  rfl

private lemma mem_cylinderSets_union {S₁ S₂ : Set (Π i : ι, X i)}
    (h₁ : S₁ ∈ cylinderSets X) (h₂ : S₂ ∈ cylinderSets X) :
    S₁ ∪ S₂ ∈ cylinderSets X := by
  rw [← compl_compl (S₁ ∪ S₂), compl_union]
  exact mem_cylinderSets_compl (mem_cylinderSets_inter (mem_cylinderSets_compl h₁)
    (mem_cylinderSets_compl h₂))

private lemma generateFrom_cylinderSets :
    MeasurableSpace.generateFrom (cylinderSets X) = MeasurableSpace.pi := by
  refine le_antisymm ?_ ?_
  · rw [MeasurableSpace.generateFrom_le_iff]
    rintro S ⟨t, B, hB, rfl⟩
    exact hB.preimage (measurable_finsetProjMeas t)
  · rw [MeasurableSpace.pi, iSup_le_iff]
    intro i
    rw [MeasurableSpace.comap_le_iff_le_map]
    intro A hA
    apply MeasurableSpace.measurableSet_generateFrom
    let B : Set (Π j : ({i} : Finset ι), X j) :=
      (fun y : (Π j : ({i} : Finset ι), X j) ↦ y ⟨i, Finset.mem_singleton_self i⟩) ⁻¹' A
    refine ⟨{i}, B, hA.preimage (measurable_pi_apply _), ?_⟩
    ext x
    rfl

private lemma exists_cylinderSets_approx (ρ : Measure (Π i : ι, X i)) [IsFiniteMeasure ρ]
    {A : Set (Π i : ι, X i)} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ S ∈ cylinderSets X, ρ (symmDiff A S) ≤ ε := by
  have hpi : IsPiSystem (cylinderSets X) := fun S₁ h₁ S₂ h₂ _ ↦ mem_cylinderSets_inter h₁ h₂
  let C : (E : Set (Π i : ι, X i)) → MeasurableSet E → Prop := fun E _ ↦
    ∀ δ : ℝ≥0∞, 0 < δ → ∃ S ∈ cylinderSets X, ρ (symmDiff E S) ≤ δ
  have hgen : MeasurableSpace.generateFrom (cylinderSets X) = MeasurableSpace.pi :=
    generateFrom_cylinderSets
  have hC : C A hA := by
    refine MeasurableSpace.induction_on_inter hgen.symm hpi (m := MeasurableSpace.pi)
      (C := C) ?_ ?_ ?_ ?_ A hA
    · intro δ _
      exact ⟨∅, mem_cylinderSets_empty, by simp⟩
    · intro S hS δ _
      exact ⟨S, hS, by simp⟩
    · intro E _ hE δ hδ
      obtain ⟨S, hS, hle⟩ := hE δ hδ
      have hsymm : symmDiff Eᶜ Sᶜ = symmDiff E S := by
        ext x; simp [symmDiff]; tauto
      exact ⟨Sᶜ, mem_cylinderSets_compl hS, by rwa [hsymm]⟩
    · intro f hf_disj hf_meas hfC δ hδ
      have hhalf : 0 < δ / 2 := ENNReal.div_pos hδ.ne' ENNReal.ofNat_ne_top
      have hanti : Antitone (fun N : ℕ ↦ ⋃ n ≥ N, f n) := fun m n hmn x hx ↦ by
        simp only [Set.mem_iUnion] at hx ⊢
        obtain ⟨k, hk, hxk⟩ := hx
        exact ⟨k, hmn.trans hk, hxk⟩
      have hmeas_tail : ∀ N : ℕ, NullMeasurableSet (⋃ n ≥ N, f n) ρ := fun N ↦
        (MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ hf_meas n).nullMeasurableSet
      have hinter_empty : (⋂ N : ℕ, ⋃ n ≥ N, f n) = ∅ := by
        ext x
        simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_forall,
          not_exists]
        by_contra h
        push Not at h
        obtain ⟨n₀, _, hx₀⟩ := h 0
        obtain ⟨n₁, hn₁, hx₁⟩ := h (n₀ + 1)
        have hne : n₀ ≠ n₁ := by omega
        exact Set.disjoint_left.mp (hf_disj hne) hx₀ hx₁
      have htend : Tendsto (fun N : ℕ ↦ ρ (⋃ n ≥ N, f n)) atTop (𝓝 0) := by
        have ht := tendsto_measure_iInter_atTop hmeas_tail hanti ⟨0, measure_ne_top ρ _⟩
        rwa [hinter_empty, measure_empty] at ht
      obtain ⟨N, hN⟩ := (htend.eventually (ge_mem_nhds hhalf)).exists
      have hN1_ne_top : (N : ℝ≥0∞) + 1 ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top N, ENNReal.one_ne_top⟩
      have hpos_i : 0 < (δ / 2) / ((N : ℝ≥0∞) + 1) :=
        ENNReal.div_pos hhalf.ne' hN1_ne_top
      choose S hScyl hSbd using fun n ↦ hfC n ((δ / 2) / ((N : ℝ≥0∞) + 1)) hpos_i
      let U : Set (Π i : ι, X i) := ⋃ n ∈ Finset.range N, S n
      have hU : U ∈ cylinderSets X := by
        clear hN hSbd hN1_ne_top hpos_i
        induction N with
        | zero => simp [U, mem_cylinderSets_empty]
        | succ k ih =>
          have hstep :
              (⋃ n ∈ Finset.range (k + 1), S n) = (⋃ n ∈ Finset.range k, S n) ∪ S k := by
            ext x
            simp only [Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, Set.mem_union]
            constructor
            · rintro ⟨i, hi, hxi⟩
              rcases Nat.lt_or_eq_of_le hi with hlt | rfl
              · exact Or.inl ⟨i, hlt, hxi⟩
              · exact Or.inr hxi
            · rintro (⟨i, hlt, hxi⟩ | hxk)
              · exact ⟨i, hlt.le, hxi⟩
              · exact ⟨k, le_rfl, hxk⟩
          rw [show U = ⋃ n ∈ Finset.range (k + 1), S n from rfl, hstep]
          exact mem_cylinderSets_union ih (hScyl k)
      refine ⟨U, hU, ?_⟩
      have hsub : symmDiff (⋃ n, f n) U ⊆
          (⋃ n ≥ N, f n) ∪ ⋃ n ∈ Finset.range N, symmDiff (f n) (S n) := by
        intro x hx
        rcases hx with ⟨hxf, hxU⟩ | ⟨hxU, hxnot⟩
        · obtain ⟨n, hfx⟩ := Set.mem_iUnion.mp hxf
          by_cases hn : n < N
          · right
            refine Set.mem_biUnion (Finset.mem_range.mpr hn) (Or.inl ⟨hfx, fun hxS ↦ ?_⟩)
            exact hxU (Set.mem_biUnion (Finset.mem_range.mpr hn) hxS)
          · left
            exact Set.mem_iUnion₂.mpr ⟨n, not_lt.mp hn, hfx⟩
        · obtain ⟨n, hn, hxS⟩ := Set.mem_iUnion₂.mp hxU
          right
          exact Set.mem_biUnion hn (Or.inr ⟨hxS, fun hfx ↦ hxnot (Set.mem_iUnion.mpr ⟨n, hfx⟩)⟩)
      have hunion : ρ (symmDiff (⋃ n, f n) U) ≤
          ρ (⋃ n ≥ N, f n) + ∑ n ∈ Finset.range N, ρ (symmDiff (f n) (S n)) := by
        calc ρ (symmDiff (⋃ n, f n) U)
            ≤ ρ ((⋃ n ≥ N, f n) ∪ ⋃ n ∈ Finset.range N, symmDiff (f n) (S n)) :=
              measure_mono hsub
          _ ≤ ρ (⋃ n ≥ N, f n) + ρ (⋃ n ∈ Finset.range N, symmDiff (f n) (S n)) :=
              measure_union_le _ _
          _ ≤ ρ (⋃ n ≥ N, f n) + ∑ n ∈ Finset.range N, ρ (symmDiff (f n) (S n)) :=
              add_le_add_right (measure_biUnion_finset_le _ _) _
      have hsum_le : ∑ n ∈ Finset.range N, ρ (symmDiff (f n) (S n)) ≤ δ / 2 := by
        calc ∑ n ∈ Finset.range N, ρ (symmDiff (f n) (S n))
            ≤ ∑ _n ∈ Finset.range N, (δ / 2) / ((N : ℝ≥0∞) + 1) :=
              Finset.sum_le_sum fun n _ ↦ hSbd n
          _ = (N : ℝ≥0∞) * ((δ / 2) / ((N : ℝ≥0∞) + 1)) := by simp
          _ ≤ ((N : ℝ≥0∞) + 1) * ((δ / 2) / ((N : ℝ≥0∞) + 1)) := by gcongr; simp
          _ = δ / 2 := ENNReal.mul_div_cancel (by positivity) hN1_ne_top
      calc ρ (symmDiff (⋃ n, f n) U)
          ≤ ρ (⋃ n ≥ N, f n) + ∑ n ∈ Finset.range N, ρ (symmDiff (f n) (S n)) := hunion
        _ ≤ δ / 2 + δ / 2 := add_le_add hN hsum_le
        _ = δ := ENNReal.add_halves δ
  exact hC ε hε

private lemma abs_sub_clamp_le {a b C : ℝ} (ha : |a| ≤ C) :
    |a - max (-C) (min C b)| ≤ |a - b| := by
  rcases abs_le.mp ha with ⟨ha_lo, ha_hi⟩
  by_cases hb1 : b ≤ C
  · by_cases hb2 : -C ≤ b
    · rw [min_eq_right hb1, max_eq_right hb2]
    · push Not at hb2
      have hmax : max (-C) (min C b) = -C := max_eq_left ((min_le_right C b).trans hb2.le)
      rw [hmax, abs_of_nonneg (sub_nonneg.mpr ha_lo), abs_of_nonneg (by linarith)]
      linarith
  · push Not at hb1
    have hC_nn : -C ≤ C := by linarith
    have hmax : max (-C) (min C b) = C := by rw [min_eq_left hb1.le, max_eq_right hC_nn]
    rw [hmax, abs_of_nonpos (sub_nonpos.mpr ha_hi), abs_of_nonpos (by linarith)]
    linarith

private lemma exists_cylinder_simpleFunc_approx (ρ : Measure (Π i : ι, X i)) [IsFiniteMeasure ρ]
    (s : SimpleFunc (Π i : ι, X i) ℝ) {C : ℝ} (hC : ∀ x, |s x| ≤ C) (hC_nn : 0 ≤ C)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (t : Finset ι) (g : (Π i : t, X i) → ℝ),
      Measurable g ∧ (∀ y, |g y| ≤ C) ∧
      ∫ x, |s x - g (finsetProjMeas X t x)| ∂ρ ≤ δ := by
  classical
  let R := s.range
  let k : ℕ := R.card
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hs_eq : (s : (Π i : ι, X i) → ℝ) =
      fun x ↦ ∑ c ∈ R, (s ⁻¹' {c}).indicator (fun _ ↦ c) x := by
    funext x
    have hx : s x ∈ R := s.mem_range_self x
    rw [Finset.sum_eq_single (s x)]
    · simp
    · intro c _ hcs
      simp [Set.indicator_of_notMem, hcs.symm]
    · intro hxR
      exact absurd hx hxR
  have hpiece : ∀ c ∈ R, ∃ (t : Finset ι) (B : Set (Π i : t, X i)),
      MeasurableSet B ∧
      ρ (symmDiff (s ⁻¹' {c}) (finsetProjMeas X t ⁻¹' B)) ≤
        ENNReal.ofReal ((δ / (k + 1)) / (|c| + 1)) := by
    intro c _
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((δ / (k + 1)) / (|c| + 1)) :=
      ENNReal.ofReal_pos.mpr (div_pos (div_pos hδ hk) (by positivity))
    obtain ⟨S, ⟨t, B, hB, rfl⟩, hle⟩ :=
      exists_cylinderSets_approx ρ (s.measurableSet_fiber c) hpos
    exact ⟨t, B, hB, hle⟩
  choose tc Bc hBc_meas hBc_le using fun c (hc : c ∈ R) ↦ hpiece c hc
  let t : Finset ι := R.attach.biUnion fun c ↦ tc c.val c.property
  let proj : (c : R) → (Π i : t, X i) → (Π i : tc c.val c.property, X i) :=
    fun c y i ↦ y ⟨i.val, Finset.mem_biUnion.mpr ⟨c, Finset.mem_attach R c, i.property⟩⟩
  have hproj : ∀ c : R, Measurable (proj c) :=
    fun c ↦ Measurable.of_eval fun i ↦ measurable_pi_apply _
  let B' : (c : R) → Set (Π i : t, X i) := fun c ↦ proj c ⁻¹' (Bc c.val c.property)
  have hB' : ∀ c : R, MeasurableSet (B' c) :=
    fun c ↦ (hBc_meas c.val c.property).preimage (hproj c)
  let g₀ : (Π i : t, X i) → ℝ :=
    fun y ↦ ∑ c : R, (B' c).indicator (fun _ ↦ (c : ℝ)) y
  have hg₀_meas : Measurable g₀ :=
    Finset.measurable_sum Finset.univ fun c _ ↦
      measurable_const.indicator (hB' c)
  let g : (Π i : t, X i) → ℝ := fun y ↦ max (-C) (min C (g₀ y))
  have hg_meas : Measurable g := measurable_const.max (measurable_const.min hg₀_meas)
  have hg_bdd : ∀ y, |g y| ≤ C := fun y ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine ⟨t, g, hg_meas, hg_bdd, ?_⟩
  have hpoint : ∀ x : Π i : ι, X i,
      |s x - g (finsetProjMeas X t x)| ≤
        ∑ c : R, |(c : ℝ)| *
          |(s ⁻¹' {(c : ℝ)}).indicator (fun _ ↦ (1 : ℝ)) x -
            (finsetProjMeas X (tc c.val c.property) ⁻¹' Bc c.val c.property).indicator (fun _ ↦
                (1 : ℝ)) x| := by
    intro x
    refine (abs_sub_clamp_le (hC x)).trans ?_
    have hcomp_eq : ∀ c : R,
        (finsetProjMeas X t x ∈ B' c) ↔
          (finsetProjMeas X (tc c.val c.property) x ∈ Bc c.val c.property) := fun _ ↦ Iff.rfl
    have hdiff : s x - g₀ (finsetProjMeas X t x) =
        ∑ c : R, (c : ℝ) *
          ((s ⁻¹' {(c : ℝ)}).indicator (fun _ ↦ (1 : ℝ)) x -
            (finsetProjMeas X (tc c.val c.property) ⁻¹' Bc c.val c.property).indicator (fun _ ↦
                (1 : ℝ)) x) := by
      have hsx : s x = ∑ c : R, (s ⁻¹' {(c : ℝ)}).indicator (fun _ ↦ (c : ℝ)) x := by
        rw [Finset.sum_coe_sort R fun c ↦ (s ⁻¹' {c}).indicator (fun _ ↦ c) x]
        exact congrFun hs_eq x
      rw [hsx]
      dsimp only [g₀]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have h2_iff : (x ∈ finsetProjMeas X (tc c.val c.property) ⁻¹' Bc c.val c.property) ↔
          finsetProjMeas X (tc c.val c.property) x ∈ Bc c.val c.property := Iff.rfl
      by_cases h1 : x ∈ s ⁻¹' {(c : ℝ)} <;>
        by_cases h2 : finsetProjMeas X (tc c.val c.property) x ∈ Bc c.val c.property
      · simp [h1, (hcomp_eq c).mpr h2, h2_iff.mpr h2]
      · simp [h1, mt (hcomp_eq c).mp h2, mt h2_iff.mp h2]
      · simp [h1, (hcomp_eq c).mpr h2, h2_iff.mpr h2]
      · simp [h1, mt (hcomp_eq c).mp h2, mt h2_iff.mp h2]
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    rw [abs_mul]
  have hint_piece : ∀ c : R,
      Integrable (fun x ↦
        |(s ⁻¹' {(c : ℝ)}).indicator (fun _ ↦ (1 : ℝ)) x -
          (finsetProjMeas X (tc c.val c.property) ⁻¹' Bc c.val c.property).indicator (fun _ ↦
              (1 : ℝ)) x|) ρ := by
    intro c
    have hA : MeasurableSet (s ⁻¹' {(c : ℝ)}) := s.measurableSet_fiber c.val
    have hB : MeasurableSet (finsetProjMeas X (tc c.val c.property) ⁻¹' Bc c.val c.property) :=
      (hBc_meas c.val c.property).preimage (measurable_finsetProjMeas (tc c.val c.property))
    exact (((integrable_const (1 : ℝ)).indicator hA).sub
      ((integrable_const (1 : ℝ)).indicator hB)).abs
  have hs_int : Integrable (s : (Π i : ι, X i) → ℝ) ρ :=
    Integrable.of_bound s.aestronglyMeasurable C (ae_of_all _ hC)
  have hg_int_ρ : Integrable (fun x ↦ g (finsetProjMeas X t x)) ρ :=
    Integrable.of_bound (hg_meas.comp (measurable_finsetProjMeas t)).aestronglyMeasurable
      C (ae_of_all _ fun x ↦ hg_bdd _)
  have hint_lhs : Integrable (fun x ↦ |s x - g (finsetProjMeas X t x)|) ρ :=
    (hs_int.sub hg_int_ρ).abs
  have hint_rhs : Integrable (fun x ↦ ∑ c : R, |(c : ℝ)| *
      |(s ⁻¹' {(c : ℝ)}).indicator (fun _ ↦ (1 : ℝ)) x -
        (finsetProjMeas X (tc c.val c.property) ⁻¹' Bc c.val c.property).indicator (fun _ ↦
            (1 : ℝ)) x|) ρ :=
    integrable_finsetSum Finset.univ fun c _ ↦ (hint_piece c).const_mul _
  calc ∫ x, |s x - g (finsetProjMeas X t x)| ∂ρ
      ≤ ∫ x, ∑ c : R, |(c : ℝ)| *
          |(s ⁻¹' {(c : ℝ)}).indicator (fun _ ↦ (1 : ℝ)) x -
            (finsetProjMeas X (tc c.val c.property) ⁻¹' Bc c.val c.property).indicator (fun _ ↦
                (1 : ℝ)) x| ∂ρ :=
        integral_mono hint_lhs hint_rhs hpoint
    _ = ∑ c : R, |(c : ℝ)| * ∫ x,
          |(s ⁻¹' {(c : ℝ)}).indicator (fun _ ↦ (1 : ℝ)) x -
            (finsetProjMeas X (tc c.val c.property) ⁻¹' Bc c.val c.property).indicator (fun _ ↦
                (1 : ℝ)) x| ∂ρ := by
        rw [integral_finsetSum _ fun c _ ↦ (hint_piece c).const_mul _]
        exact Finset.sum_congr rfl fun c _ ↦ integral_const_mul _ _
    _ = ∑ c : R, |(c : ℝ)| *
          (ρ (symmDiff (s ⁻¹' {(c : ℝ)})
            (finsetProjMeas X (tc c.val c.property) ⁻¹' Bc c.val c.property))).toReal := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        congr 1
        have hA : MeasurableSet (s ⁻¹' {(c : ℝ)}) := s.measurableSet_fiber c.val
        have hB : MeasurableSet (finsetProjMeas X (tc c.val c.property) ⁻¹' Bc c.val c.property) :=
          (hBc_meas c.val c.property).preimage (measurable_finsetProjMeas (tc c.val c.property))
        have hind_eq : (fun x ↦
            |(s ⁻¹' {(c : ℝ)}).indicator (fun _ ↦ (1 : ℝ)) x -
              (finsetProjMeas X (tc c.val c.property) ⁻¹' Bc c.val c.property).indicator (fun _ ↦
                  (1 : ℝ)) x|) =
            (symmDiff (s ⁻¹' {(c : ℝ)})
              (finsetProjMeas X (tc c.val c.property) ⁻¹' Bc c.val c.property)).indicator
                  (fun _ ↦ (1 : ℝ)) := by
          funext x
          by_cases ha : x ∈ s ⁻¹' {(c : ℝ)} <;>
            by_cases hb : x ∈ finsetProjMeas X (tc c.val c.property) ⁻¹' Bc c.val c.property <;>
            simp [ha, hb, symmDiff]
        rw [hind_eq, integral_indicator_const (1 : ℝ) (hA.symmDiff hB), smul_eq_mul, mul_one,
          Measure.real]
    _ ≤ ∑ c : R, |(c : ℝ)| * ((δ / (k + 1)) / (|(c : ℝ)| + 1)) := by
        refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hto : (ρ (symmDiff (s ⁻¹' {(c : ℝ)})
            (finsetProjMeas X (tc c.val c.property) ⁻¹' Bc c.val c.property))).toReal ≤
            (ENNReal.ofReal ((δ / (k + 1)) / (|(c : ℝ)| + 1))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (hBc_le c.val c.property)
        rwa [ENNReal.toReal_ofReal (div_nonneg (div_nonneg hδ.le hk.le) (by positivity))] at hto
    _ ≤ ∑ _c : R, (δ / (k + 1)) := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        have hlt : |(c : ℝ)| ≤ |(c : ℝ)| + 1 := le_add_of_nonneg_right zero_le_one
        have hpos : (0 : ℝ) < |(c : ℝ)| + 1 := by positivity
        calc |(c : ℝ)| * ((δ / (k + 1)) / (|(c : ℝ)| + 1))
            = (|(c : ℝ)| / (|(c : ℝ)| + 1)) * (δ / (k + 1)) := by ring
          _ ≤ 1 * (δ / (k + 1)) :=
              mul_le_mul_of_nonneg_right ((div_le_one hpos).mpr hlt) (div_nonneg hδ.le hk.le)
          _ = δ / (k + 1) := one_mul _
    _ = k * (δ / (k + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ (k + 1) * (δ / (k + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hδ.le hk.le)
    _ = δ := mul_div_cancel₀ δ hk.ne'

private lemma simpleFunc_exists_nonneg_bound {γ : Type*} [MeasurableSpace γ]
    (s : SimpleFunc γ ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |s x| ≤ C := by
  by_cases hne : s.range.Nonempty
  · refine ⟨max (s.range.sup' hne fun y ↦ |y|) 0, le_max_right _ _, fun x ↦ ?_⟩
    exact (Finset.le_sup' (fun y ↦ |y|) (s.mem_range_self x)).trans (le_max_left _ _)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, le_rfl, fun x ↦ absurd (s.mem_range_self x) (by simp [hne])⟩

/-- **Unconditional infinite-product tensorization of relative entropy**: for arbitrary families
of probability measures $\mu_i, \nu_i$ on measurable spaces $X_i$ ($i \in \iota$),
$D\bigl(\bigotimes_{i \in \iota} \mu_i \Vert \bigotimes_{i \in \iota} \nu_i\bigr) =
\sum'_{i \in \iota} D(\mu_i \Vert \nu_i)$ in $[0, \infty]$. -/
theorem klDiv_infinitePi_eq_tsum (μ ν : (i : ι) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    klDiv (Measure.infinitePi μ) (Measure.infinitePi ν) = ∑' i : ι, klDiv (μ i) (ν i) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [klDiv_eq_iSup_simpleFunc_integral_sub_integral_exp_sub_one]
    refine iSup_le fun s ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨C, hC_nn, hC⟩ := simpleFunc_exists_nonneg_bound s
    have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
    have hden : (0 : ℝ) < 1 + exp C := by positivity
    let ρ := Measure.infinitePi μ + Measure.infinitePi ν
    obtain ⟨t, g, hg_meas, hg_bdd, hint⟩ :=
      exists_cylinder_simpleFunc_approx ρ s hC hC_nn (div_pos hε_pos hden)
    have hB_ge : ∀ x, g (finsetProjMeas X t x) ≤ C := fun x ↦ le_of_abs_le (hg_bdd _)
    have hint_f : Integrable (s : (Π i : ι, X i) → ℝ) (Measure.infinitePi μ) :=
      Integrable.of_bound s.aestronglyMeasurable C (ae_of_all _ hC)
    have hint_g : Integrable (fun x ↦ g (finsetProjMeas X t x)) (Measure.infinitePi μ) :=
      Integrable.of_bound (hg_meas.comp (measurable_finsetProjMeas t)).aestronglyMeasurable
        C (ae_of_all _ fun x ↦ hg_bdd _)
    have hexp_f : Integrable (fun x ↦ exp (s x)) (Measure.infinitePi ν) :=
      Integrable.of_bound (measurable_exp.comp s.measurable).aestronglyMeasurable
        (exp C) (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
          exact exp_le_exp.mpr (le_of_abs_le (hC x)))
    have hexp_g : Integrable (fun x ↦ exp (g (finsetProjMeas X t x))) (Measure.infinitePi ν) :=
      Integrable.of_bound
        (measurable_exp.comp (hg_meas.comp (measurable_finsetProjMeas t))).aestronglyMeasurable
        (exp C) (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
          exact exp_le_exp.mpr (hB_ge x))
    have hvar :
        (∫ x, s x ∂Measure.infinitePi μ - ∫ x, (exp (s x) - 1) ∂Measure.infinitePi ν) -
          (∫ x, g (finsetProjMeas X t x) ∂Measure.infinitePi μ -
            ∫ x, (exp (g (finsetProjMeas X t x)) - 1) ∂Measure.infinitePi ν) ≤ ε := by
      have hD_meas : Integrable (fun x ↦ |s x - g (finsetProjMeas X t x)|)
          (Measure.infinitePi μ + Measure.infinitePi ν) :=
        Integrable.of_bound
          (continuous_abs.measurable.comp
            (s.measurable.sub (hg_meas.comp (measurable_finsetProjMeas t)))).aestronglyMeasurable
          (2 * C) (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            exact (abs_sub _ _).trans (by linarith [hC x, hg_bdd (finsetProjMeas X t x)]))
      obtain ⟨hDμ, hDν⟩ := integrable_add_measure.mp hD_meas
      have h1 : ∫ x, s x ∂Measure.infinitePi μ -
          ∫ x, g (finsetProjMeas X t x) ∂Measure.infinitePi μ ≤
          ∫ x, |s x - g (finsetProjMeas X t x)| ∂Measure.infinitePi μ := by
        rw [← integral_sub hint_f hint_g]
        exact integral_mono (hint_f.sub hint_g) hDμ fun x ↦ le_abs_self _
      have hexp1 : Integrable (fun x ↦ exp (s x) - 1) (Measure.infinitePi ν) :=
        hexp_f.sub (integrable_const 1)
      have hexp2 : Integrable (fun x ↦ exp (g (finsetProjMeas X t x)) - 1)
          (Measure.infinitePi ν) :=
        hexp_g.sub (integrable_const 1)
      have h2 : ∫ x, (exp (g (finsetProjMeas X t x)) - 1) ∂Measure.infinitePi ν -
          ∫ x, (exp (s x) - 1) ∂Measure.infinitePi ν ≤
          exp C * ∫ x, |s x - g (finsetProjMeas X t x)| ∂Measure.infinitePi ν := by
        rw [← integral_sub hexp2 hexp1, ← integral_const_mul]
        refine integral_mono (hexp2.sub hexp1) (hDν.const_mul (exp C)) fun x ↦ ?_
        have hstep := mul_le_mul_of_nonneg_left
          (add_one_le_exp (s x - g (finsetProjMeas X t x)))
          (exp_pos (g (finsetProjMeas X t x))).le
        rw [exp_sub, mul_div_cancel₀ _ (exp_pos _).ne'] at hstep
        have heB := exp_le_exp.mpr (hB_ge x)
        have habs := le_abs_self (g (finsetProjMeas X t x) - s x)
        rw [abs_sub_comm] at habs
        simp only [sub_sub_sub_cancel_right]
        nlinarith [exp_pos (g (finsetProjMeas X t x)),
          abs_nonneg (s x - g (finsetProjMeas X t x))]
      have hcomb :
          (∫ x, s x ∂Measure.infinitePi μ - ∫ x, (exp (s x) - 1) ∂Measure.infinitePi ν) -
            (∫ x, g (finsetProjMeas X t x) ∂Measure.infinitePi μ -
              ∫ x, (exp (g (finsetProjMeas X t x)) - 1) ∂Measure.infinitePi ν) ≤
            (1 + exp C) * ∫ x, |s x - g (finsetProjMeas X t x)| ∂ρ := by
        dsimp only [ρ]
        rw [integral_add_measure hDμ hDν]
        nlinarith [exp_pos C,
          integral_nonneg (μ := Measure.infinitePi μ)
            fun x ↦ abs_nonneg (s x - g (finsetProjMeas X t x)),
          integral_nonneg (μ := Measure.infinitePi ν)
            fun x ↦ abs_nonneg (s x - g (finsetProjMeas X t x))]
      exact hcomb.trans ((mul_le_mul_of_nonneg_left hint hden.le).trans_eq
        (mul_div_cancel₀ _ hden.ne'))
    have hg_proj : ENNReal.ofReal (∫ x, g (finsetProjMeas X t x) ∂Measure.infinitePi μ -
        ∫ x, (exp (g (finsetProjMeas X t x)) - 1) ∂Measure.infinitePi ν) ≤
        ∑' i : ι, klDiv (μ i) (ν i) := by
      have hg_int_μ : Integrable g (Measure.pi fun i : t ↦ μ i.val) := by
        rw [← map_infinitePi_finsetProj μ t, integrable_map_measure hg_meas.aestronglyMeasurable
          (measurable_finsetProjMeas t).aemeasurable]
        exact hint_g
      have hg_exp_ν : Integrable (fun y ↦ exp (g y)) (Measure.pi fun i : t ↦ ν i.val) := by
        rw [← map_infinitePi_finsetProj ν t]
        exact (integrable_map_measure
          (g := fun y ↦ exp (g y))
          (measurable_exp.comp hg_meas).aestronglyMeasurable
          (measurable_finsetProjMeas t).aemeasurable).mpr hexp_g
      have hm1 : ∫ x, g (finsetProjMeas X t x) ∂Measure.infinitePi μ =
          ∫ y, g y ∂(Measure.pi fun i : t ↦ μ i.val) := by
        rw [← map_infinitePi_finsetProj μ t,
          integral_map (measurable_finsetProjMeas t).aemeasurable hg_meas.aestronglyMeasurable]
      have hm2 : ∫ x, (exp (g (finsetProjMeas X t x)) - 1) ∂Measure.infinitePi ν =
          ∫ y, (exp (g y) - 1) ∂(Measure.pi fun i : t ↦ ν i.val) := by
        rw [← map_infinitePi_finsetProj ν t]
        exact (integral_map (f := fun y ↦ exp (g y) - 1)
          (measurable_finsetProjMeas t).aemeasurable
          ((measurable_exp.comp hg_meas).sub measurable_const).aestronglyMeasurable).symm
      rw [hm1, hm2]
      calc ENNReal.ofReal (∫ y, g y ∂(Measure.pi fun i : t ↦ μ i.val) -
              ∫ y, (exp (g y) - 1) ∂(Measure.pi fun i : t ↦ ν i.val))
          ≤ klDiv (Measure.pi fun i : t ↦ μ i.val) (Measure.pi fun i : t ↦ ν i.val) :=
            _root_.TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv hg_int_μ hg_exp_ν
        _ = ∑ i ∈ t, klDiv (μ i) (ν i) := by
            rw [klDiv_pi_eq_sum]
            exact Finset.sum_coe_sort t fun i ↦ klDiv (μ i) (ν i)
        _ ≤ ∑' i : ι, klDiv (μ i) (ν i) := sum_le_tsum t
    calc ENNReal.ofReal (∫ x, s x ∂Measure.infinitePi μ -
            ∫ x, (exp (s x) - 1) ∂Measure.infinitePi ν)
        ≤ ENNReal.ofReal ((∫ x, g (finsetProjMeas X t x) ∂Measure.infinitePi μ -
            ∫ x, (exp (g (finsetProjMeas X t x)) - 1) ∂Measure.infinitePi ν) + ε) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (∫ x, g (finsetProjMeas X t x) ∂Measure.infinitePi μ -
            ∫ x, (exp (g (finsetProjMeas X t x)) - 1) ∂Measure.infinitePi ν) + ε := by
          rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_add_le
      _ ≤ (∑' i : ι, klDiv (μ i) (ν i)) + ε := add_le_add_left hg_proj _
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun t ↦ ?_
    have hmap : ∑ i ∈ t, klDiv (μ i) (ν i) =
        klDiv ((Measure.infinitePi μ).map (finsetProjMeas X t))
          ((Measure.infinitePi ν).map (finsetProjMeas X t)) := by
      rw [map_infinitePi_finsetProj μ t, map_infinitePi_finsetProj ν t, klDiv_pi_eq_sum]
      exact (Finset.sum_coe_sort t fun i ↦ klDiv (μ i) (ν i)).symm
    rw [hmap]
    exact klDiv_map_le (Measure.infinitePi μ) (Measure.infinitePi ν) (measurable_finsetProjMeas t)

end InfiniteProductKL

section MutualInfoTensorization

private lemma mutualInfoRV_pair_add_le_of_indepFun {Ω γ₁ γ₂ δ₁ δ₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace γ₁] [MeasurableSpace γ₂]
    [MeasurableSpace δ₁] [MeasurableSpace δ₂]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ : Ω → γ₁} {X₂ : Ω → γ₂} {Y₁ : Ω → δ₁} {Y₂ : Ω → δ₂}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hind : IndepFun X₁ X₂ P) :
    mutualInfoRV X₁ Y₁ P + mutualInfoRV X₂ Y₂ P ≤
      mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y₁ ω, Y₂ ω)) P := by
  let Y : Ω → δ₁ × δ₂ := fun ω ↦ (Y₁ ω, Y₂ ω)
  have hY : Measurable Y := hY₁.prodMk hY₂
  let ρ : Measure (γ₁ × (γ₂ × (δ₁ × δ₂))) :=
    P.map fun ω ↦ (X₁ ω, (X₂ ω, Y ω))
  have hρ_meas : Measurable fun ω ↦ (X₁ ω, (X₂ ω, Y ω)) :=
    hX₁.prodMk (hX₂.prodMk hY)
  have hρ_fst : ρ.fst = P.map X₁ := by
    rw [Measure.fst, Measure.map_map measurable_fst hρ_meas]
    rfl
  have hρ_snd : ρ.snd = P.map fun ω ↦ (X₂ ω, Y ω) := by
    rw [Measure.snd, Measure.map_map measurable_snd hρ_meas]
    rfl
  let e : (γ₁ × (γ₂ × (δ₁ × δ₂))) ≃ᵐ ((γ₁ × γ₂) × (δ₁ × δ₂)) :=
    (MeasurableEquiv.prodAssoc (α := γ₁) (β := γ₂) (γ := δ₁ × δ₂)).symm
  have hind_prod : P.map (fun ω ↦ (X₁ ω, X₂ ω)) = (P.map X₁).prod (P.map X₂) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX₁.aemeasurable hX₂.aemeasurable).mp hind
  have hmap_ρ : ρ.map e = P.map fun ω ↦ ((X₁ ω, X₂ ω), Y ω) := by
    rw [Measure.map_map e.measurable hρ_meas]
    rfl
  have hmap_ref :
      ((P.map X₁).prod ((P.map X₂).prod (P.map Y))).map e =
        (P.map fun ω ↦ (X₁ ω, X₂ ω)).prod (P.map Y) := by
    rw [hind_prod, ← Measure.prodAssoc_prod (μ := P.map X₁) (ν := P.map X₂) (τ := P.map Y)]
    exact MeasurableEquiv.map_symm_map
      (MeasurableEquiv.prodAssoc (α := γ₁) (β := γ₂) (γ := δ₁ × δ₂))
  have hchain : mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P =
      mutualInfoRV X₁ (fun ω ↦ (X₂ ω, Y ω)) P + mutualInfoRV X₂ Y P := by
    rw [mutualInfoRV_def, mutualInfo_def]
    have hfst_pair : (P.map fun ω ↦ ((X₁ ω, X₂ ω), Y ω)).fst = P.map fun ω ↦ (X₁ ω, X₂ ω) := by
      rw [Measure.fst, Measure.map_map measurable_fst ((hX₁.prodMk hX₂).prodMk hY)]
      rfl
    have hsnd_pair : (P.map fun ω ↦ ((X₁ ω, X₂ ω), Y ω)).snd = P.map Y := by
      rw [Measure.snd, Measure.map_map measurable_snd ((hX₁.prodMk hX₂).prodMk hY)]
      rfl
    rw [hfst_pair, hsnd_pair, ← hmap_ρ, ← hmap_ref]
    have hme : klDiv (ρ.map e) (((P.map X₁).prod ((P.map X₂).prod (P.map Y))).map e) =
        klDiv ρ ((P.map X₁).prod ((P.map X₂).prod (P.map Y))) := by
      refine le_antisymm (klDiv_map_le _ _ e.measurable) ?_
      have h := klDiv_map_le (ρ.map e)
        (((P.map X₁).prod ((P.map X₂).prod (P.map Y))).map e) e.symm.measurable
      rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h
    rw [hme, ← hρ_fst, klDiv_fst_prod_eq_mutualInfo_add, hρ_snd]
    have hfst2 : (P.map fun ω ↦ (X₂ ω, Y ω)).fst = P.map X₂ := by
      rw [Measure.fst, Measure.map_map measurable_fst (hX₂.prodMk hY)]; rfl
    have hsnd2 : (P.map fun ω ↦ (X₂ ω, Y ω)).snd = P.map Y := by
      rw [Measure.snd, Measure.map_map measurable_snd (hX₂.prodMk hY)]; rfl
    rw [← hfst2, ← hsnd2, ← mutualInfo_def, ← mutualInfoRV_def, ← mutualInfoRV_def]
  have hdp1 : mutualInfoRV X₁ Y₁ P ≤ mutualInfoRV X₁ (fun ω ↦ (X₂ ω, Y ω)) P :=
    mutualInfoRV_comp_le hX₁.aemeasurable (hX₂.prodMk hY).aemeasurable
      measurable_id (measurable_fst.comp measurable_snd)
  have hdp2 : mutualInfoRV X₂ Y₂ P ≤ mutualInfoRV X₂ Y P :=
    mutualInfoRV_comp_le hX₂.aemeasurable hY.aemeasurable measurable_id measurable_snd
  rw [hchain]
  exact add_le_add hdp1 hdp2

private lemma sum_mutualInfoRV_fin_le_of_iIndepFun :
    ∀ {n : ℕ} {α β : Fin n → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
      {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : (k : Fin n) → Ω → α k} {Y : (k : Fin n) → Ω → β k}
      (_ : ∀ k, Measurable (X k)) (_ : ∀ k, Measurable (Y k))
      (_ : iIndepFun X P),
      ∑ k : Fin n, mutualInfoRV (X k) (Y k) P ≤
        mutualInfoRV (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P
  | 0, α, β, _, _, Ω, _, P, _, X, Y, _, _, _ => by simp
  | n + 1, α, β, _, _, Ω, _, P, _, X, Y, hX, hY, hind => by
    let eX := MeasurableEquiv.piFinSuccAbove α 0
    let eY := MeasurableEquiv.piFinSuccAbove β 0
    have hind_head_tail :
        IndepFun (X 0) (fun ω (j : Fin n) ↦ X j.succ ω) P := by
      let S : Finset (Fin (n + 1)) := {0}
      let T : Finset (Fin (n + 1)) := Finset.univ.image Fin.succ
      have hdisj : Disjoint S T := by
        simp [S, T, Finset.disjoint_singleton_left]
      have hind_sub := hind.indepFun_finset S T hdisj hX
      exact hind_sub.comp
        (measurable_pi_apply (⟨0, Finset.mem_singleton_self 0⟩ : S))
        (Measurable.of_eval fun j : Fin n ↦
          measurable_pi_apply (⟨j.succ, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ : T))
    have hind_tail : iIndepFun (fun j : Fin n ↦ X j.succ) P :=
      hind.precomp (Fin.succ_injective n)
    have hih := sum_mutualInfoRV_fin_le_of_iIndepFun
      (fun j : Fin n ↦ hX j.succ) (fun j : Fin n ↦ hY j.succ) hind_tail
    have hpair := mutualInfoRV_pair_add_le_of_indepFun
      (hX 0) (Measurable.of_eval fun j : Fin n ↦ hX j.succ)
      (hY 0) (Measurable.of_eval fun j : Fin n ↦ hY j.succ) hind_head_tail
    have heq : mutualInfoRV (fun ω ↦ (X 0 ω, fun j : Fin n ↦ X j.succ ω))
        (fun ω ↦ (Y 0 ω, fun j : Fin n ↦ Y j.succ ω)) P =
        mutualInfoRV (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P := by
      have h1 : (fun ω ↦ (X 0 ω, fun j : Fin n ↦ X j.succ ω)) =
          eX ∘ (fun ω k ↦ X k ω) := by
        ext ω <;> rfl
      have h2 : (fun ω ↦ (Y 0 ω, fun j : Fin n ↦ Y j.succ ω)) =
          eY ∘ (fun ω k ↦ Y k ω) := by
        ext ω <;> rfl
      rw [h1, h2]
      refine le_antisymm
        (mutualInfoRV_comp_le (Measurable.of_eval hX).aemeasurable
          (Measurable.of_eval hY).aemeasurable eX.measurable eY.measurable) ?_
      have h1' : (fun ω k ↦ X k ω) =
          eX.symm ∘ (eX ∘ fun ω k ↦ X k ω) := by
        funext ω
        exact (eX.left_inv (fun k ↦ X k ω)).symm
      have h2' : (fun ω k ↦ Y k ω) =
          eY.symm ∘ (eY ∘ fun ω k ↦ Y k ω) := by
        funext ω
        exact (eY.left_inv (fun k ↦ Y k ω)).symm
      conv_lhs => rw [h1', h2']
      exact mutualInfoRV_comp_le
        (eX.measurable.comp (Measurable.of_eval hX)).aemeasurable
        (eY.measurable.comp (Measurable.of_eval hY)).aemeasurable
        eX.symm.measurable eY.symm.measurable
    rw [Fin.sum_univ_succ]
    exact (add_le_add_right hih _).trans (hpair.trans_eq heq)

/-- **Mutual information coordinate superadditivity for independent sources**: if `(X_i)_{i ∈ ι}`
are mutually independent random variables under a probability measure `P` and `(Y_i)_{i ∈ ι}` are
arbitrary measurable random variables, then $\sum'_{i \in \iota} I_P(X_i; Y_i) \le I_P(X; Y)$
in $[0, \infty]$. -/
theorem tsum_mutualInfoRV_le_of_iIndepFun {ι : Type*} {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (i : ι) → Ω → α i} {Y : (i : ι) → Ω → β i}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun X P) :
    ∑' i : ι, mutualInfoRV (X i) (Y i) P ≤
      mutualInfoRV (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  let e : Fin s.card ≃ s := s.equivFin.symm
  have hind_s : iIndepFun (fun k : Fin s.card ↦ X (e k).val) P :=
    hind.precomp fun a b hab ↦ e.injective (Subtype.ext hab)
  have hfin := sum_mutualInfoRV_fin_le_of_iIndepFun
    (fun k ↦ hX (e k).val) (fun k ↦ hY (e k).val) hind_s
  have hsum : ∑ i ∈ s, mutualInfoRV (X i) (Y i) P =
      ∑ k : Fin s.card, mutualInfoRV (X (e k).val) (Y (e k).val) P := by
    rw [← Finset.sum_coe_sort s fun i ↦ mutualInfoRV (X i) (Y i) P]
    exact (e.sum_comp fun i : s ↦ mutualInfoRV (X i.val) (Y i.val) P).symm
  have hdp : mutualInfoRV (fun ω (k : Fin s.card) ↦ X (e k).val ω)
      (fun ω (k : Fin s.card) ↦ Y (e k).val ω) P ≤
      mutualInfoRV (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P :=
    mutualInfoRV_comp_le (Measurable.of_eval hX).aemeasurable
      (Measurable.of_eval hY).aemeasurable
      (Measurable.of_eval fun k ↦ measurable_pi_apply (e k).val)
      (Measurable.of_eval fun k ↦ measurable_pi_apply (e k).val)
  exact hsum.trans_le (hfin.trans hdp)

private noncomputable def piProdEquiv {ι : Type*} (α β : ι → Type*)
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)] :
    ((Π i, α i) × (Π i, β i)) ≃ᵐ (Π i, α i × β i) where
  toFun p i := (p.1 i, p.2 i)
  invFun z := (fun i ↦ (z i).1, fun i ↦ (z i).2)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv _ := rfl
  measurable_toFun := Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  measurable_invFun :=
    (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))

private lemma map_prod_pi_fin_piProdEquiv {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (μ : (k : ι) → Measure (α k)) (ν : (k : ι) → Measure (β k))
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map (piProdEquiv α β) =
      Measure.pi (fun k ↦ (μ k).prod (ν k)) := by
  refine (Measure.pi_eq fun E hE ↦ ?_).symm
  rw [Measure.map_apply (piProdEquiv α β).measurable (MeasurableSet.univ_pi hE)]
  have hpi_ind : (Set.univ.pi E).indicator (fun _ ↦ (1 : ℝ≥0∞)) ∘ piProdEquiv α β =
      fun p : (Π k, α k) × (Π k, β k) ↦
        ∏ k : ι, (E k).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 k, p.2 k) := by
    funext ⟨x, y⟩
    by_cases h : ∀ k, (x k, y k) ∈ E k
    · have hmem : piProdEquiv α β (x, y) ∈ Set.univ.pi E := fun k _ ↦ h k
      simp only [Function.comp_apply, Set.indicator_of_mem hmem]
      exact (Finset.prod_eq_one fun k _ ↦ Set.indicator_of_mem (h k) _).symm
    · have hnot : piProdEquiv α β (x, y) ∉ Set.univ.pi E := fun hm ↦ h fun k ↦ hm k trivial
      simp only [Function.comp_apply, Set.indicator_of_notMem hnot]
      push Not at h
      obtain ⟨k₀, hk₀⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (Set.indicator_of_notMem hk₀ _)).symm
  rw [← lintegral_indicator_one ((MeasurableSet.univ_pi hE).preimage (piProdEquiv α β).measurable)]
  have hind_eq : ((piProdEquiv α β) ⁻¹' Set.univ.pi E).indicator
      (1 : ((Π k, α k) × (Π k, β k)) → ℝ≥0∞) =
      fun p : (Π k, α k) × (Π k, β k) ↦
        ∏ k : ι, (E k).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 k, p.2 k) := by
    funext ⟨x, y⟩
    have h := congrFun hpi_ind (x, y)
    by_cases hm : piProdEquiv α β (x, y) ∈ Set.univ.pi E
    · have hm' : (x, y) ∈ (piProdEquiv α β) ⁻¹' Set.univ.pi E := hm
      simp only [Set.indicator_of_mem hm', Pi.one_apply]
      simpa only [Function.comp_apply, Set.indicator_of_mem hm] using h
    · have hm' : (x, y) ∉ (piProdEquiv α β) ⁻¹' Set.univ.pi E := hm
      simp only [Set.indicator_of_notMem hm']
      simpa only [Function.comp_apply, Set.indicator_of_notMem hm] using h
  have hprod_meas : Measurable (fun p : (Π k, α k) × (Π k, β k) ↦
      ∏ k : ι, (E k).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 k, p.2 k)) :=
    Finset.measurable_prod _ fun k _ ↦
      (measurable_const.indicator (hE k)).comp
        (((measurable_pi_apply k).comp measurable_fst).prodMk
          ((measurable_pi_apply k).comp measurable_snd))
  rw [hind_eq, lintegral_prod _ hprod_meas.aemeasurable]
  have hinner : ∀ x : Π k, α k,
      ∫⁻ y : Π k, β k, ∏ k : ι, (E k).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x k, y k)
        ∂Measure.pi ν =
      ∏ k : ι, ∫⁻ b : β k, (E k).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x k, b) ∂(ν k) := fun x ↦
    TauCeti.lintegral_fintype_prod_eq_prod ν (f := fun k b ↦
      (E k).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x k, b)) fun k ↦
        (measurable_const.indicator (hE k)).comp (measurable_const.prodMk measurable_id)
  simp_rw [hinner]
  rw [TauCeti.lintegral_fintype_prod_eq_prod μ (f := fun k a ↦
    ∫⁻ b : β k, (E k).indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, b) ∂(ν k)) fun k ↦
      Measurable.lintegral_prod_right (measurable_const.indicator (hE k))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← lintegral_prod _ (measurable_const.indicator (hE k)).aemeasurable,
    lintegral_indicator_const (hE k), one_mul]

/-- **Exact mutual information additivity for independent channel pairs**: if the pairs
`(X_i, Y_i)_{i ∈ ι}` are mutually independent across `i ∈ ι` under a probability measure `P`,
then $I_P(X; Y) = \sum'_{i \in \iota} I_P(X_i; Y_i)$ in $[0, \infty]$. -/
theorem mutualInfoRV_eq_tsum_of_iIndepFun {ι : Type*} {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (i : ι) → Ω → α i} {Y : (i : ι) → Ω → β i}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P) :
    mutualInfoRV (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P =
      ∑' i : ι, mutualInfoRV (X i) (Y i) P := by
  have hindX : iIndepFun X P := hind.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  refine le_antisymm ?_ (tsum_mutualInfoRV_le_of_iIndepFun hX hY hindX)
  have hindY : iIndepFun Y P := hind.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  let Z : (i : ι) → Ω → α i × β i := fun i ω ↦ (X i ω, Y i ω)
  have hZ : ∀ i, Measurable (Z i) := fun i ↦ (hX i).prodMk (hY i)
  have hmap_joint : (P.map fun ω ↦ (fun i ↦ X i ω, fun i ↦ Y i ω)).map (piProdEquiv α β) =
      Measure.infinitePi (fun i ↦ P.map (Z i)) := by
    rw [Measure.map_map (piProdEquiv α β).measurable ((Measurable.of_eval hX).prodMk
      (Measurable.of_eval hY))]
    exact (iIndepFun_iff_map_fun_eq_infinitePi_map hZ).mp hind
  have hfst_eq : (P.map fun ω ↦ (fun i ↦ X i ω, fun i ↦ Y i ω)).fst =
      Measure.infinitePi (fun i ↦ P.map (X i)) := by
    rw [Measure.fst, Measure.map_map measurable_fst
      ((Measurable.of_eval hX).prodMk (Measurable.of_eval hY))]
    exact (iIndepFun_iff_map_fun_eq_infinitePi_map hX).mp hindX
  have hsnd_eq : (P.map fun ω ↦ (fun i ↦ X i ω, fun i ↦ Y i ω)).snd =
      Measure.infinitePi (fun i ↦ P.map (Y i)) := by
    rw [Measure.snd, Measure.map_map measurable_snd
      ((Measurable.of_eval hX).prodMk (Measurable.of_eval hY))]
    exact (iIndepFun_iff_map_fun_eq_infinitePi_map hY).mp hindY
  have hmap_prod :
      ((Measure.infinitePi (fun i ↦ P.map (X i))).prod
        (Measure.infinitePi (fun i ↦ P.map (Y i)))).map (piProdEquiv α β) =
        Measure.infinitePi (fun i ↦ (P.map (X i)).prod (P.map (Y i))) := by
    refine Measure.eq_infinitePi (fun i ↦ (P.map (X i)).prod (P.map (Y i))) fun t E hE ↦ ?_
    rw [Measure.map_apply (piProdEquiv α β).measurable
      (MeasurableSet.pi (Finset.countable_toSet t) fun i hi ↦ hE i hi)]
    let pX : (Π i : ι, α i) → (Π i : t, α i.val) := finsetProjMeas α t
    let pY : (Π i : ι, β i) → (Π i : t, β i.val) := finsetProjMeas β t
    have hpX : Measurable pX := measurable_finsetProjMeas t
    have hpY : Measurable pY := measurable_finsetProjMeas t
    let E' : (i : t) → Set (α i.val × β i.val) := fun i ↦ E i.val
    have hpre : (piProdEquiv α β) ⁻¹' ((t : Set ι).pi E) =
        (piProdEquiv (fun i : t ↦ α i.val) (fun i : t ↦ β i.val) ∘ Prod.map pX pY) ⁻¹'
          (Set.univ.pi E') := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_univ, forall_true_left,
        Function.comp_apply, Prod.map_apply, piProdEquiv, pX, pY, E']
      exact ⟨fun h i ↦ h i.val i.property, fun h i hi ↦ h ⟨i, hi⟩⟩
    rw [hpre, ← Measure.map_apply ((piProdEquiv _ _).measurable.comp (hpX.prodMap hpY))
        (MeasurableSet.univ_pi fun i ↦ hE i.val i.property),
      ← Measure.map_map (piProdEquiv _ _).measurable (hpX.prodMap hpY),
      ← Measure.map_prod_map _ _ hpX hpY,
      map_infinitePi_finsetProj _ t, map_infinitePi_finsetProj _ t,
      map_prod_pi_fin_piProdEquiv (fun i : t ↦ P.map (X i.val)) (fun i : t ↦ P.map (Y i.val)),
      Measure.pi_pi, Finset.prod_coe_sort t fun i ↦ ((P.map (X i)).prod (P.map (Y i))) (E i)]
  rw [mutualInfoRV_def, mutualInfo_def, hfst_eq, hsnd_eq]
  have hle := klDiv_map_le (P.map fun ω ↦ (fun i ↦ X i ω, fun i ↦ Y i ω))
    ((Measure.infinitePi fun i ↦ P.map (X i)).prod (Measure.infinitePi fun i ↦ P.map (Y i)))
    (piProdEquiv α β).measurable
  have hge := klDiv_map_le
    ((P.map fun ω ↦ (fun i ↦ X i ω, fun i ↦ Y i ω)).map (piProdEquiv α β))
    (((Measure.infinitePi fun i ↦ P.map (X i)).prod
      (Measure.infinitePi fun i ↦ P.map (Y i))).map (piProdEquiv α β))
    (piProdEquiv α β).symm.measurable
  rw [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at hge
  rw [← le_antisymm hle hge, hmap_joint, hmap_prod, klDiv_infinitePi_eq_tsum]
  refine le_of_eq (tsum_congr fun i ↦ ?_)
  rw [mutualInfoRV_def, mutualInfo_def]
  have hf : (P.map (Z i)).fst = P.map (X i) := by
    rw [Measure.fst, Measure.map_map measurable_fst (hZ i)]; rfl
  have hs : (P.map (Z i)).snd = P.map (Y i) := by
    rw [Measure.snd, Measure.map_map measurable_snd (hZ i)]; rfl
  rw [hf, hs]

end MutualInfoTensorization

/-! ### Hilbert-Space Orthonormal Tensorization of $W_2^2$ and MSE -/

section HilbertWasserstein

/-- **Orthonormal Bessel lower bound for squared $W_2$ distance**: for any Borel measures
$\mu, \nu$ on a separable real Hilbert space $H$ and any countable orthonormal family
$\{e_i\}_{i \in \iota}$ in $H$, $\sum'_{i \in \iota} W_2^2\bigl(\langle e_i, \cdot \rangle_\# \mu,
\langle e_i, \cdot \rangle_\# \nu\bigr) \le W_2^2(\mu, \nu)$ in $[0, \infty]$. -/
theorem tsum_wassersteinEDist_sq_inner_le {ι H : Type*} [Countable ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {e : ι → H} (he : Orthonormal ℝ e) (μ ν : Measure H) :
    ∑' i : ι,
        TauCeti.wassersteinEDist 2
          (μ.map fun x ↦ ⟪e i, x⟫_ℝ) (ν.map fun y ↦ ⟪e i, y⟫_ℝ) ^ (2 : ℝ) ≤
      TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) := by
  have hdH : Measurable fun z : H × H ↦ edist z.1 z.2 :=
    continuous_edist.measurable
  have hdR : Measurable fun z : ℝ × ℝ ↦ edist z.1 z.2 :=
    continuous_edist.measurable
  have hproj : ∀ i : ι, Continuous fun x : H ↦ ⟪e i, x⟫_ℝ :=
    fun i ↦ continuous_const.inner continuous_id
  rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by norm_num,
    TauCeti.wassersteinEDist_rpow_eq_transportCost hdH two_ne_zero ENNReal.ofNat_ne_top]
  simp_rw [TauCeti.wassersteinEDist_rpow_eq_transportCost hdR two_ne_zero ENNReal.ofNat_ne_top,
    TauCeti.transportCost_def]
  refine le_iInf fun γ ↦ le_iInf fun hγ ↦ ?_
  have hcoord : ∀ i : ι,
      (⨅ (γi : Measure (ℝ × ℝ))
        (_ : TauCeti.IsCoupling γi (μ.map fun x ↦ ⟪e i, x⟫_ℝ) (ν.map fun y ↦ ⟪e i, y⟫_ℝ)),
        ∫⁻ w, edist w.1 w.2 ^ (2 : ℝ≥0∞).toReal ∂γi) ≤
      ∫⁻ z : H × H, edist (⟪e i, z.1⟫_ℝ) (⟪e i, z.2⟫_ℝ) ^ (2 : ℝ≥0∞).toReal ∂γ := by
    intro i
    let φ : H × H → ℝ × ℝ := Prod.map (fun x ↦ ⟪e i, x⟫_ℝ) (fun y ↦ ⟪e i, y⟫_ℝ)
    have hφ : Measurable φ := (hproj i).measurable.prodMap (hproj i).measurable
    have hcoup : TauCeti.IsCoupling (γ.map φ)
        (μ.map fun x ↦ ⟪e i, x⟫_ℝ) (ν.map fun y ↦ ⟪e i, y⟫_ℝ) := by
      refine ⟨?_, ?_⟩
      · rw [Measure.fst, Measure.map_map measurable_fst hφ]
        have hcomp : Prod.fst ∘ φ = (fun x ↦ ⟪e i, x⟫_ℝ) ∘ Prod.fst := rfl
        rw [hcomp, ← Measure.map_map (hproj i).measurable measurable_fst, ← Measure.fst, hγ.fst_eq]
      · rw [Measure.snd, Measure.map_map measurable_snd hφ]
        have hcomp : Prod.snd ∘ φ = (fun y ↦ ⟪e i, y⟫_ℝ) ∘ Prod.snd := rfl
        rw [hcomp, ← Measure.map_map (hproj i).measurable measurable_snd, ← Measure.snd, hγ.snd_eq]
    refine iInf₂_le_of_le (γ.map φ) hcoup ?_
    have hmeas_w : Measurable fun w : ℝ × ℝ ↦ edist w.1 w.2 ^ (2 : ℝ≥0∞).toReal :=
      ENNReal.continuous_rpow_const.measurable.comp hdR
    rw [lintegral_map hmeas_w hφ]
    rfl
  calc ∑' i : ι,
        (⨅ (γi : Measure (ℝ × ℝ))
          (_ : TauCeti.IsCoupling γi (μ.map fun x ↦ ⟪e i, x⟫_ℝ) (ν.map fun y ↦ ⟪e i, y⟫_ℝ)),
          ∫⁻ w, edist w.1 w.2 ^ (2 : ℝ≥0∞).toReal ∂γi)
      ≤ ∑' i : ι, ∫⁻ z : H × H,
          edist (⟪e i, z.1⟫_ℝ) (⟪e i, z.2⟫_ℝ) ^ (2 : ℝ≥0∞).toReal ∂γ :=
        tsum_le_tsum hcoord
    _ = ∫⁻ z : H × H, ∑' i : ι,
          edist (⟪e i, z.1⟫_ℝ) (⟪e i, z.2⟫_ℝ) ^ (2 : ℝ≥0∞).toReal ∂γ := by
        refine (lintegral_tsum fun i ↦ ?_).symm
        exact (ENNReal.continuous_rpow_const.measurable.comp
          (hdR.comp ((hproj i).measurable.prodMap (hproj i).measurable))).aemeasurable
    _ ≤ ∫⁻ z : H × H, edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal ∂γ := by
        refine lintegral_mono fun z ↦ ?_
        have hbessel : ∑' i : ι, ‖⟪e i, z.1 - z.2⟫_ℝ‖ ^ 2 ≤ ‖z.1 - z.2‖ ^ 2 :=
          he.tsum_inner_products_le (z.1 - z.2)
        have hsum_eq : ∑' i : ι, edist (⟪e i, z.1⟫_ℝ) (⟪e i, z.2⟫_ℝ) ^ (2 : ℝ≥0∞).toReal =
            ENNReal.ofReal (∑' i : ι, ‖⟪e i, z.1 - z.2⟫_ℝ‖ ^ 2) := by
          have hsumm : Summable fun i : ι ↦ ‖⟪e i, z.1 - z.2⟫_ℝ‖ ^ 2 :=
            he.inner_products_summable (z.1 - z.2)
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm]
          refine tsum_congr fun i ↦ ?_
          rw [edist_dist, Real.dist_eq, ← inner_sub_right, ← Real.norm_eq_abs,
            ENNReal.ofReal_pow (norm_nonneg _), ENNReal.toReal_ofNat, ENNReal.rpow_two]
        rw [hsum_eq, edist_dist, dist_eq_norm, ENNReal.toReal_ofNat, ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hbessel

/-- **Orthonormal Bessel inequality for expected squared Hilbert norm**: for any Borel measure
`γ` on `H × H` and any countable orthonormal family `e : ι → H`, the sum of coordinate expected
squared differences never exceeds the joint expected squared norm difference. -/
theorem tsum_lintegral_enorm_sq_inner_le {ι H : Type*} [Countable ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    {e : ι → H} (he : Orthonormal ℝ e) (γ : Measure (H × H)) :
    ∑' i : ι, ∫⁻ z : H × H, ‖⟪e i, z.1⟫_ℝ - ⟪e i, z.2⟫_ℝ‖ₑ ^ 2 ∂γ ≤
      ∫⁻ z : H × H, ‖z.1 - z.2‖ₑ ^ 2 ∂γ := by
  have hproj : ∀ i : ι, Continuous fun x : H ↦ ⟪e i, x⟫_ℝ :=
    fun i ↦ continuous_const.inner continuous_id
  have htsum : ∫⁻ z : H × H, ∑' i : ι, ‖⟪e i, z.1⟫_ℝ - ⟪e i, z.2⟫_ℝ‖ₑ ^ 2 ∂γ =
      ∑' i : ι, ∫⁻ z : H × H, ‖⟪e i, z.1⟫_ℝ - ⟪e i, z.2⟫_ℝ‖ₑ ^ 2 ∂γ :=
    lintegral_tsum fun i ↦
      ((((hproj i).measurable.comp measurable_fst).sub
        ((hproj i).measurable.comp measurable_snd)).eNorm.pow_const 2).aemeasurable
  rw [← htsum]
  refine lintegral_mono fun z ↦ ?_
  have hbessel : ∑' i : ι, ‖⟪e i, z.1 - z.2⟫_ℝ‖ ^ 2 ≤ ‖z.1 - z.2‖ ^ 2 :=
    he.tsum_inner_products_le (z.1 - z.2)
  have hsumm : Summable fun i : ι ↦ ‖⟪e i, z.1 - z.2⟫_ℝ‖ ^ 2 :=
    he.inner_products_summable (z.1 - z.2)
  have hsum_eq : ∑' i : ι, ‖⟪e i, z.1⟫_ℝ - ⟪e i, z.2⟫_ℝ‖ₑ ^ 2 =
      ENNReal.ofReal (∑' i : ι, ‖⟪e i, z.1 - z.2⟫_ℝ‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm]
    refine tsum_congr fun i ↦ ?_
    rw [← inner_sub_right, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hsum_eq, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hbessel

/-- **Parseval identity for expected squared Hilbert norm**: for any Borel measure `γ` on `H × H`
and any countable Hilbert basis `b : HilbertBasis ι ℝ H`, the sum of coordinate expected squared
differences equals the joint expected squared norm difference. -/
theorem tsum_lintegral_enorm_sq_inner_eq {ι H : Type*} [Countable ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    (b : HilbertBasis ι ℝ H) (γ : Measure (H × H)) :
    ∑' i : ι, ∫⁻ z : H × H, ‖⟪b i, z.1⟫_ℝ - ⟪b i, z.2⟫_ℝ‖ₑ ^ 2 ∂γ =
      ∫⁻ z : H × H, ‖z.1 - z.2‖ₑ ^ 2 ∂γ := by
  have hproj : ∀ i : ι, Continuous fun x : H ↦ ⟪b i, x⟫_ℝ :=
    fun i ↦ continuous_const.inner continuous_id
  have htsum : ∫⁻ z : H × H, ∑' i : ι, ‖⟪b i, z.1⟫_ℝ - ⟪b i, z.2⟫_ℝ‖ₑ ^ 2 ∂γ =
      ∑' i : ι, ∫⁻ z : H × H, ‖⟪b i, z.1⟫_ℝ - ⟪b i, z.2⟫_ℝ‖ₑ ^ 2 ∂γ :=
    lintegral_tsum fun i ↦
      ((((hproj i).measurable.comp measurable_fst).sub
        ((hproj i).measurable.comp measurable_snd)).eNorm.pow_const 2).aemeasurable
  rw [← htsum]
  refine lintegral_congr fun z ↦ ?_
  have hparseval : ∑' i : ι, ‖⟪b i, z.1 - z.2⟫_ℝ‖ ^ 2 = ‖z.1 - z.2‖ ^ 2 := by
    have hp := b.tsum_inner_mul_inner (z.1 - z.2) (z.1 - z.2)
    rw [real_inner_self_eq_norm_sq] at hp
    refine (tsum_congr fun i ↦ ?_).trans hp
    rw [Real.norm_eq_abs, sq_abs, real_inner_comm (z.1 - z.2) (b i), sq]
  have hsumm : Summable fun i : ι ↦ ‖⟪b i, z.1 - z.2⟫_ℝ‖ ^ 2 :=
    b.orthonormal.inner_products_summable (z.1 - z.2)
  have hsum_eq : ∑' i : ι, ‖⟪b i, z.1⟫_ℝ - ⟪b i, z.2⟫_ℝ‖ₑ ^ 2 =
      ENNReal.ofReal (∑' i : ι, ‖⟪b i, z.1 - z.2⟫_ℝ‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm]
    refine tsum_congr fun i ↦ ?_
    rw [← inner_sub_right, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hsum_eq, hparseval, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end HilbertWasserstein

/-! ### Domain-Authentic Non-Vacuity Witnesses -/

section NonVacuity

/-- Hamming distortion cost on `Bool`: `0` on matching bits and `1` on mismatched bits. -/
def boolHammingCost (x y : Bool) : ℝ≥0∞ := if x = y then 0 else 1

/-- Definitional unfolding of `boolHammingCost`. -/
theorem boolHammingCost_def (x y : Bool) :
    boolHammingCost x y = if x = y then 0 else 1 := by
  rfl

private noncomputable def halfUnitInterval : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private lemma bernoulliHalf_singleton (b : Bool) :
    bernoulliMeasure true false halfUnitInterval {b} = (2 : ℝ≥0∞)⁻¹ := by
  have hhalf_coe : ((unitInterval.toNNReal halfUnitInterval : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal]
    have hval : ((unitInterval.toNNReal halfUnitInterval : ℝ≥0) : ℝ) = 1 / 2 := rfl
    rw [hval, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hsymm_coe :
      ((unitInterval.toNNReal (unitInterval.symm halfUnitInterval) : ℝ≥0) : ℝ≥0∞) =
        (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal]
    have hval : ((unitInterval.toNNReal (unitInterval.symm halfUnitInterval) : ℝ≥0) : ℝ) =
        1 / 2 := by
      change 1 - (1 / 2 : ℝ) = 1 / 2
      norm_num
    rw [hval, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  cases b <;> simp [bernoulliMeasure_def, hhalf_coe, hsymm_coe]

private lemma klDiv_diag_bernoulliHalf :
    let μ := bernoulliMeasure true false halfUnitInterval
    klDiv (μ.map fun x : Bool ↦ (x, x)) (μ.prod μ) = ENNReal.ofReal (Real.log 2) := by
  intro μ
  have hμ_apply : ∀ b : Bool, μ {b} = (2 : ℝ≥0∞)⁻¹ := bernoulliHalf_singleton
  have hdiag_apply : ∀ p : Bool × Bool,
      (μ.map fun x : Bool ↦ (x, x)) {p} = if p.1 = p.2 then (2 : ℝ≥0∞)⁻¹ else 0 := by
    rintro ⟨a, b⟩
    have hm : Measurable (fun x : Bool ↦ (x, x)) := measurable_of_countable _
    rw [Measure.map_apply hm (measurableSet_singleton _)]
    cases a <;> cases b <;> simp [Set.preimage, hμ_apply]
  have hprod_apply : ∀ p : Bool × Bool, (μ.prod μ) {p} = (4 : ℝ≥0∞)⁻¹ := by
    rintro ⟨a, b⟩
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, hμ_apply, hμ_apply]
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hne : ∀ p : Bool × Bool, (μ.prod μ) {p} ≠ 0 := fun p ↦ by
    rw [hprod_apply]; exact ENNReal.inv_ne_zero.mpr (by norm_num)
  have hdiv : ((2 : ℝ≥0∞)⁻¹ / (4 : ℝ≥0∞)⁻¹).toReal = 2 := by
    rw [div_eq_mul_inv, inv_inv, ENNReal.toReal_mul, ENNReal.toReal_inv]
    norm_num
  rw [_root_.TauCeti.klDiv_eq_sum_klFun_singleton hne]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, hdiag_apply, hprod_apply,
    ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, ENNReal.zero_div, ENNReal.toReal_zero,
    klFun_zero, ENNReal.ofReal_one, one_mul, hdiv]
  have hkl2 : klFun 2 = 2 * Real.log 2 - 1 := by
    simp only [klFun]; ring
  rw [hkl2]
  have hnn : 0 ≤ 2 * Real.log 2 - 1 := by
    rw [← hkl2]
    exact klFun_nonneg (by norm_num)
  have hmul : ENNReal.ofReal (2 * Real.log 2 - 1) * (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ +
      ((4 : ℝ≥0∞)⁻¹ + ENNReal.ofReal (2 * Real.log 2 - 1) * (4 : ℝ≥0∞)⁻¹) =
      (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (2 * Real.log 2 - 1) + 1) := by
    have h4 : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    calc ENNReal.ofReal (2 * Real.log 2 - 1) * (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ +
          ((4 : ℝ≥0∞)⁻¹ + ENNReal.ofReal (2 * Real.log 2 - 1) * (4 : ℝ≥0∞)⁻¹)
        = ((4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹) * ENNReal.ofReal (2 * Real.log 2 - 1) +
          ((4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹) := by ring
      _ = (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (2 * Real.log 2 - 1) + (2 : ℝ≥0∞)⁻¹ := by rw [h4]
      _ = (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (2 * Real.log 2 - 1) + 1) := by rw [mul_add, mul_one]
  rw [hmul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add hnn zero_le_one,
    show 2 * Real.log 2 - 1 + 1 = 2 * Real.log 2 by ring,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- Non-vacuity witness at zero distortion and zero KL perception: for a symmetric Bernoulli
source under Hamming distortion and relative-entropy perception, `rdpf` at `(0, 0)` equals
`ENNReal.ofReal (Real.log 2)`. -/
theorem rdpf_bernoulliHalf_hamming_zero_zero :
    rdpf (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)
      boolHammingCost klDiv 0 0 = ENNReal.ofReal (Real.log 2) := by
  change rdpf (bernoulliMeasure true false halfUnitInterval) boolHammingCost klDiv 0 0 = _
  let μ := bernoulliMeasure true false halfUnitInterval
  have hdiag_meas : Measurable (fun x : Bool ↦ (x, x)) := measurable_of_countable _
  have hdiag_eq : Function.diag = fun x : Bool ↦ (x, x) := rfl
  have hdiag_fst : (μ.map fun x : Bool ↦ (x, x)).fst = μ := by
    rw [Measure.fst, Measure.map_map measurable_fst hdiag_meas]
    exact Measure.map_id
  have hdiag_snd : (μ.map fun x : Bool ↦ (x, x)).snd = μ := by
    rw [Measure.snd, Measure.map_map measurable_snd hdiag_meas]
    exact Measure.map_id
  refine le_antisymm ?_ ?_
  · have hD : ∫⁻ z : Bool × Bool, Function.uncurry boolHammingCost z ∂(μ ⊗ₘ Kernel.id) ≤ 0 := by
      rw [Measure.compProd_id, hdiag_eq,
        lintegral_map (measurable_of_countable _) hdiag_meas]
      simp [boolHammingCost]
    have hP : klDiv μ (Kernel.id ∘ₘ μ) ≤ 0 := by simp
    refine (rdpf_le_of_feasible Kernel.id hD hP).trans_eq ?_
    rw [Measure.compProd_id, hdiag_eq, mutualInfo_def, hdiag_fst, hdiag_snd]
    exact klDiv_diag_bernoulliHalf
  · refine le_rdpf_iff.mpr fun κ _ hD _ ↦ ?_
    have hzero : ∀ᵐ z ∂(μ ⊗ₘ κ), Function.uncurry boolHammingCost z = 0 :=
      (lintegral_eq_zero_iff (measurable_of_countable _)).mp (nonpos_iff_eq_zero.mp hD)
    have hid : (μ ⊗ₘ κ) = μ.map fun x : Bool ↦ (x, x) := by
      have hae : (fun z : Bool × Bool ↦ z) =ᵐ[μ ⊗ₘ κ] fun z ↦ (z.1, z.1) := by
        filter_upwards [hzero] with ⟨a, b⟩ hab
        have heq : a = b := by
          by_contra hne
          simp [boolHammingCost, hne] at hab
        subst heq; rfl
      calc μ ⊗ₘ κ = (μ ⊗ₘ κ).map id := Measure.map_id.symm
        _ = (μ ⊗ₘ κ).map fun z ↦ (z.1, z.1) := Measure.map_congr hae
        _ = ((μ ⊗ₘ κ).map Prod.fst).map fun x ↦ (x, x) := by
            rw [Measure.map_map hdiag_meas measurable_fst]; rfl
        _ = μ.map fun x : Bool ↦ (x, x) := by rw [← Measure.fst, Measure.fst_compProd]
    rw [hid, mutualInfo_def, hdiag_fst, hdiag_snd, klDiv_diag_bernoulliHalf]

/-- Non-vacuity witness at distortion `1/2` and zero perception: for a symmetric Bernoulli source
under Hamming distortion and relative-entropy perception, `rdpf` at `(1/2, 0)` vanishes. -/
theorem rdpf_bernoulliHalf_hamming_half_zero :
    rdpf (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)
      boolHammingCost klDiv (1 / 2) 0 = 0 := by
  change rdpf (bernoulliMeasure true false halfUnitInterval) boolHammingCost klDiv (1 / 2) 0 = 0
  let μ := bernoulliMeasure true false halfUnitInterval
  have hμ_apply : ∀ b : Bool, μ {b} = (2 : ℝ≥0∞)⁻¹ := bernoulliHalf_singleton
  refine le_antisymm ?_ bot_le
  have hD : ∫⁻ z : Bool × Bool, Function.uncurry boolHammingCost z
      ∂(μ ⊗ₘ Kernel.const Bool μ) ≤ 1 / 2 := by
    rw [Measure.compProd_const, lintegral_fintype]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Function.uncurry, boolHammingCost,
      ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, zero_mul, one_mul, zero_add, add_zero]
    have hprod : ∀ a b : Bool, (μ.prod μ) {(a, b)} = (4 : ℝ≥0∞)⁻¹ := fun a b ↦ by
      rw [← Set.singleton_prod_singleton, Measure.prod_prod, hμ_apply, hμ_apply,
        ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    rw [hprod true false, hprod false true, ← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, one_div]
  have hP : klDiv μ (Kernel.const Bool μ ∘ₘ μ) ≤ 0 := by
    have hcomp : Kernel.const Bool μ ∘ₘ μ = μ := by
      rw [← Measure.snd_compProd, Measure.compProd_const, Measure.snd_prod]
    rw [hcomp, klDiv_self]
  refine (rdpf_le_of_feasible (Kernel.const Bool μ) hD hP).trans_eq ?_
  rw [Measure.compProd_const, mutualInfo_prod]

end NonVacuity

end Tensorization

end PaperLib.InformationTheory
