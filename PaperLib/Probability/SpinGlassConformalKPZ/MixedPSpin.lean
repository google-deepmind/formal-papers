module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiMeasure
public import PaperLib.Probability.SpinGlassConformalKPZ.SpinOverlap
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import PaperLib.Probability.StatisticalMechanics.ReplicaOverlap.Compactness
public import PaperLib.Probability.StatisticalMechanics.ReplicaOverlap.GhirlandaGuerra
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Mixed $p$-Spin Glass Hamiltonians, Gibbs Measures, Overlap Laws, and Free Energy Bounds

Foundations (under standard Lean axioms) for finite-volume mixed $p$-spin Sherrington–Kirkpatrick
spin glasses on
`Fin N → Bool`, building on `PaperLib.Probability.SpinGlassConformalKPZ.ParisiMeasure`,
`SpinOverlap`, `IsingModel`, and `ReplicaOverlap`.

## Main declarations

- **Gaussian disorder, overlaps, and Hamiltonian**:
  `ProbabilityTheory.PSpinCouplingIndex`, `ProbabilityTheory.IsStandardGaussianDisorder`,
  `ProbabilityTheory.isStandardGaussianDisorder_infinitePi`,
  `ProbabilityTheory.exists_isStandardGaussianDisorder`,
  `ProbabilityTheory.not_isStandardGaussianDisorder_zero`, `ProbabilityTheory.pSpinOverlap`,
  `ProbabilityTheory.pSpinTerm`, `ProbabilityTheory.pSpinPartialSum`,
  `ProbabilityTheory.pSpinHamiltonian`, `ProbabilityTheory.tendsto_eLpNorm_pSpinPartialSum_sub`,
  `ProbabilityTheory.hasLaw_pSpinHamiltonian`, `ProbabilityTheory.integral_pSpinHamiltonian_sq`,
  `ProbabilityTheory.integral_pSpinHamiltonian_mul`,
  `ProbabilityTheory.integrable_exp_mul_pSpinHamiltonian`,
  `ProbabilityTheory.integral_exp_mul_pSpinHamiltonian`.
- **Partition function, free energy, Gibbs measure, and overlap law**:
  `ProbabilityTheory.pSpinPartition`, `ProbabilityTheory.pSpinRandomFreeEnergy`,
  `ProbabilityTheory.pSpinFreeEnergy`, `ProbabilityTheory.pSpinFreeEnergy_zero_weights`,
  `ProbabilityTheory.pSpinGibbsWeight`, `ProbabilityTheory.pSpinGibbsPMF`,
  `ProbabilityTheory.pSpinGibbsMeasure`, `ProbabilityTheory.pSpinReplicaMeasure`,
  `ProbabilityTheory.annealedTwoReplicaExpectation`, `ProbabilityTheory.pSpinOverlapArray`,
  `ProbabilityTheory.pSpinUnitVec`, `ProbabilityTheory.pSpinOverlapMeasure`,
  `ProbabilityTheory.pSpinOverlapLaw`, `ProbabilityTheory.isReplicaOverlapLaw_pSpinOverlapLaw`,
  `ProbabilityTheory.pSpinOverlapLaw_unitPsdOverlapCone_eq_one`,
  `ProbabilityTheory.annealedTwoReplicaExpectation_eq_integral_pSpinOverlapLaw`.
- **Ground-state energy and free-energy bounds**:
  `ProbabilityTheory.pSpinRandomGroundStateEnergy`, `ProbabilityTheory.pSpinGroundStateEnergy`,
  `ProbabilityTheory.pSpinFreeEnergy_sub_le_pSpinGroundStateEnergy`,
  `ProbabilityTheory.pSpinGroundStateEnergy_le_inv_mul_pSpinFreeEnergy`,
  `ProbabilityTheory.zero_le_pSpinGroundStateEnergy`,
  `ProbabilityTheory.lipschitzWith_pSpinRandomFreeEnergy`,
  `ProbabilityTheory.lipschitzWith_pSpinFreeEnergy`,
  `ProbabilityTheory.integrable_pSpinPartition`, `ProbabilityTheory.integral_pSpinPartition`,
  `ProbabilityTheory.pSpinFreeEnergy_le_annealed`,
  `ProbabilityTheory.pSpinFreeEnergy_le_parisiFunctional_diracZero`,
  `ProbabilityTheory.exists_quarterPowPSpinModel_annealed_bound`,
  `ProbabilityTheory.exists_quarterPowPSpinModel_le_parisiDiracZero`,
  `ProbabilityTheory.pSpinFreeEnergy_zero_le_fractionalMoment`,
  `ProbabilityTheory.pSpinFreeEnergy_zero_le_sqrt`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Gaussian Disorder, Ising Overlaps, and Mixed $p$-Spin Hamiltonian -/

section MixedPSpinHamiltonian

/-- Countable index type $\bigsqcup_{k=0}^\infty \{1, \dots, N\}^{k+2}$ of multi-spin Gaussian
couplings $g_{i_1, \dots, i_p}$ for $p = k + 2 \ge 2$. -/
abbrev PSpinCouplingIndex (N : ℕ) : Type := Σ k : ℕ, (Fin (k + 2) → Fin N)

/-- Predicate asserting that $(g_{\mathrm{idx}})$ is an independent family of standard
$\mathcal{N}(0, 1)$ Gaussian random variables on $(\Omega, P)$. -/
def IsStandardGaussianDisorder {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (g : PSpinCouplingIndex N → Ω → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ (∀ idx : PSpinCouplingIndex N, HasLaw (g idx) (gaussianReal 0 1) P) ∧
    iIndepFun g P

lemma isStandardGaussianDisorder_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (g : PSpinCouplingIndex N → Ω → ℝ) :
    IsStandardGaussianDisorder P g =
      (IsProbabilityMeasure P ∧
        (∀ idx : PSpinCouplingIndex N, HasLaw (g idx) (gaussianReal 0 1) P) ∧
        iIndepFun g P) := rfl

@[simp, grind =] lemma isStandardGaussianDisorder_iff {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (g : PSpinCouplingIndex N → Ω → ℝ) :
    IsStandardGaussianDisorder P g ↔
      IsProbabilityMeasure P ∧
        (∀ idx : PSpinCouplingIndex N, HasLaw (g idx) (gaussianReal 0 1) P) ∧
        iIndepFun g P := Iff.rfl

/-- Canonical Kolmogorov infinite-product realization of independent standard Gaussian disorder. -/
theorem isStandardGaussianDisorder_infinitePi (N : ℕ) :
    IsStandardGaussianDisorder
      (Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1))
      (fun idx ω ↦ ω idx) :=
  ⟨inferInstance, fun idx ↦ ⟨(measurable_pi_apply idx).aemeasurable,
    Measure.infinitePi_map_eval (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1) idx⟩,
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id⟩

/-- Non-vacuity witness: independent standard Gaussian disorder exists for every `N : ℕ`. -/
theorem exists_isStandardGaussianDisorder (N : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (g : PSpinCouplingIndex N → Ω → ℝ),
      IsStandardGaussianDisorder P g :=
  ⟨PSpinCouplingIndex N → ℝ, inferInstance,
    Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1), fun idx ω ↦ ω idx,
    isStandardGaussianDisorder_infinitePi N⟩

/-- Identically zero couplings fail `IsStandardGaussianDisorder` when $N \ge 1$. -/
theorem not_isStandardGaussianDisorder_zero {N : ℕ} (hN : 1 ≤ N) :
    ¬ IsStandardGaussianDisorder
      (Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1))
      (fun (_ : PSpinCouplingIndex N) _ ↦ 0) := by
  intro h
  have hlaw := h.2.1 ⟨0, fun _ ↦ ⟨0, hN⟩⟩
  have hvar : Var[id; Measure.map (fun _ : PSpinCouplingIndex N → ℝ ↦ (0 : ℝ))
      (Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1))] = (1 : ℝ) := by
    rw [hlaw.map_eq, variance_id_gaussianReal]; norm_num
  rw [variance_id_map aemeasurable_const, variance_eq_integral aemeasurable_const] at hvar
  simp at hvar

/-- Normalized Ising spin overlap
$R(\sigma_1, \sigma_2) = \frac{1}{N} \sum_{i=1}^N \sigma_{1,i}\sigma_{2,i}$ bridged directly to
`siteOverlap` and `isingSpin`. -/
noncomputable def pSpinOverlap {N : ℕ} (σ₁ σ₂ : Fin N → Bool) : ℝ :=
  siteOverlap Finset.univ (isingSpin ∘ σ₁) (isingSpin ∘ σ₂)

lemma pSpinOverlap_def {N : ℕ} (σ₁ σ₂ : Fin N → Bool) :
    pSpinOverlap σ₁ σ₂ = siteOverlap Finset.univ (isingSpin ∘ σ₁) (isingSpin ∘ σ₂) := rfl

@[simp, grind =] lemma pSpinOverlap_zero_dim (σ₁ σ₂ : Fin 0 → Bool) :
    pSpinOverlap σ₁ σ₂ = 0 := by
  rw [pSpinOverlap_def, Finset.univ_eq_empty, siteOverlap_empty]

/-- Symmetry of the normalized Ising spin overlap. -/
theorem pSpinOverlap_comm {N : ℕ} (σ₁ σ₂ : Fin N → Bool) :
    pSpinOverlap σ₁ σ₂ = pSpinOverlap σ₂ σ₁ :=
  siteOverlap_comm Finset.univ (isingSpin ∘ σ₁) (isingSpin ∘ σ₂)

/-- Every normalized Ising spin overlap lies in $[-1, 1]$. -/
theorem pSpinOverlap_mem_Icc {N : ℕ} (σ₁ σ₂ : Fin N → Bool) :
    pSpinOverlap σ₁ σ₂ ∈ Set.Icc (-1 : ℝ) 1 := by
  refine siteOverlap_mem_Icc (fun i _ ↦ ?_) (fun i _ ↦ ?_) <;>
    exact abs_le.mp (by simp [Function.comp_apply, abs_isingSpin])

/-- Absolute bound $|R(\sigma_1, \sigma_2)| \le 1$ on the normalized Ising spin overlap. -/
theorem abs_pSpinOverlap_le_one {N : ℕ} (σ₁ σ₂ : Fin N → Bool) : |pSpinOverlap σ₁ σ₂| ≤ 1 :=
  abs_le.mpr (pSpinOverlap_mem_Icc σ₁ σ₂)

/-- Unit self-overlap $R(\sigma, \sigma) = 1$ for $N \ge 1$. -/
theorem pSpinOverlap_self {N : ℕ} (hN : 1 ≤ N) (σ : Fin N → Bool) : pSpinOverlap σ σ = 1 :=
  siteOverlap_self_eq_one ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i _ ↦ by
    cases h : σ i <;> simp [Function.comp_apply, h]

@[simp, grind =] lemma pSpinOverlap_self_succ {N : ℕ} (σ : Fin (N + 1) → Bool) :
    pSpinOverlap σ σ = 1 :=
  pSpinOverlap_self (Nat.succ_pos N) σ

/-- Homogeneous $(k + 2)$-spin energy term
$\frac{\beta_{k+2}}{N^{(k+1)/2}} \sum_{i_1,\dots,i_{k+2}} g_{i_1,\dots,i_{k+2}}
\sigma_{i_1}\cdots\sigma_{i_{k+2}}$ of the mixed $p$-spin Hamiltonian. -/
noncomputable def pSpinTerm {N : ℕ} {Ω : Type*} (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ)
    (k : ℕ) (σ : Fin N → Bool) (ω : Ω) : ℝ :=
  (β (k + 2) / (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) *
    ∑ idx : Fin (k + 2) → Fin N, g ⟨k, idx⟩ ω * ∏ r : Fin (k + 2), isingSpin (σ (idx r))

lemma pSpinTerm_def {N : ℕ} {Ω : Type*} (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ) (k : ℕ)
    (σ : Fin N → Bool) (ω : Ω) :
    pSpinTerm β g k σ ω = (β (k + 2) / (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) *
      ∑ idx : Fin (k + 2) → Fin N, g ⟨k, idx⟩ ω * ∏ r : Fin (k + 2), isingSpin (σ (idx r)) := rfl

@[simp, grind =] lemma pSpinTerm_zero_left {N : ℕ} {Ω : Type*} (g : PSpinCouplingIndex N → Ω → ℝ)
    (k : ℕ) (σ : Fin N → Bool) (ω : Ω) : pSpinTerm 0 g k σ ω = 0 := by simp [pSpinTerm_def]

@[simp, grind =] lemma pSpinTerm_zero_disorder {N : ℕ} {Ω : Type*} (β : ℕ → ℝ) (k : ℕ)
    (σ : Fin N → Bool) (ω : Ω) :
    pSpinTerm β (0 : PSpinCouplingIndex N → Ω → ℝ) k σ ω = 0 := by simp [pSpinTerm_def]

@[simp] lemma pSpinTerm_smul {N : ℕ} {Ω : Type*} (c : ℝ) (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (k : ℕ) (σ : Fin N → Bool) (ω : Ω) :
    pSpinTerm (c • β) g k σ ω = c * pSpinTerm β g k σ ω := by
  simp [pSpinTerm_def, mul_div_assoc, mul_assoc]

/-- Partial sum $\sum_{k=0}^{M-1} H_{N, k+2}(\sigma)$ of the first $M$ interaction terms. -/
noncomputable def pSpinPartialSum {N : ℕ} {Ω : Type*} (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (M : ℕ) (σ : Fin N → Bool) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range M, pSpinTerm β g k σ ω

lemma pSpinPartialSum_def {N : ℕ} {Ω : Type*} (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ)
    (M : ℕ) (σ : Fin N → Bool) (ω : Ω) :
    pSpinPartialSum β g M σ ω = ∑ k ∈ Finset.range M, pSpinTerm β g k σ ω := rfl

@[simp, grind =] lemma pSpinPartialSum_zero {N : ℕ} {Ω : Type*} (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (σ : Fin N → Bool) (ω : Ω) :
    pSpinPartialSum β g 0 σ ω = 0 := by simp [pSpinPartialSum_def]

@[simp, grind =] lemma pSpinPartialSum_zero_left {N : ℕ} {Ω : Type*}
    (g : PSpinCouplingIndex N → Ω → ℝ) (M : ℕ) (σ : Fin N → Bool) (ω : Ω) :
    pSpinPartialSum 0 g M σ ω = 0 := by simp [pSpinPartialSum_def]

@[simp, grind =] lemma pSpinPartialSum_zero_disorder {N : ℕ} {Ω : Type*} (β : ℕ → ℝ) (M : ℕ)
    (σ : Fin N → Bool) (ω : Ω) :
    pSpinPartialSum β (0 : PSpinCouplingIndex N → Ω → ℝ) M σ ω = 0 := by simp [pSpinPartialSum_def]

@[simp] lemma pSpinPartialSum_smul {N : ℕ} {Ω : Type*} (c : ℝ) (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (M : ℕ) (σ : Fin N → Bool) (ω : Ω) :
    pSpinPartialSum (c • β) g M σ ω = c * pSpinPartialSum β g M σ ω := by
  simp [pSpinPartialSum_def, Finset.mul_sum]

lemma pSpinPartialSum_succ {N : ℕ} {Ω : Type*} (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ)
    (M : ℕ) (σ : Fin N → Bool) (ω : Ω) :
    pSpinPartialSum β g (M + 1) σ ω = pSpinPartialSum β g M σ ω + pSpinTerm β g M σ ω :=
  Finset.sum_range_succ _ M

/-- Mixed $p$-spin Sherrington–Kirkpatrick Hamiltonian
$H_N(\sigma) = \sum_{k=0}^\infty H_{N, k+2}(\sigma)$. -/
noncomputable def pSpinHamiltonian {N : ℕ} {Ω : Type*} (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (σ : Fin N → Bool) (ω : Ω) : ℝ :=
  ∑' k : ℕ, pSpinTerm β g k σ ω

lemma pSpinHamiltonian_def {N : ℕ} {Ω : Type*} (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ)
    (σ : Fin N → Bool) (ω : Ω) :
    pSpinHamiltonian β g σ ω = ∑' k : ℕ, pSpinTerm β g k σ ω := rfl

@[simp, grind =] lemma pSpinHamiltonian_zero_left {N : ℕ} {Ω : Type*}
    (g : PSpinCouplingIndex N → Ω → ℝ) (σ : Fin N → Bool) (ω : Ω) :
    pSpinHamiltonian 0 g σ ω = 0 := by simp [pSpinHamiltonian_def]

@[simp, grind =] lemma pSpinHamiltonian_zero_disorder {N : ℕ} {Ω : Type*} (β : ℕ → ℝ)
    (σ : Fin N → Bool) (ω : Ω) :
    pSpinHamiltonian β (0 : PSpinCouplingIndex N → Ω → ℝ) σ ω = 0 := by
  simp [pSpinHamiltonian_def]

@[simp] lemma pSpinHamiltonian_smul {N : ℕ} {Ω : Type*} (c : ℝ) (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (σ : Fin N → Bool) (ω : Ω) :
    pSpinHamiltonian (c • β) g σ ω = c * pSpinHamiltonian β g σ ω := by
  simp only [pSpinHamiltonian_def, pSpinTerm_smul, ← tsum_mul_left]

/-- Pointwise scalar rescaling identity $H_N(\gamma \beta, \sigma) = \gamma H_N(\beta, \sigma)$. -/
theorem pSpinHamiltonian_const_mul {N : ℕ} {Ω : Type*} (β : ℕ → ℝ) (γ : ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (σ : Fin N → Bool) (ω : Ω) :
    pSpinHamiltonian (fun p ↦ γ * β p) g σ ω = γ * pSpinHamiltonian β g σ ω :=
  pSpinHamiltonian_smul γ β g σ ω

private lemma hasLaw_sum_mul_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι κ : Type*} [Fintype ι] {emb : ι → κ} (hemb : Function.Injective emb)
    {g : κ → Ω → ℝ} (hind : iIndepFun g P) (hlaw : ∀ j, HasLaw (g j) (gaussianReal 0 1) P)
    (c : ι → ℝ) :
    HasLaw (fun ω ↦ ∑ i : ι, c i * g (emb i) ω)
      (gaussianReal 0 ((∑ i : ι, (c i) ^ 2).toNNReal)) P := by
  have hm : ∀ i : ι, AEMeasurable (fun ω ↦ c i * g (emb i) ω) P :=
    fun i ↦ (hlaw (emb i)).aemeasurable.const_mul (c i)
  refine ⟨Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hm i,
    Measure.ext_of_charFun <| funext fun t ↦ ?_⟩
  have hind' : iIndepFun (fun i ω ↦ c i * g (emb i) ω) P :=
    (hind.precomp hemb).comp (fun i x ↦ c i * x) fun _ ↦ measurable_const_mul _
  rw [congr_fun (hind'.charFun_map_fun_sum_eq_prod hm) t, Finset.prod_apply, charFun_gaussianReal]
  have hterm : ∀ i : ι, charFun (P.map (fun ω ↦ c i * g (emb i) ω)) t =
      Complex.exp (-(((c i) ^ 2 : ℝ) * (t : ℂ) ^ 2 / 2)) := fun i ↦ by
    have hmap : P.map (fun ω ↦ c i * g (emb i) ω) = (gaussianReal 0 1).map (fun x ↦ c i * x) := by
      change P.map ((fun x ↦ c i * x) ∘ g (emb i)) = _
      rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul _).aemeasurable
        (hlaw (emb i)).aemeasurable, (hlaw (emb i)).map_eq]
    rw [hmap, gaussianReal_map_const_mul, charFun_gaussianReal]; simp [mul_zero, sq]
  simp_rw [hterm, ← Complex.exp_sum, Finset.sum_neg_distrib]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, neg_inj,
    Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [← Finset.sum_div, ← Finset.sum_mul]; push_cast; rfl

private lemma hasLaw_gaussianReal_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} {X : Ω → ℝ} {v : ℕ → ℝ≥0} {vLim : ℝ≥0}
    (hS : ∀ M, HasLaw (S M) (gaussianReal 0 (v M)) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun M ↦ S M ω) atTop (𝓝 (X ω)))
    (hv : Tendsto (fun M ↦ (v M : ℝ)) atTop (𝓝 (vLim : ℝ))) :
    HasLaw X (gaussianReal 0 vLim) P := by
  have hX : AEMeasurable X P := aemeasurable_of_tendsto_metrizable_ae atTop
    (fun M ↦ (hS M).aemeasurable) hae
  refine ⟨hX, Measure.ext_of_charFun <| funext fun t ↦ ?_⟩
  let φ : ℝ → ℂ := fun y ↦ Complex.exp (((t * y : ℝ) : ℂ) * Complex.I)
  have hφ : Continuous φ := by fun_prop
  have hmapEq : ∀ {Y : Ω → ℝ}, AEMeasurable Y P → charFun (P.map Y) t = ∫ ω, φ (Y ω) ∂P :=
    fun hY ↦ by
      rw [charFun_apply_real, integral_map hY (by fun_prop)]; congr 1; ext ω; simp [φ, mul_assoc]
  have hlim1 : Tendsto (fun M ↦ charFun (P.map (S M)) t) atTop (𝓝 (charFun (P.map X) t)) := by
    simp_rw [hmapEq (hS _).aemeasurable, hmapEq hX]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun M ↦ (hφ.measurable.comp_aemeasurable (hS M).aemeasurable).aestronglyMeasurable)
      (integrable_const 1)
      (fun _ ↦ Eventually.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
      (by filter_upwards [hae] with ω hω using (hφ.tendsto (X ω)).comp hω)
  have hlim2 : Tendsto (fun M ↦ charFun (P.map (S M)) t) atTop
      (𝓝 (charFun (gaussianReal 0 vLim) t)) := by
    have hcf : ∀ M, charFun (P.map (S M)) t =
        Complex.exp (-(((v M : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) :=
      fun M ↦ by rw [(hS M).map_eq, charFun_gaussianReal]; simp
    simp_rw [hcf, charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    exact ((by fun_prop : Continuous fun u : ℝ ↦
      Complex.exp (-((u : ℂ) * (t : ℂ) ^ 2 / 2))).tendsto (vLim : ℝ)).comp hv
  exact tendsto_nhds_unique hlim1 hlim2

private lemma rpow_half_sq_nat (N k : ℕ) :
    ((N : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) ^ 2 = (N : ℝ) ^ (k + 1) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg N), Nat.cast_ofNat,
    div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]

private lemma pSpinTerm_linearComb_coeff_sq_sum {N : ℕ} (β : ℕ → ℝ) (k : ℕ) (a b : ℝ)
    (σ₁ σ₂ : Fin N → Bool) :
    (∑ idx : Fin (k + 2) → Fin N,
      ((β (k + 2) / (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) *
        (a * (∏ r : Fin (k + 2), isingSpin (σ₁ (idx r))) +
          b * (∏ r : Fin (k + 2), isingSpin (σ₂ (idx r))))) ^ 2) =
      (N : ℝ) * ((β (k + 2)) ^ 2 *
        (a ^ 2 + 2 * a * b * (pSpinOverlap σ₁ σ₂) ^ (k + 2) + b ^ 2)) := by
  have hsq (σ : Fin N → Bool) (idx : Fin (k + 2) → Fin N) :
      (∏ r : Fin (k + 2), isingSpin (σ (idx r))) ^ 2 = 1 := by rw [← Finset.prod_pow]; simp
  have hexp (idx : Fin (k + 2) → Fin N) :
      ((β (k + 2) / (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) *
        (a * (∏ r, isingSpin (σ₁ (idx r))) + b * (∏ r, isingSpin (σ₂ (idx r))))) ^ 2 =
      ((β (k + 2)) ^ 2 / (N : ℝ) ^ (k + 1)) * (a ^ 2 + b ^ 2 +
        2 * a * b * ∏ r, (isingSpin (σ₁ (idx r)) * isingSpin (σ₂ (idx r)))) := by
    have hp := (Finset.prod_mul_distrib (s := Finset.univ)
      (f := fun r : Fin (k + 2) ↦ isingSpin (σ₁ (idx r)))
      (g := fun r : Fin (k + 2) ↦ isingSpin (σ₂ (idx r)))).symm
    rw [mul_pow, div_pow, rpow_half_sq_nat, add_sq, mul_pow, mul_pow, hsq σ₁, hsq σ₂]
    linear_combination ((β (k + 2)) ^ 2 / (N : ℝ) ^ (k + 1)) * (2 * a * b) * hp
  have hprod : (∑ idx : Fin (k + 2) → Fin N,
      ∏ r : Fin (k + 2), isingSpin (σ₁ (idx r)) * isingSpin (σ₂ (idx r))) =
      (∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i)) ^ (k + 2) := by
    symm
    calc (∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i)) ^ (k + 2)
      _ = ∏ _ : Fin (k + 2), ∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i) := by simp
      _ = ∑ idx : Fin (k + 2) → Fin N,
          ∏ r : Fin (k + 2), isingSpin (σ₁ (idx r)) * isingSpin (σ₂ (idx r)) := Fintype.prod_sum _
  simp_rw [hexp, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hprod,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hov : (∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i)) =
        (N : ℝ) * pSpinOverlap σ₁ σ₂ := by
      rw [pSpinOverlap_def, siteOverlap_def, Finset.card_univ, Fintype.card_fin]
      simp only [Function.comp_apply]; field_simp [hN0]
    rw [hov, mul_pow, pow_succ' (N : ℝ) (k + 1)]; field_simp [pow_ne_zero _ hN0]; ring

private lemma hasLaw_pSpinTerm {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (β : ℕ → ℝ) {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g)
    (k : ℕ) (σ : Fin N → Bool) :
    HasLaw (pSpinTerm β g k σ) (gaussianReal 0 (((N : ℝ) * (β (k + 2)) ^ 2).toNNReal)) P := by
  have := hdis.1
  let c : (Fin (k + 2) → Fin N) → ℝ := fun idx ↦
    (β (k + 2) / (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) * ∏ r : Fin (k + 2), isingSpin (σ (idx r))
  have hlaw := hasLaw_sum_mul_stdGaussian
    (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2 :
      Function.Injective fun idx : Fin (k + 2) → Fin N ↦ (⟨k, idx⟩ : PSpinCouplingIndex N))
    hdis.2.2 hdis.2.1 c
  have hfun : pSpinTerm β g k σ = fun ω ↦ ∑ idx, c idx * g ⟨k, idx⟩ ω := by
    ext ω; simp only [pSpinTerm_def, c, Finset.mul_sum]; congr 1; ext idx; ring
  have hvar : (∑ idx, (c idx) ^ 2) = (N : ℝ) * (β (k + 2)) ^ 2 := by
    simpa [c] using pSpinTerm_linearComb_coeff_sq_sum β k 1 0 σ σ
  rwa [← hfun, hvar] at hlaw

private lemma hasLaw_gaussianReal_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (h : HasLaw X (gaussianReal 0 v) P) : MemLp X 2 P := by
  have hm2 : MemLp (id : ℝ → ℝ) ((2 : ℝ≥0) : ℝ≥0∞) (gaussianReal 0 v) := memLp_id_gaussianReal 2
  rw [← h.map_eq] at hm2; simpa using hm2.comp_of_map h.aemeasurable

private lemma hasLaw_gaussianReal_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (h : HasLaw X (gaussianReal 0 v) P) :
    ∫ ω, (X ω) ^ 2 ∂P = (v : ℝ) := by
  have hi : ∫ ω, ((fun x : ℝ ↦ x ^ 2) ∘ X) ω ∂P = ∫ x, x ^ 2 ∂(gaussianReal 0 v) :=
    h.integral_comp (continuous_pow 2).aestronglyMeasurable
  have hvar : Var[id; gaussianReal 0 v] = (v : ℝ) := variance_id_gaussianReal
  rw [variance_eq_integral measurable_id.aemeasurable] at hvar
  simp only [id_eq, integral_id_gaussianReal, sub_zero] at hvar
  exact hi.trans hvar

private lemma tsum_eLpNorm_pSpinTerm_ne_top {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) (σ : Fin N → Bool) :
    ∑' k : ℕ, eLpNorm (pSpinTerm β g k σ) 2 P ≠ ∞ := by
  have hnorm : ∀ k : ℕ, eLpNorm (pSpinTerm β g k σ) 2 P =
      ENNReal.ofReal (Real.sqrt N * |β (k + 2)|) := fun k ↦ by
    have hlaw := hasLaw_pSpinTerm β hdis k σ
    have heq := MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (hasLaw_gaussianReal_memLp_two hlaw)
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs,
      hasLaw_gaussianReal_integral_sq hlaw,
      Real.coe_toNNReal _ (by positivity : 0 ≤ (N : ℝ) * (β (k + 2)) ^ 2)] at heq
    rw [heq, ← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq_eq_abs]
  simp_rw [hnorm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    (hβ.summable_abs.mul_left (Real.sqrt N))]
  exact ENNReal.ofReal_ne_top

private lemma ae_summable_pSpinTerm {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) (σ : Fin N → Bool) :
    ∀ᵐ ω ∂P, Summable fun k : ℕ ↦ pSpinTerm β g k σ ω := by
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (tsum_eLpNorm_pSpinTerm_ne_top hβ hdis σ)] with ω hω using hω.of_norm

/-- $L^2(\Omega, P)$ convergence of the finite-mode partial sums `pSpinPartialSum` to
`pSpinHamiltonian`. -/
theorem tendsto_eLpNorm_pSpinPartialSum_sub {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) (σ : Fin N → Bool) :
    Tendsto (fun M ↦ eLpNorm (pSpinPartialSum β g M σ - pSpinHamiltonian β g σ) 2 P)
      atTop (𝓝 0) := by
  have hmem : ∀ k, MemLp (pSpinTerm β g k σ) 2 P :=
    fun k ↦ hasLaw_gaussianReal_memLp_two (hasLaw_pSpinTerm β hdis k σ)
  let F : ℕ → Lp ℝ 2 P := fun k ↦ (hmem k).toLp (pSpinTerm β g k σ)
  have hFsum : ∑' k, ‖F k‖ₑ ≠ ∞ := by
    simp_rw [fun k ↦ (Lp.eNorm_def (F k)).trans (eLpNorm_congr_ae (hmem k).coeFn_toLp)]
    exact tsum_eLpNorm_pSpinTerm_ne_top hβ hdis σ
  have haeEq : ⇑(∑' k, F k) =ᵐ[P] pSpinHamiltonian β g σ := by
    filter_upwards [Lp.coeFn_tsum hFsum, ae_all_iff.mpr fun k ↦ (hmem k).coeFn_toLp]
      with ω h1 h2 using h1.trans (tsum_congr h2)
  have htend : Tendsto (fun M ↦ ‖(∑ k ∈ Finset.range M, F k) - ∑' k, F k‖ₑ) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Continuous.tendsto continuous_eNorm 0).comp
      (tendsto_sub_nhds_zero_iff.mpr (Summable.of_eNorm hFsum).hasSum.tendsto_sum_nat)
  refine htend.congr fun M ↦ ?_
  rw [Lp.eNorm_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (∑ k ∈ Finset.range M, F k) (∑' k, F k),
    Lp.coeFn_fun_finsetSum (Finset.range M) F, haeEq,
    ae_all_iff.mpr fun k ↦ (hmem k).coeFn_toLp] with ω hsub hfin hts hfk
  simp only [Pi.sub_apply] at hsub ⊢
  rw [hsub, hfin, hts, pSpinPartialSum_def]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ hfk k

private lemma hasLaw_linearComb_pSpinHamiltonian {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) (a b : ℝ)
    (σ₁ σ₂ : Fin N → Bool) :
    HasLaw (fun ω ↦ a * pSpinHamiltonian β g σ₁ ω + b * pSpinHamiltonian β g σ₂ ω)
      (gaussianReal 0 (((N : ℝ) * (a ^ 2 * pSpinCovSeries β 1 +
        2 * a * b * pSpinCovSeries β (pSpinOverlap σ₁ σ₂) +
          b ^ 2 * pSpinCovSeries β 1)).toNNReal)) P := by
  have := hdis.1
  have hpart (M : ℕ) :
      HasLaw (fun ω ↦ a * pSpinPartialSum β g M σ₁ ω + b * pSpinPartialSum β g M σ₂ ω)
        (gaussianReal 0 (((N : ℝ) * ∑ k ∈ Finset.range M, (β (k + 2)) ^ 2 *
          (a ^ 2 + 2 * a * b * (pSpinOverlap σ₁ σ₂) ^ (k + 2) + b ^ 2)).toNNReal)) P := by
    let c : (Σ k : Fin M, (Fin (k.val + 2) → Fin N)) → ℝ := fun p ↦
      (β (p.1.val + 2) / (N : ℝ) ^ (((p.1.val + 1 : ℕ) : ℝ) / 2)) *
        (a * (∏ r : Fin (p.1.val + 2), isingSpin (σ₁ (p.2 r))) +
          b * (∏ r : Fin (p.1.val + 2), isingSpin (σ₂ (p.2 r))))
    have hemb : Function.Injective
        (fun p : Σ k : Fin M, (Fin (k.val + 2) → Fin N) ↦
          (⟨p.1.val, p.2⟩ : PSpinCouplingIndex N)) := by
      rintro ⟨⟨k₁, hk₁⟩, idx₁⟩ ⟨⟨k₂, hk₂⟩, idx₂⟩ h
      obtain ⟨rfl, hidx⟩ := Sigma.mk.inj h; obtain rfl := eq_of_heq hidx; rfl
    have hlaw := hasLaw_sum_mul_stdGaussian hemb hdis.2.2 hdis.2.1 c
    have hfun : (fun ω ↦ a * pSpinPartialSum β g M σ₁ ω + b * pSpinPartialSum β g M σ₂ ω) =
        fun ω ↦ ∑ p, c p * g ⟨p.1.val, p.2⟩ ω := by
      ext ω; simp only [pSpinPartialSum_def, pSpinTerm_def, c, Fintype.sum_sigma,
        ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1; ext k; congr 1; ext idx; ring
    have hvar : (∑ p, (c p) ^ 2) = (N : ℝ) * ∑ k ∈ Finset.range M, (β (k + 2)) ^ 2 *
        (a ^ 2 + 2 * a * b * (pSpinOverlap σ₁ σ₂) ^ (k + 2) + b ^ 2) := by
      simp only [Fintype.sum_sigma, c, pSpinTerm_linearComb_coeff_sq_sum, ← Finset.mul_sum,
        ← Fin.sum_univ_eq_sum_range]
    rwa [← hfun, hvar] at hlaw
  refine hasLaw_gaussianReal_of_tendsto_ae hpart ?_ ?_
  · filter_upwards [ae_summable_pSpinTerm hβ hdis σ₁, ae_summable_pSpinTerm hβ hdis σ₂]
      with ω h₁ h₂
    exact (h₁.hasSum.tendsto_sum_nat.const_mul a).add (h₂.hasSum.tendsto_sum_nat.const_mul b)
  · have ht1 : Tendsto (fun M ↦ ∑ k ∈ Finset.range M, (β (k + 2)) ^ 2 * (1 : ℝ) ^ (k + 2))
        atTop (𝓝 (pSpinCovSeries β 1)) :=
      (hβ.summable_covSeries (by norm_num : |(1 : ℝ)| ≤ 1)).hasSum.tendsto_sum_nat
    have htR : Tendsto
        (fun M ↦ ∑ k ∈ Finset.range M, (β (k + 2)) ^ 2 * (pSpinOverlap σ₁ σ₂) ^ (k + 2))
        atTop (𝓝 (pSpinCovSeries β (pSpinOverlap σ₁ σ₂))) :=
      (hβ.summable_covSeries (abs_pSpinOverlap_le_one σ₁ σ₂)).hasSum.tendsto_sum_nat
    have htReal : Tendsto (fun M ↦ (N : ℝ) * ∑ k ∈ Finset.range M, (β (k + 2)) ^ 2 *
        (a ^ 2 + 2 * a * b * (pSpinOverlap σ₁ σ₂) ^ (k + 2) + b ^ 2)) atTop
        (𝓝 ((N : ℝ) * (a ^ 2 * pSpinCovSeries β 1 +
          2 * a * b * pSpinCovSeries β (pSpinOverlap σ₁ σ₂) + b ^ 2 * pSpinCovSeries β 1))) := by
      refine ((((ht1.const_mul (a ^ 2)).add (htR.const_mul (2 * a * b))).add
        (ht1.const_mul (b ^ 2))).const_mul (N : ℝ)).congr fun M ↦ ?_
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, one_pow, mul_one]; congr 1; ext k; ring
    exact ((by simpa [Real.coe_toNNReal'] using
      continuous_id.max continuous_const : Continuous fun x : ℝ ↦ (x.toNNReal : ℝ)).tendsto
      _).comp htReal

/-- Centered Gaussian law $H_N(\sigma) \sim \mathcal{N}(0, N\xi(1))$ of the mixed $p$-spin
Hamiltonian. -/
theorem hasLaw_pSpinHamiltonian {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) (σ : Fin N → Bool) :
    HasLaw (pSpinHamiltonian β g σ)
      (gaussianReal 0 (((N : ℝ) * pSpinCovSeries β 1).toNNReal)) P := by
  simpa using hasLaw_linearComb_pSpinHamiltonian hβ hdis 1 0 σ σ

/-- Exact second moment $\mathbb{E}[H_N(\sigma)^2] = N\xi(1)$ of the mixed $p$-spin Hamiltonian. -/
theorem integral_pSpinHamiltonian_sq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) (σ : Fin N → Bool) :
    ∫ ω, (pSpinHamiltonian β g σ ω) ^ 2 ∂P = (N : ℝ) * pSpinCovSeries β 1 := by
  rw [hasLaw_gaussianReal_integral_sq (hasLaw_pSpinHamiltonian hβ hdis σ),
    Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg N) (pSpinCovSeries_one_nonneg β))]

/-- Exact covariance $\mathbb{E}[H_N(\sigma_1) H_N(\sigma_2)] = N \xi(R(\sigma_1, \sigma_2))$ of
the mixed $p$-spin Hamiltonian. -/
theorem integral_pSpinHamiltonian_mul {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) (σ₁ σ₂ : Fin N → Bool) :
    ∫ ω, pSpinHamiltonian β g σ₁ ω * pSpinHamiltonian β g σ₂ ω ∂P =
      (N : ℝ) * pSpinCovSeries β (pSpinOverlap σ₁ σ₂) := by
  have hm₁ := hasLaw_gaussianReal_memLp_two (hasLaw_pSpinHamiltonian hβ hdis σ₁)
  have hm₂ := hasLaw_gaussianReal_memLp_two (hasLaw_pSpinHamiltonian hβ hdis σ₂)
  have hlawSum : HasLaw (fun ω ↦ pSpinHamiltonian β g σ₁ ω + pSpinHamiltonian β g σ₂ ω)
      (gaussianReal 0 (((N : ℝ) * (2 * pSpinCovSeries β 1 +
        2 * pSpinCovSeries β (pSpinOverlap σ₁ σ₂))).toNNReal)) P := by
    have hl := hasLaw_linearComb_pSpinHamiltonian hβ hdis 1 1 σ₁ σ₂
    have hfn : (fun ω ↦ 1 * pSpinHamiltonian β g σ₁ ω + 1 * pSpinHamiltonian β g σ₂ ω) =
        fun ω ↦ pSpinHamiltonian β g σ₁ ω + pSpinHamiltonian β g σ₂ ω := by ext ω; ring
    have hv : (1 : ℝ) ^ 2 * pSpinCovSeries β 1 +
        2 * 1 * 1 * pSpinCovSeries β (pSpinOverlap σ₁ σ₂) + 1 ^ 2 * pSpinCovSeries β 1 =
        2 * pSpinCovSeries β 1 + 2 * pSpinCovSeries β (pSpinOverlap σ₁ σ₂) := by ring
    rwa [hfn, hv] at hl
  have hnn : 0 ≤ 2 * pSpinCovSeries β 1 + 2 * pSpinCovSeries β (pSpinOverlap σ₁ σ₂) := by
    have hsum : 0 ≤ pSpinCovSeries β 1 + pSpinCovSeries β (pSpinOverlap σ₁ σ₂) := by
      rw [pSpinCovSeries_def, pSpinCovSeries_def]
      exact (tsum_nonneg fun k ↦ by
        have habs : |(pSpinOverlap σ₁ σ₂) ^ (k + 2)| ≤ 1 := by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_pSpinOverlap_le_one σ₁ σ₂)
        simp only [one_pow, mul_one]
        nlinarith [sq_nonneg (β (k + 2)), (abs_le.mp habs).1]).trans_eq
        ((hβ.summable_covSeries (by norm_num : |(1 : ℝ)| ≤ 1)).tsum_add
          (hβ.summable_covSeries (abs_pSpinOverlap_le_one σ₁ σ₂)))
    linarith
  have hsqSum := hasLaw_gaussianReal_integral_sq hlawSum
  rw [Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg N) hnn)] at hsqSum
  have hexp : (fun ω ↦ (pSpinHamiltonian β g σ₁ ω + pSpinHamiltonian β g σ₂ ω) ^ 2) =
      fun ω ↦ ((pSpinHamiltonian β g σ₁ ω) ^ 2 + (pSpinHamiltonian β g σ₂ ω) ^ 2) +
        2 * (pSpinHamiltonian β g σ₁ ω * pSpinHamiltonian β g σ₂ ω) := by ext ω; ring
  have hi₁ : Integrable (fun ω ↦ (pSpinHamiltonian β g σ₁ ω) ^ 2) P := hm₁.integrable_sq
  have hi₂ : Integrable (fun ω ↦ (pSpinHamiltonian β g σ₂ ω) ^ 2) P := hm₂.integrable_sq
  have hi₁₂ : Integrable (fun ω ↦ pSpinHamiltonian β g σ₁ ω * pSpinHamiltonian β g σ₂ ω) P :=
    hm₁.integrable_mul hm₂
  rw [hexp, integral_add (hi₁.fun_add hi₂) (hi₁₂.const_mul 2), integral_add hi₁ hi₂,
    integral_const_mul, integral_pSpinHamiltonian_sq hβ hdis σ₁,
    integral_pSpinHamiltonian_sq hβ hdis σ₂] at hsqSum
  linarith

/-- Exponential integrability $\mathbb{E}[\exp(t H_N(\sigma))] < \infty$ of `pSpinHamiltonian`. -/
theorem integrable_exp_mul_pSpinHamiltonian {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) (t : ℝ) (σ : Fin N → Bool) :
    Integrable (fun ω ↦ Real.exp (t * pSpinHamiltonian β g σ ω)) P := by
  have hlaw := hasLaw_pSpinHamiltonian hβ hdis σ
  exact (hlaw.map_eq ▸ integrable_exp_mul_gaussianReal t :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (P.map (pSpinHamiltonian β g σ))).comp_aemeasurable
    hlaw.aemeasurable

/-- Moment generating function $\mathbb{E}[\exp(t H_N(\sigma))] = \exp(\frac{t^2}{2} N \xi(1))$. -/
theorem integral_exp_mul_pSpinHamiltonian {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) (t : ℝ) (σ : Fin N → Bool) :
    ∫ ω, Real.exp (t * pSpinHamiltonian β g σ ω) ∂P =
      Real.exp ((t ^ 2 / 2) * ((N : ℝ) * pSpinCovSeries β 1)) := by
  have hlaw := hasLaw_pSpinHamiltonian hβ hdis σ
  have hi : ∫ ω, ((fun x : ℝ ↦ Real.exp (t * x)) ∘ pSpinHamiltonian β g σ) ω ∂P =
      ∫ x, Real.exp (t * x) ∂(gaussianReal 0 (((N : ℝ) * pSpinCovSeries β 1).toNNReal)) :=
    hlaw.integral_comp (by fun_prop)
  have hm := congr_fun
    (mgf_fun_id_gaussianReal (μ := 0) (v := ((N : ℝ) * pSpinCovSeries β 1).toNNReal)) t
  simp only [mgf, zero_mul, zero_add,
    Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg N) (pSpinCovSeries_one_nonneg β))] at hm
  exact hi.trans (hm.trans (by congr 1; ring))

end MixedPSpinHamiltonian

/-! ### Partition Function, Free Energy, Gibbs Measure, and Replica Overlap Law -/

section GibbsAndOverlapLaw

/-- Partition function
$Z_N(\beta, h) = \sum_{\sigma \in \{-1,1\}^N} \exp(H_N(\sigma) + h \sum_i \sigma_i)$. -/
noncomputable def pSpinPartition {N : ℕ} {Ω : Type*} (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) (ω : Ω) : ℝ :=
  ∑ σ : Fin N → Bool, Real.exp (pSpinHamiltonian β g σ ω + h * ∑ i : Fin N, isingSpin (σ i))

lemma pSpinPartition_def {N : ℕ} {Ω : Type*} (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ)
    (h : ℝ) (ω : Ω) :
    pSpinPartition β g h ω = ∑ σ : Fin N → Bool,
      Real.exp (pSpinHamiltonian β g σ ω + h * ∑ i : Fin N, isingSpin (σ i)) := rfl

/-- Strict positivity $Z_N(\beta, h) > 0$ of the mixed $p$-spin partition function. -/
theorem pSpinPartition_pos {N : ℕ} {Ω : Type*} (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ)
    (h : ℝ) (ω : Ω) : 0 < pSpinPartition β g h ω :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

@[simp] lemma pSpinPartition_ne_zero {N : ℕ} {Ω : Type*} (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) (ω : Ω) : pSpinPartition β g h ω ≠ 0 :=
  (pSpinPartition_pos β g h ω).ne'

private lemma sum_exp_isingSpin_field (N : ℕ) (h : ℝ) :
    (∑ σ : Fin N → Bool, Real.exp (h * ∑ i : Fin N, isingSpin (σ i))) = (2 * Real.cosh h) ^ N := by
  have h1 : ∀ σ : Fin N → Bool, Real.exp (h * ∑ i : Fin N, isingSpin (σ i)) =
      ∏ i : Fin N, Real.exp (h * isingSpin (σ i)) := fun _ ↦ by rw [Finset.mul_sum, Real.exp_sum]
  have h2 : ∑ b : Bool, Real.exp (h * isingSpin b) = 2 * Real.cosh h := by
    rw [Fintype.sum_bool, isingSpin_true, isingSpin_false, mul_one, mul_neg, mul_one, Real.cosh_eq]
    ring
  simp_rw [h1, ← Fintype.prod_sum fun (_ : Fin N) (b : Bool) ↦ Real.exp (h * isingSpin b), h2]; simp

@[simp, grind =] lemma pSpinPartition_zero_weights {N : ℕ} {Ω : Type*}
    (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) (ω : Ω) :
    pSpinPartition 0 g h ω = (2 * Real.cosh h) ^ N := by
  simp only [pSpinPartition_def, pSpinHamiltonian_zero_left, zero_add]
  exact sum_exp_isingSpin_field N h

/-- Random finite-volume free energy density $\frac{1}{N} \log Z_N(\beta, h)(\omega)$. -/
noncomputable def pSpinRandomFreeEnergy {N : ℕ} {Ω : Type*} (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) (ω : Ω) : ℝ :=
  (1 / (N : ℝ)) * Real.log (pSpinPartition β g h ω)

lemma pSpinRandomFreeEnergy_def {N : ℕ} {Ω : Type*} (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ)
    (h : ℝ) (ω : Ω) :
    pSpinRandomFreeEnergy β g h ω = (1 / (N : ℝ)) * Real.log (pSpinPartition β g h ω) := rfl

@[simp, grind =] lemma pSpinRandomFreeEnergy_zero_dim {Ω : Type*} (β : ℕ → ℝ)
    (g : PSpinCouplingIndex 0 → Ω → ℝ) (h : ℝ) (ω : Ω) :
    pSpinRandomFreeEnergy β g h ω = 0 := by simp [pSpinRandomFreeEnergy_def]

/-- Exact random free energy $\frac{1}{N} \log Z_N(0, h) = \log(2\cosh h)$ at $\beta = 0$. -/
theorem pSpinRandomFreeEnergy_zero_weights {N : ℕ} (hN : 1 ≤ N) {Ω : Type*}
    (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) (ω : Ω) :
    pSpinRandomFreeEnergy 0 g h ω = Real.log (2 * Real.cosh h) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [pSpinRandomFreeEnergy_def, pSpinPartition_zero_weights, Real.log_pow]; field_simp [hN0]

/-- Quenched finite-volume free energy
$F_N(\beta, h) = \frac{1}{N} \mathbb{E}[\log Z_N(\beta, h)]$. -/
noncomputable def pSpinFreeEnergy {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∫ ω, Real.log (pSpinPartition β g h ω) ∂P

lemma pSpinFreeEnergy_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) :
    pSpinFreeEnergy P β g h = (1 / (N : ℝ)) * ∫ ω, Real.log (pSpinPartition β g h ω) ∂P := rfl

@[simp, grind =] lemma pSpinFreeEnergy_zero_dim {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℕ → ℝ) (g : PSpinCouplingIndex 0 → Ω → ℝ) (h : ℝ) :
    pSpinFreeEnergy P β g h = 0 := by simp [pSpinFreeEnergy_def]

@[simp, grind =] lemma pSpinFreeEnergy_zero_measure {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) :
    pSpinFreeEnergy (0 : Measure Ω) β g h = 0 := by simp [pSpinFreeEnergy_def]

@[simp] theorem integral_pSpinRandomFreeEnergy {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) :
    ∫ ω, pSpinRandomFreeEnergy β g h ω ∂P = pSpinFreeEnergy P β g h :=
  integral_const_mul _ _

/-- Exact quenched free energy $F_N(0, h) = \log(2\cosh h)$ at zero interaction weights $\beta = 0$
for $N \ge 1$ and any probability measure `P`. -/
theorem pSpinFreeEnergy_zero_weights {N : ℕ} (hN : 1 ≤ N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) :
    pSpinFreeEnergy P 0 g h = Real.log (2 * Real.cosh h) := by
  rw [← integral_pSpinRandomFreeEnergy]
  simp_rw [pSpinRandomFreeEnergy_zero_weights hN g h]; simp

/-- Random Boltzmann–Gibbs probability weight $G_N(\{\sigma\})$ on `Fin N → Bool`. -/
noncomputable def pSpinGibbsWeight {N : ℕ} {Ω : Type*} (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) (ω : Ω) (σ : Fin N → Bool) : ℝ :=
  Real.exp (pSpinHamiltonian β g σ ω + h * ∑ i : Fin N, isingSpin (σ i)) / pSpinPartition β g h ω

lemma pSpinGibbsWeight_def {N : ℕ} {Ω : Type*} (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ)
    (h : ℝ) (ω : Ω) (σ : Fin N → Bool) :
    pSpinGibbsWeight β g h ω σ =
      Real.exp (pSpinHamiltonian β g σ ω + h * ∑ i : Fin N, isingSpin (σ i)) /
        pSpinPartition β g h ω := rfl

theorem pSpinGibbsWeight_nonneg {N : ℕ} {Ω : Type*} (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) (ω : Ω) (σ : Fin N → Bool) :
    0 ≤ pSpinGibbsWeight β g h ω σ :=
  div_nonneg (Real.exp_pos _).le (pSpinPartition_pos β g h ω).le

@[simp] lemma sum_pSpinGibbsWeight {N : ℕ} {Ω : Type*} (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) (ω : Ω) :
    ∑ σ : Fin N → Bool, pSpinGibbsWeight β g h ω σ = 1 := by
  simp only [pSpinGibbsWeight_def, ← Finset.sum_div]
  exact div_self (pSpinPartition_ne_zero β g h ω)

/-- Random Boltzmann–Gibbs probability mass function $G_N$ on `Fin N → Bool`. -/
noncomputable def pSpinGibbsPMF {N : ℕ} {Ω : Type*} (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ)
    (h : ℝ) (ω : Ω) : PMF (Fin N → Bool) :=
  PMF.ofFintype (fun σ ↦ ENNReal.ofReal (pSpinGibbsWeight β g h ω σ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ ↦ pSpinGibbsWeight_nonneg β g h ω σ,
      sum_pSpinGibbsWeight, ENNReal.ofReal_one])

@[simp, grind =] lemma pSpinGibbsPMF_apply {N : ℕ} {Ω : Type*} (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) (ω : Ω) (σ : Fin N → Bool) :
    pSpinGibbsPMF β g h ω σ = ENNReal.ofReal (pSpinGibbsWeight β g h ω σ) := by simp [pSpinGibbsPMF]

/-- Random finite-volume Boltzmann–Gibbs probability measure $G_N$ on `Fin N → Bool`. -/
noncomputable def pSpinGibbsMeasure {N : ℕ} {Ω : Type*} (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) (ω : Ω) : Measure (Fin N → Bool) :=
  (pSpinGibbsPMF β g h ω).toMeasure

lemma pSpinGibbsMeasure_def {N : ℕ} {Ω : Type*} (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ)
    (h : ℝ) (ω : Ω) : pSpinGibbsMeasure β g h ω = (pSpinGibbsPMF β g h ω).toMeasure := rfl

/-- `pSpinGibbsMeasure` is a probability measure on `Fin N → Bool`. -/
instance instIsProbabilityMeasurePSpinGibbsMeasure {N : ℕ} {Ω : Type*} (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) (ω : Ω) :
    IsProbabilityMeasure (pSpinGibbsMeasure β g h ω) := PMF.toMeasure.isProbabilityMeasure _

@[simp] lemma pSpinGibbsMeasure_singleton {N : ℕ} {Ω : Type*} (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) (ω : Ω) (σ : Fin N → Bool) :
    pSpinGibbsMeasure β g h ω {σ} = ENNReal.ofReal (pSpinGibbsWeight β g h ω σ) := by
  simp [pSpinGibbsMeasure_def]

@[simp] lemma pSpinGibbsMeasure_real_singleton {N : ℕ} {Ω : Type*} (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) (ω : Ω) (σ : Fin N → Bool) :
    (pSpinGibbsMeasure β g h ω).real {σ} = pSpinGibbsWeight β g h ω σ := by
  simp [Measure.real, ENNReal.toReal_ofReal (pSpinGibbsWeight_nonneg β g h ω σ)]

/-- Infinite-replica product Boltzmann–Gibbs measure $G_N^{\otimes \infty}$ on
`ℕ → Fin N → Bool`. -/
noncomputable def pSpinReplicaMeasure {N : ℕ} {Ω : Type*} (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) (ω : Ω) : Measure (ℕ → Fin N → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ pSpinGibbsMeasure β g h ω

lemma pSpinReplicaMeasure_def {N : ℕ} {Ω : Type*} (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ)
    (h : ℝ) (ω : Ω) :
    pSpinReplicaMeasure β g h ω = Measure.infinitePi fun _ : ℕ ↦ pSpinGibbsMeasure β g h ω := rfl

/-- `pSpinReplicaMeasure` is a probability measure on `ℕ → Fin N → Bool`. -/
instance instIsProbabilityMeasurePSpinReplicaMeasure {N : ℕ} {Ω : Type*} (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) (ω : Ω) :
    IsProbabilityMeasure (pSpinReplicaMeasure β g h ω) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

@[simp] lemma pSpinReplicaMeasure_map_eval {N : ℕ} {Ω : Type*} (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) (ω : Ω) (ℓ : ℕ) :
    (pSpinReplicaMeasure β g h ω).map (fun σ ↦ σ ℓ) = pSpinGibbsMeasure β g h ω :=
  Measure.infinitePi_map_eval (fun _ : ℕ ↦ pSpinGibbsMeasure β g h ω) ℓ

/-- Annealed two-replica overlap expectation
$\mathbb{E}[\langle \varphi(R(\sigma^0, \sigma^1)) \rangle_{G_N^{\otimes \infty}}]$. -/
noncomputable def annealedTwoReplicaExpectation {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∫ ω, (∫ σs, φ (pSpinOverlap (σs 0) (σs 1)) ∂pSpinReplicaMeasure β g h ω) ∂P

lemma annealedTwoReplicaExpectation_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) (φ : ℝ → ℝ) :
    annealedTwoReplicaExpectation P β g h φ =
      ∫ ω, (∫ σs, φ (pSpinOverlap (σs 0) (σs 1)) ∂pSpinReplicaMeasure β g h ω) ∂P := rfl

@[simp, grind =] lemma annealedTwoReplicaExpectation_zero {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) :
    annealedTwoReplicaExpectation P β g h 0 = 0 := by simp [annealedTwoReplicaExpectation_def]

/-- Map sending an infinite replica sequence `σs : ℕ → Fin N → Bool` to its Gram overlap array in
`OverlapArray = ℕ × ℕ → [-1, 1]`. -/
noncomputable def pSpinOverlapArray {N : ℕ} (σs : ℕ → Fin N → Bool) : OverlapArray :=
  fun p ↦ ⟨pSpinOverlap (σs p.1) (σs p.2), pSpinOverlap_mem_Icc (σs p.1) (σs p.2)⟩

lemma pSpinOverlapArray_def {N : ℕ} (σs : ℕ → Fin N → Bool) :
    pSpinOverlapArray σs =
      fun p ↦ ⟨pSpinOverlap (σs p.1) (σs p.2), pSpinOverlap_mem_Icc (σs p.1) (σs p.2)⟩ := rfl

@[simp, grind =] lemma pSpinOverlapArray_coe_apply {N : ℕ} (σs : ℕ → Fin N → Bool) (p : ℕ × ℕ) :
    (pSpinOverlapArray σs p : ℝ) = pSpinOverlap (σs p.1) (σs p.2) := rfl

@[fun_prop] lemma measurable_pSpinOverlapArray {N : ℕ} :
    Measurable (pSpinOverlapArray (N := N)) := by
  refine measurable_pi_iff.mpr fun p ↦ ?_
  have hpair : Measurable fun σs : ℕ → Fin N → Bool ↦ (σs p.1, σs p.2) :=
    (measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2)
  exact Measurable.subtype_mk
    ((measurable_of_finite fun q : (Fin N → Bool) × (Fin N → Bool) ↦ pSpinOverlap q.1 q.2).comp
      hpair)

/-- Rescaled Euclidean embedding $\sigma \mapsto N^{-1/2} (\sigma_i)_{i=1}^N$ into the closed unit
ball of `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def pSpinUnitVec {N : ℕ} (σ : Fin N → Bool) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 :=
  ⟨WithLp.toLp 2 fun i ↦ (Real.sqrt N)⁻¹ * isingSpin (σ i), by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_isingSpin, mul_one, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), Real.sqrt_one]⟩

private lemma inner_pSpinUnitVec {N : ℕ} (σ₁ σ₂ : Fin N → Bool) :
    ⟪(pSpinUnitVec σ₁ : EuclideanSpace ℝ (Fin N)),
      (pSpinUnitVec σ₂ : EuclideanSpace ℝ (Fin N))⟫ = pSpinOverlap σ₁ σ₂ := by
  rw [PiLp.inner_apply, pSpinOverlap_def, siteOverlap_def, Finset.card_univ, Fintype.card_fin]
  simp only [pSpinUnitVec, RCLike.inner_apply, conj_trivial, Function.comp_apply]
  have hsq : (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ = (N : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)]
  have hterm : ∀ i : Fin N, ((Real.sqrt N)⁻¹ * isingSpin (σ₂ i)) *
      ((Real.sqrt N)⁻¹ * isingSpin (σ₁ i)) =
      (N : ℝ)⁻¹ * (isingSpin (σ₁ i) * isingSpin (σ₂ i)) := fun i ↦ by
    rw [← hsq]; ring
  simp_rw [hterm, ← Finset.mul_sum]

private lemma norm_pSpinUnitVec {N : ℕ} (hN : 1 ≤ N) (σ : Fin N → Bool) :
    ‖(pSpinUnitVec σ : EuclideanSpace ℝ (Fin N))‖ = 1 := by
  have h1 : ‖(pSpinUnitVec σ : EuclideanSpace ℝ (Fin N))‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_pSpinUnitVec, pSpinOverlap_self hN]
  nlinarith [norm_nonneg (pSpinUnitVec σ : EuclideanSpace ℝ (Fin N))]

private lemma hilbertOverlapMap_pSpinUnitVec {N : ℕ} (σs : ℕ → Fin N → Bool) :
    hilbertOverlapMap (fun ℓ ↦ pSpinUnitVec (σs ℓ)) = pSpinOverlapArray σs := by
  ext p
  rw [hilbertOverlapMap_coe_apply, pSpinOverlapArray_coe_apply]
  exact inner_pSpinUnitVec (σs p.1) (σs p.2)

private lemma map_pSpinReplicaMeasure_eq_hilbertOverlap {N : ℕ} {Ω : Type*} (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) (ω : Ω)
    {ν : Measure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)}
    (hν : ν = (pSpinGibbsMeasure β g h ω).map pSpinUnitVec) :
    (pSpinReplicaMeasure β g h ω).map pSpinOverlapArray =
      (Measure.infinitePi fun _ : ℕ ↦ ν).map hilbertOverlapMap := by
  let Q : ProbabilityMeasure (Fin N → Bool) := ⟨pSpinGibbsMeasure β g h ω, inferInstance⟩
  have hQ := TauCeti.MeasureTheory.map_infinitePi_comp_injective (Q := Q) (k := (id : ℕ → ℕ))
    Function.injective_id (measurable_of_finite pSpinUnitVec)
  have hmap : (Q.map pSpinUnitVec : Measure _) = (pSpinGibbsMeasure β g h ω).map pSpinUnitVec :=
    ProbabilityMeasure.toMeasure_map Q
  have hinf : (Measure.infinitePi fun _ : ℕ ↦ ν) =
      (pSpinReplicaMeasure β g h ω).map (fun σs ℓ ↦ pSpinUnitVec (σs ℓ)) := by
    rw [hν, pSpinReplicaMeasure_def]
    simpa only [hmap, Q, ProbabilityMeasure.coe_mk, id_eq] using hQ.symm
  have hm : Measurable fun (σs : ℕ → Fin N → Bool) (ℓ : ℕ) ↦ pSpinUnitVec (σs ℓ) :=
    measurable_pi_iff.mpr fun ℓ ↦ (measurable_of_finite pSpinUnitVec).comp (measurable_pi_apply ℓ)
  rw [hinf, Measure.map_map measurable_hilbertOverlapMap hm]
  congr 1; funext σs; exact (hilbertOverlapMap_pSpinUnitVec σs).symm

/-- Annealed overlap measure $\mathbb{E}[(R)_* G_N^{\otimes\infty}]$ on `OverlapArray`. -/
noncomputable def pSpinOverlapMeasure {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) : Measure OverlapArray :=
  P.bind fun ω ↦ (pSpinReplicaMeasure β g h ω).map pSpinOverlapArray

lemma pSpinOverlapMeasure_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) :
    pSpinOverlapMeasure P β g h =
      P.bind fun ω ↦ (pSpinReplicaMeasure β g h ω).map pSpinOverlapArray := rfl

private lemma exists_gibbsOverlapLaw_eq_pSpinOverlapMeasure {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) (h : ℝ) :
    ∃ (G : Ω → ProbabilityMeasure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1))
      (hG : Measurable G),
      pSpinOverlapMeasure P β g h = (gibbsOverlapLaw P G hG : Measure OverlapArray) ∧
      (∀ᵐ ω ∂P, ((G ω).toMeasure) = (pSpinGibbsMeasure β g h ω).map pSpinUnitVec) := by
  let H' : (Fin N → Bool) → Ω → ℝ := fun σ ↦
    (hasLaw_pSpinHamiltonian hβ hdis σ).aemeasurable.mk (pSpinHamiltonian β g σ)
  have hH'_meas : ∀ σ, Measurable (H' σ) := fun σ ↦
    (hasLaw_pSpinHamiltonian hβ hdis σ).aemeasurable.measurable_mk
  have hH'_ae : ∀ᵐ ω ∂P, ∀ σ, H' σ ω = pSpinHamiltonian β g σ ω :=
    ae_all_iff.mpr fun σ ↦ (hasLaw_pSpinHamiltonian hβ hdis σ).aemeasurable.ae_eq_mk.symm
  let Z' : Ω → ℝ := fun ω ↦ ∑ σ : Fin N → Bool, Real.exp (H' σ ω + h * ∑ i, isingSpin (σ i))
  have hZ'_pos : ∀ ω, 0 < Z' ω :=
    fun ω ↦ Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  let w' : Ω → (Fin N → Bool) → ℝ := fun ω σ ↦
    Real.exp (H' σ ω + h * ∑ i, isingSpin (σ i)) / Z' ω
  have hw'_nn : ∀ ω σ, 0 ≤ w' ω σ := fun ω σ ↦ div_nonneg (Real.exp_pos _).le (hZ'_pos ω).le
  have hw'_sum : ∀ ω, ∑ σ : Fin N → Bool, w' ω σ = 1 := fun ω ↦ by
    simp only [w', ← Finset.sum_div]; exact div_self (hZ'_pos ω).ne'
  have hw'_meas : ∀ σ, Measurable fun ω ↦ w' ω σ := fun σ ↦
    (Real.measurable_exp.comp ((hH'_meas σ).add measurable_const)).div
      (Finset.measurable_sum Finset.univ fun τ _ ↦
        Real.measurable_exp.comp ((hH'_meas τ).add measurable_const))
  let G0 : Ω → Measure (Fin N → Bool) := fun ω ↦
    (PMF.ofFintype (fun σ ↦ ENNReal.ofReal (w' ω σ)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ ↦ hw'_nn ω σ, hw'_sum ω,
        ENNReal.ofReal_one])).toMeasure
  have hG0_prob : ∀ ω, IsProbabilityMeasure (G0 ω) := fun _ ↦ PMF.toMeasure.isProbabilityMeasure _
  let G : Ω → ProbabilityMeasure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) := fun ω ↦
    ⟨(G0 ω).map pSpinUnitVec, ⟨by
      have := hG0_prob ω
      rw [Measure.map_apply (measurable_of_finite pSpinUnitVec) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩⟩
  have hG_meas : Measurable G := by
    classical
    refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_)
    have heval : (fun ω ↦ ((G0 ω).map pSpinUnitVec) s) =
        fun ω ↦ ∑ σ : Fin N → Bool, if pSpinUnitVec σ ∈ s then ENNReal.ofReal (w' ω σ) else 0 := by
      ext ω
      simp only [Measure.map_apply (measurable_of_finite pSpinUnitVec) hs, G0,
        PMF.toMeasure_apply_fintype, PMF.ofFintype_apply, Set.indicator, Set.mem_preimage]
    rw [heval]
    exact Finset.measurable_sum Finset.univ fun σ _ ↦ by
      by_cases hmem : pSpinUnitVec σ ∈ s
      · simp only [hmem, ↓reduceIte]; exact ENNReal.measurable_ofReal.comp (hw'_meas σ)
      · simp only [hmem, ↓reduceIte]; exact measurable_const
  have hGae : ∀ᵐ ω ∂P, (G ω).toMeasure = (pSpinGibbsMeasure β g h ω).map pSpinUnitVec := by
    filter_upwards [hH'_ae] with ω hω
    have hw_eq : ∀ σ, w' ω σ = pSpinGibbsWeight β g h ω σ := fun σ ↦ by
      simp only [w', Z', pSpinGibbsWeight_def, pSpinPartition_def, hω]
    simp only [G, G0, pSpinGibbsMeasure_def, pSpinGibbsPMF, hw_eq, ProbabilityMeasure.coe_mk]
  refine ⟨G, hG_meas, ?_, hGae⟩
  have haeEq : ∀ᵐ ω ∂P, (pSpinReplicaMeasure β g h ω).map pSpinOverlapArray =
      (Measure.infinitePi fun _ : ℕ ↦ (G ω).toMeasure).map hilbertOverlapMap := by
    filter_upwards [hGae] with ω hω
    exact map_pSpinReplicaMeasure_eq_hilbertOverlap β g h ω hω
  have hK : Measurable fun ω ↦ Measure.infinitePi fun _ : ℕ ↦ (G ω).toMeasure :=
    TauCeti.MeasureTheory.measurable_infinitePi_const.comp hG_meas
  have hbindMap : (gibbsOverlapLaw P G hG_meas : Measure OverlapArray) =
      P.bind fun ω ↦ (Measure.infinitePi fun _ : ℕ ↦ (G ω).toMeasure).map hilbertOverlapMap := by
    rw [gibbsOverlapLaw_toMeasure, gibbsReplicaInfiniteLaw_def,
      Measure.map_bind hK.aemeasurable measurable_hilbertOverlapMap.aemeasurable]
  rw [pSpinOverlapMeasure_def, hbindMap]
  exact Measure.bind_congr_right haeEq

/-- Under admissible weights and standard Gaussian disorder, `pSpinOverlapMeasure` is a
probability measure on `OverlapArray`. -/
theorem isProbabilityMeasure_pSpinOverlapMeasure {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) (h : ℝ) :
    IsProbabilityMeasure (pSpinOverlapMeasure P β g h) := by
  have := hdis.1
  obtain ⟨G, hG, heq, _⟩ := exists_gibbsOverlapLaw_eq_pSpinOverlapMeasure hβ hdis h
  rw [heq]; infer_instance

/-- Finite-volume annealed overlap law in `ProbabilityMeasure OverlapArray`, equal to
`pSpinOverlapMeasure P β g h` whenever it is a probability measure (in particular for all
admissible weights and standard Gaussian disorder). -/
noncomputable def pSpinOverlapLaw {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ) (h : ℝ) : ProbabilityMeasure OverlapArray :=
  @dite _ (IsProbabilityMeasure (pSpinOverlapMeasure P β g h)) (Classical.propDecidable _)
    (fun hprob ↦ ⟨pSpinOverlapMeasure P β g h, hprob⟩)
    (fun _ ↦ ⟨Measure.dirac (pSpinOverlapArray (fun _ (_ : Fin N) ↦ true)),
      Measure.dirac.isProbabilityMeasure⟩)

/-- Underlying Borel measure of `pSpinOverlapLaw` under admissible weights and standard Gaussian
disorder. -/
theorem pSpinOverlapLaw_toMeasure {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) (h : ℝ) :
    (pSpinOverlapLaw P β g h : Measure OverlapArray) = pSpinOverlapMeasure P β g h := by
  have hprob := isProbabilityMeasure_pSpinOverlapMeasure hβ hdis h
  simp [pSpinOverlapLaw, hprob]

/-- Every finite-volume mixed $p$-spin overlap law is an exchangeable replica overlap law
(`IsReplicaOverlapLaw`). -/
theorem isReplicaOverlapLaw_pSpinOverlapLaw {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) (h : ℝ) :
    IsReplicaOverlapLaw (pSpinOverlapLaw P β g h) := by
  have := hdis.1
  obtain ⟨G, hG, heq, _⟩ := exists_gibbsOverlapLaw_eq_pSpinOverlapMeasure hβ hdis h
  have hlaw : pSpinOverlapLaw P β g h = gibbsOverlapLaw P G hG :=
    ProbabilityMeasure.toMeasure_injective ((pSpinOverlapLaw_toMeasure hβ hdis h).trans heq)
  rw [hlaw]; exact isReplicaOverlapLaw_gibbsOverlapLaw P G hG

/-- For $N \ge 1$, the finite-volume mixed $p$-spin overlap law is supported on
`unitPsdOverlapCone`. -/
theorem pSpinOverlapLaw_unitPsdOverlapCone_eq_one {N : ℕ} (hN : 1 ≤ N) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) (h : ℝ) :
    (pSpinOverlapLaw P β g h : Measure OverlapArray) unitPsdOverlapCone = 1 := by
  have := hdis.1
  obtain ⟨G, hG, heq, hGae⟩ := exists_gibbsOverlapLaw_eq_pSpinOverlapMeasure hβ hdis h
  rw [pSpinOverlapLaw_toMeasure hβ hdis h, heq]
  refine gibbsOverlapLaw_unitPsdOverlapCone_eq_one P G hG ?_
  filter_upwards [hGae] with ω hω
  let S : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    {u | ‖(u : EuclideanSpace ℝ (Fin N))‖ = 1}
  have hcl : IsClosed S :=
    isClosed_eq (continuous_norm.comp continuous_subtypeVal) continuous_const
  have hpre : pSpinUnitVec ⁻¹' S = Set.univ := Set.eq_univ_of_forall fun σ ↦ norm_pSpinUnitVec hN σ
  change (G ω).toMeasure S = 1
  rw [hω, Measure.map_apply (measurable_of_finite pSpinUnitVec) hcl.measurableSet, hpre,
    measure_univ]

/-- Bridge between `annealedTwoReplicaExpectation` and integration against `pSpinOverlapLaw` for
bounded continuous observables $\varphi : \mathbb{R} \to \mathbb{R}$. -/
theorem annealedTwoReplicaExpectation_eq_integral_pSpinOverlapLaw {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) (h : ℝ)
    (φ : BoundedContinuousFunction ℝ ℝ) :
    annealedTwoReplicaExpectation P β g h φ =
      ∫ Q, φ (overlapCoord 0 1 Q) ∂(pSpinOverlapLaw P β g h : Measure OverlapArray) := by
  have := hdis.1
  obtain ⟨G, hG, _, hGae⟩ := exists_gibbsOverlapLaw_eq_pSpinOverlapMeasure hβ hdis h
  have hmK : AEMeasurable (fun ω ↦ (pSpinReplicaMeasure β g h ω).map pSpinOverlapArray) P := by
    have hm' : Measurable (fun ω ↦
        (Measure.infinitePi fun _ : ℕ ↦ (G ω).toMeasure).map hilbertOverlapMap) :=
      (Measure.measurable_map _ measurable_hilbertOverlapMap).comp
        (TauCeti.MeasureTheory.measurable_infinitePi_const.comp hG)
    refine hm'.aemeasurable.congr ?_
    filter_upwards [hGae] with ω hω
    exact (map_pSpinReplicaMeasure_eq_hilbertOverlap β g h ω hω).symm
  have hfMeas : Measurable (fun Q : OverlapArray ↦ φ (overlapCoord 0 1 Q)) :=
    φ.continuous.measurable.comp (measurable_overlapCoord 0 1)
  have hintBind : Integrable (fun Q ↦ φ (overlapCoord 0 1 Q)) (pSpinOverlapMeasure P β g h) := by
    have := isProbabilityMeasure_pSpinOverlapMeasure hβ hdis h
    exact Integrable.of_bound hfMeas.aestronglyMeasurable ‖φ‖
      (Eventually.of_forall fun Q ↦ φ.norm_coe_le_norm _)
  rw [pSpinOverlapLaw_toMeasure hβ hdis h, pSpinOverlapMeasure_def,
    Measure.integral_bind hmK hintBind]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [integral_map measurable_pSpinOverlapArray.aemeasurable hfMeas.aestronglyMeasurable]
  simp only [overlapCoord_apply, pSpinOverlapArray_coe_apply]

end GibbsAndOverlapLaw

/-! ### Ground-State Energy, $1$-Lipschitz Free Energy, Annealed and Fractional-Moment Bounds -/

section GroundStateAndFreeEnergyBounds

/-- Normalized random ground-state energy
$M_N(\beta)(\omega) = \frac{1}{N} \max_{\sigma \in \{-1, 1\}^N} H_N(\sigma)(\omega)$. -/
noncomputable def pSpinRandomGroundStateEnergy {N : ℕ} {Ω : Type*} (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (ω : Ω) : ℝ :=
  (1 / (N : ℝ)) * sSup ((fun σ : Fin N → Bool ↦ pSpinHamiltonian β g σ ω) '' Set.univ)

lemma pSpinRandomGroundStateEnergy_def {N : ℕ} {Ω : Type*} (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (ω : Ω) :
    pSpinRandomGroundStateEnergy β g ω =
      (1 / (N : ℝ)) * sSup ((fun σ : Fin N → Bool ↦ pSpinHamiltonian β g σ ω) '' Set.univ) := rfl

/-- Normalized quenched ground-state energy
$\mathbb{E}[M_N(\beta)] = \frac{1}{N} \mathbb{E}[\max_\sigma H_N(\sigma)]$. -/
noncomputable def pSpinGroundStateEnergy {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∫ ω, sSup ((fun σ : Fin N → Bool ↦ pSpinHamiltonian β g σ ω) '' Set.univ) ∂P

lemma pSpinGroundStateEnergy_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ) :
    pSpinGroundStateEnergy P β g =
      (1 / (N : ℝ)) *
        ∫ ω, sSup ((fun σ : Fin N → Bool ↦ pSpinHamiltonian β g σ ω) '' Set.univ) ∂P := rfl

@[simp] theorem integral_pSpinRandomGroundStateEnergy {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (β : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ) :
    ∫ ω, pSpinRandomGroundStateEnergy β g ω ∂P = pSpinGroundStateEnergy P β g :=
  integral_const_mul _ _

private lemma integrable_log_pSpinPartition {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) (h : ℝ) :
    Integrable (fun ω ↦ Real.log (pSpinPartition β g h ω)) P := by
  have := hdis.1
  have haeZ : AEMeasurable (pSpinPartition β g h) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun σ _ ↦
      Real.measurable_exp.comp_aemeasurable
        ((hasLaw_pSpinHamiltonian hβ hdis σ).aemeasurable.add_const _)
  have hdom : Integrable (fun ω ↦ (N : ℝ) * Real.log 2 + |h| * (N : ℝ) +
      ∑ τ : Fin N → Bool, |pSpinHamiltonian β g τ ω|) P :=
    (integrable_const _).add <| integrable_finsetSum Finset.univ fun τ _ ↦
      ((hasLaw_gaussianReal_memLp_two (hasLaw_pSpinHamiltonian hβ hdis τ)).integrable
        one_le_two).norm
  refine hdom.mono' (Real.measurable_log.comp_aemeasurable haeZ).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hmag : ∀ σ : Fin N → Bool, |h * ∑ i : Fin N, isingSpin (σ i)| ≤ |h| * (N : ℝ) := fun σ ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_isingSpin])) (abs_nonneg _)
  have hHle : ∀ σ : Fin N → Bool,
      |pSpinHamiltonian β g σ ω| ≤ ∑ τ : Fin N → Bool, |pSpinHamiltonian β g τ ω| := fun σ ↦
    Finset.single_le_sum (f := fun τ ↦ |pSpinHamiltonian β g τ ω|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ σ)
  refine ⟨?_, ?_⟩
  · let σ₀ : Fin N → Bool := fun _ ↦ true
    have hlow : pSpinHamiltonian β g σ₀ ω + h * ∑ i : Fin N, isingSpin (σ₀ i) ≤
        Real.log (pSpinPartition β g h ω) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
        (Finset.single_le_sum (f := fun σ ↦ Real.exp (pSpinHamiltonian β g σ ω +
          h * ∑ i : Fin N, isingSpin (σ i))) (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ σ₀)))
    have hlog2 : 0 ≤ (N : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg one_le_two)
    linarith [neg_abs_le (pSpinHamiltonian β g σ₀ ω),
      neg_abs_le (h * ∑ i : Fin N, isingSpin (σ₀ i)), hmag σ₀, hHle σ₀]
  · have hupZ : pSpinPartition β g h ω ≤
        (2 : ℝ) ^ N * Real.exp (|h| * (N : ℝ) + ∑ τ, |pSpinHamiltonian β g τ ω|) := by
      refine (Finset.sum_le_sum (g := fun _ ↦
        Real.exp (|h| * (N : ℝ) + ∑ τ, |pSpinHamiltonian β g τ ω|)) fun σ _ ↦
        Real.exp_le_exp.mpr ?_).trans_eq ?_
      · linarith [le_abs_self (pSpinHamiltonian β g σ ω),
          le_abs_self (h * ∑ i : Fin N, isingSpin (σ i)), hmag σ, hHle σ]
      · simp [Finset.card_univ, Fintype.card_pi, Fintype.card_bool]
    have hup := (Real.log_le_log (pSpinPartition_pos β g h ω) hupZ).trans_eq
      ((Real.log_mul (by positivity) (Real.exp_pos _).ne').trans
        (by rw [Real.log_pow, Real.log_exp]))
    linarith

private lemma integrable_pSpinRandomGroundStateEnergy {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) :
    Integrable (pSpinRandomGroundStateEnergy β g) P := by
  classical
  have := hdis.1
  have hintH : ∀ σ : Fin N → Bool, Integrable (pSpinHamiltonian β g σ) P := fun σ ↦
    (hasLaw_gaussianReal_memLp_two (hasLaw_pSpinHamiltonian hβ hdis σ)).integrable one_le_two
  have hsup : ∀ (s : Finset (Fin N → Bool)) (hs : s.Nonempty),
      Integrable (fun ω ↦ s.sup' hs fun σ ↦ pSpinHamiltonian β g σ ω) P := fun s hs ↦ by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simpa using hintH a
    | cons a t hat hne ih =>
      have heq : (fun ω ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat)
          (fun σ ↦ pSpinHamiltonian β g σ ω)) =
          fun ω ↦ pSpinHamiltonian β g a ω ⊔ t.sup' hne (fun σ ↦ pSpinHamiltonian β g σ ω) := by
        ext ω; exact Finset.sup'_cons hne _
      rw [heq]; exact (hintH a).sup ih
  have hsupEq : (fun ω ↦ sSup ((fun σ ↦ pSpinHamiltonian β g σ ω) '' univ)) =
      fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun σ ↦ pSpinHamiltonian β g σ ω) := by
    ext ω; rw [← Finset.coe_univ, ← Finset.sup'_eq_csSup_image (H := Finset.univ_nonempty)]
  exact (hsupEq ▸ hsup Finset.univ Finset.univ_nonempty).const_mul (1 / (N : ℝ))

/-- Quenched ground-state energy lower bound
$\frac{1}{\gamma} F_N(\gamma \beta, 0) - \frac{\log 2}{\gamma} \le \mathbb{E}[M_N(\beta)]$
for $N \ge 1$ and $\gamma > 0$. -/
theorem pSpinFreeEnergy_sub_le_pSpinGroundStateEnergy {N : ℕ} (hN : 1 ≤ N) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {γ : ℝ}
    (hγ : 0 < γ) {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) :
    (1 / γ) * pSpinFreeEnergy P (fun p ↦ γ * β p) g 0 - Real.log 2 / γ ≤
      pSpinGroundStateEnergy P β g := by
  have := hdis.1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hintZ := integrable_log_pSpinPartition (hβ.const_mul γ) hdis 0
  have hintM : Integrable (fun ω ↦ γ * (N : ℝ) * pSpinRandomGroundStateEnergy β g ω) P :=
    (integrable_pSpinRandomGroundStateEnergy hβ hdis).const_mul (γ * N)
  have hintRhs : Integrable
      (fun ω ↦ (N : ℝ) * Real.log 2 + γ * (N : ℝ) * pSpinRandomGroundStateEnergy β g ω) P :=
    (integrable_const _).add hintM
  have hpw : ∀ ω, Real.log (pSpinPartition (fun p ↦ γ * β p) g 0 ω) ≤
      (N : ℝ) * Real.log 2 + γ * (N : ℝ) * pSpinRandomGroundStateEnergy β g ω := fun ω ↦ by
    set S := Finset.univ.sup' Finset.univ_nonempty (fun σ ↦ pSpinHamiltonian β g σ ω)
    have hhi : pSpinPartition (fun p ↦ γ * β p) g 0 ω ≤ (2 : ℝ) ^ N * Real.exp (γ * S) := by
      simp only [pSpinPartition_def, zero_mul, add_zero, pSpinHamiltonian_const_mul]
      exact (Finset.sum_le_sum (g := fun _ ↦ Real.exp (γ * S)) fun σ _ ↦ Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left
          (Finset.le_sup' (f := fun σ ↦ pSpinHamiltonian β g σ ω) (Finset.mem_univ σ))
          hγ.le)).trans_eq (by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
              Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat])
    have hsup : (N : ℝ) * pSpinRandomGroundStateEnergy β g ω = S := by
      rw [pSpinRandomGroundStateEnergy_def, ← Finset.coe_univ,
        ← Finset.sup'_eq_csSup_image (H := Finset.univ_nonempty)]
      dsimp only [S]; field_simp [hNpos.ne']
    rw [mul_assoc, hsup]
    have hlog := Real.log_le_log (pSpinPartition_pos (fun p ↦ γ * β p) g 0 ω) hhi
    rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hlog
  have hhi := integral_mono hintZ hintRhs hpw
  have hlogEq : ∫ ω, Real.log (pSpinPartition (fun p ↦ γ * β p) g 0 ω) ∂P =
      (N : ℝ) * pSpinFreeEnergy P (fun p ↦ γ * β p) g 0 := by
    rw [pSpinFreeEnergy_def]; field_simp [hNpos.ne']
  rw [hlogEq, integral_add (integrable_const _) hintM, integral_const_mul (γ * (N : ℝ)),
    integral_pSpinRandomGroundStateEnergy, integral_const, probReal_univ, one_smul] at hhi
  have hd := (div_le_div_iff_of_pos_right (mul_pos hγ hNpos)).mpr hhi
  linarith [show ((N : ℝ) * pSpinFreeEnergy P (fun p ↦ γ * β p) g 0) / (γ * N) =
      (1 / γ) * pSpinFreeEnergy P (fun p ↦ γ * β p) g 0 by field_simp [hNpos.ne', hγ.ne'],
    show ((N : ℝ) * Real.log 2 + γ * (N : ℝ) * pSpinGroundStateEnergy P β g) / (γ * N) =
      Real.log 2 / γ + pSpinGroundStateEnergy P β g by field_simp [hNpos.ne', hγ.ne']]

/-- Quenched ground-state energy upper bound
$\mathbb{E}[M_N(\beta)] \le \frac{1}{\gamma} F_N(\gamma \beta, 0)$ for $N \ge 1, \gamma > 0$. -/
theorem pSpinGroundStateEnergy_le_inv_mul_pSpinFreeEnergy {N : ℕ} (hN : 1 ≤ N) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {γ : ℝ}
    (hγ : 0 < γ) {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) :
    pSpinGroundStateEnergy P β g ≤ (1 / γ) * pSpinFreeEnergy P (fun p ↦ γ * β p) g 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hintZ := integrable_log_pSpinPartition (hβ.const_mul γ) hdis 0
  have hpw : ∀ ω, γ * (N : ℝ) * pSpinRandomGroundStateEnergy β g ω ≤
      Real.log (pSpinPartition (fun p ↦ γ * β p) g 0 ω) := fun ω ↦ by
    obtain ⟨σ₀, _, hσ₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun σ : Fin N → Bool ↦ pSpinHamiltonian β g σ ω)
    have hsup : (N : ℝ) * pSpinRandomGroundStateEnergy β g ω = pSpinHamiltonian β g σ₀ ω := by
      rw [pSpinRandomGroundStateEnergy_def, ← Finset.coe_univ,
        ← Finset.sup'_eq_csSup_image (H := Finset.univ_nonempty), hσ₀]
      field_simp [hNpos.ne']
    rw [mul_assoc, hsup, ← Real.log_exp (γ * pSpinHamiltonian β g σ₀ ω)]
    refine Real.log_le_log (Real.exp_pos _) ?_
    simp only [pSpinPartition_def, zero_mul, add_zero, pSpinHamiltonian_const_mul]
    exact Finset.single_le_sum (f := fun σ ↦ Real.exp (γ * pSpinHamiltonian β g σ ω))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ σ₀)
  have hlo := integral_mono ((integrable_pSpinRandomGroundStateEnergy hβ hdis).const_mul (γ * N))
    hintZ hpw
  have hlogEq : ∫ ω, Real.log (pSpinPartition (fun p ↦ γ * β p) g 0 ω) ∂P =
      (N : ℝ) * pSpinFreeEnergy P (fun p ↦ γ * β p) g 0 := by
    rw [pSpinFreeEnergy_def]; field_simp [hNpos.ne']
  rw [hlogEq, integral_const_mul, integral_pSpinRandomGroundStateEnergy] at hlo
  have hd := (div_le_div_iff_of_pos_right (mul_pos hγ hNpos)).mpr hlo
  linarith [show (γ * (N : ℝ) * pSpinGroundStateEnergy P β g) / (γ * N) =
      pSpinGroundStateEnergy P β g by field_simp [hNpos.ne', hγ.ne'],
    show ((N : ℝ) * pSpinFreeEnergy P (fun p ↦ γ * β p) g 0) / (γ * N) =
      (1 / γ) * pSpinFreeEnergy P (fun p ↦ γ * β p) g 0 by field_simp [hNpos.ne', hγ.ne']]

/-- Nonnegativity $0 \le \mathbb{E}[M_N(\beta)]$ of the quenched ground-state energy for every
$N \in \mathbb{N}$ under admissible weights and standard Gaussian disorder. -/
theorem zero_le_pSpinGroundStateEnergy {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) : 0 ≤ pSpinGroundStateEnergy P β g := by
  have := hdis.1
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [pSpinGroundStateEnergy_def]
  · let σ₀ : Fin N → Bool := fun _ ↦ true
    have hlaw := hasLaw_pSpinHamiltonian hβ hdis σ₀
    have hmean : ∫ ω, pSpinHamiltonian β g σ₀ ω ∂P = 0 := by
      simpa using hlaw.integral_comp continuous_id.aestronglyMeasurable
    have hle : ∀ ω, (1 / (N : ℝ)) * pSpinHamiltonian β g σ₀ ω ≤
        pSpinRandomGroundStateEnergy β g ω := fun ω ↦ by
      rw [pSpinRandomGroundStateEnergy_def, ← Finset.coe_univ,
        ← Finset.sup'_eq_csSup_image (H := Finset.univ_nonempty)]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (f := fun σ ↦ pSpinHamiltonian β g σ ω) (Finset.mem_univ σ₀))
        (by positivity)
    have hmono := integral_mono
      (((hasLaw_gaussianReal_memLp_two hlaw).integrable one_le_two).const_mul (1 / (N : ℝ)))
      (integrable_pSpinRandomGroundStateEnergy hβ hdis) hle
    rwa [integral_const_mul, hmean, mul_zero, integral_pSpinRandomGroundStateEnergy] at hmono

/-- Pointwise $1$-Lipschitz continuity of $h \mapsto \frac{1}{N} \log Z_N(\beta, h)(\omega)$. -/
theorem lipschitzWith_pSpinRandomFreeEnergy {N : ℕ} {Ω : Type*} (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (ω : Ω) :
    LipschitzWith 1 (fun h ↦ pSpinRandomFreeEnergy β g h ω) := by
  rw [lipschitzWith_iff_dist_le_mul]
  have hbound : ∀ h₁ h₂ : ℝ,
      pSpinRandomFreeEnergy β g h₁ ω - pSpinRandomFreeEnergy β g h₂ ω ≤ |h₁ - h₂| :=
    fun h₁ h₂ ↦ by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · have hZ : pSpinPartition β g h₁ ω ≤
            pSpinPartition β g h₂ ω * Real.exp (|h₁ - h₂| * (N : ℝ)) := by
          simp_rw [pSpinPartition_def, Finset.sum_mul]
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hm : (h₁ - h₂) * ∑ i : Fin N, isingSpin (σ i) ≤ |h₁ - h₂| * (N : ℝ) :=
            (le_abs_self _).trans <| by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left
                ((Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_isingSpin])) (abs_nonneg _)
          linarith
        have hlog := (Real.log_le_log (pSpinPartition_pos β g h₁ ω) hZ).trans_eq
          ((Real.log_mul (pSpinPartition_pos β g h₂ ω).ne' (Real.exp_pos _).ne').trans
            (by rw [Real.log_exp]))
        rw [pSpinRandomFreeEnergy_def, pSpinRandomFreeEnergy_def, ← mul_sub, one_div,
          inv_mul_le_iff₀ (Nat.cast_pos.mpr hN)]
        linarith
  intro h₁ h₂
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  exact ⟨by linarith [hbound h₂ h₁, abs_sub_comm h₁ h₂], hbound h₁ h₂⟩

/-- $1$-Lipschitz continuity of the quenched free energy $h \mapsto F_N(\beta, h)$. -/
theorem lipschitzWith_pSpinFreeEnergy {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) :
    LipschitzWith 1 (fun h ↦ pSpinFreeEnergy P β g h) := by
  have := hdis.1
  rw [lipschitzWith_iff_dist_le_mul]; intro h₁ h₂
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, ← integral_pSpinRandomFreeEnergy]
  have hi₁ : Integrable (pSpinRandomFreeEnergy β g h₁) P :=
    (integrable_log_pSpinPartition hβ hdis h₁).const_mul _
  have hi₂ : Integrable (pSpinRandomFreeEnergy β g h₂) P :=
    (integrable_log_pSpinPartition hβ hdis h₂).const_mul _
  rw [← integral_sub hi₁ hi₂, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ ω, ‖pSpinRandomFreeEnergy β g h₁ ω - pSpinRandomFreeEnergy β g h₂ ω‖ ≤ |h₁ - h₂| :=
    fun ω ↦ by
      simpa [Real.dist_eq] using
        (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_pSpinRandomFreeEnergy β g ω)) h₁ h₂
  exact (integral_mono (hi₁.sub hi₂).norm (integrable_const _) hpt).trans_eq (by simp)

/-- Integrability of the mixed $p$-spin partition function $Z_N(\beta, h)$. -/
theorem integrable_pSpinPartition {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) (h : ℝ) :
    Integrable (pSpinPartition β g h) P := by
  refine integrable_finsetSum Finset.univ fun σ _ ↦ ?_
  have heq : (fun ω ↦ Real.exp (pSpinHamiltonian β g σ ω + h * ∑ i, isingSpin (σ i))) =
      fun ω ↦ Real.exp (h * ∑ i, isingSpin (σ i)) * Real.exp (1 * pSpinHamiltonian β g σ ω) := by
    ext ω; rw [Real.exp_add, one_mul, mul_comm]
  rw [heq]; exact (integrable_exp_mul_pSpinHamiltonian hβ hdis 1 σ).const_mul _

/-- Annealed partition-function expectation
$\mathbb{E}[Z_N(\beta, h)] = (2\cosh h)^N \exp(\frac{1}{2} N \xi(1))$. -/
theorem integral_pSpinPartition {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) (h : ℝ) :
    ∫ ω, pSpinPartition β g h ω ∂P =
      (2 * Real.cosh h) ^ N * Real.exp ((1 / 2) * ((N : ℝ) * pSpinCovSeries β 1)) := by
  have heq (ω : Ω) (σ : Fin N → Bool) :
      Real.exp (pSpinHamiltonian β g σ ω + h * ∑ i, isingSpin (σ i)) =
        Real.exp (h * ∑ i, isingSpin (σ i)) * Real.exp (1 * pSpinHamiltonian β g σ ω) := by
    rw [Real.exp_add, one_mul, mul_comm]
  simp_rw [pSpinPartition_def, heq]
  rw [integral_finsetSum Finset.univ fun σ _ ↦
    (integrable_exp_mul_pSpinHamiltonian hβ hdis 1 σ).const_mul _]
  have hval (σ : Fin N → Bool) :
      ∫ ω, Real.exp (h * ∑ i, isingSpin (σ i)) * Real.exp (1 * pSpinHamiltonian β g σ ω) ∂P =
        Real.exp (h * ∑ i, isingSpin (σ i)) *
          Real.exp ((1 / 2) * ((N : ℝ) * pSpinCovSeries β 1)) := by
    rw [integral_const_mul, integral_exp_mul_pSpinHamiltonian hβ hdis 1 σ]; congr 2; ring
  simp_rw [hval, ← Finset.sum_mul, sum_exp_isingSpin_field]

/-- Annealed free-energy upper bound
$F_N(\beta, h) \le \log(2\cosh h) + \frac{1}{2}\xi(1)$ for $N \ge 1$. -/
theorem pSpinFreeEnergy_le_annealed {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) (hN : 1 ≤ N) (h : ℝ) :
    pSpinFreeEnergy P β g h ≤ Real.log (2 * Real.cosh h) + (1 / 2) * pSpinCovSeries β 1 := by
  have := hdis.1
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hintZ := integrable_pSpinPartition hβ hdis h
  have hMZ := integral_pSpinPartition hβ hdis h
  set M : ℝ := ∫ ω, pSpinPartition β g h ω ∂P
  have hMpos : 0 < M := hMZ.symm ▸ by positivity
  have hpt : ∀ ω, Real.log (pSpinPartition β g h ω) ≤
      Real.log M + (pSpinPartition β g h ω / M - 1) := fun ω ↦ by
    have hZpos := pSpinPartition_pos β g h ω
    linarith [Real.log_div hZpos.ne' hMpos.ne', Real.log_le_sub_one_of_pos (div_pos hZpos hMpos)]
  have hintSub : Integrable (fun ω ↦ pSpinPartition β g h ω / M - 1) P :=
    (hintZ.div_const M).sub (integrable_const 1)
  have hintRhs : Integrable (fun ω ↦ Real.log M + (pSpinPartition β g h ω / M - 1)) P :=
    (integrable_const (Real.log M)).add hintSub
  have hle := integral_mono (integrable_log_pSpinPartition hβ hdis h) hintRhs hpt
  rw [integral_add (integrable_const _) hintSub,
    integral_sub (hintZ.div_const M) (integrable_const 1), integral_div, integral_const,
    integral_const, probReal_univ, one_smul, one_smul] at hle
  have hlogLe : ∫ ω, Real.log (pSpinPartition β g h ω) ∂P ≤ Real.log M := by
    linarith [hle, div_self hMpos.ne']
  have hlogM : (1 / (N : ℝ)) * Real.log M =
      Real.log (2 * Real.cosh h) + (1 / 2) * pSpinCovSeries β 1 := by
    rw [hMZ, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
    field_simp [hN0]
  rw [← hlogM, pSpinFreeEnergy_def]
  exact mul_le_mul_of_nonneg_left hlogLe (by positivity)

/-- Annealed Parisi upper bound
$F_N(\beta, h) \le \mathcal{P}_{\beta, h}(\delta_0)$ for $N \ge 1$. -/
theorem pSpinFreeEnergy_le_parisiFunctional_diracZero {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g)
    (hN : 1 ≤ N) (h : ℝ) : pSpinFreeEnergy P β g h ≤ parisiFunctional β h parisiDiracZero :=
  (pSpinFreeEnergy_le_annealed hβ hdis hN h).trans_eq (parisiFunctional_diracZero hβ h).symm

/-- Concrete Kolmogorov realization for geometric weights $\beta_p = 4^{-p}$ verifying
$1$-Lipschitz free energy, exact overlap covariance, and the annealed $\delta_0$ Parisi bound. -/
theorem exists_quarterPowPSpinModel_annealed_bound {N : ℕ} (hN : 1 ≤ N) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (β : ℕ → ℝ)
      (g : PSpinCouplingIndex N → Ω → ℝ),
      IsAdmissiblePSpinWeights β ∧ IsStandardGaussianDisorder P g ∧
        LipschitzWith 1 (fun h ↦ pSpinFreeEnergy P β g h) ∧
        (∀ σ₁ σ₂ : Fin N → Bool,
          ∫ ω, pSpinHamiltonian β g σ₁ ω * pSpinHamiltonian β g σ₂ ω ∂P =
            (N : ℝ) * pSpinCovSeries β (pSpinOverlap σ₁ σ₂)) ∧
        pSpinFreeEnergy P β g 0 ≤ Real.log 2 + 1 / 2 * pSpinCovSeries β 1 ∧
        parisiFunctional β 0 parisiDiracZero = Real.log 2 + 1 / 2 * pSpinCovSeries β 1 := by
  have hβ := isAdmissiblePSpinWeights_quarter_pow
  have hg := isStandardGaussianDisorder_infinitePi N
  exact ⟨PSpinCouplingIndex N → ℝ, inferInstance,
    Measure.infinitePi fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1,
    fun p ↦ (1 / 4 : ℝ) ^ p, fun idx ω ↦ ω idx, hβ, hg,
    lipschitzWith_pSpinFreeEnergy hβ hg, integral_pSpinHamiltonian_mul hβ hg,
    by simpa using pSpinFreeEnergy_le_annealed hβ hg hN 0,
    parisiFunctional_zero_diracZero hβ⟩

/-- Concrete mixed $p$-spin model witness satisfying $F_N(\beta, 0) \le
\mathcal{P}_{\beta, 0}(\delta_0)$ at every system size $N \ge 1$. -/
theorem exists_quarterPowPSpinModel_le_parisiDiracZero {N : ℕ} (hN : 1 ≤ N) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (β : ℕ → ℝ)
      (g : PSpinCouplingIndex N → Ω → ℝ),
      IsAdmissiblePSpinWeights β ∧ IsStandardGaussianDisorder P g ∧
        pSpinFreeEnergy P β g 0 ≤ parisiFunctional β 0 parisiDiracZero := by
  obtain ⟨Ω, mΩ, P, β, g, hβ, hg, _, _, hle, hdirac⟩ :=
    exists_quarterPowPSpinModel_annealed_bound hN
  exact ⟨Ω, mΩ, P, β, g, hβ, hg, hdirac.symm ▸ hle⟩

private lemma rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : (∑ i ∈ s, f i) ^ t ≤ ∑ i ∈ s, f i ^ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow ht0.ne']
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine (?_ : (f a + ∑ i ∈ s, f i) ^ t ≤ f a ^ t + (∑ i ∈ s, f i) ^ t).trans
      (add_le_add_right (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) _)
    rcases (add_nonneg ha0 hs0).eq_or_lt with hsum | hpos
    · simp [show f a = 0 by linarith, show ∑ i ∈ s, f i = 0 by linarith, Real.zero_rpow ht0.ne']
    · have hle {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x ≤ x ^ t := by
        rcases hx0.eq_or_lt with rfl | hxp
        · simp [Real.zero_rpow ht0.ne']
        · simpa using Real.rpow_le_rpow_of_exponent_ge hxp hx1 ht1
      have h1 : 1 ≤ (f a / (f a + ∑ i ∈ s, f i)) ^ t +
          ((∑ i ∈ s, f i) / (f a + ∑ i ∈ s, f i)) ^ t := by
        linarith [hle (div_nonneg ha0 hpos.le) (div_le_one_of_le₀ (by linarith) hpos.le),
          hle (div_nonneg hs0 hpos.le) (div_le_one_of_le₀ (by linarith) hpos.le),
          show f a / (f a + ∑ i ∈ s, f i) + (∑ i ∈ s, f i) / (f a + ∑ i ∈ s, f i) = 1 by
            rw [← add_div, div_self hpos.ne']]
      simpa [one_mul, add_mul, ← Real.mul_rpow (div_nonneg ha0 hpos.le) hpos.le,
        ← Real.mul_rpow (div_nonneg hs0 hpos.le) hpos.le, div_mul_cancel₀ _ hpos.ne'] using
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hpos.le t)

/-- Fractional-moment free-energy upper bound
$F_N(\beta, 0) \le \frac{\log 2}{t} + \frac{t}{2}\xi(1)$ for $N \ge 1$ and $t \in (0, 1]$. -/
theorem pSpinFreeEnergy_zero_le_fractionalMoment {N : ℕ} (hN : 1 ≤ N) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    pSpinFreeEnergy P β g 0 ≤ Real.log 2 / t + t / 2 * pSpinCovSeries β 1 := by
  have := hdis.1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let M : ℝ := (2 : ℝ) ^ N * Real.exp (t ^ 2 / 2 * ((N : ℝ) * pSpinCovSeries β 1))
  have hMpos : 0 < M := by positivity
  have hexpH := integrable_exp_mul_pSpinHamiltonian hβ hdis t
  have hpw : ∀ ω, t * Real.log (pSpinPartition β g 0 ω) - Real.log M ≤
      (∑ σ : Fin N → Bool, Real.exp (t * pSpinHamiltonian β g σ ω)) / M - 1 := fun ω ↦ by
    have hZpos := pSpinPartition_pos β g 0 ω
    have hZt : pSpinPartition β g 0 ω ^ t ≤
        ∑ σ : Fin N → Bool, Real.exp (t * pSpinHamiltonian β g σ ω) := by
      simp only [pSpinPartition_def, zero_mul, add_zero]
      exact (rpow_sum_le_sum_rpow Finset.univ (fun _ _ ↦ (Real.exp_pos _).le) ht0 ht1).trans_eq
        (Finset.sum_congr rfl fun σ _ ↦ by rw [← Real.exp_mul, mul_comm])
    rw [show t * Real.log (pSpinPartition β g 0 ω) - Real.log M =
      Real.log (pSpinPartition β g 0 ω ^ t / M) by
      rw [Real.log_div (Real.rpow_pos_of_pos hZpos t).ne' hMpos.ne', Real.log_rpow hZpos, mul_comm]]
    exact (Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos hZpos t) hMpos)).trans
      (sub_le_sub_right ((div_le_div_iff_of_pos_right hMpos).mpr hZt) 1)
  have hle := integral_mono
    (((integrable_log_pSpinPartition hβ hdis 0).const_mul t).sub (integrable_const _))
    (((integrable_finsetSum Finset.univ fun σ _ ↦ hexpH σ).div_const M).sub (integrable_const 1))
    hpw
  simp only [Pi.sub_apply] at hle
  rw [integral_sub ((integrable_log_pSpinPartition hβ hdis 0).const_mul t) (integrable_const _),
    integral_const_mul,
    integral_sub ((integrable_finsetSum Finset.univ fun σ _ ↦ hexpH σ).div_const M)
      (integrable_const 1), integral_div, integral_finsetSum Finset.univ fun σ _ ↦ hexpH σ] at hle
  have hsum : (∑ σ : Fin N → Bool, ∫ ω, Real.exp (t * pSpinHamiltonian β g σ ω) ∂P) = M := by
    simp_rw [integral_exp_mul_pSpinHamiltonian hβ hdis t]
    simp [M, Finset.card_univ, Fintype.card_pi, Fintype.card_bool]
  rw [hsum, div_self hMpos.ne'] at hle
  simp only [integral_const, probReal_univ, one_smul, sub_self] at hle
  have hlogM : Real.log M =
      (N : ℝ) * Real.log 2 + t ^ 2 / 2 * ((N : ℝ) * pSpinCovSeries β 1) := by
    dsimp only [M]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
  rw [show ∫ ω, Real.log (pSpinPartition β g 0 ω) ∂P = (N : ℝ) * pSpinFreeEnergy P β g 0 by
    rw [pSpinFreeEnergy_def]; field_simp [hNpos.ne'], hlogM] at hle
  have hd := (div_le_div_iff_of_pos_right (mul_pos ht0 hNpos)).mpr (show
    t * ((N : ℝ) * pSpinFreeEnergy P β g 0) ≤
      (N : ℝ) * Real.log 2 + t ^ 2 / 2 * ((N : ℝ) * pSpinCovSeries β 1) by linarith)
  linarith [show t * ((N : ℝ) * pSpinFreeEnergy P β g 0) / (t * N) = pSpinFreeEnergy P β g 0 by
    field_simp [ht0.ne', hNpos.ne'],
    show ((N : ℝ) * Real.log 2 + t ^ 2 / 2 * ((N : ℝ) * pSpinCovSeries β 1)) / (t * N) =
      Real.log 2 / t + t / 2 * pSpinCovSeries β 1 by field_simp [ht0.ne', hNpos.ne']]

/-- Optimized low-temperature free-energy bound $F_N(\beta, 0) \le \sqrt{2 \xi(1) \log 2}$
whenever $2 \log 2 < \xi(1)$ and $N \ge 1$. -/
theorem pSpinFreeEnergy_zero_le_sqrt {N : ℕ} (hN : 1 ≤ N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (hlow : 2 * Real.log 2 < pSpinCovSeries β 1)
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) :
    pSpinFreeEnergy P β g 0 ≤ Real.sqrt (2 * pSpinCovSeries β 1 * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hξ : 0 < pSpinCovSeries β 1 := lt_trans (by positivity) hlow
  let t := Real.sqrt (2 * Real.log 2 / pSpinCovSeries β 1)
  have ht0 : 0 < t := Real.sqrt_pos.mpr (div_pos (by positivity) hξ)
  refine (pSpinFreeEnergy_zero_le_fractionalMoment hN hβ hdis ht0
    (Real.sqrt_le_one.mpr ((div_le_one hξ).mpr hlow.le))).trans_eq ?_
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.log 2 / t + t / 2 * pSpinCovSeries β 1)]; congr 1
  have hcalc : (Real.log 2 / t + t / 2 * pSpinCovSeries β 1) ^ 2 =
      (Real.log 2) ^ 2 / t ^ 2 + Real.log 2 * pSpinCovSeries β 1 +
        t ^ 2 / 4 * (pSpinCovSeries β 1) ^ 2 := by field_simp [ht0.ne']; ring
  rw [hcalc, Real.sq_sqrt (div_nonneg (by positivity) hξ.le)]; field_simp [hξ.ne']; ring

end GroundStateAndFreeEnergyBounds

end ProbabilityTheory
