/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Interchange Process, Permutation Laplacians, and Variational Spectral Gaps

Unitary permutation representations, symmetrized permutation Laplacians, uniform-reversible Markov
generators, variational spectral gaps, pair-rate random walk and interchange generators, and
simple-graph Laplacian bridges on finite vertex sets.

## Main declarations

* `constOne`, `setIndicatorEuclidean`, `realToComplexEuclidean`, `permVertexRep`, `permLeftRegRep`,
  `permEvalLift`, `spectrum_sum_permVertexRep_subset`.
* `permVertexLap`, `permLeftRegLap`, `permWeightedVertexLap`, `permWeightedLeftRegLap`,
  `IsMarkovGenerator`, `IsReversibleMarkovGenerator`.
* `markovSpectralGap`, `abs_markovSpectralGap_sub_le`, `exists_unit_eigenvector_markovSpectralGap`,
  `markovSpectralGap_eq_sInf_real`, `markovSpectralGap_permWeightedLeftRegLap_le`.
* `sym2Swap`, `sym2DiffNormSq`, `rwGenerator`, `ipGenerator`, `rwSpectralGap`, `ipSpectralGap`,
  `transpositionRate`, `reducedPairRate`, `permWeightedVertexLap_eq_rwGenerator_reducedPairRate`,
  `ipSpectralGap_le_rwSpectralGap`, `continuous_rwSpectralGap`.
* `SimpleGraph.edgeRate`, `SimpleGraph.rwGenerator`, `SimpleGraph.ipGenerator`,
  `SimpleGraph.rwSpectralGap`, `SimpleGraph.ipSpectralGap`,
  `SimpleGraph.re_inner_neg_rwGenerator_eq_sum_sym2`,
  `SimpleGraph.re_inner_neg_rwGenerator_real_eq_lapMatrix`,
  `SimpleGraph.rwSpectralGap_eq_algebraicConnectivity`,
  `SimpleGraph.rwSpectralGap_pos_iff_connected`.
-/

@[expose] public section
noncomputable section
open scoped ComplexOrder Matrix
namespace ProbabilityTheory

/-! ### Vector embeddings and permutation representations -/

section Vectors
variable {Ω : Type*}

/-- Constant-one vector $\mathbf{1}_\Omega \in \ell^2(\Omega, \mathbb{C})$. -/
def constOne (Ω : Type*) : EuclideanSpace ℂ Ω := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))

@[simp, grind =] theorem constOne_apply (Ω : Type*) (x : Ω) : constOne Ω x = 1 := rfl

theorem constOne_ne_zero [Nonempty Ω] : constOne Ω ≠ 0 := fun h ↦
  let ⟨x⟩ := ‹Nonempty Ω›; by simpa using congr_arg (fun f : EuclideanSpace ℂ Ω ↦ f x) h

/-- Euclidean indicator vector $\mathbf{1}_E \in \ell^2(\Omega, \mathbb{C})$ of $E$. -/
def setIndicatorEuclidean (E : Set Ω) : EuclideanSpace ℂ Ω := WithLp.toLp 2 (E.indicator 1)

@[simp, grind =] theorem setIndicatorEuclidean_apply (E : Set Ω) (x : Ω) :
    setIndicatorEuclidean E x = E.indicator 1 x := rfl

@[simp] theorem setIndicatorEuclidean_univ (Ω : Type*) :
    setIndicatorEuclidean (Set.univ : Set Ω) = constOne Ω := by ext x; simp

theorem setIndicatorEuclidean_singleton [DecidableEq Ω] (y : Ω) :
    setIndicatorEuclidean ({y} : Set Ω) = EuclideanSpace.single y (1 : ℂ) := by
  ext x; by_cases h : x = y <;> simp [h, EuclideanSpace.single]

/-- Real-to-complex embedding $\ell^2(\Omega, \mathbb{R}) \to \ell^2(\Omega, \mathbb{C})$. -/
def realToComplexEuclidean (u : Ω → ℝ) : EuclideanSpace ℂ Ω := WithLp.toLp 2 (fun x ↦ (u x : ℂ))

@[simp, grind =] theorem realToComplexEuclidean_apply (u : Ω → ℝ) (x : Ω) :
    realToComplexEuclidean u x = (u x : ℂ) := rfl

section FintypeVectors
variable [Fintype Ω]
theorem inner_constOne_eq_sum (f : EuclideanSpace ℂ Ω) :
    inner ℂ (constOne Ω) f = ∑ x : Ω, f x := by simp [PiLp.inner_apply]

theorem norm_constOne_sq : ‖constOne Ω‖ ^ 2 = (Fintype.card Ω : ℝ) := by
  simp [EuclideanSpace.norm_sq_eq]

private lemma inner_singleton (y : Ω) (f : EuclideanSpace ℂ Ω) :
    inner ℂ (setIndicatorEuclidean ({y} : Set Ω)) f = f y := by
  classical simp [PiLp.inner_apply, Set.indicator_apply]

theorem norm_realToComplexEuclidean_sq (u : Ω → ℝ) :
    ‖realToComplexEuclidean u‖ ^ 2 = ∑ x : Ω, u x ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Complex.norm_real]

theorem inner_constOne_realToComplexEuclidean (u : Ω → ℝ) :
    inner ℂ (constOne Ω) (realToComplexEuclidean u) = ((∑ x : Ω, u x : ℝ) : ℂ) := by
  simp [inner_constOne_eq_sum]
end FintypeVectors
end Vectors

section PermRep
variable {V : Type*}

/-- Vertex permutation representation $(U_V(\pi) f)(x) = f(\pi^{-1} x)$. -/
def permVertexRep (π : Equiv.Perm V) : Module.End ℂ (EuclideanSpace ℂ V) :=
  ⟨⟨fun f ↦ WithLp.toLp 2 (fun x ↦ f (π⁻¹ x)), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem permVertexRep_apply (π : Equiv.Perm V) (f : EuclideanSpace ℂ V) (x : V) :
    permVertexRep π f x = f (π⁻¹ x) := rfl

@[simp] theorem permVertexRep_one : permVertexRep (1 : Equiv.Perm V) = 1 := by ext f x; rfl

theorem permVertexRep_mul (π τ : Equiv.Perm V) :
    permVertexRep (π * τ) = permVertexRep π * permVertexRep τ := by ext f x; rfl

@[simp] theorem permVertexRep_constOne (π : Equiv.Perm V) :
    permVertexRep π (constOne V) = constOne V := by ext x; simp

/-- Left-regular permutation representation $(V_V(\pi) h)(\sigma) = h(\pi^{-1}\sigma)$. -/
def permLeftRegRep (π : Equiv.Perm V) : Module.End ℂ (EuclideanSpace ℂ (Equiv.Perm V)) :=
  ⟨⟨fun h ↦ WithLp.toLp 2 (fun σ ↦ h (π⁻¹ * σ)), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem permLeftRegRep_apply (π : Equiv.Perm V)
    (h : EuclideanSpace ℂ (Equiv.Perm V)) (σ : Equiv.Perm V) :
    permLeftRegRep π h σ = h (π⁻¹ * σ) := rfl

@[simp] theorem permLeftRegRep_one : permLeftRegRep (1 : Equiv.Perm V) = 1 := by ext h σ; simp

theorem permLeftRegRep_mul (π τ : Equiv.Perm V) :
    permLeftRegRep (π * τ) = permLeftRegRep π * permLeftRegRep τ := by ext h σ; simp [mul_assoc]

@[simp] theorem permLeftRegRep_constOne (π : Equiv.Perm V) :
    permLeftRegRep π (constOne (Equiv.Perm V)) = constOne (Equiv.Perm V) := by ext σ; simp

/-- Coordinate evaluation lift $(T_{V, i} f)(\sigma) = f(\sigma(i))$. -/
def permEvalLift (i : V) : EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ (Equiv.Perm V) :=
  ⟨⟨fun f ↦ WithLp.toLp 2 (fun σ ↦ f (σ i)), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem permEvalLift_apply (i : V) (f : EuclideanSpace ℂ V) (σ : Equiv.Perm V) :
    permEvalLift i f σ = f (σ i) := rfl

@[simp] theorem permEvalLift_constOne (i : V) :
    permEvalLift i (constOne V) = constOne (Equiv.Perm V) := by ext σ; simp

theorem permLeftRegRep_comp_permEvalLift (π : Equiv.Perm V) (i : V) :
    (permLeftRegRep π).comp (permEvalLift i) = (permEvalLift i).comp (permVertexRep π) := by
  ext f σ; simp [Equiv.Perm.mul_apply]

theorem permEvalLift_injective (i : V) : Function.Injective (permEvalLift i) := by
  classical
  intro f g h; ext j
  simpa using congr_arg (fun k : EuclideanSpace ℂ (Equiv.Perm V) ↦ k (Equiv.swap i j)) h

theorem inner_permVertexRep_eq [Fintype V] (π : Equiv.Perm V) (f g : EuclideanSpace ℂ V) :
    inner ℂ (permVertexRep π f) (permVertexRep π g) = inner ℂ f g := by
  simpa [PiLp.inner_apply] using Equiv.sum_comp π⁻¹ (fun x ↦ inner ℂ (f x) (g x))

theorem adjoint_permVertexRep [Fintype V] (π : Equiv.Perm V) :
    LinearMap.adjoint (permVertexRep π) = permVertexRep π⁻¹ :=
  LinearMap.ext fun _ ↦ ext_inner_left ℂ fun f ↦ by
    rw [LinearMap.adjoint_inner_right, ← inner_permVertexRep_eq π⁻¹,
      show permVertexRep π⁻¹ (permVertexRep π f) = f by ext x; simp [Equiv.Perm.inv_def]]

section FintypeDecPermRep
variable [Fintype V] [DecidableEq V]

theorem inner_permLeftRegRep_eq (π : Equiv.Perm V) (f g : EuclideanSpace ℂ (Equiv.Perm V)) :
    inner ℂ (permLeftRegRep π f) (permLeftRegRep π g) = inner ℂ f g := by
  simpa [PiLp.inner_apply] using Equiv.sum_comp (Equiv.mulLeft π⁻¹) (fun σ ↦ inner ℂ (f σ) (g σ))

theorem adjoint_permLeftRegRep (π : Equiv.Perm V) :
    LinearMap.adjoint (permLeftRegRep π) = permLeftRegRep π⁻¹ :=
  LinearMap.ext fun _ ↦ ext_inner_left ℂ fun f ↦ by
    rw [LinearMap.adjoint_inner_right, ← inner_permLeftRegRep_eq π⁻¹,
      show permLeftRegRep π⁻¹ (permLeftRegRep π f) = f by ext σ; simp]

theorem permVertexRep_comp_adjoint_permEvalLift (π : Equiv.Perm V) (i : V) :
    (permVertexRep π).comp (LinearMap.adjoint (permEvalLift i)) =
      (LinearMap.adjoint (permEvalLift i)).comp (permLeftRegRep π) := by
  have h := congr_arg LinearMap.adjoint (permLeftRegRep_comp_permEvalLift π⁻¹ i)
  rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp, adjoint_permLeftRegRep,
    adjoint_permVertexRep, inv_inv] at h; exact h.symm

theorem adjoint_permEvalLift_apply_eq_inner (i j : V) (h : EuclideanSpace ℂ (Equiv.Perm V)) :
    LinearMap.adjoint (permEvalLift i) h j =
      inner ℂ (permEvalLift i (setIndicatorEuclidean ({j} : Set V))) h := by
  rw [← inner_singleton j, LinearMap.adjoint_inner_right]

theorem adjoint_permEvalLift_apply (i j : V) (h : EuclideanSpace ℂ (Equiv.Perm V)) :
    LinearMap.adjoint (permEvalLift i) h j =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm V ↦ σ i = j), h σ := by
  rw [adjoint_permEvalLift_apply_eq_inner, PiLp.inner_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun σ _ ↦ by by_cases hσ : σ i = j <;> simp [hσ]

private lemma card_perm_eval_eq (i j : V) :
    (Finset.univ.filter (fun σ : Equiv.Perm V ↦ σ i = j)).card =
      (Fintype.card V - 1).factorial := by
  have h1 : (Finset.univ.filter (fun σ : Equiv.Perm V ↦ σ i = j)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm V ↦ σ i = i)).card :=
    Finset.card_bij (fun σ _ ↦ Equiv.swap i j * σ) (fun _ h ↦ by simp_all [Equiv.Perm.mul_apply])
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun τ h ↦ ⟨Equiv.swap i j * τ, by simp_all [Equiv.Perm.mul_apply], by simp [← mul_assoc]⟩)
  have h2 : (Finset.univ.filter (fun σ : Equiv.Perm V ↦ σ i = i)).card =
      Fintype.card (Equiv.Perm {x : V // x ≠ i}) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun (σ : Equiv.Perm V) hσ ↦ σ.subtypePerm fun x ↦ by
        have h : σ i = i := (Finset.mem_filter.mp hσ).2
        exact ⟨fun h1 h2 ↦ h1 (by rw [h2, h]), fun h1 h2 ↦ h1 (σ.injective (h2.trans h.symm))⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun σ₁ h₁ σ₂ h₂ h ↦ Equiv.ext fun x ↦ if hx : x = i then
        hx ▸ (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
        else by simpa using congr_arg Subtype.val (Equiv.congr_fun h ⟨x, hx⟩))
      (fun τ _ ↦ ⟨Equiv.Perm.ofSubtype τ, by simp [Equiv.Perm.ofSubtype_apply_of_not_mem],
        by ext ⟨x, hx⟩; simp⟩)
  rw [h1, h2, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

theorem adjoint_permEvalLift_constOne (i : V) :
    LinearMap.adjoint (permEvalLift i) (constOne (Equiv.Perm V)) =
      ((Fintype.card V - 1).factorial : ℂ) • constOne V := by
  ext j; simp [adjoint_permEvalLift_apply, card_perm_eval_eq]

theorem adjoint_permEvalLift_comp_self (i : V) :
    (LinearMap.adjoint (permEvalLift i)).comp (permEvalLift i) =
      ((Fintype.card V - 1).factorial : ℂ) • LinearMap.id := by
  ext f j; simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    PiLp.smul_apply, smul_eq_mul, adjoint_permEvalLift_apply, permEvalLift_apply]
  rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]]; simp [card_perm_eval_eq]

/-- Eigenvalue lifting from $\sum_\pi z(\pi) U_V(\pi)$ to $\sum_\pi z(\pi) V_V(\pi)$. -/
theorem hasEigenvalue_sum_permLeftRegRep_of_permVertexRep [Nonempty V] (z : Equiv.Perm V → ℂ)
    {μ : ℂ} (hμ : (∑ π : Equiv.Perm V, z π • permVertexRep π).HasEigenvalue μ) :
    (∑ π : Equiv.Perm V, z π • permLeftRegRep π).HasEigenvalue μ := by
  obtain ⟨i⟩ := ‹Nonempty V›; obtain ⟨f, hf⟩ := hμ.exists_hasEigenvector
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := permEvalLift i f) ⟨?_, fun h0 ↦
    hf.2 (permEvalLift_injective i (h0.trans (map_zero _).symm))⟩
  rw [Module.End.mem_eigenspace_iff, ← map_smul, ← hf.apply_eq_smul]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun π _ ↦ congr_arg (z π • ·)
    (LinearMap.congr_fun (permLeftRegRep_comp_permEvalLift π i) f)

/-- Spectrum inclusion $\sigma(\sum_\pi z(\pi) U_V(\pi)) \subseteq \sigma(\sum_\pi z(\pi)
V_V(\pi))$ on nonempty finite $V$. -/
theorem spectrum_sum_permVertexRep_subset [Nonempty V] (z : Equiv.Perm V → ℂ) :
    spectrum ℂ (∑ π : Equiv.Perm V, z π • permVertexRep π) ⊆
      spectrum ℂ (∑ π : Equiv.Perm V, z π • permLeftRegRep π) := fun _ hμ ↦
  Module.End.hasEigenvalue_iff_mem_spectrum.mp <|
    hasEigenvalue_sum_permLeftRegRep_of_permVertexRep z
      (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμ)
end FintypeDecPermRep
end PermRep

/-! ### Permutation Laplacians and reversible Markov generators -/

section PermLap
variable {V : Type*}

/-- Symmetrized vertex permutation Laplacian $\Delta_{V, \pi}$. -/
def permVertexLap (π : Equiv.Perm V) : Module.End ℂ (EuclideanSpace ℂ V) :=
  -1 + (1 / 2 : ℂ) • permVertexRep π + (1 / 2 : ℂ) • permVertexRep π⁻¹

@[simp, grind =] theorem permVertexLap_apply (π : Equiv.Perm V) (f : EuclideanSpace ℂ V) (x : V) :
    permVertexLap π f x = -f x + (1 / 2 : ℂ) * f (π⁻¹ x) + (1 / 2 : ℂ) * f (π x) := by
  simp [permVertexLap, Equiv.Perm.inv_def]

@[simp] theorem permVertexLap_one : permVertexLap (1 : Equiv.Perm V) = 0 := by
  ext f x; rw [permVertexLap_apply, inv_one]; simp only [Equiv.Perm.coe_one, id_eq,
    LinearMap.zero_apply, PiLp.zero_apply]; ring

@[simp] theorem permVertexLap_constOne (π : Equiv.Perm V) :
    permVertexLap π (constOne V) = 0 := by ext x; simp; ring

theorem permVertexLap_swap [DecidableEq V] (u v : V) :
    permVertexLap (Equiv.swap u v) = permVertexRep (Equiv.swap u v) - 1 := by
  ext f x; simp [Equiv.Perm.inv_def, Equiv.symm_swap]; ring

/-- Symmetrized left-regular permutation Laplacian $\widehat{\Delta}_{V, \pi}$. -/
def permLeftRegLap (π : Equiv.Perm V) : Module.End ℂ (EuclideanSpace ℂ (Equiv.Perm V)) :=
  -1 + (1 / 2 : ℂ) • permLeftRegRep π + (1 / 2 : ℂ) • permLeftRegRep π⁻¹

@[simp, grind =] theorem permLeftRegLap_apply (π : Equiv.Perm V)
    (h : EuclideanSpace ℂ (Equiv.Perm V)) (σ : Equiv.Perm V) :
    permLeftRegLap π h σ = -h σ + (1 / 2 : ℂ) * h (π⁻¹ * σ) + (1 / 2 : ℂ) * h (π * σ) := by
  simp [permLeftRegLap]

@[simp] theorem permLeftRegLap_one : permLeftRegLap (1 : Equiv.Perm V) = 0 := by ext h σ; simp; ring

@[simp] theorem permLeftRegLap_constOne (π : Equiv.Perm V) :
    permLeftRegLap π (constOne (Equiv.Perm V)) = 0 := by ext σ; simp; ring

theorem permLeftRegLap_swap [DecidableEq V] (u v : V) :
    permLeftRegLap (Equiv.swap u v) = permLeftRegRep (Equiv.swap u v) - 1 := by
  ext h σ; simp [Equiv.swap_inv]; ring

private lemma isSymmetric_sum_real_smul {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (r : ι → ℝ)
    (A : ι → Module.End ℂ (EuclideanSpace ℂ Ω)) (hA : ∀ i ∈ s, (A i).IsSymmetric) :
    (∑ i ∈ s, (r i : ℂ) • A i).IsSymmetric := fun f g ↦ by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun i hi ↦ congr_arg ((r i : ℂ) * ·) (hA i hi f g)

theorem neg_permVertexLap_eq_half_adjoint_comp [Fintype V] (π : Equiv.Perm V) :
    -permVertexLap π =
      (1 / 2 : ℂ) • (LinearMap.adjoint (1 - permVertexRep π) * (1 - permVertexRep π)) := by
  rw [map_sub, LinearMap.adjoint_one, adjoint_permVertexRep]; ext f x
  simp [mul_apply_eq_comp, Equiv.Perm.inv_def]; ring

theorem isSymmetric_permVertexLap [Fintype V] (π : Equiv.Perm V) :
    (permVertexLap π).IsSymmetric := fun f g ↦ by
  rw [← LinearMap.adjoint_inner_right, show LinearMap.adjoint (permVertexLap π) = permVertexLap π by
    simp only [permVertexLap, map_add, map_neg, LinearMap.adjoint_one, map_smulₛₗ,
      starRingEnd_apply, star_div₀, star_one, star_ofNat, adjoint_permVertexRep, inv_inv]; abel]

theorem inner_permVertexLap_im_eq_zero [Fintype V] (π : Equiv.Perm V) (f : EuclideanSpace ℂ V) :
    (inner ℂ f (permVertexLap π f)).im = 0 := by
  have h := congr_arg Complex.im
    ((inner_conj_symm (permVertexLap π f) f).trans (isSymmetric_permVertexLap π f f))
  simp only [Complex.conj_im] at h; linarith

theorem re_inner_neg_permVertexLap_eq_half_sum [Fintype V] (π : Equiv.Perm V)
    (f : EuclideanSpace ℂ V) :
    (inner ℂ f (-permVertexLap π f)).re = (1 / 2 : ℝ) * ∑ x : V, ‖f x - f (π⁻¹ x)‖ ^ 2 := by
  rw [show -permVertexLap π f = (-permVertexLap π) f from rfl,
    neg_permVertexLap_eq_half_adjoint_comp, LinearMap.smul_apply, mul_apply_eq_comp,
    inner_smul_right, LinearMap.adjoint_inner_right,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
    inner_self_eq_norm_sq_to_K]
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re,
    EuclideanSpace.norm_sq_eq]; rfl

theorem re_inner_neg_permVertexLap_nonneg [Fintype V] (π : Equiv.Perm V)
    (f : EuclideanSpace ℂ V) : 0 ≤ (inner ℂ f (-permVertexLap π f)).re := by
  rw [re_inner_neg_permVertexLap_eq_half_sum]; positivity

/-- Weighted vertex permutation Laplacian $\Delta_V(r) = \sum_\pi r(\pi) \Delta_{V, \pi}$. -/
def permWeightedVertexLap [Fintype V] (r : Equiv.Perm V → ℝ) :
    Module.End ℂ (EuclideanSpace ℂ V) := by
  classical exact ∑ π : Equiv.Perm V, (r π : ℂ) • permVertexLap π

theorem permWeightedVertexLap_eq_sum [Fintype V] [DecidableEq V] (r : Equiv.Perm V → ℝ) :
    permWeightedVertexLap r = ∑ π : Equiv.Perm V, (r π : ℂ) • permVertexLap π :=
  Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

@[simp, grind =] theorem permWeightedVertexLap_apply [Fintype V] [DecidableEq V]
    (r : Equiv.Perm V → ℝ) (f : EuclideanSpace ℂ V) (x : V) :
    permWeightedVertexLap r f x = ∑ π : Equiv.Perm V,
      (r π : ℂ) * (-f x + (1 / 2 : ℂ) * f (π⁻¹ x) + (1 / 2 : ℂ) * f (π x)) := by
  simp only [permWeightedVertexLap_eq_sum, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, permVertexLap_apply]

@[simp] theorem permWeightedVertexLap_constOne [Fintype V] (r : Equiv.Perm V → ℝ) :
    permWeightedVertexLap r (constOne V) = 0 := by classical rw [permWeightedVertexLap_eq_sum]; simp

theorem isSymmetric_permWeightedVertexLap [Fintype V] (r : Equiv.Perm V → ℝ) :
    (permWeightedVertexLap r).IsSymmetric := by
  classical rw [permWeightedVertexLap_eq_sum]
  exact isSymmetric_sum_real_smul _ r _ fun π _ ↦ isSymmetric_permVertexLap π

/-- Weighted left-regular permutation Laplacian $\widehat{\Delta}_V(r)$. -/
def permWeightedLeftRegLap [Fintype V] (r : Equiv.Perm V → ℝ) :
    Module.End ℂ (EuclideanSpace ℂ (Equiv.Perm V)) := by
  classical exact ∑ π : Equiv.Perm V, (r π : ℂ) • permLeftRegLap π

theorem permWeightedLeftRegLap_eq_sum [Fintype V] [DecidableEq V] (r : Equiv.Perm V → ℝ) :
    permWeightedLeftRegLap r = ∑ π : Equiv.Perm V, (r π : ℂ) • permLeftRegLap π :=
  Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

@[simp, grind =] theorem permWeightedLeftRegLap_apply [Fintype V] [DecidableEq V]
    (r : Equiv.Perm V → ℝ) (h : EuclideanSpace ℂ (Equiv.Perm V)) (σ : Equiv.Perm V) :
    permWeightedLeftRegLap r h σ = ∑ π : Equiv.Perm V,
      (r π : ℂ) * (-h σ + (1 / 2 : ℂ) * h (π⁻¹ * σ) + (1 / 2 : ℂ) * h (π * σ)) := by
  simp only [permWeightedLeftRegLap_eq_sum, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, permLeftRegLap_apply]

@[simp] theorem permWeightedLeftRegLap_constOne [Fintype V] (r : Equiv.Perm V → ℝ) :
    permWeightedLeftRegLap r (constOne (Equiv.Perm V)) = 0 := by
  classical rw [permWeightedLeftRegLap_eq_sum]; simp

theorem permWeightedLeftRegLap_comp_permEvalLift [Fintype V] (r : Equiv.Perm V → ℝ) (i : V) :
    (permWeightedLeftRegLap r).comp (permEvalLift i) =
      (permEvalLift i).comp (permWeightedVertexLap r) := by
  classical
  ext f σ; simp [permWeightedLeftRegLap_apply, permWeightedVertexLap_apply, Equiv.Perm.mul_apply]

section FintypeDecPermLap
variable [Fintype V] [DecidableEq V]

theorem neg_permLeftRegLap_eq_half_adjoint_comp (π : Equiv.Perm V) :
    -permLeftRegLap π =
      (1 / 2 : ℂ) • (LinearMap.adjoint (1 - permLeftRegRep π) * (1 - permLeftRegRep π)) := by
  rw [map_sub, LinearMap.adjoint_one, adjoint_permLeftRegRep]; ext h σ
  simp [mul_apply_eq_comp]; ring

theorem isSymmetric_permLeftRegLap (π : Equiv.Perm V) :
    (permLeftRegLap π).IsSymmetric := fun f g ↦ by
  rw [← LinearMap.adjoint_inner_right,
    show LinearMap.adjoint (permLeftRegLap π) = permLeftRegLap π by
      simp only [permLeftRegLap, map_add, map_neg, LinearMap.adjoint_one, map_smulₛₗ,
        starRingEnd_apply, star_div₀, star_one, star_ofNat, adjoint_permLeftRegRep, inv_inv]; abel]

theorem inner_permLeftRegLap_im_eq_zero (π : Equiv.Perm V)
    (h : EuclideanSpace ℂ (Equiv.Perm V)) : (inner ℂ h (permLeftRegLap π h)).im = 0 := by
  have hi := congr_arg Complex.im
    ((inner_conj_symm (permLeftRegLap π h) h).trans (isSymmetric_permLeftRegLap π h h))
  simp only [Complex.conj_im] at hi; linarith

theorem re_inner_neg_permLeftRegLap_eq_half_sum (π : Equiv.Perm V)
    (h : EuclideanSpace ℂ (Equiv.Perm V)) :
    (inner ℂ h (-permLeftRegLap π h)).re =
      (1 / 2 : ℝ) * ∑ σ : Equiv.Perm V, ‖h σ - h (π⁻¹ * σ)‖ ^ 2 := by
  rw [show -permLeftRegLap π h = (-permLeftRegLap π) h from rfl,
    neg_permLeftRegLap_eq_half_adjoint_comp, LinearMap.smul_apply, mul_apply_eq_comp,
    inner_smul_right, LinearMap.adjoint_inner_right,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
    inner_self_eq_norm_sq_to_K]
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re,
    EuclideanSpace.norm_sq_eq]; rfl

theorem re_inner_neg_permLeftRegLap_nonneg (π : Equiv.Perm V)
    (h : EuclideanSpace ℂ (Equiv.Perm V)) : 0 ≤ (inner ℂ h (-permLeftRegLap π h)).re := by
  rw [re_inner_neg_permLeftRegLap_eq_half_sum]; positivity

theorem isSymmetric_permWeightedLeftRegLap (r : Equiv.Perm V → ℝ) :
    (permWeightedLeftRegLap r).IsSymmetric := by
  rw [permWeightedLeftRegLap_eq_sum]
  exact isSymmetric_sum_real_smul _ r _ fun π _ ↦ isSymmetric_permLeftRegLap π

theorem permWeightedVertexLap_comp_adjoint_permEvalLift (r : Equiv.Perm V → ℝ) (i : V) :
    (permWeightedVertexLap r).comp (LinearMap.adjoint (permEvalLift i)) =
      (LinearMap.adjoint (permEvalLift i)).comp (permWeightedLeftRegLap r) := by
  have h := congr_arg LinearMap.adjoint (permWeightedLeftRegLap_comp_permEvalLift r i)
  rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp,
    (isSymmetric_permWeightedLeftRegLap r).adjoint_eq,
    (isSymmetric_permWeightedVertexLap r).adjoint_eq] at h; exact h.symm
end FintypeDecPermLap
end PermLap

section MarkovGenerator
variable {Ω : Type*}

/-- Markov generator predicate: $A \mathbf{1}_\Omega = 0$ and nonnegative real off-diagonals. -/
def IsMarkovGenerator (A : Module.End ℂ (EuclideanSpace ℂ Ω)) : Prop :=
  A (constOne Ω) = 0 ∧ ∀ x y : Ω, x ≠ y →
    (A (setIndicatorEuclidean ({y} : Set Ω)) x).im = 0 ∧
    0 ≤ (A (setIndicatorEuclidean ({y} : Set Ω)) x).re

@[simp, grind =] theorem isMarkovGenerator_iff {A : Module.End ℂ (EuclideanSpace ℂ Ω)} :
    IsMarkovGenerator A ↔ A (constOne Ω) = 0 ∧ ∀ x y : Ω, x ≠ y →
      (A (setIndicatorEuclidean ({y} : Set Ω)) x).im = 0 ∧
      0 ≤ (A (setIndicatorEuclidean ({y} : Set Ω)) x).re := Iff.rfl

theorem isMarkovGenerator_iff_single [DecidableEq Ω] {A : Module.End ℂ (EuclideanSpace ℂ Ω)} :
    IsMarkovGenerator A ↔ A (constOne Ω) = 0 ∧ ∀ x y : Ω, x ≠ y →
      (A (EuclideanSpace.single y (1 : ℂ)) x).im = 0 ∧
      0 ≤ (A (EuclideanSpace.single y (1 : ℂ)) x).re := by
  simp_rw [isMarkovGenerator_iff, setIndicatorEuclidean_singleton]

theorem isMarkovGenerator_zero : IsMarkovGenerator (0 : Module.End ℂ (EuclideanSpace ℂ Ω)) :=
  ⟨by simp, fun _ _ _ ↦ by simp⟩

theorem IsMarkovGenerator.map_constOne {A : Module.End ℂ (EuclideanSpace ℂ Ω)}
    (hA : IsMarkovGenerator A) : A (constOne Ω) = 0 := hA.1

theorem IsMarkovGenerator.add {A B : Module.End ℂ (EuclideanSpace ℂ Ω)}
    (hA : IsMarkovGenerator A) (hB : IsMarkovGenerator B) : IsMarkovGenerator (A + B) :=
  ⟨by simp [hA.1, hB.1], fun x y hxy ↦
    by simp [(hA.2 x y hxy).1, (hB.2 x y hxy).1, add_nonneg (hA.2 x y hxy).2 (hB.2 x y hxy).2]⟩

theorem IsMarkovGenerator.smul {A : Module.End ℂ (EuclideanSpace ℂ Ω)}
    (hA : IsMarkovGenerator A) {c : ℝ} (hc : 0 ≤ c) : IsMarkovGenerator ((c : ℂ) • A) :=
  ⟨by simp [hA.1], fun x y hxy ↦ by simp [(hA.2 x y hxy).1, mul_nonneg hc (hA.2 x y hxy).2]⟩

/-- A uniform-reversible Markov generator is a symmetric Markov generator. -/
def IsReversibleMarkovGenerator [Fintype Ω] (A : Module.End ℂ (EuclideanSpace ℂ Ω)) : Prop :=
  IsMarkovGenerator A ∧ A.IsSymmetric

@[simp, grind =] theorem isReversibleMarkovGenerator_iff [Fintype Ω]
    {A : Module.End ℂ (EuclideanSpace ℂ Ω)} :
    IsReversibleMarkovGenerator A ↔ IsMarkovGenerator A ∧ A.IsSymmetric := Iff.rfl

theorem isReversibleMarkovGenerator_zero [Fintype Ω] :
    IsReversibleMarkovGenerator (0 : Module.End ℂ (EuclideanSpace ℂ Ω)) :=
  ⟨isMarkovGenerator_zero, fun _ _ ↦ by simp⟩

theorem IsReversibleMarkovGenerator.isMarkovGenerator [Fintype Ω]
    {A : Module.End ℂ (EuclideanSpace ℂ Ω)} (hA : IsReversibleMarkovGenerator A) :
    IsMarkovGenerator A := hA.1

theorem IsReversibleMarkovGenerator.isSymmetric [Fintype Ω]
    {A : Module.End ℂ (EuclideanSpace ℂ Ω)} (hA : IsReversibleMarkovGenerator A) :
    A.IsSymmetric := hA.2

theorem IsReversibleMarkovGenerator.map_constOne [Fintype Ω]
    {A : Module.End ℂ (EuclideanSpace ℂ Ω)} (hA : IsReversibleMarkovGenerator A) :
    A (constOne Ω) = 0 := hA.1.1

theorem IsReversibleMarkovGenerator.add [Fintype Ω] {A B : Module.End ℂ (EuclideanSpace ℂ Ω)}
    (hA : IsReversibleMarkovGenerator A) (hB : IsReversibleMarkovGenerator B) :
    IsReversibleMarkovGenerator (A + B) :=
  ⟨hA.1.add hB.1, fun f g ↦ by simp [inner_add_left, inner_add_right, hA.2 f g, hB.2 f g]⟩

theorem IsReversibleMarkovGenerator.smul [Fintype Ω] {A : Module.End ℂ (EuclideanSpace ℂ Ω)}
    (hA : IsReversibleMarkovGenerator A) {c : ℝ} (hc : 0 ≤ c) :
    IsReversibleMarkovGenerator ((c : ℂ) • A) :=
  ⟨hA.1.smul hc, fun f g ↦ by
    simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      hA.2 f g]⟩

theorem isReversibleMarkovGenerator_permVertexLap {V : Type*} [Fintype V] (π : Equiv.Perm V) :
    IsReversibleMarkovGenerator (permVertexLap π) := by
  refine ⟨⟨permVertexLap_constOne π, fun x y hxy ↦ ?_⟩, isSymmetric_permVertexLap π⟩
  simp only [permVertexLap_apply, setIndicatorEuclidean_apply,
    Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hxy), neg_zero, zero_add]
  by_cases h1 : π.symm x = y <;> by_cases h2 : π x = y <;> simp [h1, h2]

theorem isReversibleMarkovGenerator_permLeftRegLap {V : Type*} [Fintype V] [DecidableEq V]
    (π : Equiv.Perm V) : IsReversibleMarkovGenerator (permLeftRegLap π) := by
  refine ⟨⟨permLeftRegLap_constOne π, fun σ τ hστ ↦ ?_⟩, isSymmetric_permLeftRegLap π⟩
  simp only [permLeftRegLap_apply, setIndicatorEuclidean_apply,
    Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hστ), neg_zero, zero_add]
  by_cases h1 : π⁻¹ * σ = τ <;> by_cases h2 : π * σ = τ <;> simp [h1, h2]

theorem isReversibleMarkovGenerator_permWeightedVertexLap {V : Type*} [Fintype V]
    {r : Equiv.Perm V → ℝ} (hr : ∀ π, 0 ≤ r π) :
    IsReversibleMarkovGenerator (permWeightedVertexLap r) := by
  classical
  rw [permWeightedVertexLap_eq_sum]
  exact Finset.sum_induction _ IsReversibleMarkovGenerator (fun _ _ ha hb ↦ ha.add hb)
    isReversibleMarkovGenerator_zero fun π _ ↦
      (isReversibleMarkovGenerator_permVertexLap π).smul (hr π)

theorem isReversibleMarkovGenerator_permWeightedLeftRegLap {V : Type*} [Fintype V] [DecidableEq V]
    {r : Equiv.Perm V → ℝ} (hr : ∀ π, 0 ≤ r π) :
    IsReversibleMarkovGenerator (permWeightedLeftRegLap r) := by
  rw [permWeightedLeftRegLap_eq_sum]
  exact Finset.sum_induction _ IsReversibleMarkovGenerator (fun _ _ ha hb ↦ ha.add hb)
    isReversibleMarkovGenerator_zero fun π _ ↦
      (isReversibleMarkovGenerator_permLeftRegLap π).smul (hr π)

/-- Positive witness on `Fin 2`: the swap vertex Laplacian is a nonzero reversible generator. -/
theorem exists_isReversibleMarkovGenerator_nontrivial :
    ∃ A : Module.End ℂ (EuclideanSpace ℂ (Fin 2)), A ≠ 0 ∧ IsReversibleMarkovGenerator A :=
  ⟨permVertexLap (Equiv.swap (0 : Fin 2) 1), fun h ↦ by
    simpa using congr_arg (fun T : Module.End ℂ (EuclideanSpace ℂ (Fin 2)) ↦
      T (setIndicatorEuclidean ({0} : Set (Fin 2))) 0) h,
    isReversibleMarkovGenerator_permVertexLap _⟩

/-- Negative witness on `Fin 2`: the identity operator is not a Markov generator. -/
theorem not_isMarkovGenerator_one_fin2 :
    ¬ IsMarkovGenerator (1 : Module.End ℂ (EuclideanSpace ℂ (Fin 2))) := fun h ↦
  constOne_ne_zero (Ω := Fin 2) (by simpa using h.1)

/-- Non-symmetric witness on `Fin 3`: $U_{\mathrm{Fin}\,3}(\sigma) - I$ is non-reversible. -/
theorem exists_isMarkovGenerator_not_reversible_fin3 :
    ∃ A : Module.End ℂ (EuclideanSpace ℂ (Fin 3)),
      IsMarkovGenerator A ∧ ¬ IsReversibleMarkovGenerator A := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  refine ⟨permVertexRep σ - 1, ⟨by ext x; simp, fun x y hxy ↦ ?_⟩, fun hrev ↦ ?_⟩
  · simp only [LinearMap.sub_apply, one_apply_eq_self, PiLp.sub_apply, permVertexRep_apply,
      setIndicatorEuclidean_apply, Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hxy),
      sub_zero]
    by_cases h1 : σ.symm x = y <;> simp [h1]
  · have hsym := hrev.2 (setIndicatorEuclidean ({0} : Set (Fin 3)))
      (setIndicatorEuclidean ({1} : Set (Fin 3)))
    rw [← inner_conj_symm, inner_singleton, inner_singleton] at hsym
    simp [show σ.symm (1 : Fin 3) = 0 by decide, show σ.symm (0 : Fin 3) = 2 by decide] at hsym
end MarkovGenerator

/-! ### Variational spectral gap calculus -/

section SpectralGap
variable {Ω : Type*} [Fintype Ω]

/-- Variational spectral gap $\gamma(A) = \inf\{\mathrm{Re}\,\langle f, -A f \rangle :
\|f\| = 1,\; \langle \mathbf{1}_\Omega, f \rangle = 0\}$. -/
def markovSpectralGap (A : Module.End ℂ (EuclideanSpace ℂ Ω)) : ℝ :=
  sInf ((fun f ↦ (inner ℂ f (-A f)).re) ''
    {f : EuclideanSpace ℂ Ω | ‖f‖ = 1 ∧ inner ℂ (constOne Ω) f = 0})

theorem markovSpectralGap_def (A : Module.End ℂ (EuclideanSpace ℂ Ω)) :
    markovSpectralGap A = sInf ((fun f ↦ (inner ℂ f (-A f)).re) ''
      {f : EuclideanSpace ℂ Ω | ‖f‖ = 1 ∧ inner ℂ (constOne Ω) f = 0}) := rfl

private lemma orthSphere_empty [Subsingleton Ω] :
    {f : EuclideanSpace ℂ Ω | ‖f‖ = 1 ∧ inner ℂ (constOne Ω) f = 0} = ∅ := by
  ext f; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hf ho
  have hz : f = 0 := by
    ext x; rw [inner_constOne_eq_sum] at ho
    simpa [Finset.sum_eq_single x (fun y _ hy ↦ absurd (Subsingleton.elim y x) hy)
      (fun h ↦ absurd (Finset.mem_univ x) h)] using ho
  simp [hz] at hf

private lemma orthSphere_nonempty [Nontrivial Ω] :
    {f : EuclideanSpace ℂ Ω | ‖f‖ = 1 ∧ inner ℂ (constOne Ω) f = 0}.Nonempty := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne Ω
  let g := setIndicatorEuclidean ({a} : Set Ω) - setIndicatorEuclidean ({b} : Set Ω)
  have hne : g ≠ 0 := fun h ↦ by simpa [g, hab] using congr_arg (fun f : EuclideanSpace ℂ Ω ↦ f a) h
  refine ⟨((‖g‖⁻¹ : ℝ) : ℂ) • g, by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg g)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)],
    by rw [inner_smul_right, show inner ℂ (constOne Ω) g = 0 by
      simp [g, inner_sub_right, inner_constOne_eq_sum, Set.indicator_apply], mul_zero]⟩

private lemma abs_re_inner_neg_le (A : Module.End ℂ (EuclideanSpace ℂ Ω))
    (f : EuclideanSpace ℂ Ω) :
    |(inner ℂ f (-A f)).re| ≤ ‖LinearMap.toContinuousLinearMap A‖ * ‖f‖ ^ 2 := by
  calc |(inner ℂ f (-A f)).re| ≤ ‖inner ℂ f (-A f)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖f‖ * ‖-A f‖ := norm_inner_le_norm f (-A f)
    _ ≤ ‖f‖ * (‖LinearMap.toContinuousLinearMap A‖ * ‖f‖) := by
        rw [norm_neg]; exact mul_le_mul_of_nonneg_left
          ((LinearMap.toContinuousLinearMap A).le_opNorm f) (norm_nonneg f)
    _ = ‖LinearMap.toContinuousLinearMap A‖ * ‖f‖ ^ 2 := by ring

private lemma bddBelow_rayleigh (A : Module.End ℂ (EuclideanSpace ℂ Ω)) :
    BddBelow ((fun f ↦ (inner ℂ f (-A f)).re) ''
      {f : EuclideanSpace ℂ Ω | ‖f‖ = 1 ∧ inner ℂ (constOne Ω) f = 0}) :=
  ⟨-‖LinearMap.toContinuousLinearMap A‖, fun _ ⟨f, ⟨hf, _⟩, hrfl⟩ ↦ hrfl ▸
    neg_le_of_abs_le (by simpa [hf] using abs_re_inner_neg_le A f)⟩

private lemma re_inner_scale (A : Module.End ℂ (EuclideanSpace ℂ Ω)) (c : ℝ)
    (f : EuclideanSpace ℂ Ω) :
    (inner ℂ ((c : ℂ) • f) (-A ((c : ℂ) • f))).re = c ^ 2 * (inner ℂ f (-A f)).re := by
  simp only [map_smul, ← smul_neg, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul]

theorem markovSpectralGap_of_subsingleton [Subsingleton Ω]
    (A : Module.End ℂ (EuclideanSpace ℂ Ω)) : markovSpectralGap A = 0 := by
  simp [markovSpectralGap, orthSphere_empty]

@[simp] theorem markovSpectralGap_zero :
    markovSpectralGap (0 : Module.End ℂ (EuclideanSpace ℂ Ω)) = 0 := by
  rcases subsingleton_or_nontrivial Ω with _ | _
  · exact markovSpectralGap_of_subsingleton 0
  · obtain ⟨f, hf⟩ := orthSphere_nonempty (Ω := Ω)
    refine le_antisymm ?_ (le_csInf ((orthSphere_nonempty (Ω := Ω)).image _)
      (by rintro _ ⟨_, _, rfl⟩; simp))
    rw [markovSpectralGap]; simpa using csInf_le (bddBelow_rayleigh 0) ⟨f, hf, rfl⟩

theorem markovSpectralGap_nonneg {A : Module.End ℂ (EuclideanSpace ℂ Ω)}
    (hA : ∀ f : EuclideanSpace ℂ Ω, 0 ≤ (inner ℂ f (-A f)).re) : 0 ≤ markovSpectralGap A := by
  rcases subsingleton_or_nontrivial Ω with _ | _
  · rw [markovSpectralGap_of_subsingleton]
  · exact le_csInf ((orthSphere_nonempty (Ω := Ω)).image _) (by rintro _ ⟨f, _, rfl⟩; exact hA f)

theorem markovSpectralGap_le_of_norm_eq_one (A : Module.End ℂ (EuclideanSpace ℂ Ω))
    {f : EuclideanSpace ℂ Ω} (hf : ‖f‖ = 1) (horth : inner ℂ (constOne Ω) f = 0) :
    markovSpectralGap A ≤ (inner ℂ f (-A f)).re :=
  csInf_le (bddBelow_rayleigh A) ⟨f, ⟨hf, horth⟩, rfl⟩

theorem markovSpectralGap_mul_norm_sq_le (A : Module.End ℂ (EuclideanSpace ℂ Ω))
    {f : EuclideanSpace ℂ Ω} (horth : inner ℂ (constOne Ω) f = 0) :
    markovSpectralGap A * ‖f‖ ^ 2 ≤ (inner ℂ f (-A f)).re := by
  by_cases hf : f = 0
  · simp [hf]
  · have hp : 0 < ‖f‖ := norm_pos_iff.mpr hf
    have hle := markovSpectralGap_le_of_norm_eq_one A (f := ((‖f‖⁻¹ : ℝ) : ℂ) • f) (by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
        inv_mul_cancel₀ hp.ne']) (by rw [inner_smul_right, horth, mul_zero])
    rw [re_inner_scale, inv_pow] at hle; have hsq : 0 < ‖f‖ ^ 2 := sq_pos_of_pos hp
    simpa [mul_right_comm, inv_mul_cancel₀ hsq.ne'] using mul_le_mul_of_nonneg_right hle hsq.le

theorem markovSpectralGap_mono {A₁ A₂ : Module.End ℂ (EuclideanSpace ℂ Ω)}
    (h : ∀ f : EuclideanSpace ℂ Ω, inner ℂ (constOne Ω) f = 0 →
      (inner ℂ f (-A₁ f)).re ≤ (inner ℂ f (-A₂ f)).re) :
    markovSpectralGap A₁ ≤ markovSpectralGap A₂ := by
  rcases subsingleton_or_nontrivial Ω with _ | _
  · simp [markovSpectralGap_of_subsingleton]
  · exact le_csInf ((orthSphere_nonempty (Ω := Ω)).image _) fun _ ⟨f, ⟨hf, ho⟩, hr⟩ ↦
      hr ▸ (markovSpectralGap_le_of_norm_eq_one A₁ hf ho).trans (h f ho)

/-- Operator-norm Lipschitz bound $|\gamma(A_1) - \gamma(A_2)| \le \|A_1 - A_2\|_{\mathrm{op}}$. -/
theorem abs_markovSpectralGap_sub_le (A₁ A₂ : Module.End ℂ (EuclideanSpace ℂ Ω)) :
    |markovSpectralGap A₁ - markovSpectralGap A₂| ≤
      ‖LinearMap.toContinuousLinearMap (A₁ - A₂)‖ := by
  rcases subsingleton_or_nontrivial Ω with _ | _
  · simp [markovSpectralGap_of_subsingleton]
  · have hb : ∀ B₁ B₂ : Module.End ℂ (EuclideanSpace ℂ Ω),
        markovSpectralGap B₁ - markovSpectralGap B₂ ≤
          ‖LinearMap.toContinuousLinearMap (B₁ - B₂)‖ := fun B₁ B₂ ↦ by
      suffices markovSpectralGap B₁ - ‖LinearMap.toContinuousLinearMap (B₁ - B₂)‖ ≤
          markovSpectralGap B₂ by linarith
      refine le_csInf ((orthSphere_nonempty (Ω := Ω)).image _) fun _ ⟨f, ⟨hf, ho⟩, r⟩ ↦ ?_
      subst r; have hle := markovSpectralGap_le_of_norm_eq_one B₁ hf ho
      have hd := abs_re_inner_neg_le (B₁ - B₂) f; rw [hf, one_pow, mul_one] at hd
      rw [show -(B₁ - B₂) f = -B₁ f - (-B₂ f) by simp [sub_eq_add_neg, add_comm],
        inner_sub_right, Complex.sub_re] at hd; linarith [(abs_le.mp hd).2]
    have hn : ‖LinearMap.toContinuousLinearMap (A₂ - A₁)‖ =
        ‖LinearMap.toContinuousLinearMap (A₁ - A₂)‖ := by
      rw [show LinearMap.toContinuousLinearMap (A₂ - A₁) =
        -LinearMap.toContinuousLinearMap (A₁ - A₂) by ext f; simp, norm_neg]
    exact abs_le.mpr ⟨by linarith [hb A₂ A₁], hb A₁ A₂⟩

/-- Self-adjoint spectral attainment on $\mathbf{1}_\Omega^\perp$ when $|\Omega| \ge 2$. -/
theorem exists_unit_eigenvector_markovSpectralGap [Nontrivial Ω]
    {A : Module.End ℂ (EuclideanSpace ℂ Ω)} (hA : A.IsSymmetric) (hA1 : A (constOne Ω) = 0) :
    ∃ f : EuclideanSpace ℂ Ω,
      ‖f‖ = 1 ∧ inner ℂ (constOne Ω) f = 0 ∧ (-A) f = (markovSpectralGap A : ℂ) • f := by
  let K : Submodule ℂ (EuclideanSpace ℂ Ω) := (ℂ ∙ constOne Ω)ᗮ
  have hmK : ∀ f : EuclideanSpace ℂ Ω, f ∈ K ↔ inner ℂ (constOne Ω) f = 0 := fun f ↦ by
    simp [K, Submodule.mem_orthogonal_singleton_iff_inner_right]
  let T : Module.End ℂ K := (-A).restrict fun f hf ↦ by
    rw [hmK] at hf ⊢
    rw [LinearMap.neg_apply, inner_neg_right, ← hA (constOne Ω) f, hA1, inner_zero_left, neg_zero]
  have hT : T.IsSymmetric := fun x y ↦ by
    change inner ℂ (-A (x : EuclideanSpace ℂ Ω)) (y : EuclideanSpace ℂ Ω) =
      inner ℂ (x : EuclideanSpace ℂ Ω) (-A (y : EuclideanSpace ℂ Ω))
    rw [inner_neg_left, inner_neg_right, hA]
  obtain ⟨f₀, hf₀_n, hf₀_o⟩ := orthSphere_nonempty (Ω := Ω)
  have : Nontrivial K := ⟨⟨⟨f₀, (hmK f₀).mpr hf₀_o⟩, 0, fun h ↦ by
    have : f₀ = 0 := congr_arg Subtype.val h; simp [this] at hf₀_n⟩⟩
  set n := Module.finrank ℂ K
  let b := hT.eigenvectorBasis (n := n) rfl; let ev := hT.eigenvalues (n := n) rfl
  let imin : Fin n := ⟨n - 1, Nat.sub_lt Module.finrank_pos zero_lt_one⟩
  have hray_ge : ∀ x : K, ev imin * ‖(x : EuclideanSpace ℂ Ω)‖ ^ 2 ≤
      (inner ℂ (x : EuclideanSpace ℂ Ω) (-A (x : EuclideanSpace ℂ Ω))).re := fun x ↦ by
    have hre : (inner ℂ x (T x)).re = ∑ i : Fin n, ev i * ‖inner ℂ (b i) x‖ ^ 2 := by
      have hTx : inner ℂ x (T x) = ∑ i : Fin n, (ev i : ℂ) * (‖inner ℂ (b i) x‖ ^ 2 : ℝ) := by
        conv_lhs => arg 3; rw [← b.sum_repr' x]
        rw [map_sum, inner_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, hT.apply_eigenvectorBasis rfl i, inner_smul_right, inner_smul_right,
          ← inner_conj_symm (b i) x, mul_left_comm, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq, Complex.norm_conj]; rfl
      rw [hTx, Complex.re_sum]; exact Finset.sum_congr rfl fun i _ ↦ by norm_cast
    change ev imin * ‖x‖ ^ 2 ≤ (inner ℂ x (T x)).re
    rw [hre, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (hT.eigenvalues_antitone rfl (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))) (sq_nonneg _)
  let v : EuclideanSpace ℂ Ω := (b imin : EuclideanSpace ℂ Ω)
  have hvn : ‖v‖ = 1 := b.orthonormal.1 imin
  have hve : (-A) v = (ev imin : ℂ) • v :=
    congr_arg Subtype.val (hT.apply_eigenvectorBasis rfl imin)
  have hgap : markovSpectralGap A = ev imin := le_antisymm
    ((markovSpectralGap_le_of_norm_eq_one A hvn ((hmK v).mp (b imin).property)).trans_eq <| by
      rw [show -A v = (-A) v from rfl, hve, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hvn]; simp)
    (le_csInf ((orthSphere_nonempty (Ω := Ω)).image _) fun _ ⟨f, ⟨hf, ho⟩, hrfl⟩ ↦
      hrfl ▸ by simpa [hf] using hray_ge ⟨f, (hmK f).mpr ho⟩)
  exact ⟨v, hvn, (hmK v).mp (b imin).property, by rwa [hgap]⟩

theorem isLeast_markovSpectralGap [Nontrivial Ω] {A : Module.End ℂ (EuclideanSpace ℂ Ω)}
    (hA : A.IsSymmetric) (hA1 : A (constOne Ω) = 0) :
    IsLeast ((fun f ↦ (inner ℂ f (-A f)).re) ''
      {f : EuclideanSpace ℂ Ω | ‖f‖ = 1 ∧ inner ℂ (constOne Ω) f = 0}) (markovSpectralGap A) := by
  obtain ⟨f, hf, ho, heig⟩ := exists_unit_eigenvector_markovSpectralGap hA hA1
  refine ⟨⟨f, ⟨hf, ho⟩, by
    dsimp only; rw [show -A f = (-A) f from rfl, heig, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hf]; simp⟩,
    fun _ ⟨g, ⟨hg, hgo⟩, hr⟩ ↦ hr ▸ markovSpectralGap_le_of_norm_eq_one A hg hgo⟩

/-- Real Rayleigh reduction for operators preserving real-valued vectors. -/
theorem markovSpectralGap_eq_sInf_real {A : Module.End ℂ (EuclideanSpace ℂ Ω)}
    (hreal : ∀ u : Ω → ℝ, ∀ x : Ω, (A (realToComplexEuclidean u) x).im = 0) :
    markovSpectralGap A =
      sInf ((fun u : Ω → ℝ ↦
        (inner ℂ (realToComplexEuclidean u) (-A (realToComplexEuclidean u))).re) ''
        {u : Ω → ℝ | (∑ x : Ω, u x ^ 2) = 1 ∧ (∑ x : Ω, u x) = 0}) := by
  set S_R := {u : Ω → ℝ | (∑ x : Ω, u x ^ 2) = 1 ∧ (∑ x : Ω, u x) = 0}
  set g_R := fun u : Ω → ℝ ↦
    (inner ℂ (realToComplexEuclidean u) (-A (realToComplexEuclidean u))).re
  have hsub : g_R '' S_R ⊆ (fun f ↦ (inner ℂ f (-A f)).re) ''
      {f : EuclideanSpace ℂ Ω | ‖f‖ = 1 ∧ inner ℂ (constOne Ω) f = 0} := by
    rintro _ ⟨u, ⟨hu, hs⟩, rfl⟩
    refine ⟨realToComplexEuclidean u,
      ⟨?_, by simp [inner_constOne_realToComplexEuclidean, hs]⟩, rfl⟩
    have := norm_realToComplexEuclidean_sq u; nlinarith [norm_nonneg (realToComplexEuclidean u)]
  rcases subsingleton_or_nontrivial Ω with _ | _
  · rw [markovSpectralGap_of_subsingleton,
      Set.subset_empty_iff.mp (hsub.trans (by simp [orthSphere_empty])), Real.sInf_empty]
  · classical
    have hS_ne : S_R.Nonempty := by
      obtain ⟨a, b, hab⟩ := exists_pair_ne Ω
      refine ⟨fun x ↦ ((if x = a then (1 : ℝ) else 0) - if x = b then 1 else 0) / √2, ?_,
        by simp [← Finset.sum_div, Finset.sum_sub_distrib]⟩
      simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Finset.sum_div, sub_sq,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite, mul_zero,
        mul_one, hab.symm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num
    have him : ∀ u v : Ω → ℝ,
        (inner ℂ (realToComplexEuclidean u) (A (realToComplexEuclidean v))).im = 0 := fun u v ↦ by
      rw [PiLp.inner_apply, Complex.im_sum]; exact Finset.sum_eq_zero fun x _ ↦ by simp [hreal v x]
    have hsc : ∀ u : Ω → ℝ, (∑ x : Ω, u x) = 0 → sInf (g_R '' S_R) * (∑ x : Ω, u x ^ 2) ≤ g_R u :=
      fun u hu ↦ by
      by_cases h0 : (∑ x : Ω, u x ^ 2) = 0
      · have huz : u = 0 := funext fun x ↦ sq_eq_zero_iff.mp <|
          (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ sq_nonneg (u y)).mp h0 x (Finset.mem_univ x)
        simp [h0, g_R, show realToComplexEuclidean u = 0 by ext x; simp [huz]]
      · have hp : 0 < ∑ x : Ω, u x ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun x _ ↦ sq_nonneg _) (Ne.symm h0)
        have hle : sInf (g_R '' S_R) ≤ g_R ((Real.sqrt (∑ x : Ω, u x ^ 2))⁻¹ • u) :=
          csInf_le ((bddBelow_rayleigh A).mono hsub) ⟨_, ⟨by
            simp [mul_pow, ← Finset.mul_sum, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne'],
            by simp [← Finset.mul_sum, hu]⟩, rfl⟩
        rw [show g_R ((Real.sqrt (∑ x : Ω, u x ^ 2))⁻¹ • u) = (∑ x : Ω, u x ^ 2)⁻¹ * g_R u by
          dsimp only [g_R]; rw [show realToComplexEuclidean ((Real.sqrt (∑ x : Ω, u x ^ 2))⁻¹ • u) =
            (((Real.sqrt (∑ x : Ω, u x ^ 2))⁻¹ : ℝ) : ℂ) • realToComplexEuclidean u by ext x; simp,
            re_inner_scale, inv_pow, Real.sq_sqrt hp.le]] at hle
        simpa [mul_right_comm, inv_mul_cancel₀ hp.ne'] using mul_le_mul_of_nonneg_right hle hp.le
    refine le_antisymm (csInf_le_csInf (bddBelow_rayleigh A) (hS_ne.image g_R) hsub)
      (le_csInf ((orthSphere_nonempty (Ω := Ω)).image _) fun _ ⟨f, ⟨hf, ho⟩, r⟩ ↦ r ▸ ?_)
    let u : Ω → ℝ := fun x ↦ (f x).re; let v : Ω → ℝ := fun x ↦ (f x).im
    have hus : ∑ x : Ω, u x = 0 := by
      have := congr_arg Complex.re (inner_constOne_eq_sum f ▸ ho); rwa [Complex.re_sum] at this
    have hvs : ∑ x : Ω, v x = 0 := by
      have := congr_arg Complex.im (inner_constOne_eq_sum f ▸ ho); rwa [Complex.im_sum] at this
    have hns : (∑ x : Ω, u x ^ 2) + (∑ x : Ω, v x ^ 2) = 1 := by
      have h1 : ‖f‖ ^ 2 = 1 := by rw [hf, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq] at h1
      rwa [← Finset.sum_add_distrib]
    have hrs : (inner ℂ f (-A f)).re = g_R u + g_R v := by
      conv_lhs => rw [show f = realToComplexEuclidean u + Complex.I • realToComplexEuclidean v by
        ext x; simp [u, v, mul_comm Complex.I, Complex.re_add_im]]
      simp only [map_add, map_smul, neg_add, ← smul_neg, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, Complex.conj_I, mul_add, Complex.add_re, g_R,
        inner_neg_right, Complex.mul_re, Complex.I_re, Complex.I_im, him, neg_zero, zero_mul,
        mul_zero, sub_zero, add_zero, neg_neg, one_mul, Complex.neg_re, Complex.neg_im,
        ← mul_assoc, mul_neg, Complex.I_mul_I]; ring
    dsimp only; rw [hrs]; linarith [hsc u hus, hsc v hvs, show sInf (g_R '' S_R) *
      ((∑ x : Ω, u x ^ 2) + (∑ x : Ω, v x ^ 2)) = sInf (g_R '' S_R) by rw [hns, mul_one]]

/-- Spectral-gap contraction: $\gamma(\widehat{\Delta}_V(r)) \le \gamma(\Delta_V(r))$. -/
theorem markovSpectralGap_permWeightedLeftRegLap_le {V : Type*} [Fintype V] [DecidableEq V]
    (r : Equiv.Perm V → ℝ) :
    markovSpectralGap (permWeightedLeftRegLap r) ≤
      markovSpectralGap (permWeightedVertexLap r) := by
  rcases subsingleton_or_nontrivial V with _ | _
  · rw [markovSpectralGap_of_subsingleton, markovSpectralGap_of_subsingleton]
  · obtain ⟨i⟩ := ‹Nontrivial V›.to_nonempty
    let c : ℝ := ((Fintype.card V - 1).factorial : ℝ)
    have hil : ∀ g₁ g₂ : EuclideanSpace ℂ V,
        inner ℂ (permEvalLift i g₁) (permEvalLift i g₂) = (c : ℂ) * inner ℂ g₁ g₂ := fun g₁ g₂ ↦ by
      rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
        adjoint_permEvalLift_comp_self i, LinearMap.smul_apply, LinearMap.id_apply,
        inner_smul_right]; simp [c]
    refine le_csInf ((orthSphere_nonempty (Ω := V)).image _) fun _ ⟨f, ⟨hf, ho⟩, hr⟩ ↦ hr ▸ ?_
    have hh_orth : inner ℂ (constOne (Equiv.Perm V)) (permEvalLift i f) = 0 := by
      rw [← LinearMap.adjoint_inner_left, adjoint_permEvalLift_constOne i, inner_smul_left, ho,
        mul_zero]
    have hle := markovSpectralGap_mul_norm_sq_le (permWeightedLeftRegLap r) hh_orth
    have hnorm : ‖permEvalLift i f‖ ^ 2 = c := by
      have hre := congr_arg Complex.re (hil f f)
      simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re, hf, one_pow, mul_one] at hre; exact hre
    rw [hnorm, show permWeightedLeftRegLap r (permEvalLift i f) = permEvalLift i
        (permWeightedVertexLap r f) from LinearMap.congr_fun
        (permWeightedLeftRegLap_comp_permEvalLift r i) f,
      ← map_neg, hil, Complex.re_ofReal_mul, mul_comm] at hle
    exact le_of_mul_le_mul_left hle (Nat.cast_pos.mpr (Nat.factorial_pos _))

private lemma markovSpectralGap_eq_of_equiv {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (e : Ω₁ ≃ Ω₂) {A₁ : Module.End ℂ (EuclideanSpace ℂ Ω₁)}
    {A₂ : Module.End ℂ (EuclideanSpace ℂ Ω₂)}
    (h : ∀ f : EuclideanSpace ℂ Ω₁,
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e (A₁ f) =
        A₂ (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e f)) :
    markovSpectralGap A₁ = markovSpectralGap A₂ := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have hU1 : U (constOne Ω₁) = constOne Ω₂ := by ext y; simp [U]
  rw [markovSpectralGap, markovSpectralGap]; congr 1; ext r; constructor
  · rintro ⟨f, ⟨hf, ho⟩, rfl⟩
    exact ⟨U f, ⟨by simpa using hf, by rw [← hU1, U.inner_map_map, ho]⟩,
      by dsimp only; rw [← h f, ← map_neg, U.inner_map_map]⟩
  · rintro ⟨g, ⟨hg, ho⟩, rfl⟩
    exact ⟨U.symm g, ⟨by simpa using hg, by rw [← U.inner_map_map, hU1, U.apply_symm_apply, ho]⟩,
      by dsimp only; rw [← U.inner_map_map, map_neg, h (U.symm g), U.apply_symm_apply]⟩
end SpectralGap

/-! ### Pair-rate random walk and interchange generators -/

section PairRate
variable {V : Type*}

/-- The transposition associated with an unordered pair $e \in \mathrm{Sym}^2(V)$. -/
def sym2Swap (e : Sym2 V) : Equiv.Perm V := by
  classical exact Sym2.lift ⟨Equiv.swap, Equiv.swap_comm⟩ e

@[simp, grind =] theorem sym2Swap_mk [DecidableEq V] (u v : V) :
    sym2Swap s(u, v) = Equiv.swap u v := by
  unfold sym2Swap; rw [Sym2.lift_mk]; ext x; simp only [Equiv.swap_apply_def]
  by_cases h1 : x = u <;> by_cases h2 : x = v <;> simp [h1, h2]

@[simp] theorem sym2Swap_inv (e : Sym2 V) : (sym2Swap e)⁻¹ = sym2Swap e := by
  classical induction e using Sym2.ind with | _ u v => simp [sym2Swap_mk]

theorem sym2Swap_of_isDiag {e : Sym2 V} (he : e.IsDiag) : sym2Swap e = 1 := by
  classical
  rw [← Sym2.diag_diagElem he]; change sym2Swap s(_, _) = 1; rw [sym2Swap_mk, Equiv.swap_self]; rfl

/-- Squared difference $|f(u) - f(v)|^2$ on an unordered pair $e = \{u, v\}$. -/
def sym2DiffNormSq (f : EuclideanSpace ℂ V) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v ↦ ‖f u - f v‖ ^ 2, fun u v ↦ by dsimp only; rw [norm_sub_rev]⟩ e

@[simp, grind =] theorem sym2DiffNormSq_mk (f : EuclideanSpace ℂ V) (u v : V) :
    sym2DiffNormSq f s(u, v) = ‖f u - f v‖ ^ 2 := rfl

theorem sym2DiffNormSq_nonneg (f : EuclideanSpace ℂ V) (e : Sym2 V) :
    0 ≤ sym2DiffNormSq f e := by induction e using Sym2.ind with | _ u v => exact sq_nonneg _

theorem sym2DiffNormSq_of_isDiag (f : EuclideanSpace ℂ V) {e : Sym2 V} (he : e.IsDiag) :
    sym2DiffNormSq f e = 0 := by
  rw [← Sym2.diag_diagElem he]; change sym2DiffNormSq f s(_, _) = 0; simp

section FintypePairRate
variable [Fintype V]

/-- Single-particle random walk generator $\Delta_V(q)$. -/
def rwGenerator (q : Sym2 V → ℝ) : Module.End ℂ (EuclideanSpace ℂ V) :=
  ∑ e : Sym2 V, (q e : ℂ) • permVertexLap (sym2Swap e)

theorem rwGenerator_def (q : Sym2 V → ℝ) :
    rwGenerator q = ∑ e : Sym2 V, (q e : ℂ) • permVertexLap (sym2Swap e) := rfl

theorem rwGenerator_eq_sum [DecidableEq V] (q : Sym2 V → ℝ) :
    rwGenerator q =
      ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag),
        (q e : ℂ) • permVertexLap (sym2Swap e) := by
  rw [rwGenerator_def]; symm
  exact Finset.sum_subset (Finset.filter_subset _ _) fun e _ he ↦ by
    simp [sym2Swap_of_isDiag (by simpa using he : e.IsDiag)]

@[simp] theorem rwGenerator_constOne (q : Sym2 V → ℝ) : rwGenerator q (constOne V) = 0 := by
  simp [rwGenerator_def]

/-- Multi-particle interchange process generator $\widehat{\Delta}_V(q)$. -/
def ipGenerator (q : Sym2 V → ℝ) : Module.End ℂ (EuclideanSpace ℂ (Equiv.Perm V)) :=
  ∑ e : Sym2 V, (q e : ℂ) • permLeftRegLap (sym2Swap e)

theorem ipGenerator_def (q : Sym2 V → ℝ) :
    ipGenerator q = ∑ e : Sym2 V, (q e : ℂ) • permLeftRegLap (sym2Swap e) := rfl

theorem ipGenerator_eq_sum [DecidableEq V] (q : Sym2 V → ℝ) :
    ipGenerator q =
      ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag),
        (q e : ℂ) • permLeftRegLap (sym2Swap e) := by
  rw [ipGenerator_def]; symm
  exact Finset.sum_subset (Finset.filter_subset _ _) fun e _ he ↦ by
    simp [sym2Swap_of_isDiag (by simpa using he : e.IsDiag)]

@[simp] theorem ipGenerator_constOne (q : Sym2 V → ℝ) :
    ipGenerator q (constOne (Equiv.Perm V)) = 0 := by
  simp [ipGenerator_def]

/-- Random walk spectral gap $\gamma^{\mathrm{RW}}(q) = \gamma(\Delta_V(q))$. -/
def rwSpectralGap (q : Sym2 V → ℝ) : ℝ := markovSpectralGap (rwGenerator q)

theorem rwSpectralGap_def (q : Sym2 V → ℝ) :
    rwSpectralGap q = markovSpectralGap (rwGenerator q) := rfl

/-- Interchange process spectral gap $\gamma^{\mathrm{IP}}(q) = \gamma(\widehat{\Delta}_V(q))$. -/
def ipSpectralGap (q : Sym2 V → ℝ) : ℝ := by
  classical exact markovSpectralGap (ipGenerator q)

theorem ipSpectralGap_def [DecidableEq V] (q : Sym2 V → ℝ) :
    ipSpectralGap q = markovSpectralGap (ipGenerator q) :=
  congrArg (fun inst ↦ @markovSpectralGap _ inst (ipGenerator q)) (Subsingleton.elim _ _)

/-- Permutation weight supported on transpositions matching pair rates $q$. -/
def transpositionRate (q : Sym2 V → ℝ) (π : Equiv.Perm V) : ℝ := by
  classical exact ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag ∧ sym2Swap e = π), q e

theorem transpositionRate_nonneg {q : Sym2 V → ℝ} (hq : ∀ e : Sym2 V, ¬ e.IsDiag → 0 ≤ q e)
    (π : Equiv.Perm V) : 0 ≤ transpositionRate q π := by
  classical exact Finset.sum_nonneg fun e he ↦ hq e (Finset.mem_filter.mp he).2.1

private lemma sum_sym2_eq_sum_perm_transpositionRate {E : Type*} [AddCommGroup E] [Module ℂ E]
    [DecidableEq V] (q : Sym2 V → ℝ) (F : Equiv.Perm V → E) (hF1 : F 1 = 0) :
    ∑ e : Sym2 V, (q e : ℂ) • F (sym2Swap e) =
      ∑ π : Equiv.Perm V, (transpositionRate q π : ℂ) • F π := by
  have h1 : ∀ π : Equiv.Perm V, (transpositionRate q π : ℂ) • F π =
      ∑ e ∈ (Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag)).filter (fun e ↦ sym2Swap e = π),
        (q e : ℂ) • F (sym2Swap e) := fun π ↦ by
    rw [show transpositionRate q π = ∑ e ∈ (Finset.univ.filter
        (fun e : Sym2 V ↦ ¬ e.IsDiag)).filter (fun e ↦ sym2Swap e = π), q e from
        Finset.sum_congr (by ext e; simp [and_comm]) fun _ _ ↦ rfl,
      Complex.ofReal_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
  simp_rw [h1]; rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]; symm
  exact Finset.sum_subset (Finset.filter_subset _ _) fun e _ he ↦ by
    simp [sym2Swap_of_isDiag (by simpa using he : e.IsDiag), hF1]

theorem rwGenerator_eq_permWeightedVertexLap (q : Sym2 V → ℝ) :
    rwGenerator q = permWeightedVertexLap (transpositionRate q) := by
  classical
  rw [rwGenerator_def, permWeightedVertexLap_eq_sum]
  exact sum_sym2_eq_sum_perm_transpositionRate q permVertexLap permVertexLap_one

theorem ipGenerator_eq_permWeightedLeftRegLap (q : Sym2 V → ℝ) :
    ipGenerator q = permWeightedLeftRegLap (transpositionRate q) := by
  classical
  rw [ipGenerator_def, permWeightedLeftRegLap_eq_sum]
  exact sum_sym2_eq_sum_perm_transpositionRate q permLeftRegLap permLeftRegLap_one

theorem isSymmetric_rwGenerator (q : Sym2 V → ℝ) : (rwGenerator q).IsSymmetric :=
  rwGenerator_eq_permWeightedVertexLap q ▸ isSymmetric_permWeightedVertexLap (transpositionRate q)

theorem isSymmetric_ipGenerator [DecidableEq V] (q : Sym2 V → ℝ) : (ipGenerator q).IsSymmetric :=
  ipGenerator_eq_permWeightedLeftRegLap q ▸ isSymmetric_permWeightedLeftRegLap (transpositionRate q)

theorem ipGenerator_comp_permEvalLift (q : Sym2 V → ℝ) (i : V) :
    (ipGenerator q).comp (permEvalLift i) = (permEvalLift i).comp (rwGenerator q) := by
  rw [ipGenerator_eq_permWeightedLeftRegLap, rwGenerator_eq_permWeightedVertexLap]
  exact permWeightedLeftRegLap_comp_permEvalLift (transpositionRate q) i

theorem rwGenerator_comp_adjoint_permEvalLift [DecidableEq V] (q : Sym2 V → ℝ) (i : V) :
    (rwGenerator q).comp (LinearMap.adjoint (permEvalLift i)) =
      (LinearMap.adjoint (permEvalLift i)).comp (ipGenerator q) := by
  rw [rwGenerator_eq_permWeightedVertexLap, ipGenerator_eq_permWeightedLeftRegLap]
  exact permWeightedVertexLap_comp_adjoint_permEvalLift (transpositionRate q) i

theorem isReversibleMarkovGenerator_rwGenerator {q : Sym2 V → ℝ}
    (hq : ∀ e : Sym2 V, ¬ e.IsDiag → 0 ≤ q e) : IsReversibleMarkovGenerator (rwGenerator q) :=
  rwGenerator_eq_permWeightedVertexLap q ▸
    isReversibleMarkovGenerator_permWeightedVertexLap (transpositionRate_nonneg hq)

theorem isReversibleMarkovGenerator_ipGenerator [DecidableEq V] {q : Sym2 V → ℝ}
    (hq : ∀ e : Sym2 V, ¬ e.IsDiag → 0 ≤ q e) : IsReversibleMarkovGenerator (ipGenerator q) :=
  ipGenerator_eq_permWeightedLeftRegLap q ▸
    isReversibleMarkovGenerator_permWeightedLeftRegLap (transpositionRate_nonneg hq)

theorem rwGenerator_apply (q : Sym2 V → ℝ) (f : EuclideanSpace ℂ V) (i : V) :
    rwGenerator q f i = ∑ j : V, (q s(i, j) : ℂ) * (f j - f i) := by
  classical
  rw [rwGenerator, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    ← Finset.sum_fiberwise_of_maps_to (g := fun e : Sym2 V ↦ sym2Swap e i)
      (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [show ∀ e : Sym2 V, ((q e : ℂ) • permVertexLap (sym2Swap e)) f i =
      (q e : ℂ) * (f (sym2Swap e i) - f i) from fun e ↦ by
    simp only [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, permVertexLap_apply,
      sym2Swap_inv]; ring]
  by_cases hji : j = i
  · subst hji; rw [sub_self, mul_zero]
    exact Finset.sum_eq_zero fun e he ↦ by rw [(Finset.mem_filter.mp he).2, sub_self, mul_zero]
  · rw [show Finset.univ.filter (fun e : Sym2 V ↦ sym2Swap e i = j) = {s(i, j)} by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      induction e using Sym2.ind with
      | _ u v =>
        rw [sym2Swap_mk]; constructor
        · intro heq; by_cases hu : i = u
          · subst hu; rw [Equiv.swap_apply_left] at heq; subst heq; rfl
          · by_cases hv : i = v
            · subst hv; rw [Equiv.swap_apply_right] at heq; subst heq; exact Sym2.eq_swap
            · exact absurd (by simpa [Equiv.swap_apply_of_ne_of_ne hu hv] using heq.symm) hji
        · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp,
      Finset.sum_singleton, sym2Swap_mk, Equiv.swap_apply_left]

/-- Agreement of the real restriction of `rwGenerator q` with `ProbabilityTheory.jumpGenerator`. -/
theorem rwGenerator_realToComplexEuclidean_apply (q : Sym2 V → ℝ) (u : V → ℝ) (x : V) :
    rwGenerator q (realToComplexEuclidean u) x =
      (jumpGenerator (fun a b ↦ q s(a, b)) u x : ℂ) := by
  simp [rwGenerator_apply, jumpGenerator_apply]

/-- Reduced pair rate $q_r(\{i, j\})$. -/
def reducedPairRate (r : Equiv.Perm V → ℝ) (e : Sym2 V) : ℝ := by
  classical exact Sym2.lift ⟨fun i j ↦ (1 / 2 : ℝ) *
    ((∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm V ↦ π i = j), r π) +
     (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm V ↦ π j = i), r π)),
    fun _ _ ↦ by dsimp only; ring⟩ e

theorem reducedPairRate_mk_eq_sum [DecidableEq V] (r : Equiv.Perm V → ℝ) (i j : V) :
    reducedPairRate r s(i, j) = (1 / 2 : ℝ) *
      ((∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm V ↦ π i = j), r π) +
       (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm V ↦ π j = i), r π)) := by
  unfold reducedPairRate; rw [Sym2.lift_mk]; dsimp only
  congr 2 <;> exact Finset.sum_congr (by ext π; simp) fun _ _ ↦ rfl

/-- Exact pair-rate reduction: $\Delta_V(r) = \Delta_V(q_r)$. -/
theorem permWeightedVertexLap_eq_rwGenerator_reducedPairRate (r : Equiv.Perm V → ℝ) :
    permWeightedVertexLap r = rwGenerator (reducedPairRate r) := by
  classical
  ext f i; rw [permWeightedVertexLap_apply, rwGenerator_apply]
  have hfib : ∀ g : Equiv.Perm V → V, ∑ π : Equiv.Perm V, (r π : ℂ) * (f (g π) - f i) =
      ∑ j : V, (∑ π ∈ Finset.univ.filter (fun π ↦ g π = j), (r π : ℂ)) * (f j - f i) := fun g ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (g := g) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]
  rw [show ∑ π : Equiv.Perm V,
        (r π : ℂ) * (-f i + (1 / 2 : ℂ) * f (π⁻¹ i) + (1 / 2 : ℂ) * f (π i)) =
      (1 / 2 : ℂ) * (∑ π : Equiv.Perm V, (r π : ℂ) * (f (π i) - f i)) +
      (1 / 2 : ℂ) * (∑ π : Equiv.Perm V, (r π : ℂ) * (f (π⁻¹ i) - f i)) by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    hfib (· i), hfib (·⁻¹ i), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show Finset.univ.filter (fun π : Equiv.Perm V ↦ π⁻¹ i = j) =
      Finset.univ.filter (fun π : Equiv.Perm V ↦ π j = i) by
    ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.inv_def]
    exact (Equiv.symm_apply_eq π).trans eq_comm, reducedPairRate_mk_eq_sum]; push_cast; ring

theorem re_inner_neg_permVertexLap_sym2Swap (e : Sym2 V) (f : EuclideanSpace ℂ V) :
    (inner ℂ f (-permVertexLap (sym2Swap e) f)).re = sym2DiffNormSq f e := by
  classical
  rw [re_inner_neg_permVertexLap_eq_half_sum, sym2Swap_inv]
  induction e using Sym2.ind with
  | _ u v =>
    by_cases huv : u = v
    · subst huv; simp
    · rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset V)) (fun x _ hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          simp [sym2Swap_mk, Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]),
        Finset.sum_pair huv]; simp [sym2Swap_mk, norm_sub_rev (f v) (f u)]; ring

theorem re_inner_neg_rwGenerator_eq_sum_sym2 (q : Sym2 V → ℝ) (f : EuclideanSpace ℂ V) :
    (inner ℂ f (-rwGenerator q f)).re = ∑ e : Sym2 V, q e * sym2DiffNormSq f e := by
  simp only [rwGenerator_def, LinearMap.sum_apply, LinearMap.smul_apply, ← Finset.sum_neg_distrib,
    inner_sum, ← smul_neg, inner_smul_right, Complex.re_sum, Complex.re_ofReal_mul]
  exact Finset.sum_congr rfl fun e _ ↦
    congr_arg (q e * ·) (re_inner_neg_permVertexLap_sym2Swap e f)

theorem re_inner_neg_ipGenerator_eq_sum_sym2 [DecidableEq V] (q : Sym2 V → ℝ)
    (h : EuclideanSpace ℂ (Equiv.Perm V)) :
    (inner ℂ h (-ipGenerator q h)).re =
      ∑ e : Sym2 V, q e * (inner ℂ h (-permLeftRegLap (sym2Swap e) h)).re := by
  simp only [ipGenerator_def, LinearMap.sum_apply, LinearMap.smul_apply, ← Finset.sum_neg_distrib,
    inner_sum, ← smul_neg, inner_smul_right, Complex.re_sum, Complex.re_ofReal_mul]

theorem re_inner_neg_rwGenerator_real_eq (q : Sym2 V → ℝ) (u : V → ℝ) :
    (inner ℂ (realToComplexEuclidean u) (-rwGenerator q (realToComplexEuclidean u))).re =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, q s(x, y) * (u x - u y) ^ 2 := by
  have h1 : (inner ℂ (realToComplexEuclidean u) (-rwGenerator q (realToComplexEuclidean u))).re =
      ∑ x : V, ∑ y : V, q s(x, y) * u x * (u x - u y) := by
    rw [PiLp.inner_apply, Complex.re_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [PiLp.neg_apply, rwGenerator_realToComplexEuclidean_apply, jumpGenerator_apply,
      realToComplexEuclidean_apply, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_neg,
      ← Complex.ofReal_mul, Complex.ofReal_re, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  have h2 : ∑ x : V, ∑ y : V, q s(x, y) * u x * (u x - u y) =
      ∑ x : V, ∑ y : V, q s(x, y) * u y * (u y - u x) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [Sym2.eq_swap]
  have hsum : (∑ x : V, ∑ y : V, q s(x, y) * u x * (u x - u y)) +
      (∑ x : V, ∑ y : V, q s(x, y) * u y * (u y - u x)) =
      ∑ x : V, ∑ y : V, q s(x, y) * (u x - u y) ^ 2 := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Spectral-gap contraction $\gamma^{\mathrm{IP}}(q) \le \gamma^{\mathrm{RW}}(q)$. -/
theorem ipSpectralGap_le_rwSpectralGap (q : Sym2 V → ℝ) : ipSpectralGap q ≤ rwSpectralGap q := by
  classical
  rw [ipSpectralGap_def, rwSpectralGap_def, ipGenerator_eq_permWeightedLeftRegLap,
    rwGenerator_eq_permWeightedVertexLap]
  exact markovSpectralGap_permWeightedLeftRegLap_le (transpositionRate q)

theorem rwSpectralGap_mono {q₁ q₂ : Sym2 V → ℝ}
    (h : ∀ e : Sym2 V, ¬ e.IsDiag → q₁ e ≤ q₂ e) : rwSpectralGap q₁ ≤ rwSpectralGap q₂ := by
  classical
  refine markovSpectralGap_mono fun f _ ↦ ?_
  rw [re_inner_neg_rwGenerator_eq_sum_sym2, re_inner_neg_rwGenerator_eq_sum_sym2]
  exact Finset.sum_le_sum fun e _ ↦ if hd : e.IsDiag then by simp [sym2DiffNormSq_of_isDiag f hd]
    else mul_le_mul_of_nonneg_right (h e hd) (sym2DiffNormSq_nonneg f e)

theorem ipSpectralGap_mono {q₁ q₂ : Sym2 V → ℝ}
    (h : ∀ e : Sym2 V, ¬ e.IsDiag → q₁ e ≤ q₂ e) : ipSpectralGap q₁ ≤ ipSpectralGap q₂ := by
  classical
  rw [ipSpectralGap_def, ipSpectralGap_def]; refine markovSpectralGap_mono fun f _ ↦ ?_
  rw [re_inner_neg_ipGenerator_eq_sum_sym2, re_inner_neg_ipGenerator_eq_sum_sym2]
  exact Finset.sum_le_sum fun e _ ↦ if hd : e.IsDiag then by simp [sym2Swap_of_isDiag hd]
    else mul_le_mul_of_nonneg_right (h e hd) (re_inner_neg_permLeftRegLap_nonneg _ f)

theorem rwSpectralGap_nonneg {q : Sym2 V → ℝ} (hq : ∀ e : Sym2 V, ¬ e.IsDiag → 0 ≤ q e) :
    0 ≤ rwSpectralGap q :=
  (show rwSpectralGap (0 : Sym2 V → ℝ) = 0 by simp [rwSpectralGap_def, rwGenerator_def]) ▸
    rwSpectralGap_mono hq

theorem ipSpectralGap_nonneg {q : Sym2 V → ℝ} (hq : ∀ e : Sym2 V, ¬ e.IsDiag → 0 ≤ q e) :
    0 ≤ ipSpectralGap q := by
  classical
  exact (show ipSpectralGap (0 : Sym2 V → ℝ) = 0 by simp [ipSpectralGap_def, ipGenerator_def]) ▸
    ipSpectralGap_mono hq

private def sym2MapEquiv {V₁ V₂ : Type*} (e : V₁ ≃ V₂) : Sym2 V₁ ≃ Sym2 V₂ :=
  ⟨Sym2.map e, Sym2.map e.symm, fun _ ↦ by simp [Sym2.map_map], fun _ ↦ by simp [Sym2.map_map]⟩

private lemma permCongr_sym2Swap {V₁ V₂ : Type*} (e : V₁ ≃ V₂) (p : Sym2 V₁) :
    e.permCongr (sym2Swap p) = sym2Swap (p.map e) := by
  classical induction p using Sym2.ind with
  | _ u v =>
    ext y; obtain ⟨x, rfl⟩ := e.surjective y
    simp only [Sym2.map_mk, sym2Swap_mk, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    by_cases h1 : x = u <;> by_cases h2 : x = v <;> simp [h1, h2, Equiv.swap_apply_def]

theorem rwSpectralGap_comap_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (q : Sym2 V₂ → ℝ) :
    rwSpectralGap (fun p ↦ q (p.map e)) = rwSpectralGap q := by
  apply markovSpectralGap_eq_of_equiv e; intro f
  simp only [rwGenerator_def, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  rw [← Equiv.sum_comp (sym2MapEquiv e)]
  refine Finset.sum_congr rfl fun p _ ↦ congr_arg ((q (p.map e) : ℂ) • ·) (by
    ext y; have h2 : e (sym2Swap p (e.symm y)) = sym2Swap (p.map e) y := by
      rw [← permCongr_sym2Swap e p]; rfl
    change permVertexLap (sym2Swap p) f (e.symm y) =
      permVertexLap (sym2Swap (p.map e)) (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e f) y
    simp only [permVertexLap_apply, sym2Swap_inv, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'_apply]; rw [← h2, Equiv.symm_apply_apply])

theorem ipSpectralGap_comap_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (q : Sym2 V₂ → ℝ) :
    ipSpectralGap (fun p ↦ q (p.map e)) = ipSpectralGap q := by
  classical
  rw [ipSpectralGap_def, ipSpectralGap_def]
  apply markovSpectralGap_eq_of_equiv e.permCongr; intro h
  simp only [ipGenerator_def, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  rw [← Equiv.sum_comp (sym2MapEquiv e)]
  refine Finset.sum_congr rfl fun p _ ↦ congr_arg ((q (p.map e) : ℂ) • ·) (by
    ext τ; have h2 : e.permCongr (sym2Swap p * e.permCongr.symm τ) = sym2Swap (p.map e) * τ := by
      rw [show e.permCongr (sym2Swap p * e.permCongr.symm τ) = e.permCongr (sym2Swap p) *
        e.permCongr (e.permCongr.symm τ) by ext y; simp [Equiv.Perm.mul_apply],
        permCongr_sym2Swap, Equiv.apply_symm_apply]
    change permLeftRegLap (sym2Swap p) h (e.permCongr.symm τ) =
      permLeftRegLap (sym2Swap (p.map e))
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.permCongr h) τ
    simp only [permLeftRegLap_apply, sym2Swap_inv, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'_apply]; rw [← h2, Equiv.symm_apply_apply])

/-- Continuity of the random walk spectral gap $\gamma^{\mathrm{RW}}$ in pair rates. -/
theorem continuous_rwSpectralGap : Continuous (rwSpectralGap (V := V)) := by
  let C : Sym2 V → (EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) :=
    fun e ↦ LinearMap.toContinuousLinearMap (permVertexLap (sym2Swap e))
  refine (LipschitzWith.of_dist_le_mul (K := ∑ e : Sym2 V, ‖C e‖₊) fun q₁ q₂ ↦ ?_).continuous
  rw [Real.dist_eq, rwSpectralGap_def, rwSpectralGap_def]
  have hsub : LinearMap.toContinuousLinearMap (rwGenerator q₁ - rwGenerator q₂) =
      ∑ e : Sym2 V, (q₁ e - q₂ e) • C e := ContinuousLinearMap.ext fun f ↦ by
    change (rwGenerator q₁ - rwGenerator q₂) f = (∑ e : Sym2 V, (q₁ e - q₂ e) • C e) f
    simp [C, rwGenerator_def, sub_smul, Finset.sum_sub_distrib]
  calc |markovSpectralGap (rwGenerator q₁) - markovSpectralGap (rwGenerator q₂)|
      ≤ ‖LinearMap.toContinuousLinearMap (rwGenerator q₁ - rwGenerator q₂)‖ :=
        abs_markovSpectralGap_sub_le _ _
    _ ≤ ∑ e : Sym2 V, ‖(q₁ e - q₂ e) • C e‖ := hsub ▸ norm_sum_le _ _
    _ ≤ ∑ e : Sym2 V, dist q₁ q₂ * ‖C e‖ := Finset.sum_le_sum fun e _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
        exact mul_le_mul_of_nonneg_right (dist_le_pi_dist q₁ q₂ e) (norm_nonneg _)
    _ = ↑(∑ e : Sym2 V, ‖C e‖₊) * dist q₁ q₂ := by rw [← Finset.mul_sum, mul_comm]; simp
end FintypePairRate
end PairRate
end ProbabilityTheory

/-! ### Simple-graph bridges -/

namespace SimpleGraph
section GraphBridge
variable {V : Type*}

/-- Indicator pair-rate function $q_G(e) = \mathbf{1}_{\{e \in E(G)\}}$ of a simple graph $G$. -/
def edgeRate (G : SimpleGraph V) (e : Sym2 V) : ℝ := by
  classical exact if e ∈ G.edgeSet then 1 else 0

@[simp, grind =] theorem edgeRate_of_mem {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    G.edgeRate e = 1 := by classical simp [edgeRate, he]

@[simp, grind =] theorem edgeRate_of_notMem {G : SimpleGraph V} {e : Sym2 V} (he : e ∉ G.edgeSet) :
    G.edgeRate e = 0 := by classical simp [edgeRate, he]

theorem edgeRate_mk (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    G.edgeRate s(u, v) = if G.Adj u v then 1 else 0 := by by_cases h : G.Adj u v <;> simp [h]

theorem edgeRate_nonneg (G : SimpleGraph V) (e : Sym2 V) : 0 ≤ G.edgeRate e := by
  by_cases h : e ∈ G.edgeSet <;> simp [h]

theorem edgeRate_le_one (G : SimpleGraph V) (e : Sym2 V) : G.edgeRate e ≤ 1 := by
  by_cases h : e ∈ G.edgeSet <;> simp [h]

theorem edgeRate_mono {G H : SimpleGraph V} (h : G ≤ H) (e : Sym2 V) :
    G.edgeRate e ≤ H.edgeRate e := by
  by_cases he : e ∈ G.edgeSet
  · rw [G.edgeRate_of_mem he, H.edgeRate_of_mem (SimpleGraph.edgeSet_mono h he)]
  · rw [G.edgeRate_of_notMem he]; exact H.edgeRate_nonneg e

theorem Iso.edgeRate_map {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ ≃g G₂) (e : Sym2 V₁) : G₂.edgeRate (e.map φ) = G₁.edgeRate e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.map_mk]; by_cases h : G₁.Adj u v
    · rw [edgeRate_of_mem (G := G₁) (by simpa using h),
        edgeRate_of_mem (G := G₂) (by simpa using φ.map_rel_iff.mpr h)]
    · rw [edgeRate_of_notMem (G := G₁) (by simpa using h),
        edgeRate_of_notMem (G := G₂) (by simpa [φ.map_rel_iff] using h)]

/-- Unweighted random walk generator $\Delta(G) = \Delta_V(q_G)$ of a finite simple graph $G$. -/
def rwGenerator [Fintype V] (G : SimpleGraph V) : Module.End ℂ (EuclideanSpace ℂ V) :=
  ProbabilityTheory.rwGenerator G.edgeRate

theorem rwGenerator_def [Fintype V] (G : SimpleGraph V) :
    G.rwGenerator = ProbabilityTheory.rwGenerator G.edgeRate := rfl

/-- Unweighted interchange process generator $\widehat{\Delta}(G) = \widehat{\Delta}_V(q_G)$. -/
def ipGenerator [Fintype V] (G : SimpleGraph V) : Module.End ℂ (EuclideanSpace ℂ (Equiv.Perm V)) :=
  ProbabilityTheory.ipGenerator G.edgeRate

theorem ipGenerator_def [Fintype V] (G : SimpleGraph V) :
    G.ipGenerator = ProbabilityTheory.ipGenerator G.edgeRate := rfl

/-- Random walk spectral gap $\gamma^{\mathrm{RW}}(G) = \gamma^{\mathrm{RW}}(q_G)$. -/
def rwSpectralGap [Fintype V] (G : SimpleGraph V) : ℝ := ProbabilityTheory.rwSpectralGap G.edgeRate

theorem rwSpectralGap_def [Fintype V] (G : SimpleGraph V) :
    G.rwSpectralGap = ProbabilityTheory.rwSpectralGap G.edgeRate := rfl

/-- Interchange process spectral gap $\gamma^{\mathrm{IP}}(G) = \gamma^{\mathrm{IP}}(q_G)$. -/
def ipSpectralGap [Fintype V] (G : SimpleGraph V) : ℝ := ProbabilityTheory.ipSpectralGap G.edgeRate

theorem ipSpectralGap_def [Fintype V] (G : SimpleGraph V) :
    G.ipSpectralGap = ProbabilityTheory.ipSpectralGap G.edgeRate := rfl

theorem rwSpectralGap_nonneg [Fintype V] (G : SimpleGraph V) : 0 ≤ G.rwSpectralGap :=
  ProbabilityTheory.rwSpectralGap_nonneg fun e _ ↦ G.edgeRate_nonneg e

theorem ipSpectralGap_nonneg [Fintype V] (G : SimpleGraph V) : 0 ≤ G.ipSpectralGap :=
  ProbabilityTheory.ipSpectralGap_nonneg fun e _ ↦ G.edgeRate_nonneg e

theorem ipSpectralGap_le_rwSpectralGap [Fintype V] (G : SimpleGraph V) :
    G.ipSpectralGap ≤ G.rwSpectralGap :=
  ProbabilityTheory.ipSpectralGap_le_rwSpectralGap G.edgeRate

theorem rwSpectralGap_mono [Fintype V] {G H : SimpleGraph V} (h : G ≤ H) :
    G.rwSpectralGap ≤ H.rwSpectralGap :=
  ProbabilityTheory.rwSpectralGap_mono fun e _ ↦ G.edgeRate_mono h e

theorem ipSpectralGap_mono [Fintype V] {G H : SimpleGraph V} (h : G ≤ H) :
    G.ipSpectralGap ≤ H.ipSpectralGap :=
  ProbabilityTheory.ipSpectralGap_mono fun e _ ↦ G.edgeRate_mono h e

theorem Iso.rwSpectralGap_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) :
    G₁.rwSpectralGap = G₂.rwSpectralGap := by
  rw [rwSpectralGap_def, rwSpectralGap_def,
    ← ProbabilityTheory.rwSpectralGap_comap_equiv φ.toEquiv G₂.edgeRate]
  congr 1; ext e; exact (φ.edgeRate_map e).symm

theorem Iso.ipSpectralGap_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) :
    G₁.ipSpectralGap = G₂.ipSpectralGap := by
  rw [ipSpectralGap_def, ipSpectralGap_def,
    ← ProbabilityTheory.ipSpectralGap_comap_equiv φ.toEquiv G₂.edgeRate]
  congr 1; ext e; exact (φ.edgeRate_map e).symm

/-- Edge-sum Dirichlet form $\mathrm{Re}\,\langle f, -\Delta(G) f \rangle = \sum_{e \in E(G)}
\lvert f(u) - f(v) \rvert^2$ for a finite simple graph $G$. -/
theorem re_inner_neg_rwGenerator_eq_sum_sym2 [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : EuclideanSpace ℂ V) :
    (inner ℂ f (-G.rwGenerator f)).re =
      ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ e ∈ G.edgeSet),
        ProbabilityTheory.sym2DiffNormSq f e := by
  rw [rwGenerator_def, ProbabilityTheory.re_inner_neg_rwGenerator_eq_sum_sym2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : e ∈ G.edgeSet <;> simp [he]

/-- Quadratic-form identification $\langle u, -\Delta(G) u \rangle = u^{\mathsf{T}} L(G) u$. -/
theorem re_inner_neg_rwGenerator_real_eq_lapMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V → ℝ) :
    (inner ℂ (ProbabilityTheory.realToComplexEuclidean u)
      (-G.rwGenerator (ProbabilityTheory.realToComplexEuclidean u))).re =
      u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) := by
  rw [rwGenerator_def, ProbabilityTheory.re_inner_neg_rwGenerator_real_eq,
    ← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ u, one_div, div_eq_inv_mul]
  congr 1; exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
    rw [G.edgeRate_mk]; split_ifs <;> ring

/-- Identification $\gamma^{\mathrm{RW}}(G) = a(G)$ of the unweighted random walk spectral gap
with the combinatorial Laplacian algebraic connectivity of a finite simple graph $G$. -/
theorem rwSpectralGap_eq_algebraicConnectivity [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.rwSpectralGap = G.algebraicConnectivity := by
  rw [rwSpectralGap_def, ProbabilityTheory.rwSpectralGap_def, ← G.rwGenerator_def,
    ProbabilityTheory.markovSpectralGap_eq_sInf_real fun u x ↦ by
      rw [G.rwGenerator_def, ProbabilityTheory.rwGenerator_realToComplexEuclidean_apply]; simp,
    G.algebraicConnectivity_eq_sInf_lapMatrix]
  congr 1; ext r; constructor
  · rintro ⟨u, ⟨hu1, hu0⟩, rfl⟩
    exact ⟨u, hu1, hu0, G.re_inner_neg_rwGenerator_real_eq_lapMatrix u⟩
  · rintro ⟨u, hu1, hu0, rfl⟩
    exact ⟨u, ⟨hu1, hu0⟩, G.re_inner_neg_rwGenerator_real_eq_lapMatrix u⟩

/-- Fiedler's connectivity criterion for the unweighted random walk spectral gap: on any nontrivial
finite vertex set, $0 < \gamma^{\mathrm{RW}}(G)$ if and only if $G$ is connected. -/
theorem rwSpectralGap_pos_iff_connected [Fintype V] [Nontrivial V] (G : SimpleGraph V) :
    0 < G.rwSpectralGap ↔ G.Connected := by
  classical
  rw [G.rwSpectralGap_eq_algebraicConnectivity,
    G.algebraicConnectivity_pos_iff_connected Fintype.one_lt_card]

end GraphBridge
end SimpleGraph
