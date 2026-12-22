module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# Many-Fermion Spin-Configuration Space and Antisymmetric Hilbert Space

This module constructs the non-relativistic $N$-fermion ($q$-spin) configuration space
$\Omega_{N,q} = (\mathbb{R}^3)^N \times (\mathrm{Fin}\, N \to \mathrm{Fin}\, q)$ equipped with the
product of $3N$-dimensional Lebesgue measure and counting measure, the full many-body Hilbert space
$L^2(\Omega_{N,q}; \mathbb{C})$, its unitary particle-permutation representation, the closed
antisymmetric (fermionic) subspace
$\bigwedge_{n=1}^N L^2(\mathbb{R}^3 \times \mathrm{Fin}\, q; \mathbb{C})$, and the self-adjoint
orthogonal antisymmetrizer projection
$$P_{\mathrm{anti}} = \frac{1}{N!} \sum_{\pi \in S_N} \mathrm{sgn}(\pi)\, U_\pi.$$

## Main declarations

* `LiebThirring.ManyBodySpinConfig`, `LiebThirring.manyBodyMeasure`,
  `LiebThirring.instSigmaFiniteManyBodyMeasure`, `LiebThirring.ManyBodySpace`: $N$-particle
  $q$-spin configuration space, $\sigma$-finite Lebesgue–counting product measure, and full $L^2$
  Hilbert space.
* `LiebThirring.lintegral_manyBodyMeasure`, `LiebThirring.ae_manyBodyMeasure_iff`,
  `LiebThirring.memLp_two_manyBodyMeasure_of_forall`,
  `LiebThirring.memLp_two_slice_of_manyBodyMeasure`,
  `LiebThirring.integrable_manyBodyMeasure_of_forall`, `LiebThirring.integral_manyBodyMeasure`:
  spin-sum decomposition of Lebesgue integrals, almost-everywhere predicates, $L^2$ membership, and
  Bochner integrals on `ManyBodySpinConfig N q`.
* `LiebThirring.permSpinConfig`, `LiebThirring.measurePreserving_permSpinConfig`,
  `LiebThirring.permManyBodyLIE`, `LiebThirring.coeFn_permManyBodyLIE`,
  `LiebThirring.permManyBodyLIE_one`, `LiebThirring.permManyBodyLIE_mul`,
  `LiebThirring.permManyBodyLIE_symm`: measure-preserving joint position-spin permutations and
  unitary action of `Equiv.Perm (Fin N)` on `ManyBodySpace N q`.
* `LiebThirring.AntisymmetricSubspace`, `LiebThirring.mem_antisymmetricSubspace_iff`,
  `LiebThirring.AntisymmetricSpace`, `LiebThirring.isClosed_antisymmetricSubspace`,
  `LiebThirring.instCompleteSpaceAntisymmetricSpace`: closed fermionic subspace and induced
  complete Hilbert space.
* `LiebThirring.antisymmetrizeCLM`, `LiebThirring.antisymmetrizeCLM_mem`,
  `LiebThirring.antisymmetrizeCLM_eq_self`, `LiebThirring.isSelfAdjoint_antisymmetrizeCLM`,
  `LiebThirring.norm_antisymmetrizeCLM_apply_le`: self-adjoint contractive antisymmetrizer
  projection onto `AntisymmetricSubspace N q`.
* `LiebThirring.nontrivial_antisymmetricSpace`, `LiebThirring.nontrivial_antisymmetricSpace_zero`:
  non-degeneracy of `AntisymmetricSpace N q` for $q \ge 1$ and of the vacuum space
  `AntisymmetricSpace 0 q` for all $q \in \mathbb{N}$.

## References

* E. H. Lieb and R. Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University
  Press (2010), Chapter 3.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic
  Press (1980), Section II.4.
* Heinz Siedentop, *On Csanyi's and Arias' Functional for Ground States Energy of Multi-Particle
  Fermion Systems: Asymptotics*, arXiv:2603.15301 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace LiebThirring

/-! ### Many-Body Spin-Configuration Space and Spin-Sum Measure Decomposition -/

/-- The $N$-particle $q$-spin configuration space
$(\mathbb{R}^3)^N \times (\mathrm{Fin}\, N \to \mathrm{Fin}\, q)$. -/
abbrev ManyBodySpinConfig (N q : ℕ) : Type :=
  CoulombEigenfunction.Config N × (Fin N → Fin q)

/-- Product measure on `ManyBodySpinConfig N q`: Lebesgue volume on `Config N` times counting
measure on spin assignments `Fin N → Fin q`. -/
def manyBodyMeasure (N q : ℕ) : Measure (ManyBodySpinConfig N q) :=
  (volume : Measure (CoulombEigenfunction.Config N)).prod
    (Measure.count : Measure (Fin N → Fin q))

/-- Definitional unfolding of `LiebThirring.manyBodyMeasure`. -/
theorem manyBodyMeasure_def (N q : ℕ) :
    manyBodyMeasure N q =
      (volume : Measure (CoulombEigenfunction.Config N)).prod
        (Measure.count : Measure (Fin N → Fin q)) := by
  rw [manyBodyMeasure]

/-- `manyBodyMeasure N q` is $\sigma$-finite. -/
instance instSigmaFiniteManyBodyMeasure (N q : ℕ) : SigmaFinite (manyBodyMeasure N q) := by
  rw [manyBodyMeasure_def]
  infer_instance

/-- The full $N$-particle $q$-spin $L^2$ Hilbert space
$L^2((\mathbb{R}^3)^N \times (\mathrm{Fin}\, N \to \mathrm{Fin}\, q); \mathbb{C})$. -/
abbrev ManyBodySpace (N q : ℕ) : Type := Lp ℂ 2 (manyBodyMeasure N q)

/-- Spin-sum decomposition of lower Lebesgue integrals against `manyBodyMeasure N q`. -/
theorem lintegral_manyBodyMeasure {N q : ℕ} (f : ManyBodySpinConfig N q → ℝ≥0∞)
    (hf : AEMeasurable f (manyBodyMeasure N q)) :
    ∫⁻ p, f p ∂manyBodyMeasure N q =
      ∑ s : Fin N → Fin q, ∫⁻ x : CoulombEigenfunction.Config N, f (x, s) ∂volume := by
  rw [manyBodyMeasure_def, lintegral_prod_symm f hf, lintegral_count, tsum_fintype]

private lemma quasiMeasurePreserving_manyBodyMk {N q : ℕ} (s : Fin N → Fin q) :
    QuasiMeasurePreserving (fun x : CoulombEigenfunction.Config N ↦ (x, s))
      volume (manyBodyMeasure N q) where
  aemeasurable := measurable_prodMk_right.aemeasurable
  absolutelyContinuous := Measure.AbsolutelyContinuous.mk fun U hU h0 ↦ by
    rw [Measure.map_apply measurable_prodMk_right hU]
    have hsub : ((fun x : CoulombEigenfunction.Config N ↦ (x, s)) ⁻¹' U) ×ˢ
        ({s} : Set (Fin N → Fin q)) ⊆ U := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      dsimp only at hx ht
      rw [mem_singleton_iff.mp ht]
      exact hx
    have hle : manyBodyMeasure N q
        (((fun x : CoulombEigenfunction.Config N ↦ (x, s)) ⁻¹' U) ×ˢ
          ({s} : Set (Fin N → Fin q))) ≤ manyBodyMeasure N q U :=
      measure_mono hsub
    rw [h0, manyBodyMeasure_def, Measure.prod_prod, Measure.count_singleton, mul_one,
      nonpos_iff_eq_zero] at hle
    exact hle

/-- A predicate holds `manyBodyMeasure N q`-almost everywhere if and only if every spin slice holds
`volume`-almost everywhere on `Config N`. -/
theorem ae_manyBodyMeasure_iff {N q : ℕ} {P : ManyBodySpinConfig N q → Prop} :
    (∀ᵐ p ∂manyBodyMeasure N q, P p) ↔
      ∀ s : Fin N → Fin q, ∀ᵐ x : CoulombEigenfunction.Config N ∂volume, P (x, s) := by
  constructor
  · intro h s
    have hae := Measure.ae_ae_of_ae_prod
      (μ := (volume : Measure (CoulombEigenfunction.Config N)))
      (ν := (Measure.count : Measure (Fin N → Fin q))) (manyBodyMeasure_def N q ▸ h)
    exact hae.mono fun x hx ↦ (Measure.ae_count_iff.mp hx) s
  · intro h
    let Vs : (Fin N → Fin q) → Set (CoulombEigenfunction.Config N) :=
      fun s ↦ toMeasurable volume {x | ¬ P (x, s)}
    have hVs_null : ∀ s, volume (Vs s) = 0 := fun s ↦ by
      dsimp [Vs]
      rw [measure_toMeasurable]
      exact ae_iff.mp (h s)
    rw [ae_iff]
    refine measure_mono_null (t := ⋃ s : Fin N → Fin q, Vs s ×ˢ ({s} : Set (Fin N → Fin q)))
      (fun p hp ↦ mem_iUnion.mpr ⟨p.2, subset_toMeasurable _ _ hp, rfl⟩) ?_
    refine measure_iUnion_null fun s ↦ ?_
    rw [manyBodyMeasure_def, Measure.prod_prod, hVs_null s, zero_mul]

private lemma aestronglyMeasurable_manyBodyMeasure {N q : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : ManyBodySpinConfig N q → E}
    (hf : ∀ s : Fin N → Fin q, AEStronglyMeasurable (fun x ↦ f (x, s)) volume) :
    AEStronglyMeasurable f (manyBodyMeasure N q) := by
  have hpiece : ∀ s : Fin N → Fin q, AEStronglyMeasurable
      (fun p : ManyBodySpinConfig N q ↦ if p.2 = s then f (p.1, s) else (0 : E))
      (manyBodyMeasure N q) := fun s ↦ by
    have hg : AEStronglyMeasurable (fun p : ManyBodySpinConfig N q ↦ f (p.1, s))
        (manyBodyMeasure N q) := by
      rw [manyBodyMeasure_def]
      exact (hf s).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hmeas_set : MeasurableSet {p : ManyBodySpinConfig N q | p.2 = s} :=
      (measurableSet_singleton s).preimage measurable_snd
    exact (hg.indicator hmeas_set).congr (ae_of_all _ fun p ↦ by simp [Set.indicator])
  have hsum : ∀ S : Finset (Fin N → Fin q), AEStronglyMeasurable
      (fun p : ManyBodySpinConfig N q ↦ ∑ s ∈ S, if p.2 = s then f (p.1, s) else (0 : E))
      (manyBodyMeasure N q) := fun S ↦ by
    induction S using Finset.cons_induction with
    | empty => simpa using aestronglyMeasurable_const
    | cons s S hs ih =>
      exact ((hpiece s).add ih).congr
        (ae_of_all _ fun p ↦ by simp only [Finset.sum_cons, Pi.add_apply])
  refine (hsum Finset.univ).congr (ae_of_all _ fun p ↦ ?_)
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- A function on `ManyBodySpinConfig N q` is integrable whenever each spin slice is integrable on
`Config N`. -/
theorem integrable_manyBodyMeasure_of_forall {N q : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : ManyBodySpinConfig N q → E}
    (hf : ∀ s : Fin N → Fin q, Integrable (fun x ↦ f (x, s)) volume) :
    Integrable f (manyBodyMeasure N q) := by
  have hmeas : AEStronglyMeasurable f (manyBodyMeasure N q) :=
    aestronglyMeasurable_manyBodyMeasure fun s ↦ (hf s).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  change (∫⁻ p, ‖f p‖ₑ ∂manyBodyMeasure N q) < (∞ : ℝ≥0∞)
  rw [lintegral_manyBodyMeasure _ hmeas.eNorm]
  exact ENNReal.sum_lt_top.mpr fun s _ ↦ (hf s).hasFiniteIntegral

/-- A function on `ManyBodySpinConfig N q` lies in $L^2(\mu_{N,q})$ whenever each spin slice lies in
$L^2(\mathrm{Config}\, N)$. -/
theorem memLp_two_manyBodyMeasure_of_forall {N q : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : ManyBodySpinConfig N q → E}
    (hf : ∀ s : Fin N → Fin q, MemLp (fun x ↦ f (x, s)) 2 volume) :
    MemLp f 2 (manyBodyMeasure N q) := by
  have hmeas : AEStronglyMeasurable f (manyBodyMeasure N q) :=
    aestronglyMeasurable_manyBodyMeasure fun s ↦ (hf s).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  exact integrable_manyBodyMeasure_of_forall fun s ↦
    (memLp_two_iff_integrable_sq_norm (hf s).aestronglyMeasurable).mp (hf s)

/-- Every spin slice of an $L^2(\mu_{N,q})$ function lies in $L^2(\mathrm{Config}\, N)$. -/
theorem memLp_two_slice_of_manyBodyMeasure {N q : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : ManyBodySpinConfig N q → E} (hf : MemLp f 2 (manyBodyMeasure N q))
    (s : Fin N → Fin q) : MemLp (fun x ↦ f (x, s)) 2 volume := by
  have hm : AEStronglyMeasurable (fun x ↦ f (x, s)) volume :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_manyBodyMk s)
  rw [memLp_two_iff_integrable_sq_norm hm]
  have htot : Integrable (fun p ↦ ‖f p‖ ^ 2) (manyBodyMeasure N q) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  refine ⟨hm.norm.pow 2, ?_⟩
  change (∫⁻ x, ‖‖f (x, s)‖ ^ 2‖ₑ ∂volume) < (∞ : ℝ≥0∞)
  have hle : (∫⁻ x, ‖‖f (x, s)‖ ^ 2‖ₑ ∂volume) ≤
      ∫⁻ p, ‖‖f p‖ ^ 2‖ₑ ∂manyBodyMeasure N q := by
    rw [lintegral_manyBodyMeasure (fun p ↦ ‖‖f p‖ ^ 2‖ₑ) htot.aestronglyMeasurable.eNorm]
    exact Finset.single_le_sum (f := fun t ↦ ∫⁻ x, ‖‖f (x, t)‖ ^ 2‖ₑ ∂volume)
      (fun _ _ ↦ zero_le) (Finset.mem_univ s)
  exact lt_of_le_of_lt hle htot.hasFiniteIntegral

/-- Spin-sum decomposition of Bochner integrals against `manyBodyMeasure N q`. -/
theorem integral_manyBodyMeasure {N q : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ManyBodySpinConfig N q → E} (hf : Integrable f (manyBodyMeasure N q)) :
    ∫ p, f p ∂manyBodyMeasure N q =
      ∑ s : Fin N → Fin q, ∫ x : CoulombEigenfunction.Config N, f (x, s) ∂volume := by
  rw [manyBodyMeasure_def, integral_prod_symm f hf, integral_count]

/-! ### Unitary Permutation Action and Fermionic Antisymmetric Subspace -/

/-- Simultaneous permutation of particle positions and spin labels on `ManyBodySpinConfig N q`
induced by `π : Equiv.Perm (Fin N)`. -/
def permSpinConfig (N q : ℕ) (π : Equiv.Perm (Fin N)) :
    ManyBodySpinConfig N q → ManyBodySpinConfig N q :=
  fun p ↦ (CoulombEigenfunction.permConfig π p.1, p.2 ∘ π)

/-- Definitional unfolding of `LiebThirring.permSpinConfig`. -/
theorem permSpinConfig_def (N q : ℕ) (π : Equiv.Perm (Fin N)) (p : ManyBodySpinConfig N q) :
    permSpinConfig N q π p = (CoulombEigenfunction.permConfig π p.1, p.2 ∘ π) := by
  rw [permSpinConfig]

@[simp]
theorem permSpinConfig_apply (N q : ℕ) (π : Equiv.Perm (Fin N))
    (x : CoulombEigenfunction.Config N) (s : Fin N → Fin q) :
    permSpinConfig N q π (x, s) = (CoulombEigenfunction.permConfig π x, s ∘ π) := by
  rw [permSpinConfig]

private lemma measurePreserving_permSpin (N q : ℕ) (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun s : Fin N → Fin q ↦ s ∘ π) Measure.count Measure.count := by
  let e : (Fin N → Fin q) ≃ (Fin N → Fin q) :=
    { toFun := fun s ↦ s ∘ π
      invFun := fun s ↦ s ∘ π.symm
      left_inv := fun s ↦ by ext i; simp
      right_inv := fun s ↦ by ext i; simp }
  have hm : Measurable e := Measurable.of_eval fun i ↦ measurable_pi_apply (π i)
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  change Measure.map e Measure.count s = Measure.count s
  rw [Measure.map_apply hm hs, Measure.count_apply (hs.preimage hm), Measure.count_apply hs,
    ← e.image_symm_eq_preimage, e.symm.injective.encard_image]

/-- `permSpinConfig N q π` preserves `manyBodyMeasure N q`. -/
theorem measurePreserving_permSpinConfig (N q : ℕ) (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (permSpinConfig N q π) (manyBodyMeasure N q) (manyBodyMeasure N q) := by
  rw [manyBodyMeasure_def]
  exact (CoulombEigenfunction.measurePreserving_permConfig π).prod
    (measurePreserving_permSpin N q π)

/-- Contravariant composition law for `permSpinConfig`: `(σ * τ)` acts as `τ` after `σ`. -/
theorem permSpinConfig_mul (N q : ℕ) (σ τ : Equiv.Perm (Fin N))
    (p : ManyBodySpinConfig N q) :
    permSpinConfig N q (σ * τ) p = permSpinConfig N q τ (permSpinConfig N q σ p) := by
  rcases p with ⟨x, s⟩
  exact Prod.ext (CoulombEigenfunction.permConfig_mul σ τ x) rfl

@[simp]
theorem permSpinConfig_one (N q : ℕ) (p : ManyBodySpinConfig N q) :
    permSpinConfig N q 1 p = p := by
  rcases p with ⟨x, s⟩
  exact Prod.ext (CoulombEigenfunction.permConfig_one x) rfl

private lemma permSpinConfig_comp_inv (N q : ℕ) (π : Equiv.Perm (Fin N)) :
    permSpinConfig N q π ∘ permSpinConfig N q π⁻¹ = id := by
  ext p : 1
  dsimp only [Function.comp_apply, id_eq]
  rw [← permSpinConfig_mul, inv_mul_cancel, permSpinConfig_one]

/-- Unitary permutation representation on `ManyBodySpace N q` induced by the measure-preserving
equivalence `(x, s) ↦ (permConfig π x, s ∘ π)`. -/
def permManyBodyLIE (N q : ℕ) (π : Equiv.Perm (Fin N)) :
    ManyBodySpace N q ≃ₗᵢ[ℂ] ManyBodySpace N q :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ
    (measurePreserving_permSpinConfig N q π)
    (measurePreserving_permSpinConfig N q π⁻¹)
    (ae_of_all _ (congrFun (permSpinConfig_comp_inv N q π)))

/-- Almost-everywhere evaluation of `permManyBodyLIE N q π ψ`. -/
theorem coeFn_permManyBodyLIE (N q : ℕ) (π : Equiv.Perm (Fin N)) (ψ : ManyBodySpace N q) :
    ⇑(permManyBodyLIE N q π ψ) =ᵐ[manyBodyMeasure N q]
      fun p ↦ ψ (CoulombEigenfunction.permConfig π p.1, p.2 ∘ π) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    (measurePreserving_permSpinConfig N q π)
    (measurePreserving_permSpinConfig N q π⁻¹)
    (ae_of_all _ (congrFun (permSpinConfig_comp_inv N q π))) ψ

/-- The identity permutation acts trivially on `ManyBodySpace N q`. -/
@[simp]
theorem permManyBodyLIE_one (N q : ℕ) (ψ : ManyBodySpace N q) :
    permManyBodyLIE N q 1 ψ = ψ := by
  apply Lp.ext
  filter_upwards [coeFn_permManyBodyLIE N q 1 ψ] with p hp
  rw [hp, CoulombEigenfunction.permConfig_one]
  rfl

/-- Group action law for `permManyBodyLIE`: `U_{σ * τ} ψ = U_σ (U_τ ψ)`. -/
theorem permManyBodyLIE_mul (N q : ℕ) (σ τ : Equiv.Perm (Fin N)) (ψ : ManyBodySpace N q) :
    permManyBodyLIE N q (σ * τ) ψ = permManyBodyLIE N q σ (permManyBodyLIE N q τ ψ) := by
  have h1 := coeFn_permManyBodyLIE N q (σ * τ) ψ
  have h2 := coeFn_permManyBodyLIE N q σ (permManyBodyLIE N q τ ψ)
  have h3 : (fun p ↦ (permManyBodyLIE N q τ ψ) (permSpinConfig N q σ p)) =ᵐ[manyBodyMeasure N q]
      (fun p ↦ ψ (permSpinConfig N q τ (permSpinConfig N q σ p))) :=
    (measurePreserving_permSpinConfig N q σ).quasiMeasurePreserving.ae_eq_comp
      (coeFn_permManyBodyLIE N q τ ψ)
  apply Lp.ext
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
  rw [hp1, hp2]
  change ψ (permSpinConfig N q (σ * τ) p) = (permManyBodyLIE N q τ ψ) (permSpinConfig N q σ p)
  rw [permSpinConfig_mul]
  exact hp3.symm

/-- Inverse law for `permManyBodyLIE`: `(permManyBodyLIE N q π).symm = permManyBodyLIE N q π⁻¹`. -/
theorem permManyBodyLIE_symm (N q : ℕ) (π : Equiv.Perm (Fin N)) :
    (permManyBodyLIE N q π).symm = permManyBodyLIE N q π⁻¹ := by
  ext ψ : 1
  apply (permManyBodyLIE N q π).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← permManyBodyLIE_mul, mul_inv_cancel,
    permManyBodyLIE_one]

/-- The antisymmetric (fermionic) closed subspace
$\bigwedge_{n=1}^N L^2(\mathbb{R}^3 \times \mathrm{Fin}\, q; \mathbb{C})$ inside
`ManyBodySpace N q`. -/
def AntisymmetricSubspace (N q : ℕ) : Submodule ℂ (ManyBodySpace N q) :=
  ⨅ π : Equiv.Perm (Fin N),
    LinearMap.ker
      ((permManyBodyLIE N q π).toLinearIsometry.toContinuousLinearMap -
        ((Equiv.Perm.sign π : ℤ) : ℂ) • 1).toLinearMap

/-- Membership in `AntisymmetricSubspace N q` is equivalent to antisymmetry under every particle
permutation `π : Equiv.Perm (Fin N)`. -/
@[simp, grind =]
theorem mem_antisymmetricSubspace_iff {N q : ℕ} {ψ : ManyBodySpace N q} :
    ψ ∈ AntisymmetricSubspace N q ↔
      ∀ π : Equiv.Perm (Fin N),
        permManyBodyLIE N q π ψ = ((Equiv.Perm.sign π : ℤ) : ℂ) • ψ := by
  simp [AntisymmetricSubspace, Submodule.mem_iInf, sub_eq_zero]

/-- The antisymmetric $N$-fermion ($q$-spin) Hilbert space, realized as the subtype of
`AntisymmetricSubspace N q`. -/
abbrev AntisymmetricSpace (N q : ℕ) : Type := AntisymmetricSubspace N q

/-- `AntisymmetricSubspace N q` is a closed subspace of `ManyBodySpace N q`. -/
theorem isClosed_antisymmetricSubspace (N q : ℕ) :
    IsClosed (AntisymmetricSubspace N q : Set (ManyBodySpace N q)) := by
  rw [AntisymmetricSubspace, Submodule.coe_iInf]
  refine isClosed_iInter fun π ↦ ?_
  let L : ManyBodySpace N q →L[ℂ] ManyBodySpace N q :=
    (permManyBodyLIE N q π).toLinearIsometry.toContinuousLinearMap -
      ((Equiv.Perm.sign π : ℤ) : ℂ) • 1
  change IsClosed (L ⁻¹' {(0 : ManyBodySpace N q)})
  exact isClosed_singleton.preimage L.continuous

/-- `AntisymmetricSpace N q` is a complete Hilbert space. -/
instance instCompleteSpaceAntisymmetricSpace (N q : ℕ) :
    CompleteSpace (AntisymmetricSpace N q) :=
  (isClosed_antisymmetricSubspace N q).isComplete.completeSpace_coe

/-! ### Orthogonal Antisymmetrizer Projection and Non-Degeneracy -/

/-- The orthogonal antisymmetrizer continuous linear projection on `ManyBodySpace N q`:
$$P_{\mathrm{anti}} = \frac{1}{N!} \sum_{\pi \in S_N} \mathrm{sgn}(\pi)\, U_\pi.$$ -/
def antisymmetrizeCLM (N q : ℕ) : ManyBodySpace N q →L[ℂ] ManyBodySpace N q :=
  ((Nat.factorial N : ℂ)⁻¹) •
    ∑ π : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign π : ℤ) : ℂ) •
        (permManyBodyLIE N q π).toLinearIsometry.toContinuousLinearMap

/-- Definitional unfolding of `LiebThirring.antisymmetrizeCLM`. -/
theorem antisymmetrizeCLM_def (N q : ℕ) :
    antisymmetrizeCLM N q =
      ((Nat.factorial N : ℂ)⁻¹) •
        ∑ π : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign π : ℤ) : ℂ) •
            (permManyBodyLIE N q π).toLinearIsometry.toContinuousLinearMap := by
  rw [antisymmetrizeCLM]

private lemma sign_cast_sq {N : ℕ} (π : Equiv.Perm (Fin N)) :
    ((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

private lemma norm_sign_cast {N : ℕ} (π : Equiv.Perm (Fin N)) :
    ‖((Equiv.Perm.sign π : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

/-- Every image of `antisymmetrizeCLM N q` lies in `AntisymmetricSubspace N q`. -/
theorem antisymmetrizeCLM_mem {N q : ℕ} (ψ : ManyBodySpace N q) :
    antisymmetrizeCLM N q ψ ∈ AntisymmetricSubspace N q := by
  rw [mem_antisymmetricSubspace_iff]
  intro σ
  rw [antisymmetrizeCLM_def, smul_apply, sum_apply, map_smul, map_sum]
  have hsum :
      (∑ π : Equiv.Perm (Fin N),
          permManyBodyLIE N q σ
            ((((Equiv.Perm.sign π : ℤ) : ℂ) •
              (permManyBodyLIE N q π).toLinearIsometry.toContinuousLinearMap) ψ)) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) •
          ∑ τ : Equiv.Perm (Fin N),
            (((Equiv.Perm.sign τ : ℤ) : ℂ) •
              (permManyBodyLIE N q τ).toLinearIsometry.toContinuousLinearMap) ψ := by
    rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft σ⁻¹)]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [smul_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, map_smul]
    change ((Equiv.Perm.sign (σ⁻¹ * τ) : ℤ) : ℂ) •
        permManyBodyLIE N q σ (permManyBodyLIE N q (σ⁻¹ * τ) ψ) = _
    rw [← permManyBodyLIE_mul, mul_inv_cancel_left, map_mul, Equiv.Perm.sign_inv,
      Units.val_mul, Int.cast_mul, smul_smul]
  rw [hsum, smul_comm]

/-- `antisymmetrizeCLM N q` acts as the identity on `AntisymmetricSubspace N q`. -/
theorem antisymmetrizeCLM_eq_self {N q : ℕ} {ψ : ManyBodySpace N q}
    (hψ : ψ ∈ AntisymmetricSubspace N q) :
    antisymmetrizeCLM N q ψ = ψ := by
  rw [mem_antisymmetricSubspace_iff] at hψ
  rw [antisymmetrizeCLM_def, smul_apply, sum_apply]
  have hterm : ∀ π : Equiv.Perm (Fin N),
      (((Equiv.Perm.sign π : ℤ) : ℂ) •
        (permManyBodyLIE N q π).toLinearIsometry.toContinuousLinearMap) ψ = ψ := fun π ↦ by
    simp only [smul_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, hψ π, smul_smul, sign_cast_sq, one_smul]
  have hne : (Nat.factorial N : ℂ) ≠ 0 :=
    (Nat.cast_ne_zero (R := ℂ)).mpr (Nat.factorial_ne_zero N)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- `antisymmetrizeCLM N q` is a self-adjoint bounded operator on `ManyBodySpace N q`. -/
theorem isSelfAdjoint_antisymmetrizeCLM (N q : ℕ) :
    IsSelfAdjoint (antisymmetrizeCLM N q) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  ext1 v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  rw [antisymmetrizeCLM_def, smul_apply, sum_apply, smul_apply, sum_apply,
    inner_smul_left, inner_smul_right, inner_sum, sum_inner]
  have hfac : starRingEnd ℂ ((Nat.factorial N : ℂ)⁻¹) = ((Nat.factorial N : ℂ)⁻¹) := by
    simp
  rw [hfac]
  congr 1
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin N)))]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp only [Equiv.inv_apply, smul_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    inner_smul_left, inner_smul_right, Equiv.Perm.sign_inv]
  have hsgn : starRingEnd ℂ ((Equiv.Perm.sign π : ℤ) : ℂ) = ((Equiv.Perm.sign π : ℤ) : ℂ) := by
    simp
  rw [hsgn]
  congr 1
  rw [← permManyBodyLIE_symm, ← (permManyBodyLIE N q π).inner_map_map
    ((permManyBodyLIE N q π).symm u) v, LinearIsometryEquiv.apply_symm_apply]

/-- `antisymmetrizeCLM N q` is a contraction: `‖antisymmetrizeCLM N q ψ‖ ≤ ‖ψ‖`. -/
theorem norm_antisymmetrizeCLM_apply_le {N q : ℕ} (ψ : ManyBodySpace N q) :
    ‖antisymmetrizeCLM N q ψ‖ ≤ ‖ψ‖ := by
  rw [antisymmetrizeCLM_def, smul_apply, sum_apply, norm_smul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  have hterm : ∀ π : Equiv.Perm (Fin N),
      ‖(((Equiv.Perm.sign π : ℤ) : ℂ) •
        (permManyBodyLIE N q π).toLinearIsometry.toContinuousLinearMap) ψ‖ = ‖ψ‖ := fun π ↦ by
    simp only [smul_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, norm_smul, norm_sign_cast, one_mul,
      LinearIsometryEquiv.norm_map]
  have hne : (Nat.factorial N : ℝ) ≠ 0 :=
    (Nat.cast_ne_zero (R := ℝ)).mpr (Nat.factorial_ne_zero N)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  exact le_rfl

private lemma continuous_sum_apply {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommMonoid Y] [ContinuousAdd Y] (S : Finset ι) {f : ι → X → Y}
    (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ S, f i x) := by
  induction S using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a S ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a S)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma continuous_prod_apply {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CommMonoid Y] [ContinuousMul Y] (S : Finset ι) {f : ι → X → Y}
    (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ S, f i x) := by
  induction S using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a S ha ih =>
    simp_rw [Finset.prod_cons]
    exact (hf a (Finset.mem_cons_self a S)).mul
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- The vacuum ($N = 0$) antisymmetric space `AntisymmetricSpace 0 q` is nontrivial for every
$q \in \mathbb{N}$. -/
theorem nontrivial_antisymmetricSpace_zero (q : ℕ) :
    Nontrivial (AntisymmetricSpace 0 q) := by
  let Φ : ManyBodySpinConfig 0 q → ℂ := fun _ ↦ 1
  have hΦ_cpt : ∀ s : Fin 0 → Fin q, HasCompactSupport (fun x ↦ Φ (x, s)) := fun _ ↦
    HasCompactSupport.intro (isCompact_closedBall (0 : CoulombEigenfunction.Config 0) 1)
      fun x hx ↦ False.elim (hx (by simp [Subsingleton.elim x 0]))
  have hΦ_lp : MemLp Φ 2 (manyBodyMeasure 0 q) :=
    memLp_two_manyBodyMeasure_of_forall fun s ↦
      continuous_const.memLp_of_hasCompactSupport (hΦ_cpt s)
  have hmem : hΦ_lp.toLp Φ ∈ AntisymmetricSubspace 0 q := by
    rw [mem_antisymmetricSubspace_iff]
    intro σ
    rw [Subsingleton.elim σ 1, permManyBodyLIE_one, Equiv.Perm.sign_one, Units.val_one,
      Int.cast_one, one_smul]
  refine ⟨⟨⟨hΦ_lp.toLp Φ, hmem⟩, 0, fun hzero ↦ ?_⟩⟩
  have hae0 : Φ =ᵐ[manyBodyMeasure 0 q] 0 := by
    have h0 : hΦ_lp.toLp Φ = 0 := congrArg Subtype.val hzero
    exact hΦ_lp.coeFn_toLp.symm.trans (h0 ▸ Lp.coeFn_zero ℂ 2 (manyBodyMeasure 0 q))
  have hae_s0 : (fun x : CoulombEigenfunction.Config 0 ↦ Φ (x, Fin.elim0)) =ᵐ[volume]
      (fun _ ↦ (0 : ℂ)) :=
    (ae_manyBodyMeasure_iff.mp hae0) Fin.elim0
  have heq0 := continuous_const.ae_eq_iff_eq volume continuous_const |>.mp hae_s0
  exact one_ne_zero (congrFun heq0 0)

/-- For `q ≥ 1`, the $N$-fermion antisymmetric space `AntisymmetricSpace N q` is nontrivial. -/
theorem nontrivial_antisymmetricSpace (N : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    Nontrivial (AntisymmetricSpace N q) := by
  let s₀ : Fin N → Fin q := fun _ ↦ ⟨0, hq⟩
  let center : Fin N → EuclideanSpace ℝ (Fin 3) := fun k ↦ EuclideanSpace.single 0 (k : ℝ)
  let x₀ : CoulombEigenfunction.Config N := WithLp.toLp 2 center
  let bump : Fin N → ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
    fun _ ↦ ⟨1 / 6, 1 / 3, by norm_num, by norm_num⟩
  let χ : Fin N → EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun k y ↦ ((bump k (y - center k) : ℝ) : ℂ)
  have hχ_cd : ∀ k, ContDiff ℝ ∞ (χ k) := fun k ↦
    Complex.ofRealCLM.contDiff.comp ((bump k).contDiff.comp (contDiff_id.sub contDiff_const))
  have hχ_self : ∀ k, χ k (center k) = 1 := fun k ↦ by
    simp only [χ, sub_self]
    norm_cast
    exact (bump k).one_of_mem_closedBall (mem_closedBall_self (by norm_num))
  have hχ_ne : ∀ {j k : Fin N}, j ≠ k → χ k (center j) = 0 := fun {j k} hjk ↦ by
    simp only [χ, Complex.ofReal_eq_zero]
    by_contra hne
    have hmem : center j - center k ∈ Function.support (bump k) := hne
    rw [(bump k).support_eq, mem_ball_zero_iff] at hmem
    change ‖center j - center k‖ < 1 / 3 at hmem
    have hge1 : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
      have hne_nat : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hjk
      rcases lt_or_gt_of_ne hne_nat with hlt | hgt
      · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hc0 : ∀ i : Fin N, center i (0 : Fin 3) = (i : ℝ) := fun i ↦ by
      simp [center, EuclideanSpace.single]
    have hcoord : |(j : ℝ) - (k : ℝ)| ≤ ‖center j - center k‖ := by
      simpa [hc0] using PiLp.norm_apply_le (center j - center k) (0 : Fin 3)
    linarith
  let Φ₀ : ManyBodySpinConfig N q → ℂ :=
    fun p ↦ if p.2 = s₀ then ∏ k : Fin N, χ k (p.1 k) else 0
  let Φ : ManyBodySpinConfig N q → ℂ :=
    fun p ↦ ∑ π : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign π : ℤ) : ℂ) * Φ₀ (permSpinConfig N q π p)
  have hΦ_cont : ∀ s : Fin N → Fin q, Continuous (fun x ↦ Φ (x, s)) := fun s ↦ by
    refine continuous_sum_apply Finset.univ fun π _ ↦ continuous_const.mul ?_
    dsimp only [Φ₀]
    simp_rw [permSpinConfig_apply]
    by_cases hs : (s ∘ π) = s₀
    · simp only [hs, ↓reduceIte]
      exact continuous_prod_apply Finset.univ fun k _ ↦
        (hχ_cd k).continuous.comp
          ((PiLp.continuous_apply 2 _ k).comp (CoulombEigenfunction.permConfig π).continuous)
    · simp only [hs, ↓reduceIte]
      exact continuous_const
  have hΦ_cpt : ∀ s : Fin N → Fin q, HasCompactSupport (fun x ↦ Φ (x, s)) := fun s ↦ by
    let C : ℝ := (∑ i : Fin N, ‖center i‖) + 1
    have hC_pos : 0 < C := by
      have : 0 ≤ ∑ i : Fin N, ‖center i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    refine HasCompactSupport.intro
      (isCompact_closedBall (0 : CoulombEigenfunction.Config N) ((N : ℝ) * C)) fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exfalso
      simp [Subsingleton.elim x 0] at hx
    · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      dsimp only [Φ]
      refine Finset.sum_eq_zero fun π _ ↦ ?_
      rw [permSpinConfig_apply]
      dsimp only [Φ₀]
      by_cases hs : (s ∘ π) = s₀
      · simp only [hs, ↓reduceIte]
        have hex : ∃ k : Fin N, C < ‖x (π k)‖ := by
          by_contra hall
          push Not at hall
          have hsum_sq : ‖x‖ ^ 2 ≤ ((N : ℝ) * C) ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]
            calc ∑ j : Fin N, ‖x j‖ ^ 2
                = ∑ k : Fin N, ‖x (π k)‖ ^ 2 := (Equiv.sum_comp π (fun j ↦ ‖x j‖ ^ 2)).symm
              _ ≤ ∑ _k : Fin N, C ^ 2 :=
                  Finset.sum_le_sum fun k _ ↦ sq_le_sq'
                    (by linarith [norm_nonneg (x (π k))]) (hall k)
              _ = (N : ℝ) * C ^ 2 := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              _ ≤ ((N : ℝ) * C) ^ 2 := by nlinarith
          have hNC_nn : 0 ≤ (N : ℝ) * C := by positivity
          nlinarith [norm_nonneg x]
        obtain ⟨k, hk⟩ := hex
        have hck : ‖center k‖ + 1 ≤ C := by
          have : ‖center k‖ ≤ ∑ i : Fin N, ‖center i‖ :=
            Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)
          linarith
        have hprod0 : (∏ j : Fin N, χ j (CoulombEigenfunction.permConfig π x j)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
          simp only [CoulombEigenfunction.permConfig_apply, χ, Complex.ofReal_eq_zero]
          by_contra hsupp
          have hmem : x (π k) - center k ∈ Function.support (bump k) := hsupp
          rw [(bump k).support_eq, mem_ball_zero_iff] at hmem
          change ‖x (π k) - center k‖ < 1 / 3 at hmem
          have htri : ‖x (π k)‖ ≤ ‖center k‖ + ‖x (π k) - center k‖ :=
            norm_le_insert' (x (π k)) (center k)
          linarith
        rw [hprod0, mul_zero]
      · simp only [hs, ↓reduceIte, mul_zero]
  have hΦ_lp : MemLp Φ 2 (manyBodyMeasure N q) :=
    memLp_two_manyBodyMeasure_of_forall fun s ↦ (hΦ_cont s).memLp_of_hasCompactSupport (hΦ_cpt s)
  have hΦ_val : Φ (x₀, s₀) = 1 := by
    dsimp only [Φ]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin N))]
    · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, permSpinConfig_one,
        Φ₀, ↓reduceIte]
      exact Finset.prod_eq_one fun k _ ↦ hχ_self k
    · intro π _ hπ1
      have hex : ∃ k : Fin N, π k ≠ k := by
        by_contra hall
        push Not at hall
        exact hπ1 (Equiv.ext hall)
      obtain ⟨k, hk⟩ := hex
      rw [permSpinConfig_apply]
      dsimp only [Φ₀]
      split_ifs
      · rw [Finset.prod_eq_zero (Finset.mem_univ k), mul_zero]
        simpa [x₀] using hχ_ne hk
      · rw [mul_zero]
    · simp
  have hΦ_anti : ∀ σ : Equiv.Perm (Fin N), ∀ p : ManyBodySpinConfig N q,
      Φ (permSpinConfig N q σ p) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * Φ p := fun σ p ↦ by
    dsimp only [Φ]
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft σ⁻¹)]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    change ((Equiv.Perm.sign (σ⁻¹ * τ) : ℤ) : ℂ) *
        Φ₀ (permSpinConfig N q (σ⁻¹ * τ) (permSpinConfig N q σ p)) = _
    rw [← permSpinConfig_mul, mul_inv_cancel_left, map_mul, Equiv.Perm.sign_inv,
      Units.val_mul, Int.cast_mul, mul_assoc]
  have hmem : hΦ_lp.toLp Φ ∈ AntisymmetricSubspace N q := by
    rw [mem_antisymmetricSubspace_iff]
    intro σ
    apply Lp.ext
    filter_upwards [coeFn_permManyBodyLIE N q σ (hΦ_lp.toLp Φ),
      (measurePreserving_permSpinConfig N q σ).quasiMeasurePreserving.ae_eq_comp
        hΦ_lp.coeFn_toLp,
      Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ) : ℂ) (hΦ_lp.toLp Φ),
      hΦ_lp.coeFn_toLp] with p hp1 hp2 hp3 hp4
    dsimp only [Function.comp_apply] at hp2
    rw [hp1]
    change (hΦ_lp.toLp Φ) (permSpinConfig N q σ p) = _
    rw [hp2, hΦ_anti σ p, hp3, Pi.smul_apply, hp4, smul_eq_mul]
  refine ⟨⟨⟨hΦ_lp.toLp Φ, hmem⟩, 0, fun hzero ↦ ?_⟩⟩
  have hae0 : Φ =ᵐ[manyBodyMeasure N q] 0 := by
    have h0 : hΦ_lp.toLp Φ = 0 := congrArg Subtype.val hzero
    exact hΦ_lp.coeFn_toLp.symm.trans (h0 ▸ Lp.coeFn_zero ℂ 2 (manyBodyMeasure N q))
  have hae_s0 : (fun x ↦ Φ (x, s₀)) =ᵐ[volume] (fun _ ↦ (0 : ℂ)) :=
    (ae_manyBodyMeasure_iff.mp hae0) s₀
  have heq0 := (hΦ_cont s₀).ae_eq_iff_eq volume continuous_const |>.mp hae_s0
  have hval0 : Φ (x₀, s₀) = 0 := congrFun heq0 x₀
  exact one_ne_zero (hΦ_val.symm.trans hval0)

end LiebThirring

end
