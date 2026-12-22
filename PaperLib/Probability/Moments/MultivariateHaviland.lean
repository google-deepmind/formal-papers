/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Regular
public import TauCeti.Topology.Algebra.PointTopology.Functoriality
public import TauCeti.Topology.Algebra.PointTopology.Separation

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Multivariate Riesz–Haviland Theorem and Compactness of Representing Measures

This module establishes the classical multivariate Riesz–Haviland theorem on closed subsets of
$\mathbb{R}^d$, its extension to character spaces of finitely generated commutative real algebras,
and weak-topology compactness and functoriality of the sets of representing Radon measures.

## Main declarations

* `MvPolynomial.posCone`, `AlgHom.posCone`: positivity cones of polynomials and algebra elements
  nonnegative on a subset of $\mathbb{R}^\sigma$ or
  $X(A) = \mathrm{Hom}_{\mathrm{Alg}_{\mathbb{R}}}(A, \mathbb{R})$, with closure invariance,
  antitonicity, subalgebra pullback, and polynomial homeomorphism bridges.
* `ProbabilityTheory.IsMvMomentMeasure`, `ProbabilityTheory.exists_isMvMomentMeasure_iff`:
  the classical multivariate Riesz–Haviland theorem for any `[Finite σ]` and closed
  $K \subseteq \mathbb{R}^\sigma$, proved via Marcel Riesz's positive cone extension theorem
  (`riesz_extension`) and the Riesz–Markov–Kakutani representation theorem
  (`RealRMK.rieszMeasure`).
* `ProbabilityTheory.IsCharRepresentingRadonMeasure`,
  `ProbabilityTheory.exists_isCharRepresentingRadonMeasure_iff`: the Riesz–Haviland theorem on
  character spaces of finitely generated commutative real algebras (`Algebra.FiniteType ℝ A`),
  equipped with `TauCeti.PointTopology` and its Borel $\sigma$-algebra `borel (A →ₐ[ℝ] ℝ)`.
* `ProbabilityTheory.charRepresentingFiniteMeasureSet`,
  `ProbabilityTheory.isCompact_charRepresentingFiniteMeasureSet`,
  `ProbabilityTheory.charRepresentingPushforward`: compactness in `FiniteMeasure (A →ₐ[ℝ] ℝ)`
  (via Prokhorov's theorem `TauCeti.isCompact_closure_of_isTightMeasureSet_of_mass_le`, Portmanteau,
  and uniform polynomial-tail control) and continuous pushforward along algebra homomorphisms.

## References

* E. K. Haviland, *On the momentum problem for distribution functions in more than one dimension*,
  Amer. J. Math. 57 (1935), 562–568; 58 (1936), 164–168.
* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer (2017),
  Theorems 1.12 and 1.19.
* M. Ghasemi, S. Kuhlmann, M. Marshall, *Application of Jacobi's representation theorem to locally
  multiplicatively convex topological $\mathbb{R}$-algebras*, J. Funct. Anal. 266 (2014), 1041–1049.
-/

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped CompactlySupported ENNReal NNReal TauCeti.PointTopology

/-! ## Positivity cones on polynomial and character spaces -/

namespace MvPolynomial

variable {σ : Type*}

/-- The positivity cone of multivariate real polynomials that are pointwise nonnegative on
$K \subseteq \mathbb{R}^\sigma$:
$\mathrm{Pos}_{\mathbb{R}[X]}(K) = \{p : \forall x \in K,\, p(x) \ge 0\}$. -/
def posCone (K : Set (σ → ℝ)) : Set (MvPolynomial σ ℝ) :=
  {p | ∀ x ∈ K, 0 ≤ MvPolynomial.eval x p}

/-- Definitional unfolding of `MvPolynomial.posCone`. -/
lemma posCone_def (K : Set (σ → ℝ)) :
    posCone K = {p | ∀ x ∈ K, 0 ≤ MvPolynomial.eval x p} := rfl

/-- Membership in `MvPolynomial.posCone K` is pointwise nonnegativity on $K$. -/
@[simp, grind =]
theorem mem_posCone_iff {K : Set (σ → ℝ)} {p : MvPolynomial σ ℝ} :
    p ∈ posCone K ↔ ∀ x ∈ K, 0 ≤ MvPolynomial.eval x p := Iff.rfl

/-- `MvPolynomial.posCone` is antitone with respect to set inclusion. -/
theorem posCone_anti {K₁ K₂ : Set (σ → ℝ)} (h : K₁ ⊆ K₂) :
    posCone K₂ ⊆ posCone K₁ := fun _ hp x hx ↦ hp x (h hx)

/-- `MvPolynomial.posCone` is invariant under topological closure. -/
@[simp]
theorem posCone_closure (K : Set (σ → ℝ)) :
    posCone (closure K) = posCone K := by
  ext p
  simp only [mem_posCone_iff]
  refine ⟨fun h x hx ↦ h x (subset_closure hx), fun h x hx ↦ ?_⟩
  have hclosed : IsClosed {y : σ → ℝ | 0 ≤ MvPolynomial.eval y p} :=
    isClosed_le continuous_const p.continuous_eval
  exact closure_minimal (fun y hy ↦ h y hy) hclosed hx

/-- Zero lies in `MvPolynomial.posCone K`. -/
theorem zero_mem_posCone (K : Set (σ → ℝ)) : (0 : MvPolynomial σ ℝ) ∈ posCone K := by
  simp

/-- One lies in `MvPolynomial.posCone K`. -/
theorem one_mem_posCone (K : Set (σ → ℝ)) : (1 : MvPolynomial σ ℝ) ∈ posCone K := by
  simp

/-- `MvPolynomial.posCone K` is closed under addition. -/
theorem add_mem_posCone {K : Set (σ → ℝ)} {p q : MvPolynomial σ ℝ}
    (hp : p ∈ posCone K) (hq : q ∈ posCone K) : p + q ∈ posCone K := fun x hx ↦ by
  rw [map_add]; exact add_nonneg (hp x hx) (hq x hx)

/-- `MvPolynomial.posCone K` is closed under multiplication by nonnegative real scalars. -/
theorem smul_mem_posCone {K : Set (σ → ℝ)} {c : ℝ} (hc : 0 ≤ c) {p : MvPolynomial σ ℝ}
    (hp : p ∈ posCone K) : c • p ∈ posCone K := fun x hx ↦ by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  exact mul_nonneg hc (hp x hx)

/-- `MvPolynomial.posCone K` is closed under multiplication. -/
theorem mul_mem_posCone {K : Set (σ → ℝ)} {p q : MvPolynomial σ ℝ}
    (hp : p ∈ posCone K) (hq : q ∈ posCone K) : p * q ∈ posCone K := fun x hx ↦ by
  rw [map_mul]; exact mul_nonneg (hp x hx) (hq x hx)

/-- Every square lies in `MvPolynomial.posCone K`. -/
theorem sq_mem_posCone (K : Set (σ → ℝ)) (p : MvPolynomial σ ℝ) : p ^ 2 ∈ posCone K :=
  fun x _ ↦ by rw [map_pow]; exact sq_nonneg _

/-- `MvPolynomial.posCone K` is a convex cone in `MvPolynomial σ ℝ`. -/
theorem posCone_convex (K : Set (σ → ℝ)) : Convex ℝ (posCone K) :=
  fun _ hp _ hq _ _ ha hb _ ↦ add_mem_posCone (smul_mem_posCone ha hp) (smul_mem_posCone hb hq)

end MvPolynomial

namespace AlgHom

variable {A B : Type*} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]

/-- The positivity cone of algebra elements whose Gelfand transform $\alpha \mapsto \alpha(a)$
is nonnegative on $K \subseteq (A \to_{\mathrm{Alg}_{\mathbb{R}}} \mathbb{R})$:
$\mathrm{Pos}_A(K) = \{a \in A : \forall \alpha \in K,\, \alpha(a) \ge 0\}$. -/
def posCone (K : Set (A →ₐ[ℝ] ℝ)) : Set A :=
  {a | ∀ α ∈ K, 0 ≤ α a}

/-- Definitional unfolding of `AlgHom.posCone`. -/
lemma posCone_def (K : Set (A →ₐ[ℝ] ℝ)) :
    posCone K = {a | ∀ α ∈ K, 0 ≤ α a} := rfl

/-- Membership in `AlgHom.posCone K` is pointwise nonnegativity on $K$. -/
@[simp, grind =]
theorem mem_posCone_iff {K : Set (A →ₐ[ℝ] ℝ)} {a : A} :
    a ∈ posCone K ↔ ∀ α ∈ K, 0 ≤ α a := Iff.rfl

/-- `AlgHom.posCone` is antitone with respect to set inclusion. -/
theorem posCone_anti {K₁ K₂ : Set (A →ₐ[ℝ] ℝ)} (h : K₁ ⊆ K₂) :
    posCone K₂ ⊆ posCone K₁ := fun _ ha α hα ↦ ha α (h hα)

/-- `AlgHom.posCone` is invariant under closure in `TauCeti.PointTopology`. -/
@[simp]
theorem posCone_closure (K : Set (A →ₐ[ℝ] ℝ)) :
    posCone (closure K) = posCone K := by
  ext a
  simp only [mem_posCone_iff]
  refine ⟨fun h α hα ↦ h α (subset_closure hα), fun h α hα ↦ ?_⟩
  have hclosed : IsClosed {γ : A →ₐ[ℝ] ℝ | 0 ≤ γ a} :=
    isClosed_le continuous_const (TauCeti.PointTopology.continuous_eval a)
  exact closure_minimal (fun γ hγ ↦ h γ hγ) hclosed hα

/-- Zero lies in `AlgHom.posCone K`. -/
theorem zero_mem_posCone (K : Set (A →ₐ[ℝ] ℝ)) : (0 : A) ∈ posCone K := by simp

/-- One lies in `AlgHom.posCone K`. -/
theorem one_mem_posCone (K : Set (A →ₐ[ℝ] ℝ)) : (1 : A) ∈ posCone K := by simp

/-- `AlgHom.posCone K` is closed under addition. -/
theorem add_mem_posCone {K : Set (A →ₐ[ℝ] ℝ)} {a b : A}
    (ha : a ∈ posCone K) (hb : b ∈ posCone K) : a + b ∈ posCone K := fun α hα ↦ by
  rw [map_add]; exact add_nonneg (ha α hα) (hb α hα)

/-- `AlgHom.posCone K` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_posCone {K : Set (A →ₐ[ℝ] ℝ)} {c : ℝ} (hc : 0 ≤ c) {a : A}
    (ha : a ∈ posCone K) : c • a ∈ posCone K := fun α hα ↦ by
  rw [map_smul, smul_eq_mul]; exact mul_nonneg hc (ha α hα)

/-- `AlgHom.posCone K` is closed under multiplication. -/
theorem mul_mem_posCone {K : Set (A →ₐ[ℝ] ℝ)} {a b : A}
    (ha : a ∈ posCone K) (hb : b ∈ posCone K) : a * b ∈ posCone K := fun α hα ↦ by
  rw [map_mul]; exact mul_nonneg (ha α hα) (hb α hα)

/-- Every square lies in `AlgHom.posCone K`. -/
theorem sq_mem_posCone (K : Set (A →ₐ[ℝ] ℝ)) (a : A) : a ^ 2 ∈ posCone K :=
  fun α _ ↦ by rw [map_pow]; exact sq_nonneg _

/-- Pullback of `AlgHom.posCone` along an algebra homomorphism $\varphi : B \to_{\mathrm{Alg}} A$:
$\varphi^{-1}(\mathrm{Pos}_A(K)) = \mathrm{Pos}_B((\cdot \circ \varphi) '' K)$. -/
theorem preimage_posCone_eq (φ : B →ₐ[ℝ] A) (K : Set (A →ₐ[ℝ] ℝ)) :
    φ ⁻¹' posCone K = posCone ((fun α : A →ₐ[ℝ] ℝ ↦ α.comp φ) '' K) := by
  ext b
  simp only [mem_preimage, mem_posCone_iff, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, AlgHom.comp_apply]

/-- Bridge between `AlgHom.posCone` on `MvPolynomial σ ℝ` and `MvPolynomial.posCone` via
`TauCeti.PointTopology.mvPolynomialHomeomorph`. -/
theorem posCone_mvPolynomial_eq {σ : Type*} (K : Set (MvPolynomial σ ℝ →ₐ[ℝ] ℝ)) :
    posCone K =
      MvPolynomial.posCone ((TauCeti.PointTopology.mvPolynomialHomeomorph ℝ ℝ σ) '' K) := by
  ext p
  simp only [mem_posCone_iff, MvPolynomial.mem_posCone_iff, mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun α _ ↦ ?_
  have heq : MvPolynomial.eval (TauCeti.PointTopology.mvPolynomialHomeomorph ℝ ℝ σ α) p = α p := by
    have h1 := congrArg (fun (f : MvPolynomial σ ℝ →ₐ[ℝ] ℝ) ↦ f p)
      ((TauCeti.PointTopology.mvPolynomialHomeomorph ℝ ℝ σ).symm_apply_apply α)
    rw [TauCeti.PointTopology.mvPolynomialHomeomorph_symm_apply] at h1
    exact h1
  rw [heq]

/-- Pullback of `AlgHom.posCone` along `MvPolynomial.aeval g : MvPolynomial σ ℝ →ₐ[ℝ] A`. -/
theorem preimage_aeval_posCone_eq {σ : Type*} (g : σ → A) (K : Set (A →ₐ[ℝ] ℝ)) :
    (MvPolynomial.aeval (R := ℝ) g) ⁻¹' posCone K =
      MvPolynomial.posCone ((fun (α : A →ₐ[ℝ] ℝ) (i : σ) ↦ α (g i)) '' K) := by
  ext p
  simp only [mem_preimage, mem_posCone_iff, MvPolynomial.mem_posCone_iff, mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun α _ ↦ ?_
  have heq : α (MvPolynomial.aeval g p) = MvPolynomial.eval (fun i ↦ α (g i)) p :=
    MvPolynomial.comp_aeval_apply (f := g) (φ := α) p
  rw [heq]

end AlgHom

/-! ## Classical multivariate Riesz–Haviland theorem -/

namespace ProbabilityTheory

section ClassicalHaviland

variable {σ : Type*}

/-- A Borel measure $\mu$ on $\mathbb{R}^\sigma$ is a $K$-representing multivariate moment measure
for a real linear functional $L : \mathbb{R}[X_i : i \in \sigma] \to_{\mathbb{R}} \mathbb{R}$ if
$\mu$ is a regular, inner-regular, finite Borel measure supported on $K$ ($\mu(K^c) = 0$) such that
every polynomial is $\mu$-integrable with $L(p) = \int p(x)\,d\mu(x)$. -/
def IsMvMomentMeasure (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (K : Set (σ → ℝ))
    (μ : Measure (σ → ℝ)) : Prop :=
  μ.Regular ∧ μ.InnerRegular ∧ IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧
    ∀ p : MvPolynomial σ ℝ,
      Integrable (fun x : σ → ℝ ↦ MvPolynomial.eval x p) μ ∧
        L p = ∫ x : σ → ℝ, MvPolynomial.eval x p ∂μ

/-- Definitional unfolding of `IsMvMomentMeasure`. -/
lemma isMvMomentMeasure_def (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (K : Set (σ → ℝ))
    (μ : Measure (σ → ℝ)) :
    IsMvMomentMeasure L K μ ↔
      μ.Regular ∧ μ.InnerRegular ∧ IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧
        ∀ p : MvPolynomial σ ℝ,
          Integrable (fun x : σ → ℝ ↦ MvPolynomial.eval x p) μ ∧
            L p = ∫ x : σ → ℝ, MvPolynomial.eval x p ∂μ := Iff.rfl

/-- Characterization of `IsMvMomentMeasure`. -/
@[simp, grind =]
theorem isMvMomentMeasure_iff (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (K : Set (σ → ℝ))
    (μ : Measure (σ → ℝ)) :
    IsMvMomentMeasure L K μ ↔
      μ.Regular ∧ μ.InnerRegular ∧ IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧
        ∀ p : MvPolynomial σ ℝ,
          Integrable (fun x : σ → ℝ ↦ MvPolynomial.eval x p) μ ∧
            L p = ∫ x : σ → ℝ, MvPolynomial.eval x p ∂μ := Iff.rfl

/-- Any linear functional represented by a $K$-moment measure is nonnegative on
`MvPolynomial.posCone K`. -/
theorem IsMvMomentMeasure.nonneg_of_mem_posCone {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {K : Set (σ → ℝ)} {μ : Measure (σ → ℝ)} (hμ : IsMvMomentMeasure L K μ)
    {p : MvPolynomial σ ℝ} (hp : p ∈ MvPolynomial.posCone K) : 0 ≤ L p := by
  rcases hμ with ⟨_, _, _, hKc, hrep⟩
  rw [(hrep p).2]
  refine integral_nonneg_of_ae (ae_iff.mpr ?_)
  exact measure_mono_null (t := Kᶜ) (fun x hx hxK ↦ hx (hp x hxK)) hKc

/-- The radial polynomial $W = 1 + \sum_{i \in \sigma} X_i^2 \in \mathbb{R}[X]$. -/
private noncomputable def radialPoly (σ : Type*) [Fintype σ] : MvPolynomial σ ℝ :=
  1 + ∑ i : σ, (MvPolynomial.X i) ^ 2

section FiniteDimProof

variable [Fintype σ]

private lemma eval_radialPoly (x : σ → ℝ) :
    MvPolynomial.eval x (radialPoly σ) = 1 + ∑ i : σ, (x i) ^ 2 := by
  simp [radialPoly]

private lemma one_le_eval_radialPoly (x : σ → ℝ) :
    1 ≤ MvPolynomial.eval x (radialPoly σ) := by
  rw [eval_radialPoly]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (x i)]

private lemma eval_radialPoly_pos (x : σ → ℝ) :
    0 < MvPolynomial.eval x (radialPoly σ) :=
  lt_of_lt_of_le zero_lt_one (one_le_eval_radialPoly x)

private lemma abs_le_eval_radialPoly (x : σ → ℝ) (i : σ) :
    |x i| ≤ MvPolynomial.eval x (radialPoly σ) := by
  have hsq : |x i| ^ 2 ≤ MvPolynomial.eval x (radialPoly σ) := by
    rw [sq_abs, eval_radialPoly]
    have hle : (x i) ^ 2 ≤ ∑ j : σ, (x j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
    linarith
  rcases le_or_gt |x i| 1 with h1 | h1
  · exact h1.trans (one_le_eval_radialPoly x)
  · exact (by nlinarith : |x i| ≤ |x i| ^ 2).trans hsq

private lemma eval_radialPoly_pow_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (x : σ → ℝ) :
    (MvPolynomial.eval x (radialPoly σ)) ^ d₁ ≤ (MvPolynomial.eval x (radialPoly σ)) ^ d₂ :=
  pow_le_pow_right₀ (one_le_eval_radialPoly x) h

private lemma exists_radial_bound_mvPolynomial (p : MvPolynomial σ ℝ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ x : σ → ℝ, |MvPolynomial.eval x p| ≤ C * (MvPolynomial.eval x (radialPoly σ)) ^ d := by
  refine ⟨p.totalDegree, ∑ m ∈ p.support, |p.coeff m|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun x ↦ ?_⟩
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hprod_eq : ∏ i : σ, x i ^ m i = ∏ i ∈ m.support, x i ^ m i :=
    (Finset.prod_subset (Finset.subset_univ m.support) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]).symm
  rw [hprod_eq]
  have hprod : |∏ i ∈ m.support, (x i) ^ (m i)| ≤
      (MvPolynomial.eval x (radialPoly σ)) ^ (∑ i ∈ m.support, m i) := by
    rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
    gcongr with i _
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_eval_radialPoly x i) (m i)
  have hdeg : ∑ i ∈ m.support, m i ≤ p.totalDegree :=
    Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hm
  exact hprod.trans (eval_radialPoly_pow_mono hdeg x)

/-- Subspace of continuous functions on $K \subseteq \mathbb{R}^\sigma$ dominated in absolute value
by a power of the radial weight $W(x) = 1 + \sum_i x_i^2$. -/
private def mvPolyGrowthCont (K : Set (σ → ℝ)) : Submodule ℝ (K → ℝ) where
  carrier := {f | Continuous f ∧ ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ x : K, |f x| ≤ C * (MvPolynomial.eval x.val (radialPoly σ)) ^ d}
  zero_mem' := ⟨continuous_const, 0, 0, le_rfl, fun _ ↦ by simp⟩
  add_mem' {f g} hf hg := by
    rcases hf with ⟨hfc, df, Cf, hCf, hfb⟩
    rcases hg with ⟨hgc, dg, Cg, hCg, hgb⟩
    refine ⟨hfc.add hgc, max df dg, Cf + Cg, by positivity, fun x ↦ ?_⟩
    have h1 := (hfb x).trans (mul_le_mul_of_nonneg_left
      (eval_radialPoly_pow_mono (le_max_left df dg) x.val) hCf)
    have h2 := (hgb x).trans (mul_le_mul_of_nonneg_left
      (eval_radialPoly_pow_mono (le_max_right df dg) x.val) hCg)
    simp only [Pi.add_apply]; linarith [abs_add_le (f x) (g x)]
  smul_mem' c {f} hf := by
    rcases hf with ⟨hfc, d, Cf, hCf, hfb⟩
    refine ⟨continuous_const.mul hfc, d, |c| * Cf, by positivity, fun x ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hfb x) (abs_nonneg c)

private noncomputable def mvPolyToGrowth (K : Set (σ → ℝ)) :
    MvPolynomial σ ℝ →ₗ[ℝ] mvPolyGrowthCont K where
  toFun p := ⟨fun x : K ↦ MvPolynomial.eval x.val p, p.continuous_eval.comp continuous_subtypeVal,
    let ⟨d, C, hC, hb⟩ := exists_radial_bound_mvPolynomial p
    ⟨d, C, hC, fun x ↦ hb x.val⟩⟩
  map_add' p q := by ext x; simp
  map_smul' c p := by rw [RingHom.id_apply]; ext x; simp

private noncomputable def mvCompactToGrowth (K : Set (σ → ℝ)) :
    C_c(K, ℝ) →ₗ[ℝ] mvPolyGrowthCont K where
  toFun φ := ⟨fun x : K ↦ φ x, φ.continuous, 0, ‖φ.toBoundedContinuousFunction‖, norm_nonneg _,
    fun x ↦ by
      simp only [pow_zero, mul_one]
      simpa [Real.norm_eq_abs] using φ.toBoundedContinuousFunction.norm_coe_le_norm x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Positive linear extension of $L$ from $\mathbb{R}[X]$ (modulo polynomials vanishing on $K$)
to `mvPolyGrowthCont K` via Marcel Riesz's positive cone extension theorem (`riesz_extension`). -/
private lemma exists_positive_extension_mvPolyGrowthCont (K : Set (σ → ℝ))
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hL : ∀ p ∈ MvPolynomial.posCone K, 0 ≤ L p) :
    ∃ Λ : mvPolyGrowthCont K →ₗ[ℝ] ℝ,
      (∀ p : MvPolynomial σ ℝ, Λ (mvPolyToGrowth K p) = L p) ∧
        ∀ {f g : mvPolyGrowthCont K}, (∀ x : K, f.val x ≤ g.val x) → Λ f ≤ Λ g := by
  let P : PointedCone ℝ (mvPolyGrowthCont K) :=
    { carrier := {f | ∀ x : K, 0 ≤ f.val x}
      zero_mem' := fun _ ↦ le_rfl
      add_mem' := fun hf hg x ↦ add_nonneg (hf x) (hg x)
      smul_mem' := fun c _ hf x ↦ mul_nonneg c.val_nonneg (hf x) }
  have hker : LinearMap.ker (mvPolyToGrowth K) ≤ LinearMap.ker L := fun p hp ↦ by
    rw [LinearMap.mem_ker] at hp ⊢
    have h0 : ∀ x ∈ K, MvPolynomial.eval x p = 0 := fun x hx ↦ by
      simpa [mvPolyToGrowth] using congrFun (congrArg Subtype.val hp) ⟨x, hx⟩
    have hpos : 0 ≤ L p := hL p fun x hx ↦ (h0 x hx).ge
    have hneg : 0 ≤ L (-p) := hL (-p) fun x hx ↦ by simp [h0 x hx]
    rw [map_neg] at hneg; linarith
  let L_range : LinearMap.range (mvPolyToGrowth K) →ₗ[ℝ] ℝ :=
    (Submodule.liftQ (LinearMap.ker (mvPolyToGrowth K)) L hker).comp
      (mvPolyToGrowth K).quotKerEquivRange.symm.toLinearMap
  have hL_range_apply (p : MvPolynomial σ ℝ) :
      L_range ⟨mvPolyToGrowth K p, LinearMap.mem_range_self _ p⟩ = L p := by
    have h1 : (mvPolyToGrowth K).quotKerEquivRange.symm
        ⟨mvPolyToGrowth K p, LinearMap.mem_range_self _ p⟩ = Submodule.Quotient.mk p :=
      (mvPolyToGrowth K).quotKerEquivRange.injective (by simp)
    simp [L_range, h1]
  let f_pmap : mvPolyGrowthCont K →ₗ.[ℝ] ℝ := ⟨LinearMap.range (mvPolyToGrowth K), L_range⟩
  have hf_nonneg : ∀ x : f_pmap.domain, (x : mvPolyGrowthCont K) ∈ P → 0 ≤ f_pmap x := by
    rintro ⟨_, p, rfl⟩ hx
    rw [show f_pmap ⟨mvPolyToGrowth K p, LinearMap.mem_range_self _ p⟩ = L p from hL_range_apply p]
    exact hL p fun u hu ↦ hx ⟨u, hu⟩
  have hf_dense : ∀ y : mvPolyGrowthCont K,
      ∃ x : f_pmap.domain, (x : mvPolyGrowthCont K) + y ∈ P := fun y ↦ by
    rcases y.property.2 with ⟨d, C, _, hyb⟩
    let q : MvPolynomial σ ℝ := MvPolynomial.C C * (radialPoly σ) ^ d
    refine ⟨⟨mvPolyToGrowth K q, LinearMap.mem_range_self _ q⟩, fun x ↦ ?_⟩
    change 0 ≤ MvPolynomial.eval x.val q + y.val x
    rw [show MvPolynomial.eval x.val q =
      C * (MvPolynomial.eval x.val (radialPoly σ)) ^ d by simp [q]]
    linarith [(abs_le.mp (hyb x)).1]
  obtain ⟨Λ, hΛ_eq, hΛ_pos⟩ := riesz_extension P f_pmap hf_nonneg hf_dense
  refine ⟨Λ, fun p ↦ (hΛ_eq ⟨mvPolyToGrowth K p, LinearMap.mem_range_self _ p⟩).trans
    (hL_range_apply p), fun {f g} hle ↦ ?_⟩
  rw [← sub_nonneg, ← map_sub]
  exact hΛ_pos (g - f) fun x ↦ sub_nonneg.mpr (hle x)

/-- Radial tent cutoff $\chi_n(x) = \max(0, \min(1, n + 2 - W(x)))$ on $\mathbb{R}^\sigma$. -/
private noncomputable def radialTent (n : ℕ) (x : σ → ℝ) : ℝ :=
  max 0 (min 1 ((n : ℝ) + 2 - MvPolynomial.eval x (radialPoly σ)))

private lemma continuous_radialTent (n : ℕ) : Continuous (radialTent (σ := σ) n) :=
  continuous_const.max
    (continuous_const.min (continuous_const.sub (radialPoly σ).continuous_eval))

private lemma radialTent_nonneg (n : ℕ) (x : σ → ℝ) : 0 ≤ radialTent n x := le_max_left _ _

private lemma radialTent_le_one (n : ℕ) (x : σ → ℝ) : radialTent n x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma radialTent_eq_one (n : ℕ) {x : σ → ℝ}
    (hx : MvPolynomial.eval x (radialPoly σ) ≤ (n : ℝ) + 1) : radialTent n x = 1 := by
  dsimp only [radialTent]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma radialTent_eq_zero (n : ℕ) {x : σ → ℝ}
    (hx : (n : ℝ) + 2 < MvPolynomial.eval x (radialPoly σ)) : radialTent n x = 0 :=
  max_eq_left (min_le_of_right_le (by linarith))

private lemma isCompact_sublevel_radialPoly (R : ℝ) :
    IsCompact {x : σ → ℝ | MvPolynomial.eval x (radialPoly σ) ≤ R} := by
  have hsub : {x : σ → ℝ | MvPolynomial.eval x (radialPoly σ) ≤ R} ⊆
      Set.pi Set.univ fun _ : σ ↦ Set.Icc (-|R|) |R| := fun x hx i _ ↦
    abs_le.mp ((abs_le_eval_radialPoly x i).trans (hx.trans (le_abs_self R)))
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_le (radialPoly σ).continuous_eval continuous_const) hsub

private noncomputable def radialCutoffPoly {K : Set (σ → ℝ)} (hK : IsClosed K)
    (n : ℕ) (p : MvPolynomial σ ℝ) : C_c(K, ℝ) :=
  ⟨⟨fun x : K ↦ radialTent n x.val * MvPolynomial.eval x.val p,
    ((continuous_radialTent n).comp continuous_subtypeVal).mul
      (p.continuous_eval.comp continuous_subtypeVal)⟩, by
    let B : Set K := Subtype.val ⁻¹' {x : σ → ℝ | MvPolynomial.eval x (radialPoly σ) ≤ (n : ℝ) + 2}
    have hB : IsCompact B :=
      hK.isClosedEmbedding_subtypeVal.isCompact_preimage
        (isCompact_sublevel_radialPoly ((n : ℝ) + 2))
    refine HasCompactSupport.of_support_subset_isCompact hB fun x hx ↦ ?_
    by_contra hx_out; apply hx
    simp [radialTent_eq_zero n (by simpa [B] using hx_out)]⟩

private lemma abs_sub_radialTent_mul_le (n : ℕ) (x : σ → ℝ) {v C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (hb : |v| ≤ C * (MvPolynomial.eval x (radialPoly σ)) ^ d) :
    |v - radialTent n x * v| ≤
      (C / ((n : ℝ) + 1)) * (MvPolynomial.eval x (radialPoly σ)) ^ (d + 1) := by
  have hW_pos : 0 < MvPolynomial.eval x (radialPoly σ) := eval_radialPoly_pos x
  rcases le_or_gt (MvPolynomial.eval x (radialPoly σ)) ((n : ℝ) + 1) with hx | hx
  · rw [radialTent_eq_one n hx, one_mul, sub_self, abs_zero]
    exact mul_nonneg (div_nonneg hC (by positivity)) (pow_nonneg hW_pos.le _)
  · rw [show v - radialTent n x * v = (1 - radialTent n x) * v by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (radialTent_le_one n x))]
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : (1 - radialTent n x) * |v| ≤ |v| :=
      mul_le_of_le_one_left (abs_nonneg _) (sub_le_self 1 (radialTent_nonneg n x))
    have h2 : |v| * ((n : ℝ) + 1) ≤ C * (MvPolynomial.eval x (radialPoly σ)) ^ (d + 1) := by
      calc |v| * ((n : ℝ) + 1)
        _ ≤ (C * (MvPolynomial.eval x (radialPoly σ)) ^ d) * MvPolynomial.eval x (radialPoly σ) :=
            mul_le_mul hb hx.le hn_pos.le (mul_nonneg hC (pow_nonneg hW_pos.le d))
        _ = C * (MvPolynomial.eval x (radialPoly σ)) ^ (d + 1) := by rw [pow_succ, mul_assoc]
    calc (1 - radialTent n x) * |v|
      _ ≤ |v| := h1
      _ ≤ (C * (MvPolynomial.eval x (radialPoly σ)) ^ (d + 1)) / ((n : ℝ) + 1) :=
          (le_div_iff₀ hn_pos).mpr h2
      _ = (C / ((n : ℝ) + 1)) * (MvPolynomial.eval x (radialPoly σ)) ^ (d + 1) := by ring

private lemma tendsto_radialTent_mul (x : σ → ℝ) (v : ℝ) :
    Tendsto (fun n : ℕ ↦ radialTent n x * v) atTop (𝓝 v) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_ge_atTop (Nat.ceil (MvPolynomial.eval x (radialPoly σ)))] with n hn
    have hle : MvPolynomial.eval x (radialPoly σ) ≤ (n : ℝ) + 1 := by
      linarith [Nat.le_ceil (MvPolynomial.eval x (radialPoly σ)),
        show (Nat.ceil (MvPolynomial.eval x (radialPoly σ)) : ℝ) ≤ n from Nat.cast_le.mpr hn]
    rw [radialTent_eq_one n hle, one_mul]

private lemma tendsto_const_div_add_one_zero (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have hrw : (fun n : ℕ ↦ c / ((n : ℝ) + 1)) = fun n : ℕ ↦ c * (1 / ((n : ℝ) + 1)) := by
    ext n; rw [mul_one_div]
  rw [hrw, ← mul_zero c]
  exact tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat

end FiniteDimProof

/-- **Classical Multivariate Riesz–Haviland Theorem**: for any finite index type $\sigma$, any
closed subset $K \subseteq \mathbb{R}^\sigma$, and any real linear functional
$L : \mathbb{R}[X_i : i \in \sigma] \to_{\mathbb{R}} \mathbb{R}$, there exists a regular
inner-regular finite Borel measure $\mu$ on $\mathbb{R}^\sigma$ supported on $K$ representing $L$
if and only if $L(p) \ge 0$ for all $p \in \mathrm{Pos}_{\mathbb{R}[X]}(K)$. -/
theorem exists_isMvMomentMeasure_iff [Finite σ] {K : Set (σ → ℝ)} (hK : IsClosed K)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    (∃ μ : Measure (σ → ℝ), IsMvMomentMeasure L K μ) ↔
      ∀ p ∈ MvPolynomial.posCone K, 0 ≤ L p := by
  refine ⟨fun ⟨_, hμ⟩ _ hp ↦ hμ.nonneg_of_mem_posCone hp, fun hL ↦ ?_⟩
  cases nonempty_fintype σ
  have : LocallyCompactSpace K := hK.isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨Λ, hΛ_poly, hΛ_mono⟩ := exists_positive_extension_mvPolyGrowthCont K hL
  let Λ_cc : C_c(K, ℝ) →ₚ[ℝ] ℝ :=
    { toFun φ := Λ (mvCompactToGrowth K φ)
      map_add' φ ψ := by rw [map_add, map_add]
      map_smul' c φ := by
        rw [RingHom.id_apply]; exact (Λ.comp (mvCompactToGrowth K)).map_smul c φ
      monotone' _ _ hle := hΛ_mono hle }
  let μK : Measure K := RealRMK.rieszMeasure Λ_cc
  have hW_int : ∀ d : ℕ,
      Integrable (fun x : K ↦ (MvPolynomial.eval x.val (radialPoly σ)) ^ d) μK := by
    intro d
    let q : MvPolynomial σ ℝ := (radialPoly σ) ^ d
    have hlint_n (n : ℕ) :
        ∫⁻ x : K, ENNReal.ofReal (radialCutoffPoly hK n q x) ∂μK ≤ ENNReal.ofReal (L q) := by
      have hint_n : Integrable (radialCutoffPoly hK n q) μK :=
        (radialCutoffPoly hK n q).continuous.integrable_of_hasCompactSupport
          (radialCutoffPoly hK n q).hasCompactSupport
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n (ae_of_all _ fun x ↦
        mul_nonneg (radialTent_nonneg n x.val)
          (by rw [map_pow]; exact pow_nonneg (eval_radialPoly_pos x.val).le d))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [RealRMK.integral_rieszMeasure Λ_cc (radialCutoffPoly hK n q)]
      refine (hΛ_mono (g := mvPolyToGrowth K q) fun x ↦ ?_).trans_eq (hΛ_poly q)
      exact mul_le_of_le_one_left
        (by rw [map_pow]; exact pow_nonneg (eval_radialPoly_pos x.val).le d)
        (radialTent_le_one n x.val)
    have hliminf (x : K) : ENNReal.ofReal ((MvPolynomial.eval x.val (radialPoly σ)) ^ d) =
        atTop.liminf fun n : ℕ ↦ ENNReal.ofReal (radialCutoffPoly hK n q x) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (by simpa [radialCutoffPoly, q] using
          tendsto_radialTent_mul x.val ((MvPolynomial.eval x.val
            (radialPoly σ)) ^ d))).liminf_eq.symm
    have hlint_le :
        ∫⁻ x : K, ENNReal.ofReal ((MvPolynomial.eval x.val (radialPoly σ)) ^ d) ∂μK ≤
          ENNReal.ofReal (L q) :=
      (lintegral_congr hliminf).trans_le
        ((lintegral_liminf_le fun n ↦
          (radialCutoffPoly hK n q).continuous.measurable.ennreal_ofReal).trans
          (liminf_le_of_frequently_le' (Frequently.of_forall hlint_n)))
    refine ⟨(((radialPoly σ).continuous_eval.comp
      continuous_subtypeVal).pow d).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm,
      show (fun x : K ↦ ‖(MvPolynomial.eval x.val (radialPoly σ)) ^ d‖ₑ) =
          fun x : K ↦ ENNReal.ofReal ((MvPolynomial.eval x.val (radialPoly σ)) ^ d) from
        funext fun x ↦ Real.eNorm_eq_ofReal (pow_nonneg (eval_radialPoly_pos x.val).le d)]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hμK_fin : IsFiniteMeasure μK :=
    ⟨by have h := (hW_int 0).2; rw [hasFiniteIntegral_iff_eNorm] at h; simpa using h⟩
  have hμK_poly (p : MvPolynomial σ ℝ) :
      Integrable (fun x : K ↦ MvPolynomial.eval x.val p) μK ∧
        L p = ∫ x : K, MvPolynomial.eval x.val p ∂μK := by
    obtain ⟨d, C, hC, hb⟩ := exists_radial_bound_mvPolynomial p
    have hint : Integrable (fun x : K ↦ MvPolynomial.eval x.val p) μK :=
      ((hW_int d).const_mul C).mono'
        (p.continuous_eval.comp continuous_subtypeVal).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hb x.val)
    refine ⟨hint, ?_⟩
    have htend_int : Tendsto (fun n : ℕ ↦ ∫ x : K, radialCutoffPoly hK n p x ∂μK) atTop
        (𝓝 (∫ x : K, MvPolynomial.eval x.val p ∂μK)) :=
      tendsto_integral_of_dominated_convergence (fun x : K ↦ ‖MvPolynomial.eval x.val p‖)
        (fun n ↦ (radialCutoffPoly hK n p).continuous.aestronglyMeasurable) hint.norm
        (fun n ↦ ae_of_all _ fun x ↦ by
          change ‖radialTent n x.val * MvPolynomial.eval x.val p‖ ≤ ‖MvPolynomial.eval x.val p‖
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (radialTent_nonneg n x.val)]
          exact mul_le_of_le_one_left (abs_nonneg _) (radialTent_le_one n x.val))
        (ae_of_all _ fun x ↦ tendsto_radialTent_mul x.val (MvPolynomial.eval x.val p))
    have herr_bnd (n : ℕ) : |L p - ∫ x : K, radialCutoffPoly hK n p x ∂μK| ≤
        (C * L ((radialPoly σ) ^ (d + 1))) / ((n : ℝ) + 1) := by
      rw [RealRMK.integral_rieszMeasure Λ_cc (radialCutoffPoly hK n p)]
      let rem := mvPolyToGrowth K p - mvCompactToGrowth K (radialCutoffPoly hK n p)
      let maj := (C / ((n : ℝ) + 1)) • mvPolyToGrowth K ((radialPoly σ) ^ (d + 1))
      have hbd (x : K) : |rem.val x| ≤ maj.val x := by
        simpa [rem, maj, mvPolyToGrowth, mvCompactToGrowth, radialCutoffPoly] using
          abs_sub_radialTent_mul_le n x.val hC (hb x.val)
      have hupper : Λ rem ≤ Λ maj := hΛ_mono fun x ↦ (le_abs_self _).trans (hbd x)
      have hlower : -Λ maj ≤ Λ rem := by
        rw [← map_neg]; exact hΛ_mono fun x ↦ neg_le_of_abs_le (hbd x)
      have hrem_eq : Λ rem = L p - Λ_cc (radialCutoffPoly hK n p) := by
        change Λ (mvPolyToGrowth K p - mvCompactToGrowth K (radialCutoffPoly hK n p)) = _
        rw [map_sub, hΛ_poly]; rfl
      have hmaj_eq : Λ maj = (C * L ((radialPoly σ) ^ (d + 1))) / ((n : ℝ) + 1) := by
        dsimp only [maj]; rw [map_smul, hΛ_poly, smul_eq_mul]; ring
      rw [hrem_eq, hmaj_eq] at hupper hlower
      exact abs_le.mpr ⟨hlower, hupper⟩
    have htend_Lp :
        Tendsto (fun n : ℕ ↦ ∫ x : K, radialCutoffPoly hK n p x ∂μK) atTop (𝓝 (L p)) := by
      have hsub :
          Tendsto (fun n : ℕ ↦ L p - ∫ x : K, radialCutoffPoly hK n p x ∂μK) atTop (𝓝 0) :=
        squeeze_zero_norm (fun n ↦ by rw [Real.norm_eq_abs]; exact herr_bnd n)
          (tendsto_const_div_add_one_zero _)
      simpa using (tendsto_const_nhds (x := L p)).sub hsub
    exact tendsto_nhds_unique htend_Lp htend_int
  let μ : Measure (σ → ℝ) := μK.map Subtype.val
  have : IsFiniteMeasure μ := Measure.isFiniteMeasure_map μK Subtype.val
  have hμ_inner : μ.InnerRegular := Measure.InnerRegular.map_of_continuous continuous_subtypeVal
  have hμ_Kc : μ Kᶜ = 0 := by
    rw [Measure.map_apply continuous_subtypeVal.measurable hK.isOpen_compl.measurableSet]; simp
  refine ⟨μ, inferInstance, hμ_inner, inferInstance, hμ_Kc, fun p ↦ ?_⟩
  have hme := hK.isClosedEmbedding_subtypeVal.measurableEmbedding
  refine ⟨(hme.integrable_map_iff (g := fun x : σ → ℝ ↦ MvPolynomial.eval x p)).mpr
    (hμK_poly p).1, ?_⟩
  rw [integral_map continuous_subtypeVal.aemeasurable p.continuous_eval.aestronglyMeasurable]
  exact (hμK_poly p).2

end ClassicalHaviland

/-! ## Character-space Riesz–Haviland theorem for finitely generated real algebras -/

section CharacterHaviland

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- A Borel measure $\mu$ on the character space $X(A) = \mathrm{Hom}(A, \mathbb{R})$ (with
`TauCeti.PointTopology` and its Borel $\sigma$-algebra `borel (A →ₐ[ℝ] ℝ)`) is a $K$-representing
Radon measure for $L : A \to_{\mathbb{R}} \mathbb{R}$ if $\mu$ is regular, inner-regular, finite,
supported on $K$ ($\mu(K^c) = 0$), and satisfies $L(a) = \int \alpha(a)\,d\mu(\alpha)$ with
$\alpha \mapsto \alpha(a)$ integrable for all $a \in A$. -/
def IsCharRepresentingRadonMeasure (L : A →ₗ[ℝ] ℝ) (K : Set (A →ₐ[ℝ] ℝ))
    (μ : @Measure (A →ₐ[ℝ] ℝ) (borel (A →ₐ[ℝ] ℝ))) : Prop :=
  let : MeasurableSpace (A →ₐ[ℝ] ℝ) := borel (A →ₐ[ℝ] ℝ)
  μ.Regular ∧ μ.InnerRegular ∧ IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧
    ∀ a : A, Integrable (fun α : A →ₐ[ℝ] ℝ ↦ α a) μ ∧ L a = ∫ α : A →ₐ[ℝ] ℝ, α a ∂μ

/-- Definitional unfolding of `IsCharRepresentingRadonMeasure`. -/
lemma isCharRepresentingRadonMeasure_def (L : A →ₗ[ℝ] ℝ) (K : Set (A →ₐ[ℝ] ℝ))
    (μ : @Measure (A →ₐ[ℝ] ℝ) (borel (A →ₐ[ℝ] ℝ))) :
    IsCharRepresentingRadonMeasure L K μ ↔
      let : MeasurableSpace (A →ₐ[ℝ] ℝ) := borel (A →ₐ[ℝ] ℝ)
      μ.Regular ∧ μ.InnerRegular ∧ IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧
        ∀ a : A, Integrable (fun α : A →ₐ[ℝ] ℝ ↦ α a) μ ∧
          L a = ∫ α : A →ₐ[ℝ] ℝ, α a ∂μ :=
  Iff.rfl

/-- Characterization of `IsCharRepresentingRadonMeasure` on `borel (A →ₐ[ℝ] ℝ)`. -/
@[simp, grind =]
theorem isCharRepresentingRadonMeasure_iff (L : A →ₗ[ℝ] ℝ) (K : Set (A →ₐ[ℝ] ℝ))
    (μ : @Measure (A →ₐ[ℝ] ℝ) (borel (A →ₐ[ℝ] ℝ))) :
    IsCharRepresentingRadonMeasure L K μ ↔
      let : MeasurableSpace (A →ₐ[ℝ] ℝ) := borel (A →ₐ[ℝ] ℝ)
      μ.Regular ∧ μ.InnerRegular ∧ IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧
        ∀ a : A, Integrable (fun α : A →ₐ[ℝ] ℝ ↦ α a) μ ∧
          L a = ∫ α : A →ₐ[ℝ] ℝ, α a ∂μ :=
  Iff.rfl

/-- Any linear functional represented by a $K$-representing Radon measure is nonnegative on
`AlgHom.posCone K`. -/
theorem IsCharRepresentingRadonMeasure.nonneg_of_mem_posCone {L : A →ₗ[ℝ] ℝ}
    {K : Set (A →ₐ[ℝ] ℝ)} {μ : @Measure (A →ₐ[ℝ] ℝ) (borel (A →ₐ[ℝ] ℝ))}
    (hμ : IsCharRepresentingRadonMeasure L K μ) {a : A} (ha : a ∈ AlgHom.posCone K) :
    0 ≤ L a := by
  let : MeasurableSpace (A →ₐ[ℝ] ℝ) := borel (A →ₐ[ℝ] ℝ)
  rcases hμ with ⟨_, _, _, hKc, hrep⟩
  rw [(hrep a).2]
  refine integral_nonneg_of_ae (ae_iff.mpr ?_)
  exact measure_mono_null (t := Kᶜ) (fun α hα hαK ↦ hα (ha α hαK)) hKc

/-- **Finitely generated character Riesz–Haviland theorem**: for any finitely generated commutative
real algebra $A$ (`Algebra.FiniteType ℝ A`), any closed subset $K \subseteq X(A)$ in
`TauCeti.PointTopology`, and any linear functional $L : A \to_{\mathbb{R}} \mathbb{R}$, there
exists a $K$-representing Radon Borel measure on $X(A)$ for $L$ if and only if
$L(a) \ge 0$ for all $a \in \mathrm{Pos}_A(K)$. -/
theorem exists_isCharRepresentingRadonMeasure_iff [Algebra.FiniteType ℝ A]
    {K : Set (A →ₐ[ℝ] ℝ)} (hK : IsClosed K) (L : A →ₗ[ℝ] ℝ) :
    (∃ μ : @Measure (A →ₐ[ℝ] ℝ) (borel (A →ₐ[ℝ] ℝ)),
      IsCharRepresentingRadonMeasure L K μ) ↔
      ∀ a ∈ AlgHom.posCone K, 0 ≤ L a := by
  refine ⟨fun ⟨_, hμ⟩ _ ha ↦ hμ.nonneg_of_mem_posCone ha, fun hL ↦ ?_⟩
  let : MeasurableSpace (A →ₐ[ℝ] ℝ) := borel (A →ₐ[ℝ] ℝ)
  have : BorelSpace (A →ₐ[ℝ] ℝ) := ⟨rfl⟩
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℝ) (A := A)
  let g : s → A := Subtype.val
  have hg : Algebra.adjoin ℝ (Set.range g) = ⊤ := by simpa [g] using hs
  let ι : (A →ₐ[ℝ] ℝ) → (s → ℝ) := fun α i ↦ α (g i)
  have hι : IsClosedEmbedding ι := TauCeti.PointTopology.isClosedEmbedding_eval_generators hg
  let L' : MvPolynomial s ℝ →ₗ[ℝ] ℝ := L.comp (MvPolynomial.aeval (R := ℝ) g).toLinearMap
  have hL' : ∀ p ∈ MvPolynomial.posCone (ι '' K), 0 ≤ L' p := fun p hp ↦
    hL (MvPolynomial.aeval g p) (by rwa [← Set.mem_preimage, AlgHom.preimage_aeval_posCone_eq])
  obtain ⟨ν, _, hν_inner, _, hν_Kc, hν_rep⟩ :=
    (exists_isMvMomentMeasure_iff (hι.isClosedMap K hK) L').mpr hL'
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := ℝ) g) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, hg]
  have hι_range_compl : ν (Set.range ι)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (Set.image_subset_range ι K)) hν_Kc
  have hme_ι : MeasurableEmbedding ι := hι.measurableEmbedding
  let μ : Measure (A →ₐ[ℝ] ℝ) := ν.comap ι
  have hmap_μ : μ.map ι = ν := by
    rw [hme_ι.map_comap]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hι_range_compl)
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by rw [hme_ι.comap_apply, Set.image_univ]; exact measure_lt_top ν _⟩
  have hμ_inner : μ.InnerRegular :=
    ⟨hν_inner.innerRegular.comap hme_ι (fun _ ht ↦ hme_ι.measurableSet_image.mpr ht)
      (fun _ _ hC ↦ hι.isCompact_preimage hC)⟩
  have hμ_Kc : μ Kᶜ = 0 := by
    rw [hme_ι.comap_apply]
    refine measure_mono_null (fun x hx ↦ ?_) hν_Kc
    rcases hx with ⟨α, hαK, rfl⟩
    rintro ⟨β, hβK, hαβ⟩
    exact hαK ((hι.injective hαβ) ▸ hβK)
  refine ⟨μ, inferInstance, hμ_inner, hμ_fin, hμ_Kc, fun a ↦ ?_⟩
  obtain ⟨p, rfl⟩ := hsurj a
  have hcomp_eval : (fun α : A →ₐ[ℝ] ℝ ↦ α (MvPolynomial.aeval g p)) =
      (fun x : s → ℝ ↦ MvPolynomial.eval x p) ∘ ι :=
    funext fun α ↦ MvPolynomial.comp_aeval_apply (f := g) (φ := α) p
  refine ⟨by rw [hcomp_eval, ← hme_ι.integrable_map_iff, hmap_μ]; exact (hν_rep p).1, ?_⟩
  calc L (MvPolynomial.aeval g p)
    _ = ∫ x : s → ℝ, MvPolynomial.eval x p ∂(μ.map ι) := by rw [hmap_μ]; exact (hν_rep p).2
    _ = ∫ α : A →ₐ[ℝ] ℝ, α (MvPolynomial.aeval g p) ∂μ := by
        rw [integral_map hι.continuous.aemeasurable p.continuous_eval.aestronglyMeasurable,
          hcomp_eval]; rfl

end CharacterHaviland

/-! ## Compactness and functoriality of representing Radon measures -/

section CompactnessAndFunctoriality

variable {A B : Type*} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]

/-- The set of finite Borel measures on $X(A)$ (in `FiniteMeasure (A →ₐ[ℝ] ℝ)` with the weak
convergence topology) whose underlying measure is a $K$-representing Radon measure for $L$. -/
def charRepresentingFiniteMeasureSet [MeasurableSpace (A →ₐ[ℝ] ℝ)]
    (L : A →ₗ[ℝ] ℝ) (K : Set (A →ₐ[ℝ] ℝ)) : Set (FiniteMeasure (A →ₐ[ℝ] ℝ)) :=
  {μ : FiniteMeasure (A →ₐ[ℝ] ℝ) |
    (μ : Measure (A →ₐ[ℝ] ℝ)).Regular ∧ (μ : Measure (A →ₐ[ℝ] ℝ)).InnerRegular ∧
    (μ : Measure (A →ₐ[ℝ] ℝ)) Kᶜ = 0 ∧
    ∀ a : A, Integrable (fun α : A →ₐ[ℝ] ℝ ↦ α a) (μ : Measure (A →ₐ[ℝ] ℝ)) ∧
      L a = ∫ α : A →ₐ[ℝ] ℝ, α a ∂(μ : Measure (A →ₐ[ℝ] ℝ))}

/-- Definitional unfolding of `charRepresentingFiniteMeasureSet`. -/
lemma charRepresentingFiniteMeasureSet_def [MeasurableSpace (A →ₐ[ℝ] ℝ)]
    (L : A →ₗ[ℝ] ℝ) (K : Set (A →ₐ[ℝ] ℝ)) :
    charRepresentingFiniteMeasureSet L K =
      {μ : FiniteMeasure (A →ₐ[ℝ] ℝ) |
        (μ : Measure (A →ₐ[ℝ] ℝ)).Regular ∧ (μ : Measure (A →ₐ[ℝ] ℝ)).InnerRegular ∧
        (μ : Measure (A →ₐ[ℝ] ℝ)) Kᶜ = 0 ∧
        ∀ a : A, Integrable (fun α : A →ₐ[ℝ] ℝ ↦ α a) (μ : Measure (A →ₐ[ℝ] ℝ)) ∧
          L a = ∫ α : A →ₐ[ℝ] ℝ, α a ∂(μ : Measure (A →ₐ[ℝ] ℝ))} := rfl

/-- Membership in `charRepresentingFiniteMeasureSet L K`. -/
@[simp, grind =]
theorem mem_charRepresentingFiniteMeasureSet_iff [MeasurableSpace (A →ₐ[ℝ] ℝ)]
    (L : A →ₗ[ℝ] ℝ) (K : Set (A →ₐ[ℝ] ℝ))
    (μ : FiniteMeasure (A →ₐ[ℝ] ℝ)) :
    μ ∈ charRepresentingFiniteMeasureSet L K ↔
      (μ : Measure (A →ₐ[ℝ] ℝ)).Regular ∧ (μ : Measure (A →ₐ[ℝ] ℝ)).InnerRegular ∧
        (μ : Measure (A →ₐ[ℝ] ℝ)) Kᶜ = 0 ∧
        ∀ a : A, Integrable (fun α : A →ₐ[ℝ] ℝ ↦ α a) (μ : Measure (A →ₐ[ℝ] ℝ)) ∧
          L a = ∫ α : A →ₐ[ℝ] ℝ, α a ∂(μ : Measure (A →ₐ[ℝ] ℝ)) := Iff.rfl

/-- Compatibility between `charRepresentingFiniteMeasureSet` (on `borel (A →ₐ[ℝ] ℝ)`) and
`IsCharRepresentingRadonMeasure`. -/
theorem mem_charRepresentingFiniteMeasureSet_borel_iff
    (L : A →ₗ[ℝ] ℝ) (K : Set (A →ₐ[ℝ] ℝ))
    (μ : @FiniteMeasure (A →ₐ[ℝ] ℝ) (borel (A →ₐ[ℝ] ℝ))) :
    let : MeasurableSpace (A →ₐ[ℝ] ℝ) := borel (A →ₐ[ℝ] ℝ)
    μ ∈ charRepresentingFiniteMeasureSet L K ↔
      IsCharRepresentingRadonMeasure L K (μ : Measure (A →ₐ[ℝ] ℝ)) := by
  let : MeasurableSpace (A →ₐ[ℝ] ℝ) := borel (A →ₐ[ℝ] ℝ)
  simp [mem_charRepresentingFiniteMeasureSet_iff, isCharRepresentingRadonMeasure_iff,
    FiniteMeasure.isFiniteMeasure]

/-- On a finitely generated real algebra $A$, the character space $X(A)$ is metrizable
(hence `HasOuterApproxClosed` and `T2Space (FiniteMeasure (A →ₐ[ℝ] ℝ))`). -/
theorem metrizableSpace_algHom_of_finiteType [Algebra.FiniteType ℝ A] :
    MetrizableSpace (A →ₐ[ℝ] ℝ) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℝ) (A := A)
  exact (TauCeti.PointTopology.isClosedEmbedding_eval_generators
    (a := ((↑) : s → A)) (by simpa using hs)).isEmbedding.metrizableSpace

/-- On a finitely generated real algebra $A$, the character space $X(A)$ is $\sigma$-compact. -/
theorem sigmaCompactSpace_algHom_of_finiteType [Algebra.FiniteType ℝ A] :
    SigmaCompactSpace (A →ₐ[ℝ] ℝ) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℝ) (A := A)
  exact (TauCeti.PointTopology.isClosedEmbedding_eval_generators
    (a := ((↑) : s → A)) (by simpa using hs)).sigmaCompactSpace

/-- On a finitely generated real algebra $A$, `FiniteMeasure (A →ₐ[ℝ] ℝ)` is Hausdorff. -/
theorem t2Space_finiteMeasure_algHom_of_finiteType [Algebra.FiniteType ℝ A]
    [MeasurableSpace (A →ₐ[ℝ] ℝ)] [BorelSpace (A →ₐ[ℝ] ℝ)] :
    T2Space (FiniteMeasure (A →ₐ[ℝ] ℝ)) := by
  have : MetrizableSpace (A →ₐ[ℝ] ℝ) := metrizableSpace_algHom_of_finiteType
  infer_instance

/-- **Compactness of representing Radon measures**: for a finitely generated commutative real
algebra $A$, a closed subset $K \subseteq X(A)$, and any linear functional
$L : A \to_{\mathbb{R}} \mathbb{R}$, the set `charRepresentingFiniteMeasureSet L K` of
$K$-representing Radon measures for $L$ is compact in the weak convergence topology on
`FiniteMeasure (A →ₐ[ℝ] ℝ)`. -/
theorem isCompact_charRepresentingFiniteMeasureSet [Algebra.FiniteType ℝ A]
    [MeasurableSpace (A →ₐ[ℝ] ℝ)] [BorelSpace (A →ₐ[ℝ] ℝ)]
    (L : A →ₗ[ℝ] ℝ) {K : Set (A →ₐ[ℝ] ℝ)} (hK : IsClosed K) :
    IsCompact (charRepresentingFiniteMeasureSet L K) := by
  have : MetrizableSpace (A →ₐ[ℝ] ℝ) := metrizableSpace_algHom_of_finiteType
  have : SigmaCompactSpace (A →ₐ[ℝ] ℝ) := sigmaCompactSpace_algHom_of_finiteType
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℝ) (A := A)
  let g : s → A := Subtype.val
  have hg : Algebra.adjoin ℝ (Set.range g) = ⊤ := by simpa [g] using hs
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := ℝ) g) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, hg]
  let ι : (A →ₐ[ℝ] ℝ) → (s → ℝ) := fun α i ↦ α (g i)
  have hι : IsClosedEmbedding ι := TauCeti.PointTopology.isClosedEmbedding_eval_generators hg
  let w : A := 1 + ∑ i : s, (g i) ^ 2
  have hw_eval (α : A →ₐ[ℝ] ℝ) : α w = MvPolynomial.eval (ι α) (radialPoly s) := by
    simp [w, ι, radialPoly]
  have hw_pos (α : A →ₐ[ℝ] ℝ) : 0 < α w := by rw [hw_eval]; exact eval_radialPoly_pos (ι α)
  have hmass_bound : ∀ μ ∈ charRepresentingFiniteMeasureSet L K, μ.mass ≤ (L 1).toNNReal := by
    intro μ hμ
    have h1 := ((mem_charRepresentingFiniteMeasureSet_iff L K μ).mp hμ).2.2.2 1
    have hreal : (μ.mass : ℝ) = L 1 := by
      have hre : (μ : Measure (A →ₐ[ℝ] ℝ)).real Set.univ = L 1 := by
        simpa [integral_const] using h1.2.symm
      rw [← hre, measureReal_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
    exact NNReal.le_toNNReal_of_coe_le hreal.le
  -- Tightness via Markov's inequality on `w = 1 + ∑ g_i^2`.
  have htight : IsTightMeasureSet
      {(ν : Measure (A →ₐ[ℝ] ℝ)) |
        ∃ μ ∈ charRepresentingFiniteMeasureSet L K, (μ : Measure _) = ν} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hε_ne_top
    · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_ne_top
    let R : ℝ := max 1 ((|L w| + 1) / ε.toReal)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let Cset : Set (A →ₐ[ℝ] ℝ) := {α | α w ≤ R}
    have hC_comp : IsCompact Cset := by
      rw [show Cset = ι ⁻¹' {x : s → ℝ | MvPolynomial.eval x (radialPoly s) ≤ R} from
        Set.ext fun α ↦ by simp [Cset, hw_eval]]
      exact hι.isCompact_preimage (isCompact_sublevel_radialPoly R)
    refine ⟨Cset, hC_comp, ?_⟩
    rintro ν ⟨μ, hμ, rfl⟩
    have hw_rep := ((mem_charRepresentingFiniteMeasureSet_iff L K μ).mp hμ).2.2.2 w
    have hmarkov : R * (μ : Measure (A →ₐ[ℝ] ℝ)).real {α | R ≤ α w} ≤ L w := by
      rw [hw_rep.2]
      have hmeas : MeasurableSet {α : A →ₐ[ℝ] ℝ | R ≤ α w} :=
        (isClosed_le continuous_const (TauCeti.PointTopology.continuous_eval w)).measurableSet
      calc R * (μ : Measure (A →ₐ[ℝ] ℝ)).real {α | R ≤ α w}
        _ = ∫ _ in {α | R ≤ α w}, R ∂(μ : Measure (A →ₐ[ℝ] ℝ)) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ α in {α | R ≤ α w}, α w ∂(μ : Measure (A →ₐ[ℝ] ℝ)) :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
              hw_rep.1.integrableOn hmeas fun _ hα ↦ hα
        _ ≤ ∫ α, α w ∂(μ : Measure (A →ₐ[ℝ] ℝ)) :=
            setIntegral_le_integral hw_rep.1 (ae_of_all _ fun α ↦ (hw_pos α).le)
    have hle_real : (μ : Measure (A →ₐ[ℝ] ℝ)).real Csetᶜ ≤ ε.toReal := by
      have h1 : (μ : Measure (A →ₐ[ℝ] ℝ)).real Csetᶜ ≤
          (μ : Measure (A →ₐ[ℝ] ℝ)).real {α | R ≤ α w} :=
        measureReal_mono fun α hα ↦ by
          simp only [Cset, mem_compl_iff, mem_ofPred_eq, not_le] at hα; exact hα.le
      have h2 := (le_div_iff₀' hR_pos).mpr hmarkov
      have h3 : L w / R ≤ (|L w| + 1) / R :=
        div_le_div_of_nonneg_right (by linarith [le_abs_self (L w)]) hR_pos.le
      have h4 : (|L w| + 1) / R ≤ ε.toReal := by
        rw [div_le_iff₀ hR_pos]
        have := (div_le_iff₀ hε_pos).mp (le_max_right 1 ((|L w| + 1) / ε.toReal))
        linarith
      exact h1.trans (h2.trans (h3.trans h4))
    calc (μ : Measure (A →ₐ[ℝ] ℝ)) Csetᶜ
      _ = ENNReal.ofReal ((μ : Measure (A →ₐ[ℝ] ℝ)).real Csetᶜ) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hle_real
      _ = ε := ENNReal.ofReal_toReal hε_ne_top
  have hcomp_clos : IsCompact (closure (charRepresentingFiniteMeasureSet L K)) :=
    TauCeti.isCompact_closure_of_isTightMeasureSet_of_mass_le htight hmass_bound
  suffices hclosed : IsClosed (charRepresentingFiniteMeasureSet L K) by
    rwa [hclosed.closure_eq] at hcomp_clos
  rw [← closure_subset_iff_isClosed]
  intro μ hμ_clos
  obtain ⟨U, hU_mem, hU_le⟩ := mem_closure_iff_ultrafilter.mp hμ_clos
  have hU_tend : Tendsto (fun ν : FiniteMeasure (A →ₐ[ℝ] ℝ) ↦ ν)
      (U : Filter (FiniteMeasure (A →ₐ[ℝ] ℝ))) (𝓝 μ) := hU_le
  have hU_in : ∀ᶠ (ν : FiniteMeasure (A →ₐ[ℝ] ℝ)) in (U : Filter (FiniteMeasure (A →ₐ[ℝ] ℝ))),
      ν ∈ charRepresentingFiniteMeasureSet L K := hU_mem
  -- (1) Support on `K` via Portmanteau on closed `K`.
  have hμ_Kc : (μ : Measure (A →ₐ[ℝ] ℝ)) Kᶜ = 0 := by
    have hport := FiniteMeasure.limsup_measure_closed_le_of_tendsto hU_tend hK
    have hmass_lim :
        Tendsto (fun ν : FiniteMeasure (A →ₐ[ℝ] ℝ) ↦ (ν : Measure (A →ₐ[ℝ] ℝ)) Set.univ)
          (U : Filter (FiniteMeasure (A →ₐ[ℝ] ℝ))) (𝓝 ((μ : Measure (A →ₐ[ℝ] ℝ)) Set.univ)) := by
      simpa only [Function.comp_def, FiniteMeasure.ennreal_mass] using
        (ENNReal.continuous_coe.tendsto μ.mass).comp hU_tend.mass
    have hK_tend : Tendsto (fun ν : FiniteMeasure (A →ₐ[ℝ] ℝ) ↦ (ν : Measure (A →ₐ[ℝ] ℝ)) K)
        (U : Filter (FiniteMeasure (A →ₐ[ℝ] ℝ))) (𝓝 ((μ : Measure (A →ₐ[ℝ] ℝ)) Set.univ)) :=
      hmass_lim.congr' (hU_in.mono fun ν hν ↦ by
        have hKc := ((mem_charRepresentingFiniteMeasureSet_iff L K ν).mp hν).2.2.1
        have hadd := measure_add_measure_compl (μ := (ν : Measure (A →ₐ[ℝ] ℝ))) hK.measurableSet
        rw [hKc, add_zero] at hadd; exact hadd.symm)
    rw [hK_tend.limsup_eq] at hport
    have hadd := measure_add_measure_compl (μ := (μ : Measure (A →ₐ[ℝ] ℝ))) hK.measurableSet
    rw [le_antisymm (measure_mono (subset_univ K)) hport] at hadd
    exact (ENNReal.add_right_inj (measure_ne_top _ _)).mp (hadd.trans (add_zero _).symm)
  -- (2) Integrability of `w^d` via Fatou on truncated bounded continuous functions.
  let mkTrunc (a : A) (d : ℕ) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ α : A →ₐ[ℝ] ℝ, |α a| ≤ C * (α w) ^ d)
      (n : ℕ) : BoundedContinuousFunction (A →ₐ[ℝ] ℝ) ℝ :=
    ⟨⟨fun α ↦ radialTent n (ι α) * α a,
      ((continuous_radialTent n).comp hι.continuous).mul
        (TauCeti.PointTopology.continuous_eval a)⟩,
      ⟨2 * (C * ((n : ℝ) + 2) ^ d), fun α β ↦ by
        have hpt (γ : A →ₐ[ℝ] ℝ) : |radialTent n (ι γ) * γ a| ≤ C * ((n : ℝ) + 2) ^ d := by
          rw [abs_mul, abs_of_nonneg (radialTent_nonneg n (ι γ))]
          rcases le_or_gt (MvPolynomial.eval (ι γ) (radialPoly s)) ((n : ℝ) + 2) with hle | hgt
          · calc radialTent n (ι γ) * |γ a|
              _ ≤ 1 * (C * (γ w) ^ d) :=
                  mul_le_mul (radialTent_le_one n (ι γ)) (hb γ) (abs_nonneg _) zero_le_one
              _ = C * (MvPolynomial.eval (ι γ) (radialPoly s)) ^ d := by rw [one_mul, hw_eval]
              _ ≤ C * ((n : ℝ) + 2) ^ d := mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (eval_radialPoly_pos _).le hle d) hC
          · rw [radialTent_eq_zero n hgt, zero_mul]; exact mul_nonneg hC (by positivity)
        rw [Real.dist_eq]; exact (abs_sub _ _).trans (by linarith [hpt α, hpt β])⟩⟩
  have hw_pow_int (d : ℕ) :
      Integrable (fun α : A →ₐ[ℝ] ℝ ↦ (α w) ^ d) (μ : Measure (A →ₐ[ℝ] ℝ)) := by
    have hb (α : A →ₐ[ℝ] ℝ) : |α (w ^ d)| ≤ 1 * (α w) ^ d := by
      rw [map_pow, one_mul, abs_of_nonneg (pow_nonneg (hw_pos α).le d)]
    let fn (n : ℕ) := mkTrunc (w ^ d) d 1 zero_le_one hb n
    have hlint_n (n : ℕ) :
        ∫⁻ α, ENNReal.ofReal (fn n α) ∂(μ : Measure (A →ₐ[ℝ] ℝ)) ≤
          ENNReal.ofReal (L (w ^ d)) := by
      have hweak := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hU_tend) (fn n)
      have hf_le : ∀ᶠ (ν : FiniteMeasure (A →ₐ[ℝ] ℝ)) in (U : Filter (FiniteMeasure (A →ₐ[ℝ] ℝ))),
          ∫ α, fn n α ∂(ν : Measure (A →ₐ[ℝ] ℝ)) ≤ L (w ^ d) :=
        hU_in.mono fun ν hν ↦ by
          have hrep := ((mem_charRepresentingFiniteMeasureSet_iff L K ν).mp hν).2.2.2 (w ^ d)
          rw [hrep.2]
          refine integral_mono ((fn n).integrable (ν : Measure (A →ₐ[ℝ] ℝ))) hrep.1 fun α ↦ ?_
          change radialTent n (ι α) * α (w ^ d) ≤ α (w ^ d)
          rw [map_pow]
          exact mul_le_of_le_one_left (pow_nonneg (hw_pos α).le d) (radialTent_le_one n (ι α))
      rw [← ofReal_integral_eq_lintegral_ofReal ((fn n).integrable (μ : Measure (A →ₐ[ℝ] ℝ)))
        (ae_of_all _ fun α ↦ by
          change 0 ≤ radialTent n (ι α) * α (w ^ d)
          rw [map_pow]; exact mul_nonneg (radialTent_nonneg n (ι α))
            (pow_nonneg (hw_pos α).le d))]
      exact ENNReal.ofReal_le_ofReal (le_of_tendsto hweak hf_le)
    have hliminf (α : A →ₐ[ℝ] ℝ) : ENNReal.ofReal ((α w) ^ d) =
        atTop.liminf fun n : ℕ ↦ ENNReal.ofReal (fn n α) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (by simpa [fn, mkTrunc, map_pow] using
          tendsto_radialTent_mul (ι α) ((α w) ^ d))).liminf_eq.symm
    have hlint_le : ∫⁻ α : A →ₐ[ℝ] ℝ, ENNReal.ofReal ((α w) ^ d) ∂(μ : Measure (A →ₐ[ℝ] ℝ)) ≤
        ENNReal.ofReal (L (w ^ d)) :=
      (lintegral_congr hliminf).trans_le
        ((lintegral_liminf_le fun n ↦ (fn n).continuous.measurable.ennreal_ofReal).trans
          (liminf_le_of_frequently_le' (Frequently.of_forall hlint_n)))
    refine ⟨((TauCeti.PointTopology.continuous_eval w).pow d).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm,
      show (fun α : A →ₐ[ℝ] ℝ ↦ ‖(α w) ^ d‖ₑ) = fun α : A →ₐ[ℝ] ℝ ↦ ENNReal.ofReal ((α w) ^ d)
        from funext fun α ↦ Real.eNorm_eq_ofReal (pow_nonneg (hw_pos α).le d)]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  -- (3) Moment identities `L a = ∫ α a ∂μ` by uniform tail control with `w^(d+1)`.
  have hrep_all (a : A) :
      Integrable (fun α : A →ₐ[ℝ] ℝ ↦ α a) (μ : Measure (A →ₐ[ℝ] ℝ)) ∧
        L a = ∫ α : A →ₐ[ℝ] ℝ, α a ∂(μ : Measure (A →ₐ[ℝ] ℝ)) := by
    obtain ⟨p, rfl⟩ := hsurj a
    obtain ⟨d, C, hC, hb⟩ := exists_radial_bound_mvPolynomial p
    have ha_bnd (α : A →ₐ[ℝ] ℝ) : |α (MvPolynomial.aeval g p)| ≤ C * (α w) ^ d := by
      rw [MvPolynomial.comp_aeval_apply (f := g) (φ := α) p, hw_eval]; exact hb (ι α)
    have ha_int :
        Integrable (fun α : A →ₐ[ℝ] ℝ ↦ α (MvPolynomial.aeval g p)) (μ : Measure (A →ₐ[ℝ] ℝ)) :=
      ((hw_pow_int d).const_mul C).mono'
        (TauCeti.PointTopology.continuous_eval _).aestronglyMeasurable
        (ae_of_all _ fun α ↦ by rw [Real.norm_eq_abs]; exact ha_bnd α)
    refine ⟨ha_int, ?_⟩
    let fn (n : ℕ) := mkTrunc (MvPolynomial.aeval g p) d C hC ha_bnd n
    have hdiff_n (n : ℕ) :
        |L (MvPolynomial.aeval g p) - ∫ α, fn n α ∂(μ : Measure (A →ₐ[ℝ] ℝ))| ≤
          (C * L (w ^ (d + 1))) / ((n : ℝ) + 1) := by
      have hweak := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hU_tend) (fn n)
      refine le_of_tendsto (tendsto_const_nhds.sub hweak).abs (hU_in.mono fun ν hν ↦ ?_)
      have ha_rep := ((mem_charRepresentingFiniteMeasureSet_iff L K ν).mp hν).2.2.2
        (MvPolynomial.aeval g p)
      have hw_rep := ((mem_charRepresentingFiniteMeasureSet_iff L K ν).mp hν).2.2.2 (w ^ (d + 1))
      rw [ha_rep.2, ← integral_sub ha_rep.1 ((fn n).integrable (ν : Measure (A →ₐ[ℝ] ℝ)))]
      calc |∫ α, (α (MvPolynomial.aeval g p) - fn n α) ∂(ν : Measure (A →ₐ[ℝ] ℝ))|
        _ ≤ ∫ α, |α (MvPolynomial.aeval g p) - fn n α| ∂(ν : Measure (A →ₐ[ℝ] ℝ)) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ α : A →ₐ[ℝ] ℝ, (C / ((n : ℝ) + 1)) * (α w) ^ (d + 1)
              ∂(ν : Measure (A →ₐ[ℝ] ℝ)) := by
            refine integral_mono (ha_rep.1.sub ((fn n).integrable _)).abs
              ((by simpa only [map_pow] using hw_rep.1 :
                Integrable (fun α : A →ₐ[ℝ] ℝ ↦ (α w) ^ (d + 1))
                  (ν : Measure (A →ₐ[ℝ] ℝ))).const_mul _) fun α ↦ ?_
            simpa [fn, mkTrunc, hw_eval] using
              abs_sub_radialTent_mul_le n (ι α) hC (by simpa [hw_eval] using ha_bnd α)
        _ = (C / ((n : ℝ) + 1)) * ∫ α : A →ₐ[ℝ] ℝ, α (w ^ (d + 1))
              ∂(ν : Measure (A →ₐ[ℝ] ℝ)) := by rw [integral_const_mul]; simp only [map_pow]
        _ = (C * L (w ^ (d + 1))) / ((n : ℝ) + 1) := by rw [← hw_rep.2]; ring
    have htend_μ : Tendsto (fun n : ℕ ↦ ∫ α, fn n α ∂(μ : Measure (A →ₐ[ℝ] ℝ))) atTop
        (𝓝 (∫ α : A →ₐ[ℝ] ℝ, α (MvPolynomial.aeval g p) ∂(μ : Measure (A →ₐ[ℝ] ℝ)))) :=
      tendsto_integral_of_dominated_convergence (fun α : A →ₐ[ℝ] ℝ ↦ ‖α (MvPolynomial.aeval g p)‖)
        (fun n ↦ (fn n).continuous.aestronglyMeasurable) ha_int.norm
        (fun n ↦ ae_of_all _ fun α ↦ by
          change ‖radialTent n (ι α) * α (MvPolynomial.aeval g p)‖ ≤ ‖α (MvPolynomial.aeval g p)‖
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (radialTent_nonneg n (ι α))]
          exact mul_le_of_le_one_left (abs_nonneg _) (radialTent_le_one n (ι α)))
        (ae_of_all _ fun α ↦ tendsto_radialTent_mul (ι α) (α (MvPolynomial.aeval g p)))
    have htend_L : Tendsto (fun n : ℕ ↦ ∫ α, fn n α ∂(μ : Measure (A →ₐ[ℝ] ℝ))) atTop
        (𝓝 (L (MvPolynomial.aeval g p))) := by
      have hsub : Tendsto (fun n : ℕ ↦ L (MvPolynomial.aeval g p) -
          ∫ α, fn n α ∂(μ : Measure (A →ₐ[ℝ] ℝ))) atTop (𝓝 0) :=
        squeeze_zero_norm (fun n ↦ by rw [Real.norm_eq_abs]; exact hdiff_n n)
          (tendsto_const_div_add_one_zero _)
      simpa using (tendsto_const_nhds (x := L (MvPolynomial.aeval g p))).sub hsub
    exact tendsto_nhds_unique htend_L htend_μ
  rw [mem_charRepresentingFiniteMeasureSet_iff]
  exact ⟨inferInstance, inferInstance, hμ_Kc, hrep_all⟩

/-- Continuous pushforward between compact spaces of representing Radon measures induced by an
$\mathbb{R}$-algebra homomorphism $\varphi : B \to_{\mathrm{Alg}_{\mathbb{R}}} A$ with
$(\cdot \circ \varphi) '' K_A \subseteq K_B$. -/
noncomputable def charRepresentingPushforward
    [MeasurableSpace (A →ₐ[ℝ] ℝ)] [BorelSpace (A →ₐ[ℝ] ℝ)]
    [MeasurableSpace (B →ₐ[ℝ] ℝ)] [BorelSpace (B →ₐ[ℝ] ℝ)]
    (φ : B →ₐ[ℝ] A) {L : A →ₗ[ℝ] ℝ} {K_A : Set (A →ₐ[ℝ] ℝ)} {K_B : Set (B →ₐ[ℝ] ℝ)}
    (hKB : IsClosed K_B)
    (hmap : (fun α : A →ₐ[ℝ] ℝ ↦ α.comp φ) '' K_A ⊆ K_B) :
    C(charRepresentingFiniteMeasureSet L K_A,
      charRepresentingFiniteMeasureSet (L.comp φ.toLinearMap) K_B) where
  toFun μ := by
    let π : (A →ₐ[ℝ] ℝ) → (B →ₐ[ℝ] ℝ) := fun α ↦ α.comp φ
    have hπ : Continuous π := TauCeti.PointTopology.continuous_comap φ
    refine ⟨μ.val.map π, ?_⟩
    rw [mem_charRepresentingFiniteMeasureSet_iff]
    obtain ⟨_, hμ_inner, hμ_Kc, hμ_rep⟩ :=
      (mem_charRepresentingFiniteMeasureSet_iff L K_A μ.val).mp μ.property
    have : (μ.val : Measure (A →ₐ[ℝ] ℝ)).InnerRegular := hμ_inner
    have hinner_map : ((μ.val.map π : FiniteMeasure _) : Measure (B →ₐ[ℝ] ℝ)).InnerRegular :=
      Measure.InnerRegular.map_of_continuous hπ
    have hreg_map :
        ((μ.val.map π : FiniteMeasure _) : Measure (B →ₐ[ℝ] ℝ)).Regular := inferInstance
    have hKBc : ((μ.val.map π : FiniteMeasure _) : Measure (B →ₐ[ℝ] ℝ)) K_Bᶜ = 0 := by
      rw [FiniteMeasure.toMeasure_map,
        Measure.map_apply hπ.measurable hKB.isOpen_compl.measurableSet]
      refine measure_mono_null (t := K_Aᶜ) (fun α hα hαKA ↦ hα (hmap ⟨α, hαKA, rfl⟩)) hμ_Kc
    refine ⟨hreg_map, hinner_map, hKBc, fun b ↦ ?_⟩
    have hcont_b : Continuous (fun β : B →ₐ[ℝ] ℝ ↦ β b) :=
      TauCeti.PointTopology.continuous_eval b
    have hint_b : Integrable (fun β : B →ₐ[ℝ] ℝ ↦ β b)
        ((μ.val.map π : FiniteMeasure _) : Measure (B →ₐ[ℝ] ℝ)) := by
      rw [FiniteMeasure.toMeasure_map, integrable_map_measure hcont_b.aestronglyMeasurable
        hπ.aemeasurable]
      exact (hμ_rep (φ b)).1
    refine ⟨hint_b, ?_⟩
    rw [FiniteMeasure.toMeasure_map,
      integral_map hπ.aemeasurable hcont_b.aestronglyMeasurable]
    exact (hμ_rep (φ b)).2
  continuous_toFun :=
    (FiniteMeasure.continuous_map (TauCeti.PointTopology.continuous_comap φ)).comp
      continuous_subtypeVal |>.subtype_mk _

/-- The underlying finite measure of `charRepresentingPushforward` is the pushforward along
precomposition with $\varphi$. -/
@[simp, grind =]
theorem coe_charRepresentingPushforward
    [MeasurableSpace (A →ₐ[ℝ] ℝ)] [BorelSpace (A →ₐ[ℝ] ℝ)]
    [MeasurableSpace (B →ₐ[ℝ] ℝ)] [BorelSpace (B →ₐ[ℝ] ℝ)]
    (φ : B →ₐ[ℝ] A) {L : A →ₗ[ℝ] ℝ} {K_A : Set (A →ₐ[ℝ] ℝ)} {K_B : Set (B →ₐ[ℝ] ℝ)}
    (hKB : IsClosed K_B)
    (hmap : (fun α : A →ₐ[ℝ] ℝ ↦ α.comp φ) '' K_A ⊆ K_B)
    (μ : charRepresentingFiniteMeasureSet L K_A) :
    (charRepresentingPushforward φ hKB hmap μ : FiniteMeasure (B →ₐ[ℝ] ℝ)) =
      μ.val.map (fun α : A →ₐ[ℝ] ℝ ↦ α.comp φ) := rfl

end CompactnessAndFunctoriality

/-! ## Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness: evaluation at $0 \in \mathbb{R}^1$ on `MvPolynomial (Fin 1) ℝ` is
represented by the Dirac measure `Measure.dirac 0`. -/
theorem isMvMomentMeasure_eval_zero_dirac :
    IsMvMomentMeasure
      ((MvPolynomial.aeval (R := ℝ) (0 : Fin 1 → ℝ)).toLinearMap)
      (Set.univ : Set (Fin 1 → ℝ))
      (Measure.dirac (0 : Fin 1 → ℝ)) := by
  refine ⟨inferInstance, inferInstance, inferInstance, by simp, fun p ↦ ?_⟩
  refine ⟨integrable_dirac (by simp), ?_⟩
  rw [integral_dirac' _ _ (p.continuous_eval.stronglyMeasurable)]
  simp [MvPolynomial.aeval_def, MvPolynomial.eval]

/-- Non-vacuity witness: there exists a nonzero linear functional on `MvPolynomial (Fin 1) ℝ`
admitting a representing multivariate moment measure. -/
theorem exists_nontrivial_isMvMomentMeasure :
    ∃ (L : MvPolynomial (Fin 1) ℝ →ₗ[ℝ] ℝ) (μ : Measure (Fin 1 → ℝ)),
      L ≠ 0 ∧ IsMvMomentMeasure L Set.univ μ := by
  refine ⟨(MvPolynomial.aeval (R := ℝ) (0 : Fin 1 → ℝ)).toLinearMap, Measure.dirac 0,
    fun h ↦ by
      have h1 := congrArg (fun f : MvPolynomial (Fin 1) ℝ →ₗ[ℝ] ℝ ↦ f 1) h
      simp at h1,
    isMvMomentMeasure_eval_zero_dirac⟩

/-- Negative witness: the negated evaluation functional $p \mapsto -p(0)$ on
`MvPolynomial (Fin 1) ℝ` satisfies $L(1) = -1 < 0$ and admits no representing moment measure. -/
theorem not_exists_isMvMomentMeasure_neg_eval_zero :
    ¬ ∃ μ : Measure (Fin 1 → ℝ),
      IsMvMomentMeasure
        (-(MvPolynomial.aeval (R := ℝ) (0 : Fin 1 → ℝ)).toLinearMap)
        (Set.univ : Set (Fin 1 → ℝ)) μ := by
  rintro ⟨μ, hμ⟩
  have h1 : (0 : ℝ) ≤ (-(MvPolynomial.aeval (R := ℝ) (0 : Fin 1 → ℝ)).toLinearMap) 1 :=
    hμ.nonneg_of_mem_posCone (MvPolynomial.one_mem_posCone _)
  simp at h1
  norm_num at h1

end Witnesses

end ProbabilityTheory
