module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import PaperLib.Geometry.RealAlgebraic.CellDecomposition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Finiteness of Critical Values for Variational Inequalities on Semialgebraic Sets

This module establishes a Morse–Sard finiteness theorem for real-valued differentiable functions
along semialgebraic sets satisfying a first-order variational inequality, together with its
unconstrained critical-value corollary and continuous-linear-equivalence transport to arbitrary
real normed and inner product spaces.

Given a semialgebraic set $S \subseteq \mathbb{R}^n$ and a function $f \colon \mathbb{R}^n \to
\mathbb{R}$ that is Fréchet differentiable at every point of $S$ and satisfies the variational
inequality $Df(x)(y - x) \le 0$ for all $x, y \in S$, the open-cube Nash cell decomposition
(`TauCeti.IsSemialgebraic.exists_nash_openCube_partition`) expresses $S$ as a finite union of
images $\phi_i((-1, 1)^{d_i})$ of Nash diffeomorphisms. Along every line $t \mapsto \phi_i(u + t v)$
inside $(-1, 1)^{d_i}$, letting $t \to 0^+$ for both $v$ and $-v$ forces
$Df(\phi_i(u))(D\phi_i(u) v) = 0$, so $f \circ \phi_i$ has identically zero derivative on the
convex open cube $(-1, 1)^{d_i}$ and is therefore constant on each cell. Consequently, the image
$f(S)$ is finite.

## Main declarations

- `RealAlgebraic.finite_image_of_isSemialgebraic_of_fderiv_sub_nonpos`: finiteness of $f(S)$ for a
  function $f \colon \mathbb{R}^n \to \mathbb{R}$ differentiable on a semialgebraic set $S$ with
  $Df(x)(y - x) \le 0$ for all $x, y \in S$.
- `RealAlgebraic.finite_image_of_isSemialgebraic_of_fderiv_sub_nonneg`: dual minimization version
  with $0 \le Df(x)(y - x)$ for all $x, y \in S$.
- `RealAlgebraic.finite_image_of_isSemialgebraic_of_fderiv_eq_zero`: finiteness of critical values
  $f(S)$ when $Df(x) = 0$ for all $x \in S$.
- `RealAlgebraic.finite_image_of_isSemialgebraic_preimage_of_fderiv_sub_nonpos`: coordinate-free
  transport via a continuous linear equivalence $e \colon \mathbb{R}^n \simeq_L E$ on any real
  normed space $E$.
- `RealAlgebraic.finite_image_of_isSemialgebraic_preimage_of_inner_gradient_sub_nonpos`: inner
  product space gradient formulation $\langle g(x), y - x \rangle \le 0$.

## References

* Alix Jeannerot, Malcolm Egan, Jean-Marie Gorce, *Exploiting Device Heterogeneity in Grant-Free
  Random Access: A Data-Driven Approach*, arXiv:2407.18806 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace RealAlgebraic

private lemma convex_openCube (d : ℕ) : Convex ℝ (openCube d) := by
  rw [openCube_def]
  exact convex_pi fun _ _ ↦ convex_Ioo (-1 : ℝ) 1

private lemma fderiv_comp_apply_nonpos_of_vi {n d : ℕ} {f : (Fin n → ℝ) → ℝ}
    {S : Set (Fin n → ℝ)} {φ : (Fin d → ℝ) → Fin n → ℝ} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hφ_maps : MapsTo φ U S)
    (hvi : ∀ x ∈ S, ∀ y ∈ S, fderiv ℝ f x (y - x) ≤ 0)
    {u : Fin d → ℝ} (hu : u ∈ U) (hφ_diff : DifferentiableAt ℝ φ u) (v : Fin d → ℝ) :
    fderiv ℝ f (φ u) (fderiv ℝ φ u v) ≤ 0 := by
  let x : Fin n → ℝ := φ u
  have hx : x ∈ S := hφ_maps hu
  let γ : ℝ → Fin n → ℝ := fun t ↦ φ (u + t • v)
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • v) v (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have hγ : HasDerivAt γ (fderiv ℝ φ u v) (0 : ℝ) := by
    have hφ0 : HasFDerivAt φ (fderiv ℝ φ u) ((fun t : ℝ ↦ u + t • v) (0 : ℝ)) := by
      simpa using hφ_diff.hasFDerivAt
    exact hφ0.comp_hasDerivAt (0 : ℝ) hline
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (γ t - x)) (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ φ u v)) := by
    have h0 : γ 0 = x := by simp [γ, x]
    have hs := hγ.tendsto_slope_zero_right
    simpa [h0, smul_sub] using hs
  have hcont : Continuous (fderiv ℝ f x) := (fderiv ℝ f x).continuous
  have htend : Tendsto (fun t : ℝ ↦ fderiv ℝ f x (t⁻¹ • (γ t - x))) (𝓝[>] (0 : ℝ))
      (𝓝 (fderiv ℝ f x (fderiv ℝ φ u v))) :=
    (hcont.tendsto _).comp hslope
  have hmem_nhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), u + t • v ∈ U := by
    have hline_cont : Continuous (fun t : ℝ ↦ u + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact hline_cont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hu)
  have hev_nonpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), fderiv ℝ f x (t⁻¹ • (γ t - x)) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem_nhds] with t ht_pos htU
    have ht_inv : 0 ≤ t⁻¹ := inv_nonneg.mpr (le_of_lt ht_pos)
    rw [map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos ht_inv (hvi x hx (γ t) (hφ_maps htU))
  exact le_of_tendsto htend hev_nonpos

/-- **Semialgebraic variational Morse–Sard theorem (maximization form)**: if $S \subseteq
\mathbb{R}^n$ is semialgebraic and $f \colon \mathbb{R}^n \to \mathbb{R}$ is Fréchet differentiable
at every point of $S$ and satisfies the first-order variational inequality
$Df(x)(y - x) \le 0$ for all $x, y \in S$, then $f$ takes only finitely many values on $S$. -/
theorem finite_image_of_isSemialgebraic_of_fderiv_sub_nonpos {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {S : Set (Fin n → ℝ)}
    (hS : TauCeti.IsSemialgebraic S)
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hvi : ∀ x ∈ S, ∀ y ∈ S, fderiv ℝ f x (y - x) ≤ 0) :
    (f '' S).Finite := by
  obtain ⟨k, d, M, φ, hS_eq, _, _, _, _, hφ⟩ := hS.exists_nash_openCube_partition
  have hcell : ∀ i : Fin k, (f '' M i).Finite := by
    intro i
    let U : Set (Fin (d i) → ℝ) := openCube (d i)
    have hU_open : IsOpen U := isOpen_openCube (d i)
    have hU_preconn : IsPreconnected U := (convex_openCube (d i)).isPreconnected
    have hMi_sub : M i ⊆ S := by
      rw [hS_eq]
      exact subset_iUnion M i
    have hφ_maps : MapsTo (φ i) U S := (hφ i).bijOn.mapsTo.mono_right hMi_sub
    have hφ_diff : ∀ u ∈ U, DifferentiableAt ℝ (φ i) u := by
      have hcd : ContDiffOn ℝ 1 (φ i) U := (hφ i).contDiffOn_of_isOpen hU_open
      intro u hu
      exact (hcd.differentiableOn one_ne_zero u hu).differentiableAt (hU_open.mem_nhds hu)
    have hcomp_diff : DifferentiableOn ℝ (f ∘ φ i) U := fun u hu ↦
      ((hf (φ i u) (hφ_maps hu)).comp u (hφ_diff u hu)).differentiableWithinAt
    have hcomp_fderiv : U.EqOn (fderiv ℝ (f ∘ φ i)) 0 := by
      intro u hu
      have hfd : fderiv ℝ (f ∘ φ i) u = (fderiv ℝ f (φ i u)).comp (fderiv ℝ (φ i) u) :=
        ((hf (φ i u) (hφ_maps hu)).hasFDerivAt.comp u (hφ_diff u hu).hasFDerivAt).fderiv
      rw [hfd]
      ext v
      simp only [ContinuousLinearMap.comp_apply]
      have hle : fderiv ℝ f (φ i u) (fderiv ℝ (φ i) u v) ≤ 0 :=
        fderiv_comp_apply_nonpos_of_vi hU_open hφ_maps hvi hu (hφ_diff u hu) v
      have hge : 0 ≤ fderiv ℝ f (φ i u) (fderiv ℝ (φ i) u v) := by
        have hneg := fderiv_comp_apply_nonpos_of_vi hU_open hφ_maps hvi hu (hφ_diff u hu) (-v)
        rw [map_neg, map_neg] at hneg
        linarith
      exact le_antisymm hle hge
    have hconst : ∀ u ∈ U, f (φ i u) = f (φ i 0) := fun u hu ↦
      hU_open.is_const_of_fderiv_eq_zero hU_preconn hcomp_diff hcomp_fderiv hu
        (zero_mem_openCube (d i))
    have himg : f '' M i ⊆ {f (φ i 0)} := by
      rintro _ ⟨x, hxM, rfl⟩
      rw [← (hφ i).bijOn.image_eq] at hxM
      obtain ⟨u, hu, rfl⟩ := hxM
      exact Set.mem_singleton_iff.mpr (hconst u hu)
    exact (Set.finite_singleton _).subset himg
  rw [hS_eq, Set.image_iUnion]
  exact Set.finite_iUnion hcell

/-- **Semialgebraic variational Morse–Sard theorem (minimization form)**: if $S \subseteq
\mathbb{R}^n$ is semialgebraic and $f \colon \mathbb{R}^n \to \mathbb{R}$ is Fréchet differentiable
at every point of $S$ and satisfies $0 \le Df(x)(y - x)$ for all $x, y \in S$, then $f$ takes only
finitely many values on $S$. -/
theorem finite_image_of_isSemialgebraic_of_fderiv_sub_nonneg {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {S : Set (Fin n → ℝ)}
    (hS : TauCeti.IsSemialgebraic S)
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hvi : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ fderiv ℝ f x (y - x)) :
    (f '' S).Finite := by
  have hneg : ((-f) '' S).Finite := by
    refine finite_image_of_isSemialgebraic_of_fderiv_sub_nonpos hS
      (fun x hx ↦ (hf x hx).neg) (fun x hx y hy ↦ ?_)
    rw [fderiv_neg, neg_apply]
    linarith [hvi x hx y hy]
  have heq : f '' S = Neg.neg '' ((-f) '' S) := by
    ext r
    simp [Set.mem_image, neg_eq_iff_eq_neg]
  rw [heq]
  exact hneg.image Neg.neg

/-- **Semialgebraic Morse–Sard finiteness of critical values**: if $S \subseteq \mathbb{R}^n$ is
semialgebraic and $f \colon \mathbb{R}^n \to \mathbb{R}$ is Fréchet differentiable at every point
of $S$ with $Df(x) = 0$ for all $x \in S$, then the set of critical values $f(S)$ is finite. -/
theorem finite_image_of_isSemialgebraic_of_fderiv_eq_zero {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {S : Set (Fin n → ℝ)}
    (hS : TauCeti.IsSemialgebraic S)
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hcrit : ∀ x ∈ S, fderiv ℝ f x = 0) :
    (f '' S).Finite :=
  finite_image_of_isSemialgebraic_of_fderiv_sub_nonpos hS hf fun x hx y _ ↦ by
    rw [hcrit x hx, zero_apply]

/-- **Coordinate-free variational Morse–Sard theorem on real normed spaces**: if $e \colon
\mathbb{R}^n \simeq_L E$ is a continuous linear equivalence, $e^{-1}(S)$ is semialgebraic, and
$f \colon E \to \mathbb{R}$ is Fréchet differentiable at every $x \in S$ with
$Df(x)(y - x) \le 0$ for all $x, y \in S$, then $f(S)$ is finite. -/
theorem finite_image_of_isSemialgebraic_preimage_of_fderiv_sub_nonpos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (e : (Fin n → ℝ) ≃L[ℝ] E) {f : E → ℝ} {S : Set E}
    (hS : TauCeti.IsSemialgebraic (e ⁻¹' S))
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hvi : ∀ x ∈ S, ∀ y ∈ S, fderiv ℝ f x (y - x) ≤ 0) :
    (f '' S).Finite := by
  have hcomp : ((f ∘ e) '' (e ⁻¹' S)).Finite := by
    refine finite_image_of_isSemialgebraic_of_fderiv_sub_nonpos hS
      (fun u hu ↦ (hf (e u) hu).comp u e.differentiableAt) (fun u hu v hv ↦ ?_)
    have hfd : fderiv ℝ (f ∘ e) u = (fderiv ℝ f (e u)).comp (e : (Fin n → ℝ) →L[ℝ] E) :=
      ((hf (e u) hu).hasFDerivAt.comp u e.hasFDerivAt).fderiv
    rw [hfd, ContinuousLinearMap.comp_apply]
    change fderiv ℝ f (e u) (e (v - u)) ≤ 0
    rw [map_sub]
    exact hvi (e u) hu (e v) hv
  have himg : f '' S = (f ∘ e) '' (e ⁻¹' S) := by
    rw [Set.image_comp, Set.image_preimage_eq S e.surjective]
  rw [himg]
  exact hcomp

/-- **Gradient variational Morse–Sard theorem on real inner product spaces**: if $e \colon
\mathbb{R}^n \simeq_L E$ is a continuous linear equivalence, $e^{-1}(S)$ is semialgebraic, and
$f \colon E \to \mathbb{R}$ has Euclidean gradient $g(x)$ at every $x \in S$ satisfying
$\langle g(x), y - x \rangle \le 0$ for all $x, y \in S$, then $f(S)$ is finite. -/
theorem finite_image_of_isSemialgebraic_preimage_of_inner_gradient_sub_nonpos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ}
    (e : (Fin n → ℝ) ≃L[ℝ] E) {f : E → ℝ} {g : E → E} {S : Set E}
    (hS : TauCeti.IsSemialgebraic (e ⁻¹' S))
    (hf : ∀ x ∈ S, HasGradientAt f (g x) x)
    (hvi : ∀ x ∈ S, ∀ y ∈ S, ⟪g x, y - x⟫_ℝ ≤ 0) :
    (f '' S).Finite := by
  refine finite_image_of_isSemialgebraic_preimage_of_fderiv_sub_nonpos e hS
    (fun x hx ↦ (hf x hx).differentiableAt) (fun x hx y hy ↦ ?_)
  have hfd : fderiv ℝ f x = (InnerProductSpace.toDual ℝ E) (g x) :=
    (hf x hx).hasFDerivAt.fderiv
  rw [hfd, InnerProductSpace.toDual_apply_apply]
  exact hvi x hx y hy

end RealAlgebraic
