module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.Geometry.Symplectic.Standard.Compatible

import PaperLib.Geometry.SymplecticFloer.NonSqueezingProof
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Symplectic.Darboux.Basis

/-!
# Gromov's Symplectic Non-Squeezing Theorem and Symplectic Width

This module develops the Euclidean and manifold-level symplectic embedding API, defines the open
symplectic ball $B^{2n}(R)$, the open symplectic cylinder $Z^{2n}(r)$, and the Gromov width
$c_G(U) \in [0, \infty]$ of a subset $U \subseteq \mathbb{R}^{2n}$, and proves **Gromov's
Symplectic Non-Squeezing Theorem** (Gromov 1985, *Invent. Math.* 82, 307--347) in Lean with standard
axioms:
if $B^{2n}(R)$ embeds symplectically into $Z^{2n}(r)$ for $R, r > 0$, then $R \le r$.

Alongside the main theorem (proved via Hofer--Zehnder variational capacity in
`PaperLib.Geometry.SymplecticFloer.NonSqueezingProof`) and its consequences in Lean with standard
axioms (computing
the Gromov width of balls, cylinders, and intermediate domains), this module supplies direct proofs
of the $n = 1$ area-preservation case, the linear symplectic case in every dimension $n \ge 1$, the
inclusion witness for $R \le r$, and an explicit linear volume-preserving squeezing counterexample
in every dimension $n \ge 2$ showing that volume preservation alone does not obstruct squeezing.

## Main declarations

* `TauCeti.symplecticBall`, `TauCeti.symplecticCylinder`, `TauCeti.volume_symplecticBall`:
  open symplectic ball $B^{2n}(R)$, cylinder $Z^{2n}(r)$, and Lebesgue volume of $B^{2n}(R)$.
* `TauCeti.SymplecticForm.IsSymplecticEmbeddingOn`: smooth injective maps preserving a symplectic
  form pointwise via `fderiv`.
* `TauCeti.SmoothTwoForm.IsSymplecticEmbedding`: manifold-level smooth embeddings pulling back
  smooth two-forms.
* `TauCeti.gromovWidth`: Gromov width $c_G(U) \in [0, \infty]$ of $U \subseteq \mathbb{R}^{2n}$.
* `TauCeti.gromov_nonSqueezing`: Gromov's Symplectic Non-Squeezing Theorem (in Lean with standard
  axioms).
* `TauCeti.gromov_nonSqueezing_one`, `TauCeti.gromov_nonSqueezing_linear`,
  `TauCeti.exists_isSymplecticEmbeddingOn_ball_cylinder_of_le`: base cases in Lean with standard
  axioms and witness.
* `TauCeti.exists_measurePreserving_diffeomorph_mapsTo_symplecticBall_symplecticCylinder`,
  `TauCeti.exists_volumePreserving_squeezing_two_one`: sharpness under standard Lean axioms
  witnesses ($n \ge 2$).
* `TauCeti.exists_isSymplecticEmbeddingOn_ball_cylinder_iff`,
  `TauCeti.not_exists_isSymplecticEmbeddingOn_ball_cylinder_of_lt`,
  `TauCeti.gromovWidth_symplecticCylinder`, `TauCeti.gromovWidth_symplecticBall`,
  `TauCeti.gromovWidth_eq_of_ball_subset_cylinder`: Gromov-width and non-squeezing consequences.
-/

public section

open Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Nat

namespace TauCeti

/-! ### Open symplectic ball and cylinder in `ℝ^{2n}` -/

section BallAndCylinder

/-- The open symplectic ball $B^{2n}(R) \subseteq \mathbb{R}^n \times \mathbb{R}^n$ of radius $R$,
defined by $\sqrt{\|q\|^2 + \|p\|^2} < R$. It is empty whenever $R \le 0$. -/
def symplecticBall (n : ℕ) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {x | √(‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) < R}

/-- Definitional characterization of `symplecticBall`. -/
theorem symplecticBall_def (n : ℕ) (R : ℝ) :
    symplecticBall n R = {x | √(‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) < R} := by rfl

/-- Membership criterion for `symplecticBall`. -/
@[simp]
theorem mem_symplecticBall_iff {n : ℕ} {R : ℝ}
    {x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    x ∈ symplecticBall n R ↔ √(‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) < R := by rfl

/-- For $R > 0$, membership in `symplecticBall n R` is $\|x_1\|^2 + \|x_2\|^2 < R^2$. -/
theorem mem_symplecticBall_iff_sq {n : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    x ∈ symplecticBall n R ↔ ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 < R ^ 2 := by
  rw [mem_symplecticBall_iff, Real.sqrt_lt' hR]

/-- The open symplectic ball of nonpositive radius is empty. -/
theorem symplecticBall_eq_empty_of_nonpos {n : ℕ} {R : ℝ} (hR : R ≤ 0) :
    symplecticBall n R = ∅ := by
  ext x; simp only [mem_symplecticBall_iff, mem_empty_iff_false, iff_false, not_lt]
  exact hR.trans (Real.sqrt_nonneg _)

/-- The origin lies in every open symplectic ball of positive radius. -/
theorem zero_mem_symplecticBall {n : ℕ} {R : ℝ} (hR : 0 < R) :
    (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ symplecticBall n R := by
  simpa [mem_symplecticBall_iff] using hR

/-- Every open symplectic ball is an open set in $\mathbb{R}^n \times \mathbb{R}^n$. -/
theorem isOpen_symplecticBall (n : ℕ) (R : ℝ) : IsOpen (symplecticBall n R) :=
  isOpen_lt (Continuous.sqrt <| ((continuous_norm.comp continuous_fst).pow 2).add
    ((continuous_norm.comp continuous_snd).pow 2)) continuous_const

/-- Open symplectic balls are monotone in the radius. -/
theorem symplecticBall_mono {n : ℕ} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    symplecticBall n R₁ ⊆ symplecticBall n R₂ := fun _ hx ↦
  lt_of_lt_of_le (mem_symplecticBall_iff.mp hx) hR

/-- The open symplectic cylinder $Z^{2n}(r) \subseteq \mathbb{R}^n \times \mathbb{R}^n$ of radius
$r$, defined by $\sqrt{q_0^2 + p_0^2} < r$ on the first coordinate plane (empty for $r \le 0$). -/
def symplecticCylinder (n : ℕ) [NeZero n] (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {x | √((x.1 0) ^ 2 + (x.2 0) ^ 2) < r}

/-- Definitional characterization of `symplecticCylinder`. -/
theorem symplecticCylinder_def (n : ℕ) [NeZero n] (r : ℝ) :
    symplecticCylinder n r = {x | √((x.1 0) ^ 2 + (x.2 0) ^ 2) < r} := by rfl

/-- Membership criterion for `symplecticCylinder`. -/
@[simp]
theorem mem_symplecticCylinder_iff {n : ℕ} [NeZero n] {r : ℝ}
    {x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    x ∈ symplecticCylinder n r ↔ √((x.1 0) ^ 2 + (x.2 0) ^ 2) < r := by rfl

/-- For $r > 0$, membership in `symplecticCylinder n r` is $(x_1)_0^2 + (x_2)_0^2 < r^2$. -/
theorem mem_symplecticCylinder_iff_sq {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    x ∈ symplecticCylinder n r ↔ (x.1 0) ^ 2 + (x.2 0) ^ 2 < r ^ 2 := by
  rw [mem_symplecticCylinder_iff, Real.sqrt_lt' hr]

/-- The open symplectic cylinder of nonpositive radius is empty. -/
theorem symplecticCylinder_eq_empty_of_nonpos {n : ℕ} [NeZero n] {r : ℝ} (hr : r ≤ 0) :
    symplecticCylinder n r = ∅ := by
  ext x; simp only [mem_symplecticCylinder_iff, mem_empty_iff_false, iff_false, not_lt]
  exact hr.trans (Real.sqrt_nonneg _)

/-- Every open symplectic cylinder is an open set in $\mathbb{R}^n \times \mathbb{R}^n$. -/
theorem isOpen_symplecticCylinder (n : ℕ) [NeZero n] (r : ℝ) :
    IsOpen (symplecticCylinder n r) :=
  isOpen_lt (Continuous.sqrt <|
    (((EuclideanSpace.proj (0 : Fin n)).continuous.comp continuous_fst).pow 2).add
      (((EuclideanSpace.proj (0 : Fin n)).continuous.comp continuous_snd).pow 2)) continuous_const

/-- Open symplectic cylinders are monotone in the radius. -/
theorem symplecticCylinder_mono {n : ℕ} [NeZero n] {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    symplecticCylinder n r₁ ⊆ symplecticCylinder n r₂ := fun _ hx ↦
  lt_of_lt_of_le (mem_symplecticCylinder_iff.mp hx) hr

private lemma coord_sq_le_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [Real.norm_eq_abs, sq_abs] using
    Finset.single_le_sum (f := fun j : Fin n ↦ ‖x j‖ ^ 2)
      (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ i)

/-- Whenever $R \le r$, $B^{2n}(R) \subseteq Z^{2n}(r)$. -/
theorem symplecticBall_subset_symplecticCylinder_of_le {n : ℕ} [NeZero n] {R r : ℝ}
    (hRr : R ≤ r) : symplecticBall n R ⊆ symplecticCylinder n r := by
  intro x hx
  rw [mem_symplecticCylinder_iff]
  have hsq : (x.1 0) ^ 2 + (x.2 0) ^ 2 ≤ ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 :=
    add_le_add (coord_sq_le_norm_sq x.1 0) (coord_sq_le_norm_sq x.2 0)
  exact lt_of_le_of_lt (Real.sqrt_le_sqrt hsq) (lt_of_lt_of_le (mem_symplecticBall_iff.mp hx) hRr)

/-- In real dimension $2$ ($n = 1$), the open symplectic cylinder equals the open symplectic ball
of the same radius. -/
theorem symplecticCylinder_one_eq_symplecticBall_one (R : ℝ) :
    symplecticCylinder 1 R = symplecticBall 1 R := by
  ext x
  simp only [mem_symplecticCylinder_iff, mem_symplecticBall_iff, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

/-- The Lebesgue volume of $B^{2n}(R) \subseteq \mathbb{R}^n \times \mathbb{R}^n$ ($n \ge 1$) is
$\mathrm{ofReal}(R)^{2n} \cdot \mathrm{ofReal}(\pi^n / n!)$. -/
theorem volume_symplecticBall (n : ℕ) [NeZero n] (R : ℝ) :
    volume (symplecticBall n R) =
      ENNReal.ofReal R ^ (2 * n) * ENNReal.ofReal (Real.pi ^ n / (n : ℕ)!) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hpre :
      (WithLp.toLp 2 : E × E → WithLp 2 (E × E)) ⁻¹' Metric.ball (0 : WithLp 2 (E × E)) R =
        symplecticBall n R := by
    ext x
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, WithLp.prod_norm_eq_of_L2]
    rfl
  rw [← hpre, (WithLp.volume_preserving_toLp E E).measure_preimage
    Metric.isOpen_ball.measurableSet.nullMeasurableSet]
  have hfin : Module.finrank ℝ (WithLp 2 (E × E)) = 2 * n := by
    rw [(WithLp.linearEquiv 2 ℝ (E × E)).finrank_eq, Module.finrank_prod,
      finrank_euclideanSpace_fin, two_mul]
  have hnt : Nontrivial (WithLp 2 (E × E)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ)
      (by rw [hfin]; exact Nat.mul_pos two_pos (NeZero.pos n))
  simpa only [hfin] using InnerProductSpace.volume_ball_of_dim_even hfin (0 : WithLp 2 (E × E)) R

end BallAndCylinder

/-! ### Symplectic embeddings on normed spaces and smooth manifolds -/

namespace SymplecticForm

section NormedEmbedding

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A map $f \colon V \to V$ is a **symplectic embedding** of $U$ into $W$ for a symplectic form
$\sigma$ on a real normed space $V$ when $f$ is $C^\infty$ on $U$, maps $U$ into $W$, is injective
on $U$, and satisfies $\sigma(Df_x u, Df_x v) = \sigma(u, v)$ for all $x \in U$ and
$u, v \in V$. -/
def IsSymplecticEmbeddingOn (σ : SymplecticForm V) (U W : Set V) (f : V → V) : Prop :=
  ContDiffOn ℝ ∞ f U ∧ Set.MapsTo f U W ∧ Set.InjOn f U ∧
    ∀ x ∈ U, ∀ u v, σ (fderiv ℝ f x u) (fderiv ℝ f x v) = σ u v

/-- Definitional characterization of `SymplecticForm.IsSymplecticEmbeddingOn`. -/
theorem isSymplecticEmbeddingOn_def (σ : SymplecticForm V) (U W : Set V) (f : V → V) :
    σ.IsSymplecticEmbeddingOn U W f =
      (ContDiffOn ℝ ∞ f U ∧ Set.MapsTo f U W ∧ Set.InjOn f U ∧
        ∀ x ∈ U, ∀ u v, σ (fderiv ℝ f x u) (fderiv ℝ f x v) = σ u v) := by rfl

/-- Logical characterization of `SymplecticForm.IsSymplecticEmbeddingOn`. -/
theorem isSymplecticEmbeddingOn_iff {σ : SymplecticForm V} {U W : Set V} {f : V → V} :
    σ.IsSymplecticEmbeddingOn U W f ↔
      ContDiffOn ℝ ∞ f U ∧ Set.MapsTo f U W ∧ Set.InjOn f U ∧
        ∀ x ∈ U, ∀ u v, σ (fderiv ℝ f x u) (fderiv ℝ f x v) = σ u v := by rfl

/-- The identity map is a symplectic embedding of any subset $U$ into itself. -/
theorem IsSymplecticEmbeddingOn.id {σ : SymplecticForm V} {U : Set V} :
    σ.IsSymplecticEmbeddingOn U U id := by
  exact ⟨contDiffOn_id, mapsTo_id U, injOn_id U, fun x _ u v ↦ by simp⟩

/-- The composition of symplectic embeddings between open subsets is a symplectic embedding. -/
theorem IsSymplecticEmbeddingOn.comp {σ : SymplecticForm V} {U W Z : Set V} {f g : V → V}
    (hU : IsOpen U) (hW : IsOpen W)
    (hg : σ.IsSymplecticEmbeddingOn W Z g) (hf : σ.IsSymplecticEmbeddingOn U W f) :
    σ.IsSymplecticEmbeddingOn U Z (g ∘ f) := by
  refine ⟨hg.1.comp hf.1 hf.2.1, hg.2.1.comp hf.2.1, hg.2.2.1.comp hf.2.2.1 hf.2.1, ?_⟩
  intro x hx u v
  have hfx : DifferentiableAt ℝ f x :=
    (hf.1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hgfx : DifferentiableAt ℝ g (f x) :=
    (hg.1.contDiffAt (hW.mem_nhds (hf.2.1 hx))).differentiableAt (by simp)
  rw [fderiv_comp x hgfx hfx, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hg.2.2.2 (f x) (hf.2.1 hx), hf.2.2.2 x hx]

/-- Enlarging the target subset preserves symplectic embeddings. -/
theorem IsSymplecticEmbeddingOn.mono_right {σ : SymplecticForm V} {U W₁ W₂ : Set V} {f : V → V}
    (hf : σ.IsSymplecticEmbeddingOn U W₁ f) (hW : W₁ ⊆ W₂) :
    σ.IsSymplecticEmbeddingOn U W₂ f := by
  exact ⟨hf.1, hf.2.1.mono_right hW, hf.2.2.1, hf.2.2.2⟩

/-- Restricting the source subset preserves symplectic embeddings. -/
theorem IsSymplecticEmbeddingOn.mono_left {σ : SymplecticForm V} {U₁ U₂ W : Set V} {f : V → V}
    (hf : σ.IsSymplecticEmbeddingOn U₂ W f) (hU : U₁ ⊆ U₂) :
    σ.IsSymplecticEmbeddingOn U₁ W f := by
  exact ⟨hf.1.mono hU, hf.2.1.mono_left hU, hf.2.2.1.mono hU, fun x hx ↦ hf.2.2.2 x (hU hx)⟩

/-- A linear symplectomorphism of a finite-dimensional real normed space mapping $U$ into $W$ is a
symplectic embedding of $U$ into $W$. -/
theorem IsSymplecticEmbeddingOn.of_linearEquiv [FiniteDimensional ℝ V]
    {σ : SymplecticForm V} {U W : Set V} {e : V ≃ₗ[ℝ] V}
    (he : σ.IsSymplectomorphism σ e) (hmaps : Set.MapsTo e U W) :
    σ.IsSymplecticEmbeddingOn U W e := by
  let eL : V ≃L[ℝ] V := e.toContinuousLinearEquiv
  have hcoe : (e : V → V) = (eL.toContinuousLinearMap : V → V) := rfl
  refine ⟨?_, hmaps, e.injective.injOn, ?_⟩
  · rw [hcoe]
    exact eL.toContinuousLinearMap.contDiff.contDiffOn
  · intro x _ u v
    rw [hcoe, eL.toContinuousLinearMap.fderiv]
    exact he.apply u v

end NormedEmbedding

end SymplecticForm

namespace SmoothTwoForm

section ManifoldEmbedding

variable {E₁ H₁ M₁ E₂ H₂ M₂ E₃ H₃ M₃ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I : ModelWithCorners ℝ E₁ H₁}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂] {J : ModelWithCorners ℝ E₂ H₂}
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃] {K : ModelWithCorners ℝ E₃ H₃}
  [TopologicalSpace M₃] [ChartedSpace H₃ M₃]

/-- A map $f \colon M_1 \to M_2$ between smooth manifolds is a **symplectic embedding** with
respect to smooth two-forms $\sigma$ and $\tau$ when $f$ is a $C^\infty$ smooth embedding whose
manifold differential pulls $\tau$ back to $\sigma$ at every point. -/
def IsSymplecticEmbedding [IsManifold I ∞ M₁] [IsManifold J ∞ M₂]
    (σ : SmoothTwoForm I M₁) (τ : SmoothTwoForm J M₂) (f : M₁ → M₂) : Prop :=
  Manifold.IsSmoothEmbedding I J ∞ f ∧
    ∀ x v w, SmoothBundleForm.eval₂ τ (f x) (mfderiv I J f x v) (mfderiv I J f x w) =
      SmoothBundleForm.eval₂ σ x v w

/-- Definitional characterization of `SmoothTwoForm.IsSymplecticEmbedding`. -/
theorem isSymplecticEmbedding_def [IsManifold I ∞ M₁] [IsManifold J ∞ M₂]
    (σ : SmoothTwoForm I M₁) (τ : SmoothTwoForm J M₂) (f : M₁ → M₂) :
    σ.IsSymplecticEmbedding τ f =
      (Manifold.IsSmoothEmbedding I J ∞ f ∧
        ∀ x v w, SmoothBundleForm.eval₂ τ (f x) (mfderiv I J f x v) (mfderiv I J f x w) =
          SmoothBundleForm.eval₂ σ x v w) := by rfl

/-- Logical characterization of `SmoothTwoForm.IsSymplecticEmbedding`. -/
theorem isSymplecticEmbedding_iff [IsManifold I ∞ M₁] [IsManifold J ∞ M₂]
    {σ : SmoothTwoForm I M₁} {τ : SmoothTwoForm J M₂} {f : M₁ → M₂} :
    σ.IsSymplecticEmbedding τ f ↔
      Manifold.IsSmoothEmbedding I J ∞ f ∧
        ∀ x v w, SmoothBundleForm.eval₂ τ (f x) (mfderiv I J f x v) (mfderiv I J f x w) =
          SmoothBundleForm.eval₂ σ x v w := by rfl

/-- The identity map is a symplectic embedding of any manifold with a smooth two-form into
itself. -/
theorem IsSymplecticEmbedding.id [IsManifold I ∞ M₁] {σ : SmoothTwoForm I M₁} :
    σ.IsSymplecticEmbedding σ id := by
  exact ⟨Manifold.IsSmoothEmbedding.id, fun x v w ↦ by simp [mfderiv_id]⟩

/-- The composition of manifold-level symplectic embeddings from a boundaryless manifold into a
finite-dimensional boundaryless manifold is a symplectic embedding. -/
theorem IsSymplecticEmbedding.comp [I.Boundaryless] [K.Boundaryless] [FiniteDimensional ℝ E₃]
    [IsManifold I ∞ M₁] [IsManifold J ∞ M₂] [IsManifold K ∞ M₃]
    {σ : SmoothTwoForm I M₁} {τ : SmoothTwoForm J M₂} {ρ : SmoothTwoForm K M₃}
    {f : M₁ → M₂} {g : M₂ → M₃}
    (hg : τ.IsSymplecticEmbedding ρ g) (hf : σ.IsSymplecticEmbedding τ f) :
    σ.IsSymplecticEmbedding ρ (g ∘ f) := by
  have hcomp_mdiff : ContMDiff I K ∞ (g ∘ f) := hg.1.contMDiff.comp hf.1.contMDiff
  have hderiv : ∀ x, mfderiv I K (g ∘ f) x = (mfderiv J K g (f x)).comp (mfderiv I J f x) :=
    fun x ↦ mfderiv_comp x (hg.1.contMDiff.mdifferentiableAt (by simp))
      (hf.1.contMDiff.mdifferentiableAt (by simp))
  have himm : Manifold.IsImmersion I K ∞ (g ∘ f) := by
    refine hcomp_mdiff.isImmersion_of_injective_mfderiv (by simp) fun x ↦ ?_
    rw [hderiv x, ContinuousLinearMap.coe_comp]
    exact (hg.1.isImmersion.mfderiv_injective (by simp) (f x)).comp
      (hf.1.isImmersion.mfderiv_injective (by simp) x)
  refine ⟨⟨himm, hg.1.isEmbedding.comp hf.1.isEmbedding⟩, fun x v w ↦ ?_⟩
  rw [Function.comp_apply, hderiv x, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hg.2 (f x), hf.2 x]

end ManifoldEmbedding

end SmoothTwoForm

/-! ### Gromov width -/

section GromovWidth

/-- The **Gromov width** $c_G(U) \in [0, \infty]$ of a subset
$U \subseteq \mathbb{R}^n \times \mathbb{R}^n$, defined as the supremum of $\pi R^2$ over all
radii $R > 0$ such that $B^{2n}(R)$ embeds symplectically into $U$. -/
noncomputable def gromovWidth (n : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨆ (R : ℝ) (_ : 0 < R)
    (_ : ∃ f, (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn
      (symplecticBall n R) U f),
    ENNReal.ofReal (Real.pi * R ^ 2)

/-- Definitional characterization of `gromovWidth`. -/
theorem gromovWidth_def (n : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    gromovWidth n U =
      ⨆ (R : ℝ) (_ : 0 < R)
        (_ : ∃ f, (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn
          (symplecticBall n R) U f),
        ENNReal.ofReal (Real.pi * R ^ 2) := by rfl

/-- The Gromov width is monotone under set inclusion. -/
theorem gromovWidth_mono {n : ℕ}
    {U W : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (h : U ⊆ W) :
    gromovWidth n U ≤ gromovWidth n W := by
  exact iSup₂_le fun R hR ↦ iSup_le fun ⟨f, hf⟩ ↦
    le_iSup₂_of_le R hR (le_iSup_of_le ⟨f, hf.mono_right h⟩ le_rfl)

/-- Any symplectic embedding of $B^{2n}(R)$ ($R > 0$) into $U$ gives $\pi R^2 \le c_G(U)$. -/
theorem le_gromovWidth_of_isSymplecticEmbeddingOn {n : ℕ} {R : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {f : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hR : 0 < R)
    (hf : (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn
      (symplecticBall n R) U f) :
    ENNReal.ofReal (Real.pi * R ^ 2) ≤ gromovWidth n U := by
  exact le_iSup₂_of_le R hR (le_iSup_of_le ⟨f, hf⟩ le_rfl)

/-- Lower bound $\pi R^2 \le c_G(B^{2n}(R))$ for every positive radius $R > 0$. -/
theorem ofReal_pi_mul_sq_le_gromovWidth_symplecticBall {n : ℕ} {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (Real.pi * R ^ 2) ≤ gromovWidth n (symplecticBall n R) :=
  le_gromovWidth_of_isSymplecticEmbeddingOn hR SymplecticForm.IsSymplecticEmbeddingOn.id

/-- Lower bound $\pi r^2 \le c_G(Z^{2n}(r))$ for every positive radius $r > 0$. -/
theorem ofReal_pi_mul_sq_le_gromovWidth_symplecticCylinder {n : ℕ} [NeZero n] {r : ℝ}
    (hr : 0 < r) :
    ENNReal.ofReal (Real.pi * r ^ 2) ≤ gromovWidth n (symplecticCylinder n r) :=
  (ofReal_pi_mul_sq_le_gromovWidth_symplecticBall hr).trans
    (gromovWidth_mono (symplecticBall_subset_symplecticCylinder_of_le le_rfl))

/-- A symplectic embedding from an open subset induces a monotonicity inequality on Gromov
widths. -/
theorem gromovWidth_le_of_isSymplecticEmbeddingOn {n : ℕ}
    {U W : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {f : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U)
    (hf : (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn U W f) :
    gromovWidth n U ≤ gromovWidth n W := by
  exact iSup₂_le fun R hR ↦ iSup_le fun ⟨g, hg⟩ ↦
    le_gromovWidth_of_isSymplecticEmbeddingOn hR (hf.comp (isOpen_symplecticBall n R) hU hg)

end GromovWidth

/-! ### Gromov's Symplectic Non-Squeezing Theorem -/

section NonSqueezingPillar

/-- **Gromov's Symplectic Non-Squeezing Theorem** (Gromov 1985, *Invent. Math.* 82, 307--347):
if the open symplectic ball $B^{2n}(R)$ of radius $R > 0$ embeds symplectically into the open
symplectic cylinder $Z^{2n}(r)$ of radius $r > 0$ in $\mathbb{R}^{2n}$ ($n \ge 1$), then
$R \le r$. -/
theorem gromov_nonSqueezing {n : ℕ} [NeZero n] {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    {f : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hf : (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn
      (symplecticBall n R) (symplecticCylinder n r) f) :
    R ≤ r := by
  have hball : symplecticBall n R = {x | ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 < R ^ 2} := by
    ext x; exact mem_symplecticBall_iff_sq hR
  exact gromov_nonSqueezing_proof hR hr
    (hball ▸ hf.1)
    (fun x hx ↦ (mem_symplecticCylinder_iff_sq hr).mp (hf.2.1 (hball.symm ▸ hx)))
    (hball ▸ hf.2.2.1)
    (fun x hx ↦ hf.2.2.2 x (hball.symm ▸ hx))

end NonSqueezingPillar

/-! ### Base cases (under standard Lean axioms) and hypothesis-sharpness counterexamples -/

section BaseCasesAndSharpness

private lemma injective_of_preserves_symplecticForm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (σ : SymplecticForm V) {L : V →ₗ[ℝ] V} (hL : ∀ u v, σ (L u) (L v) = σ u v) :
    Injective L := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  refine σ.nondegenerate.1 u fun v ↦ ?_
  have h := hL u v
  rw [hu] at h; dsimp only at h; rw [map_zero, LinearMap.zero_apply] at h
  exact h.symm

private lemma det_eq_one_of_preserves_symplecticForm {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (σ : SymplecticForm V) {L : V →ₗ[ℝ] V}
    (hL : ∀ u v, σ (L u) (L v) = σ u v) : LinearMap.det L = 1 := by
  let e : V ≃ₗ[ℝ] V := LinearEquiv.ofInjectiveEndo L (injective_of_preserves_symplecticForm σ hL)
  have he : σ.IsSymplectomorphism σ e := SymplecticForm.isSymplectomorphism_iff.mpr hL
  have hcoe : (e : V →ₗ[ℝ] V) = L := LinearMap.ext fun _ ↦ rfl
  rw [← hcoe]; exact he.det_eq_one

/-- **Base case (under standard Lean axioms) ($n = 1$):** in real dimension $2$, Gromov's
non-squeezing theorem holds
by area preservation of symplectic maps (Liouville's theorem and the Jacobian change of variables
formula). -/
theorem gromov_nonSqueezing_one {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    {f : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))}
    (hf : (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 1))).IsSymplecticEmbeddingOn
      (symplecticBall 1 R) (symplecticCylinder 1 r) f) : R ≤ r := by
  have hhaar : Measure.IsAddHaarMeasure
      (volume : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hopen : IsOpen (symplecticBall 1 R) := isOpen_symplecticBall 1 R
  have hf' : ∀ x ∈ symplecticBall 1 R,
      HasFDerivWithinAt f (fderiv ℝ f x) (symplecticBall 1 R) x := fun x hx ↦
    ((hf.1.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hdet : ∀ x ∈ symplecticBall 1 R, (fderiv ℝ f x).det = 1 := fun x hx ↦
    det_eq_one_of_preserves_symplecticForm
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 1))) (hf.2.2.2 x hx)
  have hvol_eq : volume (f '' symplecticBall 1 R) = volume (symplecticBall 1 R) := by
    have hlint := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      volume hopen.measurableSet hf' hf.2.2.1 (fun _ ↦ 1)
    rw [setLIntegral_one] at hlint
    rw [hlint, ← setLIntegral_one (s := symplecticBall 1 R)]
    refine setLIntegral_congr_fun hopen.measurableSet fun x hx ↦ ?_
    rw [hdet x hx, abs_one, ENNReal.ofReal_one, one_mul]
  have hsub : f '' symplecticBall 1 R ⊆ symplecticBall 1 r := by
    rw [← symplecticCylinder_one_eq_symplecticBall_one r]; exact hf.2.1.image_subset
  have hvol_le : volume (symplecticBall 1 R) ≤ volume (symplecticBall 1 r) :=
    hvol_eq ▸ measure_mono hsub
  rw [volume_symplecticBall 1 R, volume_symplecticBall 1 r] at hvol_le
  simp only [mul_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    ← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_pow hr.le,
    ← ENNReal.ofReal_mul (sq_nonneg R), ← ENNReal.ofReal_mul (sq_nonneg r)] at hvol_le
  have hR2 : R ^ 2 ≤ r ^ 2 := le_of_mul_le_mul_right
    ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg r) Real.pi_nonneg)).mp hvol_le)
    Real.pi_pos
  nlinarith

private lemma norm_sq_add_pos_of_stdSymplecticForm_ne_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {x y : V × V} (h : stdSymplecticForm x y ≠ 0) :
    0 < ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  by_contra hle
  push Not at hle
  have hx1 : x.1 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg x.1, norm_nonneg x.2])
  have hx2 : x.2 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg x.1, norm_nonneg x.2])
  exact h (by simp [stdSymplecticForm_apply, hx1, hx2])

private lemma sq_mul_norm_sq_le_of_mapsTo_cylinder {n : ℕ} [NeZero n] {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r)
    {L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hmaps : Set.MapsTo L (symplecticBall n R) (symplecticCylinder n r))
    {w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hSpos : 0 < ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)
    (heval : ∀ t : ℝ, (t * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) ^ 2 ≤
      ((L (t • w)).1 0) ^ 2 + ((L (t • w)).2 0) ^ 2) :
    R ^ 2 * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) ≤ r ^ 2 := by
  set S : ℝ := ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2
  by_contra hlt
  push Not at hlt
  set t : ℝ := r / S
  have htpos : 0 < t := div_pos hr hSpos
  have hu_mem : t • w ∈ symplecticBall n R := by
    rw [mem_symplecticBall_iff_sq hR]
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos htpos,
      mul_pow, ← mul_add]
    have hcalc : t ^ 2 * S = r ^ 2 / S := by dsimp [t]; field_simp [hSpos.ne']
    rw [hcalc, div_lt_iff₀ hSpos]
    exact hlt
  have hLu := (mem_symplecticCylinder_iff_sq hr).mp (hmaps hu_mem)
  have hge := heval t
  rw [div_mul_cancel₀ r hSpos.ne'] at hge
  linarith

/-- **Base case (under standard Lean axioms) (linear symplectic maps, all $n \ge 1$):** every linear
symplectic
endomorphism of $\mathbb{R}^{2n}$ mapping $B^{2n}(R)$ into $Z^{2n}(r)$ ($R, r > 0$) satisfies
$R \le r$. -/
theorem gromov_nonSqueezing_linear {n : ℕ} [NeZero n] {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (hL : ∀ u v, (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))) (L u) (L v) =
      stdSymplecticForm u v)
    (hmaps : Set.MapsTo L (symplecticBall n R) (symplecticCylinder n r)) :
    R ≤ r := by
  let V := EuclideanSpace ℝ (Fin n)
  let e₀ : V × V := (EuclideanSpace.single 0 1, 0)
  let f₀ : V × V := (0, EuclideanSpace.single 0 1)
  have hsurj : Surjective L :=
    LinearMap.injective_iff_surjective.mp
      (injective_of_preserves_symplecticForm (stdSymplecticForm (V := V)) hL)
  obtain ⟨a, ha⟩ := hsurj e₀
  obtain ⟨b, hb⟩ := hsurj f₀
  have hσ_ab : stdSymplecticForm a b = 1 := by
    rw [← hL a b, ha, hb, stdSymplecticForm_apply]; simp [e₀, f₀]
  have hnorm_a_pos : 0 < ‖a.1‖ ^ 2 + ‖a.2‖ ^ 2 :=
    norm_sq_add_pos_of_stdSymplecticForm_ne_zero (by rw [hσ_ab]; exact one_ne_zero)
  have hnorm_b_pos : 0 < ‖b.1‖ ^ 2 + ‖b.2‖ ^ 2 := by
    refine norm_sq_add_pos_of_stdSymplecticForm_ne_zero (y := a) fun h ↦ ?_
    simp only [stdSymplecticForm_apply] at h hσ_ab
    rw [real_inner_comm a.2 b.1, real_inner_comm a.1 b.2] at h
    linarith
  have hcoord1 : ∀ u : V × V, (L u).1 0 = ⟪u.1, b.2⟫_ℝ - ⟪u.2, b.1⟫_ℝ := fun u ↦ by
    have h1 : stdSymplecticForm (L u) f₀ = (L u).1 0 := by
      simp [stdSymplecticForm_apply, f₀, EuclideanSpace.inner_single_right]
    rw [← h1, ← hb, hL u b, stdSymplecticForm_apply]
  have hcoord2 : ∀ u : V × V, (L u).2 0 = ⟪a.1, u.2⟫_ℝ - ⟪a.2, u.1⟫_ℝ := fun u ↦ by
    have h2 : stdSymplecticForm e₀ (L u) = (L u).2 0 := by
      rw [stdSymplecticForm_apply]; dsimp only [e₀, V]
      rw [inner_zero_left, sub_zero, real_inner_comm]; simp [EuclideanSpace.inner_single_right]
    rw [← h2, ← ha, hL a u, stdSymplecticForm_apply]
  have hb_bound : R ^ 2 * (‖b.1‖ ^ 2 + ‖b.2‖ ^ 2) ≤ r ^ 2 := by
    let w₁ : V × V := (b.2, -b.1)
    have hw₁ : ‖w₁.1‖ ^ 2 + ‖w₁.2‖ ^ 2 = ‖b.1‖ ^ 2 + ‖b.2‖ ^ 2 := by
      simp only [w₁, norm_neg, add_comm]
    rw [← hw₁]
    refine sq_mul_norm_sq_le_of_mapsTo_cylinder hR hr hmaps (hw₁.symm ▸ hnorm_b_pos) fun t ↦ ?_
    have hval : (L (t • w₁)).1 0 = t * (‖w₁.1‖ ^ 2 + ‖w₁.2‖ ^ 2) := by
      rw [hcoord1, Prod.smul_fst, Prod.smul_snd, inner_smul_left, inner_smul_left]
      simp only [w₁, RCLike.conj_to_real, inner_neg_left, real_inner_self_eq_norm_sq, norm_neg]
      ring
    rw [hval]; linarith [sq_nonneg ((L (t • w₁)).2 0)]
  have ha_bound : R ^ 2 * (‖a.1‖ ^ 2 + ‖a.2‖ ^ 2) ≤ r ^ 2 := by
    let w₂ : V × V := (-a.2, a.1)
    have hw₂ : ‖w₂.1‖ ^ 2 + ‖w₂.2‖ ^ 2 = ‖a.1‖ ^ 2 + ‖a.2‖ ^ 2 := by
      simp only [w₂, norm_neg, add_comm]
    rw [← hw₂]
    refine sq_mul_norm_sq_le_of_mapsTo_cylinder hR hr hmaps (hw₂.symm ▸ hnorm_a_pos) fun t ↦ ?_
    have hval : (L (t • w₂)).2 0 = t * (‖w₂.1‖ ^ 2 + ‖w₂.2‖ ^ 2) := by
      rw [hcoord2, Prod.smul_fst, Prod.smul_snd, inner_smul_right, inner_smul_right]
      simp only [w₂, inner_neg_right, real_inner_self_eq_norm_sq, norm_neg]; ring
    rw [hval]; linarith [sq_nonneg ((L (t • w₂)).1 0)]
  have hone_le : 1 ≤ ‖a.1‖ * ‖b.2‖ + ‖a.2‖ * ‖b.1‖ := by
    rw [stdSymplecticForm_apply] at hσ_ab
    linarith [real_inner_le_norm a.1 b.2, abs_real_inner_le_norm a.2 b.1, neg_le_abs ⟪a.2, b.1⟫_ℝ]
  have hprod_ge : 1 ≤ (‖a.1‖ ^ 2 + ‖a.2‖ ^ 2) * (‖b.1‖ ^ 2 + ‖b.2‖ ^ 2) := by
    nlinarith [sq_nonneg (‖a.1‖ * ‖b.1‖ - ‖a.2‖ * ‖b.2‖)]
  have hmul : (R ^ 2 * (‖a.1‖ ^ 2 + ‖a.2‖ ^ 2)) * (R ^ 2 * (‖b.1‖ ^ 2 + ‖b.2‖ ^ 2)) ≤
      r ^ 2 * r ^ 2 := mul_le_mul ha_bound hb_bound (by positivity) (sq_nonneg r)
  have hR4_le : R ^ 4 ≤ r ^ 4 := by nlinarith [pow_pos hR 4]
  have hR2_le : R ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg R, sq_nonneg r]
  nlinarith

/-- **Under standard Lean axioms, existence witness:** whenever $R \le r$, the identity map
symplectically embeds
$B^{2n}(R)$ into $Z^{2n}(r)$. -/
theorem exists_isSymplecticEmbeddingOn_ball_cylinder_of_le {n : ℕ} [NeZero n] {R r : ℝ}
    (hRr : R ≤ r) :
    ∃ f, (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn
      (symplecticBall n R) (symplecticCylinder n r) f :=
  ⟨id, SymplecticForm.IsSymplecticEmbeddingOn.id.mono_right
    (symplecticBall_subset_symplecticCylinder_of_le hRr)⟩

private noncomputable def diagonalSqueezeWeight (n : ℕ) (c : ℝ) (i : Fin n) : ℝ :=
  if i.val = 0 then c else if i.val = 1 then c⁻¹ else 1

private lemma diagonalSqueezeWeight_ne_zero {n : ℕ} {c : ℝ} (hc : c ≠ 0) (i : Fin n) :
    diagonalSqueezeWeight n c i ≠ 0 := by
  dsimp only [diagonalSqueezeWeight]; split_ifs <;> simp [hc]

private noncomputable def diagonalSqueezeFactor (n : ℕ) (c : ℝ) (hc : c ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ diagonalSqueezeWeight n c i * x i)
      invFun := fun x ↦ WithLp.toLp 2 (fun i ↦ (diagonalSqueezeWeight n c i)⁻¹ * x i)
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun t x ↦ by ext i; simp [mul_left_comm]
      left_inv := fun x ↦ by
        ext i; simp [← mul_assoc, inv_mul_cancel₀ (diagonalSqueezeWeight_ne_zero hc i)]
      right_inv := fun x ↦ by
        ext i; simp [← mul_assoc, mul_inv_cancel₀ (diagonalSqueezeWeight_ne_zero hc i)] }

private lemma det_diagonalSqueezeFactor {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ≠ 0) :
    LinearMap.det ((diagonalSqueezeFactor n c hc : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n))) = 1 := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b
      (diagonalSqueezeFactor n c hc : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)) = Matrix.diagonal (diagonalSqueezeWeight n c) := by
    ext i j; simp [b, LinearMap.toMatrix_apply, diagonalSqueezeFactor, Matrix.diagonal_apply]
  rw [hmat, Matrix.det_diagonal]
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hprod : ∏ i : Fin n, diagonalSqueezeWeight n c i =
      diagonalSqueezeWeight n c i₀ * diagonalSqueezeWeight n c i₁ := by
    rw [← Finset.prod_subset (s₁ := {i₀, i₁}) (Finset.subset_univ _),
      Finset.prod_pair (by simp [i₀, i₁, Fin.ext_iff])]
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have h0 : i.val ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
    have h1 : i.val ≠ 1 := fun h ↦ hi.2 (Fin.ext h)
    simp [diagonalSqueezeWeight, h0, h1]
  rw [hprod]; simp [diagonalSqueezeWeight, i₀, i₁, mul_inv_cancel₀ hc]

private lemma measurePreserving_diagonalSqueezeFactor {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ≠ 0) :
    MeasurePreserving (diagonalSqueezeFactor n c hc) volume volume := by
  refine ⟨(diagonalSqueezeFactor n c hc).continuous.measurable, ?_⟩
  have hdet := det_diagonalSqueezeFactor hn hc
  have hne : LinearMap.det ((diagonalSqueezeFactor n c hc : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n))) ≠ 0 := by rw [hdet]; exact one_ne_zero
  change Measure.map ((diagonalSqueezeFactor n c hc : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin n))) volume = volume
  rw [MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar volume hne, hdet]; simp

/-- **Sharpness (under standard Lean axioms) counterexample ($n \ge 2$):** in every dimension $2n
  \ge
4$ and for any
$R, r > 0$, there is a linear volume-preserving diffeomorphism
$e \in \mathrm{GL}(\mathbb{R}^n \times \mathbb{R}^n)$ mapping $B^{2n}(R)$ into $Z^{2n}(r)$
(scaling $(q_0, p_0)$ by $r / R$ and $(q_1, p_1)$ by $R / r$). Whenever $r < R$, $e$ is not a
symplectic embedding of $B^{2n}(R)$ into $Z^{2n}(r)$, showing volume preservation alone does not
obstruct squeezing. -/
theorem exists_measurePreserving_diffeomorph_mapsTo_symplecticBall_symplecticCylinder
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    ∃ e : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      MeasurePreserving e volume volume ∧
      Set.MapsTo e (symplecticBall n R) (symplecticCylinder n r) ∧
      (r < R → ¬ (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn
        (symplecticBall n R) (symplecticCylinder n r) e) := by
  let c : ℝ := r / R
  have hc_pos : 0 < c := div_pos hr hR
  have hc_ne : c ≠ 0 := hc_pos.ne'
  let S := diagonalSqueezeFactor n c hc_ne
  let e := S.prodCongr S
  refine ⟨e, ?_, ?_, ?_⟩
  · have hS := measurePreserving_diagonalSqueezeFactor hn hc_ne
    have hprod : MeasurePreserving (Prod.map S S) volume volume := by
      rw [Measure.volume_eq_prod]; exact hS.prod hS
    exact hprod
  · intro x hx
    rw [mem_symplecticBall_iff_sq hR] at hx
    rw [mem_symplecticCylinder_iff_sq hr]
    have he1 : (e x).1 0 = c * x.1 0 := by simp [e, S, diagonalSqueezeFactor, diagonalSqueezeWeight]
    have he2 : (e x).2 0 = c * x.2 0 := by simp [e, S, diagonalSqueezeFactor, diagonalSqueezeWeight]
    rw [he1, he2, mul_pow, mul_pow, ← mul_add]
    have hle : (x.1 0) ^ 2 + (x.2 0) ^ 2 ≤ ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 :=
      add_le_add (coord_sq_le_norm_sq x.1 0) (coord_sq_le_norm_sq x.2 0)
    have hlt : c ^ 2 * ((x.1 0) ^ 2 + (x.2 0) ^ 2) < c ^ 2 * R ^ 2 :=
      mul_lt_mul_of_pos_left (lt_of_le_of_lt hle hx) (sq_pos_of_pos hc_pos)
    have hcR : c ^ 2 * R ^ 2 = r ^ 2 := by dsimp [c]; field_simp [hR.ne']
    exact hcR ▸ hlt
  · intro hlt hemp
    let u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := (EuclideanSpace.single 0 1, 0)
    let v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := (0, EuclideanSpace.single 0 1)
    have hpres := hemp.2.2.2 0 (zero_mem_symplecticBall hR) u v
    have hderiv : fderiv ℝ (e : _ → _) 0 = e.toContinuousLinearMap :=
      e.toContinuousLinearMap.fderiv
    rw [hderiv] at hpres
    have hSu : S (EuclideanSpace.single 0 1) = c • EuclideanSpace.single 0 1 := by
      ext i
      by_cases hi : i = 0
      · subst hi; simp [S, diagonalSqueezeFactor, diagonalSqueezeWeight]
      · simp [S, diagonalSqueezeFactor, EuclideanSpace.single, hi]
    have hL : stdSymplecticForm (e u) (e v) = c ^ 2 := by
      change stdSymplecticForm (S (EuclideanSpace.single 0 1), S 0)
        (S 0, S (EuclideanSpace.single 0 1)) = c ^ 2
      rw [map_zero, hSu, stdSymplecticForm_apply]
      simp [norm_smul, abs_of_pos hc_pos, sq]
    have hR_val : stdSymplecticForm u v = 1 := by simp [u, v, stdSymplecticForm_apply]
    have hc_eq : c ^ 2 = 1 := by simpa [hL, hR_val] using hpres
    have hc_lt : c < 1 := (div_lt_one hR).mpr hlt
    nlinarith

/-- Concrete witness under standard Lean axioms in $\mathbb{R}^4$ ($n = 2$): there is a linear
volume-preserving
diffeomorphism squeezing $B^4(2)$ into $Z^4(1)$ that is not a symplectic embedding. -/
theorem exists_volumePreserving_squeezing_two_one :
    ∃ e : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ]
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      MeasurePreserving e volume volume ∧
      Set.MapsTo e (symplecticBall 2 2) (symplecticCylinder 2 1) ∧
      ¬ (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).IsSymplecticEmbeddingOn
        (symplecticBall 2 2) (symplecticCylinder 2 1) e := by
  obtain ⟨e, hmp, hmaps, hnot⟩ :=
    exists_measurePreserving_diffeomorph_mapsTo_symplecticBall_symplecticCylinder
      (n := 2) le_rfl (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
  exact ⟨e, hmp, hmaps, hnot (by norm_num)⟩

end BaseCasesAndSharpness

/-! ### Corollaries of Gromov's Symplectic Non-Squeezing Theorem -/

section NonSqueezingCorollaries

/-- For $n \ge 1$ and positive radii $R, r > 0$, $B^{2n}(R)$ embeds symplectically into
$Z^{2n}(r)$ if and only if $R \le r$. -/
theorem exists_isSymplecticEmbeddingOn_ball_cylinder_iff {n : ℕ} [NeZero n] {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) :
    (∃ f, (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn
      (symplecticBall n R) (symplecticCylinder n r) f) ↔ R ≤ r :=
  ⟨fun ⟨_, hf⟩ ↦ gromov_nonSqueezing hR hr hf, exists_isSymplecticEmbeddingOn_ball_cylinder_of_le⟩

/-- For $n \ge 1$ and $0 < r < R$, there is no symplectic embedding of $B^{2n}(R)$ into
$Z^{2n}(r)$. -/
theorem not_exists_isSymplecticEmbeddingOn_ball_cylinder_of_lt {n : ℕ} [NeZero n] {R r : ℝ}
    (hr : 0 < r) (hlt : r < R) :
    ¬ ∃ f, (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn
      (symplecticBall n R) (symplecticCylinder n r) f :=
  fun ⟨_, hf⟩ ↦ not_le_of_gt hlt (gromov_nonSqueezing (hr.trans hlt) hr hf)

/-- The Gromov width of the open symplectic cylinder $Z^{2n}(r)$ ($n \ge 1$, $r > 0$) is
$\pi r^2$. -/
theorem gromovWidth_symplecticCylinder {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r) :
    gromovWidth n (symplecticCylinder n r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  refine le_antisymm ?_ (ofReal_pi_mul_sq_le_gromovWidth_symplecticCylinder hr)
  refine iSup₂_le fun R hR ↦ iSup_le fun ⟨f, hf⟩ ↦ ?_
  have hRr : R ≤ r := gromov_nonSqueezing hR hr hf
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hRr) Real.pi_nonneg)

/-- The Gromov width of the open symplectic ball $B^{2n}(R)$ ($n \ge 1$, $R > 0$) is
$\pi R^2$. -/
theorem gromovWidth_symplecticBall {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 < R) :
    gromovWidth n (symplecticBall n R) = ENNReal.ofReal (Real.pi * R ^ 2) :=
  le_antisymm
    ((gromovWidth_mono (symplecticBall_subset_symplecticCylinder_of_le le_rfl)).trans_eq
      (gromovWidth_symplecticCylinder hR))
    (ofReal_pi_mul_sq_le_gromovWidth_symplecticBall hR)

/-- Any subset $U \subseteq \mathbb{R}^{2n}$ ($n \ge 1$) satisfying
$B^{2n}(R) \subseteq U \subseteq Z^{2n}(R)$ ($R > 0$) has Gromov width $\pi R^2$. -/
theorem gromovWidth_eq_of_ball_subset_cylinder {n : ℕ} [NeZero n] {R : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hR : 0 < R) (hsub₁ : symplecticBall n R ⊆ U) (hsub₂ : U ⊆ symplecticCylinder n R) :
    gromovWidth n U = ENNReal.ofReal (Real.pi * R ^ 2) :=
  le_antisymm
    ((gromovWidth_mono hsub₂).trans_eq (gromovWidth_symplecticCylinder hR))
    ((ofReal_pi_mul_sq_le_gromovWidth_symplecticBall hR).trans (gromovWidth_mono hsub₁))

end NonSqueezingCorollaries

end TauCeti
