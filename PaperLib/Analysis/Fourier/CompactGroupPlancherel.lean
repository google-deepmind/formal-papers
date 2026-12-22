module

public import PaperLib.Analysis.Fourier.CompactGroupVector
public import PaperLib.Analysis.Interpolation.HilbertRieszThorin

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Hilbert-Space Plancherel Isometry and Inverse Hausdorff–Young Inequality on Compact Groups

This module establishes the Hilbert-space Plancherel and Parseval theory together with the
inverse Hausdorff–Young inequality for Banach- and Hilbert-space-valued Fourier analysis on
compact topological groups over `TauCeti`'s Peter–Weyl skeleton infrastructure
(`TauCeti.IrrepModel`, `TauCeti.IsIrrepSkeleton`, `TauCeti.haarProb`) and the weighted
matrix-coefficient sequence spaces `CompactGroupHarmonic.SchattenSeq` of
`PaperLib.Analysis.Fourier.CompactGroupVector`:

1. **Hilbert-space Plancherel, Parseval, and $L^2$ Fourier synthesis**:
   `CompactGroupHarmonic.vecFourierSynthesisLp`,
   `CompactGroupHarmonic.inner_vecFourierSynthesisLp`,
   `CompactGroupHarmonic.norm_sq_vecFourierSynthesisLp`,
   `CompactGroupHarmonic.integral_inner_vecFourierSynthesis`,
   `CompactGroupHarmonic.integral_norm_sq_vecFourierSynthesis`,
   `CompactGroupHarmonic.sum_norm_sq_lpFourierSesq_le`,
   `CompactGroupHarmonic.memSchattenSeq_lpFourierSesq`,
   `CompactGroupHarmonic.lpToSchattenTwo`, `CompactGroupHarmonic.hilbertFourierSynthesis`,
   `CompactGroupHarmonic.lpToSchattenTwoEquiv`,
   `CompactGroupHarmonic.tsum_norm_sq_lpFourierSesq`, and
   `CompactGroupHarmonic.tsum_inner_lpFourierSesq`, establishing the linear isometric equivalence
   $L^2(G; E) \simeq \mathscr{S}_2(\mathrm{models}, E)$ for any complex Hilbert space $E$.
2. **Hilbert-space inverse Hausdorff–Young inequality ($1 \le p \le 2$)**:
   `CompactGroupHarmonic.eLpNorm_vecFourierSynthesis_le`,
   `CompactGroupHarmonic.exists_lp_fourierSesq_eq_of_memSchattenSeq`, and
   `CompactGroupHarmonic.memLp_and_eLpNorm_le_of_memSchattenSeq`, interpolating between the
   $(1, \infty)$ uniform synthesis bound and the $(2, 2)$ Plancherel isometry via
   `MeasureTheory.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_hilbert_of_ne_top` and extending by Cauchy
   convergence along countable support exhaustions to $\mathscr{S}_p(\mathrm{models}, E) \to
   L^{p'}(G; E)$.

## Main declarations

* `CompactGroupHarmonic.vecFourierSynthesisLp`,
  `CompactGroupHarmonic.coeFn_vecFourierSynthesisLp`: separability-free $L^p(G; E)$ representative
  of finite-support vector Fourier synthesis.
* `CompactGroupHarmonic.inner_vecFourierSynthesisLp`,
  `CompactGroupHarmonic.integral_inner_vecFourierSynthesis`: $L^2(G; E)$ inner product pairing
  between finite-support vector Fourier synthesis and an $L^2$ function.
* `CompactGroupHarmonic.norm_sq_vecFourierSynthesisLp`,
  `CompactGroupHarmonic.integral_norm_sq_vecFourierSynthesis`: exact squared $L^2$ norm of
  finite-support vector Fourier synthesis via Schur orthogonality.
* `CompactGroupHarmonic.sum_norm_sq_lpFourierSesq_le`,
  `CompactGroupHarmonic.memSchattenSeq_lpFourierSesq`: finite-subset Bessel inequality and
  $\mathscr{S}_2$ membership for $L^2(G; E)$ Fourier coefficients.
* `CompactGroupHarmonic.lpToSchattenTwo`, `CompactGroupHarmonic.hilbertFourierSynthesis`,
  `CompactGroupHarmonic.lpFourierSesq_hilbertFourierSynthesis`,
  `CompactGroupHarmonic.hilbertFourierSynthesis_lpToSchattenTwo`,
  `CompactGroupHarmonic.lpToSchattenTwo_hilbertFourierSynthesis`,
  `CompactGroupHarmonic.lpToSchattenTwoEquiv`, `CompactGroupHarmonic.lpToSchattenTwoEquiv_apply`,
  `CompactGroupHarmonic.lpToSchattenTwoEquiv_symm_apply`: isometric Fourier analysis and orthogonal
  series synthesis between $L^2(G; E)$ and $\mathscr{S}_2(\mathrm{models}, E)$.
* `CompactGroupHarmonic.tsum_norm_sq_lpFourierSesq`,
  `CompactGroupHarmonic.tsum_inner_lpFourierSesq`: Hilbert-space Plancherel and polarized Parseval
  identities on $L^2(G; E)$.
* `CompactGroupHarmonic.eLpNorm_vecFourierSynthesis_le`: finite-support inverse Hausdorff–Young
  inequality for $1 \le p \le 2$ and Hölder conjugate $q$.
* `CompactGroupHarmonic.exists_lp_fourierSesq_eq_of_memSchattenSeq`,
  `CompactGroupHarmonic.memLp_and_eLpNorm_le_of_memSchattenSeq`: infinite-series inverse
  Hausdorff–Young synthesis and $L^q$ regularity for $\mathscr{S}_p(\mathrm{models}, E)$
  ($1 \le p \le 2$).

## References

* Yaogan Mensah, *Sobolev spaces of vector-valued functions on compact groups*, arXiv:2406.10191
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory TauCeti Topology
open scoped ENNReal InnerProductSpace NNReal

namespace CompactGroupHarmonic

/-! ### Hilbert-space Plancherel isometry and Parseval identities -/

section SynthesisLp

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E]

private lemma memLp_continuousMap (p : ℝ≥0∞) (f : C(G, E)) :
    MemLp f p (haarProb G) :=
  MemLp.of_bound (integrable_continuousMap G f).aestronglyMeasurable ‖f‖
    (Eventually.of_forall f.norm_coe_le_norm)

variable [NormedSpace ℂ E]

/-- Separability-free class in `Lp E p (haarProb G)` of the finite-support vector Fourier synthesis
`vecFourierSynthesis models S φ`. -/
noncomputable def vecFourierSynthesisLp {ι : Type*} (models : ι → IrrepModel ℂ G)
    (p : ℝ≥0∞) (S : Finset ι) (φ : SchattenSesq models E) : Lp E p (haarProb G) :=
  (memLp_continuousMap p (vecFourierSynthesis models S φ)).toLp
    (vecFourierSynthesis models S φ)

/-- Unfolding identity for `vecFourierSynthesisLp`. -/
theorem vecFourierSynthesisLp_def {ι : Type*} (models : ι → IrrepModel ℂ G)
    (p : ℝ≥0∞) (S : Finset ι) (φ : SchattenSesq models E) :
    vecFourierSynthesisLp models p S φ =
      (MemLp.of_bound
        (integrable_continuousMap G (vecFourierSynthesis models S φ)).aestronglyMeasurable
        ‖vecFourierSynthesis models S φ‖
        (Eventually.of_forall (vecFourierSynthesis models S φ).norm_coe_le_norm)).toLp
        (vecFourierSynthesis models S φ) :=
  (rfl)

/-- Almost-everywhere agreement of `vecFourierSynthesisLp models p S φ` with the continuous
synthesis function `vecFourierSynthesis models S φ`. -/
theorem coeFn_vecFourierSynthesisLp {ι : Type*} (models : ι → IrrepModel ℂ G)
    (p : ℝ≥0∞) (S : Finset ι) (φ : SchattenSesq models E) :
    (vecFourierSynthesisLp models p S φ : G → E) =ᵐ[haarProb G] vecFourierSynthesis models S φ :=
  (memLp_continuousMap p (vecFourierSynthesis models S φ)).coeFn_toLp

end SynthesisLp

section HilbertPlancherel

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Bochner-integral inner product pairing between `vecFourierSynthesis models S φ` and
`f : Lp E 2 (haarProb G)`. -/
theorem integral_inner_vecFourierSynthesis {ι : Type*} (models : ι → IrrepModel ℂ G)
    (S : Finset ι) (φ : SchattenSesq models E) (f : Lp E 2 (haarProb G)) :
    ∫ x : G, ⟪vecFourierSynthesis models S φ x, f x⟫_ℂ ∂haarProb G =
      ∑ i ∈ S, ((models i).dim : ℂ) *
        ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
          ⟪φ i ((models i).basis b) ((models i).basis a),
            lpFourierSesq (models i) f ((models i).basis b) ((models i).basis a)⟫_ℂ := by
  let g : C(G, E) := vecFourierSynthesis models S φ
  have hf_int : Integrable f (haarProb G) := (Lp.memLp f).integrable one_le_two
  have hpoint : (fun x : G ↦ ⟪g x, f x⟫_ℂ) =
      fun x : G ↦ ∑ i ∈ S, ((models i).dim : ℂ) *
        ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
          ⟪φ i ((models i).basis b) ((models i).basis a),
            ⟪((models i).rep x).adjoint ((models i).basis b),
              (models i).basis a⟫_ℂ • f x⟫_ℂ := by
    ext x
    simp only [g, vecFourierSynthesis_apply, sum_inner, inner_smul_left,
      Complex.conj_natCast]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left, inner_smul_right]
  rw [hpoint]
  have hint_term : ∀ (i : ι) (a b : Fin (models i).dim),
      Integrable (fun x : G ↦
        ⟪φ i ((models i).basis b) ((models i).basis a),
          ⟪((models i).rep x).adjoint ((models i).basis b),
            (models i).basis a⟫_ℂ • f x⟫_ℂ) (haarProb G) := fun i a b ↦
    (innerSL ℂ (φ i ((models i).basis b) ((models i).basis a))).integrable_comp
      (integrable_adjoint_inner_smul (models i) hf_int
        ((models i).basis b) ((models i).basis a))
  have hint_i : ∀ i : ι, Integrable (fun x : G ↦ ((models i).dim : ℂ) *
      ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
        ⟪φ i ((models i).basis b) ((models i).basis a),
          ⟪((models i).rep x).adjoint ((models i).basis b),
            (models i).basis a⟫_ℂ • f x⟫_ℂ) (haarProb G) := fun i ↦
    (integrable_finsetSum _ fun a _ ↦
      integrable_finsetSum _ fun b _ ↦ hint_term i a b).const_mul _
  rw [integral_finsetSum S fun i _ ↦ hint_i i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul]
  congr 1
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_term i a b]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ hint_term i a b]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hcomm :=
    (innerSL ℂ (φ i ((models i).basis b) ((models i).basis a))).integral_comp_comm
      (integrable_adjoint_inner_smul (models i) hf_int
        ((models i).basis b) ((models i).basis a))
  simpa only [innerSL_apply_apply, lpFourierSesq_apply, fourierSesqFun_def] using hcomm

/-- Inner product in `Lp E 2 (haarProb G)` between `vecFourierSynthesisLp models 2 S φ` and
`f : Lp E 2 (haarProb G)`. -/
theorem inner_vecFourierSynthesisLp {ι : Type*} (models : ι → IrrepModel ℂ G)
    (S : Finset ι) (φ : SchattenSesq models E) (f : Lp E 2 (haarProb G)) :
    ⟪vecFourierSynthesisLp models 2 S φ, f⟫_ℂ =
      ∑ i ∈ S, ((models i).dim : ℂ) *
        ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
          ⟪φ i ((models i).basis b) ((models i).basis a),
            lpFourierSesq (models i) f ((models i).basis b) ((models i).basis a)⟫_ℂ := by
  rw [L2.inner_def]
  have hae : (fun x : G ↦ ⟪(vecFourierSynthesisLp models 2 S φ : G → E) x, f x⟫_ℂ) =ᵐ[haarProb G]
      fun x : G ↦ ⟪vecFourierSynthesis models S φ x, f x⟫_ℂ :=
    (coeFn_vecFourierSynthesisLp models 2 S φ).mono fun x hx ↦ by
      dsimp only
      rw [hx]
  rw [integral_congr_ae hae]
  exact integral_inner_vecFourierSynthesis models S φ f

/-- Squared $L^2$ norm of `vecFourierSynthesisLp models 2 S φ` over an irreducible skeleton
`h : IsIrrepSkeleton models`, by Schur synthesis orthogonality. -/
theorem norm_sq_vecFourierSynthesisLp {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (S : Finset ι) (φ : SchattenSesq models E) :
    ‖vecFourierSynthesisLp models 2 S φ‖ ^ 2 =
      ∑ i ∈ S, ((models i).dim : ℝ) *
        ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
          ‖φ i ((models i).basis b) ((models i).basis a)‖ ^ 2 := by
  classical
  let g : Lp E 2 (haarProb G) := vecFourierSynthesisLp models 2 S φ
  rw [@norm_sq_eq_re_inner ℂ _ _ _ _ g, inner_vecFourierSynthesisLp models S φ g, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero]
  congr 1
  rw [← RCLike.re_to_complex, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hcoeff : lpFourierSesq (models i) g ((models i).basis b) ((models i).basis a) =
      φ i ((models i).basis b) ((models i).basis a) := by
    rw [lpFourierSesq_apply,
      fourierSesqFun_congr_ae (models i) (coeFn_vecFourierSynthesisLp models 2 S φ),
      fourierSesqFun_vecFourierSynthesis h S φ i, ite_eq_left hi]
  rw [hcoeff]
  exact (@norm_sq_eq_re_inner ℂ _ _ _ _ (φ i ((models i).basis b) ((models i).basis a))).symm

/-- Bochner-integral squared $L^2$ norm of `vecFourierSynthesis models S φ` over an irreducible
skeleton `h : IsIrrepSkeleton models`. -/
theorem integral_norm_sq_vecFourierSynthesis {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (S : Finset ι) (φ : SchattenSesq models E) :
    ∫ x : G, ‖vecFourierSynthesis models S φ x‖ ^ 2 ∂haarProb G =
      ∑ i ∈ S, ((models i).dim : ℝ) *
        ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
          ‖φ i ((models i).basis b) ((models i).basis a)‖ ^ 2 := by
  let g : Lp E 2 (haarProb G) := vecFourierSynthesisLp models 2 S φ
  rw [← norm_sq_vecFourierSynthesisLp h S φ, @norm_sq_eq_re_inner ℂ _ _ _ _ g, L2.inner_def]
  have hint : Integrable (fun x : G ↦ ⟪(g : G → E) x, (g : G → E) x⟫_ℂ) (haarProb G) :=
    L2.integrable_inner g g
  have hre := (RCLike.reCLM (K := ℂ)).integral_comp_comm hint
  change ∫ x : G, ‖vecFourierSynthesis models S φ x‖ ^ 2 ∂haarProb G =
    RCLike.reCLM (∫ x : G, ⟪(g : G → E) x, (g : G → E) x⟫_ℂ ∂haarProb G)
  rw [← hre]
  refine integral_congr_ae ((coeFn_vecFourierSynthesisLp models 2 S φ).symm.mono fun x hx ↦ ?_)
  dsimp only [Function.comp_apply, RCLike.reCLM_apply]
  rw [hx]
  exact @norm_sq_eq_re_inner ℂ _ _ _ _ (g x)

/-- Bessel's inequality on finite subsets `S : Finset ι` for `lpFourierSesq`:
`∑ i ∈ S, (models i).dim * ∑ a, ∑ b, ‖lpFourierSesq (models i) f (basis b) (basis a)‖ ^ 2 ≤
‖f‖ ^ 2`. -/
theorem sum_norm_sq_lpFourierSesq_le {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (S : Finset ι) (f : Lp E 2 (haarProb G)) :
    ∑ i ∈ S, ((models i).dim : ℝ) *
      ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
        ‖lpFourierSesq (models i) f ((models i).basis b) ((models i).basis a)‖ ^ 2 ≤
      ‖f‖ ^ 2 := by
  let φ : SchattenSesq models E := fun i ↦ lpFourierSesq (models i) f
  let g : Lp E 2 (haarProb G) := vecFourierSynthesisLp models 2 S φ
  set A : ℝ := ∑ i ∈ S, ((models i).dim : ℝ) *
    ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
      ‖φ i ((models i).basis b) ((models i).basis a)‖ ^ 2
  have hg_sq : ‖g‖ ^ 2 = A := norm_sq_vecFourierSynthesisLp h S φ
  have hinner_gf : ⟪g, f⟫_ℂ = (A : ℂ) := by
    rw [inner_vecFourierSynthesisLp models S φ f]
    push_cast [A]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
  have hre : RCLike.re ⟪f, g⟫_ℂ = A := by
    rw [← inner_conj_symm f g, RCLike.conj_re, hinner_gf]
    exact Complex.ofReal_re A
  have hsub : ‖f - g‖ ^ 2 = ‖f‖ ^ 2 - A := by
    rw [norm_sub_sq (𝕜 := ℂ) f g, hre, hg_sq]
    ring
  have hnonneg : 0 ≤ ‖f - g‖ ^ 2 := sq_nonneg _
  linarith

/-- Membership of `fun i ↦ lpFourierSesq (models i) f` in `SchattenSeq models 2 E` for every
`f : Lp E 2 (haarProb G)`. -/
theorem memSchattenSeq_lpFourierSesq {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (f : Lp E 2 (haarProb G)) :
    MemSchattenSeq models 2 fun i : ι ↦ lpFourierSesq (models i) f := by
  rw [memSchattenSeq_two_iff]
  refine summable_of_sum_le (c := ‖f‖ ^ 2) (fun i ↦ ?_) fun S ↦ ?_
  · refine mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · exact sum_norm_sq_lpFourierSesq_le h S f

private noncomputable def synthSingleLp {ι : Type*} (models : ι → IrrepModel ℂ G)
    (φ : SchattenSeq models 2 E) (i : ι) : Lp E 2 (haarProb G) :=
  vecFourierSynthesisLp models 2 {i} φ.toSesq

omit [CompleteSpace E] in
private lemma synthSingleLp_add {ι : Type*} (models : ι → IrrepModel ℂ G)
    (φ₁ φ₂ : SchattenSeq models 2 E) (i : ι) :
    synthSingleLp models (φ₁ + φ₂) i =
      synthSingleLp models φ₁ i + synthSingleLp models φ₂ i := by
  refine Lp.ext ?_
  dsimp only [synthSingleLp]
  filter_upwards [coeFn_vecFourierSynthesisLp models 2 {i} (φ₁ + φ₂).toSesq,
    Lp.coeFn_add (vecFourierSynthesisLp models 2 {i} φ₁.toSesq)
      (vecFourierSynthesisLp models 2 {i} φ₂.toSesq),
    coeFn_vecFourierSynthesisLp models 2 {i} φ₁.toSesq,
    coeFn_vecFourierSynthesisLp models 2 {i} φ₂.toSesq] with x hx hadd hx₁ hx₂
  rw [hx, hadd, Pi.add_apply, hx₁, hx₂]
  simp only [vecFourierSynthesis_apply, SchattenSeq.add_toSesq, Pi.add_apply,
    LinearMap.add_apply, smul_add, Finset.sum_add_distrib]

omit [CompleteSpace E] in
private lemma synthSingleLp_smul {ι : Type*} (models : ι → IrrepModel ℂ G)
    (c : ℂ) (φ : SchattenSeq models 2 E) (i : ι) :
    synthSingleLp models (c • φ) i = c • synthSingleLp models φ i := by
  refine Lp.ext ?_
  dsimp only [synthSingleLp]
  filter_upwards [coeFn_vecFourierSynthesisLp models 2 {i} (c • φ).toSesq,
    Lp.coeFn_smul c (vecFourierSynthesisLp models 2 {i} φ.toSesq),
    coeFn_vecFourierSynthesisLp models 2 {i} φ.toSesq] with x hx hsmul hx₁
  rw [hx, hsmul, Pi.smul_apply, hx₁]
  simp only [vecFourierSynthesis_apply, SchattenSeq.smul_toSesq, Pi.smul_apply,
    LinearMap.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun b _ ↦ ?_
  have hmul : ((models j).dim : ℂ) *
      (⟪(models j).rep x ((models j).basis a), (models j).basis b⟫_ℂ * c) =
      c * (((models j).dim : ℂ) *
        ⟪(models j).rep x ((models j).basis a), (models j).basis b⟫_ℂ) := by ring
  simp only [smul_smul]
  rw [hmul]

private lemma inner_synthSingleLp_eq_zero {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (φ : SchattenSeq models 2 E) {i j : ι} (hij : i ≠ j) :
    ⟪synthSingleLp models φ i, synthSingleLp models φ j⟫_ℂ = 0 := by
  classical
  rw [synthSingleLp, inner_vecFourierSynthesisLp models {i} φ.toSesq (synthSingleLp models φ j),
    Finset.sum_singleton]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_)
  have hfour : lpFourierSesq (models i) (synthSingleLp models φ j)
      ((models i).basis b) ((models i).basis a) = 0 := by
    rw [synthSingleLp, lpFourierSesq_apply,
      fourierSesqFun_congr_ae (models i) (coeFn_vecFourierSynthesisLp models 2 {j} φ.toSesq),
      fourierSesqFun_vecFourierSynthesis h {j} φ.toSesq i,
      ite_eq_right (Finset.notMem_singleton.2 hij)]
  rw [hfour, inner_zero_right]

private lemma norm_sq_synthSingleLp {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (φ : SchattenSeq models 2 E) (i : ι) :
    ‖synthSingleLp models φ i‖ ^ 2 =
      ((models i).dim : ℝ) *
        ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
          ‖φ.toSesq i ((models i).basis b) ((models i).basis a)‖ ^ 2 := by
  simpa only [synthSingleLp, Finset.sum_singleton] using
    norm_sq_vecFourierSynthesisLp h {i} φ.toSesq

private lemma norm_sum_sq_synthSingleLp {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (φ : SchattenSeq models 2 E) (S : Finset ι) :
    ‖∑ i ∈ S, synthSingleLp models φ i‖ ^ 2 = ∑ i ∈ S, ‖synthSingleLp models φ i‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, sum_inner]
  simp_rw [inner_sum]
  have hdiag : ∀ i ∈ S, ∑ j ∈ S, ⟪synthSingleLp models φ i, synthSingleLp models φ j⟫_ℂ =
      ⟪synthSingleLp models φ i, synthSingleLp models φ i⟫_ℂ := by
    intro i hi
    refine Finset.sum_eq_single i (fun j _ hji ↦ inner_synthSingleLp_eq_zero h φ hji.symm)
      fun hni ↦ absurd hi hni
  rw [Finset.sum_congr rfl hdiag, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (@norm_sq_eq_re_inner ℂ _ _ _ _ (synthSingleLp models φ i)).symm

private lemma summable_synthSingleLp {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (φ : SchattenSeq models 2 E) :
    Summable (synthSingleLp models φ) := by
  have hsq_sum : Summable fun i : ι ↦ ‖synthSingleLp models φ i‖ ^ 2 := by
    have hmem := (memSchattenSeq_two_iff models φ.toSesq).1 φ.mem_schatten
    exact hmem.congr fun i ↦ (norm_sq_synthSingleLp h φ i).symm
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hsq_sum (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s, fun t ht ↦ ?_⟩
  have hlt : ‖∑ i ∈ t, synthSingleLp models φ i‖ ^ 2 < ε ^ 2 := by
    rw [norm_sum_sq_synthSingleLp h φ t]
    exact (le_abs_self _).trans_lt (hs t ht)
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt

private lemma norm_tsum_synthSingleLp {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (φ : SchattenSeq models 2 E) :
    ‖∑' i : ι, synthSingleLp models φ i‖ = ‖φ‖ := by
  have hsum := summable_synthSingleLp h φ
  have hsq_sum : Summable fun i : ι ↦ ‖synthSingleLp models φ i‖ ^ 2 := by
    have hmem := (memSchattenSeq_two_iff models φ.toSesq).1 φ.mem_schatten
    exact hmem.congr fun i ↦ (norm_sq_synthSingleLp h φ i).symm
  have ht1 : Tendsto (fun S : Finset ι ↦ ‖∑ i ∈ S, synthSingleLp models φ i‖ ^ 2)
      (SummationFilter.unconditional ι).filter (𝓝 (‖∑' i : ι, synthSingleLp models φ i‖ ^ 2)) :=
    (continuous_norm.pow 2).tendsto _ |>.comp hsum.hasSum
  have ht2 : Tendsto (fun S : Finset ι ↦ ‖∑ i ∈ S, synthSingleLp models φ i‖ ^ 2)
      (SummationFilter.unconditional ι).filter (𝓝 (∑' i : ι, ‖synthSingleLp models φ i‖ ^ 2)) := by
    have hs : Tendsto (fun S : Finset ι ↦ ∑ i ∈ S, ‖synthSingleLp models φ i‖ ^ 2)
        (SummationFilter.unconditional ι).filter
        (𝓝 (∑' i : ι, ‖synthSingleLp models φ i‖ ^ 2)) :=
      hsq_sum.hasSum
    simp_rw [← norm_sum_sq_synthSingleLp h φ] at hs
    exact hs
  have hsq_eq : ‖∑' i : ι, synthSingleLp models φ i‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [tendsto_nhds_unique ht1 ht2]
    have hφ_sq := schattenSeq_norm_rpow_eq (by norm_num) ENNReal.ofNat_ne_top φ
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hφ_sq
    rw [hφ_sq]
    exact tsum_congr fun i ↦ norm_sq_synthSingleLp h φ i
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq_eq

/-- Orthogonal series Fourier synthesis `SchattenSeq models 2 E →ₗᵢ[ℂ] Lp E 2 (haarProb G)`
mapping `φ` to `∑' i, vecFourierSynthesisLp models 2 {i} φ.toSesq`. -/
noncomputable def hilbertFourierSynthesis {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) :
    SchattenSeq models 2 E →ₗᵢ[ℂ] Lp E 2 (haarProb G) where
  toFun φ := ∑' i : ι, synthSingleLp models φ i
  map_add' φ₁ φ₂ := by
    simp_rw [synthSingleLp_add]
    exact (summable_synthSingleLp h φ₁).tsum_add (summable_synthSingleLp h φ₂)
  map_smul' c φ := by
    simp_rw [synthSingleLp_smul]
    exact (summable_synthSingleLp h φ).tsum_const_smul c
  norm_map' φ := norm_tsum_synthSingleLp h φ

private noncomputable def lpFourierSesqCLM {ι : Type*} (models : ι → IrrepModel ℂ G)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (i₀ : ι)
    (ξ η : EuclideanSpace ℂ (Fin (models i₀).dim)) :
    Lp E q (haarProb G) →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ lpFourierSesq (models i₀) f ξ η
      map_add' := fun f₁ f₂ ↦ by
        rw [lpFourierSesq_add, LinearMap.add_apply, LinearMap.add_apply]
      map_smul' := fun c f ↦ by
        rw [lpFourierSesq_smul, LinearMap.smul_apply, LinearMap.smul_apply, RingHom.id_apply] }
    (‖ξ‖ * ‖η‖) fun f ↦ by
      change ‖lpFourierSesq (models i₀) f ξ η‖ ≤ ‖ξ‖ * ‖η‖ * ‖f‖
      rw [lpFourierSesq_apply]
      refine (norm_fourierSesqFun_le (models i₀)
        ((Lp.memLp f).integrable (Fact.out : 1 ≤ q)) ξ η).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg ξ) (norm_nonneg η))
      have hint := Lp.integral_norm_le_mul_norm f
      simpa using hint

/-- Recovery of sesquilinear Fourier coefficients for `hilbertFourierSynthesis`:
`lpFourierSesq (models i) (hilbertFourierSynthesis h φ) = φ.toSesq i`. -/
@[simp]
theorem lpFourierSesq_hilbertFourierSynthesis {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (φ : SchattenSeq models 2 E) (i : ι) :
    lpFourierSesq (models i) (hilbertFourierSynthesis h φ) = φ.toSesq i := by
  classical
  ext ξ η
  have hsum : HasSum (synthSingleLp models φ) (hilbertFourierSynthesis h φ) :=
    (summable_synthSingleLp h φ).hasSum
  have hL : HasSum (fun j : ι ↦ lpFourierSesq (models i) (synthSingleLp models φ j) ξ η)
      (lpFourierSesq (models i) (hilbertFourierSynthesis h φ) ξ η) :=
    (lpFourierSesqCLM models (2 : ℝ≥0∞) i ξ η).hasSum hsum
  have hterm : (fun j : ι ↦ lpFourierSesq (models i) (synthSingleLp models φ j) ξ η) =
      fun j : ι ↦ if j = i then φ.toSesq i ξ η else 0 := by
    ext j
    rw [synthSingleLp, lpFourierSesq_apply,
      fourierSesqFun_congr_ae (models i) (coeFn_vecFourierSynthesisLp models 2 {j} φ.toSesq),
      fourierSesqFun_vecFourierSynthesis h {j} φ.toSesq i]
    simp only [Finset.mem_singleton, eq_comm]
  rw [hterm] at hL
  exact hL.unique (hasSum_ite_eq i (φ.toSesq i ξ η))

/-- Fourier analysis linear isometry `Lp E 2 (haarProb G) →ₗᵢ[ℂ] SchattenSeq models 2 E`
sending `f` to `⟨fun i ↦ lpFourierSesq (models i) f, memSchattenSeq_lpFourierSesq h f⟩`. -/
@[expose]
noncomputable def lpToSchattenTwo {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) :
    Lp E 2 (haarProb G) →ₗᵢ[ℂ] SchattenSeq models 2 E where
  toFun f := ⟨fun i ↦ lpFourierSesq (models i) f, memSchattenSeq_lpFourierSesq h f⟩
  map_add' f₁ f₂ := SchattenSeq.ext (funext fun i ↦ lpFourierSesq_add (models i) f₁ f₂)
  map_smul' c f := SchattenSeq.ext (funext fun i ↦ lpFourierSesq_smul (models i) c f)
  norm_map' f := by
    let ψ : SchattenSeq models 2 E :=
      ⟨fun i ↦ lpFourierSesq (models i) f, memSchattenSeq_lpFourierSesq h f⟩
    have hdiff : f - hilbertFourierSynthesis h ψ = 0 := by
      refine eq_zero_of_lpFourierSesq_eq_zero h 2 fun i ↦ ?_
      rw [lpFourierSesq_sub, lpFourierSesq_hilbertFourierSynthesis h ψ i]
      exact sub_self _
    have heq : f = hilbertFourierSynthesis h ψ := sub_eq_zero.mp hdiff
    conv_rhs => rw [heq]
    exact ((hilbertFourierSynthesis h).norm_map ψ).symm

/-- Projection identity for `lpToSchattenTwo`. -/
@[simp]
theorem lpToSchattenTwo_toSesq {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (f : Lp E 2 (haarProb G)) (i : ι) :
    (lpToSchattenTwo h f).toSesq i = lpFourierSesq (models i) f :=
  rfl

/-- Left inverse identity: `hilbertFourierSynthesis h (lpToSchattenTwo h f) = f`. -/
@[simp]
theorem hilbertFourierSynthesis_lpToSchattenTwo {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (f : Lp E 2 (haarProb G)) :
    hilbertFourierSynthesis h (lpToSchattenTwo h f) = f := by
  refine sub_eq_zero.mp (eq_zero_of_lpFourierSesq_eq_zero h 2 fun i ↦ ?_)
  rw [lpFourierSesq_sub, lpFourierSesq_hilbertFourierSynthesis, lpToSchattenTwo_toSesq, sub_self]

/-- Right inverse identity: `lpToSchattenTwo h (hilbertFourierSynthesis h φ) = φ`. -/
@[simp]
theorem lpToSchattenTwo_hilbertFourierSynthesis {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (φ : SchattenSeq models 2 E) :
    lpToSchattenTwo h (hilbertFourierSynthesis h φ) = φ :=
  SchattenSeq.ext (funext fun i ↦ lpFourierSesq_hilbertFourierSynthesis h φ i)

/-- Hilbert-space Plancherel linear isometric equivalence
`Lp E 2 (haarProb G) ≃ₗᵢ[ℂ] SchattenSeq models 2 E` over an irreducible skeleton
`h : IsIrrepSkeleton models`. -/
@[expose]
noncomputable def lpToSchattenTwoEquiv {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) :
    Lp E 2 (haarProb G) ≃ₗᵢ[ℂ] SchattenSeq models 2 E where
  toLinearEquiv :=
    { toFun := lpToSchattenTwo h
      invFun := hilbertFourierSynthesis h
      left_inv := hilbertFourierSynthesis_lpToSchattenTwo h
      right_inv := lpToSchattenTwo_hilbertFourierSynthesis h
      map_add' := LinearIsometry.map_add (lpToSchattenTwo h)
      map_smul' := LinearIsometry.map_smul (lpToSchattenTwo h) }
  norm_map' := (lpToSchattenTwo h).norm_map

/-- Forward evaluation of `lpToSchattenTwoEquiv`. -/
@[simp]
theorem lpToSchattenTwoEquiv_apply {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (f : Lp E 2 (haarProb G)) :
    lpToSchattenTwoEquiv h f = lpToSchattenTwo h f :=
  rfl

/-- Inverse evaluation of `lpToSchattenTwoEquiv`. -/
@[simp]
theorem lpToSchattenTwoEquiv_symm_apply {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (φ : SchattenSeq models 2 E) :
    (lpToSchattenTwoEquiv h).symm φ = hilbertFourierSynthesis h φ :=
  rfl

/-- Hilbert-space Plancherel identity on `Lp E 2 (haarProb G)`:
`∑' i, (models i).dim * ∑ a, ∑ b, ‖lpFourierSesq (models i) f (basis b) (basis a)‖ ^ 2 = ‖f‖ ^ 2`.
-/
theorem tsum_norm_sq_lpFourierSesq {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (f : Lp E 2 (haarProb G)) :
    (∑' i : ι, ((models i).dim : ℝ) *
      ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
        ‖lpFourierSesq (models i) f ((models i).basis b) ((models i).basis a)‖ ^ 2) =
      ‖f‖ ^ 2 := by
  have hnorm : ‖lpToSchattenTwo h f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [(lpToSchattenTwo h).norm_map f]
  have hrpow := schattenSeq_norm_rpow_eq (by norm_num) ENNReal.ofNat_ne_top (lpToSchattenTwo h f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, lpToSchattenTwo_toSesq] at hrpow
  exact hrpow.symm.trans hnorm

/-- Hilbert-space polarized Parseval identity on `Lp E 2 (haarProb G)`:
`∑' i, (models i).dim * ∑ a, ∑ b, ⟪lpFourierSesq (models i) f₁ (basis b) (basis a),
lpFourierSesq (models i) f₂ (basis b) (basis a)⟫_ℂ = ⟪f₁, f₂⟫_ℂ`. -/
theorem tsum_inner_lpFourierSesq {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (f₁ f₂ : Lp E 2 (haarProb G)) :
    (∑' i : ι, ((models i).dim : ℂ) *
      ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
        ⟪lpFourierSesq (models i) f₁ ((models i).basis b) ((models i).basis a),
          lpFourierSesq (models i) f₂ ((models i).basis b) ((models i).basis a)⟫_ℂ) =
      ⟪f₁, f₂⟫_ℂ := by
  let v : ι → Lp E 2 (haarProb G) := synthSingleLp models (lpToSchattenTwo h f₂)
  have hv_sum : HasSum v f₂ := by
    have hs := (summable_synthSingleLp h (lpToSchattenTwo h f₂)).hasSum
    change HasSum v (hilbertFourierSynthesis h (lpToSchattenTwo h f₂)) at hs
    rwa [hilbertFourierSynthesis_lpToSchattenTwo h f₂] at hs
  have hinner_sum : HasSum (fun i : ι ↦ ⟪f₁, v i⟫_ℂ) ⟪f₁, f₂⟫_ℂ :=
    (innerSL ℂ f₁).hasSum hv_sum
  have hterm : (fun i : ι ↦ ⟪f₁, v i⟫_ℂ) = fun i : ι ↦ ((models i).dim : ℂ) *
      ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
        ⟪lpFourierSesq (models i) f₁ ((models i).basis b) ((models i).basis a),
          lpFourierSesq (models i) f₂ ((models i).basis b) ((models i).basis a)⟫_ℂ := by
    ext i
    rw [← inner_conj_symm f₁ (v i)]
    simp only [v, synthSingleLp]
    rw [inner_vecFourierSynthesisLp, Finset.sum_singleton, lpToSchattenTwo_toSesq]
    simp only [map_mul, Complex.conj_natCast, map_sum, inner_conj_symm]
  rw [hterm] at hinner_sum
  exact hinner_sum.tsum_eq

end HilbertPlancherel

/-! ### Hilbert-space inverse Hausdorff–Young inequality -/

section InverseHausdorffYoung

private structure SynthIndex {G ι : Type*} [Group G] [TopologicalSpace G]
    (models : ι → IrrepModel ℂ G) (S : Finset ι) where
  i : ↥S
  a : Fin (models i.val).dim
  b : Fin (models i.val).dim

private def synthIndexEquiv {G ι : Type*} [Group G] [TopologicalSpace G]
    (models : ι → IrrepModel ℂ G) (S : Finset ι) :
    SynthIndex models S ≃ Σ i : ↥S, Fin (models i.val).dim × Fin (models i.val).dim where
  toFun x := ⟨x.i, x.a, x.b⟩
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by rcases x with ⟨i, a, b⟩; rfl

private noncomputable instance instFintypeSynthIndex {G ι : Type*} [Group G] [TopologicalSpace G]
    (models : ι → IrrepModel ℂ G) (S : Finset ι) :
    Fintype (SynthIndex models S) :=
  Fintype.ofEquiv _ (synthIndexEquiv models S).symm

private instance instMeasurableSpaceSynthIndex {G ι : Type*} [Group G] [TopologicalSpace G]
    (models : ι → IrrepModel ℂ G) (S : Finset ι) :
    MeasurableSpace (SynthIndex models S) :=
  ⊤

private instance instMeasurableSingletonClassSynthIndex {G ι : Type*}
    [Group G] [TopologicalSpace G] (models : ι → IrrepModel ℂ G) (S : Finset ι) :
    MeasurableSingletonClass (SynthIndex models S) :=
  ⟨fun _ ↦ trivial⟩

private noncomputable def synthMeasure {G ι : Type*} [Group G] [TopologicalSpace G]
    (models : ι → IrrepModel ℂ G) (S : Finset ι) : Measure (SynthIndex models S) :=
  Measure.count.withDensity fun x ↦ ((models x.i.val).dim : ℝ≥0∞)

private lemma eLpNorm_synthMeasure_eq {G ι : Type*} [Group G] [TopologicalSpace G]
    (models : ι → IrrepModel ℂ G) (S : Finset ι)
    (r : ℝ≥0∞) (hr0 : r ≠ 0) (hrtop : r ≠ ∞)
    {E : Type*} [NormedAddCommGroup E] (u : SynthIndex models S → E) :
    eLpNorm u r (synthMeasure models S) =
      ENNReal.ofReal
        ((∑ i ∈ S.attach, ((models i.val).dim : ℝ) *
          ∑ a : Fin (models i.val).dim, ∑ b : Fin (models i.val).dim,
            ‖u ⟨i, a, b⟩‖ ^ r.toReal) ^ (1 / r.toReal)) := by
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  have hu_meas : AEStronglyMeasurable u (synthMeasure models S) :=
    (SimpleFunc.mk u (fun _ ↦ trivial)
      (Set.finite_range u)).stronglyMeasurable.aestronglyMeasurable
  have hmeas_w : Measurable (fun x : SynthIndex models S ↦ ((models x.i.val).dim : ℝ≥0∞)) :=
    fun _ _ ↦ trivial
  have hmeas_u : Measurable (fun x : SynthIndex models S ↦ ‖u x‖ₑ ^ r.toReal) :=
    fun _ _ ↦ trivial
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrtop hu_meas, synthMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hmeas_w hmeas_u, lintegral_fintype]
  simp only [Measure.count_singleton, mul_one, Pi.mul_apply]
  have hsum_enn :
      (∑ x : SynthIndex models S,
        ((models x.i.val).dim : ℝ≥0∞) * ‖u x‖ₑ ^ r.toReal) =
      ENNReal.ofReal
        (∑ i ∈ S.attach, ((models i.val).dim : ℝ) *
          ∑ a : Fin (models i.val).dim, ∑ b : Fin (models i.val).dim,
            ‖u ⟨i, a, b⟩‖ ^ r.toReal) := by
    rw [Fintype.sum_equiv (synthIndexEquiv models S) _
      (fun x ↦ ((models x.1.val).dim : ℝ≥0∞) * ‖u ⟨x.1, x.2.1, x.2.2⟩‖ₑ ^ r.toReal)
      (fun x ↦ by cases x; rfl)]
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.univ_eq_attach]
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    congr 1
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun b _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le]
  rw [hsum_enn, ← ENNReal.ofReal_rpow_of_nonneg _ (by positivity)]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _)

private noncomputable def sesqOfSynth {G E ι : Type*} [Group G] [TopologicalSpace G]
    [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (models : ι → IrrepModel ℂ G) (S : Finset ι)
    (u : SynthIndex models S → E) : SchattenSesq models E :=
  fun i ↦
    if hi : i ∈ S then
      { toFun := fun ξ ↦
          { toFun := fun η ↦ ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
              ((starRingEnd ℂ) ((models i).basis.repr ξ b) * (models i).basis.repr η a) •
                u ⟨⟨i, hi⟩, a, b⟩
            map_add' := fun η₁ η₂ ↦ by
              simp only [map_add, PiLp.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
            map_smul' := fun c η ↦ by
              simp only [map_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
                Finset.smul_sum, smul_smul]
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
              congr 1
              ring }
        map_add' := fun ξ₁ ξ₂ ↦ LinearMap.ext fun η ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
            PiLp.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c ξ ↦ LinearMap.ext fun η ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
            PiLp.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [map_mul]
          congr 1
          ring }
    else 0

private lemma sesqOfSynth_basis {G E ι : Type*} [Group G] [TopologicalSpace G]
    [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (models : ι → IrrepModel ℂ G) (S : Finset ι) (u : SynthIndex models S → E)
    {i : ι} (hi : i ∈ S) (a₀ b₀ : Fin (models i).dim) :
    sesqOfSynth models S u i ((models i).basis b₀) ((models i).basis a₀) =
      u ⟨⟨i, hi⟩, a₀, b₀⟩ := by
  rw [sesqOfSynth, dite_eq_left hi]
  exact sesq_basis_eval (models i).basis (fun ab ↦ u ⟨⟨i, hi⟩, ab.1, ab.2⟩) a₀ b₀

private lemma sesqOfSynth_of_sesq {G E ι : Type*} [Group G] [TopologicalSpace G]
    [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (models : ι → IrrepModel ℂ G) (S : Finset ι) (φ : SchattenSesq models E)
    {i : ι} (hi : i ∈ S) :
    sesqOfSynth models S (fun x ↦ φ x.i.val ((models x.i.val).basis x.b)
      ((models x.i.val).basis x.a)) i = φ i := by
  ext ξ η
  rw [sesqOfSynth, dite_eq_left hi]
  exact (sesq_basis_reconstruct (models i).basis (φ i) ξ η).symm

private lemma sesqOfSynth_add {G E ι : Type*} [Group G] [TopologicalSpace G]
    [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (models : ι → IrrepModel ℂ G) (S : Finset ι) (u₁ u₂ : SynthIndex models S → E)
    {i : ι} (hi : i ∈ S) (ξ η : EuclideanSpace ℂ (Fin (models i).dim)) :
    sesqOfSynth models S (u₁ + u₂) i ξ η =
      sesqOfSynth models S u₁ i ξ η + sesqOfSynth models S u₂ i ξ η := by
  simp only [sesqOfSynth, dite_eq_left hi, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
    smul_add, Finset.sum_add_distrib]

private lemma sesqOfSynth_smul {G E ι : Type*} [Group G] [TopologicalSpace G]
    [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (models : ι → IrrepModel ℂ G) (S : Finset ι) (c : ℂ) (u : SynthIndex models S → E)
    {i : ι} (hi : i ∈ S) (ξ η : EuclideanSpace ℂ (Fin (models i).dim)) :
    sesqOfSynth models S (c • u) i ξ η = c • sesqOfSynth models S u i ξ η := by
  simp only [sesqOfSynth, dite_eq_left hi, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
    Finset.smul_sum, smul_comm _ c]

private noncomputable def synthAEEqFunLinearMap {G E ι : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (models : ι → IrrepModel ℂ G) (S : Finset ι) :
    SimpleFunc (SynthIndex models S) E →ₗ[ℂ] (G →ₘ[haarProb G] E) where
  toFun u := AEEqFun.mk (vecFourierSynthesis models S (sesqOfSynth models S u))
    (integrable_continuousMap G _).aestronglyMeasurable
  map_add' u₁ u₂ := by
    rw [AEEqFun.mk_add_mk]
    congr 1
    ext x
    simp only [Pi.add_apply, vecFourierSynthesis_apply, FunLike.coe_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [sesqOfSynth_add models S u₁ u₂ hi, smul_add]
  map_smul' c u := by
    rw [AEEqFun.smul_mk]
    congr 1
    ext x
    simp only [Pi.smul_apply, RingHom.id_apply, vecFourierSynthesis_apply, FunLike.coe_smul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ ?_
    rw [sesqOfSynth_smul models S c u hi]
    simp only [smul_smul]
    refine congrArg
      (· • ((sesqOfSynth models S (⇑u) i ((models i).basis b)) ((models i).basis a))) ?_
    ring

private lemma synthAEEqFunLinearMap_coeFn {G E ι : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (models : ι → IrrepModel ℂ G) (S : Finset ι) (u : SimpleFunc (SynthIndex models S) E) :
    (synthAEEqFunLinearMap models S u : G → E) =ᵐ[haarProb G]
      vecFourierSynthesis models S (sesqOfSynth models S u) :=
  AEEqFun.coeFn_mk _ _

section FiniteSupportHY

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma eLpNorm_vecFourierSynthesis_one_top {ι : Type*}
    (models : ι → IrrepModel ℂ G) (S : Finset ι) (φ : SchattenSesq models E) :
    eLpNorm (vecFourierSynthesis models S φ) ∞ (haarProb G) ≤
      ENNReal.ofReal
        (∑ i ∈ S, ((models i).dim : ℝ) *
          ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
            ‖φ i ((models i).basis b) ((models i).basis a)‖) := by
  rw [eLpNorm_exponent_top (integrable_continuousMap G _).aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound
    (Eventually.of_forall (norm_vecFourierSynthesis_apply_le models S φ))

private lemma eLpNorm_vecFourierSynthesis_two_two {ι : Type*}
    {models : ι → IrrepModel ℂ G} (h : IsIrrepSkeleton models)
    (S : Finset ι) (φ : SchattenSesq models E) :
    eLpNorm (vecFourierSynthesis models S φ) 2 (haarProb G) ≤
      ENNReal.ofReal
        ((∑ i ∈ S, ((models i).dim : ℝ) *
          ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
            ‖φ i ((models i).basis b) ((models i).basis a)‖ ^ 2) ^ (1 / (2 : ℝ))) := by
  let g := vecFourierSynthesisLp models 2 S φ
  set A : ℝ := ∑ i ∈ S, ((models i).dim : ℝ) *
    ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
      ‖φ i ((models i).basis b) ((models i).basis a)‖ ^ 2
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hg_sq : ‖g‖ ^ 2 = A := norm_sq_vecFourierSynthesisLp h S φ
  have hnorm_eq : ‖g‖ = A ^ (1 / (2 : ℝ)) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.rpow_nonneg hA0 _)).1 ?_
    rw [hg_sq, ← Real.rpow_natCast (A ^ (1 / (2 : ℝ))) 2, ← Real.rpow_mul hA0]
    norm_num
  rw [← eLpNorm_congr_ae (coeFn_vecFourierSynthesisLp models 2 S φ), ← Lp.eNorm_def,
    ← ofReal_norm, hnorm_eq]

/-- Finite-support inverse Hausdorff–Young inequality: for `h : IsIrrepSkeleton models`,
`p q : ℝ≥0∞` with `p.HolderConjugate q` and `p ≤ 2`, finite `S : Finset ι`, and
`φ : SchattenSesq models E`,
`eLpNorm (vecFourierSynthesis models S φ) q (haarProb G) ≤
ENNReal.ofReal ((∑ i ∈ S, (models i).dim * ∑ a, ∑ b, ‖φ i (basis b) (basis a)‖ ^ p.toReal) ^
(1 / p.toReal))`. -/
theorem eLpNorm_vecFourierSynthesis_le {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) {p q : ℝ≥0∞} [hq : p.HolderConjugate q] (hp2 : p ≤ 2)
    (S : Finset ι) (φ : SchattenSesq models E) :
    eLpNorm (vecFourierSynthesis models S φ) q (haarProb G) ≤
      ENNReal.ofReal
        ((∑ i ∈ S, ((models i).dim : ℝ) *
          ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
            ‖φ i ((models i).basis b) ((models i).basis a)‖ ^ p.toReal) ^ (1 / p.toReal)) := by
  classical
  have hp1 : 1 ≤ p := hq.one_le
  rcases hp1.eq_or_lt with rfl | hp1_lt
  · have hq_inf : q = ∞ := ENNReal.HolderConjugate.unique 1 q ∞
    subst hq_inf
    simpa only [ENNReal.toReal_one, Real.rpow_one, div_one] using
      eLpNorm_vecFourierSynthesis_one_top models S φ
  rcases hp2.eq_or_lt with rfl | hp2_lt
  · have hq_two : q = 2 := ENNReal.HolderConjugate.unique 2 q 2
    subst hq_two
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      eLpNorm_vecFourierSynthesis_two_two h S φ
  have hp0 : p ≠ 0 := hq.ne_zero
  have hptop : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp2
  obtain ⟨θ, hθ, hpθ⟩ :=
    exists_inv_eq_of_mem_Ioo (s₀ := 1) (s₁ := 2) (s := p) one_ne_zero ⟨hp1_lt, hp2_lt⟩
  have hc1 : (1 : ℝ≥0∞).conjExponent = ∞ :=
    ENNReal.HolderConjugate.conjExponent_eq (h := .one_top)
  have hc2 : (2 : ℝ≥0∞).conjExponent = 2 :=
    ENNReal.HolderConjugate.conjExponent_eq
  have hcp : p.conjExponent = q := ENNReal.HolderConjugate.conjExponent_eq
  have hqθ : q⁻¹ = ENNReal.ofReal (1 - θ) * (∞ : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
    rw [← hcp, ← hc1, ← hc2]
    exact inv_conjExponent_eq_of_inv_eq le_rfl one_le_two (Set.Ioo_subset_Icc_self hθ) hpθ
  have hqtop : q ≠ ∞ := mt (eq_top_iff_of_inv_eq hθ hqθ).1 (by norm_num)
  let T := synthAEEqFunLinearMap (E := E) models S
  let μ := synthMeasure models S
  let M : ℝ≥0 := 1
  have hT_top : ∀ u : SimpleFunc (SynthIndex models S) E,
      eLpNorm (T u) ∞ (haarProb G) ≤ M * eLpNorm u 1 μ := by
    intro u
    change eLpNorm (T u) ∞ (haarProb G) ≤ (1 : ℝ≥0) * eLpNorm u 1 μ
    rw [ENNReal.coe_one, one_mul,
      eLpNorm_congr_ae (synthAEEqFunLinearMap_coeFn models S u),
      eLpNorm_synthMeasure_eq models S 1 (by norm_num) ENNReal.one_ne_top u]
    simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
    refine (eLpNorm_vecFourierSynthesis_one_top models S (sesqOfSynth models S u)).trans_eq ?_
    congr 1
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [sesqOfSynth_basis models S u i.property a b]
  have hT_two : ∀ u : SimpleFunc (SynthIndex models S) E,
      eLpNorm (T u) 2 (haarProb G) ≤ M * eLpNorm u 2 μ := by
    intro u
    change eLpNorm (T u) 2 (haarProb G) ≤ (1 : ℝ≥0) * eLpNorm u 2 μ
    rw [ENNReal.coe_one, one_mul,
      eLpNorm_congr_ae (synthAEEqFunLinearMap_coeFn models S u),
      eLpNorm_synthMeasure_eq models S 2 (by norm_num) ENNReal.ofNat_ne_top u]
    simp only [ENNReal.toReal_ofNat]
    refine (eLpNorm_vecFourierSynthesis_two_two h S (sesqOfSynth models S u)).trans_eq ?_
    congr 2
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [sesqOfSynth_basis models S u i.property a b, Real.rpow_two]
  let uφ : SimpleFunc (SynthIndex models S) E :=
    SimpleFunc.mk
      (fun x : SynthIndex models S ↦
        φ x.i.val ((models x.i.val).basis x.b) ((models x.i.val).basis x.a))
      (fun _ ↦ trivial)
      (Set.finite_range _)
  have hinterp := eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_hilbert_of_ne_top
    (T := T) (M₀ := M) (M₁ := M) le_top one_le_two hθ hpθ hqθ hqtop hT_top hT_two uφ
  have hTu_eq : vecFourierSynthesis models S (sesqOfSynth models S uφ) =
      vecFourierSynthesis models S φ := by
    change vecFourierSynthesis models S
      (sesqOfSynth models S fun x : SynthIndex models S ↦
        φ x.i.val ((models x.i.val).basis x.b) ((models x.i.val).basis x.a)) =
      vecFourierSynthesis models S φ
    ext x
    simp only [vecFourierSynthesis_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [sesqOfSynth_of_sesq models S φ hi]
  rw [eLpNorm_congr_ae (synthAEEqFunLinearMap_coeFn models S uφ), hTu_eq,
    show M = 1 from rfl, NNReal.one_rpow, NNReal.one_rpow, mul_one, ENNReal.coe_one, one_mul,
    eLpNorm_synthMeasure_eq models S p hp0 hptop uφ] at hinterp
  refine hinterp.trans_eq ?_
  congr 2
  rw [← Finset.sum_attach S]
  rfl

end FiniteSupportHY

section InfiniteSeriesHY

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma countable_exhaustion_of_countable {ι : Type*} {s : Set ι} (hs : s.Countable) :
    ∃ S : ℕ → Finset ι, Monotone S ∧ (∀ n, (S n : Set ι) ⊆ s) ∧ s ⊆ ⋃ n, (S n : Set ι) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ ∅, monotone_const, by simp, by simp⟩
  · obtain ⟨f, hf⟩ := hs.exists_eq_range hne
    refine ⟨fun n ↦ (Finset.range (n + 1)).image f, fun m n hmn ↦ ?_, fun n x hx ↦ ?_,
      fun x hx ↦ ?_⟩
    · exact Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1))
    · rcases Finset.mem_image.1 hx with ⟨k, _, rfl⟩
      rw [hf]
      exact Set.mem_range_self k
    · rw [hf] at hx
      rcases hx with ⟨k, rfl⟩
      refine Set.mem_iUnion.2 ⟨k, Finset.mem_image_of_mem f ?_⟩
      exact Finset.mem_range.2 (Nat.lt_succ_self k)

private lemma exists_lp_fourierSesq_eq_one {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (φ : SchattenSeq models 1 E) :
    ∃ g : Lp E ∞ (haarProb G),
      eLpNorm g ∞ (haarProb G) ≤ ENNReal.ofReal ‖φ‖ ∧
        ‖g‖ ≤ ‖φ‖ ∧
        ∀ i : ι, lpFourierSesq (models i) g = φ.toSesq i := by
  classical
  have hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) *
      ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
        ‖φ.toSesq i ((models i).basis b) ((models i).basis a)‖ :=
    (memSchattenSeq_one_iff models φ.toSesq).1 φ.mem_schatten
  obtain ⟨gC, hgC⟩ := exists_continuousMap_fourierSesqFun_eq h φ.toSesq hsum
  let u : ι → Lp E ∞ (haarProb G) := fun i ↦ vecFourierSynthesisLp models ∞ {i} φ.toSesq
  have hu_norm : ∀ i : ι, ‖u i‖ ≤ ((models i).dim : ℝ) *
      ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
        ‖φ.toSesq i ((models i).basis b) ((models i).basis a)‖ := by
    intro i
    rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_vecFourierSynthesisLp models ∞ {i} φ.toSesq)]
    have hb := eLpNorm_vecFourierSynthesis_one_top models {i} φ.toSesq
    rw [Finset.sum_singleton] at hb
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq ?_
    exact ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  have hu_sum : Summable u := Summable.of_norm_bounded hsum hu_norm
  let g : Lp E ∞ (haarProb G) := (memLp_continuousMap ∞ gC).toLp gC
  have hg_four : ∀ i : ι, lpFourierSesq (models i) g = φ.toSesq i := by
    intro i
    ext ξ η
    rw [lpFourierSesq_apply,
      fourierSesqFun_congr_ae (models i) (memLp_continuousMap ∞ gC).coeFn_toLp,
      hgC i ξ η]
  have htsum_four : ∀ i : ι, lpFourierSesq (models i) (∑' j : ι, u j) = φ.toSesq i := by
    intro i
    ext ξ η
    have hL : HasSum (fun j : ι ↦ lpFourierSesq (models i) (u j) ξ η)
        (lpFourierSesq (models i) (∑' j : ι, u j) ξ η) :=
      (lpFourierSesqCLM models ∞ i ξ η).hasSum hu_sum.hasSum
    have hterm : (fun j : ι ↦ lpFourierSesq (models i) (u j) ξ η) =
        fun j : ι ↦ if j = i then φ.toSesq i ξ η else 0 := by
      ext j
      rw [lpFourierSesq_apply,
        fourierSesqFun_congr_ae (models i) (coeFn_vecFourierSynthesisLp models ∞ {j} φ.toSesq),
        fourierSesqFun_vecFourierSynthesis h {j} φ.toSesq i]
      simp only [Finset.mem_singleton, eq_comm]
    rw [hterm] at hL
    exact hL.unique (hasSum_ite_eq i (φ.toSesq i ξ η))
  have hg_eq : g = ∑' j : ι, u j := by
    refine sub_eq_zero.mp (eq_zero_of_lpFourierSesq_eq_zero h ∞ fun i ↦ ?_)
    rw [lpFourierSesq_sub, hg_four i, htsum_four i, sub_self]
  have hg_norm : ‖g‖ ≤ ‖φ‖ := by
    rw [hg_eq]
    refine (tsum_of_norm_bounded hsum.hasSum hu_norm).trans_eq ?_
    have hφ := schattenSeq_norm_eq one_ne_zero ENNReal.one_ne_top φ
    simpa only [ENNReal.toReal_one, Real.rpow_one, div_one] using hφ.symm
  have hg_enorm : eLpNorm g ∞ (haarProb G) ≤ ENNReal.ofReal ‖φ‖ := by
    rw [← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hg_norm
  exact ⟨g, hg_enorm, hg_norm, hg_four⟩

/-- Infinite-series inverse Hausdorff–Young synthesis: for `h : IsIrrepSkeleton models`,
`p q : ℝ≥0∞` with `p.HolderConjugate q` and `p ≤ 2`, and `φ : SchattenSeq models p E`,
there exists `g : Lp E q (haarProb G)` with `eLpNorm g q (haarProb G) ≤ ENNReal.ofReal ‖φ‖`,
`‖g‖ ≤ ‖φ‖`, and `lpFourierSesq (models i) g = φ.toSesq i` for all `i : ι`. -/
theorem exists_lp_fourierSesq_eq_of_memSchattenSeq {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) {p q : ℝ≥0∞} [hq : p.HolderConjugate q] (hp2 : p ≤ 2)
    (φ : SchattenSeq models p E) :
    ∃ g : Lp E q (haarProb G),
      eLpNorm g q (haarProb G) ≤ ENNReal.ofReal ‖φ‖ ∧
        ‖g‖ ≤ ‖φ‖ ∧
        ∀ i : ι,
          @lpFourierSesq G E _ _ _ _ _ _ _ _ (models i) q ⟨hq.symm.one_le⟩ g = φ.toSesq i := by
  classical
  let _ : Fact (1 ≤ p) := ⟨hq.one_le⟩
  have hp1 : 1 ≤ p := hq.one_le
  rcases hp1.eq_or_lt with rfl | hp1_lt
  · have hq_inf : q = ∞ := ENNReal.HolderConjugate.unique 1 q ∞
    subst hq_inf
    exact exists_lp_fourierSesq_eq_one h φ
  have hfact_q : Fact (1 ≤ q) := ⟨hq.symm.one_le⟩
  have hp0 : p ≠ 0 := hq.ne_zero
  have hptop : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp2
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  let w : ι → ℝ := fun i ↦ ((models i).dim : ℝ) *
    ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
      ‖φ.toSesq i ((models i).basis b) ((models i).basis a)‖ ^ p.toReal
  have hw_nonneg : ∀ i : ι, 0 ≤ w i := fun i ↦ mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _)
  have hw_sum : Summable w := (memSchattenSeq_iff models hp0 hptop φ.toSesq).1 φ.mem_schatten
  have hw_zero_sesq : ∀ i : ι, w i = 0 → φ.toSesq i = 0 := by
    intro i hwi
    have hdim_pos : (0 : ℝ) < (models i).dim := Nat.cast_pos.2 (models i).dim_pos
    have hsum_zero : ∑ a : Fin (models i).dim, ∑ b : Fin (models i).dim,
        ‖φ.toSesq i ((models i).basis b) ((models i).basis a)‖ ^ p.toReal = 0 :=
      (mul_eq_zero.1 hwi).resolve_left hdim_pos.ne'
    have hbasis_zero : ∀ a b : Fin (models i).dim,
        φ.toSesq i ((models i).basis b) ((models i).basis a) = 0 := by
      intro a b
      have ha0 : (∑ b' : Fin (models i).dim,
          ‖φ.toSesq i ((models i).basis b') ((models i).basis a)‖ ^ p.toReal) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (norm_nonneg _) _).1 hsum_zero a (Finset.mem_univ a)
      have hab0 : ‖φ.toSesq i ((models i).basis b) ((models i).basis a)‖ ^ p.toReal = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Real.rpow_nonneg (norm_nonneg _) _).1 ha0 b (Finset.mem_univ b)
      exact norm_eq_zero.1 ((Real.rpow_eq_zero (norm_nonneg _) hp_pos.ne').1 hab0)
    ext ξ η
    have hrec := (sesq_basis_reconstruct (models i).basis (φ.toSesq i) ξ η).symm
    rw [← hrec]
    simp [hbasis_zero]
  obtain ⟨S, hS_mono, _, hS_cover⟩ := countable_exhaustion_of_countable hw_sum.countable_support
  let gSeq : ℕ → Lp E q (haarProb G) := fun n ↦ vecFourierSynthesisLp models q (S n) φ.toSesq
  have hgSeq_bound : ∀ F : Finset ι,
      ‖vecFourierSynthesisLp models q F φ.toSesq‖ ≤ (∑ i ∈ F, w i) ^ (1 / p.toReal) := by
    intro F
    rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_vecFourierSynthesisLp models q F φ.toSesq)]
    have hb := eLpNorm_vecFourierSynthesis_le h (q := q) hp2 F φ.toSesq
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq ?_
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg
      (Finset.sum_nonneg fun i _ ↦ hw_nonneg i) _)
  have hgSeq_norm : ∀ n : ℕ, ‖gSeq n‖ ≤ ‖φ‖ := by
    intro n
    refine (hgSeq_bound (S n)).trans ?_
    have hle : ∑ i ∈ S n, w i ≤ ∑' i : ι, w i :=
      hw_sum.sum_le_tsum (S n) fun i _ ↦ hw_nonneg i
    refine (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ hw_nonneg i) hle
      (by positivity)).trans_eq ?_
    exact (schattenSeq_norm_eq hp0 hptop φ).symm
  have hgSeq_diff : ∀ {m n : ℕ}, m ≤ n →
      ‖gSeq n - gSeq m‖ ≤ (∑ i ∈ S n \ S m, w i) ^ (1 / p.toReal) := by
    intro m n hmn
    have hsub_eq : gSeq n - gSeq m = vecFourierSynthesisLp models q (S n \ S m) φ.toSesq := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (gSeq n) (gSeq m),
        coeFn_vecFourierSynthesisLp models q (S n) φ.toSesq,
        coeFn_vecFourierSynthesisLp models q (S m) φ.toSesq,
        coeFn_vecFourierSynthesisLp models q (S n \ S m) φ.toSesq] with x hsub hn hm hsdiff
      rw [hsub, Pi.sub_apply, hn, hm, hsdiff]
      simp only [vecFourierSynthesis_apply]
      rw [← Finset.sum_sdiff (hS_mono hmn), add_sub_cancel_right]
    rw [hsub_eq]
    exact hgSeq_bound (S n \ S m)
  have hCauchy : CauchySeq gSeq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨F₀, hF₀⟩ :=
      summable_iff_vanishing_norm.1 hw_sum (ε ^ p.toReal) (Real.rpow_pos_of_pos hε p.toReal)
    let F₁ : Finset ι := F₀.filter fun i ↦ w i ≠ 0
    have hF₁_sub : ∀ i ∈ F₁, ∃ k : ℕ, i ∈ S k := fun i hi ↦
      Set.mem_iUnion.1 (hS_cover (Finset.mem_filter.1 hi).2)
    choose kOf hkOf using hF₁_sub
    let N : ℕ := F₁.attach.sup fun i ↦ kOf i.val i.property
    have hF₁_SN : F₁ ⊆ S N := fun i hi ↦
      hS_mono (Finset.le_sup (f :=
          fun x : ↥F₁ ↦ kOf x.val x.property) (Finset.mem_attach F₁ ⟨i, hi⟩))
        (hkOf i hi)
    have hdiff_bound : ∀ {m n : ℕ}, N ≤ m → m ≤ n → dist (gSeq m) (gSeq n) < ε := by
      intro m n hm hmn
      rw [dist_comm, dist_eq_norm]
      refine (hgSeq_diff hmn).trans_lt ?_
      have hdisj : Disjoint ((S n \ S m).filter fun i ↦ w i ≠ 0) F₀ := by
        rw [Finset.disjoint_left]
        intro i hi hi₀
        have hiF₁ : i ∈ F₁ := Finset.mem_filter.2 ⟨hi₀, (Finset.mem_filter.1 hi).2⟩
        have hiSm : i ∈ S m := hS_mono hm (hF₁_SN hiF₁)
        exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hi).1).2 hiSm
      have hsum_eq : ∑ i ∈ S n \ S m, w i =
          ∑ i ∈ (S n \ S m).filter fun i ↦ w i ≠ 0, w i := by
        rw [← Finset.sum_filter_add_sum_filter_not (S n \ S m) (fun i ↦ w i ≠ 0)]
        have hzero : ∑ i ∈ (S n \ S m).filter fun i ↦ ¬ (w i ≠ 0), w i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ not_not.1 (Finset.mem_filter.1 hi).2
        rw [hzero, add_zero]
      have hlt_pow : ∑ i ∈ S n \ S m, w i < ε ^ p.toReal := by
        rw [hsum_eq]
        exact (le_abs_self _).trans_lt (hF₀ _ hdisj)
      calc (∑ i ∈ S n \ S m, w i) ^ (1 / p.toReal)
          < (ε ^ p.toReal) ^ (1 / p.toReal) :=
            Real.rpow_lt_rpow (Finset.sum_nonneg fun i _ ↦ hw_nonneg i) hlt_pow
              (one_div_pos.2 hp_pos)
        _ = ε := by
            rw [← Real.rpow_mul hε.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · exact hdiff_bound hm hmn
    · rw [dist_comm]
      exact hdiff_bound hn hnm
  obtain ⟨g, hg_lim⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hg_norm : ‖g‖ ≤ ‖φ‖ :=
    le_of_tendsto hg_lim.norm (Eventually.of_forall hgSeq_norm)
  have hg_enorm : eLpNorm g q (haarProb G) ≤ ENNReal.ofReal ‖φ‖ := by
    rw [← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hg_norm
  have hg_four : ∀ i : ι, lpFourierSesq (models i) g = φ.toSesq i := by
    intro i
    ext ξ η
    have hL : Tendsto (fun n : ℕ ↦ lpFourierSesq (models i) (gSeq n) ξ η)
        atTop (𝓝 (lpFourierSesq (models i) g ξ η)) :=
      (lpFourierSesqCLM models q i ξ η).continuous.tendsto g |>.comp hg_lim
    have hconst : ∀ᶠ n : ℕ in atTop,
        lpFourierSesq (models i) (gSeq n) ξ η = φ.toSesq i ξ η := by
      by_cases hwi : w i = 0
      · have hzero := hw_zero_sesq i hwi
        refine Eventually.of_forall fun n ↦ ?_
        rw [lpFourierSesq_apply,
          fourierSesqFun_congr_ae (models i) (coeFn_vecFourierSynthesisLp models q (S n) φ.toSesq),
          fourierSesqFun_vecFourierSynthesis h (S n) φ.toSesq i]
        split_ifs <;> simp [hzero]
      · obtain ⟨N, hN⟩ := Set.mem_iUnion.1 (hS_cover (Function.mem_support.2 hwi))
        refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
        rw [lpFourierSesq_apply,
          fourierSesqFun_congr_ae (models i) (coeFn_vecFourierSynthesisLp models q (S n) φ.toSesq),
          fourierSesqFun_vecFourierSynthesis h (S n) φ.toSesq i,
          ite_eq_left (hS_mono hn hN)]
    exact tendsto_nhds_unique hL (tendsto_const_nhds.congr' (hconst.mono fun n hn ↦ hn.symm))
  exact ⟨g, hg_enorm, hg_norm, hg_four⟩

/-- Infinite-series inverse Hausdorff–Young $L^q$ regularity and norm bound: for
`h : IsIrrepSkeleton models`, `p q : ℝ≥0∞` with `p.HolderConjugate q` and `p ≤ 2`,
`hf : Integrable f (haarProb G)`, and
`hφ : MemSchattenSeq models p (fun i ↦ fourierSesq (models i) hf)`, we have
`MemLp f q (haarProb G)` and
`eLpNorm f q (haarProb G) ≤ ENNReal.ofReal ‖(⟨_, hφ⟩ : SchattenSeq models p E)‖`. -/
theorem memLp_and_eLpNorm_le_of_memSchattenSeq {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) {p q : ℝ≥0∞} [hq : p.HolderConjugate q] (hp2 : p ≤ 2)
    {f : G → E} (hf : Integrable f (haarProb G))
    (hφ : MemSchattenSeq models p fun i : ι ↦ fourierSesq (models i) hf) :
    MemLp f q (haarProb G) ∧
      eLpNorm f q (haarProb G) ≤
        ENNReal.ofReal
          ‖(⟨fun i : ι ↦ fourierSesq (models i) hf, hφ⟩ : SchattenSeq models p E)‖ := by
  let _ : Fact (1 ≤ p) := ⟨hq.one_le⟩
  let φ : SchattenSeq models p E := ⟨fun i : ι ↦ fourierSesq (models i) hf, hφ⟩
  obtain ⟨g, hg_enorm, -, hg_four⟩ := exists_lp_fourierSesq_eq_of_memSchattenSeq h (q := q) hp2 φ
  have hfact_q : Fact (1 ≤ q) := ⟨hq.symm.one_le⟩
  have hg_int : Integrable (⇑g) (haarProb G) := (Lp.memLp g).integrable hq.symm.one_le
  have hfg_ae : f =ᵐ[haarProb G] ⇑g := by
    refine (sub_ae_eq_zero f ⇑g).1
      (ae_eq_zero_of_fourierSesqFun_eq_zero h (hf.sub hg_int) fun i ξ η ↦ ?_)
    rw [fourierSesqFun_sub (models i) hf hg_int ξ η, ← fourierSesq_apply (models i) hf ξ η,
      ← lpFourierSesq_apply (models i) g ξ η, hg_four i]
    exact sub_self _
  refine ⟨(Lp.memLp g).ae_eq hfg_ae.symm, ?_⟩
  rw [eLpNorm_congr_ae hfg_ae]
  exact hg_enorm

end InfiniteSeriesHY

end InverseHausdorffYoung

end CompactGroupHarmonic
