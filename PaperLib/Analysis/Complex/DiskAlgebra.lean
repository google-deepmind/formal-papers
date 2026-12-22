/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.StableRank
public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra
public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.FDeriv.Mul

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# The Complex Disc Algebra $A(\mathbb{D})$

This module constructs the complex disc algebra $A(\mathbb{D})$ as a norm-closed unital
$\mathbb{C}$-subalgebra of $C(\overline{B(0, 1)}, \mathbb{C})$ consisting of continuous functions
on the closed unit disc `Metric.closedBall (0 : ℂ) 1` that are holomorphic on the open unit disc
`Metric.ball (0 : ℂ) 1`, establishes its isometric embedding into $H^\infty_b(B(0, 1))$ and
uniformly convergent radial dilations, proves polynomial norm-density via Taylor series on
concentric discs, identifies the Gelfand character space $\mathfrak{M}(A(\mathbb{D}))$ with
$\overline{B(0, 1)}$, and deduces pointwise characterizations of units, unimodular tuples,
invertible pairs, and invertible triples in $A(\mathbb{D})$.

## Main declarations

* `Complex.diskZeroExtend`, `Complex.DiskAlgebra`, `Complex.isClosed_diskAlgebra`,
  `Complex.instCompleteSpaceDiskAlgebra`, `Complex.norm_le_of_forall_sphere_norm_le_diskAlgebra`,
  `Complex.diskCoord`, `Complex.polynomialToDiskAlgebra`:
  carrier, completeness, maximum modulus principle, coordinate generator, and polynomial
  $\mathbb{C}$-algebra homomorphism.
* `Complex.diskAlgebraToHInfty`, `Complex.norm_diskAlgebraToHInfty`,
  `Complex.isometry_diskAlgebraToHInfty`, `Complex.diskDilate`, `Complex.norm_diskDilate_le`,
  `Complex.tendsto_diskDilate`, `Complex.hInftyToDiskAlgebraDilate`,
  `Complex.norm_hInftyToDiskAlgebraDilate_le`,
  `Complex.hInftyToDiskAlgebraDilate_diskAlgebraToHInfty`: isometric restriction into
  $H^\infty_b(B(0, 1))$ and contractive radial dilations.
* `Complex.denseRange_polynomialToDiskAlgebra`, `Complex.diskAlgebraEvalCharacter`,
  `Complex.diskAlgebraEvalCharacter_surjective`, `Complex.diskAlgebraEvalCharacter_injective`,
  `Complex.isUnit_diskAlgebra_iff`, `Complex.isUnimodularTuple_diskAlgebra_iff`,
  `Complex.isInvertiblePair_diskAlgebra_iff`, `Complex.isInvertibleTriple_diskAlgebra_iff`:
  polynomial density, Gelfand spectrum identification, and pointwise invertibility criteria.
* `Complex.not_isUnit_diskCoord`, `Complex.isUnit_two_add_diskCoord`,
  `Complex.isInvertiblePair_diskCoord_one_sub_diskCoord`: nontrivial unit and pair witnesses.
* `Complex.exists_diskAlgebra_blaschke_factorization`: complex Riesz--Blaschke factorization and
  uniformly convergent finite-Blaschke tail approximation in $A(\mathbb{D})$.
-/

@[expose] public section

open Set Metric Filter WeakDual Ideal
open scoped Topology

namespace Complex

section CarrierAndBanachStructure

/-- Extension by zero to $\mathbb{C}$ of a continuous function on the closed unit disc
`Metric.closedBall (0 : ℂ) 1`. -/
noncomputable def diskZeroExtend (f : C(closedBall (0 : ℂ) 1, ℂ)) (z : ℂ) : ℂ :=
  by classical exact if hz : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, hz⟩ else 0

/-- Explicit formula for `Complex.diskZeroExtend`. -/
lemma diskZeroExtend_def (f : C(closedBall (0 : ℂ) 1, ℂ)) (z : ℂ) :
    diskZeroExtend f z =
      by classical exact if hz : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, hz⟩ else 0 :=
  rfl

@[simp, grind =]
lemma diskZeroExtend_of_mem (f : C(closedBall (0 : ℂ) 1, ℂ)) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskZeroExtend f z = f ⟨z, hz⟩ := by
  classical simp [diskZeroExtend, hz]

@[simp, grind =]
lemma diskZeroExtend_of_notMem (f : C(closedBall (0 : ℂ) 1, ℂ)) {z : ℂ}
    (hz : z ∉ closedBall (0 : ℂ) 1) :
    diskZeroExtend f z = 0 := by
  classical simp [diskZeroExtend, hz]

@[grind =]
lemma diskZeroExtend_coe (f : C(closedBall (0 : ℂ) 1, ℂ)) (z : closedBall (0 : ℂ) 1) :
    diskZeroExtend f z.val = f z :=
  diskZeroExtend_of_mem f z.property

/-- `Complex.diskZeroExtend f` is continuous on `Metric.closedBall (0 : ℂ) 1`. -/
theorem continuousOn_diskZeroExtend (f : C(closedBall (0 : ℂ) 1, ℂ)) :
    ContinuousOn (diskZeroExtend f) (closedBall (0 : ℂ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (closedBall (0 : ℂ) 1).domRestrict (diskZeroExtend f) = f := by
    ext z; exact diskZeroExtend_coe f z
  rw [heq]
  exact f.continuous

/-- Pointwise norm bound $\|\mathrm{diskZeroExtend}\, f\, z\| \le \|f\|$ across $\mathbb{C}$. -/
lemma norm_diskZeroExtend_le (f : C(closedBall (0 : ℂ) 1, ℂ)) (z : ℂ) :
    ‖diskZeroExtend f z‖ ≤ ‖f‖ := by
  by_cases hz : z ∈ closedBall (0 : ℂ) 1
  · rw [diskZeroExtend_of_mem f hz]; exact ContinuousMap.norm_coe_le_norm f ⟨z, hz⟩
  · rw [diskZeroExtend_of_notMem f hz, norm_zero]; exact norm_nonneg f

/-- The complex disc algebra $A(\mathbb{D}) \subseteq C(\overline{B(0, 1)}, \mathbb{C})$ of
continuous functions on `Metric.closedBall (0 : ℂ) 1` whose zero-extension is holomorphic on
`Metric.ball (0 : ℂ) 1`. -/
noncomputable def DiskAlgebra : Subalgebra ℂ C(closedBall (0 : ℂ) 1, ℂ) where
  carrier :=
    {f : C(closedBall (0 : ℂ) 1, ℂ) | DifferentiableOn ℂ (diskZeroExtend f) (ball (0 : ℂ) 1)}
  mul_mem' {f g} hf hg :=
    (DifferentiableOn.mul hf hg).congr fun _ hz ↦ by simp [ball_subset_closedBall hz]
  one_mem' :=
    (differentiableOn_const 1).congr fun _ hz ↦ by simp [ball_subset_closedBall hz]
  add_mem' {f g} hf hg :=
    (DifferentiableOn.add hf hg).congr fun _ hz ↦ by simp [ball_subset_closedBall hz]
  zero_mem' :=
    (differentiableOn_const 0).congr fun _ hz ↦ by simp [ball_subset_closedBall hz]
  algebraMap_mem' c :=
    (differentiableOn_const c).congr fun _ hz ↦ by
      simp [ball_subset_closedBall hz, Algebra.algebraMap_eq_smul_one]

/-- Explicit carrier formula for `Complex.DiskAlgebra`. -/
lemma diskAlgebra_def :
    (DiskAlgebra : Set C(closedBall (0 : ℂ) 1, ℂ)) =
      {f : C(closedBall (0 : ℂ) 1, ℂ) | DifferentiableOn ℂ (diskZeroExtend f) (ball (0 : ℂ) 1)} :=
  rfl

@[simp, grind =]
lemma mem_diskAlgebra_iff {f : C(closedBall (0 : ℂ) 1, ℂ)} :
    f ∈ DiskAlgebra ↔ DifferentiableOn ℂ (diskZeroExtend f) (ball (0 : ℂ) 1) :=
  Iff.rfl

/-- Weierstrass uniform-limit theorem: `Complex.DiskAlgebra` is a norm-closed subalgebra of
$C(\overline{B(0, 1)}, \mathbb{C})$. -/
theorem isClosed_diskAlgebra :
    IsClosed (DiskAlgebra : Set C(closedBall (0 : ℂ) 1, ℂ)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro F f hF hlim
  have hunif :
      TendstoUniformlyOn (fun n ↦ diskZeroExtend (F n)) (diskZeroExtend f)
        atTop (ball (0 : ℂ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with n hn z hz
    have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    rw [diskZeroExtend_of_mem f hzc, diskZeroExtend_of_mem (F n) hzc, dist_comm]
    exact (ContinuousMap.dist_apply_le_dist ⟨z, hzc⟩).trans_lt hn
  exact hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hF) isOpen_ball

/-- Complete Banach-algebra instance on $A(\mathbb{D})$. -/
instance instCompleteSpaceDiskAlgebra : CompleteSpace DiskAlgebra :=
  isClosed_diskAlgebra.completeSpace_coe

/-- Pointwise evaluation bound $\|f(z)\| \le \|f\|$ for $f \in A(\mathbb{D})$. -/
lemma norm_diskAlgebra_apply_le (f : DiskAlgebra) (z : closedBall (0 : ℂ) 1) :
    ‖f.val z‖ ≤ ‖f‖ :=
  ContinuousMap.norm_coe_le_norm f.val z

/-- The unit element $1 \in A(\mathbb{D})$ has supremum norm $1$. -/
lemma norm_one_diskAlgebra : ‖(1 : DiskAlgebra)‖ = 1 := by
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by simp
  · calc (1 : ℝ) = ‖(1 : DiskAlgebra).val ⟨0, mem_closedBall_self zero_le_one⟩‖ := by simp
      _ ≤ ‖(1 : DiskAlgebra)‖ := norm_diskAlgebra_apply_le 1 _

/-- Two elements of $A(\mathbb{D})$ that agree on the open unit disc $B(0, 1)$ are equal. -/
theorem eq_of_eqOn_ball_diskAlgebra {f g : DiskAlgebra}
    (h : ∀ z : ball (0 : ℂ) 1, f.val ⟨z.val, ball_subset_closedBall z.property⟩ =
      g.val ⟨z.val, ball_subset_closedBall z.property⟩) : f = g := by
  have heq_cl : EqOn (diskZeroExtend f.val) (diskZeroExtend g.val) (closure (ball (0 : ℂ) 1)) :=
    Set.EqOn.of_subset_closure
      (fun z hz ↦ by
        rw [diskZeroExtend_of_mem _ (ball_subset_closedBall hz),
          diskZeroExtend_of_mem _ (ball_subset_closedBall hz)]
        exact h ⟨z, hz⟩)
      (by rw [closure_ball _ one_ne_zero]; exact continuousOn_diskZeroExtend f.val)
      (by rw [closure_ball _ one_ne_zero]; exact continuousOn_diskZeroExtend g.val)
      subset_closure le_rfl
  rw [closure_ball _ one_ne_zero] at heq_cl
  apply Subtype.ext
  ext z
  simpa only [diskZeroExtend_coe] using heq_cl z.property

/-- Maximum modulus principle on $A(\mathbb{D})$: if $\|f(\zeta)\| \le M$ on the unit circle
$\|\zeta\| = 1$ with $0 \le M$, then $\|f\| \le M$ in $A(\mathbb{D})$. -/
theorem norm_le_of_forall_sphere_norm_le_diskAlgebra {f : DiskAlgebra} {M : ℝ} (hM : 0 ≤ M)
    (hsph : ∀ z : closedBall (0 : ℂ) 1, ‖z.val‖ = 1 → ‖f.val z‖ ≤ M) : ‖f‖ ≤ M := by
  refine (ContinuousMap.norm_le _ hM).mpr fun z ↦ ?_
  have hdiff : DiffContOnCl ℂ (diskZeroExtend f.val) (ball (0 : ℂ) 1) :=
    ⟨f.property, by rw [closure_ball _ one_ne_zero]; exact continuousOn_diskZeroExtend f.val⟩
  have hfront : ∀ w ∈ frontier (ball (0 : ℂ) 1), ‖diskZeroExtend f.val w‖ ≤ M := by
    intro w hw
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hw
    have hwc : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr hw.le
    rw [diskZeroExtend_of_mem f.val hwc]
    exact hsph ⟨w, hwc⟩ hw
  have hz_cl : z.val ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]; exact z.property
  change ‖f.val z‖ ≤ M
  simpa only [diskZeroExtend_coe] using
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hfront hz_cl

/-- The coordinate generator $z \mapsto z$ in $A(\mathbb{D})$. -/
noncomputable def diskCoord : DiskAlgebra :=
  ⟨⟨fun z : closedBall (0 : ℂ) 1 ↦ z.val, continuous_subtypeVal⟩,
    differentiableOn_id.congr fun _ hz ↦ diskZeroExtend_of_mem _ (ball_subset_closedBall hz)⟩

/-- Explicit underlying map of `Complex.diskCoord`. -/
lemma diskCoord_def :
    (diskCoord.val : closedBall (0 : ℂ) 1 → ℂ) = fun z ↦ z.val := rfl

@[simp, grind =]
lemma coe_diskCoord_apply (z : closedBall (0 : ℂ) 1) : diskCoord.val z = z.val := rfl

/-- The coordinate generator `Complex.diskCoord` has supremum norm $1$. -/
theorem norm_diskCoord : ‖diskCoord‖ = 1 := by
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ zero_le_one).mpr fun z ↦ mem_closedBall_zero_iff.mp z.property
  · have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    calc (1 : ℝ) = ‖diskCoord.val ⟨1, h1⟩‖ := by simp
      _ ≤ ‖diskCoord‖ := norm_diskAlgebra_apply_le diskCoord ⟨1, h1⟩

/-- Canonical $\mathbb{C}$-algebra homomorphism evaluating complex polynomials at
`Complex.diskCoord` in $A(\mathbb{D})$. -/
noncomputable def polynomialToDiskAlgebra : Polynomial ℂ →ₐ[ℂ] DiskAlgebra :=
  Polynomial.aeval diskCoord

/-- Explicit formula for `Complex.polynomialToDiskAlgebra`. -/
lemma polynomialToDiskAlgebra_def :
    polynomialToDiskAlgebra = Polynomial.aeval diskCoord := rfl

@[simp, grind =]
lemma coe_polynomialToDiskAlgebra_apply (p : Polynomial ℂ) (z : closedBall (0 : ℂ) 1) :
    (polynomialToDiskAlgebra p).val z = p.eval z.val := by
  let ev : DiskAlgebra →ₐ[ℂ] ℂ :=
    { toFun := fun f ↦ f.val z
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one] }
  change ev (Polynomial.aeval diskCoord p) = p.eval z.val
  rw [← Polynomial.aeval_algHom_apply]
  change Polynomial.aeval z.val p = p.eval z.val
  exact Polynomial.aeval_def _ _

end CarrierAndBanachStructure

section HInftyEmbeddingAndRadialDilations

/-- Multiplying a point of `Metric.closedBall (0 : ℂ) 1` by $r \in [0, 1)$ lands in
`Metric.ball (0 : ℂ) 1`. -/
lemma ofReal_mul_mem_ball_of_mem_Ico {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  nlinarith [hr.1, hr.2, norm_nonneg z]

/-- Canonical isometric $\mathbb{C}$-algebra restriction $A(\mathbb{D}) \hookrightarrow
H^\infty_b(B(0, 1))$. -/
noncomputable def diskAlgebraToHInfty : DiskAlgebra →ₐ[ℂ] HInftyBanachAlg (ball (0 : ℂ) 1) where
  toFun f :=
    toHInftyBanachAlg
      ⟨f.property, ‖f‖, norm_nonneg f, fun z _ ↦ norm_diskZeroExtend_le f.val z⟩
  map_one' := by
    apply Subtype.ext; ext z
    simp [coe_toHInftyBanachAlg_apply, ball_subset_closedBall z.property]
  map_mul' f g := by
    apply Subtype.ext; ext z
    change diskZeroExtend (f * g).val z.val =
        diskZeroExtend f.val z.val * diskZeroExtend g.val z.val
    rw [diskZeroExtend_of_mem _ (ball_subset_closedBall z.property),
      diskZeroExtend_of_mem _ (ball_subset_closedBall z.property),
      diskZeroExtend_of_mem _ (ball_subset_closedBall z.property)]
    rfl
  map_zero' := by
    apply Subtype.ext; ext z
    simp [coe_toHInftyBanachAlg_apply, ball_subset_closedBall z.property]
  map_add' f g := by
    apply Subtype.ext; ext z
    change diskZeroExtend (f + g).val z.val =
        diskZeroExtend f.val z.val + diskZeroExtend g.val z.val
    rw [diskZeroExtend_of_mem _ (ball_subset_closedBall z.property),
      diskZeroExtend_of_mem _ (ball_subset_closedBall z.property),
      diskZeroExtend_of_mem _ (ball_subset_closedBall z.property)]
    rfl
  commutes' c := by
    apply Subtype.ext; ext z
    simp [coe_toHInftyBanachAlg_apply, ball_subset_closedBall z.property,
        Algebra.algebraMap_eq_smul_one]

/-- Explicit underlying formula for `Complex.diskAlgebraToHInfty`. -/
lemma diskAlgebraToHInfty_def (f : DiskAlgebra) (z : ball (0 : ℂ) 1) :
    (diskAlgebraToHInfty f).val z = diskZeroExtend f.val z.val := rfl

@[simp, grind =]
lemma coe_diskAlgebraToHInfty_apply (f : DiskAlgebra) (z : ball (0 : ℂ) 1) :
    (diskAlgebraToHInfty f).val z = f.val ⟨z.val, ball_subset_closedBall z.property⟩ :=
  diskZeroExtend_of_mem f.val (ball_subset_closedBall z.property)

/-- `Complex.diskAlgebraToHInfty` preserves the supremum norm:
$\|f|_{B(0, 1)}\|_{H^\infty} = \|f\|_{A(\mathbb{D})}$. -/
theorem norm_diskAlgebraToHInfty (f : DiskAlgebra) :
    ‖diskAlgebraToHInfty f‖ = ‖f‖ := by
  apply le_antisymm
  · refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun z ↦ ?_
    change ‖(diskAlgebraToHInfty f).val z‖ ≤ ‖f‖
    rw [coe_diskAlgebraToHInfty_apply]
    exact norm_diskAlgebra_apply_le f _
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun z ↦ ?_
    have hcl : z.val ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]; exact z.property
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hcl
    have hcont : Tendsto (fun n ↦ ‖diskZeroExtend f.val (u n)‖) atTop
        (𝓝 ‖diskZeroExtend f.val z.val‖) :=
      continuous_norm.continuousAt.tendsto.comp
        ((continuousOn_diskZeroExtend f.val z.val z.property).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
            (Eventually.of_forall fun n ↦ ball_subset_closedBall (hu_mem n))))
    rw [diskZeroExtend_coe] at hcont
    refine le_of_tendsto hcont (Eventually.of_forall fun n ↦ ?_)
    rw [diskZeroExtend_of_mem f.val (ball_subset_closedBall (hu_mem n)),
      ← coe_diskAlgebraToHInfty_apply f ⟨u n, hu_mem n⟩]
    exact BoundedContinuousFunction.norm_coe_le_norm (diskAlgebraToHInfty f).val _

/-- The canonical restriction $A(\mathbb{D}) \hookrightarrow H^\infty_b(B(0, 1))$ is an
isometry. -/
theorem isometry_diskAlgebraToHInfty : Isometry diskAlgebraToHInfty :=
  AddMonoidHomClass.isometry_of_norm diskAlgebraToHInfty.toAddMonoidHom norm_diskAlgebraToHInfty

/-- The canonical restriction $A(\mathbb{D}) \hookrightarrow H^\infty_b(B(0, 1))$ is injective. -/
theorem diskAlgebraToHInfty_injective : Function.Injective diskAlgebraToHInfty :=
  isometry_diskAlgebraToHInfty.injective

/-- Radial dilation $F \mapsto (z \mapsto F(r z))$ mapping $H^\infty_b(B(0, 1))$ into
$A(\mathbb{D})$ for $r \in [0, 1)$. -/
noncomputable def hInftyToDiskAlgebraDilate (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
    HInftyBanachAlg (ball (0 : ℂ) 1) →ₐ[ℂ] DiskAlgebra where
  toFun F :=
    ⟨⟨fun z : closedBall
        (0 : ℂ) 1 ↦ F.val ⟨(r : ℂ) * z.val, ofReal_mul_mem_ball_of_mem_Ico hr z.property⟩,
      F.val.continuous.comp
        ((continuous_const.mul continuous_subtypeVal).subtype_mk fun z ↦
          ofReal_mul_mem_ball_of_mem_Ico hr z.property)⟩, by
      rw [mem_diskAlgebra_iff]
      have hcomp : DifferentiableOn ℂ (fun z : ℂ ↦ bcfZeroExtend F.val ((r : ℂ) * z))
          (ball (0 : ℂ) 1) :=
        F.property.comp ((differentiableOn_const (r : ℂ)).mul differentiableOn_id) fun z hz ↦
          ofReal_mul_mem_ball_of_mem_Ico hr (ball_subset_closedBall hz)
      refine hcomp.congr fun z hz ↦ ?_
      have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
      rw [diskZeroExtend_of_mem _ hzc,
        bcfZeroExtend_of_mem F.val (ofReal_mul_mem_ball_of_mem_Ico hr hzc)]
      rfl⟩
  map_one' := by apply Subtype.ext; ext z; rfl
  map_mul' _ _ := by apply Subtype.ext; ext z; rfl
  map_zero' := by apply Subtype.ext; ext z; rfl
  map_add' _ _ := by apply Subtype.ext; ext z; rfl
  commutes' c := by
    apply Subtype.ext; ext z
    simp [Algebra.algebraMap_eq_smul_one]

/-- Explicit underlying formula for `Complex.hInftyToDiskAlgebraDilate`. -/
lemma hInftyToDiskAlgebraDilate_def (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1)
    (F : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ((hInftyToDiskAlgebraDilate r hr F).val : closedBall (0 : ℂ) 1 → ℂ) =
      fun z ↦ F.val ⟨(r : ℂ) * z.val, ofReal_mul_mem_ball_of_mem_Ico hr z.property⟩ := rfl

@[simp, grind =]
lemma coe_hInftyToDiskAlgebraDilate_apply (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1)
    (F : HInftyBanachAlg (ball (0 : ℂ) 1)) (z : closedBall (0 : ℂ) 1) :
    (hInftyToDiskAlgebraDilate r hr F).val z =
      F.val ⟨(r : ℂ) * z.val, ofReal_mul_mem_ball_of_mem_Ico hr z.property⟩ := rfl

/-- Radial dilation $H^\infty_b(B(0, 1)) \to A(\mathbb{D})$ is contractive. -/
theorem norm_hInftyToDiskAlgebraDilate_le (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1)
    (F : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ‖hInftyToDiskAlgebraDilate r hr F‖ ≤ ‖F‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg F)).mpr fun _ ↦
    BoundedContinuousFunction.norm_coe_le_norm F.val _

/-- Radial dilation $f_r(z) = f(r z)$ on $A(\mathbb{D})$ for $r \in [0, 1)$, bundled as a
$\mathbb{C}$-algebra endomorphism. -/
noncomputable def diskDilate (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) : DiskAlgebra →ₐ[ℂ] DiskAlgebra :=
  (hInftyToDiskAlgebraDilate r hr).comp diskAlgebraToHInfty

/-- Explicit composition formula for `Complex.diskDilate`. -/
lemma diskDilate_def (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
    diskDilate r hr = (hInftyToDiskAlgebraDilate r hr).comp diskAlgebraToHInfty := rfl

@[simp, grind =]
lemma coe_diskDilate_apply (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) (f : DiskAlgebra)
    (z : closedBall (0 : ℂ) 1) :
    (diskDilate r hr f).val z =
      f.val ⟨(r : ℂ) * z.val, ball_subset_closedBall
          (ofReal_mul_mem_ball_of_mem_Ico hr z.property)⟩ := by
  simp [diskDilate_def]

/-- Compatibility between `Complex.hInftyToDiskAlgebraDilate` and `Complex.diskDilate`. -/
@[simp, grind =]
lemma hInftyToDiskAlgebraDilate_diskAlgebraToHInfty (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1)
    (f : DiskAlgebra) :
    hInftyToDiskAlgebraDilate r hr (diskAlgebraToHInfty f) = diskDilate r hr f := rfl

/-- Radial dilation on $A(\mathbb{D})$ is contractive: $\|f_r\| \le \|f\|$. -/
theorem norm_diskDilate_le (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) (f : DiskAlgebra) :
    ‖diskDilate r hr f‖ ≤ ‖f‖ :=
  (norm_hInftyToDiskAlgebraDilate_le r hr _).trans_eq (norm_diskAlgebraToHInfty f)

/-- Uniform convergence of radial dilations in $A(\mathbb{D})$: $f_r \to f$ in norm as
$r \to 1^-$. -/
theorem tendsto_diskDilate (f : DiskAlgebra) :
    Tendsto (fun r : ℝ ↦ if hr : r ∈ Ico (0 : ℝ) 1 then diskDilate r hr f else f)
      (𝓝[<] (1 : ℝ)) (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hunif : UniformContinuousOn (diskZeroExtend f.val) (closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous
      (continuousOn_diskZeroExtend f.val)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  have hev : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r ∈ Ioo (max (0 : ℝ) (1 - δ)) 1 :=
    Ioo_mem_nhdsLT (max_lt zero_lt_one (by linarith))
  filter_upwards [hev] with r ⟨hr_lo, hr_hi⟩
  have hr0 : 0 ≤ r := (le_max_left _ _).trans hr_lo.le
  have hr_mem : r ∈ Ico (0 : ℝ) 1 := ⟨hr0, hr_hi⟩
  simp only [hr_mem, ↓reduceDIte, dist_eq_norm]
  have hle : ‖diskDilate r hr_mem f - f‖ ≤ ε / 2 := by
    refine (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun z ↦ ?_
    have hrz : (r : ℂ) * z.val ∈ closedBall (0 : ℂ) 1 :=
      ball_subset_closedBall (ofReal_mul_mem_ball_of_mem_Ico hr_mem z.property)
    have hdist_z : dist ((r : ℂ) * z.val) z.val < δ := by
      rw [dist_eq_norm, show (r : ℂ) * z.val - z.val =
          (((r - 1 : ℝ) : ℂ)) * z.val by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr_hi)]
      have h1 : 1 - r < δ := by linarith [le_max_right (0 : ℝ) (1 - δ)]
      have hz1 : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
      nlinarith [norm_nonneg z.val]
    have hbound := hδ ((r : ℂ) * z.val) hrz z.val z.property hdist_z
    rw [diskZeroExtend_of_mem f.val hrz, diskZeroExtend_coe f z, dist_eq_norm] at hbound
    change ‖(diskDilate r hr_mem f).val z - f.val z‖ ≤ ε / 2
    rw [coe_diskDilate_apply]
    exact hbound.le
  exact hle.trans_lt (half_lt_self hε)

end HInftyEmbeddingAndRadialDilations

section PolynomialDensityAndGelfandSpectrum

private lemma exists_polynomial_norm_sub_diskDilate_lt (f : DiskAlgebra) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℂ, ‖polynomialToDiskAlgebra p - diskDilate r ⟨hr.1.le, hr.2⟩ f‖ < ε := by
  let q : ℝ := (r + 1) / 2
  have hq_pos : 0 < q := by dsimp only [q]; linarith [hr.1]
  have hr_lt_q : r < q := by dsimp only [q]; linarith [hr.2]
  have hq_lt_one : q < 1 := by dsimp only [q]; linarith [hr.2]
  let c : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n (diskZeroExtend f.val) 0
  have hsum_R : Summable (fun n : ℕ ↦ ‖c n‖ * r ^ n) := by
    have hpt := (hasSum_taylorSeries_on_ball (f := diskZeroExtend f.val) (c := 0) (r :=
        1) f.property
      (show (q : ℂ) ∈ ball (0 : ℂ) 1 by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos]
        exact hq_lt_one)).summable
    have hbound : ∃ C : ℝ, ∀ n : ℕ, ‖c n‖ * q ^ n ≤ C := by
      obtain ⟨C, hC⟩ := hpt.norm.tendsto_atTop_zero.bddAbove_range
      refine ⟨C, fun n ↦ ?_⟩
      have hn : ‖(n.factorial : ℂ)⁻¹ • ((q : ℂ) - 0) ^ n •
          iteratedDeriv n (diskZeroExtend f.val) 0‖ ≤ C := hC ⟨n, rfl⟩
      have heq : ‖(n.factorial : ℂ)⁻¹ • ((q : ℂ) - 0) ^ n •
          iteratedDeriv n (diskZeroExtend f.val) 0‖ = ‖c n‖ * q ^ n := by
        rw [sub_zero, smul_eq_mul, smul_eq_mul,
          show (n.factorial : ℂ)⁻¹ * ((q : ℂ) ^ n * iteratedDeriv n (diskZeroExtend f.val) 0) =
            c n * (q : ℂ) ^ n by dsimp only [c]; ring,
          norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos]
      exact heq ▸ hn
    rcases hbound with ⟨C, hC⟩
    have hratio_lt : r / q < 1 := (div_lt_one hq_pos).mpr hr_lt_q
    have hgeom : Summable (fun n : ℕ ↦ C * (r / q) ^ n) :=
      (summable_geometric_of_lt_one (div_nonneg hr.1.le hq_pos.le) hratio_lt).mul_left C
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr.1.le n))
      (fun n ↦ ?_) hgeom
    have hrew : ‖c n‖ * r ^ n = (‖c n‖ * q ^ n) * (r / q) ^ n := by
      rw [mul_assoc, ← mul_pow, mul_div_cancel₀ r hq_pos.ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (hC n) (pow_nonneg (div_nonneg hr.1.le hq_pos.le) n)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hsum_R.hasSum.tendsto_sum_nat) (ε / 2) (half_pos hε)
  have htail_lt : ∑' n : ℕ, ‖c (n + N)‖ * r ^ (n + N) < ε / 2 := by
    have hshift : (∑' n : ℕ, ‖c (n + N)‖ * r ^ (n + N)) =
        (∑' n : ℕ, ‖c n‖ * r ^ n) - ∑ n ∈ Finset.range N, ‖c n‖ * r ^ n := by
      rw [← hsum_R.sum_add_tsum_nat_add N, add_sub_cancel_left]
    rw [hshift]
    have hdist := hN N le_rfl
    rw [Real.dist_eq, abs_sub_comm] at hdist
    have hnn : 0 ≤ (∑' n : ℕ, ‖c n‖ * r ^ n) - ∑ n ∈ Finset.range N, ‖c n‖ * r ^ n := by
      rw [← hshift]; exact tsum_nonneg fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr.1.le _)
    rwa [abs_of_nonneg hnn] at hdist
  let p : Polynomial ℂ :=
    ∑ n ∈ Finset.range N, Polynomial.C (c n * (r : ℂ) ^ n) * Polynomial.X ^ n
  refine ⟨p, ?_⟩
  have hp_eval : ∀ z : closedBall (0 : ℂ) 1,
      (polynomialToDiskAlgebra p).val z = ∑ n ∈ Finset.range N, c n * ((r : ℂ) * z.val) ^ n := by
    intro z
    rw [coe_polynomialToDiskAlgebra_apply]
    change Polynomial.evalRingHom z.val p = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_pow]
    ring
  have hle : ‖polynomialToDiskAlgebra p - diskDilate r ⟨hr.1.le, hr.2⟩ f‖ ≤ ε / 2 := by
    refine (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun z ↦ ?_
    have hrz : (r : ℂ) * z.val ∈ ball (0 : ℂ) 1 :=
        ofReal_mul_mem_ball_of_mem_Ico ⟨hr.1.le, hr.2⟩ z.property
    have hhas := hasSum_taylorSeries_on_ball (f := diskZeroExtend f.val) (c := 0) (r :=
        1) f.property hrz
    have hhas' : HasSum (fun n : ℕ ↦ c n * ((r : ℂ) * z.val) ^ n)
        ((diskDilate r ⟨hr.1.le, hr.2⟩ f).val z) := by
      have heq_val : diskZeroExtend f.val ((r : ℂ) * z.val) =
          (diskDilate r ⟨hr.1.le, hr.2⟩ f).val z := by
        rw [diskZeroExtend_of_mem f.val (ball_subset_closedBall hrz)]
        exact (coe_diskDilate_apply r ⟨hr.1.le, hr.2⟩ f z).symm
      rw [← heq_val]
      refine hhas.congr_fun fun n ↦ ?_
      simp only [sub_zero, smul_eq_mul, c]; ring
    have hdiff : (polynomialToDiskAlgebra p).val z - (diskDilate r ⟨hr.1.le, hr.2⟩ f).val z =
        -(∑' n : ℕ, c (n + N) * ((r : ℂ) * z.val) ^ (n + N)) := by
      rw [hp_eval z, ← hhas'.tsum_eq, ← hhas'.summable.sum_add_tsum_nat_add N]
      ring
    have hterm_le : ∀ k : ℕ, ‖c k * ((r : ℂ) * z.val) ^ k‖ ≤ ‖c k‖ * r ^ k := fun k ↦ by
      rw [norm_mul (c k), norm_pow, norm_mul (r : ℂ), Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr.1]
      have hz1 : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hr.1.le (norm_nonneg z.val)) (by nlinarith [hr.1]) k)
        (norm_nonneg _)
    change ‖(polynomialToDiskAlgebra p).val z - (diskDilate r ⟨hr.1.le, hr.2⟩ f).val z‖ ≤ ε / 2
    rw [hdiff, norm_neg]
    have hsum_tail_norm : Summable (fun n : ℕ ↦ ‖c (n + N) * ((r : ℂ) * z.val) ^ (n + N)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hterm_le (n + N))
        ((summable_nat_add_iff N).mpr hsum_R)
    calc ‖∑' n : ℕ, c (n + N) * ((r : ℂ) * z.val) ^ (n + N)‖
        ≤ ∑' n : ℕ, ‖c (n + N) * ((r : ℂ) * z.val) ^ (n + N)‖ :=
          norm_tsum_le_tsum_norm hsum_tail_norm
      _ ≤ ∑' n : ℕ, ‖c (n + N)‖ * r ^ (n + N) :=
          hsum_tail_norm.tsum_le_tsum (fun n ↦ hterm_le (n + N))
            ((summable_nat_add_iff N).mpr hsum_R)
      _ ≤ ε / 2 := htail_lt.le
  exact hle.trans_lt (half_lt_self hε)

/-- **Polynomial norm-density in $A(\mathbb{D})$**: every function in the disc algebra
$A(\mathbb{D})$ is a uniform limit on $\overline{B(0, 1)}$ of complex polynomials. -/
theorem denseRange_polynomialToDiskAlgebra : DenseRange polynomialToDiskAlgebra := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  have htend := Metric.tendsto_nhds.mp (tendsto_diskDilate f) (ε / 2) (half_pos hε)
  have hIoo : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨r, hr, hr_dist⟩ := (hIoo.and htend).exists
  have hr_ico : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  simp only [hr_ico, ↓reduceDIte, dist_eq_norm] at hr_dist
  obtain ⟨p, hp⟩ := exists_polynomial_norm_sub_diskDilate_lt f hr (half_pos hε)
  refine ⟨p, ?_⟩
  rw [dist_eq_norm]
  calc ‖f - polynomialToDiskAlgebra p‖
      = ‖(f - diskDilate r hr_ico f) + (diskDilate r hr_ico f - polynomialToDiskAlgebra p)‖ := by
        congr 1; abel
    _ ≤ ‖f - diskDilate r hr_ico f‖ + ‖diskDilate r hr_ico f - polynomialToDiskAlgebra p‖ :=
        norm_add_le _ _
    _ = ‖diskDilate r hr_ico f - f‖ + ‖polynomialToDiskAlgebra p - diskDilate r hr_ico f‖ := by
        rw [norm_sub_rev f (diskDilate r hr_ico f),
          norm_sub_rev (diskDilate r hr_ico f) (polynomialToDiskAlgebra p)]
    _ < ε / 2 + ε / 2 := add_lt_add hr_dist hp
    _ = ε := add_halves ε

/-- Point-evaluation Gelfand character $\delta_z \in \mathfrak{M}(A(\mathbb{D}))$ at
$z \in \overline{B(0, 1)}$. -/
noncomputable def diskAlgebraEvalCharacter (z : closedBall (0 : ℂ) 1) :
    characterSpace ℂ DiskAlgebra where
  val :=
    { toFun := fun f ↦ f.val z
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (ContinuousMap.evalCLM ℂ z).continuous.comp continuous_subtypeVal }
  property := by
    rw [CharacterSpace.eq_set_map_one_map_mul]
    exact ⟨rfl, fun _ _ ↦ rfl⟩

/-- Explicit underlying function of `Complex.diskAlgebraEvalCharacter`. -/
lemma diskAlgebraEvalCharacter_def (z : closedBall (0 : ℂ) 1) :
    (diskAlgebraEvalCharacter z : DiskAlgebra → ℂ) = fun f ↦ f.val z := rfl

@[simp, grind =]
lemma diskAlgebraEvalCharacter_apply (z : closedBall (0 : ℂ) 1) (f : DiskAlgebra) :
    diskAlgebraEvalCharacter z f = f.val z := rfl

/-- Every Gelfand character on $A(\mathbb{D})$ is contractive: $\|\varphi(f)\| \le \|f\|$. -/
theorem norm_diskAlgebra_character_apply_le (φ : characterSpace ℂ DiskAlgebra) (f : DiskAlgebra) :
    ‖φ f‖ ≤ ‖f‖ :=
  spectrum.norm_le_norm_of_mem (WeakDual.CharacterSpace.apply_mem_spectrum φ f)

/-- **Gelfand spectrum surjectivity for $A(\mathbb{D})$**: every Gelfand character
$\varphi \in \mathfrak{M}(A(\mathbb{D}))$ is point evaluation at
$z = \varphi(\mathrm{diskCoord}) \in \overline{B(0, 1)}$. -/
theorem diskAlgebraEvalCharacter_surjective : Function.Surjective diskAlgebraEvalCharacter := by
  intro φ
  have hz_mem : φ diskCoord ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]
    exact (norm_diskAlgebra_character_apply_le φ diskCoord).trans_eq norm_diskCoord
  let z : closedBall (0 : ℂ) 1 := ⟨φ diskCoord, hz_mem⟩
  refine ⟨z, ?_⟩
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  have hcont_φ : Continuous (fun f : DiskAlgebra ↦ φ f) := φ.val.continuous
  have hcont_ev : Continuous (fun f : DiskAlgebra ↦ diskAlgebraEvalCharacter z f) :=
    (diskAlgebraEvalCharacter z).val.continuous
  have heq_fun : (fun f : DiskAlgebra ↦ diskAlgebraEvalCharacter z f) = (fun f ↦ φ f) := by
    refine denseRange_polynomialToDiskAlgebra.equalizer hcont_ev hcont_φ ?_
    ext p
    change (polynomialToDiskAlgebra p).val z = φ (polynomialToDiskAlgebra p)
    rw [coe_polynomialToDiskAlgebra_apply, polynomialToDiskAlgebra_def]
    let φ_alg : DiskAlgebra →ₐ[ℂ] ℂ := CharacterSpace.toAlgHom φ
    change p.eval (φ_alg diskCoord) = φ_alg (Polynomial.aeval diskCoord p)
    rw [← Polynomial.aeval_algHom_apply]
    exact (Polynomial.aeval_def _ _).symm
  intro f
  exact congrFun heq_fun f

/-- Point-evaluation Gelfand characters on $A(\mathbb{D})$ separate points of
$\overline{B(0, 1)}$. -/
theorem diskAlgebraEvalCharacter_injective : Function.Injective diskAlgebraEvalCharacter := by
  intro z w hzw
  apply Subtype.ext
  have h := congrArg (fun φ : characterSpace ℂ DiskAlgebra ↦ φ diskCoord) hzw
  simpa only [diskAlgebraEvalCharacter_apply, coe_diskCoord_apply] using h

/-- Pointwise characterization of unimodular $n$-tuples in $A(\mathbb{D})$: a tuple
$f : \mathrm{Fin}\,n \to A(\mathbb{D})$ is unimodular if and only if its entries have no common
zero on $\overline{B(0, 1)}$. -/
theorem isUnimodularTuple_diskAlgebra_iff {n : ℕ} {f : Fin n → DiskAlgebra} :
    Ring.IsUnimodularTuple f ↔ ∀ z : closedBall (0 : ℂ) 1, ∃ i : Fin n, (f i).val z ≠ 0 := by
  refine ⟨fun ⟨g, hg⟩ z ↦ ?_, fun hne ↦ ?_⟩
  · by_contra! hzero
    have heval : (∑ i, g i * f i).val z = (1 : DiskAlgebra).val z :=
      congrArg (fun u : DiskAlgebra ↦ u.val z) hg
    have hlhs : (∑ i, g i * f i).val z = ∑ i, (g i).val z * (f i).val z := by
      have hmap := map_sum (diskAlgebraEvalCharacter z) (fun i ↦ g i * f i) Finset.univ
      simpa only [diskAlgebraEvalCharacter_apply, map_mul] using hmap
    rw [hlhs] at heval
    have h0 : ∑ i, (g i).val z * (f i).val z = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hzero i, mul_zero]
    rw [h0] at heval
    exact zero_ne_one heval
  · rw [Ring.isUnimodularTuple_iff_ideal_span_eq_top]
    by_contra hlt
    obtain ⟨M, _, hIM⟩ := (Ideal.span (Set.range f)).exists_le_maximal hlt
    let φ : characterSpace ℂ DiskAlgebra := M.toCharacterSpace
    obtain ⟨z, hz⟩ := diskAlgebraEvalCharacter_surjective φ
    obtain ⟨i, hi⟩ := hne z
    have h0 : (f i).val z = 0 := by
      rw [← diskAlgebraEvalCharacter_apply z (f i), hz]
      exact M.toCharacterSpace_apply_eq_zero_of_mem (hIM (Ideal.subset_span ⟨i, rfl⟩))
    exact hi h0

/-- Pointwise characterization of units in $A(\mathbb{D})$: $f \in A(\mathbb{D})$ is a unit if and
only if $f(z) \ne 0$ for all $z \in \overline{B(0, 1)}$. -/
theorem isUnit_diskAlgebra_iff {f : DiskAlgebra} :
    IsUnit f ↔ ∀ z : closedBall (0 : ℂ) 1, f.val z ≠ 0 := by
  have h1 : IsUnit f ↔ Ring.IsUnimodularTuple ![f] :=
    (Ring.isUnimodularTuple_one_iff (f := ![f])).symm
  rw [h1, isUnimodularTuple_diskAlgebra_iff]
  exact ⟨fun h z ↦ let ⟨i, hi⟩ := h z; by simpa [Fin.eq_zero i] using hi,
    fun h z ↦ ⟨0, by simpa using h z⟩⟩

/-- Pointwise characterization of invertible pairs in $A(\mathbb{D})$: $(f, g)$ is invertible if
and only if $f$ and $g$ have no common zero on $\overline{B(0, 1)}$. -/
theorem isInvertiblePair_diskAlgebra_iff {f g : DiskAlgebra} :
    Ring.IsInvertiblePair f g ↔ ∀ z : closedBall (0 : ℂ) 1, f.val z ≠ 0 ∨ g.val z ≠ 0 := by
  have h2 : Ring.IsInvertiblePair f g ↔ Ring.IsUnimodularTuple ![f, g] :=
    (Ring.isUnimodularTuple_two_iff (f := ![f, g])).symm
  rw [h2, isUnimodularTuple_diskAlgebra_iff]
  refine ⟨fun h z ↦ ?_, fun h z ↦ ?_⟩
  · obtain ⟨i, hi⟩ := h z
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rcases h z with hf | hg
    · exact ⟨0, hf⟩
    · exact ⟨1, hg⟩

/-- Pointwise characterization of invertible triples in $A(\mathbb{D})$: $(f, g, h)$ is invertible
if and only if $f$, $g$, and $h$ have no common zero on $\overline{B(0, 1)}$. -/
theorem isInvertibleTriple_diskAlgebra_iff {f g h : DiskAlgebra} :
    Ring.IsInvertibleTriple f g h ↔
      ∀ z : closedBall (0 : ℂ) 1, f.val z ≠ 0 ∨ g.val z ≠ 0 ∨ h.val z ≠ 0 := by
  rw [Ring.isInvertibleTriple_iff_isUnimodularTuple, isUnimodularTuple_diskAlgebra_iff]
  refine ⟨fun hu z ↦ ?_, fun hu z ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hu z
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rcases hu z with hf | hg | hh
    · exact ⟨0, hf⟩
    · exact ⟨1, hg⟩
    · exact ⟨2, hh⟩

end PolynomialDensityAndGelfandSpectrum

section Witnesses

/-- Negative witness: `Complex.diskCoord` is not a unit in $A(\mathbb{D})$ since it vanishes at
$0$. -/
theorem not_isUnit_diskCoord : ¬ IsUnit diskCoord := by
  rw [isUnit_diskAlgebra_iff]
  push Not
  exact ⟨⟨0, mem_closedBall_self zero_le_one⟩, rfl⟩

/-- Positive unit witness: $2 + z$ is a unit in $A(\mathbb{D})$. -/
theorem isUnit_two_add_diskCoord : IsUnit (2 + diskCoord) := by
  rw [isUnit_diskAlgebra_iff]
  intro z h0
  have hz : z.val = -2 := by
    have hval : (2 : ℂ) + z.val = 0 := h0
    linear_combination hval
  have hnorm : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
  rw [hz, norm_neg, Complex.norm_ofNat] at hnorm
  linarith

/-- Positive invertible-pair witness: $(z, 1 - z)$ is an invertible pair in $A(\mathbb{D})$. -/
theorem isInvertiblePair_diskCoord_one_sub_diskCoord :
    Ring.IsInvertiblePair diskCoord (1 - diskCoord) :=
  ⟨1, 1, by ring⟩

end Witnesses

section RieszBlaschkeFactorization

open scoped ComplexConjugate

private lemma norm_finset_prod_sub_one_le {ι : Type} (s : Finset ι) (w : ι → ℂ)
    (hw : ∀ k ∈ s, ‖w k‖ ≤ 1) :
    ‖(∏ k ∈ s, w k) - 1‖ ≤ ∑ k ∈ s, ‖w k - 1‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    have ha : ‖w a‖ ≤ 1 := hw a (Finset.mem_insert_self a s)
    have ih' := ih fun k hk ↦ hw k (Finset.mem_insert_of_mem hk)
    have hmul : ‖w a * ((∏ k ∈ s, w k) - 1)‖ ≤ ‖(∏ k ∈ s, w k) - 1‖ := by
      rw [norm_mul]; nlinarith [norm_nonneg ((∏ k ∈ s, w k) - 1)]
    have htri := norm_add_le (w a * ((∏ k ∈ s, w k) - 1)) (w a - 1)
    rw [show w a * ((∏ k ∈ s, w k) - 1) + (w a - 1) = w a * (∏ k ∈ s, w k) - 1 by ring] at htri
    linarith

private lemma exists_blaschkeSeq_of_isBlaschkeElement {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : IsBlaschkeElement B) :
    ∃ (ι : Type) (u : Circle) (z : ι → ℂ) (hz : IsBlaschkeSeq z),
      B = blaschkeSeqHInfty u hz := by
  rcases hB with ⟨u, A, hA, rfl⟩ | ⟨u, z, hz, rfl⟩
  · let L : List ℂ := A.toList
    let z : Fin L.length → ℂ := fun i ↦ L[i]
    have hz : IsBlaschkeSeq z := isBlaschkeSeq_of_finite fun i ↦
      mem_ball_zero_iff.mpr (hA (z i) (Multiset.mem_toList.mp (List.getElem_mem i.isLt)))
    let ph : ℂ → Circle := fun a ↦
      if ha0 : a = 0 then 1
      else ⟨-(conj a / (‖a‖ : ℂ)),
        mem_sphere_zero_iff_norm.mpr (by
          have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha0
          rw [norm_neg, norm_div, norm_conj, Complex.norm_of_nonneg hp.le, div_self hp.ne'])⟩
    let P : Circle := ∏ i : Fin L.length, ph (z i)
    refine ⟨Fin L.length, u * P⁻¹, z, hz, Subtype.ext ?_⟩
    ext w
    simp only [coe_finiteBlaschkeHInfty_apply, blaschkeProduct_def, coe_blaschkeSeqHInfty_apply,
      blaschkeSeqMap_def, tprod_fintype, Circle.coe_mul]
    have hmap : (A.map fun a ↦ blaschkeFactor a w.val).prod =
        ∏ i : Fin L.length, blaschkeFactor (z i) w.val := by
      calc (A.map fun a ↦ blaschkeFactor a w.val).prod
          = (L.map fun a ↦ blaschkeFactor a w.val).prod := by
              rw [← Multiset.coe_toList A, Multiset.map_coe, Multiset.prod_coe]
        _ = ((List.ofFn fun i : Fin L.length ↦ L[i.val]).map
              fun a ↦ blaschkeFactor a w.val).prod := by
              rw [List.ofFn_getElem]
        _ = ∏ i : Fin L.length, blaschkeFactor (z i) w.val := by
              rw [List.map_ofFn, List.prod_ofFn]; rfl
    have hprod_eq : ∏ i : Fin L.length, normalizedBlaschkeFactor (z i) w.val =
        (P : ℂ) * ∏ i : Fin L.length, blaschkeFactor (z i) w.val := by
      have hcoe : (P : ℂ) = ∏ i : Fin L.length, (ph (z i) : ℂ) :=
        map_prod (Submonoid.subtype (Submonoid.unitSphere ℂ)) _ Finset.univ
      rw [hcoe, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases h0 : z i = 0
      · simp [normalizedBlaschkeFactor_def, ph, h0, blaschkeFactor_def]
      · simp only [normalizedBlaschkeFactor_def, ph, h0, ↓reduceIte, ↓reduceDIte,
          blaschkeFactor_def]; ring
    have hinv_mul : ((P⁻¹ : Circle) : ℂ) * (P : ℂ) = 1 := by
      rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
    rw [hmap, hprod_eq]
    calc (u : ℂ) * ∏ i : Fin L.length, blaschkeFactor (z i) w.val
        = (u : ℂ) * ((((P⁻¹ : Circle) : ℂ) * (P : ℂ)) *
            ∏ i : Fin L.length, blaschkeFactor (z i) w.val) := by rw [hinv_mul, one_mul]
      _ = (u : ℂ) * ((P⁻¹ : Circle) : ℂ) *
            ((P : ℂ) * ∏ i : Fin L.length, blaschkeFactor (z i) w.val) := by ring
  · exact ⟨ℕ, u, z, hz, rfl⟩

private lemma exists_diskAlgebra_finset_blaschke_and_tail {ι : Type} {f : DiskAlgebra}
    {u₀ : Circle} {z : ι → ℂ} (hz : IsBlaschkeSeq z) {g : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hfg : diskAlgebraToHInfty f = blaschkeSeqHInfty u₀ hz * g) (s : Finset ι) :
    ∃ B_s T_s : DiskAlgebra,
      (∀ ζ : closedBall (0 : ℂ) 1, B_s.val ζ = ∏ k ∈ s, normalizedBlaschkeFactor (z k) ζ.val) ∧
      B_s * T_s = f ∧
      (∀ ζ : closedBall (0 : ℂ) 1, ‖ζ.val‖ = 1 → T_s.val ζ = f.val ζ / B_s.val ζ) := by
  classical
  have hfac_cont : ∀ a ∈ ball (0 : ℂ) 1,
      ContinuousOn (normalizedBlaschkeFactor a) (closedBall 0 1) := fun a ha ↦ by
    by_cases ha0 : a = 0
    · exact continuousOn_id.congr fun w _ ↦ by simp [normalizedBlaschkeFactor_def, ha0]
    · exact (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).div
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun w hw ↦
          TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
            (mem_closedBall_zero_iff.mp hw) (mem_ball_zero_iff.mp ha)) :
        ContinuousOn (fun w : ℂ ↦
          (starRingEnd ℂ a / (‖a‖ : ℂ)) * ((a - w) / (1 - starRingEnd ℂ a * w)))
          (closedBall 0 1)).congr fun w _ ↦ by simp [normalizedBlaschkeFactor_def, ha0]
  have hfac_diff : ∀ a ∈ ball (0 : ℂ) 1,
      DifferentiableOn ℂ (normalizedBlaschkeFactor a) (ball 0 1) := fun a ha ↦ by
    by_cases ha0 : a = 0
    · exact differentiableOn_id.congr fun w _ ↦ by simp [normalizedBlaschkeFactor_def, ha0]
    · exact ((differentiableOn_const _).mul
        (((differentiableOn_const a).sub differentiableOn_id).div
        ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
        fun w hw ↦ TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hw ha) :
        DifferentiableOn ℂ (fun w : ℂ ↦
          (starRingEnd ℂ a / (‖a‖ : ℂ)) * ((a - w) / (1 - starRingEnd ℂ a * w)))
          (ball 0 1)).congr fun w _ ↦ by simp [normalizedBlaschkeFactor_def, ha0]
  have hB_cont : Continuous fun ζ : closedBall (0 : ℂ) 1 ↦
      ∏ k ∈ s, normalizedBlaschkeFactor (z k) ζ.val := by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a t ha ih =>
      simpa [Finset.prod_insert ha] using
        ((hfac_cont (z a) (hz.1 a)).comp_continuous continuous_subtypeVal fun ζ ↦
            ζ.property).fun_mul ih
  let B_s : DiskAlgebra :=
    ⟨⟨fun ζ : closedBall (0 : ℂ) 1 ↦ ∏ k ∈ s, normalizedBlaschkeFactor (z k) ζ.val, hB_cont⟩,
      (DifferentiableOn.fun_finsetProd fun k _ ↦ hfac_diff (z k) (hz.1 k)).congr fun w hw ↦
        diskZeroExtend_of_mem _ (ball_subset_closedBall hw)⟩
  have hB_one : ∀ ζ : closedBall (0 : ℂ) 1, ‖ζ.val‖ = 1 → ‖B_s.val ζ‖ = 1 := fun ζ hζ ↦ by
    change ‖∏ k ∈ s, normalizedBlaschkeFactor (z k) ζ.val‖ = 1
    rw [norm_prod]
    exact Finset.prod_eq_one fun k _ ↦
      norm_normalizedBlaschkeFactor_eq_one_of_norm_eq_one (mem_ball_zero_iff.mp (hz.1 k)) hζ
  let T_H : HInftyBanachAlg (ball (0 : ℂ) 1) := blaschkeSubProd u₀ hz ((s : Set ι)ᶜ) * g
  have hmul_ball : ∀ w : ball (0 : ℂ) 1,
      B_s.val ⟨w.val, ball_subset_closedBall w.property⟩ * T_H.val w =
        f.val ⟨w.val, ball_subset_closedBall w.property⟩ := fun w ↦ by
    have h1 := congrArg (fun x : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ x.val w) hfg
    rw [coe_diskAlgebraToHInfty_apply] at h1
    change f.val ⟨w.val, ball_subset_closedBall w.property⟩ =
        (blaschkeSeqHInfty u₀ hz).val w * g.val w at h1
    have h2 := congrArg (fun x : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ x.val w)
      (blaschkeSubProd_compl 1 hz (s : Set ι))
    change (blaschkeSeqHInfty 1 hz).val w =
      (blaschkeSubProd 1 hz (s : Set ι)).val w * (blaschkeSubProd 1 hz ((s : Set ι)ᶜ)).val w at h2
    have hBs_w : (blaschkeSubProd 1 hz (s : Set ι)).val w =
        ∏ k ∈ s, normalizedBlaschkeFactor (z k) w.val := by
      simp only [blaschkeSubProd_def, coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def,
        Circle.coe_one, one_mul, tprod_fintype]
      exact Finset.prod_coe_sort s (fun k ↦ normalizedBlaschkeFactor (z k) w.val)
    rw [hBs_w] at h2
    have hT_w : T_H.val w = (u₀ : ℂ) *
        (∏' k : ((s : Set ι)ᶜ : Set ι), normalizedBlaschkeFactor (z k.val) w.val) * g.val w := rfl
    change (∏ k ∈ s, normalizedBlaschkeFactor (z k) w.val) * T_H.val w = _
    rw [hT_w, h1]
    simp only [coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def, blaschkeSubProd_def,
      Circle.coe_one, one_mul] at h2 ⊢
    rw [h2]; ring
  let T_fun : closedBall (0 : ℂ) 1 → ℂ := fun ζ ↦
    if hζ : ζ.val ∈ ball (0 : ℂ) 1 then T_H.val ⟨ζ.val, hζ⟩ else f.val ζ / B_s.val ζ
  have hT_cont : Continuous T_fun := by
    rw [continuous_iff_continuousAt]
    intro ζ
    by_cases hζ : ζ.val ∈ ball (0 : ℂ) 1
    · have hev : T_fun =ᶠ[𝓝 ζ] fun w ↦ bcfZeroExtend T_H.val w.val := by
        filter_upwards [(isOpen_ball.preimage continuous_subtypeVal).mem_nhds hζ] with w hw
        have hw' : w.val ∈ ball (0 : ℂ) 1 := hw
        simp only [T_fun, hw', ↓reduceDIte, bcfZeroExtend_of_mem T_H.val hw']
      exact ((T_H.property.continuousOn.continuousAt (isOpen_ball.mem_nhds hζ)).comp
        continuous_subtypeVal.continuousAt).congr hev.symm
    · have hnorm1 : ‖ζ.val‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp ζ.property) (not_lt.mp
            (mt mem_ball_zero_iff.mpr hζ))
      have hB_ne : B_s.val ζ ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [hB_one ζ hnorm1]; exact one_ne_zero)
      have hev : T_fun =ᶠ[𝓝 ζ] fun w ↦ f.val w / B_s.val w := by
        filter_upwards [(isOpen_ne.preimage B_s.val.continuous).mem_nhds hB_ne] with w hw
        by_cases hw_b : w.val ∈ ball (0 : ℂ) 1
        · simp only [T_fun, hw_b, ↓reduceDIte]
          exact eq_div_of_mul_eq hw (by rw [mul_comm]; exact hmul_ball ⟨w.val, hw_b⟩)
        · simp only [T_fun, hw_b, ↓reduceDIte]
      exact (f.val.continuous.continuousAt.div B_s.val.continuous.continuousAt hB_ne).congr hev.symm
  let T_s : DiskAlgebra :=
    ⟨⟨T_fun, hT_cont⟩, T_H.property.congr fun w hw ↦ by
      rw [diskZeroExtend_of_mem _ (ball_subset_closedBall hw), bcfZeroExtend_of_mem T_H.val hw]
      change T_fun ⟨w, ball_subset_closedBall hw⟩ = T_H.val ⟨w, hw⟩
      simp only [T_fun, hw, ↓reduceDIte]⟩
  refine ⟨B_s, T_s, fun _ ↦ rfl, eq_of_eqOn_ball_diskAlgebra fun w ↦ ?_, fun ζ hζ ↦ ?_⟩
  · change B_s.val ⟨w.val, ball_subset_closedBall w.property⟩ *
        T_fun ⟨w.val, ball_subset_closedBall w.property⟩ =
            f.val ⟨w.val, ball_subset_closedBall w.property⟩
    simp only [T_fun, w.property, ↓reduceDIte]; exact hmul_ball w
  · have hnot : ζ.val ∉ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hζ]; exact lt_irrefl 1
    change T_fun ζ = f.val ζ / B_s.val ζ
    simp only [T_fun, hnot, ↓reduceDIte]

private lemma cauchySeq_diskAlgebra_blaschke_tail {ι : Type} {f : DiskAlgebra}
    {u₀ : Circle} {z : ι → ℂ} (hz : IsBlaschkeSeq z) {g : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hfg : diskAlgebraToHInfty f = blaschkeSeqHInfty u₀ hz * g)
    {s : ℕ → Finset ι} (hs_mem : ∀ n k, k ∈ s n ↔ ‖z k‖ ≤ 1 - 1 / ((n : ℝ) + 2))
    (hs_mono : Monotone s) {B_n T_n : ℕ → DiskAlgebra}
    (hB_eq : ∀ n (ζ : closedBall (0 : ℂ) 1),
      (B_n n).val ζ = ∏ k ∈ s n, normalizedBlaschkeFactor (z k) ζ.val)
    (hT_sph : ∀ n (ζ : closedBall (0 : ℂ) 1), ‖ζ.val‖ = 1 →
        (T_n n).val ζ = f.val ζ / (B_n n).val ζ) :
    CauchySeq T_n := by
  classical
  have hB_one : ∀ n (ζ : closedBall (0 : ℂ) 1), ‖ζ.val‖ = 1 → ‖(B_n n).val ζ‖ = 1 := fun n ζ hζ ↦ by
    rw [hB_eq n ζ, norm_prod]
    exact Finset.prod_eq_one fun k _ ↦
      norm_normalizedBlaschkeFactor_eq_one_of_norm_eq_one (mem_ball_zero_iff.mp (hz.1 k)) hζ
  rw [Metric.cauchySeq_iff]
  intro η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous
      (continuousOn_diskZeroExtend f.val)) (η / 4) (by positivity)
  have hpos_rhs : 0 < δ * η / (4 * (‖f‖ + 1)) := by positivity
  obtain ⟨s₀, hs₀_lim⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp hz.2.hasSum (δ * η / (4 * (‖f‖ + 1))) hpos_rhs)
  have hs₀ : ∀ t : Finset ι, Disjoint t s₀ → ∑ k ∈ t, (1 - ‖z k‖) < δ * η / (4 * (‖f‖ + 1)) := by
    intro t hdisj
    have hnn : ∀ k : ι, 0 ≤ 1 - ‖z k‖ := fun k ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hz.1 k)).le
    have h1 := hs₀_lim s₀ le_rfl
    have hsum_le : ∑ k ∈ s₀ ∪ t, (1 - ‖z k‖) ≤ ∑' k : ι, (1 - ‖z k‖) :=
      hz.2.sum_le_tsum (s₀ ∪ t) fun k _ ↦ hnn k
    rw [Finset.sum_union hdisj.symm] at hsum_le
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hz.2.sum_le_tsum s₀ fun k _ ↦ hnn k))] at h1
    linarith
  have hN₀_ex : ∃ N₀ : ℕ, s₀ ⊆ s N₀ := by
    by_cases hne : s₀.Nonempty
    · obtain ⟨k₀, _, hmax⟩ := s₀.exists_max_image (fun k ↦ ‖z k‖) hne
      have hk₀_lt : ‖z k₀‖ < 1 := mem_ball_zero_iff.mp (hz.1 k₀)
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / (1 - ‖z k₀‖))
      refine ⟨N₀, fun k hk ↦ (hs_mem N₀ k).mpr ?_⟩
      have h1 : 1 / ((N₀ : ℝ) + 2) < 1 - ‖z k₀‖ := by
        rw [div_lt_iff₀ (by positivity)]
        have h2 : 1 < (N₀ : ℝ) * (1 - ‖z k₀‖) := (div_lt_iff₀ (sub_pos.mpr hk₀_lt)).mp hN₀
        nlinarith [sub_pos.mpr hk₀_lt]
      linarith [hmax k hk]
    · exact ⟨0, by rw [Finset.not_nonempty_iff_eq_empty.mp hne]; exact Finset.empty_subset _⟩
  obtain ⟨N₀, hN₀⟩ := hN₀_ex
  refine ⟨N₀, fun m hm n hn ↦ ?_⟩
  wlog hmn : m ≤ n generalizing m n
  · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
  rw [dist_eq_norm]
  have hle : ‖T_n m - T_n n‖ ≤ η / 2 := by
    refine norm_le_of_forall_sphere_norm_le_diskAlgebra (by positivity) fun ζ hζ ↦ ?_
    change ‖(T_n m).val ζ - (T_n n).val ζ‖ ≤ η / 2
    rw [hT_sph m ζ hζ, hT_sph n ζ hζ]
    let P : ℂ := ∏ k ∈ s n \ s m, normalizedBlaschkeFactor (z k) ζ.val
    have hP_norm : ‖P‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun k _ ↦
        norm_normalizedBlaschkeFactor_eq_one_of_norm_eq_one (mem_ball_zero_iff.mp (hz.1 k)) hζ
    have hP_ne : P ≠ 0 := norm_ne_zero_iff.mp (by rw [hP_norm]; exact one_ne_zero)
    have hBn_split : (B_n n).val ζ = (B_n m).val ζ * P := by
      rw [hB_eq n ζ, hB_eq m ζ, ← Finset.prod_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (hs_mono hmn)]
    have hBm_ne : (B_n m).val ζ ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hB_one m ζ hζ]; exact one_ne_zero)
    have hBn_ne : (B_n n).val ζ ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hB_one n ζ hζ]; exact one_ne_zero)
    have hdiff_eq : f.val ζ / (B_n m).val ζ - f.val ζ / (B_n n).val ζ =
        f.val ζ * (P - 1) / (B_n n).val ζ := by
      rw [hBn_split]; field_simp [hBm_ne, hBn_ne, hP_ne]
    rw [hdiff_eq, norm_div, norm_mul, hB_one n ζ hζ, div_one]
    by_cases hf_small : ‖f.val ζ‖ < η / 4
    · have hP_le : ‖P - 1‖ ≤ 2 :=
        (norm_sub_le P 1).trans (by rw [hP_norm, norm_one]; norm_num)
      nlinarith [norm_nonneg (f.val ζ)]
    · push Not at hf_small
      have hdist_ge : ∀ k ∈ s n \ s m, δ ≤ ‖ζ.val - z k‖ := fun k _ ↦ by
        by_contra hlt; push Not at hlt
        have hfk0 : diskZeroExtend f.val (z k) = 0 := by
          have h1 := congrArg (fun x : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ x.val ⟨z k, hz.1 k⟩) hfg
          rw [coe_diskAlgebraToHInfty_apply] at h1
          change f.val ⟨z k, _⟩ =
              (blaschkeSeqHInfty u₀ hz).val ⟨z k, hz.1 k⟩ * g.val ⟨z k, hz.1 k⟩ at h1
          rw [(coe_blaschkeSeqHInfty_eq_zero_iff u₀ hz ⟨z k, hz.1 k⟩).mpr ⟨k, rfl⟩, zero_mul] at h1
          rwa [diskZeroExtend_of_mem f.val (ball_subset_closedBall (hz.1 k))]
        have hbd := hδ ζ.val ζ.property (z k) (ball_subset_closedBall (hz.1 k))
            (by rwa [dist_eq_norm])
        rw [dist_eq_norm, diskZeroExtend_coe, hfk0, sub_zero] at hbd; linarith
      have hterm_bd : ∀ k ∈ s n \ s m,
          ‖normalizedBlaschkeFactor (z k) ζ.val - 1‖ ≤ (2 / δ) * (1 - ‖z k‖) := fun k hk ↦ by
        have hk0 : z k ≠ 0 := fun h0 ↦ (Finset.mem_sdiff.mp hk).2 ((hs_mem m k).mpr (by
          rw [h0, norm_zero]
          have : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith))
        have hden_eq : ‖1 - conj (z k) * ζ.val‖ = ‖ζ.val - z k‖ := by
          have hid : 1 - conj (z k) * ζ.val = conj (ζ.val - z k) * ζ.val := by
            rw [map_sub, sub_mul, Complex.conj_mul', hζ]; push_cast; ring
          rw [hid, norm_mul, norm_conj, hζ, mul_one]
        have hden_pos : 0 < ‖1 - conj (z k) * ζ.val‖ := hden_eq ▸ hδ_pos.trans_le (hdist_ge k hk)
        have hnum_le : ‖1 + (conj (z k) / (‖z k‖ : ℂ)) * ζ.val‖ ≤ 2 := by
          have hp : 0 < ‖z k‖ := norm_pos_iff.mpr hk0
          have hu1 : ‖conj (z k) / (‖z k‖ : ℂ)‖ = 1 := by
            rw [norm_div, norm_conj, Complex.norm_of_nonneg hp.le, div_self hp.ne']
          exact (norm_add_le 1 _).trans (by rw [norm_one, norm_mul, hu1, hζ, one_mul]; norm_num)
        have hnn : 0 ≤ 1 - ‖z k‖ := sub_nonneg.mpr (mem_ball_zero_iff.mp (hz.1 k)).le
        rw [norm_sub_rev, one_sub_normalizedBlaschkeFactor hk0 (norm_ne_zero_iff.mp hden_pos.ne'),
          norm_div, norm_mul, Complex.norm_of_nonneg hnn, div_le_iff₀ hden_pos]
        calc (1 - ‖z k‖) * ‖1 + conj (z k) / ↑‖z k‖ * ζ.val‖
            ≤ (1 - ‖z k‖) * 2 := mul_le_mul_of_nonneg_left hnum_le hnn
          _ = ((2 / δ) * (1 - ‖z k‖)) * δ := by field_simp [hδ_pos.ne']
          _ ≤ ((2 / δ) * (1 - ‖z k‖)) * ‖1 - conj (z k) * ζ.val‖ :=
              mul_le_mul_of_nonneg_left (hden_eq ▸ hdist_ge k hk) (by positivity)
      have hdisj : Disjoint (s n \ s m) s₀ := Finset.disjoint_left.mpr fun k hk hks₀ ↦
        (Finset.mem_sdiff.mp hk).2 (hs_mono hm (hN₀ hks₀))
      have hprod_bd : ‖P - 1‖ ≤ (2 / δ) * ∑ k ∈ s n \ s m, (1 - ‖z k‖) :=
        (norm_finset_prod_sub_one_le _ _ fun k _ ↦
          (norm_normalizedBlaschkeFactor_eq_one_of_norm_eq_one
            (mem_ball_zero_iff.mp (hz.1 k)) hζ).le).trans
          ((Finset.sum_le_sum hterm_bd).trans_eq (Finset.mul_sum _ _ _).symm)
      have hsum_nn : 0 ≤ (2 / δ) * ∑ k ∈ s n \ s m, (1 - ‖z k‖) :=
        mul_nonneg (div_nonneg (by norm_num) hδ_pos.le)
          (Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hz.1 k)).le)
      calc ‖f.val ζ‖ * ‖P - 1‖
          ≤ ‖f‖ * ((2 / δ) * ∑ k ∈ s n \ s m, (1 - ‖z k‖)) :=
            mul_le_mul (norm_diskAlgebra_apply_le f ζ) hprod_bd (norm_nonneg _) (norm_nonneg f)
        _ ≤ (‖f‖ + 1) * ((2 / δ) * (δ * η / (4 * (‖f‖ + 1)))) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (hs₀ _ hdisj).le (by positivity))
              hsum_nn (by positivity)
        _ = η / 2 := by
            have hf1 : (0 : ℝ) < ‖f‖ + 1 := by positivity
            field_simp [hδ_pos.ne', hf1.ne']; ring
  exact hle.trans_lt (half_lt_self hη)

/-- **Riesz--Blaschke factorization and uniform tail convergence in $A(\mathbb{D})$**: every
nonzero $f \in A(\mathbb{D})$ admits a Blaschke sequence $z : \iota \to B(0, 1)$, a zero-free
$F \in A(\mathbb{D})$ with $\|f(w)\| \le \|F(w)\|$ on $\overline{B(0, 1)}$, and finite Blaschke
sub-products $B_n$ over $s_n = \{k : \|z_k\| \le 1 - 1/(n+2)\}$ with $T_n \in A(\mathbb{D})$
satisfying $B_n T_n = f$ and $T_n \to F$ uniformly on $\overline{B(0, 1)}$. -/
theorem exists_diskAlgebra_blaschke_factorization {f : DiskAlgebra} (hf : f ≠ 0) :
    ∃ (ι : Type) (u₀ : Circle) (z : ι → ℂ) (hz : IsBlaschkeSeq z)
      (F : DiskAlgebra) (s : ℕ → Finset ι) (B_n T_n : ℕ → DiskAlgebra),
      (∀ n k, k ∈ s n ↔ ‖z k‖ ≤ 1 - 1 / ((n : ℝ) + 2)) ∧
      (∀ w : ball (0 : ℂ) 1, F.val ⟨w.val, ball_subset_closedBall w.property⟩ ≠ 0) ∧
      (∀ ζ : closedBall (0 : ℂ) 1, ‖f.val ζ‖ ≤ ‖F.val ζ‖) ∧
      (∀ n (ζ : closedBall (0 : ℂ) 1),
        (B_n n).val ζ = ∏ k ∈ s n, normalizedBlaschkeFactor (z k) ζ.val) ∧
      (∀ n, B_n n * T_n n = f) ∧
      diskAlgebraToHInfty f = blaschkeSeqHInfty u₀ hz * diskAlgebraToHInfty F ∧
      Tendsto T_n atTop (𝓝 F) := by
  classical
  have hf_H : diskAlgebraToHInfty f ≠ 0 := fun h0 ↦
    hf (diskAlgebraToHInfty_injective (by simpa using h0))
  obtain ⟨B, g, hB_el, hfg, hg_ne, _, _⟩ := exists_blaschke_mul_nonvanishing hf_H
  obtain ⟨ι, u₀, z, hz, rfl⟩ := exists_blaschkeSeq_of_isBlaschkeElement hB_el
  let rad : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hrad_lt : ∀ n : ℕ, rad n < 1 := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    dsimp only [rad]; linarith
  have hfin_le : ∀ ρ : ℝ, ρ < 1 → ({k : ι | ‖z k‖ ≤ ρ}).Finite := fun ρ hρ ↦ by
    have hev := hz.2.tendsto_cofinite_zero.eventually (gt_mem_nhds (sub_pos.mpr hρ))
    rw [Filter.eventually_cofinite] at hev
    exact hev.subset fun k hk ↦ by simp only [Set.mem_ofPred_eq, not_lt] at hk ⊢; linarith
  let s : ℕ → Finset ι := fun n ↦ (hfin_le (rad n) (hrad_lt n)).toFinset
  have hs_mem : ∀ n k, k ∈ s n ↔ ‖z k‖ ≤ rad n := fun n k ↦
    (hfin_le (rad n) (hrad_lt n)).mem_toFinset
  have hs_mono : Monotone s := fun n m hnm k hk ↦ (hs_mem m k).mpr (((hs_mem n k).mp hk).trans (by
    have hle : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 2)
    dsimp only [rad]; linarith))
  choose B_n T_n hB_eq hBT_eq hT_sph using fun n ↦
    exists_diskAlgebra_finset_blaschke_and_tail hz hfg (s n)
  obtain ⟨F, hF_lim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_diskAlgebra_blaschke_tail hz hfg hs_mem hs_mono hB_eq hT_sph)
  have hpt_lim : ∀ ζ : closedBall (0 : ℂ) 1, Tendsto (fun n ↦ (T_n n).val ζ) atTop (𝓝 (F.val ζ)) :=
    fun ζ ↦
      (((ContinuousMap.evalCLM ℂ ζ).continuous.comp continuous_subtypeVal).continuousAt.tendsto
        |>.comp hF_lim)
  have hF_norm_ge : ∀ ζ : closedBall (0 : ℂ) 1, ‖f.val ζ‖ ≤ ‖F.val ζ‖ := fun ζ ↦ by
    refine ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hpt_lim ζ))
      (Eventually.of_forall fun n ↦ ?_)
    change ‖f.val ζ‖ ≤ ‖(T_n n).val ζ‖
    have hmul := congrArg (fun q : DiskAlgebra ↦ ‖q.val ζ‖) (hBT_eq n).symm
    change ‖f.val ζ‖ = ‖(B_n n).val ζ * (T_n n).val ζ‖ at hmul
    rw [hmul, norm_mul]
    have hB_le1 : ‖(B_n n).val ζ‖ ≤ 1 :=
      (norm_diskAlgebra_apply_le (B_n n) ζ).trans
        (norm_le_of_forall_sphere_norm_le_diskAlgebra zero_le_one fun w hw ↦ by
          rw [hB_eq n w, norm_prod]
          exact (Finset.prod_eq_one fun k _ ↦
            norm_normalizedBlaschkeFactor_eq_one_of_norm_eq_one
              (mem_ball_zero_iff.mp (hz.1 k)) hw).le)
    nlinarith [norm_nonneg ((T_n n).val ζ)]
  have hs_top : Tendsto s atTop atTop := by
    rw [Filter.tendsto_atTop]; intro t; rw [Filter.eventually_atTop]
    by_cases hne : t.Nonempty
    · obtain ⟨k₀, _, hmax⟩ := t.exists_max_image (fun k ↦ ‖z k‖) hne
      have hk₀_lt : ‖z k₀‖ < 1 := mem_ball_zero_iff.mp (hz.1 k₀)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - ‖z k₀‖))
      refine ⟨N, fun n hn k hk ↦ (hs_mem n k).mpr ?_⟩
      have h1 : 1 / ((n : ℝ) + 2) < 1 - ‖z k₀‖ := by
        rw [div_lt_iff₀ (by positivity)]
        have h2 : 1 < (N : ℝ) * (1 - ‖z k₀‖) := (div_lt_iff₀ (sub_pos.mpr hk₀_lt)).mp hN
        have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [sub_pos.mpr hk₀_lt]
      dsimp only [rad]; linarith [hmax k hk]
    · refine ⟨0, fun _ _ ↦ ?_⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]; exact Finset.empty_subset _
  have hF_eq_ug : ∀ w : ball (0 : ℂ) 1,
      F.val ⟨w.val, ball_subset_closedBall w.property⟩ = (u₀ : ℂ) * g.val w := by
    have h_on_nz : ∀ w : ball (0 : ℂ) 1, (blaschkeSeqHInfty u₀ hz).val w ≠ 0 →
        F.val ⟨w.val, ball_subset_closedBall w.property⟩ = (u₀ : ℂ) * g.val w := fun w hB_ne ↦ by
      have hB_lim : Tendsto (fun n ↦ (B_n n).val ⟨w.val, ball_subset_closedBall w.property⟩) atTop
          (𝓝 (∏' k : ι, normalizedBlaschkeFactor (z k) w.val)) :=
        ((multipliable_normalizedBlaschkeFactor hz w.property).hasProd.comp hs_top).congr fun n ↦
          (hB_eq n ⟨w.val, ball_subset_closedBall w.property⟩).symm
      have heq_f := tendsto_nhds_unique
        (hB_lim.mul (hpt_lim ⟨w.val, ball_subset_closedBall w.property⟩))
        (tendsto_const_nhds.congr fun n ↦ congrArg (fun q : DiskAlgebra ↦
          q.val ⟨w.val, ball_subset_closedBall w.property⟩) (hBT_eq n).symm)
      have hf_ug : f.val ⟨w.val, ball_subset_closedBall w.property⟩ =
          (∏' k : ι, normalizedBlaschkeFactor (z k) w.val) * ((u₀ : ℂ) * g.val w) := by
        have h1 := congrArg (fun x : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ x.val w) hfg
        rw [coe_diskAlgebraToHInfty_apply] at h1
        change f.val ⟨w.val, _⟩ =
            (u₀ : ℂ) * (∏' k, normalizedBlaschkeFactor (z k) w.val) * g.val w at h1
        rw [h1]; ring
      have htp_ne : (∏' k : ι, normalizedBlaschkeFactor (z k) w.val) ≠ 0 := fun h0 ↦
        hB_ne (by simp [coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def, h0])
      exact mul_left_cancel₀ htp_ne (heq_f.trans hf_ug)
    intro w
    by_cases hB_ne : (blaschkeSeqHInfty u₀ hz).val w ≠ 0
    · exact h_on_nz w hB_ne
    · have hB_an := DifferentiableOn.analyticOnNhd (blaschkeSeqHInfty u₀ hz).property isOpen_ball
      have hB_ev_ne : ∀ᶠ ξ in 𝓝[≠] w.val, bcfZeroExtend (blaschkeSeqHInfty u₀ hz).val ξ ≠ 0 := by
        rcases (hB_an w.val w.property).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
        · exfalso
          have hall0 := hB_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            (convex_ball (0 : ℂ) 1).isPreconnected w.property h0
          apply hf_H; rw [hfg]; apply Subtype.ext; ext ξ
          change (blaschkeSeqHInfty u₀ hz).val ξ * g.val ξ = 0
          have hξ := hall0 ξ.property
          rw [bcfZeroExtend_of_mem _ ξ.property, Pi.zero_apply] at hξ
          rw [hξ, zero_mul]
        · exact hne
      have h1 : Tendsto (fun ξ ↦ diskZeroExtend F.val ξ) (𝓝[≠] w.val)
          (𝓝 (F.val ⟨w.val, ball_subset_closedBall w.property⟩)) := by
        simpa only [diskZeroExtend_of_mem F.val (ball_subset_closedBall w.property)] using
          ((F.property.continuousOn.continuousAt
              (isOpen_ball.mem_nhds w.property)).tendsto.mono_left
            nhdsWithin_le_nhds)
      have h2 : Tendsto (fun ξ ↦ (u₀ : ℂ) * bcfZeroExtend g.val ξ) (𝓝[≠] w.val)
          (𝓝 ((u₀ : ℂ) * g.val w)) := by
        simpa only [bcfZeroExtend_of_mem g.val w.property] using
          (((continuousAt_const (y := (u₀ : ℂ))).fun_mul (g.property.continuousOn.continuousAt
            (isOpen_ball.mem_nhds w.property))).tendsto.mono_left nhdsWithin_le_nhds)
      have hev_eq : (fun ξ ↦ diskZeroExtend F.val ξ) =ᶠ[𝓝[≠] w.val]
          (fun ξ ↦ (u₀ : ℂ) * bcfZeroExtend g.val ξ) := by
        filter_upwards [nhdsWithin_le_nhds
            (isOpen_ball.mem_nhds w.property), hB_ev_ne] with ξ hξ hBξ
        rw [diskZeroExtend_of_mem F.val (ball_subset_closedBall hξ), bcfZeroExtend_of_mem g.val hξ]
        rw [bcfZeroExtend_of_mem _ hξ] at hBξ
        exact h_on_nz ⟨ξ, hξ⟩ hBξ
      exact tendsto_nhds_unique h1 (h2.congr' hev_eq.symm)
  have hF_fac : diskAlgebraToHInfty f = blaschkeSeqHInfty 1 hz * diskAlgebraToHInfty F := by
    apply Subtype.ext; ext w
    have h1 := congrArg (fun x : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ x.val w) hfg
    rw [coe_diskAlgebraToHInfty_apply] at h1 ⊢
    change f.val ⟨w.val, _⟩ =
        (u₀ : ℂ) * (∏' k, normalizedBlaschkeFactor (z k) w.val) * g.val w at h1
    change f.val ⟨w.val, _⟩ = (1 : ℂ) * (∏' k, normalizedBlaschkeFactor (z k) w.val) *
      (diskAlgebraToHInfty F).val w
    rw [coe_diskAlgebraToHInfty_apply, hF_eq_ug w, h1]; ring
  exact ⟨ι, 1, z, hz, F, s, B_n, T_n, hs_mem,
    fun w ↦ by rw [hF_eq_ug w]; exact mul_ne_zero (Circle.coe_ne_zero u₀) (hg_ne w),
    hF_norm_ge, hB_eq, hBT_eq, hF_fac, hF_lim⟩

end RieszBlaschkeFactorization

end Complex
