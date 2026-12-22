/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskAlgebra
public import PaperLib.Analysis.Complex.RadialPoisson.HalfPlane
public import PaperLib.Analysis.SeveralComplexVariables.HolomorphicAlgebra
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Boundary-Continuous and Vanishing Upper Half-Plane Analytic Algebras

This module develops the boundary-continuous and vanishing-at-infinity subalgebras of
$H^\infty_{\mathrm{r}}(\mathbb{C}_+)$ (`Complex.HalfPlaneRadialAlg`) and their isometric closed
embeddings and Cayley equivalence:

1. **Boundary-continuous algebra $\mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+)$**
   (`Complex.HalfPlaneContBoundaryAlg := Complex.DomainAlg UpperHalfPlane.upperHalfPlaneSet`):
   complete Banach algebra (`Complex.instCompleteSpaceHalfPlaneContBoundaryAlg`) embedding
   isometrically with closed range into `Complex.HalfPlaneRadialAlg`
   (`Complex.HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg`) and into $C_b(\mathbb{R}, \mathbb{C})$
   (`Complex.HalfPlaneContBoundaryAlg.toRealBCF`,
   `Complex.isClosed_range_restrict_halfPlaneContBoundaryAlg`).
2. **Vanishing-at-infinity algebra $\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)$**
   (`Complex.HalfPlaneVanishingAlg`): closed subalgebra of functions admitting a finite limit at
   $\infty$ on `Complex.closedUpperHalfPlane`, equivalent to admitting a limit along
   `cobounded ℝ` (`Complex.mem_halfPlaneVanishingAlg_iff_tendsto_ofReal`), isometrically
   isomorphic via the Cayley transform to `Complex.DiskAlgebra`
   (`Complex.halfPlaneVanishingEquivDiskAlgebra`), and embedding isometrically with closed range
   into $C_b(\mathbb{R}, \mathbb{C})$ and $C(\widehat{\mathbb{R}}, \mathbb{C})$
   (`Complex.HalfPlaneVanishingAlg.toOnePointContinuousMap`).
3. **Strict-inclusion witnesses**: `Complex.invAddIContBoundary` in
   $\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)$, `Complex.expIMulContBoundary` in
   $\mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+) \setminus \mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)$,
   `Complex.expNegIDivRadial` in
   $H^\infty_{\mathrm{r}}(\mathbb{C}_+) \setminus \mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+)$,
   and `Complex.conjInvAddI_notMem_halfPlaneRadialAlg` in
   $C_b(\overline{\mathbb{C}_+}, \mathbb{C}) \setminus H^\infty_{\mathrm{r}}(\mathbb{C}_+)$.

## Main declarations

* `Complex.HalfPlaneContBoundaryAlg`, `Complex.instCompleteSpaceHalfPlaneContBoundaryAlg`,
  `Complex.HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg`,
  `Complex.isometry_halfPlaneContBoundaryAlg_toHalfPlaneRadialAlg`,
  `Complex.HalfPlaneContBoundaryAlg.toRealBCF`,
  `Complex.isometry_halfPlaneContBoundaryAlg_toRealBCF`,
  `Complex.isClosed_range_restrict_halfPlaneContBoundaryAlg`.
* `Complex.HalfPlaneVanishingAlg`, `Complex.HalfPlaneVanishingAlg.limitAtInfty`,
  `Complex.halfPlaneVanishingEquivDiskAlgebra`, `Complex.norm_halfPlaneVanishingEquivDiskAlgebra`,
  `Complex.isometry_halfPlaneVanishingEquivDiskAlgebra`, `Complex.isClosed_halfPlaneVanishingAlg`,
  `Complex.instCompleteSpaceHalfPlaneVanishingAlg`,
  `Complex.mem_halfPlaneVanishingAlg_iff_tendsto_ofReal`,
  `Complex.isClosed_range_restrict_halfPlaneVanishingAlg`,
  `Complex.HalfPlaneVanishingAlg.toOnePointContinuousMap`,
  `Complex.isometry_halfPlaneVanishingAlg_toOnePointContinuousMap`,
  `Complex.isClosed_range_halfPlaneVanishingAlg_toOnePointContinuousMap`.
* `Complex.invAddIContBoundary`, `Complex.invAddI_mem_halfPlaneVanishingAlg`,
  `Complex.expIMulContBoundary`, `Complex.expIMul_notMem_halfPlaneVanishingAlg`,
  `Complex.expNegIDivRadial`, `Complex.expNegIDiv_notMem_range_toHalfPlaneRadialAlg`,
  `Complex.conjInvAddI_notMem_halfPlaneRadialAlg`.

## References

* Aleksei Aleksandrov, Vladimir Peller, *Analytic Schur multipliers*, arXiv:2506.15173 (2025)
  (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Bornology BoundedContinuousFunction Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Complex

open PaperLib.Analysis.Complex

/-! ### Boundary-Continuous Algebra $\mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+)$ -/

section BoundaryContinuousAlg

/-- The Banach algebra $\mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+) = A(\mathbb{C}_+)
\subseteq C_b(\overline{\mathbb{C}_+}, \mathbb{C})$ of bounded continuous functions on
`Complex.closedUpperHalfPlane` holomorphic on `UpperHalfPlane.upperHalfPlaneSet`. -/
abbrev HalfPlaneContBoundaryAlg : Type :=
  DomainAlg UpperHalfPlane.upperHalfPlaneSet

/-- Complete Banach-algebra instance on $\mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+)$. -/
instance instCompleteSpaceHalfPlaneContBoundaryAlg : CompleteSpace HalfPlaneContBoundaryAlg :=
  completeSpace_domainAlg UpperHalfPlane.isOpen_upperHalfPlaneSet

/-- Pointwise evaluation bound `‖f.1 z‖ ≤ ‖f‖` for `f : HalfPlaneContBoundaryAlg`. -/
lemma norm_halfPlaneContBoundaryAlg_apply_le (f : HalfPlaneContBoundaryAlg)
    (z : closedUpperHalfPlane) : ‖f.val z‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_coe_le_norm f.val z

private lemma tendsto_shiftClosedUHP_nhdsGT (z : closedUpperHalfPlane) :
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then shiftClosedUHP z ht.le else z)
      (𝓝[>] (0 : ℝ)) (𝓝 z) := by
  rw [tendsto_subtype_rng]
  have hlim : Tendsto (fun t : ℝ ↦ z.val + (t : ℂ) * I) (𝓝[>] (0 : ℝ)) (𝓝 z.val) := by
    simpa using tendsto_const_nhds.add
      (((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds).mul_const I)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp [ht]

/-- Canonical isometric $\mathbb{C}$-algebra embedding
$\mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+) \hookrightarrow$
$H^\infty_{\mathrm{r}}(\mathbb{C}_+)$. -/
noncomputable def HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg :
    HalfPlaneContBoundaryAlg →ₐ[ℂ] HalfPlaneRadialAlg where
  toFun f := HalfPlaneRadialAlg.of (f := fun z : closedUpperHalfPlane ↦ f.val z) ⟨
    memℓp_infty ⟨‖f‖, by rintro _ ⟨z, rfl⟩; exact norm_halfPlaneContBoundaryAlg_apply_le f z⟩,
    f.property.congr fun z hz ↦ by
      have hzc := upperHalfPlaneSet_subset_closedUpperHalfPlane hz
      rw [uhpZeroExtend_of_mem _ hzc, bcfZeroExtendOn_of_mem _ f.val hzc],
    fun x ↦ by
      have hc : Tendsto
          (fun t : ℝ ↦ f.val (if ht : 0 < t then shiftClosedUHP (ofRealClosedUHP x) ht.le
            else ofRealClosedUHP x))
          (𝓝[>] (0 : ℝ)) (𝓝 (f.val (ofRealClosedUHP x))) :=
        (f.val.continuous.tendsto (ofRealClosedUHP x)).comp
          (tendsto_shiftClosedUHP_nhdsGT (ofRealClosedUHP x))
      refine hc.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [ht]⟩
  map_one' := by apply Subtype.ext; apply lp.ext; funext z; rfl
  map_mul' _ _ := by apply Subtype.ext; apply lp.ext; funext z; rfl
  map_zero' := by apply Subtype.ext; apply lp.ext; funext z; rfl
  map_add' _ _ := by apply Subtype.ext; apply lp.ext; funext z; rfl
  commutes' c := by
    apply Subtype.ext; apply lp.ext; funext z
    change (c : ℂ) = ((algebraMap ℂ (closure UpperHalfPlane.upperHalfPlaneSet →ᵇ ℂ) c) z)
    simp

@[simp, grind =]
lemma HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg_apply (f : HalfPlaneContBoundaryAlg)
    (z : closedUpperHalfPlane) :
    (HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg f).val z = f.val z := by rfl

/-- `Complex.HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg` preserves the supremum norm. -/
theorem norm_halfPlaneContBoundaryAlg_toHalfPlaneRadialAlg (f : HalfPlaneContBoundaryAlg) :
    ‖HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg f‖ = ‖f‖ :=
  le_antisymm (lp.norm_le_of_forall_le (norm_nonneg f) fun z ↦
      norm_halfPlaneContBoundaryAlg_apply_le f z)
    ((BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun z ↦
      norm_halfPlaneRadialAlg_apply_le (HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg f) z)

/-- The embedding $\mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+) \hookrightarrow
H^\infty_{\mathrm{r}}(\mathbb{C}_+)$ is an isometry. -/
theorem isometry_halfPlaneContBoundaryAlg_toHalfPlaneRadialAlg :
    Isometry HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg :=
  AddMonoidHomClass.isometry_of_norm
    HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg.toAddMonoidHom
    norm_halfPlaneContBoundaryAlg_toHalfPlaneRadialAlg

/-- The image of $\mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+)$ in
$H^\infty_{\mathrm{r}}(\mathbb{C}_+)$ is norm-closed. -/
theorem isClosed_range_halfPlaneContBoundaryAlg_toHalfPlaneRadialAlg :
    IsClosed (Set.range HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg) :=
  isometry_halfPlaneContBoundaryAlg_toHalfPlaneRadialAlg.isClosedEmbedding.isClosed_range

/-- Canonical real-line boundary restriction
$\mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+) \hookrightarrow C_b(\mathbb{R}, \mathbb{C})$. -/
noncomputable def HalfPlaneContBoundaryAlg.toRealBCF :
    HalfPlaneContBoundaryAlg →ₐ[ℂ] (ℝ →ᵇ ℂ) where
  toFun f := f.val.compContinuous ⟨ofRealClosedUHP, continuous_ofRealClosedUHP⟩
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl
  map_zero' := by ext x; rfl
  map_add' _ _ := by ext x; rfl
  commutes' c := by
    ext x
    change (algebraMap ℂ (closure UpperHalfPlane.upperHalfPlaneSet →ᵇ ℂ) c)
        (ofRealClosedUHP x) =
      (algebraMap ℂ (ℝ →ᵇ ℂ) c) x
    simp

@[simp, grind =]
lemma HalfPlaneContBoundaryAlg.toRealBCF_apply (f : HalfPlaneContBoundaryAlg) (x : ℝ) :
    HalfPlaneContBoundaryAlg.toRealBCF f x = f.val (ofRealClosedUHP x) := by rfl

/-- Boundary restriction `Complex.HalfPlaneContBoundaryAlg.toRealBCF` preserves the supremum
norm. -/
theorem norm_halfPlaneContBoundaryAlg_toRealBCF (f : HalfPlaneContBoundaryAlg) :
    ‖HalfPlaneContBoundaryAlg.toRealBCF f‖ = ‖f‖ := by
  refine le_antisymm (norm_compContinuous_le f.val _) ?_
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun z ↦ ?_
  exact norm_le_of_forall_ofReal_norm_le_halfPlaneRadial
    (HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg f).property
    (fun x ↦ BoundedContinuousFunction.norm_coe_le_norm (HalfPlaneContBoundaryAlg.toRealBCF f) x)
    z

/-- The boundary restriction $\mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+) \hookrightarrow
C_b(\mathbb{R}, \mathbb{C})$ is an isometry. -/
theorem isometry_halfPlaneContBoundaryAlg_toRealBCF :
    Isometry HalfPlaneContBoundaryAlg.toRealBCF :=
  AddMonoidHomClass.isometry_of_norm HalfPlaneContBoundaryAlg.toRealBCF.toAddMonoidHom
    norm_halfPlaneContBoundaryAlg_toRealBCF

/-- The real-line trace of $\mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+)$ is a norm-closed
subalgebra of $C_b(\mathbb{R}, \mathbb{C})$. -/
theorem isClosed_range_restrict_halfPlaneContBoundaryAlg :
    IsClosed
      {g : ℝ →ᵇ ℂ | ∃ f : HalfPlaneContBoundaryAlg, ∀ x : ℝ, f.val (ofRealClosedUHP x) = g x} := by
  have heq :
      {g : ℝ →ᵇ ℂ | ∃ f : HalfPlaneContBoundaryAlg, ∀ x : ℝ, f.val (ofRealClosedUHP x) = g x} =
        Set.range HalfPlaneContBoundaryAlg.toRealBCF := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_range, BoundedContinuousFunction.ext_iff,
      HalfPlaneContBoundaryAlg.toRealBCF_apply]
  rw [heq]
  exact isometry_halfPlaneContBoundaryAlg_toRealBCF.isClosedEmbedding.isClosed_range

end BoundaryContinuousAlg

/-! ### Vanishing-at-Infinity Algebra $\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)$ and
Cayley Isomorphism onto $A(\mathbb{D})$ -/

section HalfPlaneVanishingAlg

private lemma tendsto_ofRealClosedUHP_comap_cobounded :
    Tendsto ofRealClosedUHP (cobounded ℝ) (comap Subtype.val (cobounded ℂ)) := by
  rw [tendsto_comap_iff, ← tendsto_norm_atTop_iff_cobounded]
  simpa only [Function.comp_def, coe_ofRealClosedUHP, Complex.norm_real] using
    (tendsto_norm_cobounded_atTop : Tendsto norm (cobounded ℝ) atTop)

private lemma neBot_comap_closedUpperHalfPlane_cobounded :
    NeBot (comap (Subtype.val : closedUpperHalfPlane → ℂ) (cobounded ℂ)) :=
  tendsto_ofRealClosedUHP_comap_cobounded.neBot

/-- The algebra $\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)$ of functions in
$\mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+)$ admitting a finite limit at $\infty$ on
`Complex.closedUpperHalfPlane`. -/
noncomputable def HalfPlaneVanishingAlg : Subalgebra ℂ HalfPlaneContBoundaryAlg where
  carrier := {f : HalfPlaneContBoundaryAlg |
    ∃ L : ℂ, Tendsto (fun z : closedUpperHalfPlane ↦ f.val z)
      (comap Subtype.val (cobounded ℂ)) (𝓝 L)}
  mul_mem' {f g} := by
    rintro ⟨Lf, hf⟩ ⟨Lg, hg⟩
    exact ⟨Lf * Lg, hf.mul hg⟩
  one_mem' := ⟨1, tendsto_const_nhds⟩
  add_mem' {f g} := by
    rintro ⟨Lf, hf⟩ ⟨Lg, hg⟩
    exact ⟨Lf + Lg, hf.add hg⟩
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  algebraMap_mem' c := ⟨c, by
    refine tendsto_const_nhds.congr fun z ↦ ?_
    change c = (algebraMap ℂ (closure UpperHalfPlane.upperHalfPlaneSet →ᵇ ℂ) c) z
    simp⟩

/-- Explicit carrier formula for `Complex.HalfPlaneVanishingAlg`. -/
lemma halfPlaneVanishingAlg_def :
    (HalfPlaneVanishingAlg : Set HalfPlaneContBoundaryAlg) =
      {f : HalfPlaneContBoundaryAlg |
        ∃ L : ℂ, Tendsto (fun z : closedUpperHalfPlane ↦ f.val z)
          (comap Subtype.val (cobounded ℂ)) (𝓝 L)} := by rfl

@[simp, grind =]
lemma mem_halfPlaneVanishingAlg_iff {f : HalfPlaneContBoundaryAlg} :
    f ∈ HalfPlaneVanishingAlg ↔
      ∃ L : ℂ, Tendsto (fun z : closedUpperHalfPlane ↦ f.val z)
        (comap Subtype.val (cobounded ℂ)) (𝓝 L) := by rfl

/-- The canonical limit at $\infty$ of an element $f \in \mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)$. -/
noncomputable def HalfPlaneVanishingAlg.limitAtInfty (f : HalfPlaneVanishingAlg) : ℂ :=
  Classical.choose f.property

/-- Limit convergence of `f` to `Complex.HalfPlaneVanishingAlg.limitAtInfty f`. -/
lemma HalfPlaneVanishingAlg.tendsto_limitAtInfty (f : HalfPlaneVanishingAlg) :
    Tendsto (fun z : closedUpperHalfPlane ↦ f.val.val z)
      (comap Subtype.val (cobounded ℂ)) (𝓝 (HalfPlaneVanishingAlg.limitAtInfty f)) :=
  Classical.choose_spec f.property

/-- Uniqueness of `Complex.HalfPlaneVanishingAlg.limitAtInfty`. -/
lemma HalfPlaneVanishingAlg.limitAtInfty_eq_of_tendsto {f : HalfPlaneVanishingAlg} {L : ℂ}
    (hL : Tendsto (fun z : closedUpperHalfPlane ↦ f.val.val z)
      (comap Subtype.val (cobounded ℂ)) (𝓝 L)) :
    HalfPlaneVanishingAlg.limitAtInfty f = L :=
  have : NeBot (comap (Subtype.val : closedUpperHalfPlane → ℂ) (cobounded ℂ)) :=
    neBot_comap_closedUpperHalfPlane_cobounded
  tendsto_nhds_unique (HalfPlaneVanishingAlg.tendsto_limitAtInfty f) hL

/-- Modulus bound `‖HalfPlaneVanishingAlg.limitAtInfty f‖ ≤ ‖f‖`. -/
lemma HalfPlaneVanishingAlg.norm_limitAtInfty_le (f : HalfPlaneVanishingAlg) :
    ‖HalfPlaneVanishingAlg.limitAtInfty f‖ ≤ ‖f‖ :=
  have : NeBot (comap (Subtype.val : closedUpperHalfPlane → ℂ) (cobounded ℂ)) :=
    neBot_comap_closedUpperHalfPlane_cobounded
  le_of_tendsto (HalfPlaneVanishingAlg.tendsto_limitAtInfty f).norm
    (Eventually.of_forall fun z ↦ norm_halfPlaneContBoundaryAlg_apply_le f.val z)

@[simp]
lemma HalfPlaneVanishingAlg.limitAtInfty_one :
    HalfPlaneVanishingAlg.limitAtInfty 1 = 1 :=
  HalfPlaneVanishingAlg.limitAtInfty_eq_of_tendsto tendsto_const_nhds

@[simp]
lemma HalfPlaneVanishingAlg.limitAtInfty_zero :
    HalfPlaneVanishingAlg.limitAtInfty 0 = 0 :=
  HalfPlaneVanishingAlg.limitAtInfty_eq_of_tendsto tendsto_const_nhds

@[simp]
lemma HalfPlaneVanishingAlg.limitAtInfty_add (f g : HalfPlaneVanishingAlg) :
    HalfPlaneVanishingAlg.limitAtInfty (f + g) =
      HalfPlaneVanishingAlg.limitAtInfty f + HalfPlaneVanishingAlg.limitAtInfty g :=
  HalfPlaneVanishingAlg.limitAtInfty_eq_of_tendsto
    ((HalfPlaneVanishingAlg.tendsto_limitAtInfty f).add
      (HalfPlaneVanishingAlg.tendsto_limitAtInfty g))

@[simp]
lemma HalfPlaneVanishingAlg.limitAtInfty_sub (f g : HalfPlaneVanishingAlg) :
    HalfPlaneVanishingAlg.limitAtInfty (f - g) =
      HalfPlaneVanishingAlg.limitAtInfty f - HalfPlaneVanishingAlg.limitAtInfty g :=
  HalfPlaneVanishingAlg.limitAtInfty_eq_of_tendsto
    ((HalfPlaneVanishingAlg.tendsto_limitAtInfty f).sub
      (HalfPlaneVanishingAlg.tendsto_limitAtInfty g))

@[simp]
lemma HalfPlaneVanishingAlg.limitAtInfty_mul (f g : HalfPlaneVanishingAlg) :
    HalfPlaneVanishingAlg.limitAtInfty (f * g) =
      HalfPlaneVanishingAlg.limitAtInfty f * HalfPlaneVanishingAlg.limitAtInfty g :=
  HalfPlaneVanishingAlg.limitAtInfty_eq_of_tendsto
    ((HalfPlaneVanishingAlg.tendsto_limitAtInfty f).mul
      (HalfPlaneVanishingAlg.tendsto_limitAtInfty g))

@[simp]
lemma HalfPlaneVanishingAlg.limitAtInfty_algebraMap (c : ℂ) :
    HalfPlaneVanishingAlg.limitAtInfty (algebraMap ℂ HalfPlaneVanishingAlg c) = c :=
  HalfPlaneVanishingAlg.limitAtInfty_eq_of_tendsto (by
    refine tendsto_const_nhds.congr fun z ↦ ?_
    change c = (algebraMap ℂ (closure UpperHalfPlane.upperHalfPlaneSet →ᵇ ℂ) c) z
    simp)

/-- $\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)$ is norm-closed in
$\mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+)$. -/
theorem isClosed_halfPlaneVanishingAlg :
    IsClosed (HalfPlaneVanishingAlg : Set HalfPlaneContBoundaryAlg) := by
  rw [← isSeqClosed_iff_isClosed]
  intro F f hF hlim
  let L : ℕ → ℂ := fun n ↦ HalfPlaneVanishingAlg.limitAtInfty ⟨F n, hF n⟩
  have hL_cauchy : CauchySeq L := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdiff : L m - L n =
        HalfPlaneVanishingAlg.limitAtInfty (⟨F m, hF m⟩ - ⟨F n, hF n⟩) :=
      (HalfPlaneVanishingAlg.limitAtInfty_sub ⟨F m, hF m⟩ ⟨F n, hF n⟩).symm
    have hnorm : ‖(⟨F m, hF m⟩ - ⟨F n, hF n⟩ : HalfPlaneVanishingAlg)‖ < ε := by
      rw [← dist_eq_norm, Subtype.dist_eq]
      exact hN m hm n hn
    rw [dist_eq_norm, hdiff]
    exact (HalfPlaneVanishingAlg.norm_limitAtInfty_le _).trans_lt hnorm
  obtain ⟨L₀, hL₀⟩ := CompleteSpace.complete hL_cauchy
  have hunif : TendstoUniformly (fun n z ↦ (F n).val z) f.val atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with n hn z
    rw [dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist z).trans_lt hn
  have : NeBot (comap (Subtype.val : closedUpperHalfPlane → ℂ) (cobounded ℂ)) :=
    neBot_comap_closedUpperHalfPlane_cobounded
  exact ⟨L₀, hunif.tendsto_of_eventually_tendsto
    (Eventually.of_forall fun n ↦ HalfPlaneVanishingAlg.tendsto_limitAtInfty ⟨F n, hF n⟩) hL₀⟩

/-- Complete Banach-algebra instance on $\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)$. -/
instance instCompleteSpaceHalfPlaneVanishingAlg : CompleteSpace HalfPlaneVanishingAlg :=
  isClosed_halfPlaneVanishingAlg.completeSpace_coe

lemma cayley_mem_closedBall_sdiff_one {z : ℂ} (hz : z ∈ closedUpperHalfPlane) :
    (z - I) / (z + I) ∈ closedBall (0 : ℂ) 1 \ {1} :=
  TauCeti.bijOn_sub_I_div_add_I_im_nonneg.mapsTo (mem_closedUpperHalfPlane_iff.mp hz)

lemma cayleyInv_mem_closedUpperHalfPlane {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1)
    (hw1 : w ≠ 1) : I * (1 + w) / (1 - w) ∈ closedUpperHalfPlane :=
  mem_closedUpperHalfPlane_iff.mpr
    (TauCeti.bijOn_I_mul_one_add_div_one_sub_closedBall_sdiff.mapsTo ⟨hw, hw1⟩)

private lemma continuous_toDiskAlgebraFun (f : HalfPlaneVanishingAlg) :
    Continuous (fun w : closedBall (0 : ℂ) 1 ↦
      if hw : w.val = 1 then HalfPlaneVanishingAlg.limitAtInfty f
      else f.val.val ⟨I * (1 + w.val) / (1 - w.val),
        cayleyInv_mem_closedUpperHalfPlane w.property hw⟩) := by
  let F : closedBall (0 : ℂ) 1 → ℂ := fun w ↦
    if hw : w.val = 1 then HalfPlaneVanishingAlg.limitAtInfty f
    else f.val.val ⟨I * (1 + w.val) / (1 - w.val), cayleyInv_mem_closedUpperHalfPlane w.property hw⟩
  change Continuous F
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw1 : w.val = 1
  · have hFw : F w = HalfPlaneVanishingAlg.limitAtInfty f := dite_eq_left hw1
    rw [ContinuousAt, hFw, Metric.tendsto_nhds]
    intro ε hε
    have hlim_sub : Tendsto (fun z : closedUpperHalfPlane ↦ f.val.val z)
        (comap Subtype.val (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}))
        (𝓝 (HalfPlaneVanishingAlg.limitAtInfty f)) :=
      (HalfPlaneVanishingAlg.tendsto_limitAtInfty f).mono_left (comap_mono inf_le_left)
    have hcomp : Tendsto (fun ζ : ℂ ↦ by
          classical
          exact if hζ : ζ ∈ closedBall (0 : ℂ) 1 \ {1} then
            f.val.val ⟨I * (1 + ζ) / (1 - ζ), cayleyInv_mem_closedUpperHalfPlane hζ.1 hζ.2⟩
          else HalfPlaneVanishingAlg.limitAtInfty f)
        (𝓝[closedBall (0 : ℂ) 1 \ {1}] (1 : ℂ))
        (𝓝 (HalfPlaneVanishingAlg.limitAtInfty f)) := by
      classical
      have hsub : Tendsto (fun ζ : ℂ ↦ I * (1 + ζ) / (1 - ζ))
          (𝓝[closedBall (0 : ℂ) 1 \ {1}] (1 : ℂ))
          (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) :=
        TauCeti.tendsto_I_mul_one_add_div_one_sub_nhdsWithin_closedBall_sdiff_one
      let mapC : ℂ → closedUpperHalfPlane := fun ζ ↦
        if hζ : ζ ∈ closedBall (0 : ℂ) 1 \ {1} then
          ⟨I * (1 + ζ) / (1 - ζ), cayleyInv_mem_closedUpperHalfPlane hζ.1 hζ.2⟩
        else ofRealClosedUHP 0
      have hsub' : Tendsto (Subtype.val ∘ mapC)
          (𝓝[closedBall (0 : ℂ) 1 \ {1}] (1 : ℂ))
          (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) := by
        refine hsub.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ζ hζ
        change _ = (if h : ζ ∈ closedBall (0 : ℂ) 1 \ {1} then _ else _ : closedUpperHalfPlane).val
        rw [dite_eq_left hζ]
      refine (hlim_sub.comp (tendsto_comap_iff.mpr hsub')).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      change f.val.val (if h : ζ ∈ closedBall (0 : ℂ) 1 \ {1} then _ else _) =
        if h : ζ ∈ closedBall (0 : ℂ) 1 \ {1} then _ else _
      rw [dite_eq_left hζ, dite_eq_left hζ]
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp
      (hcomp (Metric.ball_mem_nhds (HalfPlaneVanishingAlg.limitAtInfty f) hε))
    filter_upwards [Metric.ball_mem_nhds w hδ] with u hu
    by_cases hu1 : u.val = 1
    · rw [show F u = HalfPlaneVanishingAlg.limitAtInfty f from dite_eq_left hu1, dist_self]
      exact hε
    · have hu_sdiff : u.val ∈ closedBall (0 : ℂ) 1 \ {1} := ⟨u.property, hu1⟩
      have hu_b : u.val ∈ Metric.ball (1 : ℂ) δ := by
        rw [Metric.mem_ball, Subtype.dist_eq, hw1] at hu
        exact hu
      change dist (F u) (HalfPlaneVanishingAlg.limitAtInfty f) < ε
      rw [show F u = f.val.val ⟨I * (1 + u.val) / (1 - u.val),
        cayleyInv_mem_closedUpperHalfPlane u.property hu1⟩ from dite_eq_right hu1]
      have hres := hδ_ball ⟨hu_b, hu_sdiff⟩
      simpa only [Set.mem_preimage, Metric.mem_ball, dite_eq_left hu_sdiff] using hres
  · have hopen : IsOpen {u : closedBall (0 : ℂ) 1 | u.val ≠ 1} :=
      isOpen_ne.preimage continuous_subtypeVal
    let invMap : closedBall (0 : ℂ) 1 → closedUpperHalfPlane := fun u ↦
      if hu : u.val = 1 then ofRealClosedUHP 0
      else ⟨I * (1 + u.val) / (1 - u.val), cayleyInv_mem_closedUpperHalfPlane u.property hu⟩
    have hcont_inv : ContinuousAt invMap w := by
      rw [ContinuousAt, tendsto_subtype_rng]
      have h1 : (1 : ℂ) - w.val ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
      have hc : ContinuousAt (fun u : closedBall (0 : ℂ) 1 ↦ I * (1 + u.val) / (1 - u.val)) w :=
        (continuousAt_const.mul (continuousAt_const.add continuous_subtypeVal.continuousAt)).div
          (continuousAt_const.sub continuous_subtypeVal.continuousAt) h1
      have hcongr : (fun u : closedBall (0 : ℂ) 1 ↦ (invMap u : ℂ)) =ᶠ[𝓝 w]
          fun u : closedBall (0 : ℂ) 1 ↦ I * (1 + u.val) / (1 - u.val) := by
        filter_upwards [hopen.mem_nhds hw1] with u hu
        have hu1 : u.val ≠ 1 := hu
        change (if h : u.val = 1 then ofRealClosedUHP 0 else _ : closedUpperHalfPlane).val = _
        rw [dite_eq_right hu1]
      change Tendsto (fun u : closedBall (0 : ℂ) 1 ↦ (invMap u : ℂ)) (𝓝 w) (𝓝 (invMap w : ℂ))
      rw [show (invMap w : ℂ) = I * (1 + w.val) / (1 - w.val) by
        change (if h : w.val = 1 then ofRealClosedUHP 0 else _ : closedUpperHalfPlane).val = _
        rw [dite_eq_right hw1]]
      exact hc.tendsto.congr' hcongr.symm
    have hcomp : ContinuousAt (fun u : closedBall (0 : ℂ) 1 ↦ f.val.val (invMap u)) w :=
      (f.val.val.continuous.continuousAt).comp hcont_inv
    refine hcomp.congr ?_
    filter_upwards [hopen.mem_nhds hw1] with u hu
    have hu1 : u.val ≠ 1 := hu
    change f.val.val (invMap u) = F u
    dsimp only [F, invMap]
    rw [dite_eq_right hu1, dite_eq_right hu1]

private lemma differentiableOn_toDiskAlgebraFun (f : HalfPlaneVanishingAlg) :
    DifferentiableOn ℂ (diskZeroExtend ⟨fun w : closedBall (0 : ℂ) 1 ↦
      if hw : w.val = 1 then HalfPlaneVanishingAlg.limitAtInfty f
      else f.val.val ⟨I * (1 +
          w.val) / (1 - w.val), cayleyInv_mem_closedUpperHalfPlane w.property hw⟩,
      continuous_toDiskAlgebraFun f⟩) (ball (0 : ℂ) 1) := by
  have hmaps : MapsTo (fun ζ : ℂ ↦ I * (1 + ζ) / (1 - ζ)) (ball (0 : ℂ) 1)
      UpperHalfPlane.upperHalfPlaneSet :=
    TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo
  have hdiff_inv : DifferentiableOn ℂ (fun ζ : ℂ ↦ I * (1 + ζ) / (1 - ζ)) (ball (0 : ℂ) 1) :=
    fun ζ hζ ↦ (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub (by
      rintro rfl; simp at hζ)).differentiableAt.differentiableWithinAt
  refine (f.val.property.comp hdiff_inv hmaps).congr fun ζ hζ ↦ ?_
  have hζ1 : ζ ≠ 1 := by rintro rfl; simp at hζ
  have hζc := ball_subset_closedBall hζ
  have hmem := upperHalfPlaneSet_subset_closedUpperHalfPlane (hmaps hζ)
  rw [Function.comp_apply, diskZeroExtend_of_mem _ hζc, bcfZeroExtendOn_of_mem _ f.val hmem]
  dsimp only [ContinuousMap.coe_mk]
  rw [dite_eq_right hζ1]

/-- Forward Cayley map $\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+) \to A(\mathbb{D})$. -/
noncomputable def toDiskAlgebra (f : HalfPlaneVanishingAlg) : DiskAlgebra :=
  ⟨⟨fun w : closedBall (0 : ℂ) 1 ↦
      if hw : w.val = 1 then HalfPlaneVanishingAlg.limitAtInfty f
      else f.val.val ⟨I * (1 +
          w.val) / (1 - w.val), cayleyInv_mem_closedUpperHalfPlane w.property hw⟩,
    continuous_toDiskAlgebraFun f⟩,
   differentiableOn_toDiskAlgebraFun f⟩

/-- Inverse Cayley map $A(\mathbb{D}) \to \mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)$. -/
noncomputable def ofDiskAlgebra (g : DiskAlgebra) : HalfPlaneVanishingAlg :=
  let f₀ : HalfPlaneContBoundaryAlg :=
    ⟨ofNormedAddCommGroup
      (fun z : closedUpperHalfPlane ↦
        g.val ⟨(z.val - I) / (z.val + I), (cayley_mem_closedBall_sdiff_one z.property).1⟩)
      (g.val.continuous.comp (((continuous_subtypeVal.sub continuous_const).div
        (continuous_subtypeVal.add continuous_const) fun z ↦
          TauCeti.add_I_ne_zero_of_im_nonneg
              (mem_closedUpperHalfPlane_iff.mp z.property)).subtype_mk _))
      ‖g‖ (fun z ↦ ContinuousMap.norm_coe_le_norm g.val _), by
      rw [mem_domainAlg_iff]
      have hmaps : MapsTo (fun z : ℂ ↦ (z - I) / (z + I)) UpperHalfPlane.upperHalfPlaneSet
          (ball (0 : ℂ) 1) :=
        TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo
      have hdiff_c : DifferentiableOn ℂ (fun z : ℂ ↦ (z - I) / (z + I))
          UpperHalfPlane.upperHalfPlaneSet :=
        TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono fun _ (hz : 0 < _) ↦ hz.le
      refine (g.property.comp hdiff_c hmaps).congr fun z hz ↦ ?_
      have hzc := upperHalfPlaneSet_subset_closedUpperHalfPlane hz
      rw [Function.comp_apply, bcfZeroExtendOn_of_mem _ _ hzc,
        diskZeroExtend_of_mem _ (ball_subset_closedBall (hmaps hz))]
      rfl⟩
  ⟨f₀, ⟨g.val ⟨1, mem_closedBall_zero_iff.mpr (by norm_num)⟩, by
    have hlim : Tendsto
        (fun z : closedUpperHalfPlane ↦
          (⟨(z.val - I) / (z.val + I), (cayley_mem_closedBall_sdiff_one z.property).1⟩ :
            closedBall (0 : ℂ) 1))
        (comap Subtype.val (cobounded ℂ))
        (𝓝 ⟨1, mem_closedBall_zero_iff.mpr (by norm_num)⟩) := by
      rw [tendsto_subtype_rng]
      exact TauCeti.tendsto_sub_I_div_add_I_cobounded.comp tendsto_comap
    exact (g.val.continuous.tendsto _).comp hlim⟩⟩

/-- **Cayley algebra isomorphism** $\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+) \simeq_a A(\mathbb{D})$
via $z \mapsto (z - i)/(z + i)$. -/
noncomputable def halfPlaneVanishingEquivDiskAlgebra :
    HalfPlaneVanishingAlg ≃ₐ[ℂ] DiskAlgebra where
  toFun := toDiskAlgebra
  invFun := ofDiskAlgebra
  left_inv f := by
    apply Subtype.ext; apply Subtype.ext; ext z
    have hmem := cayley_mem_closedBall_sdiff_one z.property
    change (if hw : (z.val - I) / (z.val + I) = 1 then HalfPlaneVanishingAlg.limitAtInfty f
      else f.val.val ⟨I * (1 + (z.val - I) / (z.val + I)) / (1 - (z.val - I) / (z.val +
          I)), _⟩) = f.val.val z
    rw [dite_eq_right (Set.mem_singleton_iff.not.mp hmem.2)]
    congr 1; apply Subtype.ext
    exact TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
      (TauCeti.add_I_ne_zero_of_im_nonneg (mem_closedUpperHalfPlane_iff.mp z.property))
  right_inv g := by
    refine eq_of_eqOn_ball_diskAlgebra fun w ↦ ?_
    have hw1 : w.val ≠ 1 := fun h ↦ by simpa [h] using w.property
    change (if h : w.val = 1 then _ else (ofDiskAlgebra g).val.val _) =
      g.val ⟨w.val, ball_subset_closedBall w.property⟩
    rw [dite_eq_right hw1]
    change g.val _ = g.val _
    congr 1; apply Subtype.ext
    have h1w : (1 : ℂ) - w.val ≠ 0 := sub_ne_zero.mpr hw1.symm
    have hden : I * (1 + w.val) / (1 - w.val) + I ≠ 0 := by
      intro heq
      have h0 : I * (1 + w.val) + I * (1 - w.val) = 0 := by
        have hmul := congrArg (· * (1 - w.val)) heq
        simpa [div_mul_cancel₀ _ h1w, add_mul, zero_mul] using hmul
      have h2I : (2 : ℂ) * I = 0 := by linear_combination h0
      exact Complex.I_ne_zero (by linear_combination h2I / 2)
    field_simp [h1w, hden]
    ring
  map_mul' f g := by
    refine eq_of_eqOn_ball_diskAlgebra fun w ↦ ?_
    have hw1 : w.val ≠ 1 := fun h ↦ by simpa [h] using w.property
    change (if h : w.val = 1 then _ else (f * g).val.val _) =
      (if h : w.val = 1 then _ else f.val.val _) * (if h : w.val = 1 then _ else g.val.val _)
    simp [hw1]
  map_add' f g := by
    refine eq_of_eqOn_ball_diskAlgebra fun w ↦ ?_
    have hw1 : w.val ≠ 1 := fun h ↦ by simpa [h] using w.property
    change (if h : w.val = 1 then _ else (f + g).val.val _) =
      (if h : w.val = 1 then _ else f.val.val _) + (if h : w.val = 1 then _ else g.val.val _)
    simp [hw1]
  map_smul' c f := by
    refine eq_of_eqOn_ball_diskAlgebra fun w ↦ ?_
    have hw1 : w.val ≠ 1 := fun h ↦ by simpa [h] using w.property
    change (if h : w.val = 1 then _ else (c • f).val.val _) =
      c • (if h : w.val = 1 then _ else f.val.val _)
    simp [hw1]

@[simp, grind =]
lemma halfPlaneVanishingEquivDiskAlgebra_apply_of_ne_one (f : HalfPlaneVanishingAlg)
    {w : closedBall (0 : ℂ) 1} (hw : w.val ≠ 1) :
    (halfPlaneVanishingEquivDiskAlgebra f).val w =
      f.val.val ⟨I * (1 +
          w.val) / (1 - w.val), cayleyInv_mem_closedUpperHalfPlane w.property hw⟩ := by
  change (if h : w.val = 1 then _ else _) = _
  rw [dite_eq_right hw]

@[simp, grind =]
lemma halfPlaneVanishingEquivDiskAlgebra_apply_one (f : HalfPlaneVanishingAlg) :
    (halfPlaneVanishingEquivDiskAlgebra f).val ⟨1, mem_closedBall_zero_iff.mpr (by norm_num)⟩ =
      HalfPlaneVanishingAlg.limitAtInfty f := by
  change (if h : (1 : ℂ) = 1 then _ else _) = _
  rw [dite_eq_left rfl]

@[simp, grind =]
lemma halfPlaneVanishingEquivDiskAlgebra_symm_apply (g : DiskAlgebra) (z : closedUpperHalfPlane) :
    (halfPlaneVanishingEquivDiskAlgebra.symm g).val.val z =
      g.val ⟨(z.val - I) / (z.val + I), (cayley_mem_closedBall_sdiff_one z.property).1⟩ := by rfl

/-- `Complex.halfPlaneVanishingEquivDiskAlgebra` preserves the supremum norm. -/
theorem norm_halfPlaneVanishingEquivDiskAlgebra (f : HalfPlaneVanishingAlg) :
    ‖halfPlaneVanishingEquivDiskAlgebra f‖ = ‖f‖ := by
  refine le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun w ↦ ?_) ?_
  · change ‖(halfPlaneVanishingEquivDiskAlgebra f).val w‖ ≤ ‖f‖
    by_cases hw1 : w.val = 1
    · have hw_eq : w = ⟨1, mem_closedBall_zero_iff.mpr (by norm_num)⟩ := Subtype.ext hw1
      rw [hw_eq, halfPlaneVanishingEquivDiskAlgebra_apply_one]
      exact HalfPlaneVanishingAlg.norm_limitAtInfty_le f
    · rw [halfPlaneVanishingEquivDiskAlgebra_apply_of_ne_one f hw1]
      exact norm_halfPlaneContBoundaryAlg_apply_le f.val _
  · change ‖f.val.val‖ ≤ ‖halfPlaneVanishingEquivDiskAlgebra f‖
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun z ↦ ?_
    have hz : f.val.val z = (halfPlaneVanishingEquivDiskAlgebra f).val
        ⟨(z.val - I) / (z.val + I), (cayley_mem_closedBall_sdiff_one z.property).1⟩ := by
      have heq := congrArg (fun u : HalfPlaneVanishingAlg ↦ u.val.val z)
        (halfPlaneVanishingEquivDiskAlgebra.symm_apply_apply f).symm
      exact heq.trans (halfPlaneVanishingEquivDiskAlgebra_symm_apply _ z)
    rw [hz]
    exact norm_diskAlgebra_apply_le _ _

/-- `Complex.halfPlaneVanishingEquivDiskAlgebra` is an isometric $\mathbb{C}$-algebra
isomorphism. -/
theorem isometry_halfPlaneVanishingEquivDiskAlgebra :
    Isometry halfPlaneVanishingEquivDiskAlgebra :=
  AddMonoidHomClass.isometry_of_norm halfPlaneVanishingEquivDiskAlgebra.toAddMonoidHom
    norm_halfPlaneVanishingEquivDiskAlgebra

/-- **Boundary-limit characterization of $\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)$**:
a function $f \in \mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+)$ admits a limit along
$\overline{\mathbb{C}_+}$ at $\infty$ if and only if its real-line trace admits a limit along
`cobounded ℝ`. -/
theorem mem_halfPlaneVanishingAlg_iff_tendsto_ofReal {f : HalfPlaneContBoundaryAlg} :
    f ∈ HalfPlaneVanishingAlg ↔
      ∃ L : ℂ, Tendsto (fun x : ℝ ↦ f.val (ofRealClosedUHP x)) (cobounded ℝ) (𝓝 L) := by
  refine ⟨fun ⟨L, hL⟩ ↦ ⟨L, hL.comp tendsto_ofRealClosedUHP_comap_cobounded⟩, fun ⟨L, hL⟩ ↦ ?_⟩
  refine ⟨L, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R₁, _, hR₁⟩ := (Metric.hasBasis_cobounded_compl_ball (0 : ℝ)).mem_iff.mp
    (Metric.tendsto_nhds.mp hL (ε / 2) (half_pos hε))
  let R₀ : ℝ := max R₁ 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R₁ 1)
  have hfar_real : ∀ t : ℝ, R₀ ≤ |t| → ‖f.val (ofRealClosedUHP t) - L‖ < ε / 2 := fun t ht ↦ by
    have hmem : t ∈ (Metric.ball (0 : ℝ) R₁)ᶜ := by
      simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt]
      exact (le_max_left R₁ 1).trans ht
    exact (dist_eq_norm _ _).symm.trans_lt (hR₁ hmem)
  let M : ℝ := ‖f‖ + ‖L‖ + 1
  have hM_pos : 0 < M := by positivity
  have hbdd_real : ∀ t : ℝ, ‖f.val (ofRealClosedUHP t) - L‖ ≤ M := fun t ↦
    (norm_sub_le _ _).trans (by
      linarith [norm_halfPlaneContBoundaryAlg_apply_le f (ofRealClosedUHP t)])
  let R : ℝ := max (4 * R₀) (64 * R₀ * M / (Real.pi * ε))
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine Filter.mem_comap.mpr ⟨(Metric.ball (0 : ℂ) R)ᶜ,
    (Metric.hasBasis_cobounded_compl_ball (0 : ℂ)).mem_of_mem trivial, fun z hz ↦ ?_⟩
  have hzR : R ≤ ‖z.val‖ := by
    simpa only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right,
      not_lt] using hz
  change dist (f.val z) L < ε
  rw [dist_eq_norm]
  rcases eq_or_lt_of_le (mem_closedUpperHalfPlane_iff.mp z.property) with h0 | hpos
  · have hz_eq : z = ofRealClosedUHP z.val.re := Subtype.ext (Complex.ext rfl (by simp [h0]))
    have hre_ge : R₀ ≤ |z.val.re| := by
      have hnorm : |z.val.re| = ‖z.val‖ := by
        rw [hz_eq, coe_ofRealClosedUHP, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
      linarith [le_max_left (4 * R₀) (64 * R₀ * M / (Real.pi * ε))]
    rw [hz_eq]
    exact (hfar_real z.val.re hre_ge).trans (half_lt_self hε)
  · let g : HalfPlaneRadialAlg :=
      HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg f - algebraMap ℂ HalfPlaneRadialAlg L
    have hg_z : g.val z = f.val z - L := by
      simp only [g, Subalgebra.coe_sub, Subalgebra.coe_smul, Subalgebra.coe_one,
        Algebra.algebraMap_eq_smul_one, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
        Pi.smul_apply, FunLike.coe_one, Pi.one_apply, smul_eq_mul, mul_one,
        HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg_apply]
    have hg_real (t : ℝ) : g.val (ofRealClosedUHP t) = f.val (ofRealClosedUHP t) - L := by
      simp only [g, Subalgebra.coe_sub, Subalgebra.coe_smul, Subalgebra.coe_one,
        Algebra.algebraMap_eq_smul_one, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
        Pi.smul_apply, FunLike.coe_one, Pi.one_apply, smul_eq_mul, mul_one,
        HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg_apply]
    have hpois : f.val z - L =
        ∫ t : ℝ, (poissonKernelUHP z.val t : ℂ) * (f.val (ofRealClosedUHP t) - L) := by
      rw [← hg_z]
      refine (poissonIntegral_eq_of_memHalfPlaneRadial g.property hpos).trans ?_
      simp_rw [hg_real]
    have hint_diff : Integrable
        (fun t : ℝ ↦ (poissonKernelUHP z.val t : ℂ) * (f.val (ofRealClosedUHP t) - L)) := by
      simpa only [hg_real] using integrable_poissonKernelUHP_mul_ofReal g.property hpos
    have hint_norm : Integrable
        (fun t : ℝ ↦ poissonKernelUHP z.val t * ‖f.val (ofRealClosedUHP t) - L‖) := by
      have heq :
          (fun t : ℝ ↦ poissonKernelUHP z.val t * ‖f.val (ofRealClosedUHP t) - L‖) =
          fun t : ℝ ↦
            ‖(poissonKernelUHP z.val t : ℂ) * (f.val (ofRealClosedUHP t) - L)‖ := by
        funext t
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (poissonKernelUHP_nonneg hpos t)]
      rw [heq]
      exact hint_diff.norm
    have hsplit := integral_add_compl (s := Icc (-R₀) R₀) measurableSet_Icc hint_norm
    have hker_le : ∀ t ∈ Icc (-R₀) R₀, poissonKernelUHP z.val t ≤ 8 / (Real.pi * R) :=
      fun t ht ↦ by
        by_cases him : R / 2 ≤ z.val.im
        · calc poissonKernelUHP z.val t
              ≤ 1 / (Real.pi * z.val.im) := poissonKernelUHP_le hpos t
            _ ≤ 1 / (Real.pi * (R / 2)) := by gcongr
            _ = 2 / (Real.pi * R) := by ring
            _ ≤ 8 / (Real.pi * R) := by gcongr; norm_num
        · push Not at him
          have hre_ge : R / 2 ≤ |z.val.re| := by
            have htri := Complex.norm_le_abs_re_add_abs_im z.val
            rw [abs_of_pos hpos] at htri
            linarith
          have ht_abs : |t| ≤ R₀ := abs_le.mpr ht
          have hR0_le : R₀ ≤ R / 4 := by
            linarith [le_max_left (4 * R₀) (64 * R₀ * M / (Real.pi * ε))]
          have hsub_ge : R / 4 ≤ |z.val.re - t| := by
            have htri := abs_sub_abs_le_abs_sub z.val.re t
            linarith
          have hsq_ge : (R / 4) ^ 2 ≤ (z.val.re - t) ^ 2 + z.val.im ^ 2 := by
            have h1 : (R / 4) ^ 2 ≤ |z.val.re - t| ^ 2 :=
              pow_le_pow_left₀ (by positivity) hsub_ge 2
            rw [sq_abs] at h1
            nlinarith [sq_nonneg z.val.im]
          rw [poissonKernelUHP_def]
          calc (1 / Real.pi) * (z.val.im / ((z.val.re - t) ^ 2 + z.val.im ^ 2))
              ≤ (1 / Real.pi) * ((R / 2) / (R / 4) ^ 2) := by
                gcongr
            _ = 8 / (Real.pi * R) := by field_simp; ring
    have hnear : ∫ t in Icc (-R₀) R₀,
        poissonKernelUHP z.val t * ‖f.val (ofRealClosedUHP t) - L‖ ≤ ε / 4 := by
      have h1 : ∫ t in Icc (-R₀) R₀,
          poissonKernelUHP z.val t * ‖f.val (ofRealClosedUHP t) - L‖ ≤
          ∫ _ in Icc (-R₀) R₀, (8 / (Real.pi * R)) * M := by
        refine setIntegral_mono_on hint_norm.integrableOn
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun t ht ↦ ?_
        exact mul_le_mul (hker_le t ht) (hbdd_real t) (norm_nonneg _) (by positivity)
      have hvol : (volume (Icc (-R₀) R₀)).toReal = 2 * R₀ := by
        rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        ring
      have hconst_int : ∫ _ in Icc (-R₀) R₀, (8 / (Real.pi * R)) * M =
          (2 * R₀) * ((8 / (Real.pi * R)) * M) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol]
      have hcalc : (2 * R₀) * ((8 / (Real.pi * R)) * M) ≤ ε / 4 := by
        have hR_ge : 64 * R₀ * M / (Real.pi * ε) ≤ R :=
          le_max_right (4 * R₀) (64 * R₀ * M / (Real.pi * ε))
        have h16 : 16 * R₀ * M / Real.pi ≤ (ε / 4) * R := by
          have hmul := (div_le_iff₀ (by positivity : 0 < Real.pi * ε)).mp hR_ge
          calc 16 * R₀ * M / Real.pi
              = (64 * R₀ * M) / (4 * Real.pi) := by ring
            _ ≤ (R * (Real.pi * ε)) / (4 * Real.pi) := by gcongr
            _ = (ε / 4) * R := by field_simp
        calc (2 * R₀) * ((8 / (Real.pi * R)) * M)
            = (16 * R₀ * M / Real.pi) / R := by ring
          _ ≤ ((ε / 4) * R) / R := by gcongr
          _ = ε / 4 := mul_div_cancel_right₀ _ hR_pos.ne'
      exact h1.trans (hconst_int.le.trans hcalc)
    have hfar : ∫ t in (Icc (-R₀) R₀)ᶜ,
        poissonKernelUHP z.val t * ‖f.val (ofRealClosedUHP t) - L‖ ≤ ε / 2 := by
      have hint_P := integrable_poissonKernelUHP hpos
      have h1 : ∫ t in (Icc (-R₀) R₀)ᶜ,
          poissonKernelUHP z.val t * ‖f.val (ofRealClosedUHP t) - L‖ ≤
          ∫ t in (Icc (-R₀) R₀)ᶜ, poissonKernelUHP z.val t * (ε / 2) := by
        refine setIntegral_mono_on hint_norm.integrableOn
          (hint_P.mul_const (ε / 2)).integrableOn measurableSet_Icc.compl fun t ht ↦ ?_
        have hnot : ¬ (-R₀ ≤ t ∧ t ≤ R₀) := ht
        have ht_ge : R₀ ≤ |t| := by
          rcases lt_or_ge t (-R₀) with hlt | hge
          · rw [abs_of_neg (by linarith)]; linarith
          · have hgt : R₀ < t := lt_of_not_ge fun hle ↦ hnot ⟨hge, hle⟩
            rw [abs_of_pos (by linarith)]; linarith
        exact mul_le_mul_of_nonneg_left (hfar_real t ht_ge).le
          (poissonKernelUHP_nonneg hpos t)
      calc ∫ t in (Icc (-R₀) R₀)ᶜ,
            poissonKernelUHP z.val t * ‖f.val (ofRealClosedUHP t) - L‖
          ≤ ∫ t in (Icc (-R₀) R₀)ᶜ, poissonKernelUHP z.val t * (ε / 2) := h1
        _ ≤ ∫ t : ℝ, poissonKernelUHP z.val t * (ε / 2) :=
            setIntegral_le_integral (hint_P.mul_const (ε / 2))
              (.of_forall fun t ↦
                mul_nonneg (poissonKernelUHP_nonneg hpos t) (by positivity))
        _ = ε / 2 := by rw [integral_mul_const, integral_poissonKernelUHP hpos, one_mul]
    calc ‖f.val z - L‖
        = ‖∫ t : ℝ, (poissonKernelUHP z.val t : ℂ) * (f.val (ofRealClosedUHP t) - L)‖ := by
          rw [hpois]
      _ ≤ ∫ t : ℝ, ‖(poissonKernelUHP z.val t : ℂ) * (f.val (ofRealClosedUHP t) - L)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ t : ℝ, poissonKernelUHP z.val t * ‖f.val (ofRealClosedUHP t) - L‖ :=
          integral_congr_ae (.of_forall fun t ↦ by
            dsimp only
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (poissonKernelUHP_nonneg hpos t)])
      _ = (∫ t in Icc (-R₀) R₀, poissonKernelUHP z.val t * ‖f.val (ofRealClosedUHP t) - L‖) +
          ∫ t in (Icc (-R₀) R₀)ᶜ, poissonKernelUHP z.val t * ‖f.val (ofRealClosedUHP t) - L‖ :=
          hsplit.symm
      _ ≤ ε / 4 + ε / 2 := add_le_add hnear hfar
      _ < ε := by linarith

/-- Boundary restriction
$\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+) \hookrightarrow C_b(\mathbb{R}, \mathbb{C})$
is an isometry. -/
theorem isometry_halfPlaneVanishingAlg_toRealBCF :
    Isometry (fun f : HalfPlaneVanishingAlg ↦ HalfPlaneContBoundaryAlg.toRealBCF f.val) :=
  fun f g ↦ isometry_halfPlaneContBoundaryAlg_toRealBCF f.val g.val

/-- The real-line trace of $\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)$ is a norm-closed subalgebra of
$C_b(\mathbb{R}, \mathbb{C})$. -/
theorem isClosed_range_restrict_halfPlaneVanishingAlg :
    IsClosed
      {g : ℝ →ᵇ ℂ | ∃ f : HalfPlaneVanishingAlg, ∀ x : ℝ, f.val.val (ofRealClosedUHP x) = g x} := by
  have heq :
      {g : ℝ →ᵇ ℂ | ∃ f : HalfPlaneVanishingAlg, ∀ x : ℝ, f.val.val (ofRealClosedUHP x) = g x} =
        Set.range (HalfPlaneContBoundaryAlg.toRealBCF.comp HalfPlaneVanishingAlg.val) := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_range, AlgHom.comp_apply, Subalgebra.coe_val,
      BoundedContinuousFunction.ext_iff, HalfPlaneContBoundaryAlg.toRealBCF_apply]
  rw [heq]
  exact isometry_halfPlaneVanishingAlg_toRealBCF.isClosedEmbedding.isClosed_range

private lemma tendsto_ofReal_limitAtInfty (f : HalfPlaneVanishingAlg) :
    Tendsto (fun x : ℝ ↦ f.val.val (ofRealClosedUHP x)) (coclosedCompact ℝ)
      (𝓝 (HalfPlaneVanishingAlg.limitAtInfty f)) := by
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  exact (HalfPlaneVanishingAlg.tendsto_limitAtInfty f).comp
    tendsto_ofRealClosedUHP_comap_cobounded

/-- Canonical isometric $\mathbb{C}$-algebra embedding
$\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+) \hookrightarrow C(\widehat{\mathbb{R}}, \mathbb{C})$
into continuous functions on the one-point compactification `OnePoint ℝ`. -/
noncomputable def HalfPlaneVanishingAlg.toOnePointContinuousMap :
    HalfPlaneVanishingAlg →ₐ[ℂ] C(OnePoint ℝ, ℂ) where
  toFun f := OnePoint.continuousMapMk
    (HalfPlaneContBoundaryAlg.toRealBCF f.val).toContinuousMap
    (HalfPlaneVanishingAlg.limitAtInfty f)
    (tendsto_ofReal_limitAtInfty f)
  map_one' := by
    ext x
    induction x using OnePoint.rec with
    | infty => exact HalfPlaneVanishingAlg.limitAtInfty_one
    | coe x => rfl
  map_mul' f g := by
    ext x
    induction x using OnePoint.rec with
    | infty => exact HalfPlaneVanishingAlg.limitAtInfty_mul f g
    | coe x => rfl
  map_zero' := by
    ext x
    induction x using OnePoint.rec with
    | infty => exact HalfPlaneVanishingAlg.limitAtInfty_zero
    | coe x => rfl
  map_add' f g := by
    ext x
    induction x using OnePoint.rec with
    | infty => exact HalfPlaneVanishingAlg.limitAtInfty_add f g
    | coe x => rfl
  commutes' c := by
    ext x
    induction x using OnePoint.rec with
    | infty => exact HalfPlaneVanishingAlg.limitAtInfty_algebraMap c
    | coe x =>
      change (algebraMap ℂ (closure UpperHalfPlane.upperHalfPlaneSet →ᵇ ℂ) c)
          (ofRealClosedUHP x) =
        (algebraMap ℂ C(OnePoint ℝ, ℂ) c) (x : OnePoint ℝ)
      simp [Algebra.algebraMap_eq_smul_one]

@[simp, grind =]
lemma HalfPlaneVanishingAlg.coe_toOnePointContinuousMap_ofReal
    (f : HalfPlaneVanishingAlg) (x : ℝ) :
    (HalfPlaneVanishingAlg.toOnePointContinuousMap f) (x : OnePoint ℝ) =
      f.val.val (ofRealClosedUHP x) := by rfl

@[simp, grind =]
lemma HalfPlaneVanishingAlg.toOnePointContinuousMap_infty (f : HalfPlaneVanishingAlg) :
    (HalfPlaneVanishingAlg.toOnePointContinuousMap f) OnePoint.infty =
      HalfPlaneVanishingAlg.limitAtInfty f := by rfl

/-- `Complex.HalfPlaneVanishingAlg.toOnePointContinuousMap` preserves the supremum norm. -/
theorem norm_halfPlaneVanishingAlg_toOnePointContinuousMap (f : HalfPlaneVanishingAlg) :
    ‖HalfPlaneVanishingAlg.toOnePointContinuousMap f‖ = ‖f‖ := by
  refine le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ ?_) ?_
  · induction x using OnePoint.rec with
    | infty =>
      rw [HalfPlaneVanishingAlg.toOnePointContinuousMap_infty]
      exact HalfPlaneVanishingAlg.norm_limitAtInfty_le f
    | coe x =>
      rw [HalfPlaneVanishingAlg.coe_toOnePointContinuousMap_ofReal]
      exact norm_halfPlaneContBoundaryAlg_apply_le f.val (ofRealClosedUHP x)
  · change ‖f.val‖ ≤ ‖HalfPlaneVanishingAlg.toOnePointContinuousMap f‖
    rw [← norm_halfPlaneContBoundaryAlg_toRealBCF f.val]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x ↦ ?_
    rw [HalfPlaneContBoundaryAlg.toRealBCF_apply,
      ← HalfPlaneVanishingAlg.coe_toOnePointContinuousMap_ofReal f x]
    exact ContinuousMap.norm_coe_le_norm _ _

/-- The embedding $\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+) \hookrightarrow
C(\widehat{\mathbb{R}}, \mathbb{C})$ is an isometry. -/
theorem isometry_halfPlaneVanishingAlg_toOnePointContinuousMap :
    Isometry HalfPlaneVanishingAlg.toOnePointContinuousMap :=
  AddMonoidHomClass.isometry_of_norm HalfPlaneVanishingAlg.toOnePointContinuousMap.toAddMonoidHom
    norm_halfPlaneVanishingAlg_toOnePointContinuousMap

/-- The image of $\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)$ in
$C(\widehat{\mathbb{R}}, \mathbb{C})$ is norm-closed. -/
theorem isClosed_range_halfPlaneVanishingAlg_toOnePointContinuousMap :
    IsClosed (Set.range HalfPlaneVanishingAlg.toOnePointContinuousMap) :=
  isometry_halfPlaneVanishingAlg_toOnePointContinuousMap.isClosedEmbedding.isClosed_range

end HalfPlaneVanishingAlg

/-! ### Positive and Negative Strict-Inclusion Witnesses -/

section Witnesses

/-- Positive witness in $\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)$: the rational function
$z \mapsto (z + i)^{-1}$. -/
noncomputable def invAddIContBoundary : HalfPlaneContBoundaryAlg :=
  DomainAlg.of UpperHalfPlane.upperHalfPlaneSet (g := fun z : ℂ ↦ 1 / (z + I))
    (ContinuousOn.div continuousOn_const (continuousOn_id.add continuousOn_const) fun z hz ↦ by
      rw [← closedUpperHalfPlane_def] at hz
      exact TauCeti.add_I_ne_zero_of_im_nonneg (mem_closedUpperHalfPlane_iff.mp hz))
    (DifferentiableOn.div (differentiableOn_const 1) (differentiableOn_id.add
      (differentiableOn_const I)) fun z (hz : 0 < z.im) ↦
        TauCeti.add_I_ne_zero_of_im_nonneg hz.le)
    (C := 1) fun z hz ↦ by
      rw [← closedUpperHalfPlane_def] at hz
      have him : 1 ≤ ‖z + I‖ := by
        have h1 := Complex.abs_im_le_norm (z + I)
        have hnn : 0 ≤ z.im + 1 := by linarith [mem_closedUpperHalfPlane_iff.mp hz]
        simp only [Complex.add_im, Complex.I_im, abs_of_nonneg hnn] at h1
        linarith [mem_closedUpperHalfPlane_iff.mp hz]
      rw [one_div, norm_inv]
      exact inv_le_one_of_one_le₀ him

@[simp, grind =]
lemma invAddIContBoundary_apply (z : closedUpperHalfPlane) :
    invAddIContBoundary.val z = 1 / (z.val + I) := by rfl

/-- `Complex.invAddIContBoundary` belongs to $\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)$ with
limit $0$ at $\infty$. -/
theorem invAddI_mem_halfPlaneVanishingAlg :
    invAddIContBoundary ∈ HalfPlaneVanishingAlg := by
  refine ⟨0, ?_⟩
  have hinv : Tendsto (fun z : closedUpperHalfPlane ↦ 1 / (z.val + I))
      (comap Subtype.val (cobounded ℂ)) (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using
      (tendsto_inv₀_cobounded.comp (tendsto_add_const_cobounded I)).comp tendsto_comap
  exact hinv.congr fun _ ↦ rfl

/-- Separating witness in $\mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+) \setminus
\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)$: the bounded holomorphic exponential
$z \mapsto \exp(i z)$. -/
noncomputable def expIMulContBoundary : HalfPlaneContBoundaryAlg :=
  DomainAlg.of UpperHalfPlane.upperHalfPlaneSet (g := fun z : ℂ ↦ Complex.exp (I * z))
    (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    ((Complex.differentiable_exp.comp (differentiable_id.const_mul I)).differentiableOn)
    (C := 1) fun z hz ↦ by
      rw [← closedUpperHalfPlane_def] at hz
      rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im]
      rw [Real.exp_le_one_iff]
      linarith [mem_closedUpperHalfPlane_iff.mp hz]

@[simp, grind =]
lemma expIMulContBoundary_apply (z : closedUpperHalfPlane) :
    expIMulContBoundary.val z = Complex.exp (I * z.val) := by rfl

/-- Negative witness: `Complex.expIMulContBoundary` does not belong to
$\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)$ because $x \mapsto \exp(i x)$ oscillates on
$\mathbb{R}$. -/
theorem expIMul_notMem_halfPlaneVanishingAlg :
    expIMulContBoundary ∉ HalfPlaneVanishingAlg := by
  rw [mem_halfPlaneVanishingAlg_iff_tendsto_ofReal]
  rintro ⟨L, hL⟩
  have h2pi : Tendsto (fun n : ℕ ↦ (2 * Real.pi * (n : ℝ) : ℝ)) atTop (cobounded ℝ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_atTop.mpr fun R ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (R / (2 * Real.pi))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hlt := (div_lt_iff₀ Real.two_pi_pos).mp (hN.trans_le (Nat.cast_le.mpr hn))
    linarith
  have hpi : Tendsto (fun n : ℕ ↦ (2 * Real.pi * (n : ℝ) + Real.pi : ℝ)) atTop (cobounded ℝ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_atTop.mpr fun R ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (R / (2 * Real.pi))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hlt := (div_lt_iff₀ Real.two_pi_pos).mp (hN.trans_le (Nat.cast_le.mpr hn))
    linarith [Real.pi_pos]
  have hL1 : (1 : ℂ) = L := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun n ↦ by
      simp only [Function.comp_apply, expIMulContBoundary_apply, coe_ofRealClosedUHP]
      rw [show I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) = (n : ℕ) * (2 * Real.pi * I) by
          push_cast; ring,
        Complex.exp_nat_mul_two_pi_mul_I])
    (hL.comp h2pi |>.congr fun n ↦ rfl)
  have hLm1 : (-1 : ℂ) = L := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun n ↦ by
      simp only [Function.comp_apply, expIMulContBoundary_apply, coe_ofRealClosedUHP]
      rw [show I * ((2 * Real.pi * (n : ℝ) + Real.pi : ℝ) : ℂ) =
          (n : ℕ) * (2 * Real.pi * I) + Real.pi * I by push_cast; ring,
        Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I])
    (hL.comp hpi |>.congr fun n ↦ rfl)
  have h1m1 : (1 : ℂ) = -1 := hL1.trans hLm1.symm
  norm_num at h1m1

private lemma memHalfPlaneRadial_expNegIDiv :
    MemHalfPlaneRadial (fun z : closedUpperHalfPlane ↦
      if z.val = 0 then 0 else Complex.exp (-I / z.val)) := by
  refine ⟨memℓp_infty ⟨1, ?_⟩, ?_, fun x ↦ ?_⟩
  · rintro _ ⟨z, rfl⟩
    by_cases hz0 : z.val = 0
    · simp [hz0]
    · simp only [hz0, ↓reduceIte, Complex.norm_exp, Real.exp_le_one_iff]
      have hre : (-I / z.val).re = -z.val.im / Complex.normSq z.val := by
        rw [Complex.div_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
        ring
      rw [hre]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
          (mem_closedUpperHalfPlane_iff.mp z.property))
        (Complex.normSq_nonneg z.val)
  · have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp (-I / z))
        UpperHalfPlane.upperHalfPlaneSet := fun z (hz : 0 < z.im) ↦ by
      have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
      have hdiv : DifferentiableAt ℂ (fun w : ℂ ↦ -I / w) z :=
        (differentiableAt_const (-I)).div differentiableAt_id hz0
      exact hdiv.cexp.differentiableWithinAt
    refine hdiff.congr fun z hz ↦ ?_
    have hz0 : z ≠ 0 := fun h ↦ by
      have him : 0 < z.im := hz
      simp [h] at him
    rw [uhpZeroExtend_of_mem _ (upperHalfPlaneSet_subset_closedUpperHalfPlane hz)]
    simp [hz0]
  · by_cases hx0 : x = 0
    · subst hx0
      simp only [coe_ofRealClosedUHP, Complex.ofReal_zero, ↓reduceIte]
      have hzero : Tendsto (fun t : ℝ ↦ Real.exp (-1 / t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hneg : Tendsto (fun t : ℝ ↦ -t⁻¹) (𝓝[>] (0 : ℝ)) atBot :=
          tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero
        refine (Real.tendsto_exp_atBot.comp hneg).congr fun t ↦ ?_
        simp [neg_div, one_div]
      have hlimC : Tendsto (fun t : ℝ ↦ (Real.exp (-1 / t) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [Function.comp_def, Complex.ofReal_zero] using
          (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hzero
      refine hlimC.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hne : (0 : ℂ) + (t : ℂ) * I ≠ 0 := fun h ↦ by
        have := congrArg Complex.im h
        simp at this
        linarith
      simp only [ht, ↓reduceDIte, coe_shiftClosedUHP, coe_ofRealClosedUHP, Complex.ofReal_zero,
        zero_add]
      have hne' : (t : ℂ) * I ≠ 0 := by simpa using hne
      rw [ite_eq_right hne']
      have harg : -I / ((t : ℂ) * I) = ((-1 / t : ℝ) : ℂ) := by
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
        push_cast
        field_simp
      rw [harg, Complex.ofReal_exp]
    · have hne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
      have hlim_z : Tendsto (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
        simpa using tendsto_const_nhds.add
          (((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds).mul_const I)
      have hcont : ContinuousAt (fun z : ℂ ↦ Complex.exp (-I / z)) (x : ℂ) :=
        (continuousAt_const.div continuousAt_id hne).cexp
      have hcomp : Tendsto (fun t : ℝ ↦ Complex.exp (-I / ((x : ℂ) + (t : ℂ) * I)))
          (𝓝[>] (0 : ℝ)) (𝓝 (if (x : ℂ) = 0 then 0 else Complex.exp (-I / (x : ℂ)))) := by
        simpa only [Function.comp_def, ite_eq_right hne] using hcont.tendsto.comp hlim_z
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hzne : (x : ℂ) + (t : ℂ) * I ≠ 0 := fun h ↦ by
        have := congrArg Complex.im h
        simp at this
        linarith
      simp [ht, hzne]

/-- Separating witness in $H^\infty_{\mathrm{r}}(\mathbb{C}_+) \setminus
\mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+)$: the radial singular-inner function
$z \mapsto \exp(-i/z)$ extended by $0$ at $z = 0$. -/
noncomputable def expNegIDivRadial : HalfPlaneRadialAlg :=
  HalfPlaneRadialAlg.of memHalfPlaneRadial_expNegIDiv

@[simp, grind =]
lemma expNegIDivRadial_apply (z : closedUpperHalfPlane) :
    expNegIDivRadial.val z = if z.val = 0 then 0 else Complex.exp (-I / z.val) := by rfl

/-- Negative witness: `Complex.expNegIDivRadial` does not lie in the image of
$\mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+)$ inside $H^\infty_{\mathrm{r}}(\mathbb{C}_+)$. -/
theorem expNegIDiv_notMem_range_toHalfPlaneRadialAlg :
    expNegIDivRadial ∉ Set.range HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg := by
  rintro ⟨f, hf⟩
  have hseq : Tendsto (fun n : ℕ ↦ (1 / (2 * Real.pi * ((n : ℝ) + 1)) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop Real.two_pi_pos)
  have hcont : Tendsto (fun n : ℕ ↦
      f.val (ofRealClosedUHP (1 / (2 * Real.pi * ((n : ℝ) + 1))))) atTop
      (𝓝 (f.val (ofRealClosedUHP 0))) :=
    ((f.val.continuous.comp continuous_ofRealClosedUHP).tendsto 0).comp hseq
  have hf_eq (z : closedUpperHalfPlane) :
      f.val z = expNegIDivRadial.val z :=
    congrArg (fun u : HalfPlaneRadialAlg ↦ u.val z) hf
  have h0 : f.val (ofRealClosedUHP 0) = 0 := by simp [hf_eq]
  have h1 : ∀ n : ℕ, f.val (ofRealClosedUHP (1 / (2 * Real.pi * ((n : ℝ) + 1)))) = 1 := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / (2 * Real.pi * ((n : ℝ) + 1)) := by positivity
    have hne : ((1 / (2 * Real.pi * ((n : ℝ) + 1)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [hf_eq, expNegIDivRadial_apply, coe_ofRealClosedUHP, ite_eq_right hne]
    have harg : -I / ((1 / (2 * Real.pi * ((n : ℝ) + 1)) : ℝ) : ℂ) =
        -((n + 1 : ℕ) * (2 * Real.pi * I)) := by
      push_cast; field_simp
    rw [harg, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one]
  simp_rw [h1, h0] at hcont
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hcont)

/-- Negative witness in $C_b(\overline{\mathbb{C}_+}, \mathbb{C}) \setminus
H^\infty_{\mathrm{r}}(\mathbb{C}_+)$: the conjugate $z \mapsto \overline{(z + i)^{-1}}$ is
bounded and continuous on `Complex.closedUpperHalfPlane`, yet not in
`Complex.HalfPlaneRadialAlg`. -/
theorem conjInvAddI_notMem_halfPlaneRadialAlg :
    ¬ MemHalfPlaneRadial (fun z : closedUpperHalfPlane ↦ star (1 / (z.val + I))) := by
  intro hmem
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ star (1 / (z + I)))
      UpperHalfPlane.upperHalfPlaneSet := by
    refine hmem.differentiableOn.congr fun z hz ↦ ?_
    rw [uhpZeroExtend_of_mem _ (upperHalfPlaneSet_subset_closedUpperHalfPlane hz)]
  have hI : I ∈ UpperHalfPlane.upperHalfPlaneSet := by change (0 : ℝ) < I.im; simp
  have hdiff_at : DifferentiableAt ℂ (fun z : ℂ ↦ star (1 / (z + I))) I :=
    hdiff.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hI)
  have hne : star (1 / (I + I)) ≠ 0 := by simp [show I + I = 2 * I by ring]
  have hinv_diff : DifferentiableAt ℂ (fun z : ℂ ↦ (star (1 / (z + I)))⁻¹) I :=
    hdiff_at.inv hne
  have hstar_add : DifferentiableAt ℂ (fun z : ℂ ↦ star z - I) I := by
    refine hinv_diff.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [one_div, star_inv₀, inv_inv, star_add, Complex.star_def, Complex.conj_I, sub_eq_add_neg]
  have hconj : DifferentiableAt ℂ (fun z : ℂ ↦ star z) I :=
    (hstar_add.add (differentiableAt_const I)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (sub_add_cancel (star z) I).symm)
  have huniq := (hconj.hasFDerivAt.restrictScalars ℝ).unique
    (Complex.conjCLE.hasFDerivAt (x := I))
  have h1 : fderiv ℂ (fun w : ℂ ↦ star w) I 1 = 1 := by
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) huniq
  have hI_val : fderiv ℂ (fun w : ℂ ↦ star w) I I = -I := by
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L I) huniq
  have hlin : fderiv ℂ (fun w : ℂ ↦ star w) I I = I := by
    calc fderiv ℂ (fun w : ℂ ↦ star w) I I
        = fderiv ℂ (fun w : ℂ ↦ star w) I (I • (1 : ℂ)) := by simp
      _ = I • fderiv ℂ (fun w : ℂ ↦ star w) I 1 := map_smul _ I 1
      _ = I := by rw [h1, smul_eq_mul, mul_one]
  have hcontra : I = -I := hlin.symm.trans hI_val
  have h2 : (2 : ℂ) * I = 0 := by linear_combination hcontra
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero h2

end Witnesses

end Complex
