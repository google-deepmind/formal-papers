module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Submersion
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Isotropic
public import TauCeti.Geometry.Symplectic.Lagrangian.Exact
public import TauCeti.Geometry.Symplectic.Liouville.Radial.Action
public import TauCeti.Geometry.Symplectic.Liouville.Radial.Basic
public import TauCeti.Geometry.Symplectic.Manifold.TwistedProd
public import TauCeti.Geometry.Symplectic.Standard.Compatible

import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Symplectic.Lagrangian.CanonicalTransformation
import TauCeti.Geometry.Symplectic.Lagrangian.Presymplectic
import TauCeti.Geometry.Symplectic.Manifold.Descent

/-!
# Coisotropic Reduction and Lagrangian Correspondences

Let `(M, σ)` and `(Q, η)` be finite-dimensional boundaryless manifolds carrying fiberwise
nondegenerate smooth two-forms, and let `C` be a manifold equipped with a coisotropic immersion
`i : C → M` and a smooth submersion `p : C → Q` satisfying `p^* η = i^* σ`. Pointwise,
`ker (i^* σ)_z = ker dp_z`, so the coisotropic kernel-rank identity
`dim ker (i^* σ)_z + dim C = dim M` and rank-nullity for `dp_z` yield
`dim M + dim Q = 2 dim C`. Since `(i, p)^* (pr₁^* σ - pr₂^* η) = i^* σ - p^* η = 0`, the map
`z ↦ (i z, p z)` is an isotropic immersion of half the ambient dimension, hence a Lagrangian
immersion (and a Lagrangian embedding whenever `i` or `(i, p)` is a topological embedding) into
both `(M × Q, pr₁^* σ - pr₂^* η)` and `(M × Q, pr₂^* η - pr₁^* σ)`.

When `σ` is symplectic, `i` is a coisotropic embedding, and `p : C → Q` is a surjective smooth
submersion along which `i^* σ` is basic (automatic when fibers of `p` are preconnected) with
fiberwise kernel matching `ker dp_z`, the unique descended symplectic form `η` on `Q` makes
`z ↦ (i z, p z)` a Lagrangian embedding into `(M × Q, σ ⊖ η)`.

## Main declarations

- Negation invariance for isotropic, coisotropic, and Lagrangian maps, immersions, and embeddings.
- Coisotropic reduction correspondences into `(M × Q, σ ⊖ η)` and `-(σ ⊖ η)`.
- Specialization to `SmoothForm.descendedForm` and `existsUnique_isSymplectic_mpullback_eq`.
- Concrete finite-dimensional hyperplane reduction witness `(ℝ × ℝ) × ℝ ↪ (ℝ × ℝ)² → ℝ × ℝ`.
- `PaperLib.Symplectic.isIsotropicEmbedding_iff_mpullback_eq_zero`,
  `PaperLib.Symplectic.isLagrangianEmbedding_iff_mpullback_eq_zero_and_finrank`, and
  `PaperLib.Symplectic.IsExactLagrangianEmbedding`: pullback, dimension, and exactness
  characterizations of smooth isotropic and Lagrangian embeddings.
- `PaperLib.Symplectic.existsUnique_coisotropicReduction_of_isPreconnected_fiber`: unique
  coisotropic reduction and Lagrangian correspondence along preconnected fibers (via
  `TauCeti.SmoothTwoForm.existsUnique_isSymplectic_mpullback_eq_of_isPreconnected`).
- `PaperLib.Symplectic.realAxisR2`, `PaperLib.Symplectic.isExactLagrangianEmbedding_realAxisR2`,
  and `PaperLib.Symplectic.not_isLagrangianEmbedding_hyperplaneIncl`: exact Lagrangian and
  non-Lagrangian coisotropic witnesses.

## References

- A. Weinstein, *Symplectic categories*, Port. Math. 67 (2010), Section 3.
- A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 23.
- J. Marsden and A. Weinstein, *Reduction of symplectic manifolds with symmetry*, Rep. Math. Phys.
  5 (1974), 121–130.
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, Oxford Univ. Press, 1995/2017.
* Alex S. Arvanitakis, *Topological defects as lagrangian correspondences*, arXiv:2301.04143
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Function Manifold Module
open scoped ContDiff Manifold

namespace SmoothTwoForm.IsNondegenerate

open TauCeti

section Negation

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
  {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {f : N → M}

private theorem neg_iff_of_smul {P : ∀ {τ : SmoothTwoForm I M}, τ.IsNondegenerate → Prop}
    (hsmul : P (hσ.smul (-1) (by norm_num)) ↔ P hσ) : P hσ.neg ↔ P hσ := by
  have h : ∀ (τ : SmoothTwoForm I M) (hτ : τ.IsNondegenerate),
      τ = (-1 : ℝ) • σ → (P hτ ↔ P hσ) := by rintro _ hτ rfl; exact hsmul
  exact h (-σ) hσ.neg (neg_one_smul ℝ σ).symm

/-- Negating a nondegenerate two-form preserves and reflects isotropic maps. -/
@[scoped simp] theorem isIsotropicMap_neg_iff :
    hσ.neg.IsIsotropicMap J f ↔ hσ.IsIsotropicMap J f :=
  neg_iff_of_smul hσ (P := fun h ↦ h.IsIsotropicMap J f)
    (hσ.isIsotropicMap_smul_iff (-1) (by norm_num))

/-- Negating a nondegenerate two-form preserves and reflects coisotropic maps. -/
@[scoped simp] theorem isCoisotropicMap_neg_iff :
    hσ.neg.IsCoisotropicMap J f ↔ hσ.IsCoisotropicMap J f :=
  neg_iff_of_smul hσ (P := fun h ↦ h.IsCoisotropicMap J f)
    (hσ.isCoisotropicMap_smul_iff (-1) (by norm_num))

/-- Negating a nondegenerate two-form preserves and reflects Lagrangian maps. -/
@[scoped simp] theorem isLagrangianMap_neg_iff :
    hσ.neg.IsLagrangianMap J f ↔ hσ.IsLagrangianMap J f :=
  neg_iff_of_smul hσ (P := fun h ↦ h.IsLagrangianMap J f)
    (hσ.isLagrangianMap_smul_iff (-1) (by norm_num))

/-- Negating a nondegenerate two-form preserves and reflects Lagrangian immersions. -/
@[scoped simp] theorem isLagrangianImmersion_neg_iff [FiniteDimensional ℝ E] :
    hσ.neg.IsLagrangianImmersion J f ↔ hσ.IsLagrangianImmersion J f :=
  neg_iff_of_smul hσ (P := fun h ↦ h.IsLagrangianImmersion J f)
    (hσ.isLagrangianImmersion_smul_iff (-1) (by norm_num))

/-- Negating a nondegenerate two-form preserves and reflects Lagrangian embeddings. -/
@[scoped simp] theorem isLagrangianEmbedding_neg_iff :
    hσ.neg.IsLagrangianEmbedding J f ↔ hσ.IsLagrangianEmbedding J f :=
  neg_iff_of_smul hσ (P := fun h ↦ h.IsLagrangianEmbedding J f)
    (hσ.isLagrangianEmbedding_smul_iff (-1) (by norm_num))

end Negation

section CoisotropicReduction

variable {E H M F H' Q E' H'' C : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E' H''} [TopologicalSpace C] [ChartedSpace H'' C] [IsManifold K ∞ C]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E']
  {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {η : SmoothTwoForm J Q}
  (hη : η.IsNondegenerate) {i : C → M} {p : C → Q}

private theorem two_mul_finrank_eq_of_coisotropic_mpullback_eq (hη : η.IsNondegenerate)
    {hi : ContMDiff K I ∞ i} (hC : hσ.IsCoisotropicMap K i) {hp : ContMDiff K J ∞ p}
    (hsurj : ∀ z, Function.Surjective (mfderiv K J p z))
    (hpi : SmoothForm.mpullback p hp η = SmoothForm.mpullback i hi σ)
    {z : C} (hz : Function.Injective (mfderiv K I i z)) :
    2 * finrank ℝ E' = finrank ℝ (E × F) := by
  have hcoiso := hC.finrank_ker_bilinFormAt_mpullback_add hi hz
  have hker_p :
      LinearMap.ker ((SmoothForm.mpullback p hp η).bilinFormAt z) = (mfderiv K J p z).ker := by
    rw [TauCeti.SmoothTwoForm.ker_bilinFormAt_mpullback hp η (hsurj z),
      TauCeti.SmoothTwoForm.isNondegenerate_iff_forall_ker_bilinFormAt_eq_bot.mp hη (p z),
      Submodule.comap_bot]
  have hker_eq :
      finrank ℝ (LinearMap.ker ((SmoothForm.mpullback i hi σ).bilinFormAt z)) =
        finrank ℝ (mfderiv K J p z).ker := by rw [← hker_p, hpi]
  have hrank := LinearMap.finrank_range_add_finrank_ker (mfderiv K J p z).toLinearMap
  have hrange : LinearMap.range (mfderiv K J p z).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (hsurj z)
  rw [hrange, finrank_top, finrank_tangentSpace, finrank_tangentSpace] at hrank
  have hprod : finrank ℝ (E × F) = finrank ℝ E + finrank ℝ F := Module.finrank_prod
  omega

/-- **Coisotropic reduction yields a Lagrangian map.** If `i : C → M` is coisotropic with
injective differentials, `p : C → Q` has surjective differentials, and `p^* η = i^* σ` for
nondegenerate two-forms `σ` and `η`, then `z ↦ (i z, p z)` is Lagrangian for `σ ⊖ η`. -/
theorem isLagrangianMap_coisotropicReduction (hi : ContMDiff K I ∞ i)
    (hinj : ∀ z, Function.Injective (mfderiv K I i z)) (hC : hσ.IsCoisotropicMap K i)
    (hp : ContMDiff K J ∞ p) (hsurj : ∀ z, Function.Surjective (mfderiv K J p z))
    (hpi : SmoothForm.mpullback p hp η = SmoothForm.mpullback i hi σ) :
    (hσ.twistedProd hη).IsLagrangianMap K (fun z ↦ (i z, p z)) := by
  by_cases hCne : Nonempty C
  · obtain ⟨z₀⟩ := hCne
    have hiso : (hσ.twistedProd hη).IsIsotropicMap K (fun z ↦ (i z, p z)) :=
      (TauCeti.SmoothTwoForm.IsNondegenerate.isIsotropicMap_prodMk_iff hσ hη hi hp).mpr hpi.symm
    have hinj_prod :
        ∀ z, Function.Injective (mfderiv K (I.prod J) (fun w ↦ (i w, p w)) z) := by
      intro z u v huv
      rw [mfderiv_prodMk (hi.mdifferentiableAt (by simp))
        (hp.mdifferentiableAt (by simp))] at huv
      exact hinj z congr(($huv).1)
    exact hiso.isLagrangianMap_of_finrank hinj_prod
      (two_mul_finrank_eq_of_coisotropic_mpullback_eq hσ hη hC hsurj hpi (hinj z₀))
  · rw [not_nonempty_iff] at hCne
    rw [TauCeti.SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall]
    intro z; exact (hCne.false z).elim

/-- **Coisotropic reduction yields a Lagrangian immersion.** Under the hypotheses of
`isLagrangianMap_coisotropicReduction` for boundaryless manifolds and nonempty `C`,
`z ↦ (i z, p z)` is a Lagrangian immersion into `(M × Q, σ ⊖ η)`. -/
theorem isLagrangianImmersion_coisotropicReduction
    [I.Boundaryless] [J.Boundaryless] [K.Boundaryless] [Nonempty C]
    (hi : ContMDiff K I ∞ i) (himm : IsImmersion K I ∞ i) (hC : hσ.IsCoisotropicMap K i)
    (hp : ContMDiff K J ∞ p) (hsurj : ∀ z, Function.Surjective (mfderiv K J p z))
    (hpi : SmoothForm.mpullback p hp η = SmoothForm.mpullback i hi σ) :
    (hσ.twistedProd hη).IsLagrangianImmersion K (fun z ↦ (i z, p z)) :=
  ⟨himm.prodMk hp (by simp),
    (TauCeti.SmoothTwoForm.IsNondegenerate.isIsotropicMap_prodMk_iff hσ hη hi hp).mpr hpi.symm,
    two_mul_finrank_eq_of_coisotropic_mpullback_eq hσ hη hC hsurj hpi
      (himm.mfderiv_injective (by simp) (Classical.arbitrary C))⟩

/-- **Coisotropic reduction yields a Lagrangian embedding from a product embedding.** Under the
hypotheses of `isLagrangianImmersion_coisotropicReduction` without assuming `Nonempty C`, if
`z ↦ (i z, p z)` is a topological embedding then it is a Lagrangian embedding into `σ ⊖ η`. -/
theorem isLagrangianEmbedding_prodMk_coisotropic
    [I.Boundaryless] [J.Boundaryless] [K.Boundaryless]
    (hi : ContMDiff K I ∞ i) (himm : IsImmersion K I ∞ i) (hC : hσ.IsCoisotropicMap K i)
    (hp : ContMDiff K J ∞ p) (hsurj : ∀ z, Function.Surjective (mfderiv K J p z))
    (hpi : SmoothForm.mpullback p hp η = SmoothForm.mpullback i hi σ)
    (hemb : Topology.IsEmbedding (fun z ↦ (i z, p z))) :
    (hσ.twistedProd hη).IsLagrangianEmbedding K (fun z ↦ (i z, p z)) :=
  ⟨himm.prodMk hp (by simp), hemb, isLagrangianMap_coisotropicReduction hσ hη hi
    (himm.mfderiv_injective (by simp)) hC hp hsurj hpi⟩

/-- **Coisotropic reduction yields a Lagrangian correspondence.** When `i : C → M` is a smooth
coisotropic embedding, `p : C → Q` has surjective differentials, and `p^* η = i^* σ`, the map
`z ↦ (i z, p z)` is a Lagrangian embedding into `(M × Q, σ ⊖ η)`. -/
theorem isLagrangianEmbedding_coisotropicReduction
    [I.Boundaryless] [J.Boundaryless] [K.Boundaryless]
    (hi : ContMDiff K I ∞ i) (himm : IsImmersion K I ∞ i) (hi_emb : Topology.IsEmbedding i)
    (hC : hσ.IsCoisotropicMap K i) (hp : ContMDiff K J ∞ p)
    (hsurj : ∀ z, Function.Surjective (mfderiv K J p z))
    (hpi : SmoothForm.mpullback p hp η = SmoothForm.mpullback i hi σ) :
    (hσ.twistedProd hη).IsLagrangianEmbedding K (fun z ↦ (i z, p z)) :=
  isLagrangianEmbedding_prodMk_coisotropic hσ hη hi himm hC hp hsurj hpi
    (Topology.IsEmbedding.of_comp (hi_emb.continuous.prodMk hp.continuous) continuous_fst hi_emb)

/-- Negated-form variant of `isLagrangianMap_coisotropicReduction`, for `pr₂^* η - pr₁^* σ`. -/
theorem isLagrangianMap_neg_coisotropic (hi : ContMDiff K I ∞ i)
    (hinj : ∀ z, Function.Injective (mfderiv K I i z)) (hC : hσ.IsCoisotropicMap K i)
    (hp : ContMDiff K J ∞ p) (hsurj : ∀ z, Function.Surjective (mfderiv K J p z))
    (hpi : SmoothForm.mpullback p hp η = SmoothForm.mpullback i hi σ) :
    (hσ.twistedProd hη).neg.IsLagrangianMap K (fun z ↦ (i z, p z)) :=
  (isLagrangianMap_neg_iff (hσ.twistedProd hη)).mpr
    (isLagrangianMap_coisotropicReduction hσ hη hi hinj hC hp hsurj hpi)

/-- Negated-form variant of `isLagrangianImmersion_coisotropicReduction`, for
`pr₂^* η - pr₁^* σ`. -/
theorem isLagrangianImmersion_neg_coisotropic
    [I.Boundaryless] [J.Boundaryless] [K.Boundaryless] [Nonempty C]
    (hi : ContMDiff K I ∞ i) (himm : IsImmersion K I ∞ i) (hC : hσ.IsCoisotropicMap K i)
    (hp : ContMDiff K J ∞ p) (hsurj : ∀ z, Function.Surjective (mfderiv K J p z))
    (hpi : SmoothForm.mpullback p hp η = SmoothForm.mpullback i hi σ) :
    (hσ.twistedProd hη).neg.IsLagrangianImmersion K (fun z ↦ (i z, p z)) :=
  (isLagrangianImmersion_neg_iff (hσ.twistedProd hη)).mpr
    (isLagrangianImmersion_coisotropicReduction hσ hη hi himm hC hp hsurj hpi)

/-- Negated-form variant of `isLagrangianEmbedding_coisotropicReduction`, for
`pr₂^* η - pr₁^* σ`. -/
theorem isLagrangianEmbedding_neg_coisotropic
    [I.Boundaryless] [J.Boundaryless] [K.Boundaryless]
    (hi : ContMDiff K I ∞ i) (himm : IsImmersion K I ∞ i) (hi_emb : Topology.IsEmbedding i)
    (hC : hσ.IsCoisotropicMap K i) (hp : ContMDiff K J ∞ p)
    (hsurj : ∀ z, Function.Surjective (mfderiv K J p z))
    (hpi : SmoothForm.mpullback p hp η = SmoothForm.mpullback i hi σ) :
    (hσ.twistedProd hη).neg.IsLagrangianEmbedding K (fun z ↦ (i z, p z)) :=
  (isLagrangianEmbedding_neg_iff (hσ.twistedProd hη)).mpr
    (isLagrangianEmbedding_coisotropicReduction hσ hη hi himm hi_emb hC hp hsurj hpi)

end CoisotropicReduction

end SmoothTwoForm.IsNondegenerate

namespace SmoothTwoForm.IsSymplectic

open TauCeti

section DescentReduction

variable {E H M F H' Q E' H'' C : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E' H''} [TopologicalSpace C] [ChartedSpace H'' C] [IsManifold K ∞ C]
  {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {i : C → M} {p : C → Q}

include hσ

/-- The pullback of a symplectic form `σ` along `i : C → M` descends to a symplectic form on `Q`
along a surjective submersion `p : C → Q` when `i^* σ` is basic and has kernel `ker dp_z`. -/
theorem isSymplectic_descendedForm_coisotropic [K.Boundaryless] (hi : ContMDiff K I ∞ i)
    (hp : IsSubmersion K J ∞ p) (hsurj : Surjective p)
    (hbasic : RoughForm.IsBasic (V := ℝ) J p (SmoothForm.mpullback i hi σ).val)
    (hker : ∀ z, LinearMap.ker ((SmoothForm.mpullback i hi σ).bilinFormAt z) =
      (mfderiv K J p z).ker) :
    SmoothTwoForm.IsSymplectic
      (SmoothForm.descendedForm hp hsurj (SmoothForm.mpullback i hi σ) hbasic) :=
  TauCeti.SmoothTwoForm.isSymplectic_descendedForm_iff.mpr
    ⟨hσ.isClosed.mpullback i hi, hker⟩

/-- **Lagrangian correspondence of coisotropic descent.** For a coisotropic embedding `i : C → M`
into a symplectic manifold `(M, σ)` and a smooth quotient `p : C → Q` integrating `ker (i^* σ)`,
`z ↦ (i z, p z)` is a Lagrangian embedding into `(M × Q, σ ⊖ η)` for the descended form `η`. -/
theorem isLagrangianEmbedding_descendedForm
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E']
    [I.Boundaryless] [J.Boundaryless] [K.Boundaryless]
    (hC : hσ.isNondegenerate.IsCoisotropicEmbedding K i) (hp : IsSubmersion K J ∞ p)
    (hsurj : Surjective p) (hbasic : RoughForm.IsBasic (V := ℝ) J p
      (SmoothForm.mpullback i hC.isImmersion.contMDiff σ).val)
    (hker : ∀ z, LinearMap.ker
      ((SmoothForm.mpullback i hC.isImmersion.contMDiff σ).bilinFormAt z) =
      (mfderiv K J p z).ker) :
    (hσ.isNondegenerate.twistedProd
      (τ := SmoothForm.descendedForm hp hsurj
        (SmoothForm.mpullback i hC.isImmersion.contMDiff σ) hbasic)
      (isSymplectic_descendedForm_coisotropic hσ hC.isImmersion.contMDiff
        hp hsurj hbasic hker).isNondegenerate).IsLagrangianEmbedding K (fun z ↦ (i z, p z)) :=
  IsNondegenerate.isLagrangianEmbedding_coisotropicReduction hσ.isNondegenerate
    (isSymplectic_descendedForm_coisotropic hσ hC.isImmersion.contMDiff
      hp hsurj hbasic hker).isNondegenerate
    hC.isImmersion.contMDiff hC.isImmersion hC.isEmbedding hC.isCoisotropicMap
    hp.contMDiff (hp.surjective_mfderiv (by simp)) SmoothForm.mpullback_descendedForm

/-- **Lagrangian immersion of coisotropic descent.** When `C` is nonempty, `z ↦ (i z, p z)` is
also a Lagrangian immersion into `(M × Q, σ ⊖ η)`. -/
theorem isLagrangianImmersion_descendedForm
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E']
    [I.Boundaryless] [J.Boundaryless] [K.Boundaryless] [Nonempty C]
    (hC : hσ.isNondegenerate.IsCoisotropicEmbedding K i) (hp : IsSubmersion K J ∞ p)
    (hsurj : Surjective p) (hbasic : RoughForm.IsBasic (V := ℝ) J p
      (SmoothForm.mpullback i hC.isImmersion.contMDiff σ).val)
    (hker : ∀ z, LinearMap.ker
      ((SmoothForm.mpullback i hC.isImmersion.contMDiff σ).bilinFormAt z) =
      (mfderiv K J p z).ker) :
    (hσ.isNondegenerate.twistedProd
      (τ := SmoothForm.descendedForm hp hsurj
        (SmoothForm.mpullback i hC.isImmersion.contMDiff σ) hbasic)
      (isSymplectic_descendedForm_coisotropic hσ hC.isImmersion.contMDiff
        hp hsurj hbasic hker).isNondegenerate).IsLagrangianImmersion K (fun z ↦ (i z, p z)) :=
  (isLagrangianEmbedding_descendedForm hσ hC hp hsurj hbasic hker).isLagrangianImmersion

/-- **Unique symplectic reduction and Lagrangian correspondence.** There exists a unique
symplectic two-form `η` on `Q` with `p^* η = i^* σ`, and for this reduced form both `σ ⊖ η` is
symplectic and `z ↦ (i z, p z)` is a Lagrangian embedding. -/
theorem existsUnique_coisotropicReduction
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E']
    [I.Boundaryless] [J.Boundaryless] [K.Boundaryless]
    (hC : hσ.isNondegenerate.IsCoisotropicEmbedding K i) (hp : IsSubmersion K J ∞ p)
    (hsurj : Surjective p) (hbasic : RoughForm.IsBasic (V := ℝ) J p
      (SmoothForm.mpullback i hC.isImmersion.contMDiff σ).val)
    (hker : ∀ z, LinearMap.ker
      ((SmoothForm.mpullback i hC.isImmersion.contMDiff σ).bilinFormAt z) =
      (mfderiv K J p z).ker) :
    ∃! η : SmoothTwoForm J Q,
      ∃ hη : η.IsSymplectic,
        SmoothForm.mpullback p hp.contMDiff η =
          SmoothForm.mpullback i hC.isImmersion.contMDiff σ ∧
        SmoothTwoForm.IsSymplectic (σ.twistedProd η) ∧
        (hσ.isNondegenerate.twistedProd hη.isNondegenerate).IsLagrangianEmbedding
          K (fun z ↦ (i z, p z)) := by
  obtain ⟨η, ⟨hη, hpi⟩, huniq⟩ :=
    TauCeti.SmoothTwoForm.existsUnique_isSymplectic_mpullback_eq hp hsurj
      (hσ.isClosed.mpullback i hC.isImmersion.contMDiff) hbasic hker
  refine ⟨η, ⟨hη, hpi, hσ.twistedProd hη, ?_⟩, fun η' ⟨hη', hpi', _⟩ ↦ huniq η' ⟨hη', hpi'⟩⟩
  exact IsNondegenerate.isLagrangianEmbedding_coisotropicReduction hσ.isNondegenerate
    hη.isNondegenerate hC.isImmersion.contMDiff hC.isImmersion hC.isEmbedding hC.isCoisotropicMap
    hp.contMDiff (hp.surjective_mfderiv (by simp)) hpi

end DescentReduction

end SmoothTwoForm.IsSymplectic

namespace SymplecticGeometry

open TauCeti

/-- Reduced symplectic two-form `ω₀` on `ℝ × ℝ`. -/
@[expose] def hyperplaneReducedForm : SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  (stdSymplecticForm (V := ℝ)).constSmooth

/-- Definitional formula for `SymplecticGeometry.hyperplaneReducedForm`. -/
theorem hyperplaneReducedForm_def :
    hyperplaneReducedForm = (stdSymplecticForm (V := ℝ)).constSmooth := rfl

/-- Ambient symplectic two-form `ω₀ ⊕ ω₀` on `(ℝ × ℝ) × (ℝ × ℝ)`. -/
@[expose] def hyperplaneAmbientForm :
    SmoothTwoForm (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ((ℝ × ℝ) × (ℝ × ℝ)) :=
  hyperplaneReducedForm.prod hyperplaneReducedForm

/-- Definitional formula for `SymplecticGeometry.hyperplaneAmbientForm`. -/
theorem hyperplaneAmbientForm_def :
    hyperplaneAmbientForm = hyperplaneReducedForm.prod hyperplaneReducedForm := rfl

/-- Inclusion `(x, t) ↦ (x, (t, 0))` of the coisotropic hyperplane `(ℝ × ℝ) × ℝ`. -/
@[expose] def hyperplaneIncl : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) :=
  Prod.map id (ContinuousLinearMap.inl ℝ ℝ ℝ)

/-- Definitional formula for `SymplecticGeometry.hyperplaneIncl`. -/
theorem hyperplaneIncl_def :
    hyperplaneIncl = Prod.map (id : ℝ × ℝ → ℝ × ℝ) (ContinuousLinearMap.inl ℝ ℝ ℝ) := rfl

/-- Pointwise evaluation of `SymplecticGeometry.hyperplaneIncl`. -/
@[simp, grind =] theorem hyperplaneIncl_apply (z : (ℝ × ℝ) × ℝ) :
    hyperplaneIncl z = (z.1, (z.2, 0)) := rfl

/-- Quotient projection `(ℝ × ℝ) × ℝ → ℝ × ℝ` onto the reduced symplectic plane. -/
@[expose] def hyperplaneProj : (ℝ × ℝ) × ℝ → ℝ × ℝ := Prod.fst

/-- Definitional formula for `SymplecticGeometry.hyperplaneProj`. -/
theorem hyperplaneProj_def : hyperplaneProj = (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) := rfl

/-- Pointwise evaluation of `SymplecticGeometry.hyperplaneProj`. -/
@[simp, grind =] theorem hyperplaneProj_apply (z : (ℝ × ℝ) × ℝ) : hyperplaneProj z = z.1 := rfl

/-- The reduced form `ω₀` on `ℝ × ℝ` is symplectic. -/
theorem isSymplectic_hyperplaneReducedForm : hyperplaneReducedForm.IsSymplectic :=
  SymplecticForm.isSymplectic_constSmooth _

/-- The ambient form `ω₀ ⊕ ω₀` on `(ℝ × ℝ) × (ℝ × ℝ)` is symplectic. -/
theorem isSymplectic_hyperplaneAmbientForm : hyperplaneAmbientForm.IsSymplectic :=
  isSymplectic_hyperplaneReducedForm.prod isSymplectic_hyperplaneReducedForm

private theorem isSmoothEmbedding_inl_real :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
  ⟨ContinuousLinearMap.HasLeftInverse.isImmersion ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, fun _ ↦ rfl⟩,
    Topology.IsEmbedding.of_comp
      (ContinuousLinearMap.inl ℝ ℝ ℝ).continuous continuous_fst Topology.IsEmbedding.id⟩

/-- The hyperplane inclusion `(x, t) ↦ (x, (t, 0))` is a smooth embedding. -/
theorem isSmoothEmbedding_hyperplaneIncl :
    Manifold.IsSmoothEmbedding (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ∞ hyperplaneIncl :=
  Manifold.IsSmoothEmbedding.id.prodMap isSmoothEmbedding_inl_real

private theorem isLagrangian_range_inl :
    (stdSymplecticForm (V := ℝ)).IsLagrangian
      (LinearMap.range (ContinuousLinearMap.inl ℝ ℝ ℝ).toLinearMap) := by
  rw [SymplecticForm.isLagrangian_iff]
  refine ⟨?_, ?_⟩
  · rw [SymplecticForm.isIsotropic_iff]; rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    simp [stdSymplecticForm_apply]
  · rw [SymplecticForm.isCoisotropic_iff]; rintro ⟨x, y⟩ hxy
    have hy : y = 0 := by
      simpa [stdSymplecticForm_apply] using
        (SymplecticForm.mem_orthogonal_iff.mp hxy) (1, 0) ⟨1, rfl⟩
    exact ⟨x, Prod.ext rfl hy.symm⟩

private theorem isCoisotropicMap_id_reduced :
    isSymplectic_hyperplaneReducedForm.isNondegenerate.IsCoisotropicMap
      𝓘(ℝ, ℝ × ℝ) (id : ℝ × ℝ → ℝ × ℝ) := by
  rw [SmoothTwoForm.IsNondegenerate.isCoisotropicMap_iff]; intro x
  rw [SymplecticForm.isCoisotropic_iff]; intro v _
  exact ⟨v, by simp only [ContinuousLinearMap.coe_coe, mfderiv_id, ContinuousLinearMap.id_apply]⟩

private theorem isCoisotropicMap_inl_reduced :
    isSymplectic_hyperplaneReducedForm.isNondegenerate.IsCoisotropicMap
      𝓘(ℝ, ℝ) (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
  ((SymplecticForm.isLagrangianMap_continuousLinearMap_iff (stdSymplecticForm (V := ℝ))
    (ContinuousLinearMap.inl ℝ ℝ ℝ)).mpr isLagrangian_range_inl).isCoisotropicMap

private theorem mpullback_inl_reduced_eq_zero :
    SmoothForm.mpullback (ContinuousLinearMap.inl ℝ ℝ ℝ)
      (ContinuousLinearMap.inl ℝ ℝ ℝ).contMDiff hyperplaneReducedForm = 0 := by
  rw [← isSymplectic_hyperplaneReducedForm.isNondegenerate.isIsotropicMap_iff_mpullback_eq_zero]
  exact ((SymplecticForm.isLagrangianMap_continuousLinearMap_iff (stdSymplecticForm (V := ℝ))
    (ContinuousLinearMap.inl ℝ ℝ ℝ)).mpr isLagrangian_range_inl).isIsotropicMap

/-- The hyperplane inclusion `(x, t) ↦ (x, (t, 0))` is a coisotropic embedding into
`((ℝ × ℝ) × (ℝ × ℝ), ω₀ ⊕ ω₀)`. -/
theorem isCoisotropicEmbedding_hyperplaneIncl :
    isSymplectic_hyperplaneAmbientForm.isNondegenerate.IsCoisotropicEmbedding
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) hyperplaneIncl :=
  (SmoothTwoForm.IsNondegenerate.isCoisotropicEmbedding_iff_of_isSmoothEmbedding
    isSmoothEmbedding_hyperplaneIncl).mpr <|
    isCoisotropicMap_id_reduced.prodMap isCoisotropicMap_inl_reduced
      ((contMDiff_id (n := ∞)).mdifferentiable (by simp))
      (((ContinuousLinearMap.inl ℝ ℝ ℝ).contMDiff (n := ∞)).mdifferentiable (by simp))

/-- The quotient projection `(ℝ × ℝ) × ℝ → ℝ × ℝ` is a smooth submersion. -/
theorem isSubmersion_hyperplaneProj :
    IsSubmersion (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ hyperplaneProj :=
  Manifold.isSubmersion_fst

/-- On `(ℝ × ℝ) × ℝ`, `hyperplaneProj^* ω₀ = hyperplaneIncl^* (ω₀ ⊕ ω₀)`. -/
theorem mpullback_hyperplaneProj_eq_hyperplaneIncl :
    SmoothForm.mpullback hyperplaneProj isSubmersion_hyperplaneProj.contMDiff
        hyperplaneReducedForm =
      SmoothForm.mpullback hyperplaneIncl isSmoothEmbedding_hyperplaneIncl.contMDiff
        hyperplaneAmbientForm := by
  symm
  have hdef : hyperplaneAmbientForm =
      SmoothForm.mpullback Prod.fst contMDiff_fst hyperplaneReducedForm +
        SmoothForm.mpullback Prod.snd contMDiff_snd hyperplaneReducedForm := by
    rw [hyperplaneAmbientForm_def, SmoothTwoForm.prod_def]
  rw [hdef, map_add]
  have hfst : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (Prod.fst : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) := contMDiff_fst
  have hsnd_amb : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (Prod.snd : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) := contMDiff_snd
  have hsnd_hyp : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (Prod.snd : (ℝ × ℝ) × ℝ → ℝ) := contMDiff_snd
  have hinl_snd : SmoothForm.mpullback ((ContinuousLinearMap.inl ℝ ℝ ℝ) ∘ Prod.snd)
      ((ContinuousLinearMap.inl ℝ ℝ ℝ).contMDiff.comp hsnd_hyp) hyperplaneReducedForm = 0 := by
    rw [← SmoothForm.mpullback_mpullback Prod.snd (ContinuousLinearMap.inl ℝ ℝ ℝ) hsnd_hyp
      (ContinuousLinearMap.inl ℝ ℝ ℝ).contMDiff, mpullback_inl_reduced_eq_zero, map_zero]
  rw [SmoothForm.mpullback_mpullback hyperplaneIncl Prod.fst
      isSmoothEmbedding_hyperplaneIncl.contMDiff hfst,
    SmoothForm.mpullback_mpullback hyperplaneIncl Prod.snd
      isSmoothEmbedding_hyperplaneIncl.contMDiff hsnd_amb]
  have h2 : SmoothForm.mpullback (Prod.snd ∘ hyperplaneIncl)
      (hsnd_amb.comp isSmoothEmbedding_hyperplaneIncl.contMDiff) hyperplaneReducedForm = 0 := by
    simpa [show Prod.snd ∘ hyperplaneIncl = (ContinuousLinearMap.inl ℝ ℝ ℝ) ∘ Prod.snd from rfl]
      using hinl_snd
  rw [h2, add_zero]; rfl

/-- At every point of `(ℝ × ℝ) × ℝ`, the kernel of `hyperplaneIncl^* (ω₀ ⊕ ω₀)` equals
`ker d(hyperplaneProj)_z`. -/
theorem ker_bilinFormAt_mpullback_hyperplaneIncl (z : (ℝ × ℝ) × ℝ) :
    LinearMap.ker ((SmoothForm.mpullback hyperplaneIncl isSmoothEmbedding_hyperplaneIncl.contMDiff
        hyperplaneAmbientForm).bilinFormAt z) =
      (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) hyperplaneProj z).ker := by
  rw [← mpullback_hyperplaneProj_eq_hyperplaneIncl, SmoothTwoForm.ker_bilinFormAt_mpullback
    isSubmersion_hyperplaneProj.contMDiff hyperplaneReducedForm
    (isSubmersion_hyperplaneProj.surjective_mfderiv (by simp) z),
    SmoothTwoForm.isNondegenerate_iff_forall_ker_bilinFormAt_eq_bot.mp
      isSymplectic_hyperplaneReducedForm.isNondegenerate (hyperplaneProj z),
    Submodule.comap_bot]

/-- The pulled-back form on `(ℝ × ℝ) × ℝ` is basic for `hyperplaneProj`. -/
theorem isBasic_mpullback_hyperplaneIncl :
    RoughForm.IsBasic (V := ℝ) 𝓘(ℝ, ℝ × ℝ) hyperplaneProj
      (SmoothForm.mpullback hyperplaneIncl isSmoothEmbedding_hyperplaneIncl.contMDiff
        hyperplaneAmbientForm).val := by
  rw [← mpullback_hyperplaneProj_eq_hyperplaneIncl, SmoothForm.coe_mpullback]
  exact RoughForm.isBasic_mpullback hyperplaneReducedForm.val

/-- The descended symplectic form on `ℝ × ℝ` equals `hyperplaneReducedForm`. -/
theorem descendedForm_hyperplane_eq :
    SmoothForm.descendedForm (I := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ))
        (f := hyperplaneProj) isSubmersion_hyperplaneProj Prod.fst_surjective
        (SmoothForm.mpullback hyperplaneIncl isSmoothEmbedding_hyperplaneIncl.contMDiff
          hyperplaneAmbientForm) isBasic_mpullback_hyperplaneIncl =
      hyperplaneReducedForm :=
  (SmoothForm.eq_descendedForm_iff.mpr mpullback_hyperplaneProj_eq_hyperplaneIncl).symm

/-- The reduction correspondence `z ↦ (hyperplaneIncl z, hyperplaneProj z)` is a Lagrangian
embedding into `(((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ), (ω₀ ⊕ ω₀) ⊖ ω₀)`. -/
theorem isLagrangianEmbedding_hyperplaneCorrespondence :
    (isSymplectic_hyperplaneAmbientForm.isNondegenerate.twistedProd
      isSymplectic_hyperplaneReducedForm.isNondegenerate).IsLagrangianEmbedding
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (fun z ↦ (hyperplaneIncl z, hyperplaneProj z)) :=
  SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_coisotropicReduction
    isSymplectic_hyperplaneAmbientForm.isNondegenerate
    isSymplectic_hyperplaneReducedForm.isNondegenerate
    isSmoothEmbedding_hyperplaneIncl.contMDiff isSmoothEmbedding_hyperplaneIncl.isImmersion
    isSmoothEmbedding_hyperplaneIncl.isEmbedding
    isCoisotropicEmbedding_hyperplaneIncl.isCoisotropicMap
    isSubmersion_hyperplaneProj.contMDiff
    (isSubmersion_hyperplaneProj.surjective_mfderiv (by simp))
    mpullback_hyperplaneProj_eq_hyperplaneIncl

/-- The reduction correspondence `z ↦ (hyperplaneIncl z, hyperplaneProj z)` is a Lagrangian
immersion into `(((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ), (ω₀ ⊕ ω₀) ⊖ ω₀)`. -/
theorem isLagrangianImmersion_hyperplaneCorrespondence :
    (isSymplectic_hyperplaneAmbientForm.isNondegenerate.twistedProd
      isSymplectic_hyperplaneReducedForm.isNondegenerate).IsLagrangianImmersion
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (fun z ↦ (hyperplaneIncl z, hyperplaneProj z)) :=
  isLagrangianEmbedding_hyperplaneCorrespondence.isLagrangianImmersion

/-- The hyperplane correspondence is also a Lagrangian embedding for the negated twisted product
`pr₂^* ω₀ - pr₁^* (ω₀ ⊕ ω₀)`. -/
theorem isLagrangianEmbedding_neg_hyperplaneCorrespondence :
    (isSymplectic_hyperplaneAmbientForm.isNondegenerate.twistedProd
      isSymplectic_hyperplaneReducedForm.isNondegenerate).neg.IsLagrangianEmbedding
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (fun z ↦ (hyperplaneIncl z, hyperplaneProj z)) :=
  (SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_neg_iff _).mpr
    isLagrangianEmbedding_hyperplaneCorrespondence

/-- Direct instantiation of `isLagrangianEmbedding_descendedForm` on `(ℝ × ℝ) × ℝ` and
`hyperplaneProj`. -/
theorem isLagrangianEmbedding_descendedForm_hyperplane :
    (isSymplectic_hyperplaneAmbientForm.isNondegenerate.twistedProd
      (τ := SmoothForm.descendedForm isSubmersion_hyperplaneProj Prod.fst_surjective
        (SmoothForm.mpullback hyperplaneIncl
          isCoisotropicEmbedding_hyperplaneIncl.isImmersion.contMDiff hyperplaneAmbientForm)
        isBasic_mpullback_hyperplaneIncl)
      (SmoothTwoForm.IsSymplectic.isSymplectic_descendedForm_coisotropic
        isSymplectic_hyperplaneAmbientForm
        isCoisotropicEmbedding_hyperplaneIncl.isImmersion.contMDiff
        isSubmersion_hyperplaneProj Prod.fst_surjective
        isBasic_mpullback_hyperplaneIncl
        ker_bilinFormAt_mpullback_hyperplaneIncl).isNondegenerate).IsLagrangianEmbedding
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (fun z ↦ (hyperplaneIncl z, hyperplaneProj z)) :=
  SmoothTwoForm.IsSymplectic.isLagrangianEmbedding_descendedForm
    isSymplectic_hyperplaneAmbientForm
    isCoisotropicEmbedding_hyperplaneIncl isSubmersion_hyperplaneProj Prod.fst_surjective
    isBasic_mpullback_hyperplaneIncl ker_bilinFormAt_mpullback_hyperplaneIncl

end SymplecticGeometry

section CompatShims

open SmoothTwoForm.IsNondegenerate renaming
  isIsotropicMap_neg_iff → canonical_isIsotropicMap_neg_iff,
  isCoisotropicMap_neg_iff → canonical_isCoisotropicMap_neg_iff,
  isLagrangianMap_neg_iff → canonical_isLagrangianMap_neg_iff,
  isLagrangianImmersion_neg_iff → canonical_isLagrangianImmersion_neg_iff,
  isLagrangianEmbedding_neg_iff → canonical_isLagrangianEmbedding_neg_iff,
  isLagrangianMap_coisotropicReduction → canonical_isLagrangianMap_coisotropicReduction,
  isLagrangianImmersion_coisotropicReduction →
    canonical_isLagrangianImmersion_coisotropicReduction,
  isLagrangianEmbedding_prodMk_coisotropic →
    canonical_isLagrangianEmbedding_prodMk_coisotropic,
  isLagrangianEmbedding_coisotropicReduction →
    canonical_isLagrangianEmbedding_coisotropicReduction,
  isLagrangianMap_neg_coisotropic → canonical_isLagrangianMap_neg_coisotropic,
  isLagrangianImmersion_neg_coisotropic → canonical_isLagrangianImmersion_neg_coisotropic,
  isLagrangianEmbedding_neg_coisotropic → canonical_isLagrangianEmbedding_neg_coisotropic

namespace TauCeti.SmoothTwoForm.IsNondegenerate

section Negation

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
  {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {f : N → M}

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `SmoothTwoForm.IsNondegenerate.isIsotropicMap_neg_iff`. -/
theorem isIsotropicMap_neg_iff :
    hσ.neg.IsIsotropicMap J f ↔ hσ.IsIsotropicMap J f :=
  canonical_isIsotropicMap_neg_iff hσ

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `SmoothTwoForm.IsNondegenerate.isCoisotropicMap_neg_iff`. -/
theorem isCoisotropicMap_neg_iff :
    hσ.neg.IsCoisotropicMap J f ↔ hσ.IsCoisotropicMap J f :=
  canonical_isCoisotropicMap_neg_iff hσ

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `SmoothTwoForm.IsNondegenerate.isLagrangianMap_neg_iff`. -/
theorem isLagrangianMap_neg_iff :
    hσ.neg.IsLagrangianMap J f ↔ hσ.IsLagrangianMap J f :=
  canonical_isLagrangianMap_neg_iff hσ

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `SmoothTwoForm.IsNondegenerate.isLagrangianImmersion_neg_iff`. -/
theorem isLagrangianImmersion_neg_iff [FiniteDimensional ℝ E] :
    hσ.neg.IsLagrangianImmersion J f ↔ hσ.IsLagrangianImmersion J f :=
  canonical_isLagrangianImmersion_neg_iff hσ

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_neg_iff`. -/
theorem isLagrangianEmbedding_neg_iff :
    hσ.neg.IsLagrangianEmbedding J f ↔ hσ.IsLagrangianEmbedding J f :=
  canonical_isLagrangianEmbedding_neg_iff hσ

end Negation

section CoisotropicReduction

variable {E H M F H' Q E' H'' C : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E' H''} [TopologicalSpace C] [ChartedSpace H'' C] [IsManifold K ∞ C]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E']
  {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {η : SmoothTwoForm J Q}
  (hη : η.IsNondegenerate) {i : C → M} {p : C → Q}

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for
`SmoothTwoForm.IsNondegenerate.isLagrangianMap_coisotropicReduction`. -/
theorem isLagrangianMap_coisotropicReduction (hi : ContMDiff K I ∞ i)
    (hinj : ∀ z, Function.Injective (mfderiv K I i z)) (hC : hσ.IsCoisotropicMap K i)
    (hp : ContMDiff K J ∞ p) (hsurj : ∀ z, Function.Surjective (mfderiv K J p z))
    (hpi : SmoothForm.mpullback p hp η = SmoothForm.mpullback i hi σ) :
    (hσ.twistedProd hη).IsLagrangianMap K (fun z ↦ (i z, p z)) :=
  canonical_isLagrangianMap_coisotropicReduction hσ hη hi hinj hC hp hsurj hpi

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for
`SmoothTwoForm.IsNondegenerate.isLagrangianImmersion_coisotropicReduction`. -/
theorem isLagrangianImmersion_coisotropicReduction
    [I.Boundaryless] [J.Boundaryless] [K.Boundaryless] [Nonempty C]
    (hi : ContMDiff K I ∞ i) (himm : IsImmersion K I ∞ i) (hC : hσ.IsCoisotropicMap K i)
    (hp : ContMDiff K J ∞ p) (hsurj : ∀ z, Function.Surjective (mfderiv K J p z))
    (hpi : SmoothForm.mpullback p hp η = SmoothForm.mpullback i hi σ) :
    (hσ.twistedProd hη).IsLagrangianImmersion K (fun z ↦ (i z, p z)) :=
  canonical_isLagrangianImmersion_coisotropicReduction hσ hη hi himm hC hp hsurj hpi

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for
`SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_prodMk_coisotropic`. -/
theorem isLagrangianEmbedding_prodMk_coisotropic
    [I.Boundaryless] [J.Boundaryless] [K.Boundaryless]
    (hi : ContMDiff K I ∞ i) (himm : IsImmersion K I ∞ i) (hC : hσ.IsCoisotropicMap K i)
    (hp : ContMDiff K J ∞ p) (hsurj : ∀ z, Function.Surjective (mfderiv K J p z))
    (hpi : SmoothForm.mpullback p hp η = SmoothForm.mpullback i hi σ)
    (hemb : Topology.IsEmbedding (fun z ↦ (i z, p z))) :
    (hσ.twistedProd hη).IsLagrangianEmbedding K (fun z ↦ (i z, p z)) :=
  canonical_isLagrangianEmbedding_prodMk_coisotropic hσ hη hi himm hC hp hsurj hpi hemb

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for
`SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_coisotropicReduction`. -/
theorem isLagrangianEmbedding_coisotropicReduction
    [I.Boundaryless] [J.Boundaryless] [K.Boundaryless]
    (hi : ContMDiff K I ∞ i) (himm : IsImmersion K I ∞ i) (hi_emb : Topology.IsEmbedding i)
    (hC : hσ.IsCoisotropicMap K i) (hp : ContMDiff K J ∞ p)
    (hsurj : ∀ z, Function.Surjective (mfderiv K J p z))
    (hpi : SmoothForm.mpullback p hp η = SmoothForm.mpullback i hi σ) :
    (hσ.twistedProd hη).IsLagrangianEmbedding K (fun z ↦ (i z, p z)) :=
  canonical_isLagrangianEmbedding_coisotropicReduction hσ hη hi himm hi_emb hC hp hsurj hpi

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `SmoothTwoForm.IsNondegenerate.isLagrangianMap_neg_coisotropic`. -/
theorem isLagrangianMap_neg_coisotropic (hi : ContMDiff K I ∞ i)
    (hinj : ∀ z, Function.Injective (mfderiv K I i z)) (hC : hσ.IsCoisotropicMap K i)
    (hp : ContMDiff K J ∞ p) (hsurj : ∀ z, Function.Surjective (mfderiv K J p z))
    (hpi : SmoothForm.mpullback p hp η = SmoothForm.mpullback i hi σ) :
    (hσ.twistedProd hη).neg.IsLagrangianMap K (fun z ↦ (i z, p z)) :=
  canonical_isLagrangianMap_neg_coisotropic hσ hη hi hinj hC hp hsurj hpi

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for
`SmoothTwoForm.IsNondegenerate.isLagrangianImmersion_neg_coisotropic`. -/
theorem isLagrangianImmersion_neg_coisotropic
    [I.Boundaryless] [J.Boundaryless] [K.Boundaryless] [Nonempty C]
    (hi : ContMDiff K I ∞ i) (himm : IsImmersion K I ∞ i) (hC : hσ.IsCoisotropicMap K i)
    (hp : ContMDiff K J ∞ p) (hsurj : ∀ z, Function.Surjective (mfderiv K J p z))
    (hpi : SmoothForm.mpullback p hp η = SmoothForm.mpullback i hi σ) :
    (hσ.twistedProd hη).neg.IsLagrangianImmersion K (fun z ↦ (i z, p z)) :=
  canonical_isLagrangianImmersion_neg_coisotropic hσ hη hi himm hC hp hsurj hpi

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for
`SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_neg_coisotropic`. -/
theorem isLagrangianEmbedding_neg_coisotropic
    [I.Boundaryless] [J.Boundaryless] [K.Boundaryless]
    (hi : ContMDiff K I ∞ i) (himm : IsImmersion K I ∞ i) (hi_emb : Topology.IsEmbedding i)
    (hC : hσ.IsCoisotropicMap K i) (hp : ContMDiff K J ∞ p)
    (hsurj : ∀ z, Function.Surjective (mfderiv K J p z))
    (hpi : SmoothForm.mpullback p hp η = SmoothForm.mpullback i hi σ) :
    (hσ.twistedProd hη).neg.IsLagrangianEmbedding K (fun z ↦ (i z, p z)) :=
  canonical_isLagrangianEmbedding_neg_coisotropic hσ hη hi himm hi_emb hC hp hsurj hpi

end CoisotropicReduction

end TauCeti.SmoothTwoForm.IsNondegenerate

open SmoothTwoForm.IsSymplectic renaming
  isSymplectic_descendedForm_coisotropic → canonical_isSymplectic_descendedForm_coisotropic,
  isLagrangianEmbedding_descendedForm → canonical_isLagrangianEmbedding_descendedForm,
  isLagrangianImmersion_descendedForm → canonical_isLagrangianImmersion_descendedForm,
  existsUnique_coisotropicReduction → canonical_existsUnique_coisotropicReduction

namespace TauCeti.SmoothTwoForm.IsSymplectic

section DescentReduction

variable {E H M F H' Q E' H'' C : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E' H''} [TopologicalSpace C] [ChartedSpace H'' C] [IsManifold K ∞ C]
  {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {i : C → M} {p : C → Q}

include hσ

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `SmoothTwoForm.IsSymplectic.isSymplectic_descendedForm_coisotropic`. -/
theorem isSymplectic_descendedForm_coisotropic [K.Boundaryless] (hi : ContMDiff K I ∞ i)
    (hp : IsSubmersion K J ∞ p) (hsurj : Surjective p)
    (hbasic : RoughForm.IsBasic (V := ℝ) J p (SmoothForm.mpullback i hi σ).val)
    (hker : ∀ z, LinearMap.ker ((SmoothForm.mpullback i hi σ).bilinFormAt z) =
      (mfderiv K J p z).ker) :
    SmoothTwoForm.IsSymplectic
      (SmoothForm.descendedForm hp hsurj (SmoothForm.mpullback i hi σ) hbasic) :=
  canonical_isSymplectic_descendedForm_coisotropic hσ hi hp hsurj hbasic hker

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `SmoothTwoForm.IsSymplectic.isLagrangianEmbedding_descendedForm`. -/
theorem isLagrangianEmbedding_descendedForm
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E']
    [I.Boundaryless] [J.Boundaryless] [K.Boundaryless]
    (hC : hσ.isNondegenerate.IsCoisotropicEmbedding K i) (hp : IsSubmersion K J ∞ p)
    (hsurj : Surjective p) (hbasic : RoughForm.IsBasic (V := ℝ) J p
      (SmoothForm.mpullback i hC.isImmersion.contMDiff σ).val)
    (hker : ∀ z, LinearMap.ker
      ((SmoothForm.mpullback i hC.isImmersion.contMDiff σ).bilinFormAt z) =
      (mfderiv K J p z).ker) :
    (hσ.isNondegenerate.twistedProd
      (τ := SmoothForm.descendedForm hp hsurj
        (SmoothForm.mpullback i hC.isImmersion.contMDiff σ) hbasic)
      (canonical_isSymplectic_descendedForm_coisotropic hσ hC.isImmersion.contMDiff
        hp hsurj hbasic hker).isNondegenerate).IsLagrangianEmbedding K (fun z ↦ (i z, p z)) :=
  canonical_isLagrangianEmbedding_descendedForm hσ hC hp hsurj hbasic hker

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `SmoothTwoForm.IsSymplectic.isLagrangianImmersion_descendedForm`. -/
theorem isLagrangianImmersion_descendedForm
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E']
    [I.Boundaryless] [J.Boundaryless] [K.Boundaryless] [Nonempty C]
    (hC : hσ.isNondegenerate.IsCoisotropicEmbedding K i) (hp : IsSubmersion K J ∞ p)
    (hsurj : Surjective p) (hbasic : RoughForm.IsBasic (V := ℝ) J p
      (SmoothForm.mpullback i hC.isImmersion.contMDiff σ).val)
    (hker : ∀ z, LinearMap.ker
      ((SmoothForm.mpullback i hC.isImmersion.contMDiff σ).bilinFormAt z) =
      (mfderiv K J p z).ker) :
    (hσ.isNondegenerate.twistedProd
      (τ := SmoothForm.descendedForm hp hsurj
        (SmoothForm.mpullback i hC.isImmersion.contMDiff σ) hbasic)
      (canonical_isSymplectic_descendedForm_coisotropic hσ hC.isImmersion.contMDiff
        hp hsurj hbasic hker).isNondegenerate).IsLagrangianImmersion K (fun z ↦ (i z, p z)) :=
  canonical_isLagrangianImmersion_descendedForm hσ hC hp hsurj hbasic hker

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `SmoothTwoForm.IsSymplectic.existsUnique_coisotropicReduction`. -/
theorem existsUnique_coisotropicReduction
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E']
    [I.Boundaryless] [J.Boundaryless] [K.Boundaryless]
    (hC : hσ.isNondegenerate.IsCoisotropicEmbedding K i) (hp : IsSubmersion K J ∞ p)
    (hsurj : Surjective p) (hbasic : RoughForm.IsBasic (V := ℝ) J p
      (SmoothForm.mpullback i hC.isImmersion.contMDiff σ).val)
    (hker : ∀ z, LinearMap.ker
      ((SmoothForm.mpullback i hC.isImmersion.contMDiff σ).bilinFormAt z) =
      (mfderiv K J p z).ker) :
    ∃! η : SmoothTwoForm J Q,
      ∃ hη : η.IsSymplectic,
        SmoothForm.mpullback p hp.contMDiff η =
          SmoothForm.mpullback i hC.isImmersion.contMDiff σ ∧
        SmoothTwoForm.IsSymplectic (σ.twistedProd η) ∧
        (hσ.isNondegenerate.twistedProd hη.isNondegenerate).IsLagrangianEmbedding
          K (fun z ↦ (i z, p z)) :=
  canonical_existsUnique_coisotropicReduction hσ hC hp hsurj hbasic hker

end DescentReduction

end TauCeti.SmoothTwoForm.IsSymplectic

end CompatShims

namespace PaperLib.Symplectic

open Bundle Set TauCeti TopologicalSpace Topology

section SubmanifoldCharacterizations

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I_mod : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I_mod ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- A smooth embedding $f \colon N \hookrightarrow M$ into a manifold equipped with a fiberwise
nondegenerate two-form $\sigma$ is isotropic if and only if $f^* \sigma = 0$. -/
theorem isIsotropicEmbedding_iff_mpullback_eq_zero
    [IsManifold J ∞ N] {σ : SmoothTwoForm I_mod M} (hσ : σ.IsNondegenerate) {f : N → M}
    (hf : IsSmoothEmbedding J I_mod ∞ f) :
    hσ.IsIsotropicEmbedding J f ↔ SmoothForm.mpullback f hf.contMDiff σ = 0 :=
  (hσ.isIsotropicEmbedding_iff_of_isSmoothEmbedding hf).trans
    (hσ.isIsotropicMap_iff_mpullback_eq_zero hf.contMDiff)

/-- A smooth embedding $f \colon N \hookrightarrow M$ of a nonempty manifold into a
finite-dimensional manifold with fiberwise nondegenerate two-form $\sigma$ is Lagrangian if and
only if $f^* \sigma = 0$ and $2 \dim N = \dim M$. -/
theorem isLagrangianEmbedding_iff_mpullback_eq_zero_and_finrank
    [IsManifold J ∞ N] [FiniteDimensional ℝ E] [Nonempty N]
    {σ : SmoothTwoForm I_mod M} (hσ : σ.IsNondegenerate) {f : N → M}
    (hf : IsSmoothEmbedding J I_mod ∞ f) :
    hσ.IsLagrangianEmbedding J f ↔
      SmoothForm.mpullback f hf.contMDiff σ = 0 ∧ 2 * finrank ℝ F = finrank ℝ E := by
  refine ⟨fun hL ↦ ⟨(isIsotropicEmbedding_iff_mpullback_eq_zero hσ hf).mp hL.isIsotropicEmbedding,
    hL.isLagrangianMap.two_mul_finrank
      (hL.isImmersion.mfderiv_injective (by simp) (Classical.arbitrary N))⟩, fun ⟨h0, hdim⟩ ↦ ?_⟩
  exact ((isIsotropicEmbedding_iff_mpullback_eq_zero hσ hf).mpr h0).isLagrangianEmbedding_of_finrank
    hdim

/-- A map $f \colon N \to M$ is an **exact Lagrangian embedding** for a fiberwise nondegenerate
two-form $\sigma$ and ambient one-form $\theta$, with smooth primitive $h \colon N \to \mathbb{R}$,
when $f$ is a smooth Lagrangian embedding and pulls $\theta$ back to $dh$. -/
structure IsExactLagrangianEmbedding
    (J : ModelWithCorners ℝ F H') {σ : SmoothTwoForm I_mod M} (hσ : σ.IsNondegenerate)
    (θ : SmoothForm I_mod M ℝ 1) (f : N → M) (h : N → ℝ) : Prop where
  /-- The parametrization is a smooth Lagrangian embedding. -/
  isLagrangianEmbedding : hσ.IsLagrangianEmbedding J f
  /-- The primitive function on the submanifold is smooth. -/
  contMDiff_primitive : ContMDiff J 𝓘(ℝ) ∞ h
  /-- Pulling back the ambient one-form yields the exterior derivative of the primitive. -/
  mpullback_eq : mpullback J I_mod f θ.val = mextDeriv (RoughForm.ofFunction J h)

/-- Characterization of `PaperLib.Symplectic.IsExactLagrangianEmbedding` in terms of its three
defining conditions. -/
theorem isExactLagrangianEmbedding_iff
    {σ : SmoothTwoForm I_mod M} {hσ : σ.IsNondegenerate}
    {θ : SmoothForm I_mod M ℝ 1} {f : N → M} {h : N → ℝ} :
    IsExactLagrangianEmbedding J hσ θ f h ↔
      hσ.IsLagrangianEmbedding J f ∧ ContMDiff J 𝓘(ℝ) ∞ h ∧
        mpullback J I_mod f θ.val = mextDeriv (RoughForm.ofFunction J h) :=
  ⟨fun hL ↦ ⟨hL.isLagrangianEmbedding, hL.contMDiff_primitive, hL.mpullback_eq⟩, fun ⟨h1, h2,
    h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every exact Lagrangian embedding is in particular an exact Lagrangian map. -/
theorem IsExactLagrangianEmbedding.isExactLagrangianMap
    {σ : SmoothTwoForm I_mod M} {hσ : σ.IsNondegenerate}
    {θ : SmoothForm I_mod M ℝ 1} {f : N → M} {h : N → ℝ}
    (hL : IsExactLagrangianEmbedding J hσ θ f h) :
    hσ.IsExactLagrangianMap J θ f h :=
  ⟨hL.isLagrangianEmbedding.isLagrangianMap, hL.contMDiff_primitive, hL.mpullback_eq⟩

/-- For a smooth embedding, being an exact Lagrangian embedding is equivalent to being an exact
Lagrangian map. -/
theorem isExactLagrangianEmbedding_iff_of_isSmoothEmbedding
    {σ : SmoothTwoForm I_mod M} {hσ : σ.IsNondegenerate}
    {θ : SmoothForm I_mod M ℝ 1} {f : N → M} {h : N → ℝ}
    (hf : IsSmoothEmbedding J I_mod ∞ f) :
    IsExactLagrangianEmbedding J hσ θ f h ↔ hσ.IsExactLagrangianMap J θ f h := by
  rw [isExactLagrangianEmbedding_iff, hσ.isExactLagrangianMap_iff,
    hσ.isLagrangianEmbedding_iff_of_isSmoothEmbedding hf]

/-- **Exact Lagrangian embeddings from half-dimensional manifolds.** When $\sigma = -d\theta$, a
smooth embedding $f \colon N \hookrightarrow M$ with $2 \dim N = \dim M$ is an exact Lagrangian
embedding with primitive $h$ if and only if $h$ is smooth and $f^* \theta = dh$. -/
theorem isExactLagrangianEmbedding_iff_of_finrank
    [IsManifold J ∞ N] [FiniteDimensional ℝ E]
    {σ : SmoothTwoForm I_mod M} {hσ : σ.IsNondegenerate}
    {θ : SmoothForm I_mod M ℝ 1} {f : N → M} {h : N → ℝ}
    (hθ : σ = -mextDerivₗ I_mod 1 θ) (hf : IsSmoothEmbedding J I_mod ∞ f)
    (hdim : 2 * finrank ℝ F = finrank ℝ E) :
    IsExactLagrangianEmbedding J hσ θ f h ↔
      ContMDiff J 𝓘(ℝ) ∞ h ∧ mpullback J I_mod f θ.val = mextDeriv (RoughForm.ofFunction J h) :=
  (isExactLagrangianEmbedding_iff_of_isSmoothEmbedding hf).trans
    (hσ.isExactLagrangianMap_iff_of_finrank hθ hf.contMDiff
      (hf.isImmersion.mfderiv_injective (by simp)) hdim)

end SubmanifoldCharacterizations

section BasicOfPreconnectedFiber

/-- **Unique symplectic reduction and Lagrangian correspondence along preconnected fibers.**
When every fiber $p^{-1}(q)$ is preconnected, basicness of $\iota^* \sigma$ holds automatically,
yielding a unique symplectic two-form $\eta$ on $Q$ satisfying $p^* \eta = \iota^* \sigma$ such
that $\sigma \ominus \eta$ is symplectic and $z \mapsto (\iota(z), p(z))$ is a Lagrangian
embedding into $(M \times Q, \sigma \ominus \eta)$. -/
theorem existsUnique_coisotropicReduction_of_isPreconnected_fiber
    {E H M F H' Q E' H'' C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I_mod : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I_mod ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'} [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'']
    {K : ModelWithCorners ℝ E' H''} [TopologicalSpace C] [ChartedSpace H'' C] [IsManifold K ∞ C]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E']
    [I_mod.Boundaryless] [J.Boundaryless] [K.Boundaryless]
    {σ : SmoothTwoForm I_mod M} (hσ : σ.IsSymplectic) {i : C → M} {p : C → Q}
    (hC : hσ.isNondegenerate.IsCoisotropicEmbedding K i) (hp : IsSubmersion K J ∞ p)
    (hsurj : Surjective p) (hconn : ∀ q : Q, IsPreconnected (p ⁻¹' {q}))
    (hker : ∀ z, LinearMap.ker
      ((SmoothForm.mpullback i hC.isImmersion.contMDiff σ).bilinFormAt z) =
      (mfderiv K J p z).ker) :
    ∃! η : SmoothTwoForm J Q,
      ∃ hη : η.IsSymplectic,
        SmoothForm.mpullback p hp.contMDiff η =
          SmoothForm.mpullback i hC.isImmersion.contMDiff σ ∧
        SmoothTwoForm.IsSymplectic (σ.twistedProd η) ∧
        (hσ.isNondegenerate.twistedProd hη.isNondegenerate).IsLagrangianEmbedding
          K (fun z ↦ (i z, p z)) := by
  obtain ⟨η, ⟨hη, hpi⟩, huniq⟩ :=
    TauCeti.SmoothTwoForm.existsUnique_isSymplectic_mpullback_eq_of_isPreconnected hp hsurj hconn
      (hσ.isClosed.mpullback i hC.isImmersion.contMDiff) hker
  refine ⟨η, ⟨hη, hpi, hσ.twistedProd hη, ?_⟩, fun η' ⟨hη', hpi', _⟩ ↦ huniq η' ⟨hη', hpi'⟩⟩
  exact _root_.SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_coisotropicReduction
    hσ.isNondegenerate hη.isNondegenerate hC.isImmersion.contMDiff hC.isImmersion hC.isEmbedding
    hC.isCoisotropicMap hp.contMDiff (hp.surjective_mfderiv (by simp)) hpi

end BasicOfPreconnectedFiber

section ExactAndHyperplaneWitnesses

/-- The real axis embedding $q \mapsto (q, 0)$ into the standard symplectic plane
$\mathbb{R} \times \mathbb{R}$. -/
@[expose] def realAxisR2 (q : ℝ) : ℝ × ℝ :=
  (q, 0)

/-- Pointwise evaluation of `PaperLib.Symplectic.realAxisR2`. -/
@[simp, grind =]
theorem realAxisR2_apply (q : ℝ) : realAxisR2 q = (q, 0) := rfl

/-- **The real axis $q \mapsto (q, 0)$ is an exact Lagrangian embedding in
$(\mathbb{R}^2, dq \wedge dp)$** relative to the negative radial Liouville primitive
$-\lambda_{\mathrm{rad}}$, with zero primitive function. -/
theorem isExactLagrangianEmbedding_realAxisR2 :
    IsExactLagrangianEmbedding 𝓘(ℝ, ℝ)
      (stdSymplecticForm (V := ℝ)).isNondegenerate_constSmooth
      (-(stdSymplecticForm (V := ℝ)).radialPrimitive) realAxisR2 (fun _ ↦ 0) := by
  have hdiff : ContDiff ℝ ∞ realAxisR2 := (ContinuousLinearMap.inl ℝ ℝ ℝ).contDiff
  have hmdiff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ realAxisR2 := hdiff.contMDiff
  have hleft : LeftInverse (ContinuousLinearMap.fst ℝ ℝ ℝ) realAxisR2 := fun _ ↦ rfl
  have himm : IsImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ realAxisR2 :=
    hmdiff.isImmersion_of_leftInverse (by simp)
      (fun _ ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff.mdifferentiable one_ne_zero _)
      hleft
  have hemb : Topology.IsEmbedding realAxisR2 :=
    Topology.IsEmbedding.of_leftInverse hleft (ContinuousLinearMap.fst ℝ ℝ ℝ).continuous
      hdiff.continuous
  have hse : IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ realAxisR2 := ⟨himm, hemb⟩
  have hθ : (stdSymplecticForm (V := ℝ)).constSmooth =
      -mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 1 (-(stdSymplecticForm (V := ℝ)).radialPrimitive) := by
    rw [map_neg, neg_neg]
    apply Subtype.ext
    rw [mextDerivₗ_apply]
    exact (stdSymplecticForm (V := ℝ)).mextDeriv_radialPrimitive.symm
  have hdim : 2 * finrank ℝ ℝ = finrank ℝ (ℝ × ℝ) := by
    rw [Module.finrank_prod, Module.finrank_self]
  refine (isExactLagrangianEmbedding_iff_of_finrank hθ hse hdim).mpr ⟨contMDiff_const, ?_⟩
  have hrhs : mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ℝ) (fun _ : ℝ ↦ (0 : ℝ))) = 0 :=
    (mextDeriv_ofFunction_eq_zero_iff (I := 𝓘(ℝ, ℝ))
      (contMDiff_const.mdifferentiable one_ne_zero)).mpr (IsLocallyConstant.const 0)
  rw [hrhs]
  funext q
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [mpullback_apply]
  change (-(stdSymplecticForm (V := ℝ)).radialPrimitive).val (realAxisR2 q)
      (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) realAxisR2 q (v i)) = 0
  have hvec : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) realAxisR2 q (v i)) =
      ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) realAxisR2 q (v 0)] := by
    funext i; fin_cases i; rfl
  rw [hvec, Submodule.coe_neg, Pi.neg_apply, neg_apply,
    SymplecticForm.radialPrimitive_apply]
  change -(2⁻¹ * (stdSymplecticForm (V := ℝ)) (q, 0)
    (NormedSpace.fromTangentSpace (realAxisR2 q)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) realAxisR2 q (v 0)))) = 0
  let u : ℝ := NormedSpace.fromTangentSpace q (v 0)
  have hmv : NormedSpace.fromTangentSpace (realAxisR2 q)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) realAxisR2 q (v 0)) = (u, 0) := by
    rw [← mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply]
    exact DFunLike.congr_fun (ContinuousLinearMap.inl ℝ ℝ ℝ).fderiv u
  rw [hmv, stdSymplecticForm_apply]
  simp

/-- **Strict separation of coisotropic and Lagrangian embeddings:** the $3$-dimensional hyperplane
embedding `SymplecticGeometry.hyperplaneIncl` into $\mathbb{R}^4$ is coisotropic, whereas it is not
Lagrangian. -/
theorem not_isLagrangianEmbedding_hyperplaneIncl :
    ¬ SymplecticGeometry.isSymplectic_hyperplaneAmbientForm.isNondegenerate.IsLagrangianEmbedding
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) SymplecticGeometry.hyperplaneIncl := by
  intro hL
  have hdim := hL.isLagrangianMap.two_mul_finrank
    (hL.isImmersion.mfderiv_injective (by simp) ((0, 0), 0))
  simp only [Module.finrank_prod, Module.finrank_self] at hdim
  omega

end ExactAndHyperplaneWitnesses

end PaperLib.Symplectic

end
