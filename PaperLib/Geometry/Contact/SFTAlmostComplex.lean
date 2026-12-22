/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Contact.CompatibleMetric
public import PaperLib.Geometry.Contact.Symplectization
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic

import TauCeti.Geometry.Contact.Flat
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Metric

/-!
# SFT-Like Almost Complex Structures and Families on Symplectizations

Structural theory and constructors for SFT-like almost complex structures on
$\mathbb{R} \times M$:

1. **Definition and kernel restriction** (`TauCeti.SmoothForm.IsSFTLikeAlmostComplex`):
   $\mathbb{R}$-invariance, Liouville-to-Reeb mapping $J \partial_r = R$, preservation of
   $\{0\} \times \ker \alpha$, and $d\alpha$-compatibility on $\ker \alpha$, together with
   `map_reeb`, `kerAlmostComplex`, `ker_eval₂_invariant`, and `ker_eval₂_pos`.
2. **Cylindrical splitting and compatible metric**: `toAlmostContactStructure`,
   `apply_eq_cylindrical`, `fst_apply`, `snd_apply`, `eval₂_symplectization_apply_self_eq`,
   `eval₂_symplectization_apply_self_pos`, `compatible_symplectization`, and the induced smooth
   Riemannian metric `symplectizationMetric`.
3. **Cylindrical constructor and $S^1$-families**: `cylindricalSmoothAlmostComplex`,
   `isSFTLikeAlmostComplex_cylindricalSmoothAlmostComplex`, `IsSFTLikeAlmostComplexFamily`, and
   `IsSFTLikeAlmostComplexFamily.const`.

## Main declarations

- `TauCeti.SmoothForm.IsSFTLikeAlmostComplex`,
  `TauCeti.SmoothForm.IsSFTLikeAlmostComplex.map_reeb`,
  `TauCeti.SmoothForm.IsSFTLikeAlmostComplex.fst_apply`,
  `TauCeti.SmoothForm.IsSFTLikeAlmostComplex.snd_apply`,
  `TauCeti.SmoothForm.IsSFTLikeAlmostComplex.eval₂_symplectization_apply_self_eq`,
  `TauCeti.SmoothForm.IsSFTLikeAlmostComplex.eval₂_symplectization_apply_self_pos`,
  `TauCeti.SmoothForm.IsSFTLikeAlmostComplex.compatible_symplectization`,
  `TauCeti.SmoothForm.IsSFTLikeAlmostComplex.symplectizationMetric`.
- `TauCeti.SmoothForm.cylindricalSmoothAlmostComplex`,
  `TauCeti.SmoothForm.isSFTLikeAlmostComplex_cylindricalSmoothAlmostComplex`,
  `TauCeti.SmoothForm.IsSFTLikeAlmostComplexFamily`,
  `TauCeti.SmoothForm.IsSFTLikeAlmostComplexFamily.const`.

## References

* Urs Frauenfelder, *V-shaped action functional with delay*, arXiv:2206.06735 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle ContactGeometry Manifold Metric Module TauCeti
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.SmoothForm

section SFTAlmostComplex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- An **SFT-like almost complex structure** on $\mathbb{R} \times M$ for $\alpha \in \Omega^1(M)$
is a smooth almost complex structure $J$ that is $\mathbb{R}$-translation invariant, maps
$\partial_r = (1, 0)$ to $R = (0, R_\alpha)$, preserves $\{0\} \times \ker \alpha$, and induces a
$d\alpha$-compatible endomorphism on $\ker \alpha$ (symmetry and strict positivity). -/
structure IsSFTLikeAlmostComplex (α : SmoothForm I M ℝ 1)
    (J : SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)) : Prop where
  /-- $\mathbb{R}$-translation invariance: every shift $(r, x) \mapsto (r + c, x)$ intertwines $J$.
-/
  r_invariant : ∀ (c : ℝ) (p : ℝ × M) (v : TangentSpace (𝓘(ℝ).prod I) p),
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (Prod.map (fun t : ℝ ↦ t + c) id) p (J p v) =
      J (p.1 + c, p.2)
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (Prod.map (fun t : ℝ ↦ t + c) id) p v)
  /-- $J$ maps $\partial_r = (1, 0)$ to $R = (0, R_\alpha)$. -/
  map_liouville : ∀ p : ℝ × M, J p (symplectizationLiouvilleField p) = symplectizationReebField α p
  /-- $J$ preserves $\{0\} \times \ker \alpha$. -/
  preserves_ker : ∀ (p : ℝ × M) (v : TangentSpace (𝓘(ℝ).prod I) p),
    (Manifold.tangentSpaceProdEquiv p v).1 = 0 →
      (Manifold.tangentSpaceProdEquiv p v).2 ∈ α.kerDistribution p.2 →
      (Manifold.tangentSpaceProdEquiv p (J p v)).1 = 0 ∧
        (Manifold.tangentSpaceProdEquiv p (J p v)).2 ∈ α.kerDistribution p.2
  /-- Symmetry and strict positivity of $d\alpha(\cdot, J_\xi \cdot)$ on $\ker \alpha$. -/
  ker_compatible : ∀ (p : ℝ × M) (u w : TangentSpace I p.2),
    u ∈ α.kerDistribution p.2 → w ∈ α.kerDistribution p.2 →
      (mextDerivₗ I 1 α).eval₂ p.2 u
          (Manifold.tangentSpaceProdEquiv p
            (J p ((Manifold.tangentSpaceProdEquiv p).symm (0, w)))).2 =
        (mextDerivₗ I 1 α).eval₂ p.2 w
          (Manifold.tangentSpaceProdEquiv p
            (J p ((Manifold.tangentSpaceProdEquiv p).symm (0, u)))).2 ∧
        (u ≠ 0 → 0 < (mextDerivₗ I 1 α).eval₂ p.2 u
          (Manifold.tangentSpaceProdEquiv p
            (J p ((Manifold.tangentSpaceProdEquiv p).symm (0, u)))).2)

/-- For a contact form $\alpha$, $u - \alpha_x(u) R_\alpha(x)$ lies in $\ker \alpha_x$. -/
theorem kerProj_mem_kerDistribution [FiniteDimensional ℝ E] (α : SmoothForm I M ℝ 1)
    (hα : α.IsContactForm) (x : M) (u : TangentSpace I x) :
    u - α.val x ![u] • α.reebVectorField x ∈ α.kerDistribution x := by
  rw [mem_kerDistribution, ← degreeOneEquiv_apply_apply_vec, map_sub, map_smul, smul_eq_mul,
    degreeOneEquiv_apply_apply_vec, degreeOneEquiv_apply_apply_vec, hα.apply_reebVectorField,
    mul_one, sub_self]

namespace IsSFTLikeAlmostComplex

section General

variable {α : SmoothForm I M ℝ 1} {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
  (hJ : α.IsSFTLikeAlmostComplex J)
include hJ

/-- Every $\mathbb{R}$-translation $(r, x) \mapsto (r + c, x)$ is $(J, J)$-pseudoholomorphic. -/
theorem isPseudoholomorphic_translation (c : ℝ) :
    IsPseudoholomorphic J J (Prod.map (fun t : ℝ ↦ t + c) (id : M → M)) :=
  isPseudoholomorphic_iff.2 fun p ↦ isPseudoholomorphicAt_of_hasMFDerivAt
    ((hasDerivAt_id p.1 |>.add_const c).differentiableAt.mdifferentiableAt.prodMap
      mdifferentiableAt_id).hasMFDerivAt (hJ.r_invariant c p)

/-- An SFT-like almost complex structure satisfies $J R = -\partial_r$. -/
theorem map_reeb (p : ℝ × M) :
    J p (symplectizationReebField α p) = -symplectizationLiouvilleField p := by
  rw [← hJ.map_liouville p, J.apply_apply]

/-- Applying $J$ to $(0, u)$ with $u \in \ker \alpha$ gives zero $\mathbb{R}$-component. -/
theorem map_zero_ker_fst (p : ℝ × M) {u : TangentSpace I p.2} (hu : u ∈ α.kerDistribution p.2) :
    (Manifold.tangentSpaceProdEquiv p
      (J p ((Manifold.tangentSpaceProdEquiv p).symm (0, u)))).1 = 0 :=
  (hJ.preserves_ker p _ (by rw [ContinuousLinearEquiv.apply_symm_apply])
    (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact hu)).1

/-- Applying $J$ to $(0, u)$ with $u \in \ker \alpha$ keeps the $M$-component in $\ker \alpha$. -/
theorem map_zero_ker_snd_mem (p : ℝ × M) {u : TangentSpace I p.2}
    (hu : u ∈ α.kerDistribution p.2) :
    (Manifold.tangentSpaceProdEquiv p
      (J p ((Manifold.tangentSpaceProdEquiv p).symm (0, u)))).2 ∈ α.kerDistribution p.2 :=
  (hJ.preserves_ker p _ (by rw [ContinuousLinearEquiv.apply_symm_apply])
    (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact hu)).2

/-- The induced almost complex structure $J_\xi$ on $\ker \alpha_{p.2}$. -/
def kerAlmostComplex (p : ℝ × M) : AlmostComplexStructure (α.kerDistribution p.2) where
  toLinearMap :=
    { toFun u := ⟨(Manifold.tangentSpaceProdEquiv p
        (J p ((Manifold.tangentSpaceProdEquiv p).symm (0, u.val)))).2,
        hJ.map_zero_ker_snd_mem p u.property⟩
      map_add' u w := Subtype.ext <| by
        have hsum : (Manifold.tangentSpaceProdEquiv p).symm
            ((0 : TangentSpace 𝓘(ℝ) p.1), u.val + w.val) =
            (Manifold.tangentSpaceProdEquiv p).symm ((0 : TangentSpace 𝓘(ℝ) p.1), u.val) +
              (Manifold.tangentSpaceProdEquiv p).symm ((0 : TangentSpace 𝓘(ℝ) p.1), w.val) := by
          rw [← map_add, Prod.mk_add_mk, zero_add]
        change (Manifold.tangentSpaceProdEquiv p
          (J.toEndomorphism p ((Manifold.tangentSpaceProdEquiv p).symm (0, u.val + w.val)))).2 = _
        rw [hsum, map_add, map_add, Prod.snd_add]; rfl
      map_smul' c u := Subtype.ext <| by
        have hsmul : (Manifold.tangentSpaceProdEquiv p).symm ((0 : TangentSpace 𝓘(ℝ) p.1),
            c • u.val) = c • (Manifold.tangentSpaceProdEquiv p).symm
              ((0 : TangentSpace 𝓘(ℝ) p.1), u.val) := by rw [← map_smul, Prod.smul_mk, smul_zero]
        change (Manifold.tangentSpaceProdEquiv p
          (J.toEndomorphism p ((Manifold.tangentSpaceProdEquiv p).symm (0, c • u.val)))).2 =
          c • (Manifold.tangentSpaceProdEquiv p
            (J p ((Manifold.tangentSpaceProdEquiv p).symm (0, u.val)))).2
        rw [hsmul, map_smul, map_smul, Prod.smul_snd] }
  square_neg := by
    ext u
    have heq : (Manifold.tangentSpaceProdEquiv p).symm ((0 : TangentSpace 𝓘(ℝ) p.1),
        (Manifold.tangentSpaceProdEquiv p
          (J p ((Manifold.tangentSpaceProdEquiv p).symm (0, u.val)))).2) =
        J p ((Manifold.tangentSpaceProdEquiv p).symm (0, u.val)) :=
      (Manifold.tangentSpaceProdEquiv p).injective <| by
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact Prod.ext (hJ.map_zero_ker_fst p u.property).symm rfl
    change (Manifold.tangentSpaceProdEquiv p (J p ((Manifold.tangentSpaceProdEquiv p).symm (0,
      (Manifold.tangentSpaceProdEquiv p
        (J p ((Manifold.tangentSpaceProdEquiv p).symm (0, u.val)))).2)))).2 = -u.val
    rw [heq, J.apply_apply, map_neg, ContinuousLinearEquiv.apply_symm_apply, Prod.snd_neg]

/-- Evaluation of the induced almost complex structure on $\ker \alpha$. -/
@[simp, grind =]
theorem coe_kerAlmostComplex_apply (p : ℝ × M) (u : α.kerDistribution p.2) :
    (hJ.kerAlmostComplex p u : TangentSpace I p.2) =
      (Manifold.tangentSpaceProdEquiv p
        (J p ((Manifold.tangentSpaceProdEquiv p).symm (0, u.val)))).2 :=
  (rfl)

/-- $d\alpha$ is invariant under the induced endomorphism $J_\xi$ on $\ker \alpha$. -/
theorem ker_eval₂_invariant (p : ℝ × M) (u w : α.kerDistribution p.2) :
    (mextDerivₗ I 1 α).eval₂ p.2 (hJ.kerAlmostComplex p u : TangentSpace I p.2)
        (hJ.kerAlmostComplex p w : TangentSpace I p.2) =
      (mextDerivₗ I 1 α).eval₂ p.2 u.val w.val := by
  have hsymm := (hJ.ker_compatible p (hJ.kerAlmostComplex p u).val w.val
    (hJ.kerAlmostComplex p u).property w.property).1
  change (mextDerivₗ I 1 α).eval₂ p.2 (hJ.kerAlmostComplex p u : TangentSpace I p.2)
      (hJ.kerAlmostComplex p w : TangentSpace I p.2) =
    (mextDerivₗ I 1 α).eval₂ p.2 w.val
      (hJ.kerAlmostComplex p (hJ.kerAlmostComplex p u) : TangentSpace I p.2) at hsymm
  rw [hsymm, show (hJ.kerAlmostComplex p (hJ.kerAlmostComplex p u) : TangentSpace I p.2) = -u.val
    from congrArg Subtype.val ((hJ.kerAlmostComplex p).apply_apply u),
    SmoothBundleForm.eval₂_neg_right, SmoothBundleForm.eval₂_swap, neg_neg]

/-- $d\alpha(u, J_\xi u) > 0$ for every nonzero $u \in \ker \alpha$. -/
theorem ker_eval₂_pos (p : ℝ × M) {u : α.kerDistribution p.2} (hu : u ≠ 0) :
    0 < (mextDerivₗ I 1 α).eval₂ p.2 u.val (hJ.kerAlmostComplex p u : TangentSpace I p.2) :=
  (hJ.ker_compatible p u.val u.val u.property u.property).2 (Subtype.coe_ne_coe.mpr hu)

/-- Translating $(r, x) \mapsto (r + c, x)$ scales $\omega(v, J w)$ by $e^c$. -/
theorem eval₂_symplectization_translation (c : ℝ) (p : ℝ × M)
    (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    (symplectizationForm α).eval₂ (p.1 + c, p.2)
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (Prod.map (fun t : ℝ ↦ t + c) id) p v)
        (J (p.1 + c, p.2)
          (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (Prod.map (fun t : ℝ ↦ t + c) id) p w)) =
      Real.exp c * (symplectizationForm α).eval₂ p v (J p w) := by
  rw [← hJ.r_invariant c p w, eval₂_symplectizationForm_translation]

end General

section StructuralTheory

variable [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1}
  {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
  (hJ : α.IsSFTLikeAlmostComplex J) (hα : α.IsContactForm)
include hJ hα

/-- The pointwise almost contact structure on $T_{p.2} M$ induced by an SFT-like structure. -/
def toAlmostContactStructure (p : ℝ × M) : AlmostContactStructure (TangentSpace I p.2) :=
  AlmostContactStructure.ofKerAlmostComplex
    (η := (degreeOneEquiv α p.2 : TangentSpace I p.2 →ₗ[ℝ] ℝ)) (ξ := α.reebVectorField p.2)
    (by rw [degreeOneEquiv_coe_apply, hα.apply_reebVectorField p.2])
    ((hJ.kerAlmostComplex p).transport (LinearEquiv.ofEq _ _ (kerDistribution_def α p.2)))

private theorem toAlmostContactStructure_φ_apply (p : ℝ × M) (u : TangentSpace I p.2) :
    (hJ.toAlmostContactStructure hα p).φ u =
      (hJ.kerAlmostComplex p ⟨u - α.val p.2 ![u] • α.reebVectorField p.2,
        kerProj_mem_kerDistribution α hα p.2 u⟩ : TangentSpace I p.2) := by
  rw [toAlmostContactStructure, AlmostContactStructure.ofKerAlmostComplex_φ_apply]
  change (hJ.kerAlmostComplex p ((LinearEquiv.ofEq _ _ (kerDistribution_def α p.2)).symm
      (AlmostContactStructure.kerProj _ u)) : TangentSpace I p.2) = _
  congr 1; ext; simp [AlmostContactStructure.coe_kerProj_apply, degreeOneEquiv_coe_apply]

/-- The induced almost contact structure on $T_{p.2} M$ is compatible with $d\alpha_{p.2}$. -/
theorem compatible_toAlmostContactStructure (p : ℝ × M) :
    (hJ.toAlmostContactStructure hα p).Compatible ((mextDerivₗ I 1 α).bilinFormAt p.2) := by
  refine AlmostContactStructure.compatible_ofKerAlmostComplex
    (by rw [degreeOneEquiv_coe_apply, hα.apply_reebVectorField p.2]) (isAlt_bilinFormAt _ p.2)
    (fun w ↦ by
      rw [bilinFormAt_apply, SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]
      exact hα.mextDeriv_reebVectorField_left p.2 w)
    (isContactForm_def.mp hα p.2).nondegenerate_restrict ?_
  refine SymplecticForm.Compatible.of_tames ?_ fun u hu ↦ ?_
  · rw [SymplecticForm.invariant_iff]
    intro u w
    have hcoe : ∀ y : LinearMap.ker (degreeOneEquiv α p.2 : TangentSpace I p.2 →ₗ[ℝ] ℝ),
        (((hJ.kerAlmostComplex p).transport (LinearEquiv.ofEq _ _ (kerDistribution_def α p.2)) y :
          LinearMap.ker (degreeOneEquiv α p.2 : TangentSpace I p.2 →ₗ[ℝ] ℝ)) :
          TangentSpace I p.2) =
        (hJ.kerAlmostComplex p ⟨y.val, (kerDistribution_def α p.2).symm ▸ y.property⟩ :
          TangentSpace I p.2) := fun _ ↦ rfl
    change (mextDerivₗ I 1 α).bilinFormAt p.2
        ((hJ.kerAlmostComplex p).transport (LinearEquiv.ofEq _ _ (kerDistribution_def α p.2)) u :
          TangentSpace I p.2)
        ((hJ.kerAlmostComplex p).transport (LinearEquiv.ofEq _ _ (kerDistribution_def α p.2)) w :
          TangentSpace I p.2) =
      (mextDerivₗ I 1 α).bilinFormAt p.2 u.val w.val
    rw [hcoe u, hcoe w, bilinFormAt_apply, bilinFormAt_apply]; exact hJ.ker_eval₂_invariant p _ _
  · change 0 < (mextDerivₗ I 1 α).bilinFormAt p.2 u.val
      ((hJ.kerAlmostComplex p).transport (LinearEquiv.ofEq _ _ (kerDistribution_def α p.2)) u :
        TangentSpace I p.2)
    rw [bilinFormAt_apply]
    have hne : (⟨u.val, (kerDistribution_def α p.2).symm ▸ u.property⟩ : α.kerDistribution p.2) ≠
        0 :=
      fun h0 ↦ hu (Subtype.ext (by simpa using congrArg Subtype.val h0))
    exact hJ.ker_eval₂_pos p hne

/-- Cylindrical decomposition of an SFT-like almost complex structure at $p$:
$J_p(s, u) = (-\alpha(u), J_\xi(u - \alpha(u) R_\alpha) + s R_\alpha)$. -/
theorem apply_eq_cylindrical (p : ℝ × M) (v : TangentSpace (𝓘(ℝ).prod I) p) :
    J p v = (Manifold.tangentSpaceProdEquiv p).symm
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm
          (-α.val p.2 ![(Manifold.tangentSpaceProdEquiv p v).2]),
        (hJ.toAlmostContactStructure hα p).φ (Manifold.tangentSpaceProdEquiv p v).2 +
          NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 (Manifold.tangentSpaceProdEquiv p v).1 •
            α.reebVectorField p.2) := by
  let s := NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 (Manifold.tangentSpaceProdEquiv p v).1
  let v₂ := (Manifold.tangentSpaceProdEquiv p v).2
  let c := α.val p.2 ![v₂]
  let u := v₂ - c • α.reebVectorField p.2
  have hu : u ∈ α.kerDistribution p.2 := kerProj_mem_kerDistribution α hα p.2 v₂
  have hv_decomp : v = s • symplectizationLiouvilleField p +
      c • symplectizationReebField α p + (Manifold.tangentSpaceProdEquiv p).symm (0, u) :=
    (Manifold.tangentSpaceProdEquiv p).injective <| by
      simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply,
        tangentSpaceProdEquiv_symplectizationLiouvilleField,
        tangentSpaceProdEquiv_symplectizationReebField]
      refine Prod.ext ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).injective (by simp [s])) ?_
      simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, u]; abel
  have hlin : J p (s • symplectizationLiouvilleField p + c • symplectizationReebField α p +
        (Manifold.tangentSpaceProdEquiv p).symm (0, u)) =
      s • J p (symplectizationLiouvilleField p) + c • J p (symplectizationReebField α p) +
        J p ((Manifold.tangentSpaceProdEquiv p).symm (0, u)) := by
    change J.toEndomorphism p _ = _; rw [map_add, map_add, map_smul, map_smul]
  have hJ_eq : J p v = s • symplectizationReebField α p +
      c • (-symplectizationLiouvilleField p) +
      J p ((Manifold.tangentSpaceProdEquiv p).symm (0, u)) := by
    conv_lhs => rw [hv_decomp]
    rw [hlin, hJ.map_liouville p, hJ.map_reeb p]
  apply (Manifold.tangentSpaceProdEquiv p).injective
  rw [hJ_eq, map_add, map_add, map_smul, map_smul, map_neg, ContinuousLinearEquiv.apply_symm_apply,
    tangentSpaceProdEquiv_symplectizationReebField,
    tangentSpaceProdEquiv_symplectizationLiouvilleField]
  refine Prod.ext ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).injective ?_) ?_
  · rw [Prod.fst_add, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, Prod.fst_neg,
      hJ.map_zero_ker_fst p hu]; simp [c, v₂]
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_neg, smul_zero, neg_zero, add_zero]
    rw [add_comm, toAlmostContactStructure_φ_apply]; rfl

/-- Under an SFT-like almost complex structure, the $\mathbb{R}$-component of $J_p(v)$ equals
$-\alpha_{p.2}(v_2)$. -/
theorem fst_apply (p : ℝ × M) (v : TangentSpace (𝓘(ℝ).prod I) p) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 (Manifold.tangentSpaceProdEquiv p (J p v)).1 =
      -α.val p.2 ![(Manifold.tangentSpaceProdEquiv p v).2] := by
  rw [hJ.apply_eq_cylindrical hα p v, ContinuousLinearEquiv.apply_symm_apply]; simp

/-- Under an SFT-like almost complex structure, the $M$-component of $J_p(v)$ equals
$J_\xi(v_2^\xi) + v_1 R_\alpha(p.2)$. -/
theorem snd_apply (p : ℝ × M) (v : TangentSpace (𝓘(ℝ).prod I) p) :
    (Manifold.tangentSpaceProdEquiv p (J p v)).2 =
      (hJ.kerAlmostComplex p ⟨(Manifold.tangentSpaceProdEquiv p v).2 -
        α.val p.2 ![(Manifold.tangentSpaceProdEquiv p v).2] • α.reebVectorField p.2,
          kerProj_mem_kerDistribution α hα p.2 _⟩ : TangentSpace I p.2) +
        NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 (Manifold.tangentSpaceProdEquiv p v).1 •
          α.reebVectorField p.2 := by
  rw [hJ.apply_eq_cylindrical hα p v, ContinuousLinearEquiv.apply_symm_apply,
    toAlmostContactStructure_φ_apply]

/-- Orthogonal direct-sum formula for $\omega_p(v, J_p w)$ on $\mathbb{R} \times M$. -/
theorem eval₂_symplectization_apply_eq (p : ℝ × M) (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    (symplectizationForm α).eval₂ p v (J p w) =
      Real.exp p.1 *
        (NormedSpace.fromTangentSpace p.1 (Manifold.tangentSpaceProdEquiv p v).1 *
            NormedSpace.fromTangentSpace p.1 (Manifold.tangentSpaceProdEquiv p w).1 +
          α.val p.2 ![(Manifold.tangentSpaceProdEquiv p v).2] *
            α.val p.2 ![(Manifold.tangentSpaceProdEquiv p w).2] +
          (mextDerivₗ I 1 α).eval₂ p.2
            ((Manifold.tangentSpaceProdEquiv p v).2 -
              α.val p.2 ![(Manifold.tangentSpaceProdEquiv p v).2] • α.reebVectorField p.2)
            (hJ.kerAlmostComplex p ⟨(Manifold.tangentSpaceProdEquiv p w).2 -
              α.val p.2 ![(Manifold.tangentSpaceProdEquiv p w).2] • α.reebVectorField p.2,
                kerProj_mem_kerDistribution α hα p.2 _⟩ : TangentSpace I p.2)) := by
  let S := hJ.toAlmostContactStructure hα p
  let B := (mextDerivₗ I 1 α).bilinFormAt p.2
  let v₁ := NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 (Manifold.tangentSpaceProdEquiv p v).1
  let v₂ := (Manifold.tangentSpaceProdEquiv p v).2
  let w₁ := NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 (Manifold.tangentSpaceProdEquiv p w).1
  let w₂ := (Manifold.tangentSpaceProdEquiv p w).2
  have hS : S.Compatible B := hJ.compatible_toAlmostContactStructure hα p
  have hφw : S.φ w₂ = (hJ.kerAlmostComplex p ⟨w₂ - α.val p.2 ![w₂] • α.reebVectorField p.2,
      kerProj_mem_kerDistribution α hα p.2 w₂⟩ : TangentSpace I p.2) :=
    hJ.toAlmostContactStructure_φ_apply hα p w₂
  have hη : ∀ u, S.η u = α.val p.2 ![u] := fun u ↦ degreeOneEquiv_coe_apply α p.2 u
  have hlhs : (symplectizationForm α).eval₂ p v (J p w) = Real.exp p.1 *
      S.η.symplectizationForm B (v₁, v₂) (S.cylindricalAlmostComplex (w₁, w₂)) := by
    rw [eval₂_symplectizationForm_apply, hJ.fst_apply hα, hJ.snd_apply hα]
    simp only [Module.Dual.symplectizationForm_apply,
      AlmostContactStructure.cylindricalAlmostComplex_apply]
    rw [← hφw, hη (S.φ w₂ + w₁ • S.ξ), hη w₂, hη v₂, bilinFormAt_apply]; rfl
  rw [hlhs, hS.symplectizationForm_cylindricalAlmostComplex (isAlt_bilinFormAt _ p.2),
    AlmostContactStructure.associatedMetric_apply, hφw]
  have hv_eq : B v₂ (hJ.kerAlmostComplex p ⟨w₂ - α.val p.2 ![w₂] • α.reebVectorField p.2,
      kerProj_mem_kerDistribution α hα p.2 w₂⟩ : TangentSpace I p.2) =
      B (v₂ - α.val p.2 ![v₂] • S.ξ) (hJ.kerAlmostComplex p ⟨w₂ - α.val p.2 ![w₂] •
        α.reebVectorField p.2, kerProj_mem_kerDistribution α hα p.2 w₂⟩ : TangentSpace I p.2) := by
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hS.apply_ξ_left,
      smul_zero, sub_zero]
  rw [hv_eq, show S.ξ = α.reebVectorField p.2 from rfl, hη v₂, hη w₂]
  change Real.exp p.1 * (v₁ * w₁ + ((mextDerivₗ I 1 α).bilinFormAt p.2 _ _ + _)) = _
  rw [bilinFormAt_apply]; simp only [v₁, w₁, v₂, w₂]; ring

/-- Orthogonal metric formula for $\omega_p(v, J_p v)$:
$\omega_{(r, x)}(v, J_{(r, x)} v) =
e^r (v_1^2 + \alpha_x(v_2)^2 + d\alpha_x(v_2^\xi, J_\xi v_2^\xi))$. -/
theorem eval₂_symplectization_apply_self_eq (p : ℝ × M) (v : TangentSpace (𝓘(ℝ).prod I) p) :
    (symplectizationForm α).eval₂ p v (J p v) =
      Real.exp p.1 *
        (NormedSpace.fromTangentSpace p.1 (Manifold.tangentSpaceProdEquiv p v).1 ^ 2 +
          α.val p.2 ![(Manifold.tangentSpaceProdEquiv p v).2] ^ 2 +
          (mextDerivₗ I 1 α).eval₂ p.2
            ((Manifold.tangentSpaceProdEquiv p v).2 -
              α.val p.2 ![(Manifold.tangentSpaceProdEquiv p v).2] • α.reebVectorField p.2)
            (hJ.kerAlmostComplex p ⟨(Manifold.tangentSpaceProdEquiv p v).2 -
              α.val p.2 ![(Manifold.tangentSpaceProdEquiv p v).2] • α.reebVectorField p.2,
                kerProj_mem_kerDistribution α hα p.2 _⟩ : TangentSpace I p.2)) := by
  rw [hJ.eval₂_symplectization_apply_eq hα p v v, sq, sq]

/-- For an SFT-like almost complex structure, $\omega_p(v, J_p v) \ge 0$. -/
theorem eval₂_symplectization_apply_self_nonneg (p : ℝ × M)
    (v : TangentSpace (𝓘(ℝ).prod I) p) :
    0 ≤ (symplectizationForm α).eval₂ p v (J p v) := by
  rw [hJ.eval₂_symplectization_apply_self_eq hα]
  refine mul_nonneg (Real.exp_pos p.1).le (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_)
  set u : α.kerDistribution p.2 := ⟨(Manifold.tangentSpaceProdEquiv p v).2 -
    α.val p.2 ![(Manifold.tangentSpaceProdEquiv p v).2] • α.reebVectorField p.2,
      kerProj_mem_kerDistribution α hα p.2 _⟩
  by_cases hu : u = 0
  · change 0 ≤ (mextDerivₗ I 1 α).eval₂ p.2 u.val (hJ.kerAlmostComplex p u : TangentSpace I p.2)
    rw [congrArg Subtype.val hu, Submodule.coe_zero, SmoothBundleForm.eval₂_zero_left]
  · exact (hJ.ker_eval₂_pos p hu).le

/-- For an SFT-like almost complex structure, $\omega_p(v, J_p v) > 0$ for every nonzero $v$. -/
theorem eval₂_symplectization_apply_self_pos (p : ℝ × M)
    {v : TangentSpace (𝓘(ℝ).prod I) p} (hv : v ≠ 0) :
    0 < (symplectizationForm α).eval₂ p v (J p v) := by
  rw [hJ.eval₂_symplectization_apply_self_eq hα]
  refine mul_pos (Real.exp_pos p.1) ?_
  set v₁ := NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 (Manifold.tangentSpaceProdEquiv p v).1
  set v₂ := (Manifold.tangentSpaceProdEquiv p v).2
  set u : α.kerDistribution p.2 := ⟨v₂ - α.val p.2 ![v₂] • α.reebVectorField p.2,
    kerProj_mem_kerDistribution α hα p.2 v₂⟩
  by_cases hu : u = 0
  · have hv2 : v₂ = α.val p.2 ![v₂] • α.reebVectorField p.2 :=
      sub_eq_zero.mp (congrArg Subtype.val hu)
    have hnot : ¬ (v₁ = 0 ∧ α.val p.2 ![v₂] = 0) := fun ⟨h1, h2⟩ ↦ hv <|
      (Manifold.tangentSpaceProdEquiv p).injective <| by
        rw [map_zero]
        exact Prod.ext
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).injective (by simpa [v₁] using h1))
          (by change v₂ = 0; rw [hv2, h2, zero_smul])
    change 0 < v₁ ^ 2 + α.val p.2 ![v₂] ^ 2 +
      (mextDerivₗ I 1 α).eval₂ p.2 u.val (hJ.kerAlmostComplex p u : TangentSpace I p.2)
    rw [congrArg Subtype.val hu, Submodule.coe_zero, SmoothBundleForm.eval₂_zero_left, add_zero]
    by_cases h1 : v₁ = 0
    · rw [h1, zero_pow two_ne_zero, zero_add]; exact sq_pos_of_ne_zero fun h2 ↦ hnot ⟨h1, h2⟩
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (hJ.ker_eval₂_pos p hu)

/-- **Compatibility with the symplectization form.** Every SFT-like almost complex structure $J$ for
a contact form $\alpha$ on a finite-dimensional manifold is compatible with
$\omega = d(e^r \alpha)$. -/
theorem compatible_symplectization : (symplectizationForm α).Compatible J := by
  refine ⟨SmoothTwoForm.invariant_iff.2 fun p v w ↦ ?_,
    SmoothTwoForm.tames_iff.2 fun p v hv ↦ hJ.eval₂_symplectization_apply_self_pos hα p hv⟩
  have hsymm_eval : ∀ x a b,
      (symplectizationForm α).eval₂ x a (J x b) = (symplectizationForm α).eval₂ x b (J x a) := by
    intro x a b
    rw [hJ.eval₂_symplectization_apply_eq hα, hJ.eval₂_symplectization_apply_eq hα]
    have hker := (hJ.ker_compatible x
      ((Manifold.tangentSpaceProdEquiv x a).2 -
        α.val x.2 ![(Manifold.tangentSpaceProdEquiv x a).2] • α.reebVectorField x.2)
      ((Manifold.tangentSpaceProdEquiv x b).2 -
        α.val x.2 ![(Manifold.tangentSpaceProdEquiv x b).2] • α.reebVectorField x.2)
      (kerProj_mem_kerDistribution α hα x.2 _) (kerProj_mem_kerDistribution α hα x.2 _)).1
    simp only [coe_kerAlmostComplex_apply]; congr 1
    rw [mul_comm (_ : ℝ) (_ : ℝ), mul_comm (α.val x.2 ![_]) (α.val x.2 ![_]), hker]
  have h := hsymm_eval p (J p v) w
  rw [J.apply_apply, SmoothBundleForm.eval₂_neg_right,
    SmoothBundleForm.eval₂_swap (symplectizationForm α) p w v, neg_neg] at h
  exact h

/-- The smooth Riemannian metric $g_J(v, w) = \omega(v, J w)$ on $\mathbb{R} \times M$ induced by
an SFT-like almost complex structure $J$. -/
def symplectizationMetric :
    Bundle.ContMDiffRiemannianMetric (𝓘(ℝ).prod I) ∞ (ℝ × E)
      (fun p : ℝ × M ↦ TangentSpace (𝓘(ℝ).prod I) p) :=
  let : ∀ p : ℝ × M, IsNormableSpace ℝ (TangentSpace (𝓘(ℝ).prod I) p) :=
    fun p ↦ instIsNormableSpaceTangentSpace (𝓘(ℝ).prod I) p
  have : ∀ p : ℝ × M, ContinuousAdd (TangentSpace (𝓘(ℝ).prod I) p →L[ℝ] ℝ) :=
    fun _ ↦ inferInstance
  let b : TauCeti.Manifold.BilinearSection (𝓘(ℝ).prod I) (ℝ × E)
      (fun p : ℝ × M ↦ TangentSpace (𝓘(ℝ).prod I) p) ℝ ∞ :=
    -((symplectizationForm α).flatComp J.toEndomorphism)
  Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection b
    ((TauCeti.Manifold.mem_positiveDefiniteBilinearSections b).mpr
      ⟨(TauCeti.Manifold.mem_symmetricBilinearSections b).mpr fun p v w ↦ by
        simp only [b, ContMDiffSection.coe_neg, Pi.neg_apply, SmoothTwoForm.flatComp_apply,
          neg_apply, ContinuousLinearMap.comp_apply, SmoothTwoForm.flat_apply]
        have h1 := (hJ.compatible_symplectization hα).invariant.apply p w (J p v)
        rw [J.apply_apply, SmoothBundleForm.eval₂_neg_right,
          SmoothBundleForm.eval₂_swap (symplectizationForm α) p w (J p v)] at h1
        exact h1.symm,
      fun p v hv ↦ by
        simp only [b, ContMDiffSection.coe_neg, Pi.neg_apply, SmoothTwoForm.flatComp_apply,
          neg_apply, ContinuousLinearMap.comp_apply, SmoothTwoForm.flat_apply]
        rw [SmoothBundleForm.eval₂_swap, neg_neg]
        exact hJ.eval₂_symplectization_apply_self_pos hα p hv⟩)

/-- The induced Riemannian metric evaluates as $g_J(v, w) = \omega_p(v, J_p w)$. -/
@[simp, grind =]
theorem symplectizationMetric_inner (p : ℝ × M) (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    (hJ.symplectizationMetric hα).inner p v w = (symplectizationForm α).eval₂ p v (J p w) := by
  simp only [symplectizationMetric,
    Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner,
    ContMDiffSection.coe_neg, Pi.neg_apply, SmoothTwoForm.flatComp_apply, neg_apply,
    ContinuousLinearMap.comp_apply, SmoothTwoForm.flat_apply]
  have hinv := (hJ.compatible_symplectization hα).invariant.apply p v (J p w)
  rw [J.apply_apply, SmoothBundleForm.eval₂_neg_right] at hinv
  exact hinv

end StructuralTheory

end IsSFTLikeAlmostComplex

section CylindricalConstructor

variable [FiniteDimensional ℝ E]

private def cylindricalEndo (α : SmoothForm I M ℝ 1)
    (φ : ContMDiffSection I (E →L[ℝ] E) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x))
    (p : ℝ × M) : TangentSpace (𝓘(ℝ).prod I) p →L[ℝ] TangentSpace (𝓘(ℝ).prod I) p :=
  LinearMap.toContinuousLinearMap
    { toFun v := (Manifold.tangentSpaceProdEquiv p).symm
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm
            (-α.val p.2 ![(Manifold.tangentSpaceProdEquiv p v).2]),
          φ p.2 (Manifold.tangentSpaceProdEquiv p v).2 +
            NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 (Manifold.tangentSpaceProdEquiv p v).1 •
              α.reebVectorField p.2)
      map_add' v w := (Manifold.tangentSpaceProdEquiv p).injective <| by
        simp only [ContinuousLinearEquiv.apply_symm_apply, map_add, Prod.fst_add, Prod.snd_add,
          ← degreeOneEquiv_apply_apply_vec, neg_add, add_smul, Prod.mk_add_mk]
        exact Prod.ext rfl (add_add_add_comm _ _ _ _)
      map_smul' c v := (Manifold.tangentSpaceProdEquiv p).injective <| by
        simp only [ContinuousLinearEquiv.apply_symm_apply, map_smul, Prod.smul_fst, Prod.smul_snd,
          ← degreeOneEquiv_apply_apply_vec, smul_add, smul_smul, smul_eq_mul, Prod.smul_mk]
        refine Prod.ext ?_ rfl
        dsimp only; rw [← smul_eq_mul, ← smul_neg, map_smul, RingHom.id_apply] }

private theorem contMDiff_cylindricalEndo (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm)
    (φ : ContMDiffSection I (E →L[ℝ] E) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)) :
    ContMDiff (𝓘(ℝ).prod I) ((𝓘(ℝ).prod I).prod 𝓘(ℝ, (ℝ × E) →L[ℝ] (ℝ × E))) ∞
      (fun p : ℝ × M ↦ TotalSpace.mk' ((ℝ × E) →L[ℝ] (ℝ × E)) p (cylindricalEndo α φ p)) := by
  rw [TauCeti.contMDiff_hom_bundle_iff]
  have hq₁ : ContMDiff ((𝓘(ℝ).prod I).prod 𝓘(ℝ, ℝ × E)) 𝓘(ℝ).tangent ∞
      (fun q : TangentBundle (𝓘(ℝ).prod I) (ℝ × M) ↦
        (⟨q.proj.1, q.snd.1⟩ : TangentBundle 𝓘(ℝ) ℝ)) :=
    contMDiff_equivTangentBundleProd.fst.congr fun _ ↦ rfl
  have hq₂ : ContMDiff ((𝓘(ℝ).prod I).prod 𝓘(ℝ, ℝ × E)) I.tangent ∞
      (fun q : TangentBundle (𝓘(ℝ).prod I) (ℝ × M) ↦
        TotalSpace.mk' E q.proj.2 (q.snd.2 : TangentSpace I q.proj.2)) :=
    contMDiff_equivTangentBundleProd.snd.congr fun _ ↦ rfl
  have hs : ContMDiff ((𝓘(ℝ).prod I).prod 𝓘(ℝ, ℝ × E)) 𝓘(ℝ) ∞
      (fun q : TangentBundle (𝓘(ℝ).prod I) (ℝ × M) ↦
        NormedSpace.fromTangentSpace (𝕜 := ℝ) q.proj.1 q.snd.1) :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp hq₁
  have hval₁ : ContMDiff ((𝓘(ℝ).prod I).prod 𝓘(ℝ, ℝ × E)) 𝓘(ℝ) ∞
      (fun q : TangentBundle (𝓘(ℝ).prod I) (ℝ × M) ↦
        -(SmoothForm.degreeOneEquiv α q.proj.2 q.snd.2)) := by
    have hαapp := ((SmoothForm.degreeOneEquiv α).contMDiff.comp
        (contMDiff_snd.comp (contMDiff_proj (TangentSpace (𝓘(ℝ).prod I))))).clm_bundle_apply
        (E₂ := fun _ : M ↦ ℝ) hq₂
    refine ContMDiff.neg fun q ↦
      ((Bundle.contMDiffAt_totalSpace_iff.mp (hαapp q)).2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ by
          simp [Trivial.eq_trivialization M ℝ, Trivial.trivialization_apply])
  have hfirst : ContMDiff ((𝓘(ℝ).prod I).prod 𝓘(ℝ, ℝ × E)) 𝓘(ℝ).tangent ∞
      (fun q : TangentBundle (𝓘(ℝ).prod I) (ℝ × M) ↦
        (⟨q.proj.1, (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.proj.1).symm
          (-(SmoothForm.degreeOneEquiv α q.proj.2 q.snd.2))⟩ : TangentBundle 𝓘(ℝ) ℝ)) := by
    refine (hval₁.smul_totalSpace ((contMDiff_constVectorField (1 : ℝ)).comp
      (contMDiff_fst.comp (contMDiff_proj (TangentSpace (𝓘(ℝ).prod I)))))).congr fun q ↦ ?_
    ext1 <;> [rfl; simp [constVectorField_apply, ← map_smul]]
  have hφapp : ContMDiff ((𝓘(ℝ).prod I).prod 𝓘(ℝ, ℝ × E)) I.tangent ∞
      (fun q : TangentBundle (𝓘(ℝ).prod I) (ℝ × M) ↦
        (⟨q.proj.2, φ q.proj.2 q.snd.2⟩ : TangentBundle I M)) :=
    (φ.contMDiff.comp (contMDiff_snd.comp
      (contMDiff_proj (TangentSpace (𝓘(ℝ).prod I))))).clm_bundle_apply hq₂
  have hReeb : ContMDiff ((𝓘(ℝ).prod I).prod 𝓘(ℝ, ℝ × E)) I.tangent ∞
      (fun q : TangentBundle (𝓘(ℝ).prod I) (ℝ × M) ↦
        (⟨q.proj.2, NormedSpace.fromTangentSpace (𝕜 := ℝ) q.proj.1 q.snd.1 •
          α.reebVectorField q.proj.2⟩ : TangentBundle I M)) :=
    hs.smul_totalSpace (hα.contMDiff_reebVectorField.comp
      (contMDiff_snd.comp (contMDiff_proj (TangentSpace (𝓘(ℝ).prod I)))))
  exact (contMDiff_equivTangentBundleProd_symm.comp
    (hfirst.prodMk (hφapp.add_sectionAlong hReeb))).congr fun q ↦ by
      refine TotalSpace.ext (by simp [equivTangentBundleProd_symm_apply_proj]) (heq_of_eq ?_)
      simp only [Function.comp_apply, equivTangentBundleProd_symm_apply_snd, cylindricalEndo,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_symm_apply,
        ← degreeOneEquiv_apply_apply_vec]
      rfl

/-- Construct a smooth almost complex structure on $\mathbb{R} \times M$ from a contact form
$\alpha$ and a smooth tangent-bundle endomorphism $\varphi$ satisfying
$\varphi(\varphi u) = -u + \alpha(u) R_\alpha$. -/
def cylindricalSmoothAlmostComplex (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm)
    (φ : ContMDiffSection I (E →L[ℝ] E) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x))
    (hφsq : ∀ x u, φ x (φ x u) = -u + α.val x ![u] • α.reebVectorField x) :
    SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M) where
  toEndomorphism := ⟨cylindricalEndo α φ, contMDiff_cylindricalEndo α hα φ⟩
  square_neg p := by
    ext v
    let S : AlmostContactStructure (TangentSpace I p.2) :=
      ⟨(φ p.2).toLinearMap, α.reebVectorField p.2,
        (degreeOneEquiv α p.2 : TangentSpace I p.2 →ₗ[ℝ] ℝ),
        by rw [degreeOneEquiv_coe_apply, hα.apply_reebVectorField p.2],
        fun u ↦ by rw [degreeOneEquiv_coe_apply]; exact hφsq p.2 u⟩
    have hφξ : φ p.2 (α.reebVectorField p.2) = 0 := S.φ_ξ
    have hηφ : ∀ u, α.val p.2 ![φ p.2 u] = 0 := fun u ↦ by
      simpa [S, degreeOneEquiv_coe_apply] using S.η_φ u
    have happ : ∀ w, Manifold.tangentSpaceProdEquiv p (cylindricalEndo α φ p w) =
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm
            (-α.val p.2 ![(Manifold.tangentSpaceProdEquiv p w).2]),
          φ p.2 (Manifold.tangentSpaceProdEquiv p w).2 +
            NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 (Manifold.tangentSpaceProdEquiv p w).1 •
              α.reebVectorField p.2) :=
      fun w ↦ (Manifold.tangentSpaceProdEquiv p).apply_symm_apply _
    apply (Manifold.tangentSpaceProdEquiv p).injective
    rw [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply, map_neg]
    change Manifold.tangentSpaceProdEquiv p (cylindricalEndo α φ p (cylindricalEndo α φ p v)) = _
    rw [happ, happ]
    refine Prod.ext ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).injective ?_) ?_
    · conv_lhs =>
        dsimp only
        rw [ContinuousLinearEquiv.apply_symm_apply, ← degreeOneEquiv_apply_apply_vec, map_add,
          map_smul, degreeOneEquiv_apply_apply_vec, degreeOneEquiv_apply_apply_vec, hηφ,
          hα.apply_reebVectorField, smul_eq_mul, mul_one, zero_add]
      rw [Prod.fst_neg, map_neg]
    · simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply, hφξ, smul_zero,
        add_zero, map_neg, neg_smul, hφsq, Prod.snd_neg]; abel

/-- Under `Manifold.tangentSpaceProdEquiv`, `cylindricalSmoothAlmostComplex` acts by
$(s, u) \mapsto (-\alpha(u), \varphi(u) + s R_\alpha)$. -/
@[grind =]
theorem tangentSpaceProdEquiv_cylindricalSmoothAlmostComplex (α : SmoothForm I M ℝ 1)
    (hα : α.IsContactForm)
    (φ : ContMDiffSection I (E →L[ℝ] E) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x))
    (hφsq : ∀ x u, φ x (φ x u) = -u + α.val x ![u] • α.reebVectorField x)
    (p : ℝ × M) (v : TangentSpace (𝓘(ℝ).prod I) p) :
    Manifold.tangentSpaceProdEquiv p (cylindricalSmoothAlmostComplex α hα φ hφsq p v) =
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm
          (-α.val p.2 ![(Manifold.tangentSpaceProdEquiv p v).2]),
        φ p.2 (Manifold.tangentSpaceProdEquiv p v).2 +
          NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 (Manifold.tangentSpaceProdEquiv p v).1 •
            α.reebVectorField p.2) :=
  (Manifold.tangentSpaceProdEquiv p).apply_symm_apply _

/-- First coordinate of `cylindricalSmoothAlmostComplex`. -/
@[grind =]
theorem cylindricalSmoothAlmostComplex_fst (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm)
    (φ : ContMDiffSection I (E →L[ℝ] E) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x))
    (hφsq : ∀ x u, φ x (φ x u) = -u + α.val x ![u] • α.reebVectorField x)
    (p : ℝ × M) (v : TangentSpace (𝓘(ℝ).prod I) p) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
        (Manifold.tangentSpaceProdEquiv p (cylindricalSmoothAlmostComplex α hα φ hφsq p v)).1 =
      -α.val p.2 ![(Manifold.tangentSpaceProdEquiv p v).2] := by
  rw [tangentSpaceProdEquiv_cylindricalSmoothAlmostComplex, ContinuousLinearEquiv.apply_symm_apply]

/-- Second coordinate of `cylindricalSmoothAlmostComplex`. -/
theorem cylindricalSmoothAlmostComplex_snd (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm)
    (φ : ContMDiffSection I (E →L[ℝ] E) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x))
    (hφsq : ∀ x u, φ x (φ x u) = -u + α.val x ![u] • α.reebVectorField x)
    (p : ℝ × M) (v : TangentSpace (𝓘(ℝ).prod I) p) :
    (Manifold.tangentSpaceProdEquiv p (cylindricalSmoothAlmostComplex α hα φ hφsq p v)).2 =
      φ p.2 (Manifold.tangentSpaceProdEquiv p v).2 +
        NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 (Manifold.tangentSpaceProdEquiv p v).1 •
          α.reebVectorField p.2 :=
  congrArg Prod.snd (tangentSpaceProdEquiv_cylindricalSmoothAlmostComplex α hα φ hφsq p v)

/-- `cylindricalSmoothAlmostComplex` is SFT-like whenever $\varphi$ is compatible with $d\alpha$
on $\ker \alpha$. -/
theorem isSFTLikeAlmostComplex_cylindricalSmoothAlmostComplex (α : SmoothForm I M ℝ 1)
    (hα : α.IsContactForm)
    (φ : ContMDiffSection I (E →L[ℝ] E) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x))
    (hφsq : ∀ x u, φ x (φ x u) = -u + α.val x ![u] • α.reebVectorField x)
    (hcompat : ∀ (x : M) (u w : TangentSpace I x),
      u ∈ α.kerDistribution x → w ∈ α.kerDistribution x →
        (mextDerivₗ I 1 α).eval₂ x u (φ x w) = (mextDerivₗ I 1 α).eval₂ x w (φ x u) ∧
          (u ≠ 0 → 0 < (mextDerivₗ I 1 α).eval₂ x u (φ x u))) :
    α.IsSFTLikeAlmostComplex (cylindricalSmoothAlmostComplex α hα φ hφsq) := by
  let S (x : M) : AlmostContactStructure (TangentSpace I x) :=
    ⟨(φ x).toLinearMap, α.reebVectorField x, (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ),
      by rw [degreeOneEquiv_coe_apply, hα.apply_reebVectorField x],
      fun u ↦ by rw [degreeOneEquiv_coe_apply]; exact hφsq x u⟩
  have hφα : ∀ x u, α.val x ![φ x u] = 0 := fun x u ↦ by
    simpa [S, degreeOneEquiv_coe_apply] using (S x).η_φ u
  refine ⟨fun c p v ↦ ?_, fun p ↦ ?_, fun p v hv1 hv2 ↦ ?_, fun p u w hu hw ↦ ?_⟩
  · apply (Manifold.tangentSpaceProdEquiv (p.1 + c, p.2)).injective
    refine Prod.ext ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (p.1 + c)).injective ?_) ?_
    · change NormedSpace.fromTangentSpace (p.1 + c) (Manifold.tangentSpaceProdEquiv (p.1 + c, p.2)
          (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (Prod.map (fun t : ℝ ↦ t + c) id) p
            (cylindricalSmoothAlmostComplex α hα φ hφsq p v))).1 =
        NormedSpace.fromTangentSpace (p.1 + c, p.2).1 (Manifold.tangentSpaceProdEquiv
          (p.1 + c, p.2) (cylindricalSmoothAlmostComplex α hα φ hφsq (p.1 + c, p.2)
            (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (Prod.map (fun t : ℝ ↦ t + c) id) p v))).1
      rw [mfderiv_symplectizationTranslation_fst, cylindricalSmoothAlmostComplex_fst,
        cylindricalSmoothAlmostComplex_fst, mfderiv_symplectizationTranslation_snd]
    · change (Manifold.tangentSpaceProdEquiv (p.1 + c, p.2) (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I)
          (Prod.map (fun t : ℝ ↦ t + c) id) p
          (cylindricalSmoothAlmostComplex α hα φ hφsq p v))).2 =
        (Manifold.tangentSpaceProdEquiv (p.1 + c, p.2) (cylindricalSmoothAlmostComplex α hα φ hφsq
          (p.1 + c, p.2) (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I)
            (Prod.map (fun t : ℝ ↦ t + c) id) p v))).2
      rw [mfderiv_symplectizationTranslation_snd, cylindricalSmoothAlmostComplex_snd,
        cylindricalSmoothAlmostComplex_snd, mfderiv_symplectizationTranslation_fst,
        mfderiv_symplectizationTranslation_snd]
  · have hα0 : α.val p.2 ![(0 : TangentSpace I p.2)] = 0 := (α.val p.2).map_coord_zero 0 rfl
    apply (Manifold.tangentSpaceProdEquiv p).injective
    rw [tangentSpaceProdEquiv_symplectizationReebField,
      tangentSpaceProdEquiv_cylindricalSmoothAlmostComplex]
    refine Prod.ext ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).injective ?_) (by simp)
    simp [hα0]
  · have hv2' : α.val p.2 ![(Manifold.tangentSpaceProdEquiv p v).2] = 0 :=
      mem_kerDistribution.mp hv2
    rw [tangentSpaceProdEquiv_cylindricalSmoothAlmostComplex]
    exact ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).injective
        (by rw [hv2', neg_zero, map_zero, map_zero]),
      by rw [hv1, map_zero, zero_smul, add_zero]; exact mem_kerDistribution.mpr (hφα _ _)⟩
  · simp only [tangentSpaceProdEquiv_cylindricalSmoothAlmostComplex,
      ContinuousLinearEquiv.apply_symm_apply, map_zero, zero_smul, add_zero]
    exact hcompat p.2 u w hu hw

end CylindricalConstructor

section Family

/-- An $S^1$-dependent smooth family of almost complex structures on $\mathbb{R} \times M$ is
**SFT-like** for $\alpha$ if every frozen slice $J_t$ ($t \in \mathbb{R}/\mathbb{Z}$) is SFT-like
for $\alpha$. -/
def IsSFTLikeAlmostComplexFamily (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤) :
    Prop :=
  ∀ t : AddCircle (1 : ℝ), α.IsSFTLikeAlmostComplex (J.freezeSmooth t)

/-- Definitional unfolding of `IsSFTLikeAlmostComplexFamily`. -/
theorem isSFTLikeAlmostComplexFamily_def (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤) :
    α.IsSFTLikeAlmostComplexFamily J ↔
      ∀ t : AddCircle (1 : ℝ), α.IsSFTLikeAlmostComplex (J.freezeSmooth t) :=
  Iff.rfl

/-- Pointwise characterization of `IsSFTLikeAlmostComplexFamily`. -/
@[simp, grind =]
theorem isSFTLikeAlmostComplexFamily_iff {α : SmoothForm I M ℝ 1}
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤} :
    α.IsSFTLikeAlmostComplexFamily J ↔
      ∀ t : AddCircle (1 : ℝ), α.IsSFTLikeAlmostComplex (J.freezeSmooth t) :=
  Iff.rfl

/-- Each slice $J_t$ of an SFT-like almost complex family is SFT-like. -/
theorem IsSFTLikeAlmostComplexFamily.freezeSmooth {α : SmoothForm I M ℝ 1}
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) (t : AddCircle (1 : ℝ)) :
    α.IsSFTLikeAlmostComplex (J.freezeSmooth t) :=
  hJ t

/-- A $t$-independent SFT-like almost complex structure defines a constant SFT-like family on
$\mathrm{AddCircle}\,1$. -/
theorem IsSFTLikeAlmostComplexFamily.const {α : SmoothForm I M ℝ 1}
    {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : α.IsSFTLikeAlmostComplex J) :
    α.IsSFTLikeAlmostComplexFamily
      (ContMDiffAlmostComplexStructureFamily.const (IP := 𝓘(ℝ)) (P := AddCircle (1 : ℝ))
        (J.toContMDiff ⊤)) := fun t ↦ by
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_const]; exact hJ

/-- Every slice of an SFT-like family is compatible with `symplectizationForm α`. -/
theorem IsSFTLikeAlmostComplexFamily.compatible_symplectization [FiniteDimensional ℝ E]
    {α : SmoothForm I M ℝ 1}
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) (hα : α.IsContactForm) (t : AddCircle (1 : ℝ)) :
    (symplectizationForm α).Compatible (J.freezeSmooth t) :=
  (hJ t).compatible_symplectization hα

end Family

end SFTAlmostComplex

end TauCeti.SmoothForm
