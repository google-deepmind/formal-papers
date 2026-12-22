module

public import PaperLib.Analysis.Quasiconformal.QuasiconformalMap
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Analytic Quasiregular Mappings and Locally Bi-Lipschitz Quasiconformality

This module introduces Rickman's analytic definition of $(K_O, K_I)$-quasiregular mappings on open
subsets of $\mathbb{R}^n$ (S. Rickman, *Quasiregular Mappings*, Springer 1993, Chapter I §2;
J. Väisälä, *Lectures on $n$-Dimensional Quasiconformal Mappings*) via `TauCeti.HasWeakFDerivOn`,
local $L^n$-integrability of the weak derivative on compact subsets, and the almost-everywhere
Jacobian-distortion inequalities for the operator norm and unit-sphere co-norm. We establish the
dilatation-functional API (`outerDilatationOn`, `innerDilatationOn`, `maxDilatationOn`), bridge
Väisälä's linear dilatation invariants on `ContinuousLinearEquiv` to the signed Jacobian
inequalities, prove locally Lipschitz and off-null regularity criteria, establish positive dilation,
orientation-preserving linear isometry, and arbitrary open-cover gluing closure laws, prove that
locally bi-Lipschitz homeomorphisms with bounded pointwise linear dilatations off a measurable null
set are geometrically quasiconformal in the sense of `MeasureTheory.IsQuasiconformalMapOn`, and
exhibit positive and negative $\mathbb{R}^3$ witnesses (uniaxial stretch vs. coordinate reflection).

## Main declarations

- `ContinuousLinearEquiv.opNorm_pow_le_outerDilatation_mul_det`,
  `ContinuousLinearEquiv.det_le_innerDilatation_mul_minNorm_pow`: linear dilatation bridge to the
  signed Jacobian inequalities for orientation-preserving linear equivalences on $\mathbb{R}^n$.
- `MeasureTheory.IsQuasiregularOn`, `MeasureTheory.IsKQuasiregularOn`,
  `MeasureTheory.IsQuasiregular`, `MeasureTheory.outerDilatationOn`,
  `MeasureTheory.innerDilatationOn`, `MeasureTheory.maxDilatationOn`: analytic quasiregular
  mappings and dilatation functionals with monotonicity, congruence, and open-restriction API.
- `MeasureTheory.isQuasiregularOn_of_locallyLipschitzOn`,
  `MeasureTheory.isQuasiregularOn_of_locallyLipschitzOn_off_null`,
  `MeasureTheory.isQuasiregularOn_of_locallyLipschitzOn_off_null_equiv`: Rademacher and off-null
  quasiregularity criteria for locally Lipschitz maps.
- `MeasureTheory.isQuasiregularOn_id`, `MeasureTheory.isQuasiregularOn_const_smul`,
  `MeasureTheory.IsQuasiregularOn.comp_smul_left`,
  `MeasureTheory.IsQuasiregularOn.comp_smul_right`,
  `MeasureTheory.IsQuasiregularOn.comp_smul_conj`,
  `MeasureTheory.IsQuasiregularOn.comp_linearIsometryEquiv_left`,
  `MeasureTheory.IsQuasiregularOn.comp_linearIsometryEquiv_right`,
  `MeasureTheory.isQuasiregularOn_of_isOpen_iUnion`: elementary maps, dilation and
  orientation-preserving isometry invariance, and open-cover gluing.
- `MeasureTheory.measure_image_eq_zero_of_locallyLipschitzOn`,
  `MeasureTheory.conformalModulusExt_le_mul_of_locallyLipschitz_off_null`,
  `MeasureTheory.isQuasiconformalMapOn_of_locallyLipschitz_off_null`: Lusin $(N)$ property for
  locally Lipschitz maps and geometric quasiconformality of locally bi-Lipschitz homeomorphisms
  differentiable off a measurable null set.
- `MeasureTheory.isQuasiregularOn_spatialStretchEquiv`,
  `MeasureTheory.isQuasiregular_spatialStretchEquiv`, `MeasureTheory.spatialReflection`,
  `MeasureTheory.not_isQuasiregular_spatialReflection`,
  `MeasureTheory.not_isQuasiregularOn_spatialReflection`: positive and negative witnesses on
  $\mathbb{R}^3$.

## References

* Jack Burkart, Alastair N. Fletcher, Daniel A. Nicks, *Interpolating quasiregular power
  mappings*, arXiv:2411.10190 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Module Set TopologicalSpace
open PaperLib.MeasureTheory
open scoped ENNReal NNReal Pointwise Topology

namespace ContinuousLinearEquiv

section LinearDilatationBridge

/-- For an orientation-preserving continuous linear equivalence $e$ on $\mathbb{R}^n$,
$\lVert e \rVert^n \le H_O(e) \det(e)$. -/
theorem opNorm_pow_le_outerDilatation_mul_det {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hdet : 0 < (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).det) :
    ‖(e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ^ n ≤
      e.outerDilatation * (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).det := by
  have hop := e.opNorm_pow_eq_outerDilatation_mul_normDet
  rw [finrank_euclideanSpace_fin, LinearMap.normDet_eq_abs_det, abs_of_pos hdet] at hop
  exact hop.le

/-- For an orientation-preserving continuous linear equivalence $e$ on $\mathbb{R}^n$,
$\det(e) \le H_I(e) \ell(e)^n$. -/
theorem det_le_innerDilatation_mul_minNorm_pow {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hdet : 0 < (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).det) :
    (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).det ≤
      e.innerDilatation *
        (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).minNorm ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [innerDilatation_def, finrank_euclideanSpace_fin, pow_zero, pow_zero, mul_one, mul_one,
      LinearMap.normDet_eq_abs_det, abs_of_pos hdet]
  · have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
    have hnorm_pos :
        0 < ‖(e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ := by
      have hpos := ContinuousLinearMap.minNorm_coe_continuousLinearEquiv_pos e
      rw [ContinuousLinearMap.minNorm_coe_continuousLinearEquiv, inv_pos] at hpos
      exact hpos
    rw [innerDilatation_def, finrank_euclideanSpace_fin, LinearMap.normDet_eq_abs_det,
      abs_of_pos hdet, ContinuousLinearMap.minNorm_coe_continuousLinearEquiv, mul_assoc,
      ← mul_pow, mul_inv_cancel₀ hnorm_pos.ne', one_pow, mul_one]

end LinearDilatationBridge

end ContinuousLinearEquiv

namespace MeasureTheory

section AnalyticQuasiregularDefs

/-- Analytic definition of a $(K_O, K_I)$-quasiregular mapping on an open subset
$U \subseteq \mathbb{R}^n$: $K_O, K_I \ge 1$, $f$ is continuous on open $U$ with weak Fréchet
derivative $D \in L^n_{\mathrm{loc}}(U)$ satisfying $\lVert D(x) \rVert^n \le K_O \det D(x)$ and
$\det D(x) \le K_I \ell(D(x))^n$ almost everywhere on $U$. -/
def IsQuasiregularOn {n : ℕ} (K_O K_I : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  1 ≤ K_O ∧ 1 ≤ K_I ∧ ∃ hU : IsOpen U, ContinuousOn f U ∧
    ∃ D : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      TauCeti.HasWeakFDerivOn volume ⟨U, hU⟩ f D ∧
      (∀ L : Set (EuclideanSpace ℝ (Fin n)), IsCompact L → L ⊆ U →
        MemLp D (n : ENNReal) (volume.restrict L)) ∧
      (∀ᵐ x ∂(volume.restrict U), ‖D x‖ ^ n ≤ K_O * (D x).toLinearMap.det) ∧
      (∀ᵐ x ∂(volume.restrict U), (D x).toLinearMap.det ≤ K_I * (D x).minNorm ^ n)

/-- Definitional equation for `MeasureTheory.IsQuasiregularOn`. -/
lemma isQuasiregularOn_def {n : ℕ} (K_O K_I : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsQuasiregularOn K_O K_I f U =
      (1 ≤ K_O ∧ 1 ≤ K_I ∧ ∃ hU : IsOpen U, ContinuousOn f U ∧
        ∃ D : EuclideanSpace ℝ (Fin n) →
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
          TauCeti.HasWeakFDerivOn volume ⟨U, hU⟩ f D ∧
          (∀ L : Set (EuclideanSpace ℝ (Fin n)), IsCompact L → L ⊆ U →
            MemLp D (n : ENNReal) (volume.restrict L)) ∧
          (∀ᵐ x ∂(volume.restrict U), ‖D x‖ ^ n ≤ K_O * (D x).toLinearMap.det) ∧
          (∀ᵐ x ∂(volume.restrict U), (D x).toLinearMap.det ≤ K_I * (D x).minNorm ^ n)) := rfl

/-- Characterization of `MeasureTheory.IsQuasiregularOn`. -/
@[simp, grind =] lemma isQuasiregularOn_iff {n : ℕ} {K_O K_I : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} :
    IsQuasiregularOn K_O K_I f U ↔
      1 ≤ K_O ∧ 1 ≤ K_I ∧ ∃ hU : IsOpen U, ContinuousOn f U ∧
        ∃ D : EuclideanSpace ℝ (Fin n) →
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
          TauCeti.HasWeakFDerivOn volume ⟨U, hU⟩ f D ∧
          (∀ L : Set (EuclideanSpace ℝ (Fin n)), IsCompact L → L ⊆ U →
            MemLp D (n : ENNReal) (volume.restrict L)) ∧
          (∀ᵐ x ∂(volume.restrict U), ‖D x‖ ^ n ≤ K_O * (D x).toLinearMap.det) ∧
          (∀ᵐ x ∂(volume.restrict U), (D x).toLinearMap.det ≤ K_I * (D x).minNorm ^ n) := Iff.rfl

/-- A mapping $f$ on $U \subseteq \mathbb{R}^n$ is $K$-quasiregular if it is
$(K, K)$-quasiregular on $U$. -/
def IsKQuasiregularOn {n : ℕ} (K : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsQuasiregularOn K K f U

/-- Definitional equation for `MeasureTheory.IsKQuasiregularOn`. -/
lemma isKQuasiregularOn_def {n : ℕ} (K : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsKQuasiregularOn K f U = IsQuasiregularOn K K f U := rfl

/-- Characterization of `MeasureTheory.IsKQuasiregularOn`. -/
@[simp, grind =] lemma isKQuasiregularOn_iff {n : ℕ} {K : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} :
    IsKQuasiregularOn K f U ↔ IsQuasiregularOn K K f U := Iff.rfl

/-- A mapping $f$ on $U \subseteq \mathbb{R}^n$ is quasiregular if it is $K$-quasiregular on $U$
for some $K \in \mathbb{R}$. -/
def IsQuasiregular {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ K : ℝ, IsKQuasiregularOn K f U

/-- Definitional equation for `MeasureTheory.IsQuasiregular`. -/
lemma isQuasiregular_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsQuasiregular f U = ∃ K : ℝ, IsKQuasiregularOn K f U := rfl

/-- Characterization of `MeasureTheory.IsQuasiregular`. -/
@[simp, grind =] lemma isQuasiregular_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} :
    IsQuasiregular f U ↔ ∃ K : ℝ, IsKQuasiregularOn K f U := Iff.rfl

/-- Outer dilatation
$K_O(f, U) = \inf \{K \ge 1 : \exists K',\; f \text{ is } (K, K')\text{-quasiregular on } U\}$. -/
noncomputable def outerDilatationOn {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {K : ℝ | 1 ≤ K ∧ ∃ K', IsQuasiregularOn K K' f U}

/-- Definitional equation for `MeasureTheory.outerDilatationOn`. -/
lemma outerDilatationOn_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) :
    outerDilatationOn f U = sInf {K : ℝ | 1 ≤ K ∧ ∃ K', IsQuasiregularOn K K' f U} := rfl

/-- Inner dilatation
$K_I(f, U) = \inf \{K \ge 1 : \exists K',\; f \text{ is } (K', K)\text{-quasiregular on } U\}$. -/
noncomputable def innerDilatationOn {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {K : ℝ | 1 ≤ K ∧ ∃ K', IsQuasiregularOn K' K f U}

/-- Definitional equation for `MeasureTheory.innerDilatationOn`. -/
lemma innerDilatationOn_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) :
    innerDilatationOn f U = sInf {K : ℝ | 1 ≤ K ∧ ∃ K', IsQuasiregularOn K' K f U} := rfl

/-- Maximal dilatation $K(f, U) = \max(K_O(f, U), K_I(f, U))$. -/
noncomputable def maxDilatationOn {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  max (outerDilatationOn f U) (innerDilatationOn f U)

/-- Definitional equation for `MeasureTheory.maxDilatationOn`. -/
lemma maxDilatationOn_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) :
    maxDilatationOn f U = max (outerDilatationOn f U) (innerDilatationOn f U) := rfl

variable {n : ℕ} {K_O K_O' K_I K_I' K : ℝ}
  {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {U V : Set (EuclideanSpace ℝ (Fin n))}

/-- Every $(K_O, K_I)$-quasiregular mapping has $1 \le K_O$. -/
theorem IsQuasiregularOn.one_le_outer (hf : IsQuasiregularOn K_O K_I f U) : 1 ≤ K_O := hf.1

/-- Every $(K_O, K_I)$-quasiregular mapping has $1 \le K_I$. -/
theorem IsQuasiregularOn.one_le_inner (hf : IsQuasiregularOn K_O K_I f U) : 1 ≤ K_I := hf.2.1

/-- The domain $U$ of a $(K_O, K_I)$-quasiregular mapping is open. -/
theorem IsQuasiregularOn.isOpen (hf : IsQuasiregularOn K_O K_I f U) : IsOpen U := hf.2.2.1

/-- Every $(K_O, K_I)$-quasiregular mapping is continuous on its domain $U$. -/
theorem IsQuasiregularOn.continuousOn (hf : IsQuasiregularOn K_O K_I f U) :
    ContinuousOn f U := hf.2.2.2.1

/-- `IsQuasiregularOn` depends only on the values of $f$ on $U$. -/
theorem IsQuasiregularOn.congr (hfg : EqOn f g U) (hf : IsQuasiregularOn K_O K_I f U) :
    IsQuasiregularOn K_O K_I g U := by
  rcases hf with ⟨hKO, hKI, hU, hcont, D, hD, hLp, hout, hin⟩
  refine ⟨hKO, hKI, hU, hcont.congr hfg.symm, D,
    hD.congr_ae (ae_restrict_of_forall_mem hU.measurableSet hfg), hLp, hout, hin⟩

/-- Monotonicity of `IsQuasiregularOn` in the dilatation parameters $K_O, K_I$. -/
theorem IsQuasiregularOn.mono_dilatation (hO : K_O ≤ K_O') (hI : K_I ≤ K_I')
    (hf : IsQuasiregularOn K_O K_I f U) : IsQuasiregularOn K_O' K_I' f U := by
  rcases hf with ⟨hKO, hKI, hU, hcont, D, hD, hLp, hout, hin⟩
  refine ⟨hKO.trans hO, hKI.trans hI, hU, hcont, D, hD, hLp, ?_, ?_⟩
  · filter_upwards [hout] with x hx
    have hdet : 0 ≤ (D x).toLinearMap.det :=
      nonneg_of_mul_nonneg_right ((pow_nonneg (norm_nonneg _) n).trans hx)
        (zero_lt_one.trans_le hKO)
    exact hx.trans (mul_le_mul_of_nonneg_right hO hdet)
  · filter_upwards [hin] with x hx
    exact hx.trans (mul_le_mul_of_nonneg_right hI (pow_nonneg (D x).minNorm_nonneg n))

/-- Restriction of a $(K_O, K_I)$-quasiregular mapping to an open subset $V \subseteq U$. -/
theorem IsQuasiregularOn.mono_open (hV : IsOpen V) (hVU : V ⊆ U)
    (hf : IsQuasiregularOn K_O K_I f U) : IsQuasiregularOn K_O K_I f V := by
  rcases hf with ⟨hKO, hKI, hU, hcont, D, hD, hLp, hout, hin⟩
  exact ⟨hKO, hKI, hV, hcont.mono hVU, D, hD.mono hVU, fun L hL hLV ↦ hLp L hL (hLV.trans hVU),
    ae_restrict_of_ae_restrict_of_subset hVU hout, ae_restrict_of_ae_restrict_of_subset hVU hin⟩

/-- Every $(K_O, K_I)$-quasiregular mapping is $\max(K_O, K_I)$-quasiregular. -/
theorem IsQuasiregularOn.isKQuasiregularOn_max (hf : IsQuasiregularOn K_O K_I f U) :
    IsKQuasiregularOn (max K_O K_I) f U :=
  hf.mono_dilatation (le_max_left _ _) (le_max_right _ _)

/-- Every $(K_O, K_I)$-quasiregular mapping is quasiregular. -/
theorem IsQuasiregularOn.isQuasiregular (hf : IsQuasiregularOn K_O K_I f U) :
    IsQuasiregular f U := ⟨max K_O K_I, hf.isKQuasiregularOn_max⟩

/-- `outerDilatationOn f U` is unconditionally nonnegative. -/
theorem outerDilatationOn_nonneg (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) : 0 ≤ outerDilatationOn f U :=
  outerDilatationOn_def f U ▸ Real.sInf_nonneg fun _ hK ↦ zero_le_one.trans hK.1

/-- `innerDilatationOn f U` is unconditionally nonnegative. -/
theorem innerDilatationOn_nonneg (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) : 0 ≤ innerDilatationOn f U :=
  innerDilatationOn_def f U ▸ Real.sInf_nonneg fun _ hK ↦ zero_le_one.trans hK.1

/-- `maxDilatationOn f U` is unconditionally nonnegative. -/
theorem maxDilatationOn_nonneg (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) : 0 ≤ maxDilatationOn f U :=
  maxDilatationOn_def f U ▸ le_max_of_le_left (outerDilatationOn_nonneg f U)

/-- Every quasiregular mapping has outer dilatation at least $1$. -/
theorem one_le_outerDilatationOn (hf : IsQuasiregular f U) : 1 ≤ outerDilatationOn f U := by
  obtain ⟨K, hK⟩ := hf
  exact outerDilatationOn_def f U ▸ le_csInf ⟨K, hK.one_le_outer, K, hK⟩ fun _ h ↦ h.1

/-- Every quasiregular mapping has inner dilatation at least $1$. -/
theorem one_le_innerDilatationOn (hf : IsQuasiregular f U) : 1 ≤ innerDilatationOn f U := by
  obtain ⟨K, hK⟩ := hf
  exact innerDilatationOn_def f U ▸ le_csInf ⟨K, hK.one_le_inner, K, hK⟩ fun _ h ↦ h.1

/-- Every quasiregular mapping has maximal dilatation at least $1$. -/
theorem one_le_maxDilatationOn (hf : IsQuasiregular f U) : 1 ≤ maxDilatationOn f U :=
  maxDilatationOn_def f U ▸ le_max_of_le_left (one_le_outerDilatationOn hf)

/-- Upper bound `outerDilatationOn f U ≤ K_O` for a $(K_O, K_I)$-quasiregular mapping. -/
theorem outerDilatationOn_le_of_isQuasiregularOn (hf : IsQuasiregularOn K_O K_I f U) :
    outerDilatationOn f U ≤ K_O :=
  outerDilatationOn_def f U ▸ csInf_le ⟨1, fun _ h ↦ h.1⟩ ⟨hf.one_le_outer, K_I, hf⟩

/-- Upper bound `innerDilatationOn f U ≤ K_I` for a $(K_O, K_I)$-quasiregular mapping. -/
theorem innerDilatationOn_le_of_isQuasiregularOn (hf : IsQuasiregularOn K_O K_I f U) :
    innerDilatationOn f U ≤ K_I :=
  innerDilatationOn_def f U ▸ csInf_le ⟨1, fun _ h ↦ h.1⟩ ⟨hf.one_le_inner, K_O, hf⟩

/-- Upper bound `maxDilatationOn f U ≤ K` for a $K$-quasiregular mapping. -/
theorem maxDilatationOn_le_of_isKQuasiregularOn (hf : IsKQuasiregularOn K f U) :
    maxDilatationOn f U ≤ K :=
  maxDilatationOn_def f U ▸ max_le (outerDilatationOn_le_of_isQuasiregularOn hf)
    (innerDilatationOn_le_of_isQuasiregularOn hf)

end AnalyticQuasiregularDefs

section LocallyLipschitzCriteria

/-- Rademacher criterion: a locally Lipschitz map on an open set $U \subseteq \mathbb{R}^n$ whose
Fréchet derivative satisfies the $(K_O, K_I)$-distortion inequalities almost everywhere on $U$ is
$(K_O, K_I)$-quasiregular on $U$. -/
theorem isQuasiregularOn_of_locallyLipschitzOn {n : ℕ} {K_O K_I : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hKO : 1 ≤ K_O) (hKI : 1 ≤ K_I)
    (hU : IsOpen U) (hlip : LocallyLipschitzOn U f)
    (hout : ∀ᵐ x ∂(volume.restrict U),
      ‖fderiv ℝ f x‖ ^ n ≤ K_O * (fderiv ℝ f x).toLinearMap.det)
    (hin : ∀ᵐ x ∂(volume.restrict U),
      (fderiv ℝ f x).toLinearMap.det ≤ K_I * (fderiv ℝ f x).minNorm ^ n) :
    IsQuasiregularOn K_O K_I f U := by
  refine ⟨hKO, hKI, hU, hlip.continuousOn, fderiv ℝ f,
    hlip.hasWeakFDerivOn_fderiv (Ω := ⟨U, hU⟩), fun L hL hLU ↦ ?_, hout, hin⟩
  obtain ⟨δ, hδ, hδU⟩ := hL.exists_cthickening_subset_open hU hLU
  obtain ⟨C, hC⟩ := (hlip.mono hδU).exists_lipschitzOnWith_of_compact hL.cthickening
  have : IsFiniteMeasure (volume.restrict L) :=
    isFiniteMeasure_restrict.mpr hL.measure_lt_top.ne
  refine MemLp.of_bound (measurable_fderiv ℝ f).aestronglyMeasurable (C : ℝ) ?_
  refine ae_restrict_of_forall_mem hL.isClosed.measurableSet fun x hx ↦ ?_
  exact norm_fderiv_le_of_lipschitzOn ℝ
    (mem_of_superset (isOpen_thickening.mem_nhds (self_subset_thickening hδ L hx))
      (thickening_subset_cthickening δ L)) hC

/-- Off-null criterion: a locally Lipschitz map on open $U \subseteq \mathbb{R}^n$ that is
Fréchet differentiable outside a null set $Z$ with $(K_O, K_I)$-distortion inequalities on
$U \setminus Z$ is $(K_O, K_I)$-quasiregular on $U$. -/
theorem isQuasiregularOn_of_locallyLipschitzOn_off_null {n : ℕ} {K_O K_I : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U Z : Set (EuclideanSpace ℝ (Fin n))} (hKO : 1 ≤ K_O) (hKI : 1 ≤ K_I)
    (hU : IsOpen U) (hlip : LocallyLipschitzOn U f) (hZ : volume Z = 0)
    (hdf : ∀ x ∈ U \ Z,
      ∃ df : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
        HasFDerivAt f df x ∧
        ‖df‖ ^ n ≤ K_O * df.toLinearMap.det ∧
        df.toLinearMap.det ≤ K_I * df.minNorm ^ n) :
    IsQuasiregularOn K_O K_I f U := by
  have hnotZ : ∀ᵐ x ∂(volume.restrict U), x ∉ Z :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hZ)
  refine isQuasiregularOn_of_locallyLipschitzOn hKO hKI hU hlip ?_ ?_
  · filter_upwards [ae_restrict_mem hU.measurableSet, hnotZ] with x hxU hxZ
    obtain ⟨df, hfd, h1, _⟩ := hdf x ⟨hxU, hxZ⟩
    rwa [hfd.fderiv]
  · filter_upwards [ae_restrict_mem hU.measurableSet, hnotZ] with x hxU hxZ
    obtain ⟨df, hfd, _, h2⟩ := hdf x ⟨hxU, hxZ⟩
    rwa [hfd.fderiv]

/-- Off-null criterion with orientation-preserving invertible derivatives: if $f$ is locally
Lipschitz on open $U \subseteq \mathbb{R}^n$ and has a `ContinuousLinearEquiv` derivative with
positive determinant and linear dilatations bounded by $K_O, K_I$ on $U \setminus Z$ for a null set
$Z$, then $f$ is $(K_O, K_I)$-quasiregular on $U$. -/
theorem isQuasiregularOn_of_locallyLipschitzOn_off_null_equiv {n : ℕ} {K_O K_I : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U Z : Set (EuclideanSpace ℝ (Fin n))} (hKO : 1 ≤ K_O) (hKI : 1 ≤ K_I)
    (hU : IsOpen U) (hlip : LocallyLipschitzOn U f) (hZ : volume Z = 0)
    (hdf : ∀ x ∈ U \ Z,
      ∃ df : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
        HasFDerivAt f (df : _ →L[ℝ] _) x ∧
        0 < (df : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).det ∧
        df.outerDilatation ≤ K_O ∧
        df.innerDilatation ≤ K_I) :
    IsQuasiregularOn K_O K_I f U := by
  refine isQuasiregularOn_of_locallyLipschitzOn_off_null hKO hKI hU hlip hZ fun x hx ↦ ?_
  obtain ⟨df, hfd, hdet, hout, hin⟩ := hdf x hx
  refine ⟨(df : _ →L[ℝ] _), hfd, ?_, ?_⟩
  · exact (df.opNorm_pow_le_outerDilatation_mul_det hdet).trans
      (mul_le_mul_of_nonneg_right hout hdet.le)
  · exact (df.det_le_innerDilatation_mul_minNorm_pow hdet).trans
      (mul_le_mul_of_nonneg_right hin (pow_nonneg
        (df : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).minNorm_nonneg n))

end LocallyLipschitzCriteria

section InvarianceAndGluing

private lemma minNorm_const_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (c • T).minNorm = c * T.minNorm := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
    refine le_antisymm ?_ ?_
    · obtain ⟨x, hx, hmin⟩ := T.exists_mem_sphere_norm_eq_minNorm
      calc (c • T).minNorm ≤ ‖(c • T) x‖ := (c • T).minNorm_le_norm_of_mem_sphere hx
        _ = c * ‖T x‖ := by rw [_root_.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
        _ = c * T.minNorm := by rw [hmin]
    · refine (c • T).le_minNorm_of_forall_mul_norm_le fun x ↦ ?_
      calc c * T.minNorm * ‖x‖ = c * (T.minNorm * ‖x‖) := mul_assoc _ _ _
        _ ≤ c * ‖T x‖ := mul_le_mul_of_nonneg_left (T.minNorm_mul_norm_le x) hc
        _ = ‖(c • T) x‖ := by rw [_root_.smul_apply, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg hc]

private lemma distortion_const_smul {n : ℕ} {K_O K_I c : ℝ} (hc : 0 < c)
    {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hout : ‖T‖ ^ n ≤ K_O * T.toLinearMap.det)
    (hin : T.toLinearMap.det ≤ K_I * T.minNorm ^ n) :
    ‖c • T‖ ^ n ≤ K_O * (c • T).toLinearMap.det ∧
      (c • T).toLinearMap.det ≤ K_I * (c • T).minNorm ^ n := by
  have hcn : 0 ≤ c ^ n := pow_nonneg hc.le n
  have hdet : (c • T).toLinearMap.det = c ^ n * T.toLinearMap.det := by
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, finrank_euclideanSpace_fin]
  have hnorm : ‖c • T‖ ^ n = c ^ n * ‖T‖ ^ n := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow]
  have hmin : (c • T).minNorm ^ n = c ^ n * T.minNorm ^ n := by
    rw [minNorm_const_smul hc.le, mul_pow]
  rw [hdet, hnorm, hmin]
  exact ⟨by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hout hcn,
    by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hin hcn⟩

private lemma minNorm_linearIsometryEquiv_comp {n : ℕ}
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ((O : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp T).minNorm =
      T.minNorm := by
  rw [ContinuousLinearMap.minNorm_def, ContinuousLinearMap.minNorm_def]
  congr 1; ext r
  simp only [mem_image, ContinuousLinearMap.comp_apply]
  refine ⟨fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, ?_⟩⟩
  · simpa [O.norm_map] using hr
  · simpa [O.norm_map] using hr

private lemma minNorm_comp_linearIsometryEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (T.comp (O : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).minNorm =
      T.minNorm := by
  rw [ContinuousLinearMap.minNorm_def, ContinuousLinearMap.minNorm_def]
  congr 1; ext r
  refine ⟨fun ⟨x, hx, hr⟩ ↦ ⟨O x, ?_, hr⟩, fun ⟨y, hy, hr⟩ ↦ ⟨O.symm y, ?_, ?_⟩⟩
  · rwa [mem_sphere_zero_iff_norm, O.norm_map, ← mem_sphere_zero_iff_norm]
  · rwa [mem_sphere_zero_iff_norm, O.symm.norm_map, ← mem_sphere_zero_iff_norm]
  · simpa [ContinuousLinearMap.comp_apply] using hr

private lemma measurePreserving_restrict_image_of_homeomorph {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} {e : E ≃ₜ E}
    (hmp : MeasurePreserving e μ ν) {s : Set E} (hs : MeasurableSet s) :
    MeasurePreserving e (μ.restrict s) (ν.restrict (e '' s)) := by
  refine ⟨e.continuous.measurable, ?_⟩
  ext t ht
  have himg : MeasurableSet (e '' s) := e.measurableEmbedding.measurableSet_image.mpr hs
  rw [Measure.map_apply e.continuous.measurable ht, Measure.restrict_apply ht,
    Measure.restrict_apply (e.continuous.measurable ht), ← hmp.map_eq,
    Measure.map_apply e.continuous.measurable (ht.inter himg), preimage_inter,
    e.injective.preimage_image]

/-- The identity mapping on any open subset $U \subseteq \mathbb{R}^n$ is $(1, 1)$-quasiregular. -/
theorem isQuasiregularOn_id {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    IsQuasiregularOn 1 1 id U := by
  refine isQuasiregularOn_of_locallyLipschitzOn_off_null_equiv (Z := ∅) le_rfl le_rfl hU
    LipschitzWith.id.locallyLipschitz.locallyLipschitzOn measure_empty fun x _ ↦
    ⟨ContinuousLinearEquiv.refl ℝ _, hasFDerivAt_id x, ?_, by simp, by simp⟩
  change 0 < (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _).det
  simp

/-- Postcomposing a $(K_O, K_I)$-quasiregular mapping by positive scalar multiplication preserves
$(K_O, K_I)$-quasiregularity. -/
theorem IsQuasiregularOn.comp_smul_left {n : ℕ} {K_O K_I c : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hf : IsQuasiregularOn K_O K_I f U) (hc : 0 < c) :
    IsQuasiregularOn K_O K_I (fun x ↦ c • f x) U := by
  rcases hf with ⟨hKO, hKI, hU, hcont, D, hD, hLp, hout, hin⟩
  refine ⟨hKO, hKI, hU, hcont.const_smul c, c • D, hD.const_smul c,
    fun L hL hLU ↦ (hLp L hL hLU).const_smul c, ?_, ?_⟩
  · filter_upwards [hout, hin] with x h1 h2
    exact (distortion_const_smul hc h1 h2).1
  · filter_upwards [hout, hin] with x h1 h2
    exact (distortion_const_smul hc h1 h2).2

/-- Positive scalar multiplication $x \mapsto c \cdot x$ ($c > 0$) on any open set
$U \subseteq \mathbb{R}^n$ is $(1, 1)$-quasiregular. -/
theorem isQuasiregularOn_const_smul {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {c : ℝ} (hc : 0 < c) : IsQuasiregularOn 1 1 (fun x ↦ c • x) U :=
  (isQuasiregularOn_id hU).comp_smul_left hc

/-- Precomposing a $(K_O, K_I)$-quasiregular mapping by positive scalar multiplication preserves
$(K_O, K_I)$-quasiregularity on the rescaled open domain $\{x \mid c \cdot x \in U\}$. -/
theorem IsQuasiregularOn.comp_smul_right {n : ℕ} {K_O K_I c : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hf : IsQuasiregularOn K_O K_I f U) (hc : 0 < c) :
    IsQuasiregularOn K_O K_I (fun x ↦ f (c • x)) {x | c • x ∈ U} := by
  rcases hf with ⟨hKO, hKI, hU, hcont, D, hD, hLp, hout, hin⟩
  let E := EuclideanSpace ℝ (Fin n)
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')
  let V : Set E := {x | c • x ∈ U}
  have hV : IsOpen V := hU.preimage e.continuous
  let a : ℝ≥0∞ := ENNReal.ofReal (|c⁻¹| ^ n)
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr
    (pow_pos (abs_pos.mpr (inv_ne_zero hc.ne')) n)).ne'
  have hatop : a ≠ ∞ := ENNReal.ofReal_ne_top
  have : (a • (volume : Measure E)).IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul _ ha0 hatop
  have hmap : Measure.map e volume = a • (volume : Measure E) := by
    ext s hs
    rw [Measure.map_apply e.continuous.measurable hs, _root_.smul_apply, smul_eq_mul]
    have hpre : (e ⁻¹' s) = c⁻¹ • s := by
      ext x
      simp only [mem_preimage, mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc.ne'), inv_inv]
      rfl
    rw [hpre, Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_pow]
  have hΦ : MeasurePreserving e volume (a • volume) := ⟨e.continuous.measurable, hmap⟩
  have hDa : TauCeti.HasWeakFDerivOn (a • volume) ⟨U, hU⟩ f D := by
    refine TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_
    obtain ⟨hcs, hfi, hDi, hint⟩ :=
      TauCeti.hasWeakLineDerivOn_iff_testFunction.1 (TauCeti.hasWeakFDerivOn_iff.1 hD v)
    have hsmul {h : E → E} (hh : LocallyIntegrableOn h U volume) :
        LocallyIntegrableOn h U (a • volume) := fun x hx ↦ by
      obtain ⟨t, ht, hti⟩ := hh x hx
      exact ⟨t, ht, by simpa [IntegrableOn] using hti.smul_measure hatop⟩
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2 ⟨hcs, hsmul hfi, hsmul hDi, fun φ ↦ ?_⟩
    rw [integral_smul_measure, integral_smul_measure, hint φ, smul_neg]
  have hD_comp : TauCeti.HasWeakFDerivOn volume ⟨V, hV⟩ (fun x ↦ f (c • x))
      (fun x ↦ c • D (c • x)) := by
    have h := hDa.comp_continuousLinearEquiv (U := ⟨V, hV⟩) e hΦ (fun _ hx ↦ hx)
    have hEq : (fun x ↦ (D (e x)).comp (e : E →L[ℝ] E)) = fun x ↦ c • D (c • x) := by
      funext x
      refine ContinuousLinearMap.ext fun v ↦ ?_
      change D (c • x) (c • v) = c • D (c • x) v
      rw [map_smul]
    rwa [hEq] at h
  have hmp_V : MeasurePreserving e (volume.restrict V) ((a • volume).restrict U) := by
    have himg : e '' V = U := by
      ext y
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨c⁻¹ • y, ?_, ?_⟩⟩
      · change c • c⁻¹ • y ∈ U
        rwa [smul_inv_smul₀ hc.ne']
      · change c • c⁻¹ • y = y
        exact smul_inv_smul₀ hc.ne' y
    simpa [himg] using measurePreserving_restrict_image_of_homeomorph (e := e.toHomeomorph) hΦ
      hV.measurableSet
  have hae_pull : ∀ᵐ x ∂(volume.restrict V),
      ‖D (c • x)‖ ^ n ≤ K_O * (D (c • x)).toLinearMap.det ∧
        (D (c • x)).toLinearMap.det ≤ K_I * (D (c • x)).minNorm ^ n := by
    have hU_ae : ∀ᵐ y ∂((a • volume).restrict U),
        ‖D y‖ ^ n ≤ K_O * (D y).toLinearMap.det ∧
          (D y).toLinearMap.det ≤ K_I * (D y).minNorm ^ n := by
      rw [Measure.restrict_smul]
      exact Measure.ae_smul_measure (hout.and hin) a
    exact hmp_V.quasiMeasurePreserving.ae hU_ae
  refine ⟨hKO, hKI, hV, hcont.comp e.continuous.continuousOn (fun _ hx ↦ hx),
    fun x ↦ c • D (c • x), hD_comp, fun L hL hLV ↦ ?_, ?_, ?_⟩
  · have hL' : IsCompact (e '' L) := hL.image e.continuous
    have hL'U : e '' L ⊆ U := by rintro _ ⟨x, hx, rfl⟩; exact hLV hx
    have hmem_a : MemLp D (n : ENNReal) ((a • volume).restrict (e '' L)) := by
      rw [Measure.restrict_smul]
      exact (hLp (e '' L) hL' hL'U).smul_measure hatop
    have hmem_comp : MemLp (D ∘ e) (n : ENNReal) (volume.restrict L) :=
      hmem_a.comp_measurePreserving
        (measurePreserving_restrict_image_of_homeomorph (e := e.toHomeomorph) hΦ
          hL.isClosed.measurableSet)
    exact hmem_comp.const_smul c
  · filter_upwards [hae_pull] with x ⟨h1, h2⟩
    exact (distortion_const_smul hc h1 h2).1
  · filter_upwards [hae_pull] with x ⟨h1, h2⟩
    exact (distortion_const_smul hc h1 h2).2

/-- Simultaneous positive left- and right-scaling $x \mapsto a \cdot f(b \cdot x)$ ($a, b > 0$)
preserves $(K_O, K_I)$-quasiregularity identically. -/
theorem IsQuasiregularOn.comp_smul_conj {n : ℕ} {K_O K_I a b : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hf : IsQuasiregularOn K_O K_I f U)
    (ha : 0 < a) (hb : 0 < b) :
    IsQuasiregularOn K_O K_I (fun x ↦ a • f (b • x)) {x | b • x ∈ U} :=
  (hf.comp_smul_right hb).comp_smul_left ha

/-- Postcomposing a $(K_O, K_I)$-quasiregular mapping by an orientation-preserving linear isometry
equivalence preserves $(K_O, K_I)$-quasiregularity. -/
theorem IsQuasiregularOn.comp_linearIsometryEquiv_left {n : ℕ} {K_O K_I : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hf : IsQuasiregularOn K_O K_I f U)
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hO : (O.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _).det = 1) :
    IsQuasiregularOn K_O K_I (fun x ↦ O (f x)) U := by
  rcases hf with ⟨hKO, hKI, hU, hcont, D, hD, hLp, hout, hin⟩
  let E := EuclideanSpace ℝ (Fin n)
  let Oclm : E →L[ℝ] E := (O : E →L[ℝ] E)
  let Lcomp : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := ContinuousLinearMap.compL ℝ E E E Oclm
  have hO_det : Oclm.toLinearMap.det = 1 := hO
  refine ⟨hKO, hKI, hU, O.continuous.comp_continuousOn hcont,
    fun x ↦ Oclm.comp (D x), hD.clm_comp Oclm,
    fun L hL hLU ↦ ?_, ?_, ?_⟩
  · exact Lcomp.comp_memLp' (hLp L hL hLU)
  · filter_upwards [hout] with x hx
    have hnorm : ‖Oclm.comp (D x)‖ = ‖D x‖ :=
      ContinuousLinearMap.opNorm_linearIsometryEquiv_comp O (D x)
    have hdet : (Oclm.comp (D x)).toLinearMap.det = (D x).toLinearMap.det := by
      rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hO_det, one_mul]
    rw [hnorm, hdet]
    exact hx
  · filter_upwards [hin] with x hx
    have hdet : (Oclm.comp (D x)).toLinearMap.det = (D x).toLinearMap.det := by
      rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hO_det, one_mul]
    rw [hdet, minNorm_linearIsometryEquiv_comp]
    exact hx

/-- Precomposing a $(K_O, K_I)$-quasiregular mapping by an orientation-preserving linear isometry
equivalence preserves $(K_O, K_I)$-quasiregularity on the preimage domain $O^{-1}(U)$. -/
theorem IsQuasiregularOn.comp_linearIsometryEquiv_right {n : ℕ} {K_O K_I : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hf : IsQuasiregularOn K_O K_I f U)
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hO : (O.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _).det = 1) :
    IsQuasiregularOn K_O K_I (fun x ↦ f (O x)) (O ⁻¹' U) := by
  rcases hf with ⟨hKO, hKI, hU, hcont, D, hD, hLp, hout, hin⟩
  let E := EuclideanSpace ℝ (Fin n)
  let V : Set E := O ⁻¹' U
  have hV : IsOpen V := hU.preimage O.continuous
  have hmp : MeasurePreserving O volume volume := O.measurePreserving
  have hmp_res : ∀ s : Set E, MeasurableSet s →
      MeasurePreserving O (volume.restrict s) (volume.restrict (O '' s)) := fun s hs ↦
    measurePreserving_restrict_image_of_homeomorph (e := O.toHomeomorph) hmp hs
  have hmp_V : MeasurePreserving O (volume.restrict V) (volume.restrict U) := by
    have himg : O '' V = U := O.surjective.image_preimage U
    simpa [himg] using hmp_res V hV.measurableSet
  let Oclm : E →L[ℝ] E := (O : E →L[ℝ] E)
  let Rcomp : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E E E).flip Oclm
  have hO_det : Oclm.toLinearMap.det = 1 := hO
  refine ⟨hKO, hKI, hV, hcont.comp O.continuous.continuousOn (mapsTo_preimage O U),
    fun x ↦ (D (O x)).comp Oclm,
    hD.comp_continuousLinearEquiv (U := ⟨V, hV⟩) O.toContinuousLinearEquiv hmp
      (mapsTo_preimage O U),
    fun L hL hLV ↦ ?_, ?_, ?_⟩
  · have hL' : IsCompact (O '' L) := hL.image O.continuous
    have hL'U : O '' L ⊆ U := image_subset_iff.mpr hLV
    have hcomp_Lp : MemLp (D ∘ O) (n : ENNReal) (volume.restrict L) :=
      (hLp (O '' L) hL' hL'U).comp_measurePreserving (hmp_res L hL.isClosed.measurableSet)
    exact Rcomp.comp_memLp' hcomp_Lp
  · filter_upwards [hmp_V.quasiMeasurePreserving.ae hout] with x hx
    have hnorm : ‖(D (O x)).comp Oclm‖ = ‖D (O x)‖ :=
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv (D (O x)) O
    have hdet : ((D (O x)).comp Oclm).toLinearMap.det = (D (O x)).toLinearMap.det := by
      rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hO_det, mul_one]
    rw [hnorm, hdet]
    exact hx
  · filter_upwards [hmp_V.quasiMeasurePreserving.ae hin] with x hx
    have hdet : ((D (O x)).comp Oclm).toLinearMap.det = (D (O x)).toLinearMap.det := by
      rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hO_det, mul_one]
    rw [hdet, minNorm_comp_linearIsometryEquiv]
    exact hx

/-- Open-cover gluing: if $f$ is $(K_O, K_I)$-quasiregular on every member of an arbitrary
indexed family of open sets $U_i$ (with $1 \le K_O, K_I$), then $f$ is $(K_O, K_I)$-quasiregular
on $\bigcup_i U_i$. -/
theorem isQuasiregularOn_of_isOpen_iUnion {n : ℕ} {ι : Type*} {K_O K_I : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : ι → Set (EuclideanSpace ℝ (Fin n))} (hKO : 1 ≤ K_O) (hKI : 1 ≤ K_I)
    (hf : ∀ i, IsQuasiregularOn K_O K_I f (U i)) :
    IsQuasiregularOn K_O K_I f (⋃ i, U i) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have hU_open : ∀ i, IsOpen (U i) := fun i ↦ (hf i).isOpen
  have hUnion_open : IsOpen (⋃ i, U i) := isOpen_iUnion hU_open
  let V : ι → Opens E := fun i ↦ ⟨U i, hU_open i⟩
  choose D_loc hD_loc hLp_loc hout_loc hin_loc using fun i ↦ (hf i).2.2.2.2
  obtain ⟨D, hD_sup, hD_ae⟩ := TauCeti.exists_hasWeakFDerivOn_iSup V D_loc hD_loc
  have hSup_eq : (⨆ i, V i : Opens E) = ⟨⋃ i, U i, hUnion_open⟩ := by
    apply SetLike.coe_injective; simp [V]
  have hD : TauCeti.HasWeakFDerivOn volume ⟨⋃ i, U i, hUnion_open⟩ f D := hSup_eq ▸ hD_sup
  have hcont : ContinuousOn f (⋃ i, U i) := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    exact ((hf i).continuousOn.continuousAt ((hU_open i).mem_nhds hxi)).continuousWithinAt
  have hLp : ∀ L : Set E, IsCompact L → L ⊆ ⋃ i, U i →
      MemLp D (n : ENNReal) (volume.restrict L) := by
    intro L hL hLU
    have hball : ∀ x ∈ L, ∃ i, ∃ r > 0, closedBall x r ⊆ U i := fun x hx ↦ by
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hLU hx)
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (hU_open i) x hxi
      exact ⟨i, r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hsub⟩
    choose idx rad hrad hsub using fun x : L ↦ hball x x.property
    obtain ⟨t, ht⟩ := hL.elim_finite_subcover (fun x : L ↦ ball (x : E) (rad x))
      (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hrad ⟨x, hx⟩)⟩)
    have hL_sub : L ⊆ ⋃ x ∈ t, closedBall (x : E) (rad x) :=
      ht.trans (iUnion₂_mono fun x _ ↦ ball_subset_closedBall)
    have hmem_piece : ∀ x : L,
        MemLp D (n : ENNReal) (volume.restrict (closedBall (x : E) (rad x))) := fun x ↦
      (hLp_loc (idx x) _ (isCompact_closedBall _ _) (hsub x)).ae_eq
        (ae_restrict_of_ae_restrict_of_subset (hsub x) (hD_ae (idx x)).symm)
    have hmem_fin : ∀ s : Finset L,
        MemLp D (n : ENNReal) (volume.restrict (⋃ x ∈ s, closedBall (x : E) (rad x))) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Measure.restrict_empty]
        simp [MemLp]
      | insert a s _ ih =>
        rw [Finset.set_biUnion_insert]
        exact ((hmem_piece a).add_measure ih).mono_measure (Measure.restrict_union_le _ _)
    exact (hmem_fin t).mono_measure (Measure.restrict_mono hL_sub le_rfl)
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
  have hUnion_eq : (⋃ i, U i) = ⋃ i ∈ T, U i := hT.symm
  refine ⟨hKO, hKI, hUnion_open, hcont, D, hD, hLp, ?_, ?_⟩
  · rw [hUnion_eq, ae_restrict_biUnion_iff U hTc]
    intro i _
    filter_upwards [hout_loc i, hD_ae i] with x hx heq
    rwa [heq]
  · rw [hUnion_eq, ae_restrict_biUnion_iff U hTc]
    intro i _
    filter_upwards [hin_loc i, hD_ae i] with x hx heq
    rwa [heq]

end InvarianceAndGluing

section LocallyBiLipschitzQuasiconformal

/-- Lusin $(N)$ property: a locally Lipschitz mapping on an open subset $U \subseteq \mathbb{R}^n$
maps every Lebesgue-null subset $Z \subseteq U$ to a Lebesgue-null set. -/
theorem measure_image_eq_zero_of_locallyLipschitzOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U Z : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hlip : LocallyLipschitzOn U f)
    (hZU : Z ⊆ U) (hZ0 : volume Z = 0) : volume (f '' Z) = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hloc : ∀ x : U, ∃ W : Set E, IsOpen W ∧ (x : E) ∈ W ∧ W ⊆ U ∧ ∃ K, LipschitzOnWith K f W :=
    fun x ↦ by
      obtain ⟨K, t, ht, hK⟩ := hlip x.property
      rw [hU.nhdsWithin_eq x.property] at ht
      obtain ⟨W, hW_sub, hW_open, hxW⟩ := _root_.mem_nhds_iff.mp ht
      exact ⟨W ∩ U, hW_open.inter hU, ⟨hxW, x.property⟩, inter_subset_right, K,
        hK.mono (inter_subset_left.trans hW_sub)⟩
  choose W hW_open hxW hWU K hK using hloc
  have hU_eq : (⋃ x : U, W x) = U :=
    Subset.antisymm (iUnion_subset hWU) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable W hW_open
  have hZ_eq : Z = ⋃ x ∈ T, Z ∩ W x := by
    rw [← inter_iUnion₂, hT, hU_eq, inter_eq_left.mpr hZU]
  rw [hZ_eq, image_iUnion₂, measure_biUnion_null_iff hTc]
  intro x _
  exact ((hK x).mono inter_subset_right).addHaar_image_eq_zero volume volume le_rfl
    (measure_mono_null inter_subset_left hZ0)

private lemma admissible_pullback_density_off_null {n : ℕ}
    {U Z : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ U)] [DecidablePred (· ∈ Z)]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {df : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    {Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))} {σ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hU : IsOpen U) (hlip : LocallyLipschitzOn U f) (hZm : MeasurableSet Z)
    (hdf : ∀ x ∈ U \ Z, HasFDerivAt f (df x : _ →L[ℝ] _) x)
    (hsupp : Metric.IsCurveFamilySupportedIn U Γ)
    (hσ_mem : σ ∈ admissibleDensities (Metric.pushforwardCurveFamily f Γ)) :
    (fun x ↦ if x ∈ U then
        (if x ∈ Z then ⊤ else σ (f x) * ENNReal.ofReal ‖fderiv ℝ f x‖) else 0) ∈
      admissibleDensities Γ := by
  let E := EuclideanSpace ℝ (Fin n)
  rcases mem_admissibleDensities_iff.mp hσ_mem with ⟨hσ_meas, hσ_adm⟩
  let ρ : E → ℝ≥0∞ :=
    fun x ↦ if x ∈ U then (if x ∈ Z then ⊤ else σ (f x) * ENNReal.ofReal ‖fderiv ℝ f x‖) else 0
  have hρ_meas : Measurable ρ := by
    refine measurable_of_restrict_of_restrict_compl hU.measurableSet ?_ ?_
    · have h1 : U.domRestrict ρ = fun x : U ↦
          if (x : E) ∈ Z then (⊤ : ℝ≥0∞) else σ (f x) * ENNReal.ofReal ‖fderiv ℝ f x‖ := by
        ext x; simp [ρ, x.property]
      rw [h1]
      have hcf : Continuous fun x : U ↦ f x :=
        continuousOn_iff_continuous_domRestrict.mp hlip.continuousOn
      have hfd_meas : Measurable fun x : U ↦ ‖fderiv ℝ f x‖ :=
        ((measurable_fderiv ℝ f).norm).comp measurable_subtypeVal
      exact Measurable.ite (hZm.preimage measurable_subtypeVal) measurable_const
        ((hσ_meas.comp hcf.measurable).mul hfd_meas.ennreal_ofReal)
    · have h2 : Uᶜ.domRestrict ρ = fun _ : (Uᶜ : Set E) ↦ (0 : ℝ≥0∞) := by
        ext x; have hx : (x : E) ∉ U := x.property; simp [ρ, hx]
      rw [h2]; exact measurable_const
  refine mem_admissibleDensities_iff.mpr ⟨hρ_meas, fun γ hγ hrect ↦ ?_⟩
  have hrect_pair := isRectifiableCurve_iff.mp hrect
  let L := (eVariationOn γ (Icc 0 1)).toReal
  let β₀ := naturalParameterization γ (Icc 0 1) 0; let β := f ∘ β₀
  have hKU : γ '' Icc 0 1 ⊆ U := (isCurveFamilySupportedIn_iff.mp hsupp γ hγ).image_subset
  obtain ⟨C, hC⟩ := (hlip.mono hKU).exists_lipschitzOnWith_of_compact
    (isCompact_Icc.image_of_continuousOn hrect_pair.1)
  have hβ₀_maps : MapsTo β₀ (Icc 0 L) (γ '' Icc 0 1) := fun s hs ↦ by
    obtain ⟨t, ht, rfl⟩ : s ∈ variationOnFromTo γ (Icc 0 1) 0 '' Icc 0 1 :=
      hrect.image_variationOnFromTo_Icc.symm ▸ hs
    exact ⟨t, ht, (hrect.naturalParameterization_variationOnFromTo ht).symm⟩
  have hL_nonneg : 0 ≤ L := ENNReal.toReal_nonneg
  have hβ_ac : AbsolutelyContinuousOnInterval β 0 L :=
    (show LipschitzOnWith (C * 1) β (uIcc 0 L) by
      rw [uIcc_of_le hL_nonneg]
      exact hC.comp hrect.lipschitzOnWith_naturalParameterization hβ₀_maps
    ).absolutelyContinuousOnInterval
  have hfγ_rect : IsRectifiableCurve (f ∘ γ) := isRectifiableCurve_iff.mpr
    ⟨hlip.continuousOn.comp hrect_pair.1 (isCurveFamilySupportedIn_iff.mp hsupp γ hγ),
      hC.comp_boundedVariationOn (mapsTo_image γ (Icc 0 1)) hrect_pair.2⟩
  have h1_le : 1 ≤ curveELIntegral σ (f ∘ γ) :=
    hσ_adm (f ∘ γ) (mem_pushforwardCurveFamily_iff.mpr ⟨γ, hγ, rfl⟩) hfγ_rect
  rcases hL_nonneg.eq_or_lt with hL0 | hL_pos
  · exfalso
    have hvar0 : eVariationOn γ (Icc 0 1) = 0 := by
      rw [← ENNReal.ofReal_toReal hrect_pair.2,
        show (eVariationOn γ (Icc 0 1)).toReal = 0 from hL0.symm, ENNReal.ofReal_zero]
    have hconst : ((f ∘ γ) '' Icc 0 1).Subsingleton := by
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
      exact congrArg f (edist_le_zero.mp (hvar0 ▸ eVariationOn.edist_le γ ht₁ ht₂))
    have hzero : curveELIntegral σ (f ∘ γ) = 0 := by
      rw [curveELIntegral_of_isRectifiableCurve hfγ_rect, eVariationOn.constant_on hconst,
        ENNReal.toReal_zero, Icc_self, Measure.restrict_singleton, Real.volume_singleton,
        zero_smul, lintegral_zero_measure]
    exact (zero_lt_one (α := ℝ≥0∞)).not_ge (hzero ▸ h1_le)
  · let φ := variationOnFromTo γ (Icc 0 1) 0
    have hφ_eqOn : EqOn (f ∘ γ) (β ∘ φ) (Icc 0 1) := fun t ht ↦
      congrArg f (hrect.naturalParameterization_variationOnFromTo ht).symm
    have hint_eq : curveELIntegral σ (f ∘ γ) =
        ∫⁻ s in Icc (0 : ℝ) L, σ (β s) * ENNReal.ofReal ‖deriv β s‖ := by
      rw [curveELIntegral_congr σ hφ_eqOn,
        curveELIntegral_comp_of_monotoneOn (uIcc_of_le hL_pos.le ▸ hβ_ac.boundedVariationOn)
          (uIcc_of_le hL_pos.le ▸ hβ_ac.continuousOn) hrect.continuousOn_variationOnFromTo
          hrect.monotoneOn_variationOnFromTo (variationOnFromTo.self γ (Icc 0 1) 0)
          (by dsimp only [φ, L]; rw [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self]),
        lintegral_naturalParameterization_eq_of_absolutelyContinuousOnInterval hL_pos.le hβ_ac σ]
    have hβ₀_lip : LipschitzOnWith 1 β₀ (uIcc 0 L) := by
      rw [uIcc_of_le hL_pos.le]; exact hrect.lipschitzOnWith_naturalParameterization
    have hae : ∀ᵐ s ∂volume.restrict (Icc 0 L),
        σ (β s) * ENNReal.ofReal ‖deriv β s‖ ≤ ρ (β₀ s) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have h0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
      have hL_ne : ∀ᵐ s : ℝ, s ≠ L := by simp [ae_iff, measure_singleton]
      filter_upwards [ae_differentiableAt_of_absolutelyContinuousOnInterval
        hβ₀_lip.absolutelyContinuousOnInterval, h0, hL_ne] with s hdiff hs0 hsL hs_mem
      have hβ₀_U : β₀ s ∈ U := hKU (hβ₀_maps hs_mem)
      by_cases hβ₀_Z : β₀ s ∈ Z
      · have hρ_top : ρ (β₀ s) = ⊤ := by
          change (if β₀ s ∈ U then if β₀ s ∈ Z then ⊤ else _ else 0) = ⊤
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hβ₀_U h,
            ite_eq_left_iff.mpr fun h ↦ absurd hβ₀_Z h]
        rw [hρ_top]; exact le_top
      · have hdβ₀ : DifferentiableAt ℝ β₀ s := hdiff (uIcc_of_le hL_pos.le ▸ hs_mem)
        have hchain : HasDerivAt β ((df (β₀ s) : E →L[ℝ] E) (deriv β₀ s)) s :=
          (hdf (β₀ s) ⟨hβ₀_U, hβ₀_Z⟩).comp_hasDerivAt s hdβ₀.hasDerivAt
        have hnhds : Icc 0 L ∈ 𝓝 s :=
          Icc_mem_nhds (lt_of_le_of_ne hs_mem.1 hs0.symm) (lt_of_le_of_ne hs_mem.2 hsL)
        have hnorm1 : ‖deriv β₀ s‖ ≤ 1 := by
          simpa using
            norm_deriv_le_of_lipschitzOn hnhds hrect.lipschitzOnWith_naturalParameterization
        have hnorm_β : ‖deriv β s‖ ≤ ‖fderiv ℝ f (β₀ s)‖ := by
          rw [hchain.deriv, ← (hdf (β₀ s) ⟨hβ₀_U, hβ₀_Z⟩).fderiv]
          exact ((fderiv ℝ f (β₀ s)).le_opNorm (deriv β₀ s)).trans
            (mul_le_of_le_one_right (norm_nonneg _) hnorm1)
        have hρ_val : ρ (β₀ s) = σ (β s) * ENNReal.ofReal ‖fderiv ℝ f (β₀ s)‖ := by
          change (if β₀ s ∈ U then if β₀ s ∈ Z then ⊤ else _ else 0) = _
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hβ₀_U h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hβ₀_Z]
          rfl
        rw [hρ_val]; exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hnorm_β) _
    exact h1_le.trans (hint_eq.trans_le
      ((lintegral_mono_ae hae).trans_eq (curveELIntegral_of_isRectifiableCurve hrect ρ).symm))

/-- Outer-dilatation modulus inequality for locally Lipschitz homeomorphisms differentiable off a
measurable null set: if $f : U \to V$ is locally Lipschitz and bijective between open subsets of
$\mathbb{R}^n$ ($n \ge 1$) with $Df(x) \in \mathrm{GL}_n(\mathbb{R})$ and $H_O(Df(x)) \le K_O$ on
$U \setminus Z$ where $Z$ is measurable and null, then $M(\Gamma) \le K_O M(f_*(\Gamma))$ for
every curve family $\Gamma$ supported in $U$. -/
theorem conformalModulusExt_le_mul_of_locallyLipschitz_off_null {n : ℕ} (hn : 0 < n)
    {U V Z : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {df : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    {K_O : ℝ} {Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hV : IsOpen V) (hbij : Set.BijOn f U V) (hlip : LocallyLipschitzOn U f)
    (hZm : MeasurableSet Z) (hZ0 : volume Z = 0)
    (hdf : ∀ x ∈ U \ Z, HasFDerivAt f (df x : _ →L[ℝ] _) x) (hK : 1 ≤ K_O)
    (hdil : ∀ x ∈ U \ Z, (df x).outerDilatation ≤ K_O)
    (hsupp : Metric.IsCurveFamilySupportedIn U Γ) :
    conformalModulusExt n Γ ≤
      ENNReal.ofReal K_O * conformalModulusExt n (Metric.pushforwardCurveFamily f Γ) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have hK_pos : 0 < ENNReal.ofReal K_O := ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hK)
  rw [conformalModulusExt_def n (pushforwardCurveFamily f Γ), conformalPModulusExt_def,
    curvePModulus_def, mul_comm (ENNReal.ofReal K_O),
    ← ENNReal.div_le_iff_le_mul (.inl hK_pos.ne') (.inl ENNReal.ofReal_ne_top)]
  refine le_sInf ?_; rintro _ ⟨σ, hσ_mem, rfl⟩
  rw [ENNReal.div_le_iff_le_mul (.inl hK_pos.ne') (.inl ENNReal.ofReal_ne_top), mul_comm]
  let ρ : E → ℝ≥0∞ :=
    fun x ↦ if x ∈ U then (if x ∈ Z then ⊤ else σ (f x) * ENNReal.ofReal ‖fderiv ℝ f x‖) else 0
  have hρ_adm : ρ ∈ admissibleDensities Γ :=
    admissible_pullback_density_off_null hU hlip hZm hdf hsupp hσ_mem
  have hmod_le : conformalModulusExt n Γ ≤ ∫⁻ x, ρ x ^ (n : ℝ) := by
    rw [conformalModulusExt_def, conformalPModulusExt_def, curvePModulus_def]
    exact sInf_le (mem_image_of_mem _ hρ_adm)
  refine hmod_le.trans ?_
  have hρ_pow_ae : (fun x ↦ ρ x ^ (n : ℝ)) =ᵐ[volume]
      (U \ Z).indicator (fun y ↦ (σ (f y) * ENNReal.ofReal ‖fderiv ℝ f y‖) ^ (n : ℝ)) := by
    filter_upwards [compl_mem_ae_iff.mpr hZ0] with x hxZ
    have hxZ' : x ∉ Z := hxZ
    by_cases hxU : x ∈ U
    · have hρx : ρ x = σ (f x) * ENNReal.ofReal ‖fderiv ℝ f x‖ := by
        change (if x ∈ U then if x ∈ Z then ⊤ else _ else 0) = _
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hxU h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hxZ']
      rw [hρx, indicator_of_mem (show x ∈ U \ Z from ⟨hxU, hxZ'⟩)]
    · have hρx : ρ x = 0 := by
        change (if x ∈ U then if x ∈ Z then ⊤ else _ else 0) = 0
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxU]
      rw [hρx, ENNReal.zero_rpow_of_pos (Nat.cast_pos.mpr hn),
        indicator_of_notMem (show x ∉ U \ Z from fun h ↦ hxU h.1)]
  rw [lintegral_congr_ae hρ_pow_ae, lintegral_indicator (hU.measurableSet.diff hZm)]
  let J : E → ℝ := fun x ↦ |LinearMap.det ((df x : E →L[ℝ] E) : E →ₗ[ℝ] E)|
  have hpt : ∀ x ∈ U \ Z, (σ (f x) * ENNReal.ofReal ‖fderiv ℝ f x‖) ^ (n : ℝ) ≤
      ENNReal.ofReal K_O * (ENNReal.ofReal (J x) * σ (f x) ^ (n : ℝ)) := by
    intro x hx
    rw [ENNReal.mul_rpow_of_nonneg _ _ (Nat.cast_nonneg n),
      ENNReal.rpow_natCast (ENNReal.ofReal _), ← ENNReal.ofReal_pow (norm_nonneg _),
      (hdf x hx).fderiv]
    have hop := (df x).opNorm_pow_eq_outerDilatation_mul_normDet
    rw [finrank_euclideanSpace_fin] at hop
    have hdet : ((df x : E →ₗ[ℝ] E)).normDet = J x := LinearMap.normDet_eq_abs_det _
    have hle : ‖(df x : E →L[ℝ] E)‖ ^ n ≤ K_O * J x := by
      rw [hop, hdet]; exact mul_le_mul_of_nonneg_right (hdil x hx) (abs_nonneg _)
    calc σ (f x) ^ (n : ℝ) * ENNReal.ofReal (‖(df x : E →L[ℝ] E)‖ ^ n)
        ≤ σ (f x) ^ (n : ℝ) * ENNReal.ofReal (K_O * J x) :=
          mul_le_mul_right (ENNReal.ofReal_le_ofReal hle) _
      _ = ENNReal.ofReal K_O * (ENNReal.ofReal (J x) * σ (f x) ^ (n : ℝ)) := by
          rw [ENNReal.ofReal_mul (zero_le_one.trans hK)]; ac_rfl
  calc ∫⁻ x in U \ Z, (σ (f x) * ENNReal.ofReal ‖fderiv ℝ f x‖) ^ (n : ℝ)
      ≤ ∫⁻ x in U \ Z, ENNReal.ofReal K_O * (ENNReal.ofReal (J x) * σ (f x) ^ (n : ℝ)) :=
        setLIntegral_mono' (hU.measurableSet.diff hZm) hpt
    _ = ENNReal.ofReal K_O * ∫⁻ x in U \ Z, ENNReal.ofReal (J x) * σ (f x) ^ (n : ℝ) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal K_O * ∫⁻ y in f '' (U \ Z), σ y ^ (n : ℝ) := by
        rw [← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
          (hU.measurableSet.diff hZm) (fun x hx ↦ (hdf x hx).hasFDerivWithinAt)
          (hbij.injOn.mono sdiff_subset) (fun y ↦ σ y ^ (n : ℝ))]
    _ ≤ ENNReal.ofReal K_O * ∫⁻ y in V, σ y ^ (n : ℝ) :=
        mul_le_mul_right
          (lintegral_mono_set ((image_mono sdiff_subset).trans_eq hbij.image_eq)) _
    _ ≤ ENNReal.ofReal K_O *
          ((∫⁻ y in V, σ y ^ (n : ℝ)) + ∫⁻ y in Vᶜ, σ y ^ (n : ℝ)) := by
        gcongr; exact le_self_add
    _ = ENNReal.ofReal K_O * ∫⁻ y, σ y ^ (n : ℝ) := by
        rw [lintegral_add_compl _ hV.measurableSet]

/-- Locally bi-Lipschitz criterion for geometric $K$-quasiconformality: a locally bi-Lipschitz
homeomorphism $f : U \to V$ between open subsets of $\mathbb{R}^n$ ($n \ge 1$) that is Fréchet
differentiable off a measurable null set $Z$ with $H_O(Df(x)) \le K$ and $H_I(Df(x)) \le K$ on
$U \setminus Z$ is $K$-quasiconformal. -/
theorem isQuasiconformalMapOn_of_locallyLipschitz_off_null {n : ℕ} (hn : 0 < n)
    {U V Z : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {df : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    {K : ℝ} (hU : IsOpen U) (hV : IsOpen V) (hbij : Set.BijOn f U V)
    (hlip : LocallyLipschitzOn U f) (hlip_inv : LocallyLipschitzOn V (Function.invFunOn f U))
    (hZm : MeasurableSet Z) (hZ0 : volume Z = 0)
    (hdf : ∀ x ∈ U \ Z, HasFDerivAt f (df x : _ →L[ℝ] _) x) (hK : 1 ≤ K)
    (hdil_out : ∀ x ∈ U \ Z, (df x).outerDilatation ≤ K)
    (hdil_in : ∀ x ∈ U \ Z, (df x).innerDilatation ≤ K) :
    IsQuasiconformalMapOn K f U V := by
  let E := EuclideanSpace ℝ (Fin n)
  let g := Function.invFunOn f U
  have hinv := hbij.invOn_invFunOn
  have hbij_g : BijOn g V U := hinv.symm.bijOn hbij.surjOn.mapsTo_invFunOn hbij.mapsTo
  let Z' : Set E := f '' (U ∩ Z)
  have hZ'_eq : Z' = V ∩ g ⁻¹' Z := by
    ext y
    refine ⟨fun ⟨x, ⟨hxU, hxZ⟩, hxy⟩ ↦ hxy ▸ ⟨hbij.mapsTo hxU, ?_⟩,
      fun ⟨hyV, hyZ⟩ ↦ ⟨g y, ⟨hbij.surjOn.mapsTo_invFunOn hyV, hyZ⟩, hinv.2 hyV⟩⟩
    change Function.invFunOn f U (f x) ∈ Z
    rwa [hinv.1 hxU]
  have hZ'm : MeasurableSet Z' := by
    rw [hZ'_eq]
    have hgV : Measurable (V.domRestrict g) :=
      (continuousOn_iff_continuous_domRestrict.mp hlip_inv.continuousOn).measurable
    have himg : Subtype.val '' ((V.domRestrict g) ⁻¹' Z) = V ∩ g ⁻¹' Z := by
      ext y
      refine ⟨fun ⟨⟨z, hzV⟩, hzZ, hzy⟩ ↦ hzy ▸ ⟨hzV, hzZ⟩,
        fun ⟨hyV, hyZ⟩ ↦ ⟨⟨y, hyV⟩, hyZ, rfl⟩⟩
    rw [← himg]
    exact (MeasurableEmbedding.subtypeVal hV.measurableSet).measurableSet_image.mpr
      (hZm.preimage hgV)
  have hZ'0 : volume Z' = 0 :=
    measure_image_eq_zero_of_locallyLipschitzOn hU hlip inter_subset_left
      (measure_mono_null inter_subset_right hZ0)
  have hgx_mem : ∀ y ∈ V \ Z', g y ∈ U \ Z := fun y ⟨hyV, hyZ'⟩ ↦
    ⟨hbij.surjOn.mapsTo_invFunOn hyV, fun hgZ ↦
      hyZ' (hZ'_eq.symm ▸ ⟨hyV, hgZ⟩)⟩
  have hdg : ∀ y ∈ V \ Z', HasFDerivAt g ((df (g y)).symm : E →L[ℝ] E) y := fun y hy ↦ by
    have hcont_y : ContinuousAt g y := hlip_inv.continuousOn.continuousAt (hV.mem_nhds hy.1)
    have hfg : ∀ᶠ w in 𝓝 y, f (g w) = w :=
      eventually_of_mem (hV.mem_nhds hy.1) fun w hw ↦ hinv.2 hw
    exact HasFDerivAt.of_local_left_inverse hcont_y (hdf (g y) (hgx_mem y hy)) hfg
  have hdg_dil : ∀ y ∈ V \ Z', ((df (g y)).symm).outerDilatation ≤ K := fun y hy ↦ by
    rw [ContinuousLinearEquiv.outerDilatation_symm]
    exact hdil_in (g y) (hgx_mem y hy)
  refine ⟨hK, hU, hV, hbij, hlip.continuousOn, hlip_inv.continuousOn, fun Γ hΓ ↦ ⟨?_, ?_⟩⟩
  · exact conformalModulusExt_le_mul_of_locallyLipschitz_off_null hn hU hV hbij hlip hZm hZ0
      hdf hK hdil_out hΓ
  · have hle := conformalModulusExt_le_mul_of_locallyLipschitz_off_null hn hV hU hbij_g hlip_inv
      hZ'm hZ'0 hdg hK hdg_dil (hΓ.pushforward hbij.mapsTo)
    have hgf : EqOn (g ∘ f) id U := fun x hx ↦ hinv.1 hx
    have hcongr : conformalModulusExt n (pushforwardCurveFamily g (pushforwardCurveFamily f Γ)) =
        conformalModulusExt n Γ := by
      rw [← pushforwardCurveFamily_comp, conformalModulusExt_pushforward_congr hgf hΓ,
        pushforwardCurveFamily_id]
    rwa [hcongr] at hle

end LocallyBiLipschitzQuasiconformal

section SpatialWitnesses

private lemma det_diag_fin3 {T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (d : Fin 3 → ℝ) (hT : ∀ (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3), T x i = d i * x i) :
    T.det = d 0 * d 1 * d 2 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b T = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    change (T (EuclideanSpace.basisFun (Fin 3) ℝ j)) i = _
    rw [hT, EuclideanSpace.basisFun_apply]
    rcases eq_or_ne i j with rfl | hij <;> simp [*]
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal, Fin.prod_univ_three]

/-- Concrete positive witness on $\mathbb{R}^3$: for every $K \ge 1$, the uniaxial spatial stretch
`ContinuousLinearEquiv.spatialStretchEquiv K` is $(K^2, K)$-quasiregular on $\mathbb{R}^3$. -/
theorem isQuasiregularOn_spatialStretchEquiv {K : ℝ} (hK : 1 ≤ K) :
    IsQuasiregularOn (K ^ 2) K
      (ContinuousLinearEquiv.spatialStretchEquiv K (zero_lt_one.trans_le hK)) univ := by
  let e := ContinuousLinearEquiv.spatialStretchEquiv K (zero_lt_one.trans_le hK)
  have hdet : 0 < (e : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).det := by
    have hd := det_diag_fin3 (T := (e : _ →ₗ[ℝ] _)) ![K, 1, 1] fun x i ↦
      ContinuousLinearEquiv.spatialStretchEquiv_apply K (zero_lt_one.trans_le hK) x i
    rw [hd]; simp [zero_lt_one.trans_le hK]
  have hlip : LocallyLipschitzOn univ (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
    (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      |>.lipschitzWith.locallyLipschitz.locallyLipschitzOn
  refine isQuasiregularOn_of_locallyLipschitzOn_off_null_equiv (Z := ∅)
    (by nlinarith) hK isOpen_univ hlip measure_empty fun x _ ↦
    ⟨e, e.hasFDerivAt, hdet,
      (ContinuousLinearEquiv.outerDilatation_spatialStretchEquiv hK).le,
      (ContinuousLinearEquiv.innerDilatation_spatialStretchEquiv hK).le⟩

/-- For every $K \ge 1$, `ContinuousLinearEquiv.spatialStretchEquiv K` is quasiregular on
$\mathbb{R}^3$. -/
theorem isQuasiregular_spatialStretchEquiv {K : ℝ} (hK : 1 ≤ K) :
    IsQuasiregular
      (ContinuousLinearEquiv.spatialStretchEquiv K (zero_lt_one.trans_le hK)) univ :=
  (isQuasiregularOn_spatialStretchEquiv hK).isQuasiregular

/-- Coordinate reflection $(x_0, x_1, x_2) \mapsto (-x_0, x_1, x_2)$ on $\mathbb{R}^3$. -/
noncomputable def spatialReflection :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 3 ↦ (![-1, 1, 1] : Fin 3 → ℝ) i * x i
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp [mul_left_comm] }

/-- Definitional coordinate formula for `MeasureTheory.spatialReflection`. -/
@[simp, grind =] lemma spatialReflection_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    spatialReflection x i = (![-1, 1, 1] : Fin 3 → ℝ) i * x i := rfl

/-- Concrete negative witness on $\mathbb{R}^3$: the orientation-reversing reflection
$(x_0, x_1, x_2) \mapsto (-x_0, x_1, x_2)$ is not $(K_O, K_I)$-quasiregular on $\mathbb{R}^3$ for
any $K_O, K_I \in \mathbb{R}$. -/
theorem not_isQuasiregularOn_spatialReflection (K_O K_I : ℝ) :
    ¬ IsQuasiregularOn K_O K_I spatialReflection univ := by
  rintro ⟨hKO, _, hU, _, D, hD, _, hout, _⟩
  have hD_ae : D =ᵐ[volume.restrict univ] fderiv ℝ spatialReflection :=
    hD.ae_eq_fderiv (by
      rw [show fderiv ℝ spatialReflection = fun _ ↦ spatialReflection from
        funext fun _ ↦ spatialReflection.fderiv]
      exact locallyIntegrableOn_const _)
      fun _ _ ↦ spatialReflection.differentiableAt
  have hdet : spatialReflection.toLinearMap.det = -1 := by
    have hd := det_diag_fin3 (T := spatialReflection.toLinearMap) ![-1, 1, 1]
      spatialReflection_apply
    rw [hd]; norm_num
  have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
      ‖spatialReflection‖ ^ 3 ≤ K_O * (-1) := by
    rw [Measure.restrict_univ] at hout hD_ae
    filter_upwards [hout, hD_ae] with x hx heq
    rw [heq, spatialReflection.fderiv, hdet] at hx
    exact hx
  obtain ⟨_, hle⟩ := hae.exists
  have hnonneg : 0 ≤ ‖spatialReflection‖ ^ 3 := pow_nonneg (norm_nonneg _) 3
  linarith

/-- Concrete negative witness on $\mathbb{R}^3$: the reflection
$(x_0, x_1, x_2) \mapsto (-x_0, x_1, x_2)$ is not quasiregular on $\mathbb{R}^3$. -/
theorem not_isQuasiregular_spatialReflection :
    ¬ IsQuasiregular spatialReflection univ :=
  fun ⟨K, hK⟩ ↦ not_isQuasiregularOn_spatialReflection K K hK

end SpatialWitnesses

end MeasureTheory
