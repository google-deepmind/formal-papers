module

public import TauCeti.Geometry.Manifold.Distribution.VectorBundle
public import TauCeti.Geometry.Manifold.Foliation.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Symplectic Orthogonal Distributions and Leafwise-Constant Functions

Under standard Lean axioms, this module develops the bundle-level theory of symplectic orthogonal
complements of tangent distributions and leafwise-constant functions along a foliation:

1. **Symplectic orthogonal complement of a distribution**:
   `TauCeti.SmoothTwoForm.IsNondegenerate.distributionOrthogonal` assigns to a tangent
   distribution `D` on `(M, σ)` the fiberwise symplectic orthogonal complement
   `x ↦ (hσ.symplecticFormAt x).orthogonal (D x)`. When `M` is modelled on a finite-dimensional
   space `E` and `F` is a `C^n` foliation of rank `k` (`n ≤ ∞`), the symplectic orthogonal
   distribution `hσ.distributionOrthogonal F.distribution` is itself a `C^n` distribution of rank
   `finrank ℝ E - k`.
2. **Leafwise-constant functions**:
   `TauCeti.Foliation.IsLeafwiseConstant` and `TauCeti.Foliation.IsLeafwiseConstantOn`
   characterize functions whose manifold directional derivative `mvfderiv` annihilates the tangent
   distribution of a foliation `F`, together with linearity, real postcomposition, and the
   symplectic bridge identifying leafwise-constant functions with functions whose Hamiltonian
   vector field lies in `hσ.distributionOrthogonal F.distribution`.

## Main declarations

* `TauCeti.SmoothTwoForm.IsNondegenerate.distributionOrthogonal`
* `TauCeti.SmoothTwoForm.IsNondegenerate.isContMDiffDistribution_distributionOrthogonal`
* `TauCeti.Foliation.IsLeafwiseConstant`, `TauCeti.Foliation.IsLeafwiseConstantOn`
* `TauCeti.SmoothTwoForm.IsNondegenerate.hamiltonianVectorField_mem_distributionOrthogonal_iff`
* `TauCeti.SmoothTwoForm.IsNondegenerate.isLeafwiseConstant_iff_hamiltonianVectorField_mem`
* `TauCeti.SmoothTwoForm.IsNondegenerate.isLeafwiseConstantOn_iff_hamiltonianVectorField_mem`

## References

* P. Libermann, C.-M. Marle, *Symplectic Geometry and Analytical Mechanics*, Reidel, 1987,
  Chapter III.
* Prosper Rosaire Mama Assandje, Frédéric Barbaresco, Romain Nimpa Pefoukeu, Michel Bertrand
  Djiadeu Ngaha, Nozah Mba Frankel, *Geometric Dissipation Structures and the Koszul Form*,
  arXiv:2609.30976 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti
open scoped ContDiff Manifold Topology

/-! ### 1. Symplectic orthogonal complement of a distribution -/

namespace TauCeti.SmoothTwoForm

section DistributionOrthogonal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The pointwise symplectic orthogonal complement `D^σ` of a tangent distribution `D` with
respect to a fiberwise nondegenerate smooth two-form `σ`: at `x`, it equals
`(hσ.symplecticFormAt x).orthogonal (D x)`. -/
def IsNondegenerate.distributionOrthogonal {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) (x : M) :
    Submodule ℝ (TangentSpace I x) :=
  (hσ.symplecticFormAt x).orthogonal (D x)

/-- Definitional unfolding of `TauCeti.SmoothTwoForm.IsNondegenerate.distributionOrthogonal`. -/
theorem IsNondegenerate.distributionOrthogonal_def {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) (D : Π x : M, Submodule ℝ (TangentSpace I x)) (x : M) :
    hσ.distributionOrthogonal D x = (hσ.symplecticFormAt x).orthogonal (D x) := by
  rfl

/-- Membership in `hσ.distributionOrthogonal D x`, tested on the first argument of `σ`. -/
@[simp]
theorem IsNondegenerate.mem_distributionOrthogonal_iff {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) {D : Π x : M, Submodule ℝ (TangentSpace I x)} {x : M}
    {v : TangentSpace I x} :
    v ∈ hσ.distributionOrthogonal D x ↔
      ∀ w ∈ D x, SmoothBundleForm.eval₂ σ x w v = 0 := by
  rw [IsNondegenerate.distributionOrthogonal_def, SymplecticForm.mem_orthogonal_iff]
  simp only [IsNondegenerate.symplecticFormAt_apply]

/-- Membership in `hσ.distributionOrthogonal D x`, tested on the second argument of `σ`. -/
theorem IsNondegenerate.mem_distributionOrthogonal_iff' {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) {D : Π x : M, Submodule ℝ (TangentSpace I x)} {x : M}
    {v : TangentSpace I x} :
    v ∈ hσ.distributionOrthogonal D x ↔
      ∀ w ∈ D x, SmoothBundleForm.eval₂ σ x v w = 0 := by
  rw [IsNondegenerate.distributionOrthogonal_def, SymplecticForm.mem_orthogonal_iff']
  simp only [IsNondegenerate.symplecticFormAt_apply]

/-- Taking the symplectic orthogonal complement reverses inclusion of distributions. -/
theorem IsNondegenerate.distributionOrthogonal_le {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) {D D' : Π x : M, Submodule ℝ (TangentSpace I x)}
    (h : ∀ x, D x ≤ D' x) (x : M) :
    hσ.distributionOrthogonal D' x ≤ hσ.distributionOrthogonal D x :=
  (hσ.symplecticFormAt x).orthogonal_le (h x)

/-- Every distribution is contained in its double symplectic orthogonal complement. -/
theorem IsNondegenerate.le_distributionOrthogonal_distributionOrthogonal
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) (x : M) :
    D x ≤ hσ.distributionOrthogonal (hσ.distributionOrthogonal D) x :=
  (hσ.symplecticFormAt x).le_orthogonal_orthogonal

/-- The symplectic orthogonal complement of the zero distribution is the full tangent bundle. -/
@[simp]
theorem IsNondegenerate.distributionOrthogonal_bot {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) :
    hσ.distributionOrthogonal (fun _ : M ↦ ⊥) = fun _ : M ↦ ⊤ := by
  funext x
  exact (hσ.symplecticFormAt x).orthogonal_bot

/-- The symplectic orthogonal complement of the full tangent bundle is the zero distribution. -/
@[simp]
theorem IsNondegenerate.distributionOrthogonal_top {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) :
    hσ.distributionOrthogonal (fun _ : M ↦ ⊤) = fun _ : M ↦ ⊥ := by
  funext x
  exact (hσ.symplecticFormAt x).orthogonal_top

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- On a manifold modelled on a finite-dimensional space, taking the symplectic orthogonal
complement twice recovers the original distribution. -/
@[simp]
theorem IsNondegenerate.distributionOrthogonal_distributionOrthogonal
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) :
    hσ.distributionOrthogonal (hσ.distributionOrthogonal D) = D := by
  funext x
  exact (hσ.symplecticFormAt x).orthogonal_orthogonal (D x)

/-- Pointwise dimension of the symplectic orthogonal complement:
`dim (D^σ)_x = dim E - dim D_x`. -/
theorem IsNondegenerate.finrank_distributionOrthogonal {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) (D : Π x : M, Submodule ℝ (TangentSpace I x)) (x : M) :
    finrank ℝ (hσ.distributionOrthogonal D x) = finrank ℝ E - finrank ℝ (D x) := by
  rw [IsNondegenerate.distributionOrthogonal_def, SymplecticForm.finrank_orthogonal,
    finrank_tangentSpace]

/-- Complementary dimension identity for a distribution and its symplectic orthogonal complement:
`dim D_x + dim (D^σ)_x = dim E`. -/
theorem IsNondegenerate.finrank_add_finrank_distributionOrthogonal {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) (D : Π x : M, Submodule ℝ (TangentSpace I x)) (x : M) :
    finrank ℝ (D x) + finrank ℝ (hσ.distributionOrthogonal D x) = finrank ℝ E := by
  rw [IsNondegenerate.distributionOrthogonal_def, SymplecticForm.finrank_add_finrank_orthogonal,
    finrank_tangentSpace]

/-- For a constant symplectic form on a finite-dimensional vector space, the bundle symplectic
orthogonal complement of a constant distribution is the constant linear symplectic complement. -/
@[simp]
theorem IsNondegenerate.distributionOrthogonal_constSmooth {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (omegaForm : SymplecticForm V) (L : Submodule ℝ V) (x : V) :
    (SymplecticForm.isNondegenerate_constSmooth omegaForm).distributionOrthogonal
        (fun _ : V ↦ L) x = omegaForm.orthogonal L :=
  (IsNondegenerate.distributionOrthogonal_def _
    (fun y : V ↦ (L : Submodule ℝ (TangentSpace 𝓘(ℝ, V) y))) x).trans
    (congrArg (·.orthogonal L)
      (SymplecticForm.isNondegenerate_constSmooth_symplecticFormAt omegaForm x))

/-! #### Regularity and rank of `D^σ` for a foliation -/

/-- Near any point `x₀`, a `C^n` local frame of `D` read through the symplectic flat map and a
tangent-bundle trivialization produces a `C^(min n ∞)` family of continuous linear maps into
`Fin k → ℝ` whose kernel at each nearby point represents `D^σ` in trivialization coordinates. -/
private theorem exists_contMDiffOn_submersionOp_distributionOrthogonal
    {n : ℕ∞ω} {k : ℕ} {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    (hD : IsContMDiffDistribution I n k D) (x₀ : M) :
    ∃ (U : Set M) (B : M → E →L[ℝ] (Fin k → ℝ)),
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ (trivializationAt E (TangentSpace I) x₀).baseSet ∧
      ContMDiffOn I 𝓘(ℝ, E →L[ℝ] (Fin k → ℝ)) (min n ∞) B U ∧
      Function.Surjective (B x₀) ∧
      ∀ y ∈ U, ∀ v : TangentSpace I y,
        v ∈ hσ.distributionOrthogonal D y ↔
          B y ((trivializationAt E (TangentSpace I) x₀ ⟨y, v⟩).2) = 0 := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hmin_inf : min n ∞ + 1 ≤ ∞ := by
    calc min n ∞ + 1 ≤ ∞ + 1 := by gcongr; exact inf_le_right
      _ = ∞ := by simp
  let : IsManifold I (min n ∞ + 1) M := IsManifold.of_le hmin_inf
  let : ContMDiffVectorBundle (min n ∞) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨U₀, hU₀, hx₀U₀, X, hX⟩ := isContMDiffDistribution_iff.mp hD x₀
  let e := trivializationAt E (TangentSpace I) x₀
  have hxe : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let U := U₀ ∩ e.baseSet
  have hU : IsOpen U := hU₀.inter e.open_baseSet
  have hx₀U : x₀ ∈ U := ⟨hx₀U₀, hxe⟩
  have hUe : U ⊆ e.baseSet := inter_subset_right
  let α : Fin k → M → E →L[ℝ] ℝ := fun i y ↦ (σ.flat y (X i y)).comp (e.symmL ℝ y)
  have hα_cont : ∀ i : Fin k, ContMDiffOn I 𝓘(ℝ, E →L[ℝ] ℝ) (min n ∞) (α i) U := by
    intro i
    have hflat_n : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) (min n ∞)
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (σ.flat y)) U :=
      (σ.contMDiff_flat.of_le inf_le_right).contMDiffOn
    have hXi_n : ContMDiffOn I I.tangent (min n ∞) (T% (X i)) U :=
      ((hX.contMDiffOn i).of_le inf_le_left).mono inter_subset_left
    have hcov : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (min n ∞)
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (σ.flat y (X i y))) U :=
      hflat_n.clm_bundle_apply hXi_n
    let e' := trivializationAt ℝ (Bundle.Trivial M ℝ) x₀
    let eh := e.continuousLinearMap (RingHom.id ℝ) e'
    have hcov_triv := (eh.contMDiffOn_iff
      (f := fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (σ.flat y (X i y)))
      (fun y hy ↦ eh.mem_source.mpr (by
        simp [eh, e', Trivial.eq_trivialization M ℝ, hUe hy]))).mp hcov
    refine hcov_triv.2.congr fun y hy ↦ ?_
    ext w
    simp [eh, e', α, Bundle.Trivialization.continuousLinearMap_apply,
      Trivial.eq_trivialization M ℝ]
  let singleL : Fin k → ℝ →L[ℝ] (Fin k → ℝ) := fun i ↦
    (LinearMap.single ℝ (fun _ : Fin k ↦ ℝ) i).toContinuousLinearMap
  let B : M → E →L[ℝ] (Fin k → ℝ) := fun y ↦ ∑ i : Fin k, (singleL i).comp (α i y)
  have hB_cont : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] (Fin k → ℝ)) (min n ∞) B U := by
    intro y hy
    refine (ContMDiffAt.sum fun i _ ↦ ?_).contMDiffWithinAt
    exact (ContinuousLinearMap.compL ℝ E ℝ (Fin k → ℝ) (singleL i)).contDiff.comp_contMDiffAt
      ((hα_cont i y hy).contMDiffAt (hU.mem_nhds hy))
  have hB_apply (y : M) (w : E) (i : Fin k) :
      B y w i = SmoothBundleForm.eval₂ σ y (X i y) (e.symmL ℝ y w) := by
    simp [B, singleL, α, Pi.single_apply]
  have hli_dual : LinearIndependent ℝ (fun i : Fin k ↦ (α i x₀ : E →ₗ[ℝ] ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hflat_zero : σ.flat x₀ (∑ j, c j • X j x₀) = 0 := by
      ext v
      have hcv := LinearMap.congr_fun hc ((e.continuousLinearMapAt ℝ x₀) v)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        smul_eq_mul, LinearMap.zero_apply, α, ContinuousLinearMap.comp_apply,
        e.symmL_continuousLinearMapAt hxe] at hcv
      simpa using hcv
    have hsum_zero : ∑ j, c j • X j x₀ = 0 :=
      (hσ.isInvertible_flat x₀).injective (hflat_zero.trans (map_zero _).symm)
    exact Fintype.linearIndependent_iff.1 (hX.linearIndependent hx₀U₀) c hsum_zero i
  obtain ⟨u, hu⟩ := hli_dual.exists_forall_apply_eq_ite_of_dual
  have hB_surj : Function.Surjective (B x₀) := by
    intro z
    refine ⟨∑ j, z j • u j, funext fun i ↦ ?_⟩
    have hui : ∀ j : Fin k, α i x₀ (u j) = if i = j then 1 else 0 := hu i
    simp [B, singleL, Pi.single_apply, map_sum, map_smul, smul_eq_mul, hui]
  refine ⟨U, B, hU, hx₀U, hUe, hB_cont, hB_surj, fun y hy v ↦ ?_⟩
  rw [hσ.mem_distributionOrthogonal_iff, ← hX.span_eq hy.1]
  simp only [Submodule.mem_span_range_iff_exists_fun, forall_exists_index,
    forall_apply_eq_imp_iff, funext_iff, hB_apply, Pi.zero_apply]
  have hv_symm :
      e.symmL ℝ y (trivializationAt E (TangentSpace I) x₀ ⟨y, v⟩).2 = v := by
    rw [e.symmL_apply hy.2]
    exact (e.continuousLinearEquivAt ℝ y hy.2).symm_apply_apply v
  rw [hv_symm]
  constructor
  · intro hv i
    have hvi := hv (Pi.single i 1)
    simpa [Pi.single_apply] using hvi
  · intro hv c
    have hsum : SmoothBundleForm.eval₂ σ y (∑ i, c i • X i y) v =
        ∑ i, c i * SmoothBundleForm.eval₂ σ y (X i y) v := by
      rw [← SmoothForm.bilinFormAt_apply, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, SmoothForm.bilinFormAt_apply, smul_eq_mul]
    rw [hsum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hv i, mul_zero]

/-- If `F` is a `C^n` foliation of rank `k` on a manifold `M` modelled on a finite-dimensional
space `E`, then its symplectic orthogonal distribution `hσ.distributionOrthogonal F.distribution` is
a `C^(min n ∞)` distribution of rank `finrank ℝ E - k`. -/
theorem IsNondegenerate.isContMDiffDistribution_distributionOrthogonal_min
    {n : ℕ∞ω} [IsManifold I (n + 1) M] {k : ℕ} {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) (F : Foliation I n M k) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    IsContMDiffDistribution I (min n ∞) (finrank ℝ E - k)
      (hσ.distributionOrthogonal F.distribution) := by
  classical
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hmin_inf : min n ∞ + 1 ≤ ∞ := by
    calc min n ∞ + 1 ≤ ∞ + 1 := by gcongr; exact inf_le_right
      _ = ∞ := by simp
  let : IsManifold I (min n ∞ + 1) M := IsManifold.of_le hmin_inf
  let : ContMDiffVectorBundle (min n ∞) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  rw [isContMDiffDistribution_iff]
  intro x₀
  obtain ⟨U, B, hU, hx₀U, hUe, hB_cont, hB_surj, hker⟩ :=
    exists_contMDiffOn_submersionOp_distributionOrthogonal hσ F.isContMDiffDistribution x₀
  let e := trivializationAt E (TangentSpace I) x₀
  let K₀ : Submodule ℝ E := LinearMap.ker (B x₀ : E →ₗ[ℝ] (Fin k → ℝ))
  choose r hr using hB_surj
  have hB_surj' : Function.Surjective (B x₀ : E →ₗ[ℝ] (Fin k → ℝ)) := fun w ↦ ⟨r w, hr w⟩
  let R : (Fin k → ℝ) →L[ℝ] E :=
    ∑ i : Fin k, (ContinuousLinearMap.proj i).smulRight (r (Pi.single i 1))
  have hBR : ∀ w : Fin k → ℝ, B x₀ (R w) = w := by
    intro w
    have hw : w = ∑ i : Fin k, w i • Pi.single (M := fun _ : Fin k ↦ ℝ) i 1 := by
      ext j
      simp [Pi.single_apply]
    conv_rhs => rw [hw]
    simp only [R, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hr]
  let P₀ : E →L[ℝ] K₀ :=
    (ContinuousLinearMap.id ℝ E - R.comp (B x₀)).codRestrict K₀ fun v ↦ by
      simp [K₀, hBR]
  let inlK : K₀ →L[ℝ] K₀ × (Fin k → ℝ) := ContinuousLinearMap.inl ℝ K₀ (Fin k → ℝ)
  let inrK : (Fin k → ℝ) →L[ℝ] K₀ × (Fin k → ℝ) := ContinuousLinearMap.inr ℝ K₀ (Fin k → ℝ)
  let S : M → E →L[ℝ] (K₀ × (Fin k → ℝ)) := fun y ↦ inlK.comp P₀ + inrK.comp (B y)
  have hS_apply (y : M) (v : E) : S y v = (P₀ v, B y v) := by
    simp [S, inlK, inrK]
  have hS_cont : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] (K₀ × (Fin k → ℝ))) (min n ∞) S U := by
    intro y hy
    exact (contMDiffAt_const.add
      ((ContinuousLinearMap.compL ℝ E (Fin k → ℝ) (K₀ × (Fin k → ℝ))
        inrK).contDiff.comp_contMDiffAt
        ((hB_cont y hy).contMDiffAt (hU.mem_nhds hy)))).contMDiffWithinAt
  have hS₀_bij : Function.Bijective (S x₀) := by
    refine ⟨fun v₁ v₂ h ↦ ?_, fun ⟨u, w⟩ ↦ ?_⟩
    · have h1 := congrArg (fun p : K₀ × (Fin k → ℝ) ↦ (p.1 : E)) h
      have h2 := congrArg Prod.snd h
      simp only [hS_apply, P₀, ContinuousLinearMap.coe_codRestrict_apply,
        sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at h1 h2
      rw [h2] at h1
      exact sub_eq_zero.1 (by simpa [sub_eq_add_neg, add_assoc] using sub_eq_zero.2 h1)
    · refine ⟨(u : E) + R w, Prod.ext (Subtype.ext ?_) ?_⟩
      · have hu : B x₀ (u : E) = 0 := u.property
        simp [hS_apply, P₀, hu, hBR]
      · have hu : B x₀ (u : E) = 0 := u.property
        simp [hS_apply, hu, hBR]
  let E₀ : E ≃L[ℝ] (K₀ × (Fin k → ℝ)) :=
    (LinearEquiv.ofBijective (S x₀ : E →ₗ[ℝ] (K₀ × (Fin k → ℝ))) hS₀_bij).toContinuousLinearEquiv
  have hS₀_mem : S x₀ ∈ range ((↑) : (E ≃L[ℝ] (K₀ × (Fin k → ℝ))) → _) := ⟨E₀, rfl⟩
  let V := {y ∈ U | S y ∈ range ((↑) : (E ≃L[ℝ] (K₀ × (Fin k → ℝ))) → _)}
  have hopen_inv : IsOpen V :=
    hS_cont.continuousOn.isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen
  have hVU : V ⊆ U := sep_subset _ _
  have hx₀V : x₀ ∈ V := ⟨hx₀U, hS₀_mem⟩
  have hinv_cont : ContMDiffOn I 𝓘(ℝ, (K₀ × (Fin k → ℝ)) →L[ℝ] E) (min n ∞)
      (fun y ↦ (S y).inverse) V := by
    intro y hy
    rcases hy.2 with ⟨Ey, hEy⟩
    have hSy_at : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] (K₀ × (Fin k → ℝ))) (min n ∞) S y :=
      (hS_cont y hy.1).contMDiffAt (hU.mem_nhds hy.1)
    have hinv : (S y).IsInvertible := hEy ▸ ContinuousLinearMap.isInvertible_equiv
    exact (hinv.contDiffAt_map_inverse (n := min n ∞)).contMDiffAt.comp_contMDiffWithinAt y
      hSy_at.contMDiffWithinAt
  have hrank : finrank ℝ K₀ = finrank ℝ E - k := by
    have hdim := LinearMap.finrank_range_add_finrank_ker (B x₀ : E →ₗ[ℝ] (Fin k → ℝ))
    rw [LinearMap.range_eq_top.2 hB_surj', finrank_top, Module.finrank_fin_fun] at hdim
    exact Nat.eq_sub_of_add_eq' hdim
  let b : Basis (Fin (finrank ℝ E - k)) ℝ K₀ := (Module.finBasis ℝ K₀).reindex (finCongr hrank)
  let Y : Fin (finrank ℝ E - k) → Π y : M, TangentSpace I y := fun i y ↦
    e.symmL ℝ y ((S y).inverse (b i, 0))
  refine ⟨V, hopen_inv, hx₀V, Y, ⟨fun i ↦ ?_, fun {y} hy ↦ ?_, fun {y} hy ↦ ?_⟩⟩
  · have hw_cont : ContMDiffOn I 𝓘(ℝ, E) (min n ∞)
        (fun y ↦ (S y).inverse (b i, 0)) V :=
      hinv_cont.clm_apply contMDiffOn_const
    have hsymm_cont : ContMDiffOn I I.tangent (min n ∞)
        (fun y ↦ e.toOpenPartialHomeomorph.symm (y, (S y).inverse (b i, 0))) V :=
      e.contMDiffOn_symm.comp (contMDiffOn_id.prodMk hw_cont) fun y hy ↦
        ⟨hUe (hVU hy), mem_univ _⟩
    refine hsymm_cont.congr fun y hy ↦ ?_
    dsimp only [Y]
    rw [e.symmL_apply (hUe (hVU hy))]
    exact e.mk_symm (hUe (hVU hy)) ((S y).inverse (b i, 0))
  · rcases hy.2 with ⟨Ey, hEy⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let L := e.continuousLinearEquivAt ℝ y (hUe hy.1)
    have hL_symm : ∀ w : E, L.symm w = e.symmL ℝ y w := fun w ↦
      congrFun (e.symm_continuousLinearEquivAt_eq (hUe hy.1)) w
    have h1 : L.symm (∑ j, c j • (S y).inverse (b j, 0)) = 0 := by
      simpa [Y, hL_symm, map_sum, map_smul] using hc
    have h2 : ∑ j, c j • (S y).inverse (b j, 0) = 0 :=
      L.symm.injective (h1.trans (map_zero _).symm)
    have h3 : (S y).inverse (∑ j, c j • (b j, (0 : Fin k → ℝ))) = 0 := by
      simpa [← map_smul, ← map_sum] using h2
    have h4 : (∑ j, c j • (b j, (0 : Fin k → ℝ))) = 0 := by
      rw [← hEy, ContinuousLinearMap.inverse_equiv] at h3
      exact Ey.symm.injective (h3.trans (map_zero _).symm)
    have h5 : ∑ j, c j • b j = 0 := by
      simpa [Prod.fst_sum] using congrArg Prod.fst h4
    exact Fintype.linearIndependent_iff.1 b.linearIndependent c h5 i
  · rcases hy.2 with ⟨Ey, hEy⟩
    have hinv_eq : (S y).inverse = (Ey.symm : (K₀ × (Fin k → ℝ)) →L[ℝ] E) := by
      rw [← hEy, ContinuousLinearMap.inverse_equiv]
    let L := e.continuousLinearEquivAt ℝ y (hUe hy.1)
    have hL_apply : ∀ w : TangentSpace I y, L w = (e ⟨y, w⟩).2 := fun w ↦
      congrFun (e.continuousLinearEquivAt_apply ℝ y (hUe hy.1)) w
    have hL_symm : ∀ w : E, L.symm w = e.symmL ℝ y w := fun w ↦
      congrFun (e.symm_continuousLinearEquivAt_eq (hUe hy.1)) w
    have hBi : ∀ i, B y ((S y).inverse (b i, 0)) = 0 := fun i ↦ by
      have h1 : S y ((S y).inverse (b i, 0)) = (b i, 0) := by
        rw [hinv_eq, ← hEy]
        exact Ey.apply_symm_apply (b i, 0)
      exact (congrArg Prod.snd (hS_apply y _)).symm.trans (congrArg Prod.snd h1)
    ext v
    rw [hker y hy.1 v, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      have hY_sum : ∑ i, c i • Y i y = L.symm (∑ i, c i • (S y).inverse (b i, 0)) := by
        simp [Y, hL_symm, map_sum, map_smul]
      rw [← hL_apply, hY_sum, L.apply_symm_apply, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, hBi i, smul_zero]
    · intro hv
      let u : K₀ := (S y (e ⟨y, v⟩).2).1
      refine ⟨b.repr u, ?_⟩
      have hSu : S y (e ⟨y, v⟩).2 = (u, 0) :=
        Prod.ext rfl ((congrArg Prod.snd (hS_apply y (e ⟨y, v⟩).2)).trans hv)
      have hv_coord : (e ⟨y, v⟩).2 = (S y).inverse (u, 0) := by
        rw [← hSu, hinv_eq, ← hEy]
        exact (Ey.symm_apply_apply (e ⟨y, v⟩).2).symm
      have hv_eq : v = L.symm ((S y).inverse (u, 0)) := by
        rw [← hv_coord, ← hL_apply, L.symm_apply_apply]
      have hY_sum : (∑ i, b.repr u i • Y i y) = L.symm ((S y).inverse (u, 0)) := by
        have hpair : (∑ i, b.repr u i • (b i, (0 : Fin k → ℝ))) = (u, 0) := by
          ext <;> simp [Prod.fst_sum, Prod.snd_sum, b.sum_repr u]
        simp only [Y, ← hL_symm, ← map_sum, ← map_smul, hpair]
      exact (hv_eq.trans hY_sum.symm).symm

/-- For `n ≤ ∞`, if `F` is a `C^n` foliation of rank `k` on a manifold `M` modelled on a
finite-dimensional space `E`, then `hσ.distributionOrthogonal F.distribution` is a `C^n`
distribution of rank `finrank ℝ E - k`. -/
theorem IsNondegenerate.isContMDiffDistribution_distributionOrthogonal
    {n : ℕ∞ω} (hn : n ≤ ∞) [IsManifold I (n + 1) M] {k : ℕ} {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) (F : Foliation I n M k) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    IsContMDiffDistribution I n (finrank ℝ E - k)
      (hσ.distributionOrthogonal F.distribution) := by
  have hmin := hσ.isContMDiffDistribution_distributionOrthogonal_min F
  rwa [min_eq_left hn] at hmin

end FiniteDimensional

end DistributionOrthogonal

end TauCeti.SmoothTwoForm

/-! ### 2. Leafwise-constant functions along a foliation -/

namespace TauCeti.Foliation

section LeafwiseConstant

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (n + 1) M] {k : ℕ}

/-- A function `f : M → ℝ` is **leafwise constant** along a foliation `F` if its directional
derivative `mvfderiv I f x v` vanishes on every tangent vector `v ∈ F.distribution x` at every
point `x : M`. -/
def IsLeafwiseConstant (F : Foliation I n M k) (f : M → ℝ) : Prop :=
  ∀ x (v : TangentSpace I x), v ∈ F.distribution x → mvfderiv I f x v = 0

/-- A function `f : M → ℝ` is **leafwise constant on `s`** along a foliation `F` if
`mvfderiv I f x v` vanishes for every `x ∈ s` and `v ∈ F.distribution x`. -/
def IsLeafwiseConstantOn (F : Foliation I n M k) (f : M → ℝ) (s : Set M) : Prop :=
  ∀ x ∈ s, ∀ (v : TangentSpace I x), v ∈ F.distribution x → mvfderiv I f x v = 0

/-- Definitional unfolding of `TauCeti.Foliation.IsLeafwiseConstant`. -/
theorem isLeafwiseConstant_def (F : Foliation I n M k) (f : M → ℝ) :
    F.IsLeafwiseConstant f =
      ∀ x (v : TangentSpace I x), v ∈ F.distribution x → mvfderiv I f x v = 0 := by
  rfl

/-- Characterization of `TauCeti.Foliation.IsLeafwiseConstant` via the kernel of `mvfderiv`. -/
theorem isLeafwiseConstant_iff (F : Foliation I n M k) (f : M → ℝ) :
    F.IsLeafwiseConstant f ↔ ∀ x, F.distribution x ≤ (mvfderiv I f x).ker := by
  exact Iff.rfl

/-- Apply leafwise constancy of `f` along `F` to a tangent vector `v ∈ F.distribution x`. -/
theorem IsLeafwiseConstant.apply {F : Foliation I n M k} {f : M → ℝ}
    (hf : F.IsLeafwiseConstant f) {x : M} {v : TangentSpace I x} (hv : v ∈ F.distribution x) :
    mvfderiv I f x v = 0 :=
  hf x v hv

/-- Definitional unfolding of `TauCeti.Foliation.IsLeafwiseConstantOn`. -/
theorem isLeafwiseConstantOn_def (F : Foliation I n M k) (f : M → ℝ) (s : Set M) :
    F.IsLeafwiseConstantOn f s =
      ∀ x ∈ s, ∀ (v : TangentSpace I x), v ∈ F.distribution x → mvfderiv I f x v = 0 := by
  rfl

/-- Characterization of `TauCeti.Foliation.IsLeafwiseConstantOn` via the kernel of `mvfderiv`. -/
theorem isLeafwiseConstantOn_iff (F : Foliation I n M k) (f : M → ℝ) (s : Set M) :
    F.IsLeafwiseConstantOn f s ↔ ∀ x ∈ s, F.distribution x ≤ (mvfderiv I f x).ker := by
  exact Iff.rfl

/-- Apply leafwise constancy of `f` on `s` along `F` at `x ∈ s`. -/
theorem IsLeafwiseConstantOn.apply {F : Foliation I n M k} {f : M → ℝ} {s : Set M}
    (hf : F.IsLeafwiseConstantOn f s) {x : M} (hx : x ∈ s) {v : TangentSpace I x}
    (hv : v ∈ F.distribution x) : mvfderiv I f x v = 0 :=
  hf x hx v hv

/-- Global leafwise constancy is equivalent to leafwise constancy on `Set.univ`. -/
@[simp]
theorem isLeafwiseConstantOn_univ (F : Foliation I n M k) (f : M → ℝ) :
    F.IsLeafwiseConstantOn f univ ↔ F.IsLeafwiseConstant f := by
  simp [isLeafwiseConstantOn_def, isLeafwiseConstant_def]

/-- A globally leafwise-constant function is leafwise constant on every subset. -/
theorem IsLeafwiseConstant.isLeafwiseConstantOn {F : Foliation I n M k} {f : M → ℝ}
    (hf : F.IsLeafwiseConstant f) (s : Set M) : F.IsLeafwiseConstantOn f s :=
  fun x _ v hv ↦ hf x v hv

/-- Leafwise constancy on a set passes to subsets. -/
theorem IsLeafwiseConstantOn.mono {F : Foliation I n M k} {f : M → ℝ} {s t : Set M}
    (hf : F.IsLeafwiseConstantOn f s) (ht : t ⊆ s) : F.IsLeafwiseConstantOn f t :=
  fun x hx v hv ↦ hf x (ht hx) v hv

/-- Every constant function is leafwise constant along any foliation. -/
@[simp]
theorem isLeafwiseConstant_const (F : Foliation I n M k) (c : ℝ) :
    F.IsLeafwiseConstant (fun _ : M ↦ c) := fun x v _ ↦ by
  simp [mvfderiv_const]

/-- Every constant function is leafwise constant on any set along any foliation. -/
@[simp]
theorem isLeafwiseConstantOn_const (F : Foliation I n M k) (c : ℝ) (s : Set M) :
    F.IsLeafwiseConstantOn (fun _ : M ↦ c) s :=
  (F.isLeafwiseConstant_const c).isLeafwiseConstantOn s

/-- The sum of two differentiable leafwise-constant functions is leafwise constant. -/
theorem IsLeafwiseConstant.add {F : Foliation I n M k} {f g : M → ℝ}
    (hf : F.IsLeafwiseConstant f) (hg : F.IsLeafwiseConstant g)
    (hf' : MDifferentiable I 𝓘(ℝ) f) (hg' : MDifferentiable I 𝓘(ℝ) g) :
    F.IsLeafwiseConstant (f + g) := fun x v hv ↦ by
  rw [mvfderiv_add (hf' x) (hg' x), add_apply, hf x v hv, hg x v hv, add_zero]

/-- The sum of two functions differentiable and leafwise constant on `s` is leafwise constant on
`s`. -/
theorem IsLeafwiseConstantOn.add {F : Foliation I n M k} {f g : M → ℝ} {s : Set M}
    (hf : F.IsLeafwiseConstantOn f s) (hg : F.IsLeafwiseConstantOn g s)
    (hf' : ∀ x ∈ s, MDifferentiableAt I 𝓘(ℝ) f x)
    (hg' : ∀ x ∈ s, MDifferentiableAt I 𝓘(ℝ) g x) :
    F.IsLeafwiseConstantOn (f + g) s := fun x hx v hv ↦ by
  rw [mvfderiv_add (hf' x hx) (hg' x hx), add_apply, hf x hx v hv, hg x hx v hv, add_zero]

/-- A real scalar multiple of a leafwise-constant function is leafwise constant. -/
theorem IsLeafwiseConstant.smul {F : Foliation I n M k} {f : M → ℝ}
    (hf : F.IsLeafwiseConstant f) (c : ℝ) :
    F.IsLeafwiseConstant (c • f) := fun x v hv ↦ by
  rw [mvfderiv_const_smul_field, smul_apply, hf x v hv, smul_zero]

/-- A real scalar multiple of a function leafwise constant on `s` is leafwise constant on `s`. -/
theorem IsLeafwiseConstantOn.smul {F : Foliation I n M k} {f : M → ℝ} {s : Set M}
    (hf : F.IsLeafwiseConstantOn f s) (c : ℝ) :
    F.IsLeafwiseConstantOn (c • f) s := fun x hx v hv ↦ by
  rw [mvfderiv_const_smul_field, smul_apply, hf x hx v hv, smul_zero]

/-- The negation of a leafwise-constant function is leafwise constant. -/
theorem IsLeafwiseConstant.neg {F : Foliation I n M k} {f : M → ℝ}
    (hf : F.IsLeafwiseConstant f) :
    F.IsLeafwiseConstant (-f) := fun x v hv ↦ by
  rw [mvfderiv_neg, neg_apply, hf x v hv, neg_zero]

/-- The negation of a function leafwise constant on `s` is leafwise constant on `s`. -/
theorem IsLeafwiseConstantOn.neg {F : Foliation I n M k} {f : M → ℝ} {s : Set M}
    (hf : F.IsLeafwiseConstantOn f s) :
    F.IsLeafwiseConstantOn (-f) s := fun x hx v hv ↦ by
  rw [mvfderiv_neg, neg_apply, hf x hx v hv, neg_zero]

/-- The difference of two differentiable leafwise-constant functions is leafwise constant. -/
theorem IsLeafwiseConstant.sub {F : Foliation I n M k} {f g : M → ℝ}
    (hf : F.IsLeafwiseConstant f) (hg : F.IsLeafwiseConstant g)
    (hf' : MDifferentiable I 𝓘(ℝ) f) (hg' : MDifferentiable I 𝓘(ℝ) g) :
    F.IsLeafwiseConstant (f - g) := fun x v hv ↦ by
  rw [mvfderiv_sub (hf' x) (hg' x), sub_apply, hf x v hv, hg x v hv, sub_zero]

/-- The difference of two functions differentiable and leafwise constant on `s` is leafwise constant
on `s`. -/
theorem IsLeafwiseConstantOn.sub {F : Foliation I n M k} {f g : M → ℝ} {s : Set M}
    (hf : F.IsLeafwiseConstantOn f s) (hg : F.IsLeafwiseConstantOn g s)
    (hf' : ∀ x ∈ s, MDifferentiableAt I 𝓘(ℝ) f x)
    (hg' : ∀ x ∈ s, MDifferentiableAt I 𝓘(ℝ) g x) :
    F.IsLeafwiseConstantOn (f - g) s := fun x hx v hv ↦ by
  rw [mvfderiv_sub (hf' x hx) (hg' x hx), sub_apply, hf x hx v hv, hg x hx v hv, sub_zero]

/-- Postcomposing a differentiable leafwise-constant function with a differentiable real function
preserves leafwise constancy. -/
theorem IsLeafwiseConstant.comp_real {F : Foliation I n M k} {f : M → ℝ} {φ : ℝ → ℝ}
    (hf : F.IsLeafwiseConstant f) (hf' : MDifferentiable I 𝓘(ℝ) f) (hφ : Differentiable ℝ φ) :
    F.IsLeafwiseConstant (φ ∘ f) := fun x v hv ↦ by
  rw [mvfderiv_scalar_comp (hf' x) (hφ (f x)), smul_apply, hf x v hv, smul_zero]

end LeafwiseConstant

end TauCeti.Foliation

/-! ### 3. Symplectic bridge for leafwise-constant functions -/

namespace TauCeti.SmoothTwoForm

section SymplecticBridge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- At any point `x`, the Hamiltonian vector field `X_f(x)` of `f` lies in `(F_x)^σ` if and only
if `df_x` vanishes on `F_x`. -/
theorem IsNondegenerate.hamiltonianVectorField_mem_distributionOrthogonal_iff
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {n : ℕ∞ω} [IsManifold I (n + 1) M] {k : ℕ}
    (F : Foliation I n M k) (f : M → ℝ) (x : M) :
    σ.hamiltonianVectorField f x ∈ hσ.distributionOrthogonal F.distribution x ↔
      ∀ v ∈ F.distribution x, mvfderiv I f x v = 0 := by
  rw [hσ.mem_distributionOrthogonal_iff']
  simp only [hσ.eval₂_hamiltonianVectorField]

/-- A function `f` is leafwise constant along `F` if and only if its Hamiltonian vector field
`X_f` is tangent to the symplectic orthogonal distribution `F^σ` everywhere. -/
theorem IsNondegenerate.isLeafwiseConstant_iff_hamiltonianVectorField_mem
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {n : ℕ∞ω} [IsManifold I (n + 1) M] {k : ℕ}
    (F : Foliation I n M k) (f : M → ℝ) :
    F.IsLeafwiseConstant f ↔
      ∀ x, σ.hamiltonianVectorField f x ∈ hσ.distributionOrthogonal F.distribution x := by
  simp only [TauCeti.Foliation.isLeafwiseConstant_def,
    hσ.hamiltonianVectorField_mem_distributionOrthogonal_iff]

/-- A function `f` is leafwise constant on `s` along `F` if and only if its Hamiltonian vector
field `X_f` is tangent to `F^σ` at every point of `s`. -/
theorem IsNondegenerate.isLeafwiseConstantOn_iff_hamiltonianVectorField_mem
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {n : ℕ∞ω} [IsManifold I (n + 1) M] {k : ℕ}
    (F : Foliation I n M k) (f : M → ℝ) (s : Set M) :
    F.IsLeafwiseConstantOn f s ↔
      ∀ x ∈ s, σ.hamiltonianVectorField f x ∈ hσ.distributionOrthogonal F.distribution x := by
  simp only [TauCeti.Foliation.isLeafwiseConstantOn_def,
    hσ.hamiltonianVectorField_mem_distributionOrthogonal_iff]

end SymplecticBridge

end TauCeti.SmoothTwoForm
