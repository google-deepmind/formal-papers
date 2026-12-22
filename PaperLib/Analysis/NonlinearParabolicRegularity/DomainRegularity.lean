module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HalfSpaceRegularity
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainAtlas
public import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.W1p.Localization
public import TauCeti.Analysis.Sobolev.Wkp.Gluing

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.EuclideanMatrix
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Sobolev.Wkp.BoundedMultiplication
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.Topology.Sets.Opens

/-!
# All-Order Elliptic Regularity on Smooth Bounded Domains

This module lifts the half-space elliptic regularity of `HalfSpaceRegularity.lean` to any smooth
bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`):

1. **Pullback smooth elliptic coefficients**: unit-Jacobian identities for
   `flattenFwd`/`flattenInv`, bounded inverse-Jacobian entries, and `IsSmoothEllipticCoeff` for
   `pullbackPrincipal (flattenFwd ...) 1`.
2. **Domain transfer & cutoff localization**: two-set gluing transfer of `W^{k,2}` functions
   vanishing off a closed set, and cutoff localization of divergence-form weak solutions.
3. **All-order elliptic regularity on smooth bounded domains** (`exists_wkp_of_isDomainDivSol`):
   for every `k : ℕ` and either Dirichlet (`isDir = true`) or Neumann (`isDir = false`) boundary
   conditions, any `H¹(Ω)` weak solution with `f ∈ W^{k,2}(Ω)` and `F j ∈ W^{k+1,2}(Ω)` lifts to
   `W^{k+2,2}(Ω)`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace Topology Real
open scoped ENNReal NNReal ContDiff Distributions InnerProductSpace BigOperators Gradient

namespace TauCeti.PDE

/-! ### Section 1: Pullback smooth elliptic coefficients under boundary flattening -/

theorem isSmoothEllipticCoeff_one {n : ℕ} (_hn : 2 ≤ n) :
    IsSmoothEllipticCoeff (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : Matrix (Fin n) (Fin n) ℝ))
      1 1 where
  elliptic := by
    refine uniformlyEllipticOn_iff.mpr ⟨one_pos, le_rfl, fun x _ ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
    · rw [one_mul, Matrix.toQuadraticForm'_apply, Matrix.one_mulVec, ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    · rw [one_mul, Matrix.one_mulVec]
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
        abs_real_inner_le_norm η ξ
  entry_bounded i j := const_mem_smoothBoundedDerivatives _

theorem abs_det_fderiv_flattenFwd_eq_one {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g)
    (x : EuclideanSpace ℝ (Fin n)) :
    |(fderiv ℝ (flattenFwd hn e g) x).det| = 1 := by
  let Φ := flattenFwd hn e g
  let Ψ := flattenInv hn e g
  obtain ⟨Lf, hLf⟩ := isChangeOfVariables_flattenFwd hn e hg hg_cs 1
  obtain ⟨Li, hLi⟩ := isChangeOfVariables_flattenInv hn e hg hg_cs 1
  have h1 : 1 ≤ |(fderiv ℝ Φ x).det| :=
    (hLf ⊤ ⊤ (mapsTo_univ _ _)).le_abs_det x (mem_univ x)
  have h2 : 1 ≤ |(fderiv ℝ Ψ (Φ x)).det| :=
    (hLi ⊤ ⊤ (mapsTo_univ _ _)).le_abs_det (Φ x) (mem_univ (Φ x))
  have hcomp : (fderiv ℝ Ψ (Φ x)).comp (fderiv ℝ Φ x) = ContinuousLinearMap.id ℝ _ := by
    have hΦd := ((contDiff_flattenFwd hn e hg hg_cs).differentiable (by simp) x).hasFDerivAt
    have hΨd := ((contDiff_flattenInv hn e hg hg_cs).differentiable (by simp) (Φ x)).hasFDerivAt
    have hid : (fun y ↦ Ψ (Φ y)) = id := funext (flattenInv_flattenFwd hn e g)
    have h := hΨd.comp x hΦd
    change HasFDerivAt (fun y ↦ Ψ (Φ y)) _ x at h
    rw [hid] at h
    exact h.unique (hasFDerivAt_id x)
  have hprod : |(fderiv ℝ Ψ (Φ x)).det| * |(fderiv ℝ Φ x).det| = 1 := by
    rw [← abs_mul]
    have hd : (fderiv ℝ Ψ (Φ x)).det * (fderiv ℝ Φ x).det = 1 := by
      have h := congrArg ContinuousLinearMap.det hcomp
      change LinearMap.det
        (((fderiv ℝ Ψ (Φ x) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).comp
        ((fderiv ℝ Φ x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) =
        LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin n)) at h
      rwa [LinearMap.det_comp, LinearMap.det_id] at h
    rw [hd, abs_one]
  nlinarith

theorem bounded_derivs_flattenFwd {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g) :
    ∀ i : ℕ, 1 ≤ i → ∃ L : ℝ, ∀ x, ‖iteratedFDeriv ℝ i (flattenFwd hn e g) x‖ ≤ L := by
  intro i hi
  obtain ⟨L, hL⟩ := isChangeOfVariables_flattenFwd hn e hg hg_cs i
  exact ⟨L, fun x ↦ (hL ⊤ ⊤ (mapsTo_univ _ _)).norm_iteratedFDeriv_le i hi le_rfl x (mem_univ x)⟩

theorem bounded_derivs_flattenInv {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g) :
    ∀ i : ℕ, 1 ≤ i → ∃ L : ℝ, ∀ x, ‖iteratedFDeriv ℝ i (flattenInv hn e g) x‖ ≤ L := by
  intro i hi
  obtain ⟨L, hL⟩ := isChangeOfVariables_flattenInv hn e hg hg_cs i
  exact ⟨L, fun x ↦ (hL ⊤ ⊤ (mapsTo_univ _ _)).norm_iteratedFDeriv_le i hi le_rfl x (mem_univ x)⟩

theorem invJac_flattenFwd_mem_smoothBoundedDerivatives {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g)
    (i j : Fin n) :
    (fun x ↦
      ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ (flattenFwd hn e g) x))⁻¹ i j) ∈
      smoothBoundedDerivatives ℝ (EuclideanSpace ℝ (Fin n)) ℝ := by
  let Φ := flattenFwd hn e g
  let Ψ := flattenInv hn e g
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hΦ_cd := contDiff_flattenFwd hn e hg hg_cs
  have hΨ_cd := contDiff_flattenInv hn e hg hg_cs
  have heq : (fun x ↦ ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ Φ x))⁻¹ i j) =
      fun x ↦ ⟪b i, fderiv ℝ Ψ (Φ x) (b j)⟫_ℝ := by
    funext x
    have hinv := toEuclideanCLM_inv_fderiv_of_invOn (U := ⊤) (V := ⊤)
      (hΦ_cd.differentiable (by simp)).differentiableOn (mapsTo_univ _ _)
      (hΨ_cd.differentiable (by simp)).differentiableOn
      (fun y _ ↦ flattenFwd_flattenInv hn e g y) (fun y _ ↦ flattenInv_flattenFwd hn e g y)
      (mem_univ x)
    rw [← hinv, real_inner_comm, EuclideanSpace.inner_basisFun_real,
      Matrix.toEuclideanCLM_apply_apply]
    simp [b, EuclideanSpace.basisFun_apply, Φ]
  rw [heq]
  exact comp_mem_smoothBoundedDerivatives_of_bounded_derivs hΦ_cd
    (bounded_derivs_flattenFwd hn e hg hg_cs)
    (inner_fderiv_mem_smoothBoundedDerivatives_of_bounded_derivs hΨ_cd
      (bounded_derivs_flattenInv hn e hg hg_cs) (b j) (b i))

theorem isSmoothEllipticCoeff_pullbackPrincipal_flattenFwd {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g) :
    ∃ lam Lam : ℝ, IsSmoothEllipticCoeff
      (pullbackPrincipal (flattenFwd hn e g) (fun _ ↦ 1)) lam Lam := by
  let Φ := flattenFwd hn e g
  let Ψ := flattenInv hn e g
  have hΦ_cd := contDiff_flattenFwd hn e hg hg_cs
  have hΨ_cd := contDiff_flattenInv hn e hg hg_cs
  obtain ⟨Lf, hLf⟩ := bounded_derivs_flattenFwd hn e hg hg_cs 1 le_rfl
  obtain ⟨Li, hLi⟩ := bounded_derivs_flattenInv hn e hg hg_cs 1 le_rfl
  let L : ℝ := max Lf 1
  let L' : ℝ := max Li 1
  have hnormΦ : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ Φ x‖ ≤ L :=
    fun x _ ↦ by rw [← norm_iteratedFDeriv_one]; exact (hLf x).trans (le_max_left _ _)
  have hnormΨ : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      ∀ v, ‖v‖ ≤ L' * ‖fderiv ℝ Φ x v‖ := fun x _ v ↦ by
    have hcomp : fderiv ℝ Ψ (Φ x) (fderiv ℝ Φ x v) = v := by
      have hΦd := (hΦ_cd.differentiable (by simp) x).hasFDerivAt
      have hΨd := (hΨ_cd.differentiable (by simp) (Φ x)).hasFDerivAt
      have hid : (fun y ↦ Ψ (Φ y)) = id := funext (flattenInv_flattenFwd hn e g)
      have h := hΨd.comp x hΦd
      change HasFDerivAt (fun y ↦ Ψ (Φ y)) _ x at h
      rw [hid] at h
      have heq := h.unique (hasFDerivAt_id x)
      simpa using congrArg (fun T : _ →L[ℝ] _ ↦ T v) heq
    calc ‖v‖ = ‖fderiv ℝ Ψ (Φ x) (fderiv ℝ Φ x v)‖ := by rw [hcomp]
      _ ≤ ‖fderiv ℝ Ψ (Φ x)‖ * ‖fderiv ℝ Φ x v‖ := (fderiv ℝ Ψ (Φ x)).le_opNorm _
      _ ≤ L' * ‖fderiv ℝ Φ x v‖ := by
          gcongr
          rw [← norm_iteratedFDeriv_one]
          exact (hLi (Φ x)).trans (le_max_left _ _)
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hell := (isSmoothEllipticCoeff_one hn).elliptic.pullbackPrincipal (Φ := Φ) (L := L)
    (L' := L') (c := 1) (mapsTo_univ _ _) ⟨0, mem_univ 0⟩ hnormΦ hnormΨ one_pos
    (fun x _ ↦ (abs_det_fderiv_flattenFwd_eq_one hn e hg hg_cs x).ge)
  refine ⟨_, _, ⟨hell, fun i j ↦ ?_⟩⟩
  have hentry : (fun x ↦ pullbackPrincipal Φ (fun _ ↦ 1) x i j) =
      ∑ k : Fin n, fun x ↦
        ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ Φ x))⁻¹ i k *
        ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ Φ x))⁻¹ j k := by
    funext x
    rw [Finset.sum_apply, pullbackPrincipal_apply,
      abs_det_fderiv_flattenFwd_eq_one hn e hg hg_cs x, one_smul, mul_one, Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
  rw [hentry]
  exact Submodule.sum_mem _ fun k _ ↦
    (ContinuousLinearMap.mul ℝ ℝ).mem_smoothBoundedDerivatives_of_bilinear
      (invJac_flattenFwd_mem_smoothBoundedDerivatives hn e hg hg_cs i k)
      (invJac_flattenFwd_mem_smoothBoundedDerivatives hn e hg hg_cs j k)

/-! ### Section 2: `W^{k,2}` domain transfer and energy-form bridge -/

theorem energyFormH1_one_eq_integral_inner_gradient {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u v : W1p volume Ω 2) :
    energyFormH1 (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂volume := by
  rw [energyFormH1_zero_zero_eq_setIntegral]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [matrixBilinearForm_apply, Matrix.one_mulVec, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial]

/-- Transfer a `W^{k,2}(U)` function vanishing a.e. off a closed set `K` to `W^{k,2}(W)` whenever
`W ∩ K ⊆ U`, extending by zero off `U ∩ W`. -/
theorem exists_wkp_transfer_of_vanish_off_closed {n : ℕ}
    {U W : Opens (EuclideanSpace ℝ (Fin n))} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsClosed K) (hWK : (W : Set (EuclideanSpace ℝ (Fin n))) ∩ K ⊆ U)
    (k : ℕ) (u : Wkp volume U 2 k)
    (hu0 : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))),
      x ∉ K → Wkp.value k u x = 0) :
    ∃ w : Wkp volume W 2 k,
      Wkp.restrictL (inf_le_right : U ⊓ W ≤ W) k w =
        Wkp.restrictL (inf_le_left : U ⊓ W ≤ U) k u ∧
      Wkp.restrictL (inf_le_left : W ⊓ ⟨Kᶜ, hK.isOpen_compl⟩ ≤ W) k w = 0 ∧
      Wkp.value k w =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
        (U : Set (EuclideanSpace ℝ (Fin n))).indicator (Wkp.value k u) := by
  let Kc : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Kᶜ, hK.isOpen_compl⟩
  let V : Bool → Opens (EuclideanSpace ℝ (Fin n)) := fun
    | true => U ⊓ W
    | false => W ⊓ Kc
  have hle : ∀ b, V b ≤ W := by
    rintro (_ | _)
    · exact inf_le_left
    · exact inf_le_right
  have hcov : W ≤ ⨆ b, V b := by
    intro x hxW
    rw [Opens.mem_iSup]
    by_cases hxK : x ∈ K
    · exact ⟨true, ⟨hWK ⟨hxW, hxK⟩, hxW⟩⟩
    · exact ⟨false, ⟨hxW, hxK⟩⟩
  let pieces : ∀ b, Wkp volume (V b) 2 k := fun
    | true => Wkp.restrictL (inf_le_left : U ⊓ W ≤ U) k u
    | false => 0
  have hcompat : ∀ b₁ b₂,
      Wkp.restrictL (inf_le_left : V b₁ ⊓ V b₂ ≤ V b₁) k (pieces b₁) =
        Wkp.restrictL (inf_le_right : V b₁ ⊓ V b₂ ≤ V b₂) k (pieces b₂) := by
    have hzero : ∀ {A : Opens (EuclideanSpace ℝ (Fin n))} (hAU : A ≤ U) (hAK : (A : Set _) ⊆ Kᶜ),
        Wkp.restrictL hAU k u = 0 := fun {A} hAU hAK ↦ by
      refine Wkp.ext k (Lp.ext ?_)
      have h0 : Wkp.value k (0 : Wkp volume A 2 k) = 0 := by rw [← Wkp.valueL_apply, map_zero]
      rw [h0]
      filter_upwards [Wkp.value_restrictL_ae hAU k u,
        ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hAU) hu0,
        Lp.coeFn_zero ℝ 2 (volume.restrict (A : Set (EuclideanSpace ℝ (Fin n)))),
        ae_restrict_mem A.isOpen.measurableSet] with x h1 h2 h3 hxA
      rw [h1, h3, Pi.zero_apply]
      exact h2 (hAK hxA)
    rintro (_ | _) (_ | _)
    · simp [pieces]
    · simp only [pieces, map_zero]
      symm
      rw [Wkp.restrictL_restrictL]
      exact hzero (inf_le_right.trans inf_le_left) (fun x hx ↦ hx.1.2)
    · simp only [pieces, map_zero]
      rw [Wkp.restrictL_restrictL]
      exact hzero (inf_le_left.trans inf_le_left) (fun x hx ↦ hx.2.2)
    · simp [pieces]
  obtain ⟨w, hw, -⟩ := Wkp.exists_glue_of_restrictL_eq hle hcov k pieces hcompat
  refine ⟨w, hw true, hw false, ?_⟩
  have htrue : Wkp.value k w =ᵐ[volume.restrict ((U ⊓ W : Opens _) : Set _)]
      (U : Set (EuclideanSpace ℝ (Fin n))).indicator (Wkp.value k u) := by
    have h1 := Wkp.value_restrictL_ae (inf_le_right : U ⊓ W ≤ W) k w
    rw [hw true] at h1
    filter_upwards [h1, Wkp.value_restrictL_ae (inf_le_left : U ⊓ W ≤ U) k u,
      ae_restrict_mem (U ⊓ W).isOpen.measurableSet] with x hx1 hx2 hxUW
    rw [← hx1, hx2, indicator_of_mem hxUW.1]
  have hfalse : Wkp.value k w =ᵐ[volume.restrict ((W ⊓ Kc : Opens _) : Set _)]
      (U : Set (EuclideanSpace ℝ (Fin n))).indicator (Wkp.value k u) := by
    have h1 := Wkp.value_restrictL_ae (inf_le_left : W ⊓ Kc ≤ W) k w
    rw [hw false] at h1
    have h0 : Wkp.value k (0 : Wkp volume (W ⊓ Kc) 2 k) = 0 := by rw [← Wkp.valueL_apply, map_zero]
    rw [h0] at h1
    filter_upwards [h1,
      Lp.coeFn_zero ℝ 2 (volume.restrict
        ((W ⊓ Kc : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))),
      ae_restrict_mem (W ⊓ Kc).isOpen.measurableSet,
      ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).mp hu0)] with x hx1 hx0 hxWK hux
    rw [← hx1, hx0, Pi.zero_apply]
    by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ (Fin n)))
    · rw [indicator_of_mem hxU, hux hxU hxWK.2]
    · rw [indicator_of_notMem hxU]
  refine ae_restrict_of_subset_iUnion_isOpen (fun b ↦ (V b).isOpen)
    (Opens.le_iSup_iff_subset_iUnion.mp hcov) ?_
  rintro (_ | _)
  · exact hfalse
  · exact htrue

/-- Two set integrals over open sets `Ω` and `W` coincide if both integrands vanish a.e. outside a
closed set `K` satisfying `Ω ∩ K = W ∩ K` and agree a.e. on `Ω ∩ W`. -/
private theorem setIntegral_eq_of_ae_eq_inter_of_vanish_off_closed {n : ℕ}
    {Ω W : Opens (EuclideanSpace ℝ (Fin n))} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsClosed K)
    (hinter : (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ K = (W : Set (EuclideanSpace ℝ (Fin n))) ∩ K)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₁ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), x ∉ K → g₁ x = 0)
    (hg₂ : ∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))), x ∉ K → g₂ x = 0)
    (heq : g₁ =ᵐ[volume.restrict
      ((Ω ⊓ W : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))] g₂) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), g₁ x ∂volume =
      ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), g₂ x ∂volume := by
  have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), g₁ x ∂volume =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ K, g₁ x ∂volume := by
    rw [← integral_indicator Ω.isOpen.measurableSet,
      ← integral_indicator (Ω.isOpen.measurableSet.inter hK.measurableSet)]
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp hg₁] with x hx
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxΩ,
          indicator_of_mem (⟨hxΩ, hxK⟩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ K)]
      · rw [indicator_of_mem hxΩ,
          indicator_of_notMem (fun (h : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ K) ↦ hxK h.2),
          hx hxΩ hxK]
    · rw [indicator_of_notMem hxΩ,
        indicator_of_notMem (fun (h : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ K) ↦ hxΩ h.1)]
  have h2 : ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), g₂ x ∂volume =
      ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))) ∩ K, g₂ x ∂volume := by
    rw [← integral_indicator W.isOpen.measurableSet,
      ← integral_indicator (W.isOpen.measurableSet.inter hK.measurableSet)]
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' W.isOpen.measurableSet).mp hg₂] with x hx
    by_cases hxW : x ∈ (W : Set (EuclideanSpace ℝ (Fin n)))
    · by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxW,
          indicator_of_mem (⟨hxW, hxK⟩ : x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ∩ K)]
      · rw [indicator_of_mem hxW,
          indicator_of_notMem (fun (h : x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ∩ K) ↦ hxK h.2),
          hx hxW hxK]
    · rw [indicator_of_notMem hxW,
        indicator_of_notMem (fun (h : x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ∩ K) ↦ hxW h.1)]
  have hsub : (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ K ⊆
      ((Ω ⊓ W : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) :=
    fun x hx ↦ ⟨hx.1, (hinter ▸ hx : x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ∩ K).1⟩
  rw [h1, h2, ← hinter]
  exact setIntegral_congr_ae (Ω.isOpen.measurableSet.inter hK.measurableSet)
    ((ae_restrict_iff' (Ω.isOpen.measurableSet.inter hK.measurableSet)).mp
      (ae_restrict_of_ae_restrict_of_subset hsub heq))

/-! ### Section 3: Weak solutions on smooth bounded domains and all-order regularity -/

/-- A weak solution of `-Δu = f - div F` on an open set `Ω ⊆ ℝⁿ` with either homogeneous Dirichlet
(`isDir = true`) or homogeneous Neumann (`isDir = false`) boundary condition. -/
def IsDomainDivSol {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (isDir : Bool)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (F : Fin n → W1p volume Ω 2) (u : W1p volume Ω 2) : Prop :=
  (isDir = true → u ∈ w1p0Submodule volume Ω 2) ∧
  ∀ v : W1p volume Ω 2, (isDir = true → v ∈ w1p0Submodule volume Ω 2) →
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂volume =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x * W1p.value v x ∂volume) +
      ∑ j : Fin n, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        W1p.value (F j) x * ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ ∂volume

theorem isDomainDivSol_iff {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {isDir : Bool}
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {F : Fin n → W1p volume Ω 2} {u : W1p volume Ω 2} :
    IsDomainDivSol Ω isDir f F u ↔
      (isDir = true → u ∈ w1p0Submodule volume Ω 2) ∧
      ∀ v : W1p volume Ω 2, (isDir = true → v ∈ w1p0Submodule volume Ω 2) →
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂volume =
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x * W1p.value v x ∂volume) +
          ∑ j : Fin n, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), W1p.value (F j) x *
            ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ ∂volume :=
  Iff.rfl

@[simp]
theorem isDomainDivSol_zero {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (isDir : Bool) :
    IsDomainDivSol Ω isDir 0 0 0 := by
  refine ⟨fun _ ↦ zero_mem _, fun v _ ↦ ?_⟩
  have hL : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪W1p.gradient (0 : W1p volume Ω 2) x, W1p.gradient v x⟫_ℝ ∂volume = 0 := by
    have hg0 : W1p.gradient (0 : W1p volume Ω 2) = 0 := map_zero _
    rw [hg0]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx
    change ⟪(0 : Lp (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) x, W1p.gradient v x⟫_ℝ = 0
    rw [hx, Pi.zero_apply, inner_zero_left]
  have hf0 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) x *
        W1p.value v x ∂volume = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx
    change (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) x *
      W1p.value v x = 0
    rw [hx, Pi.zero_apply, zero_mul]
  have hF0 : ∀ j : Fin n, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      W1p.value (0 : W1p volume Ω 2) x *
        ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ ∂volume = 0 := fun j ↦ by
    have hv0 : W1p.value (0 : W1p volume Ω 2) = 0 := map_zero _
    rw [hv0]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx
    change (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) x *
      ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ = 0
    rw [hx, Pi.zero_apply, zero_mul]
  change ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪W1p.gradient (0 : W1p volume Ω 2) x, W1p.gradient v x⟫_ℝ ∂volume =
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) x *
        W1p.value v x ∂volume) +
    ∑ j : Fin n, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), W1p.value (0 : W1p volume Ω 2) x *
      ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ ∂volume
  rw [hL, hf0, zero_add]
  exact (Finset.sum_eq_zero fun j _ ↦ hF0 j).symm

/-- Cutoff localization of `IsDomainDivSol`: multiplying a `W^{k+1,2}(Ω)` weak solution `U` by a
smooth compactly supported cutoff `ζ` produces a localized weak solution `u_ζ = ζ U` with data
`(f_ζ, G_ζ) ∈ W^{k,2}(Ω) × W^{k+1,2}(Ω)^n`, all vanishing a.e. outside `tsupport ζ`. -/
private theorem exists_cutoff_isDomainDivSol {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (isDir : Bool) (k : ℕ) (U : Wkp volume Ω 2 (k + 1)) (f : Wkp volume Ω 2 k)
    (F : Fin n → Wkp volume Ω 2 (k + 1))
    (hsol : IsDomainDivSol Ω isDir (Wkp.value k f) (fun j ↦ Wkp.firstOrder k (F j))
      (Wkp.firstOrder k U))
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cs : HasCompactSupport ζ) :
    ∃ (uζ : W1p volume Ω 2) (fζ : Wkp volume Ω 2 k) (Gζ : Fin n → Wkp volume Ω 2 (k + 1)),
      (W1p.value uζ =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ ζ x * Wkp.value (k + 1) U x) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set _), x ∉ tsupport ζ →
        W1p.value uζ x = 0 ∧ W1p.gradient uζ x = 0 ∧
        Wkp.value k fζ x = 0 ∧ ∀ j, Wkp.value (k + 1) (Gζ j) x = 0) ∧
      IsDomainDivSol Ω isDir (Wkp.value k fζ) (fun j ↦ Wkp.firstOrder k (Gζ j)) uζ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hζ_bd : ζ ∈ smoothBoundedDerivatives ℝ (EuclideanSpace ℝ (Fin n)) ℝ :=
    mem_smoothBoundedDerivatives_of_hasCompactSupport hζ_cd hζ_cs
  obtain ⟨M', hM'⟩ := (bddDerivOn_of_mem_smoothBoundedDerivatives hζ_bd 1 (Ω : Set _)).exists_bound
  let M : ℝ := max M' 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hζM : ∀ x ∈ (Ω : Set _), |ζ x| ≤ M := fun x hx ↦ by
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
    exact (hM' 0 (Nat.zero_le 1) x hx).trans (le_max_left _ _)
  have hgζM : ∀ x ∈ (Ω : Set _), ‖∇ ζ x‖ ≤ M := fun x hx ↦ by
    rw [gradient, LinearIsometryEquiv.norm_map, ← norm_iteratedFDeriv_one]
    exact (hM' 1 le_rfl x hx).trans (le_max_left _ _)
  let u := Wkp.firstOrder k U
  let uζ : W1p volume Ω 2 := W1p.contDiffSMul ζ hζ_cd hM0 hζM hgζM u
  -- Construct `fζ ∈ W^{k,2}(Ω)` and `Gζ j ∈ W^{k+1,2}(Ω)`.
  obtain ⟨ζf, hζf⟩ := Wkp.exists_value_ae_eq_mul_of_bddDerivOn
    (bddDerivOn_of_mem_smoothBoundedDerivatives hζ_bd k _) f
  have hD : ∀ j : Fin n, ∃ Dj : Wkp volume Ω 2 k,
      Wkp.value k Dj =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ ⟪W1p.gradient u x, b j⟫_ℝ := by
    intro j
    obtain ⟨Dj, hDj⟩ := Wkp.exists_hasWeakLineDerivOn_value k U (b j)
    have h1 := (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (b j)
    have h2 : HasWeakLineDerivOn volume Ω (W1p.value u) (Wkp.value k Dj) (b j) := by
      simpa [u, Wkp.value_firstOrder] using hDj
    refine ⟨Dj, (h2.ae_eq h1).mono fun x hx ↦ ?_⟩
    simpa [innerSL_apply_apply] using hx
  choose D hD using hD
  have hdζ : ∀ j : Fin n,
      (fun x ↦ fderiv ℝ ζ x (b j)) ∈ smoothBoundedDerivatives ℝ (EuclideanSpace ℝ (Fin n)) ℝ :=
    fun j ↦ fderiv_apply_mem_smoothBoundedDerivatives hζ_bd (b j)
  choose T_F hT_F using fun j ↦ Wkp.exists_value_ae_eq_mul_of_bddDerivOn
    (bddDerivOn_of_mem_smoothBoundedDerivatives (hdζ j) k _) (Wkp.lowerOrder k (F j))
  choose T_u hT_u using fun j ↦ Wkp.exists_value_ae_eq_mul_of_bddDerivOn
    (bddDerivOn_of_mem_smoothBoundedDerivatives (hdζ j) k _) (D j)
  let fζ : Wkp volume Ω 2 k := ζf + (∑ j : Fin n, T_F j) - ∑ j : Fin n, T_u j
  choose G1 hG1 using fun j ↦ Wkp.exists_value_ae_eq_mul_of_bddDerivOn
    (bddDerivOn_of_mem_smoothBoundedDerivatives hζ_bd (k + 1) _) (F j)
  choose G2 hG2 using fun j ↦ Wkp.exists_value_ae_eq_mul_of_bddDerivOn
    (bddDerivOn_of_mem_smoothBoundedDerivatives (hdζ j) (k + 1) _) U
  let Gζ : Fin n → Wkp volume Ω 2 (k + 1) := fun j ↦ G1 j + G2 j
  -- Pointwise a.e. formulas for `fζ` and `Gζ`.
  have hfζ_ae : Wkp.value k fζ =ᵐ[volume.restrict (Ω : Set _)] fun x ↦
      ζ x * Wkp.value k f x +
      (∑ j : Fin n, fderiv ℝ ζ x (b j) * Wkp.value (k + 1) (F j) x) -
      ∑ j : Fin n, fderiv ℝ ζ x (b j) * ⟪W1p.gradient u x, b j⟫_ℝ := by
    have hval : Wkp.value k fζ = Wkp.value k ζf + (∑ j : Fin n, Wkp.value k (T_F j)) -
        ∑ j : Fin n, Wkp.value k (T_u j) := by
      simp only [fζ, ← Wkp.valueL_apply, map_sub, map_add, map_sum]
    rw [hval]
    filter_upwards [
      Lp.coeFn_sub (Wkp.value k ζf + ∑ j, Wkp.value k (T_F j)) (∑ j, Wkp.value k (T_u j)),
      Lp.coeFn_add (Wkp.value k ζf) (∑ j, Wkp.value k (T_F j)),
      Lp.coeFn_fun_finsetSum Finset.univ fun j ↦ Wkp.value k (T_F j),
      Lp.coeFn_fun_finsetSum Finset.univ fun j ↦ Wkp.value k (T_u j),
      hζf, ae_all_iff.mpr hT_F, ae_all_iff.mpr hT_u, ae_all_iff.mpr hD]
      with x h1 h2 h3 h4 h5 h6 h7 h8
    simp only [h1, h2, h3, h4, h5, Pi.sub_apply, Pi.add_apply]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [h6 j, ← Wkp.value_succ]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [h7 j, h8 j]
  have hGζ_ae : ∀ j : Fin n, Wkp.value (k + 1) (Gζ j) =ᵐ[volume.restrict (Ω : Set _)] fun x ↦
      ζ x * Wkp.value (k + 1) (F j) x + fderiv ℝ ζ x (b j) * Wkp.value (k + 1) U x := fun j ↦ by
    have hval : Wkp.value (k + 1) (Gζ j) = Wkp.value (k + 1) (G1 j) + Wkp.value (k + 1) (G2 j) := by
      simp only [Gζ, ← Wkp.valueL_apply, map_add]
    rw [hval]
    filter_upwards [Lp.coeFn_add (Wkp.value (k + 1) (G1 j)) (Wkp.value (k + 1) (G2 j)),
      hG1 j, hG2 j] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
  refine ⟨uζ, fζ, Gζ, ?_, ?_, ?_, ?_⟩
  · filter_upwards [W1p.value_contDiffSMul_ae hζ_cd hM0 hζM hgζM u] with x hx
    rw [hx, smul_eq_mul, Wkp.value_firstOrder]
  · filter_upwards [W1p.value_contDiffSMul_ae hζ_cd hM0 hζM hgζM u,
      W1p.gradient_contDiffSMul_ae hζ_cd hM0 hζM hgζM u,
      hfζ_ae, ae_all_iff.mpr hGζ_ae] with x h1 h2 h3 h4 hx
    have hζ0 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hfd0 : fderiv ℝ ζ x = 0 := fderiv_of_notMem_tsupport ℝ hx
    have hg0 : ∇ ζ x = 0 := by rw [gradient, hfd0, map_zero]
    dsimp only [uζ]
    refine ⟨by simp [h1, hζ0], by simp [h2, hζ0, hg0], ?_, fun j ↦ ?_⟩
    · simp [h3, hζ0, hfd0]
    · simp [h4 j, hζ0, hfd0]
  · intro hdir
    exact W1p.contDiffSMul_mem_w1p0Submodule hζ_cd hM0 hζM hgζM (hsol.1 hdir)
  · intro v hv
    let ζv : W1p volume Ω 2 := W1p.contDiffSMul ζ hζ_cd hM0 hζM hgζM v
    have hζv_adm : isDir = true → ζv ∈ w1p0Submodule volume Ω 2 := fun hdir ↦
      W1p.contDiffSMul_mem_w1p0Submodule hζ_cd hM0 hζM hgζM (hv hdir)
    have hweak := hsol.2 ζv hζv_adm
    have hgrad_ζ_coord : ∀ x (j : Fin n), ⟪∇ ζ x, b j⟫_ℝ = fderiv ℝ ζ x (b j) := fun x j ↦ by
      rw [inner_gradient_left]
    have hinner_grad : ∀ x (w : EuclideanSpace ℝ (Fin n)),
        ⟪w, ∇ ζ x⟫_ℝ = ∑ j : Fin n, fderiv ℝ ζ x (b j) * ⟪w, b j⟫_ℝ := fun x w ↦ by
      have h := b.sum_inner_mul_inner (∇ ζ x) w
      rw [real_inner_comm]
      calc ⟪∇ ζ x, w⟫_ℝ = ∑ j : Fin n, ⟪∇ ζ x, b j⟫_ℝ * ⟪b j, w⟫_ℝ := h.symm
        _ = ∑ j : Fin n, fderiv ℝ ζ x (b j) * ⟪w, b j⟫_ℝ :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hgrad_ζ_coord, real_inner_comm (b j)]
    -- Integrability of each term to manipulate integrals cleanly.
    have hint_L : Integrable (fun x ↦ ⟪W1p.gradient uζ x, W1p.gradient v x⟫_ℝ)
        (volume.restrict (Ω : Set _)) :=
      L2.integrable_inner (W1p.gradient uζ) (W1p.gradient v)
    have hint_uζv : Integrable (fun x ↦ ⟪W1p.gradient u x, W1p.gradient ζv x⟫_ℝ)
        (volume.restrict (Ω : Set _)) :=
      L2.integrable_inner (W1p.gradient u) (W1p.gradient ζv)
    have hint_f : Integrable (fun x ↦ Wkp.value k fζ x * W1p.value v x)
        (volume.restrict (Ω : Set _)) :=
      (Lp.memLp (Wkp.value k fζ)).integrable_mul (Lp.memLp (W1p.value v))
    have hint_G : ∀ j : Fin n, Integrable (fun x ↦ W1p.value (Wkp.firstOrder k (Gζ j)) x *
        ⟪W1p.gradient v x, b j⟫_ℝ) (volume.restrict (Ω : Set _)) := fun j ↦
      (Lp.memLp (W1p.value (Wkp.firstOrder k (Gζ j)))).integrable_mul
        ((Lp.memLp (W1p.gradient v)).inner_const (b j))
    have hint_F : ∀ j : Fin n, Integrable (fun x ↦ W1p.value (Wkp.firstOrder k (F j)) x *
        ⟪W1p.gradient ζv x, b j⟫_ℝ) (volume.restrict (Ω : Set _)) := fun j ↦
      (Lp.memLp (W1p.value (Wkp.firstOrder k (F j)))).integrable_mul
        ((Lp.memLp (W1p.gradient ζv)).inner_const (b j))
    have hint_fv : Integrable (fun x ↦ Wkp.value k f x * W1p.value ζv x)
        (volume.restrict (Ω : Set _)) :=
      (Lp.memLp (Wkp.value k f)).integrable_mul (Lp.memLp (W1p.value ζv))
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_F j,
      ← integral_add hint_fv (integrable_finsetSum Finset.univ fun j _ ↦ hint_F j)] at hweak
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_G j,
      ← integral_add hint_f (integrable_finsetSum Finset.univ fun j _ ↦ hint_G j)]
    -- Subtract `hweak` from the goal: pointwise algebraic identity!
    have hdiff : ∫ x in (Ω : Set _),
        (⟪W1p.gradient uζ x, W1p.gradient v x⟫_ℝ - ⟪W1p.gradient u x, W1p.gradient ζv x⟫_ℝ) =
      ∫ x in (Ω : Set _),
        ((Wkp.value k fζ x * W1p.value v x +
          ∑ j : Fin n, W1p.value (Wkp.firstOrder k (Gζ j)) x * ⟪W1p.gradient v x, b j⟫_ℝ) -
        (Wkp.value k f x * W1p.value ζv x +
          ∑ j : Fin n, W1p.value (Wkp.firstOrder k (F j)) x * ⟪W1p.gradient ζv x, b j⟫_ℝ)) := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_contDiffSMul_ae hζ_cd hM0 hζM hgζM u,
        W1p.gradient_contDiffSMul_ae hζ_cd hM0 hζM hgζM u,
        W1p.value_contDiffSMul_ae hζ_cd hM0 hζM hgζM v,
        W1p.gradient_contDiffSMul_ae hζ_cd hM0 hζM hgζM v,
        hfζ_ae, ae_all_iff.mpr hGζ_ae] with x huζv huζg hvζv hvζg hfζx hGζx
      simp only [Wkp.value_firstOrder]
      rw [huζg, hvζv, hvζg, hfζx]
      have hGsum : (∑ j : Fin n, Wkp.value (k + 1) (Gζ j) x * ⟪W1p.gradient v x, b j⟫_ℝ) =
          (∑ j : Fin n, ζ x * Wkp.value (k + 1) (F j) x * ⟪W1p.gradient v x, b j⟫_ℝ) +
          Wkp.value (k + 1) U x * ⟪W1p.gradient v x, ∇ ζ x⟫_ℝ := by
        rw [hinner_grad x (W1p.gradient v x), Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hGζx j]
        ring
      have hFsum : (∑ j : Fin n, Wkp.value (k + 1) (F j) x *
            ⟪ζ x • W1p.gradient v x + W1p.value v x • ∇ ζ x, b j⟫_ℝ) =
          (∑ j : Fin n, ζ x * Wkp.value (k + 1) (F j) x * ⟪W1p.gradient v x, b j⟫_ℝ) +
          (∑ j : Fin n, fderiv ℝ ζ x (b j) * Wkp.value (k + 1) (F j) x) * W1p.value v x := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hgrad_ζ_coord]
        ring
      rw [hGsum, hFsum, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        hinner_grad x (W1p.gradient u x), smul_eq_mul, real_inner_comm (∇ ζ x) (W1p.gradient v x)]
      have hUval : W1p.value u x = Wkp.value (k + 1) U x := by rw [Wkp.value_firstOrder]
      rw [hUval]
      ring
    have hR1 : Integrable (fun x ↦ Wkp.value k fζ x * W1p.value v x +
        ∑ j : Fin n, W1p.value (Wkp.firstOrder k (Gζ j)) x * ⟪W1p.gradient v x, b j⟫_ℝ)
        (volume.restrict (Ω : Set _)) :=
      hint_f.add (integrable_finsetSum Finset.univ fun j _ ↦ hint_G j)
    have hR2 : Integrable (fun x ↦ Wkp.value k f x * W1p.value ζv x +
        ∑ j : Fin n, W1p.value (Wkp.firstOrder k (F j)) x * ⟪W1p.gradient ζv x, b j⟫_ℝ)
        (volume.restrict (Ω : Set _)) :=
      hint_fv.add (integrable_finsetSum Finset.univ fun j _ ↦ hint_F j)
    rw [integral_sub hint_L hint_uζv, integral_sub hR1 hR2] at hdiff
    linarith

/-- Interior regularity step: a weak solution on a bounded domain `Ω` supported in a compact subset
`K ⊆ Ω` lifts to `W^{k+2,2}(Ω)` via translation into `halfSpaceN hn`. -/
private theorem exists_wkp_of_isDomainDivSol_interior {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (isDir : Bool) (k : ℕ) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_cpt : IsCompact K) (hK_sub : K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (f : Wkp volume Ω 2 k) (F : Fin n → Wkp volume Ω 2 (k + 1)) (u : W1p volume Ω 2)
    (hvan : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), x ∉ K →
      W1p.value u x = 0 ∧ W1p.gradient u x = 0 ∧
      Wkp.value k f x = 0 ∧ ∀ j, Wkp.value (k + 1) (F j) x = 0)
    (hsol : IsDomainDivSol Ω isDir (Wkp.value k f) (fun j ↦ Wkp.firstOrder k (F j)) u) :
    ∃ U : Wkp volume Ω 2 (k + 2), Wkp.firstOrder (k + 1) U = u := by
  let H := halfSpaceN hn
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨r, hr⟩ := hΩ_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max r 0 + 1
  let s : EuclideanSpace ℝ (Fin n) := R • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have hs0 : coord0 hn s = R := by
    simp [s, coord0_apply]
  have hmaps_Ω : MapsTo (· + s) (Ω : Set _) (H : Set _) := fun x hx ↦ by
    have hxb : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hr hx
    have hx0 : |coord0 hn x| ≤ ‖x‖ := by
      rw [coord0_apply]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x ⟨0, by omega⟩
    have hle : -(r) < coord0 hn x := by linarith [(abs_le.mp hx0).1]
    refine (mem_halfSpaceN_iff hn).mpr ?_
    rw [map_add, hs0]
    linarith [le_max_left r 0]
  let Ωint : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(· + s) ⁻¹' (H : Set _), H.isOpen.preimage (by fun_prop)⟩
  have hΩ_le : Ω ≤ Ωint := hmaps_Ω
  have hΩint_K : (Ωint : Set _) ∩ K ⊆ Ω := fun _ hx ↦ hK_sub hx.2
  have hinter_K : (Ω : Set _) ∩ K = (Ωint : Set _) ∩ K :=
    Subset.antisymm (fun _ hx ↦ ⟨hΩ_le hx.1, hx.2⟩) (fun _ hx ↦ ⟨hK_sub hx.2, hx.2⟩)
  -- Transfer `u, f, F` from `Ω` to `Ωint` (zero outside `K`).
  let u1 : Wkp volume Ω 2 1 := u
  obtain ⟨u_int, hu_int_r, hu_int_0, hu_int_val⟩ :=
    exists_wkp_transfer_of_vanish_off_closed hK_cpt.isClosed hΩint_K 1 u1
      (hvan.mono fun x hx hxK ↦ by rw [Wkp.value_one u1]; exact (hx hxK).1)
  obtain ⟨f_int, hf_int_r, hf_int_0, hf_int_val⟩ :=
    exists_wkp_transfer_of_vanish_off_closed hK_cpt.isClosed hΩint_K k f
      (hvan.mono fun x hx hxK ↦ (hx hxK).2.2.1)
  choose F_int hF_int_r hF_int_0 hF_int_val using fun j ↦
    exists_wkp_transfer_of_vanish_off_closed hK_cpt.isClosed hΩint_K (k + 1) (F j)
      (hvan.mono fun x hx hxK ↦ (hx hxK).2.2.2 j)
  let uI : W1p volume Ωint 2 := (u_int : W1p volume Ωint 2)
  -- Check `uI` satisfies `IsDomainDivSol Ωint false ...`.
  obtain ⟨θ, Mθ, hθ_cd, -, hθ_one, hθ_cpt, hθ_ts, hMθ0, hθM, hgθM⟩ :=
    hK_cpt.exists_contDiff_cutoff_with_bounds Ω.isOpen hK_sub
  have huI_eq_r : W1p.restrictL hΩ_le uI = u := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_restrictL_ae hΩ_le uI,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hΩ_le) hu_int_val,
      ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 hxΩ
    rw [h1, show W1p.value uI x = Wkp.value 1 u_int x by rw [Wkp.value_one], h2,
      indicator_of_mem hxΩ, Wkp.value_one u1]
  have huI_van : ∀ᵐ x ∂volume.restrict (Ωint : Set _),
      x ∉ K → W1p.value uI x = 0 ∧ W1p.gradient uI x = 0 := by
    let Wc : Opens (EuclideanSpace ℝ (Fin n)) := Ωint ⊓ ⟨Kᶜ, hK_cpt.isClosed.isOpen_compl⟩
    have hKc : Wc ≤ Ωint := inf_le_left
    have h0 : W1p.restrictL hKc uI = 0 := by
      refine W1p.ext_value (Lp.ext ?_)
      have hv0 : W1p.value (0 : W1p volume Wc 2) = 0 := map_zero _
      rw [hv0]
      have h1 := Wkp.value_restrictL_ae hKc 1 u_int
      rw [hu_int_0] at h1
      have hw0 : Wkp.value 1 (0 : Wkp volume Wc 2 1) = 0 := by rw [← Wkp.valueL_apply, map_zero]
      rw [hw0] at h1
      filter_upwards [W1p.value_restrictL_ae hKc uI, h1] with x hx1 hx2
      rw [hx1, show W1p.value uI x = Wkp.value 1 u_int x by rw [Wkp.value_one], ← hx2]
    have hgrad0 : W1p.gradient uI =ᵐ[volume.restrict (Wc : Set _)] 0 := by
      have hg := W1p.gradient_restrictL_ae hKc uI
      rw [h0] at hg
      have hg0 : W1p.gradient (0 : W1p volume Wc 2) = 0 := map_zero _
      rw [hg0] at hg
      exact hg.symm.trans (Lp.coeFn_zero _ 2 _)
    have hval0 : W1p.value uI =ᵐ[volume.restrict (Wc : Set _)] 0 := by
      have hv := W1p.value_restrictL_ae hKc uI
      rw [h0] at hv
      have hv0 : W1p.value (0 : W1p volume Wc 2) = 0 := map_zero _
      rw [hv0] at hv
      exact hv.symm.trans (Lp.coeFn_zero _ 2 _)
    rw [ae_restrict_iff' Ωint.isOpen.measurableSet]
    filter_upwards [(ae_restrict_iff' (Ωint.isOpen.measurableSet.inter
        hK_cpt.isClosed.isOpen_compl.measurableSet)).mp hval0,
      (ae_restrict_iff' (Ωint.isOpen.measurableSet.inter
        hK_cpt.isClosed.isOpen_compl.measurableSet)).mp hgrad0] with x hv hg hxΩ hxK
    exact ⟨hv ⟨hxΩ, hxK⟩, hg ⟨hxΩ, hxK⟩⟩
  have hsol_int : IsDomainDivSol Ωint false (Wkp.value k f_int)
      (fun j ↦ Wkp.firstOrder k (F_int j)) uI := by
    refine ⟨fun h ↦ Bool.noConfusion h, fun w _ ↦ ?_⟩
    let wΩ : W1p volume Ω 2 :=
      W1p.contDiffSMul θ hθ_cd hMθ0 (fun x _ ↦ hθM x) (fun x _ ↦ hgθM x) (W1p.restrictL hΩ_le w)
    have hwΩ_adm : isDir = true → wΩ ∈ w1p0Submodule volume Ω 2 := fun _ ↦
      W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport ENNReal.ofNat_ne_top hθ_cd hMθ0
        (fun x _ ↦ hθM x) (fun x _ ↦ hgθM x) hθ_cpt hθ_ts (W1p.restrictL hΩ_le w)
    have hweak := hsol.2 wΩ hwΩ_adm
    have hθ_grad0 : ∀ x ∈ K, ∇ θ x = 0 := fun x hx ↦ by
      have hnb := mem_interior_iff_mem_nhds.mp (hθ_one hx)
      have hev : θ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := Filter.mem_of_superset hnb fun y hy ↦ hy
      rw [gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
    have hΩinf : ((Ω ⊓ Ωint : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) =
        (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      Set.inter_eq_left.mpr (SetLike.coe_subset_coe.mpr hΩ_le)
    have hgrad_uI_eq : W1p.gradient uI =ᵐ[volume.restrict (Ω : Set _)] W1p.gradient u := by
      have h := W1p.gradient_restrictL_ae hΩ_le uI
      rw [huI_eq_r] at h
      exact h.symm
    have hwΩ_eq_K : ∀ᵐ x ∂volume.restrict (Ω : Set _), x ∈ K →
        W1p.value wΩ x = W1p.value w x ∧ W1p.gradient wΩ x = W1p.gradient w x := by
      filter_upwards [W1p.value_contDiffSMul_ae hθ_cd hMθ0 (fun x _ ↦ hθM x) (fun x _ ↦ hgθM x)
          (W1p.restrictL hΩ_le w),
        W1p.gradient_contDiffSMul_ae hθ_cd hMθ0 (fun x _ ↦ hθM x) (fun x _ ↦ hgθM x)
          (W1p.restrictL hΩ_le w),
        W1p.value_restrictL_ae hΩ_le w, W1p.gradient_restrictL_ae hΩ_le w] with x h1 h2 h3 h4 hxK
      have hθ1 : θ x = 1 := interior_subset (hθ_one hxK)
      rw [h1, h2, h3, h4, hθ1, hθ_grad0 x hxK]
      simp
    have hL_eq : ∫ x in (Ωint : Set _), ⟪W1p.gradient uI x, W1p.gradient w x⟫_ℝ =
        ∫ x in (Ω : Set _), ⟪W1p.gradient u x, W1p.gradient wΩ x⟫_ℝ := by
      symm
      refine setIntegral_eq_of_ae_eq_inter_of_vanish_off_closed hK_cpt.isClosed hinter_K
        (hvan.mono fun x hx hxK ↦ by rw [(hx hxK).2.1, inner_zero_left])
        (huI_van.mono fun x hx hxK ↦ by rw [(hx hxK).2, inner_zero_left]) ?_
      rw [hΩinf]
      filter_upwards [hvan, hgrad_uI_eq, hwΩ_eq_K] with x hv hgu hwK
      by_cases hxK : x ∈ K
      · rw [hgu, (hwK hxK).2]
      · rw [hgu, (hv hxK).2.1, inner_zero_left, inner_zero_left]
    have hf_eq : ∫ x in (Ωint : Set _), Wkp.value k f_int x * W1p.value w x =
        ∫ x in (Ω : Set _), Wkp.value k f x * W1p.value wΩ x := by
      symm
      refine setIntegral_eq_of_ae_eq_inter_of_vanish_off_closed hK_cpt.isClosed hinter_K
        (hvan.mono fun x hx hxK ↦ by rw [(hx hxK).2.2.1, zero_mul])
        (by
          filter_upwards [hf_int_val,
            ae_restrict_of_ae ((ae_restrict_iff' Ω.isOpen.measurableSet).mp hvan)]
            with x h1 h2 hxK
          rw [h1]
          by_cases hxΩ : x ∈ (Ω : Set _)
          · rw [indicator_of_mem hxΩ, (h2 hxΩ hxK).2.2.1, zero_mul]
          · rw [indicator_of_notMem hxΩ, zero_mul]) ?_
      rw [hΩinf]
      filter_upwards [hvan,
        ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hΩ_le) hf_int_val,
        ae_restrict_mem Ω.isOpen.measurableSet, hwΩ_eq_K] with x hv hfI hxΩ hwK
      rw [hfI, indicator_of_mem hxΩ]
      by_cases hxK : x ∈ K
      · rw [(hwK hxK).1]
      · rw [(hv hxK).2.2.1, zero_mul, zero_mul]
    have hF_eq : ∀ j : Fin n,
        ∫ x in (Ωint : Set _), W1p.value (Wkp.firstOrder k (F_int j)) x *
          ⟪W1p.gradient w x, b j⟫_ℝ =
        ∫ x in (Ω : Set _), W1p.value (Wkp.firstOrder k (F j)) x *
          ⟪W1p.gradient wΩ x, b j⟫_ℝ := fun j ↦ by
      symm
      simp only [Wkp.value_firstOrder]
      refine setIntegral_eq_of_ae_eq_inter_of_vanish_off_closed hK_cpt.isClosed hinter_K
        (hvan.mono fun x hx hxK ↦ by rw [(hx hxK).2.2.2 j, zero_mul])
        (by
          filter_upwards [hF_int_val j, ae_restrict_of_ae
            ((ae_restrict_iff' Ω.isOpen.measurableSet).mp hvan)] with x h1 h2 hxK
          rw [h1]
          by_cases hxΩ : x ∈ (Ω : Set _)
          · rw [indicator_of_mem hxΩ, (h2 hxΩ hxK).2.2.2 j, zero_mul]
          · rw [indicator_of_notMem hxΩ, zero_mul]) ?_
      rw [hΩinf]
      filter_upwards [hvan,
        ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hΩ_le) (hF_int_val j),
        ae_restrict_mem Ω.isOpen.measurableSet, hwΩ_eq_K] with x hv hFI hxΩ hwK
      rw [hFI, indicator_of_mem hxΩ]
      by_cases hxK : x ∈ K
      · rw [(hwK hxK).2]
      · rw [(hv hxK).2.2.2 j, zero_mul, zero_mul]
    rw [hL_eq, hf_eq]
    convert hweak using 2
    exact Finset.sum_congr rfl fun j _ ↦ hF_eq j
  -- Translate `Ωint` into `H = halfSpaceN hn` via `Φ(y) = y + (-s)` and `Ψ(x) = x + s`.
  have hmaps_H : MapsTo (· + (-s)) (H : Set _) (Ωint : Set _) := fun y hy ↦ by
    change y + (-s) + s ∈ (H : Set _)
    simpa [add_assoc] using hy
  have hmaps_I : MapsTo (· + s) (Ωint : Set _) (H : Set _) := fun x hx ↦ hx
  have himg_H : (· + (-s)) '' (H : Set _) = (Ωint : Set _) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hmaps_H hy
    · intro hx; exact ⟨x + s, hx, by simp [add_assoc]⟩
  have hcov_H : ∀ m : ℕ, Wkp.IsChangeOfVariables m H Ωint (· + (-s)) 1 1 :=
    fun m ↦ Wkp.IsChangeOfVariables.add_const (-s) hmaps_H
  have hcov_I : ∀ m : ℕ, Wkp.IsChangeOfVariables m Ωint H (· + s) 1 1 :=
    fun m ↦ Wkp.IsChangeOfVariables.add_const s hmaps_I
  let uH : W1p volume H 2 := W1p.compL (· + (-s)) ENNReal.ofNat_ne_top (hcov_H 1).differentiableOn
    (hcov_H 1).injOn (hcov_H 1).mapsTo (hcov_H 1).norm_fderiv_le (hcov_H 1).pos
    (hcov_H 1).le_abs_det uI
  let fH : Wkp volume H 2 k := Wkp.compL (hcov_H k) f_int
  let FH : Fin n → Wkp volume H 2 (k + 1) :=
    fun j ↦ Wkp.compL (hcov_H (k + 1)) (F_int j)
  have hsol_H : IsHalfSpaceDivSol hn false (fun _ ↦ 1) (Wkp.value k fH)
      (fun j ↦ Wkp.firstOrder k (FH j)) uH := by
    refine (isHalfSpaceDivSol_iff hn _ _ _ _ _).mpr ⟨fun h ↦ Bool.noConfusion h, fun v _ ↦ ?_⟩
    let w : W1p volume Ωint 2 := W1p.compL (· + s) ENNReal.ofNat_ne_top (hcov_I 1).differentiableOn
      (hcov_I 1).injOn (hcov_I 1).mapsTo (hcov_I 1).norm_fderiv_le (hcov_I 1).pos
      (hcov_I 1).le_abs_det v
    have hw_comp : W1p.compL (· + (-s)) ENNReal.ofNat_ne_top (hcov_H 1).differentiableOn
        (hcov_H 1).injOn (hcov_H 1).mapsTo (hcov_H 1).norm_fderiv_le (hcov_H 1).pos
        (hcov_H 1).le_abs_det w = v :=
      W1p.compL_compL_of_leftInvOn _ ENNReal.ofNat_ne_top _ _ _ _ _ _
        (hcov_I 1).differentiableOn (hcov_I 1).injOn (hcov_I 1).mapsTo (hcov_I 1).norm_fderiv_le
        (hcov_I 1).pos (hcov_I 1).le_abs_det (fun y _ ↦ by simp [add_assoc]) v
    have hpb_one : pullbackPrincipal (· + (-s))
        (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) = fun _ ↦ 1 := by
      funext y
      have hfd : fderiv ℝ (· + (-s)) y = ContinuousLinearMap.id ℝ _ := by simp [fderiv_add_const]
      have hid : (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) = 1 :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm_apply_eq.mpr (by ext v i; simp)
      rw [pullbackPrincipal_apply, hfd, hid]
      simp [ContinuousLinearMap.det]
    have hpb_drift : pullbackDrift (· + (-s))
        (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = 0 := by
      funext y; simp [pullbackDrift_apply]
    have hpb_dens : pullbackDensity (· + (-s)) (0 : EuclideanSpace ℝ (Fin n) → ℝ) = 0 := by
      funext y; simp [pullbackDensity_apply]
    have hE := energyFormH1_compL (mu := volume) (hcov_H 1).differentiableOn (hcov_H 1).injOn
      (hcov_H 1).mapsTo (hcov_H 1).norm_fderiv_le (hcov_H 1).pos (hcov_H 1).le_abs_det himg_H
      (fun _ ↦ 1) 0 0 uI w
    rw [hpb_one, hpb_drift, hpb_dens, hw_comp] at hE
    change energyFormH1 (fun _ ↦ 1) 0 0 uH v = _ at hE
    rw [hE, energyFormH1_one_eq_integral_inner_gradient, hsol_int.2 w (fun h ↦ Bool.noConfusion h)]
    have hf_cov : ∫ x in (Ωint : Set _), Wkp.value k f_int x * W1p.value w x =
        ∫ y in (H : Set _), Wkp.value k fH y * W1p.value v y := by
      have h := setIntegral_pullbackDensity_mul_value_compL (mu := volume) (p := 2)
        ENNReal.ofNat_ne_top (hcov_H 1).differentiableOn (hcov_H 1).injOn (hcov_H 1).mapsTo
        (hcov_H 1).norm_fderiv_le (hcov_H 1).pos (hcov_H 1).le_abs_det himg_H (Wkp.value k f_int) w
      rw [hw_comp] at h
      rw [← h]
      refine integral_congr_ae ?_
      filter_upwards [Wkp.value_compL_ae (hcov_H k) f_int] with y hy
      rw [hy, pullbackDensity_apply]
      have hfd : fderiv ℝ (· + (-s)) y = ContinuousLinearMap.id ℝ _ := by simp [fderiv_add_const]
      rw [hfd]
      simp [ContinuousLinearMap.det]
    have hF_cov : ∀ j : Fin n,
        ∫ x in (Ωint : Set _), W1p.value (Wkp.firstOrder k (F_int j)) x *
          ⟪W1p.gradient w x, b j⟫_ℝ =
        ∫ y in (H : Set _), W1p.value (Wkp.firstOrder k (FH j)) y *
          ⟪W1p.gradient v y, b j⟫_ℝ := fun j ↦ by
      have h := integral_image_eq_integral_abs_det_fderiv_smul volume H.isOpen.measurableSet
        (fun y _ ↦ ((hasFDerivAt_id y).add_const (-s)).hasFDerivWithinAt)
        (hcov_H 1).injOn fun x ↦ W1p.value (Wkp.firstOrder k (F_int j)) x *
          ⟪W1p.gradient w x, b j⟫_ℝ
      dsimp only [id_eq] at h
      rw [himg_H] at h
      rw [h]
      refine integral_congr_ae ?_
      have hgv := W1p.gradient_compL_ae (· + (-s)) ENNReal.ofNat_ne_top (hcov_H 1).differentiableOn
        (hcov_H 1).injOn (hcov_H 1).mapsTo (hcov_H 1).norm_fderiv_le (hcov_H 1).pos
        (hcov_H 1).le_abs_det w
      rw [hw_comp] at hgv
      filter_upwards [hgv, Wkp.value_compL_ae (hcov_H (k + 1)) (F_int j)]
        with y hgy hFy
      have hfd : fderiv ℝ (· + (-s)) y = ContinuousLinearMap.id ℝ _ := by simp [fderiv_add_const]
      rw [hfd] at hgy
      simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] at hgy
      simp [Wkp.value_firstOrder, FH, hgy, hFy, ContinuousLinearMap.det]
    rw [hf_cov]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ hF_cov j
  obtain ⟨UH, hUH⟩ := exists_wkp_of_isHalfSpaceDivSol hn false (isSmoothEllipticCoeff_one hn) k
    fH FH uH hsol_H
  have hcov_Ω := Wkp.IsChangeOfVariables.add_const (k := k + 2) (U := Ω) (V := H) s hmaps_Ω
  refine ⟨Wkp.compL hcov_Ω UH, ?_⟩
  refine W1p.ext_value (Lp.ext ?_)
  have huH_val := W1p.value_compL_ae (· + (-s)) ENNReal.ofNat_ne_top (hcov_H 1).differentiableOn
    (hcov_H 1).injOn (hcov_H 1).mapsTo (hcov_H 1).norm_fderiv_le (hcov_H 1).pos
    (hcov_H 1).le_abs_det uI
  have hUH_val : Wkp.value (k + 2) UH = W1p.value uH := by
    rw [← Wkp.value_firstOrder (k + 1) UH, hUH]
  filter_upwards [Wkp.value_compL_ae hcov_Ω UH,
    hcov_Ω.ae_comp (show Wkp.value (k + 2) UH =ᵐ[volume.restrict (H : Set _)]
      fun y ↦ W1p.value uI (y + (-s)) by rw [hUH_val]; exact huH_val),
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hΩ_le) hu_int_val,
    ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 h3 hxΩ
  rw [Wkp.value_firstOrder, h1, h2]
  have hcancel : x + s + -s = x := by simp [add_assoc]
  rw [hcancel, show W1p.value uI x = Wkp.value 1 u_int x by rw [Wkp.value_one], h3,
    indicator_of_mem hxΩ, Wkp.value_one u1]

/-- Pullback regularity on a globally flattened half-space `Ωi = Ψ⁻¹'(halfSpaceN hn)`. -/
private theorem exists_wkp_of_isDomainDivSol_flattened {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g)
    (isDir : Bool) (k : ℕ)
    {Ωi : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩi_eq : (Ωi : Set (EuclideanSpace ℝ (Fin n))) =
      flattenInv hn e g ⁻¹' (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))))
    (f_i : Wkp volume Ωi 2 k) (F_i : Fin n → Wkp volume Ωi 2 (k + 1)) (uI : W1p volume Ωi 2)
    (hsol_Ωi : IsDomainDivSol Ωi isDir (Wkp.value k f_i)
      (fun j ↦ Wkp.firstOrder k (F_i j)) uI) :
    ∃ U_Ωi : Wkp volume Ωi 2 (k + 2),
      Wkp.value (k + 2) U_Ωi =ᵐ[volume.restrict (Ωi : Set (EuclideanSpace ℝ (Fin n)))]
        W1p.value uI := by
  let H := halfSpaceN hn
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let Φ := flattenFwd hn e g
  let Ψ := flattenInv hn e g
  have hΦ_cd := contDiff_flattenFwd hn e hg hg_cs
  have hΨ_cd := contDiff_flattenInv hn e hg hg_cs
  have hmaps_Φ : MapsTo Φ (H : Set _) (Ωi : Set _) := fun y hy ↦ by
    rw [hΩi_eq]
    change Ψ (Φ y) ∈ (H : Set _)
    dsimp only [Φ, Ψ]
    rwa [flattenInv_flattenFwd]
  have hmaps_Ψ : MapsTo Ψ (Ωi : Set _) (H : Set _) := fun x hx ↦ by
    rw [hΩi_eq] at hx
    exact hx
  have himg_Φ : Φ '' (H : Set _) = (Ωi : Set _) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hmaps_Φ hy
    · intro hx; exact ⟨Ψ x, hmaps_Ψ hx, flattenFwd_flattenInv hn e g x⟩
  obtain ⟨LΦ, hLΦ⟩ := isChangeOfVariables_flattenFwd hn e hg hg_cs (k + 2)
  obtain ⟨LΨ, hLΨ⟩ := isChangeOfVariables_flattenInv hn e hg hg_cs (k + 2)
  have hcov_Φ : Wkp.IsChangeOfVariables (k + 2) H Ωi Φ LΦ 1 := hLΦ H Ωi hmaps_Φ
  have hcov_Ψ : Wkp.IsChangeOfVariables (k + 2) Ωi H Ψ LΨ 1 := hLΨ Ωi H hmaps_Ψ
  have hcov_Φ1 : Wkp.IsChangeOfVariables 1 H Ωi Φ LΦ 1 := hcov_Φ.mono (by omega)
  have hcov_Ψ1 : Wkp.IsChangeOfVariables 1 Ωi H Ψ LΨ 1 := hcov_Ψ.mono (by omega)
  have hcov_Φk : Wkp.IsChangeOfVariables k H Ωi Φ LΦ 1 := hcov_Φ.mono (by omega)
  have hcov_Φk1 : Wkp.IsChangeOfVariables (k + 1) H Ωi Φ LΦ 1 := hcov_Φ.mono (by omega)
  let uH : W1p volume H 2 := W1p.compL Φ ENNReal.ofNat_ne_top hcov_Φ1.differentiableOn
    hcov_Φ1.injOn hcov_Φ1.mapsTo hcov_Φ1.norm_fderiv_le hcov_Φ1.pos hcov_Φ1.le_abs_det uI
  let fH : Wkp volume H 2 k := Wkp.compL hcov_Φk f_i
  let c_mat : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun m j y ↦ ⟪b m, fderiv ℝ Ψ (Φ y) (b j)⟫_ℝ
  have hc_bd : ∀ m j : Fin n,
      c_mat m j ∈ smoothBoundedDerivatives ℝ (EuclideanSpace ℝ (Fin n)) ℝ := fun m j ↦
    comp_mem_smoothBoundedDerivatives_of_bounded_derivs hΦ_cd
      (bounded_derivs_flattenFwd hn e hg hg_cs)
      (inner_fderiv_mem_smoothBoundedDerivatives_of_bounded_derivs hΨ_cd
        (bounded_derivs_flattenInv hn e hg hg_cs) (b j) (b m))
  let F_comp : Fin n → Wkp volume H 2 (k + 1) :=
    fun j ↦ Wkp.compL hcov_Φk1 (F_i j)
  choose G_term hG_term using fun m j ↦
    Wkp.exists_value_ae_eq_mul_of_bddDerivOn
      (bddDerivOn_of_mem_smoothBoundedDerivatives (hc_bd m j) (k + 1) _) (F_comp j)
  let GH : Fin n → Wkp volume H 2 (k + 1) := fun m ↦ ∑ j : Fin n, G_term m j
  have hGH_ae : ∀ m : Fin n, Wkp.value (k + 1) (GH m) =ᵐ[volume.restrict (H : Set _)]
      fun y ↦ ∑ j : Fin n, c_mat m j y * Wkp.value (k + 1) (F_i j) (Φ y) := fun m ↦ by
    have hval : Wkp.value (k + 1) (GH m) = ∑ j : Fin n, Wkp.value (k + 1) (G_term m j) := by
      simp only [GH, ← Wkp.valueL_apply, map_sum]
    rw [hval]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun j ↦ Wkp.value (k + 1) (G_term m j),
      ae_all_iff.mpr fun j ↦ hG_term m j,
      ae_all_iff.mpr fun j ↦ Wkp.value_compL_ae hcov_Φk1 (F_i j)]
      with y h1 h2 h3
    rw [h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [F_comp] at h2
    rw [h2 j, h3 j]
  have hcomp_adj : ∀ y, (fderiv ℝ Ψ (Φ y)).adjoint.comp (fderiv ℝ Φ y).adjoint =
      ContinuousLinearMap.id ℝ _ := fun y ↦ by
    rw [← ContinuousLinearMap.adjoint_comp]
    have hΨΦ : Ψ (Φ y) = y := flattenInv_flattenFwd hn e g y
    have hΦd : HasFDerivAt Φ (fderiv ℝ Φ y) (Ψ (Φ y)) := by
      rw [hΨΦ]
      exact (hΦ_cd.differentiable (by simp) y).hasFDerivAt
    have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ (Φ y)) (Φ y) :=
      (hΨ_cd.differentiable (by simp) (Φ y)).hasFDerivAt
    have hid : (Φ ∘ Ψ) = id := funext (flattenFwd_flattenInv hn e g)
    have h := hΦd.comp (Φ y) hΨd
    rw [hid] at h
    rw [h.unique (hasFDerivAt_id (Φ y)), ContinuousLinearMap.adjoint_id]
  have hsol_H : IsHalfSpaceDivSol hn isDir (pullbackPrincipal Φ (fun _ ↦ 1))
      (Wkp.value k fH) (fun m ↦ Wkp.firstOrder k (GH m)) uH := by
    refine (isHalfSpaceDivSol_iff hn _ _ _ _ _).mpr ⟨fun hdir ↦ ?_, fun v hv ↦ ?_⟩
    · exact W1p.compL_mem_w1p0Submodule_of_leftInvOn Φ ENNReal.ofNat_ne_top
        hcov_Φ1.differentiableOn hcov_Φ1.injOn hcov_Φ1.mapsTo hcov_Φ1.norm_fderiv_le
        hcov_Φ1.pos hcov_Φ1.le_abs_det hΨ_cd.continuous.continuousOn hmaps_Ψ
        (fun y _ ↦ flattenInv_flattenFwd hn e g y) (hsol_Ωi.1 hdir)
    · let w : W1p volume Ωi 2 := W1p.compL Ψ ENNReal.ofNat_ne_top hcov_Ψ1.differentiableOn
        hcov_Ψ1.injOn hcov_Ψ1.mapsTo hcov_Ψ1.norm_fderiv_le hcov_Ψ1.pos hcov_Ψ1.le_abs_det v
      have hw_adm : isDir = true → w ∈ w1p0Submodule volume Ωi 2 := fun hdir ↦
        W1p.compL_mem_w1p0Submodule_of_leftInvOn Ψ ENNReal.ofNat_ne_top
          hcov_Ψ1.differentiableOn hcov_Ψ1.injOn hcov_Ψ1.mapsTo hcov_Ψ1.norm_fderiv_le
          hcov_Ψ1.pos hcov_Ψ1.le_abs_det hΦ_cd.continuous.continuousOn hmaps_Φ
          (fun x _ ↦ flattenFwd_flattenInv hn e g x) (hv hdir)
      have hw_comp : W1p.compL Φ ENNReal.ofNat_ne_top hcov_Φ1.differentiableOn hcov_Φ1.injOn
          hcov_Φ1.mapsTo hcov_Φ1.norm_fderiv_le hcov_Φ1.pos hcov_Φ1.le_abs_det w = v :=
        W1p.compL_compL_of_leftInvOn Φ ENNReal.ofNat_ne_top _ _ _ _ _ _
          hcov_Ψ1.differentiableOn hcov_Ψ1.injOn hcov_Ψ1.mapsTo hcov_Ψ1.norm_fderiv_le
          hcov_Ψ1.pos hcov_Ψ1.le_abs_det (fun y _ ↦ flattenInv_flattenFwd hn e g y) v
      have hpb_drift : pullbackDrift Φ
          (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = 0 := by
        funext y; simp [pullbackDrift_apply]
      have hpb_dens : pullbackDensity Φ (0 : EuclideanSpace ℝ (Fin n) → ℝ) = 0 := by
        funext y; simp [pullbackDensity_apply]
      have hE := energyFormH1_compL (mu := volume) hcov_Φ1.differentiableOn hcov_Φ1.injOn
        hcov_Φ1.mapsTo hcov_Φ1.norm_fderiv_le hcov_Φ1.pos hcov_Φ1.le_abs_det himg_Φ
        (fun _ ↦ 1) 0 0 uI w
      rw [hpb_drift, hpb_dens, hw_comp] at hE
      change energyFormH1 (pullbackPrincipal Φ (fun _ ↦ 1)) 0 0 uH v = _ at hE
      rw [hE, energyFormH1_one_eq_integral_inner_gradient, hsol_Ωi.2 w hw_adm]
      have hf_cov : ∫ x in (Ωi : Set _), Wkp.value k f_i x * W1p.value w x =
          ∫ y in (H : Set _), Wkp.value k fH y * W1p.value v y := by
        have h := setIntegral_pullbackDensity_mul_value_compL (mu := volume) (p := 2)
          ENNReal.ofNat_ne_top hcov_Φ1.differentiableOn hcov_Φ1.injOn hcov_Φ1.mapsTo
          hcov_Φ1.norm_fderiv_le hcov_Φ1.pos hcov_Φ1.le_abs_det himg_Φ (Wkp.value k f_i) w
        rw [hw_comp] at h
        rw [← h]
        refine integral_congr_ae ?_
        filter_upwards [Wkp.value_compL_ae hcov_Φk f_i] with y hy
        rw [hy, pullbackDensity_apply, abs_det_fderiv_flattenFwd_eq_one hn e hg hg_cs y, one_mul]
      have hgw_ae : (fun y ↦ W1p.gradient w (Φ y)) =ᵐ[volume.restrict (H : Set _)]
          fun y ↦ (fderiv ℝ Ψ (Φ y)).adjoint (W1p.gradient v y) := by
        have hgv := W1p.gradient_compL_ae Φ ENNReal.ofNat_ne_top hcov_Φ1.differentiableOn
          hcov_Φ1.injOn hcov_Φ1.mapsTo hcov_Φ1.norm_fderiv_le hcov_Φ1.pos hcov_Φ1.le_abs_det w
        rw [hw_comp] at hgv
        filter_upwards [hgv] with y hgy
        rw [hgy]
        exact (congrArg (fun T : _ →L[ℝ] _ ↦ T (W1p.gradient w (Φ y))) (hcomp_adj y)).symm
      have hF_cov : (∑ j : Fin n, ∫ x in (Ωi : Set _),
            W1p.value (Wkp.firstOrder k (F_i j)) x * ⟪W1p.gradient w x, b j⟫_ℝ) =
          ∑ m : Fin n, ∫ y in (H : Set _),
            W1p.value (Wkp.firstOrder k (GH m)) y * ⟪W1p.gradient v y, b m⟫_ℝ := by
        have hint_L : ∀ j : Fin n, Integrable (fun y ↦ Wkp.value (k + 1) (F_i j) (Φ y) *
            ⟪W1p.gradient w (Φ y), b j⟫_ℝ) (volume.restrict (H : Set _)) := fun j ↦ by
          have h1 : MemLp (fun y ↦ Wkp.value (k + 1) (F_i j) (Φ y)) 2
              (volume.restrict (H : Set _)) :=
            (Lp.memLp (Wkp.value (k + 1) (F_comp j))).ae_eq
              (Wkp.value_compL_ae hcov_Φk1 (F_i j))
          have h2 : MemLp (fun y ↦ ⟪W1p.gradient w (Φ y), b j⟫_ℝ) 2
              (volume.restrict (H : Set _)) := by
            have h2' : MemLp (fun y ↦ ∑ m : Fin n, c_mat m j y * ⟪W1p.gradient v y, b m⟫_ℝ) 2
                (volume.restrict (H : Set _)) :=
              memLp_finsetSum Finset.univ fun m _ ↦
                (memLp_top_of_mem_smoothBoundedDerivatives (hc_bd m j) _).mul
                  ((Lp.memLp (W1p.gradient v)).inner_const (b m))
            refine h2'.ae_eq ?_
            filter_upwards [hgw_ae] with y hy
            rw [hy, ContinuousLinearMap.adjoint_inner_left]
            have hexp := b.sum_inner_mul_inner (W1p.gradient v y) (fderiv ℝ Ψ (Φ y) (b j))
            rw [← hexp]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            exact mul_comm _ _
          exact h1.integrable_mul h2
        have hint_R : ∀ m : Fin n, Integrable (fun y ↦ Wkp.value (k + 1) (GH m) y *
            ⟪W1p.gradient v y, b m⟫_ℝ) (volume.restrict (H : Set _)) := fun m ↦
          (Lp.memLp (Wkp.value (k + 1) (GH m))).integrable_mul
            ((Lp.memLp (W1p.gradient v)).inner_const (b m))
        have hL_rew : (∑ j : Fin n, ∫ x in (Ωi : Set _),
              W1p.value (Wkp.firstOrder k (F_i j)) x * ⟪W1p.gradient w x, b j⟫_ℝ) =
            ∫ y in (H : Set _), ∑ j : Fin n, Wkp.value (k + 1) (F_i j) (Φ y) *
              ⟪W1p.gradient w (Φ y), b j⟫_ℝ := by
          rw [integral_finsetSum Finset.univ fun j _ ↦ hint_L j]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h := integral_image_eq_integral_abs_det_fderiv_smul volume H.isOpen.measurableSet
            (fun y _ ↦ (hΦ_cd.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt)
            hcov_Φ1.injOn fun x ↦ W1p.value (Wkp.firstOrder k (F_i j)) x *
              ⟪W1p.gradient w x, b j⟫_ℝ
          rw [himg_Φ] at h
          rw [h]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          simp only [Wkp.value_firstOrder,
            abs_det_fderiv_flattenFwd_eq_one hn e hg hg_cs y, one_smul]
          rfl
        rw [hL_rew]
        simp only [Wkp.value_firstOrder]
        rw [← integral_finsetSum Finset.univ fun m _ ↦ hint_R m]
        refine integral_congr_ae ?_
        filter_upwards [hgw_ae, ae_all_iff.mpr hGH_ae] with y hgw hGH
        have hpt : ∀ j : Fin n, ⟪W1p.gradient w (Φ y), b j⟫_ℝ =
            ∑ m : Fin n, c_mat m j y * ⟪W1p.gradient v y, b m⟫_ℝ := fun j ↦ by
          rw [hgw, ContinuousLinearMap.adjoint_inner_left]
          have hexp := b.sum_inner_mul_inner (W1p.gradient v y) (fderiv ℝ Ψ (Φ y) (b j))
          rw [← hexp]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          exact mul_comm _ _
        calc ∑ j : Fin n, Wkp.value (k + 1) (F_i j) (Φ y) * ⟪W1p.gradient w (Φ y), b j⟫_ℝ
            = ∑ j : Fin n, ∑ m : Fin n,
                c_mat m j y * Wkp.value (k + 1) (F_i j) (Φ y) * ⟪W1p.gradient v y, b m⟫_ℝ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hpt j, Finset.mul_sum]
              exact Finset.sum_congr rfl fun m _ ↦ by ring
          _ = ∑ m : Fin n, ∑ j : Fin n,
                c_mat m j y * Wkp.value (k + 1) (F_i j) (Φ y) * ⟪W1p.gradient v y, b m⟫_ℝ :=
              Finset.sum_comm
          _ = ∑ m : Fin n, Wkp.value (k + 1) (GH m) y * ⟪W1p.gradient v y, b m⟫_ℝ := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [hGH m, Finset.sum_mul]
      rw [hf_cov, hF_cov]
  obtain ⟨lam, Lam, ha⟩ := isSmoothEllipticCoeff_pullbackPrincipal_flattenFwd hn e hg hg_cs
  obtain ⟨UH, hUH⟩ := exists_wkp_of_isHalfSpaceDivSol hn isDir ha k fH GH uH hsol_H
  let U_Ωi : Wkp volume Ωi 2 (k + 2) := Wkp.compL hcov_Ψ UH
  refine ⟨U_Ωi, ?_⟩
  have hUH_val : Wkp.value (k + 2) UH = W1p.value uH := by
    rw [← Wkp.value_firstOrder (k + 1) UH, hUH]
  have huH_val := W1p.value_compL_ae Φ ENNReal.ofNat_ne_top hcov_Φ1.differentiableOn
    hcov_Φ1.injOn hcov_Φ1.mapsTo hcov_Φ1.norm_fderiv_le hcov_Φ1.pos hcov_Φ1.le_abs_det uI
  filter_upwards [Wkp.value_compL_ae hcov_Ψ UH,
    hcov_Ψ.ae_comp (show Wkp.value (k + 2) UH =ᵐ[volume.restrict (H : Set _)]
      fun y ↦ W1p.value uI (Φ y) by rw [hUH_val]; exact huH_val)] with x h1 h2
  rw [h1, h2]
  dsimp only [Φ, Ψ]
  rw [flattenFwd_flattenInv]

/-- Boundary chart regularity step: a weak solution on `Ω` supported in a compact subset `K` of a
smooth boundary graph chart cylinder lifts to `W^{k+2,2}(Ω)` via `flattenFwd`/`flattenInv` and
`exists_wkp_of_isHalfSpaceDivSol`. -/
private theorem exists_wkp_of_isDomainDivSol_chart {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (A : SmoothBoundaryAtlas hn Ω)
    (i : Fin A.numCharts) (isDir : Bool) (k : ℕ) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_cpt : IsCompact K)
    (hK_sub : K ⊆ (A.coord i).symm '' normalCylinder (A.a i) (A.b i))
    (f : Wkp volume Ω 2 k) (F : Fin n → Wkp volume Ω 2 (k + 1)) (u : W1p volume Ω 2)
    (hvan : ∀ᵐ x ∂volume.restrict (Ω : Set _), x ∉ K →
      W1p.value u x = 0 ∧ W1p.gradient u x = 0 ∧
      Wkp.value k f x = 0 ∧ ∀ j, Wkp.value (k + 1) (F j) x = 0)
    (hsol : IsDomainDivSol Ω isDir (Wkp.value k f) (fun j ↦ Wkp.firstOrder k (F j)) u) :
    ∃ U : Wkp volume Ω 2 (k + 2), Wkp.firstOrder (k + 1) U = u := by
  let H := halfSpaceN hn
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let Ψ := flattenInv hn (A.coord i) (A.graph i)
  have hΨ_cd := contDiff_flattenInv hn (A.coord i) (A.graph_contDiff i) (A.graph_compactSupport i)
  let Ui : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(A.coord i).symm '' normalCylinder (A.a i) (A.b i),
      (A.coord i).symm.toHomeomorph.isOpenMap _ (isOpen_normalCylinder (A.a i) (A.b i))⟩
  let Ωi : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨Ψ ⁻¹' (H : Set _), H.isOpen.preimage hΨ_cd.continuous⟩
  have hΩ_inter_Ui : (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ (Ui : Set (EuclideanSpace ℝ (Fin n))) =
      (Ωi : Set (EuclideanSpace ℝ (Fin n))) ∩ (Ui : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x
    constructor
    · rintro ⟨hxΩ, ⟨z, hz, rfl⟩⟩
      refine ⟨?_, ⟨z, hz, rfl⟩⟩
      change Ψ ((A.coord i).symm z) ∈ H
      dsimp only [H, Ψ]
      rw [mem_halfSpaceN_iff, coord0_apply, flattenInv_coord_zero, (A.coord i).apply_symm_apply]
      have hlt := (A.mem_domain_iff i z hz).mp hxΩ
      linarith
    · rintro ⟨hxΩi, ⟨z, hz, rfl⟩⟩
      refine ⟨?_, ⟨z, hz, rfl⟩⟩
      rw [A.mem_domain_iff i z hz]
      have hpos : 0 < coord0 hn (Ψ ((A.coord i).symm z)) := (mem_halfSpaceN_iff hn).mp hxΩi
      dsimp only [Ψ] at hpos
      rw [coord0_apply, flattenInv_coord_zero, (A.coord i).apply_symm_apply] at hpos
      linarith
  have hinter_K : (Ω : Set _) ∩ K = (Ωi : Set _) ∩ K := by
    ext x
    constructor
    · rintro ⟨hxΩ, hxK⟩
      have hmem : x ∈ (Ω : Set _) ∩ (Ui : Set _) := ⟨hxΩ, hK_sub hxK⟩
      rw [hΩ_inter_Ui] at hmem
      exact ⟨hmem.1, hxK⟩
    · rintro ⟨hxΩi, hxK⟩
      have hmem : x ∈ (Ωi : Set _) ∩ (Ui : Set _) := ⟨hxΩi, hK_sub hxK⟩
      rw [← hΩ_inter_Ui] at hmem
      exact ⟨hmem.1, hxK⟩
  have hΩi_K : (Ωi : Set _) ∩ K ⊆ Ω := fun _ hx ↦ (hinter_K ▸ hx : _ ∈ (Ω : Set _) ∩ K).1
  have hΩ_K : (Ω : Set _) ∩ K ⊆ Ωi := fun _ hx ↦ (hinter_K.symm ▸ hx : _ ∈ (Ωi : Set _) ∩ K).1
  -- Transfer `u, f, F` from `Ω` to `Ωi`.
  let u1 : Wkp volume Ω 2 1 := u
  obtain ⟨u_i, hu_i_r, hu_i_0, hu_i_val⟩ :=
    exists_wkp_transfer_of_vanish_off_closed hK_cpt.isClosed hΩi_K 1 u1
      (hvan.mono fun x hx hxK ↦ by rw [Wkp.value_one u1]; exact (hx hxK).1)
  obtain ⟨f_i, hf_i_r, hf_i_0, hf_i_val⟩ :=
    exists_wkp_transfer_of_vanish_off_closed hK_cpt.isClosed hΩi_K k f
      (hvan.mono fun x hx hxK ↦ (hx hxK).2.2.1)
  choose F_i hF_i_r hF_i_0 hF_i_val using fun j ↦
    exists_wkp_transfer_of_vanish_off_closed hK_cpt.isClosed hΩi_K (k + 1) (F j)
      (hvan.mono fun x hx hxK ↦ (hx hxK).2.2.2 j)
  let uI : W1p volume Ωi 2 := (u_i : W1p volume Ωi 2)
  have huI_van : ∀ᵐ x ∂volume.restrict (Ωi : Set _),
      x ∉ K → W1p.value uI x = 0 ∧ W1p.gradient uI x = 0 := by
    let Wc : Opens (EuclideanSpace ℝ (Fin n)) := Ωi ⊓ ⟨Kᶜ, hK_cpt.isClosed.isOpen_compl⟩
    have hKc : Wc ≤ Ωi := inf_le_left
    have h0 : W1p.restrictL hKc uI = 0 := by
      refine W1p.ext_value (Lp.ext ?_)
      have hv0 : W1p.value (0 : W1p volume Wc 2) = 0 := map_zero _
      rw [hv0]
      have h1 := Wkp.value_restrictL_ae hKc 1 u_i
      rw [hu_i_0] at h1
      have hw0 : Wkp.value 1 (0 : Wkp volume Wc 2 1) = 0 := by rw [← Wkp.valueL_apply, map_zero]
      rw [hw0] at h1
      filter_upwards [W1p.value_restrictL_ae hKc uI, h1] with x hx1 hx2
      rw [hx1, show W1p.value uI x = Wkp.value 1 u_i x by rw [Wkp.value_one], ← hx2]
    have hgrad0 : W1p.gradient uI =ᵐ[volume.restrict (Wc : Set _)] 0 := by
      have hg := W1p.gradient_restrictL_ae hKc uI
      rw [h0] at hg
      have hg0 : W1p.gradient (0 : W1p volume Wc 2) = 0 := map_zero _
      rw [hg0] at hg
      exact hg.symm.trans (Lp.coeFn_zero _ 2 _)
    have hval0 : W1p.value uI =ᵐ[volume.restrict (Wc : Set _)] 0 := by
      have hv := W1p.value_restrictL_ae hKc uI
      rw [h0] at hv
      have hv0 : W1p.value (0 : W1p volume Wc 2) = 0 := map_zero _
      rw [hv0] at hv
      exact hv.symm.trans (Lp.coeFn_zero _ 2 _)
    rw [ae_restrict_iff' Ωi.isOpen.measurableSet]
    filter_upwards [(ae_restrict_iff' Wc.isOpen.measurableSet).mp hval0,
      (ae_restrict_iff' Wc.isOpen.measurableSet).mp hgrad0] with x hv hg hxΩi hxK
    exact ⟨hv ⟨hxΩi, hxK⟩, hg ⟨hxΩi, hxK⟩⟩
  -- Prove `uI` satisfies `IsDomainDivSol Ωi isDir ...`.
  obtain ⟨θ, Mθ, hθ_cd, -, hθ_one, -, hθ_ts, hMθ0, hθM, hgθM⟩ :=
    hK_cpt.exists_contDiff_cutoff_with_bounds Ui.isOpen hK_sub
  have hθ_grad0 : ∀ x ∈ K, ∇ θ x = 0 := fun x hx ↦ by
    have hnb := mem_interior_iff_mem_nhds.mp (hθ_one hx)
    have hev : θ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := Filter.mem_of_superset hnb fun y hy ↦ hy
    rw [gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
  have hΩ_θ : (Ω : Set _) ∩ tsupport θ ⊆ Ωi := fun x hx ↦
    (hΩ_inter_Ui ▸ ⟨hx.1, hθ_ts hx.2⟩ : x ∈ (Ωi : Set _) ∩ (Ui : Set _)).1
  have hΩi_θ : (Ωi : Set _) ∩ tsupport θ ⊆ Ω := fun x hx ↦
    (hΩ_inter_Ui.symm ▸ ⟨hx.1, hθ_ts hx.2⟩ : x ∈ (Ω : Set _) ∩ (Ui : Set _)).1
  have hsol_Ωi : IsDomainDivSol Ωi isDir (Wkp.value k f_i)
      (fun j ↦ Wkp.firstOrder k (F_i j)) uI := by
    refine ⟨fun hdir ↦ ?_, fun w hw ↦ ?_⟩
    · refine W1p.mem_w1p0Submodule_of_inter_eq_of_isCompact (U := Ui) hΩ_inter_Ui hK_cpt hK_sub
        (hsol.1 hdir) (hvan.mono fun x hx hxK ↦ (hx hxK).1) ?_
      filter_upwards [hu_i_val] with x hx
      rw [show W1p.value uI x = Wkp.value 1 u_i x by rw [Wkp.value_one], hx]
      by_cases hxΩ : x ∈ (Ω : Set _)
      · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ, Wkp.value_one u1]
      · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ]
    · let wΩ : W1p volume Ω 2 := W1p.localizeL (inf_le_right : Ωi ⊓ Ω ≤ Ω) θ hθ_cd hMθ0
        (fun x _ ↦ hθM x) (fun x _ ↦ hgθM x) (fun _ hx ↦ ⟨hΩ_θ hx, hx.1⟩)
        (W1p.restrictL (inf_le_left : Ωi ⊓ Ω ≤ Ωi) w)
      have hwΩ_adm : isDir = true → wΩ ∈ w1p0Submodule volume Ω 2 := fun hdir ↦
        W1p.localizeL_restrictL_mem_w1p0Submodule (V := Ω) hθ_cd hMθ0
          (fun x _ ↦ hθM x) (fun x _ ↦ hgθM x) hΩ_θ hΩi_θ (hw hdir)
      have hweak := hsol.2 wΩ hwΩ_adm
      have hgrad_u_eq : W1p.gradient u =ᵐ[volume.restrict ((Ω ⊓ Ωi : Opens _) : Set _)]
          W1p.gradient uI := by
        have h1 : W1p.restrictL (inf_le_right : Ω ⊓ Ωi ≤ Ωi) uI =
            W1p.restrictL (inf_le_left : Ω ⊓ Ωi ≤ Ω) u := by
          refine W1p.ext_value (Lp.ext ?_)
          have hr1 := Wkp.value_restrictL_ae (inf_le_right : Ω ⊓ Ωi ≤ Ωi) 1 u_i
          rw [hu_i_r] at hr1
          filter_upwards [W1p.value_restrictL_ae (inf_le_right : Ω ⊓ Ωi ≤ Ωi) uI,
            W1p.value_restrictL_ae (inf_le_left : Ω ⊓ Ωi ≤ Ω) u, hr1,
            Wkp.value_restrictL_ae (inf_le_left : Ω ⊓ Ωi ≤ Ω) 1 u1]
            with x hx1 hx2 hx3 hx4
          rw [hx1, hx2, show W1p.value uI x = Wkp.value 1 u_i x by rw [Wkp.value_one], ← hx3, hx4,
            Wkp.value_one u1]
        filter_upwards [W1p.gradient_restrictL_ae (inf_le_left : Ω ⊓ Ωi ≤ Ω) u,
          W1p.gradient_restrictL_ae (inf_le_right : Ω ⊓ Ωi ≤ Ωi) uI] with x h1x h2x
        rw [← h1x, ← h1, h2x]
      have hwΩ_eq_K : ∀ᵐ x ∂volume.restrict ((Ω ⊓ Ωi : Opens _) : Set _), x ∈ K →
          W1p.value wΩ x = W1p.value w x ∧ W1p.gradient wΩ x = W1p.gradient w x := by
        have hswap : ((Ω ⊓ Ωi : Opens (EuclideanSpace ℝ (Fin n))) :
              Set (EuclideanSpace ℝ (Fin n))) =
            ((Ωi ⊓ Ω : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) :=
          Set.inter_comm _ _
        have hval_r : W1p.value (W1p.restrictL (inf_le_left : Ωi ⊓ Ω ≤ Ωi) w) =ᵐ[volume.restrict
            ((Ω ⊓ Ωi : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))]
            W1p.value w := by
          rw [hswap]
          exact W1p.value_restrictL_ae (inf_le_left : Ωi ⊓ Ω ≤ Ωi) w
        have hgrad_r : W1p.gradient (W1p.restrictL (inf_le_left : Ωi ⊓ Ω ≤ Ωi) w) =ᵐ[
            volume.restrict
              ((Ω ⊓ Ωi : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))]
            W1p.gradient w := by
          rw [hswap]
          exact W1p.gradient_restrictL_ae (inf_le_left : Ωi ⊓ Ω ≤ Ωi) w
        filter_upwards [
          ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr inf_le_left)
            (W1p.value_localizeL_ae (inf_le_right : Ωi ⊓ Ω ≤ Ω) hθ_cd hMθ0 (fun x _ ↦ hθM x)
              (fun x _ ↦ hgθM x) (fun _ hx ↦ ⟨hΩ_θ hx, hx.1⟩) (W1p.restrictL inf_le_left w)),
          ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr inf_le_left)
            (W1p.gradient_localizeL_ae (inf_le_right : Ωi ⊓ Ω ≤ Ω) hθ_cd hMθ0 (fun x _ ↦ hθM x)
              (fun x _ ↦ hgθM x) (fun _ hx ↦ ⟨hΩ_θ hx, hx.1⟩) (W1p.restrictL inf_le_left w)),
          hval_r, hgrad_r,
          ae_restrict_mem (Ω ⊓ Ωi).isOpen.measurableSet] with x h1 h2 h3 h4 hx hxK
        have hx' : x ∈ ((Ωi ⊓ Ω : Opens _) : Set _) := ⟨hx.2, hx.1⟩
        have hθ1 : θ x = 1 := interior_subset (hθ_one hxK)
        rw [h1, h2, indicator_of_mem hx', indicator_of_mem hx', h3, h4, hθ1, hθ_grad0 x hxK]
        simp
      have hL_eq : ∫ x in (Ωi : Set _), ⟪W1p.gradient uI x, W1p.gradient w x⟫_ℝ =
          ∫ x in (Ω : Set _), ⟪W1p.gradient u x, W1p.gradient wΩ x⟫_ℝ := by
        symm
        refine setIntegral_eq_of_ae_eq_inter_of_vanish_off_closed hK_cpt.isClosed hinter_K
          (hvan.mono fun x hx hxK ↦ by rw [(hx hxK).2.1, inner_zero_left])
          (huI_van.mono fun x hx hxK ↦ by rw [(hx hxK).2, inner_zero_left]) ?_
        filter_upwards [
          ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr inf_le_left) hvan,
          hgrad_u_eq, hwΩ_eq_K] with x hv hgu hwK
        by_cases hxK : x ∈ K
        · rw [hgu, (hwK hxK).2]
        · rw [← hgu, (hv hxK).2.1, inner_zero_left, inner_zero_left]
      have hf_eq : ∫ x in (Ωi : Set _), Wkp.value k f_i x * W1p.value w x =
          ∫ x in (Ω : Set _), Wkp.value k f x * W1p.value wΩ x := by
        symm
        refine setIntegral_eq_of_ae_eq_inter_of_vanish_off_closed hK_cpt.isClosed hinter_K
          (hvan.mono fun x hx hxK ↦ by rw [(hx hxK).2.2.1, zero_mul])
          (by
            filter_upwards [hf_i_val, ae_restrict_of_ae
              ((ae_restrict_iff' Ω.isOpen.measurableSet).mp hvan)] with x h1 h2 hxK
            rw [h1]
            by_cases hxΩ : x ∈ (Ω : Set _)
            · rw [indicator_of_mem hxΩ, (h2 hxΩ hxK).2.2.1, zero_mul]
            · rw [indicator_of_notMem hxΩ, zero_mul]) ?_
        filter_upwards [
          ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr inf_le_left) hvan,
          ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr inf_le_right) hf_i_val,
          ae_restrict_mem (Ω ⊓ Ωi).isOpen.measurableSet, hwΩ_eq_K] with x hv hfi hx hwK
        rw [hfi, indicator_of_mem hx.1]
        by_cases hxK : x ∈ K
        · rw [(hwK hxK).1]
        · rw [(hv hxK).2.2.1, zero_mul, zero_mul]
      have hF_eq : ∀ j : Fin n,
          ∫ x in (Ωi : Set _), W1p.value (Wkp.firstOrder k (F_i j)) x *
            ⟪W1p.gradient w x, b j⟫_ℝ =
          ∫ x in (Ω : Set _), W1p.value (Wkp.firstOrder k (F j)) x *
            ⟪W1p.gradient wΩ x, b j⟫_ℝ := fun j ↦ by
        symm
        simp only [Wkp.value_firstOrder]
        refine setIntegral_eq_of_ae_eq_inter_of_vanish_off_closed hK_cpt.isClosed hinter_K
          (hvan.mono fun x hx hxK ↦ by rw [(hx hxK).2.2.2 j, zero_mul])
          (by
            filter_upwards [hF_i_val j, ae_restrict_of_ae
              ((ae_restrict_iff' Ω.isOpen.measurableSet).mp hvan)] with x h1 h2 hxK
            rw [h1]
            by_cases hxΩ : x ∈ (Ω : Set _)
            · rw [indicator_of_mem hxΩ, (h2 hxΩ hxK).2.2.2 j, zero_mul]
            · rw [indicator_of_notMem hxΩ, zero_mul]) ?_
        filter_upwards [
          ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr inf_le_left) hvan,
          ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr inf_le_right)
            (hF_i_val j),
          ae_restrict_mem (Ω ⊓ Ωi).isOpen.measurableSet, hwΩ_eq_K] with x hv hFI hx hwK
        rw [hFI, indicator_of_mem hx.1]
        by_cases hxK : x ∈ K
        · rw [(hwK hxK).2]
        · rw [(hv hxK).2.2.2 j, zero_mul, zero_mul]
      rw [hL_eq, hf_eq]
      convert hweak using 2
      exact Finset.sum_congr rfl fun j _ ↦ hF_eq j
  obtain ⟨U_Ωi, hU_Ωi_val⟩ := exists_wkp_of_isDomainDivSol_flattened hn (A.coord i)
    (A.graph_contDiff i) (A.graph_compactSupport i) isDir k rfl f_i F_i uI hsol_Ωi
  obtain ⟨U, -, -, hU_val⟩ := exists_wkp_transfer_of_vanish_off_closed hK_cpt.isClosed hΩ_K
    (k + 2) U_Ωi (by
      filter_upwards [hU_Ωi_val, huI_van] with x h1 h2 hxK
      rw [h1, (h2 hxK).1])
  refine ⟨U, W1p.ext_value (Lp.ext ?_)⟩
  filter_upwards [hU_val, hvan,
    ae_restrict_of_ae ((ae_restrict_iff' Ωi.isOpen.measurableSet).mp hU_Ωi_val),
    ae_restrict_of_ae ((ae_restrict_iff' Ωi.isOpen.measurableSet).mp hu_i_val),
    ae_restrict_mem Ω.isOpen.measurableSet] with x h1 hv h2 h3 hxΩ
  rw [Wkp.value_firstOrder, h1]
  by_cases hxK : x ∈ K
  · have hxΩi : x ∈ (Ωi : Set _) := hΩ_K ⟨hxΩ, hxK⟩
    rw [indicator_of_mem hxΩi, h2 hxΩi,
      show W1p.value uI x = Wkp.value 1 u_i x by rw [Wkp.value_one], h3 hxΩi,
      indicator_of_mem hxΩ, Wkp.value_one u1]
  · by_cases hxΩi : x ∈ (Ωi : Set _)
    · rw [indicator_of_mem hxΩi, h2 hxΩi,
        show W1p.value uI x = Wkp.value 1 u_i x by rw [Wkp.value_one], h3 hxΩi,
        indicator_of_mem hxΩ, Wkp.value_one u1]
    · rw [indicator_of_notMem hxΩi, (hv hxK).1]

/-- **All-order elliptic regularity on smooth bounded domains**: for every `k : ℕ` and either
homogeneous Dirichlet (`isDir = true`) or homogeneous Neumann (`isDir = false`) boundary
conditions, any `H¹(Ω)` weak solution of `-Δu = f - div F` with `f ∈ W^{k,2}(Ω)` and
`F j ∈ W^{k+1,2}(Ω)` lifts to `W^{k+2,2}(Ω)`. -/
theorem exists_wkp_of_isDomainDivSol {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (isDir : Bool) :
    ∀ (k : ℕ) (f : Wkp volume Ω 2 k) (F : Fin n → Wkp volume Ω 2 (k + 1))
      (u : W1p volume Ω 2),
      IsDomainDivSol Ω isDir (Wkp.value k f) (fun j ↦ Wkp.firstOrder k (F j)) u →
      ∃ U : Wkp volume Ω 2 (k + 2), Wkp.firstOrder (k + 1) U = u := by
  obtain ⟨A⟩ := exists_smoothBoundaryAtlas hn hΩ
  intro k
  induction k with
  | zero =>
    intro f F u hsol
    let u1 : Wkp volume Ω 2 1 := u
    have hU0 : Wkp.firstOrder 0 u1 = u := Wkp.firstOrder_zero u1
    have hsol' : IsDomainDivSol Ω isDir (Wkp.value 0 f) (fun j ↦ Wkp.firstOrder 0 (F j))
        (Wkp.firstOrder 0 u1) := by rwa [hU0]
    obtain ⟨u₀, f₀, G₀, hu₀_val, hvan₀, hsol₀⟩ := exists_cutoff_isDomainDivSol isDir 0
      u1 f F hsol' A.ζ₀_contDiff A.ζ₀_compactSupport
    obtain ⟨U₀, hU₀⟩ := exists_wkp_of_isDomainDivSol_interior hn hΩ.isBounded isDir 0
      A.ζ₀_compactSupport A.ζ₀_tsupport f₀ G₀ u₀ hvan₀ hsol₀
    choose u_i f_i G_i hu_i_val hvan_i hsol_i using fun i : Fin A.numCharts ↦
      exists_cutoff_isDomainDivSol isDir 0 u1 f F hsol'
        (A.ζ_contDiff i) (A.ζ_compactSupport i)
    choose U_i hU_i using fun i : Fin A.numCharts ↦
      exists_wkp_of_isDomainDivSol_chart hn A i isDir 0 (A.ζ_compactSupport i)
        (A.ζ_tsupport i) (f_i i) (G_i i) (u_i i) (hvan_i i) (hsol_i i)
    refine ⟨U₀ + ∑ i : Fin A.numCharts, U_i i, W1p.ext_value (Lp.ext ?_)⟩
    rw [Wkp.value_firstOrder]
    have hval : Wkp.value 2 (U₀ + ∑ i : Fin A.numCharts, U_i i) =
        Wkp.value 2 U₀ + ∑ i : Fin A.numCharts, Wkp.value 2 (U_i i) := by
      simp only [← Wkp.valueL_apply, map_add, map_sum]
    rw [hval]
    filter_upwards [Lp.coeFn_add (Wkp.value 2 U₀) (∑ i, Wkp.value 2 (U_i i)),
      Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ Wkp.value 2 (U_i i),
      hu₀_val, ae_all_iff.mpr hu_i_val, ae_restrict_mem Ω.isOpen.measurableSet]
      with x h1 h2 h0 hi hxΩ
    have hv0 : Wkp.value 2 U₀ x = W1p.value u₀ x := by
      rw [← Wkp.value_firstOrder 1 U₀, hU₀]
    have hvi : ∀ i, Wkp.value 2 (U_i i) x = W1p.value (u_i i) x := fun i ↦ by
      rw [← Wkp.value_firstOrder 1 (U_i i), hU_i i]
    rw [h1, Pi.add_apply, h2, hv0, h0]
    simp_rw [hvi, hi, Wkp.value_one u1]
    rw [← Finset.sum_mul, ← add_mul, A.sum_eq_one x (subset_closure hxΩ), one_mul]
  | succ k ih =>
    intro f F u hsol
    have hsol_low : IsDomainDivSol Ω isDir (Wkp.value k (Wkp.lowerOrder k f))
        (fun j ↦ Wkp.firstOrder k (Wkp.lowerOrder (k + 1) (F j))) u := by
      simpa only [← Wkp.value_succ, ← Wkp.firstOrder_succ] using hsol
    obtain ⟨Uprev, hUprev⟩ := ih (Wkp.lowerOrder k f) (fun j ↦ Wkp.lowerOrder (k + 1) (F j))
      u hsol_low
    have hsol' : IsDomainDivSol Ω isDir (Wkp.value (k + 1) f)
        (fun j ↦ Wkp.firstOrder (k + 1) (F j)) (Wkp.firstOrder (k + 1) Uprev) := by
      rwa [hUprev]
    obtain ⟨u₀, f₀, G₀, hu₀_val, hvan₀, hsol₀⟩ := exists_cutoff_isDomainDivSol isDir (k + 1)
      Uprev f F hsol' A.ζ₀_contDiff A.ζ₀_compactSupport
    obtain ⟨U₀, hU₀⟩ := exists_wkp_of_isDomainDivSol_interior hn hΩ.isBounded isDir (k + 1)
      A.ζ₀_compactSupport A.ζ₀_tsupport f₀ G₀ u₀ hvan₀ hsol₀
    choose u_i f_i G_i hu_i_val hvan_i hsol_i using fun i : Fin A.numCharts ↦
      exists_cutoff_isDomainDivSol isDir (k + 1) Uprev f F hsol'
        (A.ζ_contDiff i) (A.ζ_compactSupport i)
    choose U_i hU_i using fun i : Fin A.numCharts ↦
      exists_wkp_of_isDomainDivSol_chart hn A i isDir (k + 1) (A.ζ_compactSupport i)
        (A.ζ_tsupport i) (f_i i) (G_i i) (u_i i) (hvan_i i) (hsol_i i)
    refine ⟨U₀ + ∑ i : Fin A.numCharts, U_i i, W1p.ext_value (Lp.ext ?_)⟩
    rw [Wkp.value_firstOrder]
    have hval : Wkp.value (k + 3) (U₀ + ∑ i : Fin A.numCharts, U_i i) =
        Wkp.value (k + 3) U₀ + ∑ i : Fin A.numCharts, Wkp.value (k + 3) (U_i i) := by
      simp only [← Wkp.valueL_apply, map_add, map_sum]
    rw [hval]
    filter_upwards [Lp.coeFn_add (Wkp.value (k + 3) U₀) (∑ i, Wkp.value (k + 3) (U_i i)),
      Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ Wkp.value (k + 3) (U_i i),
      hu₀_val, ae_all_iff.mpr hu_i_val, ae_restrict_mem Ω.isOpen.measurableSet]
      with x h1 h2 h0 hi hxΩ
    have hv0 : Wkp.value (k + 3) U₀ x = W1p.value u₀ x := by
      rw [← Wkp.value_firstOrder (k + 2) U₀, hU₀]
    have hvi : ∀ i, Wkp.value (k + 3) (U_i i) x = W1p.value (u_i i) x := fun i ↦ by
      rw [← Wkp.value_firstOrder (k + 2) (U_i i), hU_i i]
    have hUprev_val : Wkp.value (k + 2) Uprev x = W1p.value u x := by
      rw [← Wkp.value_firstOrder (k + 1) Uprev, hUprev]
    rw [h1, Pi.add_apply, h2, hv0, h0]
    simp_rw [hvi, hi, hUprev_val]
    rw [← Finset.sum_mul, ← add_mul, A.sum_eq_one x (subset_closure hxΩ), one_mul]

end TauCeti.PDE
