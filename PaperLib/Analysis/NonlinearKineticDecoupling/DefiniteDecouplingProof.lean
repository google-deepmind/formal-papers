module

public import PaperLib.Analysis.NonlinearKineticDecoupling.DefiniteHessianScale

/-!
# Bourgain–Demeter $\ell^2(L^p)$ Decoupling for Definite-Hessian $C^3$ Hypersurfaces

Lifts the uniform Pramanik–Seeger unit-scale decoupling theorem
(`pramanikSeeger_unitScale_decoupling`) to arbitrary $C^3$ definite-Hessian hypersurfaces
$\varphi : [-1, 1]^m \to \mathbb{R}$ with Gaussian curvature lower bound
$|\det D^2 \varphi(x)| \ge K^{-1}$ and arbitrary cube tilings $\mathcal{T}$ of side length
$\delta^{1/2}$, proving `bourgainDemeter_definite_hypersurface_l2_proof`.

## Main declarations

* `MeasureTheory.card_tiling_subset_cube_le`: volume-packing cardinality bound for a subcollection
  of a cube tiling whose centers lie within $\ell^\infty$-distance $L$ of a fixed point.
* `MeasureTheory.bourgainDemeter_definite_hypersurface_l2_proof`: proved in Lean with standard
  axioms, Bourgain–Demeter
  $\ell^2(L^p)$ decoupling for definite-Hessian $C^3$ hypersurfaces (both positive-definite and
  negative-definite cases) with explicit dimensional curvature exponent $C_{\mathrm{dim}} = 2 m$.
-/

@[expose] public section

namespace MeasureTheory

open FourierTransform
open scoped ENNReal NNReal SchwartzMap RealInnerProductSpace

/-! ### Section 1: Volume Packing, Diagonal Scaling, and Sign Reflection -/

section DefiniteLiftingHelpers

/-- Volume packing upper bound for any subset `S ⊆ 𝓣` of a cube tiling whose centers all lie within
$\ell^\infty$-distance $L$ of a fixed point $c_0$. -/
lemma card_tiling_subset_cube_le {m : ℕ} {r L : ℝ}
    {𝓣 S : Finset (EuclideanSpace ℝ (Fin m))}
    (h𝓣 : IsHypersurfaceCubeTiling m r 𝓣) (hS : S ⊆ 𝓣) (hL : 0 ≤ L)
    (c₀ : EuclideanSpace ℝ (Fin m)) (hclose : ∀ c ∈ S, ∀ i : Fin m, |c i - c₀ i| ≤ L) :
    (S.card : ℝ) ≤ (2 * L / r + 1) ^ m := by
  have hr : 0 < r := h𝓣.1
  have hrm : 0 < r ^ m := pow_pos hr m
  have hsub : (⋃ c ∈ S, interior (hypersurfaceCube c r)) ⊆
      hypersurfaceCube c₀ (2 * L + r) :=
    Set.iUnion₂_subset fun c hc x hx i ↦ by
      rw [interior_hypersurfaceCube_eq] at hx
      have h1 : |x i - c i| < r / 2 := hx i
      have h2 : |c i - c₀ i| ≤ L := hclose c hc i
      have htri := abs_sub_le (x i) (c i) (c₀ i)
      linarith [show (2 * L + r) / 2 = L + r / 2 by ring]
  have hdisj : Set.PairwiseDisjoint (S : Set (EuclideanSpace ℝ (Fin m)))
      (fun c ↦ interior (hypersurfaceCube c r)) :=
    fun c₁ hc₁ c₂ hc₂ hne ↦ h𝓣.2.2.2 c₁ (hS hc₁) c₂ (hS hc₂) hne
  have hvol : (S.card : ℝ≥0∞) * ENNReal.ofReal (r ^ m) ≤
      ENNReal.ofReal ((2 * L + r) ^ m) := by
    calc (S.card : ℝ≥0∞) * ENNReal.ofReal (r ^ m)
        = ∑ c ∈ S, volume (interior (hypersurfaceCube c r)) := by
            simp [volume_interior_hypersurfaceCube _ hr.le]
      _ = volume (⋃ c ∈ S, interior (hypersurfaceCube c r)) :=
            (measure_biUnion_finset hdisj fun _ _ ↦ isOpen_interior.measurableSet).symm
      _ ≤ volume (hypersurfaceCube c₀ (2 * L + r)) := measure_mono hsub
      _ = ENNReal.ofReal ((2 * L + r) ^ m) := volume_hypersurfaceCube c₀ (by linarith)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hvol
  have hreal : (S.card : ℝ) * r ^ m ≤ (2 * L + r) ^ m :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol
  have hdiv : (S.card : ℝ) ≤ ((2 * L + r) / r) ^ m := by
    rw [div_pow, le_div_iff₀ hrm]; exact hreal
  simpa [show (2 * L + r) / r = 2 * L / r + 1 by field_simp [hr.ne']] using hdiv

/-- Invertible diagonal-and-scaling equivalence `(y, η) ↦ (α • T⁻¹ y, α^2 * η)`. -/
private noncomputable def scaleDiagCLE {m : ℕ}
    (T : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 < α) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ζ ↦ WithLp.toLp 2 <| Fin.snoc
        (fun i : Fin m ↦ (α • T.symm (hypersurfaceHorizProj ζ)) i)
        (α ^ 2 * ζ (Fin.last m))
      map_add' := fun ζ₁ ζ₂ ↦ by
        ext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp [mul_add]
        · simp [map_add, smul_add]
      map_smul' := fun c ζ ↦ by
        ext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp; ring
        · simp [map_smul]; ring
      invFun := fun ξ ↦ WithLp.toLp 2 <| Fin.snoc
        (fun i : Fin m ↦ (α⁻¹ • T (hypersurfaceHorizProj ξ)) i)
        ((α ^ 2)⁻¹ * ξ (Fin.last m))
      left_inv := fun ζ ↦ by
        ext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp [inv_mul_cancel_left₀ (pow_ne_zero 2 hα.ne')]
        · have hproj : hypersurfaceHorizProj (WithLp.toLp 2 (Fin.snoc
              (fun j : Fin m ↦ (α • T.symm (hypersurfaceHorizProj ζ)) j)
              (α ^ 2 * ζ (Fin.last m)))) = α • T.symm (hypersurfaceHorizProj ζ) := by
            ext j; simp [hypersurfaceHorizProj_apply]
          dsimp only
          rw [WithLp.ofLp_toLp, Fin.snoc_castSucc, hproj, map_smul, T.apply_symm_apply, smul_smul,
            inv_mul_cancel₀ hα.ne', one_smul, hypersurfaceHorizProj_apply]
      right_inv := fun ξ ↦ by
        ext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp [mul_inv_cancel_left₀ (pow_ne_zero 2 hα.ne')]
        · have hproj : hypersurfaceHorizProj (WithLp.toLp 2 (Fin.snoc
              (fun j : Fin m ↦ (α⁻¹ • T (hypersurfaceHorizProj ξ)) j)
              ((α ^ 2)⁻¹ * ξ (Fin.last m)))) = α⁻¹ • T (hypersurfaceHorizProj ξ) := by
            ext j; simp [hypersurfaceHorizProj_apply]
          dsimp only
          rw [WithLp.ofLp_toLp, Fin.snoc_castSucc, hproj, map_smul, T.symm_apply_apply, smul_smul,
            mul_inv_cancel₀ hα.ne', one_smul, hypersurfaceHorizProj_apply] }

private lemma scaleDiagCLE_horiz {m : ℕ}
    (T : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 < α)
    (ζ : EuclideanSpace ℝ (Fin (m + 1))) :
    hypersurfaceHorizProj (scaleDiagCLE T hα ζ) = α • T.symm (hypersurfaceHorizProj ζ) := by
  ext i; simp [scaleDiagCLE, hypersurfaceHorizProj_apply]

private lemma scaleDiagCLE_last {m : ℕ}
    (T : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 < α)
    (ζ : EuclideanSpace ℝ (Fin (m + 1))) :
    (scaleDiagCLE T hα ζ) (Fin.last m) = α ^ 2 * ζ (Fin.last m) := by
  simp [scaleDiagCLE]

/-- Reflection equivalence `(ξ', ξ_last) ↦ (ξ', -ξ_last)` reducing negative-definite phases to
positive-definite phases. -/
private noncomputable def reflectLastCLE (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ξ ↦ WithLp.toLp 2 <| Fin.snoc (fun i : Fin m ↦ ξ i.castSucc) (-ξ (Fin.last m))
      map_add' := fun ξ₁ ξ₂ ↦ by
        ext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp; ring
        · simp
      map_smul' := fun c ξ ↦ by
        ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp
      invFun := fun ξ ↦ WithLp.toLp 2 <| Fin.snoc (fun i : Fin m ↦ ξ i.castSucc) (-ξ (Fin.last m))
      left_inv := fun ξ ↦ by
        ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp
      right_inv := fun ξ ↦ by
        ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp }

private lemma reflectLastCLE_horiz {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    hypersurfaceHorizProj (reflectLastCLE m ξ) = hypersurfaceHorizProj ξ := by
  ext i; simp [reflectLastCLE, hypersurfaceHorizProj_apply]

private lemma reflectLastCLE_last {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    (reflectLastCLE m ξ) (Fin.last m) = -ξ (Fin.last m) := by
  simp [reflectLastCLE]

/-- Rescaled and diagonalized phase `φ_j(y) = α⁻² φ(x_j + α T⁻¹ y)` on the localized cell domain
`Ω_j` satisfies `HasUnitScaleQuadraticApprox`. -/
private lemma hasUnitScaleQuadraticApprox_rescaled {m : ℕ} (hm : 1 ≤ m)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {M K : ℝ}
    (hC3 : HasBoundedC3NormOnUnitCube m φ M)
    (hK : HasNonzeroGaussianCurvatureOnUnitCube m φ K)
    (hpos : ∀ x ∈ unitFreqCube m, (hypersurfaceHessianMatrix φ x).PosSemidef)
    {x_j : EuclideanSpace ℝ (Fin m)} (hx_j : x_j ∈ unitFreqCube m)
    (T : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (hT_sq : ∀ v, ‖T v‖ ^ 2 = dotProduct v.ofLp ((hypersurfaceHessianMatrix φ x_j).mulVec v.ofLp))
    (hT_bd : ∀ v, Real.sqrt (K⁻¹ * ((max 1 M)⁻¹) ^ (m - 1)) * ‖v‖ ≤ ‖T v‖ ∧
      ‖T v‖ ≤ Real.sqrt (max 1 M) * ‖v‖)
    (hT_inv_bd : ∀ w, (Real.sqrt (max 1 M))⁻¹ * ‖w‖ ≤ ‖T.symm w‖ ∧
      ‖T.symm w‖ ≤ (Real.sqrt (K⁻¹ * ((max 1 M)⁻¹) ^ (m - 1)))⁻¹ * ‖w‖) :
    let M₁ : ℝ := max 1 M
    let lam₀ : ℝ := K⁻¹ * (M₁⁻¹) ^ (m - 1)
    let s₀ : ℝ := lam₀ ^ 2 / (8 * (m : ℝ) * M₁ ^ 2)
    let α : ℝ := 4 * Real.sqrt (m : ℝ) * Real.sqrt M₁ * s₀
    let Ω_j : Set (EuclideanSpace ℝ (Fin m)) :=
      {y | x_j + α • T.symm y ∈ unitFreqCube m ∧
        ∀ i : Fin m, |(x_j + α • T.symm y) i - x_j i| ≤ 4 * s₀}
    let φ_j : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ (α ^ 2)⁻¹ * φ (x_j + α • T.symm y)
    HasUnitScaleQuadraticApprox m Ω_j φ_j := by
  intro M₁ lam₀ s₀ α Ω_j φ_j
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hM₁_ge1 : 1 ≤ M₁ := le_max_left 1 M
  have hM_le_M₁ : M ≤ M₁ := le_max_right 1 M
  have hM₁_pos : 0 < M₁ := by linarith
  have hspec := hessian_posDef_spectral_bounds hC3 hK hpos hx_j
  have hlam₀_pos : 0 < lam₀ := hspec.1
  have hlam₀_le1 : lam₀ ≤ 1 := hspec.2.1
  have hs₀_pos : 0 < s₀ := by dsimp only [s₀]; positivity
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hsqrt_m_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
    have h1 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    calc Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (m : ℝ) := Real.sqrt_sq hm_pos.le
  constructor
  · -- Ω_j ⊆ unitFreqCube m
    intro y hy
    rw [mem_unitFreqCube_iff_abs_le]
    intro i
    have hx_norm : ‖α • T.symm y‖ ≤ 4 * Real.sqrt (m : ℝ) * s₀ := by
      have hcoord : ∀ k : Fin m, |(α • T.symm y) k| ≤ 4 * s₀ := fun k ↦ by
        simpa [add_sub_cancel_left] using hy.2 k
      have := norm_le_sqrt_mul_of_abs_le (v := α • T.symm y) (R := 4 * s₀) (by positivity) hcoord
      linarith
    have hy_norm : ‖y‖ ≤ 1 := by
      have h1 : α * ‖y‖ = ‖T (α • T.symm y)‖ := by
        rw [map_smul, T.apply_symm_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
      have h2 : α * ‖y‖ ≤ α * 1 := by
        calc α * ‖y‖ = ‖T (α • T.symm y)‖ := h1
          _ ≤ Real.sqrt M₁ * ‖α • T.symm y‖ := (hT_bd _).2
          _ ≤ Real.sqrt M₁ * (4 * Real.sqrt (m : ℝ) * s₀) :=
              mul_le_mul_of_nonneg_left hx_norm (Real.sqrt_nonneg _)
          _ = α * 1 := by dsimp only [α]; ring
      exact le_of_mul_le_mul_left h2 hα_pos
    exact (PiLp.norm_apply_le y i).trans hy_norm
  · -- Quadratic approximation at every a ∈ Ω_j
    intro a ha
    let x_a : EuclideanSpace ℝ (Fin m) := x_j + α • T.symm a
    have hx_a_mem : x_a ∈ unitFreqCube m := ha.1
    have hx_a_diff : ‖x_a - x_j‖ ≤ 4 * Real.sqrt (m : ℝ) * s₀ := by
      have := norm_le_sqrt_mul_of_abs_le (v := x_a - x_j) (R := 4 * s₀) (by positivity) ha.2
      linarith
    let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
      α⁻¹ • (fderivWithin ℝ φ (unitFreqCube m) x_a).comp T.symm.toContinuousLinearMap
    let Q : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i l ↦
      dotProduct (T.symm (EuclideanSpace.single i (1 : ℝ))).ofLp
        ((hypersurfaceHessianMatrix φ x_a).mulVec (T.symm (EuclideanSpace.single l (1 : ℝ))).ofLp)
    have hHa_symm : (hypersurfaceHessianMatrix φ x_a).IsSymm :=
      isSymm_hypersurfaceHessianMatrix_of_contDiffOn (hC3.2.1.of_le (by norm_num)) hx_a_mem
    have hQ_symm : Q.IsSymm := by
      ext i l
      simp only [Matrix.transpose_apply, Q, Matrix.of_apply]
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hHa_symm.eq]
    have hQ_quad : ∀ v : EuclideanSpace ℝ (Fin m),
        dotProduct v.ofLp (Q.mulVec v.ofLp) =
          dotProduct (T.symm v).ofLp ((hypersurfaceHessianMatrix φ x_a).mulVec (T.symm v).ofLp) :=
      fun v ↦ by
        have hv_sum : v = ∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ) := by
          ext k
          simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
        have hTv : T.symm v = ∑ i : Fin m, v i • T.symm (EuclideanSpace.single i (1 : ℝ)) := by
          conv_lhs => rw [hv_sum]
          simp only [map_sum, map_smul]
        calc dotProduct v.ofLp (Q.mulVec v.ofLp)
            = ∑ i : Fin m, v.ofLp i * ∑ l : Fin m, Q i l * v.ofLp l := by
                simp only [dotProduct, Matrix.mulVec]
          _ = ∑ i : Fin m, ∑ l : Fin m,
                (v.ofLp i • (T.symm (EuclideanSpace.single i (1 : ℝ))).ofLp) ⬝ᵥ
                  (hypersurfaceHessianMatrix φ x_a).mulVec
                    (v.ofLp l • (T.symm (EuclideanSpace.single l (1 : ℝ))).ofLp) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                simp only [Q, Matrix.of_apply, smul_dotProduct, Matrix.mulVec_smul,
                  dotProduct_smul, smul_eq_mul]
                ring
          _ = dotProduct (T.symm v).ofLp
                ((hypersurfaceHessianMatrix φ x_a).mulVec (T.symm v).ofLp) := by
                rw [hTv, WithLp.ofLp_sum, Matrix.mulVec_sum, sum_dotProduct]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [dotProduct_sum]
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                rw [WithLp.ofLp_smul, WithLp.ofLp_smul]
    refine ⟨L, Q, hQ_symm, ?_, ?_⟩
    · -- Hessian comparability: (1/2) ‖v‖^2 ≤ vᵀ Q v ≤ 2 ‖v‖^2
      intro v
      rw [hQ_quad v]
      have hTj_eq : dotProduct (T.symm v).ofLp
          ((hypersurfaceHessianMatrix φ x_j).mulVec (T.symm v).ofLp) = ‖v‖ ^ 2 := by
        rw [← hT_sq (T.symm v), T.apply_symm_apply]
      have hdiff := hessian_sub_quad_le hC3 hx_j hx_a_mem (T.symm v)
      rw [Matrix.sub_mulVec, dotProduct_sub, hTj_eq] at hdiff
      have hTinv_sq : ‖T.symm v‖ ^ 2 ≤ lam₀⁻¹ * ‖v‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hT_inv_bd v).2 2
        rwa [mul_pow, inv_pow, Real.sq_sqrt hlam₀_pos.le] at h1
      have herr_le : M * ‖x_a - x_j‖ * ‖T.symm v‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
        have hconst : M₁ * (4 * Real.sqrt (m : ℝ) * s₀) * lam₀⁻¹ ≤ 1 / 2 := by
          have hrew : M₁ * (4 * Real.sqrt (m : ℝ) * s₀) * lam₀⁻¹ =
              (1 / 2 : ℝ) * (Real.sqrt (m : ℝ) / (m : ℝ)) * (lam₀ / M₁) := by
            dsimp only [s₀]; field_simp [hm_pos.ne', hM₁_pos.ne', hlam₀_pos.ne']; ring
          rw [hrew]
          have h1 : Real.sqrt (m : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hsqrt_m_le
          have h2 : lam₀ / M₁ ≤ 1 := (div_le_one hM₁_pos).mpr (hlam₀_le1.trans hM₁_ge1)
          nlinarith [div_nonneg (Real.sqrt_nonneg (m : ℝ)) hm_pos.le,
            div_nonneg hlam₀_pos.le hM₁_pos.le]
        calc M * ‖x_a - x_j‖ * ‖T.symm v‖ ^ 2
            ≤ M₁ * (4 * Real.sqrt (m : ℝ) * s₀) * (lam₀⁻¹ * ‖v‖ ^ 2) :=
              mul_le_mul (mul_le_mul hM_le_M₁ hx_a_diff (norm_nonneg _) hM₁_pos.le)
                hTinv_sq (sq_nonneg _) (by positivity)
          _ = (M₁ * (4 * Real.sqrt (m : ℝ) * s₀) * lam₀⁻¹) * ‖v‖ ^ 2 := by ring
          _ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hconst (sq_nonneg _)
      have habs := abs_le.mp (hdiff.trans herr_le)
      constructor <;> linarith [sq_nonneg ‖v‖]
    · -- Cubic Taylor remainder bound: |...| ≤ ‖y - a‖^3
      intro y hy
      let x_y : EuclideanSpace ℝ (Fin m) := x_j + α • T.symm y
      have hx_y_mem : x_y ∈ unitFreqCube m := hy.1
      have hxy_sub : x_y - x_a = α • T.symm (y - a) := by
        dsimp only [x_y, x_a]
        rw [add_sub_add_left_eq_sub, ← smul_sub, ← map_sub]
      have hfactor : φ_j y - φ_j a - L (y - a) -
          (1 / 2 : ℝ) * dotProduct (y - a).ofLp (Q.mulVec (y - a).ofLp) =
          (α ^ 2)⁻¹ * (φ x_y - φ x_a - fderivWithin ℝ φ (unitFreqCube m) x_a (x_y - x_a) -
            (1 / 2 : ℝ) * dotProduct (x_y - x_a).ofLp
              ((hypersurfaceHessianMatrix φ x_a).mulVec (x_y - x_a).ofLp)) := by
        dsimp only [φ_j, L]
        rw [hQ_quad (y - a), hxy_sub, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, map_smul, smul_eq_mul, smul_eq_mul,
          WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, smul_eq_mul]
        field_simp [hα_pos.ne']
        ring
      rw [hfactor, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hα_pos))]
      have htay := taylor_two_remainder_unitCube hC3 hx_a_mem hx_y_mem
      have hnorm_xy : ‖x_y - x_a‖ = α * ‖T.symm (y - a)‖ := by
        rw [hxy_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
      rw [hnorm_xy, mul_pow] at htay
      have hTinv_cube : ‖T.symm (y - a)‖ ^ 3 ≤ (Real.sqrt lam₀)⁻¹ ^ 3 * ‖y - a‖ ^ 3 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (hT_inv_bd (y - a)).2 3
        rwa [mul_pow] at this
      have hconst : (α ^ 2)⁻¹ * (M₁ * (α ^ 3 * (Real.sqrt lam₀)⁻¹ ^ 3)) ≤ 1 := by
        have hsqrt_lam_sq : Real.sqrt lam₀ ^ 2 = lam₀ := Real.sq_sqrt hlam₀_pos.le
        have hsqrt_M1_sq : Real.sqrt M₁ ^ 2 = M₁ := Real.sq_sqrt hM₁_pos.le
        have hrew : (α ^ 2)⁻¹ * (M₁ * (α ^ 3 * (Real.sqrt lam₀)⁻¹ ^ 3)) =
            (1 / 2 : ℝ) * (Real.sqrt (m : ℝ) / (m : ℝ)) *
              (Real.sqrt lam₀ / Real.sqrt M₁) := by
          dsimp only [α, s₀]
          have h1 : lam₀ ^ 2 = Real.sqrt lam₀ ^ 3 * Real.sqrt lam₀ := by
            calc lam₀ ^ 2 = (Real.sqrt lam₀ ^ 2) ^ 2 := by rw [hsqrt_lam_sq]
              _ = Real.sqrt lam₀ ^ 3 * Real.sqrt lam₀ := by ring
          have h2 : M₁ ^ 2 = M₁ * Real.sqrt M₁ * Real.sqrt M₁ := by
            calc M₁ ^ 2 = M₁ * M₁ := by ring
              _ = M₁ * (Real.sqrt M₁ ^ 2) := by rw [hsqrt_M1_sq]
              _ = M₁ * Real.sqrt M₁ * Real.sqrt M₁ := by ring
          rw [h1, h2]
          field_simp [hm_pos.ne', hM₁_pos.ne', (Real.sqrt_pos.mpr hM₁_pos).ne',
            (Real.sqrt_pos.mpr hlam₀_pos).ne', (Real.sqrt_pos.mpr hm_pos).ne']
          ring
        rw [hrew]
        have h1 : Real.sqrt (m : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hsqrt_m_le
        have h2 : Real.sqrt lam₀ / Real.sqrt M₁ ≤ 1 :=
          (div_le_one (Real.sqrt_pos.mpr hM₁_pos)).mpr (Real.sqrt_le_sqrt (hlam₀_le1.trans hM₁_ge1))
        nlinarith [div_nonneg (Real.sqrt_nonneg (m : ℝ)) hm_pos.le,
          div_nonneg (Real.sqrt_nonneg lam₀) (Real.sqrt_nonneg M₁)]
      calc (α ^ 2)⁻¹ * |φ x_y - φ x_a - fderivWithin ℝ φ (unitFreqCube m) x_a (x_y - x_a) -
              (1 / 2 : ℝ) * dotProduct (x_y - x_a).ofLp
                ((hypersurfaceHessianMatrix φ x_a).mulVec (x_y - x_a).ofLp)|
          ≤ (α ^ 2)⁻¹ * (M * (α ^ 3 * ‖T.symm (y - a)‖ ^ 3)) :=
            mul_le_mul_of_nonneg_left htay (by positivity)
        _ ≤ (α ^ 2)⁻¹ * (M₁ * (α ^ 3 * ((Real.sqrt lam₀)⁻¹ ^ 3 * ‖y - a‖ ^ 3))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hM_le_M₁
              (mul_le_mul_of_nonneg_left hTinv_cube (by positivity))
              (by positivity) hM₁_pos.le) (by positivity)
        _ = ((α ^ 2)⁻¹ * (M₁ * (α ^ 3 * (Real.sqrt lam₀)⁻¹ ^ 3))) * ‖y - a‖ ^ 3 := by ring
        _ ≤ 1 * ‖y - a‖ ^ 3 := mul_le_mul_of_nonneg_right hconst (by positivity)
        _ = ‖y - a‖ ^ 3 := one_mul _

/-- Negating $\varphi$ preserves `HasBoundedC3NormOnUnitCube` and
`HasNonzeroGaussianCurvatureOnUnitCube`, negates the Hessian matrix, and reflects Fourier support
under `reflectLastCLE`. -/
private lemma neg_phase_preserves_hypotheses {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {M K δ A : ℝ}
    (hC3 : HasBoundedC3NormOnUnitCube m φ M)
    (hK : HasNonzeroGaussianCurvatureOnUnitCube m φ K)
    (hneg : ∀ x ∈ unitFreqCube m, (-hypersurfaceHessianMatrix φ x).PosSemidef)
    {𝓣 : Finset (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)}
    (hf : IsHypersurfaceDecouplingSupported φ δ A 𝓣 f) :
    HasBoundedC3NormOnUnitCube m (-φ) M ∧
      HasNonzeroGaussianCurvatureOnUnitCube m (-φ) K ∧
      (∀ x ∈ unitFreqCube m, (hypersurfaceHessianMatrix (-φ) x).PosSemidef) ∧
      IsHypersurfaceDecouplingSupported (-φ) δ A 𝓣
        (fun c ↦ freqAffineSchwartz (reflectLastCLE m) 0 (f c)) := by
  have hH_neg : ∀ x ∈ unitFreqCube m,
      hypersurfaceHessianMatrix (-φ) x = -hypersurfaceHessianMatrix φ x := fun x hx ↦ by
    ext i j
    simp only [hypersurfaceHessianMatrix_apply, Matrix.neg_apply]
    rw [iteratedFDerivWithin_neg_apply (uniqueDiffOn_unitFreqCube m) hx, neg_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨hC3.1, hC3.2.1.neg, fun x hx ↦ ?_⟩
    have hbd := hC3.2.2 x hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using hbd.1
    · rw [fderivWithin_neg (uniqueDiffOn_unitFreqCube m x hx), norm_neg]; exact hbd.2.1
    · rw [iteratedFDerivWithin_neg_apply (uniqueDiffOn_unitFreqCube m) hx, norm_neg]
      exact hbd.2.2.1
    · rw [iteratedFDerivWithin_neg_apply (uniqueDiffOn_unitFreqCube m) hx, norm_neg]
      exact hbd.2.2.2
  · refine ⟨hK.1, fun x hx ↦ ?_⟩
    rw [hH_neg x hx, Matrix.det_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hK.2 x hx
  · intro x hx
    rw [hH_neg x hx]; exact hneg x hx
  · intro c hc ξ hξ
    have htsupp : tsupport (𝓕 ((freqAffineSchwartz (reflectLastCLE m) 0 (f c) :
          𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) =
        (reflectLastCLE m) ⁻¹' tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) := by
      have hsupp_eq : Function.support (𝓕 ((freqAffineSchwartz (reflectLastCLE m) 0 (f c) :
            𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) =
          (reflectLastCLE m) ⁻¹'
            Function.support (𝓕 (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) := by
        ext η
        rw [Set.mem_preimage, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe]
        simpa only [add_zero] using
          mem_support_fourier_freqAffineSchwartz_iff (reflectLastCLE m) 0 (f c) η
      unfold tsupport
      rw [hsupp_eq]
      exact ((reflectLastCLE m).toHomeomorph.preimage_closure _).symm
    rw [htsupp] at hξ
    have hmem := hf c hc hξ
    rw [mem_hypersurfaceVerticalNbhd_iff] at hmem ⊢
    rw [reflectLastCLE_horiz, reflectLastCLE_last] at hmem
    refine ⟨hmem.1, ?_⟩
    have heq : ξ (Fin.last m) - (-φ) (hypersurfaceHorizProj ξ) =
        -(-ξ (Fin.last m) - φ (hypersurfaceHorizProj ξ)) := by
      simp only [Pi.neg_apply]; ring
    rw [heq, abs_neg]
    exact hmem.2

end DefiniteLiftingHelpers

/-! ### Section 2: Single-Cell Decoupling via Pramanik–Seeger -/

section SingleCellDecoupling

/-- Elementary real-power algebra comparing the single-cell decoupling constant. -/
private lemma single_cell_const_le {m : ℕ} {ε A δ C_PS N_r lam_inv : ℝ}
    (hε : 0 < ε) (hA : 1 ≤ A) (hδ0 : 0 < δ) (hCPS_pos : 0 < C_PS)
    (hN_pos : 0 < N_r) (hN_le : N_r ≤ 2 / Real.sqrt δ) (hlam_ge1 : 1 ≤ lam_inv) :
    C_PS * N_r ^ (2 * ε) * ((4 * Real.sqrt (m : ℝ) + 2 * A + 1) ^ m * lam_inv ^ m) ^ (1 / 2 : ℝ) ≤
      C_PS * (2 : ℝ) ^ (2 * ε) * δ ^ (-ε) *
        (4 * Real.sqrt (m : ℝ) + 2 * A + 1) ^ ((m : ℝ) / 2) * lam_inv ^ m := by
  have hsqδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hbase_nn : 0 ≤ 4 * Real.sqrt (m : ℝ) + 2 * A + 1 := by
    linarith [Real.sqrt_nonneg (m : ℝ)]
  have hlam_nn : 0 ≤ lam_inv := by linarith
  have hN_pow : N_r ^ (2 * ε) ≤ (2 : ℝ) ^ (2 * ε) * δ ^ (-ε) := by
    calc N_r ^ (2 * ε)
        ≤ (2 / Real.sqrt δ) ^ (2 * ε) :=
          Real.rpow_le_rpow hN_pos.le hN_le (by positivity)
      _ = (2 : ℝ) ^ (2 * ε) / (Real.sqrt δ) ^ (2 * ε) :=
          Real.div_rpow zero_le_two hsqδ_pos.le (2 * ε)
      _ = (2 : ℝ) ^ (2 * ε) * δ ^ (-ε) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hδ0.le,
            show (1 / 2 : ℝ) * (2 * ε) = ε by ring, div_eq_mul_inv, ← Real.rpow_neg hδ0.le]
  have hKf_pow : ((4 * Real.sqrt (m : ℝ) + 2 * A + 1) ^ m * lam_inv ^ m) ^ (1 / 2 : ℝ) ≤
      (4 * Real.sqrt (m : ℝ) + 2 * A + 1) ^ ((m : ℝ) / 2) * lam_inv ^ m := by
    rw [Real.mul_rpow (pow_nonneg hbase_nn m) (pow_nonneg hlam_nn m),
      ← Real.rpow_natCast (4 * Real.sqrt (m : ℝ) + 2 * A + 1) m,
      ← Real.rpow_mul hbase_nn, show (m : ℝ) * (1 / 2 : ℝ) = (m : ℝ) / 2 by ring,
      ← Real.rpow_natCast lam_inv m, ← Real.rpow_mul hlam_nn]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hbase_nn _)
    exact Real.rpow_le_rpow_of_exponent_le hlam_ge1 (by linarith [Nat.cast_nonneg (α := ℝ) m])
  calc C_PS * N_r ^ (2 * ε) *
          ((4 * Real.sqrt (m : ℝ) + 2 * A + 1) ^ m * lam_inv ^ m) ^ (1 / 2 : ℝ)
      ≤ C_PS * ((2 : ℝ) ^ (2 * ε) * δ ^ (-ε)) *
          ((4 * Real.sqrt (m : ℝ) + 2 * A + 1) ^ ((m : ℝ) / 2) * lam_inv ^ m) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hN_pow hCPS_pos.le) hKf_pow
          (Real.rpow_nonneg (mul_nonneg (pow_nonneg hbase_nn m) (pow_nonneg hlam_nn m)) _)
          (mul_nonneg hCPS_pos.le (mul_nonneg (Real.rpow_nonneg zero_le_two _)
            (Real.rpow_nonneg hδ0.le _)))
    _ = C_PS * (2 : ℝ) ^ (2 * ε) * δ ^ (-ε) *
          (4 * Real.sqrt (m : ℝ) + 2 * A + 1) ^ ((m : ℝ) / 2) * lam_inv ^ m := by ring

/-- Decoupling bound on a single localized cell `𝓣_j ⊆ 𝓣` for a positive-definite $C^3$ phase,
via Hessian diagonalization, `pramanikSeeger_unitScale_decoupling`, and volume packing. -/
private lemma posDef_single_cell_decoupling {m : ℕ} (hm : 1 ≤ m) {ε p M A K δ C_PS : ℝ}
    (hε : 0 < ε) (hp2 : 2 ≤ p) (hA : 1 ≤ A) (hδ0 : 0 < δ) (hCPS_pos : 0 < C_PS)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hC3 : HasBoundedC3NormOnUnitCube m φ M)
    (hK : HasNonzeroGaussianCurvatureOnUnitCube m φ K)
    (hpos : ∀ x ∈ unitFreqCube m, (hypersurfaceHessianMatrix φ x).PosSemidef)
    {𝓣 𝓣_j : Finset (EuclideanSpace ℝ (Fin m))}
    (h𝓣 : IsHypersurfaceCubeTiling m (Real.sqrt δ) 𝓣) (h𝓣j_sub : 𝓣_j ⊆ 𝓣)
    {f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)}
    (hf : IsHypersurfaceDecouplingSupported φ δ A 𝓣 f)
    (hPS : ∀ (Ω : Set (EuclideanSpace ℝ (Fin m))) (ψ : EuclideanSpace ℝ (Fin m) → ℝ),
      HasUnitScaleQuadraticApprox m Ω ψ →
      ∀ (N : ℕ), 1 ≤ N →
        ∀ g : ParabGridIdx m N → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
          IsGridGraphSupported m Ω ψ
            (max 2 (max (4 * A) (2 * Real.sqrt (m : ℝ) * Real.sqrt (max 1 M) * A + 1))) N g →
            eLpNorm (∑ τ : ParabGridIdx m N, (g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))
                (ENNReal.ofReal p) volume ≤
              ENNReal.ofReal (C_PS * (N : ℝ) ^ (2 * ε)) *
                (∑ τ : ParabGridIdx m N,
                  eLpNorm (g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                    (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
    (hsmall : A * Real.sqrt δ <
      (K⁻¹ * ((max 1 M)⁻¹) ^ (m - 1)) ^ 2 / (8 * (m : ℝ) * (max 1 M) ^ 2) / 4)
    (x_ctr : EuclideanSpace ℝ (Fin m))
    (hwit : ∀ c ∈ 𝓣_j, ∃ x_c ∈ unitFreqCube m ∩ hypersurfaceCube c (A * Real.sqrt δ),
      ∀ i : Fin m, |x_c i - x_ctr i| ≤
        (K⁻¹ * ((max 1 M)⁻¹) ^ (m - 1)) ^ 2 / (8 * (m : ℝ) * (max 1 M) ^ 2) / 2) :
    let M₁ : ℝ := max 1 M
    let lam₀ : ℝ := K⁻¹ * (M₁⁻¹) ^ (m - 1)
    eLpNorm (∑ c ∈ 𝓣_j, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C_PS * (2 : ℝ) ^ (2 * ε) * δ ^ (-ε) *
        (4 * Real.sqrt (m : ℝ) + 2 * A + 1) ^ ((m : ℝ) / 2) * (lam₀⁻¹) ^ m) *
        (∑ c ∈ 𝓣_j, eLpNorm (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
          (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  classical
  intro M₁ lam₀
  by_cases h𝓣j_empty : 𝓣_j = ∅
  · rw [h𝓣j_empty, Finset.sum_empty, eLpNorm_zero]; exact bot_le
  obtain ⟨c_star, hc_star⟩ := Finset.ne_empty_iff_nonempty.mp h𝓣j_empty
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hA_pos : 0 < A := by linarith
  have hsqδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hM₁_ge1 : 1 ≤ M₁ := le_max_left 1 M
  have hM₁_pos : 0 < M₁ := by linarith
  obtain ⟨x_j, hx_j_inter, hx_j_ctr⟩ := hwit c_star hc_star
  have hx_j_mem : x_j ∈ unitFreqCube m := hx_j_inter.1
  have hspec := hessian_posDef_spectral_bounds hC3 hK hpos hx_j_mem
  have hlam₀_pos : 0 < lam₀ := hspec.1
  have hlam₀_le1 : lam₀ ≤ 1 := hspec.2.1
  have hlam₀_inv_ge1 : 1 ≤ lam₀⁻¹ := one_le_inv₀ hlam₀_pos |>.mpr hlam₀_le1
  let s₀ : ℝ := lam₀ ^ 2 / (8 * (m : ℝ) * M₁ ^ 2)
  have hs₀_pos : 0 < s₀ := by dsimp only [s₀]; positivity
  let α : ℝ := 4 * Real.sqrt (m : ℝ) * Real.sqrt M₁ * s₀
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_le1 : α ≤ 1 := by
    have hsqrt_m_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      calc Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (m : ℝ) := Real.sqrt_sq hm_pos.le
    have hsqrt_M1_le : Real.sqrt M₁ ≤ M₁ := by
      calc Real.sqrt M₁ ≤ Real.sqrt (M₁ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = M₁ := Real.sqrt_sq hM₁_pos.le
    have hrew : α = (1 / 2 : ℝ) * (Real.sqrt (m : ℝ) / (m : ℝ)) *
        (Real.sqrt M₁ / M₁) * (lam₀ ^ 2 / M₁) := by
      dsimp only [α, s₀]; field_simp [hm_pos.ne', hM₁_pos.ne']; ring
    rw [hrew]
    have h1 : Real.sqrt (m : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hsqrt_m_le
    have h2 : Real.sqrt M₁ / M₁ ≤ 1 := (div_le_one hM₁_pos).mpr hsqrt_M1_le
    have h3 : lam₀ ^ 2 / M₁ ≤ 1 :=
      (div_le_one hM₁_pos).mpr (by nlinarith [sq_nonneg lam₀])
    have h12 : Real.sqrt (m : ℝ) / (m : ℝ) * (Real.sqrt M₁ / M₁) ≤ 1 := by
      nlinarith [div_nonneg (Real.sqrt_nonneg (m : ℝ)) hm_pos.le,
        div_nonneg (Real.sqrt_nonneg M₁) hM₁_pos.le]
    nlinarith [div_nonneg (sq_nonneg lam₀) hM₁_pos.le,
      mul_nonneg (div_nonneg (Real.sqrt_nonneg (m : ℝ)) hm_pos.le)
        (div_nonneg (Real.sqrt_nonneg M₁) hM₁_pos.le)]
  have hα_div_sqδ_gt2 : 2 < α / Real.sqrt δ := by
    rw [lt_div_iff₀ hsqδ_pos]
    have h1 : Real.sqrt δ < s₀ / 4 := by
      have : Real.sqrt δ ≤ A * Real.sqrt δ := by nlinarith
      exact lt_of_le_of_lt this hsmall
    have h2 : 1 ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm)
    have h3 : 1 ≤ Real.sqrt M₁ := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM₁_ge1
    have h4 : 4 * s₀ ≤ α := by
      dsimp only [α]; nlinarith [mul_le_mul h2 h3 zero_le_one (Real.sqrt_nonneg (m : ℝ))]
    linarith
  let N_y : ℕ := ⌈α / Real.sqrt δ⌉₊
  have hNy_ge_div : α / Real.sqrt δ ≤ (N_y : ℝ) := Nat.le_ceil _
  have hNy_ge1 : 1 ≤ N_y := by
    have : (1 : ℝ) ≤ (N_y : ℝ) := by linarith
    exact_mod_cast this
  have hNy_pos : (0 : ℝ) < (N_y : ℝ) := by exact_mod_cast hNy_ge1
  have hNy_le_two_div : (N_y : ℝ) ≤ 2 * (α / Real.sqrt δ) := by
    have hceil : (N_y : ℝ) < α / Real.sqrt δ + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hNy_le_two_sqδ : (N_y : ℝ) ≤ 2 / Real.sqrt δ := by
    calc (N_y : ℝ) ≤ 2 * (α / Real.sqrt δ) := hNy_le_two_div
      _ = 2 * α / Real.sqrt δ := by ring
      _ ≤ 2 * 1 / Real.sqrt δ := div_le_div_of_nonneg_right (by linarith) hsqδ_pos.le
      _ = 2 / Real.sqrt δ := by ring
  have hsqδ_div_α_le : Real.sqrt δ / α ≤ 2 / (N_y : ℝ) := by
    rw [div_le_div_iff₀ hα_pos hNy_pos]
    have := mul_le_mul_of_nonneg_left hNy_le_two_div hsqδ_pos.le
    have heq : Real.sqrt δ * (2 * (α / Real.sqrt δ)) = 2 * α := by
      field_simp [hsqδ_pos.ne']
    linarith
  have hα_div_Ny_le : α / (N_y : ℝ) ≤ Real.sqrt δ := by
    rw [div_le_iff₀ hNy_pos]
    have := mul_le_mul_of_nonneg_left hNy_ge_div hsqδ_pos.le
    rwa [mul_div_cancel₀ _ hsqδ_pos.ne'] at this
  obtain ⟨T, hT_sq, hT_bd, hT_inv_bd⟩ := symm_posDef_sqrt_equiv hspec.2.2.1 hlam₀_pos hspec.2.2.2
  let Ω_j : Set (EuclideanSpace ℝ (Fin m)) :=
    {y | x_j + α • T.symm y ∈ unitFreqCube m ∧
      ∀ i : Fin m, |(x_j + α • T.symm y) i - x_j i| ≤ 4 * s₀}
  let φ_j : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ (α ^ 2)⁻¹ * φ (x_j + α • T.symm y)
  have happrox : HasUnitScaleQuadraticApprox m Ω_j φ_j :=
    hasUnitScaleQuadraticApprox_rescaled hm hC3 hK hpos hx_j_mem T hT_sq hT_bd hT_inv_bd
  let B : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    scaleDiagCLE T hα_pos
  let ξ₀ : EuclideanSpace ℝ (Fin (m + 1)) :=
    WithLp.toLp 2 (Fin.snoc (fun i : Fin m ↦ x_j i) 0)
  have hξ₀_hor : hypersurfaceHorizProj ξ₀ = x_j := by ext i; simp [ξ₀, hypersurfaceHorizProj_apply]
  have hξ₀_last : ξ₀ (Fin.last m) = 0 := by simp [ξ₀]
  -- Assign each c ∈ 𝓣_j a witness x_c and a grid cell τ_map c : ParabGridIdx m N_y
  have hchoose : ∀ c : EuclideanSpace ℝ (Fin m), ∃ τ : ParabGridIdx m N_y,
      c ∈ 𝓣_j → ∃ x_c ∈ unitFreqCube m ∩ hypersurfaceCube c (A * Real.sqrt δ),
        (∀ i : Fin m, |x_c i - x_ctr i| ≤ s₀ / 2) ∧
        (∀ i : Fin m, |(α⁻¹ • T (x_c - x_j)) i - parabGridCenter m N_y τ i| ≤ (N_y : ℝ)⁻¹) :=
    fun c ↦ by
      by_cases hc : c ∈ 𝓣_j
      · obtain ⟨x_c, hx_c_inter, hx_c_ctr⟩ := hwit c hc
        have hy_c_mem : α⁻¹ • T (x_c - x_j) ∈ Ω_j := by
          have heq : x_j + α • T.symm (α⁻¹ • T (x_c - x_j)) = x_c := by
            rw [map_smul, T.symm_apply_apply, smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul,
              add_sub_cancel]
          refine ⟨heq.symm ▸ hx_c_inter.1, fun i ↦ ?_⟩
          rw [heq]
          have htri := abs_sub_le (x_c i) (x_ctr i) (x_j i)
          rw [abs_sub_comm (x_ctr i) (x_j i)] at htri
          linarith [hx_c_ctr i, hx_j_ctr i]
        obtain ⟨τ, hτ⟩ := exists_parabGridIdx_close hNy_ge1 (happrox.1 hy_c_mem)
        exact ⟨τ, fun _ ↦ ⟨x_c, hx_c_inter, hx_c_ctr, hτ⟩⟩
      · exact ⟨fun _ ↦ ⟨0, hNy_ge1⟩, fun h ↦ (hc h).elim⟩
  choose τ_map hτ_map using hchoose
  let g_tile : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
    fun c ↦ freqAffineSchwartz B ξ₀ (f c)
  let G : ParabGridIdx m N_y → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
    fun τ ↦ ∑ c ∈ 𝓣_j.filter (fun c ↦ τ_map c = τ), g_tile c
  let A_y : ℝ := max 2 (max (4 * A) (2 * Real.sqrt (m : ℝ) * Real.sqrt M₁ * A + 1))
  have hG_supp : IsGridGraphSupported m Ω_j φ_j A_y N_y G := fun τ ζ hζ ↦ by
    rw [Function.mem_support, show (𝓕 (G τ) : 𝓢(_, ℂ)) ζ =
      ∑ c ∈ 𝓣_j.filter (fun c ↦ τ_map c = τ), (𝓕 (g_tile c) : 𝓢(_, ℂ)) ζ by
        dsimp only [G]; rw [FourierTransform.fourier_sum, sum_apply]] at hζ
    obtain ⟨c, hc_mem, hc_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hζ
    have hc_Tj : c ∈ 𝓣_j := (Finset.mem_filter.mp hc_mem).1
    have hc_τ : τ_map c = τ := (Finset.mem_filter.mp hc_mem).2
    have hc_supp : ζ ∈ Function.support
        ((𝓕 (g_tile c) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
          EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := hc_ne
    rw [mem_support_fourier_freqAffineSchwartz_iff] at hc_supp
    have hξ_mem : B ζ + ξ₀ ∈ hypersurfaceVerticalNbhd φ (A * δ)
        (unitFreqCube m ∩ hypersurfaceCube c (A * Real.sqrt δ)) := by
      refine hf c (h𝓣j_sub hc_Tj) (subset_tsupport _ ?_)
      rwa [SchwartzMap.fourier_coe] at hc_supp
    rw [mem_hypersurfaceVerticalNbhd_iff] at hξ_mem
    let ξ := B ζ + ξ₀
    let x := hypersurfaceHorizProj ξ
    have hx_eq : x = x_j + α • T.symm (hypersurfaceHorizProj ζ) := by
      dsimp only [x, ξ, B]
      rw [map_add, scaleDiagCLE_horiz, hξ₀_hor, add_comm]
    obtain ⟨x_c, hx_c_inter, hx_c_ctr, hx_c_τ⟩ := hτ_map c hc_Tj
    rw [hc_τ] at hx_c_τ
    have hx_diff : ∀ i : Fin m, |x i - x_c i| ≤ A * Real.sqrt δ := fun i ↦ by
      have h1 : |x i - c i| ≤ A * Real.sqrt δ / 2 := hξ_mem.1.2 i
      have h2 : |x_c i - c i| ≤ A * Real.sqrt δ / 2 := hx_c_inter.2 i
      have htri := abs_sub_le (x i) (c i) (x_c i)
      rw [abs_sub_comm (c i) (x_c i)] at htri
      linarith
    refine ⟨?_, ?_, ?_⟩
    · -- hypersurfaceHorizProj ζ ∈ Ω_j
      refine ⟨hx_eq ▸ hξ_mem.1.1, fun i ↦ ?_⟩
      rw [← hx_eq]
      have ht1 := abs_sub_le (x i) (x_c i) (x_j i)
      have ht2 := abs_sub_le (x_c i) (x_ctr i) (x_j i)
      rw [abs_sub_comm (x_ctr i) (x_j i)] at ht2
      linarith [hx_diff i, hx_c_ctr i, hx_j_ctr i, hsmall]
    · -- Horizontal grid localization
      intro i
      have hζ_hor_eq : hypersurfaceHorizProj ζ = α⁻¹ • T (x - x_j) := by
        rw [hx_eq, add_sub_cancel_left, map_smul, T.apply_symm_apply, smul_smul,
          inv_mul_cancel₀ hα_pos.ne', one_smul]
      have hsub : hypersurfaceHorizProj ζ - α⁻¹ • T (x_c - x_j) = α⁻¹ • T (x - x_c) := by
        rw [hζ_hor_eq, ← smul_sub, ← map_sub]; congr 2; abel
      have hnorm_x : ‖x - x_c‖ ≤ Real.sqrt (m : ℝ) * (A * Real.sqrt δ) :=
        norm_le_sqrt_mul_of_abs_le (mul_nonneg hA_pos.le hsqδ_pos.le) hx_diff
      have hζ_diff : |ζ i.castSucc - (α⁻¹ • T (x_c - x_j)) i| ≤
          2 * Real.sqrt (m : ℝ) * Real.sqrt M₁ * A / (N_y : ℝ) := by
        have h1 : |ζ i.castSucc - (α⁻¹ • T (x_c - x_j)) i| ≤
            ‖hypersurfaceHorizProj ζ - α⁻¹ • T (x_c - x_j)‖ := by
          simpa [hypersurfaceHorizProj_apply] using
            PiLp.norm_apply_le (hypersurfaceHorizProj ζ - α⁻¹ • T (x_c - x_j)) i
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα_pos)] at h1
        have h2 : α⁻¹ * ‖T (x - x_c)‖ ≤
            (Real.sqrt (m : ℝ) * Real.sqrt M₁ * A) * (Real.sqrt δ / α) := by
          have hTle := (hT_bd (x - x_c)).2
          calc α⁻¹ * ‖T (x - x_c)‖
              ≤ α⁻¹ * (Real.sqrt M₁ * (Real.sqrt (m : ℝ) * (A * Real.sqrt δ))) :=
                mul_le_mul_of_nonneg_left
                  (hTle.trans (mul_le_mul_of_nonneg_left hnorm_x (Real.sqrt_nonneg _)))
                  (inv_nonneg.mpr hα_pos.le)
            _ = (Real.sqrt (m : ℝ) * Real.sqrt M₁ * A) * (Real.sqrt δ / α) := by
                rw [div_eq_mul_inv]; ring
        have h3 : (Real.sqrt (m : ℝ) * Real.sqrt M₁ * A) * (Real.sqrt δ / α) ≤
            2 * Real.sqrt (m : ℝ) * Real.sqrt M₁ * A / (N_y : ℝ) := by
          calc (Real.sqrt (m : ℝ) * Real.sqrt M₁ * A) * (Real.sqrt δ / α)
              ≤ (Real.sqrt (m : ℝ) * Real.sqrt M₁ * A) * (2 / (N_y : ℝ)) :=
                mul_le_mul_of_nonneg_left hsqδ_div_α_le
                  (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hA_pos.le)
            _ = 2 * Real.sqrt (m : ℝ) * Real.sqrt M₁ * A / (N_y : ℝ) := by ring
        exact h1.trans (h2.trans h3)
      have htri := abs_sub_le (ζ i.castSucc) ((α⁻¹ • T (x_c - x_j)) i) (parabGridCenter m N_y τ i)
      have hτ_i := hx_c_τ i
      rw [inv_eq_one_div (N_y : ℝ)] at hτ_i
      have hAy_ge : 2 * Real.sqrt (m : ℝ) * Real.sqrt M₁ * A + 1 ≤ A_y :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hdiv_Ay : (2 * Real.sqrt (m : ℝ) * Real.sqrt M₁ * A + 1) / (N_y : ℝ) ≤ A_y / (N_y : ℝ) :=
        div_le_div_of_nonneg_right hAy_ge hNy_pos.le
      linarith [show (2 * Real.sqrt (m : ℝ) * Real.sqrt M₁ * A + 1) / (N_y : ℝ) =
        2 * Real.sqrt (m : ℝ) * Real.sqrt M₁ * A / (N_y : ℝ) + 1 / (N_y : ℝ) by ring]
    · -- Vertical localization: |ζ_last - φ_j(ζ')| ≤ A_y / N_y^2
      have hlast : ξ (Fin.last m) = α ^ 2 * ζ (Fin.last m) := by
        dsimp only [ξ, B]
        rw [WithLp.ofLp_add, Pi.add_apply, scaleDiagCLE_last, hξ₀_last, add_zero]
      have hvert_eq : ζ (Fin.last m) - φ_j (hypersurfaceHorizProj ζ) =
          (α ^ 2)⁻¹ * (ξ (Fin.last m) - φ x) := by
        dsimp only [φ_j]; rw [← hx_eq, hlast]; field_simp [hα_pos.ne']
      rw [hvert_eq, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hα_pos))]
      have hvert : |ξ (Fin.last m) - φ x| ≤ A * δ := hξ_mem.2
      have hsq : (Real.sqrt δ / α) ^ 2 ≤ 4 / (N_y : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (div_nonneg hsqδ_pos.le hα_pos.le) hsqδ_div_α_le 2
        rw [div_pow (2 : ℝ) (N_y : ℝ)] at this; norm_num at this; exact this
      have h4A_le : 4 * A ≤ A_y := le_trans (le_max_left _ _) (le_max_right _ _)
      calc (α ^ 2)⁻¹ * |ξ (Fin.last m) - φ x|
          ≤ (α ^ 2)⁻¹ * (A * δ) :=
            mul_le_mul_of_nonneg_left hvert (inv_nonneg.mpr (sq_nonneg α))
        _ = A * (Real.sqrt δ / α) ^ 2 := by
            rw [div_pow, Real.sq_sqrt hδ0.le]; field_simp [hα_pos.ne']
        _ ≤ A * (4 / (N_y : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsq hA_pos.le
        _ = 4 * A / (N_y : ℝ) ^ 2 := by ring
        _ ≤ A_y / (N_y : ℝ) ^ 2 := div_le_div_of_nonneg_right h4A_le (sq_nonneg _)
  -- Fiber cardinality bound via volume packing
  have hfib_card : ∀ τ : ParabGridIdx m N_y,
      ((𝓣_j.filter (fun c ↦ τ_map c = τ)).card : ℝ) ≤
        (4 * Real.sqrt (m : ℝ) + 2 * A + 1) ^ m * (lam₀⁻¹) ^ m := fun τ ↦ by
    let F_τ := 𝓣_j.filter (fun c ↦ τ_map c = τ)
    by_cases hF : F_τ = ∅
    · simp only [F_τ, hF, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (pow_nonneg (by linarith [Real.sqrt_nonneg (m : ℝ)]) m)
        (pow_nonneg (inv_nonneg.mpr hlam₀_pos.le) m)
    obtain ⟨c₀, hc₀⟩ := Finset.ne_empty_iff_nonempty.mp hF
    have hc₀_Tj : c₀ ∈ 𝓣_j := (Finset.mem_filter.mp hc₀).1
    have hc₀_τ : τ_map c₀ = τ := (Finset.mem_filter.mp hc₀).2
    obtain ⟨x₀, hx₀_inter, _, hx₀_τ⟩ := hτ_map c₀ hc₀_Tj
    rw [hc₀_τ] at hx₀_τ
    have hsqrt_lam_inv : (Real.sqrt lam₀)⁻¹ ≤ lam₀⁻¹ := by
      have h1 : Real.sqrt lam₀⁻¹ ≤ lam₀⁻¹ := by
        calc Real.sqrt lam₀⁻¹ ≤ Real.sqrt ((lam₀⁻¹) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = lam₀⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hlam₀_pos.le)
      rwa [Real.sqrt_inv] at h1
    let L_fib : ℝ := (2 * Real.sqrt (m : ℝ) * lam₀⁻¹ + A) * Real.sqrt δ
    have hclose : ∀ c ∈ F_τ, ∀ i : Fin m, |c i - c₀ i| ≤ L_fib := fun c hc i ↦ by
      have hc_Tj : c ∈ 𝓣_j := (Finset.mem_filter.mp hc).1
      have hc_τ : τ_map c = τ := (Finset.mem_filter.mp hc).2
      obtain ⟨x_c, hx_c_inter, _, hx_c_τ⟩ := hτ_map c hc_Tj
      rw [hc_τ] at hx_c_τ
      have hy_diff : ∀ k : Fin m,
          |(α⁻¹ • T (x_c - x_j)) k - (α⁻¹ • T (x₀ - x_j)) k| ≤ 2 / (N_y : ℝ) := fun k ↦ by
        have htri := abs_sub_le ((α⁻¹ • T (x_c - x_j)) k) (parabGridCenter m N_y τ k)
          ((α⁻¹ • T (x₀ - x_j)) k)
        rw [abs_sub_comm (parabGridCenter m N_y τ k)] at htri
        have h1 := hx_c_τ k; have h2 := hx₀_τ k
        rw [inv_eq_one_div (N_y : ℝ)] at h1 h2
        linarith [show 2 / (N_y : ℝ) = 1 / (N_y : ℝ) + 1 / (N_y : ℝ) by ring]
      have hnorm_y : ‖α⁻¹ • T (x_c - x₀)‖ ≤ 2 * Real.sqrt (m : ℝ) / (N_y : ℝ) := by
        have hsub : α⁻¹ • T (x_c - x₀) = α⁻¹ • T (x_c - x_j) - α⁻¹ • T (x₀ - x_j) := by
          rw [← smul_sub, ← map_sub]; congr 2; abel
        rw [hsub]
        have := norm_le_sqrt_mul_of_abs_le
          (v := α⁻¹ • T (x_c - x_j) - α⁻¹ • T (x₀ - x_j)) (R := 2 / (N_y : ℝ))
          (div_nonneg zero_le_two hNy_pos.le) hy_diff
        linarith [show Real.sqrt (m : ℝ) * (2 / (N_y : ℝ)) =
          2 * Real.sqrt (m : ℝ) / (N_y : ℝ) by ring]
      have hx_norm : ‖x_c - x₀‖ ≤ 2 * Real.sqrt (m : ℝ) * lam₀⁻¹ * Real.sqrt δ := by
        have heq : x_c - x₀ = α • T.symm (α⁻¹ • T (x_c - x₀)) := by
          rw [map_smul, T.symm_apply_apply, smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul]
        have h1_nn : 0 ≤ (Real.sqrt lam₀)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
        have h2_nn : 0 ≤ 2 * Real.sqrt (m : ℝ) / (N_y : ℝ) :=
          div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hNy_pos.le
        have h3_nn : 0 ≤ 2 * Real.sqrt (m : ℝ) * lam₀⁻¹ :=
          mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (inv_nonneg.mpr hlam₀_pos.le)
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
        calc α * ‖T.symm (α⁻¹ • T (x_c - x₀))‖
            ≤ α * ((Real.sqrt lam₀)⁻¹ * (2 * Real.sqrt (m : ℝ) / (N_y : ℝ))) :=
              mul_le_mul_of_nonneg_left
                ((hT_inv_bd _).2.trans (mul_le_mul_of_nonneg_left hnorm_y h1_nn)) hα_pos.le
          _ ≤ α * (lam₀⁻¹ * (2 * Real.sqrt (m : ℝ) / (N_y : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt_lam_inv h2_nn) hα_pos.le
          _ = 2 * Real.sqrt (m : ℝ) * lam₀⁻¹ * (α / (N_y : ℝ)) := by ring
          _ ≤ 2 * Real.sqrt (m : ℝ) * lam₀⁻¹ * Real.sqrt δ :=
              mul_le_mul_of_nonneg_left hα_div_Ny_le h3_nn
      have h1 : |x_c i - x₀ i| ≤ 2 * Real.sqrt (m : ℝ) * lam₀⁻¹ * Real.sqrt δ :=
        (PiLp.norm_apply_le (x_c - x₀) i).trans hx_norm
      have h2 : |x_c i - c i| ≤ A * Real.sqrt δ / 2 := hx_c_inter.2 i
      have h3 : |x₀ i - c₀ i| ≤ A * Real.sqrt δ / 2 := hx₀_inter.2 i
      have ht1 := abs_sub_le (c i) (x_c i) (c₀ i)
      have ht2 := abs_sub_le (x_c i) (x₀ i) (c₀ i)
      rw [abs_sub_comm (c i) (x_c i)] at ht1
      dsimp only [L_fib]; linarith
    have hLfib_nn : 0 ≤ L_fib :=
      mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
        (inv_nonneg.mpr hlam₀_pos.le)) hA_pos.le) hsqδ_pos.le
    have hpack := card_tiling_subset_cube_le h𝓣
      ((Finset.filter_subset _ _).trans h𝓣j_sub) hLfib_nn c₀ hclose
    refine hpack.trans ?_
    have hbase : 2 * L_fib / Real.sqrt δ + 1 ≤ (4 * Real.sqrt (m : ℝ) + 2 * A + 1) * lam₀⁻¹ := by
      have heq : 2 * L_fib / Real.sqrt δ + 1 = 4 * Real.sqrt (m : ℝ) * lam₀⁻¹ + 2 * A + 1 := by
        dsimp only [L_fib]; field_simp [hsqδ_pos.ne']; ring
      rw [heq]
      nlinarith
    rw [← mul_pow]
    exact pow_le_pow_left₀
      (add_nonneg (div_nonneg (mul_nonneg zero_le_two hLfib_nn) hsqδ_pos.le) zero_le_one) hbase m
  -- Apply frequency affine invariance + Pramanik–Seeger + fiber CS
  rw [← decoupling_iff_freqAffineSchwartz B ξ₀ 𝓣_j f hp0 zero_lt_two]
  have hsum_G : (∑ c ∈ 𝓣_j, (g_tile c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) =
      ∑ τ : ParabGridIdx m N_y, (G τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
    ext x; simp only [Finset.sum_apply, G, sum_apply]
    exact (Finset.sum_fiberwise_of_maps_to (s := 𝓣_j) (t := Finset.univ)
      (g := τ_map) (fun _ _ ↦ Finset.mem_univ _) (fun c ↦ g_tile c x)).symm
  rw [hsum_G]
  refine (hPS Ω_j φ_j happrox N_y hNy_ge1 G hG_supp).trans ?_
  let K_f : ℝ := (4 * Real.sqrt (m : ℝ) + 2 * A + 1) ^ m * (lam₀⁻¹) ^ m
  have hKf_nn : 0 ≤ K_f := mul_nonneg
    (pow_nonneg (by linarith [Real.sqrt_nonneg (m : ℝ)]) m)
    (pow_nonneg (inv_nonneg.mpr hlam₀_pos.le) m)
  have hG_norm : ∀ τ : ParabGridIdx m N_y,
      eLpNorm (G τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ) ≤
        ENNReal.ofReal K_f *
          ∑ c ∈ 𝓣_j.filter (fun c ↦ τ_map c = τ),
            eLpNorm (g_tile c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ) := fun τ ↦ by
    have hcoe : (G τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) =
        ∑ c ∈ 𝓣_j.filter (fun c ↦ τ_map c = τ),
          (g_tile c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
      ext x; simp [G, Finset.sum_apply, sum_apply]
    rw [hcoe]
    have hcs := eLpNorm_finset_sum_le_cs (𝓣_j.filter (fun c ↦ τ_map c = τ))
      (fun c ↦ (g_tile c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) hp1
    have hsq := ENNReal.rpow_le_rpow hcs zero_le_two
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) zero_le_two,
      ← Real.rpow_mul (Nat.cast_nonneg _), show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one,
      ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hsq
    exact hsq.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hfib_card τ)) _)
  have hsum_G_sq : (∑ τ : ParabGridIdx m N_y,
        eLpNorm (G τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) ≤
      ENNReal.ofReal (K_f ^ (1 / 2 : ℝ)) *
        (∑ c ∈ 𝓣_j, eLpNorm (g_tile c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
          (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    have h1 := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) ↦ hG_norm τ
    rw [← Finset.mul_sum,
      Finset.sum_fiberwise_of_maps_to (s := 𝓣_j) (t := Finset.univ)
        (g := τ_map) (fun _ _ ↦ Finset.mem_univ _)] at h1
    have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hKf_nn (by norm_num)] at h2
  refine (mul_le_mul_right hsum_G_sq _).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hCPS_pos.le (Real.rpow_nonneg hNy_pos.le _))]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  exact single_cell_const_le hε hA hδ0 hCPS_pos hNy_pos hNy_le_two_sqδ hlam₀_inv_ge1

end SingleCellDecoupling

/-! ### Section 3: Main Definite-Hessian Decoupling Theorem -/

section MainDefiniteDecoupling

/-- Positive-semidefinite Hessian case of Bourgain–Demeter $\ell^2(L^p)$ decoupling for $C^3$
hypersurfaces, with dimensional exponent `C_dim = 2 * m`. -/
private theorem bourgainDemeter_posDef_hypersurface_l2 {m : ℕ} (hm : 1 ≤ m)
    {ε p M A : ℝ} (hε : 0 < ε) (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ))
    (_hM : 0 ≤ M) (hA : 1 ≤ A) :
    ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ (K δ : ℝ), 1 ≤ K → 0 < δ → δ < 1 →
      ∀ φ, HasBoundedC3NormOnUnitCube m φ M → HasNonzeroGaussianCurvatureOnUnitCube m φ K →
        (∀ x ∈ unitFreqCube m, (hypersurfaceHessianMatrix φ x).PosSemidef) →
        ∀ 𝓣, IsHypersurfaceCubeTiling m (Real.sqrt δ) 𝓣 → ∀ f,
          IsHypersurfaceDecouplingSupported φ δ A 𝓣 f →
            eLpNorm (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))
                (ENNReal.ofReal p) volume ≤
              ENNReal.ofReal (C_dec * K ^ (2 * (m : ℝ)) * δ ^ (-ε)) *
                (∑ c ∈ 𝓣, eLpNorm (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                  (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hp1 : 1 ≤ p := by linarith
  have hA_pos : 0 < A := by linarith
  let M₁ : ℝ := max 1 M
  have hM₁_ge1 : 1 ≤ M₁ := le_max_left 1 M
  have hM₁_pos : 0 < M₁ := by linarith
  let A_y : ℝ := max 2 (max (4 * A) (2 * Real.sqrt (m : ℝ) * Real.sqrt M₁ * A + 1))
  obtain ⟨C_PS, hCPS_pos, hPS⟩ :=
    pramanikSeeger_unitScale_decoupling hm (ε := 2 * ε) (by linarith) hp2 hp_hi (le_max_left _ _)
  let C_deg : ℝ := (128 * (m : ℝ) * M₁ ^ 2 * A) ^ ((m : ℝ) / 2) * M₁ ^ (m * (m - 1))
  let C_main : ℝ := (32 * (m : ℝ) * M₁ ^ 2) ^ ((m : ℝ) / 2) *
    (C_PS * (2 : ℝ) ^ (2 * ε) * (4 * Real.sqrt (m : ℝ) + 2 * A + 1) ^ ((m : ℝ) / 2)) *
    M₁ ^ (2 * m * (m - 1))
  let C_dec : ℝ := max C_deg C_main
  have hCdec_pos : 0 < C_dec := lt_of_lt_of_le (by dsimp only [C_deg]; positivity) (le_max_left _ _)
  refine ⟨C_dec, hCdec_pos, fun K δ hK_ge1 hδ0 hδ1 φ hC3 hK hpos 𝓣 h𝓣 f hf ↦ ?_⟩
  have hK_pos : 0 < K := by linarith
  have hsqδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  let lam₀ : ℝ := K⁻¹ * (M₁⁻¹) ^ (m - 1)
  have hlam₀_pos : 0 < lam₀ := by dsimp only [lam₀]; positivity
  have hlam₀_inv_eq : lam₀⁻¹ = K * M₁ ^ (m - 1) := by
    dsimp only [lam₀]; rw [mul_inv, inv_inv, inv_pow, inv_inv]
  have hlam₀_le1 : lam₀ ≤ 1 := by
    dsimp only [lam₀]
    calc K⁻¹ * (M₁⁻¹) ^ (m - 1) ≤ 1 * 1 ^ (m - 1) :=
          mul_le_mul (inv_le_one_of_one_le₀ hK_ge1)
            (pow_le_pow_left₀ (by positivity) (inv_le_one_of_one_le₀ hM₁_ge1) _)
            (by positivity) zero_le_one
      _ = 1 := by simp
  have hlam₀_inv_ge1 : 1 ≤ lam₀⁻¹ := (one_le_inv₀ hlam₀_pos).mpr hlam₀_le1
  have hδ_neg_ge1 : 1 ≤ δ ^ (-ε) := by
    rw [Real.rpow_neg hδ0.le]
    exact one_le_inv₀ (Real.rpow_pos_of_pos hδ0 ε) |>.mpr
      (Real.rpow_le_one hδ0.le hδ1.le hε.le)
  let s₀ : ℝ := lam₀ ^ 2 / (8 * (m : ℝ) * M₁ ^ 2)
  have hs₀_pos : 0 < s₀ := by dsimp only [s₀]; positivity
  by_cases hsmall : A * Real.sqrt δ < s₀ / 4
  · -- Main branch: decompose unitFreqCube into N_sub^m cells of radius s₀ / 2
    -- Filter to tiles with nonempty Fourier support
    let 𝓣_ne : Finset (EuclideanSpace ℝ (Fin m)) := 𝓣.filter fun c ↦
      (Function.support ((𝓕 (f c) : 𝓢(_, ℂ)) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)).Nonempty
    have hsum_eq : (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) =
        ∑ c ∈ 𝓣_ne, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
      ext x; simp only [Finset.sum_apply]; symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun c hc hnot ↦ ?_
      have hempty : Function.support ((𝓕 (f c) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
          EuclideanSpace ℝ (Fin (m + 1)) → ℂ) = ∅ := by
        simp only [𝓣_ne, Finset.mem_filter, hc, true_and, Set.not_nonempty_iff_eq_empty] at hnot
        exact hnot
      rw [eq_zero_of_support_fourier_eq_empty (f c) hempty]; rfl
    let N_sub : ℕ := ⌈2 / s₀⌉₊
    have hNsub_ge_div : 2 / s₀ ≤ (N_sub : ℝ) := Nat.le_ceil _
    have h2_div_s0_ge2 : 2 ≤ 2 / s₀ := by
      have hs₀_le1 : s₀ ≤ 1 := by
        dsimp only [s₀]
        refine (div_le_one (by positivity)).mpr ?_
        have h1 : lam₀ ^ 2 ≤ 1 := by nlinarith
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hM1 : 1 ≤ M₁ ^ 2 := by nlinarith
        nlinarith
      rw [le_div_iff₀ hs₀_pos]; linarith
    have hNsub_ge1 : 1 ≤ N_sub := by
      have : (1 : ℝ) ≤ (N_sub : ℝ) := by linarith
      exact_mod_cast this
    have hNsub_pos : (0 : ℝ) < (N_sub : ℝ) := by exact_mod_cast hNsub_ge1
    have hNsub_le : (N_sub : ℝ) ≤ 4 / s₀ := by
      have hceil : (N_sub : ℝ) < 2 / s₀ + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith [show 4 / s₀ = 2 / s₀ + 2 / s₀ by ring]
    have hNsub_inv_le : (N_sub : ℝ)⁻¹ ≤ s₀ / 2 := by
      rw [inv_le_comm₀ hNsub_pos (by positivity), inv_div]
      exact hNsub_ge_div
    -- Assign each c ∈ 𝓣_ne to a coarse cell j_map c : ParabGridIdx m N_sub
    have hchoose_j : ∀ c : EuclideanSpace ℝ (Fin m), ∃ j : ParabGridIdx m N_sub,
        c ∈ 𝓣_ne → ∃ x_c ∈ unitFreqCube m ∩ hypersurfaceCube c (A * Real.sqrt δ),
          ∀ i : Fin m, |x_c i - parabGridCenter m N_sub j i| ≤ s₀ / 2 := fun c ↦ by
      by_cases hc : c ∈ 𝓣_ne
      · obtain ⟨ξ, hξ⟩ := (Finset.mem_filter.mp hc).2
        have hc_T : c ∈ 𝓣 := (Finset.mem_filter.mp hc).1
        have hmem : ξ ∈ hypersurfaceVerticalNbhd φ (A * δ)
            (unitFreqCube m ∩ hypersurfaceCube c (A * Real.sqrt δ)) := by
          refine hf c hc_T (subset_tsupport _ ?_)
          rwa [← SchwartzMap.fourier_coe]
        have hx_inter : hypersurfaceHorizProj ξ ∈
            unitFreqCube m ∩ hypersurfaceCube c (A * Real.sqrt δ) := hmem.1
        obtain ⟨j, hj⟩ := exists_parabGridIdx_close hNsub_ge1 hx_inter.1
        exact ⟨j, fun _ ↦ ⟨hypersurfaceHorizProj ξ, hx_inter, fun i ↦ (hj i).trans hNsub_inv_le⟩⟩
      · exact ⟨fun _ ↦ ⟨0, hNsub_ge1⟩, fun h ↦ (hc h).elim⟩
    choose j_map hj_map using hchoose_j
    let F_cell : ParabGridIdx m N_sub → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
      fun j ↦ ∑ c ∈ 𝓣_ne.filter (fun c ↦ j_map c = j), f c
    have hsum_cells : (∑ c ∈ 𝓣_ne, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) =
        ∑ j : ParabGridIdx m N_sub, (F_cell j : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
      ext x; simp only [Finset.sum_apply, F_cell, sum_apply]
      exact (Finset.sum_fiberwise_of_maps_to (s := 𝓣_ne) (t := Finset.univ)
        (g := j_map) (fun _ _ ↦ Finset.mem_univ _) (fun c ↦ f c x)).symm
    rw [hsum_eq, hsum_cells]
    have houter := eLpNorm_finset_sum_le_cs (Finset.univ : Finset (ParabGridIdx m N_sub))
      (fun j ↦ (F_cell j : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) hp1
    let D_cell : ℝ := C_PS * (2 : ℝ) ^ (2 * ε) * δ ^ (-ε) *
      (4 * Real.sqrt (m : ℝ) + 2 * A + 1) ^ ((m : ℝ) / 2) * (lam₀⁻¹) ^ m
    have hDcell_nn : 0 ≤ D_cell := by dsimp only [D_cell]; positivity
    have hcell_bound : ∀ j : ParabGridIdx m N_sub,
        eLpNorm (F_cell j : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ) ≤
          ENNReal.ofReal (D_cell ^ 2) *
            ∑ c ∈ 𝓣_ne.filter (fun c ↦ j_map c = j),
              eLpNorm (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                (ENNReal.ofReal p) volume ^ (2 : ℝ) := fun j ↦ by
      have hcoe : (F_cell j : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) =
          ∑ c ∈ 𝓣_ne.filter (fun c ↦ j_map c = j),
            (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
        ext x; simp [F_cell, Finset.sum_apply, sum_apply]
      rw [hcoe]
      have hsub_j : 𝓣_ne.filter (fun c ↦ j_map c = j) ⊆ 𝓣 := fun c hc ↦
        (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
      have h1 := posDef_single_cell_decoupling hm hε hp2 hA hδ0 hCPS_pos hC3 hK hpos h𝓣
        hsub_j hf hPS hsmall (parabGridCenter m N_sub j) fun c hc ↦ by
          have hc_ne : c ∈ 𝓣_ne := (Finset.mem_filter.mp hc).1
          have hc_j : j_map c = j := (Finset.mem_filter.mp hc).2
          have := hj_map c hc_ne
          rwa [hc_j] at this
      have hsq := ENNReal.rpow_le_rpow h1 zero_le_two
      rwa [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
        ENNReal.ofReal_rpow_of_nonneg hDcell_nn zero_le_two,
        ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        Real.rpow_two] at hsq
    have hsum_cells_sq : (∑ j : ParabGridIdx m N_sub,
          eLpNorm (F_cell j : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal D_cell *
          (∑ c ∈ 𝓣, eLpNorm (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcell_bound j
      rw [← Finset.mul_sum,
        Finset.sum_fiberwise_of_maps_to (s := 𝓣_ne) (t := Finset.univ)
          (g := j_map) (fun _ _ ↦ Finset.mem_univ _)] at h1
      have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (sq_nonneg D_cell) (by norm_num),
        ← Real.rpow_two, ← Real.rpow_mul (by dsimp only [D_cell]; positivity),
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h2
      exact h2.trans (mul_le_mul_right (ENNReal.rpow_le_rpow
        (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) (by norm_num)) _)
    refine houter.trans ((mul_le_mul_right hsum_cells_sq _).trans ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have hcard : (Finset.univ : Finset (ParabGridIdx m N_sub)).card = N_sub ^ m := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [hcard, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hNsub_pos.le,
      show (m : ℝ) * (1 / 2 : ℝ) = (m : ℝ) / 2 by ring]
    have hNsub_rpow : (N_sub : ℝ) ^ ((m : ℝ) / 2) ≤
        (32 * (m : ℝ) * M₁ ^ 2) ^ ((m : ℝ) / 2) * (lam₀⁻¹) ^ m := by
      have h4s : 4 / s₀ = (32 * (m : ℝ) * M₁ ^ 2) * (lam₀⁻¹) ^ 2 := by
        dsimp only [s₀]; field_simp [hm_pos.ne', hM₁_pos.ne', hlam₀_pos.ne']; ring
      calc (N_sub : ℝ) ^ ((m : ℝ) / 2)
          ≤ ((32 * (m : ℝ) * M₁ ^ 2) * (lam₀⁻¹) ^ 2) ^ ((m : ℝ) / 2) :=
            Real.rpow_le_rpow hNsub_pos.le (h4s ▸ hNsub_le) (by positivity)
        _ = (32 * (m : ℝ) * M₁ ^ 2) ^ ((m : ℝ) / 2) * ((lam₀⁻¹) ^ 2) ^ ((m : ℝ) / 2) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (32 * (m : ℝ) * M₁ ^ 2) ^ ((m : ℝ) / 2) * (lam₀⁻¹) ^ m := by
            rw [← Real.rpow_two lam₀⁻¹, ← Real.rpow_mul (by positivity),
              show (2 : ℝ) * ((m : ℝ) / 2) = (m : ℝ) by ring, Real.rpow_natCast]
    have hlam2m : (lam₀⁻¹) ^ m * (lam₀⁻¹) ^ m = K ^ (2 * (m : ℝ)) * M₁ ^ (2 * m * (m - 1)) := by
      rw [← pow_add, show m + m = 2 * m by ring, hlam₀_inv_eq, mul_pow, ← pow_mul,
        show (m - 1) * (2 * m) = 2 * m * (m - 1) by ring, ← Real.rpow_natCast K (2 * m),
        Nat.cast_mul, Nat.cast_ofNat]
    calc (N_sub : ℝ) ^ ((m : ℝ) / 2) * D_cell
        ≤ ((32 * (m : ℝ) * M₁ ^ 2) ^ ((m : ℝ) / 2) * (lam₀⁻¹) ^ m) * D_cell :=
          mul_le_mul_of_nonneg_right hNsub_rpow (by dsimp only [D_cell]; positivity)
      _ = (32 * (m : ℝ) * M₁ ^ 2) ^ ((m : ℝ) / 2) *
          (C_PS * (2 : ℝ) ^ (2 * ε) * (4 * Real.sqrt (m : ℝ) + 2 * A + 1) ^ ((m : ℝ) / 2)) *
          ((lam₀⁻¹) ^ m * (lam₀⁻¹) ^ m) * δ ^ (-ε) := by dsimp only [D_cell]; ring
      _ = C_main * K ^ (2 * (m : ℝ)) * δ ^ (-ε) := by
          rw [hlam2m]; dsimp only [C_main]; ring
      _ ≤ C_dec * K ^ (2 * (m : ℝ)) * δ ^ (-ε) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
  · -- Degenerate branch: s₀ / 4 ≤ A * √δ, trivial Cauchy–Schwarz via volume packing
    push Not at hsmall
    have hcs := eLpNorm_finset_sum_le_cs 𝓣
      (fun c ↦ (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) hp1
    refine hcs.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have h4_div : 4 / Real.sqrt δ ≤ (128 * (m : ℝ) * M₁ ^ 2 * A) * (lam₀⁻¹) ^ 2 := by
      have h1 : 4 / Real.sqrt δ ≤ 16 * A / s₀ := by
        rw [div_le_div_iff₀ hsqδ_pos hs₀_pos]; linarith
      refine h1.trans_eq ?_
      dsimp only [s₀]; field_simp [hm_pos.ne', hM₁_pos.ne', hlam₀_pos.ne']; ring
    have hcard_le : (𝓣.card : ℝ) ≤ ((128 * (m : ℝ) * M₁ ^ 2 * A) * (lam₀⁻¹) ^ 2) ^ m :=
      h𝓣.card_le_four_div_pow.trans (pow_le_pow_left₀ (by positivity) h4_div m)
    have hKm : K ^ m ≤ K ^ (2 * (m : ℝ)) := by
      rw [← Real.rpow_natCast K m]
      exact Real.rpow_le_rpow_of_exponent_le hK_ge1 (by linarith [Nat.cast_nonneg (α := ℝ) m])
    calc (𝓣.card : ℝ) ^ (1 / 2 : ℝ)
        ≤ (((128 * (m : ℝ) * M₁ ^ 2 * A) * (lam₀⁻¹) ^ 2) ^ m) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le (by norm_num)
      _ = (128 * (m : ℝ) * M₁ ^ 2 * A) ^ ((m : ℝ) / 2) * (lam₀⁻¹) ^ m := by
          rw [← Real.rpow_natCast _ m, ← Real.rpow_mul (by positivity),
            show (m : ℝ) * (1 / 2 : ℝ) = (m : ℝ) / 2 by ring,
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_two lam₀⁻¹, ← Real.rpow_mul (by positivity),
            show (2 : ℝ) * ((m : ℝ) / 2) = (m : ℝ) by ring, Real.rpow_natCast]
      _ = C_deg * K ^ m := by
          rw [hlam₀_inv_eq, mul_pow, ← pow_mul, show (m - 1) * m = m * (m - 1) by ring]
          dsimp only [C_deg]; ring
      _ ≤ C_deg * K ^ (2 * (m : ℝ)) * 1 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hKm (by dsimp only [C_deg]; positivity)
      _ ≤ C_dec * K ^ (2 * (m : ℝ)) * δ ^ (-ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
            hδ_neg_ge1 zero_le_one (by positivity)

/-- **Bourgain–Demeter definite-Hessian $C^3$ curved-hypersurface $\ell^2(L^p)$ decoupling**
(complete proof under standard Lean axioms for both positive-definite and negative-definite
Hessians). -/
theorem bourgainDemeter_definite_hypersurface_l2_proof {m : ℕ} (hm : 1 ≤ m) :
    ∃ C_dim : ℝ, 0 < C_dim ∧ ∀ (ε p M A : ℝ),
      0 < ε → 2 ≤ p → p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ) → 0 ≤ M → 1 ≤ A →
      ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ (K δ : ℝ), 1 ≤ K → 0 < δ → δ < 1 →
        ∀ φ, HasBoundedC3NormOnUnitCube m φ M → HasNonzeroGaussianCurvatureOnUnitCube m φ K →
          HasDefiniteHessianOnUnitCube m φ →
          ∀ 𝓣, IsHypersurfaceCubeTiling m (Real.sqrt δ) 𝓣 → ∀ f,
            IsHypersurfaceDecouplingSupported φ δ A 𝓣 f →
              eLpNorm (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))
                  (ENNReal.ofReal p) volume ≤
                ENNReal.ofReal (C_dec * K ^ C_dim * δ ^ (-ε)) *
                  (∑ c ∈ 𝓣, eLpNorm (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                    (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  refine ⟨2 * (m : ℝ), mul_pos zero_lt_two (by exact_mod_cast hm : (0 : ℝ) < (m : ℝ)),
    fun ε p M A hε hp2 hp_hi hM hA ↦ ?_⟩
  obtain ⟨C_dec, hCdec_pos, hpos_thm⟩ :=
    bourgainDemeter_posDef_hypersurface_l2 hm hε hp2 hp_hi hM hA
  refine ⟨C_dec, hCdec_pos, fun K δ hK hδ0 hδ1 φ hC3 hφK hdef 𝓣 h𝓣 f hf ↦ ?_⟩
  rcases hdef with hpos | hneg
  · exact hpos_thm K δ hK hδ0 hδ1 φ hC3 hφK hpos 𝓣 h𝓣 f hf
  · obtain ⟨hC3_neg, hφK_neg, hpos_neg, hf_neg⟩ :=
      neg_phase_preserves_hypotheses hC3 hφK hneg hf
    have hdec := hpos_thm K δ hK hδ0 hδ1 (-φ) hC3_neg hφK_neg hpos_neg 𝓣 h𝓣
      (fun c ↦ freqAffineSchwartz (reflectLastCLE m) 0 (f c)) hf_neg
    exact (decoupling_iff_freqAffineSchwartz (reflectLastCLE m) 0 𝓣 f (by linarith)
      zero_lt_two).mp hdec

end MainDefiniteDecoupling

end MeasureTheory
