module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.Wkp.ShiftedMollification
public import TauCeti.Analysis.Sobolev.Wkp.SmoothMultiplication

/-!
# Smooth Domain Boundary Atlas, Global Flattening Maps, and `W^{m,2}(Ω)` Density

This module provides the boundary-chart atlas infrastructure on any smooth bounded domain
`Ω ⊆ ℝⁿ` (`n ≥ 2`), shared by the global Seeley extension and higher-order elliptic boundary
regularity:

1. **Global unit-Jacobian boundary flattening diffeomorphisms** (`euclidShear`, `flattenFwd`,
   `flattenInv`): globally `C^∞` mutual inverses on `ℝⁿ` with globally bounded derivatives of all
   orders `≥ 1` and `|det DΦ| = |det DΨ| = 1` everywhere, yielding `Wkp.IsChangeOfVariables` of
   every order (`isChangeOfVariables_flattenFwd`, `isChangeOfVariables_flattenInv`).
2. **Finite smooth boundary atlas** (`SmoothBoundaryAtlas`, `exists_smoothBoundaryAtlas`): a finite
   cover of `frontier Ω` by adapted smooth graph cylinders with a smooth partition of unity
   `ζ₀ + ∑_i ζ_i = 1` on `closure Ω` and smooth chart cutoffs `χ_i = 1` on `tsupport (ζ_i)`.
3. **Density of smooth test functions in `W^{m,2}(Ω)`**
   (`denseRange_restrictL_ofTestFunctionₗ_smoothDomain_wkp`): for every `m : ℕ`, restrictions of
   `𝓓(ℝⁿ, ℝ)` are dense in `W^{m,2}(Ω)`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace Topology Real
open scoped ENNReal ContDiff Distributions InnerProductSpace BigOperators Manifold

namespace TauCeti.PDE

/-! ### Section 1: Global unit-Jacobian boundary flattening diffeomorphisms -/

/-- Global shear map on `ℝⁿ` shifting coordinate `0` by `g(x')` via `euclidSplitEquiv`. -/
def euclidShear {n : ℕ} (hn : 2 ≤ n) (g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let S := euclidSplitEquiv hn
  S.symm (WithLp.toLp 2 ((WithLp.ofLp (S x)).1 + g (WithLp.ofLp (S x)).2, (WithLp.ofLp (S x)).2))

/-- Global boundary flattening forward diffeomorphism `Φ : ℝⁿ → ℝⁿ` sending `{x₀ > 0}` locally into
`Ω` for a boundary graph chart `(e, g)`. -/
def flattenFwd {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    (g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  e.symm (euclidSplitEquiv hn (euclidShear hn g x))

/-- Global boundary flattening inverse diffeomorphism `Ψ : ℝⁿ → ℝⁿ` sending `Ω` locally into
`{x₀ > 0}` for a boundary graph chart `(e, g)`. -/
def flattenInv {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    (g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  euclidShear hn (fun y ↦ -g y) ((euclidSplitEquiv hn).symm (e x))

@[simp]
theorem flattenInv_flattenFwd {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    (g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    flattenInv hn e g (flattenFwd hn e g x) = x := by
  simp only [flattenInv, flattenFwd, euclidShear, e.apply_symm_apply,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp,
    add_neg_cancel_right, Prod.mk.eta, WithLp.toLp_ofLp]

@[simp]
theorem flattenFwd_flattenInv {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    (g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    flattenFwd hn e g (flattenInv hn e g x) = x := by
  simp only [flattenInv, flattenFwd, euclidShear, LinearIsometryEquiv.apply_symm_apply,
    WithLp.ofLp_toLp, neg_add_cancel_right, Prod.mk.eta, WithLp.toLp_ofLp, e.symm_apply_apply]

theorem flattenInv_coord_zero {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    (g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    flattenInv hn e g x ⟨0, by omega⟩ = (WithLp.ofLp (e x)).1 - g (WithLp.ofLp (e x)).2 := by
  rw [← euclidSplitEquiv_fst hn]
  simp only [flattenInv, euclidShear, LinearIsometryEquiv.apply_symm_apply, sub_eq_add_neg]
  rfl

private theorem abs_det_linearIsometryEquiv {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    |LinearMap.det (Q : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| = 1 := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let M := LinearMap.toMatrix b b (Q : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
  have hMtM : M.transpose * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ∑ k : Fin n, M k i * M k j = ⟪Q (b i), Q (b j)⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [M, LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr, mul_comm]
    have hbij : ⟪Q (b i), Q (b j)⟫_ℝ = ⟪b i, b j⟫_ℝ := Q.inner_map_map _ _
    have hb : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := by
      have horth := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal
      simpa [b, OrthonormalBasis.coe_toBasis, eq_comm] using orthonormal_iff_ite.mp horth i j
    simpa only [Matrix.transpose_apply] using hinner.trans (hbij.trans hb)
  have hdet2 : M.det * M.det = 1 := by
    have h := congrArg Matrix.det hMtM
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rw [← LinearMap.det_toMatrix b]
  have hsq : |M.det| ^ 2 = 1 ^ 2 := by rw [sq_abs, sq, hdet2, one_pow]
  nlinarith [abs_nonneg M.det]

private theorem euclidShear_eq_add {n : ℕ} (hn : 2 ≤ n)
    (g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    euclidShear hn g x =
      x + g ((WithLp.ofLp (euclidSplitEquiv hn x)).2) •
        EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) := by
  let S := euclidSplitEquiv hn
  apply S.injective
  rw [map_add, map_smul]
  have he0 : S (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)) =
      WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (n - 1)))) := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · simp [S]
    · ext j
      have hne : (⟨j.val + 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
        intro h; exact Nat.succ_ne_zero j.val (congrArg Fin.val h)
      simp [S, hne]
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · simp [euclidShear, S, he0, smul_eq_mul]
  · simp [euclidShear, S, he0]

private theorem contDiff_and_det_euclidShear {n : ℕ} (hn : 2 ≤ n)
    {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g) :
    ContDiff ℝ ∞ (euclidShear hn g) ∧
    (∀ x, LinearMap.det ((fderiv ℝ (euclidShear hn g) x :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = 1) ∧
    (∀ m : ℕ, ∃ L : ℝ, ∀ i, 1 ≤ i → i ≤ m →
      ∀ x, ‖iteratedFDeriv ℝ i (euclidShear hn g) x‖ ≤ L) := by
  let S := euclidSplitEquiv hn
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let pr : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
    (WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin (n - 1)))).comp S.toContinuousLinearMap
  have hrew : euclidShear hn g = fun x ↦ x + g (pr x) • e₀ :=
    funext fun x ↦ euclidShear_eq_add hn g x
  have hpart_cd : ContDiff ℝ ∞ (fun x ↦ g (pr x) • e₀) :=
    (hg.comp pr.contDiff).smul contDiff_const
  have hcd : ContDiff ℝ ∞ (euclidShear hn g) := by
    rw [hrew]; exact contDiff_id.add hpart_cd
  have hdet : ∀ x, LinearMap.det ((fderiv ℝ (euclidShear hn g) x :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = 1 := by
    intro x
    have hfd : HasFDerivAt (euclidShear hn g)
        (ContinuousLinearMap.id ℝ _ +
          ((fderiv ℝ g (pr x)).comp pr).smulRight e₀) x := by
      rw [hrew]
      have h1 : HasFDerivAt (fun y ↦ g (pr y)) ((fderiv ℝ g (pr x)).comp pr) x :=
        ((hg.differentiable (by simp) (pr x)).hasFDerivAt).comp x pr.hasFDerivAt
      exact (hasFDerivAt_id x).add (h1.smul_const e₀)
    rw [hfd.fderiv]
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b]
    let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      ((ContinuousLinearMap.id ℝ _ + ((fderiv ℝ g (pr x)).comp pr).smulRight e₀ :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    let M := LinearMap.toMatrix b b L
    have hpr0 : pr (b ⟨0, by omega⟩) = 0 := by
      ext j
      have hne : (⟨j.val + 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
        intro h; exact Nat.succ_ne_zero j.val (congrArg Fin.val h)
      simp [pr, S, b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, hne]
    have hM_entry : ∀ i j : Fin n,
        M i j = (if i = j then (1 : ℝ) else 0) +
          (fderiv ℝ g (pr x) (pr (b j))) * (if i = ⟨0, by omega⟩ then (1 : ℝ) else 0) := by
      intro i j
      dsimp only [M]
      rw [LinearMap.toMatrix_apply]
      have hrepr : ∀ v : EuclideanSpace ℝ (Fin n), b.repr v i = v i := fun v ↦ by
        simp [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
      rw [hrepr]
      change (b j + (fderiv ℝ g (pr x) (pr (b j))) • e₀) i = _
      simp [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, e₀,
        PiLp.single_apply]
    have htri : M.BlockTriangular id := by
      intro i j hij
      have hi0 : i ≠ ⟨0, by omega⟩ := by
        intro h
        have hval : i.val = 0 := congrArg Fin.val h
        have : j.val < i.val := hij
        omega
      have hne : i ≠ j := ne_of_gt hij
      rw [hM_entry i j]
      simp [hi0, hne]
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [hM_entry i i]
    by_cases hi0 : i = ⟨0, by omega⟩
    · rw [hi0, hpr0]
      simp
    · simp [hi0]
  have hbound : ∀ m : ℕ, ∃ L : ℝ, ∀ i, 1 ≤ i → i ≤ m →
      ∀ x, ‖iteratedFDeriv ℝ i (euclidShear hn g) x‖ ≤ L := by
    intro m
    have hbdd_i : ∀ i : ℕ, ∃ Bi : ℝ, 0 ≤ Bi ∧
        ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ g (pr y) • e₀) x‖ ≤ Bi := by
      intro i
      obtain ⟨Bg, hBg⟩ :=
        (hg.continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support
          (hg_cs.iteratedFDeriv i)
      refine ⟨max Bg 0 * ‖pr‖ ^ i * ‖e₀‖, by positivity, fun x ↦ ?_⟩
      let smL : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) := (ContinuousLinearMap.id ℝ ℝ).smulRight e₀
      have hsm : (fun y ↦ g (pr y) • e₀) = smL ∘ (g ∘ pr) := rfl
      rw [hsm]
      have hcd_gp : ContDiffAt ℝ i (g ∘ ⇑pr) x := (hg.comp pr.contDiff).contDiffAt.of_le (by simp)
      have h1 := smL.norm_iteratedFDeriv_comp_left (n := i) hcd_gp
      have hgi : ContDiff ℝ (i : WithTop ℕ∞) g := hg.of_le (by simp)
      have h2 : iteratedFDeriv ℝ i (g ∘ pr) x =
          (iteratedFDeriv ℝ i g (pr x)).compContinuousLinearMap (fun _ ↦ pr) :=
        pr.iteratedFDeriv_comp_right hgi x le_rfl
      have h3 := (iteratedFDeriv ℝ i g (pr x)).norm_compContinuousLinearMap_le (fun _ ↦ pr)
      have hsm_norm : ‖smL‖ ≤ ‖e₀‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg e₀) fun r ↦ ?_
        simp [smL, norm_smul, mul_comm]
      calc
        ‖iteratedFDeriv ℝ i (smL ∘ (g ∘ pr)) x‖
            ≤ ‖smL‖ * ‖iteratedFDeriv ℝ i (g ∘ pr) x‖ := h1 le_rfl
        _ ≤ ‖e₀‖ * (‖iteratedFDeriv ℝ i g (pr x)‖ * ‖pr‖ ^ i) := by
          rw [h2]
          refine mul_le_mul hsm_norm ?_ (norm_nonneg _) (norm_nonneg e₀)
          simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h3
        _ ≤ ‖e₀‖ * (max Bg 0 * ‖pr‖ ^ i) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ((hBg _).trans (le_max_left _ _)) (by positivity))
            (norm_nonneg e₀)
        _ = max Bg 0 * ‖pr‖ ^ i * ‖e₀‖ := by ring
    choose Bi hBi_nn hBi using hbdd_i
    refine ⟨1 + ∑ i ∈ Finset.range (m + 1), Bi i, fun i hi him x ↦ ?_⟩
    have hadd_fn : euclidShear hn g = (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) +
        (fun y ↦ g (pr y) • e₀) := hrew
    have hcd_id : ContDiffAt ℝ i (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x :=
      (contDiff_id (n := (i : WithTop ℕ∞))).contDiffAt
    have hcd_part : ContDiffAt ℝ i (fun y ↦ g (pr y) • e₀) x := hpart_cd.contDiffAt.of_le (by simp)
    rw [hadd_fn, iteratedFDeriv_add_apply hcd_id hcd_part]
    have hid_le :
        ‖iteratedFDeriv ℝ i (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ≤ 1 := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi
      rw [← norm_iteratedFDeriv_fderiv]
      have hfd : fderiv ℝ (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
          fun _ ↦ ContinuousLinearMap.id ℝ _ := funext fun _ ↦ fderiv_fun_id
      rcases r with _ | r
      · simpa [hfd] using ContinuousLinearMap.norm_id_le
      · rw [hfd, iteratedFDeriv_const_of_ne r.succ_ne_zero]; simp
    have hBi_le : Bi i ≤ ∑ j ∈ Finset.range (m + 1), Bi j :=
      Finset.single_le_sum (fun j _ ↦ hBi_nn j) (Finset.mem_range.mpr (by omega))
    exact (norm_add_le _ _).trans (add_le_add hid_le ((hBi i x).trans hBi_le))
  exact ⟨hcd, hdet, hbound⟩

private theorem affineIso_contDiff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ᵃⁱ[ℝ] F) : ContDiff ℝ ∞ e := by
  have h : (e : E → F) = fun x ↦ e.linearIsometryEquiv x + e 0 := funext fun x ↦ by
    have hm := e.map_vadd (0 : E) x
    rw [vadd_eq_add, add_zero, vadd_eq_add] at hm
    exact hm
  rw [h]
  exact e.linearIsometryEquiv.contDiff.add contDiff_const

theorem contDiff_flattenFwd {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g) :
    ContDiff ℝ ∞ (flattenFwd hn e g) :=
  (affineIso_contDiff e.symm).comp
    ((euclidSplitEquiv hn).contDiff.comp (contDiff_and_det_euclidShear hn hg hg_cs).1)

theorem contDiff_flattenInv {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g) :
    ContDiff ℝ ∞ (flattenInv hn e g) :=
  (contDiff_and_det_euclidShear hn hg.neg hg_cs.neg).1.comp
    ((euclidSplitEquiv hn).symm.contDiff.comp (affineIso_contDiff e))

/-- `flattenFwd hn e g` is a global unit-Jacobian `Wkp.IsChangeOfVariables` of any order `m`. -/
theorem isChangeOfVariables_flattenFwd {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g)
    (m : ℕ) :
    ∃ L : ℝ, ∀ (U V : Opens (EuclideanSpace ℝ (Fin n))),
      MapsTo (flattenFwd hn e g) U V →
      Wkp.IsChangeOfVariables m U V (flattenFwd hn e g) L 1 := by
  obtain ⟨hcd_s, hdet_s, hbdd_s⟩ := contDiff_and_det_euclidShear hn hg hg_cs
  obtain ⟨L, hL⟩ := hbdd_s m
  let Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (euclidSplitEquiv hn).trans e.linearIsometryEquiv.symm
  have hrew : flattenFwd hn e g = fun x ↦ e.symm 0 + Q (euclidShear hn g x) := by
    ext x
    have hm := e.symm.map_vadd 0 (euclidSplitEquiv hn (euclidShear hn g x))
    rw [vadd_eq_add, add_zero, vadd_eq_add, add_comm] at hm
    change (e.symm (euclidSplitEquiv hn (euclidShear hn g x))) _ = _
    rw [hm]
    rfl
  have hcd : ContDiff ℝ ∞ (flattenFwd hn e g) := contDiff_flattenFwd hn e hg hg_cs
  refine ⟨L, fun U V hmaps ↦ ?_⟩
  refine
    { contDiffOn := (hcd.of_le (by simp)).contDiffOn
      differentiableOn := (hcd.differentiable (by simp)).differentiableOn
      injOn := fun x _ y _ hxy ↦ by
        have := congrArg (flattenInv hn e g) hxy
        rwa [flattenInv_flattenFwd, flattenInv_flattenFwd] at this
      mapsTo := hmaps
      norm_iteratedFDeriv_le := fun i hi him x _ ↦ by
        have hadd_fn : flattenFwd hn e g = (fun _ ↦ e.symm 0) + (⇑Q ∘ euclidShear hn g) := hrew
        have hcd1 : ContDiffAt ℝ i (fun _ : EuclideanSpace ℝ (Fin n) ↦ e.symm 0) x :=
          (contDiff_const (n := (i : WithTop ℕ∞))).contDiffAt
        have hcd2 : ContDiffAt ℝ i (⇑Q ∘ euclidShear hn g) x :=
          (Q.contDiff.comp hcd_s).contDiffAt.of_le (by simp)
        rw [hadd_fn, iteratedFDeriv_add_apply hcd1 hcd2,
          iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, zero_add]
        rw [Q.norm_iteratedFDeriv_comp_left]
        exact hL i hi him x
      pos := one_pos
      le_abs_det := fun x _ ↦ ?_ }
  have hfd : HasFDerivAt (flattenFwd hn e g)
      (Q.toContinuousLinearMap.comp (fderiv ℝ (euclidShear hn g) x)) x := by
    rw [hrew]
    exact (Q.hasFDerivAt.comp x (hcd_s.differentiable (by simp) x).hasFDerivAt).const_add (e.symm 0)
  rw [hfd.fderiv]
  change 1 ≤ |LinearMap.det ((Q : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).comp
    ((fderiv ℝ (euclidShear hn g) x : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))|
  rw [LinearMap.det_comp, abs_mul, abs_det_linearIsometryEquiv Q, hdet_s x, abs_one, mul_one]

/-- `flattenInv hn e g` is a global unit-Jacobian `Wkp.IsChangeOfVariables` of any order `m`. -/
theorem isChangeOfVariables_flattenInv {n : ℕ} (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g)
    (m : ℕ) :
    ∃ L : ℝ, ∀ (U V : Opens (EuclideanSpace ℝ (Fin n))),
      MapsTo (flattenInv hn e g) U V →
      Wkp.IsChangeOfVariables m U V (flattenInv hn e g) L 1 := by
  obtain ⟨hcd_s, hdet_s, hbdd_s⟩ := contDiff_and_det_euclidShear hn hg.neg hg_cs.neg
  obtain ⟨L, hL⟩ := hbdd_s m
  let Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    e.linearIsometryEquiv.trans (euclidSplitEquiv hn).symm
  let c : EuclideanSpace ℝ (Fin n) := (euclidSplitEquiv hn).symm (e 0)
  have haff : ∀ x, (euclidSplitEquiv hn).symm (e x) = Q x + c := by
    intro x
    have hm := e.map_vadd (0 : EuclideanSpace ℝ (Fin n)) x
    rw [vadd_eq_add, add_zero, vadd_eq_add] at hm
    rw [hm, map_add]
    rfl
  have hrew : flattenInv hn e g = fun x ↦ euclidShear hn (fun y ↦ -g y) (Q x + c) :=
    funext fun x ↦ by simp [flattenInv, haff]
  have hcd : ContDiff ℝ ∞ (flattenInv hn e g) := contDiff_flattenInv hn e hg hg_cs
  refine ⟨L, fun U V hmaps ↦ ?_⟩
  refine
    { contDiffOn := (hcd.of_le (by simp)).contDiffOn
      differentiableOn := (hcd.differentiable (by simp)).differentiableOn
      injOn := fun x _ y _ hxy ↦ by
        have := congrArg (flattenFwd hn e g) hxy
        rwa [flattenFwd_flattenInv, flattenFwd_flattenInv] at this
      mapsTo := hmaps
      norm_iteratedFDeriv_le := fun i hi him x _ ↦ by
        have hcomp : flattenInv hn e g = (fun y ↦ euclidShear hn (fun z ↦ -g z) (y + c)) ∘ Q :=
          funext fun y ↦ by simp [hrew]
        rw [hcomp, Q.norm_iteratedFDeriv_comp_right, iteratedFDeriv_comp_add_right]
        exact hL i hi him (Q x + c)
      pos := one_pos
      le_abs_det := fun x _ ↦ ?_ }
  have hfd : HasFDerivAt (flattenInv hn e g)
      ((fderiv ℝ (euclidShear hn (fun y ↦ -g y)) (Q x + c)).comp Q.toContinuousLinearMap) x := by
    rw [hrew]
    exact ((hcd_s.differentiable (by simp) (Q x + c)).hasFDerivAt).comp x
      (Q.hasFDerivAt.add_const c)
  rw [hfd.fderiv]
  change 1 ≤ |LinearMap.det (((fderiv ℝ (euclidShear hn (fun y ↦ -g y)) (Q x + c) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).comp
    (Q : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))|
  rw [LinearMap.det_comp, abs_mul, hdet_s (Q x + c), abs_det_linearIsometryEquiv Q,
    abs_one, mul_one]

/-! ### Section 2: Finite smooth boundary atlas -/

/-- A finite smooth boundary graph atlas on a smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), equipped
with a smooth partition of unity `ζ₀ + ∑_i ζ_i = 1` on `closure Ω` and smooth chart cutoffs `χ_i`
equal to `1` on `tsupport (ζ_i)`. -/
structure SmoothBoundaryAtlas {n : ℕ} (hn : 2 ≤ n) (Ω : Opens (EuclideanSpace ℝ (Fin n))) where
  /-- Number of boundary charts. -/
  numCharts : ℕ
  /-- Adapted rigid coordinates for each boundary chart. -/
  coord : Fin numCharts →
    EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))
  /-- Smooth compactly supported local boundary graph function. -/
  graph : Fin numCharts → EuclideanSpace ℝ (Fin (n - 1)) → ℝ
  /-- Normal half-height of each chart cylinder. -/
  a : Fin numCharts → ℝ
  /-- Tangential radius of each chart cylinder. -/
  b : Fin numCharts → ℝ
  /-- Positivity of `a`. -/
  a_pos : ∀ i, 0 < a i
  /-- Positivity of `b`. -/
  b_pos : ∀ i, 0 < b i
  /-- Smoothness of `graph`. -/
  graph_contDiff : ∀ i, ContDiff ℝ ∞ (graph i)
  /-- Compact support of `graph`. -/
  graph_compactSupport : ∀ i, HasCompactSupport (graph i)
  /-- Graph height stays strictly inside `(-a/2, a/2)` on the cylinder. -/
  graph_bound : ∀ i, ∀ z ∈ normalCylinder (a i) (b i),
    |graph i (WithLp.ofLp z).2| < a i / 2
  /-- Membership in `Ω` inside each chart cylinder. -/
  mem_domain_iff : ∀ i, ∀ z ∈ normalCylinder (a i) (b i),
    ((coord i).symm z ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ↔
      graph i (WithLp.ofLp z).2 < (WithLp.ofLp z).1)
  /-- Interior partition-of-unity function supported in `Ω`. -/
  ζ₀ : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Smoothness of `ζ₀`. -/
  ζ₀_contDiff : ContDiff ℝ ∞ ζ₀
  /-- `tsupport ζ₀ ⊆ Ω`. -/
  ζ₀_tsupport : tsupport ζ₀ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))
  /-- Compact support of `ζ₀`. -/
  ζ₀_compactSupport : HasCompactSupport ζ₀
  /-- Boundary partition-of-unity functions. -/
  ζ : Fin numCharts → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Smoothness of `ζ i`. -/
  ζ_contDiff : ∀ i, ContDiff ℝ ∞ (ζ i)
  /-- `tsupport (ζ i)` lies inside chart cylinder `i`. -/
  ζ_tsupport : ∀ i, tsupport (ζ i) ⊆ (coord i).symm '' normalCylinder (a i) (b i)
  /-- Compact support of `ζ i`. -/
  ζ_compactSupport : ∀ i, HasCompactSupport (ζ i)
  /-- Partition of unity sums to `1` on `closure Ω`. -/
  sum_eq_one : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
    ζ₀ x + ∑ i : Fin numCharts, ζ i x = 1
  /-- Smooth chart cutoffs `χ i` supported in chart `i` and equal to `1` on `tsupport (ζ i)`. -/
  χ : Fin numCharts → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Smoothness of `χ i`. -/
  χ_contDiff : ∀ i, ContDiff ℝ ∞ (χ i)
  /-- `tsupport (χ i)` lies inside chart cylinder `i`. -/
  χ_tsupport : ∀ i, tsupport (χ i) ⊆ (coord i).symm '' normalCylinder (a i) (b i)
  /-- Compact support of `χ i`. -/
  χ_compactSupport : ∀ i, HasCompactSupport (χ i)
  /-- `χ i = 1` on `tsupport (ζ i)`. -/
  χ_eq_one : ∀ i, ∀ x ∈ tsupport (ζ i), χ i x = 1

/-- Every smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) admits a finite smooth boundary atlas with
partition of unity and chart cutoffs. -/
theorem exists_smoothBoundaryAtlas {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    Nonempty (SmoothBoundaryAtlas hn Ω) := by
  have hchart_at : ∀ x₀ : frontier (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∃ (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
        (g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (a b : ℝ),
        e x₀.val = 0 ∧ 0 < a ∧ 0 < b ∧ ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
        (∀ z ∈ normalCylinder a b, |g (WithLp.ofLp z).2| < a / 2) ∧
        (∀ z ∈ normalCylinder a b,
          (e.symm z ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ↔
            g (WithLp.ofLp z).2 < (WithLp.ofLp z).1)) := by
    intro x₀
    obtain ⟨V, φ, hV, hxV, hφ, hφ0, hgrad, hch⟩ :=
        (isSmoothBoundedDomain_iff.mp hΩ).2.2 x₀.val x₀.property
    obtain ⟨e, g, a, b, hex0, _, ha, hb, hg, hgcs, _, _, _, hgb, hmem, _, _⟩ :=
      exists_smoothGraphChart_of_definingFunction hn Ω.isOpen hV hxV hφ hφ0 hgrad hch
    exact ⟨e, g, a, b, hex0, ha, hb, hg, hgcs, hgb, hmem⟩
  choose e_at g_at a_at b_at hex0 ha_at hb_at hg_at hgcs_at hgb_at hmem_at using hchart_at
  let U_at : frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun x₀ ↦ (e_at x₀).symm '' normalCylinder (a_at x₀) (b_at x₀)
  have hU_open : ∀ x₀, IsOpen (U_at x₀) := fun x₀ ↦
    (e_at x₀).symm.toHomeomorph.isOpenMap _ (isOpen_normalCylinder (a_at x₀) (b_at x₀))
  have hfr_compact : IsCompact (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfr_cover : frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ x₀, U_at x₀ := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, 0, ?_, ?_⟩
    · rw [mem_normalCylinder]
      simp [ha_at ⟨x, hx⟩, hb_at ⟨x, hx⟩]
    · rw [← hex0 ⟨x, hx⟩, (e_at ⟨x, hx⟩).symm_apply_apply]
  obtain ⟨t, ht⟩ := hfr_compact.elim_finite_subcover U_at hU_open hfr_cover
  let M : ℕ := Fintype.card t
  let emb : Fin M ≃ t := (Fintype.equivFin t).symm
  let e : Fin M → _ := fun i ↦ e_at (emb i).val
  let g : Fin M → _ := fun i ↦ g_at (emb i).val
  let a : Fin M → ℝ := fun i ↦ a_at (emb i).val
  let b : Fin M → ℝ := fun i ↦ b_at (emb i).val
  let U : Option (Fin M) → Set (EuclideanSpace ℝ (Fin n)) := fun
    | none => (Ω : Set (EuclideanSpace ℝ (Fin n)))
    | some i => (e i).symm '' normalCylinder (a i) (b i)
  have hU_open' : ∀ j, IsOpen (U j) := by
    rintro (_ | i)
    · exact Ω.isOpen
    · exact hU_open (emb i).val
  have hU_bdd : ∀ j, Bornology.IsBounded (U j) := by
    rintro (_ | i)
    · exact hΩ.isBounded
    · have hcyl_bdd : Bornology.IsBounded
          (normalCylinder (E := EuclideanSpace ℝ (Fin (n - 1))) (a i) (b i)) := by
        refine (Metric.isBounded_ball (x := (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))))
          (r := a i + b i + 1)).subset fun z hz ↦ ?_
        rw [mem_normalCylinder] at hz
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : ‖(WithLp.ofLp z).1‖ < a i := by
          rw [Real.norm_eq_abs, abs_lt]
          exact ⟨hz.1, hz.2.1⟩
        have h2 : ‖(WithLp.ofLp z).2‖ < b i := hz.2.2
        have hle : ‖z‖ ≤ ‖(WithLp.ofLp z).1‖ + ‖(WithLp.ofLp z).2‖ := by
          rw [WithLp.prod_norm_eq_of_L2]
          have hsq : ‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2 ≤
              (‖(WithLp.ofLp z).1‖ + ‖(WithLp.ofLp z).2‖) ^ 2 := by
            nlinarith [norm_nonneg (WithLp.ofLp z).1, norm_nonneg (WithLp.ofLp z).2]
          exact (Real.sqrt_le_sqrt hsq).trans_eq
            (Real.sqrt_sq (add_nonneg (norm_nonneg _) (norm_nonneg _)))
        linarith
      exact (e i).symm.isometry.lipschitzWith.isBounded_image hcyl_bdd
  have hcl_cover : closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ j, U j := by
    intro x hx
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · exact mem_iUnion.mpr ⟨none, hxΩ⟩
    · have hxfr : x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
        ⟨hx, by rwa [Ω.isOpen.interior_eq]⟩
      obtain ⟨x₀, hx₀t, hxx₀⟩ := mem_iUnion₂.mp (ht hxfr)
      refine mem_iUnion.mpr ⟨some (emb.symm ⟨x₀, hx₀t⟩), ?_⟩
      change x ∈ (e (emb.symm ⟨x₀, hx₀t⟩)).symm ''
        normalCylinder (a (emb.symm ⟨x₀, hx₀t⟩)) (b (emb.symm ⟨x₀, hx₀t⟩))
      simpa only [e, a, b, Equiv.apply_symm_apply] using hxx₀
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
    isClosed_closure U hU_open' hcl_cover
  have hcs_ρ : ∀ j, HasCompactSupport (ρ j) := fun j ↦
    (hU_bdd j).isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
      ((hρ j).trans subset_closure)
  have hχ_exists : ∀ i : Fin M, ∃ χi : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ χi ∧ tsupport χi ⊆ U (some i) ∧ HasCompactSupport χi ∧
        ∀ x ∈ tsupport (ρ (some i)), χi x = 1 := by
    intro i
    let V2 : Bool → Set (EuclideanSpace ℝ (Fin n)) := fun
      | true => U (some i)
      | false => (tsupport (ρ (some i)))ᶜ
    have hV2_open : ∀ s, IsOpen (V2 s) := by
      rintro (_ | _)
      · exact (isClosed_tsupport _).isOpen_compl
      · exact hU_open' (some i)
    have hV2_cover : (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ s, V2 s := by
      intro x _
      by_cases hx : x ∈ tsupport (ρ (some i))
      · exact mem_iUnion.mpr ⟨true, hρ (some i) hx⟩
      · exact mem_iUnion.mpr ⟨false, hx⟩
    obtain ⟨η, hη⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      isClosed_univ V2 hV2_open hV2_cover
    refine ⟨η true, (η true).contMDiff.contDiff, hη true,
      (hU_bdd (some i)).isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
        ((hη true).trans subset_closure), fun x hx ↦ ?_⟩
    have hsum := η.sum_eq_one (mem_univ x)
    rw [finsum_eq_sum_of_fintype, Fintype.sum_bool] at hsum
    have hf0 : η false x = 0 := by
      by_contra hne
      exact hη false (subset_tsupport _ hne) hx
    linarith
  choose χ hχ_cd hχ_ts hχ_cs hχ_one using hχ_exists
  exact ⟨{
    numCharts := M
    coord := e
    graph := g
    a := a
    b := b
    a_pos := fun i ↦ ha_at (emb i).val
    b_pos := fun i ↦ hb_at (emb i).val
    graph_contDiff := fun i ↦ hg_at (emb i).val
    graph_compactSupport := fun i ↦ hgcs_at (emb i).val
    graph_bound := fun i ↦ hgb_at (emb i).val
    mem_domain_iff := fun i ↦ hmem_at (emb i).val
    ζ₀ := ρ none
    ζ₀_contDiff := (ρ none).contMDiff.contDiff
    ζ₀_tsupport := hρ none
    ζ₀_compactSupport := hcs_ρ none
    ζ := fun i ↦ ρ (some i)
    ζ_contDiff := fun i ↦ (ρ (some i)).contMDiff.contDiff
    ζ_tsupport := fun i ↦ hρ (some i)
    ζ_compactSupport := fun i ↦ hcs_ρ (some i)
    sum_eq_one := fun x hx ↦ by
      have hsum := ρ.sum_eq_one hx
      rwa [finsum_eq_sum_of_fintype, Fintype.sum_option] at hsum
    χ := χ
    χ_contDiff := hχ_cd
    χ_tsupport := hχ_ts
    χ_compactSupport := hχ_cs
    χ_eq_one := hχ_one }⟩

/-! ### Section 3: Density of global test functions in `W^{m,2}(Ω)` -/

private theorem mem_closure_range_of_interior_cutoff {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (m : ℕ) {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ)
    (hζ_ts : tsupport ζ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) (hζ_cs : HasCompactSupport ζ)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 m) :
    Wkp.contDiffOnSMulL uniqueDiffOn_univ hΩ.isBounded.isCompact_closure (subset_univ _) m
        hζ_cd.contDiffOn u ∈
      closure (Set.range fun ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) ↦
        Wkp.restrictL (le_top : Ω ≤ ⊤) m
          (Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2) m
            ψ)) := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := tsupport ζ
  have hK_comp : IsCompact K := hζ_cs
  have hK_sub : K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) := hζ_ts
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :
      ∃ δ > 0, Metric.thickening δ K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    by_cases hKne : K.Nonempty
    · obtain ⟨δ, hδ_pos, hsub⟩ := hK_comp.exists_thickening_subset_open Ω.isOpen hK_sub
      exact ⟨δ, hδ_pos, hsub⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, one_pos, by simp [hKne]⟩
  let r : ℕ → ℝ := fun j ↦ δ / (2 * ((j : ℝ) + 2))
  let phi : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := fun j ↦
    ⟨r j / 2, r j, by positivity, half_lt_self (by positivity)⟩
  have hphi : Tendsto (fun j ↦ (phi j).rOut) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun j ↦ by dsimp only [Function.comp_apply]; push_cast; ring_nf
    simpa [phi, r, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      h1.const_mul (δ / 2)
  refine Wkp.mem_closure_range_restrictL_ofTestFunctionₗ_top_of_shift (by norm_num) hK_comp
    hphi tendsto_const_nhds (fun j x _ ↦ ?_) m _ ?_
  · by_cases hdisj : Disjoint (Metric.closedBall (x + 0) (phi j).rOut) K
    · exact Or.inr hdisj
    · left
      rw [Set.not_disjoint_iff] at hdisj
      obtain ⟨y, hyB, hyK⟩ := hdisj
      intro z hz
      apply hδ_sub
      rw [Metric.mem_thickening_iff]
      refine ⟨y, hyK, ?_⟩
      rw [Metric.mem_closedBall, add_zero] at hyB hz
      have hr : 2 * r j < δ := by
        dsimp only [r]
        have hpos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      calc
        dist z y ≤ dist z x + dist x y := dist_triangle z x y
        _ = dist z x + dist y x := by rw [dist_comm x y]
        _ ≤ r j + r j := add_le_add hz hyB
        _ = 2 * r j := by ring
        _ < δ := hr
  · filter_upwards [Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hΩ.isBounded.isCompact_closure
      (subset_univ _) m hζ_cd.contDiffOn u] with x hx hxK
    rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul]

private theorem mem_closure_range_of_chart_cutoff {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (A : SmoothBoundaryAtlas hn Ω) (i : Fin A.numCharts) (m : ℕ)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 m) :
    Wkp.contDiffOnSMulL uniqueDiffOn_univ hΩ.isBounded.isCompact_closure (subset_univ _) m
        (A.ζ_contDiff i).contDiffOn u ∈
      closure (Set.range fun ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) ↦
        Wkp.restrictL (le_top : Ω ≤ ⊤) m
          (Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2) m
            ψ)) := by
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    (A.coord i).symm '' normalCylinder (A.a i) (A.b i)
  have hU_open : IsOpen U :=
    (A.coord i).symm.toHomeomorph.isOpenMap _ (isOpen_normalCylinder (A.a i) (A.b i))
  let K : Set (EuclideanSpace ℝ (Fin n)) := tsupport (A.ζ i)
  have hK_comp : IsCompact K := A.ζ_compactSupport i
  have hK_sub : K ⊆ U := A.ζ_tsupport i
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ : ∃ δ > 0, Metric.thickening δ K ⊆ U := by
    by_cases hKne : K.Nonempty
    · exact hK_comp.exists_thickening_subset_open hU_open hK_sub
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, one_pos, by simp [hKne]⟩
  obtain ⟨Mg, hMg⟩ :=
    ((A.graph_contDiff i).continuous_fderiv (by simp)).bounded_above_of_compact_support
      ((A.graph_compactSupport i).fderiv ℝ)
  let M : ℝ := max Mg 1
  have hM_ge : 1 ≤ M := le_max_right _ _
  have hM_lip : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin (n - 1)),
      |A.graph i y₁ - A.graph i y₂| ≤ M * ‖y₁ - y₂‖ := by
    intro y₁ y₂
    have hconv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := A.graph i) (s := Set.univ) (C := M)
      (fun y _ ↦ (A.graph_contDiff i).differentiable (by simp) y)
      (fun y _ ↦ (hMg y).trans (le_max_left Mg 1))
      convex_univ (mem_univ y₂) (mem_univ y₁)
    simpa only [Real.norm_eq_abs] using hconv
  let v : EuclideanSpace ℝ (Fin n) :=
    (A.coord i).linearIsometryEquiv.symm
      (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (n - 1)))))
  have hv_norm : ‖v‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, WithLp.prod_norm_eq_of_L2]
    simp
  let s : ℕ → ℝ := fun j ↦ δ₀ / (4 * ((j : ℝ) + 2))
  let r : ℕ → ℝ := fun j ↦ s j / (2 * (M + 1))
  let h : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ s j • v
  let phi : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := fun j ↦
    ⟨r j / 2, r j, by positivity, half_lt_self (by positivity)⟩
  have hs_tendsto : Tendsto s atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun j ↦ by dsimp only [Function.comp_apply]; push_cast; ring_nf
    simpa [s, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      h1.const_mul (δ₀ / 4)
  have hphi : Tendsto (fun j ↦ (phi j).rOut) atTop (𝓝 0) := by
    simpa [phi, r, div_eq_mul_inv, mul_comm] using
      (hs_tendsto.div_const (2 * (M + 1)))
  have hh : Tendsto h atTop (𝓝 0) := by
    simpa [h] using hs_tendsto.smul_const v
  refine Wkp.mem_closure_range_restrictL_ofTestFunctionₗ_top_of_shift (by norm_num) hK_comp
    hphi hh (fun j x hxΩ ↦ ?_) m _ ?_
  · by_cases hdisj : Disjoint (Metric.closedBall (x + h j) (phi j).rOut) K
    · exact Or.inr hdisj
    · left
      rw [Set.not_disjoint_iff] at hdisj
      obtain ⟨y₀, hy₀B, hy₀K⟩ := hdisj
      rw [Metric.mem_closedBall] at hy₀B
      have hs_pos : 0 < s j := by positivity
      have hr_le_s : r j ≤ s j / 4 := by
        dsimp only [r]
        have : (4 : ℝ) ≤ 2 * (M + 1) := by linarith
        exact div_le_div_of_nonneg_left hs_pos.le (by norm_num) this
      have hs_lt : s j < δ₀ / 4 := by
        dsimp only [s]
        have hpos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hxh : dist x (x + h j) = s j := by
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos hs_pos, hv_norm, mul_one]
      have hxU : x ∈ U := by
        apply hδ₀_sub
        rw [Metric.mem_thickening_iff]
        refine ⟨y₀, hy₀K, ?_⟩
        calc
          dist x y₀ ≤ dist x (x + h j) + dist (x + h j) y₀ := dist_triangle _ _ _
          _ = s j + dist y₀ (x + h j) := by rw [hxh, dist_comm]
          _ ≤ s j + r j := add_le_add (le_refl (s j)) hy₀B
          _ < δ₀ := by linarith
      intro z hz
      rw [Metric.mem_closedBall] at hz
      have hzU : z ∈ U := by
        apply hδ₀_sub
        rw [Metric.mem_thickening_iff]
        refine ⟨y₀, hy₀K, ?_⟩
        calc
          dist z y₀ ≤ dist z (x + h j) + dist (x + h j) y₀ := dist_triangle _ _ _
          _ = dist z (x + h j) + dist y₀ (x + h j) := by rw [dist_comm (x + h j) y₀]
          _ ≤ r j + r j := add_le_add hz hy₀B
          _ < δ₀ := by linarith
      have hx_cyl : A.coord i x ∈ normalCylinder (A.a i) (A.b i) := by
        rcases hxU with ⟨w, hw, rfl⟩
        simpa [(A.coord i).apply_symm_apply] using hw
      have hz_cyl : A.coord i z ∈ normalCylinder (A.a i) (A.b i) := by
        rcases hzU with ⟨w, hw, rfl⟩
        simpa [(A.coord i).apply_symm_apply] using hw
      have hx_ineq :
          A.graph i (WithLp.ofLp (A.coord i x)).2 < (WithLp.ofLp (A.coord i x)).1 := by
        have hxΩ' : (A.coord i).symm (A.coord i x) ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
          simpa [(A.coord i).symm_apply_apply] using hxΩ
        exact (A.mem_domain_iff i (A.coord i x) hx_cyl).mp hxΩ'
      have he_shift : A.coord i (x + h j) =
          A.coord i x + WithLp.toLp 2 (s j, (0 : EuclideanSpace ℝ (Fin (n - 1)))) := by
        have hmap := (A.coord i).map_vadd x (h j)
        rw [vadd_eq_add, add_comm (h j) x, vadd_eq_add] at hmap
        rw [hmap, add_comm]
        congr 1
        simp only [h, map_smul, v, LinearIsometryEquiv.apply_symm_apply]
        apply WithLp.ofLp_injective 2
        simp
      have hdist_e : ‖A.coord i z - A.coord i (x + h j)‖ ≤ r j := by
        have hd := (A.coord i).isometry.dist_eq z (x + h j)
        rw [dist_eq_norm] at hd
        rw [hd]
        exact hz
      have hdiff1 :
          |(WithLp.ofLp (A.coord i z)).1 - ((WithLp.ofLp (A.coord i x)).1 + s j)| ≤ r j := by
        let w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) :=
          A.coord i z - A.coord i (x + h j)
        have hcomp : ‖(WithLp.ofLp w).1‖ ≤ ‖w‖ := by
          rw [WithLp.prod_norm_eq_of_L2]
          exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
            (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
        have hle := hcomp.trans hdist_e
        simp only [w, he_shift, WithLp.ofLp_sub, WithLp.ofLp_add, Prod.fst_sub,
          Prod.fst_add, Real.norm_eq_abs] at hle
        exact hle
      have hdiff2 : ‖(WithLp.ofLp (A.coord i z)).2 - (WithLp.ofLp (A.coord i x)).2‖ ≤ r j := by
        let w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) :=
          A.coord i z - A.coord i (x + h j)
        have hcomp : ‖(WithLp.ofLp w).2‖ ≤ ‖w‖ := by
          rw [WithLp.prod_norm_eq_of_L2]
          exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
            (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
        have hle := hcomp.trans hdist_e
        simp only [w, he_shift, WithLp.ofLp_sub, WithLp.ofLp_add, Prod.snd_sub,
          Prod.snd_add, add_zero] at hle
        exact hle
      have hgz : A.graph i (WithLp.ofLp (A.coord i z)).2 < (WithLp.ofLp (A.coord i z)).1 := by
        have hlip := hM_lip (WithLp.ofLp (A.coord i z)).2 (WithLp.ofLp (A.coord i x)).2
        have hlip' : A.graph i (WithLp.ofLp (A.coord i z)).2 -
            A.graph i (WithLp.ofLp (A.coord i x)).2 ≤ M * r j :=
          (le_abs_self _).trans (hlip.trans (mul_le_mul_of_nonneg_left hdiff2 (by linarith)))
        have hs1 : (WithLp.ofLp (A.coord i x)).1 + s j - r j ≤ (WithLp.ofLp (A.coord i z)).1 :=
          by linarith [(abs_le.mp hdiff1).1]
        have hMr : (M + 1) * r j < s j := by
          dsimp only [r]
          have hpos : (0 : ℝ) < M + 1 := by linarith
          have hmul : (M + 1) * (s j / (2 * (M + 1))) = s j / 2 := by
            field_simp [hpos.ne']
          linarith
        linarith
      have := (A.mem_domain_iff i (A.coord i z) hz_cyl).mpr hgz
      simpa [(A.coord i).symm_apply_apply] using this
  · filter_upwards [Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hΩ.isBounded.isCompact_closure
      (subset_univ _) m (A.ζ_contDiff i).contDiffOn u] with x hx hxK
    rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul]

/-- Restrictions of global test functions `𝓓(ℝⁿ, ℝ)` are dense in `W^{m,2}(Ω)` for every `m : ℕ`
on any smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`). -/
theorem denseRange_restrictL_ofTestFunctionₗ_smoothDomain_wkp {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) (m : ℕ) :
    DenseRange (fun ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) ↦
      Wkp.restrictL (le_top : Ω ≤ ⊤) m
        (Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2) m
          ψ)) := by
  obtain ⟨A⟩ := exists_smoothBoundaryAtlas hn hΩ
  let R : Submodule ℝ (Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 m) :=
    LinearMap.range ((Wkp.restrictL (le_top : Ω ≤ ⊤) m).toLinearMap.comp
      (Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2) m))
  rw [DenseRange]
  intro u
  have hmem : u ∈ R.topologicalClosure := by
    let smOp : (f : EuclideanSpace ℝ (Fin n) → ℝ) → ContDiff ℝ ∞ f →
        Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 m →L[ℝ]
          Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 m := fun _ hf ↦
      Wkp.contDiffOnSMulL uniqueDiffOn_univ hΩ.isBounded.isCompact_closure (subset_univ _) m
        hf.contDiffOn
    have hsum_eq : u = smOp A.ζ₀ A.ζ₀_contDiff u +
        ∑ i : Fin A.numCharts, smOp (A.ζ i) (A.ζ_contDiff i) u := by
      refine Wkp.ext m (Lp.ext ?_)
      have hfin_ae : (Wkp.value m (∑ i : Fin A.numCharts, smOp (A.ζ i) (A.ζ_contDiff i) u) :
          EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
          fun x ↦ (∑ i : Fin A.numCharts, A.ζ i x) * Wkp.value m u x := by
        have hcomp : ∀ i : Fin A.numCharts,
            (Wkp.value m (smOp (A.ζ i) (A.ζ_contDiff i) u) : EuclideanSpace ℝ (Fin n) → ℝ)
            =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
            fun x ↦ A.ζ i x * Wkp.value m u x := fun i ↦
          Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hΩ.isBounded.isCompact_closure
            (subset_univ _) m (A.ζ_contDiff i).contDiffOn u
        filter_upwards [Wkp.value_finsetSum_ae m Finset.univ
            (fun i ↦ smOp (A.ζ i) (A.ζ_contDiff i) u),
          Filter.eventually_all.mpr hcomp] with x hx1 hx2
        rw [hx1, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ hx2 i
      rw [Wkp.value_add]
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
        Lp.coeFn_add (Wkp.value m (smOp A.ζ₀ A.ζ₀_contDiff u))
          (Wkp.value m (∑ i : Fin A.numCharts, smOp (A.ζ i) (A.ζ_contDiff i) u)),
        Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hΩ.isBounded.isCompact_closure
          (subset_univ _) m A.ζ₀_contDiff.contDiffOn u, hfin_ae] with x hxΩ h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, ← add_mul, A.sum_eq_one x (subset_closure hxΩ), one_mul]
    rw [hsum_eq]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun i _ ↦ ?_)
    · exact mem_closure_range_of_interior_cutoff hΩ m A.ζ₀_contDiff A.ζ₀_tsupport
        A.ζ₀_compactSupport u
    · exact mem_closure_range_of_chart_cutoff hn hΩ A i m u
  exact hmem

end TauCeti.PDE
