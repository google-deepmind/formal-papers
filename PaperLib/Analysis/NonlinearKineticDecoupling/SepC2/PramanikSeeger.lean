module

public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.ModelDecoupling
public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.SeparableGeometry

/-!
# Curve-Extension Shear Reduction and `K`-Free Pramanik–Seeger Decoupling

Core analytic engine for `MeasureTheory.bourgainDemeter_separable_c2_decoupling`:

1. **Curve extension and shear reduction**: every nonvanishing $C^2([-1, 1])$ curve $\eta$ extends
   via `exists_modelCurve_extension` to a global `IsModelCurve` $\eta_1$ after an invertible
   horizontal-identity frequency shear that preserves horizontal projections, cube tilings, and
   the $C^3$ / Gaussian-curvature bounds on $\psi$.
2. **Scale-invariant `K`-free Pramanik–Seeger induction**: for $k \ge 1$ and any convex
   `UniqueDiffOn` domain $\Omega \subseteq \mathbb{R}^k$ with a $C^3(\Omega)$ phase whose Hessian
   is $1/8$-close to a constant sign diagonal matrix on $\Omega \cap \overline{B}(0, 2)$ and
   satisfies $\lVert D^3_\Omega \psi \rVert \le 1/16$, a $K$-free induction on scales reduces at
   scale $\rho \sim \delta^{1/3}$ to the exact quadratic model phase `modelPhase`
   (`modelDecouplingProp_le_critExp_thick` and `modelDecoupling_critical`).

## Main declarations

* `MeasureTheory.hypersurfaceDecouplingBound_of_tsupport_empty`: vacuous decoupling bound when
  every Fourier topological support in a family is empty.
* `MeasureTheory.norm_le_sqrt_card_mul_of_abs_le`: $\ell^2$-to-$\ell^\infty$ coordinate norm
  comparison on `EuclideanSpace ℝ (Fin k)`.
* `MeasureTheory.separable_reduce_to_modelCurve`: curve-extension and frequency-shear reduction
  from `IsNonvanishingC2CurveOnUnitInterval` to `IsModelCurve`.
* `MeasureTheory.pramanik_seeger_decoupling`: $K$-free Pramanik–Seeger $\ell^p(L^p)$ decoupling
  for near-diagonal $C^3$ phases on convex `UniqueDiffOn` domains.
-/

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

open FourierTransform
open scoped ENNReal ContDiff SchwartzMap RealInnerProductSpace Matrix

/-! ### Section 1: Support Helpers and Curve-Extension Shear Reduction -/

section ShearReduction

private lemma eq_zero_of_tsupport_fourier_empty {d : ℕ}
    {f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hf : tsupport (𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ)) = ∅) : f = 0 := by
  have hF0 : (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) = 0 := by
    ext ξ
    by_contra hne
    have hmem : ξ ∈ tsupport (𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ)) :=
      subset_tsupport _ (Function.mem_support.mpr (by simpa [SchwartzMap.fourier_coe] using hne))
    rw [hf] at hmem
    exact hmem
  calc f = 𝓕⁻ (𝓕 f) := (FourierTransform.fourierInv_fourier_eq f).symm
    _ = 𝓕⁻ (0 : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) := by rw [hF0]
    _ = 0 := map_zero _

/-- Any family of Schwartz functions whose Fourier topological supports are all empty vanishes
identically and therefore satisfies `HypersurfaceDecouplingBound S f p q C` for all `p, q, C`. -/
lemma hypersurfaceDecouplingBound_of_tsupport_empty {ι : Type*} {d : ℕ}
    (S : Finset ι) (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (p q C : ℝ)
    (h0 : ∀ c ∈ S, tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin d) → ℂ)) = ∅) :
    HypersurfaceDecouplingBound S f p q C := by
  rw [hypersurfaceDecouplingBound_iff]
  have hsum : (∑ c ∈ S, (f c : EuclideanSpace ℝ (Fin d) → ℂ)) = 0 := by
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    rw [eq_zero_of_tsupport_fourier_empty (h0 c hc)]
    rfl
  rw [hsum, eLpNorm_zero]
  exact bot_le

/-- Euclidean norm bound `‖v‖ ≤ √k * R` for a vector `v : EuclideanSpace ℝ (Fin k)` whose
coordinates satisfy `|v i| ≤ R` (`0 ≤ R`). -/
lemma norm_le_sqrt_card_mul_of_abs_le {k : ℕ}
    {v : EuclideanSpace ℝ (Fin k)} {R : ℝ} (hR : 0 ≤ R) (hv : ∀ i : Fin k, |v i| ≤ R) :
    ‖v‖ ≤ Real.sqrt (k : ℝ) * R := by
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt (k : ℝ) * R) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    calc ∑ i : Fin k, ‖v i‖ ^ 2
        ≤ ∑ _ : Fin k, R ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
      _ = (k : ℝ) * R ^ 2 := by simp
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hR)

/-- Horizontal-identity frequency shear `(t, x', y) ↦ (t, x', s * (y + a₁ * t))` for
`s ∈ {1, -1}`. -/
private noncomputable def curveShearCLE (k : ℕ) (s a₁ : ℝ) (hs : s = 1 ∨ s = -1) :
    EuclideanSpace ℝ (Fin (k + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 2)) :=
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  let fwd : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 2)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun ζ ↦ WithLp.toLp 2 (Fin.snoc
          (fun i : Fin (k + 1) ↦ ζ i.castSucc)
          (s * (ζ (Fin.last (k + 1)) + a₁ * ζ 0)))
        map_add' := fun ζ₁ ζ₂ ↦ by
          ext i; refine Fin.lastCases ?_ ?_ i
          · simp only [WithLp.ofLp_add, Pi.add_apply, Fin.snoc_last]; ring
          · intro j; simp only [WithLp.ofLp_add, Pi.add_apply, Fin.snoc_castSucc]
        map_smul' := fun r ζ ↦ by
          ext i; refine Fin.lastCases ?_ ?_ i
          · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Fin.snoc_last,
              RingHom.id_apply]; ring
          · intro j
            simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc,
              RingHom.id_apply] }
  let bwd : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 2)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun ξ ↦ WithLp.toLp 2 (Fin.snoc
          (fun i : Fin (k + 1) ↦ ξ i.castSucc)
          (s * ξ (Fin.last (k + 1)) - a₁ * ξ 0))
        map_add' := fun ξ₁ ξ₂ ↦ by
          ext i; refine Fin.lastCases ?_ ?_ i
          · simp only [WithLp.ofLp_add, Pi.add_apply, Fin.snoc_last]; ring
          · intro j; simp only [WithLp.ofLp_add, Pi.add_apply, Fin.snoc_castSucc]
        map_smul' := fun r ξ ↦ by
          ext i; refine Fin.lastCases ?_ ?_ i
          · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Fin.snoc_last,
              RingHom.id_apply]; ring
          · intro j
            simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc,
              RingHom.id_apply] }
  ContinuousLinearEquiv.ofContinuousLinearMap fwd bwd
    (ContinuousLinearMap.ext fun ξ ↦ by
      change fwd (bwd ξ) = ξ
      have h0 : (bwd ξ) 0 = ξ 0 := by simp [bwd, Fin.castSucc_zero]
      have hlast : (bwd ξ) (Fin.last (k + 1)) = s * ξ (Fin.last (k + 1)) - a₁ * ξ 0 := by
        simp [bwd]
      ext i; refine Fin.lastCases ?_ ?_ i
      · simp only [fwd, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Fin.snoc_last, h0, hlast]
        calc s * (s * ξ (Fin.last (k + 1)) - a₁ * ξ 0 + a₁ * ξ 0)
            = (s * s) * ξ (Fin.last (k + 1)) := by ring
          _ = ξ (Fin.last (k + 1)) := by rw [hs2, one_mul]
      · intro j
        simp only [fwd, bwd, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Fin.snoc_castSucc])
    (ContinuousLinearMap.ext fun ζ ↦ by
      change bwd (fwd ζ) = ζ
      have h0 : (fwd ζ) 0 = ζ 0 := by simp [fwd, Fin.castSucc_zero]
      have hlast : (fwd ζ) (Fin.last (k + 1)) = s * (ζ (Fin.last (k + 1)) + a₁ * ζ 0) := by
        simp [fwd]
      ext i; refine Fin.lastCases ?_ ?_ i
      · simp only [bwd, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Fin.snoc_last, h0, hlast]
        calc s * (s * (ζ (Fin.last (k + 1)) + a₁ * ζ 0)) - a₁ * ζ 0
            = (s * s) * (ζ (Fin.last (k + 1)) + a₁ * ζ 0) - a₁ * ζ 0 := by ring
          _ = ζ (Fin.last (k + 1)) := by rw [hs2]; ring
      · intro j
        simp only [bwd, fwd, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Fin.snoc_castSucc])

private lemma curveShearCLE_horiz {k : ℕ} (s a₁ : ℝ) (hs : s = 1 ∨ s = -1)
    (ζ : EuclideanSpace ℝ (Fin (k + 2))) :
    hypersurfaceHorizProj (curveShearCLE k s a₁ hs ζ) = hypersurfaceHorizProj ζ := by
  ext i; simp [curveShearCLE, hypersurfaceHorizProj_apply]

private lemma curveShearCLE_last {k : ℕ} (s a₁ : ℝ) (hs : s = 1 ∨ s = -1)
    (ζ : EuclideanSpace ℝ (Fin (k + 2))) :
    curveShearCLE k s a₁ hs ζ (Fin.last (k + 1)) =
      s * (ζ (Fin.last (k + 1)) + a₁ * ζ 0) := by
  simp [curveShearCLE]

private lemma hasBoundedC3NormOnUnitCube_smul_sign {k : ℕ}
    {ψ : EuclideanSpace ℝ (Fin k) → ℝ} {M s : ℝ} (hs : s = 1 ∨ s = -1)
    (hψ : HasBoundedC3NormOnUnitCube k ψ M) :
    HasBoundedC3NormOnUnitCube k (s • ψ) M := by
  rcases hs with rfl | rfl
  · simpa using hψ
  · have heq : ((-1 : ℝ) • ψ) = -ψ := by ext x; simp
    rw [heq]
    refine ⟨hψ.1, hψ.2.1.neg, fun x hx ↦ ?_⟩
    have hxM := hψ.2.2 x hx
    refine ⟨by simpa using hxM.1, ?_, ?_, ?_⟩
    · rw [fderivWithin_neg (uniqueDiffOn_unitFreqCube k x hx), norm_neg]; exact hxM.2.1
    · rw [iteratedFDerivWithin_neg_apply (uniqueDiffOn_unitFreqCube k) hx, norm_neg]
      exact hxM.2.2.1
    · rw [iteratedFDerivWithin_neg_apply (uniqueDiffOn_unitFreqCube k) hx, norm_neg]
      exact hxM.2.2.2

private lemma hasNonzeroGaussianCurvatureOnUnitCube_smul_sign {k : ℕ}
    {ψ : EuclideanSpace ℝ (Fin k) → ℝ} {K s : ℝ} (hs : s = 1 ∨ s = -1)
    (hψK : HasNonzeroGaussianCurvatureOnUnitCube k ψ K) :
    HasNonzeroGaussianCurvatureOnUnitCube k (s • ψ) K := by
  rcases hs with rfl | rfl
  · simpa using hψK
  · have heq : ((-1 : ℝ) • ψ) = -ψ := by ext x; simp
    rw [heq]
    refine ⟨hψK.1, fun x hx ↦ ?_⟩
    have hmat : hypersurfaceHessianMatrix (-ψ) x = -hypersurfaceHessianMatrix ψ x := by
      ext i j
      simp only [hypersurfaceHessianMatrix_apply, Matrix.neg_apply,
        iteratedFDerivWithin_neg_apply (uniqueDiffOn_unitFreqCube k) hx, neg_apply]
    rw [hmat, Matrix.det_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hψK.2 x hx

/-- Reduces a general `IsNonvanishingC2CurveOnUnitInterval` decoupling problem to an `IsModelCurve`
problem via `exists_modelCurve_extension` and an invertible horizontal-identity frequency shear,
preserving `𝓣`, `δ`, `A`, `M`, and `K`. -/
lemma separable_reduce_to_modelCurve {k : ℕ} {M c_eta K δ A p C : ℝ} (hp : 0 < p)
    {η : ℝ → ℝ} (hη : IsNonvanishingC2CurveOnUnitInterval η M c_eta)
    {ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ : HasBoundedC3NormOnUnitCube k ψ M)
    (hcurv : k = 0 ∨ HasNonzeroGaussianCurvatureOnUnitCube k ψ K)
    {𝓣 : Finset (EuclideanSpace ℝ (Fin (k + 1)))}
    {f : EuclideanSpace ℝ (Fin (k + 1)) → 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)}
    (hsupp : IsHypersurfaceDecouplingSupported (hypersurfaceSeparableGraph η ψ) δ A 𝓣 f)
    (hmain : ∀ (η₁ : ℝ → ℝ), IsModelCurve η₁ M c_eta →
      ∀ (ψ₁ : EuclideanSpace ℝ (Fin k) → ℝ), HasBoundedC3NormOnUnitCube k ψ₁ M →
        (k = 0 ∨ HasNonzeroGaussianCurvatureOnUnitCube k ψ₁ K) →
        ∀ (g : EuclideanSpace ℝ (Fin (k + 1)) → 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
          IsHypersurfaceDecouplingSupported (hypersurfaceSeparableGraph η₁ ψ₁) δ A 𝓣 g →
            HypersurfaceDecouplingBound 𝓣 g p p C) :
    HypersurfaceDecouplingBound 𝓣 f p p C := by
  obtain ⟨s, a₀, a₁, η₁, hs, hη₁, hη_eq⟩ := exists_modelCurve_extension hη
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  let L := curveShearCLE k s a₁ hs
  let b : EuclideanSpace ℝ (Fin (k + 2)) :=
    WithLp.toLp 2 (Fin.snoc (0 : Fin (k + 1) → ℝ) (s * a₀))
  let ψ₁ : EuclideanSpace ℝ (Fin k) → ℝ := s • ψ
  let g := fun c ↦ sepSchFreqAff L b (f c)
  have hψ₁ : HasBoundedC3NormOnUnitCube k ψ₁ M := hasBoundedC3NormOnUnitCube_smul_sign hs hψ
  have hcurv₁ : k = 0 ∨ HasNonzeroGaussianCurvatureOnUnitCube k ψ₁ K :=
    hcurv.imp id (hasNonzeroGaussianCurvatureOnUnitCube_smul_sign hs)
  have hg_supp :
      IsHypersurfaceDecouplingSupported (hypersurfaceSeparableGraph η₁ ψ₁) δ A 𝓣 g := by
    intro c hc ζ hζ
    have hξ : L ζ + b ∈ tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) :=
      tsupport_fourier_schwartzFreqAffine_subset L b (f c) hζ
    have hmem := hsupp c hc hξ
    have hhor : hypersurfaceHorizProj (L ζ + b) = hypersurfaceHorizProj ζ := by
      ext i
      simp only [map_add, L, b, curveShearCLE_horiz, hypersurfaceHorizProj_apply,
        WithLp.ofLp_add, Pi.add_apply, Fin.snoc_castSucc, Pi.zero_apply, add_zero]
    have hlast : (L ζ + b) (Fin.last (k + 1)) =
        s * (ζ (Fin.last (k + 1)) + a₁ * ζ 0) + s * a₀ := by
      simp [L, b, curveShearCLE_last]
    rw [mem_hypersurfaceVerticalNbhd_iff, hhor] at hmem
    refine ⟨hmem.1, ?_⟩
    have hx0 : hypersurfaceHorizProj ζ 0 ∈ Set.Icc (-1 : ℝ) 1 :=
      mem_unitFreqCube_iff.mp hmem.1.1 0
    have hη_val : η (hypersurfaceHorizProj ζ 0) =
        s * (η₁ (hypersurfaceHorizProj ζ 0) + a₀ + a₁ * hypersurfaceHorizProj ζ 0) := by
      calc η (hypersurfaceHorizProj ζ 0)
          = (s * s) * η (hypersurfaceHorizProj ζ 0) := by rw [hs2, one_mul]
        _ = s * (s * η (hypersurfaceHorizProj ζ 0)) := by ring
        _ = s * (η₁ (hypersurfaceHorizProj ζ 0) + a₀ +
              a₁ * hypersurfaceHorizProj ζ 0) := by
              rw [hη_eq _ hx0]
    have hsub_eq : (L ζ + b) (Fin.last (k + 1)) -
          hypersurfaceSeparableGraph η ψ (hypersurfaceHorizProj ζ) =
        s * (ζ (Fin.last (k + 1)) -
          hypersurfaceSeparableGraph η₁ ψ₁ (hypersurfaceHorizProj ζ)) := by
      rw [hlast, hypersurfaceSeparableGraph_apply, hypersurfaceSeparableGraph_apply, hη_val]
      have hz0 : hypersurfaceHorizProj ζ 0 = ζ 0 := by
        rw [hypersurfaceHorizProj_apply, Fin.castSucc_zero]
      rw [hz0]
      change s * (ζ (Fin.last (k + 1)) + a₁ * ζ 0) + s * a₀ -
          (s * (η₁ (ζ 0) + a₀ + a₁ * ζ 0) +
            ψ (hypersurfaceTailProj (hypersurfaceHorizProj ζ))) =
        s * (ζ (Fin.last (k + 1)) -
          (η₁ (ζ 0) + s * ψ (hypersurfaceTailProj (hypersurfaceHorizProj ζ))))
      calc s * (ζ (Fin.last (k + 1)) + a₁ * ζ 0) + s * a₀ -
              (s * (η₁ (ζ 0) + a₀ + a₁ * ζ 0) +
                ψ (hypersurfaceTailProj (hypersurfaceHorizProj ζ)))
          = s * (ζ (Fin.last (k + 1)) - η₁ (ζ 0)) -
              (s * s) * ψ (hypersurfaceTailProj (hypersurfaceHorizProj ζ)) := by rw [hs2]; ring
        _ = s * (ζ (Fin.last (k + 1)) -
              (η₁ (ζ 0) + s * ψ (hypersurfaceTailProj (hypersurfaceHorizProj ζ)))) := by ring
    have habs := hmem.2
    rw [hsub_eq, abs_mul, hs_abs, one_mul] at habs
    exact habs
  exact hypersurfaceDecouplingBound_freqAffine L b f hp
    (hmain η₁ hη₁ ψ₁ hψ₁ hcurv₁ g hg_supp)

end ShearReduction

/-! ### Section 2: `K`-Free Pramanik–Seeger Decoupling for Near-Diagonal $C^3$ Phases -/

section PramanikSeeger

/-- Inner-fiber step of the Pramanik–Seeger induction: on a single `boxGrid (k + 1) N_ρ` fiber
`𝓣_b`, diagonalize `H(u₀)` at a support witness, rescale by `ρ = 2 √k A₀ N_ρ⁻¹` using
`sepRescaleCLE`, absorb the cubic Taylor remainder into `C_v_mod * r_sub^2`, snap to `r_sub`,
and invoke thick-cap model decoupling. -/
private lemma pramanik_seeger_inner_fiber {k : ℕ} (hk : 1 ≤ k)
    {ε p M c_eta A₀ B_mod : ℝ} (hp2 : 2 ≤ p)
    (hA₀ : 2 ≤ A₀) (hB_pos : 0 < B_mod)
    {δ : ℝ} (hδ0 : 0 < δ) {N_ρ : ℕ} (hN_pos : 0 < N_ρ)
    (hN_cube : ((N_ρ : ℝ)⁻¹) ^ 3 ≤ δ)
    (hr_sub_le : (N_ρ : ℝ) * Real.sqrt δ ≤ 1 / 2)
    (hmod : ∀ {r : ℝ}, 0 < r → r ≤ 1 →
      ∀ (η' : ℝ → ℝ), IsModelCurve η' M c_eta →
        ∀ (σ' : Fin k → ℝ), IsSignTuple σ' →
          ∀ (S : Finset (EuclideanSpace ℝ (Fin (k + 1)))),
            IsPartialCubeTiling (k + 1) r S →
            ∀ (g : EuclideanSpace ℝ (Fin (k + 1)) →
              𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
              (∀ q ∈ S, tsupport (𝓕 (g q : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
                hypersurfaceVerticalNbhd (modelPhase η' σ')
                  (max 1 ((A₀ + (1 / 16 : ℝ) * (Real.sqrt (k : ℝ) * A₀) ^ 3) /
                    (4 * (k : ℝ) * A₀ ^ 2)) * r ^ 2)
                  (hypersurfaceCube q (2 * r))) →
              HypersurfaceDecouplingBound S g p p
                (B_mod * r ^ (-(ε / 2)) *
                  r ^ (-((k + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p)))))
    {σ : Fin k → ℝ} (hσ : IsSignTuple σ)
    {η : ℝ → ℝ} (hη : IsModelCurve η M c_eta)
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ_conv : Convex ℝ Ω) (hΩ_u : UniqueDiffOn ℝ Ω)
    {ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ : ContDiffOn ℝ 3 ψ Ω)
    (hSymm : ∀ u ∈ Ω, (domainHessianMatrix Ω ψ u).IsSymm)
    (hD3 : ∀ u ∈ Ω, ‖iteratedFDerivWithin ℝ 3 ψ Ω u‖ ≤ 1 / 16)
    (hnear : ∀ u ∈ Ω, ‖u‖ ≤ 2 → ∀ v : EuclideanSpace ℝ (Fin k),
      ‖WithLp.toLp 2 ((domainHessianMatrix Ω ψ u - Matrix.diagonal σ) *ᵥ v.ofLp)‖ ≤
        (1 / 8 : ℝ) * ‖v‖)
    {𝓣 : Finset (EuclideanSpace ℝ (Fin (k + 1)))}
    (h𝓣 : IsPartialCubeTiling (k + 1) (Real.sqrt δ) 𝓣)
    {f : EuclideanSpace ℝ (Fin (k + 1)) → 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)}
    (hsupp : ∀ c ∈ 𝓣,
      ∀ ξ ∈ tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)),
        hypersurfaceHorizProj ξ ∈ hypersurfaceCube c (A₀ * Real.sqrt δ) ∧
        hypersurfaceTailProj (hypersurfaceHorizProj ξ) ∈ Ω ∧
        ‖hypersurfaceTailProj (hypersurfaceHorizProj ξ)‖ ≤ 2 ∧
        |ξ (Fin.last (k + 1)) - hypersurfaceSeparableGraph η ψ (hypersurfaceHorizProj ξ)| ≤
          A₀ * δ)
    (b : EuclideanSpace ℝ (Fin (k + 1))) :
    let r_sub : ℝ := (N_ρ : ℝ) * Real.sqrt δ
    let C_snap : ℝ := (4 * (k : ℝ) * A₀ + 2) ^ (k + 1)
    HypersurfaceDecouplingBound (𝓣.filter fun c ↦ boxGrid (k + 1) N_ρ c = b) f p p
      (B_mod * r_sub ^ (-(ε / 2)) *
        r_sub ^ (-((k + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p))) * C_snap) := by
  intro r_sub C_snap
  let 𝓣_b := 𝓣.filter fun c ↦ boxGrid (k + 1) N_ρ c = b
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrt_k_ge1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hk_ge1
  have hsqrt_k_pos : 0 < Real.sqrt (k : ℝ) := by linarith
  have hN_rpos : (0 : ℝ) < (N_ρ : ℝ) := Nat.cast_pos.mpr hN_pos
  have hA₀_pos : 0 < A₀ := by linarith
  have hp_pos : 0 < p := by linarith
  have hr_sub_pos : 0 < r_sub := mul_pos hN_rpos (Real.sqrt_pos.mpr hδ0)
  have hr_sub_le1 : r_sub ≤ 1 := hr_sub_le.trans (by norm_num)
  by_cases hempty :
      ∀ c ∈ 𝓣_b, tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) = ∅
  · exact hypersurfaceDecouplingBound_of_tsupport_empty 𝓣_b f p p _ hempty
  push Not at hempty
  obtain ⟨c_w, hc_w, hne_w⟩ := hempty
  obtain ⟨ξ_w, hξ_w⟩ := hne_w
  have hc_w_mem : c_w ∈ 𝓣 := (Finset.mem_filter.mp hc_w).1
  let x_w : EuclideanSpace ℝ (Fin (k + 1)) := hypersurfaceHorizProj ξ_w
  let u₀ : EuclideanSpace ℝ (Fin k) := hypersurfaceTailProj x_w
  have hw_info := hsupp c_w hc_w_mem ξ_w hξ_w
  have hu₀_Ω : u₀ ∈ Ω := hw_info.2.1
  have hu₀_norm : ‖u₀‖ ≤ 2 := hw_info.2.2.1
  -- All fiber centers and support points lie within A₀ * N_ρ⁻¹ of x_w in L∞
  have hc_b_dist : ∀ c ∈ 𝓣_b, ∀ i : Fin (k + 1), |c i - b i| ≤ (N_ρ : ℝ)⁻¹ / 2 :=
    fun c hc i ↦ by
      have hc𝓣 := (Finset.mem_filter.mp hc).1
      have hcb := (Finset.mem_filter.mp hc).2
      have hc2 : ∀ j : Fin (k + 1), |c j| ≤ 2 :=
        h𝓣.2.1 c hc𝓣 (by intro j; simp only [sub_self, abs_zero]; positivity)
      have hmem := mem_hypersurfaceCube_boxGrid hN_pos hc2
      rw [hcb, mem_hypersurfaceCube_iff] at hmem
      exact hmem i
  have hle_width : A₀ * Real.sqrt δ + (N_ρ : ℝ)⁻¹ ≤ A₀ * (N_ρ : ℝ)⁻¹ := by
    have hmul' : A₀ * ((N_ρ : ℝ) * Real.sqrt δ) + 1 ≤ A₀ := by
      have := mul_le_mul_of_nonneg_left hr_sub_le hA₀_pos.le
      linarith
    have := mul_le_mul_of_nonneg_right hmul' (inv_nonneg.mpr hN_rpos.le)
    have heq : (A₀ * ((N_ρ : ℝ) * Real.sqrt δ) + 1) * (N_ρ : ℝ)⁻¹ =
        A₀ * Real.sqrt δ + (N_ρ : ℝ)⁻¹ := by
      field_simp [hN_rpos.ne']
    linarith
  have hxw_b_dist : ∀ i : Fin (k + 1), |x_w i - b i| ≤ A₀ * (N_ρ : ℝ)⁻¹ / 2 :=
    fun i ↦ by
      have h1 := mem_hypersurfaceCube_iff.mp hw_info.1 i
      have h2 := hc_b_dist c_w hc_w i
      have htri : |x_w i - b i| ≤ |x_w i - c_w i| + |c_w i - b i| := by
        calc |x_w i - b i| = |(x_w i - c_w i) + (c_w i - b i)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
      linarith
  have hc_xw_dist :
      ∀ c ∈ 𝓣_b, ∀ i : Fin (k + 1), |c i - x_w i| ≤ A₀ * (N_ρ : ℝ)⁻¹ :=
    fun c hc i ↦ by
      have h1 := hc_b_dist c hc i
      have h2 := hxw_b_dist i
      have htri : |c i - x_w i| ≤ |c i - b i| + |x_w i - b i| := by
        calc |c i - x_w i| = |(c i - b i) + (b i - x_w i)| := by congr 1; ring
          _ ≤ |c i - b i| + |b i - x_w i| := abs_add_le _ _
          _ = |c i - b i| + |x_w i - b i| := by rw [abs_sub_comm (b i) (x_w i)]
      have h1' : (N_ρ : ℝ)⁻¹ / 2 ≤ A₀ * (N_ρ : ℝ)⁻¹ / 2 := by
        have : (1 : ℝ) ≤ A₀ := by linarith
        have := mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hN_rpos.le)
        linarith
      linarith
  have hx_xw_dist :
      ∀ c ∈ 𝓣_b, ∀ ξ ∈ tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)),
        ∀ i : Fin (k + 1), |hypersurfaceHorizProj ξ i - x_w i| ≤ A₀ * (N_ρ : ℝ)⁻¹ :=
    fun c hc ξ hξ i ↦ by
      have hc𝓣 := (Finset.mem_filter.mp hc).1
      have h1 := mem_hypersurfaceCube_iff.mp (hsupp c hc𝓣 ξ hξ).1 i
      have h2 := hc_b_dist c hc i
      have h3 := hxw_b_dist i
      have hxb : |hypersurfaceHorizProj ξ i - b i| ≤ A₀ * (N_ρ : ℝ)⁻¹ / 2 := by
        have htri : |hypersurfaceHorizProj ξ i - b i| ≤
            |hypersurfaceHorizProj ξ i - c i| + |c i - b i| := by
          calc |hypersurfaceHorizProj ξ i - b i|
              = |(hypersurfaceHorizProj ξ i - c i) + (c i - b i)| := by congr 1; ring
            _ ≤ _ := abs_add_le _ _
        linarith
      calc |hypersurfaceHorizProj ξ i - x_w i|
          = |(hypersurfaceHorizProj ξ i - b i) + (b i - x_w i)| := by congr 1; ring
        _ ≤ |hypersurfaceHorizProj ξ i - b i| + |b i - x_w i| := abs_add_le _ _
        _ = |hypersurfaceHorizProj ξ i - b i| + |x_w i - b i| := by rw [abs_sub_comm (b i) (x_w i)]
        _ ≤ A₀ * (N_ρ : ℝ)⁻¹ / 2 + A₀ * (N_ρ : ℝ)⁻¹ / 2 := add_le_add hxb h3
        _ = A₀ * (N_ρ : ℝ)⁻¹ := by ring
  -- Diagonalize H(u₀) using exists_spectral_diag_of_near_diag
  obtain ⟨T, σ₀, hσ₀, hT_norm, hTinv_norm, hT_diag⟩ :=
    exists_spectral_diag_of_near_diag (hSymm u₀ hu₀_Ω) hσ (hnear u₀ hu₀_Ω hu₀_norm)
  -- Rescaling map sepRescaleCLE at radius ρ = 2 √k A₀ N_ρ⁻¹
  let ρ : ℝ := 2 * Real.sqrt (k : ℝ) * A₀ * (N_ρ : ℝ)⁻¹
  have hρ_pos : 0 < ρ := by positivity
  let g₀ : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := fderivWithin ℝ ψ Ω u₀
  let L_in := sepRescaleCLE T (deriv η (x_w 0)) g₀ hρ_pos.ne'
  let b_in := graphPoint (hypersurfaceSeparableGraph η ψ) x_w
  let η_in := parabolicRescaleCurve η (x_w 0) ρ
  have hη_in : IsModelCurve η_in M c_eta := parabolicRescaleCurve_isModelCurve hη (x_w 0) hρ_pos
  let c_res : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) :=
    fun c ↦ (sepRescaleHorizCLE T hρ_pos.ne').symm (c - x_w)
  let π_snap : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) :=
    fun c ↦ snapGrid r_sub (c_res c)
  -- Every rescaled center c_res c lies in [-1, 1]^{k + 1}
  have hc_res_unit : ∀ c ∈ 𝓣_b, ∀ i : Fin (k + 1), |c_res c i| ≤ 1 := fun c hc i ↦ by
    refine Fin.cases ?_ ?_ i
    · simp only [c_res, sepRescaleHorizCLE_symm_zero, WithLp.ofLp_sub, Pi.sub_apply, abs_mul,
        abs_inv, abs_of_pos hρ_pos]
      have h0 := hc_xw_dist c hc 0
      calc ρ⁻¹ * |c 0 - x_w 0|
          ≤ ρ⁻¹ * (A₀ * (N_ρ : ℝ)⁻¹) := mul_le_mul_of_nonneg_left h0 (by positivity)
        _ = (2 * Real.sqrt (k : ℝ))⁻¹ := by
            dsimp only [ρ]; field_simp [hsqrt_k_pos.ne', hA₀_pos.ne', hN_rpos.ne']
        _ ≤ 1 := by
            rw [inv_le_one_iff₀]; right; linarith
    · intro j
      have htail : ‖hypersurfaceTailProj (c_res c)‖ ≤ 1 := by
        rw [show hypersurfaceTailProj (c_res c) =
              ρ⁻¹ • T.symm (hypersurfaceTailProj (c - x_w)) from
                sepRescaleHorizCLE_symm_tail _ _ _,
          norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ_pos]
        have hsub_norm : ‖hypersurfaceTailProj (c - x_w)‖ ≤
            Real.sqrt (k : ℝ) * (A₀ * (N_ρ : ℝ)⁻¹) :=
          norm_le_sqrt_card_mul_of_abs_le (by positivity) fun l ↦ hc_xw_dist c hc l.succ
        calc ρ⁻¹ * ‖T.symm (hypersurfaceTailProj (c - x_w))‖
            ≤ ρ⁻¹ * (2 * ‖hypersurfaceTailProj (c - x_w)‖) :=
              mul_le_mul_of_nonneg_left (hTinv_norm _) (by positivity)
          _ ≤ ρ⁻¹ * (2 * (Real.sqrt (k : ℝ) * (A₀ * (N_ρ : ℝ)⁻¹))) := by gcongr
          _ = 1 := by
              dsimp only [ρ]; field_simp [hsqrt_k_pos.ne', hA₀_pos.ne', hN_rpos.ne']
      have hcoord : |c_res c j.succ| ≤ ‖hypersurfaceTailProj (c_res c)‖ := by
        rw [← hypersurfaceTailProj_apply]
        exact PiLp.norm_apply_le (hypersurfaceTailProj (c_res c)) j
      exact hcoord.trans htail
  let S_snap : Finset (EuclideanSpace ℝ (Fin (k + 1))) := 𝓣_b.image π_snap
  have hS_snap : IsPartialCubeTiling (k + 1) r_sub S_snap := by
    have hImg : S_snap = (𝓣_b.image c_res).image (snapGrid r_sub) := by
      ext q; simp [S_snap, π_snap]
    rw [hImg]
    refine isPartialCubeTiling_image_snapGrid hr_sub_pos hr_sub_le1 (𝓣_b.image c_res) ?_
    intro u hu i
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hu
    exact hc_res_unit c hc i
  -- Apply frequency affine transform L_in, b_in
  let g_piece := fun c ↦ sepSchFreqAff L_in b_in (f c)
  have hbound_g : HypersurfaceDecouplingBound 𝓣_b g_piece p p
      (B_mod * r_sub ^ (-(ε / 2)) *
        r_sub ^ (-((k + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p))) * C_snap) := by
    refine hypersurfaceDecouplingBound_repartition S_snap 𝓣_b π_snap
      (fun c hc ↦ Finset.mem_image_of_mem π_snap hc) g_piece hp_pos (by positivity) ?_ ?_
    · -- Outer decoupling on S_snap via thick-cap model decoupling
      refine hmod hr_sub_pos hr_sub_le1 η_in hη_in σ₀ hσ₀ S_snap hS_snap _ ?_
      intro q hq ζ hζ
      obtain ⟨c, hc_fib, hζc⟩ := Set.mem_iUnion₂.mp (tsupp_four_sepSum_sub _ _ hζ)
      have hc_b : c ∈ 𝓣_b := (Finset.mem_filter.mp hc_fib).1
      have hc_q : π_snap c = q := (Finset.mem_filter.mp hc_fib).2
      have hc𝓣 : c ∈ 𝓣 := (Finset.mem_filter.mp hc_b).1
      have hξ_mem :
          L_in ζ + b_in ∈ tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) :=
        tsupport_fourier_schwartzFreqAffine_subset L_in b_in (f c) hζc
      let ξ := L_in ζ + b_in
      let x := hypersurfaceHorizProj ξ
      let y := hypersurfaceHorizProj ζ
      let u := hypersurfaceTailProj x
      let v := hypersurfaceTailProj y
      have hinfo := hsupp c hc𝓣 ξ hξ_mem
      have hx_eq : x = sepRescaleHorizCLE T hρ_pos.ne' y + x_w := by
        ext i
        simp only [x, ξ, L_in, b_in, y, map_add, sepRescaleCLE_horiz, hypersurfaceHorizProj_apply,
          WithLp.ofLp_add, Pi.add_apply, graphPoint_castSucc]
      have hy_eq : y = (sepRescaleHorizCLE T hρ_pos.ne').symm (x - x_w) := by
        rw [hx_eq, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
      have hu_eq : u = u₀ + ρ • T v := by
        change hypersurfaceTailProj x = hypersurfaceTailProj x_w + ρ • T (hypersurfaceTailProj y)
        rw [hx_eq, map_add, sepRescaleHorizCLE_tail, add_comm]
      -- Horizontal localization: y ∈ hypersurfaceCube q (2 * r_sub)
      have hhor_loc : y ∈ hypersurfaceCube q (2 * r_sub) := by
        rw [mem_hypersurfaceCube_iff]
        intro i
        have hsnap : |c_res c i - q i| ≤ r_sub / 2 := by
          rw [← hc_q]
          exact mem_hypersurfaceCube_iff.mp (mem_hypersurfaceCube_snapGrid hr_sub_pos (c_res c)) i
        have hy_c_eq : y - c_res c = (sepRescaleHorizCLE T hρ_pos.ne').symm (x - c) := by
          rw [hy_eq, ← map_sub]
          congr 1; abel
        have hyc : |y i - c_res c i| ≤ r_sub / 2 := by
          change |(y - c_res c) i| ≤ r_sub / 2
          rw [hy_c_eq]
          refine Fin.cases ?_ ?_ i
          · simp only [sepRescaleHorizCLE_symm_zero, WithLp.ofLp_sub, Pi.sub_apply, abs_mul,
              abs_inv, abs_of_pos hρ_pos]
            have h0 := mem_hypersurfaceCube_iff.mp hinfo.1 0
            calc ρ⁻¹ * |x 0 - c 0|
                ≤ ρ⁻¹ * (A₀ * Real.sqrt δ / 2) :=
                  mul_le_mul_of_nonneg_left h0 (by positivity)
              _ = r_sub / (4 * Real.sqrt (k : ℝ)) := by
                  dsimp only [ρ, r_sub]
                  field_simp [hsqrt_k_pos.ne', hA₀_pos.ne', hN_rpos.ne']
                  ring
              _ ≤ r_sub / 2 := by
                  have h4 : (2 : ℝ) ≤ 4 * Real.sqrt (k : ℝ) := by linarith
                  exact div_le_div_of_nonneg_left hr_sub_pos.le (by positivity) h4
          · intro j
            have htail_le : ‖hypersurfaceTailProj
                ((sepRescaleHorizCLE T hρ_pos.ne').symm (x - c))‖ ≤ r_sub / 2 := by
              rw [sepRescaleHorizCLE_symm_tail, norm_smul, Real.norm_eq_abs, abs_inv,
                abs_of_pos hρ_pos]
              have hxc_norm : ‖hypersurfaceTailProj (x - c)‖ ≤
                  Real.sqrt (k : ℝ) * (A₀ * Real.sqrt δ / 2) :=
                norm_le_sqrt_card_mul_of_abs_le (by positivity) fun l ↦
                  mem_hypersurfaceCube_iff.mp hinfo.1 l.succ
              calc ρ⁻¹ * ‖T.symm (hypersurfaceTailProj (x - c))‖
                  ≤ ρ⁻¹ * (2 * ‖hypersurfaceTailProj (x - c)‖) :=
                    mul_le_mul_of_nonneg_left (hTinv_norm _) (by positivity)
                _ ≤ ρ⁻¹ * (2 * (Real.sqrt (k : ℝ) * (A₀ * Real.sqrt δ / 2))) := by gcongr
                _ = r_sub / 2 := by
                    dsimp only [ρ, r_sub]
                    field_simp [hsqrt_k_pos.ne', hA₀_pos.ne', hN_rpos.ne']
            have hcoord : |((sepRescaleHorizCLE T hρ_pos.ne').symm (x - c)) j.succ| ≤
                ‖hypersurfaceTailProj ((sepRescaleHorizCLE T hρ_pos.ne').symm (x - c))‖ := by
              rw [← hypersurfaceTailProj_apply]
              exact PiLp.norm_apply_le (hypersurfaceTailProj
                ((sepRescaleHorizCLE T hρ_pos.ne').symm (x - c))) j
            exact hcoord.trans htail_le
        calc |y i - q i| = |(y i - c_res c i) + (c_res c i - q i)| := by congr 1; ring
          _ ≤ |y i - c_res c i| + |c_res c i - q i| := abs_add_le _ _
          _ ≤ r_sub / 2 + r_sub / 2 := add_le_add hyc hsnap
          _ = 2 * r_sub / 2 := by ring
      -- Vertical localization via sepRescaleCLE_vertical_sub + third_order_taylor_on_convex
      have hvert_loc : |ζ (Fin.last (k + 1)) - modelPhase η_in σ₀ y| ≤
          max 1 ((A₀ + (1 / 16 : ℝ) * (Real.sqrt (k : ℝ) * A₀) ^ 3) /
            (4 * (k : ℝ) * A₀ ^ 2)) * r_sub ^ 2 := by
        have hv_sub := sepRescaleCLE_vertical_sub η ψ x_w T g₀ hρ_pos ζ
        dsimp only at hv_sub
        have hu_Ω : u ∈ Ω := hinfo.2.1
        have htay := (third_order_taylor_on_convex hΩ_conv hΩ_u hψ (by positivity) hD3
          hu₀_Ω hu_Ω (hSymm u₀ hu₀_Ω)).2
        have hquad_eq : ⟪u - u₀, WithLp.toLp 2
            (domainHessianMatrix Ω ψ u₀ *ᵥ (u - u₀).ofLp)⟫ =
            ρ ^ 2 * ∑ j : Fin k, σ₀ j * v j ^ 2 := by
          have hsub : u - u₀ = ρ • T v := by rw [hu_eq, add_sub_cancel_left]
          rw [hsub]
          have hmul : WithLp.toLp 2 (domainHessianMatrix Ω ψ u₀ *ᵥ (ρ • T v).ofLp) =
              ρ • WithLp.toLp 2 (domainHessianMatrix Ω ψ u₀ *ᵥ (T v).ofLp) := by
            ext l; simp [WithLp.ofLp_smul, Matrix.mulVec_smul]
          rw [hmul, inner_smul_left, inner_smul_right, conj_trivial, hT_diag v v]
          have hsum_sq : ∑ j : Fin k, σ₀ j * v j * v j = ∑ j : Fin k, σ₀ j * v j ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ by rw [sq, mul_assoc]
          rw [hsum_sq, ← mul_assoc, ← sq]
        have hdiff_id : ρ ^ 2 * (ζ (Fin.last (k + 1)) - modelPhase η_in σ₀ y) =
            (ξ (Fin.last (k + 1)) - hypersurfaceSeparableGraph η ψ x) +
              (ψ u - ψ u₀ - g₀ (u - u₀) -
                (1 / 2 : ℝ) * ⟪u - u₀, WithLp.toLp 2
                  (domainHessianMatrix Ω ψ u₀ *ᵥ (u - u₀).ofLp)⟫) := by
          have h1 : ξ (Fin.last (k + 1)) - hypersurfaceSeparableGraph η ψ x =
              ρ ^ 2 * (ζ (Fin.last (k + 1)) -
                (η_in (y 0) + (ρ ^ 2)⁻¹ * (ψ u - ψ u₀ - g₀ (u - u₀)))) := by
            conv_rhs at hv_sub => rw [hypersurfaceSeparableGraph_apply]
            conv_rhs => rw [hu_eq, add_sub_cancel_left]
            exact hv_sub
          rw [h1, hquad_eq, modelPhase_apply]
          have hsum_v :
              ∑ j : Fin k, σ₀ j * v j ^ 2 = ∑ j : Fin k, σ₀ j * y j.succ ^ 2 := rfl
          rw [hsum_v]
          have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ_pos.ne'
          field_simp [hρ2]
          ring
        have hu_dist : ‖u - u₀‖ ≤ Real.sqrt (k : ℝ) * A₀ * (N_ρ : ℝ)⁻¹ := by
          rw [mul_assoc]
          exact norm_le_sqrt_card_mul_of_abs_le (by positivity) fun l ↦
            hx_xw_dist c hc_b ξ hξ_mem l.succ
        have htay_le : |ψ u - ψ u₀ - g₀ (u - u₀) -
            (1 / 2 : ℝ) * ⟪u - u₀, WithLp.toLp 2
              (domainHessianMatrix Ω ψ u₀ *ᵥ (u - u₀).ofLp)⟫| ≤
            (1 / 16 : ℝ) * (Real.sqrt (k : ℝ) * A₀) ^ 3 * δ := by
          calc _ ≤ (1 / 16 : ℝ) * ‖u - u₀‖ ^ 3 := htay
            _ ≤ (1 / 16 : ℝ) * (Real.sqrt (k : ℝ) * A₀ * (N_ρ : ℝ)⁻¹) ^ 3 := by gcongr
            _ = (1 / 16 : ℝ) * (Real.sqrt (k : ℝ) * A₀) ^ 3 *
                  ((N_ρ : ℝ)⁻¹) ^ 3 := by ring
            _ ≤ (1 / 16 : ℝ) * (Real.sqrt (k : ℝ) * A₀) ^ 3 * δ := by gcongr
        have hρ2_eq : ρ ^ 2 = 4 * (k : ℝ) * A₀ ^ 2 * ((N_ρ : ℝ)⁻¹) ^ 2 := by
          dsimp only [ρ]
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hk_pos.le]
          ring
        have hδ_div : δ / ρ ^ 2 = r_sub ^ 2 / (4 * (k : ℝ) * A₀ ^ 2) := by
          rw [hρ2_eq]
          dsimp only [r_sub]
          rw [mul_pow, Real.sq_sqrt hδ0.le]
          field_simp [hk_pos.ne', hA₀_pos.ne', hN_rpos.ne']
        have htot : ρ ^ 2 * |ζ (Fin.last (k + 1)) - modelPhase η_in σ₀ y| ≤
            (A₀ + (1 / 16 : ℝ) * (Real.sqrt (k : ℝ) * A₀) ^ 3) * δ := by
          rw [← abs_of_pos (pow_pos hρ_pos 2), ← abs_mul, hdiff_id]
          calc _ ≤ |ξ (Fin.last (k + 1)) - hypersurfaceSeparableGraph η ψ x| +
                |ψ u - ψ u₀ - g₀ (u - u₀) - (1 / 2 : ℝ) * ⟪u - u₀, WithLp.toLp 2
                  (domainHessianMatrix Ω ψ u₀ *ᵥ (u - u₀).ofLp)⟫| := abs_add_le _ _
            _ ≤ A₀ * δ + (1 / 16 : ℝ) * (Real.sqrt (k : ℝ) * A₀) ^ 3 * δ :=
                add_le_add hinfo.2.2.2 htay_le
            _ = (A₀ + (1 / 16 : ℝ) * (Real.sqrt (k : ℝ) * A₀) ^ 3) * δ := by ring
        have hdiv : |ζ (Fin.last (k + 1)) - modelPhase η_in σ₀ y| ≤
            ((A₀ + (1 / 16 : ℝ) * (Real.sqrt (k : ℝ) * A₀) ^ 3) /
              (4 * (k : ℝ) * A₀ ^ 2)) * r_sub ^ 2 := by
          rw [← le_div_iff₀' (pow_pos hρ_pos 2)] at htot
          have hrew : (A₀ + (1 / 16 : ℝ) * (Real.sqrt (k : ℝ) * A₀) ^ 3) * δ / ρ ^ 2 =
              ((A₀ + (1 / 16 : ℝ) * (Real.sqrt (k : ℝ) * A₀) ^ 3) /
                (4 * (k : ℝ) * A₀ ^ 2)) * r_sub ^ 2 := by
            rw [mul_div_assoc, hδ_div]; ring
          exact htot.trans_eq hrew
        exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
      exact ⟨hhor_loc, hvert_loc⟩
    · -- Inner snapping fiber bound via trivial Hölder + volume packing
      intro q _
      let fib := 𝓣_b.filter fun c ↦ π_snap c = q
      have hfib_card : (fib.card : ℝ) ≤ C_snap := by
        let c_q : EuclideanSpace ℝ (Fin (k + 1)) := x_w + sepRescaleHorizCLE T hρ_pos.ne' q
        have hpack := h𝓣.card_filter_inter_cube_le (A := 1)
          (R := 4 * (k : ℝ) * A₀ * Real.sqrt δ)
          zero_le_one (by positivity) c_q fib
          (fun c hc ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1) ?_
        · have hrhs : ((4 * (k : ℝ) * A₀ * Real.sqrt δ + (1 + 1) * Real.sqrt δ) /
              Real.sqrt δ) ^ (k + 1) = C_snap := by
            dsimp only [C_snap]
            congr 1
            field_simp [(Real.sqrt_pos.mpr hδ0).ne']
            ring
          exact hpack.trans_eq hrhs
        · intro c hc
          have hc_q : π_snap c = q := (Finset.mem_filter.mp hc).2
          refine ⟨c, ?_, ?_⟩
          · rw [mem_hypersurfaceCube_iff]; intro i; simp only [sub_self, abs_zero]; positivity
          · rw [mem_hypersurfaceCube_iff]
            have hdiff_eq : c - c_q = sepRescaleHorizCLE T hρ_pos.ne' (c_res c - q) := by
              dsimp only [c_q, c_res]
              rw [map_sub, ContinuousLinearEquiv.apply_symm_apply]; abel
            have hsnap : ∀ l : Fin (k + 1), |c_res c l - q l| ≤ r_sub / 2 := fun l ↦ by
              rw [← hc_q]
              exact mem_hypersurfaceCube_iff.mp
                (mem_hypersurfaceCube_snapGrid hr_sub_pos (c_res c)) l
            intro i
            change |(c - c_q) i| ≤ 4 * (k : ℝ) * A₀ * Real.sqrt δ / 2
            rw [hdiff_eq]
            refine Fin.cases ?_ ?_ i
            · simp only [sepRescaleHorizCLE_zero, abs_mul, abs_of_pos hρ_pos]
              have h0 := hsnap 0
              calc ρ * |c_res c 0 - q 0|
                  ≤ ρ * (r_sub / 2) := mul_le_mul_of_nonneg_left h0 hρ_pos.le
                _ = Real.sqrt (k : ℝ) * A₀ * Real.sqrt δ := by
                    dsimp only [ρ, r_sub]; field_simp [hN_rpos.ne']
                _ ≤ 2 * (k : ℝ) * A₀ * Real.sqrt δ := by
                    have hsk : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
                      have hsq : Real.sqrt (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
                        rw [Real.sq_sqrt hk_pos.le, sq]
                        exact le_mul_of_one_le_right hk_pos.le hk_ge1
                      exact le_of_sq_le_sq hsq hk_pos.le
                    have h1 : Real.sqrt (k : ℝ) ≤ 2 * (k : ℝ) := by linarith
                    have := mul_le_mul_of_nonneg_right h1
                      (by positivity : 0 ≤ A₀ * Real.sqrt δ)
                    linarith
                _ = 4 * (k : ℝ) * A₀ * Real.sqrt δ / 2 := by ring
            · intro j
              have htail : ‖hypersurfaceTailProj
                  (sepRescaleHorizCLE T hρ_pos.ne' (c_res c - q))‖ ≤
                  2 * (k : ℝ) * A₀ * Real.sqrt δ := by
                rw [sepRescaleHorizCLE_tail, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
                have hq_norm : ‖hypersurfaceTailProj (c_res c - q)‖ ≤
                    Real.sqrt (k : ℝ) * (r_sub / 2) :=
                  norm_le_sqrt_card_mul_of_abs_le (by positivity) fun l ↦ hsnap l.succ
                calc ρ * ‖T (hypersurfaceTailProj (c_res c - q))‖
                    ≤ ρ * (2 * ‖hypersurfaceTailProj (c_res c - q)‖) :=
                      mul_le_mul_of_nonneg_left (hT_norm _) hρ_pos.le
                  _ ≤ ρ * (2 * (Real.sqrt (k : ℝ) * (r_sub / 2))) := by gcongr
                  _ = 2 * (k : ℝ) * A₀ * Real.sqrt δ := by
                      dsimp only [ρ, r_sub]
                      have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
                        Real.mul_self_sqrt hk_pos.le
                      calc 2 * Real.sqrt (k : ℝ) * A₀ * (N_ρ : ℝ)⁻¹ *
                              (2 * (Real.sqrt (k : ℝ) * ((N_ρ : ℝ) * Real.sqrt δ / 2)))
                          = 2 * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) * A₀ *
                              ((N_ρ : ℝ)⁻¹ * (N_ρ : ℝ)) * Real.sqrt δ := by ring
                        _ = 2 * (k : ℝ) * A₀ * Real.sqrt δ := by
                              rw [hsq, inv_mul_cancel₀ hN_rpos.ne', mul_one]
              have hcoord : |(sepRescaleHorizCLE T hρ_pos.ne' (c_res c - q)) j.succ| ≤
                  ‖hypersurfaceTailProj (sepRescaleHorizCLE T hρ_pos.ne' (c_res c - q))‖ := by
                rw [← hypersurfaceTailProj_apply]
                exact PiLp.norm_apply_le (hypersurfaceTailProj
                  (sepRescaleHorizCLE T hρ_pos.ne' (c_res c - q))) j
              exact hcoord.trans (htail.trans_eq (by ring))
      have hC_snap_ge1 : (1 : ℝ) ≤ C_snap :=
        one_le_pow₀ (by linarith [mul_nonneg hk_pos.le hA₀_pos.le])
      refine (hypersurfaceDecouplingBound_trivial fib g_piece (by linarith)).mono_const ?_
      have hexp_nn : 0 ≤ 1 - 1 / p := by
        rw [sub_nonneg, div_le_one hp_pos]; linarith
      have hexp_le1 : 1 - 1 / p ≤ 1 := by
        have : 0 ≤ 1 / p := by positivity
        linarith
      calc (fib.card : ℝ) ^ (1 - 1 / p)
          ≤ C_snap ^ (1 - 1 / p) := Real.rpow_le_rpow (Nat.cast_nonneg _) hfib_card hexp_nn
        _ ≤ C_snap ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC_snap_ge1 hexp_le1
        _ = C_snap := Real.rpow_one C_snap
  exact hypersurfaceDecouplingBound_freqAffine L_in b_in f hp_pos hbound_g

/-- **`K`-free Pramanik–Seeger decoupling** for $k \ge 1$ and $C^3(\Omega)$ phases on convex
`UniqueDiffOn` domains whose Hessian is $1/8$-close to a constant sign diagonal matrix on
$\Omega \cap \overline{B}(0, 2)$ and whose third derivative has norm at most $1/16$. -/
theorem pramanik_seeger_decoupling {k : ℕ} (hk : 1 ≤ k)
    {ε p M c_eta A₀ : ℝ} (hε : 0 < ε) (hp2 : 2 ≤ p) (hp_hi : p ≤ critExp k)
    (hM : 0 ≤ M) (hc : 0 < c_eta) (hA₀ : 2 ≤ A₀) :
    ∃ C_ps : ℝ, 0 < C_ps ∧
      ∀ (δ : ℝ), 0 < δ → δ < 1 →
        ∀ (σ : Fin k → ℝ), IsSignTuple σ →
        ∀ (η : ℝ → ℝ), IsModelCurve η M c_eta →
        ∀ (Ω : Set (EuclideanSpace ℝ (Fin k))), Convex ℝ Ω → UniqueDiffOn ℝ Ω →
        ∀ (ψ : EuclideanSpace ℝ (Fin k) → ℝ), ContDiffOn ℝ 3 ψ Ω →
          (∀ u ∈ Ω, (domainHessianMatrix Ω ψ u).IsSymm) →
          (∀ u ∈ Ω, ‖iteratedFDerivWithin ℝ 3 ψ Ω u‖ ≤ 1 / 16) →
          (∀ u ∈ Ω, ‖u‖ ≤ 2 → ∀ v : EuclideanSpace ℝ (Fin k),
            ‖WithLp.toLp 2 ((domainHessianMatrix Ω ψ u - Matrix.diagonal σ) *ᵥ v.ofLp)‖ ≤
              (1 / 8 : ℝ) * ‖v‖) →
        ∀ (𝓣 : Finset (EuclideanSpace ℝ (Fin (k + 1)))),
          IsPartialCubeTiling (k + 1) (Real.sqrt δ) 𝓣 →
        ∀ (f : EuclideanSpace ℝ (Fin (k + 1)) → 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
          (∀ c ∈ 𝓣,
            ∀ ξ ∈ tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)),
              hypersurfaceHorizProj ξ ∈ hypersurfaceCube c (A₀ * Real.sqrt δ) ∧
              hypersurfaceTailProj (hypersurfaceHorizProj ξ) ∈ Ω ∧
              ‖hypersurfaceTailProj (hypersurfaceHorizProj ξ)‖ ≤ 2 ∧
              |ξ (Fin.last (k + 1)) -
                hypersurfaceSeparableGraph η ψ (hypersurfaceHorizProj ξ)| ≤ A₀ * δ) →
          HypersurfaceDecouplingBound 𝓣 f p p
            (C_ps * δ ^ (-ε) * modelDecouplingScale k p δ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hA₀_pos : 0 < A₀ := by linarith
  have hp_pos : 0 < p := by linarith
  let C_v_mod : ℝ := max 1
    ((A₀ + (1 / 16 : ℝ) * (Real.sqrt (k : ℝ) * A₀) ^ 3) / (4 * (k : ℝ) * A₀ ^ 2))
  have hCv_ge1 : (1 : ℝ) ≤ C_v_mod := le_max_left 1 _
  obtain ⟨B_mod, hB_pos, hmod_all⟩ := modelDecouplingProp_le_critExp_thick
    (modelDecoupling_critical k) (half_pos hε) hM hc (by norm_num : (1 : ℝ) ≤ 2) hCv_ge1
  let C_snap : ℝ := (4 * (k : ℝ) * A₀ + 2) ^ (k + 1)
  have hC_snap_pos : 0 < C_snap := by positivity
  let K_abs : ℝ := 2 * B_mod * C_snap * (2 : ℝ) ^ ((3 / 2 : ℝ) * ε)
  have hK_abs_pos : 0 < K_abs := by positivity
  let δ_min : ℝ := min (1 / 4096 : ℝ) (K_abs⁻¹ ^ (4 / ε))
  have hδ_min_pos : 0 < δ_min :=
    lt_min (by norm_num) (Real.rpow_pos_of_pos (inv_pos.mpr hK_abs_pos) _)
  let C_ps : ℝ := (4 / Real.sqrt δ_min) ^ (k + 1)
  have hC_ps_pos : 0 < C_ps := by positivity
  refine ⟨C_ps, hC_ps_pos, ?_⟩
  -- Prove by induction on n : ℕ for all δ ≥ (1 / 2) ^ n
  suffices hind : ∀ n : ℕ, ∀ (δ : ℝ), (1 / 2 : ℝ) ^ n ≤ δ → 0 < δ → δ < 1 →
      ∀ (σ : Fin k → ℝ), IsSignTuple σ →
      ∀ (η : ℝ → ℝ), IsModelCurve η M c_eta →
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin k))), Convex ℝ Ω → UniqueDiffOn ℝ Ω →
      ∀ (ψ : EuclideanSpace ℝ (Fin k) → ℝ), ContDiffOn ℝ 3 ψ Ω →
        (∀ u ∈ Ω, (domainHessianMatrix Ω ψ u).IsSymm) →
        (∀ u ∈ Ω, ‖iteratedFDerivWithin ℝ 3 ψ Ω u‖ ≤ 1 / 16) →
        (∀ u ∈ Ω, ‖u‖ ≤ 2 → ∀ v : EuclideanSpace ℝ (Fin k),
          ‖WithLp.toLp 2 ((domainHessianMatrix Ω ψ u - Matrix.diagonal σ) *ᵥ v.ofLp)‖ ≤
            (1 / 8 : ℝ) * ‖v‖) →
      ∀ (𝓣 : Finset (EuclideanSpace ℝ (Fin (k + 1)))),
        IsPartialCubeTiling (k + 1) (Real.sqrt δ) 𝓣 →
      ∀ (f : EuclideanSpace ℝ (Fin (k + 1)) → 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
        (∀ c ∈ 𝓣,
          ∀ ξ ∈ tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)),
            hypersurfaceHorizProj ξ ∈ hypersurfaceCube c (A₀ * Real.sqrt δ) ∧
            hypersurfaceTailProj (hypersurfaceHorizProj ξ) ∈ Ω ∧
            ‖hypersurfaceTailProj (hypersurfaceHorizProj ξ)‖ ≤ 2 ∧
            |ξ (Fin.last (k + 1)) -
              hypersurfaceSeparableGraph η ψ (hypersurfaceHorizProj ξ)| ≤ A₀ * δ) →
        HypersurfaceDecouplingBound 𝓣 f p p (C_ps * δ ^ (-ε) * modelDecouplingScale k p δ) by
    intro δ hδ0 hδ1
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ0 (by norm_num : (1 / 2 : ℝ) < 1)
    exact hind n δ hn.le hδ0 hδ1
  intro n
  induction n with
  | zero =>
    intro δ hge _ hδ1
    simp at hge
    linarith
  | succ n ih =>
    intro δ hge hδ0 hδ1 σ hσ η hη Ω hΩ_conv hΩ_u ψ hψ hSymm hD3 hnear 𝓣 h𝓣 f hsupp
    have hE_nn : 0 ≤ (k + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p) := by
      have h1 : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      exact mul_nonneg (by positivity) (by linarith)
    -- Base regime: δ_min ≤ δ < 1 (trivial Hölder)
    by_cases hsmall : δ_min ≤ δ
    · refine (hypersurfaceDecouplingBound_trivial 𝓣 f (by linarith)).mono_const ?_
      have hcard_le : (𝓣.card : ℝ) ≤ C_ps := by
        calc (𝓣.card : ℝ) ≤ (4 / Real.sqrt δ) ^ (k + 1) := h𝓣.card_le_four_div_pow
          _ ≤ (4 / Real.sqrt δ_min) ^ (k + 1) := by gcongr
      have hC_ps_ge1 : (1 : ℝ) ≤ C_ps := by
        have h1 : Real.sqrt δ_min ≤ 1 := by
          have : δ_min ≤ 1 := (min_le_left _ _).trans (by norm_num)
          exact Real.sqrt_le_one.mpr this
        have h4 : (1 : ℝ) ≤ 4 / Real.sqrt δ_min := by
          rw [one_le_div (Real.sqrt_pos.mpr hδ_min_pos)]; linarith
        exact one_le_pow₀ h4
      have hexp_nn : 0 ≤ 1 - 1 / p := by
        rw [sub_nonneg, div_le_one hp_pos]; linarith
      have hexp_le1 : 1 - 1 / p ≤ 1 := by
        have : 0 ≤ 1 / p := by positivity
        linarith
      have h1 : (𝓣.card : ℝ) ^ (1 - 1 / p) ≤ C_ps := by
        calc (𝓣.card : ℝ) ^ (1 - 1 / p)
            ≤ C_ps ^ (1 - 1 / p) := Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le hexp_nn
          _ ≤ C_ps ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC_ps_ge1 hexp_le1
          _ = C_ps := Real.rpow_one C_ps
      have h2 : 1 ≤ δ ^ (-ε) := by
        rw [Real.rpow_neg hδ0.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ0 _)]
        exact Real.rpow_le_one hδ0.le hδ1.le hε.le
      have h3 : 1 ≤ modelDecouplingScale k p δ := by
        rw [modelDecouplingScale_apply, Real.rpow_neg (Real.sqrt_nonneg _),
          one_le_inv₀ (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hδ0) _)]
        exact Real.rpow_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hδ1.le) hE_nn
      calc (𝓣.card : ℝ) ^ (1 - 1 / p) ≤ C_ps := h1
        _ = C_ps * 1 * 1 := by ring
        _ ≤ C_ps * δ ^ (-ε) * modelDecouplingScale k p δ := by gcongr
    -- Inductive regime: δ < δ_min
    push Not at hsmall
    have hδ_lt_4096 : δ < (1 / 4096 : ℝ) := lt_of_lt_of_le hsmall (min_le_left _ _)
    have hδ_lt_K : δ < K_abs⁻¹ ^ (4 / ε) := lt_of_lt_of_le hsmall (min_le_right _ _)
    let N_ρ : ℕ := ⌈δ ^ (-(1 / 3 : ℝ))⌉₊
    have hδ_neg13_gt1 : (1 : ℝ) < δ ^ (-(1 / 3 : ℝ)) := by
      rw [Real.rpow_neg hδ0.le, one_lt_inv₀ (Real.rpow_pos_of_pos hδ0 _)]
      exact Real.rpow_lt_one hδ0.le hδ1 (by norm_num)
    have hN_ge_r : δ ^ (-(1 / 3 : ℝ)) ≤ (N_ρ : ℝ) := Nat.le_ceil _
    have hN_ge2_r : (2 : ℝ) ≤ (N_ρ : ℝ) := by
      have hgt1 : (1 : ℕ) < N_ρ := by exact_mod_cast hδ_neg13_gt1.trans_le hN_ge_r
      exact_mod_cast hgt1
    have hN_pos : 0 < N_ρ := by exact_mod_cast (by linarith : (0 : ℝ) < (N_ρ : ℝ))
    have hN_rpos : (0 : ℝ) < (N_ρ : ℝ) := Nat.cast_pos.mpr hN_pos
    have hN_le_2 : (N_ρ : ℝ) ≤ 2 * δ ^ (-(1 / 3 : ℝ)) := by
      have hlt : (N_ρ : ℝ) < δ ^ (-(1 / 3 : ℝ)) + 1 :=
        Nat.ceil_lt_add_one (Real.rpow_nonneg hδ0.le _)
      linarith
    have hN_cube : ((N_ρ : ℝ)⁻¹) ^ 3 ≤ δ := by
      have hinv : (N_ρ : ℝ)⁻¹ ≤ δ ^ (1 / 3 : ℝ) := by
        rw [inv_le_comm₀ hN_rpos (Real.rpow_pos_of_pos hδ0 _), ← Real.rpow_neg hδ0.le]
        exact hN_ge_r
      calc ((N_ρ : ℝ)⁻¹) ^ 3 ≤ (δ ^ (1 / 3 : ℝ)) ^ (3 : ℕ) :=
            pow_le_pow_left₀ (by positivity) hinv 3
        _ = δ ^ ((1 / 3 : ℝ) * (3 : ℕ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]
        _ = δ := by norm_num
    let r_sub : ℝ := (N_ρ : ℝ) * Real.sqrt δ
    have hr_sub_pos : 0 < r_sub := mul_pos hN_rpos (Real.sqrt_pos.mpr hδ0)
    have hr_sub_le : r_sub ≤ 1 / 2 := by
      have h1 : r_sub ≤ 2 * δ ^ (1 / 6 : ℝ) := by
        calc r_sub ≤ (2 * δ ^ (-(1 / 3 : ℝ))) * δ ^ (1 / 2 : ℝ) := by
              dsimp only [r_sub]
              rw [Real.sqrt_eq_rpow]
              exact mul_le_mul_of_nonneg_right hN_le_2 (Real.rpow_nonneg hδ0.le _)
          _ = 2 * (δ ^ (-(1 / 3 : ℝ)) * δ ^ (1 / 2 : ℝ)) := by ring
          _ = 2 * δ ^ (1 / 6 : ℝ) := by
              rw [← Real.rpow_add hδ0]; congr 2; norm_num
      have h2 : δ ^ (1 / 6 : ℝ) ≤ 1 / 4 := by
        calc δ ^ (1 / 6 : ℝ) ≤ ((1 / 4 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) := by
              apply Real.rpow_le_rpow hδ0.le _ (by norm_num)
              linarith [show (1 / 4 : ℝ) ^ (6 : ℕ) = 1 / 4096 by norm_num]
          _ = (1 / 4 : ℝ) ^ ((6 : ℕ) * (1 / 6 : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          _ = 1 / 4 := by norm_num
      linarith
    let δ_c : ℝ := ((N_ρ : ℝ)⁻¹) ^ 2
    have hδ_c_pos : 0 < δ_c := by positivity
    have hδ_c_lt1 : δ_c < 1 := by
      have h1 : (N_ρ : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ hN_rpos (by norm_num)]; linarith
      calc δ_c ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ < 1 := by norm_num
    have hsqrt_δc : Real.sqrt δ_c = (N_ρ : ℝ)⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hN_rpos.le)
    have h4δ_le_δc : 4 * δ ≤ δ_c := by
      have hsq : r_sub ^ 2 ≤ 1 / 4 := by
        calc r_sub ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hr_sub_pos.le hr_sub_le 2
          _ = 1 / 4 := by norm_num
      have hmul : (N_ρ : ℝ) ^ 2 * δ ≤ 1 / 4 := by
        simpa [r_sub, mul_pow, Real.sq_sqrt hδ0.le] using hsq
      have hdiv := mul_le_mul_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 4 * δ_c)
      have heq : (N_ρ : ℝ) ^ 2 * δ * (4 * δ_c) = 4 * δ := by
        dsimp only [δ_c]; field_simp [hN_rpos.ne']
      linarith
    have hδ_c_ge : (1 / 2 : ℝ) ^ n ≤ δ_c := by
      have hstep : (1 / 2 : ℝ) ^ n = 2 * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
      linarith
    -- Outer partition ℬ := 𝓣.image (boxGrid (k + 1) N_ρ)
    let ℬ := 𝓣.image (boxGrid (k + 1) N_ρ)
    have hℬ : IsPartialCubeTiling (k + 1) (Real.sqrt δ_c) ℬ := by
      rw [hsqrt_δc]; exact isPartialCubeTiling_image_boxGrid hN_pos 𝓣
    let F := fun b ↦ ∑ c ∈ 𝓣.filter fun c ↦ boxGrid (k + 1) N_ρ c = b, f c
    have hF_supp :
        ∀ b ∈ ℬ, ∀ ξ ∈ tsupport (𝓕 (F b : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)),
          hypersurfaceHorizProj ξ ∈ hypersurfaceCube b (A₀ * Real.sqrt δ_c) ∧
          hypersurfaceTailProj (hypersurfaceHorizProj ξ) ∈ Ω ∧
          ‖hypersurfaceTailProj (hypersurfaceHorizProj ξ)‖ ≤ 2 ∧
          |ξ (Fin.last (k + 1)) - hypersurfaceSeparableGraph η ψ (hypersurfaceHorizProj ξ)| ≤
            A₀ * δ_c := by
      intro b _ ξ hξ
      obtain ⟨c, hc_fib, hξc⟩ := Set.mem_iUnion₂.mp (tsupp_four_sepSum_sub _ _ hξ)
      have hc𝓣 : c ∈ 𝓣 := (Finset.mem_filter.mp hc_fib).1
      have hcb : boxGrid (k + 1) N_ρ c = b := (Finset.mem_filter.mp hc_fib).2
      have hinfo := hsupp c hc𝓣 ξ hξc
      have hδ_le_δc : δ ≤ δ_c := by linarith
      refine ⟨?_, hinfo.2.1, hinfo.2.2.1,
        hinfo.2.2.2.trans (mul_le_mul_of_nonneg_left hδ_le_δc hA₀_pos.le)⟩
      rw [hsqrt_δc, mem_hypersurfaceCube_iff]
      intro i
      have h1 := mem_hypersurfaceCube_iff.mp hinfo.1 i
      have hc2 : ∀ j : Fin (k + 1), |c j| ≤ 2 :=
        h𝓣.2.1 c hc𝓣 (by intro j; simp only [sub_self, abs_zero]; positivity)
      have h2 := mem_hypersurfaceCube_iff.mp (mem_hypersurfaceCube_boxGrid hN_pos hc2) i
      rw [hcb] at h2
      have htri : |hypersurfaceHorizProj ξ i - b i| ≤
          |hypersurfaceHorizProj ξ i - c i| + |c i - b i| := by
        calc |hypersurfaceHorizProj ξ i - b i|
            = |(hypersurfaceHorizProj ξ i - c i) + (c i - b i)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
      have hle : A₀ * Real.sqrt δ + (N_ρ : ℝ)⁻¹ ≤ A₀ * (N_ρ : ℝ)⁻¹ := by
        have hmul' : A₀ * r_sub + 1 ≤ A₀ := by
          have := mul_le_mul_of_nonneg_left hr_sub_le hA₀_pos.le
          linarith
        have := mul_le_mul_of_nonneg_right hmul' (inv_nonneg.mpr hN_rpos.le)
        have heq : (A₀ * r_sub + 1) * (N_ρ : ℝ)⁻¹ =
            A₀ * Real.sqrt δ + (N_ρ : ℝ)⁻¹ := by
          dsimp only [r_sub]; field_simp [hN_rpos.ne']
        linarith
      linarith
    have houter :=
      ih δ_c hδ_c_ge hδ_c_pos hδ_c_lt1 σ hσ η hη Ω hΩ_conv hΩ_u ψ hψ hSymm hD3
        hnear ℬ hℬ F hF_supp
    have hinner : ∀ b ∈ ℬ, HypersurfaceDecouplingBound
        (𝓣.filter fun c ↦ boxGrid (k + 1) N_ρ c = b) f p p
        (B_mod * r_sub ^ (-(ε / 2)) *
          r_sub ^ (-((k + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p))) * C_snap) :=
      fun b _ ↦
        pramanik_seeger_inner_fiber hk hp2 hA₀ hB_pos hδ0 hN_pos hN_cube hr_sub_le
          (fun hr0 hr1 η' hη' σ' hσ' S hS g hg ↦
            hmod_all hp2 hp_hi hr0 hr1 η' hη' σ' hσ' S hS g hg)
          hσ hη hΩ_conv hΩ_u hψ hSymm hD3 hnear h𝓣 hsupp b
    have hscale_δ_nn : 0 ≤ modelDecouplingScale k p δ := by
      rw [modelDecouplingScale_apply]; positivity
    have hscale_δc_nn : 0 ≤ modelDecouplingScale k p δ_c := by
      rw [modelDecouplingScale_apply]; positivity
    have hcomb := hypersurfaceDecouplingBound_repartition ℬ 𝓣 (boxGrid (k + 1) N_ρ)
      (fun c hc ↦ Finset.mem_image_of_mem _ hc) f hp_pos (by positivity) houter hinner
    refine hcomb.mono_const ?_
    -- Algebraic closure: scale factors cancel and δ^(ε/4) absorbs B_mod * C_snap * 2^((3/2)ε)
    have hscale_eq : modelDecouplingScale k p δ_c *
        r_sub ^ (-((k + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p))) = modelDecouplingScale k p δ := by
      rw [modelDecouplingScale_apply, modelDecouplingScale_apply, hsqrt_δc,
        ← Real.mul_rpow (by positivity) hr_sub_pos.le]
      congr 1
      dsimp only [r_sub]
      rw [← mul_assoc, inv_mul_cancel₀ hN_rpos.ne', one_mul]
    have heps_le : δ_c ^ (-ε) * r_sub ^ (-(ε / 2)) ≤
        (2 : ℝ) ^ ((3 / 2 : ℝ) * ε) * δ ^ (ε / 4) * δ ^ (-ε) := by
      have h1 : δ_c ^ (-ε) = (N_ρ : ℝ) ^ (2 * ε) := by
        dsimp only [δ_c]
        rw [inv_pow, ← Real.rpow_natCast, Real.inv_rpow (by positivity),
          ← Real.rpow_neg (by positivity), ← Real.rpow_mul hN_rpos.le]
        congr 1; push_cast; ring
      have h2 : r_sub ^ (-(ε / 2)) = (N_ρ : ℝ) ^ (-(ε / 2)) * δ ^ (-(ε / 4)) := by
        dsimp only [r_sub]
        rw [Real.sqrt_eq_rpow, Real.mul_rpow hN_rpos.le (Real.rpow_nonneg hδ0.le _),
          ← Real.rpow_mul hδ0.le]
        congr 2; ring
      have h3 : (N_ρ : ℝ) ^ ((3 / 2 : ℝ) * ε) ≤
          (2 : ℝ) ^ ((3 / 2 : ℝ) * ε) * δ ^ (-(ε / 2)) := by
        calc (N_ρ : ℝ) ^ ((3 / 2 : ℝ) * ε)
            ≤ (2 * δ ^ (-(1 / 3 : ℝ))) ^ ((3 / 2 : ℝ) * ε) :=
              Real.rpow_le_rpow hN_rpos.le hN_le_2 (by positivity)
          _ = (2 : ℝ) ^ ((3 / 2 : ℝ) * ε) * (δ ^ (-(1 / 3 : ℝ))) ^ ((3 / 2 : ℝ) * ε) :=
              Real.mul_rpow (by positivity) (Real.rpow_nonneg hδ0.le _)
          _ = (2 : ℝ) ^ ((3 / 2 : ℝ) * ε) * δ ^ (-(ε / 2)) := by
              rw [← Real.rpow_mul hδ0.le]; congr 2; ring
      calc δ_c ^ (-ε) * r_sub ^ (-(ε / 2))
          = ((N_ρ : ℝ) ^ (2 * ε) * (N_ρ : ℝ) ^ (-(ε / 2))) * δ ^ (-(ε / 4)) := by
              rw [h1, h2]; ring
        _ = (N_ρ : ℝ) ^ ((3 / 2 : ℝ) * ε) * δ ^ (-(ε / 4)) := by
              rw [← Real.rpow_add hN_rpos]; congr 2; ring
        _ ≤ ((2 : ℝ) ^ ((3 / 2 : ℝ) * ε) * δ ^ (-(ε / 2))) * δ ^ (-(ε / 4)) :=
              mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hδ0.le _)
        _ = (2 : ℝ) ^ ((3 / 2 : ℝ) * ε) * (δ ^ (-(ε / 2)) * δ ^ (-(ε / 4))) := by ring
        _ = (2 : ℝ) ^ ((3 / 2 : ℝ) * ε) * (δ ^ (ε / 4) * δ ^ (-ε)) := by
              rw [← Real.rpow_add hδ0, ← Real.rpow_add hδ0]; congr 2; ring
        _ = _ := by ring
    have hδ_abs : B_mod * C_snap * (2 : ℝ) ^ ((3 / 2 : ℝ) * ε) * δ ^ (ε / 4) ≤ 1 := by
      have hpow : δ ^ (ε / 4) ≤ K_abs⁻¹ := by
        calc δ ^ (ε / 4) ≤ (K_abs⁻¹ ^ (4 / ε)) ^ (ε / 4) :=
              Real.rpow_le_rpow hδ0.le hδ_lt_K.le (by positivity)
          _ = K_abs⁻¹ ^ ((4 / ε) * (ε / 4)) := by rw [← Real.rpow_mul (by positivity)]
          _ = K_abs⁻¹ ^ (1 : ℝ) := by congr 1; field_simp [hε.ne']
          _ = K_abs⁻¹ := Real.rpow_one _
      have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ K_abs)
      rw [mul_inv_cancel₀ hK_abs_pos.ne'] at hmul
      dsimp only [K_abs] at hmul
      have hnn : 0 ≤ B_mod * C_snap * (2 : ℝ) ^ ((3 / 2 : ℝ) * ε) * δ ^ (ε / 4) := by
        positivity
      linarith
    calc C_ps * δ_c ^ (-ε) * modelDecouplingScale k p δ_c *
            (B_mod * r_sub ^ (-(ε / 2)) *
              r_sub ^ (-((k + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p))) * C_snap)
        = C_ps * (B_mod * C_snap) * (δ_c ^ (-ε) * r_sub ^ (-(ε / 2))) *
            (modelDecouplingScale k p δ_c *
              r_sub ^ (-((k + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p)))) := by ring
      _ ≤ C_ps * (B_mod * C_snap) *
            ((2 : ℝ) ^ ((3 / 2 : ℝ) * ε) * δ ^ (ε / 4) * δ ^ (-ε)) *
            modelDecouplingScale k p δ := by
          rw [hscale_eq]
          gcongr
      _ = (B_mod * C_snap * (2 : ℝ) ^ ((3 / 2 : ℝ) * ε) * δ ^ (ε / 4)) *
            (C_ps * δ ^ (-ε) * modelDecouplingScale k p δ) := by ring
      _ ≤ 1 * (C_ps * δ ^ (-ε) * modelDecouplingScale k p δ) :=
          mul_le_mul_of_nonneg_right hδ_abs (by positivity)
      _ = C_ps * δ ^ (-ε) * modelDecouplingScale k p δ := one_mul _

end PramanikSeeger

end MeasureTheory
