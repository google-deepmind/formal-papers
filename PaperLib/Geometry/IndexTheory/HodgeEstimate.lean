/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.HodgeLocal
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Local Integral Identities and Gårding Inequality for the Hodge Laplacian

On `(Euc m, g)` with the standard orientation `stdOrientation m`, this file proves the
analytic estimates and integral identities bridging `HodgeLocal.formCoord_hodgeLaplacian_eq`
to the Sobolev space `H¹` and elliptic regularity on closed manifolds:

1. **Euclidean top-form integration**:
   `integralTopForm_smul_riemannianVolumeForm_eq_integral` and
   `integralTopForm_inner_eq_integral_formWeight` express oriented top-form integrals on
   `(Euc m, g)` as Lebesgue integrals weighted by `gVolDensity` and `formWeight`.
2. **Uniform positivity & Kronecker coercivity**:
   `exists_pos_forall_posDef_quadratic_bound` and `kronecker_posDef_bound` yield uniform
   strict coercivity on compact sets for the principal symbol `formWeight k x ⊗ gInv x`.
3. **Local Gårding inequality (`garding_compactSupport`)**:
   for every compact `K ⊆ Euc m` and `m ≥ 1`, there exist `c > 0` and `C ≥ 0` such that
   `c * ∫ ∑ I p, (∂_p α_I)² ≤ ∫ ⟨Δ α, α⟩ vol + C * ∫ ⟨α, α⟩ vol`
   for all smooth `k`-forms `α` with `tsupport α.1 ⊆ K`.
4. **Inverse-weight test forms (`invWeightTestForm`)**:
   for every multi-index `I` and compactly supported smooth scalar `φ`, testing `α` and `Δ α`
   against `β_J = formWeightInv k x I J * φ(x)` cancels `formWeight` pointwise and produces
   the exact scalar divergence-form weak identity
   `∫ ⟨Δ α, β⟩ vol = ∫ (∑ p q, gInv p q * ∂_q α_I * ∂_p φ)`
   `+ ∫ (∑ J q, B_{IJq} ∂_q α_J + ∑ J, C_{IJ} α_J) * φ`.
-/

public section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff Manifold InnerProductSpace Matrix BigOperators

noncomputable section

namespace TauCeti

namespace HodgeLocal

variable {m : ℕ}

theorem tsupport_tangentFormCoord_subset {k : ℕ} (α : SmoothForm (𝓡 m) (Euc m) ℝ k)
    (I : MultiIdx m k) :
    tsupport (fun x ↦ tangentFormCoord (α.val x) I) ⊆
      _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) α.val :=
  closure_minimal
    (fun x hx ↦ subset_closure fun h0 ↦ hx (by
      change tangentFormCoord (α.val x) I = 0
      have h0' : α.val x = 0 := h0
      rw [h0', tangentFormCoord_zero]))
    (isClosed_tsupport _)

section IntegralIdentities

variable [RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m))]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m))]

/-- Oriented integral of `f • vol_g` on `(Euc m, g)` equals the Lebesgue integral of
`f * gVolDensity`. -/
theorem integralTopForm_smul_riemannianVolumeForm_eq_integral
    {f : Euc m → ℝ} (hf : Continuous f) (hsupp : HasCompactSupport f) :
    integralTopForm (stdOrientation m)
      (fun x ↦ f x • riemannianVolumeForm (stdOrientation m) x) =
    ∫ x : Euc m, f x * gVolDensity x := by
  have hvol0 : IsSmoothForm (𝓡 m) 0 (riemannianVolumeForm (stdOrientation m)) :=
    (isSmoothForm_riemannianVolumeForm (n := ∞) (stdOrientation m)).of_le bot_le
  have hf0 : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) 0 f := contMDiff_zero_iff.mpr hf
  have hφ : IsSmoothForm (𝓡 m) 0
      (fun x ↦ f x • riemannianVolumeForm (stdOrientation m) x) :=
    hvol0.fun_smul hf0
  have htsupp :
      _root_.tsupport (α := Euc m [⋀^Fin m]→L[ℝ] ℝ)
        (fun x ↦ f x • riemannianVolumeForm (stdOrientation m) x) ⊆ tsupport f :=
    closure_minimal
      (fun x hx ↦ subset_closure fun hfx ↦ hx (by
        change f x • riemannianVolumeForm (stdOrientation m) x = 0
        rw [hfx, zero_smul]))
      (isClosed_tsupport _)
  have hc : IsCompact (_root_.tsupport (α := Euc m [⋀^Fin m]→L[ℝ] ℝ)
      (fun x ↦ f x • riemannianVolumeForm (stdOrientation m) x)) :=
    hsupp.isCompact.of_isClosed_subset (isClosed_tsupport _) htsupp
  have hmod := integralTopForm_model_eq_integral (stdBasis m).toBasis.orientation
    (by simp) hφ hc (stdBasis m).toBasis rfl
  rw [← stdOrientation_eq] at hmod
  rw [hmod, (stdBasis m).addHaar_eq_volume]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change (f x • riemannianVolumeForm (stdOrientation m) x)
      (fun i ↦ toTang x (stdBasis m i)) = f x * gVolDensity x
  rw [smul_apply, smul_eq_mul, riemannianVolumeForm_stdBasis]

/-- Weighted coordinate formula for the `L²` inner product of two smooth `k`-forms on `(Euc m, g)`.
-/
theorem integralTopForm_inner_eq_integral_formWeight {k : ℕ}
    (α β : SmoothForm (𝓡 m) (Euc m) ℝ k)
    (hsupp : HasCompactSupport (fun x ↦
      alternatingFormInner (TangentSpace (𝓡 m) x) k (α.val x) (β.val x))) :
    integralTopForm (stdOrientation m)
      (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k (α.val x) (β.val x) •
        riemannianVolumeForm (stdOrientation m) x) =
    ∫ x : Euc m, ∑ I : MultiIdx m k, ∑ J : MultiIdx m k,
      formWeight k x I J * tangentFormCoord (α.val x) I * tangentFormCoord (β.val x) J := by
  have hcont : Continuous (fun x ↦
      alternatingFormInner (TangentSpace (𝓡 m) x) k (α.val x) (β.val x)) :=
    (α.isSmoothForm.contMDiff_alternatingFormInner β.isSmoothForm).continuous
  rw [integralTopForm_smul_riemannianVolumeForm_eq_integral hcont hsupp]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [alternatingFormInner_eq_sum_formGram, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [formWeight_apply]
  ring

omit [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m))] in
theorem hasCompactSupport_inner_left {k : ℕ} (α β : SmoothForm (𝓡 m) (Euc m) ℝ k)
    (hsupp : IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) α.val)) :
    HasCompactSupport (fun x ↦
      alternatingFormInner (TangentSpace (𝓡 m) x) k (α.val x) (β.val x)) :=
  HasCompactSupport.of_support_subset_isCompact hsupp
    (fun x hx ↦ subset_closure fun h0 ↦ hx (by
      dsimp only
      have h0' : α.val x = 0 := h0
      rw [h0', map_zero, LinearMap.zero_apply]))

omit [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m))] in
theorem hasCompactSupport_inner_right {k : ℕ} (α β : SmoothForm (𝓡 m) (Euc m) ℝ k)
    (hsupp : IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) β.val)) :
    HasCompactSupport (fun x ↦
      alternatingFormInner (TangentSpace (𝓡 m) x) k (α.val x) (β.val x)) :=
  HasCompactSupport.of_support_subset_isCompact hsupp
    (fun x hx ↦ subset_closure fun h0 ↦ hx (by
      dsimp only
      have h0' : β.val x = 0 := h0
      rw [h0', map_zero]))

end IntegralIdentities

section UniformPositivity

/-- A continuous field of positive-definite real matrices on `Euc m` has a uniform positive
quadratic lower bound on every compact set `K`. -/
theorem exists_pos_forall_posDef_quadratic_bound {ι : Type*} [Fintype ι]
    {K : Set (Euc m)} (hK : IsCompact K)
    {A : Euc m → Matrix ι ι ℝ} (hAcont : ∀ i j, Continuous (fun x ↦ A x i j))
    (hApos : ∀ x, (A x).PosDef) :
    ∃ c > 0, ∀ x ∈ K, ∀ v : ι → ℝ,
      c * ∑ i : ι, (v i) ^ 2 ≤ ∑ i : ι, ∑ j : ι, A x i j * v i * v j := by
  classical
  by_cases hKne : K.Nonempty
  · by_cases hι : Nonempty ι
    · obtain ⟨i₀⟩ := hι
      let S : Set (EuclideanSpace ℝ ι) := Metric.sphere 0 1
      have hSne : S.Nonempty := by
        refine ⟨EuclideanSpace.single i₀ (1 : ℝ), ?_⟩
        simp [S]
      let Q : Euc m × EuclideanSpace ℝ ι → ℝ := fun p ↦
        ∑ i : ι, ∑ j : ι, A p.1 i j * p.2 i * p.2 j
      have hQcont : Continuous Q := by
        refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
        have hAi : Continuous (fun p : Euc m × EuclideanSpace ℝ ι ↦ A p.1 i j) :=
          (hAcont i j).comp continuous_fst
        have hpi : Continuous (fun p : Euc m × EuclideanSpace ℝ ι ↦ p.2 i) :=
          (PiLp.continuous_apply 2 _ i).comp continuous_snd
        have hpj : Continuous (fun p : Euc m × EuclideanSpace ℝ ι ↦ p.2 j) :=
          (PiLp.continuous_apply 2 _ j).comp continuous_snd
        exact (hAi.mul hpi).mul hpj
      have hcomp : IsCompact (K ×ˢ S) := hK.prod (isCompact_sphere 0 1)
      obtain ⟨p₀, hp₀, hmin⟩ := hcomp.exists_isMinOn (hKne.prod hSne) hQcont.continuousOn
      have hQpos : 0 < Q p₀ := by
        let f : ι →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun i ↦ p₀.2 i)
        have hfne : f ≠ 0 := by
          intro h0
          have hp2 : p₀.2 = 0 := by
            ext i
            have := congrFun (congrArg DFunLike.coe h0) i
            simpa [f] using this
          have hnorm : ‖p₀.2‖ = 1 := by simpa [S] using hp₀.2
          rw [hp2, norm_zero] at hnorm
          norm_num at hnorm
        have hpos := (hApos p₀.1).2 hfne
        have hsum :
            (f.sum fun i vi ↦ f.sum fun j vj ↦ star vi * A p₀.1 i j * vj) = Q p₀ := by
          have h1 : ∀ a ∈ Finset.univ,
              (f.sum fun j vj ↦ star (f a) * A p₀.1 a j * vj) =
                ∑ j : ι, A p₀.1 a j * p₀.2 a * p₀.2 j := fun a _ ↦ by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hfa : f a = p₀.2 a := rfl
            have hfj : f j = p₀.2 j := rfl
            rw [star_trivial, hfa, hfj]
            ring
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
          exact Finset.sum_congr rfl h1
        rwa [hsum] at hpos
      refine ⟨Q p₀, hQpos, fun x hx v ↦ ?_⟩
      let w : EuclideanSpace ℝ ι := WithLp.toLp 2 v
      by_cases hw : w = 0
      · have hv0 : ∀ i, v i = 0 := fun i ↦ by
          have := congrFun (congrArg WithLp.ofLp hw) i
          simpa [w] using this
        simp [hv0]
      · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        let u : EuclideanSpace ℝ ι := ‖w‖⁻¹ • w
        have huS : u ∈ S := by
          simp [S, u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
        have hle : Q p₀ ≤ Q (x, u) := hmin ⟨hx, huS⟩
        have hQu : Q (x, u) = (‖w‖ ^ 2)⁻¹ * ∑ i : ι, ∑ j : ι, A x i j * v i * v j := by
          simp only [Q, u, PiLp.smul_apply, smul_eq_mul, w, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          field_simp [hnorm_pos.ne']
        have hnorm_sq : ‖w‖ ^ 2 = ∑ i : ι, (v i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [w, Real.norm_eq_abs, sq_abs]
        rw [hQu] at hle
        rw [← hnorm_sq]
        have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖w‖)
        rw [mul_comm (‖w‖ ^ 2), ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero 2 hnorm_pos.ne'), one_mul] at hmul
        exact hmul
    · refine ⟨1, zero_lt_one, fun _ _ _ ↦ ?_⟩
      let _ : IsEmpty ι := not_nonempty_iff.mp hι
      simp
  · refine ⟨1, zero_lt_one, fun x hx ↦ absurd ⟨x, hx⟩ hKne⟩

/-- Spectral coercivity of the Kronecker product `W ⊗ G` of a coercive matrix `W` and a
Hermitian coercive matrix `G`. -/
theorem kronecker_posDef_bound {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {W : Matrix ι₁ ι₁ ℝ} {G : Matrix ι₂ ι₂ ℝ} (hG : G.IsHermitian)
    {cW cG : ℝ} (hcW : 0 ≤ cW) (hcG : 0 ≤ cG)
    (hW : ∀ v : ι₁ → ℝ,
      cW * ∑ I : ι₁, (v I) ^ 2 ≤ ∑ I : ι₁, ∑ J : ι₁, W I J * v I * v J)
    (hGbound : ∀ u : ι₂ → ℝ,
      cG * ∑ p : ι₂, (u p) ^ 2 ≤ ∑ p : ι₂, ∑ q : ι₂, G p q * u p * u q)
    (ξ : ι₁ → ι₂ → ℝ) :
    cW * cG * ∑ I : ι₁, ∑ p : ι₂, (ξ I p) ^ 2 ≤
      ∑ I : ι₁, ∑ J : ι₁, ∑ p : ι₂, ∑ q : ι₂,
        W I J * G p q * ξ I p * ξ J q := by
  classical
  let b := hG.eigenvectorBasis
  let lam := hG.eigenvalues
  have hGentry (p q : ι₂) : G p q = ∑ a : ι₂, lam a * b a p * b a q := by
    have hspec := congrFun (congrFun hG.spectral_theorem p) q
    rw [Unitary.conjStarAlgAut_apply] at hspec
    rw [hspec, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.mul_diagonal]
    have hstar : (star (hG.eigenvectorUnitary : Matrix ι₂ ι₂ ℝ)) a q = b a q := by
      simp [Matrix.star_apply, b]
    rw [hstar, hG.eigenvectorUnitary_apply]
    simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, b, lam]
    ring
  have hlam (a : ι₂) : cG ≤ lam a := by
    have hev := hG.eigenvalues_eq a
    simp only [RCLike.re_to_real, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum] at hev
    have h1 : lam a = ∑ p : ι₂, ∑ q : ι₂, G p q * b a p * b a q := by
      change hG.eigenvalues a = _
      rw [hev]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      change (b a p) * (G p q * (b a q)) = _
      ring
    have hbnorm : ∑ p : ι₂, (b a p) ^ 2 = 1 := by
      have h := b.orthonormal.1 a
      have hsq : ‖b a‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hle := hGbound (fun p ↦ b a p)
    rw [hbnorm, mul_one, ← h1] at hle
    exact hle
  have hdecomp :
      ∑ I : ι₁, ∑ J : ι₁, ∑ p : ι₂, ∑ q : ι₂, W I J * G p q * ξ I p * ξ J q =
      ∑ a : ι₂, lam a *
        (∑ I : ι₁, ∑ J : ι₁, W I J * (∑ p : ι₂, b a p * ξ I p) *
          (∑ q : ι₂, b a q * ξ J q)) := by
    have hR :
        ∑ a : ι₂, lam a *
          (∑ I : ι₁, ∑ J : ι₁, W I J * (∑ p : ι₂, b a p * ξ I p) *
            (∑ q : ι₂, b a q * ξ J q)) =
        ∑ a : ι₂, ∑ I : ι₁, ∑ J : ι₁, ∑ p : ι₂, ∑ q : ι₂,
          lam a * (W I J * (b a p * ξ I p) * (b a q * ξ J q)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
      rw [Finset.sum_comm]
    rw [hR]
    simp_rw [hGentry, Finset.mul_sum, Finset.sum_mul]
    calc ∑ I : ι₁, ∑ J : ι₁, ∑ p : ι₂, ∑ q : ι₂, ∑ a : ι₂,
          W I J * (lam a * b a p * b a q) * ξ I p * ξ J q
        = ∑ a : ι₂, ∑ I : ι₁, ∑ J : ι₁, ∑ p : ι₂, ∑ q : ι₂,
            W I J * (lam a * b a p * b a q) * ξ I p * ξ J q := by
          conv_lhs =>
            enter [2, I, 2, J, 2, p]
            rw [Finset.sum_comm]
          conv_lhs =>
            enter [2, I, 2, J]
            rw [Finset.sum_comm]
          conv_lhs =>
            enter [2, I]
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ a : ι₂, ∑ I : ι₁, ∑ J : ι₁, ∑ p : ι₂, ∑ q : ι₂,
            lam a * (W I J * (b a p * ξ I p) * (b a q * ξ J q)) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun I _ ↦
            Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun p _ ↦
            Finset.sum_congr rfl fun q _ ↦ by ring
  have hparseval (I : ι₁) :
      ∑ a : ι₂, (∑ p : ι₂, b a p * ξ I p) ^ 2 = ∑ p : ι₂, (ξ I p) ^ 2 := by
    let w : EuclideanSpace ℝ ι₂ := WithLp.toLp 2 (ξ I)
    have hinner (a : ι₂) : ⟪b a, w⟫_ℝ = ∑ p : ι₂, b a p * ξ I p := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, w]
      refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
    have hsq := b.sum_sq_norm_inner_right w
    have hwnorm : ‖w‖ ^ 2 = ∑ p : ι₂, (ξ I p) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun p _ ↦ by simp [w, Real.norm_eq_abs, sq_abs]
    rw [hwnorm] at hsq
    rw [← hsq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hinner a, Real.norm_eq_abs, sq_abs]
  rw [hdecomp]
  calc cW * cG * ∑ I : ι₁, ∑ p : ι₂, (ξ I p) ^ 2
      = ∑ I : ι₁, ∑ a : ι₂, cG * (cW * (∑ p : ι₂, b a p * ξ I p) ^ 2) := by
        simp_rw [← Finset.mul_sum, hparseval]
        ring
    _ = ∑ a : ι₂, cG * (cW * ∑ I : ι₁, (∑ p : ι₂, b a p * ξ I p) ^ 2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ by simp_rw [← Finset.mul_sum]
    _ ≤ ∑ a : ι₂, lam a *
          (∑ I : ι₁, ∑ J : ι₁, W I J * (∑ p : ι₂, b a p * ξ I p) *
            (∑ q : ι₂, b a q * ξ J q)) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have hWa := hW (fun I ↦ ∑ p : ι₂, b a p * ξ I p)
        have hnonneg : 0 ≤ cW * ∑ I : ι₁, (∑ p : ι₂, b a p * ξ I p) ^ 2 :=
          mul_nonneg hcW (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        exact mul_le_mul (hlam a) hWa hnonneg (hcG.trans (hlam a))

/-- Uniform absolute bound for a finite family of continuous real functions on a compact set. -/
theorem exists_nonneg_forall_abs_le {ι : Type*} [Finite ι] {K : Set (Euc m)} (hK : IsCompact K)
    {f : ι → Euc m → ℝ} (hf : ∀ i, Continuous (f i)) :
    ∃ M ≥ 0, ∀ i : ι, ∀ x ∈ K, |f i x| ≤ M := by
  cases nonempty_fintype ι with
  | intro _ =>
    by_cases hKne : K.Nonempty
    · have hbound (i : ι) : ∃ M ≥ 0, ∀ x ∈ K, |f i x| ≤ M := by
        obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hKne (hf i).abs.continuousOn
        exact ⟨|f i x₀|, abs_nonneg _, fun x hx ↦ hmax hx⟩
      choose M hM0 hM using hbound
      refine ⟨∑ i : ι, M i, Finset.sum_nonneg fun i _ ↦ hM0 i, fun i x hx ↦ ?_⟩
      exact (hM i x hx).trans
        (Finset.single_le_sum (fun j _ ↦ hM0 j) (Finset.mem_univ i))
    · exact ⟨0, le_rfl, fun _ x hx ↦ absurd ⟨x, hx⟩ hKne⟩

end UniformPositivity

section GårdingAndTesting

variable [RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m))]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m))]

/-- Integration by parts for the principal divergence operator
`-∑_{p,q} ∂_p(g^{pq} ∂_q u)`. -/
theorem integral_neg_div_gInv_mul {u v : Euc m → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hsupp : HasCompactSupport v ∨ HasCompactSupport u) :
    ∫ x : Euc m,
      -(∑ p : Fin m, ∑ q : Fin m,
        fderiv ℝ (fun y ↦ gInv y p q * fderiv ℝ u y (stdBasis m q)) x (stdBasis m p)) * v x =
    ∫ x : Euc m,
      ∑ p : Fin m, ∑ q : Fin m,
        gInv x p q * fderiv ℝ u x (stdBasis m q) * fderiv ℝ v x (stdBasis m p) := by
  have h1 (p q : Fin m) :
      ∫ x : Euc m,
        (-(fderiv ℝ (fun y ↦ gInv y p q * fderiv ℝ u y (stdBasis m q)) x
            (stdBasis m p) * v x) -
          gInv x p q * fderiv ℝ u x (stdBasis m q) * fderiv ℝ v x (stdBasis m p)) = 0 := by
    let F : Euc m → ℝ := fun y ↦ (gInv y p q * fderiv ℝ u y (stdBasis m q)) * v y
    have hF1 : ContDiff ℝ ∞ (fun y ↦ gInv y p q * fderiv ℝ u y (stdBasis m q)) :=
      (contDiff_gInv p q).mul ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
    have hF : ContDiff ℝ 1 F := (hF1.mul hv).of_le (by simp)
    have hFsupp : HasCompactSupport F := by
      rcases hsupp with hvsupp | husupp
      · exact hvsupp.mul_left
      · have hdu : HasCompactSupport (fun y ↦ fderiv ℝ u y (stdBasis m q)) :=
          husupp.fderiv_apply (𝕜 := ℝ) (stdBasis m q)
        exact (hdu.mul_left).mul_right
    have hzero := integral_fderiv_apply_eq_zero_of_hasCompactSupport
      (μ := (volume : Measure (Euc m))) hF hFsupp (stdBasis m p)
    have hder (x : Euc m) :
        -(fderiv ℝ F x (stdBasis m p)) =
          -(fderiv ℝ (fun y ↦ gInv y p q * fderiv ℝ u y (stdBasis m q)) x
              (stdBasis m p) * v x) -
            gInv x p q * fderiv ℝ u x (stdBasis m q) * fderiv ℝ v x (stdBasis m p) := by
      have ha : DifferentiableAt ℝ (fun y ↦ gInv y p q * fderiv ℝ u y (stdBasis m q)) x :=
        (hF1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero x
      have hb : DifferentiableAt ℝ v x :=
        (hv.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero x
      change -(fderiv ℝ (fun y ↦ (gInv y p q * fderiv ℝ u y (stdBasis m q)) * v y) x
        (stdBasis m p)) = _
      rw [fderiv_fun_mul ha hb, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    simp_rw [← hder, integral_neg, hzero, neg_zero]
  have hintL (p q : Fin m) :
      Integrable (fun x ↦
        -(fderiv ℝ (fun y ↦ gInv y p q * fderiv ℝ u y (stdBasis m q)) x
            (stdBasis m p) * v x)) := by
    have hF1 : ContDiff ℝ ∞ (fun y ↦ gInv y p q * fderiv ℝ u y (stdBasis m q)) :=
      (contDiff_gInv p q).mul ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
    have hcont : Continuous (fun x ↦
        -(fderiv ℝ (fun y ↦ gInv y p q * fderiv ℝ u y (stdBasis m q)) x
            (stdBasis m p) * v x)) :=
      ((((hF1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous).mul
        hv.continuous).neg
    have hcs : HasCompactSupport (fun x ↦
        -(fderiv ℝ (fun y ↦ gInv y p q * fderiv ℝ u y (stdBasis m q)) x
            (stdBasis m p) * v x)) := by
      rcases hsupp with hvsupp | husupp
      · exact (hvsupp.mul_left).neg
      · have hdu : HasCompactSupport (fun y ↦ fderiv ℝ u y (stdBasis m q)) :=
          husupp.fderiv_apply (𝕜 := ℝ) (stdBasis m q)
        exact (((hdu.mul_left).fderiv_apply (𝕜 := ℝ) (stdBasis m p)).mul_right).neg
    exact hcont.integrable_of_hasCompactSupport hcs
  have hintR (p q : Fin m) :
      Integrable (fun x ↦
        gInv x p q * fderiv ℝ u x (stdBasis m q) * fderiv ℝ v x (stdBasis m p)) := by
    have hcont : Continuous (fun x ↦
        gInv x p q * fderiv ℝ u x (stdBasis m q) * fderiv ℝ v x (stdBasis m p)) :=
      (((contDiff_gInv p q).continuous.mul
        ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous).mul
        ((hv.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous)
    have hcs : HasCompactSupport (fun x ↦
        gInv x p q * fderiv ℝ u x (stdBasis m q) * fderiv ℝ v x (stdBasis m p)) := by
      rcases hsupp with hvsupp | husupp
      · exact (hvsupp.fderiv_apply (𝕜 := ℝ) (stdBasis m p)).mul_left
      · exact ((husupp.fderiv_apply (𝕜 := ℝ) (stdBasis m q)).mul_left).mul_right
    exact hcont.integrable_of_hasCompactSupport hcs
  have hterm (p q : Fin m) :
      ∫ x : Euc m,
        -(fderiv ℝ (fun y ↦ gInv y p q * fderiv ℝ u y (stdBasis m q)) x
            (stdBasis m p) * v x) =
      ∫ x : Euc m,
        gInv x p q * fderiv ℝ u x (stdBasis m q) * fderiv ℝ v x (stdBasis m p) := by
    have hsub := h1 p q
    rw [integral_sub (hintL p q) (hintR p q)] at hsub
    exact sub_eq_zero.mp hsub
  have hrew : (fun x : Euc m ↦
      -(∑ p : Fin m, ∑ q : Fin m,
        fderiv ℝ (fun y ↦ gInv y p q * fderiv ℝ u y (stdBasis m q)) x (stdBasis m p)) * v x) =
      fun x ↦ ∑ p : Fin m, ∑ q : Fin m,
        -(fderiv ℝ (fun y ↦ gInv y p q * fderiv ℝ u y (stdBasis m q)) x
            (stdBasis m p) * v x) := by
    funext x
    simp only [neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
  rw [hrew, integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hintL p q,
    integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hintR p q]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_finsetSum _ fun q _ ↦ hintL p q, integral_finsetSum _ fun q _ ↦ hintR p q]
  exact Finset.sum_congr rfl fun q _ ↦ hterm p q

private lemma abs_mul_le_young {δ a b : ℝ} (hδ : 0 < δ) :
    |a * b| ≤ δ * a ^ 2 + (1 / (4 * δ)) * b ^ 2 := by
  have h : 0 ≤ (2 * δ * |a| - |b|) ^ 2 := sq_nonneg _
  have h2 : 4 * δ * (|a| * |b|) ≤ 4 * δ ^ 2 * |a| ^ 2 + |b| ^ 2 := by nlinarith
  have h4 : 0 < 4 * δ := by positivity
  rw [abs_mul, ← sq_abs a, ← sq_abs b]
  nlinarith [div_mul_cancel₀ (1 : ℝ) h4.ne']

private def gardingLcoeff {k l : ℕ} (hkl : k + l = m)
    (I J : MultiIdx m k) (q : Fin m) (x : Euc m) : ℝ :=
  (∑ p : Fin m, gInv x p q *
    fderiv ℝ (fun y ↦ formWeight k y I J) x (stdBasis m p)) +
  (∑ K' : MultiIdx m k, formWeight k x K' J * hodgeCoeffB hkl x K' I q)

private def gardingZcoeff {k l : ℕ} (hkl : k + l = m)
    (I J : MultiIdx m k) (x : Euc m) : ℝ :=
  ∑ K' : MultiIdx m k, formWeight k x K' J * hodgeCoeffC hkl x K' I

private theorem continuous_gardingLcoeff {k l : ℕ} (hkl : k + l = m)
    (I J : MultiIdx m k) (q : Fin m) :
    Continuous (gardingLcoeff hkl I J q) := by
  refine Continuous.add (continuous_finsetSum _ fun p _ ↦ ?_)
    (continuous_finsetSum _ fun K' _ ↦ ?_)
  · exact (contDiff_gInv p q).continuous.mul
      (((contDiff_formWeight k I J).fderiv_right (m := ∞)
        (by simp)).clm_apply contDiff_const).continuous
  · exact (contDiff_formWeight k K' J).continuous.mul
      (contDiff_hodgeCoeffB hkl K' I q).continuous

private theorem continuous_gardingZcoeff {k l : ℕ} (hkl : k + l = m)
    (I J : MultiIdx m k) :
    Continuous (gardingZcoeff hkl I J) :=
  continuous_finsetSum _ fun K' _ ↦
    (contDiff_formWeight k K' J).continuous.mul
      (contDiff_hodgeCoeffC hkl K' I).continuous

private theorem garding_lhs_eq (hm : 0 < m) {k l : ℕ} (hkl : k + l = m)
    (α : SmoothForm (𝓡 m) (Euc m) ℝ k)
    (hu_supp : ∀ I : MultiIdx m k, HasCompactSupport (fun x ↦ tangentFormCoord (α.val x) I)) :
    ∫ x : Euc m, ∑ I : MultiIdx m k, ∑ J : MultiIdx m k,
      formWeight k x I J *
        tangentFormCoord ((SmoothForm.hodgeLaplacian (stdOrientation m) hkl α).val x) I *
          tangentFormCoord (α.val x) J =
    ∫ x : Euc m,
      ((∑ I : MultiIdx m k, ∑ J : MultiIdx m k, ∑ p : Fin m, ∑ q : Fin m,
          formWeight k x I J * gInv x p q *
            fderiv ℝ (fun z ↦ tangentFormCoord (α.val z) I) x (stdBasis m p) *
            fderiv ℝ (fun z ↦ tangentFormCoord (α.val z) J) x (stdBasis m q)) +
       (∑ I : MultiIdx m k, ∑ J : MultiIdx m k, ∑ q : Fin m,
          gardingLcoeff hkl I J q x *
            fderiv ℝ (fun z ↦ tangentFormCoord (α.val z) I) x (stdBasis m q) *
            tangentFormCoord (α.val x) J) +
       (∑ I : MultiIdx m k, ∑ J : MultiIdx m k,
          gardingZcoeff hkl I J x *
            tangentFormCoord (α.val x) I * tangentFormCoord (α.val x) J)) := by
  have hu_smooth (I : MultiIdx m k) : ContDiff ℝ ∞ (fun x ↦ tangentFormCoord (α.val x) I) :=
    contDiff_tangentFormCoord α I
  let u (I : MultiIdx m k) (x : Euc m) : ℝ := tangentFormCoord (α.val x) I
  let du (I : MultiIdx m k) (p : Fin m) (x : Euc m) : ℝ :=
    fderiv ℝ (u I) x (stdBasis m p)
  have hdu_smooth (I : MultiIdx m k) (p : Fin m) : ContDiff ℝ ∞ (du I p) :=
    ((hu_smooth I).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  let w (I : MultiIdx m k) (x : Euc m) : ℝ := ∑ J : MultiIdx m k, formWeight k x I J * u J x
  have hw_smooth (I : MultiIdx m k) : ContDiff ℝ ∞ (w I) :=
    ContDiff.sum fun J _ ↦ (contDiff_formWeight k I J).mul (hu_smooth J)
  have hw_supp (I : MultiIdx m k) : HasCompactSupport (w I) := by
    have h := HasCompactSupport.finset_sum (s := (Finset.univ : Finset (MultiIdx m k)))
      (f := fun J x ↦ formWeight k x I J * u J x) fun J _ ↦ (hu_supp J).mul_left
    have hfun : (∑ J : MultiIdx m k, fun x ↦ formWeight k x I J * u J x) = w I := by
      funext x
      exact Finset.sum_apply x Finset.univ (fun J x ↦ formWeight k x I J * u J x)
    rwa [hfun] at h
  have hdw (I : MultiIdx m k) (p : Fin m) (x : Euc m) :
      fderiv ℝ (w I) x (stdBasis m p) =
        ∑ J : MultiIdx m k, formWeight k x I J * du J p x +
        ∑ J : MultiIdx m k,
          fderiv ℝ (fun y ↦ formWeight k y I J) x (stdBasis m p) * u J x := by
    have hd1 (J : MultiIdx m k) :
        DifferentiableAt ℝ (fun y ↦ formWeight k y I J * u J y) x :=
      (((contDiff_formWeight k I J).mul (hu_smooth J)).of_le
        (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero x
    change fderiv ℝ (fun y ↦ ∑ J : MultiIdx m k, formWeight k y I J * u J y) x
      (stdBasis m p) = _
    rw [fderiv_fun_sum (fun J _ ↦ hd1 J), sum_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hga : DifferentiableAt ℝ (fun y ↦ formWeight k y I J) x :=
      ((contDiff_formWeight k I J).of_le
        (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero x
    have hua : DifferentiableAt ℝ (u J) x :=
      ((hu_smooth J).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero x
    rw [fderiv_fun_mul hga hua, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hsplit (x : Euc m) :
      ∑ I : MultiIdx m k, ∑ J : MultiIdx m k,
        formWeight k x I J *
          tangentFormCoord ((SmoothForm.hodgeLaplacian (stdOrientation m) hkl α).val x) I * u J x =
      (∑ I : MultiIdx m k,
        -(∑ p : Fin m, ∑ q : Fin m,
          fderiv ℝ (fun y ↦ gInv y p q * du I q y) x (stdBasis m p)) * w I x) +
      (∑ I : MultiIdx m k, ∑ J : MultiIdx m k, ∑ q : Fin m,
        (∑ K' : MultiIdx m k, formWeight k x K' J * hodgeCoeffB hkl x K' I q) *
          du I q x * u J x) +
      (∑ I : MultiIdx m k, ∑ J : MultiIdx m k, gardingZcoeff hkl I J x * u I x * u J x) := by
    simp_rw [formCoord_hodgeLaplacian_eq hm hkl α, mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun I _ ↦ ?_
        simp only [w, Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ ↦ by ring
      · calc ∑ K' : MultiIdx m k, ∑ J : MultiIdx m k,
              formWeight k x K' J *
                (∑ I : MultiIdx m k, ∑ q : Fin m, hodgeCoeffB hkl x K' I q * du I q x) * u J x
            = ∑ K' : MultiIdx m k, ∑ J : MultiIdx m k, ∑ I : MultiIdx m k, ∑ q : Fin m,
                formWeight k x K' J * hodgeCoeffB hkl x K' I q * du I q x * u J x := by
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun K' _ ↦ Finset.sum_congr rfl fun J _ ↦
                Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
          _ = ∑ I : MultiIdx m k, ∑ J : MultiIdx m k, ∑ q : Fin m, ∑ K' : MultiIdx m k,
                formWeight k x K' J * hodgeCoeffB hkl x K' I q * du I q x * u J x := by
              rw [Finset.sum_comm]
              conv_lhs =>
                enter [2, J]
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
              rw [Finset.sum_comm]
          _ = _ := by
              refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦
                Finset.sum_congr rfl fun q _ ↦ by simp_rw [Finset.sum_mul]
    · calc ∑ K' : MultiIdx m k, ∑ J : MultiIdx m k,
            formWeight k x K' J * (∑ I : MultiIdx m k, hodgeCoeffC hkl x K' I * u I x) * u J x
          = ∑ K' : MultiIdx m k, ∑ J : MultiIdx m k, ∑ I : MultiIdx m k,
              formWeight k x K' J * hodgeCoeffC hkl x K' I * u I x * u J x := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun K' _ ↦ Finset.sum_congr rfl fun J _ ↦
              Finset.sum_congr rfl fun I _ ↦ by ring
        _ = ∑ I : MultiIdx m k, ∑ J : MultiIdx m k, ∑ K' : MultiIdx m k,
              formWeight k x K' J * hodgeCoeffC hkl x K' I * u I x * u J x := by
            rw [Finset.sum_comm]
            conv_lhs =>
              enter [2, J]
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
        _ = _ := by
            refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ by
              simp only [gardingZcoeff, Finset.sum_mul]
  have hint1 (I : MultiIdx m k) :
      Integrable (fun x : Euc m ↦
        -(∑ p : Fin m, ∑ q : Fin m,
          fderiv ℝ (fun y ↦ gInv y p q * du I q y) x (stdBasis m p)) * w I x) := by
    have hcont : Continuous (fun x : Euc m ↦
        -(∑ p : Fin m, ∑ q : Fin m,
          fderiv ℝ (fun y ↦ gInv y p q * du I q y) x (stdBasis m p)) * w I x) :=
      ((continuous_finsetSum _ fun p _ ↦ continuous_finsetSum _ fun q _ ↦
        (((contDiff_gInv p q).mul (hdu_smooth I q)).fderiv_right (m := ∞)
          (by simp)).clm_apply contDiff_const |>.continuous).neg).mul (hw_smooth I).continuous
    exact hcont.integrable_of_hasCompactSupport (hw_supp I).mul_left
  have hint2 :
      Integrable (fun x : Euc m ↦
        ∑ I : MultiIdx m k, ∑ J : MultiIdx m k, ∑ q : Fin m,
          (∑ K' : MultiIdx m k, formWeight k x K' J * hodgeCoeffB hkl x K' I q) *
            du I q x * u J x) := by
    refine integrable_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun J _ ↦
      integrable_finsetSum _ fun q _ ↦ ?_
    have hcont : Continuous (fun x : Euc m ↦
        (∑ K' : MultiIdx m k, formWeight k x K' J * hodgeCoeffB hkl x K' I q) *
          du I q x * u J x) :=
      ((continuous_finsetSum _ fun K' _ ↦
        (contDiff_formWeight k K' J).continuous.mul
          (contDiff_hodgeCoeffB hkl K' I q).continuous).mul
        (hdu_smooth I q).continuous).mul (hu_smooth J).continuous
    exact hcont.integrable_of_hasCompactSupport (hu_supp J).mul_left
  have hint3 :
      Integrable (fun x : Euc m ↦
        ∑ I : MultiIdx m k, ∑ J : MultiIdx m k, gardingZcoeff hkl I J x * u I x * u J x) := by
    refine integrable_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun J _ ↦ ?_
    have hcont : Continuous (fun x : Euc m ↦ gardingZcoeff hkl I J x * u I x * u J x) :=
      ((continuous_gardingZcoeff hkl I J).mul (hu_smooth I).continuous).mul (hu_smooth J).continuous
    exact hcont.integrable_of_hasCompactSupport (hu_supp J).mul_left
  have hint1' (I : MultiIdx m k) :
      Integrable (fun x : Euc m ↦
        ∑ p : Fin m, ∑ q : Fin m,
          gInv x p q * du I q x * fderiv ℝ (w I) x (stdBasis m p)) := by
    refine integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ ?_
    have hcont : Continuous (fun x : Euc m ↦
        gInv x p q * du I q x * fderiv ℝ (w I) x (stdBasis m p)) :=
      ((contDiff_gInv p q).continuous.mul (hdu_smooth I q).continuous).mul
        (((hw_smooth I).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
    exact hcont.integrable_of_hasCompactSupport
      ((hw_supp I).fderiv_apply (𝕜 := ℝ) (stdBasis m p)).mul_left
  have h1s :
      Integrable (fun x : Euc m ↦ ∑ I : MultiIdx m k,
        -(∑ p : Fin m, ∑ q : Fin m,
          fderiv ℝ (fun y ↦ gInv y p q * du I q y) x (stdBasis m p)) * w I x) :=
    integrable_finsetSum _ fun I _ ↦ hint1 I
  have h12 :
      Integrable (fun x : Euc m ↦
        (∑ I : MultiIdx m k,
          -(∑ p : Fin m, ∑ q : Fin m,
            fderiv ℝ (fun y ↦ gInv y p q * du I q y) x (stdBasis m p)) * w I x) +
        (∑ I : MultiIdx m k, ∑ J : MultiIdx m k, ∑ q : Fin m,
          (∑ K' : MultiIdx m k, formWeight k x K' J * hodgeCoeffB hkl x K' I q) *
            du I q x * u J x)) :=
    h1s.add hint2
  have h1's :
      Integrable (fun x : Euc m ↦ ∑ I : MultiIdx m k,
        ∑ p : Fin m, ∑ q : Fin m,
          gInv x p q * du I q x * fderiv ℝ (w I) x (stdBasis m p)) :=
    integrable_finsetSum _ fun I _ ↦ hint1' I
  have h1'2 :
      Integrable (fun x : Euc m ↦
        (∑ I : MultiIdx m k, ∑ p : Fin m, ∑ q : Fin m,
          gInv x p q * du I q x * fderiv ℝ (w I) x (stdBasis m p)) +
        (∑ I : MultiIdx m k, ∑ J : MultiIdx m k, ∑ q : Fin m,
          (∑ K' : MultiIdx m k, formWeight k x K' J * hodgeCoeffB hkl x K' I q) *
            du I q x * u J x)) :=
    h1's.add hint2
  rw [integral_congr_ae (ae_of_all _ hsplit)]
  rw [integral_add h12 hint3, integral_add h1s hint2, integral_finsetSum _ fun I _ ↦ hint1 I]
  have hibp (I : MultiIdx m k) :
      ∫ x : Euc m,
        -(∑ p : Fin m, ∑ q : Fin m,
          fderiv ℝ (fun y ↦ gInv y p q * du I q y) x (stdBasis m p)) * w I x =
      ∫ x : Euc m,
        ∑ p : Fin m, ∑ q : Fin m,
          gInv x p q * du I q x * fderiv ℝ (w I) x (stdBasis m p) :=
    integral_neg_div_gInv_mul (hu_smooth I) (hw_smooth I) (Or.inl (hw_supp I))
  simp_rw [hibp]
  rw [← integral_finsetSum _ fun I _ ↦ hint1' I,
    ← integral_add h1's hint2, ← integral_add h1'2 hint3]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp_rw [hdw, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have hP :
      ∑ I : MultiIdx m k, ∑ p : Fin m, ∑ q : Fin m, ∑ J : MultiIdx m k,
        gInv x p q * du I q x * (formWeight k x I J * du J p x) =
      ∑ I : MultiIdx m k, ∑ J : MultiIdx m k, ∑ p : Fin m, ∑ q : Fin m,
        formWeight k x I J * gInv x p q * du I p x * du J q x := by
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    conv_lhs =>
      enter [2, p]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hsym : gInv x q p = gInv x p q := (gInv_isSymm x).apply p q
    rw [hsym]
    ring
  have hL1 :
      ∑ I : MultiIdx m k, ∑ p : Fin m, ∑ q : Fin m, ∑ J : MultiIdx m k,
        gInv x p q * du I q x *
          (fderiv ℝ (fun y ↦ formWeight k y I J) x (stdBasis m p) * u J x) =
      ∑ I : MultiIdx m k, ∑ J : MultiIdx m k, ∑ q : Fin m,
        (∑ p : Fin m, gInv x p q *
          fderiv ℝ (fun y ↦ formWeight k y I J) x (stdBasis m p)) * du I q x * u J x := by
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    conv_lhs =>
      enter [2, p]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hP, hL1]
  have hLsum :
      ∑ I : MultiIdx m k, ∑ J : MultiIdx m k, ∑ q : Fin m,
        gardingLcoeff hkl I J q x * du I q x * u J x =
      (∑ I : MultiIdx m k, ∑ J : MultiIdx m k, ∑ q : Fin m,
        (∑ p : Fin m, gInv x p q *
          fderiv ℝ (fun y ↦ formWeight k y I J) x (stdBasis m p)) * du I q x * u J x) +
      (∑ I : MultiIdx m k, ∑ J : MultiIdx m k, ∑ q : Fin m,
        (∑ K' : MultiIdx m k, formWeight k x K' J * hodgeCoeffB hkl x K' I q) *
          du I q x * u J x) := by
    simp only [gardingLcoeff, add_mul, Finset.sum_add_distrib]
  rw [hLsum]
  ring

/-- **Local Gårding inequality for the Hodge Laplacian on `(Euc m, g)`**: on every compact
subset `K ⊆ Euc m` (`m ≥ 1`), the `L²` energy of `α` controls the coordinate `H¹` seminorm
of every smooth `k`-form supported in `K`. -/
theorem garding_compactSupport (hm : 0 < m) {k l : ℕ} (hkl : k + l = m)
    {K : Set (Euc m)} (hK : IsCompact K) :
    ∃ c > 0, ∃ C ≥ 0, ∀ α : SmoothForm (𝓡 m) (Euc m) ℝ k,
      _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) α.val ⊆ K →
      c * ∫ x : Euc m, ∑ I : MultiIdx m k, ∑ p : Fin m,
          (fderiv ℝ (fun z ↦ tangentFormCoord (α.val z) I) x (stdBasis m p)) ^ 2 ≤
        integralTopForm (stdOrientation m)
          (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
            ((SmoothForm.hodgeLaplacian (stdOrientation m) hkl α).val x) (α.val x) •
            riemannianVolumeForm (stdOrientation m) x) +
        C * integralTopForm (stdOrientation m)
          (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k (α.val x) (α.val x) •
            riemannianVolumeForm (stdOrientation m) x) := by
  obtain ⟨cW, hcW, hW⟩ := exists_pos_forall_posDef_quadratic_bound hK
    (fun I J ↦ (contDiff_formWeight k I J).continuous) (fun x ↦ formWeight_posDef k x)
  obtain ⟨cG, hcG, hG⟩ := exists_pos_forall_posDef_quadratic_bound hK
    (fun p q ↦ (contDiff_gInv p q).continuous) (fun x ↦ gInv_posDef x)
  let Lcoeff (I J : MultiIdx m k) (q : Fin m) (x : Euc m) : ℝ := gardingLcoeff hkl I J q x
  let Zcoeff (I J : MultiIdx m k) (x : Euc m) : ℝ := gardingZcoeff hkl I J x
  have hLcont (t : MultiIdx m k × MultiIdx m k × Fin m) :
      Continuous (Lcoeff t.1 t.2.1 t.2.2) :=
    continuous_gardingLcoeff hkl t.1 t.2.1 t.2.2
  have hZcont (t : MultiIdx m k × MultiIdx m k) : Continuous (Zcoeff t.1 t.2) :=
    continuous_gardingZcoeff hkl t.1 t.2
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_nonneg_forall_abs_le hK hLcont
  obtain ⟨M₀, hM₀0, hM₀⟩ := exists_nonneg_forall_abs_le hK hZcont
  let N : ℝ := (Fintype.card (MultiIdx m k) : ℝ)
  let δ : ℝ := (cW * cG) / (2 * (N + 1) * (M₁ + 1))
  have hδ : 0 < δ := by positivity
  let C₁ : ℝ := N * (m : ℝ) * (M₁ + 1) * (1 / (4 * δ)) + N * M₀
  have hC₁ : 0 ≤ C₁ := by positivity
  let C : ℝ := C₁ / cW
  have hC : 0 ≤ C := div_nonneg hC₁ hcW.le
  refine ⟨(cW * cG) / 2, by positivity, C, hC, fun α hαK ↦ ?_⟩
  have hαsupp : IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) α.val) :=
    hK.of_isClosed_subset (isClosed_tsupport _) hαK
  have hu_smooth (I : MultiIdx m k) : ContDiff ℝ ∞ (fun x ↦ tangentFormCoord (α.val x) I) :=
    contDiff_tangentFormCoord α I
  have hu_supp (I : MultiIdx m k) :
      HasCompactSupport (fun x ↦ tangentFormCoord (α.val x) I) :=
    HasCompactSupport.of_support_subset_isCompact hK
      ((subset_closure.trans (tsupport_tangentFormCoord_subset α I)).trans hαK)
  let u (I : MultiIdx m k) (x : Euc m) : ℝ := tangentFormCoord (α.val x) I
  let du (I : MultiIdx m k) (p : Fin m) (x : Euc m) : ℝ :=
    fderiv ℝ (u I) x (stdBasis m p)
  have hdu_smooth (I : MultiIdx m k) (p : Fin m) : ContDiff ℝ ∞ (du I p) :=
    ((hu_smooth I).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdu_supp (I : MultiIdx m k) (p : Fin m) : HasCompactSupport (du I p) :=
    (hu_supp I).fderiv_apply (𝕜 := ℝ) (stdBasis m p)
  rw [integralTopForm_inner_eq_integral_formWeight _ α
        (hasCompactSupport_inner_right _ α hαsupp),
      integralTopForm_inner_eq_integral_formWeight α α
        (hasCompactSupport_inner_right α α hαsupp),
      garding_lhs_eq hm hkl α hu_supp, ← integral_const_mul, ← integral_const_mul]
  have hintG :
      Integrable (fun x : Euc m ↦
        (cW * cG) / 2 * ∑ I : MultiIdx m k, ∑ p : Fin m, (du I p x) ^ 2) := by
    refine Integrable.const_mul (integrable_finsetSum _ fun I _ ↦
      integrable_finsetSum _ fun p _ ↦ ?_) _
    exact ((hdu_smooth I p).continuous.pow 2).integrable_of_hasCompactSupport
      ((hdu_supp I p).comp_left (g := fun t : ℝ ↦ t ^ 2) (zero_pow two_ne_zero))
  have hintRHS1 :
      Integrable (fun x : Euc m ↦
        (∑ I : MultiIdx m k, ∑ J : MultiIdx m k, ∑ p : Fin m, ∑ q : Fin m,
            formWeight k x I J * gInv x p q * du I p x * du J q x) +
         (∑ I : MultiIdx m k, ∑ J : MultiIdx m k, ∑ q : Fin m,
            Lcoeff I J q x * du I q x * u J x) +
         (∑ I : MultiIdx m k, ∑ J : MultiIdx m k,
            Zcoeff I J x * u I x * u J x)) := by
    refine ((integrable_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun J _ ↦
      integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ ?_).add
      (integrable_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun J _ ↦
        integrable_finsetSum _ fun q _ ↦ ?_)).add
      (integrable_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun J _ ↦ ?_)
    · exact ((((contDiff_formWeight k I J).continuous.mul
        (contDiff_gInv p q).continuous).mul (hdu_smooth I p).continuous).mul
        (hdu_smooth J q).continuous).integrable_of_hasCompactSupport (hdu_supp J q).mul_left
    · exact (((hLcont (I, J, q)).mul (hdu_smooth I q).continuous).mul
        (hu_smooth J).continuous).integrable_of_hasCompactSupport (hu_supp J).mul_left
    · exact (((hZcont (I, J)).mul (hu_smooth I).continuous).mul
        (hu_smooth J).continuous).integrable_of_hasCompactSupport (hu_supp J).mul_left
  have hintRHS2 :
      Integrable (fun x : Euc m ↦
        C * ∑ I : MultiIdx m k, ∑ J : MultiIdx m k, formWeight k x I J * u I x * u J x) := by
    refine Integrable.const_mul (integrable_finsetSum _ fun I _ ↦
      integrable_finsetSum _ fun J _ ↦ ?_) _
    exact (((contDiff_formWeight k I J).continuous.mul (hu_smooth I).continuous).mul
      (hu_smooth J).continuous).integrable_of_hasCompactSupport (hu_supp J).mul_left
  rw [← integral_add hintRHS1 hintRHS2]
  refine integral_mono hintG (hintRHS1.add hintRHS2) fun x ↦ ?_
  by_cases hx : x ∈ K
  · have hP := kronecker_posDef_bound (gInv_isSymm x) hcW.le hcG.le (hW x hx) (hG x hx)
      (fun I p ↦ du I p x)
    have hLbd :
        -(∑ I : MultiIdx m k, ∑ J : MultiIdx m k, ∑ q : Fin m,
          Lcoeff I J q x * du I q x * u J x) ≤
        ((cW * cG) / 2) * (∑ I : MultiIdx m k, ∑ p : Fin m, (du I p x) ^ 2) +
        N * (m : ℝ) * (M₁ + 1) * (1 / (4 * δ)) * (∑ J : MultiIdx m k, (u J x) ^ 2) := by
      have h1 :
          -(∑ I : MultiIdx m k, ∑ J : MultiIdx m k, ∑ q : Fin m,
            Lcoeff I J q x * du I q x * u J x) ≤
          ∑ I : MultiIdx m k, ∑ J : MultiIdx m k, ∑ q : Fin m,
            (M₁ + 1) * (δ * (du I q x) ^ 2 + (1 / (4 * δ)) * (u J x) ^ 2) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun I _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun J _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun q _ ↦ ?_
        have hcoeff : |Lcoeff I J q x| ≤ M₁ + 1 := (hM₁ (I, J, q) x hx).trans (by linarith)
        calc -(Lcoeff I J q x * du I q x * u J x)
            ≤ |Lcoeff I J q x * (du I q x * u J x)| := by
              rw [← mul_assoc]; exact neg_le_abs _
          _ = |Lcoeff I J q x| * |du I q x * u J x| := abs_mul _ _
          _ ≤ (M₁ + 1) * (δ * (du I q x) ^ 2 + (1 / (4 * δ)) * (u J x) ^ 2) :=
              mul_le_mul hcoeff (abs_mul_le_young hδ) (abs_nonneg _) (by positivity)
      have h2 :
          ∑ I : MultiIdx m k, ∑ J : MultiIdx m k, ∑ q : Fin m,
            (M₁ + 1) * (δ * (du I q x) ^ 2 + (1 / (4 * δ)) * (u J x) ^ 2) =
          N * (M₁ + 1) * δ * (∑ I : MultiIdx m k, ∑ q : Fin m, (du I q x) ^ 2) +
          N * (m : ℝ) * (M₁ + 1) * (1 / (4 * δ)) * (∑ J : MultiIdx m k, (u J x) ^ 2) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · calc ∑ I : MultiIdx m k, ∑ J : MultiIdx m k, ∑ q : Fin m,
                (M₁ + 1) * (δ * (du I q x) ^ 2)
              = ∑ I : MultiIdx m k, N * ∑ q : Fin m, (M₁ + 1) * (δ * (du I q x) ^ 2) := by
                refine Finset.sum_congr rfl fun I _ ↦ ?_
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ = _ := by
                simp_rw [← Finset.mul_sum]
                ring
        · calc ∑ I : MultiIdx m k, ∑ J : MultiIdx m k, ∑ q : Fin m,
                (M₁ + 1) * (1 / (4 * δ) * (u J x) ^ 2)
              = N * ∑ J : MultiIdx m k,
                  (m : ℝ) * ((M₁ + 1) * (1 / (4 * δ) * (u J x) ^ 2)) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                congr 1
                refine Finset.sum_congr rfl fun J _ ↦ ?_
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = _ := by
                simp_rw [← Finset.mul_sum]
                ring
      have hcoeff_le : N * (M₁ + 1) * δ ≤ (cW * cG) / 2 := by
        have hN1 : (0 : ℝ) < N + 1 := by positivity
        have hM1 : (0 : ℝ) < M₁ + 1 := by positivity
        have hleN : N ≤ N + 1 := by linarith
        calc N * (M₁ + 1) * δ
            ≤ (N + 1) * (M₁ + 1) * δ := by
              gcongr
          _ = (cW * cG) / 2 := by
              simp only [δ]
              field_simp [hN1.ne', hM1.ne']
      refine h1.trans (h2.le.trans ?_)
      gcongr
    have hZbd :
        -(∑ I : MultiIdx m k, ∑ J : MultiIdx m k, Zcoeff I J x * u I x * u J x) ≤
        N * M₀ * ∑ I : MultiIdx m k, (u I x) ^ 2 := by
      have h1 :
          -(∑ I : MultiIdx m k, ∑ J : MultiIdx m k, Zcoeff I J x * u I x * u J x) ≤
          ∑ I : MultiIdx m k, ∑ J : MultiIdx m k, M₀ * ((u I x) ^ 2 + (u J x) ^ 2) / 2 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun I _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun J _ ↦ ?_
        have hab : |u I x * u J x| ≤ ((u I x) ^ 2 + (u J x) ^ 2) / 2 := by
          rw [abs_mul, ← sq_abs (u I x), ← sq_abs (u J x)]
          nlinarith [sq_nonneg (|u I x| - |u J x|)]
        calc -(Zcoeff I J x * u I x * u J x)
            ≤ |Zcoeff I J x * (u I x * u J x)| := by
              rw [← mul_assoc]; exact neg_le_abs _
          _ = |Zcoeff I J x| * |u I x * u J x| := abs_mul _ _
          _ ≤ M₀ * (((u I x) ^ 2 + (u J x) ^ 2) / 2) :=
              mul_le_mul (hM₀ (I, J) x hx) hab (abs_nonneg _) hM₀0
          _ = M₀ * ((u I x) ^ 2 + (u J x) ^ 2) / 2 := by ring
      have h2 :
          ∑ I : MultiIdx m k, ∑ J : MultiIdx m k, M₀ * ((u I x) ^ 2 + (u J x) ^ 2) / 2 =
          N * M₀ * ∑ I : MultiIdx m k, (u I x) ^ 2 := by
        have hsplitZ (I J : MultiIdx m k) :
            M₀ * ((u I x) ^ 2 + (u J x) ^ 2) / 2 =
            (M₀ / 2) * (u I x) ^ 2 + (M₀ / 2) * (u J x) ^ 2 := by
          ring
        simp_rw [hsplitZ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
      exact h1.trans h2.le
    have hWbd :
        C₁ * ∑ I : MultiIdx m k, (u I x) ^ 2 ≤
        C * ∑ I : MultiIdx m k, ∑ J : MultiIdx m k, formWeight k x I J * u I x * u J x := by
      have hWx := hW x hx (fun I ↦ u I x)
      have hmul := mul_le_mul_of_nonneg_left hWx hC
      have hCC : C * cW = C₁ := div_mul_cancel₀ C₁ hcW.ne'
      rwa [← mul_assoc, hCC] at hmul
    have hC1sum :
        C₁ * ∑ I : MultiIdx m k, (u I x) ^ 2 =
        N * (m : ℝ) * (M₁ + 1) * (1 / (4 * δ)) * (∑ J : MultiIdx m k, (u J x) ^ 2) +
        N * M₀ * ∑ I : MultiIdx m k, (u I x) ^ 2 := by
      simp only [C₁]; ring
    linarith
  · have hu0 (I : MultiIdx m k) : u I x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦
        hx (hαK (tsupport_tangentFormCoord_subset α I hmem))
    have hdu0 (I : MultiIdx m k) (p : Fin m) : du I p x = 0 := by
      have hnot : x ∉ tsupport (u I) := fun hmem ↦
        hx (hαK (tsupport_tangentFormCoord_subset α I hmem))
      simp only [du, fderiv_of_notMem_tsupport ℝ hnot, zero_apply]
    dsimp only [u, du] at hu0 hdu0 ⊢
    simp [hu0, hdu0]

/-! ### Section 4: Inverse-Weight Test Form and Scalar Divergence-Form Testing Identity -/

private def formWeightInvMulFun (k : ℕ) (I J : MultiIdx m k)
    (φ : C^∞⟮𝓡 m, Euc m; ℝ⟯) : C^∞⟮𝓡 m, Euc m; ℝ⟯ :=
  ⟨fun x ↦ formWeightInv k x I J * φ x,
    ((contDiff_formWeightInv k I J).mul
      (contMDiff_iff_contDiff.mp φ.contMDiff)).contMDiff⟩

private theorem formWeightInvMulFun_apply (k : ℕ) (I J : MultiIdx m k)
    (φ : C^∞⟮𝓡 m, Euc m; ℝ⟯) (x : Euc m) :
    formWeightInvMulFun k I J φ x = formWeightInv k x I J * φ x := by
  rfl

/-- Smooth `k`-form `β_J(x) = H⁻¹_{IJ}(x) φ(x)` constructed so that
`⟨α, β⟩_g vol_g = α_I φ dx`. -/
def invWeightTestForm (k : ℕ) (I : MultiIdx m k) (φ : C^∞⟮𝓡 m, Euc m; ℝ⟯) :
    SmoothForm (𝓡 m) (Euc m) ℝ k :=
  ∑ J : MultiIdx m k,
    SmoothForm.funSMulₗ (formWeightInvMulFun k I J φ) (stdBasisSmoothForm m k J)

theorem tangentFormCoord_invWeightTestForm (k : ℕ) (I J : MultiIdx m k)
    (φ : C^∞⟮𝓡 m, Euc m; ℝ⟯) (x : Euc m) :
    tangentFormCoord ((invWeightTestForm k I φ).val x) J = formWeightInv k x I J * φ x := by
  rw [invWeightTestForm, Submodule.coe_sum, Finset.sum_apply, tangentFormCoord_sum]
  rw [Finset.sum_eq_single J]
  · simp [congrFun (SmoothForm.coe_funSMulₗ _ _) x, tangentFormCoord_smul,
      tangentFormCoord_stdBasisSmoothForm, formWeightInvMulFun_apply]
  · intro K _ hKJ
    simp [congrFun (SmoothForm.coe_funSMulₗ _ _) x, tangentFormCoord_smul,
      tangentFormCoord_stdBasisSmoothForm, hKJ]
  · intro h; exact absurd (Finset.mem_univ J) h

theorem tsupport_invWeightTestForm_subset (k : ℕ) (I : MultiIdx m k)
    (φ : C^∞⟮𝓡 m, Euc m; ℝ⟯) :
    _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (invWeightTestForm k I φ).val ⊆
      tsupport (φ : Euc m → ℝ) := by
  refine closure_minimal (fun x hx ↦ subset_closure fun hφ0 ↦ hx ?_) (isClosed_tsupport _)
  change (invWeightTestForm k I φ).val x = 0
  rw [invWeightTestForm, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun J _ ↦ ?_
  rw [congrFun (SmoothForm.coe_funSMulₗ _ _) x, formWeightInvMulFun_apply, hφ0, mul_zero,
    zero_smul]

theorem hasCompactSupport_invWeightTestForm (k : ℕ) (I : MultiIdx m k)
    (φ : C^∞⟮𝓡 m, Euc m; ℝ⟯) (hsupp : HasCompactSupport (φ : Euc m → ℝ)) :
    IsCompact
      (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (invWeightTestForm k I φ).val) :=
  hsupp.isCompact.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_invWeightTestForm_subset k I φ)

/-- Testing any smooth `k`-form `α` against `invWeightTestForm k I φ` extracts `∫ α_I φ`. -/
theorem integralTopForm_inner_invWeightTestForm {k : ℕ}
    (α : SmoothForm (𝓡 m) (Euc m) ℝ k) (I : MultiIdx m k)
    (φ : C^∞⟮𝓡 m, Euc m; ℝ⟯) (hsupp : HasCompactSupport (φ : Euc m → ℝ)) :
    integralTopForm (stdOrientation m)
      (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
        (α.val x) ((invWeightTestForm k I φ).val x) •
        riemannianVolumeForm (stdOrientation m) x) =
    ∫ x : Euc m, tangentFormCoord (α.val x) I * φ x := by
  rw [integralTopForm_inner_eq_integral_formWeight α (invWeightTestForm k I φ)
    (hasCompactSupport_inner_right α _ (hasCompactSupport_invWeightTestForm k I φ hsupp))]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  simp_rw [tangentFormCoord_invWeightTestForm]
  have hrow (K : MultiIdx m k) :
      ∑ J : MultiIdx m k, formWeight k x K J * formWeightInv k x I J =
        if K = I then 1 else 0 := by
    have hmul := congrFun (congrFun (formWeight_mul_inv k x) K) I
    simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [(formWeightInv_isSymm k x).apply I J]
  calc ∑ K : MultiIdx m k, ∑ J : MultiIdx m k,
        formWeight k x K J * tangentFormCoord (α.val x) K * (formWeightInv k x I J * φ x)
      = ∑ K : MultiIdx m k,
          (∑ J : MultiIdx m k, formWeight k x K J * formWeightInv k x I J) *
            (tangentFormCoord (α.val x) K * φ x) := by
        refine Finset.sum_congr rfl fun K _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun J _ ↦ by ring
    _ = tangentFormCoord (α.val x) I * φ x := by
        simp only [hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]

/-- **Scalar divergence-form weak testing identity for the Hodge Laplacian**: testing `Δ α`
against `invWeightTestForm k I φ` produces the exact weak form of the scalar divergence-form
elliptic operator `-∂_p(g^{pq} ∂_q α_I)` plus smooth lower-order coupling terms. -/
theorem integralTopForm_inner_hodgeLaplacian_invWeightTestForm (hm : 0 < m)
    {k l : ℕ} (hkl : k + l = m) (α : SmoothForm (𝓡 m) (Euc m) ℝ k)
    (I : MultiIdx m k) (φ : C^∞⟮𝓡 m, Euc m; ℝ⟯)
    (hsupp : HasCompactSupport (φ : Euc m → ℝ)) :
    integralTopForm (stdOrientation m)
      (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
        ((SmoothForm.hodgeLaplacian (stdOrientation m) hkl α).val x)
        ((invWeightTestForm k I φ).val x) •
        riemannianVolumeForm (stdOrientation m) x) =
    ∫ x : Euc m,
      ((∑ p : Fin m, ∑ q : Fin m,
        gInv x p q * fderiv ℝ (fun z ↦ tangentFormCoord (α.val z) I) x (stdBasis m q) *
          fderiv ℝ (φ : Euc m → ℝ) x (stdBasis m p)) +
      (∑ J : MultiIdx m k, ∑ q : Fin m,
        hodgeCoeffB hkl x I J q *
          fderiv ℝ (fun z ↦ tangentFormCoord (α.val z) J) x (stdBasis m q) +
       ∑ J : MultiIdx m k,
        hodgeCoeffC hkl x I J * tangentFormCoord (α.val x) J) * φ x) := by
  rw [integralTopForm_inner_invWeightTestForm
    (SmoothForm.hodgeLaplacian (stdOrientation m) hkl α) I φ hsupp]
  have hφ_smooth : ContDiff ℝ ∞ (φ : Euc m → ℝ) := contMDiff_iff_contDiff.mp φ.contMDiff
  have hu_smooth (J : MultiIdx m k) : ContDiff ℝ ∞ (fun z ↦ tangentFormCoord (α.val z) J) :=
    contDiff_tangentFormCoord α J
  have hint1 :
      Integrable (fun x : Euc m ↦
        -(∑ p : Fin m, ∑ q : Fin m,
          fderiv ℝ (fun y ↦ gInv y p q *
            fderiv ℝ (fun z ↦ tangentFormCoord (α.val z) I) y (stdBasis m q)) x
            (stdBasis m p)) * φ x) := by
    have hcont : Continuous (fun x : Euc m ↦
        -(∑ p : Fin m, ∑ q : Fin m,
          fderiv ℝ (fun y ↦ gInv y p q *
            fderiv ℝ (fun z ↦ tangentFormCoord (α.val z) I) y (stdBasis m q)) x
            (stdBasis m p)) * φ x) :=
      ((continuous_finsetSum _ fun p _ ↦ continuous_finsetSum _ fun q _ ↦
        ((((contDiff_gInv p q).mul
          (((hu_smooth I).fderiv_right (m := ∞) (by simp)).clm_apply
            contDiff_const)).fderiv_right (m := ∞) (by simp)).clm_apply
          contDiff_const).continuous).neg).mul hφ_smooth.continuous
    exact hcont.integrable_of_hasCompactSupport hsupp.mul_left
  have hint2 :
      Integrable (fun x : Euc m ↦
        (∑ J : MultiIdx m k, ∑ q : Fin m,
          hodgeCoeffB hkl x I J q *
            fderiv ℝ (fun z ↦ tangentFormCoord (α.val z) J) x (stdBasis m q) +
         ∑ J : MultiIdx m k,
          hodgeCoeffC hkl x I J * tangentFormCoord (α.val x) J) * φ x) := by
    have hcont : Continuous (fun x : Euc m ↦
        (∑ J : MultiIdx m k, ∑ q : Fin m,
          hodgeCoeffB hkl x I J q *
            fderiv ℝ (fun z ↦ tangentFormCoord (α.val z) J) x (stdBasis m q) +
         ∑ J : MultiIdx m k,
          hodgeCoeffC hkl x I J * tangentFormCoord (α.val x) J) * φ x) :=
      (((continuous_finsetSum _ fun J _ ↦ continuous_finsetSum _ fun q _ ↦
        (contDiff_hodgeCoeffB hkl I J q).continuous.mul
          (((hu_smooth J).fderiv_right (m := ∞) (by simp)).clm_apply
            contDiff_const).continuous).add
        (continuous_finsetSum _ fun J _ ↦
          (contDiff_hodgeCoeffC hkl I J).continuous.mul
            (hu_smooth J).continuous)).mul hφ_smooth.continuous)
    exact hcont.integrable_of_hasCompactSupport hsupp.mul_left
  have hint1' :
      Integrable (fun x : Euc m ↦
        ∑ p : Fin m, ∑ q : Fin m,
          gInv x p q * fderiv ℝ (fun z ↦ tangentFormCoord (α.val z) I) x (stdBasis m q) *
            fderiv ℝ (φ : Euc m → ℝ) x (stdBasis m p)) := by
    refine integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ ?_
    have hcont : Continuous (fun x : Euc m ↦
        gInv x p q * fderiv ℝ (fun z ↦ tangentFormCoord (α.val z) I) x (stdBasis m q) *
          fderiv ℝ (φ : Euc m → ℝ) x (stdBasis m p)) :=
      ((contDiff_gInv p q).continuous.mul
        (((hu_smooth I).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous).mul
        ((hφ_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
    exact hcont.integrable_of_hasCompactSupport
      (hsupp.fderiv_apply (𝕜 := ℝ) (stdBasis m p)).mul_left
  have hrew : (fun x : Euc m ↦
      tangentFormCoord ((SmoothForm.hodgeLaplacian (stdOrientation m) hkl α).val x) I * φ x) =
      fun x : Euc m ↦
        (-(∑ p : Fin m, ∑ q : Fin m,
          fderiv ℝ (fun y ↦ gInv y p q *
            fderiv ℝ (fun z ↦ tangentFormCoord (α.val z) I) y (stdBasis m q)) x
            (stdBasis m p)) * φ x) +
        (∑ J : MultiIdx m k, ∑ q : Fin m,
          hodgeCoeffB hkl x I J q *
            fderiv ℝ (fun z ↦ tangentFormCoord (α.val z) J) x (stdBasis m q) +
         ∑ J : MultiIdx m k,
          hodgeCoeffC hkl x I J * tangentFormCoord (α.val x) J) * φ x := by
    funext x
    rw [formCoord_hodgeLaplacian_eq hm hkl α I x]
    ring
  rw [hrew, integral_add hint1 hint2,
    integral_neg_div_gInv_mul (hu_smooth I) hφ_smooth (Or.inl hsupp),
    ← integral_add hint1' hint2]

end GårdingAndTesting

end HodgeLocal

end TauCeti
