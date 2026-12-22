/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.LocallyConvex.WithSeminorms
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Prod
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Pi.Oscillator
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Pi.Parseval
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Complex
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Seminorm

/-!
# Fréchet Structure, Hermite Expansion, and Nuclearity of Schwartz Space

Completeness and Fréchet structure of `𝓢(E, F)`, multidimensional Hermite Schwartz functions
`SchwartzMap.hermitePiSchwartz`, rapid decay of Hermite coefficients via the harmonic oscillator,
unconditional Hermite expansion in `𝓢(EuclideanSpace ℝ (Fin d), ℂ)`, and nuclearity
(`IsNuclearSpace`) and Schwartz locally convex structure (`IsSchwartzSpace`).

## Main declarations

- `WithSeminorms.seminorm_le_tsum_of_hasSum`
- `SchwartzMap.instCompleteSpace`, `SchwartzMap.isFrechetSpace`
- `SchwartzMap.hermitePiSchwartz`, `SchwartzMap.exists_seminorm_hermitePiSchwartz_le`
- `SchwartzMap.hermiteCoeffCLM`, `SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz`,
  `SchwartzMap.exists_pow_mul_norm_hermiteCoeffCLM_le`
- `SchwartzMap.summable_inv_one_add_sum_pow`, `SchwartzMap.hasSum_hermite_expansion`
- `SchwartzMap.isNuclearSpace`, `SchwartzMap.isSchwartzSpace`,
  `SchwartzMap.hermitePiSchwartz_zero_ne_zero`, `SchwartzMap.nontrivial_euclideanSpace`
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal Laplacian LineDeriv NNReal
  SchwartzMap Uniformity

/-! ### Continuous seminorm bound for unconditionally convergent series -/

namespace WithSeminorms

variable {𝕜 E κ : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]

/-- Continuous seminorm triangle inequality for unconditionally convergent series. -/
theorem seminorm_le_tsum_of_hasSum {q : Seminorm 𝕜 E} (hq : Continuous q) {u : κ → E} {x : E}
    (hux : HasSum u x) (hsum : Summable fun a ↦ q (u a)) : q x ≤ ∑' a, q (u a) :=
  le_of_tendsto ((hq.tendsto x).comp hux) (Filter.Eventually.of_forall fun s ↦
    (Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) s u).trans
      (hsum.sum_le_tsum s fun _ _ ↦ apply_nonneg q _))

end WithSeminorms

/-! ### Completeness and Fréchet structure of `𝓢(E, F)` -/

namespace SchwartzMap

section Completeness

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def weightedDerivBCF (k n : ℕ) (f : 𝓢(E, F)) :
    E →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) F :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ ‖x‖ ^ k • iteratedFDeriv ℝ n f x,
      (continuous_norm.pow k).smul ((f.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top))⟩
    (2 * SchwartzMap.seminorm ℝ k n f) fun x y ↦ by
      rw [dist_eq_norm]
      change ‖‖x‖ ^ k • iteratedFDeriv ℝ n f x - ‖y‖ ^ k • iteratedFDeriv ℝ n f y‖ ≤ _
      have hpt : ∀ z : E, ‖‖z‖ ^ k • iteratedFDeriv ℝ n f z‖ ≤ SchwartzMap.seminorm ℝ k n f :=
        fun z ↦ by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; exact f.le_seminorm ℝ k n z
      exact (norm_sub_le _ _).trans (by linarith [hpt x, hpt y])

private theorem norm_weightedDerivBCF (k n : ℕ) (f : 𝓢(E, F)) :
    ‖weightedDerivBCF k n f‖ = SchwartzMap.seminorm ℝ k n f := by
  apply le_antisymm
  · rw [BoundedContinuousFunction.norm_le (apply_nonneg _ _)]
    intro x; change ‖‖x‖ ^ k • iteratedFDeriv ℝ n f x‖ ≤ SchwartzMap.seminorm ℝ k n f
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; exact f.le_seminorm ℝ k n x
  · refine f.seminorm_le_bound ℝ k n (norm_nonneg _) fun x ↦ ?_
    simpa [weightedDerivBCF, norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) k)] using
      (weightedDerivBCF k n f).norm_coe_le_norm x

private noncomputable def weightedDerivPiLM :
    𝓢(E, F) →ₗ[ℝ]
      ∀ kn : ℕ × ℕ, E →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin kn.2 ↦ E) F where
  toFun f kn := weightedDerivBCF kn.1 kn.2 f
  map_add' f g := funext fun ⟨k, n⟩ ↦ by
    ext x v
    have hadd := iteratedFDeriv_add_apply ((f.smooth ⊤).contDiffAt.of_le (mod_cast le_top))
      ((g.smooth ⊤).contDiffAt.of_le (mod_cast le_top)) (x := x) (i := n)
    change (‖x‖ ^ k • iteratedFDeriv ℝ n (⇑f + ⇑g) x) v =
      (‖x‖ ^ k • iteratedFDeriv ℝ n f x) v + (‖x‖ ^ k • iteratedFDeriv ℝ n g x) v
    rw [hadd, smul_add, add_apply]
  map_smul' c f := funext fun ⟨k, n⟩ ↦ by
    ext x v
    have hsmul := iteratedFDeriv_const_smul_apply
      ((f.smooth ⊤).contDiffAt.of_le (mod_cast le_top)) (a := c) (x := x) (i := n)
    change (‖x‖ ^ k • iteratedFDeriv ℝ n (c • ⇑f) x) v =
      c • (‖x‖ ^ k • iteratedFDeriv ℝ n f x) v
    rw [hsmul, smul_comm, smul_apply]

private theorem isUniformInducing_weightedDerivPiLM :
    IsUniformInducing (weightedDerivPiLM (E := E) (F := F)) := by
  have hpi := (withSeminorms_pi (𝕜 := ℝ)
    (E := fun kn : ℕ × ℕ ↦ E →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin kn.2 ↦ E) F)
    fun kn ↦ norm_withSeminorms ℝ _).congr_equiv (Equiv.sigmaPUnit (ℕ × ℕ)).symm
  have hind := schwartz_withSeminorms ℝ E F
  have hnhds : 𝓝 (0 : 𝓢(E, F)) =
      (𝓝 (0 : ∀ kn : ℕ × ℕ, E →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin kn.2 ↦ E) F)).comap
        weightedDerivPiLM := by
    rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 hind,
      (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 hpi, Filter.comap_iInf]
    refine iInf_congr fun ⟨k, n⟩ ↦ ?_
    rw [Filter.comap_comap]; congr 1; ext f; exact (norm_weightedDerivBCF k n f).symm
  rw [isUniformInducing_iff_uniformSpace]; apply UniformSpace.ext
  change Filter.comap (Prod.map weightedDerivPiLM weightedDerivPiLM) (𝓤 _) = 𝓤 𝓢(E, F)
  rw [uniformity_eq_comap_nhds_zero, uniformity_eq_comap_nhds_zero, Filter.comap_comap, hnhds,
    Filter.comap_comap]
  congr 1; funext ⟨f, g⟩; exact (map_sub weightedDerivPiLM g f).symm

/-- Every Schwartz space `𝓢(E, F)` with complete target `F` is a complete uniform space. -/
instance instCompleteSpace [CompleteSpace F] : CompleteSpace 𝓢(E, F) := by
  refine ⟨fun {l} hl ↦ ?_⟩
  have := hl.1
  have huni := isUniformInducing_weightedDerivPiLM (E := E) (F := F)
  obtain ⟨g, hg⟩ := CompleteSpace.complete (hl.map huni.uniformContinuous)
  have hunif (k n : ℕ) :
      TendstoUniformly (fun f : 𝓢(E, F) ↦ ⇑(weightedDerivBCF k n f)) (g (k, n)) l :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (tendsto_pi_nhds.1 hg (k, n))
  have hderiv (n : ℕ) :
      TendstoUniformly (fun f : 𝓢(E, F) ↦ iteratedFDeriv ℝ n f) (g (0, n)) l :=
    (tendstoUniformly_congr (Eventually.of_forall fun f ↦ by
      ext x v; change (‖x‖ ^ 0 • iteratedFDeriv ℝ n f x) v = _; simp)).1 (hunif 0 n)
  let h : E → F := fun x ↦ (g (0, 0) x).curry0
  have hlim (x : E) : Tendsto (fun f : 𝓢(E, F) ↦ f x) l (𝓝 (h x)) := by
    simpa [Function.comp_def, h] using
      ((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto _).comp ((hderiv 0).tendsto_at x)
  have hp : HasFTaylorSeriesUpTo (⊤ : ℕ∞) h fun x n ↦ g (0, n) x :=
    .of_tendstoLocallyUniformly (fun f ↦ (f.smooth (⊤ : ℕ∞)).ftaylorSeries)
      (fun m _ ↦ (hderiv m).tendstoLocallyUniformly) hlim
  have hweight (k n : ℕ) (x : E) : ‖x‖ ^ k • iteratedFDeriv ℝ n h x = g (k, n) x := by
    rw [← hp.eq_iteratedFDeriv (mod_cast le_top) x]
    exact tendsto_nhds_unique (((hderiv n).tendsto_at x).const_smul (‖x‖ ^ k))
      ((hunif k n).tendsto_at x)
  let f₀ : 𝓢(E, F) :=
    { toFun := h
      smooth' := hp.contDiff
      decay' := fun k n ↦ ⟨‖g (k, n)‖, fun x ↦ by
        have hle := (g (k, n)).norm_coe_le_norm x
        rwa [← hweight k n x, norm_smul, Real.norm_of_nonneg (by positivity)] at hle⟩ }
  have hf₀ : weightedDerivPiLM f₀ = g := funext fun ⟨k, n⟩ ↦ by
    ext x : 1; exact hweight k n x
  exact ⟨f₀, huni.isInducing.tendsto_nhds_iff.2 (hf₀ ▸ hg)⟩

/-- Every Schwartz space `𝓢(E, F)` over a nontrivially normed field `𝕜` with complete target `F`
is a Fréchet space (`IsFrechetSpace 𝕜 𝓢(E, F)`). -/
theorem isFrechetSpace {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] [CompleteSpace F] :
    IsFrechetSpace 𝕜 𝓢(E, F) :=
  IsFrechetSpace.of_withSeminorms (schwartz_withSeminorms 𝕜 E F)

end Completeness

/-! ### Multidimensional Hermite Schwartz functions and polynomial seminorm bounds -/

section HermitePiSchwartz

private noncomputable def euclidSuccCLE (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
  ({ toFun := fun x ↦ (x 0, WithLp.toLp 2 fun i : Fin d ↦ x i.succ)
     invFun := fun p ↦ WithLp.toLp 2 (Fin.cons p.1 (WithLp.ofLp p.2))
     left_inv := fun x ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
     right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
     map_add' := fun _ _ ↦ by ext <;> simp, map_smul' := fun _ _ ↦ by ext <;> simp } :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin d)).toContinuousLinearEquiv

private theorem seminorm_prodSMul_le {D E F : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    (ψ : 𝓢(D, ℝ)) (u : 𝓢(E, F)) (k m : ℕ) :
    SchwartzMap.seminorm ℂ k m (prodSMul ψ u) ≤
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        (SchwartzMap.seminorm ℝ k i ψ * SchwartzMap.seminorm ℂ 0 (m - i) u +
          SchwartzMap.seminorm ℝ 0 i ψ * SchwartzMap.seminorm ℂ k (m - i) u) := by
  let f₁ := ContinuousLinearMap.fst ℝ D E; let f₂ := ContinuousLinearMap.snd ℝ D E
  refine (prodSMul ψ u).seminorm_le_bound ℂ k m (Finset.sum_nonneg fun _ _ ↦ by positivity)
    fun z ↦ ?_
  have hz : ‖z‖ ^ k ≤ ‖z.1‖ ^ k + ‖z.2‖ ^ k := by
    rw [Prod.norm_def]; rcases le_total ‖z.1‖ ‖z.2‖ with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  rw [coe_prodSMul]
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le ((ψ.smooth ⊤).comp f₁.contDiff)
    ((u.smooth ⊤).comp f₂.contDiff) z (by exact_mod_cast le_top)) (by positivity)).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have h₁ := (f₁.norm_iteratedFDeriv_comp_right_le (ψ.smooth ⊤) z (i := i)
    (WithTop.coe_le_coe.2 le_top)).trans (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ D E)))
  have h₂ := (f₂.norm_iteratedFDeriv_comp_right_le (u.smooth ⊤) z (i := m - i)
    (WithTop.coe_le_coe.2 le_top)).trans (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ D E)))
  have a₁ := ψ.le_seminorm ℝ k i z.1; have a₂ := ψ.le_seminorm ℝ 0 i z.1
  have b₁ := u.le_seminorm ℂ 0 (m - i) z.2; have b₂ := u.le_seminorm ℂ k (m - i) z.2
  simp only [pow_zero, one_mul] at a₂ b₁
  calc ‖z‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (ψ ∘ f₁) z‖ *
        ‖iteratedFDeriv ℝ (m - i) (u ∘ f₂) z‖)
      ≤ (‖z.1‖ ^ k + ‖z.2‖ ^ k) * ((m.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i ψ z.1‖ * ‖iteratedFDeriv ℝ (m - i) u z.2‖) := by
        gcongr ?_ * (_ * ?_ * ?_); exacts [h₁, h₂]
    _ = (m.choose i : ℝ) *
          ((‖z.1‖ ^ k * ‖iteratedFDeriv ℝ i ψ z.1‖) * ‖iteratedFDeriv ℝ (m - i) u z.2‖ +
            ‖iteratedFDeriv ℝ i ψ z.1‖ * (‖z.2‖ ^ k * ‖iteratedFDeriv ℝ (m - i) u z.2‖)) := by ring
    _ ≤ _ := by gcongr

private noncomputable def constOneFinZero : 𝓢(EuclideanSpace ℝ (Fin 0), ℂ) where
  toFun _ := 1
  smooth' := contDiff_const
  decay' k n := ⟨‖iteratedFDeriv ℝ n (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (1 : ℂ)) 0‖, fun x ↦ by
    rw [Subsingleton.elim x 0]; rcases k with _ | k <;> simp [zero_pow]⟩

/-- The multidimensional Hermite Schwartz function `Ψ_α(x) = ∏ i, ψ_{α i}(x i)` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def hermitePiSchwartz :
    ∀ (d : ℕ) (_ : Fin d → ℕ), 𝓢(EuclideanSpace ℝ (Fin d), ℂ)
  | 0, _ => constOneFinZero
  | d + 1, α =>
    compCLMOfContinuousLinearEquiv ℂ (euclidSuccCLE d)
      (prodSMul (TauCeti.hermiteSchwartzMap (α 0)) (hermitePiSchwartz d (fun i ↦ α i.succ)))

/-- Pointwise evaluation of `SchwartzMap.hermitePiSchwartz`: `Ψ_α(x) = ∏ i, (ψ_{α i}(x i) : ℂ)`. -/
@[simp, grind =]
theorem hermitePiSchwartz_apply :
    ∀ (d : ℕ) (α : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)),
      hermitePiSchwartz d α x =
        ∏ i : Fin d, ((TauCeti.hermiteFunction (α i) (x i) : ℝ) : ℂ)
  | 0, _, _ => rfl
  | d + 1, α, x => by
    rw [hermitePiSchwartz, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      prodSMul_apply, Fin.prod_univ_succ]
    change TauCeti.hermiteSchwartzMap (α 0) (x 0) •
        hermitePiSchwartz d (fun i ↦ α i.succ) (WithLp.toLp 2 fun i ↦ x i.succ) = _
    rw [TauCeti.hermiteSchwartzMap_apply, hermitePiSchwartz_apply d, Complex.real_smul]

private theorem one_le_one_add_sum (d : ℕ) (α : Fin d → ℕ) :
    (1 : ℝ) ≤ 1 + ∑ i : Fin d, (α i : ℝ) := by
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ Nat.cast_nonneg (α := ℝ) (α i)]

/-- Polynomial growth of every Schwartz seminorm of `hermitePiSchwartz d α` in the multi-index
weight `1 + ∑ i, α i`. -/
theorem exists_seminorm_hermitePiSchwartz_le :
    ∀ (d k m : ℕ), ∃ C > 0, ∃ N : ℕ, ∀ α : Fin d → ℕ,
      SchwartzMap.seminorm ℂ k m (hermitePiSchwartz d α) ≤
        C * (1 + ∑ i : Fin d, (α i : ℝ)) ^ N
  | 0, k, m =>
    ⟨SchwartzMap.seminorm ℂ k m constOneFinZero + 1, by positivity, 0, fun _ ↦ by
      simp [hermitePiSchwartz]⟩
  | d + 1, k, m => by
    obtain ⟨s, D, -, hs⟩ := Seminorm.bound_of_continuous
      (schwartz_withSeminorms ℂ (ℝ × EuclideanSpace ℝ (Fin d)) ℂ)
      ((SchwartzMap.seminorm ℂ k m).comp
        (compCLMOfContinuousLinearEquiv ℂ (euclidSuccCLE d)).toLinearMap)
      (((schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin (d + 1))) ℂ).continuous_seminorm
        (k, m)).comp (compCLMOfContinuousLinearEquiv ℂ (euclidSuccCLE d)).continuous)
    have hprod_le : ∀ k₁ m₁ k₂ m₂ : ℕ, ∃ C > 0, ∃ N : ℕ, ∀ α : Fin (d + 1) → ℕ,
        SchwartzMap.seminorm ℝ k₁ m₁ (TauCeti.hermiteSchwartzMap (α 0)) *
          SchwartzMap.seminorm ℂ k₂ m₂ (hermitePiSchwartz d (fun j ↦ α j.succ)) ≤
            C * (1 + ∑ j : Fin (d + 1), (α j : ℝ)) ^ N := fun k₁ m₁ k₂ m₂ ↦ by
      obtain ⟨C₁, N₁, hC₁, h1⟩ := TauCeti.exists_seminorm_hermiteSchwartzMap_le k₁ m₁
      obtain ⟨C₂, hC₂, N₂, h2⟩ := exists_seminorm_hermitePiSchwartz_le d k₂ m₂
      refine ⟨(C₁ + 1) * C₂, by positivity, N₁ + N₂, fun α ↦ ?_⟩
      set W : ℝ := 1 + ∑ j : Fin (d + 1), (α j : ℝ)
      have h0_le : 1 + (α 0 : ℝ) ≤ W := by
        linarith [Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (α := ℝ) (α j))
          (Finset.mem_univ (0 : Fin (d + 1)))]
      have htail_le : 1 + ∑ j : Fin d, (α j.succ : ℝ) ≤ W := by
        linarith [Fin.sum_univ_succ (fun j : Fin (d + 1) ↦ (α j : ℝ)),
          Nat.cast_nonneg (α := ℝ) (α 0)]
      calc _ ≤ (C₁ * (1 + (α 0 : ℝ)) ^ N₁) *
            (C₂ * (1 + ∑ j : Fin d, (α j.succ : ℝ)) ^ N₂) :=
            mul_le_mul (h1 (α 0)) (h2 _) (apply_nonneg _ _) (by positivity)
        _ ≤ ((C₁ + 1) * W ^ N₁) * (C₂ * W ^ N₂) := by gcongr; linarith
        _ = (C₁ + 1) * C₂ * W ^ (N₁ + N₂) := by rw [pow_add]; ring
    have hpair : ∀ p : ℕ × ℕ, ∃ C > 0, ∃ N : ℕ, ∀ α : Fin (d + 1) → ℕ,
        SchwartzMap.seminorm ℂ p.1 p.2
          (prodSMul (TauCeti.hermiteSchwartzMap (α 0))
            (hermitePiSchwartz d (fun i ↦ α i.succ))) ≤
          C * (1 + ∑ i : Fin (d + 1), (α i : ℝ)) ^ N := fun ⟨k', m'⟩ ↦ by
      choose Ca hCa Na ha using fun i ↦ hprod_le k' i 0 (m' - i)
      choose Cb hCb Nb hb using fun i ↦ hprod_le 0 i k' (m' - i)
      let N := (Finset.range (m' + 1)).sup fun i ↦ max (Na i) (Nb i)
      let C := ∑ i ∈ Finset.range (m' + 1), (m'.choose i : ℝ) * (Ca i + Cb i)
      have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ ↦
        mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hCa i).le (hCb i).le)
      refine ⟨C + 1, by positivity, N, fun α ↦ (seminorm_prodSMul_le _ _ k' m').trans ?_⟩
      set W : ℝ := 1 + ∑ j : Fin (d + 1), (α j : ℝ)
      have hW1 : 1 ≤ W := one_le_one_add_sum (d + 1) α
      calc _ ≤ ∑ i ∈ Finset.range (m' + 1), (m'.choose i : ℝ) * ((Ca i + Cb i) * W ^ N) := by
            refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hiN := Finset.le_sup (f := fun j ↦ max (Na j) (Nb j)) hi
            linarith [(ha i α).trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hW1 ((le_max_left _ _).trans hiN)) (hCa i).le),
              (hb i α).trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hW1 ((le_max_right _ _).trans hiN)) (hCb i).le)]
        _ = C * W ^ N := by simp only [C, Finset.sum_mul, mul_assoc]
        _ ≤ (C + 1) * W ^ N := by nlinarith [one_le_pow₀ hW1 (n := N)]
    choose Cp hCp Np hpp using hpair
    let N := s.sup Np
    have hsumC : 0 ≤ ∑ p ∈ s, Cp p := Finset.sum_nonneg fun p _ ↦ (hCp p).le
    refine ⟨(D : ℝ) * (∑ p ∈ s, Cp p) + 1, by positivity, N, fun α ↦ ?_⟩
    set W : ℝ := 1 + ∑ j : Fin (d + 1), (α j : ℝ)
    have hW1 : 1 ≤ W := one_le_one_add_sum (d + 1) α
    have hsup_le : (s.sup (schwartzSeminormFamily ℂ (ℝ × EuclideanSpace ℝ (Fin d)) ℂ))
        (prodSMul (TauCeti.hermiteSchwartzMap (α 0))
          (hermitePiSchwartz d (fun i ↦ α i.succ))) ≤ (∑ p ∈ s, Cp p) * W ^ N :=
      Seminorm.finset_sup_apply_le (mul_nonneg hsumC (by positivity)) fun p hp ↦
        (hpp p α).trans <| (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hW1 (Finset.le_sup (f := Np) hp)) (hCp p).le).trans <|
          mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun q _ ↦ (hCp q).le) hp) (by positivity)
    have hstep := hs (prodSMul (TauCeti.hermiteSchwartzMap (α 0))
      (hermitePiSchwartz d (fun i ↦ α i.succ)))
    change SchwartzMap.seminorm ℂ k m (hermitePiSchwartz (d + 1) α) ≤ _ at hstep
    nlinarith [hstep.trans (mul_le_mul_of_nonneg_left hsup_le D.coe_nonneg),
      one_le_pow₀ hW1 (n := N)]

end HermitePiSchwartz

/-! ### Hermite coefficients, harmonic oscillator, and rapid decay -/

section HermiteCoeff

/-- The `α`-th multidimensional Hermite coefficient functional on
`𝓢(EuclideanSpace ℝ (Fin d), ℂ)`, given by `f ↦ ∫ x, Ψ_α(x) * f(x) dx`. -/
noncomputable def hermiteCoeffCLM (d : ℕ) (α : Fin d → ℕ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] ℂ :=
  (SchwartzMap.integralCLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d)))).comp
    (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ)
      (hermitePiSchwartz d α).hasTemperateGrowth)

/-- Evaluation formula for `SchwartzMap.hermiteCoeffCLM`. -/
@[simp, grind =]
theorem hermiteCoeffCLM_apply (d : ℕ) (α : Fin d → ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    hermiteCoeffCLM d α f = ∫ x : EuclideanSpace ℝ (Fin d), hermitePiSchwartz d α x * f x := by
  simp [hermiteCoeffCLM, SchwartzMap.integralCLM_apply, SchwartzMap.bilinLeftCLM_apply, mul_comm]

private noncomputable def toPiCLM (d : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(Fin d → ℝ, ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv

private noncomputable def toPiLpCLM (d : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ]
      Lp ℂ 2 (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ))).comp (toPiCLM d)

private theorem toPiLpCLM_hermitePiSchwartz (d : ℕ) (α : Fin d → ℕ) :
    toPiLpCLM d (hermitePiSchwartz d α) = TauCeti.hermiteFunctionPiBasis ℂ (Fin d) α := by
  apply Lp.ext
  have h1 := SchwartzMap.coeFn_toLp (toPiCLM d (hermitePiSchwartz d α)) (p := 2) (by norm_num)
    (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ))
  filter_upwards [h1, TauCeti.coeFn_hermiteFunctionPiBasis ℂ (Fin d) α] with x hx1 hx2
  change ((toPiCLM d (hermitePiSchwartz d α)).toLp 2 _) x = _
  rw [hx1, hx2, toPiCLM, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    hermitePiSchwartz_apply]; rfl

private theorem hermiteCoeffCLM_eq_piBasis_repr (d : ℕ) (α : Fin d → ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    hermiteCoeffCLM d α f = (TauCeti.hermiteFunctionPiBasis ℂ (Fin d)).repr (toPiLpCLM d f) α := by
  rw [TauCeti.hermiteFunctionPiBasis_repr_eq_integral, hermiteCoeffCLM_apply]
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  rw [← hmp.integral_comp']
  refine integral_congr_ae ?_
  have h1 := SchwartzMap.coeFn_toLp (toPiCLM d f) (p := 2) (by norm_num)
    (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ))
  filter_upwards [h1] with x hx
  change hermitePiSchwartz d α (WithLp.toLp 2 x) * f (WithLp.toLp 2 x) =
    (∏ i, (algebraMap ℝ ℂ) (TauCeti.hermiteFunction (α i) (x i))) * ((toPiCLM d f).toLp 2 _) x
  rw [hx, toPiCLM, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    hermitePiSchwartz_apply]; rfl

/-- Biorthogonality of `hermiteCoeffCLM` and `hermitePiSchwartz`. -/
@[grind =]
theorem hermiteCoeffCLM_hermitePiSchwartz (d : ℕ) (α β : Fin d → ℕ) :
    hermiteCoeffCLM d α (hermitePiSchwartz d β) = if α = β then 1 else 0 := by
  rw [hermiteCoeffCLM_eq_piBasis_repr, toPiLpCLM_hermitePiSchwartz, HilbertBasis.repr_self]
  by_cases h : α = β <;> simp [lp.single_apply, h]

private theorem norm_hermiteCoeffCLM_le_norm_toPiLp (d : ℕ) (α : Fin d → ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ‖hermiteCoeffCLM d α f‖ ≤ ‖toPiLpCLM d f‖ := by
  rw [hermiteCoeffCLM_eq_piBasis_repr, (TauCeti.hermiteFunctionPiBasis ℂ (Fin d)).repr_apply_apply]
  exact (norm_inner_le_norm _ _).trans_eq <| by
    rw [(TauCeti.hermiteFunctionPiBasis ℂ (Fin d)).orthonormal.norm_eq_one α, one_mul]

private theorem hasTemperateGrowth_norm_sq_add_one (d : ℕ) :
    Function.HasTemperateGrowth (fun x : EuclideanSpace ℝ (Fin d) ↦ (‖x‖ ^ 2 + 1 : ℂ)) := by
  have h1 : Function.HasTemperateGrowth (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x‖ ^ 2 : ℝ)) := by
    simpa [Real.rpow_one] using
      Function.hasTemperateGrowth_one_add_norm_sq_rpow (EuclideanSpace ℝ (Fin d)) 1
  convert Complex.ofRealCLM.hasTemperateGrowth.comp h1 using 1; ext x; simp [add_comm]

private noncomputable def oscillatorCLM (d : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  -LineDeriv.laplacianCLM ℂ (EuclideanSpace ℝ (Fin d)) 𝓢(EuclideanSpace ℝ (Fin d), ℂ) +
    smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (‖x‖ ^ 2 + 1 : ℂ))

private theorem oscillatorCLM_hermitePiSchwartz (d : ℕ) (α : Fin d → ℕ) :
    oscillatorCLM d (hermitePiSchwartz d α) =
      (((1 + ∑ i : Fin d, (2 * (α i : ℝ) + 1) : ℝ) : ℂ)) • hermitePiSchwartz d α := by
  ext x
  simp only [oscillatorCLM, add_apply, neg_apply, laplacianCLM_eq,
    smulLeftCLM_apply_apply (hasTemperateGrowth_norm_sq_add_one d), smul_apply, smul_eq_mul]
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [laplacian_eq_sum b, sum_apply]
  have hterm : ∀ i : Fin d, ∂_{b i} (∂_{b i} (hermitePiSchwartz d α)) x =
      (((x i ^ 2 - (2 * (α i : ℝ) + 1) : ℝ) : ℂ)) * hermitePiSchwartz d α x := fun i ↦ by
    let g : (Fin d → ℝ) → ℝ := fun y ↦ ∏ j : Fin d, TauCeti.hermiteFunction (α j) (1 * y j)
    have hg : ContDiff ℝ ⊤ g := TauCeti.contDiff_prod_hermiteFunction_comp_mul (fun _ ↦ 1) α
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
    have hLb : L (b i) = Pi.single i (1 : ℝ) := by
      ext j; simp [L, b, EuclideanSpace.basisFun_apply, Pi.single_apply]
    have hd1 : ∀ y : EuclideanSpace ℝ (Fin d), ∂_{b i} (hermitePiSchwartz d α) y =
        Complex.ofRealCLM (fderiv ℝ g (L y) (Pi.single i 1)) := fun y ↦ by
      rw [lineDerivOp_apply_eq_fderiv,
        show ⇑(hermitePiSchwartz d α) = Complex.ofRealCLM ∘ g ∘ L from
          funext fun z ↦ by simp [g, L, hermitePiSchwartz_apply]]
      have h1 := Complex.ofRealCLM.hasFDerivAt.comp y
        (((hg.differentiable (by simp) (L y)).hasFDerivAt).comp y L.hasFDerivAt)
      rw [h1.fderiv]; simp [hLb]
    have hfun1 : ⇑(∂_{b i} (hermitePiSchwartz d α) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) =
        ⇑Complex.ofRealCLM ∘ (⇑(ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)) ∘
          fderiv ℝ g) ∘ ⇑L := funext hd1
    rw [lineDerivOp_apply_eq_fderiv, hfun1]
    have hg1 : DifferentiableAt ℝ (fderiv ℝ g) (L x) :=
      ((hg.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) (L x)
    have h2 := Complex.ofRealCLM.hasFDerivAt.comp x
      (((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).hasFDerivAt.comp (L x)
        hg1.hasFDerivAt).comp x L.hasFDerivAt)
    rw [h2.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, hLb,
      Complex.ofRealCLM_apply]
    change ((fderiv ℝ (fderiv ℝ g) (L x) (Pi.single i 1) (Pi.single i 1) : ℝ) : ℂ) = _
    rw [TauCeti.fderiv_fderiv_prod_hermiteFunction_comp_mul_apply_single_single
      (fun _ : Fin d ↦ (1 : ℝ)) α (L x) i]
    simp only [one_pow, one_mul, Complex.ofReal_mul, Complex.ofReal_prod, hermitePiSchwartz_apply]
    rfl
  simp_rw [hterm, ← Finset.sum_mul]
  have hnorm_sq : (‖x‖ ^ 2 : ℂ) = ∑ i : Fin d, ((x i : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast (EuclideanSpace.norm_sq_eq x).trans
      (Finset.sum_congr rfl fun i _ ↦ Real.norm_eq_abs (x i) ▸ sq_abs (x i))
  rw [hnorm_sq]; push_cast; simp only [Finset.sum_sub_distrib]; ring

private theorem hermiteCoeffCLM_oscillatorCLM (d : ℕ) (α : Fin d → ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    hermiteCoeffCLM d α (oscillatorCLM d f) =
      (((1 + ∑ i : Fin d, (2 * (α i : ℝ) + 1) : ℝ) : ℂ)) * hermiteCoeffCLM d α f := by
  let V := smulLeftCLM ℂ (fun y : EuclideanSpace ℝ (Fin d) ↦ (‖y‖ ^ 2 + 1 : ℂ))
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
  have hint : ∀ u v : 𝓢(EuclideanSpace ℝ (Fin d), ℂ), Integrable (fun x ↦ u x * v x) μ :=
    fun u v ↦ (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) u v).integrable (μ := μ)
  have hsym : ∫ x, hermitePiSchwartz d α x * oscillatorCLM d f x ∂μ =
      ∫ x, oscillatorCLM d (hermitePiSchwartz d α) x * f x ∂μ := by
    rw [show (fun x ↦ hermitePiSchwartz d α x * oscillatorCLM d f x) =
        (fun x ↦ hermitePiSchwartz d α x * (-Δ f) x + hermitePiSchwartz d α x * (V f) x) from
        funext fun x ↦ by simp [oscillatorCLM, V, mul_add],
      show (fun x ↦ oscillatorCLM d (hermitePiSchwartz d α) x * f x) =
        (fun x ↦ (-Δ (hermitePiSchwartz d α)) x * f x + V (hermitePiSchwartz d α) x * f x) from
        funext fun x ↦ by simp [oscillatorCLM, V, add_mul],
      integral_add (hint _ _) (hint _ _), integral_add (hint _ _) (hint _ _)]
    congr 1
    · simpa [mul_neg, neg_mul, integral_neg] using congrArg Neg.neg
        (SchwartzMap.integral_mul_laplacian_right_eq_left (μ := μ) (hermitePiSchwartz d α) f)
    · refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [V, smulLeftCLM_apply_apply (hasTemperateGrowth_norm_sq_add_one d), smul_eq_mul]
      ring
  rw [hermiteCoeffCLM_apply, hsym, oscillatorCLM_hermitePiSchwartz]
  simp only [smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, hermiteCoeffCLM_apply]; rfl

/-- Rapid decay of Hermite coefficients of any Schwartz function `f`, controlled uniformly by a
finite supremum of Schwartz seminorms of `f`. -/
theorem exists_pow_mul_norm_hermiteCoeffCLM_le (d N : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (α : Fin d → ℕ),
        (1 + ∑ i : Fin d, (α i : ℝ)) ^ N * ‖hermiteCoeffCLM d α f‖ ≤
          C * (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) f := by
  let T := (toPiLpCLM d).comp ((oscillatorCLM d) ^ N)
  obtain ⟨s, C, -, hs⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ)
    ((normSeminorm ℂ _).comp T.toLinearMap) (continuous_norm.comp T.continuous)
  refine ⟨s, C, C.coe_nonneg, fun f α ↦ ?_⟩
  let lam : ℝ := 1 + ∑ i : Fin d, (2 * (α i : ℝ) + 1)
  have hlam_ge : 1 + ∑ i : Fin d, (α i : ℝ) ≤ lam := by
    linarith [Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
      show (α i : ℝ) ≤ 2 * (α i : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) (α i)]]
  have hiter : ∀ k : ℕ, hermiteCoeffCLM d α (((oscillatorCLM d) ^ k) f) =
      ((lam : ℂ) ^ k) * hermiteCoeffCLM d α f := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change hermiteCoeffCLM d α (oscillatorCLM d (((oscillatorCLM d) ^ k) f)) = _
      rw [hermiteCoeffCLM_oscillatorCLM, ih, pow_succ']; ring
  have hW0 : 0 ≤ 1 + ∑ i : Fin d, (α i : ℝ) := zero_le_one.trans (one_le_one_add_sum d α)
  calc (1 + ∑ i : Fin d, (α i : ℝ)) ^ N * ‖hermiteCoeffCLM d α f‖
      ≤ lam ^ N * ‖hermiteCoeffCLM d α f‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hW0 hlam_ge N) (norm_nonneg _)
    _ = ‖((lam : ℂ) ^ N) * hermiteCoeffCLM d α f‖ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hW0.trans hlam_ge)]
    _ = ‖hermiteCoeffCLM d α (((oscillatorCLM d) ^ N) f)‖ := by rw [← hiter N]
    _ ≤ ‖toPiLpCLM d (((oscillatorCLM d) ^ N) f)‖ := norm_hermiteCoeffCLM_le_norm_toPiLp d α _
    _ ≤ (C : ℝ) * (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) f := hs f

end HermiteCoeff

/-! ### Inverse-weight summability and unconditional Hermite expansion -/

section HermiteExpansion

/-- Summability of the inverse polynomial weight `((1 + ∑ i, α i) ^ (2 * d))⁻¹` over
`α : Fin d → ℕ`. -/
theorem summable_inv_one_add_sum_pow (d : ℕ) :
    Summable fun α : Fin d → ℕ ↦ ((1 + ∑ i : Fin d, (α i : ℝ)) ^ (2 * d))⁻¹ := by
  have hprod : ∀ n : ℕ, Summable fun α : Fin n → ℕ ↦ ∏ i : Fin n, (((α i : ℝ) + 1) ^ 2)⁻¹ := by
    intro n; induction n with
    | zero => exact (hasSum_fintype _).summable
    | succ n ih =>
      have h1 : Summable fun m : ℕ ↦ (((m : ℝ) + 1) ^ 2)⁻¹ := by
        have h := Real.summable_one_div_nat_pow.2 (show 1 < 2 by norm_num)
        rw [← summable_nat_add_iff (f := fun m : ℕ ↦ 1 / (m : ℝ) ^ 2) 1] at h
        exact h.congr fun m ↦ by simp [one_div]
      let e : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) :=
        { toFun := fun α ↦ (α 0, fun i ↦ α i.succ), invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := fun α ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }
      exact ((h1.mul_of_nonneg ih (fun _ ↦ by positivity)
          (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)).comp_injective e.injective).congr
        fun α ↦ by simp [e, Fin.prod_univ_succ, mul_comm]
  refine (hprod d).of_nonneg_of_le (fun _ ↦ by positivity) fun α ↦ ?_
  rw [Finset.prod_inv_distrib]
  refine inv_anti₀ (Finset.prod_pos fun _ _ ↦ by positivity) ?_
  have hle : ∏ i : Fin d, ((α i : ℝ) + 1) ≤ (1 + ∑ i : Fin d, (α i : ℝ)) ^ d := by
    calc ∏ i : Fin d, ((α i : ℝ) + 1)
        ≤ ∏ _i : Fin d, ((∑ j : Fin d, (α j : ℝ)) + 1) := by
          gcongr with i _
          exact Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (α := ℝ) (α j)) (Finset.mem_univ i)
      _ = (1 + ∑ j : Fin d, (α j : ℝ)) ^ d := by simp [add_comm]
  calc ∏ i : Fin d, ((α i : ℝ) + 1) ^ 2
      = (∏ i : Fin d, ((α i : ℝ) + 1)) ^ 2 := by rw [Finset.prod_pow]
    _ ≤ ((1 + ∑ i : Fin d, (α i : ℝ)) ^ d) ^ 2 :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ by positivity) hle 2
    _ = (1 + ∑ i : Fin d, (α i : ℝ)) ^ (2 * d) := by rw [← pow_mul, mul_comm]

/-- **Unconditional Hermite expansion in Schwartz space**: every complex Schwartz function `f` on
`EuclideanSpace ℝ (Fin d)` equals the unconditionally convergent series of its Hermite projections
`∑' α, hermiteCoeffCLM d α f • hermitePiSchwartz d α` in `𝓢(EuclideanSpace ℝ (Fin d), ℂ)`. -/
theorem hasSum_hermite_expansion {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    HasSum (fun α : Fin d → ℕ ↦ hermiteCoeffCLM d α f • hermitePiSchwartz d α) f := by
  obtain ⟨g, hg⟩ : Summable fun α : Fin d → ℕ ↦ hermiteCoeffCLM d α f • hermitePiSchwartz d α := by
    refine WithSeminorms.summable_of_summable_seminorm
      (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ) fun ⟨k, m⟩ ↦ ?_
    obtain ⟨C₁, hC₁, N₁, h1⟩ := exists_seminorm_hermitePiSchwartz_le d k m
    obtain ⟨s, C₂, hC₂, h2⟩ := exists_pow_mul_norm_hermiteCoeffCLM_le d (N₁ + 2 * d)
    set Q : ℝ := C₂ * (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) f
    refine ((summable_inv_one_add_sum_pow d).mul_left (C₁ * Q)).of_nonneg_of_le
      (fun _ ↦ apply_nonneg _ _) fun α ↦ ?_
    set W : ℝ := 1 + ∑ i : Fin d, (α i : ℝ)
    have hWpos : 0 < W := zero_lt_one.trans_le (one_le_one_add_sum d α)
    have hc : ‖hermiteCoeffCLM d α f‖ ≤ Q * (W ^ (N₁ + 2 * d))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hWpos _), mul_comm]; exact h2 f α
    change SchwartzMap.seminorm ℂ k m (hermiteCoeffCLM d α f • hermitePiSchwartz d α) ≤ _
    rw [map_smul_eq_mul]
    calc ‖hermiteCoeffCLM d α f‖ * SchwartzMap.seminorm ℂ k m (hermitePiSchwartz d α)
        ≤ (Q * (W ^ (N₁ + 2 * d))⁻¹) * (C₁ * W ^ N₁) :=
          mul_le_mul hc (h1 α) (apply_nonneg _ _) (by positivity)
      _ = (C₁ * Q) * (W ^ (2 * d))⁻¹ := by
          rw [pow_add, mul_inv]; have hWN : W ^ N₁ ≠ 0 := (pow_pos hWpos N₁).ne'; field_simp [hWN]
  have hlp_g := ((toPiLpCLM d).hasSum hg).congr_fun fun α ↦ by
    rw [map_smul, toPiLpCLM_hermitePiSchwartz]
  have hlp_f := ((TauCeti.hermiteFunctionPiBasis ℂ (Fin d)).hasSum_repr (toPiLpCLM d f)).congr_fun
    fun α ↦ by rw [← hermiteCoeffCLM_eq_piBasis_repr]
  have heq : g = f := by
    have hcomp := SchwartzMap.injective_toLp (E := Fin d → ℝ) (F := ℂ) (p := 2) (by norm_num)
      (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) (hlp_g.unique hlp_f)
    ext x; simpa [toPiCLM, compCLMOfContinuousLinearEquiv_apply] using
      DFunLike.congr_fun hcomp (WithLp.ofLp x)
  exact heq ▸ hg

end HermiteExpansion

/-! ### Nuclearity, Schwartz property, and non-vacuity witnesses -/

section Nuclearity

private noncomputable def monotoneSeminorm (d : ℕ) (N : ℕ) :
    Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (Finset.Iic (N, N)).sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)

private theorem monotone_monotoneSeminorm (d : ℕ) : Monotone (monotoneSeminorm d) :=
  fun _ _ h ↦ Finset.sup_mono (Finset.Iic_subset_Iic.2 ⟨h, h⟩)

private theorem withSeminorms_monotoneSeminorm (d : ℕ) : WithSeminorms (monotoneSeminorm d) := by
  refine (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ).congr
    (fun N ↦ ⟨Finset.Iic (N, N), 1, fun _ ↦ by rw [one_smul]; exact le_rfl⟩) fun ⟨k, m⟩ ↦
      ⟨{max k m}, 1, fun f ↦ by
        rw [Finset.sup_singleton, one_smul]
        exact (Finset.le_sup (f := schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)
          (Finset.mem_Iic.2 (Prod.mk_le_mk.2 ⟨le_max_left k m, le_max_right k m⟩))) f⟩

/-- **Nuclearity of Schwartz space**: `𝓢(EuclideanSpace ℝ (Fin d), ℂ)` is a nuclear locally
convex space over `ℂ` for every dimension `d : ℕ`. -/
theorem isNuclearSpace (d : ℕ) : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := by
  rcases d with _ | d
  · let e : 𝓢(EuclideanSpace ℝ (Fin 0), ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun f ↦ f 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have : FiniteDimensional ℂ 𝓢(EuclideanSpace ℝ (Fin 0), ℂ) :=
      FiniteDimensional.of_injective e fun f g h ↦ by
        ext x; simpa [e, Subsingleton.elim x 0] using h
    exact IsNuclearSpace.of_finiteDimensional
  · let q := monotoneSeminorm (d + 1)
    refine IsNuclearSpace.of_withSeminorms (withSeminorms_monotoneSeminorm (d + 1))
      (monotone_monotoneSeminorm (d + 1)).directed_le fun N ↦ ?_
    choose Cp hCp Kp hpp using fun p : ℕ × ℕ ↦
      exists_seminorm_hermitePiSchwartz_le (d + 1) p.1 p.2
    let K : ℕ := (Finset.Iic (N, N)).sup Kp
    let C₁ : ℝ := ∑ p ∈ Finset.Iic (N, N), Cp p
    have hqN_herm : ∀ α : Fin (d + 1) → ℕ,
        q N (hermitePiSchwartz (d + 1) α) ≤ C₁ * (1 + ∑ i : Fin (d + 1), (α i : ℝ)) ^ K := fun α ↦
      Seminorm.finset_sup_apply_le (mul_nonneg (Finset.sum_nonneg fun p _ ↦ (hCp p).le)
        (by positivity)) fun p hp ↦ (hpp p α).trans <| (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (one_le_one_add_sum (d + 1) α) (Finset.le_sup (f := Kp) hp))
          (hCp p).le).trans <| mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun r _ ↦ (hCp r).le) hp) (by positivity)
    obtain ⟨s, C₂, hC₂, hdecay⟩ := exists_pow_mul_norm_hermiteCoeffCLM_le (d + 1) (K + 2 * (d + 1))
    let M : ℕ := max N (s.sup fun p ↦ max p.1 p.2)
    have hle_NM : q N ≤ (1 : ℝ≥0) • q M := by
      rw [one_smul]; exact monotone_monotoneSeminorm (d + 1) (le_max_left _ _)
    have hs_le_M : s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin (d + 1))) ℂ) ≤ q M :=
      Finset.sup_le fun p hp ↦ Finset.le_sup
        (f := schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin (d + 1))) ℂ)
        (Finset.mem_Iic.2 (Prod.mk_le_mk.2
          ⟨(le_max_left _ _).trans ((Finset.le_sup (f := fun r : ℕ × ℕ ↦ max r.1 r.2) hp).trans
            (le_max_right N _)),
          (le_max_right _ _).trans ((Finset.le_sup (f := fun r : ℕ × ℕ ↦ max r.1 r.2) hp).trans
            (le_max_right N _))⟩))
    refine ⟨M, 1, hle_NM, ?_⟩
    have : Infinite (Fin (d + 1) → ℕ) :=
      Infinite.of_injective (fun n : ℕ ↦ fun _ : Fin (d + 1) ↦ n) fun _ _ h ↦ congrFun h 0
    obtain ⟨e⟩ : Nonempty (ℕ ≃ (Fin (d + 1) → ℕ)) :=
      ⟨(Denumerable.ofEncodableOfInfinite _).eqv.symm⟩
    have hbound_α : ∀ α : Fin (d + 1) → ℕ, ∀ f : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ),
        ‖hermiteCoeffCLM (d + 1) α f‖ ≤
          (C₂ * ((1 + ∑ i : Fin (d + 1), (α i : ℝ)) ^ (K + 2 * (d + 1)))⁻¹) * q M f := fun α f ↦ by
      set W : ℝ := 1 + ∑ i : Fin (d + 1), (α i : ℝ)
      have hWpos : 0 < W := zero_lt_one.trans_le (one_le_one_add_sum (d + 1) α)
      have h2 : ‖hermiteCoeffCLM (d + 1) α f‖ ≤ (C₂ * q M f) / W ^ (K + 2 * (d + 1)) :=
        (le_div_iff₀ (pow_pos hWpos _)).2
          (by simpa [mul_comm] using (hdecay f α).trans (mul_le_mul_of_nonneg_left (hs_le_M f) hC₂))
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h2
    let φ : ℕ → StrongDual ℂ (q M).LocalCompletion := fun n ↦
      (q M).localCompletionLift (hermiteCoeffCLM (d + 1) (e n)).toLinearMap
        (C₂ * ((1 + ∑ i : Fin (d + 1), (e n i : ℝ)) ^ (K + 2 * (d + 1)))⁻¹) (hbound_α (e n))
    let y : ℕ → (q N).LocalCompletion := fun n ↦
      (q N).toLocalCompletion (hermitePiSchwartz (d + 1) (e n))
    have hsum_φy : Summable fun n : ℕ ↦ ‖φ n‖ * ‖y n‖ := by
      refine (((summable_inv_one_add_sum_pow (d + 1)).mul_left (C₁ * C₂)).comp_injective
        e.injective).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      set W : ℝ := 1 + ∑ i : Fin (d + 1), (e n i : ℝ)
      have hWpos : 0 < W := zero_lt_one.trans_le (one_le_one_add_sum (d + 1) (e n))
      have hφn := (q M).norm_localCompletionLift_le (hermiteCoeffCLM (d + 1) (e n)).toLinearMap
        (C₂ * (W ^ (K + 2 * (d + 1)))⁻¹) (by positivity) (hbound_α (e n))
      have hyn : ‖y n‖ ≤ C₁ * W ^ K := by
        simpa only [y, Seminorm.norm_toLocalCompletion] using hqN_herm (e n)
      calc ‖φ n‖ * ‖y n‖ ≤ (C₂ * (W ^ (K + 2 * (d + 1)))⁻¹) * (C₁ * W ^ K) :=
            mul_le_mul hφn hyn (norm_nonneg _) (by positivity)
        _ = (C₁ * C₂) * (W ^ (2 * (d + 1)))⁻¹ := by
            rw [pow_add, mul_inv]; have hWK : W ^ K ≠ 0 := (pow_pos hWpos K).ne'; field_simp [hWK]
    rw [TauCeti.mem_nuclearOperators_iff_exists_hasSum]
    refine ⟨φ, y, hsum_φy, fun u ↦ ?_⟩
    let op : ℕ → (q M).LocalCompletion →L[ℂ] (q N).LocalCompletion := fun n ↦ (φ n).smulRight (y n)
    have hop_sum : Summable fun n ↦ ‖op n‖ :=
      hsum_φy.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
        simp [op, ContinuousLinearMap.norm_smulRight_apply]
    have hhas : ∀ v, HasSum (fun n ↦ φ n v • y n) ((∑' n, op n) v) := fun v ↦ by
      simpa only [ContinuousLinearMap.apply_apply, op, ContinuousLinearMap.smulRight_apply] using
        (ContinuousLinearMap.apply ℂ (q N).LocalCompletion v).hasSum hop_sum.of_norm.hasSum
    have hT_eq : ∑' n, op n = Seminorm.localLinking hle_NM := by
      ext v; induction v using (q M).localCompletionInduction with
      | hclosed =>
        exact isClosed_eq (∑' n, op n).continuous (Seminorm.localLinking hle_NM).continuous
      | ih f =>
        let toLocN : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) →L[ℂ] (q N).LocalCompletion :=
          ⟨(q N).toLocalCompletion, Seminorm.continuous_toLocalCompletion
            ((withSeminorms_monotoneSeminorm (d + 1)).continuous_seminorm N)⟩
        have hhas_f : HasSum (fun n ↦ φ n ((q M).toLocalCompletion f) • y n)
            ((q N).toLocalCompletion f) :=
          ((e.hasSum_iff).2 (toLocN.hasSum (hasSum_hermite_expansion f))).congr_fun fun n ↦ by
            simp only [Function.comp_apply, toLocN, ContinuousLinearMap.coe_mk', map_smul, φ, y,
              Seminorm.localCompletionLift_apply_toLocalCompletion, ContinuousLinearMap.coe_coe]
        rw [Seminorm.localLinking_apply_toLocalCompletion]
        exact (hhas ((q M).toLocalCompletion f)).unique hhas_f
    exact hT_eq ▸ hhas u

/-- `𝓢(EuclideanSpace ℝ (Fin d), ℂ)` is a Schwartz locally convex space (`IsSchwartzSpace`). -/
theorem isSchwartzSpace (d : ℕ) : IsSchwartzSpace ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  let _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := isNuclearSpace d
  IsNuclearSpace.toIsSchwartzSpace

/-- Non-vacuity witness: the zeroth Hermite Schwartz function `hermitePiSchwartz d 0` is nonzero. -/
theorem hermitePiSchwartz_zero_ne_zero (d : ℕ) : hermitePiSchwartz d 0 ≠ 0 := by
  intro h
  have h0 := DFunLike.congr_fun h 0
  rw [hermitePiSchwartz_apply, zero_apply] at h0
  have hprod : ∏ _i : Fin d, ((TauCeti.hermiteFunction 0 0 : ℝ) : ℂ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun _ _ ↦ by
      rw [TauCeti.hermiteFunction_zero]; simp only [ne_eq, Complex.ofReal_eq_zero]; positivity
  exact hprod (by simpa using h0)

/-- Non-vacuity witness: `𝓢(EuclideanSpace ℝ (Fin d), ℂ)` is nontrivial for every `d : ℕ`. -/
theorem nontrivial_euclideanSpace (d : ℕ) : Nontrivial 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  ⟨⟨hermitePiSchwartz d 0, 0, hermitePiSchwartz_zero_ne_zero d⟩⟩

end Nuclearity

end SchwartzMap
