module

public import PaperLib.Analysis.Bifurcation.LyapunovSchmidt
public import PaperLib.Analysis.Calculus.CubicTaylor

import PaperLib.Analysis.Analytic.TaylorHadamard
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Analytic.IteratedDeriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Analytic Lyapunov–Schmidt Reduction, Degenerate Division, and Taylor Calculus

Real- and complex-analytic extensions of `PaperLib.Analysis.Bifurcation.LyapunovSchmidt`
together with higher-order analytic division at a degenerate parameter value and 1D Taylor/Cauchy
coefficient calculus. All declarations in this module are proved under standard Lean axioms:

1. **Analytic Lyapunov–Schmidt reduction (`n = ω`)**: analyticity of `complementMap` and
   `reducedMap` at the base point and on open neighborhoods alongside the mixed second Fréchet
   derivative formula `fderiv_fderiv_complementMap_inl_inr` along a trivial solution branch.
2. **Analytic division at degenerate parameter zero (`dividedPow`)**: integral Taylor-remainder
   division by $a^m$ preserving analyticity at $(0, y_0)$ and recovering the $m$-th Taylor
   coefficient at $a = 0$.
3. **Taylor big-$O$ and 1D Cauchy-product calculus**: $O(\|h\|^3)$ and $O(\|h\|^4)$ estimates for
   `ContDiff.taylorRemainder2` and `ContDiff.taylorRemainder3`, $O(a^m)$ vanishing and punctured
   nonvanishing from iterated derivatives at $0$, Cauchy-product formulas for `c a • u a` and
   `u a * v a`, and commutation with continuous linear maps.
4. **Concrete positive and negative witnesses**: analyticity and mixed second derivative of
   `coupledQuadraticSplitting` (plus a nonzero mixed-derivative shear map), exact recovery of
   $y + 1$ via `dividedPow 2` on $a^2 (y + 1)$, and refutation of $a^2 \cdot \mathrm{dividedPow}_2$
   when the lower-order vanishing condition fails on $a (y + 1)$.

## Main declarations

- In `Bifurcation.LyapunovSchmidtSplitting`:
  `analyticAt_complementMap_base`, `analyticAt_complementMap_base_of_analyticOnNhd`,
  `analyticAt_reducedMap_base`, `analyticAt_reducedMap_base_of_analyticOnNhd`,
  `exists_isOpen_analyticOnNhd_complementMap_reducedMap`,
  `exists_isOpen_analyticOnNhd_complementMap_reducedMap_of_analyticOnNhd`,
  `fderiv_fderiv_complementMap_apply_of_trivial`, `fderiv_fderiv_complementMap_inl_inr`.
- `Bifurcation.dividedPow`, `Bifurcation.dividedPow_def`, `Bifurcation.dividedPow_zero`,
  `Bifurcation.dividedPow_succ`, `Bifurcation.analyticAt_dividedPow`,
  `Bifurcation.eventually_pow_smul_dividedPow`, `Bifurcation.dividedPow_zero_left`.
- `Bifurcation.isBigO_taylorRemainder2_norm`, `Bifurcation.isBigO_taylorRemainder3_norm`,
  `AnalyticAt.isBigO_taylorRemainder2_norm`, `AnalyticAt.isBigO_taylorRemainder3_norm`,
  `Bifurcation.isBigO_of_iteratedDeriv_lt_eq_zero`,
  `AnalyticAt.eventually_ne_zero_of_iteratedDeriv_ne_zero`,
  `Bifurcation.iteratedDeriv_smul_zero`, `Bifurcation.iteratedDeriv_mul_zero`,
  `Bifurcation.iteratedDeriv_eq_zero_of_eventuallyEq_zero`,
  `Bifurcation.iteratedDeriv_comp_continuousLinearMap`.
- `Bifurcation.analyticAt_complementMap_coupledQuadraticMap`,
  `Bifurcation.analyticAt_reducedMap_coupledQuadraticMap`,
  `Bifurcation.fderiv_fderiv_complementMap_coupledQuadraticMap_inl_inr`,
  `Bifurcation.shearQuadraticMap`, `Bifurcation.shearQuadraticSplitting`,
  `Bifurcation.fderiv_fderiv_complementMap_shearQuadraticMap_ne_zero`,
  `Bifurcation.dividedPow_two_quadratic_witness`,
  `Bifurcation.not_eventually_pow_smul_dividedPow_linear`.

## References

* Ryan P. Creedon, *Existence of All Wilton Ripples of the Kawahara Equation*, arXiv:2411.13508
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Nat

namespace Bifurcation

/-! ### 1. Analytic Lyapunov–Schmidt Reduction and Mixed Second Derivative -/

namespace LyapunovSchmidtSplitting

section AnalyticReduction

variable {𝕜 Λ E Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ] [CompleteSpace Λ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {F : Λ × E → Y} {Ω : Set (Λ × E)} {μ₀ : Λ} {x₀ : E}
  (S : LyapunovSchmidtSplitting (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀))
  (hΩ : IsOpen Ω) (hmem : (μ₀, x₀) ∈ Ω)

/-- If $F$ is $C^\omega$ on open $\Omega \ni (\mu_0, x_0)$, then the Lyapunov–Schmidt
complementary map $\psi$ is analytic at $(\mu_0, 0)$. -/
theorem analyticAt_complementMap_base (hf : ContDiffOn 𝕜 ω F Ω) :
    AnalyticAt 𝕜 (S.complementMap hΩ hmem hf WithTop.top_ne_zero) (μ₀, 0) :=
  (S.contDiffAt_complementMap_base hΩ hmem hf WithTop.top_ne_zero).analyticAt

/-- If $F$ is `AnalyticOnNhd` on open $\Omega \ni (\mu_0, x_0)$, then the Lyapunov–Schmidt
complementary map $\psi$ is analytic at $(\mu_0, 0)$. -/
theorem analyticAt_complementMap_base_of_analyticOnNhd (hf : AnalyticOnNhd 𝕜 F Ω) :
    AnalyticAt 𝕜 (S.complementMap hΩ hmem (hf.contDiffOn hΩ.uniqueDiffOn) WithTop.top_ne_zero)
      (μ₀, 0) :=
  S.analyticAt_complementMap_base hΩ hmem (hf.contDiffOn hΩ.uniqueDiffOn)

/-- If $F$ is $C^\omega$ on open $\Omega \ni (\mu_0, x_0)$, then the Lyapunov–Schmidt reduced map
$\Phi$ is analytic at $(\mu_0, 0)$. -/
theorem analyticAt_reducedMap_base (hf : ContDiffOn 𝕜 ω F Ω) :
    AnalyticAt 𝕜 (S.reducedMap hΩ hmem hf WithTop.top_ne_zero) (μ₀, 0) :=
  (S.contDiffAt_reducedMap_base hΩ hmem hf WithTop.top_ne_zero).analyticAt

/-- If $F$ is `AnalyticOnNhd` on open $\Omega \ni (\mu_0, x_0)$, then the Lyapunov–Schmidt reduced
map $\Phi$ is analytic at $(\mu_0, 0)$. -/
theorem analyticAt_reducedMap_base_of_analyticOnNhd (hf : AnalyticOnNhd 𝕜 F Ω) :
    AnalyticAt 𝕜 (S.reducedMap hΩ hmem (hf.contDiffOn hΩ.uniqueDiffOn) WithTop.top_ne_zero)
      (μ₀, 0) :=
  S.analyticAt_reducedMap_base hΩ hmem (hf.contDiffOn hΩ.uniqueDiffOn)

/-- **Analytic Lyapunov–Schmidt reduction on open neighborhoods**: if $F$ is $C^\omega$ on open
$\Omega \ni (\mu_0, x_0)$ with $F(\mu_0, x_0) = 0$, there exist open $U \ni (\mu_0, 0)$ and
$V \ni 0$ on which $\psi$ and $\Phi$ are `AnalyticOnNhd 𝕜` and the exact local zero-set
equivalence holds. -/
theorem exists_isOpen_analyticOnNhd_complementMap_reducedMap (hf : ContDiffOn 𝕜 ω F Ω)
    (hF₀ : F (μ₀, x₀) = 0) :
    ∃ (U : Set (Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker)) (V : Set S.domCompl),
      IsOpen U ∧ (μ₀, 0) ∈ U ∧ IsOpen V ∧ (0 : S.domCompl) ∈ V ∧
      AnalyticOnNhd 𝕜 (S.complementMap hΩ hmem hf WithTop.top_ne_zero) U ∧
      AnalyticOnNhd 𝕜 (S.reducedMap hΩ hmem hf WithTop.top_ne_zero) U ∧
      (∀ p ∈ U, (p.1, x₀ + (p.2 : E) +
          (S.complementMap hΩ hmem hf WithTop.top_ne_zero p : E)) ∈ Ω ∧
        S.complementMap hΩ hmem hf WithTop.top_ne_zero p ∈ V) ∧
      ∀ p ∈ U, ∀ w ∈ V,
        (S.projRange (F (p.1, x₀ + (p.2 : E) + (w : E))) = 0 ↔
          w = S.complementMap hΩ hmem hf WithTop.top_ne_zero p) ∧
        (F (p.1, x₀ + (p.2 : E) + (w : E)) = 0 ↔
          w = S.complementMap hΩ hmem hf WithTop.top_ne_zero p ∧
            S.reducedMap hΩ hmem hf WithTop.top_ne_zero p = 0) := by
  obtain ⟨U, V, hU_open, hμU, hV_open, h0V, hψ_cd, hΦ_cd, hmemUV, hUV⟩ :=
    S.exists_isOpen_contDiffOn_complementMap_reducedMap hΩ hmem hf WithTop.top_ne_zero hF₀
  exact ⟨U, V, hU_open, hμU, hV_open, h0V,
    fun p hp ↦ (hψ_cd.contDiffAt (hU_open.mem_nhds hp)).analyticAt,
    fun p hp ↦ (hΦ_cd.contDiffAt (hU_open.mem_nhds hp)).analyticAt, hmemUV, hUV⟩

/-- Variant of `exists_isOpen_analyticOnNhd_complementMap_reducedMap` taking
`hf : AnalyticOnNhd 𝕜 F Ω`. -/
theorem exists_isOpen_analyticOnNhd_complementMap_reducedMap_of_analyticOnNhd
    (hf : AnalyticOnNhd 𝕜 F Ω) (hF₀ : F (μ₀, x₀) = 0) :
    ∃ (U : Set (Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker)) (V : Set S.domCompl),
      IsOpen U ∧ (μ₀, 0) ∈ U ∧ IsOpen V ∧ (0 : S.domCompl) ∈ V ∧
      AnalyticOnNhd 𝕜 (S.complementMap hΩ hmem (hf.contDiffOn hΩ.uniqueDiffOn)
        WithTop.top_ne_zero) U ∧
      AnalyticOnNhd 𝕜 (S.reducedMap hΩ hmem (hf.contDiffOn hΩ.uniqueDiffOn)
        WithTop.top_ne_zero) U ∧
      (∀ p ∈ U, (p.1, x₀ + (p.2 : E) + (S.complementMap hΩ hmem
          (hf.contDiffOn hΩ.uniqueDiffOn) WithTop.top_ne_zero p : E)) ∈ Ω ∧
        S.complementMap hΩ hmem (hf.contDiffOn hΩ.uniqueDiffOn) WithTop.top_ne_zero p ∈ V) ∧
      ∀ p ∈ U, ∀ w ∈ V,
        (S.projRange (F (p.1, x₀ + (p.2 : E) + (w : E))) = 0 ↔
          w = S.complementMap hΩ hmem (hf.contDiffOn hΩ.uniqueDiffOn) WithTop.top_ne_zero p) ∧
        (F (p.1, x₀ + (p.2 : E) + (w : E)) = 0 ↔
          w = S.complementMap hΩ hmem (hf.contDiffOn hΩ.uniqueDiffOn) WithTop.top_ne_zero p ∧
            S.reducedMap hΩ hmem (hf.contDiffOn hΩ.uniqueDiffOn) WithTop.top_ne_zero p = 0) :=
  S.exists_isOpen_analyticOnNhd_complementMap_reducedMap hΩ hmem (hf.contDiffOn hΩ.uniqueDiffOn)
    hF₀

end AnalyticReduction

section MixedSecondJet

variable {𝕜 Λ E Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ] [CompleteSpace Λ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private lemma fderiv_fderiv_linear_comp_apply {U G H : Type*} [NormedAddCommGroup U]
    [NormedSpace 𝕜 U] [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup H]
    [NormedSpace 𝕜 H] (L : G →L[𝕜] H) {g : U → G} {b : U} (hg : ContDiffAt 𝕜 2 g b) (v w : U) :
    fderiv 𝕜 (fderiv 𝕜 (L ∘ g)) b v w = L (fderiv 𝕜 (fderiv 𝕜 g) b v w) := by
  rw [TauCeti.fderiv_fderiv_comp_apply L.contDiff.contDiffAt hg v w]
  have hL2 : fderiv 𝕜 (fderiv 𝕜 L) (g b) = 0 := by
    rw [show fderiv 𝕜 L = fun _ ↦ L from funext fun _ ↦ L.fderiv, fderiv_const_apply]
  simp [hL2, L.fderiv]

private lemma fderiv_fderiv_eq_zero_of_eventuallyEq_zero {U G : Type*} [NormedAddCommGroup U]
    [NormedSpace 𝕜 U] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {g : U → G} {b : U}
    (hev : g =ᶠ[𝓝 b] 0) (v w : U) : fderiv 𝕜 (fderiv 𝕜 g) b v w = 0 := by
  have hd1 : fderiv 𝕜 g =ᶠ[𝓝 b] fun _ ↦ (0 : U →L[𝕜] G) := by
    obtain ⟨W, hW_sub, hW_open, hbW⟩ := mem_nhds_iff.mp hev
    filter_upwards [hW_open.mem_nhds hbW] with x hx
    have hx_ev : g =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem (hW_open.mem_nhds hx) hW_sub
    exact hx_ev.fderiv_eq.trans (fderiv_const_apply 0)
  rw [hd1.fderiv_eq, fderiv_const_apply]; simp

/-- **Full second-order jet of the complementary map** along $F(\mu, 0) = 0$ ($2 \le n$). -/
theorem fderiv_fderiv_complementMap_apply_of_trivial {F : Λ × E → Y} {Ω : Set (Λ × E)} {μ₀ : Λ}
    {n : WithTop ℕ∞} (S : LyapunovSchmidtSplitting (spatialFDeriv (𝕜 := 𝕜) F 0 μ₀))
    (hΩ : IsOpen Ω) (hmem : (μ₀, 0) ∈ Ω) (hf : ContDiffOn 𝕜 n F Ω) (hn : 2 ≤ n)
    (htriv : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0)
    (dp₁ dp₂ : Λ × (spatialFDeriv (𝕜 := 𝕜) F 0 μ₀).ker) :
    fderiv 𝕜 (fderiv 𝕜 (S.complementMap hΩ hmem hf (two_pos.trans_le hn).ne')) (μ₀, 0) dp₁ dp₂ =
      -S.equivRange.symm (S.projRange
        (fderiv 𝕜 (fderiv 𝕜 F) (μ₀, 0) (dp₁.1, (dp₁.2 : E)) (dp₂.1, (dp₂.2 : E)))) := by
  have hn1 : (1 : WithTop ℕ∞) ≤ n := one_le_two.trans hn
  have hn0 : n ≠ 0 := (two_pos.trans_le hn).ne'
  let K := (spatialFDeriv (𝕜 := 𝕜) F 0 μ₀).ker
  let ψ := S.complementMap hΩ hmem hf hn0
  let L₁ : (Λ × K) →L[𝕜] Λ × E :=
    (ContinuousLinearMap.fst 𝕜 Λ K).prod (K.subtypeL.comp (ContinuousLinearMap.snd 𝕜 Λ K))
  let L₂ : S.domCompl →L[𝕜] Λ × E := (ContinuousLinearMap.inr 𝕜 Λ E).comp S.domCompl.subtypeL
  let g : Λ × K → Λ × E := fun p ↦ L₁ p + L₂ (ψ p)
  have hg_apply (p : Λ × K) : g p = (p.1, 0 + (p.2 : E) + (ψ p : E)) := by ext <;> simp [g, L₁, L₂]
  have hg0 : g (μ₀, 0) = (μ₀, 0) := by simp [hg_apply, ψ, S.complementMap_base]
  have hψ_cd : ContDiffAt 𝕜 2 ψ (μ₀, 0) :=
    (S.contDiffAt_complementMap_base hΩ hmem hf hn0).of_le hn
  have hg_cd : ContDiffAt 𝕜 2 g (μ₀, 0) :=
    L₁.contDiff.contDiffAt.add (L₂.contDiff.contDiffAt.comp _ hψ_cd)
  have hg_d1 : fderiv 𝕜 g (μ₀, 0) = L₁ := by
    have hdψ : HasFDerivAt ψ (0 : (Λ × K) →L[𝕜] S.domCompl) (μ₀, 0) := by
      rw [← S.fderiv_complementMap_zero hΩ hmem hf hn1 htriv]
      exact (hψ_cd.differentiableAt (by norm_num)).hasFDerivAt
    exact ((L₁.hasFDerivAt.add (L₂.hasFDerivAt.comp (μ₀, 0) hdψ)).congr_fderiv (by simp)).fderiv
  have hg_d2 : fderiv 𝕜 (fderiv 𝕜 g) (μ₀, 0) dp₁ dp₂ =
      (0, (fderiv 𝕜 (fderiv 𝕜 ψ) (μ₀, 0) dp₁ dp₂ : E)) := by
    have hdiff : ∀ᶠ p in 𝓝 (μ₀, 0), DifferentiableAt 𝕜 g p := by
      filter_upwards [(hg_cd.of_le one_le_two).eventually (by simp)] with p hp using
        hp.differentiableAt one_ne_zero
    have hsub : (fun p ↦ g p - L₁ p) = L₂ ∘ ψ := funext fun p ↦ by simp [g]
    rw [← TauCeti.fderiv_fderiv_sub_clm hdiff L₁, hsub,
      fderiv_fderiv_linear_comp_apply L₂ hψ_cd dp₁ dp₂]
    simp [L₂]
  let T : Y →L[𝕜] S.domCompl := (S.equivRange.symm : _ →L[𝕜] S.domCompl).comp S.projRange
  have hev : (T ∘ F) ∘ g =ᶠ[𝓝 (μ₀, 0)] 0 := by
    obtain ⟨U, V, hU_open, hμU, _, _, _, _, hmemUV, hUV⟩ :=
      S.exists_isOpen_contDiffOn_complementMap_reducedMap hΩ hmem hf hn0 htriv.self_of_nhds
    filter_upwards [hU_open.mem_nhds hμU] with p hpU
    have hpr : S.projRange (F (g p)) = 0 := by
      rw [hg_apply]; exact ((hUV p hpU (ψ p) (hmemUV p hpU).2).1).mpr rfl
    simp [T, hpr]
  have hd2_zero := fderiv_fderiv_eq_zero_of_eventuallyEq_zero (𝕜 := 𝕜) hev dp₁ dp₂
  have hf2 : ContDiffAt 𝕜 2 F (μ₀, 0) := (hf.contDiffAt (hΩ.mem_nhds hmem)).of_le hn
  have hTF2 : ContDiffAt 𝕜 2 (T ∘ F) (g (μ₀, 0)) := hg0 ▸ T.contDiff.contDiffAt.comp (μ₀, 0) hf2
  have hchain := TauCeti.fderiv_fderiv_comp_apply hTF2 hg_cd dp₁ dp₂
  rw [hd2_zero, hg0, hg_d1, fderiv_fderiv_linear_comp_apply T hf2, hg_d2,
    (T.hasFDerivAt.comp (μ₀, 0) (hf2.differentiableAt (by norm_num)).hasFDerivAt).fderiv] at hchain
  let w := fderiv 𝕜 (fderiv 𝕜 ψ) (μ₀, 0) dp₁ dp₂
  have hTw : (T.comp (fderiv 𝕜 F (μ₀, 0))) (0, (w : E)) = w := by
    simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ← spatialFDeriv_apply (𝕜 := 𝕜) F 0 μ₀ (w : E), S.projRange_apply_domCompl w,
      S.equivRange.symm_apply_apply]
  have hL1_1 : L₁ dp₁ = (dp₁.1, (dp₁.2 : E)) := by simp [L₁]
  have hL1_2 : L₁ dp₂ = (dp₂.1, (dp₂.2 : E)) := by simp [L₁]
  change 0 = T (fderiv 𝕜 (fderiv 𝕜 F) (μ₀, 0) (L₁ dp₁) (L₁ dp₂)) +
    (T.comp (fderiv 𝕜 F (μ₀, 0))) (0, (w : E)) at hchain
  rw [hL1_1, hL1_2, hTw] at hchain
  exact eq_neg_of_add_eq_zero_right hchain.symm

/-- **Mixed parameter–kernel second derivative of the complementary map** along $F(\mu, 0) = 0$. -/
theorem fderiv_fderiv_complementMap_inl_inr {F : Λ × E → Y} {Ω : Set (Λ × E)} {μ₀ : Λ}
    {n : WithTop ℕ∞} (S : LyapunovSchmidtSplitting (spatialFDeriv (𝕜 := 𝕜) F 0 μ₀))
    (hΩ : IsOpen Ω) (hmem : (μ₀, 0) ∈ Ω) (hf : ContDiffOn 𝕜 n F Ω) (hn : 2 ≤ n)
    (htriv : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0)
    (δμ : Λ) (u : (spatialFDeriv (𝕜 := 𝕜) F 0 μ₀).ker) :
    fderiv 𝕜 (fderiv 𝕜 (S.complementMap hΩ hmem hf (two_pos.trans_le hn).ne')) (μ₀, 0)
        (δμ, 0) (0, u) =
      -S.equivRange.symm (S.projRange (fderiv 𝕜 (fderiv 𝕜 F) (μ₀, 0) (δμ, 0) (0, (u : E)))) := by
  simpa using S.fderiv_fderiv_complementMap_apply_of_trivial hΩ hmem hf hn htriv (δμ, 0) (0, u)

end MixedSecondJet

end LyapunovSchmidtSplitting

/-! ### 2. Analytic Division at Degenerate Parameter Zero (`dividedPow`) -/

section DividedPow

/-- Taylor-integral division by $a^m$ at parameter $a = 0$: for $m = 0$, $h$ itself; for
$m = k + 1$,
$\mathcal{D}_{k+1} h(a, y) = \frac{1}{k!} \int_0^1 (1 - t)^k \partial_1^{k+1} h(t a, y)\,dt$. -/
@[expose] noncomputable def dividedPow {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) (h : ℝ × E → F) : ℝ × E → F :=
  match m with
  | 0 => h
  | k + 1 => fun p ↦ (k.factorial : ℝ)⁻¹ •
      ∫ t in (0 : ℝ)..1, (1 - t) ^ k • iteratedDeriv (k + 1) (fun s ↦ h (s, p.2)) (t * p.1)

/-- Definitional unfolding of `Bifurcation.dividedPow`. -/
theorem dividedPow_def {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) (h : ℝ × E → F) :
    dividedPow m h = match m with
      | 0 => h
      | k + 1 => fun p ↦ (k.factorial : ℝ)⁻¹ •
          ∫ t in (0 : ℝ)..1,
            (1 - t) ^ k • iteratedDeriv (k + 1) (fun s ↦ h (s, p.2)) (t * p.1) := rfl

/-- Zero-order specialization: `dividedPow 0 h = h`. -/
@[simp, grind =] theorem dividedPow_zero {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : ℝ × E → F) : dividedPow 0 h = h := rfl

/-- Successor formula for `dividedPow (k + 1) h p`. -/
@[simp, grind =] theorem dividedPow_succ {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (h : ℝ × E → F) (p : ℝ × E) :
    dividedPow (k + 1) h p = (k.factorial : ℝ)⁻¹ •
      ∫ t in (0 : ℝ)..1,
        (1 - t) ^ k • iteratedDeriv (k + 1) (fun s ↦ h (s, p.2)) (t * p.1) := rfl

/-- **Analyticity preservation under `dividedPow`**: if `h : ℝ × E → F` into a real Banach space
`F` is analytic at `(0, y₀)`, then `dividedPow m h` is analytic at `(0, y₀)` for every `m : ℕ`. -/
theorem analyticAt_dividedPow {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {h : ℝ × E → F} {y₀ : E} (hh : AnalyticAt ℝ h (0, y₀)) (m : ℕ) :
    AnalyticAt ℝ (dividedPow m h) (0, y₀) := by
  cases m with
  | zero => simpa using hh
  | succ k =>
    let swap : E × ℝ → ℝ × E := fun q ↦ (q.2, q.1)
    have hswap : AnalyticAt ℝ (h ∘ swap) (y₀, 0) :=
      hh.comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl
    have hD_swap : AnalyticAt ℝ
        (fun q : E × ℝ ↦ iteratedDeriv (k + 1) (fun s ↦ h (s, q.1)) q.2) (y₀, 0) :=
      hswap.iteratedDeriv_snd (k + 1)
    let g : ℝ × E → F := fun p ↦ iteratedDeriv (k + 1) (fun s ↦ h (s, p.2)) p.1
    have hg : AnalyticAt ℝ g (0, y₀) :=
      hD_swap.comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl
    let L : ℝ → (ℝ × E) →L[ℝ] (ℝ × E) := fun t ↦
      t • ((ContinuousLinearMap.inl ℝ ℝ E).comp (ContinuousLinearMap.fst ℝ ℝ E)) +
        (ContinuousLinearMap.inr ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ E)
    have hL_cont : Continuous L := (continuous_id.smul continuous_const).add continuous_const
    have hL1 : ∀ᵐ t : ℝ, t ∈ Ι (0 : ℝ) 1 → ‖L t‖ ≤ 1 := by
      refine .of_forall fun t ht ↦ ?_
      rw [uIoc_of_le zero_le_one] at ht
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
      have h1 : ‖t • p.1‖ ≤ ‖p‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (le_max_left _ _)
      simpa [L, Prod.norm_def] using max_le h1 (le_max_right ‖p.1‖ ‖p.2‖)
    let w : ℝ → ℝ := fun t ↦ (1 - t) ^ k
    have hw_cont : Continuous w := by fun_prop
    have hw1 : ∀ᵐ t : ℝ, t ∈ Ι (0 : ℝ) 1 → ‖w t‖ ≤ 1 := by
      refine .of_forall fun t ht ↦ ?_
      rw [uIoc_of_le zero_le_one] at ht
      rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact pow_le_one₀ (sub_nonneg.mpr ht.2) (sub_le_self 1 ht.1.le)
    have hint_an := hg.intervalIntegral_smul_comp hw_cont.aestronglyMeasurable hw1
      hL_cont.aestronglyMeasurable hL1
    have hform : (fun p : ℝ × E ↦ (k.factorial : ℝ)⁻¹ •
        ∫ t in (0 : ℝ)..1, w t • g ((0, y₀) + L t (p - (0, y₀)))) = dividedPow (k + 1) h := by
      ext p
      simp [dividedPow_succ, g, w, L]
    rw [← hform]
    exact hint_an.const_smul

/-- **Local factorization via `dividedPow`**: if `h : ℝ × E → F` into a real Banach space `F`
is analytic at `(0, y₀)` and `iteratedDeriv j (fun s ↦ h (s, y)) 0 = 0` for all `j < m` near
`y₀`, then `p.1 ^ m • dividedPow m h p = h p` near `(0, y₀)`. -/
theorem eventually_pow_smul_dividedPow {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {h : ℝ × E → F} {y₀ : E} (hh : AnalyticAt ℝ h (0, y₀)) {m : ℕ}
    (hvan : ∀ᶠ y in 𝓝 y₀, ∀ j < m, iteratedDeriv j (fun s ↦ h (s, y)) 0 = 0) :
    ∀ᶠ p : ℝ × E in 𝓝 (0, y₀), p.1 ^ m • dividedPow m h p = h p := by
  cases m with
  | zero => exact .of_forall fun p ↦ by simp
  | succ k =>
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp ((isOpen_analyticAt ℝ h).mem_nhds hh)
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp hA
    have hnhds1 : ∀ᶠ p : ℝ × E in 𝓝 (0, y₀), p.1 ∈ Metric.ball (0 : ℝ) δ :=
      continuousAt_fst.preimage_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)
    have hnhds2 : ∀ᶠ p : ℝ × E in 𝓝 (0, y₀), p.2 ∈ B := continuousAt_snd.preimage_mem_nhds hB
    have hnhds3 : ∀ᶠ p : ℝ × E in 𝓝 (0, y₀),
        ∀ j < k + 1, iteratedDeriv j (fun s ↦ h (s, p.2)) 0 = 0 :=
      (continuousAt_snd (p := (0, y₀))).tendsto.eventually hvan
    filter_upwards [hnhds1, hnhds2, hnhds3] with ⟨a, y⟩ ha_ball hyB hy_van
    have hmem (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : AnalyticAt ℝ h (t * a, y) := by
      refine hAB ⟨hδ_ball ?_, hyB⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ha_ball ⊢
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt ha_ball
    have hcd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        ContDiffAt ℝ (k + 1) (fun s ↦ h (s, y)) (0 + t • a) := by
      simpa [Function.comp_def] using
        (hmem t ht).contDiffAt.comp (t * a) (contDiffAt_id.prodMk contDiffAt_const)
    have hT := map_add_eq_sum_add_integral_iteratedFDeriv (n := k) (x := (0 : ℝ)) (y := a) hcd
    have hsum : ∑ j ∈ Finset.range (k + 1),
        (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j (fun s ↦ h (s, y)) 0 (fun _ ↦ a) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
          hy_van j (Finset.mem_range.mp hj), smul_zero, smul_zero]
    have hint : (∫ t in (0 : ℝ)..1,
        (1 - t) ^ k • iteratedFDeriv ℝ (k + 1) (fun s ↦ h (s, y)) (0 + t • a) (fun _ ↦ a)) =
        a ^ (k + 1) • ∫ t in (0 : ℝ)..1,
          (1 - t) ^ k • iteratedDeriv (k + 1) (fun s ↦ h (s, y)) (t * a) := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [zero_add, smul_eq_mul, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
        Finset.prod_const, Finset.card_fin, smul_comm]
    rw [zero_add, hsum, zero_add, hint, smul_comm] at hT
    simpa [dividedPow_succ] using hT.symm

/-- **Boundary value of `dividedPow` at `a = 0`**:
`dividedPow m h (0, y₀) = (m ! : ℝ)⁻¹ • iteratedDeriv m (fun s ↦ h (s, y₀)) 0`. -/
theorem dividedPow_zero_left {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (m : ℕ) (h : ℝ × E → F) (y₀ : E) :
    dividedPow m h (0, y₀) = (m.factorial : ℝ)⁻¹ • iteratedDeriv m (fun s ↦ h (s, y₀)) 0 := by
  cases m with
  | zero => simp
  | succ k =>
    have hint_w : ∫ t in (0 : ℝ)..1, (1 - t) ^ k = ((k : ℝ) + 1)⁻¹ := by
      simp [intervalIntegral.integral_comp_sub_left fun t : ℝ ↦ t ^ k, integral_pow]
    rw [dividedPow_succ]
    simp only [mul_zero, intervalIntegral.integral_smul_const, hint_w, smul_smul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]
    push_cast
    rfl

end DividedPow

/-! ### 3. Taylor Big-O Estimates and 1D Power-Series Coefficient Calculus -/

private lemma exists_ball_bound_and_differentiableAt {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E → G} {x₀ : E}
    (hg : ContDiffAt ℝ 1 g x₀) {U : Set E} (hU : U ∈ 𝓝 x₀) :
    ∃ r > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.ball x₀ r,
      z ∈ U ∧ ‖fderiv ℝ g z‖ ≤ M ∧ DifferentiableAt ℝ g z := by
  let M : ℝ := ‖fderiv ℝ g x₀‖ + 1
  have hcont : ContinuousAt (fderiv ℝ g) x₀ := (hg.fderiv_right (m := 0) le_rfl).continuousAt
  have hbound : ∀ᶠ z in 𝓝 x₀, ‖fderiv ℝ g z‖ ≤ M := by
    filter_upwards [hcont.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with z hz
    rw [dist_eq_norm] at hz
    linarith [norm_sub_norm_le (fderiv ℝ g z) (fderiv ℝ g x₀)]
  have hdiff : ∀ᶠ z in 𝓝 x₀, DifferentiableAt ℝ g z :=
    (hg.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt one_ne_zero
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hU (Filter.inter_mem hbound hdiff))
  exact ⟨r, hr, M, by positivity, fun z hz ↦ ⟨(hr_sub hz).1, (hr_sub hz).2.1, (hr_sub hz).2.2⟩⟩

/-- **Cubic big-$O$ estimate for `ContDiff.taylorRemainder2`**: if `f : E → F` into a real
Banach space `F` is $C^3$ at `x₀`, then `taylorRemainder2 f x₀ =O[𝓝 0] (fun h ↦ ‖h‖ ^ 3)`. -/
theorem isBigO_taylorRemainder2_norm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} {x₀ : E}
    (hf : ContDiffAt ℝ 3 f x₀) :
    ContDiff.taylorRemainder2 f x₀ =O[𝓝 0] (fun h : E ↦ ‖h‖ ^ 3) := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hf.contDiffOn (m := 3) le_rfl (by simp)
  have hD2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) x₀ :=
    (hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  obtain ⟨r, hr, M, hM0, hr_sub⟩ := exists_ball_bound_and_differentiableAt hD2 hU_nhds
  refine Asymptotics.isBigO_iff.2 ⟨(1 / 2 : ℝ) * M, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hseg : segment ℝ x₀ (x₀ + h) ⊆ Metric.ball x₀ r :=
    (convex_ball x₀ r).segment_subset (Metric.mem_ball_self hr)
      (by simpa [Metric.mem_ball, dist_eq_norm] using hh)
  have hosc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ f) (x₀ + t • h) - fderiv ℝ (fderiv ℝ f) x₀‖ ≤ M * ‖h‖ := fun t ht ↦ by
    have hxt : x₀ + t • h ∈ Metric.ball x₀ r := hseg ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1,
      sub_add_cancel 1 t, by module⟩
    have hmv := (convex_ball x₀ r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hr_sub z hz).2.2) (fun z hz ↦ (hr_sub z hz).2.1)
      (Metric.mem_ball_self hr) hxt
    have hdist : ‖x₀ + t • h - x₀‖ ≤ ‖h‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    exact hmv.trans (mul_le_mul_of_nonneg_left hdist hM0)
  have hle := ContDiff.norm_taylorRemainder2_le_of_contDiffOn Metric.isOpen_ball
    ((hU_cd.mono fun z hz ↦ (hr_sub z hz).1).of_le (by norm_num)) hseg hosc
  rw [Real.norm_of_nonneg (by positivity)]
  exact hle.trans_eq (by ring)

end Bifurcation

/-- Analytic specialization of `Bifurcation.isBigO_taylorRemainder2_norm`. -/
theorem AnalyticAt.isBigO_taylorRemainder2_norm {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {x₀ : E} (hf : AnalyticAt ℝ f x₀) :
    ContDiff.taylorRemainder2 f x₀ =O[𝓝 0] (fun h : E ↦ ‖h‖ ^ 3) :=
  Bifurcation.isBigO_taylorRemainder2_norm hf.contDiffAt

namespace Bifurcation

/-- **Quartic big-$O$ estimate for `ContDiff.taylorRemainder3`**: if `f : E → F` into a real
Banach space `F` is $C^4$ at `x₀`, then `taylorRemainder3 f x₀ =O[𝓝 0] (fun h ↦ ‖h‖ ^ 4)`. -/
theorem isBigO_taylorRemainder3_norm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} {x₀ : E}
    (hf : ContDiffAt ℝ 4 f x₀) :
    ContDiff.taylorRemainder3 f x₀ =O[𝓝 0] (fun h : E ↦ ‖h‖ ^ 4) := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hf.contDiffOn (m := 4) le_rfl (by simp)
  have hD3 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) x₀ :=
    ((hf.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)
  obtain ⟨r, hr, M, hM0, hr_sub⟩ := exists_ball_bound_and_differentiableAt hD3 hU_nhds
  have hball_cd : ContDiffOn ℝ 4 f (Metric.ball x₀ r) := hU_cd.mono fun z hz ↦ (hr_sub z hz).1
  refine Asymptotics.isBigO_iff.2 ⟨(1 / 2 : ℝ) * M, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hball (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : x₀ + t • h ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hh
  have hT := map_add_eq_sum_add_integral_iteratedFDeriv (n := 2) (f := f) (x := x₀) (y := h)
    fun t ht ↦ ((hball_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hball t ht))).of_le
      (by norm_num))
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, inv_one, one_smul,
    iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, iteratedFDeriv_two_apply] at hT
  have hcongr :
      (∫ t in (0 : ℝ)..1, (1 - t) ^ 2 • iteratedFDeriv ℝ 3 f (x₀ + t • h) (fun _ ↦ h)) =
        ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x₀ + t • h) h h h :=
    intervalIntegral.integral_congr fun t _ ↦ congrArg ((1 - t) ^ 2 • ·)
      (by rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]; rfl)
  rw [hcongr] at hT
  have hR2 : ContDiff.taylorRemainder2 f x₀ h = (1 / 2 : ℝ) • ∫ t in (0 : ℝ)..1,
      (1 - t) ^ 2 • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x₀ + t • h) h h h := by
    rw [ContDiff.taylorRemainder2_def, hT, show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num]; abel
  have hint_sq : ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 = (1 / 3 : ℝ) := by
    simp only [intervalIntegral.integral_comp_sub_left fun t : ℝ ↦ t ^ 2, integral_pow]; norm_num
  have hconst : (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x₀ h h h =
      (1 / 2 : ℝ) • ∫ t in (0 : ℝ)..1,
        (1 - t) ^ 2 • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x₀ h h h := by
    rw [intervalIntegral.integral_smul_const, hint_sq, smul_smul]; norm_num
  have hcont3 : ContinuousOn
      (fun t : ℝ ↦ (1 - t) ^ 2 • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x₀ + t • h) h h h)
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    have hc3 : ContinuousAt (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (x₀ + t • h) :=
      ((((hball_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hball t ht))).fderiv_right (m := 3)
        (by norm_num)).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 0)
        (by norm_num)).continuousAt
    have hev : ContinuousAt (fun s : ℝ ↦
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x₀ + s • h) h h h) t :=
      (ContinuousLinearMap.apply ℝ F h).continuous.continuousAt.comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] F) h).continuous.continuousAt.comp
          ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E →L[ℝ] F) h).continuous.continuousAt.comp
            (hc3.comp (f := fun s : ℝ ↦ x₀ + s • h) (by fun_prop))))
    exact ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s) ^ 2).continuousAt.smul
      hev).continuousWithinAt
  have hconst_int : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) ^ 2 • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x₀ h h h) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦
      (1 - t) ^ 2 • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x₀ h h h).intervalIntegrable 0 1
  have hR3 : ContDiff.taylorRemainder3 f x₀ h = (1 / 2 : ℝ) • ∫ t in (0 : ℝ)..1,
      (1 - t) ^ 2 • (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x₀ + t • h) h h h -
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x₀ h h h) := by
    rw [ContDiff.taylorRemainder3_eq_taylorRemainder2_sub, hR2, hconst, ← smul_sub,
      ← intervalIntegral.integral_sub hcont3.intervalIntegrable hconst_int]
    exact congrArg ((1 / 2 : ℝ) • ·)
      (intervalIntegral.integral_congr fun t _ ↦ (smul_sub _ _ _).symm)
  have hosc : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - t) ^ 2 • (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x₀ + t • h) h h h -
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x₀ h h h)‖ ≤ M * ‖h‖ ^ 4 := fun t ht ↦ by
    have h1t : (1 - t) ^ 2 ≤ 1 := by have : 0 ≤ 1 - t := sub_nonneg.mpr ht.2; nlinarith [ht.1, ht.2]
    have hmv := (convex_ball x₀ r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hr_sub z hz).2.2) (fun z hz ↦ (hr_sub z hz).2.1)
      (Metric.mem_ball_self hr) (hball t ⟨ht.1.le, ht.2⟩)
    have hdist : ‖x₀ + t • h - x₀‖ ≤ ‖h‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    let D := fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x₀ + t • h) - fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x₀
    have hD_le : ‖D h h h‖ ≤ ‖D‖ * ‖h‖ * ‖h‖ * ‖h‖ :=
      ((D h h).le_opNorm h).trans <| mul_le_mul_of_nonneg_right
        (((D h).le_opNorm h).trans <| mul_le_mul_of_nonneg_right (D.le_opNorm h) (norm_nonneg _))
        (norm_nonneg _)
    have hD_norm : ‖D‖ ≤ M * ‖h‖ := hmv.trans (mul_le_mul_of_nonneg_left hdist hM0)
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    calc (1 - t) ^ 2 * ‖D h h h‖ ≤ 1 * (‖D‖ * ‖h‖ * ‖h‖ * ‖h‖) :=
          mul_le_mul h1t hD_le (norm_nonneg _) zero_le_one
      _ = ‖D‖ * ‖h‖ * ‖h‖ * ‖h‖ := one_mul _
      _ ≤ (M * ‖h‖) * ‖h‖ * ‖h‖ * ‖h‖ := by gcongr
      _ = M * ‖h‖ ^ 4 := by ring
  have hint_le : ‖∫ t in (0 : ℝ)..1,
      (1 - t) ^ 2 • (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x₀ + t • h) h h h -
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x₀ h h h)‖ ≤ M * ‖h‖ ^ 4 :=
    (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall hosc) (intervalIntegrable_const (c := M * ‖h‖ ^ 4))).trans_eq
      (by simp)
  rw [hR3, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
    Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by ring)

end Bifurcation

/-- Analytic specialization of `Bifurcation.isBigO_taylorRemainder3_norm`. -/
theorem AnalyticAt.isBigO_taylorRemainder3_norm {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {x₀ : E} (hf : AnalyticAt ℝ f x₀) :
    ContDiff.taylorRemainder3 f x₀ =O[𝓝 0] (fun h : E ↦ ‖h‖ ^ 4) :=
  Bifurcation.isBigO_taylorRemainder3_norm hf.contDiffAt

namespace Bifurcation

/-- **Analytic big-$O$ vanishing from lower-order derivatives**: if `f : ℝ → F` into a real
Banach space `F` is analytic at `0` and `iteratedDeriv j f 0 = 0` for all `j < m`, then
`f =O[𝓝 0] (fun a : ℝ ↦ a ^ m)`. -/
theorem isBigO_of_iteratedDeriv_lt_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : ℝ → F} {m : ℕ} (hf : AnalyticAt ℝ f 0)
    (hvan : ∀ j < m, iteratedDeriv j f 0 = 0) :
    f =O[𝓝 0] (fun a : ℝ ↦ a ^ m) := by
  have hord : (m : ℕ∞) ≤ analyticOrderAt f 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).2 hvan
  obtain ⟨g, hg, hfg⟩ := (natCast_le_analyticOrderAt hf).1 hord
  refine Asymptotics.isBigO_iff.2 ⟨‖g 0‖ + 1, ?_⟩
  have hg_bound : ∀ᶠ a in 𝓝 (0 : ℝ), ‖g a‖ ≤ ‖g 0‖ + 1 := by
    filter_upwards [hg.continuousAt.eventually (Metric.ball_mem_nhds (g 0) zero_lt_one)]
      with a ha
    rw [dist_eq_norm] at ha
    linarith [norm_sub_norm_le (g a) (g 0)]
  filter_upwards [hfg, hg_bound] with a ha hga
  rw [ha, sub_zero, norm_smul]
  exact (mul_le_mul_of_nonneg_left hga (norm_nonneg (a ^ m))).trans_eq (mul_comm _ _)

end Bifurcation

/-- **Punctured nonvanishing from a nonzero iterated derivative**: if `f : 𝕜 → F` is analytic at
`x₀` and `iteratedDeriv m f x₀ ≠ 0` for some `m : ℕ`, then `f a ≠ 0` on a punctured neighborhood
of `x₀`. -/
theorem AnalyticAt.eventually_ne_zero_of_iteratedDeriv_ne_zero
    {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : 𝕜 → F} {x₀ : 𝕜} {m : ℕ} (hf : AnalyticAt 𝕜 f x₀)
    (hne : iteratedDeriv m f x₀ ≠ 0) :
    ∀ᶠ a in 𝓝[≠] x₀, f a ≠ 0 := by
  refine hf.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hzero ↦ hne ?_
  have hev : f =ᶠ[𝓝 x₀] 0 := hzero
  rw [hev.iteratedDeriv_eq m]
  simp

namespace Bifurcation

private lemma factorial_inv_mul_choose {m i : ℕ} (him : i ≤ m) :
    (m.factorial : ℝ)⁻¹ * (m.choose i : ℝ) = ((m - i).factorial : ℝ)⁻¹ * (i.factorial : ℝ)⁻¹ := by
  have hfac : (m.choose i : ℝ) * (i.factorial : ℝ) * ((m - i).factorial : ℝ) = (m.factorial : ℝ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial him
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hi0 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hmi0 : ((m - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m - i).factorial_ne_zero
  have hch0 : (m.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos him).ne'
  rw [← hfac]; field_simp

/-- **Cauchy-product formula for scalar-vector products at `0`**:
`(m! : ℝ)⁻¹ • iteratedDeriv m (fun a ↦ c a • u a) 0` equals
`∑ i ∈ Finset.range (m + 1), ((m - i)!⁻¹ * iteratedDeriv (m - i) c 0) •`
`(i!⁻¹ • iteratedDeriv i u 0)`. -/
theorem iteratedDeriv_smul_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℝ → ℝ} {u : ℝ → F} {m : ℕ} (hc : ContDiffAt ℝ m c 0) (hu : ContDiffAt ℝ m u 0) :
    (m.factorial : ℝ)⁻¹ • iteratedDeriv m (fun a ↦ c a • u a) 0 =
      ∑ i ∈ Finset.range (m + 1),
        (((m - i).factorial : ℝ)⁻¹ * iteratedDeriv (m - i) c 0) •
          ((i.factorial : ℝ)⁻¹ • iteratedDeriv i u 0) := by
  have hfun : (fun a ↦ c a • u a) = c • u := rfl
  have hleib := iteratedDerivWithin_smul (Set.mem_univ (0 : ℝ)) uniqueDiffOn_univ
    (n := m) hc.contDiffWithinAt hu.contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at hleib
  rw [hfun, hleib, Finset.smul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Nat.add_sub_cancel]
  rw [Nat.sub_sub_self him, Nat.choose_symm him, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, smul_smul]
  congr 1
  rw [factorial_inv_mul_choose him]; ring

/-- **Cauchy-product formula for ring products at `0`**:
in a normed `ℝ`-algebra `A`, `(m! : ℝ)⁻¹ • iteratedDeriv m (fun a ↦ u a * v a) 0` equals
`∑ i ∈ Finset.range (m + 1), ((m - i)!⁻¹ • iteratedDeriv (m - i) u 0) *`
`(i!⁻¹ • iteratedDeriv i v 0)`. -/
theorem iteratedDeriv_mul_zero {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {u v : ℝ → A} {m : ℕ} (hu : ContDiffAt ℝ m u 0) (hv : ContDiffAt ℝ m v 0) :
    (m.factorial : ℝ)⁻¹ • iteratedDeriv m (fun a ↦ u a * v a) 0 =
      ∑ i ∈ Finset.range (m + 1),
        (((m - i).factorial : ℝ)⁻¹ • iteratedDeriv (m - i) u 0) *
          ((i.factorial : ℝ)⁻¹ • iteratedDeriv i v 0) := by
  have hfun : (fun a ↦ u a * v a) = u * v := rfl
  have hleib := iteratedDeriv_mul (n := m) (x := (0 : ℝ)) hu hv
  rw [hfun, hleib, Finset.smul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Nat.add_sub_cancel]
  rw [Nat.sub_sub_self him, Nat.choose_symm him, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
  congr 1
  exact factorial_inv_mul_choose him

/-- If `f : 𝕜 → F` vanishes on a neighborhood of `x₀`, then all its iterated derivatives at `x₀`
vanish. -/
theorem iteratedDeriv_eq_zero_of_eventuallyEq_zero {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {x₀ : 𝕜}
    (hf : f =ᶠ[𝓝 x₀] 0) (m : ℕ) : iteratedDeriv m f x₀ = 0 := by
  rw [hf.iteratedDeriv_eq m]
  simp

/-- Postcomposing a $C^m$ curve `u : 𝕜 → E` with a continuous linear map `L : E →L[𝕜] F` commutes
with `iteratedDeriv m`. -/
theorem iteratedDeriv_comp_continuousLinearMap {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (L : E →L[𝕜] F) {u : 𝕜 → E} {m : ℕ} {x₀ : 𝕜} (hu : ContDiffAt 𝕜 m u x₀) :
    iteratedDeriv m (fun a ↦ L (u a)) x₀ = L (iteratedDeriv m u x₀) :=
  L.iteratedDeriv_comp_left hu le_rfl

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- **Analyticity witness for `coupledQuadraticSplitting`**: the complementary map of
`coupledQuadraticSplitting` is real-analytic at `(0, 0)`. -/
theorem analyticAt_complementMap_coupledQuadraticMap :
    AnalyticAt ℝ (coupledQuadraticSplitting.complementMap isOpen_univ (Set.mem_univ (0, 0))
      contDiff_coupledQuadraticMap.contDiffOn WithTop.top_ne_zero) (0, 0) :=
  coupledQuadraticSplitting.analyticAt_complementMap_base isOpen_univ (Set.mem_univ (0, 0))
    contDiff_coupledQuadraticMap.contDiffOn

/-- **Analyticity witness for `coupledQuadraticSplitting`**: the reduced map of
`coupledQuadraticSplitting` is real-analytic at `(0, 0)`. -/
theorem analyticAt_reducedMap_coupledQuadraticMap :
    AnalyticAt ℝ (coupledQuadraticSplitting.reducedMap isOpen_univ (Set.mem_univ (0, 0))
      contDiff_coupledQuadraticMap.contDiffOn WithTop.top_ne_zero) (0, 0) :=
  coupledQuadraticSplitting.analyticAt_reducedMap_base isOpen_univ (Set.mem_univ (0, 0))
    contDiff_coupledQuadraticMap.contDiffOn

private noncomputable def quadTermDeriv {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (φ₁ φ₂ : G →L[ℝ] ℝ) (e : H) :
    G →L[ℝ] G →L[ℝ] H :=
  φ₁.smulRight (φ₂.smulRight e) + φ₂.smulRight (φ₁.smulRight e)

private lemma hasFDerivAt_quadTerm {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (φ₁ φ₂ : G →L[ℝ] ℝ) (e : H) (q : G) :
    HasFDerivAt (fun x ↦ (φ₁ x * φ₂ x) • e) (quadTermDeriv φ₁ φ₂ e q) q := by
  have hmul := φ₁.hasFDerivAt.mul φ₂.hasFDerivAt (x := q)
  convert hmul.smul_const e using 1
  ext dp
  simp [quadTermDeriv, add_smul, mul_smul]

private noncomputable def planarE0 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private noncomputable def planarE1 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private noncomputable def planarFst : (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ _

private noncomputable def planarProj0 : (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ ℝ _)

private noncomputable def planarProj1 : (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (1 : Fin 2)).comp (ContinuousLinearMap.snd ℝ ℝ _)

private noncomputable def planarLin :
    (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  planarProj1.smulRight planarE1

private lemma fderiv_fderiv_coupledQuadraticMap_inl_inr (δμ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ coupledQuadraticMap) (0, 0) (δμ, 0) (0, u) =
      (δμ * u 0) • planarE0 := by
  let M : (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    quadTermDeriv planarFst planarProj0 planarE0 +
      quadTermDeriv planarProj0 planarProj1 planarE0 +
      quadTermDeriv planarProj0 planarProj0 (-planarE1)
  have hf1 : fderiv ℝ coupledQuadraticMap = fun q ↦ planarLin + M q := funext fun q ↦ by
    have hF_eq : coupledQuadraticMap = fun x ↦
        planarLin x + ((planarFst x * planarProj0 x) • planarE0 +
          (planarProj0 x * planarProj1 x) • planarE0 +
          (planarProj0 x * planarProj0 x) • (-planarE1)) := by
      funext x; rw [coupledQuadraticMap_def]
      ext i; fin_cases i
      · simp [planarLin, planarFst, planarProj0, planarProj1, planarE0, planarE1]
      · simp [planarLin, planarFst, planarProj0, planarProj1, planarE0, planarE1]; ring
    have hd : HasFDerivAt coupledQuadraticMap (planarLin + M q) q := by
      rw [hF_eq]
      exact planarLin.hasFDerivAt.add (((hasFDerivAt_quadTerm planarFst planarProj0 planarE0 q).add
        (hasFDerivAt_quadTerm planarProj0 planarProj1 planarE0 q)).add
        (hasFDerivAt_quadTerm planarProj0 planarProj0 (-planarE1) q))
    exact hd.fderiv
  have hd2 : HasFDerivAt (fderiv ℝ coupledQuadraticMap) M (0, 0) := by
    rw [hf1]; simpa using M.hasFDerivAt.const_add planarLin
  rw [hd2.fderiv]
  simp [M, quadTermDeriv, planarFst, planarProj0, planarProj1, planarE0, planarE1, smul_smul]

/-- **Mixed second-derivative witness on `coupledQuadraticSplitting`**:
`fderiv_fderiv_complementMap_inl_inr` computes the mixed parameter–kernel second derivative of
`coupledQuadraticSplitting.complementMap` at `(0, 0)` from `(δμ * u₀) e₀`. -/
theorem fderiv_fderiv_complementMap_coupledQuadraticMap_inl_inr (δμ : ℝ)
    (u : (spatialFDeriv (𝕜 := ℝ) coupledQuadraticMap 0 0).ker) :
    fderiv ℝ (fderiv ℝ (coupledQuadraticSplitting.complementMap isOpen_univ
        (Set.mem_univ (0, 0)) contDiff_coupledQuadraticMap.contDiffOn WithTop.top_ne_zero))
        (0, 0) (δμ, 0) (0, u) =
      -coupledQuadraticSplitting.equivRange.symm (coupledQuadraticSplitting.projRange
        ((δμ * (u : EuclideanSpace ℝ (Fin 2)) 0) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) := by
  rw [coupledQuadraticSplitting.fderiv_fderiv_complementMap_inl_inr isOpen_univ
    (Set.mem_univ (0, 0)) contDiff_coupledQuadraticMap.contDiffOn le_top
    (Filter.Eventually.of_forall coupledQuadraticMap_zero) δμ u,
    fderiv_fderiv_coupledQuadraticMap_inl_inr]
  rfl

/-- Smooth planar shear operator `(μ, x) ↦ (μ x₀) e₀ + (x₁ + μ x₀) e₁` exhibiting a nonzero
mixed parameter–kernel second derivative for its Lyapunov–Schmidt complementary map. -/
@[expose] noncomputable def shearQuadraticMap
    (q : ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (q.1 * EuclideanSpace.proj (0 : Fin 2) q.2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
  (EuclideanSpace.proj (1 : Fin 2) q.2 + q.1 * EuclideanSpace.proj (0 : Fin 2) q.2) •
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Definitional unfolding of `Bifurcation.shearQuadraticMap`. -/
theorem shearQuadraticMap_def (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    shearQuadraticMap q =
      (q.1 * EuclideanSpace.proj (0 : Fin 2) q.2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (EuclideanSpace.proj (1 : Fin 2) q.2 + q.1 * EuclideanSpace.proj (0 : Fin 2) q.2) •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := rfl

/-- `shearQuadraticMap` vanishes along the trivial branch `x = 0`. -/
@[simp, grind =] theorem shearQuadraticMap_zero (μ : ℝ) : shearQuadraticMap (μ, 0) = 0 := by
  simp [shearQuadraticMap]

/-- Analyticity (`C^ω`) of `shearQuadraticMap`. -/
theorem contDiff_shearQuadraticMap : ContDiff ℝ ω shearQuadraticMap := by
  rw [funext shearQuadraticMap_def]; fun_prop

private noncomputable def shearQuadDeriv :
    (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  quadTermDeriv planarFst planarProj0 planarE0 + quadTermDeriv planarFst planarProj0 planarE1

private lemma fderiv_shearQuadraticMap_eq (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ shearQuadraticMap q = planarLin + shearQuadDeriv q := by
  have hF_eq : shearQuadraticMap = fun x ↦
      planarLin x + ((planarFst x * planarProj0 x) • planarE0 +
        (planarFst x * planarProj0 x) • planarE1) := by
    funext x; rw [shearQuadraticMap_def]
    simp [planarLin, planarFst, planarProj0, planarProj1, planarE0, planarE1, add_smul]; abel
  have hd : HasFDerivAt shearQuadraticMap (planarLin + shearQuadDeriv q) q := by
    rw [hF_eq]
    exact planarLin.hasFDerivAt.add
      ((hasFDerivAt_quadTerm planarFst planarProj0 planarE0 q).add
        (hasFDerivAt_quadTerm planarFst planarProj0 planarE1 q))
  exact hd.fderiv

/-- Spatial Fréchet derivative of `shearQuadraticMap` at `(0, 0)` sends `x ↦ x₁ e₁`. -/
theorem spatialFDeriv_shearQuadraticMap :
    spatialFDeriv (𝕜 := ℝ) shearQuadraticMap 0 0 =
      ContinuousLinearMap.smulRight (EuclideanSpace.proj (1 : Fin 2))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  ext x; rw [spatialFDeriv_apply, fderiv_shearQuadraticMap_eq]
  simp [planarLin, planarProj1, planarE1, shearQuadDeriv, quadTermDeriv, planarFst, planarProj0]

/-- Rank-one Lyapunov–Schmidt splitting of `shearQuadraticMap` at `(0, 0)`. -/
noncomputable def shearQuadraticSplitting :
    LyapunovSchmidtSplitting (spatialFDeriv (𝕜 := ℝ) shearQuadraticMap 0 0) :=
  LyapunovSchmidtSplitting.ofRankOne (spatialFDeriv (𝕜 := ℝ) shearQuadraticMap 0 0)
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (EuclideanSpace.proj (0 : Fin 2)) (by simp)
    (by rw [spatialFDeriv_shearQuadraticMap]; ext x
        simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.smulRight_apply, Submodule.mem_span_singleton]
        refine ⟨fun hx ↦ ⟨x 0, ?_⟩, fun ⟨c, hc⟩ ↦ by subst hc; simp⟩
        have hx1 : x 1 = 0 := by simpa using congrArg (EuclideanSpace.proj (1 : Fin 2)) hx
        ext i; fin_cases i <;> simp [hx1])
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (EuclideanSpace.proj (0 : Fin 2)) (by simp)
    (by rw [spatialFDeriv_shearQuadraticMap]; ext y
        simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.smulRight_apply, LinearMap.mem_ker]
        refine ⟨fun ⟨x, hx⟩ ↦ by subst hx; simp, fun (hy0 : y 0 = 0) ↦ ⟨y, ?_⟩⟩
        ext i; fin_cases i <;> simp [hy0])

/-- **Nonzero mixed second-derivative witness** for `fderiv_fderiv_complementMap_inl_inr`: on
`shearQuadraticSplitting`, `D²_{μ,u} ψ(0, 0)(1, e₀) = -e₁ ≠ 0`. -/
theorem fderiv_fderiv_complementMap_shearQuadraticMap_ne_zero :
    ∃ u : (spatialFDeriv (𝕜 := ℝ) shearQuadraticMap 0 0).ker,
      (u : EuclideanSpace ℝ (Fin 2)) ≠ 0 ∧
      ((fderiv ℝ (fderiv ℝ (shearQuadraticSplitting.complementMap isOpen_univ
          (Set.mem_univ (0, 0)) contDiff_shearQuadraticMap.contDiffOn WithTop.top_ne_zero))
          (0, 0) (1, 0) (0, u) : shearQuadraticSplitting.domCompl) :
        EuclideanSpace ℝ (Fin 2)) = -EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∧
      fderiv ℝ (fderiv ℝ (shearQuadraticSplitting.complementMap isOpen_univ
          (Set.mem_univ (0, 0)) contDiff_shearQuadraticMap.contDiffOn WithTop.top_ne_zero))
          (0, 0) (1, 0) (0, u) ≠ 0 := by
  let u : (spatialFDeriv (𝕜 := ℝ) shearQuadraticMap 0 0).ker :=
    ⟨planarE0, by rw [LinearMap.mem_ker, spatialFDeriv_shearQuadraticMap]; simp [planarE0]⟩
  have hu_ne : (u : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h ↦ by
    have h0 := congrArg (EuclideanSpace.proj (0 : Fin 2)) h
    norm_num [u, planarE0] at h0
  have hd2 : fderiv ℝ (fderiv ℝ shearQuadraticMap) (0, 0) (1, 0)
      (0, (u : EuclideanSpace ℝ (Fin 2))) = planarE0 + planarE1 := by
    have h := ((shearQuadDeriv.hasFDerivAt (x := (0, 0))).const_add planarLin).fderiv
    rw [show (fun q ↦ planarLin + shearQuadDeriv q) = fderiv ℝ shearQuadraticMap from
      (funext fderiv_shearQuadraticMap_eq).symm] at h
    rw [h]
    simp [shearQuadDeriv, quadTermDeriv, planarFst, planarProj0, u, planarE0, planarE1]
  have hmix := shearQuadraticSplitting.fderiv_fderiv_complementMap_inl_inr isOpen_univ
    (Set.mem_univ (0, 0)) contDiff_shearQuadraticMap.contDiffOn le_top
    (Filter.Eventually.of_forall shearQuadraticMap_zero) 1 u
  let w₁ : shearQuadraticSplitting.domCompl :=
    ⟨planarE1, by simp [shearQuadraticSplitting, planarE1]⟩
  have hLw₁ : spatialFDeriv (𝕜 := ℝ) shearQuadraticMap 0 0 (w₁ : EuclideanSpace ℝ (Fin 2)) =
      planarE1 :=
    (congrArg (fun T : _ →L[ℝ] _ ↦ T (w₁ : EuclideanSpace ℝ (Fin 2)))
      spatialFDeriv_shearQuadraticMap).trans (by ext i; fin_cases i <;> simp [w₁, planarE1])
  have hcodom : shearQuadraticSplitting.codomCompl = Submodule.span ℝ {planarE0} := by
    simp [shearQuadraticSplitting, planarE0]
  have he₀_coker : shearQuadraticSplitting.projRange planarE0 = 0 := by
    rw [shearQuadraticSplitting.projRange_apply_eq_zero_iff, hcodom]
    exact Submodule.mem_span_singleton_self planarE0
  have hval : fderiv ℝ (fderiv ℝ (shearQuadraticSplitting.complementMap isOpen_univ
      (Set.mem_univ (0, 0)) contDiff_shearQuadraticMap.contDiffOn WithTop.top_ne_zero))
      (0, 0) (1, 0) (0, u) = -w₁ := by
    rw [hmix, hd2, map_add, he₀_coker, zero_add, ← hLw₁,
      shearQuadraticSplitting.projRange_apply_domCompl w₁,
      shearQuadraticSplitting.equivRange.symm_apply_apply]
  have hcoe : ((-w₁ : shearQuadraticSplitting.domCompl) : EuclideanSpace ℝ (Fin 2)) =
      -planarE1 := rfl
  refine ⟨u, hu_ne, by rw [hval, hcoe]; rfl, fun h0 ↦ ?_⟩
  rw [hval] at h0
  have h1 := congrArg (EuclideanSpace.proj (1 : Fin 2)) ((congrArg Subtype.val h0).symm.trans hcoe)
  norm_num [planarE1] at h1

/-- **Positive `dividedPow 2` witness**: applying `dividedPow 2` to `(a, y) ↦ a ^ 2 * (y + 1)`
recovers `(a, y) ↦ y + 1` everywhere and satisfies `a ^ 2 * dividedPow 2 h (a, y) = h (a, y)`. -/
theorem dividedPow_two_quadratic_witness (p : ℝ × ℝ) :
    dividedPow 2 (fun q : ℝ × ℝ ↦ q.1 ^ 2 * (q.2 + 1)) p = p.2 + 1 ∧
      p.1 ^ 2 * dividedPow 2 (fun q : ℝ × ℝ ↦ q.1 ^ 2 * (q.2 + 1)) p = p.1 ^ 2 * (p.2 + 1) := by
  let h : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ 2 * (q.2 + 1)
  have hd2 (s : ℝ) : iteratedDeriv 2 (fun t ↦ h (t, p.2)) s = 2 * (p.2 + 1) := by
    have hfun : (fun t : ℝ ↦ h (t, p.2)) = fun t : ℝ ↦ (p.2 + 1) * t ^ 2 :=
      funext fun t ↦ by simp [h, mul_comm]
    rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    norm_num [Nat.descFactorial]; ring
  have hint : ∫ t in (0 : ℝ)..1, (1 - t) ^ 1 = (1 / 2 : ℝ) := by
    simp only [pow_one, intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable 0 1),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, integral_id]; norm_num
  have hval : dividedPow 2 h p = p.2 + 1 := by
    rw [dividedPow_succ]; simp_rw [hd2, smul_eq_mul]; rw [intervalIntegral.integral_mul_const, hint]
    ring
  exact ⟨hval, by rw [hval]⟩

/-- **Negative sharpness witness for `dividedPow`**: `(a, y) ↦ a * (y + 1)` is real-analytic at
`(0, 0)` (with `h (0, y) = 0`), yet dropping the `j = 1 < 2` vanishing hypothesis causes
`dividedPow 2 h = 0` identically and refutes `a ^ 2 • dividedPow 2 h (a, y) = h (a, y)` near
`(0, 0)`. -/
theorem not_eventually_pow_smul_dividedPow_linear :
    AnalyticAt ℝ (fun q : ℝ × ℝ ↦ q.1 * (q.2 + 1)) (0, 0) ∧
      (∀ p : ℝ × ℝ, dividedPow 2 (fun q : ℝ × ℝ ↦ q.1 * (q.2 + 1)) p = 0) ∧
      ¬ (∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
        p.1 ^ 2 • dividedPow 2 (fun q : ℝ × ℝ ↦ q.1 * (q.2 + 1)) p = p.1 * (p.2 + 1)) := by
  let h : ℝ × ℝ → ℝ := fun q ↦ q.1 * (q.2 + 1)
  have han : AnalyticAt ℝ h (0, 0) := analyticAt_fst.mul (analyticAt_snd.add analyticAt_const)
  have hd2 (p : ℝ × ℝ) (s : ℝ) : iteratedDeriv 2 (fun t ↦ h (t, p.2)) s = 0 := by
    have hfun : (fun t : ℝ ↦ h (t, p.2)) = fun t : ℝ ↦ (p.2 + 1) * t :=
      funext fun t ↦ by simp [h, mul_comm]
    rw [hfun, iteratedDeriv_const_mul_field]; simp [iteratedDeriv_succ]
  have hdiv0 (p : ℝ × ℝ) : dividedPow 2 h p = 0 := by rw [dividedPow_succ]; simp [hd2 p]
  refine ⟨han, hdiv0, fun hev ↦ ?_⟩
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
  obtain ⟨p₁, hp₁, p₂, hp₂, hprod⟩ := hev
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hp₁
  have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]; linarith
  have heq := hprod (hball hmem) (mem_of_mem_nhds hp₂)
  rw [hdiv0, smul_zero] at heq
  have hpos : (0 : ℝ) < δ / 2 * (0 + 1) := by positivity
  linarith

end Witnesses

end Bifurcation
