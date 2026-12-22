/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.RouthHurwitz

import PaperLib.Analysis.ODE.LyapunovComparison
import TauCeti.Analysis.ODE.Gronwall

/-!
# Block-Triangular Spectra, Indirect Lyapunov Stability, and Chetaev Spectral Instability

Finite-dimensional nonlinear local exponential stability and Lyapunov–Chetaev spectral instability
for autonomous ODEs `x'(t) = f(x(t))` without assuming spectral hyperbolicity:
1. Block-triangular characterizations of `Matrix.IsHurwitzStable` and positive-real-part roots
   (`exists_aeval_charpoly_re_pos_fromBlocks_zero₁₂_iff`,
   `exists_aeval_charpoly_re_pos_fromBlocks_zero₂₁_iff`).
2. `ODE.IsLocallyExponentiallyStable`, conjugation invariance, and Lyapunov's indirect stability.
3. Shifted Chetaev spectral instability (`A - σ • 1`) without hyperbolicity whenever `0 < z.re`,
   and unconditional `C¹` equivalence `ODE.IsLocallyExponentiallyStable f x₀ ↔ A.IsHurwitzStable`.
4. Non-hyperbolic `Fin 3 → ℝ` instability (`diag(1, -1, 0)`) and scalar `f(x) = -x ^ 3` witnesses.

## References

* Marat Rafikov, Alexandre Molter, João Inácio Moreira Bezerra, Elvira Rafikova, Maria Cristina
  Varriale, *Chaotic dynamics of the sugarcane borer-two parasitoid agroecosystem with
  seasonality*, arXiv:2211.00108 (2022) (source licensed under CC0 1.0).
-/

public section

open Filter Metric Polynomial Set Topology
open scoped Matrix NNReal

/-! ### 1. Block-Triangular Hurwitz and Positive-Real-Part Eigenvalue Criteria -/

namespace Matrix
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A lower block-triangular real matrix is Hurwitz stable iff both diagonal blocks are. -/
@[simp]
theorem isHurwitzStable_lowerBlockTriangular_iff (A : Matrix m m ℝ) (C : Matrix n m ℝ)
    (B : Matrix n n ℝ) :
    (Matrix.fromBlocks A 0 C B).IsHurwitzStable ↔ A.IsHurwitzStable ∧ B.IsHurwitzStable := by
  simp only [isHurwitzStable_iff, charpoly_fromBlocks_zero₁₂, map_mul, mul_eq_zero, or_imp,
    forall_and]

/-- An upper block-triangular real matrix is Hurwitz stable iff both diagonal blocks are. -/
@[simp]
theorem isHurwitzStable_upperBlockTriangular_iff (A : Matrix m m ℝ) (C : Matrix m n ℝ)
    (B : Matrix n n ℝ) :
    (Matrix.fromBlocks A C 0 B).IsHurwitzStable ↔ A.IsHurwitzStable ∧ B.IsHurwitzStable := by
  simp only [isHurwitzStable_iff, charpoly_fromBlocks_zero₂₁, map_mul, mul_eq_zero, or_imp,
    forall_and]

/-- Lower block-triangular decomposition for characteristic roots with positive real part. -/
theorem exists_aeval_charpoly_re_pos_fromBlocks_zero₁₂_iff (A : Matrix m m ℝ) (C : Matrix n m ℝ)
    (B : Matrix n n ℝ) : (∃ z : ℂ, aeval z (Matrix.fromBlocks A 0 C B).charpoly = 0 ∧ 0 < z.re) ↔
      (∃ z : ℂ, aeval z A.charpoly = 0 ∧ 0 < z.re) ∨
        (∃ z : ℂ, aeval z B.charpoly = 0 ∧ 0 < z.re) := by
  simp only [charpoly_fromBlocks_zero₁₂, map_mul, mul_eq_zero, or_and_right, exists_or]

/-- Upper block-triangular decomposition for characteristic roots with positive real part. -/
theorem exists_aeval_charpoly_re_pos_fromBlocks_zero₂₁_iff (A : Matrix m m ℝ) (C : Matrix m n ℝ)
    (B : Matrix n n ℝ) : (∃ z : ℂ, aeval z (Matrix.fromBlocks A C 0 B).charpoly = 0 ∧ 0 < z.re) ↔
      (∃ z : ℂ, aeval z A.charpoly = 0 ∧ 0 < z.re) ∨
        (∃ z : ℂ, aeval z B.charpoly = 0 ∧ 0 < z.re) := by
  simp only [charpoly_fromBlocks_zero₂₁, map_mul, mul_eq_zero, or_and_right, exists_or]
end Matrix

/-! ### 2. Finite-Dimensional Indirect Lyapunov Stability -/

namespace ODE
section LocallyExponentiallyStableDefs
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An equilibrium `x₀ : E` (`f x₀ = 0`) of `f : E → E` is **locally exponentially stable** if
there exist `δ > 0`, `K ≥ 1`, and `α > 0` such that every local forward ODE solution on `[0, T]`
(`T ≥ 0`) with `‖x 0 - x₀‖ < δ` satisfies `‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖`. -/
def IsLocallyExponentiallyStable (f : E → E) (x₀ : E) : Prop :=
  f x₀ = 0 ∧ ∃ δ > 0, ∃ K ≥ (1 : ℝ), ∃ α > 0, ∀ T ≥ 0, ∀ x : ℝ → E,
    IsLocalForwardODESol f Set.univ (x 0) T x → ‖x 0 - x₀‖ < δ →
    ∀ t ∈ Set.Icc 0 T, ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖

/-- Definitional unfolding of `ODE.IsLocallyExponentiallyStable`. -/
theorem isLocallyExponentiallyStable_def (f : E → E) (x₀ : E) :
    IsLocallyExponentiallyStable f x₀ = (f x₀ = 0 ∧ ∃ δ > 0, ∃ K ≥ (1 : ℝ), ∃ α > 0,
      ∀ T ≥ 0, ∀ x : ℝ → E, IsLocalForwardODESol f Set.univ (x 0) T x → ‖x 0 - x₀‖ < δ →
      ∀ t ∈ Set.Icc 0 T, ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖) := by rfl

/-- Characterization of `ODE.IsLocallyExponentiallyStable`. -/
@[simp, grind =]
theorem isLocallyExponentiallyStable_iff {f : E → E} {x₀ : E} :
    IsLocallyExponentiallyStable f x₀ ↔ f x₀ = 0 ∧ ∃ δ > 0, ∃ K ≥ (1 : ℝ), ∃ α > 0,
      ∀ T ≥ 0, ∀ x : ℝ → E, IsLocalForwardODESol f Set.univ (x 0) T x → ‖x 0 - x₀‖ < δ →
      ∀ t ∈ Set.Icc 0 T, ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖ := by rfl

/-- Local exponential stability implies Lyapunov stability. -/
theorem IsLocallyExponentiallyStable.isLyapunovStable {f : E → E} {x₀ : E}
    (h : IsLocallyExponentiallyStable f x₀) : IsLyapunovStable f x₀ := by
  obtain ⟨hf0, δ, hδ, K, hK, α, hα, hexp⟩ := isLocallyExponentiallyStable_iff.mp h
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  refine isLyapunovStable_iff.mpr ⟨hf0, fun ε hε ↦ ⟨min δ (ε / K),
    lt_min hδ (div_pos hε hK_pos), fun T hT x hx h0 t ht ↦ ?_⟩⟩
  have hexp_le : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  calc ‖x t - x₀‖ ≤ K * 1 * ‖x 0 - x₀‖ := (hexp T hT x hx (h0.trans_le (min_le_left _ _)) t ht)
        |>.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hK_pos.le)
          (norm_nonneg _))
    _ < ε := by rw [mul_one]; exact (mul_lt_mul_of_pos_left (h0.trans_le (min_le_right _ _))
        hK_pos).trans_eq (mul_div_cancel₀ ε hK_pos.ne')

/-- Local exponential stability implies local asymptotic stability. -/
theorem IsLocallyExponentiallyStable.isLocallyAsymptoticallyStable {f : E → E} {x₀ : E}
    (h : IsLocallyExponentiallyStable f x₀) : IsLocallyAsymptoticallyStable f x₀ := by
  obtain ⟨_, δ, hδ, K, _, α, hα, hexp⟩ := isLocallyExponentiallyStable_iff.mp h
  refine isLocallyAsymptoticallyStable_iff.mpr
    ⟨h.isLyapunovStable, δ, hδ, fun x hx h0 ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have he : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [mul_zero, zero_mul] using (he.const_mul K).mul_const ‖x 0 - x₀‖)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact hexp t ht x (hx.restrict_Icc ht) h0 t ⟨ht, le_rfl⟩

private lemma norm_cle_apply_le (e : E ≃L[ℝ] F) (v : E) :
    ‖e v‖ ≤ (‖(e : E →L[ℝ] F)‖ + 1) * ‖v‖ :=
  ((e : E →L[ℝ] F).le_opNorm v).trans (by nlinarith [norm_nonneg v])

private lemma isLocallyExponentiallyStable_conj_of (e : E ≃L[ℝ] F) {f : E → E} {x₀ : E}
    (hf : IsLocallyExponentiallyStable f x₀) :
    IsLocallyExponentiallyStable (fun y ↦ e (f (e.symm y))) (e x₀) := by
  obtain ⟨hf0, δ, hδ, K, _, α, hα, hexp⟩ := isLocallyExponentiallyStable_iff.mp hf
  let C₁ : ℝ := ‖(e : E →L[ℝ] F)‖ + 1; let C₂ : ℝ := ‖(e.symm : F →L[ℝ] E)‖ + 1
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  refine isLocallyExponentiallyStable_iff.mpr
    ⟨by rw [e.symm_apply_apply, hf0, map_zero], δ / C₂, div_pos hδ hC₂,
      max 1 (C₁ * K * C₂), le_max_left _ _, α, hα, fun T hT y hy h0 t ht ↦ ?_⟩
  have hx : IsLocalForwardODESol f Set.univ (e.symm (y 0)) T (fun s ↦ e.symm (y s)) :=
    ⟨hT, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ by
      simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply] using
        e.symm.hasFDerivAt.comp_hasDerivWithinAt s (hy.hasDerivWithinAt hs)⟩
  have hsub0 : ‖e.symm (y 0) - x₀‖ ≤ C₂ * ‖y 0 - e x₀‖ := by
    simpa only [map_sub, ContinuousLinearEquiv.symm_apply_apply] using
      norm_cle_apply_le e.symm (y 0 - e x₀)
  have hxt := hexp T hT (fun s ↦ e.symm (y s)) hx
    (hsub0.trans_lt ((mul_lt_mul_of_pos_left h0 hC₂).trans_eq (mul_div_cancel₀ δ hC₂.ne'))) t ht
  have hyt : ‖y t - e x₀‖ ≤ C₁ * ‖e.symm (y t) - x₀‖ := by
    simpa only [map_sub, ContinuousLinearEquiv.apply_symm_apply] using
      norm_cle_apply_le e (e.symm (y t) - x₀)
  calc ‖y t - e x₀‖ ≤ C₁ * (K * Real.exp (-α * t) * (C₂ * ‖y 0 - e x₀‖)) :=
        (hyt.trans (mul_le_mul_of_nonneg_left hxt hC₁.le)).trans (by gcongr)
    _ ≤ max 1 (C₁ * K * C₂) * Real.exp (-α * t) * ‖y 0 - e x₀‖ := by
        rw [show C₁ * (K * Real.exp (-α * t) * (C₂ * ‖y 0 - e x₀‖)) =
          (C₁ * K * C₂) * Real.exp (-α * t) * ‖y 0 - e x₀‖ by ring]
        gcongr; exact le_max_right _ _

/-- Local exponential stability is invariant under conjugation by `e : E ≃L[ℝ] F`. -/
theorem isLocallyExponentiallyStable_conj_iff (e : E ≃L[ℝ] F) (f : E → E) (x₀ : E) :
    IsLocallyExponentiallyStable (fun y ↦ e (f (e.symm y))) (e x₀) ↔
      IsLocallyExponentiallyStable f x₀ :=
  ⟨fun h ↦ by
    simpa only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.apply_symm_apply] using isLocallyExponentiallyStable_conj_of e.symm h,
   isLocallyExponentiallyStable_conj_of e⟩
end LocallyExponentiallyStableDefs

private lemma lt_barrier_Icc_of_hasDerivWithinAt_nonpos {V V' : ℝ → ℝ} {T B : ℝ}
    (hV : ContinuousOn V (Icc 0 T)) (hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s)
    (hV0 : V 0 < B) (hdec : ∀ s ∈ Ico 0 T, V s ≤ B → V' s ≤ 0) :
    ∀ t ∈ Icc 0 T, V t < B := fun t ht ↦ by
  by_contra hnot; push Not at hnot
  have hV_sub : ContinuousOn V (Icc 0 t) := hV.mono (Icc_subset_Icc_right ht.2)
  have hmem : sInf {s ∈ Icc 0 t | B ≤ V s} ∈ {s ∈ Icc 0 t | B ≤ V s} :=
    (hV_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hV_sub.mono (Icc_subset_Icc_right hmem.1.2))
    (fun s hs ↦ hVd s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩)
    (fun s hs ↦ by
      have hlt : V s < B := not_le.mp fun hge ↦ not_le_of_gt hs.2
        (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hge⟩)
      simpa using hdec s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩ hlt.le) ⟨hmem.1.1, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle; linarith [hmem.2]

private lemma isLocallyExponentiallyStable_innerProductSpace
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {g : H → H} {y₀ : H} {B : H →L[ℝ] H}
    (hg0 : g y₀ = 0) (hg' : HasFDerivAt g B y₀) (hB : B.IsHurwitzStable) :
    IsLocallyExponentiallyStable g y₀ := by
  let c₁ : ℝ := 1 / (2 * (‖B‖ + 1)); have hc₁ : 0 < c₁ := by positivity
  obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  have hup (u : H) : B.lyapunovQuadratic u ≤ c₂ * ‖u‖ ^ 2 :=
    (le_abs_self _).trans ((hub u u).trans_eq (by ring))
  obtain ⟨ρ, hρ, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hg'.isLittleO (by positivity : (0 : ℝ) < 1 / (4 * c₂)))
  let Bbar : ℝ := c₁ * (ρ / 2) ^ 2; have hBbar : 0 < Bbar := by positivity
  let μ : ℝ := 1 / (2 * c₂); let α : ℝ := μ / 2; let K : ℝ := max 1 (Real.sqrt (c₂ / c₁))
  refine isLocallyExponentiallyStable_iff.mpr
    ⟨hg0, Real.sqrt (Bbar / c₂), Real.sqrt_pos.mpr (div_pos hBbar hc₂), K, le_max_left _ _,
      α, by positivity, fun T _ y hy hy0 t ht ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ B.lyapunovQuadratic (y s - y₀)
  let V' : ℝ → ℝ := fun s ↦ 2 * B.lyapunovBilinForm (y s - y₀) (g (y s))
  have hV_cont : ContinuousOn V (Icc 0 T) :=
    hB.continuous_lyapunovQuadratic.comp_continuousOn (hy.continuousOn.sub continuousOn_const)
  have hV_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
    hB.hasDerivWithinAt_lyapunovQuadratic_comp ((hy.hasDerivWithinAt_Ici hs).sub_const y₀)
  have hV0_lt : V 0 < Bbar := by
    have hsq := sq_lt_sq' (by linarith [norm_nonneg (y 0 - y₀)]) hy0
    rw [Real.sq_sqrt (div_pos hBbar hc₂).le] at hsq
    exact (hup _).trans_lt ((mul_lt_mul_of_pos_left hsq hc₂).trans_eq (mul_div_cancel₀ _ hc₂.ne'))
  have hV_dec : ∀ s ∈ Ico 0 T, V s ≤ Bbar → V' s ≤ -μ * V s := fun s _ hVs ↦ by
    set u : H := y s - y₀; set w : H := g (y s) - B u
    have hu_le : ‖u‖ ≤ ρ / 2 := le_of_sq_le_sq
      (le_of_mul_le_mul_left ((hB.le_lyapunovQuadratic u).trans hVs) hc₁) (by positivity)
    have hrem_s : ‖w‖ ≤ (1 / (4 * c₂)) * ‖u‖ := by
      simpa only [hg0, sub_zero, u, w] using
        hrem (by rw [dist_eq_norm]; exact hu_le.trans_lt (half_lt_self hρ))
    have hV's : V' s = -(‖u‖ ^ 2) + 2 * B.lyapunovBilinForm u w := by
      dsimp only [V']; rw [show g (y s) = B u + w by simp [w], hB.lyapunovBilinForm_add_right,
        mul_add, hB.two_mul_lyapunovBilinForm_apply]
    have hpert : B.lyapunovBilinForm u w ≤ (1 / 4 : ℝ) * ‖u‖ ^ 2 :=
      (((le_abs_self _).trans (hub u w)).trans
        (mul_le_mul_of_nonneg_left hrem_s (by positivity))).trans_eq (by field_simp [hc₂.ne'])
    have hdiv : V s / c₂ ≤ ‖u‖ ^ 2 := (div_le_iff₀ hc₂).mpr (by rw [mul_comm]; exact hup u)
    linarith [mul_le_mul_of_nonpos_left hdiv (by norm_num : (-(1 / 2 : ℝ)) ≤ 0),
      show -(1 / 2 : ℝ) * (V s / c₂) = -μ * V s by dsimp [μ]; ring]
  have hVt_lt := lt_barrier_Icc_of_hasDerivWithinAt_nonpos hV_cont hV_deriv hV0_lt fun s hs hVs ↦
    (hV_dec s hs hVs).trans (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by dsimp [μ]; positivity)) (B.lyapunovQuadratic_nonneg _))
  have hVt_exp := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_deriv
    (fun s hs ↦ hV_dec s hs (hVt_lt s (Ico_subset_Icc_self hs)).le) ht
  rw [sub_zero, ← neg_mul] at hVt_exp; refine le_of_sq_le_sq ?_ (by positivity)
  have h2 : ‖y t - y₀‖ ^ 2 ≤ (c₂ / c₁) * ‖y 0 - y₀‖ ^ 2 * Real.exp (-μ * t) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₁]
    linarith [(hB.le_lyapunovQuadratic _).trans
      (hVt_exp.trans (mul_le_mul_of_nonneg_right (hup _) (Real.exp_pos _).le))]
  have hKsq : c₂ / c₁ ≤ K ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right (1 : ℝ) (Real.sqrt (c₂ / c₁))) 2
    rwa [Real.sq_sqrt (div_pos hc₂ hc₁).le] at this
  calc ‖y t - y₀‖ ^ 2 ≤ K ^ 2 * ‖y 0 - y₀‖ ^ 2 * Real.exp (-μ * t) := h2.trans (by gcongr)
    _ = (K * Real.exp (-α * t) * ‖y 0 - y₀‖) ^ 2 := by
        rw [mul_pow, mul_pow, ← Real.exp_natCast_mul,
          show (2 : ℕ) * (-α * t) = -μ * t by dsimp [α]; ring]; ring

section FiniteDimAndMatrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lyapunov's indirect exponential stability theorem on finite-dimensional normed spaces**. -/
theorem isLocallyExponentiallyStable_of_hasFDerivAt_isHurwitzStable {f : E → E} {x₀ : E}
    {A : E →L[ℝ] E} (hf0 : f x₀ = 0) (hf' : HasFDerivAt f A x₀) (hA : A.IsHurwitzStable) :
    IsLocallyExponentiallyStable f x₀ := by
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] H := ((Module.finBasis ℝ E).equivFun.trans
    (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm).toContinuousLinearEquiv
  let B : H →L[ℝ] H := (e : E →L[ℝ] H).comp (A.comp (e.symm : H →L[ℝ] E))
  have hg' : HasFDerivAt (fun y ↦ e (f (e.symm y))) B (e x₀) := (e : E →L[ℝ] H).hasFDerivAt.comp _
    ((show HasFDerivAt f A (e.symm (e x₀)) by simpa using hf').comp _
      (e.symm : H →L[ℝ] E).hasFDerivAt)
  exact (isLocallyExponentiallyStable_conj_iff e f x₀).mp
    (isLocallyExponentiallyStable_innerProductSpace (by simp [hf0]) hg'
      ((ContinuousLinearMap.isHurwitzStable_conj_iff e A).mpr hA))

/-- **Lyapunov's indirect stability theorem (Lyapunov stability form)**. -/
theorem isLyapunovStable_of_hasFDerivAt_hurwitzStable {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f A x₀) (hA : A.IsHurwitzStable) :
    IsLyapunovStable f x₀ :=
  (isLocallyExponentiallyStable_of_hasFDerivAt_isHurwitzStable hf0 hf' hA).isLyapunovStable

/-- **Lyapunov's indirect stability theorem (local asymptotic stability form)**. -/
theorem isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitzStable {f : E → E} {x₀ : E}
    {A : E →L[ℝ] E} (hf0 : f x₀ = 0) (hf' : HasFDerivAt f A x₀) (hA : A.IsHurwitzStable) :
    IsLocallyAsymptoticallyStable f x₀ :=
  (isLocallyExponentiallyStable_of_hasFDerivAt_isHurwitzStable hf0 hf' hA)
    |>.isLocallyAsymptoticallyStable

/-- **Matrix-Jacobian local exponential stability on `ι → ℝ`**. -/
theorem isLocallyExponentiallyStable_of_hasFDerivAt_matrix_isHurwitzStable
    {f : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {J : Matrix ι ι ℝ} (hf0 : f x₀ = 0)
    (hf' : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (hJ : J.IsHurwitzStable) : IsLocallyExponentiallyStable f x₀ :=
  isLocallyExponentiallyStable_of_hasFDerivAt_isHurwitzStable hf0 hf'
    ((Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff J).mpr hJ)

/-- **Matrix-Jacobian local asymptotic stability on `ι → ℝ`**. -/
theorem isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_hurwitzStable
    {f : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {J : Matrix ι ι ℝ} (hf0 : f x₀ = 0)
    (hf' : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (hJ : J.IsHurwitzStable) : IsLocallyAsymptoticallyStable f x₀ :=
  (isLocallyExponentiallyStable_of_hasFDerivAt_matrix_isHurwitzStable hf0 hf' hJ)
    |>.isLocallyAsymptoticallyStable

/-! ### 3. Chetaev Spectral Instability and Unconditional Hurwitz Converse -/

private lemma exists_mem_Ioo_forall_aeval_charpoly_re_ne (A : E →L[ℝ] E) {c b : ℝ} (hcb : c < b) :
    ∃ σ ∈ Set.Ioo c b, ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ σ := by
  classical
  have hmonic : (A : E →ₗ[ℝ] E).charpoly.Monic :=
    LinearMap.charpoly_toMatrix (A : E →ₗ[ℝ] E) (Module.finBasis ℝ E) ▸ Matrix.charpoly_monic _
  let p : ℂ[X] := (A : E →ₗ[ℝ] E).charpoly.map (algebraMap ℝ ℂ)
  have hp_ne : p ≠ 0 := (hmonic.map (algebraMap ℝ ℂ)).ne_zero
  let S : Finset ℝ := (p.roots.map Complex.re).toFinset
  let g : ℕ → ℝ := fun k ↦ c + ((k + 1 : ℝ) / (S.card + 2 : ℝ)) * (b - c)
  have hden_pos : (0 : ℝ) < (S.card + 2 : ℝ) := by positivity
  have hg_inj : Function.Injective g := fun _ _ hk ↦ Nat.cast_injective (add_right_cancel
    ((div_left_inj₀ hden_pos.ne').mp (mul_right_cancel₀ (sub_pos.mpr hcb).ne'
      (add_left_cancel hk))))
  have hnot_sub : ¬ (Finset.range (S.card + 1)).image g ⊆ S := fun hsub ↦ by
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_range] at hcard; omega
  obtain ⟨_, hσ_img, hσ_not_S⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨k, hk_mem, rfl⟩ := Finset.mem_image.mp hσ_img
  have hfrac_pos : 0 < (k + 1 : ℝ) / (S.card + 2 : ℝ) := div_pos (by positivity) hden_pos
  have hfrac_lt : (k + 1 : ℝ) / (S.card + 2 : ℝ) < 1 := (div_lt_one hden_pos).mpr
    (by exact_mod_cast Nat.add_lt_add_right (Finset.mem_range.mp hk_mem) 1)
  refine ⟨g k, ⟨by dsimp [g]; nlinarith, by dsimp [g]; nlinarith⟩, fun z hz hre ↦ hσ_not_S
    (Multiset.mem_toFinset.mpr (hre ▸ Multiset.mem_map_of_mem Complex.re
      ((Polynomial.mem_roots hp_ne).mpr (by rwa [Polynomial.IsRoot.def,
        Polynomial.eval_map_algebraMap]))))⟩

private lemma shifted_charpoly_properties {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {σ : ℝ}
    (havoid : ∀ z : ℂ, aeval z A.charpoly = 0 → z.re ≠ σ)
    {z₀ : ℂ} (hz₀ : aeval z₀ A.charpoly = 0) (hσ_lt : σ < z₀.re) :
    (A - σ • 1).IsSpectrallyHyperbolic ∧ ¬ (A - σ • 1).IsHurwitzStable := by
  have hchar : (A - σ • 1).charpoly = A.charpoly.comp (X + C σ) := by
    rw [show σ • (1 : Matrix (Fin m) (Fin m) ℝ) = Matrix.scalar (Fin m) σ by
      ext i j; by_cases h : i = j <;> simp [h]]
    exact Matrix.charpoly_sub_scalar A σ
  have haeval (w : ℂ) : aeval w (A - σ • 1).charpoly = aeval (w + (σ : ℂ)) A.charpoly := by
    rw [hchar, Polynomial.aeval_comp, map_add, aeval_X, aeval_C]; rfl
  refine ⟨Matrix.isSpectrallyHyperbolic_iff.mpr fun w hw hre0 ↦
    havoid (w + (σ : ℂ)) (haeval w ▸ hw) (by simp [hre0]), fun hhurw ↦ ?_⟩
  have hlt := Matrix.isHurwitzStable_iff.mp hhurw (z₀ - (σ : ℂ))
    (by rw [haeval, sub_add_cancel]; exact hz₀)
  simp only [Complex.sub_re, Complex.ofReal_re] at hlt; linarith

private lemma exists_shifted_chetaev_cle (A : E →L[ℝ] E)
    {σ : ℝ} (havoid : ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ σ)
    {z₀ : ℂ} (hz₀ : aeval z₀ (A : E →ₗ[ℝ] E).charpoly = 0) (hσ_lt : σ < z₀.re) :
    let m := Module.finrank ℝ E
    ∃ (k : ℕ) (_ : k < m)
      (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m - k)))
      (L₁ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
      (L₂ : EuclideanSpace ℝ (Fin (m - k)) →L[ℝ] EuclideanSpace ℝ (Fin (m - k))),
      L₁.IsHurwitzStable ∧ L₂.IsHurwitzStable ∧
      ∀ p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m - k)),
        e (A (e.symm p)) = (L₁ p.1 + σ • p.1, -L₂ p.2 + σ • p.2) := by
  intro m
  let bE := Module.finBasis ℝ E
  let A₀ : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix bE bE (A : E →ₗ[ℝ] E)
  have hA₀_char : A₀.charpoly = (A : E →ₗ[ℝ] E).charpoly := LinearMap.charpoly_toMatrix _ bE
  obtain ⟨hM_hyp, hM_not_hurw⟩ := shifted_charpoly_properties A₀
    (by rwa [hA₀_char]) (by rwa [hA₀_char]) hσ_lt
  obtain ⟨k, e_idx, B, B₁, B₂, _, hB_det, hblock, hB₁, hB₂⟩ :=
    hM_hyp.exists_blockDiagonal_similarity
  have hk_lt : k < m := by
    by_contra hge
    have : IsEmpty (Fin (m - k)) := by rw [show m - k = 0 by omega]; infer_instance
    have hB₂_hurw : B₂.IsHurwitzStable := Matrix.isHurwitzStable_iff.mpr fun z hz ↦ by
      rw [Matrix.charpoly_isEmpty, map_one] at hz; exact False.elim (one_ne_zero hz)
    have hre := (Matrix.isHurwitzStable_reindex_iff e_idx.symm _).mpr
      ((Matrix.isHurwitzStable_lowerBlockTriangular_iff B₁ 0 B₂).mpr ⟨hB₁, hB₂_hurw⟩)
    rw [← hblock, Matrix.isHurwitzStable_conj_iff hB_det] at hre; exact hM_not_hurw hre
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB_det
  have hconj_A₀ : B⁻¹ * A₀ * B =
      (Matrix.fromBlocks B₁ 0 0 B₂).reindex e_idx.symm e_idx.symm + σ • 1 := by
    rw [show A₀ = (A₀ - σ • 1) + σ • 1 by rw [sub_add_cancel], Matrix.mul_add, Matrix.add_mul,
      hblock, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.nonsing_inv_mul B hB_unit]
  let eB_lin : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := B⁻¹.mulVecLin, map_add' := map_add _, map_smul' := map_smul _
      invFun := B.mulVecLin
      left_inv := fun v ↦ by
        change B *ᵥ (B⁻¹ *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB_unit, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        change B⁻¹ *ᵥ (B *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB_unit, Matrix.one_mulVec] }
  let splitFun : (Fin m → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) × (Fin (m - k) → ℝ) :=
    { toFun := fun w ↦ (fun i ↦ w (e_idx.symm (Sum.inl i)), fun j ↦ w (e_idx.symm (Sum.inr j)))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun q r ↦ Sum.elim q.1 q.2 (e_idx r)
      left_inv := fun w ↦ funext fun r ↦ ((fun | .inl _ => rfl | .inr _ => rfl : ∀ s,
        Sum.elim (fun i ↦ w (e_idx.symm (.inl i))) (fun j ↦ w (e_idx.symm (.inr j))) s =
          w (e_idx.symm s)) (e_idx r)).trans (congrArg w (e_idx.symm_apply_apply r))
      right_inv := fun q ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp) }
  let lpEquiv := (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.prodCongr
    (WithLp.linearEquiv 2 ℝ (Fin (m - k) → ℝ)).symm
  let e := (bE.equivFun.trans (eB_lin.trans (splitFun.trans lpEquiv))).toContinuousLinearEquiv
  let L₁ := Matrix.toEuclideanCLM (𝕜 := ℝ) B₁; let L₂ := Matrix.toEuclideanCLM (𝕜 := ℝ) (-B₂)
  refine ⟨k, hk_lt, e, L₁, L₂, (Matrix.isHurwitzStable_toEuclideanCLM_iff B₁).mpr hB₁,
    (Matrix.isHurwitzStable_toEuclideanCLM_iff (-B₂)).mpr hB₂, fun p ↦ ?_⟩
  let u : Fin k → ℝ := p.1.ofLp; let v : Fin (m - k) → ℝ := p.2.ofLp
  let w : Fin m → ℝ := fun r ↦ Sum.elim u v (e_idx r)
  have hrepr : bE.equivFun (A (e.symm p)) = A₀ *ᵥ (B *ᵥ w) := by
    have h1 : bE.equivFun (e.symm p) = B *ᵥ w := bE.equivFun.apply_symm_apply _
    have h2 := LinearMap.toMatrix_mulVec_repr bE bE (A : E →ₗ[ℝ] E) (e.symm p)
    change A₀ *ᵥ bE.equivFun (e.symm p) = bE.equivFun (A (e.symm p)) at h2; rw [← h2, h1]
  have hmul : B⁻¹ *ᵥ bE.equivFun (A (e.symm p)) =
      ((Matrix.fromBlocks B₁ 0 0 B₂).reindex e_idx.symm e_idx.symm) *ᵥ w + σ • w := by
    rw [hrepr, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hconj_A₀,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hreindex_mv (s : Fin k ⊕ Fin (m - k)) :
      (((Matrix.fromBlocks B₁ 0 0 B₂).reindex e_idx.symm e_idx.symm) *ᵥ w) (e_idx.symm s) =
        Sum.elim (B₁ *ᵥ u) (B₂ *ᵥ v) s := by
    have hsum := e_idx.sum_comp (fun t : Fin k ⊕ Fin (m - k) ↦
      (Matrix.fromBlocks B₁ 0 0 B₂) s t * Sum.elim u v t)
    calc (((Matrix.fromBlocks B₁ 0 0 B₂).reindex e_idx.symm e_idx.symm) *ᵥ w) (e_idx.symm s)
        = ∑ r : Fin m, (Matrix.fromBlocks B₁ 0 0 B₂) s (e_idx r) * Sum.elim u v (e_idx r) := by
          simp [Matrix.mulVec, dotProduct, w]
      _ = Sum.elim (B₁ *ᵥ u) (B₂ *ᵥ v) s := by
          rw [hsum, show ∑ t, _ = ((Matrix.fromBlocks B₁ 0 0 B₂) *ᵥ Sum.elim u v) s from rfl,
            Matrix.fromBlocks_mulVec]; simp
  refine Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun j ↦ ?_)
  · change (B⁻¹ *ᵥ bE.equivFun (A (e.symm p))) (e_idx.symm (Sum.inl i)) =
      (L₁ p.1 + σ • p.1).ofLp i
    rw [hmul, Pi.add_apply, Pi.smul_apply, hreindex_mv]
    simp [L₁, Matrix.mulVec, dotProduct, u, w]
  · change (B⁻¹ *ᵥ bE.equivFun (A (e.symm p))) (e_idx.symm (Sum.inr j)) =
      (-L₂ p.2 + σ • p.2).ofLp j
    rw [hmul, Pi.add_apply, Pi.smul_apply, hreindex_mv]
    simp [L₂, Matrix.mulVec, dotProduct, v, w]

private lemma prod_norm_sq_le_add_norm_sq {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] (p : E₁ × E₂) :
    ‖p‖ ^ 2 ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  rw [Prod.norm_def]; rcases max_cases ‖p.1‖ ‖p.2‖ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;>
    nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]

private lemma two_mul_lyapunovBilinForm_shifted {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {L : H →L[ℝ] H} (hL : L.IsHurwitzStable) (a σ : ℝ) (v r : H) :
    2 * L.lyapunovBilinForm v (a • L v + σ • v + r) =
      -a * ‖v‖ ^ 2 + 2 * σ * L.lyapunovQuadratic v + 2 * L.lyapunovBilinForm v r := by
  rw [hL.lyapunovBilinForm_add_right, hL.lyapunovBilinForm_add_right,
    ContinuousLinearMap.lyapunovBilinForm_smul_right,
    ContinuousLinearMap.lyapunovBilinForm_smul_right, ← ContinuousLinearMap.lyapunovQuadratic_def]
  linarith [congrArg (a * ·) (hL.two_mul_lyapunovBilinForm_apply v)]

private lemma not_chetaev_general_bound {f : E → E} {x₀ : E} {A : E →L[ℝ] E} {σ β : ℝ}
    (hgap : 0 < σ + β) (hf0 : f x₀ = 0) (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K f U)
    (hf' : HasFDerivAt f A x₀) (hstab : IsLyapunovStable f x₀)
    (havoid : ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ σ)
    {z₀ : ℂ} (hz₀ : aeval z₀ (A : E →ₗ[ℝ] E).charpoly = 0) (hσ_lt : σ < z₀.re)
    (hbound : ∃ δ > 0, ∃ M > 0, ∀ T ≥ 0, ∀ x : ℝ → E,
      IsLocalForwardODESol f Set.univ (x 0) T x → ‖x 0 - x₀‖ < δ →
      ∀ t ∈ Icc 0 T, ‖x t - x₀‖ ≤ M * Real.exp (-β * t)) : False := by
  obtain ⟨k, hk_lt, e, L₁, L₂, hL₁, hL₂, hconj⟩ := exists_shifted_chetaev_cle A havoid hz₀ hσ_lt
  let d := Module.finrank ℝ E - k; have hd : 0 < d := Nat.sub_pos_of_lt hk_lt
  let H₁ := EuclideanSpace ℝ (Fin k); let H₂ := EuclideanSpace ℝ (Fin d); let P := H₁ × H₂
  let C₁ : ℝ := ‖(e : E →L[ℝ] P)‖ + 1; let C₂ : ℝ := ‖(e.symm : P →L[ℝ] E)‖ + 1
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  obtain ⟨δ_b, hδ_b, M, _, hdecay⟩ := hbound
  let d₁ : ℝ := 1 / (2 * (‖L₂‖ + 1)); have hd₁ : 0 < d₁ := by positivity
  obtain ⟨b₁, hb₁, hub₁⟩ := hL₁.exists_abs_lyapunovBilinForm_le
  obtain ⟨b₂, hb₂, hub₂⟩ := hL₂.exists_abs_lyapunovBilinForm_le
  let CB : ℝ := b₁ + b₂; have hCB : 0 < CB := by positivity
  let c_rem : ℝ := 1 / (4 * CB * C₁ * C₂)
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hf'.isLittleO) (by positivity : 0 < c_rem))
  obtain ⟨U, hU, Klip, hKlip⟩ := hlip; obtain ⟨R, hR, hR_sub⟩ := Metric.mem_nhds_iff.mp hU
  let ε : ℝ := min (ρ / 2) (R / 2); have hε : 0 < ε := lt_min (half_pos hρ) (half_pos hR)
  have hε_ρ : ε < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  obtain ⟨δ_st, hδ_st, hδ_stab⟩ := (isLyapunovStable_iff.mp hstab).2 ε hε
  let s : ℝ := min (min (δ_st / (2 * C₂)) (ε / (2 * C₂))) (δ_b / (2 * C₂))
  have hs : 0 < s := lt_min (lt_min (div_pos hδ_st (by positivity)) (div_pos hε (by positivity)))
    (div_pos hδ_b (by positivity))
  let e₀ : H₂ := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 ⟨0, hd⟩
  let p₀ : P := (0, s • e₀); let x_init : E := x₀ + e.symm p₀
  have hp₀_norm : ‖p₀‖ = s := by
    rw [Prod.norm_def, norm_zero, norm_smul, he₀, mul_one, Real.norm_eq_abs,
      abs_of_pos hs, max_eq_right hs.le]
  have hx_init_lt {r : ℝ} (hr : 0 < r) (hsr : s ≤ r / (2 * C₂)) : ‖x_init - x₀‖ < r := by
    have hle : ‖x_init - x₀‖ ≤ C₂ * s := by
      simpa [x_init, hp₀_norm] using norm_cle_apply_le e.symm p₀
    exact (hle.trans (mul_le_mul_of_nonneg_left hsr hC₂.le)).trans_lt
      ((by field_simp [hC₂.ne'] : C₂ * (r / (2 * C₂)) = r / 2).trans_lt (half_lt_self hr))
  obtain ⟨x, hx_sol, hx_ball⟩ := exists_globalForwardODESol_of_compact_trap isOpen_ball
    (fun q hq ↦ ⟨Klip, ball x₀ R, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hq),
      hKlip.mono hR_sub⟩) (isCompact_closedBall x₀ ε)
    (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hR)))
    (mem_closedBall_iff_norm.mpr (hx_init_lt hε ((min_le_left _ _).trans (min_le_right _ _))).le)
    (fun T hT y hy t ht ↦ mem_closedBall_iff_norm.mpr
      (hδ_stab T hT y (by rw [hy.apply_zero]; exact hy.mono_domain (subset_univ _))
        (hy.apply_zero ▸ hx_init_lt hδ_st ((min_le_left _ _).trans (min_le_left _ _))) t ht).le)
  let z : ℝ → P := fun t ↦ e (x t - x₀); let z' : ℝ → P := fun t ↦ e (f (x t))
  have hz_cont : ContinuousOn z (Ici 0) :=
    e.continuous.comp_continuousOn (hx_sol.continuousOn.sub continuousOn_const)
  have hz_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (z' t) (Ici t) t := fun t ht ↦
    (e : E →L[ℝ] P).hasFDerivAt.comp_hasDerivWithinAt t
      ((hx_sol.hasDerivWithinAt_Ici ht).sub_const x₀)
  let W : ℝ → ℝ := fun t ↦ L₂.lyapunovQuadratic (z t).2 - L₁.lyapunovQuadratic (z t).1
  let W' : ℝ → ℝ := fun t ↦
    2 * L₂.lyapunovBilinForm (z t).2 (z' t).2 - 2 * L₁.lyapunovBilinForm (z t).1 (z' t).1
  have hW_cont : ContinuousOn (fun t ↦ -W t) (Ici 0) :=
    ((hL₂.continuous_lyapunovQuadratic.comp_continuousOn
      (continuous_snd.comp_continuousOn hz_cont)).sub
      (hL₁.continuous_lyapunovQuadratic.comp_continuousOn
        (continuous_fst.comp_continuousOn hz_cont))).neg
  have hW_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun τ ↦ -W τ) (-W' t) (Ici t) t :=
    fun t ht ↦ ((hL₂.hasDerivWithinAt_lyapunovQuadratic_comp
      ((ContinuousLinearMap.snd ℝ H₁ H₂).hasFDerivAt.comp_hasDerivWithinAt t (hz_deriv t ht))).sub
      (hL₁.hasDerivWithinAt_lyapunovQuadratic_comp
        ((ContinuousLinearMap.fst ℝ H₁ H₂).hasFDerivAt.comp_hasDerivWithinAt t
          (hz_deriv t ht)))).neg
  have hW_ineq : ∀ t ∈ Ici (0 : ℝ), -W' t ≤ -(-2 * σ) * (-W t) := fun t ht ↦ by
    let r : P := e (f (x t) - A (x t - x₀))
    have hz'_eq : z' t = (L₁ (z t).1 + σ • (z t).1, -L₂ (z t).2 + σ • (z t).2) + r := by
      have hlin : e (A (x t - x₀)) = (L₁ (z t).1 + σ • (z t).1, -L₂ (z t).2 + σ • (z t).2) := by
        simpa [z] using hconj (z t)
      rw [← hlin, ← map_add, add_sub_cancel]
    have hr_le : ‖r‖ ≤ (1 / (4 * CB)) * ‖z t‖ := by
      have hfx : ‖f (x t) - A (x t - x₀)‖ ≤ c_rem * ‖x t - x₀‖ := by
        simpa only [hf0, sub_zero] using
          hρ_ball ((mem_closedBall.mp (hx_ball t ht)).trans_lt hε_ρ)
      have hxz : ‖x t - x₀‖ ≤ C₂ * ‖z t‖ := by simpa [z] using norm_cle_apply_le e.symm (z t)
      calc ‖r‖ ≤ C₁ * (c_rem * (C₂ * ‖z t‖)) := (norm_cle_apply_le e _).trans
            (mul_le_mul_of_nonneg_left (hfx.trans (mul_le_mul_of_nonneg_left hxz (by positivity)))
              hC₁.le)
        _ = (1 / (4 * CB)) * ‖z t‖ := by dsimp [c_rem]; field_simp [hCB.ne', hC₁.ne', hC₂.ne']
    have hterm2 : 2 * L₂.lyapunovBilinForm (z t).2 (z' t).2 =
        ‖(z t).2‖ ^ 2 + 2 * σ * L₂.lyapunovQuadratic (z t).2 +
          2 * L₂.lyapunovBilinForm (z t).2 r.2 := by
      rw [show (z' t).2 = (-1 : ℝ) • L₂ (z t).2 + σ • (z t).2 + r.2 by
        rw [hz'_eq, Prod.snd_add, neg_one_smul], two_mul_lyapunovBilinForm_shifted hL₂]; ring
    have hterm1 : 2 * L₁.lyapunovBilinForm (z t).1 (z' t).1 =
        -(‖(z t).1‖ ^ 2) + 2 * σ * L₁.lyapunovQuadratic (z t).1 +
          2 * L₁.lyapunovBilinForm (z t).1 r.1 := by
      rw [show (z' t).1 = (1 : ℝ) • L₁ (z t).1 + σ • (z t).1 + r.1 by
        rw [hz'_eq, Prod.fst_add, one_smul], two_mul_lyapunovBilinForm_shifted hL₁]; ring
    have hb_r2 : |L₂.lyapunovBilinForm (z t).2 r.2| ≤ b₂ * (1 / (4 * CB)) * ‖z t‖ ^ 2 :=
      ((hub₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
        (by rw [Prod.norm_def]; exact le_max_right _ _ : ‖(z t).2‖ ≤ ‖z t‖) hb₂.le)
        ((by rw [Prod.norm_def]; exact le_max_right _ _ : ‖r.2‖ ≤ ‖r‖).trans hr_le)
        (norm_nonneg _) (by positivity))).trans_eq (by ring)
    have hb_r1 : |L₁.lyapunovBilinForm (z t).1 r.1| ≤ b₁ * (1 / (4 * CB)) * ‖z t‖ ^ 2 :=
      ((hub₁ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
        (by rw [Prod.norm_def]; exact le_max_left _ _ : ‖(z t).1‖ ≤ ‖z t‖) hb₁.le)
        ((by rw [Prod.norm_def]; exact le_max_left _ _ : ‖r.1‖ ≤ ‖r‖).trans hr_le)
        (norm_nonneg _) (by positivity))).trans_eq (by ring)
    have hsum_rem : 2 * (b₂ * (1 / (4 * CB)) * ‖z t‖ ^ 2) +
        2 * (b₁ * (1 / (4 * CB)) * ‖z t‖ ^ 2) = (1 / 2 : ℝ) * ‖z t‖ ^ 2 := by
      dsimp [CB]; field_simp [hCB.ne']; ring
    dsimp only [W', W]; rw [hterm2, hterm1]
    linarith [prod_norm_sq_le_add_norm_sq (z t), sq_nonneg ‖z t‖, hb_r2, hb_r1, hsum_rem,
      neg_abs_le (L₂.lyapunovBilinForm (z t).2 r.2),
      le_abs_self (L₁.lyapunovBilinForm (z t).1 r.1)]
  have hW0 : d₁ * s ^ 2 ≤ W 0 := by
    dsimp only [W]; rw [show z 0 = p₀ by simp [z, hx_sol.apply_zero, x_init]]
    simp only [p₀, ContinuousLinearMap.lyapunovQuadratic_zero, sub_zero]
    have hv₀ : ‖(s • e₀ : H₂)‖ = s := by
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_pos hs]
    simpa only [hv₀] using hL₂.le_lyapunovQuadratic (s • e₀)
  let Bmax : ℝ := b₂ * (C₁ * M) ^ 2; let T : ℝ := (Bmax / (d₁ * s ^ 2)) / (2 * (σ + β))
  have hT : 0 ≤ T := by positivity
  have hgron := TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hW_cont hW_deriv hW_ineq hT
  rw [sub_zero, show -(-2 * σ * T) = 2 * σ * T by ring] at hgron
  have hW_low : d₁ * s ^ 2 * Real.exp (2 * σ * T) ≤ W T :=
    (mul_le_mul_of_nonneg_right hW0 (Real.exp_pos _).le).trans (by linarith)
  have hzT_le : ‖z T‖ ≤ (C₁ * M) * Real.exp (-β * T) :=
    (norm_cle_apply_le e (x T - x₀)).trans ((mul_le_mul_of_nonneg_left
      (hdecay T hT x ((hx_sol.apply_zero ▸ hx_sol.mono_domain (subset_univ _)).restrict_Icc hT)
        (hx_sol.apply_zero ▸ hx_init_lt hδ_b (min_le_right _ _)) T ⟨hT, le_rfl⟩)
      hC₁.le).trans_eq (by ring))
  have hW_up : W T ≤ Bmax * Real.exp (-(2 * β * T)) := by
    have hq2 : L₂.lyapunovQuadratic (z T).2 ≤ b₂ * ‖z T‖ ^ 2 :=
      ((le_abs_self _).trans ((hub₂ _ _).trans_eq (by ring))).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _)
          (by rw [Prod.norm_def]; exact le_max_right _ _ : ‖(z T).2‖ ≤ ‖z T‖) 2) hb₂.le)
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzT_le 2) hb₂.le
    rw [mul_pow, ← Real.exp_natCast_mul] at h1
    have hsq : b₂ * ‖z T‖ ^ 2 ≤ Bmax * Real.exp (-(2 * β * T)) := by
      simpa only [Bmax, show (2 : ℕ) * (-β * T) = -(2 * β * T) by ring, mul_assoc] using h1
    dsimp only [W]; linarith [L₁.lyapunovQuadratic_nonneg (z T).1]
  have hmul := mul_le_mul_of_nonneg_right (hW_low.trans hW_up) (Real.exp_pos (2 * β * T)).le
  rw [mul_assoc (d₁ * s ^ 2), ← Real.exp_add,
    show 2 * σ * T + 2 * β * T = 2 * (σ + β) * T by ring,
    mul_assoc Bmax, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  have h1 : d₁ * s ^ 2 + Bmax = d₁ * s ^ 2 * (1 + 2 * (σ + β) * T) := by
    dsimp [T]; field_simp [(by positivity : 0 < 2 * (σ + β)).ne', hd₁.ne', (sq_pos_of_pos hs).ne']
  have hlow : d₁ * s ^ 2 + Bmax ≤ d₁ * s ^ 2 * Real.exp (2 * (σ + β) * T) :=
    h1 ▸ mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (2 * (σ + β) * T)]) (by positivity)
  linarith [mul_pos hd₁ (sq_pos_of_pos hs)]

/-- **Lyapunov–Chetaev spectral instability (locally Lipschitz, without hyperbolicity)**. -/
theorem not_isLyapunovStable_of_hasFDerivAt_exists_re_pos_of_locallyLipschitz
    {f : E → E} {x₀ : E} {A : E →L[ℝ] E} (hf0 : f x₀ = 0)
    (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K f U) (hf' : HasFDerivAt f A x₀)
    (heig : ∃ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < z.re) :
    ¬ IsLyapunovStable f x₀ := fun hstab ↦ by
  obtain ⟨z₀, hz₀, hre_pos⟩ := heig
  obtain ⟨σ, ⟨hσ_pos, hσ_lt⟩, havoid⟩ := exists_mem_Ioo_forall_aeval_charpoly_re_ne A hre_pos
  obtain ⟨δ, hδ, hδ_stab⟩ := (isLyapunovStable_iff.mp hstab).2 1 one_pos
  exact not_chetaev_general_bound (by linarith : 0 < σ + (0 : ℝ)) hf0 hlip hf' hstab havoid hz₀
    hσ_lt ⟨δ, hδ, 1, one_pos, fun T hT x hx hx0 t ht ↦ by simp [(hδ_stab T hT x hx hx0 t ht).le]⟩

/-- **Lyapunov–Chetaev spectral instability (`C¹` form, without hyperbolicity)**. -/
theorem not_isLyapunovStable_of_contDiffAt_re_pos {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀) (hf' : HasFDerivAt f A x₀)
    (heig : ∃ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < z.re) :
    ¬ IsLyapunovStable f x₀ :=
  let ⟨K, U, hU, hK⟩ := hf_c1.exists_lipschitzOnWith
  not_isLyapunovStable_of_hasFDerivAt_exists_re_pos_of_locallyLipschitz
    hf0 ⟨U, hU, K, hK⟩ hf' heig

/-- **Spectral obstruction to local asymptotic stability (`C¹` form, without hyperbolicity)**. -/
theorem not_isLocallyAsymptoticallyStable_of_contDiffAt_re_pos {f : E → E} {x₀ : E}
    {A : E →L[ℝ] E} (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀) (hf' : HasFDerivAt f A x₀)
    (heig : ∃ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < z.re) :
    ¬ IsLocallyAsymptoticallyStable f x₀ := fun h ↦
  not_isLyapunovStable_of_contDiffAt_re_pos hf0 hf_c1 hf' heig h.isLyapunovStable

/-- **Unconditional `C¹` Hurwitz characterization of local exponential stability**. -/
theorem isLocallyExponentiallyStable_iff_isHurwitzStable {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀) (hf' : HasFDerivAt f A x₀) :
    IsLocallyExponentiallyStable f x₀ ↔ A.IsHurwitzStable := by
  refine ⟨fun hexp ↦ ContinuousLinearMap.isHurwitzStable_iff.mpr fun z₀ hz₀ ↦ ?_,
    isLocallyExponentiallyStable_of_hasFDerivAt_isHurwitzStable hf0 hf'⟩
  by_contra hnot_lt; push Not at hnot_lt
  obtain ⟨_, δ, hδ, K, hK, α, hα, hdecay⟩ := isLocallyExponentiallyStable_iff.mp hexp
  obtain ⟨Klip, U, hU, hKlip⟩ := hf_c1.exists_lipschitzOnWith
  obtain ⟨σ, ⟨hσ_gt, hσ_lt⟩, havoid⟩ :=
    exists_mem_Ioo_forall_aeval_charpoly_re_ne A (c := -α) (b := z₀.re) (by linarith)
  exact not_chetaev_general_bound (by linarith : 0 < σ + α) hf0 ⟨U, hU, Klip, hKlip⟩ hf'
    hexp.isLyapunovStable havoid hz₀ (by linarith : σ < z₀.re)
    ⟨δ, hδ, K * δ, mul_pos (lt_of_lt_of_le zero_lt_one hK) hδ, fun T hT x hx hx0 t ht ↦
      (hdecay T hT x hx hx0 t ht).trans
        ((mul_le_mul_of_nonneg_left hx0.le (by positivity)).trans_eq (by ring))⟩

/-- **Hyperbolic Hurwitz characterization of local asymptotic stability**. -/
theorem isLocallyAsymptoticallyStable_iff_isHurwitzStable_of_isSpectrallyHyperbolic
    {f : E → E} {x₀ : E} {A : E →L[ℝ] E} (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀)
    (hf' : HasFDerivAt f A x₀) (hhyp : A.IsSpectrallyHyperbolic) :
    IsLocallyAsymptoticallyStable f x₀ ↔ A.IsHurwitzStable :=
  ⟨fun hlas ↦ ContinuousLinearMap.isHurwitzStable_iff.mpr fun z hz ↦ lt_of_le_of_ne
      (not_lt.mp fun hgt ↦ not_isLocallyAsymptoticallyStable_of_contDiffAt_re_pos
        hf0 hf_c1 hf' ⟨z, hz, hgt⟩ hlas)
      (ContinuousLinearMap.isSpectrallyHyperbolic_iff.mp hhyp z hz),
   isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitzStable hf0 hf'⟩

/-- **Matrix-Jacobian spectral instability on `ι → ℝ` (Lyapunov stability form)**. -/
theorem not_isLyapunovStable_of_contDiffAt_matrix_re_pos {f : (ι → ℝ) → (ι → ℝ)}
    {x₀ : ι → ℝ} {J : Matrix ι ι ℝ} (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀)
    (hf' : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (heig : ∃ z : ℂ, aeval z J.charpoly = 0 ∧ 0 < z.re) : ¬ IsLyapunovStable f x₀ :=
  not_isLyapunovStable_of_contDiffAt_re_pos hf0 hf_c1 hf'
    (by rwa [Matrix.charpoly_toContinuousLinearMap_mulVecLin])

/-- **Matrix-Jacobian spectral instability on `ι → ℝ` (local asymptotic stability form)**. -/
theorem not_isLocallyAsymptoticallyStable_of_contDiffAt_matrix_exists_re_pos
    {f : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {J : Matrix ι ι ℝ} (hf0 : f x₀ = 0)
    (hf_c1 : ContDiffAt ℝ 1 f x₀)
    (hf' : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (heig : ∃ z : ℂ, aeval z J.charpoly = 0 ∧ 0 < z.re) :
    ¬ IsLocallyAsymptoticallyStable f x₀ := fun h ↦
  not_isLyapunovStable_of_contDiffAt_matrix_re_pos hf0 hf_c1 hf' heig h.isLyapunovStable

/-- **Matrix-Jacobian Hurwitz characterization of local exponential stability on `ι → ℝ`**. -/
theorem isLocallyExponentiallyStable_matrix_iff_isHurwitzStable {f : (ι → ℝ) → (ι → ℝ)}
    {x₀ : ι → ℝ} {J : Matrix ι ι ℝ} (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀)
    (hf' : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀) :
    IsLocallyExponentiallyStable f x₀ ↔ J.IsHurwitzStable :=
  (isLocallyExponentiallyStable_iff_isHurwitzStable hf0 hf_c1 hf').trans
    (Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff J)
end FiniteDimAndMatrix

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

/-- **Non-hyperbolic spectral instability witness on `Fin 3 → ℝ`**: `f` vanishes at `0` with
non-hyperbolic Jacobian `diag(1, -1, 0)`, positive root `1`, and `¬ IsLyapunovStable f 0`. -/
theorem not_isLyapunovStable_nonHyperbolic_finThree_witness :
    let f : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦ ![x 0 + (x 1) ^ 2, -(x 1), -(x 2) ^ 3]
    let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 : ℝ), -1, 0]
    ¬ J.IsSpectrallyHyperbolic ∧
      (∃ z : ℂ, aeval z J.charpoly = 0 ∧ 0 < z.re) ∧ ¬ IsLyapunovStable f 0 := by
  intro f J
  have hJ_char : J.charpoly = (X - 1) * (X + 1) * X := by
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_three]; simp
  have hnot_hyp : ¬ J.IsSpectrallyHyperbolic := fun h ↦
    Matrix.isSpectrallyHyperbolic_iff.mp h 0 (by rw [hJ_char]; simp) Complex.zero_re
  have heig_pos : ∃ z : ℂ, aeval z J.charpoly = 0 ∧ 0 < z.re :=
    ⟨1, by rw [hJ_char]; simp, by norm_num⟩
  let pr (i : Fin 3) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have hf_c1 : ContDiffAt ℝ 1 f 0 := (contDiff_pi.mpr fun i ↦ by
    fin_cases i; exacts [(pr 0).contDiff.add ((pr 1).contDiff.pow 2), (pr 1).contDiff.neg,
      ((pr 2).contDiff.pow 3).neg]).contDiffAt
  have hf' : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) 0 := by
    rw [show LinearMap.toContinuousLinearMap J.mulVecLin = ContinuousLinearMap.pi fun i : Fin 3 ↦
      (pr i).comp (LinearMap.toContinuousLinearMap J.mulVecLin) by ext; rfl]
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    let dp (k : Fin 3) := (pr k).hasFDerivAt (x := (0 : Fin 3 → ℝ))
    fin_cases i
    · change HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 0 + x 1 ^ 2) _ 0
      rw [show (fun x : Fin 3 → ℝ ↦ x 0 + x 1 ^ 2) = fun x ↦ x 0 + x 1 * x 1 by ext; ring]
      exact ((dp 0).fun_add ((dp 1).fun_mul (dp 1))).congr_fderiv
        (by ext v; simp [pr, J, Matrix.mulVec_diagonal])
    · change HasFDerivAt (fun x : Fin 3 → ℝ ↦ -(x 1)) _ 0
      exact (dp 1).fun_neg.congr_fderiv (by ext v; simp [pr, J, Matrix.mulVec_diagonal])
    · change HasFDerivAt (fun x : Fin 3 → ℝ ↦ -(x 2 ^ 3)) _ 0
      rw [show (fun x : Fin 3 → ℝ ↦ -(x 2 ^ 3)) = fun x ↦ -(x 2 * (x 2 * x 2)) by ext; ring]
      exact (((dp 2).fun_mul ((dp 2).fun_mul (dp 2))).fun_neg).congr_fderiv
        (by ext v; simp [pr, J, Matrix.mulVec_diagonal])
  exact ⟨hnot_hyp, heig_pos, not_isLyapunovStable_of_contDiffAt_matrix_re_pos
    (by ext i; fin_cases i <;> simp [f]) hf_c1 hf' heig_pos⟩

/-- **Non-Hurwitz sharpness witness on `ℝ`**: for `f(x) = -x ^ 3` at `0`, the linearization `0` is
not Hurwitz stable, `0` is Lyapunov stable, yet `0` is not locally exponentially stable. -/
theorem isLyapunovStable_and_not_expStable_negCube_witness :
    let f : ℝ → ℝ := fun x ↦ -(x ^ 3)
    HasFDerivAt f (0 : ℝ →L[ℝ] ℝ) 0 ∧ ¬ (0 : ℝ →L[ℝ] ℝ).IsHurwitzStable ∧
      IsLyapunovStable f 0 ∧ ¬ IsLocallyExponentiallyStable f 0 := by
  intro f
  have hf' : HasFDerivAt f (0 : ℝ →L[ℝ] ℝ) 0 := by
    have hd : HasDerivAt f 0 0 := by simpa using (hasDerivAt_pow 3 (0 : ℝ)).fun_neg
    simpa using hd.hasFDerivAt
  have hnot_hurw : ¬ (0 : ℝ →L[ℝ] ℝ).IsHurwitzStable := fun h ↦
    ContinuousLinearMap.not_isSpectrallyHyperbolic_zero h.isSpectrallyHyperbolic
  have hlyap : IsLyapunovStable f 0 := by
    refine isLyapunovStable_iff.mpr ⟨by simp [f], fun ε hε ↦ ⟨ε, hε, fun T _ x hx hx0 t ht ↦ ?_⟩⟩
    have hV_deriv : ∀ s ∈ Ico 0 T,
        HasDerivWithinAt (fun τ ↦ (x τ) ^ 2) (-2 * (x s) ^ 4) (Ici s) s := fun s hs ↦ by
      have hd := hx.hasDerivWithinAt_Ici hs
      exact (show HasDerivWithinAt (fun τ ↦ (x τ) ^ 2) (f (x s) * x s + x s * f (x s))
        (Ici s) s by simpa only [sq] using hd.fun_mul hd).congr_deriv (by dsimp [f]; ring)
    have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) (hx.continuousOn.pow 2)
      hV_deriv (fun s _ ↦ by simp only [neg_zero, zero_mul]; nlinarith [sq_nonneg ((x s) ^ 2)]) ht
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle
    have h0_sq : (x 0) ^ 2 < ε ^ 2 :=
      sq_lt_sq.mpr (by simpa [Real.norm_eq_abs, abs_of_pos hε] using hx0)
    simpa [Real.norm_eq_abs] using abs_lt_of_sq_lt_sq (hle.trans_lt h0_sq) hε.le
  exact ⟨hf', hnot_hurw, hlyap, fun hexp ↦
    hnot_hurw ((isLocallyExponentiallyStable_iff_isHurwitzStable (by simp)
      ((contDiff_id.pow 3).neg.contDiffAt) hf').mp hexp)⟩
end ODE
end
