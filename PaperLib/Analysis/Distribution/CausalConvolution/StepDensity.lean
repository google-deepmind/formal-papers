module

public import PaperLib.Analysis.Distribution.CausalConvolution.Topology

import TauCeti.Analysis.Distribution.Order
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Mollifier Convergence and Step-Function Density in $\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$

This module proves that smooth causal mollifications `T * ofTestFunction (causalMollifier n)`
converge to `T` in the inductive-limit topology of `Distribution.LeftSupported`
($\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$), introduces finite step functions
`Distribution.IsFiniteStepFunction` on `ℝ`, and proves their sequential density in
`Distribution.LeftSupported` with a common left support threshold.

## Main declarations

* `Distribution.LeftSupported.tendsto_mul_causalMollifier`,
  `Distribution.LeftSupported.tendsto_causalMollifier_one`: smooth causal mollifications converge
  in the inductive-limit topology of `LeftSupported` to `T` (and
  `ofTestFunction (causalMollifier n)` converges to `1 = delta 0`).
* `Distribution.IsFiniteStepFunction`, `Distribution.IsFiniteStepFunction.locallyIntegrable`,
  `Distribution.IsFiniteStepFunction.hasCompactSupport`,
  `Distribution.IsFiniteStepFunction.exists_eq_zero_of_lt`: `ℂ`-linear span of bounded open-interval
  indicators `(Ioo α β).indicator 1` (`α < β`), with local integrability and compact support.
* `Distribution.LeftSupported.exists_seq_isFiniteStepFunction_tendsto`,
  `Distribution.LeftSupported.exists_seq_isFiniteStepFunction_tendsto_apply`: sequential density of
  left-supported finite step functions in `LeftSupported`.

## References

* Ceren Özden, Arran Fernandez, *Unique axiomatisation of fractional integral operators on the
  real line*, arXiv:2608.00021 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter Function LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction CompactConvergenceCLM ContDiff Convolution Distributions
  Topology

namespace Distribution.LeftSupported

/-! ### Causal mollifier convergence in `LeftSupported` -/

private def iterLineDerivCLM' (k : ℕ) : 𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] 𝓓((⊤ : Opens ℝ), ℝ) :=
  Nat.recOn k (ContinuousLinearMap.id ℝ 𝓓((⊤ : Opens ℝ), ℝ)) fun _ prev ↦
    (TestFunction.lineDerivCLM ℝ (1 : ℝ)).comp prev

private def iteratedDerivBCFCLM' (k : ℕ) : 𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  (TestFunction.toBoundedContinuousFunctionCLM ℝ).comp (iterLineDerivCLM' k)

private theorem iteratedDerivBCFCLM'_apply (k : ℕ) (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (z : ℝ) :
    iteratedDerivBCFCLM' k ψ z = iteratedDeriv k (ψ : ℝ → ℝ) z := by
  have hpow : ∀ j (g : 𝓓((⊤ : Opens ℝ), ℝ)),
      iterLineDerivCLM' j g = (LineDeriv.lineDerivOp (1 : ℝ))^[j] g := fun j ↦ by
    induction j with
    | zero => intro _; rfl
    | succ m ihm =>
      intro g
      change TestFunction.lineDerivCLM ℝ (1 : ℝ) (iterLineDerivCLM' m g) = _
      rw [ihm, Function.iterate_succ_apply']
      rfl
  change (iterLineDerivCLM' k ψ) z = _
  rw [hpow, TestFunction.coe_iterate_lineDerivOp_one, iteratedDeriv_eq_iterate]

/-- Smooth causal regularizations `T * ofTestFunction (causalMollifier n)` converge to `T` in the
inductive-limit topology of `LeftSupported` as `n → ∞`. -/
theorem tendsto_mul_causalMollifier (T : LeftSupported) :
    Tendsto (fun n ↦ T * ofTestFunction (causalMollifier n)) atTop (𝓝 T) := by
  obtain ⟨a, ha⟩ := T.exists_dsupport_subset_Ici
  have hsupp_n : ∀ n : ℕ,
      dsupport (T * ofTestFunction (causalMollifier n)).toDistribution ⊆ Ici a := fun n ↦ by
    have h0 : dsupport (ofTestFunction (causalMollifier n)).toDistribution ⊆ Ici 0 :=
      dsupport_ofTestFunction_subset_Ici
        ((tsupport_causalMollifier_subset n).trans fun _ hx ↦ mem_Ici.mpr hx.1)
    simpa using dsupport_mul_subset_Ici ha h0
  refine tendsto_of_stage_dsupport a hsupp_n ha ?_
  suffices hdist_lim : Tendsto
      (fun n ↦ (T * ofTestFunction (causalMollifier n)).toDistribution - T.toDistribution)
      atTop (𝓝 0) by
    simpa using hdist_lim.add_const T.toDistribution
  rw [(CompactConvergenceCLM.hasBasis_nhds_zero_of_basis
    Metric.nhds_basis_ball).tendsto_right_iff]
  rintro ⟨K, ε⟩ ⟨hK, hε⟩
  obtain ⟨L₀, R₀, hLR⟩ := exists_tsupport_subset_Icc_of_isCompact_testFunction hK
  let J : Compacts ℝ := ⟨Icc (L₀ - 1) R₀, isCompact_Icc⟩
  obtain ⟨N₀, C, _, hC0, hT_ord⟩ := T.toDistribution.exists_norm_apply_le (K := J) (subset_univ _)
  have hderiv_bdd : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ φ ∈ K, ∀ z : ℝ, ‖iteratedDeriv (m + 1) (φ : ℝ → ℝ) z‖ ≤ B := fun m ↦ by
    let Dm := iteratedDerivBCFCLM' (m + 1)
    obtain ⟨B, hB⟩ := ((hK.image Dm.continuous).image continuous_norm).insert 0 |>.bddAbove
    refine ⟨B, hB (mem_insert 0 _), fun φ hφ z ↦ ?_⟩
    rw [← iteratedDerivBCFCLM'_apply (m + 1) φ z]
    exact (BoundedContinuousFunction.norm_coe_le_norm (Dm φ) z).trans
      (hB (mem_insert_of_mem _ ⟨Dm φ, mem_image_of_mem Dm hφ, rfl⟩))
  choose B hB0 hB using hderiv_bdd
  let Bmax : ℝ := ∑ m ∈ Finset.range (N₀ + 1), B m
  have hBmax0 : 0 ≤ Bmax := Finset.sum_nonneg fun m _ ↦ hB0 m
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt ((C * Bmax) / (ε / 2))
  rw [eventually_atTop]
  refine ⟨n₀, fun n hn φ hφK ↦ ?_⟩
  rw [mem_ball_zero_iff]
  change ‖(T * ofTestFunction (causalMollifier n)) φ - T φ‖ < ε
  have heval : (T * ofTestFunction (causalMollifier n)) φ - T φ =
      ∫ y, causalMollifier n y • (T.toDistribution.translatePairing φ (-y) - T φ) := by
    have h1 : (T * ofTestFunction (causalMollifier n)) φ =
        ∫ y, causalMollifier n y • T.toDistribution.translatePairing φ (-y) := by
      rw [mul_ofTestFunction_right_apply]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only; rw [Complex.real_smul, mul_comm])
    have h2 : T φ = ∫ y, causalMollifier n y • T φ := by
      rw [integral_smul_const, causalMollifier_integral n, one_smul]
    have hc1 : ContDiffOn ℝ ∞ (T.toDistribution.translatePairing φ) univ := by
      simpa using T.toDistribution.contDiffOn_translatePairing (V := (⊤ : Opens ℝ)) φ
    have hint1 : Integrable
        (fun y ↦ causalMollifier n y • T.toDistribution.translatePairing φ (-y)) volume :=
      ((causalMollifier n).contDiff.continuous.smul
        ((contDiffOn_univ.mp hc1).continuous.comp continuous_neg)).integrable_of_hasCompactSupport
          (causalMollifier n).hasCompactSupport.smul_right
    have hint2 : Integrable (fun y ↦ causalMollifier n y • T φ) volume :=
      ((causalMollifier n).contDiff.continuous.integrable_of_hasCompactSupport
        (causalMollifier n).hasCompactSupport).smul_const (T φ)
    calc (T * ofTestFunction (causalMollifier n)) φ - T φ
        = (∫ y, causalMollifier n y • T.toDistribution.translatePairing φ (-y)) -
            ∫ y, causalMollifier n y • T φ := congrArg₂ (· - ·) h1 h2
      _ = ∫ y, (causalMollifier n y • T.toDistribution.translatePairing φ (-y) -
            causalMollifier n y • T φ) := (integral_sub hint1 hint2).symm
      _ = ∫ y, causalMollifier n y • (T.toDistribution.translatePairing φ (-y) - T φ) :=
          integral_congr_ae (ae_of_all _ fun y ↦ (smul_sub _ _ _).symm)
  rw [heval]
  have hpt : ∀ y ∈ Icc (0 : ℝ) (1 / (n + 1 : ℝ)),
      ‖T.toDistribution.translatePairing φ (-y) - T φ‖ ≤
        C * (Bmax * (1 / (n + 1 : ℝ))) := fun y hy ↦ by
    let ψ : 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.translateCLM (-y) φ - φ
    have htp_sub : T.toDistribution.translatePairing φ (-y) - T φ = T.toDistribution ψ := by
      rw [T.toDistribution.translatePairing_eq (φ := TestFunction.translateCLM (-y) φ) fun z ↦
        TestFunction.translateCLM_apply (-y) φ z, ← toDistribution_apply T φ, ← map_sub]
    rw [htp_sub]
    have hy1 : y ≤ 1 := hy.2.trans (div_le_one_of_le₀ (by linarith) (by positivity))
    have hsupp_ψ : tsupport (ψ : ℝ → ℝ) ⊆ J := by
      refine (tsupport_sub _ _).trans (union_subset ?_ ?_)
      · intro z hz
        have hfun : (TestFunction.translateCLM (-y) φ : ℝ → ℝ) = fun w ↦ φ (w - (-y)) :=
          funext fun w ↦ TestFunction.translateCLM_apply (-y) φ w
        rw [hfun, TauCeti.tsupport_comp_sub_right] at hz
        have hz' := hLR φ hφK (by simpa [sub_neg_eq_add] using hz)
        exact ⟨by linarith [hz'.1, hy1], by linarith [hz'.2, hy.1]⟩
      · intro z hz
        exact ⟨by linarith [(hLR φ hφK hz).1], (hLR φ hφK hz).2⟩
    refine hT_ord ψ hsupp_ψ (Bmax * (1 / (n + 1 : ℝ))) (by positivity) fun m hm z ↦ ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hd_sub : iteratedDeriv m (ψ : ℝ → ℝ) z =
        iteratedDeriv m (φ : ℝ → ℝ) (z + y) - iteratedDeriv m (φ : ℝ → ℝ) z := by
      rw [← iteratedDerivBCFCLM'_apply m ψ z,
        show ψ = TestFunction.translateCLM (-y) φ - φ from rfl,
        map_sub, _root_.sub_apply, iteratedDerivBCFCLM'_apply, iteratedDerivBCFCLM'_apply]
      have htr : (TestFunction.translateCLM (-y) φ : ℝ → ℝ) = fun w ↦ φ (w + y) :=
        funext fun w ↦ by simp [sub_neg_eq_add]
      rw [htr, iteratedDeriv_comp_add_const]
    rw [hd_sub]
    let gm : ℝ → ℝ := iteratedDeriv m (φ : ℝ → ℝ)
    have hgm_cd : ContDiff ℝ ∞ gm := by
      have heq : gm = ((LineDeriv.lineDerivOp (1 : ℝ))^[m] φ : 𝓓((⊤ : Opens ℝ), ℝ)) := by
        rw [TestFunction.coe_iterate_lineDerivOp_one, ← iteratedDeriv_eq_iterate]
      rw [heq]
      exact ((LineDeriv.lineDerivOp (1 : ℝ))^[m] φ).contDiff
    have hBm_le : B m ≤ Bmax :=
      Finset.single_le_sum (fun j _ ↦ hB0 j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := univ)
      (f := gm) (C := B m) (fun w _ ↦ hgm_cd.differentiable (by simp) w)
      (fun w _ ↦ by
        rw [show deriv gm w = iteratedDeriv (m + 1) (φ : ℝ → ℝ) w from
          (iteratedDeriv_succ (n := m) (f := (φ : ℝ → ℝ))).symm ▸ rfl]
        exact hB m φ hφK w)
      convex_univ (mem_univ z) (mem_univ (z + y))
    calc ‖gm (z + y) - gm z‖ ≤ B m * ‖z + y - z‖ := hmvt
      _ = B m * y := by rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hy.1]
      _ ≤ Bmax * (1 / (n + 1 : ℝ)) := mul_le_mul hBm_le hy.2 hy.1 hBmax0
  let K_val : ℝ := C * (Bmax * (1 / (n + 1 : ℝ)))
  have hc1 : ContDiffOn ℝ ∞ (T.toDistribution.translatePairing φ) univ := by
    simpa using T.toDistribution.contDiffOn_translatePairing (V := (⊤ : Opens ℝ)) φ
  have hint1 : Integrable
      (fun y ↦ ‖causalMollifier n y • (T.toDistribution.translatePairing φ (-y) - T φ)‖)
      volume :=
    (((causalMollifier n).contDiff.continuous.smul
      (((contDiffOn_univ.mp hc1).continuous.comp continuous_neg).sub
        continuous_const)).integrable_of_hasCompactSupport
          (causalMollifier n).hasCompactSupport.smul_right).norm
  have hint2 : Integrable (fun y ↦ causalMollifier n y * K_val) volume :=
    ((causalMollifier n).contDiff.continuous.integrable_of_hasCompactSupport
      (causalMollifier n).hasCompactSupport).mul_const K_val
  have hint_norm :
      ‖∫ y, causalMollifier n y • (T.toDistribution.translatePairing φ (-y) - T φ)‖ ≤ K_val := by
    refine (norm_integral_le_integral_norm _).trans ((integral_mono hint1 hint2 fun y ↦ ?_).trans_eq
      (by rw [integral_mul_const, causalMollifier_integral n, one_mul]))
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (causalMollifier_nonneg n y)]
    by_cases hy0 : causalMollifier n y = 0
    · simp [hy0]
    · exact mul_le_mul_of_nonneg_left
        (hpt y (tsupport_causalMollifier_subset n (subset_tsupport _ hy0)))
        (causalMollifier_nonneg n y)
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have h1 : (C * Bmax) / (ε / 2) < (n + 1 : ℝ) :=
    hn₀.trans_le (by exact_mod_cast Nat.le_add_right_of_le hn)
  have h2 : C * Bmax < (ε / 2) * (n + 1 : ℝ) := by
    linarith [(div_lt_iff₀ (half_pos hε)).mp h1]
  have h3 : K_val < ε / 2 := by
    rw [show K_val = (C * Bmax) / (n + 1 : ℝ) by dsimp [K_val]; ring]
    exact (div_lt_iff₀ hn1).mpr h2
  exact hint_norm.trans_lt (h3.trans (half_lt_self hε))

/-- `ofTestFunction (causalMollifier n)` converges to `1 = delta 0` in `LeftSupported` as
`n → ∞`. -/
theorem tendsto_causalMollifier_one :
    Tendsto (fun n ↦ ofTestFunction (causalMollifier n)) atTop (𝓝 (1 : LeftSupported)) := by
  simpa only [one_mul] using tendsto_mul_causalMollifier 1

end Distribution.LeftSupported

namespace Distribution

/-! ### Finite step functions and sequential density in `LeftSupported` -/

/-- A function `s : ℝ → ℂ` is a *finite step function* on `ℝ` if it lies in the `ℂ`-linear span of
indicator functions `(Ioo α β).indicator 1` of nonempty bounded open intervals `α < β`. -/
def IsFiniteStepFunction (s : ℝ → ℂ) : Prop :=
  s ∈ Submodule.span ℂ {f : ℝ → ℂ | ∃ α β : ℝ, α < β ∧ f = (Ioo α β).indicator 1}

/-- Definitional unfolding of `Distribution.IsFiniteStepFunction`. -/
theorem isFiniteStepFunction_def (s : ℝ → ℂ) :
    IsFiniteStepFunction s =
      (s ∈ Submodule.span ℂ {f : ℝ → ℂ | ∃ α β : ℝ, α < β ∧ f = (Ioo α β).indicator 1}) := by rfl

@[simp, grind =]
theorem isFiniteStepFunction_iff (s : ℝ → ℂ) :
    IsFiniteStepFunction s ↔
      s ∈ Submodule.span ℂ {f : ℝ → ℂ | ∃ α β : ℝ, α < β ∧ f = (Ioo α β).indicator 1} := by rfl

namespace IsFiniteStepFunction

/-- The zero function is a finite step function. -/
theorem zero : IsFiniteStepFunction 0 := Submodule.zero_mem _

/-- Finite step functions are closed under addition. -/
theorem add {s₁ s₂ : ℝ → ℂ} (h₁ : IsFiniteStepFunction s₁) (h₂ : IsFiniteStepFunction s₂) :
    IsFiniteStepFunction (s₁ + s₂) := Submodule.add_mem _ h₁ h₂

/-- Finite step functions are closed under complex scalar multiplication. -/
theorem smul (c : ℂ) {s : ℝ → ℂ} (hs : IsFiniteStepFunction s) :
    IsFiniteStepFunction (c • s) := Submodule.smul_mem _ c hs

/-- Finite sums of finite step functions are finite step functions. -/
theorem sum {ι : Type*} (I : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ I, IsFiniteStepFunction (f i)) :
    IsFiniteStepFunction (∑ i ∈ I, f i) := Submodule.sum_mem _ hf

/-- The indicator `(Ioo α β).indicator 1` of a nonempty bounded open interval `α < β` is a finite
step function. -/
theorem indicator_Ioo {α β : ℝ} (h : α < β) :
    IsFiniteStepFunction ((Ioo α β).indicator 1) :=
  Submodule.subset_span ⟨α, β, h, rfl⟩

/-- Every constant multiple `(Ioo α β).indicator (fun _ ↦ c)` (`α < β`) is a finite step function.
-/
theorem indicator_const_Ioo {α β : ℝ} (h : α < β) (c : ℂ) :
    IsFiniteStepFunction ((Ioo α β).indicator fun _ ↦ c) := by
  have heq : ((Ioo α β).indicator fun _ : ℝ ↦ c) = c • (Ioo α β).indicator (1 : ℝ → ℂ) := by
    ext x; by_cases hx : x ∈ Ioo α β <;> simp [hx]
  rw [heq]
  exact smul c (indicator_Ioo h)

private theorem integrable_of_mem_step_generators {f : ℝ → ℂ}
    (hf : f ∈ {g : ℝ → ℂ | ∃ α β : ℝ, α < β ∧ g = (Ioo α β).indicator 1}) :
    Integrable f volume := by
  obtain ⟨α, β, -, rfl⟩ := hf
  exact (integrable_indicator_iff measurableSet_Ioo).mpr
    (integrableOn_const (C := (1 : ℂ)) (hs := measure_Ioo_lt_top.ne))

/-- Every finite step function is integrable on `ℝ` with respect to Lebesgue measure. -/
theorem integrable {s : ℝ → ℂ} (hs : IsFiniteStepFunction s) :
    Integrable s volume :=
  Submodule.span_induction (p := fun f _ ↦ Integrable f volume)
    (fun _ hf ↦ integrable_of_mem_step_generators hf)
    (integrable_zero ℝ ℂ volume) (fun _ _ _ _ hf₁ hf₂ ↦ hf₁.add hf₂)
    (fun c _ _ hf ↦ hf.smul c) hs

/-- Every finite step function is locally integrable on `ℝ` with respect to Lebesgue measure. -/
theorem locallyIntegrable {s : ℝ → ℂ} (hs : IsFiniteStepFunction s) :
    LocallyIntegrable s volume :=
  hs.integrable.locallyIntegrable

private theorem hasCompactSupport_of_mem_step_generators {f : ℝ → ℂ}
    (hf : f ∈ {g : ℝ → ℂ | ∃ α β : ℝ, α < β ∧ g = (Ioo α β).indicator 1}) :
    HasCompactSupport f := by
  obtain ⟨α, β, -, rfl⟩ := hf
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := α) (b := β))
    fun x hx ↦ Ioo_subset_Icc_self (by by_contra hnot; exact hx (indicator_of_notMem hnot _))

/-- Every finite step function has compact topological support on `ℝ`. -/
theorem hasCompactSupport {s : ℝ → ℂ} (hs : IsFiniteStepFunction s) :
    HasCompactSupport s :=
  Submodule.span_induction (p := fun f _ ↦ @HasCompactSupport ℝ ℂ _ _ f)
    (fun _ hf ↦ hasCompactSupport_of_mem_step_generators hf)
    (@HasCompactSupport.zero ℝ ℂ _ _)
    (fun _ _ _ _ hf₁ hf₂ ↦ hf₁.add hf₂)
    (fun c f _ hf ↦ by
      have hsub : support (c • f) ⊆ tsupport f := fun x hx ↦
        subset_tsupport f fun fx0 ↦ hx (by simp [fx0])
      exact HasCompactSupport.of_support_subset_isCompact hf.isCompact hsub) hs

/-- Every finite step function vanishes below some threshold `a : ℝ`. -/
theorem exists_eq_zero_of_lt {s : ℝ → ℂ} (hs : IsFiniteStepFunction s) :
    ∃ a : ℝ, ∀ x < a, s x = 0 := by
  obtain ⟨a, ha⟩ := hs.hasCompactSupport.isCompact.bddBelow
  exact ⟨a, fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hx.not_ge (ha hm)⟩

end IsFiniteStepFunction

namespace LeftSupported

private theorem gridStep_l1_le {a L ε : ℝ} (hL : 0 < L) {K : ℕ} (hK1 : 1 ≤ K) {f : ℝ → ℂ}
    (hf : Continuous f)
    (hosc : ∀ x ∈ Icc a (a + L), ∀ y ∈ Icc a (a + L), |x - y| ≤ L / (K : ℝ) → ‖f x - f y‖ ≤ ε) :
    let h := L / (K : ℝ)
    let s : ℝ → ℂ := fun x ↦ ∑ k ∈ Finset.range K,
      f (a + (k : ℝ) * h) • (Ioo (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h)).indicator (1 : ℝ → ℂ) x
    IsFiniteStepFunction s ∧ (∀ x < a, s x = 0) ∧
      ∀ R ≤ a + L, (∫ x in Icc a R, ‖(s - f) x‖) ≤ L * ε := by
  intro h s
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hK1)
  have hh_pos : 0 < h := div_pos hL hK_pos
  have hs_step : IsFiniteStepFunction s := by
    have hs_eq : s = ∑ k ∈ Finset.range K,
        f (a + (k : ℝ) * h) •
          (Ioo (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h)).indicator (1 : ℝ → ℂ) := by
      ext x; simp [s, Finset.sum_apply]
    rw [hs_eq]
    exact IsFiniteStepFunction.sum _ fun k _ ↦
      IsFiniteStepFunction.smul _ (IsFiniteStepFunction.indicator_Ioo (by linarith))
  have hs_supp : ∀ x < a, s x = 0 := fun x hx ↦
    Finset.sum_eq_zero fun k _ ↦ by
      have hk_nn : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh_pos.le
      have hnot : x ∉ Ioo (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h) := fun hm ↦ by linarith [hm.1]
      simp [hnot]
  refine ⟨hs_step, hs_supp, fun R hRL ↦ ?_⟩
  have hsub_int : IntegrableOn (fun x ↦ ‖(s - f) x‖) (Icc a (a + L)) volume :=
    ((hs_step.locallyIntegrable.sub hf.locallyIntegrable).integrableOn_isCompact isCompact_Icc).norm
  have hmono : (∫ x in Icc a R, ‖(s - f) x‖) ≤ ∫ x in Icc a (a + L), ‖(s - f) x‖ :=
    setIntegral_mono_set hsub_int (ae_of_all _ fun _ ↦ norm_nonneg _)
      (Icc_subset_Icc_right hRL).eventuallySubset
  have hKh : a + (K : ℝ) * h = a + L := by dsimp [h]; rw [mul_div_cancel₀ _ hK_pos.ne']
  have hsplit : (∫ x in Icc a (a + L), ‖(s - f) x‖) =
      ∑ k ∈ Finset.range K,
        ∫ x in Ioo (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h), ‖(s - f) x‖ := by
    rw [← hKh, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [mul_nonneg hK_pos.le hh_pos.le])]
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ a + (k : ℝ) * h) (n := K) (f := fun x ↦ ‖(s - f) x‖) fun k hk ↦ by
        have hsub_Icc : uIcc (a + (k : ℝ) * h) (a + ((k + 1 : ℕ) : ℝ) * h) ⊆ Icc a (a + L) := by
          rw [uIcc_of_le (by push_cast; linarith)]
          refine Icc_subset_Icc (by linarith [mul_nonneg (Nat.cast_nonneg k) hh_pos.le]) ?_
          rw [← hKh]
          have hm : ((k + 1 : ℕ) : ℝ) * h ≤ (K : ℝ) * h :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hk) hh_pos.le
          linarith
        exact (hsub_int.mono_set hsub_Icc).intervalIntegrable
    simp only [Nat.cast_zero, zero_mul, add_zero] at hadj
    rw [← hadj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine hmono.trans (hsplit ▸ ?_)
  have hterm_le : ∀ k ∈ Finset.range K,
      (∫ x in Ioo (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h), ‖(s - f) x‖) ≤ h * ε := fun k hk ↦ by
    have hk_lt : k < K := Finset.mem_range.mp hk
    have hsub_k : Ioo (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h) ⊆ Icc a (a + L) := fun x hx ↦ by
      refine ⟨by linarith [hx.1, mul_nonneg (Nat.cast_nonneg k) hh_pos.le], ?_⟩
      rw [← hKh]
      have h1 : (k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk_lt
      linarith [hx.2, mul_le_mul_of_nonneg_right h1 hh_pos.le]
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ ε)
        (Ioo (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h)) volume :=
      integrableOn_const (C := ε) (hs := measure_Ioo_lt_top.ne)
    refine (setIntegral_mono_on (hsub_int.mono_set hsub_k) hconst_int measurableSet_Ioo
      fun x hx ↦ ?_).trans_eq ?_
    · have hs_val : s x = f (a + (k : ℝ) * h) := by
        simp only [s]
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ ?_) (fun hnot ↦ absurd hk hnot)]
        · simp [hx]
        · have hnot : x ∉ Ioo (a + (j : ℝ) * h) (a + ((j : ℝ) + 1) * h) := fun hxj ↦ by
            rcases lt_or_gt_of_ne hjk with hlt | hgt
            · have hj1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
              linarith [hxj.2, hx.1, mul_le_mul_of_nonneg_right hj1 hh_pos.le]
            · have hk1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
              linarith [hx.2, hxj.1, mul_le_mul_of_nonneg_right hk1 hh_pos.le]
          simp [hnot]
      change ‖s x - f x‖ ≤ ε
      rw [hs_val]
      have hpt : a + (k : ℝ) * h ∈ Icc a (a + L) := by
        refine ⟨by linarith [mul_nonneg (Nat.cast_nonneg k) hh_pos.le], ?_⟩
        rw [← hKh]
        have h1 : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_lt.le
        linarith [mul_le_mul_of_nonneg_right h1 hh_pos.le]
      have hdist : |a + (k : ℝ) * h - x| ≤ h := by
        rw [abs_sub_comm, abs_of_pos (by linarith [hx.1])]; linarith [hx.2]
      exact hosc _ hpt x (hsub_k hx) hdist
    · simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]
      rw [show a + ((k : ℝ) + 1) * h - (a + (k : ℝ) * h) = h by ring,
        ENNReal.toReal_ofReal hh_pos.le]
  refine (Finset.sum_le_sum hterm_le).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
  dsimp [h]
  rw [mul_div_cancel₀ _ hK_pos.ne']

/-- **Sequential density of finite step functions in $\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$**:
for every `T : LeftSupported`, there exist a left threshold `a : ℝ` and a sequence of finite step
functions `s : ℕ → ℝ → ℂ`, all vanishing everywhere on `Iio a`, such that
`ofLocallyIntegrable (s n) ... → T` in the inductive-limit topology of `LeftSupported`. -/
theorem exists_seq_isFiniteStepFunction_tendsto (T : LeftSupported) :
    ∃ (a : ℝ) (s : ℕ → ℝ → ℂ) (hs : ∀ n, IsFiniteStepFunction (s n))
      (hsupp : ∀ n x, x < a → s n x = 0),
      Tendsto (fun n ↦ ofLocallyIntegrable (s n) (hs n).locallyIntegrable
        ⟨a, ae_restrict_of_forall_mem measurableSet_Iio fun x hx ↦ hsupp n x hx⟩)
        atTop (𝓝 T) := by
  obtain ⟨a, ha⟩ := T.exists_dsupport_subset_Ici
  let f : ℕ → ℝ → ℂ := fun n ↦ T.regularize (causalMollifier n)
  have hf_cont : ∀ n, Continuous (f n) := fun n ↦ (T.contDiff_regularize _).continuous
  have hf_loc : ∀ n, LocallyIntegrable (f n) volume := fun n ↦ (hf_cont n).locallyIntegrable
  have hf_ae : ∀ n, f n =ᵐ[volume.restrict (Iio a)] 0 := fun n ↦
    ae_restrict_of_forall_mem measurableSet_Iio fun x hx ↦
      T.regularize_eq_zero_of_lt ha
        ((tsupport_causalMollifier_subset n).trans fun _ hy ↦ mem_Ici.mpr hy.1) (by simpa using hx)
  have hstep_ex : ∀ n : ℕ, ∃ s : ℝ → ℂ, IsFiniteStepFunction s ∧ (∀ x < a, s x = 0) ∧
      ∀ R ≤ a + (n + 1 : ℝ), (∫ x in Icc a R, ‖(s - f n) x‖) ≤ 1 / (n + 1 : ℝ) := fun n ↦ by
    have huc := (isCompact_Icc (a := a) (b := a + (n + 1 : ℝ))).uniformContinuousOn_of_continuous
      (hf_cont n).continuousOn
    have hε : 0 < 1 / ((n + 1 : ℝ) ^ 2) := by positivity
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (1 / ((n + 1 : ℝ) ^ 2)) hε
    obtain ⟨M, hM⟩ := exists_nat_gt ((n + 1 : ℝ) / δ)
    have hosc : ∀ x ∈ Icc a (a + (n + 1 : ℝ)), ∀ y ∈ Icc a (a + (n + 1 : ℝ)),
        |x - y| ≤ (n + 1 : ℝ) / ((M + 1 : ℕ) : ℝ) →
          ‖f n x - f n y‖ ≤ 1 / ((n + 1 : ℝ) ^ 2) := fun x hx y hy hxy ↦ by
      have hK_gt : (n + 1 : ℝ) / δ < ((M + 1 : ℕ) : ℝ) :=
        hM.trans_le (by exact_mod_cast Nat.le_succ M)
      have hstep_lt : (n + 1 : ℝ) / ((M + 1 : ℕ) : ℝ) < δ :=
        (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hδ).mp hK_gt |>.trans_eq (mul_comm _ _))
      have hdist : dist x y < δ := Real.dist_eq x y ▸ hxy.trans_lt hstep_lt
      exact dist_eq_norm (f n x) (f n y) ▸ (hδ_uc x hx y hy hdist).le
    have hgrid :=
      gridStep_l1_le (by positivity : 0 < (n + 1 : ℝ)) (Nat.le_add_left 1 M) (hf_cont n) hosc
    refine ⟨_, hgrid.1, hgrid.2.1, fun R hR ↦ (hgrid.2.2 R hR).trans_eq ?_⟩
    have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hn1_ne]
  choose s hs_step hs_supp hs_bnd using hstep_ex
  refine ⟨a, s, hs_step, hs_supp, ?_⟩
  have hs_ae : ∀ n, s n =ᵐ[volume.restrict (Iio a)] 0 := fun n ↦
    ae_restrict_of_forall_mem measurableSet_Iio fun x hx ↦ hs_supp n x hx
  have hdiff_ae : ∀ n, (s n - f n) =ᵐ[volume.restrict (Iio a)] 0 := fun n ↦ by
    filter_upwards [hs_ae n, hf_ae n] with x hx1 hx2; simp [hx1, hx2]
  have hdiff_lim : Tendsto
      (fun n ↦ ofLocallyIntegrable (s n - f n) ((hs_step n).locallyIntegrable.sub (hf_loc n))
        ⟨a, hdiff_ae n⟩) atTop (𝓝 0) := by
    have hz : (0 : LeftSupported) =
        ofLocallyIntegrable 0 locallyIntegrable_zero ⟨a, EventuallyEq.rfl⟩ := by
      symm; rw [ofLocallyIntegrable_eq_zero_iff]
    rw [hz]
    refine tendsto_ofLocallyIntegrable_of_tendsto_l1
      (fun n ↦ (hs_step n).locallyIntegrable.sub (hf_loc n)) locallyIntegrable_zero hdiff_ae
      EventuallyEq.rfl fun R _ ↦ ?_
    simp only [sub_zero]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (R - a)
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt hε
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hnR : R ≤ a + (n + 1 : ℝ) := by
      have hle : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left N₁ N₂).trans hn
      linarith
    have hnn : 0 ≤ ∫ x in Icc a R, ‖(s n - f n) x‖ := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hle2 : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N₁ N₂).trans hn
    have h1_le : 1 / (n + 1 : ℝ) ≤ 1 / (N₂ + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact (hs_bnd n R hnR).trans_lt (h1_le.trans_lt hN₂)
  have hs_decomp : (fun n ↦ ofLocallyIntegrable (s n) (hs_step n).locallyIntegrable ⟨a, hs_ae n⟩) =
      fun n ↦ ofLocallyIntegrable (s n - f n) ((hs_step n).locallyIntegrable.sub (hf_loc n))
        ⟨a, hdiff_ae n⟩ + (T * ofTestFunction (causalMollifier n)) := by
    funext n
    have hf_eq : T * ofTestFunction (causalMollifier n) =
        ofLocallyIntegrable (f n) (hf_loc n) ⟨a, hf_ae n⟩ := by rw [mul_ofTestFunction]
    have hsum_ae : ((s n - f n) + f n) =ᵐ[volume.restrict (Iio a)] 0 := by
      filter_upwards [hdiff_ae n, hf_ae n] with x hx1 hx2; simp [hx1, hx2]
    rw [hf_eq, ← ofLocallyIntegrable_add ((hs_step n).locallyIntegrable.sub (hf_loc n)) (hf_loc n)
      ⟨a, hdiff_ae n⟩ ⟨a, hf_ae n⟩ ⟨a, hsum_ae⟩]
    exact ofLocallyIntegrable_congr_ae (ae_of_all _ fun x ↦ (sub_add_cancel (s n x) (f n x)).symm)
  rw [hs_decomp]
  simpa only [zero_add] using hdiff_lim.add (tendsto_mul_causalMollifier T)

/-- Pointwise pairing consequence of `exists_seq_isFiniteStepFunction_tendsto`: every
`T : LeftSupported` is approximated simultaneously across all test functions `φ` by a single
sequence of finite step functions vanishing below a common threshold `a`. -/
theorem exists_seq_isFiniteStepFunction_tendsto_apply (T : LeftSupported) :
    ∃ (a : ℝ) (s : ℕ → ℝ → ℂ) (hs : ∀ n, IsFiniteStepFunction (s n))
      (hsupp : ∀ n x, x < a → s n x = 0),
      ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
        Tendsto (fun n ↦ ofLocallyIntegrable (s n) (hs n).locallyIntegrable
          ⟨a, ae_restrict_of_forall_mem measurableSet_Iio fun x hx ↦ hsupp n x hx⟩ φ)
          atTop (𝓝 (T φ)) := by
  obtain ⟨a, s, hs, hsupp, hlim⟩ := exists_seq_isFiniteStepFunction_tendsto T
  refine ⟨a, s, hs, hsupp, fun φ ↦ ?_⟩
  simpa only [Function.comp_def, evalCLM_apply] using
    ((evalCLM φ).continuous.tendsto T).comp hlim

end LeftSupported

end Distribution

end
