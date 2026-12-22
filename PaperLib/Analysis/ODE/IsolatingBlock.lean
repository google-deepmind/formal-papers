module

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Analysis.ODE.PeriodicPoincare
public import PaperLib.Dynamics.FixedPoints.ProductDegree

import PaperLib.Dynamics.FixedPoints.Linearization
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Isolating Blocks, Ważewski Return Maps, and Periodic Orbits via Brouwer Degree

Parametric joint continuity for global nonautonomous Lipschitz ODE flows, strict isolating blocks
with closed exit sets, joint continuity of the capped exit time and Ważewski return map, and
existence of periodic orbits inside isolating blocks via Brouwer-degree homotopy from an
autonomous hyperbolic equilibrium:

1. Parametric joint continuity of `ODE.nonautFlowGlobal`
   (`ODE.continuousOn_param_nonautFlowGlobal`), with cocycle (`ODE.nonautFlowGlobal_comp`),
   equilibrium (`ODE.nonautFlowGlobal_eq_const_of_eq_zero`), and integral
   (`ODE.nonautFlowGlobal_eq_integral`) laws.
2. Capped exit time (`ODE.blockExitTime`), strict isolating blocks
   (`ODE.IsParamStrictIsolatingBlock`), Ważewski return map (`ODE.wazewskiReturnMap`), joint
   continuity (`ODE.continuousOn_blockExitTime`, `ODE.continuousOn_wazewskiReturnMap`), and
   boundary non-fixity (`ODE.wazewskiReturnMap_ne_of_mem_frontier`).
3. Brouwer-degree shift (`ODE.brouwerDegree_continuousLinearEquiv_sub_ball`) and periodic-orbit
   homotopy theorem (`ODE.exists_periodicSol_in_open_of_isolatingBlock_homotopy`).
4. Active 2D planar hyperbolic isolating square (`ODE.exists_periodicSol_planarHyperbolicSquare`)
   and 1D constant-drift sharpness witnesses (`ODE.isParamStrictIsolatingBlock_constOne_Ioo`,
   `ODE.not_exists_periodicSol_constOne_Ioo`).

## Main declarations

- `ODE.continuousOn_param_nonautFlowGlobal`, `ODE.nonautFlowGlobal_comp`,
  `ODE.nonautFlowGlobal_eq_const_of_eq_zero`, `ODE.nonautFlowGlobal_eq_integral`
- `ODE.blockExitTime`, `ODE.blockExitTime_nonneg`, `ODE.blockExitTime_le`,
  `ODE.blockExitTime_of_nonpos`, `ODE.blockExitTime_lt_iff`, `ODE.blockExitTime_min`,
  `ODE.nonautFlowGlobal_mem_closure_of_lt_blockExitTime`,
  `ODE.nonautFlowGlobal_mem_closure_of_le_blockExitTime`
- `ODE.IsParamStrictIsolatingBlock`, `ODE.blockExitTime_eq_zero_of_mem_exit`,
  `ODE.blockExitTime_pos_of_notMem_exit`, `ODE.nonautFlowGlobal_blockExitTime_mem_exit`,
  `ODE.nonautFlowGlobal_mem_open_of_lt_blockExitTime`, `ODE.continuousOn_blockExitTime`
- `ODE.wazewskiReturnMap`, `ODE.wazewskiReturnMap_zero`, `ODE.continuousOn_wazewskiReturnMap`,
  `ODE.wazewskiReturnMap_ne_of_mem_frontier`, `ODE.brouwerDegree_continuousLinearEquiv_sub_ball`,
  `ODE.exists_periodicSol_in_open_of_isolatingBlock_homotopy`
- `ODE.exists_periodicSol_planarHyperbolicSquare`, `ODE.isParamStrictIsolatingBlock_constOne_Ioo`,
  `ODE.not_exists_periodicSol_constOne_Ioo`

## References

* Ivan Polekhin, *The Spherical Kapitza-Whitney Pendulum*, arXiv:2105.11980 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped NNReal

namespace ODE

/-! ### 1. Parametric Joint Continuity and Flow Properties of `ODE.nonautFlowGlobal` -/

section ParametricFlow

private lemma continuous_uncurry_of_mem {P E : Type*} [TopologicalSpace P] [TopologicalSpace E]
    {F : P → ℝ → E → E} {S : Set P}
    (hF : ContinuousOn (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) (S ×ˢ univ ×ˢ univ))
    {p : P} (hp : p ∈ S) : Continuous (uncurry (F p)) :=
  hF.comp_continuous (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
    fun _ ↦ ⟨hp, mem_univ _, mem_univ _⟩

private lemma gronwallBound_le_add_mul_exp {δ K ε x : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound δ K ε x ≤ (δ + ε * x) * Real.exp (K * x) := by
  have hs : gronwallBound δ K ε x = δ * Real.exp (K * x) + gronwallBound 0 K ε x := by
    unfold gronwallBound; split_ifs with h <;> [simp [h]; ring]
  rw [hs]; linarith [TauCeti.gronwallBound_zero_le_mul_exp hK hε (x := x)]

/-- Flow cocycle (groupoid) law for `ODE.nonautFlowGlobal` on a Banach space `E`. -/
theorem nonautFlowGlobal_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E} {L : ℝ} (hF_cont : Continuous (uncurry F))
    (hF_lip : ∀ t : ℝ, ∀ x y : E, ‖F t x - F t y‖ ≤ L * ‖x - y‖) (t₀ s t : ℝ) (x₀ : E) :
    nonautFlowGlobal F s (nonautFlowGlobal F t₀ x₀ s) t = nonautFlowGlobal F t₀ x₀ t :=
  (eq_nonautFlowGlobal_of_hasDerivAt hF_cont hF_lip (t₀ := s) rfl
    (fun τ ↦ hasDerivAt_nonautFlowGlobal hF_cont hF_lip t₀ x₀ τ) t).symm

/-- Equilibrium invariance for `ODE.nonautFlowGlobal`. -/
theorem nonautFlowGlobal_eq_const_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E} {L : ℝ} (hF_cont : Continuous (uncurry F))
    (hF_lip : ∀ t : ℝ, ∀ x y : E, ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    {x₀ : E} (h0 : ∀ t : ℝ, F t x₀ = 0) (t₀ t : ℝ) : nonautFlowGlobal F t₀ x₀ t = x₀ :=
  (eq_nonautFlowGlobal_of_hasDerivAt hF_cont hF_lip (γ := fun _ ↦ x₀) rfl
    (fun τ ↦ by rw [h0 τ]; exact hasDerivAt_const τ x₀) t).symm

/-- Integral characterization of `ODE.nonautFlowGlobal`. -/
theorem nonautFlowGlobal_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E} {L : ℝ} (hF_cont : Continuous (uncurry F))
    (hF_lip : ∀ t : ℝ, ∀ x y : E, ‖F t x - F t y‖ ≤ L * ‖x - y‖) (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    nonautFlowGlobal F t₀ x₀ t = x₀ + ∫ s in t₀..t, F s (nonautFlowGlobal F t₀ x₀ s) := by
  have hc : Continuous (nonautFlowGlobal F t₀ x₀) := continuous_iff_continuousAt.mpr fun s ↦
    (hasDerivAt_nonautFlowGlobal hF_cont hF_lip t₀ x₀ s).continuousAt
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_nonautFlowGlobal hF_cont hF_lip t₀ x₀ s)
    ((hF_cont.comp (continuous_id.prodMk hc)).intervalIntegrable t₀ t)
  rw [nonautFlowGlobal_init] at heq; rw [heq, add_sub_cancel]

private lemma exists_uniform_field_pert_bound {P E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] {F : P → ℝ → E → E} {S : Set P}
    (hF_cont : ContinuousOn (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) (S ×ˢ univ ×ˢ univ))
    {p₀ : P} (hp₀ : p₀ ∈ S) {φ₀ : ℝ → E} (hφ₀ : Continuous φ₀) {a b η : ℝ} (hη : 0 < η) :
    ∃ U ∈ 𝓝[S] p₀, U ⊆ S ∧ ∀ p ∈ U, ∀ r ∈ Icc a b, ‖F p r (φ₀ r) - F p₀ r (φ₀ r)‖ ≤ η := by
  have hFp₀ := continuous_uncurry_of_mem hF_cont hp₀
  have hG : ContinuousOn (fun q : P × ℝ ↦ F q.1 q.2 (φ₀ q.2)) (S ×ˢ univ) := hF_cont.comp
    (continuousOn_fst.prodMk (continuousOn_snd.prodMk
      (hφ₀.continuousOn.comp continuousOn_snd fun _ _ ↦ mem_univ _)))
    fun q hq ↦ ⟨hq.1, mem_univ _, mem_univ _⟩
  have hN : {q : P × ℝ | dist (F q.1 q.2 (φ₀ q.2)) (F p₀ q.2 (φ₀ q.2)) < η} ∈
      𝓝ˢ[S ×ˢ Icc a b] ({p₀} ×ˢ Icc a b) :=
    mem_nhdsSetWithin_iff_forall.mpr fun ⟨p, r⟩ ⟨hp, _⟩ ↦ by
      have hp_eq : p = p₀ := hp; rw [hp_eq]
      have hd : ContinuousWithinAt
          (fun q : P × ℝ ↦ dist (F q.1 q.2 (φ₀ q.2)) (F p₀ q.2 (φ₀ q.2))) (S ×ˢ univ) (p₀, r) :=
        (hG (p₀, r) ⟨hp₀, mem_univ _⟩).dist
          ((hFp₀.comp (continuous_id.prodMk hφ₀)).comp continuous_snd).continuousWithinAt
      exact nhdsWithin_mono (p₀, r) (prod_mono_right (subset_univ _))
        (hd.preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds (by simpa using hη)))
  obtain ⟨U, hU, hUN⟩ := generalized_tube_lemma_left isCompact_singleton isCompact_Icc hN
  rw [nhdsSetWithin_singleton] at hU
  exact ⟨S ∩ U, Filter.inter_mem self_mem_nhdsWithin hU, inter_subset_left,
    fun p hp r hr ↦ by rw [← dist_eq_norm]; exact (hUN (mk_mem_prod hp.2 hr)).le⟩

/-- **Parametric joint continuity of `ODE.nonautFlowGlobal`** on `S ×ˢ univ ×ˢ univ ×ˢ univ`. -/
theorem continuousOn_param_nonautFlowGlobal {P E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : P → ℝ → E → E} {S : Set P} {L : ℝ}
    (hF_cont : ContinuousOn (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) (S ×ˢ univ ×ˢ univ))
    (hF_lip : ∀ p ∈ S, ∀ t : ℝ, ∀ x y : E, ‖F p t x - F p t y‖ ≤ L * ‖x - y‖) :
    ContinuousOn (fun q : P × ℝ × E × ℝ ↦ nonautFlowGlobal (F q.1) q.2.1 q.2.2.1 q.2.2.2)
      (S ×ˢ univ ×ˢ univ ×ˢ univ) := by
  rintro ⟨p₀, t₀, x₀, t₁⟩ ⟨hp₀, -, -, -⟩; rw [Metric.continuousWithinAt_iff']; intro ε hε
  let φ₀ := nonautFlowGlobal (F p₀) t₀ x₀; let a := min t₀ t₁ - 1; let b := max t₀ t₁ + 1
  let K := max L 0; have hK : 0 ≤ K := le_max_right L 0
  have ht₀ : t₀ ∈ Ioo a b := ⟨by linarith [min_le_left t₀ t₁], by linarith [le_max_left t₀ t₁]⟩
  have ht₁ : t₁ ∈ Ioo a b := ⟨by linarith [min_le_right t₀ t₁], by linarith [le_max_right t₀ t₁]⟩
  have hab : 0 < b - a := by linarith [ht₀.1, ht₀.2]
  have hφ₀_d := hasDerivAt_nonautFlowGlobal (continuous_uncurry_of_mem hF_cont hp₀)
    (hF_lip p₀ hp₀) t₀ x₀
  have hφ₀_c : Continuous φ₀ := continuous_iff_continuousAt.mpr fun s ↦ (hφ₀_d s).continuousAt
  let C_exp := Real.exp (K * (b - a)); let δ := ε / (6 * C_exp)
  let η := ε / (6 * C_exp * (b - a))
  have hC_pos : 0 < C_exp := Real.exp_pos _; have hδ : 0 < δ := by positivity
  have hη : 0 < η := by positivity
  obtain ⟨U, hU, hUS, hF_pert⟩ :=
    exists_uniform_field_pert_bound hF_cont hp₀ hφ₀_c (a := a) (b := b) hη
  have hprod : U ×ˢ (Ioo a b ∩ φ₀ ⁻¹' Metric.ball (φ₀ t₀) δ) ×ˢ Metric.ball x₀ δ ×ˢ
      (Ioo a b ∩ φ₀ ⁻¹' Metric.ball (φ₀ t₁) (ε / 2)) ∈
      𝓝[S ×ˢ univ ×ˢ univ ×ˢ univ] (p₀, t₀, x₀, t₁) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_prod_eq, nhdsWithin_prod_eq,
      nhdsWithin_univ, nhdsWithin_univ, nhdsWithin_univ]
    exact Filter.prod_mem_prod hU (Filter.prod_mem_prod
      (Filter.inter_mem (isOpen_Ioo.mem_nhds ht₀) ((hφ₀_c.continuousAt (x := t₀)).preimage_mem_nhds
        (Metric.ball_mem_nhds (φ₀ t₀) hδ)))
      (Filter.prod_mem_prod (Metric.ball_mem_nhds x₀ hδ) (Filter.inter_mem (isOpen_Ioo.mem_nhds ht₁)
        ((hφ₀_c.continuousAt (x := t₁)).preimage_mem_nhds
          (Metric.ball_mem_nhds (φ₀ t₁) (half_pos hε))))))
  filter_upwards [hprod] with ⟨p, s₀, y, s₁⟩ ⟨hpU, hs₀, hy, hs₁⟩
  have hpS : p ∈ S := hUS hpU; let γ := nonautFlowGlobal (F p) s₀ y
  have hγ_d := hasDerivAt_nonautFlowGlobal (continuous_uncurry_of_mem hF_cont hpS)
    (hF_lip p hpS) s₀ y
  have hγ_c : Continuous γ := continuous_iff_continuousAt.mpr fun r ↦ (hγ_d r).continuousAt
  have hinit : ‖γ s₀ - φ₀ s₀‖ ≤ 2 * δ := by
    have h1 : ‖y - x₀‖ < δ := by simpa [dist_eq_norm] using hy
    have h2 : ‖x₀ - φ₀ s₀‖ < δ := by
      simpa [φ₀, nonautFlowGlobal_init, dist_comm, dist_eq_norm] using hs₀.2
    calc ‖γ s₀ - φ₀ s₀‖ = ‖(y - x₀) + (x₀ - φ₀ s₀)‖ := by simp [γ]
      _ ≤ ‖y - x₀‖ + ‖x₀ - φ₀ s₀‖ := norm_add_le _ _
      _ ≤ 2 * δ := by linarith
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := fun r ↦ γ r - φ₀ r)
    (f' := fun r ↦ F p r (γ r) - F p₀ r (φ₀ r)) (δ := 2 * δ) (K := K) (ε := η)
    (Ioo_subset_Icc_self hs₀.1) (hγ_c.sub hφ₀_c).continuousOn (fun r _ ↦ (hγ_d r).sub (hφ₀_d r))
    hinit (fun r hr ↦ by
      rw [← sub_add_sub_cancel (F p r (γ r)) (F p r (φ₀ r))]
      exact (norm_add_le _ _).trans (add_le_add ((hF_lip p hpS r (γ r) (φ₀ r)).trans
        (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _)))
        (hF_pert p hpU r (Ioo_subset_Icc_self hr)))) s₁ (Ioo_subset_Icc_self hs₁.1)
  have habs_le : |s₁ - s₀| ≤ b - a := by
    rw [abs_le]; constructor <;> linarith [hs₀.1.1, hs₀.1.2, hs₁.1.1, hs₁.1.2]
  have hgr_le : ‖γ s₁ - φ₀ s₁‖ ≤ ε / 2 :=
    (hgr.trans (gronwallBound_mono (by positivity) hη.le hK habs_le)).trans
      ((gronwallBound_le_add_mul_exp hK hη.le).trans_eq
        (by dsimp [C_exp, δ, η]; field_simp [hC_pos.ne', hab.ne']; ring))
  exact (dist_triangle (γ s₁) (φ₀ s₁) (φ₀ t₁)).trans_lt
    (by rw [dist_eq_norm]; linarith [Metric.mem_ball.mp hs₁.2])

end ParametricFlow

/-! ### 2. Isolating Blocks, Capped Exit Time, and Ważewski Return Map -/

section IsolatingBlockTheory

section ExitTimeBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Capped exit time** of `ODE.nonautFlowGlobal F 0 x` from `closure Ω` over horizon `T`. -/
noncomputable def blockExitTime (F : ℝ → E → E) (Ω : Set E) (T : ℝ) (x : E) : ℝ :=
  sInf ({T} ∪ {t ∈ Set.Icc 0 T | nonautFlowGlobal F 0 x t ∉ closure Ω})

/-- Definitional equality for `ODE.blockExitTime`. -/
theorem blockExitTime_def (F : ℝ → E → E) (Ω : Set E) (T : ℝ) (x : E) :
    blockExitTime F Ω T x =
      sInf ({T} ∪ {t ∈ Set.Icc 0 T | nonautFlowGlobal F 0 x t ∉ closure Ω}) := rfl

private lemma bddBelow_blockExitSet (F : ℝ → E → E) (Ω : Set E) (T : ℝ) (x : E) :
    BddBelow ({T} ∪ {t ∈ Set.Icc 0 T | nonautFlowGlobal F 0 x t ∉ closure Ω}) :=
  ⟨min 0 T, fun _ ht ↦ ht.elim (fun h ↦ h ▸ min_le_right 0 T) fun h ↦ (min_le_left 0 T).trans h.1.1⟩

/-- Upper bound `ODE.blockExitTime F Ω T x ≤ T`. -/
theorem blockExitTime_le (F : ℝ → E → E) (Ω : Set E) (T : ℝ) (x : E) :
    blockExitTime F Ω T x ≤ T := csInf_le (bddBelow_blockExitSet F Ω T x) (Or.inl rfl)

/-- Nonnegativity `0 ≤ ODE.blockExitTime F Ω T x` when `0 ≤ T`. -/
theorem blockExitTime_nonneg (F : ℝ → E → E) (Ω : Set E) {T : ℝ} (hT : 0 ≤ T) (x : E) :
    0 ≤ blockExitTime F Ω T x :=
  le_csInf ⟨T, Or.inl rfl⟩ fun _ ht ↦ ht.elim (fun h ↦ h ▸ hT) fun h ↦ h.1.1

/-- For `T ≤ 0`, `ODE.blockExitTime F Ω T x = T`. -/
theorem blockExitTime_of_nonpos (F : ℝ → E → E) (Ω : Set E) {T : ℝ} (hT : T ≤ 0) (x : E) :
    blockExitTime F Ω T x = T :=
  le_antisymm (blockExitTime_le F Ω T x) (le_csInf ⟨T, Or.inl rfl⟩ fun _ ht ↦
    ht.elim (fun h ↦ h ▸ le_rfl) fun h ↦ by linarith [h.1.1, h.1.2])

/-- Characterization of `ODE.blockExitTime F Ω T x < s` for `s ≤ T`. -/
theorem blockExitTime_lt_iff (F : ℝ → E → E) (Ω : Set E) {T s : ℝ} (hsT : s ≤ T) (x : E) :
    blockExitTime F Ω T x < s ↔ ∃ t ∈ Set.Ico 0 s, nonautFlowGlobal F 0 x t ∉ closure Ω := by
  rw [blockExitTime_def, csInf_lt_iff (bddBelow_blockExitSet F Ω T x) ⟨T, Or.inl rfl⟩]
  exact ⟨fun ⟨t, ht, hts⟩ ↦ ht.elim (fun h ↦ absurd (h ▸ hts) (not_lt_of_ge hsT))
      fun ⟨⟨ht0, _⟩, hnot⟩ ↦ ⟨t, ⟨ht0, hts⟩, hnot⟩,
    fun ⟨t, ⟨ht0, hts⟩, hnot⟩ ↦ ⟨t, Or.inr ⟨⟨ht0, hts.le.trans hsT⟩, hnot⟩, hts⟩⟩

/-- Before `ODE.blockExitTime F Ω T x`, the flow stays inside `closure Ω`. -/
theorem nonautFlowGlobal_mem_closure_of_lt_blockExitTime {F : ℝ → E → E} {Ω : Set E} {T t : ℝ}
    {x : E} (ht0 : 0 ≤ t) (ht : t < blockExitTime F Ω T x) :
    nonautFlowGlobal F 0 x t ∈ closure Ω := by
  by_contra hnot
  exact ht.not_ge (csInf_le (bddBelow_blockExitSet F Ω T x)
    (Or.inr ⟨⟨ht0, ht.le.trans (blockExitTime_le F Ω T x)⟩, hnot⟩))

/-- On `Icc 0 (blockExitTime F Ω T x)`, a globally Lipschitz continuous flow starting in
`closure Ω` remains in `closure Ω`. -/
theorem nonautFlowGlobal_mem_closure_of_le_blockExitTime [CompleteSpace E] {F : ℝ → E → E}
    {L : ℝ} (hF_cont : Continuous (uncurry F))
    (hF_lip : ∀ t : ℝ, ∀ x y : E, ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    {Ω : Set E} {T : ℝ} {x : E} (hx : x ∈ closure Ω) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (blockExitTime F Ω T x)) :
    nonautFlowGlobal F 0 x t ∈ closure Ω := by
  rcases ht.2.eq_or_lt with rfl | ht_lt
  · rcases ht.1.eq_or_lt with h0 | hpos
    · simpa [← h0] using hx
    · have hc : Continuous (nonautFlowGlobal F 0 x) := continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_nonautFlowGlobal hF_cont hF_lip 0 x s).continuousAt
      exact (closure_minimal (fun s (hs : s ∈ Ico 0 (blockExitTime F Ω T x)) ↦
        nonautFlowGlobal_mem_closure_of_lt_blockExitTime hs.1 hs.2)
        (isClosed_closure.preimage hc))
        (by rw [closure_Ico hpos.ne]; exact right_mem_Icc.mpr hpos.le)
  · exact nonautFlowGlobal_mem_closure_of_lt_blockExitTime ht.1 ht_lt

/-- Capping property: `blockExitTime F Ω s x = min s (blockExitTime F Ω T x)` for `s ≤ T`. -/
theorem blockExitTime_min (F : ℝ → E → E) (Ω : Set E) {T s : ℝ} (hsT : s ≤ T) (x : E) :
    blockExitTime F Ω s x = min s (blockExitTime F Ω T x) :=
  le_antisymm (le_min (blockExitTime_le F Ω s x) (le_csInf ⟨T, Or.inl rfl⟩ fun t ht ↦
    ht.elim (fun h ↦ h ▸ (blockExitTime_le F Ω s x).trans hsT) fun ⟨⟨ht0, _⟩, hnot⟩ ↦
      if hts : t ≤ s then csInf_le (bddBelow_blockExitSet F Ω s x) (Or.inr ⟨⟨ht0, hts⟩, hnot⟩)
      else (blockExitTime_le F Ω s x).trans (le_of_not_ge hts)))
    (le_csInf ⟨s, Or.inl rfl⟩ fun _ ht ↦ ht.elim (fun h ↦ h ▸ min_le_left _ _)
      fun ⟨⟨ht0, hts⟩, hnot⟩ ↦ min_le_of_right_le
        (csInf_le (bddBelow_blockExitSet F Ω T x) (Or.inr ⟨⟨ht0, hts.trans hsT⟩, hnot⟩)))

end ExitTimeBasic

section IsolatingBlockPred

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Parametric strict isolating block**: `F : P → ℝ → E → E` over `S : Set P` admits
`(Ω, M_exit)` as a strict isolating block if `Ω` is open and bounded, `M_exit ⊆ frontier Ω` is
closed, points on `M_exit` exit `closure Ω` immediately forward, trajectories staying in
`closure Ω` on `[0, t]` (`t > 0`) avoid `frontier Ω \ M_exit` at `t`, and points in
`closure Ω \ M_exit` have uniform local trapping over parameters near `p₀ ∈ S`. -/
def IsParamStrictIsolatingBlock (F : P → ℝ → E → E) (S : Set P) (Ω M_exit : Set E) : Prop :=
  (IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsClosed M_exit ∧ M_exit ⊆ frontier Ω) ∧
  (∀ p ∈ S, ∀ x ∈ M_exit, ∀ t₀ : ℝ, ∃ ε > 0,
    ∀ s ∈ Set.Ioo 0 ε, nonautFlowGlobal (F p) t₀ x (t₀ + s) ∉ closure Ω) ∧
  (∀ p ∈ S, ∀ x ∈ closure Ω, ∀ t > 0,
    (∀ s ∈ Set.Icc 0 t, nonautFlowGlobal (F p) 0 x s ∈ closure Ω) →
      nonautFlowGlobal (F p) 0 x t ∉ frontier Ω \ M_exit) ∧
  (∀ p₀ ∈ S, ∀ x₀ ∈ closure Ω \ M_exit, ∃ U ∈ 𝓝[S] p₀, ∃ δ₀ > 0, ∃ ε₀ > 0,
    ∀ p ∈ U, ∀ y ∈ closure Ω, dist y x₀ < δ₀ →
      ∀ s ∈ Set.Icc 0 ε₀, nonautFlowGlobal (F p) 0 y s ∈ closure Ω)

/-- Definitional equality for `ODE.IsParamStrictIsolatingBlock`. -/
theorem isParamStrictIsolatingBlock_def (F : P → ℝ → E → E) (S : Set P) (Ω M_exit : Set E) :
    IsParamStrictIsolatingBlock F S Ω M_exit =
      ((IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsClosed M_exit ∧ M_exit ⊆ frontier Ω) ∧
       (∀ p ∈ S, ∀ x ∈ M_exit, ∀ t₀ : ℝ, ∃ ε > 0,
         ∀ s ∈ Set.Ioo 0 ε, nonautFlowGlobal (F p) t₀ x (t₀ + s) ∉ closure Ω) ∧
       (∀ p ∈ S, ∀ x ∈ closure Ω, ∀ t > 0,
         (∀ s ∈ Set.Icc 0 t, nonautFlowGlobal (F p) 0 x s ∈ closure Ω) →
           nonautFlowGlobal (F p) 0 x t ∉ frontier Ω \ M_exit) ∧
       (∀ p₀ ∈ S, ∀ x₀ ∈ closure Ω \ M_exit, ∃ U ∈ 𝓝[S] p₀, ∃ δ₀ > 0, ∃ ε₀ > 0,
         ∀ p ∈ U, ∀ y ∈ closure Ω, dist y x₀ < δ₀ →
           ∀ s ∈ Set.Icc 0 ε₀, nonautFlowGlobal (F p) 0 y s ∈ closure Ω)) := rfl

@[simp, grind =]
theorem isParamStrictIsolatingBlock_iff {F : P → ℝ → E → E} {S : Set P} {Ω M_exit : Set E} :
    IsParamStrictIsolatingBlock F S Ω M_exit ↔
      (IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsClosed M_exit ∧ M_exit ⊆ frontier Ω) ∧
      (∀ p ∈ S, ∀ x ∈ M_exit, ∀ t₀ : ℝ, ∃ ε > 0,
        ∀ s ∈ Set.Ioo 0 ε, nonautFlowGlobal (F p) t₀ x (t₀ + s) ∉ closure Ω) ∧
      (∀ p ∈ S, ∀ x ∈ closure Ω, ∀ t > 0,
        (∀ s ∈ Set.Icc 0 t, nonautFlowGlobal (F p) 0 x s ∈ closure Ω) →
          nonautFlowGlobal (F p) 0 x t ∉ frontier Ω \ M_exit) ∧
      (∀ p₀ ∈ S, ∀ x₀ ∈ closure Ω \ M_exit, ∃ U ∈ 𝓝[S] p₀, ∃ δ₀ > 0, ∃ ε₀ > 0,
        ∀ p ∈ U, ∀ y ∈ closure Ω, dist y x₀ < δ₀ →
          ∀ s ∈ Set.Icc 0 ε₀, nonautFlowGlobal (F p) 0 y s ∈ closure Ω) := Iff.rfl

section Projections
variable {F : P → ℝ → E → E} {S : Set P} {Ω M_exit : Set E}
/-- Openness of `Ω`. -/
theorem IsParamStrictIsolatingBlock.isOpen (h : IsParamStrictIsolatingBlock F S Ω M_exit) :
    IsOpen Ω := h.1.1

/-- Boundedness of `Ω`. -/
theorem IsParamStrictIsolatingBlock.isBounded (h : IsParamStrictIsolatingBlock F S Ω M_exit) :
    Bornology.IsBounded Ω := h.1.2.1

/-- Closedness of `M_exit`. -/
theorem IsParamStrictIsolatingBlock.isClosed_exit (h : IsParamStrictIsolatingBlock F S Ω M_exit) :
    IsClosed M_exit := h.1.2.2.1

/-- Inclusion `M_exit ⊆ frontier Ω`. -/
theorem IsParamStrictIsolatingBlock.exit_subset_frontier
    (h : IsParamStrictIsolatingBlock F S Ω M_exit) : M_exit ⊆ frontier Ω := h.1.2.2.2

/-- Strict forward egress on `M_exit`. -/
theorem IsParamStrictIsolatingBlock.strict_egress (h : IsParamStrictIsolatingBlock F S Ω M_exit)
    {p : P} (hp : p ∈ S) {x : E} (hx : x ∈ M_exit) (t₀ : ℝ) :
    ∃ ε > 0, ∀ s ∈ Set.Ioo 0 ε, nonautFlowGlobal (F p) t₀ x (t₀ + s) ∉ closure Ω :=
  h.2.1 p hp x hx t₀

/-- Backward non-tangency on `frontier Ω \ M_exit`. -/
theorem IsParamStrictIsolatingBlock.backward_nonTangency
    (h : IsParamStrictIsolatingBlock F S Ω M_exit) {p : P} (hp : p ∈ S) {x : E} (hx : x ∈ closure Ω)
    {t : ℝ} (ht : 0 < t) (hstay : ∀ s ∈ Set.Icc 0 t, nonautFlowGlobal (F p) 0 x s ∈ closure Ω) :
    nonautFlowGlobal (F p) 0 x t ∉ frontier Ω \ M_exit := h.2.2.1 p hp x hx t ht hstay

/-- Initial ingress stability on `closure Ω \ M_exit`. -/
theorem IsParamStrictIsolatingBlock.ingress_stability
    (h : IsParamStrictIsolatingBlock F S Ω M_exit) {p₀ : P} (hp₀ : p₀ ∈ S)
    {x₀ : E} (hx₀ : x₀ ∈ closure Ω \ M_exit) :
    ∃ U ∈ 𝓝[S] p₀, ∃ δ₀ > 0, ∃ ε₀ > 0, ∀ p ∈ U, ∀ y ∈ closure Ω, dist y x₀ < δ₀ →
      ∀ s ∈ Set.Icc 0 ε₀, nonautFlowGlobal (F p) 0 y s ∈ closure Ω := h.2.2.2 p₀ hp₀ x₀ hx₀
end Projections

end IsolatingBlockPred

section ExitTimeAndReturnMap

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Points on `M_exit` have zero exit time (`0 ≤ T`). -/
theorem blockExitTime_eq_zero_of_mem_exit {F : P → ℝ → E → E} {S : Set P} {Ω M_exit : Set E}
    (hblock : IsParamStrictIsolatingBlock F S Ω M_exit) {p : P} (hp : p ∈ S) {x : E}
    (hx : x ∈ M_exit) {T : ℝ} (hT : 0 ≤ T) : blockExitTime (F p) Ω T x = 0 := by
  refine le_antisymm ?_ (blockExitTime_nonneg (F p) Ω hT x)
  rcases hT.eq_or_lt with rfl | hTpos
  · exact blockExitTime_le _ _ _ _
  · obtain ⟨ε, hε, hnot⟩ := hblock.strict_egress hp hx 0
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let s := min (ε / 2) (min (δ / 2) T)
    have hs : 0 < s := lt_min (half_pos hε) (lt_min (half_pos hδ) hTpos)
    exact (csInf_le (bddBelow_blockExitSet (F p) Ω T x) (Or.inr ⟨⟨hs.le,
      (min_le_right _ _).trans (min_le_right _ _)⟩, by
        simpa using hnot s ⟨hs, (min_le_left _ _).trans_lt (half_lt_self hε)⟩⟩)).trans
      (by linarith [min_le_right (ε / 2) (min (δ / 2) T), min_le_left (δ / 2) T])

/-- Points in `closure Ω \ M_exit` have strictly positive exit time (`0 < T`). -/
theorem blockExitTime_pos_of_notMem_exit {F : P → ℝ → E → E} {S : Set P} {Ω M_exit : Set E}
    (hblock : IsParamStrictIsolatingBlock F S Ω M_exit) {p : P} (hp : p ∈ S) {x : E}
    (hx : x ∈ closure Ω \ M_exit) {T : ℝ} (hT : 0 < T) : 0 < blockExitTime (F p) Ω T x := by
  obtain ⟨U, hU, _, _, ε₀, hε₀, hstay⟩ := hblock.ingress_stability hp hx
  refine lt_of_lt_of_le (lt_min hε₀ hT) ?_; by_contra hlt
  obtain ⟨s, hs, hnot⟩ := (blockExitTime_lt_iff (F p) Ω (min_le_right ε₀ T) x).mp (not_le.mp hlt)
  exact hnot (hstay p (mem_of_mem_nhdsWithin hp hU) x hx.1 (by simpa) s
    ⟨hs.1, hs.2.le.trans (min_le_left ε₀ T)⟩)

/-- **Ważewski return map** capped at horizon `T`. -/
noncomputable def wazewskiReturnMap (F : ℝ → E → E) (Ω : Set E) (push : ℝ → E → E)
    (T s : ℝ) (x : E) : E :=
  push (s - min s (blockExitTime F Ω T x)) (nonautFlowGlobal F 0 x (min s (blockExitTime F Ω T x)))

/-- Definitional equality for `ODE.wazewskiReturnMap`. -/
theorem wazewskiReturnMap_def (F : ℝ → E → E) (Ω : Set E) (push : ℝ → E → E) (T s : ℝ) (x : E) :
    wazewskiReturnMap F Ω push T s x =
      push (s - min s (blockExitTime F Ω T x))
        (nonautFlowGlobal F 0 x (min s (blockExitTime F Ω T x))) := rfl

/-- At `s = 0` (`0 ≤ T`), `ODE.wazewskiReturnMap` equals `id` when `push 0 = id`. -/
@[simp, grind =]
theorem wazewskiReturnMap_zero (F : ℝ → E → E) (Ω : Set E) {push : ℝ → E → E}
    (hpush0 : push 0 = id) {T : ℝ} (hT : 0 ≤ T) (x : E) :
    wazewskiReturnMap F Ω push T 0 x = x := by
  simp [wazewskiReturnMap_def, min_eq_left (blockExitTime_nonneg F Ω hT x), hpush0]

section CompleteSpaceExit

variable [CompleteSpace E] {F : P → ℝ → E → E} {S : Set P} {L : ℝ}
  (hF_cont : ContinuousOn (fun q : P × ℝ × E ↦ F q.1 q.2.1 q.2.2) (S ×ˢ univ ×ˢ univ))
  (hF_lip : ∀ p ∈ S, ∀ t : ℝ, ∀ x y : E, ‖F p t x - F p t y‖ ≤ L * ‖x - y‖)
  {Ω M_exit : Set E} (hblock : IsParamStrictIsolatingBlock F S Ω M_exit)
include hF_cont hF_lip hblock

/-- When `blockExitTime (F p) Ω T x < T` for `x ∈ closure Ω`, the flow at the exit time lies in
`M_exit`. -/
theorem nonautFlowGlobal_blockExitTime_mem_exit {p : P} (hp : p ∈ S) {x : E} (hx : x ∈ closure Ω)
    {T : ℝ} (hlt : blockExitTime (F p) Ω T x < T) :
    nonautFlowGlobal (F p) 0 x (blockExitTime (F p) Ω T x) ∈ M_exit := by
  have hT_pos : 0 < T := by
    by_contra hT; rw [blockExitTime_of_nonpos (F p) Ω (not_lt.mp hT) x] at hlt
    exact lt_irrefl T hlt
  by_cases hx_exit : x ∈ M_exit
  · simpa [blockExitTime_eq_zero_of_mem_exit hblock hp hx_exit hT_pos.le] using hx_exit
  · set τ := blockExitTime (F p) Ω T x
    have hτ_pos := blockExitTime_pos_of_notMem_exit hblock hp ⟨hx, hx_exit⟩ hT_pos
    have hFp := continuous_uncurry_of_mem hF_cont hp
    have hstay : ∀ s ∈ Icc 0 τ, nonautFlowGlobal (F p) 0 x s ∈ closure Ω := fun s hs ↦
      nonautFlowGlobal_mem_closure_of_le_blockExitTime hFp (hF_lip p hp) hx hs
    have hy_not_open : nonautFlowGlobal (F p) 0 x τ ∉ Ω := fun hy_open ↦ by
      have hc : Continuous (nonautFlowGlobal (F p) 0 x) := continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_nonautFlowGlobal hFp (hF_lip p hp) 0 x s).continuousAt
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hblock.isOpen.preimage hc) τ hy_open
      obtain ⟨s, hs, hnot⟩ := (blockExitTime_lt_iff (F p) Ω (min_le_right (τ + δ / 2) T) x).mp
        (lt_min (lt_add_of_pos_right τ (half_pos hδ)) hlt)
      have h1 : τ ≤ s := by
        by_contra hlt_s
        exact hnot (nonautFlowGlobal_mem_closure_of_lt_blockExitTime hs.1 (not_le.mp hlt_s))
      have h2 : s < τ + δ :=
        (hs.2.trans_le (min_le_left _ _)).trans (add_lt_add_of_le_of_lt le_rfl (half_lt_self hδ))
      exact hnot (subset_closure (hball (Metric.mem_ball.mpr
        (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith only [h1, hδ], by linarith only [h2]⟩))))
    by_contra hnot_exit
    exact hblock.backward_nonTangency hp hx hτ_pos hstay
      ⟨⟨hstay τ ⟨hτ_pos.le, le_rfl⟩, hblock.isOpen.interior_eq.symm ▸ hy_not_open⟩, hnot_exit⟩

/-- Strictly before `ODE.blockExitTime (F p) Ω T x` (`0 < t < τ`), the flow lies in `Ω`. -/
theorem nonautFlowGlobal_mem_open_of_lt_blockExitTime {p : P} (hp : p ∈ S) {x : E}
    (hx : x ∈ closure Ω) {T t : ℝ} (ht_pos : 0 < t) (ht_lt : t < blockExitTime (F p) Ω T x) :
    nonautFlowGlobal (F p) 0 x t ∈ Ω := by
  have hFp := continuous_uncurry_of_mem hF_cont hp
  have hstay : ∀ s ∈ Icc 0 t, nonautFlowGlobal (F p) 0 x s ∈ closure Ω := fun s hs ↦
    nonautFlowGlobal_mem_closure_of_lt_blockExitTime hs.1 (hs.2.trans_lt ht_lt)
  have hy_not_exit : nonautFlowGlobal (F p) 0 x t ∉ M_exit := fun hmem ↦ by
    obtain ⟨ε, hε, hnot⟩ := hblock.strict_egress hp hmem t
    let s := min (ε / 2) ((blockExitTime (F p) Ω T x - t) / 2)
    have hs : 0 < s := lt_min (half_pos hε) (half_pos (sub_pos.mpr ht_lt))
    have hout : nonautFlowGlobal (F p) 0 x (t + s) ∉ closure Ω := by
      rw [← nonautFlowGlobal_comp hFp (hF_lip p hp) 0 t (t + s) x]
      exact hnot s ⟨hs, (min_le_left _ _).trans_lt (half_lt_self hε)⟩
    exact hout (nonautFlowGlobal_mem_closure_of_lt_blockExitTime (add_nonneg ht_pos.le hs.le)
      ((add_le_add le_rfl (min_le_right _ _)).trans_lt
        ((add_lt_add_of_le_of_lt le_rfl (half_lt_self (sub_pos.mpr ht_lt))).trans_eq
          (add_sub_cancel _ _))))
  by_contra hnot_Ω
  exact hblock.backward_nonTangency hp hx ht_pos hstay
    ⟨⟨hstay t ⟨ht_pos.le, le_rfl⟩, hblock.isOpen.interior_eq.symm ▸ hnot_Ω⟩, hy_not_exit⟩

private lemma le_blockExitTime_of_wazewskiReturnMap_eq {push : ℝ → E → E}
    (hpush_out : ∀ r > 0, ∀ y ∈ M_exit, push r y ∉ closure Ω)
    {p : P} (hp : p ∈ S) {T s : ℝ} (hsT : s ≤ T) {x : E} (hx : x ∈ closure Ω)
    (hfix : wazewskiReturnMap (F p) Ω push T s x = x) : s ≤ blockExitTime (F p) Ω T x := by
  by_contra hlt; have hτ := not_le.mp hlt
  have hout := hpush_out (s - blockExitTime (F p) Ω T x) (sub_pos.mpr hτ) _
    (nonautFlowGlobal_blockExitTime_mem_exit hF_cont hF_lip hblock hp hx (hτ.trans_le hsT))
  rw [wazewskiReturnMap_def, min_eq_right hτ.le] at hfix; exact hout (hfix.symm ▸ hx)

private lemma blockExitTime_upper_nhds {T : ℝ} (hT : 0 < T) {p₀ : P} (hp₀ : p₀ ∈ S) {x₀ : E}
    (hx₀ : x₀ ∈ closure Ω) {ε : ℝ} (hε : 0 < ε) :
    {q : P × E | blockExitTime (F q.1) Ω T q.2 < blockExitTime (F p₀) Ω T x₀ + ε} ∈
      𝓝[S ×ˢ closure Ω] (p₀, x₀) := by
  let τ₀ := blockExitTime (F p₀) Ω T x₀
  by_cases hT_lt : T < τ₀ + ε
  · exact Filter.eventually_of_mem self_mem_nhdsWithin fun q _ ↦
      (blockExitTime_le (F q.1) Ω T q.2).trans_lt hT_lt
  · have hτ₀_lt_T : τ₀ < T := by dsimp [τ₀] at hT_lt ⊢; linarith
    obtain ⟨ε₁, hε₁, hnot⟩ := hblock.strict_egress hp₀
      (nonautFlowGlobal_blockExitTime_mem_exit hF_cont hF_lip hblock hp₀ hx₀ hτ₀_lt_T) τ₀
    let s₁ := min (ε / 2) (ε₁ / 2); have hs₁ : 0 < s₁ := lt_min (half_pos hε) (half_pos hε₁)
    have htStar : τ₀ + s₁ < τ₀ + ε := by dsimp [s₁]; linarith [min_le_left (ε / 2) (ε₁ / 2)]
    have hnot₀ : nonautFlowGlobal (F p₀) 0 x₀ (τ₀ + s₁) ∉ closure Ω := by
      rw [← nonautFlowGlobal_comp (continuous_uncurry_of_mem hF_cont hp₀) (hF_lip p₀ hp₀)
        0 τ₀ (τ₀ + s₁) x₀]
      exact hnot s₁ ⟨hs₁, (min_le_right _ _).trans_lt (half_lt_self hε₁)⟩
    have hcont : ContinuousOn (fun q : P × E ↦ nonautFlowGlobal (F q.1) 0 q.2 (τ₀ + s₁))
        (S ×ˢ closure Ω) := (continuousOn_param_nonautFlowGlobal hF_cont hF_lip).comp
      (continuous_fst.prodMk (continuous_const.prodMk
        (continuous_snd.prodMk continuous_const))).continuousOn
      fun q hq ↦ ⟨hq.1, mem_univ _, mem_univ _, mem_univ _⟩
    filter_upwards [(hcont (p₀, x₀) ⟨hp₀, hx₀⟩).preimage_mem_nhdsWithin
      (isClosed_closure.isOpen_compl.mem_nhds hnot₀)] with q hq
    exact (csInf_le (bddBelow_blockExitSet (F q.1) Ω T q.2)
      (Or.inr ⟨⟨(blockExitTime_nonneg (F p₀) Ω hT.le x₀).trans (by linarith),
        htStar.le.trans (not_lt.mp hT_lt)⟩, hq⟩)).trans_lt htStar

private lemma blockExitTime_lower_nhds {T : ℝ} (hT : 0 < T) {p₀ : P} (hp₀ : p₀ ∈ S) {x₀ : E}
    (hx₀ : x₀ ∈ closure Ω) {ε : ℝ} (hε : 0 < ε) :
    {q : P × E | blockExitTime (F p₀) Ω T x₀ - ε < blockExitTime (F q.1) Ω T q.2} ∈
      𝓝[S ×ˢ closure Ω] (p₀, x₀) := by
  let τ₀ := blockExitTime (F p₀) Ω T x₀
  by_cases hτ₀_lt_ε : τ₀ - ε < 0
  · exact Filter.eventually_of_mem self_mem_nhdsWithin fun q _ ↦
      hτ₀_lt_ε.trans_le (blockExitTime_nonneg (F q.1) Ω hT.le q.2)
  · let t₁ := τ₀ - ε / 2
    have ht₁_pos : 0 < t₁ := by dsimp [t₁]; linarith
    have ht₁_lt_τ₀ : t₁ < τ₀ := by dsimp [t₁]; linarith
    have ht₁_le_T : t₁ ≤ T := ht₁_lt_τ₀.le.trans (blockExitTime_le (F p₀) Ω T x₀)
    have hx₀_nexit : x₀ ∉ M_exit := fun hmem ↦ by
      have h0 := blockExitTime_eq_zero_of_mem_exit hblock hp₀ hmem hT.le
      change τ₀ = 0 at h0; linarith
    obtain ⟨U, hU, δ₀, hδ₀, ε₀, hε₀, hstay⟩ := hblock.ingress_stability hp₀ ⟨hx₀, hx₀_nexit⟩
    let t_a := min (ε₀ / 2) (t₁ / 2)
    have ht_a : 0 < t_a := lt_min (half_pos hε₀) (half_pos ht₁_pos)
    have hflow : ContinuousOn
        (fun w : (P × E) × ℝ ↦ nonautFlowGlobal (F w.1.1) 0 w.1.2 w.2)
        ((S ×ˢ closure Ω) ×ˢ Icc t_a t₁) :=
      (continuousOn_param_nonautFlowGlobal hF_cont hF_lip).comp
        (((continuous_fst.comp continuous_fst).prodMk (continuous_const.prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).continuousOn)
        fun w hw ↦ ⟨hw.1.1, mem_univ _, mem_univ _, mem_univ _⟩
    have hN : {w : (P × E) × ℝ | nonautFlowGlobal (F w.1.1) 0 w.1.2 w.2 ∈ Ω} ∈
        𝓝ˢ[(S ×ˢ closure Ω) ×ˢ Icc t_a t₁] ({(p₀, x₀)} ×ˢ Icc t_a t₁) :=
      mem_nhdsSetWithin_iff_forall.mpr fun ⟨q, t⟩ ⟨hq, ht⟩ ↦ by
        obtain rfl : q = (p₀, x₀) := hq
        exact (hflow ((p₀, x₀), t) ⟨⟨hp₀, hx₀⟩, ht⟩).preimage_mem_nhdsWithin
          (hblock.isOpen.mem_nhds (nonautFlowGlobal_mem_open_of_lt_blockExitTime hF_cont hF_lip
            hblock hp₀ hx₀ (ht_a.trans_le ht.1) (ht.2.trans_lt ht₁_lt_τ₀)))
    obtain ⟨W, hW, hWN⟩ := generalized_tube_lemma_left isCompact_singleton isCompact_Icc hN
    rw [nhdsSetWithin_singleton] at hW
    have hprod : (U ×ˢ Metric.ball x₀ δ₀) ∩ W ∈ 𝓝[S ×ˢ closure Ω] (p₀, x₀) := by
      refine Filter.inter_mem ?_ hW; rw [nhdsWithin_prod_eq]
      exact Filter.prod_mem_prod hU (nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hδ₀))
    filter_upwards [Filter.inter_mem self_mem_nhdsWithin hprod] with
      ⟨p, y⟩ ⟨⟨_, hy_cl⟩, ⟨hpU, hy_ball⟩, hyW⟩
    have hstay_t₁ : ∀ s ∈ Icc 0 t₁, nonautFlowGlobal (F p) 0 y s ∈ closure Ω := fun s hs ↦
      if hs_le : s ≤ t_a then hstay p hpU y hy_cl (Metric.mem_ball.mp hy_ball) s
        ⟨hs.1, hs_le.trans ((min_le_left (ε₀ / 2) (t₁ / 2)).trans (half_le_self hε₀.le))⟩
      else subset_closure (hWN (mk_mem_prod hyW ⟨(not_le.mp hs_le).le, hs.2⟩))
    have ht₁_le : t₁ ≤ blockExitTime (F p) Ω T y := by
      by_contra hlt_y
      obtain ⟨s, hs, hnot⟩ := (blockExitTime_lt_iff (F p) Ω ht₁_le_T y).mp (not_le.mp hlt_y)
      exact hnot (hstay_t₁ s (Ico_subset_Icc_self hs))
    dsimp [t₁] at ht₁_le; linarith

/-- **Joint continuity of `ODE.blockExitTime`** on `S ×ˢ closure Ω`. -/
theorem continuousOn_blockExitTime (T : ℝ) :
    ContinuousOn (fun q : P × E ↦ blockExitTime (F q.1) Ω T q.2) (S ×ˢ closure Ω) := by
  by_cases hT : 0 < T
  · rintro ⟨p₀, x₀⟩ ⟨hp₀, hx₀⟩; rw [Metric.continuousWithinAt_iff']; intro ε hε
    filter_upwards [blockExitTime_upper_nhds hF_cont hF_lip hblock hT hp₀ hx₀ hε,
      blockExitTime_lower_nhds hF_cont hF_lip hblock hT hp₀ hx₀ hε] with q h1 h2
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  · exact continuousOn_const.congr fun q _ ↦ blockExitTime_of_nonpos (F q.1) Ω (not_lt.mp hT) q.2

/-- **Joint continuity of `ODE.wazewskiReturnMap`** on `S ×ˢ Set.Icc 0 T ×ˢ closure Ω`. -/
theorem continuousOn_wazewskiReturnMap {push : ℝ → E → E}
    (hpush : ContinuousOn (uncurry push) (Ici 0 ×ˢ closure Ω)) (T : ℝ) :
    ContinuousOn (fun q : P × ℝ × E ↦ wazewskiReturnMap (F q.1) Ω push T q.2.1 q.2.2)
      (S ×ˢ Icc 0 T ×ˢ closure Ω) := by
  let τ : P × ℝ × E → ℝ := fun q ↦ min q.2.1 (blockExitTime (F q.1) Ω T q.2.2)
  have hproj : ContinuousOn (fun q : P × ℝ × E ↦ (q.1, q.2.2)) (S ×ˢ Icc 0 T ×ˢ closure Ω) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
  have hτ_cont : ContinuousOn τ (S ×ˢ Icc 0 T ×ˢ closure Ω) :=
    (continuous_fst.min continuous_snd).comp_continuousOn
      ((continuous_fst.comp continuous_snd).continuousOn.prodMk
        ((continuousOn_blockExitTime hF_cont hF_lip hblock T).comp hproj fun _ hq ↦ ⟨hq.1, hq.2.2⟩))
  have hflow_cont : ContinuousOn (fun q : P × ℝ × E ↦ nonautFlowGlobal (F q.1) 0 q.2.2 (τ q))
      (S ×ˢ Icc 0 T ×ˢ closure Ω) := (continuousOn_param_nonautFlowGlobal hF_cont hF_lip).comp
    (continuousOn_fst.prodMk (continuousOn_const.prodMk
      ((continuous_snd.comp continuous_snd).continuousOn.prodMk hτ_cont)))
    fun q hq ↦ ⟨hq.1, mem_univ _, mem_univ _, mem_univ _⟩
  refine hpush.comp (((continuous_fst.comp continuous_snd).continuousOn.sub hτ_cont).prodMk
    hflow_cont) fun ⟨p, s, x⟩ ⟨hp, hs, hx⟩ ↦ ⟨sub_nonneg.mpr (min_le_left _ _),
      nonautFlowGlobal_mem_closure_of_le_blockExitTime (continuous_uncurry_of_mem hF_cont hp)
        (hF_lip p hp) hx ⟨le_min hs.1 (blockExitTime_nonneg (F p) Ω (hs.1.trans hs.2) x),
          min_le_right _ _⟩⟩

/-- **Boundary non-fixity of `ODE.wazewskiReturnMap`** for `p ∈ S`, `s ∈ Ioc 0 T`,
and `x ∈ frontier Ω`. -/
theorem wazewskiReturnMap_ne_of_mem_frontier {push : ℝ → E → E} (hpush0 : push 0 = id)
    (hpush_out : ∀ r > 0, ∀ y ∈ M_exit, push r y ∉ closure Ω)
    {p : P} (hp : p ∈ S) {T s : ℝ} (hs : s ∈ Ioc 0 T) {x : E} (hx : x ∈ frontier Ω) :
    wazewskiReturnMap (F p) Ω push T s x ≠ x := by
  intro hEq
  have hs_le := le_blockExitTime_of_wazewskiReturnMap_eq hF_cont hF_lip hblock hpush_out hp hs.2
    hx.1 hEq
  rw [wazewskiReturnMap_def, min_eq_left hs_le, sub_self, hpush0, id_eq] at hEq
  have hnot := hblock.backward_nonTangency hp hx.1 hs.1 fun u hu ↦
    nonautFlowGlobal_mem_closure_of_le_blockExitTime (continuous_uncurry_of_mem hF_cont hp)
      (hF_lip p hp) hx.1 ⟨hu.1, hu.2.trans hs_le⟩
  rw [hEq] at hnot; have hx_exit : x ∈ M_exit := by by_contra h; exact hnot ⟨hx, h⟩
  linarith [hs.1, blockExitTime_eq_zero_of_mem_exit hblock hp hx_exit (hs.1.le.trans hs.2)]

end CompleteSpaceExit

end ExitTimeAndReturnMap

end IsolatingBlockTheory

/-! ### 3. Brouwer-Degree Shift Lemma and Main Periodic-Orbit Theorem -/

section PeriodicOrbitTheorem

open Dynamics

/-- **Brouwer-degree shift lemma**: for `L : E ≃L[ℝ] E` on `EuclideanSpace ℝ (Fin d)`, `a : E`,
and `r > 0`, `brouwerDegree (fun z ↦ L (z - a)) (Metric.ball a r) 0 ≠ 0`. -/
theorem brouwerDegree_continuousLinearEquiv_sub_ball {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    brouwerDegree (fun z ↦ L (z - a)) (Metric.ball a r) 0 ≠ 0 := by
  let R := ‖a‖ + r + 1; have hR_pos : 0 < R := by positivity
  have hsub : Metric.ball a r ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right]; rw [Metric.mem_ball, dist_eq_norm] at hz
    calc ‖z‖ = ‖(z - a) + a‖ := by abel_nf
      _ ≤ ‖z - a‖ + ‖a‖ := norm_add_le _ _
      _ < R := by dsimp [R]; linarith
  have hexc : brouwerDegree (fun z ↦ L (z - a)) (Metric.ball 0 R) 0 =
      brouwerDegree (fun z ↦ L (z - a)) (Metric.ball a r) 0 := by
    refine brouwerDegree_excision Metric.isOpen_ball Metric.isBounded_ball
      (L.continuous.comp (continuous_id.sub continuous_const)).continuousOn
      Metric.isOpen_ball hsub ?_
    rintro ⟨z, ⟨_, hz_not⟩, hz_eq⟩
    exact hz_not ((sub_eq_zero.mp (L.injective (by simpa using hz_eq))) ▸ Metric.mem_ball_self hr)
  let H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun t z ↦ L (z - (1 - t) • a)
  have hH_cont : Continuous (uncurry H) := L.continuous.comp
    (continuous_snd.sub ((continuous_const.sub continuous_fst).smul continuous_const))
  have hH_fr : ∀ t ∈ Icc (0 : ℝ) 1,
      (0 : EuclideanSpace ℝ (Fin d)) ∉ H t '' frontier (Metric.ball 0 R) := by
    rintro t ht ⟨z, hz, hz_eq⟩
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin d)) hR_pos.ne', Metric.mem_sphere,
      dist_zero_right] at hz
    have hzeq : z = (1 - t) • a := sub_eq_zero.mp (L.injective (by simpa [H] using hz_eq))
    have hle : ‖z‖ ≤ ‖a‖ := by
      rw [hzeq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      exact mul_le_of_le_one_left (norm_nonneg a) (by linarith [ht.1])
    dsimp [R] at hz; linarith
  have hhom := brouwerDegree_homotopy_invariant Metric.isOpen_ball Metric.isBounded_ball
    hH_cont.continuousOn continuousOn_const hH_fr (right_mem_Icc.mpr zero_le_one)
  have hH0 : H 0 = fun z ↦ L (z - a) := by ext z; simp [H]
  have hH1 : H 1 = (L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by ext z; simp [H]
  rw [hH1, hH0] at hhom
  rw [← hexc, ← hhom, PaperLib.Dynamics.brouwerDegree_continuousLinearEquiv_ball L hR_pos]
  intro h0
  have hdet : (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).det ≠ 0 :=
    L.toLinearEquiv.isUnit_det'.ne_zero
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · rw [sign_neg hneg] at h0; exact absurd h0 (by decide)
  · rw [sign_pos hpos] at h0; exact absurd h0 (by decide)

section PeriodicOrbitHelpers

variable {d : ℕ} {T L : ℝ}
  {F : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {v₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Ω M_exit : Set (EuclideanSpace ℝ (Fin d))}
  {push : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {xStar : EuclideanSpace ℝ (Fin d)}
  {L_eq : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
  (hF_cont : ContinuousOn (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ F q.1 q.2.1 q.2.2)
    (Icc 0 1 ×ˢ univ ×ˢ univ))
  (hF_lip : ∀ p ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, ∀ x y : EuclideanSpace ℝ (Fin d),
    ‖F p t x - F p t y‖ ≤ L * ‖x - y‖)
include hF_cont hF_lip

private lemma exists_small_time_ball_uniform {m r : ℝ} (hT : 0 < T) (hr : 0 < r) (hm : 0 < m)
    (hv₁_cont : Continuous v₁) (hΩ_open : IsOpen Ω)
    (hball_sub_Ω : Metric.closedBall xStar r ⊆ Ω) :
    ∃ s₀ ∈ Ioc 0 T, ∀ x ∈ Metric.closedBall xStar r, ∀ u ∈ Icc 0 s₀,
      nonautFlowGlobal (F 1) 0 x u ∈ Ω ∧
        ‖v₁ (nonautFlowGlobal (F 1) 0 x u) - v₁ x‖ < m / 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hflow₁ : Continuous (fun q : E × ℝ ↦ nonautFlowGlobal (F 1) 0 q.1 q.2) :=
    continuousOn_univ.mp ((continuousOn_param_nonautFlowGlobal hF_cont hF_lip).comp
      (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
      fun _ _ ↦ ⟨h1_mem, mem_univ _, mem_univ _, mem_univ _⟩)
  have hopen : IsOpen {q : E × ℝ | nonautFlowGlobal (F 1) 0 q.1 q.2 ∈ Ω ∧
      ‖v₁ (nonautFlowGlobal (F 1) 0 q.1 q.2) - v₁ q.1‖ < m / 2} :=
    (hΩ_open.preimage hflow₁).inter
      (isOpen_lt ((hv₁_cont.comp hflow₁).sub (hv₁_cont.comp continuous_fst)).norm continuous_const)
  have htube : ∀ x : E, ∃ B_x : Set E, IsOpen B_x ∧ (x ∈ Metric.closedBall xStar r → x ∈ B_x) ∧
      ∃ η_x > 0, ∀ y ∈ B_x, ∀ u ∈ Ioo (-η_x) η_x,
        nonautFlowGlobal (F 1) 0 y u ∈ Ω ∧
          ‖v₁ (nonautFlowGlobal (F 1) 0 y u) - v₁ y‖ < m / 2 := fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall xStar r
    · have h0_mem : (x, (0 : ℝ)) ∈ {q : E × ℝ | nonautFlowGlobal (F 1) 0 q.1 q.2 ∈ Ω ∧
          ‖v₁ (nonautFlowGlobal (F 1) 0 q.1 q.2) - v₁ q.1‖ < m / 2} := by
        simp only [mem_ofPred_eq, nonautFlowGlobal_init, sub_self, norm_zero]
        exact ⟨hball_sub_Ω hx, half_pos hm⟩
      have hnh := hopen.mem_nhds h0_mem; rw [nhds_prod_eq] at hnh
      rcases Filter.mem_prod_iff.mp hnh with ⟨B₀, hB₀, V, hV, hBV⟩
      obtain ⟨B_x, hB_sub, hB_open, hxB⟩ := _root_.mem_nhds_iff.mp hB₀
      obtain ⟨η_x, hη_x, hIoo_x⟩ := Metric.mem_nhds_iff.mp hV
      exact ⟨B_x, hB_open, fun _ ↦ hxB, η_x, hη_x, fun y hy u hu ↦ hBV (mk_mem_prod (hB_sub hy)
        (hIoo_x (Metric.mem_ball.mpr (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hu))))⟩
    · exact ⟨∅, isOpen_empty, fun h ↦ absurd h hx, 1, zero_lt_one, fun _ hy ↦ False.elim hy⟩
  choose B_x hB_open hxB η_x hη_x htube_prop using htube
  obtain ⟨F_x, hF_x_cov⟩ := (isCompact_closedBall xStar r).elim_finite_subcover B_x hB_open
    fun x hx ↦ mem_iUnion.mpr ⟨x, hxB x hx⟩
  have hF_x_ne : F_x.Nonempty := by
    obtain ⟨x, hxF, _⟩ := mem_iUnion₂.mp (hF_x_cov (Metric.mem_closedBall_self hr.le))
    exact ⟨x, hxF⟩
  let η_min := F_x.inf' hF_x_ne η_x
  have hη_min_pos : 0 < η_min := (Finset.lt_inf'_iff hF_x_ne).mpr fun x _ ↦ hη_x x
  let s₀ := min (T / 2) (η_min / 2)
  refine ⟨s₀, ⟨lt_min (half_pos hT) (half_pos hη_min_pos),
    (min_le_left _ _).trans (half_le_self hT.le)⟩, fun x hx u hu ↦ ?_⟩
  obtain ⟨c, hcF, hxc⟩ := mem_iUnion₂.mp (hF_x_cov hx)
  have hη_le : η_min ≤ η_x c := Finset.inf'_le η_x hcF
  have hs₀_lt : s₀ < η_min := (min_le_right _ _).trans_lt (half_lt_self hη_min_pos)
  exact htube_prop c x hxc u
    ⟨by linarith [hu.1, hη_min_pos, hη_le], by linarith [hu.2, hs₀_lt, hη_le]⟩

section BlockHelpers

variable (hblock : IsParamStrictIsolatingBlock F (Icc 0 1) Ω M_exit)
  (hpush0 : push 0 = id) (hpush_out : ∀ r > 0, ∀ y ∈ M_exit, push r y ∉ closure Ω)
include hblock hpush0 hpush_out

private lemma wazewskiReturnMap_degree_s₀_eq_neg_v₁ {m r s₀ : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hs₀ : s₀ ∈ Ioc 0 T) (hF1_aut : ∀ t x, F 1 t x = v₁ x) (hv₁_cont : Continuous v₁)
    (hpush_cont : Continuous (uncurry push)) (hball_sub_Ω : Metric.closedBall xStar r ⊆ Ω)
    (huniq_per : ∀ s ∈ Ioc 0 T, ∀ x ∈ closure Ω,
      (∀ u ∈ Icc 0 s, nonautFlowGlobal (F 1) 0 x u ∈ closure Ω) →
        nonautFlowGlobal (F 1) 0 x s = x → x = xStar)
    (hm_le : ∀ x ∈ frontier (Metric.ball xStar r), m ≤ ‖-v₁ x‖)
    (hsmall : ∀ x ∈ Metric.closedBall xStar r, ∀ u ∈ Icc 0 s₀,
      nonautFlowGlobal (F 1) 0 x u ∈ Ω ∧ ‖v₁ (nonautFlowGlobal (F 1) 0 x u) - v₁ x‖ < m / 2) :
    brouwerDegree (fun x ↦ s₀⁻¹ • (x - wazewskiReturnMap (F 1) Ω push T s₀ x)) Ω 0 =
      brouwerDegree (fun x ↦ -v₁ x) (Metric.ball xStar r) 0 := by
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hF1_cont := continuous_uncurry_of_mem hF_cont h1_mem
  have hW_slice : ContinuousOn (fun x ↦ x - wazewskiReturnMap (F 1) Ω push T s₀ x) (closure Ω) :=
    continuousOn_id.sub
      ((continuousOn_wazewskiReturnMap hF_cont hF_lip hblock hpush_cont.continuousOn T).comp
        (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
        fun x hx ↦ ⟨h1_mem, Ioc_subset_Icc_self hs₀, hx⟩)
  have hexc : brouwerDegree (fun x ↦ s₀⁻¹ • (x - wazewskiReturnMap (F 1) Ω push T s₀ x)) Ω 0 =
      brouwerDegree (fun x ↦ s₀⁻¹ • (x - wazewskiReturnMap (F 1) Ω push T s₀ x))
        (Metric.ball xStar r) 0 := by
    refine brouwerDegree_excision hblock.isOpen hblock.isBounded (hW_slice.const_smul s₀⁻¹)
      Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hball_sub_Ω) ?_
    rintro ⟨x, ⟨hx_cl, hx_not_ball⟩, hEq⟩
    have hfix : wazewskiReturnMap (F 1) Ω push T s₀ x = x :=
      (sub_eq_zero.mp ((smul_eq_zero.mp hEq).resolve_left (inv_ne_zero hs₀.1.ne'))).symm
    have hs₀_le := le_blockExitTime_of_wazewskiReturnMap_eq hF_cont hF_lip hblock hpush_out h1_mem
      hs₀.2 hx_cl hfix
    exact hx_not_ball ((huniq_per s₀ hs₀ x hx_cl (fun u hu ↦
      nonautFlowGlobal_mem_closure_of_le_blockExitTime hF1_cont (hF_lip 1 h1_mem) hx_cl
        ⟨hu.1, hu.2.trans hs₀_le⟩) (by simpa [wazewskiReturnMap_def, min_eq_left hs₀_le,
          hpush0] using hfix)) ▸ Metric.mem_ball_self hr)
  rw [hexc]
  refine brouwerDegree_eq_of_norm_sub_lt_on_frontier Metric.isOpen_ball Metric.isBounded_ball
    hv₁_cont.neg.continuousOn ((hW_slice.const_smul s₀⁻¹).mono
      (Metric.closure_ball_subset_closedBall.trans (hball_sub_Ω.trans subset_closure)))
    fun x hx ↦ ?_
  have hx_cl : x ∈ Metric.closedBall xStar r := Metric.closure_ball_subset_closedBall hx.1
  have hs₀_le : s₀ ≤ blockExitTime (F 1) Ω T x := by
    by_contra hlt_s₀
    obtain ⟨u, hu, hnot⟩ := (blockExitTime_lt_iff (F 1) Ω hs₀.2 x).mp (not_le.mp hlt_s₀)
    exact hnot (subset_closure (hsmall x hx_cl u (Ico_subset_Icc_self hu)).1)
  have hW_eq : wazewskiReturnMap (F 1) Ω push T s₀ x = nonautFlowGlobal (F 1) 0 x s₀ := by
    simp [wazewskiReturnMap_def, min_eq_left hs₀_le, hpush0]
  have hint_eq : nonautFlowGlobal (F 1) 0 x s₀ - x =
      ∫ u in (0 : ℝ)..s₀, v₁ (nonautFlowGlobal (F 1) 0 x u) := by
    rw [nonautFlowGlobal_eq_integral hF1_cont (hF_lip 1 h1_mem) 0 x s₀, add_sub_cancel_left]
    exact intervalIntegral.integral_congr fun u _ ↦ hF1_aut u _
  have hconst_int : v₁ x = s₀⁻¹ • ∫ _ in (0 : ℝ)..s₀, v₁ x := by
    rw [intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ hs₀.1.ne', one_smul]
  have hc_flow : Continuous (fun u ↦ v₁ (nonautFlowGlobal (F 1) 0 x u)) := hv₁_cont.comp
    (continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_nonautFlowGlobal hF1_cont (hF_lip 1 h1_mem) 0 x u).continuousAt)
  have hdiff_eq : s₀⁻¹ • (x - wazewskiReturnMap (F 1) Ω push T s₀ x) - (-v₁ x) =
      -(s₀⁻¹ • ∫ u in (0 : ℝ)..s₀, (v₁ (nonautFlowGlobal (F 1) 0 x u) - v₁ x)) := by
    calc s₀⁻¹ • (x - wazewskiReturnMap (F 1) Ω push T s₀ x) - (-v₁ x)
      _ = s₀⁻¹ • ((x - nonautFlowGlobal (F 1) 0 x s₀) + ∫ _ in (0 : ℝ)..s₀, v₁ x) := by
          rw [hW_eq, sub_neg_eq_add]; nth_rw 1 [hconst_int]; rw [← smul_add]
      _ = -(s₀⁻¹ • ((∫ u in (0 : ℝ)..s₀, v₁ (nonautFlowGlobal (F 1) 0 x u)) -
            ∫ _ in (0 : ℝ)..s₀, v₁ x)) := by rw [← hint_eq, ← smul_neg]; congr 1; abel
      _ = _ := by rw [← intervalIntegral.integral_sub
          (hc_flow.intervalIntegrable (μ := MeasureTheory.volume) 0 s₀)
          (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 s₀)]
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s₀)
    (C := m / 2) fun u hu ↦ by
      rw [uIoc_of_le hs₀.1.le] at hu; exact (hsmall x hx_cl u (Ioc_subset_Icc_self hu)).2.le
  rw [sub_zero, abs_of_pos hs₀.1] at hint_le
  have hnorm : ‖s₀⁻¹ • (x - wazewskiReturnMap (F 1) Ω push T s₀ x) - (-v₁ x)‖ ≤ m / 2 := by
    rw [hdiff_eq, norm_neg, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs₀.1).le]
    exact (mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hs₀.1).le).trans_eq
      (by field_simp [hs₀.1.ne'])
  exact hnorm.trans_lt ((half_lt_self hm).trans_le (by simpa only [sub_zero] using hm_le x hx))

private lemma wazewskiReturnMap_degree_ne_zero_at_aut (hT : 0 < T)
    (hF1_aut : ∀ t x, F 1 t x = v₁ x) (hpush_cont : Continuous (uncurry push))
    (hxStar_mem : xStar ∈ Ω) (huniq_per : ∀ s ∈ Ioc 0 T, ∀ x ∈ closure Ω,
      (∀ u ∈ Icc 0 s, nonautFlowGlobal (F 1) 0 x u ∈ closure Ω) →
        nonautFlowGlobal (F 1) 0 x s = x → x = xStar)
    (hv₁_zero : v₁ xStar = 0) (hv₁_uniq : ∀ x ∈ closure Ω, v₁ x = 0 → x = xStar)
    (hv₁_deriv : HasFDerivAt v₁ (L_eq : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      xStar) :
    brouwerDegree (fun x ↦ x - wazewskiReturnMap (F 1) Ω push T T x) Ω 0 ≠ 0 := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hv₁_cont : Continuous v₁ := by
    have heq : v₁ = fun x ↦ F 1 0 x := funext fun x ↦ (hF1_aut 0 x).symm
    rw [heq]; exact (continuous_uncurry_of_mem hF_cont h1_mem).comp
      (continuous_const.prodMk continuous_id)
  have hW_cont := continuousOn_wazewskiReturnMap hF_cont hF_lip hblock hpush_cont.continuousOn T
  let L_neg : E ≃L[ℝ] E :=
    { toFun := fun x ↦ -L_eq x, invFun := fun y ↦ -L_eq.symm y
      map_add' := fun x y ↦ by simp; abel, map_smul' := fun c x ↦ by simp
      left_inv := fun x ↦ by simp, right_inv := fun y ↦ by simp
      continuous_toFun := L_eq.continuous.neg, continuous_invFun := L_eq.symm.continuous.neg }
  obtain ⟨r₀, hr₀, hr₀_spec⟩ :=
  PaperLib.Dynamics.exists_pos_forall_mem_Ioo_brouwerDegree_ball_eq_linear_of_continuousLinearEquiv
      (f' := L_neg) (hblock.isOpen.mem_nhds hxStar_mem) hv₁_cont.neg.continuousOn
      (by simp [hv₁_zero]) hv₁_deriv.neg
  let r := r₀ / 2; have hr_pos : 0 < r := half_pos hr₀
  obtain ⟨hball_sub_Ω, _, hdeg_lin⟩ := hr₀_spec r ⟨hr_pos, half_lt_self hr₀⟩
  have hfr_comp : IsCompact (frontier (Metric.ball xStar r)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (Metric.isBounded_ball.closure.subset frontier_subset_closure)
  let m : ℝ := if hfr : (frontier (Metric.ball xStar r)).Nonempty then
      ‖v₁ (hfr_comp.exists_isMinOn hfr (continuous_norm.comp hv₁_cont).continuousOn).choose‖
    else 1
  have hm_pos : 0 < m := by
    dsimp only [m]; split_ifs with hfr
    · obtain ⟨hx_mem, _⟩ := (hfr_comp.exists_isMinOn hfr
        (continuous_norm.comp hv₁_cont).continuousOn).choose_spec
      refine norm_pos_iff.mpr fun hv0 ↦ ?_
      have hx_eq := hv₁_uniq _
        (subset_closure (hball_sub_Ω (Metric.closure_ball_subset_closedBall hx_mem.1))) hv0
      have hx_not := hx_mem.2; rw [Metric.isOpen_ball.interior_eq, hx_eq] at hx_not
      exact hx_not (Metric.mem_ball_self hr_pos)
    · exact zero_lt_one
  have hm_le : ∀ x ∈ frontier (Metric.ball xStar r), m ≤ ‖-v₁ x‖ := fun x hx ↦ by
    rw [norm_neg]; dsimp only [m]; rw [dite_eq_left ⟨x, hx⟩]
    exact (hfr_comp.exists_isMinOn ⟨x, hx⟩
      (continuous_norm.comp hv₁_cont).continuousOn).choose_spec.2 hx
  obtain ⟨s₀, hs₀_Ioc, hsmall⟩ := exists_small_time_ball_uniform hF_cont hF_lip hT hr_pos hm_pos
    hv₁_cont hblock.isOpen hball_sub_Ω
  have hdeg_s₀ : brouwerDegree (fun x ↦ x - wazewskiReturnMap (F 1) Ω push T T x) Ω 0 =
      brouwerDegree (fun x ↦ x - wazewskiReturnMap (F 1) Ω push T s₀ x) Ω 0 := by
    let γ : ℝ → ℝ := fun t ↦ (1 - t) * s₀ + t * T
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ioc 0 T := fun t ht ↦ ⟨by
      dsimp [γ]; rcases eq_or_lt_of_le ht.1 with rfl | htp
      · simpa using hs₀_Ioc.1
      · linarith [mul_nonneg (sub_nonneg.mpr ht.2) hs₀_Ioc.1.le, mul_pos htp hT],
      by dsimp [γ]; nlinarith [ht.1, ht.2, hs₀_Ioc.2]⟩
    let H₂ : ℝ → E → E := fun t x ↦ x - wazewskiReturnMap (F 1) Ω push T (γ t) x
    have hH₂_cont : ContinuousOn (uncurry H₂) (Icc 0 1 ×ˢ closure Ω) := continuousOn_snd.sub
      (hW_cont.comp (continuousOn_const.prodMk (((by fun_prop : Continuous γ).continuousOn.comp
        continuousOn_fst (mapsTo_univ _ _)).prodMk continuousOn_snd))
        fun q hq ↦ ⟨h1_mem, Ioc_subset_Icc_self (hγ_mem q.1 hq.1), hq.2⟩)
    simpa [H₂, γ] using brouwerDegree_homotopy_invariant hblock.isOpen hblock.isBounded hH₂_cont
      continuousOn_const (fun t ht ⟨x, hx, hEq⟩ ↦ wazewskiReturnMap_ne_of_mem_frontier hF_cont
        hF_lip hblock hpush0 hpush_out h1_mem (hγ_mem t ht) hx (sub_eq_zero.mp hEq).symm) h1_mem
  have hdeg_scale : brouwerDegree (fun x ↦ x - wazewskiReturnMap (F 1) Ω push T s₀ x) Ω 0 =
      brouwerDegree (fun x ↦ s₀⁻¹ • (x - wazewskiReturnMap (F 1) Ω push T s₀ x)) Ω 0 := by
    let H₃ : ℝ → E → E :=
      fun t x ↦ (1 - t + t * s₀⁻¹) • (x - wazewskiReturnMap (F 1) Ω push T s₀ x)
    have hH₃_cont : ContinuousOn (uncurry H₃) (Icc 0 1 ×ˢ closure Ω) :=
      (((continuousOn_const.sub continuousOn_fst).add
        (continuousOn_fst.mul continuousOn_const)).smul
        (continuousOn_snd.sub (hW_cont.comp (continuousOn_const.prodMk
          (continuousOn_const.prodMk continuousOn_snd))
          fun _ hq ↦ ⟨h1_mem, Ioc_subset_Icc_self hs₀_Ioc, hq.2⟩)))
    have hH₃_fr : ∀ t ∈ Icc (0 : ℝ) 1, (0 : E) ∉ H₃ t '' frontier Ω := by
      rintro t ht ⟨x, hx, hEq⟩
      have hc_pos : 0 < 1 - t + t * s₀⁻¹ := by
        rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
        · simpa using inv_pos.mpr hs₀_Ioc.1
        · linarith [mul_nonneg ht.1 (inv_pos.mpr hs₀_Ioc.1).le]
      exact wazewskiReturnMap_ne_of_mem_frontier hF_cont hF_lip hblock hpush0 hpush_out h1_mem
        hs₀_Ioc hx (sub_eq_zero.mp ((smul_eq_zero.mp hEq).resolve_left hc_pos.ne')).symm
    simpa [H₃] using (brouwerDegree_homotopy_invariant hblock.isOpen hblock.isBounded hH₃_cont
      continuousOn_const hH₃_fr h1_mem).symm
  have hdeg_lin' : brouwerDegree (fun x ↦ -v₁ x) (Metric.ball xStar r) 0 =
      brouwerDegree (fun z ↦ L_neg (z - xStar)) (Metric.ball xStar r) 0 := hdeg_lin
  rw [hdeg_s₀, hdeg_scale, wazewskiReturnMap_degree_s₀_eq_neg_v₁ hF_cont hF_lip hblock hpush0
    hpush_out hr_pos hm_pos hs₀_Ioc hF1_aut hv₁_cont hpush_cont hball_sub_Ω huniq_per hm_le hsmall,
    hdeg_lin']
  exact brouwerDegree_continuousLinearEquiv_sub_ball L_neg xStar hr_pos

private lemma periodicSol_of_wazewski_fix (hT : 0 < T) (hF0_per : ∀ t x, F 0 (t + T) x = F 0 t x)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀_mem : x₀ ∈ Ω)
    (hW₀_fix : wazewskiReturnMap (F 0) Ω push T T x₀ = x₀) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin d), IsNonautPeriodicODESol T (F 0) x ∧ ∀ t : ℝ, x t ∈ Ω := by
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hF0_cont := continuous_uncurry_of_mem hF_cont h0_mem
  have hτ₀_eq : blockExitTime (F 0) Ω T x₀ = T := le_antisymm (blockExitTime_le _ _ _ _)
    (le_blockExitTime_of_wazewskiReturnMap_eq hF_cont hF_lip hblock hpush_out h0_mem le_rfl
      (subset_closure hx₀_mem) hW₀_fix)
  have hφ_end : nonautFlowGlobal (F 0) 0 x₀ T = x₀ := by
    simpa [wazewskiReturnMap_def, hτ₀_eq, hpush0] using hW₀_fix
  have hφ_open : ∀ t ∈ Icc 0 T, nonautFlowGlobal (F 0) 0 x₀ t ∈ Ω := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simpa using hx₀_mem
    · rcases ht.2.eq_or_lt with rfl | ht_lt
      · simpa [hφ_end] using hx₀_mem
      · exact nonautFlowGlobal_mem_open_of_lt_blockExitTime hF_cont hF_lip hblock h0_mem
          (subset_closure hx₀_mem) ht_pos (hτ₀_eq ▸ ht_lt)
  obtain ⟨y, hy_per, -, hy_mem⟩ := exists_isNonautPeriodicODESol_of_eq_endpoint (t₀ := 0) hT hF0_per
    (by simpa only [zero_add] using hφ_open)
    (fun t _ ↦ (hasDerivAt_nonautFlowGlobal hF0_cont (hF_lip 0 h0_mem) 0 x₀ t).hasDerivWithinAt)
    (by simpa only [zero_add, nonautFlowGlobal_init] using hφ_end)
  exact ⟨y, hy_per, hy_mem⟩

end BlockHelpers

end PeriodicOrbitHelpers

/-- **Main periodic-orbit theorem for parametric strict isolating blocks**. -/
theorem exists_periodicSol_in_open_of_isolatingBlock_homotopy {d : ℕ} {T L : ℝ}
    {F : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {v₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω M_exit : Set (EuclideanSpace ℝ (Fin d))}
    {push : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)}
    {L_eq : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)} (hT : 0 < T)
    (hF_cont : ContinuousOn (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ F q.1 q.2.1 q.2.2)
      (Icc 0 1 ×ˢ univ ×ˢ univ))
    (hF_lip : ∀ p ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖F p t x - F p t y‖ ≤ L * ‖x - y‖)
    (hF0_per : ∀ t x, F 0 (t + T) x = F 0 t x) (hF1_aut : ∀ t x, F 1 t x = v₁ x)
    (hblock : IsParamStrictIsolatingBlock F (Icc 0 1) Ω M_exit)
    (hpush_cont : Continuous (uncurry push)) (hpush0 : push 0 = id)
    (hpush_out : ∀ r > 0, ∀ y ∈ M_exit, push r y ∉ closure Ω) (hxStar_mem : xStar ∈ Ω)
    (huniq_per : ∀ s ∈ Ioc 0 T, ∀ x ∈ closure Ω,
      (∀ u ∈ Icc 0 s, nonautFlowGlobal (F 1) 0 x u ∈ closure Ω) →
        nonautFlowGlobal (F 1) 0 x s = x → x = xStar)
    (hv₁_zero : v₁ xStar = 0) (hv₁_uniq : ∀ x ∈ closure Ω, v₁ x = 0 → x = xStar)
    (hv₁_deriv : HasFDerivAt v₁ (L_eq : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      xStar) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin d), IsNonautPeriodicODESol T (F 0) x ∧ ∀ t : ℝ, x t ∈ Ω := by
  let E := EuclideanSpace ℝ (Fin d)
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hW_cont := continuousOn_wazewskiReturnMap hF_cont hF_lip hblock hpush_cont.continuousOn T
  let H₁ : ℝ → E → E := fun p x ↦ x - wazewskiReturnMap (F p) Ω push T T x
  have hH₁_cont : ContinuousOn (uncurry H₁) (Icc 0 1 ×ˢ closure Ω) := continuousOn_snd.sub
    (hW_cont.comp (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
      fun q hq ↦ ⟨hq.1, right_mem_Icc.mpr hT.le, hq.2⟩)
  have hH₁_fr : ∀ p ∈ Icc (0 : ℝ) 1, (0 : E) ∉ H₁ p '' frontier Ω := fun p hp ⟨x, hx, hEq⟩ ↦
    wazewskiReturnMap_ne_of_mem_frontier hF_cont hF_lip hblock hpush0 hpush_out hp
      (right_mem_Ioc.mpr hT) hx (sub_eq_zero.mp hEq).symm
  have hdeg_lam : brouwerDegree (H₁ 0) Ω 0 = brouwerDegree (H₁ 1) Ω 0 :=
    (brouwerDegree_homotopy_invariant hblock.isOpen hblock.isBounded hH₁_cont continuousOn_const
      hH₁_fr h1_mem).symm
  have hdeg_ne : brouwerDegree (H₁ 0) Ω 0 ≠ 0 := by
    rw [hdeg_lam]
    exact wazewskiReturnMap_degree_ne_zero_at_aut hF_cont hF_lip hblock hpush0 hpush_out hT
      hF1_aut hpush_cont hxStar_mem huniq_per hv₁_zero hv₁_uniq hv₁_deriv
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := exists_mem_and_eq_of_brouwerDegree_ne_zero hblock.isOpen
    hblock.isBounded (hH₁_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun x hx ↦ ⟨h0_mem, hx⟩) (hH₁_fr 0 h0_mem) hdeg_ne
  exact periodicSol_of_wazewski_fix hF_cont hF_lip hblock hpush0 hpush_out hT hF0_per hx₀_mem
    (sub_eq_zero.mp hx₀_eq).symm

end PeriodicOrbitTheorem

/-! ### 4. Active and Sharpness Witnesses -/

section Witnesses

private lemma continuous_toLp2 {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (WithLp.toLp 2 ![f x, g x] : EuclideanSpace ℝ (Fin 2))) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i; exacts [hf, hg])

private lemma hasDerivAt_euclidCoord {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {γ' : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hγ : HasDerivAt γ γ' s) (i : Fin 2) :
    HasDerivAt (fun r ↦ γ r i) (γ' i) s :=
  have h : HasDerivAt (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ γ) (γ' i) s :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s hγ
  h

private noncomputable def planarSquareField (lam s : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![y 0, -y 1 + (1 - lam) * ((1 / 4) * Real.cos s)]

private lemma continuous_planarSquareField :
    Continuous (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦ planarSquareField q.1 q.2.1 q.2.2) :=
  continuous_toLp2 ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp (continuous_snd.comp
    continuous_snd)) (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp (continuous_snd.comp
      continuous_snd)).neg.add ((continuous_const.sub continuous_fst).mul (continuous_const.mul
        (Real.continuous_cos.comp (continuous_fst.comp continuous_snd)))))

private lemma continuous_uncurry_planarSquareField (p : ℝ) :
    Continuous (uncurry (planarSquareField p)) :=
  continuous_planarSquareField.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))

private lemma lipschitz_planarSquareField (p s : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖planarSquareField p s x - planarSquareField p s y‖ ≤ 1 * ‖x - y‖ := by
  have hsq : ‖planarSquareField p s x - planarSquareField p s y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    have h0 : (planarSquareField p s x - planarSquareField p s y) 0 = x 0 - y 0 := by
      rw [PiLp.sub_apply]; rfl
    have h1 : (planarSquareField p s x - planarSquareField p s y) 1 = -(x 1 - y 1) := by
      rw [PiLp.sub_apply]; change (-x 1 + _) - (-y 1 + _) = -(x 1 - y 1); ring
    rw [h0, h1, PiLp.sub_apply, PiLp.sub_apply]; ring
  rw [one_mul]; nlinarith [norm_nonneg (planarSquareField p s x - planarSquareField p s y),
    norm_nonneg (x - y)]

private lemma planarSquare_coord0_eq (p t₀ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    nonautFlowGlobal (planarSquareField p) t₀ x t 0 = x 0 * Real.exp (t - t₀) := by
  let γ := nonautFlowGlobal (planarSquareField p) t₀ x
  have hγ_d := hasDerivAt_nonautFlowGlobal (continuous_uncurry_planarSquareField p)
    (lipschitz_planarSquareField p) t₀ x
  have hg_d : ∀ s : ℝ, HasDerivAt (fun r ↦ γ r 0 * Real.exp (-r)) 0 s := fun s ↦
    ((hasDerivAt_euclidCoord (hγ_d s) 0).mul (hasDerivAt_neg s).exp).congr_deriv
      (by dsimp [planarSquareField]; ring)
  have hc := is_const_of_deriv_eq_zero (fun s ↦ (hg_d s).differentiableAt)
    (fun s ↦ (hg_d s).deriv) t t₀
  dsimp only [γ] at hc; rw [nonautFlowGlobal_init] at hc
  calc nonautFlowGlobal (planarSquareField p) t₀ x t 0
    _ = (nonautFlowGlobal (planarSquareField p) t₀ x t 0 * Real.exp (-t)) * Real.exp t := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = x 0 * Real.exp (t - t₀) := by rw [hc, mul_assoc, ← Real.exp_add, neg_add_eq_sub]

private lemma planarSquare_coord1_bound {p t₀ t : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (ht : t₀ ≤ t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : |x 1| ≤ 1) :
    Real.exp t * |nonautFlowGlobal (planarSquareField p) t₀ x t 1| ≤
      Real.exp t₀ + (1 / 4) * (Real.exp t - Real.exp t₀) := by
  let γ := nonautFlowGlobal (planarSquareField p) t₀ x
  have hγ_d := hasDerivAt_nonautFlowGlobal (continuous_uncurry_planarSquareField p)
    (lipschitz_planarSquareField p) t₀ x
  let f : ℝ → ℝ := fun s ↦ Real.exp s * ((1 - p) * ((1 / 4) * Real.cos s))
  have hh_d : ∀ s : ℝ, HasDerivAt (fun r ↦ Real.exp r * γ r 1) (f s) s := fun s ↦
    ((Real.hasDerivAt_exp s).mul (hasDerivAt_euclidCoord (hγ_d s) 1)).congr_deriv
      (by dsimp [f, planarSquareField]; ring)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hh_d s)
    ((by fun_prop : Continuous f).intervalIntegrable t₀ t)
  have hbound : ∀ s ∈ Ioc t₀ t, ‖f s‖ ≤ (1 / 4) * Real.exp s := fun s _ ↦ by
    have h1p : |1 - p| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have hprod : |1 - p| * |Real.cos s| ≤ 1 := by
      nlinarith [Real.abs_cos_le_one s, abs_nonneg (1 - p), abs_nonneg (Real.cos s)]
    simp only [f, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos s),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    calc Real.exp s * (|1 - p| * (1 / 4 * |Real.cos s|))
      _ = (1 / 4) * Real.exp s * (|1 - p| * |Real.cos s|) := by ring
      _ ≤ (1 / 4) * Real.exp s * 1 := by gcongr
      _ = 1 / 4 * Real.exp s := mul_one _
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le ht (Eventually.of_forall hbound)
    ((continuous_const.mul Real.continuous_exp).intervalIntegrable (μ := MeasureTheory.volume) t₀ t)
  have hint_eval : ∫ s in t₀..t, (1 / 4) * Real.exp s = (1 / 4) * (Real.exp t - Real.exp t₀) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (Real.hasDerivAt_exp s).const_mul (1 / 4))
      ((continuous_const.mul Real.continuous_exp).intervalIntegrable
        (μ := MeasureTheory.volume) t₀ t)]; ring
  dsimp only [γ] at heq; rw [heq, hint_eval, nonautFlowGlobal_init, Real.norm_eq_abs] at hint_le
  have htri : |Real.exp t * γ t 1| ≤
      |Real.exp t₀ * x 1| + |Real.exp t * γ t 1 - Real.exp t₀ * x 1| :=
    (congrArg abs (by ring : Real.exp t * γ t 1 =
      (Real.exp t * γ t 1 - Real.exp t₀ * x 1) + Real.exp t₀ * x 1)).trans_le
      ((abs_add_le _ _).trans_eq (add_comm _ _))
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos t), abs_of_pos (Real.exp_pos t₀)] at htri
  change Real.exp t * |γ t 1| ≤ _; nlinarith [Real.exp_pos t₀]

private lemma planarSquare_isBlock :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| < 1 ∧ |x 1| < 1}
    let M_exit : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| = 1 ∧ |x 1| ≤ 1}
    IsOpen Ω ∧ closure Ω = {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1} ∧
      IsParamStrictIsolatingBlock planarSquareField (Icc 0 1) Ω M_exit := by
  let E := EuclideanSpace ℝ (Fin 2)
  let Ω : Set E := {x | |x 0| < 1 ∧ |x 1| < 1}; let M_exit : Set E := {x | |x 0| = 1 ∧ |x 1| ≤ 1}
  let e : E ≃ₜ (Fin 2 → ℝ) := (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph
  have hΩ_pre : Ω = e ⁻¹' (univ.pi fun _ : Fin 2 ↦ Ioo (-1 : ℝ) 1) := by
    ext x; simp only [Ω, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Ioo, abs_lt,
      Fin.forall_fin_two]; rfl
  have hΩ_open : IsOpen Ω := by
    rw [hΩ_pre]; exact (isOpen_set_pi (Set.toFinite _) fun _ _ ↦ isOpen_Ioo).preimage e.continuous
  have hΩ_cl : closure Ω = {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1} := by
    rw [hΩ_pre, ← e.preimage_closure, closure_pi_set]; ext x
    simp only [mem_preimage, mem_univ_pi, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1), mem_Icc,
      abs_le, Fin.forall_fin_two, mem_ofPred_eq]; rfl
  have hΩ_bdd : Bornology.IsBounded Ω :=
    (Metric.isBounded_closedBall (x := (0 : E)) (r := 2)).subset fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ 4 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        nlinarith [sq_abs (x 0), sq_abs (x 1), hx.1, hx.2, abs_nonneg (x 0), abs_nonneg (x 1)]
      nlinarith [norm_nonneg x]
  have hM_closed : IsClosed M_exit :=
    (isClosed_eq (continuous_abs.comp (EuclideanSpace.proj (0 : Fin 2)).continuous)
      continuous_const).inter
      (isClosed_le (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2)).continuous)
        continuous_const)
  have hM_fr : M_exit ⊆ frontier Ω := fun x hx ↦ ⟨hΩ_cl ▸ ⟨hx.1.le, hx.2⟩,
    fun hx_in ↦ by rw [hΩ_open.interior_eq] at hx_in; linarith [hx.1, hx_in.1]⟩
  refine ⟨hΩ_open, hΩ_cl, ⟨hΩ_open, hΩ_bdd, hM_closed, hM_fr⟩, ?_, ?_, ?_⟩
  · intro p _ x hx t₀; refine ⟨1, zero_lt_one, fun s hs hcl ↦ ?_⟩
    rw [hΩ_cl] at hcl; have h0 := planarSquare_coord0_eq p t₀ (t₀ + s) x
    rw [add_sub_cancel_left] at h0
    have habs : |x 0 * Real.exp s| = Real.exp s := by
      rw [abs_mul, hx.1, one_mul, abs_of_pos (Real.exp_pos s)]
    linarith [hcl.1, h0.symm ▸ habs, Real.one_lt_exp_iff.mpr hs.1]
  · intro p hp x hx t ht _ hmem; rw [hΩ_cl] at hx
    have h1 := planarSquare_coord1_bound hp ht.le hx.2; rw [Real.exp_zero] at h1
    have h1_lt : |nonautFlowGlobal (planarSquareField p) 0 x t 1| < 1 :=
      (mul_lt_iff_lt_one_right (Real.exp_pos t)).mp (by linarith [Real.one_lt_exp_iff.mpr ht])
    have hfr_cl := hmem.1.1; rw [hΩ_cl] at hfr_cl
    have hmem_int := hmem.1.2; rw [hΩ_open.interior_eq] at hmem_int
    exact hmem.2 ⟨le_antisymm hfr_cl.1 (not_lt.mp fun h0 ↦ hmem_int ⟨h0, h1_lt⟩), hfr_cl.2⟩
  · intro p₀ _ x₀ hx₀; rw [hΩ_cl] at hx₀
    have hx₀_0 : |x₀ 0| < 1 := lt_of_le_of_ne hx₀.1.1 fun h ↦ hx₀.2 ⟨h, hx₀.1.2⟩
    let δ₀ := (1 - |x₀ 0|) / 2; let a := (1 + |x₀ 0|) / 2; let ε₀ := (1 - a) / 2
    refine ⟨Icc 0 1, self_mem_nhdsWithin, δ₀, by dsimp [δ₀]; linarith, ε₀,
      by dsimp [ε₀, a]; linarith, fun p hp y hy hy_dist s hs ↦ ?_⟩
    rw [hΩ_cl] at hy ⊢
    have hy0_lt : |y 0| < a := by
      have hcomp : |y 0 - x₀ 0| ≤ dist y x₀ := by
        rw [dist_eq_norm, ← PiLp.sub_apply]
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x₀) (0 : Fin 2)
      have htri := (congrArg abs (by ring : y 0 = (y 0 - x₀ 0) + x₀ 0)).trans_le
        ((abs_add_le _ _).trans_eq (add_comm _ _))
      dsimp [a, δ₀] at *; linarith
    have h1m : 0 < 1 - ε₀ := by dsimp [ε₀, a]; linarith [abs_nonneg (x₀ 0)]
    have hadd := Real.add_one_le_exp (-ε₀); rw [Real.exp_neg] at hadd
    have hexp_s : Real.exp s ≤ (1 - ε₀)⁻¹ := (Real.exp_le_exp.mpr hs.2).trans
      ((le_inv_comm₀ (Real.exp_pos ε₀) h1m).mpr (by linarith))
    have ha_inv : a * (1 - ε₀)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h1m]; dsimp [ε₀, a]; linarith
    have h0_bound : |nonautFlowGlobal (planarSquareField p) 0 y s 0| ≤ 1 := by
      rw [planarSquare_coord0_eq p 0 s y, sub_zero, abs_mul, abs_of_pos (Real.exp_pos s)]
      exact (mul_le_mul hy0_lt.le hexp_s (Real.exp_pos s).le
        (by dsimp [a]; linarith [abs_nonneg (x₀ 0)])).trans ha_inv
    have hb := planarSquare_coord1_bound hp hs.1 hy.2; rw [Real.exp_zero] at hb
    exact ⟨h0_bound, (mul_le_iff_le_one_right (Real.exp_pos s)).mp
      (by linarith [Real.one_le_exp hs.1])⟩

/-- **Active 2D witness**: the planar forced hyperbolic system
`x₀' = x₀`, `x₁' = -x₁ + (1/4) * cos t` admits a `2π`-periodic solution in `(-1, 1)²`. -/
theorem exists_periodicSol_planarHyperbolicSquare :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      IsNonautPeriodicODESol (2 * Real.pi)
        (fun t (y : EuclideanSpace ℝ (Fin 2)) ↦
          WithLp.toLp 2 ![y 0, -y 1 + (1 / 4) * Real.cos t]) x ∧
      ∀ t : ℝ, |x t 0| < 1 ∧ |x t 1| < 1 := by
  let E := EuclideanSpace ℝ (Fin 2); obtain ⟨_, hΩ_cl, hblock⟩ := planarSquare_isBlock
  let Ω : Set E := {x | |x 0| < 1 ∧ |x 1| < 1}; let M_exit : Set E := {x | |x 0| = 1 ∧ |x 1| ≤ 1}
  let push : ℝ → E → E := fun r x ↦ x + WithLp.toLp 2 ![r * x 0, 0]
  let L_eq : E ≃L[ℝ] E :=
    { toFun := fun (y : E) ↦ WithLp.toLp 2 ![y 0, -y 1]
      invFun := fun (y : E) ↦ WithLp.toLp 2 ![y 0, -y 1]
      map_add' := fun a b ↦ by
        ext i; fin_cases i <;> [rfl; (change -(a 1 + b 1) = -a 1 + -b 1; ring)]
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> [rfl; (change -(c * a 1) = c * -a 1; ring)]
      left_inv := fun a ↦ by ext i; fin_cases i <;> [rfl; (change -(-a 1) = a 1; ring)]
      right_inv := fun a ↦ by ext i; fin_cases i <;> [rfl; (change -(-a 1) = a 1; ring)]
      continuous_toFun := continuous_toLp2 (EuclideanSpace.proj (0 : Fin 2)).continuous
        (EuclideanSpace.proj (1 : Fin 2)).continuous.neg
      continuous_invFun := continuous_toLp2 (EuclideanSpace.proj (0 : Fin 2)).continuous
        (EuclideanSpace.proj (1 : Fin 2)).continuous.neg }
  have hpush_cont : Continuous (uncurry push) := continuous_snd.add
    (continuous_toLp2 (continuous_fst.mul ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
      continuous_snd)) continuous_const)
  have hpush_out : ∀ r > 0, ∀ y ∈ M_exit, push r y ∉ closure Ω := fun r hr y hy hcl ↦ by
    rw [hΩ_cl] at hcl; have h0 : (push r y) 0 = (1 + r) * y 0 := by change y 0 + r * y 0 = _; ring
    have hcl0 := hcl.1; rw [h0, abs_mul, hy.1, mul_one, abs_of_pos (by linarith)] at hcl0; linarith
  have hF1_aut : ∀ t x, planarSquareField 1 t x = L_eq x := fun t x ↦ by
    ext i; fin_cases i <;> [rfl; (change -x 1 + (1 - 1) * _ = -x 1; ring)]
  have huniq_per : ∀ s ∈ Ioc 0 (2 * Real.pi), ∀ x ∈ closure Ω,
      (∀ u ∈ Icc 0 s, nonautFlowGlobal (planarSquareField 1) 0 x u ∈ closure Ω) →
        nonautFlowGlobal (planarSquareField 1) 0 x s = x → x = 0 := fun s hs x _ _ hfix ↦ by
    have hderiv := hasDerivAt_nonautFlowGlobal (continuous_uncurry_planarSquareField 1)
      (lipschitz_planarSquareField 1) 0 x
    have hd1 : ∀ u : ℝ, HasDerivAt (fun r ↦ nonautFlowGlobal (planarSquareField 1) 0 x r 1)
        (-(nonautFlowGlobal (planarSquareField 1) 0 x u 1)) u := fun u ↦
      (hasDerivAt_euclidCoord (hderiv u) 1).congr_deriv (by rw [hF1_aut]; rfl)
    have hgd : ∀ u : ℝ, HasDerivAt (fun r ↦ nonautFlowGlobal (planarSquareField 1) 0 x r 1 *
        Real.exp r) 0 u := fun u ↦ ((hd1 u).mul (Real.hasDerivAt_exp u)).congr_deriv (by ring)
    have hc := is_const_of_deriv_eq_zero (fun u ↦ (hgd u).differentiableAt)
      (fun u ↦ (hgd u).deriv) s 0
    dsimp only at hc; rw [nonautFlowGlobal_init, Real.exp_zero, mul_one] at hc
    have hγ₁ : nonautFlowGlobal (planarSquareField 1) 0 x s 1 = x 1 * Real.exp (-s) := by
      rw [show nonautFlowGlobal (planarSquareField 1) 0 x s 1 =
          (nonautFlowGlobal (planarSquareField 1) 0 x s 1 * Real.exp s) * Real.exp (-s) by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one], hc]
    have h0_eq : x 0 * Real.exp s = x 0 := by
      have h0 := planarSquare_coord0_eq 1 0 s x; rw [sub_zero] at h0; rw [← h0, hfix]
    have h1_eq : x 1 * Real.exp (-s) = x 1 := by rw [← hγ₁, hfix]
    have hx0 : x 0 = 0 := by nlinarith [Real.one_lt_exp_iff.mpr hs.1]
    have hx1 : x 1 = 0 := by nlinarith [Real.exp_lt_one_iff.mpr (by linarith [hs.1] : -s < 0)]
    ext i; fin_cases i <;> simp [hx0, hx1]
  obtain ⟨y, hy_per, hy_mem⟩ := exists_periodicSol_in_open_of_isolatingBlock_homotopy
    (T := 2 * Real.pi) (L := 1) (F := planarSquareField) (v₁ := L_eq) (Ω := Ω)
    (M_exit := M_exit) (push := push) (xStar := 0) (L_eq := L_eq) (by positivity)
    continuous_planarSquareField.continuousOn (fun p _ ↦ lipschitz_planarSquareField p)
    (fun t y ↦ by ext i; fin_cases i <;> simp [planarSquareField]) hF1_aut hblock hpush_cont
    (by ext x i; fin_cases i <;> [change x 0 + 0 * x 0 = x 0; change x 1 + 0 = x 1] <;> ring)
    hpush_out (by change |(0 : E) 0| < 1 ∧ |(0 : E) 1| < 1; simp) huniq_per (map_zero L_eq)
    (fun x _ hv0 ↦ L_eq.injective (by simpa using hv0)) L_eq.hasFDerivAt
  exact ⟨y, by simpa [planarSquareField] using hy_per, hy_mem⟩

/-- **Sharpness witness**: `v(x) = 1` admits `(Ioo (-1) 1, {1})` as a strict isolating block. -/
theorem isParamStrictIsolatingBlock_constOne_Ioo :
    IsParamStrictIsolatingBlock (fun (_ : Unit) (_ : ℝ) (_ : ℝ) ↦ (1 : ℝ))
      univ (Ioo (-1 : ℝ) 1) {1} := by
  let F : ℝ → ℝ → ℝ := fun _ _ ↦ (1 : ℝ)
  have hflow (t₀ x t : ℝ) : nonautFlowGlobal F t₀ x t = x + (t - t₀) :=
    (eq_nonautFlowGlobal_of_hasDerivAt continuous_const (K := 0) (fun _ _ _ ↦ by norm_num [F])
      (γ := fun r ↦ x + (r - t₀)) (by ring)
      (fun r ↦ ((hasDerivAt_id' r).sub_const t₀).const_add x) t).symm
  have hcl : closure (Ioo (-1 : ℝ) 1) = Icc (-1 : ℝ) 1 := closure_Ioo (by norm_num)
  have hfr : frontier (Ioo (-1 : ℝ) 1) = {-1, 1} := frontier_Ioo (by norm_num)
  refine ⟨⟨isOpen_Ioo, isBounded_Ioo _ _, isClosed_singleton, fun _ hx ↦ hfr ▸ Or.inr hx⟩,
    ?_, ?_, ?_⟩
  · rintro _ _ x hx t₀; rw [mem_singleton_iff.mp hx]
    exact ⟨1, zero_lt_one, fun s hs hmem ↦ by
      rw [hcl, hflow, add_sub_cancel_left] at hmem; linarith [hs.1, hmem.2]⟩
  · rintro _ _ x hx t ht _ hmem; rw [hcl] at hx; rw [hfr, hflow, sub_zero] at hmem
    rcases hmem.1 with hneg | hpos
    · linarith [hx.1, ht]
    · exact hmem.2 hpos
  · rintro _ _ x₀ ⟨hx₀_cl, hx₀_ne⟩; rw [hcl] at hx₀_cl
    have hx₀_lt : x₀ < 1 := lt_of_le_of_ne hx₀_cl.2 hx₀_ne; let δ₀ := (1 - x₀) / 2
    refine ⟨univ, univ_mem, δ₀, by dsimp [δ₀]; linarith, δ₀, by dsimp [δ₀]; linarith,
      fun _ _ y hy hy_dist s hs ↦ ?_⟩
    rw [hcl] at hy ⊢; rw [hflow, sub_zero]
    have hyd : y - x₀ < δ₀ := (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hy_dist)
    exact ⟨by linarith [hy.1, hs.1], by dsimp [δ₀] at *; linarith [hs.2]⟩

/-- **Sharpness counterexample**: `v(x) = 1` on `ℝ` has no `T`-periodic solution (`T > 0`) in
`(-1, 1)`. -/
theorem not_exists_periodicSol_constOne_Ioo {T : ℝ} (hT : 0 < T) :
    ¬ ∃ x : ℝ → ℝ,
      IsNonautPeriodicODESol T (fun _ _ ↦ (1 : ℝ)) x ∧ ∀ t : ℝ, x t ∈ Ioo (-1 : ℝ) 1 := by
  rintro ⟨x, ⟨hx_per, hx_deriv⟩, _⟩
  have hgd : ∀ t : ℝ, HasDerivAt (fun s ↦ x s - s) 0 t := fun t ↦
    ((hx_deriv t).sub (hasDerivAt_id t)).congr_deriv (sub_self 1)
  have hc := is_const_of_deriv_eq_zero (fun t ↦ (hgd t).differentiableAt)
    (fun t ↦ (hgd t).deriv) T 0
  have hper0 : x T = x 0 := by simpa using hx_per 0
  linarith

end Witnesses

end ODE
