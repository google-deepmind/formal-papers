module

public import PaperLib.Analysis.PDE.OnePhaseStefan.Defs

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parabolic Minimum Principle, Interface Monotonicity, and Enthalpy Conservation

Core qualitative and conservation laws for classical solutions of the one-dimensional one-phase
Stefan free-boundary problem under standard Lean axioms (zero megatheorem dependencies):

1. **Curvilinear slab compactness and retracted moving-boundary Leibniz integration**:
   `PDE.stefanSlab`, `PDE.isCompact_stefanSlab`, and `PDE.integral_retracted_upper_sub_eq`.
2. **Weak parabolic minimum principle** (`PDE.IsOnePhaseStefanSolution.le_temp_of_nonneg_flux`):
   under $\alpha > 0$, $k > 0$, $T_0 \ge T_{\mathrm{m}}$ on $[0, s_0]$, and piecewise continuous
   $q \ge 0$ on $[0, \infty)$, every classical solution satisfies $T \ge T_{\mathrm{m}}$ on
   $\overline{\Omega}_s$.
3. **Boundary gradient sign and interface monotonicity**:
   `PDE.IsOnePhaseStefanSolution.derivWithin_T_interface_nonpos`,
   `PDE.IsOnePhaseStefanSolution.derivWithin_s_nonneg`,
   `PDE.IsOnePhaseStefanSolution.monotoneOn_s`, and `PDE.IsOnePhaseStefanSolution.le_s`.
4. **Global integral and differential enthalpy conservation**:
   `PDE.IsOnePhaseStefanSolution.stefanTotalEnthalpy_sub_zero_eq_integral`,
   `PDE.IsOnePhaseStefanSolution.hasDerivWithinAt_stefanTotalEnthalpy`,
   `PDE.IsOnePhaseStefanSolution.hasDerivAt_stefanTotalEnthalpy`, and
   `PDE.IsOnePhaseStefanSolution.s_le_linear_of_flux_le`.
5. **Unconditional stationary-equilibrium uniqueness and negative-flux sharpness**:
   `PDE.eq_stationary_of_zero_flux` and `PDE.not_temp_ge_of_const_neg_flux`.

## Main declarations

- `PDE.stefanSlab`, `PDE.isCompact_stefanSlab`, `PDE.integral_retracted_upper_sub_eq`.
- `PDE.IsOnePhaseStefanSolution.le_temp_of_nonneg_flux`: weak parabolic minimum principle.
- `PDE.IsOnePhaseStefanSolution.derivWithin_T_interface_nonpos`,
  `PDE.IsOnePhaseStefanSolution.derivWithin_s_nonneg`,
  `PDE.IsOnePhaseStefanSolution.monotoneOn_s`,
  `PDE.IsOnePhaseStefanSolution.le_s`: interface gradient sign and monotonicity.
- `PDE.IsOnePhaseStefanSolution.stefanTotalEnthalpy_sub_zero_eq_integral`,
  `PDE.IsOnePhaseStefanSolution.hasDerivWithinAt_stefanTotalEnthalpy`,
  `PDE.IsOnePhaseStefanSolution.hasDerivAt_stefanTotalEnthalpy`,
  `PDE.IsOnePhaseStefanSolution.s_le_linear_of_flux_le`: global enthalpy balance and linear
  interface upper bound.
- `PDE.eq_stationary_of_zero_flux`, `PDE.not_temp_ge_of_const_neg_flux`:
  stationary equilibrium uniqueness and negative-flux sharpness witness.

## References

* Shumon Koga, Cenk Demir, Miroslav Krstic, *Event-Triggered Safe Stabilizing Boundary Control
  for the Stefan PDE System with Actuator Dynamics*, arXiv:2210.01454 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace PDE

open Filter MeasureTheory Set
open scoped Topology

/-! ### Curvilinear slabs, 1D extremum calculus helpers, and retracted Leibniz integration -/

section SlabAndCalculusHelpers

/-- The compact curvilinear space-time slab
$\{(x, t) \in \mathbb{R}^2 \mid t \in [t_1, t_2],\; x \in [0, s(t)]\}$. -/
def stefanSlab (s : ℝ → ℝ) (t₁ t₂ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Set.Icc t₁ t₂ ∧ p.1 ∈ Set.Icc 0 (s p.2)}

lemma stefanSlab_def (s : ℝ → ℝ) (t₁ t₂ : ℝ) :
    stefanSlab s t₁ t₂ = {p | p.2 ∈ Set.Icc t₁ t₂ ∧ p.1 ∈ Set.Icc 0 (s p.2)} := rfl

@[simp, grind =] lemma mem_stefanSlab_iff {s : ℝ → ℝ} {t₁ t₂ : ℝ} {p : ℝ × ℝ} :
    p ∈ stefanSlab s t₁ t₂ ↔ p.2 ∈ Set.Icc t₁ t₂ ∧ p.1 ∈ Set.Icc 0 (s p.2) := Iff.rfl

/-- If $0 \le t_1$, `stefanSlab s t₁ t₂` is contained in `stefanClosedDomain s`. -/
lemma stefanSlab_subset_stefanClosedDomain {s : ℝ → ℝ} {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) :
    stefanSlab s t₁ t₂ ⊆ stefanClosedDomain s := fun _ hp ↦ ⟨ht₁.trans hp.1.1, hp.2⟩

/-- If $0 < t_1$, `stefanSlab s t₁ t₂` is contained in `stefanPosTimeDomain s`. -/
lemma stefanSlab_subset_stefanPosTimeDomain {s : ℝ → ℝ} {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) :
    stefanSlab s t₁ t₂ ⊆ stefanPosTimeDomain s := fun _ hp ↦ ⟨ht₁.trans_le hp.1.1, hp.2⟩

/-- Whenever $t_1 \le t_2$ and $s$ is continuous on $[t_1, t_2]$, `stefanSlab s t₁ t₂` is compact
in $\mathbb{R} \times \mathbb{R}$. -/
theorem isCompact_stefanSlab {s : ℝ → ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hs : ContinuousOn s (Set.Icc t₁ t₂)) : IsCompact (stefanSlab s t₁ t₂) := by
  obtain ⟨tmax, _, htmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t₁, left_mem_Icc.mpr ht⟩ hs
  set B : ℝ := max 0 (s tmax)
  let rect : Set (ℝ × ℝ) := Set.Icc 0 B ×ˢ Set.Icc t₁ t₂
  have hfg : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 - s p.2) rect :=
    continuousOn_fst.sub (hs.comp continuousOn_snd mapsTo_snd_prod)
  have hclosed : IsClosed (rect ∩ (fun p : ℝ × ℝ ↦ p.1 - s p.2) ⁻¹' Set.Iic 0) :=
    hfg.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_Iic
  have heq : stefanSlab s t₁ t₂ = rect ∩ (fun p : ℝ × ℝ ↦ p.1 - s p.2) ⁻¹' Set.Iic 0 := by
    ext ⟨x, t⟩
    simp only [mem_stefanSlab_iff, rect, mem_inter_iff, mem_prod, mem_Icc, mem_preimage, mem_Iic,
      sub_nonpos]
    exact ⟨fun ⟨ht_m, hx0, hxs⟩ ↦ ⟨⟨⟨hx0, hxs.trans
        ((isMaxOn_iff.mp htmax t ht_m).trans (le_max_right 0 _))⟩, ht_m⟩, hxs⟩,
      fun ⟨⟨⟨hx0, _⟩, ht_m⟩, hxs⟩ ↦ ⟨ht_m, hx0, hxs⟩⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed inter_subset_left

private lemma nonneg_of_forall_pos_ge_neg_mul {u C : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → -ε * C ≤ u) : 0 ≤ u := by
  by_contra! hu
  set ε : ℝ := (-u) / (2 * (|C| + 1))
  have hε : 0 < ε := div_pos (neg_pos.mpr hu) (by positivity)
  have hle := h ε hε
  have hC1 : |C| + 1 ≠ 0 := by positivity
  have hmul : ε * C ≤ (-u) / 2 := calc
    ε * C ≤ ε * (|C| + 1) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self C]) hε.le
    _ = (-u) / 2 := by dsimp [ε]; field_simp [hC1]
  linarith

private lemma derivWithin_Icc_left_nonneg_of_isMinOn {g : ℝ → ℝ} {a b g' : ℝ}
    (hab : a < b) (hmin : IsMinOn g (Set.Icc a b) a)
    (hd : HasDerivWithinAt g g' (Set.Icc a b) a) : 0 ≤ g' := by
  have hne : (𝓝[Set.Ioo a b] a).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hab.ne ▸ left_mem_Icc.mpr hab.le)
  have htend : Tendsto (slope g a) (𝓝[Set.Ioo a b] a) (𝓝 g') :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono a fun x hx ↦ ⟨⟨hx.1.le, hx.2.le⟩, hx.1.ne'⟩)
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hmin ⟨hx.1.le, hx.2.le⟩)) (sub_pos.mpr hx.1).le

private lemma derivWithin_Icc_right_nonpos_of_isMinOn {g : ℝ → ℝ} {a b g' : ℝ}
    (hab : a < b) (hmin : IsMinOn g (Set.Icc a b) b)
    (hd : HasDerivWithinAt g g' (Set.Icc a b) b) : g' ≤ 0 := by
  have hne : (𝓝[Set.Ioo a b] b).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hab.ne ▸ right_mem_Icc.mpr hab.le)
  have htend : Tendsto (slope g b) (𝓝[Set.Ioo a b] b) (𝓝 g') :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono b fun x hx ↦ ⟨⟨hx.1.le, hx.2.le⟩, hx.2.ne⟩)
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmin ⟨hx.1.le, hx.2.le⟩))
    (sub_neg.mpr hx.2).le

private lemma second_deriv_nonneg_of_isMinOn_Ioo {g gx : ℝ → ℝ} {a b x₀ gxx : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (hmin : IsMinOn g (Set.Ioo a b) x₀)
    (hg : ∀ x ∈ Set.Ioo a b, HasDerivAt g (gx x) x) (hgx : HasDerivAt gx gxx x₀) :
    0 ≤ gxx := by
  have hgx0 : gx x₀ = 0 :=
    (hmin.isLocalMin (Ioo_mem_nhds hx₀.1 hx₀.2)).hasDerivAt_eq_zero (hg x₀ hx₀)
  by_contra! hneg
  obtain ⟨δ, hδ, hslope_neg⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp
      ((hasDerivAt_iff_tendsto_slope.mp hgx).eventually (Iio_mem_nhds hneg)))
  set η : ℝ := min (δ / 2) ((b - x₀) / 2)
  have hη : 0 < η := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hx₀.2))
  set x₁ : ℝ := x₀ + η
  have hx₁_lt : x₀ < x₁ := by dsimp [x₁]; linarith
  have hsub : Set.Icc x₀ x₁ ⊆ Set.Ioo a b := fun y hy ↦
    ⟨hx₀.1.trans_le hy.1, hy.2.trans_lt (by
      have : η ≤ (b - x₀) / 2 := min_le_right _ _; dsimp [x₁]; linarith [hx₀.2])⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g gx hx₁_lt
    (fun y hy ↦ (hg y (hsub hy)).continuousAt.continuousWithinAt)
    (fun y hy ↦ hg y (hsub ⟨hy.1.le, hy.2.le⟩))
  have hc_dist : dist c x₀ < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]
    have : η ≤ δ / 2 := min_le_left _ _; dsimp [x₁] at hc_mem; linarith [hc_mem.2]
  have hsl : slope gx x₀ c < 0 := hslope_neg hc_dist hc_mem.1.ne'
  rw [slope_def_field, hgx0, sub_zero, div_lt_iff₀ (sub_pos.mpr hc_mem.1), zero_mul] at hsl
  have hdiff_neg : g x₁ - g x₀ < 0 := by
    have h := (div_lt_iff₀ (sub_pos.mpr hx₁_lt)).mp (hc_eq ▸ hsl)
    linarith
  have hge : g x₀ ≤ g x₁ := isMinOn_iff.mp hmin x₁ (hsub ⟨hx₁_lt.le, le_rfl⟩)
  linarith

private lemma finset_interval_induction {P : ℝ → ℝ → Prop} (D : Finset ℝ)
    (hrefl : ∀ a : ℝ, 0 ≤ a → P a a)
    (hstep : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a < b → (∀ τ ∈ Set.Ioo a b, τ ∉ D) → P a b)
    (htrans : ∀ ⦃a c b : ℝ⦄, 0 ≤ a → a ≤ c → c ≤ b → P a c → P c b → P a b) :
    ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → P a b := by
  classical
  have hmain : ∀ (n : ℕ) ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b →
      (D.filter fun τ ↦ a < τ ∧ τ < b).card = n → P a b := by
    intro n
    refine Nat.strong_induction_on n fun n ih a b ha hab hcard ↦ ?_
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact hrefl a ha
    · set B : Finset ℝ := D.filter fun τ ↦ a < τ ∧ τ < b
      rcases B.eq_empty_or_nonempty with hemp | ⟨c, hc⟩
      · refine hstep ha hlt fun τ hτ htD ↦ ?_
        have : τ ∈ B := Finset.mem_filter.mpr ⟨htD, hτ.1, hτ.2⟩
        rw [hemp] at this; exact Finset.notMem_empty τ this
      · obtain ⟨_, hac, hcb⟩ := Finset.mem_filter.mp hc
        let B₁ : Finset ℝ := D.filter fun τ ↦ a < τ ∧ τ < c
        let B₂ : Finset ℝ := D.filter fun τ ↦ c < τ ∧ τ < b
        have hlt₁ : B₁.card < n := by
          rw [← hcard]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun τ hτ ↦ ?_, ?_⟩)
          · obtain ⟨hτD, h1, h2⟩ := Finset.mem_filter.mp hτ
            exact Finset.mem_filter.mpr ⟨hτD, h1, h2.trans hcb⟩
          · intro heq; exact (lt_irrefl c) (Finset.mem_filter.mp (heq ▸ hc)).2.2
        have hlt₂ : B₂.card < n := by
          rw [← hcard]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun τ hτ ↦ ?_, ?_⟩)
          · obtain ⟨hτD, h1, h2⟩ := Finset.mem_filter.mp hτ
            exact Finset.mem_filter.mpr ⟨hτD, hac.trans h1, h2⟩
          · intro heq; exact (lt_irrefl c) (Finset.mem_filter.mp (heq ▸ hc)).2.1
        exact htrans ha hac.le hcb.le (ih B₁.card hlt₁ ha hac.le rfl)
          (ih B₂.card hlt₂ (ha.trans hac.le) hcb.le rfl)
  exact fun a b ha hab ↦ hmain _ ha hab rfl

/-- Retracted moving-upper-limit Leibniz integral identity on `stefanOpenDomain s`: for any
$0 < t_1 \le t_2$, any $\delta > 0$ with $2 \delta < s(\tau)$ on $[t_1, t_2]$, and any
$\Phi, \Phi_t$ jointly continuous on `stefanOpenDomain s` with $\partial_\tau \Phi = \Phi_t$,
$\int_\delta^{s(t_2)-\delta} \Phi(x, t_2)\,\mathrm{d}x - \int_\delta^{s(t_1)-\delta} \Phi(x,
t_1)\,\mathrm{d}x = \int_{t_1}^{t_2} \bigl(\Phi(s(\tau)-\delta, \tau)\,s'(\tau) +
\int_\delta^{s(\tau)-\delta} \Phi_t(x, \tau)\,\mathrm{d}x\bigr)\,\mathrm{d}\tau$. -/
theorem integral_retracted_upper_sub_eq {Φ Φt : ℝ → ℝ → ℝ} {s s' : ℝ → ℝ} {t₁ t₂ δ : ℝ}
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (hδ : 0 < δ)
    (hs_cont : ContinuousOn s (Set.Icc t₁ t₂))
    (hs_deriv : ∀ τ ∈ Set.Icc t₁ t₂, HasDerivWithinAt s (s' τ) (Set.Icc t₁ t₂) τ)
    (hs'_cont : ContinuousOn s' (Set.Icc t₁ t₂))
    (hδ_lt : ∀ τ ∈ Set.Icc t₁ t₂, 2 * δ < s τ)
    (hΦ : ContinuousOn (Function.uncurry Φ) (stefanOpenDomain s))
    (hΦt : ContinuousOn (Function.uncurry Φt) (stefanOpenDomain s))
    (hdΦ : ∀ τ ∈ Set.Icc t₁ t₂, ∀ x ∈ Set.Ioo 0 (s τ), HasDerivAt (fun u ↦ Φ x u) (Φt x τ) τ) :
    (∫ x in δ..(s t₂ - δ), Φ x t₂) - (∫ x in δ..(s t₁ - δ), Φ x t₁) =
      ∫ τ in t₁..t₂, (Φ (s τ - δ) τ * s' τ + ∫ x in δ..(s τ - δ), Φt x τ) := by
  rcases eq_or_lt_of_le ht₁₂ with rfl | ht_lt
  · simp
  obtain ⟨η, hη, hs_osc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hs_cont) (δ / 2) (half_pos hδ)
  obtain ⟨n, hn⟩ := exists_nat_gt ((t₂ - t₁) / η)
  set N : ℕ := n + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hstep_pos : 0 < (t₂ - t₁) / (N : ℝ) := div_pos (sub_pos.mpr ht_lt) hN_pos
  have hstep_lt : (t₂ - t₁) / (N : ℝ) < η := by
    rw [div_lt_iff₀ hN_pos]
    have hn' : t₂ - t₁ < (n : ℝ) * η := (div_lt_iff₀ hη).mp hn
    have : (n : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self n
    nlinarith
  let r : ℕ → ℝ := fun j ↦ t₁ + (j : ℝ) * ((t₂ - t₁) / (N : ℝ))
  let I : ℝ → ℝ := fun τ ↦ ∫ x in δ..(s τ - δ), Φ x τ
  let g : ℝ → ℝ := fun τ ↦ Φ (s τ - δ) τ * s' τ + ∫ x in δ..(s τ - δ), Φt x τ
  have hpiece : ∀ j < N,
      I (r (j + 1)) - I (r j) = ∫ τ in (r j)..(r (j + 1)), g τ ∧
        IntervalIntegrable g volume (r j) (r (j + 1)) := by
    intro j hj
    set a : ℝ := r j; set b : ℝ := r (j + 1)
    have hab : a < b := by dsimp [a, b, r]; push_cast; linarith
    have ha_ge : t₁ ≤ a := by
      dsimp [a, r]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hstep_pos.le)
    have hb_le : b ≤ t₂ := by
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
      have hmul : ((j + 1 : ℕ) : ℝ) * ((t₂ - t₁) / (N : ℝ)) ≤ (N : ℝ) * ((t₂ - t₁) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hj1 hstep_pos.le
      have hcancel : t₁ + (N : ℝ) * ((t₂ - t₁) / (N : ℝ)) = t₂ := by field_simp [hN_pos.ne']; ring
      dsimp [b, r]; linarith
    have hJ_sub : Set.Icc a b ⊆ Set.Icc t₁ t₂ := fun τ hτ ↦ ⟨ha_ge.trans hτ.1, hτ.2.trans hb_le⟩
    have hba_lt : b - a < η := by
      have : b - a = (t₂ - t₁) / (N : ℝ) := by dsimp [a, b, r]; push_cast; ring
      rwa [this]
    obtain ⟨τmax, hτmax_mem, hτmax_le⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩ (hs_cont.mono hJ_sub)
    set Mj : ℝ := s τmax
    have hMj_lt : ∀ τ ∈ Set.Icc a b, Mj - δ < s τ := fun τ hτ ↦ by
      have hdist : dist τmax τ < η := by
        rw [Real.dist_eq]
        exact (abs_sub_le_iff.mpr ⟨by linarith [hτmax_mem.2, hτ.1],
          by linarith [hτ.2, hτmax_mem.1]⟩).trans_lt hba_lt
      have hosc : |Mj - s τ| < δ / 2 := by
        simpa [Mj, Real.dist_eq] using hs_osc τmax (hJ_sub hτmax_mem) τ (hJ_sub hτ) hdist
      linarith [(abs_lt.mp hosc).2]
    have hδ_mem : δ ∈ Set.Icc δ (Mj - δ) :=
      ⟨le_rfl, by linarith [hδ_lt τmax (hJ_sub hτmax_mem)]⟩
    have hsδ_maps : MapsTo (fun τ ↦ s τ - δ) (Set.Icc a b) (Set.Icc δ (Mj - δ)) :=
      fun τ hτ ↦ ⟨by linarith [hδ_lt τ (hJ_sub hτ)], sub_le_sub_right
        (isMaxOn_iff.mp hτmax_le τ hτ) δ⟩
    have hrect_open : Set.Icc δ (Mj - δ) ×ˢ Set.Icc a b ⊆ stefanOpenDomain s :=
      fun ⟨x, τ⟩ ⟨hx, hτ⟩ ↦ ⟨ht₁.trans_le (hJ_sub hτ).1, hδ.trans_le hx.1,
        hx.2.trans_lt (hMj_lt τ hτ)⟩
    have hΦ_rect := hΦ.mono hrect_open
    have hΦt_rect := hΦt.mono hrect_open
    have hsδ_cont : ContinuousOn (fun τ ↦ s τ - δ) (Set.Icc a b) :=
      (hs_cont.mono hJ_sub).sub continuousOn_const
    have hI_cont : ContinuousOn I (Set.Icc a b) :=
      intervalIntegral.continuousOn_integral_upper_of_continuousOn hΦ_rect hδ_mem hsδ_cont hsδ_maps
    have hg_cont : ContinuousOn g (Set.Icc a b) :=
      ((hΦ_rect.comp (hsδ_cont.prodMk continuousOn_id) fun τ hτ ↦ ⟨hsδ_maps hτ, hτ⟩).mul
        (hs'_cont.mono hJ_sub)).add
        (intervalIntegral.continuousOn_integral_upper_of_continuousOn hΦt_rect hδ_mem hsδ_cont
          hsδ_maps)
    have hI_deriv : ∀ τ ∈ Set.Ioo a b, HasDerivAt I (g τ) τ := fun τ hτ ↦ by
      have hτ_Icc : τ ∈ Set.Icc a b := ⟨hτ.1.le, hτ.2.le⟩
      exact (intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn hΦ_rect hΦt_rect
        (fun x hx u hu ↦ (hdΦ u (hJ_sub hu) x ⟨hδ.trans_le hx.1,
          hx.2.trans_lt (hMj_lt u hu)⟩).hasDerivWithinAt)
        hδ_mem hτ_Icc (Eventually.mp eventually_mem_nhdsWithin
          (Eventually.of_forall fun u hu ↦ hsδ_maps hu))
        (((hs_deriv τ (hJ_sub hτ_Icc)).mono hJ_sub).sub_const δ)).hasDerivAt
        (Icc_mem_nhds hτ.1 hτ.2)
    have hg_int : IntervalIntegrable g volume a b := hg_cont.intervalIntegrable_of_Icc hab.le
    exact ⟨(intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hI_cont hI_deriv
      hg_int).symm, hg_int⟩
  have htel : ∀ k ≤ N,
      I (r k) - I (r 0) = ∫ τ in (r 0)..(r k), g τ ∧
        IntervalIntegrable g volume (r 0) (r k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      obtain ⟨heq_m, hint_m⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨heq_step, hint_step⟩ := hpiece m (Nat.lt_of_succ_le hk)
      refine ⟨?_, hint_m.trans hint_step⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_m hint_step, ← heq_m, ← heq_step]
      ring
  obtain ⟨heq_N, _⟩ := htel N le_rfl
  have hr0 : r 0 = t₁ := by simp [r]
  have hrN : r N = t₂ := by dsimp [r]; field_simp [hN_pos.ne']; ring
  rwa [hr0, hrN] at heq_N

end SlabAndCalculusHelpers

/-! ### Weak parabolic minimum principle -/

section MinimumPrinciple

variable {α β k Tm s₀ : ℝ} {T₀ q : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}

/-- Single-slab parabolic minimum principle: on $[t_1, t_2]$ ($0 \le t_1 < t_2$), if
$T(\cdot, t_1) \ge T_{\mathrm{m}}$ on $[0, s(t_1)]$ and $q$ is continuous and nonnegative at every
$\tau \in (t_1, t_2]$, then $T(x, t) \ge T_{\mathrm{m}}$ on `stefanSlab s t₁ t₂`. -/
theorem IsOnePhaseStefanSolution.le_temp_on_slab_of_continuousAt_flux
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s)
    (hα : 0 < α) (hk : 0 < k) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ < t₂)
    (hinit : ∀ x ∈ Set.Icc 0 (s t₁), Tm ≤ T x t₁)
    (hflux : ∀ τ ∈ Set.Ioc t₁ t₂, ContinuousAt q τ ∧ 0 ≤ q τ) :
    ∀ p ∈ stefanSlab s t₁ t₂, Tm ≤ T p.1 p.2 := by
  obtain ⟨Tx, Txx, Tt, _, _, _, _, hint, _, hleft⟩ := hsol.exists_derivatives
  have hs_Icc : ContinuousOn s (Set.Icc t₁ t₂) :=
    hsol.continuousOn_s.mono fun τ hτ ↦ ht₁.trans hτ.1
  have hK_comp : IsCompact (stefanSlab s t₁ t₂) := isCompact_stefanSlab ht₁₂.le hs_Icc
  obtain ⟨tmax, _, htmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨t₁, left_mem_Icc.mpr ht₁₂.le⟩ hs_Icc
  set B : ℝ := s tmax
  intro p₀ hp₀
  suffices hdiff : 0 ≤ T p₀.1 p₀.2 - Tm by linarith
  refine nonneg_of_forall_pos_ge_neg_mul (C := B + (p₀.2 - t₁)) fun ε hε ↦ ?_
  let w : ℝ × ℝ → ℝ := fun p ↦ (T p.1 p.2 - Tm) + ε * ((p.2 - t₁) - p.1)
  have hw_cont : ContinuousOn w (stefanSlab s t₁ t₂) :=
    ((hsol.continuousOn_T.mono (stefanSlab_subset_stefanClosedDomain ht₁)).sub
      continuousOn_const).add
      (continuousOn_const.mul ((continuousOn_snd.sub continuousOn_const).sub continuousOn_fst))
  obtain ⟨⟨xs, ts⟩, hmem_s, hmin_s⟩ := hK_comp.exists_isMinOn ⟨p₀, hp₀⟩ hw_cont
  have hts_lo : t₁ ≤ ts := hmem_s.1.1
  have hts_hi : ts ≤ t₂ := hmem_s.1.2
  have hx0_s : 0 ≤ xs := hmem_s.2.1
  have hxs_hi : xs ≤ s ts := hmem_s.2.2
  have hw_le : w (xs, ts) ≤ w p₀ := isMinOn_iff.mp hmin_s p₀ hp₀
  have hxs_le_B : xs ≤ B := hxs_hi.trans (isMaxOn_iff.mp htmax ts ⟨hts_lo, hts_hi⟩)
  have hw_ge_bound : -ε * B ≤ w (xs, ts) := by
    rcases eq_or_lt_of_le hts_lo with hts_eq | hts_gt
    · rw [← hts_eq] at hxs_hi ⊢
      have hT_ge : 0 ≤ T xs t₁ - Tm := sub_nonneg.mpr (hinit xs ⟨hx0_s, hxs_hi⟩)
      dsimp [w]; nlinarith
    · have hts_pos : 0 < ts := ht₁.trans_lt hts_gt
      rcases eq_or_lt_of_le hxs_hi with hxs_eq | hxs_lt
      · rw [hxs_eq]
        have hTs : T (s ts) ts = Tm := hsol.interface_eq hts_pos.le
        have hs_le_B : s ts ≤ B := isMaxOn_iff.mp htmax ts ⟨hts_lo, hts_hi⟩
        dsimp [w]; rw [hTs, sub_self, zero_add]; nlinarith
      · rcases eq_or_lt_of_le hx0_s with hx0_eq | hxs_pos
        · exfalso
          rw [← hx0_eq] at hmin_s
          obtain ⟨hq_at, hq_nn⟩ := hflux ts ⟨hts_gt, hts_hi⟩
          obtain ⟨_, hd0, hfk⟩ := hleft ts hts_pos hq_at
          have hTx0_le : Tx 0 ts ≤ 0 := by
            have : Tx 0 ts = -q ts / k := by rw [eq_div_iff hk.ne']; linarith
            rw [this]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hk.le
          have hdw0 : HasDerivWithinAt (fun y ↦ w (y, ts)) (Tx 0 ts - ε)
              (Set.Icc 0 (s ts)) 0 := by
            have hlin : HasDerivWithinAt (fun y : ℝ ↦ ε * ((ts - t₁) - y)) (-ε)
                (Set.Icc 0 (s ts)) 0 := by
              simpa using (((hasDerivWithinAt_id 0 (Set.Icc 0 (s ts))).const_sub
                (ts - t₁)).const_mul ε)
            exact (hd0.sub_const Tm).add hlin
          have hmin0 : IsMinOn (fun y ↦ w (y, ts)) (Set.Icc 0 (s ts)) 0 :=
            fun y hy ↦ isMinOn_iff.mp hmin_s (y, ts) ⟨⟨hts_lo, hts_hi⟩, hy⟩
          linarith [derivWithin_Icc_left_nonneg_of_isMinOn (hsol.s_pos hts_pos.le) hmin0 hdw0]
        · exfalso
          have hmin_x : IsMinOn (fun y ↦ w (y, ts)) (Set.Ioo 0 (s ts)) xs :=
            fun y hy ↦ isMinOn_iff.mp hmin_s (y, ts) ⟨⟨hts_lo, hts_hi⟩, hy.1.le, hy.2.le⟩
          have hdw_x : ∀ y ∈ Set.Ioo 0 (s ts),
              HasDerivAt (fun z ↦ w (z, ts)) (Tx y ts - ε) y := fun y hy ↦ by
            have hlin : HasDerivAt (fun z : ℝ ↦ ε * ((ts - t₁) - z)) (-ε) y := by
              simpa using (((hasDerivAt_id y).const_sub (ts - t₁)).const_mul ε)
            exact ((hint ts hts_pos y hy).1.sub_const Tm).add hlin
          have hdwx_xx : HasDerivAt (fun y ↦ Tx y ts - ε) (Txx xs ts) xs :=
            (hint ts hts_pos xs ⟨hxs_pos, hxs_lt⟩).2.1.sub_const ε
          have hTxx_nn : 0 ≤ Txx xs ts :=
            second_deriv_nonneg_of_isMinOn_Ioo ⟨hxs_pos, hxs_lt⟩ hmin_x hdw_x hdwx_xx
          obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.mp
            ((hsol.isOpen_stefanOpenDomain).mem_nhds (x := (xs, ts)) ⟨hts_pos, hxs_pos, hxs_lt⟩)
          set δ : ℝ := min (δ₀ / 2) ((ts - t₁) / 2)
          have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (half_pos (sub_pos.mpr hts_gt))
          have hmin_t : IsMinOn (fun τ ↦ w (xs, τ)) (Set.Icc (ts - δ) ts) ts := fun τ hτ ↦ by
            have hdist : dist (xs, τ) (xs, ts) < δ₀ := by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
                abs_of_nonpos (sub_nonpos.mpr hτ.2)]
              have : δ ≤ δ₀ / 2 := min_le_left _ _; linarith [hτ.1]
            obtain ⟨_, hx_mem⟩ := hball hdist
            have hτ_ge : t₁ ≤ τ := by
              have : δ ≤ (ts - t₁) / 2 := min_le_right _ _; linarith [hτ.1]
            exact isMinOn_iff.mp hmin_s (xs, τ)
              ⟨⟨hτ_ge, hτ.2.trans hts_hi⟩, hx_mem.1.le, hx_mem.2.le⟩
          have hdw_t : HasDerivWithinAt (fun τ ↦ w (xs, τ)) (Tt xs ts + ε)
              (Set.Icc (ts - δ) ts) ts := by
            have hlin : HasDerivWithinAt (fun τ : ℝ ↦ ε * ((τ - t₁) - xs)) ε
                (Set.Icc (ts - δ) ts) ts := by
              simpa using ((((hasDerivWithinAt_id ts (Set.Icc (ts - δ) ts)).sub_const
                t₁).sub_const xs).const_mul ε)
            exact ((hint ts hts_pos xs ⟨hxs_pos, hxs_lt⟩).2.2.1.hasDerivWithinAt.sub_const
              Tm).add hlin
          have hle_t := derivWithin_Icc_right_nonpos_of_isMinOn (by linarith : ts - δ < ts)
            hmin_t hdw_t
          have hpde := (hint ts hts_pos xs ⟨hxs_pos, hxs_lt⟩).2.2.2
          nlinarith
  dsimp [w] at hw_le
  nlinarith [hp₀.2.1]

/-- **Weak parabolic minimum principle**: if $\alpha > 0$,
$k > 0$, $T_0 \ge T_{\mathrm{m}}$ on $[0, s_0]$, and $q$ is piecewise continuous and nonnegative on
$[0, \infty)$, then $T(x, t) \ge T_{\mathrm{m}}$ for all $t \ge 0$ and $x \in [0, s(t)]$. -/
theorem IsOnePhaseStefanSolution.le_temp_of_nonneg_flux
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s)
    (hα : 0 < α) (hk : 0 < k) (hT₀ : ∀ x ∈ Set.Icc 0 s₀, Tm ≤ T₀ x)
    (hq_pc : IsPiecewiseContinuousOnIci q) (hq_nn : ∀ t ≥ 0, 0 ≤ q t) :
    ∀ t ≥ 0, ∀ x ∈ Set.Icc 0 (s t), Tm ≤ T x t := by
  intro t_end ht_end
  obtain ⟨D, hD⟩ := hq_pc.exists_finset_continuousAt_Ioc ht_end
  let P : ℝ → ℝ → Prop := fun a b ↦
    b ≤ t_end → (∀ x ∈ Set.Icc 0 (s a), Tm ≤ T x a) → ∀ x ∈ Set.Icc 0 (s b), Tm ≤ T x b
  have hP : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → P a b := by
    refine finset_interval_induction D (fun _ _ _ h ↦ h) ?_ ?_
    · intro a b ha hab hnoD hb_end ha_ge x hx
      have h_lt : ∀ τ ∈ Set.Ico a b, ∀ y ∈ Set.Icc 0 (s τ), Tm ≤ T y τ := by
        intro τ hτ y hy
        rcases eq_or_lt_of_le hτ.1 with rfl | haτ
        · exact ha_ge y hy
        · set b' : ℝ := (τ + b) / 2
          have hτb' : τ < b' := by dsimp [b']; linarith [hτ.2]
          have hb'b : b' < b := by dsimp [b']; linarith [hτ.2]
          exact hsol.le_temp_on_slab_of_continuousAt_flux hα hk ha (haτ.trans hτb') ha_ge
            (fun u hu ↦ ⟨hD u ⟨ha.trans_lt hu.1, (hu.2.trans_lt hb'b).le.trans hb_end⟩
              (hnoD u ⟨hu.1, hu.2.trans_lt hb'b⟩), hq_nn u (ha.trans hu.1.le)⟩)
            (y, τ) ⟨⟨haτ.le, hτb'.le⟩, hy⟩
      have hs_at : ContinuousWithinAt s (Set.Ico a b) b :=
        (hsol.continuousOn_s b (ha.trans hab.le)).mono fun τ (hτ : τ ∈ Set.Ico a b) ↦ ha.trans hτ.1
      have hcurve_lim : Tendsto (fun τ : ℝ ↦ (min x (s τ), τ)) (𝓝[Set.Ico a b] b)
          (𝓝 (x, b)) := by
        simpa [min_eq_left hx.2] using
          (((continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ ↦ x) (Set.Ico a b) b).inf
            hs_at).prodMk continuousWithinAt_id).tendsto
      have hT_at := hsol.continuousOn_T (x, b) ⟨ha.trans hab.le, hx⟩
      have hmaps : MapsTo (fun τ : ℝ ↦ (min x (s τ), τ)) (Set.Ico a b)
          (stefanClosedDomain s) := fun τ hτ ↦
        ⟨ha.trans hτ.1, le_min hx.1 (hsol.s_nonneg (ha.trans hτ.1)), min_le_right x (s τ)⟩
      have hT_lim : Tendsto (fun τ : ℝ ↦ T (min x (s τ)) τ) (𝓝[Set.Ico a b] b) (𝓝 (T x b)) :=
        hT_at.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hcurve_lim,
          eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ hmaps hτ)⟩)
      have hne : (𝓝[Set.Ico a b] b).NeBot :=
        (mem_closure_iff_nhdsWithin_neBot.mp
          (closure_Ioo hab.ne ▸ right_mem_Icc.mpr hab.le)).mono
          (nhdsWithin_mono b Set.Ioo_subset_Ico_self)
      refine ge_of_tendsto hT_lim ?_
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact h_lt τ hτ (min x (s τ))
        ⟨le_min hx.1 (hsol.s_nonneg (ha.trans hτ.1)), min_le_right x (s τ)⟩
    · intro a c b _ _ hcb hPac hPcb hb_end ha_ge
      exact hPcb hb_end (hPac (hcb.trans hb_end) ha_ge)
  refine hP le_rfl ht_end le_rfl fun x hx ↦ ?_
  rw [hsol.s_zero] at hx; rw [hsol.init_eq hx]; exact hT₀ x hx

end MinimumPrinciple

/-! ### Boundary gradient sign and interface monotonicity -/

section InterfaceMonotonicity

variable {α β k Tm s₀ : ℝ} {T₀ q : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}

/-- Whenever $T(\cdot, t) \ge T_{\mathrm{m}}$ on $[0, s(t)]$ at $t \ge 0$, the relative spatial
derivative $\partial_x T(s(t)^-, t)$ within $[0, s(t)]$ is nonpositive. -/
theorem IsOnePhaseStefanSolution.derivWithin_T_interface_nonpos_of_le_temp
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) {t : ℝ} (ht : 0 ≤ t)
    (hT_ge : ∀ x ∈ Set.Icc 0 (s t), Tm ≤ T x t) :
    derivWithin (fun y ↦ T y t) (Set.Icc 0 (s t)) (s t) ≤ 0 := by
  obtain ⟨Tx, _, _, _, _, _, _, _, hstefan, _⟩ := hsol.exists_derivatives
  have huniq := uniqueDiffOn_Icc (hsol.s_pos ht) (s t) ⟨(hsol.s_pos ht).le, le_rfl⟩
  rw [(hstefan t ht).1.derivWithin huniq]
  refine derivWithin_Icc_right_nonpos_of_isMinOn (hsol.s_pos ht) (fun x hx ↦ ?_) (hstefan t ht).1
  rw [hsol.interface_eq ht]; exact hT_ge x hx

/-- Under $\beta \ge 0$ and $T(\cdot, t) \ge T_{\mathrm{m}}$ on $[0, s(t)]$, the relative interface
velocity $\mathrm{derivWithin}(s, [0, \infty), t)$ is nonnegative. -/
theorem IsOnePhaseStefanSolution.derivWithin_s_nonneg_of_le_temp
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) (hβ : 0 ≤ β) {t : ℝ} (ht : 0 ≤ t)
    (hT_ge : ∀ x ∈ Set.Icc 0 (s t), Tm ≤ T x t) :
    0 ≤ derivWithin s (Set.Ici 0) t := by
  rw [(hsol.hasDerivWithinAt_s ht).derivWithin (uniqueDiffOn_Ici 0 t ht)]
  have hle := hsol.derivWithin_T_interface_nonpos_of_le_temp ht hT_ge
  nlinarith

/-- Under $\beta \ge 0$ and $T \ge T_{\mathrm{m}}$ on $\overline{\Omega}_s$, the interface $s$ is
monotone nondecreasing on $[0, \infty)$. -/
theorem IsOnePhaseStefanSolution.monotoneOn_s_of_le_temp
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) (hβ : 0 ≤ β)
    (hT_ge : ∀ t ≥ 0, ∀ x ∈ Set.Icc 0 (s t), Tm ≤ T x t) :
    MonotoneOn s (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hsol.continuousOn_s (fun t ht ↦ ?_)
    fun t ht ↦ ?_
  · rw [interior_Ici] at ht; exact (hsol.hasDerivAt_s ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at ht; rw [hsol.deriv_s_eq ht]
    have hle := hsol.derivWithin_T_interface_nonpos_of_le_temp ht.le (hT_ge t ht.le)
    nlinarith

/-- Under $\beta \ge 0$ and $T \ge T_{\mathrm{m}}$ on $\overline{\Omega}_s$, $s(t) \ge s_0$ for all
$t \ge 0$. -/
theorem IsOnePhaseStefanSolution.le_s_of_le_temp
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) (hβ : 0 ≤ β)
    (hT_ge : ∀ t ≥ 0, ∀ x ∈ Set.Icc 0 (s t), Tm ≤ T x t) {t : ℝ} (ht : 0 ≤ t) :
    s₀ ≤ s t :=
  hsol.s_zero ▸ hsol.monotoneOn_s_of_le_temp hβ hT_ge (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht

/-- Nonpositive interface temperature gradient $T_x(s(t)^-, t) \le 0$ under $T_0 \ge T_{\mathrm{m}}$
and piecewise continuous $q \ge 0$. -/
theorem IsOnePhaseStefanSolution.derivWithin_T_interface_nonpos
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s)
    (hα : 0 < α) (hk : 0 < k) (hT₀ : ∀ x ∈ Set.Icc 0 s₀, Tm ≤ T₀ x)
    (hq_pc : IsPiecewiseContinuousOnIci q) (hq_nn : ∀ t ≥ 0, 0 ≤ q t) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun y ↦ T y t) (Set.Icc 0 (s t)) (s t) ≤ 0 :=
  hsol.derivWithin_T_interface_nonpos_of_le_temp ht
    (hsol.le_temp_of_nonneg_flux hα hk hT₀ hq_pc hq_nn t ht)

/-- Nonnegative relative interface velocity $\dot{s}(t) \ge 0$ on $[0, \infty)$ under
$T_0 \ge T_{\mathrm{m}}$ and piecewise continuous $q \ge 0$. -/
theorem IsOnePhaseStefanSolution.derivWithin_s_nonneg
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s)
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hT₀ : ∀ x ∈ Set.Icc 0 s₀, Tm ≤ T₀ x)
    (hq_pc : IsPiecewiseContinuousOnIci q) (hq_nn : ∀ t ≥ 0, 0 ≤ q t) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ derivWithin s (Set.Ici 0) t :=
  hsol.derivWithin_s_nonneg_of_le_temp hβ.le ht
    (hsol.le_temp_of_nonneg_flux hα hk hT₀ hq_pc hq_nn t ht)

/-- Nonnegative two-sided interface velocity `0 ≤ deriv s t` for $t > 0$ under
$T_0 \ge T_{\mathrm{m}}$ and piecewise continuous $q \ge 0$. -/
theorem IsOnePhaseStefanSolution.deriv_s_nonneg
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s)
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hT₀ : ∀ x ∈ Set.Icc 0 s₀, Tm ≤ T₀ x)
    (hq_pc : IsPiecewiseContinuousOnIci q) (hq_nn : ∀ t ≥ 0, 0 ≤ q t) {t : ℝ} (ht : 0 < t) :
    0 ≤ deriv s t := by
  rw [hsol.deriv_s_eq ht]
  have hle := hsol.derivWithin_T_interface_nonpos hα hk hT₀ hq_pc hq_nn ht.le
  nlinarith

/-- Interface monotonicity on $[0, \infty)$ under $T_0 \ge T_{\mathrm{m}}$ and piecewise continuous
$q \ge 0$. -/
theorem IsOnePhaseStefanSolution.monotoneOn_s
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s)
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hT₀ : ∀ x ∈ Set.Icc 0 s₀, Tm ≤ T₀ x)
    (hq_pc : IsPiecewiseContinuousOnIci q) (hq_nn : ∀ t ≥ 0, 0 ≤ q t) :
    MonotoneOn s (Set.Ici 0) :=
  hsol.monotoneOn_s_of_le_temp hβ.le (hsol.le_temp_of_nonneg_flux hα hk hT₀ hq_pc hq_nn)

/-- Lower bound $s(t) \ge s_0$ for all $t \ge 0$ under $T_0 \ge T_{\mathrm{m}}$ and piecewise
continuous $q \ge 0$. -/
theorem IsOnePhaseStefanSolution.le_s
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s)
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hT₀ : ∀ x ∈ Set.Icc 0 s₀, Tm ≤ T₀ x)
    (hq_pc : IsPiecewiseContinuousOnIci q) (hq_nn : ∀ t ≥ 0, 0 ≤ q t) {t : ℝ} (ht : 0 ≤ t) :
    s₀ ≤ s t :=
  hsol.le_s_of_le_temp hβ.le (hsol.le_temp_of_nonneg_flux hα hk hT₀ hq_pc hq_nn) ht

end InterfaceMonotonicity

/-! ### Global enthalpy conservation and linear interface bounds -/

section EnthalpyConservation

private lemma continuousOn_cumulative_flux {q : ℝ → ℝ} (hq_pc : IsPiecewiseContinuousOnIci q) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, q τ) (Set.Ici 0) := by
  intro t₀ ht₀
  set b : ℝ := t₀ + 1
  have hb : 0 ≤ b := by dsimp [b]; linarith [mem_Ici.mp ht₀]
  obtain ⟨M, _, hM⟩ := hq_pc.exists_abs_le_on_Icc hb
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / (M + 1)), by positivity, fun t ht hdist ↦ ?_⟩
  have htb : t ≤ b := by
    have : |t - t₀| < 1 := lt_of_lt_of_le (by simpa [Real.dist_eq] using hdist) (min_le_left _ _)
    dsimp [b]; linarith [(abs_lt.mp this).2]
  have hsub : (∫ τ in (0 : ℝ)..t, q τ) - (∫ τ in (0 : ℝ)..t₀, q τ) = ∫ τ in t₀..t, q τ := by
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hq_pc.intervalIntegrable_of_nonneg le_rfl ht₀)
      (hq_pc.intervalIntegrable_of_nonneg ht₀ ht)]
  rw [Real.dist_eq, hsub, ← Real.norm_eq_abs]
  have hle : ‖∫ τ in t₀..t, q τ‖ ≤ M * |t - t₀| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
      have hτ_mem := Set.uIcc_subset_Icc ⟨ht₀, by dsimp [b]; linarith⟩ ⟨ht, htb⟩
        (Set.uIoc_subset_uIcc hτ)
      simpa only [Real.norm_eq_abs] using hM τ hτ_mem
  have hlt : |t - t₀| < ε / (M + 1) :=
    lt_of_lt_of_le (by simpa [Real.dist_eq] using hdist) (min_le_right _ _)
  have hM1 : 0 < M + 1 := by positivity
  calc ‖∫ τ in t₀..t, q τ‖ ≤ (M + 1) * |t - t₀| := by nlinarith [abs_nonneg (t - t₀), hle]
    _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hlt hM1
    _ = ε := by field_simp [hM1.ne']

private lemma hasDerivWithinAt_cumulative_flux {q : ℝ → ℝ} (hq_pc : IsPiecewiseContinuousOnIci q)
    {t : ℝ} (ht : 0 ≤ t) (hq_cont : ContinuousWithinAt q (Set.Ici 0) t) :
    HasDerivWithinAt (fun u ↦ ∫ τ in (0 : ℝ)..u, q τ) (q t) (Set.Ici 0) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hq_close⟩ := Metric.continuousWithinAt_iff.mp hq_cont ε hε
  filter_upwards [eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ)] with u hu hu_dist
  have hsub : (∫ τ in (0 : ℝ)..u, q τ) - (∫ τ in (0 : ℝ)..t, q τ) - (u - t) • q t =
      ∫ τ in t..u, (q τ - q t) := by
    have hadj := (intervalIntegral.integral_add_adjacent_intervals
      (hq_pc.intervalIntegrable_of_nonneg le_rfl ht)
      (hq_pc.intervalIntegrable_of_nonneg ht hu)).symm
    have h1 := intervalIntegral.integral_sub (hq_pc.intervalIntegrable_of_nonneg ht hu)
      (intervalIntegrable_const (c := q t))
    rw [hadj, h1, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  rw [hsub, Real.norm_eq_abs (u - t)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
  have hτ_uIcc := Set.uIoc_subset_uIcc hτ
  have hτ_Ici : τ ∈ Set.Ici 0 := le_trans (le_min ht hu) hτ_uIcc.1
  have hτ_dist : dist τ t < δ :=
    (abs_sub_left_of_mem_uIcc hτ_uIcc).trans_lt (by simpa [Real.dist_eq] using hu_dist)
  exact (hq_close hτ_Ici hτ_dist).le

variable {α β k Tm s₀ : ℝ} {T₀ q : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}

private lemma continuousOn_Tx_stefanSlab {Tx : ℝ → ℝ → ℝ} {t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    (hTx_rlat : ContinuousOn (Function.uncurry Tx) (stefanRightLateralDomain s))
    (hTx_left : ∀ τ ∈ Set.Icc t₁ t₂,
      ContinuousWithinAt (Function.uncurry Tx) (stefanPosTimeDomain s) (0, τ)) :
    ContinuousOn (Function.uncurry Tx) (stefanSlab s t₁ t₂) := by
  rintro ⟨x, τ⟩ ⟨hτ, hx0, hxs⟩
  have hK_sub : stefanSlab s t₁ t₂ ⊆ stefanPosTimeDomain s :=
    stefanSlab_subset_stefanPosTimeDomain ht₁
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · exact (hTx_left τ hτ).mono hK_sub
  · have hrlat := hTx_rlat (x, τ) ⟨ht₁.trans_le hτ.1, hx_pos, hxs⟩
    have heq_set : {p : ℝ × ℝ | 0 < p.1} ∩ stefanPosTimeDomain s =
        stefanRightLateralDomain s := by
      ext ⟨y, u⟩
      simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_stefanPosTimeDomain_iff, mem_Icc,
        mem_stefanRightLateralDomain_iff, mem_Ioc]
      exact ⟨fun ⟨hy, hu, _, hys⟩ ↦ ⟨hu, hy, hys⟩, fun ⟨hu, hy, hys⟩ ↦ ⟨hy, hu, hy.le, hys⟩⟩
    have hmem : {p : ℝ × ℝ | 0 < p.1} ∈ nhdsWithin (x, τ) (stefanPosTimeDomain s) :=
      nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds hx_pos)
    have hpos : ContinuousWithinAt (Function.uncurry Tx) (stefanPosTimeDomain s) (x, τ) := by
      rwa [ContinuousWithinAt, ← nhdsWithin_inter_of_mem hmem, heq_set]
    exact hpos.mono hK_sub

private lemma sensible_heat_sub_eq_of_continuousOn_slab
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) (hα : 0 < α)
    {Tx Txx Tt : ℝ → ℝ → ℝ} {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht_lt : t₁ < t₂)
    (hTxx : ContinuousOn (Function.uncurry Txx) (stefanOpenDomain s))
    (hTt : ContinuousOn (Function.uncurry Tt) (stefanOpenDomain s))
    (hTx_K : ContinuousOn (Function.uncurry Tx) (stefanSlab s t₁ t₂))
    (hTx_s : ContinuousOn (fun t ↦ Tx (s t) t) (Set.Ici 0))
    (hint : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t),
      HasDerivAt (fun y ↦ T y t) (Tx x t) x ∧ HasDerivAt (fun y ↦ Tx y t) (Txx x t) x ∧
      HasDerivAt (fun τ ↦ T x τ) (Tt x t) t ∧ Tt x t = α * Txx x t)
    (hstefan : ∀ t ≥ 0,
      HasDerivWithinAt (fun y ↦ T y t) (Tx (s t) t) (Set.Icc 0 (s t)) (s t) ∧
      HasDerivWithinAt s (-β * Tx (s t) t) (Set.Ici 0) t) :
    (∫ x in (0 : ℝ)..(s t₂), (T x t₂ - Tm)) - (∫ x in (0 : ℝ)..(s t₁), (T x t₁ - Tm)) =
      ∫ τ in t₁..t₂, α * (Tx (s τ) τ - Tx 0 τ) := by
  have ht₁₂ : t₁ ≤ t₂ := ht_lt.le
  let K : Set (ℝ × ℝ) := stefanSlab s t₁ t₂
  have hs_Icc : ContinuousOn s (Set.Icc t₁ t₂) :=
    hsol.continuousOn_s.mono fun τ (hτ : τ ∈ Set.Icc t₁ t₂) ↦ ht₁.le.trans hτ.1
  have hK_comp : IsCompact K := isCompact_stefanSlab ht₁₂ hs_Icc
  have hT_K : ContinuousOn (Function.uncurry T) K :=
    hsol.continuousOn_T.mono (stefanSlab_subset_stefanClosedDomain ht₁.le)
  obtain ⟨tmin, htmin_mem, htmin_le⟩ :=
    isCompact_Icc.exists_isMinOn ⟨t₁, left_mem_Icc.mpr ht₁₂⟩ hs_Icc
  have hsmin_pos : 0 < s tmin := hsol.s_pos (ht₁.le.trans htmin_mem.1)
  set I0 : ℝ → ℝ := fun τ ↦ ∫ x in (0 : ℝ)..(s τ), (T x τ - Tm)
  have hTx0_cont : ContinuousOn (fun τ ↦ Tx 0 τ) (Set.Icc t₁ t₂) :=
    hTx_K.comp (continuousOn_const.prodMk continuousOn_id)
      fun τ hτ ↦ ⟨hτ, le_rfl, hsol.s_nonneg (ht₁.le.trans hτ.1)⟩
  have hTxs_cont : ContinuousOn (fun τ ↦ Tx (s τ) τ) (Set.Icc t₁ t₂) :=
    hTx_s.mono fun τ (hτ : τ ∈ Set.Icc t₁ t₂) ↦ ht₁.le.trans hτ.1
  have hrhs_int : IntervalIntegrable (fun τ ↦ α * (Tx (s τ) τ - Tx 0 τ)) volume t₁ t₂ :=
    (continuousOn_const.mul (hTxs_cont.sub hTx0_cont)).intervalIntegrable_of_Icc ht₁₂
  obtain ⟨pT, _, hpT⟩ := hK_comp.exists_isMaxOn
    ⟨(0, t₁), ⟨left_mem_Icc.mpr ht₁₂, le_rfl, hsol.s_nonneg ht₁.le⟩⟩
    (continuous_abs.comp_continuousOn (hT_K.sub continuousOn_const))
  set MT : ℝ := |T pT.1 pT.2 - Tm|
  have hT_bound : ∀ p ∈ K, |T p.1 p.2 - Tm| ≤ MT := fun p hp ↦ isMaxOn_iff.mp hpT p hp
  obtain ⟨τs, _, hτs⟩ := isCompact_Icc.exists_isMaxOn ⟨t₁, left_mem_Icc.mpr ht₁₂⟩
    (continuous_abs.comp_continuousOn
      (hTxs_cont.const_mul (-β) : ContinuousOn (fun τ ↦ -β * Tx (s τ) τ) (Set.Icc t₁ t₂)))
  set Ms : ℝ := |-β * Tx (s τs) τs|
  have hs'_bound : ∀ τ ∈ Set.Icc t₁ t₂, |-β * Tx (s τ) τ| ≤ Ms :=
    fun τ hτ ↦ isMaxOn_iff.mp hτs τ hτ
  have huc_T := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous hT_K)
  have huc_Tx := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous hTx_K)
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  set L : ℝ := t₂ - t₁ + 1
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨δ₁, hδ₁, hT_unif⟩ := huc_T (ε / (4 * (Ms + 1) * L)) (by positivity)
  obtain ⟨δ₂, hδ₂, hTx_unif⟩ := huc_Tx (ε / (8 * α * L)) (by positivity)
  set δ : ℝ := min (min (s tmin / 3) (ε / (8 * (MT + 1)))) (min (δ₁ / 2) (δ₂ / 2))
  have hδ_pos : 0 < δ := by positivity
  have hδ_MT : δ ≤ ε / (8 * (MT + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_1 : δ < δ₁ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
    (half_lt_self hδ₁)
  have hδ_2 : δ < δ₂ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
    (half_lt_self hδ₂)
  have h2δ_lt : ∀ τ ∈ Set.Icc t₁ t₂, 2 * δ < s τ := fun τ hτ ↦ by
    have : δ ≤ s tmin / 3 := (min_le_left _ _).trans (min_le_left _ _)
    have := isMinOn_iff.mp htmin_le τ hτ; linarith
  have hretract := integral_retracted_upper_sub_eq
    (Φ := fun x τ ↦ T x τ - Tm) (Φt := Tt) (s := s) (s' := fun τ ↦ -β * Tx (s τ) τ)
    ht₁ ht₁₂ hδ_pos hs_Icc
    (fun τ hτ ↦ (hstefan τ (ht₁.le.trans hτ.1)).2.mono
      fun u (hu : u ∈ Set.Icc t₁ t₂) ↦ ht₁.le.trans hu.1)
    (hTxs_cont.const_mul (-β)) h2δ_lt
    ((hsol.continuousOn_T.mono (stefanOpenDomain_subset_stefanClosedDomain s)).sub
      continuousOn_const)
    hTt (fun τ hτ x hx ↦ (hint τ (ht₁.trans_le hτ.1) x hx).2.2.1.sub_const Tm)
  have hretract' : (∫ x in δ..(s t₂ - δ), (T x t₂ - Tm)) -
      (∫ x in δ..(s t₁ - δ), (T x t₁ - Tm)) =
      ∫ τ in t₁..t₂, ((T (s τ - δ) τ - Tm) * (-β * Tx (s τ) τ) +
        α * (Tx (s τ - δ) τ - Tx δ τ)) := by
    rw [hretract]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht₁₂] at hτ
    congr 1
    have hδ_le : δ ≤ s τ - δ := by linarith [h2δ_lt τ hτ]
    have hTx_slice : ContinuousOn (fun x ↦ Tx x τ) (Set.Icc δ (s τ - δ)) :=
      hTx_K.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
        ⟨hτ, hδ_pos.le.trans hx.1, hx.2.trans (by linarith)⟩
    have hTxx_int : IntervalIntegrable (fun x ↦ Txx x τ) volume δ (s τ - δ) :=
      ContinuousOn.intervalIntegrable_of_Icc hδ_le
        (hTxx.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
          ⟨ht₁.trans_le hτ.1, hδ_pos.trans_le hx.1, hx.2.trans_lt (by linarith)⟩)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ_le hTx_slice
      (fun x hx ↦ (hint τ (ht₁.trans_le hτ.1) x
        ⟨hδ_pos.trans hx.1, hx.2.trans (by linarith)⟩).2.1) hTxx_int
    have hpde_int : (∫ x in δ..(s τ - δ), Tt x τ) = α * ∫ x in δ..(s τ - δ), Txx x τ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hδ_le] at hx
      exact (hint τ (ht₁.trans_le hτ.1) x
        ⟨hδ_pos.trans_le hx.1, hx.2.trans_lt (by linarith)⟩).2.2.2
    rw [hpde_int, hftc]
  have hend_err : ∀ τ ∈ Set.Icc t₁ t₂,
      |I0 τ - ∫ x in δ..(s τ - δ), (T x τ - Tm)| ≤ ε / 4 := by
    intro τ hτ
    have h0s : ContinuousOn (fun x ↦ T x τ - Tm) (Set.Icc 0 (s τ)) :=
      (hsol.continuousOn_T_slice (ht₁.le.trans hτ.1)).sub continuousOn_const
    have hint1 : IntervalIntegrable (fun x ↦ T x τ - Tm) volume 0 δ :=
      ContinuousOn.intervalIntegrable_of_Icc hδ_pos.le
        (h0s.mono fun x hx ↦ ⟨hx.1, hx.2.trans (by linarith [h2δ_lt τ hτ])⟩)
    have hint2 : IntervalIntegrable (fun x ↦ T x τ - Tm) volume δ (s τ - δ) :=
      ContinuousOn.intervalIntegrable_of_Icc (by linarith [h2δ_lt τ hτ])
        (h0s.mono fun x hx ↦ ⟨hδ_pos.le.trans hx.1, hx.2.trans (by linarith)⟩)
    have hint3 : IntervalIntegrable (fun x ↦ T x τ - Tm) volume (s τ - δ) (s τ) :=
      ContinuousOn.intervalIntegrable_of_Icc (by linarith)
        (h0s.mono fun x hx ↦ ⟨(by linarith [h2δ_lt τ hτ] : 0 ≤ s τ - δ).trans hx.1, hx.2⟩)
    have hsplit : I0 τ - (∫ x in δ..(s τ - δ), (T x τ - Tm)) =
        (∫ x in (0 : ℝ)..δ, (T x τ - Tm)) + ∫ x in (s τ - δ)..(s τ), (T x τ - Tm) := by
      dsimp [I0]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3,
        ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      ring
    have hb1 : ‖∫ x in (0 : ℝ)..δ, (T x τ - Tm)‖ ≤ MT * δ := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x ↦ T x τ - Tm) (a := (0 : ℝ)) (b := δ) (C := MT) fun x hx ↦ by
          rw [Set.uIoc_of_le hδ_pos.le] at hx
          simpa only [Real.norm_eq_abs] using
            hT_bound (x, τ) ⟨hτ, hx.1.le, hx.2.trans (by linarith [h2δ_lt τ hτ])⟩
      simpa only [sub_zero, abs_of_pos hδ_pos] using h
    have hb2 : ‖∫ x in (s τ - δ)..(s τ), (T x τ - Tm)‖ ≤ MT * δ := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x ↦ T x τ - Tm) (a := s τ - δ) (b := s τ) (C := MT) fun x hx ↦ by
          rw [Set.uIoc_of_le (by linarith)] at hx
          simpa only [Real.norm_eq_abs] using
            hT_bound (x, τ) ⟨hτ, (by linarith [h2δ_lt τ hτ] : 0 ≤ s τ - δ).trans hx.1.le, hx.2⟩
      simpa only [sub_sub_cancel, abs_of_pos hδ_pos] using h
    rw [← Real.norm_eq_abs, hsplit]
    have htri := norm_add_le (∫ x in (0 : ℝ)..δ, (T x τ - Tm))
      (∫ x in (s τ - δ)..(s τ), (T x τ - Tm))
    have hMT1 : 0 < MT + 1 := by positivity
    have hcalc : 2 * MT * δ ≤ ε / 4 := calc
      2 * MT * δ ≤ 2 * (MT + 1) * (ε / (8 * (MT + 1))) := by
        nlinarith [abs_nonneg (T pT.1 pT.2 - Tm)]
      _ = ε / 4 := by field_simp [hMT1.ne']; ring
    linarith
  have hint_err : ‖(∫ τ in t₁..t₂, ((T (s τ - δ) τ - Tm) * (-β * Tx (s τ) τ) +
      α * (Tx (s τ - δ) τ - Tx δ τ))) -
      ∫ τ in t₁..t₂, α * (Tx (s τ) τ - Tx 0 τ)‖ ≤ ε / 2 := by
    have hsδ_cont : ContinuousOn (fun τ ↦ s τ - δ) (Set.Icc t₁ t₂) :=
      hs_Icc.sub continuousOn_const
    have hsδ_K : MapsTo (fun τ ↦ (s τ - δ, τ)) (Set.Icc t₁ t₂) K :=
      fun τ hτ ↦ ⟨hτ, by linarith [h2δ_lt τ hτ], by linarith⟩
    have hδ_K : MapsTo (fun τ ↦ (δ, τ)) (Set.Icc t₁ t₂) K :=
      fun τ hτ ↦ ⟨hτ, hδ_pos.le, by linarith [h2δ_lt τ hτ]⟩
    have hint_lhs : IntervalIntegrable
        (fun τ ↦ (T (s τ - δ) τ - Tm) * (-β * Tx (s τ) τ) +
          α * (Tx (s τ - δ) τ - Tx δ τ)) volume t₁ t₂ := by
      have hc1 : ContinuousOn (fun τ ↦ T (s τ - δ) τ - Tm) (Set.Icc t₁ t₂) :=
        (hT_K.comp (hsδ_cont.prodMk continuousOn_id) hsδ_K).sub continuousOn_const
      have hc2 : ContinuousOn (fun τ ↦ Tx (s τ - δ) τ) (Set.Icc t₁ t₂) :=
        hTx_K.comp (hsδ_cont.prodMk continuousOn_id) hsδ_K
      have hc3 : ContinuousOn (fun τ ↦ Tx δ τ) (Set.Icc t₁ t₂) :=
        hTx_K.comp (continuousOn_const.prodMk continuousOn_id) hδ_K
      exact ((hc1.mul (hTxs_cont.const_mul (-β))).add
        (continuousOn_const.mul (hc2.sub hc3))).intervalIntegrable_of_Icc ht₁₂
    rw [← intervalIntegral.integral_sub hint_lhs hrhs_int]
    have hpt : ∀ τ ∈ Set.uIoc t₁ t₂,
        ‖((T (s τ - δ) τ - Tm) * (-β * Tx (s τ) τ) + α * (Tx (s τ - δ) τ - Tx δ τ)) -
          α * (Tx (s τ) τ - Tx 0 τ)‖ ≤ ε / (2 * L) := by
      intro τ hτ_u
      have hτ : τ ∈ Set.Icc t₁ t₂ := by
        rw [Set.uIoc_of_le ht₁₂] at hτ_u; exact ⟨hτ_u.1.le, hτ_u.2⟩
      have hp_s : (s τ, τ) ∈ K := ⟨hτ, hsol.s_nonneg (ht₁.le.trans hτ.1), le_rfl⟩
      have hp_0 : ((0 : ℝ), τ) ∈ K := ⟨hτ, le_rfl, hsol.s_nonneg (ht₁.le.trans hτ.1)⟩
      have hd_s : dist (s τ - δ, τ) (s τ, τ) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_sub_cancel_left,
          abs_neg, abs_of_pos hδ_pos]
        exact hδ_1
      have hd_s2 : dist (s τ - δ, τ) (s τ, τ) < δ₂ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_sub_cancel_left,
          abs_neg, abs_of_pos hδ_pos]
        exact hδ_2
      have hd_0 : dist (δ, τ) (0, τ) < δ₂ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero,
          abs_of_pos hδ_pos]
        exact hδ_2
      have hT_diff : |T (s τ - δ) τ - Tm| < ε / (4 * (Ms + 1) * L) := by
        rw [← hsol.interface_eq (ht₁.le.trans hτ.1)]
        simpa [Real.dist_eq] using hT_unif (s τ - δ, τ) (hsδ_K hτ) (s τ, τ) hp_s hd_s
      have hTx_s_diff : |Tx (s τ - δ) τ - Tx (s τ) τ| < ε / (8 * α * L) := by
        simpa [Real.dist_eq] using hTx_unif (s τ - δ, τ) (hsδ_K hτ) (s τ, τ) hp_s hd_s2
      have hTx_0_diff : |Tx δ τ - Tx 0 τ| < ε / (8 * α * L) := by
        simpa [Real.dist_eq] using hTx_unif (δ, τ) (hδ_K hτ) (0, τ) hp_0 hd_0
      have hMs1 : 0 < Ms + 1 := by positivity
      have hpart1 : |(T (s τ - δ) τ - Tm) * (-β * Tx (s τ) τ)| ≤ ε / (4 * L) := by
        rw [abs_mul]
        calc |T (s τ - δ) τ - Tm| * |-β * Tx (s τ) τ|
            ≤ (ε / (4 * (Ms + 1) * L)) * (Ms + 1) := by
              have := hs'_bound τ hτ
              nlinarith [abs_nonneg (T (s τ - δ) τ - Tm), abs_nonneg (-β * Tx (s τ) τ)]
          _ = ε / (4 * L) := by field_simp [hMs1.ne', hL.ne']
      have hpart2 : |α * (Tx (s τ - δ) τ - Tx δ τ) - α * (Tx (s τ) τ - Tx 0 τ)| ≤
          ε / (4 * L) := by
        have hrew : α * (Tx (s τ - δ) τ - Tx δ τ) - α * (Tx (s τ) τ - Tx 0 τ) =
            α * ((Tx (s τ - δ) τ - Tx (s τ) τ) - (Tx δ τ - Tx 0 τ)) := by ring
        rw [hrew, abs_mul, abs_of_pos hα]
        have htri := abs_sub (Tx (s τ - δ) τ - Tx (s τ) τ) (Tx δ τ - Tx 0 τ)
        calc α * |(Tx (s τ - δ) τ - Tx (s τ) τ) - (Tx δ τ - Tx 0 τ)|
            ≤ α * (ε / (8 * α * L) + ε / (8 * α * L)) :=
              mul_le_mul_of_nonneg_left (htri.trans (by linarith)) hα.le
          _ = ε / (4 * L) := by field_simp [hα.ne', hL.ne']; ring
      rw [Real.norm_eq_abs]
      have hrew2 : ((T (s τ - δ) τ - Tm) * (-β * Tx (s τ) τ) +
          α * (Tx (s τ - δ) τ - Tx δ τ)) - α * (Tx (s τ) τ - Tx 0 τ) =
          (T (s τ - δ) τ - Tm) * (-β * Tx (s τ) τ) +
            (α * (Tx (s τ - δ) τ - Tx δ τ) - α * (Tx (s τ) τ - Tx 0 τ)) := by ring
      rw [hrew2]
      have htri2 := abs_add_le ((T (s τ - δ) τ - Tm) * (-β * Tx (s τ) τ))
        (α * (Tx (s τ - δ) τ - Tx δ τ) - α * (Tx (s τ) τ - Tx 0 τ))
      have hhalf : ε / (4 * L) + ε / (4 * L) = ε / (2 * L) := by field_simp [hL.ne']; ring
      linarith
    calc ‖∫ τ in t₁..t₂, (((T (s τ - δ) τ - Tm) * (-β * Tx (s τ) τ) +
            α * (Tx (s τ - δ) τ - Tx δ τ)) - α * (Tx (s τ) τ - Tx 0 τ))‖
        ≤ (ε / (2 * L)) * |t₂ - t₁| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ ≤ (ε / (2 * L)) * L := by
          rw [abs_of_pos (sub_pos.mpr ht_lt)]
          exact mul_le_mul_of_nonneg_left (by dsimp [L]; linarith) (by positivity)
      _ = ε / 2 := by field_simp [hL.ne']
  rw [Real.dist_eq]
  have he1 := hend_err t₁ ⟨le_rfl, ht₁₂⟩
  have he2 := hend_err t₂ ⟨ht₁₂, le_rfl⟩
  rw [Real.norm_eq_abs, ← hretract'] at hint_err
  have hdecomp : (I0 t₂ - I0 t₁) - (∫ τ in t₁..t₂, α * (Tx (s τ) τ - Tx 0 τ)) =
      (I0 t₂ - ∫ x in δ..(s t₂ - δ), (T x t₂ - Tm)) -
        (I0 t₁ - ∫ x in δ..(s t₁ - δ), (T x t₁ - Tm)) +
        (((∫ x in δ..(s t₂ - δ), (T x t₂ - Tm)) - ∫ x in δ..(s t₁ - δ), (T x t₁ - Tm)) -
          ∫ τ in t₁..t₂, α * (Tx (s τ) τ - Tx 0 τ)) := by ring
  rw [hdecomp]
  have htriA := abs_add_le
    ((I0 t₂ - ∫ x in δ..(s t₂ - δ), (T x t₂ - Tm)) -
      (I0 t₁ - ∫ x in δ..(s t₁ - δ), (T x t₁ - Tm)))
    (((∫ x in δ..(s t₂ - δ), (T x t₂ - Tm)) - ∫ x in δ..(s t₁ - δ), (T x t₁ - Tm)) -
      ∫ τ in t₁..t₂, α * (Tx (s τ) τ - Tx 0 τ))
  have htriB := abs_sub (I0 t₂ - ∫ x in δ..(s t₂ - δ), (T x t₂ - Tm))
    (I0 t₁ - ∫ x in δ..(s t₁ - δ), (T x t₁ - Tm))
  linarith

private lemma stefanTotalEnthalpy_sub_eq_of_continuousAt_Icc
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s)
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂)
    (hq_at : ∀ τ ∈ Set.Icc t₁ t₂, ContinuousAt q τ) :
    stefanTotalEnthalpy α β k Tm T s t₂ - stefanTotalEnthalpy α β k Tm T s t₁ =
      ∫ τ in t₁..t₂, q τ := by
  rcases eq_or_lt_of_le ht₁₂ with rfl | ht_lt
  · simp
  obtain ⟨Tx, Txx, Tt, hTxx, hTt, hTx_rlat, hTx_s, hint, hstefan, hleft⟩ :=
    hsol.exists_derivatives
  have hTx_K : ContinuousOn (Function.uncurry Tx) (stefanSlab s t₁ t₂) :=
    continuousOn_Tx_stefanSlab ht₁ hTx_rlat fun τ hτ ↦ (hleft τ (ht₁.trans_le hτ.1) (hq_at τ hτ)).1
  have hsensible := sensible_heat_sub_eq_of_continuousOn_slab hsol hα ht₁ ht_lt hTxx hTt hTx_K
    hTx_s hint hstefan
  have hs_Icc : ContinuousOn s (Set.Icc t₁ t₂) :=
    hsol.continuousOn_s.mono fun τ (hτ : τ ∈ Set.Icc t₁ t₂) ↦ ht₁.le.trans hτ.1
  have hint_s' : IntervalIntegrable (fun τ ↦ -β * Tx (s τ) τ) volume t₁ t₂ :=
    ContinuousOn.intervalIntegrable_of_Icc ht₁₂
      ((hTx_s.mono fun τ (hτ : τ ∈ Set.Icc t₁ t₂) ↦ ht₁.le.trans hτ.1).const_mul (-β))
  have hs_ftc : ∫ τ in t₁..t₂, (-β * Tx (s τ) τ) = s t₂ - s t₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁₂ hs_Icc
      (fun τ hτ ↦ (hstefan τ (ht₁.trans hτ.1).le).2.hasDerivAt
        (Ici_mem_nhds (ht₁.trans hτ.1))) hint_s'
  have hq_int : IntervalIntegrable q volume t₁ t₂ :=
    ContinuousOn.intervalIntegrable_of_Icc ht₁₂ fun τ hτ ↦ (hq_at τ hτ).continuousWithinAt
  have hTx_rew : (k / α) * (∫ τ in t₁..t₂, α * (Tx (s τ) τ - Tx 0 τ)) =
      (∫ τ in t₁..t₂, q τ) - (k / β) * (s t₂ - s t₁) := by
    have hcongr : (∫ τ in t₁..t₂, α * (Tx (s τ) τ - Tx 0 τ)) =
        ∫ τ in t₁..t₂, ((α / k) * q τ - (α / β) * (-β * Tx (s τ) τ)) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le ht₁₂] at hτ
      have hfk := (hleft τ (ht₁.trans_le hτ.1) (hq_at τ hτ)).2.2
      have hTx0 : Tx 0 τ = -q τ / k := by rw [eq_div_iff hk.ne']; linarith
      rw [hTx0]; field_simp [hβ.ne', hk.ne']; ring
    rw [hcongr, intervalIntegral.integral_sub (hq_int.const_mul (α / k))
      (hint_s'.const_mul (α / β)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hs_ftc]
    field_simp [hα.ne', hβ.ne', hk.ne']
  calc stefanTotalEnthalpy α β k Tm T s t₂ - stefanTotalEnthalpy α β k Tm T s t₁
      = (k / α) * ((∫ x in (0 : ℝ)..(s t₂), (T x t₂ - Tm)) -
          ∫ x in (0 : ℝ)..(s t₁), (T x t₁ - Tm)) + (k / β) * (s t₂ - s t₁) := by
        simp only [stefanTotalEnthalpy_apply]; ring
    _ = (k / α) * (∫ τ in t₁..t₂, α * (Tx (s τ) τ - Tx 0 τ)) + (k / β) * (s t₂ - s t₁) := by
        rw [hsensible]
    _ = ∫ τ in t₁..t₂, q τ := by rw [hTx_rew]; ring

/-- **Global enthalpy conservation**: for $\alpha > 0$,
$\beta > 0$, $k > 0$ and any piecewise continuous boundary flux $q$ on $[0, \infty)$, every
classical solution $(T, s)$ satisfies $H(t) - H(0) = \int_0^t q(\tau)\,\mathrm{d}\tau$ for all
$t \ge 0$. -/
theorem IsOnePhaseStefanSolution.stefanTotalEnthalpy_sub_zero_eq_integral
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s)
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hq_pc : IsPiecewiseContinuousOnIci q)
    {t : ℝ} (ht : 0 ≤ t) :
    stefanTotalEnthalpy α β k Tm T s t - stefanTotalEnthalpy α β k Tm T s 0 =
      ∫ τ in (0 : ℝ)..t, q τ := by
  set H : ℝ → ℝ := stefanTotalEnthalpy α β k Tm T s
  set Q : ℝ → ℝ := fun u ↦ ∫ τ in (0 : ℝ)..u, q τ
  have hH_cont : ContinuousOn H (Set.Ici 0) := hsol.continuousOn_stefanTotalEnthalpy
  have hQ_cont : ContinuousOn Q (Set.Ici 0) := continuousOn_cumulative_flux hq_pc
  obtain ⟨D, hD⟩ := hq_pc.exists_finset_continuousAt_Ioc ht
  let P : ℝ → ℝ → Prop := fun a b ↦ b ≤ t → H b - H a = Q b - Q a
  have hP : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → P a b := by
    refine finset_interval_induction D (fun _ _ _ ↦ by simp) ?_ ?_
    · intro a b ha hab hnoD hbt
      have hmid : ∀ u ∈ Set.Ioo a b, ∀ v ∈ Set.Ioo a b, u ≤ v → H v - H u = Q v - Q u := by
        intro u hu v hv huv
        have heq := stefanTotalEnthalpy_sub_eq_of_continuousAt_Icc hsol hα hβ hk
          (ha.trans_lt hu.1) huv fun τ hτ ↦
          hD τ ⟨ha.trans_lt (hu.1.trans_le hτ.1), (hτ.2.trans_lt hv.2).le.trans hbt⟩
            (hnoD τ ⟨hu.1.trans_le hτ.1, hτ.2.trans_lt hv.2⟩)
        have hQ_sub : Q v - Q u = ∫ τ in u..v, q τ := by
          dsimp [Q]
          linarith [intervalIntegral.integral_add_adjacent_intervals
            (hq_pc.intervalIntegrable_of_nonneg le_rfl (ha.trans hu.1.le))
            (hq_pc.intervalIntegrable_of_nonneg (ha.trans hu.1.le) (ha.trans hv.1.le))]
        exact heq.trans hQ_sub.symm
      set m : ℝ := (a + b) / 2
      have hm_mem : m ∈ Set.Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      have hne_a : (𝓝[Set.Ioo a m] a).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
        (closure_Ioo hm_mem.1.ne ▸ left_mem_Icc.mpr hm_mem.1.le)
      have hne_b : (𝓝[Set.Ioo m b] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
        (closure_Ioo hm_mem.2.ne ▸ right_mem_Icc.mpr hm_mem.2.le)
      have hlim_a_lhs : Tendsto (fun u ↦ H m - H u) (𝓝[Set.Ioo a m] a) (𝓝 (H m - H a)) :=
        tendsto_const_nhds.sub
          ((hH_cont a ha).mono fun u (hu : u ∈ Set.Ioo a m) ↦ ha.trans hu.1.le)
      have hlim_a_rhs : Tendsto (fun u ↦ Q m - Q u) (𝓝[Set.Ioo a m] a) (𝓝 (Q m - Q a)) :=
        tendsto_const_nhds.sub
          ((hQ_cont a ha).mono fun u (hu : u ∈ Set.Ioo a m) ↦ ha.trans hu.1.le)
      have heq_am : H m - H a = Q m - Q a := tendsto_nhds_unique hlim_a_lhs
        (hlim_a_rhs.congr' (by
          filter_upwards [self_mem_nhdsWithin] with u hu
          exact (hmid u ⟨hu.1, hu.2.trans hm_mem.2⟩ m hm_mem hu.2.le).symm))
      have hlim_b_lhs : Tendsto (fun v ↦ H v - H m) (𝓝[Set.Ioo m b] b) (𝓝 (H b - H m)) :=
        ((hH_cont b (ha.trans hab.le)).mono
          fun v (hv : v ∈ Set.Ioo m b) ↦ ha.trans (hm_mem.1.trans hv.1).le).sub tendsto_const_nhds
      have hlim_b_rhs : Tendsto (fun v ↦ Q v - Q m) (𝓝[Set.Ioo m b] b) (𝓝 (Q b - Q m)) :=
        ((hQ_cont b (ha.trans hab.le)).mono
          fun v (hv : v ∈ Set.Ioo m b) ↦ ha.trans (hm_mem.1.trans hv.1).le).sub tendsto_const_nhds
      have heq_mb : H b - H m = Q b - Q m := tendsto_nhds_unique hlim_b_lhs
        (hlim_b_rhs.congr' (by
          filter_upwards [self_mem_nhdsWithin] with v hv
          exact (hmid m hm_mem v ⟨hm_mem.1.trans hv.1, hv.2⟩ hv.1.le).symm))
      linarith
    · intro a c b _ _ hcb hPac hPcb hbt
      have h1 := hPac (hcb.trans hbt); have h2 := hPcb hbt; linarith
  have h0t := hP le_rfl ht le_rfl
  simpa [H, Q] using h0t

/-- Differential enthalpy balance at any relative continuity instant $t \ge 0$ of a piecewise
continuous boundary flux $q$. -/
theorem IsOnePhaseStefanSolution.hasDerivWithinAt_stefanTotalEnthalpy_of_continuousWithinAt
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s)
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hq_pc : IsPiecewiseContinuousOnIci q)
    {t : ℝ} (ht : 0 ≤ t) (hq_cont : ContinuousWithinAt q (Set.Ici 0) t) :
    HasDerivWithinAt (stefanTotalEnthalpy α β k Tm T s) (q t) (Set.Ici 0) t := by
  have hd := (hasDerivWithinAt_cumulative_flux hq_pc ht hq_cont).const_add
    (stefanTotalEnthalpy α β k Tm T s 0)
  refine hd.congr (fun u hu ↦ ?_) ?_
  · linarith [hsol.stefanTotalEnthalpy_sub_zero_eq_integral hα hβ hk hq_pc hu]
  · linarith [hsol.stefanTotalEnthalpy_sub_zero_eq_integral hα hβ hk hq_pc ht]

/-- Differential enthalpy balance $\dot{H}(t) = q(t)$ within $[0, \infty)$ when $q$ is continuous on
$[0, \infty)$. -/
theorem IsOnePhaseStefanSolution.hasDerivWithinAt_stefanTotalEnthalpy
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s)
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hq_cont : ContinuousOn q (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (stefanTotalEnthalpy α β k Tm T s) (q t) (Set.Ici 0) t :=
  hsol.hasDerivWithinAt_stefanTotalEnthalpy_of_continuousWithinAt hα hβ hk
    (IsPiecewiseContinuousOnIci.of_continuousOn hq_cont) ht (hq_cont t ht)

/-- Two-sided differential enthalpy balance $\dot{H}(t) = q(t)$ at any continuity point $t > 0$ of
a piecewise continuous boundary flux $q$. -/
theorem IsOnePhaseStefanSolution.hasDerivAt_stefanTotalEnthalpy
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s)
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hq_pc : IsPiecewiseContinuousOnIci q)
    {t : ℝ} (ht : 0 < t) (hq_at : ContinuousAt q t) :
    HasDerivAt (stefanTotalEnthalpy α β k Tm T s) (q t) t :=
  (hsol.hasDerivWithinAt_stefanTotalEnthalpy_of_continuousWithinAt hα hβ hk hq_pc ht.le
    hq_at.continuousWithinAt).hasDerivAt (Ici_mem_nhds ht)

/-- Global linear interface upper bound: if $T \ge T_{\mathrm{m}}$ on $\overline{\Omega}_s$ and
$q(\tau) \le Q$ on $[0, \infty)$, then
$s(t) \le s_0 + \frac{\beta}{\alpha}\int_0^{s_0}(T_0(x) - T_{\mathrm{m}})\,\mathrm{d}x +
\frac{\beta Q}{k}\,t$ for all $t \ge 0$. -/
theorem IsOnePhaseStefanSolution.s_le_linear_of_flux_le
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s)
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hq_pc : IsPiecewiseContinuousOnIci q)
    (hT_ge : ∀ t ≥ 0, ∀ x ∈ Set.Icc 0 (s t), Tm ≤ T x t)
    {Q : ℝ} (hq_le : ∀ t ≥ 0, q t ≤ Q) {t : ℝ} (ht : 0 ≤ t) :
    s t ≤ s₀ + (β / α) * (∫ x in (0 : ℝ)..s₀, (T₀ x - Tm)) + (β * Q / k) * t := by
  have hbal := hsol.stefanTotalEnthalpy_sub_zero_eq_integral hα hβ hk hq_pc ht
  rw [stefanTotalEnthalpy_zero_of_isOnePhaseStefanSolution hsol, stefanTotalEnthalpy_apply] at hbal
  have hsens_nn : 0 ≤ ∫ x in (0 : ℝ)..(s t), (T x t - Tm) :=
    intervalIntegral.integral_nonneg (hsol.s_nonneg ht) fun x hx ↦
      sub_nonneg.mpr (hT_ge t ht x hx)
  have hflux_le : (∫ τ in (0 : ℝ)..t, q τ) ≤ Q * t := by
    have := intervalIntegral.integral_mono_on ht (hq_pc.intervalIntegrable le_rfl ht)
      intervalIntegrable_const fun τ hτ ↦ hq_le τ hτ.1
    simpa [mul_comm] using this
  have hks : (k / β) * s t ≤
      (k / α) * (∫ x in (0 : ℝ)..s₀, (T₀ x - Tm)) + (k / β) * s₀ + Q * t := by
    have : 0 ≤ (k / α) * ∫ x in (0 : ℝ)..(s t), (T x t - Tm) :=
      mul_nonneg (div_nonneg hk.le hα.le) hsens_nn
    linarith
  have hmul := mul_le_mul_of_nonneg_left hks (div_nonneg hβ.le hk.le)
  have hrew1 : (β / k) * ((k / β) * s t) = s t := by field_simp [hβ.ne', hk.ne']
  have hrew2 : (β / k) * ((k / α) * (∫ x in (0 : ℝ)..s₀, (T₀ x - Tm)) + (k / β) * s₀ + Q * t) =
      s₀ + (β / α) * (∫ x in (0 : ℝ)..s₀, (T₀ x - Tm)) + (β * Q / k) * t := by
    field_simp [hα.ne', hβ.ne', hk.ne']; ring
  rwa [hrew1, hrew2] at hmul

end EnthalpyConservation

/-! ### Stationary equilibrium uniqueness and negative-flux sharpness -/

section EquilibriumAndSharpness

private lemma eq_zero_on_Icc_of_nonneg_of_integral_eq_zero {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf_cont : ContinuousOn f (Set.Icc 0 b)) (hf_nn : ∀ x ∈ Set.Icc 0 b, 0 ≤ f x)
    (hint : (∫ x in (0 : ℝ)..b, f x) = 0) : ∀ x ∈ Set.Icc 0 b, f x = 0 := by
  intro x₀ hx₀
  by_contra hne
  have hpos : 0 < f x₀ := lt_of_le_of_ne (hf_nn x₀ hx₀) (Ne.symm hne)
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hf_cont x₀ hx₀) (f x₀ / 2)
    (half_pos hpos)
  set u : ℝ := max 0 (x₀ - δ / 2)
  set v : ℝ := min b (x₀ + δ / 2)
  have huv : u < v :=
    lt_min (max_lt hb (by linarith [hx₀.2])) (max_lt (by linarith [hx₀.1]) (by linarith))
  have hu_ge : 0 ≤ u := le_max_left _ _
  have hv_le : v ≤ b := min_le_left _ _
  have hf_ge : ∀ x ∈ Set.Icc u v, f x₀ / 2 ≤ f x := fun x hx ↦ by
    have hx_Icc : x ∈ Set.Icc 0 b := ⟨hu_ge.trans hx.1, hx.2.trans hv_le⟩
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1, le_max_right 0 (x₀ - δ / 2)],
        by linarith [hx.2, min_le_right b (x₀ + δ / 2)]⟩
    have hd : |f x - f x₀| < f x₀ / 2 := by simpa [Real.dist_eq] using hclose hx_Icc hdist
    linarith [(abs_lt.mp hd).1]
  have hint0u : IntervalIntegrable f volume 0 u :=
    ContinuousOn.intervalIntegrable_of_Icc hu_ge
      (hf_cont.mono fun x hx ↦ ⟨hx.1, hx.2.trans (huv.le.trans hv_le)⟩)
  have hintuv : IntervalIntegrable f volume u v :=
    ContinuousOn.intervalIntegrable_of_Icc huv.le
      (hf_cont.mono fun x hx ↦ ⟨hu_ge.trans hx.1, hx.2.trans hv_le⟩)
  have hintvb : IntervalIntegrable f volume v b :=
    ContinuousOn.intervalIntegrable_of_Icc hv_le
      (hf_cont.mono fun x hx ↦ ⟨(hu_ge.trans huv.le).trans hx.1, hx.2⟩)
  have hint_uv : (f x₀ / 2) * (v - u) ≤ ∫ x in u..v, f x := by
    have hmono := intervalIntegral.integral_mono_on huv.le intervalIntegrable_const hintuv hf_ge
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have h0u : 0 ≤ ∫ x in (0 : ℝ)..u, f x := intervalIntegral.integral_nonneg hu_ge fun x hx ↦
    hf_nn x ⟨hx.1, hx.2.trans (huv.le.trans hv_le)⟩
  have hvb : 0 ≤ ∫ x in v..b, f x :=
    intervalIntegral.integral_nonneg hv_le fun x hx ↦
      hf_nn x ⟨(hu_ge.trans huv.le).trans hx.1, hx.2⟩
  have hsum : (∫ x in (0 : ℝ)..b, f x) =
      (∫ x in (0 : ℝ)..u, f x) + (∫ x in u..v, f x) + (∫ x in v..b, f x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint0u hintuv,
      intervalIntegral.integral_add_adjacent_intervals (hint0u.trans hintuv) hintvb]
  have hpos_prod : 0 < (f x₀ / 2) * (v - u) := mul_pos (half_pos hpos) (sub_pos.mpr huv)
  linarith

/-- **Unconditional uniqueness of the stationary equilibrium**
( (a)): for $\alpha > 0$, $\beta > 0$,
$k > 0$, $s_0 > 0$, any classical solution $(T, s)$ with $T_0 \equiv T_{\mathrm{m}}$ on $[0, s_0]$
and $q \equiv 0$ on $[0, \infty)$ satisfies $s(t) = s_0$ for all $t \ge 0$ and
$T(x, t) = T_{\mathrm{m}}$ for all $x \in [0, s_0]$. -/
theorem eq_stationary_of_zero_flux {α β k Tm s₀ : ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hs₀ : 0 < s₀)
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ (fun _ ↦ Tm) 0 T s) :
    (∀ t ≥ 0, s t = s₀) ∧ (∀ t ≥ 0, ∀ x ∈ Set.Icc 0 s₀, T x t = Tm) := by
  have hq_pc : IsPiecewiseContinuousOnIci (0 : ℝ → ℝ) := isPiecewiseContinuousOnIci_const 0
  have hT_ge : ∀ t ≥ 0, ∀ x ∈ Set.Icc 0 (s t), Tm ≤ T x t :=
    hsol.le_temp_of_nonneg_flux hα hk (fun _ _ ↦ le_rfl) hq_pc (fun _ _ ↦ le_rfl)
  have hs_ge : ∀ t ≥ 0, s₀ ≤ s t := fun t ht ↦
    hsol.le_s hα hβ hk (fun _ _ ↦ le_rfl) hq_pc (fun _ _ ↦ le_rfl) ht
  have hboth : ∀ t ≥ 0, s t = s₀ ∧ (∫ x in (0 : ℝ)..(s t), (T x t - Tm)) = 0 := by
    intro t ht
    have hbal := hsol.stefanTotalEnthalpy_sub_zero_eq_integral hα hβ hk hq_pc ht
    rw [stefanTotalEnthalpy_zero_of_isOnePhaseStefanSolution hsol,
      stefanTotalEnthalpy_apply] at hbal
    simp only [sub_self, intervalIntegral.integral_zero, mul_zero, zero_add, Pi.zero_apply] at hbal
    have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..(s t), (T x t - Tm) :=
      intervalIntegral.integral_nonneg (hsol.s_nonneg ht) fun x hx ↦
        sub_nonneg.mpr (hT_ge t ht x hx)
    have hka : 0 < k / α := div_pos hk hα
    have hkb : 0 < k / β := div_pos hk hβ
    have h1 : 0 ≤ (k / α) * ∫ x in (0 : ℝ)..(s t), (T x t - Tm) := mul_nonneg hka.le hint_nn
    have h2 : 0 ≤ (k / β) * (s t - s₀) := mul_nonneg hkb.le (sub_nonneg.mpr (hs_ge t ht))
    have hs_eq : s t = s₀ := by
      have : (k / β) * (s t - s₀) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hkb.ne'
      · linarith
    have hint_eq : (∫ x in (0 : ℝ)..(s t), (T x t - Tm)) = 0 := by
      have : (k / α) * (∫ x in (0 : ℝ)..(s t), (T x t - Tm)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hka.ne'
      · exact h0
    exact ⟨hs_eq, hint_eq⟩
  refine ⟨fun t ht ↦ (hboth t ht).1, fun t ht x hx ↦ ?_⟩
  obtain ⟨hs_eq, hint_eq⟩ := hboth t ht
  rw [hs_eq] at hint_eq
  have hf0 := eq_zero_on_Icc_of_nonneg_of_integral_eq_zero hs₀
    (by rw [← hs_eq]; exact (hsol.continuousOn_T_slice ht).sub continuousOn_const)
    (fun y hy ↦ sub_nonneg.mpr (hT_ge t ht y (hs_eq.symm ▸ hy))) hint_eq x hx
  linarith

/-- **Negative-flux sharpness witness**
( (b)): for $\alpha > 0$, $\beta > 0$,
$k > 0$, $s_0 > 0$, under negative constant boundary flux $q \equiv -1$, no global classical
solution $(T, s)$ on $[0, \infty)$ with $T_0 \equiv T_{\mathrm{m}}$ can satisfy
$T(x, t) \ge T_{\mathrm{m}}$ everywhere on $\overline{\Omega}_s$. -/
theorem not_temp_ge_of_const_neg_flux {α β k Tm s₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hs₀ : 0 < s₀) :
    ¬ ∃ T s, IsOnePhaseStefanSolution α β k Tm s₀ (fun _ ↦ Tm) (fun _ ↦ -1) T s ∧
      ∀ t ≥ 0, ∀ x ∈ Set.Icc 0 (s t), Tm ≤ T x t := by
  rintro ⟨T, s, hsol, hT_ge⟩
  set t₁ : ℝ := (k / β) * s₀ + 1
  have ht₁_pos : 0 < t₁ := by dsimp [t₁]; positivity
  have hbal := hsol.stefanTotalEnthalpy_sub_zero_eq_integral hα hβ hk
    (isPiecewiseContinuousOnIci_const (-1)) ht₁_pos.le
  rw [stefanTotalEnthalpy_zero_of_isOnePhaseStefanSolution hsol, stefanTotalEnthalpy_apply] at hbal
  simp only [sub_self, intervalIntegral.integral_zero, mul_zero, zero_add,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hbal
  have hHt_neg : (k / α) * (∫ x in (0 : ℝ)..(s t₁), (T x t₁ - Tm)) + (k / β) * s t₁ = -1 := by
    dsimp [t₁] at hbal ⊢; linarith
  have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..(s t₁), (T x t₁ - Tm) :=
    intervalIntegral.integral_nonneg (hsol.s_nonneg ht₁_pos.le) fun x hx ↦
      sub_nonneg.mpr (hT_ge t₁ ht₁_pos.le x hx)
  have h1 : 0 ≤ (k / α) * ∫ x in (0 : ℝ)..(s t₁), (T x t₁ - Tm) :=
    mul_nonneg (div_nonneg hk.le hα.le) hint_nn
  have h2 : 0 < (k / β) * s t₁ := mul_pos (div_pos hk hβ) (hsol.s_pos ht₁_pos.le)
  linarith

end EquilibriumAndSharpness

end PDE
