module

public import PaperLib.Optimization.VariationalAnalysis.DirectionalProximalNormal
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Lower Generalized Support Functions and Second Subderivatives

Lower generalized support functions and second subderivatives in real inner product spaces:
1. `lowerGenSupportFun`: definition, `liminf`/LSC API, Hilbert-space limiting-normal formula,
   finite-dimensional comparison `lowerGenSupportFun ≤ supportFun`, convex equality, and
   evaluation on translated cones.
2. `secondSubderiv`: definition, scaling, smooth/$C^2$ Hessian formula, indicator `liminf`
   evaluation, finiteness/prenormal/proximal/support-function criteria for indicator second
   subderivatives, and `innerLimitingNormalCone (secondOrderTangentSet S z w) s ⊆`
   `dirLimitingNormalCone S z w`.
3. Witnesses on `ℝ`, `parabolaEpiSet`, `coordAxesSet`, and `cuspCurveSet`.

## Main declarations

All declarations below are in `namespace VariationalAnalysis`:

- `lowerGenSupportFun`, `lowerGenSupportFun_def`, `lowerGenSupportFun_apply`,
  `lowerGenSupportFun_empty`, `lowerGenSupportFun_le_of_mem_innerFrechetNormalCone`,
  `lowerGenSupportFun_le_of_tendsto`, `lowerGenSupportFun_eq_liminf_innerLimitingNormalCone`,
  `lowerGenSupportFun_le_supportFun`, `lowerGenSupportFun_eq_supportFun_of_convex`,
  `lowerGenSupportFun_translate_cone`, `setOf_ne_bot_ne_top_lowerGenSupportFun_translate_cone`.
- `secondSubderiv`, `secondSubderiv_def`, `secondSubderiv_apply`, `secondSubderiv_of_eq_bot`,
  `secondSubderiv_of_eq_top`, `secondSubderiv_coe_eq_of_hasFDerivAt`,
  `secondSubderiv_coe_eq_of_contDiffAt`, `secondSubderiv_charIndicator_eq_liminf`,
  `secondSubderiv_charIndicator_zero_normal`, `secondSubderiv_charIndicator_smul_normal`,
  `secondSubderiv_charIndicator_eq_top_of_notMem`, `secondSubderiv_charIndicator_ne_bot_iff`,
  `mem_dirProximalNormalCone_of_secondSubderiv_charIndicator_ne_top`,
  `secondSubderiv_charIndicator_le_neg_supportFun_iff`,
  `secondSubderiv_charIndicator_le_neg_supportFun_chain_iff`,
  `innerLimitingNormalCone_secondOrderTangentSet_subset_dirLimitingNormalCone`.

## References

* Matúš Benko, Helmut Gfrerer, Jane J. Ye, Jin Zhang, Jinchuan Zhou, *Second-Order Optimality
  Conditions for General Nonconvex Optimization Problems and Variational Analysis of Disjunctive
  Systems*, arXiv:2203.10015 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace VariationalAnalysis

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma liminf_nhds_le_apply {X : Type*} [TopologicalSpace X] (f : X → EReal) (x : X) :
    Filter.liminf f (𝓝 x) ≤ f x := Filter.liminf_le_of_frequently_le'
  (Filter.frequently_iff.2 fun {_} hU ↦ ⟨x, mem_of_mem_nhds hU, le_rfl⟩)

private lemma ereal_coe_mul_mul_of_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x : EReal) :
    (r : EReal) * ((s : EReal) * x) = ((r * s : ℝ) : EReal) * x := by
  cases x with
  | bot => rw [EReal.coe_mul_bot_of_pos hs, EReal.coe_mul_bot_of_pos hr,
      EReal.coe_mul_bot_of_pos (mul_pos hr hs)]
  | top => rw [EReal.coe_mul_top_of_pos hs, EReal.coe_mul_top_of_pos hr,
      EReal.coe_mul_top_of_pos (mul_pos hr hs)]
  | coe a => rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, mul_assoc]

private lemma exists_seq_tendsto_liminf_nhdsGT_prod_nhds {H : Type*} [NormedAddCommGroup H]
    (u : ℝ × H → EReal) (w : H) :
    ∃ (t : ℕ → ℝ) (wSeq : ℕ → H), (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 (0 : ℝ)) ∧
      Tendsto wSeq atTop (𝓝 w) ∧
      Tendsto (fun k ↦ u (t k, wSeq k)) atTop (𝓝 (Filter.liminf u (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w))) := by
  set l : Filter (ℝ × H) := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 w
  have hmem_l : ∀ r : ℝ, 0 < r → ∀ᶠ p : ℝ × H in l, p ∈ Set.Ioo (0 : ℝ) r ×ˢ Metric.ball w r :=
    fun _ hr ↦ Filter.prod_mem_prod (Ioo_mem_nhdsGT hr) (Metric.ball_mem_nhds w hr)
  have mk_tend : ∀ {t : ℕ → ℝ} {wSeq : ℕ → H}, (∀ k, 0 < t k) →
      (∀ k, t k < (1 : ℝ) / (k + 1)) → (∀ k, ‖wSeq k - w‖ < (1 : ℝ) / (k + 1)) →
      Tendsto t atTop (𝓝 (0 : ℝ)) ∧ Tendsto wSeq atTop (𝓝 w) := fun ht0 ht1 hw1 ↦
    ⟨squeeze_zero (fun k ↦ (ht0 k).le) (fun k ↦ (ht1 k).le) tendsto_inv_nat,
      tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hw1 k).le) tendsto_inv_nat)⟩
  by_cases htop : Filter.liminf u l = ⊤
  · have hex : ∀ k : ℕ, ∃ (t : ℝ) (w' : H), 0 < t ∧ t < (1 : ℝ) / (k + 1) ∧
        ‖w' - w‖ < (1 : ℝ) / (k + 1) ∧ ((k : ℝ) : EReal) < u (t, w') := fun k ↦ by
      obtain ⟨⟨t, w'⟩, ⟨⟨ht_pos, ht_lt⟩, hw'⟩, hlt⟩ := ((hmem_l _ (inv_nat_pos k)).and
        (Filter.eventually_lt_of_lt_liminf (htop ▸ EReal.coe_lt_top (k : ℝ)))).exists
      exact ⟨t, w', ht_pos, ht_lt, by simpa [Metric.mem_ball, dist_eq_norm] using hw', hlt⟩
    choose t wSeq ht_pos ht_lt hw_lt hlt using hex
    obtain ⟨ht0, hw0⟩ := mk_tend ht_pos ht_lt hw_lt; refine ⟨t, wSeq, ht_pos, ht0, hw0, ?_⟩
    rw [htop, EReal.tendsto_nhds_top_iff_real]; intro x; obtain ⟨K, hK⟩ := exists_nat_gt x
    exact eventually_atTop.mpr ⟨K, fun k hk ↦
      (EReal.coe_lt_coe_iff.mpr (hK.trans_le (Nat.cast_le.mpr hk))).trans (hlt k)⟩
  · by_cases hbot : Filter.liminf u l = ⊥
    · have hex : ∀ k : ℕ, ∃ (t : ℝ) (w' : H), 0 < t ∧ t < (1 : ℝ) / (k + 1) ∧
          ‖w' - w‖ < (1 : ℝ) / (k + 1) ∧ u (t, w') < ((-(k : ℝ) : ℝ) : EReal) := fun k ↦ by
        obtain ⟨⟨t, w'⟩, hlt, ⟨⟨ht_pos, ht_lt⟩, hw'⟩⟩ := ((Filter.frequently_lt_of_liminf_lt
          (by isBoundedDefault) (hbot ▸ EReal.bot_lt_coe (-(k : ℝ)))).and_eventually
            (hmem_l _ (inv_nat_pos k))).exists
        exact ⟨t, w', ht_pos, ht_lt, by simpa [Metric.mem_ball, dist_eq_norm] using hw', hlt⟩
      choose t wSeq ht_pos ht_lt hw_lt hlt using hex
      obtain ⟨ht0, hw0⟩ := mk_tend ht_pos ht_lt hw_lt; refine ⟨t, wSeq, ht_pos, ht0, hw0, ?_⟩
      rw [hbot, EReal.tendsto_nhds_bot_iff_real]; intro x; obtain ⟨K, hK⟩ := exists_nat_gt (-x)
      exact eventually_atTop.mpr ⟨K, fun k hk ↦ (hlt k).trans
        (EReal.coe_lt_coe_iff.mpr (by linarith [show (K : ℝ) ≤ k by exact_mod_cast hk]))⟩
    · set r : ℝ := (Filter.liminf u l).toReal
      have hr : Filter.liminf u l = (r : EReal) := (EReal.coe_toReal htop hbot).symm
      have hex : ∀ k : ℕ, ∃ (t : ℝ) (w' : H), 0 < t ∧ t < (1 : ℝ) / (k + 1) ∧
          ‖w' - w‖ < (1 : ℝ) / (k + 1) ∧ ((r - (1 : ℝ) / (k + 1) : ℝ) : EReal) < u (t, w') ∧
          u (t, w') < ((r + (1 : ℝ) / (k + 1) : ℝ) : EReal) := fun k ↦ by
        obtain ⟨⟨t, w'⟩, hhi, ⟨⟨ht_pos, ht_lt⟩, hw'⟩, hlo⟩ :=
          ((Filter.frequently_lt_of_liminf_lt (by isBoundedDefault)
            (hr ▸ EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right r (inv_nat_pos k)))).and_eventually
            ((hmem_l _ (inv_nat_pos k)).and (Filter.eventually_lt_of_lt_liminf
              (hr ▸ EReal.coe_lt_coe_iff.mpr (sub_lt_self r (inv_nat_pos k)))))).exists
        exact ⟨t, w', ht_pos, ht_lt, by simpa [Metric.mem_ball, dist_eq_norm] using hw', hlo, hhi⟩
      choose t wSeq ht_pos ht_lt hw_lt hlo hhi using hex
      obtain ⟨ht0, hw0⟩ := mk_tend ht_pos ht_lt hw_lt; refine ⟨t, wSeq, ht_pos, ht0, hw0, ?_⟩
      rw [hr]
      have h_real : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop,
          ((r - ε : ℝ) : EReal) < u (t k, wSeq k) ∧ u (t k, wSeq k) < ((r + ε : ℝ) : EReal) := by
        intro ε hε; obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
        refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
        have hlt1 : (1 : ℝ) / ((k : ℝ) + 1) < ε := (by gcongr :
          (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1)).trans_lt (by simpa [one_div] using hK)
        exact ⟨(EReal.coe_lt_coe_iff.mpr (by linarith)).trans (hlo k),
          (hhi k).trans (EReal.coe_lt_coe_iff.mpr (by linarith))⟩
      refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · cases a with
        | bot => exact Eventually.of_forall fun k ↦ (EReal.bot_lt_coe _).trans (hlo k)
        | top => exact absurd ha not_top_lt
        | coe a =>
          rw [EReal.coe_lt_coe_iff] at ha
          exact (h_real (r - a) (sub_pos.mpr ha)).mono
            (fun k hk ↦ by simpa [sub_sub_cancel] using hk.1)
      · cases b with
        | bot => exact absurd hb not_lt_bot
        | top => exact Eventually.of_forall fun k ↦ (hhi k).trans (EReal.coe_lt_top _)
        | coe b =>
          rw [gt_iff_lt, EReal.coe_lt_coe_iff] at hb
          exact (h_real (b - r) (sub_pos.mpr hb)).mono
            (fun k hk ↦ by simpa [add_sub_cancel] using hk.2)

/-! ### Part 1: Lower Generalized Support Function -/

section LowerGenSupportGeneral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The lower generalized support function $\hat{\sigma}_S(z^*)$ of `S : Set H` at `zStar : H`,
taking `⊥` when `S = ∅` and otherwise the lower limit as `wStar → zStar` of
`\inf \{⟪wStar, z⟫ \mid wStar ∈ innerFrechetNormalCone S z\}`. -/
noncomputable def lowerGenSupportFun (S : Set H) (zStar : H) : EReal := by
  classical exact if S.Nonempty then Filter.liminf (fun wStar : H ↦
    ⨅ (z : H) (_ : wStar ∈ innerFrechetNormalCone S z), (⟪wStar, z⟫_ℝ : EReal)) (𝓝 zStar) else ⊥

/-- Definitional unfolding of `VariationalAnalysis.lowerGenSupportFun`. -/
theorem lowerGenSupportFun_def (S : Set H) :
    lowerGenSupportFun S = fun zStar ↦ by
      classical exact if S.Nonempty then Filter.liminf (fun wStar : H ↦
        ⨅ (z : H) (_ : wStar ∈ innerFrechetNormalCone S z), (⟪wStar, z⟫_ℝ : EReal)) (𝓝 zStar)
      else ⊥ := rfl

/-- Pointwise evaluation formula for `VariationalAnalysis.lowerGenSupportFun`. -/
theorem lowerGenSupportFun_apply (S : Set H) (zStar : H) :
    lowerGenSupportFun S zStar = by
      classical exact if S.Nonempty then Filter.liminf (fun wStar : H ↦
        ⨅ (z : H) (_ : wStar ∈ innerFrechetNormalCone S z), (⟪wStar, z⟫_ℝ : EReal)) (𝓝 zStar)
      else ⊥ := rfl

/-- On the empty set, `lowerGenSupportFun` is constantly `⊥`. -/
@[simp, grind =] theorem lowerGenSupportFun_empty (zStar : H) :
    lowerGenSupportFun (∅ : Set H) zStar = ⊥ := by classical simp [lowerGenSupportFun_apply]

/-- Evaluation of `lowerGenSupportFun` on a nonempty set `S`. -/
theorem lowerGenSupportFun_of_nonempty {S : Set H} (hS : S.Nonempty) (zStar : H) :
    lowerGenSupportFun S zStar = Filter.liminf (fun wStar : H ↦
      ⨅ (z : H) (_ : wStar ∈ innerFrechetNormalCone S z), (⟪wStar, z⟫_ℝ : EReal)) (𝓝 zStar) := by
  classical simp [lowerGenSupportFun_apply, hS]

/-- Any Fréchet normal vector `zStar ∈ innerFrechetNormalCone S z` bounds
`lowerGenSupportFun S zStar` from above by `⟪zStar, z⟫_ℝ`. -/
theorem lowerGenSupportFun_le_of_mem_innerFrechetNormalCone {S : Set H} {z zStar : H}
    (hz : zStar ∈ innerFrechetNormalCone S z) :
    lowerGenSupportFun S zStar ≤ (⟪zStar, z⟫_ℝ : EReal) := by
  rw [lowerGenSupportFun_of_nonempty ⟨z, hz.1⟩]
  exact (liminf_nhds_le_apply _ zStar).trans (iInf₂_le z hz)

/-- Sequential `liminf` upper bound for `lowerGenSupportFun`. -/
theorem lowerGenSupportFun_le_liminf_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {S : Set H} {zStar : H} {wSeq zSeq : ι → H} (hw : Tendsto wSeq l (𝓝 zStar))
    (hmem : ∀ᶠ i in l, wSeq i ∈ innerFrechetNormalCone S (zSeq i)) :
    lowerGenSupportFun S zStar ≤ Filter.liminf (fun i ↦ (⟪wSeq i, zSeq i⟫_ℝ : EReal)) l := by
  obtain ⟨i₀, hi₀⟩ := hmem.exists; rw [lowerGenSupportFun_of_nonempty ⟨zSeq i₀, hi₀.1⟩]
  exact (hw.liminf_le_liminf_comp).trans (Filter.liminf_le_liminf
    (hmem.mono fun i hi ↦ iInf₂_le (zSeq i) hi))

/-- Sequential limit upper bound for `lowerGenSupportFun`. -/
theorem lowerGenSupportFun_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {S : Set H} {zStar : H} {wSeq zSeq : ι → H} {a : EReal} (hw : Tendsto wSeq l (𝓝 zStar))
    (hmem : ∀ᶠ i in l, wSeq i ∈ innerFrechetNormalCone S (zSeq i))
    (hlim : Tendsto (fun i ↦ (⟪wSeq i, zSeq i⟫_ℝ : EReal)) l (𝓝 a)) :
    lowerGenSupportFun S zStar ≤ a :=
  (lowerGenSupportFun_le_liminf_of_tendsto hw hmem).trans_eq hlim.liminf_eq

/-- For every set `S`, `lowerGenSupportFun S` is lower semicontinuous. -/
theorem lowerSemicontinuous_lowerGenSupportFun (S : Set H) :
    LowerSemicontinuous (lowerGenSupportFun S) := by
  by_cases hS : S.Nonempty
  · intro x a ha; rw [lowerGenSupportFun_of_nonempty hS] at ha
    obtain ⟨b, hab, hbx⟩ := exists_between ha
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp (Filter.eventually_lt_of_lt_liminf hbx)
    filter_upwards [hU_open.mem_nhds hxU] with y hy; rw [lowerGenSupportFun_of_nonempty hS]
    refine hab.trans_le (Filter.le_liminf_of_le (by isBoundedDefault) ?_)
    filter_upwards [hU_open.mem_nhds hy] with w hw; exact (hU_sub hw).le
  · rw [show lowerGenSupportFun S = fun _ ↦ (⊥ : EReal) by
      ext zStar; rw [Set.not_nonempty_iff_eq_empty.mp hS, lowerGenSupportFun_empty]]
    exact lowerSemicontinuous_const

/-- For any convex set `S`, `supportFun (innerₗ H) S ≤ lowerGenSupportFun S`. -/
theorem supportFun_le_lowerGenSupportFun_of_convex {S : Set H} (hconv : Convex ℝ S)
    (zStar : H) : supportFun (innerₗ H) S zStar ≤ lowerGenSupportFun S zStar := by
  by_cases hS : S.Nonempty
  · rw [lowerGenSupportFun_of_nonempty hS]
    have hle : ∀ wStar : H, supportFun (innerₗ H) S wStar ≤
        ⨅ (z : H) (_ : wStar ∈ innerFrechetNormalCone S z), (⟪wStar, z⟫_ℝ : EReal) := by
      intro wStar; refine le_iInf₂ fun z hz ↦ ?_; rw [supportFun_le_iff]; intro y hy
      rw [innerₗ_apply_apply, real_inner_comm]
      have hnorm : ⟪wStar, y - z⟫_ℝ ≤ 0 :=
        (mem_frechetNormalCone_iff_of_convex hconv hz.1).mp hz y hy
      rw [inner_sub_right] at hnorm; exact EReal.coe_le_coe_iff.mpr (by linarith)
    have hlsc : LowerSemicontinuous (supportFun (innerₗ H) S) := by
      rw [show supportFun (innerₗ H) S = fun wStar ↦ ⨆ x ∈ S, (⟪x, wStar⟫_ℝ : EReal) by
        ext wStar; simp [supportFun_apply]]
      exact lowerSemicontinuous_biSup fun x _ ↦
        (continuous_coe_real_ereal.comp (continuous_const.inner continuous_id)).lowerSemicontinuous
    exact (hlsc.le_liminf zStar).trans (Filter.liminf_le_liminf (Eventually.of_forall hle))
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, supportFun_empty]; exact bot_le

end LowerGenSupportGeneral

section LowerGenSupportHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- In a Hilbert space, for any nonempty `S`, `lowerGenSupportFun S zStar` equals the `liminf` over
`innerLimitingNormalCone S z`. -/
theorem lowerGenSupportFun_eq_liminf_innerLimitingNormalCone {S : Set H} (hS : S.Nonempty)
    (zStar : H) :
    lowerGenSupportFun S zStar = Filter.liminf (fun wStar : H ↦
      ⨅ (z : H) (_ : wStar ∈ innerLimitingNormalCone S z), (⟪wStar, z⟫_ℝ : EReal)) (𝓝 zStar) := by
  rw [lowerGenSupportFun_of_nonempty hS]
  set fF : H → EReal := fun wStar ↦
    ⨅ (z : H) (_ : wStar ∈ innerFrechetNormalCone S z), (⟪wStar, z⟫_ℝ : EReal)
  refine le_antisymm ?_ (Filter.liminf_le_liminf (Eventually.of_forall fun wStar ↦
    iInf₂_mono' fun z hz ↦
      ⟨z, innerFrechetNormalCone_subset_innerLimitingNormalCone S z hz, le_rfl⟩))
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (Filter.eventually_lt_of_lt_liminf ha)
  cases a with
  | bot => exact bot_le
  | top => exact absurd ha not_top_lt
  | coe r =>
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_; rw [Metric.eventually_nhds_iff]
    refine ⟨δ / 2, half_pos hδ, fun wStar _ ↦ le_iInf₂ fun z hz ↦ ?_⟩
    obtain ⟨uSeq, wSeq, _, hu, hw, hmem⟩ := mem_innerLimitingNormalCone_iff_exists_seq.mp hz
    have hlt_ev : ∀ᶠ k in atTop, r < ⟪wSeq k, uSeq k⟫_ℝ := by
      filter_upwards [hw.eventually (Metric.ball_mem_nhds wStar (half_pos hδ))] with k hk
      exact EReal.coe_lt_coe_iff.mp
        ((hball ((dist_triangle (wSeq k) wStar zStar).trans_lt (by linarith))).trans_le
          (iInf₂_le (uSeq k) (hmem k)))
    have hcont : Tendsto (fun k ↦ ⟪wSeq k, uSeq k⟫_ℝ) atTop (𝓝 ⟪wStar, z⟫_ℝ) :=
      (continuous_fst.inner continuous_snd).continuousAt.tendsto.comp (hw.prodMk_nhds hu)
    exact EReal.coe_le_coe_iff.mpr
      (le_of_tendsto_of_tendsto tendsto_const_nhds hcont (hlt_ev.mono fun _ h ↦ h.le))

/-- In a Hilbert space, any limiting normal vector `zStar ∈ innerLimitingNormalCone S z` bounds
`lowerGenSupportFun S zStar` from above by `⟪zStar, z⟫_ℝ`. -/
theorem lowerGenSupportFun_le_of_mem_innerLimitingNormalCone {S : Set H} {z zStar : H}
    (hz : zStar ∈ innerLimitingNormalCone S z) :
    lowerGenSupportFun S zStar ≤ (⟪zStar, z⟫_ℝ : EReal) := by
  obtain ⟨uSeq, _, hu, _, _, _⟩ := mem_innerLimitingNormalCone_iff_exists_seq.mp hz
  rw [lowerGenSupportFun_eq_liminf_innerLimitingNormalCone ⟨uSeq 0, hu 0⟩]
  exact (liminf_nhds_le_apply _ zStar).trans (iInf₂_le z hz)

/-- Lower generalized support function of a translated cone: in a Hilbert space, for every
nonempty cone `K` and `z zStar : H`, `lowerGenSupportFun ((z + ·) '' K) zStar` equals `(⟪zStar,
z⟫_ℝ : EReal)` when `zStar ∈ innerLimitingNormalCone K 0` and `⊤` otherwise. -/
theorem lowerGenSupportFun_translate_cone {K : Set H} (hK_ne : K.Nonempty)
    (hK_cone : ∀ c : ℝ, 0 < c → ∀ x ∈ K, c • x ∈ K) (z zStar : H) :
    lowerGenSupportFun ((z + ·) '' K) zStar =
      by classical exact if zStar ∈ innerLimitingNormalCone K 0 then
        (⟪zStar, z⟫_ℝ : EReal) else ⊤ := by
  classical
  have htr_img : (z + ·) '' K = (· + z) '' K := by ext y; simp [add_comm]
  have hne : ((z + ·) '' K).Nonempty := hK_ne.image _
  rw [lowerGenSupportFun_of_nonempty hne]
  let g : H → EReal := fun wStar ↦
    ⨅ (y : H) (_ : wStar ∈ innerFrechetNormalCone ((z + ·) '' K) y), (⟪wStar, y⟫_ℝ : EReal)
  change Filter.liminf g (𝓝 zStar) = _
  have hg_ge : ∀ wStar : H, (⟪wStar, z⟫_ℝ : EReal) ≤ g wStar := fun wStar ↦ by
    refine le_iInf₂ fun y hy ↦ ?_; obtain ⟨q, hqK, rfl⟩ := hy.1
    change wStar ∈ innerFrechetNormalCone ((z + ·) '' K) (z + q) at hy
    rw [htr_img, show z + q = q + z by abel, innerFrechetNormalCone_translate] at hy
    have hq0 : ⟪wStar, q⟫_ℝ = 0 := inner_eq_zero_of_mem_innerFrechetNormalCone_cone hK_cone hqK hy
    change (⟪wStar, z⟫_ℝ : EReal) ≤ (⟪wStar, z + q⟫_ℝ : EReal); rw [inner_add_right, hq0, add_zero]
  by_cases hzStar : zStar ∈ innerLimitingNormalCone K 0
  · simp only [hzStar, ↓reduceIte]; refine le_antisymm ?_ ?_
    · rw [← lowerGenSupportFun_of_nonempty hne]
      obtain ⟨qSeq, wSeq, _, hq0, hw, hmem⟩ := mem_innerLimitingNormalCone_iff_exists_seq.mp hzStar
      refine lowerGenSupportFun_le_of_tendsto (zSeq := fun k ↦ z + qSeq k) hw
        (Eventually.of_forall fun k ↦ ?_) ?_
      · rw [htr_img, show z + qSeq k = qSeq k + z by abel, innerFrechetNormalCone_translate]
        exact hmem k
      · have hcont : Tendsto (fun k ↦ ⟪wSeq k, z + qSeq k⟫_ℝ) atTop (𝓝 ⟪zStar, z + 0⟫_ℝ) :=
          (continuous_fst.inner continuous_snd).continuousAt.tendsto.comp
            (hw.prodMk_nhds (tendsto_const_nhds.add hq0))
        rw [add_zero] at hcont; exact EReal.tendsto_coe.mpr hcont
    · have hcont : Tendsto (fun wStar : H ↦ (⟪wStar, z⟫_ℝ : EReal)) (𝓝 zStar)
          (𝓝 (⟪zStar, z⟫_ℝ : EReal)) :=
        EReal.tendsto_coe.mpr ((continuous_id.inner continuous_const).tendsto zStar)
      rw [← hcont.liminf_eq]; exact Filter.liminf_le_liminf (Eventually.of_forall hg_ge)
  · simp only [hzStar, ↓reduceIte]
    have hev_top : ∀ᶠ wStar in 𝓝 zStar, g wStar = ⊤ := by
      by_contra hnot
      have hfreq : ∃ᶠ wStar in 𝓝 zStar, g wStar ≠ ⊤ := Filter.not_eventually.mp hnot
      have hex : ∀ k : ℕ, ∃ (wStar q : H), ‖wStar - zStar‖ < (1 : ℝ) / (k + 1) ∧
          wStar ∈ innerFrechetNormalCone K q := fun k ↦ by
        obtain ⟨wStar, hne_top, hw_ball⟩ :=
          (hfreq.and_eventually (Metric.ball_mem_nhds zStar (inv_nat_pos k))).exists
        obtain ⟨y, hy⟩ := iInf_lt_iff.mp (lt_top_iff_ne_top.mpr hne_top)
        obtain ⟨hy_mem, _⟩ := iInf_lt_iff.mp hy; obtain ⟨q, _, rfl⟩ := hy_mem.1
        change wStar ∈ innerFrechetNormalCone ((z + ·) '' K) (z + q) at hy_mem
        rw [htr_img, show z + q = q + z by abel, innerFrechetNormalCone_translate] at hy_mem
        exact ⟨wStar, q, by simpa [Metric.mem_ball, dist_eq_norm] using hw_ball, hy_mem⟩
      choose wSeq qSeq hw_lt hmem using hex
      let α : ℕ → ℝ := fun k ↦ (1 : ℝ) / (((k : ℝ) + 1) * (‖qSeq k‖ + 1))
      have hα_pos : ∀ k, 0 < α k := fun k ↦ by dsimp [α]; positivity
      have hw_lim : Tendsto wSeq atTop (𝓝 zStar) := tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hw_lt k).le) tendsto_inv_nat)
      have hαq_lim : Tendsto (fun k ↦ α k • qSeq k) atTop (𝓝 (0 : H)) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) tendsto_inv_nat
        rw [norm_smul, Real.norm_of_nonneg (hα_pos k).le]
        have hq_ne : ‖qSeq k‖ + 1 ≠ 0 := by positivity
        calc α k * ‖qSeq k‖ ≤ α k * (‖qSeq k‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (hα_pos k).le
          _ = 1 / ((k : ℝ) + 1) := by dsimp [α]; field_simp [hq_ne]
      exact hzStar (mem_innerLimitingNormalCone_iff_exists_seq.mpr ⟨fun k ↦ α k • qSeq k, wSeq,
        fun k ↦ hK_cone (α k) (hα_pos k) (qSeq k) (hmem k).1, hαq_lim, hw_lim,
        fun k ↦ (innerFrechetNormalCone_cone_smul hK_cone (hα_pos k) (qSeq k)).symm ▸ hmem k⟩)
    rw [Filter.liminf_congr hev_top, Filter.liminf_const]

/-- Effective domain of `lowerGenSupportFun` on a translated cone: in a Hilbert space, for
nonempty cone `K` and `z : H`, the finiteness domain of `lowerGenSupportFun ((z + ·) '' K)` is
`innerLimitingNormalCone K 0`. -/
theorem setOf_ne_bot_ne_top_lowerGenSupportFun_translate_cone {K : Set H} (hK_ne : K.Nonempty)
    (hK_cone : ∀ c : ℝ, 0 < c → ∀ x ∈ K, c • x ∈ K) (z : H) :
    {zStar | lowerGenSupportFun ((z + ·) '' K) zStar ≠ ⊥ ∧
        lowerGenSupportFun ((z + ·) '' K) zStar ≠ ⊤} = innerLimitingNormalCone K 0 := by
  ext zStar; classical
  rw [Set.mem_ofPred_eq, lowerGenSupportFun_translate_cone hK_ne hK_cone z zStar]
  by_cases hz : zStar ∈ innerLimitingNormalCone K 0 <;> simp [hz]

end LowerGenSupportHilbert

section LowerGenSupportFiniteDim

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Upper bound by support function: in finite dimension, for closed `S : Set H` and `zStar : H`,
`lowerGenSupportFun S zStar ≤ supportFun (innerₗ H) S zStar`. -/
theorem lowerGenSupportFun_le_supportFun {S : Set H} (hS : IsClosed S) (zStar : H) :
    lowerGenSupportFun S zStar ≤ supportFun (innerₗ H) S zStar := by
  by_cases hne : S.Nonempty
  · rcases eq_or_ne (supportFun (innerₗ H) S zStar) ⊤ with htop | hne_top
    · rw [htop]; exact le_top
    · obtain ⟨z₀, hz₀⟩ := hne
      have hne_bot : supportFun (innerₗ H) S zStar ≠ ⊥ := fun hbot ↦
        EReal.coe_ne_bot _ (le_bot_iff.mp (hbot ▸ le_supportFun (innerₗ H) hz₀ zStar))
      set M : ℝ := (supportFun (innerₗ H) S zStar).toReal
      have hM : (M : EReal) = supportFun (innerₗ H) S zStar := EReal.coe_toReal hne_top hne_bot
      have hle_M : ∀ y ∈ S, ⟪zStar, y⟫_ℝ ≤ M := fun y hy ↦ by
        have hle := le_supportFun (innerₗ H) hy zStar
        rwa [← hM, innerₗ_apply_apply, real_inner_comm, EReal.coe_le_coe_iff] at hle
      set C : ℝ := M - ⟪zStar, z₀⟫_ℝ; have hC : 0 ≤ C := sub_nonneg.mpr (hle_M z₀ hz₀)
      let δ : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
      have hmin_ex : ∀ k : ℕ, ∃ y ∈ S, ∀ y' ∈ S,
          -⟪zStar, y⟫_ℝ + δ k * ‖y - z₀‖ ^ 2 ≤ -⟪zStar, y'⟫_ℝ + δ k * ‖y' - z₀‖ ^ 2 := fun k ↦ by
        let R : ℝ := Real.sqrt ((C + 1) / δ k); have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
        have hcont : Continuous fun y : H ↦ -⟪zStar, y⟫_ℝ + δ k * ‖y - z₀‖ ^ 2 :=
          ((continuous_const.inner continuous_id).neg).add
            (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
        obtain ⟨y, hyK, hy_min⟩ := ((isCompact_closedBall z₀ R).inter_left hS).exists_isMinOn
          ⟨z₀, hz₀, Metric.mem_closedBall_self hR_nn⟩ hcont.continuousOn
        refine ⟨y, hyK.1, fun y' hy' ↦ ?_⟩
        by_cases hy'R : y' ∈ Metric.closedBall z₀ R
        · exact hy_min ⟨hy', hy'R⟩
        · have hy'_gt : R < ‖y' - z₀‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy'R
          have hsq_gt : R ^ 2 < ‖y' - z₀‖ ^ 2 :=
            sq_lt_sq' (by linarith [hR_nn, norm_nonneg (y' - z₀)]) hy'_gt
          have hδ_gt : C + 1 < δ k * ‖y' - z₀‖ ^ 2 := by
            calc C + 1 = δ k * ((C + 1) / δ k) := (mul_div_cancel₀ _ (inv_nat_pos k).ne').symm
              _ = δ k * R ^ 2 := by rw [Real.sq_sqrt (by positivity)]
              _ < δ k * ‖y' - z₀‖ ^ 2 := mul_lt_mul_of_pos_left hsq_gt (inv_nat_pos k)
          have hy_z₀ : -⟪zStar, y⟫_ℝ + δ k * ‖y - z₀‖ ^ 2 ≤
              -⟪zStar, z₀⟫_ℝ + δ k * ‖z₀ - z₀‖ ^ 2 :=
            hy_min ⟨hz₀, Metric.mem_closedBall_self hR_nn⟩
          rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hy_z₀
          have := hle_M y' hy'; dsimp [C] at hδ_gt; linarith
      choose y hyS hy_min using hmin_ex
      let wSeq : ℕ → H := fun k ↦ zStar - (2 * δ k) • (y k - z₀)
      have hw_norm_bd : ∀ k, ‖wSeq k - zStar‖ ≤ 2 * Real.sqrt (δ k * C) := fun k ↦ by
        have h1 := hy_min k z₀ hz₀
        simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h1
        have hquad : δ k * ‖y k - z₀‖ ^ 2 ≤ C := by dsimp [C]; linarith [hle_M (y k) (hyS k)]
        rw [show wSeq k - zStar = (-(2 * δ k)) • (y k - z₀) by dsimp [wSeq]; rw [neg_smul]; abel,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < 2 * δ k)]
        have hsq : (δ k * ‖y k - z₀‖) ^ 2 ≤ (Real.sqrt (δ k * C)) ^ 2 := by
          rw [Real.sq_sqrt (mul_nonneg (inv_nat_pos k).le hC)]
          calc (δ k * ‖y k - z₀‖) ^ 2 = δ k * (δ k * ‖y k - z₀‖ ^ 2) := by ring
            _ ≤ δ k * C := mul_le_mul_of_nonneg_left hquad (inv_nat_pos k).le
        linarith [le_of_sq_le_sq hsq (Real.sqrt_nonneg _)]
      have hsqrt_tend : Tendsto (fun k ↦ 2 * Real.sqrt (δ k * C)) atTop (𝓝 (0 : ℝ)) := by
        simpa [δ, one_div] using (tendsto_const_nhds (x := (2 : ℝ))).mul
          ((tendsto_inv_nat.mul_const C).sqrt)
      have hw_tend : Tendsto wSeq atTop (𝓝 zStar) := tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) hw_norm_bd hsqrt_tend)
      have hmem : ∀ k, wSeq k ∈ innerFrechetNormalCone S (y k) := fun k ↦ by
        let f : H → ℝ := fun x ↦ -⟪zStar, x⟫_ℝ + δ k * ‖x - z₀‖ ^ 2
        let f' : H →L[ℝ] ℝ := -innerSL ℝ zStar + (2 * δ k) • innerSL ℝ (y k - z₀)
        have hsq : HasFDerivAt (fun x : H ↦ ‖x - z₀‖ ^ 2) ((2 : ℕ) • innerSL ℝ (y k - z₀))
            (y k) := by
          have hc := ((hasStrictFDerivAt_norm_sq (y k - z₀)).hasFDerivAt).comp (y k)
            ((hasFDerivAt_id (y k)).sub_const z₀)
          rwa [ContinuousLinearMap.comp_id] at hc
        have hderiv2 : HasFDerivAt (fun x : H ↦ δ k * ‖x - z₀‖ ^ 2)
            ((2 * δ k) • innerSL ℝ (y k - z₀)) (y k) := by
          convert hsq.const_smul (δ k) using 1; ext v; simp; ring
        have hneg_mem := neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt (hyS k)
          (eventually_nhdsWithin_of_forall fun x hx ↦ hy_min k x hx)
          (((innerSL ℝ zStar).hasFDerivAt (x := y k)).neg.add hderiv2 : HasFDerivAt f f' (y k))
        have hf'_eq : -f' = innerSL ℝ (wSeq k) := by
          ext v; simp only [f', wSeq, neg_apply, add_apply, smul_apply, innerSL_apply_apply,
            smul_eq_mul, inner_sub_left, real_inner_smul_left]; ring
        rwa [mem_innerFrechetNormalCone_iff, ← hf'_eq]
      have hinner_bd : ∀ k, ⟪wSeq k, y k⟫_ℝ ≤ M + 2 * Real.sqrt (δ k * C) * ‖z₀‖ := fun k ↦ by
        have h1 : ⟪y k - z₀, y k⟫_ℝ = ‖y k - z₀‖ ^ 2 + ⟪y k - z₀, z₀⟫_ℝ := by
          rw [← real_inner_self_eq_norm_sq, ← inner_add_right, sub_add_cancel]
        have hdecomp : ⟪wSeq k, y k⟫_ℝ = ⟪zStar, y k⟫_ℝ - 2 * δ k * ‖y k - z₀‖ ^ 2 -
            2 * δ k * ⟪y k - z₀, z₀⟫_ℝ := by
          dsimp [wSeq]; rw [inner_sub_left, real_inner_smul_left, h1]; ring
        have h3 : -(2 * δ k * ⟪y k - z₀, z₀⟫_ℝ) ≤ 2 * δ k * ‖y k - z₀‖ * ‖z₀‖ := by
          have hcs := neg_le_abs (2 * δ k * ⟪y k - z₀, z₀⟫_ℝ)
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * δ k)] at hcs
          nlinarith [abs_real_inner_le_norm (y k - z₀) z₀, inv_nat_pos k]
        have h4 : 2 * δ k * ‖y k - z₀‖ ≤ 2 * Real.sqrt (δ k * C) := by
          have hsub : wSeq k - zStar = (-(2 * δ k)) • (y k - z₀) := by
            dsimp [wSeq]; rw [neg_smul]; abel
          have hn := hw_norm_bd k
          rwa [hsub, norm_smul, Real.norm_eq_abs, abs_neg,
            abs_of_pos (by positivity : 0 < 2 * δ k)] at hn
        nlinarith [hle_M (y k) (hyS k), norm_nonneg z₀,
          show 0 ≤ 2 * δ k * ‖y k - z₀‖ ^ 2 by positivity]
      have hrhs_tend : Tendsto (fun k ↦ ((M + 2 * Real.sqrt (δ k * C) * ‖z₀‖ : ℝ) : EReal))
          atTop (𝓝 (M : EReal)) := EReal.tendsto_coe.mpr
        (by simpa using tendsto_const_nhds.add (hsqrt_tend.mul_const ‖z₀‖))
      calc lowerGenSupportFun S zStar
          ≤ Filter.liminf (fun k ↦ (⟪wSeq k, y k⟫_ℝ : EReal)) atTop :=
            lowerGenSupportFun_le_liminf_of_tendsto hw_tend (Eventually.of_forall hmem)
        _ ≤ Filter.liminf (fun k ↦ ((M + 2 * Real.sqrt (δ k * C) * ‖z₀‖ : ℝ) : EReal)) atTop :=
            Filter.liminf_le_liminf
              (Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr (hinner_bd k))
        _ = (M : EReal) := hrhs_tend.liminf_eq
        _ = supportFun (innerₗ H) S zStar := hM
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, lowerGenSupportFun_empty]; exact bot_le

/-- In finite dimension, for every closed convex set `S : Set H`,
`lowerGenSupportFun S zStar = supportFun (innerₗ H) S zStar`. -/
theorem lowerGenSupportFun_eq_supportFun_of_convex {S : Set H} (hS : IsClosed S)
    (hconv : Convex ℝ S) (zStar : H) :
    lowerGenSupportFun S zStar = supportFun (innerₗ H) S zStar :=
  le_antisymm (lowerGenSupportFun_le_supportFun hS zStar)
    (supportFun_le_lowerGenSupportFun_of_convex hconv zStar)

end LowerGenSupportFiniteDim

/-! ### Part 2: Second Subderivative of Smooth Functions and Indicators -/

section SecondSubderivGeneral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The second subderivative ${\rm d}^2 \varphi(z; z^*)(w)$ of
$\varphi : H \to \overline{\mathbb{R}}$ at `z` for `zStar` in direction `w`, returning `⊤` when
`φ z` is infinite. -/
noncomputable def secondSubderiv (φ : H → EReal) (z zStar w : H) : EReal := by
  classical exact (if φ z = ⊥ ∨ φ z = ⊤ then ⊤ else Filter.liminf (fun p : ℝ × H ↦
    ((2 / p.1 ^ 2 : ℝ) : EReal) * (φ (z + p.1 • p.2) - φ z -
      ((p.1 * ⟪zStar, p.2⟫_ℝ : ℝ) : EReal))) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w))

/-- Definitional unfolding of `VariationalAnalysis.secondSubderiv`. -/
theorem secondSubderiv_def (φ : H → EReal) (z zStar w : H) :
    secondSubderiv φ z zStar w = by
      classical exact (if φ z = ⊥ ∨ φ z = ⊤ then ⊤ else Filter.liminf (fun p : ℝ × H ↦
        ((2 / p.1 ^ 2 : ℝ) : EReal) * (φ (z + p.1 • p.2) - φ z -
          ((p.1 * ⟪zStar, p.2⟫_ℝ : ℝ) : EReal))) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w)) := rfl

/-- When `φ z = ⊥`, `secondSubderiv φ z zStar w = ⊤`. -/
@[simp, grind =] theorem secondSubderiv_of_eq_bot {φ : H → EReal} {z : H} (hz : φ z = ⊥)
    (zStar w : H) : secondSubderiv φ z zStar w = ⊤ := by classical simp [secondSubderiv_def, hz]

/-- When `φ z = ⊤`, `secondSubderiv φ z zStar w = ⊤`. -/
@[simp, grind =] theorem secondSubderiv_of_eq_top {φ : H → EReal} {z : H} (hz : φ z = ⊤)
    (zStar w : H) : secondSubderiv φ z zStar w = ⊤ := by classical simp [secondSubderiv_def, hz]

/-- Evaluation of `secondSubderiv` when `φ z` is finite. -/
theorem secondSubderiv_apply {φ : H → EReal} {z : H} (hbot : φ z ≠ ⊥) (htop : φ z ≠ ⊤)
    (zStar w : H) :
    secondSubderiv φ z zStar w = Filter.liminf (fun p : ℝ × H ↦
      ((2 / p.1 ^ 2 : ℝ) : EReal) * (φ (z + p.1 • p.2) - φ z -
        ((p.1 * ⟪zStar, p.2⟫_ℝ : ℝ) : EReal))) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) := by
  classical simp [secondSubderiv_def, hbot, htop]

/-- Evaluation of `secondSubderiv` for a coerced real function `f : H → ℝ`. -/
theorem secondSubderiv_coe (f : H → ℝ) (z zStar w : H) :
    secondSubderiv (fun x ↦ (f x : EReal)) z zStar w = Filter.liminf (fun p : ℝ × H ↦
      (((2 / p.1 ^ 2) * (f (z + p.1 • p.2) - f z - p.1 * ⟪zStar, p.2⟫_ℝ) : ℝ) : EReal))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) := by
  rw [secondSubderiv_apply (φ := fun x ↦ (f x : EReal))
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _)]; congr 1

/-- Sequential `liminf` upper bound for `secondSubderiv`. -/
theorem secondSubderiv_le_liminf_of_tendsto {ι : Type*} {l : Filter ι}
    {φ : H → EReal} {z : H} (hbot : φ z ≠ ⊥) (htop : φ z ≠ ⊤) (zStar w : H)
    {t : ι → ℝ} {wSeq : ι → H} (ht_pos : ∀ᶠ i in l, 0 < t i)
    (ht0 : Tendsto t l (𝓝 (0 : ℝ))) (hw : Tendsto wSeq l (𝓝 w)) :
    secondSubderiv φ z zStar w ≤ Filter.liminf (fun i ↦ ((2 / (t i) ^ 2 : ℝ) : EReal) *
      (φ (z + t i • wSeq i) - φ z - ((t i * ⟪zStar, wSeq i⟫_ℝ : ℝ) : EReal))) l := by
  rw [secondSubderiv_apply hbot htop]
  exact ((tendsto_nhdsWithin_iff.mpr ⟨ht0, ht_pos⟩).prodMk hw).liminf_le_liminf_comp

/-- Sequential limit upper bound for `secondSubderiv`. -/
theorem secondSubderiv_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {φ : H → EReal} {z : H} (hbot : φ z ≠ ⊥) (htop : φ z ≠ ⊤) (zStar w : H)
    {t : ι → ℝ} {wSeq : ι → H} {a : EReal} (ht_pos : ∀ᶠ i in l, 0 < t i)
    (ht0 : Tendsto t l (𝓝 (0 : ℝ))) (hw : Tendsto wSeq l (𝓝 w))
    (hlim : Tendsto (fun i ↦ ((2 / (t i) ^ 2 : ℝ) : EReal) *
      (φ (z + t i • wSeq i) - φ z - ((t i * ⟪zStar, wSeq i⟫_ℝ : ℝ) : EReal))) l (𝓝 a)) :
    secondSubderiv φ z zStar w ≤ a :=
  (secondSubderiv_le_liminf_of_tendsto hbot htop zStar w ht_pos ht0 hw).trans_eq hlim.liminf_eq

/-- Positive homogeneity of degree `2` of `secondSubderiv` in the direction `w`. -/
theorem secondSubderiv_smul_dir {φ : H → EReal} (z zStar w : H) {c : ℝ} (hc : 0 < c) :
    secondSubderiv φ z zStar (c • w) = ((c ^ 2 : ℝ) : EReal) * secondSubderiv φ z zStar w := by
  by_cases hfin : φ z = ⊥ ∨ φ z = ⊤
  · rcases hfin with hbot | htop
    · rw [secondSubderiv_of_eq_bot hbot, secondSubderiv_of_eq_bot hbot,
        EReal.coe_mul_top_of_pos (sq_pos_of_pos hc)]
    · rw [secondSubderiv_of_eq_top htop, secondSubderiv_of_eq_top htop,
        EReal.coe_mul_top_of_pos (sq_pos_of_pos hc)]
  · push Not at hfin; rw [secondSubderiv_apply hfin.1 hfin.2, secondSubderiv_apply hfin.1 hfin.2]
    let u : ℝ × H → EReal := fun p ↦ ((2 / p.1 ^ 2 : ℝ) : EReal) *
      (φ (z + p.1 • p.2) - φ z - ((p.1 * ⟪zStar, p.2⟫_ℝ : ℝ) : EReal))
    change Filter.liminf u (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (c • w)) =
      ((c ^ 2 : ℝ) : EReal) * Filter.liminf u (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w)
    have hscale : ∀ {a : ℝ} (ha : 0 < a) (v : H),
        Filter.liminf u (𝓝[>] (0 : ℝ) ×ˢ 𝓝 v) ≤
          ((a ^ 2 : ℝ) : EReal) * Filter.liminf u (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (a⁻¹ • v)) := by
      intro a ha v; let l₀ : Filter (ℝ × H) := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 (a⁻¹ • v)
      have h1 : Tendsto (fun p : ℝ × H ↦ a⁻¹ * p.1) l₀ (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        have h0 : Tendsto (fun t : ℝ ↦ a⁻¹ * t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
          have hc : Tendsto (fun t : ℝ ↦ a⁻¹ * t) (𝓝 (0 : ℝ)) (𝓝 (a⁻¹ * 0)) :=
            (continuous_const.mul continuous_id).continuousAt.tendsto
          simpa using hc.mono_left nhdsWithin_le_nhds
        exact ⟨h0.comp tendsto_fst, Filter.Eventually.mono
          (tendsto_fst (self_mem_nhdsWithin : (Ioi (0 : ℝ)) ∈ 𝓝[>] (0 : ℝ)))
          fun _ hp ↦ mul_pos (inv_pos.mpr ha) hp⟩
      have h2 : Tendsto (fun p : ℝ × H ↦ a • p.2) l₀ (𝓝 v) := by
        have hc : Tendsto (fun p : ℝ × H ↦ a • p.2) l₀ (𝓝 (a • (a⁻¹ • v))) :=
          ((continuous_const_smul a).tendsto (a⁻¹ • v)).comp tendsto_snd
        simpa [smul_smul, mul_inv_cancel₀ ha.ne'] using hc
      have hu_eq : (fun p : ℝ × H ↦ u (a⁻¹ * p.1, a • p.2)) =ᶠ[l₀]
          fun p : ℝ × H ↦ ((a ^ 2 : ℝ) : EReal) * u p := by
        filter_upwards [tendsto_fst (self_mem_nhdsWithin : (Ioi (0 : ℝ)) ∈ 𝓝[>] (0 : ℝ))]
          with p (hp_pos : 0 < p.1)
        have hpt : z + (a⁻¹ * p.1) • (a • p.2) = z + p.1 • p.2 := by
          rw [smul_smul, mul_assoc, mul_comm p.1 a, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
        have hin : ((a⁻¹ : ℝ) : EReal) * (p.1 : EReal) * (⟪zStar, a • p.2⟫_ℝ : EReal) =
            (p.1 : EReal) * (⟪zStar, p.2⟫_ℝ : EReal) := by
          rw [real_inner_smul_right, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul]
          congr 1; field_simp [ha.ne']
        dsimp [u]; rw [hpt, hin]
        conv_rhs => rw [ereal_coe_mul_mul_of_pos (sq_pos_of_pos ha) (by positivity)]
        congr 1; congr 1; field_simp [ha.ne', hp_pos.ne']
      calc Filter.liminf u (𝓝[>] (0 : ℝ) ×ˢ 𝓝 v)
          ≤ Filter.liminf (fun p : ℝ × H ↦ u (a⁻¹ * p.1, a • p.2)) l₀ :=
            Filter.Tendsto.liminf_le_liminf_comp (h1.prodMk h2)
        _ = Filter.liminf (fun p : ℝ × H ↦ ((a ^ 2 : ℝ) : EReal) * u p) l₀ :=
            Filter.liminf_congr hu_eq
        _ = ((a ^ 2 : ℝ) : EReal) * Filter.liminf u l₀ :=
            EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr (sq_nonneg a))
              (EReal.coe_ne_top _)
    have hle1 := hscale hc (c • w); rw [inv_smul_smul₀ hc.ne'] at hle1
    have hle2 := hscale (inv_pos.mpr hc) w; rw [inv_inv] at hle2
    refine le_antisymm hle1 ?_
    have hmul := mul_le_mul_of_nonneg_left hle2 (EReal.coe_nonneg.mpr (sq_nonneg c))
    rwa [ereal_coe_mul_mul_of_pos (sq_pos_of_pos hc) (sq_pos_of_pos (inv_pos.mpr hc)),
      inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hc.ne'), EReal.coe_one, one_mul] at hmul

private lemma second_order_taylor_bound {f : H → ℝ} {f' : H → H →L[ℝ] ℝ}
    {H₂ : H →L[ℝ] H →L[ℝ] ℝ} {z : H} (hf : ∀ᶠ y in 𝓝 z, HasFDerivAt f (f' y) y)
    (hf' : HasFDerivAt f' H₂ z) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ h : H, ‖h‖ < δ →
      |f (z + h) - f z - f' z h - (1 / 2 : ℝ) * H₂ h h| ≤ ε * ‖h‖ ^ 2 := by
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hf
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp (hf'.isLittleO.bound hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hh ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ f (z + s • h) - f z - s * f' z h - (s ^ 2 / 2) * H₂ h h
  let g' : ℝ → ℝ := fun s ↦ (f' (z + s • h) - f' z - H₂ (s • h)) h
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g (g' s) (Set.Icc 0 1) s := fun s hs ↦ by
    have hdist : dist (z + s • h) z < δ₁ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) hs.2).trans_lt (hh.trans_le (min_le_left _ _))
    have h1 : HasDerivAt (fun u : ℝ ↦ f (z + u • h)) (f' (z + s • h) h) s :=
      (hball₁ hdist).comp_hasDerivAt s (by simpa using ((hasDerivAt_id s).smul_const h).const_add z)
    have h2 : HasDerivAt (fun u : ℝ ↦ u * f' z h) (f' z h) s := by
      simpa using (hasDerivAt_id s).mul_const (f' z h)
    have h3 : HasDerivAt (fun u : ℝ ↦ (u ^ 2 / 2) * H₂ h h) (s * H₂ h h) s := by
      simpa using (((hasDerivAt_id s).pow 2).div_const 2).mul_const (H₂ h h)
    rw [show g' s = f' (z + s • h) h - f' z h - s * H₂ h h by simp [g', H₂.map_smul]]
    exact (((h1.sub_const (f z)).sub h2).sub h3).hasDerivWithinAt
  have hg_bound : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖g' s‖ ≤ ε * ‖h‖ ^ 2 := fun s hs ↦ by
    have hdist : dist (z + s • h) z < δ₂ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) hs.2.le).trans_lt
        (hh.trans_le (min_le_right _ _))
    have hlip := hball₂ hdist; rw [add_sub_cancel_left] at hlip
    calc ‖g' s‖ ≤ ‖f' (z + s • h) - f' z - H₂ (s • h)‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (ε * ‖s • h‖) * ‖h‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg h)
      _ = ε * s * ‖h‖ ^ 2 := by rw [norm_smul, Real.norm_of_nonneg hs.1]; ring
      _ ≤ ε * 1 * ‖h‖ ^ 2 := by gcongr; exact hs.2.le
      _ = ε * ‖h‖ ^ 2 := by ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hg_deriv hg_bound 1
    (right_mem_Icc.2 zero_le_one)
  rw [show g 0 = 0 by simp [g], sub_zero,
    show g 1 = f (z + h) - f z - f' z h - (1 / 2 : ℝ) * H₂ h h by simp [g, one_div],
    sub_zero, mul_one, Real.norm_eq_abs] at hmv; exact hmv

/-- Second subderivative of a twice Fréchet differentiable real function: if `f : H → ℝ` has
derivative `f'` near `z` with `f' z = innerSL ℝ zStar` and `HasFDerivAt f' H₂ z`, then
`secondSubderiv (fun x ↦ (f x : EReal)) z zStar w = (H₂ w w : EReal)`. -/
theorem secondSubderiv_coe_eq_of_hasFDerivAt {f : H → ℝ} {f' : H → H →L[ℝ] ℝ}
    {H₂ : H →L[ℝ] H →L[ℝ] ℝ} {z zStar w : H}
    (hf : ∀ᶠ y in 𝓝 z, HasFDerivAt f (f' y) y) (hfz : f' z = innerSL ℝ zStar)
    (hf' : HasFDerivAt f' H₂ z) :
    secondSubderiv (fun x ↦ (f x : EReal)) z zStar w = (H₂ w w : EReal) := by
  rw [secondSubderiv_coe]; let l : Filter (ℝ × H) := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 w
  have hcont_quad : Tendsto (fun p : ℝ × H ↦ H₂ p.2 p.2) l (𝓝 (H₂ w w)) :=
    ((isBoundedBilinearMap_apply.continuous.comp
      (H₂.continuous.prodMk continuous_id)).tendsto w).comp tendsto_snd
  have hrem_zero : Tendsto (fun p : ℝ × H ↦
      (2 / p.1 ^ 2) * (f (z + p.1 • p.2) - f z - p.1 * ⟪zStar, p.2⟫_ℝ) - H₂ p.2 p.2)
      l (𝓝 (0 : ℝ)) := by
    rw [Metric.tendsto_nhds]; intro ε hε; let ε' : ℝ := ε / (4 * (‖w‖ + 1) ^ 2)
    obtain ⟨δ, hδ, hTaylor⟩ := second_order_taylor_bound hf hf' (by positivity : 0 < ε')
    filter_upwards [tendsto_fst (Ioo_mem_nhdsGT (div_pos hδ (by positivity : 0 < ‖w‖ + 1))),
      tendsto_snd (Metric.ball_mem_nhds w zero_lt_one)] with p ⟨hp1_pos, hp1_lt⟩ hp2
    have hp2_norm : ‖p.2‖ ≤ ‖w‖ + 1 := by
      have hsub : ‖p.2 - w‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hp2
      linarith [norm_add_le (p.2 - w) w, show ‖(p.2 - w) + w‖ = ‖p.2‖ by simp]
    have hstep_lt : ‖p.1 • p.2‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg hp1_pos.le]
      calc p.1 * ‖p.2‖ ≤ p.1 * (‖w‖ + 1) := mul_le_mul_of_nonneg_left hp2_norm hp1_pos.le
        _ < (δ / (‖w‖ + 1)) * (‖w‖ + 1) := mul_lt_mul_of_pos_right hp1_lt (by positivity)
        _ = δ := div_mul_cancel₀ _ (by positivity)
    have hdiff_eq : (2 / p.1 ^ 2) * (f (z + p.1 • p.2) - f z - p.1 * ⟪zStar, p.2⟫_ℝ) -
        H₂ p.2 p.2 = (2 / p.1 ^ 2) * (f (z + p.1 • p.2) - f z - f' z (p.1 • p.2) -
          (1 / 2 : ℝ) * H₂ (p.1 • p.2) (p.1 • p.2)) := by
      rw [show f' z (p.1 • p.2) = p.1 * ⟪zStar, p.2⟫_ℝ by
          rw [hfz, map_smul, smul_eq_mul, innerSL_apply_apply],
        show (1 / 2 : ℝ) * H₂ (p.1 • p.2) (p.1 • p.2) = (p.1 ^ 2 / 2) * H₂ p.2 p.2 by
          simp only [map_smul, smul_apply, smul_eq_mul]; ring]
      field_simp [hp1_pos.ne']
    rw [Real.dist_eq, sub_zero, hdiff_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 / p.1 ^ 2)]
    calc (2 / p.1 ^ 2) * |f (z + p.1 • p.2) - f z - f' z (p.1 • p.2) -
          (1 / 2 : ℝ) * H₂ (p.1 • p.2) (p.1 • p.2)|
        ≤ (2 / p.1 ^ 2) * (ε' * ‖p.1 • p.2‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hTaylor (p.1 • p.2) hstep_lt) (by positivity)
      _ = 2 * ε' * ‖p.2‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg hp1_pos.le, mul_pow]; field_simp [hp1_pos.ne']
      _ ≤ 2 * ε' * (‖w‖ + 1) ^ 2 := by gcongr
      _ = ε / 2 := by dsimp [ε']; field_simp; norm_num
      _ < ε := half_lt_self hε
  have hsum : Tendsto (fun p : ℝ × H ↦
      (2 / p.1 ^ 2) * (f (z + p.1 • p.2) - f z - p.1 * ⟪zStar, p.2⟫_ℝ))
      l (𝓝 (H₂ w w + 0)) := by simpa only [add_sub_cancel] using hcont_quad.add hrem_zero
  rw [add_zero] at hsum; exact (EReal.tendsto_coe.mpr hsum).liminf_eq

/-- Second subderivative of a twice differentiable function (gradient form): Hilbert-space form
via `gradient f`. -/
theorem secondSubderiv_coe_eq_of_hasFDerivAt_gradient [CompleteSpace H] {f : H → ℝ}
    {H₂ : H →L[ℝ] H} {z zStar w : H} (hf : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y)
    (hgrad : gradient f z = zStar) (hH₂ : HasFDerivAt (gradient f) H₂ z) :
    secondSubderiv (fun x ↦ (f x : EReal)) z zStar w = (⟪H₂ w, w⟫_ℝ : EReal) :=
  secondSubderiv_coe_eq_of_hasFDerivAt
    (hf.mono fun _ hy ↦ hasGradientAt_iff_hasFDerivAt.mp hy.hasGradientAt)
    (by rw [hgrad]; rfl) ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).hasFDerivAt.comp z hH₂)

/-- Second subderivative of a `C²` real function: if `ContDiffAt ℝ 2 f z` and
`fderiv ℝ f z = innerSL ℝ zStar`, then the second subderivative is `fderiv ℝ (fderiv ℝ f) z w w`. -/
theorem secondSubderiv_coe_eq_of_contDiffAt {f : H → ℝ} {z zStar w : H}
    (hf : ContDiffAt ℝ 2 f z) (hfz : fderiv ℝ f z = innerSL ℝ zStar) :
    secondSubderiv (fun x ↦ (f x : EReal)) z zStar w = (fderiv ℝ (fderiv ℝ f) z w w : EReal) :=
  secondSubderiv_coe_eq_of_hasFDerivAt
    ((hf.eventually (by simp)).mono fun _ hy ↦ (hy.differentiableAt (by norm_num)).hasFDerivAt)
    hfz ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

/-- Second subderivative of a `C²` real function (gradient form): in a Hilbert space `H`, if
`ContDiffAt ℝ 2 f z` and `gradient f z = zStar`, then
`secondSubderiv (fun x ↦ (f x : EReal)) z zStar w = (fderiv ℝ (fderiv ℝ f) z w w : EReal)`. -/
theorem secondSubderiv_coe_eq_of_contDiffAt_gradient [CompleteSpace H] {f : H → ℝ}
    {z zStar w : H} (hf : ContDiffAt ℝ 2 f z) (hgrad : gradient f z = zStar) :
    secondSubderiv (fun x ↦ (f x : EReal)) z zStar w = (fderiv ℝ (fderiv ℝ f) z w w : EReal) := by
  refine secondSubderiv_coe_eq_of_contDiffAt hf ?_
  have h1 :=
    (hasGradientAt_iff_hasFDerivAt.mp (hf.differentiableAt (by norm_num)).hasGradientAt).fderiv
  ext v; rw [h1, hgrad]; rfl

end SecondSubderivGeneral

section IndicatorSecondSubderiv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Outside `S`, `secondSubderiv (charIndicator S) z zStar w = ⊤`. -/
theorem secondSubderiv_charIndicator_of_notMem {S : Set H} {z : H} (hz : z ∉ S)
    (zStar w : H) : secondSubderiv (charIndicator S) z zStar w = ⊤ :=
  secondSubderiv_of_eq_top (charIndicator_of_notMem hz) zStar w

/-- Indicator second subderivative `liminf` formula: at `z ∈ S`,
`secondSubderiv (charIndicator S) z zStar w` equals the `liminf` along `(t, w') → (0⁺, w)` of
`if z + t • w' ∈ S then (-2 * ⟪zStar, w'⟫_ℝ / t : EReal) else ⊤`. -/
theorem secondSubderiv_charIndicator_eq_liminf {S : Set H} {z : H} (hz : z ∈ S) (zStar w : H) :
    secondSubderiv (charIndicator S) z zStar w = Filter.liminf (fun p : ℝ × H ↦
      by classical exact if z + p.1 • p.2 ∈ S then
        ((-2 * ⟪zStar, p.2⟫_ℝ / p.1 : ℝ) : EReal) else ⊤) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) := by
  classical
  rw [secondSubderiv_apply (charIndicator_ne_bot S z) (by simp [charIndicator_of_mem hz])]
  refine Filter.liminf_congr ?_
  filter_upwards [tendsto_fst (self_mem_nhdsWithin : (Ioi (0 : ℝ)) ∈ 𝓝[>] (0 : ℝ))]
    with p (hp_pos : 0 < p.1)
  rw [charIndicator_of_mem hz]
  by_cases hmem : z + p.1 • p.2 ∈ S
  · simp only [hmem, ↓reduceIte, charIndicator_of_mem hmem, sub_zero, zero_sub]
    rw [← EReal.coe_neg, ← EReal.coe_mul]; congr 1; field_simp [hp_pos.ne']
  · simp only [hmem, ↓reduceIte, charIndicator_of_notMem hmem, sub_zero,
      EReal.top_sub_coe, EReal.coe_mul_top_of_pos (by positivity : 0 < 2 / p.1 ^ 2)]

private lemma secondSubderiv_charIndicator_eq_bot_of_tendsto_atBot {S : Set H} {z w zStar : H}
    (hz : z ∈ S) {t : ℕ → ℝ} {wSeq : ℕ → H} (ht_pos : ∀ k, 0 < t k)
    (ht0 : Tendsto t atTop (𝓝 (0 : ℝ))) (hw : Tendsto wSeq atTop (𝓝 w))
    (hmem : ∀ k, z + t k • wSeq k ∈ S)
    (hbot : Tendsto (fun k ↦ -2 * ⟪zStar, wSeq k⟫_ℝ / t k) atTop atBot) :
    secondSubderiv (charIndicator S) z zStar w = ⊥ := by
  rw [secondSubderiv_charIndicator_eq_liminf hz]
  have hp : Tendsto (fun k ↦ (t k, wSeq k)) atTop (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) :=
    (tendsto_nhdsWithin_iff.mpr ⟨ht0, Eventually.of_forall ht_pos⟩).prodMk hw
  have hcomp : ((fun p : ℝ × H ↦ by classical exact if z + p.1 • p.2 ∈ S then
      ((-2 * ⟪zStar, p.2⟫_ℝ / p.1 : ℝ) : EReal) else (⊤ : EReal)) ∘
      fun k ↦ (t k, wSeq k)) = fun k ↦ ((-2 * ⟪zStar, wSeq k⟫_ℝ / t k : ℝ) : EReal) := by
    ext k; dsimp; classical simp [hmem k]
  exact le_bot_iff.mp ((hp.liminf_le_liminf_comp).trans
    (by rw [hcomp, (EReal.tendsto_coe_nhds_bot_iff.mpr hbot).liminf_eq]))

private lemma secondSubderiv_charIndicator_eq_bot_of_pos_inner {S : Set H} {z w zStar : H}
    (hz : z ∈ S) (hw : w ∈ posTangentConeAt S z) (hpos : 0 < ⟪zStar, w⟫_ℝ) :
    secondSubderiv (charIndicator S) z zStar w = ⊥ := by
  obtain ⟨t, wSeq, ht_pos, ht0, hw_tend, hmem⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp hw
  refine secondSubderiv_charIndicator_eq_bot_of_tendsto_atBot hz ht_pos ht0 hw_tend hmem ?_
  rw [tendsto_atBot]; intro M
  have hcont : Tendsto (fun k ↦ ⟪zStar, wSeq k⟫_ℝ) atTop (𝓝 ⟪zStar, w⟫_ℝ) :=
    ((continuous_const.inner continuous_id).continuousAt.tendsto).comp hw_tend
  filter_upwards [hcont.eventually (Ioi_mem_nhds (by linarith : ⟪zStar, w⟫_ℝ / 2 < ⟪zStar, w⟫_ℝ)),
    ht0.eventually (Metric.ball_mem_nhds 0 (div_pos hpos (by positivity : 0 < |M| + 1)))]
    with k hk1 hk2
  rw [Real.dist_eq, sub_zero, abs_of_pos (ht_pos k)] at hk2
  have hdiv : |M| + 1 < ⟪zStar, w⟫_ℝ / t k := (lt_div_iff₀ (ht_pos k)).mpr
    (by simpa [mul_comm] using (lt_div_iff₀ (by positivity : 0 < |M| + 1)).mp hk2)
  have h2 : ⟪zStar, w⟫_ℝ / t k < 2 * ⟪zStar, wSeq k⟫_ℝ / t k :=
    div_lt_div_of_pos_right (by linarith) (ht_pos k)
  linarith [neg_le_abs M,
    show -2 * ⟪zStar, wSeq k⟫_ℝ / t k = -(2 * ⟪zStar, wSeq k⟫_ℝ / t k) by ring]

/-- At `zStar = 0`, for `z ∈ S` and `w ∈ posTangentConeAt S z`,
`secondSubderiv (charIndicator S) z 0 w = 0`. -/
theorem secondSubderiv_charIndicator_zero_normal {S : Set H} {z w : H} (hz : z ∈ S)
    (hw : w ∈ posTangentConeAt S z) : secondSubderiv (charIndicator S) z 0 w = 0 := by
  rw [secondSubderiv_charIndicator_eq_liminf hz]; refine le_antisymm ?_ ?_
  · obtain ⟨t, wSeq, ht_pos, ht0, hw_tend, hmem⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp hw
    have hp : Tendsto (fun k ↦ (t k, wSeq k)) atTop (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) :=
      (tendsto_nhdsWithin_iff.mpr ⟨ht0, Eventually.of_forall ht_pos⟩).prodMk hw_tend
    have hcomp : ((fun p : ℝ × H ↦ by classical exact if z + p.1 • p.2 ∈ S then
        ((-2 * ⟪(0 : H), p.2⟫_ℝ / p.1 : ℝ) : EReal) else (⊤ : EReal)) ∘
        fun k ↦ (t k, wSeq k)) = fun _ ↦ (0 : EReal) := by ext k; dsimp; classical simp [hmem k]
    exact (hp.liminf_le_liminf_comp).trans (by rw [hcomp, Filter.liminf_const])
  · refine Filter.le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun p ↦ ?_)
    classical by_cases hmem : z + p.1 • p.2 ∈ S <;> simp [hmem]

/-- Positive homogeneity in the normal variable `zStar`: for `0 < c`,
`secondSubderiv (charIndicator S) z (c • zStar) w` equals
`(c : EReal) * secondSubderiv (charIndicator S) z zStar w`. -/
theorem secondSubderiv_charIndicator_smul_normal {S : Set H} (z zStar w : H) {c : ℝ}
    (hc : 0 < c) :
    secondSubderiv (charIndicator S) z (c • zStar) w =
      (c : EReal) * secondSubderiv (charIndicator S) z zStar w := by
  by_cases hz : z ∈ S
  · rw [secondSubderiv_charIndicator_eq_liminf hz, secondSubderiv_charIndicator_eq_liminf hz,
      ← EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc.le)
        (EReal.coe_ne_top c)]
    congr 1; ext p; classical by_cases hmem : z + p.1 • p.2 ∈ S
    · simp only [hmem, ↓reduceIte, real_inner_smul_left, ← EReal.coe_mul]; congr 1; ring
    · simp only [hmem, ↓reduceIte, EReal.coe_mul_top_of_pos hc]
  · rw [secondSubderiv_charIndicator_of_notMem hz, secondSubderiv_charIndicator_of_notMem hz,
      EReal.coe_mul_top_of_pos hc]

/-- Infinite value of the indicator second subderivative outside critical directions: if `z ∈ S`
and either `w ∉ posTangentConeAt S z` or `⟪zStar, w⟫_ℝ < 0`, then `secondSubderiv (charIndicator
S) z zStar w = ⊤`. -/
theorem secondSubderiv_charIndicator_eq_top_of_notMem {S : Set H} {z w zStar : H} (hz : z ∈ S)
    (hnot : w ∉ posTangentConeAt S z ∨ ⟪zStar, w⟫_ℝ < 0) :
    secondSubderiv (charIndicator S) z zStar w = ⊤ := by
  rw [secondSubderiv_charIndicator_eq_liminf hz]
  rcases hnot with hw_not | hlt
  · have hev : ∀ᶠ p : ℝ × H in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 w, z + p.1 • p.2 ∉ S := by
      by_contra hcon
      have hfreq : ∃ᶠ p : ℝ × H in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 w, z + p.1 • p.2 ∈ S := by
        simpa using Filter.not_eventually.mp hcon
      have hex : ∀ k : ℕ, ∃ (t : ℝ) (w' : H), 0 < t ∧ t < (1 : ℝ) / (k + 1) ∧
          ‖w' - w‖ < (1 : ℝ) / (k + 1) ∧ z + t • w' ∈ S := fun k ↦ by
        obtain ⟨⟨t, w'⟩, hS', ⟨ht_pos, ht_lt⟩, hw'⟩ := (hfreq.and_eventually
          (Filter.prod_mem_prod (Ioo_mem_nhdsGT (inv_nat_pos k))
            (Metric.ball_mem_nhds w (inv_nat_pos k)))).exists
        exact ⟨t, w', ht_pos, ht_lt, by simpa [Metric.mem_ball, dist_eq_norm] using hw', hS'⟩
      choose t wSeq ht_pos ht_lt hw_lt hS_mem using hex
      exact hw_not (mem_posTangentConeAt_iff_exists_seq_pos.mpr ⟨t, wSeq, ht_pos,
        squeeze_zero (fun k ↦ (ht_pos k).le) (fun k ↦ (ht_lt k).le) tendsto_inv_nat,
        tendsto_iff_norm_sub_tendsto_zero.mpr
          (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hw_lt k).le) tendsto_inv_nat), hS_mem⟩)
    have htop_ev : (fun p : ℝ × H ↦ by classical exact if z + p.1 • p.2 ∈ S then
        ((-2 * ⟪zStar, p.2⟫_ℝ / p.1 : ℝ) : EReal) else (⊤ : EReal)) =ᶠ[
        𝓝[>] (0 : ℝ) ×ˢ 𝓝 w] fun _ ↦ (⊤ : EReal) := hev.mono fun p hp ↦ by classical simp [hp]
    rw [Filter.liminf_congr htop_ev, Filter.liminf_const]
  · set c : ℝ := -⟪zStar, w⟫_ℝ; have hc : 0 < c := neg_pos.mpr hlt
    rw [eq_top_iff, ← EReal.ge_of_forall_gt_iff_ge]; intro M _
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    have hp1 : ∀ᶠ p : ℝ × H in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 w, p.1 ∈ Set.Ioo (0 : ℝ) (c / (|M| + 1)) :=
      tendsto_fst (Ioo_mem_nhdsGT (div_pos hc (by positivity)))
    have hp2 : ∀ᶠ p : ℝ × H in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 w, ⟪zStar, p.2⟫_ℝ < -c / 2 :=
      tendsto_snd.eventually (((continuous_const.inner continuous_id).continuousAt.tendsto
        (x := w)).eventually (Iio_mem_nhds (by dsimp [c]; linarith [hlt])))
    filter_upwards [hp1, hp2] with p ⟨hp1_pos, hp1_lt⟩ hp2_lt
    classical by_cases hmem : z + p.1 • p.2 ∈ S
    · simp only [hmem, ↓reduceIte, EReal.coe_le_coe_iff]
      have hc_div : |M| + 1 < c / p.1 := (lt_div_iff₀ hp1_pos).mpr
        (by simpa [mul_comm] using (lt_div_iff₀ (by positivity : 0 < |M| + 1)).mp hp1_lt)
      linarith [le_abs_self M, div_lt_div_of_pos_right (by linarith : c < -2 * ⟪zStar, p.2⟫_ℝ)
        hp1_pos]
    · simp [hmem]

/-- Lower-finiteness of the indicator second subderivative via `dirProximalPrenormalCone`: for `z
∈ S` and `w ∈ posTangentConeAt S z`, `secondSubderiv (charIndicator S) z zStar w ≠ ⊥` if and only
if `zStar ∈ dirProximalPrenormalCone S z w`. -/
theorem secondSubderiv_charIndicator_ne_bot_iff {S : Set H} {z w zStar : H} (hz : z ∈ S)
    (hw : w ∈ posTangentConeAt S z) :
    secondSubderiv (charIndicator S) z zStar w ≠ ⊥ ↔ zStar ∈ dirProximalPrenormalCone S z w := by
  constructor
  · intro hne_bot; by_contra hnot
    rw [mem_dirProximalPrenormalCone_iff] at hnot; push Not at hnot
    have hfail := hnot hz hw; refine hne_bot ?_
    by_cases hw0 : w = 0
    · subst hw0
      choose zSeq hzS hzdir hzgt using fun k : ℕ ↦ hfail (1 / ((k : ℝ) + 1) ^ 2) (by positivity)
        1 zero_lt_one (((k : ℝ) + 1) ^ 3) (by positivity)
      have hne : ∀ k, zSeq k ≠ z := fun k hk ↦ by
        have h1 := hzgt k; rw [hk, sub_self, norm_zero, inner_zero_right] at h1; norm_num at h1
      let t : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * ‖zSeq k - z‖
      let wSeq : ℕ → H := fun k ↦ (t k)⁻¹ • (zSeq k - z)
      have ht_pos : ∀ k, 0 < t k := fun k ↦
        mul_pos (by positivity) (norm_pos_iff.mpr (sub_ne_zero.mpr (hne k)))
      have ht_lt : ∀ k, t k < (1 : ℝ) / (k + 1) := fun k ↦ by
        calc t k = ((k : ℝ) + 1) * ‖zSeq k - z‖ := rfl
          _ < ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1) ^ 2) :=
            mul_lt_mul_of_pos_left (hzdir k).1 (by positivity)
          _ = (1 : ℝ) / (k + 1) := by field_simp
      have hw_norm : ∀ k, ‖wSeq k‖ = (1 : ℝ) / (k + 1) := fun k ↦ by
        have hnz : ‖zSeq k - z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne k))
        dsimp [wSeq]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le)]
        dsimp [t]; field_simp [hnz]
      refine secondSubderiv_charIndicator_eq_bot_of_tendsto_atBot hz ht_pos
        (squeeze_zero (fun k ↦ (ht_pos k).le) (fun k ↦ (ht_lt k).le) tendsto_inv_nat)
        (tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_inv_nat.congr fun k ↦ (hw_norm k).symm))
        (fun k ↦ by simpa [wSeq, smul_smul, mul_inv_cancel₀ (ht_pos k).ne'] using hzS k) ?_
      rw [tendsto_atBot]; intro M; obtain ⟨K, hK⟩ := exists_nat_gt (-M / 2)
      refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
      have hin : ⟪zStar, wSeq k⟫_ℝ = (t k)⁻¹ * ⟪zStar, zSeq k - z⟫_ℝ := by
        dsimp [wSeq]; rw [real_inner_smul_right]
      have heq : ⟪zStar, wSeq k⟫_ℝ / t k = ⟪zStar, zSeq k - z⟫_ℝ / (t k) ^ 2 := by
        rw [hin, inv_eq_one_div]; field_simp [(ht_pos k).ne']
      have hnz_pos : 0 < ‖zSeq k - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne k))
      have hdiv : ((k : ℝ) + 1 : ℝ) < ⟪zStar, wSeq k⟫_ℝ / t k := by
        rw [heq, show (t k) ^ 2 = ((k : ℝ) + 1) ^ 2 * ‖zSeq k - z‖ ^ 2 by dsimp [t]; ring]
        refine (lt_div_iff₀ (by positivity)).mpr ?_
        have hlt := hzgt k; ring_nf at hlt ⊢; exact hlt
      have hle : (K : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [show -2 * ⟪zStar, wSeq k⟫_ℝ / t k = -2 * (⟪zStar, wSeq k⟫_ℝ / t k) by ring]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      choose zSeq hzS hzdir hzgt using fun k : ℕ ↦ hfail (1 / ((k : ℝ) + 1)) (inv_nat_pos k)
        (1 / ((k : ℝ) + 1)) (inv_nat_pos k) (((k : ℝ) + 1) ^ 3) (by positivity)
      have hne : ∀ k, zSeq k ≠ z := fun k hk ↦ by
        have h1 := hzgt k; rw [hk, sub_self, norm_zero, inner_zero_right] at h1; norm_num at h1
      let t : ℕ → ℝ := fun k ↦ ‖zSeq k - z‖ / ‖w‖
      let wSeq : ℕ → H := fun k ↦ (t k)⁻¹ • (zSeq k - z)
      have ht_pos : ∀ k, 0 < t k := fun k ↦
        div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne k))) hw_pos
      have hw_dist : ∀ k, ‖wSeq k - w‖ ≤ ((1 : ℝ) / (k + 1)) * ‖w‖ := fun k ↦ by
        have hnorm_eq : ‖zSeq k - z‖ = t k * ‖w‖ := by dsimp [t]; rw [div_mul_cancel₀ _ hw_pos.ne']
        have hdiff_eq : ‖w‖ • (zSeq k - z) - ‖zSeq k - z‖ • w = (t k * ‖w‖) • (wSeq k - w) := by
          rw [hnorm_eq]; conv_rhs => dsimp [wSeq]; rw [smul_sub, smul_smul, mul_assoc,
            mul_comm ‖w‖ (t k)⁻¹, ← mul_assoc, mul_inv_cancel₀ (ht_pos k).ne', one_mul]
        have hcone := (hzdir k).2
        rw [hdiff_eq, hnorm_eq, norm_smul, Real.norm_of_nonneg (mul_pos (ht_pos k) hw_pos).le]
          at hcone
        exact (mul_le_mul_iff_right₀ (mul_pos (ht_pos k) hw_pos)).mp (by linarith)
      refine secondSubderiv_charIndicator_eq_bot_of_tendsto_atBot hz ht_pos
        (squeeze_zero (fun k ↦ (ht_pos k).le)
          (fun k ↦ (div_lt_div_of_pos_right (hzdir k).1 hw_pos).le)
          (by simpa using tendsto_inv_nat.div_const ‖w‖))
        (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hw_dist
          (by simpa using tendsto_inv_nat.mul_const ‖w‖)))
        (fun k ↦ by simpa [wSeq, smul_smul, mul_inv_cancel₀ (ht_pos k).ne'] using hzS k) ?_
      rw [tendsto_atBot]; intro M; obtain ⟨K, hK⟩ := exists_nat_gt (-M / (2 * ‖w‖ ^ 2))
      refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
      have hin : ⟪zStar, wSeq k⟫_ℝ = (t k)⁻¹ * ⟪zStar, zSeq k - z⟫_ℝ := by
        dsimp [wSeq]; rw [real_inner_smul_right]
      have h1 := hzgt k; rw [show ‖zSeq k - z‖ = t k * ‖w‖ by
        dsimp [t]; rw [div_mul_cancel₀ _ hw_pos.ne'], mul_pow] at h1
      have hdiv : ((k : ℝ) + 1) ^ 3 * ‖w‖ ^ 2 < ⟪zStar, wSeq k⟫_ℝ / t k := by
        rw [show ⟪zStar, wSeq k⟫_ℝ / t k = ⟪zStar, zSeq k - z⟫_ℝ / (t k) ^ 2 by
          rw [hin]; field_simp [(ht_pos k).ne']]
        exact (lt_div_iff₀ (sq_pos_of_pos (ht_pos k))).mpr (by linarith)
      have hle : (K : ℝ) ≤ k := by exact_mod_cast hk
      have hcube : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 3 := by
        nlinarith [show (1 : ℝ) ≤ (k : ℝ) + 1 by linarith, sq_nonneg ((k : ℝ) + 1)]
      have hw2 : 0 < 2 * ‖w‖ ^ 2 := by positivity
      linarith [(div_lt_iff₀ hw2).mp (by linarith : -M / (2 * ‖w‖ ^ 2) < ((k : ℝ) + 1) ^ 3),
        show -2 * ⟪zStar, wSeq k⟫_ℝ / t k = -2 * (⟪zStar, wSeq k⟫_ℝ / t k) by ring]
  · rintro ⟨_, _, δ, hδ, ρ, hρ, γ, _, hb⟩ hbot
    rw [secondSubderiv_charIndicator_eq_liminf hz] at hbot
    obtain ⟨t, wSeq, ht_pos, ht0, hw_tend, hlim⟩ := exists_seq_tendsto_liminf_nhdsGT_prod_nhds _ w
    rw [hbot] at hlim
    have hmem_ev : ∀ᶠ k in atTop, z + t k • wSeq k ∈ S := by
      filter_upwards [hlim.eventually (Iio_mem_nhds (bot_lt_top : (⊥ : EReal) < ⊤))] with k hk
      by_contra hnot; classical simp only [hnot, ↓reduceIte, lt_self_iff_false] at hk
    have hge_ev : ∀ᶠ k in atTop, ((-2 * γ * ‖wSeq k‖ ^ 2 : ℝ) : EReal) ≤
        (by classical exact if z + t k • wSeq k ∈ S then
          ((-2 * ⟪zStar, wSeq k⟫_ℝ / t k : ℝ) : EReal) else ⊤) := by
      filter_upwards [hmem_ev, eventually_smul_mem_dirNhd hδ hρ (fun k ↦ (ht_pos k).le) ht0
        hw_tend] with k hmk hdk
      classical simp only [hmk, ↓reduceIte, EReal.coe_le_coe_iff]
      have h1 := hb (z + t k • wSeq k) hmk (by simpa [add_sub_cancel_left] using hdk)
      rw [add_sub_cancel_left, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (ht_pos k).le, mul_pow] at h1
      have h2 : ⟪zStar, wSeq k⟫_ℝ ≤ γ * t k * ‖wSeq k‖ ^ 2 :=
        (mul_le_mul_iff_right₀ (ht_pos k)).mp (by linarith)
      rw [le_div_iff₀ (ht_pos k)]; nlinarith
    have hlhs_tend : Tendsto (fun k ↦ ((-2 * γ * ‖wSeq k‖ ^ 2 : ℝ) : EReal)) atTop
        (𝓝 ((-2 * γ * ‖w‖ ^ 2 : ℝ) : EReal)) :=
      EReal.tendsto_coe.mpr (by simpa using (tendsto_const_nhds.mul (hw_tend.norm.pow 2)))
    exact EReal.coe_ne_bot _ (le_bot_iff.mp (le_of_tendsto_of_tendsto hlhs_tend hlim hge_ev))

/-- Strict lower-finiteness of the indicator second subderivative (`⊥ <` form): for `z ∈ S`
and `w ∈ posTangentConeAt S z`,
`⊥ < secondSubderiv (charIndicator S) z zStar w ↔ zStar ∈ dirProximalPrenormalCone S z w`. -/
theorem bot_lt_secondSubderiv_charIndicator_iff {S : Set H} {z w zStar : H} (hz : z ∈ S)
    (hw : w ∈ posTangentConeAt S z) :
    ⊥ < secondSubderiv (charIndicator S) z zStar w ↔ zStar ∈ dirProximalPrenormalCone S z w := by
  rw [bot_lt_iff_ne_bot]; exact secondSubderiv_charIndicator_ne_bot_iff hz hw

/-- Membership in `dirProximalNormalCone` from finiteness of the indicator second subderivative: if
`secondSubderiv (charIndicator S) z zStar w` is finite, then
`zStar ∈ dirProximalNormalCone S z w`. -/
theorem mem_dirProximalNormalCone_of_secondSubderiv_charIndicator_ne_top {S : Set H}
    {z w zStar : H} (hbot : secondSubderiv (charIndicator S) z zStar w ≠ ⊥)
    (htop : secondSubderiv (charIndicator S) z zStar w ≠ ⊤) :
    zStar ∈ dirProximalNormalCone S z w := by
  have hz : z ∈ S := by
    by_contra hnot; exact htop (secondSubderiv_charIndicator_of_notMem hnot zStar w)
  have hw_and : w ∈ posTangentConeAt S z ∧ 0 ≤ ⟪zStar, w⟫_ℝ := by
    by_contra hnot; rw [not_and_or, not_le] at hnot
    exact htop (secondSubderiv_charIndicator_eq_top_of_notMem hz hnot)
  have hpre := (secondSubderiv_charIndicator_ne_bot_iff hz hw_and.1).mp hbot
  exact ⟨hpre, le_antisymm (dirProximalPrenormalCone_subset_inner_nonpos S z w hpre) hw_and.2⟩

/-- Upper bound of the indicator second subderivative by `-supportFun`: for `z ∈ S`,
`secondSubderiv (charIndicator S) z zStar w` is at most
`-supportFun (innerₗ H) (secondOrderTangentSet S z w) zStar`
iff `(w ∈ posTangentConeAt S z ∧ 0 ≤ ⟪zStar, w⟫_ℝ) ∨ secondOrderTangentSet S z w = ∅`. -/
theorem secondSubderiv_charIndicator_le_neg_supportFun_iff {S : Set H} {z w zStar : H}
    (hz : z ∈ S) :
    secondSubderiv (charIndicator S) z zStar w ≤
        -supportFun (innerₗ H) (secondOrderTangentSet S z w) zStar ↔
      (w ∈ posTangentConeAt S z ∧ 0 ≤ ⟪zStar, w⟫_ℝ) ∨ secondOrderTangentSet S z w = ∅ := by
  constructor
  · intro hle; by_contra hnot; rw [not_or, not_and_or, not_le] at hnot
    have htop := secondSubderiv_charIndicator_eq_top_of_notMem hz hnot.1
    obtain ⟨s, hs⟩ := Set.ne_empty_iff_nonempty.mp hnot.2
    rw [htop, top_le_iff, EReal.neg_eq_top_iff] at hle
    exact EReal.coe_ne_bot _ (le_bot_iff.mp (hle ▸ le_supportFun (innerₗ H) hs zStar))
  · rintro (⟨hw, hzw⟩ | hempty)
    · rcases eq_or_lt_of_le hzw with hzero | hpos
      · have hpt : ∀ s ∈ secondOrderTangentSet S z w,
            secondSubderiv (charIndicator S) z zStar w ≤ -(⟪s, zStar⟫_ℝ : EReal) := by
          rintro s ⟨t, sSeq, ht_pos, ht0, hs_tend, hmem⟩
          rw [secondSubderiv_charIndicator_eq_liminf hz]
          let wSeq : ℕ → H := fun k ↦ w + ((1 / 2 : ℝ) * t k) • sSeq k
          have hp : Tendsto (fun k ↦ (t k, wSeq k)) atTop (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) :=
            (tendsto_nhdsWithin_iff.mpr ⟨ht0, Eventually.of_forall ht_pos⟩).prodMk (by
              simpa [wSeq] using tendsto_const_nhds.add ((tendsto_const_nhds.mul ht0).smul hs_tend))
          refine (hp.liminf_le_liminf_comp).trans ?_
          have hmem_k : ∀ k, z + t k • wSeq k ∈ S := fun k ↦ by
            rw [show z + t k • wSeq k = z + t k • w + ((1 / 2 : ℝ) * t k ^ 2) • sSeq k by
              dsimp [wSeq]; rw [smul_add, smul_smul, ← add_assoc]; congr 2; ring]; exact hmem k
          have hlim : Tendsto (fun k ↦ ((-⟪sSeq k, zStar⟫_ℝ : ℝ) : EReal)) atTop
              (𝓝 ((-⟪s, zStar⟫_ℝ : ℝ) : EReal)) := EReal.tendsto_coe.mpr
            ((continuous_id.inner continuous_const).neg.tendsto s |>.comp hs_tend)
          have hcomp : ((fun p : ℝ × H ↦ by classical exact if z + p.1 • p.2 ∈ S then
              ((-2 * ⟪zStar, p.2⟫_ℝ / p.1 : ℝ) : EReal) else (⊤ : EReal)) ∘
              fun k ↦ (t k, wSeq k)) = fun k ↦ ((-⟪sSeq k, zStar⟫_ℝ : ℝ) : EReal) := by
            ext k; dsimp; classical simp only [hmem_k k, ↓reduceIte]; congr 1; dsimp [wSeq]
            rw [inner_add_right, ← hzero, zero_add, real_inner_smul_right, real_inner_comm]
            field_simp [(ht_pos k).ne']
          rw [hcomp, hlim.liminf_eq, EReal.coe_neg]
        rw [EReal.le_neg, supportFun_le_iff]; exact fun s hs ↦ EReal.le_neg.mp (hpt s hs)
      · exact secondSubderiv_charIndicator_eq_bot_of_pos_inner hz hw hpos ▸ bot_le
    · rw [hempty, supportFun_empty, EReal.neg_bot]; exact le_top

end IndicatorSecondSubderiv

section SecondSubderivFiniteDim

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Finite-dimensional chain comparing `secondSubderiv`, `-supportFun`, and `-lowerGenSupportFun`:
for `z ∈ S`, `secondSubderiv (charIndicator S) z zStar w ≤ -supportFun (innerₗ H) _ zStar`
and `-supportFun ... ≤ -lowerGenSupportFun ...` hold iff
`(w ∈ posTangentConeAt S z ∧ 0 ≤ ⟪zStar, w⟫_ℝ) ∨ secondOrderTangentSet S z w = ∅`. -/
theorem secondSubderiv_charIndicator_le_neg_supportFun_chain_iff {S : Set H} {z w zStar : H}
    (hz : z ∈ S) :
    (secondSubderiv (charIndicator S) z zStar w ≤
        -supportFun (innerₗ H) (secondOrderTangentSet S z w) zStar ∧
      -supportFun (innerₗ H) (secondOrderTangentSet S z w) zStar ≤
        -lowerGenSupportFun (secondOrderTangentSet S z w) zStar) ↔
      (w ∈ posTangentConeAt S z ∧ 0 ≤ ⟪zStar, w⟫_ℝ) ∨ secondOrderTangentSet S z w = ∅ := by
  have h2 : -supportFun (innerₗ H) (secondOrderTangentSet S z w) zStar ≤
      -lowerGenSupportFun (secondOrderTangentSet S z w) zStar := EReal.neg_le_neg_iff.mpr
    (lowerGenSupportFun_le_supportFun (isClosed_secondOrderTangentSet S z w) zStar)
  rw [and_iff_left h2]; exact secondSubderiv_charIndicator_le_neg_supportFun_iff hz

private lemma exists_seq_mem_innerProximalNormalCone_of_mem_innerFrechetNormalCone {K : Set H}
    (hK : IsClosed K) {u zStar : H} (hz : zStar ∈ innerFrechetNormalCone K u) :
    ∃ (pSeq vSeq : ℕ → H), Tendsto pSeq atTop (𝓝 u) ∧ Tendsto vSeq atTop (𝓝 zStar) ∧
      ∀ k, vSeq k ∈ innerProximalNormalCone K (pSeq k) := by
  have hu : u ∈ K := hz.1; let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  choose p hpK hp_dist using fun k : ℕ ↦ hK.exists_infDist_eq_dist ⟨u, hu⟩ (u + t k • zStar)
  have hmin : ∀ k (y : H), y ∈ K → ‖u + t k • zStar - p k‖ ≤ ‖u + t k • zStar - y‖ := fun k y hy ↦
    by rw [← dist_eq_norm, ← hp_dist k, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hy
  let v : ℕ → H := fun k ↦ (t k)⁻¹ • (u + t k • zStar - p k)
  have hsq_le : ∀ k, ‖p k - u‖ ^ 2 ≤ 2 * t k * ⟪zStar, p k - u⟫_ℝ := fun k ↦ by
    have hnn : -‖u + t k • zStar - u‖ ≤ ‖u + t k • zStar - p k‖ := by
      linarith [norm_nonneg (u + t k • zStar - p k), norm_nonneg (u + t k • zStar - u)]
    have hsq := sq_le_sq' hnn (hmin k u hu)
    rw [show u + t k • zStar - p k = t k • zStar - (p k - u) by abel,
      add_sub_cancel_left, norm_sub_sq_real, real_inner_smul_left] at hsq; linarith
  have hp_bd_aux : ∀ k {C : ℝ}, 0 ≤ C → ‖p k - u‖ ^ 2 ≤ C * ‖p k - u‖ → ‖p k - u‖ ≤ C :=
    fun k C hC hsq ↦ if hp0 : ‖p k - u‖ = 0 then hp0.symm ▸ hC
      else le_of_mul_le_mul_right (by rwa [← sq]) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp0))
  have ht_nn : ∀ k, 0 ≤ t k := fun k ↦ (inv_nat_pos k).le
  have hp_lim : Tendsto p atTop (𝓝 u) := tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hp_bd_aux k (by positivity : 0 ≤ 2 * t k *
      ‖zStar‖) <| (hsq_le k).trans <| by
        calc 2 * t k * ⟪zStar, p k - u⟫_ℝ ≤ 2 * t k * (‖zStar‖ * ‖p k - u‖) :=
              mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by positivity)
          _ = (2 * t k * ‖zStar‖) * ‖p k - u‖ := by ring)
      (by simpa [t, one_div] using (tendsto_inv_nat.const_mul 2).mul_const ‖zStar‖)
  refine ⟨p, v, hp_lim, ?_, fun k ↦ smul_mem_innerProximalNormalCone
    (inv_pos.mpr (inv_nat_pos k)).le
    (sub_mem_innerProximalNormalCone_of_isMinOn_norm (hpK k) (hmin k))⟩
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ :=
    (mem_innerFrechetNormalCone_iff_exists_pos.mp hz).2 (ε / 4) (by positivity)
  obtain ⟨K, hK_ev⟩ := (hp_lim.eventually (Metric.ball_mem_nhds u hδ)).exists_forall_of_atTop
  refine ⟨K, fun k hk ↦ ?_⟩
  have hinner := hball (p k) (hpK k) (by simpa [Metric.mem_ball, dist_eq_norm] using hK_ev k hk)
  have hpv : ‖p k - u‖ ≤ t k * (ε / 2) := hp_bd_aux k (by positivity : 0 ≤ t k * (ε / 2)) <|
    (hsq_le k).trans <| by nlinarith [hinner, inv_nat_pos k]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
    show v k - zStar = -((t k)⁻¹ • (p k - u)) by dsimp [v]; rw [show u + t k • zStar - p k =
      t k • zStar - (p k - u) by abel, smul_sub, smul_smul,
      inv_mul_cancel₀ (inv_nat_pos k).ne', one_smul]; abel,
    norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (inv_nat_pos k).le)]
  exact (mul_le_mul_of_nonneg_left hpv (inv_nonneg.mpr (inv_nat_pos k).le)).trans_lt
    (by rw [← mul_assoc, inv_mul_cancel₀ (inv_nat_pos k).ne', one_mul]; exact half_lt_self hε)

private lemma innerProximalNormalCone_secondOrderTangentSet_subset_dirLimitingNormalCone
    {S : Set H} (hS : IsClosed S) {z w p : H} (hz : z ∈ S) :
    innerProximalNormalCone (secondOrderTangentSet S z w) p ⊆ dirLimitingNormalCone S z w := by
  intro v hv
  obtain ⟨hp_tan, γ, hγ, hb⟩ := mem_innerProximalNormalCone_iff.mp hv
  let r : ℝ := 1 / (4 * γ); have hr_pos : 0 < r := by dsimp [r]; positivity
  have hquad : ∀ y ∈ secondOrderTangentSet S z w,
      ‖r • v‖ ^ 2 + (1 / 2 : ℝ) * ‖y - p‖ ^ 2 ≤ ‖(p + r • v) - y‖ ^ 2 := fun y hy ↦ by
    rw [show (p + r • v) - y = r • v - (y - p) by abel, norm_sub_sq_real (r • v) (y - p),
      real_inner_smul_left]
    have h1 := mul_le_mul_of_nonneg_left (hb y hy) (by positivity : 0 ≤ 2 * r)
    have h2 : 2 * r * γ = 1 / 2 := by dsimp [r]; field_simp [hγ.ne']; norm_num
    linarith [h1.trans_eq (show 2 * r * (γ * ‖y - p‖ ^ 2) = 1 / 2 * ‖y - p‖ ^ 2 by
      rw [← mul_assoc, h2])]
  obtain ⟨τ, pSeq, hτ_pos, hτ0, hp_tend, hmem_S⟩ := mem_secondOrderTangentSet_iff.mp hp_tan
  obtain ⟨N, hN⟩ := (hp_tend.eventually (Metric.ball_mem_nhds p zero_lt_one)).exists_forall_of_atTop
  let τ' : ℕ → ℝ := fun k ↦ τ (k + N); let p' : ℕ → H := fun k ↦ pSeq (k + N)
  let α : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * (τ' k) ^ 2
  have hα_pos : ∀ k, 0 < α k := fun k ↦ mul_pos (by norm_num) (sq_pos_of_pos (hτ_pos (k + N)))
  choose q hqS hq_dist using fun k : ℕ ↦
    hS.exists_infDist_eq_dist ⟨z, hz⟩ (z + τ' k • w + α k • (p + r • v))
  let sSeq : ℕ → H := fun k ↦ (α k)⁻¹ • (q k - (z + τ' k • w))
  have hle_p : ∀ k, ‖(p + r • v) - sSeq k‖ ≤ ‖(p + r • v) - p' k‖ := fun k ↦ by
    have hmin : ‖(z + τ' k • w + α k • (p + r • v)) - q k‖ ≤
        ‖(z + τ' k • w + α k • (p + r • v)) - (z + τ' k • w + α k • p' k)‖ := by
      rw [← dist_eq_norm, ← hq_dist k, ← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem (hmem_S (k + N))
    rw [show (z + τ' k • w + α k • (p + r • v)) - q k = α k • ((p + r • v) - sSeq k) by
        dsimp [sSeq]; rw [smul_sub, smul_smul, mul_inv_cancel₀ (hα_pos k).ne', one_smul]; abel,
      show (z + τ' k • w + α k • (p + r • v)) - (z + τ' k • w + α k • p' k) =
        α k • ((p + r • v) - p' k) by rw [smul_sub]; abel,
      norm_smul, norm_smul, Real.norm_of_nonneg (hα_pos k).le,
      mul_le_mul_iff_right₀ (hα_pos k)] at hmin; exact hmin
  have hs_ball : ∀ k, sSeq k ∈ Metric.closedBall (p + r • v) (‖r • v‖ + 1) := fun k ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    have hp_close : ‖p' k - p‖ < 1 := by
      simpa [p', Metric.mem_ball, dist_eq_norm] using hN (k + N) (Nat.le_add_left N k)
    linarith [hle_p k, norm_sub_le (r • v) (p' k - p),
      show ‖(p + r • v) - p' k‖ = ‖r • v - (p' k - p)‖ from by congr 1; abel]
  obtain ⟨s₀, _, φ, hφ, hs_lim⟩ :=
    (isCompact_closedBall (p + r • v) (‖r • v‖ + 1)).tendsto_subseq hs_ball
  have hs₀_tan : s₀ ∈ secondOrderTangentSet S z w := by
    refine mem_secondOrderTangentSet_iff.mpr ⟨fun k ↦ τ' (φ k), fun k ↦ sSeq (φ k),
      fun k ↦ hτ_pos (φ k + N), (hτ0.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop,
      hs_lim, fun k ↦ ?_⟩
    rw [show z + τ' (φ k) • w + ((1 / 2 : ℝ) * τ' (φ k) ^ 2) • sSeq (φ k) = q (φ k) by
      change z + τ' (φ k) • w + α (φ k) • ((α (φ k))⁻¹ • (q (φ k) - (z + τ' (φ k) • w))) = q (φ k)
      rw [smul_smul, mul_inv_cancel₀ (hα_pos (φ k)).ne', one_smul, add_sub_cancel]]
    exact hqS (φ k)
  have hs₀_eq : s₀ = p := by
    have hlim_r : Tendsto (fun k ↦ ‖(p + r • v) - p' (φ k)‖) atTop (𝓝 ‖r • v‖) := by
      simpa [add_sub_cancel_left] using ((tendsto_const_nhds (x := p + r • v)).sub
        ((hp_tend.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop)).norm
    have hs₀_le : ‖(p + r • v) - s₀‖ ≤ ‖r • v‖ := le_of_tendsto_of_tendsto'
      (((tendsto_const_nhds (x := p + r • v)).sub hs_lim).norm) hlim_r fun k ↦ hle_p (φ k)
    have hsq1 : ‖(p + r • v) - s₀‖ ^ 2 ≤ ‖r • v‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg ((p + r • v) - s₀), norm_nonneg (r • v)]) hs₀_le
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [hquad s₀ hs₀_tan]) (sq_nonneg _))))
  rw [hs₀_eq] at hs_lim
  have hτφ0 : Tendsto (fun k ↦ τ' (φ k)) atTop (𝓝 (0 : ℝ)) :=
    (hτ0.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop
  refine ⟨hz, fun k ↦ τ' (φ k), fun k ↦ w + ((1 / 2 : ℝ) * τ' (φ k)) • sSeq (φ k),
    fun k ↦ r⁻¹ • ((p + r • v) - sSeq (φ k)), fun k ↦ hτ_pos (φ k + N), hτφ0,
    by simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul hτφ0).smul hs_lim),
    by simpa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr_pos.ne'] using
      (((tendsto_const_nhds (x := p + r • v)).sub hs_lim).const_smul r⁻¹), fun k ↦ ?_⟩
  have hq_eq : z + τ' (φ k) • (w + ((1 / 2 : ℝ) * τ' (φ k)) • sSeq (φ k)) = q (φ k) := by
    calc z + τ' (φ k) • (w + ((1 / 2 : ℝ) * τ' (φ k)) • sSeq (φ k))
        = z + τ' (φ k) • w + α (φ k) • sSeq (φ k) := by
          dsimp [α]; rw [smul_add, smul_smul, ← add_assoc]; congr 2; ring
      _ = q (φ k) := by
          dsimp [sSeq]; rw [smul_smul, mul_inv_cancel₀ (hα_pos (φ k)).ne', one_smul, add_sub_cancel]
  have hscaled := smul_mem_innerFrechetNormalCone (inv_pos.mpr (mul_pos (hα_pos (φ k)) hr_pos)).le
    (innerProximalNormalCone_subset_innerFrechetNormalCone S (q (φ k))
      (sub_mem_innerProximalNormalCone_of_isMinOn_norm (hqS (φ k)) fun y hy ↦ by
        rw [← dist_eq_norm, ← hq_dist (φ k), ← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem hy))
  have heq : (α (φ k) * r)⁻¹ • ((z + τ' (φ k) • w + α (φ k) • (p + r • v)) - q (φ k)) =
      r⁻¹ • ((p + r • v) - sSeq (φ k)) := by
    rw [show (z + τ' (φ k) • w + α (φ k) • (p + r • v)) - q (φ k) =
        α (φ k) • ((p + r • v) - sSeq (φ k)) by dsimp [sSeq]; rw [smul_sub, smul_smul,
        mul_inv_cancel₀ (hα_pos (φ k)).ne', one_smul]; abel,
      smul_smul, mul_inv, mul_comm (α (φ k))⁻¹ r⁻¹, mul_assoc,
      inv_mul_cancel₀ (hα_pos (φ k)).ne', mul_one]
  dsimp only; rw [hq_eq, ← heq]; exact hscaled

/-- In finite dimension, for closed `S`, `z ∈ S`, and `w s : H`,
`innerLimitingNormalCone (secondOrderTangentSet S z w) s ⊆ dirLimitingNormalCone S z w`. -/
theorem innerLimitingNormalCone_secondOrderTangentSet_subset_dirLimitingNormalCone {S : Set H}
    (hS : IsClosed S) {z : H} (hz : z ∈ S) (w s : H) :
    innerLimitingNormalCone (secondOrderTangentSet S z w) s ⊆ dirLimitingNormalCone S z w := by
  have hfr : ∀ u : H,
      innerFrechetNormalCone (secondOrderTangentSet S z w) u ⊆ dirLimitingNormalCone S z w := by
    intro u zStar hzStar
    obtain ⟨_, vSeq, _, hv, hmem⟩ :=
      exists_seq_mem_innerProximalNormalCone_of_mem_innerFrechetNormalCone
        (isClosed_secondOrderTangentSet S z w) hzStar
    exact mem_dirLimitingNormalCone_of_tendsto tendsto_const_nhds hv (Eventually.of_forall fun k ↦
      innerProximalNormalCone_secondOrderTangentSet_subset_dirLimitingNormalCone hS hz (hmem k))
  intro zStar hzStar
  obtain ⟨uSeq, _, _, _, hz_tend, hmem⟩ := mem_innerLimitingNormalCone_iff_exists_seq.mp hzStar
  exact mem_dirLimitingNormalCone_of_tendsto tendsto_const_nhds hz_tend
    (Eventually.of_forall fun k ↦ hfr (uSeq k) (hmem k))

end SecondSubderivFiniteDim

/-! ### Part 3: Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private lemma isClosed_parabolaEpiSet : IsClosed parabolaEpiSet := by
  rw [show parabolaEpiSet = {u : EuclideanSpace ℝ (Fin 2) | u 0 ^ 2 - u 1 ≤ 0} by
    ext u; simp [mem_parabolaEpiSet_iff]]
  exact isClosed_le (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2).sub
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)) continuous_const

private lemma convex_parabolaEpiSet : Convex ℝ parabolaEpiSet := by
  intro u hu v hv a b ha hb hab; rw [mem_parabolaEpiSet_iff] at hu hv ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have ha1 : 1 - a = b := sub_eq_of_eq_add (add_comm a b ▸ hab).symm
  have hb1 : 1 - b = a := sub_eq_of_eq_add hab.symm
  have hdiff : a * u 0 ^ 2 + b * v 0 ^ 2 - (a * u 0 + b * v 0) ^ 2 = a * b * (u 0 - v 0) ^ 2 := by
    calc a * u 0 ^ 2 + b * v 0 ^ 2 - (a * u 0 + b * v 0) ^ 2
        = a * (1 - a) * u 0 ^ 2 + b * (1 - b) * v 0 ^ 2 - 2 * a * b * (u 0 * v 0) := by ring
      _ = a * b * (u 0 - v 0) ^ 2 := by rw [ha1, hb1]; ring
  nlinarith [mul_nonneg ha hb, sq_nonneg (u 0 - v 0)]

/-- Strict separation witness between `lowerGenSupportFun` and `supportFun` on `coordAxesSet`. -/
theorem lowerGenSupportFun_coordAxesSet_sep_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    lowerGenSupportFun coordAxesSet e₀ = 0 ∧
      supportFun (innerₗ (EuclideanSpace ℝ (Fin 2))) coordAxesSet e₀ = ⊤ ∧
      lowerGenSupportFun coordAxesSet e₀ <
        supportFun (innerₗ (EuclideanSpace ℝ (Fin 2))) coordAxesSet e₀ ∧
      lowerGenSupportFun coordAxesSet (e₀ + e₁) = ⊤ := by
  intro e₀ e₁
  have hcone : ∀ c : ℝ, 0 < c → ∀ x ∈ coordAxesSet, c • x ∈ coordAxesSet := by
    rintro c _ x (hx0 | hx1) <;> [exact Or.inl (by simp [hx0]); exact Or.inr (by simp [hx1])]
  have htr : ((0 : EuclideanSpace ℝ (Fin 2)) + ·) '' coordAxesSet = coordAxesSet := by ext x; simp
  have he₀_lim : e₀ ∈ innerLimitingNormalCone coordAxesSet 0 := by
    rw [mem_innerLimitingNormalCone_iff, mem_limitingNormalCone_coordAxesSet_zero_iff]
    exact Or.inr (by simp [e₀, EuclideanSpace.inner_single_left])
  have he₀₁_not : e₀ + e₁ ∉ innerLimitingNormalCone coordAxesSet 0 := by
    rw [mem_innerLimitingNormalCone_iff, mem_limitingNormalCone_coordAxesSet_zero_iff]
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hlower_e₀ : lowerGenSupportFun coordAxesSet e₀ = 0 := by
    have h := lowerGenSupportFun_translate_cone ⟨0, zero_mem_coordAxesSet⟩ hcone 0 e₀
    rw [htr] at h; classical simpa [he₀_lim] using h
  have hsup_e₀ : supportFun (innerₗ (EuclideanSpace ℝ (Fin 2))) coordAxesSet e₀ = ⊤ := by
    rw [eq_top_iff, ← EReal.ge_of_forall_gt_iff_ge]; intro r _
    have hle := le_supportFun (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (show (r + 1) • e₀ ∈ coordAxesSet from Or.inr (by simp [e₀])) e₀
    rw [show innerₗ (EuclideanSpace ℝ (Fin 2)) ((r + 1) • e₀) e₀ = r + 1 by simp [e₀]] at hle
    exact (EReal.coe_lt_coe_iff.mpr (lt_add_one r)).le.trans hle
  have hlower_e₀₁ : lowerGenSupportFun coordAxesSet (e₀ + e₁) = ⊤ := by
    have h := lowerGenSupportFun_translate_cone ⟨0, zero_mem_coordAxesSet⟩ hcone 0 (e₀ + e₁)
    rw [htr] at h; classical simpa [he₀₁_not] using h
  refine ⟨hlower_e₀, hsup_e₀, ?_, hlower_e₀₁⟩; rw [hlower_e₀, hsup_e₀]; exact EReal.coe_lt_top 0

/-- Convex `lowerGenSupportFun` equality witness on `Set.Iic (0 : ℝ)`. -/
theorem lowerGenSupportFun_Iic_zero_witness :
    lowerGenSupportFun (Set.Iic (0 : ℝ)) 1 = 0 ∧ lowerGenSupportFun (Set.Iic (0 : ℝ)) (-1) = ⊤ := by
  rw [lowerGenSupportFun_eq_supportFun_of_convex isClosed_Iic (convex_Iic (0 : ℝ)) 1,
    lowerGenSupportFun_eq_supportFun_of_convex isClosed_Iic (convex_Iic (0 : ℝ)) (-1)]
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · rw [supportFun_le_iff]; intro x hx; simpa using EReal.coe_le_coe_iff.mpr (Set.mem_Iic.mp hx)
  · simpa only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, mul_zero, EReal.coe_zero]
      using le_supportFun (innerₗ ℝ) (Set.mem_Iic.mpr (le_rfl : (0 : ℝ) ≤ 0)) (1 : ℝ)
  · rw [eq_top_iff, ← EReal.ge_of_forall_gt_iff_ge]; intro r _
    have hle := le_supportFun (innerₗ ℝ) (Set.mem_Iic.mpr (min_le_left 0 (-(r + 1)))) (-1 : ℝ)
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at hle
    exact (EReal.coe_le_coe_iff.mpr (by nlinarith [min_le_right (0 : ℝ) (-(r + 1))])).trans hle

/-- Convex `lowerGenSupportFun` witness on `parabolaEpiSet`. -/
theorem lowerGenSupportFun_parabolaEpiSet_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    lowerGenSupportFun parabolaEpiSet ((2 : ℝ) • e₀ - e₁) = 1 ∧
      lowerGenSupportFun parabolaEpiSet (-e₁) = 0 ∧
      lowerGenSupportFun parabolaEpiSet e₁ = ⊤ := by
  intro e₀ e₁
  simp_rw [lowerGenSupportFun_eq_supportFun_of_convex isClosed_parabolaEpiSet convex_parabolaEpiSet]
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_, ?_⟩
  · rw [supportFun_le_iff]; intro u hu; rw [mem_parabolaEpiSet_iff] at hu
    simp only [innerₗ_apply_apply, inner_sub_right, real_inner_smul_right,
      EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, e₀, e₁]
    exact EReal.coe_le_coe_iff.mpr (by nlinarith [sq_nonneg (u 0 - 1)])
  · have hmem : e₀ + e₁ ∈ parabolaEpiSet := by simp [mem_parabolaEpiSet_iff, e₀, e₁]
    have hle := le_supportFun (innerₗ (EuclideanSpace ℝ (Fin 2))) hmem ((2 : ℝ) • e₀ - e₁)
    rw [show innerₗ (EuclideanSpace ℝ (Fin 2)) (e₀ + e₁) ((2 : ℝ) • e₀ - e₁) = 1 by
      simp [e₀, e₁, inner_sub_right, real_inner_smul_right, EuclideanSpace.inner_single_right]
      norm_num] at hle; exact hle
  · rw [supportFun_le_iff]; intro u hu; rw [mem_parabolaEpiSet_iff] at hu
    rw [innerₗ_apply_apply, inner_neg_right, EuclideanSpace.inner_single_right]
    exact EReal.coe_le_coe_iff.mpr (by simp; nlinarith [sq_nonneg (u 0)])
  · have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ parabolaEpiSet := by simp [mem_parabolaEpiSet_iff]
    simpa only [map_zero, LinearMap.zero_apply, EReal.coe_zero] using
      le_supportFun (innerₗ (EuclideanSpace ℝ (Fin 2))) h0 (-e₁)
  · rw [eq_top_iff, ← EReal.ge_of_forall_gt_iff_ge]; intro r _
    have hmem : (max 0 r) • e₁ ∈ parabolaEpiSet := by simp [mem_parabolaEpiSet_iff, e₁]
    have hle := le_supportFun (innerₗ (EuclideanSpace ℝ (Fin 2))) hmem e₁
    rw [show innerₗ (EuclideanSpace ℝ (Fin 2)) ((max 0 r) • e₁) e₁ = max 0 r by simp [e₁]] at hle
    exact (EReal.coe_le_coe_iff.mpr (le_max_right 0 r)).trans hle

/-- Smooth second-subderivative witness: on `ℝ`,
`secondSubderiv (fun x ↦ ((x ^ 2 : ℝ) : EReal)) 0 0 1 = 2`. -/
theorem secondSubderiv_sq_real_witness :
    secondSubderiv (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) 0 0 1 = 2 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2; let f' : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ innerSL ℝ (2 * x)
  let H₂ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
    (innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).comp ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
  have hf : ∀ y : ℝ, HasFDerivAt f (f' y) y := fun y ↦ by
    convert (by simpa [f] using hasDerivAt_pow 2 y : HasDerivAt f (2 * y) y).hasFDerivAt using 1
    ext; simp [f', mul_comm]
  have hf' : HasFDerivAt f' H₂ 0 := ((innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).hasFDerivAt).comp 0
    (by simpa using (hasFDerivAt_id (0 : ℝ)).const_mul (2 : ℝ))
  have h1 : ((innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) 1 1) = 1 := by change ⟪(1 : ℝ), 1⟫_ℝ = 1; simp
  have hval : H₂ 1 1 = 2 := by simp [H₂, h1]
  rw [secondSubderiv_coe_eq_of_hasFDerivAt (Eventually.of_forall hf) (by simp [f']) hf', hval]
  norm_cast

/-- Indicator second-subderivative witness on `parabolaEpiSet` separating finite positive (`2`),
`⊥`, and `⊤`. -/
theorem secondSubderiv_parabolaEpiSet_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    secondSubderiv (charIndicator parabolaEpiSet) 0 (-e₁) e₀ = 2 ∧
      -e₁ ∈ dirProximalNormalCone parabolaEpiSet 0 e₀ ∧
      secondSubderiv (charIndicator parabolaEpiSet) 0 e₀ e₀ = ⊥ ∧
      secondSubderiv (charIndicator parabolaEpiSet) 0 e₁ e₀ = ⊥ ∧
      e₁ ∉ dirProximalPrenormalCone parabolaEpiSet 0 e₀ ∧
      secondSubderiv (charIndicator parabolaEpiSet) 0 (-e₀) e₀ = ⊤ := by
  intro e₀ e₁
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ parabolaEpiSet := by simp [mem_parabolaEpiSet_iff]
  have he₀_tan : e₀ ∈ posTangentConeAt parabolaEpiSet 0 :=
    mem_posTangentConeAt_of_mem_secondOrderTangentSet
      two_smul_single_one_mem_secondOrderTangentSet_parabolaEpiSet
  have hfinite : secondSubderiv (charIndicator parabolaEpiSet) 0 (-e₁) e₀ = 2 := by
    refine le_antisymm ?_ ?_
    · have hle_sup := (secondSubderiv_charIndicator_le_neg_supportFun_iff
          (zStar := -e₁) h0_mem).mpr (Or.inl
        ⟨he₀_tan, by rw [inner_neg_left, EuclideanSpace.inner_single_left]; simp [e₀]⟩)
      have hsup := le_supportFun (innerₗ (EuclideanSpace ℝ (Fin 2)))
        two_smul_single_one_mem_secondOrderTangentSet_parabolaEpiSet (-e₁)
      rw [show innerₗ (EuclideanSpace ℝ (Fin 2)) ((2 : ℝ) • e₁) (-e₁) = -2 by simp [e₁]] at hsup
      refine hle_sup.trans ?_; rw [EReal.coe_neg] at hsup
      exact (EReal.neg_le_neg_iff.mpr hsup).trans_eq (by rw [neg_neg]; norm_cast)
    · rw [secondSubderiv_charIndicator_eq_liminf h0_mem]
      have hlim_lb : Filter.liminf (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          ((2 * (p.2 0) ^ 2 : ℝ) : EReal)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 e₀) = 2 := by
        have hp0 : Tendsto (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0)
            (𝓝[>] (0 : ℝ) ×ˢ 𝓝 e₀) (𝓝 (1 : ℝ)) := ((by simp [e₀] : e₀ 0 = 1) ▸
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto).comp tendsto_snd
        exact (EReal.tendsto_coe.mpr (by simpa using tendsto_const_nhds.mul (hp0.pow 2))).liminf_eq
      rw [← hlim_lb]; refine Filter.liminf_le_liminf ?_
      filter_upwards [tendsto_fst (self_mem_nhdsWithin : (Ioi (0 : ℝ)) ∈ 𝓝[>] (0 : ℝ))]
        with p (hp_pos : 0 < p.1)
      classical by_cases hmem : 0 + p.1 • p.2 ∈ parabolaEpiSet
      · simp only [hmem, ↓reduceIte, EReal.coe_le_coe_iff]
        rw [mem_parabolaEpiSet_iff, zero_add] at hmem
        simp only [PiLp.smul_apply, smul_eq_mul] at hmem
        have hmul : p.1 ^ 2 * (p.2 0) ^ 2 ≤ p.1 * p.2 1 := by simpa [mul_pow] using hmem
        have hdiv : 2 * (p.2 0) ^ 2 ≤ 2 * p.2 1 / p.1 := by rw [le_div_iff₀ hp_pos]; nlinarith
        have hin : -2 * ⟪-e₁, p.2⟫_ℝ / p.1 = 2 * p.2 1 / p.1 := by
          rw [inner_neg_left, EuclideanSpace.inner_single_left]; simp
        linarith
      · simp only [hmem, ↓reduceIte, le_top]
  have hprox_neg_e₁ : -e₁ ∈ dirProximalNormalCone parabolaEpiSet 0 e₀ :=
    mem_dirProximalNormalCone_of_secondSubderiv_charIndicator_ne_top
      (hfinite ▸ EReal.coe_ne_bot 2) (hfinite ▸ EReal.coe_ne_top 2)
  have hbot_e₀ : secondSubderiv (charIndicator parabolaEpiSet) 0 e₀ e₀ = ⊥ :=
    secondSubderiv_charIndicator_eq_bot_of_pos_inner h0_mem he₀_tan (by simp [e₀])
  have hbot_e₁ : secondSubderiv (charIndicator parabolaEpiSet) 0 e₁ e₀ = ⊥ := by
    let s : ℕ → ℝ := fun k ↦ (1 : ℝ) / (k + 1); let t : ℕ → ℝ := fun k ↦ (s k) ^ 2
    let wSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ e₀ + s k • e₁
    have hmem_k : ∀ k : ℕ, 0 + t k • wSeq k ∈ parabolaEpiSet := fun k ↦ by
      have h0 : (0 + t k • wSeq k) 0 = t k := by simp [wSeq, e₀, e₁]
      have h1 : (0 + t k • wSeq k) 1 = t k * s k := by simp [wSeq, e₀, e₁]
      rw [mem_parabolaEpiSet_iff, h0, h1]
      have hs1 : s k ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hs2 : s k ^ 2 ≤ s k := by nlinarith [hs1, (inv_nat_pos k).le]
      calc t k ^ 2 = s k ^ 2 * s k ^ 2 := by dsimp [t]; ring
        _ ≤ s k ^ 2 * s k := mul_le_mul_of_nonneg_left hs2 (sq_nonneg _)
        _ = t k * s k := rfl
    have hw_tend : Tendsto wSeq atTop (𝓝 e₀) := by
      simpa [wSeq, s] using (tendsto_const_nhds (x := e₀)).add (tendsto_inv_nat.smul_const e₁)
    refine secondSubderiv_charIndicator_eq_bot_of_tendsto_atBot h0_mem
      (fun k ↦ sq_pos_of_pos (inv_nat_pos k)) (by simpa [t] using tendsto_inv_nat.pow 2)
      hw_tend hmem_k ?_
    have hval : (fun k ↦ -2 * ⟪e₁, wSeq k⟫_ℝ / t k) = fun k : ℕ ↦ -2 * ((k : ℝ) + 1) := by
      ext k
      have hin : ⟪e₁, wSeq k⟫_ℝ = s k := by
        simp [wSeq, e₀, e₁, inner_add_right, real_inner_smul_right,
          EuclideanSpace.inner_single_right]
      rw [hin]; dsimp [t, s]; field_simp
    rw [hval, tendsto_atBot]; intro M; obtain ⟨K, hK⟩ := exists_nat_gt (-M / 2)
    refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
    linarith [show (K : ℝ) ≤ k from by exact_mod_cast hk]
  have hnot_pre : e₁ ∉ dirProximalPrenormalCone parabolaEpiSet 0 e₀ := by
    rw [← secondSubderiv_charIndicator_ne_bot_iff h0_mem he₀_tan]; exact not_not.mpr hbot_e₁
  have htop_neg_e₀ : secondSubderiv (charIndicator parabolaEpiSet) 0 (-e₀) e₀ = ⊤ :=
    secondSubderiv_charIndicator_eq_top_of_notMem h0_mem (Or.inr (by
      rw [inner_neg_left, EuclideanSpace.inner_single_left]; simp [e₀]))
  exact ⟨hfinite, hprox_neg_e₁, hbot_e₀, hbot_e₁, hnot_pre, htop_neg_e₀⟩

/-- Indicator second-subderivative witnesses on `coordAxesSet` and `cuspCurveSet`: `e₁` gives `0`
despite `e₁ ∉ innerProximalNormalCone coordAxesSet 0`; `-e₁` gives `⊥` despite `-e₁ ∈
innerFrechetNormalCone (posTangentConeAt cuspCurveSet 0) e₀`. -/
theorem secondSubderiv_coordAxesSet_and_cuspCurveSet_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    secondSubderiv (charIndicator coordAxesSet) 0 e₁ e₀ = 0 ∧
      e₁ ∉ innerProximalNormalCone coordAxesSet 0 ∧
      secondSubderiv (charIndicator cuspCurveSet) 0 (-e₁) e₀ = ⊥ ∧
      -e₁ ∈ innerFrechetNormalCone (posTangentConeAt cuspCurveSet 0) e₀ := by
  intro e₀ e₁
  have hcoord : secondSubderiv (charIndicator coordAxesSet) 0 e₁ e₀ = 0 := by
    rw [secondSubderiv_charIndicator_eq_liminf zero_mem_coordAxesSet]
    have hp0 : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin 2) in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 e₀, 0 < p.2 0 :=
      (((by simp [e₀] : e₀ 0 = 1) ▸ (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ)
        0).continuousAt.tendsto).comp tendsto_snd).eventually (Ioi_mem_nhds zero_lt_one)
    have hev_zero : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ by classical exact if 0 + p.1 • p.2 ∈
        coordAxesSet then ((-2 * ⟪e₁, p.2⟫_ℝ / p.1 : ℝ) : EReal) else (⊤ : EReal)) =ᶠ[
        𝓝[>] (0 : ℝ) ×ˢ 𝓝 e₀] fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ by
        classical exact if 0 + p.1 • p.2 ∈ coordAxesSet then (0 : EReal) else (⊤ : EReal) := by
      filter_upwards [tendsto_fst (self_mem_nhdsWithin : (Ioi (0 : ℝ)) ∈ 𝓝[>] (0 : ℝ)), hp0]
        with p ht hp2
      classical by_cases hmem : 0 + p.1 • p.2 ∈ coordAxesSet
      · have hp2_1 : p.2 1 = 0 := by
          rcases mem_coordAxesSet_iff.mp hmem with h0 | h1
          · simp only [zero_add, PiLp.smul_apply, smul_eq_mul] at h0
            exact absurd h0 (mul_pos ht hp2).ne'
          · simp only [zero_add, PiLp.smul_apply, smul_eq_mul] at h1
            exact (mul_eq_zero.mp h1).resolve_left ht.ne'
        have hin : ⟪e₁, p.2⟫_ℝ = 0 := by rw [EuclideanSpace.inner_single_left]; simp [hp2_1]
        simp only [hmem, ↓reduceIte, hin, mul_zero, zero_div, EReal.coe_zero]
      · simp only [hmem, ↓reduceIte]
    rw [Filter.liminf_congr hev_zero]; refine le_antisymm ?_ ?_
    · have hp : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / (k + 1), e₀)) atTop (𝓝[>] (0 : ℝ) ×ˢ 𝓝 e₀) :=
        (tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_nat, Eventually.of_forall inv_nat_pos⟩).prodMk
          tendsto_const_nhds
      have hcomp : ((fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ by classical exact if 0 + p.1 • p.2 ∈
          coordAxesSet then (0 : EReal) else (⊤ : EReal)) ∘ fun k : ℕ ↦ ((1 : ℝ) / (k + 1), e₀))
          = fun _ ↦ (0 : EReal) := by
        ext k; dsimp
        have hmem_k : 0 + ((1 : ℝ) / (k + 1)) • e₀ ∈ coordAxesSet := Or.inr (by simp [e₀])
        classical simp only [hmem_k, ↓reduceIte]
      exact (hp.liminf_le_liminf_comp).trans (by rw [hcomp, Filter.liminf_const])
    · refine Filter.le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun p ↦ ?_)
      classical split_ifs <;> simp
  have hwit := neg_single_one_sep_innerFrechet_posTangentConeAt_dirProximal_cuspCurveSet
  have hcusp_bot : secondSubderiv (charIndicator cuspCurveSet) 0 (-e₁) e₀ = ⊥ := by
    by_contra hne
    exact hwit.2 ⟨(secondSubderiv_charIndicator_ne_bot_iff
      (by simp [mem_cuspCurveSet_iff]) hwit.1.1).mp hne,
      (show ⟪-e₁, e₀⟫_ℝ = 0 by rw [inner_neg_left, EuclideanSpace.inner_single_left]; simp [e₀])⟩
  exact ⟨hcoord, coordAxesSet_dirProximal_witness.2.1, hcusp_bot, hwit.1⟩
end Witnesses
end VariationalAnalysis
