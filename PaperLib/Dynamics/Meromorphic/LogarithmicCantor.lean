module

public import PaperLib.Dynamics.Meromorphic.LogarithmicFrostman

import PaperLib.MeasureTheory.Geometric.PointwiseFrostman

/-!
# Full Planar Hausdorff Dimension for Finite-Order Logarithmic Tracts

This module proves the Barański–Schubert / McMullen escaping-dimension lower bound for finite-order
transcendental meromorphic functions in class $\mathcal{B}$ admitting $\infty$ as a meromorphic
asymptotic value, strictly under standard Lean axioms:
`Dynamics.ofReal_le_dimH_meromorphicEscapingSet_of_logarithmicTract` proves
`ENNReal.ofReal t ≤ dimH (meromorphicEscapingSet f)` for every `t < 2`, yielding
`2 ≤ dimH (meromorphicEscapingSet f)`
(`Dynamics.two_le_dimH_meromorphicEscapingSet_of_logarithmicTract`).

Combining `Dynamics.exists_logarithmicTract_coordinates` with the child-disk packing
`Dynamics.exists_child_disks_of_logarithmicTract`, we build a branching tree of nested univalent
logarithmic branches `compMap`, extract a uniform-splitting probability measure on the compact
path space `Sym`, push it forward to a compact set escaping under `z ↦ z_ref + Complex.exp z`, and
bound ball masses via `LogarithmicFrostman` cut packing to apply
`MeasureTheory.ofReal_le_dimH_of_eventually_measure_ball_le_mul`.

## Main declarations

* `Dynamics.ofReal_le_dimH_meromorphicEscapingSet_of_logarithmicTract`
* `Dynamics.two_le_dimH_meromorphicEscapingSet_of_logarithmicTract`

## References

* Volker Mayer, Mariusz Urbański, *The exact value of Hausdorff dimension of escaping sets of
  class $\mathcal{B}$ meromorphic functions*, arXiv:2103.02254 (2021) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Filter LogarithmicTree MeasureTheory Metric OnePoint Real Set Topology ValueDistribution
open scoped ENNReal NNReal

section MainTheorem

private lemma exists_cantor_frostman_measure {f : ℂ → ℂ} {z_ref : ℂ} {R₁ A C W₀ : ℝ}
    {G : ℂ → ℂ} (hR₁ : 2 < R₁) (hA : 1 ≤ A) (hC : 0 < C)
    (hG_an : AnalyticOnNhd ℂ G {w : ℂ | Real.log R₁ < w.re})
    (hG_inj : InjOn G {w : ℂ | Real.log R₁ < w.re})
    (hG_f : ∀ w : ℂ, Real.log R₁ < w.re →
      poleMultiplicity f (z_ref + Complex.exp (G w)) = 0 ∧
      meroEval f (z_ref + Complex.exp (G w)) = z_ref + Complex.exp w)
    (hG_disj : ∀ w₁ w₂ : ℂ, Real.log R₁ < w₁.re → Real.log R₁ < w₂.re → ∀ k : ℤ,
      G w₁ = G w₂ + (k : ℂ) * (2 * Real.pi * Complex.I) → w₁ = w₂ ∧ k = 0)
    (hG_low : ∀ w : ℂ, W₀ ≤ w.re → Real.log (w.re / C) / A ≤ (G w).re)
    (hG_deriv : ∀ w : ℂ, Real.log R₁ < w.re →
      ‖deriv G w‖ ≤ 4 * (Real.pi + 1) / (w.re - Real.log R₁))
    (hG_ray : ∀ t₀ t : ℝ, Real.log R₁ + 1 ≤ t₀ → t₀ ≤ t →
      (G (t : ℂ)).re ≤ (G (t₀ : ℂ)).re + 4 * (Real.pi + 1) * Real.log (t - Real.log R₁))
    {t : ℝ} (ht_pos : 0 < t) (ht_lt : t < 2) :
    ∃ (E : Set ℂ) (ν : Measure ℂ) (C_fr : ℝ),
      ν E ≠ 0 ∧ 0 < C_fr ∧
      ((fun ζ : ℂ ↦ z_ref + Complex.exp ζ) '' E ⊆ meromorphicEscapingSet f) ∧
      ∀ x : ℂ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ν (Metric.ball x r) ≤ ENNReal.ofReal (C_fr * r ^ t) := by
  classical
  let a : ℝ := Real.log R₁
  have ha_pos : 0 < a := Real.log_pos (by linarith)
  obtain ⟨s₀, c_min, c_card, children, hs₀_top, hc_min_pos, hc_card_pos, hch_all⟩ :=
    exists_child_disks_of_logarithmicTract hA hC hG_an hG_disj hG_low hG_deriv hG_ray
  have hs₀_gt : 4 * a + 2 < s₀ := (le_max_left _ _).trans_lt hs₀_top
  let c_lo : ℝ := (4 / 27 : ℝ) * c_min
  let c_hi : ℝ := 96 * (Real.pi + 1)
  have hc_lo_pos : 0 < c_lo := by dsimp [c_lo]; positivity
  have hc_hi_pos : 0 < c_hi := by dsimp [c_hi]; positivity
  let K_sib : ℝ := c_hi / c_lo
  let p_cap : ℝ := (c_card * c_lo ^ t)⁻¹ ^ ((2 - t)⁻¹)
  have hp_cap_pos : 0 < p_cap := Real.rpow_pos_of_pos (inv_pos.mpr
    (mul_pos hc_card_pos (Real.rpow_pos_of_pos hc_lo_pos t))) _
  let s_init : ℝ := max (s₀ + 1) (max (4 * c_hi * (1 + K_sib) + 1) (p_cap + 1))
  have hs₀_le : s₀ ≤ s_init := by have : s₀ + 1 ≤ s_init := le_max_left _ _; linarith
  have hinit_pos : 0 < s_init := by linarith [hs₀_gt, hs₀_le]
  have hs_init_chi : 4 * c_hi * (1 + K_sib) < s_init := by
    have : 4 * c_hi * (1 + K_sib) + 1 ≤ s_init := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hs_init_cap : p_cap ≤ s_init := by
    have : p_cap + 1 ≤ s_init := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hcap : 1 ≤ c_card * c_lo ^ t * s_init ^ (2 - t) := by
    have hpow : p_cap ^ (2 - t) ≤ s_init ^ (2 - t) :=
      Real.rpow_le_rpow hp_cap_pos.le hs_init_cap (sub_pos.mpr ht_lt).le
    have hpeq : p_cap ^ (2 - t) = (c_card * c_lo ^ t)⁻¹ := by
      dsimp [p_cap]
      rw [← Real.rpow_mul (inv_pos.mpr (mul_pos hc_card_pos (Real.rpow_pos_of_pos hc_lo_pos t))).le,
        inv_mul_cancel₀ (sub_ne_zero.mpr ht_lt.ne'), Real.rpow_one]
    rw [hpeq] at hpow
    have hcc : 0 < c_card * c_lo ^ t := mul_pos hc_card_pos (Real.rpow_pos_of_pos hc_lo_pos t)
    rwa [inv_le_iff_one_le_mul₀' hcc] at hpow
  have hch_ne : ∀ s : ℝ, s₀ ≤ s → (children s).Nonempty := fun s hs ↦ (hch_all s hs).1
  have hch_card : ∀ s : ℝ, s₀ ≤ s → c_card * s ^ 2 ≤ ((children s).card : ℝ) :=
    fun s hs ↦ (hch_all s hs).2.1
  have hch_step : ∀ s : ℝ, s₀ ≤ s → ∀ p ∈ children s,
      2 * s ≤ p.1 ∧ s₀ ≤ p.1 ∧
        c_min ≤ p.1 * ‖deriv G (p.1 : ℂ)‖ ∧
        p.1 * ‖deriv G (p.1 : ℂ)‖ ≤ 8 * (Real.pi + 1) ∧
        MapsTo (branchMap G p) (Metric.ball (p.1 : ℂ) (p.1 / 2))
          (Metric.ball (s : ℂ) (s / 8)) :=
    fun s hs p hp ↦ (hch_all s hs).2.2.1 p hp
  have hch_maps : ∀ s : ℝ, s₀ ≤ s → ∀ p ∈ children s,
      2 * s ≤ p.1 ∧ s₀ ≤ p.1 ∧
        MapsTo (branchMap G p) (Metric.ball (p.1 : ℂ) (p.1 / 2))
          (Metric.ball (s : ℂ) (s / 8)) :=
    fun s hs p hp ↦ ⟨(hch_step s hs p hp).1, (hch_step s hs p hp).2.1,
      (hch_step s hs p hp).2.2.2.2⟩
  have hch_pair : ∀ s : ℝ, s₀ ≤ s → ∀ p ∈ children s, 2 * s ≤ p.1 ∧ s₀ ≤ p.1 :=
    fun s hs p hp ↦ ⟨(hch_maps s hs p hp).1, (hch_maps s hs p hp).2.1⟩
  have hch_disj : ∀ s : ℝ, s₀ ≤ s → (children s : Set (ℝ × ℤ)).PairwiseDisjoint
      fun p ↦ branchMap G p '' Metric.ball (p.1 : ℂ) (p.1 / 2) :=
    fun s hs ↦ (hch_all s hs).2.2.2
  have hcontr_step : ∀ {n : ℕ} {u : Fin n → ℝ × ℤ} (hu : u ∈ validWords children s_init n)
      {p : ℝ × ℤ} (hp : p ∈ children (wordScale s_init u)),
      scaleRadius G s_init (Fin.snoc u p) ≤ (1 / 4 : ℝ) * scaleRadius G s_init u := by
    intro n u hu p hp
    have hup := (scaleRadius_step_bounds hs₀_gt ha_pos hs₀_le hinit_pos hc_min_pos
      hG_an hG_inj hch_step hu hp).2
    have hsu_ge := (wordScale_ge_of_mem hs₀_le hinit_pos hch_pair hu).2.2
    have hdiv_le : c_hi / wordScale s_init u ≤ 1 / 4 := by
      rw [div_le_iff₀ (lt_of_lt_of_le hinit_pos hsu_ge)]
      have hK_nn : 0 ≤ K_sib := div_pos hc_hi_pos hc_lo_pos |>.le
      nlinarith
    rw [scaleRadius_def] at hup ⊢
    exact hup.trans (mul_le_mul_of_nonneg_right hdiv_le
      (mul_nonneg (norm_nonneg _) (hinit_pos.le.trans hsu_ge)))
  have hscale_pow : ∀ {n : ℕ} {u : Fin n → ℝ × ℤ}, u ∈ validWords children s_init n →
      scaleRadius G s_init u ≤ (1 / 4 : ℝ) ^ n * s_init := by
    intro n
    induction n with
    | zero => intro u _; simp [scaleRadius_zero]
    | succ n ih =>
      intro u hu
      obtain ⟨hinit, hlast⟩ := mem_validWords_succ.mp hu
      have h1 := hcontr_step hinit hlast
      rw [Fin.snoc_init_self u] at h1
      have h2 := ih hinit
      rw [pow_succ']
      linarith
  let CardN : ℕ → ℕ := fun n ↦ (validWords children s_init n).card
  let e : ∀ n : ℕ, Fin (CardN n) ≃ ↥(validWords children s_init n) :=
    fun n ↦ (validWords children s_init n).equivFin.symm
  let FullSeq : Type := ∀ n : ℕ, Fin (CardN n)
  let wordOf : ∀ {n : ℕ}, Fin (CardN n) → (Fin n → ℝ × ℤ) := fun {n} j ↦ (e n j).val
  let PathSpace : Set FullSeq :=
    {σ : FullSeq | ∀ n : ℕ, truncWord (Nat.le_succ n) (wordOf (σ (n + 1))) = wordOf (σ n)}
  have hPath_eq : PathSpace = ⋂ n : ℕ,
      {σ : FullSeq | truncWord (Nat.le_succ n) (wordOf (σ (n + 1))) = wordOf (σ n)} := by
    ext σ; simp [PathSpace]
  have hPath_closed : IsClosed PathSpace := by
    rw [hPath_eq]
    exact isClosed_iInter fun n ↦ isClosed_eq
      ((continuous_of_discreteTopology
        (f := fun j : Fin (CardN (n + 1)) ↦ truncWord (Nat.le_succ n) (wordOf j))).comp
        (continuous_apply (n + 1)))
      ((continuous_of_discreteTopology (f := wordOf (n := n))).comp (continuous_apply n))
  let Sym : Type := ↥PathSpace
  have _ : CompactSpace Sym := isCompact_iff_compactSpace.mp hPath_closed.isCompact
  let firstChild : ℝ → ℝ × ℤ := fun s ↦
    if h : s₀ ≤ s then Classical.choose (hch_ne s h) else (0, 0)
  have hfc : ∀ {s : ℝ}, s₀ ≤ s → firstChild s ∈ children s := fun {s} hs ↦ by
    dsimp [firstChild]; simp only [hs, ↓reduceDIte]
    exact Classical.choose_spec (hch_ne s hs)
  let extSym : ∀ {N : ℕ} (v : Fin N → ℝ × ℤ), v ∈ validWords children s_init N → Sym :=
    fun {N} v hv ↦
      ⟨fun n ↦ (e n).symm ⟨extWordSeq firstChild s_init v n,
        extWordSeq_mem_validWords hs₀_le hinit_pos hch_pair hfc hv n⟩,
       fun n ↦ by
         have h1 : wordOf ((e (n + 1)).symm ⟨extWordSeq firstChild s_init v (n + 1),
             extWordSeq_mem_validWords hs₀_le hinit_pos hch_pair hfc hv (n + 1)⟩) =
             extWordSeq firstChild s_init v (n + 1) := by
           dsimp [wordOf]; rw [Equiv.apply_symm_apply]
         have h2 : wordOf ((e n).symm ⟨extWordSeq firstChild s_init v n,
             extWordSeq_mem_validWords hs₀_le hinit_pos hch_pair hfc hv n⟩) =
             extWordSeq firstChild s_init v n := by
           dsimp [wordOf]; rw [Equiv.apply_symm_apply]
         rw [h1, h2]
         exact extWordSeq_coh firstChild s_init v n⟩
  let cyl : ∀ {n : ℕ}, (Fin n → ℝ × ℤ) → Set Sym :=
    fun {n} u ↦ {σ : Sym | wordOf (σ.val n) = u}
  have hcyl_clopen : ∀ {n : ℕ} {u : Fin n → ℝ × ℤ},
      u ∈ validWords children s_init n → IsClopen (cyl u) := fun {n} {u} hu ↦ by
    have heq : cyl u = (fun σ : Sym ↦ σ.val n) ⁻¹' {(e n).symm ⟨u, hu⟩} := by
      ext σ
      simp only [cyl, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        apply (e n).injective
        apply Subtype.ext
        simpa [wordOf] using h
      · intro h
        dsimp [wordOf]
        rw [h, Equiv.apply_symm_apply]
    rw [heq]
    exact (isClopen_discrete _).preimage ((continuous_apply n).comp continuous_subtypeVal)
  have hextSym_mem_cyl : ∀ {n N : ℕ} (hnN : n ≤ N) {u : Fin n → ℝ × ℤ} {v : Fin N → ℝ × ℤ}
      (hv : v ∈ validWords children s_init N),
      extSym v hv ∈ cyl u ↔ truncWord hnN v = u := fun {n} {N} hnN {u} {v} hv ↦ by
    simp only [cyl, Set.mem_ofPred_eq, extSym, wordOf, Equiv.apply_symm_apply]
    rw [extWordSeq_eq_trunc firstChild s_init v hnN]
  let μN : ℕ → Measure Sym := fun N ↦
    ∑ v ∈ (validWords children s_init N).attach,
      ENNReal.ofReal (wordWeight children s_init v.val) • Measure.dirac (extSym v.val v.property)
  have hprob_μN : ∀ N : ℕ, IsProbabilityMeasure (μN N) := fun N ↦ by
    constructor
    dsimp only [μN]
    rw [measure_finset_sum_apply]
    simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ wordWeight_nonneg v.val),
      Finset.sum_attach (validWords children s_init N) (wordWeight children s_init),
      sum_validWords_wordWeight_eq_one hs₀_le hinit_pos hch_ne hch_pair N, ENNReal.ofReal_one]
  let PN : ℕ → ProbabilityMeasure Sym := fun N ↦ ⟨μN N, hprob_μN N⟩
  have hμN_cyl_eq : ∀ {n N : ℕ} (hnN : n ≤ N) {u : Fin n → ℝ × ℤ}
      (hu : u ∈ validWords children s_init n),
      μN N (cyl u) = ENNReal.ofReal (wordWeight children s_init u) := by
    intro n N hnN u hu
    dsimp only [μN]
    rw [measure_finset_sum_apply]
    have hterm : ∀ v ∈ (validWords children s_init N).attach,
        (ENNReal.ofReal (wordWeight children s_init v.val) • Measure.dirac
            (extSym v.val v.property))
          (cyl u) =
        ENNReal.ofReal (if truncWord hnN v.val = u then wordWeight children s_init v.val else 0) :=
      fun v _ ↦ by
      rw [smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (hcyl_clopen hu).isOpen.measurableSet, Set.indicator_apply]
      by_cases hmem : extSym v.val v.property ∈ cyl u
      · have htr := (hextSym_mem_cyl hnN v.property).mp hmem
        simp [hmem, htr]
      · have htr : truncWord hnN v.val ≠ u := fun h ↦ hmem ((hextSym_mem_cyl hnN v.property).mpr h)
        simp [hmem, htr]
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ by
      split_ifs
      · exact wordWeight_nonneg _
      · exact le_rfl),
      Finset.sum_attach (validWords children s_init N)
        (fun v ↦ if truncWord hnN v = u then wordWeight children s_init v else 0),
      ← Finset.sum_filter]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnN
    congr 1
    exact subtree_sum_wordWeight hs₀_le hinit_pos hch_ne hch_pair u hu k
  obtain ⟨P, -, hP_cl⟩ := isCompact_univ.exists_clusterPt
    (f := Filter.map PN Filter.atTop) (Filter.le_principal_iff.mpr Filter.univ_mem)
  let μ : Measure Sym := (P : Measure Sym)
  have hμ_cyl_le : ∀ {n : ℕ} {u : Fin n → ℝ × ℤ}, u ∈ validWords children s_init n →
      μ (cyl u) ≤ ENNReal.ofReal (wordWeight children s_init u) := fun {n} {u} hu ↦
    measure_clopen_le_of_clusterPt hP_cl (hcyl_clopen hu) (wordWeight_nonneg u) (N₁ := n)
      fun N hN ↦ (hμN_cyl_eq hN hu).le
  let approxPt : ℕ → Sym → ℂ := fun n σ ↦
    compMap G (wordOf (σ.val n)) (wordScale s_init (wordOf (σ.val n)) : ℂ)
  have happrox_step : ∀ n : ℕ, ∀ σ : Sym,
      ‖approxPt (n + 1) σ - approxPt n σ‖ ≤ (3 / 2 : ℝ) * ((1 / 4 : ℝ) ^ n * s_init) := by
    intro n σ
    let u := wordOf (σ.val n)
    let v := wordOf (σ.val (n + 1))
    have hu_mem : u ∈ validWords children s_init n := (e n (σ.val n)).property
    have hv_mem : v ∈ validWords children s_init (n + 1) := (e (n + 1) (σ.val (n + 1))).property
    have hinit_eq : Fin.init v = u := by rw [← truncWord_succ_eq_init]; exact σ.property n
    let p := v (Fin.last n)
    have hp_mem : p ∈ children (wordScale s_init u) := by
      have h := (mem_validWords_succ.mp hv_mem).2; rwa [hinit_eq] at h
    have hv_eq : v = Fin.snoc u p := by
      rw [← hinit_eq]; exact (Fin.snoc_init_self v).symm
    have hsu_ge := wordScale_ge_of_mem hs₀_le hinit_pos hch_pair hu_mem
    have hsu_pos : 0 < wordScale s_init u := lt_of_lt_of_le hinit_pos hsu_ge.2.2
    have hp_pos : 0 < p.1 := by linarith [(hch_pair _ hsu_ge.2.1 _ hp_mem).1]
    have hcomp_props := compMap_props hs₀_gt ha_pos hs₀_le hinit_pos hG_an hG_inj hch_maps hu_mem
    have hkoebe := koebe_quarter_concentric_bounds hsu_pos hcomp_props.1 hcomp_props.2.1
    have hbp_mem : branchMap G p (p.1 : ℂ) ∈
        Metric.closedBall (wordScale s_init u : ℂ) (wordScale s_init u / 8) :=
      Metric.ball_subset_closedBall ((hch_maps _ hsu_ge.2.1 _ hp_mem).2.2
        (Metric.mem_ball_self (by positivity)))
    have hstep_eq : approxPt (n + 1) σ = compMap G u (branchMap G p (p.1 : ℂ)) := by
      change compMap G v (wordScale s_init v : ℂ) = _
      rw [hv_eq, wordScale_snoc, compMap_snoc]
      rfl
    rw [hstep_eq]
    have hbound := hkoebe.2.2.1 _ hbp_mem
    have hsr := hscale_pow hu_mem
    rw [scaleRadius_def] at hsr
    calc ‖compMap G u (branchMap G p (p.1 : ℂ)) - approxPt n σ‖
        ≤ (3 / 2 : ℝ) * ‖deriv (compMap G u) (wordScale s_init u : ℂ)‖ *
            wordScale s_init u := hbound
      _ = (3 / 2 : ℝ) * (‖deriv (compMap G u) (wordScale s_init u : ℂ)‖ *
            wordScale s_init u) := mul_assoc _ _ _
      _ ≤ (3 / 2 : ℝ) * ((1 / 4 : ℝ) ^ n * s_init) :=
          mul_le_mul_of_nonneg_left hsr (by norm_num)
  let π' : Sym → ℂ := fun σ ↦ limUnder atTop (fun n ↦ approxPt n σ)
  have hπ'_tendsto : ∀ σ : Sym, Tendsto (fun n ↦ approxPt n σ) atTop (𝓝 (π' σ)) := fun σ ↦
    (geometric_limit_estimate hinit_pos.le happrox_step σ).1.tendsto_limUnder
  have hπ'_err : ∀ (n : ℕ) (σ : Sym), ‖π' σ - approxPt n σ‖ ≤ 2 * s_init * (1 / 4 : ℝ) ^ n :=
    fun n σ ↦ by
    have hev : ∀ᶠ m in atTop, ‖approxPt m σ - approxPt n σ‖ ≤ 2 * s_init * (1 / 4 : ℝ) ^ n :=
      (Filter.eventually_ge_atTop n).mono fun m hm ↦
        (geometric_limit_estimate hinit_pos.le happrox_step σ).2 n m hm
    exact le_of_tendsto ((hπ'_tendsto σ).sub tendsto_const_nhds).norm hev
  have hπ'_cont : Continuous π' := by
    rw [continuous_iff_continuousAt]
    intro σ
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have htend0 : Tendsto (fun n : ℕ ↦ 4 * s_init * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (4 * s_init)
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp htend0 ε hε
    have hn_lt : 4 * s_init * (1 / 4 : ℝ) ^ n < ε := by
      have h := hn n le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have hcyl_nhds : cyl (wordOf (σ.val n)) ∈ 𝓝 σ :=
      (hcyl_clopen (e n (σ.val n)).property).isOpen.mem_nhds rfl
    refine Filter.mem_of_superset hcyl_nhds fun τ hτ ↦ ?_
    have heq_app : approxPt n τ = approxPt n σ := by
      have h1 : wordOf (τ.val n) = wordOf (σ.val n) := hτ
      dsimp [approxPt]
      rw [h1]
    have htri : ‖π' τ - π' σ‖ ≤ ‖π' τ - approxPt n τ‖ + ‖approxPt n σ - π' σ‖ := by
      rw [← heq_app]
      have h := norm_add_le (π' τ - approxPt n τ) (approxPt n τ - π' σ)
      rw [sub_add_sub_cancel] at h
      exact h
    have he1 := hπ'_err n τ
    have he2 := hπ'_err n σ
    rw [norm_sub_rev] at he2
    change dist (π' τ) (π' σ) < ε
    rw [dist_eq_norm]
    linarith
  have hπ'_mem_closedBall : ∀ (n : ℕ) (σ : Sym),
      π' σ ∈ compMap G (wordOf (σ.val n)) ''
        Metric.closedBall (wordScale s_init (wordOf (σ.val n)) : ℂ)
          (wordScale s_init (wordOf (σ.val n)) / 8) := by
    intro n σ
    have happrox_mem : ∀ d : ℕ, approxPt (n + d) σ ∈ compMap G (wordOf (σ.val n)) ''
        Metric.closedBall (wordScale s_init (wordOf (σ.val n)) : ℂ)
          (wordScale s_init (wordOf (σ.val n)) / 8) := by
      intro d
      induction d generalizing n with
      | zero =>
        have hpos_sc : 0 ≤ wordScale s_init (wordOf (σ.val n)) / 8 := by
          have := (wordScale_ge_of_mem hs₀_le hinit_pos hch_pair (e n (σ.val n)).property).2.2
          linarith [hinit_pos]
        exact ⟨wordScale s_init (wordOf (σ.val n)), Metric.mem_closedBall_self hpos_sc, rfl⟩
      | succ d ih =>
        obtain ⟨ζ, hζ, hζ_eq⟩ := ih (n + 1)
        let u := wordOf (σ.val n)
        let v := wordOf (σ.val (n + 1))
        have hu_mem : u ∈ validWords children s_init n := (e n (σ.val n)).property
        have hv_mem : v ∈ validWords children s_init (n + 1) := (e (n + 1) (σ.val (n + 1))).property
        have hinit_eq : Fin.init v = u := by rw [← truncWord_succ_eq_init]; exact σ.property n
        let p := v (Fin.last n)
        have hp_mem : p ∈ children (wordScale s_init u) := by
          have h := (mem_validWords_succ.mp hv_mem).2; rwa [hinit_eq] at h
        have hv_eq : v = Fin.snoc u p := by
          rw [← hinit_eq]; exact (Fin.snoc_init_self v).symm
        have hsu_ge := wordScale_ge_of_mem hs₀_le hinit_pos hch_pair hu_mem
        have hζ_ball : ζ ∈ Metric.ball (p.1 : ℂ) (p.1 / 2) := by
          have hv1 : wordScale s_init v = p.1 := by rw [hv_eq, wordScale_snoc]
          rw [hv1] at hζ
          exact Metric.closedBall_subset_ball (by
            have hpp : 0 < p.1 := by linarith [(hch_pair _ hsu_ge.2.1 _ hp_mem).1]
            linarith) hζ
        have hbp_in : branchMap G p ζ ∈
            Metric.closedBall (wordScale s_init u : ℂ) (wordScale s_init u / 8) :=
          Metric.ball_subset_closedBall ((hch_maps _ hsu_ge.2.1 _ hp_mem).2.2 hζ_ball)
        refine ⟨branchMap G p ζ, hbp_in, ?_⟩
        rw [show n + (d + 1) = (n + 1) + d by omega, ← hζ_eq]
        change compMap G u (branchMap G p ζ) = compMap G v ζ
        rw [hv_eq, compMap_snoc]
        rfl
    have hu_mem : wordOf (σ.val n) ∈ validWords children s_init n := (e n (σ.val n)).property
    have hsu_pos : 0 < wordScale s_init (wordOf (σ.val n)) :=
      lt_of_lt_of_le hinit_pos (wordScale_ge_of_mem hs₀_le hinit_pos hch_pair hu_mem).2.2
    have hcomp_props := compMap_props hs₀_gt ha_pos hs₀_le hinit_pos hG_an hG_inj hch_maps hu_mem
    have hcont_on : ContinuousOn (compMap G (wordOf (σ.val n)))
        (Metric.closedBall (wordScale s_init (wordOf (σ.val n)) : ℂ)
          (wordScale s_init (wordOf (σ.val n)) / 8)) :=
      (hcomp_props.1.continuousOn).mono (Metric.closedBall_subset_ball (by linarith))
    have hclosed_im : IsClosed (compMap G (wordOf (σ.val n)) ''
        Metric.closedBall (wordScale s_init (wordOf (σ.val n)) : ℂ)
          (wordScale s_init (wordOf (σ.val n)) / 8)) :=
      ((isCompact_closedBall _ _).image_of_continuousOn hcont_on).isClosed
    exact hclosed_im.mem_of_tendsto ((hπ'_tendsto σ).comp (tendsto_add_atTop_nat n))
      (Filter.Eventually.of_forall fun d ↦ by simpa [Nat.add_comm] using happrox_mem d)
  let E : Set ℂ := π' '' Set.univ
  let ν : Measure ℂ := μ.map π'
  have hE_closed : IsClosed E := (isCompact_univ.image hπ'_cont).isClosed
  have hνE_ne : ν E ≠ 0 := by
    rw [Measure.map_apply hπ'_cont.measurable hE_closed.measurableSet]
    have hpre : π' ⁻¹' E = Set.univ := Set.eq_univ_iff_forall.mpr fun σ ↦ ⟨σ, trivial, rfl⟩
    rw [hpre, measure_univ]
    exact one_ne_zero
  have hE_esc : (fun ζ : ℂ ↦ z_ref + Complex.exp ζ) '' E ⊆ meromorphicEscapingSet f := by
    rintro _ ⟨_, ⟨σ, _, rfl⟩, rfl⟩
    have hex_y : ∀ n : ℕ, ∃ y : ℂ,
        y ∈ Metric.closedBall (wordScale s_init (wordOf (σ.val n)) : ℂ)
          (wordScale s_init (wordOf (σ.val n)) / 8) ∧
        compMap G (wordOf (σ.val n)) y = π' σ := fun n ↦ hπ'_mem_closedBall n σ
    choose y hy_mem hy_eq using hex_y
    have hy0 : y 0 = π' σ := by simpa [compMap_zero] using hy_eq 0
    have hy_step : ∀ n : ℕ,
        y n = G (y (n + 1)) +
          ((wordOf (σ.val (n + 1)) (Fin.last n)).2 : ℂ) * (2 * Real.pi * Complex.I) := by
      intro n
      let u := wordOf (σ.val n)
      let v := wordOf (σ.val (n + 1))
      have hu_mem : u ∈ validWords children s_init n := (e n (σ.val n)).property
      have hv_mem : v ∈ validWords children s_init (n + 1) := (e (n + 1) (σ.val (n + 1))).property
      have hinit_eq : Fin.init v = u := by rw [← truncWord_succ_eq_init]; exact σ.property n
      let p := v (Fin.last n)
      have hp_mem : p ∈ children (wordScale s_init u) := by
        have h := (mem_validWords_succ.mp hv_mem).2; rwa [hinit_eq] at h
      have hv_eq : v = Fin.snoc u p := by
        rw [← hinit_eq]; exact (Fin.snoc_init_self v).symm
      have hsu_ge := wordScale_ge_of_mem hs₀_le hinit_pos hch_pair hu_mem
      have hsu_pos : 0 < wordScale s_init u := lt_of_lt_of_le hinit_pos hsu_ge.2.2
      have hy_ball : y (n + 1) ∈ Metric.ball (p.1 : ℂ) (p.1 / 2) := by
        have h := hy_mem (n + 1)
        have hv1 : wordScale s_init v = p.1 := by rw [hv_eq, wordScale_snoc]
        rw [hv1] at h
        exact Metric.closedBall_subset_ball (by
          have hpp : 0 < p.1 := by linarith [(hch_pair _ hsu_ge.2.1 _ hp_mem).1]
          linarith) h
      have hbp_mem : branchMap G p (y (n + 1)) ∈
          Metric.ball (wordScale s_init u : ℂ) (wordScale s_init u / 2) :=
        (hch_maps _ hsu_ge.2.1 _ hp_mem).2.2.mono_right
          (Metric.ball_subset_ball (by linarith)) hy_ball
      have hyn_mem : y n ∈ Metric.ball (wordScale s_init u : ℂ) (wordScale s_init u / 2) :=
        Metric.closedBall_subset_ball (by linarith) (hy_mem n)
      have hcomp_eq : compMap G u (y n) = compMap G u (branchMap G p (y (n + 1))) := by
        have h1 : compMap G v (y (n + 1)) = compMap G u (branchMap G p (y (n + 1))) := by
          rw [hv_eq, compMap_snoc]; rfl
        rw [← h1, hy_eq n, hy_eq (n + 1)]
      have hcomp_props := compMap_props hs₀_gt ha_pos hs₀_le hinit_pos hG_an hG_inj hch_maps hu_mem
      exact hcomp_props.2.1 hyn_mem hbp_mem hcomp_eq
    have hy_re_ge : ∀ n : ℕ, (7 / 8 : ℝ) * ((2 : ℝ) ^ n * s_init) ≤ (y n).re := fun n ↦ by
      have hu_mem := (e n (σ.val n)).property
      have hsu_ge := wordScale_ge_of_mem hs₀_le hinit_pos hch_pair hu_mem
      have hnorm : ‖y n - (wordScale s_init (wordOf (σ.val n)) : ℂ)‖ ≤
          wordScale s_init (wordOf (σ.val n)) / 8 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hy_mem n
      have hre := (Complex.abs_re_le_norm (y n - (wordScale s_init (wordOf (σ.val n)) : ℂ))).trans
        hnorm
      simp only [Complex.sub_re, Complex.ofReal_re] at hre
      have h1 : (7 / 8 : ℝ) * wordScale s_init (wordOf (σ.val n)) ≤ (y n).re := by
        linarith [(abs_le.mp hre).1]
      linarith [hsu_ge.1]
    have hy_re_a : ∀ n : ℕ, a < (y n).re := fun n ↦ by
      have h1 := hy_re_ge n
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hsi : s_init ≤ (2 : ℝ) ^ n * s_init := le_mul_of_one_le_left hinit_pos.le hpow
      linarith [hs₀_gt.trans_le hs₀_le]
    have hy_tend : Tendsto (fun n : ℕ ↦ (y n).re) atTop atTop := by
      refine tendsto_atTop_mono hy_re_ge ?_
      exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hinit_pos
        |>.const_mul_atTop (by norm_num : (0 : ℝ) < 7 / 8)
    rw [← hy0]
    exact mem_meromorphicEscapingSet_of_orbit_exp hG_f hy_re_a hy_step hy_tend
  let ρ_child : ℝ := c_min / 216
  let K_ball : ℝ := 2 * (75 / 2 : ℝ) ^ 2 / ρ_child ^ 2 + 2
  let C_par : ℝ := K_ball * s_init ^ (-t) / c_card * (1 + c_lo ^ (-t))
  let C_fr : ℝ := max 1 (2 * (432 : ℝ) ^ 2 * C_par)
  have hC_fr_pos : 0 < C_fr := zero_lt_one.trans_le (le_max_left _ _)
  have hC_par_nn : 0 ≤ C_par := by dsimp [C_par, K_ball, ρ_child]; positivity
  refine ⟨E, ν, C_fr, hνE_ne, hC_fr_pos, hE_esc, fun x ↦ ?_⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hinit_pos)] with r hr_ball hr_pos
  have hr_pos' : 0 < r := hr_pos
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos'] at hr_ball
  have hr_lt_init : r < s_init := hr_ball.trans (by linarith)
  have hex_Nmax : ∃ N : ℕ, (1 / 4 : ℝ) ^ N * s_init < r := by
    have htend : Tendsto (fun N : ℕ ↦ (1 / 4 : ℝ) ^ N * s_init) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 4 : ℝ) < 1)).mul_const s_init
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend r hr_pos'
    have hN0 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN0
    exact ⟨N, hN0⟩
  let N_max : ℕ := Classical.choose hex_Nmax
  have hN_max_spec : (1 / 4 : ℝ) ^ N_max * s_init < r := Classical.choose_spec hex_Nmax
  let candNodes : Finset (TreeIdx children s_init) :=
    (Finset.Icc 1 N_max).sigma fun n ↦ (validWords children s_init n).attach
  let cutNodes : Finset (TreeIdx children s_init) := candNodes.filter fun w ↦
    scaleRadius G s_init w.2.val < r ∧
    r ≤ scaleRadius G s_init (parentOf w).2.val ∧
    (compMap G w.2.val ''
      Metric.closedBall (wordScale s_init w.2.val : ℂ) (wordScale s_init w.2.val / 8) ∩
      Metric.ball x r).Nonempty
  have hpre_sub : π' ⁻¹' Metric.ball x r ⊆ ⋃ w ∈ cutNodes, cyl w.2.val := by
    intro σ hσ_ball
    have hex_stop : ∃ n : ℕ, scaleRadius G s_init (wordOf (σ.val n)) < r :=
      ⟨N_max, (hscale_pow (e N_max (σ.val N_max)).property).trans_lt hN_max_spec⟩
    obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, Nat.find hex_stop = m := ⟨_, rfl⟩
    have hm_spec : scaleRadius G s_init (wordOf (σ.val m)) < r := hm_eq ▸ Nat.find_spec hex_stop
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, scaleRadius_zero] at hm_spec
      linarith
    have hm_le : m ≤ N_max :=
      hm_eq ▸ Nat.find_min' hex_stop ((hscale_pow (e N_max
          (σ.val N_max)).property).trans_lt hN_max_spec)
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
    let w : TreeIdx children s_init :=
      ⟨n + 1, ⟨wordOf (σ.val (n + 1)), (e (n + 1) (σ.val (n + 1))).property⟩⟩
    have hw_par : (parentOf w).2.val = wordOf (σ.val n) := by
      dsimp [w]
      rw [← truncWord_succ_eq_init]
      exact σ.property n
    have hpar_ge : r ≤ scaleRadius G s_init (parentOf w).2.val := by
      rw [hw_par]
      by_contra hlt; push Not at hlt
      exact Nat.find_min hex_stop (hm_eq ▸ Nat.lt_succ_self n) hlt
    have hw_mem_cut : w ∈ cutNodes :=
      Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
        ⟨Finset.mem_Icc.mpr ⟨by dsimp [w]; omega, by dsimp [w]; omega⟩,
          Finset.mem_attach _ _⟩,
        hm_spec, hpar_ge, ⟨π' σ, hπ'_mem_closedBall (n + 1) σ, hσ_ball⟩⟩
    exact Set.mem_iUnion₂.mpr ⟨w, hw_mem_cut, rfl⟩
  have hμ_ball_le : μ (π' ⁻¹' Metric.ball x r) ≤
      ∑ w ∈ cutNodes, ENNReal.ofReal (wordWeight children s_init w.2.val) :=
    (measure_mono hpre_sub).trans <| (measure_biUnion_finset_le _ _).trans <|
      Finset.sum_le_sum fun w _ ↦ hμ_cyl_le w.2.property
  let parents : Finset (TreeIdx children s_init) := cutNodes.image parentOf
  have hfib_spec : ∀ u ∈ parents, ∀ w ∈ cutNodes.filter (fun w ↦ parentOf w = u),
      1 ≤ w.1 ∧ parentOf w = u ∧ scaleRadius G s_init w.2.val < r ∧
      (compMap G w.2.val ''
        Metric.closedBall (wordScale s_init w.2.val : ℂ) (wordScale s_init w.2.val / 8) ∩
        Metric.ball x r).Nonempty := fun u _ w hw ↦ by
    have hwf := Finset.mem_filter.mp hw
    have hwc := Finset.mem_filter.mp hwf.1
    have hws := Finset.mem_sigma.mp hwc.1
    exact ⟨(Finset.mem_Icc.mp hws.1).1, hwf.2, hwc.2.1, hwc.2.2.2⟩
  have hparents_spec : ∀ u ∈ parents, r ≤ scaleRadius G s_init u.2.val ∧
      (compMap G u.2.val ''
        Metric.closedBall (wordScale s_init u.2.val : ℂ) (wordScale s_init u.2.val / 8) ∩
        Metric.ball x r).Nonempty ∧
      ∃ p ∈ children (wordScale s_init u.2.val),
        scaleRadius G s_init (Fin.snoc u.2.val p) < r := fun u hu ↦ by
    obtain ⟨w₀, hw₀, hpar₀⟩ := Finset.mem_image.mp hu
    have hwf := Finset.mem_filter.mp hw₀
    have hws := Finset.mem_sigma.mp hwf.1
    have hw_1 : 1 ≤ w₀.1 := (Finset.mem_Icc.mp hws.1).1
    have hw_par_r : r ≤ scaleRadius G s_init u.2.val := hpar₀ ▸ hwf.2.2.1
    rcases w₀ with ⟨m, ⟨w_fn, hw_valid⟩⟩
    dsimp at hw_1
    obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
    subst hn_eq
    rw [parentOf_succ] at hpar₀
    have hn_u : n = u.1 := congrArg Sigma.fst hpar₀
    subst hn_u
    have hinit_eq : Fin.init w_fn = u.2.val :=
      congrArg Subtype.val (eq_of_heq (Sigma.ext_iff.mp hpar₀).2)
    obtain ⟨hinit, hlast⟩ := mem_validWords_succ.mp hw_valid
    have hs_u_ge := wordScale_ge_of_mem hs₀_le hinit_pos hch_pair hinit
    have hlast_u : w_fn (Fin.last u.1) ∈ children (wordScale s_init u.2.val) := by
      rwa [hinit_eq] at hlast
    obtain ⟨y, ⟨ζ, hζ_ball, rfl⟩, hy_ball⟩ := hwf.2.2.2
    have hws_eq : wordScale s_init w_fn = (w_fn (Fin.last u.1)).1 := wordScale_succ s_init w_fn
    rw [hws_eq] at hζ_ball
    have hζ_open : ζ ∈ Metric.ball ((w_fn (Fin.last u.1)).1 : ℂ) ((w_fn (Fin.last u.1)).1 / 2) :=
      Metric.closedBall_subset_ball (by
        have h := (hch_pair _ hs_u_ge.2.1 _ hlast).1; linarith) hζ_ball
    have hbp_in : branchMap G (w_fn (Fin.last u.1)) ζ ∈
        Metric.closedBall (wordScale s_init u.2.val : ℂ) (wordScale s_init u.2.val / 8) := by
      rw [← hinit_eq]
      exact Metric.ball_subset_closedBall ((hch_maps _ hs_u_ge.2.1 _ hlast).2.2 hζ_open)
    have him_eq : compMap G u.2.val (branchMap G (w_fn (Fin.last u.1)) ζ) = compMap G w_fn ζ := by
      have hw_eq : Fin.snoc u.2.val (w_fn (Fin.last u.1)) = w_fn := by
        rw [← hinit_eq, Fin.snoc_init_self]
      have h1 := congrFun (compMap_snoc G u.2.val (w_fn (Fin.last u.1))) ζ
      rw [hw_eq] at h1
      exact h1.symm
    refine ⟨hw_par_r, ⟨compMap G w_fn ζ, ⟨_, hbp_in, him_eq⟩, hy_ball⟩,
      w_fn (Fin.last u.1), hlast_u, ?_⟩
    rw [← hinit_eq, Fin.snoc_init_self w_fn]
    exact hwf.2.1
  have hparents_card := two_antichain_parents_card_le hs₀_gt ha_pos hs₀_le hinit_pos hc_min_pos
    hs_init_chi hG_an hG_inj hch_step hch_disj hr_pos' parents hparents_spec
  have hgroup : ∑ w ∈ cutNodes, ENNReal.ofReal (wordWeight children s_init w.2.val) ≤
      ∑ u ∈ parents, ∑ w ∈ cutNodes.filter (fun w ↦ parentOf w = u),
        ENNReal.ofReal (wordWeight children s_init w.2.val) := by
    have hfib : cutNodes = parents.biUnion fun u ↦ cutNodes.filter (fun w ↦ parentOf w = u) := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, parents]
      exact ⟨fun hw ↦ ⟨parentOf w, ⟨w, hw, rfl⟩, hw, rfl⟩, fun ⟨_, _, hw, _⟩ ↦ hw⟩
    have hdisj_fib : (parents : Set (TreeIdx children s_init)).PairwiseDisjoint
        fun u ↦ cutNodes.filter (fun w ↦ parentOf w = u) := by
      rw [PairwiseDisjoint]
      intro u₁ _ u₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rw [Finset.mem_filter] at hw₁ hw₂
      exact hne (hw₁.2.symm.trans hw₂.2)
    conv_lhs => rw [hfib, Finset.sum_biUnion hdisj_fib]
  have hparent_sum : ∀ u ∈ parents,
      ∑ w ∈ cutNodes.filter (fun w ↦ parentOf w = u),
        ENNReal.ofReal (wordWeight children s_init w.2.val) ≤
      ENNReal.ofReal (C_par * r ^ t) := fun u hu ↦
    parent_fiber_weight_le hs₀_gt ha_pos hs₀_le hinit_pos hc_min_pos hc_card_pos ht_pos ht_lt
      hcap hG_an hG_inj hch_card hch_step hch_disj hr_pos' (hparents_spec u hu).1
      (cutNodes.filter (fun w ↦ parentOf w = u)) (hfib_spec u hu)
  rw [Measure.map_apply hπ'_cont.measurable Metric.isOpen_ball.measurableSet]
  calc μ (π' ⁻¹' Metric.ball x r)
      ≤ ∑ w ∈ cutNodes, ENNReal.ofReal (wordWeight children s_init w.2.val) := hμ_ball_le
    _ ≤ ∑ u ∈ parents, ∑ w ∈ cutNodes.filter (fun w ↦ parentOf w = u),
          ENNReal.ofReal (wordWeight children s_init w.2.val) := hgroup
    _ ≤ ∑ _u ∈ parents, ENNReal.ofReal (C_par * r ^ t) := Finset.sum_le_sum hparent_sum
    _ = ENNReal.ofReal ((parents.card : ℝ) * (C_par * r ^ t)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast parents.card,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (C_fr * r ^ t) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc (parents.card : ℝ) * (C_par * r ^ t)
            ≤ (2 * (432 : ℝ) ^ 2) * (C_par * r ^ t) :=
              mul_le_mul_of_nonneg_right hparents_card
                (mul_nonneg hC_par_nn (Real.rpow_nonneg hr_pos'.le t))
          _ = (2 * (432 : ℝ) ^ 2 * C_par) * r ^ t := by ring
          _ ≤ C_fr * r ^ t :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr_pos'.le t)

/-- **Logarithmic-tract full Hausdorff dimension lower bound (`ENNReal.ofReal t ≤ dimH I(f)`).**
For every transcendental meromorphic function `f ∈ B` of finite Nevanlinna order admitting `∞` as a
meromorphic asymptotic value and every real `t < 2`,
`ENNReal.ofReal t ≤ dimH (meromorphicEscapingSet f)`. -/
theorem ofReal_le_dimH_meromorphicEscapingSet_of_logarithmicTract {f : ℂ → ℂ}
    (hf_tr : ValueDistribution.IsTranscendental f)
    (hf_ord : ValueDistribution.IsFiniteNevanlinnaOrder f)
    (hfB : InClassB f)
    (hav : IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ))
    {t : ℝ} (ht : t < 2) :
    ENNReal.ofReal t ≤ dimH (meromorphicEscapingSet f) := by
  by_cases ht_pos : 0 < t
  · obtain ⟨z_ref, R₁, A, C, W₀, G, hR₁, hA, hC, _, hG_an, hG_inj, hG_f, hG_disj,
        hG_low, hG_deriv, hG_ray⟩ :=
      exists_logarithmicTract_coordinates hf_tr hf_ord hfB hav
    obtain ⟨E, ν, C_fr, hνE, hC_fr, hE_sub, hball⟩ :=
      exists_cantor_frostman_measure hR₁ hA hC hG_an hG_inj hG_f hG_disj hG_low hG_deriv hG_ray
        ht_pos ht
    have hdim_E : ENNReal.ofReal t ≤ dimH E :=
      MeasureTheory.ofReal_le_dimH_of_eventually_measure_ball_le_mul hνE
        fun x _ ↦ ⟨C_fr, hC_fr, hball x⟩
    exact hdim_E.trans ((dimH_le_dimH_image_add_exp z_ref E).trans (dimH_mono hE_sub))
  · push Not at ht_pos
    rw [ENNReal.ofReal_of_nonpos ht_pos]
    exact zero_le

/-- **Barański–Schubert lower bound (`2 ≤ dimH I(f)`).** Every transcendental meromorphic
function `f ∈ B` of finite Nevanlinna order admitting `∞` as a meromorphic asymptotic value
satisfies `2 ≤ dimH (meromorphicEscapingSet f)`. -/
theorem two_le_dimH_meromorphicEscapingSet_of_logarithmicTract {f : ℂ → ℂ}
    (hf_tr : ValueDistribution.IsTranscendental f)
    (hf_ord : ValueDistribution.IsFiniteNevanlinnaOrder f)
    (hfB : InClassB f)
    (hav : IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ)) :
    2 ≤ dimH (meromorphicEscapingSet f) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let t : ℝ := 2 - min (ε : ℝ) 1
  have ht_lt : t < 2 := by
    have hmin : 0 < min (ε : ℝ) 1 := lt_min (NNReal.coe_pos.mpr hε) one_pos
    dsimp [t]; linarith
  have ht_nn : 0 ≤ t := by
    have hmin : min (ε : ℝ) 1 ≤ 1 := min_le_right _ _
    dsimp [t]; linarith
  have hle : (2 : ℝ) ≤ t + (ε : ℝ) := by
    have hmin : min (ε : ℝ) 1 ≤ (ε : ℝ) := min_le_left _ _
    dsimp [t]; linarith
  calc (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    _ ≤ ENNReal.ofReal (t + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal t + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add ht_nn ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    _ ≤ dimH (meromorphicEscapingSet f) + (ε : ℝ≥0∞) :=
        add_le_add_left
          (ofReal_le_dimH_meromorphicEscapingSet_of_logarithmicTract hf_tr hf_ord hfB hav ht_lt)
          _

end MainTheorem

end Dynamics
