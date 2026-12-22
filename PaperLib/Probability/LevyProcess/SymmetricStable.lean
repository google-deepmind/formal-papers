module

public import PaperLib.Probability.LevyProcess.SymmetricDynkin
public import PaperLib.Probability.LevyProcess.LevyKhintchineDecomp

/-!
# Open-Ball Exit Times and Quasi-Left-Continuity for Symmetric Lévy Processes

Develops open-ball exit potential theory for càdlàg Lévy processes on $\mathbb{R}^d$
(`EuclideanSpace ℝ (Fin d)`), building on
`PaperLib.Probability.LevyProcess.SymmetricDynkin` and
`PaperLib.Probability.LevyProcess.LevyKhintchineDecomp`:

1. **Open-ball first exit time** (`ProbabilityTheory.openBallExitTime`): pathwise definition,
   monotonicity in radius, closed-ball sandwich bounds, and spatial and temporal scaling laws.
2. **Blumenthal immediate boundary exit**
   (`ProbabilityTheory.ae_openBallExitTime_eq_zero_of_le_norm`): for a reflection-symmetric
   càdlàg Lévy process starting on or outside $\partial B(0, r)$ ($r > 0$), $\tau_r^x = 0$ a.s.
3. **Quasi-left-continuity along concentric balls and open-ball Dynkin identity**
   (`ProbabilityTheory.ae_openBallExitTime_eq_iSup_closedBallExitTime`,
   `ProbabilityTheory.aemeasurable_openBallExitTime`,
   `ProbabilityTheory.ae_openBallExitTime_lt_top`,
   `ProbabilityTheory.integrable_toReal_openBallExitTime`,
   `ProbabilityTheory.integral_toReal_openBallExitTime_eq`): approximation of $\tau_r^x$ by
   strict exit times $\tau_{\rho_n}^{\mathrm{cl}, x}$ along interior radii $\rho_n \uparrow r$ and
   the exact mean exit time formula $\mathbb{E}[\tau_r^x] = f(x) / c$.

## Main declarations

* `ProbabilityTheory.openBallExitTime`, `ProbabilityTheory.openBallExitTime_def`,
  `ProbabilityTheory.openBallExitTime_apply`, `ProbabilityTheory.openBallExitTime_mono`,
  `ProbabilityTheory.closedBallExitTime_le_openBallExitTime`,
  `ProbabilityTheory.openBallExitTime_le_closedBallExitTime`,
  `ProbabilityTheory.openBallExitTime_smul`, `ProbabilityTheory.openBallExitTime_time_smul`.
* `ProbabilityTheory.ae_openBallExitTime_eq_zero_of_le_norm`,
  `ProbabilityTheory.ae_openBallExitTime_eq_iSup_closedBallExitTime`,
  `ProbabilityTheory.aemeasurable_openBallExitTime`,
  `ProbabilityTheory.ae_openBallExitTime_lt_top`,
  `ProbabilityTheory.integrable_toReal_openBallExitTime`,
  `ProbabilityTheory.integral_toReal_openBallExitTime_eq`.

## References

* Michal Ryznar, *On the mean exit time from a ball for a symmetric stable process*,
  arXiv:2503.12272 (2025) (source licensed under CC0 1.0).
-/


public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Open-ball first exit time and scaling laws -/

section OpenBallExitTime

variable {d : ℕ}

/-- First exit time $\tau_r^x(\omega) = \inf\{t > 0 : \|x + X_t(\omega)\| \ge r\}$ of the shifted
path $t \mapsto x + X_t(\omega)$ from the open ball $B(0, r)$. -/
def openBallExitTime {Ω : Type*} (r : ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' {t : ℝ | 0 < t ∧ r ≤ ‖x + X t ω‖})

/-- Defining equation for `ProbabilityTheory.openBallExitTime`. -/
theorem openBallExitTime_def {Ω : Type*} (r : ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    openBallExitTime r X x =
      fun ω ↦ sInf (ENNReal.ofReal '' {t : ℝ | 0 < t ∧ r ≤ ‖x + X t ω‖}) := (rfl)

@[simp, grind =]
theorem openBallExitTime_apply {Ω : Type*} (r : ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    openBallExitTime r X x ω =
      sInf (ENNReal.ofReal '' {t : ℝ | 0 < t ∧ r ≤ ‖x + X t ω‖}) := (rfl)

/-- Enlarging the ball radius $r_1 \le r_2$ increases `openBallExitTime` pathwise. -/
theorem openBallExitTime_mono {Ω : Type*} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    openBallExitTime r₁ X x ω ≤ openBallExitTime r₂ X x ω :=
  sInf_le_sInf (Set.image_mono fun _ ht ↦ ⟨ht.1, hr.trans ht.2⟩)

/-- For $\rho < r$, strict exit from $\overline{B}(0, \rho)$ precedes exit from $B(0, r)$. -/
theorem closedBallExitTime_le_openBallExitTime {Ω : Type*} {ρ r : ℝ} (hρr : ρ < r)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    closedBallExitTime ρ X x ω ≤ openBallExitTime r X x ω := by
  rw [closedBallExitTime_apply, openBallExitTime_apply]
  exact sInf_le_sInf (Set.image_mono fun _ ht ↦ ⟨ht.1, hρr.trans_le ht.2⟩)

/-- Exit from the open ball $B(0, r)$ precedes strict exit from the closed ball
$\overline{B}(0, r)$. -/
theorem openBallExitTime_le_closedBallExitTime {Ω : Type*} (r : ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    openBallExitTime r X x ω ≤ closedBallExitTime r X x ω := by
  rw [openBallExitTime_apply, closedBallExitTime_apply]
  exact sInf_le_sInf (Set.image_mono fun _ ht ↦ ⟨ht.1, ht.2.le⟩)

/-- Spatial scaling invariance of `openBallExitTime` under positive dilations $c > 0$. -/
theorem openBallExitTime_smul {Ω : Type*} {c : ℝ} (hc : 0 < c) (r : ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    openBallExitTime (c * r) (fun t ω' ↦ c • X t ω') (c • x) ω = openBallExitTime r X x ω := by
  have hset : {t : ℝ | 0 < t ∧ c * r ≤ ‖c • x + c • X t ω‖} =
      {t : ℝ | 0 < t ∧ r ≤ ‖x + X t ω‖} := by
    ext t; simp only [Set.mem_ofPred_eq, ← smul_add, norm_smul, Real.norm_of_nonneg hc.le]
    exact and_congr_right fun _ ↦ mul_le_mul_iff_right₀ hc
  simp only [openBallExitTime_apply, hset]

/-- Temporal scaling law of `openBallExitTime` under positive time-change rates $a > 0$. -/
theorem openBallExitTime_time_smul {Ω : Type*} {a : ℝ} (ha : 0 < a) (r : ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    openBallExitTime r (fun t ω' ↦ X (a * t) ω') x ω =
      ENNReal.ofReal a⁻¹ * openBallExitTime r X x ω := by
  have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  rw [ENNReal.ofReal_inv_of_pos ha]
  refine le_antisymm ?_ ?_
  · rw [openBallExitTime_apply, openBallExitTime_apply]
    refine (ENNReal.mul_le_iff_le_inv ha0 ENNReal.ofReal_ne_top).mp (le_sInf ?_)
    rintro _ ⟨u, ⟨hu0, hnu⟩, rfl⟩
    refine (ENNReal.mul_le_iff_le_inv ha0 ENNReal.ofReal_ne_top).mpr ?_
    rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
    exact sInf_le ⟨a⁻¹ * u, ⟨mul_pos (inv_pos.mpr ha) hu0, by
      rwa [mul_inv_cancel_left₀ ha.ne']⟩, rfl⟩
  · rw [openBallExitTime_apply, openBallExitTime_apply]
    have hinv0 : (ENNReal.ofReal a)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
    have hinvtop : (ENNReal.ofReal a)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr ha0
    refine le_sInf ?_
    rintro _ ⟨t, ⟨ht0, hnt⟩, rfl⟩
    refine (ENNReal.mul_le_iff_le_inv hinv0 hinvtop).mpr ?_
    rw [inv_inv, ← ENNReal.ofReal_mul ha.le]
    exact sInf_le ⟨a * t, ⟨mul_pos ha ht0, hnt⟩, rfl⟩

end OpenBallExitTime

/-! ### Shared right-continuity and independent-increment helpers -/

section Helpers

private lemma continuousWithinAt_Ici_of_isCadlag {E : Type*} [TopologicalSpace E] {g : ℝ → E}
    (hg : IsCadlag (fun s : ℝ≥0 ↦ g (s : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt g (Ici t) t := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  let t' : ℝ≥0 := ⟨t, ht⟩
  have hmap : Tendsto Real.toNNReal (𝓝[>] t) (𝓝[>] t') :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by have hc := (continuous_real_toNNReal.tendsto t).mono_left
            (nhdsWithin_le_nhds (s := Ioi t)); rwa [Real.toNNReal_of_nonneg ht] at hc)
      (by filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
          change t' < Real.toNNReal s
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s (ht.trans hs.le)]; exact hs)
  exact ((hg.isRightContinuous t').tendsto.comp hmap).congr'
    (by filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
        simp [Real.coe_toNNReal s (ht.trans hs.le)])

private lemma tendsto_eval_atTop_of_isCadlag_monotone {E : Type*} [PseudoMetricSpace E]
    {g : ℝ → E} (hg : IsCadlag (fun s : ℝ≥0 ↦ g (s : ℝ)))
    {u : ℕ → ℝ} (hnn : ∀ n, 0 ≤ u n) (hmono : Monotone u) {u_star : ℝ}
    (hlim : Tendsto u atTop (𝓝 u_star)) :
    ∃ L : E, Tendsto (fun n ↦ g (u n)) atTop (𝓝 L) := by
  by_cases hev : ∃ N, u N = u_star
  · obtain ⟨N, hN⟩ := hev
    refine ⟨g u_star, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle : u n ≤ u_star := ge_of_tendsto hlim ((eventually_ge_atTop n).mono fun _ hm ↦ hmono hm)
    rw [le_antisymm hle (hN ▸ hmono hn)]
  · push Not at hev
    have hu_star_pos : 0 < u_star :=
      lt_of_le_of_lt (hnn 0)
        (lt_of_le_of_ne (ge_of_tendsto hlim ((eventually_ge_atTop 0).mono fun _ hm ↦ hmono hm))
          (hev 0))
    obtain ⟨L, hL⟩ := hg.tendsto_nhdsLT ⟨u_star, hu_star_pos.le⟩
    have hmap : Tendsto (fun n ↦ (⟨u n, hnn n⟩ : ℝ≥0)) atTop (𝓝[<] ⟨u_star, hu_star_pos.le⟩) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (NNReal.tendsto_coe.mp hlim)
        (.of_forall fun n ↦
          lt_of_le_of_ne (ge_of_tendsto hlim ((eventually_ge_atTop n).mono fun _ hm ↦ hmono hm))
            (hev n))
    exact ⟨L, hL.comp hmap⟩

private lemma grid_telescoping_sum {E : Type*} [AddCommGroup E] (f : ℝ≥0 → E) {m : ℕ}
    (g : Fin (m + 1) → ℝ≥0) (hg_mono : StrictMono g) {ia ib : Fin (m + 1)} (hiab : ia ≤ ib) :
    f (g ib) - f (g ia) = ∑ r : Fin m,
      if g ia < g r.succ ∧ g r.succ ≤ g ib then f (g r.succ) - f (g r.castSucc) else 0 := by
  have hzero (k : Fin (m + 1)) : f (g k) - f (g 0) =
      ∑ r : Fin m, if g r.succ ≤ g k then f (g r.succ) - f (g r.castSucc) else 0 := by
    induction k using Fin.induction with
    | zero =>
      rw [sub_self]; symm; refine Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun hle ↦ ?_
      exact absurd hle (not_le_of_gt (hg_mono (Fin.succ_pos r)))
    | succ r ih =>
      have hsplit : (∑ s : Fin m, if g s.succ ≤ g r.succ then f (g s.succ) - f (g s.castSucc)
          else 0) = (∑ s : Fin m, if g s.succ ≤ g r.castSucc then
          f (g s.succ) - f (g s.castSucc) else 0) + (f (g r.succ) - f (g r.castSucc)) := by
        have hpt : f (g r.succ) - f (g r.castSucc) =
            ∑ s : Fin m, if s = r then f (g s.succ) - f (g s.castSucc) else 0 := by simp
        rw [hpt, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [hg_mono.le_iff_le, Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc,
          Fin.ext_iff]
        by_cases hlt : s.val < r.val <;> by_cases heq : s.val = r.val <;> simp [hlt, heq] <;> omega
      rw [hsplit, ← ih]; abel
  calc f (g ib) - f (g ia)
        = (f (g ib) - f (g 0)) - (f (g ia) - f (g 0)) := by abel
    _ = ∑ r : Fin m, ((if g r.succ ≤ g ib then f (g r.succ) - f (g r.castSucc) else 0) -
          (if g r.succ ≤ g ia then f (g r.succ) - f (g r.castSucc) else 0)) := by
        rw [hzero ib, hzero ia, ← Finset.sum_sub_distrib]
    _ = _ := Finset.sum_congr rfl fun r _ ↦ by
        have hle : g r.succ ≤ g ia → g r.succ ≤ g ib := fun h ↦ h.trans (hg_mono.monotone hiab)
        by_cases ha : g r.succ ≤ g ia <;> by_cases hb : g r.succ ≤ g ib
        · have hna : ¬g ia < g r.succ := not_lt_of_ge ha
          simp only [ha, hb, hna, false_and, ↓reduceIte, sub_self]
        · exact absurd (hle ha) hb
        · have hlt : g ia < g r.succ := lt_of_not_ge ha
          simp only [ha, hb, hlt, and_self, ↓reduceIte, sub_zero]
        · simp only [ha, hb, and_false, ↓reduceIte, sub_self]

private lemma strictMono_sort_grid (S : Finset ℝ≥0) (hS0 : (0 : ℝ≥0) ∈ S) :
    ∃ (m : ℕ) (g : Fin (m + 1) → ℝ≥0),
      StrictMono g ∧ g 0 = 0 ∧ ∀ x ∈ S, ∃ i : Fin (m + 1), g i = x := by
  let G : List ℝ≥0 := S.sort (· ≤ ·)
  have hG_sort : G.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hG0 : (0 : ℝ≥0) ∈ G := (Finset.mem_sort (· ≤ ·)).mpr hS0
  have hlen : 1 ≤ G.length := Nat.succ_le_of_lt (List.length_pos_of_mem hG0)
  refine ⟨G.length - 1, fun i ↦ G[i.val]'(by omega), fun i j hij ↦ lt_of_le_of_ne
    (List.Pairwise.rel_get_of_lt hG_sort hij) fun heq ↦
    hij.ne (Fin.ext ((List.Nodup.getElem_inj_iff (Finset.sort_nodup S (· ≤ ·))).mp heq)), ?_, ?_⟩
  · obtain ⟨i0, _, hi0_eq⟩ := List.getElem_of_mem hG0
    have hle : G[0]'(by omega) ≤ G[i0] := List.Pairwise.rel_get_of_le hG_sort (Nat.zero_le i0)
    rw [hi0_eq] at hle; exact le_bot_iff.mp hle
  · intro x hx
    obtain ⟨ix, hix_lt, hix_eq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hx)
    dsimp only [G] at hix_lt ⊢; exact ⟨⟨ix, by omega⟩, hix_eq⟩

private lemma indepFun_and_map_future_of_isLevyProcess {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableSub₂ E] {P : Measure Ω} {X : ℝ → Ω → E} (hX : IsLevyProcess P X)
    (t₀ : ℝ≥0) (A : Finset {s : ℝ≥0 // s ≤ t₀}) (B : Finset ℝ≥0) :
    IndepFun (fun ω (a : A) ↦ X (a.val : ℝ) ω)
      (fun ω (b : B) ↦ X ((t₀ + b.val : ℝ≥0) : ℝ) ω - X (t₀ : ℝ) ω) P ∧
    P.map (fun ω (b : B) ↦ X ((t₀ + b.val : ℝ≥0) : ℝ) ω - X (t₀ : ℝ) ω) =
      P.map (fun ω (b : B) ↦ X (b.val : ℝ) ω) := by
  let := hX.isProbabilityMeasure
  let S : Finset ℝ≥0 :=
    insert 0 (insert t₀ (A.image Subtype.val ∪ B.image (fun δ ↦ t₀ + δ)))
  have hS0 : (0 : ℝ≥0) ∈ S := Finset.mem_insert_self 0 _
  obtain ⟨m, g, hg_smono, hg0, hg_mem⟩ := strictMono_sort_grid S hS0
  obtain ⟨it0, hit0⟩ := hg_mem t₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self t₀ _))
  let Δ (r : Fin m) (ω : Ω) : E := X (g r.succ : ℝ) ω - X (g r.castSucc : ℝ) ω
  have hΔ_meas (r : Fin m) : Measurable (Δ r) :=
    (hX.measurable_eval (g r.succ).val_nonneg).sub (hX.measurable_eval (g r.castSucc).val_nonneg)
  have hind_all : iIndepFun Δ P := hX.hasIndepIncrements m g hg_smono.monotone
  let I : Finset (Fin m) := Finset.univ.filter fun r ↦ g r.succ ≤ t₀
  let J : Finset (Fin m) := Finset.univ.filter fun r ↦ t₀ < g r.succ
  have hIJ_disj : Disjoint I J := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h1 h2
  have hind_IJ := hind_all.indepFun_finset I J hIJ_disj hΔ_meas
  let φA (v : I → E) (a : A) : E :=
    ∑ r : I, if g 0 < g r.val.succ ∧ g r.val.succ ≤ a.val then v r else 0
  let φB (v : J → E) (b : B) : E :=
    ∑ r : J, if t₀ < g r.val.succ ∧ g r.val.succ ≤ t₀ + b.val then v r else 0
  have hφA_meas : Measurable φA := Measurable.of_eval fun a ↦
    Finset.measurable_sum Finset.univ fun r _ ↦ by
      by_cases hc : g 0 < g r.val.succ ∧ g r.val.succ ≤ a.val
      · simp_rw [ite_eq_left hc]; exact measurable_pi_apply r
      · simp_rw [ite_eq_right hc]; exact measurable_const
  have hφB_meas : Measurable φB := Measurable.of_eval fun b ↦
    Finset.measurable_sum Finset.univ fun r _ ↦ by
      by_cases hc : t₀ < g r.val.succ ∧ g r.val.succ ≤ t₀ + b.val
      · simp_rw [ite_eq_left hc]; exact measurable_pi_apply r
      · simp_rw [ite_eq_right hc]; exact measurable_const
  have hA_eq (ω : Ω) (a : A) : φA (fun r : I ↦ Δ r.val ω) a = X (a.val : ℝ) ω := by
    obtain ⟨ia, hia⟩ := hg_mem a.val (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ a.property))))
    have htel := grid_telescoping_sum (fun s : ℝ≥0 ↦ X (s : ℝ) ω) g hg_smono (Fin.zero_le ia)
    rw [hia, hg0, NNReal.coe_zero, hX.zero_apply ω, sub_zero] at htel
    rw [htel, ← Finset.sum_filter]; dsimp only [φA]; rw [hg0, ← Finset.sum_filter]
    refine Finset.sum_bij (fun (r : I) _ ↦ r.val)
      (fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact hr)
      (fun _ _ _ _ h12 ↦ Subtype.ext h12)
      (fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact ⟨⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2.trans a.val.property⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hB_eq (ω : Ω) (b : B) :
      φB (fun r : J ↦ Δ r.val ω) b = X ((t₀ + b.val : ℝ≥0) : ℝ) ω - X (t₀ : ℝ) ω := by
    obtain ⟨ib, hib⟩ := hg_mem (t₀ + b.val) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ b.property))))
    have hle_idx : it0 ≤ ib :=
      hg_smono.le_iff_le.mp (hit0.symm ▸ hib.symm ▸ (le_self_add : t₀ ≤ t₀ + b.val))
    have htel := grid_telescoping_sum (fun s : ℝ≥0 ↦ X (s : ℝ) ω) g hg_smono hle_idx
    rw [hit0, hib] at htel
    rw [htel, ← Finset.sum_filter]; dsimp only [φB]; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun (r : J) _ ↦ r.val)
      (fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact hr)
      (fun _ _ _ _ h12 ↦ Subtype.ext h12)
      (fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact ⟨⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.1⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  refine ⟨(hind_IJ.comp hφA_meas hφB_meas).congr (ae_of_all _ fun ω ↦ funext (hA_eq ω))
      (ae_of_all _ fun ω ↦ funext (hB_eq ω)), ?_⟩
  let S₀ : Finset ℝ≥0 := insert 0 (B.image id)
  obtain ⟨m₀, g₀, hg₀_smono, hg₀0, hg₀_mem⟩ := strictMono_sort_grid S₀ (Finset.mem_insert_self 0 _)
  let Δ₀ (r : Fin m₀) (ω : Ω) : E := X (g₀ r.succ : ℝ) ω - X (g₀ r.castSucc : ℝ) ω
  have hΔ₀_meas (r : Fin m₀) : Measurable (Δ₀ r) :=
    (hX.measurable_eval (g₀ r.succ).val_nonneg).sub (hX.measurable_eval (g₀ r.castSucc).val_nonneg)
  have hind₀ : iIndepFun Δ₀ P := hX.hasIndepIncrements m₀ g₀ hg₀_smono.monotone
  let g_shift : Fin (m₀ + 1) → ℝ≥0 := fun i ↦ t₀ + g₀ i
  have hg_shift_smono : StrictMono g_shift := fun i j hij ↦ add_lt_add_right (hg₀_smono hij) t₀
  let Δ_shift (r : Fin m₀) (ω : Ω) : E :=
    X (g_shift r.succ : ℝ) ω - X (g_shift r.castSucc : ℝ) ω
  have hΔ_shift_meas (r : Fin m₀) : Measurable (Δ_shift r) :=
    (hX.measurable_eval (g_shift r.succ).val_nonneg).sub (hX.measurable_eval
        (g_shift r.castSucc).val_nonneg)
  have hind_shift : iIndepFun Δ_shift P := hX.hasIndepIncrements m₀ g_shift hg_shift_smono.monotone
  have hmap_pi : P.map (fun ω r ↦ Δ_shift r ω) = P.map (fun ω r ↦ Δ₀ r ω) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun r ↦ (hΔ_shift_meas r).aemeasurable).mp hind_shift,
      (iIndepFun_iff_map_fun_eq_pi_map fun r ↦ (hΔ₀_meas r).aemeasurable).mp hind₀]
    congr 1; funext r
    have h1 := hX.map_sub_eq (g_shift r.castSucc).val_nonneg
      (NNReal.coe_le_coe.mpr (hg_shift_smono.monotone (Fin.castSucc_le_succ r)))
    have h2 := hX.map_sub_eq (g₀ r.castSucc).val_nonneg
      (NNReal.coe_le_coe.mpr (hg₀_smono.monotone (Fin.castSucc_le_succ r)))
    have hdiff : (g_shift r.succ : ℝ) - (g_shift r.castSucc : ℝ) =
        (g₀ r.succ : ℝ) - (g₀ r.castSucc : ℝ) := by
      simp only [g_shift, NNReal.coe_add]; ring
    exact h1.trans ((congrArg (fun u : ℝ ↦ P.map (X u)) hdiff).trans h2.symm)
  let ψ (v : Fin m₀ → E) (b : B) : E :=
    ∑ r : Fin m₀, if g₀ 0 < g₀ r.succ ∧ g₀ r.succ ≤ b.val then v r else 0
  have hψ_meas : Measurable ψ := Measurable.of_eval fun b ↦
    Finset.measurable_sum Finset.univ fun r _ ↦ by
      by_cases hc : g₀ 0 < g₀ r.succ ∧ g₀ r.succ ≤ b.val
      · simp_rw [ite_eq_left hc]; exact measurable_pi_apply r
      · simp_rw [ite_eq_right hc]; exact measurable_const
  have hψ₀ (ω : Ω) : ψ (fun r ↦ Δ₀ r ω) = fun b : B ↦ X (b.val : ℝ) ω := by
    ext b
    obtain ⟨ib, hib⟩ :=
        hg₀_mem b.val (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ b.property))
    have htel := grid_telescoping_sum (fun s : ℝ≥0 ↦ X (s : ℝ) ω) g₀ hg₀_smono (Fin.zero_le ib)
    rw [hib, hg₀0, NNReal.coe_zero, hX.zero_apply ω, sub_zero] at htel
    dsimp only [ψ, Δ₀]; rw [hg₀0]; exact htel.symm
  have hψ_shift (ω : Ω) :
      ψ (fun r ↦ Δ_shift r ω) = fun b : B ↦ X ((t₀ + b.val : ℝ≥0) : ℝ) ω - X (t₀ : ℝ) ω := by
    ext b
    obtain ⟨ib, hib⟩ :=
        hg₀_mem b.val (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ b.property))
    have htel := grid_telescoping_sum
      (fun s : ℝ≥0 ↦ X ((t₀ + s : ℝ≥0) : ℝ) ω - X (t₀ : ℝ) ω) g₀ hg₀_smono (Fin.zero_le ib)
    rw [hib, hg₀0, add_zero, sub_self, sub_zero] at htel
    dsimp only [ψ, Δ_shift, g_shift]; rw [hg₀0]
    refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans htel.symm
    split_ifs <;> abel
  calc P.map (fun ω (b : B) ↦ X ((t₀ + b.val : ℝ≥0) : ℝ) ω - X (t₀ : ℝ) ω)
        = P.map (ψ ∘ fun ω r ↦ Δ_shift r ω) := by congr 1; funext ω; exact (hψ_shift ω).symm
    _ = (P.map (fun ω r ↦ Δ_shift r ω)).map ψ :=
        (Measure.map_map hψ_meas (Measurable.of_eval hΔ_shift_meas)).symm
    _ = (P.map (fun ω r ↦ Δ₀ r ω)).map ψ := by rw [hmap_pi]
    _ = P.map (ψ ∘ fun ω r ↦ Δ₀ r ω) :=
        Measure.map_map hψ_meas (Measurable.of_eval hΔ₀_meas)
    _ = P.map (fun ω (b : B) ↦ X (b.val : ℝ) ω) := by congr 1; funext ω; exact hψ₀ ω

end Helpers

/-! ### Blumenthal immediate boundary exit for symmetric Lévy processes -/

private lemma tendsto_measureReal_iInter_of_antitone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {s : ℕ → Set Ω} (hs_meas : ∀ n, MeasurableSet (s n))
    (hs_anti : Antitone s) :
    Tendsto (fun n ↦ P.real (s n)) atTop (𝓝 (P.real (⋂ n, s n))) := by
  have htend := tendsto_measure_iInter_atTop (μ := P) (fun n ↦ (hs_meas n).nullMeasurableSet)
    hs_anti ⟨0, measure_ne_top P _⟩
  exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp htend

section BlumenthalBoundaryExit

variable {d : ℕ}

/-- **Blumenthal immediate boundary exit**: a reflection-symmetric càdlàg Lévy process starting
on or outside the boundary $\partial B(0, r)$ ($r > 0$, $\|x\| \ge r$) exits $B(0, r)$ at time
$\tau_r^x = 0$ almost surely. -/
theorem ae_openBallExitTime_eq_zero_of_le_norm {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X)
    (hsym : ∀ t : ℝ, 0 ≤ t → P.map (fun ω ↦ -X t ω) = P.map (X t))
    {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin d)} (hx : r ≤ ‖x‖) :
    ∀ᵐ ω ∂P, openBallExitTime r X x ω = 0 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rcases hx.eq_or_lt with hxeq | hxgt
  · let Z : ℝ → Ω → ℝ := fun t ω ↦ ⟪x, X t ω⟫
    have hZ : IsLevyProcess P Z := hX.comp_continuousLinearMap (innerSL ℝ x)
    have hZ_meas {t : ℝ} (ht : 0 ≤ t) : Measurable (Z t) :=
      (innerSL ℝ x).measurable.comp (hX.measurable_eval ht)
    have hZ_sym : ∀ t : ℝ, 0 ≤ t → P.map (fun ω ↦ -Z t ω) = P.map (Z t) := by
      intro t ht
      have h1 : (fun ω ↦ -Z t ω) = (innerSL ℝ x) ∘ (-X t) := by
        ext ω; simp [Z, inner_neg_right]
      have h2 : Z t = (innerSL ℝ x) ∘ X t := by ext ω; simp [Z]
      have hsym' : Measure.map (-X t) P = Measure.map (X t) P := hsym t ht
      rw [h1, ← Measure.map_map (innerSL ℝ x).measurable (hX.measurable_eval ht).neg,
        hsym', Measure.map_map (innerSL ℝ x).measurable (hX.measurable_eval ht), ← h2]
    have hZ_exit : ∀ {t : ℝ} {ω : Ω}, 0 ≤ Z t ω → r ≤ ‖x + X t ω‖ := by
      intro t ω hzt
      have hsq : r ^ 2 ≤ ‖x + X t ω‖ ^ 2 := by
        rw [norm_add_sq_real, ← hxeq]
        nlinarith [sq_nonneg ‖X t ω‖]
      nlinarith [norm_nonneg (x + X t ω), hr]
    let Qn (n : ℕ) : Type := {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < ((n : ℝ) + 1)⁻¹}
    let A (n : ℕ) : Set Ω := ⋃ q : Qn n, {ω | 0 ≤ Z (q.val : ℝ) ω}
    let E : Set Ω := ⋂ n : ℕ, A n
    have hA_meas (n : ℕ) : MeasurableSet (A n) := MeasurableSet.iUnion fun q ↦
      measurableSet_le measurable_const (hZ.measurable_eval q.property.1.le)
    have hE_meas : MeasurableSet E := MeasurableSet.iInter hA_meas
    have hhalf_pt : ∀ {t : ℝ}, 0 ≤ t → (1 / 2 : ℝ) ≤ P.real {ω | 0 ≤ Z t ω} := by
      intro t ht
      have huniv : {ω | 0 ≤ Z t ω} ∪ {ω | Z t ω ≤ 0} = univ := by
        ext ω; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total 0 (Z t ω)
      have hneg_eq : P.real {ω | Z t ω ≤ 0} = P.real {ω | 0 ≤ Z t ω} := by
        have hmap := congrArg (fun μ : Measure ℝ ↦ μ.real (Ici (0 : ℝ))) (hZ_sym t ht)
        change ((Measure.map (-Z t) P) (Ici 0)).toReal =
          ((Measure.map (Z t) P) (Ici 0)).toReal at hmap
        rw [Measure.map_apply (hZ.measurable_eval ht).neg measurableSet_Ici,
          Measure.map_apply (hZ.measurable_eval ht) measurableSet_Ici] at hmap
        have hs1 : (-Z t) ⁻¹' Ici (0 : ℝ) = {ω | Z t ω ≤ 0} := by ext ω; simp
        have hs2 : (Z t) ⁻¹' Ici (0 : ℝ) = {ω | 0 ≤ Z t ω} := by ext ω; simp
        rwa [hs1, hs2] at hmap
      have hle_sum : (1 : ℝ) ≤ P.real {ω | 0 ≤ Z t ω} + P.real {ω | Z t ω ≤ 0} := by
        calc (1 : ℝ) = P.real univ := probReal_univ.symm
          _ = P.real ({ω | 0 ≤ Z t ω} ∪ {ω | Z t ω ≤ 0}) := by rw [huniv]
          _ ≤ P.real {ω | 0 ≤ Z t ω} + P.real {ω | Z t ω ≤ 0} := measureReal_union_le _ _
      linarith
    have hA_half (n : ℕ) : (1 / 2 : ℝ) ≤ P.real (A n) := by
      let q₀ : ℚ := ((n + 2 : ℕ) : ℚ)⁻¹
      have hq₀_pos : 0 < (q₀ : ℝ) := by dsimp [q₀]; push_cast; positivity
      have hq₀_lt : (q₀ : ℝ) < ((n : ℝ) + 1)⁻¹ := by
        dsimp [q₀]; push_cast
        exact inv_strictAnti₀ (by positivity) (by linarith)
      refine (hhalf_pt hq₀_pos.le).trans (measureReal_mono ?_)
      exact subset_iUnion (fun q : Qn n ↦ {ω | 0 ≤ Z (q.val : ℝ) ω}) ⟨q₀, hq₀_pos, hq₀_lt⟩
    have hA_anti : Antitone A := fun m n hmn ↦ iUnion_mono' fun q ↦
      ⟨⟨q.val, q.property.1, q.property.2.trans_le (inv_anti₀ (by positivity) (by
        have hmn1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
        exact hmn1))⟩, Subset.rfl⟩
    have hE_half : (1 / 2 : ℝ) ≤ P.real E :=
      ge_of_tendsto' (tendsto_measureReal_iInter_of_antitone hA_meas hA_anti) hA_half
    have hindep_fin : ∀ (s : Finset ℝ), (∀ t ∈ s, 0 < t) →
        P.real (E ∩ ⋃ t ∈ s, {ω | 0 ≤ Z t ω}) = P.real E * P.real (⋃ t ∈ s, {ω | 0 ≤ Z t ω}) := by
      intro s hs
      rcases s.eq_empty_or_nonempty with rfl | hs_ne
      · simp
      let F : Set Ω := ⋃ t ∈ s, {ω | 0 ≤ Z t ω}
      have hF_meas : MeasurableSet F := MeasurableSet.biUnion s.countable_toSet fun t ht ↦
        measurableSet_le measurable_const (hZ.measurable_eval (hs t ht).le)
      let tmin : ℝ := s.min' hs_ne
      have htmin_pos : 0 < tmin := hs tmin (Finset.min'_mem s hs_ne)
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt htmin_pos
      let ramp (ℓ : ℕ) (u : ℝ) : ℝ := max 0 (min 1 (1 + ((ℓ : ℝ) + 1) * u))
      have hramp_cont (ℓ : ℕ) : Continuous (ramp ℓ) :=
        continuous_const.max (continuous_const.min (continuous_const.add
          (continuous_const.mul continuous_id)))
      have hramp_bd (ℓ : ℕ) (u : ℝ) : 0 ≤ ramp ℓ u ∧ ramp ℓ u ≤ 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hramp_lim (u : ℝ) :
          Tendsto (fun ℓ : ℕ ↦ ramp ℓ u) atTop
            (𝓝 ((Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) u)) := by
        by_cases hu : 0 ≤ u
        · rw [Set.indicator_of_mem (mem_Ici.mpr hu)]
          refine tendsto_const_nhds.congr fun ℓ ↦ ?_
          have hge : 1 ≤ 1 + ((ℓ : ℝ) + 1) * u := by
            nlinarith [show (0 : ℝ) < (ℓ : ℝ) + 1 by positivity]
          simp [ramp, min_eq_left hge]
        · push Not at hu
          rw [Set.indicator_of_notMem (notMem_Ici.mpr hu)]
          obtain ⟨L, hL⟩ := exists_nat_gt (1 / (-u))
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop L] with ℓ hℓ
          have hlt : 1 + ((ℓ : ℝ) + 1) * u ≤ 0 := by
            have h1 : 1 / (-u) < (ℓ : ℝ) + 1 :=
              hL.trans_le (by exact_mod_cast hℓ.trans (Nat.le_succ ℓ))
            have h2 := (div_lt_iff₀ (neg_pos.mpr hu)).mp h1
            linarith
          simp [ramp, min_eq_right (hlt.trans zero_le_one), max_eq_left hlt]
      let Φ (ℓ : ℕ) (y : s → ℝ) : ℝ := 1 - ∏ t : s, (1 - ramp ℓ (y t))
      have hΦ_cont (ℓ : ℕ) : Continuous (Φ ℓ) := by
        have hprod : ∀ S : Finset s, Continuous (fun y : s → ℝ ↦ ∏ t ∈ S, (1 - ramp ℓ (y t))) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp [continuous_const]
          | @insert a S ha ih =>
            simp_rw [Finset.prod_insert ha]
            exact (continuous_const.sub ((hramp_cont ℓ).comp (continuous_apply a))).mul ih
        exact continuous_const.sub (hprod Finset.univ)
      have hΦ_bd (ℓ : ℕ) (y : s → ℝ) : 0 ≤ Φ ℓ y ∧ Φ ℓ y ≤ 1 := by
        have hprod : ∀ S : Finset s,
            0 ≤ ∏ t ∈ S, (1 - ramp ℓ (y t)) ∧ ∏ t ∈ S, (1 - ramp ℓ (y t)) ≤ 1 := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a S ha ih =>
            simp_rw [Finset.prod_insert ha]
            refine ⟨mul_nonneg (by linarith [(hramp_bd ℓ (y a)).2]) ih.1, ?_⟩
            nlinarith [(hramp_bd ℓ (y a)).1, (hramp_bd ℓ (y a)).2, ih.1, ih.2]
        exact ⟨by linarith [(hprod Finset.univ).2], by linarith [(hprod Finset.univ).1]⟩
      have hΦ_ind_step (ℓ : ℕ) :
          ∫ ω in E, Φ ℓ (fun t : s ↦ Z t.val ω) ∂P =
            P.real E * ∫ ω, Φ ℓ (fun t : s ↦ Z t.val ω) ∂P := by
        let εk (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
        let t₀ (k : ℕ) : ℝ≥0 := ⟨εk k, by positivity⟩
        let Yk (k : ℕ) (ω : Ω) (t : s) : ℝ := Z (t.val : ℝ) ω - Z (εk k) ω
        have hYk_eq : ∀ k (hk : k ≥ K) (ω : Ω) (t : s),
            Yk k ω t = Z ((t₀ k + ⟨max 0 (t.val - εk k), le_max_left _ _⟩ : ℝ≥0) : ℝ) ω -
              Z ((t₀ k : ℝ≥0) : ℝ) ω := by
          intro k hk ω t
          have hε_lt : εk k < t.val := by
            have hk1 : εk k < tmin := by
              have hle : εk k ≤ ((K : ℝ) + 1)⁻¹ :=
                inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
              linarith [show ((K : ℝ) + 1)⁻¹ < tmin by simpa [one_div] using hK]
            exact hk1.trans_le (Finset.min'_le s t.val t.property)
          have hmax : εk k + max 0 (t.val - εk k) = t.val := by
            rw [max_eq_right (sub_nonneg.mpr hε_lt.le)]; ring
          have hsum_val : ((t₀ k + ⟨max 0 (t.val - εk k), le_max_left _ _⟩ : ℝ≥0) : ℝ) = t.val := by
            change εk k + max 0 (t.val - εk k) = t.val; exact hmax
          dsimp only [Yk]; rw [hsum_val]; rfl
        have hind_k : ∀ k (hk : k ≥ K),
            ∫ ω in E, Φ ℓ (Yk k ω) ∂P = P.real E * ∫ ω, Φ ℓ (Yk k ω) ∂P := by
          intro k hk
          let t0k : ℝ≥0 := ⟨((k : ℝ) + 1)⁻¹, by positivity⟩
          let B : Finset ℝ≥0 := s.image fun t ↦ ⟨max 0 (t - ((k : ℝ) + 1)⁻¹), le_max_left _ _⟩
          let projB (v : B → ℝ) (t : s) : ℝ :=
            v ⟨⟨max 0 (t.val - ((k : ℝ) + 1)⁻¹), le_max_left _ _⟩, by
              dsimp only [B]; exact Finset.mem_image_of_mem _ t.property⟩
          have hW_meas : Measurable (fun ω (b : B) ↦
              Z ((t0k + b.val : ℝ≥0) : ℝ) ω - Z (t0k : ℝ) ω) := Measurable.of_eval fun b ↦
            (hZ_meas (t0k + b.val).val_nonneg).sub (hZ_meas t0k.val_nonneg)
          have hprojB_m : Measurable projB := Measurable.of_eval fun _ ↦ measurable_pi_apply _
          have hYk_m : Measurable (Yk k) := by
            have heq : Yk k = projB ∘ (fun ω (b : B) ↦
                Z ((t0k + b.val : ℝ≥0) : ℝ) ω - Z (t0k : ℝ) ω) :=
              funext fun ω ↦ funext fun t ↦ hYk_eq k hk ω t
            rw [heq]; exact hprojB_m.comp hW_meas
          let Sk : Type := {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < ((k : ℝ) + 1)⁻¹}
          let mA (F₀ : Finset Sk) : MeasurableSpace Ω :=
            MeasurableSpace.comap (fun ω (q : F₀) ↦ Z (q.val.val : ℝ) ω) MeasurableSpace.pi
          have hmA_le (F₀ : Finset Sk) : mA F₀ ≤ mΩ := by
            dsimp only [mA]
            exact (Measurable.of_eval fun q : F₀ ↦ hZ_meas q.val.property.1.le).comap_le
          have hind_F₀ (F₀ : Finset Sk) : Indep (mA F₀) (MeasurableSpace.comap
              (fun ω (b : B) ↦ Z ((t0k + b.val : ℝ≥0) : ℝ) ω - Z (t0k : ℝ) ω)
              MeasurableSpace.pi) P := by
            let F₀' : Finset {u : ℝ≥0 // u ≤ t0k} := F₀.image fun q ↦
              ⟨⟨(q.val : ℝ), q.property.1.le⟩, NNReal.coe_le_coe.mp q.property.2.le⟩
            have hraw : Indep
                (MeasurableSpace.comap (fun ω (a : F₀') ↦ Z (a.val : ℝ) ω) MeasurableSpace.pi)
                (MeasurableSpace.comap
                  (fun ω (b : B) ↦ Z ((t0k + b.val : ℝ≥0) : ℝ) ω - Z (t0k : ℝ) ω)
                  MeasurableSpace.pi) P :=
              (indepFun_and_map_future_of_isLevyProcess (E := ℝ) hZ t0k F₀' B).1
            have hsub_le : mA F₀ ≤ MeasurableSpace.comap
                (fun ω (a : F₀') ↦ Z (a.val : ℝ) ω) MeasurableSpace.pi := by
              let proj (v : F₀' → ℝ) (q : F₀) : ℝ := v ⟨⟨⟨(q.val.val : ℝ), q.val.property.1.le⟩,
                NNReal.coe_le_coe.mp q.val.property.2.le⟩, Finset.mem_image_of_mem _ q.property⟩
              have hproj_m : Measurable proj := Measurable.of_eval fun _ ↦ measurable_pi_apply _
              rw [show mA F₀ = MeasurableSpace.comap (proj ∘ (fun ω (a : F₀') ↦ Z (a.val : ℝ) ω))
                MeasurableSpace.pi from rfl, ← MeasurableSpace.comap_comp]
              exact MeasurableSpace.comap_mono hproj_m.comap_le
            exact indep_of_indep_of_le_left hraw hsub_le
          have hdir : Directed (· ≤ ·) mA := fun F₁ F₂ ↦ by
            refine ⟨F₁ ∪ F₂, ?_, ?_⟩
            · dsimp only [mA]
              have hm1 : Measurable (fun (v : (F₁ ∪ F₂ : Finset Sk) → ℝ) (q : F₁) ↦
                  v ⟨q.val, Finset.mem_union_left _ q.property⟩) :=
                Measurable.of_eval fun q : F₁ ↦
                  measurable_pi_apply (⟨q.val, Finset.mem_union_left _ q.property⟩ :
                      (F₁ ∪ F₂ : Finset Sk))
              rw [show (fun ω (q : F₁) ↦ Z (q.val.val : ℝ) ω) =
                (fun (v : (F₁ ∪ F₂ : Finset Sk) → ℝ) (q : F₁) ↦
                  v ⟨q.val, Finset.mem_union_left _ q.property⟩) ∘
                (fun ω (q : (F₁ ∪ F₂ : Finset Sk)) ↦ Z (q.val.val : ℝ) ω) from rfl,
                ← MeasurableSpace.comap_comp]
              exact MeasurableSpace.comap_mono hm1.comap_le
            · dsimp only [mA]
              have hm2 : Measurable (fun (v : (F₁ ∪ F₂ : Finset Sk) → ℝ) (q : F₂) ↦
                  v ⟨q.val, Finset.mem_union_right _ q.property⟩) :=
                Measurable.of_eval fun q : F₂ ↦
                  measurable_pi_apply (⟨q.val, Finset.mem_union_right _ q.property⟩ :
                      (F₁ ∪ F₂ : Finset Sk))
              rw [show (fun ω (q : F₂) ↦ Z (q.val.val : ℝ) ω) =
                (fun (v : (F₁ ∪ F₂ : Finset Sk) → ℝ) (q : F₂) ↦
                  v ⟨q.val, Finset.mem_union_right _ q.property⟩) ∘
                (fun ω (q : (F₁ ∪ F₂ : Finset Sk)) ↦ Z (q.val.val : ℝ) ω) from rfl,
                ← MeasurableSpace.comap_comp]
              exact MeasurableSpace.comap_mono hm2.comap_le
          have hind_sup : Indep (⨆ F₀ : Finset Sk, mA F₀) (MeasurableSpace.comap
              (fun ω (b : B) ↦ Z ((t0k + b.val : ℝ≥0) : ℝ) ω - Z (t0k : ℝ) ω)
              MeasurableSpace.pi) P :=
            indep_iSup_of_directed_le (_mΩ := mΩ) hind_F₀ hmA_le hW_meas.comap_le hdir
          have hE_meas_sup : MeasurableSet[⨆ F₀ : Finset Sk, mA F₀] E := by
            have hE_eq : E = ⋂ (m : ℕ) (_ : k ≤ m), A m := le_antisymm
              (subset_iInter fun m ↦ subset_iInter fun _ ↦ iInter_subset A m)
              (subset_iInter fun m ↦ by
                rcases le_or_gt k m with hkm | hmk
                · exact iInter₂_subset m hkm
                · exact (iInter₂_subset k le_rfl).trans (hA_anti hmk.le))
            rw [hE_eq]
            refine MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun hkm ↦ ?_
            refine MeasurableSet.iUnion fun q ↦ ?_
            have hq_Sk : q.val ∈ {r : ℚ | 0 < (r : ℝ) ∧ (r : ℝ) < ((k : ℝ) + 1)⁻¹} :=
              ⟨q.property.1, q.property.2.trans_le (inv_anti₀ (by positivity) (by
                have hkm1 : (k : ℝ) + 1 ≤ (m : ℝ) + 1 := by
                  exact_mod_cast Nat.add_le_add_right hkm 1
                exact hkm1))⟩
            let q' : Sk := ⟨q.val, hq_Sk⟩
            let elem : ({q'} : Finset Sk) := ⟨q', Finset.mem_singleton_self _⟩
            have hq_mA : MeasurableSet[mA {q'}] {ω | 0 ≤ Z (q.val : ℝ) ω} :=
              ⟨{v : ({q'} : Finset Sk) → ℝ | 0 ≤ v elem},
                measurableSet_le measurable_const (measurable_pi_apply elem), rfl⟩
            exact le_iSup mA {q'} _ hq_mA
          have hind_EW : IndepFun (E.indicator (fun _ ↦ (1 : ℝ))) (Yk k) P := by
            have hEW : IndepFun (E.indicator (fun _ ↦ (1 : ℝ)))
                (fun ω (b : B) ↦ Z ((t0k + b.val : ℝ≥0) : ℝ) ω - Z (t0k : ℝ) ω) P := by
              rw [IndepFun_iff_Indep]
              refine indep_of_indep_of_le_left hind_sup ?_
              rw [MeasurableSpace.comap_le_iff_le_map]
              intro U _
              change MeasurableSet[⨆ F₀ : Finset Sk, mA F₀] ((E.indicator (fun _ ↦ (1 : ℝ))) ⁻¹' U)
              by_cases h1U : (1 : ℝ) ∈ U <;> by_cases h0U : (0 : ℝ) ∈ U
              · have hpre : (E.indicator (fun _ ↦ (1 : ℝ))) ⁻¹' U = univ := by
                  ext ω; by_cases hω : ω ∈ E <;> simp [hω, h1U, h0U]
                rw [hpre]; exact MeasurableSet.univ
              · have hpre : (E.indicator (fun _ ↦ (1 : ℝ))) ⁻¹' U = E := by
                  ext ω; by_cases hω : ω ∈ E <;> simp [hω, h1U, h0U]
                rw [hpre]; exact hE_meas_sup
              · have hpre : (E.indicator (fun _ ↦ (1 : ℝ))) ⁻¹' U = Eᶜ := by
                  ext ω; by_cases hω : ω ∈ E <;> simp [hω, h1U, h0U]
                rw [hpre]; exact hE_meas_sup.compl
              · have hpre : (E.indicator (fun _ ↦ (1 : ℝ))) ⁻¹' U = ∅ := by
                  ext ω; by_cases hω : ω ∈ E <;> simp [hω, h1U, h0U]
                rw [hpre]; exact @MeasurableSet.empty _ (⨆ F₀ : Finset Sk, mA F₀)
            have heq : Yk k = projB ∘ (fun ω (b : B) ↦
                Z ((t0k + b.val : ℝ≥0) : ℝ) ω - Z (t0k : ℝ) ω) :=
              funext fun ω ↦ funext fun t ↦ hYk_eq k hk ω t
            rw [heq]; exact hEW.comp measurable_id hprojB_m
          have hmul :=
            (hind_EW.comp measurable_id (hΦ_cont ℓ).measurable).integral_mul_eq_mul_integral
              (((measurable_const (a := (1 : ℝ))).indicator hE_meas).aestronglyMeasurable)
              (((hΦ_cont ℓ).measurable.comp hYk_m).aestronglyMeasurable)
          have hlhs : ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω * Φ ℓ (Yk k ω) ∂P =
              ∫ ω in E, Φ ℓ (Yk k ω) ∂P := by
            rw [← integral_indicator hE_meas]
            exact integral_congr_ae (ae_of_all _ fun ω ↦ by
              by_cases hω : ω ∈ E <;> simp [hω])
          have hrhs : (∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) * ∫ ω, Φ ℓ (Yk k ω) ∂P =
              P.real E * ∫ ω, Φ ℓ (Yk k ω) ∂P := by
            rw [integral_indicator_const (1 : ℝ) hE_meas, smul_eq_mul, mul_one]
          rw [← hlhs, ← hrhs]; exact hmul
        have hlim_Yk (μ : Measure Ω) [IsFiniteMeasure μ] :
            Tendsto (fun k ↦ ∫ ω, Φ ℓ (Yk k ω) ∂μ) atTop
              (𝓝 (∫ ω, Φ ℓ (fun t : s ↦ Z t.val ω) ∂μ)) := by
          refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
            (fun k ↦ ((hΦ_cont ℓ).measurable.comp (Measurable.of_eval fun t ↦
              (hZ.measurable_eval (hs t.val t.property).le).sub
                (hZ.measurable_eval (by positivity)))).aestronglyMeasurable)
            (integrable_const 1)
            (fun k ↦ ae_of_all _ fun ω ↦ by
              rw [Real.norm_of_nonneg (hΦ_bd ℓ _).1]; exact (hΦ_bd ℓ _).2)
            (ae_of_all _ fun ω ↦ ((hΦ_cont ℓ).tendsto _).comp (tendsto_pi_nhds.mpr fun t ↦ ?_))
          have hrc0 : Tendsto (fun u : ℝ ↦ Z u ω) (𝓝[Ici 0] 0) (𝓝 0) := by
            have h0 := (continuousWithinAt_Ici_of_isCadlag (g := fun u ↦ Z u ω)
              (hZ.isCadlag ω) le_rfl).tendsto
            simpa [Z, hX.zero_apply ω] using h0
          have hε_lim : Tendsto εk atTop (𝓝[Ici 0] 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (Tendsto.comp tendsto_inv_atTop_zero
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
              (.of_forall fun k ↦ by rw [mem_Ici]; change 0 ≤ ((k : ℝ) + 1)⁻¹; positivity)
          simpa [Yk] using tendsto_const_nhds.sub (hrc0.comp hε_lim)
        exact tendsto_nhds_unique (hlim_Yk (P.restrict E))
          ((tendsto_const_nhds.mul (hlim_Yk P)).congr'
            (eventually_ge_atTop K |>.mono fun k hk ↦ (hind_k k hk).symm))
      have hΦ_pt_lim (ω : Ω) :
          Tendsto (fun ℓ ↦ Φ ℓ (fun t : s ↦ Z t.val ω)) atTop
            (𝓝 (F.indicator (fun _ ↦ (1 : ℝ)) ω)) := by
        have hprod_lim : Tendsto (fun ℓ ↦ ∏ t : s, (1 - ramp ℓ (Z t.val ω))) atTop
            (𝓝 (∏ t : s, (1 - (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (Z t.val ω)))) := by
          have hind : ∀ S : Finset s,
              Tendsto (fun ℓ ↦ ∏ t ∈ S, (1 - ramp ℓ (Z t.val ω))) atTop
                (𝓝 (∏ t ∈ S, (1 - (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (Z t.val ω)))) := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | @insert a S ha ih =>
              simp_rw [Finset.prod_insert ha]
              exact (tendsto_const_nhds.sub (hramp_lim (Z a.val ω))).mul ih
          exact hind Finset.univ
        have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hprod_lim
        convert h1 using 2
        by_cases hω : ω ∈ F
        · rw [Set.indicator_of_mem hω]
          simp only [F, mem_iUnion, mem_ofPred_eq] at hω
          obtain ⟨t₀, ht₀s, ht₀Z⟩ := hω
          have hzero : ∏ t : s, (1 - (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (Z t.val ω)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ ⟨t₀, ht₀s⟩)
              (by simp [Set.indicator_of_mem (mem_Ici.mpr ht₀Z)])
          rw [hzero, sub_zero]
        · rw [Set.indicator_of_notMem hω]
          simp only [F, mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hω
          have hone : ∏ t : s, (1 - (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (Z t.val ω)) = 1 :=
            Finset.prod_eq_one fun t _ ↦ by
              rw [Set.indicator_of_notMem (notMem_Ici.mpr (hω t.val t.property)), sub_zero]
          rw [hone, sub_self]
      have hlim_Φ (μ : Measure Ω) [IsFiniteMeasure μ] :
          Tendsto (fun ℓ ↦ ∫ ω, Φ ℓ (fun t : s ↦ Z t.val ω) ∂μ) atTop
            (𝓝 (μ.real F)) := by
        have hdom := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ ↦ (1 : ℝ))
          (fun ℓ ↦ ((hΦ_cont ℓ).measurable.comp (Measurable.of_eval fun t ↦
            hZ.measurable_eval (hs t.val t.property).le)).aestronglyMeasurable)
          (integrable_const 1)
          (fun ℓ ↦ ae_of_all _ fun ω ↦ by
            dsimp only [Function.comp_def]
            rw [Real.norm_of_nonneg (hΦ_bd ℓ _).1]; exact (hΦ_bd ℓ _).2)
          (ae_of_all _ hΦ_pt_lim)
        rwa [integral_indicator_const (1 : ℝ) hF_meas, smul_eq_mul, mul_one] at hdom
      have hlim_F_lhs : Tendsto (fun ℓ ↦ ∫ ω in E, Φ ℓ (fun t : s ↦ Z t.val ω) ∂P) atTop
          (𝓝 (P.real (E ∩ F))) := by
        have h1 := hlim_Φ (P.restrict E)
        rwa [Measure.real, Measure.restrict_apply hF_meas, inter_comm] at h1
      exact tendsto_nhds_unique hlim_F_lhs
        ((tendsto_const_nhds.mul (hlim_Φ P)).congr fun ℓ ↦ (hΦ_ind_step ℓ).symm)
    have hindep_An (n : ℕ) : P.real (E ∩ A n) = P.real E * P.real (A n) := by
      have hQn_ne : Nonempty (Qn n) := ⟨⟨((n + 2 : ℕ) : ℚ)⁻¹, by push_cast; positivity,
        by push_cast; exact inv_strictAnti₀ (by positivity) (by linarith)⟩⟩
      obtain ⟨e, he⟩ := exists_surjective_nat (Qn n)
      let B (M : ℕ) : Set Ω := ⋃ m ∈ Finset.range (M + 1), {ω | 0 ≤ Z ((e m).val : ℝ) ω}
      have hB_mono : Monotone B := fun M₁ M₂ hM ↦ biUnion_subset_biUnion_left
        (Finset.range_mono (Nat.add_le_add_right hM 1))
      have hB_union : ⋃ M : ℕ, B M = A n := by
        ext ω; simp only [B, A, mem_iUnion, Finset.mem_range, mem_ofPred_eq]
        refine ⟨fun ⟨M, m, _, hm⟩ ↦ ⟨e m, hm⟩, fun ⟨q, hq⟩ ↦ ?_⟩
        obtain ⟨m, rfl⟩ := he q
        exact ⟨m, m, Nat.lt_succ_self m, hq⟩
      have hB_ind (M : ℕ) : P.real (E ∩ B M) = P.real E * P.real (B M) := by
        let s : Finset ℝ := (Finset.range (M + 1)).image fun m ↦ ((e m).val : ℝ)
        have hs : ∀ t ∈ s, 0 < t := by
          intro t ht; obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp ht; exact (e m).property.1
        have hBs : B M = ⋃ t ∈ s, {ω | 0 ≤ Z t ω} := by
          ext ω
          simp only [B, s, mem_iUnion, Finset.mem_image, exists_prop, exists_exists_and_eq_and]
        rw [hBs]; exact hindep_fin s hs
      have h1 : Tendsto (fun M ↦ P.real (E ∩ B M)) atTop (𝓝 (P.real (E ∩ A n))) := by
        rw [← hB_union, inter_iUnion]
        exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
          (tendsto_measure_iUnion_atTop fun _ _ hM ↦ inter_subset_inter_right E (hB_mono hM))
      have h2 : Tendsto (fun M ↦ P.real (B M)) atTop (𝓝 (P.real (A n))) := by
        rw [← hB_union]
        exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
          (tendsto_measure_iUnion_atTop hB_mono)
      exact tendsto_nhds_unique h1 ((tendsto_const_nhds.mul h2).congr fun M ↦ (hB_ind M).symm)
    have hE_sq : P.real E = P.real E * P.real E := by
      have h1 : ∀ n : ℕ, P.real E = P.real E * P.real (A n) := fun n ↦ by
        have hsub : E ∩ A n = E := inter_eq_left.mpr (iInter_subset A n)
        conv_lhs => rw [← hsub]
        exact hindep_An n
      have htend := tendsto_measureReal_iInter_of_antitone (P := P) hA_meas hA_anti
      exact tendsto_nhds_unique tendsto_const_nhds
        ((tendsto_const_nhds.mul htend).congr fun n ↦ (h1 n).symm)
    have hE_one : P.real E = 1 := by
      have hle1 : P.real E ≤ 1 := (measureReal_mono (subset_univ E)).trans_eq probReal_univ
      nlinarith
    have hE_ae : ∀ᵐ ω ∂P, ω ∈ E := by
      rw [ae_iff]
      have hcompl : P.real Eᶜ = 0 := by
        rw [measureReal_compl hE_meas, probReal_univ, hE_one, sub_self]
      exact (ENNReal.toReal_eq_zero_iff _).mp hcompl |>.resolve_right (measure_ne_top P _)
    filter_upwards [hE_ae] with ω hω
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
    have hAn := mem_iInter.mp hω n
    simp only [A, mem_iUnion, mem_ofPred_eq] at hAn
    obtain ⟨q, hqZ⟩ := hAn
    rw [zero_add, openBallExitTime_apply, ← ENNReal.ofReal_coe_nnreal]
    exact (sInf_le (mem_image_of_mem ENNReal.ofReal
      (show (q.val : ℝ) ∈ {t : ℝ | 0 < t ∧
          r ≤ ‖x + X t ω‖} from ⟨q.property.1, hZ_exit hqZ⟩))).trans
      (ENNReal.ofReal_le_ofReal (by
        have h1 : ((n : ℝ) + 1)⁻¹ < (ε : ℝ) := by simpa [one_div] using hn
        linarith [q.property.2]))
  · refine ae_of_all _ fun ω ↦ le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
    obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp
      ((continuous_norm.comp (continuous_const_add x)).continuousAt.comp_continuousWithinAt
        (continuousWithinAt_Ici_of_isCadlag (g := fun t ↦ X t ω) (hX.isCadlag ω) le_rfl))
      (‖x‖ - r) (sub_pos.mpr hxgt)
    let t : ℝ := min ((ε : ℝ) / 2) (δ / 2)
    have ht_pos : 0 < t := lt_min (half_pos (NNReal.coe_pos.mpr hε)) (half_pos hδ)
    have hd := hc ht_pos.le
      (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
          linarith [min_le_right ((ε : ℝ) / 2) (δ / 2)])
    dsimp only [Function.comp_apply] at hd
    rw [hX.zero_apply ω, add_zero, Real.dist_eq] at hd
    have hnr : r ≤ ‖x + X t ω‖ := by linarith [(abs_lt.mp hd).1]
    rw [zero_add, openBallExitTime_apply, ← ENNReal.ofReal_coe_nnreal]
    exact (sInf_le (mem_image_of_mem ENNReal.ofReal
      (show t ∈ {u : ℝ | 0 < u ∧ r ≤ ‖x + X u ω‖} from ⟨ht_pos, hnr⟩))).trans
      (ENNReal.ofReal_le_ofReal (by linarith [min_le_left ((ε : ℝ) / 2) (δ / 2)]))

end BlumenthalBoundaryExit

section QuasiLeftContinuityAndDynkin

variable {d : ℕ}

private def dyadicClosedBallExitApprox {Ω : Type*} (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (ρ' T : ℝ) (k : ℕ) (ω : Ω) : ℝ := by
  classical
  let S : Finset ℕ :=
    (Finset.range (2 ^ k + 1)).filter fun j ↦ ρ' < ‖x + X ((j : ℝ) * (T / (2 : ℝ) ^ k)) ω‖
  exact ((if hs : S.Nonempty then S.min' hs else 2 ^ k : ℕ) : ℝ) * (T / (2 : ℝ) ^ k)

private lemma dyadicClosedBallExitApprox_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X)
    {x : EuclideanSpace ℝ (Fin d)} {ρ' T : ℝ} (hxρ : ‖x‖ < ρ') (hT : 0 < T) (k : ℕ) (ω : Ω) :
    (min (ENNReal.ofReal T) (closedBallExitTime ρ' X x ω)).toReal ≤
      dyadicClosedBallExitApprox X x ρ' T k ω := by
  classical
  let h : ℝ := T / (2 : ℝ) ^ k
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  let S : Finset ℕ := (Finset.range (2 ^ k + 1)).filter fun j ↦ ρ' < ‖x + X ((j : ℝ) * h) ω‖
  change (min (ENNReal.ofReal T) (closedBallExitTime ρ' X x ω)).toReal ≤
    ((if hs : S.Nonempty then S.min' hs else 2 ^ k : ℕ) : ℝ) * h
  split_ifs with hs
  · have hnorm := (Finset.mem_filter.mp (Finset.min'_mem S hs)).2
    have hpos_j : 0 < S.min' hs := Nat.pos_of_ne_zero fun hj0 ↦ by
      rw [hj0, Nat.cast_zero, zero_mul, hX.zero_apply ω, add_zero] at hnorm; linarith
    have hexit_le : closedBallExitTime ρ' X x ω ≤ ENNReal.ofReal ((S.min' hs : ℝ) * h) := by
      rw [closedBallExitTime_apply]
      exact sInf_le ⟨(S.min' hs : ℝ) * h, ⟨mul_pos (Nat.cast_pos.mpr hpos_j) hh_pos, hnorm⟩, rfl⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((min_le_right _ _).trans hexit_le)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hh_pos.le))
  · rw [show ((2 ^ k : ℕ) : ℝ) * h = T by
      dsimp only [h]; push_cast; rw [mul_div_cancel₀ _ (by positivity)]]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left _ _)).trans_eq
      (ENNReal.toReal_ofReal hT.le)

private lemma tendsto_dyadicClosedBallExitApprox {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X)
    {x : EuclideanSpace ℝ (Fin d)} {ρ' T : ℝ} (hxρ : ‖x‖ < ρ') (hT : 0 < T) (ω : Ω) :
    Tendsto (fun k : ℕ ↦ dyadicClosedBallExitApprox X x ρ' T k ω) atTop
      (𝓝 (min (ENNReal.ofReal T) (closedBallExitTime ρ' X x ω)).toReal) := by
  classical
  set σ : ℝ := (min (ENNReal.ofReal T) (closedBallExitTime ρ' X x ω)).toReal
  rw [Metric.tendsto_atTop]; intro δ hδ
  by_cases hge_T : ENNReal.ofReal T ≤ closedBallExitTime ρ' X x ω
  · have hσ_eq : σ = T := by dsimp only [σ]; rw [min_eq_left hge_T, ENNReal.toReal_ofReal hT.le]
    refine ⟨0, fun k _ ↦ ?_⟩
    let S : Finset ℕ :=
      (Finset.range (2 ^ k + 1)).filter fun j ↦ ρ' < ‖x + X ((j : ℝ) * (T / (2 : ℝ) ^ k)) ω‖
    have hidx : (if hs : S.Nonempty then S.min' hs else 2 ^ k) ≤ 2 ^ k := by
      split_ifs with hs
      · exact Nat.lt_succ_iff.mp
          (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ hs)).1)
      · exact le_rfl
    have hle_T : dyadicClosedBallExitApprox X x ρ' T k ω ≤ T := by
      change ((if hs : S.Nonempty then S.min' hs else 2 ^ k : ℕ) : ℝ) * (T / (2 : ℝ) ^ k) ≤ T
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hidx) hT.le).trans_eq (mul_comm _ _)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (dyadicClosedBallExitApprox_ge hX hxρ hT k ω))]
    linarith
  · have hlt_T : closedBallExitTime ρ' X x ω < ENNReal.ofReal T := not_le.mp hge_T
    have hfin : closedBallExitTime ρ' X x ω ≠ ⊤ := (hlt_T.trans ENNReal.ofReal_lt_top).ne
    have hσ_eq : σ = (closedBallExitTime ρ' X x ω).toReal := by
      dsimp only [σ]; rw [min_eq_right hlt_T.le]
    have hσ_lt_T : σ < T := by
      rw [hσ_eq]; exact ((ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hlt_T).trans_eq
        (ENNReal.toReal_ofReal hT.le)
    have hσ_nn : 0 ≤ σ := ENNReal.toReal_nonneg
    set b₁ : ℝ := min T (σ + δ)
    have hσ_lt_b₁ : closedBallExitTime ρ' X x ω < ENNReal.ofReal b₁ := by
      rw [← ENNReal.ofReal_toReal hfin, ← hσ_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_min hT (by linarith))).mpr
        (lt_min hσ_lt_T (lt_add_of_pos_right _ hδ))
    rw [closedBallExitTime_apply] at hσ_lt_b₁
    obtain ⟨_, ⟨s, ⟨hs0, hnorm_s⟩, rfl⟩, hs_lt_b₁⟩ := sInf_lt_iff.mp hσ_lt_b₁
    obtain ⟨δs, hδs, hc_s⟩ := Metric.continuousWithinAt_iff.mp
      ((continuous_norm.comp (continuous_const_add x)).continuousAt.comp_continuousWithinAt
        (continuousWithinAt_Ici_of_isCadlag (g := fun r ↦ X r ω) (hX.isCadlag ω) hs0.le))
      (‖x + X s ω‖ - ρ') (sub_pos.mpr hnorm_s)
    set b : ℝ := min b₁ (s + δs)
    have hsb : s < b := lt_min
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hs_lt_b₁) (lt_add_of_pos_right s hδs)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (T / (b - s))
    refine ⟨N₀, fun k hk_ge ↦ ?_⟩
    let h : ℝ := T / (2 : ℝ) ^ k
    have hh_pos : 0 < h := by dsimp only [h]; positivity
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hmesh : h < b - s := by
      dsimp only [h]; rw [div_lt_iff₀ h2k_pos]
      have hlt_pow : (N₀ : ℝ) < (2 : ℝ) ^ k :=
        (Nat.cast_le.mpr hk_ge).trans_lt (by exact_mod_cast Nat.lt_two_pow_self)
      nlinarith [(div_lt_iff₀ (sub_pos.mpr hsb)).mp hN₀, sub_pos.mpr hsb]
    let j : ℕ := ⌊s / h⌋₊ + 1
    have hj_gt : s < (j : ℝ) * h := by
      simpa only [j, Nat.cast_add, Nat.cast_one] using
        (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one (s / h))
    have hj_lt : (j : ℝ) * h < b := by
      have hfl := (le_div_iff₀ hh_pos).mp (Nat.floor_le (div_nonneg hs0.le hh_pos.le))
      have hexp : (j : ℝ) * h = (⌊s / h⌋₊ : ℝ) * h + h := by
        simp only [j, Nat.cast_add, Nat.cast_one]; ring
      linarith
    have hj_le_2k : j ≤ 2 ^ k := by
      have hlt_T' : (j : ℝ) * h < T := hj_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      dsimp only [h] at hlt_T'; rw [mul_div_assoc', div_lt_iff₀ h2k_pos] at hlt_T'
      exact Nat.le_of_lt (by exact_mod_cast (show (j : ℝ) < (2 : ℝ) ^ k by nlinarith))
    have hnorm_j : ρ' < ‖x + X ((j : ℝ) * h) ω‖ := by
      have hd := hc_s hj_gt.le (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj_gt.le)]
        linarith [hj_lt.trans_le (min_le_right _ _)])
      dsimp only [Function.comp_apply] at hd; rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
    have happrox_le : dyadicClosedBallExitApprox X x ρ' T k ω ≤ (j : ℝ) * h := by
      let S : Finset ℕ := (Finset.range (2 ^ k + 1)).filter fun i ↦ ρ' < ‖x + X ((i : ℝ) * h) ω‖
      change ((if hs : S.Nonempty then S.min' hs else 2 ^ k : ℕ) : ℝ) * h ≤ (j : ℝ) * h
      have hjS : j ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le_2k), hnorm_j⟩
      have hs : S.Nonempty := ⟨j, hjS⟩
      split_ifs
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.min'_le S j hjS)) hh_pos.le
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (dyadicClosedBallExitApprox_ge hX hxρ hT k ω))]
    linarith [happrox_le.trans_lt (hj_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))]

private lemma measure_dyadicClosedBallExitApprox_increment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X)
    (x : EuclideanSpace ℝ (Fin d)) {ρ' T : ℝ} (hT : 0 < T) (k : ℕ)
    (F : Finset ℝ≥0) (ε : ℝ) :
    P {ω | ∃ s ∈ F, ε < ‖X (dyadicClosedBallExitApprox X x ρ' T k ω + (s : ℝ)) ω -
      X (dyadicClosedBallExitApprox X x ρ' T k ω) ω‖} =
      P {ω | ∃ s ∈ F, ε < ‖X (s : ℝ) ω‖} := by
  classical
  let := hX.isProbabilityMeasure
  let h : ℝ := T / (2 : ℝ) ^ k
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  let S (ω : Ω) : Finset ℕ :=
    (Finset.range (2 ^ k + 1)).filter fun j ↦ ρ' < ‖x + X ((j : ℝ) * h) ω‖
  let K (ω : Ω) : ℕ := if hs : (S ω).Nonempty then (S ω).min' hs else 2 ^ k
  let E (j : ℕ) : Set Ω :=
    (⋂ i : Fin j, {ω | ‖x + X ((i.val : ℝ) * h) ω‖ ≤ ρ'}) ∩
      (if j < 2 ^ k then {ω | ρ' < ‖x + X ((j : ℝ) * h) ω‖} else univ)
  have hK_eq_E (j : ℕ) (hj : j ≤ 2 ^ k) : {ω | K ω = j} = E j := by
    ext ω; simp only [mem_ofPred_eq, E, mem_inter_iff, mem_iInter]
    refine ⟨fun hKj ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨hall, hlast⟩ ↦ ?_⟩
    · by_contra hgt; push Not at hgt
      have hiS : i.val ∈ S ω := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (i.isLt.le.trans hj)), hgt⟩
      have hs : (S ω).Nonempty := ⟨i.val, hiS⟩
      have hmin_le : K ω ≤ i.val := by dsimp only [K]; split_ifs; exact Finset.min'_le _ i.val hiS
      omega
    · split_ifs with hjlt
      · dsimp only [K] at hKj; split_ifs at hKj with hs
        · have hmem := Finset.min'_mem (S ω) hs
          rw [hKj] at hmem; exact (Finset.mem_filter.mp hmem).2
        · omega
      · trivial
    · have hge_S : ∀ i ∈ S ω, j ≤ i := fun i hiS ↦ by
        by_contra hilt; push Not at hilt
        exact not_lt_of_ge (hall ⟨i, by omega⟩) (Finset.mem_filter.mp hiS).2
      split_ifs at hlast with hjlt
      · have hjS : j ∈ S ω :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hlast⟩
        have hs : (S ω).Nonempty := ⟨j, hjS⟩
        dsimp only [K]; split_ifs
        exact le_antisymm (Finset.min'_le _ j hjS) (Finset.le_min' _ _ _ hge_S)
      · have hj_eq : j = 2 ^ k := by omega
        dsimp only [K]; split_ifs with hs
        · exact le_antisymm (hj_eq ▸ Nat.lt_succ_iff.mp
            (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ hs)).1))
            (Finset.le_min' _ _ _ hge_S)
        · exact hj_eq.symm
  have hE_meas (j : ℕ) : MeasurableSet (E j) :=
    (MeasurableSet.iInter fun i : Fin j ↦ measurableSet_le
      (((measurable_const_add x).comp (hX.measurable_eval (by positivity))).norm)
      measurable_const).inter (by
        split_ifs
        · exact measurableSet_lt measurable_const
            (((measurable_const_add x).comp (hX.measurable_eval (by positivity))).norm)
        · exact MeasurableSet.univ)
  let U : Set (F → EuclideanSpace ℝ (Fin d)) := ⋃ s : F, {v | ε < ‖v s‖}
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun s ↦ measurableSet_lt measurable_const ((measurable_pi_apply s).norm)
  have hstep (j : ℕ) (hj : j ≤ 2 ^ k) :
      P (E j ∩ {ω | ∃ s ∈ F, ε < ‖X ((j : ℝ) * h + (s : ℝ)) ω - X ((j : ℝ) * h) ω‖}) =
        P (E j) * P {ω | ∃ s ∈ F, ε < ‖X (s : ℝ) ω‖} := by
    let tj : ℝ≥0 := ⟨(j : ℝ) * h, by positivity⟩
    let a (i : Fin (j + 1)) : {u : ℝ≥0 // u ≤ tj} :=
      ⟨⟨(i.val : ℝ) * h, by positivity⟩, NNReal.coe_le_coe.mp
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)) hh_pos.le)⟩
    let Aj : Finset {u : ℝ≥0 // u ≤ tj} := Finset.univ.image a
    let a' (i : Fin (j + 1)) : Aj := ⟨a i, Finset.mem_image_of_mem a (Finset.mem_univ i)⟩
    let Cj : Set (Aj → EuclideanSpace ℝ (Fin d)) :=
      (⋂ i : Fin j, {v | ‖x + v (a' i.castSucc)‖ ≤ ρ'}) ∩
        (if j < 2 ^ k then {v | ρ' < ‖x + v (a' (Fin.last j))‖} else univ)
    have hCj_meas : MeasurableSet Cj :=
      (MeasurableSet.iInter fun i : Fin j ↦ measurableSet_le
        (((measurable_const_add x).comp (measurable_pi_apply (a' i.castSucc))).norm)
        measurable_const).inter (by
          split_ifs
          · exact measurableSet_lt measurable_const
              (((measurable_const_add x).comp (measurable_pi_apply (a' (Fin.last j)))).norm)
          · exact MeasurableSet.univ)
    have hEj_pre : E j = (fun ω (u : Aj) ↦ X (u.val : ℝ) ω) ⁻¹' Cj := by
      ext ω; simp only [E, Cj, a', a, Fin.val_castSucc, Fin.val_last, mem_preimage, mem_inter_iff,
        mem_iInter, mem_ofPred_eq]; refine and_congr Iff.rfl ?_; split_ifs <;> rfl
    have hYj_pre : {ω | ∃ s ∈ F, ε < ‖X ((j : ℝ) * h + (s : ℝ)) ω - X ((j : ℝ) * h) ω‖} =
        (fun ω (s : F) ↦ X ((tj + s.val : ℝ≥0) : ℝ) ω - X (tj : ℝ) ω) ⁻¹' U := by
      ext ω; simp only [U, tj, mem_preimage, mem_iUnion, mem_ofPred_eq, Subtype.exists, exists_prop]
      rfl
    have h0_pre : {ω | ∃ s ∈ F, ε < ‖X (s : ℝ) ω‖} = (fun ω (s : F) ↦ X (s.val : ℝ) ω) ⁻¹' U := by
      ext ω; simp only [U, mem_preimage, mem_iUnion, mem_ofPred_eq, Subtype.exists, exists_prop]
    have hYj_m : Measurable (fun ω (s : F) ↦ X ((tj + s.val : ℝ≥0) : ℝ) ω - X (tj : ℝ) ω) :=
      Measurable.of_eval fun s ↦ (hX.measurable_eval (tj +
          s.val).val_nonneg).sub (hX.measurable_eval tj.val_nonneg)
    have h0_m : Measurable (fun ω (s : F) ↦ X (s.val : ℝ) ω) :=
      Measurable.of_eval fun s ↦ hX.measurable_eval s.val.val_nonneg
    obtain ⟨hind, hmap⟩ := indepFun_and_map_future_of_isLevyProcess hX tj Aj F
    rw [hEj_pre, hYj_pre, h0_pre, hind.measure_inter_preimage_eq_mul Cj U hCj_meas hU_meas,
      ← Measure.map_apply hYj_m hU_meas, hmap, Measure.map_apply h0_m hU_meas]
  have hK_le (ω : Ω) : K ω ≤ 2 ^ k := by
    dsimp only [K]; split_ifs with hs
    · exact Nat.lt_succ_iff.mp
        (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ hs)).1)
    · exact le_rfl
  let B : Set Ω := {ω | ∃ s ∈ F, ε < ‖X (dyadicClosedBallExitApprox X x ρ' T k ω + (s : ℝ)) ω -
    X (dyadicClosedBallExitApprox X x ρ' T k ω) ω‖}
  have huniv_part : (⋃ j ∈ Finset.range (2 ^ k + 1), E j) = univ := by
    ext ω; simp only [mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, mem_univ, iff_true]
    exact ⟨K ω, hK_le ω, (hK_eq_E (K ω) (hK_le ω)) ▸ rfl⟩
  have hdisj : (Finset.range (2 ^ k + 1) : Set ℕ).PairwiseDisjoint E := by
    intro j₁ hj₁ j₂ hj₂ hne; dsimp only [Function.onFun]
    rw [← hK_eq_E j₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hj₁))),
      ← hK_eq_E j₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hj₂)))]
    exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
  have hB_part : B = ⋃ j ∈ Finset.range (2 ^ k + 1),
      (E j ∩ {ω | ∃ s ∈ F, ε < ‖X ((j : ℝ) * h + (s : ℝ)) ω - X ((j : ℝ) * h) ω‖}) := by
    rw [← inter_univ B, ← huniv_part, inter_iUnion₂]
    refine iUnion₂_congr fun j hj ↦ ?_
    ext ω; simp only [B, mem_inter_iff, mem_ofPred_eq]
    have himp (hEj : ω ∈ E j) : K ω = j := by
      rw [← hK_eq_E j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))] at hEj; exact hEj
    refine ⟨fun ⟨hB, hEj⟩ ↦ ⟨hEj, ?_⟩, fun ⟨hEj, hB⟩ ↦ ⟨?_, hEj⟩⟩
    · change ∃ s ∈ F, ε < ‖X ((K ω : ℝ) * h + (s : ℝ)) ω - X ((K ω : ℝ) * h) ω‖ at hB
      rwa [himp hEj] at hB
    · change ∃ s ∈ F, ε < ‖X ((K ω : ℝ) * h + (s : ℝ)) ω - X ((K ω : ℝ) * h) ω‖
      rwa [himp hEj]
  have hB_meas (j : ℕ) :
      MeasurableSet {ω | ∃ s ∈ F, ε < ‖X ((j : ℝ) * h + (s : ℝ)) ω - X ((j : ℝ) * h) ω‖} := by
    have heq : {ω | ∃ s ∈ F, ε < ‖X ((j : ℝ) * h + (s : ℝ)) ω - X ((j : ℝ) * h) ω‖} =
        (fun ω (s : F) ↦ X ((j : ℝ) * h + (s.val : ℝ)) ω - X ((j : ℝ) * h) ω) ⁻¹' U := by
      ext ω; simp only [U, mem_preimage, mem_iUnion, mem_ofPred_eq, Subtype.exists, exists_prop]
    rw [heq]; exact hU_meas.preimage (Measurable.of_eval fun s ↦
      (hX.measurable_eval (by positivity)).sub (hX.measurable_eval (by positivity)))
  change P B = _
  rw [hB_part, measure_biUnion_finset
    (fun j₁ hj₁ j₂ hj₂ hne ↦ (hdisj hj₁ hj₂ hne).mono inter_subset_left inter_subset_left)
    (fun j _ ↦ (hE_meas j).inter (hB_meas j)),
    Finset.sum_congr rfl fun j hj ↦ hstep j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
    ← Finset.sum_mul, ← measure_biUnion_finset hdisj (fun j _ ↦ hE_meas j),
    huniv_part, measure_univ, one_mul]

private lemma measure_exists_increment_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X)
    (x : EuclideanSpace ℝ (Fin d)) {ρ' T δ ε : ℝ} (hxρ : ‖x‖ < ρ') (hT : 0 < T) (hδ : 0 < δ) :
    let σ : Ω → ℝ := fun ω ↦ (min (ENNReal.ofReal T) (closedBallExitTime ρ' X x ω)).toReal
    P {ω | ∃ u : ℝ, 0 ≤ u ∧ u < δ ∧ ε < ‖X (σ ω + u) ω - X (σ ω) ω‖} ≤
      P (⋃ q : {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < δ}, {ω | ε < ‖X (q.val : ℝ) ω‖}) := by
  intro σ
  have hfinite_bound (F : Finset ℝ≥0) :
      P {ω | ∃ s ∈ F, ε < ‖X (σ ω + (s : ℝ)) ω - X (σ ω) ω‖} ≤
        P {ω | ∃ s ∈ F, ε < ‖X (s : ℝ) ω‖} := by
    have hsub : {ω | ∃ s ∈ F, ε < ‖X (σ ω + (s : ℝ)) ω - X (σ ω) ω‖} ⊆
        ⋃ N : ℕ, ⋂ k ≥ N, {ω | ∃ s ∈ F, ε < ‖X (dyadicClosedBallExitApprox X x ρ' T k ω +
          (s : ℝ)) ω - X (dyadicClosedBallExitApprox X x ρ' T k ω) ω‖} := by
      intro ω ⟨s, hsF, hgt⟩
      have hrc1 : ContinuousWithinAt (fun r : ℝ ↦ X (r + (s : ℝ)) ω) (Ici (σ ω)) (σ ω) :=
        (continuousWithinAt_Ici_of_isCadlag (g := fun y ↦ X y ω) (hX.isCadlag ω)
          (add_nonneg ENNReal.toReal_nonneg s.val_nonneg)).comp
          (f := fun r : ℝ ↦ r + (s : ℝ)) (continuous_id.add continuous_const).continuousWithinAt
          (fun _ hr ↦ by dsimp only [σ] at hr ⊢; exact add_le_add_left hr (s : ℝ))
      have hlim : Tendsto (fun k : ℕ ↦
          ‖X (dyadicClosedBallExitApprox X x ρ' T k ω + (s : ℝ)) ω -
            X (dyadicClosedBallExitApprox X x ρ' T k ω) ω‖) atTop
          (𝓝 ‖X (σ ω + (s : ℝ)) ω - X (σ ω) ω‖) :=
        ((hrc1.tendsto.sub (continuousWithinAt_Ici_of_isCadlag (g := fun y ↦ X y ω)
          (hX.isCadlag ω) ENNReal.toReal_nonneg).tendsto).norm).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_dyadicClosedBallExitApprox hX hxρ hT ω)
            (.of_forall fun k ↦ dyadicClosedBallExitApprox_ge hX hxρ hT k ω))
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (eventually_gt_nhds hgt))
      exact mem_iUnion.mpr ⟨N, mem_iInter₂.mpr fun k hk ↦ ⟨s, hsF, hN k hk⟩⟩
    refine (measure_mono hsub).trans
      (le_of_tendsto' (tendsto_measure_iUnion_atTop fun M N hMN ↦
        iInter₂_mono' fun k hk ↦ ⟨k, hMN.trans hk, Subset.rfl⟩) fun N ↦
        (measure_mono (iInter₂_subset N le_rfl)).trans_eq
          (measure_dyadicClosedBallExitApprox_increment hX x hT N F ε))
  let Qδ : Type := {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < δ}
  have hQδ_ne : Nonempty Qδ := ⟨⟨0, by simp, by simp [hδ]⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat Qδ
  let Fm (m : ℕ) : Finset ℝ≥0 := (Finset.range (m + 1)).image fun i ↦ ⟨(e i).val, (e i).property.1⟩
  let Gm (m : ℕ) : Set Ω := {ω | ∃ s ∈ Fm m, ε < ‖X (σ ω + (s : ℝ)) ω - X (σ ω) ω‖}
  have hGm_mono : Monotone Gm := fun m n hmn ω ⟨s, hs, hgt⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨_, Finset.mem_image.mpr ⟨i, Finset.range_mono (Nat.add_le_add_right hmn 1) hi, rfl⟩, hgt⟩
  have hsub_rat : {ω | ∃ u : ℝ, 0 ≤ u ∧ u < δ ∧ ε < ‖X (σ ω + u) ω - X (σ ω) ω‖} ⊆
      ⋃ m : ℕ, Gm m := by
    intro ω ⟨u, hu0, huδ, hgt⟩
    have hrc : ContinuousWithinAt (fun r : ℝ ↦ ‖X (σ ω + r) ω - X (σ ω) ω‖) (Ici u) u :=
      (((continuousWithinAt_Ici_of_isCadlag (g := fun y ↦ X y ω) (hX.isCadlag ω)
        (add_nonneg ENNReal.toReal_nonneg hu0)).comp
        (f := fun r : ℝ ↦ σ ω + r) (continuous_const.add continuous_id).continuousWithinAt
        (fun _ hr ↦ by dsimp only [σ] at hr ⊢; exact add_le_add_right hr (σ ω))).sub
        continuousWithinAt_const).norm
    obtain ⟨η, hη, hc⟩ := Metric.continuousWithinAt_iff.mp hrc
      (‖X (σ ω + u) ω - X (σ ω) ω‖ - ε) (sub_pos.mpr hgt)
    obtain ⟨q, huq, hqb⟩ := exists_rat_btwn (lt_min huδ (lt_add_of_pos_right u hη))
    have hq_nn : 0 ≤ (q : ℝ) := hu0.trans huq.le
    obtain ⟨m, hm⟩ := he ⟨q, ⟨hq_nn, hqb.trans_le (min_le_left _ _)⟩⟩
    have heq_m : (⟨(e m).val, (e m).property.1⟩ : ℝ≥0) = ⟨(q : ℝ), hq_nn⟩ := by
      ext; exact congrArg (fun x : Qδ ↦ (x.val : ℝ)) hm
    refine mem_iUnion.mpr ⟨m, ⟨(q : ℝ), hq_nn⟩,
      Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), heq_m⟩, ?_⟩
    have hd := hc huq.le (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huq.le)]
      linarith [hqb.trans_le (min_le_right _ _)])
    change ε < ‖X (σ ω + (q : ℝ)) ω - X (σ ω) ω‖
    rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
  refine (measure_mono hsub_rat).trans (le_of_tendsto' (tendsto_measure_iUnion_atTop hGm_mono)
    fun m ↦ (hfinite_bound (Fm m)).trans (measure_mono ?_))
  intro ω ⟨s, hsFm, hgt⟩; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hsFm
  exact mem_iUnion.mpr ⟨e i, hgt⟩

private lemma ae_tendsto_eval_min_closedBallExitTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X)
    {T : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hT : 0 < T)
    {ρ : ℕ → ℝ} (hρ_gt : ∀ n, ‖x‖ < ρ n) (hρ_mono : Monotone ρ) :
    let σ : ℕ → Ω → ℝ := fun n ω ↦ (min (ENNReal.ofReal T) (closedBallExitTime (ρ n) X x ω)).toReal
    let σ_star : Ω → ℝ := fun ω ↦ ⨆ n : ℕ, σ n ω
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ X (σ n ω) ω) atTop (𝓝 (X (σ_star ω) ω)) := by
  intro σ σ_star
  let := hX.isProbabilityMeasure
  have hσ_mono (ω : Ω) : Monotone fun n ↦ σ n ω := fun m n hmn ↦
    ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _))
      (min_le_min_left _ (closedBallExitTime_mono (hρ_mono hmn) X x ω))
  have hσ_bdd (ω : Ω) : BddAbove (range fun n ↦ σ n ω) := ⟨T, by
    rintro _ ⟨n, rfl⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left _ _)).trans_eq
      (ENNReal.toReal_ofReal hT.le)⟩
  have hσ_lim (ω : Ω) : Tendsto (fun n ↦ σ n ω) atTop (𝓝 (σ_star ω)) :=
    tendsto_atTop_ciSup (hσ_mono ω) (hσ_bdd ω)
  let D (ε : ℝ) : Set Ω := ⋃ N : ℕ, ⋂ n ≥ N, {ω | ε < ‖X (σ_star ω) ω - X (σ n ω) ω‖}
  have hD_null : ∀ {ε : ℝ}, 0 < ε → P (D ε) = 0 := by
    intro ε hε
    let Qk (k : ℕ) : Type := {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < ((k : ℝ) + 1)⁻¹}
    let Bk (k : ℕ) : Set Ω := ⋃ q : Qk k, {ω | ε < ‖X (q.val : ℝ) ω‖}
    have hBk_inter : ⋂ k : ℕ, Bk k = ∅ := by
      ext ω; simp only [Bk, mem_iInter, mem_iUnion, mem_ofPred_eq, mem_empty_iff_false, iff_false,
        not_forall, not_exists]
      obtain ⟨η, hη, hc0⟩ := Metric.continuousWithinAt_iff.mp
        (continuousWithinAt_Ici_of_isCadlag (g := fun t ↦ X t ω) (hX.isCadlag ω) le_rfl) ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
      refine ⟨k, fun q ↦ ?_⟩
      have hd := hc0 q.property.1 (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg q.property.1]
        exact q.property.2.trans (by simpa [one_div] using hk))
      rw [hX.zero_apply ω, dist_zero_right] at hd; exact not_lt_of_ge hd.le
    have hD_le_Bk (k : ℕ) : P (D ε) ≤ P (Bk k) := by
      let δ : ℝ := ((k : ℝ) + 1)⁻¹
      have hδ : 0 < δ := by dsimp only [δ]; positivity
      have hsub : D ε ⊆ ⋃ N : ℕ, ⋂ n ≥ N,
          {ω | ∃ u : ℝ, 0 ≤ u ∧ u < δ ∧ ε < ‖X (σ n ω + u) ω - X (σ n ω) ω‖} := by
        intro ω hω
        obtain ⟨N₁, hN₁⟩ := mem_iUnion.mp hω
        obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((hσ_lim ω).eventually (eventually_gt_nhds
          (sub_lt_self (σ_star ω) hδ)))
        refine mem_iUnion.mpr ⟨max N₁ N₂, mem_iInter₂.mpr fun n hn ↦
          ⟨σ_star ω - σ n ω, sub_nonneg.mpr (le_ciSup (hσ_bdd ω) n), ?_, ?_⟩⟩
        · linarith [hN₂ n ((le_max_right N₁ N₂).trans hn)]
        · rw [add_sub_cancel]; exact mem_iInter₂.mp hN₁ n ((le_max_left N₁ N₂).trans hn)
      refine (measure_mono hsub).trans
        (le_of_tendsto' (tendsto_measure_iUnion_atTop fun M N hMN ↦
          iInter₂_mono' fun n hn ↦ ⟨n, hMN.trans hn, Subset.rfl⟩) fun N ↦
          (measure_mono (iInter₂_subset N le_rfl)).trans
            (measure_exists_increment_gt_le hX x (hρ_gt N) hT hδ))
    have htend := tendsto_measure_iInter_atTop (s := Bk) (μ := P)
      (fun k ↦ (MeasurableSet.iUnion fun q : Qk k ↦
        measurableSet_lt measurable_const (hX.measurable_eval q.property.1).norm).nullMeasurableSet)
      (fun m n hmn ↦ iUnion_mono' fun q ↦ ⟨⟨q.val, q.property.1, q.property.2.trans_le (inv_anti₀
          (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 1))⟩, Subset.rfl⟩)
      ⟨0, measure_ne_top P _⟩
    rw [hBk_inter, measure_empty] at htend
    exact le_antisymm (ge_of_tendsto' htend hD_le_Bk) bot_le
  have hae_not : ∀ᵐ ω ∂P, ∀ k : ℕ, ω ∉ D (((k : ℝ) + 1)⁻¹) := ae_all_iff.mpr fun k ↦ by
    rw [ae_iff]; simp only [not_not]; exact hD_null (by positivity)
  filter_upwards [hae_not] with ω hω
  obtain ⟨L, hL⟩ := tendsto_eval_atTop_of_isCadlag_monotone (g := fun s ↦ X s ω) (hX.isCadlag ω)
    (fun _ ↦ ENNReal.toReal_nonneg) (hσ_mono ω) (hσ_lim ω)
  have hL_eq : L = X (σ_star ω) ω := by
    refine dist_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg)
    rw [zero_add]; obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have hnotD := hω k
    simp only [D, mem_iUnion, mem_iInter, mem_ofPred_eq, not_exists, not_forall, not_lt] at hnotD
    have hnorm_le_k : ‖X (σ_star ω) ω - L‖ ≤ ((k : ℝ) + 1)⁻¹ := by
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      obtain ⟨N, hN⟩ := eventually_atTop.mp (((tendsto_const_nhds.sub hL).norm).eventually
        (eventually_gt_nhds (sub_lt_self _ hη)))
      obtain ⟨n, hnN, _⟩ := hnotD N; linarith [hN n hnN]
    rw [dist_eq_norm, norm_sub_rev]; linarith [show ((k : ℝ) + 1)⁻¹ < ε by simpa [one_div] using hk]
  rwa [hL_eq] at hL

/-- **Quasi-left-continuity along concentric balls**: for a càdlàg Lévy process starting inside
$B(0, r)$ ($\|x\| < r$) and any nondecreasing sequence $\rho_n \in (\|x\|, r)$ converging to $r$,
the open-ball exit time $\tau_r^x$ equals $\sup_{n \in \mathbb{N}} \tau_{\rho_n}^{\mathrm{cl}, x}$
almost surely. -/
theorem ae_openBallExitTime_eq_iSup_closedBallExitTime {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X)
    {r : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hxr : ‖x‖ < r)
    {ρ : ℕ → ℝ} (hρ_gt : ∀ n, ‖x‖ < ρ n) (hρ_lt : ∀ n, ρ n < r)
    (hρ_mono : Monotone ρ) (hρ_lim : Tendsto ρ atTop (𝓝 r)) :
    ∀ᵐ ω ∂P, openBallExitTime r X x ω = ⨆ n : ℕ, closedBallExitTime (ρ n) X x ω := by
  have hr : 0 < r := (norm_nonneg x).trans_lt hxr
  let τ_star : Ω → ℝ≥0∞ := fun ω ↦ ⨆ n : ℕ, closedBallExitTime (ρ n) X x ω
  have hM_bound (M : ℕ) : ∀ᵐ ω ∂P,
      τ_star ω < ENNReal.ofReal ((M : ℝ) + 1) → openBallExitTime r X x ω ≤ τ_star ω := by
    let T : ℝ := (M : ℝ) + 1
    have hT : 0 < T := by dsimp only [T]; positivity
    filter_upwards [ae_tendsto_eval_min_closedBallExitTime hX hT hρ_gt hρ_mono] with ω hlim hlt_T
    set σ : ℕ → ℝ := fun n ↦ (min (ENNReal.ofReal T) (closedBallExitTime (ρ n) X x ω)).toReal
    set σ_star : ℝ := ⨆ n : ℕ, σ n
    have hσ_eq (n : ℕ) : σ n = (closedBallExitTime (ρ n) X x ω).toReal := by
      dsimp only [σ]
      rw [min_eq_right ((le_iSup (fun m ↦ closedBallExitTime (ρ m) X x ω) n).trans_lt hlt_T).le]
    have hfin_star : τ_star ω ≠ ⊤ := (hlt_T.trans ENNReal.ofReal_lt_top).ne
    have hfin_n (n : ℕ) : closedBallExitTime (ρ n) X x ω ≠ ⊤ :=
      ((le_iSup (fun m ↦ closedBallExitTime (ρ m) X x ω) n).trans_lt
        (hlt_T.trans ENNReal.ofReal_lt_top)).ne
    have hσ_star_eq : σ_star = (τ_star ω).toReal :=
      tendsto_nhds_unique (tendsto_atTop_ciSup (f := σ) (fun m n hmn ↦ by
        rw [hσ_eq m, hσ_eq n]
        exact ENNReal.toReal_mono (hfin_n n) (closedBallExitTime_mono (hρ_mono hmn) X x ω))
        ⟨(τ_star ω).toReal, by
          rintro _ ⟨n, rfl⟩; rw [hσ_eq n]
          exact ENNReal.toReal_mono hfin_star (le_iSup (fun m ↦ closedBallExitTime (ρ m) X x ω) n)⟩)
        (((ENNReal.continuousAt_toReal hfin_star).tendsto.comp
          (tendsto_atTop_iSup fun _ _ hmn ↦ closedBallExitTime_mono (hρ_mono hmn) X x ω)).congr
          fun n ↦ (hσ_eq n).symm)
    have hr_le : r ≤ ‖x + X σ_star ω‖ := le_of_tendsto_of_tendsto hρ_lim
      (((continuous_norm.comp (continuous_const_add x)).tendsto _).comp hlim)
      (.of_forall fun n ↦ by
        change ρ n ≤ ‖x + X (σ n) ω‖; rw [hσ_eq n]
        exact le_norm_eval_closedBallExitTime hX (hfin_n n))
    have hσ_star_pos : 0 < σ_star := by
      obtain ⟨δ₀, hδ₀, hc0⟩ := Metric.continuousWithinAt_iff.mp
        ((continuous_norm.comp (continuous_const_add x)).continuousAt.comp_continuousWithinAt
          (continuousWithinAt_Ici_of_isCadlag (g := fun t ↦ X t ω) (hX.isCadlag ω) le_rfl))
        (ρ 0 - ‖x‖) (sub_pos.mpr (hρ_gt 0))
      have hle_ex : ENNReal.ofReal δ₀ ≤ closedBallExitTime (ρ 0) X x ω := by
        rw [closedBallExitTime_apply]; refine le_sInf ?_
        rintro _ ⟨t, ⟨ht0, _⟩, rfl⟩; refine ENNReal.ofReal_le_ofReal ?_
        by_contra hlt_δ; push Not at hlt_δ
        have hd := hc0 ht0.le (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact hlt_δ)
        dsimp only [Function.comp_apply] at hd
        rw [hX.zero_apply ω, add_zero, Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
      refine hδ₀.trans_le ?_; rw [hσ_star_eq]
      exact (ENNReal.toReal_mono hfin_star
        (hle_ex.trans (le_iSup (fun m ↦ closedBallExitTime (ρ m) X x ω) 0))).trans_eq'
        (ENNReal.toReal_ofReal hδ₀.le)
    rw [openBallExitTime_apply]
    exact (sInf_le (mem_image_of_mem ENNReal.ofReal
      (show σ_star ∈ {t : ℝ | 0 < t ∧ r ≤ ‖x + X t ω‖} from ⟨hσ_star_pos, hr_le⟩))).trans_eq
      (hσ_star_eq ▸ ENNReal.ofReal_toReal hfin_star)
  filter_upwards [ae_all_iff.mpr hM_bound] with ω hω
  refine le_antisymm ?_ (iSup_le fun n ↦ closedBallExitTime_le_openBallExitTime (hρ_lt n) X x ω)
  rcases eq_or_ne (τ_star ω) ⊤ with htop | hfin
  · dsimp only [τ_star] at htop ⊢; rw [htop]; exact le_top
  · obtain ⟨M, hM⟩ := exists_nat_gt (τ_star ω).toReal
    refine hω M ?_; rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)

private lemma exists_interior_radii_tendsto {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hxr : ‖x‖ < r) :
    ∃ ρ : ℕ → ℝ, (∀ n, ‖x‖ < ρ n) ∧ (∀ n, ρ n < r) ∧ Monotone ρ ∧ Tendsto ρ atTop (𝓝 r) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨fun n ↦ ‖x‖ + (r - ‖x‖) * (1 - ((n : ℝ) + 2)⁻¹),
    fun n ↦ ?_, fun n ↦ ?_, fun m n hmn ↦ ?_, ?_⟩
  · have : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    nlinarith [sub_pos.mpr hxr]
  · have : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    nlinarith [sub_pos.mpr hxr]
  · have : ((n : ℝ) + 2)⁻¹ ≤ ((m : ℝ) + 2)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
    nlinarith [sub_pos.mpr hxr]
  · simpa only [sub_zero, mul_one, add_sub_cancel] using (tendsto_const_nhds.add
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)) :
      Tendsto (fun n : ℕ ↦ ‖x‖ + (r - ‖x‖) * (1 - ((n : ℝ) + 2)⁻¹)) atTop
        (𝓝 (‖x‖ + (r - ‖x‖) * (1 - 0))))

/-- Almost-everywhere measurability of `openBallExitTime r X x` for any reflection-symmetric
càdlàg Lévy process `X` and `r > 0`. -/
theorem aemeasurable_openBallExitTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X)
    (hsym : ∀ t : ℝ, 0 ≤ t → P.map (fun ω ↦ -X t ω) = P.map (X t))
    {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin d)) :
    AEMeasurable (openBallExitTime r X x) P := by
  by_cases hxr : ‖x‖ < r
  · obtain ⟨ρ, hρ_gt, hρ_lt, hρ_mono, hρ_lim⟩ := exists_interior_radii_tendsto hxr
    exact (Measurable.iSup fun n ↦ measurable_closedBallExitTime hX (ρ n) x).aemeasurable.congr
      (Filter.EventuallyEq.symm
        (ae_openBallExitTime_eq_iSup_closedBallExitTime hX hxr hρ_gt hρ_lt hρ_mono hρ_lim))
  · exact measurable_const.aemeasurable.congr
      (Filter.EventuallyEq.symm (ae_openBallExitTime_eq_zero_of_le_norm hX hsym hr (not_lt.mp hxr)))

private lemma map_neg_eq_of_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X) {τ : LevyTriplet d}
    (hdrift : τ.drift = 0) (hcov : τ.cov = 0) (hsym : τ.levyMeasure.map Neg.neg = τ.levyMeasure)
    (hlaw : ∀ s : ℝ≥0, P.map (X s) = levyKhintchineSemigroup τ s) (t : ℝ) (ht : 0 ≤ t) :
    P.map (fun ω ↦ -X t ω) = P.map (X t) :=
  (Measure.map_map (g := Neg.neg) (f := fun ω ↦ X ((⟨t, ht⟩ : ℝ≥0) : ℝ) ω) measurable_neg
    (hX.measurable_eval ht)).symm.trans ((congrArg (Measure.map Neg.neg) (hlaw ⟨t, ht⟩)).trans
      ((map_neg_levyKhintchineSemigroup hdrift hcov hsym ⟨t, ht⟩).trans (hlaw ⟨t, ht⟩).symm))

private lemma lintegral_openBallExitTime_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X) {τ : LevyTriplet d}
    (hdrift : τ.drift = 0) (hcov : τ.cov = 0) (hsym : τ.levyMeasure.map Neg.neg = τ.levyMeasure)
    (hlaw : ∀ s : ℝ≥0, P.map (X s) = levyKhintchineSemigroup τ s)
    {r M c : ℝ} (hr : 0 < r) (hc : 0 < c) (x : EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_uc : UniformContinuous f) (hM : ∀ y, |f y| ≤ M)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_c2 : ContDiffOn ℝ 2 f (Metric.ball 0 r))
    (hgen : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      symJumpGenerator τ.levyMeasure f y = -c) :
    ∫⁻ ω, openBallExitTime r X x ω ∂P ≤ ENNReal.ofReal (f x / c) := by
  by_cases hxr : ‖x‖ < r
  · obtain ⟨ρ, hρ_gt, hρ_lt, hρ_mono, hρ_lim⟩ := exists_interior_radii_tendsto hxr
    exact (lintegral_congr_ae (ae_openBallExitTime_eq_iSup_closedBallExitTime hX hxr hρ_gt hρ_lt
      hρ_mono hρ_lim)).trans_le ((lintegral_iSup (fun n ↦ measurable_closedBallExitTime hX (ρ n) x)
        (fun _ _ hmn ω ↦ closedBallExitTime_mono (hρ_mono hmn) X x ω)).trans_le (iSup_le fun n ↦
        lintegral_closedBallExitTime_le hX hdrift hcov hsym hlaw hc (hρ_lt n) (hρ_gt n).le hf_uc
          hM hf_nn hf_c2 (fun y hy ↦ hgen y (Metric.closedBall_subset_ball (hρ_lt n) hy))))
  · rw [lintegral_congr_ae (ae_openBallExitTime_eq_zero_of_le_norm hX
      (map_neg_eq_of_law hX hdrift hcov hsym hlaw) hr (not_lt.mp hxr)), lintegral_zero]
    exact bot_le

/-- **Almost-sure finiteness of open-ball exit time**: if $f$ solves
$\mathcal{L}_\nu^{\mathrm{sym}} f = -c$ ($c > 0$) on $B(0, r)$ with $f \ge 0$ and $f = 0$ outside
$B(0, r)$, then $\tau_r^x < \infty$ almost surely. -/
theorem ae_openBallExitTime_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X) {τ : LevyTriplet d}
    (hdrift : τ.drift = 0) (hcov : τ.cov = 0) (hsym : τ.levyMeasure.map Neg.neg = τ.levyMeasure)
    (hlaw : ∀ s : ℝ≥0, P.map (X s) = levyKhintchineSemigroup τ s)
    {r M c : ℝ} (hr : 0 < r) (hc : 0 < c) (x : EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_uc : UniformContinuous f) (hM : ∀ y, |f y| ≤ M)
    (hf_nn : ∀ y, 0 ≤ f y) (_hf_ext : ∀ z, r ≤ ‖z‖ → f z = 0)
    (hf_c2 : ContDiffOn ℝ 2 f (Metric.ball 0 r))
    (hgen : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      symJumpGenerator τ.levyMeasure f y = -c) : ∀ᵐ ω ∂P, openBallExitTime r X x ω < ⊤ :=
  ae_lt_top' (aemeasurable_openBallExitTime hX (map_neg_eq_of_law hX hdrift hcov hsym hlaw) hr x)
    ((lintegral_openBallExitTime_le hX hdrift hcov hsym hlaw hr hc x hf_uc hM hf_nn hf_c2
      hgen).trans_lt ENNReal.ofReal_lt_top).ne

/-- **Integrability of the real-valued open-ball exit time**: under the open-ball Poisson
hypotheses, $\omega \mapsto (\tau_r^x(\omega)).\mathrm{toReal}$ is $P$-integrable. -/
theorem integrable_toReal_openBallExitTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X) {τ : LevyTriplet d}
    (hdrift : τ.drift = 0) (hcov : τ.cov = 0) (hsym : τ.levyMeasure.map Neg.neg = τ.levyMeasure)
    (hlaw : ∀ s : ℝ≥0, P.map (X s) = levyKhintchineSemigroup τ s)
    {r M c : ℝ} (hr : 0 < r) (hc : 0 < c) (x : EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_uc : UniformContinuous f) (hM : ∀ y, |f y| ≤ M)
    (hf_nn : ∀ y, 0 ≤ f y) (_hf_ext : ∀ z, r ≤ ‖z‖ → f z = 0)
    (hf_c2 : ContDiffOn ℝ 2 f (Metric.ball 0 r))
    (hgen : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      symJumpGenerator τ.levyMeasure f y = -c) :
    Integrable (fun ω ↦ (openBallExitTime r X x ω).toReal) P :=
  integrable_toReal_of_lintegral_ne_top
    (aemeasurable_openBallExitTime hX (map_neg_eq_of_law hX hdrift hcov hsym hlaw) hr x)
    ((lintegral_openBallExitTime_le hX hdrift hcov hsym hlaw hr hc x hf_uc hM hf_nn hf_c2
      hgen).trans_lt ENNReal.ofReal_lt_top).ne

/-- **Open-ball mean exit time Dynkin identity**: if $f$ is uniformly continuous, nonnegative,
bounded, $C^2$ on $B(0, r)$, vanishes on $\{\|z\| \ge r\}$, and satisfies
$\mathcal{L}_\nu^{\mathrm{sym}} f = -c$ ($c > 0$) on $B(0, r)$, then
$\mathbb{E}[\tau_r^x] = f(x) / c$ for every $x \in \mathbb{R}^d$. -/
theorem integral_toReal_openBallExitTime_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X) {τ : LevyTriplet d}
    (hdrift : τ.drift = 0) (hcov : τ.cov = 0) (hsym : τ.levyMeasure.map Neg.neg = τ.levyMeasure)
    (hlaw : ∀ s : ℝ≥0, P.map (X s) = levyKhintchineSemigroup τ s)
    {r M c : ℝ} (hr : 0 < r) (hc : 0 < c) (x : EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_uc : UniformContinuous f) (hM : ∀ y, |f y| ≤ M)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_ext : ∀ z, r ≤ ‖z‖ → f z = 0)
    (hf_c2 : ContDiffOn ℝ 2 f (Metric.ball 0 r))
    (hgen : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      symJumpGenerator τ.levyMeasure f y = -c) :
    ∫ ω, (openBallExitTime r X x ω).toReal ∂P = f x / c := by
  have hlint_le := lintegral_openBallExitTime_le hX hdrift hcov hsym hlaw hr hc x hf_uc hM hf_nn
    hf_c2 hgen
  have hlint_eq : ENNReal.ofReal (∫ ω, (openBallExitTime r X x ω).toReal ∂P) =
      ∫⁻ ω, openBallExitTime r X x ω ∂P :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_toReal_openBallExitTime hX hdrift hcov hsym
      hlaw hr hc x hf_uc hM hf_nn hf_ext hf_c2 hgen)
      (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)).trans
      (lintegral_congr_ae ((ae_openBallExitTime_lt_top hX hdrift hcov hsym hlaw hr hc x hf_uc hM
        hf_nn hf_ext hf_c2 hgen).mono fun ω hlt ↦ ENNReal.ofReal_toReal hlt.ne))
  refine le_antisymm ((ENNReal.ofReal_le_ofReal_iff (div_nonneg (hf_nn x) hc.le)).mp
    (hlint_eq.trans_le hlint_le)) ?_
  by_cases hxr : ‖x‖ < r
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp hf_uc (ε * c) (mul_pos hε hc)
    let ρ' : ℝ := max ((‖x‖ + r) / 2) (r - δ / 2)
    have hxρ' : ‖x‖ < ρ' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hρ'r : ρ' < r := max_lt (by linarith) (by linarith)
    have hB : ∀ z, ρ' ≤ ‖z‖ → f z ≤ ε * c := fun z hz ↦ by
      by_cases hzr : r ≤ ‖z‖
      · rw [hf_ext z hzr]; positivity
      · push Not at hzr
        have hzn : 0 < ‖z‖ := ((norm_nonneg x).trans_lt hxρ').trans_le hz
        have hwn : r ≤ ‖(r / ‖z‖) • z‖ := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hzn.le), div_mul_cancel₀ _ hzn.ne']
        have hd := huc (by
          rw [dist_eq_norm, show z - (r / ‖z‖) • z = (1 - r / ‖z‖) • z by rw [sub_smul, one_smul],
            norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr ((one_le_div hzn).mpr hzr.le)),
            neg_sub, sub_mul, div_mul_cancel₀ _ hzn.ne', one_mul]
          linarith [le_max_right ((‖x‖ + r) / 2) (r - δ / 2)])
        rw [hf_ext _ hwn, Real.dist_eq, sub_zero] at hd; exact (le_abs_self (f z)).trans hd.le
    have hlow := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)).mp
      ((le_lintegral_closedBallExitTime hX hdrift hcov hsym hlaw hc hρ'r hxρ'.le hf_uc hM hf_nn
        hf_c2 (fun y hy ↦ hgen y (Metric.closedBall_subset_ball hρ'r hy)) hB).trans
        ((lintegral_mono fun ω ↦ closedBallExitTime_le_openBallExitTime hρ'r X x ω).trans_eq
          hlint_eq.symm))
    rw [sub_div, mul_div_cancel_right₀ _ hc.ne'] at hlow; linarith
  · rw [hf_ext x (not_lt.mp hxr), zero_div]; exact integral_nonneg fun _ ↦ ENNReal.toReal_nonneg

end QuasiLeftContinuityAndDynkin

end ProbabilityTheory
