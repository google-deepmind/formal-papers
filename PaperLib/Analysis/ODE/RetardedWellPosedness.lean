module
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.Gronwall.Integrable
/-!
# Well-Posedness, Driver Bounds, and Time-Clamping for Nonautonomous Retarded Equations
Well-posedness, Grönwall stability, Driver bounds, and time-clamping for `y'(t) = F (t, y_t)` on
Banach spaces `E` over `C(Set.Icc (-τ) 0, E)` (`τ ≥ 0`).

## Main declarations
* `ODE.historySlice`, `ODE.constHistory`, `ODE.constHistoryCLM`, `ODE.IsNonautRetardedSolOn`,
  `ODE.IsLocalNonautRetardedSol`, `ODE.IsGlobalNonautRetardedSol`, `ODE.IsAllTimeNonautRetardedSol`.
* `ODE.IsCompactLipschitzSnd`, `ODE.exists_local_sol_of_isCompactLipschitzSnd`,
  `ODE.IsWeaklyNonlinearWith`, `ODE.IsWeaklyNonlinear`, `ODE.nonautRetardedSol`,
  `ODE.timeClampField`.
* `ODE.isWeaklyNonlinear_neg_eval_zero`, `ODE.not_isWeaklyNonlinear_sq_eval_zero`.

## References

* Christian Kuehn, Sara-Viola Kuntz, *The Influence of the Memory Capacity of Neural DDEs on the
  Universal Approximation Property*, arXiv:2505.07244 (2025) (source licensed under CC BY 4.0).
-/
public section
open Filter Function MeasureTheory Metric Real Set intervalIntegral
open scoped ContDiff NNReal Topology
namespace ODE
local notation "H[" τ ", " E "]" => C(Icc (-τ) 0, E)
private abbrev zIcc {τ : ℝ} (hτ : 0 ≤ τ) : Icc (-τ) 0 := ⟨0, neg_nonpos.mpr hτ, le_rfl⟩

private lemma nhdsWithin_Ici_sub_Icc {a b r : ℝ} (hr : r < b) : Icc a b ∈ 𝓝[Ici a] r :=
  mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hr, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩
section HistoryLemmas
variable {E : Type*} [NormedAddCommGroup E]
/-- History slice `y_t ∈ C(Icc (-τ) 0, E)` sending `s ∈ [-τ, 0]` to `y (t + s)` when
continuous. -/
@[expose] noncomputable def historySlice (τ : ℝ) (y : ℝ → E) (t : ℝ) : H[τ, E] :=
  @dite _ (ContinuousOn y (Icc (t - τ) t)) (Classical.propDecidable _)
    (fun hy ↦ ⟨fun s ↦ y (t + s.val), hy.comp_continuous
      (continuous_const.add continuous_subtypeVal)
      fun s ↦ ⟨by linarith [s.property.1], by linarith [s.property.2]⟩⟩)
    (fun _ ↦ 0)
end HistoryLemmas
local notation "sl" => historySlice
section HistoryAPI
variable {E : Type*} [NormedAddCommGroup E] {τ a b t C : ℝ} {y z : ℝ → E}
theorem historySlice_def (τ : ℝ) (y : ℝ → E) (t : ℝ) :
    historySlice τ y t = @dite _ (ContinuousOn y (Icc (t - τ) t)) (Classical.propDecidable _)
      (fun hy ↦ ⟨fun s ↦ y (t + s.val), hy.comp_continuous
        (continuous_const.add continuous_subtypeVal)
        fun s ↦ ⟨by linarith [s.property.1], by linarith [s.property.2]⟩⟩)
      (fun _ ↦ 0) := rfl

@[simp, grind =] theorem historySlice_apply_of_continuousOn
    (hy : ContinuousOn y (Icc (t - τ) t)) (s : Icc (-τ) 0) :
    historySlice τ y t s = y (t + s.val) := by simp [historySlice, hy]

@[grind =] theorem historySlice_apply_of_continuous (hy : Continuous y) (s : Icc (-τ) 0) :
    historySlice τ y t s = y (t + s.val) := historySlice_apply_of_continuousOn hy.continuousOn s

private lemma hslice_congr (h : EqOn y z (Icc (t - τ) t)) : sl τ y t = sl τ z t := by
  have hiff : ContinuousOn y (Icc (t - τ) t) ↔ ContinuousOn z (Icc (t - τ) t) :=
    ⟨fun hy ↦ hy.congr h.symm, fun hz ↦ hz.congr h⟩
  exact (Classical.em (ContinuousOn y (Icc (t - τ) t))).elim
    (fun hy ↦ by
      ext s
      rw [historySlice_apply_of_continuousOn hy, historySlice_apply_of_continuousOn (hiff.1 hy)]
      exact h ⟨by linarith [s.property.1], by linarith [s.property.2]⟩)
    (fun hy ↦ by simp [historySlice, hy, mt hiff.2 hy])

theorem historySlice_add_of_continuousOn (hy : ContinuousOn y (Icc (t - τ) t))
    (hz : ContinuousOn z (Icc (t - τ) t)) :
    historySlice τ (y + z) t = historySlice τ y t + historySlice τ z t :=
  ContinuousMap.ext fun s ↦ by simp [historySlice_apply_of_continuousOn (hy.add hz), hy, hz]

theorem historySlice_sub_of_continuousOn (hy : ContinuousOn y (Icc (t - τ) t))
    (hz : ContinuousOn z (Icc (t - τ) t)) :
    historySlice τ (y - z) t = historySlice τ y t - historySlice τ z t :=
  ContinuousMap.ext fun s ↦ by simp [historySlice_apply_of_continuousOn (hy.sub hz), hy, hz]

theorem historySlice_smul_of_continuousOn {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] (c : 𝕜) (hy : ContinuousOn y (Icc (t - τ) t)) :
    historySlice τ (c • y) t = c • historySlice τ y t :=
  ContinuousMap.ext fun s ↦ by simp [historySlice_apply_of_continuousOn (hy.const_smul c), hy]

theorem norm_le_norm_historySlice (hτ : 0 ≤ τ) (hy : ContinuousOn y (Icc (t - τ) t)) :
    ‖y t‖ ≤ ‖historySlice τ y t‖ := by
  simpa [historySlice_apply_of_continuousOn hy] using
    (sl τ y t).norm_coe_le_norm ⟨0, neg_nonpos.mpr hτ, le_rfl⟩

theorem norm_historySlice_le_of_continuousOn (hC : 0 ≤ C)
    (hy : ContinuousOn y (Icc (t - τ) t)) (h : ∀ r ∈ Icc (t - τ) t, ‖y r‖ ≤ C) :
    ‖historySlice τ y t‖ ≤ C :=
  (ContinuousMap.norm_le _ hC).mpr fun s ↦ by
    rw [historySlice_apply_of_continuousOn hy]
    exact h _ ⟨by linarith [s.property.1], by linarith [s.property.2]⟩

theorem continuousOn_historySlice (hy : ContinuousOn y (Icc (a - τ) b)) :
    ContinuousOn (historySlice τ y) (Icc a b) := by
  rw [Metric.continuousOn_iff]; intro r hr ε hε
  obtain ⟨δ, hδ, huc⟩ := uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hy) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun r' hr' hd ↦ ?_⟩
  have hyq {q} (hq : q ∈ Icc a b) : ContinuousOn y (Icc (q - τ) q) :=
    hy.mono (Icc_subset_Icc (by linarith [hq.1]) hq.2)
  rw [dist_eq_norm]
  refine ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun s ↦ ?_).trans_lt
    (half_lt_self hε)
  simp only [sub_apply, historySlice_apply_of_continuousOn (hyq hr),
    historySlice_apply_of_continuousOn (hyq hr'), ← dist_eq_norm]
  exact (huc _ ⟨by linarith [hr'.1, s.property.1], by linarith [hr'.2, s.property.2]⟩ _
    ⟨by linarith [hr.1, s.property.1], by linarith [hr.2, s.property.2]⟩
    (by simpa [dist_eq] using hd)).le

theorem continuousOn_historySlice_Ici (hy : ContinuousOn y (Ici (a - τ))) :
    ContinuousOn (historySlice τ y) (Ici a) := fun r (hr : a ≤ r) ↦
  ((continuousOn_historySlice (hy.mono (Icc_subset_Ici_self : Icc (a - τ) (r + 1) ⊆ _))) r
    ⟨hr, by linarith⟩).mono_of_mem_nhdsWithin (nhdsWithin_Ici_sub_Icc (lt_add_one r))

theorem continuous_historySlice (hy : Continuous y) : Continuous (historySlice τ y) :=
  continuous_iff_continuousAt.mpr fun r ↦ (continuousOn_historySlice (a := r - 1) (b := r + 1)
    hy.continuousOn).continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- Constant history `c_{y₀} ∈ C(Icc (-τ) 0, E)` taking value `y₀` across `[-τ, 0]`. -/
@[expose] def constHistory (τ : ℝ) (y₀ : E) : H[τ, E] := .const (Icc (-τ) 0) y₀

theorem constHistory_def (τ : ℝ) (y₀ : E) :
    constHistory τ y₀ = .const (Icc (-τ) 0) y₀ := rfl

@[simp, grind =] theorem constHistory_apply (τ : ℝ) (y₀ : E) (s : Icc (-τ) 0) :
    constHistory τ y₀ s = y₀ := rfl

theorem norm_constHistory (hτ : 0 ≤ τ) (y₀ : E) : ‖constHistory τ y₀‖ = ‖y₀‖ :=
  le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg y₀)).mpr fun _ ↦ le_rfl)
    ((constHistory τ y₀).norm_coe_le_norm ⟨0, neg_nonpos.mpr hτ, le_rfl⟩)

theorem norm_constHistory_sub (hτ : 0 ≤ τ) (x y : E) :
    ‖constHistory τ x - constHistory τ y‖ = ‖x - y‖ := by
  rw [show constHistory τ x - constHistory τ y = constHistory τ (x - y) by ext; rfl,
    norm_constHistory hτ]
variable [NormedSpace ℝ E]
/-- Bounded `ℝ`-linear embedding sending `y₀ : E` to `ODE.constHistory τ y₀`. -/
@[expose] def constHistoryCLM (τ : ℝ) : E →L[ℝ] H[τ, E] := .const ℝ (Icc (-τ) 0)

theorem constHistoryCLM_def (τ : ℝ) :
    (constHistoryCLM τ : E →L[ℝ] H[τ, E]) = .const ℝ (Icc (-τ) 0) := rfl

@[simp, grind =] theorem constHistoryCLM_apply (τ : ℝ) (y₀ : E) :
    constHistoryCLM τ y₀ = constHistory τ y₀ := rfl

theorem contDiff_constHistory {n : ℕ∞ω} (τ : ℝ) :
    ContDiff ℝ n (constHistory τ : E → H[τ, E]) :=
  (constHistoryCLM τ : E →L[ℝ] H[τ, E]).contDiff
end HistoryAPI
section PredDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (τ : ℝ) (F : ℝ × H[τ, E] → E) (Ω : Set (ℝ × H[τ, E]))
  (t₀ b c : ℝ) (u : H[τ, E]) (y : ℝ → E)
/-- Finite-horizon solution on `[t₀ - τ, b]` of `y'(t) = F (t, historySlice τ y t)`. -/
@[expose] def IsNonautRetardedSolOn : Prop :=
  0 ≤ τ ∧ t₀ ≤ b ∧ ContinuousOn y (Icc (t₀ - τ) b) ∧
    (∀ s : Icc (-τ) 0, y (t₀ + s.val) = u s) ∧
    ∀ t ∈ Icc t₀ b, HasDerivWithinAt y (F (t, sl τ y t)) (Icc t₀ b) t

@[grind =] theorem isNonautRetardedSolOn_iff :
    IsNonautRetardedSolOn τ F t₀ b u y ↔
      0 ≤ τ ∧ t₀ ≤ b ∧ ContinuousOn y (Icc (t₀ - τ) b) ∧
        (∀ s : Icc (-τ) 0, y (t₀ + s.val) = u s) ∧
        ∀ t ∈ Icc t₀ b, HasDerivWithinAt y (F (t, sl τ y t)) (Icc t₀ b) t := Iff.rfl

/-- Local solution in `Ω` on `[t₀ - τ, t₀ + c)` (`0 < c`) of
`y'(t) = F (t, historySlice τ y t)`. -/
@[expose] def IsLocalNonautRetardedSol : Prop :=
  0 ≤ τ ∧ 0 < c ∧ ContinuousOn y (Ico (t₀ - τ) (t₀ + c)) ∧
    (∀ s : Icc (-τ) 0, y (t₀ + s.val) = u s) ∧
    (∀ t ∈ Ico t₀ (t₀ + c), (t, sl τ y t) ∈ Ω) ∧
    ∀ t ∈ Ico t₀ (t₀ + c), HasDerivWithinAt y (F (t, sl τ y t)) (Ici t₀) t

@[grind =] theorem isLocalNonautRetardedSol_iff :
    IsLocalNonautRetardedSol τ F Ω t₀ c u y ↔
      0 ≤ τ ∧ 0 < c ∧ ContinuousOn y (Ico (t₀ - τ) (t₀ + c)) ∧
        (∀ s : Icc (-τ) 0, y (t₀ + s.val) = u s) ∧
        (∀ t ∈ Ico t₀ (t₀ + c), (t, sl τ y t) ∈ Ω) ∧
        ∀ t ∈ Ico t₀ (t₀ + c), HasDerivWithinAt y (F (t, sl τ y t)) (Ici t₀) t := Iff.rfl

/-- Forward-global solution on `[t₀ - τ, ∞)` of `y'(t) = F (t, historySlice τ y t)`. -/
@[expose] def IsGlobalNonautRetardedSol : Prop :=
  0 ≤ τ ∧ ContinuousOn y (Ici (t₀ - τ)) ∧ (∀ s : Icc (-τ) 0, y (t₀ + s.val) = u s) ∧
    ∀ t ∈ Ici t₀, HasDerivWithinAt y (F (t, sl τ y t)) (Ici t₀) t

@[grind =] theorem isGlobalNonautRetardedSol_iff :
    IsGlobalNonautRetardedSol τ F t₀ u y ↔
      0 ≤ τ ∧ ContinuousOn y (Ici (t₀ - τ)) ∧
        (∀ s : Icc (-τ) 0, y (t₀ + s.val) = u s) ∧
        ∀ t ∈ Ici t₀, HasDerivWithinAt y (F (t, sl τ y t)) (Ici t₀) t := Iff.rfl

/-- All-time solution on `ℝ` of `y'(t) = F (t, historySlice τ y t)`. -/
@[expose] def IsAllTimeNonautRetardedSol : Prop :=
  0 ≤ τ ∧ Continuous y ∧ ∀ t : ℝ, HasDerivAt y (F (t, sl τ y t)) t

@[grind =] theorem isAllTimeNonautRetardedSol_iff :
    IsAllTimeNonautRetardedSol τ F y ↔
      0 ≤ τ ∧ Continuous y ∧ ∀ t : ℝ, HasDerivAt y (F (t, sl τ y t)) t := Iff.rfl
end PredDefs
local notation "Sol" => IsNonautRetardedSolOn
local notation "LSol" => IsLocalNonautRetardedSol
local notation "GSol" => IsGlobalNonautRetardedSol
local notation "ASol" => IsAllTimeNonautRetardedSol
section SolLemmas
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {τ t₀ b b' c c' t : ℝ}
  {F : ℝ × H[τ, E] → E} {Ω Ω₁ Ω₂ : Set (ℝ × H[τ, E])}
  {u : H[τ, E]} {y z : ℝ → E}
theorem IsNonautRetardedSolOn.nonneg_delay (hy : Sol τ F t₀ b u y) : 0 ≤ τ := hy.1

theorem IsNonautRetardedSolOn.le (hy : Sol τ F t₀ b u y) : t₀ ≤ b := hy.2.1

theorem IsNonautRetardedSolOn.continuousOn (hy : Sol τ F t₀ b u y) :
    ContinuousOn y (Icc (t₀ - τ) b) := hy.2.2.1

theorem IsNonautRetardedSolOn.init_apply (hy : Sol τ F t₀ b u y) (s : Icc (-τ) 0) :
    y (t₀ + s.val) = u s := hy.2.2.2.1 s

theorem IsNonautRetardedSolOn.hasDerivWithinAt (hy : Sol τ F t₀ b u y) (ht : t ∈ Icc t₀ b) :
    HasDerivWithinAt y (F (t, sl τ y t)) (Icc t₀ b) t := hy.2.2.2.2 t ht

theorem IsNonautRetardedSolOn.hasDerivAt (hy : Sol τ F t₀ b u y) (ht : t ∈ Ioo t₀ b) :
    HasDerivAt y (F (t, sl τ y t)) t :=
  (hy.hasDerivWithinAt (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem IsNonautRetardedSolOn.apply_init (hy : Sol τ F t₀ b u y) :
    y t₀ = u ⟨0, neg_nonpos.mpr hy.1, le_rfl⟩ := by simpa using hy.init_apply (zIcc hy.1)

theorem IsNonautRetardedSolOn.historySlice_init (hy : Sol τ F t₀ b u y) : sl τ y t₀ = u :=
  ContinuousMap.ext fun s ↦
    (historySlice_apply_of_continuousOn (hy.continuousOn.mono (Icc_subset_Icc_right hy.le)) s).trans
      (hy.init_apply s)

theorem IsNonautRetardedSolOn.mono (hy : Sol τ F t₀ b u y) (ht₀ : t₀ ≤ b')
    (hb' : b' ≤ b) : Sol τ F t₀ b' u y :=
  ⟨hy.1, ht₀, hy.continuousOn.mono (Icc_subset_Icc_right hb'), hy.init_apply,
    fun _ hr ↦ (hy.hasDerivWithinAt ⟨hr.1, hr.2.trans hb'⟩).mono (Icc_subset_Icc_right hb')⟩

private lemma IsNonautRetardedSolOn.comp_cont (hy : Sol τ F t₀ b u y) {G : ℝ × H[τ, E] → E}
    (hGc : ContinuousOn G Ω) (hyΩ : ∀ s ∈ Icc t₀ b, (s, sl τ y s) ∈ Ω) :
    ContinuousOn (fun s ↦ G (s, sl τ y s)) (Icc t₀ b) :=
  hGc.comp (continuousOn_id.prodMk (continuousOn_historySlice hy.continuousOn)) hyΩ

private lemma IsNonautRetardedSolOn.congr (hy : Sol τ F t₀ b u y)
    (heq : EqOn y z (Icc (t₀ - τ) b)) : Sol τ F t₀ b u z :=
  ⟨hy.1, hy.le, hy.continuousOn.congr heq.symm,
    fun s ↦ by
      rw [← heq ⟨by linarith [s.property.1], by linarith [s.property.2, hy.le]⟩]
      exact hy.init_apply s,
    fun r hr ↦ by
      rw [← hslice_congr (heq.mono (Icc_subset_Icc (by linarith [hr.1]) hr.2))]
      exact (hy.hasDerivWithinAt hr).congr
        (fun _ hq ↦ (heq ⟨by linarith [hy.1, hq.1], hq.2⟩).symm)
        (heq ⟨by linarith [hy.1, hr.1], hr.2⟩).symm⟩

theorem IsNonautRetardedSolOn.glue (hy : Sol τ F t₀ b u y) (hz : Sol τ F b b' (sl τ y b) z) :
    Sol τ F t₀ b' u (fun r ↦ if r ≤ b then y r else z r) := by
  let w (r : ℝ) : E := if r ≤ b then y r else z r
  have hyb :=
    hy.continuousOn.mono (Icc_subset_Icc (by linarith [hy.le] : t₀ - τ ≤ b - τ) le_rfl)
  have hwy : EqOn w y (Icc (t₀ - τ) b) := fun r hr ↦ by simp [w, hr.2]
  have hwz : EqOn w z (Icc (b - τ) b') := fun r hr ↦ (Classical.em (r ≤ b)).elim
    (fun hrb ↦ by
      let s : Icc (-τ) 0 := ⟨r - b, by linarith [hr.1], by linarith⟩
      simpa [w, hrb, s, historySlice_apply_of_continuousOn hyb] using (hz.init_apply s).symm)
    (fun hrb ↦ by simp [w, hrb])
  have hy' := hy.congr hwy.symm; have hz' := hz.congr hwz.symm
  refine ⟨hy.1, hy.le.trans hz.le, ?_, hy'.init_apply, fun r hr ↦ ?_⟩
  · rw [← Icc_union_Icc_eq_Icc (by linarith [hy.1, hy.le]) hz.le]
    exact (hy.continuousOn.congr hwy).union_of_isClosed
      ((hz.continuousOn.mono (Icc_subset_Icc_left (by linarith [hy.1]))).congr
        (hwz.mono (Icc_subset_Icc_left (by linarith [hy.1])))) isClosed_Icc isClosed_Icc
  · rcases lt_trichotomy r b with hlt | rfl | hgt
    · exact (hy'.hasDerivWithinAt ⟨hr.1, hlt.le⟩).mono_of_mem_nhdsWithin <| mem_nhdsWithin.mpr
        ⟨Iio b, isOpen_Iio, hlt, fun _ ⟨h1, h2⟩ ↦ ⟨h2.1, h1.le⟩⟩
    · rw [← Icc_union_Icc_eq_Icc hy.le hz.le]
      exact (hy'.hasDerivWithinAt ⟨hy.le, le_rfl⟩).union
        (hz'.hasDerivWithinAt ⟨le_rfl, hz.le⟩)
    · exact (hz'.hasDerivWithinAt ⟨hgt.le, hr.2⟩).mono_of_mem_nhdsWithin <| mem_nhdsWithin.mpr
        ⟨Ioi b, isOpen_Ioi, hgt, fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.2⟩⟩

theorem isNonautRetardedSolOn_iff_integral [CompleteSpace E] (hτ : 0 ≤ τ) (hab : t₀ ≤ b)
    (hyc : ContinuousOn y (Icc (t₀ - τ) b))
    (hFc : ContinuousOn (fun s ↦ F (s, sl τ y s)) (Icc t₀ b)) :
    Sol τ F t₀ b u y ↔ (∀ s : Icc (-τ) 0, y (t₀ + s.val) = u s) ∧
      ∀ r ∈ Icc t₀ b,
        y r = u ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ + ∫ s in t₀..r, F (s, sl τ y s) := by
  have hFi {r} (hr : r ∈ Icc t₀ b) := (hFc.mono
    (by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2)).intervalIntegrable (μ := volume)
  refine ⟨fun hy ↦ ⟨hy.init_apply, fun r hr ↦ by
      rw [integral_eq_sub_of_hasDerivAt_of_le hr.1
        (hy.continuousOn.mono (Icc_subset_Icc (by linarith [hy.1]) hr.2))
        (fun s hs ↦ hy.hasDerivAt ⟨hs.1, hs.2.trans_le hr.2⟩) (hFi hr), hy.apply_init]
      abel⟩,
    fun ⟨hinit, hint⟩ ↦ ⟨hτ, hab, hyc, hinit, fun r hr ↦ ?_⟩⟩
  let _ : Fact (r ∈ Icc t₀ b) := ⟨hr⟩
  exact ((integral_hasDerivWithinAt_right (hFi hr)
    (hFc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r) (hFc r hr)).const_add _).congr
    (fun q hq ↦ hint q hq) (hint r hr)

theorem IsLocalNonautRetardedSol.mono (hy : LSol τ F Ω₁ t₀ c u y) (hc' : 0 < c')
    (hle : c' ≤ c) (hΩ : Ω₁ ⊆ Ω₂) : LSol τ F Ω₂ t₀ c' u y :=
  ⟨hy.1, hc', hy.2.2.1.mono (Ico_subset_Ico_right (by linarith)), hy.2.2.2.1,
    fun r hr ↦ hΩ (hy.2.2.2.2.1 r ⟨hr.1, by linarith [hr.2]⟩),
    fun r hr ↦ hy.2.2.2.2.2 r ⟨hr.1, by linarith [hr.2]⟩⟩

theorem IsLocalNonautRetardedSol.isNonautRetardedSolOn (hy : LSol τ F Ω t₀ c u y)
    (hb : b ∈ Ico t₀ (t₀ + c)) : Sol τ F t₀ b u y :=
  ⟨hy.1, hb.1, hy.2.2.1.mono (fun _ hr ↦ ⟨hr.1, hr.2.trans_lt hb.2⟩), hy.2.2.2.1,
    fun r hr ↦ (hy.2.2.2.2.2 r ⟨hr.1, hr.2.trans_lt hb.2⟩).mono Icc_subset_Ici_self⟩

theorem IsNonautRetardedSolOn.isLocalNonautRetardedSol (hc : 0 < c)
    (hy : Sol τ F t₀ (t₀ + c) u y)
    (hΩ : ∀ r ∈ Ico t₀ (t₀ + c), (r, sl τ y r) ∈ Ω) : LSol τ F Ω t₀ c u y :=
  ⟨hy.1, hc, hy.continuousOn.mono Ico_subset_Icc_self, hy.init_apply, hΩ,
    fun _ hr ↦ (hy.hasDerivWithinAt (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin
      (nhdsWithin_Ici_sub_Icc hr.2)⟩

theorem IsGlobalNonautRetardedSol.hasDerivAt (hy : GSol τ F t₀ u y) (ht : t₀ < t) :
    HasDerivAt y (F (t, sl τ y t)) t := (hy.2.2.2 t ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem IsGlobalNonautRetardedSol.isNonautRetardedSolOn (hy : GSol τ F t₀ u y)
    (hb : t₀ ≤ b) : Sol τ F t₀ b u y :=
  ⟨hy.1, hb, hy.2.1.mono Icc_subset_Ici_self, hy.2.2.1,
    fun r hr ↦ (hy.2.2.2 r hr.1).mono Icc_subset_Ici_self⟩

theorem isGlobalNonautRetardedSol_iff_forall_Icc :
    IsGlobalNonautRetardedSol τ F t₀ u y ↔
      ∀ b ≥ t₀, IsNonautRetardedSolOn τ F t₀ b u y :=
  ⟨fun hy _ hb ↦ hy.isNonautRetardedSolOn hb, fun hall ↦
    let h0 := hall t₀ le_rfl
    ⟨h0.1,
      fun r hr ↦ ((hall (max r t₀ + 1)
        ((le_max_right r t₀).trans (by linarith))).continuousOn r
        ⟨hr, (le_max_left r t₀).trans (by linarith)⟩).mono_of_mem_nhdsWithin
        (nhdsWithin_Ici_sub_Icc ((le_max_left r t₀).trans_lt (lt_add_one _))),
      h0.init_apply,
      fun r (hr : t₀ ≤ r) ↦ ((hall (r + 1) (by linarith)).hasDerivWithinAt
        ⟨hr, by linarith⟩).mono_of_mem_nhdsWithin (nhdsWithin_Ici_sub_Icc (lt_add_one r))⟩⟩

theorem IsAllTimeNonautRetardedSol.hasDerivAt (hy : ASol τ F y) (t : ℝ) :
    HasDerivAt y (F (t, sl τ y t)) t := hy.2.2 t

theorem IsAllTimeNonautRetardedSol.isGlobalNonautRetardedSol (hy : ASol τ F y) (t₀ : ℝ) :
    GSol τ F t₀ (sl τ y t₀) y :=
  ⟨hy.1, hy.2.1.continuousOn,
    fun s ↦ (historySlice_apply_of_continuous hy.2.1 s).symm,
    fun r _ ↦ (hy.hasDerivAt r).hasDerivWithinAt⟩
end SolLemmas
private lemma norm_sub3 {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  simpa [sub_add_sub_cancel] using norm_add_le (a - b) (b - c)
section GlueHist
variable {E : Type*} [TopologicalSpace E] {τ t₀ b : ℝ}
private noncomputable def glueH (hτ : 0 ≤ τ) (hab : t₀ ≤ b) (u : H[τ, E])
    (γ : C(Icc t₀ b, E)) (r : ℝ) : E :=
  if r ≤ t₀ then u (projIcc (-τ) 0 (neg_nonpos.mpr hτ) (r - t₀))
  else γ (projIcc t₀ b hab r)

private lemma glueH_init (hτ : 0 ≤ τ) (hab : t₀ ≤ b) (u : H[τ, E]) (γ : C(Icc t₀ b, E))
    (s : Icc (-τ) 0) : glueH hτ hab u γ (t₀ + s.val) = u s := by
  rw [glueH, ite_eq_left_iff.mpr (absurd (by linarith [s.property.2]))]
  simp [projIcc_of_mem (neg_nonpos.mpr hτ) s.property]

private lemma glueH_mem (hτ : 0 ≤ τ) (hab : t₀ ≤ b) {u : H[τ, E]} {γ : C(Icc t₀ b, E)}
    (hγ₀ : γ ⟨t₀, le_rfl, hab⟩ = u (zIcc hτ)) {r : ℝ} (hr : r ∈ Icc t₀ b) :
    glueH hτ hab u γ r = γ ⟨r, hr⟩ :=
  (Classical.em (r ≤ t₀)).elim
    (fun hrt ↦ by
      rcases le_antisymm hrt hr.1 with rfl
      simpa [hγ₀] using glueH_init hτ hab u γ (zIcc hτ))
    (fun hrt ↦ by simp [glueH, hrt, projIcc_of_mem hab hr])

private lemma cont_glueH (hτ : 0 ≤ τ) (hab : t₀ ≤ b) {u : H[τ, E]} {γ : C(Icc t₀ b, E)}
    (hγ₀ : γ ⟨t₀, le_rfl, hab⟩ = u (zIcc hτ)) : Continuous (glueH hτ hab u γ) :=
  Continuous.if_le
    (u.continuous.comp (continuous_projIcc.comp (continuous_id.sub continuous_const)))
    (γ.continuous.comp continuous_projIcc) continuous_id continuous_const fun r hr ↦ by
      subst hr
      rw [sub_self, projIcc_of_mem (neg_nonpos.mpr hτ) ⟨neg_nonpos.mpr hτ, le_rfl⟩,
        projIcc_of_mem hab ⟨le_rfl, hab⟩, hγ₀]
end GlueHist
section CompactLip
variable {F₁ E : Type*} [NormedAddCommGroup F₁] [NormedAddCommGroup E]
/-- Spatial Lipschitzness of `F : ℝ × F₁ → E` on every compact subset of `Ω`. -/
@[expose] def IsCompactLipschitzSnd (Ω : Set (ℝ × F₁)) (F : ℝ × F₁ → E) : Prop :=
  ∀ K' ⊆ Ω, IsCompact K' → ∃ L > 0, ∀ t u v, (t, u) ∈ K' → (t, v) ∈ K' →
    ‖F (t, u) - F (t, v)‖ ≤ L * ‖u - v‖

@[grind =] theorem isCompactLipschitzSnd_iff (Ω : Set (ℝ × F₁)) (F : ℝ × F₁ → E) :
    IsCompactLipschitzSnd Ω F ↔ ∀ K' ⊆ Ω, IsCompact K' → ∃ L > 0,
      ∀ t u v, (t, u) ∈ K' → (t, v) ∈ K' →
        ‖F (t, u) - F (t, v)‖ ≤ L * ‖u - v‖ := Iff.rfl

theorem isCompactLipschitzSnd_iff_locally_lipschitz {Ω : Set (ℝ × F₁)} {F : ℝ × F₁ → E}
    (hΩ : IsOpen Ω) (hFc : ContinuousOn F Ω) :
    IsCompactLipschitzSnd Ω F ↔ ∀ p ∈ Ω, ∃ δ > 0, ∃ L > 0, ball p δ ⊆ Ω ∧
      ∀ t u v, (t, u) ∈ ball p δ → (t, v) ∈ ball p δ →
        ‖F (t, u) - F (t, v)‖ ≤ L * ‖u - v‖ := by
  refine ⟨fun hcomp p hp ↦ ?_, fun hloc K' hK'Ω hK' ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := isOpen_iff.mp hΩ p hp
    by_contra hnot; push Not at hnot
    choose tn un vn hum hvm hgt using fun n : ℕ ↦
      hnot (r / ((n : ℝ) + 2)) (by positivity) ((n : ℝ) + 1) (by positivity)
        ((ball_subset_ball (div_le_self hr.le (by linarith))).trans hball)
    have hc {w : ℕ → F₁} (hw : ∀ n : ℕ, (tn n, w n) ∈ ball p (r / ((n : ℝ) + 2))) :
        IsCompact (insert p (range fun n ↦ (tn n, w n))) ∧
          insert p (range fun n ↦ (tn n, w n)) ⊆ Ω :=
      ⟨(tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ (mem_ball.mp (hw n)).le) <|
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add
          tendsto_const_nhds)).isCompact_insert_range,
        by rintro q (rfl | ⟨n, rfl⟩); exacts [hp,
          hball (ball_subset_ball (div_le_self hr.le (by linarith)) (hw n))]⟩
    obtain ⟨L, _, hL⟩ := hcomp _ (union_subset (hc hum).2 (hc hvm).2)
      ((hc hum).1.union (hc hvm).1)
    let N : ℕ := ⌈L⌉₊
    linarith [mul_le_mul_of_nonneg_right ((Nat.le_ceil L).trans (by linarith : (N : ℝ) ≤ N + 1))
      (norm_nonneg (un N - vn N)), hgt N,
      hL (tn N) (un N) (vn N) (Or.inl (Or.inr ⟨N, rfl⟩)) (Or.inr (Or.inr ⟨N, rfl⟩))]
  · by_contra hnot; push Not at hnot
    choose tn un vn huK hvK hgt using fun n : ℕ ↦ hnot ((n : ℝ) + 1) (by positivity)
    obtain ⟨⟨p₁, p₂⟩, ⟨hp₁K, hp₂K⟩, φ, hφm, hφl⟩ :=
      (hK'.prod hK').tendsto_subseq (x := fun n ↦ ((tn n, un n), (tn n, vn n)))
        fun n ↦ ⟨huK n, hvK n⟩
    have hp₁ : Tendsto (fun k ↦ (tn (φ k), un (φ k))) atTop (𝓝 p₁) :=
      (continuous_fst.tendsto (p₁, p₂)).comp hφl
    have hp₂ : Tendsto (fun k ↦ (tn (φ k), vn (φ k))) atTop (𝓝 p₂) :=
      (continuous_snd.tendsto (p₁, p₂)).comp hφl
    have ht_eq : p₁.1 = p₂.1 := tendsto_nhds_unique
      ((continuous_fst.tendsto p₁).comp hp₁ : Tendsto (fun k ↦ tn (φ k)) _ _)
      ((continuous_fst.tendsto p₂).comp hp₂ : Tendsto (fun k ↦ tn (φ k)) _ _)
    have hφt := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hφm.tendsto_atTop
    rcases Classical.em (p₁.2 = p₂.2) with huv | huv
    · obtain ⟨δ, hδ, L, _, _, hL⟩ := hloc p₁ (hK'Ω hp₁K)
      obtain ⟨k, hkL, hk₁, hk₂⟩ := ((tendsto_atTop.mp hφt L).and
        ((hp₁.eventually (ball_mem_nhds p₁ hδ)).and
          ((Prod.ext ht_eq huv ▸ hp₂).eventually (ball_mem_nhds p₁ hδ)))).exists
      linarith [mul_le_mul_of_nonneg_right
        (hkL.trans (by linarith : (φ k : ℝ) ≤ φ k + 1)) (norm_nonneg (un (φ k) - vn (φ k))),
        hgt (φ k), hL _ _ _ hk₁ hk₂]
    · have hdp : 0 < ‖p₁.2 - p₂.2‖ := norm_sub_pos_iff.mpr huv
      have hFl : Tendsto (fun k ↦ ‖F (tn (φ k), un (φ k)) - F (tn (φ k), vn (φ k))‖)
          atTop (𝓝 ‖F p₁ - F p₂‖) :=
        (((hFc.continuousAt (hΩ.mem_nhds (hK'Ω hp₁K))).tendsto.comp hp₁).sub
          ((hFc.continuousAt (hΩ.mem_nhds (hK'Ω hp₂K))).tendsto.comp hp₂)).norm
      have huvl :
          Tendsto (fun k ↦ ‖un (φ k) - vn (φ k)‖) atTop (𝓝 ‖p₁.2 - p₂.2‖) :=
        (((continuous_snd.tendsto p₁).comp hp₁).sub
          ((continuous_snd.tendsto p₂).comp hp₂)).norm
      obtain ⟨k, hkF, hkU, hkM⟩ := ((hFl.eventually (Iio_mem_nhds (lt_add_one _))).and
        ((huvl.eventually (Ioi_mem_nhds (half_lt_self hdp))).and
          (hφt.eventually (Ioi_mem_atTop
            (2 * (‖F p₁ - F p₂‖ + 1) / ‖p₁.2 - p₂.2‖))))).exists
      change 2 * (‖F p₁ - F p₂‖ + 1) / ‖p₁.2 - p₂.2‖ < (φ k : ℝ) at hkM
      nlinarith [(div_lt_iff₀ hdp).mp hkM, mem_Ioi.mp hkU, mem_Iio.mp hkF, hgt (φ k)]
end CompactLip
local notation "CLip" => IsCompactLipschitzSnd
section BanachWellPosed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {τ t₀ b c₁ c₂ L δ : ℝ} {F G : ℝ × H[τ, E] → E} {Ω : Set (ℝ × H[τ, E])}
  {u v : H[τ, E]} {y z : ℝ → E}
section PerturbedGronwall
variable (hy : Sol τ F t₀ b u y) (hz : Sol τ G t₀ b v z)
  (hFc : ContinuousOn (fun s ↦ F (s, sl τ y s)) (Icc t₀ b))
  (hGc : ContinuousOn (fun s ↦ G (s, sl τ z s)) (Icc t₀ b))
  (hL : 0 ≤ L) (hδ : 0 ≤ δ)
  (hlip : ∀ s ∈ Icc t₀ b,
    ‖F (s, sl τ y s) - F (s, sl τ z s)‖ ≤ L * ‖sl τ y s - sl τ z s‖)
  (hpert : ∀ s ∈ Icc t₀ b, ‖F (s, sl τ z s) - G (s, sl τ z s)‖ ≤ δ)
  {t : ℝ} (ht : t ∈ Icc t₀ b)
include hy hz hFc hGc hL hδ hlip hpert ht
theorem norm_historySlice_sub_le_of_perturbed_isNonautRetardedSolOn :
    ‖sl τ y t - sl τ z t‖ ≤ (‖u - v‖ + δ * (t - t₀)) * rexp (L * (t - t₀)) := by
  let s₀ : Icc (-τ) 0 := zIcc hy.nonneg_delay
  let φ (s : ℝ) : ℝ := ‖sl τ (y - z) s‖
  have hφc : ContinuousOn φ (Icc t₀ b) :=
    continuous_norm.comp_continuousOn
      (continuousOn_historySlice (hy.continuousOn.sub hz.continuousOn))
  have hcy {s} (hs : s ∈ Icc t₀ b) : ContinuousOn y (Icc (s - τ) s) :=
    hy.continuousOn.mono (Icc_subset_Icc (by linarith [hs.1]) hs.2)
  have hcz {s} (hs : s ∈ Icc t₀ b) : ContinuousOn z (Icc (s - τ) s) :=
    hz.continuousOn.mono (Icc_subset_Icc (by linarith [hs.1]) hs.2)
  have hφi {p q} (hp : t₀ ≤ p) (hpq : p ≤ q) (hq : q ≤ b) :
      IntervalIntegrable φ volume p q :=
    (hφc.mono (by rw [uIcc_of_le hpq]; exact Icc_subset_Icc hp hq)).intervalIntegrable
  rw [← historySlice_sub_of_continuousOn (hcy ht) (hcz ht)]
  suffices hgron : ∀ s ∈ Icc t₀ t,
      φ s ≤ (‖u - v‖ + δ * (t - t₀)) + L * ∫ σ in t₀..s, φ σ from
    TauCeti.le_mul_exp_of_le_add_mul_integral
      (hφc.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc hL
      ((ae_restrict_mem measurableSet_Icc).mono hgron) ⟨ht.1, le_rfl⟩ (hgron t ⟨ht.1, le_rfl⟩)
  intro s hs
  have hsb : s ∈ Icc t₀ b := ⟨hs.1, hs.2.trans ht.2⟩
  have hnn : 0 ≤ ∫ σ in t₀..s, φ σ := integral_nonneg hs.1 fun _ _ ↦ norm_nonneg _
  refine norm_historySlice_le_of_continuousOn
    (by linarith [norm_nonneg (u - v), mul_nonneg hδ (sub_nonneg.mpr ht.1), mul_nonneg hL hnn])
    ((hcy hsb).sub (hcz hsb)) fun r hr ↦ ?_
  rcases Classical.em (r ≤ t₀) with hrt | hrt
  · let θ : Icc (-τ) 0 := ⟨r - t₀, by linarith [hy.nonneg_delay, hr.1, hs.1], by linarith⟩
    have heq : (y - z) r = (u - v) θ := by
      change y r - z r = u θ - v θ
      rw [show r = t₀ + θ.val by simp [θ], hy.init_apply, hz.init_apply]
    linarith [show ‖(y - z) r‖ ≤ ‖u - v‖ by simpa [heq] using (u - v).norm_coe_le_norm θ,
      mul_nonneg hδ (sub_nonneg.mpr ht.1), mul_nonneg hL hnn]
  · have hrb : r ∈ Icc t₀ b := ⟨(not_le.mp hrt).le, hr.2.trans hsb.2⟩
    have hyi := ((isNonautRetardedSolOn_iff_integral hy.nonneg_delay hy.le hy.continuousOn hFc).mp
      hy).2 r hrb
    have hzi := ((isNonautRetardedSolOn_iff_integral hz.nonneg_delay hz.le hz.continuousOn hGc).mp
      hz).2 r hrb
    have hFGi {G' : ℝ × H[τ, E] → E} {w : ℝ → E}
        (hw : ContinuousOn (fun σ ↦ G' (σ, sl τ w σ)) (Icc t₀ b)) :=
      (hw.mono (by rw [uIcc_of_le hrb.1]; exact Icc_subset_Icc_right hrb.2)).intervalIntegrable
        (μ := volume)
    have hsub : (y - z) r =
        (u - v) s₀ + ∫ σ in t₀..r, (F (σ, sl τ y σ) - G (σ, sl τ z σ)) := by
      change y r - z r = (u s₀ - v s₀) + _
      rw [hyi, hzi, integral_sub (hFGi hFc) (hFGi hGc)]; abel
    have hwr :
        ‖(y - z) r‖ ≤ ‖u - v‖ + (L * (∫ σ in t₀..r, φ σ) + (r - t₀) * δ) := by
      rw [hsub]
      refine (norm_add_le _ _).trans (add_le_add ((u - v).norm_coe_le_norm s₀) ?_)
      refine (norm_integral_le_of_norm_le hrb.1 (Eventually.of_forall fun σ hσ ↦ ?_)
        (((hφi le_rfl hrb.1 hrb.2).const_mul L).add
          (intervalIntegrable_const (c := δ)))).trans_eq ?_
      · have hσb : σ ∈ Icc t₀ b := ⟨hσ.1.le, hσ.2.trans hrb.2⟩
        exact (norm_sub3 _ (F (σ, sl τ z σ)) _).trans <| add_le_add
          (by simpa [φ, (historySlice_sub_of_continuousOn (hcy hσb) (hcz hσb)).symm] using
            hlip σ hσb)
          (hpert σ hσb)
      · rw [integral_add ((hφi le_rfl hrb.1 hrb.2).const_mul L) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    have hmono := integral_mono_interval le_rfl hrb.1 hr.2
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (hφi le_rfl hsb.1 hsb.2)
    linarith [mul_le_mul_of_nonneg_left hmono hL,
      mul_le_mul_of_nonneg_right (by linarith [hr.2, hs.2] : r - t₀ ≤ t - t₀) hδ]

theorem norm_sub_le_of_perturbed_isNonautRetardedSolOn :
    ‖y t - z t‖ ≤ (‖u - v‖ + δ * (t - t₀)) * rexp (L * (t - t₀)) := by
  have hcy := hy.continuousOn.mono (Icc_subset_Icc (by linarith [ht.1] : t₀ - τ ≤ t - τ) ht.2)
  have hcz := hz.continuousOn.mono (Icc_subset_Icc (by linarith [ht.1] : t₀ - τ ≤ t - τ) ht.2)
  exact (historySlice_sub_of_continuousOn hcy hcz ▸ norm_le_norm_historySlice hy.1
    (hcy.sub hcz)).trans
    (norm_historySlice_sub_le_of_perturbed_isNonautRetardedSolOn hy hz hFc hGc hL hδ hlip hpert ht)
end PerturbedGronwall
private lemma eqOn_sol_Icc (hFc : ContinuousOn F Ω) (hcomp : CLip Ω F) (hy : Sol τ F t₀ b u y)
    (hz : Sol τ F t₀ b u z) (hyΩ : ∀ t ∈ Icc t₀ b, (t, sl τ y t) ∈ Ω)
    (hzΩ : ∀ t ∈ Icc t₀ b, (t, sl τ z t) ∈ Ω) :
    EqOn y z (Icc (t₀ - τ) b) := fun r hr ↦
  (Classical.em (r ≤ t₀)).elim
    (fun hrt ↦ by
      let s : Icc (-τ) 0 := ⟨r - t₀, by linarith [hr.1], by linarith⟩
      rw [show r = t₀ + s.val by simp [s], hy.init_apply s, hz.init_apply s])
    (fun hrt ↦ by
      let gr (w : ℝ → E) (s : ℝ) : ℝ × H[τ, E] := (s, sl τ w s)
      have hgy := continuousOn_id.prodMk (continuousOn_historySlice hy.continuousOn)
      have hgz := continuousOn_id.prodMk (continuousOn_historySlice hz.continuousOn)
      obtain ⟨L, hLp, hL⟩ := hcomp (gr y '' Icc t₀ b ∪ gr z '' Icc t₀ b)
        (by rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩); exacts [hyΩ s hs, hzΩ s hs])
        ((isCompact_Icc.image_of_continuousOn hgy).union (isCompact_Icc.image_of_continuousOn hgz))
      have hbd := norm_sub_le_of_perturbed_isNonautRetardedSolOn hy hz (hy.comp_cont hFc hyΩ)
        (hz.comp_cont hFc hzΩ) hLp.le le_rfl
        (fun s hs ↦ hL s _ _ (Or.inl ⟨s, hs, rfl⟩) (Or.inr ⟨s, hs, rfl⟩))
        (fun _ _ ↦ by simp) ⟨(not_le.mp hrt).le, hr.2⟩
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hbd)))

theorem eqOn_of_isLocalNonautRetardedSol (hFc : ContinuousOn F Ω) (hcomp : CLip Ω F)
    (hy : LSol τ F Ω t₀ c₁ u y) (hz : LSol τ F Ω t₀ c₂ u z) :
    EqOn y z (Ico (t₀ - τ) (t₀ + min c₁ c₂)) := fun r hr ↦ by
  have hb : max r t₀ < t₀ + min c₁ c₂ :=
    max_lt hr.2 (lt_add_of_pos_right t₀ (lt_min hy.2.1 hz.2.1))
  have hb₁ : max r t₀ < t₀ + c₁ := hb.trans_le (by linarith [min_le_left c₁ c₂])
  have hb₂ : max r t₀ < t₀ + c₂ := hb.trans_le (by linarith [min_le_right c₁ c₂])
  exact eqOn_sol_Icc hFc hcomp
    (hy.isNonautRetardedSolOn ⟨le_max_right _ _, hb₁⟩)
    (hz.isNonautRetardedSolOn ⟨le_max_right _ _, hb₂⟩)
    (fun s hs ↦ hy.2.2.2.2.1 s ⟨hs.1, hs.2.trans_lt hb₁⟩)
    (fun s hs ↦ hz.2.2.2.2.1 s ⟨hs.1, hs.2.trans_lt hb₂⟩) ⟨hr.1, le_max_left r t₀⟩

private lemma picard_sol (hτ : 0 ≤ τ) (hab : t₀ ≤ b) (hL : 0 < L)
    (hbL : (b - t₀) * L ≤ 1 / 2) {Ω₀ : Set (ℝ × H[τ, E])} (hFc : ContinuousOn F Ω₀)
    (hlip : ∀ s u₁ u₂, (s, u₁) ∈ Ω₀ → (s, u₂) ∈ Ω₀ →
      ‖F (s, u₁) - F (s, u₂)‖ ≤ L * ‖u₁ - u₂‖)
    (u : H[τ, E]) {B : Set E} (hBcl : IsClosed B) (huB : u (zIcc hτ) ∈ B)
    (hinv : ∀ γ : C(Icc t₀ b, E), γ ⟨t₀, le_rfl, hab⟩ = u (zIcc hτ) →
      (∀ t, γ t ∈ B) →
      (∀ s ∈ Icc t₀ b, (s, sl τ (glueH hτ hab u γ) s) ∈ Ω₀) ∧
      ∀ t : Icc t₀ b,
        u (zIcc hτ) + (∫ s in t₀..t.val, F (s, sl τ (glueH hτ hab u γ) s)) ∈ B) :
    ∃ z : ℝ → E,
      Continuous z ∧ Sol τ F t₀ b u z ∧ ∀ t ∈ Icc t₀ b, z t ∈ B := by
  let s₀ := zIcc hτ
  let X : Set C(Icc t₀ b, E) :=
    {γ | γ ⟨t₀, le_rfl, hab⟩ = u s₀} ∩
      ⋂ t, (fun γ : C(Icc t₀ b, E) ↦ γ t) ⁻¹' B
  have _ : CompleteSpace X := ((isClosed_eq (continuous_eval_const _) continuous_const).inter
    (isClosed_iInter fun t ↦ hBcl.preimage (continuous_eval_const t))).completeSpace_coe
  have _ : Nonempty X := ⟨⟨.const _ (u s₀), rfl, mem_iInter.mpr fun _ ↦ huB⟩⟩
  have hX (γ : X) := hinv γ.val γ.property.1 fun t ↦ mem_iInter.mp γ.property.2 t
  have hFγ (γ : X) :
      ContinuousOn (fun s ↦ F (s, sl τ (glueH hτ hab u γ.val) s)) (Icc t₀ b) :=
    hFc.comp
      (continuousOn_id.prodMk (continuous_historySlice
        (cont_glueH hτ hab γ.property.1)).continuousOn)
      (hX γ).1
  let T (γ : X) : X :=
    ⟨⟨fun t ↦ u s₀ + ∫ s in t₀..t.val, F (s, sl τ (glueH hτ hab u γ.val) s), by
        have hp := continuousOn_primitive_interval
          (by rw [uIcc_of_le hab]; exact (hFγ γ).integrableOn_Icc (μ := volume))
        rw [uIcc_of_le hab] at hp
        exact continuous_const.add (hp.comp_continuous continuous_subtypeVal fun t ↦ t.property)⟩,
      by change u s₀ + ∫ s in t₀..t₀, _ = u s₀; simp, mem_iInter.mpr (hX γ).2⟩
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) T := ⟨by norm_num,
    LipschitzWith.of_dist_le_mul fun γ₁ γ₂ ↦ by
      rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]
      change dist (T γ₁).val (T γ₂).val ≤ (1 / 2) * dist γ₁.val γ₂.val
      refine (ContinuousMap.dist_le (by positivity)).mpr fun t ↦ ?_
      rw [dist_eq_norm]
      change ‖(u s₀ + ∫ s in t₀..t.val, _) - (u s₀ + ∫ s in t₀..t.val, _)‖ ≤ _
      have hi (γ : X) := ((hFγ γ).mono
        (by rw
          [uIcc_of_le t.property.1]; exact Icc_subset_Icc_right t.property.2)).intervalIntegrable
          (μ := volume)
      rw [add_sub_add_left_eq_sub, ← integral_sub (hi γ₁) (hi γ₂)]
      refine (norm_integral_le_of_norm_le t.property.1 (g := fun _ ↦ L * dist γ₁.val γ₂.val)
        (Eventually.of_forall fun s hs ↦ ?_) intervalIntegrable_const).trans ?_
      · have hs' : s ∈ Icc t₀ b := ⟨hs.1.le, hs.2.trans t.property.2⟩
        refine (hlip s _ _ ((hX γ₁).1 s hs') ((hX γ₂).1 s hs')).trans
          (mul_le_mul_of_nonneg_left
            ((ContinuousMap.norm_le _ dist_nonneg).mpr fun θ ↦ ?_) hL.le)
        simp only [sub_apply,
          historySlice_apply_of_continuous (cont_glueH hτ hab γ₁.property.1),
          historySlice_apply_of_continuous (cont_glueH hτ hab γ₂.property.1)]
        exact (Classical.em (s + θ.val ≤ t₀)).elim (fun hst ↦ by simp [glueH, hst])
          (fun hst ↦ by simp only [glueH, hst, ↓reduceIte, ← dist_eq_norm]; exact
            ContinuousMap.dist_apply_le_dist _)
      · rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right (sub_le_sub_right t.property.2 t₀) hL.le).trans hbL)
          dist_nonneg⟩
  let γs := hcontr.fixedPoint T
  let z := glueH hτ hab u γs.val
  have hzc := cont_glueH hτ hab γs.property.1
  exact ⟨z, hzc,
    (isNonautRetardedSolOn_iff_integral hτ hab hzc.continuousOn (hFγ γs)).mpr
      ⟨glueH_init hτ hab u γs.val, fun t ht ↦ (glueH_mem hτ hab γs.property.1 ht).trans
        (congrArg (fun q : X ↦ q.val ⟨t, ht⟩) hcontr.fixedPoint_isFixedPt).symm⟩,
    fun t ht ↦ by
      rw [show z t = γs.val ⟨t, ht⟩ from glueH_mem hτ hab γs.property.1 ht]
      exact mem_iInter.mp γs.property.2 ⟨t, ht⟩⟩

theorem exists_local_sol_of_isCompactLipschitzSnd (hτ : 0 ≤ τ) (hΩ : IsOpen Ω)
    (hFc : ContinuousOn F Ω) (hcomp : CLip Ω F) {u₀ : H[τ, E]} (hu₀ : (t₀, u₀) ∈ Ω) :
    ∃ η > 0, ∃ c > 0, ∃ L > 0, ∃ sol : H[τ, E] → ℝ → E,
      (∀ u ∈ ball u₀ η, Continuous (sol u) ∧ Sol τ F t₀ (t₀ + c) u (sol u) ∧
        (∀ t ∈ Icc t₀ (t₀ + c), (t, sl τ (sol u) t) ∈ Ω) ∧
        ∀ y : ℝ → E, Sol τ F t₀ (t₀ + c) u y →
          (∀ t ∈ Icc t₀ (t₀ + c), (t, sl τ y t) ∈ Ω) →
          EqOn y (sol u) (Icc (t₀ - τ) (t₀ + c))) ∧
      ∀ u ∈ ball u₀ η, ∀ v ∈ ball u₀ η, ∀ t ∈ Icc t₀ (t₀ + c),
        ‖sl τ (sol u) t - sl τ (sol v) t‖ ≤ ‖u - v‖ * rexp (L * (t - t₀)) := by
  obtain ⟨δ₁, hδ₁, L, hLp, hball₁, hLip₁⟩ :=
    (isCompactLipschitzSnd_iff_locally_lipschitz hΩ hFc).mp hcomp (t₀, u₀) hu₀
  obtain ⟨δ₂, hδ₂, hFn⟩ :=
    continuousAt_iff.mp (hFc.continuousAt (hΩ.mem_nhds hu₀)) 1 zero_lt_one
  let δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let M := ‖F (t₀, u₀)‖ + 1; have hM : 0 < M := by positivity
  have hFb (p) (hp : p ∈ ball (t₀, u₀) δ) : ‖F p‖ ≤ M := by
    have hd := hFn (lt_of_lt_of_le (mem_ball.mp hp) (min_le_right _ _))
    rw [dist_eq_norm] at hd
    linarith [norm_sub_norm_le (F p) (F (t₀, u₀))]
  obtain ⟨σ₀, hσ₀, huc₀⟩ := uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous u₀.continuous) (δ / 4) (by positivity)
  let σ := min (σ₀ / 2) (δ / 2); let η := δ / 4
  let c := min σ (min (δ / (4 * M)) (1 / (2 * L)))
  have hc : 0 < c := by positivity
  have hab : t₀ ≤ t₀ + c := by linarith
  have hcM : c ≤ δ / (4 * M) := (min_le_right _ _).trans (min_le_left _ _)
  have hcL : (t₀ + c - t₀) * L ≤ 1 / 2 := by
    rw [add_sub_cancel_left]
    exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
      hLp.le).trans_eq (by have := hLp.ne'; field_simp)
  let s₀ := zIcc hτ
  have hball {u} (hu : u ∈ ball u₀ η) {z : ℝ → E} (hzc : Continuous z)
      (hz0 : ∀ s : Icc (-τ) 0, z (t₀ + s.val) = u s)
      (hzB : ∀ r ∈ Icc t₀ (t₀ + c), z r ∈ closedBall (u s₀) (δ / 4))
      {t} (ht : t ∈ Icc t₀ (t₀ + c)) : (t, sl τ z t) ∈ ball (t₀, u₀) δ := by
    have hcσ : c ≤ σ := min_le_left _ _
    have hσ₁ : σ < σ₀ := (min_le_left _ _).trans_lt (half_lt_self hσ₀)
    have hσ₂ : σ < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨by rw [dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2], ?_⟩
    rw [dist_eq_norm]
    refine ((ContinuousMap.norm_le _ (by linarith : 0 ≤ 3 * δ / 4)).mpr fun s ↦ ?_).trans_lt
      (by linarith)
    simp only [sub_apply, historySlice_apply_of_continuous hzc]
    have hun : ‖u - u₀‖ < δ / 4 := by
      simpa [dist_eq_norm, η] using mem_ball.mp hu
    obtain ⟨q, hzq, hqs⟩ :
        ∃ q : Icc (-τ) 0, ‖z (t + s.val) - u q‖ ≤ δ / 4 ∧ |q.val - s.val| < σ₀ := by
      by_cases hts : t + s.val ≤ t₀
      · let q : Icc (-τ) 0 := ⟨t + s.val - t₀, by linarith [ht.1, s.property.1], by linarith⟩
        refine ⟨q, ?_, ?_⟩
        · rw [show t + s.val = t₀ + q.val by simp [q], hz0 q, sub_self, norm_zero]
          positivity
        · change |t + s.val - t₀ - s.val| < σ₀
          rw [show t + s.val - t₀ - s.val = t - t₀ by ring, abs_of_nonneg (by linarith [ht.1])]
          linarith [ht.2]
      · refine ⟨s₀,
          mem_closedBall_iff_norm.mp (hzB _ ⟨by linarith, by linarith [ht.2, s.property.2]⟩), ?_⟩
        change |(0 : ℝ) - s.val| < σ₀
        rw [abs_of_nonneg (by linarith [s.property.2])]
        linarith [ht.2, hts]
    have huq : ‖u q - u₀ q‖ < δ / 4 := ((u - u₀).norm_coe_le_norm q).trans_lt hun
    have hdq : ‖u₀ q - u₀ s‖ < δ / 4 := by
      rw [← dist_eq_norm]
      exact huc₀ hqs
    linarith [norm_sub3 (z (t + s.val)) (u q) (u₀ s), norm_sub3 (u q) (u₀ q) (u₀ s)]
  have hb₁ : ball (t₀, u₀) δ ⊆ ball (t₀, u₀) δ₁ :=
    ball_subset_ball (min_le_left _ _)
  have hΩ' : ball (t₀, u₀) δ ⊆ Ω := hb₁.trans hball₁
  have hexu (u) (hu : u ∈ ball u₀ η) :
      ∃ z : ℝ → E, Continuous z ∧ Sol τ F t₀ (t₀ + c) u z ∧
        ∀ t ∈ Icc t₀ (t₀ + c), (t, sl τ z t) ∈ ball (t₀, u₀) δ := by
    obtain ⟨z, hzc, hzs, hzB⟩ := picard_sol (B := closedBall (u s₀) (δ / 4)) hτ hab hLp hcL
      (hFc.mono hΩ') (fun s u₁ u₂ h₁ h₂ ↦ hLip₁ s u₁ u₂ (hb₁ h₁) (hb₁ h₂))
      u isClosed_closedBall (mem_closedBall_self (by positivity)) fun γ hγ₀ hγB ↦ by
        have hgl (s) (hs : s ∈ Icc t₀ (t₀ + c)) :=
          hball hu (cont_glueH hτ hab hγ₀) (glueH_init hτ hab u γ)
            (fun r hr ↦ by rw [glueH_mem hτ hab hγ₀ hr]; exact hγB ⟨r, hr⟩) hs
        refine ⟨hgl, fun t ↦ ?_⟩
        rw [mem_closedBall_iff_norm, add_sub_cancel_left]
        exact (norm_integral_le_of_norm_le t.property.1
          (Eventually.of_forall fun s hs ↦ hFb _ (hgl s ⟨hs.1.le, hs.2.trans t.property.2⟩))
          intervalIntegrable_const).trans (by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            exact (mul_le_mul_of_nonneg_right
              ((by linarith [t.property.2] : t.val - t₀ ≤ c).trans hcM) hM.le).trans_eq
              (by have := hM.ne'; field_simp))
    exact ⟨z, hzc, hzs, fun _ ht ↦ hball hu hzc hzs.init_apply hzB ht⟩
  classical
  let sol (u : H[τ, E]) : ℝ → E := if hu : u ∈ ball u₀ η then (hexu u hu).choose else 0
  have hsol {w} (hw : w ∈ ball u₀ η) : sol w = (hexu w hw).choose :=
    dite_eq_left_of_eq_true (eq_true hw)
  refine ⟨η, by positivity, c, hc, L, hLp, sol, ?_, ?_⟩
  · intro u hu
    have hs := (hexu u hu).choose_spec
    rw [hsol hu]
    exact ⟨hs.1, hs.2.1, fun r hr ↦ hΩ' (hs.2.2 r hr), fun y hy hyΩ ↦
      eqOn_sol_Icc hFc hcomp hy hs.2.1 hyΩ fun r hr ↦ hΩ' (hs.2.2 r hr)⟩
  · intro u hu v hv t ht
    have hsu := (hexu u hu).choose_spec
    have hsv := (hexu v hv).choose_spec
    rw [hsol hu, hsol hv]
    simpa using norm_historySlice_sub_le_of_perturbed_isNonautRetardedSolOn
      hsu.2.1 hsv.2.1
      (hsu.2.1.comp_cont hFc fun s hs ↦ hΩ' (hsu.2.2 s hs))
      (hsv.2.1.comp_cont hFc fun s hs ↦ hΩ' (hsv.2.2 s hs))
      hLp.le le_rfl (fun s hs ↦ hLip₁ s _ _ (hb₁ (hsu.2.2 s hs)) (hb₁ (hsv.2.2 s hs)))
      (fun _ _ ↦ by simp) ht
end BanachWellPosed
/-- Clamping of `t : ℝ` to `[a, b]`. -/
@[expose] def timeClamp (a b t : ℝ) : ℝ := max a (min b t)

theorem timeClamp_def (a b t : ℝ) : timeClamp a b t = max a (min b t) := rfl

@[simp, grind =] theorem timeClamp_of_mem_Icc {a b t : ℝ} (ht : t ∈ Icc a b) :
    timeClamp a b t = t := by
  rw [timeClamp, min_eq_right ht.2, max_eq_right ht.1]

theorem timeClamp_mem_Icc {a b : ℝ} (hab : a ≤ b) (t : ℝ) : timeClamp a b t ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

theorem continuous_timeClamp (a b : ℝ) : Continuous (timeClamp a b) :=
  continuous_const.max (continuous_const.min continuous_id)
section DefsAndClamp
variable {E : Type*} [NormedAddCommGroup E] {τ : ℝ}
/-- Weakly nonlinear vector field on `Ω` with explicit spatial Lipschitz constant `L ≥ 0`. -/
@[expose] def IsWeaklyNonlinearWith (L : ℝ)
    (Ω : Set (ℝ × H[τ, E])) (F : ℝ × H[τ, E] → E) : Prop :=
  0 ≤ L ∧ ContinuousOn F Ω ∧
    ∀ t u v, (t, u) ∈ Ω → (t, v) ∈ Ω → ‖F (t, u) - F (t, v)‖ ≤ L * ‖u - v‖

/-- Weakly nonlinear vector field on `Ω` admitting some `L > 0`. -/
@[expose] def IsWeaklyNonlinear (Ω : Set (ℝ × H[τ, E])) (F : ℝ × H[τ, E] → E) : Prop :=
  ∃ L > 0, IsWeaklyNonlinearWith L Ω F

/-- Time-clamped extension `(t, u) ↦ F (timeClamp a b t, u)` of a retarded vector field. -/
@[expose] def timeClampField (a b : ℝ) (F : ℝ × H[τ, E] → E) (p : ℝ × H[τ, E]) : E :=
  F (timeClamp a b p.1, p.2)
end DefsAndClamp
local notation "WNLW" => IsWeaklyNonlinearWith
local notation "WNL" => IsWeaklyNonlinear
local notation "clF" => timeClampField
section ClampAPI
variable {E : Type*} [NormedAddCommGroup E] {τ : ℝ}
@[grind =] theorem isWeaklyNonlinearWith_iff (L : ℝ) (Ω : Set (ℝ × H[τ, E]))
    (F : ℝ × H[τ, E] → E) :
    IsWeaklyNonlinearWith L Ω F ↔
      0 ≤ L ∧ ContinuousOn F Ω ∧ ∀ t u v,
        (t, u) ∈ Ω → (t, v) ∈ Ω → ‖F (t, u) - F (t, v)‖ ≤ L * ‖u - v‖ :=
  Iff.rfl

@[grind =] theorem isWeaklyNonlinear_iff (Ω : Set (ℝ × H[τ, E])) (F : ℝ × H[τ, E] → E) :
    IsWeaklyNonlinear Ω F ↔ ∃ L > 0, IsWeaklyNonlinearWith L Ω F := Iff.rfl

theorem IsWeaklyNonlinearWith.isWeaklyNonlinear {L : ℝ} {Ω : Set (ℝ × H[τ, E])}
    {F : ℝ × H[τ, E] → E} (hF : WNLW L Ω F) : WNL Ω F :=
  ⟨max L 1, lt_of_lt_of_le zero_lt_one (le_max_right L 1),
    le_trans zero_le_one (le_max_right L 1), hF.2.1, fun t u v hu hv ↦
      (hF.2.2 t u v hu hv).trans (mul_le_mul_of_nonneg_right (le_max_left L 1) (norm_nonneg _))⟩

theorem IsWeaklyNonlinear.isCompactLipschitzSnd {Ω : Set (ℝ × H[τ, E])}
    {F : ℝ × H[τ, E] → E} (hF : WNL Ω F) : CLip Ω F :=
  let ⟨L, hL, hFL⟩ := hF
  fun _ hK _ ↦ ⟨L, hL, fun t u v hu hv ↦ hFL.2.2 t u v (hK hu) (hK hv)⟩

theorem IsWeaklyNonlinearWith.isCompactLipschitzSnd {L : ℝ} {Ω : Set (ℝ × H[τ, E])}
    {F : ℝ × H[τ, E] → E} (hF : WNLW L Ω F) : CLip Ω F :=
  hF.isWeaklyNonlinear.isCompactLipschitzSnd

theorem timeClampField_def (a b : ℝ) (F : ℝ × H[τ, E] → E) (p : ℝ × H[τ, E]) :
    timeClampField a b F p = F (timeClamp a b p.1, p.2) := rfl

@[simp, grind =] theorem timeClampField_apply (a b : ℝ) (F : ℝ × H[τ, E] → E) (t : ℝ)
    (u : H[τ, E]) : timeClampField a b F (t, u) = F (timeClamp a b t, u) := rfl

theorem timeClampField_eq_of_mem_Icc {a b t : ℝ} (ht : t ∈ Icc a b) (F : ℝ × H[τ, E] → E)
    (u : H[τ, E]) : timeClampField a b F (t, u) = F (t, u) := by simp [ht]

theorem isWeaklyNonlinearWith_timeClampField {a b L : ℝ} (hab : a ≤ b)
    {F : ℝ × H[τ, E] → E} (hF : WNLW L (Icc a b ×ˢ univ) F) :
    WNLW L univ (clF a b F) :=
  ⟨hF.1, hF.2.1.comp
    (((continuous_timeClamp a b).comp continuous_fst).prodMk continuous_snd).continuousOn
    (fun p _ ↦ ⟨timeClamp_mem_Icc hab p.1, trivial⟩),
    fun t u v _ _ ↦ hF.2.2 (timeClamp a b t) u v
      ⟨timeClamp_mem_Icc hab t, trivial⟩ ⟨timeClamp_mem_Icc hab t, trivial⟩⟩

theorem isWeaklyNonlinear_timeClampField {a b : ℝ} (hab : a ≤ b)
    {F : ℝ × H[τ, E] → E} (hF : WNL (Icc a b ×ˢ univ) F) : WNL univ (clF a b F) :=
  let ⟨L, hL, hFL⟩ := hF
  ⟨L, hL, isWeaklyNonlinearWith_timeClampField hab hFL⟩
end ClampAPI
section GlobalFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Canonical forward-global curve of `y'(t) = F (t, historySlice τ y t)` from `(t₀, u)`. -/
@[expose] noncomputable def nonautRetardedSol (τ : ℝ) (F : ℝ × H[τ, E] → E) (t₀ : ℝ)
    (u : H[τ, E]) : ℝ → E :=
  @dite _ (∃ y : ℝ → E, Continuous y ∧ GSol τ F t₀ u y) (Classical.propDecidable _)
    (fun h ↦ h.choose)
    (fun _ ↦ @dite _ (0 ≤ τ) (Classical.propDecidable _)
      (fun hτ t ↦ u (projIcc (-τ) 0 (neg_nonpos.mpr hτ) (t - t₀))) (fun _ ↦ 0))
local notation "flw" => nonautRetardedSol
@[simp, grind =] theorem nonautRetardedSol_init_apply {τ t₀ : ℝ} (hτ : 0 ≤ τ)
    (F : ℝ × H[τ, E] → E) (u : H[τ, E]) (s : Icc (-τ) 0) :
    nonautRetardedSol τ F t₀ u (t₀ + s.val) = u s := by
  by_cases h : ∃ y : ℝ → E, Continuous y ∧ GSol τ F t₀ u y
  · rw [show flw τ F t₀ u = h.choose from dite_eq_left_of_eq_true (eq_true h)]
    exact (h.choose_spec).2.2.2.1 s
  · rw [show flw τ F t₀ u = _ from dite_eq_right_of_eq_false (eq_false h),
      dite_eq_left_of_eq_true (eq_true hτ)]
    simp [projIcc_of_mem (neg_nonpos.mpr hτ) s.property]

theorem isNonautRetardedSolOn_timeClampField_iff {τ a b t₀ c : ℝ}
    (ha : a ≤ t₀) (hc : c ≤ b) {F : ℝ × H[τ, E] → E} {u : H[τ, E]} {y : ℝ → E} :
    IsNonautRetardedSolOn τ (timeClampField a b F) t₀ c u y ↔
      IsNonautRetardedSolOn τ F t₀ c u y :=
  and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun _ ht ↦ by
      rw [timeClampField_eq_of_mem_Icc ⟨ha.trans ht.1, ht.2.trans hc⟩]
variable [CompleteSpace E] {τ t₀ L M : ℝ} {F : ℝ × H[τ, E] → E}
private lemma exists_global (hτ : 0 ≤ τ) (hF : WNL (Ici t₀ ×ˢ univ) F) (u : H[τ, E]) :
    ∃ y : ℝ → E, Continuous y ∧ GSol τ F t₀ u y := by
  obtain ⟨L, hLp, hFL⟩ := hF
  let d := 1 / (2 * L)
  have hd : 0 < d := by positivity
  have hstep (t₁ : ℝ) (ht₁ : t₀ ≤ t₁) (w : H[τ, E]) :
      ∃ z : ℝ → E, Continuous z ∧ Sol τ F t₁ (t₁ + d) w z := by
    obtain ⟨z, hzc, hzs, _⟩ := picard_sol (b := t₁ + d) hτ (by linarith) hLp
      (by rw [add_sub_cancel_left]; dsimp [d]; have := hLp.ne'; field_simp; linarith) hFL.2.1
      hFL.2.2 w isClosed_univ trivial fun _ _ _ ↦
        ⟨fun _ hs ↦ ⟨ht₁.trans hs.1, trivial⟩, fun _ ↦ trivial⟩
    exact ⟨z, hzc, hzs⟩
  let seq : ∀ n : ℕ,
      {y : ℝ → E // Continuous y ∧ Sol τ F t₀ (t₀ + ((n : ℝ) + 1) * d) u y} :=
    Nat.rec
      (let h0 := hstep t₀ le_rfl u; ⟨h0.choose, (h0.choose_spec).1, by simpa using
        (h0.choose_spec).2⟩) fun n pr ↦
        let tₙ := t₀ + ((n : ℝ) + 1) * d
        let hs := hstep tₙ (le_add_of_nonneg_right (by positivity)) (sl τ pr.val tₙ)
        let hzs := hs.choose_spec
        ⟨fun t ↦ if t ≤ tₙ then pr.val t else hs.choose t,
          Continuous.if_le pr.property.1 hzs.1 continuous_id continuous_const fun r hr ↦ by
            subst hr; simpa [historySlice_apply_of_continuous pr.property.1] using
              hzs.2.apply_init.symm,
          by simpa [tₙ, Nat.cast_succ, add_mul, one_mul, add_assoc] using pr.property.2.glue hzs.2⟩
  have htw {m n : ℕ} (hmn : m ≤ n) :
      ∀ t ≤ t₀ + ((m : ℝ) + 1) * d, (seq n).val t = (seq m).val t := by
    induction hmn with
    | refl => intro _ _; rfl
    | @step k hmk ih =>
      intro t ht
      have hmk' : (m : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmk 1
      exact (ite_eq_left_iff.mpr (absurd (ht.trans (add_le_add_right
        (mul_le_mul_of_nonneg_right hmk' hd.le) _)))).trans (ih t ht)
  have hfl (r : ℝ) : r < t₀ + ((⌊(r - t₀) / d⌋₊ : ℝ) + 1) * d := by
    linarith [(div_lt_iff₀ hd).mp (Nat.lt_floor_add_one ((r - t₀) / d))]
  let y (t : ℝ) : E := (seq ⌊(t - t₀) / d⌋₊).val t
  have hyeq (m : ℕ) (t : ℝ) (ht : t ≤ t₀ + ((m : ℝ) + 1) * d) : y t = (seq m).val t :=
    (le_total ⌊(t - t₀) / d⌋₊ m).elim (fun hkm ↦ (htw hkm t (hfl t).le).symm)
      (fun hmk ↦ htw hmk t ht)
  refine ⟨y, continuous_iff_continuousAt.mpr fun t ↦ ?_,
    isGlobalNonautRetardedSol_iff_forall_Icc.mpr fun c hc ↦ ?_⟩
  · let m := ⌊(t - t₀) / d⌋₊ + 1
    exact (seq m).property.1.continuousAt.congr_of_eventuallyEq <| eventually_of_mem
      (Iio_mem_nhds (by have := hfl t; push_cast [m]; linarith)) fun s hs ↦ hyeq m s hs.le
  · exact ((seq ⌊(c - t₀) / d⌋₊).property.2.mono hc (hfl c).le).congr fun s hs ↦
      (hyeq _ s (hs.2.trans (hfl c).le)).symm
section GlobalAPI
variable (hτ : 0 ≤ τ) (hF : WNL (Ici t₀ ×ˢ univ) F) (u : H[τ, E])
include hτ hF
private lemma flw_eq : flw τ F t₀ u = (exists_global hτ hF u).choose := dite_eq_left_of_eq_true
  (eq_true (exists_global hτ hF u))

theorem continuous_nonautRetardedSol : Continuous (nonautRetardedSol τ F t₀ u) :=
  flw_eq hτ hF u ▸ (exists_global hτ hF u).choose_spec.1

theorem continuousOn_nonautRetardedSol_Ici :
    ContinuousOn (nonautRetardedSol τ F t₀ u) (Ici (t₀ - τ)) :=
  (continuous_nonautRetardedSol hτ hF u).continuousOn

theorem isGlobalNonautRetardedSol_nonautRetardedSol : IsGlobalNonautRetardedSol τ F t₀ u
    (nonautRetardedSol τ F t₀ u) :=
  flw_eq hτ hF u ▸ (exists_global hτ hF u).choose_spec.2
end GlobalAPI
theorem isNonautRetardedSolOn_nonautRetardedSol {b : ℝ} (hτ : 0 ≤ τ) (hb : t₀ ≤ b)
    (hF : WNL (Ici t₀ ×ˢ univ) F) (u : H[τ, E]) :
    IsNonautRetardedSolOn τ F t₀ b u (nonautRetardedSol τ F t₀ u) :=
  (isGlobalNonautRetardedSol_nonautRetardedSol hτ hF u).isNonautRetardedSolOn hb

theorem eqOn_nonautRetardedSol_of_isGlobalNonautRetardedSol (hF : WNL (Ici t₀ ×ˢ univ) F)
    {u : H[τ, E]} {y : ℝ → E} (hy : GSol τ F t₀ u y) :
    EqOn y (nonautRetardedSol τ F t₀ u) (Ici (t₀ - τ)) := fun r hr ↦
  let ⟨_, _, hFL⟩ := hF
  eqOn_sol_Icc hFL.2.1 hFL.isCompactLipschitzSnd
    (hy.isNonautRetardedSolOn (le_max_right r t₀)) (isNonautRetardedSolOn_nonautRetardedSol hy.1
    (le_max_right r t₀) hFL.isWeaklyNonlinear u) (fun _ hs ↦ ⟨hs.1, trivial⟩)
    (fun _ hs ↦ ⟨hs.1, trivial⟩) ⟨hr, le_max_left r t₀⟩

theorem existsUnique_isGlobalNonautRetardedSol (hτ : 0 ≤ τ) (hF : WNL (Ici t₀ ×ˢ univ) F)
    (u : H[τ, E]) :
    ∃ y : ℝ → E, IsGlobalNonautRetardedSol τ F t₀ u y ∧
      ∀ z : ℝ → E, IsGlobalNonautRetardedSol τ F t₀ u z → EqOn z y (Ici (t₀ - τ)) :=
  ⟨flw τ F t₀ u, isGlobalNonautRetardedSol_nonautRetardedSol hτ hF u,
    fun _ hz ↦ eqOn_nonautRetardedSol_of_isGlobalNonautRetardedSol hF hz⟩

private lemma flw_comp {b : ℝ} (hτ : 0 ≤ τ) (hb : t₀ ≤ b)
    (hF : WNLW L (Ici t₀ ×ˢ univ) F) (u : H[τ, E]) :
    ContinuousOn (fun s ↦ F (s, sl τ (flw τ F t₀ u) s)) (Icc t₀ b) :=
  (isNonautRetardedSolOn_nonautRetardedSol hτ hb hF.isWeaklyNonlinear u).comp_cont hF.2.1
    fun _ hs ↦ ⟨hs.1, trivial⟩
section DriverGrowth
variable {b : ℝ} (hτ : 0 ≤ τ) (hF : WNLW L (Ici t₀ ×ˢ univ) F)
  (hM : ∀ s ∈ Icc t₀ b, ‖F (s, 0)‖ ≤ M) (u : H[τ, E]) {t : ℝ} (ht : t ∈ Icc t₀ b)
include hτ hF hM ht
theorem norm_historySlice_nonautRetardedSol_le :
    ‖sl τ (flw τ F t₀ u) t‖ ≤ (‖u‖ + M * (t - t₀)) * rexp (L * (t - t₀)) := by
  let z0 : ℝ → E := fun _ ↦ 0
  have hz0 (s : ℝ) : sl τ z0 s = 0 :=
    ContinuousMap.ext fun _ ↦ by simp [z0, historySlice_apply_of_continuous continuous_const]
  have hz_sol : Sol τ (fun _ ↦ (0 : E)) t₀ b 0 z0 :=
    ⟨hτ, ht.1.trans ht.2, continuousOn_const, fun _ ↦ rfl,
      fun _ _ ↦ hasDerivWithinAt_const _ _ _⟩
  simpa [hz0] using norm_historySlice_sub_le_of_perturbed_isNonautRetardedSolOn
    (G := fun _ ↦ (0 : E)) (z := z0)
    (isNonautRetardedSolOn_nonautRetardedSol hτ (ht.1.trans ht.2) hF.isWeaklyNonlinear u) hz_sol
    (flw_comp hτ (ht.1.trans ht.2) hF u) continuousOn_const hF.1 ((norm_nonneg _).trans (hM t ht))
    (fun s hs ↦ by simpa [hz0] using hF.2.2 s _ 0 ⟨hs.1, trivial⟩ ⟨hs.1, trivial⟩)
    (fun s hs ↦ by simpa [hz0] using hM s hs) ht

theorem norm_nonautRetardedSol_le :
    ‖nonautRetardedSol τ F t₀ u t‖ ≤ (‖u‖ + M * (t - t₀)) * rexp (L * (t - t₀)) :=
  (norm_le_norm_historySlice hτ (continuous_nonautRetardedSol hτ hF.isWeaklyNonlinear
    u).continuousOn).trans (norm_historySlice_nonautRetardedSol_le hτ hF hM u ht)
end DriverGrowth
section DriverLip
variable (hτ : 0 ≤ τ) (hF : WNLW L (Ici t₀ ×ˢ univ) F) (u v : H[τ, E]) {t : ℝ}
  (ht : t₀ ≤ t)
include hτ hF ht
theorem norm_historySlice_nonautRetardedSol_sub_le :
    ‖sl τ (flw τ F t₀ u) t - sl τ (flw τ F t₀ v) t‖ ≤
      ‖u - v‖ * rexp (L * (t - t₀)) := by
  simpa using norm_historySlice_sub_le_of_perturbed_isNonautRetardedSolOn
    (isNonautRetardedSolOn_nonautRetardedSol hτ ht hF.isWeaklyNonlinear u)
    (isNonautRetardedSolOn_nonautRetardedSol hτ ht hF.isWeaklyNonlinear v) (flw_comp hτ ht hF u)
    (flw_comp hτ ht hF v) hF.1 le_rfl
    (fun s hs ↦ hF.2.2 s _ _ ⟨hs.1, trivial⟩ ⟨hs.1, trivial⟩)
    (fun _ _ ↦ by simp) ⟨ht, le_rfl⟩

theorem norm_nonautRetardedSol_sub_le :
    ‖nonautRetardedSol τ F t₀ u t - nonautRetardedSol τ F t₀ v t‖ ≤
      ‖u - v‖ * rexp (L * (t - t₀)) :=
  let hcu : ContinuousOn (flw τ F t₀ u) (Icc (t - τ) t) :=
    (continuous_nonautRetardedSol hτ hF.isWeaklyNonlinear u).continuousOn
  let hcv : ContinuousOn (flw τ F t₀ v) (Icc (t - τ) t) :=
    (continuous_nonautRetardedSol hτ hF.isWeaklyNonlinear v).continuousOn
  (historySlice_sub_of_continuousOn hcu hcv ▸ norm_le_norm_historySlice hτ (hcu.sub hcv)).trans
    (norm_historySlice_nonautRetardedSol_sub_le hτ hF u v ht)
end DriverLip
theorem eqOn_nonautRetardedSol_timeClampField {a b : ℝ} (ha : a ≤ t₀)
    (hF : WNL (Icc a b ×ˢ univ) F) {u : H[τ, E]} {y : ℝ → E} (hy : Sol τ F t₀ b u y) :
    EqOn (nonautRetardedSol τ (timeClampField a b F) t₀ u) y (Icc (t₀ - τ) b) :=
  let ⟨L, _, hFL⟩ := isWeaklyNonlinear_timeClampField (ha.trans hy.le) hF
  let hFL' : WNLW L (Ici t₀ ×ˢ univ) (clF a b F) := ⟨hFL.1, hFL.2.1.mono (subset_univ _),
    fun t u v _ _ ↦ hFL.2.2 t u v trivial trivial⟩
  eqOn_sol_Icc hFL.2.1 hFL.isCompactLipschitzSnd
    (isNonautRetardedSolOn_nonautRetardedSol hy.1 hy.le hFL'.isWeaklyNonlinear u)
    ((isNonautRetardedSolOn_timeClampField_iff ha le_rfl).mpr hy) (fun _ _ ↦ trivial)
    (fun _ _ ↦ trivial)
end GlobalFlow
theorem isWeaklyNonlinear_neg_eval_zero {τ : ℝ} (hτ : 0 ≤ τ) :
    IsWeaklyNonlinear univ
      (fun p : ℝ × H[τ, ℝ] ↦ -p.2 ⟨0, neg_nonpos.mpr hτ, le_rfl⟩) :=
  ⟨1, zero_lt_one, zero_le_one,
    ((continuous_eval_const _).comp continuous_snd).neg.continuousOn, fun _ u v _ _ ↦ by
      let s₀ : Icc (-τ) 0 := ⟨0, neg_nonpos.mpr hτ, le_rfl⟩
      change ‖-u s₀ - -v s₀‖ ≤ 1 * ‖u - v‖
      rw [one_mul, Real.norm_eq_abs, neg_sub_neg, abs_sub_comm]
      exact (u - v).norm_coe_le_norm s₀⟩

theorem isCompactLipschitzSnd_sq_eval_zero {τ : ℝ} (hτ : 0 ≤ τ) :
    IsCompactLipschitzSnd univ
      (fun p : ℝ × H[τ, ℝ] ↦ (p.2 ⟨0, neg_nonpos.mpr hτ, le_rfl⟩) ^ 2) := by
  let s₀ := zIcc hτ
  intro K' _ hK'
  obtain ⟨R, hR⟩ := hK'.isBounded.subset_closedBall (0 : ℝ × H[τ, ℝ])
  let M := max R 0
  refine ⟨2 * M + 1, by positivity, fun t u v hu hv ↦ ?_⟩
  have hb {w : H[τ, ℝ]} (hw : (t, w) ∈ K') : |w s₀| ≤ M :=
    (w.norm_coe_le_norm s₀).trans ((le_max_right _ _).trans
      ((mem_closedBall_zero_iff.mp (hR hw)).trans (le_max_left R 0)))
  have hsum : |u s₀ + v s₀| ≤ 2 * M + 1 := (abs_add_le _ _).trans (by linarith [hb hu, hb hv])
  exact (show ‖(u s₀) ^ 2 - (v s₀) ^ 2‖ = |u s₀ + v s₀| * |u s₀ - v s₀| by
    rw [← abs_mul, sq_sub_sq]; rfl).trans_le
    ((mul_le_mul_of_nonneg_right hsum (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ((u - v).norm_coe_le_norm s₀) (by positivity)))

theorem not_isWeaklyNonlinear_sq_eval_zero {τ : ℝ} (hτ : 0 ≤ τ) :
    ¬ IsWeaklyNonlinear univ
      (fun p : ℝ × H[τ, ℝ] ↦ (p.2 ⟨0, neg_nonpos.mpr hτ, le_rfl⟩) ^ 2) := by
  rintro ⟨L, hLp, _, _, hlip⟩; have hbd := hlip 0 (constHistory τ (L + 1)) 0 trivial trivial
  simp only [constHistory_apply, zero_apply, zero_pow two_ne_zero, sub_zero,
    norm_eq_abs, norm_constHistory hτ] at hbd
  rw [abs_of_pos (by positivity), abs_of_pos (by positivity)] at hbd; nlinarith
end ODE
end
