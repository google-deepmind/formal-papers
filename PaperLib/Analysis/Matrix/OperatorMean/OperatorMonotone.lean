module

public import PaperLib.Analysis.SpecialFunctions.LogarithmicMean
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.InnerProductSpace.Symmetric.FunctionalCalculus

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Operator Monotone Functions and Hansen's Contraction Inequality

Finite-dimensional operator monotonicity on the positive semidefinite and positive definite cones,
the continuous boundary extension `Real.logMeanExt` of `Real.logMean`, Hansen's contraction
inequality and operator concavity, and their finite-dimensional Hilbert-space forms.

## Main declarations

- `Real.logMeanExt`, `Real.logMeanExt_def`, `Real.continuousOn_logMeanExt`,
  `Real.continuousOn_logMean_one`.
- `Matrix.IsOperatorMonotone`, `Matrix.isOperatorMonotone_def`, `Matrix.isOperatorMonotone_iff`,
  `Matrix.IsOperatorMonotoneOnPos`, `Matrix.isOperatorMonotoneOnPos_def`,
  `Matrix.isOperatorMonotoneOnPos_iff`, `Matrix.IsOperatorMonotone.cfc_le_cfc`,
  `Matrix.IsOperatorMonotoneOnPos.cfc_le_cfc`, `Matrix.isOperatorMonotone_of_continuousOn`,
  `Matrix.isOperatorMonotone_rpow`, `Matrix.isOperatorMonotoneOnPos_log`,
  `Matrix.isOperatorMonotone_logMean_one`, `Matrix.isOperatorMonotone_logMeanExt_one`.
- `Matrix.conjTranspose_mul_self_le_one_iff_l2_opNorm_le_one`,
  `Matrix.IsOperatorMonotone.conjTranspose_mul_cfc_le_cfc_conjTranspose_mul`,
  `Matrix.IsOperatorMonotone.smul_cfc_add_smul_cfc_le`, `Matrix.IsOperatorMonotone.concaveOn`,
  `Matrix.IsOperatorMonotone.scalar_concaveOn`, `Matrix.IsOperatorMonotone.adjoint_comp_cfc_le`,
  `Matrix.IsOperatorMonotone.adjoint_comp_cfc_le_of_smul`.

## References

* Florentin Münch, Melchior Wirth, Haonan Zhang, *Intertwining Curvature Bounds for Graphs and
  Quantum Markov Semigroups*, arXiv:2401.05179 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexOrder InnerProductSpace MatrixOrder

/-! ### Continuous Boundary Extension of the Classical Logarithmic Mean -/

namespace Real

/-- Continuous extension of `Real.logMean` to `[0, ∞) × [0, ∞)` (zero outside `(0, ∞)²`). -/
@[expose, pp_nodot]
def logMeanExt (r s : ℝ) : ℝ := if r ≤ 0 ∨ s ≤ 0 then 0 else logMean r s

/-- Definitional expansion of `Real.logMeanExt`. -/
theorem logMeanExt_def (r s : ℝ) :
    logMeanExt r s = if r ≤ 0 ∨ s ≤ 0 then 0 else logMean r s := rfl

@[simp, grind =] theorem logMeanExt_zero_left (s : ℝ) : logMeanExt 0 s = 0 := by
  simp [logMeanExt_def]

@[simp, grind =] theorem logMeanExt_zero_right (r : ℝ) : logMeanExt r 0 = 0 := by
  simp [logMeanExt_def]

@[simp, grind =] theorem logMeanExt_self {r : ℝ} (hr : 0 ≤ r) : logMeanExt r r = r := by
  rcases eq_or_lt_of_le hr with rfl | hr0
  · exact logMeanExt_zero_left 0
  · simp [logMeanExt_def, hr0.not_ge]

/-- On `(0, ∞)²`, `Real.logMeanExt` agrees with `Real.logMean`. -/
theorem logMeanExt_of_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    logMeanExt r s = logMean r s := by simp [logMeanExt_def, hr.not_ge, hs.not_ge]

/-- Symmetry of `Real.logMeanExt`. -/
theorem logMeanExt_comm (r s : ℝ) : logMeanExt r s = logMeanExt s r := by
  by_cases h : r ≤ 0 ∨ s ≤ 0
  · have h' : s ≤ 0 ∨ r ≤ 0 := h.symm; simp [logMeanExt_def, h, h']
  · push Not at h; simp [logMeanExt_of_pos h.1 h.2, logMeanExt_of_pos h.2 h.1, logMean_comm]

/-- Global nonnegativity `0 ≤ Real.logMeanExt r s`. -/
theorem logMeanExt_nonneg (r s : ℝ) : 0 ≤ logMeanExt r s := by
  rw [logMeanExt_def]; split_ifs with h
  · exact le_rfl
  · push Not at h; exact logMean_nonneg h.1 h.2

/-- Strict positivity `0 < Real.logMeanExt r s` for `0 < r` and `0 < s`. -/
theorem logMeanExt_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : 0 < logMeanExt r s := by
  rw [logMeanExt_of_pos hr hs]; exact logMean_pos hr hs

/-- On `[0, ∞)`, `Real.logMeanExt 1 t` agrees with `Real.logMean 1 t`. -/
theorem logMeanExt_one_eq_logMean {t : ℝ} (ht : 0 ≤ t) : logMeanExt 1 t = logMean 1 t := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · rw [logMeanExt_zero_right, logMean_of_ne one_ne_zero]; simp
  · exact logMeanExt_of_pos zero_lt_one ht0

private lemma tendsto_logMeanExt_zero_of_pos {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Tendsto (fun p : ℝ × ℝ ↦ logMeanExt p.1 p.2) (𝓝 (0, t₀)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨K, hK⟩ : ∃ K : ℝ, 0 < K ∧ K < t₀ / 2 ∧
      2 * t₀ / (Real.log (t₀ / 2) - Real.log K) < ε := by
    have htend : Tendsto (fun u : ℝ ↦ 2 * t₀ / (Real.log (t₀ / 2) - Real.log u))
        (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds.div_atTop <| by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_left _ (Real.log (t₀ / 2))
        (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    obtain ⟨K, hKm⟩ := Filter.nonempty_of_mem (inter_mem
      (Ioo_mem_nhdsGT (by positivity : 0 < t₀ / 2)) (htend.eventually (gt_mem_nhds hε)))
    exact ⟨K, hKm.1.1, hKm.1.2, hKm.2⟩
  set δ := min (t₀ / 2) (K / 2)
  refine Metric.eventually_nhds_iff.mpr
    ⟨δ, lt_min (by positivity) (by linarith [hK.1]), fun {p} hp ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (logMeanExt_nonneg p.1 p.2)]
  by_cases hpos : p.1 ≤ 0 ∨ p.2 ≤ 0; · simp [logMeanExt_def, hpos, hε]
  push Not at hpos; have hdist : dist p (0, t₀) < δ := hp
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero] at hdist
  have hδK : δ ≤ K / 2 := min_le_right _ _
  have hδt : δ ≤ t₀ / 2 := min_le_left _ _
  have hp1 : p.1 < K := by have h1 := (le_abs_self p.1).trans_lt hdist.1; linarith [hK.1]
  have hp2_lo : t₀ / 2 ≤ p.2 := by linarith [(abs_lt.mp hdist.2).1]
  have hp2_hi : p.2 ≤ 2 * t₀ := by linarith [(abs_lt.mp hdist.2).2]
  have hlog_den : 0 < Real.log (t₀ / 2) - Real.log K := sub_pos.mpr (Real.log_lt_log hK.1 hK.2.1)
  have hlog_p : Real.log (t₀ / 2) - Real.log K < Real.log p.2 - Real.log p.1 := by
    have h1 := Real.log_lt_log hpos.1 hp1
    have h2 := Real.log_le_log (by positivity : 0 < t₀ / 2) hp2_lo; linarith
  have hbound : logMeanExt p.1 p.2 ≤ 2 * t₀ / (Real.log (t₀ / 2) - Real.log K) := by
    rw [logMeanExt_of_pos hpos.1 hpos.2,
      logMean_of_ne (lt_trans hp1 (lt_of_lt_of_le hK.2.1 hp2_lo)).ne,
      ← neg_sub p.2 p.1, ← neg_sub (Real.log p.2) (Real.log p.1), neg_div_neg_eq]
    exact (div_le_div_of_nonneg_right (by linarith [hpos.1]) (lt_trans hlog_den hlog_p).le).trans
      (div_le_div_of_nonneg_left (by positivity) hlog_den hlog_p.le)
  exact lt_of_le_of_lt hbound hK.2.2

private lemma tendsto_logMeanExt_zero_zero :
    Tendsto (fun p : ℝ × ℝ ↦ logMeanExt p.1 p.2) (𝓝 (0, 0)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  refine Metric.eventually_nhds_iff.mpr ⟨ε / 2, by positivity, fun {p} hp ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (logMeanExt_nonneg p.1 p.2)]
  by_cases hpos : p.1 ≤ 0 ∨ p.2 ≤ 0; · simp [logMeanExt_def, hpos, hε]
  push Not at hpos; have hdist : dist p (0, 0) < ε / 2 := hp
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at hdist
  have hp1 : p.1 < ε / 2 := (le_abs_self p.1).trans_lt hdist.1
  have hp2 : p.2 < ε / 2 := (le_abs_self p.2).trans_lt hdist.2
  rw [logMeanExt_of_pos hpos.1 hpos.2]
  exact (logMean_le_arithMean hpos.1 hpos.2).trans_lt (by linarith)

/-- Joint continuity of `Real.logMeanExt` on `[0, ∞) × [0, ∞)`. -/
theorem continuousOn_logMeanExt :
    ContinuousOn (fun p : ℝ × ℝ ↦ logMeanExt p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) := by
  intro p hp
  rcases eq_or_lt_of_le hp.1 with hp1 | hp1 <;> rcases eq_or_lt_of_le hp.2 with hp2 | hp2
  · rw [ContinuousWithinAt, show p = (0, 0) from Prod.ext hp1.symm hp2.symm, logMeanExt_zero_left]
    exact tendsto_logMeanExt_zero_zero.mono_left nhdsWithin_le_nhds
  · rw [ContinuousWithinAt, show p = (0, p.2) from Prod.ext hp1.symm rfl, logMeanExt_zero_left]
    exact (tendsto_logMeanExt_zero_of_pos hp2).mono_left nhdsWithin_le_nhds
  · rw [ContinuousWithinAt, show p = (p.1, 0) from Prod.ext rfl hp2.symm, logMeanExt_zero_right,
      show (fun q : ℝ × ℝ ↦ logMeanExt q.1 q.2) = fun q ↦ logMeanExt q.2 q.1 from
        funext fun q ↦ logMeanExt_comm q.1 q.2]
    exact ((tendsto_logMeanExt_zero_of_pos hp1).comp
      ((continuous_snd.prodMk continuous_fst).continuousAt (x := (p.1, 0))).tendsto).mono_left
      nhdsWithin_le_nhds
  · have hev : (fun q : ℝ × ℝ ↦ logMeanExt q.1 q.2) =ᶠ[𝓝 p] fun q ↦ logMean q.1 q.2 := by
      filter_upwards [(isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hp1, hp2⟩] with q hq
      exact logMeanExt_of_pos hq.1 hq.2
    exact ((continuousOn_logMean.continuousAt
      ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hp1, hp2⟩)).congr_of_eventuallyEq
      hev).continuousWithinAt

/-- Continuity of `t ↦ Real.logMean 1 t` on `[0, ∞)` (which agrees with `Real.logMeanExt 1 t` on
`[0, ∞)` via the boundary convention at `0`; prefer `Real.continuousOn_logMeanExt` to avoid relying
on junk values at `0`). -/
theorem continuousOn_logMean_one : ContinuousOn (fun t : ℝ ↦ logMean 1 t) (Set.Ici 0) :=
  (continuousOn_logMeanExt.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ ht ↦ ⟨zero_le_one, ht⟩).congr fun _ ht ↦ (logMeanExt_one_eq_logMean ht).symm

end Real

/-! ### Operator Monotone Functions on PSD and PD Matrices -/

namespace Matrix

section OperatorMonotone

/-- A function `f : ℝ → ℝ` is **operator monotone** on `[0, ∞)` if for all `k` and PSD matrices
`A ≤ B` in `Matrix (Fin k) (Fin k) ℂ`, `cfc f A ≤ cfc f B`. -/
@[expose]
def IsOperatorMonotone (f : ℝ → ℝ) : Prop :=
  ∀ (k : ℕ) (A B : Matrix (Fin k) (Fin k) ℂ),
    A.PosSemidef → B.PosSemidef → A ≤ B → cfc f A ≤ cfc f B

/-- Definitional expansion of `Matrix.IsOperatorMonotone`. -/
theorem isOperatorMonotone_def (f : ℝ → ℝ) :
    IsOperatorMonotone f ↔ ∀ (k : ℕ) (A B : Matrix (Fin k) (Fin k) ℂ),
      A.PosSemidef → B.PosSemidef → A ≤ B → cfc f A ≤ cfc f B := Iff.rfl

/-- Characterization of `Matrix.IsOperatorMonotone`. -/
theorem isOperatorMonotone_iff (f : ℝ → ℝ) :
    IsOperatorMonotone f ↔ ∀ (k : ℕ) (A B : Matrix (Fin k) (Fin k) ℂ),
      A.PosSemidef → B.PosSemidef → A ≤ B → cfc f A ≤ cfc f B := Iff.rfl

/-- A function `h : ℝ → ℝ` is **operator monotone on `(0, ∞)`** if for all `k` and PD matrices
`A ≤ B` in `Matrix (Fin k) (Fin k) ℂ`, `cfc h A ≤ cfc h B`. -/
@[expose]
def IsOperatorMonotoneOnPos (h : ℝ → ℝ) : Prop :=
  ∀ (k : ℕ) (A B : Matrix (Fin k) (Fin k) ℂ),
    A.PosDef → B.PosDef → A ≤ B → cfc h A ≤ cfc h B

/-- Definitional expansion of `Matrix.IsOperatorMonotoneOnPos`. -/
theorem isOperatorMonotoneOnPos_def (h : ℝ → ℝ) :
    IsOperatorMonotoneOnPos h ↔ ∀ (k : ℕ) (A B : Matrix (Fin k) (Fin k) ℂ),
      A.PosDef → B.PosDef → A ≤ B → cfc h A ≤ cfc h B := Iff.rfl

/-- Characterization of `Matrix.IsOperatorMonotoneOnPos`. -/
theorem isOperatorMonotoneOnPos_iff (h : ℝ → ℝ) :
    IsOperatorMonotoneOnPos h ↔ ∀ (k : ℕ) (A B : Matrix (Fin k) (Fin k) ℂ),
      A.PosDef → B.PosDef → A ≤ B → cfc h A ≤ cfc h B := Iff.rfl

/-- Operator monotonicity on `[0, ∞)` restricts to operator monotonicity on `(0, ∞)`. -/
theorem IsOperatorMonotone.isOperatorMonotoneOnPos {f : ℝ → ℝ} (hf : IsOperatorMonotone f) :
    IsOperatorMonotoneOnPos f := fun k A B hA hB hab ↦ hf k A B hA.posSemidef hB.posSemidef hab

private def reindexStarAlgEquivAux {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) : Matrix ι ι ℂ ≃⋆ₐ[ℝ] Matrix κ κ ℂ where
  __ := Matrix.reindexAlgEquiv ℝ ℂ e
  map_smul' _ _ := rfl
  map_star' _ := rfl

private lemma reindexStarAlgEquivAux_le_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {A B : Matrix ι ι ℂ} :
    reindexStarAlgEquivAux e A ≤ reindexStarAlgEquivAux e B ↔ A ≤ B := by
  rw [Matrix.le_iff, Matrix.le_iff, ← map_sub]; exact posSemidef_submatrix_equiv e.symm

private lemma reindexStarAlgEquivAux_cfc {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (f : ℝ → ℝ) {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) :
    reindexStarAlgEquivAux e (cfc f A) = cfc f (reindexStarAlgEquivAux e A) :=
  StarAlgHomClass.map_cfc (reindexStarAlgEquivAux e) f A (A.finite_real_spectrum.continuousOn f)
    (continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply (e.symm j)).comp (continuous_apply (e.symm i)))
    hA.isSelfAdjoint (hA.submatrix e.symm).isSelfAdjoint

/-- Transfer of operator monotonicity on `[0, ∞)` to arbitrary finite index types `[Fintype ι]`. -/
theorem IsOperatorMonotone.cfc_le_cfc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → ℝ} (hf : IsOperatorMonotone f) {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hab : A ≤ B) : cfc f A ≤ cfc f B := by
  have hB : B.PosSemidef := nonneg_iff_posSemidef.mp (hA.nonneg.trans hab)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rw [← reindexStarAlgEquivAux_le_iff e, reindexStarAlgEquivAux_cfc e f hA.isHermitian,
    reindexStarAlgEquivAux_cfc e f hB.isHermitian]
  exact hf (Fintype.card ι) _ _ ((posSemidef_submatrix_equiv e.symm).mpr hA)
    ((posSemidef_submatrix_equiv e.symm).mpr hB) ((reindexStarAlgEquivAux_le_iff e).mpr hab)

/-- `MonotoneOn` packaging of `Matrix.IsOperatorMonotone` on `{A | A.PosSemidef}`. -/
theorem IsOperatorMonotone.monotoneOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → ℝ} (hf : IsOperatorMonotone f) :
    MonotoneOn (cfc f : Matrix ι ι ℂ → Matrix ι ι ℂ) {A | A.PosSemidef} :=
  fun _ hA _ _ hab ↦ hf.cfc_le_cfc hA hab

/-- Transfer of operator monotonicity on `(0, ∞)` to arbitrary finite index types `[Fintype ι]`. -/
theorem IsOperatorMonotoneOnPos.cfc_le_cfc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : ℝ → ℝ} (hh : IsOperatorMonotoneOnPos h) {A B : Matrix ι ι ℂ}
    (hA : A.PosDef) (hab : A ≤ B) : cfc h A ≤ cfc h B := by
  have hB : B.PosDef := by
    simpa only [add_sub_cancel] using hA.add_posSemidef (Matrix.le_iff.mp hab)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rw [← reindexStarAlgEquivAux_le_iff e, reindexStarAlgEquivAux_cfc e h hA.isHermitian,
    reindexStarAlgEquivAux_cfc e h hB.isHermitian]
  exact hh (Fintype.card ι) _ _ (hA.submatrix e.symm.injective) (hB.submatrix e.symm.injective)
    ((reindexStarAlgEquivAux_le_iff e).mpr hab)

/-- `MonotoneOn` packaging of `Matrix.IsOperatorMonotoneOnPos` on `{A | A.PosDef}`. -/
theorem IsOperatorMonotoneOnPos.monotoneOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : ℝ → ℝ} (hh : IsOperatorMonotoneOnPos h) :
    MonotoneOn (cfc h : Matrix ι ι ℂ → Matrix ι ι ℂ) {A | A.PosDef} :=
  fun _ hA _ _ hab ↦ hh.cfc_le_cfc hA hab

private lemma posDef_add_smul_one {ι : Type*} [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (M + ε • (1 : Matrix ι ι ℂ)).PosDef :=
  PosDef.posSemidef_add hM ((Matrix.PosDef.one (n := ι) (R := ℂ)).smul hε)

private lemma tendsto_cfc_of_continuousOn_Ici {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0)) {P : ℝ → Matrix ι ι ℂ} {M : Matrix ι ι ℂ}
    (hM : M.PosSemidef) (hP_psd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (P ε).PosSemidef)
    (hP_tend : Tendsto P (𝓝[>] 0) (𝓝 M)) :
    Tendsto (fun ε : ℝ ↦ cfc f (P ε)) (𝓝[>] 0) (𝓝 (cfc f M)) := by
  let g : ℝ → ℝ := fun t ↦ f (max t 0)
  have hg_cont : Continuous g :=
    hf_cont.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
  have hcfc_eq : ∀ {X : Matrix ι ι ℂ}, X.PosSemidef → cfc f X = cfc g X := fun {X} hX ↦
    cfc_congr fun t ht ↦ by simp [g, max_eq_left (spectrum_nonneg_of_nonneg hX.nonneg ht)]
  have hwithin : Tendsto P (𝓝[>] 0) (𝓝[{X : Matrix ι ι ℂ | X.IsHermitian}] M) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hP_tend
      (hP_psd.mono fun _ h ↦ h.isHermitian)
  have hcont := ((TauCeti.continuousOn_matrix_cfc (n := ι) (𝕜 := ℂ) hg_cont) M
    hM.isHermitian).tendsto.comp hwithin
  rw [hcfc_eq hM]; exact hcont.congr' (hP_psd.mono fun _ h ↦ (hcfc_eq h).symm)

/-- **Extension from `(0, ∞)` to `[0, ∞)`**: continuity on `[0, ∞)` and operator monotonicity on
positive definite matrices imply operator monotonicity on all positive semidefinite matrices. -/
theorem isOperatorMonotone_of_continuousOn {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_pos : IsOperatorMonotoneOnPos f) : IsOperatorMonotone f := by
  intro k A B hA hB hab
  have htend : ∀ {M : Matrix (Fin k) (Fin k) ℂ}, M.PosSemidef →
      Tendsto (fun ε : ℝ ↦ cfc f (M + ε • (1 : Matrix (Fin k) (Fin k) ℂ)))
        (𝓝[>] 0) (𝓝 (cfc f M)) := fun {M} hM ↦
    tendsto_cfc_of_continuousOn_Ici hf_cont hM
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using
        (posDef_add_smul_one hM hε).posSemidef)
      (by have h0 : Continuous (fun ε : ℝ ↦ M + ε • (1 : Matrix (Fin k) (Fin k) ℂ)) := by fun_prop
          simpa using (h0.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
  refine le_of_tendsto_of_tendsto (htend hA) (htend hB) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact hf_pos k _ _ (posDef_add_smul_one hA hε) (posDef_add_smul_one hB hε) (add_le_add_left hab _)

private lemma cfc_smul_one_fin_one (f : ℝ → ℝ) (r : ℝ) :
    cfc f (r • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = (f r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  rw [← Algebra.algebraMap_eq_smul_one (R := ℝ) (A := Matrix (Fin 1) (Fin 1) ℂ) r,
    cfc_algebraMap r f, Algebra.algebraMap_eq_smul_one]; rfl

private lemma smul_one_le_smul_one_fin_one_iff {a b : ℝ} :
    (a : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ≤ (b : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ↔
      a ≤ b := by
  constructor
  · intro h; have hdiag := (Matrix.le_iff.mp h).diag_nonneg (i := (0 : Fin 1))
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_sub, RCLike.nonneg_iff] at hdiag
    have hre : 0 ≤ b - a := by simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hdiag.1
    linarith
  · intro h; rw [Matrix.le_iff]
    have hsub : (b : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - (a : ℂ) • 1 = (b - a) • 1 := by
      ext i j; fin_cases i; fin_cases j; simp [Complex.real_smul]
    rw [hsub]; exact (Matrix.PosDef.one (n := Fin 1) (R := ℂ)).posSemidef.smul (sub_nonneg.mpr h)

/-- Scalar monotonicity on `[0, ∞)` for any operator monotone function. -/
theorem IsOperatorMonotone.monotoneOn_Ici {f : ℝ → ℝ} (hf : IsOperatorMonotone f) :
    MonotoneOn f (Set.Ici 0) := fun a ha b hb hab ↦ by
  have hle := hf 1 (a • 1) (b • 1) ((Matrix.PosDef.one (n := Fin 1) (R := ℂ)).posSemidef.smul ha)
    ((Matrix.PosDef.one (n := Fin 1) (R := ℂ)).posSemidef.smul hb)
    (by rw [Matrix.le_iff, ← sub_smul]
        exact (Matrix.PosDef.one (n := Fin 1) (R := ℂ)).posSemidef.smul (sub_nonneg.mpr hab))
  rwa [cfc_smul_one_fin_one f a, cfc_smul_one_fin_one f b, smul_one_le_smul_one_fin_one_iff] at hle

/-- Scalar monotonicity on `(0, ∞)` for any function operator monotone on `(0, ∞)`. -/
theorem IsOperatorMonotoneOnPos.monotoneOn_Ioi {h : ℝ → ℝ} (hh : IsOperatorMonotoneOnPos h) :
    MonotoneOn h (Set.Ioi 0) := fun a ha b hb hab ↦ by
  have hle := hh 1 (a • 1) (b • 1) ((Matrix.PosDef.one (n := Fin 1) (R := ℂ)).smul ha)
    ((Matrix.PosDef.one (n := Fin 1) (R := ℂ)).smul hb)
    (by rw [Matrix.le_iff, ← sub_smul]
        exact (Matrix.PosDef.one (n := Fin 1) (R := ℂ)).posSemidef.smul (sub_nonneg.mpr hab))
  rwa [cfc_smul_one_fin_one h a, cfc_smul_one_fin_one h b, smul_one_le_smul_one_fin_one_iff] at hle

/-- Constant functions are operator monotone. -/
theorem isOperatorMonotone_const (c : ℝ) : IsOperatorMonotone (fun _ ↦ c) := fun _ A B hA hB _ ↦ by
  rw [cfc_const c A hA.isHermitian.isSelfAdjoint, cfc_const c B hB.isHermitian.isSelfAdjoint]

/-- Constant functions are operator monotone on `(0, ∞)`. -/
theorem isOperatorMonotoneOnPos_const (c : ℝ) : IsOperatorMonotoneOnPos (fun _ ↦ c) :=
  (isOperatorMonotone_const c).isOperatorMonotoneOnPos

/-- The identity function is operator monotone. -/
theorem isOperatorMonotone_id : IsOperatorMonotone id := fun _ A B hA hB hab ↦ by
  rwa [cfc_id ℝ A hA.isHermitian.isSelfAdjoint, cfc_id ℝ B hB.isHermitian.isSelfAdjoint]

/-- The identity function is operator monotone on `(0, ∞)`. -/
theorem isOperatorMonotoneOnPos_id : IsOperatorMonotoneOnPos id :=
  isOperatorMonotone_id.isOperatorMonotoneOnPos

/-- Nonnegative scalar multiples preserve `Matrix.IsOperatorMonotone`. -/
theorem IsOperatorMonotone.const_mul {f : ℝ → ℝ} (hf : IsOperatorMonotone f)
    {c : ℝ} (hc : 0 ≤ c) : IsOperatorMonotone (fun t ↦ c * f t) := fun k A B hA hB hab ↦ by
  rw [cfc_const_mul c f A (A.finite_real_spectrum.continuousOn f),
    cfc_const_mul c f B (B.finite_real_spectrum.continuousOn f)]
  exact smul_le_smul_of_nonneg_left (hf k A B hA hB hab) hc

/-- Nonnegative scalar multiples preserve `Matrix.IsOperatorMonotoneOnPos`. -/
theorem IsOperatorMonotoneOnPos.const_mul {h : ℝ → ℝ} (hh : IsOperatorMonotoneOnPos h)
    {c : ℝ} (hc : 0 ≤ c) : IsOperatorMonotoneOnPos (fun t ↦ c * h t) := fun k A B hA hB hab ↦ by
  rw [cfc_const_mul c h A (A.finite_real_spectrum.continuousOn h),
    cfc_const_mul c h B (B.finite_real_spectrum.continuousOn h)]
  exact smul_le_smul_of_nonneg_left (hh k A B hA hB hab) hc

/-- Pointwise sums preserve `Matrix.IsOperatorMonotone`. -/
theorem IsOperatorMonotone.add {f g : ℝ → ℝ} (hf : IsOperatorMonotone f)
    (hg : IsOperatorMonotone g) : IsOperatorMonotone (fun t ↦ f t + g t) := fun k A B hA hB hab ↦ by
  rw [cfc_add A f g (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
    cfc_add B f g (B.finite_real_spectrum.continuousOn _) (B.finite_real_spectrum.continuousOn _)]
  exact add_le_add (hf k A B hA hB hab) (hg k A B hA hB hab)

/-- Pointwise sums preserve `Matrix.IsOperatorMonotoneOnPos`. -/
theorem IsOperatorMonotoneOnPos.add {f g : ℝ → ℝ} (hf : IsOperatorMonotoneOnPos f)
    (hg : IsOperatorMonotoneOnPos g) :
    IsOperatorMonotoneOnPos (fun t ↦ f t + g t) := fun k A B hA hB hab ↦ by
  rw [cfc_add A f g (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
    cfc_add B f g (B.finite_real_spectrum.continuousOn _) (B.finite_real_spectrum.continuousOn _)]
  exact add_le_add (hf k A B hA hB hab) (hg k A B hA hB hab)

/-- Congruence on `[0, ∞)` preserves `Matrix.IsOperatorMonotone`. -/
theorem IsOperatorMonotone.congr_Ici {f g : ℝ → ℝ} (hf : IsOperatorMonotone f)
    (hfg : Set.EqOn f g (Set.Ici 0)) : IsOperatorMonotone g := fun k A B hA hB hab ↦ by
  rw [cfc_congr fun t ht ↦ (hfg (spectrum_nonneg_of_nonneg hA.nonneg ht)).symm,
    cfc_congr fun t ht ↦ (hfg (spectrum_nonneg_of_nonneg hB.nonneg ht)).symm]
  exact hf k A B hA hB hab

/-- Congruence on `(0, ∞)` preserves `Matrix.IsOperatorMonotoneOnPos`. -/
theorem IsOperatorMonotoneOnPos.congr_Ioi {f g : ℝ → ℝ} (hf : IsOperatorMonotoneOnPos f)
    (hfg : Set.EqOn f g (Set.Ioi 0)) : IsOperatorMonotoneOnPos g := fun k A B hA hB hab ↦ by
  rw [cfc_congr fun t ht ↦ (hfg (hA.isStrictlyPositive.spectrum_pos ht)).symm,
    cfc_congr fun t ht ↦ (hfg (hB.isStrictlyPositive.spectrum_pos ht)).symm]
  exact hf k A B hA hB hab

private lemma cfc_neg_add_inv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {t : ℝ} (ht_pos : ∀ r ∈ spectrum ℝ M, 0 < r + t) :
    cfc (fun r : ℝ ↦ -(r + t)⁻¹) M = -(M + t • (1 : Matrix ι ι ℂ))⁻¹ := by
  have hfin : (spectrum ℝ M).Finite := M.finite_real_spectrum
  have hsum : M + t • (1 : Matrix ι ι ℂ) = cfc (fun r : ℝ ↦ r + t) M := by
    rw [cfc_add M (fun r : ℝ ↦ r) (fun _ : ℝ ↦ t) (hfin.continuousOn _) (hfin.continuousOn _),
      cfc_id' ℝ M hM.isSelfAdjoint, cfc_const t M hM.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  rw [hsum, Matrix.nonsing_inv_eq_ringInverse, cfc_neg (fun r : ℝ ↦ (r + t)⁻¹) M,
    ← cfc_inv (fun r : ℝ ↦ r + t) M (fun r hr ↦ (ht_pos r hr).ne') (hfin.continuousOn _)
      hM.isSelfAdjoint]

/-- For `t ≥ 0`, `r ↦ -(r + t)⁻¹` is operator monotone on `(0, ∞)`. -/
theorem isOperatorMonotoneOnPos_neg_add_inv {t : ℝ} (ht : 0 ≤ t) :
    IsOperatorMonotoneOnPos (fun r : ℝ ↦ -(r + t)⁻¹) := fun k A B hA hB hab ↦ by
  have hAt : (A + t • (1 : Matrix (Fin k) (Fin k) ℂ)).PosDef :=
    hA.add_posSemidef ((Matrix.PosDef.one (n := Fin k) (R := ℂ)).posSemidef.smul ht)
  rw [cfc_neg_add_inv_eq hA.isHermitian fun r hr ↦
      add_pos_of_pos_of_nonneg (hA.isStrictlyPositive.spectrum_pos hr) ht,
    cfc_neg_add_inv_eq hB.isHermitian fun r hr ↦
      add_pos_of_pos_of_nonneg (hB.isStrictlyPositive.spectrum_pos hr) ht,
    Matrix.le_iff, sub_neg_eq_add, neg_add_eq_sub, ← Matrix.le_iff]
  exact hAt.inv_le_inv (add_le_add_left hab (t • (1 : Matrix (Fin k) (Fin k) ℂ)))

/-- For `t > 0`, `r ↦ -(r + t)⁻¹` is operator monotone on `[0, ∞)`. -/
theorem isOperatorMonotone_neg_add_inv {t : ℝ} (ht : 0 < t) :
    IsOperatorMonotone (fun r : ℝ ↦ -(r + t)⁻¹) := by
  have hcont : ContinuousOn (fun r : ℝ ↦ -(r + t)⁻¹) (Set.Ici (0 : ℝ)) :=
    ((continuousOn_id.add continuousOn_const).inv₀
      fun r (hr : 0 ≤ r) ↦ by dsimp only [Pi.add_apply, id_eq]; linarith).neg
  exact isOperatorMonotone_of_continuousOn hcont (isOperatorMonotoneOnPos_neg_add_inv ht.le)

/-- For `t > 0`, `r ↦ r / (r + t)` is operator monotone on `[0, ∞)`. -/
theorem isOperatorMonotone_div_add {t : ℝ} (ht : 0 < t) :
    IsOperatorMonotone (fun r : ℝ ↦ r / (r + t)) := by
  refine ((isOperatorMonotone_const 1).add
    ((isOperatorMonotone_neg_add_inv ht).const_mul ht.le)).congr_Ici fun r hr ↦ ?_
  have hr0 : 0 ≤ r := hr; have hrt : r + t ≠ 0 := by linarith
  dsimp only; field_simp [hrt]; ring

/-- **Löwner–Heinz theorem**: for `s ∈ [0, 1]`, `t ↦ t ^ s` is operator monotone on `[0, ∞)`. -/
theorem isOperatorMonotone_rpow {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IsOperatorMonotone (fun t : ℝ ↦ t ^ s) := fun k A B hA hB hab ↦ by
  open scoped Matrix.Norms.L2Operator in
  rw [← CFC.rpow_eq_cfc_real hA.nonneg, ← CFC.rpow_eq_cfc_real hB.nonneg]
  exact CFC.rpow_le_rpow ⟨hs0, hs1⟩ hab

/-- `Real.sqrt` is operator monotone on `[0, ∞)`. -/
theorem isOperatorMonotone_sqrt : IsOperatorMonotone Real.sqrt :=
  (isOperatorMonotone_rpow (by norm_num) (by norm_num)).congr_Ici fun t _ ↦
    (Real.sqrt_eq_rpow t).symm

/-- `Real.log` is operator monotone on `(0, ∞)`. -/
theorem isOperatorMonotoneOnPos_log : IsOperatorMonotoneOnPos Real.log := fun k A _ hA _ hab ↦ by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix (Fin k) (Fin k) ℂ) := Matrix.l2OpNormedAlgebraReal
  exact CFC.log_le_log hab hA.isStrictlyPositive

private lemma re_dotProduct_cfc_eq_sum {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ}
    (hM : M.IsHermitian) (f : ℝ → ℝ) (x : Fin k → ℂ) :
    RCLike.re (star x ⬝ᵥ cfc f M *ᵥ x) = ∑ i, f (hM.eigenvalues i) *
      ‖((hM.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)ᴴ *ᵥ x) i‖ ^ 2 := by
  rw [hM.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  set W : Matrix (Fin k) (Fin k) ℂ := ↑hM.eigenvectorUnitary
  have hvec : star x ᵥ* W = star (Wᴴ *ᵥ x) := by
    ext p; simp [vecMul, dotProduct, mulVec, conjTranspose_apply, mul_comm]
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hvec]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Function.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
    RCLike.ofReal_re]

/-- `t ↦ Real.logMean 1 t` is operator monotone on `(0, ∞)`. -/
theorem isOperatorMonotoneOnPos_logMean_one :
    IsOperatorMonotoneOnPos (fun t : ℝ ↦ Real.logMean 1 t) := by
  intro k A B hA hB hab; rw [Matrix.le_iff]
  have hH : (cfc (fun t : ℝ ↦ Real.logMean 1 t) B -
      cfc (fun t : ℝ ↦ Real.logMean 1 t) A).IsHermitian :=
    (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)).sub
      (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦
    RCLike.nonneg_iff.mpr ⟨?_, hH.im_star_dotProduct_mulVec_self x⟩
  simp only [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg]
  have hquad_eq : ∀ {M : Matrix (Fin k) (Fin k) ℂ} (hM : M.PosDef),
      RCLike.re (star x ⬝ᵥ cfc (fun t : ℝ ↦ Real.logMean 1 t) M *ᵥ x) =
        ∫ s in (0 : ℝ)..1, RCLike.re (star x ⬝ᵥ cfc (fun t : ℝ ↦ t ^ s) M *ᵥ x) := by
    intro M hM
    let w : Fin k → ℝ := fun i ↦
      ‖((hM.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)ᴴ *ᵥ x) i‖ ^ 2
    rw [re_dotProduct_cfc_eq_sum hM.isHermitian]
    calc ∑ i, Real.logMean 1 (hM.isHermitian.eigenvalues i) * w i
        = ∑ i, ∫ s in (0 : ℝ)..1, hM.isHermitian.eigenvalues i ^ s * w i :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Real.logMean_eq_integral zero_lt_one (hM.eigenvalues_pos i)]
            simp only [Real.one_rpow, one_mul, intervalIntegral.integral_mul_const]
      _ = ∫ s in (0 : ℝ)..1, ∑ i, hM.isHermitian.eigenvalues i ^ s * w i :=
          (intervalIntegral.integral_finsetSum (s := Finset.univ) fun i _ ↦
            (((Real.continuous_const_rpow (hM.eigenvalues_pos i).ne')).mul
              continuous_const).intervalIntegrable 0 1).symm
      _ = ∫ s in (0 : ℝ)..1, RCLike.re (star x ⬝ᵥ cfc (fun t : ℝ ↦ t ^ s) M *ᵥ x) :=
          intervalIntegral.integral_congr fun s _ ↦
            (re_dotProduct_cfc_eq_sum hM.isHermitian (fun t : ℝ ↦ t ^ s) x).symm
  have hint : ∀ {M : Matrix (Fin k) (Fin k) ℂ} (hM : M.PosDef), IntervalIntegrable
      (fun s : ℝ ↦ RCLike.re (star x ⬝ᵥ cfc (fun t : ℝ ↦ t ^ s) M *ᵥ x)) volume 0 1 := by
    intro M hM
    rw [show (fun s : ℝ ↦ RCLike.re (star x ⬝ᵥ cfc (fun t : ℝ ↦ t ^ s) M *ᵥ x)) = fun s ↦
        ∑ i, hM.isHermitian.eigenvalues i ^ s *
          ‖((hM.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)ᴴ *ᵥ x) i‖ ^ 2 from
        funext fun s ↦ re_dotProduct_cfc_eq_sum hM.isHermitian _ x]
    exact (continuous_finsetSum Finset.univ fun i _ ↦
      ((Real.continuous_const_rpow (hM.eigenvalues_pos i).ne')).mul
        continuous_const).intervalIntegrable 0 1
  rw [hquad_eq hA, hquad_eq hB]
  refine intervalIntegral.integral_mono_on zero_le_one (hint hA) (hint hB) fun s hs ↦ ?_
  have hnn := (Matrix.le_iff.mp
    (isOperatorMonotone_rpow hs.1 hs.2 k A B hA.posSemidef hB.posSemidef hab)).re_dotProduct_nonneg
    x
  simp only [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at hnn; exact hnn

/-- `t ↦ Real.logMean 1 t` is operator monotone on `[0, ∞)` (prefer
`Matrix.isOperatorMonotone_logMeanExt_one` to avoid relying on junk values of `Real.logMean` at
`0`). -/
theorem isOperatorMonotone_logMean_one : IsOperatorMonotone (fun t : ℝ ↦ Real.logMean 1 t) :=
  isOperatorMonotone_of_continuousOn Real.continuousOn_logMean_one
    isOperatorMonotoneOnPos_logMean_one

/-- `t ↦ Real.logMeanExt 1 t` is operator monotone on `[0, ∞)`. -/
theorem isOperatorMonotone_logMeanExt_one :
    IsOperatorMonotone (fun t : ℝ ↦ Real.logMeanExt 1 t) :=
  isOperatorMonotone_of_continuousOn
    (Real.continuousOn_logMeanExt.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ ht ↦ ⟨zero_le_one, ht⟩)
    (isOperatorMonotoneOnPos_logMean_one.congr_Ioi fun _ ht ↦
      (Real.logMeanExt_of_pos zero_lt_one ht).symm)

end OperatorMonotone

/-! ### Hansen's Contraction Inequality, Operator Concavity, and Hilbert-Space Lifting -/

section HansenContraction

open scoped Matrix.Norms.L2Operator

private lemma re_dotProduct_conjTranspose_mul_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℂ) (x : κ → ℂ) :
    RCLike.re (star x ⬝ᵥ (Cᴴ * C) *ᵥ x) = ‖WithLp.toLp 2 (C *ᵥ x)‖ ^ 2 := by
  have hvec : star x ⬝ᵥ (Cᴴ * C) *ᵥ x = star (C *ᵥ x) ⬝ᵥ (C *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
  rw [hvec, dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp (C *ᵥ x) (C *ᵥ x),
    ← @inner_self_eq_norm_sq ℂ]

/-- `Cᴴ * C ≤ 1` in the Loewner order iff `‖C‖ ≤ 1` in the Euclidean `ℓ²` operator norm. -/
theorem conjTranspose_mul_self_le_one_iff_l2_opNorm_le_one {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] (C : Matrix ι κ ℂ) : Cᴴ * C ≤ 1 ↔ ‖C‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def C, ContinuousLinearMap.opNorm_le_iff zero_le_one, Matrix.le_iff]
  have hHerm : (1 - Cᴴ * C).IsHermitian :=
    isHermitian_one.sub (isHermitian_conjTranspose_mul_self C)
  rw [posSemidef_iff_dotProduct_mulVec, and_iff_right hHerm]
  have hrhs : ∀ x : κ → ℂ,
      RCLike.re (star x ⬝ᵥ (1 : Matrix κ κ ℂ) *ᵥ x) = ‖WithLp.toLp 2 x‖ ^ 2 := fun x ↦ by
    rw [one_mulVec, dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp x x,
      ← @inner_self_eq_norm_sq ℂ]
  constructor
  · intro h u; have hre := (RCLike.nonneg_iff.mp (h u.ofLp)).1
    rw [sub_mulVec, dotProduct_sub, map_sub, re_dotProduct_conjTranspose_mul_self, hrhs,
      sub_nonneg] at hre
    rw [one_mul]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hre
  · intro h x; have hle := h (WithLp.toLp 2 x); rw [one_mul] at hle
    refine RCLike.nonneg_iff.mpr ⟨?_, hHerm.im_star_dotProduct_mulVec_self x⟩
    rw [sub_mulVec, dotProduct_sub, map_sub, re_dotProduct_conjTranspose_mul_self, hrhs, sub_nonneg]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle

/-- For any rectangular complex matrix `C`, `Cᴴ * C ≤ 1` implies `C * Cᴴ ≤ 1`. -/
theorem mul_conjTranspose_self_le_one_of_conjTranspose_mul_self_le_one {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {C : Matrix ι κ ℂ}
    (hC : Cᴴ * C ≤ 1) : C * Cᴴ ≤ 1 := by
  have h1 : (Cᴴ)ᴴ * Cᴴ ≤ 1 := by
    rw [conjTranspose_mul_self_le_one_iff_l2_opNorm_le_one, Matrix.l2_opNorm_conjTranspose]
    exact (conjTranspose_mul_self_le_one_iff_l2_opNorm_le_one C).mp hC
  simpa only [conjTranspose_conjTranspose] using h1

private lemma cfc_fromBlocks_diagonal {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (f : ℝ → ℝ) {P : Matrix α α ℂ} {Q : Matrix β β ℂ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    cfc f (fromBlocks P (0 : Matrix α β ℂ) 0 Q) = fromBlocks (cfc f P) 0 0 (cfc f Q) := by
  set M : Matrix (α ⊕ β) (α ⊕ β) ℂ := fromBlocks P 0 0 Q
  set Z : Matrix (α ⊕ β) (α ⊕ β) ℂ := cfc f M
  have hM : M.IsHermitian := by simp [M, IsHermitian, fromBlocks_conjTranspose, hP.eq, hQ.eq]
  let J₁ : Matrix (α ⊕ β) α ℂ := fromRows 1 0; let J₂ : Matrix (α ⊕ β) β ℂ := fromRows 0 1
  have h1 : M * J₁ = J₁ * P := by
    ext (i | i) j <;> simp [M, J₁, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have h2 : M * J₂ = J₂ * Q := by
    ext (i | i) j <;> simp [M, J₂, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hZ1 := hM.cfc_mul_eq_mul_cfc hP h1 f; have hZ2 := hM.cfc_mul_eq_mul_cfc hQ h2 f
  rw [← fromBlocks_toBlocks Z, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; simpa [Z, J₁, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
      toBlocks₁₁] using congrFun₂ hZ1 (Sum.inl i) j
  · ext i j; simpa [Z, J₂, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
      toBlocks₁₂] using congrFun₂ hZ2 (Sum.inl i) j
  · ext i j; simpa [Z, J₁, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
      toBlocks₂₁] using congrFun₂ hZ1 (Sum.inr i) j
  · ext i j; simpa [Z, J₂, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
      toBlocks₂₂] using congrFun₂ hZ2 (Sum.inr i) j

/-- For a positive semidefinite complex matrix `M`, `CFC.sqrt M = cfc Real.sqrt M`. -/
theorem cfc_sqrt_eq_cfc_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) : CFC.sqrt M = cfc Real.sqrt M := by
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real NNReal.sqrt M]
  exact cfc_congr fun x hx ↦ by simp [Real.coe_toNNReal x (spectrum_nonneg_of_nonneg hM.nonneg hx)]

private lemma posSemidef_fromBlocks_diag {α β : Type*} [Finite α] [Finite β]
    {P : Matrix α α ℂ} {Q : Matrix β β ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (fromBlocks P (0 : Matrix α β ℂ) 0 Q).PosSemidef := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  let J₁ : Matrix (α ⊕ β) α ℂ := fromRows 1 0; let J₂ : Matrix (α ⊕ β) β ℂ := fromRows 0 1
  have h1 : J₁ * P * J₁ᴴ = fromBlocks P 0 0 0 := by
    ext (i | i) (j | j) <;> simp [J₁, Matrix.mul_apply, Matrix.one_apply]
  have h2 : J₂ * Q * J₂ᴴ = fromBlocks 0 0 0 Q := by
    ext (i | i) (j | j) <;> simp [J₂, Matrix.mul_apply, Matrix.one_apply]
  have hsum : fromBlocks P (0 : Matrix α β ℂ) 0 Q = fromBlocks P 0 0 0 + fromBlocks 0 0 0 Q := by
    ext (i | i) (j | j) <;> simp
  rw [hsum, ← h1, ← h2]
  exact (hP.mul_mul_conjTranspose_same J₁).add (hQ.mul_mul_conjTranspose_same J₂)

private lemma fromBlocks_sub {α β γ δ : Type*} (P₁ : Matrix α γ ℂ) (P₂ : Matrix α δ ℂ)
    (P₃ : Matrix β γ ℂ) (P₄ : Matrix β δ ℂ) (Q₁ : Matrix α γ ℂ) (Q₂ : Matrix α δ ℂ)
    (Q₃ : Matrix β γ ℂ) (Q₄ : Matrix β δ ℂ) :
    fromBlocks P₁ P₂ P₃ P₄ - fromBlocks Q₁ Q₂ Q₃ Q₄ =
      fromBlocks (P₁ - Q₁) (P₂ - Q₂) (P₃ - Q₃) (P₄ - Q₄) := by ext (i | i) (j | j) <;> rfl

/-- **Hansen's contraction inequality** (rectangular form): if `f : ℝ → ℝ` is continuous on
`[0, ∞)` with `0 ≤ f 0` and operator monotone, then for any `A.PosSemidef` and contraction
`C : Matrix ι κ ℂ` (`Cᴴ * C ≤ 1`), `Cᴴ * cfc f A * C ≤ cfc f (Cᴴ * A * C)`. -/
theorem IsOperatorMonotone.conjTranspose_mul_cfc_le_cfc_conjTranspose_mul
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {f : ℝ → ℝ} (hf : IsOperatorMonotone f) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf0 : 0 ≤ f 0) {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {C : Matrix ι κ ℂ}
    (hC : Cᴴ * C ≤ 1) : Cᴴ * cfc f A * C ≤ cfc f (Cᴴ * A * C) := by
  have h1CC : (1 - C * Cᴴ).PosSemidef :=
    Matrix.le_iff.mp (mul_conjTranspose_self_le_one_of_conjTranspose_mul_self_le_one hC)
  have h1CC' : (1 - Cᴴ * C).PosSemidef := Matrix.le_iff.mp hC
  set D : Matrix ι ι ℂ := CFC.sqrt (1 - C * Cᴴ); set E : Matrix κ κ ℂ := CFC.sqrt (1 - Cᴴ * C)
  have hD_psd : D.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hE_psd : E.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hDD : D * D = 1 - C * Cᴴ := CFC.sqrt_mul_sqrt_self _ h1CC.nonneg
  have hEE : E * E = 1 - Cᴴ * C := CFC.sqrt_mul_sqrt_self _ h1CC'.nonneg
  have hDC : D * C = C * E := by
    rw [show D = cfc Real.sqrt (1 - C * Cᴴ) from cfc_sqrt_eq_cfc_real h1CC,
      show E = cfc Real.sqrt (1 - Cᴴ * C) from cfc_sqrt_eq_cfc_real h1CC']
    exact h1CC.isHermitian.cfc_mul_eq_mul_cfc h1CC'.isHermitian
      (by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc])
      Real.sqrt
  have hCD : Cᴴ * D = E * Cᴴ := by
    simpa only [conjTranspose_mul, hD_psd.isHermitian.eq, hE_psd.isHermitian.eq] using
      congrArg conjTranspose hDC
  set U : Matrix (ι ⊕ κ) (κ ⊕ ι) ℂ := fromBlocks C D E (-Cᴴ)
  have hU_mul : U * Uᴴ = 1 := by
    rw [fromBlocks_conjTranspose, conjTranspose_neg, conjTranspose_conjTranspose,
      hD_psd.isHermitian.eq, hE_psd.isHermitian.eq, fromBlocks_multiply,
      show C * Cᴴ + D * D = 1 by rw [hDD, add_sub_cancel],
      show C * E + D * (-C) = 0 by rw [Matrix.mul_neg, hDC, add_neg_cancel],
      show E * Cᴴ + (-Cᴴ) * D = 0 by rw [Matrix.neg_mul, hCD, add_neg_cancel],
      show E * E + (-Cᴴ) * (-C) = 1 by
        rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hEE, sub_add_cancel], fromBlocks_one]
  have hU_mul' : Uᴴ * U = 1 := by
    rw [fromBlocks_conjTranspose, conjTranspose_neg, conjTranspose_conjTranspose,
      hD_psd.isHermitian.eq, hE_psd.isHermitian.eq, fromBlocks_multiply,
      show Cᴴ * C + E * E = 1 by rw [hEE, add_sub_cancel],
      show Cᴴ * D + E * (-Cᴴ) = 0 by rw [Matrix.mul_neg, hCD, add_neg_cancel],
      show D * C + (-C) * E = 0 by rw [Matrix.neg_mul, hDC, add_neg_cancel],
      show D * D + (-C) * (-Cᴴ) = 1 by
        rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hDD, sub_add_cancel], fromBlocks_one]
  set M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := fromBlocks A 0 0 0
  have hM : M.PosSemidef := posSemidef_fromBlocks_diag hA PosSemidef.zero
  set N : Matrix (κ ⊕ ι) (κ ⊕ ι) ℂ := Uᴴ * M * U
  have hN : N.PosSemidef := hM.conjTranspose_mul_mul_same U
  have hU_cfc : Uᴴ * cfc f M * U = cfc f N := by
    have hMU : M * U = U * N := by
      rw [show U * N = (U * Uᴴ) * (M * U) by simp only [N, Matrix.mul_assoc], hU_mul,
        Matrix.one_mul]
    calc Uᴴ * cfc f M * U = Uᴴ * (cfc f M * U) := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (U * cfc f N) := by rw [hM.isHermitian.cfc_mul_eq_mul_cfc hN.isHermitian hMU f]
      _ = cfc f N := by simp only [← Matrix.mul_assoc, hU_mul', Matrix.one_mul]
  have hcfc_M : cfc f M = fromBlocks (cfc f A) 0 0 (f 0 • (1 : Matrix κ κ ℂ)) := by
    rw [cfc_fromBlocks_diagonal f hA.isHermitian isHermitian_zero, cfc_apply_zero,
      Algebra.algebraMap_eq_smul_one]
  have hCAC_psd : (Cᴴ * A * C).PosSemidef := hA.conjTranspose_mul_mul_same C
  have hDAD_psd : (D * A * D).PosSemidef := by
    simpa only [hD_psd.isHermitian.eq] using hA.conjTranspose_mul_mul_same D
  have hstep : ∀ {ε : ℝ}, 0 < ε → Cᴴ * cfc f A * C ≤ cfc f ((1 + ε) • (Cᴴ * A * C)) := by
    intro ε hε
    set Mε : Matrix (κ ⊕ ι) (κ ⊕ ι) ℂ :=
      fromBlocks ((1 + ε) • (Cᴴ * A * C)) 0 0 ((1 + ε⁻¹) • (D * A * D))
    set r : ℂ := (((Real.sqrt ε)⁻¹ : ℝ) : ℂ)
    set X : Matrix (ι ⊕ κ) (κ ⊕ ι) ℂ := fromBlocks ((Real.sqrt ε : ℂ) • C) (-r • D) 0 0
    have hsq_eps : (Real.sqrt ε : ℂ) * (Real.sqrt ε : ℂ) = (ε : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hε.le]
    have hsq_inv : r * r = ((ε⁻¹ : ℝ) : ℂ) := by
      simp only [r, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hε.le]
    have hsq_cancel : (Real.sqrt ε : ℂ) * r = 1 := by
      simp only [r, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hε),
        Complex.ofReal_one]
    have hsq_cancel' : r * (Real.sqrt ε : ℂ) = 1 := by
      simp only [r, ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hε),
        Complex.ofReal_one]
    have hN_blocks : N = fromBlocks (Cᴴ * A * C) (Cᴴ * A * D) (D * A * C) (D * A * D) := by
      simp only [N, U, M, fromBlocks_conjTranspose, conjTranspose_neg,
        conjTranspose_conjTranspose, hD_psd.isHermitian.eq, hE_psd.isHermitian.eq,
        fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    have hX_conj : Xᴴ = fromBlocks ((Real.sqrt ε : ℂ) • Cᴴ) 0 (-r • D) 0 := by
      have hr : star (-r) = -r := by simp [r]
      have hs : star (Real.sqrt ε : ℂ) = (Real.sqrt ε : ℂ) := by simp
      simp only [X, fromBlocks_conjTranspose, conjTranspose_smul, conjTranspose_zero, hr, hs,
        hD_psd.isHermitian.eq]
    have hX_blocks : Xᴴ * M * X = fromBlocks ((ε : ℂ) • (Cᴴ * A * C)) (-(Cᴴ * A * D))
        (-(D * A * C)) (((ε⁻¹ : ℝ) : ℂ) • (D * A * D)) := by
      rw [hX_conj, fromBlocks_multiply, fromBlocks_multiply]
      simp only [Matrix.mul_zero, add_zero, fromBlocks_inj]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq_eps, Matrix.mul_assoc]
      · simp only [Matrix.smul_mul, Matrix.mul_smul, neg_smul, Matrix.mul_neg, smul_smul,
          hsq_cancel', one_smul, Matrix.mul_assoc]
      · simp only [Matrix.smul_mul, Matrix.mul_smul, neg_smul, smul_neg, Matrix.neg_mul,
          smul_smul, hsq_cancel, one_smul, Matrix.mul_assoc]
      · simp only [Matrix.smul_mul, Matrix.mul_smul, neg_smul, smul_neg, Matrix.mul_neg,
          Matrix.neg_mul, neg_neg, smul_smul, hsq_inv, Matrix.mul_assoc]
    have hdiff : Mε - N = Xᴴ * M * X := by
      rw [hN_blocks, hX_blocks, fromBlocks_sub]
      simp only [fromBlocks_inj, RCLike.real_smul_eq_coe_smul (K := ℂ), Complex.coe_algebraMap,
        Complex.ofReal_add, Complex.ofReal_one]
      refine ⟨?_, by rw [zero_sub], by rw [zero_sub], ?_⟩ <;>
        · rw [add_smul, one_smul, add_sub_cancel_left]
    have hcfc_le := hf.cfc_le_cfc hN (Matrix.le_iff.mpr (hdiff ▸ hM.conjTranspose_mul_mul_same X))
    rw [← hU_cfc, hcfc_M, cfc_fromBlocks_diagonal f (hCAC_psd.smul (by positivity)).isHermitian
      (hDAD_psd.smul (by positivity)).isHermitian] at hcfc_le
    let J₁ : Matrix (κ ⊕ ι) κ ℂ := fromRows 1 0
    have hcomp := (Matrix.le_iff.mp hcfc_le).conjTranspose_mul_mul_same J₁
    have hUJ : U * J₁ = fromRows C E := by
      ext (i | i) j <;> simp [U, J₁, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    have hprod_r : fromBlocks (cfc f A) 0 0 (f 0 • (1 : Matrix κ κ ℂ)) * fromRows C E =
        fromRows (cfc f A * C) (f 0 • E) := by
      ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.smul_apply,
        Matrix.one_apply]
    have hlhs_comp : J₁ᴴ * (Uᴴ * fromBlocks (cfc f A) 0 0 (f 0 • (1 : Matrix κ κ ℂ)) * U) * J₁ =
        Cᴴ * cfc f A * C + f 0 • (E * E) := by
      calc J₁ᴴ * (Uᴴ * fromBlocks (cfc f A) 0 0 (f 0 • (1 : Matrix κ κ ℂ)) * U) * J₁
          = (U * J₁)ᴴ * (fromBlocks (cfc f A) 0 0 (f 0 • (1 : Matrix κ κ ℂ)) * (U * J₁)) := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = fromCols Cᴴ Eᴴ * fromRows (cfc f A * C) (f 0 • E) := by
            rw [hUJ, conjTranspose_fromRows_eq_fromCols_conjTranspose, hprod_r]
        _ = Cᴴ * cfc f A * C + f 0 • (E * E) := by
            rw [fromCols_mul_fromRows, hE_psd.isHermitian.eq, Matrix.mul_smul, Matrix.mul_assoc]
    have hrhs_comp : J₁ᴴ * fromBlocks (cfc f ((1 + ε) • (Cᴴ * A * C))) 0 0
        (cfc f ((1 + ε⁻¹) • (D * A * D))) * J₁ = cfc f ((1 + ε) • (Cᴴ * A * C)) := by
      ext i j; simp [J₁, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    rw [Matrix.mul_sub, Matrix.sub_mul, hlhs_comp, hrhs_comp, ← Matrix.le_iff] at hcomp
    have hfE : 0 ≤ f 0 • (E * E) := by
      rw [nonneg_iff_posSemidef]
      simpa only [hE_psd.isHermitian.eq] using (posSemidef_conjTranspose_mul_self E).smul hf0
    exact (le_add_of_nonneg_right hfE).trans hcomp
  refine ge_of_tendsto (tendsto_cfc_of_continuousOn_Ici hf_cont hCAC_psd (P := fun ε : ℝ ↦
      (1 + ε) • (Cᴴ * A * C))
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using
        hCAC_psd.smul (by positivity))
      (by have h0 : Continuous (fun ε : ℝ ↦ (1 + ε) • (Cᴴ * A * C)) := by fun_prop
          simpa using (h0.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact hstep hε

private lemma fromRows_sqrt_conj_fromBlocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (P Q : Matrix ι ι ℂ) :
    let V : Matrix (ι ⊕ ι) ι ℂ := fromRows ((Real.sqrt a : ℂ) • 1) ((Real.sqrt b : ℂ) • 1)
    Vᴴ * fromBlocks P 0 0 Q * V = a • P + b • Q := by
  intro V
  have hsq_a : (Real.sqrt a : ℂ) * (Real.sqrt a : ℂ) = (a : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha]
  have hsq_b : (Real.sqrt b : ℂ) * (Real.sqrt b : ℂ) = (b : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hb]
  have hmul : fromBlocks P 0 0 Q * V =
      fromRows ((Real.sqrt a : ℂ) • P) ((Real.sqrt b : ℂ) • Q) := by
    ext (i | i) j <;> simp [V, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, mul_comm]
  rw [Matrix.mul_assoc, hmul, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows]
  simp only [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.one_mul, smul_smul, hsq_a, hsq_b]; rfl

private lemma cfc_sub_const_of_posSemidef {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : ℝ → ℝ) (c : ℝ) {P : Matrix κ κ ℂ} (hP : P.PosSemidef) :
    cfc (fun t ↦ f t - c) P = cfc f P - c • (1 : Matrix κ κ ℂ) := by
  rw [cfc_sub f (fun _ : ℝ ↦ c) P (P.finite_real_spectrum.continuousOn f)
    (P.finite_real_spectrum.continuousOn (fun _ : ℝ ↦ c)),
    cfc_const c P hP.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]

/-- **Operator concavity** of operator monotone functions (pointwise convex combination form). -/
theorem IsOperatorMonotone.smul_cfc_add_smul_cfc_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → ℝ} (hf : IsOperatorMonotone f) (hf_cont : ContinuousOn f (Set.Ici 0))
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • cfc f A + b • cfc f B ≤ cfc f (a • A + b • B) := by
  have hg_mono : IsOperatorMonotone (fun t ↦ f t - f 0) := fun k P Q hP hQ hPQ ↦ by
    rw [cfc_sub_const_of_posSemidef f (f 0) hP, cfc_sub_const_of_posSemidef f (f 0) hQ]
    exact sub_le_sub_right (hf k P Q hP hQ hPQ) _
  let V : Matrix (ι ⊕ ι) ι ℂ := fromRows ((Real.sqrt a : ℂ) • 1) ((Real.sqrt b : ℂ) • 1)
  have hVV : Vᴴ * V ≤ 1 := by
    have hsq_a : (Real.sqrt a : ℂ) * (Real.sqrt a : ℂ) = (a : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha]
    have hsq_b : (Real.sqrt b : ℂ) * (Real.sqrt b : ℂ) = (b : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hb]
    have heq : Vᴴ * V = 1 := by
      rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
      simp only [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, hsq_a, hsq_b,
        ← add_smul, ← Complex.ofReal_add, hab, Complex.ofReal_one, one_smul]
    rw [heq]
  have hhan := hg_mono.conjTranspose_mul_cfc_le_cfc_conjTranspose_mul
    (hf_cont.sub continuousOn_const) (by simp) (posSemidef_fromBlocks_diag hA hB) hVV
  rw [cfc_fromBlocks_diagonal _ hA.isHermitian hB.isHermitian,
    fromRows_sqrt_conj_fromBlocks ha hb A B,
    fromRows_sqrt_conj_fromBlocks ha hb (cfc (fun t ↦ f t - f 0) A) (cfc (fun t ↦ f t - f 0) B),
    cfc_sub_const_of_posSemidef f (f 0) hA, cfc_sub_const_of_posSemidef f (f 0) hB,
    cfc_sub_const_of_posSemidef f (f 0) ((hA.smul ha).add (hB.smul hb))] at hhan
  have hlhs_eq : a • (cfc f A - f 0 • (1 : Matrix ι ι ℂ)) +
      b • (cfc f B - f 0 • (1 : Matrix ι ι ℂ)) =
      (a • cfc f A + b • cfc f B) - f 0 • (1 : Matrix ι ι ℂ) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, smul_smul, smul_smul, ← add_smul, ← add_mul,
      hab, one_mul]
  rw [hlhs_eq] at hhan; exact (sub_le_sub_iff_right (f 0 • (1 : Matrix ι ι ℂ))).mp hhan

/-- **Operator concavity** on `{A | A.PosSemidef}` for any continuous operator monotone `f`. -/
theorem IsOperatorMonotone.concaveOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → ℝ} (hf : IsOperatorMonotone f) (hf_cont : ContinuousOn f (Set.Ici 0)) :
    ConcaveOn ℝ {A : Matrix ι ι ℂ | A.PosSemidef} (cfc f) :=
  ⟨fun _ hA _ hB _ _ ha hb _ ↦ (hA.smul ha).add (hB.smul hb),
    fun _ hA _ hB _ _ ha hb hab ↦ hf.smul_cfc_add_smul_cfc_le hf_cont hA hB ha hb hab⟩

/-- Scalar concavity on `[0, ∞)` for any continuous operator monotone function. -/
theorem IsOperatorMonotone.scalar_concaveOn {f : ℝ → ℝ} (hf : IsOperatorMonotone f)
    (hf_cont : ContinuousOn f (Set.Ici 0)) : ConcaveOn ℝ (Set.Ici 0) f := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hle := hf.smul_cfc_add_smul_cfc_le hf_cont
    ((Matrix.PosDef.one (n := Fin 1) (R := ℂ)).posSemidef.smul hx)
    ((Matrix.PosDef.one (n := Fin 1) (R := ℂ)).posSemidef.smul hy) ha hb hab
  rw [show a • (x • (1 : Matrix (Fin 1) (Fin 1) ℂ)) + b • (y • 1) =
      (a * x + b * y) • (1 : Matrix (Fin 1) (Fin 1) ℂ) by simp only [smul_smul, ← add_smul],
    cfc_smul_one_fin_one f x, cfc_smul_one_fin_one f y,
    cfc_smul_one_fin_one f (a * x + b * y)] at hle
  have hle' : ((a * f x + b * f y : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ≤
      ((f (a * x + b * y) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    convert hle using 1
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
      smul_smul, smul_smul, ← add_smul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
    rfl
  exact smul_one_le_smul_one_fin_one_iff.mp hle'

end HansenContraction

section HilbertHansen

/-- Matrix representation of `LinearMap.IsSymmetric.cfc` in any finite orthonormal basis. -/
theorem toMatrix_cfc_eq {H : Type*} {d : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Fin d) ℂ H)
    {X : H →ₗ[ℂ] H} (hX : X.IsSymmetric) (f : ℝ → ℝ) :
    LinearMap.toMatrix b.toBasis b.toBasis (hX.cfc f) =
      cfc f (LinearMap.toMatrix b.toBasis b.toBasis X) := by
  set M : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix b.toBasis b.toBasis X
  have hM : M.IsHermitian := by
    ext i j
    simp only [M, conjTranspose_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, RCLike.star_def,
      OrthonormalBasis.coe_toBasis, inner_conj_symm]
    exact hX (b i) (b j)
  have hconj : ∀ (S : H →ₗ[ℂ] H) (y : H),
      (LinearMap.toMatrix b.toBasis b.toBasis S).toEuclideanLin (b.repr y) = b.repr (S y) := by
    intro S y; apply WithLp.ofLp_injective 2; ext i
    exact congrFun (LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis S y) i
  have hcfc : (LinearMap.toMatrixOrthonormal b).symm (cfc f M) = hX.cfc f := by
    refine (hX.eq_cfc_iff f).mpr fun μ x hx ↦ ?_
    have hMx : M.toEuclideanLin (b.repr x) = (μ : ℂ) • b.repr x := by
      rw [hconj X x, hx, map_smul]; rfl
    have hback : ((LinearMap.toMatrixOrthonormal b).symm (cfc f M)).toMatrix b.toBasis b.toBasis =
        cfc f M := (LinearMap.toMatrixOrthonormal b).apply_symm_apply (cfc f M)
    apply b.repr.injective
    calc b.repr (((LinearMap.toMatrixOrthonormal b).symm (cfc f M)) x)
        = (cfc f M).toEuclideanLin (b.repr x) := by rw [← hconj, hback]
      _ = (f μ : ℂ) • b.repr x := hM.toEuclideanLin_cfc_apply_of_apply_eq_smul f hMx
      _ = b.repr ((f μ : ℂ) • x) := (map_smul b.repr _ _).symm
  simpa using congrArg (LinearMap.toMatrixOrthonormal b) hcfc.symm

private lemma linearMap_le_iff_toMatrix_le {H : Type*} {d : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : OrthonormalBasis (Fin d) ℂ H) (P Q : H →ₗ[ℂ] H) :
    P ≤ Q ↔
      LinearMap.toMatrix b.toBasis b.toBasis P ≤ LinearMap.toMatrix b.toBasis b.toBasis Q := by
  rw [LinearMap.le_def, Matrix.le_iff, ← map_sub, LinearMap.posSemidef_toMatrix_iff b]

/-- Matrix representation of `T.adjoint ∘ₗ X ∘ₗ T` in orthonormal bases `b₁` and `b₂`. -/
theorem toMatrix_adjoint_comp_comp {H₁ H₂ : Type*} {d₁ d₂ : ℕ}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    (b₁ : OrthonormalBasis (Fin d₁) ℂ H₁) (b₂ : OrthonormalBasis (Fin d₂) ℂ H₂)
    (T : H₁ →ₗ[ℂ] H₂) (X : H₂ →ₗ[ℂ] H₂) :
    LinearMap.toMatrix b₁.toBasis b₁.toBasis (T.adjoint ∘ₗ X ∘ₗ T) =
      (LinearMap.toMatrix b₁.toBasis b₂.toBasis T)ᴴ *
        LinearMap.toMatrix b₂.toBasis b₂.toBasis X *
        LinearMap.toMatrix b₁.toBasis b₂.toBasis T := by
  rw [LinearMap.toMatrix_comp b₁.toBasis b₂.toBasis b₁.toBasis,
    LinearMap.toMatrix_comp b₁.toBasis b₂.toBasis b₂.toBasis,
    LinearMap.toMatrix_adjoint b₁ b₂, ← Matrix.mul_assoc]

/-- **Hilbert-space Hansen–Pedersen contraction inequality**. -/
theorem IsOperatorMonotone.adjoint_comp_cfc_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    {f : ℝ → ℝ} (hf : IsOperatorMonotone f) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf0 : 0 ≤ f 0) {T : H₁ →ₗ[ℂ] H₂} (hT : T.adjoint ∘ₗ T ≤ 1)
    {X : H₂ →ₗ[ℂ] H₂} (hX : X.IsPositive) :
    T.adjoint ∘ₗ hX.isSymmetric.cfc f ∘ₗ T ≤ (hX.adjoint_conj T).isSymmetric.cfc f := by
  let b₁ := stdOrthonormalBasis ℂ H₁; let b₂ := stdOrthonormalBasis ℂ H₂
  have hC : (LinearMap.toMatrix b₁.toBasis b₂.toBasis T)ᴴ *
      LinearMap.toMatrix b₁.toBasis b₂.toBasis T ≤ 1 := by
    rw [linearMap_le_iff_toMatrix_le b₁, LinearMap.toMatrix_comp b₁.toBasis b₂.toBasis b₁.toBasis,
      LinearMap.toMatrix_adjoint b₁ b₂, LinearMap.toMatrix_one] at hT; exact hT
  have hhan := hf.conjTranspose_mul_cfc_le_cfc_conjTranspose_mul hf_cont hf0
    ((LinearMap.posSemidef_toMatrix_iff b₂).mpr hX) hC
  rw [linearMap_le_iff_toMatrix_le b₁, toMatrix_adjoint_comp_comp b₁ b₂ T _,
    toMatrix_cfc_eq b₂ hX.isSymmetric f, toMatrix_cfc_eq b₁ (hX.adjoint_conj T).isSymmetric f,
    toMatrix_adjoint_comp_comp b₁ b₂ T X]
  exact hhan

/-- **Scaled Hilbert-space Hansen–Pedersen contraction inequality**. -/
theorem IsOperatorMonotone.adjoint_comp_cfc_le_of_smul {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    {f : ℝ → ℝ} (hf : IsOperatorMonotone f) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf0 : 0 ≤ f 0) {c : ℝ} (hc : 0 ≤ c) {T : H₁ →ₗ[ℂ] H₂}
    (hT : T.adjoint ∘ₗ T ≤ (c : ℂ) • (1 : H₁ →ₗ[ℂ] H₁))
    {X₁ : H₁ →ₗ[ℂ] H₁} {X₂ : H₂ →ₗ[ℂ] H₂} (hX₁ : X₁.IsPositive) (hX₂ : X₂.IsPositive)
    (hXT : T.adjoint ∘ₗ X₂ ∘ₗ T ≤ (c : ℂ) • X₁) :
    T.adjoint ∘ₗ hX₂.isSymmetric.cfc f ∘ₗ T ≤ (c : ℂ) • hX₁.isSymmetric.cfc f := by
  rcases eq_or_lt_of_le hc with rfl | hc0
  · have hT0 : T = 0 := by
      ext ξ; have hre := (LinearMap.le_def.mp hT).re_inner_nonneg_right ξ
      simp only [Complex.ofReal_zero, zero_smul, zero_sub, LinearMap.neg_apply,
        LinearMap.comp_apply, inner_neg_right, map_neg, LinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq, neg_nonneg] at hre
      have hn : ‖T ξ‖ = 0 := by nlinarith [sq_nonneg ‖T ξ‖, norm_nonneg (T ξ)]
      simp [norm_eq_zero.mp hn]
    simp [hT0]
  · set s : ℝ := (Real.sqrt c)⁻¹
    have hss : s * s = c⁻¹ := by dsimp only [s]; rw [← mul_inv, Real.mul_self_sqrt hc0.le]
    set S : H₁ →ₗ[ℂ] H₂ := (s : ℂ) • T
    have hS_adj : S.adjoint = (s : ℂ) • T.adjoint := by
      ext ξ; apply ext_inner_left ℂ; intro η
      simp only [S, LinearMap.adjoint_inner_right, LinearMap.smul_apply, inner_smul_right,
        inner_smul_left, Complex.conj_ofReal]
    have hscale_comp : ∀ (Y : H₂ →ₗ[ℂ] H₂),
        S.adjoint ∘ₗ Y ∘ₗ S = (c⁻¹ : ℂ) • (T.adjoint ∘ₗ Y ∘ₗ T) := fun Y ↦ by
      simp only [hS_adj, S, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
        ← Complex.ofReal_mul, hss, Complex.ofReal_inv]
    have hc_inv_nn : (0 : ℂ) ≤ (c⁻¹ : ℂ) := by
      rw [← Complex.ofReal_inv, Complex.nonneg_iff]; exact ⟨inv_nonneg.mpr hc0.le, rfl⟩
    have hc_nn : (0 : ℂ) ≤ (c : ℂ) := by rw [Complex.nonneg_iff]; exact ⟨hc0.le, rfl⟩
    have hc_inv_mul : (c⁻¹ : ℂ) * (c : ℂ) = 1 := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hc0.ne', Complex.ofReal_one]
    have hc_mul_inv : (c : ℂ) * (c⁻¹ : ℂ) = 1 := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hc0.ne', Complex.ofReal_one]
    have hSS : S.adjoint ∘ₗ S ≤ 1 := by
      have heq : S.adjoint ∘ₗ S = (c⁻¹ : ℂ) • (T.adjoint ∘ₗ T) := by
        simpa only [LinearMap.id_comp] using hscale_comp LinearMap.id
      rw [heq]; have hsc := smul_le_smul_of_nonneg_left hT hc_inv_nn
      rwa [smul_smul, hc_inv_mul, one_smul] at hsc
    have hSXT : S.adjoint ∘ₗ X₂ ∘ₗ S ≤ X₁ := by
      rw [hscale_comp X₂]; have hsc := smul_le_smul_of_nonneg_left hXT hc_inv_nn
      rwa [smul_smul, hc_inv_mul, one_smul] at hsc
    have hmono : (hX₂.adjoint_conj S).isSymmetric.cfc f ≤ hX₁.isSymmetric.cfc f := by
      let b₁ := stdOrthonormalBasis ℂ H₁
      rw [linearMap_le_iff_toMatrix_le b₁, toMatrix_cfc_eq b₁, toMatrix_cfc_eq b₁]
      exact hf.monotoneOn ((LinearMap.posSemidef_toMatrix_iff b₁).mpr (hX₂.adjoint_conj S))
        ((LinearMap.posSemidef_toMatrix_iff b₁).mpr hX₁)
        ((linearMap_le_iff_toMatrix_le b₁ _ _).mp hSXT)
    have hcomp := (hf.adjoint_comp_cfc_le hf_cont hf0 hSS hX₂).trans hmono
    rw [hscale_comp (hX₂.isSymmetric.cfc f)] at hcomp
    have hmul := smul_le_smul_of_nonneg_left hcomp hc_nn
    rwa [smul_smul, hc_mul_inv, one_smul] at hmul

end HilbertHansen

end Matrix

