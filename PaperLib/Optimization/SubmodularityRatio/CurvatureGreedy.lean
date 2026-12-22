module

public import PaperLib.Optimization.SubmodularityRatio.GeneralizedCurvature

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curvature-Greedy Set Maximization (Conforti–Cornuéjols)

Curvature-dependent approximation guarantees for cardinality-constrained greedy maximization of
monotone submodular set functions `g : Finset E → ℝ` over a finite ground domain `D : Finset E`,
proved under standard Lean axioms:

1. **Prefix-length, output-step, and domain-monotonicity helpers**:
   `Optimization.IsGreedyFamilyRun.card_prefix_and_out_eq`,
   `Optimization.sum_step_gains_of_seq_zero`, `Optimization.submodularCurvature_mono`.
2. **Conforti–Cornuéjols (1984) curvature-greedy guarantee**:
   `Optimization.curvatureGreedyFactor`, `Optimization.curvatureExpFactor`, their range and
   antitonicity bounds (`Optimization.curvatureExpFactor_nonneg`,
   `Optimization.curvatureExpFactor_le_one`, `Optimization.curvatureGreedyFactor_le_one`,
   `Optimization.curvatureExpFactor_le_curvatureGreedyFactor`,
   `Optimization.curvatureExpFactor_anti`), the main curvature-dependent greedy theorems
   (`Optimization.IsGreedyFamilyRun.approx_of_submodularCurvature`,
   `Optimization.greedyFamilyOut_approx_of_submodularCurvature`), and a concrete `Fin 3` witness
   with strictly fractional curvature
   (`Optimization.exists_nontrivial_submodularCurvature_fin_three`).

## Main declarations

* `Optimization.IsGreedyFamilyRun.card_prefix_and_out_eq`,
  `Optimization.sum_step_gains_of_seq_zero`, `Optimization.submodularCurvature_mono`.
* `Optimization.curvatureGreedyFactor`, `Optimization.curvatureExpFactor`,
  `Optimization.curvatureExpFactor_nonneg`, `Optimization.curvatureExpFactor_le_one`,
  `Optimization.curvatureGreedyFactor_le_one`,
  `Optimization.curvatureExpFactor_le_curvatureGreedyFactor`,
  `Optimization.curvatureExpFactor_anti`.
* `Optimization.IsGreedyFamilyRun.approx_of_submodularCurvature`,
  `Optimization.greedyFamilyOut_approx_of_submodularCurvature`.
* `Optimization.exists_nontrivial_submodularCurvature_fin_three`.
-/

public section

namespace Optimization

/-! ### Constrained-greedy prefix helpers and curvature monotonicity -/

section Helpers
variable {E : Type*} [DecidableEq E]

private lemma seq_eq_of_candidates_empty {f : Finset E → ℝ} {U : Finset E} {ℱ : Set (Finset E)}
    {seq : ℕ → Finset E} (hstep : ∀ i, IsGreedyFamilyStep f U ℱ (seq i) (seq (i + 1)))
    {m : ℕ} (hm : greedyCandidates U ℱ (seq m) = ∅) :
    ∀ k, m ≤ k → seq k = seq m := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    have hcand : greedyCandidates U ℱ (seq j) = ∅ := ih ▸ hm
    rcases isGreedyFamilyStep_iff.mp (hstep j) with ⟨_, heq⟩ | ⟨x, hx, _, _⟩
    · exact heq.trans ih
    · exact False.elim (by simp [hcand] at hx)

/-- For the cardinality family `{S : Finset E | S ⊆ U ∧ S.card ≤ p}`, every prefix
`i ≤ min p U.card` of an `IsGreedyFamilyRun` has cardinality `i`, nonempty candidates before
termination, and output `out = seq (min p U.card)`. -/
theorem IsGreedyFamilyRun.card_prefix_and_out_eq {f : Finset E → ℝ} {U : Finset E} {p : ℕ}
    {seq : ℕ → Finset E} {out : Finset E}
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U ∧ S.card ≤ p} seq out) :
    (∀ i ≤ min p U.card,
      (seq i).card = i ∧ (i < min p U.card →
        (greedyCandidates U {S : Finset E | S ⊆ U ∧ S.card ≤ p} (seq i)).Nonempty)) ∧
      out = seq (min p U.card) := by
  let ℱ : Set (Finset E) := {S : Finset E | S ⊆ U ∧ S.card ≤ p}
  have hrun' := isGreedyFamilyRun_iff.mp hrun
  have haux : ∀ i ≤ min p U.card, (seq i).card = i := by
    intro i hi
    induction i with
    | zero => simp [hrun'.1]
    | succ j ih =>
      have hj : j < min p U.card := Nat.lt_of_succ_le hi
      have hcard_j : (seq j).card = j := ih hj.le
      have hSU : seq j ⊆ U := hrun.seq_subset j
      have hsdiff_ne : (U \ seq j).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        have hUsub : U ⊆ seq j := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle : U.card ≤ (seq j).card := Finset.card_le_card hUsub
        omega
      obtain ⟨x, hx⟩ := hsdiff_ne
      rw [Finset.mem_sdiff] at hx
      have hcand_ne : (greedyCandidates U ℱ (seq j)).Nonempty := by
        refine ⟨x, mem_greedyCandidates_iff.mpr ⟨hx.1, hx.2, ?_⟩⟩
        refine ⟨Finset.insert_subset_iff.mpr ⟨hx.1, hSU⟩, ?_⟩
        rw [Finset.card_insert_of_notMem hx.2, hcard_j]
        omega
      rw [(hrun'.2.1 j).card_eq_succ hcand_ne, hcard_j]
  have hpref : ∀ i ≤ min p U.card,
      (seq i).card = i ∧ (i < min p U.card → (greedyCandidates U ℱ (seq i)).Nonempty) := by
    intro i hi
    refine ⟨haux i hi, fun hlt ↦ ?_⟩
    have hSU : seq i ⊆ U := hrun.seq_subset i
    have hsdiff_ne : (U \ seq i).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp
      have hUsub : U ⊆ seq i := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle : U.card ≤ (seq i).card := Finset.card_le_card hUsub
      have := haux i hi
      omega
    obtain ⟨x, hx⟩ := hsdiff_ne
    rw [Finset.mem_sdiff] at hx
    refine ⟨x, mem_greedyCandidates_iff.mpr ⟨hx.1, hx.2, ?_⟩⟩
    refine ⟨Finset.insert_subset_iff.mpr ⟨hx.1, hSU⟩, ?_⟩
    rw [Finset.card_insert_of_notMem hx.2, haux i hi]
    omega
  refine ⟨hpref, ?_⟩
  have hstop : greedyCandidates U ℱ (seq (min p U.card)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ℓ hℓ
    have hmem := mem_greedyCandidates_iff.mp hℓ
    have hcard_ins : (insert ℓ (seq (min p U.card))).card = min p U.card + 1 := by
      rw [Finset.card_insert_of_notMem hmem.2.1, (hpref (min p U.card) le_rfl).1]
    have hp_le : min p U.card + 1 ≤ p := hcard_ins ▸ hmem.2.2.2
    have hU_le : min p U.card + 1 ≤ U.card :=
      hcard_ins ▸ Finset.card_le_card hmem.2.2.1
    omega
  obtain ⟨k, hcand_k, rfl⟩ := hrun'.2.2
  by_cases hkm : k ≤ min p U.card
  · by_cases hlt : k < min p U.card
    · exact False.elim ((hpref k hkm).2 hlt |>.ne_empty hcand_k)
    · have heq : k = min p U.card := Nat.le_antisymm hkm (Nat.le_of_not_lt hlt)
      rw [heq]
  · exact seq_eq_of_candidates_empty hrun'.2.1 hstop k (Nat.le_of_not_ge hkm)

omit [DecidableEq E] in
/-- Telescoping sum of single-step objective gains along any sequence starting at `∅`. -/
theorem sum_step_gains_of_seq_zero (f : Finset E → ℝ) {seq : ℕ → Finset E} (h0 : seq 0 = ∅)
    (k : ℕ) :
    ∑ i ∈ Finset.range k, (f (seq (i + 1)) - f (seq i)) = f (seq k) - f ∅ := by
  induction k with
  | zero => simp [h0]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Submodular curvature is monotone under ground-domain inclusion for monotone submodular `g`:
if `D₁ ⊆ D₂`, then `submodularCurvature g D₁ ≤ submodularCurvature g D₂`. -/
theorem submodularCurvature_mono {g : Finset E → ℝ} (hg_mono : Monotone g)
    (hg_sub : TauCeti.IsSubmodular g) {D₁ D₂ : Finset E} (hD : D₁ ⊆ D₂) :
    submodularCurvature g D₁ ≤ submodularCurvature g D₂ := by
  by_cases hne1 : (activeCurvatureElems g D₁).Nonempty
  · have hact_sub : activeCurvatureElems g D₁ ⊆ activeCurvatureElems g D₂ := fun e he ↦
      mem_activeCurvatureElems_iff.mpr
        ⟨hD (mem_activeCurvatureElems_iff.mp he).1, (mem_activeCurvatureElems_iff.mp he).2⟩
    have ⟨e₀, he₀⟩ := hne1
    have hne2 : (activeCurvatureElems g D₂).Nonempty := ⟨e₀, hact_sub he₀⟩
    rw [submodularCurvature_def, submodularCurvature_def]
    simp only [hne1, hne2, ↓reduceDIte]
    rw [sub_le_sub_iff_left, Finset.le_inf'_iff]
    intro e he1
    have he2 : e ∈ activeCurvatureElems g D₂ := hact_sub he1
    rcases mem_activeCurvatureElems_iff.mp he1 with ⟨heD₁, he0⟩
    have heD₂ : e ∈ D₂ := hD heD₁
    have he_pos : 0 < marginalReturn g e ∅ :=
      lt_of_le_of_ne (hg_mono.marginalReturn_nonneg e ∅) (Ne.symm he0)
    have hnum_le : g D₂ - g (D₂ \ {e}) ≤ g D₁ - g (D₁ \ {e}) := by
      have hsub1 : D₁ \ {e} ⊆ D₂ \ {e} :=
        Finset.sdiff_subset_sdiff hD (Finset.Subset.refl {e})
      have hnot : e ∉ D₂ \ {e} := by simp
      have hmr := hg_sub.marginalReturn_le_of_subset hsub1 hnot
      rwa [marginalReturn_def, marginalReturn_def, Finset.insert_sdiff_self_of_mem heD₂,
        Finset.insert_sdiff_self_of_mem heD₁] at hmr
    exact (Finset.inf'_le (fun x ↦ (g D₂ - g (D₂ \ {x})) / marginalReturn g x ∅) he2).trans
      (div_le_div_of_nonneg_right hnum_le he_pos.le)
  · rw [submodularCurvature_def]
    simp only [hne1, ↓reduceDIte]
    exact submodularCurvature_nonneg hg_mono hg_sub D₂

end Helpers

/-! ### Conforti–Cornuéjols curvature-greedy approximation theorem -/

section CurvatureGreedy

private noncomputable def ccPhi (m : ℕ) (c : ℝ) (f t : ℕ) : ℝ :=
  (∑ j ∈ Finset.range f, (1 - c / (m : ℝ)) ^ j) / (m : ℝ) +
    (1 - c / (m : ℝ)) ^ f * ((t : ℝ) / (m : ℝ))

private lemma ccPhi_zero_left (m : ℕ) (c : ℝ) (t : ℕ) :
    ccPhi m c 0 t = (t : ℝ) / (m : ℝ) := by
  simp [ccPhi]

private lemma ccPhi_succ_left (m : ℕ) (c : ℝ) (f t : ℕ) :
    ccPhi m c (f + 1) t = 1 / (m : ℝ) + (1 - c / (m : ℝ)) * ccPhi m c f t := by
  simp only [ccPhi, Finset.sum_range_succ', pow_zero, pow_succ', ← Finset.mul_sum]
  ring

private lemma ccPhi_eq_div {m : ℕ} {c : ℝ} (hm : (m : ℝ) ≠ 0) (hc : c ≠ 0) (f t : ℕ) :
    ccPhi m c f t =
      (1 - (1 - c / (m : ℝ)) ^ f) / c + (1 - c / (m : ℝ)) ^ f * ((t : ℝ) / (m : ℝ)) := by
  have hsum : (∑ j ∈ Finset.range f, (1 - c / (m : ℝ)) ^ j) * (c / (m : ℝ)) =
      1 - (1 - c / (m : ℝ)) ^ f := by
    have hmul := geom_sum_mul (1 - c / (m : ℝ)) f
    have hid : (1 - c / (m : ℝ)) - 1 = -(c / (m : ℝ)) := by ring
    rw [hid] at hmul
    linarith
  have hdiv : (∑ j ∈ Finset.range f, (1 - c / (m : ℝ)) ^ j) / (m : ℝ) =
      (1 - (1 - c / (m : ℝ)) ^ f) / c := by
    rw [← hsum]
    field_simp [hm, hc]
  rw [ccPhi, hdiv]

private lemma ccPhi_nonneg {m : ℕ} {c : ℝ} (hm : 1 ≤ m) (hc1 : c ≤ 1) (f t : ℕ) :
    0 ≤ ccPhi m c f t := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h1m_le : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hbase_nonneg : 0 ≤ 1 - c / (m : ℝ) := by
    rw [sub_nonneg, div_le_one hm_pos]
    exact hc1.trans h1m_le
  rw [ccPhi]
  refine add_nonneg
    (div_nonneg (Finset.sum_nonneg fun j _ ↦ pow_nonneg hbase_nonneg j) hm_pos.le)
    (mul_nonneg (pow_nonneg hbase_nonneg f) (div_nonneg (Nat.cast_nonneg t) hm_pos.le))

private lemma ccPhi_le_div {m : ℕ} {c : ℝ} (hm : 1 ≤ m) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∀ f t : ℕ, f + t ≤ m → ccPhi m c f t ≤ ((f + t : ℕ) : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hbase_le_one : 1 - c / (m : ℝ) ≤ 1 := by
    have hdiv : 0 ≤ c / (m : ℝ) := div_nonneg hc0 hm_pos.le
    linarith
  intro f
  induction f with
  | zero =>
    intro t _
    simp [ccPhi_zero_left]
  | succ f' ih =>
    intro t hft
    rw [ccPhi_succ_left m c f' t]
    have hih := ih t (by omega)
    have hnonneg : 0 ≤ ccPhi m c f' t := ccPhi_nonneg hm hc1 f' t
    have hmul : (1 - c / (m : ℝ)) * ccPhi m c f' t ≤ ccPhi m c f' t :=
      mul_le_of_le_one_left hnonneg hbase_le_one
    have hadd : ((f' + 1 + t : ℕ) : ℝ) / (m : ℝ) =
        1 / (m : ℝ) + ((f' + t : ℕ) : ℝ) / (m : ℝ) := by
      push_cast
      ring
    linarith

private lemma ccPhi_le_one {m : ℕ} {c : ℝ} (hm : 1 ≤ m) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {f t : ℕ} (hft : f + t ≤ m) : ccPhi m c f t ≤ 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hle := ccPhi_le_div hm hc0 hc1 f t hft
  have hcast : ((f + t : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hft
  exact hle.trans ((div_le_one hm_pos).mpr hcast)

private lemma mul_ccPhi_succ_right_le {m : ℕ} {c : ℝ} (hm : 1 ≤ m) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∀ f t : ℕ, f + t ≤ m →
      ((m + 1 : ℕ) : ℝ) * ccPhi (m + 1) c f (t + 1) ≤ 1 + (m : ℝ) * ccPhi m c f t := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm1_sub_c_nonneg : 0 ≤ ((m + 1 : ℕ) : ℝ) - c := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  intro f
  induction f with
  | zero =>
    intro t _
    rw [ccPhi_zero_left, ccPhi_zero_left]
    field_simp [hm_pos.ne', hm1_pos.ne']
    push_cast
    linarith
  | succ f' ih =>
    intro t hft
    have hft' : f' + t ≤ m := by omega
    have hih := ih t hft'
    have hphi_le : ccPhi m c f' t ≤ 1 := ccPhi_le_one hm hc0 hc1 hft'
    rw [ccPhi_succ_left (m + 1) c f' (t + 1), ccPhi_succ_left m c f' t]
    have hstep1 : ((m + 1 : ℕ) : ℝ) *
        (1 / ((m + 1 : ℕ) : ℝ) +
          (1 - c / ((m + 1 : ℕ) : ℝ)) * ccPhi (m + 1) c f' (t + 1)) =
        1 + (((m + 1 : ℕ) : ℝ) - c) * ccPhi (m + 1) c f' (t + 1) := by
      field_simp [hm1_pos.ne']
    have hstep2 : (((m + 1 : ℕ) : ℝ) - c) * ccPhi (m + 1) c f' (t + 1) ≤
        (((m + 1 : ℕ) : ℝ) - c) / ((m + 1 : ℕ) : ℝ) * (1 + (m : ℝ) * ccPhi m c f' t) := by
      have hdiv : ccPhi (m + 1) c f' (t + 1) ≤
          (1 + (m : ℝ) * ccPhi m c f' t) / ((m + 1 : ℕ) : ℝ) :=
        (le_div_iff₀' hm1_pos).mpr hih
      calc
        (((m + 1 : ℕ) : ℝ) - c) * ccPhi (m + 1) c f' (t + 1)
            ≤ (((m + 1 : ℕ) : ℝ) - c) *
                ((1 + (m : ℝ) * ccPhi m c f' t) / ((m + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv hm1_sub_c_nonneg
        _ = (((m + 1 : ℕ) : ℝ) - c) / ((m + 1 : ℕ) : ℝ) *
              (1 + (m : ℝ) * ccPhi m c f' t) := by
          ring
    have hstep3 : 1 + (((m + 1 : ℕ) : ℝ) - c) / ((m + 1 : ℕ) : ℝ) *
        (1 + (m : ℝ) * ccPhi m c f' t) =
        1 + (m : ℝ) * (1 / (m : ℝ) + (1 - c / (m : ℝ)) * ccPhi m c f' t) -
          c / ((m + 1 : ℕ) : ℝ) * (1 - ccPhi m c f' t) := by
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hm_pos.ne', hm1_ne]
      ring
    have hrem : 0 ≤ c / ((m + 1 : ℕ) : ℝ) * (1 - ccPhi m c f' t) :=
      mul_nonneg (div_nonneg hc0 hm1_pos.le) (sub_nonneg.mpr hphi_le)
    linarith

private lemma ccPhi_succ_right_le {m : ℕ} {c : ℝ} (hm : 1 ≤ m) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {f t : ℕ} (hft : f + t ≤ m) :
    ccPhi (m + 1) c f (t + 1) ≤
      1 / ((m + 1 : ℕ) : ℝ) + ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * ccPhi m c f t := by
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have h1 : ccPhi (m + 1) c f (t + 1) ≤
      (1 + (m : ℝ) * ccPhi m c f t) / ((m + 1 : ℕ) : ℝ) :=
    (le_div_iff₀' hm1_pos).mpr (mul_ccPhi_succ_right_le hm hc0 hc1 f t hft)
  have h2 : (1 + (m : ℝ) * ccPhi m c f t) / ((m + 1 : ℕ) : ℝ) =
      1 / ((m + 1 : ℕ) : ℝ) + ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * ccPhi m c f t := by
    ring
  exact h1.trans_eq h2

private noncomputable def ccDualTail (p : ℕ) (c : ℝ) (q : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | d + 1 =>
    let k := p - (d + 1)
    let t := ((Finset.range k).filter fun j ↦ q j = true).card
    let m : ℝ := ((p - t : ℕ) : ℝ)
    1 / m + (1 - (if q k then (1 : ℝ) else c) / m) * ccDualTail p c q d

private lemma ccPhi_le_ccDualTail (p : ℕ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (q : ℕ → Bool) :
    ∀ d ≤ p,
      let k := p - d
      let t := ((Finset.range k).filter fun j ↦ q j = true).card
      let f := ((Finset.Ico k p).filter fun j ↦ q j = false).card
      let r := ((Finset.Ico k p).filter fun j ↦ q j = true).card
      ccPhi (p - t) c f r ≤ ccDualTail p c q d := by
  let tFn : ℕ → ℕ := fun i ↦ ((Finset.range i).filter fun j ↦ q j = true).card
  intro d hd
  induction d with
  | zero =>
    simp [ccPhi, ccDualTail]
  | succ d' ih =>
    have hd' : d' ≤ p := Nat.le_of_succ_le hd
    have hih := ih hd'
    set k := p - (d' + 1)
    have hk_lt : k < p := by omega
    have hk_succ : p - d' = k + 1 := by omega
    have htk_le : tFn k ≤ k :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range k)
    have htk_lt : tFn k < p := by omega
    have hm_ge : 1 ≤ p - tFn k := by omega
    have hm_pos : (0 : ℝ) < ((p - tFn k : ℕ) : ℝ) := Nat.cast_pos.mpr hm_ge
    have h1m_le : (1 : ℝ) ≤ ((p - tFn k : ℕ) : ℝ) := by exact_mod_cast hm_ge
    have hico_split :
        ((Finset.Ico (k + 1) p).filter fun j ↦ q j = false).card +
          ((Finset.Ico (k + 1) p).filter fun j ↦ q j = true).card = p - (k + 1) := by
      have hdisj : Disjoint ((Finset.Ico (k + 1) p).filter fun j ↦ q j = false)
          ((Finset.Ico (k + 1) p).filter fun j ↦ q j = true) := by
        rw [Finset.disjoint_filter]
        intro j _ h1 h2
        simp_all
      have hunion : ((Finset.Ico (k + 1) p).filter fun j ↦ q j = false) ∪
          ((Finset.Ico (k + 1) p).filter fun j ↦ q j = true) = Finset.Ico (k + 1) p := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter]
        cases q j <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Ico]
    have ht_succ : tFn (k + 1) = tFn k + if q k = true then 1 else 0 := by
      simp only [tFn, Finset.range_add_one, Finset.filter_insert]
      split_ifs <;> simp
    have hico_cons : Finset.Ico k p = insert k (Finset.Ico (k + 1) p) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hk_not_ico : k ∉ Finset.Ico (k + 1) p := by simp
    change ccPhi (p - tFn k) c
        ((Finset.Ico k p).filter fun j ↦ q j = false).card
        ((Finset.Ico k p).filter fun j ↦ q j = true).card ≤
      1 / ((p - tFn k : ℕ) : ℝ) +
        (1 - (if q k then (1 : ℝ) else c) / ((p - tFn k : ℕ) : ℝ)) *
          ccDualTail p c q d'
    by_cases hqk : q k = true
    · have hqk_b : q k = true := hqk
      have ht_step : tFn (k + 1) = tFn k + 1 := by simp [ht_succ, hqk_b]
      have hf_eq : ((Finset.Ico k p).filter fun j ↦ q j = false).card =
          ((Finset.Ico (k + 1) p).filter fun j ↦ q j = false).card := by
        rw [hico_cons, Finset.filter_insert]
        simp only [hqk_b, Bool.true_eq_false, ↓reduceIte]
      have hr_eq : ((Finset.Ico k p).filter fun j ↦ q j = true).card =
          ((Finset.Ico (k + 1) p).filter fun j ↦ q j = true).card + 1 := by
        rw [hico_cons, Finset.filter_insert]
        simp only [hqk_b, ↓reduceIte]
        exact Finset.card_insert_of_notMem fun hm ↦ hk_not_ico (Finset.mem_filter.mp hm).1
      by_cases htk1_eq : tFn (k + 1) = p
      · have htk1_le : tFn (k + 1) ≤ k + 1 :=
          (Finset.card_filter_le _ _).trans_eq (Finset.card_range (k + 1))
        have hk1_eq : k + 1 = p := by omega
        have hd0 : d' = 0 := by omega
        have hm1 : p - tFn k = 1 := by omega
        have hf0 : ((Finset.Ico k p).filter fun j ↦ q j = false).card = 0 := by
          rw [hf_eq, hk1_eq, Finset.Ico_self, Finset.filter_empty, Finset.card_empty]
        have hr1 : ((Finset.Ico k p).filter fun j ↦ q j = true).card = 1 := by
          rw [hr_eq, hk1_eq, Finset.Ico_self, Finset.filter_empty, Finset.card_empty]
        rw [hm1, hf0, hr1, hd0, ccDualTail]
        simp [ccPhi, hqk_b]
      · have htk1_le : tFn (k + 1) ≤ k + 1 :=
          (Finset.card_filter_le _ _).trans_eq (Finset.card_range (k + 1))
        have htk1_lt : tFn (k + 1) < p := by omega
        have hm'_ge : 1 ≤ p - tFn (k + 1) := by omega
        have hft_bound :
            ((Finset.Ico (k + 1) p).filter fun j ↦ q j = false).card +
              ((Finset.Ico (k + 1) p).filter fun j ↦ q j = true).card ≤ p - tFn (k + 1) := by
          omega
        have hp_eq : p - tFn k = (p - tFn (k + 1)) + 1 := by omega
        rw [hf_eq, hr_eq, hp_eq]
        have hstep := ccPhi_succ_right_le hm'_ge hc0 hc1 hft_bound
        have hcoeff : ((p - tFn (k + 1) : ℕ) : ℝ) / (((p - tFn (k + 1)) + 1 : ℕ) : ℝ) =
            1 - 1 / (((p - tFn (k + 1)) + 1 : ℕ) : ℝ) := by
          have hpos : (0 : ℝ) < ((p - tFn (k + 1) : ℕ) : ℝ) + 1 := by positivity
          push_cast
          field_simp [hpos.ne']
          ring
        have hcoeff_nonneg : 0 ≤ 1 - 1 / (((p - tFn (k + 1)) + 1 : ℕ) : ℝ) := by
          rw [← hcoeff]
          positivity
        have hih' :
            ccPhi (p - tFn (k + 1)) c
              ((Finset.Ico (k + 1) p).filter fun j ↦ q j = false).card
              ((Finset.Ico (k + 1) p).filter fun j ↦ q j = true).card ≤
            ccDualTail p c q d' := hk_succ ▸ hih
        simp only [hqk_b, ↓reduceIte]
        calc
          ccPhi ((p - tFn (k + 1)) + 1) c
              ((Finset.Ico (k + 1) p).filter fun j ↦ q j = false).card
              (((Finset.Ico (k + 1) p).filter fun j ↦ q j = true).card + 1)
              ≤ 1 / (((p - tFn (k + 1)) + 1 : ℕ) : ℝ) +
                  (((p - tFn (k + 1) : ℕ) : ℝ) / (((p - tFn (k + 1)) + 1 : ℕ) : ℝ)) *
                    ccPhi (p - tFn (k + 1)) c
                      ((Finset.Ico (k + 1) p).filter fun j ↦ q j = false).card
                      ((Finset.Ico (k + 1) p).filter fun j ↦ q j = true).card := hstep
          _ = 1 / (((p - tFn (k + 1)) + 1 : ℕ) : ℝ) +
                (1 - 1 / (((p - tFn (k + 1)) + 1 : ℕ) : ℝ)) *
                  ccPhi (p - tFn (k + 1)) c
                    ((Finset.Ico (k + 1) p).filter fun j ↦ q j = false).card
                    ((Finset.Ico (k + 1) p).filter fun j ↦ q j = true).card := by
              rw [hcoeff]
          _ ≤ 1 / (((p - tFn (k + 1)) + 1 : ℕ) : ℝ) +
                (1 - 1 / (((p - tFn (k + 1)) + 1 : ℕ) : ℝ)) * ccDualTail p c q d' :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hih' hcoeff_nonneg)
    · have hqk_f : q k = false := Bool.eq_false_iff.mpr hqk
      have htk1_eq : tFn (k + 1) = tFn k := by simp [ht_succ, hqk_f]
      have hf_eq : ((Finset.Ico k p).filter fun j ↦ q j = false).card =
          ((Finset.Ico (k + 1) p).filter fun j ↦ q j = false).card + 1 := by
        rw [hico_cons, Finset.filter_insert]
        simp only [hqk_f, ↓reduceIte]
        exact Finset.card_insert_of_notMem fun hm ↦ hk_not_ico (Finset.mem_filter.mp hm).1
      have hr_eq : ((Finset.Ico k p).filter fun j ↦ q j = true).card =
          ((Finset.Ico (k + 1) p).filter fun j ↦ q j = true).card := by
        rw [hico_cons, Finset.filter_insert]
        simp only [hqk_f, Bool.false_eq_true, ↓reduceIte]
      have hbase_nonneg : 0 ≤ 1 - c / ((p - tFn k : ℕ) : ℝ) := by
        rw [sub_nonneg, div_le_one hm_pos]
        exact hc1.trans h1m_le
      have hih' :
          ccPhi (p - tFn k) c
            ((Finset.Ico (k + 1) p).filter fun j ↦ q j = false).card
            ((Finset.Ico (k + 1) p).filter fun j ↦ q j = true).card ≤
          ccDualTail p c q d' := by
        have h1 :
            ccPhi (p - tFn (k + 1)) c
              ((Finset.Ico (k + 1) p).filter fun j ↦ q j = false).card
              ((Finset.Ico (k + 1) p).filter fun j ↦ q j = true).card ≤
            ccDualTail p c q d' := hk_succ ▸ hih
        rwa [htk1_eq] at h1
      rw [hf_eq, hr_eq, ccPhi_succ_left (p - tFn k) c]
      simp only [hqk_f, Bool.false_eq_true, ↓reduceIte]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hih' hbase_nonneg)

private lemma ccDualTail_nonneg_and_le_div (p : ℕ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (q : ℕ → Bool) :
    ∀ d ≤ p,
      let t := ((Finset.range (p - d)).filter fun j ↦ q j = true).card
      0 ≤ ccDualTail p c q d ∧ ccDualTail p c q d ≤ (d : ℝ) / ((p - t : ℕ) : ℝ) := by
  let tFn : ℕ → ℕ := fun i ↦ ((Finset.range i).filter fun j ↦ q j = true).card
  intro d hd
  induction d with
  | zero => simp [ccDualTail]
  | succ d' ih =>
    have hd' : d' ≤ p := Nat.le_of_succ_le hd
    have hih := ih hd'
    set k := p - (d' + 1)
    have hk_succ : p - d' = k + 1 := by omega
    have htk_le : tFn k ≤ k :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range k)
    have hm_ge : 1 ≤ p - tFn k := by omega
    have hm_pos : (0 : ℝ) < ((p - tFn k : ℕ) : ℝ) := Nat.cast_pos.mpr hm_ge
    have h1m_le : (1 : ℝ) ≤ ((p - tFn k : ℕ) : ℝ) := by exact_mod_cast hm_ge
    have ht_succ : tFn (k + 1) = tFn k + if q k = true then 1 else 0 := by
      simp only [tFn, Finset.range_add_one, Finset.filter_insert]
      split_ifs <;> simp
    have hih_le : ccDualTail p c q d' ≤ (d' : ℝ) / ((p - tFn (k + 1) : ℕ) : ℝ) :=
      hk_succ ▸ hih.2
    change 0 ≤ 1 / ((p - tFn k : ℕ) : ℝ) +
        (1 - (if q k then (1 : ℝ) else c) / ((p - tFn k : ℕ) : ℝ)) * ccDualTail p c q d' ∧
      1 / ((p - tFn k : ℕ) : ℝ) +
        (1 - (if q k then (1 : ℝ) else c) / ((p - tFn k : ℕ) : ℝ)) * ccDualTail p c q d' ≤
      ((d' + 1 : ℕ) : ℝ) / ((p - tFn k : ℕ) : ℝ)
    set α : ℝ := if q k then 1 else c
    have hα_le : α ≤ 1 := by
      by_cases hqk : q k = true <;> simp [α, hqk, hc1]
    have hbase_nonneg : 0 ≤ 1 - α / ((p - tFn k : ℕ) : ℝ) := by
      rw [sub_nonneg, div_le_one hm_pos]
      exact hα_le.trans h1m_le
    refine ⟨add_nonneg (div_nonneg zero_le_one hm_pos.le) (mul_nonneg hbase_nonneg hih.1), ?_⟩
    by_cases hqk : q k = true
    · have hα_eq : α = 1 := by simp [α, hqk]
      rw [hα_eq]
      by_cases hd0 : d' = 0
      · subst hd0
        simp [ccDualTail]
      · have ht_step : tFn (k + 1) = tFn k + 1 := by simp [ht_succ, hqk]
        have htk1_le : tFn (k + 1) ≤ k + 1 :=
          (Finset.card_filter_le _ _).trans_eq (Finset.card_range (k + 1))
        have hm'_pos_nat : 1 ≤ p - tFn (k + 1) := by omega
        have hm'_pos : (0 : ℝ) < ((p - tFn (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr hm'_pos_nat
        have hm_eq : ((p - tFn k : ℕ) : ℝ) = ((p - tFn (k + 1) : ℕ) : ℝ) + 1 := by
          have hnat : p - tFn k = (p - tFn (k + 1)) + 1 := by omega
          rw [hnat]
          push_cast
          rfl
        have hcoeff : 1 - 1 / ((p - tFn k : ℕ) : ℝ) =
            ((p - tFn (k + 1) : ℕ) : ℝ) / ((p - tFn k : ℕ) : ℝ) := by
          rw [hm_eq]
          have hne : ((p - tFn (k + 1) : ℕ) : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne]
          ring
        have hcoeff_nonneg : 0 ≤ 1 - 1 / ((p - tFn k : ℕ) : ℝ) := by
          rw [hcoeff]
          positivity
        calc
          1 / ((p - tFn k : ℕ) : ℝ) + (1 - 1 / ((p - tFn k : ℕ) : ℝ)) * ccDualTail p c q d'
              ≤ 1 / ((p - tFn k : ℕ) : ℝ) +
                  (1 - 1 / ((p - tFn k : ℕ) : ℝ)) *
                    ((d' : ℝ) / ((p - tFn (k + 1) : ℕ) : ℝ)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hih_le hcoeff_nonneg)
          _ = ((d' + 1 : ℕ) : ℝ) / ((p - tFn k : ℕ) : ℝ) := by
            rw [hcoeff]
            push_cast
            field_simp [hm_pos.ne', hm'_pos.ne']
            ring
    · have hqk_f : q k = false := Bool.eq_false_iff.mpr hqk
      have hα_eq : α = c := by simp [α, hqk_f]
      have ht_eq : tFn (k + 1) = tFn k := by simp [ht_succ, hqk_f]
      rw [hα_eq]
      rw [ht_eq] at hih_le
      have hbase_le_one : 1 - c / ((p - tFn k : ℕ) : ℝ) ≤ 1 := by
        have : 0 ≤ c / ((p - tFn k : ℕ) : ℝ) := div_nonneg hc0 hm_pos.le
        linarith
      have hmul : (1 - c / ((p - tFn k : ℕ) : ℝ)) * ccDualTail p c q d' ≤
          (d' : ℝ) / ((p - tFn k : ℕ) : ℝ) :=
        (mul_le_of_le_one_left hih.1 hbase_le_one).trans hih_le
      have hadd : 1 / ((p - tFn k : ℕ) : ℝ) + (d' : ℝ) / ((p - tFn k : ℕ) : ℝ) =
          ((d' + 1 : ℕ) : ℝ) / ((p - tFn k : ℕ) : ℝ) := by
        push_cast
        ring
      linarith

private lemma ccDualTail_nonneg (p : ℕ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (q : ℕ → Bool) :
    ∀ d ≤ p, 0 ≤ ccDualTail p c q d ∧ ccDualTail p c q d ≤ 1 := by
  intro d hd
  have h := ccDualTail_nonneg_and_le_div p c hc0 hc1 q d hd
  refine ⟨h.1, ?_⟩
  by_cases hd0 : d = 0
  · subst hd0
    simp [ccDualTail]
  · set t := ((Finset.range (p - d)).filter fun j ↦ q j = true).card
    have ht_le : t ≤ p - d :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range (p - d))
    have hd_le_m : d ≤ p - t := by omega
    have hm_pos : (0 : ℝ) < ((p - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcast : (d : ℝ) ≤ ((p - t : ℕ) : ℝ) := by exact_mod_cast hd_le_m
    exact h.2.trans ((div_le_one hm_pos).mpr hcast)

private lemma sum_diff_mul_range_sum {p : ℕ} {S a : ℕ → ℝ}
    (htel : ∀ r ≤ p, ∑ k ∈ Finset.Ico (p - r) p, (S k - S (k + 1)) = S (p - r)) :
    ∑ k ∈ Finset.range p, (S k - S (k + 1)) * (∑ j ∈ Finset.range k, a j) =
      ∑ j ∈ Finset.range p, a j * S (j + 1) := by
  have h1 :
      ∑ k ∈ Finset.range p, (S k - S (k + 1)) * (∑ j ∈ Finset.range k, a j) =
      ∑ k ∈ Finset.range p, ∑ j ∈ Finset.range p,
        (if j < k then (S k - S (k + 1)) * a j else 0) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hflt : (Finset.range p).filter (fun j ↦ j < k) = Finset.range k := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      have := Finset.mem_range.mp hk
      omega
    rw [hflt]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < p := Finset.mem_range.mp hj
  have hflt : (Finset.range p).filter (fun k ↦ j < k) = Finset.Ico (j + 1) p := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [← Finset.sum_filter, hflt, ← Finset.sum_mul]
  have htail : ∑ k ∈ Finset.Ico (j + 1) p, (S k - S (k + 1)) = S (j + 1) := by
    have h := htel (p - (j + 1)) (Nat.sub_le p (j + 1))
    have hsub : p - (p - (j + 1)) = j + 1 := by omega
    rwa [hsub] at h
  rw [htail, mul_comm]

private lemma cc_lp_recombine {p : ℕ} {c P : ℝ} (q : ℕ → Bool) (ρ : ℕ → ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hstep : ∀ i < p,
      c * (∑ j ∈ Finset.range i, if q j = false then ρ j else 0) +
        (∑ j ∈ Finset.range i, if q j = true then ρ j else 0) +
        (((p - ((Finset.range i).filter fun j ↦ q j = true).card : ℕ) : ℝ)) * ρ i ≥ P) :
    ccDualTail p c q p * P ≤ ∑ j ∈ Finset.range p, ρ j := by
  let tFn : ℕ → ℕ := fun i ↦ ((Finset.range i).filter fun j ↦ q j = true).card
  let S : ℕ → ℝ := fun k ↦ ccDualTail p c q (p - k)
  have hS_step : ∀ k < p, S k =
      1 / ((p - tFn k : ℕ) : ℝ) +
        (1 - (if q k then (1 : ℝ) else c) / ((p - tFn k : ℕ) : ℝ)) * S (k + 1) := by
    intro k hk
    have hsub : p - k = (p - (k + 1)) + 1 := by omega
    have hsub' : p - ((p - (k + 1)) + 1) = k := by omega
    dsimp [S]
    rw [hsub, ccDualTail, hsub']
  have hS_le_one : ∀ k ≤ p, 0 ≤ S k ∧ S k ≤ 1 := fun k _ ↦
    ccDualTail_nonneg p c hc0 hc1 q (p - k) (Nat.sub_le p k)
  have hlam_nonneg : ∀ k < p, 0 ≤ S k - S (k + 1) := by
    intro k hk
    have htk_le : tFn k ≤ k :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range k)
    have hm_pos : (0 : ℝ) < ((p - tFn k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    set α : ℝ := if q k then 1 else c
    have hα_le : α ≤ 1 := by
      by_cases hqk : q k = true <;> simp [α, hqk, hc1]
    have hSk1_le : S (k + 1) ≤ 1 := (hS_le_one (k + 1) hk).2
    have hSk1_nonneg : 0 ≤ S (k + 1) := (hS_le_one (k + 1) hk).1
    have hmul_le : α * S (k + 1) ≤ 1 := by nlinarith
    rw [hS_step k hk]
    have hid : 1 / ((p - tFn k : ℕ) : ℝ) + (1 - α / ((p - tFn k : ℕ) : ℝ)) * S (k + 1) -
        S (k + 1) = (1 - α * S (k + 1)) / ((p - tFn k : ℕ) : ℝ) := by
      field_simp [hm_pos.ne']
      ring
    rw [hid]
    exact div_nonneg (sub_nonneg.mpr hmul_le) hm_pos.le
  have htel : ∀ r ≤ p,
      ∑ k ∈ Finset.Ico (p - r) p, (S k - S (k + 1)) = S (p - r) := by
    intro r hr
    induction r with
    | zero => simp [S, ccDualTail]
    | succ r' ih =>
      have hk_lt : p - (r' + 1) < p := by omega
      have hico_cons : Finset.Ico (p - (r' + 1)) p =
          insert (p - (r' + 1)) (Finset.Ico (p - r') p) := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnot_mem : p - (r' + 1) ∉ Finset.Ico (p - r') p := by
        simp only [Finset.mem_Ico]
        omega
      have hsucc : p - (r' + 1) + 1 = p - r' := by omega
      rw [hico_cons, Finset.sum_insert hnot_mem, ih (Nat.le_of_succ_le hr), hsucc]
      ring
  have hS0_sum : S 0 = ∑ k ∈ Finset.range p, (S k - S (k + 1)) := by
    have h := htel p le_rfl
    simpa [Nat.Ico_zero_eq_range] using h.symm
  have hcoeff_j : ∀ j < p,
      ((p - tFn j : ℕ) : ℝ) * (S j - S (j + 1)) +
        (if q j then (1 : ℝ) else c) * S (j + 1) = 1 := by
    intro j hj
    have htk_le : tFn j ≤ j :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range j)
    have hm_pos : (0 : ℝ) < ((p - tFn j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hS_step j hj]
    field_simp [hm_pos.ne']
    ring
  have hsum_eq :
      ∑ k ∈ Finset.range p, (S k - S (k + 1)) *
        (c * (∑ j ∈ Finset.range k, if q j = false then ρ j else 0) +
          (∑ j ∈ Finset.range k, if q j = true then ρ j else 0) +
          ((p - tFn k : ℕ) : ℝ) * ρ k) =
      ∑ j ∈ Finset.range p, ρ j := by
    have hswap1 :
        ∑ k ∈ Finset.range p, (S k - S (k + 1)) *
          (c * ∑ j ∈ Finset.range k, if q j = false then ρ j else 0) =
        ∑ j ∈ Finset.range p,
          (if q j = false then c * ρ j else 0) * S (j + 1) := by
      have hc_in :
          ∑ k ∈ Finset.range p, (S k - S (k + 1)) *
            (c * ∑ j ∈ Finset.range k, if q j = false then ρ j else 0) =
          ∑ k ∈ Finset.range p, (S k - S (k + 1)) *
            (∑ j ∈ Finset.range k, if q j = false then c * ρ j else 0) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      rw [hc_in]
      exact sum_diff_mul_range_sum htel
    have hswap2 :
        ∑ k ∈ Finset.range p, (S k - S (k + 1)) *
          (∑ j ∈ Finset.range k, if q j = true then ρ j else 0) =
        ∑ j ∈ Finset.range p,
          (if q j = true then ρ j else 0) * S (j + 1) :=
      sum_diff_mul_range_sum htel
    have hsplit :
        ∑ k ∈ Finset.range p, (S k - S (k + 1)) *
          (c * (∑ j ∈ Finset.range k, if q j = false then ρ j else 0) +
            (∑ j ∈ Finset.range k, if q j = true then ρ j else 0) +
            ((p - tFn k : ℕ) : ℝ) * ρ k) =
        (∑ k ∈ Finset.range p, (S k - S (k + 1)) *
          (c * ∑ j ∈ Finset.range k, if q j = false then ρ j else 0)) +
        (∑ k ∈ Finset.range p, (S k - S (k + 1)) *
          (∑ j ∈ Finset.range k, if q j = true then ρ j else 0)) +
        (∑ k ∈ Finset.range p, (S k - S (k + 1)) * (((p - tFn k : ℕ) : ℝ) * ρ k)) := by
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hsplit, hswap1, hswap2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < p := Finset.mem_range.mp hj
    have hcj := hcoeff_j j hj_lt
    by_cases hqj : q j = true
    · simp only [hqj, Bool.true_eq_false, ↓reduceIte, zero_mul, zero_add, one_mul] at hcj ⊢
      calc
        ρ j * S (j + 1) + (S j - S (j + 1)) * (((p - tFn j : ℕ) : ℝ) * ρ j)
            = (((p - tFn j : ℕ) : ℝ) * (S j - S (j + 1)) + S (j + 1)) * ρ j := by ring
        _ = 1 * ρ j := by rw [hcj]
        _ = ρ j := one_mul _
    · simp only [hqj, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero] at hcj ⊢
      calc
        c * ρ j * S (j + 1) + (S j - S (j + 1)) * (((p - tFn j : ℕ) : ℝ) * ρ j)
            = (((p - tFn j : ℕ) : ℝ) * (S j - S (j + 1)) + c * S (j + 1)) * ρ j := by ring
        _ = 1 * ρ j := by rw [hcj]
        _ = ρ j := one_mul _
  have hS0_eq : S 0 = ccDualTail p c q p := by simp [S]
  calc
    ccDualTail p c q p * P = S 0 * P := by rw [hS0_eq]
    _ = ∑ k ∈ Finset.range p, (S k - S (k + 1)) * P := by rw [hS0_sum, Finset.sum_mul]
    _ ≤ ∑ k ∈ Finset.range p, (S k - S (k + 1)) *
          (c * (∑ j ∈ Finset.range k, if q j = false then ρ j else 0) +
            (∑ j ∈ Finset.range k, if q j = true then ρ j else 0) +
            ((p - tFn k : ℕ) : ℝ) * ρ k) :=
        Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_left (hstep k (Finset.mem_range.mp hk))
            (hlam_nonneg k (Finset.mem_range.mp hk))
    _ = ∑ j ∈ Finset.range p, ρ j := hsum_eq

private lemma curvatureGreedyFactor_le_ccPhi_zero {p : ℕ} (hp : 1 ≤ p) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) {f : ℕ} (hf : f ≤ p) :
    (if c = 0 then (1 : ℝ) else (1 - (1 - c / (p : ℝ)) ^ p) / c) ≤ ccPhi p c f (p - f) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  by_cases hc : c = 0
  · subst hc
    simp only [↓reduceIte, ccPhi, sub_zero, zero_div, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, one_mul]
    have hcast : ((p - f : ℕ) : ℝ) = (p : ℝ) - (f : ℝ) := Nat.cast_sub hf
    rw [hcast]
    field_simp [hp_pos.ne']
    linarith
  · simp only [hc, ↓reduceIte]
    have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
    have h1p_le : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hbase_nonneg : 0 ≤ 1 - c / (p : ℝ) := by
      rw [sub_nonneg, div_le_one hp_pos]
      exact hc1.trans h1p_le
    have hx_ge : -2 ≤ -(c / (p : ℝ)) := by
      have hdiv_le : c / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (hc1.trans h1p_le)
      linarith
    have hbern : 1 + ((p - f : ℕ) : ℝ) * (-(c / (p : ℝ))) ≤ (1 - c / (p : ℝ)) ^ (p - f) := by
      simpa [sub_eq_add_neg] using one_add_mul_le_pow hx_ge (p - f)
    have hbrack :
        0 ≤ ((1 - c / (p : ℝ)) ^ (p - f) - 1) / c + ((p - f : ℕ) : ℝ) / (p : ℝ) := by
      have hnum :
          0 ≤ ((1 - c / (p : ℝ)) ^ (p - f) - 1) + c * (((p - f : ℕ) : ℝ) / (p : ℝ)) := by
        have hid : c * (((p - f : ℕ) : ℝ) / (p : ℝ)) =
            -((p - f : ℕ) : ℝ) * (-(c / (p : ℝ))) := by ring
        linarith
      have hdiv : 0 ≤ (((1 - c / (p : ℝ)) ^ (p - f) - 1) +
          c * (((p - f : ℕ) : ℝ) / (p : ℝ))) / c := div_nonneg hnum hc_pos.le
      have heq :
          (((1 - c / (p : ℝ)) ^ (p - f) - 1) + c * (((p - f : ℕ) : ℝ) / (p : ℝ))) / c =
          ((1 - c / (p : ℝ)) ^ (p - f) - 1) / c + ((p - f : ℕ) : ℝ) / (p : ℝ) := by
        field_simp [hc_pos.ne']
      exact heq ▸ hdiv
    have hpow_split : (1 - c / (p : ℝ)) ^ p =
        (1 - c / (p : ℝ)) ^ f * (1 - c / (p : ℝ)) ^ (p - f) := by
      rw [← pow_add, Nat.add_sub_of_le hf]
    rw [ccPhi_eq_div hp_pos.ne' hc]
    have hdiff :
        ((1 - (1 - c / (p : ℝ)) ^ f) / c +
            (1 - c / (p : ℝ)) ^ f * (((p - f : ℕ) : ℝ) / (p : ℝ))) -
          (1 - (1 - c / (p : ℝ)) ^ p) / c =
        (1 - c / (p : ℝ)) ^ f *
          (((1 - c / (p : ℝ)) ^ (p - f) - 1) / c + ((p - f : ℕ) : ℝ) / (p : ℝ)) := by
      rw [hpow_split]
      field_simp [hc_pos.ne', hp_pos.ne']
      ring
    have hnonneg : 0 ≤
        ((1 - (1 - c / (p : ℝ)) ^ f) / c +
            (1 - c / (p : ℝ)) ^ f * (((p - f : ℕ) : ℝ) / (p : ℝ))) -
          (1 - (1 - c / (p : ℝ)) ^ p) / c := by
      rw [hdiff]
      exact mul_nonneg (pow_nonneg hbase_nonneg f) hbrack
    linarith

/-- Conforti–Cornuéjols curvature-dependent cardinality greedy approximation factor
`(1 - (1 - c / p) ^ p) / c`, extended continuously to `1` at `c = 0`. -/
noncomputable def curvatureGreedyFactor (c : ℝ) (p : ℕ) : ℝ :=
  if c = 0 then 1 else (1 - (1 - c / (p : ℝ)) ^ p) / c

theorem curvatureGreedyFactor_def (c : ℝ) (p : ℕ) :
    curvatureGreedyFactor c p =
      if c = 0 then 1 else (1 - (1 - c / (p : ℝ)) ^ p) / c := by rfl

/-- Conforti–Cornuéjols exponential curvature approximation factor `(1 - exp (-c)) / c`,
extended continuously to `1` at `c = 0`. -/
noncomputable def curvatureExpFactor (c : ℝ) : ℝ :=
  if c = 0 then 1 else (1 - Real.exp (-c)) / c

theorem curvatureExpFactor_def (c : ℝ) :
    curvatureExpFactor c = if c = 0 then 1 else (1 - Real.exp (-c)) / c := by rfl

/-- `curvatureExpFactor c` is nonnegative for all `0 ≤ c`. -/
theorem curvatureExpFactor_nonneg {c : ℝ} (hc0 : 0 ≤ c) : 0 ≤ curvatureExpFactor c := by
  by_cases hc : c = 0
  · simp [curvatureExpFactor_def, hc]
  · rw [curvatureExpFactor_def]
    simp only [hc, ↓reduceIte]
    have hexp : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact div_nonneg (sub_nonneg.mpr hexp) hc0

/-- `curvatureExpFactor c` is at most `1` for all `0 ≤ c`. -/
theorem curvatureExpFactor_le_one {c : ℝ} (hc0 : 0 ≤ c) : curvatureExpFactor c ≤ 1 := by
  by_cases hc : c = 0
  · simp [curvatureExpFactor_def, hc]
  · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
    rw [curvatureExpFactor_def]
    simp only [hc, ↓reduceIte]
    rw [div_le_one hc_pos]
    have hle := Real.add_one_le_exp (-c)
    linarith

/-- `curvatureGreedyFactor c p` is at most `1` for all `0 ≤ c ≤ 1` and `1 ≤ p`. -/
theorem curvatureGreedyFactor_le_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {p : ℕ} (hp : 1 ≤ p) :
    curvatureGreedyFactor c p ≤ 1 := by
  by_cases hc : c = 0
  · simp [curvatureGreedyFactor_def, hc]
  · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    have h1p_le : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hx_ge : -2 ≤ -(c / (p : ℝ)) := by
      have hdiv_le : c / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (hc1.trans h1p_le)
      linarith
    have hbern : 1 + (p : ℝ) * (-(c / (p : ℝ))) ≤ (1 - c / (p : ℝ)) ^ p := by
      simpa [sub_eq_add_neg] using one_add_mul_le_pow hx_ge p
    have hmul_p : (p : ℝ) * (-(c / (p : ℝ))) = -c := by
      field_simp [hp_pos.ne']
    rw [curvatureGreedyFactor_def]
    simp only [hc, ↓reduceIte]
    rw [div_le_one hc_pos]
    linarith

/-- `curvatureExpFactor c ≤ curvatureGreedyFactor c p` for all `0 ≤ c ≤ 1` and `1 ≤ p`. -/
theorem curvatureExpFactor_le_curvatureGreedyFactor {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {p : ℕ} (hp : 1 ≤ p) :
    curvatureExpFactor c ≤ curvatureGreedyFactor c p := by
  by_cases hc : c = 0
  · simp [curvatureExpFactor_def, curvatureGreedyFactor_def, hc]
  · have h1p_le : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hcp : c ≤ (p : ℝ) := hc1.trans h1p_le
    rw [curvatureExpFactor_def, curvatureGreedyFactor_def]
    simp only [hc, ↓reduceIte]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_left (Real.one_sub_div_pow_le_exp_neg hcp) 1) hc0

/-- Antitonicity of `curvatureExpFactor`: if `0 ≤ c₁ ≤ c₂`, then
`curvatureExpFactor c₂ ≤ curvatureExpFactor c₁`. -/
theorem curvatureExpFactor_anti {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hcc : c₁ ≤ c₂) :
    curvatureExpFactor c₂ ≤ curvatureExpFactor c₁ := by
  by_cases h1 : c₁ = 0
  · subst h1
    simpa [curvatureExpFactor_def] using curvatureExpFactor_le_one hcc
  · have hc₁_pos : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm h1)
    have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁_pos hcc
    rw [curvatureExpFactor_def, curvatureExpFactor_def]
    simp only [h1, hc₂_pos.ne', ↓reduceIte]
    rw [div_le_div_iff₀ hc₂_pos hc₁_pos]
    have hexp_u : -(c₂ - c₁) + 1 ≤ Real.exp (-(c₂ - c₁)) := Real.add_one_le_exp _
    have hexp_c1 : c₁ + 1 ≤ Real.exp c₁ := Real.add_one_le_exp c₁
    have hexp_neg1_pos : 0 < Real.exp (-c₁) := Real.exp_pos (-c₁)
    have hmul_u : Real.exp (-c₁) * (1 - (c₂ - c₁)) ≤ Real.exp (-c₁) * Real.exp (-(c₂ - c₁)) :=
      mul_le_mul_of_nonneg_left (by linarith) hexp_neg1_pos.le
    have hexp_c2 : Real.exp (-c₂) = Real.exp (-c₁) * Real.exp (-(c₂ - c₁)) := by
      rw [← Real.exp_add]
      ring_nf
    have hmul_c1 : (1 + c₁) * Real.exp (-c₁) ≤ Real.exp c₁ * Real.exp (-c₁) :=
      mul_le_mul_of_nonneg_right (by linarith) hexp_neg1_pos.le
    have hexp_one : Real.exp c₁ * Real.exp (-c₁) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsub_u : Real.exp (-c₁) * (1 - (c₂ - c₁)) ≤ Real.exp (-c₂) := by
      rwa [hexp_c2]
    have h1_le : c₁ * Real.exp (-c₁) ≤ 1 - Real.exp (-c₁) := by linarith
    nlinarith

/-- **Conforti–Cornuéjols (1984) Curvature-Greedy Approximation Theorem**: let `g : Finset E → ℝ`
be monotone and submodular, let `D : Finset E` be a finite ground domain, let `1 ≤ p`, and let
`(seq, out)` be any valid constrained greedy run on `(g, D, {S ⊆ D | S.card ≤ p})`. Then for
every benchmark `T ⊆ D` with `T.card ≤ p`, setting `c = submodularCurvature g D`:
`curvatureGreedyFactor c p * (g T - g ∅) ≤ g out - g ∅` and
`curvatureExpFactor c * (g T - g ∅) ≤ g out - g ∅`. -/
theorem IsGreedyFamilyRun.approx_of_submodularCurvature {E : Type*} [DecidableEq E]
    {g : Finset E → ℝ} (hg_mono : Monotone g) (hg_sub : TauCeti.IsSubmodular g)
    {D : Finset E} {p : ℕ} (hp : 1 ≤ p) {seq : ℕ → Finset E} {out : Finset E}
    (hrun : IsGreedyFamilyRun g D {S : Finset E | S ⊆ D ∧ S.card ≤ p} seq out)
    {T : Finset E} (hTD : T ⊆ D) (hTp : T.card ≤ p) :
    curvatureGreedyFactor (submodularCurvature g D) p * (g T - g ∅) ≤ g out - g ∅ ∧
      curvatureExpFactor (submodularCurvature g D) * (g T - g ∅) ≤ g out - g ∅ := by
  let ℱ : Set (Finset E) := {S : Finset E | S ⊆ D ∧ S.card ≤ p}
  have hrun' := isGreedyFamilyRun_iff.mp hrun
  have hP : 0 ≤ g T - g ∅ := sub_nonneg.mpr (hg_mono (Finset.empty_subset T))
  set c := submodularCurvature g D
  have hc0 : 0 ≤ c := submodularCurvature_nonneg hg_mono hg_sub D
  have hc1 : c ≤ 1 := submodularCurvature_le_one hg_mono D
  have hce_le_cc : curvatureExpFactor c ≤ curvatureGreedyFactor c p :=
    curvatureExpFactor_le_curvatureGreedyFactor hc0 hc1 hp
  suffices hcc : curvatureGreedyFactor c p * (g T - g ∅) ≤ g out - g ∅ from
    ⟨hcc, (mul_le_mul_of_nonneg_right hce_le_cc hP).trans hcc⟩
  by_cases hpD : p ≤ D.card
  · obtain ⟨hpref, hout_eq⟩ := IsGreedyFamilyRun.card_prefix_and_out_eq hrun
    have hm_eq : min p D.card = p := min_eq_left hpD
    rw [hm_eq] at hpref hout_eq
    have hstep_ex : ∀ i < p, ∃ m ∈ greedyCandidates D ℱ (seq i),
        seq (i + 1) = insert m (seq i) ∧
          ∀ y ∈ greedyCandidates D ℱ (seq i),
            marginalReturn g y (seq i) ≤ marginalReturn g m (seq i) := by
      intro i hi
      have hcand_ne := (hpref i hi.le).2 hi
      rcases isGreedyFamilyStep_iff.mp (hrun'.2.1 i) with ⟨hemp, _⟩ | hstep
      · exact False.elim (hcand_ne.ne_empty hemp)
      · exact hstep
    let elem : ℕ → E := fun i ↦
      if hi : i < p then Classical.choose (hstep_ex i hi)
      else Classical.choose (hstep_ex 0 (by omega))
    have helem_mem : ∀ i < p, elem i ∈ greedyCandidates D ℱ (seq i) := by
      intro i hi
      simp only [elem, hi, ↓reduceDIte]
      exact (Classical.choose_spec (hstep_ex i hi)).1
    have hseq_ins : ∀ i < p, seq (i + 1) = insert (elem i) (seq i) := by
      intro i hi
      simp only [elem, hi, ↓reduceDIte]
      exact (Classical.choose_spec (hstep_ex i hi)).2.1
    have helem_max : ∀ i < p, ∀ y ∈ greedyCandidates D ℱ (seq i),
        marginalReturn g y (seq i) ≤ g (seq (i + 1)) - g (seq i) := by
      intro i hi y hy
      rw [hseq_ins i hi, marginalReturn_def]
      simp only [elem, hi, ↓reduceDIte]
      exact (Classical.choose_spec (hstep_ex i hi)).2.2 y hy
    have helem_inj : ∀ i j, i < p → j < p → i < j → elem i ≠ elem j := by
      intro i j hi hj hij heq
      have hi_mem : elem i ∈ seq (i + 1) := by
        rw [hseq_ins i hi]
        exact Finset.mem_insert_self _ _
      have hi_sub : seq (i + 1) ⊆ seq j := hrun.seq_mono hij
      have hj_not : elem j ∉ seq j := (mem_greedyCandidates_iff.mp (helem_mem j hj)).2.1
      exact hj_not (heq ▸ hi_sub hi_mem)
    let q : ℕ → Bool := fun i ↦ decide (elem i ∈ T)
    let tFn : ℕ → ℕ := fun i ↦ ((Finset.range i).filter fun j ↦ q j = true).card
    have h_true_set : ∀ i ≤ p,
        ((Finset.range i).filter fun j ↦ q j = true).image elem = seq i ∩ T := by
      intro i hi
      induction i with
      | zero => simp [hrun'.1]
      | succ j ih =>
        have hj : j < p := Nat.lt_of_succ_le hi
        rw [Finset.range_add_one, Finset.filter_insert]
        by_cases hqj : q j = true
        · have hjT : elem j ∈ T := of_decide_eq_true hqj
          simp only [hqj, ↓reduceIte]
          rw [Finset.image_insert, ih hj.le, hseq_ins j hj]
          ext x
          simp only [Finset.mem_insert, Finset.mem_inter]
          constructor
          · rintro (rfl | ⟨hxS, hxT⟩)
            · exact ⟨Or.inl rfl, hjT⟩
            · exact ⟨Or.inr hxS, hxT⟩
          · rintro ⟨rfl | hxS, hxT⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxS, hxT⟩
        · have hjT : elem j ∉ T := fun hm ↦ hqj (decide_eq_true hm)
          have hqj_f : q j = false := Bool.eq_false_iff.mpr hqj
          simp only [hqj_f, Bool.false_eq_true, ↓reduceIte]
          rw [ih hj.le, hseq_ins j hj]
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hxS, hxT⟩
            exact ⟨Or.inr hxS, hxT⟩
          · rintro ⟨rfl | hxS, hxT⟩
            · exact False.elim (hjT hxT)
            · exact ⟨hxS, hxT⟩
    have h_false_set : ∀ i ≤ p,
        Disjoint T (((Finset.range i).filter fun j ↦ q j = false).image elem) ∧
        (((Finset.range i).filter fun j ↦ q j = false).image elem) ⊆ D := by
      intro i hi
      refine ⟨Finset.disjoint_left.mpr fun x hxT hxIm ↦ ?_,
        Finset.image_subset_iff.mpr fun j hj ↦ ?_⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxIm
        have hqf : q j = false := (Finset.mem_filter.mp hj).2
        exact Bool.eq_false_iff.mp hqf (decide_eq_true hxT)
      · have hj_lt : j < p :=
          lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hi
        exact (mem_greedyCandidates_iff.mp (helem_mem j hj_lt)).1
    let ρ : ℕ → ℝ := fun j ↦ g (seq (j + 1)) - g (seq j)
    have hρ_nonneg : ∀ j, 0 ≤ ρ j := fun j ↦
      sub_nonneg.mpr (hg_mono (hrun.seq_mono (Nat.le_succ j)))
    have hstep_lp : ∀ i < p,
        c * (∑ j ∈ Finset.range i, if q j = false then ρ j else 0) +
          (∑ j ∈ Finset.range i, if q j = true then ρ j else 0) +
          ((p - tFn i : ℕ) : ℝ) * ρ i ≥ g T - g ∅ := by
      intro i hi
      let R_i := ((Finset.range i).filter fun j ↦ q j = false).image elem
      have hR_disj : Disjoint T R_i := (h_false_set i hi.le).1
      have hR_sub : R_i ⊆ D := (h_false_set i hi.le).2
      have hcurv_R : (1 - c) * ∑ x ∈ R_i, marginalReturn g x ∅ ≤ g (T ∪ R_i) - g T :=
        one_sub_submodularCurvature_mul_sum_le hg_mono hg_sub hTD hR_sub hR_disj
      have hsum_R_ge : ∑ j ∈ Finset.range i, (if q j = false then ρ j else 0) ≤
          ∑ x ∈ R_i, marginalReturn g x ∅ := by
        rw [← Finset.sum_filter]
        have hinj : Set.InjOn elem ↑((Finset.range i).filter fun j ↦ q j = false) := by
          intro a ha b hb hab
          have ha_lt : a < p :=
            lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp ha).1) hi.le
          have hb_lt : b < p :=
            lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) hi.le
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · exact False.elim (helem_inj a b ha_lt hb_lt hlt hab)
          · rfl
          · exact False.elim (helem_inj b a hb_lt ha_lt hgt hab.symm)
        rw [Finset.sum_image hinj]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_lt : j < p :=
          lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hi.le
        have hmr_eq : ρ j = marginalReturn g (elem j) (seq j) := by
          rw [marginalReturn_def, ← hseq_ins j hj_lt]
        rw [hmr_eq]
        exact hg_sub.marginalReturn_le_of_subset (Finset.empty_subset (seq j))
          (mem_greedyCandidates_iff.mp (helem_mem j hj_lt)).2.1
      have h1c_nonneg : 0 ≤ 1 - c := sub_nonneg.mpr hc1
      have hlower_union : (1 - c) * ∑ j ∈ Finset.range i, (if q j = false then ρ j else 0) ≤
          g (T ∪ R_i) - g T :=
        (mul_le_mul_of_nonneg_left hsum_R_ge h1c_nonneg).trans hcurv_R
      have hunion_sub : T ∪ R_i ⊆ seq i ∪ T := by
        refine Finset.union_subset Finset.subset_union_right ?_
        intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        have hji : j < i := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have hjp : j < p := hji.trans hi
        have hmem_succ : elem j ∈ seq (j + 1) := by
          rw [hseq_ins j hjp]
          exact Finset.mem_insert_self _ _
        exact Finset.mem_union_left T (hrun.seq_mono hji hmem_succ)
      have hg_union_le : g (T ∪ R_i) ≤ g (seq i ∪ T) := hg_mono hunion_sub
      have hsub_Si :
          g (seq i ∪ T) - g (seq i) ≤ ∑ x ∈ T \ seq i, marginalReturn g x (seq i) := by
        have h1 := (hg_sub.isSubmodularOver Set.univ).sub_le_sum_marginalReturn isLowerSet_univ
          (Finset.disjoint_sdiff : Disjoint (seq i) (T \ seq i)) (Set.mem_univ _)
        rwa [Finset.union_sdiff_self_eq_union] at h1
      have hsub_cand : T \ seq i ⊆ greedyCandidates D ℱ (seq i) := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        refine mem_greedyCandidates_iff.mpr ⟨hTD hx.1, hx.2, ?_⟩
        refine ⟨Finset.insert_subset_iff.mpr ⟨hTD hx.1, hrun.seq_subset i⟩, ?_⟩
        rw [Finset.card_insert_of_notMem hx.2, (hpref i hi.le).1]
        exact hi
      have hsum_Si_le : ∑ x ∈ T \ seq i, marginalReturn g x (seq i) ≤
          ((T \ seq i).card : ℝ) * ρ i := by
        calc
          ∑ x ∈ T \ seq i, marginalReturn g x (seq i)
              ≤ ∑ _x ∈ T \ seq i, ρ i :=
            Finset.sum_le_sum fun x hx ↦ helem_max i hi x (hsub_cand hx)
          _ = ((T \ seq i).card : ℝ) * ρ i := by rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_inter_eq : (seq i ∩ T).card = tFn i := by
        rw [← h_true_set i hi.le, Finset.card_image_of_injOn]
        intro a ha b hb hab
        have ha_lt : a < p :=
          lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp ha).1) hi.le
        have hb_lt : b < p :=
          lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) hi.le
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact False.elim (helem_inj a b ha_lt hb_lt hlt hab)
        · rfl
        · exact False.elim (helem_inj b a hb_lt ha_lt hgt hab.symm)
      have hcard_sdiff_le : (T \ seq i).card ≤ p - tFn i := by
        have h1 : (T ∩ seq i).card + (T \ seq i).card = T.card :=
          Finset.card_inter_add_card_sdiff T (seq i)
        rw [Finset.inter_comm, hcard_inter_eq] at h1
        omega
      have hupper_union : g (seq i ∪ T) - g (seq i) ≤ ((p - tFn i : ℕ) : ℝ) * ρ i :=
        hsub_Si.trans (hsum_Si_le.trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast hcard_sdiff_le) (hρ_nonneg i)))
      have hsplit_Si :
          (∑ j ∈ Finset.range i, if q j = false then ρ j else 0) +
            (∑ j ∈ Finset.range i, if q j = true then ρ j else 0) =
          g (seq i) - g ∅ := by
        rw [← Finset.sum_add_distrib]
        have hsum_j : ∑ j ∈ Finset.range i,
            ((if q j = false then ρ j else 0) + (if q j = true then ρ j else 0)) =
            ∑ j ∈ Finset.range i, ρ j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          cases q j <;> simp
        rw [hsum_j]
        exact sum_step_gains_of_seq_zero g hrun'.1 i
      linarith
    have hrecomb := cc_lp_recombine q ρ hc0 hc1 hstep_lp
    have hphi := ccPhi_le_ccDualTail p c hc0 hc1 q p le_rfl
    simp only [Nat.sub_self, Finset.range_zero, Finset.filter_empty, Finset.card_empty,
      tsub_zero, Nat.Ico_zero_eq_range] at hphi
    have hf_le : ((Finset.range p).filter fun j ↦ q j = false).card ≤ p :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range p)
    have hr_eq : ((Finset.range p).filter fun j ↦ q j = true).card =
        p - ((Finset.range p).filter fun j ↦ q j = false).card := by
      have hdisj : Disjoint ((Finset.range p).filter fun j ↦ q j = false)
          ((Finset.range p).filter fun j ↦ q j = true) := by
        rw [Finset.disjoint_filter]
        intro j _ h1 h2
        simp_all
      have hunion : ((Finset.range p).filter fun j ↦ q j = false) ∪
          ((Finset.range p).filter fun j ↦ q j = true) = Finset.range p := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        cases q j <;> simp
      have hcard := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_range] at hcard
      omega
    rw [hr_eq] at hphi
    have hcc_le_phi := curvatureGreedyFactor_le_ccPhi_zero hp hc0 hc1 hf_le
    have hfac_eq : curvatureGreedyFactor c p =
        if c = 0 then (1 : ℝ) else (1 - (1 - c / (p : ℝ)) ^ p) / c :=
      curvatureGreedyFactor_def c p
    have htot_gain : ∑ j ∈ Finset.range p, ρ j = g out - g ∅ := by
      rw [hout_eq]
      exact sum_step_gains_of_seq_zero g hrun'.1 p
    have hmul_mono :
        curvatureGreedyFactor c p * (g T - g ∅) ≤ ccDualTail p c q p * (g T - g ∅) :=
      mul_le_mul_of_nonneg_right (hfac_eq ▸ hcc_le_phi.trans hphi) hP
    exact hmul_mono.trans (hrecomb.trans_eq htot_gain)
  · have hDp : D.card ≤ p := Nat.le_of_not_ge hpD
    have hcard_out : out.card = D.card := by
      rw [hrun.card_eq_min, min_eq_right hDp]
    have hout_eq_D : out = D := Finset.eq_of_subset_of_card_le hrun.subset hcard_out.ge
    have hle : g T - g ∅ ≤ g out - g ∅ :=
      sub_le_sub_right (hg_mono (hout_eq_D ▸ hTD)) (g ∅)
    have hfac_le : curvatureGreedyFactor c p ≤ 1 := curvatureGreedyFactor_le_one hc0 hc1 hp
    exact (mul_le_of_le_one_left hP hfac_le).trans hle

/-- Specialization of `IsGreedyFamilyRun.approx_of_submodularCurvature` to the canonical
constrained greedy output `greedyFamilyOut`. -/
theorem greedyFamilyOut_approx_of_submodularCurvature {E : Type*} [DecidableEq E]
    {g : Finset E → ℝ} (hg_mono : Monotone g) (hg_sub : TauCeti.IsSubmodular g)
    {D : Finset E} {p : ℕ} (hp : 1 ≤ p) {T : Finset E} (hTD : T ⊆ D) (hTp : T.card ≤ p) :
    curvatureGreedyFactor (submodularCurvature g D) p * (g T - g ∅) ≤
        g (greedyFamilyOut g D {S : Finset E | S ⊆ D ∧ S.card ≤ p}) - g ∅ ∧
      curvatureExpFactor (submodularCurvature g D) * (g T - g ∅) ≤
        g (greedyFamilyOut g D {S : Finset E | S ⊆ D ∧ S.card ≤ p}) - g ∅ :=
  IsGreedyFamilyRun.approx_of_submodularCurvature hg_mono hg_sub hp
    (greedyFamilyOut_isGreedyFamilyRun g D _) hTD hTp

end CurvatureGreedy

/-! ### Concrete `Fin 3` witness with strictly fractional curvature -/

section Witness

/-- Concrete `Fin 3` witness of a normalized monotone submodular function `g` on `D = Finset.univ`
with strictly fractional submodular curvature `submodularCurvature g Finset.univ = 1 / 2`,
strictly sharper greedy approximation factor `7 / 8 > 3 / 4`, and `greedyFamilyOut`
realization at `p = 2`. -/
theorem exists_nontrivial_submodularCurvature_fin_three :
    ∃ g : Finset (Fin 3) → ℝ,
      g ∅ = 0 ∧ Monotone g ∧ TauCeti.IsSubmodular g ∧
        submodularCurvature g Finset.univ = 1 / 2 ∧
        curvatureGreedyFactor (submodularCurvature g Finset.univ) 2 = 7 / 8 ∧
        (3 / 4 : ℝ) < curvatureGreedyFactor (submodularCurvature g Finset.univ) 2 ∧
        (7 / 8 : ℝ) * g ({0, 1} : Finset (Fin 3)) ≤
          g (greedyFamilyOut g Finset.univ
            {S : Finset (Fin 3) | S ⊆ Finset.univ ∧ S.card ≤ 2}) := by
  let g : Finset (Fin 3) → ℝ := fun S ↦
    (if (0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S then (1 : ℝ) else 0) + (S.card : ℝ)
  have h0 : g ∅ = 0 := by simp [g]
  have hg_mono : Monotone g := by
    intro A B hAB
    dsimp [g]
    have h1 : (if (0 : Fin 3) ∈ A ∨ (1 : Fin 3) ∈ A then (1 : ℝ) else 0) ≤
        if (0 : Fin 3) ∈ B ∨ (1 : Fin 3) ∈ B then (1 : ℝ) else 0 := by
      by_cases hA : (0 : Fin 3) ∈ A ∨ (1 : Fin 3) ∈ A
      · have hB : (0 : Fin 3) ∈ B ∨ (1 : Fin 3) ∈ B := hA.imp (fun h ↦ hAB h) (fun h ↦ hAB h)
        simp [hA, hB]
      · simp only [hA, ↓reduceIte]
        split_ifs <;> norm_num
    have h2 : (A.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card hAB
    linarith
  have hg_sub : TauCeti.IsSubmodular g := by
    rw [TauCeti.isSubmodular_def]
    intro A B
    dsimp [g]
    have h1 :
        (if (0 : Fin 3) ∈ A ⊔ B ∨ (1 : Fin 3) ∈ A ⊔ B then (1 : ℝ) else 0) +
          (if (0 : Fin 3) ∈ A ⊓ B ∨ (1 : Fin 3) ∈ A ⊓ B then (1 : ℝ) else 0) ≤
        (if (0 : Fin 3) ∈ A ∨ (1 : Fin 3) ∈ A then (1 : ℝ) else 0) +
          (if (0 : Fin 3) ∈ B ∨ (1 : Fin 3) ∈ B then (1 : ℝ) else 0) := by
      by_cases h0A : (0 : Fin 3) ∈ A <;> by_cases h1A : (1 : Fin 3) ∈ A <;>
        by_cases h0B : (0 : Fin 3) ∈ B <;> by_cases h1B : (1 : Fin 3) ∈ B <;>
        simp [h0A, h1A, h0B, h1B]
    have h2 : ((A ⊔ B).card : ℝ) + ((A ⊓ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter A B
    linarith
  have hu : g (Finset.univ : Finset (Fin 3)) = 4 := by simp [g]; norm_num
  have hs0 : g ((Finset.univ : Finset (Fin 3)) \ {0}) = 3 := by
    have hc : ((Finset.univ : Finset (Fin 3)) \ {0}).card = 2 := by decide
    simp [g, hc]; norm_num
  have hs1 : g ((Finset.univ : Finset (Fin 3)) \ {1}) = 3 := by
    have hc : ((Finset.univ : Finset (Fin 3)) \ {1}).card = 2 := by decide
    simp [g, hc]; norm_num
  have hs2 : g ((Finset.univ : Finset (Fin 3)) \ {2}) = 3 := by
    have hc : ((Finset.univ : Finset (Fin 3)) \ {2}).card = 2 := by decide
    simp [g, hc]; norm_num
  have hg0 : g ({0} : Finset (Fin 3)) = 2 := by simp [g]; norm_num
  have hg1 : g ({1} : Finset (Fin 3)) = 2 := by simp [g]; norm_num
  have hg2 : g ({2} : Finset (Fin 3)) = 1 := by simp [g]
  have hcurv : submodularCurvature g Finset.univ = 1 / 2 := by
    have huniv : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    have hpos : ∀ e ∈ (Finset.univ : Finset (Fin 3)), g {e} ≠ 0 := by
      intro e _
      fin_cases e
      · change g ({0} : Finset (Fin 3)) ≠ 0; rw [hg0]; norm_num
      · change g ({1} : Finset (Fin 3)) ≠ 0; rw [hg1]; norm_num
      · change g ({2} : Finset (Fin 3)) ≠ 0; rw [hg2]; norm_num
    rw [submodularCurvature_eq_of_map_empty h0 huniv hpos]
    have hinf_eq : (Finset.univ : Finset (Fin 3)).inf' huniv
        (fun e ↦ (g Finset.univ - g (Finset.univ \ {e})) / g {e}) = 1 / 2 := by
      refine le_antisymm ?_ ?_
      · have hle := Finset.inf'_le
          (fun e ↦ (g Finset.univ - g (Finset.univ \ {e})) / g {e})
          (Finset.mem_univ (0 : Fin 3))
        have hr0 : (g (Finset.univ : Finset (Fin 3)) -
            g ((Finset.univ : Finset (Fin 3)) \ {0})) / g ({0} : Finset (Fin 3)) = 1 / 2 := by
          rw [hu, hs0, hg0]
          norm_num
        exact hle.trans_eq hr0
      · rw [Finset.le_inf'_iff]
        intro e _
        fin_cases e
        · change (1 / 2 : ℝ) ≤ (g Finset.univ - g (Finset.univ \ {0})) / g {0}
          rw [hu, hs0, hg0]; norm_num
        · change (1 / 2 : ℝ) ≤ (g Finset.univ - g (Finset.univ \ {1})) / g {1}
          rw [hu, hs1, hg1]; norm_num
        · change (1 / 2 : ℝ) ≤ (g Finset.univ - g (Finset.univ \ {2})) / g {2}
          rw [hu, hs2, hg2]; norm_num
    rw [hinf_eq]
    norm_num
  have hfac : curvatureGreedyFactor (submodularCurvature g Finset.univ) 2 = 7 / 8 := by
    rw [hcurv, curvatureGreedyFactor_def]
    norm_num
  have happrox := (greedyFamilyOut_approx_of_submodularCurvature hg_mono hg_sub (by omega : 1 ≤ 2)
    (Finset.subset_univ ({0, 1} : Finset (Fin 3))) (by decide)).1
  rw [hfac, h0, sub_zero, sub_zero] at happrox
  exact ⟨g, h0, hg_mono, hg_sub, hcurv, hfac, by rw [hfac]; norm_num, happrox⟩

end Witness

end Optimization
