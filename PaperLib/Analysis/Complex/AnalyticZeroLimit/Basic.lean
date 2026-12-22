module

public import Mathlib.Analysis.Complex.Basic

/-!
# Lower, Upper, and Limiting Analytic Zero Sets

Foundational definitions and properties of the lower, upper, and limiting analytic zero sets
`Complex.analyticZeroLiminf`, `Complex.analyticZeroLimsup`, and `Complex.analyticZeroLim` for a
sequence of functions `f : ℕ → ℂ → ℂ` on a set `D : Set ℂ`, together with `_def` and `mem_*_iff`
API lemmas, subset inclusions, finite-shift invariance, eventual-equality invariance, relative
closedness in `D`, and sequential limit characterizations.

The limiting zero set `Complex.analyticZeroLim` is provided as a dedicated name for the common
limit set in theorems where `analyticZeroLiminf D f = analyticZeroLimsup D f`, while defaulting
to `analyticZeroLimsup D f` so that statements remain unconditional.

## Main declarations

- `Complex.analyticZeroLiminf`, `Complex.analyticZeroLimsup`, `Complex.analyticZeroLim`:
  lower, upper, and limiting zero sets of a sequence `f : ℕ → ℂ → ℂ` on `D : Set ℂ`.
- `Complex.analyticZeroLiminf_def`, `Complex.analyticZeroLimsup_def`,
  `Complex.analyticZeroLim_def`, `Complex.mem_analyticZeroLiminf_iff`,
  `Complex.mem_analyticZeroLimsup_iff`, `Complex.mem_analyticZeroLim_iff`,
  `Complex.mem_analyticZeroLim_iff_mem_analyticZeroLimsup`,
  `Complex.analyticZeroLim_eq_analyticZeroLiminf`,
  `Complex.mem_analyticZeroLim_iff_mem_analyticZeroLiminf`: definitional unfoldings,
  membership API, and agreement with `Complex.analyticZeroLiminf`.
- `Complex.analyticZeroLiminf_subset_analyticZeroLimsup`, `Complex.analyticZeroLiminf_subset`,
  `Complex.analyticZeroLimsup_subset`, `Complex.analyticZeroLim_subset`: basic inclusions.
- `Complex.analyticZeroLiminf_add_right`, `Complex.analyticZeroLimsup_add_right`,
  `Complex.analyticZeroLim_add_right`, `Complex.analyticZeroLiminf_eq_of_eventually_eqOn`,
  `Complex.analyticZeroLimsup_eq_of_eventually_eqOn`,
  `Complex.analyticZeroLim_eq_of_eventually_eqOn`,
  `Complex.analyticZeroLiminf_eq_of_eventually_eq`,
  `Complex.analyticZeroLimsup_eq_of_eventually_eq`,
  `Complex.analyticZeroLim_eq_of_eventually_eq`: shift and eventual-equality invariances.
- `Complex.closure_analyticZeroLiminf_inter_subset`,
  `Complex.closure_analyticZeroLimsup_inter_subset`: relative closedness in `D`.
- `Complex.mem_analyticZeroLiminf_iff_exists_tendsto`,
  `Complex.mem_analyticZeroLimsup_iff_exists_tendsto`: sequential characterizations.

## References

* Innocent Ndikubwayo, *Around a Conjecture of K. Tran*, arXiv:1910.00278 (2019) (source
  licensed under CC BY 4.0).
-/

open scoped Topology
open Filter Metric Set

namespace Complex

/-! ### Lower, upper, and limiting analytic zero sets -/

/-- The **lower zero-limit set** of a sequence `f : ℕ → ℂ → ℂ` on `D : Set ℂ`: the set of points
`z ∈ D` such that every neighborhood `U` of `z` contains a zero of `f m` in `U ∩ D` for all
sufficiently large `m`. -/
@[expose] public def analyticZeroLiminf (D : Set ℂ) (f : ℕ → ℂ → ℂ) : Set ℂ :=
  {z ∈ D | ∀ U ∈ 𝓝 z, ∀ᶠ m in Filter.atTop, ∃ w ∈ U ∩ D, f m w = 0}

/-- The **upper zero-limit set** of a sequence `f : ℕ → ℂ → ℂ` on `D : Set ℂ`: the set of points
`z ∈ D` such that every neighborhood `U` of `z` contains a zero of `f m` in `U ∩ D` for
infinitely many `m`. -/
@[expose] public def analyticZeroLimsup (D : Set ℂ) (f : ℕ → ℂ → ℂ) : Set ℂ :=
  {z ∈ D | ∀ U ∈ 𝓝 z, ∃ᶠ m in Filter.atTop, ∃ w ∈ U ∩ D, f m w = 0}

/-- The **zero-limit set** of a sequence `f : ℕ → ℂ → ℂ` on `D : Set ℂ`. It is kept as a separate
definition from `analyticZeroLimsup D f` to name the common limiting zero set in theorems where
`analyticZeroLiminf D f = analyticZeroLimsup D f`, while unconditionally coinciding with
`analyticZeroLimsup D f`. -/
@[expose] public def analyticZeroLim (D : Set ℂ) (f : ℕ → ℂ → ℂ) : Set ℂ :=
  analyticZeroLimsup D f

/-- Definitional unfolding of `Complex.analyticZeroLiminf`. -/
public theorem analyticZeroLiminf_def (D : Set ℂ) (f : ℕ → ℂ → ℂ) :
    analyticZeroLiminf D f =
      {z ∈ D | ∀ U ∈ 𝓝 z, ∀ᶠ m in Filter.atTop, ∃ w ∈ U ∩ D, f m w = 0} :=
  rfl

/-- Definitional unfolding of `Complex.analyticZeroLimsup`. -/
public theorem analyticZeroLimsup_def (D : Set ℂ) (f : ℕ → ℂ → ℂ) :
    analyticZeroLimsup D f =
      {z ∈ D | ∀ U ∈ 𝓝 z, ∃ᶠ m in Filter.atTop, ∃ w ∈ U ∩ D, f m w = 0} :=
  rfl

/-- Definitional unfolding of `Complex.analyticZeroLim`. -/
public theorem analyticZeroLim_def (D : Set ℂ) (f : ℕ → ℂ → ℂ) :
    analyticZeroLim D f = analyticZeroLimsup D f :=
  rfl

/-- Membership characterization of `Complex.analyticZeroLiminf`. -/
public theorem mem_analyticZeroLiminf_iff {D : Set ℂ} {f : ℕ → ℂ → ℂ} {z : ℂ} :
    z ∈ analyticZeroLiminf D f ↔
      z ∈ D ∧ ∀ U ∈ 𝓝 z, ∀ᶠ m in Filter.atTop, ∃ w ∈ U ∩ D, f m w = 0 :=
  Iff.rfl

/-- Membership characterization of `Complex.analyticZeroLimsup`. -/
public theorem mem_analyticZeroLimsup_iff {D : Set ℂ} {f : ℕ → ℂ → ℂ} {z : ℂ} :
    z ∈ analyticZeroLimsup D f ↔
      z ∈ D ∧ ∀ U ∈ 𝓝 z, ∃ᶠ m in Filter.atTop, ∃ w ∈ U ∩ D, f m w = 0 :=
  Iff.rfl

/-- Membership characterization of `Complex.analyticZeroLim`. -/
public theorem mem_analyticZeroLim_iff {D : Set ℂ} {f : ℕ → ℂ → ℂ} {z : ℂ} :
    z ∈ analyticZeroLim D f ↔
      z ∈ D ∧ ∀ U ∈ 𝓝 z, ∃ᶠ m in Filter.atTop, ∃ w ∈ U ∩ D, f m w = 0 :=
  Iff.rfl

/-- Membership in `Complex.analyticZeroLim` reduces by definition to
`Complex.analyticZeroLimsup`. -/
public theorem mem_analyticZeroLim_iff_mem_analyticZeroLimsup
    {D : Set ℂ} {f : ℕ → ℂ → ℂ} {z : ℂ} :
    z ∈ analyticZeroLim D f ↔ z ∈ analyticZeroLimsup D f :=
  Iff.rfl

/-- When the lower and upper zero-limit sets agree, `Complex.analyticZeroLim` equals
`Complex.analyticZeroLiminf`. -/
public theorem analyticZeroLim_eq_analyticZeroLiminf {D : Set ℂ} {f : ℕ → ℂ → ℂ}
    (h : analyticZeroLiminf D f = analyticZeroLimsup D f) :
    analyticZeroLim D f = analyticZeroLiminf D f :=
  h.symm

/-- When the lower and upper zero-limit sets agree, membership in `Complex.analyticZeroLim` is
equivalent to membership in `Complex.analyticZeroLiminf`. -/
public theorem mem_analyticZeroLim_iff_mem_analyticZeroLiminf {D : Set ℂ} {f : ℕ → ℂ → ℂ}
    (h : analyticZeroLiminf D f = analyticZeroLimsup D f) {z : ℂ} :
    z ∈ analyticZeroLim D f ↔ z ∈ analyticZeroLiminf D f := by
  rw [analyticZeroLim_eq_analyticZeroLiminf h]

/-- The lower zero-limit set is always contained in the upper zero-limit set. -/
public theorem analyticZeroLiminf_subset_analyticZeroLimsup (D : Set ℂ) (f : ℕ → ℂ → ℂ) :
    analyticZeroLiminf D f ⊆ analyticZeroLimsup D f :=
  fun _ ⟨hzD, hz⟩ ↦ ⟨hzD, fun U hU ↦ (hz U hU).frequently⟩

/-- The lower zero-limit set is a subset of `D`. -/
public theorem analyticZeroLiminf_subset (D : Set ℂ) (f : ℕ → ℂ → ℂ) :
    analyticZeroLiminf D f ⊆ D :=
  fun _ hz ↦ hz.1

/-- The upper zero-limit set is a subset of `D`. -/
public theorem analyticZeroLimsup_subset (D : Set ℂ) (f : ℕ → ℂ → ℂ) :
    analyticZeroLimsup D f ⊆ D :=
  fun _ hz ↦ hz.1

/-- The zero-limit set is a subset of `D`. -/
public theorem analyticZeroLim_subset (D : Set ℂ) (f : ℕ → ℂ → ℂ) :
    analyticZeroLim D f ⊆ D :=
  analyticZeroLimsup_subset D f

/-- Shifting a function sequence by a finite offset preserves `Complex.analyticZeroLiminf`. -/
public theorem analyticZeroLiminf_add_right (D : Set ℂ) (f : ℕ → ℂ → ℂ) (N : ℕ) :
    analyticZeroLiminf D (fun m ↦ f (m + N)) = analyticZeroLiminf D f := by
  ext z
  simp only [mem_analyticZeroLiminf_iff, Filter.eventually_atTop]
  refine and_congr_right fun _ ↦ forall₂_congr fun U _ ↦ ⟨?_, ?_⟩
  · rintro ⟨M, hM⟩
    exact ⟨M + N, fun m hm ↦ by
      simpa [Nat.sub_add_cancel (by omega : N ≤ m)] using hM (m - N) (by omega)⟩
  · rintro ⟨M, hM⟩
    exact ⟨M, fun m hm ↦ hM (m + N) (by omega)⟩

/-- Shifting a function sequence by a finite offset preserves `Complex.analyticZeroLimsup`. -/
public theorem analyticZeroLimsup_add_right (D : Set ℂ) (f : ℕ → ℂ → ℂ) (N : ℕ) :
    analyticZeroLimsup D (fun m ↦ f (m + N)) = analyticZeroLimsup D f := by
  ext z
  simp only [mem_analyticZeroLimsup_iff, Filter.frequently_atTop]
  refine and_congr_right fun _ ↦ forall₂_congr fun U _ ↦ ⟨?_, ?_⟩
  · intro h M
    obtain ⟨m, hm, hw⟩ := h M
    exact ⟨m + N, by omega, hw⟩
  · intro h M
    obtain ⟨m, hm, hw⟩ := h (M + N)
    exact ⟨m - N, by omega, by simpa [Nat.sub_add_cancel (by omega : N ≤ m)] using hw⟩

/-- Shifting a function sequence by a finite offset preserves `Complex.analyticZeroLim`. -/
public theorem analyticZeroLim_add_right (D : Set ℂ) (f : ℕ → ℂ → ℂ) (N : ℕ) :
    analyticZeroLim D (fun m ↦ f (m + N)) = analyticZeroLim D f :=
  analyticZeroLimsup_add_right D f N

/-- Two sequences that agree on `D` for all sufficiently large `m` have the same lower zero-limit
set on `D`. -/
public theorem analyticZeroLiminf_eq_of_eventually_eqOn {D : Set ℂ} {f g : ℕ → ℂ → ℂ}
    (hfg : ∀ᶠ m in Filter.atTop, Set.EqOn (f m) (g m) D) :
    analyticZeroLiminf D f = analyticZeroLiminf D g := by
  ext z
  simp only [mem_analyticZeroLiminf_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun U _ ↦ ⟨?_, ?_⟩
  · intro hf
    filter_upwards [hf, hfg] with m ⟨w, hw, hfw⟩ hEq
    exact ⟨w, hw, (hEq hw.2).symm.trans hfw⟩
  · intro hg
    filter_upwards [hg, hfg] with m ⟨w, hw, hgw⟩ hEq
    exact ⟨w, hw, (hEq hw.2).trans hgw⟩

/-- Two sequences that agree eventually have the same lower zero-limit set on `D`. -/
public theorem analyticZeroLiminf_eq_of_eventually_eq {D : Set ℂ} {f g : ℕ → ℂ → ℂ}
    (hfg : ∀ᶠ m in Filter.atTop, f m = g m) :
    analyticZeroLiminf D f = analyticZeroLiminf D g :=
  analyticZeroLiminf_eq_of_eventually_eqOn (hfg.mono fun _ h _ _ ↦ congrFun h _)

/-- Two sequences that agree on `D` for all sufficiently large `m` have the same upper zero-limit
set on `D`. -/
public theorem analyticZeroLimsup_eq_of_eventually_eqOn {D : Set ℂ} {f g : ℕ → ℂ → ℂ}
    (hfg : ∀ᶠ m in Filter.atTop, Set.EqOn (f m) (g m) D) :
    analyticZeroLimsup D f = analyticZeroLimsup D g := by
  ext z
  simp only [mem_analyticZeroLimsup_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun U _ ↦ ⟨?_, ?_⟩
  · intro hf
    refine (hf.and_eventually hfg).mono fun m ⟨⟨w, hw, hfw⟩, hEq⟩ ↦
      ⟨w, hw, (hEq hw.2).symm.trans hfw⟩
  · intro hg
    refine (hg.and_eventually hfg).mono fun m ⟨⟨w, hw, hgw⟩, hEq⟩ ↦
      ⟨w, hw, (hEq hw.2).trans hgw⟩

/-- Two sequences that agree eventually have the same upper zero-limit set on `D`. -/
theorem analyticZeroLimsup_eq_of_eventually_eq {D : Set ℂ} {f g : ℕ → ℂ → ℂ}
    (hfg : ∀ᶠ m in Filter.atTop, f m = g m) :
    analyticZeroLimsup D f = analyticZeroLimsup D g :=
  analyticZeroLimsup_eq_of_eventually_eqOn (hfg.mono fun _ h _ _ ↦ congrFun h _)

/-- Two sequences that agree on `D` for all sufficiently large `m` have the same zero-limit set on
`D`. -/
theorem analyticZeroLim_eq_of_eventually_eqOn {D : Set ℂ} {f g : ℕ → ℂ → ℂ}
    (hfg : ∀ᶠ m in Filter.atTop, Set.EqOn (f m) (g m) D) :
    analyticZeroLim D f = analyticZeroLim D g :=
  analyticZeroLimsup_eq_of_eventually_eqOn hfg

/-- Two sequences that agree eventually have the same zero-limit set on `D`. -/
theorem analyticZeroLim_eq_of_eventually_eq {D : Set ℂ} {f g : ℕ → ℂ → ℂ}
    (hfg : ∀ᶠ m in Filter.atTop, f m = g m) :
    analyticZeroLim D f = analyticZeroLim D g :=
  analyticZeroLimsup_eq_of_eventually_eq hfg

/-- The lower zero-limit set `Complex.analyticZeroLiminf D f` is relatively closed in `D`. -/
theorem closure_analyticZeroLiminf_inter_subset (D : Set ℂ) (f : ℕ → ℂ → ℂ) :
    closure (analyticZeroLiminf D f) ∩ D ⊆ analyticZeroLiminf D f := by
  rintro z ⟨hzcl, hzD⟩
  refine ⟨hzD, fun U hU ↦ ?_⟩
  obtain ⟨V, hVU, hVopen, hzV⟩ := _root_.mem_nhds_iff.mp hU
  obtain ⟨y, hyV, hyL⟩ := mem_closure_iff.mp hzcl V hVopen hzV
  exact (hyL.2 V (hVopen.mem_nhds hyV)).mono fun m ⟨w, hw, hmw⟩ ↦ ⟨w, ⟨hVU hw.1, hw.2⟩, hmw⟩

/-- The upper zero-limit set `Complex.analyticZeroLimsup D f` is relatively closed in `D`. -/
theorem closure_analyticZeroLimsup_inter_subset (D : Set ℂ) (f : ℕ → ℂ → ℂ) :
    closure (analyticZeroLimsup D f) ∩ D ⊆ analyticZeroLimsup D f := by
  rintro z ⟨hzcl, hzD⟩
  refine ⟨hzD, fun U hU ↦ ?_⟩
  obtain ⟨V, hVU, hVopen, hzV⟩ := _root_.mem_nhds_iff.mp hU
  obtain ⟨y, hyV, hyL⟩ := mem_closure_iff.mp hzcl V hVopen hzV
  exact (hyL.2 V (hVopen.mem_nhds hyV)).mono fun m ⟨w, hw, hmw⟩ ↦ ⟨w, ⟨hVU hw.1, hw.2⟩, hmw⟩

/-- Sequential characterization of `Complex.analyticZeroLiminf`: `z ∈ analyticZeroLiminf D f` if
and only if `z ∈ D` and there exists a sequence `w : ℕ → ℂ` converging to `z` such that `w m ∈ D`
and `f m (w m) = 0` for all sufficiently large `m`. -/
theorem mem_analyticZeroLiminf_iff_exists_tendsto {D : Set ℂ} {f : ℕ → ℂ → ℂ} {z : ℂ} :
    z ∈ analyticZeroLiminf D f ↔
      z ∈ D ∧ ∃ w : ℕ → ℂ, Tendsto w Filter.atTop (𝓝 z) ∧
        ∀ᶠ m in Filter.atTop, w m ∈ D ∧ f m (w m) = 0 := by
  classical
  constructor
  · rintro ⟨hzD, hz⟩
    refine ⟨hzD, ?_⟩
    have hN : ∀ k : ℕ, ∃ N : ℕ,
        ∀ m ≥ N, ∃ w ∈ Metric.ball z (1 / ((k : ℝ) + 1)) ∩ D, f m w = 0 := fun k ↦
      Filter.eventually_atTop.mp (hz (Metric.ball z (1 / ((k : ℝ) + 1)))
        (Metric.ball_mem_nhds z (by positivity)))
    choose N hN using hN
    let M : ℕ → ℕ := Nat.rec (N 0) fun k Mk ↦ max (Mk + 1) (N (k + 1))
    have hM_ge : ∀ k : ℕ, N k ≤ M k := fun k ↦ by
      induction k with
      | zero => exact le_rfl
      | succ k _ => exact le_max_right _ _
    have hM_mono : StrictMono M := strictMono_nat_of_lt_succ fun k ↦
      lt_of_lt_of_le (Nat.lt_succ_self (M k)) (le_max_left _ _)
    let idx : ℕ → ℕ := Nat.rec 0 fun m prev ↦ if M (prev + 1) ≤ m + 1 then prev + 1 else prev
    have hidx_inv : ∀ m : ℕ, (m < M 0 ∧ idx m = 0) ∨ (M (idx m) ≤ m ∧ m < M (idx m + 1)) := by
      intro m
      induction m with
      | zero =>
        rcases Nat.eq_zero_or_pos (M 0) with h0 | h0
        · refine Or.inr ⟨h0.le, ?_⟩
          have hM01 := hM_mono Nat.zero_lt_one
          change 0 < M 1
          omega
        · exact Or.inl ⟨h0, rfl⟩
      | succ m ih =>
        have hstep_eq : idx (m + 1) = if M (idx m + 1) ≤ m + 1 then idx m + 1 else idx m := rfl
        rcases ih with ⟨hm0, hidx0⟩ | ⟨hlo, hhi⟩
        · by_cases h1 : M (idx m + 1) ≤ m + 1
          · exfalso
            have hM01 := hM_mono Nat.zero_lt_one
            rw [hidx0, Nat.zero_add] at h1
            omega
          · have hidx_next : idx (m + 1) = 0 := by
              simp only [hstep_eq, h1, ↓reduceIte]
              exact hidx0
            rcases lt_or_ge (m + 1) (M 0) with hm1 | hm1
            · exact Or.inl ⟨hm1, hidx_next⟩
            · refine Or.inr ⟨?_, ?_⟩
              · rw [hidx_next]; exact hm1
              · rw [hidx_next]; rw [hidx0] at h1; exact Nat.not_le.mp h1
        · by_cases h1 : M (idx m + 1) ≤ m + 1
          · have hidx_next : idx (m + 1) = idx m + 1 := by simp only [hstep_eq, h1, ↓reduceIte]
            refine Or.inr ⟨?_, ?_⟩
            · rw [hidx_next]; exact h1
            · rw [hidx_next]
              exact (Nat.succ_le_of_lt hhi).trans_lt (hM_mono (Nat.lt_succ_self (idx m + 1)))
          · have hidx_next : idx (m + 1) = idx m := by simp only [hstep_eq, h1, ↓reduceIte]
            refine Or.inr ⟨?_, ?_⟩
            · rw [hidx_next]; exact hlo.trans (Nat.le_succ m)
            · rw [hidx_next]; exact Nat.not_le.mp h1
    have hpt : ∀ m : ℕ, ∃ w : ℂ,
        (M 0 ≤ m → w ∈ Metric.ball z (1 / ((Nat.cast (idx m) : ℝ) + 1)) ∩ D ∧ f m w = 0) :=
      fun m ↦ by
      by_cases hm : M 0 ≤ m
      · obtain ⟨w, hw, hfw⟩ := hN (idx m) m <| by
          rcases hidx_inv m with ⟨hm0, -⟩ | ⟨hlo, -⟩
          · exact absurd hm (not_le.mpr hm0)
          · exact (hM_ge (idx m)).trans hlo
        exact ⟨w, fun _ ↦ ⟨hw, hfw⟩⟩
      · exact ⟨z, fun hm' ↦ absurd hm' hm⟩
    choose w hw using hpt
    refine ⟨w, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_,
      Filter.eventually_atTop.mpr ⟨M 0, fun m hm ↦ ⟨(hw m hm).1.2, (hw m hm).2⟩⟩⟩
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨M (K + 1), fun m hm ↦ ?_⟩
    have hm0 : M 0 ≤ m := (hM_mono.monotone (Nat.zero_le (K + 1))).trans hm
    have hK_le : K ≤ idx m := by
      rcases hidx_inv m with ⟨h0, -⟩ | ⟨-, hhi⟩
      · exact absurd hm0 (not_le.mpr h0)
      · have hlt : K + 1 < idx m + 1 := hM_mono.lt_iff_lt.mp (hm.trans_lt hhi)
        omega
    have hdist : dist (w m) z < 1 / ((Nat.cast (idx m) : ℝ) + 1) :=
      Metric.mem_ball.mp (hw m hm0).1.1
    have hdiv : 1 / ((Nat.cast (idx m) : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by gcongr
    exact hdist.trans_le (hdiv.trans hK.le)
  · rintro ⟨hzD, w, hw_lim, hw_zero⟩
    refine ⟨hzD, fun U hU ↦ ?_⟩
    filter_upwards [hw_lim.eventually (Filter.eventually_iff.mp hU), hw_zero] with m hmU hm0
    exact ⟨w m, ⟨hmU, hm0.1⟩, hm0.2⟩

/-- Sequential characterization of `Complex.analyticZeroLimsup`: `z ∈ analyticZeroLimsup D f` if
and only if `z ∈ D` and there exist a strictly increasing subsequence `φ : ℕ → ℕ` and points
`w : ℕ → ℂ` converging to `z` such that `w k ∈ D` and `f (φ k) (w k) = 0` for all `k`. -/
theorem mem_analyticZeroLimsup_iff_exists_tendsto {D : Set ℂ} {f : ℕ → ℂ → ℂ} {z : ℂ} :
    z ∈ analyticZeroLimsup D f ↔
      z ∈ D ∧ ∃ (φ : ℕ → ℕ) (w : ℕ → ℂ),
        StrictMono φ ∧ Tendsto w Filter.atTop (𝓝 z) ∧
          ∀ k : ℕ, w k ∈ D ∧ f (φ k) (w k) = 0 := by
  classical
  constructor
  · rintro ⟨hzD, hz⟩
    refine ⟨hzD, ?_⟩
    have hstep : ∀ (N k : ℕ), ∃ m > N,
        ∃ w ∈ Metric.ball z (1 / ((k : ℝ) + 1)) ∩ D, f m w = 0 := fun N k ↦ by
      obtain ⟨m, hm, hw⟩ := Filter.frequently_atTop.mp (hz (Metric.ball z (1 / ((k : ℝ) + 1)))
        (Metric.ball_mem_nhds z (by positivity))) (N + 1)
      exact ⟨m, by omega, hw⟩
    let ex0 := Filter.frequently_atTop.mp
      (hz (Metric.ball z 1) (Metric.ball_mem_nhds z zero_lt_one)) 0
    let base : ℕ × ℂ := (Classical.choose ex0, Classical.choose (Classical.choose_spec ex0).2)
    have hbase_mem : base.2 ∈ Metric.ball z 1 ∩ D ∧ f base.1 base.2 = 0 :=
      Classical.choose_spec (Classical.choose_spec ex0).2
    let seq : ℕ → ℕ × ℂ := Nat.rec base fun k prev ↦
      let ex := hstep prev.1 (k + 1)
      (Classical.choose ex, Classical.choose (Classical.choose_spec ex).2)
    have hseq_mono : ∀ k : ℕ, (seq k).1 < (seq (k + 1)).1 := fun k ↦
      (Classical.choose_spec (hstep (seq k).1 (k + 1))).1
    have hseq_spec : ∀ k : ℕ,
        (seq k).2 ∈ Metric.ball z (1 / ((k : ℝ) + 1)) ∩ D ∧ f (seq k).1 (seq k).2 = 0 := by
      intro k
      cases k with
      | zero => simpa [seq] using hbase_mem
      | succ k =>
        simpa [seq] using Classical.choose_spec (Classical.choose_spec (hstep (seq k).1 (k + 1))).2
    refine ⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2, strictMono_nat_of_lt_succ hseq_mono,
      Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, fun k ↦ ⟨(hseq_spec k).1.2, (hseq_spec k).2⟩⟩
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun k hk ↦ ?_⟩
    have hdist : dist (seq k).2 z < 1 / ((k : ℝ) + 1) := Metric.mem_ball.mp (hseq_spec k).1.1
    have hdiv_le : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by gcongr
    exact hdist.trans_le (hdiv_le.trans hK.le)
  · rintro ⟨hzD, φ, w, hφ, hw_lim, hw_zero⟩
    refine ⟨hzD, fun U hU ↦ Filter.frequently_atTop.mpr fun N ↦ ?_⟩
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      (hw_lim.eventually (Filter.eventually_iff.mp hU))
    exact ⟨φ (max K N), (Nat.le_max_right K N).trans (hφ.id_le _),
      ⟨w (max K N), ⟨hK _ (le_max_left K N), (hw_zero _).1⟩, (hw_zero _).2⟩⟩

end Complex
