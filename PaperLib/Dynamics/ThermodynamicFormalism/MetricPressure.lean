module

public import PaperLib.Dynamics.ThermodynamicFormalism.Pressure
public import PaperLib.Dynamics.TopologicalEntropy.Metric

import Mathlib.Topology.Order.Monotone

/-!
# Metric Bowen Partition Sums, Uniform Continuity Chains, and Pressure Equivalence

This module develops compact metric-space thermodynamic formalism infrastructure building on
`PaperLib.Dynamics.ThermodynamicFormalism.Pressure` and
`PaperLib.Dynamics.TopologicalEntropy.Metric`:

1. **Exponential rate and uniform-continuity helpers**: `Dynamics.expGrowthSup_ofReal_exp`,
   `Dynamics.exists_abs_le_of_continuous`, `Dynamics.abs_birkhoffSum_le_mul`, the compact-metric
   modulus of continuity `Dynamics.exists_uniform_osc_tendsto_zero`, and uniform-continuity step
   chains `Dynamics.exists_pos_delta_chain_of_continuous`.
2. **Metric Bowen partition sums**: non-strict Bowen spanning (`Dynamics.IsClosedBowenSpanning`),
   strict Bowen separation (`Dynamics.IsStrictBowenSeparated`), and scale-weighted partition sums
   `Dynamics.metricBowenSpanSum` and `Dynamics.metricBowenSepSum` in `ℝ≥0∞`, with monotonicity,
   positivity, finiteness, and mutual spanning–separated inequalities.
3. **Bowen–Walters pressure equivalence**: coincidence of `Dynamics.topologicalPressure` on
   compact metric spaces with both the `ε → 0⁺` spanning and separated growth rates
   (`Dynamics.tendsto_expGrowthSup_metricBowenSpanSum_eq_topologicalPressure`,
   `Dynamics.tendsto_expGrowthSup_metricBowenSepSum_eq_topologicalPressure`), lower finiteness and
   scale-level finiteness on compact metric spaces (`Dynamics.topologicalPressure_univ_ne_bot`,
   `Dynamics.expGrowthSup_metricBowenSepSum_lt_top`), and a binary full-shift separation witness
   (`Dynamics.metricBowen_bool_shift_witness`).

## Main declarations

- `Dynamics.expGrowthSup_ofReal_exp`, `Dynamics.exists_abs_le_of_continuous`,
  `Dynamics.abs_birkhoffSum_le_mul`, `Dynamics.exists_uniform_osc_tendsto_zero`,
  `Dynamics.exists_pos_delta_chain_of_continuous`.
- `Dynamics.IsClosedBowenSpanning`, `Dynamics.IsStrictBowenSeparated`,
  `Dynamics.metricBowenSpanSum`, `Dynamics.metricBowenSepSum`,
  `Dynamics.metricBowenSpanSum_le_metricBowenSepSum`,
  `Dynamics.metricBowenSepSum_le_exp_mul_metricBowenSpanSum`.
- `Dynamics.topologicalPressure_eq_iSup_metricBowenSpanSum`,
  `Dynamics.tendsto_expGrowthSup_metricBowenSpanSum_eq_topologicalPressure`,
  `Dynamics.topologicalPressure_eq_iSup_metricBowenSepSum`,
  `Dynamics.tendsto_expGrowthSup_metricBowenSepSum_eq_topologicalPressure`,
  `Dynamics.topologicalPressure_univ_ne_bot`, `Dynamics.expGrowthSup_metricBowenSepSum_lt_top`,
  `Dynamics.metricBowen_bool_shift_witness`.

## References

* Fangzhou Cai, *Feldman-Katok pseudo-orbits and topological pressure*, arXiv:2305.04057 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open ENNReal EReal ExpGrowth Filter Finset Function Set UniformSpace
open scoped Topology Uniformity NNReal

namespace Dynamics

section MetricPressureHelpers

/-- Exponential growth rate of `n ↦ ENNReal.ofReal (Real.exp (r * n))` equals `(r : EReal)`. -/
theorem expGrowthSup_ofReal_exp (r : ℝ) :
    expGrowthSup (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (r * (n : ℝ)))) = (r : EReal) := by
  have h : (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (r * (n : ℝ)))) =
      fun n : ℕ ↦ EReal.exp ((r : EReal) * (n : EReal)) := funext fun n ↦ by
    rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe]
  rw [h, expGrowthSup_exp]

/-- Every continuous real-valued function on a compact space is bounded in absolute value by a
nonnegative constant `C`. -/
theorem exists_abs_le_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ℝ)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, |f x| ≤ C := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · exact ⟨0, le_rfl, fun x ↦ False.elim (IsEmpty.false x)⟩
  · obtain ⟨C, hC⟩ := IsCompact.bddAbove (isCompact_univ.image (continuous_abs.comp f.continuous))
    exact ⟨C, (abs_nonneg (f x₀)).trans (hC ⟨x₀, mem_univ x₀, rfl⟩),
      fun x ↦ hC ⟨x, mem_univ x, rfl⟩⟩

/-- Triangle-inequality bound `|birkhoffSum T f n x| ≤ n * C` from `∀ x, |f x| ≤ C`. -/
theorem abs_birkhoffSum_le_mul {X : Type*} (T : X → X) (f : X → ℝ) {C : ℝ}
    (hC : ∀ x : X, |f x| ≤ C) (n : ℕ) (x : X) :
    |birkhoffSum T f n x| ≤ (n : ℝ) * C := by
  calc |birkhoffSum T f n x|
      = |∑ k ∈ Finset.range n, f (T^[k] x)| := rfl
    _ ≤ ∑ k ∈ Finset.range n, |f (T^[k] x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, C := Finset.sum_le_sum fun k _ ↦ hC (T^[k] x)
    _ = (n : ℝ) * C := by rw [Finset.sum_const, Finset.card_range, _root_.nsmul_eq_mul]

/-- Uniform modulus of continuity on compact metric spaces: produces a nonnegative modulus `ω`
with `ω δ → 0` as `δ → 0⁺` bounding `|f x - f y| ≤ ω δ` whenever `dist x y ≤ δ`. -/
theorem exists_uniform_osc_tendsto_zero {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : C(X, ℝ)) :
    ∃ ω : ℝ → ℝ, (∀ δ, 0 ≤ ω δ) ∧ Tendsto ω (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      ∀ ⦃x y : X⦄ {δ : ℝ}, dist x y ≤ δ → |f x - f y| ≤ ω δ := by
  classical
  have hf_uc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  let ω : ℝ → ℝ := fun δ ↦
    sSup ((fun p : X × X ↦ |f p.1 - f p.2|) '' {p : X × X | dist p.1 p.2 ≤ δ})
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ ↦ 0, fun _ ↦ le_rfl, tendsto_const_nhds,
      fun x ↦ False.elim (IsEmpty.false x)⟩
  · obtain ⟨M, _, hM⟩ := exists_abs_le_of_continuous f
    have hbdd : ∀ δ, BddAbove
        ((fun p : X × X ↦ |f p.1 - f p.2|) '' {p : X × X | dist p.1 p.2 ≤ δ}) := fun δ ↦ by
      refine ⟨2 * M, ?_⟩
      rintro _ ⟨p, _, rfl⟩
      calc |f p.1 - f p.2| ≤ |f p.1| + |f p.2| := abs_sub _ _
        _ ≤ M + M := add_le_add (hM p.1) (hM p.2)
        _ = 2 * M := by ring
    refine ⟨ω, fun δ ↦ ?_, ?_, fun x y δ hxy ↦ le_csSup (hbdd δ) ⟨(x, y), hxy, rfl⟩⟩
    · by_cases hδ : 0 ≤ δ
      · exact (abs_nonneg _).trans (le_csSup (hbdd δ) ⟨(x₀, x₀), by simpa using hδ, rfl⟩)
      · have hemp : {p : X × X | dist p.1 p.2 ≤ δ} = ∅ := Set.eq_empty_of_forall_notMem fun p hp ↦
          hδ (dist_nonneg.trans hp)
        simp [ω, hemp]
    · rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp hf_uc (ε / 2) (half_pos hε)
      refine ⟨δ, hδ, fun {r} hr0 hr ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ ω r from
        (abs_nonneg _).trans (le_csSup (hbdd r) ⟨(x₀, x₀), by simp [hr0.le], rfl⟩))]
      have hr' : r < δ := lt_of_abs_lt (by simpa [Real.dist_eq] using hr)
      have hle : ω r ≤ ε / 2 := csSup_le ⟨0, ⟨(x₀, x₀), by simp [hr0.le], by simp⟩⟩ (by
        rintro _ ⟨p, hp, rfl⟩
        simpa [Real.dist_eq] using (huc (hp.trans_lt hr')).le)
      exact hle.trans_lt (half_lt_self hε)

/-- Uniform-continuity step chain on a compact metric space: for any `N : ℕ` and `δ > 0`, produces
a strictly increasing chain `0 < δ₀ < δ₁ < ... < δ_N = δ` and a threshold `α > 0` strictly below
`δ₀` and every gap `δ_{k+1} - δ_k` such that `dist x y < δ_k` implies
`dist (T^[i] x) (T^[i] y) < δ_{k+1}` for all `i < N`. -/
theorem exists_pos_delta_chain_of_continuous {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (δseq : Fin (N + 1) → ℝ) (α : ℝ),
      0 < δseq 0 ∧ StrictMono δseq ∧ δseq ⟨N, Nat.lt_succ_self N⟩ = δ ∧
      0 < α ∧ α < δseq 0 ∧ (∀ k : Fin N, α < δseq k.succ - δseq k.castSucc) ∧
      ∀ (k : Fin N) ⦃x y : X⦄, dist x y < δseq k.castSucc →
        ∀ i < N, dist (T^[i] x) (T^[i] y) < δseq k.succ := by
  have huc : ∀ i < N, UniformContinuous (T^[i]) := fun i _ ↦
    CompactSpace.uniformContinuous_of_continuous (hT.iterate i)
  have hstep : ∀ u > (0 : ℝ), ∃ v > (0 : ℝ), v < u / 2 ∧
      ∀ ⦃x y : X⦄, dist x y < v → ∀ i < N, dist (T^[i] x) (T^[i] y) < u := by
    intro u hu
    by_cases hN0 : N = 0
    · refine ⟨u / 4, by positivity, by linarith, fun _ _ _ i hi ↦ ?_⟩
      omega
    · choose w hw_pos hw_uc using fun i : Fin N ↦
        Metric.uniformContinuous_iff.mp (huc i.val i.isLt) u hu
      have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hN0⟩, Finset.mem_univ _⟩
      let m : ℝ := Finset.univ.inf' hne (fun i : Fin N ↦ min (w i) (u / 2))
      have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr fun i _ ↦
        lt_min (hw_pos i) (half_pos hu)
      refine ⟨m / 2, half_pos hm_pos, ?_, fun x y hxy i hi ↦ ?_⟩
      · have hle : m ≤ u / 2 := (Finset.inf'_le (fun i : Fin N ↦ min (w i) (u / 2))
          (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hN0⟩)).trans (min_le_right _ _)
        linarith
      · have hle : m ≤ w ⟨i, hi⟩ := (Finset.inf'_le (fun j : Fin N ↦ min (w j) (u / 2))
          (Finset.mem_univ ⟨i, hi⟩)).trans (min_le_left _ _)
        exact hw_uc ⟨i, hi⟩ (hxy.trans_le (by linarith))
  have hbuild : ∀ M : ℕ, ∀ u > (0 : ℝ),
      ∃ f : Fin (M + 1) → ℝ, 0 < f 0 ∧ StrictMono f ∧ f ⟨M, Nat.lt_succ_self M⟩ = u ∧
        ∀ (k : Fin M) ⦃x y : X⦄, dist x y < f k.castSucc →
          ∀ i < N, dist (T^[i] x) (T^[i] y) < f k.succ := by
    intro M
    induction M with
    | zero =>
      intro u hu
      exact ⟨fun _ ↦ u, hu, fun a b hab ↦ absurd hab (by omega), rfl, fun k ↦ Fin.elim0 k⟩
    | succ M ih =>
      intro u hu
      obtain ⟨v, hv0, hvu, huc_v⟩ := hstep u hu
      obtain ⟨g, hg0, hg_mono, hglast, hg_uc⟩ := ih v hv0
      let f : Fin (M + 2) → ℝ := fun i ↦ if hi : i.val < M + 1 then g ⟨i.val, hi⟩ else u
      have hcast : ∀ a : Fin (M + 1), f a.castSucc = g a := fun a ↦ by
        dsimp only [f]
        split_ifs with h
        · rfl
        · exact absurd a.isLt h
      have hf_last : f (Fin.last (M + 1)) = u := by
        dsimp only [f]
        split_ifs with h
        · exfalso; simp at h
        · rfl
      have hf_mono : StrictMono f := by
        intro a b hab
        by_cases hb : b.val = M + 1
        · have hba : b = Fin.last (M + 1) := Fin.ext hb
          rw [hba, hf_last]
          let a' : Fin (M + 1) := ⟨a.val, by omega⟩
          rw [show a = a'.castSucc from Fin.ext rfl, hcast]
          calc g a' ≤ g ⟨M, Nat.lt_succ_self M⟩ :=
                hg_mono.monotone (Fin.le_def.mpr (by dsimp [a']; omega))
            _ = v := hglast
            _ < u := hvu.trans (half_lt_self hu)
        · let a' : Fin (M + 1) := ⟨a.val, by omega⟩
          let b' : Fin (M + 1) := ⟨b.val, by omega⟩
          rw [show a = a'.castSucc from Fin.ext rfl, show b = b'.castSucc from Fin.ext rfl,
            hcast, hcast]
          exact hg_mono (Fin.lt_def.mpr hab)
      have hf0 : 0 < f 0 := by
        rw [show (0 : Fin (M + 2)) = (0 : Fin (M + 1)).castSucc from rfl, hcast]
        exact hg0
      have hf_last' : f ⟨M + 1, Nat.lt_succ_self (M + 1)⟩ = u := hf_last
      refine ⟨f, hf0, hf_mono, hf_last', ?_⟩
      intro k x y hxy i hi
      by_cases hk : k.val < M
      · let k' : Fin M := ⟨k.val, hk⟩
        rw [show k.castSucc = (k'.castSucc).castSucc from Fin.ext rfl, hcast] at hxy
        rw [show k.succ = (k'.succ).castSucc from Fin.ext rfl, hcast]
        exact hg_uc k' hxy i hi
      · have hk_eq : k.val = M := by omega
        rw [show k.castSucc = (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)).castSucc from
          Fin.ext hk_eq, hcast, hglast] at hxy
        rw [show k.succ = Fin.last (M + 1) from Fin.ext (by dsimp; omega), hf_last]
        exact huc_v hxy i hi
  obtain ⟨δseq, hδ0, hδ_mono, hδ_last, hδ_uc⟩ := hbuild N δ hδ
  have hgaps : ∀ k : Fin N, 0 < δseq k.succ - δseq k.castSucc := fun k ↦
    sub_pos.mpr (hδ_mono k.castSucc_lt_succ)
  let gapMin : ℝ := if hN : 0 < N then
    min (δseq 0) (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
      fun k : Fin N ↦ δseq k.succ - δseq k.castSucc)
    else δseq 0
  have hgapMin_pos : 0 < gapMin := by
    dsimp [gapMin]
    split_ifs with hN
    · exact lt_min hδ0 ((Finset.lt_inf'_iff _).mpr fun k _ ↦ hgaps k)
    · exact hδ0
  refine ⟨δseq, gapMin / 2, hδ0, hδ_mono, hδ_last, half_pos hgapMin_pos, ?_, ?_, hδ_uc⟩
  · have hle : gapMin ≤ δseq 0 := by
      dsimp [gapMin]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    linarith
  · intro k
    have hN : 0 < N := Nat.zero_lt_of_lt k.isLt
    have h1 : gapMin ≤ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
        fun j : Fin N ↦ δseq j.succ - δseq j.castSucc := by
      dsimp [gapMin]
      split_ifs
      exact min_le_right _ _
    have h2 : gapMin ≤ δseq k.succ - δseq k.castSucc :=
      h1.trans (Finset.inf'_le (fun j : Fin N ↦ δseq j.succ - δseq j.castSucc) (Finset.mem_univ k))
    linarith

end MetricPressureHelpers

/-! ### Metric Bowen partition sums and basic monotonicity -/

section BowenMetricSums

variable {X : Type*} [PseudoMetricSpace X]

/-- Non-strict Bowen `(n, ε)`-spanning predicate for `F : Set X`: every `x ∈ F` lies at Bowen
distance `≤ ε` from some `y ∈ s`. -/
def IsClosedBowenSpanning (T : X → X) (F : Set X) (n : ℕ) (ε : ℝ) (s : Set X) : Prop :=
  ∀ x ∈ F, ∃ y ∈ s, bowenDist T n x y ≤ ε

lemma isClosedBowenSpanning_def (T : X → X) (F : Set X) (n : ℕ) (ε : ℝ) (s : Set X) :
    IsClosedBowenSpanning T F n ε s = (∀ x ∈ F, ∃ y ∈ s, bowenDist T n x y ≤ ε) := rfl

@[simp, grind =]
lemma isClosedBowenSpanning_iff {T : X → X} {F : Set X} {n : ℕ} {ε : ℝ} {s : Set X} :
    IsClosedBowenSpanning T F n ε s ↔ ∀ x ∈ F, ∃ y ∈ s, bowenDist T n x y ≤ ε := Iff.rfl

/-- Strict Bowen `(n, ε)`-separated predicate on `F : Set X`: `s ⊆ F` and distinct points in `s`
satisfy `ε < bowenDist T n x y`. -/
def IsStrictBowenSeparated (T : X → X) (F : Set X) (n : ℕ) (ε : ℝ) (s : Set X) : Prop :=
  s ⊆ F ∧ s.Pairwise fun x y ↦ ε < bowenDist T n x y

lemma isStrictBowenSeparated_def (T : X → X) (F : Set X) (n : ℕ) (ε : ℝ) (s : Set X) :
    IsStrictBowenSeparated T F n ε s =
      (s ⊆ F ∧ s.Pairwise fun x y ↦ ε < bowenDist T n x y) := rfl

@[simp, grind =]
lemma isStrictBowenSeparated_iff {T : X → X} {F : Set X} {n : ℕ} {ε : ℝ} {s : Set X} :
    IsStrictBowenSeparated T F n ε s ↔ s ⊆ F ∧ s.Pairwise fun x y ↦ ε < bowenDist T n x y :=
  Iff.rfl

/-- Potential-weighted non-strict Bowen spanning partition sum at scale weight `s : ℝ` and radius
`ε : ℝ` in `ℝ≥0∞`. -/
noncomputable def metricBowenSpanSum (T : X → X) (f : X → ℝ) (F : Set X) (s ε : ℝ) (n : ℕ) :
    ℝ≥0∞ :=
  ⨅ (u : Finset X) (_ : IsClosedBowenSpanning T F n ε u),
    ∑ x ∈ u, ENNReal.ofReal (Real.exp (s * birkhoffSum T f n x))

/-- Potential-weighted strict Bowen separated partition sum at scale weight `s : ℝ` and radius
`ε : ℝ` in `ℝ≥0∞`. -/
noncomputable def metricBowenSepSum (T : X → X) (f : X → ℝ) (F : Set X) (s ε : ℝ) (n : ℕ) :
    ℝ≥0∞ :=
  ⨆ (u : Finset X) (_ : IsStrictBowenSeparated T F n ε u),
    ∑ x ∈ u, ENNReal.ofReal (Real.exp (s * birkhoffSum T f n x))

lemma metricBowenSpanSum_def (T : X → X) (f : X → ℝ) (F : Set X) (s ε : ℝ) (n : ℕ) :
    metricBowenSpanSum T f F s ε n = ⨅ (u : Finset X) (_ : IsClosedBowenSpanning T F n ε u),
      ∑ x ∈ u, ENNReal.ofReal (Real.exp (s * birkhoffSum T f n x)) := rfl

lemma metricBowenSepSum_def (T : X → X) (f : X → ℝ) (F : Set X) (s ε : ℝ) (n : ℕ) :
    metricBowenSepSum T f F s ε n = ⨆ (u : Finset X) (_ : IsStrictBowenSeparated T F n ε u),
      ∑ x ∈ u, ENNReal.ofReal (Real.exp (s * birkhoffSum T f n x)) := rfl

@[simp]
lemma metricBowenSpanSum_empty (T : X → X) (f : X → ℝ) (s ε : ℝ) (n : ℕ) :
    metricBowenSpanSum T f ∅ s ε n = 0 := by
  rw [← nonpos_iff_eq_zero, metricBowenSpanSum_def]
  exact (iInf₂_le (∅ : Finset X) (by simp)).trans_eq (by simp)

@[simp]
lemma metricBowenSepSum_empty (T : X → X) (f : X → ℝ) (s ε : ℝ) (n : ℕ) :
    metricBowenSepSum T f ∅ s ε n = 0 := by
  rw [metricBowenSepSum_def, ← bot_eq_zero, iSup₂_eq_bot]
  intro u hu
  have hu0 : u = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hu.1)
  simp [hu0]

/-- Antitonicity of `metricBowenSpanSum` in the radius parameter `ε`. -/
lemma metricBowenSpanSum_antitone_eps (T : X → X) (f : X → ℝ) (F : Set X) (s : ℝ) (n : ℕ) :
    Antitone fun ε : ℝ ↦ metricBowenSpanSum T f F s ε n := fun _ _ hε ↦
  biInf_mono fun _ hu x hx ↦ let ⟨y, hy, hxy⟩ := hu x hx; ⟨y, hy, hxy.trans hε⟩

/-- Antitonicity of `metricBowenSepSum` in the radius parameter `ε`. -/
lemma metricBowenSepSum_antitone_eps (T : X → X) (f : X → ℝ) (F : Set X) (s : ℝ) (n : ℕ) :
    Antitone fun ε : ℝ ↦ metricBowenSepSum T f F s ε n := fun _ _ hε ↦
  biSup_mono fun _ hu ↦ ⟨hu.1, fun _ hx _ hy hne ↦ hε.trans_lt (hu.2 hx hy hne)⟩

/-- Any finite strict `(n, ε)`-separated subset bounds `metricBowenSepSum` from below. -/
lemma le_metricBowenSepSum_of_isStrictBowenSeparated {T : X → X} {f : X → ℝ} {F : Set X}
    {s ε : ℝ} {n : ℕ} {u : Finset X} (hu : IsStrictBowenSeparated T F n ε u) :
    ∑ x ∈ u, ENNReal.ofReal (Real.exp (s * birkhoffSum T f n x)) ≤ metricBowenSepSum T f F s ε n :=
  le_iSup₂ (f := fun (v : Finset X) (_ : IsStrictBowenSeparated T F n ε v) ↦
    ∑ x ∈ v, ENNReal.ofReal (Real.exp (s * birkhoffSum T f n x))) u hu

/-- Any finite non-strict `(n, ε)`-spanning subset bounds `metricBowenSpanSum` from above. -/
lemma metricBowenSpanSum_le_of_isClosedBowenSpanning {T : X → X} {f : X → ℝ} {F : Set X}
    {s ε : ℝ} {n : ℕ} {u : Finset X} (hu : IsClosedBowenSpanning T F n ε u) :
    metricBowenSpanSum T f F s ε n ≤ ∑ x ∈ u, ENNReal.ofReal (Real.exp (s * birkhoffSum T f n x)) :=
  iInf₂_le (f := fun (v : Finset X) (_ : IsClosedBowenSpanning T F n ε v) ↦
    ∑ x ∈ v, ENNReal.ofReal (Real.exp (s * birkhoffSum T f n x))) u hu

/-- Strict positivity of `metricBowenSepSum` on nonempty subsets `F`. -/
lemma metricBowenSepSum_pos {T : X → X} (f : X → ℝ) {F : Set X} (hF : F.Nonempty)
    (s ε : ℝ) (n : ℕ) : 0 < metricBowenSepSum T f F s ε n := by
  obtain ⟨x, hx⟩ := hF
  have h1 : IsStrictBowenSeparated T F n ε ({x} : Finset X) :=
    ⟨Finset.coe_singleton x ▸ Set.singleton_subset_iff.mpr hx, by simp⟩
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos (s * birkhoffSum T f n x))).trans_le (by
    simpa using le_metricBowenSepSum_of_isStrictBowenSeparated h1)

/-- Oscillation-controlled upper bound relating `(n, 2 * ε)`-separated sums at weight `s₁` to
`(n, ε)`-spanning sums at weight `s₂`. -/
theorem metricBowenSepSum_le_exp_mul_metricBowenSpanSum {T : X → X} (f : C(X, ℝ))
    (F : Set X) {s₁ s₂ : ℝ} (ε : ℝ) (n : ℕ) {osc C : ℝ} (hC : ∀ x : X, |f x| ≤ C)
    (hosc : ∀ ⦃x y : X⦄, dist x y ≤ ε → |f x - f y| ≤ osc) :
    metricBowenSepSum T f F s₁ (2 * ε) n ≤
      ENNReal.ofReal (Real.exp (n * (|s₁| * osc + |s₁ - s₂| * C))) *
        metricBowenSpanSum T f F s₂ ε n := by
  classical
  let K : ℝ≥0∞ := ENNReal.ofReal (Real.exp (n * (|s₁| * osc + |s₁ - s₂| * C)))
  have hK_ne_zero : K ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hK_ne_top : K ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← ENNReal.inv_mul_le_iff hK_ne_zero hK_ne_top, metricBowenSpanSum_def]
  refine le_iInf₂ fun G hG ↦ ?_
  rw [ENNReal.inv_mul_le_iff hK_ne_zero hK_ne_top]
  refine iSup₂_le fun E hE ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · have hE1 : E.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
      by_contra hne
      have hbw := hE.2 ha hb hne
      dsimp only at hbw
      rw [bowenDist_zero] at hbw
      obtain ⟨y₀, _, hxy₀⟩ := hG a (hE.1 ha)
      rw [bowenDist_zero] at hxy₀
      linarith
    rcases E.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · have hEx : E = {x₀} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hx₀, fun y hy ↦ Finset.card_le_one.mp hE1 y hy x₀ hx₀⟩
      obtain ⟨y₀, hy₀, _⟩ := hG x₀ (hE.1 hx₀)
      rw [hEx, Finset.sum_singleton, birkhoffSum_zero, Pi.zero_apply, mul_zero, Real.exp_zero,
        ENNReal.ofReal_one]
      have hG1 : (1 : ℝ≥0∞) ≤ ∑ z ∈ G, ENNReal.ofReal (Real.exp (s₂ * birkhoffSum T f 0 z)) := by
        calc (1 : ℝ≥0∞)
            = ENNReal.ofReal (Real.exp (s₂ * birkhoffSum T f 0 y₀)) := by
              simp [birkhoffSum_zero]
          _ ≤ ∑ z ∈ G, ENNReal.ofReal (Real.exp (s₂ * birkhoffSum T f 0 z)) :=
              Finset.single_le_sum
                (f := fun z : X ↦ ENNReal.ofReal (Real.exp (s₂ * birkhoffSum T f 0 z)))
                (fun _ _ ↦ bot_le) hy₀
      simpa [K] using hG1
  · have hex : ∀ x : X, ∃ y : X, x ∈ E → y ∈ G ∧ bowenDist T n x y ≤ ε := fun x ↦ by
      by_cases hx : x ∈ E
      · obtain ⟨y, hy, hd⟩ := hG x (hE.1 hx)
        exact ⟨y, fun _ ↦ ⟨hy, hd⟩⟩
      · exact ⟨x, fun h ↦ absurd h hx⟩
    choose φ hφ using hex
    have hinj : Set.InjOn φ (E : Set X) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
      by_contra hne
      have hsep := hE.2 hx₁ hx₂ hne
      dsimp only at hsep
      have htri : bowenDist T n x₁ x₂ ≤ bowenDist T n x₁ (φ x₁) + bowenDist T n (φ x₂) x₂ := by
        rw [heq]
        exact bowenDist_triangle T n x₁ (φ x₂) x₂
      have hcomm : bowenDist T n (φ x₂) x₂ = bowenDist T n x₂ (φ x₂) := bowenDist_comm T n _ _
      linarith [(hφ x₁ hx₁).2, (hφ x₂ hx₂).2]
    have hpt : ∀ x ∈ E,
        ENNReal.ofReal (Real.exp (s₁ * birkhoffSum T f n x)) ≤
          K * ENNReal.ofReal (Real.exp (s₂ * birkhoffSum T f n (φ x))) := fun x hx ↦ by
      dsimp only [K]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hdiff_sum : |birkhoffSum T f n x - birkhoffSum T f n (φ x)| ≤ n * osc := by
        change |∑ i ∈ Finset.range n, f (T^[i] x) - ∑ i ∈ Finset.range n, f (T^[i] (φ x))| ≤ _
        rw [← Finset.sum_sub_distrib]
        calc |∑ i ∈ Finset.range n, (f (T^[i] x) - f (T^[i] (φ x)))|
            ≤ ∑ i ∈ Finset.range n, |f (T^[i] x) - f (T^[i] (φ x))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ Finset.range n, osc := Finset.sum_le_sum fun i hi ↦ by
              apply hosc
              have hi' : i < n := Finset.mem_range.mp hi
              calc dist (T^[i] x) (T^[i] (φ x)) ≤ bowenDist T n x (φ x) := by
                    cases n with
                    | zero => omega
                    | succ m =>
                      exact Finset.le_sup'
                        (fun k : Fin (m + 1) ↦ dist (T^[k.val] x) (T^[k.val] (φ x)))
                        (Finset.mem_univ ⟨i, hi'⟩)
                _ ≤ ε := (hφ x hx).2
          _ = n * osc := by rw [Finset.sum_const, Finset.card_range, _root_.nsmul_eq_mul]
      have hbd_sum : |birkhoffSum T f n (φ x)| ≤ n * C := abs_birkhoffSum_le_mul T f hC n (φ x)
      have h1 : s₁ * (birkhoffSum T f n x - birkhoffSum T f n (φ x)) ≤ |s₁| * (n * osc) :=
        (le_abs_self _).trans <| by
          rw [_root_.abs_mul s₁ _]; exact mul_le_mul_of_nonneg_left hdiff_sum (abs_nonneg s₁)
      have h2 : (s₁ - s₂) * birkhoffSum T f n (φ x) ≤ |s₁ - s₂| * (n * C) :=
        (le_abs_self _).trans <| by
          rw [_root_.abs_mul (s₁ - s₂) _]; exact mul_le_mul_of_nonneg_left hbd_sum (abs_nonneg _)
      linarith
    calc ∑ x ∈ E, ENNReal.ofReal (Real.exp (s₁ * birkhoffSum T f n x))
        ≤ ∑ x ∈ E, K * ENNReal.ofReal (Real.exp (s₂ * birkhoffSum T f n (φ x))) :=
          Finset.sum_le_sum hpt
      _ = K * ∑ x ∈ E, ENNReal.ofReal (Real.exp (s₂ * birkhoffSum T f n (φ x))) := by
          rw [Finset.mul_sum]
      _ = K * ∑ y ∈ E.image φ, ENNReal.ofReal (Real.exp (s₂ * birkhoffSum T f n y)) := by
          rw [Finset.sum_image fun a ha b hb hab ↦ hinj ha hb hab]
      _ ≤ K * ∑ y ∈ G, ENNReal.ofReal (Real.exp (s₂ * birkhoffSum T f n y)) := by
          gcongr
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          exact (hφ x hx).1

end BowenMetricSums

/-! ### Equivalence with `Dynamics.topologicalPressure` on compact metric spaces -/

section BowenEquivCompact

variable {X : Type*} [MetricSpace X] [CompactSpace X]

private lemma exists_card_base_isStrictBowenSeparated {T : X → X} {F : Set X} {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ (n : ℕ) (u : Finset X), IsStrictBowenSeparated T F n ε u → u.card ≤ N ^ n := by
  classical
  obtain ⟨c, hc_fin, hc_cov⟩ := Metric.totallyBounded_iff.mp
    ((isCompact_univ : IsCompact (Set.univ : Set X)).totallyBounded) (ε / 2) (half_pos hε)
  let cf : Finset X := hc_fin.toFinset
  refine ⟨cf.card + 1, by omega, fun n u hu ↦ ?_⟩
  by_cases hcf : cf.Nonempty
  · have hle : u.card ≤ cf.card ^ n := by
      have hcov : ∀ z : X, ∃ y ∈ cf, dist z y < ε / 2 := fun z ↦ by
        have hz := hc_cov (mem_univ z)
        simp only [mem_iUnion, exists_prop] at hz
        obtain ⟨y, hy, hyz⟩ := hz
        exact ⟨y, hc_fin.mem_toFinset.mpr hy, by simpa [Metric.mem_ball] using hyz⟩
      choose assign hass_mem hass_lt using hcov
      let sig : X → (Fin n → {y // y ∈ cf}) := fun x i ↦ ⟨assign (T^[i.val] x), hass_mem _⟩
      have hinj : Set.InjOn sig (u : Set X) := fun x hx y hy hxy ↦ by
        by_contra hne
        obtain ⟨k, hk, hdist⟩ : ∃ k < n, ε < dist (T^[k] x) (T^[k] y) := by
          have hbw := hu.2 hx hy hne
          cases n with
          | zero => rw [bowenDist_zero] at hbw; linarith
          | succ m =>
            rw [bowenDist_succ, Finset.lt_sup'_iff] at hbw
            obtain ⟨i, _, hi⟩ := hbw
            exact ⟨i.val, i.isLt, hi⟩
        have heq : assign (T^[k] x) = assign (T^[k] y) :=
          congrArg Subtype.val (congrFun hxy ⟨k, hk⟩)
        have h1 : dist (T^[k] x) (assign (T^[k] x)) < ε / 2 := hass_lt _
        have h2 : dist (T^[k] y) (assign (T^[k] x)) < ε / 2 := by
          rw [heq]; exact hass_lt _
        linarith [dist_triangle_right (T^[k] x) (T^[k] y) (assign (T^[k] x))]
      simpa [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using
        Finset.card_le_card_of_injOn sig (fun _ _ ↦ mem_univ _) hinj
    exact hle.trans (Nat.pow_le_pow_left (Nat.le_succ _) n)
  · rw [Finset.not_nonempty_iff_eq_empty] at hcf
    rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
    · simp [Finset.eq_empty_of_isEmpty u]
    · have hz := hc_cov (mem_univ x₀)
      simp only [mem_iUnion, exists_prop] at hz
      obtain ⟨y, hy, _⟩ := hz
      have hy' : y ∈ cf := hc_fin.mem_toFinset.mpr hy
      rw [hcf] at hy'
      simp at hy'

private lemma isStrictBowenSeparated_card_le {T : X → X} {F : Set X} {n : ℕ} {ε : ℝ}
    (hε : 0 < ε) : ∃ K : ℕ, ∀ u : Finset X, IsStrictBowenSeparated T F n ε u → u.card ≤ K :=
  let ⟨N, _, hN⟩ := exists_card_base_isStrictBowenSeparated (T := T) (F := F) hε
  ⟨N ^ n, hN n⟩

/-- On a compact metric space, `metricBowenSepSum` is finite for every positive radius `ε > 0`. -/
lemma metricBowenSepSum_lt_top (T : X → X) (f : C(X, ℝ)) (F : Set X) (s : ℝ)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) : metricBowenSepSum T f F s ε n < ⊤ := by
  obtain ⟨K, hK⟩ := isStrictBowenSeparated_card_le (T := T) (F := F) (n := n) hε
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_continuous f
  have hle_bound : metricBowenSepSum T f F s ε n ≤
      (K : ℝ≥0∞) * ENNReal.ofReal (Real.exp (|s| * ((n : ℝ) * M))) := by
    refine iSup₂_le fun u hu ↦ ?_
    have hterm : ∀ x ∈ u,
        ENNReal.ofReal (Real.exp (s * birkhoffSum T f n x)) ≤
          ENNReal.ofReal (Real.exp (|s| * ((n : ℝ) * M))) := fun x _ ↦ by
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hb : |birkhoffSum T f n x| ≤ (n : ℝ) * M := abs_birkhoffSum_le_mul T f hM n x
      calc s * birkhoffSum T f n x ≤ |s * birkhoffSum T f n x| := le_abs_self _
        _ = |s| * |birkhoffSum T f n x| := _root_.abs_mul s _
        _ ≤ |s| * ((n : ℝ) * M) := mul_le_mul_of_nonneg_left hb (abs_nonneg s)
    calc ∑ x ∈ u, ENNReal.ofReal (Real.exp (s * birkhoffSum T f n x))
        ≤ ∑ _x ∈ u, ENNReal.ofReal (Real.exp (|s| * ((n : ℝ) * M))) := Finset.sum_le_sum hterm
      _ = (u.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (|s| * ((n : ℝ) * M))) := by
          simp
      _ ≤ (K : ℝ≥0∞) * ENNReal.ofReal (Real.exp (|s| * ((n : ℝ) * M))) := by
          gcongr; exact hK u hu
  exact hle_bound.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top K) ENNReal.ofReal_lt_top)

/-- Existence of a finite subset that is both strictly `(n, ε)`-separated and non-strictly
`(n, ε)`-spanning for `F` on a compact metric space whenever `ε > 0`. -/
lemma exists_maximal_isStrictBowenSeparated (T : X → X) {F : Set X} (n : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ u : Finset X, IsStrictBowenSeparated T F n ε u ∧ IsClosedBowenSpanning T F n ε u := by
  classical
  obtain ⟨K, hK⟩ := isStrictBowenSeparated_card_le (T := T) (F := F) (n := n) hε
  let S : Set ℕ := {k : ℕ | ∃ u : Finset X, IsStrictBowenSeparated T F n ε u ∧ u.card = k}
  have hS_ne : S.Nonempty := ⟨0, ∅, ⟨Finset.coe_empty ▸ Set.empty_subset F, by simp⟩, rfl⟩
  have hS_bdd : BddAbove S := ⟨K, fun k ⟨u, hu, heq⟩ ↦ heq ▸ hK u hu⟩
  obtain ⟨u, hu_sep, hu_card⟩ := Nat.sSup_mem hS_ne hS_bdd
  refine ⟨u, hu_sep, fun x hxF ↦ ?_⟩
  by_contra! hnot
  have hx_not_mem : x ∉ u := fun hxu ↦ by
    have h0 := hnot x hxu
    rw [bowenDist_self] at h0
    linarith
  have h_ins : IsStrictBowenSeparated T F n ε (↑(insert x u) : Set X) := by
    rw [Finset.coe_insert]
    refine ⟨Set.insert_subset_iff.mpr ⟨hxF, hu_sep.1⟩, ?_⟩
    rw [Set.pairwise_insert]
    exact ⟨hu_sep.2, fun y hy _ ↦ ⟨hnot y hy, by simpa [bowenDist_comm] using hnot y hy⟩⟩
  have hle : (insert x u).card ≤ sSup S := le_csSup hS_bdd ⟨insert x u, h_ins, rfl⟩
  rw [Finset.card_insert_of_notMem hx_not_mem, hu_card] at hle
  omega

/-- Maximal separated sets give `metricBowenSpanSum ≤ metricBowenSepSum` for `0 < ε`. -/
theorem metricBowenSpanSum_le_metricBowenSepSum (T : X → X) (f : X → ℝ) (F : Set X) (s : ℝ)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    metricBowenSpanSum T f F s ε n ≤ metricBowenSepSum T f F s ε n := by
  obtain ⟨u, hu_sep, hu_span⟩ := exists_maximal_isStrictBowenSeparated T (F := F) n hε
  exact (metricBowenSpanSum_le_of_isClosedBowenSpanning hu_span).trans
    (le_metricBowenSepSum_of_isStrictBowenSeparated hu_sep)

/-- On a compact metric space, `metricBowenSpanSum` is finite for every positive radius `ε > 0`. -/
lemma metricBowenSpanSum_lt_top (T : X → X) (f : C(X, ℝ)) (F : Set X) (s : ℝ) {ε : ℝ}
    (hε : 0 < ε) (n : ℕ) : metricBowenSpanSum T f F s ε n < ⊤ :=
  (metricBowenSpanSum_le_metricBowenSepSum T f F s hε n).trans_lt
    (metricBowenSepSum_lt_top T f F s hε n)

/-- Strict positivity of `metricBowenSpanSum` on nonempty subsets `F` for continuous potentials
on compact metric spaces. -/
lemma metricBowenSpanSum_pos (T : X → X) (f : C(X, ℝ)) {F : Set X} (hF : F.Nonempty)
    (s ε : ℝ) (n : ℕ) : 0 < metricBowenSpanSum T f F s ε n := by
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_continuous f
  obtain ⟨x₀, hx₀⟩ := hF
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos (-(|s| * ((n : ℝ) * M))))) ?_
  refine le_iInf₂ fun u hu ↦ ?_
  obtain ⟨y, hyu, _⟩ := hu x₀ hx₀
  have hle : ENNReal.ofReal (Real.exp (-(|s| * ((n : ℝ) * M)))) ≤
      ENNReal.ofReal (Real.exp (s * birkhoffSum T f n y)) := by
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hb : |birkhoffSum T f n y| ≤ (n : ℝ) * M := abs_birkhoffSum_le_mul T f hM n y
    have hab : |s * birkhoffSum T f n y| ≤ |s| * ((n : ℝ) * M) := by
      rw [_root_.abs_mul s _]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg s)
    exact neg_le_of_abs_le hab
  exact hle.trans (Finset.single_le_sum
    (f := fun z : X ↦ ENNReal.ofReal (Real.exp (s * birkhoffSum T f n z)))
    (fun _ _ ↦ bot_le) hyu)

omit [CompactSpace X] in
private lemma spanPartitionSum_metricEntourage_sandwich {T : X → X}
    (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    metricBowenSpanSum T f Set.univ 1 ε n ≤
        spanPartitionSum T f Set.univ (metricEntourage ε) n ∧
      spanPartitionSum T f Set.univ (metricEntourage (2 * ε)) n ≤
        metricBowenSpanSum T f Set.univ 1 ε n := by
  constructor
  · refine le_iInf₂ fun (u : Finset X)
        (hu : IsDynSpanningOf T Set.univ (metricEntourage ε) n u) ↦ ?_
    have hsp : IsClosedBowenSpanning T Set.univ n ε u := fun x hx ↦ by
      obtain ⟨y, hyu, hxy⟩ := hu.2 hx
      refine ⟨y, hyu, ?_⟩
      cases n with
      | zero => rw [bowenDist_zero]; exact hε.le
      | succ m =>
        rw [bowenDist_succ, Finset.sup'_le_iff]
        intro k _
        have hmem : T^[k.val] x ∈ (metricEntourage ε).ball (T^[k.val] y) := by
          simpa [SetRel.mem_ball, mem_metricEntourage_iff] using
            mem_dynEntourage.mp hxy k.val k.isLt
        exact (mem_metricEntourage_iff.mp hmem).le
    have hle := metricBowenSpanSum_le_of_isClosedBowenSpanning (f := f) (s := 1) hsp
    simpa only [one_mul] using hle
  · refine le_iInf₂ fun (u : Finset X) (hu : IsClosedBowenSpanning T Set.univ n ε u) ↦ ?_
    have hsp : IsDynSpanningOf T Set.univ (metricEntourage (2 * ε)) n u := by
      refine ⟨Set.subset_univ _, ?_⟩
      intro x _
      obtain ⟨y, hyu, hxy⟩ := hu x (Set.mem_univ x)
      refine ⟨y, hyu, mem_dynEntourage.mpr fun k hk ↦ ?_⟩
      rw [mem_metricEntourage_iff]
      cases n with
      | zero => exact absurd hk (Nat.not_lt_zero k)
      | succ m =>
        have hk_le : dist (T^[k] x) (T^[k] y) ≤ bowenDist T (m + 1) x y :=
          Finset.le_sup' (fun j : Fin (m + 1) ↦ dist (T^[j.val] x) (T^[j.val] y))
            (Finset.mem_univ ⟨k, hk⟩)
        exact (hk_le.trans hxy).trans_lt (lt_two_mul_self hε)
    have hle := spanPartitionSum_le_of_isDynSpanningOf (φ := f) hsp
    simpa only [one_mul] using hle

/-- Supremum characterization of `Dynamics.topologicalPressure` via non-strict Bowen spanning
partition sums on a compact metric space. -/
theorem topologicalPressure_eq_iSup_metricBowenSpanSum (T : X → X) (f : C(X, ℝ)) :
    topologicalPressure T f Set.univ =
      ⨆ (ε : ℝ) (_ : 0 < ε), expGrowthSup (metricBowenSpanSum T f Set.univ 1 ε) := by
  have hf_uc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨C, _, hC⟩ := exists_abs_le_of_continuous f
  have hP_span := topologicalPressure_eq_spanTopologicalPressure (T := T) Set.univ hf_uc
    ⟨-C, fun x ↦ neg_le_of_abs_le (hC x)⟩
  rw [hP_span, spanTopologicalPressure_def]
  have hbasis : (⨆ U ∈ 𝓤 X, spanPressureEntourage T f Set.univ U) =
      ⨆ (ε : ℝ) (_ : 0 < ε), spanPressureEntourage T f Set.univ (metricEntourage ε) := by
    refine le_antisymm (iSup₂_le fun U hU ↦ ?_) (iSup₂_le fun ε hε ↦
      le_iSup₂ (f := fun (V : SetRel X X) (_ : V ∈ 𝓤 X) ↦ spanPressureEntourage T f Set.univ V)
        (metricEntourage ε) (Metric.mem_uniformity_dist.mpr ⟨ε, hε, fun {_ _} h ↦ h⟩))
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.mp hU
    have hsub : metricEntourage (X := X) ε ⊆ U := fun _ hp ↦ hεU hp
    exact (expGrowthSup_monotone (fun n ↦
      spanPartitionSum_antitone T f Set.univ n hsub)).trans
      (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦
        spanPressureEntourage T f Set.univ (metricEntourage r)) ε hε)
  rw [hbasis]
  refine le_antisymm (iSup₂_le fun ε hε ↦ ?_) (iSup₂_le fun ε hε ↦ ?_)
  · have hle : ∀ n : ℕ, spanPartitionSum T f Set.univ (metricEntourage ε) n ≤
        metricBowenSpanSum T f Set.univ 1 (ε / 2) n := fun n ↦ by
      have h2 := (spanPartitionSum_metricEntourage_sandwich (T := T) f (half_pos hε) n).2
      rwa [show (2 : ℝ) * (ε / 2) = ε by ring] at h2
    exact (expGrowthSup_monotone hle).trans
      (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦ expGrowthSup (metricBowenSpanSum T f Set.univ 1 r))
        (ε / 2) (half_pos hε))
  · exact (expGrowthSup_monotone fun n ↦
      (spanPartitionSum_metricEntourage_sandwich (T := T) f hε n).1).trans
      (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦
        spanPressureEntourage T f Set.univ (metricEntourage r)) ε hε)

/-- The upper exponential growth rate of `metricBowenSpanSum T f Set.univ 1 ε` converges along
`𝓝[>] 0` to `Dynamics.topologicalPressure T f Set.univ`. -/
theorem tendsto_expGrowthSup_metricBowenSpanSum_eq_topologicalPressure (T : X → X) (f : C(X, ℝ)) :
    Tendsto (fun ε : ℝ ↦ expGrowthSup (metricBowenSpanSum T f Set.univ 1 ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (topologicalPressure T f Set.univ)) := by
  have hsSup : (⨆ (ε : ℝ) (_ : 0 < ε), expGrowthSup (metricBowenSpanSum T f Set.univ 1 ε)) =
      sSup ((fun ε : ℝ ↦ expGrowthSup (metricBowenSpanSum T f Set.univ 1 ε)) '' Set.Ioi 0) := by
    simpa only [Set.mem_Ioi] using
      (sSup_image (f := fun ε : ℝ ↦ expGrowthSup (metricBowenSpanSum T f Set.univ 1 ε))
        (s := Set.Ioi (0 : ℝ))).symm
  rw [topologicalPressure_eq_iSup_metricBowenSpanSum T f, hsSup]
  exact AntitoneOn.tendsto_nhdsGT (fun _ _ _ _ h ↦
    expGrowthSup_monotone fun n ↦ metricBowenSpanSum_antitone_eps T f Set.univ 1 n h)
    (OrderTop.bddAbove _)

/-- Supremum characterization of `Dynamics.topologicalPressure` via strict Bowen separated
partition sums on a compact metric space. -/
theorem topologicalPressure_eq_iSup_metricBowenSepSum (T : X → X) (f : C(X, ℝ)) :
    topologicalPressure T f Set.univ =
      ⨆ (ε : ℝ) (_ : 0 < ε), expGrowthSup (metricBowenSepSum T f Set.univ 1 ε) := by
  rw [topologicalPressure_eq_iSup_metricBowenSpanSum T f]
  refine le_antisymm (iSup₂_le fun ε hε ↦ ?_) (iSup₂_le fun ε hε ↦ ?_)
  · exact (expGrowthSup_monotone fun n ↦
      metricBowenSpanSum_le_metricBowenSepSum T f Set.univ 1 hε n).trans
      (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦ expGrowthSup (metricBowenSepSum T f Set.univ 1 r))
        ε hε)
  · obtain ⟨ω, hω_nonneg, hω0, hω_bd⟩ := exists_uniform_osc_tendsto_zero f
    obtain ⟨C, _, hC⟩ := exists_abs_le_of_continuous f
    refine ereal_le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨δ₀, hδ₀, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hω0 η hη
    let δ : ℝ := min (ε / 2) (δ₀ / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hδ₀)
    have h2δ_le : 2 * δ ≤ ε := by dsimp [δ]; linarith [min_le_left (ε / 2) (δ₀ / 2)]
    have hω_le : ω δ ≤ η := by
      have hlt : |δ - 0| < δ₀ := by
        rw [sub_zero, abs_of_pos hδ]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ₀)
      have hdist : dist (ω δ) 0 < η := hδ_lt hδ hlt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hω_nonneg δ)] at hdist
      exact hdist.le
    have hpart : ∀ n : ℕ, metricBowenSepSum T f Set.univ 1 ε n ≤
        ENNReal.ofReal (Real.exp ((n : ℝ) * η)) *
          metricBowenSpanSum T f Set.univ 1 δ n := fun n ↦ by
      calc metricBowenSepSum T f Set.univ 1 ε n
          ≤ metricBowenSepSum T f Set.univ 1 (2 * δ) n :=
            metricBowenSepSum_antitone_eps T f Set.univ 1 n h2δ_le
        _ ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * (|1| * ω δ + |1 - 1| * C))) *
              metricBowenSpanSum T f Set.univ 1 δ n :=
            metricBowenSepSum_le_exp_mul_metricBowenSpanSum f Set.univ δ n hC
              (fun _ _ hxy ↦ hω_bd hxy)
        _ ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * η)) * metricBowenSpanSum T f Set.univ 1 δ n := by
            gcongr; simp [hω_le]
    calc expGrowthSup (metricBowenSepSum T f Set.univ 1 ε)
        ≤ expGrowthSup (fun n ↦ ENNReal.ofReal (Real.exp (η * (n : ℝ))) *
            metricBowenSpanSum T f Set.univ 1 δ n) :=
          expGrowthSup_monotone fun n ↦ by simpa [mul_comm] using hpart n
      _ ≤ (η : EReal) + expGrowthSup (metricBowenSpanSum T f Set.univ 1 δ) := by
          have hmul := expGrowthSup_mul_le (u := fun n : ℕ ↦ ENNReal.ofReal (Real.exp (η * n)))
            (v := metricBowenSpanSum T f Set.univ 1 δ)
          rw [expGrowthSup_ofReal_exp] at hmul
          exact hmul (Or.inl (EReal.coe_ne_bot η)) (Or.inl (EReal.coe_ne_top η))
      _ ≤ (⨆ (r : ℝ) (_ : 0 < r), expGrowthSup (metricBowenSpanSum T f Set.univ 1 r)) +
            (η : EReal) := by
          rw [add_comm]
          exact add_le_add_left (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦
            expGrowthSup (metricBowenSpanSum T f Set.univ 1 r)) δ hδ) _

/-- The upper exponential growth rate of `metricBowenSepSum T f Set.univ 1 ε` converges along
`𝓝[>] 0` to `Dynamics.topologicalPressure T f Set.univ`. -/
theorem tendsto_expGrowthSup_metricBowenSepSum_eq_topologicalPressure (T : X → X) (f : C(X, ℝ)) :
    Tendsto (fun ε : ℝ ↦ expGrowthSup (metricBowenSepSum T f Set.univ 1 ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (topologicalPressure T f Set.univ)) := by
  have hsSup : (⨆ (ε : ℝ) (_ : 0 < ε), expGrowthSup (metricBowenSepSum T f Set.univ 1 ε)) =
      sSup ((fun ε : ℝ ↦ expGrowthSup (metricBowenSepSum T f Set.univ 1 ε)) '' Set.Ioi 0) := by
    simpa only [Set.mem_Ioi] using
      (sSup_image (f := fun ε : ℝ ↦ expGrowthSup (metricBowenSepSum T f Set.univ 1 ε))
        (s := Set.Ioi (0 : ℝ))).symm
  rw [topologicalPressure_eq_iSup_metricBowenSepSum T f, hsSup]
  exact AntitoneOn.tendsto_nhdsGT (fun _ _ _ _ h ↦
    expGrowthSup_monotone fun n ↦ metricBowenSepSum_antitone_eps T f Set.univ 1 n h)
    (OrderTop.bddAbove _)

/-- On a nonempty compact metric space, `topologicalPressure T f Set.univ ≠ ⊥`. -/
theorem topologicalPressure_univ_ne_bot [Nonempty X] (T : X → X) (f : C(X, ℝ)) :
    topologicalPressure T f Set.univ ≠ ⊥ := by
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_continuous f
  exact topologicalPressure_ne_bot_of_mapsTo Set.univ_nonempty (Set.mapsTo_univ T _)
    fun x _ ↦ hM x

/-- At every positive radius `ε > 0`, `expGrowthSup (metricBowenSepSum T f F s ε)` is bounded
above strictly below `⊤`. -/
theorem expGrowthSup_metricBowenSepSum_lt_top (T : X → X) (f : C(X, ℝ)) (F : Set X) (s : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    expGrowthSup (metricBowenSepSum T f F s ε) < ⊤ := by
  obtain ⟨N, hN_pos, hN⟩ := exists_card_base_isStrictBowenSeparated (T := T) (F := F) hε
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_continuous f
  let r : ℝ := Real.log (N : ℝ) + |s| * M
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hle_exp : ∀ n : ℕ, metricBowenSepSum T f F s ε n ≤
      ENNReal.ofReal (Real.exp (r * (n : ℝ))) := fun n ↦ by
    refine iSup₂_le fun u hu ↦ ?_
    have hterm : ∀ x ∈ u,
        ENNReal.ofReal (Real.exp (s * birkhoffSum T f n x)) ≤
          ENNReal.ofReal (Real.exp (|s| * ((n : ℝ) * M))) := fun x _ ↦ by
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hb : |birkhoffSum T f n x| ≤ (n : ℝ) * M := abs_birkhoffSum_le_mul T f hM n x
      calc s * birkhoffSum T f n x ≤ |s * birkhoffSum T f n x| := le_abs_self _
        _ = |s| * |birkhoffSum T f n x| := _root_.abs_mul s _
        _ ≤ |s| * ((n : ℝ) * M) := mul_le_mul_of_nonneg_left hb (abs_nonneg s)
    calc ∑ x ∈ u, ENNReal.ofReal (Real.exp (s * birkhoffSum T f n x))
        ≤ ∑ _x ∈ u, ENNReal.ofReal (Real.exp (|s| * ((n : ℝ) * M))) := Finset.sum_le_sum hterm
      _ = (u.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (|s| * ((n : ℝ) * M))) := by
          simp
      _ ≤ (N ^ n : ℝ≥0∞) * ENNReal.ofReal (Real.exp (|s| * ((n : ℝ) * M))) := by
          gcongr; exact_mod_cast hN n u hu
      _ = ENNReal.ofReal (Real.exp (r * (n : ℝ))) := by
          have hpow : ((N : ℝ≥0∞) ^ n) =
              ENNReal.ofReal (Real.exp (Real.log (N : ℝ) * (n : ℝ))) := by
            rw [mul_comm, Real.exp_natCast_mul, Real.exp_log hN_real_pos,
              ENNReal.ofReal_pow hN_real_pos.le, ENNReal.ofReal_natCast]
          rw [hpow, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          congr 2; dsimp [r]; ring
  exact (expGrowthSup_monotone hle_exp).trans_lt
    (by rw [expGrowthSup_ofReal_exp]; exact EReal.coe_lt_top r)

end BowenEquivCompact

/-! ### Binary full-shift separation witness -/

section BoolShiftWitness

attribute [local instance] oneSidedShiftMetricSpace

private lemma dist_bool_eq_one_of_zero_ne {x y : ℕ → Bool} (h0 : x 0 ≠ y 0) : dist x y = 1 := by
  have hne : x ≠ y := fun h ↦ h0 (congrFun h 0)
  have hfd : PiNat.firstDiff x y = 0 := by
    by_contra hpos
    exact h0 (PiNat.apply_eq_of_lt_firstDiff (Nat.pos_of_ne_zero hpos))
  rw [PiNat.dist_eq_of_ne hne, hfd, pow_zero]

/-- On the binary one-sided full shift `(ℕ → Bool, oneSidedShift)` with zero potential,
the singleton `{fun _ ↦ false}` fails `(2, 1 / 2)`-Bowen spanning, while `2 ^ n` distinct prefixes
form `(n, 1 / 2)`-separated sets, forcing `Real.log 2 ≤ topologicalPressure`. -/
theorem metricBowen_bool_shift_witness :
    ¬ IsClosedBowenSpanning (oneSidedShift (A := Bool)) Set.univ 2 (1 / 2) {fun _ ↦ false} ∧
      (∀ n : ℕ, 1 ≤ n →
        ((2 : ℝ≥0∞) ^ n ≤
          metricBowenSepSum (oneSidedShift (A := Bool)) (0 : C(ℕ → Bool, ℝ)) Set.univ 1
            (1 / 2) n)) ∧
      ((Real.log 2 : EReal) ≤
        topologicalPressure (oneSidedShift (A := Bool)) (0 : C(ℕ → Bool, ℝ)) Set.univ) := by
  have hnot : ¬ IsClosedBowenSpanning (oneSidedShift (A := Bool)) Set.univ 2 (1 / 2)
      {fun _ ↦ false} := by
    intro hsp
    obtain ⟨y, hy, hle⟩ := hsp (fun _ ↦ true) (mem_univ _)
    have hy_eq : y = fun _ ↦ false := Set.mem_singleton_iff.mp hy
    subst hy_eq
    have hd : dist (fun _ : ℕ ↦ true) (fun _ : ℕ ↦ false) ≤ 1 / 2 := by
      have h0 := (Finset.le_sup' (fun k : Fin 2 ↦ dist ((oneSidedShift (A := Bool))^[k.val]
        (fun _ ↦ true)) ((oneSidedShift (A := Bool))^[k.val] (fun _ ↦ false)))
        (Finset.mem_univ 0)).trans hle
      simpa [Fin.val_zero] using h0
    have h1 : dist (fun _ : ℕ ↦ true) (fun _ : ℕ ↦ false) = 1 :=
      dist_bool_eq_one_of_zero_ne (by decide)
    linarith
  have hsep_pow : ∀ n : ℕ, 1 ≤ n →
      ((2 : ℝ≥0∞) ^ n ≤
        metricBowenSepSum (oneSidedShift (A := Bool)) (0 : C(ℕ → Bool, ℝ)) Set.univ 1
          (1 / 2) n) := by
    intro n hn
    classical
    let embed : (Fin n → Bool) → (ℕ → Bool) := fun w k ↦ if hk : k < n then w ⟨k, hk⟩ else false
    have hinj : Function.Injective embed := fun w₁ w₂ h ↦ funext fun i ↦ by
      have hi := congrFun h i.val
      simpa [embed, i.isLt] using hi
    let E : Finset (ℕ → Bool) := (Finset.univ : Finset (Fin n → Bool)).image embed
    have hE_sep : IsStrictBowenSeparated (oneSidedShift (A := Bool)) Set.univ n (1 / 2) E := by
      refine ⟨Set.subset_univ _, fun x hx y hy hxy ↦ ?_⟩
      obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨w₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have hne_w : w₁ ≠ w₂ := fun heq ↦ hxy (congrArg embed heq)
      have hex_i : ∃ i : Fin n, w₁ i ≠ w₂ i := by
        by_contra! hsame
        exact hne_w (funext hsame)
      obtain ⟨i, hi_ne⟩ := hex_i
      have h0 : (oneSidedShift (A := Bool))^[i.val] (embed w₁) 0 ≠
          (oneSidedShift (A := Bool))^[i.val] (embed w₂) 0 := by
        simp [embed, oneSidedShift_iterate_apply, i.isLt, hi_ne]
      have hd1 : dist ((oneSidedShift (A := Bool))^[i.val] (embed w₁))
          ((oneSidedShift (A := Bool))^[i.val] (embed w₂)) = 1 := dist_bool_eq_one_of_zero_ne h0
      cases n with
      | zero => omega
      | succ m =>
        rw [bowenDist_succ, Finset.lt_sup'_iff]
        exact ⟨i, Finset.mem_univ _, by linarith⟩
    have hE_card : E.card = 2 ^ n := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have hsum := le_metricBowenSepSum_of_isStrictBowenSeparated
      (f := (0 : C(ℕ → Bool, ℝ))) (s := 1) hE_sep
    have hsum_val : ∑ x ∈ E, ENNReal.ofReal (Real.exp ((1 : ℝ) * birkhoffSum
        (oneSidedShift (A := Bool)) (0 : C(ℕ → Bool, ℝ)) n x)) = (2 : ℝ≥0∞) ^ n := by
      have hz : ∀ x : ℕ → Bool, birkhoffSum (oneSidedShift (A := Bool))
          (0 : C(ℕ → Bool, ℝ)) n x = 0 := fun x ↦ by
        change ∑ k ∈ Finset.range n, (0 : C(ℕ → Bool, ℝ)) ((oneSidedShift (A := Bool))^[k] x) = 0
        simp
      calc ∑ x ∈ E, ENNReal.ofReal (Real.exp ((1 : ℝ) * birkhoffSum
              (oneSidedShift (A := Bool)) (0 : C(ℕ → Bool, ℝ)) n x))
          = ∑ _x ∈ E, (1 : ℝ≥0∞) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [hz x, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
        _ = (2 : ℝ≥0∞) ^ n := by simp [hE_card]
    exact hsum_val ▸ hsum
  refine ⟨hnot, hsep_pow, ?_⟩
  have hpow_eq : (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ n) =
      fun n : ℕ ↦ ENNReal.ofReal (Real.exp (Real.log 2 * (n : ℝ))) := funext fun n ↦ by
    rw [mul_comm, Real.exp_natCast_mul, Real.exp_log (by norm_num), ENNReal.ofReal_pow
        (by norm_num)]
    norm_num
  have hlog : (Real.log 2 : EReal) ≤
      expGrowthSup (metricBowenSepSum (oneSidedShift (A := Bool)) (0 : C(ℕ → Bool, ℝ))
        Set.univ 1 (1 / 2)) := by
    calc (Real.log 2 : EReal)
        = expGrowthSup (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (Real.log 2 * (n : ℝ)))) :=
          (expGrowthSup_ofReal_exp _).symm
      _ = expGrowthSup (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ n) := by rw [hpow_eq]
      _ ≤ expGrowthSup (metricBowenSepSum (oneSidedShift (A := Bool)) (0 : C(ℕ → Bool, ℝ))
            Set.univ 1 (1 / 2)) :=
          expGrowthSup_eventually_monotone ((eventually_ge_atTop 1).mono fun n hn ↦ hsep_pow n hn)
  have hu_eq : (Pi.uniformSpace (fun _ : ℕ ↦ Bool)) =
      (oneSidedShiftMetricSpace Bool).toUniformSpace :=
    unique_uniformity_of_compact (t := Pi.topologicalSpace) rfl rfl
  have hP_eq : @topologicalPressure (ℕ → Bool) (Pi.uniformSpace (fun _ : ℕ ↦ Bool))
        (oneSidedShift (A := Bool)) (0 : C(ℕ → Bool, ℝ)) Set.univ =
      @topologicalPressure (ℕ → Bool) (oneSidedShiftMetricSpace Bool).toUniformSpace
        (oneSidedShift (A := Bool)) (0 : C(ℕ → Bool, ℝ)) Set.univ := by
    congr 1
  rw [hP_eq, topologicalPressure_eq_iSup_metricBowenSepSum (oneSidedShift (A := Bool))
    (0 : C(ℕ → Bool, ℝ))]
  exact hlog.trans (le_iSup₂ (f := fun (ε : ℝ) (_ : 0 < ε) ↦
    expGrowthSup (metricBowenSepSum (oneSidedShift (A := Bool)) (0 : C(ℕ → Bool, ℝ))
      Set.univ 1 ε)) (1 / 2) (by norm_num))

end BoolShiftWitness

end Dynamics
