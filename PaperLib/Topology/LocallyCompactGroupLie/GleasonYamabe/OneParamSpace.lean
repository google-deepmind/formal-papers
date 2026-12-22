/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.GleasonNorm

import Mathlib.Topology.Sequences

/-!
# One-Parameter Subgroups, Speed Norm, and Commutator-Product Estimates

Given a locally compact Hausdorff topological group `G` equipped with a `GleasonLength` `L`, this
module establishes metric completeness, diagonal compactness extraction, algebraic commutator and
Trotter subdivision estimates, the space `OneParamSubgroup L` with its Fekete speed norm
`‖X‖ = sup_{t > 0} L.len (X t) / t`, the local bi-Lipschitz bound, and first-order uniqueness.

## Main Results

- `TopologicalGroup.GleasonLength.exists_tendsto_of_cauchy`: right-Cauchy completeness in `L.len`.
- `TopologicalGroup.GleasonLength.exists_diag_subseq`: diagonal subsequence extraction for
  countably many compact-valued sequences.
- `TopologicalGroup.GleasonLength.len_trotter_subdiv_le`: quadratic Trotter subdivision bound.
- `TopologicalGroup.OneParamSubgroup`: continuous one-parameter subgroups `X : ℝ → G` associated to
  a Gleason length `L : GleasonLength G`.
- `TopologicalGroup.OneParamSubgroup.biLipschitz_lower`: local bi-Lipschitz lower bound between
  `‖X‖` and `L.len (X 1)`.
- `TopologicalGroup.OneParamSubgroup.eq_of_len_mul_inv_o_t`: first-order uniqueness at `t = 0`.
-/

@[expose] public section

open Filter Set TopologicalSpace Topology
open scoped Pointwise Topology

namespace TopologicalGroup

namespace GleasonLength

section MetricHelpers

variable {G : Type*} [Group G] [TopologicalSpace G] (L : GleasonLength G)

/-- A Gleason length vanishes only at the identity (in a `T2Space`). -/
theorem len_eq_zero_iff [T2Space G] {g : G} : L.len g = 0 ↔ g = 1 := by
  constructor
  · intro h0
    by_contra hne
    have hnhds : ({g}ᶜ : Set G) ∈ 𝓝 (1 : G) :=
      isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm hne)
    obtain ⟨δ, hδ, hball⟩ := L.tendsto_len_nhds_one _ hnhds
    exact hball g (by linarith) rfl
  · rintro rfl
    exact L.len_one

/-- Subadditivity of `L.len` along natural powers. -/
theorem len_pow_le (g : G) (n : ℕ) : L.len (g ^ n) ≤ (n : ℝ) * L.len g := by
  induction n with
  | zero => simp [L.len_one]
  | succ n ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (L.len_mul_le _ _).trans (add_le_add ih le_rfl)

/-- Subadditivity of `L.len` along integer powers. -/
theorem len_zpow_le (g : G) (z : ℤ) : L.len (g ^ z) ≤ (|z| : ℝ) * L.len g := by
  cases z with
  | ofNat n =>
      simpa [Int.ofNat_eq_natCast, zpow_natCast] using L.len_pow_le g n
  | negSucc n =>
      rw [zpow_negSucc, L.len_inv]
      have habs : (|(Int.negSucc n : ℤ)| : ℝ) = ((n + 1 : ℕ) : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.natAbs_negSucc]
        push_cast
        rfl
      rw [habs]
      exact L.len_pow_le g (n + 1)

/-- Reverse triangle inequality for `L.len`. -/
theorem abs_len_sub_le (g h : G) : |L.len g - L.len h| ≤ L.len (g * h⁻¹) := by
  rw [abs_le]
  constructor
  · have h1 : L.len h ≤ L.len (h * g⁻¹) + L.len g := by
      simpa using L.len_mul_le (h * g⁻¹) g
    have h2 : L.len (h * g⁻¹) = L.len (g * h⁻¹) := by
      rw [← L.len_inv (h * g⁻¹), mul_inv_rev, inv_inv]
    linarith
  · have h1 : L.len g ≤ L.len (g * h⁻¹) + L.len h := by
      simpa using L.len_mul_le (g * h⁻¹) h
    linarith

/-- Right-invariant characterization of convergence in `G` via `L.len`. -/
theorem tendsto_iff [IsTopologicalGroup G] {ι : Type*} {f : Filter ι} {x : ι → G} {a : G} :
    Tendsto x f (𝓝 a) ↔ Tendsto (fun i ↦ L.len (x i * a⁻¹)) f (𝓝 0) := by
  constructor
  · intro hx
    have hmul : Tendsto (fun i ↦ x i * a⁻¹) f (𝓝 (a * a⁻¹)) := hx.mul_const a⁻¹
    rw [mul_inv_cancel] at hmul
    simpa [Function.comp_def, L.len_one] using (L.continuous_len.tendsto 1).comp hmul
  · intro hlen
    have h1 : Tendsto (fun i ↦ x i * a⁻¹) f (𝓝 (1 : G)) := by
      rw [tendsto_nhds]
      intro U hU h1U
      obtain ⟨δ, hδ, hball⟩ := L.tendsto_len_nhds_one U (hU.mem_nhds h1U)
      rw [Metric.tendsto_nhds] at hlen
      filter_upwards [hlen δ hδ] with i hi
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (L.len_nonneg _)] at hi
      exact hball _ hi
    have hmul : Tendsto (fun i ↦ (x i * a⁻¹) * a) f (𝓝 (1 * a)) := h1.mul_const a
    simpa using hmul

include L in
/-- A group with a Gleason length is first-countable. -/
theorem firstCountableTopology [IsTopologicalGroup G] : FirstCountableTopology G := by
  refine ⟨fun a ↦ ?_⟩
  have hbasis :
      (𝓝 a).HasAntitoneBasis (fun n : ℕ ↦ {x : G | L.len (x * a⁻¹) < 1 / ((n : ℝ) + 1)}) := by
    refine ⟨⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨n, _, hn⟩ ↦ ?_⟩⟩, fun m n hmn x hx ↦ ?_⟩
    · have hmap := (Homeomorph.mulRight a).map_nhds_eq (1 : G)
      simp only [Homeomorph.coe_mulRight, one_mul] at hmap
      have h1U : (fun g ↦ g * a) ⁻¹' U ∈ 𝓝 (1 : G) := by
        rw [← hmap] at hU
        exact hU
      obtain ⟨δ, hδ, hball⟩ := L.tendsto_len_nhds_one _ h1U
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      refine ⟨n, trivial, fun x hx ↦ ?_⟩
      have hmem : x * a⁻¹ ∈ (fun g ↦ g * a) ⁻¹' U := hball _ (lt_trans hx hn)
      simpa using hmem
    · have hopen : IsOpen {x : G | L.len (x * a⁻¹) < 1 / ((n : ℝ) + 1)} :=
        isOpen_lt (L.continuous_len.comp (continuous_id.mul continuous_const)) continuous_const
      have hmem : a ∈ {x : G | L.len (x * a⁻¹) < 1 / ((n : ℝ) + 1)} := by
        change L.len (a * a⁻¹) < 1 / ((n : ℝ) + 1)
        rw [mul_inv_cancel, L.len_one]
        positivity
      exact Filter.mem_of_superset (hopen.mem_nhds hmem) hn
    · have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
      exact lt_of_lt_of_le hx hle
  exact hbasis.isCountablyGenerated

include L in
/-- Compact subsets of a group with a Gleason length are sequentially compact. -/
theorem isSeqCompact_of_isCompact [IsTopologicalGroup G] {K : Set G} (hK : IsCompact K) :
    IsSeqCompact K := by
  let _ : FirstCountableTopology G := L.firstCountableTopology
  exact hK.isSeqCompact

/-- Every locally compact group with a Gleason length has a compact closed `L.len`-ball of positive
radius at most `L.r₀`. -/
theorem exists_compact_closedBall [LocallyCompactSpace G] :
    ∃ r > 0, r ≤ L.r₀ ∧ IsCompact {g : G | L.len g ≤ r} := by
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨δ, hδ, hball⟩ := L.tendsto_len_nhds_one K hK_nhds
  refine ⟨min (δ / 2) L.r₀, lt_min (by positivity) L.hr₀_pos, min_le_right _ _, ?_⟩
  refine hK_comp.of_isClosed_subset
    (isClosed_le L.continuous_len continuous_const) fun g hg ↦ hball g ?_
  have hle : L.len g ≤ δ / 2 := le_trans hg (min_le_left _ _)
  linarith

/-- Right-Cauchy completeness: every sequence in `G` that is right-Cauchy in `L.len` converges. -/
theorem exists_tendsto_of_cauchy [IsTopologicalGroup G] [LocallyCompactSpace G] {x : ℕ → G}
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, L.len (x m * (x n)⁻¹) < ε) :
    ∃ a : G, Tendsto x atTop (𝓝 a) := by
  obtain ⟨r, hr_pos, _, hr_comp⟩ := L.exists_compact_closedBall
  obtain ⟨N₀, hN₀⟩ := hcauchy r hr_pos
  let K : Set G := (fun g ↦ g * x N₀) '' {g : G | L.len g ≤ r}
  have hK_comp : IsCompact K := hr_comp.image (continuous_id.mul continuous_const)
  have hxK : ∀ k : ℕ, x (k + N₀) ∈ K := fun k ↦ by
    refine ⟨x (k + N₀) * (x N₀)⁻¹, ?_, by group⟩
    exact (hN₀ (k + N₀) (Nat.le_add_left N₀ k) N₀ le_rfl).le
  obtain ⟨a, _, φ, hφ_mono, hφ_tend⟩ := L.isSeqCompact_of_isCompact hK_comp hxK
  refine ⟨a, (L.tendsto_iff).mpr ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hcauchy (ε / 2) (by positivity)
  have hφ_len : Tendsto (fun k ↦ L.len (x (φ k + N₀) * a⁻¹)) atTop (𝓝 0) :=
    (L.tendsto_iff).mp hφ_tend
  rw [Metric.tendsto_nhds] at hφ_len
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hφ_len (ε / 2) (by positivity))
  refine Filter.eventually_atTop.mpr ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (L.len_nonneg _)]
  set k := max K₁ N₁
  have hk1 : K₁ ≤ k := le_max_left _ _
  have hφ_ge : N₁ ≤ φ k + N₀ := le_trans (le_max_right K₁ N₁)
    (le_trans (hφ_mono.id_le k) (Nat.le_add_right _ _))
  have hstep1 : L.len (x n * (x (φ k + N₀))⁻¹) < ε / 2 :=
    hN₁ n (le_trans (le_max_right N₀ N₁) hn) (φ k + N₀) hφ_ge
  have hstep2 : L.len (x (φ k + N₀) * a⁻¹) < ε / 2 := by
    have h := hK₁ k hk1
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (L.len_nonneg _)] at h
  have hmul : x n * a⁻¹ = (x n * (x (φ k + N₀))⁻¹) * (x (φ k + N₀) * a⁻¹) := by group
  rw [hmul]
  exact lt_of_le_of_lt (L.len_mul_le _ _) (by linarith)

/-- Conjugation amplification factor `1 + L.C₀ * L.r₀`. -/
def conjConst : ℝ := 1 + L.C₀ * L.r₀

theorem one_le_conjConst : 1 ≤ L.conjConst := by
  unfold conjConst
  have := mul_nonneg L.hC₀_nonneg L.hr₀_pos.le
  linarith

theorem conjConst_pos : 0 < L.conjConst :=
  lt_of_lt_of_le zero_lt_one L.one_le_conjConst

/-- Small-element conjugation bound from the quadratic commutator estimate. -/
theorem len_conj_le {a b : G} (ha : L.len a ≤ L.r₀) (hb : L.len b ≤ L.r₀) :
    L.len (a * b * a⁻¹) ≤ L.conjConst * L.len b := by
  have hrew : a * b * a⁻¹ = (a * b * a⁻¹ * b⁻¹) * b := by group
  rw [hrew]
  calc L.len ((a * b * a⁻¹ * b⁻¹) * b)
      ≤ L.len (a * b * a⁻¹ * b⁻¹) + L.len b := L.len_mul_le _ _
    _ ≤ L.C₀ * L.len a * L.len b + L.len b := add_le_add (L.commutator_le a b ha hb) le_rfl
    _ ≤ L.C₀ * L.r₀ * L.len b + L.len b := by
        have h1 : L.C₀ * L.len a ≤ L.C₀ * L.r₀ := mul_le_mul_of_nonneg_left ha L.hC₀_nonneg
        nlinarith [L.len_nonneg b]
    _ = L.conjConst * L.len b := by unfold conjConst; ring

/-- Small-radius threshold guaranteeing that iterated commutators and Trotter products stay inside
the escape ball of radius `L.r₀`. -/
noncomputable def bchRadius : ℝ := min (L.r₀ / 2) (1 / (L.conjConst * L.C₀ + 1))

theorem bchRadius_pos : 0 < L.bchRadius := by
  unfold bchRadius
  have h1 : 0 < L.r₀ / 2 := half_pos L.hr₀_pos
  have h2 : 0 < L.conjConst * L.C₀ + 1 := by
    have := mul_nonneg L.conjConst_pos.le L.hC₀_nonneg
    linarith
  exact lt_min h1 (one_div_pos.mpr h2)

theorem bchRadius_le_half_r₀ : L.bchRadius ≤ L.r₀ / 2 := min_le_left _ _

theorem bchRadius_le_r₀ : L.bchRadius ≤ L.r₀ :=
  le_trans L.bchRadius_le_half_r₀ (half_le_self L.hr₀_pos.le)

theorem conjConst_mul_C₀_mul_bchRadius_le_one : L.conjConst * L.C₀ * L.bchRadius ≤ 1 := by
  have hpos : 0 < L.conjConst * L.C₀ + 1 := by
    have := mul_nonneg L.conjConst_pos.le L.hC₀_nonneg
    linarith
  have hle : L.bchRadius ≤ 1 / (L.conjConst * L.C₀ + 1) := min_le_right _ _
  calc L.conjConst * L.C₀ * L.bchRadius
      ≤ L.conjConst * L.C₀ * (1 / (L.conjConst * L.C₀ + 1)) :=
        mul_le_mul_of_nonneg_left hle (mul_nonneg L.conjConst_pos.le L.hC₀_nonneg)
    _ ≤ (L.conjConst * L.C₀ + 1) * (1 / (L.conjConst * L.C₀ + 1)) := by
        gcongr; linarith
    _ = 1 := mul_one_div_cancel hpos.ne'

/-- Exact commutator-product error bound:
`L.len ((a * b)^n * (b^n)⁻¹ * (a^n)⁻¹) ≤ conjConst * C₀ * (n * len a) * (n * len b)`. -/
theorem len_mul_pow_mul_inv_pow_le {a b : G} {n : ℕ}
    (ha : (n : ℝ) * L.len a ≤ L.bchRadius) (hb : (n : ℝ) * L.len b ≤ L.bchRadius) :
    L.len ((a * b) ^ n * (b ^ n)⁻¹ * (a ^ n)⁻¹) ≤
      L.conjConst * L.C₀ * ((n : ℝ) * L.len a) * ((n : ℝ) * L.len b) := by
  have hind : ∀ k ≤ n,
      L.len ((a * b) ^ k * (b ^ k)⁻¹ * (a ^ k)⁻¹) ≤
        L.conjConst * L.C₀ * ((k : ℝ) * L.len a) * ((n : ℝ) * L.len b) := by
    intro k hk
    induction k with
    | zero => simp [L.len_one]
    | succ k ih =>
        have hk_le : k ≤ n := Nat.le_of_succ_le hk
        have hstep := ih hk_le
        have hid : (a * b) ^ (k + 1) * (b ^ (k + 1))⁻¹ * (a ^ (k + 1))⁻¹ =
            ((a * b) ^ k * (b ^ k)⁻¹ * (a ^ k)⁻¹) *
              (a ^ k * (b ^ k * a * (b ^ k)⁻¹ * a⁻¹) * (a ^ k)⁻¹) := by
          rw [pow_succ (a * b) k, pow_succ b k, pow_succ a k]
          group
        have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
        have h1n : (1 : ℝ) ≤ (n : ℝ) := by
          have : 1 ≤ n := Nat.one_le_of_lt hk
          exact_mod_cast this
        have hak_le : L.len (a ^ k) ≤ L.r₀ :=
          (L.len_pow_le a k).trans <|
            (mul_le_mul_of_nonneg_right hkn (L.len_nonneg a)).trans (ha.trans L.bchRadius_le_r₀)
        have hbk_le : L.len (b ^ k) ≤ L.bchRadius :=
          (L.len_pow_le b k).trans <|
            (mul_le_mul_of_nonneg_right hkn (L.len_nonneg b)).trans hb
        have ha1_le : L.len a ≤ L.bchRadius := by
          calc L.len a = 1 * L.len a := (one_mul _).symm
            _ ≤ (n : ℝ) * L.len a := mul_le_mul_of_nonneg_right h1n (L.len_nonneg a)
            _ ≤ L.bchRadius := ha
        have hcomm : L.len (b ^ k * a * (b ^ k)⁻¹ * a⁻¹) ≤
            L.C₀ * L.len (b ^ k) * L.len a :=
          L.commutator_le (b ^ k) a (hbk_le.trans L.bchRadius_le_r₀)
            (ha1_le.trans L.bchRadius_le_r₀)
        have hcomm_r₀ : L.len (b ^ k * a * (b ^ k)⁻¹ * a⁻¹) ≤ L.r₀ := by
          calc L.len (b ^ k * a * (b ^ k)⁻¹ * a⁻¹)
              ≤ L.C₀ * L.len (b ^ k) * L.len a := hcomm
            _ ≤ L.C₀ * L.bchRadius * L.bchRadius := by
                have h1 : L.C₀ * L.len (b ^ k) ≤ L.C₀ * L.bchRadius :=
                  mul_le_mul_of_nonneg_left hbk_le L.hC₀_nonneg
                exact mul_le_mul h1 ha1_le (L.len_nonneg a)
                  (mul_nonneg L.hC₀_nonneg L.bchRadius_pos.le)
            _ = (1 * L.C₀ * L.bchRadius) * L.bchRadius := by ring
            _ ≤ (L.conjConst * L.C₀ * L.bchRadius) * L.bchRadius := by
                have h1 : 1 * L.C₀ * L.bchRadius ≤ L.conjConst * L.C₀ * L.bchRadius := by
                  have hnn : 0 ≤ L.C₀ * L.bchRadius := mul_nonneg L.hC₀_nonneg L.bchRadius_pos.le
                  nlinarith [L.one_le_conjConst]
                exact mul_le_mul_of_nonneg_right h1 L.bchRadius_pos.le
            _ ≤ 1 * L.bchRadius :=
                mul_le_mul_of_nonneg_right L.conjConst_mul_C₀_mul_bchRadius_le_one
                  L.bchRadius_pos.le
            _ ≤ L.r₀ := by rw [one_mul]; exact L.bchRadius_le_r₀
        have hterm : L.len (a ^ k * (b ^ k * a * (b ^ k)⁻¹ * a⁻¹) * (a ^ k)⁻¹) ≤
            L.conjConst * L.C₀ * L.len a * ((n : ℝ) * L.len b) := by
          calc L.len (a ^ k * (b ^ k * a * (b ^ k)⁻¹ * a⁻¹) * (a ^ k)⁻¹)
              ≤ L.conjConst * L.len (b ^ k * a * (b ^ k)⁻¹ * a⁻¹) :=
                L.len_conj_le hak_le hcomm_r₀
            _ ≤ L.conjConst * (L.C₀ * L.len (b ^ k) * L.len a) :=
                mul_le_mul_of_nonneg_left hcomm L.conjConst_pos.le
            _ ≤ L.conjConst * (L.C₀ * ((n : ℝ) * L.len b) * L.len a) := by
                have hbk_n : L.len (b ^ k) ≤ (n : ℝ) * L.len b :=
                  (L.len_pow_le b k).trans (mul_le_mul_of_nonneg_right hkn (L.len_nonneg b))
                have h1 := mul_le_mul_of_nonneg_left hbk_n L.hC₀_nonneg
                have h2 := mul_le_mul_of_nonneg_right h1 (L.len_nonneg a)
                exact mul_le_mul_of_nonneg_left h2 L.conjConst_pos.le
            _ = L.conjConst * L.C₀ * L.len a * ((n : ℝ) * L.len b) := by ring
        rw [hid]
        calc L.len (((a * b) ^ k * (b ^ k)⁻¹ * (a ^ k)⁻¹) *
                (a ^ k * (b ^ k * a * (b ^ k)⁻¹ * a⁻¹) * (a ^ k)⁻¹))
            ≤ L.len ((a * b) ^ k * (b ^ k)⁻¹ * (a ^ k)⁻¹) +
                L.len (a ^ k * (b ^ k * a * (b ^ k)⁻¹ * a⁻¹) * (a ^ k)⁻¹) := L.len_mul_le _ _
          _ ≤ L.conjConst * L.C₀ * ((k : ℝ) * L.len a) * ((n : ℝ) * L.len b) +
                L.conjConst * L.C₀ * L.len a * ((n : ℝ) * L.len b) := add_le_add hstep hterm
          _ = L.conjConst * L.C₀ * (((k + 1 : ℕ) : ℝ) * L.len a) * ((n : ℝ) * L.len b) := by
                push_cast; ring
  exact hind n le_rfl

/-- Power-comparison bound: `L.len (v^n * (u^n)⁻¹) ≤ conjConst * n * L.len (v * u⁻¹)` whenever
`n * len v ≤ r₀` and `len (v * u⁻¹) ≤ r₀`. -/
theorem len_pow_mul_inv_pow_le {v u : G} {n : ℕ}
    (hv : (n : ℝ) * L.len v ≤ L.r₀) (hvu : L.len (v * u⁻¹) ≤ L.r₀) :
    L.len (v ^ n * (u ^ n)⁻¹) ≤ L.conjConst * (n : ℝ) * L.len (v * u⁻¹) := by
  have hind : ∀ k ≤ n, L.len (v ^ k * (u ^ k)⁻¹) ≤ L.conjConst * (k : ℝ) * L.len (v * u⁻¹) := by
    intro k hk
    induction k with
    | zero => simp [L.len_one]
    | succ k ih =>
        have hk_le : k ≤ n := Nat.le_of_succ_le hk
        have hstep := ih hk_le
        have hid : v ^ (k + 1) * (u ^ (k + 1))⁻¹ =
            (v ^ k * (v * u⁻¹) * (v ^ k)⁻¹) * (v ^ k * (u ^ k)⁻¹) := by
          rw [pow_succ v k, pow_succ u k]
          group
        have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
        have hvk_le : L.len (v ^ k) ≤ L.r₀ :=
          (L.len_pow_le v k).trans <|
            (mul_le_mul_of_nonneg_right hkn (L.len_nonneg v)).trans hv
        rw [hid]
        calc L.len ((v ^ k * (v * u⁻¹) * (v ^ k)⁻¹) * (v ^ k * (u ^ k)⁻¹))
            ≤ L.len (v ^ k * (v * u⁻¹) * (v ^ k)⁻¹) + L.len (v ^ k * (u ^ k)⁻¹) :=
              L.len_mul_le _ _
          _ ≤ L.conjConst * L.len (v * u⁻¹) + L.conjConst * (k : ℝ) * L.len (v * u⁻¹) :=
              add_le_add (L.len_conj_le hvk_le hvu) hstep
          _ = L.conjConst * ((k + 1 : ℕ) : ℝ) * L.len (v * u⁻¹) := by push_cast; ring
  exact hind n le_rfl

/-- Combined Trotter subdivision error bound:
`L.len ((a * b)^(m * n) * ((a^m * b^m)^n)⁻¹) ≤ conjConst^2 * C₀ * n * (m * len a) * (m * len b)`. -/
theorem len_trotter_subdiv_le {a b : G} {m n : ℕ}
    (ha : ((m * n : ℕ) : ℝ) * L.len a ≤ L.bchRadius)
    (hb : ((m * n : ℕ) : ℝ) * L.len b ≤ L.bchRadius) :
    L.len ((a * b) ^ (m * n) * ((a ^ m * b ^ m) ^ n)⁻¹) ≤
      L.conjConst ^ 2 * L.C₀ * (n : ℝ) * ((m : ℝ) * L.len a) * ((m : ℝ) * L.len b) := by
  by_cases hn0 : n = 0
  · subst hn0; simp [L.len_one]
  · have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ n := Nat.pos_of_ne_zero hn0
      exact_mod_cast this
    have ha_m : (m : ℝ) * L.len a ≤ L.bchRadius := by
      have h1 : (m : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
        rw [Nat.cast_mul]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      exact (mul_le_mul_of_nonneg_right h1 (L.len_nonneg a)).trans ha
    have hb_m : (m : ℝ) * L.len b ≤ L.bchRadius := by
      have h1 : (m : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
        rw [Nat.cast_mul]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      exact (mul_le_mul_of_nonneg_right h1 (L.len_nonneg b)).trans hb
    set v : G := (a * b) ^ m
    set u : G := a ^ m * b ^ m
    have hv_len : (n : ℝ) * L.len v ≤ L.r₀ := by
      have hvm : L.len v ≤ (m : ℝ) * (L.len a + L.len b) :=
        (L.len_pow_le (a * b) m).trans
          (mul_le_mul_of_nonneg_left (L.len_mul_le a b) (Nat.cast_nonneg m))
      calc (n : ℝ) * L.len v
          ≤ (n : ℝ) * ((m : ℝ) * (L.len a + L.len b)) :=
            mul_le_mul_of_nonneg_left hvm (Nat.cast_nonneg n)
        _ = ((m * n : ℕ) : ℝ) * L.len a + ((m * n : ℕ) : ℝ) * L.len b := by
            rw [Nat.cast_mul]; ring
        _ ≤ L.bchRadius + L.bchRadius := add_le_add ha hb
        _ ≤ L.r₀ := by linarith [L.bchRadius_le_half_r₀]
    have hvu_eq : v * u⁻¹ = (a * b) ^ m * (b ^ m)⁻¹ * (a ^ m)⁻¹ := by
      simp only [v, u]; group
    have hvu_bound : L.len (v * u⁻¹) ≤
        L.conjConst * L.C₀ * ((m : ℝ) * L.len a) * ((m : ℝ) * L.len b) := by
      rw [hvu_eq]
      exact L.len_mul_pow_mul_inv_pow_le ha_m hb_m
    have hvu_r₀ : L.len (v * u⁻¹) ≤ L.r₀ := by
      calc L.len (v * u⁻¹)
          ≤ L.conjConst * L.C₀ * ((m : ℝ) * L.len a) * ((m : ℝ) * L.len b) := hvu_bound
        _ ≤ L.conjConst * L.C₀ * L.bchRadius * L.bchRadius := by
            have h1 : L.conjConst * L.C₀ * ((m : ℝ) * L.len a) ≤
                L.conjConst * L.C₀ * L.bchRadius :=
              mul_le_mul_of_nonneg_left ha_m (mul_nonneg L.conjConst_pos.le L.hC₀_nonneg)
            exact mul_le_mul h1 hb_m (mul_nonneg (Nat.cast_nonneg m) (L.len_nonneg b))
              (mul_nonneg (mul_nonneg L.conjConst_pos.le L.hC₀_nonneg) L.bchRadius_pos.le)
        _ ≤ 1 * L.bchRadius :=
            mul_le_mul_of_nonneg_right L.conjConst_mul_C₀_mul_bchRadius_le_one L.bchRadius_pos.le
        _ ≤ L.r₀ := by rw [one_mul]; exact L.bchRadius_le_r₀
    have hcomp := L.len_pow_mul_inv_pow_le hv_len hvu_r₀
    rw [show v ^ n = (a * b) ^ (m * n) by simp only [v, pow_mul]] at hcomp
    calc L.len ((a * b) ^ (m * n) * ((a ^ m * b ^ m) ^ n)⁻¹)
        ≤ L.conjConst * (n : ℝ) * L.len (v * u⁻¹) := hcomp
      _ ≤ L.conjConst * (n : ℝ) *
            (L.conjConst * L.C₀ * ((m : ℝ) * L.len a) * ((m : ℝ) * L.len b)) :=
          mul_le_mul_of_nonneg_left hvu_bound (mul_nonneg L.conjConst_pos.le (Nat.cast_nonneg n))
      _ = L.conjConst ^ 2 * L.C₀ * (n : ℝ) * ((m : ℝ) * L.len a) * ((m : ℝ) * L.len b) := by ring

/-- Quadratic Baker–Campbell–Hausdorff constant `conjConst^2 * C₀`. -/
def bchConst : ℝ := L.conjConst ^ 2 * L.C₀

theorem bchConst_def : L.bchConst = L.conjConst ^ 2 * L.C₀ := rfl

theorem bchConst_nonneg : 0 ≤ L.bchConst := by
  rw [bchConst_def]
  exact mul_nonneg (sq_nonneg _) L.hC₀_nonneg

include L in
/-- Diagonal extraction for countably many compact-valued sequences in a group with a Gleason
length. -/
theorem exists_diag_subseq [IsTopologicalGroup G] {f : ℕ → ℕ → G} {K : ℕ → Set G}
    (hK : ∀ m : ℕ, IsCompact (K m)) (hf : ∀ m n : ℕ, f m n ∈ K m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, ∃ a ∈ K m, Tendsto (fun n ↦ f m (φ n)) atTop (𝓝 a) := by
  have hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ),
      ∃ η : ℕ → ℕ, StrictMono η ∧ ∃ a ∈ K m, Tendsto (fun n ↦ f m (ψ (η n))) atTop (𝓝 a) := by
    intro m ψ
    obtain ⟨a, haK, η, hη_mono, hη_tend⟩ := L.isSeqCompact_of_isCompact (hK m) fun n ↦ hf m (ψ n)
    exact ⟨η, hη_mono, a, haK, hη_tend⟩
  let nextSubseq (m : ℕ) (ψ : ℕ → ℕ) : {η : ℕ → ℕ // StrictMono η} :=
    ⟨(hstep m ψ).choose, (hstep m ψ).choose_spec.1⟩
  let chain : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := fun m ↦
    Nat.rec ⟨(nextSubseq 0 id).val, (nextSubseq 0 id).property⟩
      (fun k prev ↦ ⟨prev.val ∘ (nextSubseq (k + 1) prev.val).val,
        prev.property.comp (nextSubseq (k + 1) prev.val).property⟩) m
  have hchain_conv : ∀ m : ℕ, ∃ a ∈ K m, Tendsto (fun n ↦ f m ((chain m).val n)) atTop (𝓝 a) := by
    intro m
    cases m with
    | zero => exact (hstep 0 id).choose_spec.2
    | succ k => exact (hstep (k + 1) (chain k).val).choose_spec.2
  have hchain_factor : ∀ (m k : ℕ), ∃ η : ℕ → ℕ, StrictMono η ∧
      (chain (m + k)).val = (chain m).val ∘ η := by
    intro m k
    induction k with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ k ih =>
        obtain ⟨η, hη_mono, hη_eq⟩ := ih
        refine ⟨η ∘ (nextSubseq (m + k + 1) (chain (m + k)).val).val,
          hη_mono.comp (nextSubseq (m + k + 1) (chain (m + k)).val).property, ?_⟩
        change (chain (m + k)).val ∘ (nextSubseq (m + k + 1) (chain (m + k)).val).val = _
        rw [hη_eq]
        rfl
  let φ : ℕ → ℕ := fun n ↦ (chain n).val n
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    obtain ⟨η, hη_mono, hη_eq⟩ := hchain_factor n 1
    change (chain n).val n < (chain (n + 1)).val (n + 1)
    rw [hη_eq, Function.comp_apply]
    exact (chain n).property (lt_of_lt_of_le (Nat.lt_succ_self n) (hη_mono.id_le (n + 1)))
  refine ⟨φ, hφ_mono, fun m ↦ ?_⟩
  obtain ⟨a, haK, ha_tend⟩ := hchain_conv m
  refine ⟨a, haK, ?_⟩
  let idx : ℕ → ℕ := fun n ↦ if h : m ≤ n then (hchain_factor m (n - m)).choose n else n
  have hidx_ge : ∀ n : ℕ, n ≤ idx n := fun n ↦ by
    dsimp only [idx]
    split_ifs with h
    · exact (hchain_factor m (n - m)).choose_spec.1.id_le n
    · exact le_rfl
  have hidx_top : Tendsto idx atTop atTop := tendsto_atTop_mono hidx_ge tendsto_id
  have hcomp := ha_tend.comp hidx_top
  refine hcomp.congr' ?_
  refine Filter.eventually_atTop.mpr ⟨m, fun n hn ↦ ?_⟩
  dsimp only [Function.comp_apply, idx, φ]
  rw [dite_eq_left hn]
  have heq := congrFun (hchain_factor m (n - m)).choose_spec.2 n
  rw [Function.comp_apply] at heq
  rw [← heq]
  congr 1
  exact congrArg (fun k ↦ (chain k).val n) (Nat.add_sub_of_le hn)

end MetricHelpers

end GleasonLength

/-- A continuous one-parameter subgroup `X : ℝ → G` of a topological group `G` equipped with a
Gleason length `L`. Parameterizing by `L` equips `OneParamSubgroup L` with canonical normed-space
and finite-dimensionality instances. -/
structure OneParamSubgroup {G : Type*} [Group G] [TopologicalSpace G] (L : GleasonLength G) where
  /-- Underlying continuous homomorphism `ℝ → G`. -/
  toFun : ℝ → G
  map_add' : ∀ s t : ℝ, toFun (s + t) = toFun s * toFun t
  continuous_toFun : Continuous toFun

namespace OneParamSubgroup

section Basic

variable {G : Type*} [Group G] [TopologicalSpace G] {L : GleasonLength G}

instance : CoeFun (OneParamSubgroup L) (fun _ ↦ ℝ → G) := ⟨OneParamSubgroup.toFun⟩

@[ext]
theorem ext {X Y : OneParamSubgroup L} (h : ∀ t : ℝ, X t = Y t) : X = Y := by
  cases X; cases Y
  congr
  exact funext h

@[simp]
theorem coe_mk (f : ℝ → G) (hm : ∀ s t, f (s + t) = f s * f t) (hc : Continuous f) :
    ((⟨f, hm, hc⟩ : OneParamSubgroup L) : ℝ → G) = f := rfl

theorem map_add (X : OneParamSubgroup L) (s t : ℝ) : X (s + t) = X s * X t := X.map_add' s t

@[simp]
theorem map_zero (X : OneParamSubgroup L) : X 0 = 1 := by
  have h := X.map_add 0 0
  rw [add_zero] at h
  exact mul_left_cancel (a := X 0) (by simpa using h.symm)

@[simp]
theorem map_neg (X : OneParamSubgroup L) (t : ℝ) : X (-t) = (X t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← X.map_add, neg_add_cancel, X.map_zero]

theorem map_sub (X : OneParamSubgroup L) (s t : ℝ) : X (s - t) = X s * (X t)⁻¹ := by
  rw [sub_eq_add_neg, X.map_add, X.map_neg]

theorem map_nsmul (X : OneParamSubgroup L) (n : ℕ) (t : ℝ) : X ((n : ℝ) * t) = X t ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, X.map_add, ih, pow_succ]

theorem map_zsmul (X : OneParamSubgroup L) (z : ℤ) (t : ℝ) : X ((z : ℝ) * t) = X t ^ z := by
  cases z with
  | ofNat n =>
      simpa [Int.ofNat_eq_natCast, zpow_natCast] using X.map_nsmul n t
  | negSucc n =>
      rw [zpow_negSucc, ← X.map_nsmul (n + 1) t, ← X.map_neg]
      congr 1
      push_cast
      ring

/-- The trivial one-parameter subgroup `t ↦ 1`. -/
def zero : OneParamSubgroup L where
  toFun := fun _ ↦ 1
  map_add' := fun _ _ ↦ by simp
  continuous_toFun := continuous_const

instance : Zero (OneParamSubgroup L) := ⟨OneParamSubgroup.zero⟩

@[simp]
theorem zero_apply (t : ℝ) : (0 : OneParamSubgroup L) t = 1 := rfl

/-- Negation `(-X) t = X (-t)`. -/
def neg (X : OneParamSubgroup L) : OneParamSubgroup L where
  toFun := fun t ↦ X (-t)
  map_add' := fun s t ↦ by rw [neg_add, X.map_add]
  continuous_toFun := X.continuous_toFun.comp continuous_neg

instance : Neg (OneParamSubgroup L) := ⟨OneParamSubgroup.neg⟩

@[simp]
theorem neg_apply (X : OneParamSubgroup L) (t : ℝ) : (-X) t = X (-t) := rfl

/-- Real scalar multiplication `(a • X) t = X (a * t)`. -/
def smul (a : ℝ) (X : OneParamSubgroup L) : OneParamSubgroup L where
  toFun := fun t ↦ X (a * t)
  map_add' := fun s t ↦ by rw [mul_add, X.map_add]
  continuous_toFun := X.continuous_toFun.comp (continuous_const.mul continuous_id)

instance : SMul ℝ (OneParamSubgroup L) := ⟨OneParamSubgroup.smul⟩

@[simp]
theorem smul_apply (a : ℝ) (X : OneParamSubgroup L) (t : ℝ) : (a • X) t = X (a * t) := rfl

/-- The Fekete speed norm `‖X‖ = sup_{t > 0} L.len (X t) / t`. -/
noncomputable def speedNorm (X : OneParamSubgroup L) : ℝ :=
  sSup {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = L.len (X t) / t}

noncomputable instance : Norm (OneParamSubgroup L) := ⟨OneParamSubgroup.speedNorm⟩

theorem norm_def (X : OneParamSubgroup L) :
    ‖X‖ = sSup {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = L.len (X t) / t} := rfl

/-- Every continuous one-parameter subgroup has bounded speed quotients `L.len (X t) / t`. -/
theorem bddAbove_speedSet (X : OneParamSubgroup L) :
    BddAbove {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = L.len (X t) / t} := by
  have hcont0 : ContinuousAt (fun t ↦ L.len (X t)) 0 :=
    (L.continuous_len.comp X.continuous_toFun).continuousAt
  rw [ContinuousAt, Metric.tendsto_nhds_nhds] at hcont0
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont0 L.r₀ L.hr₀_pos
  have hsmall : ∀ s : ℝ, 0 ≤ s → s < δ → L.len (X s) ≤ L.r₀ := fun s hs0 hsδ ↦ by
    have h := hδ (x := s) (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hs0])
    rw [Real.dist_eq, X.map_zero, L.len_one, sub_zero, abs_of_nonneg (L.len_nonneg _)] at h
    exact h.le
  refine ⟨max (4 * L.r₀ / δ) (4 * L.r₀ / (L.c₀ * δ)), ?_⟩
  rintro r ⟨t, ht_pos, rfl⟩
  by_cases htd : δ / 2 ≤ t
  · set q : ℕ := Nat.floor (t / (δ / 2))
    have hq_ge1 : 1 ≤ q := Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr htd)
    have hq_le : (q : ℝ) ≤ t / (δ / 2) := Nat.floor_le (by positivity)
    set rem : ℝ := t - (q : ℝ) * (δ / 2)
    have hrem_nn : 0 ≤ rem := by
      have hmul := mul_le_mul_of_nonneg_right hq_le (by positivity : (0 : ℝ) ≤ δ / 2)
      rw [div_mul_cancel₀ _ (by positivity)] at hmul
      simp only [rem]; linarith
    have hrem_lt : rem < δ / 2 := by
      have hlt : t / (δ / 2) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
      have hmul := mul_lt_mul_of_pos_right hlt (by positivity : (0 : ℝ) < δ / 2)
      rw [div_mul_cancel₀ _ (by positivity)] at hmul
      simp only [rem]; linarith
    have ht_eq : t = (q : ℝ) * (δ / 2) + rem := by ring
    have hlen_t : L.len (X t) ≤ ((q : ℝ) + 1) * L.r₀ := by
      rw [ht_eq, X.map_add, X.map_nsmul]
      calc L.len (X (δ / 2) ^ q * X rem)
          ≤ L.len (X (δ / 2) ^ q) + L.len (X rem) := L.len_mul_le _ _
        _ ≤ (q : ℝ) * L.len (X (δ / 2)) + L.len (X rem) :=
            add_le_add (L.len_pow_le _ q) le_rfl
        _ ≤ (q : ℝ) * L.r₀ + L.r₀ :=
            add_le_add (mul_le_mul_of_nonneg_left (hsmall (δ / 2) (by positivity) (by linarith))
              (Nat.cast_nonneg q)) (hsmall rem hrem_nn (by linarith))
        _ = ((q : ℝ) + 1) * L.r₀ := by ring
    have hq_plus : (q : ℝ) + 1 ≤ 2 * (t / (δ / 2)) := by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge1
      linarith
    have hbound : L.len (X t) / t ≤ 4 * L.r₀ / δ := by
      rw [div_le_iff₀ ht_pos]
      calc L.len (X t)
          ≤ ((q : ℝ) + 1) * L.r₀ := hlen_t
        _ ≤ (2 * (t / (δ / 2))) * L.r₀ := mul_le_mul_of_nonneg_right hq_plus L.hr₀_pos.le
        _ = 4 * L.r₀ / δ * t := by field_simp [hδ_pos.ne']; ring
    exact le_trans hbound (le_max_left _ _)
  · push Not at htd
    set n : ℕ := Nat.floor ((δ / 2) / t)
    have hn_ge1 : 1 ≤ n := Nat.floor_pos.mpr ((one_le_div ht_pos).mpr htd.le)
    have hn_le : (n : ℝ) ≤ (δ / 2) / t := Nat.floor_le (by positivity)
    have hpow : ∀ j ≤ n, L.len (X t ^ j) ≤ L.r₀ := fun j hj ↦ by
      rw [← X.map_nsmul]
      have hjt_lt : (j : ℝ) * t < δ := by
        have h1 : (j : ℝ) * t ≤ (n : ℝ) * t :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hj) ht_pos.le
        have h2 : (n : ℝ) * t ≤ δ / 2 := by
          have := mul_le_mul_of_nonneg_right hn_le ht_pos.le
          rwa [div_mul_cancel₀ _ ht_pos.ne'] at this
        linarith
      exact hsmall ((j : ℝ) * t) (mul_nonneg (Nat.cast_nonneg j) ht_pos.le) hjt_lt
    have hesc := L.escape (X t) n hn_ge1 hpow
    have hn_ge : δ / (4 * t) ≤ (n : ℝ) := by
      have hlt : (δ / 2) / t < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
      have h1 : (δ / 2) / t ≤ 2 * (n : ℝ) := by linarith
      have h2 : δ / (4 * t) = ((δ / 2) / t) / 2 := by ring
      linarith
    have hmul : L.c₀ * (δ / (4 * t)) * L.len (X t) ≤ L.r₀ :=
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_ge L.hc₀_pos.le)
        (L.len_nonneg _)) hesc
    have hbound : L.len (X t) / t ≤ 4 * L.r₀ / (L.c₀ * δ) := by
      rw [div_le_div_iff₀ ht_pos (mul_pos L.hc₀_pos hδ_pos)]
      have hrew : L.c₀ * (δ / (4 * t)) * L.len (X t) = (L.len (X t) * (L.c₀ * δ)) / (4 * t) := by
        ring
      rw [hrew, div_le_iff₀ (by positivity)] at hmul
      linarith
    exact le_trans hbound (le_max_right _ _)

theorem speedSet_nonempty (X : OneParamSubgroup L) :
    {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = L.len (X t) / t}.Nonempty :=
  ⟨L.len (X 1) / 1, 1, zero_lt_one, rfl⟩

theorem len_apply_le (X : OneParamSubgroup L) (t : ℝ) : L.len (X t) ≤ |t| * ‖X‖ := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hpos : 0 < -t := neg_pos.mpr ht
    have hdiv : L.len (X (-t)) / (-t) ≤ ‖X‖ :=
      le_csSup X.bddAbove_speedSet ⟨-t, hpos, rfl⟩
    have hmul := (div_le_iff₀ hpos).mp hdiv
    rw [abs_of_neg ht]
    simpa [X.map_neg, L.len_inv, mul_comm] using hmul
  · simp [L.len_one]
  · have hdiv : L.len (X t) / t ≤ ‖X‖ :=
      le_csSup X.bddAbove_speedSet ⟨t, ht, rfl⟩
    have hmul := (div_le_iff₀ ht).mp hdiv
    rw [abs_of_pos ht, mul_comm]
    exact hmul

theorem norm_nonneg' (X : OneParamSubgroup L) : 0 ≤ ‖X‖ := by
  have h := X.len_apply_le 1
  simp only [abs_one, one_mul] at h
  exact le_trans (L.len_nonneg _) h

theorem norm_le_iff {X : OneParamSubgroup L} {M : ℝ} :
    ‖X‖ ≤ M ↔ ∀ t > 0, L.len (X t) ≤ t * M := by
  constructor
  · intro hXM t ht
    have h := X.len_apply_le t
    rw [abs_of_pos ht] at h
    exact h.trans (mul_le_mul_of_nonneg_left hXM ht.le)
  · intro h
    refine csSup_le X.speedSet_nonempty ?_
    rintro r ⟨t, ht, rfl⟩
    exact (div_le_iff₀ ht).mpr (by rw [mul_comm]; exact h t ht)

@[simp]
theorem norm_zero' : ‖(0 : OneParamSubgroup L)‖ = 0 := by
  refine le_antisymm (norm_le_iff.mpr fun t ht ↦ ?_) (norm_nonneg' _)
  simp [L.len_one]

theorem eq_zero_of_norm_eq_zero [T2Space G] {X : OneParamSubgroup L} (hX : ‖X‖ = 0) : X = 0 := by
  ext t
  have hle : L.len (X t) ≤ 0 := by simpa [hX] using X.len_apply_le t
  have h0 : L.len (X t) = 0 := le_antisymm hle (L.len_nonneg _)
  exact (L.len_eq_zero_iff).mp h0

@[simp]
theorem norm_smul' (a : ℝ) (X : OneParamSubgroup L) : ‖a • X‖ = |a| * ‖X‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · have h0 : (0 : ℝ) • X = 0 := by ext t; simp
    rw [h0, norm_zero', abs_zero, zero_mul]
  · have ha_pos : 0 < |a| := abs_pos.mpr ha
    refine le_antisymm ?_ ?_
    · refine norm_le_iff.mpr fun t ht ↦ ?_
      change L.len (X (a * t)) ≤ t * (|a| * ‖X‖)
      calc L.len (X (a * t))
          ≤ |a * t| * ‖X‖ := X.len_apply_le (a * t)
        _ = |a| * |t| * ‖X‖ := by rw [abs_mul]
        _ = t * (|a| * ‖X‖) := by rw [abs_of_pos ht]; ring
    · rw [← le_div_iff₀' ha_pos]
      refine norm_le_iff.mpr fun s hs ↦ ?_
      have hdiv_pos : 0 < s / |a| := div_pos hs ha_pos
      have hle := (a • X).len_apply_le (s / |a|)
      change L.len (X (a * (s / |a|))) ≤ |(s / |a|)| * ‖a • X‖ at hle
      have hlen_eq : L.len (X (a * (s / |a|))) = L.len (X s) := by
        rcases lt_or_gt_of_ne ha with hneg | hpos
        · rw [abs_of_neg hneg]
          have heq : a * (s / -a) = -s := by field_simp [ha]
          rw [heq, X.map_neg, L.len_inv]
        · rw [abs_of_pos hpos]
          have heq : a * (s / a) = s := by field_simp [ha]
          rw [heq]
      rw [hlen_eq, abs_of_pos hdiv_pos] at hle
      calc L.len (X s) ≤ s / |a| * ‖a • X‖ := hle
        _ = s * (‖a • X‖ / |a|) := by ring

@[simp]
theorem norm_neg' (X : OneParamSubgroup L) : ‖-X‖ = ‖X‖ := by
  have h : -X = (-1 : ℝ) • X := by ext t; simp
  rw [h, norm_smul']
  simp

/-- Lower bi-Lipschitz constant `1 / max 3 (4 / L.c₀)`. -/
noncomputable def biLipConst (L : GleasonLength G) : ℝ := 1 / max 3 (4 / L.c₀)

theorem biLipConst_pos (L : GleasonLength G) : 0 < biLipConst L := by
  unfold biLipConst
  have h : 0 < max 3 (4 / L.c₀) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  exact one_div_pos.mpr h

/-- **Local bi-Lipschitz lower bound**: for `‖X‖ ≤ L.r₀ / 2`, `biLipConst L * ‖X‖ ≤ L.len (X 1)`. -/
theorem biLipschitz_lower [T2Space G] {X : OneParamSubgroup L} (hX : ‖X‖ ≤ L.r₀ / 2) :
    biLipConst L * ‖X‖ ≤ L.len (X 1) := by
  have hrem_bound : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → L.len (X r) ≤ L.r₀ / 2 := fun r hr0 hr1 ↦ by
    calc L.len (X r)
        ≤ |r| * ‖X‖ := X.len_apply_le r
      _ = r * ‖X‖ := by rw [abs_of_nonneg hr0]
      _ ≤ 1 * (L.r₀ / 2) := mul_le_mul hr1 hX X.norm_nonneg' zero_le_one
      _ = L.r₀ / 2 := one_mul _
  by_cases h1 : L.len (X 1) = 0
  · have hX1 : X 1 = 1 := (L.len_eq_zero_iff).mp h1
    have hX0 : ‖X‖ = 0 := by
      refine le_antisymm (norm_le_iff.mpr fun t ht ↦ ?_) X.norm_nonneg'
      have hpow : ∀ n : ℕ, 0 < n → L.c₀ * (n : ℝ) * L.len (X t) ≤ L.r₀ := fun n hn ↦ by
        refine L.escape (X t) n hn fun j _ ↦ ?_
        rw [← X.map_nsmul]
        set s : ℝ := (j : ℝ) * t
        set q : ℕ := Nat.floor s
        have hs0 : 0 ≤ s := mul_nonneg (Nat.cast_nonneg j) ht.le
        have hq_le : (q : ℝ) ≤ s := Nat.floor_le hs0
        have hs_lt : s < (q : ℝ) + 1 := Nat.lt_floor_add_one s
        have hs_eq : s = (q : ℝ) * 1 + (s - (q : ℝ)) := by ring
        rw [hs_eq, X.map_add, X.map_nsmul, hX1, one_pow, one_mul]
        exact (hrem_bound (s - (q : ℝ)) (by linarith) (by linarith)).trans
          (half_le_self L.hr₀_pos.le)
      have hlt0 : L.len (X t) = 0 := by
        by_contra hne
        have hpos : 0 < L.len (X t) := lt_of_le_of_ne (L.len_nonneg _) (Ne.symm hne)
        obtain ⟨n, hn⟩ := exists_nat_gt (L.r₀ / (L.c₀ * L.len (X t)))
        have hn_pos : 0 < n := by
          by_contra h0
          have : n = 0 := Nat.eq_zero_of_not_pos h0
          subst this
          have hpos' : 0 < L.r₀ / (L.c₀ * L.len (X t)) := div_pos L.hr₀_pos (mul_pos L.hc₀_pos hpos)
          linarith
        have hmul := (div_lt_iff₀ (mul_pos L.hc₀_pos hpos)).mp hn
        have hesc := hpow n hn_pos
        linarith
      simp [hlt0]
    simp [h1, hX0]
  · have h1_pos : 0 < L.len (X 1) := lt_of_le_of_ne (L.len_nonneg _) (Ne.symm h1)
    set M : ℝ := max 3 (4 / L.c₀)
    have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hnorm_le : ‖X‖ ≤ M * L.len (X 1) := by
      refine norm_le_iff.mpr fun t ht ↦ ?_
      have hdecomp : ∀ s : ℝ, 0 ≤ s → L.len (X s) ≤ s * L.len (X 1) + L.r₀ / 2 := fun s hs0 ↦ by
        set q : ℕ := Nat.floor s
        have hq_le : (q : ℝ) ≤ s := Nat.floor_le hs0
        have hs_lt : s < (q : ℝ) + 1 := Nat.lt_floor_add_one s
        have hs_eq : s = (q : ℝ) * 1 + (s - (q : ℝ)) := by ring
        conv_lhs => rw [hs_eq, X.map_add, X.map_nsmul]
        calc L.len (X 1 ^ q * X (s - (q : ℝ)))
            ≤ L.len (X 1 ^ q) + L.len (X (s - (q : ℝ))) := L.len_mul_le _ _
          _ ≤ (q : ℝ) * L.len (X 1) + L.r₀ / 2 :=
              add_le_add (L.len_pow_le _ q) (hrem_bound (s - (q : ℝ)) (by linarith) (by linarith))
          _ ≤ s * L.len (X 1) + L.r₀ / 2 :=
              add_le_add (mul_le_mul_of_nonneg_right hq_le h1_pos.le) le_rfl
      by_cases hbig : L.r₀ / 4 ≤ t * L.len (X 1)
      · calc L.len (X t)
            ≤ t * L.len (X 1) + L.r₀ / 2 := hdecomp t ht.le
          _ ≤ t * L.len (X 1) + 2 * (t * L.len (X 1)) := by linarith
          _ = t * (3 * L.len (X 1)) := by ring
          _ ≤ t * (M * L.len (X 1)) := by
              gcongr; exact le_max_left _ _
      · push Not at hbig
        set n : ℕ := Nat.floor (L.r₀ / (2 * (t * L.len (X 1))))
        have hratio_gt2 : 2 < L.r₀ / (2 * (t * L.len (X 1))) := by
          rw [lt_div_iff₀ (by positivity)]
          linarith
        have hn_ge2 : 2 ≤ n := Nat.le_floor hratio_gt2.le
        have hn_pos : 0 < n := by omega
        have hn_le : (n : ℝ) ≤ L.r₀ / (2 * (t * L.len (X 1))) := Nat.floor_le (by positivity)
        have hpow : ∀ j ≤ n, L.len (X t ^ j) ≤ L.r₀ := fun j hj ↦ by
          rw [← X.map_nsmul]
          have hjt0 : 0 ≤ (j : ℝ) * t := mul_nonneg (Nat.cast_nonneg j) ht.le
          calc L.len (X ((j : ℝ) * t))
              ≤ ((j : ℝ) * t) * L.len (X 1) + L.r₀ / 2 := hdecomp _ hjt0
            _ ≤ ((n : ℝ) * t) * L.len (X 1) + L.r₀ / 2 := by
                have hjR : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
                have hprod : 0 ≤ t * L.len (X 1) := mul_nonneg ht.le h1_pos.le
                nlinarith
            _ = (n : ℝ) * (t * L.len (X 1)) + L.r₀ / 2 := by ring
            _ ≤ (L.r₀ / (2 * (t * L.len (X 1)))) * (t * L.len (X 1)) + L.r₀ / 2 :=
                add_le_add (mul_le_mul_of_nonneg_right hn_le (mul_nonneg ht.le h1_pos.le)) le_rfl
            _ = L.r₀ := by
                have hpos : t * L.len (X 1) ≠ 0 := (mul_pos ht h1_pos).ne'
                field_simp [hpos]; ring
        have hesc := L.escape (X t) n hn_pos hpow
        have hn_ge : L.r₀ / (4 * (t * L.len (X 1))) ≤ (n : ℝ) := by
          have hlt : L.r₀ / (2 * (t * L.len (X 1))) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
          have h1 : L.r₀ / (2 * (t * L.len (X 1))) ≤ 2 * (n : ℝ) := by linarith
          have h2 : L.r₀ / (4 * (t * L.len (X 1))) = (L.r₀ / (2 * (t * L.len (X 1)))) / 2 := by
            ring
          linarith
        have hmul : L.c₀ * (L.r₀ / (4 * (t * L.len (X 1)))) * L.len (X t) ≤ L.r₀ :=
          le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_ge L.hc₀_pos.le)
            (L.len_nonneg _)) hesc
        have hstep : L.len (X t) ≤ t * ((4 / L.c₀) * L.len (X 1)) := by
          have hpos : 0 < 4 * (t * L.len (X 1)) := by positivity
          have hrew : L.c₀ * (L.r₀ / (4 * (t * L.len (X 1)))) * L.len (X t) =
              (L.r₀ * (L.c₀ * L.len (X t))) / (4 * (t * L.len (X 1))) := by ring
          rw [hrew, div_le_iff₀ hpos] at hmul
          have hcancel : L.c₀ * L.len (X t) ≤ 4 * (t * L.len (X 1)) := by
            nlinarith [L.hr₀_pos]
          rw [show t * ((4 / L.c₀) * L.len (X 1)) = (4 * (t * L.len (X 1))) / L.c₀ by ring]
          rw [le_div_iff₀ L.hc₀_pos]
          linarith
        exact hstep.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_right _ _) h1_pos.le) ht.le)
    calc biLipConst L * ‖X‖
        = ‖X‖ / M := by unfold biLipConst; ring
      _ ≤ (M * L.len (X 1)) / M := div_le_div_of_nonneg_right hnorm_le hM_pos.le
      _ = L.len (X 1) := mul_div_cancel_left₀ _ hM_pos.ne'

/-- **First-order uniqueness**: if `L.len (X t * (Y t)⁻¹) = o(t)` as `t → 0⁺`, then `X = Y`. -/
theorem eq_of_len_mul_inv_o_t [T2Space G] {X Y : OneParamSubgroup L}
    (ho : ∀ ε > 0, ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t ≤ t₀ → L.len (X t * (Y t)⁻¹) ≤ ε * t) :
    X = Y := by
  set T : ℝ := L.r₀ / (‖X‖ + ‖Y‖ + 1)
  have hT_pos : 0 < T := div_pos L.hr₀_pos (by linarith [X.norm_nonneg', Y.norm_nonneg'])
  have hsmall : ∀ s : ℝ, 0 < s → s ≤ T → X s = Y s := fun s hs0 hsT ↦ by
    have hlen0 : L.len (X s * (Y s)⁻¹) = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (L.len_nonneg _)
      set ε : ℝ := min (δ / (L.conjConst * s)) (L.r₀ / s)
      have hε_pos : 0 < ε :=
        lt_min (div_pos hδ (mul_pos L.conjConst_pos hs0)) (div_pos L.hr₀_pos hs0)
      obtain ⟨t₀, ht₀_pos, ht₀⟩ := ho ε hε_pos
      obtain ⟨n, hn⟩ := exists_nat_gt (s / t₀)
      have hn_pos : 0 < n := by
        by_contra h0
        have : n = 0 := Nat.eq_zero_of_not_pos h0
        subst this
        linarith [div_pos hs0 ht₀_pos]
      have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      set t : ℝ := s / (n : ℝ)
      have ht_pos : 0 < t := div_pos hs0 hn_posR
      have ht_le : t ≤ t₀ := by
        have h1 : s < (n : ℝ) * t₀ := (div_lt_iff₀ ht₀_pos).mp hn
        exact ((div_le_iff₀ hn_posR).mpr (by linarith))
      have hv : (n : ℝ) * L.len (X t) ≤ L.r₀ := by
        calc (n : ℝ) * L.len (X t)
            ≤ (n : ℝ) * (|t| * ‖X‖) := mul_le_mul_of_nonneg_left (X.len_apply_le t) hn_posR.le
          _ = s * ‖X‖ := by rw [abs_of_pos ht_pos]; simp only [t]; field_simp [hn_posR.ne']
          _ ≤ T * (‖X‖ + ‖Y‖ + 1) :=
              mul_le_mul hsT (by linarith [Y.norm_nonneg']) X.norm_nonneg' hT_pos.le
          _ = L.r₀ := div_mul_cancel₀ _ (by linarith [X.norm_nonneg', Y.norm_nonneg'])
      have hvu_le : L.len (X t * (Y t)⁻¹) ≤ ε * t := ht₀ t ht_pos ht_le
      have hvu_r₀ : L.len (X t * (Y t)⁻¹) ≤ L.r₀ := by
        calc L.len (X t * (Y t)⁻¹)
            ≤ ε * t := hvu_le
          _ ≤ (L.r₀ / s) * s := mul_le_mul (min_le_right _ _)
              (div_le_self hs0.le (by exact_mod_cast hn_pos)) ht_pos.le
              (div_nonneg L.hr₀_pos.le hs0.le)
          _ = L.r₀ := div_mul_cancel₀ _ hs0.ne'
      have hcomp := L.len_pow_mul_inv_pow_le (v := X t) (u := Y t) (n := n) hv hvu_r₀
      have hXs : X t ^ n = X s := by
        rw [← X.map_nsmul, mul_div_cancel₀ _ hn_posR.ne']
      have hYs : Y t ^ n = Y s := by
        rw [← Y.map_nsmul, mul_div_cancel₀ _ hn_posR.ne']
      rw [hXs, hYs] at hcomp
      calc L.len (X s * (Y s)⁻¹)
          ≤ L.conjConst * (n : ℝ) * L.len (X t * (Y t)⁻¹) := hcomp
        _ ≤ L.conjConst * (n : ℝ) * (ε * t) :=
            mul_le_mul_of_nonneg_left hvu_le (mul_nonneg L.conjConst_pos.le hn_posR.le)
        _ = L.conjConst * ε * s := by simp only [t]; field_simp [hn_posR.ne']
        _ ≤ L.conjConst * (δ / (L.conjConst * s)) * s :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (min_le_left _ _) L.conjConst_pos.le) hs0.le
        _ = 0 + δ := by
            field_simp [L.conjConst_pos.ne', hs0.ne']; ring
    exact mul_inv_eq_one.mp ((L.len_eq_zero_iff).mp hlen0)
  have hpos : ∀ s : ℝ, 0 < s → X s = Y s := fun s hs ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt (s / T)
    have hk_pos : 0 < k := by
      by_contra h0
      have : k = 0 := Nat.eq_zero_of_not_pos h0
      subst this
      linarith [div_pos hs hT_pos]
    have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    have hsk_le : s / (k : ℝ) ≤ T :=
      (div_le_iff₀ hk_posR).mpr (by linarith [(div_lt_iff₀ hT_pos).mp hk])
    have heq := hsmall (s / (k : ℝ)) (div_pos hs hk_posR) hsk_le
    calc X s = X ((k : ℝ) * (s / (k : ℝ))) := by rw [mul_div_cancel₀ _ hk_posR.ne']
      _ = X (s / (k : ℝ)) ^ k := X.map_nsmul k _
      _ = Y (s / (k : ℝ)) ^ k := by rw [heq]
      _ = Y ((k : ℝ) * (s / (k : ℝ))) := (Y.map_nsmul k _).symm
      _ = Y s := by rw [mul_div_cancel₀ _ hk_posR.ne']
  ext t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have := hpos (-t) (neg_pos.mpr ht)
    rw [X.map_neg, Y.map_neg] at this
    exact inv_injective this
  · simp
  · exact hpos t ht

end Basic

end OneParamSubgroup

end TopologicalGroup
