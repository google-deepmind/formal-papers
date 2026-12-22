module

public import PaperLib.MeasureTheory.Geometric.GraphDimension.Basic
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Falconer–Fraser Dyadic Oscillation Banach Spaces and Graph Box Dimension

This module constructs the Falconer–Fraser dyadic oscillation spaces $V_\alpha([a, b])$ of
continuous functions on $[a, b]$ with bounded weighted dyadic oscillation sums
$\sup_{n \in \mathbb{N}} 2^{n(\alpha - 1)} \sum_{k=0}^{2^n - 1} \mathrm{osc}(f, I_{n,k})$,
equips them with a complete normed real vector space structure (`NormedAddCommGroup`,
`NormedSpace ℝ`, `CompleteSpace`), establishes dyadic cell splitting and monotonicity of dyadic
oscillation sums, and proves Falconer–Fraser Proposition 3.4 characterizing
$\overline{\dim}_{\mathrm{B}}(\mathrm{graphOn}\,f\,[a, b]) \le 1 + \beta$ for $\beta \in [0, 1]$
by membership in $V_\alpha([a, b])$ for all $\alpha < 1 - \beta$.

## Main declarations

- `MeasureTheory.ffDyadicCell`, `MeasureTheory.ffDyadicCell_def`,
  `MeasureTheory.ffDyadicCell_split_subintervals`, `MeasureTheory.ffDyadicCell_subset_Icc`:
  dyadic subintervals $I_{n, k}(a, b)$ and their midpoint splitting.
- `MeasureTheory.setOsc`, `MeasureTheory.dyadicOscSum`,
  `MeasureTheory.dyadicOscSum_mono_level`: guarded oscillation on sets, level-$n$ dyadic
  oscillation sum, and level monotonicity under dyadic refinement.
- `MeasureTheory.FalconerFraserSpace`, `MeasureTheory.FalconerFraserSpace.ext`,
  `MeasureTheory.FalconerFraserSpace.norm_def`: the normed Banach space $V_\alpha([a, b])$.
- `MeasureTheory.upperBoxDim_graphOn_Icc_le_two_of_continuousOn`,
  `MeasureTheory.upperBoxDim_graphOn_Icc_le_of_bddAbove_dyadicOscSum`,
  `MeasureTheory.upperBoxDim_graphOn_Icc_le_iff_forall_bddAbove_dyadicOscSum`,
  `MeasureTheory.upperBoxDim_graphOn_Icc_le_iff_forall_falconerFraserSpace`:
  Falconer–Fraser Proposition 3.4 characterization of graph upper box-counting dimension.

## References

* Manuj Verma, Amit Priyadarshi, Saurabh Verma, *Vector-valued fractal functions: Fractal
  dimension and Fractional calculus*, arXiv:2205.00892 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology MeasureTheory

namespace MeasureTheory

section DyadicCellsAndOscillation

/-- The $k$-th dyadic subinterval of `[a, b]` at level `n`:
`Icc (a + k * (b - a) / 2 ^ n) (a + (k + 1) * (b - a) / 2 ^ n)`. -/
noncomputable def ffDyadicCell (a b : ℝ) (n k : ℕ) : Set ℝ :=
  Icc (a + (k : ℝ) * (b - a) / (2 : ℝ) ^ n) (a + ((k : ℝ) + 1) * (b - a) / (2 : ℝ) ^ n)

/-- Definitional unfolding of `MeasureTheory.ffDyadicCell`. -/
theorem ffDyadicCell_def (a b : ℝ) (n k : ℕ) :
    ffDyadicCell a b n k =
      Icc (a + (k : ℝ) * (b - a) / (2 : ℝ) ^ n) (a + ((k : ℝ) + 1) * (b - a) / (2 : ℝ) ^ n) :=
  rfl

/-- For `a ≤ b` and `k < 2 ^ n`, `ffDyadicCell a b n k ⊆ Icc a b`. -/
theorem ffDyadicCell_subset_Icc {a b : ℝ} (hab : a ≤ b) {n k : ℕ} (hk : k < 2 ^ n) :
    ffDyadicCell a b n k ⊆ Icc a b := by
  intro t ht
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hk1 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast hk
  have hL : a ≤ a + (k : ℝ) * (b - a) / (2 : ℝ) ^ n :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (Nat.cast_nonneg k) hba) h2n.le)
  have hR : a + ((k : ℝ) + 1) * (b - a) / (2 : ℝ) ^ n ≤ b := by
    have h1 : ((k : ℝ) + 1) * (b - a) / (2 : ℝ) ^ n ≤ b - a := by
      rw [div_le_iff₀ h2n]
      exact (mul_le_mul_of_nonneg_right hk1 hba).trans_eq (mul_comm _ _)
    linarith
  exact ⟨hL.trans ht.1, ht.2.trans hR⟩

/-- For `a ≤ b`, every dyadic cell `ffDyadicCell a b n k` is nonempty. -/
theorem ffDyadicCell_nonempty {a b : ℝ} (hab : a ≤ b) (n k : ℕ) :
    (ffDyadicCell a b n k).Nonempty := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  refine ⟨a + (k : ℝ) * (b - a) / (2 : ℝ) ^ n, le_rfl, ?_⟩
  have hle : (k : ℝ) * (b - a) / (2 : ℝ) ^ n ≤ ((k : ℝ) + 1) * (b - a) / (2 : ℝ) ^ n :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hba) h2n.le
  linarith

/-- Splitting of a level-`n` dyadic cell into its two level-`(n + 1)` children. -/
theorem ffDyadicCell_split_subintervals {a b : ℝ} (hab : a ≤ b) (n k : ℕ) :
    ffDyadicCell a b n k =
      ffDyadicCell a b (n + 1) (2 * k) ∪ ffDyadicCell a b (n + 1) (2 * k + 1) := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  let u : ℝ := a + (k : ℝ) * (b - a) / (2 : ℝ) ^ n
  let m : ℝ := a + (2 * (k : ℝ) + 1) * (b - a) / (2 : ℝ) ^ (n + 1)
  let v : ℝ := a + ((k : ℝ) + 1) * (b - a) / (2 : ℝ) ^ n
  have hm1 : u ≤ m := by
    have : (k : ℝ) * (b - a) / (2 : ℝ) ^ n = (2 * (k : ℝ)) * (b - a) / (2 : ℝ) ^ (n + 1) := by
      rw [pow_succ]; ring
    dsimp [u, m]; rw [this]; gcongr; linarith
  have hm2 : m ≤ v := by
    have : ((k : ℝ) + 1) * (b - a) / (2 : ℝ) ^ n =
        (2 * (k : ℝ) + 2) * (b - a) / (2 : ℝ) ^ (n + 1) := by
      rw [pow_succ]; ring
    dsimp [m, v]; rw [this]; gcongr; linarith
  have hc0 : ffDyadicCell a b (n + 1) (2 * k) = Icc u m := by
    dsimp [ffDyadicCell, u, m]; congr 1
    · push_cast; rw [pow_succ]; ring
    · push_cast; rfl
  have hc1 : ffDyadicCell a b (n + 1) (2 * k + 1) = Icc m v := by
    dsimp [ffDyadicCell, m, v]; congr 1
    · push_cast; rfl
    · push_cast; rw [pow_succ]; ring
  rw [ffDyadicCell_def, hc0, hc1, Set.Icc_union_Icc_eq_Icc hm1 hm2]

/-- Covering of `[a, b]` by its `2 ^ n` dyadic subintervals at level `n`. -/
theorem Icc_eq_biUnion_ffDyadicCell {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    Icc a b = ⋃ k ∈ Finset.range (2 ^ n), ffDyadicCell a b n k := by
  induction n with
  | zero => simp [ffDyadicCell]
  | succ n ih =>
    apply Subset.antisymm
    · intro t ht
      rcases mem_iUnion₂.mp (ih ▸ ht) with ⟨k, hk, htk⟩
      rw [ffDyadicCell_split_subintervals hab n k] at htk
      rcases htk with h0 | h1
      · refine mem_iUnion₂.mpr ⟨2 * k, Finset.mem_range.mpr ?_, h0⟩
        have := Finset.mem_range.mp hk; rw [pow_succ']; omega
      · refine mem_iUnion₂.mpr ⟨2 * k + 1, Finset.mem_range.mpr ?_, h1⟩
        have := Finset.mem_range.mp hk; rw [pow_succ']; omega
    · intro t ht
      rcases mem_iUnion₂.mp ht with ⟨k, hk, htk⟩
      exact ffDyadicCell_subset_Icc hab (Finset.mem_range.mp hk) htk

/-- Guarded oscillation `sSup (f '' S) - sInf (f '' S)` of `f : ℝ → ℝ` on `S : Set ℝ`, returning
`0` when `S` is empty or `f '' S` is unbounded. -/
noncomputable def setOsc (f : ℝ → ℝ) (S : Set ℝ) : ℝ := by
  classical
  exact if S.Nonempty ∧ BddAbove (f '' S) ∧ BddBelow (f '' S) then sSup (f '' S) - sInf (f '' S)
  else 0

/-- Guarded nonnegativity of `MeasureTheory.setOsc`. -/
theorem setOsc_nonneg (f : ℝ → ℝ) (S : Set ℝ) : 0 ≤ setOsc f S := by
  classical
  dsimp [setOsc]; split_ifs with h
  · rcases h.1 with ⟨x, hx⟩
    exact sub_nonneg.mpr ((csInf_le h.2.2 ⟨x, hx, rfl⟩).trans (le_csSup h.2.1 ⟨x, hx, rfl⟩))
  · exact le_rfl

/-- `setOsc` vanishes on the zero function. -/
@[simp] theorem setOsc_zero (S : Set ℝ) : setOsc (fun _ ↦ 0) S = 0 := by
  classical
  dsimp [setOsc]; split_ifs with h
  · rcases h.1 with ⟨x, hx⟩
    have himg : (fun _ : ℝ ↦ (0 : ℝ)) '' S = {0} := by
      ext y; simp only [mem_image, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨x, hx, hy.symm⟩⟩
    simp [himg]
  · rfl

private lemma setOsc_eq_of {f : ℝ → ℝ} {S : Set ℝ}
    (hne : S.Nonempty) (hup : BddAbove (f '' S)) (hlo : BddBelow (f '' S)) :
    setOsc f S = sSup (f '' S) - sInf (f '' S) := by
  classical
  dsimp [setOsc]; split_ifs with hc
  · rfl
  · exact (hc ⟨hne, hup, hlo⟩).elim

private lemma setOsc_neg (f : ℝ → ℝ) (S : Set ℝ) : setOsc (-f) S = setOsc f S := by
  classical
  have h1 : BddAbove ((-f) '' S) ↔ BddBelow (f '' S) :=
    ⟨fun ⟨M, hM⟩ ↦ ⟨-M, fun _ ⟨x, hx, hy⟩ ↦ hy ▸ neg_le.mp (hM ⟨x, hx, rfl⟩)⟩,
     fun ⟨m, hm⟩ ↦ ⟨-m, fun _ ⟨x, hx, hy⟩ ↦ by
       rw [← hy]; exact show (-f) x ≤ -m from neg_le_neg (hm ⟨x, hx, rfl⟩)⟩⟩
  have h2 : BddBelow ((-f) '' S) ↔ BddAbove (f '' S) :=
    ⟨fun ⟨m, hm⟩ ↦ ⟨-m, fun _ ⟨x, hx, hy⟩ ↦ hy ▸ le_neg.mp (hm ⟨x, hx, rfl⟩)⟩,
     fun ⟨M, hM⟩ ↦ ⟨-M, fun _ ⟨x, hx, hy⟩ ↦ by
       rw [← hy]; exact show -M ≤ (-f) x from neg_le_neg (hM ⟨x, hx, rfl⟩)⟩⟩
  by_cases ha : S.Nonempty ∧ BddAbove ((-f) '' S) ∧ BddBelow ((-f) '' S)
  · have hb : S.Nonempty ∧ BddAbove (f '' S) ∧ BddBelow (f '' S) :=
      ⟨ha.1, h2.mp ha.2.2, h1.mp ha.2.1⟩
    rw [setOsc_eq_of ha.1 ha.2.1 ha.2.2, setOsc_eq_of hb.1 hb.2.1 hb.2.2]
    have hsup : sSup ((-f) '' S) = -sInf (f '' S) := by
      apply le_antisymm
      · refine csSup_le (ha.1.image _) fun _ ⟨x, hx, hy⟩ ↦ ?_
        rw [← hy]; exact neg_le_neg (csInf_le hb.2.2 ⟨x, hx, rfl⟩)
      · refine neg_le.mp (le_csInf (hb.1.image _) fun _ ⟨x, hx, hy⟩ ↦ ?_)
        rw [← hy]; exact neg_le.mp (le_csSup ha.2.1 ⟨x, hx, rfl⟩)
    have hinf : sInf ((-f) '' S) = -sSup (f '' S) := by
      apply le_antisymm
      · refine le_neg.mp (csSup_le (hb.1.image _) fun _ ⟨x, hx, hy⟩ ↦ ?_)
        rw [← hy]; exact le_neg.mp (csInf_le ha.2.2 ⟨x, hx, rfl⟩)
      · refine le_csInf (ha.1.image _) fun _ ⟨x, hx, hy⟩ ↦ ?_
        rw [← hy]; exact neg_le_neg (le_csSup hb.2.1 ⟨x, hx, rfl⟩)
    rw [hsup, hinf]; ring
  · have hb : ¬(S.Nonempty ∧ BddAbove (f '' S) ∧ BddBelow (f '' S)) :=
      fun h ↦ ha ⟨h.1, h1.mpr h.2.2, h2.mpr h.2.1⟩
    dsimp [setOsc]; simp only [ha, hb, ↓reduceIte]

private lemma setOsc_smul (c : ℝ) (f : ℝ → ℝ) (S : Set ℝ) :
    setOsc (c • f) S = |c| * setOsc f S := by
  classical
  have hpos : ∀ {r : ℝ}, 0 < r → ∀ g : ℝ → ℝ, setOsc (r • g) S = r * setOsc g S := by
    intro r hr g
    have hup : BddAbove ((r • g) '' S) ↔ BddAbove (g '' S) := by
      refine ⟨fun ⟨M, hM⟩ ↦ ⟨M / r, fun y hy ↦ (le_div_iff₀ hr).mpr ?_⟩,
        fun ⟨M, hM⟩ ↦ ⟨r * M, fun y hy ↦ ?_⟩⟩
      · rcases hy with ⟨x, hx, rfl⟩; exact (mul_comm _ _).trans_le (hM ⟨x, hx, rfl⟩)
      · rcases hy with ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ⟨x, hx, rfl⟩) hr.le
    have hlo : BddBelow ((r • g) '' S) ↔ BddBelow (g '' S) := by
      refine ⟨fun ⟨m, hm⟩ ↦ ⟨m / r, fun y hy ↦ (div_le_iff₀ hr).mpr ?_⟩,
        fun ⟨m, hm⟩ ↦ ⟨r * m, fun y hy ↦ ?_⟩⟩
      · rcases hy with ⟨x, hx, rfl⟩; exact (hm ⟨x, hx, rfl⟩).trans_eq (mul_comm _ _)
      · rcases hy with ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hm ⟨x, hx, rfl⟩) hr.le
    by_cases ha : S.Nonempty ∧ BddAbove ((r • g) '' S) ∧ BddBelow ((r • g) '' S)
    · have hb : S.Nonempty ∧ BddAbove (g '' S) ∧ BddBelow (g '' S) :=
        ⟨ha.1, hup.mp ha.2.1, hlo.mp ha.2.2⟩
      rw [setOsc_eq_of ha.1 ha.2.1 ha.2.2, setOsc_eq_of hb.1 hb.2.1 hb.2.2]
      have hsup : sSup ((r • g) '' S) = r * sSup (g '' S) := by
        apply le_antisymm
        · refine csSup_le (ha.1.image _) fun y hy ↦ ?_
          rcases hy with ⟨x, hx, rfl⟩
          exact mul_le_mul_of_nonneg_left (le_csSup hb.2.1 ⟨x, hx, rfl⟩) hr.le
        · rw [← le_div_iff₀' hr]
          refine csSup_le (hb.1.image _) fun y hy ↦ ?_
          rcases hy with ⟨x, hx, rfl⟩
          exact (le_div_iff₀' hr).mpr (le_csSup ha.2.1 ⟨x, hx, rfl⟩)
      have hinf : sInf ((r • g) '' S) = r * sInf (g '' S) := by
        apply le_antisymm
        · rw [← div_le_iff₀' hr]
          refine le_csInf (hb.1.image _) fun y hy ↦ ?_
          rcases hy with ⟨x, hx, rfl⟩
          exact (div_le_iff₀' hr).mpr (csInf_le ha.2.2 ⟨x, hx, rfl⟩)
        · refine le_csInf (ha.1.image _) fun y hy ↦ ?_
          rcases hy with ⟨x, hx, rfl⟩
          exact mul_le_mul_of_nonneg_left (csInf_le hb.2.2 ⟨x, hx, rfl⟩) hr.le
      rw [hsup, hinf]; ring
    · have hb : ¬(S.Nonempty ∧ BddAbove (g '' S) ∧ BddBelow (g '' S)) :=
        fun h ↦ ha ⟨h.1, hup.mpr h.2.1, hlo.mpr h.2.2⟩
      dsimp [setOsc]; simp only [ha, hb, ↓reduceIte, mul_zero]
  rcases lt_trichotomy c 0 with hneg | rfl | hpos_c
  · rw [abs_of_neg hneg]
    have hsm : c • f = (-c) • (-f) := by ext x; simp
    rw [hsm, hpos (neg_pos.mpr hneg), setOsc_neg]
  · simp [Pi.zero_def]
  · rw [abs_of_pos hpos_c]; exact hpos hpos_c f

private lemma setOsc_add_le {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : BddAbove (f '' S) ∧ BddBelow (f '' S)) (hg : BddAbove (g '' S) ∧ BddBelow (g '' S)) :
    setOsc (f + g) S ≤ setOsc f S + setOsc g S := by
  classical
  by_cases hS : S.Nonempty
  · have hfg_up : BddAbove ((f + g) '' S) := by
      rcases hf.1 with ⟨Mf, hMf⟩; rcases hg.1 with ⟨Mg, hMg⟩
      exact ⟨Mf + Mg, fun _ ⟨x, hx, hy⟩ ↦ hy ▸ add_le_add (hMf ⟨x, hx, rfl⟩) (hMg ⟨x, hx, rfl⟩)⟩
    have hfg_lo : BddBelow ((f + g) '' S) := by
      rcases hf.2 with ⟨mf, hmf⟩; rcases hg.2 with ⟨mg, hmg⟩
      exact ⟨mf + mg, fun _ ⟨x, hx, hy⟩ ↦ hy ▸ add_le_add (hmf ⟨x, hx, rfl⟩) (hmg ⟨x, hx, rfl⟩)⟩
    have hsup : sSup ((f + g) '' S) ≤ sSup (f '' S) + sSup (g '' S) :=
      csSup_le (hS.image _) fun _ ⟨x, hx, hy⟩ ↦
        hy ▸ add_le_add (le_csSup hf.1 ⟨x, hx, rfl⟩) (le_csSup hg.1 ⟨x, hx, rfl⟩)
    have hinf : sInf (f '' S) + sInf (g '' S) ≤ sInf ((f + g) '' S) :=
      le_csInf (hS.image _) fun _ ⟨x, hx, hy⟩ ↦
        hy ▸ add_le_add (csInf_le hf.2 ⟨x, hx, rfl⟩) (csInf_le hg.2 ⟨x, hx, rfl⟩)
    rw [setOsc_eq_of hS hfg_up hfg_lo, setOsc_eq_of hS hf.1 hf.2, setOsc_eq_of hS hg.1 hg.2]
    linarith
  · simp [setOsc, hS]

private lemma setOsc_le_of_forall_abs_le {f : ℝ → ℝ} {S : Set ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ S, |f x| ≤ C) : setOsc f S ≤ 2 * C := by
  classical
  dsimp [setOsc]; split_ifs with hs
  · have hsup : sSup (f '' S) ≤ C := csSup_le (hs.1.image _) fun _ ⟨x, hx, hy⟩ ↦
      hy ▸ (abs_le.mp (h x hx)).2
    have hinf : -C ≤ sInf (f '' S) := le_csInf (hs.1.image _) fun _ ⟨x, hx, hy⟩ ↦
      hy ▸ (abs_le.mp (h x hx)).1
    linarith
  · linarith

private lemma setOsc_le_of_union {f : ℝ → ℝ} {S₁ S₂ : Set ℝ} (hz : (S₁ ∩ S₂).Nonempty)
    (h1 : BddAbove (f '' S₁) ∧ BddBelow (f '' S₁))
    (h2 : BddAbove (f '' S₂) ∧ BddBelow (f '' S₂)) :
    setOsc f (S₁ ∪ S₂) ≤ setOsc f S₁ + setOsc f S₂ := by
  rcases hz with ⟨z, hz1, hz2⟩
  have h1ne : S₁.Nonempty := ⟨z, hz1⟩
  have h2ne : S₂.Nonempty := ⟨z, hz2⟩
  have hne : (S₁ ∪ S₂).Nonempty := ⟨z, Or.inl hz1⟩
  have hu : BddAbove (f '' (S₁ ∪ S₂)) ∧ BddBelow (f '' (S₁ ∪ S₂)) := by
    rw [image_union]; exact ⟨h1.1.union h2.1, h1.2.union h2.2⟩
  rw [setOsc_eq_of hne hu.1 hu.2, setOsc_eq_of h1ne h1.1 h1.2, setOsc_eq_of h2ne h2.1 h2.2]
  have hpt : ∀ x ∈ S₁ ∪ S₂, ∀ y ∈ S₁ ∪ S₂,
      f x - f y ≤ (sSup (f '' S₁) - sInf (f '' S₁)) + (sSup (f '' S₂) - sInf (f '' S₂)) := by
    intro x hx y hy
    have h1nn : 0 ≤ sSup (f '' S₁) - sInf (f '' S₁) :=
      sub_nonneg.mpr ((csInf_le h1.2 ⟨z, hz1, rfl⟩).trans (le_csSup h1.1 ⟨z, hz1, rfl⟩))
    have h2nn : 0 ≤ sSup (f '' S₂) - sInf (f '' S₂) :=
      sub_nonneg.mpr ((csInf_le h2.2 ⟨z, hz2, rfl⟩).trans (le_csSup h2.1 ⟨z, hz2, rfl⟩))
    rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
    · linarith [le_csSup h1.1 ⟨x, hx1, rfl⟩, csInf_le h1.2 ⟨y, hy1, rfl⟩]
    · linarith [le_csSup h1.1 ⟨x, hx1, rfl⟩, csInf_le h1.2 ⟨z, hz1, rfl⟩,
        le_csSup h2.1 ⟨z, hz2, rfl⟩, csInf_le h2.2 ⟨y, hy2, rfl⟩]
    · linarith [le_csSup h2.1 ⟨x, hx2, rfl⟩, csInf_le h2.2 ⟨z, hz2, rfl⟩,
        le_csSup h1.1 ⟨z, hz1, rfl⟩, csInf_le h1.2 ⟨y, hy1, rfl⟩]
    · linarith [le_csSup h2.1 ⟨x, hx2, rfl⟩, csInf_le h2.2 ⟨y, hy2, rfl⟩]
  have hle1 : ∀ y ∈ S₁ ∪ S₂, sSup (f '' (S₁ ∪ S₂)) - f y ≤
      (sSup (f '' S₁) - sInf (f '' S₁)) + (sSup (f '' S₂) - sInf (f '' S₂)) := fun y hy ↦ by
    rw [sub_le_iff_le_add]
    exact csSup_le (hne.image _) fun _ ⟨x, hx, hfx⟩ ↦
      hfx ▸ (sub_le_iff_le_add.mp (hpt x hx y hy))
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  exact le_csInf (hne.image _) fun _ ⟨y, hy, hfy⟩ ↦ hfy ▸ sub_le_comm.mp (hle1 y hy)

private lemma bdd_image_of_continuousOn_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) {S : Set ℝ} (hS_sub : S ⊆ Icc a b) :
    BddAbove (f '' S) ∧ BddBelow (f '' S) := by
  have himg := isCompact_Icc.image_of_continuousOn hf
  exact ⟨himg.bddAbove.mono (image_mono hS_sub), himg.bddBelow.mono (image_mono hS_sub)⟩

/-- Level-`n` dyadic oscillation sum $\sum_{k=0}^{2^n - 1} \mathrm{osc}(f, I_{n,k}(a, b))$. -/
noncomputable def dyadicOscSum (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), setOsc f (ffDyadicCell a b n k)

/-- Nonnegativity of `MeasureTheory.dyadicOscSum`. -/
theorem dyadicOscSum_nonneg (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : 0 ≤ dyadicOscSum f a b n :=
  Finset.sum_nonneg fun _ _ ↦ setOsc_nonneg f _

/-- Monotonicity of `MeasureTheory.dyadicOscSum` under dyadic refinement `m ≤ n`. -/
theorem dyadicOscSum_mono_level {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) {m n : ℕ} (hmn : m ≤ n) :
    dyadicOscSum f a b m ≤ dyadicOscSum f a b n := by
  have hsucc : ∀ k : ℕ, dyadicOscSum f a b k ≤ dyadicOscSum f a b (k + 1) := fun k ↦ by
    dsimp [dyadicOscSum]
    have hsplit_sum : ∀ M : ℕ, ∑ j ∈ Finset.range (2 * M), setOsc f (ffDyadicCell a b (k + 1) j) =
        ∑ i ∈ Finset.range M, (setOsc f (ffDyadicCell a b (k + 1) (2 * i)) +
          setOsc f (ffDyadicCell a b (k + 1) (2 * i + 1))) := fun M ↦ by
      induction M with
      | zero => simp
      | succ m ihm =>
        rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ihm,
          Finset.sum_range_succ, add_assoc]
    rw [pow_succ', hsplit_sum (2 ^ k)]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_lt : i < 2 ^ k := Finset.mem_range.mp hi
    have hsub0 : ffDyadicCell a b (k + 1) (2 * i) ⊆ Icc a b :=
      ffDyadicCell_subset_Icc hab (by rw [pow_succ']; omega)
    have hsub1 : ffDyadicCell a b (k + 1) (2 * i + 1) ⊆ Icc a b :=
      ffDyadicCell_subset_Icc hab (by rw [pow_succ']; omega)
    have hz :
        (ffDyadicCell a b (k + 1) (2 * i) ∩ ffDyadicCell a b (k + 1) (2 * i + 1)).Nonempty := by
      refine ⟨a + (2 * (i : ℝ) + 1) * (b - a) / (2 : ℝ) ^ (k + 1), ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · have hba : 0 ≤ b - a := sub_nonneg.mpr hab
          have h2k : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
          push_cast; gcongr; linarith
        · apply le_of_eq; push_cast; rfl
      · refine ⟨?_, ?_⟩
        · apply le_of_eq; push_cast; rfl
        · have hba : 0 ≤ b - a := sub_nonneg.mpr hab
          have h2k : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
          push_cast; gcongr; linarith
    rw [ffDyadicCell_split_subintervals hab k i]
    exact setOsc_le_of_union hz (bdd_image_of_continuousOn_Icc hf hsub0)
      (bdd_image_of_continuousOn_Icc hf hsub1)
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hsucc _)

end DyadicCellsAndOscillation

section FalconerFraserBanach

/-- Extension of `g : C(Icc a b, ℝ)` to `ℝ → ℝ` by `0` outside `[a, b]`. -/
noncomputable def extendIcc (a b : ℝ) (g : C(Icc a b, ℝ)) : ℝ → ℝ := by
  classical
  exact fun x ↦ if h : x ∈ Icc a b then g ⟨x, h⟩ else 0

private lemma extendIcc_zero (a b : ℝ) : extendIcc a b 0 = 0 := by
  ext x; dsimp [extendIcc]; by_cases hx : x ∈ Icc a b <;> simp [hx]

private lemma extendIcc_add (a b : ℝ) (g h : C(Icc a b, ℝ)) :
    extendIcc a b (g + h) = extendIcc a b g + extendIcc a b h := by
  ext x; dsimp [extendIcc]; by_cases hx : x ∈ Icc a b <;> simp [hx]

private lemma extendIcc_neg (a b : ℝ) (g : C(Icc a b, ℝ)) :
    extendIcc a b (-g) = -extendIcc a b g := by
  ext x; dsimp [extendIcc]; by_cases hx : x ∈ Icc a b <;> simp [hx]

private lemma extendIcc_smul (a b : ℝ) (c : ℝ) (g : C(Icc a b, ℝ)) :
    extendIcc a b (c • g) = c • extendIcc a b g := by
  ext x; dsimp [extendIcc]; by_cases hx : x ∈ Icc a b <;> simp [hx]

private lemma abs_extendIcc_le (a b : ℝ) (g : C(Icc a b, ℝ)) (x : ℝ) :
    |extendIcc a b g x| ≤ ‖g‖ := by
  dsimp [extendIcc]; split_ifs with hx
  · exact ContinuousMap.norm_coe_le_norm g ⟨x, hx⟩
  · simp [norm_nonneg]

private lemma bdd_extendIcc_ffDyadicCell (a b : ℝ) (g : C(Icc a b, ℝ)) (n k : ℕ) :
    BddAbove (extendIcc a b g '' ffDyadicCell a b n k) ∧
      BddBelow (extendIcc a b g '' ffDyadicCell a b n k) :=
  ⟨⟨‖g‖, fun _ ⟨x, _, hy⟩ ↦ hy ▸ (abs_le.mp (abs_extendIcc_le a b g x)).2⟩,
   ⟨-‖g‖, fun _ ⟨x, _, hy⟩ ↦ hy ▸ (abs_le.mp (abs_extendIcc_le a b g x)).1⟩⟩

private lemma dyadicOscSum_extendIcc_le (a b : ℝ) (g : C(Icc a b, ℝ)) (n : ℕ) :
    dyadicOscSum (extendIcc a b g) a b n ≤ (2 : ℝ) ^ n * (2 * ‖g‖) := by
  calc dyadicOscSum (extendIcc a b g) a b n
      ≤ ∑ _k ∈ Finset.range (2 ^ n), (2 * ‖g‖) := Finset.sum_le_sum fun k _ ↦
        setOsc_le_of_forall_abs_le (norm_nonneg g) fun x _ ↦ abs_extendIcc_le a b g x
    _ = (2 : ℝ) ^ n * (2 * ‖g‖) := by simp

private lemma dyadicOscSum_extendIcc_add_le (a b : ℝ) (g h : C(Icc a b, ℝ)) (n : ℕ) :
    dyadicOscSum (extendIcc a b (g + h)) a b n ≤
      dyadicOscSum (extendIcc a b g) a b n + dyadicOscSum (extendIcc a b h) a b n := by
  rw [dyadicOscSum, dyadicOscSum, dyadicOscSum, ← Finset.sum_add_distrib, extendIcc_add]
  exact Finset.sum_le_sum fun k _ ↦
    setOsc_add_le (bdd_extendIcc_ffDyadicCell a b g n k) (bdd_extendIcc_ffDyadicCell a b h n k)

private lemma dyadicOscSum_extendIcc_neg (a b : ℝ) (g : C(Icc a b, ℝ)) (n : ℕ) :
    dyadicOscSum (extendIcc a b (-g)) a b n = dyadicOscSum (extendIcc a b g) a b n := by
  simp [dyadicOscSum, extendIcc_neg, setOsc_neg]

private lemma dyadicOscSum_extendIcc_smul (a b : ℝ) (c : ℝ) (g : C(Icc a b, ℝ)) (n : ℕ) :
    dyadicOscSum (extendIcc a b (c • g)) a b n = |c| * dyadicOscSum (extendIcc a b g) a b n := by
  simp [dyadicOscSum, extendIcc_smul, setOsc_smul, Finset.mul_sum]

/-- The Falconer–Fraser dyadic oscillation space $V_\alpha([a, b])$: continuous functions on
`[a, b]` whose weighted dyadic oscillation sums
$2^{n(\alpha - 1)} \sum_{k=0}^{2^n - 1} \mathrm{osc}(f, I_{n,k}(a, b))$ are bounded in $n$. -/
structure FalconerFraserSpace (a b α : ℝ) where
  /-- Underlying continuous function on `[a, b]`. -/
  toContinuousMap : C(Icc a b, ℝ)
  /-- Uniform upper bound over all dyadic levels `n : ℕ`. -/
  bddAbove_dyadicOsc :
    BddAbove (Set.range fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) * (α - 1)) *
      dyadicOscSum (extendIcc a b toContinuousMap) a b n)

namespace FalconerFraserSpace

variable {a b α : ℝ}

instance : CoeFun (FalconerFraserSpace a b α) (fun _ ↦ Icc a b → ℝ) where
  coe f x := f.toContinuousMap x

@[ext]
theorem ext {f g : FalconerFraserSpace a b α}
    (h : f.toContinuousMap = g.toContinuousMap) : f = g := by
  cases f; cases g; subst h; rfl

lemma sSup_dyadic_nonneg (f : FalconerFraserSpace a b α) :
    0 ≤ sSup (Set.range fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) * (α - 1)) *
      dyadicOscSum (extendIcc a b f.toContinuousMap) a b n) := by
  have h0 : 0 ≤ (2 : ℝ) ^ (((0 : ℕ) : ℝ) * (α - 1)) *
      dyadicOscSum (extendIcc a b f.toContinuousMap) a b 0 :=
    mul_nonneg (Real.rpow_pos_of_pos zero_lt_two _).le (dyadicOscSum_nonneg _ _ _ _)
  exact h0.trans (le_csSup f.bddAbove_dyadicOsc ⟨0, rfl⟩)

private lemma sSup_mul_nonneg {u : ℕ → ℝ} (hu : BddAbove (Set.range u)) {r : ℝ} (hr : 0 ≤ r) :
    sSup (Set.range fun n ↦ r * u n) = r * sSup (Set.range u) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [Set.range_const]
  · have hbu : BddAbove (Set.range fun n ↦ r * u n) := by
      rcases hu with ⟨M, hM⟩
      exact ⟨r * M, fun _ ⟨n, hn⟩ ↦ hn ▸ mul_le_mul_of_nonneg_left (hM ⟨n, rfl⟩) hr⟩
    apply le_antisymm
    · exact csSup_le (Set.range_nonempty _) fun _ ⟨n, hn⟩ ↦
        hn ▸ mul_le_mul_of_nonneg_left (le_csSup hu ⟨n, rfl⟩) hr
    · rw [← le_div_iff₀' hr_pos]
      refine csSup_le (Set.range_nonempty _) fun x hx ↦ ?_
      rcases hx with ⟨n, rfl⟩
      exact (le_div_iff₀' hr_pos).mpr (le_csSup hbu ⟨n, rfl⟩)

instance : Zero (FalconerFraserSpace a b α) where
  zero := ⟨0, ⟨0, fun _ ⟨n, hn⟩ ↦ hn ▸ by
    simp [extendIcc_zero, dyadicOscSum, Pi.zero_def]⟩⟩

instance : Add (FalconerFraserSpace a b α) where
  add f g := ⟨f.toContinuousMap + g.toContinuousMap, by
    rcases f.bddAbove_dyadicOsc with ⟨Mf, hMf⟩
    rcases g.bddAbove_dyadicOsc with ⟨Mg, hMg⟩
    refine ⟨Mf + Mg, fun _ ⟨n, hn⟩ ↦ hn ▸ ?_⟩
    have h1 : (2 : ℝ) ^ ((n : ℝ) * (α - 1)) *
        dyadicOscSum (extendIcc a b (f.toContinuousMap + g.toContinuousMap)) a b n ≤
        (2 : ℝ) ^ ((n : ℝ) * (α - 1)) * (dyadicOscSum (extendIcc a b f.toContinuousMap) a b n +
          dyadicOscSum (extendIcc a b g.toContinuousMap) a b n) :=
      mul_le_mul_of_nonneg_left
        (dyadicOscSum_extendIcc_add_le a b f.toContinuousMap g.toContinuousMap n)
        (Real.rpow_pos_of_pos zero_lt_two _).le
    rw [mul_add] at h1
    exact h1.trans (add_le_add (hMf ⟨n, rfl⟩) (hMg ⟨n, rfl⟩))⟩

instance : Neg (FalconerFraserSpace a b α) where
  neg f := ⟨-f.toContinuousMap, by
    simpa [dyadicOscSum_extendIcc_neg] using f.bddAbove_dyadicOsc⟩

instance : SMul ℝ (FalconerFraserSpace a b α) where
  smul c f := ⟨c • f.toContinuousMap, by
    rcases f.bddAbove_dyadicOsc with ⟨M, hM⟩
    refine ⟨|c| * M, fun _ ⟨n, hn⟩ ↦ hn ▸ ?_⟩
    dsimp only
    rw [dyadicOscSum_extendIcc_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hM ⟨n, rfl⟩) (abs_nonneg c)⟩

@[simp] private lemma toContinuousMap_zero :
    (0 : FalconerFraserSpace a b α).toContinuousMap = 0 := rfl

@[simp] private lemma toContinuousMap_add (f g : FalconerFraserSpace a b α) :
    (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap := rfl

@[simp] private lemma toContinuousMap_neg (f : FalconerFraserSpace a b α) :
    (-f).toContinuousMap = -f.toContinuousMap := rfl

@[simp] private lemma toContinuousMap_smul (c : ℝ) (f : FalconerFraserSpace a b α) :
    (c • f).toContinuousMap = c • f.toContinuousMap := rfl

instance : AddCommGroup (FalconerFraserSpace a b α) where
  add_assoc f g h := by ext x; exact add_assoc (f.toContinuousMap x) _ _
  zero_add f := by ext x; exact zero_add (f.toContinuousMap x)
  add_zero f := by ext x; exact add_zero (f.toContinuousMap x)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := by ext x; exact neg_add_cancel (f.toContinuousMap x)
  add_comm f g := by ext x; exact add_comm (f.toContinuousMap x) _

instance : Module ℝ (FalconerFraserSpace a b α) where
  one_smul f := by ext x; exact one_smul ℝ (f.toContinuousMap x)
  mul_smul r s f := by ext x; exact mul_smul r s (f.toContinuousMap x)
  smul_zero r := by ext x; exact mul_zero r
  smul_add r f g := by ext x; exact mul_add r (f.toContinuousMap x) _
  add_smul r s f := by ext x; exact add_mul r s (f.toContinuousMap x)
  zero_smul f := by ext x; exact zero_mul (f.toContinuousMap x)

private lemma toContinuousMap_sub (f g : FalconerFraserSpace a b α) :
    (f - g).toContinuousMap = f.toContinuousMap - g.toContinuousMap := by
  rw [sub_eq_add_neg, sub_eq_add_neg, toContinuousMap_add, toContinuousMap_neg]

/-- The Falconer–Fraser $V_\alpha$ norm: uniform supremum norm plus the supremum of weighted
dyadic oscillation sums. -/
noncomputable instance : Norm (FalconerFraserSpace a b α) where
  norm f := ‖f.toContinuousMap‖ +
    sSup (Set.range fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) * (α - 1)) *
      dyadicOscSum (extendIcc a b f.toContinuousMap) a b n)

/-- Definitional unfolding of the norm on `FalconerFraserSpace`. -/
theorem norm_def (f : FalconerFraserSpace a b α) :
    ‖f‖ = ‖f.toContinuousMap‖ +
      sSup (Set.range fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) * (α - 1)) *
        dyadicOscSum (extendIcc a b f.toContinuousMap) a b n) :=
  rfl

lemma norm_toContinuousMap_le (f : FalconerFraserSpace a b α) :
    ‖f.toContinuousMap‖ ≤ ‖f‖ := by
  rw [norm_def]; exact le_add_of_nonneg_right (sSup_dyadic_nonneg f)

lemma norm_smul_eq (c : ℝ) (f : FalconerFraserSpace a b α) :
    ‖c • f‖ = |c| * ‖f‖ := by
  rw [norm_def, norm_def]
  have h1 : ‖(c • f).toContinuousMap‖ = |c| * ‖f.toContinuousMap‖ := norm_smul c f.toContinuousMap
  have h2 : (fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) * (α - 1)) *
      dyadicOscSum (extendIcc a b (c • f).toContinuousMap) a b n) =
      fun n : ℕ ↦ |c| * ((2 : ℝ) ^ ((n : ℝ) * (α - 1)) *
        dyadicOscSum (extendIcc a b f.toContinuousMap) a b n) := by
    ext n; rw [toContinuousMap_smul, dyadicOscSum_extendIcc_smul, mul_left_comm]
  rw [h1, h2, sSup_mul_nonneg f.bddAbove_dyadicOsc (abs_nonneg c)]; ring

lemma norm_add_le_aux (f g : FalconerFraserSpace a b α) :
    ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  rw [norm_def, norm_def, norm_def]
  have h1 : ‖(f + g).toContinuousMap‖ ≤ ‖f.toContinuousMap‖ + ‖g.toContinuousMap‖ :=
    norm_add_le f.toContinuousMap g.toContinuousMap
  have h2 : sSup (Set.range fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) * (α - 1)) *
        dyadicOscSum (extendIcc a b (f + g).toContinuousMap) a b n) ≤
      sSup (Set.range fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) * (α - 1)) *
        dyadicOscSum (extendIcc a b f.toContinuousMap) a b n) +
      sSup (Set.range fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) * (α - 1)) *
        dyadicOscSum (extendIcc a b g.toContinuousMap) a b n) := by
    refine csSup_le (Set.range_nonempty _) fun x hx ↦ ?_
    rcases hx with ⟨n, rfl⟩
    rw [toContinuousMap_add]
    have hmul : (2 : ℝ) ^ ((n : ℝ) * (α - 1)) *
        dyadicOscSum (extendIcc a b (f.toContinuousMap + g.toContinuousMap)) a b n ≤
        (2 : ℝ) ^ ((n : ℝ) * (α - 1)) *
          (dyadicOscSum (extendIcc a b f.toContinuousMap) a b n +
            dyadicOscSum (extendIcc a b g.toContinuousMap) a b n) :=
      mul_le_mul_of_nonneg_left
        (dyadicOscSum_extendIcc_add_le a b f.toContinuousMap g.toContinuousMap n)
        (Real.rpow_pos_of_pos zero_lt_two _).le
    rw [mul_add] at hmul
    exact hmul.trans (add_le_add (le_csSup f.bddAbove_dyadicOsc ⟨n, rfl⟩)
      (le_csSup g.bddAbove_dyadicOsc ⟨n, rfl⟩))
  linarith

noncomputable instance : NormedAddCommGroup (FalconerFraserSpace a b α) :=
  NormedAddCommGroup.ofCore
    { norm_eq_zero_iff := fun {f} ↦ by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have hC0 : ‖f.toContinuousMap‖ = 0 :=
            le_antisymm ((norm_toContinuousMap_le f).trans_eq h) (norm_nonneg _)
          rw [norm_eq_zero] at hC0
          exact ext hC0
        · rw [h, norm_def]
          simp [extendIcc_zero, dyadicOscSum, Pi.zero_def, Set.range_const]
      norm_nonneg := fun f ↦ add_nonneg (norm_nonneg _) (sSup_dyadic_nonneg f)
      norm_smul := norm_smul_eq
      norm_triangle := norm_add_le_aux }

noncomputable instance : NormedSpace ℝ (FalconerFraserSpace a b α) where
  norm_smul_le c f := by rw [norm_smul_eq, Real.norm_eq_abs]

private lemma abs_dyadicOscSum_sub_le (a b : ℝ) (g h : C(Icc a b, ℝ)) (n : ℕ) :
    |dyadicOscSum (extendIcc a b g) a b n - dyadicOscSum (extendIcc a b h) a b n| ≤
      (2 : ℝ) ^ n * (2 * ‖g - h‖) := by
  have h1 : dyadicOscSum (extendIcc a b g) a b n - dyadicOscSum (extendIcc a b h) a b n ≤
      (2 : ℝ) ^ n * (2 * ‖g - h‖) := by
    have hg : g = h + (g - h) := by abel
    have hle := dyadicOscSum_extendIcc_add_le a b h (g - h) n
    rw [← hg] at hle
    linarith [dyadicOscSum_extendIcc_le a b (g - h) n]
  have h2 : dyadicOscSum (extendIcc a b h) a b n - dyadicOscSum (extendIcc a b g) a b n ≤
      (2 : ℝ) ^ n * (2 * ‖g - h‖) := by
    have hh : h = g + (h - g) := by abel
    have hle := dyadicOscSum_extendIcc_add_le a b g (h - g) n
    rw [← hh] at hle
    have hnorm : ‖h - g‖ = ‖g - h‖ := norm_sub_rev h g
    linarith [hnorm ▸ dyadicOscSum_extendIcc_le a b (h - g) n]
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma norm_sub_toContinuousMap_le (x y : FalconerFraserSpace a b α) :
    ‖x.toContinuousMap - y.toContinuousMap‖ ≤ ‖x - y‖ :=
  toContinuousMap_sub x y ▸ norm_toContinuousMap_le (x - y)

instance : CompleteSpace (FalconerFraserSpace a b α) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  have hlip : LipschitzWith 1 (fun x : FalconerFraserSpace a b α ↦ x.toContinuousMap) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      exact norm_sub_toContinuousMap_le x y
  have hfC : CauchySeq fun k ↦ (f k).toContinuousMap := hlip.uniformContinuous.comp_cauchySeq hf
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hfC
  have htend_osc : ∀ n : ℕ,
      Tendsto (fun k ↦ dyadicOscSum (extendIcc a b (f k).toContinuousMap) a b n)
        atTop (𝓝 (dyadicOscSum (extendIcc a b g) a b n)) := fun n ↦ by
    rw [Metric.tendsto_atTop] at hg ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hg (ε / ((2 : ℝ) ^ n * 2)) (div_pos hε (by positivity))
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have hbd := abs_dyadicOscSum_sub_le a b (f k).toContinuousMap g n
    have hk_norm : ‖(f k).toContinuousMap - g‖ < ε / ((2 : ℝ) ^ n * 2) := by
      simpa [dist_eq_norm] using hK k hk
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    calc |dyadicOscSum (extendIcc a b (f k).toContinuousMap) a b n -
            dyadicOscSum (extendIcc a b g) a b n|
        ≤ (2 : ℝ) ^ n * (2 * ‖(f k).toContinuousMap - g‖) := hbd
      _ < (2 : ℝ) ^ n * (2 * (ε / ((2 : ℝ) ^ n * 2))) := by gcongr
      _ = ε := by field_simp [h2n]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ k : ℕ, ‖f k‖ ≤ M := by
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hf 1 zero_lt_one
    refine ⟨max ((Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
      (fun k ↦ ‖f k‖)) (‖f K‖ + 1), fun k ↦ ?_⟩
    by_cases hk : k ≤ K
    · exact (Finset.le_sup' (fun j ↦ ‖f j‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_left _ _)
    · have hkK : K ≤ k := by omega
      have hdist : ‖f k - f K‖ < 1 := by simpa [dist_eq_norm] using hK k hkK K le_rfl
      have htri : ‖f k‖ ≤ ‖f k - f K‖ + ‖f K‖ := by simpa using norm_add_le (f k - f K) (f K)
      exact (by linarith : ‖f k‖ ≤ ‖f K‖ + 1).trans (le_max_right _ _)
  have hg_bdd : BddAbove (Set.range fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) * (α - 1)) *
      dyadicOscSum (extendIcc a b g) a b n) := by
    refine ⟨M, fun _ ⟨n, hn⟩ ↦ hn ▸ ?_⟩
    have ht : Tendsto (fun k ↦ (2 : ℝ) ^ ((n : ℝ) * (α - 1)) *
        dyadicOscSum (extendIcc a b (f k).toContinuousMap) a b n) atTop
        (𝓝 ((2 : ℝ) ^ ((n : ℝ) * (α - 1)) * dyadicOscSum (extendIcc a b g) a b n)) :=
      (htend_osc n).const_mul _
    refine le_of_tendsto ht (Eventually.of_forall fun k ↦ ?_)
    have h1 : (2 : ℝ) ^ ((n : ℝ) * (α - 1)) *
        dyadicOscSum (extendIcc a b (f k).toContinuousMap) a b n ≤
        sSup (Set.range fun m : ℕ ↦ (2 : ℝ) ^ ((m : ℝ) * (α - 1)) *
          dyadicOscSum (extendIcc a b (f k).toContinuousMap) a b m) :=
      le_csSup (f k).bddAbove_dyadicOsc ⟨n, rfl⟩
    have h2 : sSup (Set.range fun m : ℕ ↦ (2 : ℝ) ^ ((m : ℝ) * (α - 1)) *
          dyadicOscSum (extendIcc a b (f k).toContinuousMap) a b m) ≤ ‖f k‖ := by
      rw [norm_def]; exact le_add_of_nonneg_left (norm_nonneg _)
    exact h1.trans (h2.trans (hM k))
  let G : FalconerFraserSpace a b α := ⟨g, hg_bdd⟩
  refine ⟨G, ?_⟩
  rw [Metric.tendsto_atTop] at hg ⊢
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := Metric.cauchySeq_iff.mp hf (ε / 3) (by positivity)
  obtain ⟨K₂, hK₂⟩ := hg (ε / 3) (by positivity)
  refine ⟨max K₁ K₂, fun j hj ↦ ?_⟩
  rw [dist_eq_norm, norm_def]
  have hj1 : K₁ ≤ j := (le_max_left _ _).trans hj
  have hj2 : K₂ ≤ j := (le_max_right _ _).trans hj
  have h_unif : ‖(f j - G).toContinuousMap‖ < ε / 3 := by
    rw [toContinuousMap_sub]; simpa [dist_eq_norm] using hK₂ j hj2
  have h_osc : sSup (Set.range fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) * (α - 1)) *
      dyadicOscSum (extendIcc a b (f j - G).toContinuousMap) a b n) ≤ ε / 3 := by
    refine csSup_le (Set.range_nonempty _) fun _ ⟨n, hn⟩ ↦ hn ▸ ?_
    have ht_diff : Tendsto (fun k ↦ (2 : ℝ) ^ ((n : ℝ) * (α - 1)) *
        dyadicOscSum (extendIcc a b ((f j).toContinuousMap - (f k).toContinuousMap)) a b n)
        atTop (𝓝 ((2 : ℝ) ^ ((n : ℝ) * (α - 1)) *
          dyadicOscSum (extendIcc a b ((f j).toContinuousMap - g)) a b n)) := by
      have h_sub_tend : Tendsto (fun k ↦ dyadicOscSum
          (extendIcc a b ((f j).toContinuousMap - (f k).toContinuousMap)) a b n) atTop
          (𝓝 (dyadicOscSum (extendIcc a b ((f j).toContinuousMap - g)) a b n)) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨K₃, hK₃⟩ := hg (δ / ((2 : ℝ) ^ n * 2)) (div_pos hδ (by positivity))
        refine ⟨K₃, fun k hk ↦ ?_⟩
        rw [Real.dist_eq]
        have hbd := abs_dyadicOscSum_sub_le a b ((f j).toContinuousMap - (f k).toContinuousMap)
          ((f j).toContinuousMap - g) n
        have hsub_eq : ((f j).toContinuousMap - (f k).toContinuousMap) -
            ((f j).toContinuousMap - g) = g - (f k).toContinuousMap := by abel
        rw [hsub_eq, norm_sub_rev] at hbd
        have hk_norm : ‖(f k).toContinuousMap - g‖ < δ / ((2 : ℝ) ^ n * 2) := by
          simpa [dist_eq_norm] using hK₃ k hk
        have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
        calc _ ≤ (2 : ℝ) ^ n * (2 * ‖(f k).toContinuousMap - g‖) := hbd
          _ < (2 : ℝ) ^ n * (2 * (δ / ((2 : ℝ) ^ n * 2))) := by gcongr
          _ = δ := by field_simp [h2n]
      exact h_sub_tend.const_mul _
    dsimp only; rw [toContinuousMap_sub]
    refine le_of_tendsto ht_diff (eventually_atTop.mpr ⟨K₁, fun k hk ↦ ?_⟩)
    have h1 : (2 : ℝ) ^ ((n : ℝ) * (α - 1)) *
        dyadicOscSum (extendIcc a b ((f j).toContinuousMap - (f k).toContinuousMap)) a b n ≤
        ‖f j - f k‖ := by
      rw [← toContinuousMap_sub]
      have hle : _ ≤ sSup (Set.range fun m : ℕ ↦ (2 : ℝ) ^ ((m : ℝ) * (α - 1)) *
          dyadicOscSum (extendIcc a b (f j - f k).toContinuousMap) a b m) :=
        le_csSup (f j - f k).bddAbove_dyadicOsc ⟨n, rfl⟩
      exact hle.trans (by rw [norm_def]; exact le_add_of_nonneg_left (norm_nonneg _))
    exact h1.trans ((by simpa [dist_eq_norm] using hK₁ j hj1 k hk : ‖f j - f k‖ < ε / 3).le)
  linarith

end FalconerFraserSpace

/-- Characterization of membership of a continuous function `f` on `[a, b]` in
`FalconerFraserSpace a b α` via `dyadicOscSum f a b n`. -/
theorem mem_falconerFraserSpace_iff {f : ℝ → ℝ} {a b α : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    (∃ g : FalconerFraserSpace a b α, ∀ x (hx : x ∈ Icc a b), g ⟨x, hx⟩ = f x) ↔
      BddAbove (Set.range fun n : ℕ ↦
        (2 : ℝ) ^ ((n : ℝ) * (α - 1)) * dyadicOscSum f a b n) := by
  classical
  have heq : ∀ g : FalconerFraserSpace a b α, (∀ x (hx : x ∈ Icc a b), g ⟨x, hx⟩ = f x) →
      ∀ n : ℕ, dyadicOscSum (extendIcc a b g.toContinuousMap) a b n = dyadicOscSum f a b n := by
    intro g hg n; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hsub : ffDyadicCell a b n k ⊆ Icc a b :=
      ffDyadicCell_subset_Icc hab (Finset.mem_range.mp hk)
    have himg :
        extendIcc a b g.toContinuousMap '' ffDyadicCell a b n k = f '' ffDyadicCell a b n k := by
      ext y; refine ⟨fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, ?_⟩⟩
      · simpa [extendIcc, hsub hx, hg x (hsub hx)] using hy
      · simpa [extendIcc, hsub hx, hg x (hsub hx)] using hy
    simp [setOsc, himg]
  constructor
  · rintro ⟨g, hg⟩
    rcases g.bddAbove_dyadicOsc with ⟨M, hM⟩
    refine ⟨M, fun _ ⟨n, hn⟩ ↦ hn ▸ ?_⟩
    dsimp only; rw [← heq g hg n]; exact hM ⟨n, rfl⟩
  · intro hbdd
    let gC : C(Icc a b, ℝ) := ⟨fun x ↦ f x.val, continuousOn_iff_continuous_domRestrict.mp hf⟩
    have hg_eq : ∀ x (hx : x ∈ Icc a b), gC ⟨x, hx⟩ = f x := fun _ _ ↦ rfl
    have hg_bdd : BddAbove (Set.range fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) * (α - 1)) *
        dyadicOscSum (extendIcc a b gC) a b n) := by
      rcases hbdd with ⟨M, hM⟩
      refine ⟨M, fun _ ⟨n, hn⟩ ↦ hn ▸ ?_⟩
      have heq' : dyadicOscSum (extendIcc a b gC) a b n = dyadicOscSum f a b n := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hsub := ffDyadicCell_subset_Icc hab (Finset.mem_range.mp hk)
        have himg : extendIcc a b gC '' ffDyadicCell a b n k = f '' ffDyadicCell a b n k := by
          ext y; refine ⟨fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, ?_⟩⟩
          · dsimp only [extendIcc] at hy; split_ifs at hy with h
            · exact hy
            · exact (h (hsub hx)).elim
          · dsimp only [extendIcc]; split_ifs with h
            · exact hy
            · exact (h (hsub hx)).elim
        simp [setOsc, himg]
      dsimp only; rw [heq']; exact hM ⟨n, rfl⟩
    exact ⟨⟨gC, hg_bdd⟩, hg_eq⟩

end FalconerFraserBanach

section FalconerFraserProp34

private lemma coveringNumber_graphOn_strip_real {f : ℝ → ℝ} {u v : ℝ} (S : Set ℝ)
    (hS_sub : S ⊆ Icc u v) {ε : ℝ} (huv : v - u ≤ ε) (hε : 0 < ε)
    (hS_ne : S.Nonempty) (hf_bdd : BddAbove (f '' S) ∧ BddBelow (f '' S)) :
    ∃ D : Finset (ℝ × ℝ), (D : Set (ℝ × ℝ)) ⊆ graphOn f S ∧
      graphOn f S ⊆ ⋃ d ∈ D, Metric.closedBall d ε ∧
      D.card ≤ ⌊setOsc f S / (ε / 2)⌋₊ + 1 := by
  classical
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let y₀ : ℝ := (sSup (f '' S) + sInf (f '' S)) / 2
  let R : ℝ := setOsc f S / 2
  have hR_eq : setOsc f S = sSup (f '' S) - sInf (f '' S) :=
    setOsc_eq_of hS_ne hf_bdd.1 hf_bdd.2
  have hfR : ∀ t ∈ S, |f t - y₀| ≤ R := fun t ht ↦ by
    have hsup := le_csSup hf_bdd.1 ⟨t, ht, rfl⟩
    have hinf := csInf_le hf_bdd.2 ⟨t, ht, rfl⟩
    rw [abs_le]; dsimp [y₀, R]; rw [hR_eq]; constructor <;> linarith
  let m : ℕ := ⌊setOsc f S / δ⌋₊ + 1
  let bin : Fin m → Set ℝ := fun c ↦
    {t ∈ S | y₀ - R + (c : ℝ) * δ ≤ f t ∧ f t ≤ y₀ - R + ((c : ℝ) + 1) * δ}
  let picks : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter fun c ↦ (bin c).Nonempty
  choose pick hpick using fun (c : picks) ↦ (Finset.mem_filter.mp c.property).2
  let D : Finset (ℝ × ℝ) := picks.attach.image fun c ↦ (pick c, f (pick c))
  refine ⟨D, fun q hq ↦ ?_, fun p hp ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hq) with ⟨c, _, rfl⟩
    exact ⟨pick c, (hpick c).1, rfl⟩
  · rw [mem_graphOn] at hp; rcases hp with ⟨htS, hfp⟩
    have hp_eq : p = (p.1, f p.1) := Prod.ext rfl hfp.symm
    rw [hp_eq]
    have hosc_eq : 2 * R = setOsc f S := by dsimp [R]; ring
    have hj := abs_le.mp (hfR p.1 htS)
    let k : ℕ := ⌊(f p.1 - (y₀ - R)) / δ⌋₊
    have hk_le := Nat.floor_le (div_nonneg (by linarith [hj.1]) hδ.le : 0 ≤ (f p.1 - (y₀ - R)) / δ)
    have hk_lt := Nat.lt_floor_add_one ((f p.1 - (y₀ - R)) / δ)
    have hbd_num : f p.1 - (y₀ - R) ≤ setOsc f S := by linarith [hj.2, hosc_eq]
    have hkm : k < m := Nat.lt_succ_of_le (Nat.le_floor (hk_le.trans
      (div_le_div_of_nonneg_right hbd_num hδ.le)))
    let c : Fin m := ⟨k, hkm⟩
    have hc_bin : p.1 ∈ bin c := ⟨htS,
      by have := (le_div_iff₀ hδ).mp hk_le; dsimp [c]; linarith,
      by have := (div_lt_iff₀ hδ).mp hk_lt; dsimp [c]; linarith⟩
    have hc_mem : c ∈ picks := Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨p.1, hc_bin⟩⟩
    refine mem_iUnion₂.mpr ⟨(pick ⟨c, hc_mem⟩, f (pick ⟨c, hc_mem⟩)),
      Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨c, hc_mem⟩), ?_⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]; dsimp
    refine ⟨?_, ?_⟩
    · have ht1 := hS_sub htS; have ht2 := hS_sub (hpick ⟨c, hc_mem⟩).1
      rw [abs_le]; constructor <;> linarith [ht1.1, ht1.2, ht2.1, ht2.2, huv]
    · have ha := hc_bin.2; have hb := (hpick ⟨c, hc_mem⟩).2
      dsimp [δ] at ha hb
      rw [abs_le]; constructor <;> linarith
  · calc D.card ≤ picks.attach.card := Finset.card_image_le
      _ = picks.card := Finset.card_attach
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
      _ = m := by simp

/-- Any continuous function `f : ℝ → ℝ` on a closed interval `[a, b]` satisfies
$\overline{\dim}_{\mathrm{B}}(\mathrm{graphOn}\,f\,[a, b]) \le 2$. -/
theorem upperBoxDim_graphOn_Icc_le_two_of_continuousOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    Metric.upperBoxDim (graphOn f (Icc a b)) ≤ 2 := by
  classical
  rcases le_or_gt b a with hba | hab
  · rcases eq_or_lt_of_le hba with rfl | hlt
    · rw [Set.Icc_self, Set.graphOn_singleton, Metric.upperBoxDim_singleton]; exact zero_le
    · rw [Set.Icc_eq_empty_of_lt hlt, Set.graphOn_empty, Metric.upperBoxDim_empty]; exact zero_le
  have himg_compact : IsCompact (f '' Icc a b) := isCompact_Icc.image_of_continuousOn hf
  obtain ⟨M₀, hM₀⟩ := Metric.isBounded_iff.mp himg_compact.isBounded
  have hM₀_nonneg : 0 ≤ M₀ := by
    have := hM₀ (mem_image_of_mem f (left_mem_Icc.mpr hab.le))
      (mem_image_of_mem f (left_mem_Icc.mpr hab.le))
    simpa using this
  let K_real : ℝ := (b - a + 1) * (2 * M₀ + 1)
  let K : ℝ≥0 := Real.toNNReal K_real
  have hbdd : Bornology.IsBounded (graphOn f (Icc a b)) := by
    refine Metric.isBounded_iff.mpr ⟨max (b - a) M₀, fun p hp q hq ↦ ?_⟩
    rw [mem_graphOn] at hp hq; rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2, le_max_left (b - a) M₀]
    · rw [← hp.2, ← hq.2]; exact (hM₀ (mem_image_of_mem f hp.1) (mem_image_of_mem f hq.1)).trans
        (le_max_right _ _)
  suffices hbox : Metric.HasBoxScaling K 2 (graphOn f (Icc a b)) by
    simpa using Metric.upperBoxDim_le_of_hasBoxScaling hbox
  refine ⟨hbdd, fun ε hε0 hε1 ↦ ?_⟩
  have hε_pos : (0 : ℝ) < ε := hε0; have hε_le1 : (ε : ℝ) ≤ 1 := hε1
  let N : ℕ := ⌊(b - a) / (ε : ℝ)⌋₊ + 1
  have hstrip : ∀ k : ℕ, ∃ D : Finset (ℝ × ℝ),
      (D : Set (ℝ × ℝ)) ⊆ graphOn f (Icc a b ∩ Icc (a + k * ε) (a + (k + 1) * ε)) ∧
      graphOn f (Icc a b ∩ Icc (a + k * ε) (a + (k + 1) * ε)) ⊆
        ⋃ d ∈ D, Metric.closedBall d (ε : ℝ) ∧
      D.card ≤ ⌊M₀ / ((ε : ℝ) / 2)⌋₊ + 1 := by
    intro k; let S : Set ℝ := Icc a b ∩ Icc (a + k * ε) (a + (k + 1) * ε)
    rcases S.eq_empty_or_nonempty with hS | hS_ne
    · exact ⟨∅, by simp [S, hS], by simp [S, hS], by positivity⟩
    · have hS_bdd := bdd_image_of_continuousOn_Icc hf (inter_subset_left : S ⊆ Icc a b)
      obtain ⟨D, hDA, hDcov, hDcard⟩ := coveringNumber_graphOn_strip_real S inter_subset_right
        (by linarith) hε_pos hS_ne hS_bdd
      refine ⟨D, hDA, hDcov, hDcard.trans (Nat.add_le_add_right (Nat.floor_mono ?_) 1)⟩
      refine div_le_div_of_nonneg_right ?_ (half_pos hε_pos).le
      rcases hS_ne with ⟨t₀, ht₀⟩
      have hne_fS : (f '' S).Nonempty := ⟨f t₀, t₀, ht₀, rfl⟩
      have hosc_le : setOsc f S ≤ M₀ := by
        rw [setOsc_eq_of ⟨t₀, ht₀⟩ hS_bdd.1 hS_bdd.2]
        have hpt : ∀ x ∈ S, ∀ y ∈ S, f x - f y ≤ M₀ := fun x hx y hy ↦ by
          have := hM₀ (mem_image_of_mem f hx.1) (mem_image_of_mem f hy.1)
          rw [Real.dist_eq] at this; exact (le_abs_self _).trans this
        have h1 : ∀ y ∈ S, sSup (f '' S) - f y ≤ M₀ := fun y hy ↦ by
          rw [sub_le_iff_le_add]
          exact csSup_le hne_fS fun _ ⟨x, hx, hfx⟩ ↦
            hfx ▸ sub_le_iff_le_add.mp (hpt x hx y hy)
        rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
        exact le_csInf hne_fS fun _ ⟨y, hy, hfy⟩ ↦
          hfy ▸ sub_le_comm.mp (h1 y hy)
      exact hosc_le
  choose Dk hDk_sub hDk_cov hDk_card using hstrip
  let D : Finset (ℝ × ℝ) := (Finset.range N).biUnion Dk
  have hDA : (D : Set (ℝ × ℝ)) ⊆ graphOn f (Icc a b) := fun p hp ↦ by
    simp only [D, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_range, mem_iUnion] at hp
    rcases hp with ⟨k, _, hpk⟩; exact graphOn_mono f inter_subset_left (hDk_sub k hpk)
  have hD_cov : graphOn f (Icc a b) ⊆ ⋃ d ∈ D, Metric.closedBall d (ε : ℝ) := by
    rintro p hp; rw [mem_graphOn] at hp
    let k : ℕ := ⌊(p.1 - a) / (ε : ℝ)⌋₊
    have hk_lt : k < N := Nat.lt_succ_of_le (Nat.le_floor
      ((Nat.floor_le (div_nonneg (sub_nonneg.mpr hp.1.1) hε_pos.le)).trans
        (div_le_div_of_nonneg_right (sub_le_sub_right hp.1.2 a) hε_pos.le)))
    have hpk_mem : p ∈ graphOn f (Icc a b ∩ Icc (a + k * ε) (a + (k + 1) * ε)) := by
      rw [mem_graphOn]; refine ⟨⟨hp.1, ?_, ?_⟩, hp.2⟩
      · have hfl := Nat.floor_le (div_nonneg (sub_nonneg.mpr hp.1.1) hε_pos.le)
        have := (le_div_iff₀ hε_pos).mp hfl; linarith
      · have := (div_lt_iff₀ hε_pos).mp (Nat.lt_floor_add_one ((p.1 - a) / (ε : ℝ)))
        linarith
    rcases mem_iUnion₂.mp (hDk_cov k hpk_mem) with ⟨d, hd, hpd⟩
    exact mem_iUnion₂.mpr ⟨d, Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt, hd⟩, hpd⟩
  have hcard_le : (D.card : ℝ) ≤ K_real * (ε : ℝ)⁻¹ ^ (2 : ℝ) := by
    have hinv1 : (1 : ℝ) ≤ (ε : ℝ)⁻¹ := one_le_inv₀ hε_pos |>.mpr hε_le1
    have hN_le : (N : ℝ) ≤ (b - a + 1) * (ε : ℝ)⁻¹ := by
      have h1 : (⌊(b - a) / (ε : ℝ)⌋₊ : ℝ) ≤ (b - a) * (ε : ℝ)⁻¹ :=
        (Nat.floor_le (div_nonneg (sub_nonneg.mpr hab.le) hε_pos.le)).trans_eq (div_eq_mul_inv _ _)
      dsimp [N]; push_cast; linarith only [h1, hinv1]
    have hm_le : (⌊M₀ / ((ε : ℝ) / 2)⌋₊ + 1 : ℝ) ≤ (2 * M₀ + 1) * (ε : ℝ)⁻¹ := by
      have h1 : (⌊M₀ / ((ε : ℝ) / 2)⌋₊ : ℝ) ≤ 2 * M₀ * (ε : ℝ)⁻¹ :=
        (Nat.floor_le (div_nonneg hM₀_nonneg (half_pos hε_pos).le)).trans_eq (by ring)
      linarith only [h1, hinv1]
    have hD_card : (D.card : ℝ) ≤ (N : ℝ) * (⌊M₀ / ((ε : ℝ) / 2)⌋₊ + 1 : ℝ) := by
      have hle_nat : D.card ≤ ∑ _k ∈ Finset.range N, (⌊M₀ / ((ε : ℝ) / 2)⌋₊ + 1) :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ ↦ hDk_card k)
      exact_mod_cast hle_nat.trans_eq (by simp [Finset.sum_const])
    calc (D.card : ℝ) ≤ _ := hD_card
      _ ≤ ((b - a + 1) * (ε : ℝ)⁻¹) * ((2 * M₀ + 1) * (ε : ℝ)⁻¹) :=
          mul_le_mul hN_le hm_le (by positivity) (by positivity)
      _ = K_real * (ε : ℝ)⁻¹ ^ (2 : ℝ) := by dsimp [K_real]; rw [Real.rpow_two]; ring
  have hcov_card : Metric.coveringNumber ε (graphOn f (Icc a b)) ≤ D.card :=
    ((Metric.isCover_iff_subset_iUnion_closedBall.mpr fun _ hx ↦ by
      simpa using hD_cov hx).coveringNumber_le_encard hDA).trans_eq
      (Set.encard_coe_eq_coe_finsetCard D)
  calc (Metric.coveringNumber ε (graphOn f (Icc a b)) : ℝ≥0∞) ≤ (D.card : ℝ≥0∞) :=
        ENat.toENNReal_mono hcov_card
    _ = ENNReal.ofReal (D.card : ℝ) := (ENNReal.ofReal_natCast D.card).symm
    _ ≤ ENNReal.ofReal (K_real * (ε : ℝ)⁻¹ ^ (2 : ℝ)) := ENNReal.ofReal_le_ofReal hcard_le
    _ = ↑(K * ε⁻¹ ^ ((2 : ℝ≥0) : ℝ)) := by
        rw [← Real.coe_toNNReal K_real (by positivity)]
        change ENNReal.ofReal ((K : ℝ) * (ε : ℝ)⁻¹ ^ (2 : ℝ)) = _
        rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal, ← NNReal.coe_inv,
          ← NNReal.coe_rpow, ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]; simp

/-- If `a ≤ b`, `α ≤ 1`, `ContinuousOn f (Icc a b)`, and the weighted dyadic oscillation sum
`2 ^ (n * (α - 1)) * dyadicOscSum f a b n` is bounded above in `n`, then
`upperBoxDim (graphOn f (Icc a b)) ≤ ENNReal.ofReal (2 - α)`. -/
theorem upperBoxDim_graphOn_Icc_le_of_bddAbove_dyadicOscSum {f : ℝ → ℝ} {a b α : ℝ}
    (hab : a ≤ b) (hα : α ≤ 1) (hf : ContinuousOn f (Icc a b))
    (hbdd_osc : BddAbove (Set.range fun n : ℕ ↦
      (2 : ℝ) ^ ((n : ℝ) * (α - 1)) * dyadicOscSum f a b n)) :
    Metric.upperBoxDim (graphOn f (Icc a b)) ≤ ENNReal.ofReal (2 - α) := by
  classical
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · rw [Set.Icc_self, Set.graphOn_singleton, Metric.upperBoxDim_singleton]; exact zero_le
  rcases hbdd_osc with ⟨M₀, hM₀⟩
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hM_bound : ∀ n : ℕ, dyadicOscSum f a b n ≤ M * ((2 : ℝ) ^ n) ^ (1 - α) := fun n ↦ by
    have h1 := (hM₀ ⟨n, rfl⟩).trans (le_max_left M₀ 0)
    have hpos : 0 < (2 : ℝ) ^ ((n : ℝ) * (α - 1)) := Real.rpow_pos_of_pos zero_lt_two _
    calc dyadicOscSum f a b n ≤ M / (2 : ℝ) ^ ((n : ℝ) * (α - 1)) := (le_div_iff₀' hpos).mpr h1
      _ = M * (2 : ℝ) ^ ((n : ℝ) * (1 - α)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg zero_le_two]; congr 2; ring
      _ = M * ((2 : ℝ) ^ n) ^ (1 - α) := by
          rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul zero_le_two]
  have hs_ge1 : 1 ≤ 2 - α := by linarith
  let s : ℝ≥0 := Real.toNNReal (2 - α)
  let K_real : ℝ := 2 * M * (max (2 * (b - a)) 1) ^ (1 - α) + max (2 * (b - a)) 1
  let K : ℝ≥0 := Real.toNNReal K_real
  have hbdd : Bornology.IsBounded (graphOn f (Icc a b)) := by
    have himg : IsCompact (f '' Icc a b) := isCompact_Icc.image_of_continuousOn hf
    obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp himg.isBounded
    refine Metric.isBounded_iff.mpr ⟨max (b - a) D, fun p hp q hq ↦ ?_⟩
    rw [mem_graphOn] at hp hq; rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2, le_max_left (b - a) D]
    · rw [← hp.2, ← hq.2]; exact (hD (mem_image_of_mem f hp.1) (mem_image_of_mem f hq.1)).trans
        (le_max_right _ _)
  suffices hbox : Metric.HasBoxScaling K s (graphOn f (Icc a b)) by
    simpa [s, Real.coe_toNNReal (2 - α) (by linarith), ENNReal.ofReal_coe_nnreal] using
      (Metric.upperBoxDim_le_of_hasBoxScaling hbox).trans_eq ENNReal.ofReal_coe_nnreal.symm
  refine ⟨hbdd, fun ε hε0 hε1 ↦ ?_⟩
  have hε_pos : (0 : ℝ) < ε := hε0; have hε_le1 : (ε : ℝ) ≤ 1 := hε1
  have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
  obtain ⟨n, hn_width, hn_pow⟩ : ∃ n : ℕ,
      (b - a) / (2 : ℝ) ^ n ≤ (ε : ℝ) ∧ (2 : ℝ) ^ n ≤ max (2 * (b - a)) 1 * (ε : ℝ)⁻¹ := by
    have hinv1 : (1 : ℝ) ≤ (ε : ℝ)⁻¹ := one_le_inv₀ hε_pos |>.mpr hε_le1
    have hex : ∃ n : ℕ, (b - a) ≤ (ε : ℝ) * (2 : ℝ) ^ n := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((b - a) / (ε : ℝ)) one_lt_two
      exact ⟨n, (div_le_iff₀ hε_pos).mp hn.le |>.trans_eq (mul_comm _ _)⟩
    let n := Nat.find hex
    refine ⟨n, (div_le_iff₀ (by positivity)).mpr (Nat.find_spec hex), ?_⟩
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · rw [hn0, pow_zero]
      exact hinv1.trans (le_mul_of_one_le_left (inv_nonneg.mpr hε_pos.le) (le_max_right _ _))
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      have hlt : (ε : ℝ) * (2 : ℝ) ^ m < b - a := by
        by_contra hle; exact Nat.find_min hex (by omega) (not_lt.mp hle)
      have hm_le : (2 : ℝ) ^ m ≤ (b - a) * (ε : ℝ)⁻¹ :=
        (le_div_iff₀' hε_pos).mpr hlt.le |>.trans_eq (div_eq_mul_inv _ _)
      rw [hm, pow_succ']
      calc 2 * (2 : ℝ) ^ m ≤ 2 * ((b - a) * (ε : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left hm_le zero_le_two
        _ = (2 * (b - a)) * (ε : ℝ)⁻¹ := by ring
        _ ≤ max (2 * (b - a)) 1 * (ε : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hε_pos.le)
  have hcell : ∀ k ∈ Finset.range (2 ^ n), ∃ D : Finset (ℝ × ℝ),
      (D : Set (ℝ × ℝ)) ⊆ graphOn f (ffDyadicCell a b n k) ∧
      graphOn f (ffDyadicCell a b n k) ⊆ ⋃ d ∈ D, Metric.closedBall d (ε : ℝ) ∧
      D.card ≤ ⌊setOsc f (ffDyadicCell a b n k) / ((ε : ℝ) / 2)⌋₊ + 1 := fun k hk ↦ by
    refine coveringNumber_graphOn_strip_real (ffDyadicCell a b n k) Subset.rfl ?_ hε_pos
      (ffDyadicCell_nonempty hab n k)
      (bdd_image_of_continuousOn_Icc hf (ffDyadicCell_subset_Icc hab (Finset.mem_range.mp hk)))
    have : (a + ((k : ℝ) + 1) * (b - a) / (2 : ℝ) ^ n) -
        (a + (k : ℝ) * (b - a) / (2 : ℝ) ^ n) = (b - a) / (2 : ℝ) ^ n := by ring
    linarith [hn_width]
  let D : Finset (ℝ × ℝ) := (Finset.range (2 ^ n)).biUnion fun k ↦
    if hk : k ∈ Finset.range (2 ^ n) then (hcell k hk).choose else ∅
  have hDA : (D : Set (ℝ × ℝ)) ⊆ graphOn f (Icc a b) := fun p hp ↦ by
    simp only [D, Finset.coe_biUnion, Finset.mem_coe, mem_iUnion] at hp
    rcases hp with ⟨k, hk, hpk⟩
    simp only [hk, ↓reduceDIte] at hpk
    exact graphOn_mono f (ffDyadicCell_subset_Icc hab (Finset.mem_range.mp hk))
      ((hcell k hk).choose_spec.1 hpk)
  have hD_cov : graphOn f (Icc a b) ⊆ ⋃ d ∈ D, Metric.closedBall d (ε : ℝ) := fun p hp ↦ by
    rw [mem_graphOn] at hp
    rw [Icc_eq_biUnion_ffDyadicCell hab n] at hp
    rcases mem_iUnion₂.mp hp.1 with ⟨k, hk, hpk⟩
    have hpk' : p ∈ graphOn f (ffDyadicCell a b n k) := mem_graphOn.mpr ⟨hpk, hp.2⟩
    rcases mem_iUnion₂.mp ((hcell k hk).choose_spec.2.1 hpk') with ⟨d, hd, hpd⟩
    exact mem_iUnion₂.mpr ⟨d, Finset.mem_biUnion.mpr ⟨k, hk, by simpa [hk] using hd⟩, hpd⟩
  have hcard_le : (D.card : ℝ) ≤ K_real * (ε : ℝ)⁻¹ ^ (2 - α) := by
    have hinv1 : (1 : ℝ) ≤ (ε : ℝ)⁻¹ := one_le_inv₀ hε_pos |>.mpr hε_le1
    have hsum_nat : D.card ≤ ∑ k ∈ Finset.range (2 ^ n),
        (⌊setOsc f (ffDyadicCell a b n k) / ((ε : ℝ) / 2)⌋₊ + 1) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k hk ↦ ?_)
      simp only [hk, ↓reduceDIte]; exact (hcell k hk).choose_spec.2.2
    have hsum_real : (D.card : ℝ) ≤ ∑ k ∈ Finset.range (2 ^ n),
        (2 * setOsc f (ffDyadicCell a b n k) * (ε : ℝ)⁻¹ + 1) := by
      refine (Nat.cast_le.mpr hsum_nat).trans ?_
      push_cast; refine Finset.sum_le_sum fun k _ ↦ ?_
      have hfl := Nat.floor_le
        (div_nonneg (setOsc_nonneg f (ffDyadicCell a b n k)) (half_pos hε_pos).le)
      have hdiv : setOsc f (ffDyadicCell a b n k) / ((ε : ℝ) / 2) =
          2 * setOsc f (ffDyadicCell a b n k) * (ε : ℝ)⁻¹ := by ring
      linarith only [hfl, hdiv]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Finset.sum_mul, ← Finset.mul_sum] at hsum_real
    have hosc_sum : dyadicOscSum f a b n ≤ M * (max (2 * (b - a)) 1 * (ε : ℝ)⁻¹) ^ (1 - α) := by
      refine (hM_bound n).trans (mul_le_mul_of_nonneg_left ?_ hM_nonneg)
      exact Real.rpow_le_rpow (by positivity) hn_pow (sub_nonneg.mpr hα)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hosc_sum
    have hpow_comb : (ε : ℝ)⁻¹ * (ε : ℝ)⁻¹ ^ (1 - α) = (ε : ℝ)⁻¹ ^ (2 - α) := by
      conv_lhs => lhs; rw [← Real.rpow_one (ε : ℝ)⁻¹]
      rw [← Real.rpow_add (inv_pos.mpr hε_pos)]; congr 1; ring
    have h2n_le : (2 : ℝ) ^ n ≤ max (2 * (b - a)) 1 * (ε : ℝ)⁻¹ ^ (2 - α) := by
      have hr : (ε : ℝ)⁻¹ ≤ (ε : ℝ)⁻¹ ^ (2 - α) :=
        (Real.rpow_one (ε : ℝ)⁻¹).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hinv1 hs_ge1)
      exact hn_pow.trans (mul_le_mul_of_nonneg_left hr (by positivity))
    have hsum_rew : (D.card : ℝ) ≤ 2 * dyadicOscSum f a b n * (ε : ℝ)⁻¹ + (2 : ℝ) ^ n := by
      simpa [dyadicOscSum, mul_assoc] using hsum_real
    calc (D.card : ℝ) ≤ 2 * dyadicOscSum f a b n * (ε : ℝ)⁻¹ + (2 : ℝ) ^ n := hsum_rew
      _ ≤ 2 * (M * ((max (2 * (b - a)) 1) ^ (1 - α) * (ε : ℝ)⁻¹ ^ (1 - α))) * (ε : ℝ)⁻¹ +
            max (2 * (b - a)) 1 * (ε : ℝ)⁻¹ ^ (2 - α) := by gcongr
      _ = 2 * M * (max (2 * (b - a)) 1) ^ (1 - α) * ((ε : ℝ)⁻¹ * (ε : ℝ)⁻¹ ^ (1 - α)) +
            max (2 * (b - a)) 1 * (ε : ℝ)⁻¹ ^ (2 - α) := by ring
      _ = K_real * (ε : ℝ)⁻¹ ^ (2 - α) := by rw [hpow_comb]; dsimp [K_real]; ring
  have hcov_card : Metric.coveringNumber ε (graphOn f (Icc a b)) ≤ D.card :=
    ((Metric.isCover_iff_subset_iUnion_closedBall.mpr fun _ hx ↦ by
      simpa using hD_cov hx).coveringNumber_le_encard hDA).trans_eq
      (Set.encard_coe_eq_coe_finsetCard D)
  calc (Metric.coveringNumber ε (graphOn f (Icc a b)) : ℝ≥0∞) ≤ (D.card : ℝ≥0∞) :=
        ENat.toENNReal_mono hcov_card
    _ = ENNReal.ofReal (D.card : ℝ) := (ENNReal.ofReal_natCast D.card).symm
    _ ≤ ENNReal.ofReal (K_real * (ε : ℝ)⁻¹ ^ (2 - α)) := ENNReal.ofReal_le_ofReal hcard_le
    _ = ↑(K * ε⁻¹ ^ (s : ℝ)) := by
        rw [← Real.coe_toNNReal K_real (by positivity), ← Real.coe_toNNReal (2 - α) (by linarith)]
        change ENNReal.ofReal ((K : ℝ) * (ε : ℝ)⁻¹ ^ (s : ℝ)) = _
        rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal, ← NNReal.coe_inv,
          ← NNReal.coe_rpow, ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]

/-- If `a < b`, `ContinuousOn f (Icc a b)`, and `graphOn f (Icc a b)` has `(C, s)`-box scaling
with `s < 2 - α` (`α < 1`), then `2 ^ (n * (α - 1)) * dyadicOscSum f a b n` is bounded above. -/
theorem bddAbove_dyadicOscSum_of_hasBoxScaling {f : ℝ → ℝ} {a b α : ℝ} {C s : ℝ≥0}
    (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hC : Metric.HasBoxScaling C s (graphOn f (Icc a b))) (hs : (s : ℝ) < 2 - α) :
    BddAbove (Set.range fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) * (α - 1)) * dyadicOscSum f a b n) := by
  classical
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt ((b - a) / 3) one_lt_two
  let B₀ : ℝ := 4 * (C : ℝ) * ((b - a) / 3) ^ (1 - (s : ℝ))
  have h_large : ∀ n ≥ N₀, (2 : ℝ) ^ ((n : ℝ) * (α - 1)) * dyadicOscSum f a b n ≤ B₀ := by
    intro n hn
    have h2n_ge : (b - a) / 3 ≤ (2 : ℝ) ^ n :=
      hN₀.le.trans (pow_le_pow_right₀ one_le_two hn)
    let ε_real : ℝ := (b - a) / (3 * (2 : ℝ) ^ n)
    have hε_pos : 0 < ε_real := div_pos hba (by positivity)
    have hε_le1 : ε_real ≤ 1 := by
      dsimp [ε_real]; rw [div_le_one (by positivity)]; linarith
    let ε : ℝ≥0 := Real.toNNReal ε_real
    have hε_coe : (ε : ℝ) = ε_real := Real.coe_toNNReal ε_real hε_pos.le
    have hε_cov := hC.2 (Real.toNNReal_pos.mpr hε_pos) (by exact_mod_cast hε_coe.le.trans hε_le1)
    have hcov_ne_top : Metric.coveringNumber ε (graphOn f (Icc a b)) ≠ ⊤ := fun htop ↦ by
      dsimp [ε] at htop; rw [htop] at hε_cov
      exact ENNReal.coe_ne_top (top_le_iff.mp hε_cov)
    have hD_min := Metric.finite_minimalCover (ε := ε) (A := graphOn f (Icc a b))
    let D : Finset (ℝ × ℝ) := hD_min.toFinset
    have hD_cov : graphOn f (Icc a b) ⊆ ⋃ d ∈ D, Metric.closedBall d (ε : ℝ) := by
      intro p hp
      rcases mem_iUnion₂.mp (Metric.isCover_iff_subset_iUnion_closedBall.mp
        (Metric.isCover_minimalCover hcov_ne_top) hp) with ⟨d, hd, hpd⟩
      exact mem_iUnion₂.mpr ⟨d, hD_min.mem_toFinset.mpr hd, hpd⟩
    have hD_card : (D.card : ℝ) ≤ (C : ℝ) * ε_real⁻¹ ^ (s : ℝ) := by
      have h1 : (D.card : ℕ∞) = Metric.coveringNumber ε (graphOn f (Icc a b)) := by
        rw [← Set.encard_coe_eq_coe_finsetCard, hD_min.coe_toFinset,
          Metric.encard_minimalCover hcov_ne_top]
      have h2 : ((Metric.coveringNumber ε (graphOn f (Icc a b))).toNat : ℝ≥0) ≤
          C * ε⁻¹ ^ (s : ℝ) := by
        have hε_cov' := hε_cov; rw [← ENat.natCast_toNat hcov_ne_top] at hε_cov'
        rw [← ENNReal.coe_le_coe, ENNReal.coe_natCast]; exact hε_cov'
      have h3 : (D.card : ℝ) = ((Metric.coveringNumber ε (graphOn f (Icc a b))).toNat : ℝ) := by
        exact_mod_cast ENat.natCast_toNat hcov_ne_top ▸ congrArg ENat.toNat h1
      rw [h3]; exact_mod_cast (NNReal.coe_le_coe.mpr h2).trans_eq (by simp [hε_coe])
    let Dk : ℕ → Finset (ℝ × ℝ) := fun k ↦
      D.filter fun d ↦ (Metric.closedBall d (ε : ℝ) ∩ (ffDyadicCell a b n k ×ˢ univ)).Nonempty
    have hDk_osc : ∀ k < 2 ^ n,
        setOsc f (ffDyadicCell a b n k) ≤ ((Dk k).card : ℝ) * (2 * ε_real) := by
      intro k hk
      have hsub := ffDyadicCell_subset_Icc hab.le hk
      have hne := ffDyadicCell_nonempty hab.le n k
      have hbdd := bdd_image_of_continuousOn_Icc hf hsub
      have hS_comp : IsCompact (ffDyadicCell a b n k) := isCompact_Icc
      obtain ⟨t_max, ht_max, hmax⟩ := hS_comp.exists_isMaxOn hne (hf.mono hsub)
      obtain ⟨t_min, ht_min, hmin⟩ := hS_comp.exists_isMinOn hne (hf.mono hsub)
      have hosc_eq : setOsc f (ffDyadicCell a b n k) = f t_max - f t_min := by
        dsimp [setOsc]; split_ifs with hcond
        swap; · exact (hcond ⟨hne, hbdd.1, hbdd.2⟩).elim
        have hs1 : sSup (f '' ffDyadicCell a b n k) = f t_max :=
          le_antisymm (csSup_le (hne.image f) fun _ ⟨t, ht, hft⟩ ↦ hft ▸ hmax ht)
            (le_csSup hbdd.1 ⟨t_max, ht_max, rfl⟩)
        have hs2 : sInf (f '' ffDyadicCell a b n k) = f t_min :=
          le_antisymm (csInf_le hbdd.2 ⟨t_min, ht_min, rfl⟩)
            (le_csInf (hne.image f) fun _ ⟨t, ht, hft⟩ ↦ hft ▸ hmin ht)
        rw [hs1, hs2]
      have h_iv : Icc (f t_min) (f t_max) ⊆ f '' ffDyadicCell a b n k := by
        have himg := isPreconnected_Icc.image f (hf.mono hsub)
        exact himg.Icc_subset ⟨t_min, ht_min, rfl⟩ ⟨t_max, ht_max, rfl⟩
      have hfJ_sub : f '' ffDyadicCell a b n k ⊆
          ⋃ d ∈ Dk k, Icc (d.2 - ε_real) (d.2 + ε_real) := by
        rintro _ ⟨t, htJ, rfl⟩
        rcases mem_iUnion₂.mp (hD_cov ((mem_graphOn (x := (t, f t))).mpr
          ⟨hsub htJ, rfl⟩)) with ⟨d, hdD, hball⟩
        have hd_k : d ∈ Dk k := Finset.mem_filter.mpr ⟨hdD, ⟨(t, f t), hball, htJ, trivial⟩⟩
        rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq,
          abs_le, abs_le, hε_coe] at hball
        exact mem_iUnion₂.mpr ⟨d, hd_k, by linarith [hball.2.1], by linarith [hball.2.2]⟩
      have hvol_le : volume (Icc (f t_min) (f t_max)) ≤
          ∑ d ∈ Dk k, volume (Icc (d.2 - ε_real) (d.2 + ε_real)) :=
        (measure_mono (h_iv.trans hfJ_sub)).trans (measure_biUnion_finset_le _ _)
      have hvol_rhs : (∑ d ∈ Dk k, volume (Icc (d.2 - ε_real) (d.2 + ε_real))) =
          ENNReal.ofReal (((Dk k).card : ℝ) * (2 * ε_real)) := by
        have hterm : ∀ d : ℝ × ℝ, volume (Icc (d.2 - ε_real) (d.2 + ε_real)) =
            ENNReal.ofReal (2 * ε_real) := fun d ↦ by rw [Real.volume_Icc]; congr 1; ring
        simp only [hterm, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      rw [Real.volume_Icc, hvol_rhs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol_le
      rw [hosc_eq]
      exact hvol_le
    have hdisj : ∀ {k₁ k₂ : ℕ}, k₁ + 2 ≤ k₂ → Disjoint (Dk k₁) (Dk k₂) := by
      intro k₁ k₂ hk12; rw [Finset.disjoint_left]; intro d hd₁ hd₂
      rcases (Finset.mem_filter.mp hd₁).2 with ⟨p₁, hp₁_ball, hp₁_J, _⟩
      rcases (Finset.mem_filter.mp hd₂).2 with ⟨p₂, hp₂_ball, hp₂_J, _⟩
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le, hε_coe]
        at hp₁_ball hp₂_ball
      have hp12 : p₂.1 - p₁.1 ≤ 2 * ε_real := by linarith [hp₁_ball.1.1, hp₂_ball.1.2]
      have hk12_real : (k₁ : ℝ) + 2 ≤ k₂ := by exact_mod_cast hk12
      have hgap : 3 * ε_real ≤ p₂.1 - p₁.1 := by
        have h1 := hp₁_J.2; have h2 := hp₂_J.1
        have h3 : ((k₁ : ℝ) + 1) * (b - a) / (2 : ℝ) ^ n + 3 * ε_real ≤
            (k₂ : ℝ) * (b - a) / (2 : ℝ) ^ n := by
          have : 3 * ε_real = (b - a) / (2 : ℝ) ^ n := by dsimp [ε_real]; ring
          rw [this, ← add_div, ← add_one_mul]
          gcongr; linarith
        linarith
      linarith
    have hsum_even_odd : ∀ (p : ℕ → Prop) [DecidablePred p],
        (∀ k₁ ∈ (Finset.range (2 ^ n)).filter p, ∀ k₂ ∈ (Finset.range (2 ^ n)).filter p,
          k₁ ≠ k₂ → Disjoint (Dk k₁) (Dk k₂)) →
        ∑ k ∈ (Finset.range (2 ^ n)).filter p, (Dk k).card ≤ D.card := by
      intro p _ hp_disj
      rw [← Finset.card_biUnion (fun k₁ hk₁ k₂ hk₂ hne ↦ hp_disj k₁ hk₁ k₂ hk₂ hne)]
      exact Finset.card_le_card fun d hd ↦
        (Finset.mem_filter.mp (Finset.mem_biUnion.mp hd).choose_spec.2).1
    have heven : ∑ k ∈ (Finset.range (2 ^ n)).filter Even, (Dk k).card ≤ D.card := by
      refine hsum_even_odd Even fun k₁ hk₁ k₂ hk₂ hne ↦ ?_
      rcases (Finset.mem_filter.mp hk₁).2 with ⟨m₁, rfl⟩
      rcases (Finset.mem_filter.mp hk₂).2 with ⟨m₂, rfl⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hdisj (by omega)
      · exact (hdisj (by omega)).symm
    have hodd : ∑ k ∈ (Finset.range (2 ^ n)).filter (fun k ↦ ¬ Even k), (Dk k).card ≤ D.card := by
      refine hsum_even_odd (fun k ↦ ¬ Even k) fun k₁ hk₁ k₂ hk₂ hne ↦ ?_
      have h1 := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hk₁).2
      have h2 := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hk₂).2
      rcases h1 with ⟨m₁, rfl⟩; rcases h2 with ⟨m₂, rfl⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hdisj (by omega)
      · exact (hdisj (by omega)).symm
    have hsum_all_card : ∑ k ∈ Finset.range (2 ^ n), (Dk k).card ≤ 2 * D.card := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 ^ n)) Even fun k ↦ (Dk k).card,
        two_mul]
      exact Nat.add_le_add heven hodd
    have hosc_le_D : dyadicOscSum f a b n ≤ 4 * ε_real * (D.card : ℝ) := by
      calc dyadicOscSum f a b n
          ≤ ∑ k ∈ Finset.range (2 ^ n), ((Dk k).card : ℝ) * (2 * ε_real) :=
            Finset.sum_le_sum fun k hk ↦ hDk_osc k (Finset.mem_range.mp hk)
        _ = (∑ k ∈ Finset.range (2 ^ n), ((Dk k).card : ℝ)) * (2 * ε_real) := by
            rw [Finset.sum_mul]
        _ ≤ (2 * (D.card : ℝ)) * (2 * ε_real) := by
            gcongr; exact_mod_cast hsum_all_card
        _ = 4 * ε_real * (D.card : ℝ) := by ring
    have hpow_comb : ε_real * ε_real⁻¹ ^ (s : ℝ) =
        ((b - a) / 3) ^ (1 - (s : ℝ)) * (2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) - 1)) := by
      have h1 : ε_real * ε_real⁻¹ ^ (s : ℝ) = ε_real ^ (1 - (s : ℝ)) := by
        rw [Real.inv_rpow hε_pos.le, ← Real.rpow_neg hε_pos.le]
        conv_lhs => lhs; rw [← Real.rpow_one ε_real]
        rw [← Real.rpow_add hε_pos]; rfl
      have h2 : ε_real = ((b - a) / 3) * (2 : ℝ) ^ (-(n : ℝ)) := by
        dsimp [ε_real]; rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]; ring
      rw [h1, h2, Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos zero_lt_two _).le,
        ← Real.rpow_mul zero_le_two]
      congr 2; ring
    have hexp_neg : (2 : ℝ) ^ ((n : ℝ) * (α - 1 + ((s : ℝ) - 1))) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos one_le_two ?_
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (by linarith)
    calc (2 : ℝ) ^ ((n : ℝ) * (α - 1)) * dyadicOscSum f a b n
        ≤ (2 : ℝ) ^ ((n : ℝ) * (α - 1)) * (4 * ε_real * ((C : ℝ) * ε_real⁻¹ ^ (s : ℝ))) := by
          gcongr; exact hosc_le_D.trans (mul_le_mul_of_nonneg_left hD_card (by positivity))
      _ = B₀ * (2 : ℝ) ^ ((n : ℝ) * (α - 1 + ((s : ℝ) - 1))) := by
          have hadd : (2 : ℝ) ^ ((n : ℝ) * (α - 1)) * (2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) - 1)) =
              (2 : ℝ) ^ ((n : ℝ) * (α - 1 + ((s : ℝ) - 1))) := by
            rw [← Real.rpow_add zero_lt_two]; congr 1; ring
          calc (2 : ℝ) ^ ((n : ℝ) * (α - 1)) * (4 * ε_real * ((C : ℝ) * ε_real⁻¹ ^ (s : ℝ)))
              = 4 * (C : ℝ) * (ε_real * ε_real⁻¹ ^ (s : ℝ)) * (2 : ℝ) ^ ((n : ℝ) * (α - 1)) := by
                ring
            _ = 4 * (C : ℝ) * (((b - a) / 3) ^ (1 - (s : ℝ)) *
                  (2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) - 1))) * (2 : ℝ) ^ ((n : ℝ) * (α - 1)) := by
                rw [hpow_comb]
            _ = B₀ * ((2 : ℝ) ^ ((n : ℝ) * (α - 1)) * (2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) - 1))) := by
                dsimp [B₀]; ring
            _ = B₀ * (2 : ℝ) ^ ((n : ℝ) * (α - 1 + ((s : ℝ) - 1))) := by rw [hadd]
      _ ≤ B₀ * 1 := mul_le_mul_of_nonneg_left hexp_neg (by dsimp [B₀]; positivity)
      _ = B₀ := mul_one B₀
  rcases eq_or_ne N₀ 0 with rfl | hN₀_ne
  · exact ⟨B₀, fun _ ⟨n, hn⟩ ↦ hn ▸ h_large n (Nat.zero_le n)⟩
  · have hS_ne : (Finset.range N₀).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hN₀_ne)⟩
    let supPre : ℝ := (Finset.range N₀).sup' hS_ne
      (fun (m : ℕ) ↦ (2 : ℝ) ^ ((m : ℝ) * (α - 1)) * dyadicOscSum f a b m)
    refine ⟨max supPre B₀, fun _ ⟨n, hn⟩ ↦ hn ▸ ?_⟩
    by_cases hlt : n < N₀
    · exact (Finset.le_sup' (fun (m : ℕ) ↦ (2 : ℝ) ^ ((m : ℝ) * (α - 1)) * dyadicOscSum f a b m)
        (Finset.mem_range.mpr hlt)).trans (le_max_left _ _)
    · exact (h_large n (not_lt.mp hlt)).trans (le_max_right _ _)

/-- **Falconer–Fraser Proposition 3.4 (Dyadic Oscillation Characterization)**: for `a < b`,
`0 ≤ β ≤ 1`, and `ContinuousOn f (Icc a b)`,
`upperBoxDim (graphOn f (Icc a b)) ≤ ENNReal.ofReal (1 + β)` if and only if for every
`α < 1 - β`, `2 ^ (n * (α - 1)) * dyadicOscSum f a b n` is bounded above in `n`. -/
theorem upperBoxDim_graphOn_Icc_le_iff_forall_bddAbove_dyadicOscSum {f : ℝ → ℝ} {a b β : ℝ}
    (hab : a < b) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hf : ContinuousOn f (Icc a b)) :
    Metric.upperBoxDim (graphOn f (Icc a b)) ≤ ENNReal.ofReal (1 + β) ↔
      ∀ α < 1 - β, BddAbove (Set.range fun n : ℕ ↦
        (2 : ℝ) ^ ((n : ℝ) * (α - 1)) * dyadicOscSum f a b n) := by
  constructor
  · intro hdim α hα
    have hlt : Metric.upperBoxDim (graphOn f (Icc a b)) < ENNReal.ofReal (2 - α) :=
      hdim.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith))
    obtain ⟨s, hs_lt, C, hC⟩ := Metric.exists_hasBoxScaling_of_upperBoxDim_lt hlt
    have hs_real : (s : ℝ) < 2 - α :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp
        (by simpa [ENNReal.ofReal_coe_nnreal] using hs_lt)
    exact bddAbove_dyadicOscSum_of_hasBoxScaling hab hf hC hs_real
  · intro hforall
    rcases eq_or_lt_of_le hβ1 with rfl | _
    · exact (upperBoxDim_graphOn_Icc_le_two_of_continuousOn hf).trans (by norm_num)
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      let α : ℝ := 1 - β - min ((ε : ℝ) / 2) ((1 - β) / 2 + 1)
      have hα_lt : α < 1 - β := by
        have : 0 < min ((ε : ℝ) / 2) ((1 - β) / 2 + 1) :=
          lt_min (half_pos (NNReal.coe_pos.mpr hε)) (by linarith)
        linarith
      have hα1 : α ≤ 1 := by
        have : 0 ≤ min ((ε : ℝ) / 2) ((1 - β) / 2 + 1) :=
          le_min (half_pos (NNReal.coe_pos.mpr hε)).le (by linarith)
        linarith
      have hdim :=
        upperBoxDim_graphOn_Icc_le_of_bddAbove_dyadicOscSum hab.le hα1 hf (hforall α hα_lt)
      refine hdim.trans ?_
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by linarith) ε.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal
        (by dsimp [α]; linarith [min_le_left ((ε : ℝ) / 2) ((1 - β) / 2 + 1)])

/-- **Falconer–Fraser Proposition 3.4 ($V_\alpha$ Space Characterization)**: for `a < b`,
`0 ≤ β ≤ 1`, and `ContinuousOn f (Icc a b)`,
`upperBoxDim (graphOn f (Icc a b)) ≤ ENNReal.ofReal (1 + β)` if and only if the restriction of
`f` to `[a, b]` lies in `FalconerFraserSpace a b α` for every `α < 1 - β`. -/
theorem upperBoxDim_graphOn_Icc_le_iff_forall_falconerFraserSpace {f : ℝ → ℝ} {a b β : ℝ}
    (hab : a < b) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hf : ContinuousOn f (Icc a b)) :
    Metric.upperBoxDim (graphOn f (Icc a b)) ≤ ENNReal.ofReal (1 + β) ↔
      ∀ α < 1 - β,
        ∃ g : FalconerFraserSpace a b α, ∀ x (hx : x ∈ Icc a b), g ⟨x, hx⟩ = f x := by
  rw [upperBoxDim_graphOn_Icc_le_iff_forall_bddAbove_dyadicOscSum hab hβ0 hβ1 hf]
  exact forall₂_congr fun α _ ↦ (mem_falconerFraserSpace_iff hab.le hf).symm

end FalconerFraserProp34

end MeasureTheory
