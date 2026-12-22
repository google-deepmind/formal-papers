module

public import PaperLib.MeasureTheory.Measure.BoundedCaratheodory
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Encodable
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.AddContent
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Balder's Compactness Theorems in the Weak-Strong Topology

Building on `PaperLib.MeasureTheory.Measure.BoundedCaratheodory`, this module establishes
Balder's sequential and topological relative $ws$-compactness theorems (Balder 2001, Theorems 2.5
and 5.2) on product spaces $X \times A$ with compact Polish fiber $A$, together with the
disintegration compactness criterion for semidirect products $\nu_i \otimes \kappa_i$, together
with concrete examples on $\mathbb{N} \times \mathrm{Bool}$ and
$\mathbb{N} \times \mathrm{Unit}$ illustrating compactness and the necessity of the hypotheses.

## Main declarations

- `MeasureTheory.seq_relCompact_weakStrong_of_fst_setwise`: Balder's sequential relative
  $ws$-compactness theorem (Balder 2001, Theorem 2.5).
- `MeasureTheory.isCompact_closure_weakStrong_of_fst_setwise`: Balder's topological relative
  $ws$-compactness theorem (Balder 2001, Theorem 5.2).
- `MeasureTheory.isCompact_closure_weakStrong_compProd_iff_fst_setwise`: disintegration
  compactness criterion for semidirect product measures $\nu_i \otimes \kappa_i$.
- `MeasureTheory.exists_isCompact_closure_weakStrong_dyadicDirac_nat_bool`,
  `MeasureTheory.dirac_nat_unit_massBdd_and_not_isCompact_closure_weakStrong`,
  `MeasureTheory.unbounded_diracZero_nat_unit_not_isCompact_closure_weakStrong`: concrete examples
  illustrating compactness and the sharpness of the marginal hypotheses.

## References

* François Dufour, Tomás Prieto-Rumeau, *Absorbing Markov Decision Processes*, arXiv:2309.07059
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal Topology Function BoundedContinuousFunction

namespace MeasureTheory

/-! ### 1. Markov kernel reconstruction and Carathéodory partition approximation -/

section KernelReconstructionAndApproximation

/-- Cantor diagonal extraction across a countable family of sequences in topological spaces. -/
private lemma exists_diagonal_subseq {E : ℕ → Type*} [∀ m, TopologicalSpace (E m)]
    (u : ∀ m : ℕ, ℕ → E m)
    (h_ext : ∀ (m : ℕ) (φ : ℕ → ℕ), StrictMono φ →
      ∃ (y : E m) (ψ : ℕ → ℕ), StrictMono ψ ∧ Tendsto (fun j ↦ u m (φ (ψ j))) atTop (𝓝 y)) :
    ∃ (l : ∀ m : ℕ, E m) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ m : ℕ, Tendsto (fun j ↦ u m (φ j)) atTop (𝓝 (l m)) := by
  have step (m : ℕ) (p : {φ : ℕ → ℕ // StrictMono φ}) :
      ∃ (y : E m) (φ' : ℕ → ℕ), StrictMono φ' ∧
        (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ φ' = p.val ∘ ψ) ∧ Tendsto (fun j ↦ u m (φ' j)) atTop (𝓝 y) :=
    let ⟨y, ψ, hψ_mono, hψ_lim⟩ := h_ext m p.val p.property
    ⟨y, p.val ∘ ψ, p.property.comp hψ_mono, ⟨ψ, hψ_mono, rfl⟩, hψ_lim⟩
  let chain : ℕ → {φ : ℕ → ℕ // StrictMono φ} := Nat.rec ⟨id, strictMono_id⟩ fun m p ↦
    ⟨Classical.choose (Classical.choose_spec (step m p)),
      (Classical.choose_spec (Classical.choose_spec (step m p))).1⟩
  let l : ∀ m : ℕ, E m := fun m ↦ Classical.choose (step m (chain m))
  have hchain_succ (m : ℕ) :
      (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (chain (m + 1)).val = (chain m).val ∘ ψ) ∧
        Tendsto (fun j ↦ u m ((chain (m + 1)).val j)) atTop (𝓝 (l m)) :=
    (Classical.choose_spec (Classical.choose_spec (step m (chain m)))).2
  have hchain_add (m d : ℕ) :
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (chain (m + d)).val = (chain m).val ∘ ψ := by
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨ψ₁, hψ₁, h₁⟩ := ih; obtain ⟨ψ₂, hψ₂, h₂⟩ := (hchain_succ (m + d)).1
      exact ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, by rw [← Nat.add_assoc, h₂, h₁, Function.comp_assoc]⟩
  let φ : ℕ → ℕ := fun k ↦ (chain k).val k
  have hφ_mono : StrictMono φ := fun k l hkl ↦ by
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, l = (k + 1) + d := ⟨l - (k + 1), by omega⟩
    obtain ⟨ψ₁, hψ₁_mono, hψ₁_eq⟩ := (hchain_succ k).1
    obtain ⟨ψ₂, hψ₂_mono, hψ₂_eq⟩ := hchain_add (k + 1) d
    have h1 : (chain k).val k ≤ (chain (k + 1)).val k := by
      rw [hψ₁_eq]; exact (chain k).property.monotone (hψ₁_mono.id_le k)
    have h2 : (chain (k + 1)).val k < (chain ((k + 1) + d)).val ((k + 1) + d) := by
      rw [hψ₂_eq]; exact (chain (k + 1)).property
        (lt_of_lt_of_le (by omega : k < (k + 1) + d) (hψ₂_mono.id_le ((k + 1) + d)))
    exact h1.trans_lt h2
  refine ⟨l, φ, hφ_mono, fun m ↦ tendsto_atTop'.2 fun U hU ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := tendsto_atTop'.1 (hchain_succ m).2 U hU
  refine ⟨max N₀ (m + 1), fun k hk ↦ ?_⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, k = (m + 1) + d := ⟨k - (m + 1), by omega⟩
  obtain ⟨ψ, hψ_mono, hψ_eq⟩ := hchain_add (m + 1) d
  rw [show φ k = (chain (m + 1)).val (ψ k) by
    change (chain k).val k = (chain (m + 1)).val (ψ k); rw [hd, hψ_eq]; rfl]
  exact hN₀ (ψ k) ((le_max_left N₀ (m + 1)).trans (hk.trans (hψ_mono.id_le k)))

private lemma exists_dense_continuousMap_zero_one (A : Type*) [TopologicalSpace A]
    [CompactSpace A] [PolishSpace A] : ∃ g : ℕ → C(A, ℝ), DenseRange g ∧ g 0 = 1 := by
  obtain ⟨g₀, hg₀⟩ := TopologicalSpace.exists_dense_seq C(A, ℝ)
  refine ⟨Nat.rec 1 (fun n _ ↦ g₀ n), ?_, rfl⟩
  rw [denseRange_iff_closure_range, ← univ_subset_iff, ← hg₀.closure_eq]
  exact closure_mono (by rintro _ ⟨n, rfl⟩; exact ⟨n + 1, rfl⟩)

private lemma exists_measurable_partition_approx_boundedCaratheodory {X A : Type*}
    [MeasurableSpace X] [TopologicalSpace A] [CompactSpace A] [PolishSpace A]
    (f : BoundedCaratheodory X A) {g : ℕ → C(A, ℝ)} (hg : DenseRange g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : ℕ → Set X, (∀ m : ℕ, MeasurableSet (D m)) ∧ Pairwise (Disjoint on D) ∧
      (⋃ m : ℕ, D m) = Set.univ ∧ ∀ m : ℕ, ∀ x ∈ D m, ∀ a : A, |f x a - g m a| ≤ δ := by
  rcases isEmpty_or_nonempty A with _ | _
  · refine ⟨fun m ↦ if m = 0 then Set.univ else ∅, fun m ↦ by dsimp; split_ifs <;> simp,
      fun m n hmn ↦ by
        dsimp [Function.onFun]
        by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn] at hmn ⊢,
      by ext x; simp only [mem_iUnion, mem_univ, iff_true]; exact ⟨0, by simp⟩,
      fun _ _ _ a ↦ isEmptyElim a⟩
  · obtain ⟨d_A, hd_A⟩ := TopologicalSpace.exists_dense_seq A
    let E : ℕ → Set X := fun m ↦ ⋂ i : ℕ, {x : X | |f x (d_A i) - g m (d_A i)| ≤ δ}
    have hEm (m : ℕ) : MeasurableSet (E m) := MeasurableSet.iInter fun i ↦
      measurableSet_le ((f.measurable_left (d_A i)).sub measurable_const).norm measurable_const
    have hE_univ : (⋃ m : ℕ, E m) = Set.univ := by
      ext x; simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hg ⟨f x, f.continuous_right x⟩ δ hδ
      exact ⟨m, mem_iInter.mpr fun i ↦ (Real.dist_eq _ _ ▸ (ContinuousMap.dist_apply_le_dist
        (f := ⟨f x, f.continuous_right x⟩) (g := g m) (d_A i))).trans hm.le⟩
    let D : ℕ → Set X := fun m ↦ E m \ ⋃ j < m, E j
    refine ⟨D, fun m ↦ (hEm m).diff ((Set.finite_lt_nat m).measurableSet_biUnion fun j _ ↦ hEm j),
      (pairwise_disjoint_on _).2 fun i j hij ↦ disjoint_sdiff_right.mono_left
        (Set.sdiff_subset.trans (Set.subset_iUnion₂ (s := fun k (_ : k < j) ↦ E k) i hij)),
      ?_, fun m x hxD a ↦ ?_⟩
    · classical
      rw [← hE_univ]; ext x; simp only [D, mem_iUnion, Set.mem_sdiff, exists_prop]
      exact ⟨fun ⟨m, hm, _⟩ ↦ ⟨m, hm⟩,
        fun h ↦ ⟨Nat.find h, Nat.find_spec h, fun ⟨j, hj, hEj⟩ ↦ Nat.find_min h hj hEj⟩⟩
    · have hS : IsClosed {b : A | |f x b - g m b| ≤ δ} :=
        isClosed_le ((f.continuous_right x).sub (g m).continuous).abs continuous_const
      have hcl := hS.closure_subset_iff.mpr
        (fun b (hb : b ∈ Set.range d_A) ↦ let ⟨i, hi⟩ := hb; hi ▸ mem_iInter.1 hxD.1 i)
      rw [hd_A.closure_eq] at hcl; exact hcl (mem_univ a)

/-- Finite rational linear combination `∑ m, q_m * w m` indexed by `c : ℕ →₀ ℚ`. -/
private def linComb (w : ℕ → ℝ) (c : ℕ →₀ ℚ) : ℝ := c.sum fun m q ↦ (q : ℝ) * w m

private lemma linComb_zero (w : ℕ → ℝ) : linComb w 0 = 0 := Finsupp.sum_zero_index

private lemma linComb_single (w : ℕ → ℝ) (m : ℕ) (q : ℚ) :
    linComb w (Finsupp.single m q) = (q : ℝ) * w m := Finsupp.sum_single_index (by simp)

private lemma linComb_add (w : ℕ → ℝ) (c₁ c₂ : ℕ →₀ ℚ) :
    linComb w (c₁ + c₂) = linComb w c₁ + linComb w c₂ :=
  Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

private lemma linComb_sub (w : ℕ → ℝ) (c₁ c₂ : ℕ →₀ ℚ) :
    linComb w (c₁ - c₂) = linComb w c₁ - linComb w c₂ :=
  Finsupp.sum_sub_index (fun _ _ _ ↦ by push_cast; ring)

private lemma linComb_smul (w : ℕ → ℝ) (q : ℚ) (c : ℕ →₀ ℚ) :
    linComb w (q • c) = (q : ℝ) * linComb w c := by
  dsimp only [linComb]; rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by simp only [smul_eq_mul, Rat.cast_mul]; ring

private lemma finsupp_sum_smul_continuousMap_apply {A : Type*} [TopologicalSpace A]
    (g : ℕ → C(A, ℝ)) (c : ℕ →₀ ℚ) (a : A) :
    (c.sum fun m q ↦ (q : ℝ) • g m) a = linComb (fun m ↦ g m a) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp [linComb_zero]
  | add c₁ c₂ ih₁ ih₂ =>
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_smul]),
      add_apply, ih₁, ih₂, linComb_add]
  | single m q =>
    rw [Finsupp.sum_single_index (by simp), smul_apply, smul_eq_mul, linComb_single]

section RieszExtension

variable {A : Type*} [TopologicalSpace A] [CompactSpace A]
  {g : ℕ → C(A, ℝ)} (hg_dense : DenseRange g) (hg0 : g 0 = 1)
  {v : ℕ → ℝ} (hv0 : v 0 = 1)
  (hv_pos : ∀ c : ℕ →₀ ℚ, 0 ≤ c.sum (fun m q ↦ (q : ℝ) • g m) →
    0 ≤ c.sum (fun m q ↦ (q : ℝ) * v m))

include hg0 hv0 hv_pos in
private lemma dense_values_lip (m₁ m₂ : ℕ) : |v m₁ - v m₂| ≤ dist (g m₁) (g m₂) := by
  have hg0_apply (a : A) : g 0 a = 1 := by simp [hg0]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (lt_add_of_pos_right (dist (g m₁) (g m₂)) hε)
  have h_side (i j : ℕ) (hd : dist (g i) (g j) < (q : ℝ)) : v i - v j ≤ (q : ℝ) := by
    let c : ℕ →₀ ℚ := Finsupp.single j 1 - Finsupp.single i 1 + Finsupp.single 0 q
    have hGc : 0 ≤ c.sum fun m r ↦ (r : ℝ) • g m := fun a ↦ by
      change 0 ≤ (c.sum fun m r ↦ (r : ℝ) • g m) a
      rw [finsupp_sum_smul_continuousMap_apply]
      dsimp only [c]
      simp only [linComb_add, linComb_sub, linComb_single, Rat.cast_one, one_mul, hg0_apply,
        mul_one]
      have h := ContinuousMap.dist_apply_le_dist (f := g i) (g := g j) a
      rw [Real.dist_eq] at h; linarith [(le_abs_self (g i a - g j a)).trans h, hd.le]
    have hsum : linComb v c = v j - v i + (q : ℝ) := by
      dsimp only [c]
      simp only [linComb_add, linComb_sub, linComb_single, Rat.cast_one, one_mul, hv0, mul_one]
    dsimp only [linComb] at hsum
    linarith [hv_pos c hGc]
  rw [abs_sub_le_iff]
  exact ⟨(h_side m₁ m₂ hq_lo).trans hq_hi.le,
    (h_side m₂ m₁ (dist_comm (g m₂) (g m₁) ▸ hq_lo)).trans hq_hi.le⟩

private def rieszLimFun (v : ℕ → ℝ) (φ : C(A, ℝ)) : ℝ :=
  limUnder atTop (fun n : ℕ ↦ v (firstDenseIndex hg_dense n φ))

include hg0 hv0 hv_pos in
private lemma rieszLimFun_tendsto (φ : C(A, ℝ)) :
    Tendsto (fun n : ℕ ↦ v (firstDenseIndex hg_dense n φ))
      atTop (𝓝 (rieszLimFun hg_dense v φ)) := by
  let idx := firstDenseIndex hg_dense
  have hc : CauchySeq (fun n : ℕ ↦ v (idx n φ)) := Metric.cauchySeq_iff.2 fun ε hε ↦ by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / ε)
    refine ⟨N₁, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have h2 : dist (g (idx m φ)) (g (idx n φ)) < ((m : ℝ) + 1)⁻¹ + ((n : ℝ) + 1)⁻¹ :=
      (dist_triangle _ φ _).trans_lt (add_lt_add (dist_apply_firstDenseIndex_lt hg_dense m φ)
        (dist_comm φ _ ▸ dist_apply_firstDenseIndex_lt hg_dense n φ))
    have hlt {k : ℕ} (hk : N₁ ≤ k) : ((k : ℝ) + 1)⁻¹ < ε / 2 := by
      rw [inv_lt_comm₀ (by positivity) (half_pos hε), inv_div]
      have : 2 / ε < (k : ℝ) := hN₁.trans_le (Nat.cast_le.mpr hk); linarith
    linarith [dense_values_lip hg0 hv0 hv_pos (idx m φ) (idx n φ), hlt hm, hlt hn]
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

include hg0 hv0 hv_pos in
private lemma rieszLimFun_lip (φ ψ : C(A, ℝ)) :
    |rieszLimFun hg_dense v φ - rieszLimFun hg_dense v ψ| ≤ dist φ ψ := by
  let idx := firstDenseIndex hg_dense
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  refine le_of_tendsto_of_tendsto
    ((rieszLimFun_tendsto hg_dense hg0 hv0 hv_pos φ).sub
      (rieszLimFun_tendsto hg_dense hg0 hv0 hv_pos ψ)).abs
    (by simpa using tendsto_const_nhds.add (h0.add h0)) (Eventually.of_forall fun n ↦ ?_)
  have htri : dist (g (idx n φ)) (g (idx n ψ)) ≤
      dist φ ψ + (((n : ℝ) + 1)⁻¹ + ((n : ℝ) + 1)⁻¹) := by
    have h1 := dist_triangle (g (idx n φ)) φ (g (idx n ψ))
    have h2 := dist_triangle φ ψ (g (idx n ψ))
    have d1 := (dist_apply_firstDenseIndex_lt hg_dense n φ).le
    have d2 : dist ψ (g (idx n ψ)) ≤ ((n : ℝ) + 1)⁻¹ :=
      dist_comm (g (idx n ψ)) ψ ▸ (dist_apply_firstDenseIndex_lt hg_dense n ψ).le
    linarith
  exact (dense_values_lip hg0 hv0 hv_pos (idx n φ) (idx n ψ)).trans htri

include hg0 hv0 hv_pos in
private lemma rieszLimFun_finsupp_sum (c : ℕ →₀ ℚ) :
    rieszLimFun hg_dense v (c.sum fun m q ↦ (q : ℝ) • g m) = linComb v c := by
  let Gc : C(A, ℝ) := c.sum fun m q ↦ (q : ℝ) • g m
  let idx := firstDenseIndex hg_dense
  have hg0_apply (a : A) : g 0 a = 1 := by simp [hg0]
  refine tendsto_nhds_unique (rieszLimFun_tendsto hg_dense hg0 hv0 hv_pos Gc) ?_
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (g := fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) (fun n ↦ ?_)
    (by simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0)))
  rw [Real.dist_eq]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (lt_add_of_pos_right (((n : ℝ) + 1)⁻¹) hε)
  have h_side (s : ℚ) (hs : s = 1 ∨ s = -1) :
      (s : ℝ) * (v (idx n Gc) - linComb v c) ≤ (q : ℝ) := by
    let c' : ℕ →₀ ℚ := s • (c - Finsupp.single (idx n Gc) 1) + Finsupp.single 0 q
    have hGc' : 0 ≤ c'.sum fun m r ↦ (r : ℝ) • g m := fun a ↦ by
      change 0 ≤ (c'.sum fun m r ↦ (r : ℝ) • g m) a
      rw [finsupp_sum_smul_continuousMap_apply]
      have h1 : linComb (fun m ↦ g m a) c' = (s : ℝ) * (Gc a - g (idx n Gc) a) + (q : ℝ) := by
        dsimp only [c']
        simp only [linComb_add, linComb_smul, linComb_sub, linComb_single,
          Rat.cast_one, one_mul, hg0_apply, mul_one, Gc, finsupp_sum_smul_continuousMap_apply]
      rw [h1]
      have h := ContinuousMap.dist_apply_le_dist (f := g (idx n Gc)) (g := Gc) a
      rw [Real.dist_eq, abs_sub_comm] at h
      have hdiff := h.trans (dist_apply_firstDenseIndex_lt hg_dense n Gc).le
      rcases hs with rfl | rfl <;> simp only [Rat.cast_neg, Rat.cast_one, neg_mul, one_mul] <;>
        linarith [neg_le_abs (Gc a - g (idx n Gc) a), le_abs_self (Gc a - g (idx n Gc) a), hq_lo.le]
    have hsum : linComb v c' = (s : ℝ) * (linComb v c - v (idx n Gc)) + (q : ℝ) := by
      dsimp only [c']
      simp only [linComb_add, linComb_smul, linComb_sub, linComb_single,
        Rat.cast_one, one_mul, hv0, mul_one]
    dsimp only [linComb] at hsum ⊢
    linarith [hv_pos c' hGc']
  rw [abs_le]
  exact ⟨by have := h_side (-1) (Or.inr rfl); push_cast at this; linarith [hq_hi.le],
    by have := h_side 1 (Or.inl rfl); push_cast at this; linarith [hq_hi.le]⟩

include hg0 hv0 hv_pos in
private lemma rieszLimFun_apply_g (m : ℕ) : rieszLimFun hg_dense v (g m) = v m := by
  simpa [Finsupp.sum_single_index, linComb_single] using
    rieszLimFun_finsupp_sum hg_dense hg0 hv0 hv_pos (Finsupp.single m 1)

include hg0 hv0 hv_pos in
private lemma rieszLimFun_add (φ ψ : C(A, ℝ)) :
    rieszLimFun hg_dense v (φ + ψ) = rieszLimFun hg_dense v φ + rieszLimFun hg_dense v ψ := by
  let L : C(A, ℝ) → ℝ := rieszLimFun hg_dense v
  have hL_cont : Continuous L :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun ψ₁ ψ₂ ↦ by
      simpa [L, Real.dist_eq] using rieszLimFun_lip hg_dense hg0 hv0 hv_pos ψ₁ ψ₂).continuous
  have h_gg (m n : ℕ) : L (g m + g n) = L (g m) + L (g n) := by
    let c : ℕ →₀ ℚ := Finsupp.single m 1 + Finsupp.single n 1
    have hGc : (c.sum fun k q ↦ (q : ℝ) • g k) = g m + g n := by
      dsimp only [c]; rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_smul])]
      simp [Finsupp.sum_single_index]
    dsimp [L]; rw [← hGc, rieszLimFun_finsupp_sum hg_dense hg0 hv0 hv_pos, linComb_add,
      linComb_single, linComb_single, rieszLimFun_apply_g hg_dense hg0 hv0 hv_pos,
      rieszLimFun_apply_g hg_dense hg0 hv0 hv_pos]; simp
  have h_gψ (m : ℕ) : L (g m + ψ) = L (g m) + L ψ :=
    hg_dense.induction_on ψ (p := fun x ↦ L (g m + x) = L (g m) + L x)
      (isClosed_eq (hL_cont.comp (continuous_const.add continuous_id))
        (continuous_const.add hL_cont)) (h_gg m)
  exact hg_dense.induction_on φ (p := fun x ↦ L (x + ψ) = L x + L ψ)
    (isClosed_eq (hL_cont.comp (continuous_id.add continuous_const))
      (hL_cont.add continuous_const)) h_gψ

include hg0 hv0 hv_pos in
private lemma rieszLimFun_nonneg {φ : C(A, ℝ)} (hφ : 0 ≤ φ) : 0 ≤ rieszLimFun hg_dense v φ := by
  let idx := firstDenseIndex hg_dense
  have hg0_apply (a : A) : g 0 a = 1 := by simp [hg0]
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  refine ge_of_tendsto (by simpa using (rieszLimFun_tendsto hg_dense hg0 hv0 hv_pos φ).add h0)
    (Eventually.of_forall fun n ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (lt_add_of_pos_right (((n : ℝ) + 1)⁻¹) hε)
  let c : ℕ →₀ ℚ := Finsupp.single (idx n φ) 1 + Finsupp.single 0 q
  have hGc : 0 ≤ c.sum fun m r ↦ (r : ℝ) • g m := fun a ↦ by
    change 0 ≤ (c.sum fun m r ↦ (r : ℝ) • g m) a
    rw [finsupp_sum_smul_continuousMap_apply]; dsimp only [c]
    simp only [linComb_add, linComb_single, Rat.cast_one, one_mul, hg0_apply, mul_one]
    have h := ContinuousMap.dist_apply_le_dist (f := g (idx n φ)) (g := φ) a
    rw [Real.dist_eq, abs_sub_comm] at h
    have hd := ((le_abs_self (φ a - g (idx n φ) a)).trans h).trans
      (dist_apply_firstDenseIndex_lt hg_dense n φ).le
    have hφa : 0 ≤ φ a := hφ a; linarith [hq_lo.le]
  have hsum : linComb v c = v (idx n φ) + (q : ℝ) := by
    dsimp only [c]; simp only [linComb_add, linComb_single, Rat.cast_one, one_mul, hv0, mul_one]
  dsimp only [linComb] at hsum
  linarith [hv_pos c hGc, hq_hi.le]

include hg0 hv0 hv_pos in
private lemma rieszLimFun_smul (r : ℝ) (φ : C(A, ℝ)) :
    rieszLimFun hg_dense v (r • φ) = r * rieszLimFun hg_dense v φ := by
  let L : C(A, ℝ) → ℝ := rieszLimFun hg_dense v
  have hL_cont : Continuous L :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun ψ₁ ψ₂ ↦ by
      simpa [L, Real.dist_eq] using rieszLimFun_lip hg_dense hg0 hv0 hv_pos ψ₁ ψ₂).continuous
  have hL_q (q : ℚ) (ψ : C(A, ℝ)) : L ((q : ℝ) • ψ) = (q : ℝ) * L ψ := by
    have h_qg (m : ℕ) : L ((q : ℝ) • g m) = (q : ℝ) * L (g m) := by
      dsimp [L]; rw [← (Finsupp.sum_single_index (by simp) :
          ((Finsupp.single m q).sum fun k s ↦ (s : ℝ) • g k) = (q : ℝ) • g m),
        rieszLimFun_finsupp_sum hg_dense hg0 hv0 hv_pos, linComb_single,
        rieszLimFun_apply_g hg_dense hg0 hv0 hv_pos]
    exact hg_dense.induction_on ψ (p := fun x ↦ L ((q : ℝ) • x) = (q : ℝ) * L x)
      (isClosed_eq (hL_cont.comp (continuous_id.const_smul (q : ℝ)))
        (hL_cont.const_mul (q : ℝ))) h_qg
  exact Rat.denseRange_cast.induction_on r (p := fun s ↦ L (s • φ) = s * L φ)
    (isClosed_eq (hL_cont.comp (continuous_id.smul continuous_const))
      (continuous_id.mul_const (L φ))) (fun q ↦ hL_q q φ)

private def rieszPositiveLinearMapOfDense : CompactlySupportedContinuousMap A ℝ →ₚ[ℝ] ℝ where
  toFun φ := rieszLimFun hg_dense v ⟨φ, φ.continuous⟩
  map_add' φ ψ := rieszLimFun_add hg_dense hg0 hv0 hv_pos ⟨φ, φ.continuous⟩ ⟨ψ, ψ.continuous⟩
  map_smul' r φ := rieszLimFun_smul hg_dense hg0 hv0 hv_pos r ⟨φ, φ.continuous⟩
  monotone' φ ψ hle := by
    have hdiff := rieszLimFun_add hg_dense hg0 hv0 hv_pos ⟨φ, φ.continuous⟩
      ((⟨ψ, ψ.continuous⟩ : C(A, ℝ)) - ⟨φ, φ.continuous⟩)
    rw [add_sub_cancel] at hdiff
    have hpos : (0 : C(A, ℝ)) ≤ (⟨ψ, ψ.continuous⟩ : C(A, ℝ)) - ⟨φ, φ.continuous⟩ :=
      fun a ↦ sub_nonneg.mpr (hle a)
    linarith [rieszLimFun_nonneg hg_dense hg0 hv0 hv_pos hpos]

private lemma rieszPositiveLinearMapOfDense_apply_g (m : ℕ) :
    rieszPositiveLinearMapOfDense hg_dense hg0 hv0 hv_pos
      ⟨g m, HasCompactSupport.of_compactSpace (g m)⟩ = v m :=
  rieszLimFun_apply_g hg_dense hg0 hv0 hv_pos m

end RieszExtension

private lemma measurable_rieszMeasure_of_measurable_integral {X A : Type*} [MeasurableSpace X]
    [TopologicalSpace A] [CompactSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
    (Λ : X → (CompactlySupportedContinuousMap A ℝ →ₚ[ℝ] ℝ))
    (hΛ_meas : ∀ f : CompactlySupportedContinuousMap A ℝ, Measurable (fun x : X ↦ Λ x f))
    (hΛ_prob : ∀ x : X, IsProbabilityMeasure (RealRMK.rieszMeasure (Λ x))) :
    Measurable (fun x : X ↦ RealRMK.rieszMeasure (Λ x)) := by
  let μ_x : X → Measure A := fun x ↦ RealRMK.rieszMeasure (Λ x)
  have h_meas_int (f : C(A, ℝ)) : Measurable (fun x : X ↦ ∫ a : A, f a ∂μ_x x) := by
    simpa only [μ_x, ← RealRMK.integral_rieszMeasure, CompactlySupportedContinuousMap.coe_mk] using
      hΛ_meas ⟨f, HasCompactSupport.of_compactSpace f⟩
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  let _ : MetricSpace A := TopologicalSpace.metrizableSpaceMetric A
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ ↦ Measurable (fun x : X ↦ μ_x x t))
    BorelSpace.measurable_eq isPiSystem_isOpen
    (by simp only [measure_empty]; exact measurable_const)
    (fun U hU ↦ ?_) (fun E hEm hE ↦ ?_) (fun f h_disj hfm hf ↦ ?_) B hB
  · by_cases hUc : Uᶜ.Nonempty
    · let φ : ℕ → C(A, ℝ) := fun k ↦
        ⟨fun a ↦ min 1 (((k : ℝ) + 1) * Metric.infDist a Uᶜ),
          continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ))⟩
      have hφ_mono (a : A) : Monotone (fun k : ℕ ↦ φ k a) := fun m n hmn ↦
        min_le_min le_rfl (mul_le_mul_of_nonneg_right
          (by have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn; linarith) Metric.infDist_nonneg)
      have hφ_lim (a : A) : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (φ k a)) atTop
          (𝓝 (U.indicator (fun _ ↦ (1 : ℝ≥0∞)) a)) := by
        by_cases ha : a ∈ U
        · rw [Set.indicator_of_mem ha]
          have hpos : 0 < Metric.infDist a Uᶜ :=
            (hU.isClosed_compl.notMem_iff_infDist_pos hUc).mp (by simpa using ha)
          refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (1 / Metric.infDist a Uᶜ))
            fun k hk ↦ ?_
          have hm : 1 ≤ (k : ℝ) * Metric.infDist a Uᶜ :=
            (div_le_iff₀ hpos).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hk))
          simp [φ, min_eq_left (by nlinarith : 1 ≤ ((k : ℝ) + 1) * Metric.infDist a Uᶜ)]
        · rw [Set.indicator_of_notMem ha]; simp [φ, Metric.infDist_zero_of_mem (mem_compl ha)]
      have h_sup (x : X) : μ_x x U = ⨆ k : ℕ, ENNReal.ofReal (∫ a : A, φ k a ∂μ_x x) := by
        have h_lint := lintegral_tendsto_of_tendsto_of_monotone (μ := μ_x x)
          (fun k ↦ (ENNReal.measurable_ofReal.comp (φ k).continuous.measurable).aemeasurable)
          (Eventually.of_forall fun a k m hkm ↦ ENNReal.ofReal_le_ofReal (hφ_mono a hkm))
          (Eventually.of_forall hφ_lim)
        have h_eq_k (k : ℕ) :
            ∫⁻ a : A, ENNReal.ofReal (φ k a) ∂μ_x x = ENNReal.ofReal (∫ a : A, φ k a ∂μ_x x) :=
          (ofReal_integral_eq_lintegral_ofReal ((φ k).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace (φ k))) (Eventually.of_forall fun a ↦
              le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg))).symm
        have h_lint' :
            Tendsto (fun k : ℕ ↦ ENNReal.ofReal (∫ a : A, φ k a ∂μ_x x)) atTop
              (𝓝 (∫⁻ a : A, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) a ∂μ_x x)) :=
          h_lint.congr fun k ↦ h_eq_k k
        rw [lintegral_indicator hU.measurableSet, setLIntegral_const, one_mul] at h_lint'
        exact tendsto_nhds_unique h_lint'
          (tendsto_atTop_iSup fun m n hmn ↦ ENNReal.ofReal_le_ofReal (integral_mono
            ((φ m).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            ((φ n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (hφ_mono · hmn)))
      simp_rw [h_sup]
      exact Measurable.iSup fun k ↦ ENNReal.measurable_ofReal.comp (h_meas_int (φ k))
    · rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hUc; subst hUc
      have huniv : (fun x : X ↦ μ_x x Set.univ) = fun _ ↦ 1 := by
        ext x; have : IsProbabilityMeasure (μ_x x) := hΛ_prob x; exact measure_univ
      rw [huniv]; exact measurable_const
  · have hcompl : (fun x : X ↦ μ_x x Eᶜ) = fun x : X ↦ 1 - μ_x x E := by
      ext x; have : IsProbabilityMeasure (μ_x x) := hΛ_prob x
      rw [measure_compl hEm (measure_ne_top (μ_x x) E), measure_univ]
    rw [hcompl]; exact measurable_const.sub hE
  · have hunion : (fun x : X ↦ μ_x x (⋃ i : ℕ, f i)) = fun x : X ↦ ∑' i : ℕ, μ_x x (f i) := by
      ext x; exact measure_iUnion h_disj hfm
    rw [hunion]; exact Measurable.tsum hf

private lemma exists_isMarkovKernel_of_dense_ae_pos {X A : Type*}
    [MeasurableSpace X] [TopologicalSpace A] [CompactSpace A] [PolishSpace A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] {η : Measure X}
    {g : ℕ → C(A, ℝ)} (hg_dense : DenseRange g) (hg0 : g 0 = 1)
    {u : ℕ → X → ℝ} (hu_meas : ∀ m : ℕ, Measurable (u m))
    (hu0 : u 0 =ᵐ[η] fun _ ↦ (1 : ℝ))
    (hu_pos : ∀ c : ℕ →₀ ℚ, 0 ≤ c.sum (fun m q ↦ (q : ℝ) • g m) →
      0 ≤ᵐ[η] fun x : X ↦ linComb (fun m ↦ u m x) c) :
    ∃ κ : ProbabilityTheory.Kernel X A,
      ProbabilityTheory.IsMarkovKernel κ ∧
      ∀ m : ℕ, (fun x : X ↦ ∫ a : A, g m a ∂κ x) =ᵐ[η] u m := by
  classical
  have : Countable ℚ := Encodable.countable
  let a₀ : A := Classical.arbitrary A
  let PosQ : Set (ℕ →₀ ℚ) := {c : ℕ →₀ ℚ | 0 ≤ c.sum fun m q ↦ (q : ℝ) • g m}
  have h_ae_all : ∀ᵐ x ∂η, u 0 x = 1 ∧ ∀ c ∈ PosQ, 0 ≤ linComb (fun m ↦ u m x) c := by
    have h_pos_all : ∀ᵐ x ∂η, ∀ c ∈ PosQ, 0 ≤ linComb (fun m ↦ u m x) c := by
      rw [ae_all_iff]; intro c; by_cases hc : c ∈ PosQ
      · filter_upwards [hu_pos c hc] with x hx _; exact hx
      · exact Eventually.of_forall fun x hmem ↦ False.elim (hc hmem)
    filter_upwards [hu0, h_pos_all] with x hx0 hxpos; exact ⟨hx0, hxpos⟩
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.1 h_ae_all)
  have hx_good {x : X} (hx : x ∉ N) : u 0 x = 1 ∧ ∀ c ∈ PosQ, 0 ≤ linComb (fun m ↦ u m x) c := by
    by_contra hbad; exact hx (hN_sub hbad)
  let Λ_dirac : CompactlySupportedContinuousMap A ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun φ ↦ φ a₀, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, monotone' := fun _ _ hle ↦ hle a₀ }
  have hx_pos {x : X} (hx : x ∉ N) :
      ∀ c : ℕ →₀ ℚ, 0 ≤ c.sum (fun m q ↦ (q : ℝ) • g m) →
        0 ≤ c.sum (fun m q ↦ (q : ℝ) * u m x) :=
    fun c hc ↦ (hx_good hx).2 c hc
  let Λ : X → (CompactlySupportedContinuousMap A ℝ →ₚ[ℝ] ℝ) := fun x ↦
    if hx : x ∈ N then Λ_dirac
    else rieszPositiveLinearMapOfDense hg_dense hg0 (v := fun m ↦ u m x)
      (hx_good hx).1 (hx_pos hx)
  let idx : ℕ → C(A, ℝ) → ℕ := fun n φ ↦ firstDenseIndex hg_dense n φ
  have hΛ_meas (φ : CompactlySupportedContinuousMap A ℝ) : Measurable (fun x : X ↦ Λ x φ) := by
    let ψ : C(A, ℝ) := ⟨φ, φ.continuous⟩
    rw [show (fun x : X ↦ Λ x φ) =
        N.piecewise (fun _ ↦ φ a₀) (fun x ↦ limUnder atTop (fun n : ℕ ↦ u (idx n ψ) x)) by
      ext x; by_cases hx : x ∈ N <;> simp only [Λ, hx, ↓reduceDIte, Set.piecewise] <;> rfl]
    exact Measurable.piecewise hN_meas measurable_const
      (StronglyMeasurable.limUnder fun n ↦ (hu_meas (idx n ψ)).stronglyMeasurable).measurable
  have hΛ_prob (x : X) : IsProbabilityMeasure (RealRMK.rieszMeasure (Λ x)) := by
    refine ⟨?_⟩
    let one_cc : CompactlySupportedContinuousMap A ℝ :=
      ⟨1, HasCompactSupport.of_compactSpace (1 : C(A, ℝ))⟩
    have h1 : ∫ a : A, one_cc a ∂RealRMK.rieszMeasure (Λ x) = 1 := by
      rw [RealRMK.integral_rieszMeasure (Λ := Λ x)]
      by_cases hx : x ∈ N
      · simp only [Λ, hx, ↓reduceDIte]; rfl
      · simp only [Λ, hx, ↓reduceDIte]
        rw [show one_cc = ⟨g 0, HasCompactSupport.of_compactSpace (g 0)⟩ by
          ext a; simp [one_cc, hg0], rieszPositiveLinearMapOfDense_apply_g, (hx_good hx).1]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
      (by simpa [one_cc, Measure.real] using h1)
  refine ⟨⟨fun x ↦ RealRMK.rieszMeasure (Λ x),
    measurable_rieszMeasure_of_measurable_integral Λ hΛ_meas hΛ_prob⟩, ⟨hΛ_prob⟩, fun m ↦ ?_⟩
  filter_upwards [compl_mem_ae_iff.mpr hN_null] with x hx
  have hx' : x ∉ N := hx
  let gm_cc : CompactlySupportedContinuousMap A ℝ :=
    ⟨g m, HasCompactSupport.of_compactSpace (g m)⟩
  change ∫ a : A, gm_cc a ∂RealRMK.rieszMeasure (Λ x) = u m x
  rw [RealRMK.integral_rieszMeasure (Λ := Λ x) gm_cc]
  simp only [gm_cc, Λ, hx', ↓reduceDIte, rieszPositiveLinearMapOfDense_apply_g]

end KernelReconstructionAndApproximation

/-! ### 2. Balder's sequential and topological weak-strong compactness theorems -/

section BalderCompactness

private lemma integrable_linComb {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : ℕ → X → ℝ} (hu : ∀ m : ℕ, Integrable (u m) μ) (c : ℕ →₀ ℚ) :
    Integrable (fun x : X ↦ linComb (fun m ↦ u m x) c) μ := by
  induction c using Finsupp.induction_linear with
  | zero => simp [linComb_zero]
  | add c₁ c₂ ih₁ ih₂ => simp_rw [linComb_add]; exact ih₁.add ih₂
  | single m q => simp_rw [linComb_single]; exact (hu m).const_mul _

private lemma setIntegral_linComb {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : ℕ → X → ℝ} (hu : ∀ m : ℕ, Integrable (u m) μ) (s : Set X) (c : ℕ →₀ ℚ) :
    ∫ x in s, linComb (fun m ↦ u m x) c ∂μ = linComb (fun m ↦ ∫ x in s, u m x ∂μ) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp [linComb_zero]
  | add c₁ c₂ ih₁ ih₂ =>
    simp_rw [linComb_add]
    rw [integral_add (integrable_linComb hu c₁).integrableOn
      (integrable_linComb hu c₂).integrableOn, ih₁, ih₂]
  | single m q => simp_rw [linComb_single, integral_const_mul]

private lemma tendsto_linComb {u : ℕ → ℕ → ℝ} {l : ℕ → ℝ}
    (hu : ∀ m : ℕ, Tendsto (u m) atTop (𝓝 (l m))) (c : ℕ →₀ ℚ) :
    Tendsto (fun k : ℕ ↦ linComb (fun m ↦ u m k) c) atTop (𝓝 (linComb l c)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [linComb_zero]
  | add c₁ c₂ ih₁ ih₂ => simp_rw [linComb_add]; exact ih₁.add ih₂
  | single m q => simp_rw [linComb_single]; exact tendsto_const_nhds.mul (hu m)

private lemma linComb_setIntegral_continuousMap {X A : Type*} [MeasurableSpace X]
    [TopologicalSpace A] [CompactSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
    (μ : Measure (X × A)) [IsFiniteMeasure μ] (g : ℕ → C(A, ℝ)) (s : Set X) (c : ℕ →₀ ℚ) :
    linComb (fun m ↦ ∫ p in s ×ˢ Set.univ, g m p.2 ∂μ) c =
      ∫ p in s ×ˢ Set.univ, (c.sum fun m q ↦ (q : ℝ) • g m) p.2 ∂μ := by
  induction c using Finsupp.induction_linear with
  | zero => simp [linComb_zero]
  | add c₁ c₂ ih₁ ih₂ =>
    have hadd : ((c₁ + c₂).sum fun m q ↦ (q : ℝ) • g m) =
        (c₁.sum fun m q ↦ (q : ℝ) • g m) + (c₂.sum fun m q ↦ (q : ℝ) • g m) :=
      Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_smul])
    simp only [linComb_add, hadd, add_apply]
    have hi₁ : IntegrableOn (fun p : X × A ↦ (c₁.sum fun m q ↦ (q : ℝ) • g m) p.2)
        (s ×ˢ Set.univ) μ :=
      ((BoundedCaratheodory.ofContinuousMap _).integrable_of_isFiniteMeasure μ).integrableOn
    have hi₂ : IntegrableOn (fun p : X × A ↦ (c₂.sum fun m q ↦ (q : ℝ) • g m) p.2)
        (s ×ˢ Set.univ) μ :=
      ((BoundedCaratheodory.ofContinuousMap _).integrable_of_isFiniteMeasure μ).integrableOn
    rw [ih₁, ih₂, ← integral_add hi₁ hi₂]
  | single m q =>
    rw [linComb_single, Finsupp.sum_single_index (by simp), FunLike.coe_smul]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]

private lemma exists_finset_partition_approx_tail {X A : Type*}
    [MeasurableSpace X] [TopologicalSpace A] [CompactSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A]
    (f : BoundedCaratheodory X A) {g : ℕ → C(A, ℝ)} (hg : DenseRange g)
    (η : FiniteMeasure X) {δ ε_tail : ℝ} (hδ : 0 < δ) (hε_tail : 0 < ε_tail)
    {C : ℝ} (hC_pos : 0 < C) (hC : ∀ x a, |f x a| ≤ C) :
    ∃ (M : ℕ) (D : ℕ → Set X), (∀ m : ℕ, MeasurableSet (D m)) ∧
      C * (η (⋃ m ∈ Finset.range M, D m)ᶜ : ℝ) < ε_tail ∧
      ∀ γ : FiniteMeasure (X × A),
        |∫ p, f p.1 p.2 ∂(γ : Measure (X × A)) -
          ∑ m ∈ Finset.range M, ∫ p in D m ×ˢ Set.univ, g m p.2 ∂(γ : Measure (X × A))| ≤
          δ * (γ.mass : ℝ) + C * ((γ.fst (⋃ m ∈ Finset.range M, D m)ᶜ : ℝ)) := by
  obtain ⟨D, hDm, hD_disj, hD_univ, hD_approx⟩ :=
    exists_measurable_partition_approx_boundedCaratheodory f hg hδ
  let T : ℕ → Set X := fun M ↦ (⋃ m ∈ Finset.range M, D m)ᶜ
  have hTm (M : ℕ) : MeasurableSet (T M) :=
    (Finset.measurableSet_biUnion _ fun m _ ↦ hDm m).compl
  have hT_empty : (⋂ M : ℕ, T M) = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
    obtain ⟨m, hxm⟩ := mem_iUnion.1 (hD_univ.symm ▸ mem_univ x)
    exact (mem_iInter.1 hx (m + 1)) (mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_self m)) hxm)
  have hT_lim : Tendsto (fun M : ℕ ↦ (η (T M) : ℝ)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (fun M ↦ (hTm M).nullMeasurableSet)
      (fun a b hab ↦ compl_subset_compl.2 (biUnion_subset_biUnion_left (Finset.range_mono hab)))
      ⟨0, measure_ne_top (η : Measure X) (T 0)⟩
    rw [hT_empty, measure_empty] at h1
    simpa only [ENNReal.toReal_zero, Function.comp_def,
      ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (hT_lim.eventually (gt_mem_nhds (div_pos hε_tail hC_pos)))
  refine ⟨M, D, hDm, (lt_div_iff₀' hC_pos).1 (hM M le_rfl), fun γ ↦ ?_⟩
  let μ : Measure (X × A) := (γ : Measure (X × A))
  let U : Set X := ⋃ m ∈ Finset.range M, D m
  have hU : MeasurableSet U := Finset.measurableSet_biUnion _ fun m _ ↦ hDm m
  have hf_int : Integrable (fun p : X × A ↦ f p.1 p.2) μ := f.integrable_of_isFiniteMeasure μ
  have h_split : ∫ p, f p.1 p.2 ∂μ =
      (∫ p in U ×ˢ (Set.univ : Set A), f p.1 p.2 ∂μ) +
        ∫ p in (U ×ˢ (Set.univ : Set A))ᶜ, f p.1 p.2 ∂μ :=
    (integral_add_compl (hU.prod MeasurableSet.univ) hf_int).symm
  have hU_eq : U ×ˢ (Set.univ : Set A) = ⋃ m ∈ Finset.range M, (D m ×ˢ (Set.univ : Set A)) := by
    ext ⟨x, a⟩; simp [U]
  have h_bi : ∫ p in U ×ˢ (Set.univ : Set A), f p.1 p.2 ∂μ =
      ∑ m ∈ Finset.range M, ∫ p in D m ×ˢ (Set.univ : Set A), f p.1 p.2 ∂μ := by
    rw [hU_eq]; exact integral_biUnion_finset (Finset.range M) (fun m _ ↦ (hDm m).prod .univ)
      (fun i _ j _ hij ↦ Disjoint.set_prod_left (hD_disj hij) _ _) fun _ _ ↦ hf_int.integrableOn
  have h_diff_m (m : ℕ) :
      |∫ p in D m ×ˢ (Set.univ : Set A), f p.1 p.2 ∂μ -
        ∫ p in D m ×ˢ (Set.univ : Set A), g m p.2 ∂μ| ≤ δ * (γ.fst (D m) : ℝ) := by
    have hg_int : IntegrableOn (fun p : X × A ↦ g m p.2) (D m ×ˢ (Set.univ : Set A)) μ :=
      ((BoundedCaratheodory.ofContinuousMap (g m)).integrable_of_isFiniteMeasure μ).integrableOn
    rw [← integral_sub hf_int.integrableOn hg_int]
    refine (norm_integral_le_of_norm_le_const
      ((ae_restrict_mem ((hDm m).prod MeasurableSet.univ)).mono fun p hp ↦
        (Real.norm_eq_abs _).trans_le (hD_approx m p.1 (mem_prod.1 hp).1 p.2))).trans ?_
    rw [Measure.real, Measure.restrict_apply_univ,
      ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure γ, ENNReal.coe_toReal,
      FiniteMeasure.fst_apply _ (hDm m)]
  have h_sum_fst : ∑ m ∈ Finset.range M, (γ.fst (D m) : ℝ) ≤ (γ.mass : ℝ) := by
    have h_meas_sum : ∑ m ∈ Finset.range M, (γ.fst (D m) : ℝ) = (γ.fst U : ℝ) := by
      simp only [← FiniteMeasure.measureReal_eq_coe_coeFn]
      exact (measureReal_biUnion_finset (fun i _ j _ hij ↦ hD_disj hij) (fun m _ ↦ hDm m)).symm
    have hmass_fst : (γ.fst.mass : ℝ) = (γ.mass : ℝ) := by
      simp only [FiniteMeasure.mass, FiniteMeasure.fst_apply _ MeasurableSet.univ,
        Set.univ_prod_univ]
    rw [h_meas_sum, ← hmass_fst]; exact NNReal.coe_le_coe.2 (γ.fst.apply_le_mass U)
  have h_tail : |∫ p in (U ×ˢ (Set.univ : Set A))ᶜ, f p.1 p.2 ∂μ| ≤ C * (γ.fst Uᶜ : ℝ) := by
    have hcompl : (U ×ˢ (Set.univ : Set A))ᶜ = Uᶜ ×ˢ (Set.univ : Set A) := by ext ⟨x, a⟩; simp
    rw [hcompl]
    refine (norm_integral_le_of_norm_le_const
      (Eventually.of_forall fun p : X × A ↦ (Real.norm_eq_abs _).trans_le (hC p.1 p.2))).trans ?_
    rw [Measure.real, Measure.restrict_apply_univ,
      ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ← FiniteMeasure.fst_apply _ hU.compl,
      ENNReal.coe_toReal]
  have h_alg : ∫ p, f p.1 p.2 ∂μ - ∑ m ∈ Finset.range M, ∫ p in D m ×ˢ Set.univ, g m p.2 ∂μ =
      (∑ m ∈ Finset.range M, (∫ p in D m ×ˢ Set.univ, f p.1 p.2 ∂μ -
        ∫ p in D m ×ˢ Set.univ, g m p.2 ∂μ)) + ∫ p in (U ×ˢ (Set.univ : Set A))ᶜ, f p.1 p.2 ∂μ := by
    rw [h_split, h_bi, Finset.sum_sub_distrib]; ring
  rw [h_alg]
  have h1 := abs_add_le
    (∑ m ∈ Finset.range M, (∫ p in D m ×ˢ Set.univ, f p.1 p.2 ∂μ -
      ∫ p in D m ×ˢ Set.univ, g m p.2 ∂μ))
    (∫ p in (U ×ˢ (Set.univ : Set A))ᶜ, f p.1 p.2 ∂μ)
  have h2 := Finset.abs_sum_le_sum_abs (fun m ↦ ∫ p in D m ×ˢ Set.univ, f p.1 p.2 ∂μ -
    ∫ p in D m ×ˢ Set.univ, g m p.2 ∂μ) (Finset.range M)
  have h3 := Finset.sum_le_sum fun m (_ : m ∈ Finset.range M) ↦ h_diff_m m
  have h4 := mul_le_mul_of_nonneg_left h_sum_fst hδ.le
  linarith [Finset.mul_sum (Finset.range M) (fun m ↦ (γ.fst (D m) : ℝ)) δ]

private lemma exists_finset_approx_bound {X A : Type*}
    [MeasurableSpace X] [TopologicalSpace A] [CompactSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A]
    (f : BoundedCaratheodory X A) {g : ℕ → C(A, ℝ)} (hg : DenseRange g)
    (η : FiniteMeasure X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (D : ℕ → Set X) (_ : ∀ m, MeasurableSet (D m)) (r : ℝ), 0 < r ∧
      ∀ (μ ν : FiniteMeasure (X × A)), ν.fst = η →
        |(μ.mass : ℝ) - (η.mass : ℝ)| < r →
        |(μ.fst (⋃ m ∈ Finset.range M, D m)ᶜ : ℝ) - (η (⋃ m ∈ Finset.range M, D m)ᶜ : ℝ)| < r →
        (∀ m ∈ Finset.range M,
          |∫ p in D m ×ˢ Set.univ, g m p.2 ∂(μ : Measure (X × A)) -
            ∫ p in D m ×ˢ Set.univ, g m p.2 ∂(ν : Measure (X × A))| < r) →
        |∫ p, f p.1 p.2 ∂(μ : Measure (X × A)) - ∫ p, f p.1 p.2 ∂(ν : Measure (X × A))| < ε := by
  obtain ⟨C₀, hC₀⟩ := f.bdd
  let C : ℝ := max C₀ 1
  have hC (x : X) (a : A) : |f x a| ≤ C := (hC₀ x a).trans (le_max_left C₀ 1)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  let δ : ℝ := ε / (6 * ((η.mass : ℝ) + 2))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨M, D, hDm, hM_tail, h_approx⟩ :=
    exists_finset_partition_approx_tail f hg η hδ (div_pos hε (by norm_num : (0 : ℝ) < 6))
      hC_pos hC
  let r : ℝ := min 1 (min (ε / (6 * (C + 1))) (ε / (6 * ((M : ℝ) + 1))))
  have hr : 0 < r :=
    lt_min zero_lt_one (lt_min (div_pos hε (by positivity)) (div_pos hε (by positivity)))
  refine ⟨M, D, hDm, r, hr, fun μ ν hν_fst hmass htail hgm ↦ ?_⟩
  let U : Set X := ⋃ m ∈ Finset.range M, D m
  have hν_mass : (ν.mass : ℝ) = (η.mass : ℝ) := by
    rw [← hν_fst]; simp only [FiniteMeasure.mass, FiniteMeasure.fst_apply _ MeasurableSet.univ,
      Set.univ_prod_univ]
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrC : C * r ≤ ε / 6 := by
    have hle : r ≤ ε / (6 * (C + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    calc C * r ≤ (C + 1) * (ε / (6 * (C + 1))) :=
          mul_le_mul (by linarith) hle hr.le (by positivity)
      _ = ε / 6 := by field_simp
  have hrM : (M : ℝ) * r ≤ ε / 6 := by
    have hle : r ≤ ε / (6 * ((M : ℝ) + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc (M : ℝ) * r ≤ ((M : ℝ) + 1) * (ε / (6 * ((M : ℝ) + 1))) :=
          mul_le_mul (by linarith) hle hr.le (by positivity)
      _ = ε / 6 := by field_simp
  have hsum_diff :
      |∑ m ∈ Finset.range M, ∫ p in D m ×ˢ Set.univ, g m p.2 ∂(μ : Measure (X × A)) -
        ∑ m ∈ Finset.range M, ∫ p in D m ×ˢ Set.univ, g m p.2 ∂(ν : Measure (X × A))| ≤ ε / 6 := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m hm ↦ (hgm m hm).le).trans
      (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; exact hrM))
  have ha_μ := h_approx μ
  have ha_ν := h_approx ν
  rw [hν_fst, hν_mass] at ha_ν
  have hδ_μ : δ * (μ.mass : ℝ) ≤ ε / 6 := by
    have hm_le : (μ.mass : ℝ) ≤ (η.mass : ℝ) + 2 := by linarith [(abs_lt.1 hmass).2]
    exact (mul_le_mul_of_nonneg_left hm_le hδ.le).trans_eq (by dsimp [δ]; field_simp)
  have hδ_ν : δ * (η.mass : ℝ) ≤ ε / 6 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))
      hδ.le).trans_eq (by dsimp [δ]; field_simp)
  have hC_μ : C * (μ.fst Uᶜ : ℝ) ≤ ε / 3 := by
    have ht_le : (μ.fst Uᶜ : ℝ) ≤ (η Uᶜ : ℝ) + r := by linarith [(abs_lt.1 htail).2]
    have hmul := mul_le_mul_of_nonneg_left ht_le hC_pos.le
    rw [mul_add] at hmul; linarith
  rw [abs_le] at ha_μ ha_ν hsum_diff; rw [abs_lt]
  constructor <;> linarith

private lemma exists_compProd_of_dense_setIntegral {X A : Type*}
    [MeasurableSpace X] [TopologicalSpace A] [CompactSpace A] [PolishSpace A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A]
    (η : FiniteMeasure X) {g : ℕ → C(A, ℝ)} (hg_dense : DenseRange g) (hg0 : g 0 = 1)
    (I : ℕ → Set X → ℝ)
    (hI0 : ∀ {s : Set X}, MeasurableSet s → I 0 s = (η s : ℝ))
    (hI_bound : ∀ (m : ℕ) {s : Set X}, MeasurableSet s → |I m s| ≤ ‖g m‖ * (η s : ℝ))
    (hI_empty : ∀ m : ℕ, I m ∅ = 0)
    (hI_union : ∀ (m : ℕ) {s₁ s₂ : Set X}, MeasurableSet s₁ → MeasurableSet s₂ →
      Disjoint s₁ s₂ → I m (s₁ ∪ s₂) = I m s₁ + I m s₂)
    (hI_pos : ∀ (c : ℕ →₀ ℚ), (0 ≤ c.sum fun m q ↦ (q : ℝ) • g m) →
      ∀ {s : Set X}, MeasurableSet s → 0 ≤ linComb (fun m ↦ I m s) c) :
    ∃ ν : FiniteMeasure (X × A), ν.fst = η ∧
      ∀ (m : ℕ) {s : Set X}, MeasurableSet s →
        ∫ p in s ×ˢ (Set.univ : Set A), g m p.2 ∂(ν : Measure (X × A)) = I m s := by
  classical
  have h_pos_m (m : ℕ) {B : Set X} (hB : MeasurableSet B) :
      0 ≤ I m B + ‖g m‖ * (η B : ℝ) ∧ I m B + ‖g m‖ * (η B : ℝ) ≤ 2 * ‖g m‖ * (η B : ℝ) := by
    have hb := abs_le.1 (hI_bound m hB); exact ⟨by linarith, by linarith⟩
  let m_raw : ℕ → Set X → ℝ≥0∞ := fun m B ↦
    if MeasurableSet B then ENNReal.ofReal (I m B + ‖g m‖ * (η B : ℝ)) else 0
  have hμ_empty (m : ℕ) : m_raw m ∅ = 0 := by simp [m_raw, hI_empty m]
  have hμ_union (m : ℕ) {B₁ B₂ : Set X} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
      (hdisj : Disjoint B₁ B₂) : m_raw m (B₁ ∪ B₂) = m_raw m B₁ + m_raw m B₂ := by
    have hη_u : (η (B₁ ∪ B₂) : ℝ) = (η B₁ : ℝ) + (η B₂ : ℝ) := by
      simp only [← FiniteMeasure.measureReal_eq_coe_coeFn]; exact measureReal_union hdisj hB₂
    simp only [m_raw, hB₁, hB₂, hB₁.union hB₂, ↓reduceIte,
      ← ENNReal.ofReal_add (h_pos_m m hB₁).1 (h_pos_m m hB₂).1, hI_union m hB₁ hB₂ hdisj, hη_u]
    congr 1; ring
  have hRing : IsSetRing {s : Set X | MeasurableSet s} :=
    ⟨MeasurableSet.empty, fun _ _ hs ht ↦ hs.union ht, fun _ _ hs ht ↦ hs.diff ht⟩
  let m_ac : ℕ → AddContent ℝ≥0∞ {s : Set X | MeasurableSet s} := fun m ↦
    hRing.addContent_of_union (m_raw m) (hμ_empty m)
      (fun {s t} hs ht hdisj ↦ hμ_union m hs ht hdisj)
  have hm_ac_apply (m : ℕ) {s : Set X} (_hs : MeasurableSet s) : m_ac m s = m_raw m s := rfl
  have hμ_iUnion (m : ℕ) (B : ℕ → Set X) (hBm : ∀ k, MeasurableSet (B k))
      (hdisj : Pairwise (Disjoint on B)) : m_raw m (⋃ k, B k) = ∑' k, m_raw m (B k) := by
    have h := addContent_iUnion_eq_sum_of_tendsto_zero hRing (m_ac m)
      (fun s hs ↦ by
        have hsm : MeasurableSet s := hs
        rw [hm_ac_apply m hsm]; dsimp only [m_raw]
        rw [ite_eq_left_iff.2 fun h ↦ absurd hsm h]; exact ENNReal.ofReal_ne_top)
      (fun {Γ} hΓm hΓa hΓe ↦ ?_) hBm (MeasurableSet.iUnion hBm) hdisj
    · rwa [hm_ac_apply m (MeasurableSet.iUnion hBm),
        tsum_congr fun k ↦ hm_ac_apply m (hBm k)] at h
    · have hη_lim : Tendsto (fun n : ℕ ↦ (η (Γ n) : ℝ)) atTop (𝓝 0) := by
        have h1 := tendsto_measure_iInter_atTop (fun n ↦ (hΓm n).nullMeasurableSet)
          (fun a b hab ↦ hΓa hab) ⟨0, measure_ne_top (η : Measure X) (Γ 0)⟩
        rw [hΓe, measure_empty] at h1
        simpa only [ENNReal.toReal_zero, Function.comp_def,
          ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
      refine tendsto_order.2 ⟨fun _ h0 ↦ absurd h0 not_lt_zero, fun ε hε ↦ ?_⟩
      rcases eq_or_ne ε ∞ with rfl | hεtop
      · refine Eventually.of_forall fun n ↦ ?_
        have hΓnm : MeasurableSet (Γ n) := hΓm n
        rw [hm_ac_apply m hΓnm]; dsimp only [m_raw]
        rw [ite_eq_left_iff.2 fun h ↦ absurd hΓnm h]; exact ENNReal.ofReal_lt_top
      · have h_prod : Tendsto (fun n : ℕ ↦ 2 * ‖g m‖ * (η (Γ n) : ℝ)) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul hη_lim
        obtain ⟨N, hN⟩ := eventually_atTop.1
          (h_prod.eventually (gt_mem_nhds (ENNReal.toReal_pos hε.ne' hεtop)))
        refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
        have hΓnm : MeasurableSet (Γ n) := hΓm n
        rw [hm_ac_apply m hΓnm]; dsimp only [m_raw]
        rw [ite_eq_left_iff.2 fun h ↦ absurd hΓnm h]
        exact (ENNReal.ofReal_le_ofReal (h_pos_m m hΓnm).2).trans_lt
          (((ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hε.ne' hεtop)).2 (hN n hn)).trans_eq
            (ENNReal.ofReal_toReal hεtop))
  let μ_m : ℕ → Measure X := fun m ↦
    Measure.ofMeasurable (fun B _ ↦ m_raw m B) (hμ_empty m) (hμ_iUnion m)
  have hμ_m_apply (m : ℕ) {B : Set X} (hB : MeasurableSet B) : μ_m m B = m_raw m B :=
    Measure.ofMeasurable_apply _ hB
  have hμ_m_le (m : ℕ) : μ_m m ≤ ENNReal.ofReal (2 * ‖g m‖) • (η : Measure X) := by
    refine Measure.le_iff.2 fun B hB ↦ ?_
    rw [hμ_m_apply m hB, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)]
    simp only [m_raw, hB, ↓reduceIte]; exact ENNReal.ofReal_le_ofReal (h_pos_m m hB).2
  have hμ_m_fin (m : ℕ) : IsFiniteMeasure (μ_m m) :=
    ⟨(hμ_m_le m Set.univ).trans_lt (by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩
  have hμ_m_ac (m : ℕ) : μ_m m ≪ (η : Measure X) :=
    (Measure.absolutelyContinuous_of_le (hμ_m_le m)).trans
      (Measure.AbsolutelyContinuous.rfl.smul_left _)
  let u_ker : ℕ → X → ℝ := fun m x ↦ ((μ_m m).rnDeriv (η : Measure X) x).toReal - ‖g m‖
  have hu_meas (m : ℕ) : Measurable (u_ker m) :=
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal).sub measurable_const
  have hu_int (m : ℕ) : Integrable (u_ker m) (η : Measure X) :=
    (integrableOn_univ.1
      (Measure.integrableOn_toReal_rnDeriv (measure_ne_top (μ_m m) _))).sub (integrable_const _)
  have hu_setInt (m : ℕ) {B : Set X} (hB : MeasurableSet B) :
      ∫ x in B, u_ker m x ∂(η : Measure X) = I m B := by
    have hint : IntegrableOn (fun x ↦ ((μ_m m).rnDeriv (η : Measure X) x).toReal) B
        (η : Measure X) :=
      (Measure.integrableOn_toReal_rnDeriv (measure_ne_top (μ_m m) _)).mono_set (subset_univ B)
    rw [integral_sub hint (integrableOn_const (hs := measure_ne_top _ _)),
      Measure.setIntegral_toReal_rnDeriv (hμ_m_ac m) B, Measure.real, hμ_m_apply m hB,
      setIntegral_const, smul_eq_mul, Measure.real,
      ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal]
    simp only [m_raw, hB, ↓reduceIte, ENNReal.toReal_ofReal (h_pos_m m hB).1]; ring
  have hu0 : u_ker 0 =ᵐ[(η : Measure X)] fun _ ↦ (1 : ℝ) := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq (u_ker 0) (fun _ ↦ 1)
      (hu_int 0) (integrable_const 1) fun B hB _ ↦ ?_
    rw [hu_setInt 0 hB, hI0 hB, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal]
  have hu_pos (c : ℕ →₀ ℚ) (hc : 0 ≤ c.sum fun m q ↦ (q : ℝ) • g m) :
      0 ≤ᵐ[(η : Measure X)] fun x : X ↦ linComb (fun m ↦ u_ker m x) c := by
    refine ae_nonneg_of_forall_setIntegral_nonneg (integrable_linComb hu_int c) fun B hB _ ↦ ?_
    rw [setIntegral_linComb hu_int B c]; simp_rw [hu_setInt _ hB]; exact hI_pos c hc hB
  obtain ⟨κ, hκ_markov, hκ_lim⟩ :=
    exists_isMarkovKernel_of_dense_ae_pos hg_dense hg0 hu_meas hu0 hu_pos
  have : ProbabilityTheory.IsMarkovKernel κ := hκ_markov
  let ν : FiniteMeasure (X × A) := ⟨Measure.compProd (η : Measure X) κ, inferInstance⟩
  refine ⟨ν, ?_, fun m {s} hs ↦ ?_⟩
  · ext s hs
    exact congrFun (congrArg DFunLike.coe (Measure.fst_compProd (μ := (η : Measure X)) (κ := κ))) s
  · have hgm_int : IntegrableOn (fun p : X × A ↦ g m p.2) (s ×ˢ Set.univ) (ν : Measure (X × A)) :=
      ((BoundedCaratheodory.ofContinuousMap (g m)).integrable_of_isFiniteMeasure _).integrableOn
    change ∫ p in s ×ˢ Set.univ, g m p.2 ∂Measure.compProd (η : Measure X) κ = I m s
    rw [Measure.setIntegral_compProd hs MeasurableSet.univ hgm_int]
    simp only [Measure.restrict_univ]
    rw [setIntegral_congr_ae hs ((hκ_lim m).mono fun x hx _ ↦ hx), hu_setInt m hs]

/-- **Balder's sequential relative $ws$-compactness theorem (Balder 2001, Theorem 2.5)**: if `A`
is a compact Polish Borel space and the first marginals `(μ n).fst` of a sequence of finite
measures `μ : ℕ → FiniteMeasure (X × A)` are relatively compact in the setwise ($s$-) topology,
then `μ` has a subsequence converging in the weak-strong ($ws$-) topology to some finite measure
`ν : FiniteMeasure (X × A)`. -/
theorem seq_relCompact_weakStrong_of_fst_setwise {X A : Type*}
    [MeasurableSpace X] [TopologicalSpace A] [CompactSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A]
    (μ : ℕ → FiniteMeasure (X × A))
    (h_fst : IsCompact (closure (toSetwiseMeasure '' Set.range fun n ↦ (μ n).fst))) :
    ∃ (ν : FiniteMeasure (X × A)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j ↦ toWeakStrongMeasure (μ (φ j))) atTop (𝓝 (toWeakStrongMeasure ν)) := by
  classical
  rcases isEmpty_or_nonempty A with _ | hA_ne
  · refine ⟨0, id, strictMono_id, ?_⟩
    rw [WeakStrongMeasure.tendsto_iff_forall_boundedCaratheodory_integral_tendsto]
    intro f
    have h0 (γ : FiniteMeasure (X × A)) : ∫ p, f p.1 p.2 ∂(γ : Measure (X × A)) = 0 := by
      have : IsEmpty (X × A) := inferInstance
      rw [Measure.eq_zero_of_isEmpty (γ : Measure (X × A)), integral_zero_measure]
    simp only [id_eq, WeakStrongMeasure.toMeasure_toWeakStrongMeasure, h0, tendsto_const_nhds]
  · obtain ⟨η, φ₁, hφ₁_mono, hφ₁_lim⟩ :=
      (isCompact_closure_setwise_iff_seq_relCompact _).1 h_fst
        (fun n ↦ (μ n).fst) (fun n ↦ mem_range_self n)
    let μ₁ : ℕ → FiniteMeasure (X × A) := fun j ↦ μ (φ₁ j)
    let S₁ : Set (FiniteMeasure X) := Set.range fun j ↦ (μ₁ j).fst
    have hS₁_comp : IsCompact (closure (toSetwiseMeasure '' S₁)) :=
      h_fst.of_isClosed_subset isClosed_closure
        (closure_mono (Set.image_mono (by rintro _ ⟨j, rfl⟩; exact ⟨φ₁ j, rfl⟩)))
    obtain ⟨⟨M₀, hM₀⟩, _⟩ :=
      (isCompact_closure_setwise_iff_massBdd_and_uniformDecay S₁).1 hS₁_comp
    let ρ : Measure X := Measure.sum fun j : ℕ ↦ ((2⁻¹ : ℝ≥0∞) ^ (j + 1)) • ((μ₁ j).fst : Measure X)
    have hρ_fin : IsFiniteMeasure ρ := by
      refine ⟨?_⟩
      rw [Measure.sum_apply _ MeasurableSet.univ]
      have hgeom : (∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1)) < ∞ := by
        simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        exact ENNReal.mul_lt_top (by norm_num) (by norm_num)
      calc ∑' j : ℕ, (((2⁻¹ : ℝ≥0∞) ^ (j + 1)) • ((μ₁ j).fst : Measure X)) Set.univ
          ≤ ∑' j : ℕ, ((2⁻¹ : ℝ≥0∞) ^ (j + 1)) * (M₀ : ℝ≥0∞) :=
            tsum_le_tsum fun j ↦ by
              rw [smul_apply, smul_eq_mul, ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
              exact mul_le_mul_of_nonneg_left (ENNReal.coe_le_coe.2 (hM₀ _ ⟨j, rfl⟩)) zero_le
        _ = (∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1)) * (M₀ : ℝ≥0∞) := ENNReal.tsum_mul_right
        _ < ∞ := ENNReal.mul_lt_top hgeom ENNReal.coe_lt_top
    have hc_ne (j : ℕ) : ((2⁻¹ : ℝ≥0∞) ^ (j + 1)) ≠ 0 :=
      pow_ne_zero _ (ENNReal.inv_ne_zero.2 (by norm_num))
    have h_smul_ac (j : ℕ) :
        ((μ₁ j).fst : Measure X) ≪ ((2⁻¹ : ℝ≥0∞) ^ (j + 1)) • ((μ₁ j).fst : Measure X) :=
      Measure.AbsolutelyContinuous.rfl.smul_right (hc_ne j)
    have h_ac (j : ℕ) : ((μ₁ j).fst : Measure X) ≪ ρ :=
      (h_smul_ac j).trans (Measure.absolutelyContinuous_of_le
        (Measure.le_sum (fun k : ℕ ↦ ((2⁻¹ : ℝ≥0∞) ^ (k + 1)) • ((μ₁ k).fst : Measure X)) j))
    have h_ui_fst : UniformIntegrable (fun j : ℕ ↦ (rnDerivLp ρ (μ₁ j).fst : X → ℝ)) 1 ρ := by
      have h_ui_sub := (isCompact_closure_setwise_iff_uniformIntegrable_rnDeriv
        (by rintro _ ⟨j, rfl⟩; exact h_ac j)).1 hS₁_comp
      let idx_S₁ : ℕ → S₁ := fun j ↦ ⟨(μ₁ j).fst, ⟨j, rfl⟩⟩
      exact (UniformIntegrable.mk (h_ui_sub.unifIntegrable.comp idx_S₁)
        ((iSup_le fun j ↦ le_iSup
          (fun ν : S₁ ↦ eLpNorm (fun x ↦ ((ν : Measure X).rnDeriv ρ x).toReal) 1 ρ)
          (idx_S₁ j)).trans_lt h_ui_sub.iSup_eLpNorm_lt)).ae_eq fun j ↦ (rnDerivLp_coeFn ρ
              (μ₁ j).fst).symm
    obtain ⟨g, hg_dense, hg0⟩ := exists_dense_continuousMap_zero_one A
    let κ : ℕ → ProbabilityTheory.Kernel X A := fun j ↦ (μ₁ j : Measure (X × A)).condKernel
    let h_fn : ℕ → ℕ → X → ℝ := fun m j x ↦
      (∫ a : A, g m a ∂κ j x) * (rnDerivLp ρ (μ₁ j).fst : X → ℝ) x
    have h_meas (m j : ℕ) : AEStronglyMeasurable (h_fn m j) ρ :=
      ((g m).continuous.stronglyMeasurable.comp_fst.integral_kernel_prod_left
        ).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
    have h_bound (m j : ℕ) (x : X) :
        ‖h_fn m j x‖ ≤ (‖g m‖ + 1) * ‖(rnDerivLp ρ (μ₁ j).fst : X → ℝ) x‖ := by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hint_le : ‖∫ a : A, g m a ∂κ j x‖ ≤ ‖g m‖ :=
        (norm_integral_le_of_norm_le_const
          (Eventually.of_forall fun a ↦ (g m).norm_coe_le_norm a)).trans_eq (by simp)
      linarith
    have h_memLp (m j : ℕ) : MemLp (h_fn m j) 1 ρ :=
      ((Lp.memLp (rnDerivLp ρ (μ₁ j).fst)).const_mul (‖g m‖ + 1)).mono' (h_meas m j)
        (by
          filter_upwards [rnDerivLp_coeFn ρ (μ₁ j).fst] with x hx
          refine (h_bound m j x).trans_eq ?_
          simp only [hx, Real.norm_of_nonneg ENNReal.toReal_nonneg])
    let H : ℕ → ℕ → Lp ℝ 1 ρ := fun m j ↦ (h_memLp m j).toLp (h_fn m j)
    have hH_ae (m j : ℕ) : (H m j : X → ℝ) =ᵐ[ρ] h_fn m j := MemLp.coeFn_toLp _
    have h_ui_H (m : ℕ) : UniformIntegrable (fun j : ℕ ↦ (H m j : X → ℝ)) 1 ρ := by
      let c : ℝ≥0∞ := ENNReal.ofReal (‖g m‖ + 1)
      have hc_pos : 0 < c := ENNReal.ofReal_pos.2 (by positivity)
      have hc_top : c ≠ ∞ := ENNReal.ofReal_ne_top
      have h_eLp_le (μ₀ : Measure X) (hμ₀ : μ₀ ≪ ρ) (j : ℕ) :
          eLpNorm (H m j : X → ℝ) 1 μ₀ ≤
            c * eLpNorm (rnDerivLp ρ (μ₁ j).fst : X → ℝ) 1 μ₀ := by
        calc eLpNorm (H m j : X → ℝ) 1 μ₀
            ≤ eLpNorm (fun x ↦ (‖g m‖ + 1) * (rnDerivLp ρ (μ₁ j).fst : X → ℝ) x) 1 μ₀ := by
              refine eLpNorm_mono_ae ((Lp.aestronglyMeasurable (H m j)).mono_ac hμ₀) ?_
              filter_upwards [hμ₀ (hH_ae m j)] with x hx
              rw [hx]
              exact (h_bound m j x).trans_eq
                (by rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖g m‖ + 1)])
          _ = c * eLpNorm (rnDerivLp ρ (μ₁ j).fst : X → ℝ) 1 μ₀ := by
              have h_sm : (fun x ↦ (‖g m‖ + 1) * (rnDerivLp ρ (μ₁ j).fst : X → ℝ) x) =
                  (‖g m‖ + 1) • (rnDerivLp ρ (μ₁ j).fst : X → ℝ) := rfl
              rw [h_sm, eLpNorm_const_smul (‖g m‖ + 1) (rnDerivLp ρ (μ₁ j).fst : X → ℝ) 1 μ₀,
                Real.eNorm_eq_ofReal (by positivity : 0 ≤ ‖g m‖ + 1)]
      have h_u1 := h_ui_fst.unifIntegrable
      rw [unifIntegrable_iff'] at h_u1
      have h_sup_lt : (⨆ j : ℕ, eLpNorm (H m j : X → ℝ) 1 ρ) < ∞ :=
        (iSup_le fun j ↦ (h_eLp_le ρ Measure.AbsolutelyContinuous.rfl j).trans
          (mul_le_mul_of_nonneg_left
            (le_iSup (fun k ↦ eLpNorm (rnDerivLp ρ (μ₁ k).fst : X → ℝ) 1 ρ) j)
            zero_le)).trans_lt (ENNReal.mul_lt_top hc_top.lt_top h_ui_fst.iSup_eLpNorm_lt)
      refine ⟨?_, h_sup_lt⟩
      rw [unifIntegrable_iff']
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := h_u1 (ε / c) (ENNReal.div_pos hε.ne' hc_top)
      refine ⟨δ, hδ_pos, fun j s hs hρs ↦ ?_⟩
      exact (h_eLp_le (ρ.restrict s) Measure.restrict_le_self.absolutelyContinuous j).trans
        ((mul_le_mul_of_nonneg_left (hδ j s hs hρs) zero_le).trans_eq
          (ENNReal.mul_div_cancel hc_pos.ne' hc_top))
    obtain ⟨L_wk, φ₂, hφ₂_mono, hφ₂_lim⟩ :=
      exists_diagonal_subseq (E := fun _ ↦ WeakSpace ℝ (Lp ℝ 1 ρ))
        (fun m j ↦ toWeakSpace ℝ (Lp ℝ 1 ρ) (H m j)) fun m ψ hψ_mono ↦ by
        obtain ⟨hui_H, hsup_H⟩ := h_ui_H m
        let idx : Set.range (H m) → ℕ := fun f ↦ Classical.choose f.property
        have hidx (f : Set.range (H m)) : (H m (idx f) : X → ℝ) = f.val :=
          congrArg (fun u : Lp ℝ 1 ρ ↦ (u : X → ℝ)) (Classical.choose_spec f.property)
        have h_ui_range : UniformIntegrable (fun f : Set.range (H m) ↦ (f.val : X → ℝ)) 1 ρ :=
          (UniformIntegrable.mk (hui_H.comp idx)
            ((iSup_le fun f ↦ le_iSup (fun j ↦ eLpNorm (H m j : X → ℝ) 1 ρ) (idx f)).trans_lt
              hsup_H)).ae_eq fun f ↦ Eventually.of_forall fun x ↦ congrFun (hidx f) x
        have hcomp_m : IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 ρ) '' Set.range (H m))) :=
          Lp.isCompact_closure_toWeakSpace_iff_uniformIntegrable.2 h_ui_range
        obtain ⟨x, σ, hσ_mono, hlim⟩ :=
          TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp_m
            (u := fun j ↦ H m (ψ j)) (fun j ↦ mem_range_self (ψ j))
        exact ⟨toWeakSpace ℝ (Lp ℝ 1 ρ) x, σ, hσ_mono, hlim⟩
    let L : ℕ → Lp ℝ 1 ρ := fun m ↦ (toWeakSpace ℝ (Lp ℝ 1 ρ)).symm (L_wk m)
    have h_setInt_H (m j : ℕ) {s : Set X} (hs : MeasurableSet s) :
        ∫ x in s, (H m j : X → ℝ) x ∂ρ =
          ∫ p in s ×ˢ Set.univ, g m p.2 ∂(μ₁ j : Measure (X × A)) := by
      have hae_fn : (H m j : X → ℝ) =ᵐ[ρ] fun x ↦
          ((μ₁ j : Measure (X × A)).fst.rnDeriv ρ x).toReal * ∫ a : A, g m a ∂κ j x := by
        filter_upwards [hH_ae m j, rnDerivLp_coeFn ρ (μ₁ j).fst] with x hx1 hx2
        rw [hx1]; dsimp [h_fn]; rw [hx2, FiniteMeasure.coe_fst, mul_comm]
      have hgm_int : IntegrableOn (fun p : X × A ↦ g m p.2) (s ×ˢ Set.univ)
          (μ₁ j : Measure (X × A)) :=
        ((BoundedCaratheodory.ofContinuousMap (g m)).integrable_of_isFiniteMeasure
          (μ₁ j : Measure (X × A))).integrableOn
      rw [setIntegral_congr_ae hs (hae_fn.mono fun x hx _ ↦ hx), ← FiniteMeasure.coe_fst,
        MeasureTheory.setIntegral_toReal_rnDeriv_mul (h_ac j) hs]
      have hdis : Measure.compProd ((μ₁ j : Measure (X × A)).fst) (κ j) =
          (μ₁ j : Measure (X × A)) := Measure.disintegrate _ (κ j)
      rw [← hdis] at hgm_int ⊢
      rw [Measure.setIntegral_compProd hs MeasurableSet.univ hgm_int]
      simp only [Measure.restrict_univ]; rfl
    have hL_setInt (m : ℕ) {s : Set X} (hs : MeasurableSet s) :
        Tendsto (fun k : ℕ ↦ ∫ p in s ×ˢ Set.univ, g m p.2 ∂(μ₁ (φ₂ k) : Measure (X × A)))
          atTop (𝓝 (∫ x in s, (L m : X → ℝ) x ∂ρ)) := by
      have ht := Lp.tendsto_setIntegral_of_tendsto_toWeakSpace
        (u := fun k ↦ H m (φ₂ k)) (f := L m) (by simpa [L] using hφ₂_lim m) s
      simpa only [h_setInt_H m _ hs] using ht
    let I : ℕ → Set X → ℝ := fun m s ↦ ∫ x in s, (L m : X → ℝ) x ∂ρ
    have h_fst_lim {s : Set X} (hs : MeasurableSet s) :
        Tendsto (fun k : ℕ ↦ ((μ₁ (φ₂ k)).fst s : ℝ)) atTop (𝓝 (η s : ℝ)) :=
      ((SetwiseMeasure.tendsto_iff_forall_measurableSet_tendsto_real.1 hφ₁_lim s hs).comp
        hφ₂_mono.tendsto_atTop)
    have hI0 {s : Set X} (hs : MeasurableSet s) : I 0 s = (η s : ℝ) := by
      have h0k (k : ℕ) :
          ∫ p in s ×ˢ Set.univ, g 0 p.2 ∂(μ₁ (φ₂ k) : Measure (X × A)) =
            ((μ₁ (φ₂ k)).fst s : ℝ) := by
        simp only [hg0, FunLike.coe_one, Pi.one_apply, setIntegral_const, smul_eq_mul,
          mul_one, Measure.real, ← FiniteMeasure.fst_apply _ hs,
          ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal]
      have ht := hL_setInt 0 hs; simp_rw [h0k] at ht
      exact tendsto_nhds_unique ht (h_fst_lim hs)
    have hI_bound (m : ℕ) {s : Set X} (hs : MeasurableSet s) : |I m s| ≤ ‖g m‖ * (η s : ℝ) := by
      refine le_of_tendsto_of_tendsto (hL_setInt m hs).abs
        (tendsto_const_nhds.mul (h_fst_lim hs)) (Eventually.of_forall fun k ↦ ?_)
      refine (norm_integral_le_of_norm_le_const
        (Eventually.of_forall fun (p : X × A) ↦ (g m).norm_coe_le_norm p.2)).trans ?_
      rw [Measure.real, Measure.restrict_apply_univ,
        ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ← FiniteMeasure.fst_apply _ hs,
        ENNReal.coe_toReal]
    have hI_empty (m : ℕ) : I m ∅ = 0 := setIntegral_empty
    have hI_union (m : ℕ) {s₁ s₂ : Set X} (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂)
        (hdisj : Disjoint s₁ s₂) : I m (s₁ ∪ s₂) = I m s₁ + I m s₂ :=
      setIntegral_union hdisj hs₂ (L1.integrable_coeFn (L m)).integrableOn
        (L1.integrable_coeFn (L m)).integrableOn
    have hI_pos (c : ℕ →₀ ℚ) (hc : 0 ≤ c.sum fun m q ↦ (q : ℝ) • g m)
        {s : Set X} (hs : MeasurableSet s) : 0 ≤ linComb (fun m ↦ I m s) c := by
      refine ge_of_tendsto (tendsto_linComb (fun m ↦ hL_setInt m hs) c)
        (Eventually.of_forall fun k ↦ ?_)
      rw [linComb_setIntegral_continuousMap (μ₁ (φ₂ k) : Measure (X × A)) g s c]
      exact integral_nonneg fun p ↦ hc p.2
    obtain ⟨ν, hν_fst, hν_gm⟩ :=
      exists_compProd_of_dense_setIntegral η hg_dense hg0 I hI0 hI_bound hI_empty hI_union hI_pos
    refine ⟨ν, φ₁ ∘ φ₂, hφ₁_mono.comp hφ₂_mono, ?_⟩
    rw [WeakStrongMeasure.tendsto_iff_forall_boundedCaratheodory_integral_tendsto]
    intro f; rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨M, D, hDm, r, hr, h_close⟩ := exists_finset_approx_bound f hg_dense η hε
    let U : Set X := ⋃ m ∈ Finset.range M, D m
    have hU : MeasurableSet U := Finset.measurableSet_biUnion _ fun m _ ↦ hDm m
    have h_ev_mass : ∀ᶠ k in atTop, |((μ₁ (φ₂ k)).mass : ℝ) - (η.mass : ℝ)| < r := by
      have ht := Metric.tendsto_nhds.1 (h_fst_lim MeasurableSet.univ) r hr
      refine ht.mono fun k hk ↦ ?_
      simpa only [Real.dist_eq, FiniteMeasure.mass,
        FiniteMeasure.fst_apply _ MeasurableSet.univ, Set.univ_prod_univ] using hk
    have h_ev_tail : ∀ᶠ k in atTop, |((μ₁ (φ₂ k)).fst Uᶜ : ℝ) - (η Uᶜ : ℝ)| < r :=
      (Metric.tendsto_nhds.1 (h_fst_lim hU.compl) r hr).mono fun _ h ↦ by
        simpa only [Real.dist_eq] using h
    have h_ev_gm : ∀ᶠ k in atTop, ∀ m ∈ Finset.range M,
        |∫ p in D m ×ˢ Set.univ, g m p.2 ∂(μ₁ (φ₂ k) : Measure (X × A)) -
          ∫ p in D m ×ˢ Set.univ, g m p.2 ∂(ν : Measure (X × A))| < r := by
      refine (eventually_all_finset _).2 fun m _ ↦ ?_
      have ht_m : Tendsto
          (fun k : ℕ ↦ ∫ p in D m ×ˢ Set.univ, g m p.2 ∂(μ₁ (φ₂ k) : Measure (X × A)))
          atTop (𝓝 (∫ p in D m ×ˢ Set.univ, g m p.2 ∂(ν : Measure (X × A)))) := by
        rw [hν_gm m (hDm m)]; exact hL_setInt m (hDm m)
      exact (Metric.tendsto_nhds.1 ht_m r hr).mono fun _ h ↦ by simpa only [Real.dist_eq] using h
    filter_upwards [h_ev_mass, h_ev_tail, h_ev_gm] with k hmk htk hgmk
    simpa only [Function.comp_def, Real.dist_eq,
      WeakStrongMeasure.toMeasure_toWeakStrongMeasure] using
      h_close (μ₁ (φ₂ k)) ν hν_fst hmk htk hgmk

/-- **Balder's topological relative $ws$-compactness theorem (Balder 2001, Theorem 5.2)**: if `A`
is a compact Polish Borel space and the first marginals `FiniteMeasure.fst '' S` of a family
`S : Set (FiniteMeasure (X × A))` are relatively compact in the setwise ($s$-) topology, then
`toWeakStrongMeasure '' S` is relatively compact in the weak-strong ($ws$-) topology. -/
theorem isCompact_closure_weakStrong_of_fst_setwise {X A : Type*}
    [MeasurableSpace X] [TopologicalSpace A] [CompactSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A]
    (S : Set (FiniteMeasure (X × A)))
    (h_fst : IsCompact (closure (toSetwiseMeasure '' (FiniteMeasure.fst '' S)))) :
    IsCompact (closure (toWeakStrongMeasure '' S)) := by
  classical
  rcases isEmpty_or_nonempty A with _ | hA_ne
  · have hsub : closure (toWeakStrongMeasure '' S) ⊆ {(0 : WeakStrongMeasure X A)} :=
      closure_minimal (by
        rintro _ ⟨μ, _, rfl⟩
        rw [Set.mem_singleton_iff]
        apply WeakStrongMeasure.toMeasure_injective
        have : IsEmpty (X × A) := inferInstance
        rw [WeakStrongMeasure.toMeasure_toWeakStrongMeasure,
          Measure.eq_zero_of_isEmpty (μ : Measure (X × A)), WeakStrongMeasure.toMeasure_zero])
        isClosed_singleton
    exact isCompact_singleton.of_isClosed_subset isClosed_closure hsub
  · obtain ⟨⟨M₀, hM₀⟩, _⟩ :=
      (isCompact_closure_setwise_iff_massBdd_and_uniformDecay (FiniteMeasure.fst '' S)).1 h_fst
    let Φ : WeakStrongMeasure X A → (BoundedCaratheodory X A → ℝ) :=
      WeakStrongMeasure.evalBoundedCaratheodory
    let B_bound : BoundedCaratheodory X A → ℝ :=
      fun f ↦ max (Classical.choose f.bdd) 0 * (M₀ : ℝ)
    let K_box : Set (BoundedCaratheodory X A → ℝ) :=
      Set.pi Set.univ fun f ↦ Set.Icc (-B_bound f) (B_bound f)
    have hK_comp : IsCompact K_box := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have h_img_sub : Φ '' (toWeakStrongMeasure '' S) ⊆ K_box := by
      rintro _ ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩ f _
      have hC := Classical.choose_spec f.bdd
      have hm_le : ((toWeakStrongMeasure μ).mass : ℝ) ≤ (M₀ : ℝ) := by
        rw [WeakStrongMeasure.mass_toWeakStrongMeasure, FiniteMeasure.mass,
          ← Set.univ_prod_univ, ← FiniteMeasure.fst_apply _ MeasurableSet.univ,
          ← FiniteMeasure.mass]
        exact NNReal.coe_le_coe.2 (hM₀ μ.fst ⟨μ, hμ, rfl⟩)
      have habs : |Φ (toWeakStrongMeasure μ) f| ≤ B_bound f := by
        dsimp only [Φ]; rw [WeakStrongMeasure.evalBoundedCaratheodory_apply]
        refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun p : X × A ↦
          (Real.norm_eq_abs _).trans_le ((hC p.1 p.2).trans (le_max_left _ 0)))).trans ?_
        rw [Measure.real, ← WeakStrongMeasure.ennreal_mass, ENNReal.coe_toReal]
        exact mul_le_mul_of_nonneg_left hm_le (le_max_right _ 0)
      exact abs_le.1 habs
    let L_cl : Set (BoundedCaratheodory X A → ℝ) := closure (Φ '' (toWeakStrongMeasure '' S))
    have hL_comp : IsCompact L_cl :=
      hK_comp.of_isClosed_subset isClosed_closure (closure_minimal h_img_sub hK_comp.isClosed)
    have hL_range : L_cl ⊆ Set.range Φ := by
      intro F hF
      let χ_X : ∀ {s : Set X}, MeasurableSet s → BoundedCaratheodory X A := fun {s} hs ↦
        BoundedCaratheodory.ofFstMeasurable (s.indicator (fun _ ↦ (1 : ℝ)))
          (measurable_const.indicator hs) ⟨1, fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]⟩
      have h_eval_χ (μ : FiniteMeasure (X × A)) {s : Set X} (hs : MeasurableSet s) :
          Φ (toWeakStrongMeasure μ) (χ_X hs) = (μ.fst s : ℝ) := by
        have h_ind : (fun p : X × A ↦ (χ_X hs) p.1 p.2) =
            (s ×ˢ Set.univ).indicator (fun _ ↦ (1 : ℝ)) := by
          ext ⟨x, a⟩; by_cases hx : x ∈ s <;> simp [χ_X, hx]
        dsimp only [Φ]
        rw [WeakStrongMeasure.evalBoundedCaratheodory_apply,
          WeakStrongMeasure.toMeasure_toWeakStrongMeasure, h_ind,
          integral_indicator (hs.prod MeasurableSet.univ), setIntegral_const, smul_eq_mul,
          mul_one, Measure.real, ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure μ,
          ENNReal.coe_toReal, FiniteMeasure.fst_apply _ hs]
      let ψ_fst : (BoundedCaratheodory X A → ℝ) → ({s : Set X // MeasurableSet s} → ℝ) :=
        fun G B ↦ G (χ_X B.property)
      let K_fst : Set ({s : Set X // MeasurableSet s} → ℝ) :=
        SetwiseMeasure.evalMeasurable '' closure (toSetwiseMeasure '' (FiniteMeasure.fst '' S))
      have hK_fst_comp : IsCompact K_fst :=
        h_fst.image SetwiseMeasure.isEmbedding_evalMeasurable.continuous
      have hψ_F : ψ_fst F ∈ K_fst := by
        have hsub_pre : Φ '' (toWeakStrongMeasure '' S) ⊆ ψ_fst ⁻¹' K_fst := by
          rintro _ ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩
          refine ⟨toSetwiseMeasure μ.fst,
            subset_closure (mem_image_of_mem _ ⟨μ, hμ, rfl⟩), ?_⟩
          ext ⟨s, hs⟩; exact (h_eval_χ μ hs).symm
        exact closure_minimal hsub_pre
          (hK_fst_comp.isClosed.preimage (continuous_pi fun _ ↦ continuous_apply _)) hF
      obtain ⟨η_sw, _, hη_sw⟩ := hψ_F
      let η : FiniteMeasure X := η_sw.toFiniteMeasure
      have hF_χ {s : Set X} (hs : MeasurableSet s) : F (χ_X hs) = (η s : ℝ) :=
        (congrFun hη_sw ⟨s, hs⟩).symm
      obtain ⟨g, hg_dense, hg0⟩ := exists_dense_continuousMap_zero_one A
      let g_bc : ℕ → BoundedCaratheodory X A := fun m ↦ BoundedCaratheodory.ofContinuousMap (g m)
      have h_eval_prod (μ : FiniteMeasure (X × A)) (m : ℕ) {s : Set X} (hs : MeasurableSet s) :
          Φ (toWeakStrongMeasure μ) (χ_X hs * g_bc m) =
            ∫ p in s ×ˢ Set.univ, g m p.2 ∂(μ : Measure (X × A)) := by
        have h_ind : (fun p : X × A ↦ (χ_X hs * g_bc m) p.1 p.2) =
            (s ×ˢ Set.univ).indicator (fun p : X × A ↦ g m p.2) := by
          ext ⟨x, a⟩; by_cases hx : x ∈ s <;> simp [χ_X, g_bc, hx]
        dsimp only [Φ]
        rw [WeakStrongMeasure.evalBoundedCaratheodory_apply,
          WeakStrongMeasure.toMeasure_toWeakStrongMeasure, h_ind,
          integral_indicator (hs.prod MeasurableSet.univ)]
      let I : ℕ → Set X → ℝ := fun m s ↦ if hs : MeasurableSet s then F (χ_X hs * g_bc m) else 0
      have h_closed_on {P : (BoundedCaratheodory X A → ℝ) → Prop} (hP_closed : IsClosed {G | P G})
          (hP_S : ∀ μ ∈ S, P (Φ (toWeakStrongMeasure μ))) : P F :=
        closure_minimal (by rintro _ ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩; exact hP_S μ hμ) hP_closed hF
      have hI0 {s : Set X} (hs : MeasurableSet s) : I 0 s = (η s : ℝ) := by
        simp only [I, hs, ↓reduceDIte, ← hF_χ hs]
        refine h_closed_on (isClosed_eq (continuous_apply _) (continuous_apply _)) fun μ _ ↦ ?_
        congr 1; ext x a; by_cases hx : x ∈ s <;> simp [χ_X, g_bc, hg0, hx]
      have hI_bound (m : ℕ) {s : Set X} (hs : MeasurableSet s) : |I m s| ≤ ‖g m‖ * (η s : ℝ) := by
        simp only [I, hs, ↓reduceDIte, ← hF_χ hs]
        refine h_closed_on (isClosed_le (continuous_apply _).abs
          (continuous_const.mul (continuous_apply _))) fun μ _ ↦ ?_
        change |Φ (toWeakStrongMeasure μ) (χ_X hs * g_bc m)| ≤
          ‖g m‖ * Φ (toWeakStrongMeasure μ) (χ_X hs)
        rw [h_eval_prod μ m hs, h_eval_χ μ hs]
        refine (norm_integral_le_of_norm_le_const
          (Eventually.of_forall fun p : X × A ↦ (g m).norm_coe_le_norm p.2)).trans ?_
        rw [Measure.real, Measure.restrict_apply_univ,
          ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure μ, ENNReal.coe_toReal,
          FiniteMeasure.fst_apply _ hs, mul_comm]
      have hI_empty (m : ℕ) : I m ∅ = 0 := by
        simp only [I, MeasurableSet.empty, ↓reduceDIte]
        refine h_closed_on (isClosed_eq (continuous_apply _) continuous_const) fun μ _ ↦ ?_
        rw [h_eval_prod μ m MeasurableSet.empty, empty_prod, setIntegral_empty]
      have hI_union (m : ℕ) {s₁ s₂ : Set X} (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂)
          (hdisj : Disjoint s₁ s₂) : I m (s₁ ∪ s₂) = I m s₁ + I m s₂ := by
        simp only [I, hs₁, hs₂, hs₁.union hs₂, ↓reduceDIte]
        refine h_closed_on (isClosed_eq (continuous_apply _)
          ((continuous_apply _).add (continuous_apply _))) fun μ _ ↦ ?_
        change Φ (toWeakStrongMeasure μ) (χ_X (hs₁.union hs₂) * g_bc m) =
          Φ (toWeakStrongMeasure μ) (χ_X hs₁ * g_bc m) +
            Φ (toWeakStrongMeasure μ) (χ_X hs₂ * g_bc m)
        rw [h_eval_prod μ m (hs₁.union hs₂), h_eval_prod μ m hs₁, h_eval_prod μ m hs₂,
          union_prod]
        exact setIntegral_union (Disjoint.set_prod_left hdisj _ _) (hs₂.prod MeasurableSet.univ)
          ((BoundedCaratheodory.ofContinuousMap _).integrable_of_isFiniteMeasure _).integrableOn
          ((BoundedCaratheodory.ofContinuousMap _).integrable_of_isFiniteMeasure _).integrableOn
      have hI_pos (c : ℕ →₀ ℚ) (hc : 0 ≤ c.sum fun m q ↦ (q : ℝ) • g m)
          {s : Set X} (hs : MeasurableSet s) : 0 ≤ linComb (fun m ↦ I m s) c := by
        simp only [I, hs, ↓reduceDIte]
        have hcont_c : Continuous fun G : BoundedCaratheodory X A → ℝ ↦
            linComb (fun m ↦ G (χ_X hs * g_bc m)) c := by
          clear hc
          induction c using Finsupp.induction_linear with
          | zero => simp only [linComb_zero]; exact continuous_const
          | add c₁ c₂ ih₁ ih₂ => simp_rw [linComb_add]; exact ih₁.add ih₂
          | single m q => simp_rw [linComb_single]; exact continuous_const.mul (continuous_apply _)
        refine h_closed_on (isClosed_le continuous_const hcont_c) fun μ _ ↦ ?_
        have h_lin_μ :
            linComb (fun m ↦ Φ (toWeakStrongMeasure μ) (χ_X hs * g_bc m)) c =
              ∫ p in s ×ˢ Set.univ, (c.sum fun m q ↦ (q : ℝ) • g m) p.2
                ∂(μ : Measure (X × A)) := by
          simp_rw [h_eval_prod μ _ hs]
          exact linComb_setIntegral_continuousMap (μ : Measure (X × A)) g s c
        rw [h_lin_μ]; exact integral_nonneg fun p ↦ hc p.2
      obtain ⟨ν, hν_fst, hν_gm⟩ :=
        exists_compProd_of_dense_setIntegral η hg_dense hg0 I hI0 hI_bound hI_empty hI_union hI_pos
      refine ⟨toWeakStrongMeasure ν, ?_⟩
      ext f; refine eq_of_forall_dist_le fun ε hε ↦ ?_
      obtain ⟨M, D, hDm, r₀, hr₀, h_close⟩ := exists_finset_approx_bound f hg_dense η (half_pos hε)
      let r : ℝ := min r₀ (ε / 2)
      have hr : 0 < r := lt_min hr₀ (half_pos hε)
      let U : Set X := ⋃ m ∈ Finset.range M, D m
      have hU : MeasurableSet U := Finset.measurableSet_biUnion _ fun m _ ↦ hDm m
      let J : Finset (BoundedCaratheodory X A) :=
        insert f (insert (χ_X MeasurableSet.univ)
          (insert (χ_X hU.compl) ((Finset.range M).image fun m ↦ χ_X (hDm m) * g_bc m)))
      have hV : Set.pi (J : Set (BoundedCaratheodory X A)) (fun h ↦ Metric.ball (F h) r) ∈ 𝓝 F :=
        (isOpen_set_pi J.finite_toSet fun _ _ ↦ Metric.isOpen_ball).mem_nhds
          fun _ _ ↦ Metric.mem_ball_self hr
      obtain ⟨_, h_in_V, ⟨_, ⟨μ, _, rfl⟩, rfl⟩⟩ := mem_closure_iff_nhds.1 hF _ hV
      have h_near {h : BoundedCaratheodory X A} (hh : h ∈ J) :
          |Φ (toWeakStrongMeasure μ) h - F h| < r := by
        simpa only [Metric.mem_ball, Real.dist_eq] using h_in_V h hh
      have hf_near : |Φ (toWeakStrongMeasure μ) f - F f| < ε / 2 :=
        (h_near (Finset.mem_insert_self _ _)).trans_le (min_le_right _ _)
      have hmass_near : |(μ.mass : ℝ) - (η.mass : ℝ)| < r₀ := by
        have h1 := (h_near (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).trans_le
          (min_le_left _ _)
        rw [h_eval_χ μ MeasurableSet.univ, hF_χ MeasurableSet.univ] at h1
        simpa only [FiniteMeasure.mass, FiniteMeasure.fst_apply _ MeasurableSet.univ,
          Set.univ_prod_univ] using h1
      have htail_near : |(μ.fst Uᶜ : ℝ) - (η Uᶜ : ℝ)| < r₀ := by
        have h1 := (h_near (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))).trans_le (min_le_left _ _)
        rwa [h_eval_χ μ hU.compl, hF_χ hU.compl] at h1
      have hm_near (m : ℕ) (hm : m ∈ Finset.range M) :
          |∫ p in D m ×ˢ Set.univ, g m p.2 ∂(μ : Measure (X × A)) -
            ∫ p in D m ×ˢ Set.univ, g m p.2 ∂(ν : Measure (X × A))| < r₀ := by
        have h1 := (h_near (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm))))).trans_le (min_le_left _ _)
        rw [h_eval_prod μ m (hDm m)] at h1
        simpa only [I, hDm m, ↓reduceDIte, hν_gm m (hDm m)] using h1
      have h_μν := h_close μ ν hν_fst hmass_near htail_near hm_near
      dsimp only [Φ] at hf_near ⊢
      rw [WeakStrongMeasure.evalBoundedCaratheodory_apply,
        WeakStrongMeasure.toMeasure_toWeakStrongMeasure] at hf_near ⊢
      rw [Real.dist_eq, abs_le]; rw [abs_lt] at hf_near h_μν
      constructor <;> linarith
    have hpre_comp : IsCompact (Φ ⁻¹' L_cl) :=
      WeakStrongMeasure.isInducing_evalBoundedCaratheodory.isCompact_iff.2
        (by rwa [Set.image_preimage_eq_of_subset hL_range])
    exact hpre_comp.of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ hx ↦ subset_closure (mem_image_of_mem Φ hx))
        (isClosed_closure.preimage WeakStrongMeasure.isInducing_evalBoundedCaratheodory.continuous))

/-- **Disintegration compactness criterion for semidirect product measures**: for any family of
finite measures `ν : ι → FiniteMeasure X` and Markov kernels `κ : ι → ProbabilityTheory.Kernel X A`
into a compact Polish Borel space `A`, the family `{ν i ⊗ₘ κ i | i : ι}` is relatively compact in
the weak-strong ($ws$-) topology if and only if `{ν i | i : ι}` is relatively compact in the
setwise ($s$-) topology. -/
theorem isCompact_closure_weakStrong_compProd_iff_fst_setwise {ι X A : Type*}
    [MeasurableSpace X] [TopologicalSpace A] [CompactSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A]
    (ν : ι → FiniteMeasure X) (κ : ι → ProbabilityTheory.Kernel X A)
    [∀ i : ι, ProbabilityTheory.IsMarkovKernel (κ i)] :
    IsCompact (closure (toWeakStrongMeasure ''
      Set.range fun i : ι ↦
        (⟨Measure.compProd (ν i : Measure X) (κ i), inferInstance⟩ : FiniteMeasure (X × A)))) ↔
      IsCompact (closure (toSetwiseMeasure '' Set.range ν)) := by
  let μ : ι → FiniteMeasure (X × A) :=
    fun i ↦ ⟨Measure.compProd (ν i : Measure X) (κ i), inferInstance⟩
  have hfst (i : ι) : (μ i).fst = ν i := by
    ext s hs
    exact congrFun
      (congrArg DFunLike.coe (Measure.fst_compProd (μ := (ν i : Measure X)) (κ := κ i))) s
  have h_img_fst : FiniteMeasure.fst '' Set.range μ = Set.range ν := by
    ext η; constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (hfst i).symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨μ i, mem_range_self i, hfst i⟩
  refine ⟨fun hcomp ↦ ?_, fun h_fst ↦
      isCompact_closure_weakStrong_of_fst_setwise _ (h_img_fst ▸ h_fst)⟩
  have h_im : IsCompact (WeakStrongMeasure.fst '' closure (toWeakStrongMeasure '' Set.range μ)) :=
    hcomp.image WeakStrongMeasure.continuous_fst
  refine h_im.of_isClosed_subset isClosed_closure (closure_minimal ?_ h_im.isClosed)
  rintro _ ⟨η, ⟨i, rfl⟩, rfl⟩
  refine ⟨toWeakStrongMeasure (μ i), subset_closure (mem_image_of_mem _ (mem_range_self i)), ?_⟩
  rw [WeakStrongMeasure.fst_toWeakStrongMeasure, hfst i]

end BalderCompactness

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma not_isCompact_closure_weakStrong_of_fst {X A : Type*} [MeasurableSpace X]
    [TopologicalSpace A] [MeasurableSpace A] (μ : ℕ → FiniteMeasure (X × A))
    (h_not : ¬ IsCompact (closure (toSetwiseMeasure '' Set.range fun n ↦ (μ n).fst))) :
    ¬ IsCompact (closure (toWeakStrongMeasure '' Set.range μ)) := by
  intro hcomp
  apply h_not
  have h_im : IsCompact (WeakStrongMeasure.fst '' closure (toWeakStrongMeasure '' Set.range μ)) :=
    hcomp.image WeakStrongMeasure.continuous_fst
  refine h_im.of_isClosed_subset isClosed_closure (closure_minimal ?_ h_im.isClosed)
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact ⟨toWeakStrongMeasure (μ n), subset_closure (mem_image_of_mem _ (mem_range_self n)), rfl⟩

private lemma fst_smul_dirac_prod {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (c : ℝ≥0) (x : X) (a : A) :
    let δxa : FiniteMeasure (X × A) := ⟨Measure.dirac (x, a), inferInstance⟩
    let δx : FiniteMeasure X := ⟨Measure.dirac x, inferInstance⟩
    (c • δxa).fst = c • δx := by
  intro δxa δx; ext s hs
  rw [FiniteMeasure.coe_fst, Measure.fst_apply hs, ← Set.prod_univ]
  change (c : ℝ≥0∞) * Measure.dirac (x, a) (s ×ˢ Set.univ) = (c : ℝ≥0∞) * Measure.dirac x s
  rw [Measure.dirac_apply' (x, a) (hs.prod MeasurableSet.univ), Measure.dirac_apply' x hs]
  by_cases hx : x ∈ s <;> simp [hx]

/-- **Non-vacuity witness on $\mathbb{N} \times \mathrm{Bool}$**: the sequence of weighted Dirac
measures $\mu_n = 2^{-(n+1)} \delta_{(n, \mathrm{even}(n))}$ has setwise relatively compact
first marginals on $\mathbb{N}$ and is both topologically and sequentially relatively compact in
the weak-strong ($ws$-) topology. -/
theorem exists_isCompact_closure_weakStrong_dyadicDirac_nat_bool :
    let μ : ℕ → FiniteMeasure (ℕ × Bool) := fun n ↦
      ((2⁻¹ : ℝ≥0) ^ (n + 1)) • ⟨Measure.dirac (n, decide (Even n)), inferInstance⟩
    IsCompact (closure (toWeakStrongMeasure '' Set.range μ)) ∧
      ∃ (ν : FiniteMeasure (ℕ × Bool)) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (fun j ↦ toWeakStrongMeasure (μ (φ j))) atTop (𝓝 (toWeakStrongMeasure ν)) := by
  intro μ
  have h_set := exists_isCompact_closure_setwise_dyadicDirac_nat
  dsimp only at h_set
  have hfst (n : ℕ) : (μ n).fst =
      let δn : FiniteMeasure ℕ := ⟨Measure.dirac n, inferInstance⟩
      ((2⁻¹ : ℝ≥0) ^ (n + 1)) • δn :=
    fst_smul_dirac_prod _ _ _
  have h_fst_comp : IsCompact (closure (toSetwiseMeasure '' Set.range fun n ↦ (μ n).fst)) := by
    simp_rw [hfst]; exact h_set.1
  have h_img_eq : FiniteMeasure.fst '' Set.range μ = Set.range fun n : ℕ ↦ (μ n).fst := by
    ext η; constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩; exact ⟨μ n, mem_range_self n, rfl⟩
  exact ⟨isCompact_closure_weakStrong_of_fst_setwise _ (h_img_eq ▸ h_fst_comp),
    seq_relCompact_weakStrong_of_fst_setwise μ h_fst_comp⟩

/-- **Sharpness witness 1 on $\mathbb{N} \times \mathrm{Unit}$**: the sequence of Dirac
probability measures $\delta_{(n, ())}$ has uniformly bounded total mass $1$, yet fails
relative $ws$-compactness because its first marginals $\delta_n$ escape to infinity in the
setwise topology. -/
theorem dirac_nat_unit_massBdd_and_not_isCompact_closure_weakStrong :
    let μ : ℕ → FiniteMeasure (ℕ × Unit) := fun n ↦ ⟨Measure.dirac (n, ()), inferInstance⟩
    (∀ n : ℕ, (μ n).mass ≤ 1) ∧
      ¬ IsCompact (closure (toWeakStrongMeasure '' Set.range μ)) := by
  intro μ
  have h_set := dirac_nat_massBdd_and_not_isCompact_closure_setwise
  dsimp only at h_set
  have hfst (n : ℕ) : (μ n).fst = (⟨Measure.dirac n, inferInstance⟩ : FiniteMeasure ℕ) := by
    let δn : FiniteMeasure ℕ := ⟨Measure.dirac n, inferInstance⟩
    have h1 := fst_smul_dirac_prod (1 : ℝ≥0) n ()
    dsimp only at h1
    change ((1 : ℝ≥0) • μ n).fst = (1 : ℝ≥0) • δn at h1
    rw [one_smul, one_smul] at h1
    exact h1
  refine ⟨fun n ↦ by simp [μ, FiniteMeasure.mass],
    not_isCompact_closure_weakStrong_of_fst μ ?_⟩
  simp_rw [hfst]; exact h_set.2.1

/-- **Sharpness witness 2 on $\mathbb{N} \times \mathrm{Unit}$**: the unbounded sequence
$n \cdot \delta_{(0, ())}$ has setwise uniformly decaying first marginals along every
$\Gamma_k \downarrow \emptyset$, yet fails relative $ws$-compactness for lack of uniform mass
boundedness. -/
theorem unbounded_diracZero_nat_unit_not_isCompact_closure_weakStrong :
    let μ : ℕ → FiniteMeasure (ℕ × Unit) := fun n ↦
      (n : ℝ≥0) • ⟨Measure.dirac (0, ()), inferInstance⟩
    (∀ Γ : ℕ → Set ℕ, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
        ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, ((μ n).fst (Γ k) : ℝ) < ε) ∧
      ¬ IsCompact (closure (toWeakStrongMeasure '' Set.range μ)) := by
  intro μ
  have h_set := unbounded_diracZero_nat_uniformDecay_and_not_isCompact_closure_setwise
  dsimp only at h_set
  have hfst (n : ℕ) : (μ n).fst =
      let δ0 : FiniteMeasure ℕ := ⟨Measure.dirac 0, inferInstance⟩
      (n : ℝ≥0) • δ0 :=
    fst_smul_dirac_prod _ _ _
  refine ⟨fun Γ ha hm he ε hε ↦ ?_, not_isCompact_closure_weakStrong_of_fst μ ?_⟩
  · obtain ⟨K, hK⟩ := h_set.1 Γ ha hm he ε hε
    exact ⟨K, fun k hk n ↦ by rw [hfst n]; exact hK k hk _ (mem_range_self n)⟩
  · simp_rw [hfst]; exact h_set.2.2

end Witnesses

end MeasureTheory
