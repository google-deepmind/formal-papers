module

public import PaperLib.Analysis.SequenceSpace.BanachLimit
public import PaperLib.GroupTheory.Amenable.Coamenable
public import TauCeti.Analysis.Normed.Lp.Dual
public import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
public import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
public import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
public import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Phillips' Lemma and Sequence Banach Lattices

This module develops Dedekind completeness of `lp (fun _ : ι ↦ ℝ) p` (`1 ≤ p`), order continuity
of `ℓᵖ(ι, ℝ)` (`1 ≤ p < ∞`) and its failure on `ℓ^∞(ℕ, ℝ)`, separability of `C₀(ι, E)` on
countable discrete domains and of `SequenceSpace.ConvergentSeq 𝕜`, and Phillips' lemma on
$(\ell^\infty)^*$ together with its bi-limited and weak-compactness consequences for $B_{c_0}$.

## Main declarations

- **Dedekind completeness and order continuity on `lp`**:
  - `PaperLib.lp.memℓp_csSup_real`,
    `PaperLib.lp.lpConditionallyCompleteLattice`,
    `PaperLib.lp.instConditionallyCompleteLattice`: Dedekind completeness of `lp (fun _ : ι ↦ ℝ) p`
    for `[Fact (1 ≤ p)]`.
  - `PaperLib.lp.isKBSpace_of_ne_top`, `PaperLib.lp.hasOrderContinuousNorm_of_ne_top`,
    `PaperLib.lp.not_hasOrderContinuousNorm_top`: `ℓᵖ(ι, ℝ)` (`1 ≤ p < ∞`) is a KB-space with
    order-continuous norm, whereas `ℓ^∞(ℕ, ℝ)` fails order continuity.
- **Separability of `c` and `C₀(ι, E)`**:
  - `PaperLib.SequenceSpace.separableSpace_convergentSeq`,
    `PaperLib.SequenceSpace.instSeparableSpaceConvergentSeq`.
  - `PaperLib.ZeroAtInftyContinuousMap.separableSpace_discrete`.
- **Phillips' lemma and consequences**:
  - `PaperLib.lp.phillips_lemma`: every weak-$*$ null sequence `(φ n)` in `(ℓ^∞(ℕ, ℝ))^*` satisfies
    `∑' k, |φ n (lp.single ∞ k 1)| → 0`.
- `PaperLib.ZeroAtInftyContinuousMap.tendsto_uniform_toLpInfty_closedBall_of_weakStar_tendsto_zero`
  (every weak-$*$ null sequence in `(ℓ^∞(ℕ, ℝ))^*` converges uniformly to `0` on
  `toLpInfty ℝ '' closedBall 0 1`).
  - `PaperLib.ZeroAtInftyContinuousMap.tendsto_uniform_closedBall_of_weakStar_tendsto_zero`: every
    weak-$*$ null sequence in `c₀***` converges uniformly to `0` on
    `inclusionInDoubleDual ℝ C₀(ℕ, ℝ)` evaluated on `closedBall 0 1`.
  - `PaperLib.ZeroAtInftyContinuousMap.not_tendsto_uniform_closedBall_evalCLM`: `evalCLM ℝ n → 0`
    weak-$*$ while failing uniform convergence on `closedBall (0 : C₀(ℕ, ℝ)) 1`.
  - `PaperLib.ZeroAtInftyContinuousMap.not_isCompact_closure_toWeakSpace_toLpInfty_closedBall`:
    `toLpInfty ℝ '' closedBall (0 : C₀(ℕ, ℝ)) 1` does not have weakly compact closure in
    `ℓ^∞(ℕ, ℝ)`.

## References

* Safak Alpay, Svetlana Gorokhova, Eduard Emelyanov, *Limitedly L-weakly compact operators*,
  arXiv:2306.16338 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ENNReal ZeroAtInfty

namespace PaperLib

/-! ### Dedekind Completeness and Non-Order-Continuity on `lp` -/

namespace lp
open _root_.lp

section RealDedekindComplete

variable {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Membership in `lp (fun _ : ι ↦ ℝ) p` for coordinatewise suprema of nonempty upper-bounded
sets. -/
theorem memℓp_csSup_real {S : Set (lp (fun _ : ι ↦ ℝ) p)}
    (hne : S.Nonempty) (hbdd : BddAbove S) :
    Memℓp (fun i ↦ sSup ((fun f : lp (fun _ : ι ↦ ℝ) p ↦ f i) '' S)) p := by
  obtain ⟨f₀, hf₀⟩ := hne
  obtain ⟨u, hu⟩ := hbdd
  have hle (i : ι) : |sSup ((fun f : lp (fun _ : ι ↦ ℝ) p ↦ f i) '' S)| ≤
      ‖f₀ i‖ + ‖u i‖ := by
    have hbdd_i : BddAbove ((fun f : lp (fun _ : ι ↦ ℝ) p ↦ f i) '' S) :=
      ⟨u i, by rintro _ ⟨f, hfS, rfl⟩; exact hu hfS i⟩
    have hf₀_le : f₀ i ≤ sSup ((fun f : lp (fun _ : ι ↦ ℝ) p ↦ f i) '' S) :=
      le_csSup hbdd_i ⟨f₀, hf₀, rfl⟩
    have hle_u : sSup ((fun f : lp (fun _ : ι ↦ ℝ) p ↦ f i) '' S) ≤ u i :=
      csSup_le ⟨f₀ i, f₀, hf₀, rfl⟩ (by rintro _ ⟨f, hfS, rfl⟩; exact hu hfS i)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (f₀ i), abs_nonneg (u i)],
      by linarith [le_abs_self (u i), abs_nonneg (f₀ i)]⟩
  rcases eq_or_ne p ∞ with rfl | hp_top
  · refine memℓp_infty ⟨‖f₀‖ + ‖u‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (Real.norm_eq_abs _ ▸ hle i).trans (add_le_add
      (norm_apply_le_norm ENNReal.top_ne_zero f₀ i)
      (norm_apply_le_norm ENNReal.top_ne_zero u i))
  · have hr : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
    refine (memℓp_gen_iff hr).2 ?_
    exact (((lp.memℓp f₀).norm.add (lp.memℓp u).norm).mono fun i ↦
      Real.norm_eq_abs _ ▸ hle i).summable hr

open scoped Pointwise in
/-- Explicit `ConditionallyCompleteLattice` witness on `lp (fun _ : ι ↦ ℝ) p` (`1 ≤ p`),
constructed coordinatewise on bounded nonempty sets. -/
@[expose, instance_reducible]
noncomputable def lpConditionallyCompleteLattice :
    ConditionallyCompleteLattice (lp (fun _ : ι ↦ ℝ) p) where
  toLattice := instLattice
  sSup S := @dite _ (S.Nonempty ∧ BddAbove S) (Classical.propDecidable _)
    (fun h ↦ ⟨fun i ↦ sSup ((fun f : lp (fun _ : ι ↦ ℝ) p ↦ f i) '' S),
      memℓp_csSup_real h.1 h.2⟩)
    (fun _ ↦ 0)
  sInf S := @dite _ ((-S).Nonempty ∧ BddAbove (-S)) (Classical.propDecidable _)
    (fun h ↦ -⟨fun i ↦ sSup ((fun f : lp (fun _ : ι ↦ ℝ) p ↦ f i) '' (-S)),
      memℓp_csSup_real h.1 h.2⟩)
    (fun _ ↦ 0)
  isLUB_sSup_of_isLUB S a ha := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · have hd : (@dite (lp (fun _ : ι ↦ ℝ) p) ((∅ : Set _).Nonempty ∧ BddAbove (∅ : Set _))
          (Classical.propDecidable _)
          (fun h ↦ ⟨fun i ↦ sSup ((fun f : lp (fun _ : ι ↦ ℝ) p ↦ f i) '' ∅),
            memℓp_csSup_real h.1 h.2⟩)
          (fun _ ↦ 0)) = 0 :=
        dite_eq_right fun h ↦ absurd h.1 Set.not_nonempty_empty
      rw [hd]
      suffices (0 : lp (fun _ : ι ↦ ℝ) p) = a from this ▸ ha
      classical
      ext i
      have hle : a ≤ a - lp.single p i (1 : ℝ) := ha.2 fun _ h ↦ h.elim
      have hle_i := hle i
      simp only [FunLike.coe_sub, Pi.sub_apply, lp.single_apply, Pi.single_eq_same] at hle_i
      linarith
    · have hbdd : BddAbove S := ha.bddAbove
      have hd : (@dite (lp (fun _ : ι ↦ ℝ) p) (S.Nonempty ∧ BddAbove S)
          (Classical.propDecidable _)
          (fun h ↦ ⟨fun i ↦ sSup ((fun f : lp (fun _ : ι ↦ ℝ) p ↦ f i) '' S),
            memℓp_csSup_real h.1 h.2⟩)
          (fun _ ↦ 0)) =
          ⟨fun i ↦ sSup ((fun f : lp (fun _ : ι ↦ ℝ) p ↦ f i) '' S),
            memℓp_csSup_real hne hbdd⟩ :=
        dite_eq_left_of_eq_true (eq_true ⟨hne, hbdd⟩)
      rw [hd]
      refine ⟨fun f hf i ↦ le_csSup ⟨hbdd.some i, by
          rintro _ ⟨g, hg, rfl⟩; exact hbdd.some_mem hg i⟩ ⟨f, hf, rfl⟩,
        fun w hw i ↦ csSup_le (hne.image _) (by rintro _ ⟨f, hf, rfl⟩; exact hw hf i)⟩
  isGLB_sInf_of_isGLB S a ha := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · have hd : (@dite (lp (fun _ : ι ↦ ℝ) p) ((-(∅ : Set _)).Nonempty ∧ BddAbove (-(∅ : Set _)))
          (Classical.propDecidable _)
          (fun h ↦ -⟨fun i ↦ sSup ((fun f : lp (fun _ : ι ↦ ℝ) p ↦ f i) '' (-(∅ : Set _))),
            memℓp_csSup_real h.1 h.2⟩)
          (fun _ ↦ 0)) = 0 :=
        dite_eq_right fun h ↦ absurd h.1 (by simp)
      rw [hd]
      suffices (0 : lp (fun _ : ι ↦ ℝ) p) = a from this ▸ ha
      classical
      ext i
      have hle : a + lp.single p i (1 : ℝ) ≤ a := ha.2 fun _ h ↦ h.elim
      have hle_i := hle i
      simp only [FunLike.coe_add, Pi.add_apply, lp.single_apply, Pi.single_eq_same] at hle_i
      linarith
    · obtain ⟨L, hL⟩ := ha.bddBelow
      have hneg_bdd : BddAbove (-S) := ⟨-L, fun _ hf ↦ by
        rw [Set.mem_neg] at hf
        simpa only [neg_neg] using neg_le_neg (hL hf)⟩
      have hd : (@dite (lp (fun _ : ι ↦ ℝ) p) ((-S).Nonempty ∧ BddAbove (-S))
          (Classical.propDecidable _)
          (fun h ↦ -⟨fun i ↦ sSup ((fun f : lp (fun _ : ι ↦ ℝ) p ↦ f i) '' (-S)),
            memℓp_csSup_real h.1 h.2⟩)
          (fun _ ↦ 0)) =
          -⟨fun i ↦ sSup ((fun f : lp (fun _ : ι ↦ ℝ) p ↦ f i) '' (-S)),
            memℓp_csSup_real hne.neg hneg_bdd⟩ :=
        dite_eq_left_of_eq_true (eq_true ⟨hne.neg, hneg_bdd⟩)
      rw [hd]
      have hLUB : IsLUB (-S) ⟨fun i ↦ sSup ((fun f : lp (fun _ : ι ↦ ℝ) p ↦ f i) '' (-S)),
          memℓp_csSup_real hne.neg hneg_bdd⟩ :=
        ⟨fun f hf i ↦ le_csSup ⟨(-L) i, by
            rintro _ ⟨g, hg, rfl⟩
            rw [Set.mem_neg] at hg
            simpa only [FunLike.coe_neg, Pi.neg_apply, neg_neg] using neg_le_neg (hL hg i)⟩
            ⟨f, hf, rfl⟩,
          fun w hw i ↦ csSup_le (hne.neg.image _) (by rintro _ ⟨f, hf, rfl⟩; exact hw hf i)⟩
      exact ⟨fun _ hf ↦ neg_le.mp (hLUB.1 (Set.neg_mem_neg.mpr hf)),
        fun _ hw ↦ le_neg.mpr <| hLUB.2 fun _ hf ↦ by
          rw [Set.mem_neg] at hf
          simpa only [neg_neg] using neg_le_neg (hw hf)⟩
  exists_isLUB_of_nonempty_bddAbove S hne hbdd :=
    ⟨⟨fun i ↦ sSup ((fun f : lp (fun _ : ι ↦ ℝ) p ↦ f i) '' S), memℓp_csSup_real hne hbdd⟩,
      ⟨fun f hf i ↦ le_csSup ⟨hbdd.some i, by
          rintro _ ⟨g, hg, rfl⟩; exact hbdd.some_mem hg i⟩ ⟨f, hf, rfl⟩,
        fun w hw i ↦ csSup_le (hne.image _) (by rintro _ ⟨f, hf, rfl⟩; exact hw hf i)⟩⟩
  exists_isGLB_of_nonempty_bddBelow S hne hbdd := by
    obtain ⟨L, hL⟩ := hbdd
    have hneg_bdd : BddAbove (-S) := ⟨-L, fun _ hf ↦ by
      rw [Set.mem_neg] at hf
      simpa only [neg_neg] using neg_le_neg (hL hf)⟩
    have hLUB : IsLUB (-S) ⟨fun i ↦ sSup ((fun f : lp (fun _ : ι ↦ ℝ) p ↦ f i) '' (-S)),
        memℓp_csSup_real hne.neg hneg_bdd⟩ :=
      ⟨fun f hf i ↦ le_csSup ⟨(-L) i, by
          rintro _ ⟨g, hg, rfl⟩
          rw [Set.mem_neg] at hg
          simpa only [FunLike.coe_neg, Pi.neg_apply, neg_neg] using neg_le_neg (hL hg i)⟩
          ⟨f, hf, rfl⟩,
        fun w hw i ↦ csSup_le (hne.neg.image _) (by rintro _ ⟨f, hf, rfl⟩; exact hw hf i)⟩
    exact ⟨-⟨fun i ↦ sSup ((fun f : lp (fun _ : ι ↦ ℝ) p ↦ f i) '' (-S)),
        memℓp_csSup_real hne.neg hneg_bdd⟩,
      ⟨fun _ hf ↦ neg_le.mp (hLUB.1 (Set.neg_mem_neg.mpr hf)),
        fun _ hw ↦ le_neg.mpr <| hLUB.2 fun _ hf ↦ by
          rw [Set.mem_neg] at hf
          simpa only [neg_neg] using neg_le_neg (hw hf)⟩⟩

/-- Scoped Dedekind-complete (`ConditionallyCompleteLattice`) instance on `lp (fun _ : ι ↦ ℝ) p`
for `1 ≤ p` (activate via `open scoped lp`). -/
noncomputable scoped instance instConditionallyCompleteLattice :
    ConditionallyCompleteLattice (lp (fun _ : ι ↦ ℝ) p) :=
  lpConditionallyCompleteLattice

end RealDedekindComplete

section OrderContinuity

/-- For any index type `ι` and finite exponent `1 ≤ p < ∞`, `lp (fun _ : ι ↦ ℝ) p` is a
KB-space. -/
theorem isKBSpace_of_ne_top {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    IsKBSpace (lp (fun _ : ι ↦ ℝ) p) := by
  refine isKBSpace_of_forall_monotone_norm_bdd fun x hx_mono hx0 hbdd ↦ ?_
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hbdd_i (i : ι) : BddAbove (range fun n : ℕ ↦ x n i) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (Real.le_norm_self (x n i)).trans
      ((norm_apply_le_norm hp0 (x n) i).trans (hC (x n) ⟨n, rfl⟩))
  let u₀ : ι → ℝ := fun i ↦ ⨆ n : ℕ, x n i
  have hlim_i (i : ι) : Tendsto (fun n : ℕ ↦ x n i) atTop (𝓝 (u₀ i)) :=
    tendsto_atTop_ciSup (fun _ _ h ↦ hx_mono h i) (hbdd_i i)
  have hu_mem : Memℓp u₀ p :=
    memℓp_of_tendsto (E := fun _ : ι ↦ ℝ) hbdd (tendsto_pi_nhds.mpr hlim_i)
  let u : lp (fun _ : ι ↦ ℝ) p := ⟨u₀, hu_mem⟩
  have hx_le_u (n : ℕ) (i : ι) : x n i ≤ u i := le_ciSup (hbdd_i i) n
  have hbound (n : ℕ) (i : ι) : ‖‖u i - x n i‖ ^ p.toReal‖ ≤ ‖u i‖ ^ p.toReal := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hx_le_u n i)),
      abs_of_nonneg ((hx0 0 i).trans (hx_le_u 0 i))]
    exact Real.rpow_le_rpow (sub_nonneg.mpr (hx_le_u n i))
      (sub_le_self (u i) (hx0 n i)) hr.le
  have hsum_u : Summable fun i : ι ↦ ‖u i‖ ^ p.toReal := (lp.memℓp u).summable hr
  have hlim_pow (i : ι) :
      Tendsto (fun n : ℕ ↦ ‖u i - x n i‖ ^ p.toReal) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ ↦ ‖u i - x n i‖ ^ p.toReal) atTop
        (𝓝 (‖u i - u i‖ ^ p.toReal)) :=
      ((tendsto_const_nhds.sub (hlim_i i)).norm).rpow_const (Or.inr hr.le)
    simpa [sub_self, Real.zero_rpow hr.ne'] using ht
  have htsum_lim :
      Tendsto (fun n : ℕ ↦ ∑' i : ι, ‖u i - x n i‖ ^ p.toReal) atTop (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence hsum_u hlim_pow
      (Eventually.of_forall hbound)
  refine ⟨u, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hnorm_eq (n : ℕ) :
      ‖x n - u‖ = (∑' i : ι, ‖u i - x n i‖ ^ p.toReal) ^ (1 / p.toReal) := by
    rw [norm_sub_rev, norm_eq_tsum_rpow hr]
    rfl
  simp_rw [hnorm_eq]
  have hpow := htsum_lim.rpow_const (Or.inr (one_div_nonneg.mpr hr.le))
  simpa only [one_div, Real.zero_rpow (inv_ne_zero hr.ne')] using hpow

/-- For any index type `ι` and finite exponent `1 ≤ p < ∞`, `lp (fun _ : ι ↦ ℝ) p` has
order-continuous norm. -/
theorem hasOrderContinuousNorm_of_ne_top {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    HasOrderContinuousNorm (lp (fun _ : ι ↦ ℝ) p) :=
  have : IsKBSpace (lp (fun _ : ι ↦ ℝ) p) := isKBSpace_of_ne_top hp
  IsKBSpace.hasOrderContinuousNorm

/-- `lp (fun _ : ℕ ↦ ℝ) ∞` does not have order-continuous norm: the increasing indicator sequence
`1_{[0, n)}` is bounded above by `1` in `ℓ^∞`, yet `‖f_{n+1} - f_n‖ = 1` for every `n`. -/
theorem not_hasOrderContinuousNorm_top :
    ¬ HasOrderContinuousNorm (lp (fun _ : ℕ ↦ ℝ) ∞) := by
  intro hOC
  let f : ℕ → lp (fun _ : ℕ ↦ ℝ) ∞ := fun n ↦
    ⟨fun k ↦ if k < n then (1 : ℝ) else 0, memℓp_infty ⟨1, by
      rintro _ ⟨k, rfl⟩
      dsimp only
      split_ifs <;> norm_num⟩⟩
  have hf_apply (n k : ℕ) : f n k = if k < n then (1 : ℝ) else 0 := rfl
  have hf_mono : Monotone f := fun m n hmn k ↦ by
    dsimp only
    rw [hf_apply, hf_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · norm_num
    · exact le_rfl
  have hf_bdd : BddAbove (range f) := by
    refine ⟨⟨fun _ ↦ (1 : ℝ), memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; norm_num⟩⟩, ?_⟩
    rintro _ ⟨n, rfl⟩ k
    change f n k ≤ (1 : ℝ)
    rw [hf_apply]
    split_ifs <;> norm_num
  obtain ⟨u, hu⟩ := tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm hf_mono hf_bdd
  have hdiff : Tendsto (fun n ↦ ‖f (n + 1) - f n‖) atTop (𝓝 0) := by
    simpa [sub_self] using ((hu.comp (tendsto_add_atTop_nat 1)).sub hu).norm
  have hge1 (n : ℕ) : 1 ≤ ‖f (n + 1) - f n‖ := by
    have h1 := norm_apply_le_norm ENNReal.top_ne_zero (f (n + 1) - f n) n
    simpa [hf_apply] using h1
  linarith [ge_of_tendsto' hdiff hge1]

end OrderContinuity

end lp

/-! ### Separability of `C₀(ι, E)` and `SequenceSpace.ConvergentSeq` -/

namespace ZeroAtInftyContinuousMap
open _root_.ZeroAtInftyContinuousMap

/-- On a countable discrete space `ι`, `C₀(ι, E)` is separable whenever `E` is a separable normed
additive commutative group. -/
theorem separableSpace_discrete {ι E : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [Countable ι] [NormedAddCommGroup E] [TopologicalSpace.SeparableSpace E] :
    TopologicalSpace.SeparableSpace C₀(ι, E) := by
  classical
  set S : Set C₀(ι, E) := ⋃ i : ι, Set.range (single i : E → C₀(ι, E))
  have hcont (i : ι) : Continuous (single i : E → C₀(ι, E)) :=
    (Isometry.of_dist_eq fun a b ↦ by
      simp only [dist_eq_norm, ← single_sub, norm_single]).continuous
  have hS : TopologicalSpace.IsSeparable S :=
    .iUnion fun i ↦ TopologicalSpace.isSeparable_range (hcont i)
  rw [← TopologicalSpace.isSeparable_univ_iff]
  refine (hS.span (R := ℕ)).closure.mono fun f _ ↦
    mem_closure_of_tendsto (hasSum_single f) (Eventually.of_forall fun s ↦ ?_)
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span (Set.mem_iUnion.2 ⟨i, f i, rfl⟩)

end ZeroAtInftyContinuousMap

namespace SequenceSpace
open _root_.SequenceSpace

/-- `SequenceSpace.ConvergentSeq 𝕜` is separable over `𝕜 = ℝ` or `ℂ`. -/
theorem separableSpace_convergentSeq {𝕜 : Type*} [RCLike 𝕜] :
    TopologicalSpace.SeparableSpace (ConvergentSeq 𝕜) := by
  have : TopologicalSpace.SeparableSpace C₀(ℕ, 𝕜) :=
    ZeroAtInftyContinuousMap.separableSpace_discrete
  let Φ : 𝕜 × C₀(ℕ, 𝕜) → ConvergentSeq 𝕜 :=
    fun p ↦ p.1 • cConstOne 𝕜 + c0ToConvergentSeqLI 𝕜 p.2
  have hcont : Continuous Φ :=
    (continuous_fst.smul continuous_const).add
      ((c0ToConvergentSeqLI 𝕜).continuous.comp continuous_snd)
  have hsurj : Function.Surjective Φ := fun x ↦
    ⟨(cLimCLM 𝕜 x, cToC0CLM 𝕜 x), (eq_cLimCLM_smul_add_cToC0CLM 𝕜 x).symm⟩
  exact hsurj.denseRange.separableSpace hcont

/-- Separability instance for `SequenceSpace.ConvergentSeq 𝕜` (`[RCLike 𝕜]`). -/
instance instSeparableSpaceConvergentSeq {𝕜 : Type*} [RCLike 𝕜] :
    TopologicalSpace.SeparableSpace (ConvergentSeq 𝕜) :=
  separableSpace_convergentSeq

end SequenceSpace

/-! ### Phillips' Lemma and Consequences -/

section BlockHelpers

private lemma exists_mem_Ico_of_strictMono {m : ℕ → ℕ} (hm0 : m 0 = 0)
    (hm : ∀ k, m k < m (k + 1)) (i : ℕ) : ∃ k, m k ≤ i ∧ i < m (k + 1) := by
  classical
  have hmono : StrictMono m := strictMono_nat_of_lt_succ hm
  have hex : ∃ k, i < m (k + 1) := ⟨i, lt_of_le_of_lt (hmono.id_le i) (hm i)⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  by_cases h0 : Nat.find hex = 0
  · rw [h0, hm0]; exact Nat.zero_le i
  · have hpos := Nat.pos_of_ne_zero h0
    have hmin := Nat.find_min hex (Nat.sub_lt hpos Nat.zero_lt_one)
    rw [Nat.sub_add_cancel hpos] at hmin
    omega

private noncomputable def blockOf {m : ℕ → ℕ} (hm0 : m 0 = 0)
    (hm : ∀ k, m k < m (k + 1)) (i : ℕ) : ℕ :=
  Classical.choose (exists_mem_Ico_of_strictMono hm0 hm i)

private lemma mem_Ico_blockOf {m : ℕ → ℕ} (hm0 : m 0 = 0)
    (hm : ∀ k, m k < m (k + 1)) (i : ℕ) :
    i ∈ Finset.Ico (m (blockOf hm0 hm i)) (m (blockOf hm0 hm i + 1)) :=
  Finset.mem_Ico.2 (Classical.choose_spec (exists_mem_Ico_of_strictMono hm0 hm i))

private lemma blockOf_eq_of_mem_Ico {m : ℕ → ℕ} (hm0 : m 0 = 0)
    (hm : ∀ k, m k < m (k + 1)) {i k : ℕ} (hi : i ∈ Finset.Ico (m k) (m (k + 1))) :
    blockOf hm0 hm i = k := by
  have hmono : StrictMono m := strictMono_nat_of_lt_succ hm
  have hb := Finset.mem_Ico.1 (mem_Ico_blockOf hm0 hm i)
  have hk := Finset.mem_Ico.1 hi
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : m (blockOf hm0 hm i + 1) ≤ m k := hmono.monotone (by omega)
    omega
  · have : m (k + 1) ≤ m (blockOf hm0 hm i) := hmono.monotone (by omega)
    omega

private lemma pairwiseDisjoint_Ico {m : ℕ → ℕ} (hm : ∀ k, m k < m (k + 1)) :
    Pairwise fun j k ↦ Disjoint (Finset.Ico (m j) (m (j + 1))) (Finset.Ico (m k) (m (k + 1))) := by
  have hmono : StrictMono m := strictMono_nat_of_lt_succ hm
  intro j k hjk
  rw [Finset.disjoint_left]
  intro i hj hk
  rw [Finset.mem_Ico] at hj hk
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have : m (j + 1) ≤ m k := hmono.monotone (by omega)
    omega
  · have : m (k + 1) ≤ m j := hmono.monotone (by omega)
    omega

private lemma sum_block_eq_ite {m : ℕ → ℕ} (hm0 : m 0 = 0)
    (hm : ∀ k, m k < m (k + 1)) {b : ℕ → ℕ → ℝ}
    (hb : ∀ k i, i ∉ Finset.Ico (m k) (m (k + 1)) → b k i = 0)
    (s : Finset ℕ) (i : ℕ) :
    ∑ k ∈ s, b k i = if blockOf hm0 hm i ∈ s then b (blockOf hm0 hm i) i else 0 := by
  classical
  by_cases hmem : blockOf hm0 hm i ∈ s
  · rw [ite_eq_left hmem, Finset.sum_eq_single (blockOf hm0 hm i)]
    · intro k _ hkn
      exact hb k i fun hi ↦ hkn (blockOf_eq_of_mem_Ico hm0 hm hi).symm
    · intro hbad; exact (hbad hmem).elim
  · rw [ite_eq_right hmem, Finset.sum_eq_zero]
    intro k hk
    exact hb k i fun hi ↦ hmem (blockOf_eq_of_mem_Ico hm0 hm hi ▸ hk)

private lemma exists_almostDisjoint_family :
    ∃ A : (ℕ → Bool) → Set ℕ, (∀ α, (A α).Infinite) ∧
      ∀ {α β}, α ≠ β → (A α ∩ A β).Finite := by
  let enc : (ℕ → Bool) → ℕ → ℕ := fun α n ↦ Encodable.encode (List.ofFn fun i : Fin n ↦ α i)
  have henc_inj : ∀ α, Function.Injective (enc α) := fun α _ _ h ↦ by
    simpa using congrArg List.length (Encodable.encode_injective h)
  refine ⟨fun α ↦ Set.range (enc α), fun α ↦ Set.infinite_range_of_injective (henc_inj α), ?_⟩
  intro α β hne
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, α n₀ ≠ β n₀ := by
    by_contra h; push Not at h; exact hne (funext h)
  refine ((Finset.range (n₀ + 1)).image (enc α)).finite_toSet.subset ?_
  rintro x ⟨⟨m₁, rfl⟩, ⟨m₂, hm₂⟩⟩
  have hlist : List.ofFn (fun i : Fin m₂ ↦ β i) = List.ofFn (fun i : Fin m₁ ↦ α i) :=
    Encodable.encode_injective hm₂
  have hlen : m₂ = m₁ := by simpa using congrArg List.length hlist
  have hlt : m₁ < n₀ + 1 := by
    by_contra hge
    have hget := congrArg (fun l : List Bool ↦ l[n₀]?) hlist
    have hn₀m₁ : n₀ < m₁ := by omega
    have hn₀m₂ : n₀ < m₂ := hlen ▸ hn₀m₁
    simp [hn₀m₁, hn₀m₂] at hget
    exact hn₀ hget.symm
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨m₁, Finset.mem_range.2 hlt, rfl⟩)

end BlockHelpers

namespace lp
open _root_.lp

private lemma phillips_summable (ψ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) :
    Summable fun k ↦ |ψ (lp.single ∞ k 1)| := by
  let ψ₀ : StrongDual ℝ C₀(ℕ, ℝ) :=
    ψ.comp (ZeroAtInftyContinuousMap.toLpInfty ℝ).toContinuousLinearMap
  have heq (k : ℕ) : ψ₀ (ZeroAtInftyContinuousMap.single k 1) = ψ (lp.single ∞ k 1) := by
    refine congrArg ψ ?_
    ext i
    simp [ZeroAtInftyContinuousMap.toLpInfty_apply, ZeroAtInftyContinuousMap.single_apply,
      lp.single_apply, Pi.single_apply]
  simpa [ψ₀, heq, Real.norm_eq_abs] using
    ZeroAtInftyContinuousMap.summable_norm_apply_single_one ψ₀

/-- **Phillips' lemma**: if `(φ n)` is a sequence in `(lp (fun _ : ℕ ↦ ℝ) ∞)^*` converging
weak-$*$ to `0` (`∀ y, Tendsto (fun n ↦ φ n y) atTop (𝓝 0)`), then the coordinate traces
`k ↦ |φ n (lp.single ∞ k 1)|` are summable for each `n` and their `ℓ¹`-norms tend to `0`. -/
theorem phillips_lemma (φ : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))
    (hφ : ∀ y : lp (fun _ : ℕ ↦ ℝ) ∞, Tendsto (fun n ↦ φ n y) atTop (𝓝 0)) :
    (∀ n, Summable fun k ↦ |φ n (lp.single ∞ k 1)|) ∧
      Tendsto (fun n ↦ ∑' k : ℕ, |φ n (lp.single ∞ k 1)|) atTop (𝓝 0) := by
  classical
  have hsum (n : ℕ) : Summable fun k ↦ |φ n (lp.single ∞ k 1)| := phillips_summable (φ n)
  refine ⟨hsum, ?_⟩
  by_contra hnt
  rw [Metric.tendsto_atTop] at hnt
  push Not at hnt
  obtain ⟨δ, hδ, hnot⟩ := hnt
  set ε : ℝ := δ / 4
  have hε : 0 < ε := by positivity
  have h4ε : 4 * ε = δ := by dsimp [ε]; ring
  have hbig (N : ℕ) : ∃ n ≥ N, 4 * ε ≤ ∑' k : ℕ, |φ n (lp.single ∞ k 1)| := by
    obtain ⟨n, hn, hdn⟩ := hnot N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)] at hdn
    exact ⟨n, hn, h4ε ▸ hdn⟩
  let StepProp (mk prevN n m' : ℕ) : Prop :=
    prevN ≤ n ∧ mk < m' ∧
      (∑ i ∈ Finset.range mk, |φ n (lp.single ∞ i 1)| < ε / 8) ∧
      (4 * ε ≤ ∑' i : ℕ, |φ n (lp.single ∞ i 1)|) ∧
      (∑' i : ℕ, |φ n (lp.single ∞ (i + m') 1)| < ε / 8)
  have hstep : ∀ mk prevN : ℕ, ∃ n m', StepProp mk prevN n m' := by
    intro mk prevN
    have hhead : Tendsto (fun n ↦ ∑ i ∈ Finset.range mk, |φ n (lp.single ∞ i 1)|) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range mk) fun i _ ↦
        (hφ (lp.single ∞ i 1)).abs
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hhead (ε / 8) (by positivity)
    obtain ⟨n, hn_ge, hn_big⟩ := hbig (max prevN N₁)
    have htail_lim : Tendsto (fun K ↦ ∑' i : ℕ, |φ n (lp.single ∞ (i + K) 1)|) atTop (𝓝 0) :=
      tendsto_sum_nat_add fun i ↦ |φ n (lp.single ∞ i 1)|
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 htail_lim (ε / 8) (by positivity)
    let m' : ℕ := max (mk + 1) K
    have hm'_tail : ∑' i : ℕ, |φ n (lp.single ∞ (i + m') 1)| < ε / 8 := by
      have h1 := hK m' (le_max_right _ _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)] at h1
    have hn_head : ∑ i ∈ Finset.range mk, |φ n (lp.single ∞ i 1)| < ε / 8 := by
      have h1 := hN₁ n ((le_max_right prevN N₁).trans hn_ge)
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at h1
    exact ⟨n, m', (le_max_left prevN N₁).trans hn_ge, Nat.lt_of_lt_of_le (Nat.lt_succ_self mk)
      (le_max_left _ _), hn_head, hn_big, hm'_tail⟩
  let next : ℕ × ℕ → { t : ℕ × ℕ // True } := fun p ↦
    ⟨((hstep p.1 p.2).choose, (hstep p.1 p.2).choose_spec.choose), trivial⟩
  have hnext_spec (p : ℕ × ℕ) : StepProp p.1 p.2 (next p).val.1 (next p).val.2 :=
    (hstep p.1 p.2).choose_spec.choose_spec
  let recState : ℕ → ℕ × ℕ := Nat.rec (0, 0) fun _ p ↦ ((next p).val.2, (next p).val.1 + 1)
  let m : ℕ → ℕ := fun k ↦ (recState k).1
  let n : ℕ → ℕ := fun k ↦ (next (recState k)).val.1
  have hm0 : m 0 = 0 := rfl
  have hm : ∀ k, m k < m (k + 1) := fun k ↦ (hnext_spec (recState k)).2.1
  have hn_strict : StrictMono n := strictMono_nat_of_lt_succ fun k ↦ by
    have hge : (recState (k + 1)).2 ≤ n (k + 1) := (hnext_spec (recState (k + 1))).1
    change n k + 1 ≤ n (k + 1) at hge
    omega
  have hI_big (k : ℕ) :
      2 * ε ≤ ∑ i ∈ Finset.Ico (m k) (m (k + 1)), |φ (n k) (lp.single ∞ i 1)| := by
    have hp := hnext_spec (recState k)
    have hsplit : ∑ i ∈ Finset.range (m (k + 1)), |φ (n k) (lp.single ∞ i 1)| +
        ∑' i : ℕ, |φ (n k) (lp.single ∞ (i + m (k + 1)) 1)| =
        ∑' i : ℕ, |φ (n k) (lp.single ∞ i 1)| :=
      (hsum (n k)).sum_add_tsum_nat_add (m (k + 1))
    have hrange : ∑ i ∈ Finset.range (m (k + 1)), |φ (n k) (lp.single ∞ i 1)| =
        ∑ i ∈ Finset.range (m k), |φ (n k) (lp.single ∞ i 1)| +
          ∑ i ∈ Finset.Ico (m k) (m (k + 1)), |φ (n k) (lp.single ∞ i 1)| :=
      (Finset.sum_range_add_sum_Ico _ (hm k).le).symm
    linarith [hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2]
  have hI_tail (k : ℕ) : (∑' i : ℕ, |φ (n k) (lp.single ∞ i 1)|) -
      ∑ i ∈ Finset.Ico (m k) (m (k + 1)), |φ (n k) (lp.single ∞ i 1)| < ε / 4 := by
    have hp := hnext_spec (recState k)
    have hsplit : ∑ i ∈ Finset.range (m (k + 1)), |φ (n k) (lp.single ∞ i 1)| +
        ∑' i : ℕ, |φ (n k) (lp.single ∞ (i + m (k + 1)) 1)| =
        ∑' i : ℕ, |φ (n k) (lp.single ∞ i 1)| :=
      (hsum (n k)).sum_add_tsum_nat_add (m (k + 1))
    have hrange : ∑ i ∈ Finset.range (m (k + 1)), |φ (n k) (lp.single ∞ i 1)| =
        ∑ i ∈ Finset.range (m k), |φ (n k) (lp.single ∞ i 1)| +
          ∑ i ∈ Finset.Ico (m k) (m (k + 1)), |φ (n k) (lp.single ∞ i 1)| :=
      (Finset.sum_range_add_sum_Ico _ (hm k).le).symm
    linarith [hp.2.2.1, hp.2.2.2.2]
  let b : ℕ → lp (fun _ : ℕ ↦ ℝ) ∞ := fun k ↦
    ∑ i ∈ Finset.Ico (m k) (m (k + 1)),
      (if 0 ≤ φ (n k) (lp.single ∞ i 1) then (1 : ℝ) else -1) • lp.single ∞ i 1
  have hb_supp (k i : ℕ) (hi : i ∉ Finset.Ico (m k) (m (k + 1))) : b k i = 0 := by
    simp only [b, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      lp.single_apply, Pi.single_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [hij]
  have hb_le (k : ℕ) : ‖b k‖ ≤ 1 := by
    refine norm_le_of_forall_le zero_le_one fun i ↦ ?_
    simp only [b, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      lp.single_apply, Pi.single_apply, smul_eq_mul]
    by_cases hi : i ∈ Finset.Ico (m k) (m (k + 1))
    · rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (fun h ↦ (h hi).elim)]
      simp only [↓reduceIte, mul_one, Real.norm_eq_abs]
      split_ifs <;> norm_num
    · rw [Finset.sum_eq_zero fun j hj ↦ by have hij : i ≠ j := fun h ↦ hi (h ▸ hj); simp [hij],
        _root_.norm_zero]
      exact zero_le_one
  have hφ_b_self (k : ℕ) : 2 * ε ≤ φ (n k) (b k) := by
    have heq : φ (n k) (b k) =
        ∑ i ∈ Finset.Ico (m k) (m (k + 1)), |φ (n k) (lp.single ∞ i 1)| := by
      simp only [b, map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h0)]
    exact heq ▸ hI_big k
  have hφ_b_finset (k : ℕ) (s : Finset ℕ) (hk : k ∉ s) :
      |φ (n k) (∑ j ∈ s, b j)| < ε / 4 := by
    let t : Finset ℕ := s.biUnion fun j ↦ Finset.Ico (m j) (m (j + 1))
    have ht_disj : Disjoint t (Finset.Ico (m k) (m (k + 1))) := by
      rw [Finset.disjoint_left]
      intro i hit hik
      obtain ⟨j, hjs, hij⟩ := Finset.mem_biUnion.1 hit
      have hjk : j ≠ k := fun h ↦ hk (h ▸ hjs)
      exact Finset.disjoint_left.1 (pairwiseDisjoint_Ico hm hjk) hij hik
    have htri : |φ (n k) (∑ j ∈ s, b j)| ≤
        ∑ i ∈ t, |φ (n k) (lp.single ∞ i 1)| := by
      rw [map_sum]
      calc |∑ j ∈ s, φ (n k) (b j)|
          ≤ ∑ j ∈ s, |φ (n k) (b j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ s, ∑ i ∈ Finset.Ico (m j) (m (j + 1)), |φ (n k) (lp.single ∞ i 1)| := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            simp only [b, map_sum, map_smul, smul_eq_mul]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            rw [abs_mul]
            split_ifs <;> simp
        _ = ∑ i ∈ t, |φ (n k) (lp.single ∞ i 1)| := by
            rw [Finset.sum_biUnion fun j₁ _ j₂ _ h12 ↦ pairwiseDisjoint_Ico hm h12]
    have hsum_le : ∑ i ∈ t, |φ (n k) (lp.single ∞ i 1)| +
        ∑ i ∈ Finset.Ico (m k) (m (k + 1)), |φ (n k) (lp.single ∞ i 1)| ≤
        ∑' i : ℕ, |φ (n k) (lp.single ∞ i 1)| := by
      rw [← Finset.sum_union ht_disj]
      exact (hsum (n k)).sum_le_tsum _ fun _ _ ↦ abs_nonneg _
    linarith [hI_tail k]
  let w : Set ℕ → lp (fun _ : ℕ ↦ ℝ) ∞ := fun A ↦
    ⟨fun i ↦ if blockOf hm0 hm i ∈ A then b (blockOf hm0 hm i) i else 0,
      memℓp_infty ⟨1, Set.forall_mem_range.2 fun i ↦ by
        split_ifs
        · exact (norm_apply_le_norm ENNReal.top_ne_zero _ i).trans (hb_le _)
        · simp⟩⟩
  have hw_apply (A : Set ℕ) (i : ℕ) :
      w A i = if blockOf hm0 hm i ∈ A then b (blockOf hm0 hm i) i else 0 := rfl
  have hw_union {A B : Set ℕ} (hAB : Disjoint A B) : w (A ∪ B) = w A + w B := by
    ext i
    simp only [hw_apply, FunLike.coe_add, Pi.add_apply, Set.mem_union]
    by_cases hA : blockOf hm0 hm i ∈ A
    · simp [hA, Set.disjoint_left.1 hAB hA]
    · by_cases hB : blockOf hm0 hm i ∈ B <;> simp [hA, hB]
  have hw_single (k : ℕ) : w {k} = b k := by
    ext i
    simp only [hw_apply, Set.mem_singleton_iff]
    split_ifs with h
    · rw [h]
    · exact (hb_supp k i fun hi ↦ h (blockOf_eq_of_mem_Ico hm0 hm hi)).symm
  have hw_finset (s : Finset ℕ) : w (s : Set ℕ) = ∑ j ∈ s, b j := by
    ext i
    simp only [hw_apply, Finset.mem_coe, FunLike.coe_sum, Finset.sum_apply]
    exact (sum_block_eq_ite hm0 hm hb_supp s i).symm
  have hnorm_sum_w (s : Finset (ℕ → Bool)) (B : (ℕ → Bool) → Set ℕ) (σ : (ℕ → Bool) → ℝ)
      (hdisj : (s : Set (ℕ → Bool)).PairwiseDisjoint B) (hσ : ∀ r ∈ s, |σ r| ≤ 1) :
      ‖∑ r ∈ s, σ r • w (B r)‖ ≤ 1 := by
    refine norm_le_of_forall_le zero_le_one fun i ↦ ?_
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      hw_apply]
    by_cases hex : ∃ r ∈ s, blockOf hm0 hm i ∈ B r
    · obtain ⟨r₀, hr₀, hBr₀⟩ := hex
      rw [Finset.sum_eq_single r₀ (fun r hr hne ↦ by
          simp [Set.disjoint_left.1 (hdisj hr₀ hr hne.symm) hBr₀]) (fun h ↦ (h hr₀).elim),
        ite_eq_left hBr₀, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hσ r₀ hr₀)
        ((Real.norm_eq_abs _).symm.trans_le
          ((norm_apply_le_norm ENNReal.top_ne_zero _ i).trans (hb_le _)))
        (abs_nonneg _) zero_le_one).trans (one_mul 1).le
    · push Not at hex
      rw [Finset.sum_eq_zero fun r hr ↦ by simp [hex r hr], _root_.norm_zero]
      exact zero_le_one
  obtain ⟨A, hA_inf, hA_ad⟩ := exists_almostDisjoint_family
  let Tset : ℕ → Set (ℕ → Bool) :=
    fun k ↦ {α | k ∈ A α ∧ (3 / 2 : ℝ) * ε ≤ |φ (n k) (w (A α \ {k}))|}
  have hcover : (Set.univ : Set (ℕ → Bool)) = ⋃ k : ℕ, Tset k := by
    ext α
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff, Tset, Set.mem_ofPred_eq]
    have htend : Tendsto (fun k ↦ φ (n k) (w (A α))) atTop (𝓝 0) :=
      (hφ (w (A α))).comp hn_strict.tendsto_atTop
    have hfin : {k : ℕ | ¬ |φ (n k) (w (A α))| < ε / 2}.Finite :=
      Filter.eventually_cofinite.1 <| by
        rw [Nat.cofinite_eq_atTop]
        exact (eventually_atTop.2 (Metric.tendsto_atTop.1 htend (ε / 2) (by positivity))).mono
          fun k hk ↦ by simpa [Real.dist_eq] using hk
    obtain ⟨k, hkA, hk_small⟩ := ((hA_inf α).sdiff hfin).nonempty
    have hlt : |φ (n k) (w (A α))| < ε / 2 := not_not.1 hk_small
    refine ⟨k, hkA, ?_⟩
    have hsplit : A α = {k} ∪ (A α \ {k}) := by
      ext j; by_cases hj : j = k <;> simp [hj, hkA]
    have hfk : φ (n k) (w (A α)) = φ (n k) (b k) + φ (n k) (w (A α \ {k})) := by
      conv_lhs => rw [hsplit, hw_union (by simp), map_add, hw_single]
    have htri : 2 * ε ≤ |φ (n k) (w (A α))| + |φ (n k) (w (A α \ {k}))| := by
      calc 2 * ε ≤ φ (n k) (b k) := hφ_b_self k
        _ ≤ |φ (n k) (b k)| := le_abs_self _
        _ = |φ (n k) (w (A α)) - φ (n k) (w (A α \ {k}))| := by
            rw [hfk, add_sub_cancel_right]
        _ ≤ |φ (n k) (w (A α))| + |φ (n k) (w (A α \ {k}))| := abs_sub _ _
    linarith
  have hT_fin : ∀ k, (Tset k).Finite := fun k ↦ by
    by_contra hinf
    obtain ⟨s, hs_sub, hs_card⟩ :=
      Set.Infinite.exists_subset_card_eq hinf (Nat.floor (‖φ (n k)‖ / ε) + 1)
    let Fset : Set ℕ :=
      (⋃ α ∈ s, ⋃ β ∈ s, if α = β then (∅ : Set ℕ) else A α ∩ A β) \ {k}
    have hF_fin : Fset.Finite :=
      Set.Finite.sdiff (s.finite_toSet.biUnion fun α _ ↦ s.finite_toSet.biUnion fun β _ ↦ by
        by_cases h : α = β
        · simp [h]
        · simpa [h] using hA_ad h)
    let F : Finset ℕ := hF_fin.toFinset
    have hkF : k ∉ F := by simp [F, Fset]
    let B : (ℕ → Bool) → Set ℕ := fun α ↦ A α \ ((F : Set ℕ) ∪ {k})
    have hB_disj : (s : Set (ℕ → Bool)).PairwiseDisjoint B := fun α hα β hβ hne ↦
      Set.disjoint_left.2 fun _ hnα hnβ ↦ hnα.2 (Or.inl (hF_fin.mem_toFinset.2
        ⟨Set.mem_biUnion hα (Set.mem_biUnion hβ (by simp [hne, hnα.1, hnβ.1])),
          fun h ↦ hnα.2 (Or.inr h)⟩))
    have hB_big : ∀ α ∈ s, ε < |φ (n k) (w (B α))| := fun α hα ↦ by
      let Fα : Finset ℕ := F.filter (fun j ↦ j ∈ A α)
      have hkFα : k ∉ Fα := fun h ↦ hkF (Finset.mem_filter.1 h).1
      have hsplit : A α \ {k} = B α ∪ (Fα : Set ℕ) := by
        ext j
        simp only [B, Fα, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union,
          Finset.mem_coe, Finset.mem_filter]
        by_cases hjF : j ∈ F
        · have hjk : j ≠ k := fun h ↦ hkF (h ▸ hjF)
          tauto
        · tauto
      have hdisj : Disjoint (B α) (Fα : Set ℕ) :=
        Set.disjoint_left.2 fun _ hnB hnFα ↦ hnB.2 (Or.inl (Finset.mem_filter.1 hnFα).1)
      have hadd : φ (n k) (w (A α \ {k})) = φ (n k) (w (B α)) + φ (n k) (∑ j ∈ Fα, b j) := by
        rw [hsplit, hw_union hdisj, map_add, hw_finset]
      have htri : |φ (n k) (w (A α \ {k}))| ≤
          |φ (n k) (w (B α))| + |φ (n k) (∑ j ∈ Fα, b j)| := by
        rw [hadd]; exact abs_add_le _ _
      linarith [(hs_sub hα).2, hφ_b_finset k Fα hkFα]
    let σ : (ℕ → Bool) → ℝ := fun α ↦ if 0 ≤ φ (n k) (w (B α)) then 1 else -1
    have hσ_norm (α : ℕ → Bool) (_ : α ∈ s) : |σ α| ≤ 1 := by
      dsimp only [σ]; split_ifs <;> norm_num
    have hsum_apply : φ (n k) (∑ α ∈ s, σ α • w (B α)) = ∑ α ∈ s, |φ (n k) (w (B α))| := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      dsimp only [σ]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h0)]
    have hcard_le : (s.card : ℝ) * ε < ‖φ (n k)‖ := by
      calc (s.card : ℝ) * ε
          = ∑ _α ∈ s, ε := by simp
        _ < ∑ α ∈ s, |φ (n k) (w (B α))| :=
            Finset.sum_lt_sum_of_nonempty (by
              rw [← Finset.card_pos, hs_card]; exact Nat.succ_pos _) fun α hα ↦ hB_big α hα
        _ = φ (n k) (∑ α ∈ s, σ α • w (B α)) := hsum_apply.symm
        _ ≤ |φ (n k) (∑ α ∈ s, σ α • w (B α))| := le_abs_self _
        _ ≤ ‖φ (n k)‖ * ‖∑ α ∈ s, σ α • w (B α)‖ := (φ (n k)).le_opNorm _
        _ ≤ ‖φ (n k)‖ * 1 := by gcongr; exact hnorm_sum_w s B σ hB_disj hσ_norm
        _ = ‖φ (n k)‖ := mul_one _
    have hgt : ‖φ (n k)‖ / ε < (s.card : ℝ) := by
      rw [hs_card]; exact_mod_cast Nat.lt_floor_add_one (‖φ (n k)‖ / ε)
    have hgt' : ‖φ (n k)‖ < (s.card : ℝ) * ε := (div_lt_iff₀ hε).mp hgt
    linarith
  have : Countable (ℕ → Bool) :=
    Set.countable_univ_iff.1 (hcover ▸ Set.countable_iUnion fun k ↦ (hT_fin k).countable)
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨k, hk⟩ := hg (fun j ↦ !(g j j))
  exact Bool.not_ne_self (g k k) (congrFun hk k).symm

end lp

namespace ZeroAtInftyContinuousMap
open _root_.ZeroAtInftyContinuousMap

/-- Every weak-$*$ null sequence in `(lp (fun _ : ℕ ↦ ℝ) ∞)^*` converges uniformly to `0` on
`toLpInfty ℝ '' Metric.closedBall (0 : C₀(ℕ, ℝ)) 1`. -/
theorem tendsto_uniform_toLpInfty_closedBall_of_weakStar_tendsto_zero
    (φ : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))
    (hφ : ∀ y : lp (fun _ : ℕ ↦ ℝ) ∞, Tendsto (fun n ↦ φ n y) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n (x : C₀(ℕ, ℝ)) ↦ φ n (toLpInfty ℝ x)) (fun _ ↦ 0)
      atTop (Metric.closedBall (0 : C₀(ℕ, ℝ)) 1) := by
  obtain ⟨hsum, hlim⟩ := lp.phillips_lemma φ hφ
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
  refine eventually_atTop.2 ⟨N, fun n hn x hx ↦ ?_⟩
  have hx_norm : ‖x‖ ≤ 1 := by simpa only [mem_closedBall_zero_iff] using hx
  let φ₀ : StrongDual ℝ C₀(ℕ, ℝ) := φ n |>.comp (toLpInfty ℝ).toContinuousLinearMap
  have hhas : HasSum (fun k ↦ φ n (lp.single ∞ k 1) * x k) (φ n (toLpInfty ℝ x)) := by
    have heq (k : ℕ) : φ₀ (single k 1) = φ n (lp.single ∞ k 1) := by
      refine congrArg (φ n) ?_
      ext i
      simp [toLpInfty_apply, single_apply, lp.single_apply, Pi.single_apply]
    simpa [φ₀, heq] using hasSum_apply_single_one_mul φ₀ x
  have hterm (k : ℕ) : |φ n (lp.single ∞ k 1) * x k| ≤ |φ n (lp.single ∞ k 1)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((Real.norm_eq_abs (x k) ▸ norm_coe_le_norm x k).trans hx_norm)
  have hsum_term : Summable fun k ↦ φ n (lp.single ∞ k 1) * x k := hhas.summable
  have hsum_abs : Summable fun k ↦ |φ n (lp.single ∞ k 1) * x k| := by
    simpa only [Real.norm_eq_abs] using hsum_term.norm
  have hle : |φ n (toLpInfty ℝ x)| ≤ ∑' k : ℕ, |φ n (lp.single ∞ k 1)| := by
    rw [← hhas.tsum_eq, ← Real.norm_eq_abs]
    calc ‖∑' k : ℕ, φ n (lp.single ∞ k 1) * x k‖
        ≤ ∑' k : ℕ, ‖φ n (lp.single ∞ k 1) * x k‖ := norm_tsum_le_tsum_norm hsum_term.norm
      _ = ∑' k : ℕ, |φ n (lp.single ∞ k 1) * x k| := by simp_rw [Real.norm_eq_abs]
      _ ≤ ∑' k : ℕ, |φ n (lp.single ∞ k 1)| :=
          hsum_abs.tsum_le_tsum hterm (hsum n)
  rw [Real.dist_eq, zero_sub, abs_neg]
  have hlt : ∑' k : ℕ, |φ n (lp.single ∞ k 1)| < ε := by
    have h1 := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)] at h1
  exact hle.trans_lt hlt

/-- Every weak-$*$ null sequence in `C₀(ℕ, ℝ)***` converges uniformly to `0` on the canonical
image of the closed unit ball `Metric.closedBall (0 : C₀(ℕ, ℝ)) 1` in `C₀(ℕ, ℝ)**`. -/
theorem tendsto_uniform_closedBall_of_weakStar_tendsto_zero
    (Φ : ℕ → StrongDual ℝ (StrongDual ℝ (StrongDual ℝ C₀(ℕ, ℝ))))
    (hΦ : ∀ Ψ : StrongDual ℝ (StrongDual ℝ C₀(ℕ, ℝ)), Tendsto (fun n ↦ Φ n Ψ) atTop (𝓝 0)) :
    TendstoUniformlyOn
      (fun n (x : C₀(ℕ, ℝ)) ↦ Φ n (NormedSpace.inclusionInDoubleDual ℝ C₀(ℕ, ℝ) x))
      (fun _ ↦ 0) atTop (Metric.closedBall (0 : C₀(ℕ, ℝ)) 1) := by
  let e₁ : StrongDual ℝ C₀(ℕ, ℝ) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
    (dualEquiv ℝ ℕ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let e₂ : lp (fun _ : ℕ ↦ ℝ) ∞ →L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
    (lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top).toContinuousLinearEquiv.toContinuousLinearMap
  let B : lp (fun _ : ℕ ↦ ℝ) ∞ →L[ℝ] StrongDual ℝ (StrongDual ℝ C₀(ℕ, ℝ)) :=
    (ContinuousLinearMap.precomp ℝ e₁).comp e₂
  have hB (x : C₀(ℕ, ℝ)) : B (toLpInfty ℝ x) = NormedSpace.inclusionInDoubleDual ℝ C₀(ℕ, ℝ) x := by
    ext Λ
    change lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top (toLpInfty ℝ x) ((dualEquiv ℝ ℕ).symm Λ) = Λ x
    rw [lp.dualEquiv_apply]
    have hsum : ∑' i : ℕ, toLpInfty ℝ x i * (dualEquiv ℝ ℕ).symm Λ i =
        ∑' i : ℕ, Λ (single i 1) * x i := by
      refine tsum_congr fun i ↦ ?_
      rw [toLpInfty_apply, dualEquiv_symm_apply, mul_comm]
    rw [hsum]
    exact (hasSum_apply_single_one_mul Λ x).tsum_eq
  have hunif := tendsto_uniform_toLpInfty_closedBall_of_weakStar_tendsto_zero
    (fun n ↦ (Φ n).comp B) (fun y ↦ hΦ (B y))
  simpa only [ContinuousLinearMap.comp_apply, hB] using hunif

/-- The coordinate evaluations `evalCLM ℝ n` on `C₀(ℕ, ℝ)` converge weak-$*$ to `0`, yet fail to
converge uniformly on `Metric.closedBall (0 : C₀(ℕ, ℝ)) 1` since `‖evalCLM ℝ n (single n 1)‖ = 1`.
-/
theorem not_tendsto_uniform_closedBall_evalCLM :
    (∀ x : C₀(ℕ, ℝ), Tendsto (fun n ↦ evalCLM ℝ n x) atTop (𝓝 0)) ∧
      ¬ TendstoUniformlyOn (fun n (x : C₀(ℕ, ℝ)) ↦ evalCLM ℝ n x) (fun _ ↦ 0)
        atTop (Metric.closedBall (0 : C₀(ℕ, ℝ)) 1) := by
  refine ⟨fun x ↦ ?_, fun hunif ↦ ?_⟩
  · simpa only [evalCLM_apply, ← Nat.cofinite_eq_atTop] using x.tendsto_cofinite
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      ((Metric.tendstoUniformlyOn_iff.1 hunif) (1 / 2) (by norm_num))
    have hmem : single N (1 : ℝ) ∈ Metric.closedBall (0 : C₀(ℕ, ℝ)) 1 := by
      simp [norm_single]
    have hnorm : ‖evalCLM ℝ N (single N (1 : ℝ))‖ = 1 := by
      simp [evalCLM_apply, single_apply]
    have hlt := hN N le_rfl (single N (1 : ℝ)) hmem
    rw [Real.dist_eq, zero_sub, abs_neg, ← Real.norm_eq_abs, hnorm] at hlt
    norm_num at hlt

/-- The image `toLpInfty ℝ '' Metric.closedBall (0 : C₀(ℕ, ℝ)) 1` of the closed unit ball of
`c₀` does not have weakly compact closure in `lp (fun _ : ℕ ↦ ℝ) ∞`. -/
theorem not_isCompact_closure_toWeakSpace_toLpInfty_closedBall :
    ¬ IsCompact (closure (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) ''
      (toLpInfty ℝ '' Metric.closedBall (0 : C₀(ℕ, ℝ)) 1))) := by
  intro hcpt
  let s : ℕ → C₀(ℕ, ℝ) := fun n ↦ ∑ k ∈ Finset.range n, single k (1 : ℝ)
  have hs_mem (n : ℕ) : toLpInfty ℝ (s n) ∈ toLpInfty ℝ '' Metric.closedBall (0 : C₀(ℕ, ℝ)) 1 := by
    refine ⟨s n, mem_closedBall_zero_iff.2 ?_, rfl⟩
    refine (norm_le zero_le_one).2 fun j ↦ ?_
    dsimp [s]
    rw [sum_single_apply]
    split_ifs <;> norm_num
  obtain ⟨y, σ, hσ, hlim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcpt hs_mem
  have hy_one (i : ℕ) : y i = 1 := by
    have hcoord := ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hlim)
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) ∞ i))
    have hev : ∀ᶠ k in atTop, (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) ∞ i) (toLpInfty ℝ (s (σ k))) = 1 := by
      filter_upwards [eventually_ge_atTop (i + 1)] with k hk
      have hiσ : i < σ k := lt_of_lt_of_le hk (hσ.id_le k)
      simp [s, lp.evalCLM_apply, toLpInfty_apply, hiσ]
    exact tendsto_nhds_unique hcoord (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hy_eq : y = (SequenceSpace.cConstOne ℝ).val := by
    ext i
    rw [hy_one i, SequenceSpace.cConstOne_apply]
  obtain ⟨Λ, hΛ_ext, -⟩ :=
    exists_extension_norm_eq (SequenceSpace.ConvergentSeq ℝ) (SequenceSpace.cLimCLM ℝ)
  have hΛ_lim := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hlim) Λ
  have hΛ_zero (k : ℕ) : Λ (toLpInfty ℝ (s (σ k))) = 0 := by
    have hcoe : toLpInfty ℝ (s (σ k)) =
        (SequenceSpace.c0ToConvergentSeqLI ℝ (s (σ k)) : lp (fun _ : ℕ ↦ ℝ) ∞) := by
      ext j; simp
    rw [hcoe, hΛ_ext, SequenceSpace.cLimCLM_c0ToConvergentSeqLI]
  have hΛ_one : Λ y = 1 := by
    rw [hy_eq, hΛ_ext, SequenceSpace.cLimCLM_cConstOne]
  rw [hΛ_one] at hΛ_lim
  simp_rw [hΛ_zero] at hΛ_lim
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hΛ_lim)

end ZeroAtInftyContinuousMap

end PaperLib

end
