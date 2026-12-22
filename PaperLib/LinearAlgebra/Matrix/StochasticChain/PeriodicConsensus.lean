module

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.LinearAlgebra.Matrix.DobrushinSpan
public import PaperLib.LinearAlgebra.Matrix.StochasticChain.Ergodic

import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Periodic Strong Connectivity Consensus and Perturbed Stochastic Chains

Scrambling-column contraction, Blondel–Hendrickx–Olshevsky–Tsitsiklis (2005) periodic strong
connectivity consensus, quantitative span stability under additive perturbations, and concrete
periodic and vanishing-off-diagonal witnesses:

1. **Chatterjee–Seneta scrambling-column ergodicity**:
   Dobrushin coefficient bound `PaperLib.Matrix.dobrushinCoeff_le_one_sub_of_forall_col_ge`,
   scrambling-column span contraction
   `PaperLib.Matrix.spanSeminorm_mulVec_le_one_sub_of_forall_col_ge`, row-stochastic span
   nonexpansiveness `PaperLib.Matrix.spanSeminorm_mulVec_le_of_mem_rowStochastic` and
   backward-product antitonicity `PaperLib.Matrix.spanSeminorm_backwardProd_mulVec_antitone`, the
   span-seminorm ergodicity characterization
   `PaperLib.Matrix.isErgodicChain_iff_forall_tendsto_spanSeminorm`, and the uniform block-column
   ergodicity criterion `PaperLib.Matrix.isErgodicChain_of_forall_exists_col_ge`.
2. **Window strong connectivity & Blondel–Hendrickx–Olshevsky–Tsitsiklis (2005) consensus**:
   sliding-window strong connectivity predicate `PaperLib.Matrix.IsWindowStronglyConnected`,
   exponential entrywise lower bound `y ^ ((Fintype.card ι - 1) * K)` over `Fintype.card ι - 1`
   windows (`PaperLib.Matrix.backwardProd_entry_ge_of_isWindowStronglyConnected`), ergodicity of
   window strongly connected chains with uniform positive diagonal and nonzero entries
   (`PaperLib.Matrix.isErgodicChain_of_isWindowStronglyConnected`), and asymptotic state consensus
   (`PaperLib.Matrix.tendsto_consensus_of_isWindowStronglyConnected`).
3. **Perturbed row-stochastic consensus & quantitative span stability**:
   for $x(t + 1) = Q(t) x(t) + u(t)$, explicit uniform span bound under bounded perturbations
   (`PaperLib.Matrix.spanSeminorm_le_of_mulVec_add_bound`), asymptotic consensus of
   `spanSeminorm (x t)` under vanishing perturbations
   (`PaperLib.Matrix.tendsto_spanSeminorm_zero_of_mulVec_add`), and coordinate convergence to
   $S / \sum_j N_j$ when a strictly positive weighted sum converges
   (`PaperLib.Matrix.tendsto_coord_of_mulVec_add_of_weighted_sum`).
4. **Concrete witnesses & sharpness counterexamples**:
   explicit `Fin 3` `2`-periodic non-symmetric chain `PaperLib.Matrix.periodicAsymmetricFinThree`
   witnessing `IsWindowStronglyConnected` (`K = 2`) and `IsErgodicChain` (while failing `K = 1`
   and symmetry), and `Fin 2` vanishing-off-diagonal chain
   `PaperLib.Matrix.vanishingOffDiagFinTwo` witnessing failure of consensus and ergodicity when
   uniform off-diagonal positivity is omitted.

## Main declarations

* `PaperLib.Matrix.dobrushinCoeff_le_one_sub_of_forall_col_ge`,
  `PaperLib.Matrix.spanSeminorm_mulVec_le_one_sub_of_forall_col_ge`,
  `PaperLib.Matrix.spanSeminorm_mulVec_le_of_mem_rowStochastic`,
  `PaperLib.Matrix.spanSeminorm_backwardProd_mulVec_antitone`,
  `PaperLib.Matrix.isErgodicChain_iff_forall_tendsto_spanSeminorm`,
  `PaperLib.Matrix.isErgodicChain_of_forall_exists_col_ge`.
* `PaperLib.Matrix.IsWindowStronglyConnected`, `PaperLib.Matrix.isWindowStronglyConnected_def`,
  `PaperLib.Matrix.isWindowStronglyConnected_iff`,
  `PaperLib.Matrix.IsWindowStronglyConnected.one_le`,
  `PaperLib.Matrix.IsWindowStronglyConnected.isStronglyConnected`,
  `PaperLib.Matrix.IsWindowStronglyConnected.mono`,
  `PaperLib.Matrix.IsWindowStronglyConnected.mono_support`,
  `PaperLib.Matrix.IsWindowStronglyConnected.exists_pos_mem_notMem`.
* `PaperLib.Matrix.backwardProd_entry_ge_of_isWindowStronglyConnected`,
  `PaperLib.Matrix.isErgodicChain_of_isWindowStronglyConnected`,
  `PaperLib.Matrix.tendsto_consensus_of_isWindowStronglyConnected`.
* `PaperLib.Matrix.spanSeminorm_le_of_mulVec_add_bound`,
  `PaperLib.Matrix.tendsto_spanSeminorm_zero_of_mulVec_add`,
  `PaperLib.Matrix.tendsto_coord_of_mulVec_add_of_weighted_sum`.
* `PaperLib.Matrix.periodicAsymmetricFinThree`, `PaperLib.Matrix.periodicAsymmetricFinThree_def`,
  `PaperLib.Matrix.periodicAsymmetricFinThree_apply`,
  `PaperLib.Matrix.periodicAsymmetricFinThree_periodic`,
  `PaperLib.Matrix.periodicAsymmetricFinThree_not_isSymm`,
  `PaperLib.Matrix.periodicAsymmetricFinThree_mem_rowStochastic`,
  `PaperLib.Matrix.isWindowStronglyConnected_periodicAsymmetricFinThree`,
  `PaperLib.Matrix.not_isWindowStronglyConnected_one_periodicAsymmetricFinThree`,
  `PaperLib.Matrix.isErgodicChain_periodicAsymmetricFinThree`,
  `PaperLib.Matrix.tendsto_consensus_periodicAsymmetricFinThree`.
* `PaperLib.Matrix.vanishingOffDiagFinTwo`, `PaperLib.Matrix.vanishingOffDiagFinTwo_def`,
  `PaperLib.Matrix.vanishingOffDiagFinTwo_apply`,
  `PaperLib.Matrix.vanishingOffDiagFinTwo_mem_rowStochastic`,
  `PaperLib.Matrix.vanishingOffDiagFinTwo_diag_ge`, `PaperLib.Matrix.vanishingOffDiagFinTwo_pos`,
  `PaperLib.Matrix.isWindowStronglyConnected_vanishingOffDiagFinTwo`,
  `PaperLib.Matrix.vanishingOffDiagFinTwo_trajectory_sub`,
  `PaperLib.Matrix.not_tendsto_consensus_vanishingOffDiagFinTwo`,
  `PaperLib.Matrix.not_isErgodicChain_vanishingOffDiagFinTwo`.

## References

* Brooks Butler, Ciyuan Zhang, Ian Walter, Nishant Nair, Raphael Stern, et al., *The Effect of
  Population Flow on Epidemic Spread: Analysis and Control*, arXiv:2104.07600 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Filter
open scoped _root_.Matrix Topology

namespace PaperLib.Matrix

open PaperLib _root_.Matrix

/-! ### 1. Chatterjee–Seneta scrambling-column ergodicity -/

section ScramblingColumn

/-- If every entry in column `ℓ` of a row-stochastic matrix `B` is at least `ε`, then its
Dobrushin ergodicity coefficient satisfies `dobrushinCoeff B ≤ 1 - ε`. -/
theorem dobrushinCoeff_le_one_sub_of_forall_col_ge {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {B : Matrix ι ι ℝ} (hB : B ∈ rowStochastic ℝ ι) {ε : ℝ}
    (ℓ : ι) (hcol : ∀ i, ε ≤ B i ℓ) :
    dobrushinCoeff B ≤ 1 - ε := by
  rw [dobrushinCoeff_def]
  refine sub_le_sub_left (Finset.le_inf' _ _ fun xy _ ↦ ?_) 1
  have hterm : ε ≤ min (B xy.1 ℓ) (B xy.2 ℓ) := le_min (hcol xy.1) (hcol xy.2)
  have hrest : 0 ≤ ∑ z ∈ Finset.univ.erase ℓ, min (B xy.1 z) (B xy.2 z) :=
    Finset.sum_nonneg fun z _ ↦
      le_min (nonneg_of_mem_rowStochastic hB) (nonneg_of_mem_rowStochastic hB)
  rw [← Finset.add_sum_erase Finset.univ (fun z ↦ min (B xy.1 z) (B xy.2 z)) (Finset.mem_univ ℓ)]
  linarith

/-- **Chatterjee–Seneta scrambling-column contraction**: if every entry in column `ℓ` of a
row-stochastic matrix `B` is at least `ε`, then
`spanSeminorm (B *ᵥ u) ≤ (1 - ε) * spanSeminorm u` for every `u : ι → ℝ`. -/
theorem spanSeminorm_mulVec_le_one_sub_of_forall_col_ge {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {B : Matrix ι ι ℝ} (hB : B ∈ rowStochastic ℝ ι) {ε : ℝ}
    (ℓ : ι) (hcol : ∀ i, ε ≤ B i ℓ) (u : ι → ℝ) :
    spanSeminorm (B *ᵥ u) ≤ (1 - ε) * spanSeminorm u :=
  (spanSeminorm_mulVec_le_dobrushinCoeff_mul hB u).trans
    (mul_le_mul_of_nonneg_right (dobrushinCoeff_le_one_sub_of_forall_col_ge hB ℓ hcol)
      (spanSeminorm_nonneg u))

/-- Every row-stochastic matrix is nonexpansive for `spanSeminorm`:
`spanSeminorm (M *ᵥ u) ≤ spanSeminorm u`. -/
theorem spanSeminorm_mulVec_le_of_mem_rowStochastic {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M ∈ rowStochastic ℝ ι) (u : ι → ℝ) :
    spanSeminorm (M *ᵥ u) ≤ spanSeminorm u :=
  (spanSeminorm_mulVec_le_dobrushinCoeff_mul hM u).trans
    (mul_le_of_le_one_left (spanSeminorm_nonneg u) (dobrushinCoeff_le_one hM))

/-- Along any row-stochastic chain `Q` and starting time `t₀`,
`t ↦ spanSeminorm (backwardProd Q t t₀ *ᵥ u)` is antitone on `ℕ`. -/
theorem spanSeminorm_backwardProd_mulVec_antitone {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {Q : ℕ → Matrix ι ι ℝ} (hQ : ∀ t, Q t ∈ rowStochastic ℝ ι)
    (t₀ : ℕ) (u : ι → ℝ) :
    Antitone fun t ↦ spanSeminorm (backwardProd Q t t₀ *ᵥ u) := by
  intro t₁ t₂ h₁₂
  dsimp only
  rcases le_total t₁ t₀ with ht₁ | ht₁
  · rw [backwardProd_of_le ht₁, one_mulVec]
    exact spanSeminorm_mulVec_le_of_mem_rowStochastic (backwardProd_mem_rowStochastic hQ t₂ t₀) u
  · rw [← backwardProd_mul_backwardProd ht₁ h₁₂, ← mulVec_mulVec]
    exact spanSeminorm_mulVec_le_of_mem_rowStochastic
      (backwardProd_mem_rowStochastic hQ t₂ t₁) (backwardProd Q t₁ t₀ *ᵥ u)

private lemma inf'_backwardProd_mulVec_le_succ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {Q : ℕ → Matrix ι ι ℝ} (hQ : ∀ t, Q t ∈ rowStochastic ℝ ι) {t₀ t : ℕ} (ht : t₀ ≤ t)
    (u : ι → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (backwardProd Q t t₀ *ᵥ u) ≤
      Finset.univ.inf' Finset.univ_nonempty (backwardProd Q (t + 1) t₀ *ᵥ u) := by
  refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
  rw [backwardProd_succ_left ht, ← mulVec_mulVec]
  calc
    Finset.univ.inf' Finset.univ_nonempty (backwardProd Q t t₀ *ᵥ u)
        = (∑ k : ι, Q t i k) *
            Finset.univ.inf' Finset.univ_nonempty (backwardProd Q t t₀ *ᵥ u) := by
          rw [sum_row_of_mem_rowStochastic (hQ t) i, one_mul]
    _ = ∑ k : ι, Q t i k *
          Finset.univ.inf' Finset.univ_nonempty (backwardProd Q t t₀ *ᵥ u) := Finset.sum_mul _ _ _
    _ ≤ ∑ k : ι, Q t i k * (backwardProd Q t t₀ *ᵥ u) k :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ k))
            (nonneg_of_mem_rowStochastic (hQ t))
    _ = (Q t *ᵥ (backwardProd Q t t₀ *ᵥ u)) i := rfl

private lemma sup'_backwardProd_mulVec_succ_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {Q : ℕ → Matrix ι ι ℝ} (hQ : ∀ t, Q t ∈ rowStochastic ℝ ι) {t₀ t : ℕ} (ht : t₀ ≤ t)
    (u : ι → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (backwardProd Q (t + 1) t₀ *ᵥ u) ≤
      Finset.univ.sup' Finset.univ_nonempty (backwardProd Q t t₀ *ᵥ u) := by
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  rw [backwardProd_succ_left ht, ← mulVec_mulVec]
  calc
    (Q t *ᵥ (backwardProd Q t t₀ *ᵥ u)) i
        = ∑ k : ι, Q t i k * (backwardProd Q t t₀ *ᵥ u) k := rfl
    _ ≤ ∑ k : ι, Q t i k *
          Finset.univ.sup' Finset.univ_nonempty (backwardProd Q t t₀ *ᵥ u) :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' _ (Finset.mem_univ k))
            (nonneg_of_mem_rowStochastic (hQ t))
    _ = (∑ k : ι, Q t i k) *
          Finset.univ.sup' Finset.univ_nonempty (backwardProd Q t t₀ *ᵥ u) :=
        (Finset.sum_mul _ _ _).symm
    _ = Finset.univ.sup' Finset.univ_nonempty (backwardProd Q t t₀ *ᵥ u) := by
        rw [sum_row_of_mem_rowStochastic (hQ t) i, one_mul]

private lemma tendsto_finset_sum_sc {α : Type*} (s : Finset α) {f : ℕ → α → ℝ} {b : α → ℝ}
    (hf : ∀ a ∈ s, Tendsto (fun t ↦ f t a) atTop (𝓝 (b a))) :
    Tendsto (fun t ↦ ∑ a ∈ s, f t a) atTop (𝓝 (∑ a ∈ s, b a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hx_lim : Tendsto (fun t ↦ f t x) atTop (𝓝 (b x)) := hf x (Finset.mem_insert_self x s)
    have hs_lim : Tendsto (fun t ↦ ∑ a ∈ s, f t a) atTop (𝓝 (∑ a ∈ s, b a)) :=
      ih fun a ha ↦ hf a (Finset.mem_insert_of_mem ha)
    simpa only [Finset.sum_insert hx] using hx_lim.add hs_lim

private lemma continuous_finset_sum_sc {X α : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun x ↦ ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous fun x ↦ ∑ b ∈ s, f b x :=
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

private lemma continuous_mulVec_const_sc {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    Continuous fun M : Matrix ι ι ℝ ↦ M *ᵥ u := by
  refine continuous_pi fun i ↦ continuous_finset_sum_sc Finset.univ fun j _ ↦ ?_
  have h1 : Continuous fun row : ι → ℝ ↦ row j := continuous_apply j
  have h2 : Continuous fun M : Matrix ι ι ℝ ↦ M i := continuous_apply i
  exact (h1.comp h2).mul continuous_const

/-- **Chatterjee–Seneta span-seminorm criterion**: a row-stochastic chain `Q` on a nonempty finite
state space is ergodic if and only if `spanSeminorm (backwardProd Q t t₀ *ᵥ u) → 0` as `t → ∞`
for every `t₀ : ℕ` and `u : ι → ℝ`. -/
theorem isErgodicChain_iff_forall_tendsto_spanSeminorm {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {Q : ℕ → Matrix ι ι ℝ} (hQ : ∀ t, Q t ∈ rowStochastic ℝ ι) :
    IsErgodicChain Q ↔
      ∀ t₀ : ℕ, ∀ u : ι → ℝ,
        Tendsto (fun t ↦ spanSeminorm (backwardProd Q t t₀ *ᵥ u)) atTop (𝓝 0) := by
  constructor
  · intro hErg t₀ u
    have hlim : Tendsto (fun t ↦ backwardProd Q t t₀ *ᵥ u) atTop
        (𝓝 (vecMulVec 1 (hErg.limitVec t₀) *ᵥ u)) :=
      ((continuous_mulVec_const_sc u).tendsto _).comp (hErg.tendsto_backwardProd t₀)
    have hconst : vecMulVec 1 (hErg.limitVec t₀) *ᵥ u =
        Function.const ι (∑ j : ι, hErg.limitVec t₀ j * u j) := by
      ext i
      simp [mulVec, dotProduct, vecMulVec_apply]
    have hsp : Tendsto (fun t ↦ spanSeminorm (backwardProd Q t t₀ *ᵥ u)) atTop
        (𝓝 (spanSeminorm (vecMulVec 1 (hErg.limitVec t₀) *ᵥ u))) :=
      continuous_spanSeminorm.continuousAt.tendsto.comp hlim
    rwa [hconst, spanSeminorm_const] at hsp
  · intro hsp
    refine ⟨hQ, fun t₀ ↦ ?_⟩
    let m : ℕ → ι → ℝ := fun t j ↦
      Finset.univ.inf' Finset.univ_nonempty (backwardProd Q t t₀ *ᵥ Pi.single j 1)
    let L : ℕ → ι → ℝ := fun t j ↦
      Finset.univ.sup' Finset.univ_nonempty (backwardProd Q t t₀ *ᵥ Pi.single j 1)
    have hm_mono : ∀ j : ι, Monotone fun k ↦ m (k + t₀) j := fun j ↦
      monotone_nat_of_le_succ fun k ↦ by
        rw [Nat.add_right_comm]
        exact inf'_backwardProd_mulVec_le_succ hQ (Nat.le_add_left t₀ k) (Pi.single j 1)
    have hL_anti : ∀ j : ι, Antitone fun k ↦ L (k + t₀) j := fun j ↦
      antitone_nat_of_succ_le fun k ↦ by
        rw [Nat.add_right_comm]
        exact sup'_backwardProd_mulVec_succ_le hQ (Nat.le_add_left t₀ k) (Pi.single j 1)
    have hm_bdd : ∀ j : ι, BddAbove (Set.range fun k ↦ m (k + t₀) j) := fun j ↦ by
      refine ⟨L t₀ j, Set.forall_mem_range.mpr fun k ↦ ?_⟩
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have hle1 : m (k + t₀) j ≤ (backwardProd Q (k + t₀) t₀ *ᵥ Pi.single j 1) i₀ :=
        Finset.inf'_le _ (Finset.mem_univ i₀)
      have hle2 : (backwardProd Q (k + t₀) t₀ *ᵥ Pi.single j 1) i₀ ≤ L (k + t₀) j :=
        Finset.le_sup' _ (Finset.mem_univ i₀)
      have hle3 : L (k + t₀) j ≤ L (0 + t₀) j := hL_anti j (Nat.zero_le k)
      rw [Nat.zero_add] at hle3
      exact hle1.trans (hle2.trans hle3)
    let ψ : ι → ℝ := fun j ↦ ⨆ k : ℕ, m (k + t₀) j
    have hm_lim : ∀ j : ι, Tendsto (fun t ↦ m t j) atTop (𝓝 (ψ j)) := fun j ↦
      (tendsto_add_atTop_iff_nat t₀).mp (tendsto_atTop_ciSup (hm_mono j) (hm_bdd j))
    have hentry : ∀ i j : ι,
        Tendsto (fun t ↦ backwardProd Q t t₀ i j) atTop (𝓝 (ψ j)) := fun i j ↦ by
      have hsub0 : Tendsto (fun t ↦ backwardProd Q t t₀ i j - m t j) atTop (𝓝 0) := by
        refine squeeze_zero (fun t ↦ ?_) (fun t ↦ ?_) (hsp t₀ (Pi.single j 1))
        · have hid : (backwardProd Q t t₀ *ᵥ Pi.single j (1 : ℝ)) i = backwardProd Q t t₀ i j := by
            simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [sub_nonneg, ← hid]
          exact Finset.inf'_le (backwardProd Q t t₀ *ᵥ Pi.single j 1) (Finset.mem_univ i)
        · have hle : (backwardProd Q t t₀ *ᵥ Pi.single j 1) i ≤ L t j :=
            Finset.le_sup' _ (Finset.mem_univ i)
          have hsub : L t j - m t j = spanSeminorm (backwardProd Q t t₀ *ᵥ Pi.single j 1) :=
            (spanSeminorm_def _).symm
          have hid : (backwardProd Q t t₀ *ᵥ Pi.single j (1 : ℝ)) i = backwardProd Q t t₀ i j := by
            simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          linarith
      simpa using hsub0.add (hm_lim j)
    refine ⟨ψ, _root_.ProbabilityTheory.isProbDist_iff.mpr ⟨fun j ↦ ?_, ?_⟩, ?_⟩
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact ge_of_tendsto (hentry i₀ j)
        (Eventually.of_forall fun t ↦ backwardProd_nonneg
          (fun s _ _ ↦ nonneg_of_mem_rowStochastic (hQ s)) t t₀ i₀ j)
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      have hsum : Tendsto (fun t ↦ ∑ j : ι, backwardProd Q t t₀ i₀ j) atTop
          (𝓝 (∑ j : ι, ψ j)) :=
        tendsto_finset_sum_sc Finset.univ fun j _ ↦ hentry i₀ j
      have hconst1 : (fun t ↦ ∑ j : ι, backwardProd Q t t₀ i₀ j) = fun _ ↦ 1 :=
        funext fun t ↦ sum_row_backwardProd_of_mem_rowStochastic hQ t t₀ i₀
      rw [hconst1] at hsum
      exact tendsto_nhds_unique hsum tendsto_const_nhds
    · refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
      simpa [vecMulVec_apply] using hentry i j

/-- **Chatterjee–Seneta scrambling-column ergodicity theorem**: if `Q` is a row-stochastic chain
and there exist `K ≥ 1` and `ε > 0` such that every `K`-step backward product
`backwardProd Q (t + K) t` has a column whose entries are all at least `ε`, then `Q` is ergodic. -/
theorem isErgodicChain_of_forall_exists_col_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : ℕ → Matrix ι ι ℝ} (hQ : ∀ t, Q t ∈ rowStochastic ℝ ι) {K : ℕ} (hK : 1 ≤ K)
    {ε : ℝ} (hε : 0 < ε) (hcol : ∀ t : ℕ, ∃ ℓ : ι, ∀ i : ι, ε ≤ backwardProd Q (t + K) t i ℓ) :
    IsErgodicChain Q := by
  obtain ⟨ℓ₀, hℓ₀⟩ := hcol 0
  have : Nonempty ι := ⟨ℓ₀⟩
  have hε1 : ε ≤ 1 := by
    have hle := hℓ₀ ℓ₀
    have hsum : backwardProd Q (0 + K) 0 ℓ₀ ℓ₀ ≤ ∑ j : ι, backwardProd Q (0 + K) 0 ℓ₀ j :=
      Finset.single_le_sum (f := fun j ↦ backwardProd Q (0 + K) 0 ℓ₀ j)
        (fun j _ ↦ backwardProd_nonneg
          (fun s _ _ ↦ nonneg_of_mem_rowStochastic (hQ s)) (0 + K) 0 ℓ₀ j)
        (Finset.mem_univ ℓ₀)
    rw [sum_row_backwardProd_of_mem_rowStochastic hQ (0 + K) 0 ℓ₀] at hsum
    exact hle.trans hsum
  have h1ε_nn : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have h1ε_lt : 1 - ε < 1 := sub_lt_self 1 hε
  refine (isErgodicChain_iff_forall_tendsto_spanSeminorm hQ).mpr fun t₀ u ↦ ?_
  have hblock : ∀ m : ℕ,
      spanSeminorm (backwardProd Q (t₀ + m * K) t₀ *ᵥ u) ≤ (1 - ε) ^ m * spanSeminorm u := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨ℓ, hℓ⟩ := hcol (t₀ + m * K)
      have hmul : t₀ + (m + 1) * K = (t₀ + m * K) + K := by ring
      rw [hmul, ← backwardProd_mul_backwardProd (Nat.le_add_right t₀ (m * K))
        (Nat.le_add_right (t₀ + m * K) K), ← mulVec_mulVec]
      have hstep := spanSeminorm_mulVec_le_one_sub_of_forall_col_ge
        (backwardProd_mem_rowStochastic hQ (t₀ + m * K + K) (t₀ + m * K))
        ℓ hℓ (backwardProd Q (t₀ + m * K) t₀ *ᵥ u)
      calc
        spanSeminorm (backwardProd Q (t₀ + m * K + K) (t₀ + m * K) *ᵥ
            (backwardProd Q (t₀ + m * K) t₀ *ᵥ u))
            ≤ (1 - ε) * spanSeminorm (backwardProd Q (t₀ + m * K) t₀ *ᵥ u) := hstep
        _ ≤ (1 - ε) * ((1 - ε) ^ m * spanSeminorm u) :=
            mul_le_mul_of_nonneg_left ih h1ε_nn
        _ = (1 - ε) ^ (m + 1) * spanSeminorm u := by rw [pow_succ', mul_assoc]
  have hpow0 : Tendsto (fun t : ℕ ↦ (1 - ε) ^ ((t - t₀) / K) * spanSeminorm u) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℕ ↦ (t - t₀) / K) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨t₀ + b * K, fun t ht ↦
        (Nat.le_div_iff_mul_le hK).mpr (by omega)⟩
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one h1ε_nn h1ε_lt).comp hdiv
    simpa [Function.comp_def] using hp.mul_const (spanSeminorm u)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ spanSeminorm_nonneg _) ?_ hpow0
  filter_upwards [eventually_ge_atTop t₀] with t ht
  have hle_t : t₀ + ((t - t₀) / K) * K ≤ t := by
    have := Nat.div_mul_le_self (t - t₀) K
    omega
  exact (spanSeminorm_backwardProd_mulVec_antitone hQ t₀ u hle_t).trans (hblock ((t - t₀) / K))

end ScramblingColumn

/-! ### 2. Window strong connectivity and Blondel–Hendrickx–Olshevsky–Tsitsiklis (2005) consensus -/

section WindowStronglyConnected

/-- A matrix sequence `Q : ℕ → Matrix ι ι ℝ` is `K`-window strongly connected if `1 ≤ K` and for
every starting time `k : ℕ`, the directed graph of positive entries over `[k, k + K)` (with arc
`j → i` whenever `0 < Q t i j` for some `t ∈ [k, k + K)`) is strongly connected. -/
@[expose] def IsWindowStronglyConnected {ι : Type*} (Q : ℕ → Matrix ι ι ℝ) (K : ℕ) : Prop :=
  1 ≤ K ∧
    ∀ k : ℕ,
      (Digraph.ofArcSet {(j, i) | ∃ t ∈ Finset.Ico k (k + K), 0 < Q t i j}).IsStronglyConnected

/-- Unfolding identity for `PaperLib.Matrix.IsWindowStronglyConnected`. -/
theorem isWindowStronglyConnected_def {ι : Type*} (Q : ℕ → Matrix ι ι ℝ) (K : ℕ) :
    IsWindowStronglyConnected Q K ↔
      1 ≤ K ∧
        ∀ k : ℕ,
          (Digraph.ofArcSet
            {(j, i) | ∃ t ∈ Finset.Ico k (k + K), 0 < Q t i j}).IsStronglyConnected :=
  Iff.rfl

/-- Characterization of `PaperLib.Matrix.IsWindowStronglyConnected`. -/
@[grind =]
theorem isWindowStronglyConnected_iff {ι : Type*} {Q : ℕ → Matrix ι ι ℝ} {K : ℕ} :
    IsWindowStronglyConnected Q K ↔
      1 ≤ K ∧
        ∀ k : ℕ,
          (Digraph.ofArcSet
            {(j, i) | ∃ t ∈ Finset.Ico k (k + K), 0 < Q t i j}).IsStronglyConnected :=
  Iff.rfl

/-- Window strong connectivity implies `1 ≤ K`. -/
theorem IsWindowStronglyConnected.one_le {ι : Type*} {Q : ℕ → Matrix ι ι ℝ} {K : ℕ}
    (h : IsWindowStronglyConnected Q K) : 1 ≤ K :=
  h.1

/-- For every `k : ℕ`, the `K`-window positivity digraph of a window strongly connected chain is
strongly connected. -/
theorem IsWindowStronglyConnected.isStronglyConnected {ι : Type*} {Q : ℕ → Matrix ι ι ℝ} {K : ℕ}
    (h : IsWindowStronglyConnected Q K) (k : ℕ) :
    (Digraph.ofArcSet {(j, i) | ∃ t ∈ Finset.Ico k (k + K), 0 < Q t i j}).IsStronglyConnected :=
  h.2 k

/-- Enlarging the window length `K₁ ≤ K₂` preserves window strong connectivity. -/
theorem IsWindowStronglyConnected.mono {ι : Type*} {Q : ℕ → Matrix ι ι ℝ} {K₁ K₂ : ℕ}
    (h : IsWindowStronglyConnected Q K₁) (hK : K₁ ≤ K₂) :
    IsWindowStronglyConnected Q K₂ := by
  refine ⟨h.one_le.trans hK, fun k ↦ (h.isStronglyConnected k).mono fun u v huv ↦ ?_⟩
  rw [Digraph.ofArcSet_adj] at huv ⊢
  obtain ⟨t, ht, hpos⟩ := huv
  exact ⟨t, Finset.Ico_subset_Ico_right (Nat.add_le_add_left hK k) ht, hpos⟩

/-- Increasing the support of `Q₁` (`0 < Q₁ t i j → 0 < Q₂ t i j`) preserves window strong
connectivity. -/
theorem IsWindowStronglyConnected.mono_support {ι : Type*} {Q₁ Q₂ : ℕ → Matrix ι ι ℝ} {K : ℕ}
    (h : IsWindowStronglyConnected Q₁ K) (hQ : ∀ t i j, 0 < Q₁ t i j → 0 < Q₂ t i j) :
    IsWindowStronglyConnected Q₂ K := by
  refine ⟨h.one_le, fun k ↦ (h.isStronglyConnected k).mono fun u v huv ↦ ?_⟩
  rw [Digraph.ofArcSet_adj] at huv ⊢
  obtain ⟨t, ht, hpos⟩ := huv
  exact ⟨t, ht, hQ t v u hpos⟩

/-- **Directed cut expansion for window strong connectivity**: for every proper nonempty subset
`S : Set ι` and window start `k : ℕ`, there exist `j ∈ S`, `i ∉ S`, and `t ∈ [k, k + K)` with
`0 < Q t i j`. -/
theorem IsWindowStronglyConnected.exists_pos_mem_notMem {ι : Type*} {Q : ℕ → Matrix ι ι ℝ} {K : ℕ}
    (h : IsWindowStronglyConnected Q K) (k : ℕ) {S : Set ι} (hne : S.Nonempty)
    (hnu : S ≠ Set.univ) :
    ∃ j ∈ S, ∃ i ∉ S, ∃ t ∈ Finset.Ico k (k + K), 0 < Q t i j := by
  obtain ⟨j, hj, i, hi, hadj⟩ := (h.isStronglyConnected k).exists_adj_mem_notMem hne hnu
  rw [Digraph.ofArcSet_adj] at hadj
  exact ⟨j, hj, i, hi, hadj⟩

private lemma backwardProd_pow_mul_le_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : ℕ → Matrix ι ι ℝ} {y : ℝ} (hy_pos : 0 < y) (hQ_nonneg : ∀ t i j, 0 ≤ Q t i j)
    (hQ_diag : ∀ t i, y ≤ Q t i i) {s t₁ t₂ : ℕ} (hst : s ≤ t₁) (htt : t₁ ≤ t₂)
    (u v₀ : ι) {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ backwardProd Q t₁ s u v₀) :
    y ^ (t₂ - t₁) * c ≤ backwardProd Q t₂ s u v₀ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htt
  clear htt
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simpa using hc
  | succ d ih =>
    have hle : s ≤ t₁ + d := by omega
    rw [← Nat.add_assoc, backwardProd_succ_left hle, Matrix.mul_apply]
    have hsingle : Q (t₁ + d) u u * backwardProd Q (t₁ + d) s u v₀ ≤
        ∑ m : ι, Q (t₁ + d) u m * backwardProd Q (t₁ + d) s m v₀ :=
      Finset.single_le_sum
        (f := fun m ↦ Q (t₁ + d) u m * backwardProd Q (t₁ + d) s m v₀)
        (fun m _ ↦ mul_nonneg (hQ_nonneg _ _ _) (backwardProd_nonneg hQ_nonneg _ _ _ _))
        (Finset.mem_univ u)
    have hmul : y ^ (d + 1) * c ≤ Q (t₁ + d) u u * backwardProd Q (t₁ + d) s u v₀ := by
      rw [pow_succ', mul_assoc]
      exact mul_le_mul (hQ_diag _ _) ih (mul_nonneg (pow_nonneg hy_pos.le d) hc0)
        (hQ_nonneg _ _ _)
    exact hmul.trans hsingle

private lemma backwardProd_window_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : ℕ → Matrix ι ι ℝ} {y : ℝ} (hy_pos : 0 < y) (hQ_nonneg : ∀ t i j, 0 ≤ Q t i j)
    (hQ_diag : ∀ t i, y ≤ Q t i i) (hQ_pos : ∀ t i j, 0 < Q t i j → y ≤ Q t i j)
    (s m K : ℕ) (v₀ u v : ι)
    (hu : y ^ (m * K) ≤ backwardProd Q (s + m * K) s u v₀)
    (ht_mem : ∃ t ∈ Finset.Ico (s + m * K) (s + m * K + K), 0 < Q t v u) :
    y ^ ((m + 1) * K) ≤ backwardProd Q (s + (m + 1) * K) s v v₀ := by
  obtain ⟨t, ht, hpos⟩ := ht_mem
  rw [Finset.mem_Ico] at ht
  have hmul_k : (m + 1) * K = m * K + K := by ring
  have hu_t : y ^ (t - (s + m * K)) * y ^ (m * K) ≤ backwardProd Q t s u v₀ :=
    backwardProd_pow_mul_le_of_le hy_pos hQ_nonneg hQ_diag (Nat.le_add_right s (m * K)) ht.1 u v₀
      (pow_nonneg hy_pos.le _) hu
  have hv_succ : y * (y ^ (t - (s + m * K)) * y ^ (m * K)) ≤ backwardProd Q (t + 1) s v v₀ := by
    rw [backwardProd_succ_left (by omega), Matrix.mul_apply]
    have hsingle : Q t v u * backwardProd Q t s u v₀ ≤
        ∑ w : ι, Q t v w * backwardProd Q t s w v₀ :=
      Finset.single_le_sum
        (f := fun w ↦ Q t v w * backwardProd Q t s w v₀)
        (fun w _ ↦ mul_nonneg (hQ_nonneg _ _ _) (backwardProd_nonneg hQ_nonneg _ _ _ _))
        (Finset.mem_univ u)
    have hmul : y * (y ^ (t - (s + m * K)) * y ^ (m * K)) ≤
        Q t v u * backwardProd Q t s u v₀ :=
      mul_le_mul (hQ_pos t v u hpos) hu_t
        (mul_nonneg (pow_nonneg hy_pos.le _) (pow_nonneg hy_pos.le _)) (hQ_nonneg t v u)
    exact hmul.trans hsingle
  have hv_end :
      y ^ (s + (m + 1) * K - (t + 1)) * (y * (y ^ (t - (s + m * K)) * y ^ (m * K))) ≤
        backwardProd Q (s + (m + 1) * K) s v v₀ :=
    backwardProd_pow_mul_le_of_le hy_pos hQ_nonneg hQ_diag (by omega) (by omega) v v₀
      (mul_nonneg hy_pos.le (mul_nonneg (pow_nonneg hy_pos.le _) (pow_nonneg hy_pos.le _)))
      hv_succ
  have hexp :
      y ^ ((m + 1) * K) =
        y ^ (s + (m + 1) * K - (t + 1)) * (y * (y ^ (t - (s + m * K)) * y ^ (m * K))) := by
    have h1 : y * (y ^ (t - (s + m * K)) * y ^ (m * K)) =
        y ^ (1 + (t - (s + m * K)) + m * K) := by
      rw [pow_add, pow_add, pow_one, mul_assoc]
    rw [h1, ← pow_add]
    congr 1
    omega
  exact hexp ▸ hv_end

/-- **Blondel–Hendrickx–Olshevsky–Tsitsiklis (2005) multi-window positivity bound**: if `Q` is
`K`-window strongly connected with nonnegative entries, diagonal entries at least `y > 0`, and
every positive entry at least `y`, then after `(card ι - 1) * K` steps every entry of
`backwardProd Q (s + (card ι - 1) * K) s` is at least `y ^ ((card ι - 1) * K)`. -/
theorem backwardProd_entry_ge_of_isWindowStronglyConnected {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {Q : ℕ → Matrix ι ι ℝ} {K : ℕ} {y : ℝ} (hy_pos : 0 < y)
    (hQ_nonneg : ∀ t i j, 0 ≤ Q t i j) (hQ_diag : ∀ t i, y ≤ Q t i i)
    (hQ_pos : ∀ t i j, 0 < Q t i j → y ≤ Q t i j) (hconn : IsWindowStronglyConnected Q K)
    (s : ℕ) (v₀ i : ι) :
    y ^ ((Fintype.card ι - 1) * K) ≤ backwardProd Q (s + (Fintype.card ι - 1) * K) s i v₀ := by
  let F : ℕ → Finset ι := fun m ↦
    Finset.univ.filter fun v ↦ y ^ (m * K) ≤ backwardProd Q (s + m * K) s v v₀
  have hcard : ∀ m : ℕ, min (m + 1) (Fintype.card ι) ≤ (F m).card := by
    intro m
    induction m with
    | zero =>
      have hv₀ : v₀ ∈ F 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, by simp⟩
      have hpos : 1 ≤ (F 0).card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
      exact (min_le_left 1 (Fintype.card ι)).trans hpos
    | succ m ih =>
      have hsub : F m ⊆ F (m + 1) := by
        intro u hu
        rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ u, ?_⟩
        have hmul_k : (m + 1) * K = m * K + K := by ring
        have hle_end : s + m * K ≤ s + (m + 1) * K := by
          rw [hmul_k]
          omega
        have hstep := backwardProd_pow_mul_le_of_le hy_pos hQ_nonneg hQ_diag
          (Nat.le_add_right s (m * K)) hle_end u v₀ (pow_nonneg hy_pos.le _) hu.2
        have hsub_eq : s + (m + 1) * K - (s + m * K) = K := by omega
        rwa [hsub_eq, ← pow_add, add_comm K (m * K), ← hmul_k] at hstep
      by_cases huniv : F m = Finset.univ
      · have hfull : F (m + 1) = Finset.univ :=
          Finset.eq_univ_iff_forall.mpr fun v ↦ hsub (huniv ▸ Finset.mem_univ v)
        rw [hfull, Finset.card_univ]
        exact min_le_right (m + 2) (Fintype.card ι)
      · have hpos_m : 0 < (F m).card :=
          lt_of_lt_of_le (lt_min (Nat.succ_pos m) Fintype.card_pos) ih
        have hne : (F m : Set ι).Nonempty := Finset.coe_nonempty.mpr (Finset.card_pos.mp hpos_m)
        have hnu : (F m : Set ι) ≠ Set.univ := mt Finset.coe_eq_univ.mp huniv
        obtain ⟨u, hu, v, hv_not, ht_mem⟩ := hconn.exists_pos_mem_notMem (s + m * K) hne hnu
        rw [Finset.mem_coe, Finset.mem_filter] at hu
        rw [Finset.mem_coe] at hv_not
        have hv_in : v ∈ F (m + 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ v,
          backwardProd_window_step hy_pos hQ_nonneg hQ_diag hQ_pos s m K v₀ u v hu.2 ht_mem⟩
        have hlt : (F m).card < (F (m + 1)).card :=
          Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨v, hv_in, hv_not⟩)
        have hsucc_le : min (m + 1) (Fintype.card ι) + 1 ≤ (F (m + 1)).card :=
          Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt)
        have hmin : min (m + 2) (Fintype.card ι) ≤ min (m + 1) (Fintype.card ι) + 1 := by omega
        exact hmin.trans hsucc_le
  have hfin : F (Fintype.card ι - 1) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    have hle1 : (F (Fintype.card ι - 1)).card ≤ Fintype.card ι :=
      Finset.card_le_univ (F (Fintype.card ι - 1))
    have hle2 := hcard (Fintype.card ι - 1)
    have hpos_card : 1 ≤ Fintype.card ι := Fintype.card_pos
    have hmin : min (Fintype.card ι - 1 + 1) (Fintype.card ι) = Fintype.card ι := by omega
    omega
  have hi_mem : i ∈ F (Fintype.card ι - 1) := hfin ▸ Finset.mem_univ i
  exact (Finset.mem_filter.mp hi_mem).2

private lemma spanSeminorm_eq_zero_of_subsingleton {ι : Type*} [Fintype ι] [Nonempty ι]
    [Subsingleton ι] (v : ι → ℝ) :
    spanSeminorm v = 0 := by
  refine le_antisymm (spanSeminorm_le_iff.mpr fun a b ↦ ?_) (spanSeminorm_nonneg v)
  rw [Subsingleton.elim a b, sub_self]

private lemma diag_le_one_of_mem_rowStochastic {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M ∈ rowStochastic ℝ ι) {y : ℝ}
    (hdiag : ∀ i, y ≤ M i i) :
    y ≤ 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hsum : M i₀ i₀ ≤ ∑ j : ι, M i₀ j :=
    Finset.single_le_sum (f := fun j ↦ M i₀ j)
      (fun j _ ↦ nonneg_of_mem_rowStochastic hM) (Finset.mem_univ i₀)
  rw [sum_row_of_mem_rowStochastic hM i₀] at hsum
  exact (hdiag i₀).trans hsum

/-- **Blondel–Hendrickx–Olshevsky–Tsitsiklis (2005) ergodicity theorem**: every `K`-window
strongly connected row-stochastic chain with uniform positive diagonal entries `Q t i i ≥ y > 0`
and uniform positive lower bound `y` on nonzero entries is ergodic. -/
theorem isErgodicChain_of_isWindowStronglyConnected {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {Q : ℕ → Matrix ι ι ℝ} {K : ℕ} {y : ℝ} (hQ : ∀ t, Q t ∈ rowStochastic ℝ ι)
    (hy_pos : 0 < y) (hQ_diag : ∀ t i, y ≤ Q t i i)
    (hQ_pos : ∀ t i j, 0 < Q t i j → y ≤ Q t i j) (hconn : IsWindowStronglyConnected Q K) :
    IsErgodicChain Q := by
  by_cases hcard : Fintype.card ι = 1
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    refine (isErgodicChain_iff_forall_tendsto_spanSeminorm hQ).mpr fun t₀ u ↦ ?_
    simp [spanSeminorm_eq_zero_of_subsingleton]
  · have hcard_ge : 2 ≤ Fintype.card ι := by
      have := Fintype.card_pos (α := ι)
      omega
    have hK' : 1 ≤ (Fintype.card ι - 1) * K :=
      Nat.mul_pos (by omega) hconn.one_le
    obtain ⟨v₀⟩ := ‹Nonempty ι›
    refine isErgodicChain_of_forall_exists_col_ge hQ hK'
      (pow_pos hy_pos ((Fintype.card ι - 1) * K)) fun t ↦ ⟨v₀, fun i ↦ ?_⟩
    exact backwardProd_entry_ge_of_isWindowStronglyConnected hy_pos
      (fun s a b ↦ nonneg_of_mem_rowStochastic (hQ s) (i := a) (j := b))
      hQ_diag hQ_pos hconn t v₀ i

/-- **Blondel–Hendrickx–Olshevsky–Tsitsiklis (2005) consensus theorem**: under the hypotheses of
`PaperLib.Matrix.isErgodicChain_of_isWindowStronglyConnected`, every forward trajectory
`x (t + 1) = Q t *ᵥ x t` converges to a common consensus value `α : ℝ` across all coordinates. -/
theorem tendsto_consensus_of_isWindowStronglyConnected {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {Q : ℕ → Matrix ι ι ℝ} {K : ℕ} {y : ℝ} (hQ : ∀ t, Q t ∈ rowStochastic ℝ ι)
    (hy_pos : 0 < y) (hQ_diag : ∀ t i, y ≤ Q t i i)
    (hQ_pos : ∀ t i j, 0 < Q t i j → y ≤ Q t i j) (hconn : IsWindowStronglyConnected Q K)
    {x : ℕ → ι → ℝ} (hx : ∀ t, x (t + 1) = Q t *ᵥ x t) :
    ∃ α : ℝ, ∀ i : ι, Tendsto (fun t ↦ x t i) atTop (𝓝 α) := by
  have hErg := isErgodicChain_of_isWindowStronglyConnected hQ hy_pos hQ_diag hQ_pos hconn
  refine ⟨∑ j : ι, hErg.limitVec 0 j * x 0 j, fun i ↦ ?_⟩
  have heq : (fun t ↦ x t i) = fun t ↦ ∑ j : ι, backwardProd Q t 0 i j * x 0 j := by
    ext t
    rw [eq_backwardProd_mulVec_of_succ (fun s _ ↦ hx s) (Nat.zero_le t)]
    rfl
  rw [heq]
  exact tendsto_finset_sum_sc Finset.univ fun j _ ↦
    (hErg.tendsto_backwardProd_apply 0 i j).mul_const (x 0 j)

end WindowStronglyConnected

/-! ### 3. Perturbed row-stochastic consensus and quantitative span stability -/

section PerturbedConsensus

private lemma eq_backwardProd_mulVec_add_sum_of_mulVec_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : ℕ → Matrix ι ι ℝ} {x u : ℕ → ι → ℝ} (hx : ∀ t, x (t + 1) = Q t *ᵥ x t + u t)
    (t₀ m : ℕ) :
    x (t₀ + m) = backwardProd Q (t₀ + m) t₀ *ᵥ x t₀ +
      ∑ r ∈ Finset.range m, backwardProd Q (t₀ + m) (t₀ + r + 1) *ᵥ u (t₀ + r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, hx (t₀ + m), ih, mulVec_add, mulVec_mulVec,
      ← backwardProd_succ_left (Nat.le_add_right t₀ m), mulVec_sum, Finset.sum_range_succ,
      backwardProd_self, one_mulVec]
    have hsum :
        (∑ r ∈ Finset.range m,
          Q (t₀ + m) *ᵥ (backwardProd Q (t₀ + m) (t₀ + r + 1) *ᵥ u (t₀ + r))) =
        ∑ r ∈ Finset.range m,
          backwardProd Q (t₀ + m + 1) (t₀ + r + 1) *ᵥ u (t₀ + r) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [mulVec_mulVec, ← backwardProd_succ_left (by omega)]
    rw [hsum, add_assoc]

private lemma spanSeminorm_add_window_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {Q : ℕ → Matrix ι ι ℝ} (hQ : ∀ t, Q t ∈ rowStochastic ℝ ι) {x u : ℕ → ι → ℝ}
    (hx : ∀ t, x (t + 1) = Q t *ᵥ x t + u t) (t₀ m : ℕ) :
    spanSeminorm (x (t₀ + m)) ≤
      spanSeminorm (backwardProd Q (t₀ + m) t₀ *ᵥ x t₀) +
        ∑ r ∈ Finset.range m, 2 * ‖u (t₀ + r)‖ := by
  rw [eq_backwardProd_mulVec_add_sum_of_mulVec_add hx t₀ m]
  refine (spanSeminorm_add_le _ _).trans ?_
  gcongr
  refine (spanSeminorm_sum_le (Finset.range m) _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  exact (spanSeminorm_mulVec_le_of_mem_rowStochastic
    (backwardProd_mem_rowStochastic hQ (t₀ + m) (t₀ + r + 1)) (u (t₀ + r))).trans
    (spanSeminorm_le_two_mul_norm (u (t₀ + r)))

private lemma geom_sum_le_inv_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (q : ℕ) :
    ∑ j ∈ Finset.range q, ρ ^ j ≤ (1 - ρ)⁻¹ := by
  have hpos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hmul : (1 - ρ) * ∑ j ∈ Finset.range q, ρ ^ j = 1 - ρ ^ q := by
    rw [Finset.mul_sum]
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Finset.sum_range_succ, ih, pow_succ']
      ring
  have hle1 : (1 - ρ) * ∑ j ∈ Finset.range q, ρ ^ j ≤ 1 := by
    rw [hmul]
    exact sub_le_self 1 (pow_nonneg hρ0 q)
  simpa using (le_inv_mul_iff₀ hpos).mpr hle1

/-- **Quantitative uniform span stability under bounded perturbations**: if `Q` satisfies the
Blondel–Hendrickx–Olshevsky–Tsitsiklis hypotheses and `x (t + 1) = Q t *ᵥ x t + u t` with
`‖u t‖ ≤ δ` (`0 ≤ δ`) for all `t : ℕ`, then with `L = (Fintype.card ι - 1) * K`,
`spanSeminorm (x t) ≤ (1 - y ^ L) ^ (t / L) * spanSeminorm (x 0) + 2 * L * ((y ^ L)⁻¹ + 1) * δ`
for all `t : ℕ`. -/
theorem spanSeminorm_le_of_mulVec_add_bound {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {Q : ℕ → Matrix ι ι ℝ} {K : ℕ} {y : ℝ} (hQ : ∀ t, Q t ∈ rowStochastic ℝ ι)
    (hy_pos : 0 < y) (hQ_diag : ∀ t i, y ≤ Q t i i)
    (hQ_pos : ∀ t i j, 0 < Q t i j → y ≤ Q t i j) (hconn : IsWindowStronglyConnected Q K)
    {x u : ℕ → ι → ℝ} (hx : ∀ t, x (t + 1) = Q t *ᵥ x t + u t)
    {δ : ℝ} (hδ : 0 ≤ δ) (hu : ∀ t, ‖u t‖ ≤ δ) (t : ℕ) :
    spanSeminorm (x t) ≤
      (1 - y ^ ((Fintype.card ι - 1) * K)) ^ (t / ((Fintype.card ι - 1) * K)) *
        spanSeminorm (x 0) +
      2 * (((Fintype.card ι - 1) * K : ℕ) : ℝ) *
        ((y ^ ((Fintype.card ι - 1) * K))⁻¹ + 1) * δ := by
  by_cases hcard : Fintype.card ι = 1
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    simp [hcard, spanSeminorm_eq_zero_of_subsingleton]
  · have hy_le : y ≤ 1 := diag_le_one_of_mem_rowStochastic (hQ 0) (hQ_diag 0)
    have hcard_ge : 2 ≤ Fintype.card ι := by
      have := Fintype.card_pos (α := ι)
      omega
    set L : ℕ := (Fintype.card ι - 1) * K
    have hL_pos : 0 < L := Nat.mul_pos (by omega) hconn.one_le
    set ε : ℝ := y ^ L
    have hε_pos : 0 < ε := pow_pos hy_pos L
    have hε_le : ε ≤ 1 := pow_le_one₀ hy_pos.le hy_le
    set ρ : ℝ := 1 - ε
    have hρ0 : 0 ≤ ρ := sub_nonneg.mpr hε_le
    have hρ1 : ρ < 1 := sub_lt_self 1 hε_pos
    obtain ⟨v₀⟩ := ‹Nonempty ι›
    have hstep_block : ∀ q : ℕ,
        spanSeminorm (x ((q + 1) * L)) ≤ ρ * spanSeminorm (x (q * L)) + 2 * (L : ℝ) * δ := by
      intro q
      have hmul : (q + 1) * L = q * L + L := by ring
      rw [hmul]
      have hwin := spanSeminorm_add_window_le hQ hx (q * L) L
      have hcol : ∀ i : ι, ε ≤ backwardProd Q (q * L + L) (q * L) i v₀ := fun i ↦
        backwardProd_entry_ge_of_isWindowStronglyConnected hy_pos
          (fun s a b ↦ nonneg_of_mem_rowStochastic (hQ s) (i := a) (j := b))
          hQ_diag hQ_pos hconn (q * L) v₀ i
      have hsp1 : spanSeminorm (backwardProd Q (q * L + L) (q * L) *ᵥ x (q * L)) ≤
          ρ * spanSeminorm (x (q * L)) :=
        spanSeminorm_mulVec_le_one_sub_of_forall_col_ge
          (backwardProd_mem_rowStochastic hQ (q * L + L) (q * L)) v₀ hcol (x (q * L))
      have hsp2 : (∑ r ∈ Finset.range L, 2 * ‖u (q * L + r)‖) ≤ 2 * (L : ℝ) * δ := by
        calc
          (∑ r ∈ Finset.range L, 2 * ‖u (q * L + r)‖)
              ≤ ∑ _r ∈ Finset.range L, 2 * δ :=
                Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hu _) zero_le_two
          _ = 2 * (L : ℝ) * δ := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                ring
      exact hwin.trans (add_le_add hsp1 hsp2)
    have hblock_q : ∀ q : ℕ,
        spanSeminorm (x (q * L)) ≤
          ρ ^ q * spanSeminorm (x 0) + 2 * (L : ℝ) * δ * ∑ j ∈ Finset.range q, ρ ^ j := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        calc
          spanSeminorm (x ((q + 1) * L))
              ≤ ρ * spanSeminorm (x (q * L)) + 2 * (L : ℝ) * δ := hstep_block q
          _ ≤ ρ * (ρ ^ q * spanSeminorm (x 0) + 2 * (L : ℝ) * δ * ∑ j ∈ Finset.range q, ρ ^ j) +
                2 * (L : ℝ) * δ := by gcongr
          _ = ρ ^ (q + 1) * spanSeminorm (x 0) +
                2 * (L : ℝ) * δ * (∑ j ∈ Finset.range q, ρ ^ (j + 1) + 1) := by
              rw [mul_add, ← mul_assoc ρ, ← pow_succ',
                mul_left_comm ρ (2 * (L : ℝ) * δ), Finset.mul_sum]
              have hpow_shift :
                  (∑ j ∈ Finset.range q, ρ * ρ ^ j) = ∑ j ∈ Finset.range q, ρ ^ (j + 1) :=
                Finset.sum_congr rfl fun j _ ↦ (pow_succ' ρ j).symm
              rw [hpow_shift]
              ring
          _ = ρ ^ (q + 1) * spanSeminorm (x 0) +
                2 * (L : ℝ) * δ * ∑ j ∈ Finset.range (q + 1), ρ ^ j := by
              rw [Finset.sum_range_succ']
              simp
    set q : ℕ := t / L
    set r : ℕ := t % L
    have htr : t = q * L + r := (Nat.div_add_mod' t L).symm
    have hr_lt : r < L := Nat.mod_lt t hL_pos
    have hwin_r := spanSeminorm_add_window_le hQ hx (q * L) r
    have hsp_rem : spanSeminorm (backwardProd Q (q * L + r) (q * L) *ᵥ x (q * L)) ≤
        spanSeminorm (x (q * L)) :=
      spanSeminorm_mulVec_le_of_mem_rowStochastic
        (backwardProd_mem_rowStochastic hQ (q * L + r) (q * L)) (x (q * L))
    have hu_rem : (∑ j ∈ Finset.range r, 2 * ‖u (q * L + j)‖) ≤ 2 * (L : ℝ) * δ := by
      calc
        (∑ j ∈ Finset.range r, 2 * ‖u (q * L + j)‖)
            ≤ ∑ _j ∈ Finset.range r, 2 * δ :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hu _) zero_le_two
        _ = 2 * (r : ℝ) * δ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              ring
        _ ≤ 2 * (L : ℝ) * δ := by gcongr
    have hgeom : 2 * (L : ℝ) * δ * (∑ j ∈ Finset.range q, ρ ^ j) ≤ 2 * (L : ℝ) * ε⁻¹ * δ := by
      have hinv : (1 - ρ)⁻¹ = ε⁻¹ := by simp [ρ]
      have hg := geom_sum_le_inv_one_sub hρ0 hρ1 q
      rw [hinv] at hg
      calc
        2 * (L : ℝ) * δ * (∑ j ∈ Finset.range q, ρ ^ j)
            ≤ 2 * (L : ℝ) * δ * ε⁻¹ :=
              mul_le_mul_of_nonneg_left hg
                (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg L)) hδ)
        _ = 2 * (L : ℝ) * ε⁻¹ * δ := by ring
    rw [htr]
    calc
      spanSeminorm (x (q * L + r))
          ≤ spanSeminorm (backwardProd Q (q * L + r) (q * L) *ᵥ x (q * L)) +
              ∑ j ∈ Finset.range r, 2 * ‖u (q * L + j)‖ := hwin_r
      _ ≤ spanSeminorm (x (q * L)) + 2 * (L : ℝ) * δ := add_le_add hsp_rem hu_rem
      _ ≤ (ρ ^ q * spanSeminorm (x 0) + 2 * (L : ℝ) * δ * ∑ j ∈ Finset.range q, ρ ^ j) +
            2 * (L : ℝ) * δ := by gcongr; exact hblock_q q
      _ ≤ (ρ ^ q * spanSeminorm (x 0) + 2 * (L : ℝ) * ε⁻¹ * δ) + 2 * (L : ℝ) * δ := by gcongr
      _ = ρ ^ q * spanSeminorm (x 0) + 2 * (L : ℝ) * (ε⁻¹ + 1) * δ := by ring

/-- **Perturbed row-stochastic consensus of span**: if `Q` satisfies the
Blondel–Hendrickx–Olshevsky–Tsitsiklis hypotheses, `x (t + 1) = Q t *ᵥ x t + u t` for all `t`,
and `u t → 0` as `t → ∞`, then `spanSeminorm (x t) → 0` as `t → ∞`. -/
theorem tendsto_spanSeminorm_zero_of_mulVec_add {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {Q : ℕ → Matrix ι ι ℝ} {K : ℕ} {y : ℝ} (hQ : ∀ t, Q t ∈ rowStochastic ℝ ι)
    (hy_pos : 0 < y) (hQ_diag : ∀ t i, y ≤ Q t i i)
    (hQ_pos : ∀ t i j, 0 < Q t i j → y ≤ Q t i j) (hconn : IsWindowStronglyConnected Q K)
    {x u : ℕ → ι → ℝ} (hx : ∀ t, x (t + 1) = Q t *ᵥ x t + u t)
    (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun t ↦ spanSeminorm (x t)) atTop (𝓝 0) := by
  by_cases hcard : Fintype.card ι = 1
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    simp [spanSeminorm_eq_zero_of_subsingleton]
  · have hy_le : y ≤ 1 := diag_le_one_of_mem_rowStochastic (hQ 0) (hQ_diag 0)
    have hcard_ge : 2 ≤ Fintype.card ι := by
      have := Fintype.card_pos (α := ι)
      omega
    set L : ℕ := (Fintype.card ι - 1) * K
    have hL_pos : 0 < L := Nat.mul_pos (by omega) hconn.one_le
    set ε : ℝ := y ^ L
    have hε_pos : 0 < ε := pow_pos hy_pos L
    have hε_le : ε ≤ 1 := pow_le_one₀ hy_pos.le hy_le
    set ρ : ℝ := 1 - ε
    have hρ0 : 0 ≤ ρ := sub_nonneg.mpr hε_le
    have hρ1 : ρ < 1 := sub_lt_self 1 hε_pos
    set C : ℝ := 2 * (L : ℝ) * (ε⁻¹ + 1) + 1
    have hC_pos : 0 < C := by positivity
    rw [Metric.tendsto_atTop]
    intro η hη
    have hu_norm : Tendsto (fun t ↦ ‖u t‖) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mp hu
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hu_norm (η / (2 * C)) (by positivity)
    let Q' : ℕ → Matrix ι ι ℝ := fun s ↦ Q (T₀ + s)
    let x' : ℕ → ι → ℝ := fun s ↦ x (T₀ + s)
    let u' : ℕ → ι → ℝ := fun s ↦ u (T₀ + s)
    have hQ' : ∀ s, Q' s ∈ rowStochastic ℝ ι := fun s ↦ hQ (T₀ + s)
    have hQ'_diag : ∀ s i, y ≤ Q' s i i := fun s i ↦ hQ_diag (T₀ + s) i
    have hQ'_pos : ∀ s i j, 0 < Q' s i j → y ≤ Q' s i j := fun s i j h ↦ hQ_pos (T₀ + s) i j h
    have hconn' : IsWindowStronglyConnected Q' K := by
      refine ⟨hconn.one_le, fun k ↦ ?_⟩
      have heq : Digraph.ofArcSet {(j, i) | ∃ s ∈ Finset.Ico k (k + K), 0 < Q' s i j} =
          Digraph.ofArcSet {(j, i) | ∃ t ∈ Finset.Ico (T₀ + k) (T₀ + k + K), 0 < Q t i j} := by
        ext j i
        simp only [Digraph.ofArcSet_adj, Set.mem_ofPred_eq, Finset.mem_Ico]
        constructor
        · rintro ⟨s, hs, hpos⟩
          exact ⟨T₀ + s, ⟨by omega, by omega⟩, hpos⟩
        · rintro ⟨t, ht, hpos⟩
          refine ⟨t - T₀, ⟨by omega, by omega⟩, ?_⟩
          have hle : T₀ ≤ t := le_trans (Nat.le_add_right T₀ k) ht.1
          have hsub : T₀ + (t - T₀) = t := Nat.add_sub_of_le hle
          change 0 < Q (T₀ + (t - T₀)) i j
          rw [hsub]
          exact hpos
      rw [heq]
      exact hconn.isStronglyConnected (T₀ + k)
    have hx' : ∀ s, x' (s + 1) = Q' s *ᵥ x' s + u' s := fun s ↦ by
      change x (T₀ + (s + 1)) = Q (T₀ + s) *ᵥ x (T₀ + s) + u (T₀ + s)
      rw [← Nat.add_assoc, hx (T₀ + s)]
    have hu' : ∀ s, ‖u' s‖ ≤ η / (2 * C) := fun s ↦ by
      have hs := hT₀ (T₀ + s) (Nat.le_add_right T₀ s)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hs
      exact hs.le
    have hdiv_lim : Tendsto (fun s : ℕ ↦ ρ ^ (s / L) * spanSeminorm (x' 0)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun s : ℕ ↦ s / L) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b * L, fun s hs ↦ (Nat.le_div_iff_mul_le hL_pos).mpr hs⟩
      simpa [Function.comp_def] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp hdiv).mul_const (spanSeminorm (x' 0))
    obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp hdiv_lim (η / 2) (by positivity)
    refine ⟨T₀ + S₀, fun t ht ↦ ?_⟩
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans (Nat.le_add_right T₀ S₀) ht)
    have hs_ge : S₀ ≤ s := by omega
    have hbd : spanSeminorm (x (T₀ + s)) ≤
        ρ ^ (s / L) * spanSeminorm (x' 0) + 2 * (L : ℝ) * (ε⁻¹ + 1) * (η / (2 * C)) :=
      spanSeminorm_le_of_mulVec_add_bound hQ' hy_pos hQ'_diag hQ'_pos hconn' hx'
        (by positivity) hu' s
    have h1 : ρ ^ (s / L) * spanSeminorm (x' 0) < η / 2 := by
      have hdist := hS₀ s hs_ge
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (pow_nonneg hρ0 _) (spanSeminorm_nonneg _))] at hdist
      exact hdist
    have h2 : 2 * (L : ℝ) * (ε⁻¹ + 1) * (η / (2 * C)) < η / 2 := by
      have hltC : 2 * (L : ℝ) * (ε⁻¹ + 1) < C := by linarith
      calc
        2 * (L : ℝ) * (ε⁻¹ + 1) * (η / (2 * C))
            < C * (η / (2 * C)) := mul_lt_mul_of_pos_right hltC (by positivity)
        _ = η / 2 := by
            field_simp [hC_pos.ne']
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (spanSeminorm_nonneg _)]
    linarith [hbd.trans_lt (add_lt_add h1 h2)]

/-- **Weighted-sum coordinate convergence under vanishing perturbations**: if in addition to the
hypotheses of `PaperLib.Matrix.tendsto_spanSeminorm_zero_of_mulVec_add`, `N : ι → ℝ` has strictly
positive entries and `∑ i, N i * x t i → S` as `t → ∞`, then every coordinate `x t i` converges
to `S / ∑ j, N j`. -/
theorem tendsto_coord_of_mulVec_add_of_weighted_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {Q : ℕ → Matrix ι ι ℝ} {K : ℕ} {y : ℝ} (hQ : ∀ t, Q t ∈ rowStochastic ℝ ι)
    (hy_pos : 0 < y) (hQ_diag : ∀ t i, y ≤ Q t i i)
    (hQ_pos : ∀ t i j, 0 < Q t i j → y ≤ Q t i j) (hconn : IsWindowStronglyConnected Q K)
    {x u : ℕ → ι → ℝ} (hx : ∀ t, x (t + 1) = Q t *ᵥ x t + u t)
    (hu : Tendsto u atTop (𝓝 0)) {N : ι → ℝ} (hN : ∀ i, 0 < N i)
    {S : ℝ} (hS : Tendsto (fun t ↦ ∑ i, N i * x t i) atTop (𝓝 S)) (i : ι) :
    Tendsto (fun t ↦ x t i) atTop (𝓝 (S / ∑ j, N j)) := by
  set W : ℝ := ∑ j : ι, N j
  have hW_pos : 0 < W := Finset.sum_pos (fun j _ ↦ hN j) Finset.univ_nonempty
  have hsp : Tendsto (fun t ↦ spanSeminorm (x t)) atTop (𝓝 0) :=
    tendsto_spanSeminorm_zero_of_mulVec_add hQ hy_pos hQ_diag hQ_pos hconn hx hu
  have hdiff0 : Tendsto (fun t ↦ W * x t i - ∑ j, N j * x t j) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      (by simpa using hsp.const_mul W)
    have hid : W * x t i - ∑ j, N j * x t j = ∑ j, N j * (x t i - x t j) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (mul_sub (N j) (x t i) (x t j)).symm
    rw [hid, Real.norm_eq_abs]
    calc
      |∑ j, N j * (x t i - x t j)|
          ≤ ∑ j, |N j * (x t i - x t j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, N j * |x t i - x t j| :=
          Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_pos (hN j)]
      _ ≤ ∑ j, N j * spanSeminorm (x t) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (abs_sub_le_spanSeminorm (x t) i j) (hN j).le
      _ = W * spanSeminorm (x t) := (Finset.sum_mul Finset.univ N (spanSeminorm (x t))).symm
  have hWx : Tendsto (fun t ↦ W * x t i) atTop (𝓝 S) := by
    simpa using hdiff0.add hS
  have hx_lim : Tendsto (fun t ↦ W⁻¹ * (W * x t i)) atTop (𝓝 (W⁻¹ * S)) :=
    hWx.const_mul W⁻¹
  have hsimp : (fun t ↦ W⁻¹ * (W * x t i)) = fun t ↦ x t i := by
    ext t
    field_simp [hW_pos.ne']
  rw [hsimp, inv_mul_eq_div] at hx_lim
  exact hx_lim

end PerturbedConsensus

/-! ### 4. Concrete witnesses and sharpness counterexamples -/

section Witnesses

/-- Explicit `2`-periodic non-symmetric row-stochastic chain on `Fin 3`:
at even times `![![1/2, 1/2, 0], ![0, 1/2, 1/2], ![0, 0, 1]]` and at odd times
`![![1, 0, 0], ![1/2, 1/2, 0], ![0, 1/2, 1/2]]`. -/
@[expose] noncomputable def periodicAsymmetricFinThree (t : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if t % 2 = 0 then
    ![![1 / 2, 1 / 2, 0], ![0, 1 / 2, 1 / 2], ![0, 0, 1]]
  else
    ![![1, 0, 0], ![1 / 2, 1 / 2, 0], ![0, 1 / 2, 1 / 2]]

/-- Unfolding identity for `PaperLib.Matrix.periodicAsymmetricFinThree`. -/
theorem periodicAsymmetricFinThree_def (t : ℕ) :
    periodicAsymmetricFinThree t =
      if t % 2 = 0 then
        ![![1 / 2, 1 / 2, 0], ![0, 1 / 2, 1 / 2], ![0, 0, 1]]
      else
        ![![1, 0, 0], ![1 / 2, 1 / 2, 0], ![0, 1 / 2, 1 / 2]] := rfl

/-- Entry evaluation for `PaperLib.Matrix.periodicAsymmetricFinThree`. -/
@[simp, grind =]
theorem periodicAsymmetricFinThree_apply (t : ℕ) (i j : Fin 3) :
    periodicAsymmetricFinThree t i j =
      (if t % 2 = 0 then
        ![![1 / 2, 1 / 2, 0], ![0, 1 / 2, 1 / 2], ![0, 0, 1]]
      else
        ![![1, 0, 0], ![1 / 2, 1 / 2, 0], ![0, 1 / 2, 1 / 2]]) i j := rfl

/-- `periodicAsymmetricFinThree` has period `2`. -/
theorem periodicAsymmetricFinThree_periodic (t : ℕ) :
    periodicAsymmetricFinThree (t + 2) = periodicAsymmetricFinThree t := by
  ext i j
  simp [Nat.add_mod_right]

/-- `periodicAsymmetricFinThree t` is non-symmetric at every time step `t`. -/
theorem periodicAsymmetricFinThree_not_isSymm (t : ℕ) :
    ¬ (periodicAsymmetricFinThree t).IsSymm := by
  intro hsymm
  have h01 := congrFun₂ hsymm 0 1
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · simp [h] at h01
  · simp [h] at h01

/-- Every matrix `periodicAsymmetricFinThree t` is row-stochastic. -/
theorem periodicAsymmetricFinThree_mem_rowStochastic (t : ℕ) :
    periodicAsymmetricFinThree t ∈ rowStochastic ℝ (Fin 3) := by
  rw [mem_rowStochastic_iff_sum]
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [h]
    · fin_cases i
      · simp [h, Fin.sum_univ_three]; norm_num
      · simp [h, Fin.sum_univ_three]; norm_num
      · simp [h, Fin.sum_univ_three]
  · refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [h]
    · fin_cases i
      · simp [h, Fin.sum_univ_three]
      · simp [h, Fin.sum_univ_three]; norm_num
      · simp [h, Fin.sum_univ_three]; norm_num

/-- `periodicAsymmetricFinThree` is `2`-window strongly connected. -/
theorem isWindowStronglyConnected_periodicAsymmetricFinThree :
    IsWindowStronglyConnected periodicAsymmetricFinThree 2 := by
  refine ⟨by norm_num, fun k u v ↦ ?_⟩
  set D := Digraph.ofArcSet
    {(j, i) | ∃ t ∈ Finset.Ico k (k + 2), 0 < periodicAsymmetricFinThree t i j}
  have hk0 : k ∈ Finset.Ico k (k + 2) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hk1 : k + 1 ∈ Finset.Ico k (k + 2) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hadj_01 : D.Adj 0 1 := by
    rw [Digraph.ofArcSet_adj]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · exact ⟨k + 1, hk1, by simp [Nat.add_mod, h]⟩
    · exact ⟨k, hk0, by simp [h]⟩
  have hadj_12 : D.Adj 1 2 := by
    rw [Digraph.ofArcSet_adj]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · exact ⟨k + 1, hk1, by simp [Nat.add_mod, h]⟩
    · exact ⟨k, hk0, by simp [h]⟩
  have hadj_21 : D.Adj 2 1 := by
    rw [Digraph.ofArcSet_adj]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · exact ⟨k, hk0, by simp [h]⟩
    · exact ⟨k + 1, hk1, by simp [Nat.add_mod, h]⟩
  have hadj_10 : D.Adj 1 0 := by
    rw [Digraph.ofArcSet_adj]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · exact ⟨k, hk0, by simp [h]⟩
    · exact ⟨k + 1, hk1, by simp [Nat.add_mod, h]⟩
  fin_cases u <;> fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single hadj_01
  · exact (Relation.ReflTransGen.single hadj_01).tail hadj_12
  · exact Relation.ReflTransGen.single hadj_10
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single hadj_12
  · exact (Relation.ReflTransGen.single hadj_21).tail hadj_10
  · exact Relation.ReflTransGen.single hadj_21
  · exact Relation.ReflTransGen.refl

/-- `periodicAsymmetricFinThree` is not `1`-window strongly connected (no single step is strongly
connected). -/
theorem not_isWindowStronglyConnected_one_periodicAsymmetricFinThree :
    ¬ IsWindowStronglyConnected periodicAsymmetricFinThree 1 := by
  intro h
  have hreach := h.isStronglyConnected 0 0 2
  set D0 := Digraph.ofArcSet
    {(j, i) | ∃ t ∈ Finset.Ico 0 (0 + 1), 0 < periodicAsymmetricFinThree t i j}
  have hno : ∀ u : Fin 3, u ≠ 2 → ¬ D0.Adj u 2 := by
    intro u hu hadj
    rw [Digraph.ofArcSet_adj] at hadj
    obtain ⟨t, ht, hpos⟩ := hadj
    have ht0 : t = 0 := by
      rw [Finset.mem_Ico] at ht
      omega
    subst ht0
    fin_cases u
    · simp at hpos
    · simp at hpos
    · exact hu rfl
  have hstay : ∀ {a b : Fin 3}, Relation.ReflTransGen D0.Adj a b → b = 2 → a = 2 := by
    intro a b hab hb
    induction hab with
    | refl => exact hb
    | @tail x y _ hxy ih =>
      subst hb
      by_cases hx2 : x = 2
      · exact ih hx2
      · exact absurd hxy (hno x hx2)
  exact absurd (hstay hreach rfl) (by decide)

/-- `periodicAsymmetricFinThree` is an ergodic stochastic chain. -/
theorem isErgodicChain_periodicAsymmetricFinThree :
    IsErgodicChain periodicAsymmetricFinThree := by
  refine isErgodicChain_of_isWindowStronglyConnected
    periodicAsymmetricFinThree_mem_rowStochastic (y := 1 / 2) (by norm_num)
    (fun t i ↦ ?_) (fun t i j hpos ↦ ?_) isWindowStronglyConnected_periodicAsymmetricFinThree
  · rcases Nat.mod_two_eq_zero_or_one t with h | h <;>
    · fin_cases i <;> simp [h]; norm_num
  · rcases Nat.mod_two_eq_zero_or_one t with h | h <;>
    · fin_cases i <;> fin_cases j <;> simp [h] at hpos ⊢; norm_num

/-- Every forward trajectory `x (t + 1) = periodicAsymmetricFinThree t *ᵥ x t` converges to a
common consensus value across all three coordinates. -/
theorem tendsto_consensus_periodicAsymmetricFinThree {x : ℕ → Fin 3 → ℝ}
    (hx : ∀ t, x (t + 1) = periodicAsymmetricFinThree t *ᵥ x t) :
    ∃ α : ℝ, ∀ i : Fin 3, Tendsto (fun t ↦ x t i) atTop (𝓝 α) := by
  refine tendsto_consensus_of_isWindowStronglyConnected
    periodicAsymmetricFinThree_mem_rowStochastic (y := 1 / 2) (by norm_num)
    (fun t i ↦ ?_) (fun t i j hpos ↦ ?_)
    isWindowStronglyConnected_periodicAsymmetricFinThree hx
  · rcases Nat.mod_two_eq_zero_or_one t with h | h <;>
    · fin_cases i <;> simp [h]; norm_num
  · rcases Nat.mod_two_eq_zero_or_one t with h | h <;>
    · fin_cases i <;> fin_cases j <;> simp [h] at hpos ⊢; norm_num

/-- Explicit `Fin 2` symmetric row-stochastic chain with uniform diagonal lower bound `1 / 2` and
strictly positive off-diagonal entries `(2 * (t + 2) ^ 2)⁻¹` decaying to `0`. -/
@[expose] noncomputable def vanishingOffDiagFinTwo (t : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  twoStateStochastic (1 - (2 * ((t : ℝ) + 2) ^ 2)⁻¹) (1 - (2 * ((t : ℝ) + 2) ^ 2)⁻¹)

/-- Unfolding identity for `PaperLib.Matrix.vanishingOffDiagFinTwo`. -/
theorem vanishingOffDiagFinTwo_def (t : ℕ) :
    vanishingOffDiagFinTwo t =
      twoStateStochastic (1 - (2 * ((t : ℝ) + 2) ^ 2)⁻¹) (1 - (2 * ((t : ℝ) + 2) ^ 2)⁻¹) :=
  rfl

/-- Entry evaluation for `PaperLib.Matrix.vanishingOffDiagFinTwo`. -/
@[simp, grind =]
theorem vanishingOffDiagFinTwo_apply (t : ℕ) (i j : Fin 2) :
    vanishingOffDiagFinTwo t i j =
      twoStateStochastic (1 - (2 * ((t : ℝ) + 2) ^ 2)⁻¹) (1 - (2 * ((t : ℝ) + 2) ^ 2)⁻¹) i j :=
  rfl

private lemma vanishingOffDiagFinTwo_param_mem_Ioo (t : ℕ) :
    1 - (2 * ((t : ℝ) + 2) ^ 2)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden : (8 : ℝ) ≤ 2 * ((t : ℝ) + 2) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have hinv_pos : 0 < (2 * ((t : ℝ) + 2) ^ 2)⁻¹ := inv_pos.mpr (by linarith)
  have hinv_le : (2 * ((t : ℝ) + 2) ^ 2)⁻¹ ≤ 1 / 8 :=
    inv_le_of_inv_le₀ (by norm_num) (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Every matrix `vanishingOffDiagFinTwo t` is row-stochastic. -/
theorem vanishingOffDiagFinTwo_mem_rowStochastic (t : ℕ) :
    vanishingOffDiagFinTwo t ∈ rowStochastic ℝ (Fin 2) :=
  twoStateStochastic_mem_rowStochastic
    (vanishingOffDiagFinTwo_param_mem_Ioo t) (vanishingOffDiagFinTwo_param_mem_Ioo t)

/-- Every diagonal entry of `vanishingOffDiagFinTwo t` is at least `1 / 2`. -/
theorem vanishingOffDiagFinTwo_diag_ge (t : ℕ) (i : Fin 2) :
    (1 / 2 : ℝ) ≤ vanishingOffDiagFinTwo t i i := by
  have hden : (8 : ℝ) ≤ 2 * ((t : ℝ) + 2) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have hinv_le : (2 * ((t : ℝ) + 2) ^ 2)⁻¹ ≤ 1 / 8 :=
    inv_le_of_inv_le₀ (by norm_num) (by linarith)
  fin_cases i
  · change (1 / 2 : ℝ) ≤ vanishingOffDiagFinTwo t 0 0
    simp only [vanishingOffDiagFinTwo_apply, twoStateStochastic_apply, ↓reduceIte]
    linarith
  · change (1 / 2 : ℝ) ≤ vanishingOffDiagFinTwo t 1 1
    simp only [vanishingOffDiagFinTwo_apply, twoStateStochastic_apply, one_ne_zero, ↓reduceIte]
    linarith

/-- Every entry of `vanishingOffDiagFinTwo t` is strictly positive at every step `t`. -/
theorem vanishingOffDiagFinTwo_pos (t : ℕ) (i j : Fin 2) :
    0 < vanishingOffDiagFinTwo t i j := by
  have hp := vanishingOffDiagFinTwo_param_mem_Ioo t
  fin_cases i <;> fin_cases j
  · change 0 < vanishingOffDiagFinTwo t 0 0
    simp only [vanishingOffDiagFinTwo_apply, twoStateStochastic_apply, ↓reduceIte]
    exact hp.1
  · change 0 < vanishingOffDiagFinTwo t 0 1
    simp only [vanishingOffDiagFinTwo_apply, twoStateStochastic_apply, ↓reduceIte, one_ne_zero]
    exact sub_pos.mpr hp.2
  · change 0 < vanishingOffDiagFinTwo t 1 0
    simp only [vanishingOffDiagFinTwo_apply, twoStateStochastic_apply, one_ne_zero, ↓reduceIte]
    exact sub_pos.mpr hp.2
  · change 0 < vanishingOffDiagFinTwo t 1 1
    simp only [vanishingOffDiagFinTwo_apply, twoStateStochastic_apply, one_ne_zero, ↓reduceIte]
    exact hp.1

/-- `vanishingOffDiagFinTwo` is `1`-window strongly connected. -/
theorem isWindowStronglyConnected_vanishingOffDiagFinTwo :
    IsWindowStronglyConnected vanishingOffDiagFinTwo 1 := by
  refine ⟨le_rfl, fun k u v ↦ Relation.ReflTransGen.single ?_⟩
  rw [Digraph.ofArcSet_adj]
  exact ⟨k, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, vanishingOffDiagFinTwo_pos k v u⟩

/-- Exact closed-form coordinate gap `x t 0 - x t 1 = (t + 2) / (2 * (t + 1))` along
`x (t + 1) = vanishingOffDiagFinTwo t *ᵥ x t` starting from `Pi.single 0 1`. -/
theorem vanishingOffDiagFinTwo_trajectory_sub {x : ℕ → Fin 2 → ℝ}
    (hx0 : x 0 = Pi.single 0 1) (hx : ∀ t, x (t + 1) = vanishingOffDiagFinTwo t *ᵥ x t) (t : ℕ) :
    x t 0 - x t 1 = ((t : ℝ) + 2) / (2 * ((t : ℝ) + 1)) := by
  induction t with
  | zero =>
    rw [hx0]
    norm_num
  | succ t ih =>
    rw [hx t]
    have hstep : (vanishingOffDiagFinTwo t *ᵥ x t) 0 - (vanishingOffDiagFinTwo t *ᵥ x t) 1 =
        (1 - 2 * (2 * ((t : ℝ) + 2) ^ 2)⁻¹) * (x t 0 - x t 1) := by
      simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, vanishingOffDiagFinTwo_apply,
        twoStateStochastic_apply, ↓reduceIte, one_ne_zero]
      ring
    rw [hstep, ih]
    have h1 : (t : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (t : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp [h1, h2]
    ring

/-- Sharpness witness: the trajectory of `vanishingOffDiagFinTwo` starting from `Pi.single 0 1`
fails to reach consensus as `t → ∞` despite uniform diagonal lower bound `1 / 2` and `1`-window
strong connectivity, showing that uniform off-diagonal positivity cannot be omitted. -/
theorem not_tendsto_consensus_vanishingOffDiagFinTwo {x : ℕ → Fin 2 → ℝ}
    (hx0 : x 0 = Pi.single 0 1) (hx : ∀ t, x (t + 1) = vanishingOffDiagFinTwo t *ᵥ x t) :
    ¬ ∃ α : ℝ, ∀ i : Fin 2, Tendsto (fun t ↦ x t i) atTop (𝓝 α) := by
  rintro ⟨α, hα⟩
  have h0 : Tendsto (fun t ↦ x t 0 - x t 1) atTop (𝓝 0) := by
    simpa using (hα 0).sub (hα 1)
  have hge : ∀ t : ℕ, (1 / 2 : ℝ) ≤ x t 0 - x t 1 := fun t ↦ by
    rw [vanishingOffDiagFinTwo_trajectory_sub hx0 hx t]
    have hden : (0 : ℝ) < 2 * ((t : ℝ) + 1) := by positivity
    rw [le_div_iff₀ hden]
    linarith
  have hlim_ge : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto h0 (Eventually.of_forall hge)
  linarith

/-- Sharpness witness: `vanishingOffDiagFinTwo` is not an ergodic stochastic chain. -/
theorem not_isErgodicChain_vanishingOffDiagFinTwo :
    ¬ IsErgodicChain vanishingOffDiagFinTwo := by
  intro hErg
  let x : ℕ → Fin 2 → ℝ := fun t ↦ backwardProd vanishingOffDiagFinTwo t 0 *ᵥ Pi.single 0 1
  have hx0 : x 0 = Pi.single 0 1 := by
    simp only [x, backwardProd_self, one_mulVec]
  have hx : ∀ t, x (t + 1) = vanishingOffDiagFinTwo t *ᵥ x t := fun t ↦ by
    change backwardProd vanishingOffDiagFinTwo (t + 1) 0 *ᵥ Pi.single 0 1 =
      vanishingOffDiagFinTwo t *ᵥ (backwardProd vanishingOffDiagFinTwo t 0 *ᵥ Pi.single 0 1)
    rw [backwardProd_succ_left (Nat.zero_le t), ← mulVec_mulVec]
  refine not_tendsto_consensus_vanishingOffDiagFinTwo hx0 hx
    ⟨hErg.limitVec 0 0, fun i ↦ ?_⟩
  have heq : (fun t ↦ x t i) = fun t ↦ backwardProd vanishingOffDiagFinTwo t 0 i 0 := by
    ext t
    simp only [x, mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [heq]
  exact hErg.tendsto_backwardProd_apply 0 i 0

end Witnesses

end PaperLib.Matrix
