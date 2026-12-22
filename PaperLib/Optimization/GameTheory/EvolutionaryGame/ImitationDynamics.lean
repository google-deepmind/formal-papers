module

public import PaperLib.Optimization.GameTheory.SymmetricGame
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Data.Matrix.Basic

/-!
# Finite-Population Pairwise Imitation Dynamics with Noise

This module formalizes finite-population evolutionary game dynamics with uniform distinct-opponent
pairwise matching, strict imitate-if-better strategy revision, and uniform exploration/mutation
noise over arbitrary finite agent populations `α` (`2 ≤ Fintype.card α`) and finite pure strategy
spaces `S` under standard Lean axioms:

- **Empirical shares**: strategy headcounts `strategyCount` and empirical shares
  `populationShare`, simplex membership (`isProbDist_populationShare`), monomorphic and
  symmetric-profile characterizations (`populationShare_eq_one_iff`,
  `isSymmetricProfile_iff_exists_populationShare_eq_one`), and permutation invariance
  (`strategyCount_permuteProfile`, `populationShare_permuteProfile`).
- **Pairwise matching and noisy imitation kernels**: uniform peer sampling `uniformOtherPMF`,
  interaction profiles `interactionProfilePMF`, uniform exploration `uniformStrategyPMF`, matrix
  payoffs `realizedPayoff`, strict comparison `imitateChoice`, single-agent and synchronous
  kernels (`agentImitationPMF`, `agentPartnerImitationPMF`, `imitationStepPMF`,
  `partnerImitationStepPMF`), trajectories `imitationTrajectoryPMF`, and expected shares
  `expectedPopulationShare`.
- **Regimes, ergodicity, invariance, and protocol coincidence**: zero-revision stasis, full-noise
  uniform reset, strict one-step positivity under $\rho > 0$ and $\eta > 0$, noiseless monomorphic
  absorption and positive-noise escape, positive-affine invariance and negative-scale reversal on
  `Fin 2` (`dominanceMatrixFin2`, `imitationStepPMF_neg_dominanceMatrixFin2_ne`), protocol
  coincidence under row-constant payoffs
  (`imitationStepPMF_eq_partnerImitationStepPMF_of_row_const`) and on two-agent populations
  (`imitationStepPMF_eq_partnerImitationStepPMF_of_card_eq_two`), and simplex preservation
  (`isProbDist_expectedPopulationShare`, `expectedPopulationShare_prodPMF`).

## Main definitions

- `PaperLib.GameTheory.strategyCount`, `PaperLib.GameTheory.populationShare`: empirical
  pure-strategy counts and shares over a finite population.
- `PaperLib.GameTheory.uniformOtherPMF`, `PaperLib.GameTheory.uniformStrategyPMF`,
  `PaperLib.GameTheory.interactionProfilePMF`: uniform distinct-peer sampling, uniform exploration
  laws, and independent population interaction profiles.
- `PaperLib.GameTheory.realizedPayoff`, `PaperLib.GameTheory.imitateChoice`,
  `PaperLib.GameTheory.noisyRevisionPMF`: realized matrix payoffs, strict imitate-if-better
  comparison, and three-branch noisy revision laws.
- `PaperLib.GameTheory.agentImitationPMF`, `PaperLib.GameTheory.agentPartnerImitationPMF`,
  `PaperLib.GameTheory.imitationStepPMF`, `PaperLib.GameTheory.partnerImitationStepPMF`,
  `PaperLib.GameTheory.imitationTrajectoryPMF`, `PaperLib.GameTheory.expectedPopulationShare`:
  single-agent and synchronous Markov kernels, multi-step trajectories, and expected shares.
- `PaperLib.GameTheory.dominanceMatrixFin2`: explicit two-strategy strict-dominance payoff matrix
  on `Fin 2`.

## Main results

- `PaperLib.GameTheory.isProbDist_populationShare`,
  `PaperLib.GameTheory.populationShare_eq_one_iff`,
  `PaperLib.GameTheory.populationShare_eq_zero_iff`,
  `PaperLib.GameTheory.isSymmetricProfile_iff_exists_populationShare_eq_one`,
  `PaperLib.GameTheory.strategyCount_permuteProfile`,
  `PaperLib.GameTheory.populationShare_permuteProfile`: simplex membership, extremal shares, and
  player-permutation invariance.
- `PaperLib.GameTheory.interactionProfilePMF_apply_pos_iff`,
  `PaperLib.GameTheory.exists_forall_ne_of_two_le_card`,
  `PaperLib.GameTheory.map_eval_interactionProfilePMF`,
  `PaperLib.GameTheory.imitateChoice_affine`: interaction-profile support, marginals, and
  positive-affine invariance of strict imitation.
- `PaperLib.GameTheory.imitationStepPMF_zero_rev`,
  `PaperLib.GameTheory.imitationStepPMF_full_reset`,
  `PaperLib.GameTheory.imitationStepPMF_apply_pos`,
  `PaperLib.GameTheory.partnerImitationStepPMF_apply_pos`,
  `PaperLib.GameTheory.imitationTrajectoryPMF_succ_apply_pos`: zero-revision stasis, uniform
  reset, and strict one-step positivity under positive revision and mutation rates.
- `PaperLib.GameTheory.imitationStepPMF_zero_noise_const`,
  `PaperLib.GameTheory.imitationStepPMF_const_ne_pure_of_pos`,
  `PaperLib.GameTheory.imitationStepPMF_affine`,
  `PaperLib.GameTheory.imitationStepPMF_neg_dominanceMatrixFin2_ne`,
  `PaperLib.GameTheory.partnerImitationStepPMF_neg_dominanceMatrixFin2_ne`: noiseless absorption,
  positive-noise escape, positive-affine invariance, and negative-scale reversal.
- `PaperLib.GameTheory.prodPMF_bind_prodPMF`,
  `PaperLib.GameTheory.imitationStepPMF_eq_partnerImitationStepPMF_of_row_const`,
  `PaperLib.GameTheory.imitationStepPMF_eq_partnerImitationStepPMF_of_card_eq_two`: Fubini
  product-kernel factorization and protocol coincidence for row-constant payoffs and `|α| = 2`.
- `PaperLib.GameTheory.isProbDist_expectedPopulationShare`,
  `PaperLib.GameTheory.expectedPopulationShare_prodPMF`: simplex invariance and product-law
  evaluation of expected empirical shares.

## References

- K. C. Border, *Fixed Point Theorems with Applications to Economics and Game Theory*, Cambridge
  University Press, 1985, DOI: 10.1017/cbo9780511625756.
- J. Hofbauer and K. Sigmund, *Evolutionary Games and Population Dynamics*, Cambridge University
  Press, 1998.
- J. Hofbauer and K. Sigmund, *Evolutionary game dynamics*, Bulletin of the American Mathematical
  Society (2003), DOI: 10.1090/s0273-0979-03-00988-1.
- M. L. Puterman, *Markov Decision Processes*, John Wiley & Sons, 1994,
  DOI: 10.1002/9780470316887.
- C. P. Roca, J. A. Cuesta, and A. Sánchez, *Evolutionary game theory: Temporal and spatial effects
  beyond replicator dynamics*, Physics of Life Reviews (2009), DOI: 10.1016/j.plrev.2009.08.001.
- W. H. Sandholm, *Population Games and Evolutionary Dynamics*, MIT Press, 2010.
- A. Traulsen, M. A. Nowak, and J. M. Pacheco, *Stochastic dynamics of invasion and fixation*,
  Physical Review E (2006), DOI: 10.1103/physreve.74.011909.
* Blekanov I., Gubar E., Fan X, *Bridging Semantics and Behavior: An Agent-Based Evolutionary
  Model of Topic Competition with BERTopic*, arXiv:2608.20996 (2026) (source licensed under CC
  BY 4.0).
-/

public section

open scoped BigOperators ENNReal

namespace PaperLib.GameTheory

open _root_.GameTheory

/-! ### 1. Empirical strategy counts, population shares, and permutation invariance -/

section PopulationShares

variable {α S : Type*} [Fintype α]

/-- Number of agents in $\alpha$ playing pure strategy $s \in S$ under $\mathrm{cfg}$. -/
noncomputable def strategyCount (cfg : α → S) (s : S) : ℕ := by
  classical
  exact (Finset.univ.filter fun a ↦ cfg a = s).card

/-- Filter-cardinality formula for `strategyCount` under decidable equality on $S$. -/
theorem strategyCount_def [DecidableEq S] (cfg : α → S) (s : S) :
    strategyCount cfg s = (Finset.univ.filter fun a ↦ cfg a = s).card := by
  unfold strategyCount
  congr!

/-- The count of any pure strategy $s \in S$ is at most $|\alpha|$. -/
theorem strategyCount_le_card (cfg : α → S) (s : S) :
    strategyCount cfg s ≤ Fintype.card α := by
  classical
  rw [strategyCount_def]
  exact Finset.card_filter_le _ _

/-- Every agent plays $s$ if and only if `strategyCount cfg s` equals $|\alpha|$. -/
theorem strategyCount_eq_card_iff {cfg : α → S} {s : S} :
    strategyCount cfg s = Fintype.card α ↔ ∀ a, cfg a = s := by
  classical
  rw [strategyCount_def, Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- No agent plays $s$ if and only if `strategyCount cfg s` equals $0$. -/
theorem strategyCount_eq_zero_iff {cfg : α → S} {s : S} :
    strategyCount cfg s = 0 ↔ ∀ a, cfg a ≠ s := by
  classical
  rw [strategyCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, forall_const]

/-- Summing `strategyCount cfg s` across a finite strategy space $S$ recovers $|\alpha|$. -/
theorem sum_strategyCount_eq_card [Fintype S] (cfg : α → S) :
    ∑ s : S, strategyCount cfg s = Fintype.card α := by
  classical
  simp_rw [strategyCount_def]
  simpa only [Finset.card_univ] using
    (Finset.card_eq_sum_card_fiberwise (f := cfg) (s := Finset.univ) (t := Finset.univ)
      fun a _ ↦ Finset.mem_univ (cfg a)).symm

/-- At the constant configuration `fun _ ↦ s`, the count of $s$ equals $|\alpha|$. -/
@[simp, grind =]
theorem strategyCount_const_self (s : S) :
    strategyCount (fun _ : α ↦ s) s = Fintype.card α :=
  strategyCount_eq_card_iff.mpr fun _ ↦ rfl

/-- At the constant configuration `fun _ ↦ s₀`, any distinct strategy $s \ne s_0$ has count $0$. -/
theorem strategyCount_const_of_ne {s₀ s : S} (h : s ≠ s₀) :
    strategyCount (fun _ : α ↦ s₀) s = 0 :=
  strategyCount_eq_zero_iff.mpr fun _ ↦ h.symm

/-- Permuting agent labels via `permuteProfile π` preserves every strategy count. -/
@[simp, grind =]
theorem strategyCount_permuteProfile (π : Equiv.Perm α) (cfg : α → S) (s : S) :
    strategyCount (permuteProfile π cfg) s = strategyCount cfg s := by
  classical
  rw [strategyCount_def, strategyCount_def]
  refine Finset.card_nbij' (fun a ↦ π a) (fun b ↦ π.symm b) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_univ _, by simpa only [permuteProfile_apply] using ha.2⟩
  · intro b hb
    rw [Finset.mem_coe, Finset.mem_filter] at hb ⊢
    exact ⟨Finset.mem_univ _,
      by simpa only [permuteProfile_apply, Equiv.apply_symm_apply] using hb.2⟩
  · intro a _
    exact Equiv.symm_apply_apply π a
  · intro b _
    exact Equiv.apply_symm_apply π b

/-- Empirical population share $N_{\mathrm{cfg}}(s) / |\alpha| \in \mathbb{R}$ of pure strategy
$s \in S$ in configuration $\mathrm{cfg} : \alpha \to S$. -/
noncomputable def populationShare (cfg : α → S) (s : S) : ℝ :=
  (strategyCount cfg s : ℝ) / (Fintype.card α : ℝ)

/-- Definitional formula for `populationShare`. -/
theorem populationShare_def (cfg : α → S) (s : S) :
    populationShare cfg s = (strategyCount cfg s : ℝ) / (Fintype.card α : ℝ) := by
  rfl

/-- Every empirical strategy share is nonnegative. -/
theorem populationShare_nonneg (cfg : α → S) (s : S) :
    0 ≤ populationShare cfg s :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Every empirical strategy share is at most $1$. -/
theorem populationShare_le_one (cfg : α → S) (s : S) :
    populationShare cfg s ≤ 1 := by
  rw [populationShare_def]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with hzero | hpos
  · simp only [hzero, Nat.cast_zero, div_zero, zero_le_one]
  · exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr (Nat.cast_le.mpr (strategyCount_le_card cfg s))

/-- Over a nonempty finite population $\alpha$ and finite strategy space $S$, the empirical
population shares sum to $1$. -/
theorem sum_populationShare_eq_one [Nonempty α] [Fintype S] (cfg : α → S) :
    ∑ s : S, populationShare cfg s = 1 := by
  simp only [populationShare_def, ← Finset.sum_div]
  have hne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Nat.cast_sum, sum_strategyCount_eq_card, div_self hne]

/-- Over a nonempty finite population $\alpha$ and finite strategy space $S$, `populationShare cfg`
is a real-valued probability distribution on $S$. -/
theorem isProbDist_populationShare [Nonempty α] [Fintype S] (cfg : α → S) :
    ProbabilityTheory.IsProbDist (populationShare cfg) :=
  ProbabilityTheory.isProbDist_iff.mpr
    ⟨populationShare_nonneg cfg, sum_populationShare_eq_one cfg⟩

/-- Over a nonempty finite population $\alpha$, the monomorphic configuration `fun _ ↦ s` assigns
population share $1$ to $s$. -/
@[simp, grind =]
theorem populationShare_const_self [Nonempty α] (s : S) :
    populationShare (fun _ : α ↦ s) s = 1 := by
  rw [populationShare_def, strategyCount_const_self,
    div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- At `fun _ ↦ s₀`, any distinct strategy $s \ne s_0$ has empirical share $0$. -/
theorem populationShare_const_of_ne {s₀ s : S} (h : s ≠ s₀) :
    populationShare (fun _ : α ↦ s₀) s = 0 := by
  rw [populationShare_def, strategyCount_const_of_ne h, Nat.cast_zero, zero_div]

/-- Over a nonempty finite population $\alpha$, strategy $s$ has empirical share $1$ if and only if
every agent plays $s$. -/
theorem populationShare_eq_one_iff [Nonempty α] {cfg : α → S} {s : S} :
    populationShare cfg s = 1 ↔ ∀ a, cfg a = s := by
  have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  rw [populationShare_def, div_eq_one_iff_eq hpos.ne', Nat.cast_inj, strategyCount_eq_card_iff]

/-- Over a nonempty finite population $\alpha$, strategy $s$ has empirical share $0$ if and only if
no agent plays $s$. -/
theorem populationShare_eq_zero_iff [Nonempty α] {cfg : α → S} {s : S} :
    populationShare cfg s = 0 ↔ ∀ a, cfg a ≠ s := by
  have hne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [populationShare_def, div_eq_zero_iff, or_iff_left hne, Nat.cast_eq_zero,
    strategyCount_eq_zero_iff]

/-- Over a nonempty finite population $\alpha$, a configuration is symmetric if and only if some
pure strategy $s \in S$ has empirical population share $1$. -/
theorem isSymmetricProfile_iff_exists_populationShare_eq_one [Nonempty α] {cfg : α → S} :
    IsSymmetricProfile cfg ↔ ∃ s : S, populationShare cfg s = 1 := by
  rw [isSymmetricProfile_iff_exists_const_eq]
  refine exists_congr fun s ↦ ?_
  rw [populationShare_eq_one_iff, funext_iff]

/-- Permuting agent labels via `permuteProfile π` preserves every empirical population share. -/
@[simp, grind =]
theorem populationShare_permuteProfile (π : Equiv.Perm α) (cfg : α → S) (s : S) :
    populationShare (permuteProfile π cfg) s = populationShare cfg s := by
  rw [populationShare_def, populationShare_def, strategyCount_permuteProfile]

end PopulationShares

/-! ### 2. Pairwise opponent matching, realized payoffs, and imitate-if-better choice -/

section PairwiseMatchingAndChoice

/-- Uniform probability mass function over peers distinct from $a$ in a finite population $\alpha$
with $|\alpha| \ge 2$, assigning mass $0$ to $a$ and $(|\alpha| - 1)^{-1}$ to every $b \ne a$. -/
noncomputable def uniformOtherPMF {α : Type*} [Fintype α] (hcard : 2 ≤ Fintype.card α)
    (a : α) : PMF α := by
  classical
  exact PMF.ofFintype
    (fun b ↦ if b = a then 0 else ((Fintype.card α - 1 : ℕ) : ℝ≥0∞)⁻¹)
    (by
      have hsub : 0 < Fintype.card α - 1 := Nat.sub_pos_of_lt hcard
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), ite_eq_left rfl, add_zero,
        Finset.sum_congr rfl fun b hb ↦ ite_eq_right (Finset.ne_of_mem_erase hb),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        nsmul_eq_mul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hsub.ne')
          (ENNReal.natCast_ne_top _)])

/-- `PMF.ofFintype` representation of `uniformOtherPMF` under decidable equality on $\alpha$. -/
theorem uniformOtherPMF_def {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (a : α) :
    uniformOtherPMF hcard a =
      PMF.ofFintype (fun b ↦ if b = a then 0 else ((Fintype.card α - 1 : ℕ) : ℝ≥0∞)⁻¹)
        (by
          have hsub : 0 < Fintype.card α - 1 := Nat.sub_pos_of_lt hcard
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), ite_eq_left rfl, add_zero,
            Finset.sum_congr rfl fun b hb ↦ ite_eq_right (Finset.ne_of_mem_erase hb),
            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
            nsmul_eq_mul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hsub.ne')
              (ENNReal.natCast_ne_top _)]) := by
  ext b
  unfold uniformOtherPMF
  simp only [PMF.ofFintype_apply]
  split_ifs <;> rfl

/-- Pointwise evaluation of `uniformOtherPMF` under decidable equality on $\alpha$. -/
theorem uniformOtherPMF_apply {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (a b : α) :
    uniformOtherPMF hcard a b =
      if b = a then 0 else ((Fintype.card α - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [uniformOtherPMF_def, PMF.ofFintype_apply]

/-- `uniformOtherPMF hcard a` assigns zero probability to self-matching $b = a$. -/
@[simp, grind =]
theorem uniformOtherPMF_apply_self {α : Type*} [Fintype α] (hcard : 2 ≤ Fintype.card α) (a : α) :
    uniformOtherPMF hcard a a = 0 := by
  classical
  rw [uniformOtherPMF_apply, ite_eq_left rfl]

/-- `uniformOtherPMF hcard a` assigns probability $(|\alpha| - 1)^{-1}$ to every $b \ne a$. -/
@[simp, grind =]
theorem uniformOtherPMF_apply_of_ne {α : Type*} [Fintype α] (hcard : 2 ≤ Fintype.card α)
    {a b : α} (h : b ≠ a) :
    uniformOtherPMF hcard a b = ((Fintype.card α - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  rw [uniformOtherPMF_apply, ite_eq_right h]

/-- Every distinct peer $b \ne a$ carries strictly positive mass under `uniformOtherPMF`. -/
theorem uniformOtherPMF_apply_pos_of_ne {α : Type*} [Fintype α] (hcard : 2 ≤ Fintype.card α)
    {a b : α} (h : b ≠ a) :
    0 < uniformOtherPMF hcard a b := by
  rw [uniformOtherPMF_apply_of_ne hcard h]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

/-- `uniformOtherPMF hcard a b` is strictly positive if and only if $b \ne a$. -/
theorem uniformOtherPMF_apply_pos_iff {α : Type*} [Fintype α] (hcard : 2 ≤ Fintype.card α)
    {a b : α} :
    0 < uniformOtherPMF hcard a b ↔ b ≠ a := by
  refine ⟨fun hpos heq ↦ ?_, uniformOtherPMF_apply_pos_of_ne hcard⟩
  subst heq
  exact lt_irrefl 0 (uniformOtherPMF_apply_self hcard b ▸ hpos)

/-- The support of `uniformOtherPMF hcard a` is `{b | b ≠ a}`. -/
@[simp]
theorem support_uniformOtherPMF {α : Type*} [Fintype α] (hcard : 2 ≤ Fintype.card α) (a : α) :
    (uniformOtherPMF hcard a).support = {b | b ≠ a} := by
  ext b
  rw [PMF.mem_support_iff, ← pos_iff_ne_zero, uniformOtherPMF_apply_pos_iff, Set.mem_ofPred_eq]

/-- Uniform probability mass function over a finite nonempty pure strategy space $S$, assigning
mass $|S|^{-1}$ to every strategy $s \in S$. -/
noncomputable def uniformStrategyPMF (S : Type*) [Fintype S] [Nonempty S] : PMF S :=
  PMF.ofFintype (fun _ ↦ (Fintype.card S : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)])

/-- Definitional formula for `uniformStrategyPMF`. -/
theorem uniformStrategyPMF_def (S : Type*) [Fintype S] [Nonempty S] :
    uniformStrategyPMF S =
      PMF.ofFintype (fun _ ↦ (Fintype.card S : ℝ≥0∞)⁻¹) (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
            (ENNReal.natCast_ne_top _)]) := by
  rfl

/-- Pointwise evaluation of `uniformStrategyPMF S` at any strategy $s \in S$. -/
@[simp, grind =]
theorem uniformStrategyPMF_apply (S : Type*) [Fintype S] [Nonempty S] (s : S) :
    uniformStrategyPMF S s = (Fintype.card S : ℝ≥0∞)⁻¹ := by
  rfl

/-- Every pure strategy in $S$ has strictly positive mass under `uniformStrategyPMF S`. -/
theorem uniformStrategyPMF_apply_pos (S : Type*) [Fintype S] [Nonempty S] (s : S) :
    0 < uniformStrategyPMF S s := by
  rw [uniformStrategyPMF_apply]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

/-- Real-valued probability mass `(uniformStrategyPMF S).toProbDist s = |S|⁻¹`. -/
theorem toProbDist_uniformStrategyPMF (S : Type*) [Fintype S] [Nonempty S] (s : S) :
    (uniformStrategyPMF S).toProbDist s = (Fintype.card S : ℝ)⁻¹ := by
  rw [PMF.toProbDist_apply, uniformStrategyPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- The support of `uniformStrategyPMF S` is all of `Set.univ`. -/
@[simp]
theorem support_uniformStrategyPMF (S : Type*) [Fintype S] [Nonempty S] :
    (uniformStrategyPMF S).support = Set.univ := by
  ext s
  simp only [PMF.mem_support_iff, Set.mem_univ, iff_true]
  exact (uniformStrategyPMF_apply_pos S s).ne'

/-- Independent product probability mass function over population interaction profiles
$\mathrm{opp} : \alpha \to \alpha$, drawing each opponent from `uniformOtherPMF hcard a`. -/
noncomputable def interactionProfilePMF {α : Type*} [Fintype α]
    (hcard : 2 ≤ Fintype.card α) : PMF (α → α) :=
  ProbabilityTheory.prodPMF (uniformOtherPMF hcard)

/-- Definitional formula for `interactionProfilePMF`. -/
theorem interactionProfilePMF_def {α : Type*} [Fintype α] (hcard : 2 ≤ Fintype.card α) :
    interactionProfilePMF hcard = ProbabilityTheory.prodPMF (uniformOtherPMF hcard) := by
  rfl

/-- Pointwise evaluation of `interactionProfilePMF` as the product of opponent-draw masses. -/
@[simp, grind =]
theorem interactionProfilePMF_apply {α : Type*} [Fintype α] (hcard : 2 ≤ Fintype.card α)
    (opp : α → α) :
    interactionProfilePMF hcard opp = ∏ a : α, uniformOtherPMF hcard a (opp a) := by
  rw [interactionProfilePMF_def, ProbabilityTheory.prodPMF_apply]

/-- At any fixed-point-free matching $\mathrm{opp}$, `interactionProfilePMF` evaluates to
$((|\alpha| - 1)^{-1})^{|\alpha|}$. -/
theorem interactionProfilePMF_apply_of_forall_ne {α : Type*} [Fintype α]
    (hcard : 2 ≤ Fintype.card α) {opp : α → α} (hopp : ∀ a, opp a ≠ a) :
    interactionProfilePMF hcard opp =
      (((Fintype.card α - 1 : ℕ) : ℝ≥0∞)⁻¹) ^ Fintype.card α := by
  rw [interactionProfilePMF_apply,
    Finset.prod_congr rfl fun a _ ↦ uniformOtherPMF_apply_of_ne hcard (hopp a),
    Finset.prod_const, Finset.card_univ]

/-- Any interaction profile with $\mathrm{opp}(a) = a$ receives mass $0$. -/
theorem interactionProfilePMF_apply_eq_zero_of_exists_eq {α : Type*} [Fintype α]
    (hcard : 2 ≤ Fintype.card α) {opp : α → α} (h : ∃ a, opp a = a) :
    interactionProfilePMF hcard opp = 0 := by
  rcases h with ⟨a, ha⟩
  rw [interactionProfilePMF_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by rw [ha, uniformOtherPMF_apply_self])

/-- `interactionProfilePMF hcard opp` is positive iff $\forall a,\, \mathrm{opp}(a) \ne a$. -/
theorem interactionProfilePMF_apply_pos_iff {α : Type*} [Fintype α]
    (hcard : 2 ≤ Fintype.card α) {opp : α → α} :
    0 < interactionProfilePMF hcard opp ↔ ∀ a, opp a ≠ a := by
  refine ⟨fun hpos a heq ↦ ?_, fun hopp ↦ ?_⟩
  · exact lt_irrefl 0 (interactionProfilePMF_apply_eq_zero_of_exists_eq hcard ⟨a, heq⟩ ▸ hpos)
  · rw [interactionProfilePMF_apply_of_forall_ne hcard hopp]
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)))

/-- Every finite population of size $|\alpha| \ge 2$ admits a fixed-point-free matching. -/
theorem exists_forall_ne_of_two_le_card {α : Type*} [Fintype α] (hcard : 2 ≤ Fintype.card α) :
    ∃ opp : α → α, ∀ a, opp a ≠ a := by
  classical
  obtain ⟨opp, hopp⟩ := (interactionProfilePMF hcard).isProbDist_toProbDist.exists_pos
  rw [PMF.toProbDist_apply] at hopp
  exact ⟨opp, (interactionProfilePMF_apply_pos_iff hcard).mp
    (pos_iff_ne_zero.mpr fun hz ↦ by simp [hz] at hopp)⟩

/-- Projecting `interactionProfilePMF` onto coordinate $a$ recovers `uniformOtherPMF hcard a`. -/
@[simp]
theorem map_eval_interactionProfilePMF {α : Type*} [Fintype α] (hcard : 2 ≤ Fintype.card α)
    (a : α) :
    (interactionProfilePMF hcard).map (fun opp ↦ opp a) = uniformOtherPMF hcard a :=
  ProbabilityTheory.map_eval_prodPMF (uniformOtherPMF hcard) a

/-- Realized matrix payoff $A(\mathrm{cfg}(a), \mathrm{cfg}(\mathrm{opp}(a)))$ of agent $a$. -/
def realizedPayoff {α S : Type*} (A : Matrix S S ℝ) (cfg : α → S) (opp : α → α) (a : α) : ℝ :=
  A (cfg a) (cfg (opp a))

/-- Function-level unfolding of `realizedPayoff`. -/
theorem realizedPayoff_def {α S : Type*} (A : Matrix S S ℝ) (cfg : α → S) (opp : α → α) :
    realizedPayoff A cfg opp = fun a ↦ A (cfg a) (cfg (opp a)) := by
  rfl

/-- Pointwise evaluation of `realizedPayoff`. -/
@[simp, grind =]
theorem realizedPayoff_apply {α S : Type*} (A : Matrix S S ℝ) (cfg : α → S) (opp : α → α)
    (a : α) :
    realizedPayoff A cfg opp a = A (cfg a) (cfg (opp a)) := by
  rfl

/-- Strict imitate-if-better choice: switch to $s_{\mathrm{opp}}$ when
$u_{\mathrm{self}} < u_{\mathrm{opp}}$, and retain $s_{\mathrm{self}}$ otherwise. -/
noncomputable def imitateChoice {S : Type*} (sSelf sOpp : S) (uSelf uOpp : ℝ) : S :=
  if uSelf < uOpp then sOpp else sSelf

/-- Definitional formula for `imitateChoice`. -/
theorem imitateChoice_def {S : Type*} (sSelf sOpp : S) (uSelf uOpp : ℝ) :
    imitateChoice sSelf sOpp uSelf uOpp = if uSelf < uOpp then sOpp else sSelf := by
  rfl

/-- When $u_{\mathrm{self}} < u_{\mathrm{opp}}$, `imitateChoice` adopts $s_{\mathrm{opp}}$. -/
theorem imitateChoice_of_lt {S : Type*} (sSelf sOpp : S) {uSelf uOpp : ℝ} (h : uSelf < uOpp) :
    imitateChoice sSelf sOpp uSelf uOpp = sOpp :=
  ite_eq_left h

/-- When $u_{\mathrm{opp}} \le u_{\mathrm{self}}$, `imitateChoice` retains $s_{\mathrm{self}}$. -/
theorem imitateChoice_of_le {S : Type*} (sSelf sOpp : S) {uSelf uOpp : ℝ} (h : uOpp ≤ uSelf) :
    imitateChoice sSelf sOpp uSelf uOpp = sSelf :=
  ite_eq_right (not_lt.mpr h)

/-- Comparing two agents playing the same strategy $s$ always returns $s$. -/
@[simp, grind =]
theorem imitateChoice_self {S : Type*} (s : S) (uSelf uOpp : ℝ) :
    imitateChoice s s uSelf uOpp = s := by
  rw [imitateChoice_def, ite_id]

/-- Strict positive-affine payoff transformations $u \mapsto c u + d$ ($c > 0$) preserve
`imitateChoice`. -/
theorem imitateChoice_affine {S : Type*} {c : ℝ} (hc : 0 < c) (d : ℝ) (sSelf sOpp : S)
    (uSelf uOpp : ℝ) :
    imitateChoice sSelf sOpp (c * uSelf + d) (c * uOpp + d) =
      imitateChoice sSelf sOpp uSelf uOpp := by
  have hiff : c * uSelf + d < c * uOpp + d ↔ uSelf < uOpp := by
    rw [add_lt_add_iff_right, mul_lt_mul_iff_right₀ hc]
  simp only [imitateChoice_def, hiff]

end PairwiseMatchingAndChoice

/-! ### 3. Single-agent revision PMFs, synchronous population kernels, and trajectories -/

section SynchronousImitationKernels

/-- Normalization of the three-branch noisy revision mixture: for $\rho, \eta \in [0, 1]$,
incumbent strategy $s_0 \in S$, and imitation law $q : \mathrm{PMF}\,S$, the mixture weights sum
to $1$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem sum_noisyRevisionWeights {S : Type*} [Fintype S] [Nonempty S] {ρ η : ℝ}
    (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (s₀ : S) (q : PMF S) :
    ∑ s : S,
      (ENNReal.ofReal (1 - ρ) * PMF.pure s₀ s +
        ENNReal.ofReal (ρ * η) * uniformStrategyPMF S s +
        ENNReal.ofReal (ρ * (1 - η)) * q s) = 1 := by
  have h1 : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
  have h2 : 0 ≤ ρ * η := mul_nonneg hρ.1 hη.1
  have h3 : 0 ≤ ρ * (1 - η) := mul_nonneg hρ.1 (sub_nonneg.mpr hη.2)
  have hpure : ∑ s : S, PMF.pure s₀ s = 1 := (tsum_fintype _).symm.trans (PMF.pure s₀).tsum_coe
  have hunif : ∑ s : S, uniformStrategyPMF S s = 1 :=
    (tsum_fintype _).symm.trans (uniformStrategyPMF S).tsum_coe
  have hq : ∑ s : S, q s = 1 := (tsum_fintype _).symm.trans q.tsum_coe
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, hpure, hunif, hq, mul_one, mul_one, mul_one,
    ← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h3]
  have hsum : 1 - ρ + ρ * η + ρ * (1 - η) = 1 := by ring
  rw [hsum, ENNReal.ofReal_one]

/-- Three-branch noisy revision probability mass function $(1 - \rho)\delta_{s_0} +
\rho\eta\,\mathrm{uniformStrategyPMF}(S) + \rho(1 - \eta) q$ on a finite nonempty strategy space
$S$. -/
noncomputable def noisyRevisionPMF {S : Type*} [Fintype S] [Nonempty S] (ρ η : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (s₀ : S) (q : PMF S) : PMF S :=
  PMF.ofFintype
    (fun s ↦
      ENNReal.ofReal (1 - ρ) * PMF.pure s₀ s +
        ENNReal.ofReal (ρ * η) * uniformStrategyPMF S s +
        ENNReal.ofReal (ρ * (1 - η)) * q s)
    (sum_noisyRevisionWeights hρ hη s₀ q)

theorem noisyRevisionPMF_def {S : Type*} [Fintype S] [Nonempty S] (ρ η : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (s₀ : S) (q : PMF S) :
    noisyRevisionPMF ρ η hρ hη s₀ q =
      PMF.ofFintype
        (fun s ↦
          ENNReal.ofReal (1 - ρ) * PMF.pure s₀ s +
            ENNReal.ofReal (ρ * η) * uniformStrategyPMF S s +
            ENNReal.ofReal (ρ * (1 - η)) * q s)
        (sum_noisyRevisionWeights hρ hη s₀ q) := by
  rfl

@[simp, grind =]
theorem noisyRevisionPMF_apply {S : Type*} [Fintype S] [Nonempty S] (ρ η : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (s₀ : S) (q : PMF S) (s : S) :
    noisyRevisionPMF ρ η hρ hη s₀ q s =
      ENNReal.ofReal (1 - ρ) * PMF.pure s₀ s +
        ENNReal.ofReal (ρ * η) * uniformStrategyPMF S s +
        ENNReal.ofReal (ρ * (1 - η)) * q s := by
  rfl

/-- Single-agent partner-imitation law: stay at $\mathrm{cfg}(a)$ with probability $1 - \rho$,
explore uniformly over $S$ with probability $\rho\eta$, and apply `imitateChoice` directly against
the matched partner $\mathrm{opp}(a)$ with probability $\rho(1 - \eta)$. -/
noncomputable def agentPartnerImitationPMF {α S : Type*} [Fintype S] [Nonempty S]
    (A : Matrix S S ℝ) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (cfg : α → S)
    (opp : α → α) (a : α) : PMF S :=
  noisyRevisionPMF ρ η hρ hη (cfg a)
    (PMF.pure (imitateChoice (cfg a) (cfg (opp a))
      (realizedPayoff A cfg opp a) (realizedPayoff A cfg opp (opp a))))

theorem agentPartnerImitationPMF_def {α S : Type*} [Fintype S] [Nonempty S] (A : Matrix S S ℝ)
    (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (cfg : α → S) (opp : α → α)
    (a : α) :
    agentPartnerImitationPMF A ρ η hρ hη cfg opp a =
      noisyRevisionPMF ρ η hρ hη (cfg a)
        (PMF.pure (imitateChoice (cfg a) (cfg (opp a))
          (realizedPayoff A cfg opp a) (realizedPayoff A cfg opp (opp a)))) := by
  rfl

@[simp, grind =]
theorem agentPartnerImitationPMF_apply {α S : Type*} [Fintype S] [Nonempty S] (A : Matrix S S ℝ)
    (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (cfg : α → S) (opp : α → α)
    (a : α) (s : S) :
    agentPartnerImitationPMF A ρ η hρ hη cfg opp a s =
      ENNReal.ofReal (1 - ρ) * PMF.pure (cfg a) s +
        ENNReal.ofReal (ρ * η) * uniformStrategyPMF S s +
        ENNReal.ofReal (ρ * (1 - η)) *
          PMF.pure (imitateChoice (cfg a) (cfg (opp a))
            (realizedPayoff A cfg opp a) (realizedPayoff A cfg opp (opp a))) s := by
  rfl

section KernelDefs

variable {α S : Type*} [Fintype α] [Fintype S] [Nonempty S]

/-- Single-agent resampled-opponent imitation law: stay at $\mathrm{cfg}(a)$ with probability
$1 - \rho$, explore uniformly over $S$ with probability $\rho\eta$, and imitate a freshly drawn
peer $b \sim \mathrm{uniformOtherPMF}(a)$ via `imitateChoice` with probability $\rho(1 - \eta)$. -/
noncomputable def agentImitationPMF (A : Matrix S S ℝ) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (cfg : α → S) (opp : α → α)
    (a : α) : PMF S :=
  noisyRevisionPMF ρ η hρ hη (cfg a)
    ((uniformOtherPMF hcard a).map fun b ↦
      imitateChoice (cfg a) (cfg b) (realizedPayoff A cfg opp a) (realizedPayoff A cfg opp b))

theorem agentImitationPMF_def (A : Matrix S S ℝ) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (cfg : α → S) (opp : α → α) (a : α) :
    agentImitationPMF A ρ η hρ hη hcard cfg opp a =
      noisyRevisionPMF ρ η hρ hη (cfg a)
        ((uniformOtherPMF hcard a).map fun b ↦
          imitateChoice (cfg a) (cfg b)
            (realizedPayoff A cfg opp a) (realizedPayoff A cfg opp b)) := by
  rfl

@[simp, grind =]
theorem agentImitationPMF_apply (A : Matrix S S ℝ) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (cfg : α → S) (opp : α → α) (a : α)
    (s : S) :
    agentImitationPMF A ρ η hρ hη hcard cfg opp a s =
      ENNReal.ofReal (1 - ρ) * PMF.pure (cfg a) s +
        ENNReal.ofReal (ρ * η) * uniformStrategyPMF S s +
        ENNReal.ofReal (ρ * (1 - η)) *
          ((uniformOtherPMF hcard a).map fun b ↦
            imitateChoice (cfg a) (cfg b)
              (realizedPayoff A cfg opp a) (realizedPayoff A cfg opp b)) s := by
  rfl

/-- Synchronous population Markov kernel under resampled-opponent imitation. -/
noncomputable def imitationStepPMF (A : Matrix S S ℝ) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (cfg : α → S) : PMF (α → S) :=
  (interactionProfilePMF hcard).bind fun opp ↦
    ProbabilityTheory.prodPMF fun a ↦ agentImitationPMF A ρ η hρ hη hcard cfg opp a

/-- Definitional formula for `imitationStepPMF`. -/
theorem imitationStepPMF_def (A : Matrix S S ℝ) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (cfg : α → S) :
    imitationStepPMF A ρ η hρ hη hcard cfg =
      (interactionProfilePMF hcard).bind fun opp ↦
        ProbabilityTheory.prodPMF fun a ↦ agentImitationPMF A ρ η hρ hη hcard cfg opp a := by
  rfl

/-- Pointwise evaluation of `imitationStepPMF` at target configuration $\mathrm{cfg}'$. -/
@[simp, grind =]
theorem imitationStepPMF_apply (A : Matrix S S ℝ) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (cfg cfg' : α → S) :
    imitationStepPMF A ρ η hρ hη hcard cfg cfg' =
      ∑' opp : α → α,
        interactionProfilePMF hcard opp *
          ∏ a : α, agentImitationPMF A ρ η hρ hη hcard cfg opp a (cfg' a) := by
  simp only [imitationStepPMF_def, PMF.bind_apply, ProbabilityTheory.prodPMF_apply]

/-- Synchronous population Markov kernel under partner imitation. -/
noncomputable def partnerImitationStepPMF (A : Matrix S S ℝ) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (cfg : α → S) : PMF (α → S) :=
  (interactionProfilePMF hcard).bind fun opp ↦
    ProbabilityTheory.prodPMF fun a ↦ agentPartnerImitationPMF A ρ η hρ hη cfg opp a

/-- Definitional formula for `partnerImitationStepPMF`. -/
theorem partnerImitationStepPMF_def (A : Matrix S S ℝ) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (cfg : α → S) :
    partnerImitationStepPMF A ρ η hρ hη hcard cfg =
      (interactionProfilePMF hcard).bind fun opp ↦
        ProbabilityTheory.prodPMF fun a ↦ agentPartnerImitationPMF A ρ η hρ hη cfg opp a := by
  rfl

/-- Pointwise evaluation of `partnerImitationStepPMF` at target configuration $\mathrm{cfg}'$. -/
@[simp, grind =]
theorem partnerImitationStepPMF_apply (A : Matrix S S ℝ) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (cfg cfg' : α → S) :
    partnerImitationStepPMF A ρ η hρ hη hcard cfg cfg' =
      ∑' opp : α → α,
        interactionProfilePMF hcard opp *
          ∏ a : α, agentPartnerImitationPMF A ρ η hρ hη cfg opp a (cfg' a) := by
  simp only [partnerImitationStepPMF_def, PMF.bind_apply, ProbabilityTheory.prodPMF_apply]

/-- Multi-step synchronous imitation Markov trajectory starting from $\mathrm{cfg}_0$. -/
noncomputable def imitationTrajectoryPMF (A : Matrix S S ℝ) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (cfg₀ : α → S) : ℕ → PMF (α → S)
  | 0 => PMF.pure cfg₀
  | t + 1 =>
    (imitationTrajectoryPMF A ρ η hρ hη hcard cfg₀ t).bind
      (imitationStepPMF A ρ η hρ hη hcard)

/-- Initial-time law of `imitationTrajectoryPMF` is `PMF.pure cfg₀`. -/
@[simp, grind =]
theorem imitationTrajectoryPMF_zero (A : Matrix S S ℝ) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (cfg₀ : α → S) :
    imitationTrajectoryPMF A ρ η hρ hη hcard cfg₀ 0 = PMF.pure cfg₀ := by
  rfl

/-- One-step Chapman–Kolmogorov recursion for `imitationTrajectoryPMF`. -/
@[simp, grind =]
theorem imitationTrajectoryPMF_succ (A : Matrix S S ℝ) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (cfg₀ : α → S) (t : ℕ) :
    imitationTrajectoryPMF A ρ η hρ hη hcard cfg₀ (t + 1) =
      (imitationTrajectoryPMF A ρ η hρ hη hcard cfg₀ t).bind
        (imitationStepPMF A ρ η hρ hη hcard) := by
  rfl

end KernelDefs

/-- Expected empirical population share $\sum_{\mathrm{cfg}} \mu(\mathrm{cfg}) x_{\mathrm{cfg}}(s)$
of pure strategy $s \in S$ under configuration law $\mu : \mathrm{PMF}(\alpha \to S)$. -/
noncomputable def expectedPopulationShare {α S : Type*} [Fintype α] [Fintype S]
    (μ : PMF (α → S)) (s : S) : ℝ := by
  classical
  exact ∑ cfg : α → S, (μ cfg).toReal * populationShare cfg s

/-- Finite-sum formula for `expectedPopulationShare` under decidable equality on $\alpha$. -/
theorem expectedPopulationShare_def {α S : Type*} [Fintype α] [DecidableEq α] [Fintype S]
    (μ : PMF (α → S)) (s : S) :
    expectedPopulationShare μ s =
      ∑ cfg : α → S, (μ cfg).toReal * populationShare cfg s := by
  unfold expectedPopulationShare
  congr!

/-- `tsum` representation of `expectedPopulationShare`, free of decidable-equality instances. -/
theorem expectedPopulationShare_eq_tsum {α S : Type*} [Fintype α] [Fintype S]
    (μ : PMF (α → S)) (s : S) :
    expectedPopulationShare μ s = ∑' cfg : α → S, (μ cfg).toReal * populationShare cfg s := by
  classical
  rw [tsum_fintype, expectedPopulationShare_def]

end SynchronousImitationKernels

/-! ### 4. Boundary regimes, positive-noise ergodicity, and monomorphic absorption -/

section RegimesAndErgodicity

private lemma prodPMF_pure {α S : Type*} [Fintype α] [Fintype S] (cfg : α → S) :
    ProbabilityTheory.prodPMF (fun a ↦ PMF.pure (cfg a)) = PMF.pure cfg := by
  classical
  ext cfg'
  rw [ProbabilityTheory.prodPMF_apply, PMF.pure_apply]
  by_cases h : cfg' = cfg
  · subst h
    rw [ite_eq_left rfl]
    exact Finset.prod_eq_one fun a _ ↦ PMF.pure_apply_self (cfg' a)
  · rw [ite_eq_right h]
    obtain ⟨a, ha⟩ : ∃ a, cfg' a ≠ cfg a := not_forall.mp (h ∘ funext)
    exact Finset.prod_eq_zero (Finset.mem_univ a) (PMF.pure_apply_of_ne (cfg a) (cfg' a) ha)

section SingleAgentPartnerRegimes

variable {α S : Type*} [Fintype S] [Nonempty S]

private lemma noisyRevisionPMF_zero_rev (η : ℝ) (hρ : (0 : ℝ) ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (s₀ : S) (q : PMF S) :
    noisyRevisionPMF 0 η hρ hη s₀ q = PMF.pure s₀ := by
  ext s
  simp only [noisyRevisionPMF_apply, sub_zero, ENNReal.ofReal_one, one_mul, zero_mul,
    ENNReal.ofReal_zero, add_zero]

private lemma noisyRevisionPMF_full_reset (hρ : (1 : ℝ) ∈ Set.Icc 0 1)
    (hη : (1 : ℝ) ∈ Set.Icc 0 1) (s₀ : S) (q : PMF S) :
    noisyRevisionPMF 1 1 hρ hη s₀ q = uniformStrategyPMF S := by
  ext s
  simp only [noisyRevisionPMF_apply, sub_self, mul_one, mul_zero, ENNReal.ofReal_zero,
    ENNReal.ofReal_one, zero_mul, one_mul, zero_add, add_zero]

private lemma noisyRevisionPMF_apply_pos {ρ η : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1)
    (hρ_pos : 0 < ρ) (hη_pos : 0 < η) (s₀ : S) (q : PMF S) (s : S) :
    0 < noisyRevisionPMF ρ η hρ hη s₀ q s := by
  rw [noisyRevisionPMF_apply]
  exact lt_of_lt_of_le
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (mul_pos hρ_pos hη_pos)).ne'
      (uniformStrategyPMF_apply_pos S s).ne')
    (le_add_self.trans le_self_add)

/-- At $\rho = 0$, `agentPartnerImitationPMF` collapses to `PMF.pure (cfg a)`. -/
theorem agentPartnerImitationPMF_zero_rev (A : Matrix S S ℝ) (η : ℝ) (hρ : (0 : ℝ) ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (cfg : α → S) (opp : α → α) (a : α) :
    agentPartnerImitationPMF A 0 η hρ hη cfg opp a = PMF.pure (cfg a) :=
  noisyRevisionPMF_zero_rev η hρ hη (cfg a) _

/-- Full-noise single-agent reset ($\rho = 1, \eta = 1$) for `agentPartnerImitationPMF`. -/
theorem agentPartnerImitationPMF_full_reset (A : Matrix S S ℝ) (hρ : (1 : ℝ) ∈ Set.Icc 0 1)
    (hη : (1 : ℝ) ∈ Set.Icc 0 1) (cfg : α → S) (opp : α → α) (a : α) :
    agentPartnerImitationPMF A 1 1 hρ hη cfg opp a = uniformStrategyPMF S :=
  noisyRevisionPMF_full_reset hρ hη (cfg a) _

/-- Under $\rho > 0$ and $\eta > 0$, `agentPartnerImitationPMF` is strictly positive on $S$. -/
theorem agentPartnerImitationPMF_apply_pos (A : Matrix S S ℝ) {ρ η : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hρ_pos : 0 < ρ) (hη_pos : 0 < η) (cfg : α → S) (opp : α → α)
    (a : α) (s : S) :
    0 < agentPartnerImitationPMF A ρ η hρ hη cfg opp a s :=
  noisyRevisionPMF_apply_pos hρ hη hρ_pos hη_pos (cfg a) _ s

end SingleAgentPartnerRegimes

variable {α S : Type*} [Fintype α] [Fintype S] [Nonempty S]

/-- At $\rho = 0$, `agentImitationPMF` collapses to `PMF.pure (cfg a)`. -/
theorem agentImitationPMF_zero_rev (A : Matrix S S ℝ) (η : ℝ) (hρ : (0 : ℝ) ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (cfg : α → S) (opp : α → α) (a : α) :
    agentImitationPMF A 0 η hρ hη hcard cfg opp a = PMF.pure (cfg a) :=
  noisyRevisionPMF_zero_rev η hρ hη (cfg a) _

/-- Zero-revision stasis ($\rho = 0$): `imitationStepPMF` equals `PMF.pure cfg`. -/
theorem imitationStepPMF_zero_rev (A : Matrix S S ℝ) (η : ℝ) (hρ : (0 : ℝ) ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (cfg : α → S) :
    imitationStepPMF A 0 η hρ hη hcard cfg = PMF.pure cfg := by
  rw [imitationStepPMF_def]
  simp_rw [agentImitationPMF_zero_rev, prodPMF_pure, PMF.bind_const]

/-- Zero-revision stasis ($\rho = 0$): `partnerImitationStepPMF` equals `PMF.pure cfg`. -/
theorem partnerImitationStepPMF_zero_rev (A : Matrix S S ℝ) (η : ℝ) (hρ : (0 : ℝ) ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (cfg : α → S) :
    partnerImitationStepPMF A 0 η hρ hη hcard cfg = PMF.pure cfg := by
  rw [partnerImitationStepPMF_def]
  simp_rw [agentPartnerImitationPMF_zero_rev, prodPMF_pure, PMF.bind_const]

/-- Zero-revision trajectory stasis ($\rho = 0$): `imitationTrajectoryPMF` equals `PMF.pure cfg₀`
for all $t \in \mathbb{N}$. -/
theorem imitationTrajectoryPMF_zero_rev (A : Matrix S S ℝ) (η : ℝ) (hρ : (0 : ℝ) ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (cfg₀ : α → S) (t : ℕ) :
    imitationTrajectoryPMF A 0 η hρ hη hcard cfg₀ t = PMF.pure cfg₀ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [imitationTrajectoryPMF_succ, ih, PMF.pure_bind, imitationStepPMF_zero_rev]

/-- At full conditional mutation ($\eta = 1$), `imitationStepPMF` is independent of $A$. -/
theorem imitationStepPMF_one_noise_eq (A B : Matrix S S ℝ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : (1 : ℝ) ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (cfg : α → S) :
    imitationStepPMF A ρ 1 hρ hη hcard cfg = imitationStepPMF B ρ 1 hρ hη hcard cfg := by
  have hagent : ∀ opp a,
      agentImitationPMF A ρ 1 hρ hη hcard cfg opp a =
        agentImitationPMF B ρ 1 hρ hη hcard cfg opp a := fun opp a ↦ by
    ext s; simp only [agentImitationPMF_apply, sub_self, mul_zero, ENNReal.ofReal_zero, zero_mul]
  simp_rw [imitationStepPMF_def, hagent]

/-- At full conditional mutation ($\eta = 1$), `partnerImitationStepPMF` is independent of $A$. -/
theorem partnerImitationStepPMF_one_noise_eq (A B : Matrix S S ℝ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : (1 : ℝ) ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (cfg : α → S) :
    partnerImitationStepPMF A ρ 1 hρ hη hcard cfg =
      partnerImitationStepPMF B ρ 1 hρ hη hcard cfg := by
  have hagent : ∀ opp a,
      agentPartnerImitationPMF A ρ 1 hρ hη cfg opp a =
        agentPartnerImitationPMF B ρ 1 hρ hη cfg opp a := fun opp a ↦ by
    ext s
    simp only [agentPartnerImitationPMF_apply, sub_self, mul_zero, ENNReal.ofReal_zero, zero_mul]
  simp_rw [partnerImitationStepPMF_def, hagent]

/-- Full-noise single-agent reset ($\rho = 1, \eta = 1$) for `agentImitationPMF`. -/
theorem agentImitationPMF_full_reset (A : Matrix S S ℝ) (hρ : (1 : ℝ) ∈ Set.Icc 0 1)
    (hη : (1 : ℝ) ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (cfg : α → S) (opp : α → α)
    (a : α) :
    agentImitationPMF A 1 1 hρ hη hcard cfg opp a = uniformStrategyPMF S :=
  noisyRevisionPMF_full_reset hρ hη (cfg a) _

/-- Full-noise uniform reset ($\rho = 1, \eta = 1$): `imitationStepPMF` equals the uniform product
law over $S^\alpha$, independent of $A$ and $\mathrm{cfg}$. -/
theorem imitationStepPMF_full_reset (A : Matrix S S ℝ) (hρ : (1 : ℝ) ∈ Set.Icc 0 1)
    (hη : (1 : ℝ) ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (cfg : α → S) :
    imitationStepPMF A 1 1 hρ hη hcard cfg =
      ProbabilityTheory.prodPMF (fun _ : α ↦ uniformStrategyPMF S) := by
  rw [imitationStepPMF_def]; simp_rw [agentImitationPMF_full_reset, PMF.bind_const]

/-- Full-noise uniform reset ($\rho = 1, \eta = 1$): `partnerImitationStepPMF` equals the uniform
product law over $S^\alpha$, independent of $A$ and $\mathrm{cfg}$. -/
theorem partnerImitationStepPMF_full_reset (A : Matrix S S ℝ) (hρ : (1 : ℝ) ∈ Set.Icc 0 1)
    (hη : (1 : ℝ) ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (cfg : α → S) :
    partnerImitationStepPMF A 1 1 hρ hη hcard cfg =
      ProbabilityTheory.prodPMF (fun _ : α ↦ uniformStrategyPMF S) := by
  rw [partnerImitationStepPMF_def]; simp_rw [agentPartnerImitationPMF_full_reset, PMF.bind_const]

/-- Under $\rho > 0$ and $\eta > 0$, `agentImitationPMF` is strictly positive at every $s \in S$. -/
theorem agentImitationPMF_apply_pos (A : Matrix S S ℝ) {ρ η : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hρ_pos : 0 < ρ) (hη_pos : 0 < η) (hcard : 2 ≤ Fintype.card α)
    (cfg : α → S) (opp : α → α) (a : α) (s : S) :
    0 < agentImitationPMF A ρ η hρ hη hcard cfg opp a s :=
  noisyRevisionPMF_apply_pos hρ hη hρ_pos hη_pos (cfg a) _ s

private lemma bind_apply_pos_of_pos {ι κ : Type*} {p : PMF ι} {f : ι → PMF κ} {b : κ} {a : ι}
    (ha : 0 < p a) (hb : 0 < f a b) : 0 < p.bind f b :=
  pos_iff_ne_zero.mpr <| (PMF.mem_support_iff _ _).mp <|
    (PMF.mem_support_bind_iff p f b).mpr
      ⟨a, (PMF.mem_support_iff _ _).mpr ha.ne', (PMF.mem_support_iff _ _).mpr hb.ne'⟩

/-- Strict one-step positivity of `imitationStepPMF` when $\rho > 0$ and $\eta > 0$. -/
theorem imitationStepPMF_apply_pos (A : Matrix S S ℝ) {ρ η : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hρ_pos : 0 < ρ) (hη_pos : 0 < η) (hcard : 2 ≤ Fintype.card α)
    (cfg cfg' : α → S) :
    0 < imitationStepPMF A ρ η hρ hη hcard cfg cfg' := by
  obtain ⟨opp₀, hopp₀⟩ := exists_forall_ne_of_two_le_card hcard
  rw [imitationStepPMF_def]
  refine bind_apply_pos_of_pos ((interactionProfilePMF_apply_pos_iff hcard).mpr hopp₀) ?_
  rw [ProbabilityTheory.prodPMF_apply, pos_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun a _ ↦
    (agentImitationPMF_apply_pos A hρ hη hρ_pos hη_pos hcard cfg opp₀ a (cfg' a)).ne'

/-- Strict one-step positivity of `partnerImitationStepPMF` when $\rho > 0$ and $\eta > 0$. -/
theorem partnerImitationStepPMF_apply_pos (A : Matrix S S ℝ) {ρ η : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hρ_pos : 0 < ρ) (hη_pos : 0 < η) (hcard : 2 ≤ Fintype.card α)
    (cfg cfg' : α → S) :
    0 < partnerImitationStepPMF A ρ η hρ hη hcard cfg cfg' := by
  obtain ⟨opp₀, hopp₀⟩ := exists_forall_ne_of_two_le_card hcard
  rw [partnerImitationStepPMF_def]
  refine bind_apply_pos_of_pos ((interactionProfilePMF_apply_pos_iff hcard).mpr hopp₀) ?_
  rw [ProbabilityTheory.prodPMF_apply, pos_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun a _ ↦
    (agentPartnerImitationPMF_apply_pos A hρ hη hρ_pos hη_pos cfg opp₀ a (cfg' a)).ne'

/-- Along any multi-step trajectory with $\rho > 0$ and $\eta > 0$, every configuration carries
strictly positive probability at all positive times $t + 1$. -/
theorem imitationTrajectoryPMF_succ_apply_pos (A : Matrix S S ℝ) {ρ η : ℝ}
    (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (hρ_pos : 0 < ρ) (hη_pos : 0 < η)
    (hcard : 2 ≤ Fintype.card α) (cfg₀ : α → S) (t : ℕ) (cfg' : α → S) :
    0 < imitationTrajectoryPMF A ρ η hρ hη hcard cfg₀ (t + 1) cfg' := by
  classical
  obtain ⟨cfg, hcfg⟩ :=
    (imitationTrajectoryPMF A ρ η hρ hη hcard cfg₀ t).isProbDist_toProbDist.exists_pos
  rw [PMF.toProbDist_apply] at hcfg
  have hμ_pos : 0 < imitationTrajectoryPMF A ρ η hρ hη hcard cfg₀ t cfg :=
    pos_iff_ne_zero.mpr fun hz ↦ by simp [hz] at hcfg
  rw [imitationTrajectoryPMF_succ]
  exact bind_apply_pos_of_pos hμ_pos
    (imitationStepPMF_apply_pos A hρ hη hρ_pos hη_pos hcard cfg cfg')

/-- Noiseless monomorphic absorption ($\eta = 0$) for `imitationStepPMF`. -/
theorem imitationStepPMF_zero_noise_const (A : Matrix S S ℝ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : (0 : ℝ) ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (s₀ : S) :
    imitationStepPMF A ρ 0 hρ hη hcard (fun _ ↦ s₀) = PMF.pure (fun _ ↦ s₀) := by
  have hagent : ∀ opp a,
      agentImitationPMF A ρ 0 hρ hη hcard (fun _ ↦ s₀) opp a = PMF.pure s₀ := by
    intro opp a; ext s
    have hsum : ENNReal.ofReal (1 - ρ) + ENNReal.ofReal ρ = 1 := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hρ.2) hρ.1, sub_add_cancel, ENNReal.ofReal_one]
    have hconst :
        (fun b : α ↦ imitateChoice s₀ s₀ (realizedPayoff A (fun _ ↦ s₀) opp a)
          (realizedPayoff A (fun _ ↦ s₀) opp b)) = Function.const α s₀ :=
      funext fun _ ↦ imitateChoice_self s₀ _ _
    simp only [agentImitationPMF_apply, mul_zero, ENNReal.ofReal_zero, zero_mul, add_zero,
      sub_zero, mul_one, hconst, PMF.map_const]
    rw [← add_mul, hsum, one_mul]
  rw [imitationStepPMF_def]
  simp_rw [hagent, prodPMF_pure, PMF.bind_const]

/-- Noiseless monomorphic absorption ($\eta = 0$) for `partnerImitationStepPMF`. -/
theorem partnerImitationStepPMF_zero_noise_const (A : Matrix S S ℝ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) (hη : (0 : ℝ) ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (s₀ : S) :
    partnerImitationStepPMF A ρ 0 hρ hη hcard (fun _ ↦ s₀) = PMF.pure (fun _ ↦ s₀) := by
  have hagent : ∀ (opp : α → α) (a : α),
      agentPartnerImitationPMF A ρ 0 hρ hη (fun _ ↦ s₀) opp a = PMF.pure s₀ := by
    intro opp a; ext s
    have hsum : ENNReal.ofReal (1 - ρ) + ENNReal.ofReal ρ = 1 := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hρ.2) hρ.1, sub_add_cancel, ENNReal.ofReal_one]
    simp only [agentPartnerImitationPMF_apply, mul_zero, ENNReal.ofReal_zero, zero_mul, add_zero,
      sub_zero, mul_one, imitateChoice_self]
    rw [← add_mul, hsum, one_mul]
  rw [partnerImitationStepPMF_def]
  simp_rw [hagent, prodPMF_pure, PMF.bind_const]

/-- Noiseless trajectory absorption ($\eta = 0$) from a monomorphic configuration `fun _ ↦ s₀`. -/
theorem imitationTrajectoryPMF_zero_noise_const (A : Matrix S S ℝ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) (hη : (0 : ℝ) ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (s₀ : S)
    (t : ℕ) :
    imitationTrajectoryPMF A ρ 0 hρ hη hcard (fun _ ↦ s₀) t = PMF.pure (fun _ ↦ s₀) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [imitationTrajectoryPMF_succ, ih, PMF.pure_bind, imitationStepPMF_zero_noise_const]

/-- At $\eta = 0$, every symmetric profile (`IsSymmetricProfile cfg`) is an absorbing fixed point
of `imitationStepPMF`. -/
theorem imitationStepPMF_zero_noise_of_isSymmetricProfile (A : Matrix S S ℝ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) (hη : (0 : ℝ) ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α)
    {cfg : α → S} (hcfg : IsSymmetricProfile cfg) :
    imitationStepPMF A ρ 0 hρ hη hcard cfg = PMF.pure cfg := by
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨s₀, rfl⟩ := hcfg.exists_const_eq
  exact imitationStepPMF_zero_noise_const A ρ hρ hη hcard s₀

/-- At $\eta = 0$, every symmetric profile (`IsSymmetricProfile cfg`) is an absorbing fixed point
of `partnerImitationStepPMF`. -/
theorem partnerImitationStepPMF_zero_noise_of_isSymmetricProfile (A : Matrix S S ℝ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) (hη : (0 : ℝ) ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α)
    {cfg : α → S} (hcfg : IsSymmetricProfile cfg) :
    partnerImitationStepPMF A ρ 0 hρ hη hcard cfg = PMF.pure cfg := by
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨s₀, rfl⟩ := hcfg.exists_const_eq
  exact partnerImitationStepPMF_zero_noise_const A ρ hρ hη hcard s₀

/-- Positive-noise escape from monomorphic states: when $\rho > 0$, $\eta > 0$, and $|S| \ge 2$,
`imitationStepPMF` from `fun _ ↦ s₀` differs from `PMF.pure (fun _ ↦ s₀)`. -/
theorem imitationStepPMF_const_ne_pure_of_pos (A : Matrix S S ℝ) {ρ η : ℝ}
    (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (hρ_pos : 0 < ρ) (hη_pos : 0 < η)
    (hcard : 2 ≤ Fintype.card α) (hS : 2 ≤ Fintype.card S) (s₀ : S) :
    imitationStepPMF A ρ η hρ hη hcard (fun _ ↦ s₀) ≠ PMF.pure (fun _ ↦ s₀) := by
  have hnt : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp hS
  obtain ⟨s₁, hs₁⟩ := exists_ne s₀
  obtain ⟨a₀⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hcfg_ne : (fun _ : α ↦ s₁) ≠ (fun _ : α ↦ s₀) := fun heq ↦ hs₁ (congrFun heq a₀)
  intro heq
  have hpos := imitationStepPMF_apply_pos A hρ hη hρ_pos hη_pos hcard (fun _ ↦ s₀) (fun _ ↦ s₁)
  rw [heq, PMF.pure_apply_of_ne _ _ hcfg_ne] at hpos
  exact lt_irrefl 0 hpos

/-- Positive-noise escape from monomorphic states for `partnerImitationStepPMF`. -/
theorem partnerImitationStepPMF_const_ne_pure_of_pos (A : Matrix S S ℝ) {ρ η : ℝ}
    (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (hρ_pos : 0 < ρ) (hη_pos : 0 < η)
    (hcard : 2 ≤ Fintype.card α) (hS : 2 ≤ Fintype.card S) (s₀ : S) :
    partnerImitationStepPMF A ρ η hρ hη hcard (fun _ ↦ s₀) ≠ PMF.pure (fun _ ↦ s₀) := by
  have hnt : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp hS
  obtain ⟨s₁, hs₁⟩ := exists_ne s₀
  obtain ⟨a₀⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hcfg_ne : (fun _ : α ↦ s₁) ≠ (fun _ : α ↦ s₀) := fun heq ↦ hs₁ (congrFun heq a₀)
  intro heq
  have hpos :=
    partnerImitationStepPMF_apply_pos A hρ hη hρ_pos hη_pos hcard (fun _ ↦ s₀) (fun _ ↦ s₁)
  rw [heq, PMF.pure_apply_of_ne _ _ hcfg_ne] at hpos
  exact lt_irrefl 0 hpos

end RegimesAndErgodicity

/-! ### 5. Positive-affine payoff invariance and negative-scale sharpness -/

section AffineInvarianceAndSharpness

/-- Positive-affine payoff rescaling $A_{ij} \mapsto c A_{ij} + d$ ($c > 0$) leaves
`agentPartnerImitationPMF` unchanged. -/
theorem agentPartnerImitationPMF_affine {α S : Type*} [Fintype S] [Nonempty S]
    (A : Matrix S S ℝ) {c : ℝ} (hc : 0 < c) (d : ℝ) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (cfg : α → S) (opp : α → α) (a : α) :
    agentPartnerImitationPMF (Matrix.of fun i j ↦ c * A i j + d) ρ η hρ hη cfg opp a =
      agentPartnerImitationPMF A ρ η hρ hη cfg opp a := by
  ext s
  simp only [agentPartnerImitationPMF_apply, realizedPayoff_apply, Matrix.of_apply,
    imitateChoice_affine hc d]

section AffineInvariance

variable {α S : Type*} [Fintype α] [Fintype S] [Nonempty S]

/-- Positive-affine payoff rescaling $A_{ij} \mapsto c A_{ij} + d$ ($c > 0$) leaves
`agentImitationPMF` unchanged. -/
theorem agentImitationPMF_affine (A : Matrix S S ℝ) {c : ℝ} (hc : 0 < c) (d : ℝ) (ρ η : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α)
    (cfg : α → S) (opp : α → α) (a : α) :
    agentImitationPMF (Matrix.of fun i j ↦ c * A i j + d) ρ η hρ hη hcard cfg opp a =
      agentImitationPMF A ρ η hρ hη hcard cfg opp a := by
  ext s
  simp only [agentImitationPMF_apply, realizedPayoff_apply, Matrix.of_apply]
  simp_rw [imitateChoice_affine hc d]

/-- Positive-affine payoff rescaling $A_{ij} \mapsto c A_{ij} + d$ ($c > 0$) leaves
`imitationStepPMF` unchanged. -/
theorem imitationStepPMF_affine (A : Matrix S S ℝ) {c : ℝ} (hc : 0 < c) (d : ℝ) (ρ η : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (cfg : α → S) :
    imitationStepPMF (Matrix.of fun i j ↦ c * A i j + d) ρ η hρ hη hcard cfg =
      imitationStepPMF A ρ η hρ hη hcard cfg := by
  simp_rw [imitationStepPMF_def, agentImitationPMF_affine A hc d]

/-- Positive-affine payoff rescaling $A_{ij} \mapsto c A_{ij} + d$ ($c > 0$) leaves
`partnerImitationStepPMF` unchanged. -/
theorem partnerImitationStepPMF_affine (A : Matrix S S ℝ) {c : ℝ} (hc : 0 < c) (d : ℝ)
    (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α)
    (cfg : α → S) :
    partnerImitationStepPMF (Matrix.of fun i j ↦ c * A i j + d) ρ η hρ hη hcard cfg =
      partnerImitationStepPMF A ρ η hρ hη hcard cfg := by
  simp_rw [partnerImitationStepPMF_def, agentPartnerImitationPMF_affine A hc d]

/-- Positive-affine payoff rescaling $A_{ij} \mapsto c A_{ij} + d$ ($c > 0$) leaves
`imitationTrajectoryPMF` unchanged at every step $t \in \mathbb{N}$. -/
theorem imitationTrajectoryPMF_affine (A : Matrix S S ℝ) {c : ℝ} (hc : 0 < c) (d : ℝ)
    (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α)
    (cfg₀ : α → S) (t : ℕ) :
    imitationTrajectoryPMF (Matrix.of fun i j ↦ c * A i j + d) ρ η hρ hη hcard cfg₀ t =
      imitationTrajectoryPMF A ρ η hρ hη hcard cfg₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [imitationTrajectoryPMF_succ, imitationTrajectoryPMF_succ, ih]
    congr 1
    funext cfg
    exact imitationStepPMF_affine A hc d ρ η hρ hη hcard cfg

end AffineInvariance

/-- Explicit $2 \times 2$ row-constant strict-dominance matrix on `Fin 2`: strategy $0$ yields $0$
and strategy $1$ yields $1$ against every opponent strategy. -/
def dominanceMatrixFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 0 else 1

/-- Definitional formula for `dominanceMatrixFin2`. -/
theorem dominanceMatrixFin2_def :
    dominanceMatrixFin2 = Matrix.of fun (i _ : Fin 2) ↦ if i = 0 then (0 : ℝ) else 1 := by
  rfl

/-- Entrywise evaluation of `dominanceMatrixFin2`. -/
@[simp, grind =]
theorem dominanceMatrixFin2_apply (i j : Fin 2) :
    dominanceMatrixFin2 i j = if i = 0 then 0 else 1 := by
  rfl

private lemma uniformOtherPMF_fin2_zero (hcard : 2 ≤ Fintype.card (Fin 2)) :
    uniformOtherPMF hcard (0 : Fin 2) = PMF.pure 1 := by
  ext b
  match b with
  | 0 => simp
  | 1 =>
    rw [uniformOtherPMF_apply_of_ne hcard (by decide), Fintype.card_fin]
    norm_num

private lemma uniformOtherPMF_fin2_one (hcard : 2 ≤ Fintype.card (Fin 2)) :
    uniformOtherPMF hcard (1 : Fin 2) = PMF.pure 0 := by
  ext b
  match b with
  | 0 =>
    rw [uniformOtherPMF_apply_of_ne hcard (by decide), Fintype.card_fin]
    norm_num
  | 1 => simp

private lemma map_eval_zero_imitationStepPMF_of_const {M : Matrix (Fin 2) (Fin 2) ℝ} {ρ η : ℝ}
    {v : ℝ≥0∞} (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card (Fin 2))
    (hv : ∀ opp, agentImitationPMF M ρ η hρ hη hcard id opp 0 1 = v) :
    ((imitationStepPMF M ρ η hρ hη hcard id).map (fun cfg' ↦ cfg' 0) 1) = v := by
  rw [imitationStepPMF_def, PMF.map_bind]
  simp_rw [ProbabilityTheory.map_eval_prodPMF]
  rw [PMF.bind_apply]
  have hcongr :
      (fun opp : Fin 2 → Fin 2 ↦
        interactionProfilePMF hcard opp * agentImitationPMF M ρ η hρ hη hcard id opp 0 1) =
      fun opp ↦ interactionProfilePMF hcard opp * v := by funext opp; rw [hv opp]
  rw [hcongr, ENNReal.tsum_mul_right, (interactionProfilePMF hcard).tsum_coe, one_mul]

private lemma map_eval_zero_imitationStepPMF_dominanceMatrixFin2 {ρ η : ℝ}
    (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card (Fin 2)) :
    ((imitationStepPMF dominanceMatrixFin2 ρ η hρ hη hcard id).map (fun cfg' ↦ cfg' 0) 1) =
      ENNReal.ofReal (ρ * η) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal (ρ * (1 - η)) :=
  map_eval_zero_imitationStepPMF_of_const hρ hη hcard fun opp ↦ by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [agentImitationPMF_apply, uniformOtherPMF_fin2_zero hcard, PMF.pure_map]
    simp only [id_eq, realizedPayoff_apply, dominanceMatrixFin2_apply, ↓reduceIte,
      ite_eq_right h10, imitateChoice_of_lt _ _ zero_lt_one, PMF.pure_apply_self,
      PMF.pure_apply_of_ne (0 : Fin 2) 1 h10, mul_zero, zero_add, mul_one,
      uniformStrategyPMF_apply, Fintype.card_fin, Nat.cast_ofNat]

private lemma map_eval_zero_imitationStepPMF_neg_dominanceMatrixFin2 {ρ η : ℝ}
    (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card (Fin 2)) :
    ((imitationStepPMF (-dominanceMatrixFin2) ρ η hρ hη hcard id).map (fun cfg' ↦ cfg' 0) 1) =
      ENNReal.ofReal (ρ * η) * (2 : ℝ≥0∞)⁻¹ :=
  map_eval_zero_imitationStepPMF_of_const hρ hη hcard fun opp ↦ by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hle : (-1 : ℝ) ≤ -0 := by norm_num
    rw [agentImitationPMF_apply, uniformOtherPMF_fin2_zero hcard, PMF.pure_map]
    simp only [id_eq, realizedPayoff_apply, Matrix.neg_apply, dominanceMatrixFin2_apply,
      ↓reduceIte, ite_eq_right h10, imitateChoice_of_le _ _ hle,
      PMF.pure_apply_of_ne (0 : Fin 2) 1 h10, mul_zero, zero_add, add_zero,
      uniformStrategyPMF_apply, Fintype.card_fin, Nat.cast_ofNat]

/-- Sharpness of `0 < c` in `imitationStepPMF_affine`: negating `dominanceMatrixFin2` ($c = -1 < 0$)
strictly alters `imitationStepPMF` at `id : Fin 2 → Fin 2` whenever $\rho > 0$ and $\eta < 1$. -/
theorem imitationStepPMF_neg_dominanceMatrixFin2_ne {ρ η : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hρ_pos : 0 < ρ) (hη_lt : η < 1)
    (hcard : 2 ≤ Fintype.card (Fin 2)) :
    imitationStepPMF (-dominanceMatrixFin2) ρ η hρ hη hcard id ≠
      imitationStepPMF dominanceMatrixFin2 ρ η hρ hη hcard id := by
  intro heq
  have hmap := congrArg (fun p : PMF (Fin 2 → Fin 2) ↦ p.map (fun cfg' ↦ cfg' 0) 1) heq
  rw [map_eval_zero_imitationStepPMF_neg_dominanceMatrixFin2,
    map_eval_zero_imitationStepPMF_dominanceMatrixFin2] at hmap
  have hfin : ENNReal.ofReal (ρ * η) * (2 : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))
  have hpos : 0 < ENNReal.ofReal (ρ * (1 - η)) :=
    ENNReal.ofReal_pos.mpr (mul_pos hρ_pos (sub_pos.mpr hη_lt))
  exact (ENNReal.lt_add_right hfin hpos.ne').ne hmap

/-- At noiseless full revision ($\rho = 1, \eta = 0$), `imitationStepPMF` for `dominanceMatrixFin2`
at `id : Fin 2 → Fin 2` equals `PMF.pure (fun _ ↦ 1)`. -/
theorem imitationStepPMF_dominanceMatrixFin2_one_zero (hρ : (1 : ℝ) ∈ Set.Icc 0 1)
    (hη : (0 : ℝ) ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card (Fin 2)) :
    imitationStepPMF dominanceMatrixFin2 1 0 hρ hη hcard id = PMF.pure (fun _ ↦ 1) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hagent : ∀ opp a,
      agentImitationPMF dominanceMatrixFin2 1 0 hρ hη hcard id opp a = PMF.pure 1 := by
    intro opp a; ext s
    match a with
    | 0 =>
      rw [agentImitationPMF_apply, uniformOtherPMF_fin2_zero hcard, PMF.pure_map]
      simp only [sub_self, mul_zero, sub_zero, mul_one, ENNReal.ofReal_zero, ENNReal.ofReal_one,
        zero_mul, one_mul, zero_add, id_eq, realizedPayoff_apply, dominanceMatrixFin2_apply,
        ↓reduceIte, ite_eq_right h10, imitateChoice_of_lt _ _ zero_lt_one]
    | 1 =>
      rw [agentImitationPMF_apply, uniformOtherPMF_fin2_one hcard, PMF.pure_map]
      simp only [sub_self, mul_zero, sub_zero, mul_one, ENNReal.ofReal_zero, ENNReal.ofReal_one,
        zero_mul, one_mul, zero_add, id_eq, realizedPayoff_apply, dominanceMatrixFin2_apply,
        ↓reduceIte, ite_eq_right h10, imitateChoice_of_le _ _ zero_le_one]
  rw [imitationStepPMF_def]
  simp_rw [hagent, prodPMF_pure, PMF.bind_const]

/-- At noiseless full revision ($\rho = 1, \eta = 0$), `imitationStepPMF` for
`-dominanceMatrixFin2` at `id : Fin 2 → Fin 2` equals `PMF.pure (fun _ ↦ 0)`. -/
theorem imitationStepPMF_neg_dominanceMatrixFin2_one_zero (hρ : (1 : ℝ) ∈ Set.Icc 0 1)
    (hη : (0 : ℝ) ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card (Fin 2)) :
    imitationStepPMF (-dominanceMatrixFin2) 1 0 hρ hη hcard id = PMF.pure (fun _ ↦ 0) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hle : (-1 : ℝ) ≤ -0 := by norm_num
  have hlt : (-1 : ℝ) < -0 := by norm_num
  have hagent : ∀ opp a,
      agentImitationPMF (-dominanceMatrixFin2) 1 0 hρ hη hcard id opp a = PMF.pure 0 := by
    intro opp a; ext s
    match a with
    | 0 =>
      rw [agentImitationPMF_apply, uniformOtherPMF_fin2_zero hcard, PMF.pure_map]
      simp only [sub_self, mul_zero, sub_zero, mul_one, ENNReal.ofReal_zero, ENNReal.ofReal_one,
        zero_mul, one_mul, zero_add, id_eq, realizedPayoff_apply, Matrix.neg_apply,
        dominanceMatrixFin2_apply, ↓reduceIte, ite_eq_right h10, imitateChoice_of_le _ _ hle]
    | 1 =>
      rw [agentImitationPMF_apply, uniformOtherPMF_fin2_one hcard, PMF.pure_map]
      simp only [sub_self, mul_zero, sub_zero, mul_one, ENNReal.ofReal_zero, ENNReal.ofReal_one,
        zero_mul, one_mul, zero_add, id_eq, realizedPayoff_apply, Matrix.neg_apply,
        dominanceMatrixFin2_apply, ↓reduceIte, ite_eq_right h10, imitateChoice_of_lt _ _ hlt]
  rw [imitationStepPMF_def]
  simp_rw [hagent, prodPMF_pure, PMF.bind_const]

end AffineInvarianceAndSharpness

/-! ### 6. Coincidence of resampled-opponent and partner imitation -/

section ProtocolCoincidence

/-- Product-kernel Fubini factorization for `ProbabilityTheory.prodPMF`: averaging an independent
product of coordinate kernels $K_a(\omega(a))$ against $\omega \sim \bigotimes_a P_a$ equals the
independent product of the marginal mixtures $(P_a).\mathrm{bind}(K_a)$. -/
theorem prodPMF_bind_prodPMF {α : Type*} {β γ : α → Type*} [Fintype α] [∀ a, Fintype (β a)]
    [∀ a, Fintype (γ a)] (P : ∀ a, PMF (β a)) (K : ∀ a, β a → PMF (γ a)) :
    ((ProbabilityTheory.prodPMF P).bind fun ω ↦
      ProbabilityTheory.prodPMF fun a ↦ K a (ω a)) =
      ProbabilityTheory.prodPMF fun a ↦ (P a).bind (K a) := by
  classical
  ext g
  rw [PMF.bind_apply, tsum_fintype, ProbabilityTheory.prodPMF_apply]
  simp_rw [ProbabilityTheory.prodPMF_apply, ← Finset.prod_mul_distrib, PMF.bind_apply,
    tsum_fintype]
  exact (Fintype.prod_sum fun a b ↦ P a b * K a b (g a)).symm

/-- Under row-constant payoffs ($\forall i\, j\, k,\, A_{ij} = A_{ik}$), realized payoffs depend
only on each agent's own strategy and are independent of $\mathrm{opp}$. -/
theorem realizedPayoff_eq_diag_of_row_const {α S : Type*} {A : Matrix S S ℝ}
    (hrow : ∀ i j k : S, A i j = A i k) (cfg : α → S) (opp : α → α) (a : α) :
    realizedPayoff A cfg opp a = A (cfg a) (cfg a) :=
  hrow (cfg a) (cfg (opp a)) (cfg a)

/-- Row-only payoff coincidence for ALL finite populations ($|\alpha| \ge 2$): whenever every row
of $A$ is constant, `imitationStepPMF` and `partnerImitationStepPMF` coincide identically. -/
theorem imitationStepPMF_eq_partnerImitationStepPMF_of_row_const {α S : Type*} [Fintype α]
    [Fintype S] [Nonempty S] {A : Matrix S S ℝ} (hrow : ∀ i j k : S, A i j = A i k) (ρ η : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α)
    (cfg : α → S) :
    imitationStepPMF A ρ η hρ hη hcard cfg =
      partnerImitationStepPMF A ρ η hρ hη hcard cfg := by
  let K : α → α → PMF S := fun a b ↦
    noisyRevisionPMF ρ η hρ hη (cfg a)
      (PMF.pure (imitateChoice (cfg a) (cfg b) (A (cfg a) (cfg a)) (A (cfg b) (cfg b))))
  have hpar : ∀ opp a, agentPartnerImitationPMF A ρ η hρ hη cfg opp a = K a (opp a) := by
    intro opp a; ext s
    simp only [agentPartnerImitationPMF_apply, K, noisyRevisionPMF_apply,
      realizedPayoff_eq_diag_of_row_const hrow]
  have hres : ∀ opp a,
      agentImitationPMF A ρ η hρ hη hcard cfg opp a =
        (uniformOtherPMF hcard a).bind (K a) := by
    intro opp a; ext s
    have hsum_nu : ∑ b : α, uniformOtherPMF hcard a b = 1 :=
      (tsum_fintype _).symm.trans (uniformOtherPMF hcard a).tsum_coe
    rw [agentImitationPMF_apply, PMF.bind_apply, tsum_fintype]
    simp only [K, noisyRevisionPMF_apply, realizedPayoff_eq_diag_of_row_const hrow]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_nu, one_mul]
    congr 1
    simp_rw [← mul_assoc, mul_comm (uniformOtherPMF hcard a _) (ENNReal.ofReal _), mul_assoc,
      ← Finset.mul_sum]
    rw [← PMF.bind_pure_comp, PMF.bind_apply, tsum_fintype]
    rfl
  rw [imitationStepPMF_def, partnerImitationStepPMF_def]
  simp_rw [hres, hpar, PMF.bind_const, interactionProfilePMF_def]
  exact (prodPMF_bind_prodPMF (uniformOtherPMF hcard) K).symm

/-- Two-agent protocol coincidence ($|\alpha| = 2$): for EVERY payoff matrix $A$,
`imitationStepPMF` and `partnerImitationStepPMF` coincide identically. -/
theorem imitationStepPMF_eq_partnerImitationStepPMF_of_card_eq_two {α S : Type*} [Fintype α]
    [Fintype S] [Nonempty S] (A : Matrix S S ℝ) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α) (hcard2 : Fintype.card α = 2)
    (cfg : α → S) :
    imitationStepPMF A ρ η hρ hη hcard cfg =
      partnerImitationStepPMF A ρ η hρ hη hcard cfg := by
  classical
  have hunique : ∀ (a b : α), b ≠ a → uniformOtherPMF hcard a = PMF.pure b := by
    intro a b hba; ext c
    by_cases hca : c = a
    · subst hca
      rw [uniformOtherPMF_apply_self, PMF.pure_apply_of_ne _ _ hba.symm]
    · have hcb : c = b := by
        have hpair : (Finset.univ.erase a).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard2]
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hpair
        have hc_mem : c ∈ ({x} : Finset α) := hx ▸ Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩
        have hb_mem : b ∈ ({x} : Finset α) := hx ▸ Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩
        exact (Finset.mem_singleton.mp hc_mem).trans (Finset.mem_singleton.mp hb_mem).symm
      subst hcb
      rw [uniformOtherPMF_apply_of_ne hcard hca, hcard2, PMF.pure_apply_self]
      norm_num
  ext cfg'
  rw [imitationStepPMF_apply, partnerImitationStepPMF_apply]
  refine tsum_congr fun opp ↦ ?_
  by_cases hopp : interactionProfilePMF hcard opp = 0
  · simp only [hopp, zero_mul]
  · have hne : ∀ a, opp a ≠ a :=
      (interactionProfilePMF_apply_pos_iff hcard).mp (pos_iff_ne_zero.mpr hopp)
    congr 1
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [agentImitationPMF_apply, agentPartnerImitationPMF_apply, hunique a (opp a) (hne a),
      PMF.pure_map]

/-- Negative-scale sharpness on `Fin 2` also holds for `partnerImitationStepPMF`. -/
theorem partnerImitationStepPMF_neg_dominanceMatrixFin2_ne {ρ η : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (hη : η ∈ Set.Icc 0 1) (hρ_pos : 0 < ρ) (hη_lt : η < 1)
    (hcard : 2 ≤ Fintype.card (Fin 2)) :
    partnerImitationStepPMF (-dominanceMatrixFin2) ρ η hρ hη hcard id ≠
      partnerImitationStepPMF dominanceMatrixFin2 ρ η hρ hη hcard id := by
  rw [← imitationStepPMF_eq_partnerImitationStepPMF_of_card_eq_two _ _ _ hρ hη hcard
      (Fintype.card_fin 2) _,
    ← imitationStepPMF_eq_partnerImitationStepPMF_of_card_eq_two _ _ _ hρ hη hcard
      (Fintype.card_fin 2) _]
  exact imitationStepPMF_neg_dominanceMatrixFin2_ne hρ hη hρ_pos hη_lt hcard

end ProtocolCoincidence

/-! ### 7. Simplex invariance and product-law evaluation of expected population shares -/

section ExpectedPopulationShare

variable {α S : Type*} [Fintype α] [Fintype S]

/-- Every expected empirical strategy share is nonnegative. -/
theorem expectedPopulationShare_nonneg (μ : PMF (α → S)) (s : S) :
    0 ≤ expectedPopulationShare μ s := by
  classical
  rw [expectedPopulationShare_def]
  exact Finset.sum_nonneg fun cfg _ ↦
    mul_nonneg ENNReal.toReal_nonneg (populationShare_nonneg cfg s)

/-- Every expected empirical strategy share is at most $1$. -/
theorem expectedPopulationShare_le_one (μ : PMF (α → S)) (s : S) :
    expectedPopulationShare μ s ≤ 1 := by
  classical
  rw [expectedPopulationShare_def]
  calc
    ∑ cfg : α → S, (μ cfg).toReal * populationShare cfg s
      ≤ ∑ cfg : α → S, (μ cfg).toReal * 1 :=
        Finset.sum_le_sum fun cfg _ ↦
          mul_le_mul_of_nonneg_left (populationShare_le_one cfg s) ENNReal.toReal_nonneg
    _ = ∑ cfg : α → S, μ.toProbDist cfg := by simp only [mul_one, PMF.toProbDist_apply]
    _ = 1 := μ.isProbDist_toProbDist.sum_eq_one

/-- Over a nonempty finite population $\alpha$, expected empirical population shares sum to $1$. -/
theorem sum_expectedPopulationShare_eq_one [Nonempty α] (μ : PMF (α → S)) :
    ∑ s : S, expectedPopulationShare μ s = 1 := by
  classical
  simp_rw [expectedPopulationShare_def]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_populationShare_eq_one, mul_one, ← PMF.toProbDist_apply]
  exact μ.isProbDist_toProbDist.sum_eq_one

/-- Simplex invariance: over a nonempty finite population $\alpha$, `expectedPopulationShare μ` is
a real-valued probability distribution on $S$ for every $\mu : \mathrm{PMF}(\alpha \to S)$. -/
theorem isProbDist_expectedPopulationShare [Nonempty α] (μ : PMF (α → S)) :
    ProbabilityTheory.IsProbDist (expectedPopulationShare μ) :=
  ProbabilityTheory.isProbDist_iff.mpr
    ⟨expectedPopulationShare_nonneg μ, sum_expectedPopulationShare_eq_one μ⟩

/-- Along any multi-step trajectory `imitationTrajectoryPMF`, the expected empirical population
share vector lies in the standard simplex (`ProbabilityTheory.IsProbDist`) at every step $t$. -/
theorem isProbDist_expectedPopulationShare_imitationTrajectoryPMF [Nonempty S]
    (A : Matrix S S ℝ) (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1)
    (hcard : 2 ≤ Fintype.card α) (cfg₀ : α → S) (t : ℕ) :
    ProbabilityTheory.IsProbDist
      (expectedPopulationShare (imitationTrajectoryPMF A ρ η hρ hη hcard cfg₀ t)) := by
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  exact isProbDist_expectedPopulationShare _

/-- Expected empirical share under `PMF.pure cfg` equals `populationShare cfg`. -/
@[simp, grind =]
theorem expectedPopulationShare_pure (cfg : α → S) (s : S) :
    expectedPopulationShare (PMF.pure cfg) s = populationShare cfg s := by
  classical
  rw [expectedPopulationShare_def, Finset.sum_eq_single cfg]
  · rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
  · intro cfg' _ hne
    rw [PMF.pure_apply_of_ne _ _ hne, ENNReal.toReal_zero, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ cfg) hmem

/-- Under an independent product law $\bigotimes_{a \in \alpha} P_a$ over a finite population
$\alpha$, `expectedPopulationShare` equals $|\alpha|^{-1} \sum_a P_a(s)$. -/
theorem expectedPopulationShare_prodPMF (P : α → PMF S) (s : S) :
    expectedPopulationShare (ProbabilityTheory.prodPMF P) s =
      (∑ a : α, (P a).toProbDist s) / (Fintype.card α : ℝ) := by
  classical
  let μ := ProbabilityTheory.prodPMF P
  have hcount : ∀ cfg : α → S,
      (strategyCount cfg s : ℝ) = ∑ a : α, if cfg a = s then (1 : ℝ) else 0 := by
    intro cfg
    rw [strategyCount_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> norm_num
  have hmarg : ∀ a : α,
      (∑ cfg : α → S, (μ cfg).toReal * if cfg a = s then (1 : ℝ) else 0) =
        (P a).toProbDist s := by
    intro a
    have hmap : (μ.map (fun cfg ↦ cfg a) s).toReal = (P a).toProbDist s := by
      rw [ProbabilityTheory.map_eval_prodPMF P a, PMF.toProbDist_apply]
    have hsum_fin : ∀ cfg ∈ (Finset.univ : Finset (α → S)),
        (if s = cfg a then μ cfg else 0) ≠ ⊤ := by
      intro cfg _
      split_ifs
      · exact μ.apply_ne_top cfg
      · exact ENNReal.zero_ne_top
    rw [← hmap, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum hsum_fin]
    refine Finset.sum_congr rfl fun cfg _ ↦ ?_
    by_cases hcs : s = cfg a
    · rw [ite_eq_left hcs.symm, ite_eq_left hcs, mul_one]
    · rw [ite_eq_right (Ne.symm hcs), ite_eq_right hcs, mul_zero, ENNReal.toReal_zero]
  calc
    expectedPopulationShare μ s
      = ∑ cfg : α → S,
          (μ cfg).toReal * ((∑ a : α, if cfg a = s then (1 : ℝ) else 0) / Fintype.card α) := by
          rw [expectedPopulationShare_def]
          exact Finset.sum_congr rfl fun cfg _ ↦ by rw [populationShare_def, hcount]
    _ = (∑ cfg : α → S, ∑ a : α, (μ cfg).toReal * if cfg a = s then (1 : ℝ) else 0) /
          Fintype.card α := by
          simp_rw [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    _ = (∑ a : α, (P a).toProbDist s) / Fintype.card α := by
          rw [Finset.sum_comm]; simp_rw [hmarg]

/-- Under an i.i.d. product law $P^\alpha$ on nonempty $\alpha$, `expectedPopulationShare` equals
`P.toProbDist s`. -/
theorem expectedPopulationShare_prodPMF_const [Nonempty α] (P : PMF S) (s : S) :
    expectedPopulationShare (ProbabilityTheory.prodPMF (fun _ : α ↦ P)) s = P.toProbDist s := by
  rw [expectedPopulationShare_prodPMF, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Under full-noise uniform reset ($\rho = 1, \eta = 1$), the one-step expected empirical share of
every pure strategy $s \in S$ equals $|S|^{-1}$. -/
theorem expectedPopulationShare_imitationStepPMF_full_reset [Nonempty S] (A : Matrix S S ℝ)
    (hρ : (1 : ℝ) ∈ Set.Icc 0 1) (hη : (1 : ℝ) ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card α)
    (cfg : α → S) (s : S) :
    expectedPopulationShare (imitationStepPMF A 1 1 hρ hη hcard cfg) s =
      (Fintype.card S : ℝ)⁻¹ := by
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  rw [imitationStepPMF_full_reset, expectedPopulationShare_prodPMF_const,
    toProbDist_uniformStrategyPMF]

end ExpectedPopulationShare

end PaperLib.GameTheory
