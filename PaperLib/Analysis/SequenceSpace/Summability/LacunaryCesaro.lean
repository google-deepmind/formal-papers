module

public import PaperLib.Analysis.SequenceSpace.StatisticalConvergence.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Strong Cesàro Convergence, Lacunary Sequences, and the Freedman–Sember–Raphael Theorem

This module develops classical strong Cesàro convergence $N(X)$, asymptotic statistical
convergence $S(X)$, Freedman–Sember–Raphael lacunary index sequences $\theta = (k_r)_{r \ge 0}$,
strong lacunary Cesàro convergence $N_\theta(X)$, lacunary statistical convergence $S_\theta(X)$,
and the Freedman–Sember–Raphael characterization of the inclusions $N(X) \subseteq N_\theta(X)$,
$N_\theta(X) \subseteq N(X)$, and $N_\theta(X) = N(X)$ in terms of
$\liminf_{r \to \infty} k_{r+1} / k_r$ and $\limsup_{r \to \infty} k_{r+1} / k_r$ in `ℝ≥0∞`.

## Main definitions

* **Classical strong Cesàro and statistical convergence**:
  `PaperLib.SequenceSpace.TendstoStrongCesaro`, `PaperLib.SequenceSpace.strongCesaroSpace`,
  `PaperLib.SequenceSpace.TendstoStat`, `PaperLib.SequenceSpace.statSpace`.
* **Lacunary index sequences, blocks, and ratios**:
  `PaperLib.SequenceSpace.IsLacunaryNatSeq`, `PaperLib.SequenceSpace.lacunaryStep`,
  `PaperLib.SequenceSpace.lacunaryInterval`, `PaperLib.SequenceSpace.lacunaryRatio`.
* **Strong lacunary Cesàro and lacunary statistical convergence**:
  `PaperLib.SequenceSpace.TendstoLacunaryCesaro`,
  `PaperLib.SequenceSpace.lacunaryCesaroSpace`, `PaperLib.SequenceSpace.TendstoLacunaryStat`,
  `PaperLib.SequenceSpace.lacunaryStatSpace`.

## Main results

* **Classical inclusions and limit uniqueness**:
  `PaperLib.SequenceSpace.TendstoStrongCesaro.of_tendsto`,
  `PaperLib.SequenceSpace.TendstoStrongCesaro.tendstoStat`,
  `PaperLib.SequenceSpace.strongCesaroSpace_subset_statSpace`,
  `PaperLib.SequenceSpace.TendstoStat.unique`,
  `PaperLib.SequenceSpace.TendstoStrongCesaro.unique`.
* **Block-partition and extended-real ratio lemmas**:
  `PaperLib.SequenceSpace.IsLacunaryNatSeq.card_lacunaryInterval`,
  `PaperLib.SequenceSpace.IsLacunaryNatSeq.disjoint_lacunaryInterval`,
  `PaperLib.SequenceSpace.IsLacunaryNatSeq.biUnion_range_lacunaryInterval`,
  `PaperLib.SequenceSpace.IsLacunaryNatSeq.existsUnique_mem_lacunaryInterval`,
  `PaperLib.SequenceSpace.IsLacunaryNatSeq.one_le_liminf_lacunaryRatio`,
  `PaperLib.SequenceSpace.IsLacunaryNatSeq.liminf_lacunaryRatio_le_limsup`,
  `PaperLib.SequenceSpace.IsLacunaryNatSeq.one_lt_liminf_lacunaryRatio_iff`,
  `PaperLib.SequenceSpace.IsLacunaryNatSeq.limsup_lacunaryRatio_lt_top_iff`.
* **Lacunary inclusions and uniqueness**:
  `PaperLib.SequenceSpace.TendstoLacunaryCesaro.of_tendsto`,
  `PaperLib.SequenceSpace.TendstoLacunaryCesaro.tendstoLacunaryStat`,
  `PaperLib.SequenceSpace.lacunaryCesaroSpace_subset_lacunaryStatSpace`,
  `PaperLib.SequenceSpace.TendstoLacunaryStat.unique`,
  `PaperLib.SequenceSpace.TendstoLacunaryCesaro.unique`.
* **Freedman–Sember–Raphael theorem**:
  `PaperLib.SequenceSpace.TendstoStrongCesaro.tendstoLacunaryCesaro`,
  `PaperLib.SequenceSpace.strongCesaroSpace_subset_lacunaryCesaroSpace_of_one_lt_liminf`,
  `PaperLib.SequenceSpace.one_lt_liminf_lacunaryRatio_of_strongCesaroSpace_subset`,
  `PaperLib.SequenceSpace.TendstoLacunaryCesaro.tendstoStrongCesaro`,
  `PaperLib.SequenceSpace.lacunaryCesaroSpace_subset_strongCesaroSpace_of_limsup_lt_top`,
  `PaperLib.SequenceSpace.limsup_lacunaryRatio_lt_top_of_lacunaryCesaroSpace_subset`,
  `PaperLib.SequenceSpace.lacunaryCesaroSpace_eq_strongCesaroSpace_iff`.
* **Domain-authentic lacunary witnesses**:
  `PaperLib.SequenceSpace.isLacunaryNatSeq_two_pow_sub_one`,
  `PaperLib.SequenceSpace.isLacunaryNatSeq_sq`,
  `PaperLib.SequenceSpace.isLacunaryNatSeq_two_pow_two_pow`, covering all three ratio regimes.

## References

* K. Yosida, *Functional Analysis*, Springer (1965), `doi:10.1007/978-3-642-52814-9`.
* A. R. Freedman, J. J. Sember, and M. Raphael, *Some Cesàro-type summability spaces*,
  Proc. London Math. Soc. (3) **37** (1978), no. 3, 508–520, `doi:10.1112/plms/s3-37.3.508`.
* J. A. Fridy, *On statistical convergence*, Analysis **5** (1985), no. 4, 301–313,
  `doi:10.1524/anly.1985.5.4.301`.
* J. S. Connor, *The statistical and strong p-Cesàro convergence of sequences*, Analysis **8**
  (1988), no. 1-2, 47–63, `doi:10.1524/anly.1988.8.12.47`.
* J. A. Fridy and C. Orhan, *Lacunary statistical convergence*, Pacific J. Math. **160** (1993),
  no. 1, 43–51, `doi:10.2140/pjm.1993.160.43`.
* J. Boos and P. Cass, *Classical and Modern Methods in Summability*, Oxford University Press
  (2000), `doi:10.1093/oso/9780198501657.001.0001`.
* María del Pilar Romero de la Rosa, *On lacunary statistical convergence and lacunary stron
  Ces\`aro convergence by moduli*, arXiv:2302.10218 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Set
open scoped Topology ENNReal

namespace PaperLib.SequenceSpace

/-! ### Private Markov helper -/

private lemma card_filter_norm_sub_div_le {X : Type*} [SeminormedAddCommGroup X]
    (s : Finset ℕ) (x : ℕ → X) (L : X) {ε d : ℝ} (hε : 0 < ε) (hd : 0 ≤ d) :
    ((s.filter (fun k ↦ ε < ‖x k - L‖)).card : ℝ) / d ≤
      ε⁻¹ * ((∑ k ∈ s, ‖x k - L‖) / d) := by
  have hmarkov : ε * ((s.filter (fun k ↦ ε < ‖x k - L‖)).card : ℝ) ≤ ∑ k ∈ s, ‖x k - L‖ := by
    calc
      ε * ((s.filter (fun k ↦ ε < ‖x k - L‖)).card : ℝ)
          = ∑ _k ∈ s.filter (fun k ↦ ε < ‖x k - L‖), ε := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ k ∈ s.filter (fun k ↦ ε < ‖x k - L‖), ‖x k - L‖ :=
            Finset.sum_le_sum fun k hk ↦ (Finset.mem_filter.mp hk).2.le
      _ ≤ ∑ k ∈ s, ‖x k - L‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ norm_nonneg _
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by rw [inv_mul_eq_div, le_div_iff₀' hε]; exact hmarkov) hd

/-! ### Classical strong Cesàro and statistical convergence -/

section ClassicalCesaroStat

/-- A sequence $x : \mathbb{N} \to X$ is strong Cesàro convergent to $L \in X$ if
$\frac{1}{n} \sum_{k=1}^n \|x_k - L\| \to 0$ as $n \to \infty$. -/
@[expose] def TendstoStrongCesaro {X : Type*} [SeminormedAddCommGroup X]
    (x : ℕ → X) (L : X) : Prop :=
  Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, ‖x k - L‖) / (n : ℝ)) atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.SequenceSpace.TendstoStrongCesaro`. -/
theorem tendstoStrongCesaro_def {X : Type*} [SeminormedAddCommGroup X] (x : ℕ → X) (L : X) :
    TendstoStrongCesaro x L ↔
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, ‖x k - L‖) / (n : ℝ)) atTop (𝓝 0) := Iff.rfl

@[grind =]
theorem tendstoStrongCesaro_iff {X : Type*} [SeminormedAddCommGroup X] (x : ℕ → X) (L : X) :
    TendstoStrongCesaro x L ↔
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, ‖x k - L‖) / (n : ℝ)) atTop (𝓝 0) := Iff.rfl

/-- The space $N(X)$ of strong Cesàro convergent sequences in a seminormed abelian group $X$. -/
@[expose] def strongCesaroSpace (X : Type*) [SeminormedAddCommGroup X] : Set (ℕ → X) :=
  {x | ∃ L, TendstoStrongCesaro x L}

/-- Definitional unfolding of `PaperLib.SequenceSpace.strongCesaroSpace`. -/
theorem strongCesaroSpace_def (X : Type*) [SeminormedAddCommGroup X] :
    strongCesaroSpace X = {x | ∃ L, TendstoStrongCesaro x L} := by rfl

@[grind =]
theorem mem_strongCesaroSpace_iff {X : Type*} [SeminormedAddCommGroup X] (x : ℕ → X) :
    x ∈ strongCesaroSpace X ↔ ∃ L, TendstoStrongCesaro x L := Iff.rfl

/-- A sequence $x : \mathbb{N} \to X$ is statistically convergent to $L \in X$ if
`PaperLib.Filter.IsStatisticallyConvergentTo x L` holds (equivalently, for every
$\varepsilon > 0$, $\frac{1}{n} \#\{1 \le k \le n : \|x_k - L\| > \varepsilon\} \to 0$ as
$n \to \infty$). -/
abbrev TendstoStat {X : Type*} [SeminormedAddCommGroup X] (x : ℕ → X) (L : X) : Prop :=
  PaperLib.Filter.IsStatisticallyConvergentTo x L

/-- Characterization of `PaperLib.SequenceSpace.TendstoStat` via one-based strict deviation
ratios. -/
theorem tendstoStat_def {X : Type*} [SeminormedAddCommGroup X] (x : ℕ → X) (L : X) :
    TendstoStat x L ↔ ∀ ε > 0, Tendsto (fun n : ℕ ↦
      (((Finset.Icc 1 n).filter (fun k ↦ ε < ‖x k - L‖)).card : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  simpa only [dist_eq_norm] using
    PaperLib.Filter.isStatisticallyConvergentTo_iff_tendsto_card_filter_Icc_lt (x := x) (a := L)

@[grind =]
theorem tendstoStat_iff {X : Type*} [SeminormedAddCommGroup X] (x : ℕ → X) (L : X) :
    TendstoStat x L ↔ ∀ ε > 0, Tendsto (fun n : ℕ ↦
      (((Finset.Icc 1 n).filter (fun k ↦ ε < ‖x k - L‖)).card : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
  tendstoStat_def x L

/-- The space $S(X)$ of statistically convergent sequences in a seminormed abelian group $X$. -/
@[expose] def statSpace (X : Type*) [SeminormedAddCommGroup X] : Set (ℕ → X) :=
  {x | ∃ L, TendstoStat x L}

/-- Definitional unfolding of `PaperLib.SequenceSpace.statSpace`. -/
theorem statSpace_def (X : Type*) [SeminormedAddCommGroup X] :
    statSpace X = {x | ∃ L, TendstoStat x L} := by rfl

@[grind =]
theorem mem_statSpace_iff {X : Type*} [SeminormedAddCommGroup X] (x : ℕ → X) :
    x ∈ statSpace X ↔ ∃ L, TendstoStat x L := Iff.rfl

/-- Every sequence converging ordinarily to $L$ in a seminormed abelian group is strong Cesàro
convergent to $L$. -/
theorem TendstoStrongCesaro.of_tendsto {X : Type*} [SeminormedAddCommGroup X] {x : ℕ → X} {L : X}
    (hx : Tendsto x atTop (𝓝 L)) : TendstoStrongCesaro x L := by
  have hnorm : Tendsto (fun k : ℕ ↦ ‖x (k + 1) - L‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hx).comp (tendsto_add_atTop_nat 1)
  refine hnorm.cesaro.congr fun n ↦ ?_
  have hsum : ∑ k ∈ Finset.range n, ‖x (k + 1) - L‖ = ∑ k ∈ Finset.Icc 1 n, ‖x k - L‖ := by
    refine Finset.sum_nbij (fun k ↦ k + 1) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro a _ b _ hab; dsimp only at hab; omega
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨k - 1, by simp; omega, by dsimp only; omega⟩
  rw [hsum, inv_mul_eq_div]

/-- Every strong Cesàro limit is a statistical limit. -/
theorem TendstoStrongCesaro.tendstoStat {X : Type*} [SeminormedAddCommGroup X] {x : ℕ → X} {L : X}
    (hx : TendstoStrongCesaro x L) : TendstoStat x L :=
  (tendstoStat_iff x L).mpr fun ε hε ↦
    squeeze_zero (fun _ ↦ by positivity)
      (fun n ↦ card_filter_norm_sub_div_le (Finset.Icc 1 n) x L hε (Nat.cast_nonneg n))
      (by simpa only [mul_zero] using hx.const_mul ε⁻¹)

/-- The strong Cesàro space $N(X)$ is contained in the statistical sequence space $S(X)$. -/
theorem strongCesaroSpace_subset_statSpace {X : Type*} [SeminormedAddCommGroup X] :
    strongCesaroSpace X ⊆ statSpace X :=
  fun _ ⟨L, hL⟩ ↦ ⟨L, hL.tendstoStat⟩

end ClassicalCesaroStat

section ClassicalUnique

variable {X : Type*} [NormedAddCommGroup X]

/-- Statistical limits in a normed abelian group are unique. -/
theorem TendstoStat.unique {x : ℕ → X} {L₁ L₂ : X}
    (h₁ : TendstoStat x L₁) (h₂ : TendstoStat x L₂) : L₁ = L₂ :=
  PaperLib.Filter.IsStatisticallyConvergentTo.unique h₁ h₂

/-- Strong Cesàro limits in a normed abelian group are unique. -/
theorem TendstoStrongCesaro.unique {x : ℕ → X} {L₁ L₂ : X}
    (h₁ : TendstoStrongCesaro x L₁) (h₂ : TendstoStrongCesaro x L₂) : L₁ = L₂ :=
  h₁.tendstoStat.unique h₂.tendstoStat

end ClassicalUnique

/-! ### Freedman–Sember–Raphael lacunary index sequences -/

section LacunarySeq

/-- A sequence $\theta : \mathbb{N} \to \mathbb{N}$ is a Freedman–Sember–Raphael lacunary index
sequence if $\theta(0) = 0$, $\theta$ is strictly increasing, and its step lengths
$\theta(r + 1) - \theta(r) \to \infty$ as $r \to \infty$. -/
def IsLacunaryNatSeq (θ : ℕ → ℕ) : Prop :=
  θ 0 = 0 ∧ StrictMono θ ∧ Tendsto (fun r : ℕ ↦ θ (r + 1) - θ r) atTop atTop

/-- Definitional unfolding of `PaperLib.SequenceSpace.IsLacunaryNatSeq`. -/
theorem isLacunaryNatSeq_def (θ : ℕ → ℕ) :
    IsLacunaryNatSeq θ ↔
      θ 0 = 0 ∧ StrictMono θ ∧ Tendsto (fun r : ℕ ↦ θ (r + 1) - θ r) atTop atTop := Iff.rfl

@[grind =]
theorem isLacunaryNatSeq_iff (θ : ℕ → ℕ) :
    IsLacunaryNatSeq θ ↔
      θ 0 = 0 ∧ StrictMono θ ∧ Tendsto (fun r : ℕ ↦ θ (r + 1) - θ r) atTop atTop := Iff.rfl

/-- The $r$-th step length $h_r = \theta(r + 1) - \theta(r)$ of a sequence
$\theta : \mathbb{N} \to \mathbb{N}$. -/
def lacunaryStep (θ : ℕ → ℕ) (r : ℕ) : ℕ :=
  θ (r + 1) - θ r

/-- Definitional unfolding of `PaperLib.SequenceSpace.lacunaryStep`. -/
theorem lacunaryStep_def (θ : ℕ → ℕ) (r : ℕ) : lacunaryStep θ r = θ (r + 1) - θ r := by rfl

@[grind =]
theorem lacunaryStep_apply (θ : ℕ → ℕ) (r : ℕ) : lacunaryStep θ r = θ (r + 1) - θ r := by rfl

/-- The $r$-th lacunary block $I_r = (\theta(r), \theta(r + 1)] \cap \mathbb{N}$. -/
def lacunaryInterval (θ : ℕ → ℕ) (r : ℕ) : Finset ℕ :=
  Finset.Ioc (θ r) (θ (r + 1))

/-- Definitional unfolding of `PaperLib.SequenceSpace.lacunaryInterval`. -/
theorem lacunaryInterval_def (θ : ℕ → ℕ) (r : ℕ) :
    lacunaryInterval θ r = Finset.Ioc (θ r) (θ (r + 1)) := by rfl

@[grind =]
theorem mem_lacunaryInterval_iff (θ : ℕ → ℕ) (r k : ℕ) :
    k ∈ lacunaryInterval θ r ↔ θ r < k ∧ k ≤ θ (r + 1) := Finset.mem_Ioc

/-- The $r$-th adjacent ratio $q_r = \theta(r + 1) / \theta(r)$ viewed in `ℝ≥0∞`. -/
noncomputable def lacunaryRatio (θ : ℕ → ℕ) (r : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((θ (r + 1) : ℝ) / (θ r : ℝ))

/-- Definitional unfolding of `PaperLib.SequenceSpace.lacunaryRatio`. -/
theorem lacunaryRatio_def (θ : ℕ → ℕ) (r : ℕ) :
    lacunaryRatio θ r = ENNReal.ofReal ((θ (r + 1) : ℝ) / (θ r : ℝ)) := by rfl

@[grind =]
theorem lacunaryRatio_apply (θ : ℕ → ℕ) (r : ℕ) :
    lacunaryRatio θ r = ENNReal.ofReal ((θ (r + 1) : ℝ) / (θ r : ℝ)) := by rfl

namespace IsLacunaryNatSeq

variable {θ : ℕ → ℕ}

/-- A lacunary index sequence starts at `0`. -/
theorem zero (hθ : IsLacunaryNatSeq θ) : θ 0 = 0 := hθ.1

/-- A lacunary index sequence is strictly increasing. -/
theorem strictMono (hθ : IsLacunaryNatSeq θ) : StrictMono θ := hθ.2.1

/-- A lacunary index sequence is monotone. -/
theorem monotone (hθ : IsLacunaryNatSeq θ) : Monotone θ := hθ.strictMono.monotone

/-- The step lengths of a lacunary index sequence tend to `∞`. -/
theorem tendsto_step_atTop (hθ : IsLacunaryNatSeq θ) :
    Tendsto (fun r : ℕ ↦ θ (r + 1) - θ r) atTop atTop := hθ.2.2

/-- A lacunary index sequence tends to `∞`. -/
theorem tendsto_atTop (hθ : IsLacunaryNatSeq θ) : Tendsto θ atTop atTop :=
  hθ.strictMono.tendsto_atTop

/-- Every positive index of a lacunary index sequence has a positive value. -/
theorem pos_of_pos (hθ : IsLacunaryNatSeq θ) {r : ℕ} (hr : 0 < r) : 0 < θ r := by
  rw [← hθ.zero]; exact hθ.strictMono hr

/-- Every successor term $\theta(r + 1)$ of a lacunary index sequence is positive. -/
theorem succ_pos (hθ : IsLacunaryNatSeq θ) (r : ℕ) : 0 < θ (r + 1) :=
  hθ.pos_of_pos (Nat.succ_pos r)

/-- Every step length of a lacunary index sequence is positive. -/
theorem lacunaryStep_pos (hθ : IsLacunaryNatSeq θ) (r : ℕ) : 0 < lacunaryStep θ r :=
  Nat.sub_pos_of_lt (hθ.strictMono (Nat.lt_succ_self r))

/-- Every real-cast step length of a lacunary index sequence is positive. -/
theorem lacunaryStep_cast_pos (hθ : IsLacunaryNatSeq θ) (r : ℕ) :
    (0 : ℝ) < (lacunaryStep θ r : ℝ) :=
  Nat.cast_pos.mpr (hθ.lacunaryStep_pos r)

/-- The step-length function `lacunaryStep θ` tends to `∞`. -/
theorem tendsto_lacunaryStep_atTop (hθ : IsLacunaryNatSeq θ) :
    Tendsto (lacunaryStep θ) atTop atTop := hθ.tendsto_step_atTop

/-- The real-cast step-length function `(lacunaryStep θ · : ℝ)` tends to `∞`. -/
theorem tendsto_lacunaryStep_cast_atTop (hθ : IsLacunaryNatSeq θ) :
    Tendsto (fun r : ℕ ↦ (lacunaryStep θ r : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp hθ.tendsto_lacunaryStep_atTop

/-- The step lengths telescope: $\sum_{j < R} (\theta(j + 1) - \theta(j)) = \theta(R)$. -/
theorem sum_range_lacunaryStep (hθ : IsLacunaryNatSeq θ) (R : ℕ) :
    ∑ j ∈ Finset.range R, lacunaryStep θ j = θ R := by
  induction R with
  | zero => simp [hθ.zero]
  | succ R ih =>
    rw [Finset.sum_range_succ, ih, lacunaryStep_apply]
    have hle : θ R ≤ θ (R + 1) := hθ.monotone (Nat.le_succ R)
    omega

/-- The $r$-th lacunary block has cardinality equal to the $r$-th step length. -/
theorem card_lacunaryInterval (hθ : IsLacunaryNatSeq θ) (r : ℕ) :
    (lacunaryInterval θ r).card = lacunaryStep θ r := by
  have hle : θ r ≤ θ (r + 1) := hθ.monotone (Nat.le_succ r)
  have hcast : ((lacunaryInterval θ r).card : ℤ) = (lacunaryStep θ r : ℤ) := by
    rw [lacunaryInterval_def, Nat.card_Ioc, lacunaryStep_apply, Int.ofNat_sub hle]
  exact Int.ofNat.inj hcast

/-- Every lacunary block is nonempty. -/
theorem nonempty_lacunaryInterval (hθ : IsLacunaryNatSeq θ) (r : ℕ) :
    (lacunaryInterval θ r).Nonempty := by
  rw [← Finset.card_pos, hθ.card_lacunaryInterval]
  exact hθ.lacunaryStep_pos r

/-- Distinct lacunary blocks are disjoint. -/
theorem disjoint_lacunaryInterval (hθ : IsLacunaryNatSeq θ) {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) :
    Disjoint (lacunaryInterval θ r₁) (lacunaryInterval θ r₂) := by
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  rw [mem_lacunaryInterval_iff] at hk₁ hk₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : θ (r₁ + 1) ≤ θ r₂ := hθ.monotone (Nat.succ_le_of_lt hlt)
    omega
  · have hle : θ (r₂ + 1) ≤ θ r₁ := hθ.monotone (Nat.succ_le_of_lt hgt)
    omega

/-- The lacunary blocks form a pairwise disjoint family indexed by `ℕ`. -/
theorem pairwiseDisjoint_lacunaryInterval (hθ : IsLacunaryNatSeq θ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (lacunaryInterval θ) :=
  fun _ _ _ _ hne ↦ hθ.disjoint_lacunaryInterval hne

/-- The first $R$ lacunary blocks partition $\{1, \dots, \theta(R)\}$. -/
theorem biUnion_range_lacunaryInterval (hθ : IsLacunaryNatSeq θ) (R : ℕ) :
    (Finset.range R).biUnion (lacunaryInterval θ) = Finset.Icc 1 (θ R) := by
  induction R with
  | zero => simp [hθ.zero]
  | succ R ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih]
    ext k
    simp only [Finset.mem_union, mem_lacunaryInterval_iff, Finset.mem_Icc]
    have hle : θ R ≤ θ (R + 1) := hθ.monotone (Nat.le_succ R)
    omega

/-- Every positive integer $k \ge 1$ belongs to a unique lacunary block. -/
theorem existsUnique_mem_lacunaryInterval (hθ : IsLacunaryNatSeq θ) {k : ℕ} (hk : 1 ≤ k) :
    ∃! r : ℕ, k ∈ lacunaryInterval θ r := by
  obtain ⟨R, hR⟩ := (hθ.tendsto_atTop.eventually (eventually_ge_atTop k)).exists
  have hmem : k ∈ (Finset.range R).biUnion (lacunaryInterval θ) := by
    rw [hθ.biUnion_range_lacunaryInterval]
    exact Finset.mem_Icc.mpr ⟨hk, hR⟩
  obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hmem
  refine ⟨r, hr, fun r' hr' ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hθ.disjoint_lacunaryInterval hne) hr' hr

/-- The lower limit of adjacent lacunary ratios in `ℝ≥0∞` is at least `1`. -/
theorem one_le_liminf_lacunaryRatio (hθ : IsLacunaryNatSeq θ) :
    (1 : ℝ≥0∞) ≤ Filter.liminf (lacunaryRatio θ) atTop := by
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hpos : (0 : ℝ) < (θ r : ℝ) := Nat.cast_pos.mpr (hθ.pos_of_pos hr)
  have hlt : (θ r : ℝ) ≤ (θ (r + 1) : ℝ) := Nat.cast_le.mpr (hθ.monotone (Nat.le_succ r))
  rw [lacunaryRatio_apply, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((one_le_div hpos).mpr hlt)

/-- The lower limit of adjacent lacunary ratios is at most the upper limit in `ℝ≥0∞`. -/
theorem liminf_lacunaryRatio_le_limsup (hθ : IsLacunaryNatSeq θ) :
    Filter.liminf (lacunaryRatio θ) atTop ≤ Filter.limsup (lacunaryRatio θ) atTop :=
  Filter.liminf_le_limsup
    (h := by isBoundedDefault)
    (h' := ⟨1, eventually_map.mpr <| by
      filter_upwards [eventually_ge_atTop 1] with r hr
      have hpos : (0 : ℝ) < (θ r : ℝ) := Nat.cast_pos.mpr (hθ.pos_of_pos hr)
      rw [lacunaryRatio_apply, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        ((one_le_div hpos).mpr (Nat.cast_le.mpr (hθ.monotone (Nat.le_succ r))))⟩)

/-- Strict inequality $1 < \liminf_{r \to \infty} \theta(r + 1) / \theta(r)$ in `ℝ≥0∞` holds if and
only if the ratios are eventually bounded below by $1 + \delta$ for some $\delta > 0$. -/
theorem one_lt_liminf_lacunaryRatio_iff (hθ : IsLacunaryNatSeq θ) :
    (1 : ℝ≥0∞) < Filter.liminf (lacunaryRatio θ) atTop ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r : ℕ in atTop, 1 + δ ≤ (θ (r + 1) : ℝ) / (θ r : ℝ) := by
  constructor
  · intro hlt
    obtain ⟨c, h1c, hcl⟩ := exists_between hlt
    have hc_ne_top : c ≠ ⊤ := ne_top_of_lt hcl
    have hc_gt : (1 : ℝ) < c.toReal := by simpa using ENNReal.toReal_strict_mono hc_ne_top h1c
    refine ⟨c.toReal - 1, sub_pos.mpr hc_gt, ?_⟩
    filter_upwards [Filter.eventually_lt_of_lt_liminf hcl, eventually_ge_atTop 1] with r hr hr1
    have hpos : (0 : ℝ) < (θ (r + 1) : ℝ) / (θ r : ℝ) :=
      div_pos (Nat.cast_pos.mpr (hθ.succ_pos r)) (Nat.cast_pos.mpr (hθ.pos_of_pos hr1))
    have hle : ENNReal.ofReal (1 + (c.toReal - 1)) ≤
        ENNReal.ofReal ((θ (r + 1) : ℝ) / (θ r : ℝ)) := by
      rw [add_sub_cancel, ENNReal.ofReal_toReal hc_ne_top]; exact hr.le
    exact (ENNReal.ofReal_le_ofReal_iff hpos.le).mp hle
  · rintro ⟨δ, hδ, hev⟩
    have h1lt : (1 : ℝ≥0∞) < ENNReal.ofReal (1 + δ) := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    refine h1lt.trans_le (Filter.le_liminf_of_le (by isBoundedDefault) ?_)
    filter_upwards [hev] with r hr
    exact ENNReal.ofReal_le_ofReal hr

/-- Finiteness $\limsup_{r \to \infty} \theta(r + 1) / \theta(r) < \infty$ in `ℝ≥0∞` holds if and
only if the ratios are eventually bounded above by some real $M$. -/
theorem limsup_lacunaryRatio_lt_top_iff (hθ : IsLacunaryNatSeq θ) :
    Filter.limsup (lacunaryRatio θ) atTop < ⊤ ↔
      ∃ M : ℝ, ∀ᶠ r : ℕ in atTop, (θ (r + 1) : ℝ) / (θ r : ℝ) ≤ M := by
  constructor
  · intro hlt
    obtain ⟨c, hlc, hctop⟩ := exists_between hlt
    have hc_ne_top : c ≠ ⊤ := ne_top_of_lt hctop
    have h1c : (1 : ℝ≥0∞) < c :=
      lt_of_le_of_lt (hθ.one_le_liminf_lacunaryRatio.trans hθ.liminf_lacunaryRatio_le_limsup) hlc
    have hc_pos : (0 : ℝ) < c.toReal :=
      lt_trans zero_lt_one (by simpa using ENNReal.toReal_strict_mono hc_ne_top h1c)
    refine ⟨c.toReal, ?_⟩
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlc] with r hr
    have hle : ENNReal.ofReal ((θ (r + 1) : ℝ) / (θ r : ℝ)) ≤ ENNReal.ofReal c.toReal := by
      rw [ENNReal.ofReal_toReal hc_ne_top]; exact hr.le
    exact (ENNReal.ofReal_le_ofReal_iff hc_pos.le).mp hle
  · rintro ⟨M, hev⟩
    have hle : Filter.limsup (lacunaryRatio θ) atTop ≤ ENNReal.ofReal M := by
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hev] with r hr
      exact ENNReal.ofReal_le_ofReal hr
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

end IsLacunaryNatSeq

end LacunarySeq

/-! ### Strong lacunary Cesàro and lacunary statistical convergence -/

section LacunaryCesaroStat

/-- A sequence $x : \mathbb{N} \to X$ is strong lacunary Cesàro convergent to $L \in X$ along
$\theta$ if $\frac{1}{h_r} \sum_{k \in I_r} \|x_k - L\| \to 0$ as $r \to \infty$. -/
def TendstoLacunaryCesaro {X : Type*} [SeminormedAddCommGroup X]
    (θ : ℕ → ℕ) (x : ℕ → X) (L : X) : Prop :=
  Tendsto (fun r : ℕ ↦
    (∑ k ∈ lacunaryInterval θ r, ‖x k - L‖) / (lacunaryStep θ r : ℝ)) atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.SequenceSpace.TendstoLacunaryCesaro`. -/
theorem tendstoLacunaryCesaro_def {X : Type*} [SeminormedAddCommGroup X]
    (θ : ℕ → ℕ) (x : ℕ → X) (L : X) :
    TendstoLacunaryCesaro θ x L ↔ Tendsto (fun r : ℕ ↦
      (∑ k ∈ lacunaryInterval θ r, ‖x k - L‖) / (lacunaryStep θ r : ℝ)) atTop (𝓝 0) := Iff.rfl

@[grind =]
theorem tendstoLacunaryCesaro_iff {X : Type*} [SeminormedAddCommGroup X]
    (θ : ℕ → ℕ) (x : ℕ → X) (L : X) :
    TendstoLacunaryCesaro θ x L ↔ Tendsto (fun r : ℕ ↦
      (∑ k ∈ lacunaryInterval θ r, ‖x k - L‖) / (lacunaryStep θ r : ℝ)) atTop (𝓝 0) := Iff.rfl

/-- The strong lacunary Cesàro sequence space $N_\theta(X)$. -/
def lacunaryCesaroSpace (θ : ℕ → ℕ) (X : Type*) [SeminormedAddCommGroup X] : Set (ℕ → X) :=
  {x | ∃ L, TendstoLacunaryCesaro θ x L}

/-- Definitional unfolding of `PaperLib.SequenceSpace.lacunaryCesaroSpace`. -/
theorem lacunaryCesaroSpace_def (θ : ℕ → ℕ) (X : Type*) [SeminormedAddCommGroup X] :
    lacunaryCesaroSpace θ X = {x | ∃ L, TendstoLacunaryCesaro θ x L} := by rfl

@[grind =]
theorem mem_lacunaryCesaroSpace_iff {X : Type*} [SeminormedAddCommGroup X]
    (θ : ℕ → ℕ) (x : ℕ → X) :
    x ∈ lacunaryCesaroSpace θ X ↔ ∃ L, TendstoLacunaryCesaro θ x L := Iff.rfl

/-- A sequence $x : \mathbb{N} \to X$ is lacunary statistically convergent to $L \in X$ along
$\theta$ if for every $\varepsilon > 0$,
$\frac{1}{h_r} \#\{k \in I_r : \|x_k - L\| > \varepsilon\} \to 0$ as $r \to \infty$. -/
def TendstoLacunaryStat {X : Type*} [SeminormedAddCommGroup X]
    (θ : ℕ → ℕ) (x : ℕ → X) (L : X) : Prop :=
  ∀ ε > 0, Tendsto (fun r : ℕ ↦
    (((lacunaryInterval θ r).filter (fun k ↦ ε < ‖x k - L‖)).card : ℝ) /
      (lacunaryStep θ r : ℝ)) atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.SequenceSpace.TendstoLacunaryStat`. -/
theorem tendstoLacunaryStat_def {X : Type*} [SeminormedAddCommGroup X]
    (θ : ℕ → ℕ) (x : ℕ → X) (L : X) :
    TendstoLacunaryStat θ x L ↔ ∀ ε > 0, Tendsto (fun r : ℕ ↦
      (((lacunaryInterval θ r).filter (fun k ↦ ε < ‖x k - L‖)).card : ℝ) /
        (lacunaryStep θ r : ℝ)) atTop (𝓝 0) := Iff.rfl

@[grind =]
theorem tendstoLacunaryStat_iff {X : Type*} [SeminormedAddCommGroup X]
    (θ : ℕ → ℕ) (x : ℕ → X) (L : X) :
    TendstoLacunaryStat θ x L ↔ ∀ ε > 0, Tendsto (fun r : ℕ ↦
      (((lacunaryInterval θ r).filter (fun k ↦ ε < ‖x k - L‖)).card : ℝ) /
        (lacunaryStep θ r : ℝ)) atTop (𝓝 0) := Iff.rfl

/-- The lacunary statistical sequence space $S_\theta(X)$. -/
def lacunaryStatSpace (θ : ℕ → ℕ) (X : Type*) [SeminormedAddCommGroup X] : Set (ℕ → X) :=
  {x | ∃ L, TendstoLacunaryStat θ x L}

/-- Definitional unfolding of `PaperLib.SequenceSpace.lacunaryStatSpace`. -/
theorem lacunaryStatSpace_def (θ : ℕ → ℕ) (X : Type*) [SeminormedAddCommGroup X] :
    lacunaryStatSpace θ X = {x | ∃ L, TendstoLacunaryStat θ x L} := by rfl

@[grind =]
theorem mem_lacunaryStatSpace_iff {X : Type*} [SeminormedAddCommGroup X]
    (θ : ℕ → ℕ) (x : ℕ → X) :
    x ∈ lacunaryStatSpace θ X ↔ ∃ L, TendstoLacunaryStat θ x L := Iff.rfl

/-- Ordinary convergence to $L$ implies strong lacunary Cesàro convergence to $L$ along any
lacunary index sequence $\theta$. -/
theorem TendstoLacunaryCesaro.of_tendsto {X : Type*} [SeminormedAddCommGroup X]
    {θ : ℕ → ℕ} {x : ℕ → X} {L : X}
    (hx : Tendsto x atTop (𝓝 L)) (hθ : IsLacunaryNatSeq θ) :
    TendstoLacunaryCesaro θ x L := by
  rw [tendstoLacunaryCesaro_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_iff_norm_sub_tendsto_zero.mp hx) (ε / 2)
    (half_pos hε)
  obtain ⟨R, hR⟩ := (hθ.tendsto_atTop.eventually (eventually_ge_atTop N)).exists_forall_of_atTop
  refine ⟨R, fun r hr ↦ ?_⟩
  have hpos : (0 : ℝ) < (lacunaryStep θ r : ℝ) := hθ.lacunaryStep_cast_pos r
  have hnonneg : 0 ≤ (∑ k ∈ lacunaryInterval θ r, ‖x k - L‖) / (lacunaryStep θ r : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hpos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hsum : ∑ k ∈ lacunaryInterval θ r, ‖x k - L‖ ≤ (lacunaryStep θ r : ℝ) * (ε / 2) := by
    calc
      ∑ k ∈ lacunaryInterval θ r, ‖x k - L‖
          ≤ ∑ _k ∈ lacunaryInterval θ r, (ε / 2) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkN : N ≤ k := (hR r hr).trans ((mem_lacunaryInterval_iff θ r k).mp hk).1.le
            have hdist := hN k hkN
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
            exact hdist.le
      _ = (lacunaryStep θ r : ℝ) * (ε / 2) := by
            rw [Finset.sum_const, hθ.card_lacunaryInterval r, nsmul_eq_mul]
  have hdiv : (∑ k ∈ lacunaryInterval θ r, ‖x k - L‖) / (lacunaryStep θ r : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hpos, mul_comm]; exact hsum
  linarith

/-- Every strong lacunary Cesàro limit is a lacunary statistical limit. -/
theorem TendstoLacunaryCesaro.tendstoLacunaryStat {X : Type*} [SeminormedAddCommGroup X]
    {θ : ℕ → ℕ} {x : ℕ → X} {L : X}
    (hθ : IsLacunaryNatSeq θ) (hx : TendstoLacunaryCesaro θ x L) :
    TendstoLacunaryStat θ x L := fun ε hε ↦
  squeeze_zero (fun _ ↦ by positivity)
    (fun r ↦ card_filter_norm_sub_div_le (lacunaryInterval θ r) x L hε
      (hθ.lacunaryStep_cast_pos r).le)
    (by simpa only [mul_zero] using hx.const_mul ε⁻¹)

/-- For any lacunary index sequence $\theta$, $N_\theta(X) \subseteq S_\theta(X)$. -/
theorem lacunaryCesaroSpace_subset_lacunaryStatSpace {X : Type*} [SeminormedAddCommGroup X]
    {θ : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ) :
    lacunaryCesaroSpace θ X ⊆ lacunaryStatSpace θ X :=
  fun _ ⟨L, hL⟩ ↦ ⟨L, hL.tendstoLacunaryStat hθ⟩

end LacunaryCesaroStat

section LacunaryUnique

variable {X : Type*} [NormedAddCommGroup X]

/-- Lacunary statistical limits in a normed abelian group are unique. -/
theorem TendstoLacunaryStat.unique {θ : ℕ → ℕ} {x : ℕ → X} {L₁ L₂ : X}
    (hθ : IsLacunaryNatSeq θ)
    (h₁ : TendstoLacunaryStat θ x L₁) (h₂ : TendstoLacunaryStat θ x L₂) : L₁ = L₂ := by
  by_contra hne
  let ε : ℝ := ‖L₁ - L₂‖ / 3
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  have hsum : Tendsto (fun r : ℕ ↦
      (((lacunaryInterval θ r).filter (fun k ↦ ε < ‖x k - L₁‖)).card : ℝ) /
        (lacunaryStep θ r : ℝ) +
      (((lacunaryInterval θ r).filter (fun k ↦ ε < ‖x k - L₂‖)).card : ℝ) /
        (lacunaryStep θ r : ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero] using (h₁ ε hε).add (h₂ ε hε)
  have hge : ∀ r : ℕ, (1 : ℝ) ≤
      (((lacunaryInterval θ r).filter (fun k ↦ ε < ‖x k - L₁‖)).card : ℝ) /
        (lacunaryStep θ r : ℝ) +
      (((lacunaryInterval θ r).filter (fun k ↦ ε < ‖x k - L₂‖)).card : ℝ) /
        (lacunaryStep θ r : ℝ) := fun r ↦ by
    have hsub : lacunaryInterval θ r ⊆
        (lacunaryInterval θ r).filter (fun k ↦ ε < ‖x k - L₁‖) ∪
        (lacunaryInterval θ r).filter (fun k ↦ ε < ‖x k - L₂‖) := by
      intro k hk
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_contra hnot
      push Not at hnot
      have h1 : ‖x k - L₁‖ ≤ ‖L₁ - L₂‖ / 3 := hnot.1 hk
      have h2 : ‖x k - L₂‖ ≤ ‖L₁ - L₂‖ / 3 := hnot.2 hk
      have htri : ‖L₁ - L₂‖ ≤ ‖x k - L₁‖ + ‖x k - L₂‖ := by
        calc
          ‖L₁ - L₂‖ = ‖(L₁ - x k) + (x k - L₂)‖ := by abel_nf
          _ ≤ ‖L₁ - x k‖ + ‖x k - L₂‖ := norm_add_le _ _
          _ = ‖x k - L₁‖ + ‖x k - L₂‖ := by rw [norm_sub_rev]
      have hpos : 0 < ‖L₁ - L₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      linarith
    have hcard_le : lacunaryStep θ r ≤
        ((lacunaryInterval θ r).filter (fun k ↦ ε < ‖x k - L₁‖)).card +
        ((lacunaryInterval θ r).filter (fun k ↦ ε < ‖x k - L₂‖)).card := by
      rw [← hθ.card_lacunaryInterval r]
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [← add_div, one_le_div (hθ.lacunaryStep_cast_pos r)]
    exact_mod_cast hcard_le
  linarith [ge_of_tendsto hsum (Eventually.of_forall hge)]

/-- Strong lacunary Cesàro limits in a normed abelian group are unique. -/
theorem TendstoLacunaryCesaro.unique {θ : ℕ → ℕ} {x : ℕ → X} {L₁ L₂ : X}
    (hθ : IsLacunaryNatSeq θ)
    (h₁ : TendstoLacunaryCesaro θ x L₁) (h₂ : TendstoLacunaryCesaro θ x L₂) : L₁ = L₂ :=
  (h₁.tendstoLacunaryStat hθ).unique hθ (h₂.tendstoLacunaryStat hθ)

end LacunaryUnique

/-! ### Freedman–Sember–Raphael Theorem -/

section FreedmanSemberRaphael

private lemma exists_seq_of_liminf_le_one {θ : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ)
    (hlim : Filter.liminf (lacunaryRatio θ) atTop ≤ 1) :
    ∃ r : ℕ → ℕ, (∀ j : ℕ, 1 ≤ r j) ∧ (∀ j : ℕ, r j + 1 < r (j + 1)) ∧
      (∀ j : ℕ, (θ (r j + 1) : ℝ) / (θ (r j) : ℝ) < 1 + 1 / ((j : ℝ) + 1)) ∧
      (∀ j : ℕ, ((j : ℝ) + 2) * (θ (r j + 1) : ℝ) < (θ (r (j + 1)) : ℝ)) := by
  have hfreq : ∀ (j M : ℕ), ∃ m ≥ M,
      (θ (m + 1) : ℝ) / (θ m : ℝ) < 1 + 1 / ((j : ℝ) + 1) := by
    intro j M
    have hlt : Filter.liminf (lacunaryRatio θ) atTop <
        ENNReal.ofReal (1 + 1 / ((j : ℝ) + 1)) := by
      refine lt_of_le_of_lt hlim ?_
      rw [← ENNReal.ofReal_one]
      have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    have hfr : ∃ᶠ m : ℕ in atTop,
        lacunaryRatio θ m < ENNReal.ofReal (1 + 1 / ((j : ℝ) + 1)) :=
      Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
    obtain ⟨m, hmlt, hmM⟩ := (hfr.and_eventually (eventually_ge_atTop M)).exists
    exact ⟨m, hmM, (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hmlt⟩
  have hstep : ∀ (j p : ℕ), ∃ m : ℕ,
      p + 1 < m ∧ (θ (m + 1) : ℝ) / (θ m : ℝ) < 1 + 1 / (((j + 1 : ℕ) : ℝ) + 1) ∧
      ((j : ℝ) + 2) * (θ (p + 1) : ℝ) < (θ m : ℝ) := by
    intro j p
    have hev : ∀ᶠ m : ℕ in atTop, ((j : ℝ) + 2) * (θ (p + 1) : ℝ) < (θ m : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp hθ.tendsto_atTop).eventually
        (eventually_gt_atTop (((j : ℝ) + 2) * (θ (p + 1) : ℝ)))
    obtain ⟨N, hN⟩ := hev.exists_forall_of_atTop
    obtain ⟨m, hmM, hmq⟩ := hfreq (j + 1) (max (p + 2) N)
    exact ⟨m, by omega, hmq, hN m (le_trans (le_max_right _ _) hmM)⟩
  let r : ℕ → ℕ := Nat.rec (hfreq 0 1).choose (fun j prev ↦ (hstep j prev).choose)
  refine ⟨r, ?_, fun j ↦ (hstep j (r j)).choose_spec.1, ?_,
    fun j ↦ (hstep j (r j)).choose_spec.2.2⟩
  · intro j
    induction j with
    | zero => exact (hfreq 0 1).choose_spec.1
    | succ j ih =>
      have hgt : r j + 1 < r (j + 1) := (hstep j (r j)).choose_spec.1
      omega
  · intro j
    cases j with
    | zero => exact (hfreq 0 1).choose_spec.2
    | succ j => exact (hstep j (r j)).choose_spec.2.1

private lemma exists_seq_of_limsup_eq_top {θ : ℕ → ℕ}
    (hlim : Filter.limsup (lacunaryRatio θ) atTop = ⊤) :
    ∃ r : ℕ → ℕ, (∀ j : ℕ, 1 ≤ r j) ∧ StrictMono r ∧
      (∀ j : ℕ, ((j : ℝ) + 3) < (θ (r j + 1) : ℝ) / (θ (r j) : ℝ)) := by
  have hfreq : ∀ (j M : ℕ), ∃ m ≥ M, ((j : ℝ) + 3) < (θ (m + 1) : ℝ) / (θ m : ℝ) := by
    intro j M
    have hlt : ENNReal.ofReal ((j : ℝ) + 3) < Filter.limsup (lacunaryRatio θ) atTop := by
      rw [hlim]; exact ENNReal.ofReal_lt_top
    have hfr : ∃ᶠ m : ℕ in atTop, ENNReal.ofReal ((j : ℝ) + 3) < lacunaryRatio θ m :=
      Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hlt
    obtain ⟨m, hmlt, hmM⟩ := (hfr.and_eventually (eventually_ge_atTop M)).exists
    have hpos : (0 : ℝ) < (θ (m + 1) : ℝ) / (θ m : ℝ) := by
      by_contra hle
      push Not at hle
      rw [lacunaryRatio_apply, ENNReal.ofReal_of_nonpos hle] at hmlt
      exact not_lt_zero hmlt
    exact ⟨m, hmM, (ENNReal.ofReal_lt_ofReal_iff hpos).mp hmlt⟩
  let r : ℕ → ℕ := Nat.rec (hfreq 0 1).choose (fun j prev ↦ (hfreq (j + 1) (prev + 1)).choose)
  have hmono : StrictMono r := strictMono_nat_of_lt_succ fun j ↦
    Nat.lt_of_succ_le (hfreq (j + 1) (r j + 1)).choose_spec.1
  refine ⟨r, fun j ↦ (hfreq 0 1).choose_spec.1.trans (hmono.monotone (Nat.zero_le j)), hmono, ?_⟩
  intro j
  cases j with
  | zero => exact (hfreq 0 1).choose_spec.2
  | succ j => exact (hfreq (j + 1) (r j + 1)).choose_spec.2

private lemma sum_Icc_eq_sum_biUnion_lacunary {θ : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ) (R : ℕ)
    (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 (θ R), f k =
      ∑ j ∈ Finset.range R, ∑ k ∈ lacunaryInterval θ j, f k := by
  rw [← hθ.biUnion_range_lacunaryInterval R,
    Finset.sum_biUnion (fun _ _ _ _ hne ↦ hθ.disjoint_lacunaryInterval hne)]

section ForwardFSR

variable {X : Type*} [SeminormedAddCommGroup X]

/-- If $1 < \liminf_{r \to \infty} \theta(r + 1) / \theta(r)$, then every strong Cesàro limit is a
strong lacunary Cesàro limit along $\theta$. -/
theorem TendstoStrongCesaro.tendstoLacunaryCesaro {θ : ℕ → ℕ} {x : ℕ → X} {L : X}
    (hθ : IsLacunaryNatSeq θ) (hlim : (1 : ℝ≥0∞) < Filter.liminf (lacunaryRatio θ) atTop)
    (hx : TendstoStrongCesaro x L) : TendstoLacunaryCesaro θ x L := by
  obtain ⟨δ, hδ, hev⟩ := hθ.one_lt_liminf_lacunaryRatio_iff.mp hlim
  have hcomp : Tendsto (fun r : ℕ ↦
      ((1 + δ) / δ) * ((∑ k ∈ Finset.Icc 1 (θ (r + 1)), ‖x k - L‖) / (θ (r + 1) : ℝ)))
      atTop (𝓝 0) := by
    have h0 := (hx.comp (hθ.tendsto_atTop.comp (tendsto_add_atTop_nat 1))).const_mul ((1 + δ) / δ)
    simpa only [Function.comp_apply, mul_zero] using h0
  refine squeeze_zero' (Eventually.of_forall fun r ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Nat.cast_nonneg _)) ?_ hcomp
  filter_upwards [hev, eventually_ge_atTop 1] with r hr hr1
  have hθr_pos : (0 : ℝ) < (θ r : ℝ) := Nat.cast_pos.mpr (hθ.pos_of_pos hr1)
  have hθs_pos : (0 : ℝ) < (θ (r + 1) : ℝ) := Nat.cast_pos.mpr (hθ.succ_pos r)
  have hstep_pos : (0 : ℝ) < (lacunaryStep θ r : ℝ) := hθ.lacunaryStep_cast_pos r
  have hstep_eq : (lacunaryStep θ r : ℝ) = (θ (r + 1) : ℝ) - (θ r : ℝ) := by
    rw [lacunaryStep_apply, Nat.cast_sub (hθ.monotone (Nat.le_succ r))]
  have hratio : (1 + δ) * (θ r : ℝ) ≤ (θ (r + 1) : ℝ) := (le_div_iff₀ hθr_pos).mp hr
  have hstep_ge : (δ / (1 + δ)) * (θ (r + 1) : ℝ) ≤ (lacunaryStep θ r : ℝ) := by
    rw [hstep_eq, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  have hsub : lacunaryInterval θ r ⊆ Finset.Icc 1 (θ (r + 1)) := fun k hk ↦ by
    rw [mem_lacunaryInterval_iff] at hk; rw [Finset.mem_Icc]; omega
  have hsum_le : ∑ k ∈ lacunaryInterval θ r, ‖x k - L‖ ≤
      ∑ k ∈ Finset.Icc 1 (θ (r + 1)), ‖x k - L‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
  have hinv_le : (lacunaryStep θ r : ℝ)⁻¹ ≤ ((1 + δ) / δ) * (θ (r + 1) : ℝ)⁻¹ := by
    simpa [mul_inv, inv_div, mul_comm] using inv_anti₀ (by positivity) hstep_ge
  calc
    (∑ k ∈ lacunaryInterval θ r, ‖x k - L‖) / (lacunaryStep θ r : ℝ)
        ≤ (∑ k ∈ Finset.Icc 1 (θ (r + 1)), ‖x k - L‖) * (lacunaryStep θ r : ℝ)⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hsum_le (inv_nonneg.mpr hstep_pos.le)
    _ ≤ (∑ k ∈ Finset.Icc 1 (θ (r + 1)), ‖x k - L‖) *
          (((1 + δ) / δ) * (θ (r + 1) : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv_le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    _ = ((1 + δ) / δ) * ((∑ k ∈ Finset.Icc 1 (θ (r + 1)), ‖x k - L‖) / (θ (r + 1) : ℝ)) := by
          ring

/-- If $1 < \liminf_{r \to \infty} \theta(r + 1) / \theta(r)$, then $N(X) \subseteq N_\theta(X)$. -/
theorem strongCesaroSpace_subset_lacunaryCesaroSpace_of_one_lt_liminf {θ : ℕ → ℕ}
    (hθ : IsLacunaryNatSeq θ) (hlim : (1 : ℝ≥0∞) < Filter.liminf (lacunaryRatio θ) atTop) :
    strongCesaroSpace X ⊆ lacunaryCesaroSpace θ X :=
  fun _ ⟨L, hL⟩ ↦ ⟨L, hL.tendstoLacunaryCesaro hθ hlim⟩

/-- If $\limsup_{r \to \infty} \theta(r + 1) / \theta(r) < \infty$, then every strong lacunary
Cesàro limit along $\theta$ is a strong Cesàro limit. -/
theorem TendstoLacunaryCesaro.tendstoStrongCesaro {θ : ℕ → ℕ} {x : ℕ → X} {L : X}
    (hθ : IsLacunaryNatSeq θ) (hlim : Filter.limsup (lacunaryRatio θ) atTop < ⊤)
    (hx : TendstoLacunaryCesaro θ x L) : TendstoStrongCesaro x L := by
  obtain ⟨M₀, hevM⟩ := hθ.limsup_lacunaryRatio_lt_top_iff.mp hlim
  set M : ℝ := max M₀ 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨R₀, hR₀⟩ := hevM.exists_forall_of_atTop
  rw [tendstoStrongCesaro_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J₀, hJ₀⟩ := Metric.tendsto_atTop.mp hx (ε / (2 * M)) (by positivity)
  set J : ℕ := max (max R₀ J₀) 1
  set C : ℝ := ∑ j ∈ Finset.range J, ∑ k ∈ lacunaryInterval θ j, ‖x k - L‖
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hdiv_tendsto : Tendsto (fun r : ℕ ↦ C / (θ r : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun r : ℕ ↦ (θ r : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hθ.tendsto_atTop)
    simpa [div_eq_mul_inv] using hinv.const_mul C
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hdiv_tendsto (ε / 2) (half_pos hε)
  set R : ℕ := max J R₁
  refine ⟨θ R + 1, fun n hn ↦ ?_⟩
  obtain ⟨r, hr_mem, _⟩ := hθ.existsUnique_mem_lacunaryInterval (by omega : 1 ≤ n)
  have hr_bounds : θ r < n ∧ n ≤ θ (r + 1) := (mem_lacunaryInterval_iff θ r n).mp hr_mem
  have hRr : R ≤ r := by
    by_contra hlt; push Not at hlt
    have hle : θ (r + 1) ≤ θ R := hθ.monotone (by omega)
    omega
  have hJr : J ≤ r := (le_max_left J R₁).trans hRr
  have hr1 : 1 ≤ r := (le_max_right (max R₀ J₀) 1).trans hJr
  have hθr_pos : (0 : ℝ) < (θ r : ℝ) := Nat.cast_pos.mpr (hθ.pos_of_pos hr1)
  have hnonneg : 0 ≤ (∑ k ∈ Finset.Icc 1 n, ‖x k - L‖) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Nat.cast_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hsum_le : ∑ k ∈ Finset.Icc 1 n, ‖x k - L‖ ≤
      C + ∑ j ∈ Finset.Ico J (r + 1), ∑ k ∈ lacunaryInterval θ j, ‖x k - L‖ := by
    have h1 : ∑ k ∈ Finset.Icc 1 n, ‖x k - L‖ ≤ ∑ k ∈ Finset.Icc 1 (θ (r + 1)), ‖x k - L‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hr_bounds.2)
        fun _ _ _ ↦ norm_nonneg _
    rw [sum_Icc_eq_sum_biUnion_lacunary hθ (r + 1),
      ← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hJr)] at h1
    exact h1
  have htail : ∑ j ∈ Finset.Ico J (r + 1), ∑ k ∈ lacunaryInterval θ j, ‖x k - L‖ ≤
      (θ (r + 1) : ℝ) * (ε / (2 * M)) := by
    have hterm : ∀ j ∈ Finset.Ico J (r + 1),
        ∑ k ∈ lacunaryInterval θ j, ‖x k - L‖ ≤ (lacunaryStep θ j : ℝ) * (ε / (2 * M)) := by
      intro j hj
      have hjJ₀ : J₀ ≤ j :=
        ((le_max_right R₀ J₀).trans (le_max_left _ 1)).trans (Finset.mem_Ico.mp hj).1
      have hdist := hJ₀ j hjJ₀
      have hposj : (0 : ℝ) < (lacunaryStep θ j : ℝ) := hθ.lacunaryStep_cast_pos j
      have hnnj : 0 ≤ (∑ k ∈ lacunaryInterval θ j, ‖x k - L‖) / (lacunaryStep θ j : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hposj.le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnnj] at hdist
      exact ((div_le_iff₀ hposj).mp hdist.le).trans_eq (mul_comm _ _)
    calc
      ∑ j ∈ Finset.Ico J (r + 1), ∑ k ∈ lacunaryInterval θ j, ‖x k - L‖
          ≤ (∑ j ∈ Finset.Ico J (r + 1), (lacunaryStep θ j : ℝ)) * (ε / (2 * M)) := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
      _ ≤ (∑ j ∈ Finset.range (r + 1), (lacunaryStep θ j : ℝ)) * (ε / (2 * M)) :=
            mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg
                (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
                fun _ _ _ ↦ Nat.cast_nonneg _) (by positivity)
      _ = (θ (r + 1) : ℝ) * (ε / (2 * M)) := by
            rw [← Nat.cast_sum, hθ.sum_range_lacunaryStep (r + 1)]
  have hhead : C / (θ r : ℝ) < ε / 2 := by
    have h := hR₁ r ((le_max_right J R₁).trans hRr)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC_nonneg hθr_pos.le)] at h
  have hratio : (θ (r + 1) : ℝ) / (θ r : ℝ) ≤ M :=
    (hR₀ r (((le_max_left R₀ J₀).trans (le_max_left _ 1)).trans hJr)).trans (le_max_left M₀ 1)
  have htail_div : ((θ (r + 1) : ℝ) * (ε / (2 * M))) / (θ r : ℝ) ≤ ε / 2 := by
    calc
      ((θ (r + 1) : ℝ) * (ε / (2 * M))) / (θ r : ℝ)
          = ((θ (r + 1) : ℝ) / (θ r : ℝ)) * (ε / (2 * M)) := by ring
      _ ≤ M * (ε / (2 * M)) := mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = ε / 2 := by field_simp [hMpos.ne']
  calc
    (∑ k ∈ Finset.Icc 1 n, ‖x k - L‖) / (n : ℝ)
        ≤ (∑ k ∈ Finset.Icc 1 n, ‖x k - L‖) / (θ r : ℝ) :=
          div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            hθr_pos (Nat.cast_le.mpr hr_bounds.1.le)
    _ ≤ (C + (θ (r + 1) : ℝ) * (ε / (2 * M))) / (θ r : ℝ) :=
          div_le_div_of_nonneg_right (hsum_le.trans (add_le_add_right htail C)) hθr_pos.le
    _ = C / (θ r : ℝ) + ((θ (r + 1) : ℝ) * (ε / (2 * M))) / (θ r : ℝ) := add_div _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hhead htail_div
    _ = ε := add_halves ε

/-- If $\limsup_{r \to \infty} \theta(r + 1) / \theta(r) < \infty$, then
$N_\theta(X) \subseteq N(X)$. -/
theorem lacunaryCesaroSpace_subset_strongCesaroSpace_of_limsup_lt_top {θ : ℕ → ℕ}
    (hθ : IsLacunaryNatSeq θ) (hlim : Filter.limsup (lacunaryRatio θ) atTop < ⊤) :
    lacunaryCesaroSpace θ X ⊆ strongCesaroSpace X :=
  fun _ ⟨L, hL⟩ ↦ ⟨L, hL.tendstoStrongCesaro hθ hlim⟩

end ForwardFSR

section ConverseFSR

section ConverseHelpers

variable {X : Type*} [NormedAddCommGroup X]

private lemma tendstoStrongCesaro_liminf_counterexample {θ r : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ)
    (hr1 : ∀ j : ℕ, 1 ≤ r j) (hrmono : StrictMono r)
    (hrq : ∀ j : ℕ, (θ (r j + 1) : ℝ) / (θ (r j) : ℝ) < 1 + 1 / ((j : ℝ) + 1))
    (hrsep : ∀ j : ℕ, ((j : ℝ) + 2) * (θ (r j + 1) : ℝ) < (θ (r (j + 1)) : ℝ))
    {x : ℕ → X} {x₀ : X} (hx₀_pos : 0 < ‖x₀‖)
    (hx_norm : ∀ k, ‖x k‖ ≤ ‖x₀‖)
    (hx_supp : ∀ k, x k ≠ 0 → ∃ j : ℕ, k ∈ lacunaryInterval θ (r j)) :
    TendstoStrongCesaro x 0 := by
  classical
  rw [tendstoStrongCesaro_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * ‖x₀‖ / ε)
  refine ⟨θ (r (J + 1)) + 1, fun n hn ↦ ?_⟩
  have hnonneg : 0 ≤ (∑ k ∈ Finset.Icc 1 n, ‖x k - 0‖) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Nat.cast_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hex_gt : ∃ j : ℕ, n ≤ θ (r (j + 1)) :=
    ((hθ.tendsto_atTop.comp (hrmono.tendsto_atTop.comp (tendsto_add_atTop_nat 1))).eventually
      (eventually_ge_atTop n)).exists
  let j : ℕ := Nat.find hex_gt
  have hj_le : n ≤ θ (r (j + 1)) := Nat.find_spec hex_gt
  have hj_ge : J + 1 ≤ j := by
    by_contra hlt; push Not at hlt
    have hle : θ (r (j + 1)) ≤ θ (r (J + 1)) := hθ.monotone (hrmono.monotone (by omega))
    omega
  have hj_pos : 0 < j := by omega
  have hj_gt : θ (r j) < n := by
    have hmin := Nat.find_min hex_gt (Nat.sub_lt hj_pos Nat.one_pos)
    rw [Nat.sub_add_cancel hj_pos] at hmin; omega
  have hnz_sub : (Finset.Icc 1 n).filter (fun k ↦ x k ≠ 0) ⊆
      Finset.Icc 1 (θ (r (j - 1) + 1)) ∪ lacunaryInterval θ (r j) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨m, hm⟩ := hx_supp k hk.2
    rw [mem_lacunaryInterval_iff] at hm
    rw [Finset.mem_union, Finset.mem_Icc, mem_lacunaryInterval_iff]
    rcases lt_trichotomy m j with hlt | rfl | hgt
    · exact Or.inl ⟨hk.1.1,
        hm.2.trans (hθ.monotone (Nat.add_le_add_right (hrmono.monotone (by omega)) 1))⟩
    · exact Or.inr hm
    · exfalso
      have hle : θ (r (j + 1)) ≤ θ (r m) := hθ.monotone (hrmono.monotone (by omega))
      omega
  have hcard_nz : ((Finset.Icc 1 n).filter (fun k ↦ x k ≠ 0)).card ≤
      θ (r (j - 1) + 1) + lacunaryStep θ (r j) := by
    calc
      ((Finset.Icc 1 n).filter (fun k ↦ x k ≠ 0)).card
          ≤ (Finset.Icc 1 (θ (r (j - 1) + 1)) ∪ lacunaryInterval θ (r j)).card :=
            Finset.card_le_card hnz_sub
      _ ≤ (Finset.Icc 1 (θ (r (j - 1) + 1))).card + (lacunaryInterval θ (r j)).card :=
            Finset.card_union_le _ _
      _ = θ (r (j - 1) + 1) + lacunaryStep θ (r j) := by
            rw [Nat.card_Icc, Nat.add_sub_cancel, hθ.card_lacunaryInterval]
  have hsum_le : ∑ k ∈ Finset.Icc 1 n, ‖x k - 0‖ ≤
      ((θ (r (j - 1) + 1) : ℝ) + (lacunaryStep θ (r j) : ℝ)) * ‖x₀‖ := by
    have h1 : ∑ k ∈ Finset.Icc 1 n, ‖x k - 0‖ =
        ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ x k ≠ 0), ‖x k‖ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hxk : x k = 0 <;> simp [hxk]
    rw [h1]
    calc
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ x k ≠ 0), ‖x k‖
          ≤ ∑ _k ∈ (Finset.Icc 1 n).filter (fun k ↦ x k ≠ 0), ‖x₀‖ :=
            Finset.sum_le_sum fun k _ ↦ hx_norm k
      _ = (((Finset.Icc 1 n).filter (fun k ↦ x k ≠ 0)).card : ℝ) * ‖x₀‖ := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((θ (r (j - 1) + 1) : ℝ) + (lacunaryStep θ (r j) : ℝ)) * ‖x₀‖ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_nz) (norm_nonneg _)
  have hθrj_pos : (0 : ℝ) < (θ (r j) : ℝ) := Nat.cast_pos.mpr (hθ.pos_of_pos (hr1 j))
  have hsep_j : (θ (r (j - 1) + 1) : ℝ) / (θ (r j) : ℝ) < 1 / ((j : ℝ) + 1) := by
    have hspec := hrsep (j - 1)
    rw [Nat.sub_add_cancel hj_pos] at hspec
    have hcast : ((j - 1 : ℕ) : ℝ) + 2 = (j : ℝ) + 1 := by
      rw [Nat.cast_sub hj_pos, Nat.cast_one]; ring
    rw [hcast] at hspec
    rw [div_lt_div_iff₀ hθrj_pos (by positivity)]
    linarith
  have hstep_div : (lacunaryStep θ (r j) : ℝ) / (θ (r j) : ℝ) < 1 / ((j : ℝ) + 1) := by
    rw [lacunaryStep_apply, Nat.cast_sub (hθ.monotone (Nat.le_succ _)), sub_div,
      div_self hθrj_pos.ne']
    linarith [hrq j]
  have hJ_lt : (2 * ‖x₀‖) / ((j : ℝ) + 1) < ε := by
    have hjJ : (J : ℝ) < (j : ℝ) + 1 := by exact_mod_cast (by omega : J < j + 1)
    have h1 : 2 * ‖x₀‖ < (J : ℝ) * ε := (div_lt_iff₀ hε).mp hJ
    have h2 : 2 * ‖x₀‖ < ((j : ℝ) + 1) * ε := h1.trans (mul_lt_mul_of_pos_right hjJ hε)
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  calc
    (∑ k ∈ Finset.Icc 1 n, ‖x k - 0‖) / (n : ℝ)
        ≤ (∑ k ∈ Finset.Icc 1 n, ‖x k - 0‖) / (θ (r j) : ℝ) :=
          div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            hθrj_pos (Nat.cast_le.mpr hj_gt.le)
    _ ≤ (((θ (r (j - 1) + 1) : ℝ) + (lacunaryStep θ (r j) : ℝ)) * ‖x₀‖) / (θ (r j) : ℝ) :=
          div_le_div_of_nonneg_right hsum_le hθrj_pos.le
    _ = ((θ (r (j - 1) + 1) : ℝ) / (θ (r j) : ℝ) +
          (lacunaryStep θ (r j) : ℝ) / (θ (r j) : ℝ)) * ‖x₀‖ := by ring
    _ < (1 / ((j : ℝ) + 1) + 1 / ((j : ℝ) + 1)) * ‖x₀‖ :=
          mul_lt_mul_of_pos_right (add_lt_add hsep_j hstep_div) hx₀_pos
    _ = (2 * ‖x₀‖) / ((j : ℝ) + 1) := by ring
    _ < ε := hJ_lt

/-- Converse to the first Freedman–Sember–Raphael inclusion: in a nontrivial normed abelian group,
$N(X) \subseteq N_\theta(X)$ forces $1 < \liminf_{r \to \infty} \theta(r + 1) / \theta(r)$. -/
theorem one_lt_liminf_lacunaryRatio_of_strongCesaroSpace_subset [Nontrivial X] {θ : ℕ → ℕ}
    (hθ : IsLacunaryNatSeq θ) (hsub : strongCesaroSpace X ⊆ lacunaryCesaroSpace θ X) :
    (1 : ℝ≥0∞) < Filter.liminf (lacunaryRatio θ) atTop := by
  classical
  by_contra hnot
  obtain ⟨r, hr1, hrstep, hrq, hrsep⟩ := exists_seq_of_liminf_le_one hθ (not_lt.mp hnot)
  have hrmono : StrictMono r := strictMono_nat_of_lt_succ fun j ↦ by have := hrstep j; omega
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  let x : ℕ → X := fun k ↦ if ∃ j : ℕ, k ∈ lacunaryInterval θ (r j) then x₀ else 0
  have hx_mem : ∀ j k, k ∈ lacunaryInterval θ (r j) → x k = x₀ := fun j k hk ↦
    ite_eq_left_iff.mpr fun hno ↦ absurd ⟨j, hk⟩ hno
  have hx_norm : ∀ k, ‖x k‖ ≤ ‖x₀‖ := fun k ↦ by
    dsimp only [x]; split_ifs <;> simp
  have hx_supp : ∀ k, x k ≠ 0 → ∃ j : ℕ, k ∈ lacunaryInterval θ (r j) := fun k hk ↦ by
    by_contra hno
    exact hk (ite_eq_right_iff.mpr fun h ↦ absurd h hno)
  have hx_not_mem_succ : ∀ j k, k ∈ lacunaryInterval θ (r j + 1) → x k = 0 := fun j k hk ↦ by
    have hno : ¬ ∃ m : ℕ, k ∈ lacunaryInterval θ (r m) := by
      rintro ⟨m, hm⟩
      have heq : r m = r j + 1 := by
        by_contra hne
        exact Finset.disjoint_left.mp (hθ.disjoint_lacunaryInterval hne) hm hk
      rcases le_or_gt m j with hmj | hmj
      · have := hrmono.monotone hmj; omega
      · have h1 := hrstep j; have h2 : r (j + 1) ≤ r m := hrmono.monotone (by omega); omega
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hno
  have hx_strong : TendstoStrongCesaro x 0 :=
    tendstoStrongCesaro_liminf_counterexample hθ hr1 hrmono hrq hrsep hx₀_pos hx_norm hx_supp
  obtain ⟨L, hL⟩ := hsub ⟨0, hx_strong⟩
  have hconst₁ : Tendsto (fun _ : ℕ ↦ ‖x₀ - L‖) atTop (𝓝 0) := by
    refine (hL.comp hrmono.tendsto_atTop).congr fun j ↦ ?_
    have hpos : (0 : ℝ) < (lacunaryStep θ (r j) : ℝ) := hθ.lacunaryStep_cast_pos (r j)
    have hsum : ∑ k ∈ lacunaryInterval θ (r j), ‖x k - L‖ =
        (lacunaryStep θ (r j) : ℝ) * ‖x₀ - L‖ := by
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [hx_mem j k hk],
        Finset.sum_const, hθ.card_lacunaryInterval (r j), nsmul_eq_mul]
    simp only [Function.comp_apply, hsum, mul_div_cancel_left₀ _ hpos.ne']
  have hconst₂ : Tendsto (fun _ : ℕ ↦ ‖L‖) atTop (𝓝 0) := by
    refine (hL.comp ((tendsto_add_atTop_nat 1).comp hrmono.tendsto_atTop)).congr fun j ↦ ?_
    have hpos : (0 : ℝ) < (lacunaryStep θ (r j + 1) : ℝ) := hθ.lacunaryStep_cast_pos (r j + 1)
    have hsum : ∑ k ∈ lacunaryInterval θ (r j + 1), ‖x k - L‖ =
        (lacunaryStep θ (r j + 1) : ℝ) * ‖L‖ := by
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [hx_not_mem_succ j k hk, zero_sub, norm_neg],
        Finset.sum_const, hθ.card_lacunaryInterval (r j + 1), nsmul_eq_mul]
    simp only [Function.comp_apply, hsum, mul_div_cancel_left₀ _ hpos.ne']
  have h1 : ‖x₀ - L‖ = 0 := tendsto_nhds_unique tendsto_const_nhds hconst₁
  have h2 : ‖L‖ = 0 := tendsto_nhds_unique tendsto_const_nhds hconst₂
  have htri : ‖x₀‖ ≤ ‖x₀ - L‖ + ‖L‖ := by
    calc ‖x₀‖ = ‖(x₀ - L) + L‖ := by abel_nf
      _ ≤ ‖x₀ - L‖ + ‖L‖ := norm_add_le _ _
  linarith

private lemma tendstoLacunaryCesaro_limsup_counterexample {θ r : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ)
    (hr1 : ∀ j : ℕ, 1 ≤ r j) (hrmono : StrictMono r)
    (hrq : ∀ j : ℕ, ((j : ℝ) + 3) < (θ (r j + 1) : ℝ) / (θ (r j) : ℝ))
    (h2lt : ∀ j : ℕ, 2 * θ (r j) < θ (r j + 1)) {x : ℕ → X} {x₀ : X} (hx₀_pos : 0 < ‖x₀‖)
    (hx_norm : ∀ k, ‖x k‖ ≤ ‖x₀‖)
    (hx_supp : ∀ k, x k ≠ 0 → ∃ j : ℕ, θ (r j) < k ∧ k ≤ 2 * θ (r j)) :
    TendstoLacunaryCesaro θ x 0 := by
  classical
  rw [tendstoLacunaryCesaro_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, hJ⟩ := exists_nat_gt (‖x₀‖ / ε)
  refine ⟨r J, fun m hm ↦ ?_⟩
  have hposm : (0 : ℝ) < (lacunaryStep θ m : ℝ) := hθ.lacunaryStep_cast_pos m
  have hnonneg : 0 ≤ (∑ k ∈ lacunaryInterval θ m, ‖x k - 0‖) / (lacunaryStep θ m : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hposm.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  by_cases hmem : ∃ j : ℕ, m = r j
  · obtain ⟨j, rfl⟩ := hmem
    have hjJ : J ≤ j := hrmono.le_iff_le.mp hm
    have hsupp : (lacunaryInterval θ (r j)).filter (fun k ↦ x k ≠ 0) ⊆
        Finset.Ioc (θ (r j)) (2 * θ (r j)) := by
      intro k hk
      rw [Finset.mem_filter, mem_lacunaryInterval_iff] at hk
      obtain ⟨i, hi1, hi2⟩ := hx_supp k hk.2
      have hij : i = j := by
        by_contra hne
        have hki : k ∈ lacunaryInterval θ (r i) :=
          (mem_lacunaryInterval_iff θ (r i) k).mpr ⟨hi1, hi2.trans (h2lt i).le⟩
        have hkj : k ∈ lacunaryInterval θ (r j) := (mem_lacunaryInterval_iff θ (r j) k).mpr hk.1
        exact Finset.disjoint_left.mp
          (hθ.disjoint_lacunaryInterval (fun h ↦ hne (hrmono.injective h))) hki hkj
      subst hij
      exact Finset.mem_Ioc.mpr ⟨hi1, hi2⟩
    have hsum_le : ∑ k ∈ lacunaryInterval θ (r j), ‖x k - 0‖ ≤ (θ (r j) : ℝ) * ‖x₀‖ := by
      have h1 : ∑ k ∈ lacunaryInterval θ (r j), ‖x k - 0‖ =
          ∑ k ∈ (lacunaryInterval θ (r j)).filter (fun k ↦ x k ≠ 0), ‖x k‖ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hxk : x k = 0 <;> simp [hxk]
      rw [h1]
      calc
        ∑ k ∈ (lacunaryInterval θ (r j)).filter (fun k ↦ x k ≠ 0), ‖x k‖
            ≤ ∑ _k ∈ (lacunaryInterval θ (r j)).filter (fun k ↦ x k ≠ 0), ‖x₀‖ :=
              Finset.sum_le_sum fun k _ ↦ hx_norm k
        _ = (((lacunaryInterval θ (r j)).filter (fun k ↦ x k ≠ 0)).card : ℝ) * ‖x₀‖ := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Finset.Ioc (θ (r j)) (2 * θ (r j))).card : ℝ) * ‖x₀‖ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsupp)
                (norm_nonneg _)
        _ = (θ (r j) : ℝ) * ‖x₀‖ := by rw [Nat.card_Ioc, two_mul, Nat.add_sub_cancel]
    have hθrj_pos : (0 : ℝ) < (θ (r j) : ℝ) := Nat.cast_pos.mpr (hθ.pos_of_pos (hr1 j))
    have hstep_gt : ((j : ℝ) + 2) * (θ (r j) : ℝ) < (lacunaryStep θ (r j) : ℝ) := by
      rw [lacunaryStep_apply, Nat.cast_sub (hθ.monotone (Nat.le_succ _))]
      have := (lt_div_iff₀ hθrj_pos).mp (hrq j)
      linarith
    have hdiv_lt : (θ (r j) : ℝ) * ‖x₀‖ / (lacunaryStep θ (r j) : ℝ) < ‖x₀‖ / ((j : ℝ) + 2) := by
      rw [div_lt_div_iff₀ hposm (by positivity)]
      linarith [mul_lt_mul_of_pos_right hstep_gt hx₀_pos]
    have hJ_lt : ‖x₀‖ / ((j : ℝ) + 2) < ε := by
      have hjJ' : (J : ℝ) < (j : ℝ) + 2 := by exact_mod_cast (by omega : J < j + 2)
      have h1 : ‖x₀‖ < (J : ℝ) * ε := (div_lt_iff₀ hε).mp hJ
      have h2 : ‖x₀‖ < ((j : ℝ) + 2) * ε := h1.trans (mul_lt_mul_of_pos_right hjJ' hε)
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    exact (div_le_div_of_nonneg_right hsum_le hposm.le).trans_lt (hdiv_lt.trans hJ_lt)
  · have hzero : ∑ k ∈ lacunaryInterval θ m, ‖x k - 0‖ = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hxk : x k = 0 := by
        by_contra hne0
        obtain ⟨i, hi1, hi2⟩ := hx_supp k hne0
        have hki : k ∈ lacunaryInterval θ (r i) :=
          (mem_lacunaryInterval_iff θ (r i) k).mpr ⟨hi1, hi2.trans (h2lt i).le⟩
        exact Finset.disjoint_left.mp (hθ.disjoint_lacunaryInterval fun h ↦ hmem ⟨i, h⟩) hk hki
      simp [hxk]
    rw [hzero, zero_div]
    exact hε

private lemma eq_zero_of_limsup_counterexample_strong {θ r : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ)
    (hr1 : ∀ j : ℕ, 1 ≤ r j) (hrmono : StrictMono r)
    (hrq : ∀ j : ℕ, ((j : ℝ) + 3) < (θ (r j + 1) : ℝ) / (θ (r j) : ℝ))
    (h2lt : ∀ j : ℕ, 2 * θ (r j) < θ (r j + 1)) {x : ℕ → X} {L : X}
    (hx_supp : ∀ k, x k ≠ 0 → ∃ j : ℕ, θ (r j) < k ∧ k ≤ 2 * θ (r j))
    (hL : TendstoStrongCesaro x L) : L = 0 := by
  by_contra hLne
  have hLpos : 0 < ‖L‖ := norm_pos_iff.mpr hLne
  have hcomp : Tendsto (fun j : ℕ ↦
      (∑ k ∈ Finset.Icc 1 (θ (r j + 1)), ‖x k - L‖) / (θ (r j + 1) : ℝ)) atTop (𝓝 0) :=
    hL.comp (hθ.tendsto_atTop.comp ((tendsto_add_atTop_nat 1).comp hrmono.tendsto_atTop))
  have hge_third : ∀ᶠ j : ℕ in atTop, (1 / 3 : ℝ) * ‖L‖ ≤
      (∑ k ∈ Finset.Icc 1 (θ (r j + 1)), ‖x k - L‖) / (θ (r j + 1) : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hsubI : Finset.Ioc (2 * θ (r j)) (θ (r j + 1)) ⊆ Finset.Icc 1 (θ (r j + 1)) := by
      intro k hk; rw [Finset.mem_Ioc] at hk; rw [Finset.mem_Icc]; omega
    have hzero_on : ∀ k ∈ Finset.Ioc (2 * θ (r j)) (θ (r j + 1)), x k = 0 := by
      intro k hk
      rw [Finset.mem_Ioc] at hk
      by_contra hne0
      obtain ⟨i, hi1, hi2⟩ := hx_supp k hne0
      have hki : k ∈ lacunaryInterval θ (r i) :=
        (mem_lacunaryInterval_iff θ (r i) k).mpr ⟨hi1, hi2.trans (h2lt i).le⟩
      have hkj : k ∈ lacunaryInterval θ (r j) :=
        (mem_lacunaryInterval_iff θ (r j) k).mpr ⟨by omega, hk.2⟩
      have hij : i = j := by
        by_contra hne
        exact Finset.disjoint_left.mp
          (hθ.disjoint_lacunaryInterval (fun h ↦ hne (hrmono.injective h))) hki hkj
      subst hij; omega
    have hsum_ge : ((θ (r j + 1) : ℝ) - 2 * (θ (r j) : ℝ)) * ‖L‖ ≤
        ∑ k ∈ Finset.Icc 1 (θ (r j + 1)), ‖x k - L‖ := by
      calc
        ((θ (r j + 1) : ℝ) - 2 * (θ (r j) : ℝ)) * ‖L‖
            = ((Finset.Ioc (2 * θ (r j)) (θ (r j + 1))).card : ℝ) * ‖L‖ := by
              rw [Nat.card_Ioc, Nat.cast_sub (h2lt j).le, Nat.cast_mul, Nat.cast_ofNat]
        _ = ∑ _k ∈ Finset.Ioc (2 * θ (r j)) (θ (r j + 1)), ‖L‖ := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ k ∈ Finset.Ioc (2 * θ (r j)) (θ (r j + 1)), ‖x k - L‖ :=
              Finset.sum_congr rfl fun k hk ↦ by rw [hzero_on k hk, zero_sub, norm_neg]
        _ ≤ ∑ k ∈ Finset.Icc 1 (θ (r j + 1)), ‖x k - L‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubI fun _ _ _ ↦ norm_nonneg _
    have hθs_pos : (0 : ℝ) < (θ (r j + 1) : ℝ) := Nat.cast_pos.mpr (hθ.succ_pos (r j))
    have hθr_pos : (0 : ℝ) < (θ (r j) : ℝ) := Nat.cast_pos.mpr (hθ.pos_of_pos (hr1 j))
    have hinv : (θ (r j) : ℝ) / (θ (r j + 1) : ℝ) < 1 / 3 := by
      rw [div_lt_div_iff₀ hθs_pos (by norm_num)]
      have hj' : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
      have h := (lt_div_iff₀ hθr_pos).mp (hrq j)
      nlinarith [mul_le_mul_of_nonneg_right hj' hθr_pos.le]
    calc
      (1 / 3 : ℝ) * ‖L‖ ≤ (1 - 2 * ((θ (r j) : ℝ) / (θ (r j + 1) : ℝ))) * ‖L‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ = (((θ (r j + 1) : ℝ) - 2 * (θ (r j) : ℝ)) * ‖L‖) / (θ (r j + 1) : ℝ) := by
            field_simp [hθs_pos.ne']
      _ ≤ (∑ k ∈ Finset.Icc 1 (θ (r j + 1)), ‖x k - L‖) / (θ (r j + 1) : ℝ) :=
            div_le_div_of_nonneg_right hsum_ge hθs_pos.le
  linarith [ge_of_tendsto hcomp hge_third]

/-- Converse to the second Freedman–Sember–Raphael inclusion: in a nontrivial normed abelian group,
$N_\theta(X) \subseteq N(X)$ forces $\limsup_{r \to \infty} \theta(r + 1) / \theta(r) < \infty$. -/
theorem limsup_lacunaryRatio_lt_top_of_lacunaryCesaroSpace_subset [Nontrivial X] {θ : ℕ → ℕ}
    (hθ : IsLacunaryNatSeq θ) (hsub : lacunaryCesaroSpace θ X ⊆ strongCesaroSpace X) :
    Filter.limsup (lacunaryRatio θ) atTop < ⊤ := by
  classical
  by_contra hnot
  obtain ⟨r, hr1, hrmono, hrq⟩ := exists_seq_of_limsup_eq_top (top_le_iff.mp (not_lt.mp hnot))
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have h2lt : ∀ j : ℕ, 2 * θ (r j) < θ (r j + 1) := fun j ↦ by
    have hpos : (0 : ℝ) < (θ (r j) : ℝ) := Nat.cast_pos.mpr (hθ.pos_of_pos (hr1 j))
    have h := (lt_div_iff₀ hpos).mp (hrq j)
    have hcast : ((2 * θ (r j) : ℕ) : ℝ) < (θ (r j + 1) : ℝ) := by push_cast; nlinarith
    exact Nat.cast_lt.mp hcast
  let x : ℕ → X := fun k ↦ if ∃ j : ℕ, θ (r j) < k ∧ k ≤ 2 * θ (r j) then x₀ else 0
  have hx_norm : ∀ k, ‖x k‖ ≤ ‖x₀‖ := fun k ↦ by dsimp only [x]; split_ifs <;> simp
  have hx_supp : ∀ k, x k ≠ 0 → ∃ j : ℕ, θ (r j) < k ∧ k ≤ 2 * θ (r j) := fun k hk ↦ by
    by_contra hno
    exact hk (ite_eq_right_iff.mpr fun h ↦ absurd h hno)
  have hx_lac : TendstoLacunaryCesaro θ x 0 :=
    tendstoLacunaryCesaro_limsup_counterexample hθ hr1 hrmono hrq h2lt hx₀_pos hx_norm hx_supp
  obtain ⟨L, hL⟩ := hsub ⟨0, hx_lac⟩
  have hL0 : L = 0 := eq_zero_of_limsup_counterexample_strong hθ hr1 hrmono hrq h2lt hx_supp hL
  subst hL0
  have hcomp2 : Tendsto (fun j : ℕ ↦
      (∑ k ∈ Finset.Icc 1 (2 * θ (r j)), ‖x k - 0‖) / ((2 * θ (r j) : ℕ) : ℝ)) atTop (𝓝 0) :=
    hL.comp (tendsto_atTop_mono (fun j ↦ Nat.le_mul_of_pos_left _ (by omega))
      (hθ.tendsto_atTop.comp hrmono.tendsto_atTop))
  have hge2 : ∀ j : ℕ, ‖x₀‖ / 2 ≤
      (∑ k ∈ Finset.Icc 1 (2 * θ (r j)), ‖x k - 0‖) / ((2 * θ (r j) : ℕ) : ℝ) := by
    intro j
    have hsubI : Finset.Ioc (θ (r j)) (2 * θ (r j)) ⊆ Finset.Icc 1 (2 * θ (r j)) := by
      intro k hk; rw [Finset.mem_Ioc] at hk; rw [Finset.mem_Icc]; omega
    have hsum_ge : (θ (r j) : ℝ) * ‖x₀‖ ≤ ∑ k ∈ Finset.Icc 1 (2 * θ (r j)), ‖x k - 0‖ := by
      calc
        (θ (r j) : ℝ) * ‖x₀‖
            = ((Finset.Ioc (θ (r j)) (2 * θ (r j))).card : ℝ) * ‖x₀‖ := by
              rw [Nat.card_Ioc, two_mul, Nat.add_sub_cancel]
        _ = ∑ _k ∈ Finset.Ioc (θ (r j)) (2 * θ (r j)), ‖x₀‖ := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ k ∈ Finset.Ioc (θ (r j)) (2 * θ (r j)), ‖x k - 0‖ := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [Finset.mem_Ioc] at hk
              have hxk : x k = x₀ := ite_eq_left_iff.mpr fun hno ↦ absurd ⟨j, hk⟩ hno
              rw [hxk, sub_zero]
        _ ≤ ∑ k ∈ Finset.Icc 1 (2 * θ (r j)), ‖x k - 0‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubI fun _ _ _ ↦ norm_nonneg _
    have hθr_pos : (0 : ℝ) < (θ (r j) : ℝ) := Nat.cast_pos.mpr (hθ.pos_of_pos (hr1 j))
    calc
      ‖x₀‖ / 2 = ((θ (r j) : ℝ) * ‖x₀‖) / ((2 * θ (r j) : ℕ) : ℝ) := by
            push_cast; field_simp [hθr_pos.ne']
      _ ≤ (∑ k ∈ Finset.Icc 1 (2 * θ (r j)), ‖x k - 0‖) / ((2 * θ (r j) : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hsum_ge (by positivity)
  linarith [ge_of_tendsto hcomp2 (Eventually.of_forall hge2)]

/-- Freedman–Sember–Raphael theorem: in any nontrivial normed abelian group $X$, for a lacunary
index sequence $\theta$, $N_\theta(X) = N(X)$ if and only if
$1 < \liminf_{r \to \infty} \theta(r + 1) / \theta(r)$ and
$\limsup_{r \to \infty} \theta(r + 1) / \theta(r) < \infty$. -/
theorem lacunaryCesaroSpace_eq_strongCesaroSpace_iff [Nontrivial X] {θ : ℕ → ℕ}
    (hθ : IsLacunaryNatSeq θ) :
    lacunaryCesaroSpace θ X = strongCesaroSpace X ↔
      (1 : ℝ≥0∞) < Filter.liminf (lacunaryRatio θ) atTop ∧
        Filter.limsup (lacunaryRatio θ) atTop < ⊤ := by
  constructor
  · intro heq
    exact ⟨one_lt_liminf_lacunaryRatio_of_strongCesaroSpace_subset (X := X) hθ heq.superset,
      limsup_lacunaryRatio_lt_top_of_lacunaryCesaroSpace_subset (X := X) hθ heq.subset⟩
  · rintro ⟨h1, h2⟩
    exact Set.Subset.antisymm
      (lacunaryCesaroSpace_subset_strongCesaroSpace_of_limsup_lt_top hθ h2)
      (strongCesaroSpace_subset_lacunaryCesaroSpace_of_one_lt_liminf hθ h1)

end ConverseHelpers

end ConverseFSR

end FreedmanSemberRaphael

/-! ### Domain-authentic lacunary witnesses -/

section LacunaryWitnesses

/-- The dyadic sequence $\theta(r) = 2^r - 1$ is a lacunary index sequence. -/
theorem isLacunaryNatSeq_two_pow_sub_one : IsLacunaryNatSeq (fun r : ℕ ↦ 2 ^ r - 1) := by
  refine ⟨by norm_num, strictMono_nat_of_lt_succ fun r ↦ ?_, ?_⟩
  · have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have _h2 : 2 ^ r < 2 ^ (r + 1) := by rw [pow_succ]; omega
    omega
  · refine tendsto_atTop_mono (fun r ↦ ?_) tendsto_id
    have hstep : 2 ^ (r + 1) - 1 - (2 ^ r - 1) = 2 ^ r := by
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow; rw [pow_succ]; omega
    rw [hstep]; exact Nat.lt_two_pow_self.le

/-- For $\theta(r) = 2^r - 1$, one has $1 < \liminf_{r \to \infty} \theta(r + 1) / \theta(r)$
in `ℝ≥0∞`. -/
theorem one_lt_liminf_lacunaryRatio_two_pow_sub_one :
    (1 : ℝ≥0∞) < Filter.liminf (lacunaryRatio (fun r : ℕ ↦ 2 ^ r - 1)) atTop := by
  refine isLacunaryNatSeq_two_pow_sub_one.one_lt_liminf_lacunaryRatio_iff.mpr ⟨1, zero_lt_one, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with r hr
  have h2 : 2 ≤ 2 ^ r := (by norm_num : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right (by omega) hr)
  have hpos : (0 : ℝ) < ((2 ^ r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hpos]
  have hcast : ((2 ^ (r + 1) - 1 : ℕ) : ℝ) = 2 * ((2 ^ r - 1 : ℕ) : ℝ) + 1 := by
    have hnat : 2 ^ (r + 1) - 1 = 2 * (2 ^ r - 1) + 1 := by rw [pow_succ]; omega
    exact_mod_cast hnat
  linarith

/-- For $\theta(r) = 2^r - 1$, one has $\limsup_{r \to \infty} \theta(r + 1) / \theta(r) < \infty$
in `ℝ≥0∞`. -/
theorem limsup_lacunaryRatio_two_pow_sub_one_lt_top :
    Filter.limsup (lacunaryRatio (fun r : ℕ ↦ 2 ^ r - 1)) atTop < ⊤ := by
  refine isLacunaryNatSeq_two_pow_sub_one.limsup_lacunaryRatio_lt_top_iff.mpr ⟨3, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with r hr
  have h2 : 2 ≤ 2 ^ r := (by norm_num : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right (by omega) hr)
  have hpos : (0 : ℝ) < ((2 ^ r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hpos]
  have hcast : ((2 ^ (r + 1) - 1 : ℕ) : ℝ) = 2 * ((2 ^ r - 1 : ℕ) : ℝ) + 1 := by
    have hnat : 2 ^ (r + 1) - 1 = 2 * (2 ^ r - 1) + 1 := by rw [pow_succ]; omega
    exact_mod_cast hnat
  have hge1 : (1 : ℝ) ≤ ((2 ^ r - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
  linarith

/-- The quadratic sequence $\theta(r) = r^2$ is a lacunary index sequence. -/
theorem isLacunaryNatSeq_sq : IsLacunaryNatSeq (fun r : ℕ ↦ r ^ 2) := by
  refine ⟨by norm_num, strictMono_nat_of_lt_succ fun r ↦ ?_, ?_⟩
  · have hstep : (r + 1) ^ 2 = r ^ 2 + (2 * r + 1) := by ring
    omega
  · refine tendsto_atTop_mono (fun r ↦ ?_) tendsto_id
    change r ≤ (r + 1) ^ 2 - r ^ 2
    have hstep : (r + 1) ^ 2 = r ^ 2 + (2 * r + 1) := by ring
    omega

/-- For $\theta(r) = r^2$, one has $\liminf_{r \to \infty} \theta(r + 1) / \theta(r) = 1$ in
`ℝ≥0∞`. -/
theorem liminf_lacunaryRatio_sq_eq_one :
    Filter.liminf (lacunaryRatio (fun r : ℕ ↦ r ^ 2)) atTop = 1 := by
  refine le_antisymm ?_ isLacunaryNatSeq_sq.one_le_liminf_lacunaryRatio
  have hreal : Tendsto (fun r : ℕ ↦ (((r + 1) ^ 2 : ℕ) : ℝ) / ((r ^ 2 : ℕ) : ℝ))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun r : ℕ ↦ (1 : ℝ) + 2 * (r : ℝ)⁻¹ + ((r : ℝ)⁻¹) ^ 2) atTop (𝓝 1) := by
      have hinv : Tendsto (fun r : ℕ ↦ (r : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds.add (hinv.const_mul 2)).add (hinv.pow 2)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hr']; ring
  have henn : Tendsto (lacunaryRatio (fun r : ℕ ↦ r ^ 2)) atTop (𝓝 1) := by
    have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    rw [ENNReal.ofReal_one] at hcomp
    exact hcomp.congr fun r ↦ (lacunaryRatio_apply (fun r : ℕ ↦ r ^ 2) r).symm
  exact henn.liminf_eq.le

/-- The doubly exponential sequence $\theta(0) = 0$, $\theta(r) = 2^{2^r}$ ($r \ge 1$) is a
lacunary index sequence. -/
theorem isLacunaryNatSeq_two_pow_two_pow :
    IsLacunaryNatSeq (fun r : ℕ ↦ if r = 0 then 0 else 2 ^ (2 ^ r)) := by
  refine ⟨by simp, strictMono_nat_of_lt_succ fun r ↦ ?_, ?_⟩
  · cases r with
    | zero => simp
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact Nat.pow_lt_pow_right (by omega) (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
  · refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hr0 : r ≠ 0 := by omega
    simp only [hr0, Nat.succ_ne_zero, ↓reduceIte, id_eq]
    have hpow : 2 ^ (2 ^ (r + 1)) = 2 ^ (2 ^ r) * 2 ^ (2 ^ r) := by
      rw [← pow_add, ← two_mul, pow_succ']
    have hge2 : 2 ≤ 2 ^ (2 ^ r) :=
      (by norm_num : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right (by omega) Nat.one_le_two_pow)
    have hge_r : r ≤ 2 ^ (2 ^ r) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by omega) Nat.lt_two_pow_self.le)
    have hmul : 2 * 2 ^ (2 ^ r) ≤ 2 ^ (2 ^ r) * 2 ^ (2 ^ r) := Nat.mul_le_mul_right _ hge2
    omega

/-- For $\theta(0) = 0$, $\theta(r) = 2^{2^r}$ ($r \ge 1$), one has
$\limsup_{r \to \infty} \theta(r + 1) / \theta(r) = \infty$ in `ℝ≥0∞`. -/
theorem limsup_lacunaryRatio_two_pow_two_pow_eq_top :
    Filter.limsup (lacunaryRatio (fun r : ℕ ↦ if r = 0 then 0 else 2 ^ (2 ^ r))) atTop = ⊤ := by
  rw [eq_top_iff]
  refine Filter.le_limsup_of_le (by isBoundedDefault) fun b hb ↦ ?_
  by_contra hlt
  have hb_ne_top : b ≠ ⊤ := ne_top_of_lt (lt_of_not_ge hlt)
  obtain ⟨N, hN⟩ := exists_nat_gt b.toReal
  have hev : ∀ᶠ r : ℕ in atTop,
      b < lacunaryRatio (fun r : ℕ ↦ if r = 0 then 0 else 2 ^ (2 ^ r)) r := by
    filter_upwards [eventually_ge_atTop (max N 1)] with r hr
    have hr0 : r ≠ 0 := by omega
    have hrN : N ≤ r := (le_max_left N 1).trans hr
    simp only [lacunaryRatio_apply, hr0, Nat.succ_ne_zero, ↓reduceIte]
    have hpow : 2 ^ (2 ^ (r + 1)) = 2 ^ (2 ^ r) * 2 ^ (2 ^ r) := by
      rw [← pow_add, ← two_mul, pow_succ']
    have hpos : (0 : ℝ) < ((2 ^ (2 ^ r) : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
    have hdiv : ((2 ^ (2 ^ (r + 1)) : ℕ) : ℝ) / ((2 ^ (2 ^ r) : ℕ) : ℝ) =
        ((2 ^ (2 ^ r) : ℕ) : ℝ) := by
      rw [hpow, Nat.cast_mul, mul_div_cancel_right₀ _ hpos.ne']
    rw [hdiv, ← ENNReal.ofReal_toReal hb_ne_top]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    have hr_le : r ≤ 2 ^ (2 ^ r) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by omega) Nat.lt_two_pow_self.le)
    have hNr : (N : ℝ) ≤ ((2 ^ (2 ^ r) : ℕ) : ℝ) := Nat.cast_le.mpr (hrN.trans hr_le)
    linarith
  obtain ⟨r, hrb, hbr⟩ := (hev.and hb).exists
  exact not_lt_of_ge hbr hrb

end LacunaryWitnesses

end PaperLib.SequenceSpace
