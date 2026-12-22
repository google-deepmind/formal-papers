module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Indistinguishable
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.BrownianMotion.Integral.Integrable
public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
public import TauCeti.Probability.Process.TimeMeasure

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Probability.BrownianMotion.Integral.Continuous
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.BrownianMotion.Integral.Square
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Finance.SimpleStrategy.Refinement
import TauCeti.Probability.Martingale.MaximalInequality.L2
import TauCeti.Probability.Process.ContinuousAE
import TauCeti.Probability.Process.TimeAverage

/-!
# Continuous $L^2$ Itô Integrals and Continuous-Time Doob Maximal Inequality

This module builds continuous-time $L^2$ Itô integration directly on `TauCeti` under standard
Lean axioms:
* `ProbabilityTheory.runningSupNorm`: extended-nonnegative running supremum over nonnegative
  rationals in $[0, T]$, with sample-path dominance, finiteness, measurability, and the
  continuous-time Doob $L^2$ maximal inequality
  `ProbabilityTheory.lintegral_sq_runningSupNorm_le_of_martingale`.
* `ProbabilityTheory.exists_isItoIntegral_of_brownianIntegrable`: existence of a continuous,
  predictable, square-integrable martingale realization of `TauCeti.Probability.IsItoIntegral`
  for every `TauCeti.BrownianIntegrable` integrand, with the Itô isometry, square compensator
  martingale, and Doob $L^2$ maximal bound.
* `ProbabilityTheory.exists_bounded_simpleGains_approx_of_isItoIntegral` and
  `ProbabilityTheory.properties_of_isItoIntegral_brownianIntegrable`: bounded simple-strategy
  approximation and transferred $L^2$/maximal properties for any realization.

## References

* Miguel González, Pedro Martín-Chávez, Inés del Puerto, *Diffusion approximation of controlled
  branching processes using limit theorems for random step processes*, arXiv:2112.09887 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Running supremum and continuous-time Doob $L^2$ maximal inequality -/

section DoobMaximal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private def ratPt (p : ℕ × ℕ) : ℝ≥0 := (p.1 : ℝ≥0) / ((p.2 : ℝ≥0) + 1)

/-- Extended-nonnegative running supremum $\sup_{p \in \mathbb{N}^2,\; p_1/(p_2+1) \le T}
\|X_{p_1/(p_2+1)}(\omega)\|$ of a real-valued process $X$ up to horizon $T \ge 0$. -/
def runningSupNorm (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ⨆ (p : ℕ × ℕ) (_ : (p.1 : ℝ≥0) / ((p.2 : ℝ≥0) + 1) ≤ T),
    ‖X ((p.1 : ℝ≥0) / ((p.2 : ℝ≥0) + 1)) ω‖ₑ

/-- Unfolding characterization of `ProbabilityTheory.runningSupNorm`. -/
theorem runningSupNorm_def (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    runningSupNorm X T = fun ω ↦
      ⨆ (p : ℕ × ℕ) (_ : (p.1 : ℝ≥0) / ((p.2 : ℝ≥0) + 1) ≤ T),
        ‖X ((p.1 : ℝ≥0) / ((p.2 : ℝ≥0) + 1)) ω‖ₑ := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.runningSupNorm`. -/
@[simp, grind =]
theorem runningSupNorm_apply (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    runningSupNorm X T ω =
      ⨆ (p : ℕ × ℕ) (_ : (p.1 : ℝ≥0) / ((p.2 : ℝ≥0) + 1) ≤ T),
        ‖X ((p.1 : ℝ≥0) / ((p.2 : ℝ≥0) + 1)) ω‖ₑ := by rfl

/-- Along a continuous sample path, `runningSupNorm X T ω` dominates `‖X s ω‖ₑ` for $s \le T$. -/
theorem le_runningSupNorm_of_continuous {X : ℝ≥0 → Ω → ℝ} {T s : ℝ≥0} {ω : Ω}
    (hc : Continuous (fun t ↦ X t ω)) (hs : s ≤ T) :
    ‖X s ω‖ₑ ≤ runningSupNorm X T ω := by
  let q : ℕ → ℕ × ℕ := fun n ↦ (⌊(s : ℝ) * ((n : ℝ) + 1)⌋₊, n)
  have h1 : ∀ n : ℕ, (ratPt (q n) : ℝ) =
      (⌊(s : ℝ) * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1) := fun n ↦ by
    dsimp only [ratPt, q]; push_cast; rfl
  have hlim : Tendsto (fun n : ℕ ↦ ratPt (q n)) atTop (𝓝 s) := by
    rw [← NNReal.tendsto_coe]
    change Tendsto (fun n : ℕ ↦ (ratPt (q n) : ℝ)) atTop (𝓝 (s : ℝ))
    simp_rw [h1]
    have hlo : ∀ n : ℕ, (s : ℝ) - 1 / ((n : ℝ) + 1) ≤
        (⌊(s : ℝ) * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1) := fun n ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']
      linarith [Nat.lt_floor_add_one ((s : ℝ) * ((n : ℝ) + 1))]
    have hhi : ∀ n : ℕ, (⌊(s : ℝ) * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1) ≤ (s : ℝ) := fun n ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hpos]
      exact Nat.floor_le (by positivity)
    have h0 : Tendsto (fun n : ℕ ↦ (s : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (s : ℝ)) := by
      have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hden
      simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds hlo hhi
  have hle_T : ∀ n : ℕ, ratPt (q n) ≤ T := fun n ↦ by
    refine le_trans ?_ hs
    rw [← NNReal.coe_le_coe, h1, div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    exact Nat.floor_le (by positivity)
  have h_ev : Tendsto (fun n : ℕ ↦ ‖X (ratPt (q n)) ω‖ₑ) atTop (𝓝 ‖X s ω‖ₑ) :=
    ((continuous_eNorm.comp hc).tendsto s).comp hlim
  exact le_of_tendsto' h_ev fun n ↦ by
    rw [runningSupNorm_apply]
    exact le_iSup₂_of_le (q n) (hle_T n) le_rfl

/-- Along a continuous sample path, `runningSupNorm X T ω` is finite. -/
theorem runningSupNorm_ne_top_of_continuous {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ω : Ω}
    (hc : Continuous (fun t ↦ X t ω)) : runningSupNorm X T ω ≠ ⊤ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := max M 0)) ?_
  rw [runningSupNorm_apply]
  refine iSup₂_le fun p hp ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs]
  have hMb : |X (ratPt p) ω| ≤ M := by
    simpa [Real.norm_eq_abs] using hM (ratPt p) ⟨bot_le, hp⟩
  exact ENNReal.ofReal_le_ofReal (hMb.trans (le_max_left _ _))

/-- Measurability of `runningSupNorm X T` when $X$ is adapted to $\mathcal{F}$. -/
theorem measurable_runningSupNorm {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) (T : ℝ≥0) :
    Measurable[ℱ T] (runningSupNorm X T) := by
  rw [runningSupNorm_def]
  let : MeasurableSpace Ω := ℱ T
  refine Measurable.iSup fun p ↦ Measurable.iSup fun hp ↦ ?_
  exact ((hX (ratPt p)).mono (ℱ.mono hp)).measurable.eNorm

private lemma lintegral_sq_finset_sup_le_of_martingale {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (T : ℝ≥0)
    (hMT : MemLp (M T) 2 P) (F : Finset (ℕ × ℕ)) (hFT : ∀ p ∈ F, ratPt p ≤ T) :
    ∫⁻ ω, (⨆ p ∈ F, ‖M (ratPt p) ω‖ₑ) ^ 2 ∂P ≤ 4 * ∫⁻ ω, ‖M T ω‖ₑ ^ 2 ∂P := by
  classical
  let S : Finset ℝ≥0 := insert T (F.image ratPt)
  have hS_ne : S.Nonempty := ⟨T, Finset.mem_insert_self _ _⟩
  let m : ℕ := S.card - 1
  have hm : S.card = m + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hS_ne)).symm
  let e := S.orderIsoOfFin hm
  let g : ℕ → ℝ≥0 := fun k ↦ (e ⟨min k m, Nat.lt_succ_of_le (min_le_right k m)⟩ : ℝ≥0)
  have hg_mono : Monotone g := fun i j hij ↦
    e.monotone (Fin.mk_le_mk.mpr (min_le_min_right m hij))
  have hg_last : g m = T := by
    have hmax : ∀ x ∈ S, x ≤ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact le_rfl
      · obtain ⟨p, hpF, rfl⟩ := Finset.mem_image.mp hx'
        exact hFT p hpF
    obtain ⟨j, hj⟩ := e.surjective ⟨T, Finset.mem_insert_self _ _⟩
    have hT_le : T ≤ g m := by
      have h1 : e j ≤ e ⟨m, Nat.lt_succ_self m⟩ :=
        e.monotone (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp j.isLt))
      have h2 : (e j : ℝ≥0) ≤ (e ⟨m, Nat.lt_succ_self m⟩ : ℝ≥0) := h1
      simpa [g, hj] using h2
    exact le_antisymm (hmax _ (e _).property) hT_le
  have hdisc_mart : Martingale (fun k ↦ M (g k)) (ℱ.comp hg_mono) P := by
    refine ⟨fun k ↦ ?_, fun {i j} hij ↦ ?_⟩
    · rw [Filtration.comp_apply]; exact hM.stronglyAdapted (g k)
    · rw [Filtration.comp_apply]; exact hM.condExp_ae_eq (hg_mono hij)
  have hdoob := hdisc_mart.integral_sq_partialSups_norm_le m (by simpa [hg_last] using hMT)
  have hps_eval : ∀ (k : ℕ) (ω : Ω),
      partialSups (fun j ω' ↦ ‖M (g j) ω'‖) k ω = partialSups (fun j ↦ ‖M (g j) ω‖) k := by
    intro k ω
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Order.succ_eq_add_one, partialSups_succ, Pi.sup_apply, partialSups_succ, ih]
  have hsup_le : ∀ ω, (⨆ p ∈ F, ‖M (ratPt p) ω‖ₑ) ≤
      ENNReal.ofReal (partialSups (fun k ω' ↦ ‖M (g k) ω'‖) m ω) := fun ω ↦ by
    refine iSup₂_le fun p hpF ↦ ?_
    obtain ⟨j, hj⟩ := e.surjective ⟨ratPt p,
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hpF)⟩
    have hgj : g j.val = ratPt p := by
      simp only [g, min_eq_left (Nat.lt_succ_iff.mp j.isLt)]
      exact congrArg Subtype.val hj
    rw [← hgj, ← ofReal_norm, hps_eval]
    exact ENNReal.ofReal_le_ofReal
      (le_partialSups_of_le (fun k ↦ ‖M (g k) ω‖) (Nat.lt_succ_iff.mp j.isLt))
  have hps_nn : ∀ ω, 0 ≤ partialSups (fun k ω' ↦ ‖M (g k) ω'‖) m ω := fun ω ↦ by
    rw [hps_eval]
    exact (norm_nonneg (M (g 0) ω)).trans
      (le_partialSups_of_le (fun k ↦ ‖M (g k) ω‖) (Nat.zero_le m))
  have hps_int : Integrable (fun ω ↦ (partialSups (fun k ω' ↦ ‖M (g k) ω'‖) m ω) ^ 2) P := by
    have hmem : ∀ k ≤ m, MemLp (fun ω ↦ ‖M (g k) ω‖) 2 P := fun k hk ↦ by
      have hcond : M (g k) =ᵐ[P] P[M T | ℱ (g k)] :=
        (hg_last ▸ hM.condExp_ae_eq (hg_mono hk)).symm
      exact ((hMT.condExp (m := ℱ (g k)) (by norm_num)).ae_eq hcond.symm).norm
    have hps_mem : ∀ r ≤ m, MemLp (partialSups (fun k ω' ↦ ‖M (g k) ω'‖) r) 2 P := fun r ↦ by
      induction r with
      | zero => intro hr; simpa using hmem 0 hr
      | succ k ih =>
        intro hk
        rw [← Order.succ_eq_add_one, partialSups_succ]
        exact (ih ((Nat.le_succ k).trans hk)).sup (hmem (k + 1) hk)
    exact (hps_mem m le_rfl).integrable_sq
  calc ∫⁻ ω, (⨆ p ∈ F, ‖M (ratPt p) ω‖ₑ) ^ 2 ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal ((partialSups (fun k ω' ↦ ‖M (g k) ω'‖) m ω) ^ 2) ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        rw [ENNReal.ofReal_pow (hps_nn ω)]
        exact pow_le_pow_left (hsup_le ω) 2
    _ = ENNReal.ofReal (∫ ω, (partialSups (fun k ω' ↦ ‖M (g k) ω'‖) m ω) ^ 2 ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hps_int (.of_forall fun _ ↦ sq_nonneg _)).symm
    _ ≤ ENNReal.ofReal (4 * ∫ ω, ‖M (g m) ω‖ ^ 2 ∂P) := ENNReal.ofReal_le_ofReal hdoob
    _ = 4 * ENNReal.ofReal (∫ ω, ‖M T ω‖ ^ 2 ∂P) := by
        rw [hg_last, ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ = 4 * ∫⁻ ω, ‖M T ω‖ₑ ^ 2 ∂P := by
        congr 1
        rw [ofReal_integral_eq_lintegral_ofReal hMT.norm.integrable_sq
          (.of_forall fun _ ↦ sq_nonneg _)]
        refine lintegral_congr fun ω ↦ ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Continuous-time Doob $L^2$ maximal inequality**: for any $\mathcal{F}$-martingale $M$ on a
finite measure space with $M_T \in L^2(P)$,
$\int (\text{runningSupNorm } M\,T)^2\,\mathrm{d}P \le 4 \int \|M_T\|^2\,\mathrm{d}P$. -/
theorem lintegral_sq_runningSupNorm_le_of_martingale {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (T : ℝ≥0)
    (hMT : MemLp (M T) 2 P) :
    ∫⁻ ω, (runningSupNorm M T ω) ^ 2 ∂P ≤ 4 * ∫⁻ ω, ‖M T ω‖ₑ ^ 2 ∂P := by
  let Q := {p : ℕ × ℕ // ratPt p ≤ T}
  have hQ_ne : Nonempty Q := ⟨⟨(0, 0), by simp [ratPt]⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat Q
  let F : ℕ → Finset (ℕ × ℕ) := fun n ↦ (Finset.range (n + 1)).image (fun k ↦ (e k).val)
  have hFT : ∀ n, ∀ p ∈ F n, ratPt p ≤ T := fun n p hp ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
    exact (e k).property
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ (⨆ p ∈ F n, ‖M (ratPt p) ω‖ₑ) ^ 2
  have hf_meas : ∀ n, Measurable (f n) := fun n ↦
    (Measurable.iSup fun p ↦ Measurable.iSup fun _ ↦
      ((hM.stronglyAdapted (ratPt p)).mono (ℱ.le _)).measurable.eNorm).pow_const 2
  have hf_mono : Monotone f := fun i j hij ω ↦ by
    dsimp only [f]
    refine pow_le_pow_left (iSup₂_le fun p hp ↦ ?_) 2
    exact le_iSup₂_of_le p
      (Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hij 1)) hp) le_rfl
  have hf_sup : ∀ ω, (⨆ n, f n ω) = (runningSupNorm M T ω) ^ 2 := fun ω ↦ by
    apply le_antisymm
    · refine iSup_le fun n ↦ pow_le_pow_left (iSup₂_le fun p hp ↦ ?_) 2
      rw [runningSupNorm_apply]
      exact le_iSup₂_of_le p (hFT n p hp) le_rfl
    · rw [runningSupNorm_apply]
      have h1 : (⨆ (p : ℕ × ℕ) (_ : ratPt p ≤ T), ‖M (ratPt p) ω‖ₑ) ≤
          ⨆ n, (⨆ p ∈ F n, ‖M (ratPt p) ω‖ₑ) := by
        refine iSup₂_le fun p hp ↦ ?_
        obtain ⟨k, hk⟩ := he ⟨p, hp⟩
        have hpF : p ∈ F k := Finset.mem_image.mpr
          ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), congrArg Subtype.val hk⟩
        exact le_iSup_of_le k (le_iSup₂_of_le p hpF le_rfl)
      calc (⨆ (p : ℕ × ℕ) (_ : ratPt p ≤ T), ‖M (ratPt p) ω‖ₑ) ^ 2
          ≤ (⨆ n, ⨆ p ∈ F n, ‖M (ratPt p) ω‖ₑ) ^ 2 := pow_le_pow_left h1 2
        _ = ⨆ n, (⨆ p ∈ F n, ‖M (ratPt p) ω‖ₑ) ^ 2 := by
            apply le_antisymm
            · rw [sq, ENNReal.iSup_mul]
              refine iSup_le fun i ↦ ?_
              rw [ENNReal.mul_iSup]
              refine iSup_le fun j ↦ ?_
              let m := max i j
              have hi : (⨆ p ∈ F i, ‖M (ratPt p) ω‖ₑ) ≤ ⨆ p ∈ F m, ‖M (ratPt p) ω‖ₑ :=
                iSup₂_le fun p hp ↦ le_iSup₂_of_le p
                  (Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right
                    (le_max_left i j) 1)) hp) le_rfl
              have hj : (⨆ p ∈ F j, ‖M (ratPt p) ω‖ₑ) ≤ ⨆ p ∈ F m, ‖M (ratPt p) ω‖ₑ :=
                iSup₂_le fun p hp ↦ le_iSup₂_of_le p
                  (Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right
                    (le_max_right i j) 1)) hp) le_rfl
              exact (mul_le_mul' hi hj).trans (by rw [← sq]; exact le_iSup (fun n ↦ f n ω) m)
            · exact iSup_le fun n ↦
                pow_le_pow_left (le_iSup (fun k ↦ ⨆ p ∈ F k, ‖M (ratPt p) ω‖ₑ) n) 2
  calc ∫⁻ ω, (runningSupNorm M T ω) ^ 2 ∂P
      = ∫⁻ ω, ⨆ n, f n ω ∂P := lintegral_congr fun ω ↦ (hf_sup ω).symm
    _ = ⨆ n, ∫⁻ ω, f n ω ∂P := lintegral_iSup hf_meas hf_mono
    _ ≤ 4 * ∫⁻ ω, ‖M T ω‖ₑ ^ 2 ∂P :=
        iSup_le fun n ↦ lintegral_sq_finset_sup_le_of_martingale hM T hMT (F n) (hFT n)

end DoobMaximal

/-! ### 2. Continuous $L^2$ Itô integral construction, isometry, and linearity -/

section ItoIntegralConstruction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma lintegral_finset_sum_helper {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_simpleGains_of_memLp {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    (hτ : MonotoneOn τ (Set.Iic n)) (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) (t : ℝ≥0) :
    MemLp (simpleGains τ n a W t) 2 P := by
  have h := hW.memLp_sum_mul_sub_min (range n)
    (fun j hj ↦ hτ (by simpa using (mem_range.mp hj).le)
      (by simpa using Nat.succ_le_of_lt (mem_range.mp hj)) (Nat.le_succ j))
    (fun j hj ↦ ha j (mem_range.mp hj)) (fun j hj ↦ ha₂ j (mem_range.mp hj)) t
  have heq : simpleGains τ n a W t = fun ω ↦ ∑ i ∈ range n,
      a i ω * (W (min (τ (i + 1)) t) ω - W (min (τ i) t) ω) :=
    funext fun ω ↦ simpleGains_def τ n a W t ω
  rwa [heq]

private lemma martingale_simpleGains_of_memLp {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P) {τ : ℕ → ℝ≥0} {n : ℕ}
    {a : ℕ → Ω → ℝ} (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) :
    Martingale (simpleGains τ n a W) ℱ P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  induction n with
  | zero =>
    have heq : simpleGains τ 0 a W = 0 := by ext t ω; simp [simpleGains_def]
    rw [heq]; exact martingale_zero ℝ ℱ P
  | succ k ih =>
    have hτk : MonotoneOn τ (Set.Iic k) := hτ.mono (Set.Iic_subset_Iic.mpr k.le_succ)
    have hprev := ih hτk (fun j hj ↦ ha j (hj.trans k.lt_succ_self))
      (fun j hj ↦ ha₂ j (hj.trans k.lt_succ_self))
    have hterm := hW.martingale_mul_sub_min (hτ (by simp) (by simp) k.le_succ)
      (ha k k.lt_succ_self) ((ha₂ k k.lt_succ_self).integrable one_le_two)
    convert hprev.add hterm using 1
    ext t ω
    simp [simpleGains_def, sum_range_succ]

private lemma lintegral_sq_simpleHolding_eq_sum {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    (hτ : MonotoneOn τ (Set.Iic n)) (t : ℝ≥0) (ω : Ω) :
    ∫⁻ s, ‖simpleHolding τ n a s ω‖ₑ ^ 2 ∂timeMeasure t =
      ∑ j ∈ range n,
        ‖a j ω‖ₑ ^ 2 * ENNReal.ofReal ((min (τ (j + 1)) t : ℝ≥0) - (min (τ j) t : ℝ≥0)) := by
  have hdisj : ∀ j ∈ range n, ∀ k ∈ range n, j ≠ k →
      Disjoint (Ioc (τ j) (τ (j + 1))) (Ioc (τ k) (τ (k + 1))) := by
    intro j hj k hk hne
    rcases hne.lt_or_gt with hjk | hkj
    · refine Set.disjoint_left.mpr fun s hsj hsk ↦ ?_
      have hle : τ (j + 1) ≤ τ k :=
        hτ (by simpa using Nat.succ_le_of_lt (mem_range.mp hj))
          (by simpa using (mem_range.mp hk).le) (Nat.succ_le_of_lt hjk)
      exact (hsj.2.trans hle).not_gt hsk.1
    · refine Set.disjoint_left.mpr fun s hsj hsk ↦ ?_
      have hle : τ (k + 1) ≤ τ j :=
        hτ (by simpa using Nat.succ_le_of_lt (mem_range.mp hk))
          (by simpa using (mem_range.mp hj).le) (Nat.succ_le_of_lt hkj)
      exact (hsk.2.trans hle).not_gt hsj.1
  have hpt : ∀ s : ℝ≥0, ‖simpleHolding τ n a s ω‖ₑ ^ 2 =
      ∑ j ∈ range n, (Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ ‖a j ω‖ₑ ^ 2) s := fun s ↦ by
    rw [simpleHolding_def]
    by_cases hex : ∃ j ∈ range n, s ∈ Ioc (τ j) (τ (j + 1))
    · obtain ⟨j₀, hj₀, hs₀⟩ := hex
      have hsingle : ∀ {M : Type} [AddCommMonoid M] (f : ℕ → M),
          ∑ j ∈ range n, (Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ f j) s = f j₀ := fun f ↦
        (Finset.sum_eq_single j₀ (fun j hj hne ↦
          indicator_of_notMem (Set.disjoint_left.mp (hdisj j₀ hj₀ j hj hne.symm) hs₀) _)
          (fun h ↦ absurd hj₀ h)).trans (indicator_of_mem hs₀ _)
      rw [hsingle (fun j ↦ a j ω), hsingle (fun j ↦ ‖a j ω‖ₑ ^ 2)]
    · push Not at hex
      rw [Finset.sum_eq_zero fun j hj ↦ indicator_of_notMem (hex j hj) _,
        Finset.sum_eq_zero fun j hj ↦ indicator_of_notMem (hex j hj) _]
      simp
  simp_rw [hpt]
  rw [lintegral_finset_sum_helper _ fun j _ ↦ measurable_const.indicator measurableSet_Ioc]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, timeMeasure_Ioc]
  congr 1
  by_cases hle : τ j ≤ t
  · rw [min_eq_left hle]
  · have htl : t ≤ τ j := le_of_not_ge hle
    have hτle : τ j ≤ τ (j + 1) :=
      hτ (by simpa using (mem_range.mp hj).le)
        (by simpa using Nat.succ_le_of_lt (mem_range.mp hj)) (Nat.le_succ j)
    rw [min_eq_right htl, min_eq_right (htl.trans hτle), sub_self, ENNReal.ofReal_zero]
    exact ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr htl))

private lemma integrable_sq_simpleHolding {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P]
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ} (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) (ha₂ : ∀ j < n, MemLp (a j) 2 P)
    (t : ℝ≥0) :
    Integrable (fun p : ℝ≥0 × Ω ↦ simpleHolding τ n a p.1 p.2 ^ 2) ((timeMeasure t).prod P) := by
  have hpred := isStronglyPredictable_simpleHolding (ℱ := ℱ) ha
  have hsm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ simpleHolding τ n a p.1 p.2 ^ 2) :=
    (hpred.mono ℱ.predictable_le_prod).pow 2
  refine ⟨hsm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hnorm : (fun p : ℝ≥0 × Ω ↦ ‖simpleHolding τ n a p.1 p.2 ^ 2‖ₑ) =
      fun p ↦ ‖simpleHolding τ n a p.1 p.2‖ₑ ^ 2 := funext fun _ ↦ by simp
  have hmeas_sq : Measurable (fun p : ℝ≥0 × Ω ↦ ‖simpleHolding τ n a p.1 p.2‖ₑ ^ 2) :=
    ((hpred.mono ℱ.predictable_le_prod).measurable.eNorm).pow_const 2
  rw [hnorm, lintegral_prod_symm _ hmeas_sq.aemeasurable]
  simp_rw [lintegral_sq_simpleHolding_eq_sum hτ t]
  rw [lintegral_finset_sum_helper _ fun j hj ↦
    (((ha j (mem_range.mp hj)).mono (ℱ.le _)).measurable.eNorm.pow_const 2).mul_const _]
  refine ENNReal.sum_lt_top.mpr fun j hj ↦ ?_
  rw [lintegral_mul_const _
    (((ha j (mem_range.mp hj)).mono (ℱ.le _)).measurable.eNorm.pow_const 2)]
  have hlt : ∫⁻ ω, ‖a j ω‖ₑ ^ 2 ∂P < ⊤ := by
    have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
      (ha₂ j (mem_range.mp hj)).aestronglyMeasurable
    simp only [NNReal.coe_ofNat, ENNReal.rpow_two, ENNReal.coe_ofNat] at hpow
    rw [← hpow]
    exact ENNReal.pow_lt_top (ha₂ j (mem_range.mp hj)).eLpNorm_lt_top
  exact ENNReal.mul_lt_top hlt ENNReal.ofReal_lt_top

private lemma integral_sq_simpleHolding_inner {ℱ : Filtration ℝ≥0 mΩ} {τ : ℕ → ℝ≥0} {n : ℕ}
    {a : ℕ → Ω → ℝ} (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) (t : ℝ≥0) (ω : Ω) :
    ∫ s, simpleHolding τ n a s ω ^ 2 ∂timeMeasure t =
      ∑ j ∈ range n, a j ω ^ 2 * ((min (τ (j + 1)) t : ℝ≥0) - (min (τ j) t : ℝ≥0)) := by
  have hpred := isStronglyPredictable_simpleHolding (ℱ := ℱ) ha
  have h_l := lintegral_sq_simpleHolding_eq_sum (a := a) hτ t ω
  have h_int_s : Integrable (fun s ↦ simpleHolding τ n a s ω ^ 2) (timeMeasure t) := by
    have hsm_s : StronglyMeasurable (fun s ↦ simpleHolding τ n a s ω ^ 2) :=
      ((hpred.mono ℱ.predictable_le_prod).comp_measurable
        (measurable_id.prodMk measurable_const)).pow 2
    refine ⟨hsm_s.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hn : (fun s ↦ ‖simpleHolding τ n a s ω ^ 2‖ₑ) = fun s ↦ ‖simpleHolding τ n a s ω‖ₑ ^ 2 :=
      funext fun _ ↦ by simp
    rw [hn, h_l]
    exact ENNReal.sum_lt_top.mpr fun j _ ↦ ENNReal.mul_lt_top
      (ENNReal.pow_lt_top eNorm_lt_top) ENNReal.ofReal_lt_top
  have h_ofR := ofReal_integral_eq_lintegral_ofReal h_int_s (.of_forall fun _ ↦ sq_nonneg _)
  have h_rhs_nn : ∀ j ∈ range n, 0 ≤ a j ω ^ 2 *
      ((min (τ (j + 1)) t : ℝ≥0) - (min (τ j) t : ℝ≥0)) := fun j hj ↦ by
    have hle : τ j ≤ τ (j + 1) :=
      hτ (by simpa using (mem_range.mp hj).le)
        (by simpa using Nat.succ_le_of_lt (mem_range.mp hj)) (Nat.le_succ j)
    exact mul_nonneg (sq_nonneg _)
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (min_le_min_right t hle)))
  have h_eq_ofR : ENNReal.ofReal (∫ s, simpleHolding τ n a s ω ^ 2 ∂timeMeasure t) =
      ENNReal.ofReal (∑ j ∈ range n, a j ω ^ 2 *
        ((min (τ (j + 1)) t : ℝ≥0) - (min (τ j) t : ℝ≥0))) := by
    rw [h_ofR, ENNReal.ofReal_sum_of_nonneg h_rhs_nn]
    have h_con : (∫⁻ s, ENNReal.ofReal (simpleHolding τ n a s ω ^ 2) ∂timeMeasure t) =
        ∫⁻ s, ‖simpleHolding τ n a s ω‖ₑ ^ 2 ∂timeMeasure t :=
      lintegral_congr fun s ↦ by rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]; simp
    rw [h_con, h_l]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
    (Finset.sum_nonneg h_rhs_nn)).mp h_eq_ofR

private lemma integral_sq_simpleGains_eq {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    (hτ : MonotoneOn τ (Set.Iic n)) (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) (t : ℝ≥0) :
    ∫ ω, simpleGains τ n a W t ω ^ 2 ∂P =
      ∫ p, simpleHolding τ n a p.1 p.2 ^ 2 ∂((timeMeasure t).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h1 := hW.integral_sq_sum_mul_sub_min (range n)
    (fun j hj ↦ hτ (by simpa using (mem_range.mp hj).le)
      (by simpa using Nat.succ_le_of_lt (mem_range.mp hj)) (Nat.le_succ j))
    (fun i hi j hj hne ↦ by
      rcases hne.lt_or_gt with hij | hji
      · exact Or.inl (hτ (by simpa using Nat.succ_le_of_lt (mem_range.mp hi))
          (by simpa using (mem_range.mp hj).le) (Nat.succ_le_of_lt hij))
      · exact Or.inr (hτ (by simpa using Nat.succ_le_of_lt (mem_range.mp hj))
          (by simpa using (mem_range.mp hi).le) (Nat.succ_le_of_lt hji)))
    (fun j hj ↦ ha j (mem_range.mp hj)) (fun j hj ↦ ha₂ j (mem_range.mp hj)) t
  have hmem_prod := integrable_sq_simpleHolding (P := P) hτ ha ha₂ t
  simp_rw [simpleGains_def]
  rw [h1, integral_prod_symm _ hmem_prod]
  simp_rw [integral_sq_simpleHolding_inner hτ ha t]
  rw [integral_finsetSum _ fun j hj ↦ (ha₂ j (mem_range.mp hj)).integrable_sq.mul_const _]
  exact Finset.sum_congr rfl fun j _ ↦ (integral_mul_const _ _).symm

private lemma eLpNorm_simpleGains_eq_holding {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P) {τ : ℕ → ℝ≥0} {n : ℕ}
    {a : ℕ → Ω → ℝ} (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) (t : ℝ≥0) :
    eLpNorm (simpleGains τ n a W t) 2 P =
      eLpNorm (Function.uncurry (simpleHolding τ n a)) 2 ((timeMeasure t).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h1 := memLp_simpleGains_of_memLp hW hτ ha ha₂ t
  have h2 := integral_sq_simpleGains_eq hW hτ ha ha₂ t
  have hmem_h := integrable_sq_simpleHolding (P := P) hτ ha ha₂ t
  have hpred := isStronglyPredictable_simpleHolding (ℱ := ℱ) ha
  have hpowL := eLpNorm_nnreal_pow_eq_lintegral (p :=
    (2 : ℝ≥0)) (by norm_num) h1.aestronglyMeasurable
  have hpowR := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
    ((hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (μ := (timeMeasure t).prod P))
  simp only [NNReal.coe_ofNat, ENNReal.rpow_two, ENNReal.coe_ofNat] at hpowL hpowR
  have hsq_eq : eLpNorm (simpleGains τ n a W t) 2 P ^ (2 : ℝ) =
      eLpNorm (Function.uncurry (simpleHolding τ n a)) 2 ((timeMeasure t).prod P) ^ (2 : ℝ) := by
    rw [ENNReal.rpow_two, ENNReal.rpow_two, hpowL, hpowR]
    have hL : ∫⁻ ω, ‖simpleGains τ n a W t ω‖ₑ ^ 2 ∂P =
        ENNReal.ofReal (∫ ω, simpleGains τ n a W t ω ^ 2 ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal h1.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun ω ↦ by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]; simp
    have hR : ∫⁻ p, ‖Function.uncurry (simpleHolding τ n a) p‖ₑ ^ 2 ∂((timeMeasure t).prod P) =
        ENNReal.ofReal (∫ p, simpleHolding τ n a p.1 p.2 ^ 2 ∂((timeMeasure t).prod P)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hmem_h (.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun p ↦ by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        simp only [Real.norm_eq_abs, sq_abs]
        rfl
    rw [hL, hR, h2]
  exact ENNReal.rpow_left_injective (by norm_num : (2 : ℝ) ≠ 0) hsq_eq

private lemma eLpNorm_simpleGains_sub_eq {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    {τ₁ τ₂ : ℕ → ℝ≥0} {n₁ n₂ : ℕ} {a₁ a₂ : ℕ → Ω → ℝ}
    (hτ₁ : MonotoneOn τ₁ (Set.Iic n₁)) (hτ₂ : MonotoneOn τ₂ (Set.Iic n₂))
    (ha₁ : ∀ j < n₁, StronglyMeasurable[ℱ (τ₁ j)] (a₁ j))
    (ha₂ : ∀ j < n₂, StronglyMeasurable[ℱ (τ₂ j)] (a₂ j))
    {C₁ C₂ : ℝ} (hb₁ : ∀ j < n₁, ∀ ω, ‖a₁ j ω‖ ≤ C₁) (hb₂ : ∀ j < n₂, ∀ ω, ‖a₂ j ω‖ ≤ C₂)
    (t : ℝ≥0) :
    eLpNorm (fun ω ↦ simpleGains τ₁ n₁ a₁ W t ω - simpleGains τ₂ n₂ a₂ W t ω) 2 P =
      eLpNorm (fun p ↦ simpleHolding τ₁ n₁ a₁ p.1 p.2 - simpleHolding τ₂ n₂ a₂ p.1 p.2) 2
        ((timeMeasure t).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨N, ρ, c, _, hρ, hc_sm, hhold, hgain⟩ :=
    exists_simpleHolding_simpleGains_eq_sub ℱ hτ₁ hτ₂ ha₁ ha₂
  have hc₂ : ∀ j < N, MemLp (c j) 2 P := fun j hj ↦ by
    have hlt : ρ j < ρ (j + 1) :=
      hρ (by simp [hj.le]) (by simp [Nat.succ_le_of_lt hj]) (Nat.lt_succ_self j)
    let mid : ℝ≥0 := (ρ j + ρ (j + 1)) / 2
    have hmid : mid ∈ Ioc (ρ j) (ρ (j + 1)) := by
      have hlt' : (ρ j : ℝ) < (ρ (j + 1) : ℝ) := NNReal.coe_lt_coe.mpr hlt
      constructor
      · rw [← NNReal.coe_lt_coe]; change (ρ j : ℝ) < ((ρ j : ℝ) + ρ (j + 1)) / 2; linarith
      · rw [← NNReal.coe_le_coe]; change ((ρ j : ℝ) + ρ (j + 1)) / 2 ≤ (ρ (j + 1) : ℝ); linarith
    have hcj_eq : ∀ ω, c j ω = simpleHolding τ₁ n₁ a₁ mid ω - simpleHolding τ₂ n₂ a₂ mid ω :=
      fun ω ↦ by
        have h_single : simpleHolding ρ N c mid ω = c j ω := by
          rw [simpleHolding_def, Finset.sum_eq_single j]
          · exact indicator_of_mem hmid _
          · intro k hk hne
            refine indicator_of_notMem (fun hmk ↦ ?_) _
            rcases hne.lt_or_gt with hkj | hjk
            · have hle := hρ.monotoneOn (by simp [Nat.succ_le_of_lt (mem_range.mp hk)])
                (by simp [hj.le]) (Nat.succ_le_of_lt hkj)
              exact (hmk.2.trans hle).not_gt hmid.1
            · have hle := hρ.monotoneOn (by simp [Nat.succ_le_of_lt hj])
                (by simp [(mem_range.mp hk).le]) (Nat.succ_le_of_lt hjk)
              exact (hmid.2.trans hle).not_gt hmk.1
          · intro h; exact absurd (mem_range.mpr hj) h
        exact h_single.symm.trans (hhold mid ω)
    refine MemLp.of_bound ((hc_sm j hj).mono (ℱ.le _)).aestronglyMeasurable
      ((n₁ : ℝ) * max C₁ 0 + (n₂ : ℝ) * max C₂ 0) (.of_forall fun ω ↦ ?_)
    rw [hcj_eq ω]
    have hb_sh : ∀ {τ' : ℕ → ℝ≥0} {m : ℕ} {a' : ℕ → Ω → ℝ} {C : ℝ},
        (∀ i < m, ∀ ω, ‖a' i ω‖ ≤ C) → ‖simpleHolding τ' m a' mid ω‖ ≤ (m : ℝ) * max C 0 := by
      intro τ' m a' C hC
      rw [simpleHolding_def]
      calc ‖∑ i ∈ range m, (Ioc (τ' i) (τ' (i + 1))).indicator (fun _ ↦ a' i ω) mid‖
          ≤ ∑ i ∈ range m, ‖(Ioc (τ' i) (τ' (i + 1))).indicator (fun _ ↦ a' i ω) mid‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _i ∈ range m, max C 0 := Finset.sum_le_sum fun i hi ↦ by
            by_cases hm : mid ∈ Ioc (τ' i) (τ' (i + 1))
            · rw [indicator_of_mem hm]; exact (hC i (mem_range.mp hi) ω).trans (le_max_left _ _)
            · rw [indicator_of_notMem hm, norm_zero]; exact le_max_right _ _
        _ = (m : ℝ) * max C 0 := by simp
    exact (norm_sub_le _ _).trans (add_le_add (hb_sh hb₁) (hb_sh hb₂))
  have hg_eq : (fun ω ↦ simpleGains τ₁ n₁ a₁ W t ω - simpleGains τ₂ n₂ a₂ W t ω) =
      simpleGains ρ N c W t := funext fun ω ↦ (hgain W t ω).symm
  have hh_eq : (fun p : ℝ≥0 × Ω ↦ simpleHolding τ₁ n₁ a₁ p.1 p.2 - simpleHolding τ₂ n₂ a₂ p.1 p.2) =
      Function.uncurry (simpleHolding ρ N c) := funext fun p ↦ (hhold p.1 p.2).symm
  rw [hg_eq, hh_eq]
  exact eLpNorm_simpleGains_eq_holding hW hρ.monotoneOn hc_sm hc₂ t

private lemma integral_timeMeasure_eq_interval {g : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s, g s ∂timeMeasure t = ∫ r in (0 : ℝ)..(t : ℝ), g r.toNNReal := by
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hmap : (timeMeasure t).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) (t : ℝ)) := by
    rw [timeMeasure_def]
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (t : ℝ) = Ioc 0 t := by ext s; simp
    rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
      hemb.map_comap, NNReal.range_coe,
      Measure.restrict_restrict_of_subset fun x (hx : x ∈ Ioc (0 : ℝ) (t : ℝ)) ↦ hx.1.le]
  have him := hemb.integral_map (μ := timeMeasure t) (g := fun r : ℝ ↦ g r.toNNReal)
  rw [hmap] at him
  rw [intervalIntegral.integral_of_le t.coe_nonneg, him]
  exact integral_congr_ae (.of_forall fun s ↦ by simp)

private lemma tendstoUniformlyOn_of_geometric_diff {f : ℕ → ℝ≥0 → ℝ} {S : Set ℝ≥0} {M : ℕ}
    (hdiff : ∀ m ≥ M, ∀ t ∈ S, |f (m + 1) t - f m t| ≤ (1 / 2 : ℝ) ^ m) :
    TendstoUniformlyOn f
      (fun t ↦ EReal.toReal (Filter.limsup (fun m ↦ (f m t : EReal)) atTop)) atTop S := by
  have hcauchy : ∀ t ∈ S, CauchySeq (fun m ↦ f m t) := fun t ht ↦ by
    have hshift : CauchySeq (fun k ↦ f (k + M) t) :=
      cauchySeq_of_le_geometric (1 / 2) ((1 / 2 : ℝ) ^ M) (by norm_num) fun k ↦ by
        rw [dist_comm, Real.dist_eq]
        have h1 := hdiff (k + M) (Nat.le_add_left M k) t ht
        have h2 : (1 / 2 : ℝ) ^ (k + M) = (1 / 2 : ℝ) ^ M * (1 / 2 : ℝ) ^ k := by
          rw [pow_add, mul_comm]
        rw [h2] at h1
        simpa [Nat.add_assoc, Nat.add_comm 1 M] using h1
    rw [Metric.cauchySeq_iff] at hshift ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hshift ε hε
    refine ⟨N + M, fun i hi j hj ↦ ?_⟩
    have h1 := hN (i - M) (by omega) (j - M) (by omega)
    simpa [Nat.sub_add_cancel (by omega : M ≤ i), Nat.sub_add_cancel (by omega : M ≤ j)] using h1
  have hlim_eq : ∀ t ∈ S,
      Tendsto (fun m ↦ f m t) atTop
        (𝓝 (EReal.toReal (Filter.limsup (fun m ↦ (f m t : EReal)) atTop))) := fun t ht ↦ by
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hcauchy t ht)
    have hE : Tendsto (fun m ↦ (f m t : EReal)) atTop (𝓝 (L : EReal)) :=
      (continuous_coe_real_ereal.tendsto L).comp hL
    have hls : Filter.limsup (fun m ↦ (f m t : EReal)) atTop = (L : EReal) := hE.limsup_eq
    simpa [hls] using hL
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop (max M K)] with m hm t ht
  have hmM : M ≤ m := (le_max_left M K).trans hm
  have hmK : K ≤ m := (le_max_right M K).trans hm
  have htail : ∀ k : ℕ, |f (m + k) t - f m t| ≤ 2 * (1 / 2 : ℝ) ^ m := fun k ↦ by
    have htele : |f (m + k) t - f m t| ≤ ∑ i ∈ range k, |f (m + i + 1) t - f (m + i) t| := by
      induction k with
      | zero => simp
      | succ r ihr =>
        rw [Finset.sum_range_succ]
        have hstep := abs_sub_le (f (m + r + 1) t) (f (m + r) t) (f m t)
        have hidx : m + (r + 1) = m + r + 1 := (Nat.add_assoc m r 1).symm
        rw [hidx]; linarith
    have hgeom : ∑ i ∈ range k, (1 / 2 : ℝ) ^ (m + i) ≤ 2 * (1 / 2 : ℝ) ^ m := by
      have hs : ∑ i ∈ range k, (1 / 2 : ℝ) ^ (m + i) =
          (1 / 2 : ℝ) ^ m * ∑ i ∈ range k, (1 / 2 : ℝ) ^ i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ pow_add _ _ _
      rw [hs, geom_sum_eq (by norm_num)]
      have hle : ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) ≤ 2 := by
        have hnn : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
        have heq : ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ k) := by ring
        linarith
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
    exact htele.trans ((Finset.sum_le_sum fun i _ ↦
      hdiff (m + i) (hmM.trans (Nat.le_add_right m i)) t ht).trans hgeom)
  have hdist_lim : Tendsto (fun k ↦ |f (m + k) t - f m t|) atTop
      (𝓝 |EReal.toReal (Filter.limsup (fun j ↦ (f j t : EReal)) atTop) - f m t|) :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).tendsto _).comp
      ((hlim_eq t ht).comp (by simpa [Nat.add_comm] using tendsto_add_atTop_nat m))
  have hle : |EReal.toReal (Filter.limsup (fun j ↦ (f j t : EReal)) atTop) - f m t| ≤
      2 * (1 / 2 : ℝ) ^ m := le_of_tendsto hdist_lim (.of_forall htail)
  rw [Real.dist_eq]
  have hpow_le : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ K :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hmK
  linarith

private lemma integral_sq_rpow_half_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} (hh : MemLp h 2 μ) :
    (∫ x, |h x| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = (eLpNorm h 2 μ).toReal := by
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
    hh.aestronglyMeasurable
  simp only [NNReal.coe_ofNat, ENNReal.rpow_two, ENNReal.coe_ofNat] at hpow
  have hsq : ∫ x, |h x| ^ (2 : ℝ) ∂μ = (eLpNorm h 2 μ).toReal ^ 2 := by
    have h1 : ENNReal.ofReal (∫ x, |h x| ^ (2 : ℝ) ∂μ) = eLpNorm h 2 μ ^ 2 := by
      rw [hpow, ofReal_integral_eq_lintegral_ofReal
        (by simpa [Real.rpow_two] using hh.integrable_sq)
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      exact lintegral_congr fun x ↦ by
        rw [Real.rpow_two, sq_abs, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        simp [Real.norm_eq_abs]
    have h2 : ∫ x, |h x| ^ (2 : ℝ) ∂μ = (eLpNorm h 2 μ ^ 2).toReal := by
      rw [← h1, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    rw [h2, ENNReal.toReal_pow]
  rw [hsq, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num

private lemma tendsto_integral_sq_sub_of_eLpNorm_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ m, MemLp (f m) 2 μ) (hg : MemLp g 2 μ)
    (hlim : Tendsto (fun m ↦ eLpNorm (fun x ↦ f m x - g x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ x, |f m x ^ 2 - g x ^ 2| ∂μ) atTop (𝓝 0) := by
  have hle : ∀ m, ∫ x, |f m x ^ 2 - g x ^ 2| ∂μ ≤
      (eLpNorm (fun x ↦ f m x - g x) 2 μ).toReal *
        ((eLpNorm (f m) 2 μ).toReal + (eLpNorm g 2 μ).toReal) := fun m ↦ by
    have hfac : ∀ x, |f m x ^ 2 - g x ^ 2| = |(f m - g) x| * |(f m + g) x| := fun x ↦ by
      rw [← abs_mul]; congr 1; simp only [Pi.sub_apply, Pi.add_apply]; ring
    simp_rw [hfac]
    have hsub_m : MemLp (fun x ↦ |(f m - g) x|) (ENNReal.ofReal 2) μ := by
      rw [ENNReal.ofReal_ofNat]
      exact ((hf m).sub hg).abs
    have hadd_m : MemLp (fun x ↦ |(f m + g) x|) (ENNReal.ofReal 2) μ := by
      rw [ENNReal.ofReal_ofNat]
      exact ((hf m).add hg).abs
    have h1 := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      Real.HolderConjugate.two_two (.of_forall fun _ ↦ abs_nonneg _)
      (.of_forall fun _ ↦ abs_nonneg _) hsub_m hadd_m
    rw [integral_sq_rpow_half_eq ((hf m).sub hg), integral_sq_rpow_half_eq ((hf m).add hg)] at h1
    have h2 : (eLpNorm (f m + g) 2 μ).toReal ≤
        (eLpNorm (f m) 2 μ).toReal + (eLpNorm g 2 μ).toReal := by
      have hadd : eLpNorm (f m + g) 2 μ ≤ eLpNorm (f m) 2 μ + eLpNorm g 2 μ :=
        eLpNorm_add_le one_le_two
      exact (ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨(hf m).eLpNorm_ne_top, hg.eLpNorm_ne_top⟩) hadd).trans_eq
        (ENNReal.toReal_add (hf m).eLpNorm_ne_top hg.eLpNorm_ne_top)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 ENNReal.toReal_nonneg)
  have hL2_0 : Tendsto (fun m ↦ (eLpNorm (fun x ↦ f m x - g x) 2 μ).toReal) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    simpa [Function.comp_def] using h
  have hf_bdd : ∀ᶠ m in atTop, (eLpNorm (f m) 2 μ).toReal ≤ (eLpNorm g 2 μ).toReal + 1 := by
    filter_upwards [hlim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ≥0∞) < 1))] with m hm
    have hsp : f m = g + (fun x ↦ f m x - g x) := by ext x; simp
    have hle2 : eLpNorm (f m) 2 μ ≤ eLpNorm g 2 μ + 1 := by
      rw [hsp]
      exact (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl hm.le)
    exact (ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hg.eLpNorm_ne_top, by norm_num⟩) hle2).trans_eq
      (by rw [ENNReal.toReal_add hg.eLpNorm_ne_top (by norm_num)]; simp)
  have hrhs : Tendsto (fun m ↦ (eLpNorm (fun x ↦ f m x - g x) 2 μ).toReal *
      (2 * (eLpNorm g 2 μ).toReal + 1)) atTop (𝓝 0) := by
    simpa using hL2_0.mul_const (2 * (eLpNorm g 2 μ).toReal + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
  filter_upwards [hf_bdd] with m hm
  exact (hle m).trans (mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg)

private lemma eLpNorm_tendsto_of_sub_tendsto {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ} (hg : MemLp g 2 μ)
    (hlim : Tendsto (fun m ↦ eLpNorm (fun x ↦ f m x - g x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun m ↦ eLpNorm (f m) 2 μ) atTop (𝓝 (eLpNorm g 2 μ)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun m ↦ eLpNorm g 2 μ - eLpNorm (fun x ↦ f m x - g x) 2 μ)
    (h := fun m ↦ eLpNorm g 2 μ + eLpNorm (fun x ↦ f m x - g x) 2 μ)
    (by simpa using ENNReal.Tendsto.sub tendsto_const_nhds hlim (Or.inl hg.eLpNorm_ne_top))
    (by simpa using tendsto_const_nhds.add hlim)
    (.of_forall fun m ↦ tsub_le_iff_right.mpr ?_) (.of_forall fun m ↦ ?_)
  · have hsp : g = f m - (fun x ↦ f m x - g x) := by ext x; simp
    conv_lhs => rw [hsp]
    exact eLpNorm_sub_le one_le_two
  · have hsp : f m = g + (fun x ↦ f m x - g x) := by ext x; simp
    conv_lhs => rw [hsp]
    exact eLpNorm_add_le one_le_two

private lemma ae_eventually_runningSupNorm_le_of_cauchy {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {G : ℕ → ℝ≥0 → Ω → ℝ} (hG_mart : ∀ m, Martingale (G m) ℱ P)
    (hG_mem : ∀ m t, MemLp (G m t) 2 P)
    (hG_cauchy : ∀ (T : ℝ≥0) (m : ℕ), T ≤ (m : ℝ≥0) →
      eLpNorm (fun ω ↦ G (m + 1) T ω - G m T ω) 2 P ≤ 2 * (((1 / 4 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞))
    (N : ℕ) :
    ∀ᵐ ω ∂P, ∀ᶠ m in atTop,
      runningSupNorm (G (m + 1) - G m) N ω ≤ (((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) := by
  have hterm : ∀ m : ℕ, N ≤ m →
      P {ω | (((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) < runningSupNorm (G (m + 1) - G m) N ω} ≤
        16 * (((1 / 4 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) := fun m hNm ↦ by
    have hmeas_sup : Measurable (fun ω ↦ (runningSupNorm (G (m + 1) - G m) N ω) ^ 2) :=
      ((measurable_runningSupNorm ((hG_mart (m + 1)).sub (hG_mart m)).stronglyAdapted N).mono
        (ℱ.le N) le_rfl).pow_const 2
    have hmark : ((((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) ^ 2) *
        P {ω | (((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) ≤ runningSupNorm (G (m + 1) - G m) N ω} ≤
        ∫⁻ ω, (runningSupNorm (G (m + 1) - G m) N ω) ^ 2 ∂P := by
      have hsub1 : {ω | (((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) ≤
            runningSupNorm (G (m + 1) - G m) N ω} ⊆
          {ω | ((((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) ^ 2) ≤
            (runningSupNorm (G (m + 1) - G m) N ω) ^ 2} :=
        fun _ hω ↦ Set.mem_ofPred.mpr (pow_le_pow_left (Set.mem_ofPred.mp hω) 2)
      calc ((((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) ^ 2) *
            P {ω | (((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) ≤ runningSupNorm (G (m + 1) - G m) N ω}
          ≤ ((((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) ^ 2) *
            P {ω | ((((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) ^ 2) ≤
              (runningSupNorm (G (m + 1) - G m) N ω) ^ 2} := by
            gcongr
        _ ≤ ∫⁻ ω, (runningSupNorm (G (m + 1) - G m) N ω) ^ 2 ∂P :=
            mul_meas_ge_le_lintegral₀ hmeas_sup.aemeasurable _
    have hdoob := lintegral_sq_runningSupNorm_le_of_martingale
      ((hG_mart (m + 1)).sub (hG_mart m)) N ((hG_mem (m + 1) N).sub (hG_mem m N))
    have hsq_rhs : ∫⁻ ω, ‖(G (m + 1) - G m) N ω‖ₑ ^ 2 ∂P ≤
        4 * (((1 / 16 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) := by
      have hc := hG_cauchy N m (by exact_mod_cast hNm)
      have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
        ((hG_mem (m + 1) N).sub (hG_mem m N)).aestronglyMeasurable
      simp only [NNReal.coe_ofNat, ENNReal.rpow_two, ENNReal.coe_ofNat] at hpow
      change ∫⁻ ω, ‖(G (m + 1) N - G m N) ω‖ₑ ^ 2 ∂P ≤ _
      rw [← hpow]
      calc eLpNorm (G (m + 1) N - G m N) 2 P ^ 2
          ≤ (2 * (((1 / 4 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞)) ^ 2 := pow_le_pow_left hc 2
        _ = 4 * (((1 / 16 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) := by
            rw [mul_pow, ← ENNReal.coe_pow, ← pow_mul, Nat.mul_comm, pow_mul]
            norm_num
    have hpow2 : ((((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) ^ 2) =
        (((1 / 4 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_pow, ← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    have hle1 : (((1 / 4 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) *
        P {ω | (((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) < runningSupNorm (G (m + 1) - G m) N ω} ≤
        16 * (((1 / 16 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) := by
      have hsub2 : {ω | (((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) <
            runningSupNorm (G (m + 1) - G m) N ω} ⊆
          {ω | (((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) ≤ runningSupNorm (G (m + 1) - G m) N ω} :=
        fun _ h ↦ Set.mem_ofPred.mpr (Set.mem_ofPred.mp h).le
      rw [← hpow2]
      calc ((((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) ^ 2) *
            P {ω | (((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) < runningSupNorm (G (m + 1) - G m) N ω}
          ≤ ((((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) ^ 2) *
            P {ω | (((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) ≤ runningSupNorm (G (m + 1) - G m) N ω} := by
            gcongr
        _ ≤ 4 * ∫⁻ ω, ‖(G (m + 1) - G m) N ω‖ₑ ^ 2 ∂P := hmark.trans hdoob
        _ ≤ 4 * (4 * (((1 / 16 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞)) := by gcongr
        _ = 16 * (((1 / 16 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) := by ring
    have hdiv : (((1 / 16 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) =
        (((1 / 4 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) * (((1 / 4 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_mul, ← mul_pow]; norm_num
    rw [hdiv, ← mul_assoc, mul_comm (16 : ℝ≥0∞), mul_assoc] at hle1
    have hpos : (((1 / 4 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (pow_pos (by norm_num : (0 : ℝ≥0) < 1 / 4) m).ne'
    exact (ENNReal.mul_le_mul_iff_right hpos ENNReal.coe_ne_top).mp hle1
  have hsum : (∑' m : ℕ, P {ω | (((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) <
      runningSupNorm (G (m + 1) - G m) N ω}) ≠ ⊤ := by
    have htail : (∑' m : ℕ, (if N ≤ m then
        P {ω | (((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) <
          runningSupNorm (G (m + 1) - G m) N ω} else 0)) ≠ ⊤ := by
      have hgeom : (∑' m : ℕ, 16 * (((1 / 4 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞)) ≠ ⊤ := by
        rw [ENNReal.tsum_mul_left]
        exact ENNReal.mul_ne_top (by norm_num)
          (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_geometric (by norm_num)))
      refine ne_top_of_le_ne_top hgeom (tsum_le_tsum fun m ↦ ?_)
      split_ifs with hNm
      · exact hterm m hNm
      · exact bot_le
    have hhead : (∑' m : ℕ, (if m < N then
        P {ω | (((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) <
          runningSupNorm (G (m + 1) - G m) N ω} else 0)) ≠ ⊤ := by
      rw [tsum_eq_sum (s := Finset.range N) (fun m hm ↦ by
        have h : ¬ m < N := by simpa [Finset.mem_range] using hm
        simp [h])]
      exact ENNReal.sum_ne_top.mpr fun m _ ↦ by
        split_ifs
        · exact measure_ne_top P _
        · exact ENNReal.zero_ne_top
    have hsum_eq : (∑' m : ℕ, P {ω | (((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) <
          runningSupNorm (G (m + 1) - G m) N ω}) =
        (∑' m : ℕ, if m < N then P {ω | (((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) <
          runningSupNorm (G (m + 1) - G m) N ω} else 0) +
        (∑' m : ℕ, if N ≤ m then P {ω | (((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) <
          runningSupNorm (G (m + 1) - G m) N ω} else 0) := by
      rw [← tsum_add]
      refine tsum_congr fun m ↦ ?_
      by_cases h : m < N
      · simp [h, not_le.mpr h]
      · simp [h, not_lt.mp h]
    rw [hsum_eq]
    exact ENNReal.add_ne_top.mpr ⟨hhead, htail⟩
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with m hm
  exact not_lt.mp hm

private lemma tendsto_measure_lintegral_sq_of_eLpNorm {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [SFinite P] {D : ℕ → ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hpred : ∀ m, IsStronglyPredictable ℱ (D m))
    (hlim : Tendsto (fun m ↦ eLpNorm (fun p : ℝ≥0 × Ω ↦ D m p.1 p.2) 2
      ((timeMeasure t).prod P)) atTop (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ε ≤ ∫⁻ s, ‖D m s ω‖ₑ ^ 2 ∂timeMeasure t}) atTop (𝓝 0) := by
  have hε' : min ε 1 ≠ 0 := ne_of_gt (lt_min hε zero_lt_one)
  have hε'_top : min ε 1 ≠ ⊤ := ne_of_lt ((min_le_right ε 1).trans_lt ENNReal.one_lt_top)
  have hsq0 : Tendsto (fun m ↦ eLpNorm (fun p : ℝ≥0 × Ω ↦ D m p.1 p.2) 2
      ((timeMeasure t).prod P) ^ 2) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((ENNReal.continuous_pow 2).tendsto 0).comp hlim
  have hdiv0 : Tendsto (fun m ↦ eLpNorm (fun p : ℝ≥0 × Ω ↦ D m p.1 p.2) 2
      ((timeMeasure t).prod P) ^ 2 / min ε 1) atTop (𝓝 0) := by
    simp_rw [div_eq_mul_inv]
    simpa using ENNReal.Tendsto.mul_const hsq0 (Or.inr (ENNReal.inv_ne_top.mpr hε'))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv0
    (fun _ ↦ bot_le) fun m ↦ ?_
  have hsub : {ω | ε ≤ ∫⁻ s, ‖D m s ω‖ₑ ^ 2 ∂timeMeasure t} ⊆
      {ω | min ε 1 ≤ ∫⁻ s, ‖D m s ω‖ₑ ^ 2 ∂timeMeasure t} :=
    fun _ h ↦ (min_le_left ε 1).trans h
  refine (measure_mono hsub).trans ?_
  have hmeas_m : Measurable (fun p : ℝ≥0 × Ω ↦ ‖D m p.1 p.2‖ₑ ^ 2) :=
    (((hpred m).mono ℱ.predictable_le_prod).measurable.eNorm).pow_const 2
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
    (((hpred m).mono ℱ.predictable_le_prod).aestronglyMeasurable (μ := (timeMeasure t).prod P))
  simp only [NNReal.coe_ofNat, ENNReal.rpow_two, ENNReal.coe_ofNat] at hpow
  have h1 := mul_meas_ge_le_lintegral₀ (μ := P)
    (hmeas_m.lintegral_prod_left' (μ := timeMeasure t)).aemeasurable (min ε 1)
  rw [← lintegral_prod_symm _ hmeas_m.aemeasurable] at h1
  change min ε 1 * _ ≤ ∫⁻ z, ‖Function.uncurry (D m) z‖ₑ ^ 2 ∂((timeMeasure t).prod P) at h1
  rw [← hpow] at h1
  exact (ENNReal.le_div_iff_mul_le (Or.inl hε') (Or.inl hε'_top)).mpr (by rwa [mul_comm])

private lemma exists_isItoIntegral_core {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    ∃ I : ℝ≥0 → Ω → ℝ,
      IsItoIntegral ℱ P W H I ∧
      IsStronglyPredictable ℱ I ∧
      Martingale I ℱ P ∧
      (∀ᵐ ω ∂P, I 0 ω = 0) ∧
      (∀ t : ℝ≥0, MemLp (I t) 2 P) ∧
      (∀ t : ℝ≥0, ∫ ω, I t ω ^ 2 ∂P = ∫ p, H p.1 p.2 ^ 2 ∂((timeMeasure t).prod P)) ∧
      Martingale (fun t ω ↦ I t ω ^ 2 - ∫ u in (0 : ℝ)..(t : ℝ), H u.toNNReal ω ^ 2) ℱ P ∧
      (∀ T : ℝ≥0, ∫⁻ ω, (runningSupNorm I T ω) ^ 2 ∂P ≤
        4 * ∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂((timeMeasure T).prod P)) ∧
      (∃ (n : ℕ → ℕ) (τ : ℕ → ℕ → ℝ≥0) (a : ℕ → ℕ → Ω → ℝ) (C : ℕ → ℝ),
        (∀ m, τ m 0 = 0) ∧ (∀ m, StrictMonoOn (τ m) (Set.Iic (n m))) ∧
        (∀ m j, j < n m → StronglyMeasurable[ℱ (τ m j)] (a m j)) ∧
        (∀ m j, j < n m → ∀ ω, ‖a m j ω‖ ≤ C m) ∧
        (∀ T : ℝ≥0, Tendsto (fun m ↦ eLpNorm
          (fun p ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2) 2
          ((timeMeasure T).prod P)) atTop (𝓝 0)) ∧
        (∀ᵐ ω ∂P, ∀ N : ℕ, TendstoUniformlyOn
          (fun m t ↦ simpleGains (τ m) (n m) (a m) W t ω) (fun t ↦ I t ω)
          atTop (Icc (0 : ℝ≥0) N))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hex : ∀ m : ℕ, ∃ (n : ℕ) (τ : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ) (C : ℝ),
      τ 0 = 0 ∧ StrictMonoOn τ (Set.Iic n) ∧
      (∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) ∧
      (∀ j < n, ∀ ω, ‖a j ω‖ ≤ C) ∧
      eLpNorm (fun p ↦ simpleHolding τ n a p.1 p.2 - H p.1 p.2) 2
        ((timeMeasure m).prod P) < (((1 / 4 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) := fun m ↦
    ℱ.exists_simpleHolding_eLpNorm_sub_lt_timeMeasure P m hH.isStronglyPredictable
      (hH.memLp_timeMeasure m)
      (by exact_mod_cast (pow_pos (by norm_num : (0 : ℝ≥0) < 1 / 4) m))
  choose n τ a C hτ0 hτ ha hb herr using hex
  let K : ℕ → ℝ≥0 → Ω → ℝ := fun m ↦ simpleHolding (τ m) (n m) (a m)
  let G : ℕ → ℝ≥0 → Ω → ℝ := fun m ↦ simpleGains (τ m) (n m) (a m) W
  have ha₂ : ∀ m j, j < n m → MemLp (a m j) 2 P := fun m j hj ↦
    MemLp.of_bound ((ha m j hj).mono (ℱ.le _)).aestronglyMeasurable (C m) (.of_forall (hb m j hj))
  have hG_mart : ∀ m, Martingale (G m) ℱ P := fun m ↦
    martingale_simpleGains_of_memLp hW (hτ m).monotoneOn (ha m) (ha₂ m)
  have hG_mem : ∀ m t, MemLp (G m t) 2 P := fun m t ↦
    memLp_simpleGains_of_memLp hW (hτ m).monotoneOn (ha m) (ha₂ m) t
  have hG_cont : ∀ m, ∀ᵐ ω ∂P, Continuous (fun t ↦ G m t ω) := fun m ↦
    hcW.mono fun _ hω ↦ continuous_simpleGains hω
  have hK_err : ∀ (T : ℝ≥0) (m : ℕ), T ≤ (m : ℝ≥0) →
      eLpNorm (fun p ↦ K m p.1 p.2 - H p.1 p.2) 2 ((timeMeasure T).prod P) ≤
        (((1 / 4 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) := fun T m hTm ↦
    (eLpNorm_mono_measure _ (Measure.prod_mono (timeMeasure_mono hTm) le_rfl)).trans (herr m).le
  have hG_cauchy : ∀ (T : ℝ≥0) (m : ℕ), T ≤ (m : ℝ≥0) →
      eLpNorm (fun ω ↦ G (m + 1) T ω - G m T ω) 2 P ≤
        2 * (((1 / 4 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) := by
    intro T m hTm
    rw [eLpNorm_simpleGains_sub_eq hW (hτ (m + 1)).monotoneOn (hτ m).monotoneOn
      (ha (m + 1)) (ha m) (hb (m + 1)) (hb m) T]
    have hsplit : (fun p : ℝ≥0 × Ω ↦ K (m + 1) p.1 p.2 - K m p.1 p.2) =
        (fun p ↦ K (m + 1) p.1 p.2 - H p.1 p.2) - (fun p ↦ K m p.1 p.2 - H p.1 p.2) := by
      ext p; simp
    rw [hsplit]
    have hpow_le : ((1 / 4 : ℝ≥0) ^ (m + 1) : ℝ≥0) ≤ (1 / 4 : ℝ≥0) ^ m := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) (by rw [← NNReal.coe_le_coe]; norm_num)
    calc eLpNorm _ 2 ((timeMeasure T).prod P)
        ≤ eLpNorm (fun p ↦ K (m + 1) p.1 p.2 - H p.1 p.2) 2 ((timeMeasure T).prod P) +
          eLpNorm (fun p ↦ K m p.1 p.2 - H p.1 p.2) 2 ((timeMeasure T).prod P) :=
          eLpNorm_sub_le one_le_two
      _ ≤ (((1 / 4 : ℝ≥0) ^ (m + 1) : ℝ≥0) : ℝ≥0∞) + (((1 / 4 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) :=
          add_le_add (hK_err T (m + 1) (hTm.trans (by exact_mod_cast Nat.le_succ m)))
            (hK_err T m hTm)
      _ ≤ (((1 / 4 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) + (((1 / 4 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) :=
          add_le_add (ENNReal.coe_le_coe.mpr hpow_le) le_rfl
      _ = 2 * (((1 / 4 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) := (two_mul _).symm
  have h_unif := ae_eventually_runningSupNorm_le_of_cauchy hG_mart hG_mem hG_cauchy
  let I₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦
    EReal.toReal (Filter.limsup (fun m ↦ (G m t ω : EReal)) atTop)
  have hI₀_adp : StronglyAdapted ℱ I₀ := fun t ↦
    (measurable_ereal_toReal.comp (Measurable.limsup fun m ↦
      measurable_coe_real_ereal.comp ((hG_mart m).stronglyAdapted t).measurable)).stronglyMeasurable
  have hI₀_lim : ∀ᵐ ω ∂P, ∀ N : ℕ,
      TendstoUniformlyOn (fun m t ↦ G m t ω) (fun t ↦ I₀ t ω) atTop (Icc (0 : ℝ≥0) N) := by
    filter_upwards [ae_all_iff.mpr hG_cont, ae_all_iff.mpr h_unif] with ω hωc hωu N
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hωu N)
    refine tendstoUniformlyOn_of_geometric_diff (M := M) fun m hm t ht ↦ ?_
    have h1 : ‖(G (m + 1) - G m) t ω‖ₑ ≤ runningSupNorm (G (m + 1) - G m) N ω :=
      le_runningSupNorm_of_continuous ((hωc (m + 1)).sub (hωc m)) ht.2
    have h2 := h1.trans (hM m hm)
    rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs] at h2
    have h3 : (((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
      rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl
    rw [h3] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
  have hI₀_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ I₀ t ω) := by
    filter_upwards [ae_all_iff.mpr hG_cont, hI₀_lim] with ω hωc hωl
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨N, hN⟩ := exists_nat_gt (t : ℝ)
    have ht_lt : t < (N : ℝ≥0) := by exact_mod_cast hN
    have hco : ContinuousOn (fun s ↦ I₀ s ω) (Icc (0 : ℝ≥0) N) :=
      (hωl N).continuousOn (.of_forall fun m ↦ (hωc m).continuousOn)
    exact hco.continuousAt
      (mem_nhds_iff.mpr ⟨Set.Iio (N : ℝ≥0), fun _ hx ↦ ⟨bot_le, hx.le⟩, isOpen_Iio, ht_lt⟩)
  have hI₀_zero : ∀ᵐ ω ∂P, I₀ 0 ω = 0 := .of_forall fun ω ↦ by
    have hG0 : ∀ m, G m 0 ω = 0 := fun m ↦ by simp [G, simpleGains_def]
    simp [I₀, hG0]
  have hI₀_ae_lim : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, Tendsto (fun m ↦ G m t ω) atTop (𝓝 (I₀ t ω)) := fun t ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge t
    exact hI₀_lim.mono fun ω hω ↦ (hω N).tendsto_at ⟨bot_le, hN⟩
  have hI₀_L2_conv : ∀ t : ℝ≥0,
      Tendsto (fun m ↦ eLpNorm (fun ω ↦ G m t ω - I₀ t ω) 2 P) atTop (𝓝 0) := by
    intro t
    obtain ⟨N, hN⟩ := exists_nat_ge t
    have hbound : ∀ m ≥ N, eLpNorm (fun ω ↦ G m t ω - I₀ t ω) 2 P ≤
        4 * (((1 / 4 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) := fun m hm ↦ by
      have h_fatou : eLpNorm (fun ω ↦ G m t ω - I₀ t ω) 2 P ≤
          liminf (fun k ↦ eLpNorm (fun ω ↦ G m t ω - G (m + k) t ω) 2 P) atTop :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm
          (fun k ↦ ((hG_mem m t).sub (hG_mem (m + k) t)).aestronglyMeasurable)
          (fun ω ↦ G m t ω - I₀ t ω)
          ((((hG_mart m).stronglyAdapted t).mono (ℱ.le t)).sub
            ((hI₀_adp t).mono (ℱ.le t))).aestronglyMeasurable
          ((hI₀_ae_lim t).mono fun ω hω ↦
            tendsto_const_nhds.sub
              (hω.comp (by simpa [Nat.add_comm] using tendsto_add_atTop_nat m)))
      refine h_fatou.trans (liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_)
      have h_le_k : ∀ k : ℕ, eLpNorm (fun ω ↦ G m t ω - G (m + k) t ω) 2 P ≤
          4 * (((1 / 4 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) := fun k ↦ by
        have hsum_k : eLpNorm (fun ω ↦ G m t ω - G (m + k) t ω) 2 P ≤
            ∑ i ∈ range k, eLpNorm (fun ω ↦ G (m + i + 1) t ω - G (m + i) t ω) 2 P := by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ]
            have hsp : (fun ω ↦ G m t ω - G (m + (k + 1)) t ω) =
                (fun ω ↦ G m t ω - G (m + k) t ω) +
                  -(fun ω ↦ G (m + k + 1) t ω - G (m + k) t ω) := by
              ext ω; rw [← Nat.add_assoc]; simp
            rw [hsp]
            refine (eLpNorm_add_le one_le_two).trans ?_
            rw [eLpNorm_neg]
            exact add_le_add ih le_rfl
        refine hsum_k.trans ?_
        calc ∑ i ∈ range k, eLpNorm (fun ω ↦ G (m + i + 1) t ω - G (m + i) t ω) 2 P
            ≤ ∑ i ∈ range k, 2 * (((1 / 4 : ℝ≥0) ^ (m + i) : ℝ≥0) : ℝ≥0∞) :=
              Finset.sum_le_sum fun i _ ↦
                hG_cauchy t (m + i) (hN.trans (by exact_mod_cast hm.trans (Nat.le_add_right m i)))
          _ ≤ 2 * ((((1 / 4 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) * 2) := by
              have hfactor : ∑ i ∈ range k, 2 * (((1 / 4 : ℝ≥0) ^ (m + i) : ℝ≥0) : ℝ≥0∞) =
                  2 * ((((1 / 4 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) *
                    ∑ i ∈ range k, (((1 / 4 : ℝ≥0) ^ i : ℝ≥0) : ℝ≥0∞)) := by
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [← mul_assoc, pow_add, ENNReal.coe_mul, mul_assoc]
              rw [hfactor]
              gcongr
              have hgeom : (∑ i ∈ range k, (1 / 4 : ℝ≥0) ^ i) ≤ 2 := by
                rw [← NNReal.coe_le_coe]; push_cast
                rw [geom_sum_eq (by norm_num)]
                have heq : ((1 / 4 : ℝ) ^ k - 1) / (1 / 4 - 1) =
                    (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ k) := by ring
                have hnn : 0 ≤ (1 / 4 : ℝ) ^ k := by positivity
                linarith
              exact_mod_cast hgeom
          _ = 4 * (((1 / 4 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) := by ring
      obtain ⟨k, hk⟩ := hb.exists
      exact hk.trans (h_le_k k)
    have hlim0 : Tendsto (fun m : ℕ ↦ 4 * (((1 / 4 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ ((1 / 4 : ℝ≥0) ^ m : ℝ≥0)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one bot_le (by rw [← NNReal.coe_lt_coe]; norm_num)
      simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_coe.mpr h1) (Or.inr (by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
      (.of_forall fun _ ↦ bot_le) (eventually_atTop.mpr ⟨N, hbound⟩)
  have hI₀_mem : ∀ t : ℝ≥0, MemLp (I₀ t) 2 P := fun t ↦ by
    obtain ⟨m, hm⟩ :=
      ((hI₀_L2_conv t).eventually (eventually_lt_nhds (by norm_num : (0 : ℝ≥0∞) < 1))).exists
    have hsp : I₀ t = G m t - (fun ω ↦ G m t ω - I₀ t ω) := by ext ω; simp
    rw [hsp]
    have hdiff_mem : MemLp (fun ω ↦ G m t ω - I₀ t ω) 2 P :=
      (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr (hm.trans ENNReal.one_lt_top)
    exact (hG_mem m t).sub hdiff_mem
  have hI₀_L1_conv : ∀ t : ℝ≥0,
      Tendsto (fun m ↦ eLpNorm (fun ω ↦ G m t ω - I₀ t ω) 1 P) atTop (𝓝 0) := fun t ↦ by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hI₀_L2_conv t)
      (.of_forall fun _ ↦ bot_le) (.of_forall fun m ↦ ?_)
    have h := eLpNorm_le_eLpNorm_of_exponent_le (f := fun ω ↦ G m t ω - I₀ t ω) (μ := P)
      (p := 1) (q := 2) one_le_two
    simpa [probReal_univ] using h
  have hI₀_mart : Martingale I₀ ℱ P := by
    refine (hI₀_adp.martingale_iff_setIntegral_eq fun t ↦ (hI₀_mem t).integrable one_le_two).mpr ?_
    intro s t hst A hA
    have hlim_set : ∀ u : ℝ≥0,
        Tendsto (fun m ↦ ∫ ω in A, G m u ω ∂P) atTop (𝓝 (∫ ω in A, I₀ u ω ∂P)) := fun u ↦ by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hl1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hI₀_L1_conv u)
      simp only [ENNReal.toReal_zero] at hl1
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hl1 ε hε
      refine ⟨M, fun m hm ↦ ?_⟩
      rw [Real.dist_eq, ← integral_sub ((hG_mem m u).integrable one_le_two).integrableOn
        ((hI₀_mem u).integrable one_le_two).integrableOn]
      have hle : |∫ ω in A, (G m u ω - I₀ u ω) ∂P| ≤
          (eLpNorm (fun ω ↦ G m u ω - I₀ u ω) 1 P).toReal := by
        calc |∫ ω in A, (G m u ω - I₀ u ω) ∂P|
            ≤ ∫ ω in A, |G m u ω - I₀ u ω| ∂P := abs_integral_le_integral_abs
          _ ≤ ∫ ω, |G m u ω - I₀ u ω| ∂P :=
              setIntegral_le_integral ((hG_mem m u).sub (hI₀_mem u) |>.integrable one_le_two).abs
                (.of_forall fun _ ↦ abs_nonneg _)
          _ = (eLpNorm (fun ω ↦ G m u ω - I₀ u ω) 1 P).toReal := by
              have hdiff_m : AEStronglyMeasurable (fun ω ↦ G m u ω - I₀ u ω) P :=
                ((hG_mem m u).sub (hI₀_mem u)).aestronglyMeasurable
              rw [eLpNorm_one_eq_lintegral_eNorm hdiff_m]
              have hint_abs : Integrable (fun ω ↦ |G m u ω - I₀ u ω|) P :=
                ((hG_mem m u).sub (hI₀_mem u) |>.integrable one_le_two).abs
              rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _),
                ofReal_integral_eq_lintegral_ofReal hint_abs (.of_forall fun _ ↦ abs_nonneg _)]
              congr 1; exact lintegral_congr fun ω ↦ by rw [Real.eNorm_eq_ofReal_abs]
      have hlt := hM m hm
      rw [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hlt
      exact hle.trans_lt hlt
    exact tendsto_nhds_unique (hlim_set s)
      ((hlim_set t).congr fun m ↦ ((hG_mart m).setIntegral_eq hst hA).symm)
  have hK_lim0 : ∀ u : ℝ≥0, Tendsto (fun m ↦ eLpNorm (fun p ↦ K m p.1 p.2 - H p.1 p.2) 2
      ((timeMeasure u).prod P)) atTop (𝓝 0) := fun u ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge u
    have h1 : Tendsto (fun m : ℕ ↦ ((1 / 4 : ℝ≥0) ^ m : ℝ≥0)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one bot_le (by rw [← NNReal.coe_lt_coe]; norm_num)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ENNReal.tendsto_coe.mpr h1)
      (.of_forall fun _ ↦ bot_le) (eventually_atTop.mpr ⟨N, fun m hm ↦
        hK_err u m (hN.trans (by exact_mod_cast hm))⟩)
  have hH_mem : ∀ u : ℝ≥0, MemLp (Function.uncurry H) 2 ((timeMeasure u).prod P) := fun u ↦
    hH.memLp_timeMeasure u
  have hI₀_iso : ∀ t : ℝ≥0,
      ∫ ω, I₀ t ω ^ 2 ∂P = ∫ p, H p.1 p.2 ^ 2 ∂((timeMeasure t).prod P) := by
    intro t
    have h_eLp_eq : eLpNorm (I₀ t) 2 P = eLpNorm (Function.uncurry H) 2 ((timeMeasure t).prod P) :=
      tendsto_nhds_unique
        (eLpNorm_tendsto_of_sub_tendsto (hI₀_mem t) (hI₀_L2_conv t))
        ((eLpNorm_tendsto_of_sub_tendsto (hH_mem t) (hK_lim0 t)).congr fun m ↦
          (eLpNorm_simpleGains_eq_holding hW (hτ m).monotoneOn (ha m) (ha₂ m) t).symm)
    have hpowL := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
      (hI₀_mem t).aestronglyMeasurable
    have hpowR := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
      (hH_mem t).aestronglyMeasurable
    simp only [NNReal.coe_ofNat, ENNReal.rpow_two, ENNReal.coe_ofNat] at hpowL hpowR
    have hofR : ENNReal.ofReal (∫ ω, I₀ t ω ^ 2 ∂P) =
        ENNReal.ofReal (∫ p, H p.1 p.2 ^ 2 ∂((timeMeasure t).prod P)) := by
      have hL0 := ofReal_integral_eq_lintegral_ofReal (hI₀_mem t).integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)
      have hR0 := ofReal_integral_eq_lintegral_ofReal (hH_mem t).integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)
      change ENNReal.ofReal (∫ ω, I₀ t ω ^ 2 ∂P) =
        ENNReal.ofReal (∫ p, Function.uncurry H p ^ 2 ∂((timeMeasure t).prod P))
      rw [hL0, hR0]
      have hL1 : ∫⁻ ω, ENNReal.ofReal (I₀ t ω ^ 2) ∂P = ∫⁻ ω, ‖I₀ t ω‖ₑ ^ 2 ∂P :=
        lintegral_congr fun ω ↦ by rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]; simp
      have hR1 : ∫⁻ p, ENNReal.ofReal (Function.uncurry H p ^ 2) ∂((timeMeasure t).prod P) =
          ∫⁻ p, ‖Function.uncurry H p‖ₑ ^ 2 ∂((timeMeasure t).prod P) :=
        lintegral_congr fun p ↦ by
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]; simp
      rw [hL1, hR1, ← hpowL, ← hpowR, h_eLp_eq]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)).mp hofR
  have hH2_pred : IsStronglyPredictable ℱ (fun t ω ↦ H t ω ^ 2) := hH.isStronglyPredictable.pow 2
  have hH2_prog : IsStronglyProgressive ℱ (fun t ω ↦ H t ω ^ 2) := hH2_pred.isStronglyProgressive
  have hI₀_sq_mart :
      Martingale (fun t ω ↦ I₀ t ω ^ 2 - ∫ u in (0 : ℝ)..(t : ℝ), H u.toNNReal ω ^ 2) ℱ P := by
    have hQ_adp : StronglyAdapted ℱ
        (fun t ω ↦ I₀ t ω ^ 2 - ∫ u in (0 : ℝ)..(t : ℝ), H u.toNNReal ω ^ 2) := fun t ↦
      ((hI₀_adp t).pow 2).sub (hH2_prog.stronglyAdapted_timeIntegral t)
    have hH_int : ∀ u : ℝ≥0, Integrable (fun ω ↦ ∫ r in (0 : ℝ)..(u : ℝ), H r.toNNReal ω ^ 2) P :=
      fun u ↦ by
        have h : Integrable (fun ω ↦ ∫ r, H r ω ^ 2 ∂timeMeasure u) P :=
          (hH_mem u).integrable_sq.integral_prod_right
        simpa only [integral_timeMeasure_eq_interval u] using h
    refine (hQ_adp.martingale_iff_setIntegral_eq
      fun t ↦ (hI₀_mem t).integrable_sq.sub (hH_int t)).mpr fun s t hst A hA ↦ ?_
    have hlim_sq : ∀ u : ℝ≥0, Tendsto (fun m ↦ ∫ ω in A, G m u ω ^ 2 ∂P) atTop
        (𝓝 (∫ ω in A, I₀ u ω ^ 2 ∂P)) := fun u ↦ by
      have hdiff_L1 := tendsto_integral_sq_sub_of_eLpNorm_two (fun m ↦ hG_mem m u) (hI₀_mem u)
        (hI₀_L2_conv u)
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hdiff_L1 ε hε
      refine ⟨M, fun m hm ↦ ?_⟩
      rw [Real.dist_eq, ← integral_sub (hG_mem m u).integrable_sq.integrableOn
        (hI₀_mem u).integrable_sq.integrableOn]
      have hle : |∫ ω in A, (G m u ω ^ 2 - I₀ u ω ^ 2) ∂P| ≤
          ∫ ω, |G m u ω ^ 2 - I₀ u ω ^ 2| ∂P :=
        abs_integral_le_integral_abs.trans
          (setIntegral_le_integral ((hG_mem m u).integrable_sq.sub (hI₀_mem u).integrable_sq).abs
            (.of_forall fun _ ↦ abs_nonneg _))
      have hlt := hM m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hlt
      exact hle.trans_lt hlt
    have hlim_E : ∀ u : ℝ≥0, Tendsto (fun m ↦ ∫ ω in A,
        (∑ j ∈ range (n m), a m j ω ^ 2 *
          ((min (τ m (j + 1)) u : ℝ≥0) - (min (τ m j) u : ℝ≥0))) ∂P) atTop
        (𝓝 (∫ ω in A, (∫ r in (0 : ℝ)..(u : ℝ), H r.toNNReal ω ^ 2) ∂P)) := fun u ↦ by
      have hK_mem : ∀ m, MemLp (Function.uncurry (K m)) 2 ((timeMeasure u).prod P) := fun m ↦
        (memLp_two_iff_integrable_sq (((isStronglyPredictable_simpleHolding
          (ha m)).mono ℱ.predictable_le_prod).aestronglyMeasurable)).mpr
          (integrable_sq_simpleHolding (P := P) (hτ m).monotoneOn (ha m) (ha₂ m) u)
      have hdiff_L1 := tendsto_integral_sq_sub_of_eLpNorm_two hK_mem (hH_mem u) (hK_lim0 u)
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hdiff_L1 ε hε
      refine ⟨M, fun m hm ↦ ?_⟩
      have hK_eq : ∀ ω, (∑ j ∈ range (n m), a m j ω ^ 2 *
            ((min (τ m (j + 1)) u : ℝ≥0) - (min (τ m j) u : ℝ≥0))) =
          ∫ r, K m r ω ^ 2 ∂timeMeasure u := fun ω ↦
        (integral_sq_simpleHolding_inner (hτ m).monotoneOn (ha m) u ω).symm
      have hH_eq : ∀ ω, (∫ r in (0 : ℝ)..(u : ℝ), H r.toNNReal ω ^ 2) =
          ∫ r, H r ω ^ 2 ∂timeMeasure u := fun ω ↦
        (integral_timeMeasure_eq_interval (g := fun r ↦ H r ω ^ 2) u).symm
      simp_rw [hK_eq, hH_eq]
      have hK_int : Integrable (fun ω ↦ ∫ r, K m r ω ^ 2 ∂timeMeasure u) P :=
        (hK_mem m).integrable_sq.integral_prod_right
      have hH_int' : Integrable (fun ω ↦ ∫ r, H r ω ^ 2 ∂timeMeasure u) P :=
        (hH_mem u).integrable_sq.integral_prod_right
      rw [Real.dist_eq, ← integral_sub hK_int.integrableOn hH_int'.integrableOn]
      have hbound_A : |∫ ω in A, ((∫ r, K m r ω ^ 2 ∂timeMeasure u) -
            ∫ r, H r ω ^ 2 ∂timeMeasure u) ∂P| ≤
          ∫ p, |K m p.1 p.2 ^ 2 - H p.1 p.2 ^ 2| ∂((timeMeasure u).prod P) := by
        have hdiff_int :
            Integrable (fun p : ℝ≥0 × Ω ↦ |K m p.1 p.2 ^ 2 - H p.1 p.2 ^ 2|)
              ((timeMeasure u).prod P) :=
          ((hK_mem m).integrable_sq.sub (hH_mem u).integrable_sq).abs
        rw [integral_prod_symm _ hdiff_int]
        refine abs_integral_le_integral_abs.trans ?_
        refine (setIntegral_le_integral (hK_int.sub hH_int').abs
          (.of_forall fun _ ↦ abs_nonneg _)).trans ?_
        refine integral_mono_ae (hK_int.sub hH_int').abs hdiff_int.integral_prod_right ?_
        filter_upwards [(hK_mem m).integrable_sq.prod_left_ae,
          (hH_mem u).integrable_sq.prod_left_ae]
          with ω h1 h2
        change Integrable (fun r ↦ K m r ω ^ 2) (timeMeasure u) at h1
        change Integrable (fun r ↦ H r ω ^ 2) (timeMeasure u) at h2
        dsimp only [Pi.sub_apply]
        rw [← integral_sub h1 h2]
        exact abs_integral_le_integral_abs
      have hlt := hM m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hlt
      exact hbound_A.trans_lt hlt
    have hmart_m : ∀ m, (∫ ω in A, G m s ω ^ 2 ∂P) -
        (∫ ω in A, (∑ j ∈ range (n m), a m j ω ^ 2 *
          ((min (τ m (j + 1)) s : ℝ≥0) - (min (τ m j) s : ℝ≥0))) ∂P) =
        (∫ ω in A, G m t ω ^ 2 ∂P) -
        (∫ ω in A, (∑ j ∈ range (n m), a m j ω ^ 2 *
          ((min (τ m (j + 1)) t : ℝ≥0) - (min (τ m j) t : ℝ≥0))) ∂P) := fun m ↦ by
      have hm := (hW.martingale_sq_simpleGains_sub (hτ m).monotoneOn (ha m)
        (ha₂ m)).setIntegral_eq hst hA
      have hE_int : ∀ u : ℝ≥0, Integrable (fun ω ↦ ∑ j ∈ range (n m), a m j ω ^ 2 *
          ((min (τ m (j + 1)) u : ℝ≥0) - (min (τ m j) u : ℝ≥0))) P := fun u ↦
        integrable_finsetSum _ fun j hj ↦ (ha₂ m j (mem_range.mp hj)).integrable_sq.mul_const _
      rw [integral_sub (hG_mem m s).integrable_sq.integrableOn (hE_int s).integrableOn,
        integral_sub (hG_mem m t).integrable_sq.integrableOn (hE_int t).integrableOn] at hm
      exact hm
    rw [integral_sub (hI₀_mem s).integrable_sq.integrableOn (hH_int s).integrableOn,
      integral_sub (hI₀_mem t).integrable_sq.integrableOn (hH_int t).integrableOn]
    exact tendsto_nhds_unique ((hlim_sq s).sub (hlim_E s))
      (((hlim_sq t).sub (hlim_E t)).congr fun m ↦ (hmart_m m).symm)
  have hI₀_ito : IsItoIntegral ℱ P W H I₀ := by
    refine ⟨hH.isStronglyPredictable, hI₀_cont, fun t ↦ ?_⟩
    refine ⟨n, τ, a, fun m ↦ (hτ m).monotoneOn, ha, fun ε hε ↦ ?_, ?_⟩
    · exact tendsto_measure_lintegral_sq_of_eLpNorm
        (D := fun m s ω ↦ K m s ω - H s ω)
        (fun m ↦ (isStronglyPredictable_simpleHolding (ha m)).sub hH.isStronglyPredictable)
        (hK_lim0 t) hε
    · change TendstoInMeasure P (fun m ↦ G m t) atTop (I₀ t)
      exact tendstoInMeasure_of_tendsto_ae (fun m ↦ (hG_mem m t).aestronglyMeasurable)
        (hI₀_ae_lim t)
  obtain ⟨I, hI_loc, hI_indist⟩ :=
    hI₀_adp.exists_locallyBrownianIntegrable_indist_of_ae_continuous hI₀_cont
  have hI_pred : IsStronglyPredictable ℱ I := hI_loc.isStronglyPredictable
  have hI_adp : StronglyAdapted ℱ I := hI_pred.stronglyAdapted
  have hI_ito : IsItoIntegral ℱ P W H I := hI₀_ito.congr hI_indist.symm
  have hI_mem : ∀ t : ℝ≥0, MemLp (I t) 2 P :=
    fun t ↦ (hI₀_mem t).ae_eq (hI_indist.ae_eq_eval t).symm
  have hI_mart : Martingale I ℱ P :=
    ⟨hI_adp, fun {s t} hst ↦ (condExp_congr_ae (hI_indist.ae_eq_eval t)).trans
      ((hI₀_mart.condExp_ae_eq hst).trans (hI_indist.ae_eq_eval s).symm)⟩
  have hI_sq_mart :
      Martingale (fun t ω ↦ I t ω ^ 2 - ∫ u in (0 : ℝ)..(t : ℝ), H u.toNNReal ω ^ 2) ℱ P := by
    refine ⟨fun t ↦ ((hI_adp t).pow 2).sub (hH2_prog.stronglyAdapted_timeIntegral t),
      fun {s t} hst ↦ ?_⟩
    have hae : ∀ u : ℝ≥0, (fun ω ↦ I u ω ^ 2 - ∫ r in (0 : ℝ)..(u : ℝ), H r.toNNReal ω ^ 2) =ᵐ[P]
        fun ω ↦ I₀ u ω ^ 2 - ∫ r in (0 : ℝ)..(u : ℝ), H r.toNNReal ω ^ 2 := fun u ↦
      (hI_indist.ae_eq_eval u).mono fun ω hω ↦ by dsimp only; rw [hω]
    exact (condExp_congr_ae (hae t)).trans ((hI₀_sq_mart.condExp_ae_eq hst).trans (hae s).symm)
  refine ⟨I, hI_ito, hI_pred, hI_mart, ?_, hI_mem, ?_, hI_sq_mart, ?_, ?_⟩
  · filter_upwards [hI_indist.ae_eq_eval 0, hI₀_zero] with ω h1 h2; rw [h1, h2]
  · intro t
    rw [integral_congr_ae ((hI_indist.ae_eq_eval t).mono fun ω hω ↦ by rw [hω]), hI₀_iso t]
  · intro T
    have hdoob := lintegral_sq_runningSupNorm_le_of_martingale hI_mart T (hI_mem T)
    have hnorm_eq : ∫⁻ ω, ‖I T ω‖ₑ ^ 2 ∂P = ∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂((timeMeasure T).prod P) := by
      have hofR : ∀ {α : Type _} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ},
          MemLp f 2 μ → ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) := fun hf ↦ by
        rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
        exact lintegral_congr fun _ ↦ by
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]; simp
      rw [hofR (hI_mem T), show (∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂((timeMeasure T).prod P)) =
          ENNReal.ofReal (∫ p, H p.1 p.2 ^ 2 ∂((timeMeasure T).prod P)) from hofR (hH_mem T),
        integral_congr_ae ((hI_indist.ae_eq_eval T).mono fun ω hω ↦ by rw [hω]), hI₀_iso T]
    rwa [hnorm_eq] at hdoob
  · refine ⟨n, τ, a, C, hτ0, hτ, ha, hb, hK_lim0, ?_⟩
    filter_upwards [hI_indist, hI₀_lim] with ω hω1 hω2 N
    exact (hω2 N).congr_right fun t _ ↦ (hω1 t).symm

/-- **Continuous $L^2$ Itô integral existence**: for any `TauCeti.BrownianIntegrable` integrand $H$
against an almost surely continuous filtered pre-Brownian motion $(\mathcal{F}, W, P)$, there exists
a predictable, almost surely continuous square-integrable $\mathcal{F}$-martingale $I$ satisfying
`TauCeti.Probability.IsItoIntegral ℱ P W H I`, the Itô isometry, the square compensator martingale
property, and the continuous-time Doob $L^2$ maximal inequality. -/
theorem exists_isItoIntegral_of_brownianIntegrable {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    ∃ I : ℝ≥0 → Ω → ℝ,
      IsItoIntegral ℱ P W H I ∧
      IsStronglyPredictable ℱ I ∧
      Martingale I ℱ P ∧
      (∀ᵐ ω ∂P, I 0 ω = 0) ∧
      (∀ t : ℝ≥0, MemLp (I t) 2 P) ∧
      (∀ t : ℝ≥0, ∫ ω, I t ω ^ 2 ∂P = ∫ p, H p.1 p.2 ^ 2 ∂((timeMeasure t).prod P)) ∧
      Martingale (fun t ω ↦ I t ω ^ 2 - ∫ u in (0 : ℝ)..(t : ℝ), H u.toNNReal ω ^ 2) ℱ P ∧
      (∀ T : ℝ≥0, ∫⁻ ω, (runningSupNorm I T ω) ^ 2 ∂P ≤
        4 * ∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂((timeMeasure T).prod P)) := by
  obtain ⟨I, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := exists_isItoIntegral_core hW hcW hH
  exact ⟨I, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Any Itô integral of a `TauCeti.BrownianIntegrable` integrand can be approximated simultaneously
in $L^2(\mathrm{timeMeasure}\,T \times P)$ by uniformly bounded simple holdings and almost surely
uniformly on compact time intervals by their simple gains. -/
theorem exists_bounded_simpleGains_approx_of_isItoIntegral {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H I : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (hI : IsItoIntegral ℱ P W H I) :
    ∃ (n : ℕ → ℕ) (τ : ℕ → ℕ → ℝ≥0) (a : ℕ → ℕ → Ω → ℝ) (C : ℕ → ℝ),
      (∀ m, τ m 0 = 0) ∧ (∀ m, StrictMonoOn (τ m) (Set.Iic (n m))) ∧
      (∀ m j, j < n m → StronglyMeasurable[ℱ (τ m j)] (a m j)) ∧
      (∀ m j, j < n m → ∀ ω, ‖a m j ω‖ ≤ C m) ∧
      (∀ T : ℝ≥0, Tendsto (fun m ↦ eLpNorm
        (fun p ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2) 2
        ((timeMeasure T).prod P)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, ∀ N : ℕ, TendstoUniformlyOn
        (fun m t ↦ simpleGains (τ m) (n m) (a m) W t ω) (fun t ↦ I t ω)
        atTop (Icc (0 : ℝ≥0) N)) := by
  obtain ⟨I', hI', _, _, _, _, _, _, _, n, τ, a, C, hτ0, hτ, ha, hb, hK, hG⟩ :=
    exists_isItoIntegral_core hW hcW hH
  have hind : I' ≡ᵐ[P] I := isItoIntegral_unique hW hI' hI
  refine ⟨n, τ, a, C, hτ0, hτ, ha, hb, hK, ?_⟩
  filter_upwards [hind, hG] with ω hω1 hω2 N
  exact (hω2 N).congr_right fun t _ ↦ hω1 t

/-- Every Itô integral of a `TauCeti.BrownianIntegrable` integrand starts at $0$ a.s., lies in
$L^2(P)$ at each time, satisfies the Itô isometry, and obeys the continuous-time Doob $L^2$ maximal
inequality. -/
theorem properties_of_isItoIntegral_brownianIntegrable {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H I : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (hI : IsItoIntegral ℱ P W H I) :
    (∀ᵐ ω ∂P, I 0 ω = 0) ∧
    (∀ t : ℝ≥0, MemLp (I t) 2 P) ∧
    (∀ t : ℝ≥0, ∫ ω, I t ω ^ 2 ∂P = ∫ p, H p.1 p.2 ^ 2 ∂((timeMeasure t).prod P)) ∧
    (∀ T : ℝ≥0, ∫⁻ ω, (runningSupNorm I T ω) ^ 2 ∂P ≤
      4 * ∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂((timeMeasure T).prod P)) := by
  obtain ⟨I', hI', _, _, h0, hmem, hiso, _, hdoob, _⟩ := exists_isItoIntegral_core hW hcW hH
  have hind : I' ≡ᵐ[P] I := isItoIntegral_unique hW hI' hI
  refine ⟨?_, fun t ↦ (hmem t).ae_eq (hind.ae_eq_eval t), fun t ↦ ?_, fun T ↦ ?_⟩
  · filter_upwards [hind.ae_eq_eval 0, h0] with ω h1 h2; rw [← h1, h2]
  · have hsq : (fun ω ↦ I t ω ^ 2) =ᵐ[P] fun ω ↦ I' t ω ^ 2 :=
      (hind.ae_eq_eval t).mono fun ω hω ↦ by dsimp only; rw [hω]
    rw [integral_congr_ae hsq, hiso t]
  · have hsup : (fun ω ↦ (runningSupNorm I T ω) ^ 2) =ᵐ[P]
        fun ω ↦ (runningSupNorm I' T ω) ^ 2 :=
      hind.mono fun ω hω ↦ by
        simp only [runningSupNorm_apply]
        congr 1; refine iSup_congr fun p ↦ iSup_congr fun _ ↦ by rw [hω]
    rw [lintegral_congr_ae hsup]
    exact hdoob T

end ItoIntegralConstruction

end ProbabilityTheory

end
