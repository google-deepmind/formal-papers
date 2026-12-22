module

public import PaperLib.Analysis.Noncompactness.Basic
public import PaperLib.Dynamics.FixedPoints.KuratowskiMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Order.Disjointed
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Bochner-Integral and Equicontinuous Noncompactness Estimates

Comparison inequalities between the Hausdorff and Kuratowski measures of noncompactness, Bothe's
separable sequence extraction, Ambrosetti's supremum and interval-integral formulas for bounded
equicontinuous families in `C(Set.Icc a b, E)`, and the Heinz--Mönch Bochner-integral
noncompactness inequalities on separable and arbitrary real Banach spaces, proved under standard
Lean axioms.

## Main declarations

* `Metric.hausdorffNoncompactness_le_kuratowskiMeasure`,
  `Metric.kuratowskiMeasure_le_two_mul_hausdorffNoncompactness`.
* `Metric.exists_seq_hausdorffNoncompactness_le_two_mul`,
  `Metric.exists_seq_hausdorffNoncompactness_le_two_mul_add`.
* `Metric.continuous_hausdorffNoncompactness_eval_Icc`,
  `Metric.hausdorffNoncompactness_continuousMap_Icc_eq_sSup`,
  `Metric.isGreatest_hausdorffNoncompactness_eval_Icc`,
  `Metric.hausdorffNoncompactness_intervalIntegral_image_le`.
* `Metric.integrableOn_hausdorffNoncompactness_range_of_separableSpace`,
  `Metric.hausdorffNoncompactness_range_intervalIntegral_le_of_separableSpace`,
  `Metric.exists_integrableOn_hausdorffNoncompactness_intervalIntegral_le`,
  `Metric.hausdorffNoncompactness_range_intervalIntegral_le_two_mul`.
* `Metric.hausdorffNoncompactness_range_unitIndicator`,
  `Metric.hausdorffNoncompactness_range_single_zeroAtInfty_nat_real`,
  `Metric.hausdorffNoncompactness_range_intervalIntegral_const_eq_zero`,
  `Metric.hausdorffNoncompactness_range_intervalIntegral_smul_single`.

## References

* Anjali Jaiswal, D. Bahuguna, *Study of fractional evolution equations involving Hilfer
  fractional derivative of order $1<\gamma<2$ and type $0 \leq \delta \leq 1$*, arXiv:1907.11470
  (2019) (source licensed under CC BY 4.0).
-/

public section
namespace Metric
open Set Filter Topology Bornology MeasureTheory
open scoped NNReal Pointwise ZeroAtInfty BoundedContinuousFunction

/-! ### 1. Kuratowski Comparison and Bothe's Separable Reduction -/
section KuratowskiAndBothe
variable {X : Type*} [PseudoMetricSpace X]
private lemma inf'_dist_nonneg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (x : X) (f : ι → X) :
    0 ≤ s.inf' hs fun i ↦ dist x (f i) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' hs fun i ↦ dist x (f i); rw [hi]; exact dist_nonneg

/-- For every bounded set `Q` in a pseudometric space, `χ(Q) ≤ α(Q)`. -/
theorem hausdorffNoncompactness_le_kuratowskiMeasure {Q : Set X} (hQ : IsBounded Q) :
    hausdorffNoncompactness Q ≤ Dynamics.kuratowskiMeasure Q :=
  (hausdorffNoncompactness_le_istratescuNoncompactness hQ).trans
    (istratescuNoncompactness_le_kuratowskiMeasure hQ)

/-- For every bounded set `Q` in a pseudometric space, `α(Q) ≤ 2 * χ(Q)`. -/
theorem kuratowskiMeasure_le_two_mul_hausdorffNoncompactness {Q : Set X} (hQ : IsBounded Q) :
    Dynamics.kuratowskiMeasure Q ≤ 2 * hausdorffNoncompactness Q :=
  kuratowskiMeasure_le_two_mul_hausdorff hQ

private noncomputable def botheDist {Q : Set X} {n : ℕ} (v : Fin (n + 1) → Q) (y : X) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ dist y (v i).val

private noncomputable def bothePrefix {Q : Set X} (hQ : IsBounded Q) (hne : Q.Nonempty) :
    ∀ n : ℕ, Fin (n + 1) → Q
  | 0 => fun _ ↦ ⟨hne.some, hne.some_mem⟩
  | n + 1 =>
    let v := bothePrefix hQ hne n
    let hex := exists_lt_of_lt_csSup (hne.image (botheDist v))
      (sub_lt_self (sSup (botheDist v '' Q)) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2)))
    Fin.snoc v ⟨((mem_image _ _ _).mp hex.choose_spec.1).choose,
      ((mem_image _ _ _).mp hex.choose_spec.1).choose_spec.1⟩

private lemma bothePrefix_eq {Q : Set X} (hQ : IsBounded Q) (hne : Q.Nonempty) {k n : ℕ}
    (hkn : k ≤ n) : bothePrefix hQ hne n ⟨k, Nat.lt_succ_of_le hkn⟩ =
      bothePrefix hQ hne k ⟨k, Nat.lt_succ_self k⟩ := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    have hc : (⟨k, Nat.lt_succ_of_le (Nat.le_succ_of_le hkm)⟩ : Fin (m + 2)) =
        (⟨k, Nat.lt_succ_of_le hkm⟩ : Fin (m + 1)).castSucc := rfl
    rw [hc]; simp only [bothePrefix, Fin.snoc_castSucc, ih]

/-- **Bothe's separable reduction** (Bothe 1998): `∃ u` in `Q` with `χ(Q) ≤ 2 * χ(Set.range u)`. -/
theorem exists_seq_hausdorffNoncompactness_le_two_mul {Q : Set X} (hQ : IsBounded Q)
    (hne : Q.Nonempty) : ∃ u : ℕ → X, range u ⊆ Q ∧
      hausdorffNoncompactness Q ≤ 2 * hausdorffNoncompactness (range u) := by
  let pfx := bothePrefix hQ hne; let u : ℕ → X := fun k ↦ (pfx k ⟨k, Nat.lt_succ_self k⟩).val
  have huQ : range u ⊆ Q := by rintro _ ⟨k, rfl⟩; exact (pfx k _).property
  let g : ℕ → X → ℝ := fun n ↦ botheDist (pfx n)
  have hg_bdd : ∀ n, BddAbove (g n '' Q) := fun n ↦ ⟨diam Q, by
    rintro _ ⟨y, hyQ, rfl⟩; exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin (n + 1)))).trans
      (dist_le_diam_of_mem hQ hyQ (pfx n 0).property)⟩
  let r : ℕ → ℝ := fun n ↦ sSup (g n '' Q)
  have hr0 : ∀ n, 0 ≤ r n := fun n ↦ (inf'_dist_nonneg Finset.univ_nonempty hne.some
    fun i ↦ (pfx n i).val).trans (le_csSup (hg_bdd n) (mem_image_of_mem (g n) hne.some_mem))
  have hr_step : ∀ n, r n - 1 / ((n : ℝ) + 2) < g n (u (n + 1)) := fun n ↦ by
    let hex := exists_lt_of_lt_csSup (hne.image (g n))
      (sub_lt_self (r n) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2)))
    have hu_eq : u (n + 1) = ((mem_image _ _ _).mp hex.choose_spec.1).choose := by
      change (bothePrefix hQ hne (n + 1) (Fin.last (n + 1))).val = _; simp [bothePrefix]
    rw [hu_eq, ((mem_image _ _ _).mp hex.choose_spec.1).choose_spec.2]; exact hex.choose_spec.2
  let rStar : ℝ := ⨅ n : ℕ, r n
  have hr_bdd : BddBelow (range r) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hr0 n⟩
  have hQ_le : hausdorffNoncompactness Q ≤ rStar := le_of_forall_pos_le_add fun δ hδ ↦ by
    obtain ⟨_, ⟨n, rfl⟩, hn_lt⟩ :=
      (csInf_lt_iff hr_bdd (range_nonempty r)).mp (lt_add_of_pos_right rStar (half_pos hδ))
    refine hausdorffNoncompactness_le_of_hasFiniteEpsNet
      (add_pos_of_nonneg_of_pos (le_ciInf hr0) hδ)
      ⟨range fun i : Fin (n + 1) ↦ (pfx n i).val, finite_range _, isEpsNet_def.mpr fun y hyQ ↦ ?_⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i : Fin (n + 1) ↦ dist y (pfx n i).val)
    have hgi : g n y = dist y (pfx n i).val := hi
    exact ⟨_, mem_range_self i, by linarith [le_csSup (hg_bdd n) (mem_image_of_mem (g n) hyQ)]⟩
  refine ⟨u, huQ, hQ_le.trans ?_⟩; by_contra hlt; push Not at hlt
  let ε := (hausdorffNoncompactness (range u) + rStar / 2) / 2
  obtain ⟨S, hSf, hSn⟩ := hasFiniteEpsNet_of_hausdorffNoncompactness_lt (hQ.subset huQ)
    (show hausdorffNoncompactness (range u) < ε by dsimp [ε]; linarith)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr (show 2 * ε < rStar by dsimp [ε]; linarith))
  have : Finite S := hSf.to_subtype
  let idx : ℕ → S := fun j ↦ ⟨(hSn (u (N + 1 + j)) (mem_range_self _)).choose,
    (hSn (u (N + 1 + j)) (mem_range_self _)).choose_spec.1⟩
  have hidx : ∀ j, dist (u (N + 1 + j)) (idx j).val < ε := fun j ↦
    (hSn (u (N + 1 + j)) (mem_range_self _)).choose_spec.2
  obtain ⟨j₁, j₂, hj_ne, hj_eq⟩ := Finite.exists_ne_map_eq_of_infinite idx
  wlog hj_lt : j₁ < j₂ generalizing j₁ j₂
  · exact this j₂ j₁ hj_ne.symm hj_eq.symm (lt_of_le_of_ne (not_lt.mp hj_lt) hj_ne.symm)
  let m₁ := N + 1 + j₁; let n := N + j₂; have hm₁_le : m₁ ≤ n := by omega
  have hd₂ : dist (u (n + 1)) (idx j₁).val < ε := by
    rw [show n + 1 = N + 1 + j₂ by omega, hj_eq]; exact hidx j₂
  have hup : dist (u (n + 1)) (u m₁) < 2 * ε :=
    (dist_triangle_right _ _ (idx j₁).val).trans_lt (by linarith [hidx j₁])
  have hinf : g n (u (n + 1)) ≤ dist (u (n + 1)) (pfx n ⟨m₁, Nat.lt_succ_of_le hm₁_le⟩).val :=
    Finset.inf'_le _ (Finset.mem_univ _)
  have h_eq : (pfx n ⟨m₁, Nat.lt_succ_of_le hm₁_le⟩).val = u m₁ :=
    congr_arg Subtype.val (bothePrefix_eq hQ hne hm₁_le)
  rw [h_eq] at hinf
  have hinv : 1 / ((n : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : N + 1 ≤ n + 2))
  linarith [ciInf_le hr_bdd n, hr_step n]

/-- Quantitative `+ ε` version of Bothe's separable reduction for `ε > 0`. -/
theorem exists_seq_hausdorffNoncompactness_le_two_mul_add {Q : Set X} (hQ : IsBounded Q)
    (hne : Q.Nonempty) {ε : ℝ} (hε : 0 < ε) : ∃ u : ℕ → X, range u ⊆ Q ∧
      hausdorffNoncompactness Q ≤ 2 * hausdorffNoncompactness (range u) + ε := by
  obtain ⟨u, huQ, hle⟩ := exists_seq_hausdorffNoncompactness_le_two_mul hQ hne
  exact ⟨u, huQ, by linarith⟩
end KuratowskiAndBothe

/-! ### 2. Equicontinuous Families in `C(Set.Icc a b, E)` -/
section EquicontinuousContinuousMapIcc
private lemma eval_isBounded {E : Type*} [PseudoMetricSpace E] {a b : ℝ} {Φ : Set C(Icc a b, E)}
    (hΦ : IsBounded Φ) (t : Icc a b) : IsBounded ((fun f : C(Icc a b, E) ↦ f t) '' Φ) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun _ _ ↦ by
    simpa only [NNReal.coe_one, one_mul] using ContinuousMap.dist_apply_le_dist t).isBounded_image
    hΦ

private lemma mnc_eval_le_add {E : Type*} [PseudoMetricSpace E] {a b : ℝ} {Φ : Set C(Icc a b, E)}
    (hΦ : IsBounded Φ) {t₁ t₂ : Icc a b} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hd : ∀ f ∈ Φ, dist (f t₁) (f t₂) ≤ δ) :
    hausdorffNoncompactness ((fun f : C(Icc a b, E) ↦ f t₁) '' Φ) ≤
      hausdorffNoncompactness ((fun f : C(Icc a b, E) ↦ f t₂) '' Φ) + δ :=
  le_of_forall_pos_le_add fun η hη ↦ by
    obtain ⟨S, hSf, hSn⟩ := hasFiniteEpsNet_of_hausdorffNoncompactness_lt
      (eval_isBounded hΦ t₂) (lt_add_of_pos_right _ hη)
    refine hausdorffNoncompactness_le_of_hasFiniteEpsNet
      (add_pos_of_nonneg_of_pos (add_nonneg (hausdorffNoncompactness_nonneg _) hδ0) hη)
      ⟨S, hSf, isEpsNet_def.mpr ?_⟩
    rintro _ ⟨f, hfΦ, rfl⟩; obtain ⟨s, hsS, hfs⟩ := hSn (f t₂) (mem_image_of_mem _ hfΦ)
    exact ⟨s, hsS, (dist_triangle (f t₁) (f t₂) s).trans_lt (by linarith [hd f hfΦ])⟩

private lemma continuous_sum_univ {X A ι : Type*} [TopologicalSpace X] [AddCommMonoid A]
    [TopologicalSpace A] [ContinuousAdd A] [Fintype ι] {f : ι → X → A}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i, f i x) := by classical
  suffices ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) from this Finset.univ
  intro s; induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    rw [funext fun x ↦ Finset.sum_insert hi]; exact (hf i).add ih

/-- Pointwise continuity of `t ↦ χ(Φ(t))` on `Set.Icc a b` for bounded equicontinuous `Φ`. -/
theorem continuous_hausdorffNoncompactness_eval_Icc {E : Type*} [PseudoMetricSpace E] {a b : ℝ}
    {Φ : Set C(Icc a b, E)} (hΦ_bdd : IsBounded Φ)
    (hΦ_equi : Equicontinuous ((↑) : Φ → Icc a b → E)) : Continuous (fun t : Icc a b ↦
      hausdorffNoncompactness ((fun f : C(Icc a b, E) ↦ f t) '' Φ)) :=
  continuous_iff_continuousAt.mpr fun t₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ by
    filter_upwards [Metric.equicontinuousAt_iff_right.mp (hΦ_equi t₀) (ε / 2) (half_pos hε)]
      with t ht
    have h₁ := mnc_eval_le_add hΦ_bdd (half_pos hε).le fun f hf ↦ by
      rw [dist_comm]; exact (ht ⟨f, hf⟩).le
    have h₂ := mnc_eval_le_add hΦ_bdd (half_pos hε).le fun f hf ↦ (ht ⟨f, hf⟩).le
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Ambrosetti's theorem** (Ambrosetti 1967): `χ(Φ) = ⨆ t : Set.Icc a b, χ(Φ(t))` (`a ≤ b`). -/
theorem hausdorffNoncompactness_continuousMap_Icc_eq_sSup {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) {Φ : Set C(Icc a b, E)} (hΦ_bdd : IsBounded Φ)
    (hΦ_equi : Equicontinuous ((↑) : Φ → Icc a b → E)) : hausdorffNoncompactness Φ =
      ⨆ t : Icc a b, hausdorffNoncompactness ((fun f : C(Icc a b, E) ↦ f t) '' Φ) := by
  let ψ : Icc a b → ℝ := fun t ↦ hausdorffNoncompactness ((fun f : C(Icc a b, E) ↦ f t) '' Φ)
  have : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab⟩⟩; have hψ_bdd : BddAbove (range ψ) :=
    (isCompact_range (continuous_hausdorffNoncompactness_eval_Icc hΦ_bdd hΦ_equi)).bddAbove
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (ciSup_le fun t ↦ ?_)
  · set M := ⨆ t : Icc a b, ψ t; classical
    have hM0 : 0 ≤ M :=
      (hausdorffNoncompactness_nonneg _).trans (le_ciSup hψ_bdd ⟨a, left_mem_Icc.mpr hab⟩)
    obtain ⟨η, hη_pos, hη⟩ := Metric.uniformEquicontinuous_iff.mp
      (CompactSpace.uniformEquicontinuous_of_equicontinuous hΦ_equi) (δ / 4) (by positivity)
    obtain ⟨T, hT_cov⟩ := isCompact_univ.elim_finite_subcover (fun s : Icc a b ↦ ball s η)
      (fun _ ↦ isOpen_ball) fun t _ ↦ mem_iUnion.mpr ⟨t, mem_ball_self hη_pos⟩
    choose S hSf hSn using fun s : T ↦ hasFiniteEpsNet_of_hausdorffNoncompactness_lt
      (eval_isBounded hΦ_bdd s.val) ((le_ciSup hψ_bdd s.val).trans_lt (show M < M +
          δ / 2 by linarith))
    let α : T → Icc a b → ℝ := fun s t ↦ max 0 (η - dist t s.val)
    have hα_cont : ∀ s : T, Continuous (α s) := fun s ↦
      continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
    have hsum_pos : ∀ t : Icc a b, 0 < ∑ s : T, α s t := fun t ↦ by
      obtain ⟨s₀, hs₀T, hts₀⟩ := mem_iUnion₂.mp (hT_cov (mem_univ t))
      exact Finset.sum_pos' (fun _ _ ↦ le_max_left 0 _)
        ⟨⟨s₀, hs₀T⟩, Finset.mem_univ _, lt_max_of_lt_right (sub_pos.mpr (mem_ball.mp hts₀))⟩
    let interp : (T → E) → C(Icc a b, E) := fun w ↦
      { toFun := fun t ↦ ∑ s : T, (α s t / ∑ r : T, α r t) • w s
        continuous_toFun := continuous_sum_univ fun s ↦ ((hα_cont s).div₀
          (continuous_sum_univ hα_cont) fun t ↦ (hsum_pos t).ne').smul continuous_const }
    refine hausdorffNoncompactness_le_of_hasFiniteEpsNet (by linarith) ⟨interp '' univ.pi S,
      (Finite.pi fun s ↦ hSf s).image interp, isEpsNet_def.mpr fun f hfΦ ↦ ?_⟩
    choose w hwS hw_dist using fun s : T ↦ hSn s (f s.val) (mem_image_of_mem _ hfΦ)
    refine ⟨interp w, mem_image_of_mem interp (fun s _ ↦ hwS s), lt_of_le_of_lt
      ((ContinuousMap.dist_le (by linarith)).mpr fun t ↦ ?_)
      (show M + 3 * δ / 4 < M + δ by linarith)⟩
    let Z := ∑ r : T, α r t; have hZ_pos : 0 < Z := hsum_pos t
    have hsum_wt : ∑ s : T, (α s t / Z) = 1 := by rw [← Finset.sum_div, div_self hZ_pos.ne']
    have hdiff : f t - interp w t = ∑ s : T, (α s t / Z) • (f t - w s) := by
      have hf_eq : f t = ∑ s : T, (α s t / Z) • f t := by rw [← Finset.sum_smul, hsum_wt, one_smul]
      change f t - ∑ s : T, (α s t / Z) • w s = _; nth_rw 1 [hf_eq]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ (smul_sub _ _ _).symm
    rw [dist_eq_norm, hdiff]
    refine (norm_sum_le _ _).trans ((show _ ≤ ∑ s : T, (α s t / Z) * (M + 3 * δ / 4) from
      Finset.sum_le_sum fun s _ ↦ ?_).trans_eq ?_)
    · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (le_max_left 0 _) hZ_pos.le)]
      by_cases hts : dist t s.val < η
      · refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (le_max_left 0 _) hZ_pos.le)
        rw [← dist_eq_norm]
        linarith [dist_triangle (f t) (f s.val) (w s), hη t s.val hts ⟨f, hfΦ⟩, hw_dist s]
      · simp [α, max_eq_left (by linarith [not_lt.mp hts] : η - dist t s.val ≤ 0)]
    · rw [← Finset.sum_mul, hsum_wt, one_mul]
  · simpa only [NNReal.coe_one, one_mul] using hausdorffNoncompactness_image_le_of_lipschitz
      (LipschitzWith.of_dist_le_mul (K := 1) fun _ _ ↦ by
        simpa only [NNReal.coe_one, one_mul] using ContinuousMap.dist_apply_le_dist t) hΦ_bdd

/-- On `Set.Icc a b` (`a ≤ b`), `χ(Φ)` is attained as the maximum cross-sectional MNC. -/
theorem isGreatest_hausdorffNoncompactness_eval_Icc {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) {Φ : Set C(Icc a b, E)} (hΦ_bdd : IsBounded Φ)
    (hΦ_equi : Equicontinuous ((↑) : Φ → Icc a b → E)) : IsGreatest
      (range fun t : Icc a b ↦ hausdorffNoncompactness ((fun f : C(Icc a b, E) ↦ f t) '' Φ))
      (hausdorffNoncompactness Φ) := by
  have : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab⟩⟩
  obtain ⟨y, hy⟩ := (isCompact_range (continuous_hausdorffNoncompactness_eval_Icc
    hΦ_bdd hΦ_equi)).exists_isGreatest (range_nonempty _)
  rwa [hausdorffNoncompactness_continuousMap_Icc_eq_sSup hab hΦ_bdd hΦ_equi, iSup, hy.csSup_eq]

private lemma mnc_finset_sum_image_le {α E ι : Type*} [SeminormedAddCommGroup E] (Φ : Set α)
    (s : Finset ι) {g : ι → α → E} (hbdd : ∀ i ∈ s, IsBounded (g i '' Φ)) :
    IsBounded ((fun f ↦ ∑ i ∈ s, g i f) '' Φ) ∧
      hausdorffNoncompactness ((fun f ↦ ∑ i ∈ s, g i f) '' Φ) ≤
        ∑ i ∈ s, hausdorffNoncompactness (g i '' Φ) := by classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]; rcases Φ.eq_empty_or_nonempty with rfl | hne
    · simp [isBounded_empty]
    · rw [hne.image_const]; exact ⟨isBounded_singleton, (hausdorffNoncompactness_singleton 0).le⟩
  | insert i s hi ih =>
    have h₁ := hbdd i (Finset.mem_insert_self i s)
    obtain ⟨h₂, hle⟩ := ih fun j hj ↦ hbdd j (Finset.mem_insert_of_mem hj)
    have hsub : (fun f ↦ ∑ j ∈ insert i s, g j f) '' Φ ⊆
        g i '' Φ + (fun f ↦ ∑ j ∈ s, g j f) '' Φ := by
      rintro _ ⟨f, hf, rfl⟩; dsimp only; rw [Finset.sum_insert hi]
      exact add_mem_add (mem_image_of_mem _ hf) (mem_image_of_mem _ hf)
    refine ⟨(h₁.add h₂).subset hsub, ?_⟩; rw [Finset.sum_insert hi]
    exact (hausdorffNoncompactness_mono hsub (h₁.add h₂)).trans
      ((hausdorffNoncompactness_add_le h₁ h₂).trans (add_le_add le_rfl hle))

private lemma norm_integral_sub_riemannSum_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {a t : ℝ} (hat : a < t) {N : ℕ} (hN : 0 < N) {δ : ℝ}
    {g : ℝ → F} (hg : Continuous g)
    (hmod : ∀ x ∈ Icc a t, ∀ y ∈ Icc a t, dist x y ≤ (t - a) / N → ‖g x - g y‖ ≤ δ) :
    ‖(∫ s in a..t, g s) - ∑ k ∈ Finset.range N, ((t - a) / N) • g (a + (k : ℝ) * ((t - a) / N))‖ ≤
      (t - a) * δ := by
  let h := (t - a) / N; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hat) hN_pos
  let node : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h
  have hsucc : ∀ k, node (k + 1) - node k = h := fun k ↦ by dsimp [node]; push_cast; ring
  have hsplit : ∫ s in a..t, g s = ∑ k ∈ Finset.range N, ∫ s in node k..node (k + 1), g s := by
    rw [show a = node 0 by simp [node],
      show t = node N by dsimp [node, h]; rw [mul_div_cancel₀ _ hN_pos.ne']; ring]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      fun k _ ↦ hg.intervalIntegrable _ _).symm
  have hR_eq : (∑ k ∈ Finset.range N, h • g (node k)) =
      ∑ k ∈ Finset.range N, ∫ _s in node k..node (k + 1), g (node k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const, hsucc k]
  change ‖(∫ s in a..t, g s) - ∑ k ∈ Finset.range N, h • g (node k)‖ ≤ (t - a) * δ
  rw [hsplit, hR_eq, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans
    ((show _ ≤ ∑ _ ∈ Finset.range N, h * δ from Finset.sum_le_sum fun k hk ↦ ?_).trans_eq ?_)
  · rw [← intervalIntegral.integral_sub (hg.intervalIntegrable _ _) intervalIntegrable_const]
    have hNh : (N : ℝ) * h = t - a := mul_div_cancel₀ (t - a) hN_pos.ne'
    have hk1 : ((k + 1 : ℕ) : ℝ) * h ≤ t - a := by
      simpa [hNh] using mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.mem_range.mp hk : ((k + 1 : ℕ) : ℝ) ≤ N) hh_pos.le
    have hle_k : node k ≤ node (k + 1) := by linarith [hsucc k]
    have hnk : node k ∈ Icc a t := ⟨le_add_of_nonneg_right (by positivity), by
      have := mul_le_mul_of_nonneg_right (by exact_mod_cast k.le_succ : (k : ℝ) ≤ (k + 1 : ℕ))
        hh_pos.le; dsimp [node]; linarith⟩
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := δ) fun s hs ↦ ?_).trans_eq
      (by simp [hsucc k, abs_of_pos hh_pos, mul_comm])
    rw [uIoc_of_le hle_k] at hs
    refine hmod s ⟨hnk.1.trans hs.1.le, hs.2.trans (by dsimp [node]; linarith)⟩ (node k) hnk ?_
    change dist s (node k) ≤ h; rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
    linarith [hs.2, hsucc k]
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp [h]
    field_simp [hN_pos.ne']

/-- **Bochner-integral noncompactness bound for equicontinuous families** (Guo--Lakshmikantham--Liu
1996): `χ({∫_a^t f(s) ds : f ∈ Φ}) ≤ ∫_a^t χ({f(s) : f ∈ Φ}) ds` for `t ∈ Set.Icc a b`. -/
theorem hausdorffNoncompactness_intervalIntegral_image_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Icc a b)
    {Φ : Set C(Icc a b, E)} (hΦ_bdd : IsBounded Φ)
    (hΦ_equi : Equicontinuous ((↑) : Φ → Icc a b → E)) :
    hausdorffNoncompactness ((fun f : C(Icc a b, E) ↦ ∫ s in a..t, f (projIcc a b hab s)) '' Φ) ≤
      ∫ s in a..t,
        hausdorffNoncompactness ((fun f : C(Icc a b, E) ↦ f (projIcc a b hab s)) '' Φ) := by
  rcases Φ.eq_empty_or_nonempty with rfl | hΦ_ne; · simp
  rcases ht.1.eq_or_lt with rfl | hat; · simp [hΦ_ne.image_const]
  let π := projIcc a b hab
  let ψ : ℝ → ℝ := fun s ↦ hausdorffNoncompactness ((fun f : C(Icc a b, E) ↦ f (π s)) '' Φ)
  have hψ_cont : Continuous ψ :=
    (continuous_hausdorffNoncompactness_eval_Icc hΦ_bdd hΦ_equi).comp continuous_projIcc
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; have hta : 0 < t - a := sub_pos.mpr hat
  let δ := ε / (2 * (t - a)); have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.uniformEquicontinuous_iff.mp
    (CompactSpace.uniformEquicontinuous_of_equicontinuous hΦ_equi) δ hδ
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hψ_cont.continuousOn (s := Icc a t)) δ hδ
  let η := min η₁ η₂; have hη_pos : 0 < η := lt_min hη₁_pos hη₂_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((t - a) / η)
  set N := N₀ + 1; have hN_pos : (0 : ℝ) < N := by positivity
  set h := (t - a) / N; have hh_pos : 0 < h := div_pos hta hN_pos; have hh_lt : h < η := by
    rw [div_lt_iff₀ hN_pos, mul_comm, ← div_lt_iff₀ hη_pos]
    exact hN₀.trans (by exact_mod_cast Nat.lt_succ_self N₀)
  set node : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h
  let R : C(Icc a b, E) → E := fun f ↦ ∑ k ∈ Finset.range N, h • f (π (node k))
  have hta_δ : (t - a) * δ = ε / 2 := by dsimp [δ]; field_simp [hta.ne']
  have hsub : (fun f : C(Icc a b, E) ↦ ∫ s in a..t, f (π s)) '' Φ ⊆
      R '' Φ + closedBall (0 : E) (ε / 2) := by
    rintro _ ⟨f, hfΦ, rfl⟩; refine ⟨R f, mem_image_of_mem R hfΦ,
      (∫ s in a..t, f (π s)) - R f, mem_closedBall_zero_iff.mpr ?_, add_sub_cancel _ _⟩
    rw [← hta_δ]; refine norm_integral_sub_riemannSum_le hat (Nat.add_one_pos N₀)
      (f.continuous.comp continuous_projIcc) fun x _ y _ hxy ↦ ?_
    have hlip : dist (π x) (π y) ≤ dist x y := by
      simpa only [NNReal.coe_one, one_mul] using (LipschitzWith.projIcc hab).dist_le_mul x y
    rw [← dist_eq_norm]
    exact (hη₁ _ _ (hlip.trans_lt (hxy.trans_lt (hh_lt.trans_le (min_le_left _ _)))) ⟨f, hfΦ⟩).le
  have hterm : ∀ k, (fun f : C(Icc a b, E) ↦ h • f (π (node k))) '' Φ =
      h • ((fun f : C(Icc a b, E) ↦ f (π (node k))) '' Φ) := fun k ↦ by ext y; simp [mem_smul_set]
  obtain ⟨hR_bdd, hR_le⟩ := mnc_finset_sum_image_le Φ (Finset.range N)
    (g := fun k (f : C(Icc a b, E)) ↦ h • f (π (node k))) fun k _ ↦ by
      rw [hterm k]; exact Dynamics.isBounded_smul_set h (eval_isBounded hΦ_bdd _)
  have hR_sum : ∑ k ∈ Finset.range N, hausdorffNoncompactness
      ((fun f : C(Icc a b, E) ↦ h • f (π (node k))) '' Φ) = ∑ k ∈ Finset.range N, h * ψ (node k) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [hterm k, hausdorffNoncompactness_smul h (eval_isBounded hΦ_bdd _),
        Real.norm_of_nonneg hh_pos.le]
  have hψ_err := norm_integral_sub_riemannSum_le hat (Nat.add_one_pos N₀) hψ_cont (δ := δ)
    fun x hx y hy hxy ↦ by
      rw [← dist_eq_norm]
      exact (hη₂ x hx y hy (hxy.trans_lt (hh_lt.trans_le (min_le_right _ _)))).le
  simp only [smul_eq_mul, Real.norm_eq_abs, hta_δ] at hψ_err
  have hψ_le : ∑ k ∈ Finset.range N, h * ψ (node k) ≤ (∫ s in a..t, ψ s) + ε / 2 := by
    linarith [neg_abs_le ((∫ s in a..t, ψ s) - ∑ k ∈ Finset.range N, h * ψ (node k)), hψ_err]
  exact (hausdorffNoncompactness_mono hsub (hR_bdd.add isBounded_closedBall)).trans
    ((hausdorffNoncompactness_add_le hR_bdd isBounded_closedBall).trans
      ((add_le_add (hR_le.trans_eq hR_sum)
        (hausdorffNoncompactness_closedBall_le 0 (half_pos hε).le)).trans (by linarith [hψ_le])))
end EquicontinuousContinuousMapIcc

/-! ### 3. Heinz--Mönch Bochner-Integral Noncompactness Inequalities -/
section HeinzMonchBochnerIntegral
private lemma bddAbove_inf'_dist {E : Type*} [SeminormedAddCommGroup E] (d : ℕ → E) {v : ℕ → E}
    {M : ℝ} (hv : ∀ n, ‖v n‖ ≤ M) (F : {F : Finset ℕ // F.Nonempty}) :
    BddAbove (range fun n : ℕ ↦ F.val.inf' F.property fun k ↦ dist (v n) (d k)) := by
  obtain ⟨k₀, hk₀⟩ := F.property; refine ⟨max M 0 + ‖d k₀‖, ?_⟩; rintro _ ⟨n, rfl⟩
  exact (Finset.inf'_le _ hk₀).trans ((dist_le_norm_add_norm _ _).trans
    (add_le_add ((hv n).trans (le_max_left M 0)) le_rfl))

private lemma exists_denseSeq_le {E : Type*} [SeminormedAddCommGroup E]
    [TopologicalSpace.SeparableSpace E] {e : ℕ → {F : Finset ℕ // F.Nonempty}}
    (he : Function.Surjective e) {v : ℕ → E} (hv : IsBounded (range v)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ j₀ : ℕ, ∀ n : ℕ, (e j₀).val.inf' (e j₀).property
      (fun k ↦ dist (v n) (TopologicalSpace.denseSeq E k)) ≤
        hausdorffNoncompactness (range v) + δ := by classical
  let d := TopologicalSpace.denseSeq E
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq E
  obtain ⟨S, hSf, hSn⟩ := hasFiniteEpsNet_of_hausdorffNoncompactness_lt hv
    (lt_add_of_pos_right (hausdorffNoncompactness (range v)) (half_pos hδ))
  obtain ⟨s₀, hs₀, -⟩ := hSn (v 0) (mem_range_self 0)
  choose idx hidx using fun s : S ↦ hd.exists_dist_lt s.val (half_pos hδ)
  have : Fintype S := hSf.fintype; let F₀ : Finset ℕ := Finset.univ.image idx
  obtain ⟨j₀, hj₀⟩ := he ⟨F₀, ⟨idx ⟨s₀, hs₀⟩, Finset.mem_image_of_mem idx (Finset.mem_univ _)⟩⟩
  refine ⟨j₀, fun n ↦ ?_⟩
  obtain ⟨s, hsS, hvs⟩ := hSn (v n) (mem_range_self n); let s' : S := ⟨s, hsS⟩
  have hmem : idx s' ∈ (e j₀).val := by
    rw [congr_arg Subtype.val hj₀]; exact Finset.mem_image_of_mem idx (Finset.mem_univ s')
  exact (Finset.inf'_le _ hmem).trans
    ((dist_triangle (v n) s (d (idx s'))).trans (by linarith [hidx s']))

private lemma mnc_range_eq_iInf_denseSeq {E : Type*} [SeminormedAddCommGroup E]
    [TopologicalSpace.SeparableSpace E] {e : ℕ → {F : Finset ℕ // F.Nonempty}}
    (he : Function.Surjective e) {v : ℕ → E} (hv : IsBounded (range v)) :
    hausdorffNoncompactness (range v) = ⨅ j : ℕ, ⨆ n : ℕ, (e j).val.inf' (e j).property fun k ↦
      dist (v n) (TopologicalSpace.denseSeq E k) := by
  let d := TopologicalSpace.denseSeq E
  let term : ℕ → ℝ := fun j ↦ ⨆ n : ℕ, (e j).val.inf' (e j).property fun k ↦ dist (v n) (d k)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hv
  have hbdd_n : ∀ j, BddAbove (range fun n : ℕ ↦ (e j).val.inf' (e j).property fun k ↦ dist (v n)
      (d k)) :=
    fun j ↦ bddAbove_inf'_dist d (fun n ↦ hM (v n) (mem_range_self n)) (e j)
  have hterm0 : ∀ j, 0 ≤ term j := fun j ↦
    (inf'_dist_nonneg (e j).property (v 0) d).trans (le_ciSup (hbdd_n j) 0)
  have hterm_bdd : BddBelow (range term) := ⟨0, by rintro _ ⟨j, rfl⟩; exact hterm0 j⟩
  refine le_antisymm (le_ciInf fun j ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_)
    (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
  · classical
    refine hausdorffNoncompactness_le_of_hasFiniteEpsNet (add_pos_of_nonneg_of_pos (hterm0 j) hδ)
      ⟨((e j).val.image d : Finset E), Finset.finite_toSet _, isEpsNet_def.mpr ?_⟩
    rintro _ ⟨n, rfl⟩; obtain ⟨k, hkF, hdist⟩ := (Finset.inf'_lt_iff (e j).property).mp
      ((le_ciSup (hbdd_n j) n).trans_lt (lt_add_of_pos_right _ hδ))
    exact ⟨d k, Finset.mem_coe.mpr (Finset.mem_image_of_mem d hkF), hdist⟩
  · obtain ⟨j₀, hj₀⟩ := exists_denseSeq_le he hv hδ
    exact (ciInf_le hterm_bdd j₀).trans (ciSup_le hj₀)

private lemma continuous_inf'_dist {E : Type*} [PseudoMetricSpace E] (d : ℕ → E) (F : Finset ℕ)
    (hF : F.Nonempty) : Continuous (fun x : E ↦ F.inf' hF fun k ↦ dist x (d k)) := by classical
  induction hF using Finset.Nonempty.cons_induction with
  | singleton _ => simp only [Finset.inf'_singleton]; exact continuous_id.dist continuous_const
  | cons _ _ _ hs ih =>
    simp only [Finset.inf'_cons hs]; exact (continuous_id.dist continuous_const).min ih

/-- **Measurability and integrability of pointwise Hausdorff noncompactness** (Heinz 1983). -/
theorem integrableOn_hausdorffNoncompactness_range_of_separableSpace {E : Type*}
    [SeminormedAddCommGroup E] [TopologicalSpace.SeparableSpace E] {a b : ℝ} {u : ℕ → ℝ → E}
    {m : ℝ → ℝ} (hu_meas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict (Ioc a b)))
    (hm_int : IntegrableOn m (Ioc a b))
    (hu_bound : ∀ n, ∀ᵐ t ∂(volume.restrict (Ioc a b)), ‖u n t‖ ≤ m t) :
    IntegrableOn (fun t ↦ hausdorffNoncompactness (range fun n ↦ u n t)) (Ioc a b) := by
  let μ := volume.restrict (Ioc a b); let d := TopologicalSpace.denseSeq E
  have : Nonempty {F : Finset ℕ // F.Nonempty} := ⟨⟨{0}, Finset.singleton_nonempty 0⟩⟩
  obtain ⟨e, he_surj⟩ := exists_surjective_nat {F : Finset ℕ // F.Nonempty}
  let approx : ℝ → ℝ :=
      fun t ↦ ⨅ j : ℕ, ⨆ n : ℕ, (e j).val.inf' (e j).property fun k ↦ dist (u n t) (d k)
  have h_meas : AEStronglyMeasurable approx μ :=
    (AEMeasurable.iInf fun j ↦ AEMeasurable.iSup fun n ↦
      ((continuous_inf'_dist d (e j).val (e j).property).comp_aestronglyMeasurable
        (hu_meas n)).aemeasurable).aestronglyMeasurable
  have hae_all : ∀ᵐ t ∂μ, ∀ n, ‖u n t‖ ≤ m t := ae_all_iff.mpr hu_bound
  have hae_eq : approx =ᵐ[μ] fun t ↦ hausdorffNoncompactness (range fun n ↦ u n t) := by
    filter_upwards [hae_all] with t ht; exact (mnc_range_eq_iInf_denseSeq he_surj
      (isBounded_iff_forall_norm_le.mpr ⟨m t, by rintro _ ⟨n, rfl⟩; exact ht n⟩)).symm
  refine Integrable.mono hm_int (h_meas.congr hae_eq) ?_
  filter_upwards [hae_all] with t ht; have hm0 : 0 ≤ m t := (norm_nonneg (u 0 t)).trans (ht 0)
  have hsub : (range fun n ↦ u n t) ⊆ closedBall (0 : E) (m t) := by
    rintro _ ⟨n, rfl⟩; exact mem_closedBall_zero_iff.mpr (ht n)
  rw [Real.norm_of_nonneg (hausdorffNoncompactness_nonneg _), Real.norm_of_nonneg hm0]
  exact (hausdorffNoncompactness_mono hsub isBounded_closedBall).trans
    (hausdorffNoncompactness_closedBall_le 0 hm0)

private noncomputable def selIn {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) (d : ℕ → E) (r : ℝ) (x : E) : ∀ L : List ℕ, (∀ k ∈ L, d k ∈ V) → V
  | [], _ => 0
  | k :: ks, hL => if dist x (d k) ≤ r then ⟨d k, hL k List.mem_cons_self⟩
      else selIn V d r x ks fun j hj ↦ hL j (List.mem_cons_of_mem k hj)

private lemma dist_selIn_le {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) (d : ℕ → E) (r : ℝ) (x : E) : ∀ (L : List ℕ) (hL : ∀ k ∈ L, d k ∈ V),
      (∃ k ∈ L, dist x (d k) ≤ r) → dist x (selIn V d r x L hL : E) ≤ r
  | [], _, ⟨_, hk, _⟩ => by simp at hk
  | k :: ks, _, hex => by
    simp only [selIn]; split_ifs with h; · exact h
    rcases hex with ⟨j, hj_mem, hj_le⟩; rcases List.mem_cons.mp hj_mem with rfl | hj_ks
    · exact (h hj_le).elim
    · exact dist_selIn_le V d r x ks _ ⟨j, hj_ks, hj_le⟩

private lemma norm_selIn_le {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) (d : ℕ → E) (r : ℝ) (x : E) {C : ℝ} (hC0 : 0 ≤ C) :
    ∀ (L : List ℕ) (hL : ∀ k ∈ L, d k ∈ V), (∀ k ∈ L, ‖d k‖ ≤ C) → ‖selIn V d r x L hL‖ ≤ C
  | [], _, _ => by simpa [selIn] using hC0
  | k :: ks, _, hC => by
    simp only [selIn]; split_ifs
    · exact hC k List.mem_cons_self
    · exact norm_selIn_le V d r x hC0 ks _ fun j hj ↦ hC j (List.mem_cons_of_mem k hj)

private lemma sm_selIn {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] (V : Submodule ℝ E)
    (d : ℕ → E) {r : ℝ → ℝ} (hr : Measurable r) {g : ℝ → E} (hg : StronglyMeasurable g) :
    ∀ (L : List ℕ) (hL : ∀ k ∈ L, d k ∈ V), StronglyMeasurable (fun t ↦ selIn V d (r t) (g t) L hL)
  | [], _ => stronglyMeasurable_const
  | _ :: ks, _ => by
    simp only [selIn]; exact StronglyMeasurable.ite
      (measurableSet_le (hg.dist stronglyMeasurable_const).measurable hr)
      stronglyMeasurable_const (sm_selIn V d hr hg ks _)

/-- **Heinz's Bochner-integral noncompactness theorem** (Heinz 1983) on separable Banach spaces. -/
theorem hausdorffNoncompactness_range_intervalIntegral_le_of_separableSpace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] {a b : ℝ} (hab : a ≤ b) {u : ℕ → ℝ → E} {m : ℝ → ℝ}
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict (Ioc a b)))
    (hm_int : IntegrableOn m (Ioc a b))
    (hu_bound : ∀ n, ∀ᵐ t ∂(volume.restrict (Ioc a b)), ‖u n t‖ ≤ m t) :
    hausdorffNoncompactness (range fun n ↦ ∫ t in a..b, u n t) ≤
      ∫ t in a..b, hausdorffNoncompactness (range fun n ↦ u n t) := by
  let μ := volume.restrict (Ioc a b)
  let φ : ℝ → ℝ := fun t ↦ hausdorffNoncompactness (range fun n ↦ u n t)
  have hφ_int : Integrable φ μ :=
    integrableOn_hausdorffNoncompactness_range_of_separableSpace hu_meas hm_int hu_bound
  simp only [intervalIntegral.integral_of_le hab]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_; have hba1 : 0 < b - a + 1 := by linarith
  let ε := δ / (2 * (b - a + 1)); have hε : 0 < ε := div_pos hδ (by positivity); classical
  let d := TopologicalSpace.denseSeq E
  have : Nonempty {F : Finset ℕ // F.Nonempty} := ⟨⟨{0}, Finset.singleton_nonempty 0⟩⟩
  obtain ⟨e, he_surj⟩ := exists_surjective_nat {F : Finset ℕ // F.Nonempty}
  let u' : ℕ → ℝ → E := fun n ↦ (hu_meas n).mk (u n)
  have hu'_sm : ∀ n, StronglyMeasurable (u' n) := fun n ↦ (hu_meas n).stronglyMeasurable_mk
  have hu'_ae : ∀ n, u n =ᵐ[μ] u' n := fun n ↦ (hu_meas n).ae_eq_mk
  let φ' : ℝ → ℝ := hφ_int.aestronglyMeasurable.aemeasurable.mk φ
  have hφ'_meas : Measurable φ' := hφ_int.aestronglyMeasurable.aemeasurable.measurable_mk
  have hφ'_ae : φ =ᵐ[μ] φ' := hφ_int.aestronglyMeasurable.aemeasurable.ae_eq_mk
  let P : ℕ → Set ℝ := fun j ↦ ⋂ n : ℕ, ⋃ k ∈ (e j).val, {t : ℝ | dist (u' n t) (d k) ≤ φ' t + ε}
  have hP_meas : ∀ j, MeasurableSet (P j) := fun j ↦
    MeasurableSet.iInter fun n ↦ (e j).val.measurableSet_biUnion fun k _ ↦
      measurableSet_le ((hu'_sm n).dist stronglyMeasurable_const).measurable (hφ'_meas.add_const ε)
  let A : ℕ → Set ℝ := disjointed P; have hA_meas : ∀ j, MeasurableSet (A j) := .disjointed hP_meas
  have hA_disj := disjoint_disjointed P; have hae_cov : ∀ᵐ t ∂μ, t ∈ ⋃ j : ℕ, A j := by
    rw [iUnion_disjointed]
    filter_upwards [ae_all_iff.mpr hu_bound, ae_all_iff.mpr hu'_ae, hφ'_ae] with t ht_bnd ht_u ht_φ
    have h_eq : (range fun n ↦ u' n t) = range fun n ↦ u n t := by ext y; simp [ht_u]
    have hbdd : IsBounded (range fun n ↦ u' n t) := isBounded_iff_forall_norm_le.mpr
      ⟨m t, by rintro _ ⟨n, rfl⟩; dsimp only; rw [← ht_u n]; exact ht_bnd n⟩
    obtain ⟨j₀, hj₀⟩ := exists_denseSeq_le he_surj hbdd hε
    rw [h_eq, show hausdorffNoncompactness (range fun n ↦ u n t) = φ' t from ht_φ] at hj₀
    refine mem_iUnion.mpr ⟨j₀, mem_iInter.mpr fun n ↦ ?_⟩
    obtain ⟨k, hk, h_inf⟩ := Finset.exists_mem_eq_inf' (e j₀).property fun k ↦ dist (u' n t) (d k)
    exact mem_iUnion₂.mpr ⟨k, hk, h_inf.symm.trans_le (hj₀ n)⟩
  let tail : ℕ → Set ℝ := fun J ↦ (⋃ j ∈ Finset.range J, A j)ᶜ
  have htail_meas : ∀ J, MeasurableSet (tail J) := fun J ↦
    ((Finset.range J).measurableSet_biUnion fun j _ ↦ hA_meas j).compl
  have hm_μ : Integrable m μ := hm_int
  have h_dct : Tendsto (fun J : ℕ ↦ ∫ t, (tail J).indicator (fun s ↦ ‖m s‖) t ∂μ) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂μ by simp]
    exact tendsto_integral_of_dominated_convergence (fun s ↦ ‖m s‖)
      (fun J ↦ hm_μ.norm.aestronglyMeasurable.indicator (htail_meas J)) hm_μ.norm
      (fun _ ↦ Eventually.of_forall fun s ↦
        (norm_indicator_le_norm_self (fun x ↦ ‖m x‖) s).trans_eq (norm_norm (m s)))
      (by filter_upwards [hae_cov] with s hs; obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hs
          refine tendsto_atTop_of_eventually_const (i₀ := j₀ + 1) fun J hJ ↦ indicator_of_notMem
            (fun h : s ∈ tail J ↦ h (mem_iUnion₂.mpr ⟨j₀, Finset.mem_range.mpr (by omega), hj₀⟩)) _)
  obtain ⟨J, hJ_lt⟩ := Metric.tendsto_atTop.mp h_dct ε hε; specialize hJ_lt J le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (integral_nonneg fun s ↦ indicator_nonneg (fun _ _ ↦ norm_nonneg _) s)] at hJ_lt
  let spanSet : Set E := ⋃ j ∈ Finset.range J, d '' ((e j).val : Set ℕ)
  let V : Submodule ℝ E := Submodule.span ℝ spanSet; have hspan_fin : spanSet.Finite :=
    (Finset.range J).finite_toSet.biUnion fun j _ ↦ (e j).val.finite_toSet.image d
  have : Module.Finite ℝ V := Module.Finite.span_of_finite ℝ hspan_fin
  have : ProperSpace V := FiniteDimensional.proper ℝ V; have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hmem_V : ∀ j : {j // j ∈ Finset.range J}, ∀ k ∈ (e j.val).val.toList, d k ∈ V := fun j k hk ↦
    Submodule.subset_span (mem_iUnion₂.mpr ⟨j.val, j.property, mem_image_of_mem d
        (Finset.mem_toList.mp hk)⟩)
  let sel₀ : {j // j ∈ Finset.range J} → ℕ → ℝ → V := fun j n t ↦
    selIn V d (φ' t + ε) (u' n t) (e j.val).val.toList (hmem_V j)
  let v₀ : ℕ → ℝ → V := fun n ↦ ∑ j ∈ (Finset.range J).attach, (A j.val).indicator (sel₀ j n)
  have hv₀_sm : ∀ n, StronglyMeasurable (v₀ n) := fun n ↦ Finset.stronglyMeasurable_sum _
    fun j _ ↦ (sm_selIn V d (hφ'_meas.add_const ε) (hu'_sm n) _ _).indicator (hA_meas j.val)
  obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.mp hspan_fin.isBounded; let C := max C₀ 0
  have hv₀_le : ∀ n t, ‖v₀ n t‖ ≤ J * C := fun n t ↦ by
    dsimp only [v₀]; rw [Finset.sum_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦
      (norm_indicator_le_norm_self _ t).trans (norm_selIn_le V d _ _ (le_max_right _ _) _ _
        fun k hk ↦ (hC₀ _ (mem_iUnion₂.mpr ⟨j.val, j.property,
          mem_image_of_mem d (Finset.mem_toList.mp hk)⟩)).trans (le_max_left _ _))).trans_eq ?_)
    simp [C, Finset.card_attach, Finset.card_range, nsmul_eq_mul]
  have hv₀_int : ∀ n, Integrable (v₀ n) μ := fun n ↦
    Integrable.of_bound (hv₀_sm n).aestronglyMeasurable (J * C) (Eventually.of_forall (hv₀_le n))
  let v : ℕ → ℝ → E := fun n t ↦ V.subtypeL (v₀ n t)
  have hv_int : ∀ n, Integrable (v n) μ := fun n ↦ V.subtypeL.integrable_comp (hv₀_int n)
  have hv_tb : TotallyBounded (range fun n ↦ ∫ t, v n t ∂μ) := by
    have hint_v : ∀ n, ((∫ t, v₀ n t ∂μ : V) : E) = ∫ t, v n t ∂μ := fun n ↦
      (V.subtypeL.integral_comp_comm (hv₀_int n)).symm
    have hball : (range fun n ↦ ∫ t, v₀ n t ∂μ) ⊆ closedBall (0 : V) (J * C * μ.real univ) := by
      rintro _ ⟨n, rfl⟩; exact mem_closedBall_zero_iff.mpr
        (norm_integral_le_of_norm_le_const (Eventually.of_forall (hv₀_le n)))
    have heq : (range fun n ↦ ∫ t, v n t ∂μ) = V.subtypeL '' (range fun n ↦ ∫ t, v₀ n t ∂μ) := by
      ext y; simp [hint_v]
    rw [heq]; exact ((isCompact_closedBall (0 : V) _).totallyBounded.subset hball).image
      V.subtypeL.uniformContinuous
  let maj : ℝ → ℝ := fun t ↦ (φ t + ε) + (tail J).indicator (fun s ↦ ‖m s‖) t
  have h_maj_int : Integrable maj μ :=
    (hφ_int.add (integrable_const ε)).add (hm_μ.norm.indicator (htail_meas J))
  have hv_diff : ∀ n, ∀ᵐ t ∂μ, ‖u n t - v n t‖ ≤ maj t := fun n ↦ by
    filter_upwards [hu_bound n, hu'_ae n, hφ'_ae] with t ht_bnd ht_u ht_φ
    by_cases hcovJ : t ∈ ⋃ j ∈ Finset.range J, A j
    · obtain ⟨j₀, hj₀_r, hj₀A⟩ := mem_iUnion₂.mp hcovJ
      let j₀' : {j // j ∈ Finset.range J} := ⟨j₀, hj₀_r⟩; have hv₀_eq : v₀ n t = sel₀ j₀' n t := by
        dsimp only [v₀]; rw [Finset.sum_apply]
        exact (Finset.sum_eq_single j₀' (fun j _ hj_ne ↦ indicator_of_notMem
          (Disjoint.notMem_of_mem_left (hA_disj fun h ↦ hj_ne (Subtype.ext h.symm)) hj₀A) _)
          fun hj_abs ↦ (hj_abs (Finset.mem_attach _ j₀')).elim).trans
          (indicator_of_mem hj₀A (sel₀ j₀' n))
      obtain ⟨k, hk_m, hk_d⟩ := mem_iUnion₂.mp (mem_iInter.mp (disjointed_subset P j₀ hj₀A) n)
      have hsel := dist_selIn_le V d _ _ _ (hmem_V j₀') ⟨k, Finset.mem_toList.mpr hk_m, hk_d⟩
      dsimp only [v, maj]; rw [ht_u, hv₀_eq, indicator_of_notMem (fun h : t ∈ tail J ↦ h hcovJ),
        add_zero, ht_φ, Submodule.subtypeL_apply, ← dist_eq_norm]; exact hsel
    · have hv0 : v n t = 0 := by
        dsimp only [v, v₀]; rw [Finset.sum_apply, Finset.sum_eq_zero fun j _ ↦
          indicator_of_notMem (fun htA ↦ hcovJ
              (mem_iUnion₂.mpr ⟨j.val, j.property, htA⟩)) _, map_zero]
      have hφ0 : 0 ≤ φ t + ε := add_nonneg (hausdorffNoncompactness_nonneg _) hε.le
      dsimp only [maj]; rw [hv0, sub_zero, indicator_of_mem (show t ∈ tail J from hcovJ)]
      exact (ht_bnd.trans (le_abs_self _)).trans (by rw [Real.norm_eq_abs]; linarith)
  have hu_int : ∀ n, Integrable (u n) μ := fun n ↦ hm_μ.norm.mono (hu_meas n) (by
    filter_upwards [hu_bound n] with t ht
    rw [norm_norm, Real.norm_eq_abs]; exact ht.trans (le_abs_self (m t)))
  let r_err : ℝ := (∫ t, φ t ∂μ) + δ / 2; have hr_err0 : 0 ≤ r_err :=
    add_nonneg (integral_nonneg fun _ ↦ hausdorffNoncompactness_nonneg _) (half_pos hδ).le
  have h_const : ∫ _t : ℝ, ε ∂μ = (b - a) * ε := by
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]
  have h₁ := integral_add (hφ_int.add (integrable_const ε)) (hm_μ.norm.indicator (htail_meas J))
  have h₂ := integral_add hφ_int (integrable_const ε); dsimp only [Pi.add_apply] at h₁ h₂
  have h_eps : (b - a) * ε + ε = δ / 2 := by dsimp [ε]; field_simp [hba1.ne']
  have h_maj_le : ∫ t, maj t ∂μ ≤ r_err := by dsimp only [maj, r_err]; linarith [hJ_lt]
  have hu_sub : (range fun n ↦ ∫ t, u n t ∂μ) ⊆
      (range fun n ↦ ∫ t, v n t ∂μ) + closedBall (0 : E) r_err := by
    rintro _ ⟨n, rfl⟩; refine ⟨∫ t, v n t ∂μ, mem_range_self n,
      (∫ t, u n t ∂μ) - ∫ t, v n t ∂μ, mem_closedBall_zero_iff.mpr ?_, add_sub_cancel _ _⟩
    rw [← integral_sub (hu_int n) (hv_int n)]; exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae ((hu_int n).sub (hv_int n)).norm h_maj_int (hv_diff n)).trans h_maj_le)
  exact (hausdorffNoncompactness_mono hu_sub (hv_tb.isBounded.add isBounded_closedBall)).trans
    ((hausdorffNoncompactness_add_le hv_tb.isBounded isBounded_closedBall).trans
      ((add_le_add (hausdorffNoncompactness_eq_zero_of_totallyBounded hv_tb).le
        (hausdorffNoncompactness_closedBall_le 0 hr_err0)).trans (by dsimp [r_err]; linarith)))

/-- **Mönch--Bothe separable subspace noncompactness theorem** (Mönch 1980, Bothe 1998). -/
theorem exists_integrableOn_hausdorffNoncompactness_intervalIntegral_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    {u : ℕ → ℝ → E} {m : ℝ → ℝ}
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict (Ioc a b)))
    (hm_int : IntegrableOn m (Ioc a b))
    (hu_bound : ∀ n, ∀ᵐ t ∂(volume.restrict (Ioc a b)), ‖u n t‖ ≤ m t) :
    ∃ φ : ℝ → ℝ, IntegrableOn φ (Ioc a b) ∧ (∀ᵐ t ∂(volume.restrict (Ioc a b)),
      hausdorffNoncompactness (range fun n ↦ u n t) ≤ φ t ∧
        φ t ≤ 2 * hausdorffNoncompactness (range fun n ↦ u n t)) ∧
      hausdorffNoncompactness (range fun n ↦ ∫ t in a..b, u n t) ≤ ∫ t in a..b, φ t := by
  let μ := volume.restrict (Ioc a b); let g : ℕ → ℝ → E := fun n ↦ (hu_meas n).mk (u n)
  have hg_sm : ∀ n, StronglyMeasurable (g n) := fun n ↦ (hu_meas n).stronglyMeasurable_mk
  have hg_ae : ∀ n, u n =ᵐ[μ] g n := fun n ↦ (hu_meas n).ae_eq_mk
  let E₀ : Submodule ℝ E := (Submodule.span ℝ (⋃ n : ℕ, range (g n))).topologicalClosure
  have hS_sep : TopologicalSpace.IsSeparable (⋃ n : ℕ, range (g n)) :=
    TopologicalSpace.IsSeparable.iUnion fun n ↦ (hg_sm n).isSeparable_range
  have : TopologicalSpace.SeparableSpace E₀ :=
    (hS_sep.span.closure : TopologicalSpace.IsSeparable (E₀ : Set E)).separableSpace
  let u₀ : ℕ → ℝ → E₀ := fun n t ↦
    ⟨g n t, subset_closure (Submodule.subset_span (mem_iUnion.mpr ⟨n, mem_range_self t⟩))⟩
  have hu₀_meas : ∀ n, AEStronglyMeasurable (u₀ n) μ := fun n ↦
    ((_root_.Embedding.comp_stronglyMeasurable_iff Topology.IsEmbedding.subtypeVal).mp
      (hg_sm n)).aestronglyMeasurable; have hu₀_bound : ∀ n, ∀ᵐ t ∂μ, ‖u₀ n t‖ ≤ m t := fun n ↦ by
    filter_upwards [hu_bound n, hg_ae n] with t ht hgt; change ‖g n t‖ ≤ m t; rw [← hgt]; exact ht
  let φ₀ : ℝ → ℝ := fun t ↦ hausdorffNoncompactness (range fun n ↦ u₀ n t)
  refine ⟨φ₀, integrableOn_hausdorffNoncompactness_range_of_separableSpace
    hu₀_meas hm_int hu₀_bound, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hu_bound, ae_all_iff.mpr hg_ae] with t ht_bnd ht_eq
    have himg : ((↑) : E₀ → E) '' (range fun n ↦ u₀ n t) = range fun n ↦ u n t := by
      ext y; simp [u₀, ht_eq]
    have hbdd₀ : IsBounded (range fun n ↦ u₀ n t) := isBounded_iff_forall_norm_le.mpr ⟨m t, by
      rintro _ ⟨n, rfl⟩; change ‖g n t‖ ≤ m t; rw [← ht_eq n]; exact ht_bnd n⟩
    have hbddE : IsBounded (range fun n ↦ u n t) :=
      isBounded_iff_forall_norm_le.mpr ⟨m t, by rintro _ ⟨n, rfl⟩; exact ht_bnd n⟩
    refine ⟨?_, (hausdorffNoncompactness_le_kuratowskiMeasure hbdd₀).trans
      (((isometry_subtypeVal.kuratowskiMeasure_image _).symm.trans
        (congr_arg _ himg)).trans_le (kuratowskiMeasure_le_two_mul_hausdorffNoncompactness hbddE))⟩
    rw [← himg]; exact (hausdorffNoncompactness_image_le_of_lipschitz
      (LipschitzWith.subtypeVal _) hbdd₀).trans_eq (by simp [NNReal.coe_one, one_mul, φ₀])
  · have hsep := hausdorffNoncompactness_range_intervalIntegral_le_of_separableSpace
      hab hu₀_meas hm_int hu₀_bound; simp only [intervalIntegral.integral_of_le hab] at hsep ⊢
    have hu₀_int : ∀ n, Integrable (u₀ n) μ := fun n ↦ hm_int.norm.mono (hu₀_meas n) (by
      filter_upwards [hu₀_bound n] with t ht
      rw [norm_norm, Real.norm_eq_abs]; exact ht.trans (le_abs_self _))
    have hint_eq : ∀ n, ∫ t, u n t ∂μ = E₀.subtypeL (∫ t, u₀ n t ∂μ) := fun n ↦
      (integral_congr_ae (hg_ae n)).trans (E₀.subtypeL.integral_comp_comm (hu₀_int n))
    have himg_int : (range fun n ↦ ∫ t, u n t ∂μ) =
        ((↑) : E₀ → E) '' (range fun n ↦ ∫ t, u₀ n t ∂μ) := by ext y; simp [hint_eq]
    have hbdd_int₀ : IsBounded (range fun n ↦ ∫ t, u₀ n t ∂μ) :=
      isBounded_iff_forall_norm_le.mpr ⟨∫ t, ‖m t‖ ∂μ, by
        rintro _ ⟨n, rfl⟩; exact (norm_integral_le_integral_norm _).trans
          (integral_mono_ae (hu₀_int n).norm hm_int.norm (by
            filter_upwards [hu₀_bound n] with t ht
            rw [Real.norm_eq_abs]; exact ht.trans (le_abs_self _)))⟩
    rw [himg_int]; exact ((hausdorffNoncompactness_image_le_of_lipschitz
      (LipschitzWith.subtypeVal _) hbdd_int₀).trans_eq (by simp [μ])).trans hsep

/-- **Factor-`2` Bochner-integral noncompactness inequality** on arbitrary Banach spaces. -/
theorem hausdorffNoncompactness_range_intervalIntegral_le_two_mul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    {u : ℕ → ℝ → E} {m g : ℝ → ℝ}
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict (Ioc a b)))
    (hm_int : IntegrableOn m (Ioc a b))
    (hu_bound : ∀ n, ∀ᵐ t ∂(volume.restrict (Ioc a b)), ‖u n t‖ ≤ m t)
    (hg_int : IntegrableOn g (Ioc a b)) (hg_bound : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
      hausdorffNoncompactness (range fun n ↦ u n t) ≤ g t) :
    hausdorffNoncompactness (range fun n ↦ ∫ t in a..b, u n t) ≤ 2 * ∫ t in a..b, g t := by
  obtain ⟨φ, hφ_int, hφ_ae, hint_le⟩ :=
    exists_integrableOn_hausdorffNoncompactness_intervalIntegral_le hab hu_meas hm_int hu_bound
  refine hint_le.trans ?_
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← integral_const_mul]; refine integral_mono_ae hφ_int (hg_int.const_mul 2) ?_
  filter_upwards [hφ_ae, hg_bound] with t ht_φ ht_g; linarith [ht_φ.2]
end HeinzMonchBochnerIntegral

/-! ### 4. Sharpness and Non-Vacuity Witnesses -/
section Witnesses
/-- Sharpness witness on `ℕ →ᵇ ℝ`: `Dynamics.unitIndicator` has `α = 1` and `χ = 1 / 2`. -/
theorem hausdorffNoncompactness_range_unitIndicator :
    hausdorffNoncompactness (range Dynamics.unitIndicator) = 1 / 2 := by
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) ?_
  · let c : ℕ →ᵇ ℝ := BoundedContinuousFunction.const ℕ (1 / 2 : ℝ)
    refine hausdorffNoncompactness_le_of_hasFiniteEpsNet (by positivity)
      ⟨{c}, finite_singleton c, isEpsNet_def.mpr ?_⟩
    rintro _ ⟨n, rfl⟩; refine ⟨c, mem_singleton c, ((BoundedContinuousFunction.dist_le
      (by norm_num)).mpr fun k ↦ ?_).trans_lt (lt_add_of_pos_right _ hδ)⟩
    rw [Dynamics.unitIndicator_apply, BoundedContinuousFunction.const_apply, Real.dist_eq]
    split_ifs <;> norm_num
  · linarith [kuratowskiMeasure_le_two_mul_hausdorffNoncompactness
      Dynamics.isBounded_range_unitIndicator, Dynamics.kuratowskiMeasure_range_unitIndicator]

/-- Infinite-dimensional witness in `C₀(ℕ, ℝ)`: the unit coordinate vectors have `χ = 1`. -/
theorem hausdorffNoncompactness_range_single_zeroAtInfty_nat_real : hausdorffNoncompactness
      (range fun n : ℕ ↦ ZeroAtInftyContinuousMap.single n (1 : ℝ)) = 1 := by
  let e : ℕ → C₀(ℕ, ℝ) := fun n ↦ ZeroAtInftyContinuousMap.single n (1 : ℝ)
  have hsub : range e ⊆ closedBall (0 : C₀(ℕ, ℝ)) 1 := by
    rintro _ ⟨n, rfl⟩; rw [mem_closedBall_zero_iff, ZeroAtInftyContinuousMap.norm_single, norm_one]
  refine le_antisymm ((hausdorffNoncompactness_mono hsub isBounded_closedBall).trans
    (hausdorffNoncompactness_closedBall_le 0 zero_le_one))
    (le_csInf (nonempty_setOf_hasFiniteEpsNet (isBounded_closedBall.subset hsub)) ?_)
  rintro ε ⟨-, T, hTf, hTn⟩; by_contra hlt; push Not at hlt; let δ := (1 - ε) / 2
  have hbad : (⋃ g ∈ T, {k : ℕ | δ ≤ ‖g k‖}).Finite := hTf.biUnion fun g _ ↦ by
    simpa only [dist_zero_right, eventually_cofinite, not_lt] using Metric.tendsto_nhds.mp
      (ZeroAtInftyContinuousMap.tendsto_cofinite g) δ (by dsimp [δ]; linarith)
  set n : ℕ := hbad.toFinset.sup id + 1
  have hn : n ∉ ⋃ g ∈ T, {k : ℕ | δ ≤ ‖g k‖} := fun hmem ↦ by
    have := Finset.le_sup (f := id) (hbad.mem_toFinset.mpr hmem); dsimp at this; omega
  obtain ⟨g, hgT, hng⟩ := hTn (e n) (mem_range_self n); have hgn : |g n| < δ := by
    rw [← Real.norm_eq_abs]; by_contra hge; exact hn (mem_iUnion₂.mpr ⟨g, hgT, not_lt.mp hge⟩)
  have hcoord : dist (e n n) (g n) ≤ dist (e n) g :=
    BoundedContinuousFunction.dist_coe_le_dist (f := (e n).toBCF) (g := g.toBCF) n
  rw [ZeroAtInftyContinuousMap.single_eq_same, Real.dist_eq] at hcoord
  have htri : (1 : ℝ) ≤ |1 - g n| + |g n| := by simpa using norm_add_le (1 - g n) (g n)
  dsimp only [δ] at hgn; linarith [hcoord.trans_lt hng]

/-- Compact/constant Bochner-integral witness: a constant sequence has integral MNC `0`. -/
theorem hausdorffNoncompactness_range_intervalIntegral_const_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} (x : E) :
    hausdorffNoncompactness (range fun _ : ℕ ↦ ∫ _t in a..b, x) = 0 := by
  rw [range_const, hausdorffNoncompactness_singleton]

/-- Equality witness in `C₀(ℕ, ℝ)` achieving `1 / 2 = 1 / 2` in Heinz's inequality on `[0, 1]`. -/
theorem hausdorffNoncompactness_range_intervalIntegral_smul_single : hausdorffNoncompactness
      (range fun n : ℕ ↦ ∫ t in (0 : ℝ)..1, t • ZeroAtInftyContinuousMap.single n (1 : ℝ)) =
      1 / 2 := by
  let e : ℕ → C₀(ℕ, ℝ) := fun n ↦ ZeroAtInftyContinuousMap.single n (1 : ℝ)
  have hint : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by simp [integral_id]
  have heq : (range fun n : ℕ ↦ ∫ t in (0 : ℝ)..1, t • e n) = (1 / 2 : ℝ) • range e := by
    ext y; simp only [mem_range, mem_smul_set]
    exact ⟨fun ⟨n, hy⟩ ↦ ⟨_, ⟨n, rfl⟩, by rw [← hy, intervalIntegral.integral_smul_const, hint]⟩,
      fun ⟨_, ⟨n, rfl⟩, hy⟩ ↦ ⟨n, by rw [← hy, intervalIntegral.integral_smul_const, hint]⟩⟩
  have hbdd : IsBounded (range e) := isBounded_iff_forall_norm_le.mpr
    ⟨1, by rintro _ ⟨n, rfl⟩; rw [ZeroAtInftyContinuousMap.norm_single, norm_one]⟩
  rw [heq, hausdorffNoncompactness_smul (1 / 2 : ℝ) hbdd,
    hausdorffNoncompactness_range_single_zeroAtInfty_nat_real, Real.norm_eq_abs,
    abs_of_pos (by norm_num), mul_one]
end Witnesses
end Metric
