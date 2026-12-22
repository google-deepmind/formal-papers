module

public import PaperLib.Probability.CentralLimitTheorem.DissociatedArray
public import PaperLib.Probability.CentralLimitTheorem.UniformIntegrability
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.CentralLimitTheorem.DissociatedArrayCLT
import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Uniform Integrability and Joint-Limit CLT for Dissociated Arrays

Uniform integrability of `((S n - E[S n]) / √Var[S n; P])^2` across all variance regimes for
square-integrable jointly exchangeable, jointly dissociated real arrays, and the joint-limit
`(n, m) → (∞, ∞)` CLT for i.i.d. copies of `S n`. Standard Lean axioms only.

## References

* Daniel Gaigall, Stefan Weber, *Jointly Exchangeable Collective Risk Models: Interaction,
  Structure, and Limit Theorems*, arXiv:2504.06287 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology unitInterval BoundedContinuousFunction

namespace ProbabilityTheory
open TauCeti.Probability TauCeti.Probability.AldousHoover

private abbrev sumSq {Ω : Type*} (X : ℕ × ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω

/-! ### 1. Uniform Integrability Helper Criteria -/
section UIHelpers

private lemma setIntegral_indicator_identDistrib {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hXY : IdentDistrib X Y P P') {g : ℝ → ℝ} (hg : Measurable g) {K : ℝ} :
    ∫ ω in {ω | K < |X ω|}, g (X ω) ∂P = ∫ ω' in {ω' | K < |Y ω'|}, g (Y ω') ∂P' := by
  let φ : ℝ → ℝ := {x : ℝ | K < |x|}.indicator g
  have hm : Measurable φ := hg.indicator (isOpen_lt continuous_const continuous_abs).measurableSet
  have hX : NullMeasurableSet {ω | K < |X ω|} P := nullMeasurableSet_lt aemeasurable_const
    (continuous_abs.measurable.comp_aemeasurable hXY.aemeasurable_fst)
  have hY : NullMeasurableSet {ω' | K < |Y ω'|} P' := nullMeasurableSet_lt aemeasurable_const
    (continuous_abs.measurable.comp_aemeasurable hXY.aemeasurable_snd)
  rw [← integral_indicator₀ hX, show {ω | K < |X ω|}.indicator (fun ω ↦ g (X ω)) = φ ∘ X from by
      ext; simp [φ, Set.indicator_apply], (hXY.comp hm).integral_eq,
    ← show {ω' | K < |Y ω'|}.indicator (fun ω' ↦ g (Y ω')) = φ ∘ Y from by
      ext; simp [φ, Set.indicator_apply], integral_indicator₀ hY]

private lemma isUnifIntegrable_of_identDistrib {ι : Type*} {Ω Ω' : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (Ω' i)] {P : (i : ι) → Measure (Ω i)}
    {Q : (i : ι) → Measure (Ω' i)} {X : (i : ι) → Ω i → ℝ} {Y : (i : ι) → Ω' i → ℝ}
    (hX : IsUnifIntegrable X P) (hXY : ∀ i, IdentDistrib (Y i) (X i) (Q i) (P i)) :
    IsUnifIntegrable Y Q := by
  rw [isUnifIntegrable_iff] at hX ⊢
  refine ⟨fun i ↦ (hXY i).integrable_iff.mpr (hX.1 i), fun ε hε ↦ ?_⟩
  obtain ⟨K, hK, hbd⟩ := hX.2 ε hε; exact ⟨K, hK, fun i ↦
    (setIntegral_indicator_identDistrib (hXY i) continuous_abs.measurable).trans_le (hbd i)⟩

private lemma isUnifIntegrable_nat_of_eventually {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} (hf : ∀ n, Integrable (f n) P) (htail : ∀ ε : ℝ, 0 < ε → ∃ K ≥ (0 : ℝ),
      ∃ N : ℕ, ∀ n ≥ N, ∫ ω in {ω | K < |f n ω|}, |f n ω| ∂P ≤ ε) :
    IsUnifIntegrable f (fun _ ↦ P) := by
  rw [isUnifIntegrable_iff]; refine ⟨hf, fun ε hε ↦ ?_⟩; obtain ⟨K₀, hK₀, N, hN⟩ := htail ε hε
  have hmono {A B : ℝ} (hAB : A ≤ B) (n : ℕ) : ∫ ω in {ω | B < |f n ω|}, |f n ω| ∂P ≤
      ∫ ω in {ω | A < |f n ω|}, |f n ω| ∂P := setIntegral_mono_set (hf n).abs.integrableOn
    (.of_forall fun _ ↦ abs_nonneg _) (.of_forall fun _ h ↦ hAB.trans_lt h)
  have hfin : ∀ m : ℕ, ∃ K ≥ K₀, ∀ n < m, ∫ ω in {ω | K < |f n ω|}, |f n ω| ∂P ≤ ε := by
    intro m; induction m with
    | zero => exact ⟨K₀, le_rfl, fun _ hn ↦ (Nat.not_lt_zero _ hn).elim⟩
    | succ m ih =>
      obtain ⟨K₁, hK₁, hm⟩ := ih; obtain ⟨K₂, _, hK₂⟩ :=
        (isUnifIntegrable_iff.mp (isUnifIntegrable_singleton (ι := Unit) (hf m))).2 ε hε
      exact ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), fun n hn ↦ (Nat.lt_succ_iff_lt_or_eq.mp
        hn).elim (fun h ↦ (hmono (le_max_left _ _) n).trans (hm n h)) fun h ↦
        (hmono (le_max_right _ _) n).trans (h ▸ hK₂ ())⟩
  obtain ⟨K, hK, hlt⟩ := hfin N
  exact ⟨K, hK₀.trans hK, fun n ↦ (lt_or_ge n N).elim (hlt n) fun h ↦ (hmono hK n).trans (hN n h)⟩

private lemma setIntegral_abs_sq_le_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : Integrable g μ) (K : ℝ)
    (h1 : ∀ ω, K < f ω ^ 2 → f ω ^ 2 ≤ g ω) (h2 : ∀ ω, 0 ≤ g ω) :
    ∫ ω in {ω | K < |f ω ^ 2|}, |f ω ^ 2| ∂μ ≤ ∫ ω, g ω ∂μ := by
  have hS : NullMeasurableSet {ω | K < |f ω ^ 2|} μ :=
    nullMeasurableSet_lt aemeasurable_const hf.integrable_sq.abs.aemeasurable
  rw [← integral_indicator₀ hS]; refine integral_mono
    (hf.integrable_sq.abs.integrableOn.integrable_indicator₀ hS) hg fun ω ↦ ?_
  by_cases hω : K < |f ω ^ 2|
  · rw [Set.indicator_of_mem hω, abs_of_nonneg (sq_nonneg _)]
    exact h1 ω (by rwa [abs_of_nonneg (sq_nonneg _)] at hω)
  · rw [Set.indicator_of_notMem hω]; exact h2 ω

/-- If `H n ∈ L²(P)` for all `n`, `∫ ω, H n ω ^ 2 ∂P = 1` eventually, and `H` converges in
distribution to `gaussianReal 0 1`, then `fun n ω ↦ H n ω ^ 2` is uniformly integrable. -/
theorem isUnifIntegrable_sq_of_tendstoInDistribution_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℕ → Ω → ℝ} (hH_mem : ∀ n, MemLp (H n) 2 P)
    (hH_sq : ∀ᶠ n in atTop, ∫ ω, H n ω ^ 2 ∂P = 1)
    (hH_conv : TendstoInDistribution H atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1)) :
    IsUnifIntegrable (fun n ω ↦ H n ω ^ 2) (fun _ ↦ P) := by
  refine isUnifIntegrable_nat_of_eventually (fun n ↦ (hH_mem n).integrable_sq) fun ε hε ↦ ?_
  let c (k : ℕ) : ℝ := (k : ℝ) ^ 2 / 2
  let φ (k : ℕ) : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x : ℝ ↦ min (x ^ 2) (c k), (continuous_pow 2).min continuous_const⟩ (c k) fun x y ↦ by
      dsimp; have hc : 0 ≤ c k := by dsimp [c]; positivity
      rw [Real.dist_eq, abs_le]; constructor <;> linarith [le_min (sq_nonneg x) hc,
        le_min (sq_nonneg y) hc, min_le_right (x ^ 2) (c k), min_le_right (y ^ 2) (c k)]
  have hγ : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hγ_sq : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_id_gaussianReal] using (variance_eq_sub hγ).symm
  have hφ_lim : Tendsto (fun k : ℕ ↦ ∫ x, φ k x ∂gaussianReal 0 1) atTop (𝓝 1) := by
    rw [← hγ_sq]; refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ x ^ 2)
      (fun k ↦ (φ k).continuous.aestronglyMeasurable) hγ.integrable_sq (fun k ↦ .of_forall fun x ↦
        by change ‖min (x ^ 2) (c k)‖ ≤ _; rw [Real.norm_of_nonneg (le_min (sq_nonneg x)
          (by dsimp [c]; positivity))]; exact min_le_left _ _) (.of_forall fun x ↦
      tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_ge_atTop (⌈2 * x ^ 2⌉₊ + 1)] with k hk
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
        have h2x : 2 * x ^ 2 ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : _ ≤ k))
        change x ^ 2 = min (x ^ 2) (c k); exact (min_eq_left (by dsimp [c]; nlinarith)).symm)
  obtain ⟨k, _, _⟩ := (((tendsto_order.mp hφ_lim).1 (1 - ε / 4) (by linarith)).and
    (eventually_ge_atTop 1)).exists
  have hconv_k : Tendsto (fun n ↦ ∫ ω, φ k (H n ω) ∂P) atTop (𝓝 (∫ x, φ k x ∂gaussianReal 0 1)) :=
    by simpa using (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun n ↦ (hH_mem n).aemeasurable) aemeasurable_id).mp hH_conv (φ k)
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    hH_sq.and ((tendsto_order.mp hconv_k).1 (1 - ε / 2) (by linarith))
  refine ⟨(k : ℝ) ^ 2, sq_nonneg _, N, fun n hn ↦ ?_⟩; obtain ⟨hsq_eq, hφ_gt⟩ := hN n hn
  have hφ_int : Integrable (fun ω ↦ φ k (H n ω)) P := Integrable.of_bound
    ((φ k).continuous.measurable.comp_aemeasurable (hH_mem n).aemeasurable).aestronglyMeasurable
    (c k) (.of_forall fun ω ↦ by change ‖min (H n ω ^ 2) (c k)‖ ≤ c k; rw [Real.norm_of_nonneg
      (le_min (sq_nonneg _) (by dsimp [c]; positivity))]; exact min_le_right _ _)
  have hle := setIntegral_abs_sq_le_of_le (hH_mem n) (((hH_mem n).integrable_sq.sub
    hφ_int).const_mul 2) ((k : ℝ) ^ 2) (fun ω hω ↦ by
      have hgt : c k < H n ω ^ 2 := by dsimp [c]; linarith [sq_nonneg (k : ℝ)]
      change _ ≤ 2 * (H n ω ^ 2 - min (H n ω ^ 2) (c k))
      rw [min_eq_right hgt.le]; dsimp [c]; linarith) fun ω ↦ by
    change 0 ≤ 2 * (H n ω ^ 2 - min (H n ω ^ 2) (c k)); linarith [min_le_left (H n ω ^ 2) (c k)]
  dsimp only [Pi.sub_apply] at hle
  rw [integral_const_mul, integral_sub (hH_mem n).integrable_sq hφ_int] at hle; linarith

end UIHelpers

/-! ### 2. Index Decomposition and Diagonal-Degeneracy Regime -/
section DiagonalRegime

private def offDiagPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 < p.2)

private lemma mem_offDiagPairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ offDiagPairs n ↔ p.1 < n ∧ p.2 < n ∧ p.1 < p.2 := by simp [offDiagPairs, and_assoc]

private lemma sum_sq_eq_diag_add_offDiagPairs {β : Type*} [AddCommMonoid β]
    (f : ℕ × ℕ → β) (n : ℕ) : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f (i, j) =
      (∑ i ∈ Finset.range n, f (i, i)) + ∑ p ∈ offDiagPairs n, (f p + f p.swap) := by
  have hsucc (m : ℕ) : offDiagPairs (m + 1) =
      offDiagPairs m ∪ (Finset.range m).image (fun i ↦ (i, m)) := by
    ext ⟨a, b⟩; simp only [mem_offDiagPairs, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq]; refine ⟨fun ⟨ha, hb, hab⟩ ↦ ?_, ?_⟩
    · rcases (Nat.lt_succ_iff.mp hb).eq_or_lt with rfl | hb'
      exacts [Or.inr ⟨a, hab, rfl, rfl⟩, Or.inl ⟨hab.trans hb', hb', hab⟩]
    · rintro (⟨_, _, _⟩ | ⟨_, _, rfl, rfl⟩) <;> refine ⟨by omega, by omega, by omega⟩
  have hdisj (m : ℕ) : Disjoint (offDiagPairs m) ((Finset.range m).image (fun i ↦ (i, m))) := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2; rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
    have h1' := (mem_offDiagPairs.mp h1).2.1; have h2' := (Prod.mk.inj hi).2; omega
  induction n with
  | zero => simp [offDiagPairs]
  | succ m ih =>
    rw [hsucc m, Finset.sum_union (hdisj m), Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).1),
      Finset.sum_range_succ]; simp_rw [Finset.sum_range_succ]; simp only [Prod.swap_prod_mk]
    rw [Finset.sum_add_distrib, ih, Finset.sum_add_distrib,
      Finset.sum_add_distrib (f := fun x ↦ f (x, m)) (g := fun x ↦ f (m, x))]; abel

private lemma integral_sum_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ × ℕ → Ω → ℝ} (hexch : JointlyExchangeable P X)
    (hX_meas : ∀ p, Measurable (X p)) (hX_Lp : ∀ p, MemLp (X p) 2 P) (n : ℕ) :
    ∫ ω', sumSq X n ω' ∂P = (∑ _i ∈ Finset.range n, ∫ ω', X (0, 0) ω' ∂P) +
      ∑ _p ∈ offDiagPairs n, (2 * ∫ ω', X (0, 1) ω' ∂P) := by
  have hAEM : ∀ p, AEMeasurable (X p) P := fun p ↦ (hX_meas p).aemeasurable
  have hint : ∀ p, Integrable (X p) P := fun p ↦ (hX_Lp p).integrable one_le_two
  dsimp only [sumSq]; rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint _]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint _,
    sum_sq_eq_diag_add_offDiagPairs (fun p ↦ ∫ ω', X p ω' ∂P) n]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ jointlyExchangeable_integral_diag
    hexch hAEM i) (Finset.sum_congr rfl fun p hp ↦ ?_)
  have hij := (mem_offDiagPairs.mp hp).2.2.ne; rw [jointlyExchangeable_integral_offDiag hexch
    hAEM hij, Prod.swap_prod_mk, jointlyExchangeable_integral_offDiag hexch hAEM hij.symm]; ring

private lemma memLp_sum_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ × ℕ → Ω → ℝ}
    (hX_Lp : ∀ p, MemLp (X p) 2 P) (n : ℕ) : MemLp (sumSq X n) 2 P := by
  rw [show sumSq X n = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) from by
    ext; simp [sumSq, Finset.sum_apply]]
  exact memLp_finsetSum' _ fun i _ ↦ memLp_finsetSum' _ fun j _ ↦ hX_Lp (i, j)

private lemma memLp_std_sum_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ × ℕ → Ω → ℝ} (hX_Lp : ∀ p, MemLp (X p) 2 P) (n : ℕ) :
    MemLp (fun ω ↦ (sumSq X n ω - ∫ ω', sumSq X n ω' ∂P) / Real.sqrt Var[sumSq X n; P]) 2 P := by
  rw [show (fun ω ↦ (sumSq X n ω - ∫ ω', sumSq X n ω' ∂P) / Real.sqrt Var[sumSq X n; P]) =
      fun ω ↦ (Real.sqrt Var[sumSq X n; P])⁻¹ * (sumSq X n ω - ∫ ω', sumSq X n ω' ∂P) from by
        ext; ring]; exact ((memLp_sum_sq hX_Lp n).sub (memLp_const _)).const_mul _

private lemma integral_sq_std_eq_one_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (hv : 0 < Var[Z; P]) :
    ∫ ω, ((Z ω - ∫ ω', Z ω' ∂P) / Real.sqrt Var[Z; P]) ^ 2 ∂P = 1 := by
  rw [show (fun ω ↦ ((Z ω - ∫ ω', Z ω' ∂P) / Real.sqrt Var[Z; P]) ^ 2) = fun ω ↦
    (Z ω - ∫ ω', Z ω' ∂P) ^ 2 / Var[Z; P] from by ext; rw [div_pow, Real.sq_sqrt hv.le],
    integral_div, ← variance_eq_integral hZ.aemeasurable, div_self hv.ne']

private lemma iIndepFun_diag_of_jointlyDissociated {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ × ℕ → Ω → ℝ}
    (hd : JointlyDissociated P X) : iIndepFun (fun i ω ↦ X (i, i) ω) P := by
  classical
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S sets hsets ↦ ?_
  induction S using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
    have hind := (Indep_iff _ _ _).mp (hd.indep_blockSigma_prod_self
      (by simpa [Set.disjoint_singleton_left] : Disjoint ({a} : Set ℕ) ↑t))
      ((fun ω ↦ X (a, a) ω) ⁻¹' sets a) (⋂ i ∈ t, (fun ω ↦ X (i, i) ω) ⁻¹' sets i)
      ((measurable_blockSigma_of_mem (Z := X) (S := {a} ×ˢ {a}) (Set.mk_mem_prod rfl rfl))
        (hsets a (Finset.mem_insert_self a t))) (MeasurableSet.biInter (Finset.countable_toSet t)
        fun i hi ↦ (measurable_blockSigma_of_mem (Z := X) (S := ↑t ×ˢ ↑t) (Set.mk_mem_prod hi hi))
          (hsets i (Finset.mem_insert_of_mem hi)))
    rw [Finset.set_biInter_insert, Finset.prod_insert hat, hind,
      ih fun i hi ↦ hsets i (Finset.mem_insert_of_mem hi)]

private lemma isUnifIntegrable_sq_std_sum_sq_of_deg_diag {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ × ℕ → Ω → ℝ}
    (hexch : JointlyExchangeable P X) (hd : JointlyDissociated P X)
    (hX_meas : ∀ p, Measurable (X p)) (hX_Lp : ∀ p, MemLp (X p) 2 P)
    (hτ : jointArrayAsympVar P X = 0) (hb : Var[fun ω ↦ X (0, 1) ω + X (1, 0) ω; P] = 0) :
    IsUnifIntegrable (fun n ω ↦
      ((sumSq X n ω - ∫ ω', sumSq X n ω' ∂P) / Real.sqrt Var[sumSq X n; P]) ^ 2) (fun _ ↦ P) := by
  let a := Var[X (0, 0); P]; have hvar_eq (n : ℕ) : Var[sumSq X n; P] = (n : ℝ) * a := by
    rw [variance_sum_sq_of_jointArrayAsympVar_eq_zero hexch hd hX_meas hX_Lp hτ n, hb, mul_zero,
      add_zero]
  rcases eq_or_lt_of_le (variance_nonneg (X (0, 0)) P) with ha0 | ha_pos
  · rw [show (fun n ω ↦ ((sumSq X n ω - ∫ ω', sumSq X n ω' ∂P) / Real.sqrt Var[sumSq X n; P]) ^ 2)
        = fun _ _ ↦ 0 from by ext n ω; dsimp only [a] at hvar_eq; rw [hvar_eq n, ← ha0, mul_zero,
          Real.sqrt_zero, div_zero, zero_pow two_ne_zero]]; exact isUnifIntegrable_zero _
  · have hAEM : ∀ p, AEMeasurable (X p) P := fun p ↦ (hX_meas p).aemeasurable
    let m00 := ∫ ω', X (0, 0) ω' ∂P; let m01 := ∫ ω', X (0, 1) ω' ∂P
    let ξ (i : ℕ) (ω : Ω) := (X (i, i) ω - m00) / Real.sqrt a
    let H (n : ℕ) (ω : Ω) := (sumSq X n ω - ∫ ω', sumSq X n ω' ∂P) / Real.sqrt Var[sumSq X n; P]
    let D (n : ℕ) (ω : Ω) := (∑ i ∈ Finset.range n, (X (i, i) ω - m00)) / Real.sqrt ((n : ℝ) * a)
    have hH_ae (n : ℕ) : H n =ᵐ[P] D n := by
      have hp_ae : ∀ p ∈ offDiagPairs n, ∀ᵐ ω ∂P, X p ω + X p.swap ω = 2 * m01 := fun p hp ↦ by
        rcases p with ⟨i, j⟩; have hij := (mem_offDiagPairs.mp hp).2.2.ne
        have hm_p : ∫ ω, (X (i, j) ω + X (j, i) ω) ∂P = 2 * m01 := by
          rw [integral_add ((hX_Lp _).integrable one_le_two) ((hX_Lp _).integrable one_le_two),
            jointlyExchangeable_integral_offDiag hexch hAEM hij,
            jointlyExchangeable_integral_offDiag hexch hAEM hij.symm]; ring
        have hmem : MemLp (fun ω ↦ X (i, j) ω + X (j, i) ω) 2 P := (hX_Lp _).add (hX_Lp _)
        filter_upwards [ae_eq_integral_of_variance_eq_zero hmem (by
          rw [jointlyExchangeable_variance_offDiag_add_swap hexch hAEM hij, hb])] with ω hω
        rwa [hm_p] at hω
      filter_upwards [(ae_ball_iff (offDiagPairs n).countable_toSet).mpr hp_ae] with ω hω
      dsimp only [H, D, sumSq]; rw [sum_sq_eq_diag_add_offDiagPairs (fun p ↦ X p ω) n,
        integral_sum_sq_eq hexch hX_meas hX_Lp, hvar_eq n, Finset.sum_congr rfl hω,
        add_sub_add_right_eq_sub, Finset.sum_sub_distrib]
    have hξ0 : ∫ ω, ξ 0 ω ∂P = 0 := by dsimp only [ξ, m00]; rw [integral_div, integral_sub
      ((hX_Lp (0, 0)).integrable one_le_two) (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self, zero_div]
    have hclt := tendstoInDistribution_inv_sqrt_mul_sum (HasLaw.id (μ := gaussianReal 0 1)) hξ0
      (integral_sq_std_eq_one_of_pos (hX_Lp (0, 0)) ha_pos) ((iIndepFun_diag_of_jointlyDissociated
      hd).comp (fun _ y ↦ (y - m00) / Real.sqrt a) fun _ ↦ by fun_prop) fun i ↦
      (jointlyExchangeable_identDistrib_diag hexch hAEM i).comp
        (u := fun y : ℝ ↦ (y - m00) / Real.sqrt a) (by fun_prop)
    rw [show (fun (n : ℕ) ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, ξ i ω) = D from by
      ext n ω; dsimp only [ξ, D]; rw [← Finset.sum_div, ← div_eq_inv_mul, div_div,
        mul_comm (Real.sqrt a) (Real.sqrt n), ← Real.sqrt_mul (Nat.cast_nonneg n)]] at hclt
    refine isUnifIntegrable_sq_of_tendstoInDistribution_gaussianReal
      (fun n ↦ memLp_std_sum_sq hX_Lp n) ?_ (hclt.congr (fun n ↦ (hH_ae n).symm)
        (.of_forall fun _ ↦ rfl))
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact integral_sq_std_eq_one_of_pos (memLp_sum_sq hX_Lp n)
      (by rw [hvar_eq n]; exact mul_pos (Nat.cast_pos.mpr hn) ha_pos)

end DiagonalRegime

/-! ### 3. Off-Diagonal Degeneracy Regime via Truncated Coding Kernels -/
section OffDiagonalRegime

private noncomputable abbrev vol2 : Measure (I × I) := volume.prod volume

private noncomputable abbrev vol3 : Measure (I × I × I) := volume.prod vol2

private noncomputable abbrev noiseMu : Measure (NoiseIndex Unit (Sym2 ℕ) → I) :=
  noiseMeasure Unit (Sym2 ℕ)

private abbrev noiseTriple (p : ℕ × ℕ) (u : NoiseIndex Unit (Sym2 ℕ) → I) : I × I × I :=
  (u (.vertex () p.1), u (.vertex () p.2), u (.cell s(p.1, p.2)))

private abbrev noiseEval (F : I × I × I → ℝ) (p : ℕ × ℕ)
    (u : NoiseIndex Unit (Sym2 ℕ) → I) : ℝ := F (noiseTriple p u)

private lemma memLp_two_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) (B : ℝ) (hb : ∀ x, |f x| ≤ B) :
    MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable B (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hb x))

private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) (B : ℝ) (hb : ∀ x, |f x| ≤ B) :
    Integrable f μ := (memLp_two_of_abs_le hf B hb).integrable one_le_two

private lemma abs_integral_le_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : Measurable g) (B : ℝ) (hb : ∀ x, |g x| ≤ B) :
    |∫ x, g x ∂μ| ≤ B := (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm g).trans <|
  (integral_mono (integrable_of_abs_le hg B hb).norm (integrable_const B) fun x ↦ by
    simpa only [Real.norm_eq_abs] using hb x).trans (by simp)

private lemma indepFun_domRestrict_noiseMu (S : Set (NoiseIndex Unit (Sym2 ℕ))) :
    S.domRestrict ⟂ᵢ[noiseMu] Sᶜ.domRestrict := by
  dsimp only [noiseMu]; rw [noiseMeasure_def]
  exact indepFun_domRestrict_infinitePi _ disjoint_compl_right

private lemma map_pair_noiseMeasure {q₁ q₂ : NoiseIndex Unit (Sym2 ℕ)} (hne : q₁ ≠ q₂) :
    noiseMu.map (fun u ↦ (u q₁, u q₂)) = vol2 := by
  dsimp only [noiseMu, vol2]; rw [noiseMeasure_def]; exact Measure.infinitePi_map_eval_prod hne

private lemma map_triple_noiseMeasure {a b : ℕ} (hab : a ≠ b) :
    noiseMu.map (noiseTriple (a, b)) = vol3 := by
  let q₀ : NoiseIndex Unit (Sym2 ℕ) := .vertex () a
  let q₁ : NoiseIndex Unit (Sym2 ℕ) := .vertex () b
  let q₂ : NoiseIndex Unit (Sym2 ℕ) := .cell s(a, b); let S : Set (NoiseIndex Unit (Sym2 ℕ)) := {q₀}
  have hind : (fun u : NoiseIndex Unit (Sym2 ℕ) → I ↦ u q₀) ⟂ᵢ[noiseMu]
      (fun u ↦ (u q₁, u q₂)) := (indepFun_domRestrict_noiseMu S).comp
    (measurable_pi_apply (⟨q₀, rfl⟩ : ↥S)) ((measurable_pi_apply (⟨q₁, by simp [S, q₀, q₁,
      hab.symm]⟩ : ↥Sᶜ)).prodMk (measurable_pi_apply (⟨q₂, by simp [S, q₀, q₂]⟩ : ↥Sᶜ)))
  rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply q₀).aemeasurable
    ((measurable_pi_apply q₁).prodMk (measurable_pi_apply q₂)).aemeasurable,
    map_eval_noiseMeasure, map_pair_noiseMeasure (by simp [q₁, q₂])]

private lemma integral_prod_noise_eq_zero_of_isolated {ι : Type*} {F : I × I × I → ℝ}
    (hF_meas : Measurable F) (hF_symm : ∀ a b c, F (a, b, c) = F (b, a, c))
    (hF_zero : ∀ᵐ a : I ∂volume, ∫ bc : I × I, F (a, bc.1, bc.2) ∂vol2 = 0)
    (s : Finset ι) {k : ι} (hk : k ∈ s) (q : ι → ℕ × ℕ) (hq : ∀ j ∈ s, (q j).1 < (q j).2)
    (v : ℕ) (hv : v = (q k).1 ∨ v = (q k).2) (hiso : ∀ j ∈ s, j ≠ k → v ≠ (q j).1 ∧ v ≠ (q j).2)
    (hint : Integrable (fun u ↦ ∏ j ∈ s, noiseEval F (q j) u) noiseMu) :
    ∫ u, ∏ j ∈ s, noiseEval F (q j) u ∂noiseMu = 0 := by
  classical
  let w := if v = (q k).1 then (q k).2 else (q k).1; have hk_ne := (hq k hk).ne
  have hvw : v ≠ w := by dsimp only [w]; split_ifs with h <;> [exact h ▸ hk_ne; exact h]
  let q₁ : NoiseIndex Unit (Sym2 ℕ) := .vertex () v
  let q₂ : NoiseIndex Unit (Sym2 ℕ) := .cell s(v, w)
  let S : Set (NoiseIndex Unit (Sym2 ℕ)) := {q₁, q₂}
  have hw_mem : NoiseIndex.vertex () w ∈ Sᶜ := by simp [S, q₁, q₂, hvw.symm]
  have hpair_set : s(v, w) = s((q k).1, (q k).2) := by
    rcases hv with rfl | rfl <;> simp [w, hk_ne.symm, Sym2.eq_swap]
  have hj_mem (j : ι) (hjs : j ∈ s) (hjk : j ≠ k) : NoiseIndex.vertex () (q j).1 ∈ Sᶜ ∧
      NoiseIndex.vertex () (q j).2 ∈ Sᶜ ∧ NoiseIndex.cell s((q j).1, (q j).2) ∈ Sᶜ := by
    obtain ⟨h1, h2⟩ := hiso j hjs hjk; refine ⟨by simp [S, q₁, q₂, h1.symm], by simp [S, q₁, q₂,
      h2.symm], ?_⟩; simp only [S, q₁, q₂, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, reduceCtorEq, NoiseIndex.cell.injEq, false_or, hpair_set]
    intro heq; rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hv with rfl | rfl <;>
      omega
  let hmem (j : ↥(s.erase k)) :=
      hj_mem j.val (Finset.mem_erase.mp j.property).2 (Finset.mem_erase.mp j.property).1
  let G (y : ↥Sᶜ → I) := ∏ j ∈ (s.erase k).attach,
    F (y ⟨_, (hmem j).1⟩, y ⟨_, (hmem j).2.1⟩, y ⟨_, (hmem j).2.2⟩)
  have hG : Measurable G := Finset.measurable_prod _ fun _ _ ↦ hF_meas.comp (by fun_prop)
  have hprod_eq : (fun u ↦ ∏ j ∈ s, noiseEval F (q j) u) = fun u ↦
      F (u (.vertex () v), u (.vertex () w), u (.cell s(v, w))) * G (Sᶜ.domRestrict u) := by
    ext u; rw [← Finset.mul_prod_erase s (fun j ↦ noiseEval F (q j) u) hk]; congr 1
    · dsimp only [noiseEval, noiseTriple, w]; split_ifs with h
      · rcases hv with rfl | h2; exacts [rfl, absurd (h.symm.trans h2) hk_ne]
      · rcases hv with rfl | rfl; exacts [absurd rfl h, by rw [hF_symm, Sym2.eq_swap]]
    · dsimp only [G]; rw [← Finset.prod_attach (s.erase k) fun j ↦ noiseEval F (q j) u]; rfl
  let Φ (u : NoiseIndex Unit (Sym2 ℕ) → I) := ((u q₁, u q₂), Sᶜ.domRestrict u)
  have hΦ : Measurable Φ :=
    ((measurable_pi_apply q₁).prodMk (measurable_pi_apply q₂)).prodMk (Set.measurable_restrict Sᶜ)
  let H (p : (I × I) × (↥Sᶜ → I)) := F (p.1.1, p.2 ⟨.vertex () w, hw_mem⟩, p.1.2) * G p.2
  have hH_meas : Measurable H := (hF_meas.comp ((measurable_fst.comp measurable_fst).prodMk
    (((measurable_pi_apply (⟨.vertex () w, hw_mem⟩ : ↥Sᶜ)).comp measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)))).mul (hG.comp measurable_snd)
  have hmap : noiseMu.map Φ = vol2.prod (noiseMu.map Sᶜ.domRestrict) := by
    have hind := (indepFun_domRestrict_noiseMu S).comp (show Measurable fun x : ↥S → I ↦
      (x ⟨q₁, by simp [S]⟩, x ⟨q₂, by simp [S]⟩) from by fun_prop) measurable_id
    change noiseMu.map (fun u ↦ ((u q₁, u q₂), Sᶜ.domRestrict u)) = _
    rw [hind.map_prod_eq_prod_map_map ((measurable_pi_apply q₁).prodMk
      (measurable_pi_apply q₂)).aemeasurable (Set.measurable_restrict Sᶜ).aemeasurable,
      map_pair_noiseMeasure (by simp [q₁, q₂])]
  have hH_int : Integrable H (vol2.prod (noiseMu.map Sᶜ.domRestrict)) := by
    rw [← hmap, integrable_map_measure hH_meas.aestronglyMeasurable hΦ.aemeasurable]
    change Integrable (fun u ↦ F (u (.vertex () v), u (.vertex () w), u (.cell s(v, w))) *
      G (Sᶜ.domRestrict u)) noiseMu; rw [← hprod_eq]; exact hint
  have hmS : Measurable (Sᶜ.domRestrict : (NoiseIndex Unit (Sym2 ℕ) → I) → (↥Sᶜ → I)) :=
    Set.measurable_restrict Sᶜ
  have hmarg : (noiseMu.map Sᶜ.domRestrict).map (fun y : ↥Sᶜ → I ↦ y ⟨.vertex () w, hw_mem⟩) =
      volume := by rw [Measure.map_map (by fun_prop) hmS]; exact map_eval_noiseMeasure _
  rw [hprod_eq]; change ∫ u, H (Φ u) ∂noiseMu = 0; rw [← integral_map hΦ.aemeasurable
    hH_meas.aestronglyMeasurable, hmap, integral_prod_symm _ hH_int]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_of_ae_map (measurable_pi_apply (⟨.vertex () w, hw_mem⟩ : ↥Sᶜ)).aemeasurable
    (hmarg.symm ▸ hF_zero : ∀ᵐ a ∂_, _)] with y hy
  change ∫ bc : I × I, H (bc, y) ∂vol2 = 0
  rw [show (fun bc : I × I ↦ H (bc, y)) = fun bc : I × I ↦ F (y ⟨.vertex () w, hw_mem⟩, bc.1,
    bc.2) * G y from funext fun bc ↦ by dsimp only [H]; rw [hF_symm bc.1 _ bc.2],
    integral_mul_const, hy, zero_mul]

private lemma integral_pow_four_offDiag_le {F : I × I × I → ℝ} (hF_meas : Measurable F)
    {B : ℝ} (hB : 0 ≤ B) (hF_bdd : ∀ p, |F p| ≤ B) (hF_symm : ∀ a b c, F (a, b, c) = F (b, a, c))
    (hF_zero : ∀ a : I, ∫ bc : I × I, F (a, bc.1, bc.2) ∂vol2 = 0) (n : ℕ) :
    ∫ u, (∑ p ∈ offDiagPairs n, noiseEval F p u) ^ 4 ∂noiseMu ≤
      (4 ^ 8 : ℝ) * B ^ 4 * (n : ℝ) ^ 4 := by
  classical
  let S := Fintype.piFinset fun _ : Fin 4 ↦ offDiagPairs n
  let verts (q : Fin 4 → ℕ × ℕ) := Finset.univ.biUnion fun j : Fin 4 ↦ ({(q j).1, (q j).2} :
    Finset ℕ)
  have hprod_bdd (q : Fin 4 → ℕ × ℕ) (u) : |∏ j : Fin 4, noiseEval F (q j) u| ≤ B ^ 4 :=
    (Finset.abs_prod _ _).trans_le <|
      (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ hF_bdd _).trans_eq (by simp)
  have hint_q (q : Fin 4 → ℕ × ℕ) :
      Integrable (fun u ↦ ∏ j : Fin 4, noiseEval F (q j) u) noiseMu := integrable_of_abs_le
    (Finset.measurable_prod Finset.univ fun j _ ↦ hF_meas.comp (by fun_prop)) (B ^ 4) (hprod_bdd q)
  have hbad_zero : ∀ q ∈ S.filter (fun q ↦ ¬ (verts q).card ≤ 4),
      ∫ u, ∏ j : Fin 4, noiseEval F (q j) u ∂noiseMu = 0 := by
    intro q hq; obtain ⟨hq_mem, hgt⟩ := Finset.mem_filter.mp hq
    have hq_pair (j : Fin 4) := mem_offDiagPairs.mp ((Fintype.mem_piFinset.mp hq_mem) j)
    let occ (v : ℕ) := Finset.univ.filter fun j : Fin 4 ↦ v = (q j).1 ∨ v = (q j).2
    have hrow (j : Fin 4) : (verts q |>.filter fun v ↦ v = (q j).1 ∨ v = (q j).2).card = 2 := by
      rw [show (verts q |>.filter fun v ↦ v = (q j).1 ∨ v = (q j).2) = {(q j).1, (q j).2} from by
        ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, verts,
          Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨j, h⟩, h⟩⟩,
        Finset.card_pair (hq_pair j).2.2.ne]
    have hsum_deg : ∑ v ∈ verts q, (occ v).card = 8 := by
      simp_rw [occ, Finset.card_filter]; rw [Finset.sum_comm]; simp_rw [← Finset.card_filter]
      simp [hrow]
    obtain ⟨v, hvV, _⟩ : ∃ v ∈ verts q, (occ v).card < 2 := by
      by_contra! hall; have hle := (Finset.sum_le_sum hall).trans_eq hsum_deg
      rw [Finset.sum_const, smul_eq_mul] at hle; exact hgt (by omega)
    simp only [verts, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and] at hvV; obtain ⟨k, hk⟩ := hvV
    refine integral_prod_noise_eq_zero_of_isolated hF_meas hF_symm (.of_forall hF_zero) Finset.univ
      (Finset.mem_univ k) q (fun j _ ↦ (hq_pair j).2.2) v hk (fun j _ hjk ↦ ?_) (hint_q q)
    by_contra hnot; have h2 : 2 ≤ (occ v).card := by
      simpa only [Finset.card_pair hjk.symm] using Finset.card_le_card (s := {k, j}) fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [occ, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl <;> tauto
    omega
  have hcard : ((S.filter fun q ↦ (verts q).card ≤ 4).card : ℝ) ≤ 4 ^ 8 * (n : ℝ) ^ 4 := by
    let T := (Fintype.piFinset fun _ : Fin 4 ↦ Finset.range n) ×ˢ
      (Finset.univ : Finset (Fin 4 → Fin 4 × Fin 4))
    have hsub : S.filter (fun q ↦ (verts q).card ≤ 4) ⊆
        T.image (fun p j ↦ (p.1 (p.2 j).1, p.1 (p.2 j).2)) := fun q hq ↦ by
      obtain ⟨hq_mem, hq_card⟩ := Finset.mem_filter.mp hq
      have hq_pair (j : Fin 4) := mem_offDiagPairs.mp ((Fintype.mem_piFinset.mp hq_mem) j)
      let φ (i : Fin 4) : ℕ :=
        if h : i.val < (verts q).card then ((verts q).equivFin.symm ⟨i.val, h⟩ : ℕ) else (q 0).1
      let idx (x : ℕ) : Fin 4 := if h : x ∈ verts q then
        ⟨((verts q).equivFin ⟨x, h⟩).val, ((verts q).equivFin ⟨x, h⟩).isLt.trans_le hq_card⟩
        else 0
      have hφ_idx {x : ℕ} (hx : x ∈ verts q) : φ (idx x) = x := by
        have hi := ((verts q).equivFin ⟨x, hx⟩).isLt
        simp only [φ, idx, hx, hi, ↓reduceDIte, Fin.eta]
        exact congrArg Subtype.val ((verts q).equivFin.symm_apply_apply ⟨x, hx⟩)
      refine Finset.mem_image.mpr ⟨(φ, fun j ↦ (idx (q j).1, idx (q j).2)),
        Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, Finset.mem_univ _⟩,
        funext fun j ↦ Prod.ext (hφ_idx (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp⟩))
          (hφ_idx (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp⟩))⟩
      dsimp only [φ]; split_ifs with h
      · obtain ⟨j, hj⟩ := Finset.mem_biUnion.mp ((verts q).equivFin.symm ⟨i.val, h⟩).property
        rcases Finset.mem_insert.mp hj.2 with h1 | h1
        · exact Finset.mem_range.mpr (h1 ▸ (hq_pair j).1)
        · exact Finset.mem_range.mpr ((Finset.mem_singleton.mp h1) ▸ (hq_pair j).2.1)
      · exact Finset.mem_range.mpr (hq_pair 0).1
    have hT_card : T.card = 4 ^ 8 * n ^ 4 := by
      simp only [T, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Finset.card_range, Fintype.card_fun, Fintype.card_prod]; norm_num; ring
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hT_card.le)
  simp_rw [Finset.sum_pow' (offDiagPairs n)]; rw [integral_finsetSum _ fun q _ ↦ hint_q q,
    ← Finset.sum_filter_add_sum_filter_not S (fun q ↦ (verts q).card ≤ 4),
    Finset.sum_eq_zero hbad_zero, add_zero]
  refine (Finset.sum_le_sum (g := fun _ ↦ B ^ 4) fun q _ ↦ (integral_mono (hint_q q)
    (integrable_const (B ^ 4)) fun u ↦ (le_abs_self _).trans (hprod_bdd q u)).trans
    (by simp)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]; exact (mul_le_mul_of_nonneg_right hcard
    (pow_nonneg hB 4)).trans_eq (by ring)

private lemma noise_orthogonality_sq {F : I × I × I → ℝ} (hF_meas : Measurable F)
    (hF_mem : MemLp F 2 vol3) (hF_symm : ∀ a b c, F (a, b, c) = F (b, a, c))
    (hF_zero : ∀ᵐ a : I ∂volume, ∫ bc : I × I, F (a, bc.1, bc.2) ∂vol2 = 0) (n : ℕ) :
    ∫ u, (∑ p ∈ offDiagPairs n, noiseEval F p u) ^ 2 ∂noiseMu =
      ((offDiagPairs n).card : ℝ) * ∫ q : I × I × I, F q ^ 2 ∂vol3 := by
  classical
  have hZ_Lp {a b : ℕ} (hab : a ≠ b) : MemLp (noiseEval F (a, b)) 2 noiseMu := by
    change MemLp (F ∘ noiseTriple (a, b)) 2 noiseMu
    rw [← memLp_map_measure_iff (map_triple_noiseMeasure hab ▸ hF_mem.aestronglyMeasurable)
      (by fun_prop), map_triple_noiseMeasure hab]; exact hF_mem
  have hZ_mul {a b c d : ℕ} (hab : a < b) (hcd : c < d) (hne : (a, b) ≠ (c, d)) :
      ∫ u, noiseEval F (a, b) u * noiseEval F (c, d) u ∂noiseMu = 0 := by
    have hnot : ¬ (a = c ∧ b = d) := fun h ↦ hne (Prod.ext h.1 h.2)
    obtain ⟨v, w, hvw_eq, hvc, hvd⟩ :
        ∃ v w : ℕ, (v = a ∧ w = b ∨ v = b ∧ w = a) ∧ v ≠ c ∧ v ≠ d := by
      by_cases hac : a = c; · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, by omega, by omega⟩
      · by_cases had : a = d; · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, by omega, by omega⟩
        · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, hac, had⟩
    let q : Fin 2 → ℕ × ℕ := fun i ↦ if i = 0 then (a, b) else (c, d)
    have hprod_eq : (fun u ↦ noiseEval F (a, b) u * noiseEval F (c, d) u) =
        fun u ↦ ∏ j : Fin 2, noiseEval F (q j) u := by ext u; simp [Fin.prod_univ_two, q]
    rw [hprod_eq]
    refine integral_prod_noise_eq_zero_of_isolated hF_meas hF_symm hF_zero Finset.univ
      (Finset.mem_univ (0 : Fin 2)) q (fun j _ ↦ by fin_cases j <;> [exact hab; exact hcd]) v
      (by rcases hvw_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [q]) (fun j _ hjk ↦ by
        fin_cases j <;> [exact absurd rfl hjk; exact ⟨hvc, hvd⟩])
      (hprod_eq ▸ (hZ_Lp hab.ne).integrable_mul (hZ_Lp hcd.ne))
  have hint_prod (p q : ℕ × ℕ) (hp : p ∈ offDiagPairs n) (hq : q ∈ offDiagPairs n) :
      Integrable (fun u ↦ noiseEval F p u * noiseEval F q u) noiseMu :=
    (hZ_Lp (mem_offDiagPairs.mp hp).2.2.ne).integrable_mul (hZ_Lp (mem_offDiagPairs.mp hq).2.2.ne)
  rw [show (fun u ↦ (∑ p ∈ offDiagPairs n, noiseEval F p u) ^ 2) = fun u ↦ ∑ p ∈ offDiagPairs n,
      ∑ q ∈ offDiagPairs n, noiseEval F p u * noiseEval F q u from by
      ext u; rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _,
    integral_finsetSum _ fun p hp ↦ integrable_finsetSum _ fun q hq ↦ hint_prod p q hp hq]
  have hrow (p : ℕ × ℕ) (hp : p ∈ offDiagPairs n) :
      ∫ u, ∑ q ∈ offDiagPairs n, noiseEval F p u * noiseEval F q u ∂noiseMu =
        ∫ q, F q ^ 2 ∂vol3 := by
    rw [integral_finsetSum _ fun q hq ↦ hint_prod p q hp hq, Finset.sum_eq_single p]
    · simp_rw [← sq]; change ∫ u, (fun q ↦ F q ^ 2) (noiseTriple p u) ∂noiseMu = _
      rw [← integral_map (by fun_prop) (hF_meas.pow_const 2).aestronglyMeasurable,
        map_triple_noiseMeasure (mem_offDiagPairs.mp hp).2.2.ne]
    · exact fun q hq hqp ↦
        hZ_mul (mem_offDiagPairs.mp hp).2.2 (mem_offDiagPairs.mp hq).2.2 hqp.symm
    · exact fun hp_not ↦ absurd hp hp_not
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]

private lemma exists_bounded_symm_centered_kernel_approx {s : I × I × I → ℝ}
    (hs_meas : Measurable s) (hs_mem : MemLp s 2 vol3)
    (hs_symm : ∀ a b c, s (a, b, c) = s (b, a, c))
    (hs_zero : ∀ᵐ a : I ∂volume, ∫ bc : I × I, s (a, bc.1, bc.2) ∂vol2 = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : I × I × I → ℝ) (B : ℝ), 0 ≤ B ∧ Measurable F ∧ (∀ p, |F p| ≤ B) ∧
      (∀ a b c, F (a, b, c) = F (b, a, c)) ∧
      (∀ a : I, ∫ bc : I × I, F (a, bc.1, bc.2) ∂vol2 = 0) ∧ MemLp (fun p ↦ s p - F p) 2 vol3 ∧
      (∀ᵐ a : I ∂volume, ∫ bc : I × I, (s (a, bc.1, bc.2) - F (a, bc.1, bc.2)) ∂vol2 = 0) ∧
      ∫ p : I × I × I, (s p - F p) ^ 2 ∂vol3 ≤ δ := by
  let t (M : ℝ) (p : I × I × I) := max (-M) (min M (s p))
  let ψ (M : ℝ) (a : I) := ∫ bc : I × I, t M (a, bc.1, bc.2) ∂vol2
  let c (M : ℝ) := ∫ a : I, ψ M a ∂volume
  let f (M : ℝ) (p : I × I × I) := t M p - ψ M p.1 - ψ M p.2.1 + c M
  have hsec (a : I) : Measurable (fun bc : I × I ↦ (a, bc.1, bc.2)) := by fun_prop
  have ht_meas (M : ℝ) : Measurable (t M) := measurable_const.max (measurable_const.min hs_meas)
  have hψ_meas (M : ℝ) : Measurable (ψ M) := ((ht_meas M).comp (measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)))
    |>.stronglyMeasurable.integral_prod_right').measurable
  have hf_meas (M : ℝ) : Measurable (f M) := (((ht_meas M).sub ((hψ_meas M).comp
    measurable_fst)).sub ((hψ_meas M).comp (measurable_fst.comp measurable_snd))).add_const _
  have ht_bdd (M : ℝ) (hM : 0 ≤ M) (p) : |t M p| ≤ M :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hψ_bdd (M : ℝ) (hM : 0 ≤ M) (a) : |ψ M a| ≤ M :=
    abs_integral_le_of_le ((ht_meas M).comp (hsec a)) M fun _ ↦ ht_bdd M hM _
  have hc_bdd (M : ℝ) (hM : 0 ≤ M) : |c M| ≤ M := abs_integral_le_of_le (hψ_meas M) M (hψ_bdd M hM)
  have hf_bdd (M : ℝ) (hM : 0 ≤ M) (p) : |f M p| ≤ 4 * M := by
    dsimp only [f]; linarith [ht_bdd M hM p, hψ_bdd M hM p.1, hψ_bdd M hM p.2.1, hc_bdd M hM,
      abs_add_le (t M p - ψ M p.1 - ψ M p.2.1) (c M),
      abs_sub (t M p - ψ M p.1) (ψ M p.2.1), abs_sub (t M p) (ψ M p.1)]
  have ht_lim : Tendsto (fun M : ℕ ↦ ∫ p : I × I × I, (s p - t M p) ^ 2 ∂vol3) atTop (𝓝 0) := by
    rw [← show ∫ _p : I × I × I, (0 : ℝ) ∂vol3 = 0 by simp]
    refine tendsto_integral_of_dominated_convergence (fun p ↦ s p ^ 2)
      (fun M ↦ ((hs_meas.sub (ht_meas M)).pow_const 2).aestronglyMeasurable) hs_mem.integrable_sq
      (fun M ↦ .of_forall fun p ↦ ?_) (.of_forall fun p ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_ge_atTop ⌈|s p|⌉₊] with M hM
        have hb := abs_le.mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hM))
        change 0 = (s p - t M p) ^ 2; dsimp only [t]
        rw [min_eq_right hb.2, max_eq_right hb.1, sub_self, zero_pow two_ne_zero])
    have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hsub : |s p - t M p| ≤ |s p| := by
      dsimp only [t]; rcases le_total (s p) (-M) with h1 | h1
      · rw [min_eq_right (h1.trans (by linarith)), max_eq_left h1, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · rcases le_total (s p) M with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]; exact abs_nonneg _
        · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]; linarith
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs (s p)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsub 2
  have hf_lim : Tendsto (fun M : ℕ ↦ ∫ p : I × I × I, (s p - f M p) ^ 2 ∂vol3) atTop (𝓝 0) := by
    have h2m : Measurable (fun p : I × I × I ↦ p.2.1) := measurable_fst.comp measurable_snd
    have hmap2 : vol3.map (fun p : I × I × I ↦ p.2.1) = volume := by
      change vol3.map (Prod.fst ∘ Prod.snd) = _
      rw [← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ,
        one_smul, Measure.map_fst_prod, measure_univ, one_smul]
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun M ↦ ?_)
      (by simpa using ht_lim.const_mul 16)
    have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M; let u₀ (p : I × I × I) := s p - t M p
    have hu₀ : MemLp u₀ 2 vol3 := hs_mem.sub (memLp_two_of_abs_le (ht_meas M) M (ht_bdd M hM_nn))
    have hψ_mem : MemLp (ψ M) 2 volume := memLp_two_of_abs_le (hψ_meas M) M (hψ_bdd M hM_nn)
    have hψ_sq : ∫ a : I, ψ M a ^ 2 ∂volume ≤ ∫ p, u₀ p ^ 2 ∂vol3 := by
      refine (integral_mono_ae hψ_mem.integrable_sq hu₀.integrable_sq.integral_prod_left
        ?_).trans_eq (integral_prod _ hu₀.integrable_sq).symm
      filter_upwards [hs_zero, (hs_mem.integrable one_le_two).prod_right_ae,
        hu₀.integrable_sq.prod_right_ae] with a ha0 ha_int ha2
      have hht : Integrable (fun bc : I × I ↦ t M (a, bc.1, bc.2)) vol2 :=
        integrable_of_abs_le ((ht_meas M).comp (hsec a)) M fun _ ↦ ht_bdd M hM_nn _
      have hv := variance_nonneg ((s ∘ fun bc : I × I ↦ (a, bc.1, bc.2)) -
        (t M ∘ fun bc : I × I ↦ (a, bc.1, bc.2))) vol2
      rw [variance_eq_sub ((memLp_two_iff_integrable_sq (((hs_meas.comp (hsec a)).sub
        ((ht_meas M).comp (hsec a))).aestronglyMeasurable)).mpr ha2)] at hv
      dsimp only [Pi.pow_apply, Pi.sub_apply, Function.comp_apply] at hv
      rw [integral_sub ha_int hht, ha0, zero_sub, neg_sq] at hv; linarith
    have hc_sq : c M ^ 2 ≤ ∫ p, u₀ p ^ 2 ∂vol3 := by
      have hv := variance_nonneg (ψ M) volume; rw [variance_eq_sub hψ_mem] at hv
      simp only [Pi.pow_apply] at hv; linarith
    have hi₁ : Integrable (fun p : I × I × I ↦ ψ M p.1 ^ 2) vol3 := (memLp_two_of_abs_le
      ((hψ_meas M).comp measurable_fst) M fun p ↦ hψ_bdd M hM_nn p.1).integrable_sq
    have hi₂ : Integrable (fun p : I × I × I ↦ ψ M p.2.1 ^ 2) vol3 := (memLp_two_of_abs_le
      ((hψ_meas M).comp h2m) M fun p ↦ hψ_bdd M hM_nn p.2.1).integrable_sq
    have hi₃ : Integrable (fun _ : I × I × I ↦ (-c M) ^ 2) vol3 := integrable_const _
    have hi01 : Integrable (fun p ↦ u₀ p ^ 2 + ψ M p.1 ^ 2) vol3 := hu₀.integrable_sq.add hi₁
    have hi012 : Integrable (fun p ↦ u₀ p ^ 2 + ψ M p.1 ^ 2 + ψ M p.2.1 ^ 2) vol3 := hi01.add hi₂
    have hm := integral_mono (hs_mem.sub (memLp_two_of_abs_le (hf_meas M) (4 * M)
        (hf_bdd M hM_nn))).integrable_sq ((hi012.add hi₃).const_mul 4) fun p ↦ by
      dsimp only [Pi.sub_apply, Pi.add_apply, f, u₀]
      nlinarith [sq_nonneg (s p - t M p - ψ M p.1), sq_nonneg (s p - t M p - ψ M p.2.1),
        sq_nonneg (s p - t M p + c M), sq_nonneg (ψ M p.1 - ψ M p.2.1),
        sq_nonneg (ψ M p.1 + c M), sq_nonneg (ψ M p.2.1 + c M)]
    dsimp only [Pi.sub_apply, Pi.add_apply] at hm
    rw [integral_const_mul, integral_add hi012 hi₃, integral_add hi01 hi₂, integral_add
      hu₀.integrable_sq hi₁, show ∫ p : I × I × I, ψ M p.1 ^ 2 ∂vol3 = ∫ a : I, ψ M a ^ 2 ∂volume
      from by rw [integral_prod _ hi₁]; simp [integral_const], show ∫ p : I × I × I, ψ M p.2.1 ^ 2
      ∂vol3 = ∫ a : I, ψ M a ^ 2 ∂volume from by rw [← hmap2, integral_map h2m.aemeasurable
      ((hψ_meas M).pow_const 2).aestronglyMeasurable], integral_const, probReal_univ, smul_eq_mul,
      one_mul, neg_sq] at hm; linarith
  obtain ⟨M, hM⟩ := ((tendsto_order.mp hf_lim).2 δ hδ).exists
  have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hf_zero (a : I) : ∫ bc : I × I, f M (a, bc.1, bc.2) ∂vol2 = 0 := by
    have h1 : Integrable (fun bc : I × I ↦ t M (a, bc.1, bc.2)) vol2 :=
      integrable_of_abs_le ((ht_meas M).comp (hsec a)) M fun _ ↦ ht_bdd M hM_nn _
    have h3 : Integrable (fun bc : I × I ↦ ψ M bc.1) vol2 :=
      integrable_of_abs_le ((hψ_meas M).comp measurable_fst) M fun bc ↦ hψ_bdd M hM_nn bc.1
    have h12 : Integrable (fun bc : I × I ↦ t M (a, bc.1, bc.2) - ψ M a) vol2 :=
      h1.sub (integrable_const _)
    have h123 : Integrable (fun bc : I × I ↦ t M (a, bc.1, bc.2) - ψ M a - ψ M bc.1) vol2 :=
      h12.sub h3
    have hc_eq : ∫ bc : I × I, ψ M bc.1 ∂vol2 = c M := by
      rw [← integral_map measurable_fst.aemeasurable (hψ_meas M).aestronglyMeasurable,
        Measure.map_fst_prod, measure_univ, one_smul]
    change ∫ bc : I × I, (t M (a, bc.1, bc.2) - ψ M a - ψ M bc.1 + c M) ∂vol2 = 0
    rw [integral_add h123 (integrable_const _), integral_sub h12 h3, integral_sub h1
      (integrable_const _), integral_const, integral_const, probReal_univ, smul_eq_mul, one_mul,
      hc_eq]; ring
  refine ⟨f M, 4 * (M : ℝ), by positivity, hf_meas M, hf_bdd M hM_nn, fun a b c' ↦ by
    simp only [f, t, hs_symm a b c']; ring, hf_zero, hs_mem.sub (memLp_two_of_abs_le (hf_meas M)
    (4 * M) (hf_bdd M hM_nn)), ?_, hM.le⟩
  filter_upwards [hs_zero, (hs_mem.integrable one_le_two).prod_right_ae] with a ha0 ha_int
  have hf_int : Integrable (fun bc : I × I ↦ f M (a, bc.1, bc.2)) vol2 :=
    integrable_of_abs_le ((hf_meas M).comp (hsec a)) (4 * M) fun _ ↦ hf_bdd M hM_nn _
  rw [integral_sub (by simpa using ha_int : Integrable (fun bc ↦ s (a, bc.1, bc.2)) vol2) hf_int,
    ha0, hf_zero a, sub_zero]

private lemma setIntegral_sq_three_split_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {H A B C : Ω → ℝ} (hH : MemLp H 2 μ) (hA : MemLp A 2 μ)
    (hB : MemLp B 2 μ) (hCm : Measurable C) {cB K C4 ε : ℝ} (hK : 0 < K) (hε : 0 < ε)
    (hsplit : ∀ ω, H ω = A ω + B ω + C ω) (hCb : ∀ ω, |C ω| ≤ cB)
    (hIA : ∫ ω, A ω ^ 2 ∂μ ≤ ε / 18) (hIB : ∫ ω, B ω ^ 2 ∂μ ≤ ε / 18)
    (hIC : ∫ ω, C ω ^ 4 ∂μ ≤ C4) (hKbd : 81 * C4 / ε ≤ K) :
    ∫ ω in {ω | K < |H ω ^ 2|}, |H ω ^ 2| ∂μ ≤ ε := by
  have hC4 : Integrable (fun ω ↦ C ω ^ 4) μ := integrable_of_abs_le (hCm.pow_const 4) (cB ^ 4)
    fun ω ↦ (abs_pow _ 4).trans_le (pow_le_pow_left₀ (abs_nonneg _) (hCb ω) 4)
  have hAB : Integrable (fun ω ↦ 6 * A ω ^ 2 + 6 * B ω ^ 2) μ :=
    (hA.integrable_sq.const_mul 6).add (hB.integrable_sq.const_mul 6)
  have hle := setIntegral_abs_sq_le_of_le hH (hAB.add (hC4.const_mul (3 * (9 / K)))) K
    (fun ω _ ↦ by
      have h3 : H ω ^ 2 ≤ 3 * (A ω ^ 2 + B ω ^ 2 + C ω ^ 2) := by
        rw [hsplit ω]; nlinarith [sq_nonneg (A ω - B ω), sq_nonneg (A ω - C ω), sq_nonneg (B ω -
          C ω)]
      rcases le_or_gt (C ω ^ 2) (K / 9) with _ | _
      · dsimp only [Pi.add_apply]; linarith [show 0 ≤ 3 * (9 / K) * C ω ^ 4 by positivity]
      · have h24 : C ω ^ 2 ≤ (9 / K) * C ω ^ 4 := by
          rw [show C ω ^ 4 = C ω ^ 2 * C ω ^ 2 by ring]; nlinarith [div_mul_cancel₀ (9 : ℝ) hK.ne']
        dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (A ω), sq_nonneg (B ω),
          mul_le_mul_of_nonneg_left h24 (by norm_num : (0 : ℝ) ≤ 3)])
    fun ω ↦ by dsimp only [Pi.add_apply]; positivity
  dsimp only [Pi.add_apply] at hle
  rw [integral_add hAB (hC4.const_mul _), integral_add (hA.integrable_sq.const_mul 6)
    (hB.integrable_sq.const_mul 6), integral_const_mul, integral_const_mul,
    integral_const_mul] at hle
  have hC4_nn : 0 ≤ C4 := (integral_nonneg fun ω ↦ (pow_nonneg (sq_nonneg (C ω)) 2).trans_eq
    (by ring)).trans hIC
  have hterm : 3 * (9 / K) * C4 ≤ ε / 3 := by
    rw [show 3 * (9 / K) * C4 = (27 * C4) / K by ring, div_le_iff₀ hK]
    nlinarith [(div_le_iff₀ hε).mp hKbd]
  linarith [mul_le_mul_of_nonneg_left hIC (by positivity : 0 ≤ 3 * (9 / K))]

private lemma isUnifIntegrable_sq_std_sum_sq_of_deg_offDiag {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ × ℕ → Ω → ℝ}
    (hexch : JointlyExchangeable P X) (hd : JointlyDissociated P X)
    (hX_meas : ∀ p, Measurable (X p)) (hX_Lp : ∀ p, MemLp (X p) 2 P)
    (hτ : jointArrayAsympVar P X = 0) (hb : 0 < Var[fun ω ↦ X (0, 1) ω + X (1, 0) ω; P]) :
    IsUnifIntegrable (fun n ω ↦
      ((sumSq X n ω - ∫ ω', sumSq X n ω' ∂P) / Real.sqrt Var[sumSq X n; P]) ^ 2) (fun _ ↦ P) := by
  obtain ⟨g, hg, hcode, hs_mem, h_zero⟩ :=
    exists_ergodic_symm_kernel_dissociated hexch hd hX_meas hX_Lp
  let m00 := ∫ ω', X (0, 0) ω' ∂P; let m01 := ∫ ω', X (0, 1) ω' ∂P
  let a := Var[X (0, 0); P]; let b := Var[fun ω ↦ X (0, 1) ω + X (1, 0) ω; P]
  let s : I × I × I → ℝ := fun p ↦ g p + g (p.2.1, p.1, p.2.2) - 2 * m01
  have hs_meas : Measurable s := (hg.add (hg.comp (by fun_prop))).sub_const _
  let Y (p : ℕ × ℕ) (u : NoiseIndex Unit (Sym2 ℕ) → I) := jointArray (fun q ↦ g q.2) p u
  have hid_F {F : (ℕ × ℕ → ℝ) → ℝ} (hF : Measurable F) :
      IdentDistrib (fun u ↦ F fun p ↦ Y p u) (fun ω ↦ F fun p ↦ X p ω) noiseMu P := by
    have hmY : Measurable (fun u p ↦ Y p u) := measurable_jointArray _ (hg.comp measurable_snd)
    have hmX : Measurable (fun ω p ↦ X p ω) := Measurable.of_eval hX_meas
    refine ⟨(hF.comp hmY).aemeasurable, (hF.comp hmX).aemeasurable, ?_⟩
    change noiseMu.map (F ∘ fun u p ↦ Y p u) = P.map (F ∘ fun ω p ↦ X p ω)
    rw [← Measure.map_map hF hmY, ← Measure.map_map hF hmX, hcode]
  let sd (n : ℕ) := Real.sqrt Var[sumSq X n; P]
  let H_Y (n : ℕ) (u) := (sumSq Y n u - ∫ ω', sumSq X n ω' ∂P) / sd n
  have hident_H (n : ℕ) : IdentDistrib (H_Y n)
      (fun ω ↦ (sumSq X n ω - ∫ ω', sumSq X n ω' ∂P) / sd n) noiseMu P := hid_F
    (((Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      measurable_pi_apply (i, j)).sub_const _).div_const _)
  refine isUnifIntegrable_of_identDistrib ?_ fun n ↦ (hident_H n).pow.symm
  have hHY_mem (n : ℕ) : MemLp (H_Y n) 2 noiseMu :=
    (hident_H n).symm.memLp_snd (memLp_std_sum_sq hX_Lp n)
  refine isUnifIntegrable_nat_of_eventually (fun n ↦ (hHY_mem n).integrable_sq) fun ε hε ↦ ?_
  have hAEM : ∀ p, AEMeasurable (X p) P := fun p ↦ (hX_meas p).aemeasurable
  let D (n : ℕ) (u) := ∑ i ∈ Finset.range n, (Y (i, i) u - m00)
  let U (n : ℕ) (u) := ∑ p ∈ offDiagPairs n, noiseEval s p u
  have hD_mem (n : ℕ) : MemLp (D n) 2 noiseMu := by
    rw [show D n = ∑ i ∈ Finset.range n, (fun u ↦ Y (i, i) u - m00) from by ext; simp [D]]
    exact memLp_finsetSum' _ fun i _ ↦ ((hid_F (measurable_pi_apply (i, i))).symm.memLp_snd
      (hX_Lp _)).sub (memLp_const _)
  have hHY_split (n : ℕ) (u) : H_Y n u = (D n u + U n u) / sd n := by
    dsimp only [H_Y, D, U, sumSq]; rw [sum_sq_eq_diag_add_offDiagPairs (fun p ↦ Y p u) n,
      integral_sum_sq_eq hexch hX_meas hX_Lp]
    have hs_eq (p : ℕ × ℕ) : noiseEval s p u = Y p u + Y p.swap u - 2 * m01 := by
      dsimp only [noiseEval, noiseTriple, s, Y]; rw [jointArray_apply, jointArray_apply,
        Sym2.eq_swap]; rfl
    simp_rw [hs_eq, Finset.sum_sub_distrib]; ring
  have hD_sq (n : ℕ) : ∫ u, D n u ^ 2 ∂noiseMu = (n : ℝ) * a := by
    have hfD : Measurable fun x : ℕ × ℕ → ℝ ↦ ∑ i ∈ Finset.range n, (x (i, i) - m00) :=
      Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply (i, i)).sub measurable_const
    rw [(hid_F hfD).pow.integral_eq]
    have hmean_d : ∫ ω, (∑ i ∈ Finset.range n, X (i, i) ω) ∂P = ∑ _i ∈ Finset.range n, m00 := by
      rw [integral_finsetSum _ fun i _ ↦ (hX_Lp (i, i)).integrable one_le_two]
      exact Finset.sum_congr rfl fun i _ ↦ jointlyExchangeable_integral_diag hexch hAEM i
    rw [show (fun ω ↦ (∑ i ∈ Finset.range n, (X (i, i) ω - m00)) ^ 2) = fun ω ↦
        ((∑ i ∈ Finset.range n, X (i, i) ω) - ∫ ω', (∑ i ∈ Finset.range n, X (i, i) ω') ∂P) ^ 2
        from by ext ω; rw [hmean_d, Finset.sum_sub_distrib],
      ← variance_eq_integral (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hX_meas _).aemeasurable),
      show (fun ω ↦ ∑ i ∈ Finset.range n, X (i, i) ω) = ∑ i ∈ Finset.range n, fun ω ↦ X (i, i) ω
        from by ext; simp, IndepFun.variance_sum (fun i _ ↦ hX_Lp (i, i))
        fun _ _ _ _ hij ↦ (iIndepFun_diag_of_jointlyDissociated hd).indepFun hij]
    simp_rw [fun i ↦ jointlyExchangeable_variance_diag hexch hAEM i]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  obtain ⟨sM, B, hB_nn, hsM_meas, hsM_bdd, hsM_symm, hsM_zero, hrM_mem, hrM_zero, hrM_le⟩ :=
    exists_bounded_symm_centered_kernel_approx hs_meas hs_mem (fun x y z ↦ by dsimp [s]; ring)
      (h_zero hτ) (δ := ε * b / 18) (by positivity)
  let UM (n : ℕ) (u) := ∑ p ∈ offDiagPairs n, noiseEval sM p u
  have hσ_lb (n : ℕ) (hn : 2 ≤ n) : 0 < (n : ℝ) * ((n : ℝ) - 1) / 2 * b ∧
      (n : ℝ) * ((n : ℝ) - 1) / 2 * b ≤ sd n ^ 2 := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨mul_pos (div_pos (mul_pos (by linarith) (by linarith)) two_pos) hb, ?_⟩
    rw [show sd n ^ 2 = Var[sumSq X n; P] from Real.sq_sqrt (variance_nonneg _ _),
      variance_sum_sq_of_jointArrayAsympVar_eq_zero hexch hd hX_meas hX_Lp hτ n]
    linarith [mul_nonneg (Nat.cast_nonneg n) (variance_nonneg (X (0, 0)) P)]
  let N := Nat.ceil (36 * a / (ε * b)) + 2; let CM := 16 * 4 ^ 8 * B ^ 4 / b ^ 2
  let K := max 1 (81 * CM / ε); refine ⟨K, (zero_lt_one.trans_le (le_max_left _ _)).le, N,
    fun n hn ↦ ?_⟩; have hn2 : 2 ≤ n := le_trans (Nat.le_add_left 2 _) hn
  obtain ⟨hσ_pos, hσ_ge⟩ := hσ_lb n hn2; have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hA_bd : ∫ u, (D n u / sd n) ^ 2 ∂noiseMu ≤ ε / 18 := by
    have hle : ((Nat.ceil (36 * a / (ε * b)) + 1 : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (by omega : Nat.ceil (36 * a / (ε * b)) + 1 ≤ n)
    push_cast at hle; have hceil : 36 * a / (ε * b) ≤ (n : ℝ) - 1 :=
      (Nat.le_ceil _).trans (by linarith)
    rw [div_le_iff₀ (mul_pos hε hb)] at hceil
    simp_rw [div_pow]; rw [integral_div, hD_sq n, div_le_iff₀ (hσ_pos.trans_le hσ_ge)]
    exact (by nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n] :
      (n : ℝ) * a ≤ (ε / 18) * ((n : ℝ) * ((n : ℝ) - 1) / 2 * b)).trans
      (mul_le_mul_of_nonneg_left hσ_ge (by positivity))
  have hB_bd : ∫ u, ((U n u - UM n u) / sd n) ^ 2 ∂noiseMu ≤ ε / 18 := by
    let rM : I × I × I → ℝ := fun p ↦ s p - sM p
    have hcard_off : ((offDiagPairs n).card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have h := sum_sq_eq_diag_add_offDiagPairs (fun _ ↦ (1 : ℝ)) n
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h; linarith
    have h_orth : ∫ u, (U n u - UM n u) ^ 2 ∂noiseMu =
        ((n : ℝ) * ((n : ℝ) - 1) / 2) * ∫ p, rM p ^ 2 ∂vol3 := by
      rw [show (fun u ↦ (U n u - UM n u) ^ 2) = fun u ↦ (∑ p ∈ offDiagPairs n,
          noiseEval rM p u) ^ 2 from by
          ext u; dsimp only [U, UM, noiseEval, rM]; rw [← Finset.sum_sub_distrib],
        noise_orthogonality_sq (by simpa only [Pi.sub_def] using hs_meas.sub hsM_meas) hrM_mem
          (fun x y z ↦ by rw [hsM_symm x y z]; dsimp [s]; ring) hrM_zero n, hcard_off]
    simp_rw [div_pow]; rw [integral_div, h_orth, div_le_iff₀ (hσ_pos.trans_le hσ_ge)]
    exact (mul_le_mul_of_nonneg_left hrM_le (by nlinarith)).trans <| by
      linarith [mul_le_mul_of_nonneg_left hσ_ge (by positivity : 0 ≤ ε / 18)]
  have hC_bd : ∫ u, (UM n u / sd n) ^ 4 ∂noiseMu ≤ CM := by
    have h4 : (n : ℝ) ^ 4 * b ^ 2 / 16 ≤ sd n ^ 4 := by
      have hsq := pow_le_pow_left₀ (by positivity) ((show (n : ℝ) ^ 2 * b / 4 ≤ (n : ℝ) *
        ((n : ℝ) - 1) / 2 * b from by nlinarith [sq_nonneg (n : ℝ)]).trans hσ_ge) 2
      linarith [show ((n : ℝ) ^ 2 * b / 4) ^ 2 = (n : ℝ) ^ 4 * b ^ 2 / 16 by ring,
        show (sd n ^ 2) ^ 2 = sd n ^ 4 by ring]
    simp_rw [div_pow]; rw [integral_div]
    exact (div_le_div₀ (by positivity) (integral_pow_four_offDiag_le hsM_meas hB_nn hsM_bdd
      hsM_symm hsM_zero n) (by positivity) h4).trans_eq (by dsimp [CM]; field_simp
        [(by positivity : (n : ℝ) ≠ 0), hb.ne'])
  have hAn_mem : MemLp (fun u ↦ D n u / sd n) 2 noiseMu := by
    simpa only [div_eq_inv_mul] using (hD_mem n).const_mul (sd n)⁻¹
  have hUM_meas : Measurable (UM n) := Finset.measurable_sum _ fun p _ ↦ hsM_meas.comp (by fun_prop)
  have hCn_bdd (u) : |UM n u / sd n| ≤ |(sd n)⁻¹| * ((offDiagPairs n).card * B) := by
    dsimp only [UM]; rw [div_eq_inv_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun _ _ ↦ hsM_bdd _).trans_eq (by simp [nsmul_eq_mul]))) (abs_nonneg _)
  have hBn_mem : MemLp (fun u ↦ (U n u - UM n u) / sd n) 2 noiseMu := by
    rw [show (fun u ↦ (U n u - UM n u) / sd n) = fun u ↦ H_Y n u - D n u / sd n -
      UM n u / sd n from by ext u; rw [hHY_split n u]; ring]
    exact ((hHY_mem n).sub hAn_mem).sub (memLp_two_of_abs_le (hUM_meas.div_const _) _ hCn_bdd)
  exact setIntegral_sq_three_split_le (hHY_mem n) hAn_mem hBn_mem (hUM_meas.div_const _)
    (zero_lt_one.trans_le (le_max_left _ _)) hε (fun u ↦ by rw [hHY_split n u]; ring) hCn_bdd
    hA_bd hB_bd hC_bd (le_max_right _ _)

end OffDiagonalRegime

/-! ### 4. Main Uniform Integrability and Joint-Limit CLT Theorems -/
section MainTheorems

/-- **Uniform integrability across all variance regimes**: for any square-integrable jointly
exchangeable, jointly dissociated real array `X`, the squared standardized square sums
`((S n - E[S n]) / √Var[S n; P]) ^ 2` are uniformly integrable on `P`. -/
theorem isUnifIntegrable_sq_std_sum_sq_dissociated {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ × ℕ → Ω → ℝ}
    (hexch : JointlyExchangeable P X) (hd : JointlyDissociated P X)
    (hX_meas : ∀ p, Measurable (X p)) (hX_Lp : ∀ p, MemLp (X p) 2 P) :
    IsUnifIntegrable (fun n ω ↦ (((∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω) -
      ∫ ω', (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω') ∂P) / Real.sqrt Var[fun ω ↦
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω; P]) ^ 2) (fun _ ↦ P) := by
  rcases eq_or_lt_of_le (jointArrayAsympVar_nonneg hexch hd hX_meas hX_Lp) with hτ0 | hτ_pos
  · rcases eq_or_lt_of_le (variance_nonneg (fun ω ↦ X (0, 1) ω + X (1, 0) ω) P) with hb0 | hb_pos
    · exact isUnifIntegrable_sq_std_sum_sq_of_deg_diag hexch hd hX_meas hX_Lp hτ0.symm hb0.symm
    · exact isUnifIntegrable_sq_std_sum_sq_of_deg_offDiag hexch hd hX_meas hX_Lp hτ0.symm hb_pos
  · refine isUnifIntegrable_sq_of_tendstoInDistribution_gaussianReal
      (fun n ↦ memLp_std_sum_sq hX_Lp n) ?_
      (tendstoInDistribution_sum_sq_div_sqrt_variance hexch hd hX_meas hX_Lp hτ_pos)
    filter_upwards [eventually_pos_variance_sum_sq_of_jointArrayAsympVar_pos
      hexch hd hX_meas hX_Lp hτ_pos] with n hv
    exact integral_sq_std_eq_one_of_pos (memLp_sum_sq hX_Lp n) hv

/-- **Joint-limit central limit theorem for i.i.d. copies of dissociated-array sums**: for a
square-integrable jointly exchangeable, jointly dissociated real array `X` with eventually positive
square-sum variance `Var[S n; P] > 0`, and any family `L n` of i.i.d. copies of `S n`, the
standardized double sums converge in distribution to `gaussianReal 0 1` along `atTop ×ˢ atTop`. -/
theorem tendstoInDistribution_prod_iid_sum_of_dissociated_array
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ × ℕ → Ω → ℝ} (hexch : JointlyExchangeable P X) (hd : JointlyDissociated P X)
    (hX_meas : ∀ p, Measurable (X p)) (hX_Lp : ∀ p, MemLp (X p) 2 P)
    (hv_pos : ∀ᶠ n in atTop,
      0 < Var[fun ω ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω; P])
    {L : ℕ → ℕ → Ω' → ℝ} (hL_indep : ∀ n, iIndepFun (L n) P')
    (hL_ident : ∀ n k, IdentDistrib (L n k)
      (fun ω ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω) P' P) :
    TendstoInDistribution (fun (p : ℕ × ℕ) ω ↦ ((∑ k ∈ Finset.range p.2, L p.1 k ω) -
      (p.2 : ℝ) * ∫ ω', (∑ i ∈ Finset.range p.1, ∑ j ∈ Finset.range p.1, X (i, j) ω') ∂P) /
      (Real.sqrt (p.2 : ℝ) * Real.sqrt Var[fun ω ↦ ∑ i ∈ Finset.range p.1,
        ∑ j ∈ Finset.range p.1, X (i, j) ω; P]))
      (atTop ×ˢ atTop) (id : ℝ → ℝ) (fun _ ↦ P') (gaussianReal 0 1) := by
  let μS (n : ℕ) := ∫ ω', sumSq X n ω' ∂P; let vS (n : ℕ) := Var[sumSq X n; P]
  let Y (p : ℕ × ℕ) (ω : Ω') := ((∑ k ∈ Finset.range p.2, L p.1 k ω) - (p.2 : ℝ) * μS p.1) /
    (Real.sqrt (p.2 : ℝ) * Real.sqrt (vS p.1))
  have hY_aem (p : ℕ × ℕ) : AEMeasurable (Y p) P' := ((Finset.aemeasurable_fun_sum _ fun k _ ↦
    (hL_ident p.1 k).aemeasurable_fst).sub_const _).div_const _
  rw [tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub one_ne_zero hY_aem
    (HasLaw.id (μ := gaussianReal 0 1)), tendsto_iff_seq_tendsto]
  intro u hu; let n (r : ℕ) := (u r).1; let m (r : ℕ) := (u r).2
  have hn := tendsto_fst.comp hu; have hm := tendsto_snd.comp hu
  let fS (r : ℕ) (y : ℝ) := (y - μS (n r)) / (Real.sqrt (m r) * Real.sqrt (vS (n r)))
  let W (r k : ℕ) (ω : Ω') := fS r (L (n r) k ω)
  have hW_mem (r k : ℕ) : MemLp (W r k) 2 P' := by
    rw [show W r k = fun ω ↦ (Real.sqrt (m r) * Real.sqrt (vS (n r)))⁻¹ *
      (L (n r) k ω - μS (n r)) from by ext; dsimp only [W, fS]; ring]
    exact (((hL_ident (n r) k).memLp_iff.mpr (memLp_sum_sq hX_Lp (n r))).sub
      (memLp_const _)).const_mul _
  have hW_lind : IsLindebergArray W m (fun _ ↦ P') := by
    rw [isLindebergArray_iff]; refine ⟨fun r k _ ↦ hW_mem r k, fun ε hε ↦
      Metric.tendsto_nhds.mpr fun η hη ↦ ?_⟩
    obtain ⟨K, _, hK_bd⟩ := (isUnifIntegrable_iff.mp (isUnifIntegrable_sq_std_sum_sq_dissociated
      hexch hd hX_meas hX_Lp)).2 (η / 2) (half_pos hη)
    let HS (n' : ℕ) (ω : Ω) := (sumSq X n' ω - μS n') / Real.sqrt (vS n')
    have hm_r := Tendsto.const_mul_atTop (sq_pos_of_pos hε) (tendsto_natCast_atTop_atTop.comp hm)
    filter_upwards [hm.eventually (eventually_ge_atTop 1), hn.eventually hv_pos,
      hm_r.eventually (eventually_ge_atTop K)] with r hmr hvr hKm
    have hm_pos : (0 : ℝ) < m r := Nat.cast_pos.mpr hmr
    have hterm (k : ℕ) : ∫ ω in {ω | ε < |W r k ω|}, W r k ω ^ 2 ∂P' = (m r : ℝ)⁻¹ *
        ∫ ω in {ω | ε ^ 2 * (m r : ℝ) < |HS (n r) ω ^ 2|}, |HS (n r) ω ^ 2| ∂P := by
      have hid : IdentDistrib (W r k) (fun ω ↦ HS (n r) ω / Real.sqrt (m r)) P' P := by
        have hc := (hL_ident (n r) k).comp (u := fS r) (by fun_prop)
        rwa [show (fun ω ↦ HS (n r) ω / Real.sqrt (m r)) = fS r ∘ sumSq X (n r) from by
          ext ω; dsimp only [Function.comp_apply, HS, fS]; ring]
      have hset : {ω | ε < |HS (n r) ω / Real.sqrt (m r)|} =
          {ω | ε ^ 2 * (m r : ℝ) < |HS (n r) ω ^ 2|} := by
        ext ω; simp only [Set.mem_ofPred_eq, abs_div, abs_of_pos (Real.sqrt_pos.mpr hm_pos),
          lt_div_iff₀ (Real.sqrt_pos.mpr hm_pos), abs_of_nonneg (sq_nonneg (HS (n r) ω))]
        rw [← sq_lt_sq₀ (by positivity) (abs_nonneg _), mul_pow, Real.sq_sqrt hm_pos.le, sq_abs]
      rw [setIntegral_indicator_identDistrib hid (continuous_pow 2).measurable, hset,
        show (fun ω ↦ (HS (n r) ω / Real.sqrt (m r)) ^ 2) = fun ω ↦ (m r : ℝ)⁻¹ •
          |HS (n r) ω ^ 2| from by ext ω; rw [div_pow, Real.sq_sqrt hm_pos.le,
            abs_of_nonneg (sq_nonneg _), smul_eq_mul]; ring, integral_smul, smul_eq_mul]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
      sq_nonneg _), show ∑ k ∈ Finset.range (m r), ∫ ω in {ω | ε < |W r k ω|}, W r k ω ^ 2 ∂P' =
        ∫ ω in {ω | ε ^ 2 * (m r : ℝ) < |HS (n r) ω ^ 2|}, |HS (n r) ω ^ 2| ∂P by
      simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hm_pos.ne', one_mul]]
    exact ((setIntegral_mono_set (memLp_std_sum_sq hX_Lp (n r)).integrable_sq.abs.integrableOn
      (.of_forall fun _ ↦ abs_nonneg _) (.of_forall fun _ (hω : _ < _) ↦ hKm.trans_lt hω)).trans
      (hK_bd (n r))).trans_lt (half_lt_self hη)
  have hW_var : Tendsto (fun r ↦ ∑ k ∈ Finset.range (m r), ∫ ω, W r k ω ^ 2 ∂P')
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := tendsto_const_nhds.congr' <| by
    filter_upwards [hm.eventually (eventually_ge_atTop 1), hn.eventually hv_pos] with r hmr hvr
    have hm_pos : (0 : ℝ) < m r := Nat.cast_pos.mpr hmr
    have hterm (k : ℕ) : ∫ ω, W r k ω ^ 2 ∂P' = (m r : ℝ)⁻¹ := by
      have hid := (hL_ident (n r) k).comp (u := fun y : ℝ ↦ fS r y ^ 2) (by fun_prop)
      change ∫ ω, ((fun y : ℝ ↦ fS r y ^ 2) ∘ L (n r) k) ω ∂P' = (m r : ℝ)⁻¹
      rw [hid.integral_eq, show (fun ω ↦ ((fun y : ℝ ↦ fS r y ^ 2) ∘ sumSq X (n r)) ω) = fun ω ↦
          (m r : ℝ)⁻¹ * ((sumSq X (n r) ω - μS (n r)) / Real.sqrt (vS (n r))) ^ 2 from by
        ext ω; dsimp only [Function.comp_apply, fS]; rw [div_pow, mul_pow,
          Real.sq_sqrt hm_pos.le]; ring, integral_const_mul, integral_sq_std_eq_one_of_pos
          (memLp_sum_sq hX_Lp (n r)) hvr, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne',
      NNReal.coe_one]
  have hclt := hW_lind.tendstoInDistribution_sum (fun r ↦ ((hL_indep (n r)).restrict
      (Finset.range (m r))).comp (fun _ ↦ fS r) fun _ ↦ by fun_prop) (fun r k _ ↦ by
      dsimp only [W, fS]; rw [integral_div, integral_sub ((hL_ident (n r) k).integrable_iff.mpr
        ((memLp_sum_sq hX_Lp (n r)).integrable one_le_two)) (integrable_const _),
        (hL_ident (n r) k).integral_eq, integral_const, probReal_univ, smul_eq_mul, one_mul,
        sub_self, zero_div]) hW_var (HasLaw.id (μ := gaussianReal 0 1))
  rw [show (fun r ω ↦ ∑ k ∈ Finset.range (m r), W r k ω) = fun r ↦ Y (u r) from by
    ext r ω; dsimp only [W, fS, Y]; rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]] at hclt
  exact (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub one_ne_zero
    (fun r ↦ hY_aem (u r)) (HasLaw.id (μ := gaussianReal 0 1))).mp hclt

end MainTheorems
end ProbabilityTheory
