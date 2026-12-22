module

public import PaperLib.Probability.StochasticProcess.Modification
public import Mathlib.Topology.MetricSpace.Holder

import TauCeti.Topology.MetricSpace.Holder

/-!
# Kolmogorov's Continuity Theorem on Arbitrary Bounded Subsets of `ℝ`

This module proves Kolmogorov's continuity theorem on arbitrary bounded subsets `T : Set ℝ`
(`Bornology.IsBounded T`, possibly non-closed, disconnected, or empty, for any `0 < p`), producing a
modification `Y : T → Ω → E` with Borel measurable coordinates and everywhere continuous, globally
`γ`-Hölder paths for all `(γ : ℝ) < (q - 1) / p`, together with measurable `HolderWith`-preserving
closure extensions across `T ⊆ S ⊆ closure T` and non-vacuity / unboundedness sharpness witnesses.

## Main declarations
* `HolderWith.existsUnique_extend_of_subset_closure`,
  `exists_seq_tendsto_inclusion_of_subset_closure`,
  `ProbabilityTheory.exists_measurable_holderWith_extend_of_denseRange`,
  `ProbabilityTheory.exists_measurable_holderWith_extend_of_subset_closure`.
* `ProbabilityTheory.IsAEKolmogorovProcess.exists_measurable_holderModification_of_isBounded`,
  `ProbabilityTheory.IsKolmogorovProcess.exists_measurable_holderModification_of_isBounded`,
  `ProbabilityTheory.exists_holderModification_of_isBounded_lintegral`,
  `ProbabilityTheory.exists_holderModification_of_isBounded_integral`,
  `ProbabilityTheory.exists_holderModification_closure_of_isBounded_integral`.
* `ProbabilityTheory.exists_holderModification_of_not_isClosed_isBounded`,
  `ProbabilityTheory.not_holderWith_sq_univ`,
  `ProbabilityTheory.exists_isKolmogorovProcess_univ_not_exists_holderModification`.

## References

* Balázs Bárány, Michał Rams, *Smoothness of random self-similar measures on the line and the
  existence of interior points*, arXiv:2412.06008 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Real Topology

section HolderExtension
private lemma isometry_inclusion {α : Type*} [PseudoEMetricSpace α] {T S : Set α} (hTS : T ⊆ S) :
    Isometry (Set.inclusion hTS) := fun _ _ ↦ rfl

private lemma denseRange_inclusion_of_subset_closure {α : Type*} [PseudoMetricSpace α]
    {T S : Set α} (hTS : T ⊆ S) (hS : S ⊆ closure T) : DenseRange (Set.inclusion hTS) := by
  intro x; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨y, hyT, hxy⟩ := Metric.mem_closure_iff.mp (hS x.property) ε hε
  exact ⟨⟨y, hTS hyT⟩, ⟨⟨y, hyT⟩, rfl⟩, hxy⟩

/-- **Unique continuous and Hölder-preserving extension across `T ⊆ S ⊆ closure T`**: any
`f : T → E` into a complete metric space `E` satisfying `HolderWith K γ f` with `0 < (γ : ℝ)`
extends uniquely to a continuous map `g : S → E` along `Set.inclusion hTS`, with `HolderWith K γ g`.
-/
theorem HolderWith.existsUnique_extend_of_subset_closure
    {α E : Type*} [PseudoMetricSpace α] [MetricSpace E] [CompleteSpace E] {T S : Set α}
    (hTS : T ⊆ S) (hS : S ⊆ closure T) {K γ : ℝ≥0} {f : T → E} (hf : HolderWith K γ f)
    (hγ : 0 < (γ : ℝ)) :
    ∃ g : S → E, Continuous g ∧ (∀ t : T, g ⟨t.val, hTS t.property⟩ = f t) ∧ HolderWith K γ g ∧
      ∀ g' : S → E, Continuous g' → (∀ t : T, g' ⟨t.val, hTS t.property⟩ = f t) → g' = g := by
  have hi : IsUniformInducing (Set.inclusion hTS) := (isometry_inclusion hTS).isUniformInducing
  have hd : DenseRange (Set.inclusion hTS) := denseRange_inclusion_of_subset_closure hTS hS
  have hu : UniformContinuous f := hf.uniformContinuous (NNReal.coe_pos.mp hγ)
  let g : S → E := (hi.isDenseInducing hd).extend f
  have hg_cont : Continuous g := (uniformContinuous_uniformly_extend hi hd hu).continuous
  have hg_ext : ∀ t : T, g ⟨t.val, hTS t.property⟩ = f t := uniformly_extend_of_ind hi hd hu
  have hg_hold : HolderWith K γ g := fun x y ↦ by
    let F : Set (S × S) :=
      {q : S × S | edist (g q.1) (g q.2) ≤ (K : ℝ≥0∞) * edist q.1 q.2 ^ (γ : ℝ)}
    have hclosed : IsClosed F := isClosed_le (hg_cont.fst'.edist hg_cont.snd')
      ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        (ENNReal.continuous_rpow_const.comp continuous_edist))
    have hsub : range (Prod.map (Set.inclusion hTS) (Set.inclusion hTS)) ⊆ F := by
      rintro _ ⟨⟨t₁, t₂⟩, rfl⟩
      change edist (g ⟨t₁.val, hTS t₁.property⟩) (g ⟨t₂.val, hTS t₂.property⟩) ≤
        (K : ℝ≥0∞) * edist (⟨t₁.val, hTS t₁.property⟩ : S) ⟨t₂.val, hTS t₂.property⟩ ^ (γ : ℝ)
      rw [hg_ext t₁, hg_ext t₂]; exact hf t₁ t₂
    exact hclosed.closure_subset_iff.mpr hsub ((hd.prodMap hd).closure_eq.symm ▸ mem_univ (x, y))
  exact ⟨g, hg_cont, hg_ext, hg_hold, fun g' hg'_cont hg'_ext ↦
    hd.equalizer hg'_cont hg_cont (funext fun t ↦ (hg'_ext t).trans (hg_ext t).symm)⟩

/-- **Sequential index approximation across `T ⊆ S ⊆ closure T`**: if `d : ℕ → T` has dense range
in `T` and `S ⊆ closure T`, there exists `k : S → ℕ → ℕ` with `d (k x n) → x` in `S` for all `x`. -/
theorem exists_seq_tendsto_inclusion_of_subset_closure {α : Type*} [PseudoMetricSpace α]
    {T S : Set α} (hTS : T ⊆ S) (hS : S ⊆ closure T) {d : ℕ → T} (hd : DenseRange d) :
    ∃ k : S → ℕ → ℕ, ∀ x : S,
      Tendsto (fun n : ℕ ↦ (⟨(d (k x n)).val, hTS (d (k x n)).property⟩ : S)) atTop (𝓝 x) := by
  classical
  let dS : ℕ → S := fun i ↦ ⟨(d i).val, hTS (d i).property⟩
  have hdS : DenseRange dS :=
    (denseRange_inclusion_of_subset_closure hTS hS).comp hd (isometry_inclusion hTS).continuous
  have hex (x : S) (n : ℕ) : ∃ i : ℕ, dist (dS i) x < ((n : ℝ) + 1)⁻¹ := by
    obtain ⟨_, ⟨i, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp (hdS x) ((n : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨i, dist_comm x (dS i) ▸ hy⟩
  refine ⟨fun x n ↦ Nat.find (hex x n), fun x ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hinv).2 ε hε)
  exact ⟨N, fun n hn ↦ (Nat.find_spec (hex x n)).trans (hN n hn)⟩
end HolderExtension
namespace ProbabilityTheory
section MeasurableHolderExtension
/-- **Measurable and Hölder-preserving extension from a dense sequence across `T ⊆ S ⊆ closure T`**:
if `d : ℕ → T` has dense range in `T`, each `Y (d i)` is Borel measurable into a complete Borel
metric space `E`, and each path `Y · ω` is `γ`-Hölder for some `γ > 0`, then `Y` extends uniquely
to `Y_ext : S → Ω → E` with continuous paths preserving all positive-exponent `HolderWith` bounds
and satisfying `Measurable (Y_ext x)` for every `x : S`. -/
theorem exists_measurable_holderWith_extend_of_denseRange
    {α Ω E : Type*} [PseudoMetricSpace α] {mΩ : MeasurableSpace Ω}
    [MetricSpace E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {T S : Set α} (hTS : T ⊆ S) (hS : S ⊆ closure T) {d : ℕ → T} (hd : DenseRange d)
    {Y : T → Ω → E} (hmeas : ∀ i : ℕ, Measurable (Y (d i)))
    (hhold : ∀ ω : Ω, ∃ γ : ℝ≥0, 0 < (γ : ℝ) ∧ ∃ K : ℝ≥0, HolderWith K γ (fun t : T ↦ Y t ω)) :
    ∃ Y_ext : S → Ω → E, (∀ x : S, Measurable (Y_ext x)) ∧
      (∀ (t : T) (ω : Ω), Y_ext ⟨t.val, hTS t.property⟩ ω = Y t ω) ∧
      (∀ ω : Ω, Continuous (fun x : S ↦ Y_ext x ω)) ∧
      (∀ (ω : Ω) (K γ : ℝ≥0), 0 < (γ : ℝ) → HolderWith K γ (fun t : T ↦ Y t ω) →
        HolderWith K γ (fun x : S ↦ Y_ext x ω)) ∧
      ∀ Z : S → Ω → E, (∀ ω : Ω, Continuous (fun x : S ↦ Z x ω)) →
        (∀ (t : T) (ω : Ω), Z ⟨t.val, hTS t.property⟩ ω = Y t ω) → Z = Y_ext := by
  classical
  have hex_ω (ω : Ω) : ∃ g : S → E, Continuous g ∧ (∀ t : T, g ⟨t.val, hTS t.property⟩ = Y t ω) ∧
      ∀ g' : S → E, Continuous g' → (∀ t : T, g' ⟨t.val, hTS t.property⟩ = Y t ω) → g' = g :=
    let ⟨_, hγ, _, hK⟩ := hhold ω
    let ⟨g, hg_c, hg_e, _, hg_u⟩ := hK.existsUnique_extend_of_subset_closure hTS hS hγ
    ⟨g, hg_c, hg_e, hg_u⟩
  choose g hg_cont hg_ext hg_uniq using hex_ω
  obtain ⟨k, hk⟩ := exists_seq_tendsto_inclusion_of_subset_closure hTS hS hd
  let Y_ext : S → Ω → E := fun x ω ↦ g ω x
  have hY_meas (x : S) : Measurable (Y_ext x) :=
    measurable_of_tendsto_metrizable (f := fun n ω ↦ Y (d (k x n)) ω) (fun n ↦ hmeas (k x n))
      (tendsto_pi_nhds.mpr fun ω ↦
        (((hg_cont ω).tendsto x).comp (hk x)).congr fun n ↦ hg_ext ω (d (k x n)))
  have hY_hold (ω : Ω) (K γ : ℝ≥0) (hγ : 0 < (γ : ℝ)) (hf : HolderWith K γ (fun t : T ↦ Y t ω)) :
      HolderWith K γ (fun x : S ↦ Y_ext x ω) := by
    obtain ⟨g', hg'_c, hg'_e, hg'_h, _⟩ := hf.existsUnique_extend_of_subset_closure hTS hS hγ
    change HolderWith K γ (g ω); rwa [← hg_uniq ω g' hg'_c hg'_e]
  refine ⟨Y_ext, hY_meas, fun t ω ↦ hg_ext ω t, hg_cont, hY_hold, fun Z hZc hZe ↦ ?_⟩
  ext x ω; exact congr_fun (hg_uniq ω (fun y ↦ Z y ω) (hZc ω) (fun t ↦ hZe t ω)) x

/-- **Measurable and Hölder-preserving extension across `T ⊆ S ⊆ closure T` on second-countable
domains**: when `α` is second-countable and `∀ t : T, Measurable (Y t)`, `Y` extends uniquely to
`Y_ext : S → Ω → E` with measurable coordinates and continuous `HolderWith`-preserving paths. -/
theorem exists_measurable_holderWith_extend_of_subset_closure
    {α Ω E : Type*} [PseudoMetricSpace α] [SecondCountableTopology α] {mΩ : MeasurableSpace Ω}
    [MetricSpace E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {T S : Set α} (hTS : T ⊆ S) (hS : S ⊆ closure T) {Y : T → Ω → E}
    (hmeas : ∀ t : T, Measurable (Y t))
    (hhold : ∀ ω : Ω, ∃ γ : ℝ≥0, 0 < (γ : ℝ) ∧ ∃ K : ℝ≥0, HolderWith K γ (fun t : T ↦ Y t ω)) :
    ∃ Y_ext : S → Ω → E, (∀ x : S, Measurable (Y_ext x)) ∧
      (∀ (t : T) (ω : Ω), Y_ext ⟨t.val, hTS t.property⟩ ω = Y t ω) ∧
      (∀ ω : Ω, Continuous (fun x : S ↦ Y_ext x ω)) ∧
      (∀ (ω : Ω) (K γ : ℝ≥0), 0 < (γ : ℝ) → HolderWith K γ (fun t : T ↦ Y t ω) →
        HolderWith K γ (fun x : S ↦ Y_ext x ω)) ∧
      ∀ Z : S → Ω → E, (∀ ω : Ω, Continuous (fun x : S ↦ Z x ω)) →
        (∀ (t : T) (ω : Ω), Z ⟨t.val, hTS t.property⟩ ω = Y t ω) → Z = Y_ext := by
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · have : IsEmpty S := ⟨fun x ↦ by simpa [closure_empty] using hS x.property⟩
    exact ⟨fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x, fun t ↦ t.property.elim,
      fun _ ↦ continuous_of_discreteTopology, fun _ _ _ _ _ ↦ HolderWith.of_isEmpty,
      fun _ _ _ ↦ funext fun x ↦ isEmptyElim x⟩
  · have : Nonempty T := hTne.to_subtype
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq T
    exact exists_measurable_holderWith_extend_of_denseRange hTS hS hd (fun i ↦ hmeas (d i)) hhold

end MeasurableHolderExtension

section BoundedSubsetChaining

private noncomputable def subsetSeqExp (p q : ℝ) (j : ℕ) : ℝ≥0 :=
  (((j : ℝ) + 1) / ((j : ℝ) + 2) * ((q - 1) / p)).toNNReal

private lemma subsetSeqExp_pos {p q : ℝ} (hp : 0 < p) (hq : 1 < q) (j : ℕ) :
    0 < subsetSeqExp p q j :=
  have : 0 < q - 1 := sub_pos.mpr hq; Real.toNNReal_pos.mpr (by positivity)

private lemma coe_subsetSeqExp_lt {p q : ℝ} (hp : 0 < p) (hq : 1 < q) (j : ℕ) :
    (subsetSeqExp p q j : ℝ) < (q - 1) / p := by
  have hqp : 0 < (q - 1) / p := div_pos (sub_pos.mpr hq) hp
  rw [subsetSeqExp, Real.coe_toNNReal _ (by positivity)]
  exact mul_lt_of_lt_one_left hqp ((div_lt_one (by positivity)).mpr (by linarith))

private lemma exists_le_subsetSeqExp {p q : ℝ} (hp : 0 < p) (hq : 1 < q)
    {γ : ℝ≥0} (hγ : (γ : ℝ) < (q - 1) / p) : ∃ j : ℕ, γ ≤ subsetSeqExp p q j := by
  have htop : 0 < (q - 1) / p := div_pos (sub_pos.mpr hq) hp
  have hgap : 0 < (q - 1) / p - (γ : ℝ) := sub_pos.mpr hγ
  obtain ⟨j, hj⟩ := exists_nat_gt (((q - 1) / p) / ((q - 1) / p - (γ : ℝ)))
  refine ⟨j, ?_⟩
  rw [← NNReal.coe_le_coe, subsetSeqExp, Real.coe_toNNReal _ (by positivity),
    ← mul_div_right_comm, le_div_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 2)]
  nlinarith [(div_lt_iff₀ hgap).mp hj, γ.coe_nonneg]

private lemma exists_edist_le_of_isBounded {S : Set ℝ} (hS : Bornology.IsBounded S) :
    ∃ D : ℝ≥0, ∀ x y : S, edist x y ≤ D := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : ℝ)
  refine ⟨(2 * max 0 R).toNNReal, fun x y ↦ ?_⟩
  have hx : |(x : ℝ)| ≤ max 0 R :=
    (by simpa using Metric.mem_closedBall.mp (hR x.property) : |(x : ℝ)| ≤
      R).trans (le_max_right 0 R)
  have hy : |(y : ℝ)| ≤ max 0 R :=
    (by simpa using Metric.mem_closedBall.mp (hR y.property) : |(y : ℝ)| ≤
      R).trans (le_max_right 0 R)
  have hd : dist x y ≤ ((2 * max 0 R).toNNReal : ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity), Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith [(abs_le.mp hx).1, (abs_le.mp hy).2],
      by linarith [(abs_le.mp hx).2, (abs_le.mp hy).1]⟩
  simpa only [edist_dist, ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hd

private lemma exists_scale_of_lt_one {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ m : ℕ, (2⁻¹ : ℝ) ^ (m + 1) ≤ δ ∧ δ < (2⁻¹ : ℝ) ^ m := by
  classical
  have hex : ∃ N : ℕ, (2⁻¹ : ℝ) ^ N ≤ δ :=
    let ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ₀ (by norm_num : (2⁻¹ : ℝ) < 1); ⟨N, hN.le⟩
  let N := Nat.find hex; have hN_le : (2⁻¹ : ℝ) ^ N ≤ δ := Nat.find_spec hex
  have hN_pos : 0 < N := by by_contra h0; rw [show N = 0 by omega, pow_zero] at hN_le; linarith
  exact ⟨N - 1, Nat.sub_add_cancel hN_pos ▸ hN_le,
    lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hN_pos zero_lt_one))⟩

private lemma floor_mul_two_pow_succ_dichotomy {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    ⌊u * (2 : ℝ) ^ (n + 1)⌋₊ = 2 * ⌊u * (2 : ℝ) ^ n⌋₊ ∨
      ⌊u * (2 : ℝ) ^ (n + 1)⌋₊ = 2 * ⌊u * (2 : ℝ) ^ n⌋₊ + 1 := by
  let k := ⌊u * (2 : ℝ) ^ n⌋₊
  have h2n : 0 ≤ (2 : ℝ) ^ n := pow_nonneg zero_le_two n
  have h2n1 : 0 ≤ (2 : ℝ) ^ (n + 1) := pow_nonneg zero_le_two (n + 1)
  have hlo : ((2 * k : ℕ) : ℝ) ≤ u * (2 : ℝ) ^ (n + 1) := by
    rw [pow_succ]; push_cast; linarith [Nat.floor_le (mul_nonneg hu h2n)]
  have hhi : u * (2 : ℝ) ^ (n + 1) < ((2 * k + 2 : ℕ) : ℝ) := by
    rw [pow_succ]; push_cast; linarith [Nat.lt_floor_add_one (u * (2 : ℝ) ^ n)]
  have := (Nat.le_floor_iff (mul_nonneg hu h2n1)).mpr hlo
  have := (Nat.floor_lt (mul_nonneg hu h2n1)).mpr hhi; omega

private lemma floor_mul_two_pow_close {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {m : ℕ}
    (huv : |u - v| < (2⁻¹ : ℝ) ^ m) :
    ⌊u * (2 : ℝ) ^ m⌋₊ = ⌊v * (2 : ℝ) ^ m⌋₊ ∨
      ⌊v * (2 : ℝ) ^ m⌋₊ = ⌊u * (2 : ℝ) ^ m⌋₊ + 1 ∨
      ⌊u * (2 : ℝ) ^ m⌋₊ = ⌊v * (2 : ℝ) ^ m⌋₊ + 1 := by
  have h2m : 0 < (2 : ℝ) ^ m := pow_pos zero_lt_two m
  have hdiff : |u * (2 : ℝ) ^ m - v * (2 : ℝ) ^ m| < 1 := by
    rw [← sub_mul, abs_mul, abs_of_pos h2m]
    exact (mul_lt_mul_of_pos_right huv h2m).trans_eq
      (by rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow])
  have h1 : v * (2 : ℝ) ^ m < ((⌊u * (2 : ℝ) ^ m⌋₊ + 2 : ℕ) : ℝ) := by
    push_cast; linarith [(abs_sub_lt_iff.mp hdiff).2, Nat.lt_floor_add_one (u * (2 : ℝ) ^ m)]
  have h2 : u * (2 : ℝ) ^ m < ((⌊v * (2 : ℝ) ^ m⌋₊ + 2 : ℕ) : ℝ) := by
    push_cast; linarith [(abs_sub_lt_iff.mp hdiff).1, Nat.lt_floor_add_one (v * (2 : ℝ) ^ m)]
  have := (Nat.floor_lt (mul_nonneg hv h2m.le)).mpr h1
  have := (Nat.floor_lt (mul_nonneg hu h2m.le)).mpr h2; omega

private lemma summable_two_inv_rpow {β : ℝ} (hβ : 0 < β) (C : ℝ) :
    Summable (fun n : ℕ ↦ C * (2⁻¹ : ℝ) ^ ((n : ℝ) * β)) := by
  have hlt1 : (2⁻¹ : ℝ) ^ β < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  refine ((summable_geometric_of_lt_one (by positivity) hlt1).mul_left C).congr fun n ↦ ?_
  rw [← Real.rpow_natCast ((2⁻¹ : ℝ) ^ β) n, ← Real.rpow_mul (by norm_num), mul_comm β]

private lemma tsum_shift_two_inv_rpow {β : ℝ} (hβ : 0 < β) (C : ℝ) (m : ℕ) :
    (∑' k : ℕ, C * (2⁻¹ : ℝ) ^ (((m + k : ℕ) : ℝ) * β)) =
      C / (1 - (2⁻¹ : ℝ) ^ β) * (2⁻¹ : ℝ) ^ ((m : ℝ) * β) := by
  have hlt1 : (2⁻¹ : ℝ) ^ β < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  have hterm (k : ℕ) : C * (2⁻¹ : ℝ) ^ (((m + k : ℕ) : ℝ) * β) =
      (C * (2⁻¹ : ℝ) ^ ((m : ℝ) * β)) * ((2⁻¹ : ℝ) ^ β) ^ k := by
    rw [← Real.rpow_natCast ((2⁻¹ : ℝ) ^ β) k, ← Real.rpow_mul (by norm_num), mul_assoc,
      ← Real.rpow_add (by norm_num)]; congr 2; push_cast; ring
  simp_rw [hterm]; rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt1]; ring

private lemma measure_dist_gt_le_of_isKolmogorovProcess
    {α Ω E : Type*} [PseudoMetricSpace α] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [PseudoMetricSpace E] {p q : ℝ} {M : ℝ≥0} {Z : α → Ω → E}
    (hZ : IsKolmogorovProcess Z P p q M) {u v : α} {B γ : ℝ} (hB : 0 < B) (n : ℕ)
    (hdist : dist u v ≤ B * (2⁻¹ : ℝ) ^ n) :
    P {ω | (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) < dist (Z u ω) (Z v ω)} ≤
      ((M : ℝ≥0∞) * ENNReal.ofReal (B ^ q)) *
        ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * (q - p * γ))) := by
  have hp : 0 < p := hZ.p_pos; have hq : 0 < q := hZ.q_pos
  have hε_pos : 0 < (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) := by positivity
  set ε : ℝ≥0∞ := ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * γ))
  have hεp_ne_zero : ε ^ p ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hε_pos) ENNReal.ofReal_ne_top).ne'
  have hεp_ne_top : ε ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  have hsub : {ω | (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) < dist (Z u ω) (Z v ω)} ⊆
      {ω | ε ^ p ≤ edist (Z u ω) (Z v ω) ^ p} := fun ω hω ↦
    ENNReal.rpow_le_rpow (edist_dist (Z u ω) (Z v ω) ▸ ENNReal.ofReal_le_ofReal hω.le) hp.le
  have hed : edist u v ^ q ≤
      ENNReal.ofReal (B ^ q) * ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * q)) := by
    have h1 := ENNReal.rpow_le_rpow (edist_dist u v ▸ ENNReal.ofReal_le_ofReal hdist) hq.le
    refine h1.trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow hB.le (by positivity),
      ← Real.rpow_natCast (2⁻¹ : ℝ) n, ← Real.rpow_mul (by norm_num),
      ENNReal.ofReal_mul (by positivity)]
  have hεp_inv : (ε ^ p)⁻¹ = ENNReal.ofReal ((2⁻¹ : ℝ) ^ (-(n : ℝ) * p * γ)) := by
    rw [ENNReal.ofReal_rpow_of_pos hε_pos, ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num),
      show -((n : ℝ) * γ * p) = -(n : ℝ) * p * γ by ring]
  have hmul : ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * q)) *
      ENNReal.ofReal ((2⁻¹ : ℝ) ^ (-(n : ℝ) * p * γ)) =
      ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * (q - p * γ))) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
      show (n : ℝ) * q + -(n : ℝ) * p * γ = (n : ℝ) * (q - p * γ) by ring]
  have hkol_u := (hZ.kolmogorovCondition u v).trans (mul_le_mul_of_nonneg_left hed bot_le)
  refine ((measure_mono hsub).trans
    (meas_ge_le_lintegral_div (hZ.measurable_edist.pow_const p).aemeasurable
      hεp_ne_zero hεp_ne_top)).trans ((ENNReal.div_le_div_right hkol_u (ε ^ p)).trans_eq ?_)
  rw [div_eq_mul_inv, hεp_inv, mul_assoc, mul_assoc, hmul, ← mul_assoc]

private noncomputable def subsetNormCoord {T : Set ℝ} (a L : ℝ) (t : T) : ℝ := ((t : ℝ) - a) / L

private def subsetOpenCell {T : Set ℝ} (a L : ℝ) (n k : ℕ) : Set T :=
  {t : T | ((k : ℝ) - 1) * (2⁻¹ : ℝ) ^ n < subsetNormCoord a L t ∧
    subsetNormCoord a L t < ((k : ℝ) + 1) * (2⁻¹ : ℝ) ^ n}

private def subsetActivePred {T : Set ℝ} (a L : ℝ) (d : ℕ → T) (n k : ℕ) : Prop :=
  k < 2 ^ n ∧ ∃ m : ℕ, d m ∈ subsetOpenCell a L n k

private noncomputable def subsetCellRep {T : Set ℝ} (a L : ℝ) (d : ℕ → T) (n k : ℕ) : T := by
  classical exact if h : ∃ m : ℕ, d m ∈ subsetOpenCell a L n k then d (Nat.find h) else d 0

private noncomputable def subsetProjCell {T : Set ℝ} (a L : ℝ) (n : ℕ) (t : T) : ℕ :=
  ⌊subsetNormCoord a L t * (2 : ℝ) ^ n⌋₊

private noncomputable def subsetProjNet {T : Set ℝ} (a L : ℝ) (d : ℕ → T) (n : ℕ) (t : T) : T :=
  subsetCellRep a L d n (subsetProjCell a L n t)

private lemma dist_eq_mul_subsetNormCoord {T : Set ℝ} {a L : ℝ} (hL : 0 < L) (s t : T) :
    dist s t = L * |subsetNormCoord a L s - subsetNormCoord a L t| := by
  rw [Subtype.dist_eq, Real.dist_eq,
    show subsetNormCoord a L s - subsetNormCoord a L t = ((s : ℝ) - (t : ℝ)) / L by
      dsimp [subsetNormCoord]; ring,
    abs_div, abs_of_pos hL, mul_div_cancel₀ _ hL.ne']

private lemma subsetCellRep_mem {T : Set ℝ} {a L : ℝ} {d : ℕ → T} {n k : ℕ}
    (hk : subsetActivePred a L d n k) : subsetCellRep a L d n k ∈ subsetOpenCell a L n k := by
  classical
  dsimp [subsetCellRep]; split_ifs with h
  · exact Nat.find_spec h
  · exact (h hk.2).elim
attribute [irreducible] subsetCellRep
private lemma subsetProjCell_active_and_mem {T : Set ℝ} {a L : ℝ} {d : ℕ → T}
    (hbounds : ∀ t : T, 0 < subsetNormCoord a L t ∧ subsetNormCoord a L t < 1)
    (hd : DenseRange d) (n : ℕ) (t : T) :
    subsetActivePred a L d n (subsetProjCell a L n t) ∧
      t ∈ subsetOpenCell a L n (subsetProjCell a L n t) := by
  have h2n : 0 < (2 : ℝ) ^ n := pow_pos zero_lt_two n
  have hlt : subsetProjCell a L n t < 2 ^ n := by
    rw [subsetProjCell, Nat.floor_lt (mul_nonneg (hbounds t).1.le h2n.le), Nat.cast_pow,
      Nat.cast_ofNat]
    exact mul_lt_of_lt_one_left h2n (hbounds t).2
  have htV : t ∈ subsetOpenCell a L n (subsetProjCell a L n t) := by
    have hfl_le := Nat.floor_le (mul_nonneg (hbounds t).1.le h2n.le)
    have hfl_lt := Nat.lt_floor_add_one (subsetNormCoord a L t * (2 : ℝ) ^ n)
    have hident :
        (subsetNormCoord a L t * (2 : ℝ) ^ n) * (2⁻¹ : ℝ) ^ n = subsetNormCoord a L t := by
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
    exact ⟨(mul_lt_mul_of_pos_right (by dsimp [subsetProjCell]; linarith) (by positivity)).trans_eq
      hident, hident.symm.trans_lt (mul_lt_mul_of_pos_right hfl_lt (by positivity))⟩
  have hcont : Continuous (subsetNormCoord (T := T) a L) :=
    (continuous_subtypeVal.sub continuous_const).div_const L
  obtain ⟨_, hyV, m, rfl⟩ := mem_closure_iff.mp (hd t) _ (isOpen_Ioo.preimage hcont) htV
  exact ⟨⟨hlt, m, hyV⟩, htV⟩

private lemma dist_subsetProjNet_le {T : Set ℝ} {a L : ℝ} {d : ℕ → T} (hL : 0 < L)
    (hbounds : ∀ t : T, 0 < subsetNormCoord a L t ∧ subsetNormCoord a L t < 1)
    (hd : DenseRange d) (n : ℕ) (t : T) :
    dist (subsetProjNet a L d n t) t ≤ 3 * L * (2⁻¹ : ℝ) ^ n := by
  obtain ⟨hact, htV⟩ := subsetProjCell_active_and_mem hbounds hd n t
  have hrep := subsetCellRep_mem hact; dsimp [subsetOpenCell] at hrep htV
  have habs : |subsetNormCoord a L (subsetProjNet a L d n t) - subsetNormCoord a L t| ≤
      3 * (2⁻¹ : ℝ) ^ n := by
    dsimp [subsetProjNet]; rw [abs_le]
    have : (0 : ℝ) < (2⁻¹ : ℝ) ^ n := by positivity
    constructor <;> linarith [hrep.1, hrep.2, htV.1, htV.2]
  rw [dist_eq_mul_subsetNormCoord hL]
  exact (mul_le_mul_of_nonneg_left habs hL.le).trans_eq (by ring)

private def edgeDstLevel (n : ℕ) (c : Fin 3) : ℕ := if c.val = 0 then n else n + 1

private def edgeDstCell (k : ℕ) (c : Fin 3) : ℕ := if c.val = 0 then k + 1 else 2 * k + (c.val - 1)

private def subsetEdgeActive {T : Set ℝ} (a L : ℝ) (d : ℕ → T) (n : ℕ)
    (e : Fin 3 × Fin (2 ^ n)) : Prop :=
  subsetActivePred a L d n e.2.val ∧
    subsetActivePred a L d (edgeDstLevel n e.1) (edgeDstCell e.2.val e.1)

private noncomputable def subsetEdgeSrc {T : Set ℝ} (a L : ℝ) (d : ℕ → T) (n : ℕ)
    (e : Fin 3 × Fin (2 ^ n)) : T := subsetCellRep a L d n e.2.val

private noncomputable def subsetEdgeDst {T : Set ℝ} (a L : ℝ) (d : ℕ → T) (n : ℕ)
    (e : Fin 3 × Fin (2 ^ n)) : T :=
  subsetCellRep a L d (edgeDstLevel n e.1) (edgeDstCell e.2.val e.1)

private lemma dist_subsetEdge_le {T : Set ℝ} {a L : ℝ} {d : ℕ → T} (hL : 0 < L)
    {n : ℕ} {e : Fin 3 × Fin (2 ^ n)} (hact : subsetEdgeActive a L d n e) :
    dist (subsetEdgeSrc a L d n e) (subsetEdgeDst a L d n e) ≤ 3 * L * (2⁻¹ : ℝ) ^ n := by
  have h1 := subsetCellRep_mem hact.1; have h2 := subsetCellRep_mem hact.2
  dsimp [subsetOpenCell] at h1 h2
  have hpow : (2⁻¹ : ℝ) ^ n = 2 * (2⁻¹ : ℝ) ^ (n + 1) := by rw [pow_succ']; ring
  have habs : |subsetNormCoord a L (subsetEdgeSrc a L d n e) -
      subsetNormCoord a L (subsetEdgeDst a L d n e)| ≤ 3 * (2⁻¹ : ℝ) ^ n := by
    rcases e with ⟨⟨_ | c, hc⟩, k⟩
    · dsimp [subsetEdgeSrc, subsetEdgeDst, edgeDstLevel, edgeDstCell] at h1 h2 ⊢
      push_cast at h2; rw [abs_le]
      have : (0 : ℝ) < (2⁻¹ : ℝ) ^ n := by positivity
      constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
    · dsimp [subsetEdgeSrc, subsetEdgeDst, edgeDstLevel, edgeDstCell] at h1 h2 ⊢
      push_cast at h2; rw [abs_le]; rw [hpow] at h1 ⊢
      have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hc)
      have : (0 : ℝ) < (2⁻¹ : ℝ) ^ (n + 1) := by positivity
      constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  rw [dist_eq_mul_subsetNormCoord hL]
  exact (mul_le_mul_of_nonneg_left habs hL.le).trans_eq (by ring)

private def subsetEdgeOk {T : Set ℝ} {Ω E : Type*} [PseudoMetricSpace E]
    (a L p q : ℝ) (d : ℕ → T) (Z : T → Ω → E) (j n : ℕ) (e : Fin 3 × Fin (2 ^ n)) (ω : Ω) : Prop :=
  subsetEdgeActive a L d n e →
    dist (Z (subsetEdgeSrc a L d n e) ω) (Z (subsetEdgeDst a L d n e) ω) ≤
      (2⁻¹ : ℝ) ^ ((n : ℝ) * (subsetSeqExp p q j : ℝ))

private def subsetGoodSet {T : Set ℝ} {Ω E : Type*} [PseudoMetricSpace E]
    (a L p q : ℝ) (d : ℕ → T) (Z : T → Ω → E) : Set Ω :=
  {ω | ∀ j : ℕ, ∀ᶠ n : ℕ in atTop, ∀ e : Fin 3 × Fin (2 ^ n), subsetEdgeOk a L p q d Z j n e ω}

private lemma measurableSet_subsetGoodSet
    {T : Set ℝ} {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [PseudoMetricSpace E]
    {a L p q : ℝ} {M : ℝ≥0} {d : ℕ → T} {Z : T → Ω → E}
    (hZ : IsKolmogorovProcess Z P p q M) : MeasurableSet (subsetGoodSet a L p q d Z) := by
  rw [show subsetGoodSet a L p q d Z = ⋂ (j : ℕ), ⋃ (N : ℕ), ⋂ (n : ℕ) (_ : N ≤ n)
      (e : Fin 3 × Fin (2 ^ n)), {ω | subsetEdgeOk a L p q d Z j n e ω} by
    ext ω; simp [subsetGoodSet, eventually_atTop]]
  refine MeasurableSet.iInter fun j ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun e ↦ ?_
  by_cases hact : subsetEdgeActive a L d n e
  · have hc : 0 ≤ (2⁻¹ : ℝ) ^ ((n : ℝ) * (subsetSeqExp p q j : ℝ)) := by positivity
    rw [show {ω | subsetEdgeOk a L p q d Z j n e ω} =
        {ω | edist (Z (subsetEdgeSrc a L d n e) ω) (Z (subsetEdgeDst a L d n e) ω) ≤
          ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * (subsetSeqExp p q j : ℝ)))} by
      ext ω; simp [subsetEdgeOk, hact, edist_dist, ENNReal.ofReal_le_ofReal_iff hc]]
    exact measurableSet_le hZ.measurable_edist measurable_const
  · rw [show {ω | subsetEdgeOk a L p q d Z j n e ω} = univ from
      eq_univ_of_forall fun _ ha ↦ (hact ha).elim]
    exact MeasurableSet.univ

private lemma ae_mem_subsetGoodSet
    {T : Set ℝ} {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [PseudoMetricSpace E]
    {a L p q : ℝ} {M : ℝ≥0} {d : ℕ → T} {Z : T → Ω → E}
    (hL : 0 < L) (hZ : IsKolmogorovProcess Z P p q M) (hq : 1 < q) :
    ∀ᵐ ω ∂P, ω ∈ subsetGoodSet a L p q d Z := by
  have hp : 0 < p := hZ.p_pos
  change ∀ᵐ ω ∂P, ∀ j : ℕ, _; rw [ae_all_iff]; intro j
  let β : ℝ := (subsetSeqExp p q j : ℝ)
  have hexp : 0 < q - 1 - p * β := by linarith [(lt_div_iff₀ hp).mp (coe_subsetSeqExp_lt hp hq j)]
  set r : ℝ≥0∞ := ENNReal.ofReal ((2⁻¹ : ℝ) ^ (q - 1 - p * β))
  have hr_lt : r < 1 := ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) hexp)
  set A : ℝ≥0∞ := (M : ℝ≥0∞) * ENNReal.ofReal ((3 * L) ^ q)
  have hA_lt : 3 * A < ∞ := ENNReal.mul_lt_top (by norm_num)
    (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
  let bad (n : ℕ) : Set Ω := {ω | ¬ ∀ e : Fin 3 × Fin (2 ^ n), subsetEdgeOk a L p q d Z j n e ω}
  have hbad_le (n : ℕ) : P (bad n) ≤ (3 * A) * r ^ n := by
    let Eedge (e : Fin 3 × Fin (2 ^ n)) : Set Ω := {ω | ¬ subsetEdgeOk a L p q d Z j n e ω}
    have hsub : bad n ⊆ ⋃ e, Eedge e := fun ω hω ↦ by
      dsimp only [bad, Set.mem_ofPred_eq] at hω; push Not at hω
      exact mem_iUnion.mpr hω
    have hterm (e : Fin 3 × Fin (2 ^ n)) :
        P (Eedge e) ≤ A * ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * (q - p * β))) := by
      by_cases hact : subsetEdgeActive a L d n e
      · rw [show Eedge e = {ω | (2⁻¹ : ℝ) ^ ((n : ℝ) * β) <
            dist (Z (subsetEdgeSrc a L d n e) ω) (Z (subsetEdgeDst a L d n e) ω)} by
          ext ω; simp [Eedge, subsetEdgeOk, hact, not_le, β]]
        exact measure_dist_gt_le_of_isKolmogorovProcess hZ (by positivity) n
          (dist_subsetEdge_le hL hact)
      · rw [show Eedge e = ∅ by
          ext ω; simp only [Eedge, subsetEdgeOk, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_not]; exact fun ha ↦ (hact ha).elim, measure_empty]
        exact bot_le
    have hrn : ((2 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * (q - p * β))) =
        r ^ n := by
      rw [show ((2 ^ n : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ n) by
        rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat],
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
        ← Real.rpow_natCast ((2⁻¹ : ℝ) ^ (q - 1 - p * β)) n, ← Real.rpow_mul (by norm_num)]
      congr 1; rw [show (2 : ℝ) ^ n = (2⁻¹ : ℝ) ^ (-(n : ℝ)) by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow, inv_inv],
        ← Real.rpow_add (by norm_num)]; congr 1; ring
    refine ((measure_mono hsub).trans (measure_iUnion_fintype_le P Eedge)).trans
      ((Finset.sum_le_sum fun e _ ↦ hterm e).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; rw [← hrn]; ring
  have hsum_lt : (∑' n : ℕ, P (bad n)) < ∞ :=
    (ENNReal.tsum_mul_left ▸ tsum_le_tsum hbad_le).trans_lt
      (ENNReal.mul_lt_top hA_lt (tsum_geometric_lt_top.mpr hr_lt))
  exact (ae_eventually_notMem hsum_lt.ne).mono fun _ hω ↦ hω.mono fun _ hn ↦ not_not.mp hn

private lemma tendsto_and_holderWith_of_mem_subsetGoodSet
    {T : Set ℝ} {Ω E : Type*} [MetricSpace E] [CompleteSpace E] [Nonempty E]
    {a L p q : ℝ} {d : ℕ → T} {Z : T → Ω → E} (hL : 0 < L) (hp : 0 < p) (hq : 1 < q)
    (hbounds : ∀ t : T, 0 < subsetNormCoord a L t ∧ subsetNormCoord a L t < 1)
    (hd : DenseRange d) {ω : Ω} (hω : ω ∈ subsetGoodSet a L p q d Z) (j : ℕ) :
    (∀ t : T, Tendsto (fun n : ℕ ↦ Z (subsetProjNet a L d n t) ω) atTop
      (𝓝 (limUnder atTop (fun n : ℕ ↦ Z (subsetProjNet a L d n t) ω)))) ∧
      ∃ K : ℝ≥0, HolderWith K (subsetSeqExp p q j)
        (fun t : T ↦ limUnder atTop (fun n : ℕ ↦ Z (subsetProjNet a L d n t) ω)) := by
  let β : ℝ := (subsetSeqExp p q j : ℝ)
  have hβ : 0 < β := NNReal.coe_pos.mpr (subsetSeqExp_pos hp hq j)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω j)
  let coarse (n : ℕ) : ℝ := ∑ c ∈ Finset.range 3, ∑ k ∈ Finset.range (2 ^ n),
    dist (Z (subsetCellRep a L d n k) ω)
      (Z (subsetCellRep a L d (if c = 0 then n else n + 1)
        (if c = 0 then k + 1 else 2 * k + (c - 1))) ω) * (2 : ℝ) ^ ((n : ℝ) * β)
  let Cω : ℝ := 1 + ∑ n ∈ Finset.range N, coarse n
  have hcoarse_nn (n : ℕ) : 0 ≤ coarse n :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have h1_le : 1 ≤ Cω := le_add_of_nonneg_right <| Finset.sum_nonneg fun n _ ↦ hcoarse_nn n
  have hCω_pos : 0 ≤ Cω := by linarith
  have hcancel (n : ℕ) : (2 : ℝ) ^ ((n : ℝ) * β) * (2⁻¹ : ℝ) ^ ((n : ℝ) * β) = 1 := by
    rw [show (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_add zero_lt_two, show (n : ℝ) * β + -1 * ((n : ℝ) * β) = 0 by ring,
      Real.rpow_zero]
  have hedge_all (n : ℕ) (e : Fin 3 × Fin (2 ^ n)) (hact : subsetEdgeActive a L d n e) :
      dist (Z (subsetEdgeSrc a L d n e) ω) (Z (subsetEdgeDst a L d n e) ω) ≤
        Cω * (2⁻¹ : ℝ) ^ ((n : ℝ) * β) := by
    by_cases hn : N ≤ n
    · exact (hN n hn e hact).trans (by simpa using mul_le_mul_of_nonneg_right h1_le (by positivity))
    · have hs0 : dist (Z (subsetEdgeSrc a L d n e) ω) (Z (subsetEdgeDst a L d n e) ω) *
          (2 : ℝ) ^ ((n : ℝ) * β) ≤ coarse n := by
        dsimp [subsetEdgeSrc, subsetEdgeDst, edgeDstLevel, edgeDstCell, coarse]
        refine (Finset.single_le_sum (f := fun k ↦ dist (Z (subsetCellRep a L d n k) ω)
            (Z (subsetCellRep a L d (if e.1.val = 0 then n else n + 1)
              (if e.1.val = 0 then k + 1 else 2 * k + (e.1.val - 1))) ω) * (2 : ℝ) ^ ((n : ℝ) * β))
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr e.2.isLt)).trans
          (Finset.single_le_sum (f := fun c ↦ ∑ k ∈ Finset.range (2 ^ n),
              dist (Z (subsetCellRep a L d n k) ω)
                (Z (subsetCellRep a L d (if c = 0 then n else n + 1)
                  (if c = 0 then k + 1 else 2 * k + (c - 1))) ω) * (2 : ℝ) ^ ((n : ℝ) * β))
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_range.mpr e.1.isLt))
      have hs1 := Finset.single_le_sum (fun m _ ↦ hcoarse_nn m)
        (Finset.mem_range.mpr (lt_of_not_ge hn))
      have hle : dist (Z (subsetEdgeSrc a L d n e) ω) (Z (subsetEdgeDst a L d n e) ω) *
          (2 : ℝ) ^ ((n : ℝ) * β) ≤ Cω := by dsimp [Cω]; linarith
      calc dist (Z (subsetEdgeSrc a L d n e) ω) (Z (subsetEdgeDst a L d n e) ω)
          = (dist (Z (subsetEdgeSrc a L d n e) ω) (Z (subsetEdgeDst a L d n e) ω) *
              (2 : ℝ) ^ ((n : ℝ) * β)) * (2⁻¹ : ℝ) ^ ((n : ℝ) * β) := by
              rw [mul_assoc, hcancel n, mul_one]
        _ ≤ Cω * (2⁻¹ : ℝ) ^ ((n : ℝ) * β) := by gcongr
  have hstep (t : T) (n : ℕ) :
      dist (Z (subsetProjNet a L d n t) ω) (Z (subsetProjNet a L d (n + 1) t) ω) ≤
        Cω * (2⁻¹ : ℝ) ^ ((n : ℝ) * β) := by
    have hact_n := (subsetProjCell_active_and_mem hbounds hd n t).1
    have hact_n1 := (subsetProjCell_active_and_mem hbounds hd (n + 1) t).1
    dsimp [subsetProjNet]
    rcases floor_mul_two_pow_succ_dichotomy (hbounds t).1.le n with h0 | h1
    · have heq : subsetProjCell a L (n + 1) t = 2 * subsetProjCell a L n t := h0
      rw [heq] at hact_n1 ⊢
      exact hedge_all n (1, ⟨subsetProjCell a L n t, hact_n.1⟩) ⟨hact_n, hact_n1⟩
    · have heq : subsetProjCell a L (n + 1) t = 2 * subsetProjCell a L n t + 1 := h1
      rw [heq] at hact_n1 ⊢
      exact hedge_all n (2, ⟨subsetProjCell a L n t, hact_n.1⟩) ⟨hact_n, hact_n1⟩
  let g : T → E := fun t ↦ limUnder atTop (fun n : ℕ ↦ Z (subsetProjNet a L d n t) ω)
  have htend (t : T) : Tendsto (fun n : ℕ ↦ Z (subsetProjNet a L d n t) ω) atTop (𝓝 (g t)) := by
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_dist_le_of_summable _ (hstep t) (summable_two_inv_rpow hβ Cω))
    simpa [g, hy.limUnder_eq] using hy
  have htail (t : T) (m : ℕ) : dist (Z (subsetProjNet a L d m t) ω) (g t) ≤
      Cω / (1 - (2⁻¹ : ℝ) ^ β) * (2⁻¹ : ℝ) ^ ((m : ℝ) * β) :=
    (dist_le_tsum_of_dist_le_of_tendsto _ (hstep t) (summable_two_inv_rpow hβ Cω)
      (htend t) m).trans_eq (tsum_shift_two_inv_rpow hβ Cω m)
  have h1sub : 0 < 1 - (2⁻¹ : ℝ) ^ β :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hβ)
  set Kreal : ℝ := (2 * (Cω / (1 - (2⁻¹ : ℝ) ^ β)) + Cω) * (2 / L) ^ β
  have hKreal_nn : 0 ≤ Kreal := by positivity
  refine ⟨htend, ⟨Kreal.toNNReal, holderOnWith_univ.mp <| HolderOnWith.of_dist_le fun s _ t _ ↦ ?_⟩⟩
  rw [Real.coe_toNNReal _ hKreal_nn]
  rcases eq_or_ne s t with rfl | hne
  · rw [dist_self]; positivity
  have hδ_pos : 0 < |subsetNormCoord a L s - subsetNormCoord a L t| :=
    pos_of_mul_pos_right (dist_eq_mul_subsetNormCoord hL s t ▸ dist_pos.mpr hne) hL.le
  have hδ_lt1 : |subsetNormCoord a L s - subsetNormCoord a L t| < 1 :=
    abs_sub_lt_iff.mpr ⟨by linarith [(hbounds s).2, (hbounds t).1],
      by linarith [(hbounds t).2, (hbounds s).1]⟩
  obtain ⟨m, hm_lo, hm_hi⟩ := exists_scale_of_lt_one hδ_pos hδ_lt1
  have hmid : dist (Z (subsetProjNet a L d m s) ω) (Z (subsetProjNet a L d m t) ω) ≤
      Cω * (2⁻¹ : ℝ) ^ ((m : ℝ) * β) := by
    have hact_s := (subsetProjCell_active_and_mem hbounds hd m s).1
    have hact_t := (subsetProjCell_active_and_mem hbounds hd m t).1
    dsimp [subsetProjNet]
    rcases floor_mul_two_pow_close (hbounds s).1.le (hbounds t).1.le hm_hi with
      heq | hst1 | hts1
    · rw [show subsetProjCell a L m s = subsetProjCell a L m t from heq, dist_self]; positivity
    · have heq : subsetProjCell a L m t = subsetProjCell a L m s + 1 := hst1
      rw [heq] at hact_t ⊢
      exact hedge_all m (0, ⟨subsetProjCell a L m s, hact_s.1⟩) ⟨hact_s, hact_t⟩
    · have heq : subsetProjCell a L m s = subsetProjCell a L m t + 1 := hts1
      rw [heq] at hact_s ⊢; rw [dist_comm]
      exact hedge_all m (0, ⟨subsetProjCell a L m t, hact_t.1⟩) ⟨hact_t, hact_s⟩
  have htot : dist (g s) (g t) ≤
      (2 * (Cω / (1 - (2⁻¹ : ℝ) ^ β)) + Cω) * (2⁻¹ : ℝ) ^ ((m : ℝ) * β) := by
    have ht1 := dist_triangle (g s) (Z (subsetProjNet a L d m s) ω) (g t)
    have ht2 := dist_triangle (Z (subsetProjNet a L d m s) ω) (Z (subsetProjNet a L d m t) ω) (g t)
    rw [dist_comm (g s) (Z (subsetProjNet a L d m s) ω)] at ht1; linarith [htail s m, htail t m]
  have hscale : (2⁻¹ : ℝ) ^ ((m : ℝ) * β) ≤ (2 / L) ^ β * dist s t ^ β := by
    have hm_le : (2⁻¹ : ℝ) ^ m ≤ 2 / L * dist s t := by
      have hpow : (2⁻¹ : ℝ) ^ m = 2 * (2⁻¹ : ℝ) ^ (m + 1) := by rw [pow_succ']; ring
      have hd_div : |subsetNormCoord a L s - subsetNormCoord a L t| = dist s t / L := by
        rw [dist_eq_mul_subsetNormCoord hL, mul_div_cancel_left₀ _ hL.ne']
      rw [hpow]; rw [hd_div] at hm_lo; linarith [show 2 * (dist s t / L) = 2 / L * dist s t by ring]
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact (Real.rpow_le_rpow (by positivity) hm_le hβ.le).trans_eq
      (Real.mul_rpow (by positivity) dist_nonneg)
  exact htot.trans ((mul_le_mul_of_nonneg_left hscale (by positivity)).trans_eq (by ring))

/-- **Kolmogorov's Continuity Theorem on Arbitrary Bounded Subsets of `ℝ` (General Metric-Valued
Form)**: for any bounded subset `T : Set ℝ` (`Bornology.IsBounded T`, possibly non-closed,
disconnected, or empty), any complete Borel metric space `E`, any exponents `0 < p` and `1 < q`,
and any process `X : T → Ω → E` satisfying `IsAEKolmogorovProcess X P p q M`, there exists a
`P`-modification `Y : T → Ω → E` with Borel measurable coordinates `Y t` whose sample paths are
everywhere continuous and globally `γ`-Hölder on `T` for all `(γ : ℝ) < (q - 1) / p`. -/
theorem IsAEKolmogorovProcess.exists_measurable_holderModification_of_isBounded
    {T : Set ℝ} (hT : Bornology.IsBounded T)
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MetricSpace E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {p q : ℝ} {M : ℝ≥0} {X : T → Ω → E}
    (hX : IsAEKolmogorovProcess X P p q M) (hq : 1 < q) :
    ∃ Y : T → Ω → E, (∀ t : T, Measurable (Y t)) ∧ IsModification P X Y ∧
      (∀ ω : Ω, Continuous (fun t : T ↦ Y t ω)) ∧
      ∀ (ω : Ω) (γ : ℝ≥0), (γ : ℝ) < (q - 1) / p →
        ∃ K : ℝ≥0, HolderWith K γ (fun t : T ↦ Y t ω) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · exact ⟨fun t ↦ t.property.elim, fun t ↦ t.property.elim, fun t ↦ t.property.elim,
      fun _ ↦ continuous_of_discreteTopology, fun _ _ _ ↦ ⟨0, HolderWith.of_isEmpty⟩⟩
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · exact ⟨X, fun _ _ _ ↦ Subsingleton.measurableSet, IsModification.refl P X,
      fun ω ↦ (IsEmpty.false ω).elim, fun ω ↦ (IsEmpty.false ω).elim⟩
  have hT_ne : Nonempty T := hTne.to_subtype
  let x₀ : E := X (Classical.choice hT_ne) (Classical.choice hΩ)
  have hE_ne : Nonempty E := ⟨x₀⟩
  let Z : T → Ω → E := hX.mk X
  have hZ : IsKolmogorovProcess Z P p q M := hX.IsKolmogorovProcess_mk; have hp : 0 < p := hZ.p_pos
  obtain ⟨R_raw, hR_raw⟩ := hT.subset_closedBall (0 : ℝ)
  let R₀ : ℝ := max 0 R_raw; let a : ℝ := -(R₀ + 1); let L : ℝ := 2 * (R₀ + 1)
  have hL : 0 < L := by dsimp [L, R₀]; linarith [le_max_left (0 : ℝ) R_raw]
  have hbounds (t : T) : 0 < subsetNormCoord a L t ∧ subsetNormCoord a L t < 1 := by
    have ht : |(t : ℝ)| ≤ R₀ :=
      (by simpa using Metric.mem_closedBall.mp (hR_raw t.property) : |(t : ℝ)| ≤ R_raw).trans
        (le_max_right 0 R_raw)
    exact ⟨div_pos (by dsimp [a]; linarith [(abs_le.mp ht).1]) hL,
      (div_lt_one hL).mpr (by dsimp [a, L]; linarith [(abs_le.mp ht).2])⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq T
  obtain ⟨D, hdiam⟩ := exists_edist_le_of_isBounded hT
  let G : Set Ω := subsetGoodSet a L p q d Z
  have hmeas_G : MeasurableSet G := measurableSet_subsetGoodSet hZ
  have hae_G : ∀ᵐ ω ∂P, ω ∈ G := ae_mem_subsetGoodSet hL hZ hq
  let Y : T → Ω → E := fun t ω ↦
    if ω ∈ G then limUnder atTop (fun n : ℕ ↦ Z (subsetProjNet a L d n t) ω) else x₀
  have hY_meas (t : T) : Measurable (Y t) := by
    let fn (n : ℕ) (ω : Ω) : E := if ω ∈ G then Z (subsetProjNet a L d n t) ω else x₀
    have hfn (n : ℕ) : Measurable (fn n) :=
      Measurable.ite hmeas_G (hZ.measurable (subsetProjNet a L d n t)) measurable_const
    refine measurable_of_tendsto_metrizable hfn (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    by_cases hω : ω ∈ G
    · simpa [fn, Y, hω] using
        (tendsto_and_holderWith_of_mem_subsetGoodSet hL hp hq hbounds hd hω 0).1 t
    · simp [fn, Y, hω]
  have hY_hold (ω : Ω) (γ : ℝ≥0) (hγ : (γ : ℝ) < (q - 1) / p) :
      ∃ K : ℝ≥0, HolderWith K γ (fun t : T ↦ Y t ω) := by
    by_cases hω : ω ∈ G
    · obtain ⟨j, hj⟩ := exists_le_subsetSeqExp hp hq hγ
      obtain ⟨_, K₀, hK₀⟩ := tendsto_and_holderWith_of_mem_subsetGoodSet hL hp hq hbounds hd hω j
      rw [show (fun t : T ↦ Y t ω) =
        fun t : T ↦ limUnder atTop (fun n : ℕ ↦ Z (subsetProjNet a L d n t) ω) from
        funext fun t ↦ by simp [Y, hω]]
      exact ⟨_, hK₀.of_le hdiam hj⟩
    · rw [show (fun t : T ↦ Y t ω) = Function.const T x₀ from funext fun t ↦ by simp [Y, hω]]
      exact ⟨0, HolderWith.const⟩
  have hY_cont (ω : Ω) : Continuous (fun t : T ↦ Y t ω) :=
    let ⟨_, hK⟩ := hY_hold ω (subsetSeqExp p q 0) (coe_subsetSeqExp_lt hp hq 0)
    hK.continuous (subsetSeqExp_pos hp hq 0)
  have hY_mod : IsModification P X Y := isModification_iff.mpr fun t ↦ by
    let εexp : ℝ := q / (2 * p)
    have hεexp_pos : 0 < εexp := div_pos hZ.q_pos (by positivity)
    have hexp_pos : 0 < q - p * εexp := by dsimp [εexp]; field_simp [hp.ne']; linarith [hZ.q_pos]
    set r_t : ℝ≥0∞ := ENNReal.ofReal ((2⁻¹ : ℝ) ^ (q - p * εexp))
    have hr_t_lt : r_t < 1 := ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.rpow_lt_one (by norm_num) (by norm_num) hexp_pos)
    set A_t : ℝ≥0∞ := (M : ℝ≥0∞) * ENNReal.ofReal ((3 * L) ^ q)
    have hA_t_lt : A_t < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
    have hstep_t (n : ℕ) :
        P {ω | (2⁻¹ : ℝ) ^ ((n : ℝ) * εexp) < dist (Z (subsetProjNet a L d n t) ω) (Z t ω)} ≤
          A_t * r_t ^ n := by
      refine (measure_dist_gt_le_of_isKolmogorovProcess hZ (by positivity) n
        (dist_subsetProjNet_le hL hbounds hd n t)).trans_eq ?_
      congr 1; rw [← ENNReal.ofReal_pow (by positivity),
        ← Real.rpow_natCast ((2⁻¹ : ℝ) ^ (q - p * εexp)) n, ← Real.rpow_mul (by norm_num),
        mul_comm _ (n : ℝ)]
    have hsum_t : (∑' n : ℕ,
        P {ω | (2⁻¹ : ℝ) ^ ((n : ℝ) * εexp) < dist (Z (subsetProjNet a L d n t) ω) (Z t ω)}) < ∞ :=
      (ENNReal.tsum_mul_left ▸ tsum_le_tsum hstep_t).trans_lt
        (ENNReal.mul_lt_top hA_t_lt (tsum_geometric_lt_top.mpr hr_t_lt))
    have hpow0 : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ ((n : ℝ) * εexp)) atTop (𝓝 0) :=
      (summable_two_inv_rpow hεexp_pos 1).tendsto_atTop_zero.congr fun n ↦ one_mul _
    filter_upwards [hX.ae_eq_mk t, hae_G, ae_eventually_notMem hsum_t.ne] with ω hXZ hωG hω_conv
    have htend_Z : Tendsto (fun n : ℕ ↦ Z (subsetProjNet a L d n t) ω) atTop (𝓝 (Z t ω)) :=
      Metric.tendsto_atTop.mpr fun δ hδ ↦
        let ⟨N₁, hN₁⟩ := eventually_atTop.mp hω_conv
        let ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_order.mp hpow0).2 δ hδ)
        ⟨max N₁ N₂, fun n hn ↦ (le_of_not_gt (hN₁ n ((le_max_left N₁ N₂).trans hn))).trans_lt
          (hN₂ n ((le_max_right N₁ N₂).trans hn))⟩
    have hY_eq : Y t ω = limUnder atTop (fun n : ℕ ↦ Z (subsetProjNet a L d n t) ω) := by
      simp [Y, hωG]
    exact hXZ.trans (hY_eq.symm ▸ tendsto_nhds_unique htend_Z
      ((tendsto_and_holderWith_of_mem_subsetGoodSet hL hp hq hbounds hd hωG 0).1 t))
  exact ⟨Y, hY_meas, hY_mod, hY_cont, hY_hold⟩

/-- Direct `IsKolmogorovProcess` specialization of
`IsAEKolmogorovProcess.exists_measurable_holderModification_of_isBounded` on bounded `T : Set ℝ`. -/
theorem IsKolmogorovProcess.exists_measurable_holderModification_of_isBounded
    {T : Set ℝ} (hT : Bornology.IsBounded T) {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MetricSpace E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {p q : ℝ} {M : ℝ≥0} {X : T → Ω → E} (hX : IsKolmogorovProcess X P p q M) (hq : 1 < q) :
    ∃ Y : T → Ω → E, (∀ t : T, Measurable (Y t)) ∧ IsModification P X Y ∧
      (∀ ω : Ω, Continuous (fun t : T ↦ Y t ω)) ∧
      ∀ (ω : Ω) (γ : ℝ≥0), (γ : ℝ) < (q - 1) / p →
        ∃ K : ℝ≥0, HolderWith K γ (fun t : T ↦ Y t ω) :=
  hX.IsAEKolmogorovProcess.exists_measurable_holderModification_of_isBounded hT hq

end BoundedSubsetChaining
section RealBoundedSubset

/-- **Kolmogorov's Continuity Theorem on Bounded Subsets of `ℝ` (`lintegral` form)**: on a
probability space `(Ω, P)`, if `T : Set ℝ` is bounded, each `X t : Ω → ℝ` is measurable, `0 < p`,
`0 ≤ C`, `1 < α`, and `∫⁻ ω, ‖X a ω - X b ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal C * ‖(a : ℝ) - (b : ℝ)‖ₑ ^ α`,
then `X` admits a coordinatewise measurable modification `Y : T → Ω → ℝ` with
`P {ω | X t ω = Y t ω} = 1`, measurable full-measure Hölder-regularity event, and universal
`γ`-Hölder sample paths on `T` for all `(γ : ℝ) < (α - 1) / p`. -/
theorem exists_holderModification_of_isBounded_lintegral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Set ℝ} (hT : Bornology.IsBounded T) {X : T → Ω → ℝ}
    (hmeas : ∀ t : T, Measurable (X t)) {p C α : ℝ} (hp : 0 < p) (hC : 0 ≤ C) (hα : 1 < α)
    (hbound : ∀ a b : T,
      ∫⁻ ω, ‖X a ω - X b ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal C * ‖(a : ℝ) - (b : ℝ)‖ₑ ^ α) :
    ∃ Y : T → Ω → ℝ, (∀ t : T, Measurable (Y t)) ∧ (∀ t : T, P {ω | X t ω = Y t ω} = 1) ∧
      MeasurableSet {ω | ∀ γ : ℝ≥0, 0 < (γ : ℝ) → (γ : ℝ) < (α - 1) / p →
        ∃ K : ℝ≥0, HolderWith K γ (fun t : T ↦ Y t ω)} ∧
      P {ω | ∀ γ : ℝ≥0, 0 < (γ : ℝ) → (γ : ℝ) < (α - 1) / p →
        ∃ K : ℝ≥0, HolderWith K γ (fun t : T ↦ Y t ω)} = 1 ∧
      ∀ (ω : Ω) (γ : ℝ≥0), (γ : ℝ) < (α - 1) / p →
        ∃ K : ℝ≥0, HolderWith K γ (fun t : T ↦ Y t ω) := by
  have hkol : IsKolmogorovProcess X P p α (NNReal.mk C hC) := by
    refine IsKolmogorovProcess.mk_of_secondCountableTopology hmeas (fun a b ↦ ?_) hp
      (zero_lt_one.trans hα)
    simp_rw [eDist_eq_eNorm_sub, show edist a b = ‖(a : ℝ) - (b : ℝ)‖ₑ from
      eDist_eq_eNorm_sub (a : ℝ) (b : ℝ)]
    exact (hbound a b).trans_eq (by rw [ENNReal.ofReal_eq_coe_nnreal hC])
  obtain ⟨Y, hY_meas, hY_mod, _, hY_hold⟩ :=
    hkol.exists_measurable_holderModification_of_isBounded hT hα
  have hprob_eq (t : T) : P {ω | X t ω = Y t ω} = 1 :=
    (prob_compl_eq_zero_iff (measurableSet_eq_fun (hmeas t) (hY_meas t))).mp (ae_iff.mp (hY_mod t))
  have hev : {ω | ∀ γ : ℝ≥0, 0 < (γ : ℝ) → (γ : ℝ) < (α - 1) / p →
      ∃ K : ℝ≥0, HolderWith K γ (fun t : T ↦ Y t ω)} = univ :=
    eq_univ_of_forall fun ω γ _ hγ ↦ hY_hold ω γ hγ
  exact ⟨Y, hY_meas, hprob_eq, hev ▸ MeasurableSet.univ, by rw [hev, measure_univ], hY_hold⟩

/-- **Kolmogorov's Continuity Theorem on Bounded Subsets of `ℝ` (Bochner `integral` form)**: on a
probability space `(Ω, P)`, if `T : Set ℝ` is bounded, each `X t : Ω → ℝ` is measurable, `0 < p`,
`0 ≤ C`, `1 < α`, and `∫ ω, |X a ω - X b ω| ^ p ∂P ≤ C * |(a : ℝ) - (b : ℝ)| ^ α` for `P`-integrable
`|X a - X b| ^ p`, then `X` admits a coordinatewise measurable modification `Y : T → Ω → ℝ` with
`P {ω | X t ω = Y t ω} = 1`, measurable full-measure Hölder event, and `γ`-Hölder paths for all
`(γ : ℝ) < (α - 1) / p`. -/
theorem exists_holderModification_of_isBounded_integral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Set ℝ} (hT : Bornology.IsBounded T) {X : T → Ω → ℝ}
    (hmeas : ∀ t : T, Measurable (X t)) {p C α : ℝ} (hp : 0 < p) (hC : 0 ≤ C) (hα : 1 < α)
    (hint : ∀ a b : T, Integrable (fun ω ↦ |X a ω - X b ω| ^ p) P)
    (hbound : ∀ a b : T, ∫ ω, |X a ω - X b ω| ^ p ∂P ≤ C * |(a : ℝ) - (b : ℝ)| ^ α) :
    ∃ Y : T → Ω → ℝ, (∀ t : T, Measurable (Y t)) ∧ (∀ t : T, P {ω | X t ω = Y t ω} = 1) ∧
      MeasurableSet {ω | ∀ γ : ℝ≥0, 0 < (γ : ℝ) → (γ : ℝ) < (α - 1) / p →
        ∃ K : ℝ≥0, HolderWith K γ (fun t : T ↦ Y t ω)} ∧
      P {ω | ∀ γ : ℝ≥0, 0 < (γ : ℝ) → (γ : ℝ) < (α - 1) / p →
        ∃ K : ℝ≥0, HolderWith K γ (fun t : T ↦ Y t ω)} = 1 ∧
      ∀ (ω : Ω) (γ : ℝ≥0), (γ : ℝ) < (α - 1) / p →
        ∃ K : ℝ≥0, HolderWith K γ (fun t : T ↦ Y t ω) := by
  refine exists_holderModification_of_isBounded_lintegral hT hmeas hp hC hα fun a b ↦ ?_
  have hpt (ω : Ω) : ‖X a ω - X b ω‖ₑ ^ p = ENNReal.ofReal (|X a ω - X b ω| ^ p) := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [lintegral_congr hpt, ← ofReal_integral_eq_lintegral_ofReal (hint a b)
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
  refine (ENNReal.ofReal_le_ofReal (hbound a b)).trans_eq ?_
  rw [ENNReal.ofReal_mul hC, Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (zero_lt_one.trans hα).le]

/-- **Kolmogorov Hölder Modification and Closure Extension on Bounded Subsets of `ℝ`**: under the
hypotheses of `exists_holderModification_of_isBounded_integral` with `T ⊆ S ⊆ closure T`, `X` admits
a coordinatewise measurable extended process `Y_ext : S → Ω → ℝ` agreeing `P`-a.s. with `X` at each
`t : T` whose sample paths are continuous and `γ`-Hölder on `S` for all `(γ : ℝ) < (α - 1) / p`. -/
theorem exists_holderModification_closure_of_isBounded_integral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {T S : Set ℝ} (hT : Bornology.IsBounded T) (hTS : T ⊆ S) (hS : S ⊆ closure T)
    {X : T → Ω → ℝ} (hmeas : ∀ t : T, Measurable (X t)) {p C α : ℝ}
    (hp : 0 < p) (hC : 0 ≤ C) (hα : 1 < α)
    (hint : ∀ a b : T, Integrable (fun ω ↦ |X a ω - X b ω| ^ p) P)
    (hbound : ∀ a b : T, ∫ ω, |X a ω - X b ω| ^ p ∂P ≤ C * |(a : ℝ) - (b : ℝ)| ^ α) :
    ∃ Y_ext : S → Ω → ℝ, (∀ x : S, Measurable (Y_ext x)) ∧
      (∀ t : T, P {ω | X t ω = Y_ext ⟨t.val, hTS t.property⟩ ω} = 1) ∧
      (∀ ω : Ω, Continuous (fun x : S ↦ Y_ext x ω)) ∧
      ∀ (ω : Ω) (γ : ℝ≥0), (γ : ℝ) < (α - 1) / p →
        ∃ K : ℝ≥0, HolderWith K γ (fun x : S ↦ Y_ext x ω) := by
  obtain ⟨Y, hY_meas, hY_prob, _, _, hY_hold⟩ :=
    exists_holderModification_of_isBounded_integral hT hmeas hp hC hα hint hbound
  let γ₀ : ℝ≥0 := subsetSeqExp p α 0
  obtain ⟨Y_ext, hYe_meas, hYe_eq, hYe_cont, hYe_hold, _⟩ :=
    exists_measurable_holderWith_extend_of_subset_closure hTS hS hY_meas
      fun ω ↦ ⟨γ₀, NNReal.coe_pos.mpr (subsetSeqExp_pos hp hα 0),
        hY_hold ω γ₀ (coe_subsetSeqExp_lt hp hα 0)⟩
  obtain ⟨D, hdiam⟩ := exists_edist_le_of_isBounded (hT.closure.subset hS)
  refine ⟨Y_ext, hYe_meas, fun t ↦ by simpa only [hYe_eq t] using hY_prob t, hYe_cont,
    fun ω γ hγ ↦ ?_⟩
  obtain ⟨j, hj⟩ := exists_le_subsetSeqExp hp hα hγ
  obtain ⟨K₀, hK₀⟩ := hY_hold ω (subsetSeqExp p α j) (coe_subsetSeqExp_lt hp hα j)
  exact ⟨_, (hYe_hold ω K₀ _ (NNReal.coe_pos.mpr (subsetSeqExp_pos hp hα j)) hK₀).of_le hdiam hj⟩
end RealBoundedSubset
section WitnessesAndSharpness
/-- **Non-vacuity on a non-closed bounded subset of `ℝ`**: `T = Set.Ioo (0 : ℝ) 1 ∩ Set.range
Rat.cast` is bounded and non-closed in `ℝ`, and `X t ω = ω * (t : ℝ)` under `volume.restrict [0, 1]`
satisfies `exists_holderModification_of_isBounded_integral` (`p = 2`, `α = 2`, `C = 1`) and admits a
measurable Hölder modification on `T`. -/
theorem exists_holderModification_of_not_isClosed_isBounded :
    let T : Set ℝ := Set.Ioo (0 : ℝ) 1 ∩ Set.range (Rat.cast : ℚ → ℝ)
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let X : T → ℝ → ℝ := fun t ω ↦ ω * (t : ℝ)
    Bornology.IsBounded T ∧ ¬ IsClosed T ∧ IsProbabilityMeasure P ∧
      (∃ t₁ t₂ : T, ∃ ω : ℝ, X t₁ ω ≠ X t₂ ω) ∧
      ∃ Y : T → ℝ → ℝ, (∀ t : T, Measurable (Y t)) ∧ (∀ t : T, P {ω | X t ω = Y t ω} = 1) ∧
        ∀ (ω : ℝ) (γ : ℝ≥0), (γ : ℝ) < (2 - 1) / 2 →
          ∃ K : ℝ≥0, HolderWith K γ (fun t : T ↦ Y t ω) := by
  intro T P X
  have hT_bdd : Bornology.IsBounded T := Metric.isBounded_Ioo 0 1 |>.subset inter_subset_left
  have hT_not_closed : ¬ IsClosed T := fun hcl ↦ by
    have hmem (n : ℕ) : ((n : ℝ) + 2)⁻¹ ∈ T :=
      ⟨⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩, ((n : ℚ) + 2)⁻¹, by push_cast; rfl⟩
    have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by dsimp only [Function.comp_apply, one_div]; push_cast; ring
    exact (lt_irrefl (0 : ℝ)) (hcl.mem_of_tendsto htend (.of_forall hmem)).1.1
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  let t₁ : T := ⟨(1 / 4 : ℝ), ⟨by norm_num, (1 / 4 : ℚ), by norm_num⟩⟩
  let t₂ : T := ⟨(1 / 2 : ℝ), ⟨by norm_num, (1 / 2 : ℚ), by norm_num⟩⟩
  have hmeas (t : T) : Measurable (X t) := measurable_id.mul measurable_const
  have hint (a b : T) : Integrable (fun ω : ℝ ↦ |X a ω - X b ω| ^ (2 : ℝ)) P := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ω hω
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_two]
    have hsub : |X a ω - X b ω| ≤ 1 := by
      dsimp [X]; rw [← mul_sub, abs_mul, abs_of_nonneg hω.1]
      have : |(a : ℝ) - (b : ℝ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [a.property.1.1, b.property.1.2], by linarith [a.property.1.2,
          b.property.1.1]⟩
      nlinarith [hω.2, abs_nonneg ((a : ℝ) - (b : ℝ))]
    nlinarith [abs_nonneg (X a ω - X b ω)]
  have hbound (a b : T) :
      ∫ ω, |X a ω - X b ω| ^ (2 : ℝ) ∂P ≤ 1 * |(a : ℝ) - (b : ℝ)| ^ (2 : ℝ) := by
    have hae : ∀ᵐ ω ∂P, |X a ω - X b ω| ^ (2 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| ^ (2 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ω hω
      rw [Real.rpow_two, Real.rpow_two]
      have hle : |X a ω - X b ω| ≤ |(a : ℝ) - (b : ℝ)| := by
        dsimp [X]; rw [← mul_sub, abs_mul, abs_of_nonneg hω.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hω.2
      exact sq_le_sq.mpr (by rwa [abs_abs, abs_abs])
    exact (integral_mono_ae (hint a b) (integrable_const _) hae).trans_eq
      (by rw [integral_const, probReal_univ, one_smul, one_mul])
  obtain ⟨Y, hY_meas, hY_prob, _, _, hY_hold⟩ :=
    exists_holderModification_of_isBounded_integral hT_bdd hmeas two_pos zero_le_one one_lt_two
      hint hbound
  exact ⟨hT_bdd, hT_not_closed, hP_prob, ⟨t₁, t₂, 1, by dsimp [X, t₁, t₂]; norm_num⟩, Y, hY_meas,
    hY_prob, hY_hold⟩

/-- **Unboundedness sharpness (smooth quadratic path on `ℝ`)**: on `T = Set.univ : Set ℝ`, the
smooth map `t ↦ (t : ℝ) ^ 2` satisfies `¬ HolderWith K γ` for every `K γ : ℝ≥0`. -/
theorem not_holderWith_sq_univ (K γ : ℝ≥0) :
    ¬ HolderWith K γ (fun t : (Set.univ : Set ℝ) ↦ (t : ℝ) ^ 2) := by
  intro hH; let s : (Set.univ : Set ℝ) := ⟨(K : ℝ) + 1, trivial⟩
  let t : (Set.univ : Set ℝ) := ⟨(K : ℝ), trivial⟩
  have hle := (holderOnWith_univ.mpr hH).dist_le (x := s) trivial (y := t) trivial
  have h1 : dist s t = 1 := by
    rw [Subtype.dist_eq, Real.dist_eq]; dsimp [s, t]; rw [add_sub_cancel_left, abs_one]
  have h2 : dist ((s : ℝ) ^ 2) ((t : ℝ) ^ 2) = 2 * (K : ℝ) + 1 := by
    rw [Real.dist_eq]; dsimp [s, t]; rw [abs_of_nonneg (by nlinarith [K.coe_nonneg])]; ring
  rw [h1, Real.one_rpow, mul_one, h2] at hle; linarith [K.coe_nonneg]

/-- **Hypothesis sharpness of `Bornology.IsBounded T`**: on `T = Set.univ : Set ℝ` under
`P = volume.restrict [0, 1]`, `X t ω = (t : ℝ)` satisfies `IsKolmogorovProcess X P 4 4 1` globally,
yet admits no `P`-modification `Y` whose paths are globally `(1 / 2)`-Hölder on `T` with positive
`P`-outer-measure. -/
theorem exists_isKolmogorovProcess_univ_not_exists_holderModification :
    let T : Set ℝ := Set.univ; let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    ∃ X : T → ℝ → ℝ, IsProbabilityMeasure P ∧ IsKolmogorovProcess X P 4 4 1 ∧
      ((1 / 2 : ℝ≥0) : ℝ) < (4 - 1) / 4 ∧
      ¬ ∃ Y : T → ℝ → ℝ, IsModification P X Y ∧
        0 < P {ω | ∃ K : ℝ≥0, HolderWith K (1 / 2) (fun t : T ↦ Y t ω)} := by
  intro T P
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  let X : T → ℝ → ℝ := fun t _ ↦ (t : ℝ)
  have hkol : IsKolmogorovProcess X P 4 4 1 := by
    refine IsKolmogorovProcess.mk_of_secondCountableTopology (fun _ ↦ measurable_const)
      (fun s t ↦ ?_) (by norm_num) (by norm_num)
    dsimp only [X]; rw [lintegral_const, measure_univ, mul_one, ENNReal.coe_one, one_mul]; rfl
  refine ⟨X, hP_prob, hkol, by norm_num, fun ⟨Y, hY_mod, hpos⟩ ↦ ?_⟩
  let D : ℕ → T := fun n ↦ ⟨(n : ℝ), trivial⟩
  have hae_all : ∀ᵐ ω ∂P, ∀ n : ℕ, Y (D n) ω = (n : ℝ) :=
    ae_all_iff.mpr fun n ↦ (hY_mod (D n)).mono fun _ hω ↦ hω.symm
  have hsub : {ω | ∃ K : ℝ≥0, HolderWith K (1 / 2) (fun t : T ↦ Y t ω)} ⊆
      {ω | ¬ ∀ n : ℕ, Y (D n) ω = (n : ℝ)} := by
    rintro ω ⟨K, hK⟩ hall; let m : ℕ := ⌈(K : ℝ)⌉₊ + 1
    have hm_pos : 0 < (m : ℝ) := by positivity
    have hm_gt : (K : ℝ) < (m : ℝ) := by dsimp [m]; push_cast; linarith [Nat.le_ceil (K : ℝ)]
    have hle := (holderOnWith_univ.mpr hK).dist_le (x := D (m ^ 2)) trivial (y := D 0) trivial
    have hdY : dist (Y (D (m ^ 2)) ω) (Y (D 0) ω) = (m : ℝ) ^ 2 := by
      rw [hall (m ^ 2), hall 0, Nat.cast_pow, Nat.cast_zero, Real.dist_eq, sub_zero,
        abs_of_nonneg (sq_nonneg _)]
    have hdD : dist (D (m ^ 2)) (D 0) ^ ((1 / 2 : ℝ≥0) : ℝ) = (m : ℝ) := by
      have hd1 : dist (D (m ^ 2)) (D 0) = (m : ℝ) ^ 2 := by
        rw [Subtype.dist_eq, Real.dist_eq]; dsimp [D]
        rw [Nat.cast_pow, Nat.cast_zero, sub_zero, abs_of_nonneg (sq_nonneg _)]
      rw [hd1, show ((1 / 2 : ℝ≥0) : ℝ) = (2 : ℝ)⁻¹ by norm_num, ← Real.rpow_two (m : ℝ),
        ← Real.rpow_mul hm_pos.le, mul_inv_cancel₀ two_ne_zero, Real.rpow_one]
    rw [hdY, hdD] at hle; nlinarith
  exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hae_all))
end WitnessesAndSharpness
end ProbabilityTheory
