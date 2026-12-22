module

public import PaperLib.InformationTheory.ChannelCapacity.CausalState
public import PaperLib.InformationTheory.ChannelCoding.SymmetricCapacity

import PaperLib.InformationTheory.Entropy.Finite.BinaryEntropy
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Causal-State Masking Achievability and Product-Law Additivity

Direct coding theorem for Merhav--Shamai (2007) causal-state masking over discrete memoryless
state-dependent channels $p(y \mid x, s)$ with i.i.d.\ state $S \sim p_S$ observed causally at the
encoder:

- product-law additivity of base-$2$ conditional entropy (`condEntropyRVBits_pi_pair_eq_sum`) and
  mutual information (`condMutualInfoRVBits_pi_pair_eq_sum`) across independent pairs;
- typical-codebook random coding over memoryless block extensions `pmfBlockChannel` with
  simultaneous likelihood-ratio threshold decoding and $\delta$-strong typicality expurgation
  (`exists_stronglyTypical_dmc_codes`, `exists_stronglyTypical_causalEffChannel_codes`);
- operational achievability of every single-letter pair $(R, \Delta_m)$ in the Merhav--Shamai causal
  masking region (`isCausalStateMaskAchievable_of_inCausalMaskRegion`) and its deterministic
  specialization (`isDetCausalStateMaskAchievable_of_inCausalMaskRegion`);
- a nontrivial binary noisy-channel witness (`exists_causalStateMasking_witness`).

## Main declarations

- `InformationTheory.condEntropyRVBits_pi_pair_eq_sum`,
  `InformationTheory.condMutualInfoRVBits_pi_pair_eq_sum`.
- `InformationTheory.exists_stronglyTypical_dmc_codes`,
  `InformationTheory.exists_stronglyTypical_causalEffChannel_codes`.
- `InformationTheory.isCausalStateMaskAchievable_of_inCausalMaskRegion`,
  `InformationTheory.isDetCausalStateMaskAchievable_of_inCausalMaskRegion`.
- `InformationTheory.exists_causalStateMasking_witness`.

## Formalization notes

None.

## References

* Omur Ozel, Aylin Yener, Sennur Ulukus, *State Amplification and Masking While Timely
  Updating*, arXiv:2202.11682 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

private lemma pmf_map_equiv {α β : Type*} (q : PMF α) (e : α ≃ β) (b : β) :
    q.map e b = q (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha; exact ite_eq_right_iff.mpr fun h ↦ absurd (e.eq_symm_apply.mpr h.symm) ha

private lemma pmf_map_fiber_sum {Ω Γ Δ : Type*} [Fintype Δ]
    (q : PMF Ω) (e : Ω ≃ Γ × Δ) (c : Γ) :
    q.map (fun ω ↦ (e ω).1) c = ∑ d : Δ, q (e.symm (c, d)) := by
  rw [show (fun ω ↦ (e ω).1) = Prod.fst ∘ e from rfl, ← PMF.map_comp,
    PMF.map_fst_apply_fintype]
  exact Finset.sum_congr rfl fun d _ ↦ pmf_map_equiv q e (c, d)

/-! ### 1. Product-Law Additivity for Conditional Entropy and Mutual Information -/

section ProductAdditivity

private lemma map_pi_comp_eval {ι : Type*} [Fintype ι] {γ δ : ι → Type*}
    [∀ i, Finite (γ i)] (p : ∀ i, PMF (γ i)) (f : ∀ i, γ i → δ i) :
    (PMF.pi p).map (fun z i ↦ f i (z i)) = PMF.pi fun i ↦ (p i).map (f i) := by
  classical
  have _ : ∀ i, Fintype (γ i) := fun i ↦ Fintype.ofFinite (γ i)
  ext y
  let g : (i : ι) → γ i → ℝ≥0∞ := fun i x ↦ if y i = f i x then p i x else 0
  rw [PMF.map_apply, tsum_fintype, PMF.pi_apply]
  refine Eq.trans (Finset.sum_congr (g := fun z ↦ ∏ i : ι, g i (z i)) rfl fun z _ ↦ ?_) ?_
  · split_ifs with hy
    · simp [g, hy, PMF.pi_apply]
    · obtain ⟨i₀, hi₀⟩ := not_forall.mp (mt funext hy)
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
        (ite_eq_right_iff.mpr fun h ↦ absurd h hi₀)).symm
  · rw [← Fintype.prod_sum g]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [PMF.map_apply, tsum_fintype]

private lemma entropyRVBits_id_eq_pmfEntropyBase {α : Type*} [Fintype α] (q : PMF α) :
    entropyRVBits q id = pmfEntropyBase 2 q := by
  rw [entropyRVBits_def, PMF.map_id, pmfEntropyBase_def, Nat.cast_ofNat, pmfShannonEntropyReal_def]

private lemma entropyRVBits_pi_eq_sum {n : ℕ} {γ : Fin n → Type*} [∀ t, Fintype (γ t)]
    (p : ∀ t : Fin n, PMF (γ t)) :
    entropyRVBits (PMF.pi p) id = ∑ t : Fin n, entropyRVBits (p t) id := by
  rw [entropyRVBits_id_eq_pmfEntropyBase (PMF.pi p), pmfEntropyBase_pi]
  exact Finset.sum_congr rfl fun t _ ↦ (entropyRVBits_id_eq_pmfEntropyBase (p t)).symm

private lemma entropyRVBits_pi_comp_eq_sum {n : ℕ} {γ δ : Fin n → Type*}
    [∀ t, Finite (γ t)] [∀ t, Fintype (δ t)] (p : ∀ t : Fin n, PMF (γ t))
    (f : ∀ t : Fin n, γ t → δ t) :
    entropyRVBits (PMF.pi p) (fun z t ↦ f t (z t)) =
      ∑ t : Fin n, entropyRVBits (p t) (f t) := by
  rw [entropyRVBits_def, map_pi_comp_eval p f, ← PMF.map_id (PMF.pi _), ← entropyRVBits_def,
    entropyRVBits_pi_eq_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [entropyRVBits_def, entropyRVBits_def, PMF.map_id]

private lemma condMutualInfoRVBits_unit_eq {Ω α β : Type*} [Fintype α] [Fintype β]
    (P : PMF Ω) (U : Ω → α) (V : Ω → β) :
    condMutualInfoRVBits P U V (fun _ ↦ ()) = entropyRVBits P U - condEntropyRVBits P U V := by
  rw [condMutualInfoRVBits_eq_cond_sub, condEntropyRVBits_unit_right,
    condEntropyRVBits_equiv_right P (Equiv.prodPUnit β) U (fun ω ↦ (V ω, ())) V (fun _ ↦ rfl)]

/-- Conditional entropy of a product law `PMF.pi q` on paired alphabets decomposes additively as
`∑ t, condEntropyRVBits (q t) Prod.fst Prod.snd`. -/
theorem condEntropyRVBits_pi_pair_eq_sum {n : ℕ} {α β : Fin n → Type*}
    [∀ t, Fintype (α t)] [∀ t, Fintype (β t)] (q : ∀ t : Fin n, PMF (α t × β t)) :
    condEntropyRVBits (PMF.pi q) (fun z t ↦ (z t).1) (fun z t ↦ (z t).2) =
      ∑ t : Fin n, condEntropyRVBits (q t) Prod.fst Prod.snd := by
  let U : (∀ t, α t × β t) → (∀ t, α t) := fun z t ↦ (z t).1
  let V : (∀ t, α t × β t) → (∀ t, β t) := fun z t ↦ (z t).2
  let e : (∀ t, α t) × (∀ t, β t) ≃ (∀ t, α t × β t) :=
    ⟨fun p t ↦ (p.1 t, p.2 t), fun z ↦ (U z, V z), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hjoint : entropyRVBits (PMF.pi q) (fun z ↦ (U z, V z)) =
      ∑ t : Fin n, entropyRVBits (q t) id := by
    rw [entropyRVBits_equiv (PMF.pi q) e (fun z ↦ (U z, V z)) id (fun _ ↦ rfl),
      entropyRVBits_pi_eq_sum]
  have hsnd : entropyRVBits (PMF.pi q) V = ∑ t : Fin n, entropyRVBits (q t) Prod.snd :=
    entropyRVBits_pi_comp_eq_sum q (fun _ ↦ Prod.snd)
  have hchain : condEntropyRVBits (PMF.pi q) U V =
      entropyRVBits (PMF.pi q) (fun z ↦ (U z, V z)) - entropyRVBits (PMF.pi q) V := by
    linarith [entropyRVBits_prod_eq_right (PMF.pi q) U V]
  rw [hchain, hjoint, hsnd, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have ht := entropyRVBits_prod_eq_right (q t) Prod.fst Prod.snd
  rw [show (fun w : α t × β t ↦ (w.1, w.2)) = id from rfl] at ht; linarith

/-- Mutual information of a product law `PMF.pi q` on paired alphabets decomposes additively as
`∑ t, condMutualInfoRVBits (q t) Prod.fst Prod.snd (fun _ ↦ ())`. -/
theorem condMutualInfoRVBits_pi_pair_eq_sum {n : ℕ} {α β : Fin n → Type*}
    [∀ t, Fintype (α t)] [∀ t, Fintype (β t)] (q : ∀ t : Fin n, PMF (α t × β t)) :
    condMutualInfoRVBits (PMF.pi q) (fun z t ↦ (z t).1) (fun z t ↦ (z t).2) (fun _ ↦ ()) =
      ∑ t : Fin n, condMutualInfoRVBits (q t) Prod.fst Prod.snd (fun _ ↦ ()) := by
  have hfst : entropyRVBits (PMF.pi q) (fun z t ↦ (z t).1) =
      ∑ t : Fin n, entropyRVBits (q t) Prod.fst :=
    entropyRVBits_pi_comp_eq_sum q (fun _ ↦ Prod.fst)
  rw [condMutualInfoRVBits_unit_eq, hfst, condEntropyRVBits_pi_pair_eq_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ (condMutualInfoRVBits_unit_eq (q t) Prod.fst Prod.snd).symm

end ProductAdditivity

/-! ### 2. Threshold Sets, Expurgation, and Typical Random Coding -/

section TypicalRandomCoding

private def causalThresholdSet {X Y : Type*} (n : ℕ) (p : PMF X) (W : X → PMF Y) (τ : ℝ) :
    Set ((Fin n → X) × (Fin n → Y)) :=
  {z | (2 : ℝ) ^ τ * (PMF.pi (fun _ : Fin n ↦ p.bind W) z.2).toReal ≤
    (pmfBlockChannel n W z.1 z.2).toReal}

private lemma mem_causalThresholdSet {X Y : Type*} (n : ℕ) (p : PMF X) (W : X → PMF Y) (τ : ℝ)
    {z : (Fin n → X) × (Fin n → Y)} :
    z ∈ causalThresholdSet n p W τ ↔
      (2 : ℝ) ^ τ * (PMF.pi (fun _ : Fin n ↦ p.bind W) z.2).toReal ≤
        (pmfBlockChannel n W z.1 z.2).toReal := Iff.rfl

private lemma avgDecoderErrProb_le_ciSup {α β : Type*} [Fintype β] {M : ℕ}
    (W : α → PMF β) (enc : Fin M → α) (dec : β → Fin M) (hM : 0 < M) :
    avgDecoderErrProb W enc dec ≤ ⨆ m : Fin M, decoderErrProb W enc dec m := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  rw [avgDecoderErrProb_def, div_le_iff₀ (Nat.cast_pos.mpr hM)]
  calc ∑ m : Fin M, decoderErrProb W enc dec m
      ≤ ∑ _m : Fin M, ⨆ k : Fin M, decoderErrProb W enc dec k :=
        Finset.sum_le_sum fun m _ ↦ le_ciSup (Set.finite_range _).bddAbove m
    _ = (⨆ k : Fin M, decoderErrProb W enc dec k) * (M : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

private lemma sum_toReal_mul_comp {Ω β : Type*} [Fintype Ω] [Fintype β]
    (q : PMF Ω) (f : Ω → β) (φ : β → ℝ) :
    (∑ ω : Ω, (q ω).toReal * φ (f ω)) = ∑ b : β, (q.map f b).toReal * φ b := by
  classical
  have hmap : ∀ b : β, (q.map f b).toReal = ∑ ω with f ω = b, (q ω).toReal := fun b ↦ by
    have heq : q.map f b = ∑ ω with f ω = b, q ω := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
      exact Finset.sum_congr rfl fun ω _ ↦ by
        by_cases hfa : f ω = b <;> [simp [hfa]; simp [hfa, Ne.symm hfa]]
    rw [heq, ENNReal.toReal_sum fun ω _ ↦ q.apply_ne_top ω]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun ω _ ↦ Finset.mem_univ (f ω))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hmap b, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ω hω ↦ by rw [(Finset.mem_filter.mp hω).2]

private lemma map_pi_const_eval {X : Type*} [Finite X] {M : ℕ} (p : PMF X) (m : Fin M) :
    (PMF.pi (fun _ : Fin M ↦ p)).map (fun c ↦ c m) = p := by
  have _ : Fintype X := Fintype.ofFinite X
  let e : Fin 1 → Fin M := fun _ ↦ m
  have he : Function.Injective e := fun i j _ ↦ Subsingleton.elim i j
  let eq1 : (Fin 1 → X) ≃ X :=
    ⟨fun w ↦ w 0, fun x _ ↦ x, fun w ↦ funext fun i ↦ congrArg w (Subsingleton.elim _ _),
      fun _ ↦ rfl⟩
  rw [show (fun c : Fin M → X ↦ c m) = eq1 ∘ (fun c (i : Fin 1) ↦ c (e i)) from rfl,
    ← PMF.map_comp, PMF.map_pi_comp_injective (fun _ : Fin M ↦ p) he]
  ext x; rw [pmf_map_equiv _ eq1, PMF.pi_apply, Fintype.prod_unique]; rfl

private lemma map_pi_const_pair {X : Type*} [Finite X] {M : ℕ} (p : PMF X) {m m' : Fin M}
    (hne : m' ≠ m) : (PMF.pi (fun _ : Fin M ↦ p)).map (fun c ↦ (c m, c m')) = p.prod p := by
  have _ : Fintype X := Fintype.ofFinite X
  let e : Bool → Fin M := fun b ↦ if b then m' else m
  have he : Function.Injective e := fun b₁ b₂ h ↦ by
    cases b₁ <;> cases b₂ <;> simp_all [e, hne.symm]
  let eq2 : (Bool → X) ≃ X × X :=
    ⟨fun w ↦ (w false, w true), fun ab b ↦ if b then ab.2 else ab.1,
      fun w ↦ funext fun b ↦ by cases b <;> rfl, fun _ ↦ rfl⟩
  rw [show (fun c : Fin M → X ↦ (c m, c m')) = eq2 ∘ (fun c b ↦ c (e b)) by
      funext c; simp [e, eq2],
    ← PMF.map_comp, PMF.map_pi_comp_injective (fun _ : Fin M ↦ p) he]
  ext ⟨a, b⟩
  rw [pmf_map_equiv _ eq2, PMF.pi_apply, Fintype.prod_bool, PMF.prod_apply, mul_comm]; rfl

private lemma exists_le_of_pmf_expectation_le {α : Type*} [Fintype α] (μ : PMF α)
    {f : α → ℝ} {B : ℝ} (hle : ∑ a : α, (μ a).toReal * f a ≤ B) : ∃ a : α, f a ≤ B := by
  by_contra hall; push Not at hall
  obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  have ha₀_pos : 0 < (μ a₀).toReal :=
    ENNReal.toReal_pos ((μ.mem_support_iff a₀).mp ha₀) (μ.apply_ne_top a₀)
  have hstrict : ∑ a : α, (μ a).toReal * B < ∑ a : α, (μ a).toReal * f a :=
    Finset.sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (hall a).le ENNReal.toReal_nonneg)
      ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (hall a₀) ha₀_pos⟩
  rw [← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul] at hstrict; linarith

private lemma causalThresholdSet_prod_prob_le {X Y : Type*} [Fintype X] [Fintype Y]
    (n : ℕ) (p : PMF X) (W : X → PMF Y) (τ : ℝ) :
    (∑ z : (Fin n → X) × (Fin n → Y),
      (causalThresholdSet n p W τ).indicator
        (fun z ↦ ((PMF.pi fun _ : Fin n ↦ p) z.1).toReal *
          ((PMF.pi fun _ : Fin n ↦ p.bind W) z.2).toReal) z) ≤ (2 : ℝ) ^ (-τ) := by
  set pₙ := PMF.pi fun _ : Fin n ↦ p; set qₙ := PMF.pi fun _ : Fin n ↦ p.bind W
  set A := causalThresholdSet n p W τ
  have hinv : (2 : ℝ) ^ (-τ) * (2 : ℝ) ^ τ = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
  have hterm : ∀ z : (Fin n → X) × (Fin n → Y),
      A.indicator (fun z ↦ (pₙ z.1).toReal * (qₙ z.2).toReal) z ≤
        (2 : ℝ) ^ (-τ) * ((pₙ z.1).toReal * (pmfBlockChannel n W z.1 z.2).toReal) := fun z ↦ by
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz]
      have hq_le : (qₙ z.2).toReal ≤ (2 : ℝ) ^ (-τ) * (pmfBlockChannel n W z.1 z.2).toReal := by
        have hmul := mul_le_mul_of_nonneg_left ((mem_causalThresholdSet n p W τ).mp hz)
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-τ))
        rwa [← mul_assoc, hinv, one_mul] at hmul
      nlinarith [ENNReal.toReal_nonneg (a := pₙ z.1)]
    · rw [Set.indicator_of_notMem hz]
      exact mul_nonneg (Real.rpow_nonneg (by norm_num) (-τ))
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  calc (∑ z, A.indicator (fun z ↦ (pₙ z.1).toReal * (qₙ z.2).toReal) z)
      ≤ ∑ z, (2 : ℝ) ^ (-τ) * ((pₙ z.1).toReal * (pmfBlockChannel n W z.1 z.2).toReal) :=
        Finset.sum_le_sum fun z _ ↦ hterm z
    _ = (2 : ℝ) ^ (-τ) * ∑ x : Fin n → X, (pₙ x).toReal *
          ∑ y : Fin n → Y, (pmfBlockChannel n W x y).toReal := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
        congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [Finset.mul_sum]
    _ = (2 : ℝ) ^ (-τ) := by
        simp_rw [(pmfBlockChannel n W _).sum_toReal_eq_one, mul_one, pₙ.sum_toReal_eq_one, mul_one]

private def effJointPMF {X Y : Type*} (p : PMF X) (W : X → PMF Y) : PMF (X × Y) :=
  p.bind fun x ↦ (W x).map fun y ↦ (x, y)

private lemma effJointPMF_apply {X Y : Type*} (p : PMF X) (W : X → PMF Y) (x : X) (y : Y) :
    effJointPMF p W (x, y) = p x * W x y := by
  classical
  rw [effJointPMF, PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.map_apply, tsum_eq_single y (fun y' hy' ↦ by simp [hy'.symm])]; simp
  · intro x' hx'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hx'.symm], mul_zero]

private lemma map_fst_effJointPMF {X Y : Type*} (p : PMF X) (W : X → PMF Y) :
    (effJointPMF p W).map Prod.fst = p := by
  simp only [effJointPMF, PMF.map_bind, PMF.map_comp]
  simp_rw [show ∀ x, PMF.map (Prod.fst ∘ fun y : Y ↦ (x, y)) (W x) = PMF.pure x from
    fun x ↦ PMF.map_const _ _, PMF.bind_pure]

private lemma map_snd_effJointPMF {X Y : Type*} (p : PMF X) (W : X → PMF Y) :
    (effJointPMF p W).map Prod.snd = p.bind W := by
  rw [effJointPMF, PMF.map_bind]; congr 1; funext x
  rw [PMF.map_comp, show Prod.snd ∘ (fun y : Y ↦ (x, y)) = id from rfl, PMF.map_id]

private def effMutualInfoBits {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (W : X → PMF Y) : ℝ :=
  condMutualInfoRVBits (effJointPMF p W) Prod.fst Prod.snd (fun _ ↦ ())

private def causalInfoDensity {X Y : Type*} (p : PMF X) (W : X → PMF Y) (x : X) (y : Y) : ℝ :=
  Real.logb 2 ((W x y).toReal / ((p.bind W) y).toReal)

private def causalInfoVariance {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (W : X → PMF Y) : ℝ :=
  ∑ z : X × Y, (effJointPMF p W z).toReal *
    (causalInfoDensity p W z.1 z.2 - effMutualInfoBits p W) ^ 2

private lemma toReal_bind_pos_of_pos {X Y : Type*} [Finite X] (p : PMF X) (W : X → PMF Y)
    {x : X} {y : Y} (hpx : 0 < (p x).toReal) (hWxy : 0 < (W x y).toReal) :
    0 < ((p.bind W) y).toReal := by
  have _ : Fintype X := Fintype.ofFinite X
  have hmul_pos : 0 < p x * W x y := pos_iff_ne_zero.mpr (mul_ne_zero
    (fun h ↦ by simp [h] at hpx) (fun h ↦ by simp [h] at hWxy))
  have hle : p x * W x y ≤ (p.bind W) y := by
    rw [PMF.bind_apply, tsum_fintype]
    exact Finset.single_le_sum (f := fun x' ↦ p x' * W x' y) (fun _ _ ↦ bot_le) (Finset.mem_univ x)
  exact ENNReal.toReal_pos (ne_of_gt (hmul_pos.trans_le hle)) ((p.bind W).apply_ne_top y)

private lemma sum_toReal_bind_apply {X Y : Type*} [Fintype X] (p : PMF X) (W : X → PMF Y) (y : Y) :
    ∑ x : X, (p x).toReal * (W x y).toReal = ((p.bind W) y).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (p.apply_ne_top x) ((W x).apply_ne_top y)]
  exact Finset.sum_congr rfl fun x _ ↦ (ENNReal.toReal_mul).symm

private lemma sum_effJointPMF_mul_causalInfoDensity {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (W : X → PMF Y) :
    ∑ z : X × Y, (effJointPMF p W z).toReal * causalInfoDensity p W z.1 z.2 =
      effMutualInfoBits p W := by
  have hnum : (∑ z : X × Y,
      (effJointPMF p W z).toReal * Real.log ((W z.1 z.2).toReal / ((p.bind W) z.2).toReal)) =
      pmfShannonEntropyReal p + pmfShannonEntropyReal (p.bind W) -
        pmfShannonEntropyReal (effJointPMF p W) := by
    have hHX : pmfShannonEntropyReal p =
        ∑ x : X, ∑ y : Y, -(p x).toReal * (W x y).toReal * Real.log (p x).toReal := by
      rw [pmfShannonEntropyReal_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Real.negMulLog_def]; dsimp only
      have h1 : -(p x).toReal * Real.log (p x).toReal =
          (-(p x).toReal * Real.log (p x).toReal) * ∑ y : Y, (W x y).toReal := by
        rw [(W x).sum_toReal_eq_one, mul_one]
      rw [h1, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
    have hHY : pmfShannonEntropyReal (p.bind W) =
        ∑ x : X, ∑ y : Y, -(p x).toReal * (W x y).toReal * Real.log ((p.bind W) y).toReal := by
      rw [pmfShannonEntropyReal_def, Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Real.negMulLog_def]; dsimp only
      rw [← sum_toReal_bind_apply p W y, ← Finset.sum_neg_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    have hHXY : pmfShannonEntropyReal (effJointPMF p W) =
        ∑ x : X, ∑ y : Y, -((p x).toReal * (W x y).toReal *
          Real.log ((p x).toReal * (W x y).toReal)) := by
      rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [effJointPMF_apply, ENNReal.toReal_mul, Real.negMulLog_def]; dsimp only; ring
    rw [Fintype.sum_prod_type, hHX, hHY, hHXY, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [effJointPMF_apply, ENNReal.toReal_mul]
    by_cases hpx : (p x).toReal = 0
    · simp [hpx]
    · by_cases hWxy : (W x y).toReal = 0
      · simp [hWxy]
      · have hq_ne : ((p.bind W) y).toReal ≠ 0 := ne_of_gt (toReal_bind_pos_of_pos p W
          (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpx))
          (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hWxy)))
        rw [Real.log_div hWxy hq_ne, Real.log_mul hpx hWxy]; ring
  rw [effMutualInfoBits, condMutualInfoRVBits_of_subsingleton_cond, entropyRVBits_def,
    entropyRVBits_def, entropyRVBits_def, map_fst_effJointPMF, map_snd_effJointPMF,
    show (effJointPMF p W).map (fun z ↦ (z.1, z.2)) = effJointPMF p W from PMF.map_id _,
    ← add_div, ← sub_div, ← hnum, Finset.sum_div]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [causalInfoDensity, Real.logb, mul_div_assoc]

private lemma pmf_pi_sum_sub_mean_sq {α : Type*} [Fintype α] (n : ℕ) (μ : PMF α) (f : α → ℝ) :
    let m := ∑ a : α, (μ a).toReal * f a
    ∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal *
        (∑ t : Fin n, f (w t) - (n : ℝ) * m) ^ 2 =
      (n : ℝ) * ∑ a : α, (μ a).toReal * (f a - m) ^ 2 := by
  intro m; set μₙ := PMF.pi fun _ : Fin n ↦ μ
  have hzero : ∑ a : α, (μ a).toReal * (f a - m) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul]
    exact sub_self m
  have hdiff : ∀ w : Fin n → α,
      (∑ t : Fin n, f (w t) - (n : ℝ) * m) ^ 2 =
        ∑ t₁ : Fin n, ∑ t₂ : Fin n, (f (w t₁) - m) * (f (w t₂) - m) := fun w ↦ by
    rw [show ∑ t : Fin n, f (w t) - (n : ℝ) * m = ∑ t : Fin n, (f (w t) - m) by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul], sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t₁ _ ↦ Finset.mul_sum _ _ _
  have hpair : ∀ t₁ t₂ : Fin n,
      (∑ w : Fin n → α, (μₙ w).toReal * ((f (w t₁) - m) * (f (w t₂) - m))) =
        if t₁ = t₂ then ∑ a : α, (μ a).toReal * (f a - m) ^ 2 else 0 := fun t₁ t₂ ↦ by
    by_cases h : t₁ = t₂
    · subst h; rw [ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
        sum_toReal_mul_comp μₙ (fun w ↦ w t₁) (fun a ↦ (f a - m) * (f a - m)),
        map_pi_const_eval μ t₁]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [sq]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h,
        sum_toReal_mul_comp μₙ (fun w ↦ (w t₁, w t₂)) (fun ab ↦ (f ab.1 - m) * (f ab.2 - m)),
        map_pi_const_pair μ (Ne.symm h), Fintype.sum_prod_type]
      simp_rw [PMF.prod_apply, ENNReal.toReal_mul]
      calc ∑ a : α, ∑ b : α, (μ a).toReal * (μ b).toReal * ((f a - m) * (f b - m))
          = (∑ a : α, (μ a).toReal * (f a - m)) * (∑ b : α, (μ b).toReal * (f b - m)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
        _ = 0 := by rw [hzero, zero_mul]
  simp_rw [hdiff, Finset.mul_sum]; rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  simp only [hpair, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact Finset.mul_sum _ _ _

private lemma causalThresholdSet_compl_prob_le_chebyshev {X Y : Type*} [Fintype X] [Fintype Y]
    {n : ℕ} (hn : 1 ≤ n) (p : PMF X) (W : X → PMF Y) {δ : ℝ} (hδ : 0 < δ) :
    (∑ z : (Fin n → X) × (Fin n → Y),
      (causalThresholdSet n p W ((n : ℝ) * (effMutualInfoBits p W - δ)))ᶜ.indicator
        (fun z ↦ ((PMF.pi fun _ : Fin n ↦ p) z.1).toReal *
          (pmfBlockChannel n W z.1 z.2).toReal) z) ≤
      causalInfoVariance p W / ((n : ℝ) * δ ^ 2) := by
  set I := effMutualInfoBits p W; set μ := effJointPMF p W; set μₙ := PMF.pi fun _ : Fin n ↦ μ
  set A := causalThresholdSet n p W ((n : ℝ) * (I - δ))
  let eXY : (Fin n → X) × (Fin n → Y) ≃ (Fin n → X × Y) :=
    ⟨fun z t ↦ (z.1 t, z.2 t), fun w ↦ (fun t ↦ (w t).1, fun t ↦ (w t).2), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hprob : ∀ z : (Fin n → X) × (Fin n → Y),
      ((PMF.pi fun _ : Fin n ↦ p) z.1).toReal * (pmfBlockChannel n W z.1 z.2).toReal =
        (μₙ (eXY z)).toReal := fun z ↦ by
    rw [PMF.pi_apply, pmfBlockChannel_apply_word, PMF.pi_apply, ← ENNReal.toReal_mul,
      ← Finset.prod_mul_distrib]
    congr 1; exact Finset.prod_congr rfl fun t _ ↦ (effJointPMF_apply p W (z.1 t) (z.2 t)).symm
  have hsq_le : ∀ z : (Fin n → X) × (Fin n → Y),
      Aᶜ.indicator (fun z ↦ (μₙ (eXY z)).toReal * ((n : ℝ) * δ) ^ 2) z ≤
        (μₙ (eXY z)).toReal *
          (∑ t : Fin n, causalInfoDensity p W (z.1 t) (z.2 t) - (n : ℝ) * I) ^ 2 := fun z ↦ by
    by_cases hz : z ∈ Aᶜ
    · rw [Set.indicator_of_mem hz]
      by_cases hzero : (μₙ (eXY z)).toReal = 0
      · simp [hzero]
      · have hpos : 0 < (μₙ (eXY z)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hzero)
        have hcoord : ∀ t : Fin n, 0 < (W (z.1 t) (z.2 t)).toReal ∧
            0 < ((p.bind W) (z.2 t)).toReal := fun t ↦ by
          have hμt : 0 < (p (z.1 t)).toReal * (W (z.1 t) (z.2 t)).toReal := by
            by_contra hle; push Not at hle
            have h0 : (μ (z.1 t, z.2 t)).toReal = 0 := by
              rw [effJointPMF_apply, ENNReal.toReal_mul]
              exact le_antisymm hle (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            exact hzero (by
              rw [PMF.pi_apply, ENNReal.toReal_prod]
              exact Finset.prod_eq_zero (Finset.mem_univ t) h0)
          exact ⟨pos_of_mul_pos_right hμt ENNReal.toReal_nonneg,
            toReal_bind_pos_of_pos p W (pos_of_mul_pos_left hμt ENNReal.toReal_nonneg)
              (pos_of_mul_pos_right hμt ENNReal.toReal_nonneg)⟩
        have hlt := not_le.mp ((mem_causalThresholdSet n p W _).not.mp hz)
        have hq_pos : 0 < (PMF.pi (fun _ : Fin n ↦ p.bind W) z.2).toReal := by
          rw [PMF.pi_apply, ENNReal.toReal_prod]; exact Finset.prod_pos fun t _ ↦ (hcoord t).2
        have hW_pos : 0 < (pmfBlockChannel n W z.1 z.2).toReal := by
          rw [toReal_pmfBlockChannel_apply]
          exact Finset.prod_pos fun t _ ↦ (hcoord t).1
        have hlog_lt : Real.logb 2 ((pmfBlockChannel n W z.1 z.2).toReal /
            (PMF.pi (fun _ : Fin n ↦ p.bind W) z.2).toReal) < (n : ℝ) * (I - δ) := by
          have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (div_pos hW_pos hq_pos)
            ((div_lt_iff₀ hq_pos).mpr hlt)
          rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at h
        have hsum_eq : Real.logb 2 ((pmfBlockChannel n W z.1 z.2).toReal /
            (PMF.pi (fun _ : Fin n ↦ p.bind W) z.2).toReal) =
            ∑ t : Fin n, causalInfoDensity p W (z.1 t) (z.2 t) := by
          rw [toReal_pmfBlockChannel_apply, PMF.pi_apply, ENNReal.toReal_prod,
            ← Finset.prod_div_distrib, Real.logb, Real.log_prod fun t _ ↦
              ne_of_gt (div_pos (hcoord t).1 (hcoord t).2), Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ ↦ rfl
        have hsq : ((n : ℝ) * δ) ^ 2 ≤
            (∑ t : Fin n, causalInfoDensity p W (z.1 t) (z.2 t) - (n : ℝ) * I) ^ 2 := by
          nlinarith [mul_nonneg (Nat.cast_nonneg n) hδ.le]
        exact mul_le_mul_of_nonneg_left hsq hpos.le
    · rw [Set.indicator_of_notMem hz]; exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcheb : (∑ z : (Fin n → X) × (Fin n → Y),
      Aᶜ.indicator (fun z ↦ (μₙ (eXY z)).toReal) z) * ((n : ℝ) * δ) ^ 2 ≤
      (n : ℝ) * causalInfoVariance p W := by
    calc (∑ z, Aᶜ.indicator (fun z ↦ (μₙ (eXY z)).toReal) z) * ((n : ℝ) * δ) ^ 2
        = ∑ z, Aᶜ.indicator (fun z ↦ (μₙ (eXY z)).toReal * ((n : ℝ) * δ) ^ 2) z := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ ↦ by by_cases hz : z ∈ Aᶜ <;> simp [hz]
      _ ≤ ∑ z, (μₙ (eXY z)).toReal *
            (∑ t : Fin n, causalInfoDensity p W (z.1 t) (z.2 t) - (n : ℝ) * I) ^ 2 :=
          Finset.sum_le_sum fun z _ ↦ hsq_le z
      _ = ∑ w : Fin n → X × Y, (μₙ w).toReal *
            (∑ t : Fin n, causalInfoDensity p W (w t).1 (w t).2 - (n : ℝ) * I) ^ 2 :=
          eXY.sum_comp fun w ↦ (μₙ w).toReal *
            (∑ t : Fin n, causalInfoDensity p W (w t).1 (w t).2 - (n : ℝ) * I) ^ 2
      _ = (n : ℝ) * causalInfoVariance p W := by
          have hvar := pmf_pi_sum_sub_mean_sq n μ (fun xy ↦ causalInfoDensity p W xy.1 xy.2)
          dsimp only at hvar
          rwa [sum_effJointPMF_mul_causalInfoDensity p W] at hvar
  have hsum_eq : (∑ z : (Fin n → X) × (Fin n → Y),
      Aᶜ.indicator (fun z ↦ ((PMF.pi fun _ : Fin n ↦ p) z.1).toReal *
        (pmfBlockChannel n W z.1 z.2).toReal) z) =
      ∑ z, Aᶜ.indicator (fun z ↦ (μₙ (eXY z)).toReal) z :=
    Finset.sum_congr rfl fun z _ ↦ by
      by_cases hz : z ∈ Aᶜ
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, hprob]
      · simp [hz]
  rw [hsum_eq, le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hδ))]
  exact le_of_mul_le_mul_right (show _ * ((n : ℝ) * δ ^ 2) * (n : ℝ) ≤
    causalInfoVariance p W * (n : ℝ) by linarith) hn_pos

private def typicalThresholdCode {X Y : Type*} {n M : ℕ} (hM : 0 < M) (p : PMF X)
    (W : X → PMF Y) (τ : ℝ) (c : Fin M → (Fin n → X)) : (Fin n → Y) → Fin M := fun y ↦ by
  classical
  exact if h : ∃ m : Fin M, (c m, y) ∈ causalThresholdSet n p W τ ∧
      ∀ m' : Fin M, (c m', y) ∈ causalThresholdSet n p W τ → m' = m
    then Classical.choose h else ⟨0, hM⟩

private lemma expected_typicalThresholdCode_le {X Y : Type*} [Fintype X] [Fintype Y]
    (n : ℕ) {M : ℕ} (hM : 0 < M) (p : PMF X) (W : X → PMF Y) (τ : ℝ) (m : Fin M) :
    (∑ c : Fin M → (Fin n → X),
      (PMF.pi (fun _ : Fin M ↦ PMF.pi fun _ : Fin n ↦ p) c).toReal *
        decoderErrProb (pmfBlockChannel n W) c (typicalThresholdCode hM p W τ c) m) ≤
      (∑ z : (Fin n → X) × (Fin n → Y),
        (causalThresholdSet n p W τ)ᶜ.indicator
          (fun z ↦ ((PMF.pi fun _ : Fin n ↦ p) z.1).toReal *
            (pmfBlockChannel n W z.1 z.2).toReal) z) +
        (M : ℝ) * (2 : ℝ) ^ (-τ) := by
  classical
  set pₙ := PMF.pi fun _ : Fin n ↦ p; set qₙ := PMF.pi fun _ : Fin n ↦ p.bind W
  set codePMF := PMF.pi fun _ : Fin M ↦ pₙ; set A := causalThresholdSet n p W τ
  let oneFn : ((Fin n → X) × (Fin n → Y)) → ℝ := fun _ ↦ 1
  set Pmiss : ℝ :=
    ∑ z, Aᶜ.indicator (fun z ↦ (pₙ z.1).toReal * (pmfBlockChannel n W z.1 z.2).toReal) z
  set g_c := typicalThresholdCode hM p W τ
  have hdec_union : ∀ c y, (if g_c c y = m then (0 : ℝ) else 1) ≤
      Aᶜ.indicator oneFn (c m, y) + ∑ m' ∈ Finset.univ.erase m, A.indicator oneFn (c m', y) :=
    fun c y ↦ by
      split_ifs with heq
      · exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      · by_cases hcmy : (c m, y) ∈ A
        · have hex_other : ∃ m' ∈ Finset.univ.erase m, (c m', y) ∈ A := by
            by_contra hno; push Not at hno
            have huniq : ∃ k : Fin M, (c k, y) ∈ A ∧ ∀ m' : Fin M, (c m', y) ∈ A → m' = k :=
              ⟨m, hcmy, fun m' hm' ↦ by_contra fun hne ↦
                hno m' (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m'⟩) hm'⟩
            have hdec_eq : g_c c y = Classical.choose huniq := by
              dsimp [g_c, typicalThresholdCode]; split_ifs with h
              · rfl
              · exact absurd huniq h
            exact heq (hdec_eq.trans ((Classical.choose_spec huniq).2 m hcmy).symm)
          obtain ⟨m₁, hm₁_mem, hm₁_A⟩ := hex_other
          have h1 : (1 : ℝ) ≤ ∑ m' ∈ Finset.univ.erase m, A.indicator oneFn (c m', y) :=
            (show (1 : ℝ) = A.indicator oneFn (c m₁, y) by simp [oneFn, hm₁_A]).trans_le <|
              Finset.single_le_sum (f := fun m' : Fin M ↦ A.indicator oneFn (c m', y))
                (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hm₁_mem
          linarith [Set.indicator_nonneg (s := Aᶜ) (f := oneFn) (fun _ _ ↦ zero_le_one) (c m, y)]
        · have h1 : Aᶜ.indicator oneFn (c m, y) = 1 := Set.indicator_of_mem hcmy oneFn
          linarith [Finset.sum_nonneg (s := Finset.univ.erase m) fun m' _ ↦
            Set.indicator_nonneg (s := A) (f := oneFn) (fun _ _ ↦ zero_le_one) (c m', y)]
  have hpt : ∀ c, decoderErrProb (pmfBlockChannel n W) c (g_c c) m ≤
      (∑ y, Aᶜ.indicator (fun z ↦ (pmfBlockChannel n W (c m) z.2).toReal) (c m, y)) +
        ∑ m' ∈ Finset.univ.erase m, ∑ y,
          A.indicator (fun _ ↦ (pmfBlockChannel n W (c m) y).toReal) (c m', y) := fun c ↦ by
    rw [decoderErrProb_def]
    calc (∑ y, if g_c c y = m then 0 else (pmfBlockChannel n W (c m) y).toReal)
        ≤ ∑ y, (pmfBlockChannel n W (c m) y).toReal * (Aᶜ.indicator oneFn (c m, y) +
            ∑ m' ∈ Finset.univ.erase m, A.indicator oneFn (c m', y)) :=
          Finset.sum_le_sum fun y _ ↦ by
            have hmul := mul_le_mul_of_nonneg_left (hdec_union c y)
              (ENNReal.toReal_nonneg (a := pmfBlockChannel n W (c m) y))
            split_ifs at hmul ⊢ <;> linarith
      _ = _ := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
          · exact Finset.sum_congr rfl fun y _ ↦ by by_cases h : (c m, y) ∈ Aᶜ <;> simp [oneFn, h]
          · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m' _ ↦
              Finset.sum_congr rfl fun y _ ↦ by by_cases h : (c m', y) ∈ A <;> simp [oneFn, h]
  have hexp_le : (∑ c, (codePMF c).toReal *
        decoderErrProb (pmfBlockChannel n W) c (g_c c) m) ≤
      (∑ c, (codePMF c).toReal *
        ∑ y, Aᶜ.indicator (fun z ↦ (pmfBlockChannel n W (c m) z.2).toReal) (c m, y)) +
      ∑ m' ∈ Finset.univ.erase m, ∑ c, (codePMF c).toReal *
        ∑ y, A.indicator (fun _ ↦ (pmfBlockChannel n W (c m) y).toReal) (c m', y) :=
    (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hpt c) ENNReal.toReal_nonneg).trans_eq
      (by simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1; rw [Finset.sum_comm])
  have hterm1 : (∑ c, (codePMF c).toReal *
      ∑ y, Aᶜ.indicator (fun z ↦ (pmfBlockChannel n W (c m) z.2).toReal) (c m, y)) = Pmiss := by
    rw [sum_toReal_mul_comp codePMF (fun c ↦ c m)
      (fun x ↦ ∑ y, Aᶜ.indicator (fun z ↦ (pmfBlockChannel n W x z.2).toReal) (x, y)),
      show codePMF.map (fun c ↦ c m) = pₙ from map_pi_const_eval pₙ m]
    dsimp [Pmiss]; rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).trans <|
      Finset.sum_congr rfl fun y _ ↦ by by_cases h : (x, y) ∈ Aᶜ <;> simp [h]
  have hq_marg : ∀ y : Fin n → Y,
      ∑ xm : Fin n → X, (pₙ xm).toReal * (pmfBlockChannel n W xm y).toReal = (qₙ y).toReal :=
    fun y ↦ by
      have h1 : ∀ xm, (pₙ xm).toReal * (pmfBlockChannel n W xm y).toReal =
          ∏ t : Fin n, (p (xm t)).toReal * (W (xm t) (y t)).toReal := fun xm ↦ by
        rw [PMF.pi_apply, pmfBlockChannel_apply_word, ENNReal.toReal_prod, ENNReal.toReal_prod,
          ← Finset.prod_mul_distrib]
      simp_rw [h1, ← Fintype.prod_sum fun t x_t ↦ (p x_t).toReal * (W x_t (y t)).toReal]
      rw [PMF.pi_apply, ENNReal.toReal_prod]
      exact Finset.prod_congr rfl fun t _ ↦ sum_toReal_bind_apply p W (y t)
  have hsum2 : (∑ m' ∈ Finset.univ.erase m, ∑ c, (codePMF c).toReal *
      ∑ y, A.indicator (fun _ ↦ (pmfBlockChannel n W (c m) y).toReal) (c m', y)) ≤
      (M : ℝ) * (2 : ℝ) ^ (-τ) := by
    refine (Finset.sum_le_sum fun m' hm' ↦ ?_).trans_eq
      (by simp only [Finset.sum_const, nsmul_eq_mul] :
        (∑ _m' ∈ Finset.univ.erase m, (2 : ℝ) ^ (-τ)) =
          ((Finset.univ.erase m).card : ℝ) * (2 : ℝ) ^ (-τ)) |>.trans <|
        mul_le_mul_of_nonneg_right (by exact_mod_cast
          (Finset.card_le_univ (Finset.univ.erase m)).trans_eq (Fintype.card_fin M))
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-τ))
    rw [sum_toReal_mul_comp codePMF (fun c ↦ (c m, c m'))
      (fun z ↦ ∑ y, A.indicator (fun _ ↦ (pmfBlockChannel n W z.1 y).toReal) (z.2, y)),
      map_pi_const_pair pₙ (Finset.mem_erase.mp hm').1, Fintype.sum_prod_type, Finset.sum_comm]
    have hle : ∑ xm', ∑ y, A.indicator (fun z ↦ (pₙ z.1).toReal * (qₙ z.2).toReal) (xm', y) ≤
        (2 : ℝ) ^ (-τ) := by
      simpa only [Fintype.sum_prod_type] using causalThresholdSet_prod_prob_le n p W τ
    refine (Finset.sum_congr rfl fun xm' _ ↦ ?_).trans_le hle
    · simp_rw [PMF.prod_apply, ENNReal.toReal_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ by
        by_cases hA : (xm', y) ∈ A
        · simp only [hA, Set.indicator_of_mem]
          rw [← hq_marg y, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · simp [hA]
  linarith

private lemma exists_stronglyTypical_code_err_le {X Y : Type*} [Fintype X] [Fintype Y]
    (n : ℕ) {M : ℕ} (hM : 1 ≤ M) (p : PMF X) (W : X → PMF Y) (τ δ : ℝ)
    (hsmall :
      (∑ z : (Fin n → X) × (Fin n → Y),
        (causalThresholdSet n p W τ)ᶜ.indicator
          (fun z ↦ ((PMF.pi fun _ : Fin n ↦ p) z.1).toReal *
            (pmfBlockChannel n W z.1 z.2).toReal) z) +
        (2 * (M : ℝ)) * (2 : ℝ) ^ (-τ) +
        ((PMF.pi fun _ : Fin n ↦ p).toOuterMeasure (stronglyTypicalSet p n δ)ᶜ).toReal <
      1 / 4) :
    ∃ (enc : Fin M → (Fin n → X)) (dec : (Fin n → Y) → Fin M),
      (∀ m : Fin M, enc m ∈ stronglyTypicalSet p n δ) ∧
      ∀ m : Fin M, decoderErrProb (pmfBlockChannel n W) enc dec m ≤ 4 * (
        (∑ z : (Fin n → X) × (Fin n → Y),
          (causalThresholdSet n p W τ)ᶜ.indicator
            (fun z ↦ ((PMF.pi fun _ : Fin n ↦ p) z.1).toReal *
              (pmfBlockChannel n W z.1 z.2).toReal) z) +
        (2 * (M : ℝ)) * (2 : ℝ) ^ (-τ) +
        ((PMF.pi fun _ : Fin n ↦ p).toOuterMeasure (stronglyTypicalSet p n δ)ᶜ).toReal) := by
  classical
  have h2M_pos : 0 < 2 * M := by omega
  set pₙ := PMF.pi fun _ : Fin n ↦ p; set T := stronglyTypicalSet p n δ
  set Pmiss := ∑ z, (causalThresholdSet n p W τ)ᶜ.indicator
    (fun z ↦ (pₙ z.1).toReal * (pmfBlockChannel n W z.1 z.2).toReal) z
  set Ptyp := (pₙ.toOuterMeasure Tᶜ).toReal
  set B := Pmiss + (2 * (M : ℝ)) * (2 : ℝ) ^ (-τ) + Ptyp
  have hB_nn : 0 ≤ B := add_nonneg (add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _)
    (mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) _))) ENNReal.toReal_nonneg
  set codePMF := PMF.pi fun _ : Fin (2 * M) ↦ pₙ; set g_c := typicalThresholdCode h2M_pos p W τ
  let pen : (Fin (2 * M) → (Fin n → X)) → Fin (2 * M) → ℝ := fun c m ↦
    decoderErrProb (pmfBlockChannel n W) c (g_c c) m + if c m ∈ T then 0 else 1
  have hpen_exp : ∀ m : Fin (2 * M), ∑ c, (codePMF c).toReal * pen c m ≤ B := fun m ↦ by
    have h1 := expected_typicalThresholdCode_le n h2M_pos p W τ m
    rw [Nat.cast_mul, Nat.cast_ofNat] at h1
    have h2 : (∑ c, (codePMF c).toReal * (if c m ∈ T then (0 : ℝ) else 1)) = Ptyp := by
      rw [sum_toReal_mul_comp codePMF (fun c ↦ c m) (fun x ↦ if x ∈ T then (0 : ℝ) else 1),
        map_pi_const_eval pₙ m]; dsimp [Ptyp]; rw [PMF.toReal_toOuterMeasure_apply_fintype]
      exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ T <;> simp [hx]
    simp_rw [pen, mul_add, Finset.sum_add_distrib]; linarith
  have havg_exp : (∑ c, (codePMF c).toReal *
      ((∑ m : Fin (2 * M), pen c m) / (2 * (M : ℝ)))) ≤ B := by
    have hc : ∀ c, (codePMF c).toReal * ((∑ m : Fin (2 * M), pen c m) / (2 * (M : ℝ))) =
        (∑ m : Fin (2 * M), (codePMF c).toReal * pen c m) / (2 * (M : ℝ)) := fun c ↦ by
      rw [← mul_div_assoc, Finset.mul_sum]
    simp_rw [hc, ← Finset.sum_div]
    rw [Finset.sum_comm, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * M)]
    refine (Finset.sum_le_sum fun m _ ↦ hpen_exp m).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_ofNat, nsmul_eq_mul]; ring
  obtain ⟨c₀, hc₀⟩ := exists_le_of_pmf_expectation_le codePMF havg_exp
  have hsum_c₀ : ∑ m : Fin (2 * M), pen c₀ m ≤ (2 * (M : ℝ)) * B :=
    ((div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (M : ℝ))).mp hc₀).trans_eq (mul_comm _ _)
  let G : Finset (Fin (2 * M)) := Finset.univ.filter fun m ↦ pen c₀ m ≤ 4 * B
  have hG_card : M ≤ G.card := by
    by_contra hlt; push Not at hlt
    let Bad := Finset.univ.filter fun m : Fin (2 * M) ↦ ¬ pen c₀ m ≤ 4 * B
    have hpart : G.card + Bad.card = 2 * M := by
      simpa [G, Bad, Fintype.card_fin] using Finset.card_filter_add_card_filter_not
        (p := fun m : Fin (2 * M) ↦ pen c₀ m ≤ 4 * B) (s := Finset.univ)
    have hBad_gt : M < Bad.card := by omega
    have hsum_gt : (Bad.card : ℝ) * (4 * B) < ∑ m ∈ Bad, pen c₀ m := by
      rw [show (Bad.card : ℝ) * (4 * B) = ∑ _m ∈ Bad, 4 * B by simp]
      exact Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) fun m hm ↦
        not_le.mp (Finset.mem_filter.mp hm).2
    have hsum_le : (∑ m ∈ Bad, pen c₀ m) ≤ (2 * (M : ℝ)) * B :=
      (Finset.sum_le_univ_sum_of_nonneg fun m ↦
        add_nonneg (decoderErrProb_nonneg _ _ _ m) (by split_ifs <;> norm_num)).trans hsum_c₀
    nlinarith [hB_nn, (show (M : ℝ) ≤ Bad.card by exact_mod_cast hBad_gt.le)]
  obtain ⟨S, hSG, hScard⟩ := Finset.exists_subset_card_eq hG_card
  let e := (S.equivFinOfCardEq hScard).symm; let ι : Fin M → Fin (2 * M) := fun k ↦ (e k).val
  have hι_inj : Function.Injective ι := fun _ _ h ↦ e.injective (Subtype.ext h)
  let enc : Fin M → (Fin n → X) := fun k ↦ c₀ (ι k)
  let dec : (Fin n → Y) → Fin M := fun y ↦
    if h : ∃ k : Fin M, ι k = g_c c₀ y then Classical.choose h else ⟨0, hM⟩
  have hgood : ∀ k : Fin M, c₀ (ι k) ∈ T ∧
      decoderErrProb (pmfBlockChannel n W) c₀ (g_c c₀) (ι k) ≤ 4 * B :=
    fun k ↦ by
      have hmem : pen c₀ (ι k) ≤ 4 * B := (Finset.mem_filter.mp (hSG (e k).property)).2
      have hlt1 : pen c₀ (ι k) < 1 := hmem.trans_lt (by linarith)
      have hcT : c₀ (ι k) ∈ T := by_contra fun hnot ↦ by
        have hge1 : 1 ≤ pen c₀ (ι k) := by
          dsimp [pen]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
          linarith [decoderErrProb_nonneg (pmfBlockChannel n W) c₀ (g_c c₀) (ι k)]
        linarith
      exact ⟨hcT, by dsimp [pen] at hmem; simpa [hcT] using hmem⟩
  refine ⟨enc, dec, fun k ↦ (hgood k).1, fun k ↦ ?_⟩
  refine (?_ : decoderErrProb (pmfBlockChannel n W) enc dec k ≤
      decoderErrProb (pmfBlockChannel n W) c₀ (g_c c₀) (ι k)).trans
    (hgood k).2
  rw [decoderErrProb_def, decoderErrProb_def]; refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases h1 : dec y = k
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
  · by_cases h2 : g_c c₀ y = ι k
    · exfalso
      have hex : ∃ k' : Fin M, ι k' = g_c c₀ y := ⟨k, h2.symm⟩
      have hdec_eq : dec y = Classical.choose hex := by dsimp [dec]; split_ifs; rfl
      exact h1 (hdec_eq.trans (hι_inj ((Classical.choose_spec hex).trans h2)))
    · simp only [h1, h2, ↓reduceIte]; rfl

/-- **Strongly typical DMC random coding**: for any input law `p : PMF X`, discrete memoryless
channel `W : X → PMF Y`, rate `R_tot < I_2(X; Y)`, typicality tolerance `δ > 0`, and
codebook-size sequence `1 ≤ M_tot n ≤ c · 2^{n R_tot}`, there exist encoders and decoders
achieving vanishing maximum per-message decoding error probability over `pmfBlockChannel n W`
with all codewords eventually `δ`-strongly typical. -/
theorem exists_stronglyTypical_dmc_codes {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (W : X → PMF Y) {R_tot δ c : ℝ}
    (hR_lt : R_tot < condMutualInfoRVBits
      (p.bind fun x ↦ (W x).map fun y ↦ (x, y)) Prod.fst Prod.snd (fun _ ↦ ()))
    (hδ : 0 < δ) (M_tot : ℕ → ℕ) (hM1 : ∀ n, 1 ≤ M_tot n)
    (hM_le : ∀ n, (M_tot n : ℝ) ≤ c * (2 : ℝ) ^ ((n : ℝ) * R_tot)) :
    ∃ (enc : ∀ n, Fin (M_tot n) → (Fin n → X))
      (dec : ∀ n, (Fin n → Y) → Fin (M_tot n)),
      Tendsto (fun n ↦ ⨆ j : Fin (M_tot n),
        decoderErrProb (pmfBlockChannel n W) (enc n) (dec n) j) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ j : Fin (M_tot n), enc n j ∈ stronglyTypicalSet p n δ := by
  classical
  have hI_lt : R_tot < effMutualInfoBits p W := hR_lt
  set δ_ch := (effMutualInfoBits p W - R_tot) / 2
  have hδ_ch : 0 < δ_ch := by dsimp [δ_ch]; linarith
  set γ := effMutualInfoBits p W - δ_ch
  have hγ_eq : γ = R_tot + δ_ch := by dsimp [γ, δ_ch]; ring
  let Pmiss : ℕ → ℝ := fun n ↦ ∑ z,
    (causalThresholdSet n p W ((n : ℝ) * γ))ᶜ.indicator
      (fun z ↦ ((PMF.pi fun _ : Fin n ↦ p) z.1).toReal *
        (pmfBlockChannel n W z.1 z.2).toReal) z
  let Ptyp : ℕ → ℝ := fun n ↦
    ((PMF.pi fun _ : Fin n ↦ p).toOuterMeasure (stronglyTypicalSet p n δ)ᶜ).toReal
  let B : ℕ → ℝ := fun n ↦
    Pmiss n + (2 * (M_tot n : ℝ)) * (2 : ℝ) ^ (-((n : ℝ) * γ)) + Ptyp n
  have hPmiss_tend : Tendsto Pmiss atTop (𝓝 0) := by
    have hrhs : Tendsto (fun n : ℕ ↦ (causalInfoVariance p W / δ_ch ^ 2) * (1 / (n : ℝ)))
        atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_const_nhds (x := causalInfoVariance p W / δ_ch ^ 2)).mul
        tendsto_one_div_atTop_nhds_zero_nat
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _)
      ?_ hrhs
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (causalThresholdSet_compl_prob_le_chebyshev hn p W hδ_ch).trans_eq
      (by rw [div_mul_div_comm, mul_one, mul_comm (n : ℝ)])
  have hpow_tend : Tendsto (fun n ↦ (2 * (M_tot n : ℝ)) * (2 : ℝ) ^ (-((n : ℝ) * γ)))
      atTop (𝓝 0) := by
    have hpow_lt1 : (2 : ℝ) ^ (-δ_ch) < 1 := by
      have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (neg_lt_zero.mpr hδ_ch)
      rw [Real.rpow_zero] at h; exact h
    have hrhs : Tendsto (fun n : ℕ ↦ (2 * c) * ((2 : ℝ) ^ (-δ_ch)) ^ n) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := 2 * c)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _) hpow_lt1)
      rw [mul_zero] at h; exact h
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) _))
      (Filter.Eventually.of_forall fun n ↦ ?_) hrhs
    calc (2 * (M_tot n : ℝ)) * (2 : ℝ) ^ (-((n : ℝ) * γ))
        ≤ 2 * (c * (2 : ℝ) ^ ((n : ℝ) * R_tot)) * (2 : ℝ) ^ (-((n : ℝ) * γ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hM_le n) (by norm_num : (0 : ℝ) ≤ 2))
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      _ = (2 * c) * ((2 : ℝ) ^ ((n : ℝ) * R_tot) * (2 : ℝ) ^ (-((n : ℝ) * γ))) := by ring
      _ = (2 * c) * ((2 : ℝ) ^ (-δ_ch)) ^ n := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hγ_eq,
            show (n : ℝ) * R_tot + -((n : ℝ) * (R_tot + δ_ch)) = (-δ_ch) * (n : ℝ) by ring,
            Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hPtyp_tend : Tendsto Ptyp atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_toOuterMeasure_stronglyTypicalSet_pi_const p hδ)
    rw [sub_self] at hsub; exact hsub.congr fun n ↦ (PMF.toReal_toOuterMeasure_compl _ _).symm
  have hB_tend : Tendsto B atTop (𝓝 0) := by
    have h := (hPmiss_tend.add hpow_tend).add hPtyp_tend
    rw [add_zero, add_zero] at h; exact h
  obtain ⟨x₀, _⟩ := p.support_nonempty
  have hex_code : ∀ n : ℕ, ∃ (enc : Fin (M_tot n) → (Fin n → X))
      (dec : (Fin n → Y) → Fin (M_tot n)), B n < 1 / 4 →
      (∀ j : Fin (M_tot n), enc j ∈ stronglyTypicalSet p n δ) ∧
      ∀ j : Fin (M_tot n), decoderErrProb (pmfBlockChannel n W) enc dec j ≤ 4 * B n :=
    fun n ↦ by
      by_cases hn : B n < 1 / 4
      · obtain ⟨enc, dec, htyp, herr⟩ :=
          exists_stronglyTypical_code_err_le n (hM1 n) p W ((n : ℝ) * γ) δ hn
        exact ⟨enc, dec, fun _ ↦ ⟨htyp, herr⟩⟩
      · exact ⟨fun _ _ ↦ x₀, fun _ ↦ ⟨0, hM1 n⟩, fun h ↦ absurd h hn⟩
  choose enc dec hcode using hex_code
  have hev : ∀ᶠ n in atTop, B n < 1 / 4 :=
    hB_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  refine ⟨enc, dec, ?_, ?_⟩
  · have h4B_tend : Tendsto (fun n ↦ 4 * B n) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (4 : ℝ))).mul hB_tend
      rw [mul_zero] at h; exact h
    refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ by
        refine (decoderErrProb_nonneg
          (pmfBlockChannel n W) (enc n) (dec n) ⟨0, hM1 n⟩).trans ?_
        exact le_ciSup (Set.finite_range _).bddAbove (⟨0, hM1 n⟩ : Fin (M_tot n)))
      (by
        filter_upwards [hev] with n hn
        have _ : Nonempty (Fin (M_tot n)) := Fin.pos_iff_nonempty.mp (hM1 n)
        exact (ciSup_le_iff (Set.finite_range _).bddAbove).mpr (hcode n hn).2)
      h4B_tend
  · filter_upwards [hev] with n hn; exact (hcode n hn).1

end TypicalRandomCoding

/-! ### 3. Merhav–Shamai Causal-State Masking Achievability -/

section CausalStateMasking

private def condStateOutPMF {S U X Y : Type*} (pS : PMF S) (pX : U → S → PMF X)
    (pY : X → S → PMF Y) (u : U) : PMF (S × Y) :=
  pS.bind fun s ↦ (pX u s).bind fun x ↦ (pY x s).map fun y ↦ (s, y)

private lemma condStateOutPMF_apply {S U X Y : Type*} [Fintype X] (pS : PMF S)
    (pX : U → S → PMF X) (pY : X → S → PMF Y) (u : U) (s : S) (y : Y) :
    condStateOutPMF pS pX pY u (s, y) = pS s * ∑ x : X, pX u s x * pY x s y := by
  classical
  rw [condStateOutPMF, PMF.bind_apply, tsum_eq_single s]
  · rw [PMF.bind_apply, tsum_fintype]; congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [PMF.map_apply, tsum_eq_single y (fun y' hy' ↦ by simp [hy'.symm])]; simp
  · intro s' hs'
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun x' ↦ by
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hs'.symm], mul_zero], mul_zero]

private lemma map_fst_condStateOutPMF {S U X Y : Type*} (pS : PMF S) (pX : U → S → PMF X)
    (pY : X → S → PMF Y) (u : U) : (condStateOutPMF pS pX pY u).map Prod.fst = pS := by
  simp only [condStateOutPMF, PMF.map_bind, PMF.map_comp]
  simp_rw [show ∀ s x, PMF.map (Prod.fst ∘ fun y ↦ (s, y)) (pY x s) = PMF.pure s from
    fun s x ↦ PMF.map_const _ _, PMF.bind_const, PMF.bind_pure]

private lemma map_snd_condStateOutPMF {S U X Y : Type*} (pS : PMF S) (pX : U → S → PMF X)
    (pY : X → S → PMF Y) (u : U) :
    (condStateOutPMF pS pX pY u).map Prod.snd = causalStateEffChannel pS pX pY u := by
  rw [condStateOutPMF, PMF.map_bind, causalStateEffChannel_def]
  congr 1; funext s; rw [PMF.map_bind]; congr 1; funext x
  rw [PMF.map_comp, show Prod.snd ∘ (fun y : Y ↦ (s, y)) = id from rfl, PMF.map_id]

private lemma pmfCondEntropyReal_eq_sum_of_factor {α γ : Type*} [Fintype α] [Fintype γ]
    (r : PMF (α × γ)) (pW : PMF γ) (R : γ → PMF α) (hr : ∀ a w, r (a, w) = pW w * R w a) :
    pmfCondEntropyReal r = ∑ w : γ, (pW w).toReal * pmfShannonEntropyReal (R w) := by
  have hsnd : ∀ w : γ, r.map Prod.snd w = pW w := fun w ↦ by
    rw [PMF.map_snd_apply_fintype]
    simp_rw [hr, ← Finset.mul_sum, (tsum_fintype (R w)).symm.trans (R w).tsum_coe, mul_one]
  rw [pmfCondEntropyReal_def]; refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [hsnd w, pmfShannonEntropyReal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hr a w, ENNReal.toReal_mul]
  by_cases hw : (pW w).toReal = 0
  · simp [hw]
  · by_cases ha : (R w a).toReal = 0
    · simp [ha]
    · have hdiv : (pW w).toReal / ((pW w).toReal * (R w a).toReal) = 1 / (R w a).toReal := by
        field_simp [hw, ha]
      rw [hdiv, Real.log_div one_ne_zero ha, Real.log_one, zero_sub, Real.negMulLog_def]; ring

private lemma condEntropyRVBits_eq_sum_of_factor {Ω α δ γ : Type*}
    [Fintype α] [Finite δ] [Fintype γ] (P : PMF Ω) (U : Ω → α) (W : Ω → γ)
    (pW : PMF γ) (Q : γ → PMF δ) (f : δ → α)
    (hUW : ∀ a w, (P.map fun ω ↦ (U ω, W ω)) (a, w) = pW w * (Q w).map f a) :
    condEntropyRVBits P U W = ∑ w : γ, (pW w).toReal * entropyRVBits (Q w) f := by
  have _ : Fintype δ := Fintype.ofFinite δ
  rw [condEntropyRVBits_def, pmfCondEntropyReal_eq_sum_of_factor _ pW _ hUW, Finset.sum_div]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [entropyRVBits_def, mul_div_assoc]

private lemma condMutualInfoRVBits_eq_sum_of_factor {Ω α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ)
    (pW : PMF γ) (Q : γ → PMF (α × β))
    (hfac : ∀ a b w, (P.map fun ω ↦ ((U ω, V ω), W ω)) ((a, b), w) = pW w * Q w (a, b)) :
    condMutualInfoRVBits P U V W =
      ∑ w : γ, (pW w).toReal * condMutualInfoRVBits (Q w) Prod.fst Prod.snd (fun _ ↦ ()) := by
  let J := P.map fun ω ↦ ((U ω, V ω), W ω)
  have hUW : ∀ a w, (P.map fun ω ↦ (U ω, W ω)) (a, w) = pW w * (Q w).map Prod.fst a := fun a w ↦ by
    let e : ((α × β) × γ) ≃ (α × γ) × β :=
      ⟨fun z ↦ ((z.1.1, z.2), z.1.2), fun z ↦ ((z.1.1, z.2), z.1.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [show (fun ω ↦ (U ω, W ω)) = (fun z ↦ (e z).1) ∘ (fun ω ↦ ((U ω, V ω), W ω)) from rfl,
      ← PMF.map_comp, pmf_map_fiber_sum J e (a, w)]
    simp_rw [show ∀ b : β, J (e.symm ((a, w), b)) = pW w * Q w (a, b) from fun b ↦ hfac a b w,
      ← Finset.mul_sum, PMF.map_fst_apply_fintype]
  have hVW : ∀ b w, (P.map fun ω ↦ (V ω, W ω)) (b, w) = pW w * (Q w).map Prod.snd b := fun b w ↦ by
    let e : ((α × β) × γ) ≃ (β × γ) × α :=
      ⟨fun z ↦ ((z.1.2, z.2), z.1.1), fun z ↦ ((z.2, z.1.1), z.1.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [show (fun ω ↦ (V ω, W ω)) = (fun z ↦ (e z).1) ∘ (fun ω ↦ ((U ω, V ω), W ω)) from rfl,
      ← PMF.map_comp, pmf_map_fiber_sum J e (b, w)]
    simp_rw [show ∀ a : α, J (e.symm ((b, w), a)) = pW w * Q w (a, b) from fun a ↦ hfac a b w,
      ← Finset.mul_sum, PMF.map_snd_apply_fintype]
  have h1 := condEntropyRVBits_eq_sum_of_factor P U W pW Q Prod.fst hUW
  have h2 := condEntropyRVBits_eq_sum_of_factor P V W pW Q Prod.snd hVW
  have h3 := condEntropyRVBits_eq_sum_of_factor P (fun ω ↦ (U ω, V ω)) W pW Q id
    fun ⟨a, b⟩ w ↦ by rw [PMF.map_id]; exact hfac a b w
  have h3' : condEntropyRVBits P (fun ω ↦ (U ω, V ω)) W =
      ∑ w : γ, (pW w).toReal * entropyRVBits (Q w) (fun z ↦ (z.1, z.2)) := h3
  rw [condMutualInfoRVBits_def, h1, h2, h3', ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [condMutualInfoRVBits_of_subsingleton_cond]; ring

private lemma condMutualInfoRVBits_map {Ω Ω' α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : PMF Ω) (f : Ω → Ω') (U : Ω' → α) (V : Ω' → β) (W : Ω' → γ) :
    condMutualInfoRVBits (P.map f) U V W = condMutualInfoRVBits P (U ∘ f) (V ∘ f) (W ∘ f) := by
  simp only [condMutualInfoRVBits_def, condEntropyRVBits_def, PMF.map_comp]; rfl

private lemma causalMessageMutualInfoBits_eq_effMutualInfoBits {S U X Y : Type*}
    [Fintype U] [Fintype Y] (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    causalMessageMutualInfoBits pS pU pX pY =
      effMutualInfoBits pU (causalStateEffChannel pS pX pY) := by
  have hmap : (causalStateJointPMF pS pU pX pY).map (fun z ↦ (z.2.1, z.2.2.2)) =
      effJointPMF pU (causalStateEffChannel pS pX pY) := by
    rw [causalStateJointPMF_def, PMF.bind_comm pS pU, PMF.map_bind, effJointPMF]; congr 1; funext u
    rw [PMF.map_bind, causalStateEffChannel_def, PMF.map_bind]; congr 1; funext s
    rw [PMF.map_bind, PMF.map_bind]; congr 1; funext x; rw [PMF.map_comp]; rfl
  rw [effMutualInfoBits, ← hmap, condMutualInfoRVBits_map, causalMessageMutualInfoBits_def]; rfl

/-- **Strongly typical coding over the causal effective channel**: for any `(R, Δ_m)` in
`InCausalMaskRegion pS pU pX pY R Δ_m` and any `ε, δ > 0`, there exist `(n, M n)` block encoders
and decoders for `causalStateEffChannel pS pX pY` with `0 < M n`, vanishing average decoding error
probability, eventual rate at least `R - ε`, and all codewords eventually `δ`-strongly typical
under `pU`. -/
theorem exists_stronglyTypical_causalEffChannel_codes {S U X Y : Type*}
    [Fintype S] [Fintype U] [Fintype Y]
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y)
    {R Δ_m : ℝ} (hreg : InCausalMaskRegion pS pU pX pY R Δ_m)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (M : ℕ → ℕ) (enc : ∀ n, Fin (M n) → (Fin n → U))
      (dec : ∀ n, (Fin n → Y) → Fin (M n)),
      (∀ n, 0 < M n) ∧
      Tendsto (fun n ↦ avgDecoderErrProb
        (pmfBlockChannel n (causalStateEffChannel pS pX pY)) (enc n) (dec n))
        atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, R - ε ≤ Real.logb 2 (M n) / (n : ℝ) ∧
        ∀ m : Fin (M n), enc n m ∈ stronglyTypicalSet pU n δ := by
  classical
  rcases (inCausalMaskRegion_iff pS pU pX pY R Δ_m).mp hreg with ⟨hR0, hRI, _⟩
  set W := causalStateEffChannel pS pX pY
  obtain ⟨u₀, _⟩ := pU.support_nonempty
  rcases eq_or_lt_of_le hR0 with rfl | hR_pos
  · have htyp_ne : ∀ᶠ n in atTop, (stronglyTypicalSet pU n δ).Nonempty := by
      have hpos : ∀ᶠ n in atTop, (0 : ℝ) <
          ((PMF.pi fun _ : Fin n ↦ pU).toOuterMeasure (stronglyTypicalSet pU n δ)).toReal :=
        (tendsto_toOuterMeasure_stronglyTypicalSet_pi_const pU hδ).eventually
          (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
      filter_upwards [hpos] with n hn
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty; simp [hempty] at hn
    let enc : ∀ n : ℕ, Fin 1 → (Fin n → U) := fun n _ ↦
      if h : (stronglyTypicalSet pU n δ).Nonempty then Classical.choose h else fun _ ↦ u₀
    let dec : ∀ n : ℕ, (Fin n → Y) → Fin 1 := fun _ _ ↦ 0
    refine ⟨fun _ ↦ 1, enc, dec, fun _ ↦ Nat.one_pos, ?_, ?_⟩
    · have herr0 : ∀ n, avgDecoderErrProb (pmfBlockChannel n W) (enc n) (dec n) = 0 :=
        fun n ↦ by
          rw [avgDecoderErrProb_def, Nat.cast_one, div_one, Fin.sum_univ_one,
            decoderErrProb_def]
          exact Finset.sum_eq_zero fun y _ ↦ by simp [Subsingleton.elim (dec n y) 0]
      simp_rw [herr0]
      exact tendsto_const_nhds
    · filter_upwards [htyp_ne] with n hn
      refine ⟨by simp; linarith, fun _ ↦ ?_⟩
      dsimp [enc]; rw [dite_eq_left hn]; exact Classical.choose_spec hn
  · have hRW : R ≤ effMutualInfoBits pU W := by
      rwa [← causalMessageMutualInfoBits_eq_effMutualInfoBits]
    set R' := max 0 (R - ε / 2)
    have hR'_nn : 0 ≤ R' := le_max_left 0 _
    have hR'_lt : R' < effMutualInfoBits pU W := max_lt (hR_pos.trans_le hRW) (by linarith)
    let M : ℕ → ℕ := fun n ↦ max 1 ⌈(2 : ℝ) ^ ((n : ℝ) * R')⌉₊
    have hM_ge1 : ∀ n, 1 ≤ M n := fun n ↦ le_max_left 1 _
    have hM_le : ∀ n, (M n : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R') := fun n ↦ by
      have hpow_ge1 : 1 ≤ (2 : ℝ) ^ ((n : ℝ) * R') :=
        Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hR'_nn)
      have hceil_lt := Nat.ceil_lt_add_one (by linarith : 0 ≤ (2 : ℝ) ^ ((n : ℝ) * R'))
      dsimp [M]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith) (by linarith)
    obtain ⟨enc, dec, herr_sup, htyp⟩ :=
      exists_stronglyTypical_dmc_codes pU W (R_tot := R') (c := 2) hR'_lt hδ M hM_ge1 hM_le
    have hM_rate : ∀ n, 1 ≤ n → R - ε ≤ Real.logb 2 (M n) / (n : ℝ) := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hpow_le : (2 : ℝ) ^ ((n : ℝ) * R') ≤ (M n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
      have hlog_le := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hpow_le
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog_le
      have hR'rate : R' ≤ Real.logb 2 (M n) / (n : ℝ) := by
        rw [Real.logb]; exact (le_div_iff₀ hn_pos).mpr ((le_div_iff₀ hlog2).mpr (by linarith))
      linarith [le_max_right (0 : ℝ) (R - ε / 2)]
    refine ⟨M, enc, dec, fun n ↦ hM_ge1 n, ?_, ?_⟩
    · exact squeeze_zero'
        (Filter.Eventually.of_forall fun n ↦
          avgDecoderErrProb_nonneg (pmfBlockChannel n W) (enc n) (dec n))
        (Filter.Eventually.of_forall fun n ↦
          avgDecoderErrProb_le_ciSup (pmfBlockChannel n W) (enc n) (dec n) (hM_ge1 n))
        herr_sup
    · filter_upwards [eventually_ge_atTop 1, htyp] with n hn htyp_n
      exact ⟨hM_rate n hn, htyp_n⟩

private lemma blockAvgError_eq_of_marginal {S U X Y : Type*} [Finite S] [Finite X] [Fintype Y]
    (pS : PMF S) (pX : U → S → PMF X) (pY : X → S → PMF Y)
    {n M K : ℕ} (hM : 0 < M)
    (enc_U : Fin M → (Fin n → U)) (dec_U : (Fin n → Y) → Fin M)
    (C : CausalStateBlockCode S X Y n M K) (hdec : C.decoder = dec_U)
    (hMSY : ∀ m s y,
      ((C.blockFullPMF pS pY hM).map fun z ↦ (z.1, z.2.2.1, z.2.2.2)) (m, s, y) =
        (M : ℝ≥0∞)⁻¹ * ∏ t : Fin n, condStateOutPMF pS pX pY (enc_U m t) (s t, y t)) :
    C.blockAvgError pS pY hM =
      avgDecoderErrProb (pmfBlockChannel n (causalStateEffChannel pS pX pY)) enc_U dec_U := by
  classical
  have _ : Fintype S := Fintype.ofFinite S; have _ : Fintype X := Fintype.ofFinite X
  let P := C.blockFullPMF pS pY hM; let P_MSY := P.map fun z ↦ (z.1, z.2.2.1, z.2.2.2)
  let e : (Fin M × (Fin n → S) × (Fin n → Y)) ≃ (Fin M × (Fin n → Y)) × (Fin n → S) :=
    ⟨fun w ↦ ((w.1, w.2.2), w.2.1), fun w ↦ (w.1.1, w.2, w.1.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hMY : ∀ m y, (P.map fun z ↦ (z.1, z.2.2.2)) (m, y) =
      (M : ℝ≥0∞)⁻¹ * pmfBlockChannel n (causalStateEffChannel pS pX pY) (enc_U m) y :=
    fun m y ↦ by
      rw [show (fun z : Fin M × Fin K × (Fin n → S) × (Fin n → Y) ↦ (z.1, z.2.2.2)) =
          (fun w ↦ (e w).1) ∘ (fun z ↦ (z.1, z.2.2.1, z.2.2.2)) from rfl,
        ← PMF.map_comp, pmf_map_fiber_sum P_MSY e (m, y)]
      simp_rw [show ∀ s : Fin n → S, P_MSY (e.symm ((m, y), s)) =
          (M : ℝ≥0∞)⁻¹ * ∏ t : Fin n, condStateOutPMF pS pX pY (enc_U m t) (s t, y t)
        from fun s ↦ hMSY m s y, ← Finset.mul_sum,
        ← Fintype.prod_sum fun t s_t ↦ condStateOutPMF pS pX pY (enc_U m t) (s_t, y t)]
      congr 1; rw [pmfBlockChannel_apply_word]
      exact Finset.prod_congr rfl fun t _ ↦ by
        rw [← PMF.map_snd_apply_fintype, map_snd_condStateOutPMF]
  rw [CausalStateBlockCode.blockAvgError_def, PMF.toReal_toOuterMeasure_apply_fintype]
  have hind : (∑ z : Fin M × Fin K × (Fin n → S) × (Fin n → Y),
      ({z | C.decoder z.2.2.2 ≠ z.1} : Set _).indicator (fun a ↦ (P a).toReal) z) =
      ∑ z : Fin M × Fin K × (Fin n → S) × (Fin n → Y),
        (P z).toReal * (if dec_U z.2.2.2 = z.1 then (0 : ℝ) else 1) :=
    Finset.sum_congr rfl fun z _ ↦ by by_cases hz : dec_U z.2.2.2 = z.1 <;> simp [hdec, hz]
  rw [hind, sum_toReal_mul_comp P (fun z ↦ (z.1, z.2.2.2))
    (fun z ↦ if dec_U z.2 = z.1 then (0 : ℝ) else 1),
    Fintype.sum_prod_type, avgDecoderErrProb_def, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [decoderErrProb_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hMY m y, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]; split_ifs <;> ring

private lemma blockESUReduction_le_of_marginal {S U X Y : Type*}
    [Fintype S] [Fintype U] [Finite X] [Fintype Y]
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y)
    {n M K : ℕ} (hM : 0 < M) (enc_U : Fin M → (Fin n → U))
    (C : CausalStateBlockCode S X Y n M K) {δ : ℝ} (hδ : 0 ≤ δ)
    (htyp : ∀ m : Fin M, enc_U m ∈ stronglyTypicalSet pU n δ)
    (hMSY : ∀ m s y,
      ((C.blockFullPMF pS pY hM).map fun z ↦ (z.1, z.2.2.1, z.2.2.2)) (m, s, y) =
        (M : ℝ≥0∞)⁻¹ * ∏ t : Fin n, condStateOutPMF pS pX pY (enc_U m t) (s t, y t)) :
    C.blockESUReduction pS pY hM ≤ (1 + δ) * causalCondStateMutualInfoBits pS pU pX pY := by
  classical
  have _ : Fintype X := Fintype.ofFinite X
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [CausalStateBlockCode.blockESUReduction_def, Nat.cast_zero, div_zero]
    exact mul_nonneg (by linarith) (causalCondStateMutualInfoBits_nonneg pS pU pX pY)
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let P := C.blockFullPMF pS pY hM; let P_MSY := P.map fun z ↦ (z.1, z.2.2.1, z.2.2.2)
  let Mf : Fin M × Fin K × (Fin n → S) × (Fin n → Y) → Fin M := fun z ↦ z.1
  let Sf : Fin M × Fin K × (Fin n → S) × (Fin n → Y) → (Fin n → S) := fun z ↦ z.2.2.1
  let Yf : Fin M × Fin K × (Fin n → S) × (Fin n → Y) → (Fin n → Y) := fun z ↦ z.2.2.2
  let eQ : (Fin n → S) × (Fin n → Y) ≃ (Fin n → S × Y) :=
    ⟨fun p t ↦ (p.1 t, p.2 t), fun w ↦ (fun t ↦ (w t).1, fun t ↦ (w t).2), fun _ ↦ rfl, fun _ ↦ rfl⟩
  let Q : Fin M → PMF ((Fin n → S) × (Fin n → Y)) := fun m ↦
    (PMF.pi fun t : Fin n ↦ condStateOutPMF pS pX pY (enc_U m t)).map eQ.symm
  have hQ_apply : ∀ m s y, Q m (s, y) =
      ∏ t : Fin n, condStateOutPMF pS pX pY (enc_U m t) (s t, y t) := fun m s y ↦ by
    rw [pmf_map_equiv _ eQ.symm (s, y), Equiv.symm_symm, PMF.pi_apply]; rfl
  have hSM_indep : ∀ s m, (P.map fun z ↦ (Sf z, Mf z)) (s, m) =
      (P.map Sf) s * (P.map Mf) m := fun s m ↦ by
    let e : (Fin M × (Fin n → S) × (Fin n → Y)) ≃ ((Fin n → S) × Fin M) × (Fin n → Y) :=
      ⟨fun w ↦ ((w.2.1, w.1), w.2.2), fun w ↦ (w.1.2, w.1.1, w.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [show (fun z ↦ (Sf z, Mf z)) = (fun w ↦ (e w).1) ∘ (fun z ↦ (z.1, z.2.2.1, z.2.2.2))
        from rfl, ← PMF.map_comp, pmf_map_fiber_sum P_MSY e (s, m)]
    simp_rw [show ∀ y : Fin n → Y, P_MSY (e.symm ((s, m), y)) =
        (M : ℝ≥0∞)⁻¹ * ∏ t : Fin n, condStateOutPMF pS pX pY (enc_U m t) (s t, y t)
      from fun y ↦ hMSY m s y, ← Finset.mul_sum,
      ← Fintype.prod_sum fun t y_t ↦ condStateOutPMF pS pX pY (enc_U m t) (s t, y_t),
      show ∀ t : Fin n,
          (∑ y_t : Y, condStateOutPMF pS pX pY (enc_U m t) (s t, y_t)) = pS (s t)
        from fun t ↦ by rw [← PMF.map_fst_apply_fintype, map_fst_condStateOutPMF]]
    rw [CausalStateBlockCode.map_state_blockFullPMF, CausalStateBlockCode.map_msg_blockFullPMF,
      PMF.pi_apply, PMF.uniformFintype_apply, Fintype.card_fin, mul_comm]
  have hstep1 : condMutualInfoRVBits (C.blockStateOutputPMF pS pY hM) Prod.fst Prod.snd (fun _ ↦ ())
      ≤ condMutualInfoRVBits P Sf Yf Mf := by
    rw [CausalStateBlockCode.blockStateOutputPMF_def, condMutualInfoRVBits_map]
    have hle : condMutualInfoRVBits P Sf Yf (fun _ ↦ ()) ≤
        condMutualInfoRVBits P Sf (fun z ↦ (Mf z, Yf z)) (fun _ ↦ ()) := by
      rw [condMutualInfoRVBits_eq_cond_sub, condMutualInfoRVBits_eq_cond_sub,
        condEntropyRVBits_equiv_right P (Equiv.prodPUnit _) Sf _ Yf (fun _ ↦ rfl),
        condEntropyRVBits_equiv_right P (Equiv.prodPUnit _) Sf _ (fun z ↦ (Mf z, Yf z))
          (fun _ ↦ rfl)]
      linarith [condEntropyRVBits_prod_right_le P Sf Mf Yf]
    have heq : condMutualInfoRVBits P Sf (fun z ↦ (Mf z, Yf z)) (fun _ ↦ ()) =
        condMutualInfoRVBits P Sf Yf Mf := by
      rw [condMutualInfoRVBits_eq_cond_sub, condMutualInfoRVBits_eq_cond_sub,
        condEntropyRVBits_unit_right,
        ← (condEntropyRVBits_eq_entropyRVBits_iff P Sf Mf).mpr hSM_indep,
        condEntropyRVBits_equiv_right P (Equiv.prodPUnit _) Sf _ (fun z ↦ (Mf z, Yf z))
          (fun _ ↦ rfl),
        condEntropyRVBits_equiv_right P (Equiv.prodComm (Fin M) (Fin n → Y)) Sf
          (fun z ↦ (Mf z, Yf z)) (fun z ↦ (Yf z, Mf z)) (fun _ ↦ rfl)]
    exact hle.trans_eq heq
  have hfac_M : ∀ s y m, (P.map fun z ↦ ((Sf z, Yf z), Mf z)) ((s, y), m) =
      PMF.uniformFintype (Fin M) m * Q m (s, y) := fun s y m ↦ by
    let e : (Fin M × (Fin n → S) × (Fin n → Y)) ≃ ((Fin n → S) × (Fin n → Y)) × Fin M :=
      ⟨fun w ↦ ((w.2.1, w.2.2), w.1), fun w ↦ (w.2, w.1.1, w.1.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [show (fun z ↦ ((Sf z, Yf z), Mf z)) = e ∘ (fun z ↦ (z.1, z.2.2.1, z.2.2.2)) from rfl,
      ← PMF.map_comp, pmf_map_equiv P_MSY e ((s, y), m)]
    change P_MSY (m, s, y) = _; rw [hMSY, hQ_apply, PMF.uniformFintype_apply, Fintype.card_fin]
  have hfac_U : ∀ s y u,
      ((causalStateJointPMF pS pU pX pY).map fun z ↦ ((z.1, z.2.2.2), z.2.1)) ((s, y), u) =
        pU u * condStateOutPMF pS pX pY u (s, y) := fun s y u ↦ by
    let e : (S × U × X × Y) ≃ ((S × Y) × U) × X :=
      ⟨fun z ↦ (((z.1, z.2.2.2), z.2.1), z.2.2.1), fun z ↦ (z.1.1.1, z.1.2, z.2, z.1.1.2),
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [show (fun z : S × U × X × Y ↦ ((z.1, z.2.2.2), z.2.1)) = fun z ↦ (e z).1 from rfl,
      pmf_map_fiber_sum _ e ((s, y), u)]
    simp_rw [show ∀ x : X, causalStateJointPMF pS pU pX pY (e.symm (((s, y), u), x)) =
          pS s * pU u * pX u s x * pY x s y
        from fun x ↦ causalStateJointPMF_apply pS pU pX pY s u x y,
      condStateOutPMF_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hsingle_letter : causalCondStateMutualInfoBits pS pU pX pY =
      ∑ u : U, (pU u).toReal *
        condMutualInfoRVBits (condStateOutPMF pS pX pY u) Prod.fst Prod.snd (fun _ ↦ ()) := by
    rw [causalCondStateMutualInfoBits_def]
    exact condMutualInfoRVBits_eq_sum_of_factor _ _ _ _ pU _ hfac_U
  have hQ_bound : ∀ m : Fin M,
      condMutualInfoRVBits (Q m) Prod.fst Prod.snd (fun _ ↦ ()) ≤
        (1 + δ) * (n : ℝ) * causalCondStateMutualInfoBits pS pU pX pY := fun m ↦ by
    have hQm : condMutualInfoRVBits (Q m) Prod.fst Prod.snd (fun _ ↦ ()) =
        ∑ t : Fin n, condMutualInfoRVBits
          (condStateOutPMF pS pX pY (enc_U m t)) Prod.fst Prod.snd (fun _ ↦ ()) := by
      dsimp only [Q]; rw [condMutualInfoRVBits_map]; exact condMutualInfoRVBits_pi_pair_eq_sum _
    have hocc : (∑ t : Fin n, condMutualInfoRVBits
          (condStateOutPMF pS pX pY (enc_U m t)) Prod.fst Prod.snd (fun _ ↦ ())) =
        ∑ u : U, (Function.occCount (enc_U m) u : ℝ) *
          condMutualInfoRVBits (condStateOutPMF pS pX pY u) Prod.fst Prod.snd (fun _ ↦ ()) := by
      symm; simpa [nsmul_eq_mul] using Function.sum_occCount_nsmul (enc_U m)
        (T := (Finset.univ : Finset U)) (fun _ ↦ Finset.mem_univ _)
        (fun u ↦ condMutualInfoRVBits (condStateOutPMF pS pX pY u) Prod.fst Prod.snd (fun _ ↦ ()))
    rw [hQm, hocc, hsingle_letter, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_right (occCount_le_of_mem_stronglyTypicalSet (htyp m) u)
      (condMutualInfoRVBits_nonneg (condStateOutPMF pS pX pY u) Prod.fst Prod.snd (fun _ ↦ ()))
    linarith
  have hM_bound : condMutualInfoRVBits P Sf Yf Mf ≤
      (1 + δ) * (n : ℝ) * causalCondStateMutualInfoBits pS pU pX pY := by
    rw [condMutualInfoRVBits_eq_sum_of_factor P Sf Yf Mf (PMF.uniformFintype (Fin M)) Q hfac_M]
    calc ∑ m : Fin M, (PMF.uniformFintype (Fin M) m).toReal *
            condMutualInfoRVBits (Q m) Prod.fst Prod.snd (fun _ ↦ ())
        ≤ ∑ m : Fin M, (PMF.uniformFintype (Fin M) m).toReal *
            ((1 + δ) * (n : ℝ) * causalCondStateMutualInfoBits pS pU pX pY) :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hQ_bound m) ENNReal.toReal_nonneg
      _ = (1 + δ) * (n : ℝ) * causalCondStateMutualInfoBits pS pU pX pY := by
          rw [← Finset.sum_mul, (PMF.uniformFintype (Fin M)).sum_toReal_eq_one, one_mul]
  rw [CausalStateBlockCode.blockESUReduction_def, div_le_iff₀ hn_pos]
  exact hstep1.trans (hM_bound.trans_eq (by ring))

private lemma exists_randCausalCode_of_channelCode {S U X Y : Type*}
    [Finite S] [Finite U] [Finite X]
    (pS : PMF S) (pX : U → S → PMF X) (pY : X → S → PMF Y)
    {n M : ℕ} (hM : 0 < M) (enc_U : Fin M → (Fin n → U)) (dec_U : (Fin n → Y) → Fin M) :
    ∃ (K : ℕ) (C : CausalStateBlockCode S X Y n M K),
      C.decoder = dec_U ∧
      ∀ m s y,
        ((C.blockFullPMF pS pY hM).map fun z ↦ (z.1, z.2.2.1, z.2.2.2)) (m, s, y) =
          (M : ℝ≥0∞)⁻¹ * ∏ t : Fin n, condStateOutPMF pS pX pY (enc_U m t) (s t, y t) := by
  classical
  have _ : Fintype S := Fintype.ofFinite S; have _ : Fintype U := Fintype.ofFinite U
  have _ : Fintype X := Fintype.ofFinite X
  let K := Fintype.card (Fin n → U → S → X); let eF := Fintype.equivFin (Fin n → U → S → X)
  let pSlot : PMF (U → S → X) := PMF.pi fun u ↦ PMF.pi fun s ↦ pX u s
  let pF := PMF.pi fun _ : Fin n ↦ pSlot
  let C : CausalStateBlockCode S X Y n M K :=
    ⟨pF.map eF, fun t m k h ↦ (eF.symm k) t (enc_U m t) (h ⟨t.val, Nat.lt_succ_self t.val⟩),
      dec_U⟩
  let e : (Fin M × Fin K × (Fin n → S) × (Fin n → Y)) ≃
      (Fin M × (Fin n → S) × (Fin n → Y)) × Fin K :=
    ⟨fun z ↦ ((z.1, z.2.2.1, z.2.2.2), z.2.1), fun z ↦ (z.1.1, z.2, z.1.2.1, z.1.2.2),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨K, C, rfl, fun m s y ↦ ?_⟩
  rw [show (fun z : Fin M × Fin K × (Fin n → S) × (Fin n → Y) ↦ (z.1, z.2.2.1, z.2.2.2)) =
      fun z ↦ (e z).1 from rfl, pmf_map_fiber_sum _ e (m, s, y)]
  simp_rw [show ∀ k : Fin K, C.blockFullPMF pS pY hM (e.symm ((m, s, y), k)) =
      C.blockFullPMF pS pY hM (m, k, s, y) from fun _ ↦ rfl,
    CausalStateBlockCode.blockFullPMF_apply]
  rw [← eF.sum_comp]
  have hterm : ∀ f : Fin n → U → S → X,
      (M : ℝ≥0∞)⁻¹ * C.pK (eF f) * (∏ t : Fin n, pS (s t)) *
          (∏ t : Fin n, pY (C.encoder t m (eF f) (statePrefix t s)) (s t) (y t)) =
        (M : ℝ≥0∞)⁻¹ * (∏ t : Fin n, pS (s t)) *
          ∏ t : Fin n, pSlot (f t) * pY (f t (enc_U m t) (s t)) (s t) (y t) := fun f ↦ by
    have henc : ∀ t : Fin n, C.encoder t m (eF f) (statePrefix t s) =
        f t (enc_U m t) (s t) := fun t ↦ by
      dsimp [C]; rw [Equiv.symm_apply_apply, statePrefix_def]
    have hpk : C.pK (eF f) = pF f := (pmf_map_equiv pF eF (eF f)).trans (by simp)
    simp_rw [henc, hpk, show pF f = ∏ t : Fin n, pSlot (f t) from PMF.pi_apply _ f,
      Finset.prod_mul_distrib]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← Fintype.prod_sum fun (t : Fin n) (g : U → S → X) ↦
      pSlot g * pY (g (enc_U m t) (s t)) (s t) (y t), mul_assoc, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [condStateOutPMF_apply]; congr 1
  let u₀ := enc_U m t; let s₀ := s t; let eUS := Equiv.curry U S X
  rw [← eUS.sum_comp]
  have hprod_eq : ∀ h : U × S → X,
      pSlot (eUS h) * pY (eUS h u₀ s₀) s₀ (y t) =
        ∏ q : U × S, (if q = (u₀, s₀) then pX q.1 q.2 (h q) * pY (h q) s₀ (y t)
          else pX q.1 q.2 (h q)) := fun h ↦ by
    have hslot : pSlot (eUS h) = ∏ q : U × S, pX q.1 q.2 (h q) := by
      dsimp [pSlot, eUS]
      convert (Fintype.prod_prod_type fun q : U × S ↦ pX q.1 q.2 (h q)).symm; rfl
    rw [hslot, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (u₀, s₀)),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (u₀, s₀)),
      ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]
    have herase : (∏ q ∈ Finset.univ.erase (u₀, s₀),
        if q = (u₀, s₀) then pX q.1 q.2 (h q) * pY (h q) s₀ (y t) else pX q.1 q.2 (h q)) =
        ∏ q ∈ Finset.univ.erase (u₀, s₀), pX q.1 q.2 (h q) :=
      Finset.prod_congr rfl fun q hq ↦ by simp [(Finset.mem_erase.mp hq).1]
    rw [herase]; dsimp [eUS]; rw [Equiv.curry_apply, Function.curry_apply]; ring
  rw [Finset.sum_congr rfl fun h _ ↦ hprod_eq h]
  trans (∏ q : U × S, ∑ x : X,
      if q = (u₀, s₀) then pX q.1 q.2 x * pY x s₀ (y t) else pX q.1 q.2 x)
  · convert (Fintype.prod_sum (fun (q : U × S) (x : X) ↦
      if q = (u₀, s₀) then pX q.1 q.2 x * pY x s₀ (y t) else pX q.1 q.2 x)).symm
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (u₀, s₀))]
  have hfirst : (∑ x : X, if (u₀, s₀) = (u₀, s₀) then pX (u₀, s₀).1 (u₀, s₀).2 x * pY x s₀ (y t)
      else pX (u₀, s₀).1 (u₀, s₀).2 x) = ∑ x : X, pX u₀ s₀ x * pY x s₀ (y t) :=
    Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> [rfl; exact absurd rfl ‹_›]
  have hrest : (∏ q ∈ Finset.univ.erase (u₀, s₀), ∑ x : X,
      if q = (u₀, s₀) then pX q.1 q.2 x * pY x s₀ (y t) else pX q.1 q.2 x) = 1 :=
    Finset.prod_eq_one fun q hq ↦ by
      have hne : q ≠ (u₀, s₀) := (Finset.mem_erase.mp hq).1
      simp_rw [show ∀ x : X, (if q = (u₀, s₀) then pX q.1 q.2 x * pY x s₀ (y t)
        else pX q.1 q.2 x) = pX q.1 q.2 x from fun x ↦ by split_ifs <;> [exact absurd ‹_› hne; rfl]]
      exact (tsum_fintype (pX q.1 q.2)).symm.trans (pX q.1 q.2).tsum_coe
  rw [hfirst, hrest, mul_one]

private lemma exists_detCausalCode_of_channelCode {S U X Y : Type*} [Finite S] [Finite X]
    (pS : PMF S) {pX : U → S → PMF X} (hdet : IsDetCausalEncoder pX) (pY : X → S → PMF Y)
    {n M : ℕ} (hM : 0 < M) (enc_U : Fin M → (Fin n → U)) (dec_U : (Fin n → Y) → Fin M) :
    ∃ C : CausalStateBlockCode S X Y n M 1,
      C.IsDeterministic ∧ C.decoder = dec_U ∧
      ∀ m s y,
        ((C.blockFullPMF pS pY hM).map fun z ↦ (z.1, z.2.2.1, z.2.2.2)) (m, s, y) =
          (M : ℝ≥0∞)⁻¹ * ∏ t : Fin n, condStateOutPMF pS pX pY (enc_U m t) (s t, y t) := by
  classical
  have _ : Fintype S := Fintype.ofFinite S; have _ : Fintype X := Fintype.ofFinite X
  choose φ hφ using (isDetCausalEncoder_iff pX).mp hdet
  let C : CausalStateBlockCode S X Y n M 1 :=
    ⟨PMF.pure 0, fun t m _ h ↦ φ (enc_U m t) (h ⟨t.val, Nat.lt_succ_self t.val⟩), dec_U⟩
  let e : (Fin M × Fin 1 × (Fin n → S) × (Fin n → Y)) ≃
      (Fin M × (Fin n → S) × (Fin n → Y)) × Fin 1 :=
    ⟨fun z ↦ ((z.1, z.2.2.1, z.2.2.2), z.2.1), fun z ↦ (z.1.1, z.2, z.1.2.1, z.1.2.2),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨C, C.isDeterministic_of_one, rfl, fun m s y ↦ ?_⟩
  rw [show (fun z : Fin M × Fin 1 × (Fin n → S) × (Fin n → Y) ↦ (z.1, z.2.2.1, z.2.2.2)) =
      fun z ↦ (e z).1 from rfl, pmf_map_fiber_sum _ e (m, s, y), Fin.sum_univ_one]
  change C.blockFullPMF pS pY hM (m, 0, s, y) = _
  rw [CausalStateBlockCode.blockFullPMF_apply]
  have hpK : C.pK 0 = 1 := by simp [C]
  rw [hpK, mul_one, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [condStateOutPMF_apply, hφ (enc_U m t) (s t),
    Finset.sum_eq_single (φ (enc_U m t) (s t))]
  · simp [C, statePrefix_def]
  · intro x _ hx; simp [hx]
  · intro hx; exact absurd (Finset.mem_univ _) hx

private lemma causalCodes_err_and_esu_of_marginals {S U X Y : Type*}
    [Fintype S] [Fintype U] [Finite X] [Fintype Y]
    {pS : PMF S} {pU : PMF U} {pX : U → S → PMF X} {pY : X → S → PMF Y}
    {R Δ_m ε δ : ℝ} (hδ : 0 < δ)
    (hΔ : (1 + δ) * causalCondStateMutualInfoBits pS pU pX pY ≤ Δ_m + ε)
    {M K : ℕ → ℕ} (hM : ∀ n, 0 < M n)
    {enc_U : ∀ n, Fin (M n) → (Fin n → U)} {dec_U : ∀ n, (Fin n → Y) → Fin (M n)}
    {C : ∀ n, CausalStateBlockCode S X Y n (M n) (K n)}
    (herr_U : Tendsto (fun n ↦
      avgDecoderErrProb (pmfBlockChannel n (causalStateEffChannel pS pX pY))
        (enc_U n) (dec_U n)) atTop (𝓝 0))
    (hlim_U : ∀ᶠ n in atTop, R - ε ≤ Real.logb 2 (M n) / (n : ℝ) ∧
      ∀ m : Fin (M n), enc_U n m ∈ stronglyTypicalSet pU n δ)
    (hdec : ∀ n, (C n).decoder = dec_U n)
    (hMSY : ∀ n m s y,
      (((C n).blockFullPMF pS pY (hM n)).map fun z ↦ (z.1, z.2.2.1, z.2.2.2)) (m, s, y) =
        (M n : ℝ≥0∞)⁻¹ *
          ∏ t : Fin n, condStateOutPMF pS pX pY (enc_U n m t) (s t, y t)) :
    Tendsto (fun n ↦ (C n).blockAvgError pS pY (hM n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, R - ε ≤ Real.logb 2 (M n) / (n : ℝ) ∧
        (C n).blockESUReduction pS pY (hM n) ≤ Δ_m + ε := by
  refine ⟨herr_U.congr fun n ↦
      (blockAvgError_eq_of_marginal pS pX pY (hM n) (enc_U n) (dec_U n) (C n)
        (hdec n) (hMSY n)).symm, ?_⟩
  filter_upwards [hlim_U] with n ⟨hR_n, htyp_n⟩
  exact ⟨hR_n, (blockESUReduction_le_of_marginal pS pU pX pY (hM n) (enc_U n) (C n)
    hδ.le htyp_n (hMSY n)).trans hΔ⟩

/-- **Merhav–Shamai (2007) causal state masking achievability**: every single-letter pair
`(R, Δ_m)` in `InCausalMaskRegion pS pU pX pY R Δ_m` is operationally achievable via causal
encoder block codes. -/
theorem isCausalStateMaskAchievable_of_inCausalMaskRegion {S U X Y : Type*}
    [Fintype S] [Fintype U] [Finite X] [Fintype Y]
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y) {R Δ_m : ℝ}
    (hreg : InCausalMaskRegion pS pU pX pY R Δ_m) :
    IsCausalStateMaskAchievable pS pY R Δ_m := by
  rcases (inCausalMaskRegion_iff pS pU pX pY R Δ_m).mp hreg with ⟨hR0, _, hIΔ⟩
  refine isCausalStateMaskAchievable_of_eps hR0 fun ε hε ↦ ?_
  set I_S := causalCondStateMutualInfoBits pS pU pX pY
  have hI_nn : 0 ≤ I_S := causalCondStateMutualInfoBits_nonneg pS pU pX pY
  set δ : ℝ := ε / (2 * (I_S + 1))
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hΔ : (1 + δ) * I_S ≤ Δ_m + ε := by
    have hmul : δ * I_S ≤ ε / 2 := by
      dsimp [δ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    linarith
  obtain ⟨M, enc_U, dec_U, hM, herr_U, hlim_U⟩ :=
    exists_stronglyTypical_causalEffChannel_codes pS pU pX pY hreg hε hδ
  choose K C hdec hMSY using fun n ↦
    exists_randCausalCode_of_channelCode pS pX pY (hM n) (enc_U n) (dec_U n)
  exact ⟨M, K, hM, C, causalCodes_err_and_esu_of_marginals hδ hΔ hM herr_U hlim_U hdec hMSY⟩

/-- **Merhav–Shamai (2007) deterministic causal state masking achievability**: when the
single-letter causal encoder kernel `pX` is deterministic (`IsDetCausalEncoder pX`), every pair
`(R, Δ_m)` in `InCausalMaskRegion pS pU pX pY R Δ_m` is achievable using deterministic causal block
codes (`IsDeterministic`). -/
theorem isDetCausalStateMaskAchievable_of_inCausalMaskRegion {S U X Y : Type*}
    [Fintype S] [Fintype U] [Finite X] [Fintype Y]
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y) {R Δ_m : ℝ}
    (hdet : IsDetCausalEncoder pX) (hreg : InCausalMaskRegion pS pU pX pY R Δ_m) :
    IsDetCausalStateMaskAchievable pS pY R Δ_m := by
  rcases (inCausalMaskRegion_iff pS pU pX pY R Δ_m).mp hreg with ⟨hR0, _, hIΔ⟩
  refine isDetCausalStateMaskAchievable_of_eps hR0 fun ε hε ↦ ?_
  set I_S := causalCondStateMutualInfoBits pS pU pX pY
  have hI_nn : 0 ≤ I_S := causalCondStateMutualInfoBits_nonneg pS pU pX pY
  set δ : ℝ := ε / (2 * (I_S + 1))
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hΔ : (1 + δ) * I_S ≤ Δ_m + ε := by
    have hmul : δ * I_S ≤ ε / 2 := by
      dsimp [δ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    linarith
  obtain ⟨M, enc_U, dec_U, hM, herr_U, hlim_U⟩ :=
    exists_stronglyTypical_causalEffChannel_codes pS pU pX pY hreg hε hδ
  choose C hC_det hdec hMSY using fun n ↦
    exists_detCausalCode_of_channelCode pS hdet pY (hM n) (enc_U n) (dec_U n)
  exact ⟨M, fun _ ↦ 1, hM, C, hC_det,
    causalCodes_err_and_esu_of_marginals hδ hΔ hM herr_U hlim_U hdec hMSY⟩

end CausalStateMasking

/-! ### 4. Non-Vacuity Binary Noisy Channel Witness -/

section Witness

/-- Non-vacuity witness for Merhav--Shamai causal state masking on `Bool`: a symmetric binary
state-dependent noisy channel `pY x s = BSC(1/4) (x ⊕ s)` with uniform binary state
`H_2(S) = 1 > 0` admits a deterministic causal encoder `pX u s = δ_{u ⊕ s}` achieving strictly
positive rate `R = 1 / 10` and zero state leakage `Δ_m = 0 < H_2(S)`. -/
theorem exists_causalStateMasking_witness :
    ∃ (pS : PMF Bool) (pU : PMF Bool) (pX : Bool → Bool → PMF Bool) (pY : Bool → Bool → PMF Bool)
      (R Δ_m : ℝ),
      0 < R ∧ Δ_m < entropyRVBits pS id ∧ IsDetCausalEncoder pX ∧
        InCausalMaskRegion pS pU pX pY R Δ_m ∧
        IsDetCausalStateMaskAchievable pS pY R Δ_m ∧
        IsCausalStateMaskAchievable pS pY R Δ_m := by
  have h0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have h1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  let bsc : Bool → PMF Bool := symChannel Bool (by decide) (1 / 4) h0 h1
  let pS := PMF.uniformFintype Bool; let pU := PMF.uniformFintype Bool
  let pX : Bool → Bool → PMF Bool := fun u s ↦ PMF.pure (bne u s)
  let pY : Bool → Bool → PMF Bool := fun x s ↦ bsc (bne x s)
  have hdet : IsDetCausalEncoder pX := (isDetCausalEncoder_iff pX).mpr fun u s ↦ ⟨bne u s, rfl⟩
  have hHS : entropyRVBits pS id = 1 := entropyRVBits_uniformFintype_bool
  have heff : causalStateEffChannel pS pX pY = bsc := by
    funext u; ext y; rw [causalStateEffChannel_apply, Fintype.sum_bool]
    have hsum_s : ∀ s : Bool, (∑ x : Bool, pX u s x * pY x s y) = bsc u y := fun s ↦ by
      rw [Fintype.sum_bool]; cases u <;> cases s <;> simp [pX, pY]
    simp_rw [← Finset.mul_sum, hsum_s]
    have hpS : pS true + pS false = 1 := by
      simpa [Fintype.sum_bool] using (tsum_fintype pS).symm.trans pS.tsum_coe
    rw [← add_mul, hpS, one_mul]
  have hR_le : (1 / 10 : ℝ) ≤ causalMessageMutualInfoBits pS pU pX pY := by
    rw [causalMessageMutualInfoBits_eq_effMutualInfoBits, heff, effMutualInfoBits,
      condMutualInfoRVBits_comm, condMutualInfoRVBits_unit_eq]
    have hY_unif : (effJointPMF pU bsc).map Prod.snd = PMF.uniformFintype Bool := by
      rw [map_snd_effJointPMF]; ext y
      rw [← ENNReal.toReal_eq_toReal_iff' ((pU.bind bsc).apply_ne_top y)
        ((PMF.uniformFintype Bool).apply_ne_top y),
        ← sum_toReal_bind_apply, Fintype.sum_bool]
      cases y <;> simp [pU, bsc, PMF.uniformFintype_apply, toReal_symChannel_apply_ne,
        Fintype.card_bool] <;> norm_num
    have hHY : entropyRVBits (effJointPMF pU bsc) Prod.snd = 1 := by
      rw [entropyRVBits_def, hY_unif, ← PMF.map_id (PMF.uniformFintype Bool), ← entropyRVBits_def]
      exact entropyRVBits_uniformFintype_bool
    have hfac : ∀ y u, ((effJointPMF pU bsc).map fun z ↦ (z.2, z.1)) (y, u) =
        pU u * (bsc u).map id y := fun y u ↦ by
      rw [PMF.map_id]
      exact (pmf_map_equiv (effJointPMF pU bsc) (Equiv.prodComm Bool Bool) (y, u)).trans
        (effJointPMF_apply pU bsc u y)
    have hHbsc : ∀ u : Bool, entropyRVBits (bsc u) id = realBinaryEntropyBits (1 / 4) := fun u ↦ by
      rw [entropyRVBits_def, PMF.map_id, pmfShannonEntropyReal_def, Fintype.sum_bool,
        realBinaryEntropyBits_def, realBinaryEntropy_def]
      cases u <;> simp [bsc, toReal_symChannel_apply_ne, Fintype.card_bool] <;> norm_num; ring
    have hHcond : condEntropyRVBits (effJointPMF pU bsc) Prod.snd Prod.fst =
        realBinaryEntropyBits (1 / 4) := by
      rw [condEntropyRVBits_eq_sum_of_factor _ _ _ pU bsc id hfac]
      simp_rw [hHbsc, ← Finset.sum_mul, pU.sum_toReal_eq_one, one_mul]
    rw [hHY, hHcond]
    have hbin := realBinaryEntropyBits_le_one_sub_two_div_log_two_mul_sq h0 h1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_lt1 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)).mpr
      (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
    have hfrac : (1 / 10 : ℝ) ≤ (2 / Real.log 2) * (1 / 4 - 1 / 2) ^ 2 := by
      rw [show (2 / Real.log 2) * (1 / 4 - 1 / 2) ^ 2 = 1 / (8 * Real.log 2) by
        field_simp [hlog2_pos.ne']; ring,
          div_le_div_iff₀ (by norm_num : (0 : ℝ) < 10) (by linarith)]
      linarith
    linarith
  have hcond_zero : causalCondStateMutualInfoBits pS pU pX pY = 0 := by
    rw [causalCondStateMutualInfoBits_def, condMutualInfoRVBits_eq_zero_iff]; intro s y u
    let J3 := (causalStateJointPMF pS pU pX pY).map fun z ↦ (z.1, z.2.2.2, z.2.1)
    have hJ : ∀ s' y' u', J3 (s', y', u') = pS s' * pU u' * bsc u' y' := fun s' y' u' ↦ by
      let e : (Bool × Bool × Bool × Bool) ≃ (Bool × Bool × Bool) × Bool :=
        ⟨fun z ↦ ((z.1, z.2.2.2, z.2.1), z.2.2.1), fun z ↦ (z.1.1, z.1.2.2, z.2, z.1.2.1),
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      dsimp [J3]; rw [show (fun z : Bool × Bool × Bool × Bool ↦ (z.1, z.2.2.2, z.2.1)) =
        fun z ↦ (e z).1 from rfl, pmf_map_fiber_sum _ e (s', y', u')]
      simp_rw [show ∀ x : Bool, causalStateJointPMF pS pU pX pY (e.symm ((s', y', u'), x)) =
        pS s' * pU u' * pX u' s' x * pY x s' y' from
        fun x ↦ causalStateJointPMF_apply pS pU pX pY s' u' x y', Fintype.sum_bool]
      cases u' <;> cases s' <;> simp [pX, pY, mul_assoc]
    have hSU : ((causalStateJointPMF pS pU pX pY).map fun z ↦ (z.1, z.2.1)) (s, u) =
        pS s * pU u := by
      let e : (Bool × Bool × Bool) ≃ (Bool × Bool) × Bool :=
        ⟨fun w ↦ ((w.1, w.2.2), w.2.1), fun w ↦ (w.1.1, w.2, w.1.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [show (fun z : Bool × Bool × Bool × Bool ↦ (z.1, z.2.1)) =
        (fun w ↦ (e w).1) ∘ (fun z ↦ (z.1, z.2.2.2, z.2.1)) from rfl,
        ← PMF.map_comp, pmf_map_fiber_sum J3 e (s, u)]
      simp_rw [show ∀ y' : Bool, J3 (e.symm ((s, u), y')) = pS s * pU u * bsc u y' from
        fun y' ↦ hJ s y' u, ← Finset.mul_sum, (tsum_fintype _).symm.trans (bsc u).tsum_coe, mul_one]
    have hYU : ((causalStateJointPMF pS pU pX pY).map fun z ↦ (z.2.2.2, z.2.1)) (y, u) =
        pU u * bsc u y := by
      let e : (Bool × Bool × Bool) ≃ (Bool × Bool) × Bool :=
        ⟨fun w ↦ ((w.2.1, w.2.2), w.1), fun w ↦ (w.2, w.1.1, w.1.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [show (fun z : Bool × Bool × Bool × Bool ↦ (z.2.2.2, z.2.1)) =
        (fun w ↦ (e w).1) ∘ (fun z ↦ (z.1, z.2.2.2, z.2.1)) from rfl,
        ← PMF.map_comp, pmf_map_fiber_sum J3 e (y, u)]
      simp_rw [show ∀ s' : Bool, J3 (e.symm ((y, u), s')) = pS s' * (pU u * bsc u y) from
        fun s' ↦ (hJ s' y u).trans (by ring), ← Finset.sum_mul,
        (tsum_fintype pS).symm.trans pS.tsum_coe, one_mul]
    have hU : ((causalStateJointPMF pS pU pX pY).map fun z ↦ z.2.1) u = pU u := by
      rw [map_aux_causalStateJointPMF]
    change J3 (s, y, u) * _ = _; rw [hJ, hSU, hYU, hU]; ring
  have hreg : InCausalMaskRegion pS pU pX pY (1 / 10) 0 :=
    (inCausalMaskRegion_iff pS pU pX pY (1 / 10) 0).mpr ⟨by norm_num, hR_le, hcond_zero.le⟩
  have hdet_ach : IsDetCausalStateMaskAchievable pS pY (1 / 10) 0 :=
    isDetCausalStateMaskAchievable_of_inCausalMaskRegion pS pU pX pY hdet hreg
  exact ⟨pS, pU, pX, pY, 1 / 10, 0, by norm_num, by linarith, hdet, hreg,
    hdet_ach, hdet_ach.isCausalStateMaskAchievable⟩

end Witness

end InformationTheory

end
