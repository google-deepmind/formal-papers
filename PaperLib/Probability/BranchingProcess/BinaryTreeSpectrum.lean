module

public import PaperLib.Probability.BranchingProcess.BinaryTreeLaw
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Neutral Site Frequency Spectrum of Continuous-Time Binary Trees

Proves integrability, exact finite-time integral representations, and exponential large-time
asymptotics for the expected neutral site frequency spectrum `ProbabilityTheory.ctNeutralSFS` of
the continuous-time linear birth–death tree `ProbabilityTheory.ctBinaryTreeMeasure` under
standard Lean axioms:

1. **Integrability**: `ProbabilityTheory.integrable_ctNeutralSFS` for all birth rates $b > 0$,
   death rates $d \ge 0$, finite-mean neutral mutation distributions $\nu$ on $\mathbb{N}$,
   frequencies $i \in \mathbb{N}$, and times $t \in \mathbb{R}$.
2. **Birth-time convolution formula**:
   `ProbabilityTheory.integral_ctNeutralSFS_eq_intervalIntegral`, expressing
   $\mathbb{E}_{b, d, \nu}[S_i^{(1)}(t)]$ as an integral over birth time $a \in [0, t]$ against
   the supercritical/subcritical population transition probabilities.
3. **Supercritical closed form and asymptotics**: `ProbabilityTheory.integral_ctNeutralSFS` and
   `ProbabilityTheory.isEquivalent_integral_ctNeutralSFS` for $0 \le d < b$ and $i \ge 1$.

## Main declarations

- `ProbabilityTheory.integrable_ctNeutralSFS`
- `ProbabilityTheory.integral_ctNeutralSFS_eq_intervalIntegral`
- `ProbabilityTheory.integral_ctNeutralSFS`
- `ProbabilityTheory.isEquivalent_integral_ctNeutralSFS`

## References

* Céline Bonnet, Hélène Leman, *Site frequency spectrum of a rescued population under rare
  resistant mutations*, arXiv:2303.04069 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Asymptotics ENNReal MeasureTheory Topology

namespace ProbabilityTheory

private def binaryWords : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m + 1 => (binaryWords m).image (0 :: ·) ∪ (binaryWords m).image (1 :: ·)

private lemma mem_binaryWords_iff {m : ℕ} {u : List ℕ} :
    u ∈ binaryWords m ↔ u.length = m ∧ ∀ j ∈ u, j < 2 := by
  induction m generalizing u with
  | zero =>
    simp only [binaryWords, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, by simp [h]⟩, fun h ↦ h.1⟩
  | succ m ih =>
    simp only [binaryWords, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨w, ⟨hl, hw⟩, rfl⟩ | ⟨w, ⟨hl, hw⟩, rfl⟩) <;>
        exact ⟨by simp [hl], fun j hj ↦ by
          rcases List.mem_cons.mp hj with rfl | hj'
          · omega
          · exact hw j hj'⟩
    · rintro ⟨hl, hu⟩
      cases u with
      | nil => simp at hl
      | cons j w =>
        have hj : j < 2 := hu j List.mem_cons_self
        have hw : ∀ k ∈ w, k < 2 := fun k hk ↦ hu k (List.mem_cons_of_mem j hk)
        have hlw : w.length = m := by simpa using hl
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · exact Or.inl ⟨w, ⟨hlw, hw⟩, rfl⟩
        · exact Or.inr ⟨w, ⟨hlw, hw⟩, rfl⟩

private lemma card_binaryWords (m : ℕ) : (binaryWords m).card = 2 ^ m := by
  induction m with
  | zero => simp [binaryWords]
  | succ m ih =>
    rw [binaryWords, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2,
      Finset.card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2, ih, pow_succ]
    · ring
    · refine Finset.disjoint_left.mpr fun u h0 h1 ↦ ?_
      rcases Finset.mem_image.mp h0 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩
      cases heq

private lemma tsum_ennreal_binaryWords_ne_nil {f : List ℕ → ℝ≥0∞}
    (hnil : f [] = 0) (hzero : ∀ u, ¬ (∀ j ∈ u, j < 2) → f u = 0) :
    (∑' u : List ℕ, f u) = ∑' k : ℕ, ∑ u ∈ binaryWords (k + 1), f u := by
  let e : (Σ k : ℕ, {u // u ∈ binaryWords (k + 1)}) → List ℕ := fun x ↦ x.2.val
  have hinj : Function.Injective e := by
    rintro ⟨k₁, u₁, hu₁⟩ ⟨k₂, u₂, hu₂⟩ (heq : u₁ = u₂)
    subst heq
    have hm : k₁ + 1 = k₂ + 1 :=
      (mem_binaryWords_iff.mp hu₁).1.symm.trans (mem_binaryWords_iff.mp hu₂).1
    have hk : k₁ = k₂ := Nat.succ.inj hm
    subst hk; rfl
  have heq : ∑' u : List ℕ, f u =
      ∑' x : Σ k : ℕ, {u // u ∈ binaryWords (k + 1)}, f (e x) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun x ↦ e x.val) ?_ ?_ (fun _ ↦ rfl)
    · intro x y hxy; exact Subtype.ext (hinj hxy)
    · intro u hu
      have hne : u ≠ [] := by intro h; subst h; exact hu hnil
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (mt List.length_eq_zero_iff.mp hne)
      have hbin : ∀ j ∈ u, j < 2 := by by_contra hnb; exact hu (hzero u hnb)
      have hx_ne : f (e ⟨k, u, mem_binaryWords_iff.mpr ⟨hk, hbin⟩⟩) ≠ 0 := hu
      exact ⟨⟨⟨k, u, mem_binaryWords_iff.mpr ⟨hk, hbin⟩⟩, hx_ne⟩, rfl⟩
  rw [heq, tsum_sigma']
  congr 1; ext k
  rw [tsum_fintype, Finset.univ_eq_attach]
  exact Finset.sum_attach (binaryWords (k + 1)) f

private lemma tsum_indicator_one_eq_top_of_infinite {S : Set (List ℕ)} (hS : S.Infinite) :
    (∑' u : List ℕ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) u) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (r : ℝ)
  obtain ⟨F, hFS, hcard⟩ := hS.exists_subset_card_eq k
  have hsum : (k : ℝ≥0∞) = ∑ u ∈ F, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) u := by
    rw [Finset.sum_congr rfl fun u hu ↦ Set.indicator_of_mem (hFS hu) _, Finset.sum_const,
      hcard, nsmul_one]
  have hrk : (r : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hk.le
  exact hrk.trans (hsum ▸ sum_le_tsum F)

private lemma tsum_indicator_one_of_finite {S : Set (List ℕ)} (hS : S.Finite) :
    (∑' u : List ℕ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) u) = (S.ncard : ℝ≥0∞) := by
  rw [tsum_eq_sum (s := hS.toFinset) fun u hu ↦
    Set.indicator_of_notMem (by simpa using hu) _,
    Finset.sum_congr rfl fun u hu ↦ Set.indicator_of_mem (hS.mem_toFinset.mp hu) _,
    Finset.sum_const, nsmul_one, Set.ncard_eq_toFinset_card S hS]

private lemma indicator_pred_apply {Ω : Type*} (Q : Ω → List ℕ → Prop) (ω : Ω) :
    (fun u : List ℕ ↦ {ω' | Q ω' u}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) =
      {u | Q ω u}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
  ext u
  by_cases h : Q ω u
  · have h1 : ω ∈ {ω' | Q ω' u} := h
    have h2 : u ∈ {u' | Q ω u'} := h
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
  · have h1 : ω ∉ {ω' | Q ω' u} := h
    have h2 : u ∉ {u' | Q ω u'} := h
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

private lemma measurable_ncard_of_measurablePred {Ω : Type*} [MeasurableSpace Ω]
    {Q : Ω → List ℕ → Prop} (hQ : ∀ u, MeasurableSet {ω | Q ω u}) :
    Measurable (fun ω ↦ {u : List ℕ | Q ω u}.ncard) := by
  let g : Ω → ℝ≥0∞ := fun ω ↦ ∑' u : List ℕ, {ω' | Q ω' u}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
  have hg : Measurable g := Measurable.tsum fun u ↦ measurable_const.indicator (hQ u)
  have heq : (fun ω ↦ {u : List ℕ | Q ω u}.ncard) = fun ω ↦ ⌊(g ω).toReal⌋₊ := by
    ext ω
    simp only [g, indicator_pred_apply]
    by_cases hfin : {u : List ℕ | Q ω u}.Finite
    · simp [tsum_indicator_one_of_finite hfin]
    · have hinf : {u : List ℕ | Q ω u}.Infinite := hfin
      simp [tsum_indicator_one_eq_top_of_infinite hinf, hinf.ncard]
  exact heq ▸ Nat.measurable_floor.comp (ENNReal.measurable_toReal.comp hg)

private lemma measurable_uncurry_ctPopSize :
    Measurable fun p : ℝ × (List ℕ → ℝ × Bool × ℕ) ↦ ctPopSize p.2 p.1 := by
  have heq : (fun p : ℝ × (List ℕ → ℝ × Bool × ℕ) ↦ ctPopSize p.2 p.1) =
      fun p ↦ {u : List ℕ | ctAliveAt p.2 p.1 u}.ncard := by
    ext p; rw [ctPopSize_def, ctAliveSet_def]
  rw [heq]
  refine measurable_ncard_of_measurablePred
    (Ω := ℝ × (List ℕ → ℝ × Bool × ℕ)) (Q := fun p u ↦ ctAliveAt p.2 p.1 u) fun u ↦ ?_
  simp only [ctAliveAt_iff, Set.ofPred_and]
  exact (((measurable_ctBinaryAlive u).comp measurable_snd) (measurableSet_singleton true)).inter
    ((measurableSet_le ((measurable_ctBirthTime u).comp measurable_snd) measurable_fst).inter
      (measurableSet_lt measurable_fst
        (((measurable_ctBirthTime u).add (measurable_ctHoldingTime u)).comp measurable_snd)))

private lemma ae_ctPopSize_eq_root_decomp {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (r : ℝ) :
    ∀ᵐ ω ∂ctBinaryTreeMeasure b d ν,
      ctPopSize ω r =
        if r < max 0 (ω []).1 then (if 0 ≤ r then 1 else 0)
        else if (ω []).2.1 = true then
          ctPopSize (ctBinaryShift [0] ω) (r - max 0 (ω []).1) +
            ctPopSize (ctBinaryShift [1] ω) (r - max 0 (ω []).1)
        else 0 := by
  filter_upwards [ae_finite_ctBornSet hb hd ν r] with ω hfin
  rw [← ctHoldingTime_def]
  by_cases hlt : r < ctHoldingTime ω []
  · simp only [hlt, ↓reduceIte]
    by_cases hr0 : 0 ≤ r
    · have heq_alive : ctAliveSet ω r = {[]} := by
        ext u; cases u with
        | nil => simp [mem_ctAliveSet_iff, hr0, hlt]
        | cons i w =>
          simp only [mem_ctAliveSet_iff, ctAliveAt_iff, mem_singleton_iff, reduceCtorEq,
            iff_false, not_and]
          intro _ hle _
          linarith [ctBirthTime_cons ω i w, ctBirthTime_nonneg (ctBinaryShift [i] ω) w]
      simp [ctPopSize_def, heq_alive, hr0]
    · have heq_alive : ctAliveSet ω r = ∅ := by
        ext u
        simp only [mem_ctAliveSet_iff, ctAliveAt_iff, mem_empty_iff_false, iff_false, not_and]
        intro _ hle _
        exact hr0 ((ctBirthTime_nonneg ω u).trans hle)
      simp [ctPopSize_def, heq_alive, hr0]
  · simp only [hlt, ↓reduceIte]
    have hge : ctHoldingTime ω [] ≤ r := not_lt.mp hlt
    by_cases hξ : (ω []).2.1 = true
    · simp only [hξ, ↓reduceIte]
      let S₀ := (0 :: ·) '' ctAliveSet (ctBinaryShift [0] ω) (r - ctHoldingTime ω [])
      let S₁ := (1 :: ·) '' ctAliveSet (ctBinaryShift [1] ω) (r - ctHoldingTime ω [])
      have hunion : ctAliveSet ω r = S₀ ∪ S₁ := by
        ext u; cases u with
        | nil =>
          simp only [mem_ctAliveSet_iff, ctAliveAt_nil, S₀, S₁, mem_union, mem_image,
            reduceCtorEq, and_false, exists_false, or_self, iff_false, not_and]
          intro _; exact not_lt_of_ge hge
        | cons i w =>
          simp only [mem_ctAliveSet_iff, ctAliveAt_cons, hξ, true_and, S₀, S₁, mem_union,
            mem_image, List.cons.injEq]
          constructor
          · rintro ⟨hi, hw⟩
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
            · exact Or.inl ⟨w, hw, rfl, rfl⟩
            · exact Or.inr ⟨w, hw, rfl, rfl⟩
          · rintro (⟨w', hw', rfl, rfl⟩ | ⟨w', hw', rfl, rfl⟩)
            · exact ⟨by omega, hw'⟩
            · exact ⟨by omega, hw'⟩
      have hfin_alive : (ctAliveSet ω r).Finite := hfin.subset (ctAliveSet_subset_ctBornSet ω r)
      have hfin₀ : S₀.Finite := hfin_alive.subset (hunion ▸ subset_union_left)
      have hfin₁ : S₁.Finite := hfin_alive.subset (hunion ▸ subset_union_right)
      have hdisj : Disjoint S₀ S₁ := disjoint_left.mpr fun u h0 h1 ↦ by
        rcases h0 with ⟨_, _, rfl⟩; rcases h1 with ⟨_, _, heq⟩; cases heq
      rw [ctPopSize_def, hunion, Set.ncard_union_eq hdisj hfin₀ hfin₁,
        Set.ncard_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2,
        Set.ncard_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2,
        ← ctPopSize_def, ← ctPopSize_def]
    · simp only [hξ, Bool.false_eq_true, ↓reduceIte]
      have heq_empty : ctAliveSet ω r = ∅ := by
        ext u; cases u with
        | nil =>
          simp only [mem_ctAliveSet_iff, ctAliveAt_nil, mem_empty_iff_false, iff_false, not_and]
          intro _; exact not_lt_of_ge hge
        | cons i w => simp [mem_ctAliveSet_iff, hξ]
      simp [ctPopSize_def, heq_empty]

private lemma lintegral_ite_ctPopSize_mul_root_mut {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (i : ℕ) (r : ℝ) :
    (∫⁻ ω : List ℕ → ℝ × Bool × ℕ,
        if ctPopSize ω r = i then ((ω []).2.2 : ℝ≥0∞) else 0 ∂ctBinaryTreeMeasure b d ν) =
      (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) * (ctBinaryTreeMeasure b d ν) {ω | ctPopSize ω r = i} := by
  let P := ctBinaryTreeMeasure b d ν
  have hbd : 0 < b + d := by linarith
  have := isProbabilityMeasure_expMeasure hbd
  let p_b : unitInterval :=
    ⟨b / (b + d), div_nonneg hb.le hbd.le, (div_le_one hbd).mpr (by linarith)⟩
  let μ_root := (expMeasure (b + d)).prod ((bernoulliMeasure true false p_b).prod ν)
  let Φ : (ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ) → ℕ :=
    fun q ↦
      if r < max 0 q.1.1 then (if 0 ≤ r then 1 else 0)
      else if q.1.2.1 = true then
        ctPopSize q.2.1 (r - max 0 q.1.1) + ctPopSize q.2.2 (r - max 0 q.1.1)
      else 0
  have hΦ_meas : Measurable Φ := by
    have hm_sub : ∀ proj :
        ((List ℕ → ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ)) → (List ℕ → ℝ × Bool × ℕ),
        Measurable proj →
        Measurable fun q : (ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ) ↦
          ctPopSize (proj q.2) (r - max 0 q.1.1) := fun proj hproj ↦
      measurable_uncurry_ctPopSize.comp
        ((measurable_const.sub (measurable_const.max (measurable_fst.comp measurable_fst))).prodMk
          (hproj.comp measurable_snd))
    refine Measurable.ite (measurableSet_lt measurable_const
      (measurable_const.max (measurable_fst.comp measurable_fst))) measurable_const ?_
    exact Measurable.ite
      (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp measurable_fst))
        measurable_const)
      ((hm_sub Prod.fst measurable_fst).add (hm_sub Prod.snd measurable_snd)) measurable_const
  let ψ : (ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ) → ℝ≥0∞ :=
    fun q ↦ if Φ q = i then 1 else 0
  have hψ_meas : Measurable ψ := Measurable.ite
    (measurableSet_eq_fun hΦ_meas measurable_const) measurable_const measurable_const
  have hψ_indep : ∀ τ ξ k₁ k₂ y, ψ ((τ, ξ, k₁), y) = ψ ((τ, ξ, k₂), y) := fun _ _ _ _ _ ↦ rfl
  let G : (ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ) → ℝ≥0∞ :=
    fun q ↦ (q.1.2.2 : ℝ≥0∞) * ψ q
  have hm_mut : Measurable fun q :
      (ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ) ↦
      (q.1.2.2 : ℝ≥0∞) :=
    (measurable_from_nat (α := ℝ≥0∞)).comp
      (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hG_meas : Measurable G := hm_mut.mul hψ_meas
  have hm_triple : Measurable fun ω : List ℕ → ℝ × Bool × ℕ ↦
      (ω [], ctBinaryShift [0] ω, ctBinaryShift [1] ω) :=
    (measurable_pi_apply []).prodMk
      ((measurable_ctBinaryShift [0]).prodMk (measurable_ctBinaryShift [1]))
  have hae_LHS : (fun ω : List ℕ → ℝ × Bool × ℕ ↦
      if ctPopSize ω r = i then ((ω []).2.2 : ℝ≥0∞) else 0) =ᵐ[P]
      fun ω ↦ G (ω [], ctBinaryShift [0] ω, ctBinaryShift [1] ω) := by
    filter_upwards [ae_ctPopSize_eq_root_decomp hb hd ν r] with ω hω
    dsimp [G, ψ, Φ]
    rw [hω]
    split_ifs <;> simp
  have hae_RHS : (fun ω : List ℕ → ℝ × Bool × ℕ ↦
      if ctPopSize ω r = i then (1 : ℝ≥0∞) else 0) =ᵐ[P]
      fun ω ↦ ψ (ω [], ctBinaryShift [0] ω, ctBinaryShift [1] ω) := by
    filter_upwards [ae_ctPopSize_eq_root_decomp hb hd ν r] with ω hω
    dsimp [ψ, Φ]
    rw [hω]
  have hLHS : (∫⁻ ω, (if ctPopSize ω r = i then ((ω []).2.2 : ℝ≥0∞) else 0) ∂P) =
      ∫⁻ q, G q ∂μ_root.prod (P.prod P) := by
    rw [lintegral_congr_ae hae_LHS, ← lintegral_map hG_meas hm_triple,
      ctBinaryTreeMeasure_map_root_children hb hd ν]
  have hRHS : P {ω | ctPopSize ω r = i} = ∫⁻ q, ψ q ∂μ_root.prod (P.prod P) := by
    have hm_set : MeasurableSet {ω : List ℕ → ℝ × Bool × ℕ | ctPopSize ω r = i} :=
      measurableSet_eq_fun (measurable_ctPopSize r) measurable_const
    rw [← one_mul (P _), ← lintegral_indicator_const hm_set (1 : ℝ≥0∞)]
    have hind : ({ω : List ℕ → ℝ × Bool × ℕ | ctPopSize ω r = i}).indicator (fun _ ↦ (1 : ℝ≥0∞)) =
        fun ω ↦ if ctPopSize ω r = i then (1 : ℝ≥0∞) else 0 := by
      ext ω; by_cases h : ctPopSize ω r = i <;> simp [h]
    rw [hind, lintegral_congr_ae hae_RHS, ← lintegral_map hψ_meas hm_triple,
      ctBinaryTreeMeasure_map_root_children hb hd ν]
  let H : ℝ × Bool → ℝ≥0∞ := fun p ↦ ∫⁻ y, ψ ((p.1, p.2, 0), y) ∂P.prod P
  have hH_meas : Measurable H := by
    have hm_f : Measurable fun z : (ℝ × Bool) ×
        ((List ℕ → ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ)) ↦
        ψ ((z.1.1, z.1.2, 0), z.2) :=
      hψ_meas.comp (((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_const)).prodMk measurable_snd)
    exact hm_f.lintegral_prod_right'
  have hG_fub : (∫⁻ q, G q ∂μ_root.prod (P.prod P)) =
      (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) *
        ∫⁻ τ, (∫⁻ ξ, H (τ, ξ) ∂bernoulliMeasure true false p_b) ∂expMeasure (b + d) := by
    rw [lintegral_prod G hG_meas.aemeasurable]
    have h1 : ∀ x : ℝ × Bool × ℕ, (∫⁻ y, G (x, y) ∂P.prod P) = (x.2.2 : ℝ≥0∞) * H (x.1, x.2.1) :=
      fun x ↦ by
        have hψ_x : (fun y ↦ G (x, y)) = fun y ↦ (x.2.2 : ℝ≥0∞) * ψ ((x.1, x.2.1, 0), y) := by
          ext y; rfl
        have hm_y : Measurable fun y ↦ ψ ((x.1, x.2.1, 0), y) :=
          hψ_meas.comp (measurable_const.prodMk measurable_id)
        rw [hψ_x, lintegral_const_mul (x.2.2 : ℝ≥0∞) hm_y]
    simp_rw [h1]
    have hm_outer : Measurable fun x : ℝ × Bool × ℕ ↦ (x.2.2 : ℝ≥0∞) * H (x.1, x.2.1) :=
      ((measurable_from_nat (α := ℝ≥0∞)).comp (measurable_snd.comp measurable_snd)).mul
        (hH_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    change (∫⁻ x : ℝ × Bool × ℕ, (x.2.2 : ℝ≥0∞) * H (x.1, x.2.1)
        ∂(expMeasure (b + d)).prod ((bernoulliMeasure true false p_b).prod ν)) = _
    rw [lintegral_prod _ hm_outer.aemeasurable]
    have h2 : ∀ τ : ℝ, (∫⁻ z : Bool × ℕ, (z.2 : ℝ≥0∞) * H (τ, z.1)
        ∂(bernoulliMeasure true false p_b).prod ν) =
        (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) * ∫⁻ ξ, H (τ, ξ) ∂bernoulliMeasure true false p_b :=
      fun τ ↦ by
        have hm_z : Measurable fun z : Bool × ℕ ↦ (z.2 : ℝ≥0∞) * H (τ, z.1) :=
          ((measurable_from_nat (α := ℝ≥0∞)).comp measurable_snd).mul
            (hH_meas.comp (measurable_const.prodMk measurable_fst))
        rw [lintegral_prod _ hm_z.aemeasurable]
        have h3 : ∀ ξ : Bool, (∫⁻ k : ℕ, (k : ℝ≥0∞) * H (τ, ξ) ∂ν) =
            (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) * H (τ, ξ) := fun ξ ↦
          lintegral_mul_const (H (τ, ξ)) (measurable_from_nat (α := ℝ≥0∞))
        simp_rw [h3]
        have hm_ξ : Measurable fun ξ : Bool ↦ H (τ, ξ) :=
          hH_meas.comp (measurable_const.prodMk measurable_id)
        exact lintegral_const_mul _ hm_ξ
    simp_rw [h2]
    have hm_τ : Measurable fun τ : ℝ ↦ ∫⁻ ξ, H (τ, ξ) ∂bernoulliMeasure true false p_b :=
      Measurable.lintegral_prod_right' (hH_meas.comp (measurable_fst.prodMk measurable_snd))
    exact lintegral_const_mul _ hm_τ
  have hψ_fub : (∫⁻ q, ψ q ∂μ_root.prod (P.prod P)) =
      ∫⁻ τ, (∫⁻ ξ, H (τ, ξ) ∂bernoulliMeasure true false p_b) ∂expMeasure (b + d) := by
    rw [lintegral_prod ψ hψ_meas.aemeasurable]
    have h1 : ∀ x : ℝ × Bool × ℕ, (∫⁻ y, ψ (x, y) ∂P.prod P) = H (x.1, x.2.1) := fun x ↦ by
      have hψ_x : (fun y ↦ ψ (x, y)) = fun y ↦ ψ ((x.1, x.2.1, 0), y) := by
        ext y; exact hψ_indep x.1 x.2.1 x.2.2 0 y
      rw [hψ_x]
    simp_rw [h1]
    have hm_H2 : Measurable fun x : ℝ × Bool × ℕ ↦ H (x.1, x.2.1) :=
      hH_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    change (∫⁻ x : ℝ × Bool × ℕ, H (x.1, x.2.1)
        ∂(expMeasure (b + d)).prod ((bernoulliMeasure true false p_b).prod ν)) = _
    rw [lintegral_prod _ hm_H2.aemeasurable]
    have h2 : ∀ τ : ℝ, (∫⁻ z : Bool × ℕ, H (τ, z.1)
        ∂(bernoulliMeasure true false p_b).prod ν) =
        ∫⁻ ξ, H (τ, ξ) ∂bernoulliMeasure true false p_b := fun τ ↦ by
      have hm_z : Measurable fun z : Bool × ℕ ↦ H (τ, z.1) :=
        hH_meas.comp (measurable_const.prodMk measurable_fst)
      rw [lintegral_prod _ hm_z.aemeasurable]
      simp
    simp_rw [h2]
  rw [hLHS, hRHS, hG_fub, hψ_fub]

private lemma lintegral_natCast_eq_ofReal_integral (ν : Measure ℕ)
    (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) :
    (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) = ENNReal.ofReal (∫ k : ℕ, (k : ℝ) ∂ν) := by
  have heq : (fun k : ℕ ↦ (k : ℝ≥0∞)) = fun k : ℕ ↦ ENNReal.ofReal (k : ℝ) := by
    ext k; exact (ENNReal.ofReal_natCast k).symm
  rw [heq, ofReal_integral_eq_lintegral_ofReal hν_int
    (Eventually.of_forall fun k ↦ Nat.cast_nonneg k)]

private lemma measurable_prob_ctPopSize_eq (b d : ℝ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (i : ℕ) :
    Measurable fun r : ℝ ↦ (ctBinaryTreeMeasure b d ν) {ω | ctPopSize ω r = i} := by
  let S : Set (ℝ × (List ℕ → ℝ × Bool × ℕ)) := {p | ctPopSize p.2 p.1 = i}
  have hS : MeasurableSet S := measurableSet_eq_fun measurable_uncurry_ctPopSize measurable_const
  let F : ℝ × (List ℕ → ℝ × Bool × ℕ) → ℝ≥0∞ := S.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator hS
  have heq : (fun r : ℝ ↦ (ctBinaryTreeMeasure b d ν) {ω | ctPopSize ω r = i}) =
      fun r ↦ ∫⁻ ω, F (r, ω) ∂ctBinaryTreeMeasure b d ν := by
    ext r
    have hm_r : MeasurableSet {ω : List ℕ → ℝ × Bool × ℕ | ctPopSize ω r = i} :=
      measurableSet_eq_fun (measurable_ctPopSize r) measurable_const
    have hind : (fun ω : List ℕ → ℝ × Bool × ℕ ↦ F (r, ω)) =
        {ω | ctPopSize ω r = i}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext ω; by_cases h : ctPopSize ω r = i <;> simp [F, S, h]
    rw [hind, lintegral_indicator_const hm_r (1 : ℝ≥0∞), one_mul]
  rw [heq]
  exact hF.lintegral_prod_right'

private lemma lintegral_ctNeutralSFS_eq_tsum {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (i : ℕ) (t : ℝ) :
    (∫⁻ ω_tree, (ctNeutralSFS ω_tree i t : ℝ≥0∞) ∂ctBinaryTreeMeasure b d ν) =
      ∑' k : ℕ, ((2 ^ (k + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((b / (b + d)) ^ (k + 1)) *
        ∫⁻ a, ENNReal.ofReal (gammaPDFReal ((k + 1 : ℕ) : ℝ) (b + d) a) *
          (if a ≤ t then ENNReal.ofReal (∫ j : ℕ, (j : ℝ) ∂ν) *
            (ctBinaryTreeMeasure b d ν) {ω' | ctPopSize ω' (t - a) = i} else 0) := by
  let P := ctBinaryTreeMeasure b d ν
  let term : List ℕ → (List ℕ → ℝ × Bool × ℕ) → ℝ≥0∞ := fun u ω_tree ↦
    if u ≠ [] ∧ ctBinaryAlive ω_tree u = true ∧ ctBirthTime ω_tree u ≤ t ∧
        ctPopSize (ctBinaryShift u ω_tree) (t - ctBirthTime ω_tree u) = i then
      ((ω_tree u).2.2 : ℝ≥0∞)
    else 0
  have hterm_meas : ∀ u, Measurable (term u) := fun u ↦ by
    by_cases hne : u = []
    · subst hne; simp [term]
    · have hcond : MeasurableSet {ω_tree : List ℕ → ℝ × Bool × ℕ |
          u ≠ [] ∧ ctBinaryAlive ω_tree u = true ∧ ctBirthTime ω_tree u ≤ t ∧
          ctPopSize (ctBinaryShift u ω_tree) (t - ctBirthTime ω_tree u) = i} := by
        simp only [hne, ne_eq, not_false_eq_true, true_and, Set.ofPred_and]
        refine (measurable_ctBinaryAlive u (measurableSet_singleton true)).inter ?_
        refine (measurableSet_le (measurable_ctBirthTime u) measurable_const).inter ?_
        exact measurableSet_eq_fun (measurable_uncurry_ctPopSize.comp
          ((measurable_const.sub (measurable_ctBirthTime u)).prodMk
            (measurable_ctBinaryShift u))) measurable_const
      refine Measurable.ite hcond ?_ measurable_const
      exact (measurable_from_nat (α := ℝ≥0∞)).comp
        (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply u)))
  have hae_sum : (fun ω_tree ↦ (ctNeutralSFS ω_tree i t : ℝ≥0∞)) =ᵐ[P]
      fun ω_tree ↦ ∑' u : List ℕ, term u ω_tree := by
    filter_upwards [ae_finite_ctBornSet hb hd ν t] with ω_tree hfin
    rw [ctNeutralSFS_of_finite hfin i, Nat.cast_sum]
    let S := hfin.toFinset.filter fun u ↦ u ≠ [] ∧ ctSubtreePopSize ω_tree u t = i
    rw [tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_filter, Set.Finite.mem_toFinset, mem_ctBornSet_iff] at hu
      have hsub := ctSubtreePopSize_eq_ctPopSize_shift hu.1.1 t
      simp only [term, hu.2.1, ne_eq, not_false_eq_true, hu.1.1, hu.1.2, ← hsub, hu.2.2,
        and_self, ↓reduceIte]
    · intro u hu
      simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, mem_ctBornSet_iff, not_and] at hu
      by_cases hne : u = []
      · simp [term, hne]
      · by_cases ha : ctBinaryAlive ω_tree u = true
        · by_cases hb_le : ctBirthTime ω_tree u ≤ t
          · have hneq : ctSubtreePopSize ω_tree u t ≠ i := hu ⟨ha, hb_le⟩ hne
            rw [ctSubtreePopSize_eq_ctPopSize_shift ha t] at hneq
            simp [term, hne, ha, hb_le, hneq]
          · simp [term, hne, ha, hb_le]
        · simp [term, hne, ha]
  have hzero_nonbin : ∀ u : List ℕ, ¬ (∀ j ∈ u, j < 2) → (∫⁻ ω_tree, term u ω_tree ∂P) = 0 :=
    fun u hnb ↦ by
      have h0 : term u = 0 := by
        ext ω_tree; dsimp [term]
        rw [ite_eq_right_iff.mpr fun hc ↦ (hnb (lt_two_of_ctBinaryAlive hc.2.1)).elim]
      simp [h0]
  have hnil : (∫⁻ ω_tree, term [] ω_tree ∂P) = 0 := by
    have h0 : term [] = 0 := by ext ω_tree; simp [term]
    simp [h0]
  rw [lintegral_congr_ae hae_sum, lintegral_tsum fun u ↦ (hterm_meas u).aemeasurable,
    tsum_ennreal_binaryWords_ne_nil hnil hzero_nonbin]
  let F : ℝ × (List ℕ → ℝ × Bool × ℕ) → ℝ≥0∞ := fun z ↦
    if z.1 ≤ t ∧ ctPopSize z.2 (t - z.1) = i then ((z.2 []).2.2 : ℝ≥0∞) else 0
  have hF_meas : Measurable F := by
    have hcond : MeasurableSet {z : ℝ × (List ℕ → ℝ × Bool × ℕ) |
        z.1 ≤ t ∧ ctPopSize z.2 (t - z.1) = i} := by
      rw [Set.ofPred_and]
      exact (measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_eq_fun
          (measurable_uncurry_ctPopSize.comp ((measurable_const.sub measurable_fst).prodMk
            measurable_snd)) measurable_const)
    refine Measurable.ite hcond ?_ measurable_const
    exact (measurable_from_nat (α := ℝ≥0∞)).comp
      (measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply []).comp measurable_snd)))
  let g_pop : ℝ → ℝ≥0∞ := fun a ↦
    if a ≤ t then ENNReal.ofReal (∫ j : ℕ, (j : ℝ) ∂ν) * P {ω' | ctPopSize ω' (t - a) = i} else 0
  have hg_meas : Measurable g_pop := by
    refine Measurable.ite (measurableSet_le measurable_id measurable_const) ?_ measurable_const
    exact measurable_const.mul ((measurable_prob_ctPopSize_eq b d ν i).comp
      (measurable_const.sub measurable_id))
  refine tsum_congr fun k ↦ ?_
  have hword : ∀ u ∈ binaryWords (k + 1), (∫⁻ ω_tree, term u ω_tree ∂P) =
      ENNReal.ofReal ((b / (b + d)) ^ (k + 1)) *
        ∫⁻ a, ENNReal.ofReal (gammaPDFReal ((k + 1 : ℕ) : ℝ) (b + d) a) * g_pop a := by
    intro u hu
    rcases mem_binaryWords_iff.mp hu with ⟨hlen, hbin⟩
    have hne : u ≠ [] := by intro h; simp [h] at hlen
    have hcongr : term u = fun ω_tree ↦
        if ctBinaryAlive ω_tree u = true then
          F (ctBirthTime ω_tree u, ctBinaryShift u ω_tree)
        else 0 := by
      ext ω_tree
      dsimp [term, F]
      by_cases ha : ctBinaryAlive ω_tree u = true <;>
        by_cases hb_le : ctBirthTime ω_tree u ≤ t <;>
        by_cases hpop : ctPopSize (ctBinaryShift u ω_tree) (t - ctBirthTime ω_tree u) = i <;>
        simp [hne, ha, hb_le, hpop]
    rw [hcongr, lintegral_ctBinaryAlive_birthTime_shift hb hd ν hbin hF_meas, hlen]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have h1 : (fun a : ℝ ↦ ∫⁻ ω', F (a, ω') ∂ctBinaryTreeMeasure b d ν) = g_pop := by
      ext a
      by_cases ha : a ≤ t
      · simp only [F, g_pop, ha, true_and, ↓reduceIte]
        rw [lintegral_ite_ctPopSize_mul_root_mut hb hd ν i (t - a),
          lintegral_natCast_eq_ofReal_integral ν hν_int]
      · simp [F, g_pop, ha]
    rw [lintegral_prod F hF_meas.aemeasurable, h1,
      TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
      lintegral_withDensity_eq_lintegral_mul volume
        (f := fun x ↦ ENNReal.ofReal (gammaPDFReal ((k + 1 : ℕ) : ℝ) (b + d) x))
        (ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)) hg_meas]
    rfl
  rw [Finset.sum_congr rfl hword, Finset.sum_const, card_binaryWords, nsmul_eq_mul, ← mul_assoc]

private lemma tsum_gammaPDF_mul_eq {b d ω_mut t : ℝ} (hb : 0 < b) (hd : 0 ≤ d)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (i : ℕ)
    (hω_eq : 2 * ∫ j : ℕ, (j : ℝ) ∂ν = ω_mut) (a : ℝ) :
    (∑' k : ℕ, ((2 ^ (k + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((b / (b + d)) ^ (k + 1)) *
        (ENNReal.ofReal (gammaPDFReal ((k + 1 : ℕ) : ℝ) (b + d) a) *
          (if a ≤ t then ENNReal.ofReal (∫ j : ℕ, (j : ℝ) ∂ν) *
            (ctBinaryTreeMeasure b d ν) {ω' | ctPopSize ω' (t - a) = i} else 0))) =
      (Icc (0 : ℝ) t).indicator (fun x ↦ ENNReal.ofReal (ω_mut * b * Real.exp ((b - d) * x) *
        (ctBinaryTreeMeasure b d ν).real {ω' | ctPopSize ω' (t - x) = i})) a := by
  have hbd : 0 < b + d := by linarith
  have hμ₁_nonneg : 0 ≤ ∫ j : ℕ, (j : ℝ) ∂ν := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  by_cases ha : a ∈ Icc (0 : ℝ) t
  · rw [Set.indicator_of_mem ha]
    have ha0 : 0 ≤ a := ha.1
    have hat : a ≤ t := ha.2
    have hk_eq : ∀ k : ℕ,
        ((2 ^ (k + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((b / (b + d)) ^ (k + 1)) *
          (ENNReal.ofReal (gammaPDFReal ((k + 1 : ℕ) : ℝ) (b + d) a) *
            (if a ≤ t then ENNReal.ofReal (∫ j : ℕ, (j : ℝ) ∂ν) *
              (ctBinaryTreeMeasure b d ν) {ω' | ctPopSize ω' (t - a) = i} else 0)) =
          ENNReal.ofReal (2 * b * ((2 * b * a) ^ k / (k.factorial : ℝ)) *
            Real.exp (-((b + d) * a))) *
            (ENNReal.ofReal (∫ j : ℕ, (j : ℝ) ∂ν) *
              (ctBinaryTreeMeasure b d ν) {ω' | ctPopSize ω' (t - a) = i}) := fun k ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ (h hat).elim, ← mul_assoc,
        TauCeti.Probability.gammaPDFReal_nat_eq (Nat.le_add_left 1 k) ha0, Nat.add_sub_cancel,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (div_nonneg hb.le hbd.le) _))]
      congr 2
      push_cast
      rw [div_pow, mul_pow, mul_pow]
      have hbd_ne : (b + d) ^ (k + 1) ≠ 0 := pow_ne_zero _ hbd.ne'
      field_simp [hbd_ne]
      ring
    simp_rw [hk_eq, ENNReal.tsum_mul_right]
    have hsumm : Summable fun k : ℕ ↦
        2 * b * ((2 * b * a) ^ k / (k.factorial : ℝ)) * Real.exp (-((b + d) * a)) :=
      ((Real.summable_pow_div_factorial (2 * b * a)).mul_left (2 * b)).mul_right
        (Real.exp (-((b + d) * a)))
    have hnn : ∀ k : ℕ,
        0 ≤ 2 * b * ((2 * b * a) ^ k / (k.factorial : ℝ)) * Real.exp (-((b + d) * a)) :=
      fun k ↦ by positivity
    have htsum_exp : (∑' k : ℕ, (2 * b * a) ^ k / (k.factorial : ℝ)) = Real.exp (2 * b * a) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsumm, tsum_mul_right, tsum_mul_left, htsum_exp]
    have hexp : 2 * b * Real.exp (2 * b * a) * Real.exp (-((b + d) * a)) =
        2 * b * Real.exp ((b - d) * a) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hP_real : (ctBinaryTreeMeasure b d ν) {ω' | ctPopSize ω' (t - a) = i} =
        ENNReal.ofReal ((ctBinaryTreeMeasure b d ν).real {ω' | ctPopSize ω' (t - a) = i}) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [hexp, hP_real, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hμ₁_nonneg)]
    congr 1
    calc
      2 * b * Real.exp ((b - d) * a) * (∫ j : ℕ, (j : ℝ) ∂ν) *
          (ctBinaryTreeMeasure b d ν).real {ω' | ctPopSize ω' (t - a) = i}
        = (2 * ∫ j : ℕ, (j : ℝ) ∂ν) * b * Real.exp ((b - d) * a) *
            (ctBinaryTreeMeasure b d ν).real {ω' | ctPopSize ω' (t - a) = i} := by ring
      _ = ω_mut * b * Real.exp ((b - d) * a) *
            (ctBinaryTreeMeasure b d ν).real {ω' | ctPopSize ω' (t - a) = i} := by rw [hω_eq]
  · rw [Set.indicator_of_notMem ha]
    have hzero_k : ∀ k : ℕ,
        ((2 ^ (k + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((b / (b + d)) ^ (k + 1)) *
          (ENNReal.ofReal (gammaPDFReal ((k + 1 : ℕ) : ℝ) (b + d) a) *
            (if a ≤ t then ENNReal.ofReal (∫ j : ℕ, (j : ℝ) ∂ν) *
              (ctBinaryTreeMeasure b d ν) {ω' | ctPopSize ω' (t - a) = i} else 0)) = 0 :=
      fun k ↦ by
        rcases not_and_or.mp ha with ha0 | hat
        · rw [gammaPDFReal, ite_eq_right_iff.mpr fun h ↦ (ha0 h).elim, ENNReal.ofReal_zero,
            zero_mul, mul_zero]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hat h).elim, mul_zero, mul_zero]
    simp_rw [hzero_k]
    simp

private lemma lintegral_ctNeutralSFS {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ ω_tree, (ctNeutralSFS ω_tree i t : ℝ≥0∞) ∂ctBinaryTreeMeasure b d ν) =
      ENNReal.ofReal (∫ a in (0 : ℝ)..t,
        (2 * ∫ k : ℕ, (k : ℝ) ∂ν) * b * Real.exp ((b - d) * a) *
          (ctBinaryTreeMeasure b d ν).real {ω' | ctPopSize ω' (t - a) = i}) := by
  let P := ctBinaryTreeMeasure b d ν
  let ω_mut : ℝ := 2 * ∫ k : ℕ, (k : ℝ) ∂ν
  have hω_nonneg : 0 ≤ ω_mut :=
    mul_nonneg zero_le_two (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
  let g_pop : ℝ → ℝ≥0∞ := fun a ↦
    if a ≤ t then ENNReal.ofReal (∫ j : ℕ, (j : ℝ) ∂ν) * P {ω' | ctPopSize ω' (t - a) = i} else 0
  have hg_meas : Measurable g_pop := by
    refine Measurable.ite (measurableSet_le measurable_id measurable_const) ?_ measurable_const
    exact measurable_const.mul ((measurable_prob_ctPopSize_eq b d ν i).comp
      (measurable_const.sub measurable_id))
  rw [lintegral_ctNeutralSFS_eq_tsum hb hd ν hν_int i t]
  have hconst_in : ∀ k : ℕ,
      ((2 ^ (k + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((b / (b + d)) ^ (k + 1)) *
        (∫⁻ a, ENNReal.ofReal (gammaPDFReal ((k + 1 : ℕ) : ℝ) (b + d) a) * g_pop a) =
        ∫⁻ a, ((2 ^ (k + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((b / (b + d)) ^ (k + 1)) *
          (ENNReal.ofReal (gammaPDFReal ((k + 1 : ℕ) : ℝ) (b + d) a) * g_pop a) := fun k ↦ by
    have hm_integrand : Measurable fun a : ℝ ↦
        ENNReal.ofReal (gammaPDFReal ((k + 1 : ℕ) : ℝ) (b + d) a) * g_pop a :=
      (ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)).mul hg_meas
    exact (lintegral_const_mul _ hm_integrand).symm
  have hm_term : ∀ k : ℕ, Measurable fun a : ℝ ↦
      ((2 ^ (k + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((b / (b + d)) ^ (k + 1)) *
        (ENNReal.ofReal (gammaPDFReal ((k + 1 : ℕ) : ℝ) (b + d) a) * g_pop a) := fun k ↦
    measurable_const.mul
      ((ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)).mul hg_meas)
  rw [tsum_congr hconst_in, ← lintegral_tsum fun k ↦ (hm_term k).aemeasurable]
  let h_real : ℝ → ℝ := fun a ↦
    ω_mut * b * Real.exp ((b - d) * a) * P.real {ω' | ctPopSize ω' (t - a) = i}
  have hsum_eq : (fun a : ℝ ↦ ∑' k : ℕ, ((2 ^ (k + 1) : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal ((b / (b + d)) ^ (k + 1)) *
      (ENNReal.ofReal (gammaPDFReal ((k + 1 : ℕ) : ℝ) (b + d) a) * g_pop a)) =
      (Icc (0 : ℝ) t).indicator fun x ↦ ENNReal.ofReal (h_real x) := by
    ext a
    exact tsum_gammaPDF_mul_eq hb hd ν i rfl a
  rw [hsum_eq, lintegral_indicator measurableSet_Icc, setLIntegral_congr Ioc_ae_eq_Icc.symm]
  have hm_real : Measurable h_real := by
    have hm_P : Measurable fun a : ℝ ↦ P.real {ω' | ctPopSize ω' (t - a) = i} :=
      ENNReal.measurable_toReal.comp
        ((measurable_prob_ctPopSize_eq b d ν i).comp (measurable_const.sub measurable_id))
    exact (Continuous.measurable (by fun_prop)).mul hm_P
  have hint_Ioc : IntegrableOn h_real (Ioc (0 : ℝ) t) := by
    refine (integrableOn_const (C := ω_mut * b * Real.exp (b * t))
      (hs := measure_Ioc_lt_top.ne)).mono' hm_real.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    have hexp_le : Real.exp ((b - d) * a) ≤ Real.exp (b * t) := Real.exp_le_exp.mpr <|
      (mul_le_mul_of_nonneg_right (by linarith) ha.1.le).trans
        (mul_le_mul_of_nonneg_left ha.2 hb.le)
    have hnonneg : 0 ≤ h_real a :=
      mul_nonneg (mul_nonneg (mul_nonneg hω_nonneg hb.le) (Real.exp_pos _).le)
        measureReal_nonneg
    rw [Real.norm_of_nonneg hnonneg]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hω_nonneg hb.le))
      measureReal_le_one measureReal_nonneg (by positivity)).trans_eq (mul_one _)
  have hnn_Ioc : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) t)] h_real :=
    Eventually.of_forall fun a ↦
      mul_nonneg (mul_nonneg (mul_nonneg hω_nonneg hb.le) (Real.exp_pos _).le) measureReal_nonneg
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc hnn_Ioc,
    intervalIntegral.integral_of_le ht]

/-- Integrability of the neutral site frequency spectrum `ProbabilityTheory.ctNeutralSFS` under
`ProbabilityTheory.ctBinaryTreeMeasure` whenever $b > 0$, $d \ge 0$, and the per-birth mutation
count has finite mean under $\nu$. -/
theorem integrable_ctNeutralSFS {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (i : ℕ) (t : ℝ) :
    Integrable (fun ω ↦ (ctNeutralSFS ω i t : ℝ)) (ctBinaryTreeMeasure b d ν) := by
  refine ⟨(measurable_from_nat.comp (measurable_ctNeutralSFS i t)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
  have heq : (fun ω ↦ ENNReal.ofReal (ctNeutralSFS ω i t : ℝ)) =
      fun ω ↦ (ctNeutralSFS ω i t : ℝ≥0∞) := by
    ext ω; exact ENNReal.ofReal_natCast _
  rw [heq]
  rcases lt_or_ge t 0 with ht | ht
  · have hzero : (fun ω : List ℕ → ℝ × Bool × ℕ ↦ (ctNeutralSFS ω i t : ℝ≥0∞)) = fun _ ↦ 0 := by
      ext ω
      have hemp : ctBornSet ω t = ∅ := by
        ext u
        simp only [mem_ctBornSet_iff, mem_empty_iff_false, iff_false, not_and]
        intro _; linarith [ctBirthTime_nonneg ω u]
      have hfin : (ctBornSet ω t).Finite := hemp ▸ finite_empty
      rw [ctNeutralSFS_of_finite hfin i]
      have hto : hfin.toFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu; rw [Set.Finite.mem_toFinset, hemp] at hu; exact hu
      simp [hto]
    rw [hzero, lintegral_zero]
    exact ENNReal.zero_lt_top
  · rw [lintegral_ctNeutralSFS hb hd ν hν_int i ht]
    exact ENNReal.ofReal_lt_top

/-- Birth-time integral representation of the expected neutral site frequency spectrum: for all
$b > 0$, $d \ge 0$, $t \ge 0$, and $i \in \mathbb{N}$,
$\mathbb{E}_{b, d, \nu}[S_i^{(1)}(t)] = \int_0^t \omega b e^{(b - d)a}\,
\mathbb{Q}_{b, d, \nu}(Z(t - a) = i)\,\mathrm{d}a$ where $\omega = 2\mathbb{E}_\nu[M]$. -/
theorem integral_ctNeutralSFS_eq_intervalIntegral {b d ω : ℝ} (hb : 0 < b) (hd : 0 ≤ d)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) {t : ℝ} (ht : 0 ≤ t) (i : ℕ) :
    ∫ ω_tree, (ctNeutralSFS ω_tree i t : ℝ) ∂ctBinaryTreeMeasure b d ν =
      ∫ a in (0 : ℝ)..t,
        ω * b * Real.exp ((b - d) * a) *
          (ctBinaryTreeMeasure b d ν).real {ω' | ctPopSize ω' (t - a) = i} := by
  have hω_eq : 2 * ∫ k : ℕ, (k : ℝ) ∂ν = ω := by rw [hν_mean]; ring
  have hω_nonneg : 0 ≤ ω := by
    rw [← hω_eq]
    exact mul_nonneg zero_le_two (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
  have hint_nonneg : 0 ≤ ∫ a in (0 : ℝ)..t,
      ω * b * Real.exp ((b - d) * a) *
        (ctBinaryTreeMeasure b d ν).real {ω' | ctPopSize ω' (t - a) = i} := by
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_nonneg measurableSet_Ioc fun a _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg hω_nonneg hb.le) (Real.exp_pos _).le)
        measureReal_nonneg
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Nat.cast_nonneg _) hint_nonneg,
    ofReal_integral_eq_lintegral_ofReal (integrable_ctNeutralSFS hb hd ν hν_int i t)
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
  have heq : (fun ω_tree ↦ ENNReal.ofReal (ctNeutralSFS ω_tree i t : ℝ)) =
      fun ω_tree ↦ (ctNeutralSFS ω_tree i t : ℝ≥0∞) := by
    ext ω_tree; exact ENNReal.ofReal_natCast _
  rw [heq, lintegral_ctNeutralSFS hb hd ν hν_int i ht, hω_eq]

private lemma sfsIntegrand_continuousOn {b d : ℝ} (hd : 0 ≤ d) (hdb : d < b) (i : ℕ) :
    ContinuousOn (fun y : ℝ ↦ (1 - y) / (1 - (d / b) * y) * y ^ (i - 1)) (Icc 0 1) := by
  have hb : 0 < b := lt_of_le_of_lt hd hdb
  refine ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ ?_)
    (by fun_prop)
  have h1 : (d / b) * y ≤ d / b :=
    mul_le_of_le_one_right (div_nonneg hd hb.le) hy.2
  have h2 : d / b < 1 := (div_lt_one hb).mpr hdb
  linarith

/-- Closed-form supercritical expected neutral site frequency spectrum: for $0 \le d < b$,
$t \ge 0$, and $i \ge 1$,
$\mathbb{E}_{b, d, \nu}[S_i^{(1)}(t)] = \omega e^{(b - d)t}
\int_0^{(e^{(b-d)t}-1)/(e^{(b-d)t}-d/b)} \frac{1 - y}{1 - (d/b)y} y^{i - 1}\,\mathrm{d}y$. -/
theorem integral_ctNeutralSFS {b d ω : ℝ} (hd : 0 ≤ d) (hdb : d < b) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) {t : ℝ} (ht : 0 ≤ t) {i : ℕ} (hi : 1 ≤ i) :
    ∫ ω_tree, (ctNeutralSFS ω_tree i t : ℝ) ∂ctBinaryTreeMeasure b d ν =
      ω * Real.exp ((b - d) * t) *
        ∫ y in (0 : ℝ)..((Real.exp ((b - d) * t) - 1) / (Real.exp ((b - d) * t) - d / b)),
          (1 - y) / (1 - (d / b) * y) * y ^ (i - 1) := by
  have hb : 0 < b := lt_of_le_of_lt hd hdb
  have hlam : 0 < b - d := sub_pos.mpr hdb
  rw [integral_ctNeutralSFS_eq_intervalIntegral hb hd ν hν_int hν_mean ht i]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun v ↦ ω * b * Real.exp ((b - d) * (t - v)) *
      (ctBinaryTreeMeasure b d ν).real {ω' | ctPopSize ω' v = i}) t (a := 0) (b := t)
  simp only [sub_sub_cancel, sub_self, sub_zero] at hsub
  rw [hsub]
  let g : ℝ → ℝ := fun y ↦ (1 - y) / (1 - (d / b) * y) * y ^ (i - 1)
  let yFn : ℝ → ℝ := fun v ↦ (Real.exp ((b - d) * v) - 1) / (Real.exp ((b - d) * v) - d / b)
  let yDeriv : ℝ → ℝ := fun v ↦
    (b - d) ^ 2 * Real.exp ((b - d) * v) / (b * (Real.exp ((b - d) * v) - d / b) ^ 2)
  have hD_pos : ∀ v ∈ uIcc 0 t, 0 < Real.exp ((b - d) * v) - d / b := fun v hv ↦ by
    rw [uIcc_of_le ht] at hv
    have hE : 1 ≤ Real.exp ((b - d) * v) := Real.one_le_exp (mul_nonneg hlam.le hv.1)
    have hdb1 : d / b < 1 := (div_lt_one hb).mpr hdb
    linarith
  have hy_deriv : ∀ v ∈ uIcc 0 t, HasDerivAt yFn (yDeriv v) v := fun v hv ↦ by
    have hd_exp : HasDerivAt (fun x ↦ Real.exp ((b - d) * x))
        ((b - d) * Real.exp ((b - d) * v)) v := by
      simpa [mul_comm] using ((hasDerivAt_id v).const_mul (b - d)).exp
    have hd_num : HasDerivAt (fun x ↦ Real.exp ((b - d) * x) - 1)
        ((b - d) * Real.exp ((b - d) * v)) v := hd_exp.sub_const 1
    have hd_den : HasDerivAt (fun x ↦ Real.exp ((b - d) * x) - d / b)
        ((b - d) * Real.exp ((b - d) * v)) v := hd_exp.sub_const (d / b)
    refine (hd_num.div hd_den (hD_pos v hv).ne').congr_deriv ?_
    dsimp [yDeriv]
    have hD_ne : Real.exp ((b - d) * v) - d / b ≠ 0 := (hD_pos v hv).ne'
    field_simp [hb.ne', hD_ne]
    ring
  have hy_deriv_cont : ContinuousOn yDeriv (uIcc 0 t) := by
    refine ContinuousOn.div (by fun_prop) (ContinuousOn.mul continuousOn_const
      ((ContinuousOn.pow (by fun_prop) 2))) fun v hv ↦ ?_
    exact mul_ne_zero hb.ne' (pow_ne_zero 2 (hD_pos v hv).ne')
  have hg_cont : ContinuousOn g (yFn '' uIcc 0 t) := by
    refine (sfsIntegrand_continuousOn hd hdb i).mono ?_
    rintro y ⟨v, hv, rfl⟩
    rw [uIcc_of_le ht] at hv
    have hE : 1 ≤ Real.exp ((b - d) * v) := Real.one_le_exp (mul_nonneg hlam.le hv.1)
    have hDp : 0 < Real.exp ((b - d) * v) - d / b := hD_pos v (by rw [uIcc_of_le ht]; exact hv)
    have hdb_lt : d / b < 1 := (div_lt_one hb).mpr hdb
    exact ⟨div_nonneg (sub_nonneg.mpr hE) hDp.le, (div_le_one hDp).mpr (by linarith)⟩
  have hcongr : EqOn
      (fun v ↦ ω * b * Real.exp ((b - d) * (t - v)) *
        (ctBinaryTreeMeasure b d ν).real {ω' | ctPopSize ω' v = i})
      (fun v ↦ ω * Real.exp ((b - d) * t) * ((g ∘ yFn) v * yDeriv v))
      (uIcc 0 t) := fun v hv ↦ by
    rw [uIcc_of_le ht] at hv
    dsimp only
    rw [ctBinaryTreeMeasure_real_ctPopSize_eq hd hdb ν hv.1 hi]
    dsimp [Function.comp_def, g, yFn, yDeriv]
    set r := d / b
    set E := Real.exp ((b - d) * v)
    set e := Real.exp (-((b - d) * v))
    have hr_eq : b * (1 - r) = b - d := by dsimp [r]; field_simp [hb.ne']
    have h1r_ne : 1 - r ≠ 0 := by
      have : r < 1 := (div_lt_one hb).mpr hdb
      linarith
    have hEe : E * e = 1 := by dsimp [E, e]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hE_pos : 0 < E := Real.exp_pos _
    have hD_pos_v : 0 < E - r := hD_pos v (by rw [uIcc_of_le ht]; exact hv)
    have hd_pos_v : 0 < 1 - r * e := by
      have hmul : E * (1 - r * e) = E - r := by
        calc E * (1 - r * e) = E - r * (E * e) := by ring
          _ = E - r := by rw [hEe, mul_one]
      exact pos_of_mul_pos_right (hmul.symm ▸ hD_pos_v) hE_pos.le
    have h1y : 1 - (E - 1) / (E - r) = (1 - r) / (E - r) := by
      field_simp [hD_pos_v.ne']; ring
    have h1dy : 1 - r * ((E - 1) / (E - r)) = (1 - r) * E / (E - r) := by
      field_simp [hD_pos_v.ne']; ring
    have hy_eq : (E - 1) / (E - r) = (1 - e) / (1 - r * e) := by
      rw [div_eq_div_iff hD_pos_v.ne' hd_pos_v.ne']
      calc (E - 1) * (1 - r * e) = E - 1 - r * (E * e) + r * e := by ring
        _ = E - r - (E * e) + r * e := by rw [hEe, mul_one]; ring
        _ = (1 - e) * (E - r) := by ring
    have hquot : (1 - (E - 1) / (E - r)) / (1 - r * ((E - 1) / (E - r))) = e := by
      rw [h1y, h1dy]
      field_simp [h1r_ne, hD_pos_v.ne', hE_pos.ne']
      exact hEe.symm
    have hE_eq_pow : E - r = E * (1 - r * e) := by
      calc E - r = E - r * (E * e) := by rw [hEe, mul_one]
        _ = E * (1 - r * e) := by ring
    have hexp_t : Real.exp ((b - d) * (t - v)) = Real.exp ((b - d) * t) * e := by
      dsimp [e]; rw [← Real.exp_add]; congr 1; ring
    rw [hquot, hy_eq, div_pow, hexp_t, hE_eq_pow]
    have hpow_split : (1 - r * e) ^ (i + 1) = (1 - r * e) ^ (i - 1) * (1 - r * e) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have hpow_ne : (1 - r * e) ^ (i - 1) ≠ 0 := pow_ne_zero _ hd_pos_v.ne'
    have hr_sq : (b - d) ^ 2 = (b * (1 - r)) ^ 2 := congrArg (· ^ 2) hr_eq.symm
    rw [hpow_split, hr_sq]
    calc
      ω * b * (Real.exp ((b - d) * t) * e) *
          ((b * (1 - r)) ^ 2 * e * (1 - e) ^ (i - 1) /
            (b ^ 2 * ((1 - r * e) ^ (i - 1) * (1 - r * e) ^ 2)))
        = ω * Real.exp ((b - d) * t) * (b * (1 - r)) ^ 2 * (E * e) ^ 2 * (1 - e) ^ (i - 1) /
            (b * (1 - r * e) ^ (i - 1) * (1 - r * e) ^ 2 * E ^ 2) := by
          field_simp [hb.ne', hd_pos_v.ne', hE_pos.ne', hpow_ne]
      _ = ω * Real.exp ((b - d) * t) * (b * (1 - r)) ^ 2 * (E * e) * (1 - e) ^ (i - 1) /
            (b * (1 - r * e) ^ (i - 1) * (1 - r * e) ^ 2 * E ^ 2) := by
          rw [hEe, one_pow]
      _ = ω * Real.exp ((b - d) * t) *
            (e * ((1 - e) ^ (i - 1) / (1 - r * e) ^ (i - 1)) *
              ((b * (1 - r)) ^ 2 * E / (b * (E * (1 - r * e)) ^ 2))) := by
          field_simp [hb.ne', hd_pos_v.ne', hE_pos.ne', hpow_ne]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_deriv' hy_deriv hy_deriv_cont hg_cont]
  have hy0 : yFn 0 = 0 := by simp [yFn]
  rw [hy0]

/-- Large-time exponential asymptotic equivalence for the expected neutral site frequency spectrum
in the supercritical regime $0 \le d < b$, for every frequency $i \ge 1$:
$\mathbb{E}_{b, d, \nu}[S_i^{(1)}(t)] \sim_{t \to \infty}
\omega e^{(b - d)t} \int_0^1 \frac{1 - y}{1 - (d/b)y} y^{i - 1}\,\mathrm{d}y$. -/
theorem isEquivalent_integral_ctNeutralSFS {b d ω : ℝ} (hd : 0 ≤ d) (hdb : d < b)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) {i : ℕ} (hi : 1 ≤ i) :
    (fun t : ℝ ↦ ∫ ω_tree, (ctNeutralSFS ω_tree i t : ℝ) ∂ctBinaryTreeMeasure b d ν)
      ~[atTop]
      (fun t : ℝ ↦
        ω * Real.exp ((b - d) * t) *
          ∫ y in (0 : ℝ)..1, (1 - y) / (1 - (d / b) * y) * y ^ (i - 1)) := by
  have hb : 0 < b := lt_of_le_of_lt hd hdb
  have hlam : 0 < b - d := sub_pos.mpr hdb
  have hω_nonneg : 0 ≤ ω := by
    have h0 : 0 ≤ ∫ k : ℕ, (k : ℝ) ∂ν := integral_nonneg fun _ ↦ Nat.cast_nonneg _
    linarith [hν_mean]
  rcases eq_or_lt_of_le hω_nonneg with rfl | hω_pos
  · refine Filter.EventuallyEq.isEquivalent ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [integral_ctNeutralSFS hd hdb ν hν_int hν_mean ht hi]
    simp
  · let g : ℝ → ℝ := fun y ↦ (1 - y) / (1 - (d / b) * y) * y ^ (i - 1)
    let I_lim : ℝ := ∫ y in (0 : ℝ)..1, g y
    have hg_cont : ContinuousOn g (Icc 0 1) := sfsIntegrand_continuousOn hd hdb i
    have hI_pos : 0 < I_lim := by
      refine intervalIntegral.integral_pos zero_lt_one hg_cont (fun y hy ↦ ?_)
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      · have hden : 0 < 1 - (d / b) * y := by
          have h1 : (d / b) * y ≤ d / b := mul_le_of_le_one_right (div_nonneg hd hb.le) hy.2
          have h2 : d / b < 1 := (div_lt_one hb).mpr hdb
          linarith
        exact mul_nonneg (div_nonneg (sub_nonneg.mpr hy.2) hden.le) (pow_nonneg hy.1.le _)
      · dsimp [g]
        have hden : 0 < 1 - (d / b) * (1 / 2 : ℝ) := by
          have h2 : d / b < 1 := (div_lt_one hb).mpr hdb
          linarith [div_nonneg hd hb.le]
        exact mul_pos (div_pos (by norm_num) hden) (pow_pos (by norm_num) _)
    let yTop : ℝ → ℝ := fun t ↦ (Real.exp ((b - d) * t) - 1) / (Real.exp ((b - d) * t) - d / b)
    have hyTop_lim : Tendsto yTop atTop (𝓝 1) := by
      have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-((b - d) * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hlam))
      have hrat_lim : Tendsto
          (fun t : ℝ ↦
            (1 - Real.exp (-((b - d) * t))) / (1 - (d / b) * Real.exp (-((b - d) * t))))
          atTop (𝓝 1) := by
        have hnum : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-((b - d) * t))) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub hexp_lim
        have hden : Tendsto (fun t : ℝ ↦ 1 - (d / b) * Real.exp (-((b - d) * t))) atTop
            (𝓝 (1 - (d / b) * 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.mul hexp_lim)
        have hdiv : Tendsto
            (fun t : ℝ ↦
              (1 - Real.exp (-((b - d) * t))) / (1 - (d / b) * Real.exp (-((b - d) * t))))
            atTop (𝓝 ((1 - 0) / (1 - (d / b) * 0))) :=
          hnum.div hden (by norm_num)
        simpa using hdiv
      refine hrat_lim.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      dsimp [yTop]
      set r := d / b
      set E := Real.exp ((b - d) * t)
      set e := Real.exp (-((b - d) * t))
      have hEe : E * e = 1 := by dsimp [E, e]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hE1 : 1 ≤ E := Real.one_le_exp (mul_nonneg hlam.le ht)
      have hr_lt : r < 1 := (div_lt_one hb).mpr hdb
      have hD : E - r ≠ 0 := by linarith
      have hd_ne : 1 - r * e ≠ 0 := by
        have hmul : E * (1 - r * e) = E - r := by
          calc E * (1 - r * e) = E - r * (E * e) := by ring
            _ = E - r := by rw [hEe, mul_one]
        intro hc; rw [hc, mul_zero] at hmul; exact hD hmul.symm
      rw [div_eq_div_iff hd_ne hD]
      calc (1 - e) * (E - r)
          = E - r - (E * e) + r * e := by ring
        _ = E - r - 1 + r * e := by rw [hEe]
        _ = E - 1 - r * (E * e) + r * e := by rw [hEe, mul_one]; ring
        _ = (E - 1) * (1 - r * e) := by ring
    have hyTop_within : Tendsto yTop atTop (𝓝[Icc (0 : ℝ) 1] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within yTop hyTop_lim ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hE : 1 ≤ Real.exp ((b - d) * t) := Real.one_le_exp (mul_nonneg hlam.le ht)
      have hdb1 : d / b < 1 := (div_lt_one hb).mpr hdb
      have hDp : 0 < Real.exp ((b - d) * t) - d / b := by linarith
      exact ⟨div_nonneg (sub_nonneg.mpr hE) hDp.le, (div_le_one hDp).mpr (by linarith)⟩
    have hF_cont : ContinuousOn (fun x : ℝ ↦ ∫ y in (0 : ℝ)..x, g y) (Icc 0 1) := by
      have hint_g : IntegrableOn g (uIcc (0 : ℝ) 1) := by
        rw [uIcc_of_le zero_le_one]
        exact hg_cont.integrableOn_Icc
      simpa [uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval hint_g
    have hI_lim : Tendsto (fun t : ℝ ↦ ∫ y in (0 : ℝ)..yTop t, g y) atTop (𝓝 I_lim) :=
      (hF_cont (1 : ℝ) ⟨zero_le_one, le_rfl⟩).tendsto.comp hyTop_within
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have hratio : Tendsto (fun t : ℝ ↦ (∫ y in (0 : ℝ)..yTop t, g y) / I_lim) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun t : ℝ ↦ (∫ y in (0 : ℝ)..yTop t, g y) / I_lim) atTop
          (𝓝 (I_lim / I_lim)) :=
        hI_lim.div tendsto_const_nhds hI_pos.ne'
      simpa [div_self hI_pos.ne'] using hdiv
    refine hratio.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Pi.div_apply, integral_ctNeutralSFS hd hdb ν hν_int hν_mean ht hi]
    have hden_ne : ω * Real.exp ((b - d) * t) ≠ 0 :=
      mul_ne_zero hω_pos.ne' (Real.exp_pos _).ne'
    change (∫ y in (0 : ℝ)..yTop t, g y) / I_lim =
      (ω * Real.exp ((b - d) * t) * ∫ y in (0 : ℝ)..yTop t, g y) /
        (ω * Real.exp ((b - d) * t) * I_lim)
    field_simp [hden_ne, hI_pos.ne']

end ProbabilityTheory
