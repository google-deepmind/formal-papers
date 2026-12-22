module

public import Mathlib.Probability.Distributions.SetBernoulli

import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.Map

/-!
# Set-Bernoulli Cylinder Laws, Functoriality, Independence, and Duality

This module develops foundational measure-theoretic and probabilistic calculus for Mathlib's
set-Bernoulli measure `setBer(u, p)` (`ProbabilityTheory.setBernoulli u p` on `Set ι` for
`u : Set ι` and `p : unitInterval`):

1. **Finite cylinder laws**: measurability of finite inclusion and disjointness cylinders, exact
   `ℝ≥0∞` and `ℝ` probabilities for two-sided mixed cylinders $\{S \mid B \subseteq S \land
   \mathrm{Disjoint}\;C\;S\}$, one-sided inclusion cylinders (both $B \subseteq u$ and
   $B \not\subseteq u$), and unconditional and supported disjointness cylinders.
2. **Functoriality, disjoint-region independence, and complementation duality**: pushforward
   identities under intersection $S \mapsto S \cap v$, injective preimage $S \mapsto g^{-1}(S)$,
   and injective image $S \mapsto f(S)$; independence of intersections with disjoint regions
   $v_1, v_2 \subseteq \iota$; and global ($S \mapsto S^c$) and relative ($S \mapsto u \setminus S$)
   complementation duality swapping $p$ with $\sigma(p) = 1 - p$.

## Main declarations

- `ProbabilityTheory.measurableSet_subset_finset`,
  `ProbabilityTheory.measurableSet_disjoint_finset`: measurability of finite inclusion and
  disjointness cylinders on `Set ι`.
- `ProbabilityTheory.setBernoulli_subset_inter_disjoint_finset`,
  `ProbabilityTheory.setBernoulli_real_subset_inter_disjoint_finset`,
  `ProbabilityTheory.setBernoulli_subset_finset`,
  `ProbabilityTheory.setBernoulli_real_subset_finset`,
  `ProbabilityTheory.setBernoulli_subset_finset_of_not_subset`,
  `ProbabilityTheory.setBernoulli_real_subset_finset_of_not_subset`,
  `ProbabilityTheory.setBernoulli_disjoint_finset_eq_pow_filter`,
  `ProbabilityTheory.setBernoulli_disjoint_finset`,
  `ProbabilityTheory.setBernoulli_real_disjoint_finset`: finite cylinder formulas for
  `setBer(u, p)`.
- `ProbabilityTheory.measurable_inter_const`, `ProbabilityTheory.map_inter_setBernoulli`,
  `ProbabilityTheory.measurable_preimage_set`,
  `ProbabilityTheory.map_preimage_setBernoulli_of_injective`,
  `ProbabilityTheory.measurable_image_set_of_injective`,
  `ProbabilityTheory.map_image_setBernoulli_of_injective`,
  `ProbabilityTheory.indepFun_inter_setBernoulli`,
  `ProbabilityTheory.map_compl_setBernoulli_univ`, `ProbabilityTheory.map_sdiff_setBernoulli`:
  functoriality, disjoint-region independence, and complementation duality.

## References

* Mriganka Basu Roy Chowdhury, *Universality in Prelimiting Tail Behavior for Regular Subgraph
  Counts in the Poisson Regime*, arXiv:2304.01162 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory unitInterval
open scoped ENNReal Finset

section SetBernoulliCylinders

/-- The inclusion cylinder $\{S \subseteq \iota \mid B \subseteq S\}$ of a finite set $B$ is
measurable in $\mathrm{Set}\;\iota$. -/
theorem measurableSet_subset_finset {ι : Type*} (B : Finset ι) :
    MeasurableSet {S : Set ι | (B : Set ι) ⊆ S} := by
  have heq : {S : Set ι | (B : Set ι) ⊆ S} = ⋂ i ∈ B, {S : Set ι | i ∈ S} := by
    ext S; simp [Set.subset_def]
  rw [heq]
  exact B.measurableSet_biInter fun i _ ↦ measurableSet_mem i

/-- The disjointness cylinder $\{S \subseteq \iota \mid \mathrm{Disjoint}\;C\;S\}$ of a finite set
$C$ is measurable in $\mathrm{Set}\;\iota$. -/
theorem measurableSet_disjoint_finset {ι : Type*} (C : Finset ι) :
    MeasurableSet {S : Set ι | Disjoint (C : Set ι) S} := by
  have heq : {S : Set ι | Disjoint (C : Set ι) S} = ⋂ i ∈ C, {S : Set ι | i ∉ S} := by
    ext S; simp [Set.disjoint_left]
  rw [heq]
  exact C.measurableSet_biInter fun i _ ↦ measurableSet_notMem i

/-- Exact `ℝ≥0∞` probability of a two-sided mixed cylinder $\{S \mid B \subseteq S \land
\mathrm{Disjoint}\;C\;S\}$ under `setBer(u, p)` when $B, C \subseteq u$ are disjoint. -/
theorem setBernoulli_subset_inter_disjoint_finset {ι : Type*} {u : Set ι} (p : unitInterval)
    {B C : Finset ι} (hBu : (B : Set ι) ⊆ u) (hCu : (C : Set ι) ⊆ u) (hBC : Disjoint B C) :
    setBer(u, p) {S : Set ι | (B : Set ι) ⊆ S ∧ Disjoint (C : Set ι) S} =
      (toNNReal p : ℝ≥0∞) ^ #B * (toNNReal (σ p) : ℝ≥0∞) ^ #C := by
  classical
  let t : ι → Set Prop := fun i ↦ if i ∈ B then {True} else {False}
  have heq : (fun q : ι → Prop ↦ {i | q i}) ⁻¹'
      {S : Set ι | (B : Set ι) ⊆ S ∧ Disjoint (C : Set ι) S} =
      ((B ∪ C : Finset ι) : Set ι).pi t := by
    ext q
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.subset_def, Finset.mem_coe,
      Set.disjoint_left, Set.mem_pi, Finset.mem_union, t]
    refine ⟨fun ⟨h1, h2⟩ i hi ↦ ?_, fun h ↦ ⟨fun i hi ↦ ?_, fun i hi hqi ↦ ?_⟩⟩
    · by_cases hiB : i ∈ B
      · simp [hiB, h1 i hiB]
      · simp [hiB, h2 (hi.resolve_left hiB)]
    · simpa [hi] using h i (Or.inl hi)
    · have hiB : i ∉ B := Finset.disjoint_right.mp hBC hi
      have hfalse := h i (Or.inr hi)
      simp [hiB, hqi] at hfalse
  rw [setBernoulli_apply', heq,
    Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete), Finset.prod_union hBC]
  congr 1
  · rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [t, hi, hBu hi]
  · rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi ↦ by
      simp [t, Finset.disjoint_right.mp hBC hi, hCu hi]

/-- Exact real probability of a two-sided mixed cylinder $\{S \mid B \subseteq S \land
\mathrm{Disjoint}\;C\;S\}$ under `setBer(u, p)` when $B, C \subseteq u$ are disjoint. -/
theorem setBernoulli_real_subset_inter_disjoint_finset {ι : Type*} {u : Set ι} (p : unitInterval)
    {B C : Finset ι} (hBu : (B : Set ι) ⊆ u) (hCu : (C : Set ι) ⊆ u) (hBC : Disjoint B C) :
    (setBer(u, p)).real {S : Set ι | (B : Set ι) ⊆ S ∧ Disjoint (C : Set ι) S} =
      (p : ℝ) ^ #B * (1 - (p : ℝ)) ^ #C := by
  simp [measureReal_def, setBernoulli_subset_inter_disjoint_finset p hBu hCu hBC]

/-- Exact `ℝ≥0∞` probability of $\{S \mid B \subseteq S\}$ when $B \subseteq u$. -/
@[simp]
theorem setBernoulli_subset_finset {ι : Type*} {u : Set ι} (p : unitInterval)
    {B : Finset ι} (hBu : (B : Set ι) ⊆ u) :
    setBer(u, p) {S : Set ι | (B : Set ι) ⊆ S} = (toNNReal p : ℝ≥0∞) ^ #B := by
  have hempty : ((∅ : Finset ι) : Set ι) ⊆ u := by simp
  simpa using setBernoulli_subset_inter_disjoint_finset p hBu hempty (Finset.disjoint_empty_right B)

/-- Exact real probability of $\{S \mid B \subseteq S\}$ when $B \subseteq u$. -/
@[simp]
theorem setBernoulli_real_subset_finset {ι : Type*} {u : Set ι} (p : unitInterval)
    {B : Finset ι} (hBu : (B : Set ι) ⊆ u) :
    (setBer(u, p)).real {S : Set ι | (B : Set ι) ⊆ S} = (p : ℝ) ^ #B := by
  simp [measureReal_def, setBernoulli_subset_finset p hBu]

/-- When $B \not\subseteq u$, the inclusion cylinder $\{S \mid B \subseteq S\}$ has measure $0$. -/
theorem setBernoulli_subset_finset_of_not_subset {ι : Type*} {u : Set ι} (p : unitInterval)
    {B : Finset ι} (hBu : ¬ ((B : Set ι) ⊆ u)) :
    setBer(u, p) {S : Set ι | (B : Set ι) ⊆ S} = 0 := by
  obtain ⟨i, hiB, hiu⟩ := Set.not_subset.mp hBu
  have hsub : {S : Set ι | (B : Set ι) ⊆ S} ⊆ {S : Set ι | i ∈ S} := fun _ hS ↦ hS hiB
  refine measure_mono_null hsub ?_
  have heq : (fun q : ι → Prop ↦ {j | q j}) ⁻¹' {S : Set ι | i ∈ S} =
      (({i} : Finset ι) : Set ι).pi (fun _ ↦ {True}) := by ext q; simp
  rw [setBernoulli_apply', heq, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
  simp [hiu]

/-- Real-measure form of `setBernoulli_subset_finset_of_not_subset`. -/
theorem setBernoulli_real_subset_finset_of_not_subset {ι : Type*} {u : Set ι} (p : unitInterval)
    {B : Finset ι} (hBu : ¬ ((B : Set ι) ⊆ u)) :
    (setBer(u, p)).real {S : Set ι | (B : Set ι) ⊆ S} = 0 := by
  simp [measureReal_def, setBernoulli_subset_finset_of_not_subset p hBu]

/-- Unconditional `ℝ≥0∞` probability of $\{S \mid \mathrm{Disjoint}\;C\;S\}$ for any $C$. -/
theorem setBernoulli_disjoint_finset_eq_pow_filter {ι : Type*} (u : Set ι) (p : unitInterval)
    (C : Finset ι) :
    setBer(u, p) {S : Set ι | Disjoint (C : Set ι) S} =
      (toNNReal (σ p) : ℝ≥0∞) ^ (by classical exact #(C.filter (· ∈ u))) := by
  classical
  have heq : (fun q : ι → Prop ↦ {i | q i}) ⁻¹' {S : Set ι | Disjoint (C : Set ι) S} =
      (C : Set ι).pi (fun _ ↦ {False}) := by ext q; simp [Set.disjoint_left]
  rw [setBernoulli_apply', heq, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
  conv_lhs => rw [← Finset.filter_union_filter_not_eq (· ∈ u) C]
  rw [Finset.prod_union (Finset.disjoint_filter_filter_not C C (· ∈ u))]
  have hout : ∏ i ∈ C.filter (· ∉ u), Ber(i ∈ u, False, p) {False} = 1 :=
    Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  rw [hout, mul_one, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]

/-- Exact `ℝ≥0∞` probability of $\{S \mid \mathrm{Disjoint}\;C\;S\}$ when $C \subseteq u$. -/
@[simp]
theorem setBernoulli_disjoint_finset {ι : Type*} {u : Set ι} (p : unitInterval)
    {C : Finset ι} (hCu : (C : Set ι) ⊆ u) :
    setBer(u, p) {S : Set ι | Disjoint (C : Set ι) S} = (toNNReal (σ p) : ℝ≥0∞) ^ #C := by
  have hempty : ((∅ : Finset ι) : Set ι) ⊆ u := by simp
  simpa using setBernoulli_subset_inter_disjoint_finset p hempty hCu (Finset.disjoint_empty_left C)

/-- Exact real probability of $\{S \mid \mathrm{Disjoint}\;C\;S\}$ when $C \subseteq u$. -/
@[simp]
theorem setBernoulli_real_disjoint_finset {ι : Type*} {u : Set ι} (p : unitInterval)
    {C : Finset ι} (hCu : (C : Set ι) ⊆ u) :
    (setBer(u, p)).real {S : Set ι | Disjoint (C : Set ι) S} = (1 - (p : ℝ)) ^ #C := by
  simp [measureReal_def, setBernoulli_disjoint_finset p hCu]

/-- Intersecting with a fixed subset $v \subseteq \iota$ is measurable on $\mathrm{Set}\;\iota$. -/
@[fun_prop]
theorem measurable_inter_const {ι : Type*} (v : Set ι) :
    Measurable (fun S : Set ι ↦ S ∩ v) :=
  measurable_id.inter measurable_const

/-- Intersection functoriality: intersecting `setBer(u, p)` with $v$ yields `setBer(u ∩ v, p)`. -/
@[simp]
theorem map_inter_setBernoulli {ι : Type*} (u v : Set ι) (p : unitInterval) :
    setBer(u, p).map (fun S : Set ι ↦ S ∩ v) = setBer(u ∩ v, p) := by
  rw [setBernoulli_eq_map, setBernoulli_eq_map,
    Measure.map_map (measurable_inter_const v) measurable_setOfPred]
  have hcomp : (fun S : Set ι ↦ S ∩ v) ∘ (fun q : ι → Prop ↦ {i | q i}) =
      (fun q : ι → Prop ↦ {i | q i}) ∘ (fun (q : ι → Prop) i ↦ q i ∧ i ∈ v) := by ext q i; simp
  rw [hcomp, ← Measure.map_map measurable_setOfPred
    (Measurable.of_eval fun i ↦ (measurable_pi_apply i).and measurable_const),
    Measure.infinitePi_map_pi _ (f := fun i q ↦ q ∧ i ∈ v) (fun _ ↦ Measurable.of_discrete)]
  congr 2 with i
  rw [map_bernoulliMeasure' _ _ Measurable.of_discrete p]
  simp [Set.mem_inter_iff]

/-- Taking preimages along any map $g : \kappa \to \iota$ is measurable on power sets. -/
@[fun_prop]
theorem measurable_preimage_set {ι κ : Type*} (g : κ → ι) :
    Measurable (Set.preimage g) :=
  Measurable.of_mem fun k ↦ measurable_set_mem (g k)

/-- Preimage functoriality: pulling back `setBer(u, p)` along an injective map $g : \kappa \to
\iota$ yields `setBer(g ⁻¹' u, p)`. -/
theorem map_preimage_setBernoulli_of_injective {ι κ : Type*} {g : κ → ι}
    (hg : Function.Injective g) (u : Set ι) (p : unitInterval) :
    setBer(u, p).map (Set.preimage g) = setBer(g ⁻¹' u, p) := by
  rw [setBernoulli_eq_map, setBernoulli_eq_map,
    Measure.map_map (measurable_preimage_set g) measurable_setOfPred]
  have hcomp : Set.preimage g ∘ (fun q : ι → Prop ↦ {i | q i}) =
      (fun q : κ → Prop ↦ {k | q k}) ∘ (fun (q : ι → Prop) k ↦ q (g k)) := rfl
  rw [hcomp, ← Measure.map_map measurable_setOfPred
    (Measurable.of_eval fun k ↦ measurable_pi_apply (g k)),
    Measure.map_infinitePi_infinitePi_of_inj hg]
  rfl

/-- Pushing subsets forward along an injective map $f : \iota \to \kappa$ is measurable. -/
theorem measurable_image_set_of_injective {ι κ : Type*} {f : ι → κ}
    (hf : Function.Injective f) :
    Measurable (Set.image f) := by
  refine Measurable.of_mem fun k ↦ ?_
  by_cases hk : k ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hk
    simpa [hf.mem_set_image] using measurable_set_mem i
  · have hfalse : (fun S : Set ι ↦ k ∈ f '' S) = fun _ ↦ False := by
      ext S; simp only [Set.mem_image, iff_false, not_exists, not_and]
      rintro i _ rfl; exact hk ⟨i, rfl⟩
    rw [hfalse]; exact measurable_const

/-- Image functoriality: pushing `setBer(u, p)` forward along an injective map $f : \iota \to
\kappa$ yields `setBer(f '' u, p)`. -/
theorem map_image_setBernoulli_of_injective {ι κ : Type*} {f : ι → κ}
    (hf : Function.Injective f) (u : Set ι) (p : unitInterval) :
    setBer(u, p).map (Set.image f) = setBer(f '' u, p) := by
  classical
  rw [setBernoulli_eq_map, setBernoulli_eq_map,
    Measure.map_map (measurable_image_set_of_injective hf) measurable_setOfPred]
  let extPred : (ι → Prop) → (κ → Prop) := fun q k ↦ ∃ i, q i ∧ f i = k
  have hm_ext : Measurable extPred := by
    refine Measurable.of_eval fun k ↦ ?_
    by_cases hk : k ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hk
      have heq : (fun q : ι → Prop ↦ extPred q (f i)) = fun q ↦ q i := by
        ext q; simp [extPred, hf.eq_iff]
      rw [heq]; exact measurable_pi_apply i
    · have heq : (fun q : ι → Prop ↦ extPred q k) = fun _ ↦ False := by
        ext q; simp only [extPred, iff_false, not_exists, not_and]
        rintro i _ rfl; exact hk ⟨i, rfl⟩
      rw [heq]; exact measurable_const
  have hcomp : Set.image f ∘ (fun q : ι → Prop ↦ {i | q i}) =
      (fun r : κ → Prop ↦ {k | r k}) ∘ extPred := rfl
  rw [hcomp, ← Measure.map_map measurable_setOfPred hm_ext]
  congr 1
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply hm_ext (MeasurableSet.pi s.countable_toSet fun k hk ↦ ht k hk)]
  by_cases hs_miss : ∃ k ∈ s, k ∉ Set.range f ∧ False ∉ t k
  · obtain ⟨k, hks, hkr, hfk⟩ := hs_miss
    have hempty : extPred ⁻¹' (s : Set κ).pi t = ∅ := by
      ext q; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_empty_iff_false,
        iff_false, not_forall]
      refine ⟨k, hks, ?_⟩
      have hqk : extPred q k = False := by
        simp only [extPred, eq_iff_iff, iff_false, not_exists, not_and]
        rintro i _ rfl; exact hkr ⟨i, rfl⟩
      rwa [hqk]
    rw [hempty, measure_empty, eq_comm]
    refine Finset.prod_eq_zero hks ?_
    have hku : k ∉ f '' u := fun ⟨i, _, hi⟩ ↦ hkr ⟨i, hi⟩
    simp [hku, hfk]
  · push Not at hs_miss
    let sPre : Finset ι := s.preimage f hf.injOn
    have hpre : extPred ⁻¹' (s : Set κ).pi t = (sPre : Set ι).pi (fun i ↦ t (f i)) := by
      ext q; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_preimage, sPre]
      refine ⟨fun h i hi ↦ ?_, fun h k hk ↦ ?_⟩
      · have hfi : extPred q (f i) = q i := by simp [extPred, hf.eq_iff]
        exact hfi ▸ h (f i) hi
      · by_cases hkr : k ∈ Set.range f
        · obtain ⟨i, rfl⟩ := hkr
          have hfi : extPred q (f i) = q i := by simp [extPred, hf.eq_iff]
          rw [hfi]; exact h i hk
        · have hqk : extPred q k = False := by
            simp only [extPred, eq_iff_iff, iff_false, not_exists, not_and]
            rintro i _ rfl; exact hkr ⟨i, rfl⟩
          rw [hqk]; exact hs_miss k hk hkr
    rw [hpre, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete),
      ← Finset.filter_union_filter_not_eq (· ∈ Set.range f) s,
      Finset.prod_union (Finset.disjoint_filter_filter_not s s (· ∈ Set.range f))]
    have hout : ∏ k ∈ s.filter (· ∉ Set.range f), Ber(k ∈ f '' u, False, p) (t k) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      simp only [Finset.mem_filter] at hk
      have hku : k ∉ f '' u := fun ⟨i, _, hi⟩ ↦ hk.2 ⟨i, hi⟩
      simp [hku, hs_miss k hk.1 hk.2]
    rw [hout, mul_one]
    have himg : sPre.image f = s.filter (· ∈ Set.range f) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_preimage, Finset.mem_filter, Set.mem_range, sPre]
      exact ⟨fun ⟨a, ha, hfa⟩ ↦ ⟨hfa ▸ ha, a, hfa⟩, fun ⟨hk, a, hfa⟩ ↦ ⟨a, hfa.symm ▸ hk, hfa⟩⟩
    rw [← himg, Finset.prod_image (hf.injOn.mono (Set.subset_univ _))]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [hf.mem_set_image]

/-- Intersections with disjoint regions $v_1, v_2 \subseteq \iota$ are independent under
`setBer(u, p)`. -/
theorem indepFun_inter_setBernoulli {ι : Type*} (u : Set ι) (p : unitInterval)
    {v₁ v₂ : Set ι} (hv : Disjoint v₁ v₂) :
    IndepFun (fun S : Set ι ↦ S ∩ v₁) (fun S : Set ι ↦ S ∩ v₂) setBer(u, p) := by
  rw [setBernoulli_eq_map]
  have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi
    (fun i : ι ↦ Ber(i ∈ u, False, p)) hv
  let extSet : ∀ v : Set ι, (v → Prop) → Set ι := fun v q ↦ {i : ι | ∃ hi : i ∈ v, q ⟨i, hi⟩}
  have hm_ext : ∀ v : Set ι, Measurable (extSet v) := fun v ↦ by
    refine Measurable.of_mem fun i ↦ ?_
    by_cases hi : i ∈ v
    · have heq : (fun q : v → Prop ↦ i ∈ extSet v q) = fun q ↦ q ⟨i, hi⟩ := by
        ext q; simp [extSet, hi]
      rw [heq]; exact measurable_pi_apply (⟨i, hi⟩ : v)
    · have heq : (fun q : v → Prop ↦ i ∈ extSet v q) = fun _ ↦ False := by
        ext q; simp [extSet, hi]
      rw [heq]; exact measurable_const
  refine (indepFun_map_iff_comp measurable_setOfPred.aemeasurable
    (by fun_prop) (by fun_prop)).mpr ?_
  have h1 : ((fun S : Set ι ↦ S ∩ v₁) ∘ (fun q : ι → Prop ↦ {i | q i})) =
      extSet v₁ ∘ v₁.domRestrict := by ext q i; simp [extSet, And.comm]
  have h2 : ((fun S : Set ι ↦ S ∩ v₂) ∘ (fun q : ι → Prop ↦ {i | q i})) =
      extSet v₂ ∘ v₂.domRestrict := by ext q i; simp [extSet, And.comm]
  rw [h1, h2]
  exact hind.comp (hm_ext v₁) (hm_ext v₂)

/-- Global complementation duality on `setBer(Set.univ, p)`. -/
@[simp]
theorem map_compl_setBernoulli_univ {ι : Type*} (p : unitInterval) :
    setBer((Set.univ : Set ι), p).map compl = setBer((Set.univ : Set ι), σ p) := by
  rw [setBernoulli_eq_map, setBernoulli_eq_map,
    Measure.map_map measurable_compl measurable_setOfPred]
  have hcomp : compl ∘ (fun q : ι → Prop ↦ {i | q i}) =
      (fun q : ι → Prop ↦ {i | q i}) ∘ (fun (q : ι → Prop) i ↦ ¬ q i) := rfl
  rw [hcomp, ← Measure.map_map measurable_setOfPred
    (Measurable.of_eval fun i ↦ (measurable_pi_apply i).not),
    Measure.infinitePi_map_pi _ (f := fun _ : ι ↦ Not) (fun _ ↦ Measurable.of_discrete)]
  congr 2 with i
  rw [map_bernoulliMeasure' _ _ Measurable.of_discrete p]
  simp [bernoulliMeasure_def, add_comm]

/-- Relative complementation duality: mapping $S \mapsto u \setminus S$ pushes `setBer(u, p)`
forward to `setBer(u, σ p)`. -/
theorem map_sdiff_setBernoulli {ι : Type*} (u : Set ι) (p : unitInterval) :
    setBer(u, p).map (fun S : Set ι ↦ u \ S) = setBer(u, σ p) := by
  have hm : Measurable (fun S : Set ι ↦ u \ S) := measurable_const.sdiff measurable_id
  rw [setBernoulli_eq_map, setBernoulli_eq_map, Measure.map_map hm measurable_setOfPred]
  have hcomp : (fun S : Set ι ↦ u \ S) ∘ (fun q : ι → Prop ↦ {i | q i}) =
      (fun q : ι → Prop ↦ {i | q i}) ∘ (fun (q : ι → Prop) i ↦ i ∈ u ∧ ¬ q i) := rfl
  rw [hcomp, ← Measure.map_map measurable_setOfPred
    (Measurable.of_eval fun i ↦ measurable_const.and (measurable_pi_apply i).not),
    Measure.infinitePi_map_pi _ (f := fun i q ↦ i ∈ u ∧ ¬ q) (fun _ ↦ Measurable.of_discrete)]
  congr 2 with i
  rw [map_bernoulliMeasure' _ _ Measurable.of_discrete p]
  by_cases hi : i ∈ u <;> simp [hi, bernoulliMeasure_def, add_comm]

end SetBernoulliCylinders

end ProbabilityTheory
