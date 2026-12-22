module

public import PaperLib.Probability.Percolation.BernoulliProduct
public import PaperLib.Statistics.TwoSampleTest.GraphPermutation

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Coupled Bernoulli–Permutation Probability Space and Exact Marginals

Coupled finite probability space on $(\{ \mathrm{false}, \mathrm{true} \}^N) \times
\mathfrak{S}_N$ linking an $N$-tuple of independent $\mathrm{Ber}(p)$ indicators to a uniform
random permutation $\sigma \in \mathfrak{S}_N$:
1. **Coupled support set and hypergeometric inclusion ratios**: for $m \le N$ and
   $\mathbf{b} \in \{\mathrm{false}, \mathrm{true}\}^N$ with $M(\mathbf{b}) = \#\{u \mid b_u =
   \mathrm{true}\}$, `coupledPermSet N m b` selects permutations satisfying
   $\sigma(S_X) \subseteq I_1(\mathbf{b})$ if $m \le M(\mathbf{b})$ and
   $I_1(\mathbf{b}) \subseteq \sigma(S_X)$ otherwise; swap invariance on the active set
   `coupledActiveSet N m b` yields exact descending-factorial inclusion probabilities for the
   discrepancy set `coupledDiscrepancySet N m b σ`.
2. **Product Bernoulli and coupled permutation measures**: reusing the canonical product Bernoulli
   measure `bernoulliHomMeasure (Fin N)` (`PaperLib.Probability.Percolation.BernoulliProduct`),
   `coupledPermMeasure N m p` defines the coupled joint probability measure whose first-coordinate
   pushforward is `bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩` and whose second-coordinate
   pushforward is `Equiv.Perm.uniformMeasure (Fin N)` by $\mathfrak{S}_N$-equivariance.

## Main declarations

- `ProbabilityTheory.bernoulliTrueFinset`, `ProbabilityTheory.coupledPermSet`,
  `ProbabilityTheory.coupledActiveSet`, `ProbabilityTheory.coupledDiscrepancyCount`,
  `ProbabilityTheory.coupledDiscrepancySet`, `ProbabilityTheory.coupledDiscrepancySign`.
- `ProbabilityTheory.ratio_card_filter_subset_coupledDiscrepancySet_eq`,
  `ProbabilityTheory.ratio_card_filter_subset_coupledDiscrepancySet_le`.
- `ProbabilityTheory.bernoulliProdWeight`, `ProbabilityTheory.integral_bernoulliHomMeasure`,
  `ProbabilityTheory.bernoulliHomMeasure_map_comp_perm`,
  `ProbabilityTheory.coupledPermWeight`, `ProbabilityTheory.coupledPermMeasure`,
  `ProbabilityTheory.instIsFiniteMeasureCoupledPermMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_coupledPermMeasure`,
  `ProbabilityTheory.integral_coupledPermMeasure`,
  `ProbabilityTheory.integral_coupledPermMeasure_cond`,
  `ProbabilityTheory.coupledPermMeasure_map_fst`,
  `ProbabilityTheory.integral_fst_coupledPermMeasure`,
  `ProbabilityTheory.coupledPermMeasure_map_snd`,
  `ProbabilityTheory.integral_snd_coupledPermMeasure`.

## References

* Zexi Cai, Wenbo Fei, Doudou Zhou, *MATES: Multi-view Aggregated Two-Sample Test*,
  arXiv:2412.16684 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Finset NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Coupled Support Set and Hypergeometric Discrepancy Bounds -/

section DiscrepancyCombinatorics

variable {N : ℕ}

/-- Subset $\{u \in \mathrm{Fin}\,N \mid b(u) = \mathrm{true}\}$ of selected indices for a Boolean
indicator vector `b : Fin N → Bool`. -/
def bernoulliTrueFinset (b : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter fun u ↦ b u = true

/-- Definitional unfolding of `bernoulliTrueFinset`. -/
theorem bernoulliTrueFinset_def (b : Fin N → Bool) :
    bernoulliTrueFinset b = Finset.univ.filter fun u ↦ b u = true := by rfl

/-- Membership characterization for `bernoulliTrueFinset`. -/
@[simp, grind =] theorem mem_bernoulliTrueFinset_iff {b : Fin N → Bool} {u : Fin N} :
    u ∈ bernoulliTrueFinset b ↔ b u = true := by simp [bernoulliTrueFinset]

/-- Cardinality of `bernoulliTrueFinset b` is at most `N`. -/
theorem card_bernoulliTrueFinset_le (b : Fin N → Bool) : #(bernoulliTrueFinset b) ≤ N := by
  simpa using Finset.card_le_univ (bernoulliTrueFinset b)

/-- Coupled permutation support `coupledPermSet N m b` consisting of permutations $\sigma \in
\mathfrak{S}_N$ with $\sigma(S_X) \subseteq I_1(\mathbf{b})$ if $m \le |I_1(\mathbf{b})|$ and
$I_1(\mathbf{b}) \subseteq \sigma(S_X)$ otherwise. -/
def coupledPermSet (N m : ℕ) (b : Fin N → Bool) : Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦
    if m ≤ #(bernoulliTrueFinset b) then
      ∀ i ∈ graphSampleX N m, b (σ i) = true
    else
      ∀ u : Fin N, b u = true → u ∈ (graphSampleX N m).image σ

/-- Definitional unfolding of `coupledPermSet`. -/
theorem coupledPermSet_def (N m : ℕ) (b : Fin N → Bool) :
    coupledPermSet N m b = Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦
      if m ≤ #(bernoulliTrueFinset b) then
        ∀ i ∈ graphSampleX N m, b (σ i) = true
      else
        ∀ u : Fin N, b u = true → u ∈ (graphSampleX N m).image σ := by rfl

/-- Membership characterization for `coupledPermSet`. -/
theorem mem_coupledPermSet_iff {m : ℕ} {b : Fin N → Bool} {σ : Equiv.Perm (Fin N)} :
    σ ∈ coupledPermSet N m b ↔
      if m ≤ #(bernoulliTrueFinset b) then
        ∀ i ∈ graphSampleX N m, b (σ i) = true
      else
        ∀ u : Fin N, b u = true → u ∈ (graphSampleX N m).image σ := by
  simp [coupledPermSet]

private lemma exists_perm_image_eq {s t : Finset (Fin N)} (hst : #s = #t) :
    ∃ σ : Equiv.Perm (Fin N), s.image σ = t := by
  classical
  have hs_eq : Fintype.card {x : Fin N // x ∈ s} = Fintype.card {x : Fin N // x ∈ t} := by
    simpa [Fintype.card_coe] using hst
  have hsc_eq : Fintype.card {x : Fin N // ¬ x ∈ s} = Fintype.card {x : Fin N // ¬ x ∈ t} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hs_eq]
  let e₁ : {x : Fin N // x ∈ s} ≃ {x : Fin N // x ∈ t} := Fintype.equivOfCardEq hs_eq
  let e₂ : {x : Fin N // ¬ x ∈ s} ≃ {x : Fin N // ¬ x ∈ t} := Fintype.equivOfCardEq hsc_eq
  let σ : Equiv.Perm (Fin N) :=
    (Equiv.sumCompl (· ∈ s)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ t)))
  have hsymm_inl {z : Fin N} (hz : z ∈ s) :
      (Equiv.sumCompl (· ∈ s)).symm z = Sum.inl ⟨z, hz⟩ :=
    (Equiv.sumCompl (· ∈ s)).symm_apply_eq.mpr rfl
  refine ⟨σ, Finset.ext fun y ↦ ⟨?_, ?_⟩⟩
  · rw [Finset.mem_image]
    rintro ⟨x, hx, rfl⟩
    have hσx : σ x = (e₁ ⟨x, hx⟩).val := by
      dsimp only [σ, Equiv.trans_apply]
      rw [hsymm_inl hx]
      rfl
    rw [hσx]
    exact (e₁ ⟨x, hx⟩).property
  · intro hy
    let x := e₁.symm ⟨y, hy⟩
    rw [Finset.mem_image]
    refine ⟨x.val, x.property, ?_⟩
    dsimp only [σ, Equiv.trans_apply]
    rw [hsymm_inl x.property]
    change (e₁ x).val = y
    simp [x]

/-- For every $m \le N$ and every $\mathbf{b} \in \{\mathrm{false}, \mathrm{true}\}^N$, the
coupled permutation support `coupledPermSet N m b` is nonempty. -/
theorem nonempty_coupledPermSet {m : ℕ} (hm : m ≤ N) (b : Fin N → Bool) :
    (coupledPermSet N m b).Nonempty := by
  by_cases hmb : m ≤ #(bernoulliTrueFinset b)
  · obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hmb
    obtain ⟨σ, hσ_img⟩ := exists_perm_image_eq ((card_graphSampleX hm).trans ht_card.symm)
    refine ⟨σ, mem_coupledPermSet_iff.mpr ?_⟩
    simp only [hmb, ↓reduceIte]
    intro i hi
    have hmem : σ i ∈ t := hσ_img ▸ Finset.mem_image_of_mem σ hi
    exact mem_bernoulliTrueFinset_iff.mp (ht_sub hmem)
  · have hbm : #(bernoulliTrueFinset b) ≤ #(graphSampleX N m) := by
      rw [card_graphSampleX hm]; omega
    obtain ⟨r, hr_sub, hr_card⟩ := Finset.exists_subset_card_eq hbm
    obtain ⟨σ, hσ_img⟩ := exists_perm_image_eq hr_card
    refine ⟨σ, mem_coupledPermSet_iff.mpr ?_⟩
    simp only [hmb, ↓reduceIte]
    intro u hu
    have hu_mem : u ∈ r.image σ := hσ_img ▸ mem_bernoulliTrueFinset_iff.mpr hu
    exact Finset.image_subset_image hr_sub hu_mem

/-- For every $m \le N$ and every $\mathbf{b} \in \{\mathrm{false}, \mathrm{true}\}^N$, the
coupled permutation support has strictly positive cardinality. -/
theorem card_coupledPermSet_pos {m : ℕ} (hm : m ≤ N) (b : Fin N → Bool) :
    0 < #(coupledPermSet N m b) :=
  Finset.Nonempty.card_pos (nonempty_coupledPermSet hm b)

/-- Active base set $A(\mathbf{b}) \subseteq \mathrm{Fin}\,N$ from which the discrepancy subset
is drawn: $I_1(\mathbf{b})$ if $m \le |I_1(\mathbf{b})|$, and $I_1(\mathbf{b})^c$ otherwise. -/
def coupledActiveSet (N m : ℕ) (b : Fin N → Bool) : Finset (Fin N) :=
  if m ≤ #(bernoulliTrueFinset b) then bernoulliTrueFinset b else (bernoulliTrueFinset b)ᶜ

/-- Definitional unfolding of `coupledActiveSet`. -/
theorem coupledActiveSet_def (N m : ℕ) (b : Fin N → Bool) :
    coupledActiveSet N m b =
      if m ≤ #(bernoulliTrueFinset b) then bernoulliTrueFinset b else (bernoulliTrueFinset b)ᶜ :=
  by rfl

/-- Exact cardinality of `coupledActiveSet N m b`. -/
theorem card_coupledActiveSet (N m : ℕ) (b : Fin N → Bool) :
    #(coupledActiveSet N m b) =
      if m ≤ #(bernoulliTrueFinset b) then #(bernoulliTrueFinset b)
      else N - #(bernoulliTrueFinset b) := by
  by_cases h : m ≤ #(bernoulliTrueFinset b)
  · simp [coupledActiveSet, h]
  · simp [coupledActiveSet, h, Finset.card_compl, Fintype.card_fin]

/-- Exact size $d(\mathbf{b}) = |M(\mathbf{b}) - m|$ of the symmetric discrepancy between
$\sigma(S_X)$ and $I_1(\mathbf{b})$ for every $\sigma \in \mathrm{coupledPermSet}(N, m, b)$. -/
def coupledDiscrepancyCount (N m : ℕ) (b : Fin N → Bool) : ℕ :=
  if m ≤ #(bernoulliTrueFinset b) then #(bernoulliTrueFinset b) - m
  else m - #(bernoulliTrueFinset b)

/-- Definitional unfolding of `coupledDiscrepancyCount`. -/
theorem coupledDiscrepancyCount_def (N m : ℕ) (b : Fin N → Bool) :
    coupledDiscrepancyCount N m b =
      if m ≤ #(bernoulliTrueFinset b) then #(bernoulliTrueFinset b) - m
      else m - #(bernoulliTrueFinset b) := by rfl

/-- When $m \le N$, the discrepancy count satisfies $d(\mathbf{b}) \le |A(\mathbf{b})|$. -/
theorem coupledDiscrepancyCount_le_card_coupledActiveSet {m : ℕ} (hm : m ≤ N)
    (b : Fin N → Bool) : coupledDiscrepancyCount N m b ≤ #(coupledActiveSet N m b) := by
  rw [coupledDiscrepancyCount_def, card_coupledActiveSet]
  split_ifs <;> omega

/-- Discrepancy subset $D(\mathbf{b}, \sigma) \subseteq A(\mathbf{b})$ equal to
$I_1(\mathbf{b}) \setminus \sigma(S_X)$ when $m \le |I_1(\mathbf{b})|$ and
$\sigma(S_X) \setminus I_1(\mathbf{b})$ otherwise. -/
def coupledDiscrepancySet (N m : ℕ) (b : Fin N → Bool) (σ : Equiv.Perm (Fin N)) :
    Finset (Fin N) :=
  coupledActiveSet N m b ∩
    if m ≤ #(bernoulliTrueFinset b) then ((graphSampleX N m).image σ)ᶜ
    else (graphSampleX N m).image σ

/-- Definitional unfolding of `coupledDiscrepancySet`. -/
theorem coupledDiscrepancySet_def (N m : ℕ) (b : Fin N → Bool) (σ : Equiv.Perm (Fin N)) :
    coupledDiscrepancySet N m b σ = coupledActiveSet N m b ∩
      if m ≤ #(bernoulliTrueFinset b) then ((graphSampleX N m).image σ)ᶜ
      else (graphSampleX N m).image σ := by rfl

/-- The discrepancy set `coupledDiscrepancySet N m b σ` is a subset of `coupledActiveSet N m b`. -/
theorem coupledDiscrepancySet_subset_coupledActiveSet (N m : ℕ) (b : Fin N → Bool)
    (σ : Equiv.Perm (Fin N)) : coupledDiscrepancySet N m b σ ⊆ coupledActiveSet N m b :=
  Finset.inter_subset_left

/-- Sign $s(\mathbf{b}) \in \{-1, +1\}$ of the indicator difference
$\mathbf{1}_{\sigma(S_X)} - \mathbf{1}_{I_1(\mathbf{b})}$. -/
def coupledDiscrepancySign (N m : ℕ) (b : Fin N → Bool) : ℝ :=
  if m ≤ #(bernoulliTrueFinset b) then -1 else 1

/-- Definitional unfolding of `coupledDiscrepancySign`. -/
theorem coupledDiscrepancySign_def (N m : ℕ) (b : Fin N → Bool) :
    coupledDiscrepancySign N m b = if m ≤ #(bernoulliTrueFinset b) then -1 else 1 := by rfl

/-- For every $\sigma \in \mathrm{coupledPermSet}(N, m, b)$, the discrepancy set has exact
cardinality `coupledDiscrepancyCount N m b`. -/
theorem card_coupledDiscrepancySet_eq {m : ℕ} (hm : m ≤ N) {b : Fin N → Bool}
    {σ : Equiv.Perm (Fin N)} (hσ : σ ∈ coupledPermSet N m b) :
    #(coupledDiscrepancySet N m b σ) = coupledDiscrepancyCount N m b := by
  have himg_card : #((graphSampleX N m).image σ) = m := by
    rw [Finset.card_image_of_injective _ σ.injective, card_graphSampleX hm]
  rw [mem_coupledPermSet_iff] at hσ
  rw [coupledDiscrepancySet_def, coupledActiveSet_def, coupledDiscrepancyCount_def]
  by_cases hmb : m ≤ #(bernoulliTrueFinset b)
  · simp only [hmb, ↓reduceIte, ← Finset.sdiff_eq_inter_compl] at hσ ⊢
    have hsub : (graphSampleX N m).image σ ⊆ bernoulliTrueFinset b := by
      rintro u hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      exact mem_bernoulliTrueFinset_iff.mpr (hσ i hi)
    rw [Finset.card_sdiff_of_subset hsub, himg_card]
  · simp only [hmb, ↓reduceIte] at hσ ⊢
    have hsub : bernoulliTrueFinset b ⊆ (graphSampleX N m).image σ := fun u hu ↦
      hσ u (mem_bernoulliTrueFinset_iff.mp hu)
    have heq : (bernoulliTrueFinset b)ᶜ ∩ (graphSampleX N m).image σ =
        (graphSampleX N m).image σ \ bernoulliTrueFinset b := by
      ext u; simp [Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff, and_comm]
    rw [heq, Finset.card_sdiff_of_subset hsub, himg_card]

/-- Pointwise decomposition of the sample-$X$ vs Bernoulli indicator difference
$\mathbf{1}_{u \in \sigma(S_X)} - \mathbf{1}_{b(u) = \mathrm{true}}$ for every
$\sigma \in \mathrm{coupledPermSet}(N, m, b)$. -/
theorem indicator_sampleX_sub_bernoulli_eq {m : ℕ} {b : Fin N → Bool}
    {σ : Equiv.Perm (Fin N)} (hσ : σ ∈ coupledPermSet N m b) (u : Fin N) :
    (if u ∈ (graphSampleX N m).image σ then (1 : ℝ) else 0) -
        (if b u = true then (1 : ℝ) else 0) =
      coupledDiscrepancySign N m b *
        (if u ∈ coupledDiscrepancySet N m b σ then (1 : ℝ) else 0) := by
  rw [mem_coupledPermSet_iff] at hσ
  rw [coupledDiscrepancySign_def, coupledDiscrepancySet_def, coupledActiveSet_def]
  by_cases hmb : m ≤ #(bernoulliTrueFinset b)
  · simp only [hmb, ↓reduceIte, Finset.mem_inter, mem_bernoulliTrueFinset_iff,
      Finset.mem_compl] at hσ ⊢
    by_cases him : u ∈ (graphSampleX N m).image σ
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp him
      simp [him, hσ i hi]
    · by_cases hbu : b u = true <;> simp [him, hbu]
  · simp only [hmb, ↓reduceIte, Finset.mem_inter, Finset.mem_compl,
      mem_bernoulliTrueFinset_iff] at hσ ⊢
    by_cases hbu : b u = true
    · simp [hbu, hσ u hbu]
    · by_cases him : u ∈ (graphSampleX N m).image σ <;> simp [hbu, him]

private lemma swap_mul_mem_coupledPermSet_iff {m : ℕ} {b : Fin N → Bool}
    {u v : Fin N} (hu : u ∈ coupledActiveSet N m b) (hv : v ∈ coupledActiveSet N m b)
    (σ : Equiv.Perm (Fin N)) :
    (Equiv.swap u v * σ) ∈ coupledPermSet N m b ↔ σ ∈ coupledPermSet N m b := by
  rw [mem_coupledPermSet_iff, mem_coupledPermSet_iff]
  rw [coupledActiveSet_def] at hu hv
  by_cases hmb : m ≤ #(bernoulliTrueFinset b)
  · simp only [hmb, ↓reduceIte, mem_bernoulliTrueFinset_iff] at hu hv ⊢
    have hfix : ∀ x : Fin N, b (Equiv.swap u v x) = true ↔ b x = true := fun x ↦ by
      by_cases hxu : x = u
      · subst hxu; simp [hu, hv]
      · by_cases hxv : x = v
        · subst hxv; simp [hu, hv]
        · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
    simp only [Equiv.Perm.mul_apply, hfix]
  · simp only [hmb, ↓reduceIte, Finset.mem_compl, mem_bernoulliTrueFinset_iff] at hu hv ⊢
    constructor <;> intro h w hw
    · have hwu : w ≠ u := fun heq ↦ hu (heq ▸ hw)
      have hwv : w ≠ v := fun heq ↦ hv (heq ▸ hw)
      obtain ⟨i, hi, hwi⟩ := Finset.mem_image.mp (h w hw)
      refine Finset.mem_image.mpr ⟨i, hi, ?_⟩
      simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_eq_iff,
        Equiv.swap_apply_of_ne_of_ne hwu hwv] using hwi
    · have hwu : w ≠ u := fun heq ↦ hu (heq ▸ hw)
      have hwv : w ≠ v := fun heq ↦ hv (heq ▸ hw)
      obtain ⟨i, hi, hwi⟩ := Finset.mem_image.mp (h w hw)
      refine Finset.mem_image.mpr ⟨i, hi, ?_⟩
      simp only [Equiv.Perm.mul_apply, hwi, Equiv.swap_apply_of_ne_of_ne hwu hwv]

private lemma coupledDiscrepancySet_swap_mul {m : ℕ} {b : Fin N → Bool}
    {u v : Fin N} (hu : u ∈ coupledActiveSet N m b) (hv : v ∈ coupledActiveSet N m b)
    (σ : Equiv.Perm (Fin N)) :
    coupledDiscrepancySet N m b (Equiv.swap u v * σ) =
      (coupledDiscrepancySet N m b σ).image (Equiv.swap u v) := by
  have hswap_inv (w : Fin N) : Equiv.swap u v (Equiv.swap u v w) = w :=
    Equiv.swap_apply_self u v w
  have himg : (graphSampleX N m).image (Equiv.swap u v * σ) =
      ((graphSampleX N m).image σ).image (Equiv.swap u v) := by
    ext w
    simp only [Finset.mem_image, Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨σ i, ⟨i, hi, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
  have hact : ∀ w, Equiv.swap u v w ∈ coupledActiveSet N m b ↔ w ∈ coupledActiveSet N m b := by
    intro w
    by_cases hwu : w = u
    · subst hwu; simp [hu, hv]
    · by_cases hwv : w = v
      · subst hwv; simp [hu, hv]
      · rw [Equiv.swap_apply_of_ne_of_ne hwu hwv]
  ext w
  rw [Finset.mem_image]
  constructor
  · intro hw
    rw [coupledDiscrepancySet_def, Finset.mem_inter] at hw
    refine ⟨Equiv.swap u v w, ?_, hswap_inv w⟩
    rw [coupledDiscrepancySet_def, Finset.mem_inter]
    refine ⟨(hact w).mpr hw.1, ?_⟩
    by_cases hmb : m ≤ #(bernoulliTrueFinset b)
    · simp only [hmb, ↓reduceIte, Finset.mem_compl, himg] at hw ⊢
      intro hmem
      exact hw.2 (Finset.mem_image.mpr ⟨Equiv.swap u v w, hmem, hswap_inv w⟩)
    · simp only [hmb, ↓reduceIte, himg] at hw ⊢
      obtain ⟨y, hy, hyw⟩ := Finset.mem_image.mp hw.2
      rwa [← hyw, hswap_inv]
  · rintro ⟨y, hy, rfl⟩
    rw [coupledDiscrepancySet_def, Finset.mem_inter] at hy ⊢
    refine ⟨(hact y).mpr hy.1, ?_⟩
    by_cases hmb : m ≤ #(bernoulliTrueFinset b)
    · simp only [hmb, ↓reduceIte, Finset.mem_compl, himg, Finset.mem_image] at hy ⊢
      rintro ⟨z, hz, hzeq⟩
      exact hy.2 (((Equiv.swap u v).injective hzeq) ▸ hz)
    · simp only [hmb, ↓reduceIte, himg] at hy ⊢
      exact Finset.mem_image_of_mem _ hy.2

private lemma card_filter_subset_coupledDiscrepancySet_swap (N m : ℕ) (b : Fin N → Bool)
    {u v : Fin N} (hu : u ∈ coupledActiveSet N m b) (hv : v ∈ coupledActiveSet N m b)
    (T : Finset (Fin N)) :
    #((coupledPermSet N m b).filter fun σ ↦ T.image (Equiv.swap u v) ⊆
        coupledDiscrepancySet N m b σ) =
      #((coupledPermSet N m b).filter fun σ ↦ T ⊆ coupledDiscrepancySet N m b σ) := by
  let e : Equiv.Perm (Fin N) ≃ Equiv.Perm (Fin N) := Equiv.mulLeft (Equiv.swap u v)
  have heapp (σ : Equiv.Perm (Fin N)) : e σ = Equiv.swap u v * σ := rfl
  have hesymm (τ : Equiv.Perm (Fin N)) : e.symm τ = Equiv.swap u v * τ := by
    refine e.symm_apply_eq.mpr ?_
    rw [heapp]
    ext x; simp
  refine Finset.card_bij (fun σ _ ↦ e σ) (fun σ hσ ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun τ hτ ↦ ?_)
  · rw [Finset.mem_filter] at hσ ⊢
    refine ⟨(swap_mul_mem_coupledPermSet_iff hu hv σ).mpr hσ.1, ?_⟩
    rw [heapp, coupledDiscrepancySet_swap_mul hu hv σ]
    have himg : (T.image (Equiv.swap u v)).image (Equiv.swap u v) = T := by
      ext x
      simp only [Finset.mem_image]
      exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
        fun hx ↦ ⟨Equiv.swap u v x, ⟨x, hx, rfl⟩, Equiv.swap_apply_self u v x⟩⟩
    exact himg ▸ Finset.image_subset_image (f := Equiv.swap u v) hσ.2
  · rw [Finset.mem_filter] at hτ
    refine ⟨e.symm τ, Finset.mem_filter.mpr ⟨?_, ?_⟩, e.apply_symm_apply τ⟩
    · rw [hesymm]
      exact (swap_mul_mem_coupledPermSet_iff hu hv τ).mpr hτ.1
    · have hsub := Finset.image_subset_image (f := Equiv.swap u v) hτ.2
      rw [hesymm, coupledDiscrepancySet_swap_mul hu hv τ]
      exact hsub

private lemma card_filter_subset_coupledDiscrepancySet_eq_of_card_eq (N m : ℕ) (b : Fin N → Bool) :
    ∀ k : ℕ, ∀ T T' : Finset (Fin N),
      T ⊆ coupledActiveSet N m b → T' ⊆ coupledActiveSet N m b → #T = #T' → #(T \ T') = k →
      #((coupledPermSet N m b).filter fun σ ↦ T ⊆ coupledDiscrepancySet N m b σ) =
        #((coupledPermSet N m b).filter fun σ ↦ T' ⊆ coupledDiscrepancySet N m b σ) := by
  intro k
  induction k with
  | zero =>
    intro T T' _ _ hcard hsdiff
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hsdiff
    have heq : T = T' := Finset.eq_of_subset_of_card_le hsdiff hcard.ge
    subst heq; rfl
  | succ k ih =>
    intro T T' hT hT' hcard hsdiff
    have hnon1 : (T \ T').Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu⟩ := hnon1
    have huT : u ∈ T := (Finset.mem_sdiff.mp hu).1
    have hunT' : u ∉ T' := (Finset.mem_sdiff.mp hu).2
    have hsdiff2_pos : 0 < #(T' \ T) := by
      have h1 := Finset.card_sdiff_add_card_inter T T'
      have h2 := Finset.card_sdiff_add_card_inter T' T
      rw [Finset.inter_comm] at h2
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hsdiff2_pos
    have hvT' : v ∈ T' := (Finset.mem_sdiff.mp hv).1
    have hvnT : v ∉ T := (Finset.mem_sdiff.mp hv).2
    have huv : u ≠ v := fun heq ↦ hvnT (heq ▸ huT)
    let T₁ := T.image (Equiv.swap u v)
    have hT₁_sub : T₁ ⊆ coupledActiveSet N m b := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      by_cases hyu : y = u
      · subst hyu; simpa using hT' hvT'
      · by_cases hyv : y = v
        · exact absurd (hyv ▸ hy) hvnT
        · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]; exact hT hy
    have hT₁_card : #T₁ = #T' := by
      rw [Finset.card_image_of_injective _ (Equiv.swap u v).injective, hcard]
    have hT₁_sdiff : #(T₁ \ T') = k := by
      have hset : T₁ \ T' = (T \ T').erase u := by
        ext x
        simp only [T₁, Finset.mem_sdiff, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨⟨y, hy, rfl⟩, hxn⟩
          by_cases hyu : y = u
          · subst hyu; simp [hvT'] at hxn
          · by_cases hyv : y = v
            · exact absurd (hyv ▸ hy) hvnT
            · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv] at hxn ⊢
              exact ⟨hyu, hy, hxn⟩
        · rintro ⟨hxu, hxT, hxn⟩
          refine ⟨⟨x, hxT, ?_⟩, hxn⟩
          exact Equiv.swap_apply_of_ne_of_ne hxu (fun hxv ↦ hvnT (hxv ▸ hxT))
      rw [hset, Finset.card_erase_of_mem hu, hsdiff, Nat.add_sub_cancel]
    have hstep := card_filter_subset_coupledDiscrepancySet_swap N m b (hT huT) (hT' hvT') T
    exact hstep.symm.trans (ih T₁ T' hT₁_sub hT' hT₁_card hT₁_sdiff)

private lemma card_filter_insert_coupledDiscrepancySet_eq (N m : ℕ) (b : Fin N → Bool)
    {T : Finset (Fin N)} (hT : T ⊆ coupledActiveSet N m b) {u v : Fin N}
    (hu : u ∈ coupledActiveSet N m b \ T) (hv : v ∈ coupledActiveSet N m b \ T) :
    #((coupledPermSet N m b).filter fun σ ↦ insert v T ⊆ coupledDiscrepancySet N m b σ) =
      #((coupledPermSet N m b).filter fun σ ↦ insert u T ⊆ coupledDiscrepancySet N m b σ) := by
  have huA := (Finset.mem_sdiff.mp hu).1
  have huT := (Finset.mem_sdiff.mp hu).2
  have hvA := (Finset.mem_sdiff.mp hv).1
  have hvT := (Finset.mem_sdiff.mp hv).2
  refine card_filter_subset_coupledDiscrepancySet_eq_of_card_eq N m b
    #((insert v T) \ (insert u T)) (insert v T) (insert u T)
    (Finset.insert_subset_iff.mpr ⟨hvA, hT⟩) (Finset.insert_subset_iff.mpr ⟨huA, hT⟩) ?_ rfl
  rw [Finset.card_insert_of_notMem hvT, Finset.card_insert_of_notMem huT]

private lemma card_filter_subset_coupledDiscrepancySet_mul {m : ℕ} (hm : m ≤ N)
    (b : Fin N → Bool) {T : Finset (Fin N)} (hT : T ⊆ coupledActiveSet N m b)
    {u : Fin N} (hu : u ∈ coupledActiveSet N m b \ T) :
    (#(coupledActiveSet N m b) - #T) *
        #((coupledPermSet N m b).filter fun σ ↦ insert u T ⊆ coupledDiscrepancySet N m b σ) =
      (coupledDiscrepancyCount N m b - #T) *
        #((coupledPermSet N m b).filter fun σ ↦ T ⊆ coupledDiscrepancySet N m b σ) := by
  let A := coupledActiveSet N m b
  let S := coupledPermSet N m b
  let D := coupledDiscrepancySet N m b
  let cT := S.filter fun σ ↦ T ⊆ D σ
  have hLHS : (∑ v ∈ A \ T, #(S.filter fun σ ↦ insert v T ⊆ D σ)) =
      (#A - #T) * #(S.filter fun σ ↦ insert u T ⊆ D σ) := by
    rw [Finset.sum_congr rfl fun v hv ↦
        card_filter_insert_coupledDiscrepancySet_eq N m b hT hu hv,
      Finset.sum_const, Finset.card_sdiff_of_subset hT, smul_eq_mul]
  have hswap : (∑ v ∈ A \ T, #(S.filter fun σ ↦ insert v T ⊆ D σ)) =
      ∑ σ ∈ cT, #(D σ \ T) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have hS_split : (∑ σ ∈ S, ∑ v ∈ A \ T, if insert v T ⊆ D σ then 1 else 0) =
        ∑ σ ∈ S, if T ⊆ D σ then ∑ v ∈ A \ T, if insert v T ⊆ D σ then 1 else 0 else 0 := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      by_cases hσT : T ⊆ D σ
      · simp [hσT]
      · have hnot : ∀ v, ¬ insert v T ⊆ D σ := fun v hv ↦
          hσT (Finset.Subset.trans (Finset.subset_insert v T) hv)
        simp [hσT, hnot]
    rw [hS_split, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hσT : T ⊆ D σ := (Finset.mem_filter.mp hσ).2
    have hfilt : D σ \ T = (A \ T).filter fun v ↦ insert v T ⊆ D σ := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.insert_subset_iff]
      exact ⟨fun ⟨hvD, hvn⟩ ↦ ⟨⟨coupledDiscrepancySet_subset_coupledActiveSet N m b σ hvD,
        hvn⟩, hvD, hσT⟩, fun ⟨⟨_, hvn⟩, hvD, _⟩ ↦ ⟨hvD, hvn⟩⟩
    rw [hfilt, Finset.card_filter]
  have hRHS : (∑ σ ∈ cT, #(D σ \ T)) = (coupledDiscrepancyCount N m b - #T) * #cT := by
    have hconst : ∀ σ ∈ cT, #(D σ \ T) = coupledDiscrepancyCount N m b - #T := fun σ hσ ↦ by
      rw [Finset.mem_filter] at hσ
      rw [Finset.card_sdiff_of_subset hσ.2, card_coupledDiscrepancySet_eq hm hσ.1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hLHS, hswap, hRHS]

/-- Exact descending-factorial inclusion probability for any subset
$T \subseteq \mathrm{coupledActiveSet}(N, m, b)$ under the uniform conditional measure on
`coupledPermSet N m b`. -/
theorem ratio_card_filter_subset_coupledDiscrepancySet_eq {m : ℕ} (hm : m ≤ N)
    (b : Fin N → Bool) {T : Finset (Fin N)} (hT : T ⊆ coupledActiveSet N m b) :
    (#((coupledPermSet N m b).filter fun σ ↦ T ⊆ coupledDiscrepancySet N m b σ) : ℝ) /
        (#(coupledPermSet N m b) : ℝ) =
      ((coupledDiscrepancyCount N m b).descFactorial #T : ℝ) /
        ((#(coupledActiveSet N m b)).descFactorial #T : ℝ) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have hpos : (#(coupledPermSet N m b) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_coupledPermSet_pos hm b).ne'
    simp [div_self hpos]
  | @insert u T hu ih =>
    have hT' : T ⊆ coupledActiveSet N m b :=
      Finset.Subset.trans (Finset.subset_insert u T) hT
    have hu_diff : u ∈ coupledActiveSet N m b \ T :=
      Finset.mem_sdiff.mpr ⟨hT (Finset.mem_insert_self u T), hu⟩
    have hmul_nat := card_filter_subset_coupledDiscrepancySet_mul hm b hT' hu_diff
    have hmul : ((#(coupledActiveSet N m b) - #T : ℕ) : ℝ) *
        (#((coupledPermSet N m b).filter fun σ ↦ insert u T ⊆ coupledDiscrepancySet N m b σ) : ℝ) =
        ((coupledDiscrepancyCount N m b - #T : ℕ) : ℝ) *
          (#((coupledPermSet N m b).filter fun σ ↦ T ⊆ coupledDiscrepancySet N m b σ) : ℝ) := by
      exact_mod_cast hmul_nat
    have hKT : #T < #(coupledActiveSet N m b) := by
      have hcard := Finset.card_le_card hT
      rw [Finset.card_insert_of_notMem hu] at hcard
      omega
    have hAK0 : ((#(coupledActiveSet N m b) - #T : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    have hS0 : (#(coupledPermSet N m b) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_coupledPermSet_pos hm b).ne'
    have hrec_eq : (#((coupledPermSet N m b).filter fun σ ↦
          insert u T ⊆ coupledDiscrepancySet N m b σ) : ℝ) / (#(coupledPermSet N m b) : ℝ) =
        ((coupledDiscrepancyCount N m b - #T : ℕ) : ℝ) /
          ((#(coupledActiveSet N m b) - #T : ℕ) : ℝ) *
          ((#((coupledPermSet N m b).filter fun σ ↦ T ⊆ coupledDiscrepancySet N m b σ) : ℝ) /
            (#(coupledPermSet N m b) : ℝ)) := by
      field_simp [hAK0, hS0]
      linarith [hmul]
    rw [hrec_eq, ih hT', Finset.card_insert_of_notMem hu,
      Nat.descFactorial_succ, Nat.descFactorial_succ]
    push_cast
    exact (mul_div_mul_comm _ _ _ _).symm

private lemma descFactorial_div_descFactorial_le_div_pow (d K : ℕ) (hdK : d ≤ K) (r : ℕ)
    (hrK : r ≤ K) :
    ((d.descFactorial r : ℝ) / (K.descFactorial r : ℝ)) ≤ ((d : ℝ) / (K : ℝ)) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrK_le : r ≤ K := Nat.le_of_succ_le hrK
    have hstep : ((d - r : ℕ) : ℝ) / ((K - r : ℕ) : ℝ) ≤ (d : ℝ) / (K : ℝ) := by
      rcases Nat.eq_zero_or_pos K with rfl | hKpos
      · omega
      · by_cases hdr : r ≤ d
        · have hKr : 0 < ((K - r : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < K - r)
          have hK0 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
          rw [div_le_div_iff₀ hKr hK0, Nat.cast_sub hdr, Nat.cast_sub hrK_le]
          have hKd : 0 ≤ (r : ℝ) * ((K : ℝ) - (d : ℝ)) := by
            have : (d : ℝ) ≤ (K : ℝ) := by exact_mod_cast hdK
            positivity
          linarith
        · have hd0 : d - r = 0 := by omega
          simp only [hd0, Nat.cast_zero, zero_div]; positivity
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ']
    push_cast
    rw [mul_div_mul_comm]
    exact mul_le_mul hstep (ih hrK_le) (by positivity) (by positivity)

/-- Hypergeometric ratio upper bound $(d(\mathbf{b}) / |A(\mathbf{b})|)^{|T|}$ for every
$T \subseteq \mathrm{coupledActiveSet}(N, m, b)$ when $m \le N$. -/
theorem ratio_card_filter_subset_coupledDiscrepancySet_le {m : ℕ} (hm : m ≤ N)
    (b : Fin N → Bool) {T : Finset (Fin N)} (hT : T ⊆ coupledActiveSet N m b) :
    (#((coupledPermSet N m b).filter fun σ ↦ T ⊆ coupledDiscrepancySet N m b σ) : ℝ) /
        (#(coupledPermSet N m b) : ℝ) ≤
      ((coupledDiscrepancyCount N m b : ℝ) / (#(coupledActiveSet N m b) : ℝ)) ^ #T := by
  rw [ratio_card_filter_subset_coupledDiscrepancySet_eq hm b hT]
  exact descFactorial_div_descFactorial_le_div_pow (coupledDiscrepancyCount N m b)
    #(coupledActiveSet N m b) (coupledDiscrepancyCount_le_card_coupledActiveSet hm b) #T
    (Finset.card_le_card hT)

end DiscrepancyCombinatorics

/-! ### 2. Product Bernoulli and Coupled Permutation Measures -/

section CoupledMeasureMarginals

variable {N : ℕ}

private lemma sum_ofReal_eq_ofReal_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, ENNReal.ofReal (f i)) = ENNReal.ofReal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ← ENNReal.ofReal_add (hf a (Finset.mem_insert_self a s))
        (Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Product $\mathrm{Ber}(p)^{\otimes N}$ probability weight
$\prod_{u=1}^N p^{b_u}(1-p)^{1-b_u}$ at $\mathbf{b} \in \{\mathrm{false}, \mathrm{true}\}^N$. -/
def bernoulliProdWeight (N : ℕ) (p : ℝ) (b : Fin N → Bool) : ℝ :=
  ∏ u : Fin N, if b u = true then p else 1 - p

/-- Definitional unfolding of `bernoulliProdWeight`. -/
theorem bernoulliProdWeight_def (N : ℕ) (p : ℝ) (b : Fin N → Bool) :
    bernoulliProdWeight N p b = ∏ u : Fin N, if b u = true then p else 1 - p := by rfl

/-- Nonnegativity of `bernoulliProdWeight N p b` for `p ∈ [0, 1]`. -/
theorem bernoulliProdWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Fin N → Bool) :
    0 ≤ bernoulliProdWeight N p b := by
  rw [bernoulliProdWeight_def]
  refine Finset.prod_nonneg fun u _ ↦ ?_
  split_ifs <;> linarith

/-- Coordinate-permutation invariance of `bernoulliProdWeight`. -/
theorem bernoulliProdWeight_comp_perm (N : ℕ) (p : ℝ) (b : Fin N → Bool)
    (σ : Equiv.Perm (Fin N)) :
    bernoulliProdWeight N p (b ∘ σ) = bernoulliProdWeight N p b := by
  simp only [bernoulliProdWeight_def, Function.comp_apply]
  exact Fintype.prod_equiv σ _ (fun u ↦ if b u = true then p else 1 - p) fun _ ↦ rfl

/-- Total mass identity $\sum_{\mathbf{b}} \mathrm{bernoulliProdWeight}(N, p, \mathbf{b}) = 1$. -/
theorem sum_bernoulliProdWeight (N : ℕ) (p : ℝ) :
    ∑ b : Fin N → Bool, bernoulliProdWeight N p b = 1 := by
  simp_rw [bernoulliProdWeight_def]
  have hps := Fintype.prod_sum (fun (_ : Fin N) (x : Bool) ↦ if x = true then p else 1 - p)
  rw [← hps]
  have h1 : ∀ _u : Fin N, (∑ x : Bool, if x = true then p else 1 - p) = 1 := fun _ ↦ by
    rw [Fintype.sum_bool]; simp
  exact Finset.prod_eq_one fun u _ ↦ h1 u

private lemma bernoulliHomMeasure_real_singleton {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (b : Fin N → Bool) :
    (bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩).real {b} = bernoulliProdWeight N p b := by
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton, bernoulliProdWeight_def]

/-- Bochner integration against `bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩` for `p ∈ [0, 1]`. -/
theorem integral_bernoulliHomMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (Fin N → Bool) → ℝ) :
    ∫ b, f b ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ =
      ∑ b : Fin N → Bool, bernoulliProdWeight N p b * f b := by
  rw [bernoulliHomMeasure_def, integral_bernoulliProdMeasure_fintype, tsum_fintype]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [bernoulliProdWeight_def]

/-- Invariance of `bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩` under coordinate permutation
$\mathbf{b} \mapsto \mathbf{b} \circ \sigma$. -/
theorem bernoulliHomMeasure_map_comp_perm {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (σ : Equiv.Perm (Fin N)) :
    (bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩).map (fun b : Fin N → Bool ↦ b ∘ σ) =
      bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton b)]
  have hpre : (fun b' : Fin N → Bool ↦ b' ∘ σ) ⁻¹' {b} = {b ∘ σ.symm} := by
    ext b'
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      funext u
      have hu := congrFun h (σ.symm u)
      simpa using hu
    · intro h
      subst h
      funext u
      simp
  rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top (bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩)
      {b ∘ σ.symm}),
    ← ENNReal.ofReal_toReal (measure_ne_top (bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩) {b}),
    ← measureReal_def, ← measureReal_def, bernoulliHomMeasure_real_singleton hp0 hp1,
    bernoulliHomMeasure_real_singleton hp0 hp1, bernoulliProdWeight_comp_perm]

/-- Coupled probability weight on `(Fin N → Bool) × Equiv.Perm (Fin N)` placing uniform conditional
mass `bernoulliProdWeight N p b / #(coupledPermSet N m b)` on `coupledPermSet N m b`. -/
def coupledPermWeight (N m : ℕ) (p : ℝ) (b : Fin N → Bool) (σ : Equiv.Perm (Fin N)) : ℝ :=
  if σ ∈ coupledPermSet N m b then bernoulliProdWeight N p b / (#(coupledPermSet N m b) : ℝ)
  else 0

/-- Definitional unfolding of `coupledPermWeight`. -/
theorem coupledPermWeight_def (N m : ℕ) (p : ℝ) (b : Fin N → Bool) (σ : Equiv.Perm (Fin N)) :
    coupledPermWeight N m p b σ =
      if σ ∈ coupledPermSet N m b then bernoulliProdWeight N p b / (#(coupledPermSet N m b) : ℝ)
      else 0 := by rfl

/-- Nonnegativity of `coupledPermWeight` for `p ∈ [0, 1]`. -/
theorem coupledPermWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ)
    (b : Fin N → Bool) (σ : Equiv.Perm (Fin N)) :
    0 ≤ coupledPermWeight N m p b σ := by
  rw [coupledPermWeight_def]
  split_ifs
  · exact div_nonneg (bernoulliProdWeight_nonneg hp0 hp1 b) (Nat.cast_nonneg _)
  · exact le_rfl

private lemma card_bernoulliTrueFinset_comp_perm (b : Fin N → Bool) (σ : Equiv.Perm (Fin N)) :
    #(bernoulliTrueFinset (b ∘ σ)) = #(bernoulliTrueFinset b) := by
  refine Finset.card_bij (fun u _ ↦ σ u) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
    (fun v hv ↦ ⟨σ.symm v, ?_, σ.apply_symm_apply v⟩)
  · simpa [mem_bernoulliTrueFinset_iff] using hu
  · simpa [mem_bernoulliTrueFinset_iff] using hv

private lemma mul_inv_mem_coupledPermSet_comp_iff {m : ℕ} (b : Fin N → Bool)
    (σ τ : Equiv.Perm (Fin N)) :
    (σ⁻¹ * τ) ∈ coupledPermSet N m (b ∘ σ) ↔ τ ∈ coupledPermSet N m b := by
  rw [mem_coupledPermSet_iff, mem_coupledPermSet_iff, card_bernoulliTrueFinset_comp_perm]
  by_cases hmb : m ≤ #(bernoulliTrueFinset b)
  · simp only [hmb, ↓reduceIte, Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      σ.apply_symm_apply]
  · simp only [hmb, ↓reduceIte]
    constructor
    · intro h u hu
      obtain ⟨i, hi, hi_eq⟩ := Finset.mem_image.mp (h (σ.symm u) (by simpa using hu))
      refine Finset.mem_image.mpr ⟨i, hi, ?_⟩
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] at hi_eq
      exact σ.symm.injective hi_eq
    · intro h v hv
      obtain ⟨i, hi, hi_eq⟩ := Finset.mem_image.mp (h (σ v) hv)
      refine Finset.mem_image.mpr ⟨i, hi, ?_⟩
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, hi_eq, σ.symm_apply_apply]

private lemma card_coupledPermSet_comp_perm (m : ℕ) (b : Fin N → Bool)
    (σ : Equiv.Perm (Fin N)) :
    #(coupledPermSet N m (b ∘ σ)) = #(coupledPermSet N m b) := by
  symm
  refine Finset.card_bij (fun τ _ ↦ σ⁻¹ * τ)
    (fun τ hτ ↦ (mul_inv_mem_coupledPermSet_comp_iff b σ τ).mpr hτ)
    (fun _ _ _ _ h ↦ mul_left_cancel h)
    (fun ρ hρ ↦ ⟨σ * ρ, (mul_inv_mem_coupledPermSet_comp_iff b σ (σ * ρ)).mp
      (by simpa using hρ), by simp⟩)

private lemma coupledPermWeight_comp_one (N m : ℕ) (p : ℝ) (b : Fin N → Bool)
    (σ : Equiv.Perm (Fin N)) :
    coupledPermWeight N m p (b ∘ σ) 1 = coupledPermWeight N m p b σ := by
  rw [coupledPermWeight_def, coupledPermWeight_def]
  have hmem : (1 : Equiv.Perm (Fin N)) ∈ coupledPermSet N m (b ∘ σ) ↔
      σ ∈ coupledPermSet N m b := by
    simpa using mul_inv_mem_coupledPermSet_comp_iff (m := m) b σ σ
  simp only [hmem, bernoulliProdWeight_comp_perm, card_coupledPermSet_comp_perm]

private lemma sum_coupledPermWeight_perm {m : ℕ} (hm : m ≤ N) (p : ℝ) (b : Fin N → Bool) :
    ∑ σ : Equiv.Perm (Fin N), coupledPermWeight N m p b σ = bernoulliProdWeight N p b := by
  simp_rw [coupledPermWeight_def, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun σ ↦ σ ∈ coupledPermSet N m b) = coupledPermSet N m b := by
    ext σ; simp
  rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  have hpos : (#(coupledPermSet N m b) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_coupledPermSet_pos hm b).ne'
  field_simp [hpos]

private lemma sum_coupledPermWeight_bool_eq_perm_one (N m : ℕ) (p : ℝ)
    (σ : Equiv.Perm (Fin N)) :
    ∑ b : Fin N → Bool, coupledPermWeight N m p b σ =
      ∑ b : Fin N → Bool, coupledPermWeight N m p b 1 := by
  let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
    { toFun := fun b ↦ b ∘ σ
      invFun := fun b ↦ b ∘ σ.symm
      left_inv := fun b ↦ by funext u; simp
      right_inv := fun b ↦ by funext u; simp }
  rw [← Fintype.sum_equiv e (fun b ↦ coupledPermWeight N m p b σ)
    (fun b ↦ coupledPermWeight N m p b 1)]
  intro b
  exact (coupledPermWeight_comp_one N m p b σ).symm

private lemma sum_coupledPermWeight_bool {m : ℕ} (hm : m ≤ N) (p : ℝ)
    (σ : Equiv.Perm (Fin N)) :
    ∑ b : Fin N → Bool, coupledPermWeight N m p b σ = ((N.factorial : ℝ))⁻¹ := by
  let c : ℝ := ∑ b : Fin N → Bool, coupledPermWeight N m p b 1
  have hconst : ∀ τ : Equiv.Perm (Fin N),
      ∑ b : Fin N → Bool, coupledPermWeight N m p b τ = c :=
    sum_coupledPermWeight_bool_eq_perm_one N m p
  have htot : ∑ τ : Equiv.Perm (Fin N), ∑ b : Fin N → Bool, coupledPermWeight N m p b τ = 1 := by
    rw [Finset.sum_comm]
    simp_rw [sum_coupledPermWeight_perm hm p]
    exact sum_bernoulliProdWeight N p
  rw [Finset.sum_congr rfl fun τ _ ↦ hconst τ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at htot
  have hfac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos N).ne'
  rw [hconst σ]
  exact eq_inv_of_mul_eq_one_right (mul_comm c _ ▸ htot)

/-- Coupled joint probability measure on `(Fin N → Bool) × Equiv.Perm (Fin N)` whose first
marginal is `bernoulliProdMeasure N p` and whose second marginal is `Equiv.Perm.uniformMeasure
(Fin N)`. -/
def coupledPermMeasure (N m : ℕ) (p : ℝ) [MeasurableSpace (Equiv.Perm (Fin N))] :
    Measure ((Fin N → Bool) × Equiv.Perm (Fin N)) :=
  Measure.sum fun ω : (Fin N → Bool) × Equiv.Perm (Fin N) ↦
    ENNReal.ofReal (coupledPermWeight N m p ω.1 ω.2) • Measure.dirac ω

/-- Definitional unfolding of `coupledPermMeasure`. -/
theorem coupledPermMeasure_def (N m : ℕ) (p : ℝ) [MeasurableSpace (Equiv.Perm (Fin N))] :
    coupledPermMeasure N m p =
      Measure.sum fun ω : (Fin N → Bool) × Equiv.Perm (Fin N) ↦
        ENNReal.ofReal (coupledPermWeight N m p ω.1 ω.2) • Measure.dirac ω := by rfl

/-- `coupledPermMeasure N m p` is a finite measure. -/
instance instIsFiniteMeasureCoupledPermMeasure (N m : ℕ) (p : ℝ)
    [MeasurableSpace (Equiv.Perm (Fin N))] :
    IsFiniteMeasure (coupledPermMeasure N m p) where
  measure_univ_lt_top := by
    rw [coupledPermMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

/-- Singleton `ℝ≥0∞` mass of `coupledPermMeasure N m p`. -/
@[simp, grind =]
theorem coupledPermMeasure_singleton (N m : ℕ) (p : ℝ)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    (ω : (Fin N → Bool) × Equiv.Perm (Fin N)) :
    coupledPermMeasure N m p {ω} = ENNReal.ofReal (coupledPermWeight N m p ω.1 ω.2) := by
  rw [coupledPermMeasure_def, Measure.sum_apply _ (measurableSet_singleton ω), tsum_fintype]
  have hterm (ω' : (Fin N → Bool) × Equiv.Perm (Fin N)) :
      (ENNReal.ofReal (coupledPermWeight N m p ω'.1 ω'.2) • Measure.dirac ω') {ω} =
        if ω' = ω then ENNReal.ofReal (coupledPermWeight N m p ω.1 ω.2) else 0 := by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton ω)]
    by_cases h : ω' = ω
    · subst h; simp
    · simp [h]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Singleton real mass of `coupledPermMeasure N m p` for `p ∈ [0, 1]`. -/
theorem coupledPermMeasure_real_singleton {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    (ω : (Fin N → Bool) × Equiv.Perm (Fin N)) :
    (coupledPermMeasure N m p).real {ω} = coupledPermWeight N m p ω.1 ω.2 := by
  rw [measureReal_def, coupledPermMeasure_singleton,
    ENNReal.toReal_ofReal (coupledPermWeight_nonneg hp0 hp1 m ω.1 ω.2)]

/-- For $m \le N$ and $p \in [0, 1]$, `coupledPermMeasure N m p` is a probability measure. -/
theorem isProbabilityMeasure_coupledPermMeasure {m : ℕ} (hm : m ≤ N) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) [MeasurableSpace (Equiv.Perm (Fin N))] :
    IsProbabilityMeasure (coupledPermMeasure N m p) where
  measure_univ := by
    rw [coupledPermMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [sum_ofReal_eq_ofReal_sum Finset.univ _
        (fun ω _ ↦ coupledPermWeight_nonneg hp0 hp1 m ω.1 ω.2),
      Fintype.sum_prod_type]
    simp_rw [sum_coupledPermWeight_perm hm p]
    rw [sum_bernoulliProdWeight, ENNReal.ofReal_one]

/-- Bochner integration against `coupledPermMeasure N m p` for `p ∈ [0, 1]`. -/
theorem integral_coupledPermMeasure {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    (f : (Fin N → Bool) × Equiv.Perm (Fin N) → ℝ) :
    ∫ ω, f ω ∂coupledPermMeasure N m p =
      ∑ ω : (Fin N → Bool) × Equiv.Perm (Fin N), coupledPermWeight N m p ω.1 ω.2 * f ω := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [smul_eq_mul, coupledPermMeasure_real_singleton hp0 hp1 ω]

/-- Disintegrated Bochner integral over `coupledPermMeasure N m p` factoring into the product
Bernoulli outer sum and conditional uniform average over `coupledPermSet N m b`. -/
theorem integral_coupledPermMeasure_cond {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    (f : (Fin N → Bool) → Equiv.Perm (Fin N) → ℝ) :
    ∫ ω, f ω.1 ω.2 ∂coupledPermMeasure N m p =
      ∑ b : Fin N → Bool, bernoulliProdWeight N p b *
        ((#(coupledPermSet N m b) : ℝ)⁻¹ * ∑ σ ∈ coupledPermSet N m b, f b σ) := by
  rw [integral_coupledPermMeasure hp0 hp1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hterm (σ : Equiv.Perm (Fin N)) :
      coupledPermWeight N m p b σ * f b σ =
        if σ ∈ coupledPermSet N m b then
          (bernoulliProdWeight N p b * (#(coupledPermSet N m b) : ℝ)⁻¹) * f b σ
        else 0 := by
    rw [coupledPermWeight_def]
    split_ifs
    · rw [div_eq_mul_inv]
    · simp
  simp_rw [hterm, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun σ ↦ σ ∈ coupledPermSet N m b) = coupledPermSet N m b := by
    ext σ; simp
  rw [hfilt, ← Finset.mul_sum, mul_assoc]

/-- First coordinate marginal of `coupledPermMeasure N m p`: pushing forward by `Prod.fst` yields
`bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩`. -/
theorem coupledPermMeasure_map_fst {m : ℕ} (hm : m ≤ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    [MeasurableSpace (Equiv.Perm (Fin N))] :
    (coupledPermMeasure N m p).map Prod.fst = bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.map_apply measurable_fst (measurableSet_singleton b),
    coupledPermMeasure_def, Measure.sum_apply _
      ((measurableSet_singleton b).preimage measurable_fst),
    tsum_fintype, Fintype.sum_prod_type]
  have hterm (b' : Fin N → Bool) (σ : Equiv.Perm (Fin N)) :
      (ENNReal.ofReal (coupledPermWeight N m p b' σ) • Measure.dirac (b', σ))
          (Prod.fst ⁻¹' {b}) =
        if b' = b then ENNReal.ofReal (coupledPermWeight N m p b σ) else 0 := by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _
      ((measurableSet_singleton b).preimage measurable_fst)]
    by_cases h : b' = b
    · subst h; simp
    · simp [Set.mem_preimage, Set.mem_singleton_iff, h]
  have hrow (b' : Fin N → Bool) :
      (∑ σ : Equiv.Perm (Fin N),
          (ENNReal.ofReal (coupledPermWeight N m p b' σ) • Measure.dirac (b', σ))
            (Prod.fst ⁻¹' {b})) =
        if b' = b then ∑ σ : Equiv.Perm (Fin N), ENNReal.ofReal (coupledPermWeight N m p b σ)
        else 0 := by
    simp_rw [hterm]
    split_ifs <;> simp
  simp only [hrow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [sum_ofReal_eq_ofReal_sum Finset.univ _ (fun σ _ ↦ coupledPermWeight_nonneg hp0 hp1 m b σ),
    sum_coupledPermWeight_perm hm p,
    ← ENNReal.ofReal_toReal (measure_ne_top (bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩) {b}),
    ← measureReal_def, bernoulliHomMeasure_real_singleton hp0 hp1]

/-- Pushing `f ∘ Prod.fst` under `coupledPermMeasure N m p` equals its integral under
`bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩`. -/
theorem integral_fst_coupledPermMeasure {m : ℕ} (hm : m ≤ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    [MeasurableSpace (Equiv.Perm (Fin N))] (f : (Fin N → Bool) → ℝ) :
    ∫ ω, f ω.1 ∂coupledPermMeasure N m p =
      ∫ b, f b ∂bernoulliHomMeasure (Fin N) ⟨p, hp0, hp1⟩ := by
  have h := integral_map (φ := Prod.fst) (μ := coupledPermMeasure N m p)
    measurable_fst.aemeasurable Measurable.of_discrete.aestronglyMeasurable (f := f)
  rw [coupledPermMeasure_map_fst hm hp0 hp1] at h
  exact h.symm

/-- Second coordinate marginal of `coupledPermMeasure N m p`: pushing forward by `Prod.snd`
yields `Equiv.Perm.uniformMeasure (Fin N)`. -/
theorem coupledPermMeasure_map_snd {m : ℕ} (hm : m ≤ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))] :
    (coupledPermMeasure N m p).map Prod.snd = Equiv.Perm.uniformMeasure (Fin N) := by
  refine Measure.ext_of_singleton fun σ ↦ ?_
  rw [Measure.map_apply measurable_snd (measurableSet_singleton σ),
    coupledPermMeasure_def, Measure.sum_apply _
      ((measurableSet_singleton σ).preimage measurable_snd),
    tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm]
  have hterm (τ : Equiv.Perm (Fin N)) (b : Fin N → Bool) :
      (ENNReal.ofReal (coupledPermWeight N m p b τ) • Measure.dirac (b, τ))
          (Prod.snd ⁻¹' {σ}) =
        if τ = σ then ENNReal.ofReal (coupledPermWeight N m p b σ) else 0 := by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _
      ((measurableSet_singleton σ).preimage measurable_snd)]
    by_cases h : τ = σ
    · subst h; simp
    · simp [Set.mem_preimage, Set.mem_singleton_iff, h]
  have hrow (τ : Equiv.Perm (Fin N)) :
      (∑ b : Fin N → Bool,
          (ENNReal.ofReal (coupledPermWeight N m p b τ) • Measure.dirac (b, τ))
            (Prod.snd ⁻¹' {σ})) =
        if τ = σ then ∑ b : Fin N → Bool, ENNReal.ofReal (coupledPermWeight N m p b σ)
        else 0 := by
    simp_rw [hterm]
    split_ifs <;> simp
  simp only [hrow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [sum_ofReal_eq_ofReal_sum Finset.univ _ (fun b _ ↦ coupledPermWeight_nonneg hp0 hp1 m b σ),
    sum_coupledPermWeight_bool hm p σ, Equiv.Perm.uniformMeasure_singleton, Fintype.card_fin]
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  rw [ENNReal.ofReal_inv_of_pos hfac_pos, ENNReal.ofReal_natCast]

/-- Pushing `f ∘ Prod.snd` under `coupledPermMeasure N m p` equals its integral under
`Equiv.Perm.uniformMeasure (Fin N)`. -/
theorem integral_snd_coupledPermMeasure {m : ℕ} (hm : m ≤ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    (f : Equiv.Perm (Fin N) → ℝ) :
    ∫ ω, f ω.2 ∂coupledPermMeasure N m p =
      ∫ σ, f σ ∂Equiv.Perm.uniformMeasure (Fin N) := by
  have h := integral_map (φ := Prod.snd) (μ := coupledPermMeasure N m p)
    measurable_snd.aemeasurable Measurable.of_discrete.aestronglyMeasurable (f := f)
  rw [coupledPermMeasure_map_snd hm hp0 hp1] at h
  exact h.symm

end CoupledMeasureMarginals

end ProbabilityTheory

end
