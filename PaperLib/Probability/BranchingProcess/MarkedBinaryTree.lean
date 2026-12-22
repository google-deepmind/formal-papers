module

public import PaperLib.Probability.BranchingProcess.TreeMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.UniformOn
public import TauCeti.MeasureTheory.MeasurableSpace.List

/-!
# Marked Binary Galton–Watson Trees and Uniform Leaf Selection

This module defines leaf sets, independent Bernoulli leaf markings, uniform leaf and marked-leaf
selection kernels, and conjugate quadratic generating-function parameters for binary Galton–Watson
trees.

## Main declarations

- **Leaf sets and counts**: `ProbabilityTheory.ulamHarrisLeafSet`,
  `ProbabilityTheory.ulamHarrisLeafCount`,
  `ProbabilityTheory.ulamHarrisLeafCount_eq_sum_ulamHarrisShift`.
- **Marked subtree shifts and marked binary Galton–Watson measures**:
  `ProbabilityTheory.markedUlamHarrisShift`, `ProbabilityTheory.markedBinaryGWMeasure`,
  `ProbabilityTheory.markedBinaryGWMeasure_map_root_shift`,
  `ProbabilityTheory.markedBinaryGWMeasure_cond_nil_eq_two_map_shift`.
- **Marked leaf sets and uniform leaf-selection kernels**: `ProbabilityTheory.markedLeafSet`,
  `ProbabilityTheory.markedLeafCount`,
  `ProbabilityTheory.markedLeafCount_eq_sum_markedUlamHarrisShift`,
  `ProbabilityTheory.ulamHarrisLeafKernel`, `ProbabilityTheory.markedLeafKernel`,
  `ProbabilityTheory.markedBinaryGWLeafMeasure`,
  `ProbabilityTheory.markedBinaryGWMarkedLeafMeasure`.
- **Conjugate binary generating-function parameters**: `ProbabilityTheory.conjBinaryProb`,
  `ProbabilityTheory.conjBinaryProb_mul_one_sub`, `ProbabilityTheory.markedGenParam`,
  `ProbabilityTheory.markedGenParam_mem_Ioo`.

## References

* Céline Bonnet, Hélène Leman, *Site frequency spectrum of a rescued population under rare
  resistant mutations*, arXiv:2303.04069 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal MeasureTheory

namespace ProbabilityTheory

/-! ### Leaf sets and leaf counts -/

section LeafSets

private lemma measurable_ulamHarrisAlive (u : List ℕ) :
    Measurable (fun ω : List ℕ → ℕ ↦ ulamHarrisAlive ω u) := by
  induction u with
  | nil => simp only [ulamHarrisAlive_nil]; exact measurable_const
  | cons i v ih =>
    have h1 : Measurable (fun ω : List ℕ → ℕ ↦ decide (i < ω [])) :=
      (measurable_of_countable (fun k : ℕ ↦ decide (i < k))).comp (measurable_pi_apply [])
    have h2 := ih.comp (measurable_ulamHarrisShift [i])
    simpa only [Function.comp_def, ulamHarrisAlive_cons] using
      (measurable_of_countable (fun p : Bool × Bool ↦ p.1 && p.2)).comp (h1.prodMk h2)

private lemma measure_countable_eq_tsum {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] (μ : Measure α) (t : Set α) :
    μ t = ∑' u : α, t.indicator (fun u ↦ μ {u}) u := by
  classical
  have hunion : t = ⋃ u : α, if u ∈ t then ({u} : Set α) else ∅ := by
    ext w; simp only [mem_iUnion]; refine ⟨fun hw ↦ ⟨w, by simp [hw]⟩, fun ⟨u, hu⟩ ↦ ?_⟩
    by_cases hut : u ∈ t
    · simp only [hut, ↓reduceIte, mem_singleton_iff] at hu; rwa [hu]
    · simp [hut] at hu
  have hdisj : Pairwise fun u v : α ↦
      Disjoint (if u ∈ t then ({u} : Set α) else ∅) (if v ∈ t then ({v} : Set α) else ∅) := by
    intro u v huv; refine Set.disjoint_left.mpr fun w hwu hwv ↦ huv ?_
    by_cases hut : u ∈ t <;> by_cases hvt : v ∈ t
    · simp only [hut, ↓reduceIte, mem_singleton_iff] at hwu
      simp only [hvt, ↓reduceIte, mem_singleton_iff] at hwv
      exact hwu.symm.trans hwv
    · simp [hvt] at hwv
    · simp [hut] at hwu
    · simp [hut] at hwu
  conv_lhs => rw [hunion]
  rw [measure_iUnion hdisj fun u ↦ by by_cases hut : u ∈ t <;> simp [hut]]
  exact tsum_congr fun u ↦ by by_cases hut : u ∈ t <;> simp [hut]

private lemma measurable_ncard_of_countable {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    {F : Ω → Set α} (hF : ∀ u : α, MeasurableSet {ω | u ∈ F ω}) :
    Measurable (fun ω ↦ (F ω).ncard) := by
  have hc : Measurable (fun ω ↦ Measure.count (F ω)) := by
    have heq : (fun ω ↦ Measure.count (F ω)) =
        fun ω ↦ ∑' u : α, Set.indicator {ω' | u ∈ F ω'} 1 ω := funext fun ω ↦ by
      rw [measure_countable_eq_tsum]
      exact tsum_congr fun u ↦ by by_cases hu : u ∈ F ω <;> simp [hu]
    rw [heq]; exact Measurable.tsum fun u ↦ measurable_const.indicator (hF u)
  refine measurable_to_countable' fun k ↦ ?_
  cases k with
  | zero =>
    suffices (fun ω ↦ (F ω).ncard) ⁻¹' {0} = (fun ω ↦ Measure.count (F ω)) ⁻¹' ({0} ∪ {⊤}) by
      rw [this]; exact hc ((measurableSet_singleton 0).union (measurableSet_singleton ⊤))
    ext ω; simp only [mem_preimage, mem_singleton_iff, mem_union]
    by_cases hfin : (F ω).Finite
    · rw [Measure.count_apply_finite _ hfin, Set.ncard_eq_toFinset_card (F ω) hfin]; simp
    · rw [Set.Infinite.ncard hfin, Measure.count_apply_infinite hfin]; simp
  | succ k =>
    suffices (fun ω ↦ (F ω).ncard) ⁻¹' {k + 1} =
        (fun ω ↦ Measure.count (F ω)) ⁻¹' {((k + 1 : ℕ) : ℝ≥0∞)} by
      rw [this]; exact hc (measurableSet_singleton _)
    ext ω; simp only [mem_preimage, mem_singleton_iff]
    by_cases hfin : (F ω).Finite
    · rw [Measure.count_apply_finite _ hfin, Set.ncard_eq_toFinset_card (F ω) hfin, Nat.cast_inj]
    · rw [Set.Infinite.ncard hfin, Measure.count_apply_infinite hfin]
      exact iff_of_false (Nat.zero_ne_add_one k) (ENNReal.top_ne_natCast (k + 1))

private lemma ncard_iUnion_lt_cons {k : ℕ} {S : ℕ → Set (List ℕ)}
    (hfin : ∀ i < k, (S i).Finite) :
    (⋃ i < k, (List.cons i) '' S i).ncard = ∑ i ∈ Finset.range k, (S i).ncard := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : (⋃ i < k + 1, (List.cons i) '' S i) =
        (⋃ i < k, (List.cons i) '' S i) ∪ (List.cons k) '' S k := by
      ext u; simp only [mem_iUnion, exists_prop, mem_union]
      refine ⟨fun ⟨i, hi, hu⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inl ⟨i, hlt, hu⟩
        · exact Or.inr hu
      · rcases h with ⟨i, hi, hu⟩ | hu
        · exact ⟨i, Nat.lt_succ_of_lt hi, hu⟩
        · exact ⟨k, Nat.lt_succ_self k, hu⟩
    have hdisj : Disjoint (⋃ i < k, (List.cons i) '' S i) ((List.cons k) '' S k) := by
      refine Set.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
      simp only [mem_iUnion, exists_prop, Set.mem_image] at hw1 hw2
      rcases hw1 with ⟨i, hi, _, _, rfl⟩; rcases hw2 with ⟨_, _, heq⟩
      exact hi.ne (List.cons.inj heq).1.symm
    have hfin1 : (⋃ i < k, (List.cons i) '' S i).Finite := by
      rw [show (⋃ i < k, (List.cons i) '' S i) = ⋃ i : Fin k, (List.cons (i : ℕ)) '' S i by
        ext; simp [Fin.exists_iff]]
      exact Set.finite_iUnion fun i ↦ (hfin i (Nat.lt_succ_of_lt i.isLt)).image _
    rw [hsplit, Set.ncard_union_eq hdisj hfin1 ((hfin k (Nat.lt_succ_self k)).image _),
      ih (fun i hi ↦ hfin i (Nat.lt_succ_of_lt hi)),
      Set.ncard_image_of_injective _ List.cons_injective, Finset.sum_range_succ]

/-- The leaf set $\mathcal{L}(\omega) = \{u \in \mathcal{T}(\omega) \mid \omega(u) = 0\}$ of a
reproduction configuration $\omega : \mathrm{List}\;\mathbb{N} \to \mathbb{N}$. -/
def ulamHarrisLeafSet (ω : List ℕ → ℕ) : Set (List ℕ) :=
  {u ∈ ulamHarrisAliveSet ω | ω u = 0}

theorem ulamHarrisLeafSet_def (ω : List ℕ → ℕ) :
    ulamHarrisLeafSet ω = {u ∈ ulamHarrisAliveSet ω | ω u = 0} := by rfl

@[simp, grind =]
theorem mem_ulamHarrisLeafSet_iff {ω : List ℕ → ℕ} {u : List ℕ} :
    u ∈ ulamHarrisLeafSet ω ↔ u ∈ ulamHarrisAliveSet ω ∧ ω u = 0 := by rfl

/-- Every leaf in `ProbabilityTheory.ulamHarrisLeafSet` $\omega$ belongs to
$\mathcal{T}(\omega)$. -/
theorem ulamHarrisLeafSet_subset_ulamHarrisAliveSet (ω : List ℕ → ℕ) :
    ulamHarrisLeafSet ω ⊆ ulamHarrisAliveSet ω := fun _ h ↦ h.1

/-- When $\omega([]) = 0$, the leaf set is $\{[]\}$. -/
theorem ulamHarrisLeafSet_of_nil_eq_zero {ω : List ℕ → ℕ} (h0 : ω [] = 0) :
    ulamHarrisLeafSet ω = {[]} := by
  ext u; rw [mem_ulamHarrisLeafSet_iff, mem_singleton_iff]
  cases u <;> simp [mem_ulamHarrisAliveSet_iff, ulamHarrisAlive_cons, h0]

/-- Root-branch decomposition of `ProbabilityTheory.ulamHarrisLeafSet` when $1 \le \omega([])$. -/
theorem ulamHarrisLeafSet_of_one_le_nil {ω : List ℕ → ℕ} (h1 : 1 ≤ ω []) :
    ulamHarrisLeafSet ω =
      ⋃ i < ω [], (List.cons i) '' ulamHarrisLeafSet (ulamHarrisShift [i] ω) := by
  ext u; simp only [mem_ulamHarrisLeafSet_iff, mem_iUnion, exists_prop, Set.mem_image]
  cases u with
  | nil =>
    simp only [nil_mem_ulamHarrisAliveSet, true_and, reduceCtorEq, and_false, exists_false,
      iff_false]; omega
  | cons i v =>
    simp only [mem_ulamHarrisAliveSet_iff, ulamHarrisAlive_cons, Bool.and_eq_true,
      decide_eq_true_eq, List.cons.injEq, ulamHarrisShift_apply, List.singleton_append]
    exact ⟨fun ⟨⟨hi, hv⟩, h0⟩ ↦ ⟨i, hi, v, ⟨hv, h0⟩, rfl, rfl⟩,
      fun ⟨_, hj, _, ⟨hw, h0⟩, rfl, rfl⟩ ↦ ⟨⟨hj, hw⟩, h0⟩⟩

/-- Whenever $\mathcal{T}(\omega)$ is finite, $\mathcal{L}(\omega)$ is finite. -/
theorem finite_ulamHarrisLeafSet {ω : List ℕ → ℕ} (hfin : (ulamHarrisAliveSet ω).Finite) :
    (ulamHarrisLeafSet ω).Finite :=
  hfin.subset (ulamHarrisLeafSet_subset_ulamHarrisAliveSet ω)

/-- Every finite genealogical tree $\mathcal{T}(\omega)$ has at least one leaf. -/
theorem nonempty_ulamHarrisLeafSet {ω : List ℕ → ℕ} (hfin : (ulamHarrisAliveSet ω).Finite) :
    (ulamHarrisLeafSet ω).Nonempty := by
  obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image hfin.toFinset List.length
    ⟨[], hfin.mem_toFinset.mpr (nil_mem_ulamHarrisAliveSet ω)⟩
  have hu_alive : u ∈ ulamHarrisAliveSet ω := hfin.mem_toFinset.mp hu_mem
  refine ⟨u, hu_alive, ?_⟩
  by_contra hne
  have hle := hu_max (u ++ [0]) (hfin.mem_toFinset.mpr
    (mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨hu_alive, Nat.pos_of_ne_zero hne⟩))
  simp at hle

/-- Measurability of $\{\omega \mid (\mathcal{T}(\omega)).\mathrm{Finite}\}$. -/
theorem measurableSet_finite_ulamHarrisAliveSet :
    MeasurableSet {ω : List ℕ → ℕ | (ulamHarrisAliveSet ω).Finite} := by
  rw [show {ω : List ℕ → ℕ | (ulamHarrisAliveSet ω).Finite} =
      {ω : List ℕ → ℕ | HasInfiniteUlamHarrisRay ω}ᶜ by
    ext ω; rw [mem_ofPred_eq, mem_compl_iff, mem_ofPred_eq,
      hasInfiniteUlamHarrisRay_iff_infinite_ulamHarrisAliveSet, Set.not_infinite]]
  exact measurableSet_hasInfiniteUlamHarrisRay.compl

private lemma measurableSet_mem_ulamHarrisLeafSet (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | u ∈ ulamHarrisLeafSet ω} :=
  (measurable_ulamHarrisAlive u (measurableSet_singleton true)).inter
    (measurable_pi_apply u (measurableSet_singleton 0))

/-- The leaf count $\mathrm{ulamHarrisLeafCount}(\omega) = |\mathcal{L}(\omega)|$. -/
def ulamHarrisLeafCount (ω : List ℕ → ℕ) : ℕ :=
  (ulamHarrisLeafSet ω).ncard

theorem ulamHarrisLeafCount_def :
    ulamHarrisLeafCount = fun ω : List ℕ → ℕ ↦ (ulamHarrisLeafSet ω).ncard := by rfl

@[grind =]
theorem ulamHarrisLeafCount_apply (ω : List ℕ → ℕ) :
    ulamHarrisLeafCount ω = (ulamHarrisLeafSet ω).ncard := by rfl

/-- When $\omega([]) = 0$, the leaf count equals $1$. -/
theorem ulamHarrisLeafCount_of_nil_eq_zero {ω : List ℕ → ℕ} (h0 : ω [] = 0) :
    ulamHarrisLeafCount ω = 1 := by
  rw [ulamHarrisLeafCount_apply, ulamHarrisLeafSet_of_nil_eq_zero h0, Set.ncard_singleton]

/-- When $\mathcal{T}(\omega)$ is finite, $1 \le \mathrm{ulamHarrisLeafCount}(\omega)$. -/
theorem one_le_ulamHarrisLeafCount {ω : List ℕ → ℕ} (hfin : (ulamHarrisAliveSet ω).Finite) :
    1 ≤ ulamHarrisLeafCount ω := by
  rw [ulamHarrisLeafCount_apply, Nat.one_le_iff_ne_zero]
  exact ((Set.ncard_pos (finite_ulamHarrisLeafSet hfin)).mpr
    (nonempty_ulamHarrisLeafSet hfin)).ne'

private lemma finite_ulamHarrisAliveSet_shift {ω : List ℕ → ℕ}
    (hfin : (ulamHarrisAliveSet ω).Finite) {i : ℕ} (hi : i < ω []) :
    (ulamHarrisAliveSet (ulamHarrisShift [i] ω)).Finite := by
  refine Finite.of_finite_image (f := List.cons i) (hfin.subset ?_) List.cons_injective.injOn
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_ulamHarrisAliveSet_iff, ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hi, hu⟩

/-- Root-branch additivity of `ProbabilityTheory.ulamHarrisLeafCount` on finite trees. -/
theorem ulamHarrisLeafCount_eq_sum_ulamHarrisShift {ω : List ℕ → ℕ}
    (hfin : (ulamHarrisAliveSet ω).Finite) (h1 : 1 ≤ ω []) :
    ulamHarrisLeafCount ω =
      ∑ i ∈ Finset.range (ω []), ulamHarrisLeafCount (ulamHarrisShift [i] ω) := by
  rw [ulamHarrisLeafCount_apply, ulamHarrisLeafSet_of_one_le_nil h1,
    ncard_iUnion_lt_cons fun i hi ↦
      finite_ulamHarrisLeafSet (finite_ulamHarrisAliveSet_shift hfin hi)]; rfl

/-- Measurability of `ProbabilityTheory.ulamHarrisLeafCount`. -/
@[fun_prop]
theorem measurable_ulamHarrisLeafCount : Measurable ulamHarrisLeafCount :=
  measurable_ncard_of_countable measurableSet_mem_ulamHarrisLeafSet

end LeafSets

/-! ### Marked subtree shifts and marked binary Galton–Watson measures -/

section MarkedMeasures

/-- Subtree shift on marked Ulam–Harris configurations at word
$v \in \mathrm{List}\;\mathbb{N}$. -/
def markedUlamHarrisShift (v : List ℕ)
    (ωm : (List ℕ → ℕ) × (List ℕ → Bool)) : (List ℕ → ℕ) × (List ℕ → Bool) :=
  (ulamHarrisShift v ωm.1, fun u ↦ ωm.2 (v ++ u))

theorem markedUlamHarrisShift_def (v : List ℕ)
    (ωm : (List ℕ → ℕ) × (List ℕ → Bool)) :
    markedUlamHarrisShift v ωm = (ulamHarrisShift v ωm.1, fun u ↦ ωm.2 (v ++ u)) := by rfl

@[simp, grind =]
theorem markedUlamHarrisShift_fst (v : List ℕ) (ωm : (List ℕ → ℕ) × (List ℕ → Bool)) :
    (markedUlamHarrisShift v ωm).1 = ulamHarrisShift v ωm.1 := by rfl

@[simp, grind =]
theorem markedUlamHarrisShift_snd_apply (v : List ℕ)
    (ωm : (List ℕ → ℕ) × (List ℕ → Bool)) (u : List ℕ) :
    (markedUlamHarrisShift v ωm).2 u = ωm.2 (v ++ u) := by rfl

/-- Measurability of `ProbabilityTheory.markedUlamHarrisShift`. -/
@[fun_prop]
theorem measurable_markedUlamHarrisShift (v : List ℕ) :
    Measurable (markedUlamHarrisShift v) :=
  ((measurable_ulamHarrisShift v).comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply (v ++ u)).comp measurable_snd)

/-- The marked binary Galton–Watson probability measure $\mathbb{P}_{p, \beta}$ on
$(\mathrm{List}\;\mathbb{N} \to \mathbb{N}) \times (\mathrm{List}\;\mathbb{N} \to \mathrm{Bool})$,
with parameters clamped to $[0, 1]$ outside the unit interval. -/
def markedBinaryGWMeasure (p β : ℝ) : Measure ((List ℕ → ℕ) × (List ℕ → Bool)) :=
  (gwTreeMeasure (binaryOffspringMeasure (1 - max 0 (min 1 p)) 0 (max 0 (min 1 p)))).prod
    (Measure.infinitePi (fun _ : List ℕ ↦
      bernoulliMeasure true false
        ⟨max 0 (min 1 β), le_max_left 0 _, max_le zero_le_one (min_le_left 1 β)⟩))

theorem markedBinaryGWMeasure_def (p β : ℝ) :
    markedBinaryGWMeasure p β =
      (gwTreeMeasure (binaryOffspringMeasure (1 - max 0 (min 1 p)) 0 (max 0 (min 1 p)))).prod
        (Measure.infinitePi (fun _ : List ℕ ↦
          bernoulliMeasure true false
            ⟨max 0 (min 1 β), le_max_left 0 _, max_le zero_le_one (min_le_left 1 β)⟩)) := by rfl

private lemma isProbabilityMeasure_clampedBinary (p : ℝ) :
    IsProbabilityMeasure (binaryOffspringMeasure (1 - max 0 (min 1 p)) 0 (max 0 (min 1 p))) :=
  isProbabilityMeasure_binaryOffspringMeasure
    (sub_nonneg.mpr (max_le zero_le_one (min_le_left 1 p))) le_rfl (le_max_left 0 _) (by ring)

/-- `ProbabilityTheory.markedBinaryGWMeasure` $p\;\beta$ is unconditionally a probability
measure. -/
instance instIsProbabilityMeasureMarkedBinaryGWMeasure (p β : ℝ) :
    IsProbabilityMeasure (markedBinaryGWMeasure p β) := by
  have := isProbabilityMeasure_clampedBinary p; rw [markedBinaryGWMeasure_def]; infer_instance

/-- Explicit product characterization of `ProbabilityTheory.markedBinaryGWMeasure` for
$p, \beta \in [0, 1]$. -/
theorem markedBinaryGWMeasure_of_mem_Icc {p β : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hβ : β ∈ Set.Icc 0 1) :
    markedBinaryGWMeasure p β =
      (gwTreeMeasure (binaryOffspringMeasure (1 - p) 0 p)).prod
        (Measure.infinitePi (fun _ : List ℕ ↦ bernoulliMeasure true false ⟨β, hβ⟩)) := by
  rw [markedBinaryGWMeasure_def,
    show max 0 (min 1 p) = p by rw [min_eq_right hp.2, max_eq_right hp.1]]
  congr 2; funext _; congr 1; ext; simp [min_eq_right hβ.2, max_eq_right hβ.1]

/-- Subtree shift invariance of `ProbabilityTheory.markedBinaryGWMeasure`. -/
theorem measurePreserving_markedUlamHarrisShift (p β : ℝ) (v : List ℕ) :
    MeasurePreserving (markedUlamHarrisShift v)
      (markedBinaryGWMeasure p β) (markedBinaryGWMeasure p β) := by
  have := isProbabilityMeasure_clampedBinary p
  rw [markedBinaryGWMeasure_def]
  exact (measurePreserving_ulamHarrisShift_gwTreeMeasure _ v).prod
    ⟨measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (v ++ u),
      Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h ↦ List.append_cancel_left h)⟩

private lemma infinitePi_bool_map_shift_pair (ν : Measure Bool) [IsProbabilityMeasure ν] :
    (Measure.infinitePi (fun _ : List ℕ ↦ ν)).map
        (fun m ↦ (fun u ↦ m (0 :: u), fun u ↦ m (1 :: u))) =
      (Measure.infinitePi (fun _ : List ℕ ↦ ν)).prod
        (Measure.infinitePi (fun _ : List ℕ ↦ ν)) := by
  let emb : Bool × List ℕ → List ℕ := fun p ↦ (bif p.1 then 1 else 0) :: p.2
  have hemb : Function.Injective emb := by
    rintro ⟨b₁, u₁⟩ ⟨b₂, u₂⟩ h
    cases b₁ <;> cases b₂
    · simp only [emb, Bool.cond_false, List.cons.injEq, true_and] at h
      exact Prod.ext rfl h
    · simp [emb] at h
    · simp [emb] at h
    · simp only [emb, Bool.cond_true, List.cons.injEq, true_and] at h
      exact Prod.ext rfl h
  let Q := Measure.infinitePi (fun _ : Bool ↦ Measure.infinitePi (fun _ : List ℕ ↦ ν))
  have hQ : Q.map (fun (g : Bool → List ℕ → Bool) (p : Bool × List ℕ) ↦ g p.1 p.2) =
      Measure.infinitePi (fun _ : Bool × List ℕ ↦ ν) := by
    have hind := iIndepFun_uncurry_infinitePi' (fun (_ : Bool) (_ : List ℕ) ↦ ν)
      (X := fun _ _ b ↦ b) (fun _ _ ↦ measurable_id)
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)).mp hind]
    congr 1; funext ⟨b, u⟩
    rw [show (fun g : Bool → List ℕ → Bool ↦ g b u) = (fun f : List ℕ → Bool ↦ f u) ∘
      (fun g : Bool → List ℕ → Bool ↦ g b) from rfl,
      ← Measure.map_map (measurable_pi_apply u) (measurable_pi_apply b),
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hproj : Measurable (fun f : Bool × List ℕ → Bool ↦
      (fun u ↦ f (false, u), fun u ↦ f (true, u))) :=
    (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (false, u)).prodMk
      (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (true, u))
  have hpre : Measurable (fun m : List ℕ → Bool ↦ fun p : Bool × List ℕ ↦ m (emb p)) :=
    measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (emb p)
  have hcur : Measurable (fun (g : Bool → List ℕ → Bool) (p : Bool × List ℕ) ↦ g p.1 p.2) :=
    measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  rw [show (fun m : List ℕ → Bool ↦ (fun u ↦ m (0 :: u), fun u ↦ m (1 :: u))) =
      (fun f ↦ (fun u ↦ f (false, u), fun u ↦ f (true, u))) ∘ fun m p ↦ m (emb p) from rfl,
    ← Measure.map_map hproj hpre, Measure.map_infinitePi_infinitePi_of_inj hemb, ← hQ,
    Measure.map_map hproj hcur]
  exact Measure.infinitePi_map_eval_prod Bool.false_ne_true

private lemma gwTreeMeasure_map_root_shift_pair (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (gwTreeMeasure μ).map
        (fun ω ↦ (ω [], (ulamHarrisShift [0] ω, ulamHarrisShift [1] ω))) =
      μ.prod ((gwTreeMeasure μ).prod (gwTreeMeasure μ)) := by
  have hm1 : Measurable (fun ω : List ℕ → ℕ ↦ (ω [], fun i : ℕ ↦ ulamHarrisShift [i] ω)) :=
    (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_ulamHarrisShift [i])
  have hm2 : Measurable (fun g : ℕ → List ℕ → ℕ ↦ (g 0, g 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  rw [show (fun ω : List ℕ → ℕ ↦ (ω [], (ulamHarrisShift [0] ω, ulamHarrisShift [1] ω))) =
      Prod.map id (fun g : ℕ → List ℕ → ℕ ↦ (g 0, g 1)) ∘
        fun ω ↦ (ω [], fun i : ℕ ↦ ulamHarrisShift [i] ω) from rfl,
    ← Measure.map_map (measurable_id.prodMap hm2) hm1, gwTreeMeasure_map_root_shift μ,
    ← Measure.map_prod_map μ _ measurable_id hm2, Measure.map_id,
    Measure.infinitePi_map_eval_prod (by decide : (0 : ℕ) ≠ 1)]

private lemma measurePreserving_prodProdProdComm {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving (fun z : (α × β) × (γ × δ) ↦ ((z.1.1, z.2.1), (z.1.2, z.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) :=
  ((measurePreserving_prodAssoc μa μc (μb.prod μd)).symm).comp <|
    ((MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μb μd)).comp <|
    ((MeasurePreserving.id μa).prod
      ((Measure.measurePreserving_swap (μ := μb) (ν := μc)).prod
        (MeasurePreserving.id μd))).comp <|
    ((MeasurePreserving.id μa).prod ((measurePreserving_prodAssoc μb μc μd).symm)).comp <|
    measurePreserving_prodAssoc μa μb (μc.prod μd)

/-- Root-shift disintegration of `ProbabilityTheory.markedBinaryGWMeasure`. -/
theorem markedBinaryGWMeasure_map_root_shift (p β : ℝ) :
    (markedBinaryGWMeasure p β).map
        (fun ωm ↦ (ωm.1 [], (markedUlamHarrisShift [0] ωm, markedUlamHarrisShift [1] ωm))) =
      (binaryOffspringMeasure (1 - max 0 (min 1 p)) 0 (max 0 (min 1 p))).prod
        ((markedBinaryGWMeasure p β).prod (markedBinaryGWMeasure p β)) := by
  have := isProbabilityMeasure_clampedBinary p
  set μ := binaryOffspringMeasure (1 - max 0 (min 1 p)) 0 (max 0 (min 1 p))
  set ν := bernoulliMeasure true false
    ⟨max 0 (min 1 β), le_max_left 0 _, max_le zero_le_one (min_le_left 1 β)⟩
  set B := Measure.infinitePi (fun _ : List ℕ ↦ ν)
  have hm1 : Measurable (fun ω : List ℕ → ℕ ↦
      (ω [], (ulamHarrisShift [0] ω, ulamHarrisShift [1] ω))) :=
    (measurable_pi_apply []).prodMk
      ((measurable_ulamHarrisShift [0]).prodMk (measurable_ulamHarrisShift [1]))
  have hm2 : Measurable (fun m : List ℕ → Bool ↦ (fun u ↦ m (0 :: u), fun u ↦ m (1 :: u))) :=
    (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (0 :: u)).prodMk
      (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (1 :: u))
  have hmp := ((MeasurePreserving.id μ).prod
    (measurePreserving_prodProdProdComm (gwTreeMeasure μ) (gwTreeMeasure μ) B B)).comp
    (measurePreserving_prodAssoc μ ((gwTreeMeasure μ).prod (gwTreeMeasure μ)) (B.prod B))
  rw [markedBinaryGWMeasure_def, ← hmp.map_eq, ← gwTreeMeasure_map_root_shift_pair μ,
    ← infinitePi_bool_map_shift_pair ν, Measure.map_prod_map _ _ hm1 hm2,
    Measure.map_map hmp.measurable (hm1.prodMap hm2)]; rfl

/-- Conditioned on $\omega([]) = 2$ (for $p \in (0, 1]$), the two shifted marked subtrees are
independent copies of `ProbabilityTheory.markedBinaryGWMeasure` $p\;\beta$. -/
theorem markedBinaryGWMeasure_cond_nil_eq_two_map_shift {p β : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ((markedBinaryGWMeasure p β)[|{ωm | ωm.1 [] = 2}]).map
        (fun ωm ↦ (markedUlamHarrisShift [0] ωm, markedUlamHarrisShift [1] ωm)) =
      (markedBinaryGWMeasure p β).prod (markedBinaryGWMeasure p β) := by
  have hp_clamp : max 0 (min 1 p) = p := by rw [min_eq_right hp1, max_eq_right hp0.le]
  let Φ := fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦
    (markedUlamHarrisShift [0] ωm, markedUlamHarrisShift [1] ωm)
  let Ψ := fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦ (ωm.1 [], Φ ωm)
  have hΦ : Measurable Φ :=
    (measurable_markedUlamHarrisShift [0]).prodMk (measurable_markedUlamHarrisShift [1])
  have hΨ : Measurable Ψ := ((measurable_pi_apply []).comp measurable_fst).prodMk hΦ
  have hs : MeasurableSet {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ωm.1 [] = 2} :=
    ((measurable_pi_apply []).comp measurable_fst) (measurableSet_singleton 2)
  have hinter : ∀ t : Set (((List ℕ → ℕ) × (List ℕ → Bool)) × ((List ℕ → ℕ) × (List ℕ → Bool))),
      MeasurableSet t →
      markedBinaryGWMeasure p β ({ωm | ωm.1 [] = 2} ∩ Φ ⁻¹' t) =
        ENNReal.ofReal p * ((markedBinaryGWMeasure p β).prod (markedBinaryGWMeasure p β)) t := by
    intro t ht
    rw [show {ωm | ωm.1 [] = 2} ∩ Φ ⁻¹' t = Ψ ⁻¹' ({2} ×ˢ t) by ext; simp [Ψ],
      ← Measure.map_apply hΨ ((measurableSet_singleton 2).prod ht),
      markedBinaryGWMeasure_map_root_shift, hp_clamp, Measure.prod_prod,
      binaryOffspringMeasure_apply]; simp
  have hmeas_two : markedBinaryGWMeasure p β {ωm | ωm.1 [] = 2} = ENNReal.ofReal p := by
    simpa using hinter univ MeasurableSet.univ
  ext t ht
  rw [Measure.map_apply hΦ ht, cond_apply hs, hmeas_two, hinter t ht, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top, one_mul]

end MarkedMeasures

/-! ### Marked leaf sets and uniform leaf-selection kernels -/

section MarkedLeavesAndKernels

/-- The marked leaf set $\mathcal{M}(\omega, m) = \{u \in \mathcal{L}(\omega) \mid m(u) =
\mathrm{true}\}$. -/
def markedLeafSet (ωm : (List ℕ → ℕ) × (List ℕ → Bool)) : Set (List ℕ) :=
  {u ∈ ulamHarrisLeafSet ωm.1 | ωm.2 u = true}

theorem markedLeafSet_def (ωm : (List ℕ → ℕ) × (List ℕ → Bool)) :
    markedLeafSet ωm = {u ∈ ulamHarrisLeafSet ωm.1 | ωm.2 u = true} := by rfl

@[simp, grind =]
theorem mem_markedLeafSet_iff {ωm : (List ℕ → ℕ) × (List ℕ → Bool)} {u : List ℕ} :
    u ∈ markedLeafSet ωm ↔ u ∈ ulamHarrisLeafSet ωm.1 ∧ ωm.2 u = true := by rfl

/-- Every marked leaf is a leaf of the underlying tree. -/
theorem markedLeafSet_subset_ulamHarrisLeafSet (ωm : (List ℕ → ℕ) × (List ℕ → Bool)) :
    markedLeafSet ωm ⊆ ulamHarrisLeafSet ωm.1 := fun _ h ↦ h.1

/-- Whenever $\mathcal{T}(\omega)$ is finite, $\mathcal{M}(\omega, m)$ is finite. -/
theorem finite_markedLeafSet {ωm : (List ℕ → ℕ) × (List ℕ → Bool)}
    (hfin : (ulamHarrisAliveSet ωm.1).Finite) :
    (markedLeafSet ωm).Finite :=
  (finite_ulamHarrisLeafSet hfin).subset (markedLeafSet_subset_ulamHarrisLeafSet ωm)

/-- Root characterization of `ProbabilityTheory.markedLeafSet` when $\omega([]) = 0$. -/
theorem markedLeafSet_of_nil_eq_zero {ωm : (List ℕ → ℕ) × (List ℕ → Bool)} (h0 : ωm.1 [] = 0) :
    markedLeafSet ωm = if ωm.2 [] = true then {[]} else ∅ := by
  ext u; rw [mem_markedLeafSet_iff, ulamHarrisLeafSet_of_nil_eq_zero h0, mem_singleton_iff]
  split_ifs with hm <;> cases u <;> simp [hm]

/-- Root-branch decomposition of `ProbabilityTheory.markedLeafSet` when $1 \le \omega([])$. -/
theorem markedLeafSet_of_one_le_nil {ωm : (List ℕ → ℕ) × (List ℕ → Bool)} (h1 : 1 ≤ ωm.1 []) :
    markedLeafSet ωm =
      ⋃ i < ωm.1 [], (List.cons i) '' markedLeafSet (markedUlamHarrisShift [i] ωm) := by
  ext u
  simp only [mem_markedLeafSet_iff, ulamHarrisLeafSet_of_one_le_nil h1, mem_iUnion, exists_prop,
    Set.mem_image, markedUlamHarrisShift_fst, markedUlamHarrisShift_snd_apply,
    List.singleton_append]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨i, hi, v, hv, rfl⟩, hm⟩; exact ⟨i, hi, v, ⟨hv, hm⟩, rfl⟩
  · rintro ⟨i, hi, v, ⟨hv, hm⟩, rfl⟩; exact ⟨⟨i, hi, v, hv, rfl⟩, hm⟩

private lemma measurableSet_mem_markedLeafSet (u : List ℕ) :
    MeasurableSet {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | u ∈ markedLeafSet ωm} := by
  have heq : {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | u ∈ markedLeafSet ωm} =
      Prod.fst ⁻¹' {ω | u ∈ ulamHarrisLeafSet ω} ∩
        Prod.snd ⁻¹' ((fun f : List ℕ → Bool ↦ f u) ⁻¹' {true}) := rfl
  rw [heq]
  exact (measurable_fst (measurableSet_mem_ulamHarrisLeafSet u)).inter
    (measurable_snd (measurable_pi_apply u (measurableSet_singleton true)))

/-- The marked leaf count $K(\omega, m) = |\mathcal{M}(\omega, m)|$. -/
def markedLeafCount (ωm : (List ℕ → ℕ) × (List ℕ → Bool)) : ℕ :=
  (markedLeafSet ωm).ncard

theorem markedLeafCount_def :
    markedLeafCount = fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦ (markedLeafSet ωm).ncard := by rfl

@[grind =]
theorem markedLeafCount_apply (ωm : (List ℕ → ℕ) × (List ℕ → Bool)) :
    markedLeafCount ωm = (markedLeafSet ωm).ncard := by rfl

/-- On any finite tree $\mathcal{T}(\omega)$, $K(\omega, m) \le |\mathcal{L}(\omega)|$. -/
theorem markedLeafCount_le_ulamHarrisLeafCount {ωm : (List ℕ → ℕ) × (List ℕ → Bool)}
    (hfin : (ulamHarrisAliveSet ωm.1).Finite) :
    markedLeafCount ωm ≤ ulamHarrisLeafCount ωm.1 :=
  Set.ncard_le_ncard (markedLeafSet_subset_ulamHarrisLeafSet ωm) (finite_ulamHarrisLeafSet hfin)

/-- Root-branch additivity of `ProbabilityTheory.markedLeafCount` on finite trees. -/
theorem markedLeafCount_eq_sum_markedUlamHarrisShift {ωm : (List ℕ → ℕ) × (List ℕ → Bool)}
    (hfin : (ulamHarrisAliveSet ωm.1).Finite) (h1 : 1 ≤ ωm.1 []) :
    markedLeafCount ωm =
      ∑ i ∈ Finset.range (ωm.1 []), markedLeafCount (markedUlamHarrisShift [i] ωm) := by
  rw [markedLeafCount_apply, markedLeafSet_of_one_le_nil h1,
    ncard_iUnion_lt_cons fun i hi ↦
      finite_markedLeafSet (finite_ulamHarrisAliveSet_shift hfin hi)]; rfl

/-- Measurability of `ProbabilityTheory.markedLeafCount`. -/
@[fun_prop]
theorem measurable_markedLeafCount : Measurable markedLeafCount :=
  measurable_ncard_of_countable measurableSet_mem_markedLeafSet

private lemma uniformOn_singleton_of_finite {s : Set (List ℕ)} (hs : s.Finite) (u : List ℕ) :
    uniformOn s {u} = s.indicator (fun _ ↦ ((s.ncard : ℝ≥0∞))⁻¹) u := by
  classical
  have h1 := uniformOn_apply_finset (s := hs.toFinset) (t := {u})
  rw [hs.coe_toFinset, Finset.coe_singleton] at h1
  rw [h1, ← Set.ncard_eq_toFinset_card s hs]
  by_cases hu : u ∈ s
  · rw [Set.indicator_of_mem hu, show hs.toFinset ∩ {u} = {u} by ext w; simp [hu],
      Finset.card_singleton, Nat.cast_one, one_div]
  · rw [Set.indicator_of_notMem hu,
      show hs.toFinset ∩ {u} = ∅ by
        ext w
        simp only [Finset.mem_inter, Finite.mem_toFinset, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro hw rfl
        exact hu hw,
      Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]

private lemma measurable_uniformIndicator {Ω : Type*} [MeasurableSpace Ω]
    {A : Set Ω} (hA : MeasurableSet A) {F : Ω → Set (List ℕ)}
    (hF : ∀ u : List ℕ, MeasurableSet {ω | u ∈ F ω}) (hfin : ∀ ω ∈ A, (F ω).Finite) :
    Measurable (fun ω : Ω ↦
      A.indicator (fun ω' ↦ uniformOn (F ω')) ω +
        Aᶜ.indicator (fun _ ↦ Measure.dirac []) ω) := by
  refine Measure.measurable_of_measurable_coe _ fun t _ ↦ ?_
  have heq : (fun ω : Ω ↦ (A.indicator (fun ω' ↦ uniformOn (F ω')) ω +
        Aᶜ.indicator (fun _ ↦ Measure.dirac []) ω : Measure (List ℕ)) t) =
      fun ω : Ω ↦ ∑' u : List ℕ, t.indicator (fun u ↦
        (A ∩ {ω' | u ∈ F ω'}).indicator (fun ω' ↦ (((F ω').ncard : ℝ≥0∞))⁻¹) ω +
          Aᶜ.indicator (fun _ ↦ ({[]} : Set (List ℕ)).indicator 1 u) ω) u := by
    funext ω; rw [measure_countable_eq_tsum]; refine tsum_congr fun u ↦ ?_
    by_cases hut : u ∈ t
    · rw [Set.indicator_of_mem hut, Set.indicator_of_mem hut, add_apply]
      by_cases hωA : ω ∈ A
      · rw [Set.indicator_of_mem hωA, Set.indicator_of_notMem (notMem_compl_iff.mpr hωA),
          zero_apply, add_zero, uniformOn_singleton_of_finite (hfin ω hωA) u,
          Set.indicator_of_notMem (notMem_compl_iff.mpr hωA), add_zero]
        by_cases huF : u ∈ F ω <;> simp [hωA, huF]
      · have hmc : ω ∈ Aᶜ := hωA
        have hnot : ω ∉ A ∩ {ω' | u ∈ F ω'} := fun h ↦ hωA h.1
        rw [Set.indicator_of_notMem hωA, Set.indicator_of_mem hmc, zero_apply, zero_add,
          Set.indicator_of_notMem hnot, Set.indicator_of_mem hmc, zero_add]
        by_cases hu0 : u = [] <;> simp [Measure.dirac_apply' _ .of_discrete, hu0]
    · simp [hut]
  rw [heq]
  refine Measurable.tsum fun u ↦ ?_
  by_cases hut : u ∈ t
  · simp only [Set.indicator_of_mem hut]
    have hm_inv : Measurable (fun ω : Ω ↦ (((F ω).ncard : ℝ≥0∞))⁻¹) :=
      (measurable_of_countable (fun n : ℕ ↦ ((n : ℝ≥0∞))⁻¹)).comp
        (measurable_ncard_of_countable hF)
    exact (hm_inv.indicator (hA.inter (hF u))).add (measurable_const.indicator hA.compl)
  · simp only [Set.indicator_of_notMem hut]; exact measurable_const

/-- Uniform leaf selection Markov kernel on marked configurations, assigning
`ProbabilityTheory.uniformOn` $(\mathcal{L}(\omega))$ when $\mathcal{T}(\omega)$ is finite and
$\delta_{[]}$ otherwise. -/
def ulamHarrisLeafKernel :
    Kernel ((List ℕ → ℕ) × (List ℕ → Bool)) (List ℕ) where
  toFun ωm :=
    {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) | (ulamHarrisAliveSet ωm'.1).Finite}.indicator
        (fun ωm' ↦ uniformOn (ulamHarrisLeafSet ωm'.1)) ωm +
      {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) | (ulamHarrisAliveSet ωm'.1).Finite}ᶜ.indicator
        (fun _ ↦ Measure.dirac []) ωm
  measurable' := measurable_uniformIndicator
    (measurable_fst measurableSet_finite_ulamHarrisAliveSet)
    (fun u ↦ measurable_fst (measurableSet_mem_ulamHarrisLeafSet u))
    (fun _ hfin ↦ finite_ulamHarrisLeafSet hfin)

theorem ulamHarrisLeafKernel_apply (ωm : (List ℕ → ℕ) × (List ℕ → Bool)) :
    ulamHarrisLeafKernel ωm =
      {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) | (ulamHarrisAliveSet ωm'.1).Finite}.indicator
          (fun ωm' ↦ uniformOn (ulamHarrisLeafSet ωm'.1)) ωm +
        {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) | (ulamHarrisAliveSet ωm'.1).Finite}ᶜ.indicator
          (fun _ ↦ Measure.dirac []) ωm := by rfl

/-- `ProbabilityTheory.ulamHarrisLeafKernel` is a Markov kernel. -/
instance instIsMarkovKernelUlamHarrisLeafKernel : IsMarkovKernel ulamHarrisLeafKernel where
  isProbabilityMeasure ωm := by
    rw [ulamHarrisLeafKernel_apply]
    by_cases hfin : (ulamHarrisAliveSet ωm.1).Finite
    · have hm : ωm ∈ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) | (ulamHarrisAliveSet ωm'.1).Finite} :=
        hfin
      rw [Set.indicator_of_mem hm, Set.indicator_of_notMem (notMem_compl_iff.mpr hm), add_zero]
      exact isProbabilityMeasure_uniformOn (finite_ulamHarrisLeafSet hfin)
        (nonempty_ulamHarrisLeafSet hfin)
    · have hm : ωm ∉ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) | (ulamHarrisAliveSet ωm'.1).Finite} :=
        hfin
      have hmc : ωm ∈ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
          (ulamHarrisAliveSet ωm'.1).Finite}ᶜ := hm
      rw [Set.indicator_of_notMem hm, Set.indicator_of_mem hmc, zero_add]
      infer_instance

/-- Uniform marked-leaf selection Markov kernel on marked configurations, assigning
`ProbabilityTheory.uniformOn` $(\mathcal{M}(\omega, m))$ when $\mathcal{T}(\omega)$ is finite and
$\mathcal{M}(\omega, m)$ is nonempty, and $\delta_{[]}$ otherwise. -/
def markedLeafKernel :
    Kernel ((List ℕ → ℕ) × (List ℕ → Bool)) (List ℕ) where
  toFun ωm :=
    {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
        (ulamHarrisAliveSet ωm'.1).Finite ∧ (markedLeafSet ωm').Nonempty}.indicator
        (fun ωm' ↦ uniformOn (markedLeafSet ωm')) ωm +
      {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
        (ulamHarrisAliveSet ωm'.1).Finite ∧ (markedLeafSet ωm').Nonempty}ᶜ.indicator
        (fun _ ↦ Measure.dirac []) ωm
  measurable' := by
    have hne : MeasurableSet
        {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | (markedLeafSet ωm).Nonempty} := by
      rw [show {ωm | (markedLeafSet ωm).Nonempty} = ⋃ u : List ℕ, {ωm | u ∈ markedLeafSet ωm} by
        ext; simp [Set.Nonempty]]
      exact MeasurableSet.iUnion measurableSet_mem_markedLeafSet
    exact measurable_uniformIndicator
      ((measurable_fst measurableSet_finite_ulamHarrisAliveSet).inter hne)
      measurableSet_mem_markedLeafSet (fun _ h ↦ finite_markedLeafSet h.1)

theorem markedLeafKernel_apply (ωm : (List ℕ → ℕ) × (List ℕ → Bool)) :
    markedLeafKernel ωm =
      {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
          (ulamHarrisAliveSet ωm'.1).Finite ∧ (markedLeafSet ωm').Nonempty}.indicator
          (fun ωm' ↦ uniformOn (markedLeafSet ωm')) ωm +
        {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
          (ulamHarrisAliveSet ωm'.1).Finite ∧ (markedLeafSet ωm').Nonempty}ᶜ.indicator
          (fun _ ↦ Measure.dirac []) ωm := by rfl

/-- `ProbabilityTheory.markedLeafKernel` is a Markov kernel. -/
instance instIsMarkovKernelMarkedLeafKernel : IsMarkovKernel markedLeafKernel where
  isProbabilityMeasure ωm := by
    rw [markedLeafKernel_apply]
    by_cases h : (ulamHarrisAliveSet ωm.1).Finite ∧ (markedLeafSet ωm).Nonempty
    · have hm : ωm ∈ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
          (ulamHarrisAliveSet ωm'.1).Finite ∧ (markedLeafSet ωm').Nonempty} := h
      rw [Set.indicator_of_mem hm, Set.indicator_of_notMem (notMem_compl_iff.mpr hm), add_zero]
      exact isProbabilityMeasure_uniformOn (finite_markedLeafSet h.1) h.2
    · have hm : ωm ∉ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
          (ulamHarrisAliveSet ωm'.1).Finite ∧ (markedLeafSet ωm').Nonempty} := h
      have hmc : ωm ∈ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
          (ulamHarrisAliveSet ωm'.1).Finite ∧ (markedLeafSet ωm').Nonempty}ᶜ := hm
      rw [Set.indicator_of_notMem hm, Set.indicator_of_mem hmc, zero_add]
      infer_instance

/-- Joint probability measure on marked configurations and a uniformly chosen leaf $L \in
\mathcal{L}(\omega)$. -/
def markedBinaryGWLeafMeasure (p β : ℝ) :
    Measure (((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ) :=
  (markedBinaryGWMeasure p β).compProd ulamHarrisLeafKernel

theorem markedBinaryGWLeafMeasure_def (p β : ℝ) :
    markedBinaryGWLeafMeasure p β =
      (markedBinaryGWMeasure p β).compProd ulamHarrisLeafKernel := by rfl

/-- `ProbabilityTheory.markedBinaryGWLeafMeasure` $p\;\beta$ is unconditionally a probability
measure. -/
instance instIsProbabilityMeasureMarkedBinaryGWLeafMeasure (p β : ℝ) :
    IsProbabilityMeasure (markedBinaryGWLeafMeasure p β) := by
  rw [markedBinaryGWLeafMeasure_def]; infer_instance

/-- First-coordinate projection preserves `ProbabilityTheory.markedBinaryGWLeafMeasure`. -/
theorem measurePreserving_fst_markedBinaryGWLeafMeasure (p β : ℝ) :
    MeasurePreserving Prod.fst
      (markedBinaryGWLeafMeasure p β) (markedBinaryGWMeasure p β) :=
  ⟨measurable_fst, by rw [markedBinaryGWLeafMeasure_def]; exact Measure.fst_compProd _ _⟩

/-- Explicit fiber evaluation of `ProbabilityTheory.markedBinaryGWLeafMeasure` on
$\{x \mid P(x.1) \wedge x.2 = u\}$. -/
theorem markedBinaryGWLeafMeasure_apply_fiber (p β : ℝ)
    {P : (List ℕ → ℕ) × (List ℕ → Bool) → Prop}
    (hP : MeasurableSet {ωm | P ωm}) (u : List ℕ) :
    markedBinaryGWLeafMeasure p β {x | P x.1 ∧ x.2 = u} =
      ∫⁻ ωm in {ωm | P ωm},
        ({ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
            (ulamHarrisAliveSet ωm'.1).Finite ∧ u ∈ ulamHarrisLeafSet ωm'.1}.indicator
            (fun ωm' ↦ ((ulamHarrisLeafCount ωm'.1 : ℝ≥0∞))⁻¹) ωm +
          {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
            ¬ (ulamHarrisAliveSet ωm'.1).Finite ∧ u = []}.indicator 1 ωm)
        ∂markedBinaryGWMeasure p β := by
  rw [show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ | P x.1 ∧ x.2 = u} =
      {ωm | P ωm} ×ˢ ({u} : Set (List ℕ)) by ext ⟨_, _⟩; simp,
    markedBinaryGWLeafMeasure_def, Measure.compProd_apply_prod hP .of_discrete]
  refine setLIntegral_congr_fun hP fun ωm _ ↦ ?_
  rw [ulamHarrisLeafKernel_apply, add_apply]
  by_cases hfin : (ulamHarrisAliveSet ωm.1).Finite
  · have hm : ωm ∈ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) | (ulamHarrisAliveSet ωm'.1).Finite} :=
      hfin
    have hnot2 : ωm ∉ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
        ¬ (ulamHarrisAliveSet ωm'.1).Finite ∧ u = []} := fun hx ↦ hx.1 hfin
    rw [Set.indicator_of_mem hm, Set.indicator_of_notMem (notMem_compl_iff.mpr hm),
      zero_apply, add_zero, uniformOn_singleton_of_finite (finite_ulamHarrisLeafSet hfin) u,
      Set.indicator_of_notMem hnot2, add_zero]
    by_cases hu : u ∈ ulamHarrisLeafSet ωm.1
    · have hm1 : ωm ∈ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
          (ulamHarrisAliveSet ωm'.1).Finite ∧ u ∈ ulamHarrisLeafSet ωm'.1} := ⟨hfin, hu⟩
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hm1, ulamHarrisLeafCount_apply]
    · have hm1 : ωm ∉ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
          (ulamHarrisAliveSet ωm'.1).Finite ∧ u ∈ ulamHarrisLeafSet ωm'.1} := fun hx ↦ hu hx.2
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hm1]
  · have hm : ωm ∉ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) | (ulamHarrisAliveSet ωm'.1).Finite} :=
      hfin
    have hmc : ωm ∈ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
        (ulamHarrisAliveSet ωm'.1).Finite}ᶜ := hm
    have hnot1 : ωm ∉ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
        (ulamHarrisAliveSet ωm'.1).Finite ∧ u ∈ ulamHarrisLeafSet ωm'.1} := fun hx ↦ hfin hx.1
    rw [Set.indicator_of_notMem hm, Set.indicator_of_mem hmc, zero_apply, zero_add,
      Set.indicator_of_notMem hnot1, zero_add, Measure.dirac_apply' _ .of_discrete]
    by_cases hu : u = []
    · have hm2 : ωm ∈ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
          ¬ (ulamHarrisAliveSet ωm'.1).Finite ∧ u = []} := ⟨hfin, hu⟩
      rw [Set.indicator_of_mem hm2, hu]; simp
    · have hm2 : ωm ∉ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
          ¬ (ulamHarrisAliveSet ωm'.1).Finite ∧ u = []} := fun hx ↦ hu hx.2
      rw [Set.indicator_of_notMem hm2]; simp [hu]

/-- Joint probability measure on marked configurations and a uniformly chosen marked leaf $L_\ast
\in \mathcal{M}(\omega, m)$ (defaulting to $[]$ off $\{K \ge 1\}$). -/
def markedBinaryGWMarkedLeafMeasure (p β : ℝ) :
    Measure (((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ) :=
  (markedBinaryGWMeasure p β).compProd markedLeafKernel

theorem markedBinaryGWMarkedLeafMeasure_def (p β : ℝ) :
    markedBinaryGWMarkedLeafMeasure p β =
      (markedBinaryGWMeasure p β).compProd markedLeafKernel := by rfl

/-- `ProbabilityTheory.markedBinaryGWMarkedLeafMeasure` $p\;\beta$ is unconditionally a
probability measure. -/
instance instIsProbabilityMeasureMarkedBinaryGWMarkedLeafMeasure (p β : ℝ) :
    IsProbabilityMeasure (markedBinaryGWMarkedLeafMeasure p β) := by
  rw [markedBinaryGWMarkedLeafMeasure_def]; infer_instance

/-- First-coordinate projection preserves `ProbabilityTheory.markedBinaryGWMarkedLeafMeasure`. -/
theorem measurePreserving_fst_markedBinaryGWMarkedLeafMeasure (p β : ℝ) :
    MeasurePreserving Prod.fst
      (markedBinaryGWMarkedLeafMeasure p β) (markedBinaryGWMeasure p β) :=
  ⟨measurable_fst, by rw [markedBinaryGWMarkedLeafMeasure_def]; exact Measure.fst_compProd _ _⟩

/-- Explicit fiber evaluation of `ProbabilityTheory.markedBinaryGWMarkedLeafMeasure` on
$\{x \mid P(x.1) \wedge x.2 = u\}$. -/
theorem markedBinaryGWMarkedLeafMeasure_apply_fiber (p β : ℝ)
    {P : (List ℕ → ℕ) × (List ℕ → Bool) → Prop}
    (hP : MeasurableSet {ωm | P ωm}) (u : List ℕ) :
    markedBinaryGWMarkedLeafMeasure p β {x | P x.1 ∧ x.2 = u} =
      ∫⁻ ωm in {ωm | P ωm},
        ({ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
            (ulamHarrisAliveSet ωm'.1).Finite ∧ (markedLeafSet ωm').Nonempty ∧
              u ∈ markedLeafSet ωm'}.indicator
            (fun ωm' ↦ ((markedLeafCount ωm' : ℝ≥0∞))⁻¹) ωm +
          {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
            ¬ ((ulamHarrisAliveSet ωm'.1).Finite ∧ (markedLeafSet ωm').Nonempty) ∧
              u = []}.indicator 1 ωm)
        ∂markedBinaryGWMeasure p β := by
  rw [show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ | P x.1 ∧ x.2 = u} =
      {ωm | P ωm} ×ˢ ({u} : Set (List ℕ)) by ext ⟨_, _⟩; simp,
    markedBinaryGWMarkedLeafMeasure_def, Measure.compProd_apply_prod hP .of_discrete]
  refine setLIntegral_congr_fun hP fun ωm _ ↦ ?_
  rw [markedLeafKernel_apply, add_apply]
  by_cases h : (ulamHarrisAliveSet ωm.1).Finite ∧ (markedLeafSet ωm).Nonempty
  · have hm : ωm ∈ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
        (ulamHarrisAliveSet ωm'.1).Finite ∧ (markedLeafSet ωm').Nonempty} := h
    have hnot2 : ωm ∉ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
        ¬ ((ulamHarrisAliveSet ωm'.1).Finite ∧ (markedLeafSet ωm').Nonempty) ∧ u = []} :=
      fun hx ↦ hx.1 h
    rw [Set.indicator_of_mem hm, Set.indicator_of_notMem (notMem_compl_iff.mpr hm),
      zero_apply, add_zero, uniformOn_singleton_of_finite (finite_markedLeafSet h.1) u,
      Set.indicator_of_notMem hnot2, add_zero]
    by_cases hu : u ∈ markedLeafSet ωm
    · have hm1 : ωm ∈ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
          (ulamHarrisAliveSet ωm'.1).Finite ∧ (markedLeafSet ωm').Nonempty ∧
            u ∈ markedLeafSet ωm'} := ⟨h.1, h.2, hu⟩
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hm1, markedLeafCount_apply]
    · have hm1 : ωm ∉ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
          (ulamHarrisAliveSet ωm'.1).Finite ∧ (markedLeafSet ωm').Nonempty ∧
            u ∈ markedLeafSet ωm'} := fun hx ↦ hu hx.2.2
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hm1]
  · have hm : ωm ∉ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
        (ulamHarrisAliveSet ωm'.1).Finite ∧ (markedLeafSet ωm').Nonempty} := h
    have hmc : ωm ∈ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
        (ulamHarrisAliveSet ωm'.1).Finite ∧ (markedLeafSet ωm').Nonempty}ᶜ := hm
    have hnot : ωm ∉ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
        (ulamHarrisAliveSet ωm'.1).Finite ∧ (markedLeafSet ωm').Nonempty ∧
          u ∈ markedLeafSet ωm'} := fun hx ↦ h ⟨hx.1, hx.2.1⟩
    rw [Set.indicator_of_notMem hm, Set.indicator_of_mem hmc, zero_apply, zero_add,
      Set.indicator_of_notMem hnot, zero_add, Measure.dirac_apply' _ .of_discrete]
    by_cases hu : u = []
    · have hm2 : ωm ∈ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
          ¬ ((ulamHarrisAliveSet ωm'.1).Finite ∧ (markedLeafSet ωm').Nonempty) ∧ u = []} :=
        ⟨h, hu⟩
      rw [Set.indicator_of_mem hm2, hu]; simp
    · have hm2 : ωm ∉ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
          ¬ ((ulamHarrisAliveSet ωm'.1).Finite ∧ (markedLeafSet ωm').Nonempty) ∧ u = []} :=
        fun hx ↦ hu hx.2
      rw [Set.indicator_of_notMem hm2]; simp [hu]

end MarkedLeavesAndKernels

/-! ### Conjugate binary generating-function parameters -/

section BinaryGeneratingFunctionParams

/-- The conjugate binary branching parameter
$\tilde{p}(y) = \frac{1 - \sqrt{1 - 4 p (1 - p) y}}{2}$. -/
def conjBinaryProb (p y : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 4 * p * (1 - p) * y)) / 2

theorem conjBinaryProb_def (p y : ℝ) :
    conjBinaryProb p y = (1 - Real.sqrt (1 - 4 * p * (1 - p) * y)) / 2 := by rfl

@[simp, grind =]
theorem conjBinaryProb_zero (p : ℝ) : conjBinaryProb p 0 = 0 := by simp [conjBinaryProb_def]

/-- At $y = 1$ with $p \le 1 / 2$, `ProbabilityTheory.conjBinaryProb` $p\;1 = p$. -/
@[grind =]
theorem conjBinaryProb_one {p : ℝ} (hp : p ≤ 1 / 2) : conjBinaryProb p 1 = p := by
  rw [conjBinaryProb_def, mul_one, show 1 - 4 * p * (1 - p) = (1 - 2 * p) ^ 2 by ring,
    Real.sqrt_sq (by linarith)]; ring

private lemma disc_eq_sum_sq (p y : ℝ) :
    1 - 4 * p * (1 - p) * y = (1 - y) + y * (1 - 2 * p) ^ 2 := by ring

private lemma disc_nonneg {y : ℝ} (p : ℝ) (hy : y ∈ Set.Icc 0 1) :
    0 ≤ 1 - 4 * p * (1 - p) * y := by
  rw [disc_eq_sum_sq]
  linarith [sub_nonneg.mpr hy.2, mul_nonneg hy.1 (sq_nonneg (1 - 2 * p))]

private lemma disc_pos {p y : ℝ} (hp : p < 1 / 2) (hy : y ∈ Set.Icc 0 1) :
    0 < 1 - 4 * p * (1 - p) * y := by
  rw [disc_eq_sum_sq]
  rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
  · norm_num
  · linarith [hy.2, mul_pos hy_pos (sq_pos_of_pos (show 0 < 1 - 2 * p by linarith))]

/-- For $p \in [0, 1/2]$ and $y \in [0, 1]$, $\tilde{p}(y) \in [0, p]$. -/
theorem conjBinaryProb_mem_Icc {p y : ℝ} (hp : p ∈ Set.Icc 0 (1 / 2)) (hy : y ∈ Set.Icc 0 1) :
    conjBinaryProb p y ∈ Set.Icc 0 p := by
  rw [conjBinaryProb_def]
  have hp1 : 0 ≤ 1 - p := by linarith [hp.2]
  have hle1 : 1 - 4 * p * (1 - p) * y ≤ 1 := by
    linarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hp.1) hp1) hy.1]
  have hge_sq : (1 - 2 * p) ^ 2 ≤ 1 - 4 * p * (1 - p) * y := by
    have hnn := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hp.1) hp1)
      (sub_nonneg.mpr hy.2)
    linarith [show (1 - 4 * p * (1 - p) * y) - (1 - 2 * p) ^ 2 =
      4 * p * (1 - p) * (1 - y) by ring]
  have hsqrt_le : Real.sqrt (1 - 4 * p * (1 - p) * y) ≤ 1 := by simpa using Real.sqrt_le_sqrt hle1
  have hsqrt_ge : 1 - 2 * p ≤ Real.sqrt (1 - 4 * p * (1 - p) * y) := by
    simpa [Real.sqrt_sq (by linarith [hp.2] : 0 ≤ 1 - 2 * p)] using Real.sqrt_le_sqrt hge_sq
  exact ⟨by linarith, by linarith⟩

/-- For $p \in (0, 1/2)$ and $y < 1$, $\tilde{p}(y) < p$. -/
theorem conjBinaryProb_lt_self {p y : ℝ} (hp : p ∈ Set.Ioo 0 (1 / 2)) (hy1 : y < 1) :
    conjBinaryProb p y < p := by
  rw [conjBinaryProb_def]
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have hgt_sq : (1 - 2 * p) ^ 2 < 1 - 4 * p * (1 - p) * y := by
    have hpos := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hp.1) hp1)
      (sub_pos.mpr hy1)
    linarith [show (1 - 4 * p * (1 - p) * y) - (1 - 2 * p) ^ 2 =
      4 * p * (1 - p) * (1 - y) by ring]
  have hsqrt_gt : 1 - 2 * p < Real.sqrt (1 - 4 * p * (1 - p) * y) := by
    simpa [Real.sqrt_sq (by linarith [hp.2] : 0 ≤ 1 - 2 * p)] using
      Real.sqrt_lt_sqrt (sq_nonneg _) hgt_sq
  linarith

/-- Quadratic fixed-point identity $\tilde{p}(y)(1 - \tilde{p}(y)) = p(1 - p)y$ for
$y \in [0, 1]$. -/
theorem conjBinaryProb_mul_one_sub (p : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    conjBinaryProb p y * (1 - conjBinaryProb p y) = p * (1 - p) * y := by
  rw [conjBinaryProb_def]
  linear_combination -(Real.sq_sqrt (disc_nonneg p hy)) / 4

/-- The marked leaf-generation geometric parameter
$x_{p, \beta} = \sqrt{1 - 4 p (1 - p) (1 - \beta)}$. -/
def markedGenParam (p β : ℝ) : ℝ :=
  Real.sqrt (1 - 4 * p * (1 - p) * (1 - β))

theorem markedGenParam_def (p β : ℝ) :
    markedGenParam p β = Real.sqrt (1 - 4 * p * (1 - p) * (1 - β)) := by rfl

/-- Exact algebraic relation $x_{p, \beta} = 1 - 2\,\tilde{p}(1 - \beta)$. -/
theorem markedGenParam_eq_one_sub_two_mul_conjBinaryProb (p β : ℝ) :
    markedGenParam p β = 1 - 2 * conjBinaryProb p (1 - β) := by
  rw [markedGenParam_def, conjBinaryProb_def]; ring

/-- For $p \in (0, 1/2)$ and $\beta \in (0, 1)$, $x_{p, \beta} \in (0, 1)$. -/
theorem markedGenParam_mem_Ioo {p β : ℝ} (hp : p ∈ Set.Ioo 0 (1 / 2))
    (hβ : β ∈ Set.Ioo 0 1) :
    markedGenParam p β ∈ Set.Ioo 0 1 := by
  rw [markedGenParam_def]
  have hy : 1 - β ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  have hpos := disc_pos hp.2 hy
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have hlt1 : 1 - 4 * p * (1 - p) * (1 - β) < 1 := by
    linarith [mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hp.1) hp1) (sub_pos.mpr hβ.2)]
  exact ⟨Real.sqrt_pos.mpr hpos, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hlt1)⟩

end BinaryGeneratingFunctionParams

end ProbabilityTheory
