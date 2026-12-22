module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Topology.Instances.Discrete

/-!
# Borel Kernel Removal Lemma on Hierarchical Cantor Towers

This module proves the infinitary Borel kernel removal lemma on finite hierarchical towers of
Markov kernels valued in the Cantor space `ℕ → Bool`, which serves as the measure-theoretic core
of the partite hypergraph simplex removal lemma and `Matrix.abelian_linear_removal`.

## Main definitions

* `ProbabilityTheory.piKernel`: finite product of Markov kernels into `ι → (ℕ → Bool)`.
* `ProbabilityTheory.SubIdx`, `ProbabilityTheory.SubIdxOf`, `ProbabilityTheory.LevelIdx`,
  `ProbabilityTheory.StrictSub`: index types for a hierarchical `d`-level Cantor tower on `Fin m`.
* `ProbabilityTheory.towerMeasure`: inductively constructed probability measure on a `d`-level
  hierarchical Markov-kernel tower.

## Main results

* `ProbabilityTheory.measure_cantor_density_bad_eq_zero`: dyadic cylinder Lebesgue density lemma
  for arbitrary finite Borel measures on `ι → (ℕ → Bool)`.
* `ProbabilityTheory.borel_kernel_removal`: if a finite family of measurable subsets depending on
  coordinate cones `T ⊆ e` (`e ∈ K`) has zero intersection measure in a `d`-level Markov-kernel
  tower, then removing a tower-null measurable subset from each cone leaves an empty intersection.
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Dyadic cylinders and Lebesgue density on finite products of Cantor spaces -/

/-- The `n`-bit prefix of a point in `ι → (ℕ → Bool)`. -/
def cantorPrefix {ι : Type*} (n : ℕ) (x : ι → (ℕ → Bool)) : ι → Fin n → Bool :=
  fun i k ↦ x i k.val

/-- The dyadic cylinder of level `n` determined by prefix `b : ι → Fin n → Bool`. -/
def cantorCyl {ι : Type*} (n : ℕ) (b : ι → Fin n → Bool) : Set (ι → (ℕ → Bool)) :=
  {x | cantorPrefix n x = b}

lemma mem_cantorCyl_iff {ι : Type*} {n : ℕ} {b : ι → Fin n → Bool} {x : ι → (ℕ → Bool)} :
    x ∈ cantorCyl n b ↔ ∀ i (k : Fin n), x i k.val = b i k := by
  simp [cantorCyl, cantorPrefix, funext_iff]

lemma mem_cantorCyl_prefix {ι : Type*} (n : ℕ) (x : ι → (ℕ → Bool)) :
    x ∈ cantorCyl n (cantorPrefix n x) := rfl

lemma cantorCyl_eq_pi {ι : Type*} (n : ℕ) (b : ι → Fin n → Bool) :
    cantorCyl n b = Set.univ.pi (fun i ↦ Set.pi (Set.Iio n) (fun k ↦
      if hk : k < n then {b i ⟨k, hk⟩} else Set.univ)) := by
  ext x
  simp only [mem_cantorCyl_iff, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Iio]
  constructor
  · intro h i k hk
    simpa [hk] using h i ⟨k, hk⟩
  · intro h i ⟨k, hk⟩
    simpa [hk] using h i k hk

lemma isOpen_cantorCyl {ι : Type*} [Finite ι] (n : ℕ) (b : ι → Fin n → Bool) :
    IsOpen (cantorCyl n b) := by
  have heq : cantorCyl n b =
      ⋂ (i : ι) (k : Fin n), {x : ι → (ℕ → Bool) | x i k.val = b i k} := by
    ext x
    simp [mem_cantorCyl_iff]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun k ↦ ?_
  have hcont : Continuous (fun x : ι → (ℕ → Bool) ↦ x i k.val) :=
    (continuous_apply k.val).comp (continuous_apply i)
  exact isOpen_discrete {b i k} |>.preimage hcont

lemma measurableSet_cantorCyl {ι : Type*} [Finite ι] (n : ℕ) (b : ι → Fin n → Bool) :
    MeasurableSet (cantorCyl n b) :=
  (isOpen_cantorCyl n b).measurableSet

lemma cantorCyl_subset_of_le {ι : Type*} {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂)
    {b₁ : ι → Fin n₁ → Bool} {b₂ : ι → Fin n₂ → Bool}
    (hne : (cantorCyl n₁ b₁ ∩ cantorCyl n₂ b₂).Nonempty) :
    cantorCyl n₂ b₂ ⊆ cantorCyl n₁ b₁ := by
  rcases hne with ⟨x, hx₁, hx₂⟩
  intro y hy
  rw [mem_cantorCyl_iff] at hx₁ hx₂ hy ⊢
  intro i k
  have hk₂ : k.val < n₂ := lt_of_lt_of_le k.isLt hle
  calc
    y i k.val = b₂ i ⟨k.val, hk₂⟩ := hy i ⟨k.val, hk₂⟩
    _ = x i k.val := (hx₂ i ⟨k.val, hk₂⟩).symm
    _ = b₁ i k := hx₁ i k

lemma exists_cantorCyl_subset_of_isOpen {ι : Type*} {U : Set (ι → (ℕ → Bool))}
    (hU : IsOpen U) {x : ι → (ℕ → Bool)} (hx : x ∈ U) :
    ∃ N : ℕ, ∀ n ≥ N, cantorCyl n (cantorPrefix n x) ⊆ U := by
  rw [isOpen_pi_iff] at hU
  obtain ⟨I, u, hu_mem, hu_sub⟩ := hU x hx
  have hcoord : ∀ i ∈ I, ∃ N : ℕ, ∀ n ≥ N,
      {f : ℕ → Bool | ∀ k : Fin n, f k.val = x i k.val} ⊆ u i := by
    intro i hi
    have hu_open : IsOpen (u i) := (hu_mem i hi).1
    rw [isOpen_pi_iff] at hu_open
    obtain ⟨J, v, hv_mem, hv_sub⟩ := hu_open (x i) (hu_mem i hi).2
    refine ⟨J.sup id + 1, fun n hn f hf ↦ hv_sub fun k hk ↦ ?_⟩
    have hkn : k < n := lt_of_le_of_lt (Finset.le_sup (f := id) hk) hn
    have hfk : f k = x i k := hf ⟨k, hkn⟩
    rw [hfk]
    exact (hv_mem k hk).2
  choose N_fn hN_fn using hcoord
  refine ⟨I.attach.sup (fun i ↦ N_fn i.val i.property), fun n hn y hy ↦ hu_sub fun i hi ↦ ?_⟩
  have hni : N_fn i hi ≤ n :=
    (Finset.le_sup (f := fun j : {i // i ∈ I} ↦ N_fn j.val j.property)
      (Finset.mem_attach I ⟨i, hi⟩)).trans hn
  refine hN_fn i hi n hni fun k ↦ ?_
  exact (mem_cantorCyl_iff.mp hy) i k

/-- Dyadic Lebesgue density null-set lemma on `ι → (ℕ → Bool)`: for any finite Borel measure `μ`,
any measurable set `A`, and any finite constant `K : ℝ≥0∞`, the set of points `x ∈ A` with
infinitely many dyadic cylinders `C` satisfying `μ C ≤ K * μ (Aᶜ ∩ C)` has `μ`-measure zero. -/
theorem measure_cantor_density_bad_eq_zero {ι : Type*} [Finite ι]
    (μ : Measure (ι → (ℕ → Bool))) [IsFiniteMeasure μ]
    {A : Set (ι → (ℕ → Bool))} (hA : MeasurableSet A) {K : ℝ≥0∞} (hK : K ≠ ⊤) :
    μ {x ∈ A | ∀ N : ℕ, ∃ n ≥ N,
        μ (cantorCyl n (cantorPrefix n x)) ≤
          K * μ (Aᶜ ∩ cantorCyl n (cantorPrefix n x))} = 0 := by
  classical
  cases nonempty_fintype ι
  set S : Set (ι → (ℕ → Bool)) :=
    {x ∈ A | ∀ N : ℕ, ∃ n ≥ N,
      μ (cantorCyl n (cantorPrefix n x)) ≤
        K * μ (Aᶜ ∩ cantorCyl n (cantorPrefix n x))}
  have hSA : S ⊆ A := fun _ hx ↦ hx.1
  have hS_le : ∀ ε : ℝ≥0∞, 0 < ε → μ S ≤ K * ε := by
    intro ε hε
    obtain ⟨U, hSU, hUopen, hμU⟩ := Set.exists_isOpen_lt_add S (measure_ne_top μ S) hε.ne'
    let P : (n : ℕ) → (ι → Fin n → Bool) → Prop := fun n b ↦
      cantorCyl n b ⊆ U ∧ μ (cantorCyl n b) ≤ K * μ (Aᶜ ∩ cantorCyl n b)
    have hP_ex : ∀ x ∈ S, ∃ n, P n (cantorPrefix n x) := by
      intro x hx
      obtain ⟨N, hN⟩ := exists_cantorCyl_subset_of_isOpen hUopen (hSU hx)
      obtain ⟨n, hnN, hle⟩ := hx.2 N
      exact ⟨n, hN n hnN, hle⟩
    let maxCyls : Set (Σ n : ℕ, ι → Fin n → Bool) :=
      {p | P p.1 p.2 ∧ ∀ m < p.1, ∀ b' : ι → Fin m → Bool,
        cantorCyl p.1 p.2 ⊆ cantorCyl m b' → ¬ P m b'}
    have hS_sub : S ⊆ ⋃ p ∈ maxCyls, cantorCyl p.1 p.2 := by
      intro x hx
      let n := Nat.find (hP_ex x hx)
      have hnP : P n (cantorPrefix n x) := Nat.find_spec (hP_ex x hx)
      refine Set.mem_iUnion₂.mpr ⟨⟨n, cantorPrefix n x⟩, ⟨hnP, fun m hm b' hsub hPm ↦ ?_⟩,
        mem_cantorCyl_prefix n x⟩
      have hxb' : cantorPrefix m x = b' := by
        have hxmem : x ∈ cantorCyl m b' := hsub (mem_cantorCyl_prefix n x)
        exact hxmem
      exact Nat.find_min (hP_ex x hx) hm (hxb' ▸ hPm)
    have hU_sup : (⋃ p ∈ maxCyls, cantorCyl p.1 p.2) ⊆ U := by
      refine Set.iUnion₂_subset fun p hp ↦ hp.1.1
    have hdisj : maxCyls.PairwiseDisjoint (fun p ↦ cantorCyl p.1 p.2) := by
      intro p₁ hp₁ p₂ hp₂ hne
      rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
      by_contra hnonempty
      replace hnonempty : (cantorCyl p₁.1 p₁.2 ∩ cantorCyl p₂.1 p₂.2).Nonempty :=
        Set.ne_empty_iff_nonempty.mp hnonempty
      rcases lt_trichotomy p₁.1 p₂.1 with hlt | heq | hgt
      · have hsub := cantorCyl_subset_of_le hlt.le hnonempty
        exact hp₂.2 p₁.1 hlt p₁.2 hsub hp₁.1
      · rcases hnonempty with ⟨x, hx₁, hx₂⟩
        cases p₁ with
        | mk n₁ b₁ =>
          cases p₂ with
          | mk n₂ b₂ =>
            dsimp only at heq
            subst heq
            have hb : b₁ = b₂ := hx₁.symm.trans hx₂
            exact hne (by subst hb; rfl)
      · have hsub := cantorCyl_subset_of_le hgt.le (Set.inter_comm _ _ ▸ hnonempty)
        exact hp₁.2 p₂.1 hgt p₂.2 hsub hp₂.1
    have hcount : maxCyls.Countable := Set.to_countable maxCyls
    have hAc_sub : Aᶜ ∩ (⋃ p ∈ maxCyls, cantorCyl p.1 p.2) ⊆ U \ S := by
      intro x ⟨hxAc, hxU⟩
      exact ⟨hU_sup hxU, fun hxS ↦ hxAc (hSA hxS)⟩
    have hμ_sdiff : μ (U \ S) ≤ ε := by
      have hSU' : S ⊆ U := hSU
      have hadd : μ S + μ (U \ S) = μ U := by
        have hSmeas : MeasurableSet S := by
          have hSe : S = A ∩ ⋂ N : ℕ, ⋃ (n : ℕ) (_ : N ≤ n),
              ⋃ (b : ι → Fin n → Bool) (_ : μ (cantorCyl n b) ≤ K * μ (Aᶜ ∩ cantorCyl n b)),
                cantorCyl n b := by
            ext x
            simp only [S, Set.mem_sep_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
            refine and_congr_right fun _ ↦ forall_congr' fun N ↦ exists_congr fun n ↦
              ⟨fun ⟨hn, h⟩ ↦ ⟨hn, cantorPrefix n x, h, mem_cantorCyl_prefix n x⟩,
                fun ⟨hn, b, hb, hxb⟩ ↦ ⟨hn, by rwa [show cantorPrefix n x = b from hxb]⟩⟩
          rw [hSe]
          exact hA.inter (MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
            MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
              MeasurableSet.iUnion fun _ ↦ measurableSet_cantorCyl _ _)
        rw [← measure_union disjoint_sdiff_self_right (hUopen.measurableSet.diff hSmeas),
          Set.union_sdiff_cancel hSU']
      have hlt : μ S + μ (U \ S) ≤ μ S + ε := hadd.trans_le hμU.le
      exact (ENNReal.add_le_add_iff_left (measure_ne_top μ S)).mp hlt
    calc
      μ S ≤ μ (⋃ p ∈ maxCyls, cantorCyl p.1 p.2) := measure_mono hS_sub
      _ = ∑' p : maxCyls, μ (cantorCyl p.val.1 p.val.2) := by
        rw [Set.biUnion_eq_iUnion, measure_iUnion]
        · exact fun p₁ p₂ hne ↦ hdisj p₁.property p₂.property (fun h ↦ hne (Subtype.ext h))
        · exact fun p ↦ measurableSet_cantorCyl p.val.1 p.val.2
      _ ≤ ∑' p : maxCyls, K * μ (Aᶜ ∩ cantorCyl p.val.1 p.val.2) :=
        tsum_le_tsum fun p ↦ p.property.1.2
      _ = K * ∑' p : maxCyls, μ (Aᶜ ∩ cantorCyl p.val.1 p.val.2) := ENNReal.tsum_mul_left
      _ = K * μ (⋃ p : maxCyls, Aᶜ ∩ cantorCyl p.val.1 p.val.2) := by
        congr 1
        rw [measure_iUnion]
        · intro p₁ p₂ hne
          exact (hdisj p₁.property p₂.property (fun h ↦ hne (Subtype.ext h))).mono
            Set.inter_subset_right Set.inter_subset_right
        · exact fun p ↦ hA.compl.inter (measurableSet_cantorCyl p.val.1 p.val.2)
      _ = K * μ (Aᶜ ∩ ⋃ p ∈ maxCyls, cantorCyl p.1 p.2) := by
        rw [Set.biUnion_eq_iUnion, Set.inter_iUnion]
      _ ≤ K * μ (U \ S) := mul_le_mul_right (measure_mono hAc_sub) K
      _ ≤ K * ε := mul_le_mul_right hμ_sdiff K
  by_cases hK0 : K = 0
  · have h := hS_le 1 one_pos
    simpa [hK0] using h
  · refine le_antisymm ?_ bot_le
    by_contra hpos
    push Not at hpos
    have hε : 0 < μ S / (2 * K) := by
      refine ENNReal.div_pos hpos.ne' (ENNReal.mul_ne_top (by norm_num) hK)
    have hle := hS_le (μ S / (2 * K)) hε
    have hmul : K * (μ S / (2 * K)) = μ S / 2 := by
      rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        mul_comm K, mul_assoc (μ S), mul_assoc (2⁻¹ : ℝ≥0∞),
        ENNReal.inv_mul_cancel hK0 hK, mul_one, div_eq_mul_inv]
    rw [hmul] at hle
    have hhalf_lt : μ S / 2 < μ S :=
      ENNReal.half_lt_self hpos.ne' (measure_ne_top μ S)
    exact not_lt_of_ge hle hhalf_lt

/-! ### Finite product of Markov kernels into Cantor spaces -/

lemma measurable_pi_measure {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (κ : ι → Kernel α (ℕ → Bool)) [∀ i, IsMarkovKernel (κ i)] :
    Measurable (fun a : α ↦ Measure.pi (fun i ↦ κ i a)) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  let C : Set (Set (ι → (ℕ → Bool))) :=
    {s | ∃ t : ι → Set (ℕ → Bool), (∀ i, MeasurableSet (t i)) ∧ s = Set.univ.pi t}
  have hgen : (MeasurableSpace.pi : MeasurableSpace (ι → (ℕ → Bool))) =
      MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ ?_
    · rw [MeasurableSpace.pi_eq_generateFrom_projections]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨i, t, ht, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ?_
      refine ⟨fun j ↦ if j = i then t else Set.univ, fun j ↦ ?_, ?_⟩
      · by_cases hji : j = i
        · simp [hji, ht]
        · simp [hji]
      · ext x
        simp
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨t, ht, rfl⟩
      exact MeasurableSet.univ_pi ht
  have hpi : IsPiSystem C := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ _
    exact ⟨fun i ↦ t₁ i ∩ t₂ i, fun i ↦ (ht₁ i).inter (ht₂ i), Set.pi_inter_distrib.symm⟩
  induction s, hs using MeasurableSpace.induction_on_inter hgen hpi with
  | empty =>
    simp
  | basic s hsC =>
    rcases hsC with ⟨t, ht, rfl⟩
    have heq : (fun a ↦ Measure.pi (fun i ↦ κ i a) (Set.univ.pi t)) =
        fun a ↦ ∏ i : ι, κ i a (t i) := by
      ext a
      exact Measure.pi_pi (fun i ↦ κ i a) t
    rw [heq]
    exact Finset.measurable_prod Finset.univ fun i _ ↦ (κ i).measurable_coe (ht i)
  | compl s hs ih =>
    have hprob : ∀ a, Measure.pi (fun i ↦ κ i a) Set.univ = 1 := fun a ↦ by
      rw [Measure.pi_univ]
      simp
    have heq : (fun a ↦ Measure.pi (fun i ↦ κ i a) sᶜ) =
        fun a ↦ 1 - Measure.pi (fun i ↦ κ i a) s := by
      ext a
      rw [measure_compl hs (measure_ne_top _ _), hprob a]
    rw [heq]
    exact measurable_const.sub ih
  | iUnion f hdisj hf ih =>
    have heq : (fun a ↦ Measure.pi (fun i ↦ κ i a) (⋃ n, f n)) =
        fun a ↦ ∑' n, Measure.pi (fun i ↦ κ i a) (f n) := by
      ext a
      exact measure_iUnion hdisj hf
    rw [heq]
    exact Measurable.tsum ih

/-- The finite product of a family of Markov kernels into `ℕ → Bool`. -/
noncomputable def piKernel {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (κ : ι → Kernel α (ℕ → Bool)) [∀ i, IsMarkovKernel (κ i)] :
    Kernel α (ι → (ℕ → Bool)) :=
  ⟨fun a ↦ Measure.pi (fun i ↦ κ i a), measurable_pi_measure κ⟩

@[simp]
lemma piKernel_apply {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (κ : ι → Kernel α (ℕ → Bool)) [∀ i, IsMarkovKernel (κ i)] (a : α) :
    piKernel κ a = Measure.pi (fun i ↦ κ i a) := rfl

instance isMarkovKernel_piKernel {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (κ : ι → Kernel α (ℕ → Bool)) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (piKernel κ) :=
  ⟨fun a ↦ ⟨by rw [piKernel_apply, Measure.pi_univ]; simp⟩⟩

/-! ### Hierarchical Markov-kernel towers and the Borel kernel removal lemma -/

/-- Nonempty subsets of `Fin m` of cardinality at most `d`. -/
abbrev SubIdx (m d : ℕ) := {T : Finset (Fin m) // 1 ≤ T.card ∧ T.card ≤ d}

/-- Nonempty subsets of `e ⊆ Fin m` of cardinality at most `d`. -/
abbrev SubIdxOf (m d : ℕ) (e : Finset (Fin m)) :=
  {T : Finset (Fin m) // 1 ≤ T.card ∧ T.card ≤ d ∧ T ⊆ e}

/-- Subsets of `Fin m` of exact cardinality `d`. -/
abbrev LevelIdx (m d : ℕ) := {T : Finset (Fin m) // T.card = d}

/-- Subsets of `e ⊆ Fin m` of exact cardinality `d`. -/
abbrev LevelIdxOf (m d : ℕ) (e : Finset (Fin m)) :=
  {T : Finset (Fin m) // T.card = d ∧ T ⊆ e}

/-- Nonempty strict subsets of `T ⊆ Fin m`. -/
abbrev StrictSub {m : ℕ} (T : Finset (Fin m)) :=
  {S : Finset (Fin m) // 1 ≤ S.card ∧ S ⊂ T}

/-- Coordinate projection from the full `d`-level tower to the cone over `e`. -/
def projSub {m d : ℕ} (e : Finset (Fin m)) (z : SubIdx m d → (ℕ → Bool)) :
    SubIdxOf m d e → (ℕ → Bool) :=
  fun T ↦ z ⟨T.val, T.property.1, T.property.2.1⟩

/-- Coordinate restriction from level `d` to all nonempty strict subsets of `T`
(when `T.card = d + 1`). -/
def restrictStrictSub {m d : ℕ} (T : Finset (Fin m)) (hT : T.card = d + 1)
    (z : SubIdx m d → (ℕ → Bool)) : StrictSub T → (ℕ → Bool) :=
  fun S ↦ z ⟨S.val, S.property.1, by have := Finset.card_lt_card S.property.2; omega⟩

/-- Coordinate restriction from the cone over `e` at level `d` to strict subsets of `T ⊆ e`. -/
def restrictStrictSubOf {m d : ℕ} {e : Finset (Fin m)} (T : LevelIdxOf m (d + 1) e)
    (z : SubIdxOf m d e → (ℕ → Bool)) : StrictSub T.val → (ℕ → Bool) :=
  fun S ↦ z ⟨S.val, S.property.1,
    (by have := Finset.card_lt_card S.property.2; have := T.property.1; omega),
    S.property.2.subset.trans T.property.2⟩

lemma restrictStrictSubOf_projSub {m d : ℕ} {e : Finset (Fin m)} (T : LevelIdxOf m (d + 1) e)
    (z : SubIdx m d → (ℕ → Bool)) :
    restrictStrictSubOf T (projSub e z) = restrictStrictSub T.val T.property.1 z := rfl

lemma measurable_projSub {m d : ℕ} (e : Finset (Fin m)) :
    Measurable (projSub (m := m) (d := d) e) :=
  Measurable.of_eval fun T ↦ measurable_pi_apply (⟨T.val, T.property.1,
    T.property.2.1⟩ : SubIdx m d)

lemma measurable_restrictStrictSub {m d : ℕ} (T : Finset (Fin m)) (hT : T.card = d + 1) :
    Measurable (restrictStrictSub (m := m) (d := d) T hT) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

lemma measurable_restrictStrictSubOf {m d : ℕ} {e : Finset (Fin m)} (T : LevelIdxOf m (d + 1) e) :
    Measurable (restrictStrictSubOf (m := m) (d := d) (e := e) T) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- Coordinate projection dropping level `d + 1` down to level `d`. -/
def dropLevel {m d : ℕ} (z : SubIdx m (d + 1) → (ℕ → Bool)) : SubIdx m d → (ℕ → Bool) :=
  fun T ↦ z ⟨T.val, T.property.1, T.property.2.trans (Nat.le_succ d)⟩

/-- Coordinate projection dropping level `d + 1` down to level `d` inside the cone over `e`. -/
def dropLevelOf {m d : ℕ} (e : Finset (Fin m)) (z : SubIdxOf m (d + 1) e → (ℕ → Bool)) :
    SubIdxOf m d e → (ℕ → Bool) :=
  fun T ↦ z ⟨T.val, T.property.1, T.property.2.1.trans (Nat.le_succ d), T.property.2.2⟩

/-- Coordinate projection onto level `d + 1`. -/
def topLevel {m d : ℕ} (z : SubIdx m (d + 1) → (ℕ → Bool)) : LevelIdx m (d + 1) → (ℕ → Bool) :=
  fun T ↦ z ⟨T.val, by have := T.property; omega, le_of_eq T.property⟩

/-- Coordinate projection onto level `d + 1` inside the cone over `e`. -/
def topLevelOf {m d : ℕ} (e : Finset (Fin m)) (z : SubIdxOf m (d + 1) e → (ℕ → Bool)) :
    LevelIdxOf m (d + 1) e → (ℕ → Bool) :=
  fun T ↦ z ⟨T.val, by have := T.property.1; omega, le_of_eq T.property.1, T.property.2⟩

/-- Measurable splitting of the `(d + 1)`-level tower into the `d`-level tower and level `d + 1`. -/
def splitTowerEquiv (m d : ℕ) :
    (SubIdx m (d + 1) → (ℕ → Bool)) ≃ᵐ
      (SubIdx m d → (ℕ → Bool)) × (LevelIdx m (d + 1) → (ℕ → Bool)) where
  toFun z := (dropLevel z, topLevel z)
  invFun p T :=
    if h : T.val.card ≤ d then p.1 ⟨T.val, T.property.1, h⟩
    else p.2 ⟨T.val, by have := T.property.2; omega⟩
  left_inv z := by
    ext T n
    by_cases h : T.val.card ≤ d <;> simp [dropLevel, topLevel, h]
  right_inv p := by
    ext T n
    · simp [dropLevel, T.property.2]
    · have hnot : ¬ T.val.card ≤ d := by have := T.property; omega
      simp [topLevel, hnot]
  measurable_toFun :=
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  measurable_invFun := by
    refine Measurable.of_eval fun T ↦ ?_
    change Measurable (fun p : (SubIdx m d → (ℕ → Bool)) × (LevelIdx m (d + 1) → (ℕ → Bool)) ↦
      if h' : T.val.card ≤ d then p.1 ⟨T.val, T.property.1, h'⟩
      else p.2 ⟨T.val, by have := T.property.2; omega⟩)
    by_cases h : T.val.card ≤ d
    · have heq : (fun p : (SubIdx m d → (ℕ → Bool)) × (LevelIdx m (d + 1) → (ℕ → Bool)) ↦
          if h' : T.val.card ≤ d then p.1 ⟨T.val, T.property.1, h'⟩
          else p.2 ⟨T.val, by have := T.property.2; omega⟩) =
          (fun f : SubIdx m d → (ℕ → Bool) ↦ f ⟨T.val, T.property.1, h⟩) ∘ Prod.fst := by
        ext p n; simp [h]
      rw [heq]
      exact (measurable_pi_apply _).comp measurable_fst
    · have heq : (fun p : (SubIdx m d → (ℕ → Bool)) × (LevelIdx m (d + 1) → (ℕ → Bool)) ↦
          if h' : T.val.card ≤ d then p.1 ⟨T.val, T.property.1, h'⟩
          else p.2 ⟨T.val, by have := T.property.2; omega⟩) =
          (fun f : LevelIdx m (d + 1) → (ℕ → Bool) ↦
            f ⟨T.val, by have := T.property.2; omega⟩) ∘ Prod.snd := by
        ext p n; simp [h]
      rw [heq]
      exact (measurable_pi_apply _).comp measurable_snd

lemma splitTowerEquiv_symm_apply (m d : ℕ)
    (p : (SubIdx m d → (ℕ → Bool)) × (LevelIdx m (d + 1) → (ℕ → Bool))) (T : SubIdx m (d + 1)) :
    (splitTowerEquiv m d).symm p T =
      if h : T.val.card ≤ d then p.1 ⟨T.val, T.property.1, h⟩
      else p.2 ⟨T.val, by have := T.property.2; omega⟩ := rfl

/-- Measurable splitting of the cone over `e` at level `d + 1`. -/
def splitConeEquiv (m d : ℕ) (e : Finset (Fin m)) :
    (SubIdxOf m (d + 1) e → (ℕ → Bool)) ≃ᵐ
      (SubIdxOf m d e → (ℕ → Bool)) × (LevelIdxOf m (d + 1) e → (ℕ → Bool)) where
  toFun z := (dropLevelOf e z, topLevelOf e z)
  invFun p T :=
    if h : T.val.card ≤ d then p.1 ⟨T.val, T.property.1, h, T.property.2.2⟩
    else p.2 ⟨T.val, by have := T.property.2.1; omega, T.property.2.2⟩
  left_inv z := by
    ext T n
    by_cases h : T.val.card ≤ d <;> simp [dropLevelOf, topLevelOf, h]
  right_inv p := by
    ext T n
    · simp [dropLevelOf, T.property.2.1]
    · have hnot : ¬ T.val.card ≤ d := by have := T.property.1; omega
      simp [topLevelOf, hnot]
  measurable_toFun :=
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  measurable_invFun := by
    refine Measurable.of_eval fun T ↦ ?_
    change Measurable (fun p : (SubIdxOf m d e → (ℕ → Bool)) ×
        (LevelIdxOf m (d + 1) e → (ℕ → Bool)) ↦
      if h' : T.val.card ≤ d then p.1 ⟨T.val, T.property.1, h', T.property.2.2⟩
      else p.2 ⟨T.val, by have := T.property.2.1; omega, T.property.2.2⟩)
    by_cases h : T.val.card ≤ d
    · have heq : (fun p : (SubIdxOf m d e → (ℕ → Bool)) × (LevelIdxOf m (d + 1) e → (ℕ → Bool)) ↦
          if h' : T.val.card ≤ d then p.1 ⟨T.val, T.property.1, h', T.property.2.2⟩
          else p.2 ⟨T.val, by have := T.property.2.1; omega, T.property.2.2⟩) =
          (fun f : SubIdxOf m d e → (ℕ →
            Bool) ↦ f ⟨T.val, T.property.1, h, T.property.2.2⟩) ∘ Prod.fst := by
        ext p n; simp [h]
      rw [heq]
      exact (measurable_pi_apply _).comp measurable_fst
    · have heq : (fun p : (SubIdxOf m d e → (ℕ → Bool)) × (LevelIdxOf m (d + 1) e → (ℕ → Bool)) ↦
          if h' : T.val.card ≤ d then p.1 ⟨T.val, T.property.1, h', T.property.2.2⟩
          else p.2 ⟨T.val, by have := T.property.2.1; omega, T.property.2.2⟩) =
          (fun f : LevelIdxOf m (d + 1) e → (ℕ → Bool) ↦
            f ⟨T.val, by have := T.property.2.1; omega, T.property.2.2⟩) ∘ Prod.snd := by
        ext p n; simp [h]
      rw [heq]
      exact (measurable_pi_apply _).comp measurable_snd

lemma splitConeEquiv_symm_apply (m d : ℕ) (e : Finset (Fin m))
    (p : (SubIdxOf m d e → (ℕ → Bool)) × (LevelIdxOf m (d + 1) e → (ℕ → Bool)))
    (T : SubIdxOf m (d + 1) e) :
    (splitConeEquiv m d e).symm p T =
      if h : T.val.card ≤ d then p.1 ⟨T.val, T.property.1, h, T.property.2.2⟩
      else p.2 ⟨T.val, by have := T.property.2.1; omega, T.property.2.2⟩ := rfl

/-- The level-`(d + 1)` product Markov kernel built from a family of conditional kernels `κ`. -/
noncomputable def levelKernel (m d : ℕ)
    (κ : ∀ T : Finset (Fin m), Kernel (StrictSub T → (ℕ → Bool)) (ℕ → Bool))
    [∀ T, IsMarkovKernel (κ T)] :
    Kernel (SubIdx m d → (ℕ → Bool)) (LevelIdx m (d + 1) → (ℕ → Bool)) :=
  piKernel fun T : LevelIdx m (d + 1) ↦
    (κ T.val).comap (restrictStrictSub T.val T.property)
      (measurable_restrictStrictSub T.val T.property)

@[simp]
lemma levelKernel_apply (m d : ℕ)
    (κ : ∀ T : Finset (Fin m), Kernel (StrictSub T → (ℕ → Bool)) (ℕ → Bool))
    [∀ T, IsMarkovKernel (κ T)] (z : SubIdx m d → (ℕ → Bool)) :
    levelKernel m d κ z =
      Measure.pi (fun T : LevelIdx m (d + 1) ↦ κ T.val (restrictStrictSub T.val T.property z)) :=
        rfl

instance isMarkovKernel_levelKernel (m d : ℕ)
    (κ : ∀ T : Finset (Fin m), Kernel (StrictSub T → (ℕ → Bool)) (ℕ → Bool))
    [∀ T, IsMarkovKernel (κ T)] :
    IsMarkovKernel (levelKernel m d κ) := by
  dsimp [levelKernel]
  infer_instance

/-- The cone-restricted level-`(d + 1)` product Markov kernel over `e ⊆ Fin m`. -/
noncomputable def coneLevelKernel (m d : ℕ) (e : Finset (Fin m))
    (κ : ∀ T : Finset (Fin m), Kernel (StrictSub T → (ℕ → Bool)) (ℕ → Bool))
    [∀ T, IsMarkovKernel (κ T)] :
    Kernel (SubIdxOf m d e → (ℕ → Bool)) (LevelIdxOf m (d + 1) e → (ℕ → Bool)) :=
  piKernel fun T : LevelIdxOf m (d + 1) e ↦
    (κ T.val).comap (restrictStrictSubOf T) (measurable_restrictStrictSubOf T)

instance isMarkovKernel_coneLevelKernel (m d : ℕ) (e : Finset (Fin m))
    (κ : ∀ T : Finset (Fin m), Kernel (StrictSub T → (ℕ → Bool)) (ℕ → Bool))
    [∀ T, IsMarkovKernel (κ T)] :
    IsMarkovKernel (coneLevelKernel m d e κ) := by
  dsimp [coneLevelKernel]
  infer_instance

/-- The inductively defined probability measure on the `d`-level hierarchical Cantor tower. -/
noncomputable def towerMeasure (m : ℕ)
    (κ : ∀ T : Finset (Fin m), Kernel (StrictSub T → (ℕ → Bool)) (ℕ → Bool))
    [∀ T, IsMarkovKernel (κ T)] :
    ∀ d : ℕ, Measure (SubIdx m d → (ℕ → Bool))
  | 0 => Measure.dirac (fun T ↦ False.elim (by have := T.property.1; have := T.property.2; omega))
  | d + 1 => ((towerMeasure m κ d) ⊗ₘ levelKernel m d κ).map (splitTowerEquiv m d).symm

instance isProbabilityMeasure_towerMeasure (m : ℕ)
    (κ : ∀ T : Finset (Fin m), Kernel (StrictSub T → (ℕ → Bool)) (ℕ → Bool))
    [∀ T, IsMarkovKernel (κ T)] :
    ∀ d : ℕ, IsProbabilityMeasure (towerMeasure m κ d)
  | 0 => by dsimp [towerMeasure]; infer_instance
  | d + 1 => by
    have _ : IsProbabilityMeasure (towerMeasure m κ d) :=
      isProbabilityMeasure_towerMeasure m κ d
    dsimp [towerMeasure]
    exact (Measure.isProbabilityMeasure_map_iff
      (splitTowerEquiv m d).symm.measurable.aemeasurable).mpr inferInstance

lemma towerMeasure_succ_apply (m d : ℕ)
    (κ : ∀ T : Finset (Fin m), Kernel (StrictSub T → (ℕ → Bool)) (ℕ → Bool))
    [∀ T, IsMarkovKernel (κ T)]
    {S : Set (SubIdx m (d + 1) → (ℕ → Bool))} (hS : MeasurableSet S) :
    towerMeasure m κ (d + 1) S =
      ∫⁻ z, levelKernel m d κ z
        {w | (splitTowerEquiv m d).symm (z, w) ∈ S} ∂(towerMeasure m κ d) := by
  rw [towerMeasure, Measure.map_apply (splitTowerEquiv m d).symm.measurable hS,
    Measure.compProd_apply ((splitTowerEquiv m d).symm.measurable hS)]
  rfl

lemma towerMeasure_succ_preimage_dropLevel (m d : ℕ)
    (κ : ∀ T : Finset (Fin m), Kernel (StrictSub T → (ℕ → Bool)) (ℕ → Bool))
    [∀ T, IsMarkovKernel (κ T)]
    {S : Set (SubIdx m d → (ℕ → Bool))} (hS : MeasurableSet S) :
    towerMeasure m κ (d + 1) (dropLevel ⁻¹' S) = towerMeasure m κ d S := by
  classical
  have hmeas : MeasurableSet (dropLevel (m := m) (d := d) ⁻¹' S) :=
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _) hS
  rw [towerMeasure_succ_apply m d κ hmeas]
  have hset : ∀ z : SubIdx m d → (ℕ → Bool),
      {w | (splitTowerEquiv m d).symm (z, w) ∈ dropLevel ⁻¹' S} =
        if z ∈ S then Set.univ else ∅ := by
    intro z
    ext w
    have hdrop : dropLevel ((splitTowerEquiv m d).symm (z, w)) = z :=
      congrArg Prod.fst ((splitTowerEquiv m d).apply_symm_apply (z, w))
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hdrop]
    by_cases hz : z ∈ S <;> simp [hz]
  simp_rw [hset]
  have hfn : (fun z : SubIdx m d → (ℕ → Bool) ↦
      levelKernel m d κ z (if z ∈ S then Set.univ else ∅)) = S.indicator 1 := by
    ext z
    by_cases hz : z ∈ S <;> simp [hz]
  rw [hfn, lintegral_indicator_one hS]

private lemma pi_split_subset_measure {ι : Type*} [Fintype ι]
    (μ : ι → Measure (ℕ → Bool)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ι → Prop) [DecidablePred p]
    {A : Set ({i // p i} → (ℕ → Bool))} (hA : MeasurableSet A)
    (B : ∀ i, ¬ p i → Set (ℕ → Bool)) (hB : ∀ i h, MeasurableSet (B i h)) :
    Measure.pi μ {w | (fun i : {i // p i} ↦ w i.val) ∈ A ∧ ∀ i (h : ¬ p i), w i ∈ B i h} =
      Measure.pi (fun i : {i // p i} ↦ μ i.val) A *
        ∏ i : {i // ¬ p i}, μ i.val (B i.val i.property) := by
  let e : (ι → (ℕ → Bool)) ≃ᵐ ({i // p i} → (ℕ → Bool)) × ({i // ¬ p i} → (ℕ → Bool)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ (ℕ → Bool)) p
  have hmp : MeasurePreserving e (Measure.pi μ)
      ((Measure.pi fun i : {i // p i} ↦ μ i.val).prod
        (Measure.pi fun i : {i // ¬ p i} ↦ μ i.val)) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd μ p
  let R : Set ({i // ¬ p i} → (ℕ → Bool)) := Set.univ.pi (fun i ↦ B i.val i.property)
  have hR : MeasurableSet R := MeasurableSet.univ_pi fun i ↦ hB i.val i.property
  have hpre : {w | (fun i : {i // p i} ↦ w i.val) ∈ A ∧ ∀ i (h : ¬ p i), w i ∈ B i h} =
      e ⁻¹' (A ×ˢ R) := by
    ext w
    simp [e, R, MeasurableEquiv.piEquivPiSubtypeProd, Set.mem_prod]
  rw [hpre, hmp.measure_preimage (hA.prod hR).nullMeasurableSet, Measure.prod_prod,
    Measure.pi_pi]

private lemma levelKernel_cone_marginal {m d : ℕ} (e : Finset (Fin m))
    (κ : ∀ T : Finset (Fin m), Kernel (StrictSub T → (ℕ → Bool)) (ℕ → Bool))
    [∀ T, IsMarkovKernel (κ T)]
    (z : SubIdx m d → (ℕ → Bool))
    {A : Set (LevelIdxOf m (d + 1) e → (ℕ → Bool))} (hA : MeasurableSet A) :
    levelKernel m d κ z {w | (fun T : LevelIdxOf m (d + 1) e ↦ w ⟨T.val, T.property.1⟩) ∈ A} =
      coneLevelKernel m d e κ (projSub e z) A := by
  classical
  let p : LevelIdx m (d + 1) → Prop := fun T ↦ T.val ⊆ e
  let eqIdx : {T : LevelIdx m (d + 1) // p T} ≃ LevelIdxOf m (d + 1) e :=
    { toFun := fun T ↦ ⟨T.val.val, T.val.property, T.property⟩
      invFun := fun T ↦ ⟨⟨T.val, T.property.1⟩, T.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let ePi : ({T : LevelIdx m (d + 1) // p T} → (ℕ → Bool)) ≃ᵐ
      (LevelIdxOf m (d + 1) e → (ℕ → Bool)) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ (ℕ → Bool)) eqIdx
  have hsplit := pi_split_subset_measure
    (fun T : LevelIdx m (d + 1) ↦ κ T.val (restrictStrictSub T.val T.property z))
    p (ePi.measurable hA) (fun _ _ ↦ Set.univ) (fun _ _ ↦ MeasurableSet.univ)
  have hset : {w : LevelIdx m (d + 1) → (ℕ → Bool) |
      (fun T : LevelIdxOf m (d + 1) e ↦ w ⟨T.val, T.property.1⟩) ∈ A} =
      {w | (fun T : {T : LevelIdx m (d + 1) // p T} ↦ w T.val) ∈ ePi ⁻¹' A ∧
        ∀ T (_ : ¬ p T), w T ∈ Set.univ} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ, implies_true, and_true]
    have hcomp : ePi (fun T : {T : LevelIdx m (d + 1) // p T} ↦ w T.val) =
        fun T : LevelIdxOf m (d + 1) e ↦ w ⟨T.val, T.property.1⟩ := by
      ext T n
      rfl
    rw [hcomp]
  simp only [levelKernel, piKernel_apply, Kernel.comap_apply]
  rw [hset, hsplit]
  simp only [measure_univ, Finset.prod_const_one, mul_one]
  have hmp : MeasurePreserving ePi
      (Measure.pi fun T : {T : LevelIdx m (d + 1) // p T} ↦
        κ T.val.val (restrictStrictSub T.val.val T.val.property z))
      (Measure.pi fun T : LevelIdxOf m (d + 1) e ↦
        κ T.val (restrictStrictSubOf T (projSub e z))) := by
    have h := MeasureTheory.measurePreserving_piCongrLeft
      (fun T : LevelIdxOf m (d + 1) e ↦ κ T.val (restrictStrictSubOf T (projSub e z))) eqIdx
    simpa [eqIdx, ePi, restrictStrictSubOf_projSub] using h
  simp only [coneLevelKernel, piKernel_apply, Kernel.comap_apply]
  exact hmp.measure_preimage hA.nullMeasurableSet

private lemma ennreal_sum_lt_sum_of_nonempty {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {f g : ι → ℝ≥0∞} (h : ∀ i ∈ s, f i < g i) :
    ∑ i ∈ s, f i < ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    by_cases hsne : s.Nonempty
    · exact ENNReal.add_lt_add (h a (Finset.mem_insert_self a s))
        (ih hsne fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hsne]
      simpa using h a (Finset.mem_insert_self a s)

/-- **Borel Kernel Removal Lemma**: in a `d`-level hierarchical Markov-kernel tower over `Fin m`,
if a finite nonempty family of measurable subsets `B e` depending only on the cone over `e ∈ K`
has zero intersection measure, then removing a measurable null subset `N e` from each cone leaves
an empty intersection. -/
theorem borel_kernel_removal {m : ℕ}
    (κ : ∀ T : Finset (Fin m), Kernel (StrictSub T → (ℕ → Bool)) (ℕ → Bool))
    [∀ T, IsMarkovKernel (κ T)]
    (K : Finset (Finset (Fin m))) (hKne : K.Nonempty) :
    ∀ (d : ℕ) (B : ∀ e ∈ K, Set (SubIdxOf m d e → (ℕ → Bool))),
      (∀ e he, MeasurableSet (B e he)) →
      towerMeasure m κ d (⋂ (e : Finset (Fin m)) (he : e ∈ K), projSub e ⁻¹' B e he) = 0 →
      ∃ N : ∀ e ∈ K, Set (SubIdxOf m d e → (ℕ → Bool)),
        (∀ e he, MeasurableSet (N e he)) ∧
        (∀ e he, towerMeasure m κ d (projSub e ⁻¹' N e he) = 0) ∧
        (⋂ (e : Finset (Fin m)) (he : e ∈ K), projSub e ⁻¹' (B e he \ N e he)) = ∅ := by
  intro d
  induction d with
  | zero =>
    intro B hBmeas hzero
    refine ⟨fun _ _ ↦ ∅, fun _ _ ↦ MeasurableSet.empty, fun _ _ ↦ by simp, ?_⟩
    ext z
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_sdiff, Set.mem_empty_iff_false,
      not_false_eq_true, and_true, iff_false, not_forall]
    by_contra hall
    push Not at hall
    have hmeas_inter : MeasurableSet
        (⋂ (e : Finset (Fin m)) (he : e ∈ K), projSub e ⁻¹' B e he) :=
      MeasurableSet.iInter fun e ↦ MeasurableSet.iInter fun he ↦
        (measurable_projSub e) (hBmeas e he)
    rw [towerMeasure, Measure.dirac_apply' _ hmeas_inter] at hzero
    simp only [Set.indicator_apply_eq_zero, Pi.one_apply, one_ne_zero, imp_false] at hzero
    have huniq : z = fun T : SubIdx m 0 ↦
        False.elim (by have := T.property.1; have := T.property.2; omega) := by
      ext T; exact False.elim (by have := T.property.1; have := T.property.2; omega)
    rw [← huniq] at hzero
    exact hzero (Set.mem_iInter₂.mpr hall)
  | succ d ih =>
    intro B hBmeas hzero
    classical
    let Kcard : ℝ≥0∞ := (K.card : ℝ≥0∞)
    have hKcard_ne_top : Kcard ≠ ⊤ := ENNReal.natCast_ne_top K.card
    -- Slice of `B e he` at `z_e : SubIdxOf m d e → Cantor`
    let Bslice : ∀ e (he : e ∈ K), (SubIdxOf m d e → (ℕ → Bool)) →
        Set (LevelIdxOf m (d + 1) e → (ℕ → Bool)) :=
      fun e he ze ↦ {w | (splitConeEquiv m d e).symm (ze, w) ∈ B e he}
    have hBslice_meas : ∀ e he ze, MeasurableSet (Bslice e he ze) := fun e he ze ↦
      ((splitConeEquiv m d e).symm.measurable.comp (measurable_const.prodMk measurable_id))
        (hBmeas e he)
    -- Level-(d+1) bad density set `N₁ e he` inside `SubIdxOf m (d + 1) e → Cantor`
    let N₁ : ∀ e (he : e ∈ K), Set (SubIdxOf m (d + 1) e → (ℕ → Bool)) := fun e he ↦
      {u ∈ B e he | ∀ N : ℕ, ∃ n ≥ N,
        coneLevelKernel m d e κ (dropLevelOf e u)
          (cantorCyl n (cantorPrefix n (topLevelOf e u))) ≤
        Kcard * coneLevelKernel m d e κ (dropLevelOf e u)
          ((Bslice e he (dropLevelOf e u))ᶜ ∩
            cantorCyl n (cantorPrefix n (topLevelOf e u)))}
    -- Measurability of `coneLevelKernel ... (Bsliceᶜ ∩ cyl)` as a function of `ze`
    have hmeas_cyl : ∀ e (he : e ∈ K) (n : ℕ) (b : LevelIdxOf m (d + 1) e → Fin n → Bool),
        Measurable (fun ze : SubIdxOf m d e → (ℕ → Bool) ↦
          coneLevelKernel m d e κ ze (cantorCyl n b)) := fun e _ n b ↦
      (coneLevelKernel m d e κ).measurable_coe (measurableSet_cantorCyl n b)
    have hmeas_inter : ∀ e (he : e ∈ K) (n : ℕ) (b : LevelIdxOf m (d + 1) e → Fin n → Bool),
        Measurable (fun ze : SubIdxOf m d e → (ℕ → Bool) ↦
          coneLevelKernel m d e κ ze ((Bslice e he ze)ᶜ ∩ cantorCyl n b)) := by
      intro e he n b
      let S : Set ((SubIdxOf m d e → (ℕ → Bool)) × (LevelIdxOf m (d + 1) e → (ℕ → Bool))) :=
        ((splitConeEquiv m d e).symm ⁻¹' (B e he)ᶜ) ∩ (Set.univ ×ˢ cantorCyl n b)
      have hS : MeasurableSet S :=
        ((splitConeEquiv m d e).symm.measurable (hBmeas e he).compl).inter
          (MeasurableSet.univ.prod (measurableSet_cantorCyl n b))
      have heq : (fun ze ↦ coneLevelKernel m d e κ ze ((Bslice e he ze)ᶜ ∩ cantorCyl n b)) =
          fun ze ↦ coneLevelKernel m d e κ ze (Prod.mk ze ⁻¹' S) := by
        ext ze
        congr 1
        ext w
        simp [S, Bslice]
      rw [heq]
      exact (coneLevelKernel m d e κ).measurable_kernel_prodMk_left hS
    have hN₁_meas : ∀ e he, MeasurableSet (N₁ e he) := by
      intro e he
      have hEq : N₁ e he = B e he ∩ ⋂ N : ℕ, ⋃ (n : ℕ) (_ : N ≤ n),
          ⋃ b : LevelIdxOf m (d + 1) e → Fin n → Bool,
            (topLevelOf e ⁻¹' cantorCyl n b) ∩
            (dropLevelOf e ⁻¹' {ze | coneLevelKernel m d e κ ze (cantorCyl n b) ≤
              Kcard * coneLevelKernel m d e κ ze ((Bslice e he ze)ᶜ ∩ cantorCyl n b)}) := by
        ext u
        simp only [N₁, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
          Set.mem_preimage, Set.mem_ofPred_eq]
        refine and_congr_right fun _ ↦ forall_congr' fun N ↦ exists_congr fun n ↦
          ⟨fun ⟨hn, h⟩ ↦ ⟨hn, cantorPrefix n (topLevelOf e u),
            mem_cantorCyl_prefix n (topLevelOf e u), h⟩,
            fun ⟨hn, b, hbu, hle⟩ ↦
              ⟨hn, by rwa [show cantorPrefix n (topLevelOf e u) = b from hbu]⟩⟩
      rw [hEq]
      refine (hBmeas e he).inter (MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦
        MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun b ↦ ?_)
      refine ((Measurable.of_eval fun _ ↦ measurable_pi_apply _)
        (measurableSet_cantorCyl n b)).inter ?_
      refine (Measurable.of_eval fun _ ↦ measurable_pi_apply _) ?_
      exact measurableSet_le (hmeas_cyl e he n b) (measurable_const.mul (hmeas_inter e he n b))
    -- `towerMeasure (d + 1) (projSub e ⁻¹' N₁ e he) = 0` via the dyadic density lemma
    have hN₁_null : ∀ e he, towerMeasure m κ (d + 1) (projSub e ⁻¹' N₁ e he) = 0 := by
      intro e he
      rw [towerMeasure_succ_apply m d κ ((measurable_projSub e) (hN₁_meas e he))]
      refine lintegral_eq_zero_iff ?_ |>.mpr (Eventually.of_forall fun z ↦ ?_)
      · exact (levelKernel m d κ).measurable_kernel_prodMk_left
          ((splitTowerEquiv m d).symm.measurable ((measurable_projSub e) (hN₁_meas e he)))
      · dsimp only [Pi.zero_apply]
        have hslice_eq : {w | (splitTowerEquiv m d).symm (z, w) ∈ projSub e ⁻¹' N₁ e he} =
            {w | (fun T : LevelIdxOf m (d + 1) e ↦ w ⟨T.val, T.property.1⟩) ∈
              {w' ∈ Bslice e he (projSub e z) | ∀ N : ℕ, ∃ n ≥ N,
                coneLevelKernel m d e κ (projSub e z) (cantorCyl n (cantorPrefix n w')) ≤
                Kcard * coneLevelKernel m d e κ (projSub e z)
                  ((Bslice e he (projSub e z))ᶜ ∩ cantorCyl n (cantorPrefix n w'))}} := by
          ext w
          have hproj : projSub e ((splitTowerEquiv m d).symm (z, w)) =
              (splitConeEquiv m d e).symm
                (projSub e z, fun T : LevelIdxOf m (d + 1) e ↦ w ⟨T.val, T.property.1⟩) := by
            ext T k
            by_cases hTd : T.val.card ≤ d <;>
              simp [projSub, splitTowerEquiv_symm_apply, splitConeEquiv_symm_apply, hTd]
          have hdrop : dropLevelOf e (projSub e ((splitTowerEquiv m d).symm (z, w))) =
              projSub e z := by
            rw [hproj]
            exact congrArg Prod.fst ((splitConeEquiv m d e).apply_symm_apply _)
          have htop : topLevelOf e (projSub e ((splitTowerEquiv m d).symm (z, w))) =
              fun T : LevelIdxOf m (d + 1) e ↦ w ⟨T.val, T.property.1⟩ := by
            rw [hproj]
            exact congrArg Prod.snd ((splitConeEquiv m d e).apply_symm_apply _)
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, N₁, Bslice, hdrop, htop]
          rw [hproj]
        rw [hslice_eq, levelKernel_cone_marginal e κ z]
        · exact measure_cantor_density_bad_eq_zero (coneLevelKernel m d e κ (projSub e z))
            (hBslice_meas e he (projSub e z)) hKcard_ne_top
        · have hmeas_inner : MeasurableSet
              {w' ∈ Bslice e he (projSub e z) | ∀ N : ℕ, ∃ n ≥ N,
                coneLevelKernel m d e κ (projSub e z) (cantorCyl n (cantorPrefix n w')) ≤
                Kcard * coneLevelKernel m d e κ (projSub e z)
                  ((Bslice e he (projSub e z))ᶜ ∩ cantorCyl n (cantorPrefix n w'))} := by
            have heq' : {w' ∈ Bslice e he (projSub e z) | ∀ N : ℕ, ∃ n ≥ N,
                coneLevelKernel m d e κ (projSub e z) (cantorCyl n (cantorPrefix n w')) ≤
                Kcard * coneLevelKernel m d e κ (projSub e z)
                  ((Bslice e he (projSub e z))ᶜ ∩ cantorCyl n (cantorPrefix n w'))} =
                (fun w' ↦ (splitConeEquiv m d e).symm (projSub e z, w')) ⁻¹' N₁ e he := by
              ext w'
              have hd' : dropLevelOf e ((splitConeEquiv m d e).symm (projSub e z, w')) =
                  projSub e z := congrArg Prod.fst ((splitConeEquiv m d e).apply_symm_apply _)
              have ht' : topLevelOf e ((splitConeEquiv m d e).symm (projSub e z, w')) = w' :=
                congrArg Prod.snd ((splitConeEquiv m d e).apply_symm_apply _)
              simp [N₁, Bslice, hd', ht']
            rw [heq']
            exact ((splitConeEquiv m d e).symm.measurable.comp
              (measurable_const.prodMk measurable_id)) (hN₁_meas e he)
          exact hmeas_inner
    -- Now reduce level `d + 1` to level `d` over every `(n, b)` with `b` on `LevelIdx m (d + 1)`
    let W : (n : ℕ) → (LevelIdx m (d + 1) → Fin n → Bool) →
        ∀ e ∈ K, Set (SubIdxOf m d e → (ℕ → Bool)) :=
      fun n b e he ↦
        {ze | Kcard * coneLevelKernel m d e κ ze
            ((Bslice e he ze)ᶜ ∩ cantorCyl n (fun T : LevelIdxOf m (d +
              1) e ↦ b ⟨T.val, T.property.1⟩)) <
          coneLevelKernel m d e κ ze
            (cantorCyl n (fun T : LevelIdxOf m (d + 1) e ↦ b ⟨T.val, T.property.1⟩))}
    have hW_meas : ∀ n b e he, MeasurableSet (W n b e he) := fun n b e he ↦
      measurableSet_lt (measurable_const.mul (hmeas_inter e he n _)) (hmeas_cyl e he n _)
    -- On `⋂ e ∈ K, projSub e ⁻¹' W n b e he`, the level-(d+1) intersection measure is strictly > 0
    have hW_null : ∀ (n : ℕ) (b : LevelIdx m (d + 1) → Fin n → Bool),
        towerMeasure m κ d (⋂ (e : Finset (Fin m)) (he : e ∈ K), projSub e ⁻¹' W n b e he) = 0 := by
      intro n b
      have hzero_int : ∫⁻ z, levelKernel m d κ z
          {w | (splitTowerEquiv m d).symm (z, w) ∈
            ⋂ (e : Finset (Fin m)) (he : e ∈ K), projSub e ⁻¹' B e he}
          ∂(towerMeasure m κ d) = 0 := by
        rw [← towerMeasure_succ_apply m d κ (MeasurableSet.iInter fun e ↦
          MeasurableSet.iInter fun he ↦ (measurable_projSub e) (hBmeas e he))]
        exact hzero
      have hmeas_g : Measurable (fun z : SubIdx m d → (ℕ → Bool) ↦
          levelKernel m d κ z {w | (splitTowerEquiv m d).symm (z, w) ∈
            ⋂ (e : Finset (Fin m)) (he : e ∈ K), projSub e ⁻¹' B e he}) :=
        (levelKernel m d κ).measurable_kernel_prodMk_left
          ((splitTowerEquiv m d).symm.measurable (MeasurableSet.iInter fun e ↦
            MeasurableSet.iInter fun he ↦ (measurable_projSub e) (hBmeas e he)))
      have hae_zero : ∀ᵐ z ∂(towerMeasure m κ d),
          levelKernel m d κ z {w | (splitTowerEquiv m d).symm (z, w) ∈
            ⋂ (e : Finset (Fin m)) (he : e ∈ K), projSub e ⁻¹' B e he} = 0 :=
        (lintegral_eq_zero_iff hmeas_g).mp hzero_int
      refine measure_mono_null (t := {z | levelKernel m d κ z
          {w | (splitTowerEquiv m d).symm (z, w) ∈
            ⋂ (e : Finset (Fin m)) (he : e ∈ K), projSub e ⁻¹' B e he} ≠ 0}) ?_ hae_zero
      intro z hz
      simp only [Set.mem_iInter, Set.mem_preimage] at hz
      -- Define the active cylinder on `T` that belong to at least one `e ∈ K`
      let cylFactor : LevelIdx m (d + 1) → Set (ℕ → Bool) := fun T ↦
        if ∃ e ∈ K, T.val ⊆ e then
          {f | ∀ k : Fin n, f k.val = b T k}
        else Set.univ
      have hcylFactor_meas : ∀ T, MeasurableSet (cylFactor T) := by
        intro T
        by_cases hT : ∃ e ∈ K, T.val ⊆ e
        · simp only [cylFactor, hT, ↓reduceIte]
          have hEq : {f : ℕ → Bool | ∀ k : Fin n, f k.val = b T k} =
              ⋂ k : Fin n, (fun f : ℕ → Bool ↦ f k.val) ⁻¹' {b T k} := by
            ext f; simp
          rw [hEq]
          exact MeasurableSet.iInter fun k ↦ (measurable_pi_apply k.val) (MeasurableSet.singleton _)
        · simp [cylFactor, hT]
      let Cact : Set (LevelIdx m (d + 1) → (ℕ → Bool)) := Set.univ.pi cylFactor
      have hcylFactor_pos : ∀ T : LevelIdx m (d + 1),
          0 < κ T.val (restrictStrictSub T.val T.property z) (cylFactor T) := by
        intro T
        by_cases hT : ∃ e ∈ K, T.val ⊆ e
        · rcases hT with ⟨e, he, hTe⟩
          have hze := hz e he
          have hpos_cyl : 0 < coneLevelKernel m d e κ (projSub e z)
              (cantorCyl n (fun S : LevelIdxOf m (d + 1) e ↦ b ⟨S.val, S.property.1⟩)) :=
            lt_of_le_of_lt bot_le hze
          have hcyl_pi : cantorCyl n (fun S : LevelIdxOf m (d + 1) e ↦ b ⟨S.val, S.property.1⟩) =
              Set.univ.pi (fun S : LevelIdxOf m (d + 1) e ↦
                {f : ℕ → Bool | ∀ k : Fin n, f k.val = b ⟨S.val, S.property.1⟩ k}) := by
            ext w; simp [mem_cantorCyl_iff]
          rw [coneLevelKernel, piKernel_apply, hcyl_pi, Measure.pi_pi] at hpos_cyl
          have hfactor_ne_zero :
              κ T.val (restrictStrictSubOf ⟨T.val, T.property, hTe⟩ (projSub e z))
                {f : ℕ → Bool | ∀ k : Fin n, f k.val = b T k} ≠ 0 := by
            intro h0
            have hprod0 : ∏ S : LevelIdxOf m (d + 1) e,
                κ S.val (restrictStrictSubOf S (projSub e z))
                  {f : ℕ → Bool | ∀ k : Fin n, f k.val = b ⟨S.val, S.property.1⟩ k} = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ (⟨T.val, T.property, hTe⟩ : LevelIdxOf m (d +
                1) e)) h0
            exact hpos_cyl.ne' hprod0
          simpa [cylFactor, show ∃ e ∈ K, T.val ⊆ e from ⟨e, he, hTe⟩,
            restrictStrictSubOf_projSub] using pos_iff_ne_zero.mpr hfactor_ne_zero
        · simp [cylFactor, hT]
      -- For each `e ∈ K`, bound `Kcard * levelKernel z (Bad_e ∩ Cact) < levelKernel z Cact`
      let Bad : ∀ e (he : e ∈ K), Set (LevelIdx m (d + 1) → (ℕ → Bool)) := fun e he ↦
        {w | (splitTowerEquiv m d).symm (z, w) ∉ projSub e ⁻¹' B e he}
      have hBad_lt : ∀ e (he : e ∈ K),
          Kcard * levelKernel m d κ z (Bad e he ∩ Cact) < levelKernel m d κ z Cact := by
        intro e he
        let p : LevelIdx m (d + 1) → Prop := fun T ↦ T.val ⊆ e
        let eqIdx : {T : LevelIdx m (d + 1) // p T} ≃ LevelIdxOf m (d + 1) e :=
          { toFun := fun T ↦ ⟨T.val.val, T.val.property, T.property⟩
            invFun := fun T ↦ ⟨⟨T.val, T.property.1⟩, T.property.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        let ePi : ({T : LevelIdx m (d + 1) // p T} → (ℕ → Bool)) ≃ᵐ
            (LevelIdxOf m (d + 1) e → (ℕ → Bool)) :=
          MeasurableEquiv.piCongrLeft (fun _ ↦ (ℕ → Bool)) eqIdx
        let A₁ : Set (LevelIdxOf m (d + 1) e → (ℕ → Bool)) :=
          (Bslice e he (projSub e z))ᶜ ∩
            cantorCyl n (fun S : LevelIdxOf m (d + 1) e ↦ b ⟨S.val, S.property.1⟩)
        let A₂ : Set (LevelIdxOf m (d + 1) e → (ℕ → Bool)) :=
          cantorCyl n (fun S : LevelIdxOf m (d + 1) e ↦ b ⟨S.val, S.property.1⟩)
        have hA₁ : MeasurableSet A₁ :=
          (hBslice_meas e he (projSub e z)).compl.inter (measurableSet_cantorCyl n _)
        have hA₂ : MeasurableSet A₂ := measurableSet_cantorCyl n _
        have hmp : MeasurePreserving ePi
            (Measure.pi fun T : {T : LevelIdx m (d + 1) // p T} ↦
              κ T.val.val (restrictStrictSub T.val.val T.val.property z))
            (coneLevelKernel m d e κ (projSub e z)) := by
          have h := MeasureTheory.measurePreserving_piCongrLeft
            (fun T : LevelIdxOf m (d + 1) e ↦ κ T.val (restrictStrictSubOf T (projSub e z))) eqIdx
          simpa [coneLevelKernel, piKernel_apply, eqIdx, ePi, restrictStrictSubOf_projSub] using h
        have hset₁ : Bad e he ∩ Cact =
            {w | (fun T : {T : LevelIdx m (d + 1) // p T} ↦ w T.val) ∈ ePi ⁻¹' A₁ ∧
              ∀ T (_ : ¬ p T), w T ∈ cylFactor T} := by
          ext w
          have hproj : projSub e ((splitTowerEquiv m d).symm (z, w)) =
              (splitConeEquiv m d e).symm
                (projSub e z, fun S : LevelIdxOf m (d + 1) e ↦ w ⟨S.val, S.property.1⟩) := by
            ext T k
            by_cases hTd : T.val.card ≤ d <;>
              simp [projSub, splitTowerEquiv_symm_apply, splitConeEquiv_symm_apply, hTd]
          have hcomp : ePi (fun T : {T : LevelIdx m (d + 1) // p T} ↦ w T.val) =
              fun S : LevelIdxOf m (d + 1) e ↦ w ⟨S.val, S.property.1⟩ := by
            ext S k; rfl
          simp only [Bad, Cact, A₁, Bslice, Set.mem_inter_iff, Set.mem_ofPred_eq,
            Set.mem_preimage, Set.mem_univ_pi, Set.mem_compl_iff, hproj, hcomp, mem_cantorCyl_iff]
          constructor
          · rintro ⟨hnotB, hall⟩
            refine ⟨⟨hnotB, fun S k ↦ ?_⟩, fun T _ ↦ hall T⟩
            have hT : ∃ e' ∈ K, S.val ⊆ e' := ⟨e, he, S.property.2⟩
            have hS := hall ⟨S.val, S.property.1⟩
            simp only [cylFactor, hT, ↓reduceIte, Set.mem_ofPred_eq] at hS
            exact hS k
          · rintro ⟨⟨hnotB, hcyl⟩, hrest⟩
            refine ⟨hnotB, fun T ↦ ?_⟩
            by_cases hTp : p T
            · have hT : ∃ e' ∈ K, T.val ⊆ e' := ⟨e, he, hTp⟩
              simpa [cylFactor, hT] using fun k ↦ hcyl ⟨T.val, T.property, hTp⟩ k
            · exact hrest T hTp
        have hset₂ : Cact =
            {w | (fun T : {T : LevelIdx m (d + 1) // p T} ↦ w T.val) ∈ ePi ⁻¹' A₂ ∧
              ∀ T (_ : ¬ p T), w T ∈ cylFactor T} := by
          ext w
          have hcomp : ePi (fun T : {T : LevelIdx m (d + 1) // p T} ↦ w T.val) =
              fun S : LevelIdxOf m (d + 1) e ↦ w ⟨S.val, S.property.1⟩ := by
            ext S k; rfl
          simp only [Cact, A₂, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, hcomp,
            mem_cantorCyl_iff]
          constructor
          · intro hall
            refine ⟨fun S k ↦ ?_, fun T _ ↦ hall T⟩
            have hT : ∃ e' ∈ K, S.val ⊆ e' := ⟨e, he, S.property.2⟩
            have hS := hall ⟨S.val, S.property.1⟩
            simp only [cylFactor, hT, ↓reduceIte, Set.mem_ofPred_eq] at hS
            exact hS k
          · rintro ⟨hcyl, hrest⟩ T
            by_cases hTp : p T
            · have hT : ∃ e' ∈ K, T.val ⊆ e' := ⟨e, he, hTp⟩
              simpa [cylFactor, hT] using fun k ↦ hcyl ⟨T.val, T.property, hTp⟩ k
            · exact hrest T hTp
        have hm₁ := pi_split_subset_measure
          (fun T : LevelIdx m (d + 1) ↦ κ T.val (restrictStrictSub T.val T.property z))
          p (ePi.measurable hA₁) (fun T _ ↦ cylFactor T) (fun T _ ↦ hcylFactor_meas T)
        have hm₂ := pi_split_subset_measure
          (fun T : LevelIdx m (d + 1) ↦ κ T.val (restrictStrictSub T.val T.property z))
          p (ePi.measurable hA₂) (fun T _ ↦ cylFactor T) (fun T _ ↦ hcylFactor_meas T)
        simp only [levelKernel, piKernel_apply, Kernel.comap_apply]
        rw [hset₁, hm₁, hset₂, hm₂,
          hmp.measure_preimage hA₁.nullMeasurableSet,
          hmp.measure_preimage hA₂.nullMeasurableSet, ← mul_assoc]
        set tail := ∏ T : {T : LevelIdx m (d + 1) // ¬ p T},
          κ T.val.val (restrictStrictSub T.val.val T.val.property z) (cylFactor T.val)
        have htail_pos : tail ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun T _ ↦ (hcylFactor_pos T.val).ne'
        have htail_top : tail ≠ ⊤ :=
          ENNReal.prod_ne_top fun T _ ↦ measure_ne_top _ _
        simpa [mul_comm tail] using ENNReal.mul_lt_mul_right htail_pos htail_top (hz e he)
      -- Union bound over `e ∈ K`
      have hunion_lt : levelKernel m d κ z ((⋃ e : {e // e ∈ K}, Bad e.val e.property) ∩ Cact) <
          levelKernel m d κ z Cact := by
        have hsub : (⋃ e : {e // e ∈ K}, Bad e.val e.property ∩ Cact) =
            (⋃ e : {e // e ∈ K}, Bad e.val e.property) ∩ Cact := (Set.iUnion_inter _ _).symm
        have hKmul : Kcard * levelKernel m d κ z ((⋃ e : {e // e ∈ K},
          Bad e.val e.property) ∩ Cact) <
            Kcard * levelKernel m d κ z Cact := by
          calc
            Kcard * levelKernel m d κ z ((⋃ e : {e // e ∈ K}, Bad e.val e.property) ∩ Cact)
              = Kcard * levelKernel m d κ z (⋃ e : {e // e ∈ K}, Bad e.val e.property ∩ Cact) := by
                rw [hsub]
            _ ≤ Kcard * ∑ e : {e // e ∈ K}, levelKernel m d κ z (Bad e.val e.property ∩ Cact) :=
                mul_le_mul_right (measure_iUnion_fintype_le _ _) Kcard
            _ = ∑ e : {e // e ∈ K}, Kcard * levelKernel m d κ z (Bad e.val e.property ∩ Cact) :=
                Finset.mul_sum _ _ _
            _ < ∑ _e : {e // e ∈ K}, levelKernel m d κ z Cact := by
                have hne_univ : (Finset.univ : Finset {e // e ∈ K}).Nonempty := by
                  rcases hKne with ⟨e₀, he₀⟩
                  exact ⟨⟨e₀, he₀⟩, Finset.mem_univ _⟩
                exact ennreal_sum_lt_sum_of_nonempty hne_univ fun e _ ↦ hBad_lt e.val e.property
            _ = Kcard * levelKernel m d κ z Cact := by
                simp [Kcard]
        exact lt_of_mul_lt_mul_left hKmul bot_le
      -- Deduce the intersection has positive measure
      intro h0
      have hcov : Cact ⊆ {w | (splitTowerEquiv m d).symm (z, w) ∈
            ⋂ (e : Finset (Fin m)) (he : e ∈ K), projSub e ⁻¹' B e he} ∪
          ((⋃ e : {e // e ∈ K}, Bad e.val e.property) ∩ Cact) := by
        intro w hw
        by_cases hall : ∀ e (he : e ∈ K), (splitTowerEquiv m d).symm (z, w) ∈ projSub e ⁻¹' B e he
        · exact Or.inl (Set.mem_iInter₂.mpr hall)
        · push Not at hall
          rcases hall with ⟨e, he, hnot⟩
          exact Or.inr ⟨Set.mem_iUnion.mpr ⟨⟨e, he⟩, hnot⟩, hw⟩
      have hle := (measure_mono (μ := levelKernel m d κ z) hcov).trans (measure_union_le _ _)
      rw [h0, zero_add] at hle
      exact not_lt_of_ge hle hunion_lt
    -- Apply induction hypothesis at level `d` to every `(n, b)`
    have hIH : ∀ p : Σ n : ℕ, LevelIdx m (d + 1) → Fin n → Bool,
        ∃ M : ∀ e ∈ K, Set (SubIdxOf m d e → (ℕ → Bool)),
          (∀ e he, MeasurableSet (M e he)) ∧
          (∀ e he, towerMeasure m κ d (projSub e ⁻¹' M e he) = 0) ∧
          (⋂ (e : Finset (Fin m)) (he : e ∈ K), projSub e ⁻¹' (W p.1 p.2 e he \ M e he)) = ∅ :=
      fun p ↦ ih (W p.1 p.2) (hW_meas p.1 p.2) (hW_null p.1 p.2)
    choose M hM_meas hM_null hM_empty using hIH
    -- Assemble the final null sets `N e he` at level `d + 1`
    let N : ∀ e (he : e ∈ K), Set (SubIdxOf m (d + 1) e → (ℕ → Bool)) := fun e he ↦
      N₁ e he ∪ ⋃ p : Σ n : ℕ, LevelIdx m (d + 1) → Fin n → Bool,
        dropLevelOf e ⁻¹' M p e he
    refine ⟨N, fun e he ↦ ?_, fun e he ↦ ?_, ?_⟩
    · refine (hN₁_meas e he).union (MeasurableSet.iUnion fun p ↦ ?_)
      exact (Measurable.of_eval fun _ ↦ measurable_pi_apply _) (hM_meas p e he)
    · have hpre : projSub e ⁻¹' N e he =
          (projSub e ⁻¹' N₁ e he) ∪
            ⋃ p : Σ n : ℕ, LevelIdx m (d + 1) → Fin n → Bool,
              dropLevel ⁻¹' (projSub e ⁻¹' M p e he) := by
        simp only [N, Set.preimage_union, Set.preimage_iUnion, Set.preimage_preimage]
        rfl
      rw [hpre]
      refine measure_union_null (hN₁_null e he) (measure_iUnion_null fun p ↦ ?_)
      rw [towerMeasure_succ_preimage_dropLevel m d κ ((measurable_projSub e) (hM_meas p e he))]
      exact hM_null p e he
    · ext u
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_sdiff, Set.mem_empty_iff_false,
        iff_false, not_forall]
      by_contra hall
      push Not at hall
      -- Every `e ∈ K` lies in `B e he \ N₁ e he`, giving `N_e` such that `n ≥ N_e` satisfies `W`
      have hex_N : ∀ e : {e // e ∈ K}, ∃ N₀ : ℕ, ∀ n ≥ N₀,
          Kcard * coneLevelKernel m d e.val κ (dropLevelOf e.val (projSub e.val u))
            ((Bslice e.val e.property (dropLevelOf e.val (projSub e.val u)))ᶜ ∩
              cantorCyl n (cantorPrefix n (topLevelOf e.val (projSub e.val u)))) <
          coneLevelKernel m d e.val κ (dropLevelOf e.val (projSub e.val u))
            (cantorCyl n (cantorPrefix n (topLevelOf e.val (projSub e.val u)))) := by
        intro e
        have hmem := hall e.val e.property
        have hnotN₁ : projSub e.val u ∉ N₁ e.val e.property := fun h ↦ hmem.2 (Or.inl h)
        simp only [N₁, Set.mem_sep_iff, hmem.1, true_and, not_forall, not_exists, not_and,
          not_le] at hnotN₁
        exact hnotN₁
      choose N₀ hN₀ using hex_N
      let n : ℕ := Finset.univ.sup N₀
      let b : LevelIdx m (d + 1) → Fin n → Bool := cantorPrefix n (topLevel u)
      let p : Σ n : ℕ, LevelIdx m (d + 1) → Fin n → Bool := ⟨n, b⟩
      have hu_mem : dropLevel u ∈
          ⋂ (e : Finset (Fin m)) (he : e ∈ K), projSub e ⁻¹' (W n b e he \ M p e he) := by
        refine Set.mem_iInter₂.mpr fun e he ↦ ⟨?_, ?_⟩
        · have hge : N₀ ⟨e, he⟩ ≤ n := Finset.le_sup (Finset.mem_univ (⟨e, he⟩ : {e // e ∈ K}))
          have hspec := hN₀ ⟨e, he⟩ n hge
          have hdrop_eq : projSub e (dropLevel u) = dropLevelOf e (projSub e u) := rfl
          have hpref_eq : (fun T : LevelIdxOf m (d + 1) e ↦ b ⟨T.val, T.property.1⟩) =
              cantorPrefix n (topLevelOf e (projSub e u)) := rfl
          simpa [W, hdrop_eq, hpref_eq] using hspec
        · intro hM
          exact (hall e he).2 (Or.inr (Set.mem_iUnion.mpr ⟨p, hM⟩))
      rw [hM_empty p] at hu_mem
      exact hu_mem

end ProbabilityTheory
