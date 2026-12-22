module

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import TauCeti.Topology.Instances.CantorSpace

import PaperLib.MeasureTheory.Constructions.Basic

/-!
# Clopen Splitting and Cylinder Measure Domination on Symbolic Spaces

This module develops two foundational measure-theoretic ingredients on one-sided symbolic sequence
spaces `ℕ → A` and binary Cantor space `ℕ → Bool`:

1. **Uniform Cylinder Vanishing and Clopen Splitting**: balanced two-way finite-set partitions
   (`MeasureTheory.exists_finset_partition_sum_le`), uniform smallness of length-$n$ cylinder
   measures for atomless finite measures (`MeasureTheory.exists_measure_wordCylinder_lt`),
   uniform-depth cylinder decomposition of clopen subsets of `ℕ → A`
   (`MeasureTheory.exists_clopen_eq_biUnion_wordCylinder`), and approximate two-way clopen
   splitting on `ℕ → Bool` (`MeasureTheory.exists_disjoint_clopen_union_measure_le`).
2. **Cylinder Order Criterion and Radon–Nikodym Supremum Bound**: global setwise measure inequality
   $\mu_1 \le \mu_2$ from `PiNat.wordCylinder` inequalities via prefix-minimal open decompositions
   and outer regularity (`MeasureTheory.measure_le_of_wordCylinder_le`), and essential supremum
   bounds $\frac{\mathrm{d}\nu}{\mathrm{d}\mu} \le c$ almost everywhere from $\nu \le c \cdot \mu$
   (`MeasureTheory.rnDeriv_le_const_of_le_smul`).

## Main declarations

- `MeasureTheory.exists_finset_partition_sum_le`,
  `MeasureTheory.exists_measure_wordCylinder_lt`,
  `MeasureTheory.exists_clopen_eq_biUnion_wordCylinder`,
  `MeasureTheory.exists_disjoint_clopen_union_measure_le`: balanced finite-set splitting, uniform
  cylinder vanishing, uniform-depth clopen cylinder decomposition, and approximate clopen splitting.
- `MeasureTheory.measure_le_of_wordCylinder_le`,
  `MeasureTheory.rnDeriv_le_const_of_le_smul`: cylinder domination criterion and almost-everywhere
  Radon–Nikodym bound from scalar measure domination.
-/

public section

open Filter Function PiNat Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section ClopenSplitting

/-- **Balanced Finite-Set Partition**: if $|F| \ge 2$, every weight satisfies $a(u) \le \delta$,
the total sum $S = \sum_{u \in F} a(u)$ is strictly positive, and $q \in [0, 1)$, then $F$ splits
into nonempty disjoint subsets $I, J \subseteq F$ covering $F$ such that
$\sum_{u \in I} a(u) \le q S + \delta$ and $\sum_{u \in J} a(u) \le (1 - q) S + \delta$. -/
theorem exists_finset_partition_sum_le {α : Type*} {F : Finset α} (hcard : 2 ≤ F.card)
    {a : α → ℝ} {δ : ℝ} (ha : ∀ u ∈ F, a u ≤ δ) (hS : 0 < ∑ u ∈ F, a u)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ I J : Finset α, Disjoint I J ∧ I ⊆ F ∧ J ⊆ F ∧
      (∀ u ∈ F, u ∈ I ∨ u ∈ J) ∧ I.Nonempty ∧ J.Nonempty ∧
      (∑ u ∈ I, a u) ≤ q * (∑ u ∈ F, a u) + δ ∧
      (∑ u ∈ J, a u) ≤ (1 - q) * (∑ u ∈ F, a u) + δ := by
  classical
  let m := F.card
  let e : Fin m ≃ F := F.equivFin.symm
  let b : ℕ → ℝ := fun j ↦ if h : j < m then a (e ⟨j, h⟩).val else 0
  have hb_le : ∀ j < m, b j ≤ δ := fun j hj ↦ by
    simp only [b, hj, ↓reduceDIte]; exact ha (e ⟨j, hj⟩).val (e ⟨j, hj⟩).property
  let S := ∑ u ∈ F, a u
  have hS_eq : (∑ j ∈ Finset.range m, b j) = S := by
    rw [← Fin.sum_univ_eq_sum_range]
    have h1 : (∑ j : Fin m, b j.val) = ∑ j : Fin m, a (e j).val :=
      Finset.sum_congr rfl fun j _ ↦ by simp [b, j.isLt]
    rw [h1, Equiv.sum_comp e (fun x : F ↦ a x.val), Finset.univ_eq_attach, Finset.sum_attach]
  have hb0_mem : 0 < m := by omega
  by_cases h0 : q * S < b 0
  · let u₀ := (e ⟨0, hb0_mem⟩).val
    have hu₀ : u₀ ∈ F := (e ⟨0, hb0_mem⟩).property
    have hbu₀ : b 0 = a u₀ := by simp [b, hb0_mem, u₀]
    have hIS : ({u₀} : Finset α) ⊆ F := Finset.singleton_subset_iff.mpr hu₀
    refine ⟨{u₀}, F \ {u₀}, Finset.disjoint_sdiff, hIS, Finset.sdiff_subset,
      fun u hu ↦ by by_cases h : u = u₀ <;> simp [hu, h],
      Finset.singleton_nonempty u₀, ?_, ?_, ?_⟩
    · refine ⟨(e ⟨1, by omega⟩).val, Finset.mem_sdiff.mpr ⟨(e ⟨1, by omega⟩).property, ?_⟩⟩
      rw [Finset.mem_singleton]; intro heq
      have hinj := e.injective (Subtype.ext heq)
      have hval : (1 : ℕ) = 0 := congr_arg Fin.val hinj
      omega
    · rw [Finset.sum_singleton, ← hbu₀]
      linarith [mul_nonneg hq0 hS.le, hb_le 0 hb0_mem]
    · have hsum_sdiff : (∑ u ∈ F \ {u₀}, a u) + a u₀ = S := by
        simpa using Finset.sum_sdiff hIS (f := a)
      linarith [lt_of_le_of_lt (mul_nonneg hq0 hS.le) (h0.trans_le (hb_le 0 hb0_mem)), hbu₀]
  · push Not at h0
    have hex : ∃ r : ℕ, r ≤ m ∧ q * S < ∑ j ∈ Finset.range r, b j :=
      ⟨m, le_rfl, by rw [hS_eq]; nlinarith⟩
    let r := Nat.find hex
    have hr_spec : r ≤ m ∧ q * S < ∑ j ∈ Finset.range r, b j := Nat.find_spec hex
    have hr_ne_zero : r ≠ 0 := fun hr0 ↦ by
      have hspec0 := hr_spec.2
      rw [hr0, Finset.range_zero, Finset.sum_empty] at hspec0
      linarith [mul_nonneg hq0 hS.le]
    have hr_ne_one : r ≠ 1 := fun hr1 ↦ by
      have hspec1 := hr_spec.2
      rw [hr1, Finset.range_one, Finset.sum_singleton] at hspec1
      linarith
    let k := r - 1
    have hk_pos : 1 ≤ k := by omega
    have hk_lt_m : k < m := by omega
    have hr_eq : r = k + 1 := by omega
    have hk_le : (∑ j ∈ Finset.range k, b j) ≤ q * S := by
      by_contra hgt; push Not at hgt
      exact Nat.find_min hex (show k < r by omega) ⟨hk_lt_m.le, hgt⟩
    have hsum_succ : (∑ j ∈ Finset.range r, b j) = (∑ j ∈ Finset.range k, b j) + b k := by
      rw [hr_eq, Finset.sum_range_succ]
    let fk : Fin k ↪ α := ⟨fun i ↦ (e ⟨i.val, lt_trans i.isLt hk_lt_m⟩).val, fun i₁ i₂ hi ↦ by
      have hinj : (⟨i₁.val, lt_trans i₁.isLt hk_lt_m⟩ : Fin m) =
          ⟨i₂.val, lt_trans i₂.isLt hk_lt_m⟩ :=
        e.injective (Subtype.ext hi)
      exact Fin.ext (congr_arg (Fin.val : Fin m → ℕ) hinj)⟩
    let I : Finset α := Finset.univ.map fk
    have hI_sub : I ⊆ F := fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩; exact
          (e ⟨i.val, lt_trans i.isLt hk_lt_m⟩).property
    have hI_sum : (∑ u ∈ I, a u) = ∑ j ∈ Finset.range k, b j := by
      rw [Finset.sum_map, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change a (e ⟨i.val, lt_trans i.isLt hk_lt_m⟩).val = b i.val
        simp only [b, lt_trans i.isLt hk_lt_m, ↓reduceDIte]
    have hsum_sdiff : (∑ u ∈ F \ I, a u) + ∑ u ∈ I, a u = S :=
      Finset.sum_sdiff hI_sub (f := a)
    refine ⟨I, F \ I, Finset.disjoint_sdiff, hI_sub, Finset.sdiff_subset,
      fun u hu ↦ by by_cases h : u ∈ I <;> simp [hu, h],
      ⟨fk ⟨0, hk_pos⟩, Finset.mem_map.mpr ⟨⟨0, hk_pos⟩, Finset.mem_univ _, rfl⟩⟩, ?_,
      by rw [hI_sum]; linarith [(by linarith [hr_spec.2] : 0 < b k).trans_le (hb_le k hk_lt_m)],
      by linarith [hb_le k hk_lt_m, hr_spec.2, hI_sum]⟩
    refine ⟨(e ⟨k, hk_lt_m⟩).val, Finset.mem_sdiff.mpr ⟨(e ⟨k, hk_lt_m⟩).property, fun hmem ↦ ?_⟩⟩
    rcases Finset.mem_map.mp hmem with ⟨i, _, hi⟩
    have hinj := e.injective (Subtype.ext hi)
    exact absurd (congr_arg Fin.val hinj) (ne_of_lt i.isLt)

/-- **Uniform Cylinder Vanishing**: for any atomless finite measure $\rho$ on `ℕ → A` over a finite
discrete alphabet $A$ and any $\varepsilon > 0$, there exists $n \in \mathbb{N}$ such that every
length-$n$ word $w$ satisfies $\rho([w]) < \varepsilon$. -/
theorem exists_measure_wordCylinder_lt {A : Type*} [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (ρ : Measure (ℕ → A)) [IsFiniteMeasure ρ] [NullSingletonClass ρ]
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ w : List A, w.length = n → ρ (wordCylinder w) < ε := by
  rcases isEmpty_or_nonempty A with hA_empty | hA_ne
  · refine ⟨1, fun w hw ↦ ?_⟩
    cases w with
    | nil => simp at hw
    | cons a _ => exact (IsEmpty.false a).elim
  · cases nonempty_fintype A
    by_contra hnot
    push Not at hnot
    let K : ℕ → Set (ℕ → A) := fun n ↦
      ⋃ (f : Fin n → A) (_ : ε ≤ ρ (wordCylinder (List.ofFn f))), wordCylinder (List.ofFn f)
    have hK_nonempty : ∀ n, (K n).Nonempty := fun n ↦ by
      obtain ⟨w, hw_len, hw_ge⟩ := hnot n
      let f : Fin n → A := fun i ↦ w[i.val]'(by rw [hw_len]; exact i.isLt)
      have hwf : List.ofFn f = w := List.ext_getElem (by simp [hw_len]) fun _ _ _ ↦ by simp [f]
      obtain ⟨x, hx⟩ := wordCylinder_nonempty (List.ofFn f)
      exact ⟨x, mem_iUnion₂.mpr ⟨f, by rwa [hwf], hx⟩⟩
    have hK_closed : ∀ n, IsClosed (K n) := fun n ↦ isClosed_iUnion_of_finite fun f ↦ by
      by_cases hf : ε ≤ ρ (wordCylinder (List.ofFn f)) <;> simp [hf, isClosed_wordCylinder]
    have hK_anti : ∀ n, K (n + 1) ⊆ K n := fun n x hx ↦ by
      rcases mem_iUnion₂.mp hx with ⟨f, hf_ge, hxf⟩
      have hpref : List.ofFn (fun i : Fin n ↦ f i.castSucc) <+: List.ofFn f := by
        rw [List.ofFn_succ', List.concat_eq_append]; exact List.prefix_append _ _
      exact mem_iUnion₂.mpr ⟨_, hf_ge.trans (measure_mono hpref.wordCylinder_subset),
        hpref.wordCylinder_subset hxf⟩
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      K hK_anti hK_nonempty
      (isCompact_univ.of_isClosed_subset (hK_closed 0) (subset_univ _)) hK_closed
    let C : ℕ → Set (ℕ → A) := fun n ↦ wordCylinder (List.ofFn fun i : Fin n ↦ z i)
    have hz_ge : ∀ n, ε ≤ ρ (C n) := fun n ↦ by
      rcases mem_iUnion₂.mp (mem_iInter.mp hz n) with ⟨f, hf_ge, hzf⟩
      have hf_eq : (List.ofFn fun i : Fin n ↦ z i) = List.ofFn f :=
        List.ext_getElem (by simp) fun i _ hi ↦ by
          rw [List.getElem_ofFn, mem_wordCylinder_iff.mp hzf i hi]
      dsimp only [C]
      rwa [hf_eq]
    have hC_anti : Antitone C := antitone_nat_of_succ_le fun n x hx ↦
      mem_wordCylinder_iff.mpr fun i hi ↦ by
        rw [List.length_ofFn] at hi
        have hx' := mem_wordCylinder_iff.mp hx i
          (by rw [List.length_ofFn]; exact Nat.lt_succ_of_lt hi)
        rw [List.getElem_ofFn] at hx' ⊢
        exact hx'
    have hC_inter : (⋂ n, C n) = {z} := by
      ext x; simp only [C, mem_iInter, mem_wordCylinder_iff, List.length_ofFn, mem_singleton_iff]
      refine ⟨fun h ↦ funext fun k ↦ ?_, fun h n i hi ↦ by subst h; simp⟩
      have hk := h (k + 1) k (Nat.lt_succ_self k)
      rwa [List.getElem_ofFn] at hk
    have htend : Tendsto (fun n ↦ ρ (C n)) atTop (𝓝 (ρ {z})) := by
      rw [← hC_inter]
      exact tendsto_measure_iInter_atTop
        (fun _ ↦ (measurableSet_wordCylinder _).nullMeasurableSet) hC_anti ⟨0, measure_ne_top ρ _⟩
    have hle_zero : ε ≤ ρ {z} := ge_of_tendsto htend (Eventually.of_forall hz_ge)
    rw [measure_singleton] at hle_zero
    exact not_lt_of_ge hle_zero hε

private lemma pairwise_disjoint_wordCylinder_ofFn {A : Type*} {N : ℕ} (S : Set (Fin N → A)) :
    S.Pairwise fun f g ↦ Disjoint (wordCylinder (List.ofFn f)) (wordCylinder (List.ofFn g)) := by
  intro f _ g _ hfg
  refine disjoint_left.mpr fun z hzf hzg ↦ hfg (funext fun i ↦ ?_)
  have h1 := mem_wordCylinder_iff.mp hzf i.val (by simp [i.isLt])
  have h2 := mem_wordCylinder_iff.mp hzg i.val (by simp [i.isLt])
  simpa using h1.symm.trans h2

/-- **Uniform-Depth Clopen Decomposition**: every clopen subset $E \subseteq (\mathbb{N} \to A)$
over a finite discrete alphabet $A$ is the disjoint union of the length-$N_0$ cylinders
`wordCylinder (List.ofFn f)` ($f : \mathrm{Fin}\, N_0 \to A$) contained in $E$, for some common
depth $N_0 \in \mathbb{N}$. -/
theorem exists_clopen_eq_biUnion_wordCylinder {A : Type*} [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] {E : Set (ℕ → A)} (hE : IsClopen E) :
    ∃ (N₀ : ℕ) (S : Finset (Fin N₀ → A)),
      (∀ f ∈ S, wordCylinder (List.ofFn f) ⊆ E) ∧
      (Set.Pairwise (S : Set (Fin N₀ → A))
        fun f g ↦ Disjoint (wordCylinder (List.ofFn f)) (wordCylinder (List.ofFn g))) ∧
      E = ⋃ f ∈ S, wordCylinder (List.ofFn f) := by
  classical
  cases nonempty_fintype A
  have hE_compact : IsCompact E := isCompact_univ.of_isClosed_subset hE.1 (subset_univ _)
  choose n_of hn_sub using fun x (hx : x ∈ E) ↦ exists_prefix_wordCylinder_subset_of_isOpen hE.2 hx
  let U : E → Set (ℕ → A) :=
      fun x ↦ wordCylinder (List.ofFn fun i : Fin (n_of x.val x.property) ↦ x.val i)
  obtain ⟨F, hF_cov⟩ := hE_compact.elim_finite_subcover U (fun _ ↦ isOpen_wordCylinder _)
    (fun x hx ↦ mem_iUnion.mpr
      ⟨⟨x, hx⟩, mem_wordCylinder_iff.mpr fun _ _ ↦ by rw [List.getElem_ofFn]⟩)
  let N₀ := F.sup fun x : E ↦ n_of x.val x.property
  let S : Finset (Fin N₀ → A) := Finset.univ.filter fun f ↦ wordCylinder (List.ofFn f) ⊆ E
  refine ⟨N₀, S, fun f hf ↦ (Finset.mem_filter.mp hf).2,
    pairwise_disjoint_wordCylinder_ofFn _, ?_⟩
  refine Subset.antisymm (fun z hz ↦ ?_) (iUnion₂_subset fun f hf ↦ (Finset.mem_filter.mp hf).2)
  rcases mem_iUnion₂.mp (hF_cov hz) with ⟨x, hxF, hzx⟩
  let f : Fin N₀ → A := fun i ↦ z i.val
  have hnx_le : n_of x.val x.property ≤ N₀ := Finset.le_sup (f :=
      fun y : E ↦ n_of y.val y.property) hxF
  have hcyl_sub : wordCylinder (List.ofFn f) ⊆ E := fun y hy ↦ hn_sub x.val x.property <|
    mem_wordCylinder_iff.mpr fun i hi ↦ by
      rw [List.length_ofFn] at hi
      have hyi := mem_wordCylinder_iff.mp hy i
        (by rw [List.length_ofFn]; exact lt_of_lt_of_le hi hnx_le)
      have hzi := mem_wordCylinder_iff.mp hzx i (by rw [List.length_ofFn]; exact hi)
      rw [List.getElem_ofFn] at hyi hzi ⊢
      exact hyi.trans hzi
  exact mem_iUnion₂.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hcyl_sub⟩,
    mem_wordCylinder_iff.mpr fun _ _ ↦ by rw [List.getElem_ofFn]⟩

private lemma exists_clopen_eq_biUnion_wordCylinder_ge {A : Type*} [Finite A] [Nontrivial A]
    [TopologicalSpace A] [DiscreteTopology A] {E : Set (ℕ → A)} (hE : IsClopen E)
    (hEn : E.Nonempty) (M : ℕ) :
    ∃ (N : ℕ) (S : Finset (Fin N → A)),
      M ≤ N ∧ 2 ≤ S.card ∧
      (∀ f ∈ S, wordCylinder (List.ofFn f) ⊆ E) ∧
      (Set.Pairwise (S : Set (Fin N → A))
        fun f g ↦ Disjoint (wordCylinder (List.ofFn f)) (wordCylinder (List.ofFn g))) ∧
      E = ⋃ f ∈ S, wordCylinder (List.ofFn f) := by
  classical
  cases nonempty_fintype A
  obtain ⟨N₀, S₀, _, _, hE_eq₀⟩ := exists_clopen_eq_biUnion_wordCylinder hE
  let N := max (max N₀ M) (N₀ + 1)
  have hMN : M ≤ N := (le_max_right N₀ M).trans (le_max_left _ _)
  have hN₀_lt : N₀ < N := lt_of_lt_of_le (Nat.lt_succ_self N₀) (le_max_right _ _)
  let S : Finset (Fin N → A) := Finset.univ.filter fun f ↦ wordCylinder (List.ofFn f) ⊆ E
  have hE_eq : E = ⋃ f ∈ S, wordCylinder (List.ofFn f) := by
    refine Subset.antisymm (fun z hz ↦ ?_)
      (iUnion₂_subset fun f hf ↦ (Finset.mem_filter.mp hf).2)
    rw [hE_eq₀] at hz
    rcases mem_iUnion₂.mp hz with ⟨f₀, hf₀S, hzf₀⟩
    let f : Fin N → A := fun i ↦ z i.val
    have hsub : wordCylinder (List.ofFn f) ⊆ E := fun y hy ↦ by
      rw [hE_eq₀]
      refine mem_iUnion₂.mpr ⟨f₀, hf₀S, mem_wordCylinder_iff.mpr fun i hi ↦ ?_⟩
      rw [List.length_ofFn] at hi
      have hyi := mem_wordCylinder_iff.mp hy i (by rw [List.length_ofFn]; exact lt_trans hi hN₀_lt)
      have hzi := mem_wordCylinder_iff.mp hzf₀ i (by rw [List.length_ofFn]; exact hi)
      rw [List.getElem_ofFn] at hyi hzi ⊢
      exact hyi.trans hzi
    exact mem_iUnion₂.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hsub⟩,
      mem_wordCylinder_iff.mpr fun _ _ ↦ by rw [List.getElem_ofFn]⟩
  have hcard : 2 ≤ S.card := by
    obtain ⟨z, hzE⟩ := hEn
    rw [hE_eq₀] at hzE
    rcases mem_iUnion₂.mp hzE with ⟨f₀, hf₀S, _⟩
    obtain ⟨a₁, a₂, ha_ne⟩ := exists_pair_ne A
    let mk_ext (a : A) : Fin N → A := fun i ↦ if h : i.val < N₀ then f₀ ⟨i.val, h⟩ else a
    have hmem_S (a : A) : mk_ext a ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy ↦ by
        rw [hE_eq₀]
        refine mem_iUnion₂.mpr ⟨f₀, hf₀S, mem_wordCylinder_iff.mpr fun i hi ↦ ?_⟩
        rw [List.length_ofFn] at hi
        have hyi := mem_wordCylinder_iff.mp hy i
          (by rw [List.length_ofFn]; exact lt_trans hi hN₀_lt)
        rw [List.getElem_ofFn] at hyi ⊢
        simpa [mk_ext, hi] using hyi⟩
    have hne_ext : mk_ext a₁ ≠ mk_ext a₂ := fun heq ↦ ha_ne <| by
      simpa [mk_ext] using congr_fun heq ⟨N₀, hN₀_lt⟩
    exact Finset.one_lt_card.mpr ⟨mk_ext a₁, hmem_S a₁, mk_ext a₂, hmem_S a₂, hne_ext⟩
  exact ⟨N, S, hMN, hcard, fun f hf ↦ (Finset.mem_filter.mp hf).2,
    pairwise_disjoint_wordCylinder_ofFn _, hE_eq⟩

private lemma split_biUnion_wordCylinder_props {A : Type*} [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] {N : ℕ} {S I J : Finset (Fin N → A)}
    (hdIJ : Disjoint I J) (hIS : I ⊆ S) (hJS : J ⊆ S) (hcov : ∀ f ∈ S, f ∈ I ∨ f ∈ J)
    (hI_ne : I.Nonempty) (hJ_ne : J.Nonempty)
    {E : Set (ℕ → A)} (hE_eq : E = ⋃ f ∈ S, wordCylinder (List.ofFn f))
    (hS_disj : Set.Pairwise (S : Set (Fin N → A))
      fun f g ↦ Disjoint (wordCylinder (List.ofFn f)) (wordCylinder (List.ofFn g))) :
    let E₀ := ⋃ f ∈ I, wordCylinder (List.ofFn f)
    let E₁ := ⋃ f ∈ J, wordCylinder (List.ofFn f)
    IsClopen E₀ ∧ IsClopen E₁ ∧ E₀.Nonempty ∧ E₁.Nonempty ∧
      Disjoint E₀ E₁ ∧ E₀ ∪ E₁ = E := by
  refine ⟨isClopen_biUnion_finset fun _ _ ↦ isClopen_wordCylinder _,
    isClopen_biUnion_finset fun _ _ ↦ isClopen_wordCylinder _, ?_, ?_, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := hI_ne
    obtain ⟨x, hx⟩ := wordCylinder_nonempty (List.ofFn f)
    exact ⟨x, mem_iUnion₂.mpr ⟨f, hf, hx⟩⟩
  · obtain ⟨f, hf⟩ := hJ_ne
    obtain ⟨x, hx⟩ := wordCylinder_nonempty (List.ofFn f)
    exact ⟨x, mem_iUnion₂.mpr ⟨f, hf, hx⟩⟩
  · refine disjoint_left.mpr fun x hx0 hx1 ↦ ?_
    rcases mem_iUnion₂.mp hx0 with ⟨f, hfI, hxf⟩
    rcases mem_iUnion₂.mp hx1 with ⟨g, hgJ, hxg⟩
    exact disjoint_left.mp (hS_disj (hIS hfI) (hJS hgJ)
      (fun heq ↦ Finset.disjoint_left.mp hdIJ hfI (heq ▸ hgJ))) hxf hxg
  · refine Subset.antisymm (union_subset ?_ ?_) (fun x hx ↦ ?_)
    · rw [hE_eq]; exact biUnion_subset_biUnion_left hIS
    · rw [hE_eq]; exact biUnion_subset_biUnion_left hJS
    · rw [hE_eq] at hx
      rcases mem_iUnion₂.mp hx with ⟨f, hfS, hxf⟩
      rcases hcov f hfS with hfI | hfJ
      · exact Or.inl (mem_iUnion₂.mpr ⟨f, hfI, hxf⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨f, hfJ, hxf⟩)

/-- **Approximate Two-Way Clopen Splitting**: for an atomless finite Borel measure $\rho$ on
`ℕ → Bool`, any nonempty clopen set $E$, any $q \in [0, 1)$, and any $\varepsilon > 0$, there exist
nonempty disjoint clopen subsets $E_0, E_1$ with $E_0 \cup E_1 = E$ such that
$\rho(E_0) \le q \rho(E) + \varepsilon$ and $\rho(E_1) \le (1 - q) \rho(E) + \varepsilon$
(expressed via finite real measures `ρ.real`). -/
theorem exists_disjoint_clopen_union_measure_le
    (ρ : Measure (ℕ → Bool)) [IsFiniteMeasure ρ] [NullSingletonClass ρ]
    {E : Set (ℕ → Bool)} (hE : IsClopen E) (hEn : E.Nonempty)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ E₀ E₁ : Set (ℕ → Bool),
      IsClopen E₀ ∧ IsClopen E₁ ∧ E₀.Nonempty ∧ E₁.Nonempty ∧
      Disjoint E₀ E₁ ∧ E₀ ∪ E₁ = E ∧
      ρ.real E₀ ≤ q * ρ.real E + ε ∧ ρ.real E₁ ≤ (1 - q) * ρ.real E + ε := by
  classical
  obtain ⟨N₁, hN₁⟩ := exists_measure_wordCylinder_lt ρ (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨N, S, hN₁_le, hS_card, _, hS_disj, hE_eq⟩ :=
    exists_clopen_eq_biUnion_wordCylinder_ge hE hEn N₁
  have hcyl_le : ∀ f ∈ S, ρ.real (wordCylinder (List.ofFn f)) ≤ ε := fun f _ ↦ by
    let f₁ : Fin N₁ → Bool := fun i ↦ f ⟨i.val, lt_of_lt_of_le i.isLt hN₁_le⟩
    have hpref : List.ofFn f₁ <+: List.ofFn f :=
      List.prefix_iff_eq_take.mpr <| List.ext_getElem (by simp [hN₁_le]) fun i hi _ ↦ by
        rw [List.length_ofFn] at hi; simp [f₁]
    have hlt := lt_of_le_of_lt (measure_mono hpref.wordCylinder_subset)
      (hN₁ (List.ofFn f₁) List.length_ofFn)
    exact ENNReal.toReal_le_of_le_ofReal hε.le hlt.le
  have hsum_real : ∀ T : Finset (Fin N → Bool), T ⊆ S →
      ρ.real (⋃ f ∈ T, wordCylinder (List.ofFn f)) =
        ∑ f ∈ T, ρ.real (wordCylinder (List.ofFn f)) := fun T hTS ↦ by
    rw [Measure.real, measure_biUnion_finset (hS_disj.mono hTS)
      (fun _ _ ↦ measurableSet_wordCylinder _),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top ρ _)]
    rfl
  have hE_sum : ρ.real E = ∑ f ∈ S, ρ.real (wordCylinder (List.ofFn f)) := by
    rw [hE_eq, hsum_real S Subset.rfl]
  by_cases hpos : 0 < ρ.real E
  · rw [hE_sum] at hpos
    obtain ⟨I, J, hdIJ, hIS, hJS, hcov, hI_ne, hJ_ne, hI_le, hJ_le⟩ :=
      exists_finset_partition_sum_le hS_card hcyl_le hpos hq0 hq1
    obtain ⟨h0c, h1c, h0n, h1n, hd, hu⟩ :=
      split_biUnion_wordCylinder_props hdIJ hIS hJS hcov hI_ne hJ_ne hE_eq hS_disj
    exact ⟨_, _, h0c, h1c, h0n, h1n, hd, hu,
      by rwa [hsum_real I hIS, hE_sum],
      by rwa [hsum_real J hJS, hE_sum]⟩
  · have hE_zero : ρ.real E = 0 := le_antisymm (le_of_not_gt hpos) measureReal_nonneg
    obtain ⟨f₀, hf₀S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hIS : ({f₀} : Finset (Fin N → Bool)) ⊆ S := Finset.singleton_subset_iff.mpr hf₀S
    have hSI_ne : (S \ {f₀}).Nonempty := Finset.card_pos.mp <| by
      rw [Finset.card_sdiff_of_subset hIS, Finset.card_singleton]; omega
    obtain ⟨h0c, h1c, h0n, h1n, hd, hu⟩ :=
      split_biUnion_wordCylinder_props Finset.disjoint_sdiff hIS Finset.sdiff_subset
        (fun f hf ↦ by by_cases h : f = f₀ <;> simp [hf, h])
        (Finset.singleton_nonempty f₀) hSI_ne hE_eq hS_disj
    have h0_le : ρ.real (⋃ f ∈ ({f₀} : Finset _), wordCylinder (List.ofFn f)) ≤ 0 := by
      rw [← hE_zero, ← hu]; exact measureReal_mono subset_union_left (hu ▸ measure_ne_top ρ E)
    have h1_le : ρ.real (⋃ f ∈ S \ {f₀}, wordCylinder (List.ofFn f)) ≤ 0 := by
      rw [← hE_zero, ← hu]; exact measureReal_mono subset_union_right (hu ▸ measure_ne_top ρ E)
    exact ⟨_, _, h0c, h1c, h0n, h1n, hd, hu,
      by rw [hE_zero]; linarith, by rw [hE_zero]; linarith⟩

end ClopenSplitting

section CylinderDomination

/-- **Cylinder Order Criterion**: if $\mu_1, \mu_2$ are finite Borel measures on `ℕ → A` over a
countable discrete Borel alphabet $A$ and $\mu_1([w]) \le \mu_2([w])$ for every finite word
$w \in A^{<\mathbb{N}}$, then $\mu_1 \le \mu_2$ on all subsets of `ℕ → A`. -/
theorem measure_le_of_wordCylinder_le {A : Type*} [Countable A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {μ₁ μ₂ : Measure (ℕ → A)} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hcyl : ∀ w : List A, μ₁ (wordCylinder w) ≤ μ₂ (wordCylinder w)) :
    μ₁ ≤ μ₂ := by
  classical
  have h_open : ∀ U : Set (ℕ → A), IsOpen U → μ₁ U ≤ μ₂ U := fun U hU ↦ by
    let M_U : Set (List A) :=
      {w : List A | wordCylinder w ⊆ U ∧ ∀ k < w.length, ¬ wordCylinder (w.take k) ⊆ U}
    have h_disj : Pairwise (Disjoint on fun w : M_U ↦ wordCylinder w.val) := by
      rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hne
      refine disjoint_left.mpr fun z hz₁ hz₂ ↦ hne (Subtype.ext ?_)
      rcases prefix_or_prefix_of_mem_wordCylinder hz₁ hz₂ with h12 | h21
      · rcases lt_or_ge w₁.length w₂.length with hlt | hge
        · exact False.elim <| hw₂.2 w₁.length hlt
            ((List.prefix_iff_eq_take.mp h12).symm ▸ hw₁.1)
        · exact h12.eq_of_length_le hge
      · rcases lt_or_ge w₂.length w₁.length with hlt | hge
        · exact False.elim <| hw₁.2 w₂.length hlt
            ((List.prefix_iff_eq_take.mp h21).symm ▸ hw₂.1)
        · exact (h21.eq_of_length_le hge).symm
    have h_union : (⋃ w : M_U, wordCylinder w.val) = U := by
      refine Subset.antisymm (iUnion_subset fun w ↦ w.property.1) fun z hz ↦ ?_
      have hex := exists_prefix_wordCylinder_subset_of_isOpen hU hz
      let n₀ := Nat.find hex
      let w₀ : List A := List.ofFn fun i : Fin n₀ ↦ z i
      have hw₀_min : ∀ k < w₀.length, ¬ wordCylinder (w₀.take k) ⊆ U := fun k hk ↦ by
        rw [List.length_ofFn] at hk
        have htake : w₀.take k = List.ofFn fun i : Fin k ↦ z i :=
          List.ext_getElem (by simp [w₀, hk.le]) fun i hi _ ↦ by
            rw [List.length_take, List.length_ofFn, min_eq_left hk.le] at hi
            simp [w₀]
        rw [htake]
        exact Nat.find_min hex (show k < Nat.find hex from hk)
      exact mem_iUnion.mpr ⟨⟨w₀, Nat.find_spec hex, hw₀_min⟩,
        mem_wordCylinder_iff.mpr fun _ _ ↦ by rw [List.getElem_ofFn]⟩
    have : Countable M_U := Subtype.countable
    rw [← h_union, measure_iUnion h_disj (fun w ↦ measurableSet_wordCylinder w.val),
      measure_iUnion h_disj (fun w ↦ measurableSet_wordCylinder w.val)]
    exact tsum_le_tsum fun w : M_U ↦ hcyl w.val
  intro E
  rw [Set.measure_eq_iInf_isOpen E μ₁, Set.measure_eq_iInf_isOpen E μ₂]
  exact iInf₂_mono fun U _ ↦ iInf_mono fun hU ↦ h_open U hU

/-- **Radon–Nikodym Essential Supremum Bound**: if $\mu$ is a $\sigma$-finite measure, $\nu$ is a
measure satisfying $\nu \le c \cdot \mu$ for $c \in \mathbb{R}_{\ge 0}$, then $\nu \ll \mu$ and
$\frac{\mathrm{d}\nu}{\mathrm{d}\mu} \le c$ $\mu$-almost everywhere. -/
theorem rnDeriv_le_const_of_le_smul {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [SigmaFinite μ] {c : ℝ≥0} (hle : ν ≤ c • μ) :
    ν ≪ μ ∧ ν.rnDeriv μ ≤ᵐ[μ] fun _ ↦ (c : ℝ≥0∞) := by
  have hac : ν ≪ μ := Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦
    nonpos_iff_eq_zero.mp ((hle s).trans (by simp [hs0]))
  refine ⟨hac, ae_le_of_forall_setLIntegral_le_of_sigmaFinite (ν.measurable_rnDeriv μ)
    fun s _ _ ↦ ?_⟩
  calc
    ∫⁻ x in s, ν.rnDeriv μ x ∂μ ≤ ν s := Measure.setLIntegral_rnDeriv_le s
    _ ≤ (c • μ) s := hle s
    _ = ∫⁻ _ in s, (c : ℝ≥0∞) ∂μ := by simp

end CylinderDomination

end MeasureTheory
