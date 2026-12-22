module

public import PaperLib.MeasureTheory.Constructions.CoanalyticSet

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.ContinuousMap.Basic
import TauCeti.MeasureTheory.Constructions.Polish.Analytic

/-!
# Novikov's Countable Separation Theorem and Projection-Analytic Sets

This module proves Novikov's generalized countable Borel separation theorem for countable families
of analytic subsets with empty intersection in Hausdorff spaces whose open sets are measurable,
together with its dual coanalytic covering theorem. It then develops projection-analytic
($\boldsymbol{\Sigma}^1_1$) and projection-coanalytic ($\boldsymbol{\Pi}^1_1$) subsets of
measurable and standard Borel spaces, establishes their equivalence with topological analytic and
coanalytic sets on Polish spaces and upgraded standard Borel spaces, proves full Borel closure,
Lusin separation, Souslin's theorem, and Novikov countable separation on standard Borel spaces,
and supplies domain-authentic positive and negative witnesses on $\mathbb{R}$.

## Main declarations

- `PaperLib.MeasureTheory.AreCountablyBorelSeparated`,
  `PaperLib.MeasureTheory.areCountablyBorelSeparated_update_iUnion`,
  `PaperLib.MeasureTheory.AnalyticSet.exists_measurableSet_iInter_eq_empty`,
  `PaperLib.MeasureTheory.IsCoanalyticSet.exists_measurableSet_iUnion_eq_univ`:
  countable Borel separation of set families, single-slot countable-union stability, Novikov's
  countable separation theorem for analytic sets, and its coanalytic covering dual.
- `PaperLib.MeasureTheory.IsBorelAnalytic`, `PaperLib.MeasureTheory.IsBorelCoanalytic`,
  `PaperLib.MeasureTheory.isBorelAnalytic_iff_exists_isClosed_fst_image`,
  `PaperLib.MeasureTheory.isBorelAnalytic_polish_tfae`,
  `PaperLib.MeasureTheory.isBorelAnalytic_iff_analyticSet`,
  `PaperLib.MeasureTheory.isBorelCoanalytic_iff_isCoanalyticSet`,
  `PaperLib.MeasureTheory.isBorelAnalytic_iff_upgradeStandardBorel`,
  `PaperLib.MeasureTheory.MeasurableSet.isBorelAnalytic_fst_image`:
  projection-analytic and projection-coanalytic subsets of measurable spaces, bridges to closed
  projections on $X \times \mathbb{N}^{\mathbb{N}}$, `MeasureTheory.AnalyticSet`, and
  `MeasureTheory.IsCoanalyticSet`, and universe-polymorphic projections on standard Borel spaces.
- `PaperLib.MeasureTheory.MeasurableSet.isBorelAnalytic`,
  `PaperLib.MeasureTheory.IsBorelAnalytic.union`,
  `PaperLib.MeasureTheory.IsBorelAnalytic.inter`,
  `PaperLib.MeasureTheory.IsBorelAnalytic.iUnion`,
  `PaperLib.MeasureTheory.IsBorelAnalytic.iInter`,
  `PaperLib.MeasureTheory.IsBorelAnalytic.prod`,
  `PaperLib.MeasureTheory.IsBorelCoanalytic.prod`,
  `PaperLib.MeasureTheory.IsBorelAnalytic.image`,
  `PaperLib.MeasureTheory.IsBorelAnalytic.preimage`,
  `PaperLib.MeasureTheory.MeasurableEmbedding.isBorelAnalytic_image_iff`,
  `PaperLib.MeasureTheory.MeasurableEmbedding.isBorelCoanalytic_image_iff`,
  `PaperLib.MeasureTheory.IsBorelAnalytic.measurablySeparable`,
  `PaperLib.MeasureTheory.IsBorelAnalytic.exists_measurableSet_subset_of_isBorelCoanalytic`,
  `PaperLib.MeasureTheory.measurableSet_iff_isBorelAnalytic_and_isBorelCoanalytic`,
  `PaperLib.MeasureTheory.IsBorelAnalytic.exists_measurableSet_iInter_eq_empty`,
  `PaperLib.MeasureTheory.IsBorelCoanalytic.exists_measurableSet_iUnion_eq_univ`:
  closure properties, Lusin separation, Souslin's theorem, and Novikov countable separation on
  standard Borel spaces.
- `PaperLib.MeasureTheory.areCountablyBorelSeparated_Ioo_inv_real`,
  `PaperLib.MeasureTheory.finite_inter_Ioo_inv_nonempty_real`,
  `PaperLib.MeasureTheory.exists_measurableSet_subset_Iio_iUnion_eq_univ_real`,
  `PaperLib.MeasureTheory.IsBorelAnalytic.mk_le_continuum`,
  `PaperLib.MeasureTheory.exists_not_isBorelAnalytic_real`,
  `PaperLib.MeasureTheory.exists_not_isBorelAnalytic_and_not_isBorelCoanalytic_real`,
  `PaperLib.MeasureTheory.isBorelAnalytic_Icc_real`,
  `PaperLib.MeasureTheory.isBorelCoanalytic_Iic_real`,
  `PaperLib.MeasureTheory.not_exists_superset_iInter_eq_empty_Icc_real`:
  continuum cardinality upper bound, existence of subsets of $\mathbb{R}$ neither analytic nor
  coanalytic, and positive and negative interval witnesses on $\mathbb{R}$.

## References

* Eugenio Clerico, *Borel selection of dominating hyperplanes*, arXiv:2603.19973 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory Set Function

section NovikovCountableSeparation

/-- A family $(E_i)_{i \in \iota}$ of subsets of a measurable space $X$ is *countably
Borel-separated* if there exist measurable supersets $D_i \supseteq E_i$ whose intersection
$\bigcap_{i \in \iota} D_i$ is empty. -/
@[expose]
def AreCountablyBorelSeparated {X ι : Type*} [MeasurableSpace X] (E : ι → Set X) : Prop :=
  ∃ D : ι → Set X, (∀ i, MeasurableSet (D i)) ∧ (∀ i, E i ⊆ D i) ∧ (⋂ i, D i) = ∅

/-- Definitional formula for `PaperLib.MeasureTheory.AreCountablyBorelSeparated`. -/
lemma areCountablyBorelSeparated_def {X ι : Type*} [MeasurableSpace X] (E : ι → Set X) :
    AreCountablyBorelSeparated E =
      (∃ D : ι → Set X, (∀ i, MeasurableSet (D i)) ∧ (∀ i, E i ⊆ D i) ∧ (⋂ i, D i) = ∅) :=
  rfl

/-- Characterization of `PaperLib.MeasureTheory.AreCountablyBorelSeparated` via measurable supersets
with empty intersection. -/
@[grind =]
lemma areCountablyBorelSeparated_iff {X ι : Type*} [MeasurableSpace X] {E : ι → Set X} :
    AreCountablyBorelSeparated E ↔
      ∃ D : ι → Set X, (∀ i, MeasurableSet (D i)) ∧ (∀ i, E i ⊆ D i) ∧ (⋂ i, D i) = ∅ :=
  Iff.rfl

/-- **Single-slot countable-union lemma for countable Borel separation**: if replacing the $k$-th
set of a family $S : \iota \to \mathcal{P}(X)$ by $T_m$ yields a countably Borel-separated family
for every $m$ in a countable index type $\kappa$, then replacing the $k$-th set of $S$ by
$\bigcup_{m \in \kappa} T_m$ also yields a countably Borel-separated family. -/
theorem areCountablyBorelSeparated_update_iUnion {X ι κ : Type*} [MeasurableSpace X]
    [DecidableEq ι] [Countable κ] {S : ι → Set X} {k : ι} {T : κ → Set X}
    (h : ∀ m : κ, AreCountablyBorelSeparated (Function.update S k (T m))) :
    AreCountablyBorelSeparated (Function.update S k (⋃ m, T m)) := by
  choose D hD_meas hD_sub hD_empty using h
  refine ⟨fun i ↦ if i = k then ⋃ m, D m k else ⋂ m, D m i, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs
    · exact MeasurableSet.iUnion fun m ↦ hD_meas m k
    · exact MeasurableSet.iInter fun m ↦ hD_meas m i
  · intro i
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte, Function.update_self]
      refine iUnion_subset fun m ↦ subset_iUnion_of_subset m ?_
      simpa using hD_sub m i
    · simp only [hik, ↓reduceIte, Function.update_of_ne hik]
      exact subset_iInter fun m ↦ by simpa [hik] using hD_sub m i
  · refine subset_empty_iff.mp fun x hx ↦ ?_
    have hxk : x ∈ ⋃ m, D m k := by simpa using mem_iInter.mp hx k
    rcases mem_iUnion.mp hxk with ⟨m, hxm⟩
    have hx_all : x ∈ ⋂ i, D m i := by
      refine mem_iInter.mpr fun i ↦ ?_
      by_cases hik : i = k
      · exact hik ▸ hxm
      · have hxi : x ∈ ⋂ m', D m' i := by simpa [hik] using mem_iInter.mp hx i
        exact mem_iInter.mp hxi m
    rwa [hD_empty m] at hx_all

private lemma exists_nat_nat_range_of_analyticSet_nonempty {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : AnalyticSet s) (hne : s.Nonempty) :
    ∃ f : (ℕ → ℕ) → X, Continuous f ∧ Set.range f = s := by
  obtain ⟨β, tβ, hpol, g, hg_cont, rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp hs
  let _ : TopologicalSpace β := tβ
  rcases hne with ⟨_, x₀, rfl⟩
  have hneβ : Nonempty β := ⟨x₀⟩
  obtain ⟨φ, hφ_cont, hφ_surj⟩ := @PolishSpace.exists_nat_nat_continuous_surjective β tβ hpol hneβ
  exact ⟨g ∘ φ, hg_cont.comp hφ_cont, hφ_surj.range_comp g⟩

private lemma exists_cylinder_update_not_areCountablyBorelSeparated {X : Type*}
    [MeasurableSpace X] (f : ℕ → (ℕ → ℕ) → X) (α : ℕ → ℕ → ℕ) (L : ℕ → ℕ) (k : ℕ)
    (hcur : ¬ AreCountablyBorelSeparated (fun n ↦ f n '' PiNat.cylinder (α n) (L n))) :
    ∃ m : ℕ, ¬ AreCountablyBorelSeparated
      (fun n ↦ f n '' PiNat.cylinder
        (Function.update α k (Function.update (α k) (L k) m) n)
        (Function.update L k (L k + 1) n)) := by
  by_contra h_all
  push Not at h_all
  let S : ℕ → Set X := fun n ↦ f n '' PiNat.cylinder (α n) (L n)
  let T : ℕ → Set X := fun m ↦ f k '' PiNat.cylinder (Function.update (α k) (L k) m) (L k + 1)
  have hupd : ∀ m : ℕ, AreCountablyBorelSeparated (Function.update S k (T m)) := fun m ↦ by
    convert h_all m using 2 with n
    by_cases hnk : n = k
    · subst hnk; simp [T]
    · simp [S, hnk]
  have hunion := areCountablyBorelSeparated_update_iUnion hupd
  have hTeq : (⋃ m, T m) = S k := by
    dsimp only [T, S]
    rw [← image_iUnion, PiNat.iUnion_cylinder_update (E := fun _ ↦ ℕ)]
  rw [hTeq, Function.update_eq_self] at hunion
  exact hcur hunion

private lemma exists_baire_branches_not_areCountablyBorelSeparated {X : Type*}
    [MeasurableSpace X] (f : ℕ → (ℕ → ℕ) → X)
    (hnot : ¬ AreCountablyBorelSeparated (fun n ↦ Set.range (f n))) :
    ∃ (x : ℕ → ℕ → ℕ) (L : ℕ → ℕ → ℕ),
      (∀ t, ¬ AreCountablyBorelSeparated (fun n ↦ f n '' PiNat.cylinder (x n) (L t n))) ∧
      ∀ n₀ N₀ N₁, ∃ t, N₀ ≤ L t 0 ∧ N₁ ≤ L t n₀ := by
  let State := {p : (ℕ → ℕ → ℕ) × (ℕ → ℕ) //
    ¬ AreCountablyBorelSeparated (fun n ↦ f n '' PiNat.cylinder (p.1 n) (p.2 n))}
  have h0 : ¬ AreCountablyBorelSeparated (fun n ↦ f n '' PiNat.cylinder (fun _ ↦ 0) 0) := by
    simpa [PiNat.cylinder_zero, image_univ] using hnot
  let state₀ : State := ⟨(fun _ _ ↦ 0, fun _ ↦ 0), h0⟩
  let step (t : ℕ) (p : State) : State :=
    let k := (Nat.unpair t).1
    let hex := exists_cylinder_update_not_areCountablyBorelSeparated f p.val.1 p.val.2 k p.property
    ⟨(Function.update p.val.1 k (Function.update (p.val.1 k) (p.val.2 k) (Classical.choose hex)),
      Function.update p.val.2 k (p.val.2 k + 1)), Classical.choose_spec hex⟩
  let state : ℕ → State := fun t ↦ Nat.rec state₀ step t
  let α : ℕ → ℕ → ℕ → ℕ := fun t ↦ (state t).val.1
  let L : ℕ → ℕ → ℕ := fun t ↦ (state t).val.2
  have hL_mono : ∀ n, Monotone (fun t ↦ L t n) := fun n ↦
    monotone_nat_of_le_succ fun t ↦ by
      change L t n ≤ Function.update (L t) (Nat.unpair t).1 (L t (Nat.unpair t).1 + 1) n
      by_cases hnk : n = (Nat.unpair t).1 <;> simp [hnk]
  have hL_unbdd : ∀ k M : ℕ, ∃ t : ℕ, M ≤ L t k := fun k M ↦ by
    induction M with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ M ih =>
      rcases ih with ⟨t₀, ht₀⟩
      let t₁ := Nat.pair k t₀
      have ht₀₁ : L t₀ k ≤ L t₁ k := hL_mono k (Nat.right_le_pair k t₀)
      have hstep_k : L (t₁ + 1) k = L t₁ k + 1 := by
        change Function.update (L t₁) (Nat.unpair t₁).1 (L t₁ (Nat.unpair t₁).1 + 1) k = L t₁ k + 1
        simp [t₁, Nat.unpair_pair]
      exact ⟨t₁ + 1, by omega⟩
  have hα_step : ∀ t n, α (t + 1) n ∈ PiNat.cylinder (α t n) (L t n) := fun t n ↦ by
    change Function.update (α t) (Nat.unpair t).1
      (Function.update (α t (Nat.unpair t).1) (L t (Nat.unpair t).1) _) n ∈
      PiNat.cylinder (α t n) (L t n)
    by_cases hnk : n = (Nat.unpair t).1
    · subst hnk; simpa using PiNat.update_mem_cylinder _ _ _
    · simp [hnk]
  have hα_le : ∀ {t₁ t₂} (_ : t₁ ≤ t₂) (n : ℕ),
      α t₂ n ∈ PiNat.cylinder (α t₁ n) (L t₁ n) := by
    intro t₁ t₂ h n
    induction h with
    | refl => exact PiNat.self_mem_cylinder _ _
    | step h ih =>
      have hsub := PiNat.cylinder_anti (α _ n) (hL_mono n h) (hα_step _ n)
      rwa [PiNat.mem_cylinder_iff_eq.mp ih] at hsub
  choose timeFn htime using hL_unbdd
  let x : ℕ → ℕ → ℕ := fun n i ↦ α (timeFn n (i + 1)) n i
  have hx_mem : ∀ t n, x n ∈ PiNat.cylinder (α t n) (L t n) := fun t n ↦
    PiNat.mem_cylinder_iff.mpr fun i hi ↦ by
      have hs1 := PiNat.mem_cylinder_iff.mp (hα_le (le_max_left t (timeFn n (i + 1))) n) i hi
      have hs2 := PiNat.mem_cylinder_iff.mp (hα_le (le_max_right t (timeFn n (i + 1))) n) i
        (Nat.lt_of_succ_le (htime n (i + 1)))
      exact hs2.symm.trans hs1
  refine ⟨x, L, fun t ↦ ?_, fun n₀ N₀ N₁ ↦ ⟨max (timeFn 0 N₀) (timeFn n₀ N₁),
    (htime 0 N₀).trans (hL_mono 0 (le_max_left _ _)),
    (htime n₀ N₁).trans (hL_mono n₀ (le_max_right _ _))⟩⟩
  have heq : (fun n ↦ f n '' PiNat.cylinder (x n) (L t n)) =
      fun n ↦ f n '' PiNat.cylinder (α t n) (L t n) :=
    funext fun n ↦ by rw [PiNat.mem_cylinder_iff_eq.mp (hx_mem t n)]
  exact heq ▸ (state t).property

private lemma exists_measurableSet_nat_iInter_eq_empty {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] {E : ℕ → Set X}
    (hE : ∀ n, AnalyticSet (E n)) (hempty : (⋂ n, E n) = ∅) :
    AreCountablyBorelSeparated E := by
  by_cases hex : ∃ n₀, E n₀ = ∅
  · rcases hex with ⟨n₀, hn₀⟩
    refine ⟨fun n ↦ if n = n₀ then ∅ else Set.univ, fun n ↦ ?_, fun n ↦ ?_,
      subset_empty_iff.mp ((iInter_subset _ n₀).trans (by simp))⟩
    · dsimp only; split_ifs; exacts [MeasurableSet.empty, MeasurableSet.univ]
    · by_cases h : n = n₀
      · subst h; simp [hn₀]
      · simp [h]
  · push Not at hex
    choose f hf_cont hf_range using fun n ↦
      exists_nat_nat_range_of_analyticSet_nonempty (hE n) (hex n)
    by_contra hnot
    obtain ⟨x, L, hnot_cyl, hL_ge⟩ :=
      exists_baire_branches_not_areCountablyBorelSeparated f (by simpa only [hf_range] using hnot)
    have hne_all : ∃ n₀, f n₀ (x n₀) ≠ f 0 (x 0) := by
      by_contra hall; push Not at hall
      have hmem : f 0 (x 0) ∈ ⋂ n, E n := mem_iInter.mpr fun n ↦ by
        rw [← hf_range n, ← hall n]; exact mem_range_self _
      exact notMem_empty _ (hempty ▸ hmem)
    rcases hne_all with ⟨n₀, hn₀⟩
    have hn₀_ne : n₀ ≠ 0 := fun h ↦ hn₀ (h ▸ rfl)
    obtain ⟨U, V, hU_open, hV_open, hxU, hxV, hUV⟩ := t2_separation hn₀.symm
    obtain ⟨_, ⟨y₀, N₀, rfl⟩, hxy₀, hU_sub⟩ :=
      (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ ℕ).exists_subset_of_mem_open hxU
        ((hf_cont 0).isOpen_preimage _ hU_open)
    rw [← PiNat.mem_cylinder_iff_eq.mp hxy₀] at hU_sub
    obtain ⟨_, ⟨y₁, N₁, rfl⟩, hxy₁, hV_sub⟩ :=
      (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ ℕ).exists_subset_of_mem_open hxV
        ((hf_cont n₀).isOpen_preimage _ hV_open)
    rw [← PiNat.mem_cylinder_iff_eq.mp hxy₁] at hV_sub
    obtain ⟨t, hL0, hLn₀⟩ := hL_ge n₀ N₀ N₁
    refine hnot_cyl t ⟨fun n ↦ if n = 0 then U else if n = n₀ then V else Set.univ,
      ?_, ?_, ?_⟩
    · intro n; dsimp only; split_ifs
      exacts [hU_open.measurableSet, hV_open.measurableSet, MeasurableSet.univ]
    · intro n
      by_cases hn0 : n = 0
      · subst hn0; simp only [↓reduceIte, image_subset_iff]
        exact (PiNat.cylinder_anti (x 0) hL0).trans hU_sub
      · by_cases hnn₀ : n = n₀
        · subst hnn₀; simp only [hn0, ↓reduceIte, image_subset_iff]
          exact (PiNat.cylinder_anti (x n) hLn₀).trans hV_sub
        · simp [hn0, hnn₀]
    · refine subset_empty_iff.mp fun z hz ↦ ?_
      have hzU : z ∈ U := by simpa using mem_iInter.mp hz 0
      have hzV : z ∈ V := by simpa [hn₀_ne] using mem_iInter.mp hz n₀
      exact disjoint_left.mp hUV hzU hzV

/-- **Novikov's generalized countable Borel separation theorem**: if $(E_i)_{i \in \iota}$ is a
countable family of analytic subsets of a Hausdorff topological space $X$ whose open sets are
measurable, and $\bigcap_{i \in \iota} E_i = \emptyset$, then there exist measurable subsets
$D_i \subseteq X$ such that $E_i \subseteq D_i$ for every $i \in \iota$ and
$\bigcap_{i \in \iota} D_i = \emptyset$. -/
theorem AnalyticSet.exists_measurableSet_iInter_eq_empty
    {X ι : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [Countable ι] {E : ι → Set X}
    (hE : ∀ i, AnalyticSet (E i)) (hempty : (⋂ i, E i) = ∅) :
    ∃ D : ι → Set X, (∀ i, MeasurableSet (D i)) ∧ (∀ i, E i ⊆ D i) ∧ (⋂ i, D i) = ∅ := by
  rcases isEmpty_or_nonempty ι with _ | _
  · refine ⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, fun _ ↦ subset_univ _, ?_⟩
    rw [iInter_of_empty] at hempty ⊢
    exact hempty
  · obtain ⟨g, hg⟩ := exists_surjective_nat ι
    have hempty' : (⋂ n : ℕ, E (g n)) = ∅ := by rwa [hg.iInter_comp]
    obtain ⟨D₀, hD₀_meas, hD₀_sub, hD₀_empty⟩ :=
      exists_measurableSet_nat_iInter_eq_empty (fun n ↦ hE (g n)) hempty'
    refine ⟨fun i ↦ ⋂ n : {n : ℕ // g n = i}, D₀ n.val, ?_, ?_, ?_⟩
    · exact fun i ↦ MeasurableSet.iInter fun n ↦ hD₀_meas n.val
    · exact fun i ↦ subset_iInter fun ⟨n, hn⟩ ↦ hn ▸ hD₀_sub n
    · refine subset_empty_iff.mp ?_
      rw [← hD₀_empty]
      intro x hx
      refine mem_iInter.mpr fun n ↦ ?_
      exact mem_iInter.mp (mem_iInter.mp hx (g n)) ⟨n, rfl⟩

/-- Bundled form of Novikov's countable separation theorem using
`PaperLib.MeasureTheory.AreCountablyBorelSeparated`. -/
theorem AnalyticSet.areCountablyBorelSeparated
    {X ι : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [Countable ι] {E : ι → Set X}
    (hE : ∀ i, AnalyticSet (E i)) (hempty : (⋂ i, E i) = ∅) :
    AreCountablyBorelSeparated E :=
  AnalyticSet.exists_measurableSet_iInter_eq_empty hE hempty

/-- **Dual Novikov coanalytic covering theorem**: if $(A_i)_{i \in \iota}$ is a countable family
of coanalytic subsets of a Hausdorff topological space $X$ whose open sets are measurable, and
$\bigcup_{i \in \iota} A_i = X$, then there exist measurable subsets $B_i \subseteq A_i$ whose
union $\bigcup_{i \in \iota} B_i$ equals $X$. -/
theorem IsCoanalyticSet.exists_measurableSet_iUnion_eq_univ
    {X ι : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [Countable ι] {A : ι → Set X}
    (hA : ∀ i, IsCoanalyticSet (A i)) (hcover : (⋃ i, A i) = Set.univ) :
    ∃ B : ι → Set X, (∀ i, MeasurableSet (B i)) ∧ (∀ i, B i ⊆ A i) ∧ (⋃ i, B i) = Set.univ := by
  have hempty : (⋂ i, (A i)ᶜ) = ∅ := by
    rw [← compl_iUnion, hcover, compl_univ]
  obtain ⟨D, hD_meas, hAD, hD_empty⟩ :=
    AnalyticSet.exists_measurableSet_iInter_eq_empty (fun i ↦ (hA i).analyticSet_compl) hempty
  refine ⟨fun i ↦ (D i)ᶜ, fun i ↦ (hD_meas i).compl, fun i ↦ compl_subset_comm.mp (hAD i), ?_⟩
  rw [← compl_iInter, hD_empty, compl_empty]

end NovikovCountableSeparation

section StandardBorelAnalytic

/-- A subset $A \subseteq X$ of a measurable space $X$ is *projection-analytic* (or
*Borel-analytic*, $\boldsymbol{\Sigma}^1_1$) if there exist a standard Borel space $Z$ in `Type`
and a measurable subset $B \subseteq X \times Z$ whose first-coordinate projection is $A$. -/
@[expose]
def IsBorelAnalytic {X : Type*} [MeasurableSpace X] (A : Set X) : Prop :=
  ∃ (Z : Type) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z)
    (B : Set (X × Z)), MeasurableSet B ∧ Prod.fst '' B = A

/-- Definitional formula for `PaperLib.MeasureTheory.IsBorelAnalytic`. -/
lemma isBorelAnalytic_def {X : Type*} [MeasurableSpace X] (A : Set X) :
    IsBorelAnalytic A =
      (∃ (Z : Type) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z)
        (B : Set (X × Z)), MeasurableSet B ∧ Prod.fst '' B = A) :=
  rfl

/-- Characterization of `PaperLib.MeasureTheory.IsBorelAnalytic` via measurable subsets of products
with a standard Borel space in `Type`. -/
@[grind =]
lemma isBorelAnalytic_iff {X : Type*} [MeasurableSpace X] {A : Set X} :
    IsBorelAnalytic A ↔
      ∃ (Z : Type) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z)
        (B : Set (X × Z)), MeasurableSet B ∧ Prod.fst '' B = A :=
  Iff.rfl

/-- A subset $C \subseteq X$ of a measurable space $X$ is *projection-coanalytic* (or
*Borel-coanalytic*, $\boldsymbol{\Pi}^1_1$) if its complement $X \setminus C$ is
projection-analytic. -/
@[expose]
def IsBorelCoanalytic {X : Type*} [MeasurableSpace X] (C : Set X) : Prop :=
  IsBorelAnalytic Cᶜ

/-- Definitional formula for `PaperLib.MeasureTheory.IsBorelCoanalytic`. -/
lemma isBorelCoanalytic_def {X : Type*} [MeasurableSpace X] (C : Set X) :
    IsBorelCoanalytic C = IsBorelAnalytic Cᶜ :=
  rfl

/-- A subset $C \subseteq X$ is projection-coanalytic if and only if its complement $C^c$ is
projection-analytic. -/
@[simp, grind =]
lemma isBorelCoanalytic_iff {X : Type*} [MeasurableSpace X] {C : Set X} :
    IsBorelCoanalytic C ↔ IsBorelAnalytic Cᶜ :=
  Iff.rfl

/-- If $C \subseteq X$ is projection-coanalytic, then its complement $C^c$ is
projection-analytic. -/
lemma IsBorelCoanalytic.isBorelAnalytic_compl {X : Type*} [MeasurableSpace X] {C : Set X}
    (hC : IsBorelCoanalytic C) : IsBorelAnalytic Cᶜ :=
  hC

/-- If $A \subseteq X$ is projection-analytic, then its complement $A^c$ is
projection-coanalytic. -/
lemma isBorelCoanalytic_compl_of_isBorelAnalytic {X : Type*} [MeasurableSpace X] {A : Set X}
    (hA : IsBorelAnalytic A) : IsBorelCoanalytic Aᶜ := by
  simpa [IsBorelCoanalytic] using hA

/-- The complement $C^c$ is projection-coanalytic if and only if $C$ is projection-analytic. -/
@[grind =]
lemma isBorelCoanalytic_compl_iff {X : Type*} [MeasurableSpace X] {C : Set X} :
    IsBorelCoanalytic Cᶜ ↔ IsBorelAnalytic C := by
  rw [isBorelCoanalytic_iff, compl_compl]

/-- In any measurable space $X$, every measurable subset $A \subseteq X$ is projection-analytic. -/
theorem MeasurableSet.isBorelAnalytic {X : Type*} [MeasurableSpace X] {A : Set X}
    (hA : MeasurableSet A) : IsBorelAnalytic A := by
  refine ⟨PUnit, inferInstance, inferInstance, A ×ˢ Set.univ,
    hA.prod _root_.MeasurableSet.univ, ?_⟩
  ext x
  simp

/-- In any measurable space $X$, the empty subset $\emptyset \subseteq X$ is
projection-analytic. -/
theorem IsBorelAnalytic.empty {X : Type*} [MeasurableSpace X] : IsBorelAnalytic (∅ : Set X) :=
  MeasurableSet.isBorelAnalytic _root_.MeasurableSet.empty

/-- In any measurable space $X$, the full space $X$ is projection-analytic. -/
theorem IsBorelAnalytic.univ {X : Type*} [MeasurableSpace X] :
    IsBorelAnalytic (Set.univ : Set X) :=
  MeasurableSet.isBorelAnalytic _root_.MeasurableSet.univ

/-- In any measurable space $X$, every measurable subset $C \subseteq X$ is
projection-coanalytic. -/
theorem MeasurableSet.isBorelCoanalytic {X : Type*} [MeasurableSpace X] {C : Set X}
    (hC : MeasurableSet C) : IsBorelCoanalytic C :=
  MeasurableSet.isBorelAnalytic hC.compl

/-- In any measurable space $X$, the empty subset $\emptyset \subseteq X$ is
projection-coanalytic. -/
theorem IsBorelCoanalytic.empty {X : Type*} [MeasurableSpace X] :
    IsBorelCoanalytic (∅ : Set X) :=
  MeasurableSet.isBorelCoanalytic _root_.MeasurableSet.empty

/-- In any measurable space $X$, the full space $X$ is projection-coanalytic. -/
theorem IsBorelCoanalytic.univ {X : Type*} [MeasurableSpace X] :
    IsBorelCoanalytic (Set.univ : Set X) :=
  MeasurableSet.isBorelCoanalytic _root_.MeasurableSet.univ

/-- In a Polish space $X$ equipped with its Borel $\sigma$-algebra, a subset $A \subseteq X$ is
projection-analytic if and only if it is topologically analytic (`MeasureTheory.AnalyticSet`). -/
theorem isBorelAnalytic_iff_analyticSet {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set X} :
    IsBorelAnalytic A ↔ AnalyticSet A := by
  constructor
  · rintro ⟨Z, mZ, hSBZ, B, hB_meas, rfl⟩
    let _ : MeasurableSpace Z := mZ
    let uZ := @upgradeStandardBorel Z mZ hSBZ
    let _ : TopologicalSpace Z := uZ.toTopologicalSpace
    have hBZ : BorelSpace Z := uZ.toBorelSpace
    have hPZ : PolishSpace Z := uZ.toPolishSpace
    exact hB_meas.analyticSet.image_of_continuous continuous_fst
  · intro hA
    by_cases hne : A.Nonempty
    · obtain ⟨f, hf_cont, hf_range⟩ := exists_nat_nat_range_of_analyticSet_nonempty hA hne
      refine ⟨ℕ → ℕ, inferInstance, inferInstance, {p : X × (ℕ → ℕ) | p.1 = f p.2}, ?_, ?_⟩
      · exact (isClosed_eq continuous_fst (hf_cont.comp continuous_snd)).measurableSet
      · ext x
        simp [← hf_range, eq_comm]
    · rw [not_nonempty_iff_eq_empty.mp hne]
      exact IsBorelAnalytic.empty

/-- In a Polish Borel space $X$, $A \subseteq X$ is projection-analytic iff $A = \mathrm{fst}(F)$
for some closed subset $F \subseteq X \times \mathbb{N}^{\mathbb{N}}$. -/
theorem isBorelAnalytic_iff_exists_isClosed_fst_image {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {A : Set X} :
    IsBorelAnalytic A ↔ ∃ F : Set (X × (ℕ → ℕ)), IsClosed F ∧ Prod.fst '' F = A := by
  refine ⟨fun hA ↦ ?_, fun ⟨F, hF_closed, hF_img⟩ ↦
    ⟨ℕ → ℕ, inferInstance, inferInstance, F, hF_closed.measurableSet, hF_img⟩⟩
  by_cases hne : A.Nonempty
  · obtain ⟨f, hf_cont, hf_range⟩ :=
      exists_nat_nat_range_of_analyticSet_nonempty (isBorelAnalytic_iff_analyticSet.mp hA) hne
    refine ⟨{p : X × (ℕ → ℕ) | p.1 = f p.2},
      isClosed_eq continuous_fst (hf_cont.comp continuous_snd), ?_⟩
    ext x; simp [← hf_range, eq_comm]
  · rw [not_nonempty_iff_eq_empty.mp hne]
    exact ⟨∅, isClosed_empty, image_empty Prod.fst⟩

/-- Three-way Polish equivalence for projection-analytic sets: `IsBorelAnalytic A`, closed
projection from $X \times \mathbb{N}^{\mathbb{N}}$, and topological `AnalyticSet A`. -/
theorem isBorelAnalytic_polish_tfae {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (A : Set X) :
    List.TFAE [IsBorelAnalytic A,
      ∃ F : Set (X × (ℕ → ℕ)), IsClosed F ∧ Prod.fst '' F = A,
      AnalyticSet A] := by
  tfae_have 1 ↔ 2 := isBorelAnalytic_iff_exists_isClosed_fst_image
  tfae_have 1 ↔ 3 := isBorelAnalytic_iff_analyticSet
  tfae_finish

/-- In a Polish space $X$ equipped with its Borel $\sigma$-algebra, a subset $C \subseteq X$ is
projection-coanalytic if and only if it is topologically coanalytic
(`MeasureTheory.IsCoanalyticSet`). -/
theorem isBorelCoanalytic_iff_isCoanalyticSet {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {C : Set X} :
    IsBorelCoanalytic C ↔ IsCoanalyticSet C := by
  rw [isBorelCoanalytic_iff, isCoanalyticSet_iff, isBorelAnalytic_iff_analyticSet]

/-- On a standard Borel space $X$, a subset $A \subseteq X$ is projection-analytic if and only if
it is analytic with respect to the Polish topology provided by `upgradeStandardBorel X`. -/
theorem isBorelAnalytic_iff_upgradeStandardBorel {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {A : Set X} :
    IsBorelAnalytic A ↔ @AnalyticSet X (upgradeStandardBorel X).toTopologicalSpace A := by
  let uX := upgradeStandardBorel X
  let _ : TopologicalSpace X := uX.toTopologicalSpace
  have hBX : BorelSpace X := uX.toBorelSpace
  have hPX : PolishSpace X := uX.toPolishSpace
  exact isBorelAnalytic_iff_analyticSet

/-- On a standard Borel space $X$, a subset $C \subseteq X$ is projection-coanalytic if and only
if it is coanalytic with respect to the Polish topology provided by `upgradeStandardBorel X`. -/
theorem isBorelCoanalytic_iff_upgradeStandardBorel {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {C : Set X} :
    IsBorelCoanalytic C ↔ @IsCoanalyticSet X (upgradeStandardBorel X).toTopologicalSpace C := by
  rw [isBorelCoanalytic_iff, isBorelAnalytic_iff_upgradeStandardBorel]
  exact (@isCoanalyticSet_iff X (upgradeStandardBorel X).toTopologicalSpace C).symm

/-- **Universe-polymorphic projection**: if $X$ and $Z$ are standard Borel spaces (in arbitrary
universes) and $B \subseteq X \times Z$ is measurable, then $\mathrm{fst}(B) \subseteq X$ is
projection-analytic. -/
theorem MeasurableSet.isBorelAnalytic_fst_image
    {X Z : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Z] [StandardBorelSpace Z] {B : Set (X × Z)}
    (hB : MeasurableSet B) : IsBorelAnalytic (Prod.fst '' B) := by
  let uX := upgradeStandardBorel X
  let _ : TopologicalSpace X := uX.toTopologicalSpace
  have hBX : BorelSpace X := uX.toBorelSpace
  have hPX : PolishSpace X := uX.toPolishSpace
  let uZ := upgradeStandardBorel Z
  let _ : TopologicalSpace Z := uZ.toTopologicalSpace
  have hBZ : BorelSpace Z := uZ.toBorelSpace
  have hPZ : PolishSpace Z := uZ.toPolishSpace
  exact isBorelAnalytic_iff_analyticSet.mpr
    (hB.analyticSet.image_of_continuous continuous_fst)

/-- On a standard Borel space $X$, a countable union of projection-analytic subsets is
projection-analytic. -/
theorem IsBorelAnalytic.iUnion {X ι : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Countable ι] {A : ι → Set X} (hA : ∀ i, IsBorelAnalytic (A i)) :
    IsBorelAnalytic (⋃ i, A i) := by
  rw [isBorelAnalytic_iff_upgradeStandardBorel]
  exact @AnalyticSet.iUnion X ι (upgradeStandardBorel X).toTopologicalSpace _ A
    fun i ↦ isBorelAnalytic_iff_upgradeStandardBorel.mp (hA i)

/-- On a standard Borel space $X$, the union of two projection-analytic subsets is
projection-analytic. -/
theorem IsBorelAnalytic.union {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {A B : Set X} (hA : IsBorelAnalytic A) (hB : IsBorelAnalytic B) :
    IsBorelAnalytic (A ∪ B) := by
  rw [union_eq_iUnion]
  exact IsBorelAnalytic.iUnion (Bool.forall_bool.mpr ⟨hB, hA⟩)

/-- On a standard Borel space $X$, a countable intersection of projection-analytic subsets is
projection-analytic. -/
theorem IsBorelAnalytic.iInter {X ι : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Countable ι] {A : ι → Set X} (hA : ∀ i, IsBorelAnalytic (A i)) :
    IsBorelAnalytic (⋂ i, A i) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [iInter_of_empty]
    exact IsBorelAnalytic.univ
  · let uX := upgradeStandardBorel X
    let _ : TopologicalSpace X := uX.toTopologicalSpace
    have hPX : PolishSpace X := uX.toPolishSpace
    rw [isBorelAnalytic_iff_upgradeStandardBorel]
    exact AnalyticSet.iInter fun i ↦ isBorelAnalytic_iff_upgradeStandardBorel.mp (hA i)

/-- On a standard Borel space $X$, the intersection of two projection-analytic subsets is
projection-analytic. -/
theorem IsBorelAnalytic.inter {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {A B : Set X} (hA : IsBorelAnalytic A) (hB : IsBorelAnalytic B) :
    IsBorelAnalytic (A ∩ B) := by
  rw [inter_eq_iInter]
  exact IsBorelAnalytic.iInter (Bool.forall_bool.mpr ⟨hB, hA⟩)

/-- If $X$ and $Y$ are standard Borel spaces, the product $A \times B \subseteq X \times Y$ of
two projection-analytic subsets is projection-analytic. -/
theorem IsBorelAnalytic.prod {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {A : Set X} {B : Set Y}
    (hA : IsBorelAnalytic A) (hB : IsBorelAnalytic B) :
    IsBorelAnalytic (A ×ˢ B) := by
  rcases hA with ⟨Z₁, mZ₁, hSB₁, B₁, hB₁_meas, rfl⟩
  rcases hB with ⟨Z₂, mZ₂, hSB₂, B₂, hB₂_meas, rfl⟩
  let _ : MeasurableSpace Z₁ := mZ₁
  let _ : MeasurableSpace Z₂ := mZ₂
  have hprod : MeasurableSet
      ((fun p : (X × Y) × (Z₁ × Z₂) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) ⁻¹' (B₁ ×ˢ B₂)) := by
    refine (hB₁_meas.prod hB₂_meas).preimage ?_
    exact ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have himg : Prod.fst ''
      ((fun p : (X × Y) × (Z₁ × Z₂) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) ⁻¹' (B₁ ×ˢ B₂)) =
      (Prod.fst '' B₁) ×ˢ (Prod.fst '' B₂) := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨⟨x', y'⟩, ⟨z₁, z₂⟩⟩, ⟨h₁, h₂⟩, hxy⟩
      cases hxy
      exact ⟨⟨(x, z₁), h₁, rfl⟩, ⟨(y, z₂), h₂, rfl⟩⟩
    · rintro ⟨⟨⟨x', z₁⟩, h₁, rfl⟩, ⟨⟨y', z₂⟩, h₂, rfl⟩⟩
      exact ⟨⟨(x', y'), (z₁, z₂)⟩, ⟨h₁, h₂⟩, rfl⟩
  rw [← himg]
  exact MeasurableSet.isBorelAnalytic_fst_image hprod

/-- On a standard Borel space $X$, the union of two projection-coanalytic subsets is
projection-coanalytic. -/
theorem IsBorelCoanalytic.union {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {A B : Set X} (hA : IsBorelCoanalytic A) (hB : IsBorelCoanalytic B) :
    IsBorelCoanalytic (A ∪ B) := by
  rw [isBorelCoanalytic_iff, compl_union]
  exact hA.isBorelAnalytic_compl.inter hB.isBorelAnalytic_compl

/-- On a standard Borel space $X$, the intersection of two projection-coanalytic subsets is
projection-coanalytic. -/
theorem IsBorelCoanalytic.inter {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {A B : Set X} (hA : IsBorelCoanalytic A) (hB : IsBorelCoanalytic B) :
    IsBorelCoanalytic (A ∩ B) := by
  rw [isBorelCoanalytic_iff, compl_inter]
  exact hA.isBorelAnalytic_compl.union hB.isBorelAnalytic_compl

/-- On a standard Borel space $X$, a countable union of projection-coanalytic subsets is
projection-coanalytic. -/
theorem IsBorelCoanalytic.iUnion {X ι : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Countable ι] {A : ι → Set X} (hA : ∀ i, IsBorelCoanalytic (A i)) :
    IsBorelCoanalytic (⋃ i, A i) := by
  rw [isBorelCoanalytic_iff, compl_iUnion]
  exact IsBorelAnalytic.iInter fun i ↦ (hA i).isBorelAnalytic_compl

/-- On a standard Borel space $X$, a countable intersection of projection-coanalytic subsets is
projection-coanalytic. -/
theorem IsBorelCoanalytic.iInter {X ι : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Countable ι] {A : ι → Set X} (hA : ∀ i, IsBorelCoanalytic (A i)) :
    IsBorelCoanalytic (⋂ i, A i) := by
  rw [isBorelCoanalytic_iff, compl_iInter]
  exact IsBorelAnalytic.iUnion fun i ↦ (hA i).isBorelAnalytic_compl

/-- The image of a projection-analytic subset $A \subseteq X$ under a measurable map $f : X \to Y$
between standard Borel spaces is projection-analytic. -/
theorem IsBorelAnalytic.image {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {A : Set X}
    (hA : IsBorelAnalytic A) {f : X → Y} (hf : Measurable f) :
    IsBorelAnalytic (f '' A) := by
  rcases hA with ⟨Z, mZ, hSBZ, B, hB_meas, rfl⟩
  let _ : MeasurableSpace Z := mZ
  have hG_meas : MeasurableSet {q : Y × (X × Z) | q.1 = f q.2.1 ∧ q.2 ∈ B} :=
    (measurableSet_eq_fun measurable_fst (hf.comp (measurable_fst.comp measurable_snd))).inter
      (measurable_snd hB_meas)
  have himg : Prod.fst '' {q : Y × (X × Z) | q.1 = f q.2.1 ∧ q.2 ∈ B} =
      f '' (Prod.fst '' B) := by
    ext y
    constructor
    · rintro ⟨⟨y', x, z⟩, ⟨hy, hxB⟩, hy'⟩
      exact ⟨x, ⟨(x, z), hxB, rfl⟩, hy.symm.trans hy'⟩
    · rintro ⟨x, ⟨⟨x', z⟩, hxB, rfl⟩, rfl⟩
      exact ⟨(f x', x', z), ⟨rfl, hxB⟩, rfl⟩
  rw [← himg]
  exact MeasurableSet.isBorelAnalytic_fst_image hG_meas

/-- The first-coordinate projection of a projection-analytic subset of a product of standard Borel
spaces is projection-analytic. -/
theorem IsBorelAnalytic.fst_image {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {A : Set (X × Y)}
    (hA : IsBorelAnalytic A) : IsBorelAnalytic (Prod.fst '' A) :=
  hA.image measurable_fst

/-- The second-coordinate projection of a projection-analytic subset of a product of standard
Borel spaces is projection-analytic. -/
theorem IsBorelAnalytic.snd_image {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {A : Set (X × Y)}
    (hA : IsBorelAnalytic A) : IsBorelAnalytic (Prod.snd '' A) :=
  hA.image measurable_snd

/-- The preimage of a projection-analytic subset $A \subseteq Y$ under a measurable map
$f : X \to Y$ between measurable spaces is projection-analytic. -/
theorem IsBorelAnalytic.preimage {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {A : Set Y} (hA : IsBorelAnalytic A) {f : X → Y} (hf : Measurable f) :
    IsBorelAnalytic (f ⁻¹' A) := by
  rcases hA with ⟨Z, mZ, hSBZ, B, hB_meas, rfl⟩
  let _ : MeasurableSpace Z := mZ
  refine ⟨Z, mZ, hSBZ, Prod.map f id ⁻¹' B, (hf.prodMap measurable_id) hB_meas, ?_⟩
  ext x
  simp

/-- The preimage of a projection-coanalytic subset $C \subseteq Y$ under a measurable map
$f : X \to Y$ between measurable spaces is projection-coanalytic. -/
theorem IsBorelCoanalytic.preimage {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {C : Set Y} (hC : IsBorelCoanalytic C) {f : X → Y} (hf : Measurable f) :
    IsBorelCoanalytic (f ⁻¹' C) := by
  rw [isBorelCoanalytic_iff, ← preimage_compl]
  exact hC.isBorelAnalytic_compl.preimage hf

/-- Under a measurable embedding $e : X \to Y$ between standard Borel spaces, the image $e(A)$ of
a subset $A \subseteq X$ is projection-analytic if and only if $A$ is projection-analytic. -/
theorem MeasurableEmbedding.isBorelAnalytic_image_iff
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {e : X → Y}
    (he : MeasurableEmbedding e) {A : Set X} :
    IsBorelAnalytic (e '' A) ↔ IsBorelAnalytic A :=
  ⟨fun h ↦ he.injective.preimage_image A ▸ h.preimage he.measurable,
    fun h ↦ h.image he.measurable⟩

/-- The product $C_1 \times C_2 \subseteq X \times Y$ of two projection-coanalytic subsets of
standard Borel spaces is projection-coanalytic. -/
theorem IsBorelCoanalytic.prod {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {C₁ : Set X} {C₂ : Set Y}
    (hC₁ : IsBorelCoanalytic C₁) (hC₂ : IsBorelCoanalytic C₂) :
    IsBorelCoanalytic (C₁ ×ˢ C₂) :=
  (hC₁.preimage measurable_fst).inter (hC₂.preimage measurable_snd)

/-- Under a measurable embedding $e : X \to Y$ between standard Borel spaces, the image $e(C)$ of
a subset $C \subseteq X$ is projection-coanalytic if and only if $C$ is projection-coanalytic. -/
theorem MeasurableEmbedding.isBorelCoanalytic_image_iff
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {e : X → Y}
    (he : MeasurableEmbedding e) {C : Set X} :
    IsBorelCoanalytic (e '' C) ↔ IsBorelCoanalytic C := by
  refine ⟨fun h ↦ he.injective.preimage_image C ▸ h.preimage he.measurable, fun hC ↦ ?_⟩
  rw [isBorelCoanalytic_iff]
  have hcompl : (e '' C)ᶜ = (Set.range e)ᶜ ∪ e '' Cᶜ := by
    ext y; simp only [mem_compl_iff, mem_image, mem_union, mem_range, not_exists, not_and]
    refine ⟨fun hy ↦ ?_, ?_⟩
    · by_cases hr : ∃ x, e x = y
      · rcases hr with ⟨x, rfl⟩
        exact Or.inr ⟨x, fun hxC ↦ hy x hxC rfl, rfl⟩
      · exact Or.inl fun x hx ↦ hr ⟨x, hx⟩
    · rintro (hnr | ⟨x, hxC, rfl⟩) x' hx' hxx'
      · exact hnr x' hxx'
      · exact hxC (he.injective hxx' ▸ hx')
  rw [hcompl]
  exact (MeasurableSet.isBorelAnalytic he.measurableSet_range.compl).union
    (hC.isBorelAnalytic_compl.image he.measurable)

/-- **Lusin separation on standard Borel spaces**: any two disjoint projection-analytic subsets
$A, B \subseteq X$ of a standard Borel space $X$ are measurably separable. -/
theorem IsBorelAnalytic.measurablySeparable {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {A B : Set X}
    (hA : IsBorelAnalytic A) (hB : IsBorelAnalytic B) (h : Disjoint A B) :
    MeasurablySeparable A B := by
  let uX := upgradeStandardBorel X
  let _ : TopologicalSpace X := uX.toTopologicalSpace
  have hBX : BorelSpace X := uX.toBorelSpace
  have hPX : PolishSpace X := uX.toPolishSpace
  exact (isBorelAnalytic_iff_analyticSet.mp hA).measurablySeparable
    (isBorelAnalytic_iff_analyticSet.mp hB) h

/-- **Lusin interpolation**: if $A \subseteq X$ is projection-analytic, $C \subseteq X$ is
projection-coanalytic, and $A \subseteq C$ in a standard Borel space $X$, then there exists a
measurable set $B \subseteq X$ with $A \subseteq B \subseteq C$. -/
theorem IsBorelAnalytic.exists_measurableSet_subset_of_isBorelCoanalytic
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {A C : Set X}
    (hA : IsBorelAnalytic A) (hC : IsBorelCoanalytic C) (hAC : A ⊆ C) :
    ∃ B : Set X, MeasurableSet B ∧ A ⊆ B ∧ B ⊆ C := by
  obtain ⟨B, hAB, hdisj, hB_meas⟩ :=
    hA.measurablySeparable hC.isBorelAnalytic_compl (disjoint_compl_right_iff_subset.mpr hAC)
  exact ⟨B, hB_meas, hAB, disjoint_compl_left_iff_subset.mp hdisj⟩

/-- **Souslin's theorem on standard Borel spaces**
($\boldsymbol{\Delta}^1_1 = \mathbf{Borel}$): a subset $A \subseteq X$ of a standard Borel space
$X$ is measurable if and only if it is both projection-analytic and projection-coanalytic. -/
theorem measurableSet_iff_isBorelAnalytic_and_isBorelCoanalytic
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {A : Set X} :
    MeasurableSet A ↔ IsBorelAnalytic A ∧ IsBorelCoanalytic A := by
  refine ⟨fun hA ↦ ⟨MeasurableSet.isBorelAnalytic hA, MeasurableSet.isBorelCoanalytic hA⟩,
    fun ⟨hA, hC⟩ ↦ ?_⟩
  obtain ⟨B, hB_meas, hAB, hBA⟩ :=
    hA.exists_measurableSet_subset_of_isBorelCoanalytic hC Subset.rfl
  obtain rfl : A = B := Subset.antisymm hAB hBA
  exact hB_meas

/-- **Novikov's countable separation theorem on standard Borel spaces**: if $(E_i)_{i \in \iota}$
is a countable family of projection-analytic subsets of a standard Borel space $X$ with
$\bigcap_{i \in \iota} E_i = \emptyset$, then there exist measurable supersets $D_i \supseteq E_i$
with $\bigcap_{i \in \iota} D_i = \emptyset$. -/
theorem IsBorelAnalytic.exists_measurableSet_iInter_eq_empty
    {X ι : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Countable ι]
    {E : ι → Set X} (hE : ∀ i, IsBorelAnalytic (E i)) (hempty : (⋂ i, E i) = ∅) :
    ∃ D : ι → Set X, (∀ i, MeasurableSet (D i)) ∧ (∀ i, E i ⊆ D i) ∧ (⋂ i, D i) = ∅ := by
  let uX := upgradeStandardBorel X
  let _ : TopologicalSpace X := uX.toTopologicalSpace
  have hBX : BorelSpace X := uX.toBorelSpace
  have hPX : PolishSpace X := uX.toPolishSpace
  exact AnalyticSet.exists_measurableSet_iInter_eq_empty
    (fun i ↦ isBorelAnalytic_iff_analyticSet.mp (hE i)) hempty

/-- **Dual Novikov covering theorem on standard Borel spaces**: if $(A_i)_{i \in \iota}$ is a
countable family of projection-coanalytic subsets of a standard Borel space $X$ whose union is
$X$, then there exist measurable subsets $B_i \subseteq A_i$ whose union is $X$. -/
theorem IsBorelCoanalytic.exists_measurableSet_iUnion_eq_univ
    {X ι : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Countable ι]
    {A : ι → Set X} (hA : ∀ i, IsBorelCoanalytic (A i)) (hcover : (⋃ i, A i) = Set.univ) :
    ∃ B : ι → Set X, (∀ i, MeasurableSet (B i)) ∧ (∀ i, B i ⊆ A i) ∧ (⋃ i, B i) = Set.univ := by
  have hempty : (⋂ i, (A i)ᶜ) = ∅ := by
    rw [← compl_iUnion, hcover, compl_univ]
  obtain ⟨D, hD_meas, hAD, hD_empty⟩ :=
    IsBorelAnalytic.exists_measurableSet_iInter_eq_empty
      (fun i ↦ (hA i).isBorelAnalytic_compl) hempty
  refine ⟨fun i ↦ (D i)ᶜ, fun i ↦ (hD_meas i).compl, fun i ↦ compl_subset_comm.mp (hAD i), ?_⟩
  rw [← compl_iInter, hD_empty, compl_empty]

end StandardBorelAnalytic

section BorelAnalyticWitnesses

open Cardinal

/-- Every projection-analytic subset $A$ of a standard Borel space $X$ has cardinality at most
continuum $\mathfrak{c}$. -/
theorem IsBorelAnalytic.mk_le_continuum {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {A : Set X} (hA : IsBorelAnalytic A) : #A ≤ Cardinal.continuum :=
  @AnalyticSet.mk_le_continuum X (upgradeStandardBorel X).toTopologicalSpace A
    (isBorelAnalytic_iff_upgradeStandardBorel.mp hA)

private lemma card_isBorelAnalytic_real_le_continuum :
    #{A : Set ℝ | IsBorelAnalytic A} ≤ Cardinal.continuum := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (ℕ → ℕ)
  have hD_cnt : Countable D := hD_count.to_subtype
  obtain ⟨eD, heD⟩ := exists_injective_nat D
  have hres_inj : Function.Injective (fun (f : C(ℕ → ℕ, ℝ)) (d : D) ↦ f d.val) := by
    intro f g hfg; ext x
    have hsub : D ⊆ {y : ℕ → ℕ | f y = g y} := fun y hy ↦ congr_fun hfg ⟨y, hy⟩
    have hcl : closure D ⊆ {y : ℕ → ℕ | f y = g y} :=
      (isClosed_eq f.continuous g.continuous).closure_subset_iff.mpr hsub
    rw [hD_dense.closure_eq] at hcl
    exact hcl (mem_univ x)
  have hD_surj : Function.Surjective (fun (h : ℕ → ℝ) (d : D) ↦ h (eD d)) := fun φ ↦ by
    classical
    exact ⟨Function.extend eD φ 0, funext fun d ↦ heD.extend_apply φ 0 d⟩
  have hC_le : #C(ℕ → ℕ, ℝ) ≤ 𝔠 :=
    ((Cardinal.mk_le_of_injective hres_inj).trans (Cardinal.mk_le_of_surjective hD_surj)).trans
      (by simp [Cardinal.mk_real])
  let Ψ : Unit ⊕ C(ℕ → ℕ, ℝ) → {A : Set ℝ | IsBorelAnalytic A} :=
    Sum.elim (fun _ ↦ ⟨∅, IsBorelAnalytic.empty⟩) fun f ↦
      ⟨Set.range f, image_univ (f := f) ▸ IsBorelAnalytic.univ.image f.continuous.measurable⟩
  have hΨ_surj : Function.Surjective Ψ := fun ⟨A, hA⟩ ↦ by
    by_cases hne : A.Nonempty
    · obtain ⟨f, hf_cont, hf_range⟩ :=
        exists_nat_nat_range_of_analyticSet_nonempty (isBorelAnalytic_iff_analyticSet.mp hA) hne
      exact ⟨Sum.inr ⟨f, hf_cont⟩, Subtype.ext hf_range⟩
    · exact ⟨Sum.inl (), Subtype.ext (not_nonempty_iff_eq_empty.mp hne).symm⟩
  calc
    #{A : Set ℝ | IsBorelAnalytic A} ≤ #(Unit ⊕ C(ℕ → ℕ, ℝ)) := Cardinal.mk_le_of_surjective hΨ_surj
    _ = 1 + #C(ℕ → ℕ, ℝ) := by simp
    _ ≤ 1 + 𝔠 := add_le_add le_rfl hC_le
    _ = 𝔠 := by simpa using Cardinal.nat_add_continuum 1

/-- Cantor cardinality witness on $\mathbb{R}$: there exists a subset $S \subseteq \mathbb{R}$
that is neither projection-analytic nor projection-coanalytic, as $|\boldsymbol{\Sigma}^1_1| +
|\boldsymbol{\Pi}^1_1| \le \mathfrak{c} + \mathfrak{c} = \mathfrak{c} < 2^{\mathfrak{c}}$. -/
theorem exists_not_isBorelAnalytic_and_not_isBorelCoanalytic_real :
    ∃ S : Set ℝ, ¬ IsBorelAnalytic S ∧ ¬ IsBorelCoanalytic S := by
  by_contra hall
  have hor : ∀ S : Set ℝ, IsBorelAnalytic S ∨ IsBorelCoanalytic S := fun S ↦ by
    by_contra h
    exact hall ⟨S, fun h1 ↦ h (Or.inl h1), fun h2 ↦ h (Or.inr h2)⟩
  have hco_inj : Function.Injective
      (fun C : {C : Set ℝ | IsBorelCoanalytic C} ↦
        (⟨C.valᶜ, C.property.isBorelAnalytic_compl⟩ : {A : Set ℝ | IsBorelAnalytic A})) :=
    fun _ _ h ↦ Subtype.ext (compl_injective (congr_arg Subtype.val h))
  have hco_le : #{C : Set ℝ | IsBorelCoanalytic C} ≤ 𝔠 :=
    (Cardinal.mk_le_of_injective hco_inj).trans card_isBorelAnalytic_real_le_continuum
  have hπ_surj : Function.Surjective
      (Sum.elim (Subtype.val : {A : Set ℝ | IsBorelAnalytic A} → Set ℝ)
        (Subtype.val : {C : Set ℝ | IsBorelCoanalytic C} → Set ℝ)) :=
    fun S ↦ (hor S).elim (fun h ↦ ⟨Sum.inl ⟨S, h⟩, rfl⟩) (fun h ↦ ⟨Sum.inr ⟨S, h⟩, rfl⟩)
  have hset_le : #(Set ℝ) ≤ 𝔠 := by
    calc
      #(Set ℝ) ≤ #({A : Set ℝ | IsBorelAnalytic A} ⊕ {C : Set ℝ | IsBorelCoanalytic C}) :=
        Cardinal.mk_le_of_surjective hπ_surj
      _ = #{A : Set ℝ | IsBorelAnalytic A} + #{C : Set ℝ | IsBorelCoanalytic C} := by simp
      _ ≤ 𝔠 + 𝔠 := add_le_add card_isBorelAnalytic_real_le_continuum hco_le
      _ = 𝔠 := add_eq_self Cardinal.aleph0_le_continuum
  have hgt : 𝔠 < #(Set ℝ) := by simpa [Cardinal.mk_real] using Cardinal.cantor #ℝ
  exact not_le_of_gt hgt hset_le

/-- There exists a subset $A \subseteq \mathbb{R}$ that is not projection-analytic. -/
theorem exists_not_isBorelAnalytic_real : ∃ A : Set ℝ, ¬ IsBorelAnalytic A :=
  let ⟨S, hS, _⟩ := exists_not_isBorelAnalytic_and_not_isBorelCoanalytic_real
  ⟨S, hS⟩

/-- There exists a subset $C \subseteq \mathbb{R}$ that is not projection-coanalytic. -/
theorem exists_not_isBorelCoanalytic_real : ∃ C : Set ℝ, ¬ IsBorelCoanalytic C :=
  let ⟨S, _, hS⟩ := exists_not_isBorelAnalytic_and_not_isBorelCoanalytic_real
  ⟨S, hS⟩

/-- Every closed interval $[a, b] \subseteq \mathbb{R}$ is projection-analytic. -/
theorem isBorelAnalytic_Icc_real {a b : ℝ} : IsBorelAnalytic (Set.Icc a b) :=
  MeasurableSet.isBorelAnalytic isClosed_Icc.measurableSet

/-- Every closed ray $(-\infty, a] \subseteq \mathbb{R}$ is projection-coanalytic. -/
theorem isBorelCoanalytic_Iic_real {a : ℝ} : IsBorelCoanalytic (Set.Iic a) :=
  MeasurableSet.isBorelCoanalytic isClosed_Iic.measurableSet

/-- Decreasing open intervals $(0, 1/(n + 1)) \subseteq \mathbb{R}$ are countably Borel-separated,
e.g. via $D_n = (0, 1/(n + 1)]$ with $\bigcap_n D_n = \emptyset$. -/
theorem areCountablyBorelSeparated_Ioo_inv_real :
    AreCountablyBorelSeparated (fun n : ℕ ↦ Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))) := by
  refine ⟨fun n ↦ Set.Ioc (0 : ℝ) (1 / ((n : ℝ) + 1)), fun _ ↦ measurableSet_Ioc,
    fun _ ↦ Set.Ioo_subset_Ioc_self, subset_empty_iff.mp fun x hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (mem_iInter.mp hx 0).1
  exact hn.not_ge (mem_iInter.mp hx n).2

/-- Every finite prefix intersection $\bigcap_{k=0}^N (0, 1/(k + 1))$ is nonempty, witnessed by
$1 / (2(N + 1))$. -/
theorem finite_inter_Ioo_inv_nonempty_real :
    ∀ N : ℕ, (⋂ k ∈ Finset.range (N + 1), Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1))).Nonempty := by
  intro N
  refine ⟨1 / (2 * ((N : ℝ) + 1)), mem_iInter₂.mpr fun k hk ↦ ?_⟩
  have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  exact ⟨by positivity, one_div_lt_one_div_of_lt hk_pos (by linarith)⟩

/-- Dual ray covering witness on $\mathbb{R}$: the open rays $(-\infty, n)$ admit closed Borel
shrinkings $B_n = (-\infty, n - 1] \subseteq (-\infty, n)$ covering $\mathbb{R}$. -/
theorem exists_measurableSet_subset_Iio_iUnion_eq_univ_real :
    ∃ B : ℕ → Set ℝ, (∀ n, MeasurableSet (B n)) ∧
      (∀ n, B n ⊆ Set.Iio (n : ℝ)) ∧ (⋃ n, B n) = Set.univ := by
  refine ⟨fun n ↦ Set.Iic ((n : ℝ) - 1), fun _ ↦ isClosed_Iic.measurableSet,
    fun n _ hx ↦ lt_of_le_of_lt hx (sub_one_lt (n : ℝ)), ?_⟩
  ext x; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_ge (x + 1)
  exact ⟨n, by linarith⟩

/-- Positive witness for Novikov separation on $\mathbb{R}$: the countable family of unbounded
closed rays $[n, \infty) \subseteq \mathbb{R}$ ($n \in \mathbb{N}$) has empty intersection and is
countably Borel-separated. -/
theorem areCountablyBorelSeparated_Ici_real :
    AreCountablyBorelSeparated (fun n : ℕ ↦ Set.Ici (n : ℝ)) := by
  refine IsBorelAnalytic.exists_measurableSet_iInter_eq_empty
    (fun _ ↦ MeasurableSet.isBorelAnalytic isClosed_Ici.measurableSet) ?_
  ext x
  simp only [mem_iInter, mem_Ici, mem_empty_iff_false, iff_false, not_forall, not_le]
  exact exists_nat_gt x

/-- Hypothesis-sharpness witness on $\mathbb{R}$: the nested compact intervals
$[0, 1/(n + 1)]$ ($n \in \mathbb{N}$) are projection-analytic, yet because $0$ lies in every
interval, no sequence of supersets $D_n \supseteq [0, 1/(n + 1)]$ has empty intersection. -/
theorem not_exists_superset_iInter_eq_empty_Icc_real :
    ¬ ∃ D : ℕ → Set ℝ,
      (∀ n : ℕ, Set.Icc (0 : ℝ) (1 / ((n : ℝ) + 1)) ⊆ D n) ∧ (⋂ n : ℕ, D n) = ∅ := by
  rintro ⟨D, hsub, hempty⟩
  have h0 : (0 : ℝ) ∈ ⋂ n : ℕ, D n :=
    mem_iInter.mpr fun n ↦ hsub n ⟨le_rfl, by positivity⟩
  rw [hempty] at h0
  exact notMem_empty 0 h0

/-- The nested family of projection-analytic compact intervals $[0, 1/(n + 1)] \subseteq
\mathbb{R}$ is not countably Borel-separated, demonstrating necessity of the empty-intersection
hypothesis in Novikov's separation theorem. -/
theorem not_areCountablyBorelSeparated_Icc_real :
    ¬ AreCountablyBorelSeparated (fun n : ℕ ↦ Set.Icc (0 : ℝ) (1 / ((n : ℝ) + 1))) :=
  fun ⟨D, _, hsub, hempty⟩ ↦ not_exists_superset_iInter_eq_empty_Icc_real ⟨D, hsub, hempty⟩

end BorelAnalyticWitnesses

end PaperLib.MeasureTheory
