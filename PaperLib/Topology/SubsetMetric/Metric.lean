module

public import PaperLib.Topology.SubsetMetric.Basic
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Subset Metric Spaces, Cardinality Stabilization, and Completeness

This module equips `Finset X` with pseudometric and metric structures induced by
`Metric.subsetDist`, provides the type synonym `Metric.SubsetSpace` for typeclass inference,
proves cardinality stabilization for Cauchy sequences, establishes completeness when
the base space is discrete and complete with `∀ y, 0 < M y`, and records concrete non-metric
singleton and incompleteness witnesses.

## Main declarations

- `Metric.subsetPseudoMetricSpace`, `Metric.subsetPseudoMetricSpace_dist_eq`,
  `Metric.subsetMetricSpace`, `Metric.subsetMetricSpaceOfNontrivial`,
  `Metric.subsetMetricSpace_dist_eq`: bundled `PseudoMetricSpace` and `MetricSpace` structures on
  `Finset X`.
- `Metric.SubsetSpace`, `Metric.toSubsetSpace`, `Metric.ofSubsetSpace`,
  `Metric.SubsetSpace.instPseudoMetricSpace`, `Metric.SubsetSpace.instMetricSpace`,
  `Metric.SubsetSpace.isometry_singleton`: type synonym carrying `subsetDist` via typeclasses and
  the isometric singleton embedding `X → SubsetSpace M`.
- `Metric.exists_pos_le_of_forall_pos`, `Metric.eventually_card_eq_of_cauchySeq`,
  `Metric.eventually_card_eq_of_cauchySeq_of_nontrivial`: uniform positive lower bounds and
  cardinality stabilization of Cauchy sequences.
- `Metric.completeSpace_subsetMetricSpace_of_discrete`, `Metric.SubsetSpace.instCompleteSpace`:
  completeness of `Finset X` under `[DiscreteTopology X] [CompleteSpace X]` when `∀ y, 0 < M y`.
- `Metric.unit_zeroWeight_not_definite`, `Metric.supDistWeight_unitInterval`,
  `Metric.not_completeSpace_subsetMetricSpace_unitInterval`,
  `Metric.not_completeSpace_subsetMetricSpace_recipNat`: singleton non-definiteness and
  incompleteness witnesses on `[0, 1]` and `{(n + 1)⁻¹ | n : ℕ}`.

## References

* Richard Castro, Zhibin Chang, Ethan Ha, Evan Hall, Hiren Maharaj, *On a Subset Metric*,
  arXiv:2302.13433 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology

namespace Metric

/-! ### Bundled Metric Structures and `SubsetSpace` Synonym -/

section BundledMetric

variable {X : Type*}

/-- The pseudometric space structure on `Finset X` induced by an admissible subset weight `M`. -/
@[instance_reducible]
noncomputable def subsetPseudoMetricSpace [PseudoMetricSpace X] {M : X → ℝ}
    (hM : IsSubsetWeight M) : PseudoMetricSpace (Finset X) where
  dist := subsetDist M
  dist_self := subsetDist_self hM.nonneg
  dist_comm := subsetDist_comm M
  dist_triangle x y z := subsetDist_triangle hM x z y

/-- Definitional evaluation of `dist` in `Metric.subsetPseudoMetricSpace`. -/
theorem subsetPseudoMetricSpace_dist_eq [PseudoMetricSpace X] {M : X → ℝ}
    (hM : IsSubsetWeight M) (A B : Finset X) :
    @dist (Finset X) (subsetPseudoMetricSpace hM).toDist A B = subsetDist M A B := rfl

/-- The metric space structure on `Finset X` induced by a strictly positive admissible subset
weight `M` on a metric space `X`. -/
@[instance_reducible]
noncomputable def subsetMetricSpace [MetricSpace X] {M : X → ℝ} (hM : IsSubsetWeight M)
    (hpos : ∀ y : X, 0 < M y) : MetricSpace (Finset X) where
  __ := subsetPseudoMetricSpace hM
  eq_of_dist_eq_zero h := (subsetDist_eq_zero_iff hM hpos _ _).mp h

/-- Definitional evaluation of `dist` in `Metric.subsetMetricSpace`. -/
theorem subsetMetricSpace_dist_eq [MetricSpace X] {M : X → ℝ} (hM : IsSubsetWeight M)
    (hpos : ∀ y : X, 0 < M y) (A B : Finset X) :
    @dist (Finset X) (subsetMetricSpace hM hpos).toDist A B = subsetDist M A B := rfl

/-- On a nontrivial metric space `X`, any admissible subset weight `M` induces a `MetricSpace`
structure on `Finset X`. -/
@[instance_reducible]
noncomputable def subsetMetricSpaceOfNontrivial [MetricSpace X] [Nontrivial X] {M : X → ℝ}
    (hM : IsSubsetWeight M) : MetricSpace (Finset X) where
  __ := subsetPseudoMetricSpace hM
  eq_of_dist_eq_zero h := (subsetDist_eq_zero_iff_of_nontrivial hM _ _).mp h

/-- Type synonym for `Finset X` carrying the subset metric associated to `M : X → ℝ`. -/
def SubsetSpace {X : Type*} (_M : X → ℝ) : Type _ := Finset X

/-- Canonical equivalence from `Finset X` to `SubsetSpace M`. -/
def toSubsetSpace (M : X → ℝ) : Finset X ≃ SubsetSpace M := Equiv.refl _

/-- Canonical equivalence from `SubsetSpace M` to `Finset X`. -/
def ofSubsetSpace (M : X → ℝ) : SubsetSpace M ≃ Finset X := Equiv.refl _

@[simp]
theorem toSubsetSpace_symm_eq (M : X → ℝ) : (toSubsetSpace M).symm = ofSubsetSpace M := rfl

@[simp]
theorem ofSubsetSpace_symm_eq (M : X → ℝ) : (ofSubsetSpace M).symm = toSubsetSpace M := rfl

@[simp, grind =]
theorem toSubsetSpace_ofSubsetSpace (M : X → ℝ) (A : SubsetSpace M) :
    toSubsetSpace M (ofSubsetSpace M A) = A := rfl

@[simp, grind =]
theorem ofSubsetSpace_toSubsetSpace (M : X → ℝ) (A : Finset X) :
    ofSubsetSpace M (toSubsetSpace M A) = A := rfl

/-- `toSubsetSpace M` is injective. -/
theorem toSubsetSpace_inj (M : X → ℝ) {A B : Finset X} :
    toSubsetSpace M A = toSubsetSpace M B ↔ A = B := Iff.rfl

/-- `ofSubsetSpace M` is injective. -/
theorem ofSubsetSpace_inj (M : X → ℝ) {A B : SubsetSpace M} :
    ofSubsetSpace M A = ofSubsetSpace M B ↔ A = B := Iff.rfl

namespace SubsetSpace

/-- Pseudometric space instance on `SubsetSpace M` when `Fact (IsSubsetWeight M)` holds. -/
noncomputable instance instPseudoMetricSpace [PseudoMetricSpace X] (M : X → ℝ)
    [hM : Fact (IsSubsetWeight M)] : PseudoMetricSpace (SubsetSpace M) where
  dist A B := subsetDist M (ofSubsetSpace M A) (ofSubsetSpace M B)
  dist_self A := subsetDist_self hM.out.nonneg (ofSubsetSpace M A)
  dist_comm A B := subsetDist_comm M (ofSubsetSpace M A) (ofSubsetSpace M B)
  dist_triangle x y z := subsetDist_triangle hM.out (ofSubsetSpace M x) (ofSubsetSpace M z)
    (ofSubsetSpace M y)

/-- Distance on `SubsetSpace M` unfolds to `Metric.subsetDist M`. -/
@[simp, grind =]
theorem dist_eq [PseudoMetricSpace X] (M : X → ℝ) [Fact (IsSubsetWeight M)]
    (A B : SubsetSpace M) :
    dist A B = subsetDist M (ofSubsetSpace M A) (ofSubsetSpace M B) := rfl

/-- Metric space instance on `SubsetSpace M` when `M` is admissible and strictly positive. -/
noncomputable instance instMetricSpace [MetricSpace X] (M : X → ℝ)
    [hM : Fact (IsSubsetWeight M)] [hpos : Fact (∀ y : X, 0 < M y)] :
    MetricSpace (SubsetSpace M) where
  __ := instPseudoMetricSpace M
  eq_of_dist_eq_zero h :=
    (ofSubsetSpace_inj M).mp ((subsetDist_eq_zero_iff hM.out hpos.out _ _).mp h)

/-- The singleton map `x ↦ {x}` is an isometry `X → SubsetSpace M`. -/
theorem isometry_singleton [PseudoMetricSpace X] (M : X → ℝ) [Fact (IsSubsetWeight M)] :
    Isometry (fun x : X ↦ toSubsetSpace M ({x} : Finset X)) :=
  Isometry.of_dist_eq fun x y ↦ by rw [dist_eq]; exact subsetDist_singleton M x y

end SubsetSpace

end BundledMetric

/-! ### Cardinality Stabilization and Completeness -/

section Completeness

variable {X : Type*} [MetricSpace X]

/-- Every strictly positive admissible subset weight on a metric space `X` admits a uniform
positive lower bound `C > 0`. -/
theorem exists_pos_le_of_forall_pos {M : X → ℝ} (hM : IsSubsetWeight M)
    (hpos : ∀ y : X, 0 < M y) : ∃ C > 0, ∀ y : X, C ≤ M y := by
  rcases subsingleton_or_nontrivial X with hsub | _
  · rcases isEmpty_or_nonempty X with hE | ⟨⟨x₀⟩⟩
    · exact ⟨1, zero_lt_one, fun y ↦ hE.elim y⟩
    · exact ⟨M x₀, hpos x₀, fun y ↦ by rw [Subsingleton.elim x₀ y]⟩
  · exact exists_pos_le_of_nontrivial hM

/-- If `M` is uniformly bounded below by `C > 0`, then any Cauchy sequence `(A n)` in
`(Finset X, subsetDist M)` eventually has constant cardinality. -/
theorem eventually_card_eq_of_cauchySeq {M : X → ℝ} (hM : IsSubsetWeight M) {C : ℝ} (hC : 0 < C)
    (hCle : ∀ y : X, C ≤ M y) {A : ℕ → Finset X}
    (hA : @CauchySeq (Finset X) ℕ (subsetPseudoMetricSpace hM).toUniformSpace _ A) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, (A m).card = (A n).card := by
  let _ : PseudoMetricSpace (Finset X) := subsetPseudoMetricSpace hM
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hA C hC
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hdist : subsetDist M (A m) (A n) < C := by
    simpa only [subsetPseudoMetricSpace_dist_eq] using hN m hm n hn
  by_contra hne
  have hlt_or_gt : (A m).card < (A n).card ∨ (A n).card < (A m).card := lt_or_gt_of_ne hne
  have hge : C ≤ subsetDist M (A m) (A n) := by
    rcases hlt_or_gt with hlt | hgt
    · obtain ⟨χ, hχ⟩ := exists_inj_subsetDist_eq M hlt.le
      rw [hχ]
      classical
      rw [injSubsetDist_eq_sdiff]
      have hnonempty : ((A n) \ (Finset.univ.image fun x : A m ↦ (χ x).val)).Nonempty := by
        by_contra hEmp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmp
        have hcard_le := Finset.card_le_card hEmp
        have himg_le : (Finset.univ.image fun x : A m ↦ (χ x).val).card ≤ (A m).card :=
          (Finset.card_image_le).trans (by simp)
        omega
      obtain ⟨y, hy⟩ := hnonempty
      have hsum1 : 0 ≤ ∑ x : A m, dist x.val (χ x).val := Finset.sum_nonneg fun _ _ ↦ dist_nonneg
      have hy_le : M y ≤ ∑ z ∈ (A n) \ (Finset.univ.image fun x : A m ↦ (χ x).val), M z :=
        Finset.single_le_sum (fun z _ ↦ hM.nonneg z) hy
      linarith [hCle y]
    · rw [subsetDist_comm]
      obtain ⟨χ, hχ⟩ := exists_inj_subsetDist_eq M hgt.le
      rw [hχ]
      classical
      rw [injSubsetDist_eq_sdiff]
      have hnonempty : ((A m) \ (Finset.univ.image fun x : A n ↦ (χ x).val)).Nonempty := by
        by_contra hEmp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmp
        have hcard_le := Finset.card_le_card hEmp
        have himg_le : (Finset.univ.image fun x : A n ↦ (χ x).val).card ≤ (A n).card :=
          (Finset.card_image_le).trans (by simp)
        omega
      obtain ⟨y, hy⟩ := hnonempty
      have hsum1 : 0 ≤ ∑ x : A n, dist x.val (χ x).val := Finset.sum_nonneg fun _ _ ↦ dist_nonneg
      have hy_le : M y ≤ ∑ z ∈ (A m) \ (Finset.univ.image fun x : A n ↦ (χ x).val), M z :=
        Finset.single_le_sum (fun z _ ↦ hM.nonneg z) hy
      linarith [hCle y]
  linarith

/-- On nontrivial metric spaces, every Cauchy sequence in `Finset X` under `subsetDist M`
eventually has constant cardinality. -/
theorem eventually_card_eq_of_cauchySeq_of_nontrivial [Nontrivial X] {M : X → ℝ}
    (hM : IsSubsetWeight M) {A : ℕ → Finset X}
    (hA : @CauchySeq (Finset X) ℕ (subsetMetricSpaceOfNontrivial hM).toUniformSpace _ A) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, (A m).card = (A n).card := by
  obtain ⟨C, hC, hCle⟩ := exists_pos_le_of_nontrivial hM
  exact eventually_card_eq_of_cauchySeq hM hC hCle hA

/-- Completeness theorem: If `X` is complete and carries the discrete topology, and `M` is a
strictly positive admissible subset weight, then `(Finset X, subsetDist M)` is complete. -/
theorem completeSpace_subsetMetricSpace_of_discrete [DiscreteTopology X] [CompleteSpace X]
    {M : X → ℝ} (hM : IsSubsetWeight M) (hpos : ∀ y : X, 0 < M y) :
    @CompleteSpace (Finset X) (subsetMetricSpace hM hpos).toUniformSpace := by
  let _ : MetricSpace (Finset X) := subsetMetricSpace hM hpos
  refine Metric.complete_of_cauchySeq_tendsto fun A hA ↦ ?_
  obtain ⟨C, hC, hCle⟩ := exists_pos_le_of_forall_pos hM hpos
  obtain ⟨N₀, hN₀⟩ := eventually_card_eq_of_cauchySeq hM hC hCle hA
  by_cases hzero : (A N₀).card = 0
  · refine ⟨∅, tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_⟩
    have hcard0 : (A n).card = 0 := (hN₀ n hn N₀ le_rfl).trans hzero
    exact Finset.card_eq_zero.mp hcard0
  · have hN_fn : ∀ j : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, dist (A m) (A n) < (1 / 2 : ℝ) ^ j :=
      fun j ↦ Metric.cauchySeq_iff.mp hA ((1 / 2 : ℝ) ^ j) (by positivity)
    let φ : ℕ → ℕ := Nat.rec (max N₀ (hN_fn 0).choose)
      fun j prev ↦ max (prev + 1) (hN_fn (j + 1)).choose
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦ by
      change φ j < max (φ j + 1) (hN_fn (j + 1)).choose
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ j)) (le_max_left _ _)
    have hφ_ge_N₀ : ∀ j : ℕ, N₀ ≤ φ j := fun j ↦ by
      induction j with
      | zero => exact le_max_left _ _
      | succ j ih => exact ih.trans (Nat.le_of_lt (hφ_strict (Nat.lt_succ_self j)))
    have hφ_dist : ∀ j : ℕ, dist (A (φ j)) (A (φ (j + 1))) < (1 / 2 : ℝ) ^ j := fun j ↦ by
      cases j with
      | zero =>
        have hspec := (hN_fn 0).choose_spec
        exact hspec (φ 0) (le_max_right _ _) (φ 1)
          ((le_max_right _ _).trans (Nat.le_of_lt (hφ_strict Nat.zero_lt_one)))
      | succ j =>
        have hspec := (hN_fn (j + 1)).choose_spec
        exact hspec (φ (j + 1)) (le_max_right _ _) (φ (j + 2))
          ((le_max_right _ _).trans (Nat.le_of_lt (hφ_strict (Nat.lt_succ_self (j + 1)))))
    have hcard_eq : ∀ j : ℕ, (A (φ j)).card = (A (φ (j + 1))).card := fun j ↦
      hN₀ (φ j) (hφ_ge_N₀ j) (φ (j + 1)) (hφ_ge_N₀ (j + 1))
    let χ : ∀ j : ℕ, ↥(A (φ j)) ↪ ↥(A (φ (j + 1))) := fun j ↦
      (exists_inj_subsetDist_eq M (hcard_eq j).le).choose
    have hχ_spec : ∀ j : ℕ, subsetDist M (A (φ j)) (A (φ (j + 1))) = injSubsetDist M (χ j) :=
      fun j ↦ (exists_inj_subsetDist_eq M (hcard_eq j).le).choose_spec
    let track : ∀ (j : ℕ), ↥(A (φ 0)) → ↥(A (φ j)) :=
      Nat.rec (fun a ↦ a) (fun j f a ↦ χ j (f a))
    have htrack_step : ∀ (j : ℕ) (a : ↥(A (φ 0))),
        dist (track j a).val (track (j + 1) a).val < (1 / 2 : ℝ) ^ j := by
      intro j a
      have hdist_le : dist (track j a).val (track (j + 1) a).val ≤
          injSubsetDist M (χ j) := by
        classical
        change dist (track j a).val (χ j (track j a)).val ≤ injSubsetDist M (χ j)
        rw [injSubsetDist_eq_sdiff]
        have hsingle : dist (track j a).val (χ j (track j a)).val ≤
            ∑ x : ↥(A (φ j)), dist x.val (χ j x).val :=
          Finset.single_le_sum (f := fun x : ↥(A (φ j)) ↦ dist x.val (χ j x).val)
            (fun _ _ ↦ dist_nonneg) (Finset.mem_univ (track j a))
        have hnonneg : 0 ≤ ∑ y ∈ (A (φ (j + 1))) \
            (Finset.univ.image fun x : ↥(A (φ j)) ↦ (χ j x).val), M y :=
          Finset.sum_nonneg fun y _ ↦ hM.nonneg y
        linarith
      exact hdist_le.trans_lt ((hχ_spec j) ▸ hφ_dist j)
    have htrack_cauchy : ∀ a : ↥(A (φ 0)), CauchySeq (fun j ↦ (track j a).val) := by
      intro a
      refine cauchySeq_of_le_geometric_two (C := (2 : ℝ)) fun j ↦ ?_
      refine (htrack_step j a).le.trans_eq ?_
      rw [div_self (by norm_num), one_div, inv_pow, one_div]
    have htrack_lim : ∀ a : ↥(A (φ 0)), ∃ x : X, Tendsto (fun j ↦ (track j a).val) atTop (𝓝 x) :=
      fun a ↦ cauchySeq_tendsto_of_complete (htrack_cauchy a)
    choose lim hlim using htrack_lim
    have htrack_const : ∀ a : ↥(A (φ 0)), ∃ J : ℕ, ∀ j ≥ J, (track j a).val = lim a := by
      intro a
      have hmem : {(lim a)} ∈ 𝓝 (lim a) := (isOpen_discrete _).mem_nhds rfl
      obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp ((hlim a).eventually hmem)
      exact ⟨J, fun j hj ↦ Set.mem_singleton_iff.mp (hJ j hj)⟩
    choose Jfn hJfn using htrack_const
    let J : ℕ := Finset.univ.sup Jfn
    classical
    let L : Finset X := Finset.univ.image lim
    have htrack_inj : ∀ j : ℕ, Function.Injective (track j) := by
      intro j
      induction j with
      | zero => exact Function.injective_id
      | succ j ih => exact fun a₁ a₂ h ↦ ih ((χ j).injective h)
    have hsub_const : ∀ j ≥ J, A (φ j) = L := by
      intro j hj
      have hJ_le : ∀ a : ↥(A (φ 0)), Jfn a ≤ j := fun a ↦
        (Finset.le_sup (Finset.mem_univ a)).trans hj
      have himg_eq : Finset.univ.image (fun a : ↥(A (φ 0)) ↦ (track j a).val) = L := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and, L]
        exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, (hJfn a j (hJ_le a)).symm.trans ha⟩,
          fun ⟨a, ha⟩ ↦ ⟨a, (hJfn a j (hJ_le a)).trans ha⟩⟩
      have hsub : Finset.univ.image (fun a : ↥(A (φ 0)) ↦ (track j a).val) ⊆ A (φ j) := by
        intro z hz
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
        exact (track j a).property
      have hcard_img : (Finset.univ.image (fun a : ↥(A (φ 0)) ↦ (track j a).val)).card =
          (A (φ 0)).card := by
        rw [Finset.card_image_of_injective _ fun a₁ a₂ h ↦ htrack_inj j (Subtype.ext h)]
        exact Fintype.card_coe _
      have hcard_j : (A (φ j)).card = (A (φ 0)).card :=
        hN₀ (φ j) (hφ_ge_N₀ j) (φ 0) (hφ_ge_N₀ 0)
      rw [← himg_eq]
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    refine ⟨L, tendsto_nhds_of_cauchySeq_of_subseq hA hφ_strict.tendsto_atTop ?_⟩
    exact tendsto_atTop_of_eventually_const (i₀ := J) hsub_const

/-- Complete metric space instance on `SubsetSpace M` when `X` is discrete and complete and
`M` is strictly positive everywhere. -/
noncomputable instance SubsetSpace.instCompleteSpace [DiscreteTopology X] [CompleteSpace X]
    (M : X → ℝ) [hM : Fact (IsSubsetWeight M)] [hpos : Fact (∀ y : X, 0 < M y)] :
    CompleteSpace (SubsetSpace M) :=
  completeSpace_subsetMetricSpace_of_discrete hM.out hpos.out

end Completeness

/-! ### Non-Metric Singleton and Incompleteness Witnesses -/

section Witnesses

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt ε⁻¹
  refine ⟨K, fun n hn ↦ ?_⟩
  have h1 : ε⁻¹ < (n : ℝ) + 1 := lt_of_lt_of_le hK (by exact_mod_cast hn.trans (Nat.le_succ n))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact inv_lt_of_inv_lt₀ hε h1

/-- Non-metric singleton witness: on `Unit`, the zero weight `M := fun _ ↦ 0` is admissible
(and agrees with both `supDistWeight` and constant diameter), yet `subsetDist M ∅ {()} = 0` with
`∅ ≠ {()}`. -/
theorem unit_zeroWeight_not_definite :
    IsSubsetWeight (fun _ : Unit ↦ (0 : ℝ)) ∧
      (∀ x : Unit, supDistWeight x = 0) ∧
      diam (Set.univ : Set Unit) = 0 ∧
      subsetDist (fun _ : Unit ↦ (0 : ℝ)) ∅ ({()} : Finset Unit) = 0 ∧
      (∅ : Finset Unit) ≠ {()} := by
  refine ⟨isSubsetWeight_const fun _ _ ↦ by simp, fun x ↦ ?_,
    le_antisymm (diam_le_of_forall_dist_le le_rfl fun _ _ _ _ ↦ by simp) diam_nonneg,
    ?_, by simp⟩
  · refine le_antisymm ?_ (supDistWeight_nonneg x)
    exact csSup_le ⟨0, x, dist_self x⟩ fun _ ⟨y, hy⟩ ↦ by simp [← hy]
  · rw [subsetDist_empty_left]
    simp

/-- Exact evaluation of `Metric.supDistWeight` on the closed unit interval `Set.Icc (0 : ℝ) 1`:
`supDistWeight y = max y.1 (1 - y.1)`. -/
theorem supDistWeight_unitInterval (y : Set.Icc (0 : ℝ) 1) :
    supDistWeight y = max y.val (1 - y.val) := by
  have hy0 : 0 ≤ y.val := y.property.1
  have hy1 : y.val ≤ 1 := y.property.2
  let _ : BoundedSpace (Set.Icc (0 : ℝ) 1) := boundedSpace_iff.mpr ⟨1, fun a b ↦ by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith [a.property.1, b.property.2], by linarith [a.property.2, b.property.1]⟩⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, y, dist_self y⟩ fun _ ⟨z, hz⟩ ↦ ?_
    rw [← hz, Subtype.dist_eq, Real.dist_eq, abs_le]
    have hz0 : 0 ≤ z.val := z.property.1
    have hz1 : z.val ≤ 1 := z.property.2
    exact ⟨neg_le.mpr (by linarith [le_max_right y.val (1 - y.val)]),
      by linarith [le_max_left y.val (1 - y.val)]⟩
  · refine max_le ?_ ?_
    · have h0 := dist_le_supDistWeight y ⟨0, le_rfl, zero_le_one⟩
      rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hy0] at h0
      exact h0
    · have h1 := dist_le_supDistWeight y ⟨1, zero_le_one, le_rfl⟩
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy1)] at h1
      exact h1

private noncomputable def unitIntervalZero : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩

private noncomputable def unitIntervalInv (n : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨((n : ℝ) + 1)⁻¹, by positivity,
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩

private lemma unitIntervalInv_ne_zero (n : ℕ) : unitIntervalInv n ≠ unitIntervalZero := fun h ↦
  (by dsimp [unitIntervalInv]; positivity : (0 : ℝ) < (unitIntervalInv n).val).ne'
    (congrArg (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) h)

private lemma unitInterval_pairSeq_cauchy {M : Set.Icc (0 : ℝ) 1 → ℝ} (hM : IsSubsetWeight M)
    (hpos : ∀ y : Set.Icc (0 : ℝ) 1, 0 < M y) :
    @CauchySeq (Finset (Set.Icc (0 : ℝ) 1)) ℕ (subsetMetricSpace hM hpos).toUniformSpace _
      (fun n ↦ ({unitIntervalZero, unitIntervalInv n} : Finset (Set.Icc (0 : ℝ) 1))) := by
  classical
  let I := Set.Icc (0 : ℝ) 1
  let _ : MetricSpace (Finset I) := subsetMetricSpace hM hpos
  let A : ℕ → Finset I := fun n ↦ {unitIntervalZero, unitIntervalInv n}
  have hA_card : ∀ n : ℕ, (A n).card = 2 := fun n ↦
    Finset.card_pair (unitIntervalInv_ne_zero n).symm
  have hA_dist_le : ∀ m n : ℕ, dist (A m) (A n) ≤ |((m : ℝ) + 1)⁻¹ - ((n : ℝ) + 1)⁻¹| := by
    intro m n
    let f : I → I := fun x ↦ if x = unitIntervalZero then unitIntervalZero else unitIntervalInv n
    have hf0 : f unitIntervalZero = unitIntervalZero := by
      dsimp [f]; split_ifs <;> first | rfl | contradiction
    have hf1 : f (unitIntervalInv m) = unitIntervalInv n := by
      dsimp [f]; split_ifs with h
      · exact False.elim (unitIntervalInv_ne_zero m h)
      · rfl
    have hinj : Set.InjOn f (A m) := by
      intro x hx y hy hxy
      simp only [A, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · rw [hf0, hf1] at hxy; exact False.elim ((unitIntervalInv_ne_zero n) hxy.symm)
      · rw [hf0, hf1] at hxy; exact False.elim ((unitIntervalInv_ne_zero n) hxy)
      · rfl
    have hmap : ∀ x ∈ A m, f x ∈ A n := by
      intro x hx
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl hf0
      · exact Or.inr hf1
    let χ : ↥(A m) ↪ ↥(A n) :=
      ⟨fun x ↦ ⟨f x.val, hmap x.val x.property⟩,
        fun x₁ x₂ h ↦ Subtype.ext (hinj x₁.property x₂.property (congrArg (Subtype.val : I → ℝ)
          (congrArg (Subtype.val : ↥(A n) → I) h) |> fun hv ↦ Subtype.ext hv))⟩
    refine (subsetDist_le_injSubsetDist M χ).trans ?_
    rw [injSubsetDist_eq_sdiff]
    have hzero2 : (∑ y ∈ (A n) \ (Finset.univ.image fun x : ↥(A m) ↦ (χ x).val), M y) = 0 := by
      have himg : (Finset.univ.image fun x : ↥(A m) ↦ (χ x).val) = A n := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
          exact hmap x.val x.property
        · rw [Finset.card_image_of_injective _ fun x₁ x₂ h ↦ χ.injective (Subtype.ext h),
            Finset.card_univ, Fintype.card_coe, hA_card m, hA_card n]
      rw [himg, Finset.sdiff_self, Finset.sum_empty]
    rw [hzero2, add_zero]
    have hpair_sum : (∑ x : ↥(A m), dist x.val (χ x).val) =
        dist unitIntervalZero unitIntervalZero + dist (unitIntervalInv m) (unitIntervalInv n) := by
      let x₀ : ↥(A m) := ⟨unitIntervalZero, Finset.mem_insert_self _ _⟩
      let x₁ : ↥(A m) := ⟨unitIntervalInv m, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      have hxne : x₀ ≠ x₁ :=
        fun h ↦ (unitIntervalInv_ne_zero m) (congrArg (Subtype.val : ↥(A m) → I) h).symm
      have huniv : (Finset.univ : Finset ↥(A m)) = {x₀, x₁} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases Finset.mem_insert.mp x.property with hx | hx
        · exact Or.inl (Subtype.ext hx)
        · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp hx))
      rw [huniv, Finset.sum_pair hxne]
      have hχ0 : (χ x₀).val = unitIntervalZero := hf0
      have hχ1 : (χ x₁).val = unitIntervalInv n := hf1
      rw [hχ0, hχ1]
    rw [hpair_sum, dist_self, zero_add, Subtype.dist_eq, Real.dist_eq]
    dsimp only [unitIntervalInv]
    exact le_rfl
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp tendsto_inv_nat_add_one.cauchySeq ε hε
  refine ⟨N, fun m hm n hn ↦
    (hA_dist_le m n).trans_lt (by simpa [Real.dist_eq] using hN m hm n hn)⟩

private lemma unitInterval_pairSeq_limit_card_eq_two {M : Set.Icc (0 : ℝ) 1 → ℝ}
    (hM : IsSubsetWeight M) (hpos : ∀ y : Set.Icc (0 : ℝ) 1, 0 < M y)
    (hhalf : ∀ y : Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ M y) {B : Finset (Set.Icc (0 : ℝ) 1)}
    (hB : @Tendsto ℕ (Finset (Set.Icc (0 : ℝ) 1))
      (fun n ↦ {unitIntervalZero, unitIntervalInv n}) atTop
      (@nhds _ (subsetMetricSpace hM hpos).toUniformSpace.toTopologicalSpace B)) :
    B.card = 2 := by
  classical
  let _ : MetricSpace (Finset (Set.Icc (0 : ℝ) 1)) := subsetMetricSpace hM hpos
  let A : ℕ → Finset (Set.Icc (0 : ℝ) 1) := fun n ↦ {unitIntervalZero, unitIntervalInv n}
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hB (1 / 2) (by norm_num)
  have hlt : dist (A N) B < 1 / 2 := hN N le_rfl
  by_contra hne
  have hAN_card : (A N).card = 2 := Finset.card_pair (unitIntervalInv_ne_zero N).symm
  have hge : (1 / 2 : ℝ) ≤ dist (A N) B := by
    rcases lt_or_gt_of_ne hne with hltc | hgtc
    · have hle_c : B.card ≤ (A N).card := by omega
      rw [subsetMetricSpace_dist_eq, subsetDist_comm]
      obtain ⟨χ, hχ⟩ := exists_inj_subsetDist_eq M hle_c
      rw [hχ, injSubsetDist_eq_sdiff]
      have hnonempty : ((A N) \ (Finset.univ.image fun x : ↥B ↦ (χ x).val)).Nonempty := by
        by_contra hEmp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmp
        have h1 := Finset.card_le_card hEmp
        have h2 : (Finset.univ.image fun x : ↥B ↦ (χ x).val).card ≤ B.card :=
          (Finset.card_image_le).trans (by rw [Finset.card_univ, Fintype.card_coe])
        omega
      obtain ⟨y, hy⟩ := hnonempty
      have hsum1 : 0 ≤ ∑ x : ↥B, dist x.val (χ x).val := Finset.sum_nonneg fun _ _ ↦ dist_nonneg
      have hy_le := Finset.single_le_sum (fun z _ ↦ hM.nonneg z) hy
      linarith [hhalf y]
    · have hle_c : (A N).card ≤ B.card := by omega
      obtain ⟨χ, hχ⟩ := exists_inj_subsetDist_eq M hle_c
      rw [subsetMetricSpace_dist_eq, hχ, injSubsetDist_eq_sdiff]
      have hnonempty : (B \ (Finset.univ.image fun x : ↥(A N) ↦ (χ x).val)).Nonempty := by
        by_contra hEmp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmp
        have h1 := Finset.card_le_card hEmp
        have h2 : (Finset.univ.image fun x : ↥(A N) ↦ (χ x).val).card ≤ (A N).card :=
          (Finset.card_image_le).trans (by rw [Finset.card_univ, Fintype.card_coe])
        omega
      obtain ⟨y, hy⟩ := hnonempty
      have hsum1 : 0 ≤ ∑ x : ↥(A N), dist x.val (χ x).val := Finset.sum_nonneg fun _ _ ↦ dist_nonneg
      have hy_le := Finset.single_le_sum (fun z _ ↦ hM.nonneg z) hy
      linarith [hhalf y]
  linarith

/-- Incompleteness witness on `[0, 1]`: with `M(y) = max y (1 - y)` (i.e., `supDistWeight`),
`Finset (Set.Icc (0 : ℝ) 1)` is not complete with respect to the subset metric, witnessed by the
Cauchy sequence `A n = {0, (n + 1)⁻¹}`. -/
theorem not_completeSpace_subsetMetricSpace_unitInterval :
    let _ : BoundedSpace (Set.Icc (0 : ℝ) 1) := boundedSpace_iff.mpr ⟨1, fun a b ↦ by
      rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      exact ⟨by linarith [a.property.1, b.property.2], by linarith [a.property.2, b.property.1]⟩⟩
    let M : Set.Icc (0 : ℝ) 1 → ℝ := fun y ↦ max y.val (1 - y.val)
    let hM : IsSubsetWeight M := by
      have hEq : (fun y : Set.Icc (0 : ℝ) 1 ↦ max y.val (1 - y.val)) = supDistWeight :=
        funext fun y ↦ (supDistWeight_unitInterval y).symm
      change IsSubsetWeight (fun y : Set.Icc (0 : ℝ) 1 ↦ max y.val (1 - y.val))
      rw [hEq]
      exact isSubsetWeight_supDistWeight
    let hpos : ∀ y : Set.Icc (0 : ℝ) 1, 0 < M y := fun y ↦ show 0 < max y.val (1 - y.val) from by
      rcases le_total y.val (1 / 2) with hy | hy
      · exact lt_max_of_lt_right (by linarith)
      · exact lt_max_of_lt_left (by linarith)
    ¬ @CompleteSpace (Finset (Set.Icc (0 : ℝ) 1)) (subsetMetricSpace hM hpos).toUniformSpace := by
  classical
  intro _ M hM hpos hComp
  let I := Set.Icc (0 : ℝ) 1
  let _ : MetricSpace (Finset I) := subsetMetricSpace hM hpos
  let A : ℕ → Finset I := fun n ↦ {unitIntervalZero, unitIntervalInv n}
  have hA_card : ∀ n : ℕ, (A n).card = 2 := fun n ↦
    Finset.card_pair (unitIntervalInv_ne_zero n).symm
  obtain ⟨B, hB⟩ := cauchySeq_tendsto_of_complete (unitInterval_pairSeq_cauchy hM hpos)
  have hM_half : ∀ y : I, (1 / 2 : ℝ) ≤ M y := fun y ↦ by
    rcases le_total y.val (1 / 2) with hy | hy
    · exact (by linarith : (1 / 2 : ℝ) ≤ 1 - y.val).trans (le_max_right _ _)
    · exact hy.trans (le_max_left _ _)
  have hB_card : B.card = 2 := unitInterval_pairSeq_limit_card_eq_two hM hpos hM_half hB
  have hzero_mem : unitIntervalZero ∈ B := by
    by_contra hnot
    have hB_pos : ∀ b ∈ B, 0 < b.val := fun b hb ↦
      lt_of_le_of_ne b.property.1 fun h0 ↦ hnot ((Subtype.ext h0.symm : b = unitIntervalZero) ▸ hb)
    have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b₀, hb₀_mem, hb₀_min⟩ := B.exists_min_image (fun b : I ↦ b.val) hB_ne
    have hδ : 0 < b₀.val := hB_pos b₀ hb₀_mem
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hB b₀.val hδ
    obtain ⟨χ, hχ⟩ := exists_inj_subsetDist_eq M (hB_card ▸ (hA_card N).le)
    have hdist_ge : b₀.val ≤ dist (A N) B := by
      rw [subsetMetricSpace_dist_eq, hχ, injSubsetDist_eq_sdiff]
      have hx₀_mem : unitIntervalZero ∈ A N := Finset.mem_insert_self _ _
      have hterm : dist unitIntervalZero (χ ⟨unitIntervalZero, hx₀_mem⟩).val ≤
          ∑ x : ↥(A N), dist x.val (χ x).val :=
        Finset.single_le_sum (f := fun x : ↥(A N) ↦ dist x.val (χ x).val)
          (fun _ _ ↦ dist_nonneg) (Finset.mem_univ (⟨unitIntervalZero, hx₀_mem⟩ : ↥(A N)))
      have hsum2 : 0 ≤ ∑ y ∈ B \ (Finset.univ.image fun x : ↥(A N) ↦ (χ x).val), M y :=
        Finset.sum_nonneg fun y _ ↦ hM.nonneg y
      have hle_b : b₀.val ≤ (χ ⟨unitIntervalZero, hx₀_mem⟩).val.val :=
        hb₀_min _ (χ ⟨unitIntervalZero, hx₀_mem⟩).property
      have hdist_eq : dist unitIntervalZero (χ ⟨unitIntervalZero, hx₀_mem⟩).val =
          (χ ⟨unitIntervalZero, hx₀_mem⟩).val.val := by
        rw [Subtype.dist_eq, Real.dist_eq]
        change |0 - (χ ⟨unitIntervalZero, hx₀_mem⟩).val.val| =
          (χ ⟨unitIntervalZero, hx₀_mem⟩).val.val
        rw [zero_sub, abs_neg, abs_of_nonneg (χ ⟨unitIntervalZero, hx₀_mem⟩).val.property.1]
      linarith
    linarith [hN N le_rfl]
  have herase_card : (B.erase unitIntervalZero).card = 1 := by
    rw [Finset.card_erase_of_mem hzero_mem, hB_card]
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp herase_card
  have ha_mem_erase : a ∈ B.erase unitIntervalZero := ha_eq ▸ Finset.mem_singleton_self a
  have ha_ne : a ≠ unitIntervalZero := (Finset.mem_erase.mp ha_mem_erase).1
  have ha_pos : 0 < a.val := lt_of_le_of_ne a.property.1 fun h0 ↦ ha_ne (Subtype.ext h0.symm)
  have hB_eq : B = {unitIntervalZero, a} := by
    rw [← Finset.insert_erase hzero_mem, ha_eq]
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hB (a.val / 2) (half_pos ha_pos)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (tendsto_inv_nat_add_one.eventually (eventually_lt_nhds (half_pos ha_pos)))
  let N := max N₁ N₂
  have hinv_lt : (unitIntervalInv N).val < a.val / 2 := hN₂ N (le_max_right _ _)
  obtain ⟨χ, hχ, hfix⟩ := exists_inj_subsetDist_eq_fixing hM (hB_card ▸ (hA_card N).le)
  have hχ0 : (χ ⟨unitIntervalZero, Finset.mem_insert_self _ _⟩).val = unitIntervalZero :=
    hfix ⟨unitIntervalZero, Finset.mem_insert_self _ _⟩ hzero_mem
  have hχa : (χ ⟨unitIntervalInv N, Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _)⟩).val = a := by
    have hmem : (χ ⟨unitIntervalInv N, Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)⟩).val ∈ ({unitIntervalZero, a} : Finset I) :=
      hB_eq ▸ (χ _).property
    rw [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | ha
    · exfalso
      have heq := χ.injective (Subtype.ext (h0.trans hχ0.symm))
      exact (unitIntervalInv_ne_zero N) (congrArg (Subtype.val : ↥(A N) → I) heq)
    · exact ha
  have hdist_ge : a.val / 2 ≤ dist (A N) B := by
    rw [subsetMetricSpace_dist_eq, hχ, injSubsetDist_eq_sdiff]
    have hterm : dist (unitIntervalInv N) a ≤ ∑ x : ↥(A N), dist x.val (χ x).val := by
      calc dist (unitIntervalInv N) a = dist (unitIntervalInv N) (χ ⟨unitIntervalInv N,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩).val := by rw [hχa]
        _ ≤ ∑ x : ↥(A N), dist x.val (χ x).val := Finset.single_le_sum
            (f := fun x : ↥(A N) ↦ dist x.val (χ x).val) (fun _ _ ↦ dist_nonneg)
            (Finset.mem_univ (⟨unitIntervalInv N, Finset.mem_insert_of_mem
              (Finset.mem_singleton_self _)⟩ : ↥(A N)))
    have hsum2 : 0 ≤ ∑ y ∈ B \ (Finset.univ.image fun x : ↥(A N) ↦ (χ x).val), M y :=
      Finset.sum_nonneg fun y _ ↦ hM.nonneg y
    have hda : a.val / 2 ≤ dist (unitIntervalInv N) a := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (by linarith [hinv_lt] : 0 ≤ a.val - (unitIntervalInv N).val)]
      linarith
    linarith
  linarith [hN₁ N (le_max_left _ _)]

/-- Incompleteness witness on a bounded discrete space: `{(n + 1)⁻¹ : ℝ | n : ℕ}` has the
discrete topology and bounded metric, yet `Finset` over it is not complete under the constant
weight `M ≡ 1`. -/
theorem not_completeSpace_subsetMetricSpace_recipNat :
    let R := {x : ℝ // ∃ n : ℕ, x = ((n : ℝ) + 1)⁻¹}
    let _ : DiscreteTopology R := discreteTopology_iff_isOpen_singleton.mpr fun ⟨x, n, hx⟩ ↦ by
      subst hx
      let r : ℝ := ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹
      have hr : 0 < r := by
        dsimp [r]
        have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h2 : (n : ℝ) + 1 < (n : ℝ) + 2 := by linarith
        exact sub_pos.mpr (inv_strictAnti₀ h1 h2)
      rw [show ({⟨((n : ℝ) + 1)⁻¹, n, rfl⟩} : Set R) =
          Metric.ball ⟨((n : ℝ) + 1)⁻¹, n, rfl⟩ r from by
        ext ⟨y, m, rfl⟩
        simp only [Set.mem_singleton_iff, Metric.mem_ball]
        refine ⟨fun h ↦ by rw [h, dist_self]; exact hr, fun h ↦ ?_⟩
        rw [Subtype.dist_eq, Real.dist_eq] at h
        by_contra hm
        have hm_val : m ≠ n := fun hmn ↦ hm (by subst hmn; rfl)
        rcases lt_or_gt_of_ne hm_val with hmn | hnm
        · have hle : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
            inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn.le)
          have hm1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.lt_iff_add_one_le.mp hmn
          have hbig : r ≤ ((m : ℝ) + 1)⁻¹ - ((n : ℝ) + 1)⁻¹ := by
            rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn0
            · omega
            · have h_recip : ((n : ℝ))⁻¹ ≤ ((m : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) hm1
              have hdiff : ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹ ≤
                  ((n : ℝ))⁻¹ - ((n : ℝ) + 1)⁻¹ := by
                have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn0)
                have h1 : ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹ =
                    (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ := by field_simp; ring
                have h2 : (n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹ = ((n : ℝ) * ((n : ℝ) + 1))⁻¹ := by
                  field_simp [hn_ne]; ring
                rw [h1, h2]
                exact inv_anti₀ (by positivity) (by nlinarith)
              linarith
          rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
          linarith
        · have hm_ge : (n : ℝ) + 2 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hnm
          have hle : ((m : ℝ) + 1)⁻¹ ≤ ((n : ℝ) + 2)⁻¹ := inv_anti₀ (by positivity) hm_ge
          have hle' : ((m : ℝ) + 1)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ :=
            hle.trans (inv_anti₀ (by positivity) (by linarith))
          rw [abs_of_nonpos (sub_nonpos.mpr hle')] at h
          dsimp [r] at h
          linarith]
      exact Metric.isOpen_ball
    let M : R → ℝ := fun _ ↦ 1
    let hM : IsSubsetWeight M := isSubsetWeight_const fun x y ↦ by
      obtain ⟨n, hn⟩ := x.property
      obtain ⟨m, hm⟩ := y.property
      rw [Subtype.dist_eq, Real.dist_eq, hn, hm, abs_le]
      have hx0 : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
      have hx1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hy0 : (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ := by positivity
      have hy1 : ((m : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
      exact ⟨by linarith, by linarith⟩
    let hpos : ∀ y : R, 0 < M y := fun _ ↦ zero_lt_one
    ¬ @CompleteSpace (Finset R) (subsetMetricSpace hM hpos).toUniformSpace := by
  intro R _ M hM hpos hComp
  let _ : MetricSpace (Finset R) := subsetMetricSpace hM hpos
  let pt : ℕ → R := fun n ↦ ⟨((n : ℝ) + 1)⁻¹, n, rfl⟩
  let A : ℕ → Finset R := fun n ↦ {pt n}
  have hpt_cauchy : CauchySeq (fun n : ℕ ↦ (pt n).val) := tendsto_inv_nat_add_one.cauchySeq
  have hA_cauchy : CauchySeq A := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hpt_cauchy ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [subsetMetricSpace_dist_eq]
    change subsetDist M {pt m} {pt n} < ε
    rw [subsetDist_singleton, Subtype.dist_eq]
    exact hN m hm n hn
  obtain ⟨B, hB⟩ := cauchySeq_tendsto_of_complete hA_cauchy
  have hB_card : B.card = 1 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hB 1 zero_lt_one
    have hlt : dist (A N) B < 1 := hN N le_rfl
    by_contra hne
    have hge : (1 : ℝ) ≤ dist (A N) B := by
      rcases lt_or_gt_of_ne hne with hltc | hgtc
      · have hB0 : B = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hB0, subsetMetricSpace_dist_eq, subsetDist_empty_right]
        simp [A, M]
      · rw [subsetMetricSpace_dist_eq]
        have hle_card : (A N).card ≤ B.card := by simp only [A, Finset.card_singleton]; omega
        obtain ⟨χ, hχ⟩ := exists_inj_subsetDist_eq M hle_card
        rw [hχ, injSubsetDist_const]
        have hsum1 : 0 ≤ ∑ x : ↥(A N), dist x.val (χ x).val :=
          Finset.sum_nonneg fun _ _ ↦ dist_nonneg
        have hcard1 : (1 : ℝ) ≤ ((B.card - (A N).card : ℕ) : ℝ) := by
          have : (A N).card = 1 := Finset.card_singleton _
          exact_mod_cast (by omega : 1 ≤ B.card - (A N).card)
        linarith
    linarith
  obtain ⟨⟨b, k, rfl⟩, hB_eq⟩ := Finset.card_eq_one.mp hB_card
  have hb_pos : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hB (((k : ℝ) + 1)⁻¹ / 2) (half_pos hb_pos)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (tendsto_inv_nat_add_one.eventually (eventually_lt_nhds (half_pos hb_pos)))
  let N := max N₁ N₂
  have hdist_eq : dist (A N) B = |((N : ℝ) + 1)⁻¹ - ((k : ℝ) + 1)⁻¹| := by
    rw [hB_eq, subsetMetricSpace_dist_eq]
    change subsetDist M {pt N} {⟨((k : ℝ) + 1)⁻¹, k, rfl⟩} = _
    rw [subsetDist_singleton, Subtype.dist_eq, Real.dist_eq]
  have hinv_lt : ((N : ℝ) + 1)⁻¹ < ((k : ℝ) + 1)⁻¹ / 2 := hN₂ N (le_max_right _ _)
  have hge : ((k : ℝ) + 1)⁻¹ / 2 ≤ dist (A N) B := by
    rw [hdist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  linarith [hN₁ N (le_max_left _ _)]

end Witnesses

end Metric
