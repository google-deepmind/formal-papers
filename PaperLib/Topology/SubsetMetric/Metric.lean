module

public import PaperLib.Topology.SubsetMetric.Basic
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-!
# Subset Metric Spaces, Cardinality Stabilization, and Completeness

This module equips `Finset X` with pseudometric and metric structures induced by
`Metric.subsetDist`, provides the type synonym `Metric.SubsetSpace` for typeclass inference,
proves cardinality stabilization for Cauchy sequences, characterizes completeness for
strictly positive subset weights by completeness and discreteness of the base, and records concrete
non-metric singleton and incompleteness witnesses.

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
- `PaperLib.Topology.SubsetMetric.completeSpace_subsetMetricSpace_iff`: the converse using the
  singleton stratum and two-point collisions at non-isolated points.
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

/-- Different cardinalities cost at least the uniform lower bound on weights. -/
private theorem le_subsetDist_of_card_ne {M : X → ℝ} (hM : IsSubsetWeight M) {C : ℝ}
    (hCle : ∀ y : X, C ≤ M y) {A B : Finset X} (hne : A.card ≠ B.card) :
    C ≤ subsetDist M A B := by
  classical
  suffices aux : ∀ S T : Finset X, S.card < T.card → C ≤ subsetDist M S T by
    rcases lt_or_gt_of_ne hne with h | h
    · exact aux A B h
    · rw [subsetDist_comm]; exact aux B A h
  intro S T h
  obtain ⟨χ, hχ⟩ := exists_inj_subsetDist_eq M h.le
  have hne : (T \ (Finset.univ.image fun x : S ↦ (χ x).val)).Nonempty := by
    by_contra! he
    have hc := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp he)
    have hi : (Finset.univ.image fun x : S ↦ (χ x).val).card ≤ S.card :=
      Finset.card_image_le.trans (by simp)
    omega
  obtain ⟨y, hy⟩ := hne
  rw [hχ, injSubsetDist_eq_sdiff]
  exact (hCle y).trans ((Finset.single_le_sum (fun z _ ↦ hM.nonneg z) hy).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)))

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
  exact hdist.not_ge (le_subsetDist_of_card_ne hM hCle hne)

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

private theorem card_eq_of_subset_limit {M : X → ℝ} (hM : IsSubsetWeight M)
    (hpos : ∀ y : X, 0 < M y) {A : ℕ → Finset X} {B : Finset X} {k : ℕ}
    (hc : ∀ n, (A n).card = k)
    (ht : @Tendsto ℕ (Finset X) A atTop
      (@nhds _ (subsetMetricSpace hM hpos).toUniformSpace.toTopologicalSpace B)) :
    B.card = k := by
  let _ : MetricSpace (Finset X) := subsetMetricSpace hM hpos
  obtain ⟨C, hC, hCle⟩ := exists_pos_le_of_forall_pos hM hpos
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp ht C hC
  by_contra hne
  exact (hn n le_rfl).not_ge (le_subsetDist_of_card_ne hM hCle (by rwa [hc n, ne_comm]))

/-- A convergent sequence in the singleton stratum cannot leave it. In particular, if the
finite-subset metric is complete then the original metric is complete. -/
private theorem completeSpace_of_completeSpace_subsetMetricSpace {M : X → ℝ} (hM : IsSubsetWeight M)
    (hpos : ∀ y : X, 0 < M y)
    (hc : @CompleteSpace (Finset X) (subsetMetricSpace hM hpos).toUniformSpace) :
    CompleteSpace X := by
  let _ : MetricSpace (Finset X) := subsetMetricSpace hM hpos
  let _ := hc
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hi : Isometry (fun x : X ↦ ({x} : Finset X)) :=
    Isometry.of_dist_eq (subsetDist_singleton M)
  obtain ⟨B, hB⟩ := cauchySeq_tendsto_of_complete (hi.uniformContinuous.comp_cauchySeq hu)
  have hcard : B.card = 1 :=
    card_eq_of_subset_limit hM hpos (fun n ↦ Finset.card_singleton (u n)) hB
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hcard
  exact ⟨b, hi.isUniformInducing.isInducing.tendsto_nhds_iff.mpr hB⟩

/-- Common-point cancellation turns a pair of two-point configurations into singletons. -/
private theorem subsetDist_pair_pair {M : X → ℝ} (hM : IsSubsetWeight M) [DecidableEq X]
    {a b c : X} (hb : b ≠ a) (hc : c ≠ a) :
    subsetDist M {a, b} {a, c} = dist b c := by
  by_cases e : b = c
  · subst c; simp [subsetDist_self hM.nonneg]
  have sd {u v : X} (hu : u ≠ a) (huv : u ≠ v) :
      ({a, u} : Finset X) \ {a, v} = {u} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    grind
  rw [subsetDist_sdiff hM, sd hb e, sd hc (Ne.symm e), subsetDist_singleton]

/-- If distinct points of the base space converge to `a`, the two-point sets `{a, u n}`
form a Cauchy sequence whose only possible limit would have both points equal to `a`. -/
private theorem not_completeSpace_of_collision {M : X → ℝ} (hM : IsSubsetWeight M)
    (hpos : ∀ y : X, 0 < M y) {a : X} {u : ℕ → X} (hu : ∀ n, u n ≠ a)
    (ht : Tendsto u atTop (𝓝 a)) :
    ¬ @CompleteSpace (Finset X) (subsetMetricSpace hM hpos).toUniformSpace := by
  classical
  let _ : MetricSpace (Finset X) := subsetMetricSpace hM hpos
  let A : ℕ → Finset X := fun n ↦ {a, u n}
  have hcard : ∀ n, (A n).card = 2 := fun n ↦ Finset.card_pair (hu n).symm
  have hA : CauchySeq A := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    change subsetDist M {a, u m} {a, u n} < ε
    rw [subsetDist_pair_pair hM (hu m) (hu n)]
    exact hN m hm n hn
  intro hcomp
  let _ := hcomp
  obtain ⟨B, hB⟩ := cauchySeq_tendsto_of_complete hA
  have hc := card_eq_of_subset_limit hM hpos hcard hB
  obtain ⟨y, hy, hya⟩ : ∃ y ∈ B, y ≠ a := by
    by_contra! h
    have hs : B ⊆ {a} := fun x hx ↦ Finset.mem_singleton.mpr (h x hx)
    have := Finset.card_le_card hs
    simp [hc] at this
  have hd := dist_pos.mpr hya
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hB (dist y a / 2) (half_pos hd)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ht (dist y a / 2) (half_pos hd)
  let n := max N K
  obtain ⟨χ, hχ⟩ := exists_inj_subsetDist_eq M (show B.card ≤ (A n).card by rw [hc, hcard])
  let z := χ ⟨y, hy⟩
  have hzy : dist y z.val ≤ subsetDist M B (A n) := by
    rw [hχ, injSubsetDist_eq_sdiff]
    exact (Finset.single_le_sum (f := fun x : B ↦ dist x.val (χ x).val)
      (fun _ _ ↦ dist_nonneg) (Finset.mem_univ (⟨y, hy⟩ : B))).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun x _ ↦ hM.nonneg x))
  have hsmall : subsetDist M B (A n) < dist y a / 2 := by
    rw [subsetDist_comm]; exact hN n (le_max_left ..)
  have hz : z.val = a ∨ z.val = u n := by
    exact Finset.mem_insert.mp z.property |>.imp_right Finset.mem_singleton.mp
  rcases hz with hz | hz
  · rw [hz] at hzy; linarith
  · have hb := hK n (le_max_right ..)
    rw [hz] at hzy
    linarith [dist_triangle y (u n) a]

/-- Complete metric space instance on `SubsetSpace M` when `X` is discrete and complete and
`M` is strictly positive everywhere. -/
noncomputable instance SubsetSpace.instCompleteSpace [DiscreteTopology X] [CompleteSpace X]
    (M : X → ℝ) [hM : Fact (IsSubsetWeight M)] [hpos : Fact (∀ y : X, 0 < M y)] :
    CompleteSpace (SubsetSpace M) :=
  completeSpace_subsetMetricSpace_of_discrete hM.out hpos.out

end Completeness

end Metric

namespace PaperLib.Topology.SubsetMetric

open Metric

variable {X : Type*} [MetricSpace X]

/-- Exact completeness criterion for the strictly positive subset metric. Discreteness is
topological; no positive uniform separation of distinct points of `X` is assumed. This
strengthens the sufficient direction and the collision example in Remark 3 of Castro et al.
(2023), arXiv:2302.13433. -/
theorem completeSpace_subsetMetricSpace_iff {M : X → ℝ} (hM : IsSubsetWeight M)
    (hpos : ∀ y : X, 0 < M y) :
    @CompleteSpace (Finset X) (subsetMetricSpace hM hpos).toUniformSpace ↔
      CompleteSpace X ∧ DiscreteTopology X := by
  constructor
  · intro hc
    refine ⟨completeSpace_of_completeSpace_subsetMetricSpace hM hpos hc,
      discreteTopology_iff_isOpen_singleton.mpr fun a ↦ ?_⟩
    by_contra h
    have hcl : a ∈ closure ({a} : Set X)ᶜ := by
      rw [closure_compl, Set.mem_compl_iff]
      intro ha
      apply h
      refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
      obtain rfl : x = a := Set.mem_singleton_iff.mp hx
      exact mem_interior_iff_mem_nhds.mp ha
    obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hcl
    exact not_completeSpace_of_collision hM hpos hu ht hc
  · rintro ⟨_, _⟩
    exact completeSpace_subsetMetricSpace_of_discrete hM hpos

end PaperLib.Topology.SubsetMetric

namespace Metric

/-! ### Non-Metric Singleton and Incompleteness Witnesses -/

section Witnesses

open PaperLib.Topology.SubsetMetric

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
  intro _ M hM hpos hc
  let _ := ((completeSpace_subsetMetricSpace_iff hM hpos).mp hc).2
  have ht : Tendsto unitIntervalInv atTop (𝓝 unitIntervalZero) :=
    tendsto_subtype_rng.mpr tendsto_inv_nat_add_one
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually
    ((isOpen_discrete ({unitIntervalZero} : Set _)).mem_nhds (Set.mem_singleton _)))
  exact unitIntervalInv_ne_zero N (hN N le_rfl)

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
  let _ : CompleteSpace R := ((completeSpace_subsetMetricSpace_iff hM hpos).mp hComp).1
  let pt : ℕ → R := fun n ↦ ⟨((n : ℝ) + 1)⁻¹, n, rfl⟩
  have hpt : CauchySeq pt := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp tendsto_inv_nat_add_one.cauchySeq ε hε
    exact ⟨N, fun m hm n hn ↦ hN m hm n hn⟩
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := cauchySeq_tendsto_of_complete hpt
  have heq := tendsto_nhds_unique (tendsto_subtype_rng.mp hk) tendsto_inv_nat_add_one
  exact (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹).ne' heq

end Witnesses

end Metric
