module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.LocalProduct.Basic

/-!
# Global Bracket, Global Product Structure, and the Global Product Homeomorphism

This module develops global brackets `[x, y]_f` and global product structure of split `(r, u)` for
homeomorphisms of metric spaces, proves rectangular band algebra, equivariance, inversion duality,
promotion to two-sided expansivity and uniform local product structure, and constructs the global
product homeomorphism `W^s(f, p₀) × W^u(f, p₀) ≃ₜ X`.

## Main declarations

- `Dynamics.globalBracket`, `Dynamics.HasGlobalProductSplit`: global bracket `[x, y]_f` and global
  product structure of split `(r, u)`.
- `Dynamics.HasGlobalProductSplit.eq_globalBracket_iff`,
  `Dynamics.HasGlobalProductSplit.globalBracket_globalBracket_left`,
  `Dynamics.HasGlobalProductSplit.globalBracket_globalBracket_right`,
  `Dynamics.HasGlobalProductSplit.zpow_globalBracket`,
  `Dynamics.HasGlobalProductSplit.globalBracket_symm`,
  `Dynamics.HasGlobalProductSplit.symm`: rectangular band algebra, iterate equivariance, and
  inversion duality.
- `Dynamics.HasGlobalProductSplit.isTwoSidedExpansive`,
  `Dynamics.HasGlobalProductSplit.hasLocalProductAt`,
  `Dynamics.HasGlobalProductSplit.hasUniformLocalProductSplit`: promotion to two-sided expansivity
  and pointwise/uniform local product structure.
- `Dynamics.HasGlobalProductSplit.leafProdHomeomorph`: the global product homeomorphism
  `W^s(f, p₀) × W^u(f, p₀) ≃ₜ X`.
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric Set Topology

/-! ### 1. Global bracket and global product structure -/

section Defs

variable {X : Type*} [MetricSpace X]

/-- The global bracket `[x, y]_f` of `x` and `y` under `f : X ≃ₜ X`, choosing a point in
`W^s(f, x) ∩ W^u(f, y)` when nonempty and defaulting to `x` otherwise. -/
noncomputable def globalBracket (f : X ≃ₜ X) (x y : X) : X := by
  classical
  exact if h : (stableSet f x ∩ unstableSet f y).Nonempty then h.some else x

/-- Definitional unfolding of `Dynamics.globalBracket`. -/
lemma globalBracket_def (f : X ≃ₜ X) (x y : X) :
    globalBracket f x y = by
      classical
      exact if h : (stableSet f x ∩ unstableSet f y).Nonempty then h.some else x := rfl

/-- Whenever `W^s(f, x) ∩ W^u(f, y)` is nonempty, `[x, y]_f` belongs to `W^s(f, x) ∩ W^u(f, y)`. -/
theorem globalBracket_mem_of_nonempty {f : X ≃ₜ X} {x y : X}
    (h : (stableSet f x ∩ unstableSet f y).Nonempty) :
    globalBracket f x y ∈ stableSet f x ∩ unstableSet f y := by
  classical
  rw [globalBracket_def, dite_eq_left h]; exact h.some_mem

/-- If `W^s(f, x) ∩ W^u(f, y) = {z}`, then `z = [x, y]_f`. -/
theorem eq_globalBracket_of_inter_eq_singleton {f : X ≃ₜ X} {x y z : X}
    (h : stableSet f x ∩ unstableSet f y = {z}) : z = globalBracket f x y := by
  have hmem := globalBracket_mem_of_nonempty (h ▸ singleton_nonempty z)
  rwa [h, mem_singleton_iff, eq_comm] at hmem

/-- Unique intersection `∃! z, z ∈ W^s(f, x) ∩ W^u(f, y)` characterizes the intersection as the
singleton `{[x, y]_f}`. -/
theorem stableSet_inter_unstableSet_eq_singleton_of_unique {f : X ≃ₜ X} {x y : X}
    (h : ∃! z : X, z ∈ stableSet f x ∩ unstableSet f y) :
    stableSet f x ∩ unstableSet f y = {globalBracket f x y} := by
  obtain ⟨z, hz, huniq⟩ := h
  have hsingle : stableSet f x ∩ unstableSet f y = {z} :=
    Set.ext fun w ↦ ⟨fun hw ↦ mem_singleton_iff.mpr (huniq w hw), fun hw ↦ hw.symm ▸ hz⟩
  rw [← eq_globalBracket_of_inter_eq_singleton hsingle, hsingle]

/-- A homeomorphism `f : X ≃ₜ X` on a metric space `X` has global product structure of split
`(r, u)` if every pair `(x, y)` has a unique intersection point `[x, y]_f` of `W^s(f, x)` and
`W^u(f, y)`, the global bracket `(x, y) ↦ [x, y]_f` is continuous on `X × X`, and there exist
`ε > 0` and `r₀ > 0` providing centered local product charts covering `B(x, r₀)` at every `x : X`
together with uniform forward and backward contraction on `ε`-local plaques. -/
def HasGlobalProductSplit (r u : ℕ) (f : X ≃ₜ X) : Prop :=
  (∀ x y : X, ∃! z : X, z ∈ stableSet f x ∩ unstableSet f y) ∧
    Continuous (fun p : X × X ↦ globalBracket f p.1 p.2) ∧
    ∃ ε > 0, ∃ r₀ > 0,
      (∀ x : X, ∃ h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → X,
        IsLocalProductChart r u f ε h ∧ h (0, 0) = x ∧ Metric.ball x r₀ ⊆ Set.range h) ∧
      (∀ η > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ x : X,
        (∀ w ∈ localStableSet f ε x, dist ((f ^ (m : ℤ)) w) ((f ^ (m : ℤ)) x) ≤ η) ∧
          (∀ w ∈ localUnstableSet f ε x, dist ((f ^ (-(m : ℤ))) w) ((f ^ (-(m : ℤ))) x) ≤ η))

/-- Definitional unfolding of `Dynamics.HasGlobalProductSplit`. -/
lemma hasGlobalProductSplit_def (r u : ℕ) (f : X ≃ₜ X) :
    HasGlobalProductSplit r u f =
      ((∀ x y : X, ∃! z : X, z ∈ stableSet f x ∩ unstableSet f y) ∧
        Continuous (fun p : X × X ↦ globalBracket f p.1 p.2) ∧
        ∃ ε > 0, ∃ r₀ > 0,
          (∀ x : X, ∃ h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → X,
            IsLocalProductChart r u f ε h ∧ h (0, 0) = x ∧ Metric.ball x r₀ ⊆ Set.range h) ∧
          (∀ η > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ x : X,
            (∀ w ∈ localStableSet f ε x, dist ((f ^ (m : ℤ)) w) ((f ^ (m : ℤ)) x) ≤ η) ∧
              (∀ w ∈ localUnstableSet f ε x,
                dist ((f ^ (-(m : ℤ))) w) ((f ^ (-(m : ℤ))) x) ≤ η))) := rfl

/-- Characterization of `Dynamics.HasGlobalProductSplit` by unique continuous global brackets,
uniform centered local product charts, and uniform plaque contraction. -/
@[simp, grind =]
lemma hasGlobalProductSplit_iff {r u : ℕ} {f : X ≃ₜ X} :
    HasGlobalProductSplit r u f ↔
      (∀ x y : X, ∃! z : X, z ∈ stableSet f x ∩ unstableSet f y) ∧
        Continuous (fun p : X × X ↦ globalBracket f p.1 p.2) ∧
        ∃ ε > 0, ∃ r₀ > 0,
          (∀ x : X, ∃ h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → X,
            IsLocalProductChart r u f ε h ∧ h (0, 0) = x ∧ Metric.ball x r₀ ⊆ Set.range h) ∧
          (∀ η > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ x : X,
            (∀ w ∈ localStableSet f ε x, dist ((f ^ (m : ℤ)) w) ((f ^ (m : ℤ)) x) ≤ η) ∧
              (∀ w ∈ localUnstableSet f ε x,
                dist ((f ^ (-(m : ℤ))) w) ((f ^ (-(m : ℤ))) x) ≤ η)) := Iff.rfl

end Defs

/-! ### 2. Rectangular bracket algebra and the global product homeomorphism -/

section BracketAlgebraAndProductHomeomorph

variable {X : Type*} [MetricSpace X] {r u : ℕ} {f : X ≃ₜ X}

/-- Under global product structure, `W^s(f, x) ∩ W^u(f, y) = {[x, y]_f}`. -/
theorem HasGlobalProductSplit.stableSet_inter_unstableSet_eq (hf : HasGlobalProductSplit r u f)
    (x y : X) : stableSet f x ∩ unstableSet f y = {globalBracket f x y} :=
  stableSet_inter_unstableSet_eq_singleton_of_unique (hf.1 x y)

/-- Under global product structure, `[x, y]_f ∈ W^s(f, x)`. -/
theorem HasGlobalProductSplit.mem_stableSet_globalBracket (hf : HasGlobalProductSplit r u f)
    (x y : X) : globalBracket f x y ∈ stableSet f x :=
  (hf.stableSet_inter_unstableSet_eq x y ▸ mem_singleton (globalBracket f x y)).1

/-- Under global product structure, `[x, y]_f ∈ W^u(f, y)`. -/
theorem HasGlobalProductSplit.mem_unstableSet_globalBracket (hf : HasGlobalProductSplit r u f)
    (x y : X) : globalBracket f x y ∈ unstableSet f y :=
  (hf.stableSet_inter_unstableSet_eq x y ▸ mem_singleton (globalBracket f x y)).2

/-- Characterization of `[x, y]_f`: `z = [x, y]_f` if and only if `z ∈ W^s(f, x) ∩ W^u(f, y)`. -/
theorem HasGlobalProductSplit.eq_globalBracket_iff (hf : HasGlobalProductSplit r u f)
    {x y z : X} : z = globalBracket f x y ↔ z ∈ stableSet f x ∩ unstableSet f y := by
  rw [hf.stableSet_inter_unstableSet_eq x y, mem_singleton_iff]

/-- Continuity of the global bracket `(x, y) ↦ [x, y]_f`. -/
theorem HasGlobalProductSplit.continuous_globalBracket (hf : HasGlobalProductSplit r u f) :
    Continuous (fun p : X × X ↦ globalBracket f p.1 p.2) := hf.2.1

/-- Idempotence `[x, x]_f = x` of the global bracket. -/
theorem HasGlobalProductSplit.globalBracket_self (hf : HasGlobalProductSplit r u f) (x : X) :
    globalBracket f x x = x :=
  ((hf.eq_globalBracket_iff).mpr ⟨mem_stableSet_self f x, mem_unstableSet_self f x⟩).symm

/-- Global stable leaf invariance `W^s(f, [x, y]_f) = W^s(f, x)`. -/
theorem HasGlobalProductSplit.stableSet_globalBracket (hf : HasGlobalProductSplit r u f)
    (x y : X) : stableSet f (globalBracket f x y) = stableSet f x :=
  stableSet_eq_of_mem (hf.mem_stableSet_globalBracket x y)

/-- Global unstable leaf invariance `W^u(f, [x, y]_f) = W^u(f, y)`. -/
theorem HasGlobalProductSplit.unstableSet_globalBracket (hf : HasGlobalProductSplit r u f)
    (x y : X) : unstableSet f (globalBracket f x y) = unstableSet f y :=
  unstableSet_eq_of_mem (hf.mem_unstableSet_globalBracket x y)

/-- Left rectangular band identity `[[x, y]_f, z]_f = [x, z]_f`. -/
theorem HasGlobalProductSplit.globalBracket_globalBracket_left (hf : HasGlobalProductSplit r u f)
    (x y z : X) : globalBracket f (globalBracket f x y) z = globalBracket f x z :=
  (hf.eq_globalBracket_iff).mpr
    ⟨hf.stableSet_globalBracket x y ▸ hf.mem_stableSet_globalBracket (globalBracket f x y) z,
      hf.mem_unstableSet_globalBracket _ z⟩

/-- Right rectangular band identity `[x, [y, z]_f]_f = [x, z]_f`. -/
theorem HasGlobalProductSplit.globalBracket_globalBracket_right (hf : HasGlobalProductSplit r u f)
    (x y z : X) : globalBracket f x (globalBracket f y z) = globalBracket f x z :=
  (hf.eq_globalBracket_iff).mpr
    ⟨hf.mem_stableSet_globalBracket x _,
      hf.unstableSet_globalBracket y z ▸ hf.mem_unstableSet_globalBracket x (globalBracket f y z)⟩

/-- Equivariance `f^m([x, y]_f) = [f^m(x), f^m(y)]_f` under all integer iterates `m : ℤ`. -/
theorem HasGlobalProductSplit.zpow_globalBracket (hf : HasGlobalProductSplit r u f) (m : ℤ)
    (x y : X) : (f ^ m) (globalBracket f x y) = globalBracket f ((f ^ m) x) ((f ^ m) y) :=
  (hf.eq_globalBracket_iff).mpr
    ⟨(zpow_mem_stableSet_zpow_iff m).mpr (hf.mem_stableSet_globalBracket x y),
      (zpow_mem_unstableSet_zpow_iff m).mpr (hf.mem_unstableSet_globalBracket x y)⟩

/-- Single-step equivariance `f([x, y]_f) = [f(x), f(y)]_f`. -/
theorem HasGlobalProductSplit.apply_globalBracket (hf : HasGlobalProductSplit r u f) (x y : X) :
    f (globalBracket f x y) = globalBracket f (f x) (f y) := by
  simpa only [zpow_one] using hf.zpow_globalBracket 1 x y

/-- Unpacks the uniform chart and plaque-contraction scales `(ε, r₀)` from
`Dynamics.HasGlobalProductSplit`. -/
theorem HasGlobalProductSplit.exists_uniform_charts_and_contraction
    (hf : HasGlobalProductSplit r u f) :
    ∃ ε > 0, ∃ r₀ > 0,
      (∀ x : X, ∃ h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → X,
        IsLocalProductChart r u f ε h ∧ h (0, 0) = x ∧ Metric.ball x r₀ ⊆ Set.range h) ∧
      (∀ η > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ x : X,
        (∀ w ∈ localStableSet f ε x, dist ((f ^ (m : ℤ)) w) ((f ^ (m : ℤ)) x) ≤ η) ∧
          (∀ w ∈ localUnstableSet f ε x, dist ((f ^ (-(m : ℤ))) w) ((f ^ (-(m : ℤ))) x) ≤ η)) :=
  hf.2.2

/-- Uniform forward plaque contraction at scale `ε` forces `W^s_ε(f, x) ⊆ W^s(f, x)`. -/
theorem HasGlobalProductSplit.localStableSet_subset_stableSet_of_contraction {ε : ℝ}
    (hcon : ∀ η > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ x : X,
      (∀ w ∈ localStableSet f ε x, dist ((f ^ (m : ℤ)) w) ((f ^ (m : ℤ)) x) ≤ η) ∧
        (∀ w ∈ localUnstableSet f ε x, dist ((f ^ (-(m : ℤ))) w) ((f ^ (-(m : ℤ))) x) ≤ η))
    (x : X) : localStableSet f ε x ⊆ stableSet f x := fun w hw ↦ by
  rw [mem_stableSet_iff, Metric.tendsto_atTop]; intro η hη
  obtain ⟨N, hN⟩ := hcon (η / 2) (half_pos hη)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
  exact ((hN n hn x).1 w hw).trans_lt (half_lt_self hη)

/-- Uniform backward plaque contraction at scale `ε` forces `W^u_ε(f, x) ⊆ W^u(f, x)`. -/
theorem HasGlobalProductSplit.localUnstableSet_subset_unstableSet_of_contraction {ε : ℝ}
    (hcon : ∀ η > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ x : X,
      (∀ w ∈ localStableSet f ε x, dist ((f ^ (m : ℤ)) w) ((f ^ (m : ℤ)) x) ≤ η) ∧
        (∀ w ∈ localUnstableSet f ε x, dist ((f ^ (-(m : ℤ))) w) ((f ^ (-(m : ℤ))) x) ≤ η))
    (x : X) : localUnstableSet f ε x ⊆ unstableSet f x := fun w hw ↦ by
  rw [mem_unstableSet_iff, Metric.tendsto_atTop]; intro η hη
  obtain ⟨N, hN⟩ := hcon (η / 2) (half_pos hη)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
  exact ((hN n hn x).2 w hw).trans_lt (half_lt_self hη)

/-- Global product structure with plaque contraction at scale `ε > 0` implies two-sided
`ε`-expansivity. -/
theorem HasGlobalProductSplit.isTwoSidedExpansiveWith_of_contraction
    (hf : HasGlobalProductSplit r u f) {ε : ℝ} (hε : 0 < ε)
    (hcon : ∀ η > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ x : X,
      (∀ w ∈ localStableSet f ε x, dist ((f ^ (m : ℤ)) w) ((f ^ (m : ℤ)) x) ≤ η) ∧
        (∀ w ∈ localUnstableSet f ε x, dist ((f ^ (-(m : ℤ))) w) ((f ^ (-(m : ℤ))) x) ≤ η)) :
    IsTwoSidedExpansiveWith ε f :=
  isTwoSidedExpansiveWith_iff.mpr ⟨hε, fun x _ hxy ↦
    (((hf.eq_globalBracket_iff).mpr
      ⟨HasGlobalProductSplit.localStableSet_subset_stableSet_of_contraction hcon x
        fun n ↦ hxy (n : ℤ),
      HasGlobalProductSplit.localUnstableSet_subset_unstableSet_of_contraction hcon x
        fun n ↦ hxy (-(n : ℤ))⟩).trans (hf.globalBracket_self x)).symm⟩

/-- Every homeomorphism with global product structure of split `(r, u)` is two-sided expansive. -/
theorem HasGlobalProductSplit.isTwoSidedExpansive (hf : HasGlobalProductSplit r u f) :
    IsTwoSidedExpansive f := by
  obtain ⟨ε, hε, _, -, -, hcon⟩ := hf.exists_uniform_charts_and_contraction
  exact isTwoSidedExpansive_iff.mpr ⟨ε, hf.isTwoSidedExpansiveWith_of_contraction hε hcon⟩

/-- Every homeomorphism with global product structure of split `(r, u)` satisfies pointwise local
product structure `Dynamics.HasLocalProductAt r u f x` at every `x : X`. -/
theorem HasGlobalProductSplit.hasLocalProductAt
    (hf : HasGlobalProductSplit r u f) (x : X) : HasLocalProductAt r u f x := by
  obtain ⟨ε, -, _, -, hcharts, hcon⟩ := hf.exists_uniform_charts_and_contraction
  obtain ⟨h, hh, h0, -⟩ := hcharts x
  let U : Set X := Set.range h
  have hxU : x ∈ U := ⟨(0, 0), h0⟩
  let ψ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) ≃ₜ ↥U := hh.1.toHomeomorph
  let φ : ↥U ≃ₜ EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) := ψ.symm
  have hφ_apply (z : ↥U) : h (φ z) = z.val := congrArg Subtype.val (ψ.apply_symm_apply z)
  have hslice_s (z w : ↥U) (h2 : (φ w).2 = (φ z).2) : w.val ∈ localStableSet f ε z.val := by
    have hmem : w.val ∈ h '' (Set.univ ×ˢ {(φ z).2}) :=
      ⟨φ w, ⟨mem_univ _, mem_singleton_iff.mpr h2⟩, hφ_apply w⟩
    rw [(hh.2 (φ z).1 (φ z).2).1] at hmem
    have hmem1 := hmem.1; have hz_eq : h ((φ z).1, (φ z).2) = z.val := hφ_apply z
    rwa [hz_eq] at hmem1
  have hslice_u (z w : ↥U) (h1 : (φ w).1 = (φ z).1) : w.val ∈ localUnstableSet f ε z.val := by
    have hmem : w.val ∈ h '' ({(φ z).1} ×ˢ Set.univ) :=
      ⟨φ w, ⟨mem_singleton_iff.mpr h1, mem_univ _⟩, hφ_apply w⟩
    rw [(hh.2 (φ z).1 (φ z).2).2] at hmem
    have hmem1 := hmem.1; have hz_eq : h ((φ z).1, (φ z).2) = z.val := hφ_apply z
    rwa [hz_eq] at hmem1
  refine hasLocalProductAt_iff.mpr ⟨U, hh.1.isOpen_range, hxU, φ,
    ψ.injective (Subtype.ext ((hφ_apply ⟨x, hxU⟩).trans h0.symm)),
    fun z w ↦ ⟨fun h2 ↦ HasGlobalProductSplit.localStableSet_subset_stableSet_of_contraction
      hcon z.val (hslice_s z w h2),
      fun h1 ↦ HasGlobalProductSplit.localUnstableSet_subset_unstableSet_of_contraction
        hcon z.val (hslice_u z w h1)⟩,
    fun q _ η hη ↦ ?_⟩
  obtain ⟨N, hN⟩ := hcon η hη
  have hfin (k : ℤ) : ∃ δ > 0, ∀ y : X, dist y q < δ →
      dist ((f ^ k) y) ((f ^ k) q) < η / 2 :=
    Metric.continuousAt_iff.mp (f ^ k).continuous.continuousAt (η / 2) (half_pos hη)
  choose δ_pos hδ_pos_gt hδ_pos using fun m : Fin N ↦ hfin (m.val : ℤ)
  choose δ_neg hδ_neg_gt hδ_neg using fun m : Fin N ↦ hfin (-(m.val : ℤ))
  let S : Finset ℝ := (Finset.univ.image δ_pos) ∪ (Finset.univ.image δ_neg)
  let δ : ℝ := S.fold min 1 id
  have hδ_gt : 0 < δ := by
    rw [Finset.lt_fold_min]; refine ⟨zero_lt_one, fun s hs ↦ ?_⟩
    rcases Finset.mem_union.mp hs with hr1 | hr2
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hr1; exact hδ_pos_gt m
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hr2; exact hδ_neg_gt m
  have hδ_le_pos (m : Fin N) : δ ≤ δ_pos m := by
    rw [Finset.fold_min_le]
    exact Or.inr ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ m)),
      le_rfl⟩
  have hδ_le_neg (m : Fin N) : δ ≤ δ_neg m := by
    rw [Finset.fold_min_le]
    exact Or.inr ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ m)),
      le_rfl⟩
  refine ⟨δ, hδ_gt, fun z hz w hw ↦ ⟨fun h2 n ↦ ?_, fun h1 n ↦ ?_⟩⟩
  · rcases lt_or_ge n N with hn | hn
    · linarith [hδ_pos ⟨n, hn⟩ z.val (lt_of_lt_of_le (Metric.mem_ball.mp hz) (hδ_le_pos ⟨n, hn⟩)),
        hδ_pos ⟨n, hn⟩ w.val (lt_of_lt_of_le (Metric.mem_ball.mp hw) (hδ_le_pos ⟨n, hn⟩)),
        dist_triangle_right ((f ^ (n : ℤ)) z.val) ((f ^ (n : ℤ)) w.val) ((f ^ (n : ℤ)) q)]
    · rw [dist_comm]; exact (hN n hn z.val).1 w.val (hslice_s z w h2)
  · rcases lt_or_ge n N with hn | hn
    · linarith [hδ_neg ⟨n, hn⟩ z.val (lt_of_lt_of_le (Metric.mem_ball.mp hz) (hδ_le_neg ⟨n, hn⟩)),
        hδ_neg ⟨n, hn⟩ w.val (lt_of_lt_of_le (Metric.mem_ball.mp hw) (hδ_le_neg ⟨n, hn⟩)),
        dist_triangle_right ((f ^ (-(n : ℤ))) z.val) ((f ^ (-(n : ℤ))) w.val) ((f ^ (-(n : ℤ))) q)]
    · rw [dist_comm]; exact (hN n hn z.val).2 w.val (hslice_u z w h1)

/-- Every homeomorphism with global product structure of split `(r, u)` satisfies uniform local
product structure of split `(r, u)`. -/
theorem HasGlobalProductSplit.hasUniformLocalProductSplit
    (hf : HasGlobalProductSplit r u f) : HasUniformLocalProductSplit r u f := by
  obtain ⟨ε, hε, r₀, hr₀, hcharts, -⟩ := hf.exists_uniform_charts_and_contraction
  exact hasUniformLocalProductSplit_iff.mpr
    ⟨Set.eq_univ_iff_forall.mpr fun x ↦ mem_localProductLocus_iff.mpr (hf.hasLocalProductAt x),
      ε, hε, r₀, hr₀, hcharts⟩

/-- Inversion formula `[x, y]_{f⁻¹} = [y, x]_f` for the global bracket. -/
theorem HasGlobalProductSplit.globalBracket_symm (hf : HasGlobalProductSplit r u f) (x y : X) :
    globalBracket f.symm x y = globalBracket f y x := by
  refine (eq_globalBracket_of_inter_eq_singleton ?_).symm
  rw [← unstableSet_eq_stableSet_symm, unstableSet_eq_stableSet_symm f.symm y,
    Homeomorph.symm_symm, inter_comm]
  exact hf.stableSet_inter_unstableSet_eq y x

/-- Inversion duality: if `f` has global product structure of split `(r, u)`, then `f⁻¹` has global
product structure of split `(u, r)`. -/
theorem HasGlobalProductSplit.symm (hf : HasGlobalProductSplit r u f) :
    HasGlobalProductSplit u r f.symm := by
  refine ⟨fun x y ↦ ?_, ?_, ?_⟩
  · refine ⟨globalBracket f y x, ?_, fun z hz ↦ ?_⟩
    · rw [← unstableSet_eq_stableSet_symm, unstableSet_eq_stableSet_symm f.symm y,
        Homeomorph.symm_symm]
      exact ⟨hf.mem_unstableSet_globalBracket y x, hf.mem_stableSet_globalBracket y x⟩
    · rw [← unstableSet_eq_stableSet_symm, unstableSet_eq_stableSet_symm f.symm y,
        Homeomorph.symm_symm, inter_comm] at hz
      exact (hf.eq_globalBracket_iff).mpr hz
  · have heq : (fun p : X × X ↦ globalBracket f.symm p.1 p.2) =
        fun p : X × X ↦ globalBracket f p.2 p.1 := funext fun p ↦ hf.globalBracket_symm p.1 p.2
    rw [heq]; exact hf.continuous_globalBracket.comp continuous_swap
  · obtain ⟨ε, hε, r₀, hr₀, hcharts, hcon⟩ := hf.exists_uniform_charts_and_contraction
    refine ⟨ε, hε, r₀, hr₀, fun x ↦ ?_, fun η hη ↦ ?_⟩
    · obtain ⟨h, hh, h0, hball⟩ := hcharts x
      exact ⟨h ∘ Prod.swap, hh.symm, h0, (Prod.swap_bijective.surjective.range_comp h).symm ▸ hball⟩
    · obtain ⟨N, hN⟩ := hcon η hη
      refine ⟨N, fun m hm x ↦ ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩⟩
      · rw [show f.symm = f⁻¹ from rfl, inv_zpow, ← zpow_neg]
        rw [← localUnstableSet_eq_localStableSet_symm] at hw
        exact (hN m hm x).2 w hw
      · rw [show f.symm = f⁻¹ from rfl, inv_zpow, ← zpow_neg, neg_neg]
        rw [localUnstableSet_eq_localStableSet_symm, Homeomorph.symm_symm] at hw
        exact (hN m hm x).1 w hw

/-- **Global product homeomorphism**: for any basepoint `p₀ : X`, `(s, w) ↦ [w, s]_f` is a
homeomorphism `W^s(f, p₀) × W^u(f, p₀) ≃ₜ X` with inverse `z ↦ ([p₀, z]_f, [z, p₀]_f)`. -/
noncomputable def HasGlobalProductSplit.leafProdHomeomorph (hf : HasGlobalProductSplit r u f)
    (p₀ : X) : (↥(stableSet f p₀) × ↥(unstableSet f p₀)) ≃ₜ X where
  toFun q := globalBracket f q.2.val q.1.val
  invFun z :=
    (⟨globalBracket f p₀ z, hf.mem_stableSet_globalBracket p₀ z⟩,
      ⟨globalBracket f z p₀, hf.mem_unstableSet_globalBracket z p₀⟩)
  left_inv := fun ⟨⟨s, hs⟩, ⟨w, hw⟩⟩ ↦
    Prod.ext
      (Subtype.ext ((hf.globalBracket_globalBracket_right p₀ w s).trans
        ((hf.eq_globalBracket_iff).mpr ⟨hs, mem_unstableSet_self f s⟩).symm))
      (Subtype.ext ((hf.globalBracket_globalBracket_left w s p₀).trans
        ((hf.eq_globalBracket_iff).mpr ⟨mem_stableSet_self f w, hw⟩).symm))
  right_inv z :=
    (hf.globalBracket_globalBracket_left z p₀ (globalBracket f p₀ z)).trans
      ((hf.globalBracket_globalBracket_right z p₀ z).trans (hf.globalBracket_self z))
  continuous_toFun :=
    hf.continuous_globalBracket.comp
      ((continuous_subtypeVal.comp continuous_snd).prodMk
        (continuous_subtypeVal.comp continuous_fst))
  continuous_invFun :=
    Continuous.prodMk
      (Continuous.subtype_mk
        (hf.continuous_globalBracket.comp (continuous_const.prodMk continuous_id)) _)
      (Continuous.subtype_mk
        (hf.continuous_globalBracket.comp (continuous_id.prodMk continuous_const)) _)

/-- Evaluation of `HasGlobalProductSplit.leafProdHomeomorph` on a pair of points in the stable and
unstable leaves through `p₀`. -/
@[simp, grind =]
lemma HasGlobalProductSplit.leafProdHomeomorph_apply (hf : HasGlobalProductSplit r u f) (p₀ : X)
    (q : ↥(stableSet f p₀) × ↥(unstableSet f p₀)) :
    hf.leafProdHomeomorph p₀ q = globalBracket f q.2.val q.1.val := rfl

/-- Evaluation of the inverse of `HasGlobalProductSplit.leafProdHomeomorph` via global brackets
with `p₀`. -/
@[simp, grind =]
lemma HasGlobalProductSplit.leafProdHomeomorph_symm_apply (hf : HasGlobalProductSplit r u f)
    (p₀ z : X) :
    (hf.leafProdHomeomorph p₀).symm z =
      (⟨globalBracket f p₀ z, hf.mem_stableSet_globalBracket p₀ z⟩,
        ⟨globalBracket f z p₀, hf.mem_unstableSet_globalBracket z p₀⟩) := rfl

end BracketAlgebraAndProductHomeomorph

end Dynamics
