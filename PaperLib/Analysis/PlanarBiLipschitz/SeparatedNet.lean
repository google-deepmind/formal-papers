module

public import PaperLib.Analysis.PlanarBiLipschitz.Basic
public import PaperLib.Topology.MetricSpace.SeparatedSet

import PaperLib.Analysis.PlanarBiLipschitz.Switching

/-!
# Metric `R`-Nets, Separated Nets, the Planar Integer Lattice, and Separated-Net Reduction

This module develops non-strict `R`-nets (`Metric.IsNetBy`) and `(r, R)`-separated nets
(`Metric.IsSeparatedNet`, reusing `Metric.IsSeparatedBy` from
`PaperLib.Topology.MetricSpace.SeparatedSet`) on pseudometric spaces, defines the planar integer
lattice `EuclideanSpace.intLattice2`, and proves under standard Lean axioms the planar
separated-net reduction reducing bi-Lipschitz extension from any `(r, R)`-separated net in `ℝ²` to
bi-Lipschitz extension from `ℤ²`.

## Main declarations

- `Metric.IsNetBy`, `Metric.isNetBy_def`, `Metric.isNetBy_iff`, `Metric.IsNetBy.mono`,
  `Metric.IsNetBy.superset`, `Metric.IsNetBy.nonempty`, `Metric.isNetBy_univ`,
  `Metric.IsSeparatedBy.finite_inter_closedBall`, `Metric.IsSeparatedBy.isClosed_of_properSpace`,
  `Metric.isNetBy_iff_forall_infDist_le`: non-strict `R`-nets, closedness of separated sets in
  proper metric spaces, and exact `infDist` characterization.
- `Metric.IsSeparatedNet`, `Metric.isSeparatedNet_def`, `Metric.isSeparatedNet_iff`,
  `Metric.IsSeparatedNet.isSeparatedBy`, `Metric.IsSeparatedNet.isNetBy`,
  `Metric.IsSeparatedNet.nonempty`, `Metric.IsSeparatedNet.le_two_mul_radius`: `(r, R)`-separated
  nets (Delone sets) and the universal radius lower bound `r / 2 ≤ R` in nontrivial real normed
  spaces.
- `Metric.isNetBy_half_range_intCast`, `Metric.isSeparatedNet_range_intCast`,
  `Metric.not_isNetBy_empty`, `Metric.not_isNetBy_singleton_zero`,
  `Metric.not_isSeparatedNet_empty`, `Metric.not_isSeparatedNet_singleton_zero`: nontrivial
  positive and negative net witnesses on `ℝ`.
- `EuclideanSpace.intLattice2`, `EuclideanSpace.intLattice2_def`,
  `EuclideanSpace.mem_intLattice2_iff`, `EuclideanSpace.intPt_mem_intLattice2`,
  `EuclideanSpace.zero_mem_intLattice2`, `EuclideanSpace.not_mem_intLattice2_half`,
  `EuclideanSpace.isSeparatedBy_one_intLattice2`, `EuclideanSpace.isNetBy_intLattice2`,
  `EuclideanSpace.isSeparatedNet_intLattice2`: the planar integer lattice `ℤ² ⊆ ℝ²` as a
  `(1, √2 / 2)`-separated net.
- `EuclideanSpace.exists_separatedNet_lattice_reduction`,
  `EuclideanSpace.exists_separatedNet_extension_of_lattice_extension`: planar separated-net-to-`ℤ²`
  bi-Lipschitz reduction and conditional extension transfer under standard Lean axioms.

## References

* Michael Dymond, Vojtěch Kaluža, *Planar bilipschitz extension from separated nets*,
  arXiv:2410.22294 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Set

/-! ### Metric `R`-Nets and `(r, R)`-Separated Nets -/

namespace Metric

section NetDefinitions

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset `A` of a pseudometric space is an *`R`-net* if every point of the space lies within
distance `R` of some point of `A`. -/
def IsNetBy (R : ℝ) (A : Set X) : Prop := ∀ x : X, ∃ a ∈ A, dist x a ≤ R

/-- Explicit equational unfolding of `Metric.IsNetBy`. -/
theorem isNetBy_def (R : ℝ) (A : Set X) : IsNetBy R A = ∀ x : X, ∃ a ∈ A, dist x a ≤ R := rfl

/-- A subset `A` is an `R`-net if and only if every point `x` admits `a ∈ A` with `dist x a ≤ R`.
-/
@[simp, grind =]
theorem isNetBy_iff {R : ℝ} {A : Set X} : IsNetBy R A ↔ ∀ x : X, ∃ a ∈ A, dist x a ≤ R := Iff.rfl

/-- A subset `A` of a pseudometric space is an *`(r, R)`-separated net* (Delone set) if it is both
`r`-separated and an `R`-net. -/
def IsSeparatedNet (r R : ℝ) (A : Set X) : Prop := IsSeparatedBy r A ∧ IsNetBy R A

/-- Explicit equational unfolding of `Metric.IsSeparatedNet`. -/
theorem isSeparatedNet_def (r R : ℝ) (A : Set X) :
    IsSeparatedNet r R A = (IsSeparatedBy r A ∧ IsNetBy R A) := rfl

/-- A subset `A` is an `(r, R)`-separated net if and only if it is `r`-separated and an `R`-net. -/
@[simp, grind =]
theorem isSeparatedNet_iff {r R : ℝ} {A : Set X} :
    IsSeparatedNet r R A ↔ IsSeparatedBy r A ∧ IsNetBy R A := Iff.rfl

end NetDefinitions

section NetAPI

variable {X : Type*} [PseudoMetricSpace X] {r R R₁ R₂ : ℝ} {A B : Set X}

/-- Monotonicity of `Metric.IsNetBy` in the covering radius `R`. -/
theorem IsNetBy.mono (hA : IsNetBy R₁ A) (hR : R₁ ≤ R₂) : IsNetBy R₂ A :=
  fun x ↦ let ⟨a, ha, hdist⟩ := hA x; ⟨a, ha, hdist.trans hR⟩

/-- Any superset of an `R`-net is an `R`-net. -/
theorem IsNetBy.superset (hA : IsNetBy R A) (hAB : A ⊆ B) : IsNetBy R B :=
  fun x ↦ let ⟨a, ha, hdist⟩ := hA x; ⟨a, hAB ha, hdist⟩

/-- Every `R`-net in a nonempty pseudometric space is nonempty. -/
theorem IsNetBy.nonempty [Nonempty X] (hA : IsNetBy R A) : A.Nonempty :=
  let ⟨x⟩ := ‹Nonempty X›; let ⟨a, ha, _⟩ := hA x; ⟨a, ha⟩

/-- The whole space `Set.univ` is an `R`-net for every `0 ≤ R`. -/
theorem isNetBy_univ (hR : 0 ≤ R) : IsNetBy R (univ : Set X) :=
  fun x ↦ ⟨x, mem_univ x, by simpa using hR⟩

/-- An `(r, R)`-separated net is `r`-separated. -/
theorem IsSeparatedNet.isSeparatedBy (hA : IsSeparatedNet r R A) : IsSeparatedBy r A := hA.1

/-- An `(r, R)`-separated net is an `R`-net. -/
theorem IsSeparatedNet.isNetBy (hA : IsSeparatedNet r R A) : IsNetBy R A := hA.2

/-- Every `(r, R)`-separated net in a nonempty pseudometric space is nonempty. -/
theorem IsSeparatedNet.nonempty [Nonempty X] (hA : IsSeparatedNet r R A) : A.Nonempty :=
  hA.isNetBy.nonempty

/-- In a proper pseudometric space, a closed nonempty subset `A` is an `R`-net if and only if
`infDist x A ≤ R` for every `x`. -/
theorem isNetBy_iff_forall_infDist_le [ProperSpace X] (hA_closed : IsClosed A)
    (hA_ne : A.Nonempty) : IsNetBy R A ↔ ∀ x : X, infDist x A ≤ R := by
  refine ⟨fun hA x ↦ ?_, fun hinf x ↦ ?_⟩
  · obtain ⟨a, ha, hdist⟩ := hA x
    exact (infDist_le_dist_of_mem ha).trans hdist
  · obtain ⟨a, ha, hdist⟩ := hA_closed.exists_infDist_eq_dist hA_ne x
    exact ⟨a, ha, hdist ▸ hinf x⟩

end NetAPI

section ProperMetricAPI

variable {X : Type*} [MetricSpace X] [ProperSpace X] {r : ℝ} {A : Set X}

/-- In a proper metric space, every `r`-separated set with `0 < r` has finite intersection with
every closed ball. -/
theorem IsSeparatedBy.finite_inter_closedBall (hA : IsSeparatedBy r A) (hr : 0 < r) (x : X)
    (R : ℝ) : (A ∩ closedBall x R).Finite := by
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    totallyBounded_iff.mp (isCompact_closedBall x R).totallyBounded (r / 2) (half_pos hr)
  have hsub : A ∩ closedBall x R ⊆ ⋃ y ∈ t, (A ∩ ball y (r / 2)) := by
    rintro a ⟨haA, haB⟩
    obtain ⟨y, hyt, hay⟩ := mem_iUnion₂.mp (ht_cov haB)
    exact mem_iUnion₂.mpr ⟨y, hyt, haA, hay⟩
  have hsing : ∀ y : X, (A ∩ ball y (r / 2)).Subsingleton := fun y a ha b hb ↦
    hA.eq_of_mem_ball ha.1 hb.1 (mem_ball_comm.mp ha.2) (mem_ball_comm.mp hb.2) (by linarith)
  exact (ht_fin.biUnion fun y _ ↦ (hsing y).finite).subset hsub

/-- In a proper metric space, every `r`-separated set with `0 < r` is closed. -/
theorem IsSeparatedBy.isClosed_of_properSpace (hA : IsSeparatedBy r A) (hr : 0 < r) :
    IsClosed A := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  have hcl : x ∈ closure (A ∩ closedBall x 1) := by
    rw [mem_closure_iff]
    intro ε hε
    obtain ⟨a, haA, hxa⟩ := mem_closure_iff.mp hx (min ε 1) (lt_min hε zero_lt_one)
    refine ⟨a, ⟨haA, mem_closedBall.mpr ?_⟩, hxa.trans_le (min_le_left ε 1)⟩
    rw [dist_comm]
    exact (hxa.trans_le (min_le_right ε 1)).le
  exact ((hA.finite_inter_closedBall hr x 1).isClosed.closure_eq ▸ hcl).1

end ProperMetricAPI

section NormedRadiusBound

/-- In a nontrivial real normed space, the covering radius `R` of any `(r, R)`-separated net with
`0 < r` satisfies `r / 2 ≤ R`. -/
theorem IsSeparatedNet.le_two_mul_radius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {r R : ℝ} {A : Set E} (hA : IsSeparatedNet r R A) (hr : 0 < r) :
    r / 2 ≤ R := by
  obtain ⟨a, ha⟩ := hA.nonempty
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : E := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  let x : E := a + (r / 2) • u
  have hxa : dist x a = r / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (half_pos hr).le, hu_norm,
      mul_one]
  obtain ⟨b, hb, hxb⟩ := hA.isNetBy x
  by_cases hba : b = a
  · linarith [hba ▸ hxa]
  · have htri : dist a b ≤ dist x a + dist x b := by rw [dist_comm x a]; exact dist_triangle a x b
    linarith [hA.isSeparatedBy ha hb (Ne.symm hba)]

end NormedRadiusBound

section NetWitnesses

/-- The integers `ℤ ⊆ ℝ` form a `(1 / 2)`-net in `ℝ`. -/
theorem isNetBy_half_range_intCast : IsNetBy (1 / 2 : ℝ) (Set.range ((↑) : ℤ → ℝ)) := fun x ↦
  ⟨(round x : ℝ), ⟨round x, rfl⟩, by rw [Real.dist_eq]; exact abs_sub_round x⟩

/-- The integers `ℤ ⊆ ℝ` form a `(1, 1 / 2)`-separated net in `ℝ`. -/
theorem isSeparatedNet_range_intCast :
    IsSeparatedNet (1 : ℝ) (1 / 2 : ℝ) (Set.range ((↑) : ℤ → ℝ)) :=
  ⟨isSeparatedBy_one_range_intCast, isNetBy_half_range_intCast⟩

/-- The empty set is not an `R`-net in any nonempty pseudometric space. -/
theorem not_isNetBy_empty {X : Type*} [PseudoMetricSpace X] [Nonempty X] (R : ℝ) :
    ¬ IsNetBy R (∅ : Set X) := fun h ↦ by simpa using h.nonempty

/-- The singleton `{0} ⊆ ℝ` is not an `R`-net for any radius `R : ℝ`. -/
theorem not_isNetBy_singleton_zero (R : ℝ) : ¬ IsNetBy R ({0} : Set ℝ) := fun h ↦ by
  obtain ⟨a, ha, hdist⟩ := h (max R 0 + 1)
  rw [mem_singleton_iff] at ha; subst ha
  rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith [le_max_right R 0])] at hdist
  linarith [le_max_left R 0]

/-- The empty set is not an `(r, R)`-separated net in any nonempty pseudometric space. -/
theorem not_isSeparatedNet_empty {X : Type*} [PseudoMetricSpace X] [Nonempty X] (r R : ℝ) :
    ¬ IsSeparatedNet r R (∅ : Set X) := fun h ↦ not_isNetBy_empty R h.isNetBy

/-- The singleton `{0} ⊆ ℝ` is not an `(r, R)`-separated net for any `r, R : ℝ`. -/
theorem not_isSeparatedNet_singleton_zero (r R : ℝ) : ¬ IsSeparatedNet r R ({0} : Set ℝ) :=
  fun h ↦ not_isNetBy_singleton_zero R h.isNetBy

end NetWitnesses

end Metric

/-! ### Planar Integer Lattice `EuclideanSpace.intLattice2` and Separated-Net Reduction -/

namespace EuclideanSpace

section IntLattice2

/-- The planar integer lattice `ℤ²` embedded in `EuclideanSpace ℝ (Fin 2)`. -/
def intLattice2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range fun z : ℤ × ℤ ↦ (!₂[(z.1 : ℝ), (z.2 : ℝ)] : EuclideanSpace ℝ (Fin 2))

/-- Explicit equational unfolding of `EuclideanSpace.intLattice2`. -/
theorem intLattice2_def :
    intLattice2 =
      Set.range fun z : ℤ × ℤ ↦ (!₂[(z.1 : ℝ), (z.2 : ℝ)] : EuclideanSpace ℝ (Fin 2)) := rfl

/-- A point `x : ℝ²` belongs to `EuclideanSpace.intLattice2` if and only if both coordinates are
integers. -/
@[simp, grind =]
theorem mem_intLattice2_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ intLattice2 ↔ ∃ m n : ℤ, x 0 = (m : ℝ) ∧ x 1 = (n : ℝ) := by
  refine ⟨fun ⟨⟨m, n⟩, h⟩ ↦ ⟨m, n, by rw [← h]; rfl, by rw [← h]; rfl⟩,
    fun ⟨m, n, h0, h1⟩ ↦ ⟨(m, n), by ext i; fin_cases i <;> simp [h0, h1]⟩⟩

/-- Every integer pair `(m, n) : ℤ × ℤ` defines a point of `EuclideanSpace.intLattice2`. -/
theorem intPt_mem_intLattice2 (m n : ℤ) :
    (!₂[(m : ℝ), (n : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈ intLattice2 :=
  ⟨(m, n), rfl⟩

/-- The origin `0 : ℝ²` belongs to `EuclideanSpace.intLattice2`. -/
theorem zero_mem_intLattice2 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ intLattice2 :=
  mem_intLattice2_iff.mpr ⟨0, 0, by simp, by simp⟩

/-- The half-integer point `!₂[1 / 2, 0]` does not belong to `EuclideanSpace.intLattice2`. -/
theorem not_mem_intLattice2_half :
    (!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∉ intLattice2 := by
  rw [mem_intLattice2_iff]
  rintro ⟨m, -, h0, -⟩
  have hreal : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast; linarith [show (1 / 2 : ℝ) = (m : ℝ) from h0]
  have h1 : (2 * m : ℤ) = 1 := Int.cast_injective hreal
  omega

private lemma norm_sq_eq_coords (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma one_le_sq_of_int_ne {a b : ℤ} (h : a ≠ b) : (1 : ℝ) ≤ ((a - b : ℤ) : ℝ) ^ 2 := by
  have habs : (1 : ℝ) ≤ |((a - b : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)
  nlinarith [sq_abs ((a - b : ℤ) : ℝ)]

/-- `EuclideanSpace.intLattice2` is `1`-separated in `ℝ²`. -/
theorem isSeparatedBy_one_intLattice2 : Metric.IsSeparatedBy (1 : ℝ) intLattice2 := by
  intro x hx y hy hne
  obtain ⟨m₁, n₁, hx0, hx1⟩ := mem_intLattice2_iff.mp hx
  obtain ⟨m₂, n₂, hy0, hy1⟩ := mem_intLattice2_iff.mp hy
  rw [dist_eq_norm]
  have hsq : 1 ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [norm_sq_eq_coords, show (x - y) 0 = ((m₁ - m₂ : ℤ) : ℝ) by simp [hx0, hy0],
      show (x - y) 1 = ((n₁ - n₂ : ℤ) : ℝ) by simp [hx1, hy1]]
    have hcoord_ne : m₁ ≠ m₂ ∨ n₁ ≠ n₂ := by
      by_contra hboth; push Not at hboth
      exact hne (by ext i; fin_cases i <;> simp [hx0, hy0, hx1, hy1, hboth.1, hboth.2])
    rcases hcoord_ne with hm | hn
    · nlinarith [one_le_sq_of_int_ne hm, sq_nonneg ((n₁ - n₂ : ℤ) : ℝ)]
    · nlinarith [one_le_sq_of_int_ne hn, sq_nonneg ((m₁ - m₂ : ℤ) : ℝ)]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Coordinatewise nearest-integer rounding into `EuclideanSpace.intLattice2`. -/
private noncomputable def roundLattice2 (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[(round (x 0) : ℝ), (round (x 1) : ℝ)]

private lemma roundLattice2_mem (x : EuclideanSpace ℝ (Fin 2)) : roundLattice2 x ∈ intLattice2 :=
  intPt_mem_intLattice2 (round (x 0)) (round (x 1))

private lemma sq_sub_round_le (t : ℝ) : (t - (round t : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
  rw [← sq_abs]; nlinarith [abs_sub_round t, abs_nonneg (t - (round t : ℝ))]

private lemma norm_sub_roundLattice2_le (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x - roundLattice2 x‖ ≤ Real.sqrt 2 / 2 := by
  have hsq : ‖x - roundLattice2 x‖ ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 := by
    rw [norm_sq_eq_coords, show (x - roundLattice2 x) 0 = x 0 - round (x 0) from rfl,
      show (x - roundLattice2 x) 1 = x 1 - round (x 1) from rfl,
      div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [sq_sub_round_le (x 0), sq_sub_round_le (x 1)]
  exact le_of_sq_le_sq hsq (by positivity)

/-- `EuclideanSpace.intLattice2` is a `(√2 / 2)`-net in `ℝ²`. -/
theorem isNetBy_intLattice2 : Metric.IsNetBy (Real.sqrt 2 / 2) intLattice2 := fun x ↦
  ⟨roundLattice2 x, roundLattice2_mem x, by rw [dist_eq_norm]; exact norm_sub_roundLattice2_le x⟩

/-- `EuclideanSpace.intLattice2` is a `(1, √2 / 2)`-separated net in `ℝ²`. -/
theorem isSeparatedNet_intLattice2 :
    Metric.IsSeparatedNet 1 (Real.sqrt 2 / 2) intLattice2 :=
  ⟨isSeparatedBy_one_intLattice2, isNetBy_intLattice2⟩

end IntLattice2

section SeparatedNetReduction

private noncomputable def scaleHomeomorph {lam : ℝ} (hlam : 1 ≤ lam) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun := fun x ↦ lam • x
  invFun := fun x ↦ lam⁻¹ • x
  left_inv := fun x ↦ inv_smul_smul₀ (by linarith : lam ≠ 0) x
  right_inv := fun x ↦ smul_inv_smul₀ (by linarith : lam ≠ 0) x
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma symmBiLipschitzWith_scaleHomeomorph {lam : ℝ} (hlam : 1 ≤ lam) :
    Metric.SymmBiLipschitzWith lam (scaleHomeomorph hlam) := by
  have hlam_pos : 0 < lam := by linarith
  rw [Metric.symmBiLipschitzWith_iff_norm]
  refine ⟨hlam_pos, fun x y ↦ ?_⟩
  have hsub : scaleHomeomorph hlam x - scaleHomeomorph hlam y = lam • (x - y) := by
    change lam • x - lam • y = lam • (x - y); module
  rw [hsub, norm_smul, Real.norm_of_nonneg hlam_pos.le]
  exact ⟨mul_le_mul_of_nonneg_right ((inv_le_one_of_one_le₀ hlam).trans hlam) (norm_nonneg _),
    le_rfl⟩

private lemma norm_sub_le_mul_of_one_le {a b c d : EuclideanSpace ℝ (Fin 2)} {D : ℝ} (hD : 0 ≤ D)
    (hac : ‖a - c‖ ≤ D) (hbd : ‖b - d‖ ≤ D) (hcd : 1 ≤ ‖c - d‖) :
    ‖a - b‖ ≤ (1 + 2 * D) * ‖c - d‖ := by
  have htri : ‖a - b‖ ≤ ‖a - c‖ + ‖c - d‖ + ‖b - d‖ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub a c b
    have h2 := norm_sub_le_norm_sub_add_norm_sub c d b
    rw [norm_sub_rev d b] at h2; linarith
  have h2D : 2 * D ≤ (2 * D) * ‖c - d‖ := le_mul_of_one_le_right (by positivity) hcd
  linarith

/-- Shared arithmetic bounds for the planar separated-net-to-`ℤ²` reduction constants. -/
private lemma reductionConst_bounds {r R L : ℝ} (hr : 0 < r) (hR : 0 < R) (hL : 1 ≤ L)
    (hrR : r / 2 ≤ R) :
    let lam : ℝ := max (6 / r) 1
    let K : ℝ := 16 * lam; let D : ℝ := lam * R + 1
    let M : ℝ := 50 * R ^ 2 * K ^ 3 * L; let δ : ℝ := r / (4 * L * D)
    1 ≤ M ∧ δ ≤ M ∧ δ⁻¹ ≤ M ∧ 2 * L * K * (1 + 2 * D) ≤ M := by
  intro lam K D M δ
  have hlam_one : 1 ≤ lam := le_max_right (6 / r) 1
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam_one
  have hlam_r : 6 ≤ lam * r := (div_le_iff₀ hr).mp (le_max_left (6 / r) 1)
  have hlamR : 3 ≤ lam * R := by linarith [mul_le_mul_of_nonneg_left hrR hlam_pos.le]
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  have hlam_le_K : lam ≤ K := by dsimp only [K]; linarith
  have hlam_sq : lam ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hlam_pos.le hlam_le_K 2
  have hlam_cu : lam ^ 3 ≤ K ^ 3 := pow_le_pow_left₀ hlam_pos.le hlam_le_K 3
  have hM_one : 1 ≤ M := by
    have hKR : 1 ≤ K * R := by dsimp only [K]; nlinarith
    have hK1 : 1 ≤ K := by dsimp only [K]; linarith
    have hprod : 1 ≤ (K * R) ^ 2 * K * L :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hKR) hK1) hL
    linarith [show M = 50 * ((K * R) ^ 2 * K * L) by dsimp only [M]; ring]
  have hδ_le_M : δ ≤ M := by
    have hD_pos : 0 < D := by dsimp only [D]; positivity
    have hDR : R ≤ D := by linarith [le_mul_of_one_le_left hR.le hlam_one]
    exact ((div_le_one (by positivity)).mpr (by nlinarith)).trans hM_one
  have hδ_inv_le_M : δ⁻¹ ≤ M := by
    rw [inv_div, div_le_iff₀ hr]
    have hstep1 : 4 * D ≤ 8 * R ^ 2 * lam ^ 2 := by
      have : D ≤ 2 * (lam * R) := by dsimp only [D]; linarith
      nlinarith
    have hstep2 : 4 * D ≤ 8 * R ^ 2 * lam ^ 3 * r := by
      have h1 : 8 * R ^ 2 * lam ^ 2 ≤ 8 * R ^ 2 * lam ^ 2 * (lam * r) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      linarith [show 8 * R ^ 2 * lam ^ 2 * (lam * r) = 8 * R ^ 2 * lam ^ 3 * r by ring]
    have hstep3 : 4 * D ≤ 50 * R ^ 2 * K ^ 3 * r := by
      have : 0 ≤ R ^ 2 * r := by positivity
      have : 0 ≤ R ^ 2 * K ^ 3 * r := by positivity
      nlinarith
    calc 4 * L * D = L * (4 * D) := by ring
      _ ≤ L * (50 * R ^ 2 * K ^ 3 * r) := mul_le_mul_of_nonneg_left hstep3 hL_pos.le
      _ = M * r := by dsimp only [M]; ring
  have hcross_le_M : 2 * L * K * (1 + 2 * D) ≤ M := by
    have hK_pos : 0 < K := by dsimp only [K]; positivity
    have hstep1 : 2 * L * K * (1 + 2 * D) ≤ 2 * L * K * (lam * R) ^ 2 :=
      mul_le_mul_of_nonneg_left (by dsimp only [D]; nlinarith) (by positivity)
    have hstep2 : 2 * L * K * (lam * R) ^ 2 ≤ 2 * R ^ 2 * K ^ 3 * L := by
      have := mul_le_mul_of_nonneg_left hlam_sq (show 0 ≤ 2 * R ^ 2 * K * L by positivity)
      linarith [show 2 * L * K * (lam * R) ^ 2 = (2 * R ^ 2 * K * L) * lam ^ 2 by ring,
        show (2 * R ^ 2 * K * L) * K ^ 2 = 2 * R ^ 2 * K ^ 3 * L by ring]
    have : 0 ≤ R ^ 2 * K ^ 3 * L := by positivity
    dsimp only [M] at *; linarith
  exact ⟨hM_one, hδ_le_M, hδ_inv_le_M, hcross_le_M⟩

/-- Snapping step under standard Lean axioms: any `(r, R)`-separated net `X ⊆ ℝ²` with `r > 0`
admits a global `(16 * max (6 / r) 1)`-bi-Lipschitz homeomorphism `Ψ : ℝ² ≃ₜ ℝ²` sending `X` into
`EuclideanSpace.intLattice2` such that every point of `ℝ²` lies within distance
`max (6 / r) 1 * R + 1` of `Ψ '' X`. -/
private lemma exists_snap_homeomorph_into_intLattice2 {r R : ℝ} (hr : 0 < r)
    {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : Metric.IsSeparatedNet r R X) :
    let lam : ℝ := max (6 / r) 1
    ∃ Ψ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      Metric.SymmBiLipschitzWith (16 * lam) Ψ ∧
      Metric.SymmBiLipschitzWith (16 * lam) Ψ.symm ∧
      Ψ '' X ⊆ intLattice2 ∧
      ∀ w : EuclideanSpace ℝ (Fin 2), ∃ x ∈ X, ‖w - Ψ x‖ ≤ lam * R + 1 := by
  intro lam
  have hlam_one : 1 ≤ lam := le_max_right (6 / r) 1
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam_one
  have hlam_r : 6 ≤ lam * r := (div_le_iff₀ hr).mp (le_max_left (6 / r) 1)
  let S : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) := scaleHomeomorph hlam_one
  have hS_biLip : Metric.SymmBiLipschitzWith lam S := symmBiLipschitzWith_scaleHomeomorph hlam_one
  let X' : Set (EuclideanSpace ℝ (Fin 2)) := S '' X
  have hX'_sep : Metric.IsSeparatedBy (6 : ℝ) X' := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have hxy : x ≠ y := fun h ↦ hne (congrArg S h)
    have hdist : dist (S x) (S y) = lam * dist x y := by
      rw [dist_eq_norm, dist_eq_norm, show S x - S y = lam • (x - y) by
        change lam • x - lam • y = lam • (x - y); module,
        norm_smul, Real.norm_of_nonneg hlam_pos.le]
    rw [hdist]
    exact hlam_r.trans (mul_le_mul_of_nonneg_left (hX.isSeparatedBy hx hy hxy) hlam_pos.le)
  have hround_lt_one : ∀ u : EuclideanSpace ℝ (Fin 2), ‖roundLattice2 u - u‖ < 1 := fun u ↦ by
    rw [norm_sub_rev]
    have hsqrt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)
    linarith [norm_sub_roundLattice2_le u]
  let rad : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun u ↦ if roundLattice2 u = u then 1 / 2 else ‖roundLattice2 u - u‖ / 2
  have hrad_pos : ∀ u ∈ X', 0 < rad u := fun u _ ↦ by
    by_cases hzu : roundLattice2 u = u <;> simp only [rad, hzu, ↓reduceIte]
    · norm_num
    · exact half_pos (norm_sub_pos_iff.mpr hzu)
  have hrad_le : ∀ u ∈ X', roundLattice2 u ≠ u → rad u ≤ ‖roundLattice2 u - u‖ / 2 :=
    fun u _ hne ↦ by simp only [rad, hne, ↓reduceIte, le_rfl]
  have hM_bound : ∀ u ∈ X', roundLattice2 u ≠ u →
      4 * ‖roundLattice2 u - u‖ ^ 2 / (rad u) ^ 2 ≤ 16 := fun u _ hne ↦ by
    simp only [rad, hne, ↓reduceIte]
    have hne0 : ‖roundLattice2 u - u‖ ≠ 0 := (norm_sub_pos_iff.mpr hne).ne'
    linarith [show 4 * ‖roundLattice2 u - u‖ ^ 2 / (‖roundLattice2 u - u‖ / 2) ^ 2 = 16 by
      field_simp [hne0]; ring]
  have hdisj :
      X'.PairwiseDisjoint (fun u ↦ Metric.segmentThickening u (roundLattice2 u) (rad u)) := by
    intro u hu v hv huv
    have hsub : ∀ p : EuclideanSpace ℝ (Fin 2),
        Metric.segmentThickening p (roundLattice2 p) (rad p) ⊆ Metric.ball p (3 / 2) := fun p ↦ by
      refine (Metric.segmentThickening_subset_ball_left p (roundLattice2 p) (rad p)).trans
        (Metric.ball_subset_ball ?_)
      by_cases hzp : roundLattice2 p = p
      · simp only [rad, hzp, ↓reduceIte, sub_self, norm_zero]; norm_num
      · simp only [rad, hzp, ↓reduceIte]; linarith [hround_lt_one p]
    exact (hX'_sep.disjoint_ball hu hv huv (by norm_num)).mono (hsub u) (hsub v)
  obtain ⟨Γ, hΓ_biLip, -, hΓ_swap, -, -, -⟩ :=
    Metric.exists_simultaneousSwitch hrad_pos hdisj hrad_le (by norm_num : (1 : ℝ) ≤ 16) hM_bound
  let Ψ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) := S.trans Γ
  have hΨ_coe : (Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = Γ ∘ S := rfl
  have hΨ_biLip : Metric.SymmBiLipschitzWith (16 * lam) Ψ := by
    rw [hΨ_coe, mul_comm 16 lam]; exact hΓ_biLip.comp hS_biLip
  have hΨ_on_X : ∀ x ∈ X, Ψ x = roundLattice2 (lam • x) := fun x hx ↦
    (hΓ_swap (S x) (mem_image_of_mem S hx)).1
  refine ⟨Ψ, hΨ_biLip, Ψ.toEquiv.symmBiLipschitzWith_symm hΨ_biLip, ?_, fun w ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; rw [hΨ_on_X x hx]; exact roundLattice2_mem (lam • x)
  · obtain ⟨x, hx, hdist⟩ := hX.isNetBy (lam⁻¹ • w)
    refine ⟨x, hx, ?_⟩
    have h1 : ‖w - lam • x‖ ≤ lam * R := by
      have hsub : w - lam • x = lam • (lam⁻¹ • w - x) := by
        rw [smul_sub, smul_inv_smul₀ hlam_pos.ne']
      rw [hsub, norm_smul, Real.norm_of_nonneg hlam_pos.le]
      exact mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) hlam_pos.le
    have h2 : ‖lam • x - Ψ x‖ ≤ 1 := by
      rw [hΨ_on_X x hx, norm_sub_rev]; exact (hround_lt_one (lam • x)).le
    exact (norm_sub_le_norm_sub_add_norm_sub w (lam • x) (Ψ x)).trans (add_le_add h1 h2)

/-- **Planar separated-net-to-`ℤ²` reduction theorem** (`thm:pbl-sn-lattice-reduction`, proved
under standard Lean axioms): given `r, R > 0`, `L ≥ 1`, an `(r, R)`-separated net `X ⊆ ℝ²`, and a
symmetrically `L`-bi-Lipschitz map `f : ℝ² → ℝ²` on `X`, setting `K := 16 * max (6 / r) 1`, there
exist a global symmetrically `K`-bi-Lipschitz homeomorphism `Ψ : ℝ² ≃ₜ ℝ²` with
`Ψ '' X ⊆ intLattice2` and a map `g : ℝ² → ℝ²` that is symmetrically
`(50 * R ^ 2 * K ^ 3 * L)`-bi-Lipschitz on `intLattice2` and satisfies `g (Ψ x) = f x` for all
`x ∈ X`. -/
theorem exists_separatedNet_lattice_reduction
    {r R L : ℝ} (hr : 0 < r) (hR : 0 < R) (hL : 1 ≤ L)
    {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : Metric.IsSeparatedNet r R X)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : Metric.SymmBiLipschitzOnWith L f X) :
    ∃ (Ψ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      Metric.SymmBiLipschitzWith (16 * max (6 / r) 1) Ψ ∧
      Metric.SymmBiLipschitzWith (16 * max (6 / r) 1) Ψ.symm ∧
      Ψ '' X ⊆ intLattice2 ∧
      Metric.SymmBiLipschitzOnWith (50 * R ^ 2 * (16 * max (6 / r) 1) ^ 3 * L) g intLattice2 ∧
      ∀ x ∈ X, g (Ψ x) = f x := by
  classical
  set lam : ℝ := max (6 / r) 1; set K : ℝ := 16 * lam; set D : ℝ := lam * R + 1
  set M : ℝ := 50 * R ^ 2 * K ^ 3 * L; set δ : ℝ := r / (4 * L * D)
  have hlam_pos : 0 < lam := zero_lt_one.trans_le (le_max_right (6 / r) 1)
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  have hK_pos : 0 < K := by positivity
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨hM_one, hδ_le_M, hδ_inv_le_M, hcross_le_M⟩ :=
    reductionConst_bounds hr hR hL (hX.le_two_mul_radius hr)
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_one
  obtain ⟨Ψ, hΨ_biLip, hΨ_symm_biLip, hΨ_sub, hΨ_net⟩ :=
    exists_snap_homeomorph_into_intLattice2 hr hX
  let π : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w ↦ if w ∈ Ψ '' X then Ψ.symm w else (hΨ_net w).choose
  have hπ_mem : ∀ w, π w ∈ X := fun w ↦ by
    by_cases hw : w ∈ Ψ '' X
    · obtain ⟨x, hx, rfl⟩ := hw
      simpa only [π, mem_image_of_mem Ψ hx, ↓reduceIte, Homeomorph.symm_apply_apply] using hx
    · simp only [π, hw, ↓reduceIte]; exact (hΨ_net w).choose_spec.1
  have hπ_Ψ : ∀ x ∈ X, π (Ψ x) = x := fun x hx ↦ by
    simp only [π, mem_image_of_mem Ψ hx, ↓reduceIte, Homeomorph.symm_apply_apply]
  have hπ_dist : ∀ w, ‖w - Ψ (π w)‖ ≤ D := fun w ↦ by
    by_cases hw : w ∈ Ψ '' X
    · simp only [π, hw, ↓reduceIte, Homeomorph.apply_symm_apply, sub_self, norm_zero, hD_pos.le]
    · simp only [π, hw, ↓reduceIte]; exact (hΨ_net w).choose_spec.2
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w ↦ f (π w) + δ • (w - Ψ (π w))
  refine ⟨Ψ, g, hΨ_biLip, hΨ_symm_biLip, hΨ_sub, ?_, fun x hx ↦ by
    simp only [g, hπ_Ψ x hx, sub_self, smul_zero, add_zero]⟩
  rw [Metric.symmBiLipschitzOnWith_iff_norm]
  refine ⟨hM_pos, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  set x₁ := π w₁; set x₂ := π w₂
  have hx₁ : x₁ ∈ X := hπ_mem w₁; have hx₂ : x₂ ∈ X := hπ_mem w₂
  by_cases hcluster : x₁ = x₂
  · have hdiff : g w₁ - g w₂ = δ • (w₁ - w₂) := by
      simp only [g, x₁, x₂] at hcluster ⊢; rw [hcluster]; module
    rw [hdiff, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    have hMinv : M⁻¹ ≤ δ := by
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hδ_pos) hδ_inv_le_M
    exact ⟨mul_le_mul_of_nonneg_right hMinv (norm_nonneg _),
      mul_le_mul_of_nonneg_right hδ_le_M (norm_nonneg _)⟩
  · have hw_sep : 1 ≤ ‖w₁ - w₂‖ := by
      simpa only [dist_eq_norm] using
        isSeparatedBy_one_intLattice2 hw₁ hw₂ fun h ↦ hcluster (congrArg π h)
    have hΨx_sep : 1 ≤ ‖Ψ x₁ - Ψ x₂‖ := by
      simpa only [dist_eq_norm] using isSeparatedBy_one_intLattice2
        (hΨ_sub (mem_image_of_mem Ψ hx₁)) (hΨ_sub (mem_image_of_mem Ψ hx₂))
        fun h ↦ hcluster (Ψ.injective h)
    have hx_sep : r ≤ ‖x₁ - x₂‖ := by
      simpa only [dist_eq_norm] using hX.isSeparatedBy hx₁ hx₂ hcluster
    have hf_lo : L⁻¹ * ‖x₁ - x₂‖ ≤ ‖f x₁ - f x₂‖ := by
      simpa only [dist_eq_norm] using hf.inv_mul_dist_le hx₁ hx₂
    have hf_hi : ‖f x₁ - f x₂‖ ≤ L * ‖x₁ - x₂‖ := by
      simpa only [dist_eq_norm] using hf.dist_le_mul hx₁ hx₂
    have hx_le_Lf : ‖x₁ - x₂‖ ≤ L * ‖f x₁ - f x₂‖ := by
      simpa only [dist_eq_norm] using hf.dist_le_mul_dist_image hx₁ hx₂
    have hrL_le_f : r / L ≤ ‖f x₁ - f x₂‖ := by
      rw [div_eq_inv_mul]
      exact (mul_le_mul_of_nonneg_left hx_sep (inv_nonneg.mpr hL_pos.le)).trans hf_lo
    let err : EuclideanSpace ℝ (Fin 2) := δ • ((w₁ - Ψ x₁) - (w₂ - Ψ x₂))
    have hdecomp : g w₁ - g w₂ = (f x₁ - f x₂) + err := by simp only [g, err, x₁, x₂]; module
    have herr_le : ‖err‖ ≤ (1 / 2) * ‖f x₁ - f x₂‖ := by
      have htri : ‖(w₁ - Ψ x₁) - (w₂ - Ψ x₂)‖ ≤ 2 * D := by
        linarith [norm_sub_le (w₁ - Ψ x₁) (w₂ - Ψ x₂), hπ_dist w₁, hπ_dist w₂]
      have h2δD : δ * (2 * D) = (1 / 2) * (r / L) := by
        dsimp only [δ]; field_simp [hL_pos.ne', hD_pos.ne']; ring
      have hnorm : ‖err‖ = δ * ‖(w₁ - Ψ x₁) - (w₂ - Ψ x₂)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
      linarith [mul_le_mul_of_nonneg_left htri hδ_pos.le]
    have hg_lo : (1 / 2) * ‖f x₁ - f x₂‖ ≤ ‖g w₁ - g w₂‖ := by
      have hrev := norm_sub_norm_le (f x₁ - f x₂) (-err)
      rw [sub_neg_eq_add, norm_neg, ← hdecomp] at hrev; linarith
    have hg_hi : ‖g w₁ - g w₂‖ ≤ (3 / 2) * ‖f x₁ - f x₂‖ := by
      rw [hdecomp]; linarith [norm_add_le (f x₁ - f x₂) err]
    constructor
    · refine (inv_mul_le_iff₀ hM_pos).mpr ?_
      have hw_le_Ψ := norm_sub_le_mul_of_one_le hD_pos.le (hπ_dist w₁) (hπ_dist w₂) hΨx_sep
      have hΨ_hi : ‖Ψ x₁ - Ψ x₂‖ ≤ K * ‖x₁ - x₂‖ := by
        simpa only [dist_eq_norm] using hΨ_biLip.dist_le_mul x₁ x₂
      calc ‖w₁ - w₂‖ ≤ (1 + 2 * D) * (K * (L * ‖f x₁ - f x₂‖)) :=
            hw_le_Ψ.trans (mul_le_mul_of_nonneg_left
              (hΨ_hi.trans (mul_le_mul_of_nonneg_left hx_le_Lf hK_pos.le)) (by positivity))
        _ = (2 * L * K * (1 + 2 * D)) * ((1 / 2) * ‖f x₁ - f x₂‖) := by ring
        _ ≤ M * ‖g w₁ - g w₂‖ := mul_le_mul hcross_le_M hg_lo (by positivity) hM_pos.le
    · have hΨ_le_w := norm_sub_le_mul_of_one_le hD_pos.le
        (by rw [norm_sub_rev]; exact hπ_dist w₁) (by rw [norm_sub_rev]; exact hπ_dist w₂) hw_sep
      have hx_le_Ψ : ‖x₁ - x₂‖ ≤ K * ‖Ψ x₁ - Ψ x₂‖ := by
        simpa only [dist_eq_norm] using hΨ_biLip.dist_le_mul_dist_image x₁ x₂
      calc ‖g w₁ - g w₂‖ ≤ (3 / 2) * (L * (K * ((1 + 2 * D) * ‖w₁ - w₂‖))) :=
            hg_hi.trans (mul_le_mul_of_nonneg_left
              (hf_hi.trans (mul_le_mul_of_nonneg_left
                (hx_le_Ψ.trans (mul_le_mul_of_nonneg_left hΨ_le_w hK_pos.le)) hL_pos.le))
              (by positivity))
        _ ≤ (2 * L * K * (1 + 2 * D)) * ‖w₁ - w₂‖ := by
            have hnn : 0 ≤ L * K * (1 + 2 * D) * ‖w₁ - w₂‖ := by positivity
            linarith
        _ ≤ M * ‖w₁ - w₂‖ := mul_le_mul_of_nonneg_right hcross_le_M (norm_nonneg _)

/-- **Transfer of planar lattice bi-Lipschitz extension to arbitrary separated nets**
(`cor:pbl-sn-extension-transfer`, proved under standard Lean axioms): any function `C : ℝ → ℝ`
witnessing that every symmetrically `M`-bi-Lipschitz map on `EuclideanSpace.intLattice2` (`M ≥ 1`)
extends to a globally symmetrically `(C M)`-bi-Lipschitz map on `ℝ²` automatically yields a
globally symmetrically `(K * C (50 * R ^ 2 * K ^ 3 * L))`-bi-Lipschitz extension on `ℝ²` for every
symmetrically `L`-bi-Lipschitz map on an `(r, R)`-separated net `X ⊆ ℝ²`
(`K := 16 * max (6 / r) 1`). -/
theorem exists_separatedNet_extension_of_lattice_extension
    {C : ℝ → ℝ}
    (hC : ∀ M : ℝ, 1 ≤ M →
      ∀ g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        Metric.SymmBiLipschitzOnWith M g intLattice2 →
          ∃ Ftilde : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
            Metric.SymmBiLipschitzWith (C M) Ftilde ∧ Set.EqOn Ftilde g intLattice2)
    {r R L : ℝ} (hr : 0 < r) (hR : 0 < R) (hL : 1 ≤ L)
    {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : Metric.IsSeparatedNet r R X)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : Metric.SymmBiLipschitzOnWith L f X) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Metric.SymmBiLipschitzWith
        (16 * max (6 / r) 1 * C (50 * R ^ 2 * (16 * max (6 / r) 1) ^ 3 * L)) F ∧
      Set.EqOn F f X := by
  obtain ⟨Ψ, g, hΨ_biLip, -, hΨ_sub, hg_biLip, hg_comp⟩ :=
    exists_separatedNet_lattice_reduction hr hR hL hX hf
  have hM_one : 1 ≤ 50 * R ^ 2 * (16 * max (6 / r) 1) ^ 3 * L :=
    (reductionConst_bounds hr hR hL (hX.le_two_mul_radius hr)).1
  obtain ⟨Ftilde, hFtilde_biLip, hFtilde_eq⟩ := hC _ hM_one g hg_biLip
  refine ⟨Ftilde ∘ Ψ, hFtilde_biLip.comp hΨ_biLip, fun x hx ↦ ?_⟩
  change Ftilde (Ψ x) = f x
  rw [hFtilde_eq (hΨ_sub (mem_image_of_mem Ψ hx)), hg_comp x hx]

end SeparatedNetReduction

end EuclideanSpace
