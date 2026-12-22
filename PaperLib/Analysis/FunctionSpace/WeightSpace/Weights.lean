module

public import PaperLib.Analysis.Holder.MetricLipschitz.WeightedDistance
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Weight Functions, Balancedness, the GRS Condition, and Admissible Weights

General theory of positive, continuous, submultiplicative, symmetric, moderate, balanced, and
GRS weight functions, Gröchenig–Leinert admissible weights, standard polynomial and
subexponential families, canonical decreasing approximations with uniform tail ratio bounds, and
concrete positive and non-GRS witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main definitions

* `PaperLib.WeightSpace.IsPosWeight`, `PaperLib.WeightSpace.IsWeight`,
  `PaperLib.WeightSpace.IsSubmultWeight`, `PaperLib.WeightSpace.IsSymmWeight`,
  `PaperLib.WeightSpace.IsModerateWeight`, `PaperLib.WeightSpace.IsBalancedWeight`,
  `PaperLib.WeightSpace.HasGRSCondition`, `PaperLib.WeightSpace.IsAdmissibleWeight`: core weight
  predicates with `_def` and `_iff` APIs.
* `PaperLib.WeightSpace.polyWeight`, `PaperLib.WeightSpace.subexpWeight`: polynomial and
  subexponential weight families.
* `PaperLib.WeightSpace.admissibleApproxOf`, `PaperLib.WeightSpace.IsAdmissibleWeight.approx`:
  canonical decreasing approximations of admissible weights.

## Main results

* `PaperLib.WeightSpace.one_le_of_isSubmultWeight_of_isSymmWeight`,
  `PaperLib.WeightSpace.IsSubmultWeight.isModerateWeight`,
  `PaperLib.WeightSpace.IsWeight.isBalancedWeight_of_isSubmultWeight`: structural properties of
  weights.
* `PaperLib.WeightSpace.monotoneOn_of_concaveOn_Ici_nonneg`,
  `PaperLib.WeightSpace.subadditive_of_concaveOn_Ici_zero`,
  `PaperLib.WeightSpace.add_sub_le_of_concaveOn_Ici`: concavity estimates on `[0, ∞)`, yielding
  `IsAdmissibleWeight.isWeight`, `IsAdmissibleWeight.isSubmultWeight`,
  `IsAdmissibleWeight.isSymmWeight`, `IsAdmissibleWeight.one_le`,
  `IsAdmissibleWeight.isBalancedWeight`.
* `PaperLib.WeightSpace.isAdmissibleWeight_polyWeight`,
  `PaperLib.WeightSpace.isAdmissibleWeight_subexpWeight`,
  `PaperLib.WeightSpace.isAdmissibleWeight_mul_polyWeight_of_norm`: admissibility of standard
  weight families and products.
* `PaperLib.WeightSpace.IsAdmissibleWeight.approx_antitone`,
  `PaperLib.WeightSpace.IsAdmissibleWeight.tendsto_approx_uniformOn_isCompact`,
  `PaperLib.WeightSpace.IsAdmissibleWeight.exists_approx_sub_one_le_mul`: monotonicity,
  equivalence, admissibility, locally uniform convergence to `1`, and uniform tail ratio bound
  `ν_n x - 1 ≤ ε * ν x`.

## References

* K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser, 2001.
  DOI: 10.1007/978-1-4612-0003-1.
* K. Gröchenig and M. Leinert, *Wiener's lemma for twisted convolution and Gabor frames*,
  J. Amer. Math. Soc. **17** (2004), no. 1, 1–18. DOI: 10.1090/s0894-0347-03-00444-2.
* H. G. Feichtinger, *Modulation Spaces: Looking Back and Ahead*, Sampl. Theory Signal Image
  Process. **5** (2006), no. 2, 109–140. DOI: 10.1007/bf03549447.
* W. G. Bade, P. C. Curtis, and H. G. Dales, *Amenability and Weak Amenability for Beurling and
  Lipschitz Algebras*, Proc. London Math. Soc. (3) **55** (1987), no. 2, 359–377.
  DOI: 10.1093/plms/s3-55_2.359.
* Lukas Köhldorfer, Peter Balazs, *Wiener pairs of Banach algebras of operator-valued matrices*,
  arXiv:2407.16416 (2024) (source licensed under CC BY 4.0).
-/

open Filter Topology

namespace PaperLib.WeightSpace

public section

/-! ### Weight Function Classes -/

section Predicates

/-- A function `w : E → ℝ` is a positive weight if `0 < w x` for every `x`. -/
@[expose] def IsPosWeight {E : Type*} (w : E → ℝ) : Prop := ∀ x, 0 < w x

lemma isPosWeight_def {E : Type*} (w : E → ℝ) : IsPosWeight w = (∀ x, 0 < w x) := rfl

@[grind =]
lemma isPosWeight_iff {E : Type*} (w : E → ℝ) : IsPosWeight w ↔ ∀ x, 0 < w x := Iff.rfl

/-- A function `w : E → ℝ` on a topological space is a weight if it is continuous and strictly
positive everywhere (reusing `PaperLib.Metric.IsWeight`). -/
abbrev IsWeight {E : Type*} [TopologicalSpace E] (w : E → ℝ) : Prop :=
  PaperLib.Metric.IsWeight w

lemma isWeight_def {E : Type*} [TopologicalSpace E] (w : E → ℝ) :
    IsWeight w = (Continuous w ∧ ∀ x, 0 < w x) :=
  PaperLib.Metric.isWeight_def w

@[grind =]
lemma isWeight_iff {E : Type*} [TopologicalSpace E] (w : E → ℝ) :
    IsWeight w ↔ Continuous w ∧ ∀ x, 0 < w x :=
  PaperLib.Metric.isWeight_iff

lemma IsWeight.continuous {E : Type*} [TopologicalSpace E] {w : E → ℝ} (hw : IsWeight w) :
    Continuous w :=
  PaperLib.Metric.IsWeight.continuous hw

lemma IsWeight.pos {E : Type*} [TopologicalSpace E] {w : E → ℝ} (hw : IsWeight w) (x : E) :
    0 < w x :=
  PaperLib.Metric.IsWeight.pos hw x

lemma IsWeight.isPosWeight {E : Type*} [TopologicalSpace E] {w : E → ℝ} (hw : IsWeight w) :
    IsPosWeight w :=
  PaperLib.Metric.IsWeight.pos hw

/-- A weight `w : E → ℝ` is submultiplicative if `w (x + y) ≤ w x * w y` for all `x, y`. -/
@[expose] def IsSubmultWeight {E : Type*} [Add E] (w : E → ℝ) : Prop :=
  ∀ x y, w (x + y) ≤ w x * w y

lemma isSubmultWeight_def {E : Type*} [Add E] (w : E → ℝ) :
    IsSubmultWeight w = (∀ x y, w (x + y) ≤ w x * w y) := rfl

@[grind =]
lemma isSubmultWeight_iff {E : Type*} [Add E] (w : E → ℝ) :
    IsSubmultWeight w ↔ ∀ x y, w (x + y) ≤ w x * w y := Iff.rfl

/-- A weight `w : E → ℝ` is symmetric if `w (-x) = w x` for all `x`. -/
@[expose] def IsSymmWeight {E : Type*} [Neg E] (w : E → ℝ) : Prop := ∀ x, w (-x) = w x

lemma isSymmWeight_def {E : Type*} [Neg E] (w : E → ℝ) :
    IsSymmWeight w = (∀ x, w (-x) = w x) := rfl

@[grind =]
lemma isSymmWeight_iff {E : Type*} [Neg E] (w : E → ℝ) :
    IsSymmWeight w ↔ ∀ x, w (-x) = w x := Iff.rfl

/-- A function `m : E → ℝ` is `ν`-moderate if `∃ C > 0, ∀ x y, m (x + y) ≤ C * m x * ν y`. -/
@[expose] def IsModerateWeight {E : Type*} [Add E] (m ν : E → ℝ) : Prop :=
  ∃ C > 0, ∀ x y, m (x + y) ≤ C * m x * ν y

lemma isModerateWeight_def {E : Type*} [Add E] (m ν : E → ℝ) :
    IsModerateWeight m ν = (∃ C > 0, ∀ x y, m (x + y) ≤ C * m x * ν y) := rfl

@[grind =]
lemma isModerateWeight_iff {E : Type*} [Add E] (m ν : E → ℝ) :
    IsModerateWeight m ν ↔ ∃ C > 0, ∀ x y, m (x + y) ≤ C * m x * ν y := Iff.rfl

/-- A function `ν : EuclideanSpace ℝ (Fin d) → ℝ` is balanced if `∃ a b > 0` with
`a * ν x ≤ ν (x + y) ≤ b * ν x` for all `x` and `y ∈ [0, 1]^d`. -/
@[expose] def IsBalancedWeight {d : ℕ} (ν : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
    (∀ j, y j ∈ Set.Icc (0 : ℝ) 1) → a * ν x ≤ ν (x + y) ∧ ν (x + y) ≤ b * ν x

lemma isBalancedWeight_def {d : ℕ} (ν : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsBalancedWeight ν = (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
      (∀ j, y j ∈ Set.Icc (0 : ℝ) 1) → a * ν x ≤ ν (x + y) ∧ ν (x + y) ≤ b * ν x) := rfl

@[grind =]
lemma isBalancedWeight_iff {d : ℕ} (ν : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsBalancedWeight ν ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
      (∀ j, y j ∈ Set.Icc (0 : ℝ) 1) → a * ν x ≤ ν (x + y) ∧ ν (x + y) ≤ b * ν x := Iff.rfl

/-- Division characterization of `IsBalancedWeight` for strictly positive weights. -/
theorem isBalancedWeight_iff_div {d : ℕ} {ν : EuclideanSpace ℝ (Fin d) → ℝ} (hν : IsPosWeight ν) :
    IsBalancedWeight ν ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
      (∀ j, y j ∈ Set.Icc (0 : ℝ) 1) → a ≤ ν (x + y) / ν x ∧ ν (x + y) / ν x ≤ b :=
  ⟨fun ⟨a, b, ha, hb, h⟩ ↦ ⟨a, b, ha, hb, fun x y hy ↦
    ⟨(le_div_iff₀ (hν x)).2 (h x y hy).1, (div_le_iff₀ (hν x)).2 (h x y hy).2⟩⟩,
   fun ⟨a, b, ha, hb, h⟩ ↦ ⟨a, b, ha, hb, fun x y hy ↦
    ⟨(le_div_iff₀ (hν x)).1 (h x y hy).1, (div_le_iff₀ (hν x)).1 (h x y hy).2⟩⟩⟩

private lemma isCompact_unitBox {d : ℕ} :
    IsCompact {y : EuclideanSpace ℝ (Fin d) | ∀ j, y j ∈ Set.Icc (0 : ℝ) 1} := by
  rw [show {y : EuclideanSpace ℝ (Fin d) | ∀ j, y j ∈ Set.Icc (0 : ℝ) 1} =
      (WithLp.toLp (p := 2)) '' Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ_pi]
    exact ⟨fun hy ↦ ⟨fun j ↦ y j, hy, by ext j; rfl⟩, by rintro ⟨z, hz, rfl⟩; exact hz⟩]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- Infimum/supremum characterization of `IsBalancedWeight` on `[0, 1]^d` for continuous
positive weights. -/
theorem isBalancedWeight_iff_sInf_sSup {d : ℕ} {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    (hν : IsWeight ν) :
    IsBalancedWeight ν ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        let S := (fun y : EuclideanSpace ℝ (Fin d) ↦ ν (x + y) / ν x) ''
          {y : EuclideanSpace ℝ (Fin d) | ∀ j, y j ∈ Set.Icc (0 : ℝ) 1}
        a ≤ sInf S ∧ sInf S ≤ sSup S ∧ sSup S ≤ b := by
  rw [isBalancedWeight_iff_div hν.isPosWeight]
  refine ⟨fun ⟨a, b, ha, hb, h⟩ ↦ ⟨a, b, ha, hb, fun x ↦ ?_⟩,
      fun ⟨a, b, ha, hb, h⟩ ↦ ⟨a, b, ha, hb, fun x y hy ↦ ?_⟩⟩
  · let S := (fun y : EuclideanSpace ℝ (Fin d) ↦ ν (x + y) / ν x) ''
      {y : EuclideanSpace ℝ (Fin d) | ∀ j, y j ∈ Set.Icc (0 : ℝ) 1}
    have hne : S.Nonempty := ⟨ν (x + 0) / ν x, 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hbb : BddBelow S := ⟨a, by rintro r ⟨y, hy, rfl⟩; exact (h x y hy).1⟩
    have hba : BddAbove S := ⟨b, by rintro r ⟨y, hy, rfl⟩; exact (h x y hy).2⟩
    exact ⟨le_csInf hne (by rintro r ⟨y, hy, rfl⟩; exact (h x y hy).1),
      (csInf_le hbb ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, rfl⟩).trans
        (le_csSup hba ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, rfl⟩),
      csSup_le hne (by rintro r ⟨y, hy, rfl⟩; exact (h x y hy).2)⟩
  · obtain ⟨ha_le, _, hle_b⟩ := h x
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ ν (x + y) / ν x) :=
      (hν.continuous.comp (continuous_const.add continuous_id)).div_const _
    have hcomp := isCompact_unitBox.image hcont
    exact ⟨ha_le.trans (csInf_le hcomp.bddBelow ⟨y, hy, rfl⟩),
      (le_csSup hcomp.bddAbove ⟨y, hy, rfl⟩).trans hle_b⟩

/-- A weight `ν : E → ℝ` satisfies the Gelfand–Raikov–Shilov (GRS) condition if
`(ν (n • z)) ^ (n⁻¹ : ℝ) → 1` as `n → ∞` for every `z : E`. -/
@[expose] def HasGRSCondition {E : Type*} [SMul ℕ E] (ν : E → ℝ) : Prop :=
  ∀ z : E, Tendsto (fun n : ℕ ↦ (ν (n • z)) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1)

lemma hasGRSCondition_def {E : Type*} [SMul ℕ E] (ν : E → ℝ) :
    HasGRSCondition ν =
      (∀ z : E, Tendsto (fun n : ℕ ↦ (ν (n • z)) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1)) := rfl

@[grind =]
lemma hasGRSCondition_iff {E : Type*} [SMul ℕ E] (ν : E → ℝ) :
    HasGRSCondition ν ↔
      ∀ z : E, Tendsto (fun n : ℕ ↦ (ν (n • z)) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := Iff.rfl

/-- A weight `ν : E → ℝ` is Gröchenig–Leinert admissible if it satisfies the GRS condition and
equals `Real.exp (ρ (nrm x))` for a continuous separating seminorm `nrm` and a continuous
nonnegative concave `ρ : [0, ∞) → [0, ∞)` with `ρ 0 = 0`. -/
@[expose] def IsAdmissibleWeight {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : E → ℝ) : Prop :=
  HasGRSCondition ν ∧ ∃ (nrm : Seminorm ℝ E) (ρ : ℝ → ℝ),
    (∀ x, nrm x = 0 → x = 0) ∧ Continuous nrm ∧ ContinuousOn ρ (Set.Ici 0) ∧
    ConcaveOn ℝ (Set.Ici 0) ρ ∧ (∀ t ∈ Set.Ici 0, 0 ≤ ρ t) ∧ ρ 0 = 0 ∧
    ∀ x, ν x = Real.exp (ρ (nrm x))

lemma isAdmissibleWeight_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : E → ℝ) :
    IsAdmissibleWeight ν = (HasGRSCondition ν ∧ ∃ (nrm : Seminorm ℝ E) (ρ : ℝ → ℝ),
      (∀ x, nrm x = 0 → x = 0) ∧ Continuous nrm ∧ ContinuousOn ρ (Set.Ici 0) ∧
      ConcaveOn ℝ (Set.Ici 0) ρ ∧ (∀ t ∈ Set.Ici 0, 0 ≤ ρ t) ∧ ρ 0 = 0 ∧
      ∀ x, ν x = Real.exp (ρ (nrm x))) := rfl

@[grind =]
lemma isAdmissibleWeight_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : E → ℝ) :
    IsAdmissibleWeight ν ↔ HasGRSCondition ν ∧ ∃ (nrm : Seminorm ℝ E) (ρ : ℝ → ℝ),
      (∀ x, nrm x = 0 → x = 0) ∧ Continuous nrm ∧ ContinuousOn ρ (Set.Ici 0) ∧
      ConcaveOn ℝ (Set.Ici 0) ρ ∧ (∀ t ∈ Set.Ici 0, 0 ≤ ρ t) ∧ ρ 0 = 0 ∧
      ∀ x, ν x = Real.exp (ρ (nrm x)) := Iff.rfl

end Predicates

/-! ### General Structural Properties of Weights -/

section GeneralWeights

/-- Any submultiplicative weight positive at `0` satisfies `1 ≤ w 0`. -/
theorem one_le_zero_of_isSubmultWeight {E : Type*} [AddZeroClass E] {w : E → ℝ}
    (hw0 : 0 < w 0) (hsub : IsSubmultWeight w) : 1 ≤ w 0 := by
  have h := hsub 0 0; rw [add_zero] at h; nlinarith

/-- Any submultiplicative, symmetric, strictly positive weight satisfies `1 ≤ w x` everywhere. -/
theorem one_le_of_isSubmultWeight_of_isSymmWeight {E : Type*} [AddGroup E] {w : E → ℝ}
    (hpos : IsPosWeight w) (hsub : IsSubmultWeight w) (hsym : IsSymmWeight w) (x : E) :
    1 ≤ w x := by
  have h0 : 1 ≤ w 0 := one_le_zero_of_isSubmultWeight (hpos 0) hsub
  have hsq : 1 ≤ w x * w x := by
    have h := hsub x (-x); rw [add_neg_cancel, hsym x] at h; exact h0.trans h
  nlinarith [hpos x]

/-- Every submultiplicative weight is `ν`-moderate with constant `C = 1`. -/
theorem IsSubmultWeight.isModerateWeight {E : Type*} [Add E] {ν : E → ℝ}
    (hν : IsSubmultWeight ν) : IsModerateWeight ν ν :=
  ⟨1, zero_lt_one, fun x y ↦ by simpa only [one_mul] using hν x y⟩

/-- On `EuclideanSpace ℝ (Fin d)`, every continuous, positive, submultiplicative weight is
balanced. -/
theorem IsWeight.isBalancedWeight_of_isSubmultWeight {d : ℕ} {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    (hν : IsWeight ν) (hsub : IsSubmultWeight ν) : IsBalancedWeight ν := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ j, y j ∈ Set.Icc (0 : ℝ) 1}
  have hK : IsCompact K := isCompact_unitBox
  obtain ⟨B, hB⟩ := hK.bddAbove_image hν.continuous.continuousOn
  obtain ⟨M, hM⟩ := (hK.image continuous_neg).bddAbove_image hν.continuous.continuousOn
  refine ⟨(max M 1)⁻¹, max B 1, by positivity, by positivity, fun x y hy ↦ ⟨?_, ?_⟩⟩
  · have hny : ν (-y) ≤ max M 1 := (hM ⟨-y, ⟨y, hy, rfl⟩, rfl⟩).trans (le_max_left M 1)
    have hx_le : ν x ≤ ν (x + y) * max M 1 := by
      calc ν x = ν ((x + y) + (-y)) := by rw [add_neg_cancel_right]
        _ ≤ ν (x + y) * ν (-y) := hsub (x + y) (-y)
        _ ≤ ν (x + y) * max M 1 := mul_le_mul_of_nonneg_left hny (hν.pos _).le
    exact (inv_mul_le_iff₀ (by positivity)).2 (by simpa only [mul_comm (max M 1)] using hx_le)
  · have hy_le : ν y ≤ max B 1 := (hB ⟨y, hy, rfl⟩).trans (le_max_left B 1)
    exact (hsub x y).trans ((mul_le_mul_of_nonneg_left hy_le (hν.pos x).le).trans_eq
      (mul_comm _ _))

section Combinators

lemma isPosWeight_const_one {E : Type*} : IsPosWeight (fun _ : E ↦ (1 : ℝ)) := fun _ ↦ zero_lt_one

lemma isWeight_const_one {E : Type*} [TopologicalSpace E] :
    IsWeight (fun _ : E ↦ (1 : ℝ)) := ⟨continuous_const, fun _ ↦ zero_lt_one⟩

lemma isSubmultWeight_const_one {E : Type*} [Add E] :
    IsSubmultWeight (fun _ : E ↦ (1 : ℝ)) := fun _ _ ↦ by norm_num

lemma isSymmWeight_const_one {E : Type*} [Neg E] :
    IsSymmWeight (fun _ : E ↦ (1 : ℝ)) := fun _ ↦ rfl

lemma isBalancedWeight_const_one {d : ℕ} :
    IsBalancedWeight (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) :=
  ⟨1, 1, zero_lt_one, zero_lt_one, fun _ _ _ ↦ by norm_num⟩

lemma hasGRSCondition_const_one {E : Type*} [SMul ℕ E] :
    HasGRSCondition (fun _ : E ↦ (1 : ℝ)) := fun _ ↦ by simp

lemma IsPosWeight.mul {E : Type*} {u v : E → ℝ} (hu : IsPosWeight u) (hv : IsPosWeight v) :
    IsPosWeight (fun x ↦ u x * v x) := fun x ↦ mul_pos (hu x) (hv x)

/-- Pointwise product of continuous positive weights is a continuous positive weight. -/
theorem IsWeight.mul {E : Type*} [TopologicalSpace E] {u v : E → ℝ}
    (hu : IsWeight u) (hv : IsWeight v) : IsWeight (fun x ↦ u x * v x) :=
  ⟨hu.continuous.mul hv.continuous, fun x ↦ mul_pos (hu.pos x) (hv.pos x)⟩

/-- Pointwise product of positive submultiplicative weights is submultiplicative. -/
theorem IsSubmultWeight.mul {E : Type*} [Add E] {u v : E → ℝ}
    (hu_pos : IsPosWeight u) (hv_pos : IsPosWeight v)
    (hu : IsSubmultWeight u) (hv : IsSubmultWeight v) :
    IsSubmultWeight (fun x ↦ u x * v x) := fun x y ↦ by
  calc u (x + y) * v (x + y)
      ≤ (u x * u y) * (v x * v y) :=
        mul_le_mul (hu x y) (hv x y) (hv_pos _).le (mul_nonneg (hu_pos x).le (hu_pos y).le)
    _ = (u x * v x) * (u y * v y) := by ring

/-- Pointwise product of symmetric weights is symmetric. -/
theorem IsSymmWeight.mul {E : Type*} [Neg E] {u v : E → ℝ}
    (hu : IsSymmWeight u) (hv : IsSymmWeight v) : IsSymmWeight (fun x ↦ u x * v x) :=
  fun x ↦ by dsimp only; rw [hu x, hv x]

/-- Product of `ν₁`- and `ν₂`-moderate weights is `(ν₁ * ν₂)`-moderate. -/
theorem IsModerateWeight.mul {E : Type*} [Add E] {m₁ m₂ ν₁ ν₂ : E → ℝ}
    (hm₁_pos : IsPosWeight m₁) (hm₂_pos : IsPosWeight m₂)
    (hm₁ : IsModerateWeight m₁ ν₁) (hm₂ : IsModerateWeight m₂ ν₂) :
    IsModerateWeight (fun x ↦ m₁ x * m₂ x) (fun x ↦ ν₁ x * ν₂ x) := by
  obtain ⟨C₁, hC₁, h₁⟩ := hm₁; obtain ⟨C₂, hC₂, h₂⟩ := hm₂
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun x y ↦ ?_⟩
  calc m₁ (x + y) * m₂ (x + y)
      ≤ (C₁ * m₁ x * ν₁ y) * (C₂ * m₂ x * ν₂ y) :=
        mul_le_mul (h₁ x y) (h₂ x y) (hm₂_pos _).le ((hm₁_pos _).le.trans (h₁ x y))
    _ = (C₁ * C₂) * (m₁ x * m₂ x) * (ν₁ y * ν₂ y) := by ring

/-- Pointwise product of positive balanced weights is balanced. -/
theorem IsBalancedWeight.mul {d : ℕ} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_pos : IsPosWeight u) (hv_pos : IsPosWeight v)
    (hu : IsBalancedWeight u) (hv : IsBalancedWeight v) :
    IsBalancedWeight (fun x ↦ u x * v x) := by
  obtain ⟨a₁, b₁, ha₁, hb₁, h₁⟩ := hu; obtain ⟨a₂, b₂, ha₂, hb₂, h₂⟩ := hv
  refine ⟨a₁ * a₂, b₁ * b₂, mul_pos ha₁ ha₂, mul_pos hb₁ hb₂, fun x y hy ↦ ⟨?_, ?_⟩⟩
  · calc a₁ * a₂ * (u x * v x) = (a₁ * u x) * (a₂ * v x) := by ring
      _ ≤ u (x + y) * v (x + y) := mul_le_mul (h₁ x y hy).1 (h₂ x y hy).1
          (mul_nonneg ha₂.le (hv_pos x).le) (hu_pos _).le
  · calc u (x + y) * v (x + y) ≤ (b₁ * u x) * (b₂ * v x) :=
          mul_le_mul (h₁ x y hy).2 (h₂ x y hy).2 (hv_pos _).le (mul_nonneg hb₁.le (hu_pos x).le)
      _ = b₁ * b₂ * (u x * v x) := by ring

/-- Pointwise product of positive GRS weights satisfies the GRS condition. -/
theorem HasGRSCondition.mul {E : Type*} [SMul ℕ E] {u v : E → ℝ}
    (hu_pos : IsPosWeight u) (hv_pos : IsPosWeight v)
    (hu : HasGRSCondition u) (hv : HasGRSCondition v) :
    HasGRSCondition (fun x ↦ u x * v x) := fun z ↦ by
  have hcon : (fun n : ℕ ↦ (u (n • z) * v (n • z)) ^ ((n : ℝ)⁻¹)) =
      fun n : ℕ ↦ (u (n • z)) ^ ((n : ℝ)⁻¹) * (v (n • z)) ^ ((n : ℝ)⁻¹) := by
    ext n; exact Real.mul_rpow (hu_pos _).le (hv_pos _).le
  rw [hcon]; simpa only [mul_one] using (hu z).mul (hv z)

lemma IsPosWeight.rpow {E : Type*} {w : E → ℝ} (hw : IsPosWeight w) (p : ℝ) :
    IsPosWeight (fun x ↦ (w x) ^ p) := fun x ↦ Real.rpow_pos_of_pos (hw x) p

lemma IsWeight.rpow {E : Type*} [TopologicalSpace E] {w : E → ℝ} (hw : IsWeight w) (p : ℝ) :
    IsWeight (fun x ↦ (w x) ^ p) :=
  PaperLib.Metric.IsWeight.rpow hw p

lemma IsSubmultWeight.rpow {E : Type*} [Add E] {w : E → ℝ}
    (hw_pos : IsPosWeight w) (hw : IsSubmultWeight w) {p : ℝ} (hp : 0 ≤ p) :
    IsSubmultWeight (fun x ↦ (w x) ^ p) := fun x y ↦ by
  calc (w (x + y)) ^ p ≤ (w x * w y) ^ p := Real.rpow_le_rpow (hw_pos _).le (hw x y) hp
    _ = (w x) ^ p * (w y) ^ p := Real.mul_rpow (hw_pos x).le (hw_pos y).le

lemma IsSymmWeight.rpow {E : Type*} [Neg E] {w : E → ℝ} (hw : IsSymmWeight w) (p : ℝ) :
    IsSymmWeight (fun x ↦ (w x) ^ p) := fun x ↦ by dsimp only; rw [hw x]

lemma HasGRSCondition.rpow {E : Type*} [SMul ℕ E] {w : E → ℝ}
    (hw_pos : IsPosWeight w) (hw : HasGRSCondition w) (p : ℝ) :
    HasGRSCondition (fun x ↦ (w x) ^ p) := fun z ↦ by
  have hcon : (fun n : ℕ ↦ ((w (n • z)) ^ p) ^ ((n : ℝ)⁻¹)) =
      fun n : ℕ ↦ ((w (n • z)) ^ ((n : ℝ)⁻¹)) ^ p := by
    ext n; rw [← Real.rpow_mul (hw_pos _).le, ← Real.rpow_mul (hw_pos _).le, mul_comm]
  rw [hcon]; simpa only [Real.one_rpow] using (hw z).rpow_const (Or.inl one_ne_zero)

lemma IsWeight.smul_comp {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → ℝ} (hw : IsWeight w) (c : ℝ) : IsWeight (fun x ↦ w (c • x)) :=
  ⟨hw.continuous.comp (continuous_const_smul c), fun x ↦ hw.pos (c • x)⟩

lemma IsSubmultWeight.smul_comp {E : Type*} [AddCommGroup E] [Module ℝ E]
    {w : E → ℝ} (hw : IsSubmultWeight w) (c : ℝ) : IsSubmultWeight (fun x ↦ w (c • x)) :=
  fun x y ↦ by simpa only [smul_add] using hw (c • x) (c • y)

lemma IsSymmWeight.smul_comp {E : Type*} [AddCommGroup E] [Module ℝ E]
    {w : E → ℝ} (hw : IsSymmWeight w) (c : ℝ) : IsSymmWeight (fun x ↦ w (c • x)) :=
  fun x ↦ by simpa only [smul_neg] using hw (c • x)

lemma HasGRSCondition.smul_comp {E : Type*} [AddCommGroup E] [Module ℝ E]
    {w : E → ℝ} (hw : HasGRSCondition w) (c : ℝ) : HasGRSCondition (fun x ↦ w (c • x)) := by
  intro z
  have hcon : (fun n : ℕ ↦ (w (c • (n • z))) ^ ((n : ℝ)⁻¹)) =
      fun n : ℕ ↦ (w (n • (c • z))) ^ ((n : ℝ)⁻¹) := by ext n; rw [smul_comm]
  rw [hcon]; exact hw (c • z)

end Combinators

end GeneralWeights

/-! ### Concavity Lemmas and Properties of Admissible Weights -/

section ConcaveHelpers

/-- A nonnegative concave function on `[0, ∞)` is nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_of_concaveOn_Ici_nonneg {ρ : ℝ → ℝ}
    (hconv : ConcaveOn ℝ (Set.Ici 0) ρ) (hnn : ∀ t ∈ Set.Ici 0, 0 ≤ ρ t) :
    MonotoneOn ρ (Set.Ici 0) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  · by_contra hlt; push Not at hlt
    set δ : ℝ := ρ a - ρ b
    have hδ : 0 < δ := sub_pos.mpr hlt
    set M : ℝ := b + 1 + (ρ b + 1) * (b - a) / δ
    have hbM : b < M := by
      have h1 : 0 ≤ (ρ b + 1) * (b - a) / δ :=
        div_nonneg (mul_nonneg (by linarith [hnn b hb]) (sub_nonneg.mpr hab.le)) hδ.le
      linarith
    have hM_mem : M ∈ Set.Ici (0 : ℝ) := (hb.trans_lt hbM).le
    have hslope := hconv.slope_anti_adjacent ha hM_mem hab hbM
    rw [div_le_iff₀ (sub_pos.mpr hbM)] at hslope
    have h1 : ρ M - ρ b ≤ -(δ * (M - b) / (b - a)) :=
      hslope.trans_eq (by simp only [δ]; ring)
    have h2 : ρ b + 1 < δ * (M - b) / (b - a) := by
      rw [show M - b = 1 + (ρ b + 1) * (b - a) / δ by simp only [M]; ring,
        show δ * (1 + (ρ b + 1) * (b - a) / δ) / (b - a) = δ / (b - a) + (ρ b + 1) by
          field_simp]
      linarith [div_pos hδ (sub_pos.mpr hab)]
    exact not_le_of_gt (by linarith : ρ M < 0) (hnn M hM_mem)

/-- A concave function on `[0, ∞)` vanishing at `0` is subadditive on `[0, ∞)`. -/
theorem subadditive_of_concaveOn_Ici_zero {ρ : ℝ → ℝ}
    (hconv : ConcaveOn ℝ (Set.Ici 0) ρ) (hzero : ρ 0 = 0)
    {a b : ℝ} (ha : a ∈ Set.Ici 0) (hb : b ∈ Set.Ici 0) : ρ (a + b) ≤ ρ a + ρ b := by
  rcases ha.eq_or_lt with rfl | ha_pos; · simp [hzero]
  rcases hb.eq_or_lt with rfl | hb_pos; · simp [hzero]
  have hab : 0 < a + b := add_pos ha_pos hb_pos
  have h1 := hconv.2 (show a + b ∈ Set.Ici (0 : ℝ) from hab.le) (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
    (div_nonneg ha_pos.le hab.le) (div_nonneg hb_pos.le hab.le) (by field_simp)
  have h2 := hconv.2 (show a + b ∈ Set.Ici (0 : ℝ) from hab.le) (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
    (div_nonneg hb_pos.le hab.le) (div_nonneg ha_pos.le hab.le) (by field_simp; ring)
  simp only [smul_eq_mul, hzero, mul_zero, add_zero, div_mul_cancel₀ _ hab.ne'] at h1 h2
  have hcoeff : a / (a + b) * ρ (a + b) + b / (a + b) * ρ (a + b) = ρ (a + b) := by
    rw [← add_mul]; field_simp
  linarith

/-- Chord-shift monotonicity for a concave function on `[0, ∞)`:
`ρ (b + h) - ρ b ≤ ρ (a + h) - ρ a` whenever `0 ≤ a ≤ b` and `0 ≤ h`. -/
theorem add_sub_le_of_concaveOn_Ici {ρ : ℝ → ℝ} (hconv : ConcaveOn ℝ (Set.Ici 0) ρ)
    {a b h : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hh : 0 ≤ h) :
    ρ (b + h) - ρ b ≤ ρ (a + h) - ρ a := by
  rcases hab.eq_or_lt with rfl | hab_lt; · exact le_rfl
  rcases hh.eq_or_lt with rfl | hh_pos; · simp
  have hs : 0 < (b - a) + h := by linarith
  have hbh : b + h ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
  have h1 := hconv.2 ha hbh (div_nonneg (sub_nonneg.mpr hab) hs.le)
    (div_nonneg hh_pos.le hs.le) (by field_simp)
  have h2 := hconv.2 ha hbh (div_nonneg hh_pos.le hs.le)
    (div_nonneg (sub_nonneg.mpr hab) hs.le) (by field_simp; ring)
  simp only [smul_eq_mul] at h1 h2
  rw [show (b - a) / ((b - a) + h) * a + h / ((b - a) + h) * (b + h) = a + h by
    field_simp; ring] at h1
  rw [show h / ((b - a) + h) * a + (b - a) / ((b - a) + h) * (b + h) = b by
    field_simp; ring] at h2
  have hc1 : (b - a) / ((b - a) + h) * ρ a + h / ((b - a) + h) * ρ a = ρ a := by
    rw [← add_mul]; field_simp
  have hc2 : h / ((b - a) + h) * ρ (b + h) + (b - a) / ((b - a) + h) * ρ (b + h) = ρ (b + h) := by
    rw [← add_mul]; field_simp; ring
  linarith

end ConcaveHelpers

section AdmissibleProps

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {ν : E → ℝ}

lemma IsAdmissibleWeight.hasGRSCondition (hν : IsAdmissibleWeight ν) : HasGRSCondition ν := hν.1

lemma IsAdmissibleWeight.isPosWeight (hν : IsAdmissibleWeight ν) : IsPosWeight ν := by
  obtain ⟨_, nrm, ρ, _, _, _, _, _, _, hform⟩ := id hν
  exact fun x ↦ by rw [hform x]; exact Real.exp_pos _

lemma IsAdmissibleWeight.isWeight (hν : IsAdmissibleWeight ν) : IsWeight ν := by
  have hpos := hν.isPosWeight
  obtain ⟨_, nrm, ρ, _, hnrm_cont, hρ_cont, _, _, _, hform⟩ := id hν
  refine ⟨?_, hpos⟩
  rw [show ν = fun x ↦ Real.exp (ρ (nrm x)) from funext hform]
  exact continuousOn_univ.mp (Real.continuous_exp.comp_continuousOn
    (hρ_cont.comp hnrm_cont.continuousOn fun x _ ↦ apply_nonneg nrm x))

lemma IsAdmissibleWeight.isSubmultWeight (hν : IsAdmissibleWeight ν) : IsSubmultWeight ν := by
  obtain ⟨_, nrm, ρ, _, _, _, hρ_conv, hρ_nn, hρ0, hform⟩ := id hν
  have hρ_mono := monotoneOn_of_concaveOn_Ici_nonneg hρ_conv hρ_nn
  intro x y
  rw [hform (x + y), hform x, hform y, ← Real.exp_add]
  exact Real.exp_le_exp.mpr <|
    (hρ_mono (apply_nonneg nrm (x + y)) (add_nonneg (apply_nonneg nrm x) (apply_nonneg nrm y))
      (map_add_le_add nrm x y)).trans
      (subadditive_of_concaveOn_Ici_zero hρ_conv hρ0 (apply_nonneg nrm x) (apply_nonneg nrm y))

lemma IsAdmissibleWeight.isSymmWeight (hν : IsAdmissibleWeight ν) : IsSymmWeight ν := by
  obtain ⟨_, nrm, ρ, _, _, _, _, _, _, hform⟩ := id hν
  exact fun x ↦ by rw [hform (-x), hform x, map_neg_eq_map]

lemma IsAdmissibleWeight.apply_zero (hν : IsAdmissibleWeight ν) : ν 0 = 1 := by
  obtain ⟨_, nrm, ρ, _, _, _, _, _, hρ0, hform⟩ := id hν
  rw [hform 0, map_zero nrm, hρ0, Real.exp_zero]

lemma IsAdmissibleWeight.one_le (hν : IsAdmissibleWeight ν) (x : E) : 1 ≤ ν x :=
  one_le_of_isSubmultWeight_of_isSymmWeight hν.isPosWeight hν.isSubmultWeight hν.isSymmWeight x

lemma IsAdmissibleWeight.isBalancedWeight {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsAdmissibleWeight w) : IsBalancedWeight w :=
  hw.isWeight.isBalancedWeight_of_isSubmultWeight hw.isSubmultWeight

end AdmissibleProps

/-! ### Constructing Admissible Weights, Dilations, Powers, and Products -/

section Builders

/-- Construct an admissible weight `x ↦ Real.exp (ρ (nrm x))` from a continuous separating
seminorm `nrm`, a nonnegative concave `ρ : [0, ∞) → [0, ∞)` vanishing at `0`, and
`HasGRSCondition`. -/
theorem isAdmissibleWeight_exp_comp_seminorm {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (nrm : Seminorm ℝ E) (ρ : ℝ → ℝ)
    (hnrm_sep : ∀ x, nrm x = 0 → x = 0) (hnrm_cont : Continuous nrm)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0)) (hρ_conv : ConcaveOn ℝ (Set.Ici 0) ρ)
    (hρ_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ρ t) (hρ0 : ρ 0 = 0)
    (hgrs : HasGRSCondition (fun x ↦ Real.exp (ρ (nrm x)))) :
    IsAdmissibleWeight (fun x ↦ Real.exp (ρ (nrm x))) :=
  ⟨hgrs, nrm, ρ, hnrm_sep, hnrm_cont, hρ_cont, hρ_conv, hρ_nn, hρ0, fun _ ↦ rfl⟩

/-- Construct an admissible weight `x ↦ Real.exp (ρ (nrm x))` directly from the asymptotic
slope condition `ρ t / t → 0` as `t → ∞`. -/
theorem isAdmissibleWeight_of_tendsto_div_atTop {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (nrm : Seminorm ℝ E) (ρ : ℝ → ℝ)
    (hnrm_sep : ∀ x, nrm x = 0 → x = 0) (hnrm_cont : Continuous nrm)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0)) (hρ_conv : ConcaveOn ℝ (Set.Ici 0) ρ)
    (hρ_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ρ t) (hρ0 : ρ 0 = 0)
    (hlim : Tendsto (fun t : ℝ ↦ ρ t / t) atTop (𝓝 0)) :
    IsAdmissibleWeight (fun x ↦ Real.exp (ρ (nrm x))) := by
  refine isAdmissibleWeight_exp_comp_seminorm nrm ρ hnrm_sep hnrm_cont hρ_cont hρ_conv
    hρ_nn hρ0 fun z ↦ ?_
  rcases eq_or_lt_of_le (apply_nonneg nrm z) with hz0 | hz_pos
  · have hcon : (fun n : ℕ ↦ (Real.exp (ρ (nrm (n • z)))) ^ ((n : ℝ)⁻¹)) = fun _ ↦ 1 := by
      ext n
      rw [← Nat.cast_smul_eq_nsmul ℝ n z, map_smul_eq_mul, ← hz0, mul_zero, hρ0,
        Real.exp_zero, Real.one_rpow]
    rw [hcon]; exact tendsto_const_nhds
  · have hmul : Tendsto (fun n : ℕ ↦ nrm z * (ρ ((n : ℝ) * nrm z) / ((n : ℝ) * nrm z)))
        atTop (𝓝 0) := by
      have h := (hlim.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hz_pos)).const_mul (nrm z)
      simpa only [Function.comp_def, mul_zero] using h
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (ρ (nrm (n • z)) / n)) atTop (𝓝 1) := by
      rw [← Real.exp_zero]
      refine Real.continuous_exp.continuousAt.tendsto.comp (hmul.congr' ?_)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← Nat.cast_smul_eq_nsmul ℝ n z, map_smul_eq_mul, Real.norm_natCast]
      field_simp [hz_pos.ne', hn0]
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [← Real.exp_mul, div_eq_mul_inv]

/-- The constant weight `1` is admissible on any normed space. -/
theorem isAdmissibleWeight_const_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsAdmissibleWeight (fun _ : E ↦ (1 : ℝ)) := by
  have h : (fun _ : E ↦ (1 : ℝ)) = fun x ↦ Real.exp ((fun _ ↦ (0 : ℝ)) (normSeminorm ℝ E x)) := by
    ext; simp
  rw [h]
  exact isAdmissibleWeight_of_tendsto_div_atTop (normSeminorm ℝ E) (fun _ ↦ 0)
    (fun x hx ↦ norm_eq_zero.mp hx) continuous_norm continuousOn_const
    (concaveOn_const 0 (convex_Ici 0)) (fun _ _ ↦ le_rfl) rfl
    (by simpa only [zero_div] using tendsto_const_nhds)

/-- Scalar dilation `x ↦ ν (c • x)` preserves admissibility. -/
theorem IsAdmissibleWeight.smul_comp {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : E → ℝ} (hν : IsAdmissibleWeight ν) (c : ℝ) :
    IsAdmissibleWeight (fun x ↦ ν (c • x)) := by
  obtain ⟨hgrs, nrm, ρ, hnrm_sep, hnrm_cont, hρ_cont, hρ_conv, hρ_nn, hρ0, hform⟩ := id hν
  refine ⟨hgrs.smul_comp c, nrm, fun t ↦ ρ (|c| * t), hnrm_sep, hnrm_cont, ?_, ?_, ?_, ?_, ?_⟩
  · exact hρ_cont.comp (continuous_const.mul continuous_id).continuousOn
      fun t ht ↦ mul_nonneg (abs_nonneg c) ht
  · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simpa only [smul_eq_mul, mul_add, mul_left_comm] using
      hρ_conv.2 (mul_nonneg (abs_nonneg c) hx) (mul_nonneg (abs_nonneg c) hy) ha hb hab
  · exact fun t ht ↦ hρ_nn (|c| * t) (mul_nonneg (abs_nonneg c) ht)
  · simp [hρ0]
  · intro x; dsimp only; rw [hform (c • x), map_smul_eq_mul, Real.norm_eq_abs]

/-- Raising an admissible weight to a nonnegative power `p ≥ 0` preserves admissibility. -/
theorem IsAdmissibleWeight.rpow {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : E → ℝ} (hν : IsAdmissibleWeight ν) {p : ℝ} (hp : 0 ≤ p) :
    IsAdmissibleWeight (fun x ↦ (ν x) ^ p) := by
  have hpos := hν.isPosWeight
  obtain ⟨hgrs, nrm, ρ, hnrm_sep, hnrm_cont, hρ_cont, hρ_conv, hρ_nn, hρ0, hform⟩ := id hν
  refine ⟨hgrs.rpow hpos p, nrm, fun t ↦ p * ρ t, hnrm_sep, hnrm_cont,
    continuousOn_const.mul hρ_cont, ?_, fun t ht ↦ mul_nonneg hp (hρ_nn t ht),
    by simp [hρ0], fun x ↦ by dsimp only; rw [hform x, ← Real.exp_mul, mul_comm p]⟩
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := mul_le_mul_of_nonneg_left (hρ_conv.2 hx hy ha hb hab) hp
  simp only [smul_eq_mul] at h ⊢; linarith

/-- Product of two admissible weights defined via the same seminorm `nrm` is admissible. -/
theorem isAdmissibleWeight_mul_of_same_seminorm {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {u v : E → ℝ} {nrm : Seminorm ℝ E} {ρ₁ ρ₂ : ℝ → ℝ}
    (hnrm_sep : ∀ x, nrm x = 0 → x = 0) (hnrm_cont : Continuous nrm)
    (hu_grs : HasGRSCondition u) (hv_grs : HasGRSCondition v)
    (hρ₁_cont : ContinuousOn ρ₁ (Set.Ici 0)) (hρ₁_conv : ConcaveOn ℝ (Set.Ici 0) ρ₁)
    (hρ₁_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ρ₁ t) (hρ₁0 : ρ₁ 0 = 0)
    (hρ₂_cont : ContinuousOn ρ₂ (Set.Ici 0)) (hρ₂_conv : ConcaveOn ℝ (Set.Ici 0) ρ₂)
    (hρ₂_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ρ₂ t) (hρ₂0 : ρ₂ 0 = 0)
    (hu_form : ∀ x, u x = Real.exp (ρ₁ (nrm x)))
    (hv_form : ∀ x, v x = Real.exp (ρ₂ (nrm x))) :
    IsAdmissibleWeight (fun x ↦ u x * v x) := by
  have hu_pos : IsPosWeight u := fun x ↦ by rw [hu_form x]; exact Real.exp_pos _
  have hv_pos : IsPosWeight v := fun x ↦ by rw [hv_form x]; exact Real.exp_pos _
  refine ⟨hu_grs.mul hu_pos hv_pos hv_grs, nrm, ρ₁ + ρ₂, hnrm_sep, hnrm_cont,
    hρ₁_cont.add hρ₂_cont, hρ₁_conv.add hρ₂_conv,
    fun t ht ↦ add_nonneg (hρ₁_nn t ht) (hρ₂_nn t ht),
    by simp [hρ₁0, hρ₂0], fun x ↦ by dsimp only; rw [hu_form x, hv_form x, ← Real.exp_add]; rfl⟩

end Builders

/-! ### Polynomial and Subexponential Weights -/

section StandardWeights

/-- The polynomial weight `polyWeight s x = (1 + ‖x‖) ^ s`. -/
@[expose] noncomputable def polyWeight {E : Type*} [Norm E] (s : ℝ) (x : E) : ℝ :=
  (1 + ‖x‖) ^ s

lemma polyWeight_def {E : Type*} [Norm E] (s : ℝ) (x : E) :
    polyWeight s x = (1 + ‖x‖) ^ s := rfl

@[simp, grind =]
lemma polyWeight_apply {E : Type*} [Norm E] (s : ℝ) (x : E) :
    polyWeight s x = (1 + ‖x‖) ^ s := rfl

/-- `polyWeight s` evaluates to `1` at `0`. -/
lemma polyWeight_zero {E : Type*} [SeminormedAddCommGroup E] (s : ℝ) :
    polyWeight s (0 : E) = 1 := by simp

/-- The subexponential weight `subexpWeight α β s x = Real.exp (α * ‖x‖ ^ β) * (1 + ‖x‖) ^ s`. -/
@[expose] noncomputable def subexpWeight {E : Type*} [Norm E] (α β s : ℝ) (x : E) : ℝ :=
  Real.exp (α * ‖x‖ ^ β) * (1 + ‖x‖) ^ s

lemma subexpWeight_def {E : Type*} [Norm E] (α β s : ℝ) (x : E) :
    subexpWeight α β s x = Real.exp (α * ‖x‖ ^ β) * (1 + ‖x‖) ^ s := rfl

@[simp, grind =]
lemma subexpWeight_apply {E : Type*} [Norm E] (α β s : ℝ) (x : E) :
    subexpWeight α β s x = Real.exp (α * ‖x‖ ^ β) * (1 + ‖x‖) ^ s := rfl

private lemma one_add_norm_pos {E : Type*} [SeminormedAddCommGroup E] (x : E) : 0 < 1 + ‖x‖ :=
  by linarith [norm_nonneg x]

private lemma one_le_one_add_norm {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]

private lemma tendsto_log_one_add_mul_div_atTop (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ Real.log (1 + (n : ℝ) * c) / n) atTop (𝓝 0) := by
  have hsum := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).add
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := Real.log (2 + c)))
  simp only [Function.comp_def, id_eq, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n _
    exact div_nonneg (Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
      (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog_le := Real.log_le_log (by positivity)
      (show 1 + (n : ℝ) * c ≤ n * (2 + c) by nlinarith)
    rw [Real.log_mul hn_pos.ne' (by linarith)] at hlog_le
    simpa only [add_div] using div_le_div_of_nonneg_right hlog_le hn_pos.le

private lemma concaveOn_s_mul_log_one_add {s : ℝ} (hs : 0 ≤ s) :
    ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ ↦ s * Real.log (1 + t)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx1 : 1 + x ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hx])
  have hy1 : 1 + y ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hy])
  have h := strictConcaveOn_log_Ioi.concaveOn.2 hx1 hy1 ha hb hab
  have heq : a • (1 + x) + b • (1 + y) = 1 + (a • x + b • y) := by
    simp only [smul_eq_mul]; linear_combination hab
  rw [heq] at h
  have h' := mul_le_mul_of_nonneg_left h hs
  simp only [smul_eq_mul] at h' ⊢; linarith

private lemma continuousOn_s_mul_log_one_add (s : ℝ) :
    ContinuousOn (fun t : ℝ ↦ s * Real.log (1 + t)) (Set.Ici 0) :=
  continuousOn_const.mul (ContinuousOn.log (continuousOn_const.add continuousOn_id)
    fun _ ht ↦ by linarith [Set.mem_Ici.mp ht])

private lemma tendsto_log_one_add_div_atTop :
    Tendsto (fun t : ℝ ↦ Real.log (1 + t) / t) atTop (𝓝 0) := by
  have hsum := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.add
    (tendsto_const_nhds.div_atTop tendsto_id (a := Real.log 2))
  simp only [id_eq, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hlog_le := Real.log_le_log (by linarith) (show 1 + t ≤ t * 2 by linarith)
    rw [Real.log_mul (by linarith) (by norm_num)] at hlog_le
    simpa only [add_div] using div_le_div_of_nonneg_right hlog_le (by linarith)

/-- `polyWeight s` is strictly positive everywhere. -/
lemma isPosWeight_polyWeight {E : Type*} [SeminormedAddCommGroup E] (s : ℝ) :
    IsPosWeight (polyWeight (E := E) s) :=
  fun x ↦ Real.rpow_pos_of_pos (one_add_norm_pos x) s

/-- `polyWeight s` is a continuous positive weight for all `s : ℝ`. -/
lemma isWeight_polyWeight {E : Type*} [SeminormedAddCommGroup E] (s : ℝ) :
    IsWeight (polyWeight (E := E) s) :=
  ⟨(continuous_const.add continuous_norm).rpow_const fun x ↦ Or.inl (one_add_norm_pos x).ne',
    isPosWeight_polyWeight s⟩

/-- `polyWeight s` is submultiplicative for `s ≥ 0`. -/
lemma isSubmultWeight_polyWeight {E : Type*} [SeminormedAddCommGroup E] {s : ℝ} (hs : 0 ≤ s) :
    IsSubmultWeight (polyWeight (E := E) s) := fun x y ↦ by
  simp only [polyWeight_apply]
  have hle : 1 + ‖x + y‖ ≤ (1 + ‖x‖) * (1 + ‖y‖) := by
    nlinarith [norm_add_le x y, mul_nonneg (norm_nonneg x) (norm_nonneg y)]
  exact (Real.rpow_le_rpow (one_add_norm_pos _).le hle hs).trans_eq
    (Real.mul_rpow (one_add_norm_pos x).le (one_add_norm_pos y).le)

/-- `polyWeight s` is symmetric. -/
lemma isSymmWeight_polyWeight {E : Type*} [SeminormedAddCommGroup E] (s : ℝ) :
    IsSymmWeight (polyWeight (E := E) s) := fun x ↦ by simp only [polyWeight_apply, norm_neg]

/-- `polyWeight s` satisfies the GRS condition for every `s : ℝ`. -/
lemma hasGRSCondition_polyWeight {E : Type*} [SeminormedAddCommGroup E] (s : ℝ) :
    HasGRSCondition (polyWeight (E := E) s) := by
  intro z
  have hlog : Tendsto (fun n : ℕ ↦ |s| * (Real.log (1 + (n : ℝ) * ‖z‖) / n)) atTop (𝓝 0) := by
    have h := (tendsto_log_one_add_mul_div_atTop ‖z‖ (norm_nonneg z)).const_mul |s|
    simpa only [mul_zero] using h
  have hupp : Tendsto (fun n : ℕ ↦ Real.exp (|s| * (Real.log (1 + (n : ℝ) * ‖z‖) / n)))
      atTop (𝓝 1) :=
    ((Real.continuous_exp.tendsto 0).comp hlog).congr (fun _ ↦ rfl) |>.trans_eq
      (by rw [Real.exp_zero])
  have hlow : Tendsto (fun n : ℕ ↦ Real.exp (-(|s| * (Real.log (1 + (n : ℝ) * ‖z‖) / n))))
      atTop (𝓝 1) := by
    have hneg : Tendsto (fun n : ℕ ↦ -(|s| * (Real.log (1 + (n : ℝ) * ‖z‖) / n)))
        atTop (𝓝 0) := by
      simpa only [neg_zero] using hlog.neg
    exact ((Real.continuous_exp.tendsto 0).comp hneg).congr (fun _ ↦ rfl) |>.trans_eq
      (by rw [Real.exp_zero])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 1] with n hn
  · have h1 : 1 + ‖n • z‖ ≤ 1 + (n : ℝ) * ‖z‖ := by linarith [norm_nsmul_le (n := n) (a := z)]
    have h2 := Real.log_le_log (one_add_norm_pos _) h1
    simp only [polyWeight_apply]
    rw [← Real.rpow_mul (one_add_norm_pos _).le, Real.rpow_def_of_pos (one_add_norm_pos _)]
    apply Real.exp_le_exp.mpr
    have hnn := Real.log_nonneg (one_le_one_add_norm (n • z))
    calc -(|s| * (Real.log (1 + (n : ℝ) * ‖z‖) / n))
        ≤ -(|s| * (Real.log (1 + ‖n • z‖) / n)) := by gcongr
      _ = Real.log (1 + ‖n • z‖) * (-|s| * (n : ℝ)⁻¹) := by ring
      _ ≤ Real.log (1 + ‖n • z‖) * (s * (n : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (neg_abs_le s) (by positivity)) hnn
  · have h1 : 1 + ‖n • z‖ ≤ 1 + (n : ℝ) * ‖z‖ := by linarith [norm_nsmul_le (n := n) (a := z)]
    have h2 := Real.log_le_log (one_add_norm_pos _) h1
    simp only [polyWeight_apply]
    rw [← Real.rpow_mul (one_add_norm_pos _).le, Real.rpow_def_of_pos (one_add_norm_pos _)]
    apply Real.exp_le_exp.mpr
    have hnn := Real.log_nonneg (one_le_one_add_norm (n • z))
    calc Real.log (1 + ‖n • z‖) * (s * (n : ℝ)⁻¹)
        ≤ Real.log (1 + ‖n • z‖) * (|s| * (n : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self s) (by positivity)) hnn
      _ ≤ Real.log (1 + (n : ℝ) * ‖z‖) * (|s| * (n : ℝ)⁻¹) := by gcongr
      _ = |s| * (Real.log (1 + (n : ℝ) * ‖z‖) / n) := by ring

/-- `polyWeight s` is balanced on `EuclideanSpace ℝ (Fin d)` for `s ≥ 0`. -/
lemma isBalancedWeight_polyWeight {d : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    IsBalancedWeight (polyWeight (E := EuclideanSpace ℝ (Fin d)) s) :=
  (isWeight_polyWeight s).isBalancedWeight_of_isSubmultWeight (isSubmultWeight_polyWeight hs)

/-- `polyWeight s` is admissible for every `s ≥ 0` on any normed space. -/
theorem isAdmissibleWeight_polyWeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} (hs : 0 ≤ s) : IsAdmissibleWeight (polyWeight (E := E) s) := by
  have hform : (polyWeight (E := E) s) =
      fun x ↦ Real.exp ((fun t : ℝ ↦ s * Real.log (1 + t)) (normSeminorm ℝ E x)) := by
    ext x; simp only [polyWeight_apply, coe_normSeminorm]
    rw [Real.rpow_def_of_pos (one_add_norm_pos x), mul_comm]
  rw [hform]
  exact isAdmissibleWeight_of_tendsto_div_atTop (normSeminorm ℝ E) (fun t ↦ s * Real.log (1 + t))
    (fun x hx ↦ norm_eq_zero.mp hx) continuous_norm (continuousOn_s_mul_log_one_add s)
    (concaveOn_s_mul_log_one_add hs)
    (fun t ht ↦ mul_nonneg hs (Real.log_nonneg (by linarith [Set.mem_Ici.mp ht]))) (by simp)
    (by simpa only [mul_zero, mul_div_assoc] using tendsto_log_one_add_div_atTop.const_mul s)

/-- `subexpWeight α β s` is strictly positive everywhere. -/
lemma isPosWeight_subexpWeight {E : Type*} [SeminormedAddCommGroup E] (α β s : ℝ) :
    IsPosWeight (subexpWeight (E := E) α β s) :=
  fun x ↦ mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (one_add_norm_pos x) s)

/-- `subexpWeight α β s` is a continuous positive weight for `0 ≤ β`. -/
lemma isWeight_subexpWeight {E : Type*} [SeminormedAddCommGroup E] {α β s : ℝ} (hβ : 0 ≤ β) :
    IsWeight (subexpWeight (E := E) α β s) := by
  refine ⟨?_, isPosWeight_subexpWeight α β s⟩
  have h1 : Continuous (fun x : E ↦ Real.exp (α * ‖x‖ ^ β)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_norm.rpow_const fun _ ↦
      Or.inr hβ))
  exact h1.mul (isWeight_polyWeight s).continuous

/-- `subexpWeight α β s` is submultiplicative for `0 ≤ α`, `0 ≤ β ≤ 1`, and `0 ≤ s`. -/
lemma isSubmultWeight_subexpWeight {E : Type*} [SeminormedAddCommGroup E] {α β s : ℝ}
    (hα : 0 ≤ α) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hs : 0 ≤ s) :
    IsSubmultWeight (subexpWeight (E := E) α β s) := fun x y ↦ by
  simp only [subexpWeight_apply]
  have hexp : Real.exp (α * ‖x + y‖ ^ β) ≤
      Real.exp (α * ‖x‖ ^ β) * Real.exp (α * ‖y‖ ^ β) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have h1 := Real.rpow_le_rpow (norm_nonneg _) (norm_add_le x y) hβ₀
    have h2 := Real.rpow_add_le_add_rpow (norm_nonneg x) (norm_nonneg y) hβ₀ hβ₁
    linarith [mul_le_mul_of_nonneg_left (h1.trans h2) hα]
  have hpoly := isSubmultWeight_polyWeight (E := E) hs x y
  simp only [polyWeight_apply] at hpoly
  calc Real.exp (α * ‖x + y‖ ^ β) * (1 + ‖x + y‖) ^ s
      ≤ (Real.exp (α * ‖x‖ ^ β) * Real.exp (α * ‖y‖ ^ β)) *
          ((1 + ‖x‖) ^ s * (1 + ‖y‖) ^ s) :=
        mul_le_mul hexp hpoly (Real.rpow_nonneg (one_add_norm_pos _).le s)
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = (Real.exp (α * ‖x‖ ^ β) * (1 + ‖x‖) ^ s) *
          (Real.exp (α * ‖y‖ ^ β) * (1 + ‖y‖) ^ s) := by ring

/-- `subexpWeight α β s` is symmetric. -/
lemma isSymmWeight_subexpWeight {E : Type*} [SeminormedAddCommGroup E] (α β s : ℝ) :
    IsSymmWeight (subexpWeight (E := E) α β s) :=
  fun x ↦ by simp only [subexpWeight_apply, norm_neg]

/-- `subexpWeight α β s` satisfies the GRS condition for `0 ≤ α` and `0 ≤ β < 1`. -/
lemma hasGRSCondition_subexpWeight {E : Type*} [SeminormedAddCommGroup E] {α β s : ℝ}
    (hα : 0 ≤ α) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    HasGRSCondition (subexpWeight (E := E) α β s) := by
  intro z
  change Tendsto (fun n : ℕ ↦ ((fun x : E ↦ Real.exp (α * ‖x‖ ^ β) * polyWeight s x) (n • z)) ^
    ((n : ℝ)⁻¹)) atTop (𝓝 1)
  refine HasGRSCondition.mul (u := fun x : E ↦ Real.exp (α * ‖x‖ ^ β)) (v := polyWeight s)
    (fun _ ↦ Real.exp_pos _) (isPosWeight_polyWeight s) ?_ (hasGRSCondition_polyWeight s) z
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (β - 1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hβ₁)).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, neg_sub] using h
  intro z'
  have hexp_lim :
      Tendsto (fun n : ℕ ↦ Real.exp (α * ‖z'‖ ^ β * (n : ℝ) ^ (β - 1))) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp
      (by simpa only [mul_zero] using hpow.const_mul (α * ‖z'‖ ^ β))
    rw [Real.exp_zero] at h
    exact h.congr (fun _ ↦ rfl)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n _
    exact Real.one_le_rpow
      (Real.one_le_exp (mul_nonneg hα (Real.rpow_nonneg (norm_nonneg _) β))) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [← Real.exp_mul]; apply Real.exp_le_exp.mpr
    have hnorm := Real.rpow_le_rpow (norm_nonneg _) (norm_nsmul_le (n := n) (a := z')) hβ₀
    rw [Real.mul_rpow hn_pos.le (norm_nonneg z')] at hnorm
    refine (show α * ‖n • z'‖ ^ β * (n : ℝ)⁻¹ ≤ α * ((n : ℝ) ^ β * ‖z'‖ ^ β) * (n : ℝ)⁻¹ by
      gcongr).trans_eq ?_
    rw [← Real.rpow_neg_one (n : ℝ), show α * ((n : ℝ) ^ β * ‖z'‖ ^ β) * (n : ℝ) ^ (-1 : ℝ) =
      α * ‖z'‖ ^ β * ((n : ℝ) ^ β * (n : ℝ) ^ (-1 : ℝ)) by ring,
      ← Real.rpow_add hn_pos, sub_eq_add_neg]

/-- `subexpWeight α β s` is balanced on `EuclideanSpace ℝ (Fin d)`. -/
lemma isBalancedWeight_subexpWeight {d : ℕ} {α β s : ℝ}
    (hα : 0 ≤ α) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hs : 0 ≤ s) :
    IsBalancedWeight (subexpWeight (E := EuclideanSpace ℝ (Fin d)) α β s) :=
  (isWeight_subexpWeight hβ₀).isBalancedWeight_of_isSubmultWeight
    (isSubmultWeight_subexpWeight hα hβ₀ hβ₁ hs)

/-- When `α = 0`, `subexpWeight 0 β s` reduces to `polyWeight s` and is admissible for any `β`
and `s ≥ 0`. -/
lemma isAdmissibleWeight_subexpWeight_zero_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (β : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    IsAdmissibleWeight (subexpWeight (E := E) 0 β s) := by
  have hcon : subexpWeight (E := E) 0 β s = polyWeight s := by
    ext x; simp [subexpWeight_apply, polyWeight_apply]
  rw [hcon]
  exact isAdmissibleWeight_polyWeight hs

/-- `subexpWeight α β s` is admissible whenever `0 ≤ α`, `0 < β < 1`, and `0 ≤ s`. -/
theorem isAdmissibleWeight_subexpWeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β s : ℝ} (hα : 0 ≤ α) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hs : 0 ≤ s) :
    IsAdmissibleWeight (subexpWeight (E := E) α β s) := by
  have hcon : (subexpWeight (E := E) α β s) =
      fun x ↦ Real.exp (α * (normSeminorm ℝ E x) ^ β) *
        Real.exp (s * Real.log (1 + normSeminorm ℝ E x)) := by
    ext x; simp only [subexpWeight_apply, coe_normSeminorm]
    rw [Real.rpow_def_of_pos (one_add_norm_pos x), mul_comm s]
  rw [hcon]
  refine isAdmissibleWeight_mul_of_same_seminorm (fun x hx ↦ norm_eq_zero.mp hx) continuous_norm
    ?_ ?_ ?_ ?_ (fun t ht ↦ mul_nonneg hα (Real.rpow_nonneg (Set.mem_Ici.mp ht) β))
    (by simp [hβ₀.ne']) (continuousOn_s_mul_log_one_add s) (concaveOn_s_mul_log_one_add hs)
    (fun t ht ↦ mul_nonneg hs (Real.log_nonneg (by linarith [Set.mem_Ici.mp ht]))) (by simp)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  · have hsub0 : (fun x : E ↦ Real.exp (α * (normSeminorm ℝ E x) ^ β)) =
        subexpWeight α β 0 := by
      ext x; simp [subexpWeight_apply]
    rw [hsub0]; exact hasGRSCondition_subexpWeight (E := E) hα hβ₀.le hβ₁
  · have hpoly : (fun x : E ↦ Real.exp (s * Real.log (1 + normSeminorm ℝ E x))) =
        polyWeight s := by
      ext x; simp only [polyWeight_apply, coe_normSeminorm]
      rw [Real.rpow_def_of_pos (one_add_norm_pos x), mul_comm]
    rw [hpoly]; exact hasGRSCondition_polyWeight s
  · exact continuousOn_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hβ₀.le).continuousOn
  · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h := mul_le_mul_of_nonneg_left
      ((Real.concaveOn_rpow hβ₀.le hβ₁.le).2 hx hy ha hb hab) hα
    simp only [smul_eq_mul] at h ⊢; linarith

section PolyProducts

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℝ}

/-- `u * polyWeight s` is a continuous positive weight when `u` is admissible. -/
lemma IsAdmissibleWeight.mul_polyWeight_isWeight (hu : IsAdmissibleWeight u) (s : ℝ) :
    IsWeight (fun x ↦ u x * polyWeight s x) := hu.isWeight.mul (isWeight_polyWeight s)

/-- `u * polyWeight s` is submultiplicative for `s ≥ 0` when `u` is admissible. -/
lemma IsAdmissibleWeight.mul_polyWeight_isSubmultWeight (hu : IsAdmissibleWeight u)
    {s : ℝ} (hs : 0 ≤ s) : IsSubmultWeight (fun x ↦ u x * polyWeight s x) :=
  hu.isSubmultWeight.mul hu.isPosWeight (isPosWeight_polyWeight s) (isSubmultWeight_polyWeight hs)

/-- `u * polyWeight s` is symmetric when `u` is admissible. -/
lemma IsAdmissibleWeight.mul_polyWeight_isSymmWeight (hu : IsAdmissibleWeight u) (s : ℝ) :
    IsSymmWeight (fun x ↦ u x * polyWeight s x) := hu.isSymmWeight.mul (isSymmWeight_polyWeight s)

/-- `u * polyWeight s` satisfies the GRS condition when `u` is admissible. -/
lemma IsAdmissibleWeight.mul_polyWeight_hasGRSCondition (hu : IsAdmissibleWeight u) (s : ℝ) :
    HasGRSCondition (fun x ↦ u x * polyWeight s x) :=
  hu.hasGRSCondition.mul hu.isPosWeight (isPosWeight_polyWeight s) (hasGRSCondition_polyWeight s)

/-- `u * polyWeight s` is balanced on `EuclideanSpace ℝ (Fin d)` for `s ≥ 0`. -/
lemma IsAdmissibleWeight.mul_polyWeight_isBalancedWeight {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsAdmissibleWeight w) {s : ℝ} (hs : 0 ≤ s) :
    IsBalancedWeight (fun x ↦ w x * polyWeight s x) :=
  hw.isBalancedWeight.mul hw.isPosWeight (isPosWeight_polyWeight s)
    (isBalancedWeight_polyWeight hs)

/-- `1 ≤ u x * polyWeight s x` for `s ≥ 0` when `u` is admissible. -/
lemma IsAdmissibleWeight.mul_polyWeight_one_le (hu : IsAdmissibleWeight u) {s : ℝ} (hs : 0 ≤ s)
    (x : E) : 1 ≤ u x * polyWeight s x :=
  one_le_of_isSubmultWeight_of_isSymmWeight (hu.isPosWeight.mul (isPosWeight_polyWeight s))
    (hu.mul_polyWeight_isSubmultWeight hs) (hu.mul_polyWeight_isSymmWeight s) x

/-- If `v` is admissible with respect to a seminorm `nrm`, then `x ↦ v x * (1 + nrm x) ^ s` is
admissible for every `s ≥ 0`. -/
theorem isAdmissibleWeight_mul_seminorm_polyWeight {v : E → ℝ} {nrm : Seminorm ℝ E} {ρ : ℝ → ℝ}
    (hnrm_sep : ∀ x, nrm x = 0 → x = 0) (hnrm_cont : Continuous nrm)
    (hv_grs : HasGRSCondition v)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0)) (hρ_conv : ConcaveOn ℝ (Set.Ici 0) ρ)
    (hρ_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ρ t) (hρ0 : ρ 0 = 0)
    (hv_form : ∀ x, v x = Real.exp (ρ (nrm x))) {s : ℝ} (hs : 0 ≤ s) :
    IsAdmissibleWeight (fun x ↦ v x * (1 + nrm x) ^ s) := by
  have hcon : (fun x : E ↦ v x * (1 + nrm x) ^ s) =
      fun x : E ↦ v x * Real.exp (s * Real.log (1 + nrm x)) := by
    ext x
    rw [Real.rpow_def_of_pos (by linarith [apply_nonneg nrm x]), mul_comm (Real.log _)]
  have hpoly_adm : IsAdmissibleWeight (fun x : E ↦ Real.exp (s * Real.log (1 + nrm x))) :=
    isAdmissibleWeight_of_tendsto_div_atTop nrm (fun t ↦ s * Real.log (1 + t))
      hnrm_sep hnrm_cont (continuousOn_s_mul_log_one_add s) (concaveOn_s_mul_log_one_add hs)
      (fun t ht ↦ mul_nonneg hs (Real.log_nonneg (by linarith [Set.mem_Ici.mp ht]))) (by simp)
      (by simpa only [mul_zero, mul_div_assoc] using tendsto_log_one_add_div_atTop.const_mul s)
  rw [hcon]
  exact isAdmissibleWeight_mul_of_same_seminorm hnrm_sep hnrm_cont hv_grs hpoly_adm.hasGRSCondition
    hρ_cont hρ_conv hρ_nn hρ0 (continuousOn_s_mul_log_one_add s) (concaveOn_s_mul_log_one_add hs)
    (fun t ht ↦ mul_nonneg hs (Real.log_nonneg (by linarith [Set.mem_Ici.mp ht]))) (by simp)
    hv_form (fun _ ↦ rfl)

/-- If `v` is admissible with respect to the ambient norm `normSeminorm ℝ F`, then
`v * polyWeight s` is admissible for every `s ≥ 0`. -/
theorem isAdmissibleWeight_mul_polyWeight_of_norm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v : F → ℝ} {ρ : ℝ → ℝ} (hv_grs : HasGRSCondition v)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0)) (hρ_conv : ConcaveOn ℝ (Set.Ici 0) ρ)
    (hρ_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ρ t) (hρ0 : ρ 0 = 0)
    (hv_form : ∀ x, v x = Real.exp (ρ ‖x‖)) {s : ℝ} (hs : 0 ≤ s) :
    IsAdmissibleWeight (fun x ↦ v x * polyWeight s x) := by
  have hcon : (fun x : F ↦ v x * polyWeight s x) =
      fun x : F ↦ v x * (1 + normSeminorm ℝ F x) ^ s := by
    ext x; simp [polyWeight_apply]
  rw [hcon]
  exact isAdmissibleWeight_mul_seminorm_polyWeight (fun x hx ↦ norm_eq_zero.mp hx) continuous_norm
    hv_grs hρ_cont hρ_conv hρ_nn hρ0 (fun x ↦ by rw [hv_form x, coe_normSeminorm]) hs

end PolyProducts

end StandardWeights

/-! ### Canonical Decreasing Approximation of Admissible Weights -/

section AdmissibleApprox

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical approximating sequence associated with `(nrm, ρ)`:
`admissibleApproxOf nrm ρ n x = Real.exp (ρ (nrm x + n) - ρ n)`. -/
@[expose] noncomputable def admissibleApproxOf
    (nrm : Seminorm ℝ E) (ρ : ℝ → ℝ) (n : ℕ) (x : E) : ℝ :=
  Real.exp (ρ (nrm x + n) - ρ n)

lemma admissibleApproxOf_def (nrm : Seminorm ℝ E) (ρ : ℝ → ℝ) (n : ℕ) (x : E) :
    admissibleApproxOf nrm ρ n x = Real.exp (ρ (nrm x + n) - ρ n) := rfl

@[simp, grind =]
lemma admissibleApproxOf_apply (nrm : Seminorm ℝ E) (ρ : ℝ → ℝ) (n : ℕ) (x : E) :
    admissibleApproxOf nrm ρ n x = Real.exp (ρ (nrm x + n) - ρ n) := rfl

/-- `admissibleApproxOf` evaluates to `1` at `0`. -/
lemma admissibleApproxOf_zero (nrm : Seminorm ℝ E) (ρ : ℝ → ℝ) (n : ℕ) :
    admissibleApproxOf nrm ρ n 0 = 1 := by simp

section ApproxOfProps

variable {nrm : Seminorm ℝ E} {ρ : ℝ → ℝ}

/-- Decreasing monotonicity of `admissibleApproxOf` in `n`. -/
lemma admissibleApproxOf_antitone (hρ_conv : ConcaveOn ℝ (Set.Ici 0) ρ) (n : ℕ) (x : E) :
    admissibleApproxOf nrm ρ (n + 1) x ≤ admissibleApproxOf nrm ρ n x := by
  simp only [admissibleApproxOf_apply, Real.exp_le_exp]
  have h := add_sub_le_of_concaveOn_Ici hρ_conv (Nat.cast_nonneg n)
    (show (n : ℝ) ≤ (n + 1 : ℕ) by exact_mod_cast Nat.le_succ n) (apply_nonneg nrm x)
  convert h using 2 <;> simp [add_comm]

/-- Pointwise domination `admissibleApproxOf nrm ρ n x ≤ Real.exp (ρ (nrm x))`. -/
lemma admissibleApproxOf_le (hρ_conv : ConcaveOn ℝ (Set.Ici 0) ρ) (hρ0 : ρ 0 = 0)
    (n : ℕ) (x : E) : admissibleApproxOf nrm ρ n x ≤ Real.exp (ρ (nrm x)) := by
  simp only [admissibleApproxOf_apply, Real.exp_le_exp]
  have h := add_sub_le_of_concaveOn_Ici hρ_conv le_rfl (Nat.cast_nonneg n) (apply_nonneg nrm x)
  rw [add_comm (n : ℝ), zero_add, hρ0, sub_zero] at h
  exact h

/-- Equivalence constant `exp (ρ n)` dominating `exp (ρ (nrm x))` by `admissibleApproxOf`. -/
lemma exists_le_mul_admissibleApproxOf (hρ_conv : ConcaveOn ℝ (Set.Ici 0) ρ)
    (hρ_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ρ t) (n : ℕ) :
    ∃ c > 0, ∀ x : E, Real.exp (ρ (nrm x)) ≤ c * admissibleApproxOf nrm ρ n x := by
  refine ⟨Real.exp (ρ n), Real.exp_pos _, fun x ↦ ?_⟩
  rw [admissibleApproxOf_apply, ← Real.exp_add]
  have hmono := monotoneOn_of_concaveOn_Ici_nonneg hρ_conv hρ_nn
  have hle := hmono (apply_nonneg nrm x) (add_nonneg (apply_nonneg nrm x) (Nat.cast_nonneg n))
    (le_add_of_nonneg_right (Nat.cast_nonneg n))
  exact Real.exp_le_exp.mpr (by linarith)

private lemma concaveOn_Ici_shift (hρ_conv : ConcaveOn ℝ (Set.Ici 0) ρ) (n : ℕ) :
    ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ ↦ ρ (t + n) - ρ n) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := hρ_conv.2 (add_nonneg hx (Nat.cast_nonneg n)) (add_nonneg hy (Nat.cast_nonneg n))
    ha hb hab
  rw [show a • (x + (n : ℝ)) + b • (y + (n : ℝ)) = (a • x + b • y) + n by
    simp only [smul_eq_mul]; linear_combination (n : ℝ) * hab] at h
  simp only [smul_eq_mul] at h ⊢
  linear_combination h - (ρ n) * hab

/-- Each canonical approximant `admissibleApproxOf nrm ρ n` is itself an admissible weight. -/
lemma isAdmissibleWeight_admissibleApproxOf
    (hnrm_sep : ∀ x, nrm x = 0 → x = 0) (hnrm_cont : Continuous nrm)
    (hρ_cont : ContinuousOn ρ (Set.Ici 0)) (hρ_conv : ConcaveOn ℝ (Set.Ici 0) ρ)
    (hρ_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ρ t) (hρ0 : ρ 0 = 0)
    (hgrs : HasGRSCondition (fun x ↦ Real.exp (ρ (nrm x)))) (n : ℕ) :
    IsAdmissibleWeight (admissibleApproxOf nrm ρ n) := by
  have hmono := monotoneOn_of_concaveOn_Ici_nonneg hρ_conv hρ_nn
  have hρn_nn : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ ρ (t + n) - ρ n := fun t ht ↦
    sub_nonneg.mpr (hmono (Nat.cast_nonneg n) (add_nonneg ht (Nat.cast_nonneg n))
      (le_add_of_nonneg_left ht))
  refine ⟨fun z ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hgrs z) ?_ ?_,
    nrm, fun t ↦ ρ (t + n) - ρ n, hnrm_sep, hnrm_cont, ?_,
    concaveOn_Ici_shift hρ_conv n, hρn_nn, by simp, fun _ ↦ rfl⟩
  · filter_upwards with m
    exact Real.one_le_rpow (Real.one_le_exp (hρn_nn _ (apply_nonneg nrm _))) (by positivity)
  · filter_upwards with m
    exact Real.rpow_le_rpow (Real.exp_pos _).le (admissibleApproxOf_le hρ_conv hρ0 n _)
      (by positivity)
  · exact (hρ_cont.comp (continuous_id.add continuous_const).continuousOn
      fun t ht ↦ add_nonneg ht (Nat.cast_nonneg n)).sub continuousOn_const

private lemma tendsto_concave_nat_div_atTop_nhds_zero [Nontrivial E]
    (hnrm_sep : ∀ x, nrm x = 0 → x = 0)
    (hgrs : HasGRSCondition (fun x ↦ Real.exp (ρ (nrm x)))) :
    Tendsto (fun n : ℕ ↦ ρ n / n) atTop (𝓝 0) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have hnrm_pos : 0 < nrm x₀ :=
    lt_of_le_of_ne (apply_nonneg nrm x₀) fun h ↦ hx₀ (hnrm_sep x₀ h.symm)
  let z : E := (nrm x₀)⁻¹ • x₀
  have hz : nrm z = 1 := by
    simp only [z, map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hnrm_pos]
    exact inv_mul_cancel₀ hnrm_pos.ne'
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp (hgrs z)
  rw [Real.log_one] at hlog
  refine hlog.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hnz : nrm (n • z) = n := by
    rw [← Nat.cast_smul_eq_nsmul ℝ n z, map_smul_eq_mul, hz, Real.norm_natCast, mul_one]
  simp only [Function.comp_apply, hnz]
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, Real.log_exp, div_eq_mul_inv]

/-- For `Nontrivial E`, `ρ (R + n) - ρ n → 0` as `n → ∞` for every `R ≥ 0`. -/
theorem tendsto_concave_add_sub_nat_atTop [Nontrivial E]
    (hnrm_sep : ∀ x, nrm x = 0 → x = 0)
    (hρ_conv : ConcaveOn ℝ (Set.Ici 0) ρ) (hρ_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ρ t) (hρ0 : ρ 0 = 0)
    (hgrs : HasGRSCondition (fun x ↦ Real.exp (ρ (nrm x)))) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ ↦ ρ (R + n) - ρ n) atTop (𝓝 0) := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · simp
  have hmono := monotoneOn_of_concaveOn_Ici_nonneg hρ_conv hρ_nn
  have hdiv : Tendsto (fun n : ℕ ↦ R * (ρ n / n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_concave_nat_div_atTop_nhds_zero hnrm_sep hgrs).const_mul R
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv ?_ ?_
  · filter_upwards with n
    exact sub_nonneg.mpr (hmono (Nat.cast_nonneg n) (add_nonneg hR (Nat.cast_nonneg n))
      (le_add_of_nonneg_left hR))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hRn : (n : ℝ) < R + n := lt_add_of_pos_left (n : ℝ) hR_pos
    have hslope : (ρ (R + n) - ρ n) / R ≤ ρ n / n := by
      have hs := hρ_conv.slope_anti_adjacent (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
        (Set.mem_Ici.mpr (by linarith)) hn_pos hRn
      simpa [hρ0] using hs
    rw [div_le_iff₀ hR_pos] at hslope
    rw [mul_div_assoc']
    exact hslope.trans_eq (by ring)

private lemma tendsto_admissibleApproxOf_uniformOn_bound [Nontrivial E]
    (hnrm_sep : ∀ x, nrm x = 0 → x = 0)
    (hρ_conv : ConcaveOn ℝ (Set.Ici 0) ρ) (hρ_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ρ t) (hρ0 : ρ 0 = 0)
    (hgrs : HasGRSCondition (fun x ↦ Real.exp (ρ (nrm x))))
    {S : Set E} {R : ℝ} (hR : 0 ≤ R) (hS : ∀ x ∈ S, nrm x ≤ R) :
    TendstoUniformlyOn (admissibleApproxOf nrm ρ) (fun _ ↦ 1) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hmono := monotoneOn_of_concaveOn_Ici_nonneg hρ_conv hρ_nn
  have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (ρ (R + n) - ρ n)) atTop (𝓝 1) := by
    rw [← Real.exp_zero]
    exact Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_concave_add_sub_nat_atTop hnrm_sep hρ_conv hρ_nn hρ0 hgrs hR)
  filter_upwards [hexp_lim.eventually (Metric.ball_mem_nhds 1 hε)] with n hn x hx
  have h1 : 1 ≤ admissibleApproxOf nrm ρ n x := by
    rw [admissibleApproxOf_apply]
    exact Real.one_le_exp (sub_nonneg.mpr (hmono (Nat.cast_nonneg n)
      (add_nonneg (apply_nonneg nrm x) (Nat.cast_nonneg n))
      (le_add_of_nonneg_left (apply_nonneg nrm x))))
  have h2 : admissibleApproxOf nrm ρ n x ≤ Real.exp (ρ (R + n) - ρ n) := by
    simp only [admissibleApproxOf_apply, Real.exp_le_exp]
    have hxR := hmono (add_nonneg (apply_nonneg nrm x) (Nat.cast_nonneg n))
      (add_nonneg hR (Nat.cast_nonneg n)) (by gcongr; exact hS x hx)
    linarith
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
  rw [Real.dist_eq] at hn
  have hR1 : 1 ≤ Real.exp (ρ (R + n) - ρ n) :=
    Real.one_le_exp (sub_nonneg.mpr (hmono (Nat.cast_nonneg n) (add_nonneg hR (Nat.cast_nonneg n))
      (le_add_of_nonneg_left hR)))
  rw [abs_of_nonneg (sub_nonneg.mpr hR1)] at hn
  linarith

/-- Uniform convergence `admissibleApproxOf nrm ρ n → 1` on any closed ball. -/
lemma tendsto_admissibleApproxOf_uniformOn_closedBall
    (hnrm_sep : ∀ x, nrm x = 0 → x = 0) (hnrm_cont : Continuous nrm)
    (hρ_conv : ConcaveOn ℝ (Set.Ici 0) ρ) (hρ_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ρ t) (hρ0 : ρ 0 = 0)
    (hgrs : HasGRSCondition (fun x ↦ Real.exp (ρ (nrm x)))) (x₀ : E) (r : ℝ) :
    TendstoUniformlyOn (admissibleApproxOf nrm ρ) (fun _ ↦ 1) atTop (Metric.closedBall x₀ r) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε hε ↦ Eventually.of_forall fun n x _ ↦ by
      rw [Subsingleton.elim x 0, admissibleApproxOf_zero, dist_self]; exact hε
  · obtain ⟨C, hC, hC_bound⟩ := Seminorm.bound_of_continuous_normedSpace nrm hnrm_cont
    set R : ℝ := nrm x₀ + C * max r 0
    have hR : 0 ≤ R := add_nonneg (apply_nonneg nrm x₀) (mul_nonneg hC.le (le_max_right r 0))
    refine tendsto_admissibleApproxOf_uniformOn_bound hnrm_sep hρ_conv hρ_nn hρ0 hgrs hR
      fun x hx ↦ ?_
    have hdist : ‖x - x₀‖ ≤ max r 0 := by
      rw [← dist_eq_norm]; exact (Metric.mem_closedBall.mp hx).trans (le_max_left r 0)
    calc nrm x = nrm (x₀ + (x - x₀)) := by rw [add_sub_cancel]
      _ ≤ nrm x₀ + nrm (x - x₀) := map_add_le_add nrm x₀ (x - x₀)
      _ ≤ nrm x₀ + C * ‖x - x₀‖ := add_le_add_right (hC_bound (x - x₀)) _
      _ ≤ nrm x₀ + C * max r 0 := add_le_add_right (mul_le_mul_of_nonneg_left hdist hC.le) _

/-- Uniform convergence `admissibleApproxOf nrm ρ n → 1` on any compact subset. -/
lemma tendsto_admissibleApproxOf_uniformOn_isCompact
    (hnrm_sep : ∀ x, nrm x = 0 → x = 0) (hnrm_cont : Continuous nrm)
    (hρ_conv : ConcaveOn ℝ (Set.Ici 0) ρ) (hρ_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ρ t) (hρ0 : ρ 0 = 0)
    (hgrs : HasGRSCondition (fun x ↦ Real.exp (ρ (nrm x)))) {K : Set E} (hK : IsCompact K) :
    TendstoUniformlyOn (admissibleApproxOf nrm ρ) (fun _ ↦ 1) atTop K := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε hε ↦ Eventually.of_forall fun n x _ ↦ by
      rw [Subsingleton.elim x 0, admissibleApproxOf_zero, dist_self]; exact hε
  · obtain ⟨R, hR⟩ := hK.bddAbove_image hnrm_cont.continuousOn
    exact tendsto_admissibleApproxOf_uniformOn_bound hnrm_sep hρ_conv hρ_nn hρ0 hgrs
      (le_max_right R 0) fun x hx ↦ (hR ⟨x, hx, rfl⟩).trans (le_max_left R 0)

/-- Uniform tail ratio bound for `admissibleApproxOf`: for every `ε > 0`, eventually
`admissibleApproxOf nrm ρ n x - 1 ≤ ε * Real.exp (ρ (nrm x))` uniformly for all `x : E`. -/
theorem exists_admissibleApproxOf_sub_one_le_mul
    (hnrm_sep : ∀ x, nrm x = 0 → x = 0)
    (hρ_conv : ConcaveOn ℝ (Set.Ici 0) ρ) (hρ_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ρ t) (hρ0 : ρ 0 = 0)
    (hgrs : HasGRSCondition (fun x ↦ Real.exp (ρ (nrm x)))) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x : E,
      admissibleApproxOf nrm ρ n x - 1 ≤ ε * Real.exp (ρ (nrm x)) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · exact ⟨0, fun n _ x ↦ by
      rw [Subsingleton.elim x 0, admissibleApproxOf_zero, sub_self]
      exact mul_nonneg hε.le (Real.exp_pos _).le⟩
  have hmono := monotoneOn_of_concaveOn_Ici_nonneg hρ_conv hρ_nn
  by_cases hbdd : BddAbove (ρ '' Set.Ici 0)
  · set L : ℝ := sSup (ρ '' Set.Ici 0)
    have hL_ge : ∀ t ≥ 0, ρ t ≤ L := fun t ht ↦ le_csSup hbdd ⟨t, ht, rfl⟩
    have htend : Tendsto (fun n : ℕ ↦ ρ n) atTop (𝓝 L) := by
      rw [tendsto_order]
      refine ⟨fun a ha ↦ ?_, fun b hb ↦ Eventually.of_forall fun n ↦
        (hL_ge n (Nat.cast_nonneg n)).trans_lt hb⟩
      obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ := (lt_csSup_iff hbdd ⟨ρ 0, 0, le_rfl, rfl⟩).1 ha
      obtain ⟨N, hN⟩ := exists_nat_ge t
      filter_upwards [eventually_ge_atTop N] with n hn
      exact hlt.trans_le (hmono ht (Nat.cast_nonneg n) (hN.trans (by exact_mod_cast hn)))
    have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (L - ρ n)) atTop (𝓝 1) := by
      rw [← Real.exp_zero]
      exact Real.continuous_exp.continuousAt.tendsto.comp
        (by simpa only [sub_self] using (tendsto_const_nhds (x := L)).sub htend)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hexp_lim.eventually (Metric.ball_mem_nhds 1 hε))
    refine ⟨N, fun n hn x ↦ ?_⟩
    have h1 : admissibleApproxOf nrm ρ n x ≤ Real.exp (L - ρ n) := by
      rw [admissibleApproxOf_apply]
      exact Real.exp_le_exp.mpr
        (by linarith [hL_ge (nrm x + n) (add_nonneg (apply_nonneg nrm x) (Nat.cast_nonneg n))])
    have hbn := hN n hn
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
      (Real.one_le_exp (sub_nonneg.mpr (hL_ge n (Nat.cast_nonneg n)))))] at hbn
    have hexp_ge : 1 ≤ Real.exp (ρ (nrm x)) := Real.one_le_exp (hρ_nn _ (apply_nonneg nrm x))
    calc admissibleApproxOf nrm ρ n x - 1 ≤ Real.exp (L - ρ n) - 1 := by linarith
      _ ≤ ε := hbn.le
      _ ≤ ε * Real.exp (ρ (nrm x)) := le_mul_of_one_le_right hε.le hexp_ge
  · have hρ_top : Tendsto ρ atTop atTop := by
      rw [tendsto_atTop_atTop]; intro M
      rw [not_bddAbove_iff] at hbdd
      obtain ⟨_, ⟨R, hR, rfl⟩, hMR⟩ := hbdd M
      exact ⟨R, fun t ht ↦ (hMR.trans_le (hmono hR (hR.trans ht) ht)).le⟩
    obtain ⟨R₀, hR₀⟩ := tendsto_atTop_atTop.mp hρ_top (Real.log (2 / ε))
    set R : ℝ := max R₀ 0
    have hR : 0 ≤ R := le_max_right R₀ 0
    have hexp_negR : Real.exp (-ρ R) ≤ ε / 2 := by
      calc Real.exp (-ρ R) ≤ Real.exp (-Real.log (2 / ε)) :=
            Real.exp_le_exp.mpr (neg_le_neg (hR₀ R (le_max_left R₀ 0)))
        _ = (Real.exp (Real.log (2 / ε)))⁻¹ := Real.exp_neg _
        _ = ε / 2 := by rw [Real.exp_log (by positivity), inv_div]
    have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (ρ (R + n) - ρ n)) atTop (𝓝 1) := by
      rw [← Real.exp_zero]
      exact Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_concave_add_sub_nat_atTop hnrm_sep hρ_conv hρ_nn hρ0 hgrs hR)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((hexp_lim.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).and
        (hexp_lim.eventually (Metric.ball_mem_nhds 1 hε)))
    refine ⟨N, fun n hn x ↦ ?_⟩
    obtain ⟨h_lt2, h_ball⟩ := hN n hn
    by_cases hle : nrm x ≤ R
    · have hmono_x : admissibleApproxOf nrm ρ n x ≤ Real.exp (ρ (R + n) - ρ n) := by
        simp only [admissibleApproxOf_apply, Real.exp_le_exp]
        linarith [hmono (add_nonneg (apply_nonneg nrm x) (Nat.cast_nonneg n))
          (add_nonneg hR (Nat.cast_nonneg n)) (by gcongr)]
      have hR1 : 1 ≤ Real.exp (ρ (R + n) - ρ n) := Real.one_le_exp (sub_nonneg.mpr
        (hmono (Nat.cast_nonneg n) (add_nonneg hR (Nat.cast_nonneg n)) (le_add_of_nonneg_left hR)))
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hR1)] at h_ball
      have hexp_ge : 1 ≤ Real.exp (ρ (nrm x)) := Real.one_le_exp (hρ_nn _ (apply_nonneg nrm x))
      linarith [le_mul_of_one_le_right hε.le hexp_ge]
    · push Not at hle
      have hshift := add_sub_le_of_concaveOn_Ici hρ_conv hR hle.le (Nat.cast_nonneg n)
      have hexp_le : admissibleApproxOf nrm ρ n x ≤
          Real.exp (ρ (R + n) - ρ n) * Real.exp (-ρ R) * Real.exp (ρ (nrm x)) := by
        rw [admissibleApproxOf_apply, ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have hprod : Real.exp (ρ (R + n) - ρ n) * Real.exp (-ρ R) ≤ ε :=
        (mul_le_mul h_lt2.le hexp_negR (Real.exp_pos _).le (by norm_num)).trans_eq (by ring)
      exact (sub_le_self _ zero_le_one).trans
        (hexp_le.trans (mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le))

end ApproxOfProps

section WitnessApprox

/-- Chosen separating continuous seminorm witnessing `IsAdmissibleWeight ν`. -/
noncomputable def IsAdmissibleWeight.seminorm {ν : E → ℝ} (hν : IsAdmissibleWeight ν) :
    Seminorm ℝ E := Classical.choose hν.2

/-- Chosen concave exponent function `ρ : [0, ∞) → [0, ∞)` witnessing `IsAdmissibleWeight ν`. -/
noncomputable def IsAdmissibleWeight.exponent {ν : E → ℝ} (hν : IsAdmissibleWeight ν) : ℝ → ℝ :=
  Classical.choose (Classical.choose_spec hν.2)

lemma IsAdmissibleWeight.exponent_spec {ν : E → ℝ} (hν : IsAdmissibleWeight ν) :
    (∀ x, hν.seminorm x = 0 → x = 0) ∧ Continuous hν.seminorm ∧
    ContinuousOn hν.exponent (Set.Ici 0) ∧ ConcaveOn ℝ (Set.Ici 0) hν.exponent ∧
    (∀ t ∈ Set.Ici 0, 0 ≤ hν.exponent t) ∧ hν.exponent 0 = 0 ∧
    ∀ x, ν x = Real.exp (hν.exponent (hν.seminorm x)) :=
  Classical.choose_spec (Classical.choose_spec hν.2)

private lemma IsAdmissibleWeight.hasGRSCondition_witness {ν : E → ℝ} (hν : IsAdmissibleWeight ν) :
    HasGRSCondition (fun x ↦ Real.exp (hν.exponent (hν.seminorm x))) := by
  simpa only [← hν.exponent_spec.2.2.2.2.2.2] using hν.hasGRSCondition

/-- Canonical decreasing approximating sequence `ν_n(x) = exp (ρ (nrm x + n) - ρ n)` associated
with an admissible weight `ν`. -/
@[expose] noncomputable def IsAdmissibleWeight.approx {ν : E → ℝ} (hν : IsAdmissibleWeight ν)
    (n : ℕ) (x : E) : ℝ :=
  admissibleApproxOf hν.seminorm hν.exponent n x

lemma IsAdmissibleWeight.approx_def {ν : E → ℝ} (hν : IsAdmissibleWeight ν) (n : ℕ) (x : E) :
    hν.approx n x = admissibleApproxOf hν.seminorm hν.exponent n x := rfl

@[simp]
lemma IsAdmissibleWeight.approx_zero {ν : E → ℝ} (hν : IsAdmissibleWeight ν) (n : ℕ) :
    hν.approx n 0 = 1 := admissibleApproxOf_zero hν.seminorm hν.exponent n

/-- Decreasing monotonicity `hν.approx (n + 1) x ≤ hν.approx n x`. -/
theorem IsAdmissibleWeight.approx_antitone {ν : E → ℝ} (hν : IsAdmissibleWeight ν)
    (n : ℕ) (x : E) : hν.approx (n + 1) x ≤ hν.approx n x :=
  admissibleApproxOf_antitone hν.exponent_spec.2.2.2.1 n x

/-- Pointwise domination `hν.approx n x ≤ ν x`. -/
theorem IsAdmissibleWeight.approx_le {ν : E → ℝ} (hν : IsAdmissibleWeight ν) (n : ℕ) (x : E) :
    hν.approx n x ≤ ν x := by
  rw [hν.approx_def, hν.exponent_spec.2.2.2.2.2.2 x]
  exact admissibleApproxOf_le hν.exponent_spec.2.2.2.1 hν.exponent_spec.2.2.2.2.2.1 n x

/-- Equivalence bound `∃ c > 0, ∀ x, ν x ≤ c * hν.approx n x`. -/
theorem IsAdmissibleWeight.exists_le_mul_approx {ν : E → ℝ} (hν : IsAdmissibleWeight ν) (n : ℕ) :
    ∃ c > 0, ∀ x, ν x ≤ c * hν.approx n x := by
  simpa only [hν.approx_def, hν.exponent_spec.2.2.2.2.2.2] using
    exists_le_mul_admissibleApproxOf (nrm := hν.seminorm) hν.exponent_spec.2.2.2.1
      hν.exponent_spec.2.2.2.2.1 n

/-- Each approximating weight `hν.approx n` is admissible. -/
theorem IsAdmissibleWeight.isAdmissibleWeight_approx {ν : E → ℝ} (hν : IsAdmissibleWeight ν)
    (n : ℕ) : IsAdmissibleWeight (hν.approx n) :=
  have h := hν.exponent_spec
  isAdmissibleWeight_admissibleApproxOf h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 hν.hasGRSCondition_witness n

/-- Uniform convergence `hν.approx n → 1` on any closed ball `Metric.closedBall x₀ r`. -/
theorem IsAdmissibleWeight.tendsto_approx_uniformOn_closedBall {ν : E → ℝ}
    (hν : IsAdmissibleWeight ν) (x₀ : E) (r : ℝ) :
    TendstoUniformlyOn hν.approx (fun _ ↦ 1) atTop (Metric.closedBall x₀ r) :=
  have h := hν.exponent_spec
  tendsto_admissibleApproxOf_uniformOn_closedBall h.1 h.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 hν.hasGRSCondition_witness x₀ r

/-- Uniform convergence `hν.approx n → 1` on any compact subset `K ⊆ E`. -/
theorem IsAdmissibleWeight.tendsto_approx_uniformOn_isCompact {ν : E → ℝ}
    (hν : IsAdmissibleWeight ν) {K : Set E} (hK : IsCompact K) :
    TendstoUniformlyOn hν.approx (fun _ ↦ 1) atTop K :=
  have h := hν.exponent_spec
  tendsto_admissibleApproxOf_uniformOn_isCompact h.1 h.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 hν.hasGRSCondition_witness hK

/-- Uniform tail ratio bound for `hν.approx`: for every `ε > 0`, eventually
`hν.approx n x - 1 ≤ ε * ν x` uniformly for all `x : E`. -/
theorem IsAdmissibleWeight.exists_approx_sub_one_le_mul {ν : E → ℝ} (hν : IsAdmissibleWeight ν)
    {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ x : E, hν.approx n x - 1 ≤ ε * ν x := by
  have h := hν.exponent_spec
  simpa only [hν.approx_def, ← h.2.2.2.2.2.2] using
    exists_admissibleApproxOf_sub_one_le_mul h.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
      hν.hasGRSCondition_witness hε

/-- Existential formulation of the canonical admissible approximating sequence matching
Gröchenig–Leinert's approximating weights lemma. -/
theorem exists_admissibleApprox_seq {ν : E → ℝ} (hν : IsAdmissibleWeight ν) :
    ∃ νseq : ℕ → E → ℝ,
      (∀ n, IsAdmissibleWeight (νseq n)) ∧
      (∀ n x, νseq (n + 1) x ≤ νseq n x ∧ νseq n x ≤ ν x) ∧
      (∀ n, ∃ c > 0, ∀ x, ν x ≤ c * νseq n x) ∧
      (∀ K : Set E, IsCompact K → TendstoUniformlyOn νseq (fun _ ↦ 1) atTop K) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : E, νseq n x - 1 ≤ ε * ν x) :=
  ⟨hν.approx, hν.isAdmissibleWeight_approx,
    fun n x ↦ ⟨hν.approx_antitone n x, hν.approx_le n x⟩,
    hν.exists_le_mul_approx, fun _ hK ↦ hν.tendsto_approx_uniformOn_isCompact hK,
    fun _ hε ↦ hν.exists_approx_sub_one_le_mul hε⟩

end WitnessApprox

end AdmissibleApprox

/-! ### Concrete Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Positive witness: `polyWeight 2` on `EuclideanSpace ℝ (Fin 2)` is admissible and unbounded. -/
theorem isAdmissibleWeight_polyWeight_finTwo :
    IsAdmissibleWeight (polyWeight (E := EuclideanSpace ℝ (Fin 2)) 2) ∧
      ¬ BddAbove (Set.range (polyWeight (E := EuclideanSpace ℝ (Fin 2)) 2)) := by
  refine ⟨isAdmissibleWeight_polyWeight (by norm_num), ?_⟩
  rw [not_bddAbove_iff]; intro M
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (max M 0)
  have hnorm : ‖v‖ = max M 0 := by simp [v, PiLp.norm_single]
  refine ⟨polyWeight 2 v, ⟨v, rfl⟩, ?_⟩
  simp only [polyWeight_apply, hnorm]
  have hpow : (1 + max M 0) ^ (2 : ℝ) = (1 + max M 0) ^ (2 : ℕ) := by norm_cast
  rw [hpow]; nlinarith [le_max_right M 0, le_max_left M 0]

/-- Positive witness: `subexpWeight 1 (1 / 2) 1` on `EuclideanSpace ℝ (Fin 2)` is admissible and
unbounded. -/
theorem isAdmissibleWeight_subexpWeight_finTwo :
    IsAdmissibleWeight (subexpWeight (E := EuclideanSpace ℝ (Fin 2)) 1 (1 / 2) 1) ∧
      ¬ BddAbove (Set.range (subexpWeight (E := EuclideanSpace ℝ (Fin 2)) 1 (1 / 2) 1)) := by
  refine ⟨isAdmissibleWeight_subexpWeight (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ?_⟩
  rw [not_bddAbove_iff]; intro M
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (max M 0)
  have hnorm : ‖v‖ = max M 0 := by simp [v, PiLp.norm_single]
  refine ⟨subexpWeight 1 (1 / 2) 1 v, ⟨v, rfl⟩, ?_⟩
  simp only [subexpWeight_apply, hnorm, Real.rpow_one]
  have hexp : 1 ≤ Real.exp (1 * (max M 0) ^ (1 / 2 : ℝ)) :=
    Real.one_le_exp (mul_nonneg zero_le_one (Real.rpow_nonneg (le_max_right M 0) _))
  have h1 : 1 + max M 0 ≤ Real.exp (1 * (max M 0) ^ (1 / 2 : ℝ)) * (1 + max M 0) :=
    le_mul_of_one_le_left (by linarith [le_max_right M 0]) hexp
  linarith [le_max_left M 0]

/-- Sharpness counterexample: `x ↦ Real.exp ‖x‖` on `EuclideanSpace ℝ (Fin 2)` is a continuous
positive weight. -/
theorem isWeight_exp_norm_finTwo : IsWeight (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp ‖x‖) :=
  ⟨Real.continuous_exp.comp continuous_norm, fun _ ↦ Real.exp_pos _⟩

/-- `x ↦ Real.exp ‖x‖` on `EuclideanSpace ℝ (Fin 2)` is submultiplicative. -/
theorem isSubmultWeight_exp_norm_finTwo :
    IsSubmultWeight (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp ‖x‖) := fun x y ↦ by
  rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (norm_add_le x y)

/-- `x ↦ Real.exp ‖x‖` on `EuclideanSpace ℝ (Fin 2)` is symmetric. -/
theorem isSymmWeight_exp_norm_finTwo :
    IsSymmWeight (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp ‖x‖) := fun x ↦ by
  simp only [norm_neg]

/-- `x ↦ Real.exp ‖x‖` on `EuclideanSpace ℝ (Fin 2)` is balanced. -/
theorem isBalancedWeight_exp_norm_finTwo :
    IsBalancedWeight (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp ‖x‖) :=
  isWeight_exp_norm_finTwo.isBalancedWeight_of_isSubmultWeight isSubmultWeight_exp_norm_finTwo

/-- Sharpness counterexample: `x ↦ Real.exp ‖x‖` on `EuclideanSpace ℝ (Fin 2)` fails GRS. -/
theorem not_hasGRSCondition_exp_norm_finTwo :
    ¬ HasGRSCondition (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp ‖x‖) := by
  intro hgrs
  let z : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hz : ‖z‖ = 1 := by simp [z, PiLp.norm_single]
  have hev : (fun n : ℕ ↦ (Real.exp ‖n • z‖) ^ ((n : ℝ)⁻¹)) =ᶠ[atTop]
      fun _ : ℕ ↦ Real.exp 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Nat.cast_smul_eq_nsmul ℝ n z, norm_smul, hz, Real.norm_natCast, mul_one,
      ← Real.exp_mul, mul_inv_cancel₀ hn0]
  have heq : Real.exp 1 = 1 := tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) (hgrs z)
  linarith [Real.add_one_lt_exp (one_ne_zero)]

/-- Sharpness counterexample: `x ↦ Real.exp ‖x‖` on `EuclideanSpace ℝ (Fin 2)` is not admissible. -/
theorem not_isAdmissibleWeight_exp_norm_finTwo :
    ¬ IsAdmissibleWeight (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp ‖x‖) :=
  fun hadm ↦ not_hasGRSCondition_exp_norm_finTwo hadm.hasGRSCondition

end Witnesses

end

end PaperLib.WeightSpace
