module

public import PaperLib.Analysis.Fourier.WienerNorm
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.Analysis.BanachUniversality.Hoeffding
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Circle Arc Partitions, Trigonometric Wrappers, Angle Bohr Sets, and Weighted Hoeffding

This module develops arc-partition wrappers and quantitative Bohr-set tools for discrete Fourier
analysis on finite additive abelian groups:

1. **Circle unit angle and arc partitions (`Circle.unitAngle`, `Circle.ArcPartition`)**:
   normalized angle `unitAngle z = Complex.arg z / (2 * π)` on `(-1/2, 1/2]`, nearest-integer
   angle bounds for circle differences, and finite partitions of `Circle` into `r = ⌈τ⁻¹⌉₊`
   disjoint half-open arcs (`r - 1` arcs of length `τ` and a final arc of length in `(0, τ]`),
   closed under circle rotation (`Circle.ArcPartition.rotate`) with explicit arc midpoints and
   chordal diameter bounds.
2. **Inhomogeneous arc Bohr cells and `(τ, d)`-wrappers (`AddChar.arcBohrCell`,
   `AddChar.IsArcWrapper`)**: finite-group cells associated to `d` characters and arc partitions,
   pairwise disjointness, full-group covering, translation invariance (`AddChar.IsArcWrapper.vadd`),
   and canonical disjoint decomposition into at most `⌈τ⁻¹⌉₊ ^ d` cells.
3. **Angle Bohr sets and Tao–Vu lower bound (`AddChar.angleBohrFinset`)**: nearest-integer angle
   Bohr sets `{x ∈ G | ∀ γ ∈ Γ, Real.distInt (Circle.unitAngle (γ.toCircle x)) ≤ σ}`,
   character-sum approximation, and the density lower bound `σ ^ #Γ * |G| ≤ |B(Γ, σ)|`.
4. **Weighted Hoeffding concentration and wrapper approximation
   (`AddChar.exists_weighted_hoeffding_fourier_approx`, `AddChar.exists_arcWrapper_approx`)**:
   product-measure exponential tail concentration under finite probability weights and approximation
   of level sets of functions on `G` by `(τ, d)`-wrappers outside an exponentially small
   exceptional set, together with concrete witnesses on `ZMod 4` and `ZMod 5`.

## Main declarations

* `Circle.unitAngle`, `Circle.norm_exp_two_pi_mul_sub_le`,
  `Circle.norm_sub_one_le_two_pi_mul_distInt`: normalized circle angle and chordal bounds.
* `Circle.ArcPartition`, `Circle.ArcPartition.ofMesh`, `Circle.ArcPartition.rotate`,
  `Circle.ArcPartition.arc`, `Circle.ArcPartition.midpoint`, `Circle.ArcPartition.r_eq_ceil`:
  circle partitions into `⌈τ⁻¹⌉₊` arcs of length at most `τ`.
* `AddChar.toCircle`, `AddChar.arcBohrCell`, `AddChar.IsArcWrapper`,
  `AddChar.IsArcWrapper.vadd`, `AddChar.IsArcWrapper.exists_disjoint_decomposition`:
  inhomogeneous Bohr cells and translation-invariant `(τ, d)`-wrappers.
* `AddChar.angleBohrFinset`, `AddChar.norm_sum_angleBohrFinset_sub_card_le`,
  `AddChar.card_angleBohrFinset_ge`: angle Bohr sets and the Tao–Vu cardinality lower bound.
* `AddChar.exists_weighted_hoeffding_fourier_approx`, `AddChar.exists_arcWrapper_approx`:
  weighted Hoeffding concentration and wrapper level-set approximation.
* `AddChar.exists_mem_and_notMem_angleBohrFinset_zmod_four`,
  `AddChar.isArcWrapper_zmod_four_witness`, `AddChar.exists_arcWrapper_approx_zmod_five_witness`:
  concrete non-vacuity and sharpness witnesses on `ZMod 4` and `ZMod 5`.

## References

* Sam Chow, Zi Li Lim, Akshat Mudgal, *Generalised Fermat equations in dense variables over
  finite fields and rings*, arXiv:2601.00135 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators Pointwise

private lemma coe_circleExp_two_pi_mul (x : ℝ) :
    (Circle.exp (2 * Real.pi * x) : ℂ) = CircleMethod.stdExp x := by
  rw [Circle.coe_exp, CircleMethod.stdExp_def]; push_cast; ring_nf

private lemma sum_fin_succ_sub {r : ℕ} (f : Fin (r + 1) → ℝ) :
    ∑ j : Fin r, (f j.succ - f j.castSucc) = f (Fin.last r) - f 0 := by
  induction r with
  | zero => simp [Fin.last_zero]
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]; simp_rw [← Fin.castSucc_succ]
    have h := ih (fun k : Fin (r + 1) ↦ f k.castSucc)
    change ∑ j : Fin r, (f j.succ.castSucc - f j.castSucc.castSucc) =
        f (Fin.last r).castSucc - f 0 at h
    rw [h, Fin.succ_last]; ring

namespace Circle

/-! ### Normalized Unit Angle on `Circle` -/

/-- Normalized angle `z.val.arg / (2 * π) ∈ (-1 / 2, 1 / 2]` on the unit circle. -/
noncomputable def unitAngle (z : Circle) : ℝ :=
  Complex.arg (z : ℂ) / (2 * Real.pi)

/-- Definitional unfolding of `Circle.unitAngle`. -/
theorem unitAngle_def (z : Circle) : unitAngle z = Complex.arg (z : ℂ) / (2 * Real.pi) := by rfl

/-- The normalized angle of `1 : Circle` is `0`. -/
@[simp, grind =]
theorem unitAngle_one : unitAngle 1 = 0 := by simp [unitAngle]

/-- Strict lower bound `-1 / 2 < Circle.unitAngle z`. -/
theorem neg_half_lt_unitAngle (z : Circle) : -(1 / 2 : ℝ) < unitAngle z := by
  rw [unitAngle_def, lt_div_iff₀ Real.two_pi_pos]; linarith [Complex.neg_pi_lt_arg (z : ℂ)]

/-- Upper bound `Circle.unitAngle z ≤ 1 / 2`. -/
theorem unitAngle_le_half (z : Circle) : unitAngle z ≤ 1 / 2 := by
  rw [unitAngle_def, div_le_iff₀ Real.two_pi_pos]; linarith [Complex.arg_le_pi (z : ℂ)]

/-- Bound `|Circle.unitAngle z| ≤ 1 / 2`. -/
theorem abs_unitAngle_le_half (z : Circle) : |unitAngle z| ≤ 1 / 2 :=
  abs_le.mpr ⟨(neg_half_lt_unitAngle z).le, unitAngle_le_half z⟩

/-- Exponentiating `2 * π * unitAngle z` recovers `z`. -/
@[simp, grind =]
theorem exp_two_pi_mul_unitAngle (z : Circle) : Circle.exp (2 * Real.pi * unitAngle z) = z := by
  rw [unitAngle_def, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]

/-- Left inverse on `(-1 / 2, 1 / 2]` for `Circle.unitAngle` and `Circle.exp (2 * π * ·)`. -/
theorem unitAngle_exp_two_pi_mul {θ : ℝ} (hlo : -(1 / 2 : ℝ) < θ) (hhi : θ ≤ 1 / 2) :
    unitAngle (Circle.exp (2 * Real.pi * θ)) = θ := by
  rw [unitAngle_def, Circle.arg_exp]
  · field_simp [Real.pi_ne_zero]
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

/-- Nearest-integer distance modulo `1` ignores `Circle.unitAngle ∘ Circle.exp (2 * π * ·)`. -/
theorem distInt_unitAngle_exp_sub (θ α : ℝ) :
    Real.distInt (unitAngle (Circle.exp (2 * Real.pi * θ)) - α) = Real.distInt (θ - α) := by
  have hexp : Circle.exp (2 * Real.pi * unitAngle (Circle.exp (2 * Real.pi * θ))) =
      Circle.exp (2 * Real.pi * θ) := by simp
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hexp
  have hm' : unitAngle (Circle.exp (2 * Real.pi * θ)) = θ + (m : ℝ) := by
    have h2pi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
    have hdiv := congrArg (fun x : ℝ ↦ x / (2 * Real.pi)) hm
    rwa [mul_div_cancel_left₀ _ h2pi, add_div, mul_div_cancel_left₀ _ h2pi,
      mul_div_cancel_right₀ _ h2pi] at hdiv
  rw [hm', show θ + (m : ℝ) - α = (θ - α) + m by ring, Real.distInt_add_intCast]

/-- Nearest-integer additivity of `Circle.unitAngle` under multiplication on `Circle`. -/
theorem distInt_unitAngle_mul (z w : Circle) :
    Real.distInt (unitAngle (z * w)) = Real.distInt (unitAngle z + unitAngle w) := by
  have hzw : z * w = Circle.exp (2 * Real.pi * (unitAngle z + unitAngle w)) := by
    rw [mul_add, Circle.exp_add, exp_two_pi_mul_unitAngle, exp_two_pi_mul_unitAngle]
  rw [hzw]; simpa using distInt_unitAngle_exp_sub (unitAngle z + unitAngle w) 0

/-- Nearest-integer subtraction compatibility of `Circle.unitAngle` on `Circle`. -/
theorem distInt_unitAngle_div (z w : Circle) :
    Real.distInt (unitAngle (z / w)) = Real.distInt (unitAngle z - unitAngle w) := by
  have hzw : z / w = Circle.exp (2 * Real.pi * (unitAngle z - unitAngle w)) := by
    rw [mul_sub, Circle.exp_sub, exp_two_pi_mul_unitAngle, exp_two_pi_mul_unitAngle]
  rw [hzw]; simpa using distInt_unitAngle_exp_sub (unitAngle z - unitAngle w) 0

/-- Nearest-integer evenness of `Circle.unitAngle` under inversion on `Circle`. -/
theorem distInt_unitAngle_inv (z : Circle) :
    Real.distInt (unitAngle z⁻¹) = Real.distInt (unitAngle z) := by
  simpa using distInt_unitAngle_div 1 z

/-- Chordal Lipschitz estimate in terms of `Real.distInt`. -/
theorem norm_exp_two_pi_mul_sub_le (t₁ t₂ : ℝ) :
    ‖(Circle.exp (2 * Real.pi * t₁) : ℂ) - Circle.exp (2 * Real.pi * t₂)‖ ≤
      2 * Real.pi * Real.distInt (t₁ - t₂) := by
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (t₁ - t₂)
  rw [coe_circleExp_two_pi_mul, coe_circleExp_two_pi_mul, ← CircleMethod.stdExp_sub_intCast t₁ m]
  calc ‖CircleMethod.stdExp (t₁ - m) - CircleMethod.stdExp t₂‖
    _ ≤ 2 * Real.pi * |(t₁ - m) - t₂| := CircleMethod.norm_stdExp_sub_stdExp_le _ _
    _ = 2 * Real.pi * Real.distInt (t₁ - t₂) := by
        rw [hm, show (t₁ - (m : ℝ)) - t₂ = t₁ - t₂ - m by ring]

/-- Chordal bound `‖(z : ℂ) - 1‖ ≤ 2 * π * Real.distInt (Circle.unitAngle z)`. -/
theorem norm_sub_one_le_two_pi_mul_distInt (z : Circle) :
    ‖(z : ℂ) - 1‖ ≤ 2 * Real.pi * Real.distInt (unitAngle z) := by
  simpa using norm_exp_two_pi_mul_sub_le (unitAngle z) 0

/-! ### Finite Equal-Except-Last Arc Partitions of `Circle` -/

/-- A finite partition of `Circle` into `r ≥ 1` half-open arcs of normalized length at most `τ`,
with the first `r - 1` arcs of exact length `τ` and the last of length in `(0, τ]`. -/
structure ArcPartition (τ : ℝ) where
  /-- Number of arcs in the partition. -/
  r : ℕ
  /-- Positivity of the number of arcs. -/
  hr : 0 < r
  /-- Normalized angular endpoints in `[α, α + 1]`. -/
  endpoints : Fin (r + 1) → ℝ
  /-- Each arc has positive normalized length. -/
  step_pos : ∀ j : Fin r, 0 < endpoints j.succ - endpoints j.castSucc
  /-- Each arc has normalized length at most `τ`. -/
  step_le : ∀ j : Fin r, endpoints j.succ - endpoints j.castSucc ≤ τ
  /-- Total normalized length around the circle is `1`. -/
  span_eq_one : endpoints (Fin.last r) = endpoints 0 + 1
  /-- All arcs except possibly the last have exact normalized length `τ`. -/
  step_eq_of_lt : ∀ j : Fin r, j.val + 1 < r → endpoints j.succ - endpoints j.castSucc = τ

namespace ArcPartition

/-- Any inhabited `Circle.ArcPartition τ` forces `0 < τ`. -/
theorem tau_pos {τ : ℝ} (P : ArcPartition τ) : 0 < τ :=
  lt_of_lt_of_le (P.step_pos ⟨0, P.hr⟩) (P.step_le ⟨0, P.hr⟩)

/-- The endpoint sequence of a `Circle.ArcPartition` is strictly increasing. -/
theorem strictMono_endpoints {τ : ℝ} (P : ArcPartition τ) : StrictMono P.endpoints :=
  Fin.strictMono_iff_lt_succ.mpr fun k ↦ sub_pos.mp (P.step_pos k)

/-- The number of arcs in any `Circle.ArcPartition τ` is exactly `⌈τ⁻¹⌉₊`. -/
theorem r_eq_ceil {τ : ℝ} (P : ArcPartition τ) : P.r = ⌈τ⁻¹⌉₊ := by
  have hτ : 0 < τ := P.tau_pos
  have hsum : ∑ j : Fin P.r, (P.endpoints j.succ - P.endpoints j.castSucc) = 1 := by
    rw [sum_fin_succ_sub, P.span_eq_one, add_sub_cancel_left]
  have hle_mul : 1 ≤ (P.r : ℝ) * τ := by
    calc (1 : ℝ) = ∑ j : Fin P.r, (P.endpoints j.succ - P.endpoints j.castSucc) := hsum.symm
      _ ≤ ∑ _j : Fin P.r, τ := Finset.sum_le_sum fun j _ ↦ P.step_le j
      _ = (P.r : ℝ) * τ := by simp
  have hceil_le : ⌈τ⁻¹⌉₊ ≤ P.r := by rw [Nat.ceil_le, ← one_div, div_le_iff₀ hτ]; linarith
  have hlt_mul : ((P.r - 1 : ℕ) : ℝ) * τ < 1 := by
    let lastIdx : Fin P.r := ⟨P.r - 1, Nat.sub_lt P.hr Nat.zero_lt_one⟩
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin P.r))
      (fun j : Fin P.r ↦ P.endpoints j.succ - P.endpoints j.castSucc) (Finset.mem_univ lastIdx)
    rw [hsum] at hsplit
    have hrest : ∑ j ∈ Finset.univ.erase lastIdx,
        (P.endpoints j.succ - P.endpoints j.castSucc) = ((P.r - 1 : ℕ) : ℝ) * τ := by
      have hcongr : ∑ j ∈ Finset.univ.erase lastIdx,
          (P.endpoints j.succ - P.endpoints j.castSucc) =
          ∑ _j ∈ Finset.univ.erase lastIdx, τ :=
        Finset.sum_congr rfl fun j hj ↦ P.step_eq_of_lt j (by
          have hne : j ≠ lastIdx := (Finset.mem_erase.mp hj).1
          have hval : j.val ≠ P.r - 1 := fun h ↦ hne (Fin.ext h)
          omega)
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith [P.step_pos lastIdx]
  have hlt_ceil : P.r - 1 < ⌈τ⁻¹⌉₊ := by rw [Nat.lt_ceil, ← one_div, lt_div_iff₀ hτ]; exact hlt_mul
  omega

/-- Upper bound `P.r ≤ ⌈τ⁻¹⌉₊` on the number of arcs. -/
theorem r_le_ceil {τ : ℝ} (P : ArcPartition τ) : P.r ≤ ⌈τ⁻¹⌉₊ := P.r_eq_ceil.le

/-- The `j`-th half-open arc of a `Circle.ArcPartition`. -/
noncomputable def arc {τ : ℝ} (P : ArcPartition τ) (j : Fin P.r) : Set Circle :=
  Circle.exp '' ((fun t : ℝ ↦ 2 * Real.pi * t) ''
    Set.Ico (P.endpoints j.castSucc) (P.endpoints j.succ))

/-- Membership characterization for `Circle.ArcPartition.arc`. -/
theorem mem_arc_iff {τ : ℝ} (P : ArcPartition τ) (j : Fin P.r) (z : Circle) :
    z ∈ P.arc j ↔ ∃ t ∈ Set.Ico (P.endpoints j.castSucc) (P.endpoints j.succ),
      Circle.exp (2 * Real.pi * t) = z := by
  simp only [arc, Set.mem_image, exists_exists_and_eq_and]

private lemma arc_interval_subset {τ : ℝ} (P : ArcPartition τ) (j : Fin P.r) :
    Set.Ico (P.endpoints j.castSucc) (P.endpoints j.succ) ⊆
      Set.Ico (P.endpoints 0) (P.endpoints 0 + 1) := fun _ ht ↦
  ⟨(P.strictMono_endpoints.monotone (Fin.zero_le _)).trans ht.1,
    lt_of_lt_of_le ht.2 ((P.strictMono_endpoints.monotone (Fin.le_last _)).trans_eq P.span_eq_one)⟩

private lemma pairwiseDisjoint_Ico {τ : ℝ} (P : ArcPartition τ) :
    Pairwise fun i j : Fin P.r ↦
      Disjoint (Set.Ico (P.endpoints i.castSucc) (P.endpoints i.succ))
        (Set.Ico (P.endpoints j.castSucc) (P.endpoints j.succ)) := fun i j hij ↦ by
  dsimp only; rw [Set.disjoint_iff]; rintro t ⟨hti, htj⟩
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hsucc : i.succ ≤ j.castSucc :=
      Fin.le_iff_val_le_val.mpr (by change i.val + 1 ≤ j.val; omega)
    linarith [P.strictMono_endpoints.monotone hsucc, hti.2, htj.1]
  · have hsucc : j.succ ≤ i.castSucc :=
      Fin.le_iff_val_le_val.mpr (by change j.val + 1 ≤ i.val; omega)
    linarith [P.strictMono_endpoints.monotone hsucc, htj.2, hti.1]

/-- The arcs of a `Circle.ArcPartition` are pairwise disjoint. -/
theorem pairwiseDisjoint_arc {τ : ℝ} (P : ArcPartition τ) :
    Pairwise fun i j : Fin P.r ↦ Disjoint (P.arc i) (P.arc j) := fun i j hij ↦ by
  dsimp only; rw [Set.disjoint_iff]; rintro z ⟨hzi, hzj⟩
  obtain ⟨t₁, ht₁, rfl⟩ := (P.mem_arc_iff i z).mp hzi
  obtain ⟨t₂, ht₂, htz⟩ := (P.mem_arc_iff j _).mp hzj
  have hmem : ∀ (k : Fin P.r) (t : ℝ),
      t ∈ Set.Ico (P.endpoints k.castSucc) (P.endpoints k.succ) → 2 * Real.pi * t ∈
        Set.Ico (2 * Real.pi * P.endpoints 0) (2 * Real.pi * (P.endpoints 0 + 1)) := fun k t ht ↦
    let hs := P.arc_interval_subset k ht
    ⟨by nlinarith [Real.pi_pos, hs.1], by nlinarith [Real.pi_pos, hs.2]⟩
  have hinj := Circle.exp_injOn_Ico
    (a := 2 * Real.pi * P.endpoints 0) (b := 2 * Real.pi * (P.endpoints 0 + 1)) (by linarith)
  have heq : t₁ = t₂ := mul_left_cancel₀ Real.two_pi_pos.ne'
    (hinj (hmem j t₂ ht₂) (hmem i t₁ ht₁) htz).symm
  subst heq; exact (Set.disjoint_iff.mp (P.pairwiseDisjoint_Ico hij)) ⟨ht₁, ht₂⟩

/-- The arcs of a `Circle.ArcPartition` cover the entire unit circle. -/
theorem iUnion_arc_eq_univ {τ : ℝ} (P : ArcPartition τ) :
    ⋃ j : Fin P.r, P.arc j = Set.univ := by
  ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  let t : ℝ := P.endpoints 0 + Int.fract (unitAngle z - P.endpoints 0)
  have ht_mem : t ∈ Set.Ico (P.endpoints 0) (P.endpoints (Fin.last P.r)) := by
    rw [P.span_eq_one]
    exact ⟨by linarith [Int.fract_nonneg (unitAngle z - P.endpoints 0)],
      by linarith [Int.fract_lt_one (unitAngle z - P.endpoints 0)]⟩
  have hexp_t : Circle.exp (2 * Real.pi * t) = z := by
    let m : ℤ := ⌊unitAngle z - P.endpoints 0⌋
    have hm : t = unitAngle z - (m : ℝ) := by simp only [t, Int.fract, m]; ring
    rw [hm, mul_sub, show 2 * Real.pi * (m : ℝ) = (m : ℝ) * (2 * Real.pi) by ring,
      Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, exp_two_pi_mul_unitAngle]
  classical
  let S : Finset (Fin (P.r + 1)) :=
    Finset.univ.filter fun k : Fin (P.r + 1) ↦ P.endpoints k ≤ t
  have hS0 : (0 : Fin (P.r + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_mem.1⟩
  let k := S.max' ⟨0, hS0⟩
  have hk_le : P.endpoints k ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, hS0⟩)).2
  have hk_ne_last : k ≠ Fin.last P.r := fun hlast ↦ by rw [hlast] at hk_le; linarith [ht_mem.2]
  have hk_lt : k.val < P.r := Nat.lt_of_le_of_ne (Fin.is_le k) (fun h ↦ hk_ne_last (Fin.ext h))
  let j : Fin P.r := ⟨k.val, hk_lt⟩
  have hj_cast : j.castSucc = k := Fin.ext rfl
  have hsucc_notMem : j.succ ∉ S := fun hmem ↦ by
    have hle : j.succ ≤ k := Finset.le_max' S j.succ hmem
    change k.val + 1 ≤ k.val at hle; omega
  have ht_lt : t < P.endpoints j.succ := by
    by_contra hge; push Not at hge
    exact hsucc_notMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
  exact ⟨j, (P.mem_arc_iff j z).mpr ⟨t, ⟨hj_cast ▸ hk_le, ht_lt⟩, hexp_t⟩⟩

/-- Every element of `Circle` belongs to some arc of `P`. -/
theorem exists_mem_arc {τ : ℝ} (P : ArcPartition τ) (z : Circle) :
    ∃ j : Fin P.r, z ∈ P.arc j := by
  have hz : z ∈ ⋃ j : Fin P.r, P.arc j := P.iUnion_arc_eq_univ ▸ Set.mem_univ z
  simpa only [Set.mem_iUnion] using hz

/-- The midpoint of the `j`-th arc of `P`. -/
noncomputable def midpoint {τ : ℝ} (P : ArcPartition τ) (j : Fin P.r) : Circle :=
  Circle.exp (2 * Real.pi * ((P.endpoints j.castSucc + P.endpoints j.succ) / 2))

/-- Definitional unfolding of `Circle.ArcPartition.midpoint`. -/
theorem midpoint_def {τ : ℝ} (P : ArcPartition τ) (j : Fin P.r) :
    P.midpoint j =
      Circle.exp (2 * Real.pi * ((P.endpoints j.castSucc + P.endpoints j.succ) / 2)) := by rfl

/-- Every point in `P.arc j` lies within chordal distance `π * τ` of `P.midpoint j`. -/
theorem norm_sub_midpoint_le {τ : ℝ} (P : ArcPartition τ) {j : Fin P.r} {z : Circle}
    (hz : z ∈ P.arc j) :
    ‖(z : ℂ) - P.midpoint j‖ ≤ Real.pi * τ := by
  obtain ⟨t, ht, rfl⟩ := (P.mem_arc_iff j z).mp hz
  let m : ℝ := (P.endpoints j.castSucc + P.endpoints j.succ) / 2
  have hdiff : |t - m| ≤ τ / 2 := by
    have hstep := P.step_le j
    exact abs_le.mpr ⟨by dsimp [m]; linarith [ht.1], by dsimp [m]; linarith [ht.2]⟩
  have hdist : Real.distInt (t - m) ≤ τ / 2 :=
    (Real.distInt_le_abs_sub_int (t - m) 0).trans (by simpa using hdiff)
  rw [P.midpoint_def]
  calc ‖(Circle.exp (2 * Real.pi * t) : ℂ) - Circle.exp (2 * Real.pi * m)‖
    _ ≤ 2 * Real.pi * Real.distInt (t - m) := norm_exp_two_pi_mul_sub_le t m
    _ ≤ 2 * Real.pi * (τ / 2) := mul_le_mul_of_nonneg_left hdist Real.two_pi_pos.le
    _ = Real.pi * τ := by ring

/-- Rotating every endpoint of `P` by normalized angle `α : ℝ`. -/
@[expose]
def rotate {τ : ℝ} (P : ArcPartition τ) (α : ℝ) : ArcPartition τ where
  r := P.r
  hr := P.hr
  endpoints k := P.endpoints k + α
  step_pos j := by simpa using P.step_pos j
  step_le j := by simpa using P.step_le j
  span_eq_one := by rw [P.span_eq_one]; ring
  step_eq_of_lt j hj := by simpa using P.step_eq_of_lt j hj

/-- Rotation preserves the number of arcs. -/
@[simp, grind =]
theorem rotate_r {τ : ℝ} (P : ArcPartition τ) (α : ℝ) : (P.rotate α).r = P.r := by rfl

/-- Membership characterization for arcs of a rotated partition. -/
theorem mem_rotate_arc_iff {τ : ℝ} (P : ArcPartition τ) (α : ℝ) (j : Fin P.r) (z : Circle) :
    z ∈ (P.rotate α).arc j ↔ Circle.exp (-(2 * Real.pi * α)) * z ∈ P.arc j := by
  have hL : z ∈ (P.rotate α).arc j ↔
      ∃ t ∈ Set.Ico ((P.rotate α).endpoints j.castSucc) ((P.rotate α).endpoints j.succ),
        Circle.exp (2 * Real.pi * t) = z := mem_arc_iff (P.rotate α) j z
  rw [hL, mem_arc_iff P j]
  change (∃ t ∈ Set.Ico (P.endpoints j.castSucc + α) (P.endpoints j.succ + α),
    Circle.exp (2 * Real.pi * t) = z) ↔ _
  constructor
  · rintro ⟨t, ht, htz⟩
    refine ⟨t - α, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [← htz, mul_sub, ← Circle.exp_add]; congr 1; ring
  · rintro ⟨s, hs, hsz⟩
    refine ⟨s + α, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    rw [mul_add, Circle.exp_add, hsz, Circle.exp_neg, mul_comm _ z, mul_assoc, inv_mul_cancel,
      mul_one]

/-- Canonical equal-except-last arc partition of mesh at most `τ > 0` starting at angle `0`. -/
noncomputable def ofMesh {τ : ℝ} (hτ : 0 < τ) : ArcPartition τ where
  r := ⌈τ⁻¹⌉₊
  hr := Nat.ceil_pos.mpr (inv_pos.mpr hτ)
  endpoints k := if k.val < ⌈τ⁻¹⌉₊ then (k.val : ℝ) * τ else 1
  step_pos j := by
    have hj : j.val < ⌈τ⁻¹⌉₊ := j.isLt
    simp only [Fin.val_castSucc, hj, ↓reduceIte, Fin.val_succ]
    split_ifs with hs
    · push_cast; linarith
    · have hlt : (j.val : ℝ) < τ⁻¹ := by
        have hj_eq : j.val = ⌈τ⁻¹⌉₊ - 1 := by omega
        rw [hj_eq]
        exact Nat.lt_ceil.mp (Nat.sub_lt (Nat.ceil_pos.mpr (inv_pos.mpr hτ)) Nat.zero_lt_one)
      have hmul := mul_lt_mul_of_pos_right hlt hτ
      rw [inv_mul_cancel₀ hτ.ne'] at hmul; linarith
  step_le j := by
    have hj : j.val < ⌈τ⁻¹⌉₊ := j.isLt
    simp only [Fin.val_castSucc, hj, ↓reduceIte, Fin.val_succ]
    split_ifs with hs
    · push_cast; linarith
    · have hge : τ⁻¹ ≤ (j.val : ℝ) + 1 := by
        have hj_eq : j.val + 1 = ⌈τ⁻¹⌉₊ := by omega
        exact (Nat.le_ceil _).trans_eq (by exact_mod_cast hj_eq.symm)
      have hmul := mul_le_mul_of_nonneg_right hge hτ.le
      rw [inv_mul_cancel₀ hτ.ne'] at hmul; linarith
  span_eq_one := by have hr_pos : 0 < ⌈τ⁻¹⌉₊ := Nat.ceil_pos.mpr (inv_pos.mpr hτ); simp [hr_pos]
  step_eq_of_lt j hj_lt := by
    have hj : j.val < ⌈τ⁻¹⌉₊ := j.isLt
    simp only [Fin.val_castSucc, hj, ↓reduceIte, Fin.val_succ, hj_lt]; push_cast; ring

/-- The starting endpoint of `Circle.ArcPartition.ofMesh` is `0`. -/
@[simp, grind =]
theorem ofMesh_endpoints_zero {τ : ℝ} (hτ : 0 < τ) : (ofMesh hτ).endpoints 0 = 0 := by
  have hr_pos : 0 < ⌈τ⁻¹⌉₊ := Nat.ceil_pos.mpr (inv_pos.mpr hτ); simp [ofMesh, hr_pos]

end ArcPartition

end Circle

namespace AddChar

/-! ### Circle-Valued Characters, Arc Bohr Cells, and `(τ, d)`-Wrappers -/

section ArcWrappers

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- Interpret a complex additive character on a finite abelian group as a circle-valued
additive character. -/
noncomputable def toCircle (χ : AddChar G ℂ) : AddChar G Circle where
  toFun x := ⟨χ x, mem_sphere_zero_iff_norm.mpr (χ.norm_apply x)⟩
  map_zero_eq_one' := by ext : 1; simp
  map_add_eq_mul' x y := by
    ext : 1
    change χ (x + y) = χ x * χ y
    exact map_add_eq_mul χ x y

/-- Definitional unfolding of `AddChar.toCircle`. -/
theorem toCircle_def (χ : AddChar G ℂ) :
    χ.toCircle =
      ⟨fun x ↦ ⟨χ x, mem_sphere_zero_iff_norm.mpr (χ.norm_apply x)⟩,
        by ext : 1; simp,
        fun x y ↦ by ext : 1; change χ (x + y) = χ x * χ y; exact map_add_eq_mul χ x y⟩ := by
  rfl

/-- Coercing `χ.toCircle x` back to `ℂ` recovers `χ x`. -/
@[simp, grind =]
theorem coe_toCircle (χ : AddChar G ℂ) (x : G) : ((χ.toCircle x : Circle) : ℂ) = χ x := by rfl

/-- `AddChar.toCircle` is injective. -/
theorem toCircle_injective : Function.Injective (toCircle (G := G)) := fun _ _ h ↦ by
  ext x; exact congrArg (fun z : Circle ↦ (z : ℂ)) (congrArg (fun ψ : AddChar G Circle ↦ ψ x) h)

end ArcWrappers

section ArcCellsFintype

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Inhomogeneous arc Bohr cell `{x ∈ G | ∀ j, (γ j).toCircle x ∈ (P j).arc (v j)}`. -/
noncomputable def arcBohrCell {τ : ℝ} {d : ℕ} (γ : Fin d → AddChar G ℂ)
    (P : Fin d → Circle.ArcPartition τ) (v : ∀ j : Fin d, Fin (P j).r) : Finset G :=
  @Finset.filter G (fun x ↦ ∀ j : Fin d, (γ j).toCircle x ∈ (P j).arc (v j))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `AddChar.arcBohrCell`. -/
theorem arcBohrCell_def {τ : ℝ} {d : ℕ} (γ : Fin d → AddChar G ℂ)
    (P : Fin d → Circle.ArcPartition τ) (v : ∀ j : Fin d, Fin (P j).r) :
    arcBohrCell γ P v =
      @Finset.filter G (fun x ↦ ∀ j : Fin d, (γ j).toCircle x ∈ (P j).arc (v j))
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `AddChar.arcBohrCell`. -/
@[simp, grind =]
theorem mem_arcBohrCell_iff {τ : ℝ} {d : ℕ} {γ : Fin d → AddChar G ℂ}
    {P : Fin d → Circle.ArcPartition τ} {v : ∀ j : Fin d, Fin (P j).r} {x : G} :
    x ∈ arcBohrCell γ P v ↔ ∀ j : Fin d, (γ j).toCircle x ∈ (P j).arc (v j) := by
  simp [arcBohrCell]

/-- Distinct cell index vectors yield disjoint arc Bohr cells. -/
theorem pairwiseDisjoint_arcBohrCell {τ : ℝ} {d : ℕ} (γ : Fin d → AddChar G ℂ)
    (P : Fin d → Circle.ArcPartition τ) :
    Pairwise fun v₁ v₂ : ∀ j : Fin d, Fin (P j).r ↦
      Disjoint (arcBohrCell γ P v₁) (arcBohrCell γ P v₂) := fun v₁ v₂ hne ↦ by
  dsimp only; rw [Finset.disjoint_left]; intro x hx₁ hx₂
  have hex : ∃ j : Fin d, v₁ j ≠ v₂ j := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨j, hj⟩ := hex
  exact (Set.disjoint_iff.mp ((P j).pairwiseDisjoint_arc hj))
    ⟨(mem_arcBohrCell_iff.mp hx₁) j, (mem_arcBohrCell_iff.mp hx₂) j⟩

/-- All arc Bohr cells partition the finite group `G`. -/
theorem biUnion_arcBohrCell_univ [DecidableEq G] {τ : ℝ} {d : ℕ}
    (γ : Fin d → AddChar G ℂ) (P : Fin d → Circle.ArcPartition τ) :
    (Finset.univ : Finset (∀ j : Fin d, Fin (P j).r)).biUnion (arcBohrCell γ P) =
      Finset.univ := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_arcBohrCell_iff, iff_true]
  choose v hv using fun j : Fin d ↦ (P j).exists_mem_arc ((γ j).toCircle x)
  exact ⟨v, hv⟩

/-- Translating an arc Bohr cell by `b : G` rotates each circle partition by `unitAngle (γ j b)`. -/
theorem vadd_arcBohrCell [DecidableEq G] {τ : ℝ} {d : ℕ} (γ : Fin d → AddChar G ℂ)
    (P : Fin d → Circle.ArcPartition τ) (v : ∀ j : Fin d, Fin (P j).r) (b : G) :
    b +ᵥ arcBohrCell γ P v =
      arcBohrCell γ (fun j ↦ (P j).rotate (Circle.unitAngle ((γ j).toCircle b))) v := by
  let P' : Fin d → Circle.ArcPartition τ :=
    fun j ↦ (P j).rotate (Circle.unitAngle ((γ j).toCircle b))
  have h1 : ∀ y : G, y ∈ arcBohrCell γ P v ↔ ∀ j : Fin d, (γ j).toCircle y ∈ (P j).arc (v j) :=
    fun _ ↦ mem_arcBohrCell_iff
  have h2 : ∀ x : G, x ∈ arcBohrCell γ P' v ↔ ∀ j : Fin d, (γ j).toCircle x ∈ (P' j).arc (v j) :=
    fun _ ↦ mem_arcBohrCell_iff
  ext x; rw [Finset.mem_vadd_finset, h2]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    rw [h1] at hy; rw [Circle.ArcPartition.mem_rotate_arc_iff]
    have hmul : Circle.exp (-(2 * Real.pi * Circle.unitAngle ((γ j).toCircle b))) *
        (γ j).toCircle (b +ᵥ y) = (γ j).toCircle y := by
      rw [vadd_eq_add, Circle.exp_neg, Circle.exp_two_pi_mul_unitAngle, map_add_eq_mul,
        inv_mul_cancel_left]
    rw [hmul]; exact hy j
  · intro hx
    refine ⟨x - b, (h1 _).mpr fun j ↦ ?_, add_sub_cancel b x⟩
    have hmem := (Circle.ArcPartition.mem_rotate_arc_iff (P j)
      (Circle.unitAngle ((γ j).toCircle b)) (v j) ((γ j).toCircle x)).mp (hx j)
    have hmul : Circle.exp (-(2 * Real.pi * Circle.unitAngle ((γ j).toCircle b))) *
        (γ j).toCircle x = (γ j).toCircle (x - b) := by
      rw [Circle.exp_neg, Circle.exp_two_pi_mul_unitAngle, sub_eq_neg_add, map_add_eq_mul,
        map_neg_eq_inv]
    rwa [← hmul]

/-- A subset `W ⊆ G` is a `(τ, d)`-wrapper if `0 < τ < 1`, `0 < d`, and `W` is a union of
inhomogeneous arc Bohr cells over `d` pairwise distinct characters. -/
def IsArcWrapper [DecidableEq G] (τ : ℝ) (d : ℕ) (W : Finset G) : Prop :=
  0 < τ ∧ τ < 1 ∧ 0 < d ∧
    ∃ (γ : Fin d → AddChar G ℂ) (P : Fin d → Circle.ArcPartition τ)
      (X : Finset (∀ j : Fin d, Fin (P j).r)),
      Function.Injective γ ∧ W = X.biUnion (fun v ↦ arcBohrCell γ P v)

/-- Definitional unfolding of `AddChar.IsArcWrapper`. -/
theorem isArcWrapper_def [DecidableEq G] (τ : ℝ) (d : ℕ) (W : Finset G) :
    IsArcWrapper τ d W ↔
      0 < τ ∧ τ < 1 ∧ 0 < d ∧
        ∃ (γ : Fin d → AddChar G ℂ) (P : Fin d → Circle.ArcPartition τ)
          (X : Finset (∀ j : Fin d, Fin (P j).r)),
          Function.Injective γ ∧ W = X.biUnion (fun v ↦ arcBohrCell γ P v) := Iff.rfl

/-- Characterization of `AddChar.IsArcWrapper`. -/
@[simp, grind =]
theorem isArcWrapper_iff [DecidableEq G] {τ : ℝ} {d : ℕ} {W : Finset G} :
    IsArcWrapper τ d W ↔
      0 < τ ∧ τ < 1 ∧ 0 < d ∧
        ∃ (γ : Fin d → AddChar G ℂ) (P : Fin d → Circle.ArcPartition τ)
          (X : Finset (∀ j : Fin d, Fin (P j).r)),
          Function.Injective γ ∧ W = X.biUnion (fun v ↦ arcBohrCell γ P v) := Iff.rfl

/-- Any union of arc Bohr cells over `d > 0` pairwise distinct characters with `0 < τ < 1` is a
`(τ, d)`-wrapper. -/
theorem isArcWrapper_biUnion [DecidableEq G] {τ : ℝ} {d : ℕ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hd : 0 < d) (γ : Fin d → AddChar G ℂ)
    (hγ : Function.Injective γ) (P : Fin d → Circle.ArcPartition τ)
    (X : Finset (∀ j : Fin d, Fin (P j).r)) :
    IsArcWrapper τ d (X.biUnion fun v ↦ arcBohrCell γ P v) :=
  ⟨hτ0, hτ1, hd, γ, P, X, hγ, rfl⟩

/-- Translates of `(τ, d)`-wrappers are `(τ, d)`-wrappers. -/
theorem IsArcWrapper.vadd [DecidableEq G] {τ : ℝ} {d : ℕ} {W : Finset G}
    (hW : IsArcWrapper τ d W) (b : G) :
    IsArcWrapper τ d (b +ᵥ W) := by
  rcases hW with ⟨hτ0, hτ1, hd, γ, P, X, hγ, rfl⟩
  let P' : Fin d → Circle.ArcPartition τ :=
    fun j ↦ (P j).rotate (Circle.unitAngle ((γ j).toCircle b))
  let castV : (∀ j : Fin d, Fin (P j).r) → (∀ j : Fin d, Fin (P' j).r) :=
    fun v j ↦ (v j).cast ((P j).rotate_r _).symm
  let X' : Finset (∀ j : Fin d, Fin (P' j).r) := X.image castV
  have hEq : b +ᵥ (X.biUnion fun v ↦ arcBohrCell γ P v) =
      X'.biUnion (fun v ↦ arcBohrCell γ P' v) := by
    ext x
    rw [Finset.mem_vadd_finset, Finset.mem_biUnion]
    simp only [Finset.mem_biUnion, X', Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨v, hv, hyv⟩, rfl⟩
      refine ⟨castV v, ⟨v, hv, rfl⟩, ?_⟩
      change b +ᵥ y ∈ arcBohrCell γ P' v
      rw [← vadd_arcBohrCell γ P v b]
      exact Finset.vadd_mem_vadd_finset hyv
    · rintro ⟨_, ⟨v, hv, rfl⟩, hxv⟩
      have hx' : x ∈ b +ᵥ arcBohrCell γ P v := by rw [vadd_arcBohrCell γ P v b]; exact hxv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.mp hx'
      exact ⟨y, ⟨v, hv, hy⟩, rfl⟩
  exact ⟨hτ0, hτ1, hd, γ, P', X', hγ, hEq⟩

/-- Every `(τ, d)`-wrapper is a pairwise-disjoint union of at most `⌈τ⁻¹⌉₊ ^ d` arc Bohr cells. -/
theorem IsArcWrapper.exists_disjoint_decomposition [DecidableEq G] {τ : ℝ} {d : ℕ}
    {W : Finset G} (hW : IsArcWrapper τ d W) :
    ∃ (γ : Fin d → AddChar G ℂ) (P : Fin d → Circle.ArcPartition τ)
      (X : Finset (∀ j : Fin d, Fin (P j).r)),
      Function.Injective γ ∧
        #X ≤ ⌈τ⁻¹⌉₊ ^ d ∧
        (Pairwise fun v₁ v₂ ↦ Disjoint (arcBohrCell γ P v₁) (arcBohrCell γ P v₂)) ∧
        W = X.biUnion (fun v ↦ arcBohrCell γ P v) := by
  rcases hW with ⟨_, _, _, γ, P, X, hγ, hEq⟩
  refine ⟨γ, P, X, hγ, ?_, pairwiseDisjoint_arcBohrCell γ P, hEq⟩
  calc #X ≤ Fintype.card (∀ j : Fin d, Fin (P j).r) := Finset.card_le_univ X
    _ = ∏ j : Fin d, (P j).r := by simp [Fintype.card_pi]
    _ = ∏ _j : Fin d, ⌈τ⁻¹⌉₊ := Finset.prod_congr rfl fun j _ ↦ (P j).r_eq_ceil
    _ = ⌈τ⁻¹⌉₊ ^ d := by simp

end ArcCellsFintype

/-! ### Angle Bohr Sets and Tao–Vu Density Lower Bound -/

section AngleBohr

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The nearest-integer angle Bohr set `{x ∈ G | ∀ γ ∈ Γ, Real.distInt (unitAngle (γ x)) ≤ σ}`. -/
noncomputable def angleBohrFinset (Γ : Finset (AddChar G ℂ)) (σ : ℝ) : Finset G :=
  Finset.univ.filter fun x ↦ ∀ γ ∈ Γ, Real.distInt (Circle.unitAngle (γ.toCircle x)) ≤ σ

/-- Definitional unfolding of `AddChar.angleBohrFinset`. -/
theorem angleBohrFinset_def (Γ : Finset (AddChar G ℂ)) (σ : ℝ) :
    angleBohrFinset Γ σ =
      Finset.univ.filter fun x ↦ ∀ γ ∈ Γ, Real.distInt (Circle.unitAngle (γ.toCircle x)) ≤ σ := by
  rfl

/-- Membership characterization for `AddChar.angleBohrFinset`. -/
@[simp, grind =]
theorem mem_angleBohrFinset_iff {Γ : Finset (AddChar G ℂ)} {σ : ℝ} {x : G} :
    x ∈ angleBohrFinset Γ σ ↔
      ∀ γ ∈ Γ, Real.distInt (Circle.unitAngle (γ.toCircle x)) ≤ σ := by simp [angleBohrFinset]

/-- Zero belongs to `AddChar.angleBohrFinset Γ σ` whenever `0 ≤ σ`. -/
theorem zero_mem_angleBohrFinset {Γ : Finset (AddChar G ℂ)} {σ : ℝ} (hσ : 0 ≤ σ) :
    0 ∈ angleBohrFinset Γ σ := by simp [hσ]

/-- Negation invariance of `AddChar.angleBohrFinset`. -/
@[simp]
theorem neg_angleBohrFinset [DecidableEq G] (Γ : Finset (AddChar G ℂ)) (σ : ℝ) :
    -angleBohrFinset Γ σ = angleBohrFinset Γ σ := by
  apply Finset.coe_injective; ext x
  simp only [Finset.coe_neg, Set.mem_neg, Finset.mem_coe, mem_angleBohrFinset_iff]
  refine forall₂_congr fun γ _ ↦ ?_
  rw [map_neg_eq_inv, Circle.distInt_unitAngle_inv]

/-- Monotonicity of `AddChar.angleBohrFinset`: shrinking `Γ` and enlarging `σ` enlarges the set. -/
theorem angleBohrFinset_mono {Γ₁ Γ₂ : Finset (AddChar G ℂ)} {σ₁ σ₂ : ℝ}
    (hΓ : Γ₁ ⊆ Γ₂) (hσ : σ₁ ≤ σ₂) :
    angleBohrFinset Γ₂ σ₁ ⊆ angleBohrFinset Γ₁ σ₂ := fun _ hx ↦
  mem_angleBohrFinset_iff.mpr fun γ hγ ↦ (mem_angleBohrFinset_iff.mp hx γ (hΓ hγ)).trans hσ

/-- Character-sum deviation on `AddChar.angleBohrFinset`: for any `σ : ℝ` and `γ ∈ Γ`,
`‖(∑ x ∈ B(Γ, σ), γ x) - |B(Γ, σ)|‖ ≤ 2 * π * σ * |B(Γ, σ)|`. -/
theorem norm_sum_angleBohrFinset_sub_card_le {Γ : Finset (AddChar G ℂ)} {σ : ℝ}
    {γ : AddChar G ℂ} (hγ : γ ∈ Γ) :
    ‖(∑ x ∈ angleBohrFinset Γ σ, γ x) - (#(angleBohrFinset Γ σ) : ℂ)‖ ≤
      2 * Real.pi * σ * #(angleBohrFinset Γ σ) := by
  have hsub : (∑ x ∈ angleBohrFinset Γ σ, γ x) - (#(angleBohrFinset Γ σ) : ℂ) =
      ∑ x ∈ angleBohrFinset Γ σ, (γ x - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsub]
  calc ‖∑ x ∈ angleBohrFinset Γ σ, (γ x - 1)‖
    _ ≤ ∑ x ∈ angleBohrFinset Γ σ, ‖γ x - 1‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ angleBohrFinset Γ σ, 2 * Real.pi * σ := Finset.sum_le_sum fun x hx ↦ by
        have hpt := Circle.norm_sub_one_le_two_pi_mul_distInt (γ.toCircle x)
        rw [coe_toCircle] at hpt
        exact hpt.trans (mul_le_mul_of_nonneg_left (mem_angleBohrFinset_iff.mp hx γ hγ)
          Real.two_pi_pos.le)
    _ = 2 * Real.pi * σ * #(angleBohrFinset Γ σ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma card_grid_good_ge {M : ℕ} (hM : 0 < M) {σ : ℝ} (hσ1 : σ ≤ 1)
    (hMσ : 1 < (M : ℝ) * σ) (θ : ℝ) :
    (M : ℝ) * σ - 1 ≤
      (#(Finset.univ.filter fun j : Fin M ↦ Real.distInt (θ - (j.val : ℝ) / M) ≤ σ / 2) : ℝ) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMint : (0 : ℤ) < M := by exact_mod_cast hM
  have hMne : (M : ℤ) ≠ 0 := hMint.ne'
  let a : ℝ := (M : ℝ) * (θ - σ / 2)
  let b : ℝ := (M : ℝ) * (θ + σ / 2)
  have hba : b - a = (M : ℝ) * σ := by dsimp [a, b]; ring
  let I : Finset ℤ := Finset.Ioc ⌊a⌋ ⌊b⌋
  let S : Finset (Fin M) :=
    Finset.univ.filter fun j : Fin M ↦ Real.distInt (θ - (j.val : ℝ) / M) ≤ σ / 2
  let modMap : ℤ → Fin M := fun k ↦ ⟨(k % (M : ℤ)).toNat,
    (Int.toNat_lt (Int.emod_nonneg k hMne)).mpr (Int.emod_lt_of_pos k hMint)⟩
  have hbounds : ∀ k ∈ I, a < (k : ℝ) ∧ (k : ℝ) ≤ b := fun k hk ↦ by
    rw [Finset.mem_Ioc] at hk
    exact ⟨(Int.lt_floor_add_one a).trans_le (by exact_mod_cast Int.add_one_le_of_lt hk.1),
      (by exact_mod_cast hk.2 : (k : ℝ) ≤ (⌊b⌋ : ℝ)).trans (Int.floor_le b)⟩
  have hmem : ∀ k ∈ I, modMap k ∈ S := fun k hk ↦ by
    obtain ⟨ha_lt, h_le_b⟩ := hbounds k hk
    have hdiv : |θ - (k : ℝ) / M| ≤ σ / 2 := abs_le.mpr ⟨
      by have : (k : ℝ) / M ≤ θ + σ / 2 := by rw [div_le_iff₀ hMpos]; nlinarith
         linarith,
      by have : θ - σ / 2 < (k : ℝ) / M := by rw [lt_div_iff₀ hMpos]; nlinarith
         linarith⟩
    have heq : ((modMap k).val : ℝ) / M = (k : ℝ) / M - ((k / (M : ℤ) : ℤ) : ℝ) := by
      have hreal : (M : ℝ) * ((k / (M : ℤ) : ℤ) : ℝ) + ((modMap k).val : ℝ) = (k : ℝ) := by
        dsimp [modMap]
        exact_mod_cast (by linarith [Int.mul_ediv_add_emod k (M : ℤ),
          Int.toNat_of_nonneg (Int.emod_nonneg k hMne)] :
          (M : ℤ) * (k / (M : ℤ)) + (k % (M : ℤ)).toNat = k)
      field_simp [hMpos.ne']; linarith
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    rw [heq, show θ - ((k : ℝ) / M - ((k / (M : ℤ) : ℤ) : ℝ)) =
      (θ - (k : ℝ) / M) + ((k / (M : ℤ) : ℤ) : ℝ) by ring, Real.distInt_add_intCast]
    exact (Real.distInt_le_abs_sub_int _ 0).trans (by simpa using hdiv)
  have hinj : Set.InjOn modMap (I : Set ℤ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    obtain ⟨ha1, hb1⟩ := hbounds k₁ (Finset.mem_coe.mp hk₁)
    obtain ⟨ha2, hb2⟩ := hbounds k₂ (Finset.mem_coe.mp hk₂)
    have hdiff_lt : |(k₁ : ℝ) - (k₂ : ℝ)| < M :=
      (abs_lt.mpr ⟨by linarith, by linarith⟩).trans_le (hba ▸ mul_le_of_le_one_right hMpos.le hσ1)
    have hmod_eq : k₁ % (M : ℤ) = k₂ % (M : ℤ) := by
      have h := congrArg (fun j : Fin M ↦ (j.val : ℤ)) heq
      dsimp [modMap] at h
      rwa [Int.toNat_of_nonneg (Int.emod_nonneg k₁ hMne),
        Int.toNat_of_nonneg (Int.emod_nonneg k₂ hMne)] at h
    have hsub_eq : k₁ - k₂ = (M : ℤ) * (k₁ / (M : ℤ) - k₂ / (M : ℤ)) := by
      linarith [Int.mul_ediv_add_emod k₁ (M : ℤ), Int.mul_ediv_add_emod k₂ (M : ℤ)]
    have hmul_lt : (M : ℝ) * |((k₁ / (M : ℤ) - k₂ / (M : ℤ) : ℤ) : ℝ)| < M := by
      calc (M : ℝ) * |((k₁ / (M : ℤ) - k₂ / (M : ℤ) : ℤ) : ℝ)|
        _ = |(M : ℝ) * ((k₁ / (M : ℤ) - k₂ / (M : ℤ) : ℤ) : ℝ)| := by
            rw [abs_mul, abs_of_pos hMpos]
        _ = |(k₁ : ℝ) - (k₂ : ℝ)| := by congr 1; exact_mod_cast hsub_eq.symm
        _ < M := hdiff_lt
    have hq_int : |k₁ / (M : ℤ) - k₂ / (M : ℤ)| < 1 :=
      by exact_mod_cast (by nlinarith : |((k₁ / (M : ℤ) - k₂ / (M : ℤ) : ℤ) : ℝ)| < 1)
    have hq0 : k₁ / (M : ℤ) - k₂ / (M : ℤ) = 0 := Int.abs_lt_one_iff.mp hq_int
    rw [hq0, mul_zero] at hsub_eq; exact sub_eq_zero.mp hsub_eq
  have hI_card : (M : ℝ) * σ - 1 ≤ (#I : ℝ) := by
    have hle : ⌊a⌋ ≤ ⌊b⌋ := Int.floor_mono (by linarith)
    have hI_eq : (#I : ℝ) = ((⌊b⌋ - ⌊a⌋ : ℤ) : ℝ) := by
      rw [Int.card_Ioc ⌊a⌋ ⌊b⌋]; exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hle)
    rw [hI_eq]; push_cast; linarith [Int.lt_floor_add_one b, Int.floor_le a, hba]
  exact hI_card.trans (Nat.cast_le.mpr (Finset.card_le_card_of_injOn modMap hmem hinj))

/-- **Tao–Vu Lemma 4.20** for nearest-integer angle Bohr sets: for `0 < σ ≤ 1`,
`σ ^ #Γ * |G| ≤ |B(Γ, σ)|`. -/
theorem card_angleBohrFinset_ge (Γ : Finset (AddChar G ℂ)) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    σ ^ #Γ * (Fintype.card G : ℝ) ≤ #(angleBohrFinset Γ σ) := by
  classical
  have hbound_M : ∀ᶠ M : ℕ in Filter.atTop,
      (σ - 1 / (M : ℝ)) ^ #Γ * (Fintype.card G : ℝ) ≤ #(angleBohrFinset Γ σ) := by
    filter_upwards [Filter.eventually_gt_atTop ⌈σ⁻¹⌉₊] with M hM_gt
    have hM_pos : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hM_gt
    have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    have hMσ : 1 < (M : ℝ) * σ := by
      have hlt : σ⁻¹ < (M : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr hM_gt)
      rw [← one_div, div_lt_iff₀ hσ0] at hlt; linarith
    let B : (Γ → Fin M) → Finset G := fun α ↦ Finset.univ.filter fun x ↦
      ∀ γ : Γ, Real.distInt (Circle.unitAngle (γ.val.toCircle x) - ((α γ).val : ℝ) / M) ≤ σ / 2
    let S : G → Γ → Finset (Fin M) := fun x γ ↦ Finset.univ.filter fun j : Fin M ↦
      Real.distInt (Circle.unitAngle (γ.val.toCircle x) - (j.val : ℝ) / M) ≤ σ / 2
    have hsum_eq : ∑ α : Γ → Fin M, (#(B α) : ℝ) = ∑ x : G, ∏ γ : Γ, (#(S x γ) : ℝ) := by
      have hnat : ∑ α : Γ → Fin M, #(B α) = ∑ x : G, ∏ γ : Γ, #(S x γ) := by
        calc ∑ α : Γ → Fin M, #(B α)
          _ = ∑ α : Γ → Fin M, ∑ x : G, if x ∈ B α then 1 else 0 :=
              Finset.sum_congr rfl fun α _ ↦ by simp
          _ = ∑ x : G, ∑ α : Γ → Fin M, if ∀ γ : Γ, α γ ∈ S x γ then 1 else 0 := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun α _ ↦ by simp [B, S]
          _ = ∑ x : G, ∏ γ : Γ, #(S x γ) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              have hprod := (Fintype.prod_sum
                (fun (γ : Γ) (j : Fin M) ↦ if j ∈ S x γ then (1 : ℕ) else 0)).symm
              have hleft : ∑ α : Γ → Fin M, (if ∀ γ : Γ, α γ ∈ S x γ then (1 : ℕ) else 0) =
                  ∑ α : Γ → Fin M, (∏ γ : Γ, if α γ ∈ S x γ then (1 : ℕ) else 0) := by
                refine Finset.sum_congr rfl fun α _ ↦ ?_
                by_cases h : ∀ γ : Γ, α γ ∈ S x γ
                · simp [h]
                · obtain ⟨γ₀, hγ₀⟩ := not_forall.mp h
                  rw [Finset.prod_eq_zero (Finset.mem_univ γ₀) (by simp [hγ₀])]
                  simp only [h, ↓reduceIte]
              rw [hleft, hprod]; exact Finset.prod_congr rfl fun γ _ ↦ by simp
      exact_mod_cast hnat
    have hsum_lb : (Fintype.card G : ℝ) * ((M : ℝ) * σ - 1) ^ #Γ ≤
        ∑ α : Γ → Fin M, (#(B α) : ℝ) := by
      rw [hsum_eq]
      calc (Fintype.card G : ℝ) * ((M : ℝ) * σ - 1) ^ #Γ
        _ = ∑ _x : G, ((M : ℝ) * σ - 1) ^ #Γ := by simp [mul_comm]
        _ ≤ ∑ x : G, ∏ γ : Γ, (#(S x γ) : ℝ) := Finset.sum_le_sum fun x _ ↦ by
            calc ((M : ℝ) * σ - 1) ^ #Γ
              _ = ∏ _γ : Γ, ((M : ℝ) * σ - 1) := by simp
              _ ≤ ∏ γ : Γ, (#(S x γ) : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ by linarith)
                  fun γ _ ↦ card_grid_good_ge hM_pos hσ1 hMσ (Circle.unitAngle (γ.val.toCircle x))
    have hmax : ∃ α₀ : Γ → Fin M,
        (Fintype.card G : ℝ) * (σ - 1 / (M : ℝ)) ^ #Γ ≤ (#(B α₀) : ℝ) := by
      have hcard_dom : (Fintype.card (Γ → Fin M) : ℝ) = (M : ℝ) ^ #Γ := by simp
      by_contra hcontra; push Not at hcontra
      have hlt_sum : ∑ α : Γ → Fin M, (#(B α) : ℝ) <
          ∑ _α : Γ → Fin M, (Fintype.card G : ℝ) * (σ - 1 / (M : ℝ)) ^ #Γ :=
        Finset.sum_lt_sum (fun α _ ↦ (hcontra α).le)
          ⟨fun _ ↦ ⟨0, hM_pos⟩, Finset.mem_univ _, hcontra _⟩
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_dom] at hlt_sum
      have heq : (M : ℝ) ^ #Γ * ((Fintype.card G : ℝ) * (σ - 1 / (M : ℝ)) ^ #Γ) =
          (Fintype.card G : ℝ) * ((M : ℝ) * σ - 1) ^ #Γ := by
        rw [mul_left_comm, ← mul_pow]; congr 2; field_simp [hM_real.ne']
      linarith
    obtain ⟨α₀, hα₀⟩ := hmax
    have hB_pos : 0 < #(B α₀) := by
      have h1 : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
      have h2 : 0 < σ - 1 / (M : ℝ) := by
        rw [sub_pos, div_lt_iff₀ hM_real]; exact mul_comm (M : ℝ) σ ▸ hMσ
      exact_mod_cast (mul_pos h1 (pow_pos h2 #Γ)).trans_le hα₀
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hB_pos
    have hcard_inj : #(B α₀) ≤ #(angleBohrFinset Γ σ) := by
      refine Finset.card_le_card_of_injOn (fun x ↦ x - x₀) (fun x hx ↦ ?_)
        (fun x₁ _ x₂ _ hsub ↦ sub_left_injective hsub)
      rw [Finset.mem_coe, mem_angleBohrFinset_iff]; intro γ hγ
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      rw [Finset.mem_filter] at hx₀
      have hdiv : Real.distInt (Circle.unitAngle (γ.toCircle (x - x₀))) =
          Real.distInt (Circle.unitAngle (γ.toCircle x) - Circle.unitAngle (γ.toCircle x₀)) := by
        rw [sub_eq_add_neg, map_add_eq_mul, map_neg_eq_inv, ← div_eq_mul_inv,
          Circle.distInt_unitAngle_div]
      rw [hdiv]
      have htri := Real.distInt_sub_le (Circle.unitAngle (γ.toCircle x))
        (((α₀ ⟨γ, hγ⟩).val : ℝ) / M) (Circle.unitAngle (γ.toCircle x₀))
      rw [Real.distInt_sub_comm (((α₀ ⟨γ, hγ⟩).val : ℝ) / M)] at htri
      linarith [hx.2 ⟨γ, hγ⟩, hx₀.2 ⟨γ, hγ⟩]
    linarith [(Nat.cast_le.mpr hcard_inj : (#(B α₀) : ℝ) ≤ #(angleBohrFinset Γ σ))]
  have htend : Filter.Tendsto (fun M : ℕ ↦ (σ - 1 / (M : ℝ)) ^ #Γ * (Fintype.card G : ℝ))
      Filter.atTop (nhds (σ ^ #Γ * (Fintype.card G : ℝ))) := by
    have hbase : Filter.Tendsto (fun M : ℕ ↦ σ - 1 / (M : ℝ)) Filter.atTop (nhds σ) := by
      have h := (tendsto_const_nhds (x := σ)).sub tendsto_one_div_atTop_nhds_zero_nat
      rwa [sub_zero] at h
    exact (hbase.pow #Γ).mul tendsto_const_nhds
  exact le_of_tendsto htend hbound_M

end AngleBohr

/-! ### Weighted Finite Hoeffding Concentration and Wrapper Approximation -/

section WeightedHoeffding

private lemma weighted_avg_exp_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i = 1)
    (g : ι → ℝ) (hg_zero : ∑ i : ι, w i * g i = 0)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i : ι, |g i| ≤ C) (lam : ℝ) :
    ∑ i : ι, w i * Real.exp (lam * g i) ≤ Real.exp (lam ^ 2 * C ^ 2 / 2) := by
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · have hg0 : ∀ i : ι, g i = 0 := fun i ↦ abs_nonpos_iff.mp (hbound i)
    calc ∑ i : ι, w i * Real.exp (lam * g i)
      _ = ∑ i : ι, w i := Finset.sum_congr rfl fun i _ ↦ by simp [hg0 i]
      _ = 1 := hw_sum
      _ ≤ Real.exp (lam ^ 2 * 0 ^ 2 / 2) := by simp
  · have hpt : ∀ i : ι, Real.exp (lam * g i) ≤
        ((C + g i) / (2 * C)) * Real.exp (lam * C) +
          ((C - g i) / (2 * C)) * Real.exp (-(lam * C)) := fun i ↦ by
      have hab := abs_le.mp (hbound i)
      have ha : 0 ≤ (C + g i) / (2 * C) := div_nonneg (by linarith) (by linarith)
      have hb : 0 ≤ (C - g i) / (2 * C) := div_nonneg (by linarith) (by linarith)
      have hab1 : (C + g i) / (2 * C) + (C - g i) / (2 * C) = 1 := by
        field_simp [hC_pos.ne']; ring
      have hid : ((C + g i) / (2 * C)) • (lam * C) +
          ((C - g i) / (2 * C)) • (-(lam * C)) = lam * g i := by
        simp only [smul_eq_mul]; field_simp [hC_pos.ne']; ring
      have hconv := convexOn_exp.2 (Set.mem_univ (lam * C)) (Set.mem_univ (-(lam * C))) ha hb hab1
      rw [hid] at hconv; simpa only [smul_eq_mul] using hconv
    have hlin : ∀ s : ℝ, ∑ i : ι, w i * ((C + s * g i) / (2 * C)) = 1 / 2 := fun s ↦ by
      have hs : ∑ i : ι, w i * ((C + s * g i) / (2 * C)) =
          (C * (∑ i : ι, w i) + s * ∑ i : ι, w i * g i) / (2 * C) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hs, hw_sum, hg_zero, mul_one, mul_zero, add_zero]; field_simp [hC_pos.ne']
    have h1 := hlin 1
    have h2 := hlin (-1)
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at h1 h2
    calc ∑ i : ι, w i * Real.exp (lam * g i)
      _ ≤ ∑ i : ι, w i * (((C + g i) / (2 * C)) * Real.exp (lam * C) +
          ((C - g i) / (2 * C)) * Real.exp (-(lam * C))) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpt i) (hw i)
      _ = (∑ i : ι, w i * ((C + g i) / (2 * C))) * Real.exp (lam * C) +
          (∑ i : ι, w i * ((C - g i) / (2 * C))) * Real.exp (-(lam * C)) := by
          simp_rw [mul_add, ← mul_assoc]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      _ = (Real.exp (lam * C) + Real.exp (-(lam * C))) / 2 := by rw [h1, h2]; ring
      _ ≤ Real.exp ((lam * C) ^ 2 / 2) := NormedSpace.JohnsonSzankowski.cosh_le_exp_half_sq _
      _ = Real.exp (lam ^ 2 * C ^ 2 / 2) := by ring_nf

private lemma weighted_prod_exp_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i = 1)
    (d₀ : ℕ) (g : ι → ℝ) (hg_zero : ∑ i : ι, w i * g i = 0)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i : ι, |g i| ≤ C) (lam : ℝ) :
    ∑ ω : Fin d₀ → ι, (∏ k : Fin d₀, w (ω k)) * Real.exp (lam * ∑ k : Fin d₀, g (ω k)) ≤
      Real.exp ((d₀ : ℝ) * lam ^ 2 * C ^ 2 / 2) := by
  have hexp_prod : ∀ ω : Fin d₀ → ι,
      (∏ k : Fin d₀, w (ω k)) * Real.exp (lam * ∑ k : Fin d₀, g (ω k)) =
        ∏ k : Fin d₀, (w (ω k) * Real.exp (lam * g (ω k))) := fun ω ↦ by
    rw [Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun ω _ ↦ hexp_prod ω,
    ← Fintype.prod_sum (fun (_ : Fin d₀) (i : ι) ↦ w i * Real.exp (lam * g i))]
  have hfactor := weighted_avg_exp_le w hw hw_sum g hg_zero hC hbound lam
  have hnn : 0 ≤ ∑ i : ι, w i * Real.exp (lam * g i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (Real.exp_pos _).le
  calc ∏ _k : Fin d₀, ∑ i : ι, w i * Real.exp (lam * g i)
    _ = (∑ i : ι, w i * Real.exp (lam * g i)) ^ d₀ := by simp
    _ ≤ (Real.exp (lam ^ 2 * C ^ 2 / 2)) ^ d₀ := pow_le_pow_left₀ hnn hfactor d₀
    _ = Real.exp ((d₀ : ℝ) * lam ^ 2 * C ^ 2 / 2) := by rw [← Real.exp_natCast_mul]; congr 1; ring

/-- **Weighted finite Hoeffding tail concentration**: given probability weights `w : ι → ℝ` and a
bounded zero-mean family `h : G → ι → ℝ` (`|h x i| ≤ C`), for any `d₀ ≥ 1` and `t > 0` there
exists `ω : Fin d₀ → ι` whose empirical average exceeds `t` on at most
`2 * exp (-d₀ * t^2 / (2 * C^2)) * |G|` points. -/
theorem exists_weighted_hoeffding_fourier_approx {G ι : Type*} [Fintype G] [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i = 1)
    (h : G → ι → ℝ) (hzero : ∀ x : G, ∑ i : ι, w i * h x i = 0)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x : G, ∀ i : ι, |h x i| ≤ C)
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀) {t : ℝ} (ht : 0 < t) :
    ∃ ω : Fin d₀ → ι,
      (#(Finset.univ.filter fun x : G ↦ t < |∑ k : Fin d₀, h x (ω k)| / d₀) : ℝ) ≤
        2 * Real.exp (-((d₀ : ℝ) * t ^ 2 / (2 * C ^ 2))) * (Fintype.card G : ℝ) := by
  have hd₀_pos : (0 : ℝ) < d₀ := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hd₀)
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · obtain ⟨i₀, _⟩ : (Finset.univ : Finset ι).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty; simp [hempty] at hw_sum
    refine ⟨fun _ ↦ i₀, ?_⟩
    have hfilt : (Finset.univ.filter fun x : G ↦ t < |∑ _k : Fin d₀, h x i₀| / d₀) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      have hsum0 : ∑ _k : Fin d₀, h x i₀ = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ abs_nonpos_iff.mp (hbound x i₀)
      rw [Finset.mem_filter, hsum0, abs_zero, zero_div] at hx; linarith
    rw [hfilt, Finset.card_empty, Nat.cast_zero]; positivity
  · let lam : ℝ := t / C ^ 2
    have hlam_pos : 0 < lam := div_pos ht (sq_pos_of_pos hC_pos)
    let bad : (Fin d₀ → ι) → Finset G := fun ω ↦
      Finset.univ.filter fun x : G ↦ t < |∑ k : Fin d₀, h x (ω k)| / d₀
    let B : ℝ := 2 * Real.exp (-((d₀ : ℝ) * t ^ 2 / (2 * C ^ 2))) * (Fintype.card G : ℝ)
    have hind : ∀ (x : G) (ω : Fin d₀ → ι), x ∈ bad ω →
        (1 : ℝ) ≤ Real.exp (-lam * (d₀ : ℝ) * t) *
          (Real.exp (lam * ∑ k : Fin d₀, h x (ω k)) +
            Real.exp ((-lam) * ∑ k : Fin d₀, h x (ω k))) := fun x ω hx ↦ by
      let S : ℝ := ∑ k : Fin d₀, h x (ω k)
      have hlt : (d₀ : ℝ) * t < |S| := by
        have := (Finset.mem_filter.mp hx).2; rwa [lt_div_iff₀ hd₀_pos, mul_comm] at this
      have h_or : Real.exp (lam * (d₀ : ℝ) * t) ≤
          Real.exp (lam * S) + Real.exp ((-lam) * S) := by
        rcases le_total 0 S with hS | hS
        · rw [abs_of_nonneg hS] at hlt
          have hle : Real.exp (lam * (d₀ : ℝ) * t) ≤ Real.exp (lam * S) :=
            Real.exp_le_exp.mpr (by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlt.le hlam_pos.le)
          linarith [(Real.exp_pos ((-lam) * S)).le]
        · rw [abs_of_nonpos hS] at hlt
          have hle : Real.exp (lam * (d₀ : ℝ) * t) ≤ Real.exp ((-lam) * S) :=
            Real.exp_le_exp.mpr (by nlinarith)
          linarith [(Real.exp_pos (lam * S)).le]
      calc (1 : ℝ) = Real.exp (-lam * (d₀ : ℝ) * t) * Real.exp (lam * (d₀ : ℝ) * t) := by
            rw [← Real.exp_add]; simp
        _ ≤ Real.exp (-lam * (d₀ : ℝ) * t) * (Real.exp (lam * S) + Real.exp ((-lam) * S)) :=
            mul_le_mul_of_nonneg_left h_or (Real.exp_pos _).le
    let p : (Fin d₀ → ι) → ℝ := fun ω ↦ ∏ k : Fin d₀, w (ω k)
    have hp_nonneg : ∀ ω, 0 ≤ p ω := fun ω ↦ Finset.prod_nonneg fun k _ ↦ hw (ω k)
    have hp_sum : ∑ ω : Fin d₀ → ι, p ω = 1 := by
      simpa [p, hw_sum] using (Fintype.prod_sum (fun (_ : Fin d₀) (i : ι) ↦ w i)).symm
    have hexp_eq : Real.exp (-lam * (d₀ : ℝ) * t) *
        (2 * Real.exp ((d₀ : ℝ) * lam ^ 2 * C ^ 2 / 2)) =
        2 * Real.exp (-((d₀ : ℝ) * t ^ 2 / (2 * C ^ 2))) := by
      have harg : -lam * (d₀ : ℝ) * t + (d₀ : ℝ) * lam ^ 2 * C ^ 2 / 2 =
          -((d₀ : ℝ) * t ^ 2 / (2 * C ^ 2)) := by dsimp [lam]; field_simp [hC_pos.ne']; ring
      rw [mul_left_comm, ← Real.exp_add, harg]
    have havg : ∑ ω : Fin d₀ → ι, p ω * (#(bad ω) : ℝ) ≤ B := by
      have hcard_le : ∀ ω, (#(bad ω) : ℝ) ≤
          ∑ x : G, Real.exp (-lam * (d₀ : ℝ) * t) *
            (Real.exp (lam * ∑ k : Fin d₀, h x (ω k)) +
              Real.exp ((-lam) * ∑ k : Fin d₀, h x (ω k))) := fun ω ↦
        (calc (#(bad ω) : ℝ) = ∑ _x ∈ bad ω, (1 : ℝ) := by simp
          _ ≤ ∑ x ∈ bad ω, Real.exp (-lam * (d₀ : ℝ) * t) *
                (Real.exp (lam * ∑ k : Fin d₀, h x (ω k)) +
                  Real.exp ((-lam) * ∑ k : Fin d₀, h x (ω k))) :=
              Finset.sum_le_sum fun x hx ↦ hind x ω hx).trans
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)
      calc ∑ ω : Fin d₀ → ι, p ω * (#(bad ω) : ℝ)
        _ ≤ ∑ ω : Fin d₀ → ι, p ω * ∑ x : G, Real.exp (-lam * (d₀ : ℝ) * t) *
              (Real.exp (lam * ∑ k : Fin d₀, h x (ω k)) +
                Real.exp ((-lam) * ∑ k : Fin d₀, h x (ω k))) :=
            Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hcard_le ω) (hp_nonneg ω)
        _ = ∑ x : G, Real.exp (-lam * (d₀ : ℝ) * t) *
              ((∑ ω : Fin d₀ → ι, p ω * Real.exp (lam * ∑ k : Fin d₀, h x (ω k))) +
                (∑ ω : Fin d₀ → ι, p ω * Real.exp ((-lam) * ∑ k : Fin d₀, h x (ω k)))) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun ω _ ↦ by ring
        _ ≤ ∑ _x : G, Real.exp (-lam * (d₀ : ℝ) * t) *
              (2 * Real.exp ((d₀ : ℝ) * lam ^ 2 * C ^ 2 / 2)) := by
            refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            have h1 := weighted_prod_exp_le w hw hw_sum d₀ (h x) (hzero x) hC (hbound x) lam
            have h2 := weighted_prod_exp_le w hw hw_sum d₀ (h x) (hzero x) hC (hbound x) (-lam)
            rw [show (d₀ : ℝ) * (-lam) ^ 2 * C ^ 2 / 2 =
              (d₀ : ℝ) * lam ^ 2 * C ^ 2 / 2 by ring] at h2; linarith
        _ = B := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hexp_eq]; dsimp [B]; ring
    by_contra hcontra; push Not at hcontra
    have hex_pos : ∃ ω₀ : Fin d₀ → ι, 0 < p ω₀ := by
      by_contra hno; push Not at hno
      have hp0 : ∀ ω, p ω = 0 := fun ω ↦ le_antisymm (hno ω) (hp_nonneg ω)
      simp [hp0] at hp_sum
    obtain ⟨ω₀, hω₀⟩ := hex_pos
    have hlt_sum := Finset.sum_lt_sum
      (fun ω _ ↦ mul_le_mul_of_nonneg_left (hcontra ω).le (hp_nonneg ω))
      ⟨ω₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hcontra ω₀) hω₀⟩
    have hsum_B : ∑ ω : Fin d₀ → ι, p ω * B = B := by rw [← Finset.sum_mul, hp_sum, one_mul]
    rw [hsum_B] at hlt_sum; linarith

end WeightedHoeffding

section WrapperApprox

private lemma exists_nontrivial_addChar {G : Type*} [AddCommGroup G] [Finite G] [Nontrivial G] :
    ∃ γ : AddChar G ℂ, γ ≠ 0 := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne G
  obtain ⟨γ, hγ⟩ := AddChar.exists_apply_ne_zero.mpr (sub_ne_zero.mpr hxy)
  exact ⟨γ, fun h0 ↦ hγ (h0 ▸ AddChar.zero_apply _)⟩

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nontrivial G]

/-- **Arc-wrapper level-set approximation lemma**: given `f : G → ℝ`, `0 < τ < 1`, and `q > 2`,
there exist `1 ≤ d ≤ 2 * q / τ^2`, `d` pairwise distinct nontrivial characters `γ_1, ..., γ_d`,
a circle partition `P : Circle.ArcPartition τ`, and an exceptional set `Z` with
`|Z| ≤ exp (-q) * |G|` such that every level set `{x ∉ Z | ℓ₁ + δ ≤ f x ≤ ℓ₂ - δ}` is sandwiched
by a `(τ, d)`-wrapper on `G \ Z`, with `δ = 20 * ‖f‖_A * τ`. -/
theorem exists_arcWrapper_approx (f : G → ℝ) {τ q : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hq : 2 < q) :
    ∃ (d : ℕ) (γ : Fin d → AddChar G ℂ) (P : Circle.ArcPartition τ) (Z : Finset G),
      1 ≤ d ∧ (d : ℝ) ≤ 2 * q / τ ^ 2 ∧
      Function.Injective γ ∧ (∀ j : Fin d, γ j ≠ 0) ∧
      (#Z : ℝ) ≤ Real.exp (-q) * (Fintype.card G : ℝ) ∧
      ∀ ⦃ℓ₁ ℓ₂ : ℝ⦄, 0 ≤ ℓ₁ → ℓ₁ < ℓ₂ →
        ∃ X : Finset (Fin d → Fin P.r),
          let δ : ℝ := 20 * spectralNorm (fun x ↦ (f x : ℂ)) * τ
          {x ∈ Finset.univ \ Z | ℓ₁ + δ ≤ f x ∧ f x ≤ ℓ₂ - δ} ⊆
            (X.biUnion fun v ↦ arcBohrCell γ (fun _ ↦ P) v) \ Z ∧
          (X.biUnion fun v ↦ arcBohrCell γ (fun _ ↦ P) v) \ Z ⊆
            {x ∈ Finset.univ \ Z | ℓ₁ - δ ≤ f x ∧ f x ≤ ℓ₂ + δ} := by
  let F : G → ℂ := fun x ↦ (f x : ℂ)
  let δ : ℝ := 20 * spectralNorm F * τ
  let P : Circle.ArcPartition τ := Circle.ArcPartition.ofMesh hτ0
  let ι := {χ : AddChar G ℂ // χ ≠ 0}
  let S : ℝ := ∑ χ : ι, ‖fourierTransform F χ.val‖
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS_le : S ≤ spectralNorm F := by
    rw [spectralNorm_def]
    calc S = ∑ χ ∈ Finset.univ.image (Subtype.val : ι → AddChar G ℂ), ‖fourierTransform F χ‖ := by
          rw [Finset.sum_image (fun _ _ _ _ hab ↦ Subtype.val_injective hab)]
      _ ≤ ∑ χ : AddChar G ℂ, ‖fourierTransform F χ‖ :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _
  have hδ_nonneg : 0 ≤ δ := mul_nonneg (mul_nonneg (by norm_num) (spectralNorm_nonneg F)) hτ0.le
  have hτsq : τ ^ 2 < 1 := pow_lt_one₀ hτ0.le hτ1 two_ne_zero
  have hτsq_pos : 0 < τ ^ 2 := sq_pos_of_pos hτ0
  have hq_ratio : (1 : ℝ) ≤ 2 * q / τ ^ 2 := (le_div_iff₀ hτsq_pos).mpr (by linarith)
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · obtain ⟨γ₀, hγ₀⟩ := exists_nontrivial_addChar (G := G)
    refine ⟨1, fun _ ↦ γ₀, P, ∅, le_rfl, by simpa using hq_ratio,
      fun i j _ ↦ Fin.ext (by omega), fun _ ↦ hγ₀,
      by simp only [Finset.card_empty, Nat.cast_zero]; positivity, ?_⟩
    intro ℓ₁ ℓ₂ _ _
    let c₀ : ℝ := (fourierTransform F 0).re
    have hf_const : ∀ x : G, f x = c₀ := fun x ↦ by
      have hinv := congrFun (invFourierTransform_fourierTransform F) x
      rw [invFourierTransform_apply,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : AddChar G ℂ)),
        AddChar.zero_apply, mul_one] at hinv
      have hsum_zero : ∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ),
          fourierTransform F χ * χ x = 0 := Finset.sum_eq_zero fun χ hχ ↦ by
        have hle_S : ‖fourierTransform F χ‖ ≤ S := by
          dsimp [S]
          exact Finset.single_le_sum (f := fun ψ : ι ↦ ‖fourierTransform F ψ.val‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (⟨χ, (Finset.mem_erase.mp hχ).1⟩ : ι))
        have hnorm0 : ‖fourierTransform F χ‖ = 0 :=
          le_antisymm (hle_S.trans hS0.symm.le) (norm_nonneg _)
        rw [norm_eq_zero.mp hnorm0, zero_mul]
      rw [hsum_zero, add_zero] at hinv; simpa [F, c₀] using (congrArg Complex.re hinv).symm
    by_cases hc : ℓ₁ + δ ≤ c₀ ∧ c₀ ≤ ℓ₂ - δ
    · refine ⟨Finset.univ, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rw [Finset.mem_sdiff, biUnion_arcBohrCell_univ]
        exact ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩, ?_⟩
        rw [hf_const x]; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    · refine ⟨∅, fun x hx ↦ False.elim (hc ?_), by simp⟩
      have hfx := (Finset.mem_filter.mp hx).2; rwa [hf_const x] at hfx
  · have hq_ratio4 : 4 < 2 * q / τ ^ 2 := (lt_div_iff₀ hτsq_pos).mpr (by nlinarith)
    let d₀ : ℕ := ⌊2 * q / τ ^ 2⌋₊
    have hd₀_ge4 : 4 ≤ d₀ := Nat.le_floor hq_ratio4.le
    have hd₀_ge1 : 1 ≤ d₀ := by omega
    have hd₀_pos : (0 : ℝ) < d₀ := Nat.cast_pos.mpr (by omega)
    have hd₀_le : (d₀ : ℝ) ≤ 2 * q / τ ^ 2 := Nat.floor_le (by positivity)
    have hd₀_gt : 3 * q / (2 * τ ^ 2) ≤ (d₀ : ℝ) := by
      have h1 : 2 * q / τ ^ 2 < (d₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : 1 ≤ q / (2 * τ ^ 2) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
      have hsplit : 3 * q / (2 * τ ^ 2) = 2 * q / τ ^ 2 - q / (2 * τ ^ 2) := by ring
      linarith
    let w : ι → ℝ := fun χ ↦ ‖fourierTransform F χ.val‖ / S
    have hw_nonneg : ∀ χ : ι, 0 ≤ w χ := fun χ ↦ div_nonneg (norm_nonneg _) hS_pos.le
    have hw_sum : ∑ χ : ι, w χ = 1 := by simp only [w, ← Finset.sum_div]; exact div_self hS_pos.ne'
    let aCoeff : ι → ℂ := fun χ ↦ fourierTransform F χ.val / (‖fourierTransform F χ.val‖ : ℂ)
    have ha_norm : ∀ χ : ι, ‖aCoeff χ‖ ≤ 1 := fun χ ↦ by
      dsimp [aCoeff]; by_cases hz : ‖fourierTransform F χ.val‖ = 0
      · rw [hz]; simp
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
          div_self hz]
    let c₀ : ℝ := (fourierTransform F 0).re
    let u : G → ι → ℝ := fun x χ ↦ S * (aCoeff χ * χ.val x).re
    have hu_bound : ∀ x : G, ∀ χ : ι, |u x χ| ≤ S := fun x χ ↦ by
      dsimp [u]; rw [abs_mul, abs_of_nonneg hS_pos.le]
      have hre : |(aCoeff χ * χ.val x).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (by
        rw [norm_mul, χ.val.norm_apply, mul_one]; exact ha_norm χ)
      nlinarith
    have hwu_sum : ∀ x : G, ∑ χ : ι, w χ * u x χ = f x - c₀ := fun x ↦ by
      have hterm : ∀ χ : ι, w χ * u x χ = (fourierTransform F χ.val * χ.val x).re := fun χ ↦ by
        dsimp [w, u, aCoeff]
        have h1 : (‖fourierTransform F χ.val‖ / S) *
            (S * (fourierTransform F χ.val / (‖fourierTransform F χ.val‖ : ℂ) * χ.val x).re) =
            ‖fourierTransform F χ.val‖ *
              (fourierTransform F χ.val / (‖fourierTransform F χ.val‖ : ℂ) * χ.val x).re := by
          field_simp [hS_pos.ne']
        rw [h1]; by_cases hz : ‖fourierTransform F χ.val‖ = 0
        · rw [hz, zero_mul, norm_eq_zero.mp hz, zero_mul, Complex.zero_re]
        · have hre_mul : ‖fourierTransform F χ.val‖ *
              (fourierTransform F χ.val / (‖fourierTransform F χ.val‖ : ℂ) * χ.val x).re =
              ((‖fourierTransform F χ.val‖ : ℂ) *
                (fourierTransform F χ.val / (‖fourierTransform F χ.val‖ : ℂ) * χ.val x)).re := by
            simp [Complex.mul_re]
          rw [hre_mul]; congr 1
          have hnz : (‖fourierTransform F χ.val‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
          field_simp [hnz]
      simp_rw [hterm]
      have hinv := congrFun (invFourierTransform_fourierTransform F) x
      rw [invFourierTransform_apply,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : AddChar G ℂ)),
        AddChar.zero_apply, mul_one] at hinv
      have hre_inv : f x = c₀ + (∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ),
          fourierTransform F χ * χ x).re := by
        simpa [F, c₀] using (congrArg Complex.re hinv).symm
      have hsum_equiv : ∑ χ : ι, (fourierTransform F χ.val * χ.val x).re =
          (∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ), fourierTransform F χ * χ x).re := by
        rw [Complex.re_sum]
        exact Finset.sum_bij (fun χ _ ↦ χ.val)
          (fun χ _ ↦ Finset.mem_erase.mpr ⟨χ.property, Finset.mem_univ _⟩)
          (fun _ _ _ _ hab ↦ Subtype.ext hab)
          (fun χ hχ ↦ ⟨⟨χ, (Finset.mem_erase.mp hχ).1⟩, Finset.mem_univ _, rfl⟩)
          fun _ _ ↦ rfl
      rw [hsum_equiv]; linarith
    have hfx_bound : ∀ x : G, |f x - c₀| ≤ S := fun x ↦ by
      rw [← hwu_sum x]
      calc |∑ χ : ι, w χ * u x χ| ≤ ∑ χ : ι, |w χ * u x χ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ χ : ι, w χ * S := Finset.sum_le_sum fun χ _ ↦ by
            rw [abs_mul, abs_of_nonneg (hw_nonneg χ)]
            exact mul_le_mul_of_nonneg_left (hu_bound x χ) (hw_nonneg χ)
        _ = S := by rw [← Finset.sum_mul, hw_sum, one_mul]
    let hfun : G → ι → ℝ := fun x χ ↦ u x χ - (f x - c₀)
    have hh_zero : ∀ x : G, ∑ χ : ι, w χ * hfun x χ = 0 := fun x ↦ by
      simp only [hfun, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul,
        hwu_sum x, sub_self]
    have hh_bound : ∀ x : G, ∀ χ : ι, |hfun x χ| ≤ 2 * S := fun x χ ↦
      (abs_sub _ _).trans (by linarith [hu_bound x χ, hfx_bound x])
    let t : ℝ := 3 * S * τ
    have ht_pos : 0 < t := by positivity
    obtain ⟨ω, hω⟩ := exists_weighted_hoeffding_fourier_approx w hw_nonneg hw_sum hfun hh_zero
      (C := 2 * S) (by positivity) hh_bound hd₀_ge1 (t := t) ht_pos
    let Z : Finset G := Finset.univ.filter fun x : G ↦ t < |∑ k : Fin d₀, hfun x (ω k)| / d₀
    have hZ_card : (#Z : ℝ) ≤ Real.exp (-q) * (Fintype.card G : ℝ) := by
      have harg_le : Real.log 2 - (d₀ : ℝ) * t ^ 2 / (2 * (2 * S) ^ 2) ≤ -q := by
        have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
        have heq : (d₀ : ℝ) * t ^ 2 / (2 * (2 * S) ^ 2) = (9 / 8 : ℝ) * ((d₀ : ℝ) * τ ^ 2) := by
          dsimp [t]; field_simp [hS_pos.ne']; ring
        have h1 : (3 / 2 : ℝ) * q ≤ (d₀ : ℝ) * τ ^ 2 :=
          calc (3 / 2 : ℝ) * q = (3 * q / (2 * τ ^ 2)) * τ ^ 2 := by field_simp [hτsq_pos.ne']
            _ ≤ (d₀ : ℝ) * τ ^ 2 := mul_le_mul_of_nonneg_right hd₀_gt hτsq_pos.le
        linarith
      have hexp_le : 2 * Real.exp (-((d₀ : ℝ) * t ^ 2 / (2 * (2 * S) ^ 2))) ≤ Real.exp (-q) := by
        conv_lhs => arg 1; rw [← Real.exp_log two_pos]
        rw [← Real.exp_add, ← sub_eq_add_neg]; exact Real.exp_le_exp.mpr harg_le
      calc (#Z : ℝ) ≤ 2 * Real.exp (-((d₀ : ℝ) * t ^ 2 / (2 * (2 * S) ^ 2))) *
            (Fintype.card G : ℝ) := hω
        _ ≤ Real.exp (-q) * (Fintype.card G : ℝ) :=
            mul_le_mul_of_nonneg_right hexp_le (Nat.cast_nonneg _)
    let Γ_set : Finset ι := Finset.univ.image ω
    have hΓ_pos : 0 < #Γ_set :=
      Finset.card_pos.mpr ⟨ω ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    let d : ℕ := #Γ_set
    let e : Γ_set ≃ Fin d := (Fintype.equivFin Γ_set).trans (finCongr (Fintype.card_coe Γ_set))
    let γ : Fin d → AddChar G ℂ := fun j ↦ (e.symm j).val.val
    let mult : Fin d → ℕ := fun j ↦ #(Finset.univ.filter fun k : Fin d₀ ↦ ω k = (e.symm j).val)
    have hmult_sum : ∑ j : Fin d, (mult j : ℝ) = d₀ := by
      have hnat : ∑ j : Fin d, mult j = d₀ := by
        rw [← Fintype.card_fin d₀, ← Finset.card_univ,
          Finset.card_eq_sum_card_fiberwise (f := ω) (s := Finset.univ) (t := Γ_set)
            fun k _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ k)]
        refine (Fintype.sum_equiv e.symm _
          (fun x ↦ #(Finset.univ.filter fun k : Fin d₀ ↦ ω k = x.val)) (fun _ ↦ rfl)).trans ?_
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach Γ_set (fun x ↦ #(Finset.univ.filter fun k : Fin d₀ ↦ ω k = x))
      exact_mod_cast hnat
    let approx : G → ℝ := fun x ↦ c₀ + (∑ k : Fin d₀, u x (ω k)) / d₀
    have happrox_sub : ∀ x : G, approx x - f x = (∑ k : Fin d₀, hfun x (ω k)) / d₀ := fun x ↦ by
      dsimp [approx, hfun]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hd₀_pos.ne']; ring
    have happrox_group : ∀ x : G,
        approx x = c₀ + ∑ j : Fin d, ((mult j : ℝ) / d₀) * u x (e.symm j).val := fun x ↦ by
      dsimp [approx]; congr 1
      have hfib : ∑ k : Fin d₀, u x (ω k) = ∑ j : Fin d, (mult j : ℝ) * u x (e.symm j).val := by
        calc ∑ k : Fin d₀, u x (ω k)
          _ = ∑ y ∈ Γ_set, ∑ k ∈ Finset.univ.filter (fun k : Fin d₀ ↦ ω k = y), u x (ω k) :=
              (Finset.sum_fiberwise_of_maps_to
                (fun k _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ k)) _).symm
          _ = ∑ y ∈ Γ_set, #(Finset.univ.filter fun k : Fin d₀ ↦ ω k = y) * u x y :=
              Finset.sum_congr rfl fun y _ ↦ by
                rw [Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2],
                  Finset.sum_const, nsmul_eq_mul]
          _ = ∑ j : Fin d, (mult j : ℝ) * u x (e.symm j).val := by
              symm; refine (Fintype.sum_equiv e.symm _ (fun y : Γ_set ↦
                (#(Finset.univ.filter fun k : Fin d₀ ↦ ω k = y.val) : ℝ) * u x y.val)
                (fun _ ↦ rfl)).trans ?_
              rw [Finset.univ_eq_attach]; exact Finset.sum_attach Γ_set
                (fun y ↦ (#(Finset.univ.filter fun k : Fin d₀ ↦ ω k = y) : ℝ) * u x y)
      rw [hfib, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    let centerVal : (Fin d → Fin P.r) → ℝ := fun v ↦ c₀ +
      ∑ j : Fin d, ((mult j : ℝ) / d₀) * (S * (aCoeff (e.symm j).val * (P.midpoint (v j) : ℂ)).re)
    have hcell_err : ∀ (v : Fin d → Fin P.r) (x : G),
        x ∈ arcBohrCell γ (fun _ ↦ P) v → x ∉ Z → |f x - centerVal v| ≤ δ := fun v x hxv hxZ ↦ by
      have happrox_err : |f x - approx x| ≤ t := by
        rw [abs_sub_comm, happrox_sub]
        by_contra hlt; push Not at hlt; rw [abs_div, Nat.abs_cast] at hlt
        exact hxZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      have hcenter_err : |approx x - centerVal v| ≤ S * Real.pi * τ := by
        rw [happrox_group x]; dsimp [centerVal]
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        calc |∑ j : Fin d, (((mult j : ℝ) / d₀) * u x (e.symm j).val -
              ((mult j : ℝ) / d₀) * (S * (aCoeff (e.symm j).val * (P.midpoint (v j) : ℂ)).re))|
          _ ≤ ∑ j : Fin d, |((mult j : ℝ) / d₀) * u x (e.symm j).val -
              ((mult j : ℝ) / d₀) * (S * (aCoeff (e.symm j).val * (P.midpoint (v j) : ℂ)).re)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin d, ((mult j : ℝ) / d₀) * (S * (Real.pi * τ)) :=
              Finset.sum_le_sum fun j _ ↦ by
                have hmid := P.norm_sub_midpoint_le ((mem_arcBohrCell_iff.mp hxv) j)
                rw [coe_toCircle] at hmid
                have hterm_eq : ((mult j : ℝ) / d₀) * u x (e.symm j).val -
                    ((mult j : ℝ) / d₀) * (S * (aCoeff (e.symm j).val * (P.midpoint
                        (v j) : ℂ)).re) =
                    ((mult j : ℝ) / d₀) * S *
                      (aCoeff (e.symm j).val * (γ j x - (P.midpoint (v j) : ℂ))).re := by
                  dsimp [u, γ]; rw [mul_sub, Complex.sub_re]; ring
                have hnonneg : 0 ≤ ((mult j : ℝ) / d₀) * S :=
                  mul_nonneg (div_nonneg (Nat.cast_nonneg _) hd₀_pos.le) hS_pos.le
                have hre_le : |(aCoeff (e.symm j).val * (γ j x - (P.midpoint (v j) : ℂ))).re| ≤
                    Real.pi * τ := (Complex.abs_re_le_norm _).trans (by
                  rw [norm_mul]
                  exact (mul_le_mul (ha_norm _) hmid (norm_nonneg _) zero_le_one).trans_eq
                    (one_mul _))
                rw [hterm_eq, abs_mul, abs_of_nonneg hnonneg]
                exact (mul_le_mul_of_nonneg_left hre_le hnonneg).trans_eq (by ring)
          _ = S * Real.pi * τ := by
              rw [← Finset.sum_mul, ← Finset.sum_div, hmult_sum, div_self hd₀_pos.ne', one_mul]
              ring
      have htot : t + S * Real.pi * τ ≤ δ := by
        have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
        have h1 : t + S * Real.pi * τ ≤ 7 * S * τ := by
          dsimp [t]; nlinarith [mul_nonneg hS_pos.le hτ0.le]
        have h2 : 7 * S * τ ≤ 20 * spectralNorm F * τ := by gcongr; linarith
        exact h1.trans h2
      exact (abs_sub_le _ _ _).trans (by linarith)
    refine ⟨d, γ, P, Z, hΓ_pos,
      (Nat.cast_le.mpr ((Finset.card_image_le).trans (by simp))).trans hd₀_le,
      fun _ _ hij ↦ e.symm.injective (Subtype.ext (Subtype.ext hij)),
      fun j ↦ (e.symm j).val.property, hZ_card, ?_⟩
    intro ℓ₁ ℓ₂ _ _
    let X : Finset (Fin d → Fin P.r) :=
      Finset.univ.filter fun v ↦ ℓ₁ ≤ centerVal v ∧ centerVal v ≤ ℓ₂
    refine ⟨X, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [Finset.mem_filter, Finset.mem_sdiff] at hx
      rcases hx with ⟨⟨_, hxZ⟩, hlo, hhi⟩
      choose v hv using fun j : Fin d ↦ (P.exists_mem_arc ((γ j).toCircle x))
      have hxv : x ∈ arcBohrCell γ (fun _ ↦ P) v := mem_arcBohrCell_iff.mpr hv
      have herr := abs_le.mp (hcell_err v x hxv hxZ)
      have hv_mem : v ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by linarith, by linarith⟩⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v, hv_mem, hxv⟩, hxZ⟩
    · rw [Finset.mem_sdiff, Finset.mem_biUnion] at hx
      rcases hx with ⟨⟨v, hv_mem, hxv⟩, hxZ⟩
      have hcv := (Finset.mem_filter.mp hv_mem).2
      have herr := abs_le.mp (hcell_err v x hxv hxZ)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxZ⟩, ⟨by linarith, by linarith⟩⟩

end WrapperApprox

/-! ### Non-Vacuity and Non-Tautology Witnesses on `ZMod 4` and `ZMod 5` -/

section Witnesses

private lemma zmod_four_one_apply_one :
    (zmodAddEquiv (1 : ZMod 4)) (1 : ZMod 4) = Complex.I := by
  rw [zmodAddEquiv_apply]
  change (zmod 4 ((1 : ℤ) : ZMod 4) ((1 : ℤ) : ZMod 4) : ℂ) = Complex.I
  rw [zmod_intCast, Circle.coe_exp, show ((2 * Real.pi * ((1 : ℤ) * (1 : ℤ) / (4 : ℕ)) : ℝ) : ℂ) *
    Complex.I = Real.pi / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]

private lemma zmod_four_one_apply_two :
    (zmodAddEquiv (1 : ZMod 4)) (2 : ZMod 4) = -1 := by
  rw [show (2 : ZMod 4) = 1 + 1 from rfl, map_add_eq_mul, zmod_four_one_apply_one]; simp

private lemma zmod_four_one_apply_three :
    (zmodAddEquiv (1 : ZMod 4)) (3 : ZMod 4) = -Complex.I := by
  rw [show (3 : ZMod 4) = 2 + 1 from rfl, map_add_eq_mul, zmod_four_one_apply_two,
    zmod_four_one_apply_one]; ring

/-- Non-vacuity and non-tautology witness on `ZMod 4`: in
`angleBohrFinset {zmodAddEquiv 1} (1 / 4)`, `1` belongs to the Bohr set whereas `2` does not,
and the cardinality bound holds strictly. -/
theorem exists_mem_and_notMem_angleBohrFinset_zmod_four :
    ∃ (Γ : Finset (AddChar (ZMod 4) ℂ)) (x y : ZMod 4),
      x ∈ angleBohrFinset Γ (1 / 4) ∧ y ∉ angleBohrFinset Γ (1 / 4) ∧
        (1 / 4 : ℝ) ^ #Γ * (Fintype.card (ZMod 4) : ℝ) < #(angleBohrFinset Γ (1 / 4)) := by
  let γ := zmodAddEquiv (1 : ZMod 4)
  have h1 : (1 : ZMod 4) ∈ angleBohrFinset {γ} (1 / 4) := by
    rw [mem_angleBohrFinset_iff]; intro ψ hψ; rw [Finset.mem_singleton.mp hψ]
    have harg : Circle.unitAngle (γ.toCircle (1 : ZMod 4)) = 1 / 4 := by
      rw [Circle.unitAngle_def, coe_toCircle, zmod_four_one_apply_one, Complex.arg_I]
      field_simp [Real.pi_ne_zero]; norm_num
    rw [harg]; exact (Real.distInt_le_abs_sub_int _ 0).trans (by norm_num)
  refine ⟨{γ}, 1, 2, h1, ?_, ?_⟩
  · rw [mem_angleBohrFinset_iff]; push Not; refine ⟨γ, Finset.mem_singleton_self _, ?_⟩
    have harg : Circle.unitAngle (γ.toCircle (2 : ZMod 4)) = 1 / 2 := by
      rw [Circle.unitAngle_def, coe_toCircle, zmod_four_one_apply_two, Complex.arg_neg_one]
      field_simp [Real.pi_ne_zero]
    have hround : round (1 / 2 : ℝ) = 1 := by rw [round_eq]; norm_num
    rw [harg, Real.distInt_def, hround]; norm_num
  · have hsub : ({0, 1} : Finset (ZMod 4)) ⊆ angleBohrFinset {γ} (1 / 4) := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact zero_mem_angleBohrFinset (by norm_num)
      · rw [Finset.mem_singleton.mp hx1]; exact h1
    have hcard_ge2 : (2 : ℕ) ≤ #(angleBohrFinset {γ} (1 / 4)) :=
      (by decide : (2 : ℕ) = #({0, 1} : Finset (ZMod 4))).trans_le (Finset.card_le_card hsub)
    have hcard_lt : (1 / 4 : ℝ) ^ #{γ} * (Fintype.card (ZMod 4) : ℝ) = 1 := by simp
    rw [hcard_lt]; exact_mod_cast (by omega : 1 < #(angleBohrFinset {γ} (1 / 4)))

/-- Non-vacuity and translation witness for `AddChar.IsArcWrapper` on `ZMod 4`: the subset `{0, 1}`
and its translate `{1, 2}` are both `(1 / 3, 1)`-wrappers. -/
theorem isArcWrapper_zmod_four_witness :
    IsArcWrapper (1 / 3) 1 ({0, 1} : Finset (ZMod 4)) ∧
      IsArcWrapper (1 / 3) 1 ({1, 2} : Finset (ZMod 4)) := by
  let τ : ℝ := 1 / 3
  have hτ0 : 0 < τ := by norm_num
  have hτ1 : τ < 1 := by norm_num
  let P : Circle.ArcPartition τ := Circle.ArcPartition.ofMesh hτ0
  have hr_eq : P.r = 3 := P.r_eq_ceil.trans (by
    rw [show τ⁻¹ = ((3 : ℕ) : ℝ) by norm_num [τ], Nat.ceil_natCast])
  let γ : Fin 1 → AddChar (ZMod 4) ℂ := fun _ ↦ zmodAddEquiv (1 : ZMod 4)
  have hγ : Function.Injective γ := fun i j _ ↦ Fin.ext (by omega)
  let j0 : Fin P.r := ⟨0, P.hr⟩
  let v0 : ∀ _j : Fin 1, Fin P.r := fun _ ↦ j0
  have hend0 : P.endpoints j0.castSucc = 0 := Circle.ArcPartition.ofMesh_endpoints_zero hτ0
  have hend1 : P.endpoints j0.succ = 1 / 3 := by
    have hstep := P.step_eq_of_lt j0 (by have : j0.val = 0 := rfl; omega)
    dsimp [τ] at hstep; linarith [hend0, hstep]
  have hcell : arcBohrCell γ (fun _ ↦ P) v0 = ({0, 1} : Finset (ZMod 4)) := by
    ext x; rw [mem_arcBohrCell_iff]
    have hmem0 : (γ 0).toCircle (0 : ZMod 4) ∈ P.arc j0 := by
      rw [Circle.ArcPartition.mem_arc_iff]
      exact ⟨0, ⟨by linarith [hend0], by linarith [hend1]⟩, by ext : 1; simp [γ]⟩
    have hmem1 : (γ 0).toCircle (1 : ZMod 4) ∈ P.arc j0 := by
      rw [Circle.ArcPartition.mem_arc_iff]
      refine ⟨1 / 4, ⟨by linarith [hend0], by linarith [hend1]⟩, ?_⟩
      ext : 1; rw [coe_toCircle, zmod_four_one_apply_one, Circle.coe_exp,
        show ((2 * Real.pi * (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.I =
          Real.pi / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
    have hnot2 : (γ 0).toCircle (2 : ZMod 4) ∉ P.arc j0 := fun hmem ↦ by
      obtain ⟨t, ht, htz⟩ := (Circle.ArcPartition.mem_arc_iff P j0 _).mp hmem
      rw [hend0, hend1] at ht
      have htzc : (Circle.exp (2 * Real.pi * t) : ℂ) = -1 := by
        have h1 := congrArg (fun z : Circle ↦ (z : ℂ)) htz
        rwa [coe_toCircle, zmod_four_one_apply_two] at h1
      have harg := Circle.arg_exp (x := 2 * Real.pi * t)
        (by nlinarith [Real.pi_pos, ht.1]) (by nlinarith [Real.pi_pos, ht.2])
      rw [htzc, Complex.arg_neg_one] at harg; nlinarith [Real.pi_pos, ht.2]
    have hnot3 : (γ 0).toCircle (3 : ZMod 4) ∉ P.arc j0 := fun hmem ↦ by
      obtain ⟨t, ht, htz⟩ := (Circle.ArcPartition.mem_arc_iff P j0 _).mp hmem
      rw [hend0, hend1] at ht
      have htzc : (Circle.exp (2 * Real.pi * t) : ℂ) = -Complex.I := by
        have h1 := congrArg (fun z : Circle ↦ (z : ℂ)) htz
        rwa [coe_toCircle, zmod_four_one_apply_three] at h1
      have harg := Circle.arg_exp (x := 2 * Real.pi * t)
        (by nlinarith [Real.pi_pos, ht.1]) (by nlinarith [Real.pi_pos, ht.2])
      rw [htzc, Complex.arg_neg_I] at harg; nlinarith [Real.pi_pos, ht.1]
    have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by revert x; decide
    rcases hcases with rfl | rfl | rfl | rfl
    · simpa [Fin.forall_fin_one] using hmem0
    · simpa [Fin.forall_fin_one] using hmem1
    · have hnotin : (2 : ZMod 4) ∉ ({0, 1} : Finset (ZMod 4)) := by decide
      simp only [hnotin, iff_false]; intro h; exact hnot2 (h 0)
    · have hnotin : (3 : ZMod 4) ∉ ({0, 1} : Finset (ZMod 4)) := by decide
      simp only [hnotin, iff_false]; intro h; exact hnot3 (h 0)
  have hW0 : IsArcWrapper (1 / 3) 1 ({0, 1} : Finset (ZMod 4)) := by
    have hsing : ({v0} : Finset (∀ _j : Fin 1, Fin P.r)).biUnion
        (fun v ↦ arcBohrCell γ (fun _ ↦ P) v) = ({0, 1} : Finset (ZMod 4)) := by
      rw [Finset.singleton_biUnion, hcell]
    rw [← hsing]; exact isArcWrapper_biUnion hτ0 hτ1 Nat.zero_lt_one γ hγ (fun _ ↦ P) {v0}
  have hvadd : (1 : ZMod 4) +ᵥ ({0, 1} : Finset (ZMod 4)) = {1, 2} := by decide
  exact ⟨hW0, hvadd ▸ hW0.vadd 1⟩

/-- Non-vacuity witness for `AddChar.exists_arcWrapper_approx` on `ZMod 5` with `f = 1_{0}`,
`τ = 1 / 2`, and `q = 3`, showing the exceptional set `Z` vanishes. -/
theorem exists_arcWrapper_approx_zmod_five_witness :
    let f : ZMod 5 → ℝ := fun x ↦ if x = 0 then 1 else 0
    ∃ (d : ℕ) (γ : Fin d → AddChar (ZMod 5) ℂ) (P : Circle.ArcPartition (1 / 2)),
      1 ≤ d ∧ (d : ℝ) ≤ 24 ∧ Function.Injective γ ∧ (∀ j : Fin d, γ j ≠ 0) ∧
      ∀ ⦃ℓ₁ ℓ₂ : ℝ⦄, 0 ≤ ℓ₁ → ℓ₁ < ℓ₂ →
        ∃ X : Finset (Fin d → Fin P.r),
          let δ : ℝ := 20 * spectralNorm (fun x ↦ (f x : ℂ)) * (1 / 2)
          {x ∈ (Finset.univ : Finset (ZMod 5)) | ℓ₁ + δ ≤ f x ∧ f x ≤ ℓ₂ - δ} ⊆
            X.biUnion (fun v ↦ arcBohrCell γ (fun _ ↦ P) v) ∧
          X.biUnion (fun v ↦ arcBohrCell γ (fun _ ↦ P) v) ⊆
            {x ∈ (Finset.univ : Finset (ZMod 5)) | ℓ₁ - δ ≤ f x ∧ f x ≤ ℓ₂ + δ} := by
  intro f
  have hnt : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
  obtain ⟨d, γ, P, Z, hd1, hd_le, hγ_inj, hγ_ne, hZ_le, happrox⟩ :=
    @exists_arcWrapper_approx (ZMod 5) _ _ _ hnt f (1 / 2) 3
      (by norm_num) (by norm_num) (by norm_num)
  have hexp3 : (8 : ℝ) < Real.exp 3 := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num)
      _ = Real.exp ((3 : ℕ) * 1) := (Real.exp_natCast_mul 3 1).symm
      _ = Real.exp 3 := by ring_nf
  have hZ_lt : (#Z : ℝ) < 1 := by
    have hcard : (Fintype.card (ZMod 5) : ℝ) = 5 := by simp
    rw [hcard] at hZ_le
    have hinv : Real.exp (-3) < 1 / 8 := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) hexp3
    linarith
  have hZ_empty : Z = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp (by exact_mod_cast hZ_lt))
  subst hZ_empty
  refine ⟨d, γ, P, hd1, hd_le.trans (by norm_num), hγ_inj, hγ_ne, fun ℓ₁ ℓ₂ h1 h2 ↦ ?_⟩
  obtain ⟨X, hsub1, hsub2⟩ := happrox h1 h2
  exact ⟨X, by simpa only [Finset.sdiff_empty] using hsub1,
    by simpa only [Finset.sdiff_empty] using hsub2⟩

end Witnesses

end AddChar
