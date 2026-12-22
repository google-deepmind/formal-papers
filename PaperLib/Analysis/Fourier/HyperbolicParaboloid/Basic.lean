/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Geometry of the Truncated Hyperbolic Paraboloid and Anisotropic Grids

Geometric and measure-theoretic foundations (proved under standard Lean axioms) for Fourier
analysis on the truncated hyperbolic paraboloid in `EuclideanSpace ℝ (Fin (m + 1))` (ambient
dimension `d = m + 1`, typically `1 ≤ m`):

* the unit frequency parameter cube `hpUnitCube m = [0, 1]^m`,
* sign vectors `IsSignVec v` (`v i ∈ {-1, 1}`), indefinite quadratic forms
  `hpQuadForm v ξ' = ∑ i, v i * (ξ' i)^2`, and their gradients `hpGradQuad v c`,
* coordinate projections `hpHorizProj`, `hpLastCoord`, snoc constructors `hpSnoc`, and the
  measure-preserving splitting `hpSnocMeasEquiv`,
* the truncated hyperbolic paraboloid `hpParaboloid v = hpLift v '' hpUnitCube m` and its closed
  Euclidean `δ`-neighborhood `hpNbhd v δ = {ξ | Metric.infDist ξ (hpParaboloid v) ≤ δ}`,
* sharp dimensional equivalence between Euclidean `δ`-neighborhoods and vertical neighborhoods
  (`lem:hp-nbhd-equiv`),
* anisotropic grid boxes `hpGridBox α R c`, sliced pieces `hpGridPiece v α R c`, and the
  canonical finite collection `hpGridCollection v α R` with covering, almost-everywhere
  disjointness, compactness, and cardinality bounds (`prop:hp-grid-properties`).

## Main declarations

* `MeasureTheory.hpUnitCube`: closed unit cube `[0, 1]^m` in `EuclideanSpace ℝ (Fin m)`.
* `MeasureTheory.IsSignVec`: predicate that `v : Fin m → ℝ` takes values in `{-1, 1}`.
* `MeasureTheory.hpQuadForm`, `MeasureTheory.hpGradQuad`: quadratic form `Q_v` and its gradient.
* `MeasureTheory.hpHorizProj`, `MeasureTheory.hpLastCoord`, `MeasureTheory.hpSnoc`,
  `MeasureTheory.hpSnocMeasEquiv`: horizontal/vertical coordinate projections and
  measure-preserving splitting.
* `MeasureTheory.hpLift`, `MeasureTheory.hpParaboloid`, `MeasureTheory.hpNbhd`: graph lift,
  truncated hyperbolic paraboloid `ℋ_v^m`, and closed Euclidean `δ`-neighborhood `𝓝_{ℋ_v^m}(δ)`.
* `MeasureTheory.mem_hpHorizProj_Icc_of_mem_hpNbhd`,
  `MeasureTheory.abs_sub_hpQuadForm_le_of_mem_hpNbhd`,
  `MeasureTheory.hpSnoc_mem_hpNbhd_of_abs_le`: Euclidean vs. vertical neighborhood equivalence.
* `MeasureTheory.hpGridBox`, `MeasureTheory.hpGridPiece`, `MeasureTheory.hpGridCollection`:
  anisotropic grid boxes, sliced neighborhood pieces, and finite grid partition `Γ_α(R⁻¹)`.
* `MeasureTheory.hpGridCollection_biUnion_eq`,
  `MeasureTheory.volume_inter_eq_zero_of_ne_mem_hpGrid`,
  `MeasureTheory.card_hpGridCollection_le`: covering, almost-everywhere disjointness, and
  cardinality bound `# Γ_α(R⁻¹) ≤ 5^m ∏ R^{α_i}`.

## References

* Changkeun Oh, *On decoupling and restriction estimates*, arXiv:2503.14276 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace ENNReal

namespace MeasureTheory

/-! ### Unit cube and sign vectors -/

section UnitCubeAndSigns

/-- The unit frequency parameter cube `[0, 1]^m ⊆ EuclideanSpace ℝ (Fin m)`. -/
def hpUnitCube (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {ξ : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, ξ i ∈ Set.Icc (0 : ℝ) 1}

theorem hpUnitCube_def (m : ℕ) :
    hpUnitCube m = {ξ : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, ξ i ∈ Set.Icc (0 : ℝ) 1} := rfl

@[simp, grind =]
theorem mem_hpUnitCube_iff {m : ℕ} {ξ : EuclideanSpace ℝ (Fin m)} :
    ξ ∈ hpUnitCube m ↔ ∀ i : Fin m, ξ i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- The unit cube `hpUnitCube m` is closed in `EuclideanSpace ℝ (Fin m)`. -/
theorem isClosed_hpUnitCube (m : ℕ) : IsClosed (hpUnitCube m) := by
  rw [show hpUnitCube m = ⋂ i : Fin m,
      (fun ξ : EuclideanSpace ℝ (Fin m) ↦ ξ i) ⁻¹' Set.Icc 0 1 by ext; simp]
  exact isClosed_iInter fun i ↦
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i)

/-- The unit cube `hpUnitCube m` is Borel measurable. -/
theorem measurableSet_hpUnitCube (m : ℕ) : MeasurableSet (hpUnitCube m) :=
  (isClosed_hpUnitCube m).measurableSet

/-- The unit cube `hpUnitCube m` is convex. -/
theorem convex_hpUnitCube (m : ℕ) : Convex ℝ (hpUnitCube m) := by
  intro x hx y hy a b ha hb hab i
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Set.mem_Icc]
  have hxi := mem_hpUnitCube_iff.mp hx i
  have hyi := mem_hpUnitCube_iff.mp hy i
  constructor
  · exact add_nonneg (mul_nonneg ha hxi.1) (mul_nonneg hb hyi.1)
  · calc a * x i + b * y i ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hxi.2 ha) (mul_le_mul_of_nonneg_left hyi.2 hb)
      _ = 1 := by linarith

/-- The unit cube `hpUnitCube m` is compact. -/
theorem isCompact_hpUnitCube (m : ℕ) : IsCompact (hpUnitCube m) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) (Real.sqrt m)).of_isClosed_subset
    (isClosed_hpUnitCube m) fun ξ hξ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt <| (Finset.sum_le_sum (g := fun _ : Fin m ↦ (1 : ℝ)) fun i _ ↦ ?_)
    |>.trans_eq (by simp)
  have hi := mem_hpUnitCube_iff.mp hξ i
  rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
  exact pow_le_one₀ hi.1 hi.2

/-- The Lebesgue measure of `hpUnitCube m` equals `1`. -/
theorem volume_hpUnitCube (m : ℕ) : volume (hpUnitCube m) = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Fin m)).measure_preimage
    (measurableSet_hpUnitCube m).nullMeasurableSet]
  have hpre : (@WithLp.toLp 2 (Fin m → ℝ)) ⁻¹' hpUnitCube m =
      Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_preimage, mem_hpUnitCube_iff, Set.mem_univ_pi]
  rw [hpre, volume_pi_pi]
  simp

/-- The origin belongs to `hpUnitCube m`. -/
theorem zero_mem_hpUnitCube (m : ℕ) : (0 : EuclideanSpace ℝ (Fin m)) ∈ hpUnitCube m :=
  fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- For positive `m`, `hpUnitCube m` is a proper subset of `EuclideanSpace ℝ (Fin m)`. -/
theorem exists_notMem_hpUnitCube {m : ℕ} (hm : 0 < m) :
    ∃ ξ : EuclideanSpace ℝ (Fin m), ξ ∉ hpUnitCube m := by
  refine ⟨WithLp.toLp 2 (fun _ ↦ 2), fun h ↦ ?_⟩
  have h0 := h ⟨0, hm⟩
  norm_num at h0

/-- Predicate asserting that every entry of `v : Fin m → ℝ` belongs to `{-1, 1}`. -/
def IsSignVec {m : ℕ} (v : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, v i = -1 ∨ v i = 1

theorem isSignVec_def {m : ℕ} (v : Fin m → ℝ) :
    IsSignVec v ↔ ∀ i : Fin m, v i = -1 ∨ v i = 1 := Iff.rfl

@[simp, grind =]
theorem isSignVec_iff {m : ℕ} {v : Fin m → ℝ} :
    IsSignVec v ↔ ∀ i : Fin m, v i = -1 ∨ v i = 1 := Iff.rfl

/-- Every coordinate of a sign vector has absolute value `1`. -/
theorem IsSignVec.abs_eq_one {m : ℕ} {v : Fin m → ℝ} (hv : IsSignVec v) (i : Fin m) :
    |v i| = 1 := by
  rcases hv i with h | h <;> simp [h]

/-- Every coordinate of a sign vector squares to `1`. -/
theorem IsSignVec.sq_eq_one {m : ℕ} {v : Fin m → ℝ} (hv : IsSignVec v) (i : Fin m) :
    v i ^ 2 = 1 := by
  rcases hv i with h | h <;> norm_num [h]

/-- Every coordinate of a sign vector is nonzero. -/
theorem IsSignVec.ne_zero {m : ℕ} {v : Fin m → ℝ} (hv : IsSignVec v) (i : Fin m) : v i ≠ 0 := by
  rcases hv i with h | h <;> norm_num [h]

/-- Negating a sign vector preserves `IsSignVec`. -/
theorem IsSignVec.neg {m : ℕ} {v : Fin m → ℝ} (hv : IsSignVec v) : IsSignVec (-v) := by
  intro i
  rcases hv i with h | h
  · exact Or.inr (by simp [h])
  · exact Or.inl (by simp [h])

/-- Permuting coordinates of a sign vector preserves `IsSignVec`. -/
theorem IsSignVec.comp_equiv {m n : ℕ} {v : Fin m → ℝ} (hv : IsSignVec v) (e : Fin n ≃ Fin m) :
    IsSignVec (v ∘ e) := fun i ↦ hv (e i)

/-- The positive sign vector `1 : Fin m → ℝ` satisfies `IsSignVec`. -/
theorem isSignVec_ones (m : ℕ) : IsSignVec (fun _ : Fin m ↦ (1 : ℝ)) := fun _ ↦ Or.inr rfl

/-- The saddle sign vector `![1, -1]` satisfies `IsSignVec`. -/
theorem isSignVec_saddle : IsSignVec (![1, -1] : Fin 2 → ℝ) := by
  intro i; fin_cases i <;> simp

end UnitCubeAndSigns

/-! ### Indefinite quadratic form and coordinate projections -/

section QuadFormAndProjections

/-- The hyperbolic paraboloid quadratic form `Q_v(ξ') = ∑ i, v_i ξ'_i^2`. -/
def hpQuadForm {m : ℕ} (v : Fin m → ℝ) (ξ' : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, v i * ξ' i ^ 2

theorem hpQuadForm_def {m : ℕ} (v : Fin m → ℝ) (ξ' : EuclideanSpace ℝ (Fin m)) :
    hpQuadForm v ξ' = ∑ i : Fin m, v i * ξ' i ^ 2 := rfl

@[grind =]
theorem hpQuadForm_apply {m : ℕ} (v : Fin m → ℝ) (ξ' : EuclideanSpace ℝ (Fin m)) :
    hpQuadForm v ξ' = ∑ i : Fin m, v i * ξ' i ^ 2 := rfl

@[simp, grind =]
theorem hpQuadForm_zero {m : ℕ} (v : Fin m → ℝ) :
    hpQuadForm v (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  simp [hpQuadForm]

@[simp, grind =]
theorem hpQuadForm_neg_vec {m : ℕ} (v : Fin m → ℝ) (ξ' : EuclideanSpace ℝ (Fin m)) :
    hpQuadForm (-v) ξ' = -hpQuadForm v ξ' := by
  simp [hpQuadForm, Finset.sum_neg_distrib]

@[simp, grind =]
theorem hpQuadForm_smul {m : ℕ} (v : Fin m → ℝ) (r : ℝ) (ξ' : EuclideanSpace ℝ (Fin m)) :
    hpQuadForm v (r • ξ') = r ^ 2 * hpQuadForm v ξ' := by
  simp only [hpQuadForm, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The quadratic form `hpQuadForm v` is continuous. -/
theorem continuous_hpQuadForm {m : ℕ} (v : Fin m → ℝ) :
    Continuous (hpQuadForm v) := by
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  exact continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).pow 2)

/-- The quadratic form `hpQuadForm v` is Borel measurable. -/
theorem measurable_hpQuadForm {m : ℕ} (v : Fin m → ℝ) :
    Measurable (hpQuadForm v) :=
  (continuous_hpQuadForm v).measurable

/-- Gradient `∇Q_v(c) = (2 v_1 c_1, ..., 2 v_m c_m)` of the quadratic form `hpQuadForm v`. -/
def hpGradQuad {m : ℕ} (v : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ 2 * v i * c i

theorem hpGradQuad_def {m : ℕ} (v : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin m)) :
    hpGradQuad v c = WithLp.toLp 2 fun i : Fin m ↦ 2 * v i * c i := rfl

@[simp, grind =]
theorem hpGradQuad_apply {m : ℕ} (v : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    hpGradQuad v c i = 2 * v i * c i := rfl

/-- Exact Taylor identity `Q_v(ξ' + c) = Q_v(ξ') + Q_v(c) + ⟪ξ', ∇Q_v(c)⟫`. -/
theorem hpQuadForm_add_eq {m : ℕ} (v : Fin m → ℝ) (ξ' c : EuclideanSpace ℝ (Fin m)) :
    hpQuadForm v (ξ' + c) = hpQuadForm v ξ' + hpQuadForm v c + ⟪ξ', hpGradQuad v c⟫ := by
  simp only [hpQuadForm, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hpGradQuad_apply,
    WithLp.ofLp_add, Pi.add_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Coordinatewise difference bound for `hpQuadForm v` when `IsSignVec v`. -/
theorem abs_hpQuadForm_sub_le {m : ℕ} {v : Fin m → ℝ} (hv : IsSignVec v)
    (ξ' η' : EuclideanSpace ℝ (Fin m)) :
    |hpQuadForm v ξ' - hpQuadForm v η'| ≤ ∑ i : Fin m, |ξ' i - η' i| * |ξ' i + η' i| := by
  rw [hpQuadForm, hpQuadForm, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← mul_sub, abs_mul, hv.abs_eq_one i, one_mul, sq_sub_sq, abs_mul, mul_comm]

/-- Continuous linear projection `EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m)`
onto the first `m` horizontal coordinates. -/
def hpHorizProj {m : ℕ} : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ WithLp.toLp 2 fun i : Fin m ↦ ξ i.castSucc
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }

theorem hpHorizProj_def {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    hpHorizProj ξ = WithLp.toLp 2 fun i : Fin m ↦ ξ i.castSucc := rfl

@[simp, grind =]
theorem hpHorizProj_apply {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    hpHorizProj ξ i = ξ i.castSucc := rfl

/-- Continuous linear functional extracting the last coordinate `ξ (Fin.last m)`. -/
def hpLastCoord {m : ℕ} : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)

theorem hpLastCoord_def {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    hpLastCoord ξ = ξ (Fin.last m) := rfl

@[grind =]
theorem hpLastCoord_apply {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    hpLastCoord ξ = ξ (Fin.last m) := rfl

/-- Pairs `(ξ', t)` in `EuclideanSpace ℝ (Fin m) × ℝ` as a vector in
`EuclideanSpace ℝ (Fin (m + 1))`. -/
def hpSnoc {m : ℕ} (ξ' : EuclideanSpace ℝ (Fin m)) (t : ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp ξ') t)

theorem hpSnoc_def {m : ℕ} (ξ' : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    hpSnoc ξ' t = WithLp.toLp 2 (Fin.snoc (WithLp.ofLp ξ') t) := rfl

@[simp, grind =]
theorem hpSnoc_castSucc {m : ℕ} (ξ' : EuclideanSpace ℝ (Fin m)) (t : ℝ) (i : Fin m) :
    hpSnoc ξ' t i.castSucc = ξ' i := by
  simp [hpSnoc, Fin.snoc_castSucc]

@[simp, grind =]
theorem hpSnoc_last {m : ℕ} (ξ' : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    hpSnoc ξ' t (Fin.last m) = t := by
  simp [hpSnoc, Fin.snoc_last]

@[simp, grind =]
theorem hpHorizProj_hpSnoc {m : ℕ} (ξ' : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    hpHorizProj (hpSnoc ξ' t) = ξ' := by
  ext i; simp

@[simp, grind =]
theorem hpLastCoord_hpSnoc {m : ℕ} (ξ' : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    hpLastCoord (hpSnoc ξ' t) = t := by
  simp [hpLastCoord_apply]

@[simp, grind =]
theorem hpSnoc_hpHorizProj_hpLastCoord {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    hpSnoc (hpHorizProj ξ) (hpLastCoord ξ) = ξ := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [hpLastCoord_apply]

@[simp, grind =]
theorem hpSnoc_add {m : ℕ} (ξ' η' : EuclideanSpace ℝ (Fin m)) (s t : ℝ) :
    hpSnoc (ξ' + η') (s + t) = hpSnoc ξ' s + hpSnoc η' t := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

@[simp, grind =]
theorem hpSnoc_smul {m : ℕ} (c : ℝ) (ξ' : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    hpSnoc (c • ξ') (c * t) = c • hpSnoc ξ' t := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- The snoc pairing map `(ξ', t) ↦ hpSnoc ξ' t` is continuous. -/
theorem continuous_hpSnoc {m : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ hpSnoc p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).comp ?_
  refine continuous_pi fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp_rw [Fin.snoc_last]
    exact continuous_snd
  · simp_rw [Fin.snoc_castSucc]
    exact (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).comp continuous_fst

/-- Inner product splitting `⟪(x', x_d), (ξ', ξ_d)⟫ = ⟪x', ξ'⟫ + x_d * ξ_d`. -/
theorem inner_hpSnoc {m : ℕ} (x' ξ' : EuclideanSpace ℝ (Fin m)) (x_d ξ_d : ℝ) :
    ⟪hpSnoc x' x_d, hpSnoc ξ' ξ_d⟫ = ⟪x', ξ'⟫ + x_d * ξ_d := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_castSucc,
    hpSnoc_castSucc, hpSnoc_last]
  exact congrArg₂ (· + ·) rfl (mul_comm _ _)

/-- Pythagorean norm-squared identity `‖hpSnoc ξ' t‖^2 = ‖ξ'‖^2 + t^2`. -/
theorem norm_sq_hpSnoc {m : ℕ} (ξ' : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    ‖hpSnoc ξ' t‖ ^ 2 = ‖ξ'‖ ^ 2 + t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_hpSnoc, real_inner_self_eq_norm_sq]
  ring

/-- Measurable equivalence splitting `EuclideanSpace ℝ (Fin (m + 1))` into its first `m`
horizontal coordinates and its last coordinate. -/
def hpSnocMeasEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ EuclideanSpace ℝ (Fin m) × ℝ :=
  { toFun := fun ξ ↦ (hpHorizProj ξ, hpLastCoord ξ)
    invFun := fun p ↦ hpSnoc p.1 p.2
    left_inv := fun ξ ↦ hpSnoc_hpHorizProj_hpLastCoord ξ
    right_inv := fun p ↦ Prod.ext (hpHorizProj_hpSnoc p.1 p.2) (hpLastCoord_hpSnoc p.1 p.2)
    measurable_toFun := hpHorizProj.continuous.measurable.prodMk hpLastCoord.continuous.measurable
    measurable_invFun := continuous_hpSnoc.measurable }

@[simp]
theorem hpSnocMeasEquiv_apply {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    hpSnocMeasEquiv m ξ = (hpHorizProj ξ, hpLastCoord ξ) := rfl

@[simp]
theorem hpSnocMeasEquiv_symm_apply {m : ℕ} (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    (hpSnocMeasEquiv m).symm p = hpSnoc p.1 p.2 := rfl

/-- The coordinate splitting `hpSnocMeasEquiv m` preserves Lebesgue measure. -/
theorem measurePreserving_hpSnocMeasEquiv (m : ℕ) :
    MeasurePreserving (hpSnocMeasEquiv m) volume (volume.prod volume) := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
  have h3 := Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (Fin m → ℝ)))
  have h4 := (PiLp.volume_preserving_toLp (Fin m)).prod
    (MeasurePreserving.id (volume : Measure ℝ))
  have hcomp := h4.comp (h3.comp (h2.comp h1))
  convert hcomp using 1
  funext ξ
  refine Prod.ext ?_ ?_
  · ext i
    simp [hpSnocMeasEquiv, Fin.init]
  · simp [hpSnocMeasEquiv, hpLastCoord_apply]

end QuadFormAndProjections

/-! ### Truncated hyperbolic paraboloid and neighborhood equivalence -/

section ParaboloidAndNeighborhood

/-- The parabolic graph lift `Λ_v(ξ') = (ξ', Q_v(ξ'))` into `EuclideanSpace ℝ (Fin (m + 1))`. -/
def hpLift {m : ℕ} (v : Fin m → ℝ) (ξ' : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  hpSnoc ξ' (hpQuadForm v ξ')

theorem hpLift_def {m : ℕ} (v : Fin m → ℝ) (ξ' : EuclideanSpace ℝ (Fin m)) :
    hpLift v ξ' = hpSnoc ξ' (hpQuadForm v ξ') := rfl

@[simp, grind =]
theorem hpLift_apply_castSucc {m : ℕ} (v : Fin m → ℝ) (ξ' : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    hpLift v ξ' i.castSucc = ξ' i := by
  simp [hpLift]

@[simp, grind =]
theorem hpLift_apply_last {m : ℕ} (v : Fin m → ℝ) (ξ' : EuclideanSpace ℝ (Fin m)) :
    hpLift v ξ' (Fin.last m) = hpQuadForm v ξ' := by
  simp [hpLift]

@[simp, grind =]
theorem hpHorizProj_hpLift {m : ℕ} (v : Fin m → ℝ) (ξ' : EuclideanSpace ℝ (Fin m)) :
    hpHorizProj (hpLift v ξ') = ξ' := by
  simp [hpLift]

@[simp, grind =]
theorem hpLastCoord_hpLift {m : ℕ} (v : Fin m → ℝ) (ξ' : EuclideanSpace ℝ (Fin m)) :
    hpLastCoord (hpLift v ξ') = hpQuadForm v ξ' := by
  simp [hpLift]

/-- The parabolic graph lift `hpLift v` is continuous. -/
theorem continuous_hpLift {m : ℕ} (v : Fin m → ℝ) : Continuous (hpLift v) :=
  continuous_hpSnoc.comp (continuous_id.prodMk (continuous_hpQuadForm v))

/-- The truncated hyperbolic paraboloid `ℋ_v^m = {(ξ', Q_v(ξ')) : ξ' ∈ [0, 1]^m}`
in `EuclideanSpace ℝ (Fin (m + 1))`. -/
def hpParaboloid {m : ℕ} (v : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  hpLift v '' hpUnitCube m

theorem hpParaboloid_def {m : ℕ} (v : Fin m → ℝ) :
    hpParaboloid v = hpLift v '' hpUnitCube m := rfl

theorem mem_hpParaboloid_iff {m : ℕ} {v : Fin m → ℝ} {ξ : EuclideanSpace ℝ (Fin (m + 1))} :
    ξ ∈ hpParaboloid v ↔
      hpHorizProj ξ ∈ hpUnitCube m ∧ hpLastCoord ξ = hpQuadForm v (hpHorizProj ξ) := by
  constructor
  · rintro ⟨η', hη', rfl⟩
    simp [hη']
  · rintro ⟨hhor, hlast⟩
    refine ⟨hpHorizProj ξ, hhor, ?_⟩
    rw [hpLift, ← hlast, hpSnoc_hpHorizProj_hpLastCoord]

/-- The truncated hyperbolic paraboloid contains `0` and is therefore nonempty. -/
theorem hpParaboloid_nonempty {m : ℕ} (v : Fin m → ℝ) : (hpParaboloid v).Nonempty :=
  ⟨0, 0, zero_mem_hpUnitCube m, by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [hpLift]⟩

/-- The truncated hyperbolic paraboloid `hpParaboloid v` is compact. -/
theorem isCompact_hpParaboloid {m : ℕ} (v : Fin m → ℝ) : IsCompact (hpParaboloid v) :=
  (isCompact_hpUnitCube m).image (continuous_hpLift v)

/-- The truncated hyperbolic paraboloid `hpParaboloid v` is closed. -/
theorem isClosed_hpParaboloid {m : ℕ} (v : Fin m → ℝ) : IsClosed (hpParaboloid v) :=
  (isCompact_hpParaboloid v).isClosed

/-- The closed Euclidean `δ`-neighborhood `{ξ | Metric.infDist ξ (hpParaboloid v) ≤ δ}`
of the truncated hyperbolic paraboloid. -/
def hpNbhd {m : ℕ} (v : Fin m → ℝ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {ξ : EuclideanSpace ℝ (Fin (m + 1)) | Metric.infDist ξ (hpParaboloid v) ≤ δ}

theorem hpNbhd_def {m : ℕ} (v : Fin m → ℝ) (δ : ℝ) :
    hpNbhd v δ = {ξ : EuclideanSpace ℝ (Fin (m + 1)) | Metric.infDist ξ (hpParaboloid v) ≤ δ} :=
  rfl

@[simp, grind =]
theorem mem_hpNbhd_iff {m : ℕ} {v : Fin m → ℝ} {δ : ℝ} {ξ : EuclideanSpace ℝ (Fin (m + 1))} :
    ξ ∈ hpNbhd v δ ↔ Metric.infDist ξ (hpParaboloid v) ≤ δ := Iff.rfl

/-- Closed neighborhoods `hpNbhd v δ` are monotone in `δ`. -/
theorem hpNbhd_mono {m : ℕ} (v : Fin m → ℝ) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    hpNbhd v δ₁ ⊆ hpNbhd v δ₂ :=
  fun _ hξ ↦ hξ.trans hδ

/-- Every closed Euclidean neighborhood `hpNbhd v δ` is closed. -/
theorem isClosed_hpNbhd {m : ℕ} (v : Fin m → ℝ) (δ : ℝ) : IsClosed (hpNbhd v δ) :=
  isClosed_Iic.preimage (Metric.continuous_infDist_pt _)

/-- Every closed Euclidean neighborhood `hpNbhd v δ` is Borel measurable. -/
theorem measurableSet_hpNbhd {m : ℕ} (v : Fin m → ℝ) (δ : ℝ) : MeasurableSet (hpNbhd v δ) :=
  (isClosed_hpNbhd v δ).measurableSet

/-- For a sign vector `v` and any `δ`, `hpNbhd v δ` lies in a closed ball of explicit radius. -/
theorem hpNbhd_subset_closedBall {m : ℕ} {v : Fin m → ℝ} (hv : IsSignVec v) (δ : ℝ) :
    hpNbhd v δ ⊆ Metric.closedBall 0 (Real.sqrt (m + m ^ 2) + δ) := by
  intro ξ hξ
  obtain ⟨ζ, hζ, hdist⟩ :=
    (isCompact_hpParaboloid v).exists_infDist_eq_dist (hpParaboloid_nonempty v) ξ
  obtain ⟨η', hη', rfl⟩ := hζ
  rw [Metric.mem_closedBall, dist_zero_right]
  have hζ_norm : ‖hpLift v η'‖ ≤ Real.sqrt (m + m ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hpLift, norm_sq_hpSnoc, EuclideanSpace.norm_sq_eq]
    refine Real.sqrt_le_sqrt ?_
    have hη_sum : ∑ i : Fin m, ‖η' i‖ ^ 2 ≤ m := by
      refine (Finset.sum_le_sum (g := fun _ : Fin m ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by simp)
      have hi := mem_hpUnitCube_iff.mp hη' i
      rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
      exact pow_le_one₀ hi.1 hi.2
    have hq_abs : |hpQuadForm v η'| ≤ m := by
      rw [hpQuadForm]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin m ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by simp)
      rw [abs_mul, hv.abs_eq_one i, one_mul, abs_sq]
      have hi := mem_hpUnitCube_iff.mp hη' i
      exact pow_le_one₀ hi.1 hi.2
    have hq_sq : hpQuadForm v η' ^ 2 ≤ (m : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hq_abs 2
    exact add_le_add hη_sum hq_sq
  calc ‖ξ‖ = ‖(ξ - hpLift v η') + hpLift v η'‖ := by rw [sub_add_cancel]
    _ ≤ ‖ξ - hpLift v η'‖ + ‖hpLift v η'‖ := norm_add_le _ _
    _ = dist ξ (hpLift v η') + ‖hpLift v η'‖ := by rw [dist_eq_norm]
    _ = Metric.infDist ξ (hpParaboloid v) + ‖hpLift v η'‖ := by rw [hdist]
    _ ≤ δ + Real.sqrt (m + m ^ 2) := add_le_add hξ hζ_norm
    _ = Real.sqrt (m + m ^ 2) + δ := add_comm _ _

/-- Every closed neighborhood `hpNbhd v δ` is compact when `IsSignVec v`. -/
theorem isCompact_hpNbhd {m : ℕ} {v : Fin m → ℝ} (hv : IsSignVec v) (δ : ℝ) :
    IsCompact (hpNbhd v δ) := by
  by_cases hδ : 0 ≤ δ
  · exact (isCompact_closedBall 0 (Real.sqrt (m + m ^ 2) + δ)).of_isClosed_subset
      (isClosed_hpNbhd v δ) (hpNbhd_subset_closedBall hv δ)
  · have hemp : hpNbhd v δ = ∅ := by
      ext ξ; simp only [mem_hpNbhd_iff, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp hδ) Metric.infDist_nonneg
    rw [hemp]; exact isCompact_empty

/-- Every point `ξ ∈ hpNbhd v δ` (`δ ≥ 0`) has horizontal coordinates in `[-δ, 1 + δ]`. -/
theorem mem_hpHorizProj_Icc_of_mem_hpNbhd {m : ℕ} {v : Fin m → ℝ} {δ : ℝ}
    {ξ : EuclideanSpace ℝ (Fin (m + 1))} (hξ : ξ ∈ hpNbhd v δ) (i : Fin m) :
    hpHorizProj ξ i ∈ Set.Icc (-δ) (1 + δ) := by
  obtain ⟨ζ, hζ, hdist⟩ :=
    (isCompact_hpParaboloid v).exists_infDist_eq_dist (hpParaboloid_nonempty v) ξ
  obtain ⟨η', hη', rfl⟩ := hζ
  have hle : dist ξ (hpLift v η') ≤ δ := hdist.symm.trans_le hξ
  have hcoord : |hpHorizProj ξ i - η' i| ≤ δ := by
    have h1 : |hpHorizProj ξ i - η' i| = ‖(ξ - hpLift v η') i.castSucc‖ := by
      simp [Real.norm_eq_abs]
    rw [h1]
    exact (PiLp.norm_apply_le _ _).trans (by simpa [dist_eq_norm] using hle)
  obtain ⟨hlow, hup⟩ := abs_le.mp hcoord
  obtain ⟨h0, h1⟩ := mem_hpUnitCube_iff.mp hη' i
  exact ⟨by linarith, by linarith⟩

/-- Euclidean-to-vertical neighborhood comparison (`(a)`):
if `0 ≤ δ ≤ 1` and `ξ ∈ hpNbhd v δ`, then `|ξ_d - Q_v(ξ')| ≤ (1 + 3√m) δ`. -/
theorem abs_sub_hpQuadForm_le_of_mem_hpNbhd {m : ℕ} {v : Fin m → ℝ} (hv : IsSignVec v)
    {δ : ℝ} (hδ1 : δ ≤ 1) {ξ : EuclideanSpace ℝ (Fin (m + 1))} (hξ : ξ ∈ hpNbhd v δ) :
    |hpLastCoord ξ - hpQuadForm v (hpHorizProj ξ)| ≤ (1 + 3 * Real.sqrt m) * δ := by
  obtain ⟨ζ, hζ, hdist⟩ :=
    (isCompact_hpParaboloid v).exists_infDist_eq_dist (hpParaboloid_nonempty v) ξ
  obtain ⟨η', hη', rfl⟩ := hζ
  have hle : dist ξ (hpLift v η') ≤ δ := hdist.symm.trans_le hξ
  have hlast : |hpLastCoord ξ - hpQuadForm v η'| ≤ δ := by
    have h1 : |hpLastCoord ξ - hpQuadForm v η'| = ‖(ξ - hpLift v η') (Fin.last m)‖ := by
      simp [Real.norm_eq_abs, hpLastCoord_apply]
    rw [h1]
    exact (PiLp.norm_apply_le _ _).trans (by simpa [dist_eq_norm] using hle)
  have hhor : ‖hpHorizProj ξ - η'‖ ≤ δ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (Metric.infDist_nonneg.trans hξ)]
    calc ‖hpHorizProj ξ - η'‖ ^ 2 ≤ ‖ξ - hpLift v η'‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
          refine le_add_of_le_of_nonneg (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) (sq_nonneg _)
          simp
      _ = dist ξ (hpLift v η') ^ 2 := by rw [dist_eq_norm]
      _ ≤ δ ^ 2 := pow_le_pow_left₀ dist_nonneg hle 2
  have hquad : |hpQuadForm v (hpHorizProj ξ) - hpQuadForm v η'| ≤ 3 * Real.sqrt m * δ := by
    calc |hpQuadForm v (hpHorizProj ξ) - hpQuadForm v η'|
        ≤ ∑ i : Fin m, |hpHorizProj ξ i - η' i| * |hpHorizProj ξ i + η' i| :=
          abs_hpQuadForm_sub_le hv _ _
      _ ≤ ∑ i : Fin m, 3 * |hpHorizProj ξ i - η' i| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hhi := mem_hpHorizProj_Icc_of_mem_hpNbhd hξ i
          have hηi := mem_hpUnitCube_iff.mp hη' i
          rw [abs_le]
          constructor <;> linarith [hhi.1, hhi.2, hηi.1, hηi.2]
      _ = 3 * ∑ i : Fin m, |hpHorizProj ξ i - η' i| := (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * (Real.sqrt m * ‖hpHorizProj ξ - η'‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin m))
            (fun _ ↦ (1 : ℝ)) (fun i ↦ |hpHorizProj ξ i - η' i|)
          simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one, one_mul, sq_abs] at hcs
          refine hcs.trans_eq ?_
          rw [EuclideanSpace.norm_eq]
          simp [Real.norm_eq_abs]
      _ ≤ 3 * (Real.sqrt m * δ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhor (Real.sqrt_nonneg _))
            (by norm_num)
      _ = 3 * Real.sqrt m * δ := by ring
  calc |hpLastCoord ξ - hpQuadForm v (hpHorizProj ξ)|
      ≤ |hpLastCoord ξ - hpQuadForm v η'| + |hpQuadForm v η' - hpQuadForm v (hpHorizProj ξ)| :=
        abs_sub_le _ _ _
    _ = |hpLastCoord ξ - hpQuadForm v η'| + |hpQuadForm v (hpHorizProj ξ) - hpQuadForm v η'| := by
        rw [abs_sub_comm (hpQuadForm v η') (hpQuadForm v (hpHorizProj ξ))]
    _ ≤ δ + 3 * Real.sqrt m * δ := add_le_add hlast hquad
    _ = (1 + 3 * Real.sqrt m) * δ := by ring

/-- Vertical-to-Euclidean neighborhood inclusion (`(b)`):
if `ξ' ∈ [0, 1]^m` and `|t - Q_v(ξ')| ≤ δ`, then `hpSnoc ξ' t ∈ hpNbhd v δ`. -/
theorem hpSnoc_mem_hpNbhd_of_abs_le {m : ℕ} {v : Fin m → ℝ} {δ : ℝ}
    {ξ' : EuclideanSpace ℝ (Fin m)} (hξ' : ξ' ∈ hpUnitCube m) {t : ℝ}
    (ht : |t - hpQuadForm v ξ'| ≤ δ) :
    hpSnoc ξ' t ∈ hpNbhd v δ := by
  rw [mem_hpNbhd_iff]
  have hmem : hpLift v ξ' ∈ hpParaboloid v := ⟨ξ', hξ', rfl⟩
  refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
  have hdist : dist (hpSnoc ξ' t) (hpLift v ξ') = |t - hpQuadForm v ξ'| := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hpLift,
      show hpSnoc ξ' t - hpSnoc ξ' (hpQuadForm v ξ') = hpSnoc 0 (t - hpQuadForm v ξ') by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp,
      norm_sq_hpSnoc, norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
  exact hdist.le.trans ht

/-- Every graph point `hpLift v ξ'` (`ξ' ∈ [0, 1]^m`) lies in `hpNbhd v δ` for `0 ≤ δ`. -/
theorem hpLift_mem_hpNbhd {m : ℕ} (v : Fin m → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    {ξ' : EuclideanSpace ℝ (Fin m)} (hξ' : ξ' ∈ hpUnitCube m) :
    hpLift v ξ' ∈ hpNbhd v δ :=
  hpSnoc_mem_hpNbhd_of_abs_le hξ' (by simp [hδ])

end ParaboloidAndNeighborhood

/-! ### Anisotropic grid boxes and partitions `Γ_α(R⁻¹)` -/

section GridPartitions

/-- Closed anisotropic coordinate box `B_{α, R}(c) = ∏ [c_i R^{-α_i}, (c_i + 1) R^{-α_i}]`. -/
def hpGridBox {m : ℕ} (α : Fin m → ℝ) (R : ℝ) (c : Fin m → ℤ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {ξ' : EuclideanSpace ℝ (Fin m) |
    ∀ i : Fin m, ξ' i ∈ Set.Icc ((c i : ℝ) * R ^ (-α i)) (((c i : ℝ) + 1) * R ^ (-α i))}

theorem hpGridBox_def {m : ℕ} (α : Fin m → ℝ) (R : ℝ) (c : Fin m → ℤ) :
    hpGridBox α R c = {ξ' : EuclideanSpace ℝ (Fin m) |
      ∀ i : Fin m, ξ' i ∈ Set.Icc ((c i : ℝ) * R ^ (-α i)) (((c i : ℝ) + 1) * R ^ (-α i))} :=
  rfl

@[simp, grind =]
theorem mem_hpGridBox_iff {m : ℕ} {α : Fin m → ℝ} {R : ℝ} {c : Fin m → ℤ}
    {ξ' : EuclideanSpace ℝ (Fin m)} :
    ξ' ∈ hpGridBox α R c ↔
      ∀ i : Fin m, ξ' i ∈ Set.Icc ((c i : ℝ) * R ^ (-α i)) (((c i : ℝ) + 1) * R ^ (-α i)) :=
  Iff.rfl

/-- Every coordinate box `hpGridBox α R c` is closed. -/
theorem isClosed_hpGridBox {m : ℕ} (α : Fin m → ℝ) (R : ℝ) (c : Fin m → ℤ) :
    IsClosed (hpGridBox α R c) := by
  rw [show hpGridBox α R c = ⋂ i : Fin m,
      (fun ξ' : EuclideanSpace ℝ (Fin m) ↦ ξ' i) ⁻¹'
        Set.Icc ((c i : ℝ) * R ^ (-α i)) (((c i : ℝ) + 1) * R ^ (-α i)) by ext; simp]
  exact isClosed_iInter fun i ↦
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i)

/-- Every coordinate box `hpGridBox α R c` is Borel measurable. -/
theorem measurableSet_hpGridBox {m : ℕ} (α : Fin m → ℝ) (R : ℝ) (c : Fin m → ℤ) :
    MeasurableSet (hpGridBox α R c) :=
  (isClosed_hpGridBox α R c).measurableSet

/-- Sliced anisotropic neighborhood piece `θ_{α, R}(c) = (B_{α, R}(c) × ℝ) ∩ 𝓝_{ℋ_v^m}(R⁻¹)`. -/
def hpGridPiece {m : ℕ} (v : Fin m → ℝ) (α : Fin m → ℝ) (R : ℝ) (c : Fin m → ℤ) :
    Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {ξ : EuclideanSpace ℝ (Fin (m + 1)) | hpHorizProj ξ ∈ hpGridBox α R c} ∩ hpNbhd v R⁻¹

theorem hpGridPiece_def {m : ℕ} (v : Fin m → ℝ) (α : Fin m → ℝ) (R : ℝ) (c : Fin m → ℤ) :
    hpGridPiece v α R c =
      {ξ : EuclideanSpace ℝ (Fin (m + 1)) | hpHorizProj ξ ∈ hpGridBox α R c} ∩ hpNbhd v R⁻¹ :=
  rfl

@[simp, grind =]
theorem mem_hpGridPiece_iff {m : ℕ} {v : Fin m → ℝ} {α : Fin m → ℝ} {R : ℝ} {c : Fin m → ℤ}
    {ξ : EuclideanSpace ℝ (Fin (m + 1))} :
    ξ ∈ hpGridPiece v α R c ↔ hpHorizProj ξ ∈ hpGridBox α R c ∧ ξ ∈ hpNbhd v R⁻¹ :=
  Iff.rfl

/-- Every sliced piece `hpGridPiece v α R c` is closed. -/
theorem isClosed_hpGridPiece {m : ℕ} (v : Fin m → ℝ) (α : Fin m → ℝ) (R : ℝ) (c : Fin m → ℤ) :
    IsClosed (hpGridPiece v α R c) :=
  ((isClosed_hpGridBox α R c).preimage hpHorizProj.continuous).inter (isClosed_hpNbhd v R⁻¹)

/-- Every sliced piece `hpGridPiece v α R c` is Borel measurable. -/
theorem measurableSet_hpGridPiece {m : ℕ} (v : Fin m → ℝ) (α : Fin m → ℝ) (R : ℝ)
    (c : Fin m → ℤ) :
    MeasurableSet (hpGridPiece v α R c) :=
  (isClosed_hpGridPiece v α R c).measurableSet

/-- Every sliced piece `hpGridPiece v α R c` is compact when `IsSignVec v`. -/
theorem isCompact_hpGridPiece {m : ℕ} {v : Fin m → ℝ} (hv : IsSignVec v) (α : Fin m → ℝ)
    (R : ℝ) (c : Fin m → ℤ) :
    IsCompact (hpGridPiece v α R c) :=
  (isCompact_hpNbhd hv R⁻¹).of_isClosed_subset (isClosed_hpGridPiece v α R c)
    Set.inter_subset_right

/-- Finite bounding box of integer grid indices that can meet `𝓝_{ℋ_v^m}(R⁻¹)`. -/
def hpGridIndices {m : ℕ} (α : Fin m → ℝ) (R : ℝ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun i : Fin m ↦
    Finset.Icc (⌈-R⁻¹ * R ^ α i⌉ - 1) ⌊(1 + R⁻¹) * R ^ α i⌋

/-- Any integer index `c` whose piece `hpGridPiece v α R c` is nonempty lies in
`hpGridIndices α R`. -/
theorem mem_hpGridIndices_of_nonempty {m : ℕ} (v : Fin m → ℝ) (α : Fin m → ℝ) {R : ℝ}
    (hR : 0 < R) {c : Fin m → ℤ} (hne : (hpGridPiece v α R c).Nonempty) :
    c ∈ hpGridIndices α R := by
  obtain ⟨ξ, hbox, hnbhd⟩ := hne
  refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_
  have hhor := mem_hpHorizProj_Icc_of_mem_hpNbhd hnbhd i
  have hci := hbox i
  have hpow_pos : 0 < R ^ α i := Real.rpow_pos_of_pos hR _
  have hpow_mul : R ^ (-α i) * R ^ α i = 1 := by
    rw [Real.rpow_neg hR.le, inv_mul_cancel₀ hpow_pos.ne']
  constructor
  · have hce : ⌈-R⁻¹ * R ^ α i⌉ ≤ c i + 1 := Int.ceil_le.mpr <| by
      have h1 : -R⁻¹ * R ^ α i ≤ hpHorizProj ξ i * R ^ α i :=
        mul_le_mul_of_nonneg_right hhor.1 hpow_pos.le
      have h2 : hpHorizProj ξ i * R ^ α i ≤ ((c i : ℝ) + 1) * R ^ (-α i) * R ^ α i :=
        mul_le_mul_of_nonneg_right hci.2 hpow_pos.le
      have h3 : ((c i : ℝ) + 1) * R ^ (-α i) * R ^ α i = (c i : ℝ) + 1 := by
        rw [mul_assoc, hpow_mul, mul_one]
      have h4 : (((c i + 1 : ℤ) : ℝ)) = (c i : ℝ) + 1 := by push_cast; ring
      linarith
    omega
  · refine Int.le_floor.mpr ?_
    have h1 : (c i : ℝ) * R ^ (-α i) * R ^ α i ≤ hpHorizProj ξ i * R ^ α i :=
      mul_le_mul_of_nonneg_right hci.1 hpow_pos.le
    have h2 : hpHorizProj ξ i * R ^ α i ≤ (1 + R⁻¹) * R ^ α i :=
      mul_le_mul_of_nonneg_right hhor.2 hpow_pos.le
    have h3 : (c i : ℝ) * R ^ (-α i) * R ^ α i = c i := by rw [mul_assoc, hpow_mul, mul_one]
    linarith

/-- The finite partition `Γ_α(R⁻¹)` of nonempty sliced pieces meeting `𝓝_{ℋ_v^m}(R⁻¹)`. -/
def hpGridCollection {m : ℕ} (v : Fin m → ℝ) (α : Fin m → ℝ) (R : ℝ) :
    Finset (Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
  classical
  exact ((hpGridIndices α R).filter fun c ↦ (hpGridPiece v α R c).Nonempty).image
    (hpGridPiece v α R)

theorem mem_hpGridCollection_iff {m : ℕ} {v : Fin m → ℝ} {α : Fin m → ℝ} {R : ℝ} (hR : 0 < R)
    {θ : Set (EuclideanSpace ℝ (Fin (m + 1)))} :
    θ ∈ hpGridCollection v α R ↔
      ∃ c : Fin m → ℤ, (hpGridPiece v α R c).Nonempty ∧ θ = hpGridPiece v α R c := by
  classical
  simp only [hpGridCollection, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨c, ⟨_, hne⟩, rfl⟩
    exact ⟨c, hne, rfl⟩
  · rintro ⟨c, hne, rfl⟩
    exact ⟨c, ⟨mem_hpGridIndices_of_nonempty v α hR hne, hne⟩, rfl⟩

/-- Every element of `hpGridCollection v α R` is nonempty. -/
theorem nonempty_of_mem_hpGridCollection {m : ℕ} {v : Fin m → ℝ} {α : Fin m → ℝ} {R : ℝ}
    {θ : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hθ : θ ∈ hpGridCollection v α R) :
    θ.Nonempty := by
  classical
  simp only [hpGridCollection, Finset.mem_image, Finset.mem_filter] at hθ
  rcases hθ with ⟨_, ⟨_, hne⟩, rfl⟩
  exact hne

/-- Every element of `hpGridCollection v α R` is Borel measurable. -/
theorem measurableSet_of_mem_hpGridCollection {m : ℕ} {v : Fin m → ℝ} {α : Fin m → ℝ} {R : ℝ}
    {θ : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hθ : θ ∈ hpGridCollection v α R) :
    MeasurableSet θ := by
  classical
  simp only [hpGridCollection, Finset.mem_image, Finset.mem_filter] at hθ
  rcases hθ with ⟨_, _, rfl⟩
  exact measurableSet_hpGridPiece v α R _

/-- Every element of `hpGridCollection v α R` is compact when `IsSignVec v`. -/
theorem isCompact_of_mem_hpGridCollection {m : ℕ} {v : Fin m → ℝ} (hv : IsSignVec v)
    {α : Fin m → ℝ} {R : ℝ} {θ : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hθ : θ ∈ hpGridCollection v α R) :
    IsCompact θ := by
  classical
  simp only [hpGridCollection, Finset.mem_image, Finset.mem_filter] at hθ
  rcases hθ with ⟨_, _, rfl⟩
  exact isCompact_hpGridPiece hv α R _

/-- Every element of `hpGridCollection v α R` is a subset of `hpNbhd v R⁻¹`. -/
theorem subset_hpNbhd_of_mem_hpGridCollection {m : ℕ} {v : Fin m → ℝ} {α : Fin m → ℝ} {R : ℝ}
    {θ : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hθ : θ ∈ hpGridCollection v α R) :
    θ ⊆ hpNbhd v R⁻¹ := by
  classical
  simp only [hpGridCollection, Finset.mem_image, Finset.mem_filter] at hθ
  rcases hθ with ⟨_, _, rfl⟩
  exact Set.inter_subset_right

/-- Covering property (`(b)`): the union of `hpGridCollection v α R`
equals `hpNbhd v R⁻¹`. -/
theorem hpGridCollection_biUnion_eq {m : ℕ} (v : Fin m → ℝ) (α : Fin m → ℝ) {R : ℝ}
    (hR : 0 < R) :
    (⋃ θ ∈ hpGridCollection v α R, θ) = hpNbhd v R⁻¹ := by
  refine Set.Subset.antisymm
    (Set.iUnion₂_subset fun _ hθ ↦ subset_hpNbhd_of_mem_hpGridCollection hθ)
    fun ξ hξ ↦ ?_
  let c : Fin m → ℤ := fun i ↦ ⌊hpHorizProj ξ i * R ^ α i⌋
  have hmem : ξ ∈ hpGridPiece v α R c := by
    refine ⟨fun i ↦ ?_, hξ⟩
    have hpow_pos : 0 < R ^ (-α i) := Real.rpow_pos_of_pos hR _
    have hpow_inv : R ^ (-α i) = (R ^ α i)⁻¹ := Real.rpow_neg hR.le _
    constructor
    · rw [hpow_inv, ← le_div_iff₀ (inv_pos.mpr (Real.rpow_pos_of_pos hR _)), div_inv_eq_mul]
      exact Int.floor_le _
    · rw [hpow_inv, ← div_le_iff₀ (inv_pos.mpr (Real.rpow_pos_of_pos hR _)), div_inv_eq_mul]
      exact (Int.lt_floor_add_one _).le
  exact Set.mem_biUnion ((mem_hpGridCollection_iff hR).mpr ⟨c, ⟨ξ, hmem⟩, rfl⟩) hmem

private theorem volume_coord_eq_const_zero {d : ℕ} (j : Fin d) (a : ℝ) :
    volume {ξ : EuclideanSpace ℝ (Fin d) | ξ j = a} = 0 := by
  classical
  have hmeas : MeasurableSet {ξ : EuclideanSpace ℝ (Fin d) | ξ j = a} :=
    (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j) continuous_const).measurableSet
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hmeas.nullMeasurableSet]
  have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' {ξ : EuclideanSpace ℝ (Fin d) | ξ j = a} =
      Set.univ.pi fun i : Fin d ↦ if i = j then ({a} : Set ℝ) else Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro hxj i
      by_cases hi : i = j
      · subst hi; simp [hxj]
      · simp [hi]
    · intro h
      simpa using h j
  rw [hpre, volume_pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp

/-- Almost-everywhere disjointness (`(c)`): distinct pieces in
`hpGridCollection v α R` have Lebesgue-null intersection. -/
theorem volume_inter_eq_zero_of_ne_mem_hpGrid {m : ℕ} {v : Fin m → ℝ} {α : Fin m → ℝ} {R : ℝ}
    {θ₁ θ₂ : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (h1 : θ₁ ∈ hpGridCollection v α R) (h2 : θ₂ ∈ hpGridCollection v α R) (hne : θ₁ ≠ θ₂) :
    volume (θ₁ ∩ θ₂) = 0 := by
  classical
  simp only [hpGridCollection, Finset.mem_image, Finset.mem_filter] at h1 h2
  rcases h1 with ⟨c₁, _, rfl⟩
  rcases h2 with ⟨c₂, _, rfl⟩
  have hcne : c₁ ≠ c₂ := fun heq ↦ hne (congrArg (hpGridPiece v α R) heq)
  obtain ⟨i, hi⟩ : ∃ i : Fin m, c₁ i ≠ c₂ i := Function.ne_iff.mp hcne
  rcases lt_or_gt_of_ne hi with hlt | hlt
  · have hsub : hpGridPiece v α R c₁ ∩ hpGridPiece v α R c₂ ⊆
        {ξ : EuclideanSpace ℝ (Fin (m + 1)) | ξ i.castSucc = (c₂ i : ℝ) * R ^ (-α i)} := by
      rintro ξ ⟨⟨hb₁, _⟩, ⟨hb₂, _⟩⟩
      have hci : c₁ i + 1 ≤ c₂ i := hlt
      have h1a := (hb₁ i).1
      have h1b := (hb₁ i).2
      have h2 := (hb₂ i).1
      have hpow_nn : 0 ≤ R ^ (-α i) := by linarith
      have h3 : ((c₁ i : ℝ) + 1) * R ^ (-α i) ≤ (c₂ i : ℝ) * R ^ (-α i) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hci) hpow_nn
      exact le_antisymm (h1b.trans h3) h2
    exact measure_mono_null hsub (volume_coord_eq_const_zero i.castSucc _)
  · have hsub : hpGridPiece v α R c₁ ∩ hpGridPiece v α R c₂ ⊆
        {ξ : EuclideanSpace ℝ (Fin (m + 1)) | ξ i.castSucc = (c₁ i : ℝ) * R ^ (-α i)} := by
      rintro ξ ⟨⟨hb₁, _⟩, ⟨hb₂, _⟩⟩
      have hci : c₂ i + 1 ≤ c₁ i := hlt
      have h1 := (hb₁ i).1
      have h2a := (hb₂ i).1
      have h2b := (hb₂ i).2
      have hpow_nn : 0 ≤ R ^ (-α i) := by linarith
      have h3 : ((c₂ i : ℝ) + 1) * R ^ (-α i) ≤ (c₁ i : ℝ) * R ^ (-α i) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hci) hpow_nn
      exact le_antisymm (h2b.trans h3) h1
    exact measure_mono_null hsub (volume_coord_eq_const_zero i.castSucc _)

/-- Cardinality bound (`(a)`): for `1 ≤ R` and
`α ∈ [0, 1]^m`, `# Γ_α(R⁻¹) ≤ 5^m ∏ i, R^{α_i}`. -/
theorem card_hpGridCollection_le {m : ℕ} (v : Fin m → ℝ) {α : Fin m → ℝ}
    (hα : ∀ i : Fin m, α i ∈ Set.Icc (0 : ℝ) 1) {R : ℝ} (hR : 1 ≤ R) :
    ((hpGridCollection v α R).card : ℝ) ≤ 5 ^ m * ∏ i : Fin m, R ^ α i := by
  classical
  have hcard_le : (hpGridCollection v α R).card ≤ (hpGridIndices α R).card := by
    refine Finset.card_image_le.trans (Finset.card_filter_le _ _)
  refine (Nat.cast_le.mpr hcard_le).trans ?_
  rw [hpGridIndices, Fintype.card_piFinset, Nat.cast_prod,
    show (5 : ℝ) ^ m * ∏ i : Fin m, R ^ α i = ∏ i : Fin m, (5 * R ^ α i) by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_
  rw [Int.card_Icc]
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hpow_ge_one : 1 ≤ R ^ α i := Real.one_le_rpow hR (hα i).1
  have hpow_le_R : R ^ α i ≤ R := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR (hα i).2
  have hRinv_mul : R⁻¹ * R ^ α i ≤ 1 := by
    calc R⁻¹ * R ^ α i ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hpow_le_R (by positivity)
      _ = 1 := inv_mul_cancel₀ hR_pos.ne'
  have hup : (⌊(1 + R⁻¹) * R ^ α i⌋ : ℝ) ≤ R ^ α i + 1 := by
    calc (⌊(1 + R⁻¹) * R ^ α i⌋ : ℝ) ≤ (1 + R⁻¹) * R ^ α i := Int.floor_le _
      _ = R ^ α i + R⁻¹ * R ^ α i := by ring
      _ ≤ R ^ α i + 1 := add_le_add le_rfl hRinv_mul
  have hlow : (-1 : ℝ) ≤ ⌈-R⁻¹ * R ^ α i⌉ := by
    have h1 : (-1 : ℝ) ≤ -R⁻¹ * R ^ α i := by linarith
    exact h1.trans (Int.le_ceil _)
  have hdiff : ((⌊(1 + R⁻¹) * R ^ α i⌋ + 1 - (⌈-R⁻¹ * R ^ α i⌉ - 1) : ℤ) : ℝ) ≤
      5 * R ^ α i := by
    push_cast
    linarith [hup, hlow, hpow_ge_one]
  calc (((⌊(1 + R⁻¹) * R ^ α i⌋ + 1 - (⌈-R⁻¹ * R ^ α i⌉ - 1)).toNat : ℤ) : ℝ)
      = max ((⌊(1 + R⁻¹) * R ^ α i⌋ + 1 - (⌈-R⁻¹ * R ^ α i⌉ - 1) : ℤ) : ℝ) 0 := by
        rw [Int.ofNat_toNat]; norm_cast
    _ ≤ 5 * R ^ α i := max_le hdiff (by positivity)

/-- Non-vacuity witness in dimension `3` (`m = 2`) with saddle signature `![1, -1]`:
`(1, 0, 1)` and `(0, 1, -1)` lie on `hpParaboloid`, `(0, 0, 2)` is outside `hpNbhd v (1 / 10)`,
and `hpGridCollection` has positive bounded size. -/
theorem hp_geometry_saddle_witness :
    let v : Fin 2 → ℝ := ![1, -1]
    let α : Fin 2 → ℝ := fun _ ↦ 1 / 2
    IsSignVec v ∧
      WithLp.toLp 2 ![1, 0, 1] ∈ hpParaboloid v ∧
      WithLp.toLp 2 ![0, 1, -1] ∈ hpParaboloid v ∧
      WithLp.toLp 2 ![0, 0, 2] ∉ hpNbhd v (1 / 10) ∧
      0 < (hpGridCollection v α 4).card ∧
      ((hpGridCollection v α 4).card : ℝ) ≤ 5 ^ 2 * 4 := by
  dsimp only
  refine ⟨isSignVec_saddle, ?_, ?_, ?_, ?_, ?_⟩
  · refine (mem_hpParaboloid_iff).mpr ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp
    · simp [hpLastCoord_apply, hpQuadForm, Fin.sum_univ_two]
  · refine (mem_hpParaboloid_iff).mpr ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp
    · simp [hpLastCoord_apply, hpQuadForm, Fin.sum_univ_two]
  · intro hmem
    have hvert := abs_sub_hpQuadForm_le_of_mem_hpNbhd (m := 2) isSignVec_saddle
      (by norm_num) hmem
    have hhor : hpHorizProj (WithLp.toLp 2 ![0, 0, 2]) = 0 := by
      ext i; fin_cases i <;> simp
    have hlast : hpLastCoord (WithLp.toLp 2 ![0, 0, 2]) = 2 := by simp [hpLastCoord_apply]
    rw [hhor, hlast, hpQuadForm_zero, sub_zero, abs_of_pos (by norm_num)] at hvert
    have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2] at hvert
    have hsq : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by positivity)
    nlinarith [hvert, hsq]
  · rw [Finset.card_pos]
    have hzero : hpLift (m := 2) ![1, -1] (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
      ext i
      fin_cases i
      · exact hpLift_apply_castSucc ![1, -1] 0 0
      · exact hpLift_apply_castSucc ![1, -1] 0 1
      · exact (hpLift_apply_last ![1, -1] 0).trans (hpQuadForm_zero _)
    have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ hpNbhd (m := 2) ![1, -1] (4 : ℝ)⁻¹ := by
      rw [← hzero]
      exact hpLift_mem_hpNbhd ![1, -1] (by positivity) (zero_mem_hpUnitCube 2)
    rw [← hpGridCollection_biUnion_eq (m := 2) ![1, -1] (fun _ ↦ 1 / 2) (by norm_num)] at h0
    obtain ⟨θ, hθ, _⟩ := Set.mem_iUnion₂.mp h0
    exact ⟨θ, hθ⟩
  · have hle := card_hpGridCollection_le (m := 2) ![1, -1] (α := fun _ ↦ 1 / 2)
      (fun _ ↦ ⟨by norm_num, by norm_num⟩) (by norm_num : (1 : ℝ) ≤ 4)
    refine hle.trans_eq ?_
    rw [Fin.prod_univ_two, show (4 : ℝ) ^ (1 / 2 : ℝ) * (4 : ℝ) ^ (1 / 2 : ℝ) = 4 by
      rw [← Real.rpow_add (by norm_num)]; norm_num]

end GridPartitions

end MeasureTheory

end
