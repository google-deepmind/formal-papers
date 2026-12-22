module

public import PaperLib.MeasureTheory.EuclideanConfiguration.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Euclidean Ball Covering Numbers, Covering Density, and Asymptotic Covering

Canonical closed-ball covering numbers, global unit-ball coverings of $\mathbb{R}^d$, upper ball
covering density, the Euclidean ball covering density $\vartheta(B^d)$, and Böröczky's asymptotic
ball-covering formula for compact Jordan-measurable subsets of $\mathbb{R}^d$.

## Main declarations

- `EuclideanSpace.ballCoveringNumber`: minimum cardinality of a finite closed-ball cover of radius
  `r` for `J ⊆ EuclideanSpace ℝ (Fin d)`.
- `MeasureTheory.mem_closedCube_iff_abs`, `MeasureTheory.norm_le_of_mem_closedCube`,
  `MeasureTheory.isBounded_closedCube`, `MeasureTheory.zero_mem_closedCube`,
  `MeasureTheory.smul_closedCube`, `MeasureTheory.volume_real_closedCube`:
  coordinate, norm, boundedness, scaling, and real-volume properties for the concentric closed cube
  `MeasureTheory.closedCube d R` (`PaperLib.MeasureTheory.EuclideanConfiguration.Defs`).
- `EuclideanSpace.IsUnitBallCovering`: locally finite family of centers whose unit closed balls
  cover `EuclideanSpace ℝ (Fin d)`.
- `EuclideanSpace.upperBallCoveringDensity`: upper covering density in `ℝ≥0∞` of a center family
  along concentric cubes `MeasureTheory.closedCube d R` as `R → +∞`.
- `EuclideanSpace.ballCoveringDensity`: the canonical Euclidean ball covering density
  `ϑ(B^d) : ℝ`.
- `EuclideanSpace.one_le_ballCoveringDensity`, `EuclideanSpace.ballCoveringDensity_pos`,
  `EuclideanSpace.ballCoveringDensity_zero`, `EuclideanSpace.ballCoveringDensity_one`: positivity,
  volume lower bound `1 ≤ ϑ(B^d)`, and exact low-dimensional evaluations `ϑ(B^0) = ϑ(B^1) = 1`.
- `EuclideanSpace.tendsto_ballCoveringNumber_closedCube`: asymptotic `r`-ball covering formula for
  concentric cubes `MeasureTheory.closedCube d a`.
- `EuclideanSpace.tendsto_ballCoveringNumber_mul_pow`,
  `EuclideanSpace.tendsto_ballCoveringNumber_closedBall`: asymptotic `r`-ball covering formula for
  all compact Jordan-measurable sets (`MeasureTheory.volume (frontier J) = 0`) and closed balls.

## References

- C. A. Rogers, *Packing and Covering*, Cambridge Tracts in Mathematics 54, Cambridge University
  Press, 1964, Chapters 1–2.
- K. Böröczky Jr., *About the error term for best approximation with respect to the Hausdorff
  related metrics*, Discrete & Computational Geometry 25(2) (2001), 293–309, Lemma 2.1.
- K. Böröczky Jr., *Finite Packing and Covering*, Cambridge University Press, 2004, Chapter 6.
* Raphaël Tinarrage, *Sharp approximate Carathéodory theorem and application to iterated
  Delaunay refinement*, arXiv:2606.25854 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Pointwise Topology

namespace EuclideanSpace

/-! ### 1. Closed-ball covering numbers and concentric cubes -/

/-- Minimum number of closed Euclidean balls of radius `r` whose union covers `J`. -/
noncomputable def ballCoveringNumber {d : ℕ} (J : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) : ℕ :=
  sInf {n : ℕ | ∃ C : Finset (EuclideanSpace ℝ (Fin d)),
    C.card = n ∧ J ⊆ ⋃ c ∈ C, Metric.closedBall c r}

theorem ballCoveringNumber_def {d : ℕ} (J : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    ballCoveringNumber J r =
      sInf {n : ℕ | ∃ C : Finset (EuclideanSpace ℝ (Fin d)),
        C.card = n ∧ J ⊆ ⋃ c ∈ C, Metric.closedBall c r} := by
  rfl

@[simp]
theorem ballCoveringNumber_empty (d : ℕ) (r : ℝ) :
    ballCoveringNumber (∅ : Set (EuclideanSpace ℝ (Fin d))) r = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅, rfl, empty_subset _⟩)

/-- Any finite closed-ball cover of `J` upper-bounds `ballCoveringNumber J r`. -/
theorem ballCoveringNumber_le_card {d : ℕ} {J : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    {C : Finset (EuclideanSpace ℝ (Fin d))} (hC : J ⊆ ⋃ c ∈ C, Metric.closedBall c r) :
    ballCoveringNumber J r ≤ C.card :=
  Nat.sInf_le ⟨C, rfl, hC⟩

/-- Every bounded subset of `EuclideanSpace ℝ (Fin d)` admits a finite closed-ball cover of any
positive radius `r > 0`. -/
theorem exists_finset_closedBall_cover_of_isBounded {d : ℕ} {J : Set (EuclideanSpace ℝ (Fin d))}
    (hJ : Bornology.IsBounded J) {r : ℝ} (hr : 0 < r) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin d)), J ⊆ ⋃ c ∈ C, Metric.closedBall c r := by
  have hK : IsCompact (closure J) := hJ.isCompact_closure
  obtain ⟨C, _, hfin, hcov⟩ := hK.elim_finite_subcover_image
    (fun (c : EuclideanSpace ℝ (Fin d)) _ ↦ Metric.isOpen_ball (x := c) (ε := r))
    (fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self hr⟩)
  refine ⟨hfin.toFinset, fun x hx ↦ ?_⟩
  obtain ⟨c, hcC, hxc⟩ := mem_iUnion₂.mp (hcov (subset_closure hx))
  exact mem_iUnion₂.mpr ⟨c, hfin.mem_toFinset.mpr hcC, Metric.ball_subset_closedBall hxc⟩

/-- Every bounded set `J` admits a finite `r`-ball cover (`r > 0`) attaining
`ballCoveringNumber J r`. -/
theorem exists_finset_card_eq_ballCoveringNumber {d : ℕ} {J : Set (EuclideanSpace ℝ (Fin d))}
    (hJ : Bornology.IsBounded J) {r : ℝ} (hr : 0 < r) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin d)),
      C.card = ballCoveringNumber J r ∧ J ⊆ ⋃ c ∈ C, Metric.closedBall c r := by
  obtain ⟨C₀, hC₀⟩ := exists_finset_closedBall_cover_of_isBounded hJ hr
  have hne : {n : ℕ | ∃ C : Finset (EuclideanSpace ℝ (Fin d)),
      C.card = n ∧ J ⊆ ⋃ c ∈ C, Metric.closedBall c r}.Nonempty :=
    ⟨C₀.card, C₀, rfl, hC₀⟩
  exact Nat.sInf_mem hne

/-- Monotonicity of `ballCoveringNumber` under set inclusion into a bounded set (`r > 0`). -/
theorem ballCoveringNumber_mono_set {d : ℕ} {J₁ J₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : J₁ ⊆ J₂) (hb : Bornology.IsBounded J₂) {r : ℝ} (hr : 0 < r) :
    ballCoveringNumber J₁ r ≤ ballCoveringNumber J₂ r := by
  obtain ⟨C, hcard, hcov⟩ := exists_finset_card_eq_ballCoveringNumber hb hr
  exact hcard ▸ ballCoveringNumber_le_card (hsub.trans hcov)

/-- Antitonicity of `ballCoveringNumber` in the radius (`0 < r₁ ≤ r₂`) on bounded sets. -/
theorem ballCoveringNumber_anti_radius {d : ℕ} {J : Set (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded J) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) :
    ballCoveringNumber J r₂ ≤ ballCoveringNumber J r₁ := by
  obtain ⟨C, hcard, hcov⟩ := exists_finset_card_eq_ballCoveringNumber hb hr₁
  refine hcard ▸ ballCoveringNumber_le_card (hcov.trans ?_)
  exact iUnion₂_mono fun c _ ↦ Metric.closedBall_subset_closedBall hr

/-- Finite subadditivity of `ballCoveringNumber` over indexed unions of bounded sets (`r > 0`). -/
theorem ballCoveringNumber_biUnion_le {d : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Set (EuclideanSpace ℝ (Fin d))) (hb : ∀ i ∈ s, Bornology.IsBounded (A i))
    {r : ℝ} (hr : 0 < r) :
    ballCoveringNumber (⋃ i ∈ s, A i) r ≤ ∑ i ∈ s, ballCoveringNumber (A i) r := by
  classical
  have hex : ∀ i : s, ∃ C : Finset (EuclideanSpace ℝ (Fin d)),
      C.card = ballCoveringNumber (A i.val) r ∧ A i.val ⊆ ⋃ c ∈ C, Metric.closedBall c r :=
    fun i ↦ exists_finset_card_eq_ballCoveringNumber (hb i.val i.property) hr
  choose C hcard hcov using hex
  let U : Finset (EuclideanSpace ℝ (Fin d)) := s.attach.biUnion C
  have hUcov : (⋃ i ∈ s, A i) ⊆ ⋃ c ∈ U, Metric.closedBall c r := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    obtain ⟨c, hcC, hxc⟩ := mem_iUnion₂.mp (hcov ⟨i, hi⟩ hxi)
    exact mem_iUnion₂.mpr ⟨c, Finset.mem_biUnion.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, hcC⟩, hxc⟩
  calc
    ballCoveringNumber (⋃ i ∈ s, A i) r ≤ U.card := ballCoveringNumber_le_card hUcov
    _ ≤ ∑ i ∈ s.attach, (C i).card := Finset.card_biUnion_le
    _ = ∑ i ∈ s.attach, ballCoveringNumber (A i.val) r :=
      Finset.sum_congr rfl fun i _ ↦ hcard i
    _ = ∑ i ∈ s, ballCoveringNumber (A i) r :=
      Finset.sum_attach s fun i ↦ ballCoveringNumber (A i) r

private theorem exists_cover_vadd {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (J : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) (n : ℕ)
    (h : ∃ C : Finset (EuclideanSpace ℝ (Fin d)),
      C.card = n ∧ J ⊆ ⋃ c ∈ C, Metric.closedBall c r) :
    ∃ C' : Finset (EuclideanSpace ℝ (Fin d)),
      C'.card = n ∧ v +ᵥ J ⊆ ⋃ c ∈ C', Metric.closedBall c r := by
  obtain ⟨C, hcard, hcov⟩ := h
  refine ⟨C.map ⟨(v + ·), add_right_injective v⟩, by simpa using hcard, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hcov hx)
  refine mem_iUnion₂.mpr ⟨v + c, Finset.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
  simpa [vadd_eq_add, dist_add_left] using hxc

/-- Translation invariance of `ballCoveringNumber`. -/
@[simp]
theorem ballCoveringNumber_vadd {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (J : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    ballCoveringNumber (v +ᵥ J) r = ballCoveringNumber J r := by
  unfold ballCoveringNumber
  congr 1
  ext n
  refine ⟨fun h ↦ ?_, exists_cover_vadd v J r n⟩
  simpa [neg_vadd_vadd] using exists_cover_vadd (-v) (v +ᵥ J) r n h

private theorem exists_cover_smul {d : ℕ} {s : ℝ} (hs : 0 < s)
    (J : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) (n : ℕ)
    (h : ∃ C : Finset (EuclideanSpace ℝ (Fin d)),
      C.card = n ∧ J ⊆ ⋃ c ∈ C, Metric.closedBall c r) :
    ∃ C' : Finset (EuclideanSpace ℝ (Fin d)),
      C'.card = n ∧ s • J ⊆ ⋃ c ∈ C', Metric.closedBall c (s * r) := by
  obtain ⟨C, hcard, hcov⟩ := h
  refine ⟨C.map ⟨(s • ·), smul_right_injective _ hs.ne'⟩, by simpa using hcard, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hcov hx)
  refine mem_iUnion₂.mpr ⟨s • c, Finset.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
  exact mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_eq_norm] using hxc) hs.le

/-- Positive homothety invariance of `ballCoveringNumber`. -/
theorem ballCoveringNumber_smul {d : ℕ} {s : ℝ} (hs : 0 < s)
    (J : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    ballCoveringNumber (s • J) (s * r) = ballCoveringNumber J r := by
  unfold ballCoveringNumber
  congr 1
  ext n
  refine ⟨fun h ↦ ?_, exists_cover_smul hs J r n⟩
  have h' := exists_cover_smul (inv_pos.mpr hs) (s • J) (s * r) n h
  simpa [inv_smul_smul₀ hs.ne', inv_mul_cancel_left₀ hs.ne'] using h'

/-- Rescaling a radius-`r` covering problem (`r > 0`) to a unit-radius covering problem. -/
theorem ballCoveringNumber_eq_inv_smul_one {d : ℕ} (J : Set (EuclideanSpace ℝ (Fin d)))
    {r : ℝ} (hr : 0 < r) :
    ballCoveringNumber J r = ballCoveringNumber (r⁻¹ • J) 1 := by
  rw [← ballCoveringNumber_smul hr (r⁻¹ • J) 1, smul_inv_smul₀ hr.ne', mul_one]

end EuclideanSpace

namespace MeasureTheory

/-- Membership in `MeasureTheory.closedCube d R` expressed via coordinatewise absolute values. -/
theorem mem_closedCube_iff_abs {d : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedCube d R ↔ ∀ i : Fin d, |x i| ≤ R := by
  simp [mem_closedCube, Set.mem_Icc, abs_le]

/-- Euclidean norm bound `‖x‖ ≤ √d * R` on `MeasureTheory.closedCube d R` for `0 ≤ R`. -/
theorem norm_le_of_mem_closedCube {d : ℕ} {R : ℝ} (hR : 0 ≤ R) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closedCube d R) :
    ‖x‖ ≤ Real.sqrt d * R := by
  rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq hR, ← Real.sqrt_mul (Nat.cast_nonneg d),
    EuclideanSpace.norm_sq_eq]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, R ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.norm_eq_abs]
      exact sq_le_sq.mpr (by simpa [abs_of_nonneg hR] using mem_closedCube_iff_abs.mp hx i)
    _ = d * R ^ 2 := by simp

/-- `MeasureTheory.closedCube d R` is bounded for every `R : ℝ`. -/
theorem isBounded_closedCube (d : ℕ) (R : ℝ) : Bornology.IsBounded (closedCube d R) :=
  (isCompact_closedCube d R).isBounded

/-- `0 ∈ MeasureTheory.closedCube d R` whenever `0 ≤ R`. -/
theorem zero_mem_closedCube {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ closedCube d R :=
  mem_closedCube_iff_abs.mpr fun _ ↦ by simpa using hR

/-- Positive scalar multiplication scales `MeasureTheory.closedCube d R` to
`MeasureTheory.closedCube d (s * R)`. -/
theorem smul_closedCube (d : ℕ) {s : ℝ} (hs : 0 < s) (R : ℝ) :
    s • closedCube d R = closedCube d (s * R) := by
  ext x
  rw [mem_closedCube_iff_abs]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    have hy' := mem_closedCube_iff_abs.mp hy i
    simpa [abs_mul, abs_of_pos hs] using mul_le_mul_of_nonneg_left hy' hs.le
  · intro hx
    refine ⟨s⁻¹ • x, mem_closedCube_iff_abs.mpr fun i ↦ ?_, smul_inv_smul₀ hs.ne' x⟩
    have hi := mul_le_mul_of_nonneg_left (hx i) (inv_nonneg.mpr hs.le)
    simpa [abs_mul, abs_of_pos (inv_pos.mpr hs), inv_mul_cancel_left₀ hs.ne'] using hi

/-- Real-valued Lebesgue volume of `MeasureTheory.closedCube d R` equals `(2 * R) ^ d` for
`0 ≤ R`. -/
theorem volume_real_closedCube (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    MeasureTheory.volume.real (closedCube d R) = (2 * R) ^ d := by
  rw [Measure.real, volume_closedCube d hR, ENNReal.toReal_ofReal (by positivity)]

end MeasureTheory

namespace EuclideanSpace

/-- The unit closed Euclidean ball has finite positive Lebesgue volume in every dimension `d`. -/
theorem volume_real_closedBall_unit_pos (d : ℕ) :
    0 < MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hpos : 0 < MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (Metric.isOpen_ball.measure_pos MeasureTheory.volume
      (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hlt : MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ :=
    Metric.isBounded_closedBall.measure_lt_top
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

/-! ### 2. Global unit-ball coverings and Euclidean ball covering density -/

/-- A center family `Λ ⊆ EuclideanSpace ℝ (Fin d)` is a global unit-ball covering if it is
locally finite on closed balls around `0` and its closed unit balls cover `ℝ^d`. -/
def IsUnitBallCovering (d : ℕ) (Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ R : ℝ, 0 < R → (Λ ∩ Metric.closedBall 0 R).Finite) ∧
    (⋃ c ∈ Λ, Metric.closedBall c 1) = Set.univ

theorem isUnitBallCovering_def (d : ℕ) (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsUnitBallCovering d Λ =
      ((∀ R : ℝ, 0 < R → (Λ ∩ Metric.closedBall 0 R).Finite) ∧
        (⋃ c ∈ Λ, Metric.closedBall c 1) = Set.univ) := by
  rfl

theorem isUnitBallCovering_iff {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsUnitBallCovering d Λ ↔
      (∀ R : ℝ, 0 < R → (Λ ∩ Metric.closedBall 0 R).Finite) ∧
        (⋃ c ∈ Λ, Metric.closedBall c 1) = Set.univ := by
  rfl

/-- Upper covering density in `ℝ≥0∞` of a center set `Λ` along concentric cubes `closedCube d R`
as `R → +∞`. -/
noncomputable def upperBallCoveringDensity (d : ℕ)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  Filter.limsup
    (fun R : ℝ ↦
      (({c ∈ Λ | (Metric.closedBall c 1 ∩ closedCube d R).Nonempty}.encard : ℝ≥0∞) *
        MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) /
      ENNReal.ofReal ((2 * R) ^ d))
    Filter.atTop

theorem upperBallCoveringDensity_def (d : ℕ) (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    upperBallCoveringDensity d Λ =
      Filter.limsup
        (fun R : ℝ ↦
          (({c ∈ Λ | (Metric.closedBall c 1 ∩ closedCube d R).Nonempty}.encard : ℝ≥0∞) *
            MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) /
          ENNReal.ofReal ((2 * R) ^ d))
        Filter.atTop := by
  rfl

/-- Canonical Euclidean ball covering density `ϑ(B^d) : ℝ`, defined as the real value of the
`ℝ≥0∞` infimum of `upperBallCoveringDensity d Λ` over all global unit-ball coverings `Λ`. -/
noncomputable def ballCoveringDensity (d : ℕ) : ℝ :=
  (sInf (upperBallCoveringDensity d '' {Λ | IsUnitBallCovering d Λ})).toReal

theorem ballCoveringDensity_def (d : ℕ) :
    ballCoveringDensity d =
      (sInf (upperBallCoveringDensity d '' {Λ | IsUnitBallCovering d Λ})).toReal := by
  rfl

private def intVec {d : ℕ} (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (z i : ℝ))

private def intBox (d : ℕ) (M : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)

private theorem card_intBox (d : ℕ) (M : ℕ) :
    (intBox d M).card = (2 * M + 1) ^ d := by
  have hIcc : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
    rw [Int.card_Icc]
    omega
  simp [intBox, Fintype.card_piFinset, hIcc]

private theorem mem_intBox_of_abs_le {d : ℕ} {B : ℝ} {z : Fin d → ℤ}
    (hz : ∀ i, |(z i : ℝ)| ≤ B) :
    z ∈ intBox d ⌊B⌋₊ := by
  rw [intBox, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc, ← abs_le]
  have hnat : (|z i|).toNat ≤ ⌊B⌋₊ := by
    refine Nat.le_floor ?_
    have hcast : ((|z i|.toNat : ℝ)) = |(z i : ℝ)| := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (abs_nonneg (z i)), Int.cast_abs]
    rw [hcast]
    exact hz i
  omega

private theorem finite_activeCenters {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsUnitBallCovering d Λ) {R : ℝ} (hR : 0 ≤ R) :
    {c ∈ Λ | (Metric.closedBall c 1 ∩ closedCube d R).Nonempty}.Finite := by
  refine (hΛ.1 (Real.sqrt d * R + 1) (by positivity)).subset ?_
  rintro c ⟨hcΛ, y, hyB, hyQ⟩
  refine ⟨hcΛ, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hcy : ‖y - c‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hyB
  have hy : ‖y‖ ≤ Real.sqrt d * R := norm_le_of_mem_closedCube hR hyQ
  calc
    ‖c‖ = ‖y - (y - c)‖ := by abel_nf
    _ ≤ ‖y‖ + ‖y - c‖ := norm_sub_le _ _
    _ ≤ Real.sqrt d * R + 1 := by linarith

private theorem subset_activeCenters_cover {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsUnitBallCovering d Λ) (R : ℝ) :
    closedCube d R ⊆
      ⋃ c ∈ {c ∈ Λ | (Metric.closedBall c 1 ∩ closedCube d R).Nonempty},
        Metric.closedBall c 1 := by
  intro x hxQ
  have hxU : x ∈ ⋃ c ∈ Λ, Metric.closedBall c 1 := hΛ.2.symm ▸ mem_univ x
  obtain ⟨c, hcΛ, hxc⟩ := mem_iUnion₂.mp hxU
  exact mem_iUnion₂.mpr ⟨c, ⟨hcΛ, x, hxc, hxQ⟩, hxc⟩

/-- Every global unit-ball covering has upper covering density at least `1` in `ℝ≥0∞`. -/
theorem one_le_upperBallCoveringDensity {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsUnitBallCovering d Λ) :
    (1 : ℝ≥0∞) ≤ upperBallCoveringDensity d Λ := by
  rw [upperBallCoveringDensity]
  refine (Filter.le_liminf_of_le (h := ?_)).trans Filter.liminf_le_limsup
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR1
  have hR0 : 0 ≤ R := by linarith
  have hRpos : 0 < (2 * R) ^ d := by positivity
  let S := {c ∈ Λ | (Metric.closedBall c 1 ∩ closedCube d R).Nonempty}
  have hfin : S.Finite := finite_activeCenters hΛ hR0
  have hcov : closedCube d R ⊆ ⋃ c ∈ hfin.toFinset, Metric.closedBall c 1 := by
    intro x hx
    obtain ⟨c, hcS, hxc⟩ := mem_iUnion₂.mp (subset_activeCenters_cover hΛ R hx)
    exact mem_iUnion₂.mpr ⟨c, hfin.mem_toFinset.mpr hcS, hxc⟩
  have hvol_le : ENNReal.ofReal ((2 * R) ^ d) ≤
      (S.encard : ℝ≥0∞) *
        MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    calc
      ENNReal.ofReal ((2 * R) ^ d) = MeasureTheory.volume (closedCube d R) :=
        (volume_closedCube d hR0).symm
      _ ≤ MeasureTheory.volume (⋃ c ∈ hfin.toFinset, Metric.closedBall c 1) :=
        measure_mono hcov
      _ ≤ ∑ c ∈ hfin.toFinset, MeasureTheory.volume (Metric.closedBall c 1) :=
        measure_biUnion_finset_le _ _
      _ = ∑ _c ∈ hfin.toFinset,
            MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have htr : Metric.closedBall c 1 =
            c +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
          ext y; simp [Metric.mem_closedBall, dist_eq_norm]
        rw [htr, measure_vadd]
      _ = (S.encard : ℝ≥0∞) *
            MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
  have ha0 : ENNReal.ofReal ((2 * R) ^ d) ≠ 0 := (ENNReal.ofReal_pos.mpr hRpos).ne'
  have hatop : ENNReal.ofReal ((2 * R) ^ d) ≠ ⊤ := ENNReal.ofReal_ne_top
  exact ENNReal.div_self ha0 hatop ▸ ENNReal.div_le_div_right hvol_le _

/-! ### 3. Periodic cube tilings, bounds, and cube asymptotics -/

private def clampCube {d : ℕ} (L : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ max (-L) (min L (c i))

private theorem clampCube_mem_closedCube {d : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (c : EuclideanSpace ℝ (Fin d)) :
    clampCube L c ∈ closedCube d L := by
  refine mem_closedCube_iff_abs.mpr fun i ↦ ?_
  simp only [clampCube, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem norm_sub_clampCube_le {d : ℕ} {L : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closedCube d L) (c : EuclideanSpace ℝ (Fin d)) :
    ‖x - clampCube L c‖ ≤ ‖x - c‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (x - clampCube L c)), ← Real.sqrt_sq (norm_nonneg (x - c)),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_le_sq, abs_abs, abs_abs]
  obtain ⟨hx1, hx2⟩ := abs_le.mp (mem_closedCube_iff_abs.mp hx i)
  change |x i - max (-L) (min L (c i))| ≤ |x i - c i|
  rcases le_total (c i) L with hcL | hcL
  · rw [min_eq_right hcL]
    rcases le_total (-L) (c i) with hLc | hLc
    · rw [max_eq_right hLc]
    · rw [max_eq_left hLc, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  · rw [min_eq_left hcL, max_eq_right (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith

private theorem exists_periodic_covering_le (d : ℕ) {L : ℝ} (hL : 0 < L) :
    ∃ Λ : Set (EuclideanSpace ℝ (Fin d)), IsUnitBallCovering d Λ ∧
      upperBallCoveringDensity d Λ ≤
        ENNReal.ofReal
          (((ballCoveringNumber (closedCube d L) 1 : ℝ) *
            MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) /
            (2 * L) ^ d) := by
  classical
  obtain ⟨F₀, hF₀card, hF₀cov⟩ :=
    exists_finset_card_eq_ballCoveringNumber (isBounded_closedCube d L) zero_lt_one
  let F : Finset (EuclideanSpace ℝ (Fin d)) := F₀.image (clampCube L)
  have hFcard : F.card ≤ ballCoveringNumber (closedCube d L) 1 :=
    hF₀card ▸ Finset.card_image_le
  have hFmem : ∀ f ∈ F, f ∈ closedCube d L := by
    intro f hf
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hf
    exact clampCube_mem_closedCube hL.le c
  have hFcov : closedCube d L ⊆ ⋃ f ∈ F, Metric.closedBall f 1 := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hF₀cov hx)
    refine mem_iUnion₂.mpr ⟨clampCube L c, Finset.mem_image_of_mem _ hc, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_sub_clampCube_le hx c).trans
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hxc)
  let Λ : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∃ f ∈ F, ∃ z : Fin d → ℤ, x = f + (2 * L) • intVec z}
  have hbox_sub : ∀ R : ℝ,
      ∀ c, (c ∈ Λ ∧ (c ∈ Metric.closedBall 0 R ∨
        (Metric.closedBall c 1 ∩ closedCube d R).Nonempty)) →
        c ∈ ((F ×ˢ intBox d ⌊(R + L + 1) / (2 * L)⌋₊).image
          fun p ↦ p.1 + (2 * L) • intVec p.2 : Finset (EuclideanSpace ℝ (Fin d))) := by
    intro R c ⟨hcΛ, hcond⟩
    rcases hcΛ with ⟨f, hfF, z, rfl⟩
    refine Finset.mem_image.mpr ⟨(f, z), Finset.mem_product.mpr ⟨hfF, ?_⟩, rfl⟩
    refine mem_intBox_of_abs_le fun i ↦ ?_
    have hfL : |f i| ≤ L := mem_closedCube_iff_abs.mp (hFmem f hfF) i
    have h2Lz : 2 * L * |(z i : ℝ)| ≤ R + L + 1 := by
      rcases hcond with hcB | ⟨y, hyB, hyQ⟩
      · have hci : |(f + (2 * L) • intVec z) i| ≤ R := by
          calc
            |(f + (2 * L) • intVec z) i|
                = ‖(f + (2 * L) • intVec z) i‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖f + (2 * L) • intVec z‖ := PiLp.norm_apply_le _ i
            _ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hcB
        have h1 : |2 * L * (z i : ℝ)| - |-f i| ≤ |2 * L * (z i : ℝ) - -f i| :=
          abs_sub_abs_le_abs_sub _ _
        have h2 : |f i + 2 * L * (z i : ℝ)| ≤ R := by simpa [intVec] using hci
        have h3 : |2 * L * (z i : ℝ)| = 2 * L * |(z i : ℝ)| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * L)]
        have h4 : 2 * L * (z i : ℝ) - -f i = f i + 2 * L * (z i : ℝ) := by ring
        rw [h4, abs_neg] at h1
        linarith
      · have hyc : |y i - (f + (2 * L) • intVec z) i| ≤ 1 := by
          calc
            |y i - (f + (2 * L) • intVec z) i|
                = ‖(y - (f + (2 * L) • intVec z)) i‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖y - (f + (2 * L) • intVec z)‖ := PiLp.norm_apply_le _ i
            _ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hyB
        have hyR : |y i| ≤ R := mem_closedCube_iff_abs.mp hyQ i
        have htri : |2 * L * (z i : ℝ)| ≤ |y i| + |f i| + |y i - (f i + 2 * L * (z i : ℝ))| := by
          have := abs_add_le (y i - (f i + 2 * L * (z i : ℝ))) (f i + 2 * L * (z i : ℝ))
          have := abs_sub_le (2 * L * (z i : ℝ)) 0 (-f i)
          cases abs_cases (2 * L * (z i : ℝ)) <;> cases abs_cases (y i) <;>
            cases abs_cases (f i) <;>
            cases abs_cases (y i - (f i + 2 * L * (z i : ℝ))) <;> linarith
        have h3 : |2 * L * (z i : ℝ)| = 2 * L * |(z i : ℝ)| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * L)]
        have hyc' : |y i - (f i + 2 * L * (z i : ℝ))| ≤ 1 := by simpa [intVec] using hyc
        linarith
    exact (le_div_iff₀ (by positivity : 0 < 2 * L)).mpr (by linarith)
  have hΛ : IsUnitBallCovering d Λ := by
    refine ⟨fun R _ ↦ ?_, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · refine (Finset.finite_toSet _).subset fun c ⟨hcΛ, hcB⟩ ↦
        Finset.mem_coe.mpr (hbox_sub R c ⟨hcΛ, Or.inl hcB⟩)
    · let z : Fin d → ℤ := fun i ↦ ⌊(x i + L) / (2 * L)⌋
      have hmem : x - (2 * L) • intVec z ∈ closedCube d L := by
        refine mem_closedCube_iff_abs.mpr fun i ↦ ?_
        have h2L : 0 < 2 * L := by positivity
        have h1 : (z i : ℝ) * (2 * L) ≤ x i + L :=
          (le_div_iff₀ h2L).mp (Int.floor_le _)
        have h2 : x i + L < ((z i : ℝ) + 1) * (2 * L) :=
          (div_lt_iff₀ h2L).mp (Int.lt_floor_add_one _)
        change |x i - 2 * L * (z i : ℝ)| ≤ L
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      obtain ⟨f, hfF, hxf⟩ := mem_iUnion₂.mp (hFcov hmem)
      refine mem_iUnion₂.mpr ⟨f + (2 * L) • intVec z, ⟨f, hfF, z, rfl⟩, ?_⟩
      have heq : x - (f + (2 * L) • intVec z) = (x - (2 * L) • intVec z) - f := by abel
      simpa [Metric.mem_closedBall, dist_eq_norm, heq] using hxf
  refine ⟨Λ, hΛ, ?_⟩
  let VB := MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  let N := (ballCoveringNumber (closedCube d L) 1 : ℝ)
  let u : ℝ → ℝ := fun R ↦ N * VB * ((2 * L)⁻¹ + (2 * L + 1) / (2 * L) * R⁻¹) ^ d
  have hlim_u : Tendsto (fun R : ℝ ↦ ENNReal.ofReal (u R)) atTop
      (nhds (ENNReal.ofReal ((N * VB) / (2 * L) ^ d))) := by
    have hinner : Tendsto (fun R : ℝ ↦ (2 * L)⁻¹ + (2 * L + 1) / (2 * L) * R⁻¹) atTop
        (nhds (2 * L)⁻¹) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul ((2 * L + 1) / (2 * L)))
    have hu : Tendsto u atTop (nhds (N * VB * ((2 * L)⁻¹) ^ d)) :=
      (hinner.pow d).const_mul (N * VB)
    have heq : N * VB * ((2 * L)⁻¹) ^ d = (N * VB) / (2 * L) ^ d := by
      rw [inv_pow, div_eq_mul_inv]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (heq ▸ hu)
  rw [upperBallCoveringDensity, ← hlim_u.limsup_eq]
  refine Filter.limsup_le_limsup ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR1
  have hRpos : 0 < R := by linarith
  let M := ⌊(R + L + 1) / (2 * L)⌋₊
  let Bfin : Finset (EuclideanSpace ℝ (Fin d)) :=
    (F ×ˢ intBox d M).image fun p ↦ p.1 + (2 * L) • intVec p.2
  have hsubC : {c ∈ Λ | (Metric.closedBall c 1 ∩ closedCube d R).Nonempty} ⊆ (Bfin : Set _) :=
    fun c ⟨hcΛ, hcQ⟩ ↦ Finset.mem_coe.mpr (hbox_sub R c ⟨hcΛ, Or.inr hcQ⟩)
  have hencard : ({c ∈ Λ | (Metric.closedBall c 1 ∩ closedCube d R).Nonempty}.encard : ℝ≥0∞) ≤
      ((ballCoveringNumber (closedCube d L) 1 * (2 * M + 1) ^ d : ℕ) : ℝ≥0∞) := by
    calc
      ({c ∈ Λ | (Metric.closedBall c 1 ∩ closedCube d R).Nonempty}.encard : ℝ≥0∞)
          ≤ ((Bfin : Set _).encard : ℝ≥0∞) := ENat.toENNReal_mono (encard_le_encard hsubC)
      _ = (Bfin.card : ℝ≥0∞) := by rw [encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
      _ ≤ ((F.card * (2 * M + 1) ^ d : ℕ) : ℝ≥0∞) := by
        exact_mod_cast Finset.card_image_le.trans
          (by rw [Finset.card_product, card_intBox])
      _ ≤ ((ballCoveringNumber (closedCube d L) 1 * (2 * M + 1) ^ d : ℕ) : ℝ≥0∞) := by
        exact_mod_cast Nat.mul_le_mul_right _ hFcard
  have hvolB : MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) =
      ENNReal.ofReal VB :=
    (ENNReal.ofReal_toReal Metric.isBounded_closedBall.measure_lt_top.ne).symm
  have hM : (M : ℝ) ≤ (R + L + 1) / (2 * L) := Nat.floor_le (by positivity)
  have hratio : (2 * (M : ℝ) + 1) / (2 * R) ≤ (2 * L)⁻¹ + (2 * L + 1) / (2 * L) * R⁻¹ := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * R)]
    have hcalc : ((2 * L)⁻¹ + (2 * L + 1) / (2 * L) * R⁻¹) * (2 * R) =
        2 * ((R + L + 1) / (2 * L)) + 1 := by
      field_simp [hL.ne', hRpos.ne']
      ring
    linarith
  have hVB0 : 0 ≤ VB := (volume_real_closedBall_unit_pos d).le
  calc
    (({c ∈ Λ | (Metric.closedBall c 1 ∩ closedCube d R).Nonempty}.encard : ℝ≥0∞) *
        MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) /
        ENNReal.ofReal ((2 * R) ^ d)
        ≤ (((ballCoveringNumber (closedCube d L) 1 * (2 * M + 1) ^ d : ℕ) : ℝ≥0∞) *
            ENNReal.ofReal VB) / ENNReal.ofReal ((2 * R) ^ d) := by
          rw [hvolB]
          gcongr
    _ = ENNReal.ofReal ((N * (2 * (M : ℝ) + 1) ^ d * VB) / (2 * R) ^ d) := by
          have hcast : ((ballCoveringNumber (closedCube d L) 1 * (2 * M + 1) ^ d : ℕ) : ℝ≥0∞) =
              ENNReal.ofReal (N * (2 * (M : ℝ) + 1) ^ d) := by
            rw [← ENNReal.ofReal_natCast]
            push_cast
            rfl
          rw [hcast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_div_of_pos (by positivity)]
    _ ≤ ENNReal.ofReal (u R) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hrew : (N * (2 * (M : ℝ) + 1) ^ d * VB) / (2 * R) ^ d =
              N * VB * ((2 * (M : ℝ) + 1) / (2 * R)) ^ d := by
            rw [div_pow]
            ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio d)
            (by positivity)

/-- Global unit-ball coverings of `EuclideanSpace ℝ (Fin d)` exist in every dimension `d`. -/
theorem exists_isUnitBallCovering (d : ℕ) :
    ∃ Λ : Set (EuclideanSpace ℝ (Fin d)), IsUnitBallCovering d Λ := by
  obtain ⟨Λ, hΛ, _⟩ := exists_periodic_covering_le d zero_lt_one
  exact ⟨Λ, hΛ⟩

private theorem sInf_upperBallCoveringDensity_ne_top (d : ℕ) :
    sInf (upperBallCoveringDensity d '' {Λ | IsUnitBallCovering d Λ}) ≠ ⊤ := by
  obtain ⟨Λ, hΛ, hle⟩ := exists_periodic_covering_le d zero_lt_one
  have hmem : upperBallCoveringDensity d Λ ∈
      upperBallCoveringDensity d '' {Λ | IsUnitBallCovering d Λ} := ⟨Λ, hΛ, rfl⟩
  exact ((sInf_le hmem).trans hle).trans_lt ENNReal.ofReal_lt_top |>.ne

/-- `ENNReal.ofReal (ballCoveringDensity d)` recovers the `ℝ≥0∞` infimum of upper covering
densities. -/
theorem ofReal_ballCoveringDensity (d : ℕ) :
    ENNReal.ofReal (ballCoveringDensity d) =
      sInf (upperBallCoveringDensity d '' {Λ | IsUnitBallCovering d Λ}) :=
  ENNReal.ofReal_toReal (sInf_upperBallCoveringDensity_ne_top d)

/-- Volume lower bound: the Euclidean ball covering density is at least `1` in every dimension. -/
theorem one_le_ballCoveringDensity (d : ℕ) : 1 ≤ ballCoveringDensity d := by
  have h1 : (1 : ℝ≥0∞) ≤ sInf (upperBallCoveringDensity d '' {Λ | IsUnitBallCovering d Λ}) := by
    refine le_sInf ?_
    rintro _ ⟨Λ, hΛ, rfl⟩
    exact one_le_upperBallCoveringDensity hΛ
  have h2 := ENNReal.toReal_mono (sInf_upperBallCoveringDensity_ne_top d) h1
  simpa [ballCoveringDensity] using h2

/-- The Euclidean ball covering density is strictly positive in every dimension. -/
theorem ballCoveringDensity_pos (d : ℕ) : 0 < ballCoveringDensity d :=
  zero_lt_one.trans_le (one_le_ballCoveringDensity d)

/-- Finite-cube upper bound on `ballCoveringDensity d` via periodic `2 * L`-tiling (`L > 0`). -/
theorem ballCoveringDensity_le_ballCoveringNumber_closedCube (d : ℕ) {L : ℝ} (hL : 0 < L) :
    ballCoveringDensity d ≤
      ((ballCoveringNumber (closedCube d L) 1 : ℝ) *
        MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) /
        (2 * L) ^ d := by
  obtain ⟨Λ, hΛ, hle⟩ := exists_periodic_covering_le d hL
  have hs : sInf (upperBallCoveringDensity d '' {Λ | IsUnitBallCovering d Λ}) ≤
      upperBallCoveringDensity d Λ := sInf_le ⟨Λ, hΛ, rfl⟩
  have hVB : 0 ≤ MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (volume_real_closedBall_unit_pos d).le
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hs.trans hle)
  rwa [ENNReal.toReal_ofReal (by positivity)] at htr

/-- In dimension `0`, `ballCoveringDensity 0 = 1`. -/
@[simp]
theorem ballCoveringDensity_zero : ballCoveringDensity 0 = 1 := by
  refine le_antisymm ?_ (one_le_ballCoveringDensity 0)
  have h := ballCoveringDensity_le_ballCoveringNumber_closedCube 0 zero_lt_one
  have hcov : ballCoveringNumber (closedCube 0 1) 1 ≤ 1 := by
    have hsub : closedCube 0 1 ⊆ ⋃ c ∈ ({0} : Finset (EuclideanSpace ℝ (Fin 0))),
        Metric.closedBall c 1 := by
      intro x _
      simp [Subsingleton.elim x 0]
    simpa using ballCoveringNumber_le_card hsub
  have hB : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 = closedCube 0 1 := by
    ext x
    simp [Subsingleton.elim x 0, mem_closedCube]
  rw [hB, volume_real_closedCube 0 zero_le_one] at h
  have h' : ((ballCoveringNumber (closedCube 0 1) 1 : ℝ) * (2 * 1) ^ 0) / (2 * 1) ^ 0 ≤ 1 := by
    have : (ballCoveringNumber (closedCube 0 1) 1 : ℝ) ≤ 1 := by exact_mod_cast hcov
    linarith
  exact h.trans h'

/-- In dimension `1`, `ballCoveringDensity 1 = 1`. -/
@[simp]
theorem ballCoveringDensity_one : ballCoveringDensity 1 = 1 := by
  refine le_antisymm ?_ (one_le_ballCoveringDensity 1)
  have h := ballCoveringDensity_le_ballCoveringNumber_closedCube 1 zero_lt_one
  have hB : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 = closedCube 1 1 := by
    ext x
    simp only [Metric.mem_closedBall, dist_zero_right, mem_closedCube_iff_abs,
      Fin.forall_fin_one]
    rw [← sq_le_one_iff₀ (norm_nonneg x), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_le_one_iff_abs_le_one, abs_abs]
  have hcov : ballCoveringNumber (closedCube 1 1) 1 ≤ 1 := by
    have hsub : closedCube 1 1 ⊆ ⋃ c ∈ ({0} : Finset (EuclideanSpace ℝ (Fin 1))),
        Metric.closedBall c 1 := by
      intro x hx
      simpa [hB] using hx
    simpa using ballCoveringNumber_le_card hsub
  rw [hB, volume_real_closedCube 1 zero_le_one] at h
  have h1 : (ballCoveringNumber (closedCube 1 1) 1 : ℝ) ≤ 1 := by exact_mod_cast hcov
  linarith

/-- As `R → +∞`, the unit-ball covering density ratio on `closedCube d R` converges to
`ballCoveringDensity d`. -/
theorem tendsto_ballCoveringNumber_closedCube_one_atTop (d : ℕ) :
    Tendsto
      (fun R : ℝ ↦
        ((ballCoveringNumber (closedCube d R) 1 : ℝ) *
          MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) /
          (2 * R) ^ d)
      atTop (nhds (ballCoveringDensity d)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    exact ha.trans_le (ballCoveringDensity_le_ballCoveringNumber_closedCube d hR)
  · have hb_pos : 0 < b := (ballCoveringDensity_pos d).trans hb
    have hlt : sInf (upperBallCoveringDensity d '' {Λ | IsUnitBallCovering d Λ}) <
        ENNReal.ofReal b := by
      rw [← ofReal_ballCoveringDensity d]
      exact (ENNReal.ofReal_lt_ofReal_iff hb_pos).mpr hb
    obtain ⟨_, ⟨Λ, hΛ, rfl⟩, hΛlt⟩ := sInf_lt_iff.mp hlt
    have hev := Filter.eventually_lt_of_limsup_lt hΛlt
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hev] with R hR hRlt
    let S := {c ∈ Λ | (Metric.closedBall c 1 ∩ closedCube d R).Nonempty}
    have hfin : S.Finite := finite_activeCenters hΛ hR.le
    have hcov : closedCube d R ⊆ ⋃ c ∈ hfin.toFinset, Metric.closedBall c 1 := by
      intro x hx
      obtain ⟨c, hcS, hxc⟩ := mem_iUnion₂.mp (subset_activeCenters_cover hΛ R hx)
      exact mem_iUnion₂.mpr ⟨c, hfin.mem_toFinset.mpr hcS, hxc⟩
    have hN : ballCoveringNumber (closedCube d R) 1 ≤ hfin.toFinset.card :=
      ballCoveringNumber_le_card hcov
    let VB := MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    have hVB : 0 ≤ VB := (volume_real_closedBall_unit_pos d).le
    have hvolB : MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) =
        ENNReal.ofReal VB :=
      (ENNReal.ofReal_toReal Metric.isBounded_closedBall.measure_lt_top.ne).symm
    have hq_le : ENNReal.ofReal
        (((ballCoveringNumber (closedCube d R) 1 : ℝ) * VB) / (2 * R) ^ d) ≤
        ((S.encard : ℝ≥0∞) *
          MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) /
          ENNReal.ofReal ((2 * R) ^ d) := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity), hvolB]
      have hN' : ENNReal.ofReal (ballCoveringNumber (closedCube d R) 1 : ℝ) ≤
          (S.encard : ℝ≥0∞) := by
        rw [hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ENNReal.ofReal_natCast]
        exact_mod_cast hN
      gcongr
    exact (ENNReal.ofReal_lt_ofReal_iff hb_pos).mp (hq_le.trans_lt hRlt)

/-- Asymptotic `r`-ball covering formula (`r → 0⁺`) for concentric cubes `closedCube d a`
(`a > 0`). -/
theorem tendsto_ballCoveringNumber_closedCube (d : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun r : ℝ ↦ (ballCoveringNumber (closedCube d a) r : ℝ) * r ^ d)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((2 * a) ^ d /
        MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) *
        ballCoveringDensity d)) := by
  have hVB : MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
    (volume_real_closedBall_unit_pos d).ne'
  have hdiv : Tendsto (fun r : ℝ ↦ a / r) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [div_eq_mul_inv] using
      Filter.Tendsto.const_mul_atTop ha tendsto_inv_nhdsGT_zero
  have hcomp := ((tendsto_ballCoveringNumber_closedCube_one_atTop d).comp hdiv).const_mul
    ((2 * a) ^ d / MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hscale : ballCoveringNumber (closedCube d a) r =
      ballCoveringNumber (closedCube d (a / r)) 1 := by
    rw [ballCoveringNumber_eq_inv_smul_one _ hr, smul_closedCube d (inv_pos.mpr hr) a,
      inv_mul_eq_div]
  have hpow : (2 * (a / r)) ^ d = (2 * a) ^ d / r ^ d := by
    rw [← mul_div_assoc, div_pow]
  simp only [Function.comp_apply, hscale, hpow]
  field_simp [hr.ne', hVB]

/-! ### 4. Asymptotic ball covering of compact Jordan-measurable sets -/

private noncomputable def gridClosedCube {d : ℕ} (δ : ℝ) (z : Fin d → ℤ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  (δ • intVec z) +ᵥ closedCube d (δ / 2)

private theorem mem_gridClosedCube {d : ℕ} {δ : ℝ} {z : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ gridClosedCube δ z ↔ ∀ i, |x i - δ * (z i : ℝ)| ≤ δ / 2 := by
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    simpa [intVec, vadd_eq_add, add_sub_cancel_left] using mem_closedCube_iff_abs.mp hy i
  · intro hx
    refine ⟨x - δ • intVec z, mem_closedCube_iff_abs.mpr fun i ↦ ?_, by simp [vadd_eq_add]⟩
    simpa [intVec] using hx i

private theorem norm_sub_le_of_mem_gridClosedCube {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {z : Fin d → ℤ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ gridClosedCube δ z) (hy : y ∈ gridClosedCube δ z) :
    ‖x - y‖ ≤ Real.sqrt d * δ := by
  refine norm_le_of_mem_closedCube hδ (mem_closedCube_iff_abs.mpr fun i ↦ ?_)
  have hxi := mem_gridClosedCube.mp hx i
  have hyi := mem_gridClosedCube.mp hy i
  have htri := abs_sub_le (x i) (δ * (z i : ℝ)) (y i)
  rw [abs_sub_comm (δ * (z i : ℝ)) (y i)] at htri
  change |x i - y i| ≤ δ
  linarith

private def gridHalfOpenCube {d : ℕ} (δ : ℝ) (z : Fin d → ℤ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, δ * (z i : ℝ) - δ / 2 ≤ x i ∧ x i < δ * (z i : ℝ) + δ / 2}

private theorem gridHalfOpenCube_subset_gridClosedCube {d : ℕ} (δ : ℝ) (z : Fin d → ℤ) :
    gridHalfOpenCube δ z ⊆ gridClosedCube δ z := by
  intro x hx
  refine mem_gridClosedCube.mpr fun i ↦ abs_le.mpr ?_
  obtain ⟨h1, h2⟩ := hx i
  exact ⟨by linarith, by linarith⟩

private theorem exists_mem_gridHalfOpenCube {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ z : Fin d → ℤ, x ∈ gridHalfOpenCube δ z := by
  refine ⟨fun i ↦ ⌊x i / δ + 1 / 2⌋, fun i ↦ ?_⟩
  have h1 : (⌊x i / δ + 1 / 2⌋ : ℝ) * δ ≤ (x i / δ + 1 / 2) * δ :=
    mul_le_mul_of_nonneg_right (Int.floor_le _) hδ.le
  have h2 : (x i / δ + 1 / 2) * δ < ((⌊x i / δ + 1 / 2⌋ : ℝ) + 1) * δ :=
    mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) hδ
  have h3 : (x i / δ + 1 / 2) * δ = x i + δ / 2 := by
    field_simp [hδ.ne']
  exact ⟨by linarith, by linarith⟩

private theorem gridHalfOpenCube_eq_preimage {d : ℕ} (δ : ℝ) (z : Fin d → ℤ) :
    gridHalfOpenCube δ z = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
      Set.pi Set.univ
        (fun i : Fin d ↦ Set.Ico (δ * (z i : ℝ) - δ / 2) (δ * (z i : ℝ) + δ / 2)) := by
  ext x
  simp only [gridHalfOpenCube, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Ico]

private theorem measurableSet_gridHalfOpenCube {d : ℕ} (δ : ℝ) (z : Fin d → ℤ) :
    MeasurableSet (gridHalfOpenCube δ z) := by
  rw [gridHalfOpenCube_eq_preimage]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (PiLp.volume_preserving_ofLp (ι := Fin d)).measurable

private theorem volume_gridHalfOpenCube {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (z : Fin d → ℤ) :
    MeasureTheory.volume (gridHalfOpenCube δ z) = ENNReal.ofReal (δ ^ d) := by
  rw [gridHalfOpenCube_eq_preimage,
    (PiLp.volume_preserving_ofLp (ι := Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  have hterm : ∀ i : Fin d,
      MeasureTheory.volume (Set.Ico (δ * (z i : ℝ) - δ / 2) (δ * (z i : ℝ) + δ / 2)) =
        ENNReal.ofReal δ := by
    intro i
    rw [Real.volume_Ico]
    congr 1
    ring
  simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow hδ]

private theorem disjoint_gridHalfOpenCube {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {z₁ z₂ : Fin d → ℤ} (hne : z₁ ≠ z₂) :
    Disjoint (gridHalfOpenCube δ z₁) (gridHalfOpenCube δ z₂) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  refine hne (funext fun i ↦ ?_)
  obtain ⟨h1a, h1b⟩ := hx1 i
  obtain ⟨h2a, h2b⟩ := hx2 i
  have hlt1 : (z₁ i : ℝ) - (z₂ i : ℝ) < 1 := by
    have : δ * ((z₁ i : ℝ) - (z₂ i : ℝ)) < δ * 1 := by linarith
    exact lt_of_mul_lt_mul_left this hδ.le
  have hlt2 : (z₂ i : ℝ) - (z₁ i : ℝ) < 1 := by
    have : δ * ((z₂ i : ℝ) - (z₁ i : ℝ)) < δ * 1 := by linarith
    exact lt_of_mul_lt_mul_left this hδ.le
  have hz1 : z₁ i - z₂ i < 1 := by exact_mod_cast hlt1
  have hz2 : z₂ i - z₁ i < 1 := by exact_mod_cast hlt2
  omega

private theorem finite_gridClosedCube_inter {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : Bornology.IsBounded B) :
    {z : Fin d → ℤ | (gridClosedCube δ z ∩ B).Nonempty}.Finite := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hB
  refine (Finset.finite_toSet (intBox d ⌊(max M 0 + δ / 2) / δ⌋₊)).subset ?_
  rintro z ⟨y, hyQ, hyB⟩
  refine Finset.mem_coe.mpr (mem_intBox_of_abs_le fun i ↦ ?_)
  have hyi : |y i| ≤ max M 0 := by
    calc
      |y i| = ‖y i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖y‖ := PiLp.norm_apply_le y i
      _ ≤ M := hM y hyB
      _ ≤ max M 0 := le_max_left M 0
  have hqi : |y i - δ * (z i : ℝ)| ≤ δ / 2 := mem_gridClosedCube.mp hyQ i
  have htri := abs_sub_le (δ * (z i : ℝ)) (y i) 0
  rw [sub_zero, sub_zero, abs_sub_comm, abs_mul, abs_of_pos hδ] at htri
  exact (le_div_iff₀ hδ).mpr (by linarith)

private theorem exists_pos_ball_subset_of_isCompact {d : ℕ}
    {K U : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ K, Metric.ball x η ⊆ U := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ hx ↦ False.elim hx⟩
  · have hex : ∀ x : K, ∃ r : ℝ, 0 < r ∧ Metric.ball x.val r ⊆ U :=
      fun x ↦ Metric.isOpen_iff.mp hU x.val (hKU x.property)
    choose r hr_pos hr_sub using hex
    obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover
      (fun x : K ↦ Metric.ball x.val (r x / 2))
      (fun _ ↦ Metric.isOpen_ball)
      (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hr_pos _))⟩)
    obtain ⟨y₀, hy₀⟩ := hKne
    obtain ⟨x₀, hx₀⟩ := mem_iUnion.mp (ht_cov hy₀)
    obtain ⟨hx₀t, _⟩ := mem_iUnion.mp hx₀
    have ht_ne : t.Nonempty := ⟨x₀, hx₀t⟩
    refine ⟨t.inf' ht_ne (fun x ↦ r x / 2),
      (Finset.lt_inf'_iff ht_ne).mpr fun x _ ↦ half_pos (hr_pos x), fun y hy w hw ↦ ?_⟩
    obtain ⟨x, hxt⟩ := mem_iUnion.mp (ht_cov hy)
    obtain ⟨hxt', hyx⟩ := mem_iUnion.mp hxt
    refine hr_sub x (Metric.mem_ball.mpr ?_)
    have hle : t.inf' ht_ne (fun x ↦ r x / 2) ≤ r x / 2 := Finset.inf'_le _ hxt'
    have hwy : dist w y < t.inf' ht_ne (fun x ↦ r x / 2) := Metric.mem_ball.mp hw
    have hyx' : dist y x.val < r x / 2 := Metric.mem_ball.mp hyx
    calc
      dist w x.val ≤ dist w y + dist y x.val := dist_triangle w y x.val
      _ < r x / 2 + r x / 2 := by linarith
      _ = r x := add_halves (r x)

private theorem card_mul_ballCoveringNumber_shrunkCube_le {d : ℕ} {δ τ r : ℝ}
    (hδ : 0 < δ) (hr0 : 0 < r) (hr : r < τ * δ / 2)
    {J : Set (EuclideanSpace ℝ (Fin d))} (hJ : Bornology.IsBounded J)
    (S : Finset (Fin d → ℤ))
    (hS : ∀ z ∈ S, ((δ • intVec z) +ᵥ closedCube d ((1 - τ) * δ / 2)) ⊆ J) :
    S.card * ballCoveringNumber (closedCube d ((1 - τ) * δ / 2)) r ≤
      ballCoveringNumber J r := by
  classical
  let Q' : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun z ↦ (δ • intVec z) +ᵥ closedCube d ((1 - τ) * δ / 2)
  obtain ⟨C, hCcard, hCcov⟩ := exists_finset_card_eq_ballCoveringNumber hJ hr0
  let Cz : (Fin d → ℤ) → Finset (EuclideanSpace ℝ (Fin d)) :=
    fun z ↦ C.filter fun c ↦ (Metric.closedBall c r ∩ Q' z).Nonempty
  have hsep : ∀ {z₁ z₂ : Fin d → ℤ}, z₁ ≠ z₂ → ∀ x ∈ Q' z₁, ∀ y ∈ Q' z₂,
      τ * δ ≤ dist x y := by
    intro z₁ z₂ hne x hx y hy
    obtain ⟨i, hzi⟩ := Function.ne_iff.mp hne
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    have h1 : 1 ≤ |(z₁ i : ℝ) - (z₂ i : ℝ)| := by
      rw [← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hzi)
    have hdiff : δ ≤ |δ * (z₁ i : ℝ) - δ * (z₂ i : ℝ)| := by
      calc
        δ = δ * 1 := (mul_one δ).symm
        _ ≤ δ * |(z₁ i : ℝ) - (z₂ i : ℝ)| := mul_le_mul_of_nonneg_left h1 hδ.le
        _ = |δ * (z₁ i : ℝ) - δ * (z₂ i : ℝ)| := by
          rw [← mul_sub, abs_mul, abs_of_pos hδ]
    have hui : |u i| ≤ (1 - τ) * δ / 2 := mem_closedCube_iff_abs.mp hu i
    have hvi : |v i| ≤ (1 - τ) * δ / 2 := mem_closedCube_iff_abs.mp hv i
    have hcoord : τ * δ ≤ |((δ • intVec z₁ +ᵥ u) - (δ • intVec z₂ +ᵥ v)) i| := by
      have heq : δ * (z₁ i : ℝ) - δ * (z₂ i : ℝ) =
          ((δ • intVec z₁ +ᵥ u) - (δ • intVec z₂ +ᵥ v)) i - u i + v i := by
        simp only [intVec, vadd_eq_add]
        change _ = (δ * (z₁ i : ℝ) + u i) - (δ * (z₂ i : ℝ) + v i) - u i + v i
        ring
      have htri1 := abs_add_le
        (((δ • intVec z₁ +ᵥ u) - (δ • intVec z₂ +ᵥ v)) i - u i) (v i)
      have htri2 := abs_sub_le
        (((δ • intVec z₁ +ᵥ u) - (δ • intVec z₂ +ᵥ v)) i) 0 (u i)
      rw [sub_zero, zero_sub, abs_neg] at htri2
      rw [heq] at hdiff
      linarith
    rw [dist_eq_norm]
    exact hcoord.trans ((Real.norm_eq_abs _).symm ▸ PiLp.norm_apply_le _ i)
  have hdisj : (S : Set (Fin d → ℤ)).PairwiseDisjoint Cz := by
    intro z₁ _ z₂ _ hne
    refine Finset.disjoint_left.mpr fun c hc1 hc2 ↦ ?_
    obtain ⟨_, x, hxc, hxQ⟩ := Finset.mem_filter.mp hc1
    obtain ⟨_, y, hyc, hyQ⟩ := Finset.mem_filter.mp hc2
    have hdxy : dist x y ≤ 2 * r := by
      calc
        dist x y ≤ dist x c + dist c y := dist_triangle x c y
        _ = dist x c + dist y c := by rw [dist_comm c y]
        _ ≤ r + r := add_le_add (Metric.mem_closedBall.mp hxc) (Metric.mem_closedBall.mp hyc)
        _ = 2 * r := (two_mul r).symm
    linarith [hsep hne x hxQ y hyQ]
  have hCz_le : ∀ z ∈ S,
      ballCoveringNumber (closedCube d ((1 - τ) * δ / 2)) r ≤ (Cz z).card := by
    intro z hzS
    rw [← ballCoveringNumber_vadd (δ • intVec z)]
    refine ballCoveringNumber_le_card fun x hx ↦ ?_
    obtain ⟨c, hcC, hxc⟩ := mem_iUnion₂.mp (hCcov (hS z hzS hx))
    exact mem_iUnion₂.mpr ⟨c, Finset.mem_filter.mpr ⟨hcC, x, hxc, hx⟩, hxc⟩
  calc
    S.card * ballCoveringNumber (closedCube d ((1 - τ) * δ / 2)) r
        = ∑ _z ∈ S, ballCoveringNumber (closedCube d ((1 - τ) * δ / 2)) r := by
          rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ z ∈ S, (Cz z).card := Finset.sum_le_sum hCz_le
    _ = (S.biUnion Cz).card := (Finset.card_biUnion hdisj).symm
    _ ≤ C.card := Finset.card_le_card
        (Finset.biUnion_subset.mpr fun z _ ↦ Finset.filter_subset _ C)
    _ = ballCoveringNumber J r := hCcard

/-- Asymptotic `r`-ball covering formula (`r → 0⁺`) for compact Jordan-measurable subsets
`J ⊆ EuclideanSpace ℝ (Fin d)` (`1 ≤ d`, `MeasureTheory.volume (frontier J) = 0`). -/
theorem tendsto_ballCoveringNumber_mul_pow {d : ℕ} (hd : 1 ≤ d)
    {J : Set (EuclideanSpace ℝ (Fin d))} (hJ : IsCompact J)
    (hfront : MeasureTheory.volume (frontier J) = 0) :
    Tendsto (fun r : ℝ ↦ (ballCoveringNumber J r : ℝ) * r ^ d)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((MeasureTheory.volume.real J /
        MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) *
        ballCoveringDensity d)) := by
  let VB := MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  let VJ := MeasureTheory.volume.real J
  let κ := ballCoveringDensity d / VB
  have hVB_pos : 0 < VB := volume_real_closedBall_unit_pos d
  have hκ_pos : 0 < κ := div_pos (ballCoveringDensity_pos d) hVB_pos
  have hVJ_nonneg : 0 ≤ VJ := ENNReal.toReal_nonneg
  have hJ_lt_top : MeasureTheory.volume J < ⊤ := hJ.isBounded.measure_lt_top
  have hvolJ : MeasureTheory.volume J = ENNReal.ofReal VJ :=
    (ENNReal.ofReal_toReal hJ_lt_top.ne).symm
  have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have htarget : (VJ / VB) * ballCoveringDensity d = VJ * κ := by
    dsimp [κ]
    ring
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · change a < (VJ / VB) * ballCoveringDensity d at ha
    rw [htarget] at ha
    rcases lt_or_ge a 0 with ha_neg | ha_nonneg
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact ha_neg.trans_le (by positivity)
    · have hcont : Continuous (fun t : ℝ ↦ (1 - t) ^ d * (VJ - t) * κ) :=
        (((continuous_const.sub continuous_id).pow d).mul
          (continuous_const.sub continuous_id)).mul continuous_const
      have h0 : a < (1 - (0 : ℝ)) ^ d * (VJ - 0) * κ := by simpa using ha
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp
        (hcont.continuousAt (x := (0 : ℝ)))
        ((1 - (0 : ℝ)) ^ d * (VJ - 0) * κ - a) (sub_pos.mpr h0)
      let τ : ℝ := min (δ₀ / 2) (1 / 2)
      have hτ_pos : 0 < τ := by positivity
      have hτ_lt_one : τ < 1 := (min_le_right _ _).trans_lt (by norm_num)
      have hτ_dist : dist τ 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hτ_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
      have ha_lt : a < (1 - τ) ^ d * (VJ - τ) * κ := by
        have hd0 := hδ₀ hτ_dist
        rw [Real.dist_eq] at hd0
        linarith [abs_lt.mp hd0]
      let ε : ℝ := τ
      have hε_pos : 0 < ε := hτ_pos
      obtain ⟨W, hfrontW, hWopen, hWvol⟩ :=
        Set.exists_isOpen_lt_of_lt (frontier J) (ENNReal.ofReal ε)
          (by rw [hfront]; exact ENNReal.ofReal_pos.mpr hε_pos)
      let K : Set (EuclideanSpace ℝ (Fin d)) := J \ W
      have hK_compact : IsCompact K := by
        dsimp only [K]
        rw [Set.sdiff_eq]
        exact hJ.inter_right hWopen.isClosed_compl
      have hK_sub_int : K ⊆ interior J := by
        intro x ⟨hxJ, hxW⟩
        by_contra hxint
        exact hxW (hfrontW ⟨subset_closure hxJ, hxint⟩)
      have hK_lt_top : MeasureTheory.volume K < ⊤ := hK_compact.isBounded.measure_lt_top
      have hJ_sub_KW : J ⊆ K ∪ W := fun x hxJ ↦ by
        by_cases hxW : x ∈ W
        · exact Or.inr hxW
        · exact Or.inl ⟨hxJ, hxW⟩
      have hVK_nonneg : 0 ≤ MeasureTheory.volume.real K := by
        rw [MeasureTheory.measureReal_def]
        exact ENNReal.toReal_nonneg
      have hVK_ge : VJ - ε ≤ MeasureTheory.volume.real K := by
        have hvol_le : ENNReal.ofReal VJ ≤
            ENNReal.ofReal (MeasureTheory.volume.real K + ε) := by
          calc
            ENNReal.ofReal VJ = MeasureTheory.volume J := hvolJ.symm
            _ ≤ MeasureTheory.volume (K ∪ W) := measure_mono hJ_sub_KW
            _ ≤ MeasureTheory.volume K + MeasureTheory.volume W := measure_union_le K W
            _ ≤ ENNReal.ofReal (MeasureTheory.volume.real K) + ENNReal.ofReal ε := by
              rw [MeasureTheory.measureReal_def, ENNReal.ofReal_toReal hK_lt_top.ne]
              gcongr
            _ = ENNReal.ofReal (MeasureTheory.volume.real K + ε) :=
              (ENNReal.ofReal_add hVK_nonneg hε_pos.le).symm
        have hle := (ENNReal.ofReal_le_ofReal_iff
          (add_nonneg hVK_nonneg hε_pos.le)).mp hvol_le
        linarith
      obtain ⟨η, hη_pos, hη_sub⟩ :=
        exists_pos_ball_subset_of_isCompact hK_compact isOpen_interior hK_sub_int
      let δ : ℝ := η / (2 * Real.sqrt d)
      have hδ_pos : 0 < δ := div_pos hη_pos (by positivity)
      have hδ_diam : Real.sqrt d * δ < η := by
        have heq : Real.sqrt d * δ = η / 2 := by
          dsimp [δ]
          field_simp [hd_pos.ne']
        rw [heq]
        exact half_lt_self hη_pos
      have hfin_in : {z : Fin d → ℤ | (gridHalfOpenCube δ z ∩ K).Nonempty}.Finite := by
        refine (finite_gridClosedCube_inter hδ_pos hJ.isBounded).subset ?_
        rintro z ⟨x, hxH, hxK⟩
        exact ⟨x, gridHalfOpenCube_subset_gridClosedCube δ z hxH, hxK.1⟩
      let S_in := hfin_in.toFinset
      have hK_cov : K ⊆ ⋃ z ∈ S_in, gridHalfOpenCube δ z := by
        intro x hxK
        obtain ⟨z, hxz⟩ := exists_mem_gridHalfOpenCube hδ_pos x
        exact mem_iUnion₂.mpr ⟨z, hfin_in.mem_toFinset.mpr ⟨x, hxz, hxK⟩, hxz⟩
      have hSin_vol : VJ - ε ≤ (S_in.card : ℝ) * δ ^ d := by
        have hvol_le : ENNReal.ofReal (MeasureTheory.volume.real K) ≤
            ENNReal.ofReal ((S_in.card : ℝ) * δ ^ d) := by
          calc
            ENNReal.ofReal (MeasureTheory.volume.real K) = MeasureTheory.volume K := by
              rw [MeasureTheory.measureReal_def, ENNReal.ofReal_toReal hK_lt_top.ne]
            _ ≤ MeasureTheory.volume (⋃ z ∈ S_in, gridHalfOpenCube δ z) :=
              measure_mono hK_cov
            _ ≤ ∑ z ∈ S_in, MeasureTheory.volume (gridHalfOpenCube δ z) :=
              measure_biUnion_finset_le S_in _
            _ = ∑ _z ∈ S_in, ENNReal.ofReal (δ ^ d) :=
              Finset.sum_congr rfl fun z _ ↦ volume_gridHalfOpenCube hδ_pos.le z
            _ = ENNReal.ofReal ((S_in.card : ℝ) * δ ^ d) := by
              rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                ENNReal.ofReal_natCast]
        exact hVK_ge.trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le)
      have hSin_sub : ∀ z ∈ S_in,
          ((δ • intVec z) +ᵥ closedCube d ((1 - τ) * δ / 2)) ⊆ J := by
        intro z hz
        obtain ⟨x₀, hx₀H, hx₀K⟩ := hfin_in.mem_toFinset.mp hz
        have hx₀Q : x₀ ∈ gridClosedCube δ z :=
          gridHalfOpenCube_subset_gridClosedCube δ z hx₀H
        intro y hy
        have hyQ : y ∈ gridClosedCube δ z := by
          obtain ⟨u, hu, rfl⟩ := hy
          refine ⟨u, mem_closedCube_iff_abs.mpr fun i ↦ (mem_closedCube_iff_abs.mp hu i).trans ?_,
            rfl⟩
          nlinarith
        have hdist : dist y x₀ < η := by
          rw [dist_eq_norm]
          exact (norm_sub_le_of_mem_gridClosedCube hδ_pos.le hyQ hx₀Q).trans_lt hδ_diam
        exact interior_subset (hη_sub x₀ hx₀K (Metric.mem_ball.mpr hdist))
      have ha_half : 0 < (1 - τ) * δ / 2 := by
        have : 0 < 1 - τ := sub_pos.mpr hτ_lt_one
        positivity
      have hlim := (tendsto_ballCoveringNumber_closedCube d ha_half).const_mul (S_in.card : ℝ)
      have hlim_gt : a < (S_in.card : ℝ) *
          (((2 * ((1 - τ) * δ / 2)) ^ d / VB) * ballCoveringDensity d) := by
        have hrew : (S_in.card : ℝ) *
            (((2 * ((1 - τ) * δ / 2)) ^ d / VB) * ballCoveringDensity d) =
            (1 - τ) ^ d * ((S_in.card : ℝ) * δ ^ d) * κ := by
          have h2 : 2 * ((1 - τ) * δ / 2) = (1 - τ) * δ := by ring
          rw [h2, mul_pow]
          dsimp [κ]
          ring
        rw [hrew]
        have h1τ : 0 ≤ (1 - τ) ^ d := pow_nonneg (sub_nonneg.mpr hτ_lt_one.le) d
        have hle1 : (1 - τ) ^ d * (VJ - ε) ≤ (1 - τ) ^ d * ((S_in.card : ℝ) * δ ^ d) :=
          mul_le_mul_of_nonneg_left hSin_vol h1τ
        exact ha_lt.trans_le (mul_le_mul_of_nonneg_right hle1 hκ_pos.le)
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (gt_mem_nhds (by positivity : 0 < τ * δ / 2)),
        hlim.eventually (lt_mem_nhds hlim_gt)] with r (hr0 : 0 < r) (hr1 : r < τ * δ / 2) hgt
      have hN_le : (S_in.card : ℝ) *
          (ballCoveringNumber (closedCube d ((1 - τ) * δ / 2)) r : ℝ) ≤
          (ballCoveringNumber J r : ℝ) := by
        exact_mod_cast card_mul_ballCoveringNumber_shrunkCube_le hδ_pos hr0 hr1
          hJ.isBounded S_in hSin_sub
      have hmul : (S_in.card : ℝ) *
          ((ballCoveringNumber (closedCube d ((1 - τ) * δ / 2)) r : ℝ) * r ^ d) ≤
          (ballCoveringNumber J r : ℝ) * r ^ d := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hN_le (by positivity)
      exact lt_of_lt_of_le hgt hmul
  · change (VJ / VB) * ballCoveringDensity d < b at hb
    rw [htarget] at hb
    let ε : ℝ := (b / κ - VJ) / 2
    have hε_pos : 0 < ε := by
      have : VJ < b / κ := (lt_div_iff₀ hκ_pos).mpr hb
      dsimp [ε]
      linarith
    have hb_gt : (VJ + ε) * κ < b := by
      have hcalc : (VJ + ε) * κ = (VJ * κ + b) / 2 := by
        dsimp [ε]
        field_simp [hκ_pos.ne']
        ring
      linarith
    obtain ⟨U, hJU, hUopen, hUvol⟩ :=
      Set.exists_isOpen_lt_add J hJ_lt_top.ne (ENNReal.ofReal_pos.mpr hε_pos).ne'
    obtain ⟨η, hη_pos, hη_sub⟩ := exists_pos_ball_subset_of_isCompact hJ hUopen hJU
    let δ : ℝ := η / (2 * Real.sqrt d)
    have hδ_pos : 0 < δ := div_pos hη_pos (by positivity)
    have hδ_diam : Real.sqrt d * δ < η := by
      have heq : Real.sqrt d * δ = η / 2 := by
        dsimp [δ]
        field_simp [hd_pos.ne']
      rw [heq]
      exact half_lt_self hη_pos
    have hfin_out : {z : Fin d → ℤ | (gridClosedCube δ z ∩ J).Nonempty}.Finite :=
      finite_gridClosedCube_inter hδ_pos hJ.isBounded
    let S_out := hfin_out.toFinset
    have hJ_cov : J ⊆ ⋃ z ∈ S_out, gridClosedCube δ z := by
      intro x hxJ
      obtain ⟨z, hxz⟩ := exists_mem_gridHalfOpenCube hδ_pos x
      have hxzQ := gridHalfOpenCube_subset_gridClosedCube δ z hxz
      exact mem_iUnion₂.mpr ⟨z, hfin_out.mem_toFinset.mpr ⟨x, hxzQ, hxJ⟩, hxzQ⟩
    have hSout_U : (⋃ z ∈ S_out, gridHalfOpenCube δ z) ⊆ U := by
      intro y hy
      obtain ⟨z, hzS, hyH⟩ := mem_iUnion₂.mp hy
      obtain ⟨x₀, hx₀Q, hx₀J⟩ := hfin_out.mem_toFinset.mp hzS
      have hyQ := gridHalfOpenCube_subset_gridClosedCube δ z hyH
      have hdist : dist y x₀ < η := by
        rw [dist_eq_norm]
        exact (norm_sub_le_of_mem_gridClosedCube hδ_pos.le hyQ hx₀Q).trans_lt hδ_diam
      exact hη_sub x₀ hx₀J (Metric.mem_ball.mpr hdist)
    have hdisj_H : (S_out : Set (Fin d → ℤ)).PairwiseDisjoint (gridHalfOpenCube δ) :=
      fun _ _ _ _ hne ↦ disjoint_gridHalfOpenCube hδ_pos hne
    have hSout_vol : (S_out.card : ℝ) * δ ^ d ≤ VJ + ε := by
      have hvol_le : ENNReal.ofReal ((S_out.card : ℝ) * δ ^ d) ≤
          ENNReal.ofReal (VJ + ε) := by
        calc
          ENNReal.ofReal ((S_out.card : ℝ) * δ ^ d)
              = ∑ _z ∈ S_out, ENNReal.ofReal (δ ^ d) := by
                rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                  ENNReal.ofReal_natCast]
          _ = ∑ z ∈ S_out, MeasureTheory.volume (gridHalfOpenCube δ z) :=
                Finset.sum_congr rfl fun z _ ↦ (volume_gridHalfOpenCube hδ_pos.le z).symm
          _ = MeasureTheory.volume (⋃ z ∈ S_out, gridHalfOpenCube δ z) :=
                (measure_biUnion_finset hdisj_H fun z _ ↦
                  measurableSet_gridHalfOpenCube δ z).symm
          _ ≤ MeasureTheory.volume U := measure_mono hSout_U
          _ ≤ MeasureTheory.volume J + ENNReal.ofReal ε := hUvol.le
          _ = ENNReal.ofReal (VJ + ε) := by
                rw [hvolJ, ENNReal.ofReal_add hVJ_nonneg hε_pos.le]
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le
    have hlim := (tendsto_ballCoveringNumber_closedCube d (half_pos hδ_pos)).const_mul
      (S_out.card : ℝ)
    have hlim_lt : (S_out.card : ℝ) *
        (((2 * (δ / 2)) ^ d / VB) * ballCoveringDensity d) < b := by
      have hrew : (S_out.card : ℝ) * (((2 * (δ / 2)) ^ d / VB) * ballCoveringDensity d) =
          ((S_out.card : ℝ) * δ ^ d) * κ := by
        have h2 : 2 * (δ / 2) = δ := by ring
        rw [h2]
        dsimp [κ]
        ring
      rw [hrew]
      exact (mul_le_mul_of_nonneg_right hSout_vol hκ_pos.le).trans_lt hb_gt
    have hb_union : Bornology.IsBounded (⋃ z ∈ S_out, gridClosedCube δ z) := by
      refine (Bornology.isBounded_biUnion_finset S_out).mpr fun z _ ↦ ?_
      exact (isBounded_closedCube d (δ / 2)).vadd (δ • intVec z)
    filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hlim_lt)] with
      r (hr : 0 < r) hlt
    have hN_le : ballCoveringNumber J r ≤
        S_out.card * ballCoveringNumber (closedCube d (δ / 2)) r := by
      calc
        ballCoveringNumber J r ≤ ballCoveringNumber (⋃ z ∈ S_out, gridClosedCube δ z) r :=
          ballCoveringNumber_mono_set hJ_cov hb_union hr
        _ ≤ ∑ z ∈ S_out, ballCoveringNumber (gridClosedCube δ z) r :=
          ballCoveringNumber_biUnion_le S_out (gridClosedCube δ)
            (fun z _ ↦ (isBounded_closedCube d (δ / 2)).vadd (δ • intVec z)) hr
        _ = ∑ _z ∈ S_out, ballCoveringNumber (closedCube d (δ / 2)) r :=
          Finset.sum_congr rfl fun z _ ↦ ballCoveringNumber_vadd (δ • intVec z) _ r
        _ = S_out.card * ballCoveringNumber (closedCube d (δ / 2)) r := by
          rw [Finset.sum_const, smul_eq_mul]
    have hN_real : (ballCoveringNumber J r : ℝ) * r ^ d ≤
        (S_out.card : ℝ) * ((ballCoveringNumber (closedCube d (δ / 2)) r : ℝ) * r ^ d) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast hN_le
    exact hN_real.trans_lt hlt

/-- Asymptotic `r`-ball covering formula (`r → 0⁺`) for closed Euclidean balls
`Metric.closedBall x R` (`1 ≤ d`, `0 ≤ R`). -/
theorem tendsto_ballCoveringNumber_closedBall {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun r : ℝ ↦ (ballCoveringNumber (Metric.closedBall x R) r : ℝ) * r ^ d)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (R ^ d * ballCoveringDensity d)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨0, WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), fun h ↦ ?_⟩
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, by omega⟩) h
    simp at h0
  have hsub : frontier (Metric.closedBall x R) ⊆ Metric.sphere x R := by
    rw [frontier, Metric.isClosed_closedBall.closure_eq, ← Metric.closedBall_sdiff_ball]
    exact sdiff_subset_sdiff_right
      (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball)
  have hfront : MeasureTheory.volume (frontier (Metric.closedBall x R)) = 0 :=
    measure_mono_null hsub (Measure.addHaar_sphere MeasureTheory.volume x R)
  have hvol : MeasureTheory.volume.real (Metric.closedBall x R) /
      MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) = R ^ d := by
    have hVB : MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
      (volume_real_closedBall_unit_pos d).ne'
    rw [Measure.addHaar_real_closedBall' MeasureTheory.volume x hR, finrank_euclideanSpace_fin,
      mul_div_cancel_right₀ _ hVB]
  simpa [hvol] using tendsto_ballCoveringNumber_mul_pow hd (isCompact_closedBall x R) hfront

end EuclideanSpace
