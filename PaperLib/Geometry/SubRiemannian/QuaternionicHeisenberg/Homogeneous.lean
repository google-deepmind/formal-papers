module

public import PaperLib.Analysis.HomogeneousGroup.PolarDecomposition
public import PaperLib.Geometry.SubRiemannian.CarnotGroup
public import PaperLib.Geometry.SubRiemannian.QuaternionicHeisenberg.Basic

import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Homogeneous Lie Group Structure, Carnot Structure, and Quaternionic Quasi-Norms

This module equips `QuaternionicHeisenberg n` with global real coordinates $\mathbb{R}^{4n+3}$,
canonical bi-invariant Lebesgue Haar measure $dq\,dt$, the `SmoothHomogeneousGroup` instance
of homogeneous dimension $Q = 4n + 6$, the step-two `CarnotGroup` instance for $n \ge 1$, the
general equivalence theorem `HomogeneousGroup.IsQuasiNorm.equiv` for continuous homogeneous
quasi-norms, concrete `IsQuasiNorm` instances for the Korányi–Cygan norm, Folland–Stein gauge,
$\alpha$-norms ($\alpha > 0$), and max-type norm, and the non-homogeneity and non-equivalence of
the Euclidean box norm.

## Main declarations

- `QuaternionicHeisenberg.horizLinearIsometryEquiv`, `QuaternionicHeisenberg.coords`,
  `QuaternionicHeisenberg.homeomorphEuclideanProd`, `QuaternionicHeisenberg.instMeasureSpace`,
  `QuaternionicHeisenberg.volume_eq_map_euclideanProd`: global $\mathbb{R}^{4n+3}$ coordinates,
  Euclidean product coordinates $(\mathbb{R}^4)^n \times \mathbb{R}^3$, and bi-invariant Lebesgue
  Haar measure.
- `QuaternionicHeisenberg.instSmoothHomogeneousGroup`, `QuaternionicHeisenberg.homDim_eq`,
  `QuaternionicHeisenberg.instCarnotGroup`: `SmoothHomogeneousGroup` structure ($Q = 4n + 6$),
  Haar measure dilation scaling, and step-two `CarnotGroup` structure ($n \ge 1$).
- `HomogeneousGroup.IsQuasiNorm.equiv`: two-sided equivalence of any two continuous homogeneous
  quasi-norms on any homogeneous group.
- `QuaternionicHeisenberg.follandSteinGauge`, `QuaternionicHeisenberg.alphaNorm`,
  `QuaternionicHeisenberg.maxNorm`, `QuaternionicHeisenberg.boxNorm`,
  `QuaternionicHeisenberg.not_homogeneous_boxNorm`,
  `QuaternionicHeisenberg.not_equiv_boxNorm_koranyiNorm`: concrete quaternionic homogeneous
  quasi-norms, explicit norm comparison bounds, and Euclidean non-homogeneity of the box norm.

## References

* A. O. Ariyo, M. E. Egwe, *Equivalence of Quaternionic Heisenberg Homogeneous Quasi-norms*,
  arXiv:2509.06961 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Quaternion Topology commutatorElement

namespace HomogeneousGroup.IsQuasiNorm

/-- **Global equivalence of continuous homogeneous quasi-norms**: any two homogeneous quasi-norms
`N₁` and `N₂` on a homogeneous group `G` satisfy a uniform two-sided bound
`c₁ * N₁ x ≤ N₂ x ≤ c₂ * N₁ x` with `0 < c₁ ≤ c₂`. -/
theorem equiv {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]
    (N₁ N₂ : G → ℝ) [IsQuasiNorm N₁] [IsQuasiNorm N₂] :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ x : G, c₁ * N₁ x ≤ N₂ x ∧ N₂ x ≤ c₂ * N₁ x := by
  obtain ⟨a₁, b₁, ha₁, hab₁, h₁⟩ := equiv_homNorm (N := N₁)
  obtain ⟨a₂, b₂, ha₂, hab₂, h₂⟩ := equiv_homNorm (N := N₂)
  have hb₁ : 0 < b₁ := ha₁.trans_le hab₁
  have hc₁ : 0 < a₂ / b₁ := div_pos ha₂ hb₁
  have hle : a₂ / b₁ ≤ b₂ / a₁ :=
    div_le_div₀ (ha₂.trans_le hab₂).le hab₂ ha₁ hab₁
  refine ⟨a₂ / b₁, b₂ / a₁, hc₁, hle, fun x ↦ ⟨?_, ?_⟩⟩
  · have hlo : N₁ x / b₁ ≤ homNorm x := (div_le_iff₀' hb₁).mpr (h₁ x).2
    calc (a₂ / b₁) * N₁ x = a₂ * (N₁ x / b₁) := by ring
      _ ≤ a₂ * homNorm x := mul_le_mul_of_nonneg_left hlo ha₂.le
      _ ≤ N₂ x := (h₂ x).1
  · have hhi : homNorm x ≤ N₁ x / a₁ := (le_div_iff₀' ha₁).mpr (h₁ x).1
    calc N₂ x ≤ b₂ * homNorm x := (h₂ x).2
      _ ≤ b₂ * (N₁ x / a₁) := mul_le_mul_of_nonneg_left hhi (ha₂.trans_le hab₂).le
      _ = (b₂ / a₁) * N₁ x := by ring

end HomogeneousGroup.IsQuasiNorm

namespace QuaternionicHeisenberg

/-! ### 1. Global Real Coordinates and Bi-Invariant Lebesgue Haar Measure -/

section CoordinatesAndMeasure

private noncomputable def horizIndexEquiv (n : ℕ) :
    (Σ _ : Fin n, Fin 4) ≃ Fin (4 * n) :=
  (Equiv.sigmaEquivProd (Fin n) (Fin 4)).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 4)))

private noncomputable def horizToEuclideanProd (n : ℕ) :
    PiLp 2 (fun _ : Fin n ↦ ℍ) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 4)) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ : Fin n ↦ Quaternion.linearIsometryEquivTuple

/-- Canonical real-linear isometric equivalence identifying the horizontal quaternionic space
`PiLp 2 (fun _ : Fin n ↦ ℍ)` with `EuclideanSpace ℝ (Fin (4 * n))`. -/
noncomputable def horizLinearIsometryEquiv (n : ℕ) :
    PiLp 2 (fun _ : Fin n ↦ ℍ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (4 * n)) :=
  (horizToEuclideanProd n).trans
    ((LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Fin 4) ↦ ℝ)).symm.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (horizIndexEquiv n)))

/-- `horizLinearIsometryEquiv n` preserves the Euclidean norm on `PiLp 2 (fun _ : Fin n ↦ ℍ)`. -/
theorem norm_horizLinearIsometryEquiv (n : ℕ) (q : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    ‖horizLinearIsometryEquiv n q‖ = ‖q‖ :=
  (horizLinearIsometryEquiv n).norm_map q

/-- `(horizLinearIsometryEquiv n).symm` preserves the Euclidean norm. -/
theorem norm_horizLinearIsometryEquiv_symm (n : ℕ) (v : EuclideanSpace ℝ (Fin (4 * n))) :
    ‖(horizLinearIsometryEquiv n).symm v‖ = ‖v‖ :=
  (horizLinearIsometryEquiv n).symm.norm_map v

/-- Global coordinate homeomorphism `QuaternionicHeisenberg n ≃ₜ (Fin (4 * n + 3) → ℝ)`. -/
noncomputable def coords {n : ℕ} : QuaternionicHeisenberg n ≃ₜ (Fin (4 * n + 3) → ℝ) where
  toFun p i :=
    if h : i.val < 4 * n then horizLinearIsometryEquiv n p.horiz ⟨i.val, h⟩
    else p.vert ⟨i.val - 4 * n, by omega⟩
  invFun u :=
    ⟨(horizLinearIsometryEquiv n).symm (WithLp.toLp 2 fun k : Fin (4 * n) ↦ u ⟨k.val, by omega⟩),
     WithLp.toLp 2 fun k : Fin 3 ↦ u ⟨4 * n + k.val, by omega⟩⟩
  left_inv p := by
    refine QuaternionicHeisenberg.ext ?_ ?_
    · refine (horizLinearIsometryEquiv n).injective ?_
      refine PiLp.ext fun k ↦ ?_
      simp
    · refine PiLp.ext fun k ↦ ?_
      simp [show ¬ (4 * n + k.val < 4 * n) by omega]
  right_inv u := by
    ext i
    dsimp only
    split_ifs with h
    · simp
    · have hidx : (⟨4 * n + (i.val - 4 * n), by omega⟩ : Fin (4 * n + 3)) = i := by
        ext; dsimp; omega
      change u ⟨4 * n + (i.val - 4 * n), by omega⟩ = u i
      rw [hidx]
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_
    dsimp only
    split_ifs with h
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin (4 * n) ↦ ℝ) ⟨i.val, h⟩).comp
        ((horizLinearIsometryEquiv n).continuous.comp continuous_horiz))
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) ⟨i.val - 4 * n, by omega⟩).comp
        continuous_vert)
  continuous_invFun := by
    have hfun : (fun u : Fin (4 * n + 3) → ℝ ↦
        (⟨(horizLinearIsometryEquiv n).symm
            (WithLp.toLp 2 fun k : Fin (4 * n) ↦ u ⟨k.val, by omega⟩),
          WithLp.toLp 2 fun k : Fin 3 ↦ u ⟨4 * n + k.val, by omega⟩⟩ :
            QuaternionicHeisenberg n)) =
        fun u ↦ homeomorphProd.symm
          ((horizLinearIsometryEquiv n).symm
            (WithLp.toLp 2 fun k : Fin (4 * n) ↦ u ⟨k.val, by omega⟩),
           WithLp.toLp 2 fun k : Fin 3 ↦ u ⟨4 * n + k.val, by omega⟩) := by
      funext u; simp only [homeomorphProd_symm_apply]
    rw [hfun]
    refine homeomorphProd.symm.continuous.comp (Continuous.prodMk ?_ ?_)
    · refine (horizLinearIsometryEquiv n).symm.continuous.comp ?_
      exact (PiLp.continuous_toLp 2 (fun _ : Fin (4 * n) ↦ ℝ)).comp
        (continuous_pi fun k ↦ continuous_apply (⟨k.val, by omega⟩ : Fin (4 * n + 3)))
    · exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
        (continuous_pi fun k ↦ continuous_apply (⟨4 * n + k.val, by omega⟩ : Fin (4 * n + 3)))

@[simp] private theorem coords_apply_lt {n : ℕ} (p : QuaternionicHeisenberg n)
    (k : Fin (4 * n)) :
    coords p ⟨k.val, by omega⟩ = horizLinearIsometryEquiv n p.horiz k := by
  change (if h : (⟨k.val, by omega⟩ : Fin (4 * n + 3)).val < 4 * n then
    horizLinearIsometryEquiv n p.horiz ⟨_, h⟩ else p.vert _) = _
  split_ifs with h
  · rfl
  · exact absurd k.isLt h

@[simp] private theorem coords_apply_add {n : ℕ} (p : QuaternionicHeisenberg n)
    (k : Fin 3) :
    coords p ⟨4 * n + k.val, by omega⟩ = p.vert k := by
  change (if h : (⟨4 * n + k.val, by omega⟩ : Fin (4 * n + 3)).val < 4 * n then
    horizLinearIsometryEquiv n p.horiz ⟨_, h⟩ else p.vert _) = _
  split_ifs with h
  · exfalso; dsimp at h; omega
  · exact congrArg p.vert (Fin.ext (by dsimp; omega))

@[simp] private theorem coords_symm_horiz {n : ℕ} (u : Fin (4 * n + 3) → ℝ) :
    (coords (n := n).symm u).horiz =
      (horizLinearIsometryEquiv n).symm
        (WithLp.toLp 2 fun k : Fin (4 * n) ↦ u ⟨k.val, by omega⟩) := by
  rfl

@[simp] private theorem coords_symm_vert {n : ℕ} (u : Fin (4 * n + 3) → ℝ) :
    (coords (n := n).symm u).vert =
      WithLp.toLp 2 fun k : Fin 3 ↦ u ⟨4 * n + k.val, by omega⟩ := by
  rfl

/-- Coordinate homeomorphism identifying `QuaternionicHeisenberg n` with the Euclidean product
`(Fin n → EuclideanSpace ℝ (Fin 4)) × EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def homeomorphEuclideanProd {n : ℕ} :
    QuaternionicHeisenberg n ≃ₜ
      (Fin n → EuclideanSpace ℝ (Fin 4)) × EuclideanSpace ℝ (Fin 3) :=
  homeomorphProd.trans
    (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℍ)).toHomeomorph.trans
      (Homeomorph.piCongrRight fun _ ↦
        Quaternion.linearIsometryEquivTuple.toHomeomorph)).prodCongr (Homeomorph.refl _))

@[simp, grind =]
theorem homeomorphEuclideanProd_apply {n : ℕ} (p : QuaternionicHeisenberg n) :
    homeomorphEuclideanProd p =
      (fun j ↦ Quaternion.linearIsometryEquivTuple (p.horiz.ofLp j), p.vert) := by
  rw [homeomorphEuclideanProd, Homeomorph.trans_apply, homeomorphProd_apply]
  exact Prod.ext (funext fun _ ↦ rfl) rfl

@[simp, grind =]
theorem homeomorphEuclideanProd_symm_apply {n : ℕ}
    (x : (Fin n → EuclideanSpace ℝ (Fin 4)) × EuclideanSpace ℝ (Fin 3)) :
    homeomorphEuclideanProd.symm x =
      ⟨WithLp.toLp 2 fun j ↦ Quaternion.linearIsometryEquivTuple.symm (x.1 j), x.2⟩ := by
  rw [homeomorphEuclideanProd, Homeomorph.symm_trans_apply]
  change homeomorphProd.symm
    (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℍ)).toHomeomorph.trans
        (Homeomorph.piCongrRight fun _ ↦
          Quaternion.linearIsometryEquivTuple.toHomeomorph)).symm x.1, x.2) = _
  rw [homeomorphProd_symm_apply]
  exact QuaternionicHeisenberg.ext (PiLp.ext fun _ ↦ rfl) rfl

/-- Canonical Borel `MeasureSpace` on `QuaternionicHeisenberg n` given by the pushforward of
Lebesgue measure on `ℝ^{4n+3}` along `coords.symm`. -/
noncomputable instance instMeasureSpace {n : ℕ} : MeasureSpace (QuaternionicHeisenberg n) where
  toMeasurableSpace := borel _
  volume := @Measure.map _ _ _ (borel _) (coords (n := n)).symm volume

/-- `QuaternionicHeisenberg n` is a Borel measurable space. -/
instance instBorelSpace {n : ℕ} : BorelSpace (QuaternionicHeisenberg n) := ⟨rfl⟩

/-- Measurable coordinate equivalence `QuaternionicHeisenberg n ≃ᵐ (Fin (4 * n + 3) → ℝ)`. -/
noncomputable def measurableEquivCoords {n : ℕ} :
    QuaternionicHeisenberg n ≃ᵐ (Fin (4 * n + 3) → ℝ) :=
  coords.toMeasurableEquiv

/-- Measurable equivalence identifying `QuaternionicHeisenberg n` with
`(Fin n → EuclideanSpace ℝ (Fin 4)) × EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def measurableEquivEuclideanProd {n : ℕ} :
    QuaternionicHeisenberg n ≃ᵐ
      (Fin n → EuclideanSpace ℝ (Fin 4)) × EuclideanSpace ℝ (Fin 3) :=
  homeomorphEuclideanProd.toMeasurableEquiv

/-- Definitional formula for `volume` on `QuaternionicHeisenberg n`. -/
theorem volume_def {n : ℕ} :
    (volume : Measure (QuaternionicHeisenberg n)) =
      Measure.map (coords (n := n)).symm volume := by
  rfl

private noncomputable def splitCoordsEquiv (n : ℕ) :
    (Fin (4 * n + 3) → ℝ) ≃ᵐ (Fin (4 * n) → ℝ) × (Fin 3 → ℝ) :=
  let eL : Fin (4 * n) ≃ {i : Fin (4 * n + 3) // i.val < 4 * n} :=
    ⟨fun k ↦ ⟨⟨k.val, by omega⟩, k.isLt⟩, fun i ↦ ⟨i.val.val, i.property⟩,
      fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩
  let eR : Fin 3 ≃ {i : Fin (4 * n + 3) // ¬ i.val < 4 * n} :=
    ⟨fun k ↦ ⟨⟨4 * n + k.val, by omega⟩, by dsimp; omega⟩,
      fun i ↦ ⟨i.val.val - 4 * n, by have := i.val.isLt; have := i.property; omega⟩,
      fun _ ↦ by ext; dsimp; omega, fun i ↦ by ext; dsimp; have := i.property; omega⟩
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (4 * n + 3) ↦ ℝ) (fun i ↦ i.val < 4 * n)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.arrowCongr' eL.symm (.refl ℝ))
      (MeasurableEquiv.arrowCongr' eR.symm (.refl ℝ)))

private theorem measurePreserving_splitCoordsEquiv (n : ℕ) :
    MeasurePreserving (splitCoordsEquiv n) volume volume := by
  let eL : Fin (4 * n) ≃ {i : Fin (4 * n + 3) // i.val < 4 * n} :=
    ⟨fun k ↦ ⟨⟨k.val, by omega⟩, k.isLt⟩, fun i ↦ ⟨i.val.val, i.property⟩,
      fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩
  let eR : Fin 3 ≃ {i : Fin (4 * n + 3) // ¬ i.val < 4 * n} :=
    ⟨fun k ↦ ⟨⟨4 * n + k.val, by omega⟩, by dsimp; omega⟩,
      fun i ↦ ⟨i.val.val - 4 * n, by have := i.val.isLt; have := i.property; omega⟩,
      fun _ ↦ by ext; dsimp; omega, fun i ↦ by ext; dsimp; have := i.property; omega⟩
  exact ((volume_preserving_arrowCongr' eL.symm (.refl ℝ) (MeasurePreserving.id volume)).prod
      (volume_preserving_arrowCongr' eR.symm (.refl ℝ) (MeasurePreserving.id volume))).comp
    (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin (4 * n + 3) ↦ ℝ)
      (fun i ↦ i.val < 4 * n))

private theorem splitCoordsEquiv_symm_apply {n : ℕ} (p : (Fin (4 * n) → ℝ) × (Fin 3 → ℝ))
    (i : Fin (4 * n + 3)) :
    (splitCoordsEquiv n).symm p i =
      if h : i.val < 4 * n then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - 4 * n, by omega⟩ := by
  have h1 : splitCoordsEquiv n
      (fun j : Fin (4 * n + 3) ↦
        if h : j.val < 4 * n then p.1 ⟨j.val, h⟩ else p.2 ⟨j.val - 4 * n, by omega⟩) = p := by
    ext k
    · change (if h : (⟨k.val, _⟩ : Fin (4 * n + 3)).val < 4 * n then
        p.1 ⟨(⟨k.val, _⟩ : Fin (4 * n + 3)).val, h⟩ else _) = p.1 k
      split_ifs with h
      · exact congrArg p.1 (Fin.ext rfl)
      · exact absurd k.isLt h
    · change (if h : (⟨4 * n + k.val, _⟩ : Fin (4 * n + 3)).val < 4 * n then
        _ else p.2 ⟨(⟨4 * n + k.val, _⟩ : Fin (4 * n + 3)).val - 4 * n, _⟩) = p.2 k
      split_ifs with h
      · exfalso; dsimp at h; omega
      · exact congrArg p.2 (Fin.ext (by dsimp; omega))
  exact congrFun ((splitCoordsEquiv n).symm_apply_eq.mpr h1.symm) i

private theorem splitCoordsEquiv_symm_horiz {n : ℕ} (p : (Fin (4 * n) → ℝ) × (Fin 3 → ℝ)) :
    ((coords (n := n)).symm ((splitCoordsEquiv n).symm p)).horiz =
      (horizLinearIsometryEquiv n).symm (WithLp.toLp 2 p.1) := by
  refine congrArg (horizLinearIsometryEquiv n).symm (PiLp.ext fun k ↦ ?_)
  change (splitCoordsEquiv n).symm p ⟨k.val, by omega⟩ = p.1 k
  rw [splitCoordsEquiv_symm_apply]
  split_ifs with h
  · rfl
  · exact absurd k.isLt h

private theorem splitCoordsEquiv_symm_vert {n : ℕ} (p : (Fin (4 * n) → ℝ) × (Fin 3 → ℝ)) :
    ((coords (n := n)).symm ((splitCoordsEquiv n).symm p)).vert = WithLp.toLp 2 p.2 := by
  refine PiLp.ext fun k ↦ ?_
  change (splitCoordsEquiv n).symm p ⟨4 * n + k.val, by omega⟩ = p.2 k
  rw [splitCoordsEquiv_symm_apply]
  split_ifs with h
  · exfalso; dsimp at h; omega
  · exact congrArg p.2 (Fin.ext (by dsimp; omega))

/-- The canonical Haar measure `volume` on `QuaternionicHeisenberg n` coincides with the Lebesgue
pushforward `(homeomorphEuclideanProd).symm` from `(ℝ⁴)^n × ℝ³`. -/
theorem volume_eq_map_euclideanProd {n : ℕ} :
    (volume : Measure (QuaternionicHeisenberg n)) =
      Measure.map (homeomorphEuclideanProd (n := n)).symm volume := by
  let e1 : (Fin (4 * n) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (4 * n)) :=
    MeasurableEquiv.toLp 2 (Fin (4 * n) → ℝ)
  let e2 : EuclideanSpace ℝ (Fin (4 * n)) ≃ᵐ
      PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 4)) :=
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (horizIndexEquiv n)).symm.trans
      (LinearIsometryEquiv.piLpCurry ℝ 2
        (fun (_ : Fin n) (_ : Fin 4) ↦ ℝ))).toHomeomorph.toMeasurableEquiv
  let e3 : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 4)) ≃ᵐ
      (Fin n → EuclideanSpace ℝ (Fin 4)) :=
    (MeasurableEquiv.toLp 2 (Fin n → EuclideanSpace ℝ (Fin 4))).symm
  let eH : (Fin (4 * n) → ℝ) ≃ᵐ (Fin n → EuclideanSpace ℝ (Fin 4)) :=
    (e1.trans e2).trans e3
  let eV : (Fin 3 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
    MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  let eFull : (Fin (4 * n + 3) → ℝ) ≃ᵐ
      (Fin n → EuclideanSpace ℝ (Fin 4)) × EuclideanSpace ℝ (Fin 3) :=
    (splitCoordsEquiv n).trans (MeasurableEquiv.prodCongr eH eV)
  have he1 : MeasurePreserving e1 volume volume := PiLp.volume_preserving_toLp (Fin (4 * n))
  have he2 : MeasurePreserving e2 volume volume :=
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (horizIndexEquiv n)).symm.trans
      (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Fin 4) ↦ ℝ))).measurePreserving
  have he3 : MeasurePreserving e3 volume volume :=
    PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 4))
  have heV : MeasurePreserving eV volume volume := PiLp.volume_preserving_toLp (Fin 3)
  have heFull : MeasurePreserving eFull volume volume :=
    ((he3.comp (he2.comp he1)).prod heV).comp (measurePreserving_splitCoordsEquiv n)
  have hcomp : ((coords (n := n)).symm : (Fin (4 * n + 3) → ℝ) → QuaternionicHeisenberg n) =
      (homeomorphEuclideanProd (n := n)).symm ∘ eFull := by
    funext u
    refine QuaternionicHeisenberg.ext ?_ ?_
    · refine (horizToEuclideanProd n).injective (PiLp.ext fun j ↦ ?_)
      have hj : ∀ a : PiLp 2 (fun _ : Fin n ↦ ℍ),
          (horizToEuclideanProd n a).ofLp j = Quaternion.linearIsometryEquivTuple (a.ofLp j) :=
        fun _ ↦ rfl
      rw [Function.comp_apply, homeomorphEuclideanProd_symm_apply]
      conv_rhs => dsimp only; rw [hj, WithLp.ofLp_toLp, LinearIsometryEquiv.apply_symm_apply]
      have hsplit : u = (splitCoordsEquiv n).symm (splitCoordsEquiv n u) :=
        ((splitCoordsEquiv n).symm_apply_apply u).symm
      have hcoord_eq : ((coords (n := n)).symm u).horiz =
          (horizLinearIsometryEquiv n).symm (WithLp.toLp 2 (splitCoordsEquiv n u).1) := by
        rw [← splitCoordsEquiv_symm_horiz (splitCoordsEquiv n u), ← hsplit]
      rw [hcoord_eq]
      change (horizToEuclideanProd n ((horizToEuclideanProd n).symm
        (((LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Fin 4) ↦ ℝ)).symm.trans
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (horizIndexEquiv n))).symm
            (WithLp.toLp 2 (splitCoordsEquiv n u).1)))).ofLp j = _
      rw [LinearIsometryEquiv.apply_symm_apply]
      rfl
    · have hsplit : u = (splitCoordsEquiv n).symm (splitCoordsEquiv n u) :=
        ((splitCoordsEquiv n).symm_apply_apply u).symm
      rw [Function.comp_apply, homeomorphEuclideanProd_symm_apply]
      conv_lhs => rw [hsplit, splitCoordsEquiv_symm_vert]
      rfl
  rw [volume_def, hcomp, ← Measure.map_map (homeomorphEuclideanProd.symm.continuous.measurable)
    eFull.measurable, heFull.map_eq]

private theorem measurePreserving_shear {n : ℕ}
    {fx : (Fin (4 * n) → ℝ) → (Fin (4 * n) → ℝ)}
    {φ : (Fin (4 * n) → ℝ) → (Fin 3 → ℝ)}
    (hfx : MeasurePreserving fx volume volume)
    (hφ : Continuous φ) :
    MeasurePreserving (fun p : (Fin (4 * n) → ℝ) × (Fin 3 → ℝ) ↦ (fx p.1, p.2 + φ p.1))
      volume volume := by
  rw [Measure.volume_eq_prod]
  exact MeasurePreserving.skew_product hfx
    (continuous_snd.add (hφ.comp continuous_fst)).measurable
    (Eventually.of_forall fun p ↦ (measurePreserving_add_right volume (φ p)).map_eq)

private theorem map_volume_eq_self {n : ℕ}
    {f : QuaternionicHeisenberg n → QuaternionicHeisenberg n}
    {F : (Fin (4 * n) → ℝ) × (Fin 3 → ℝ) → (Fin (4 * n) → ℝ) × (Fin 3 → ℝ)}
    (hf : Measurable f) (hF : MeasurePreserving F volume volume)
    (hconj : f ∘ ((coords (n := n)).symm ∘ (splitCoordsEquiv n).symm) =
      ((coords (n := n)).symm ∘ (splitCoordsEquiv n).symm) ∘ F) :
    Measure.map f (volume : Measure (QuaternionicHeisenberg n)) = volume := by
  have hmp_sc : MeasurePreserving ((splitCoordsEquiv n).symm) volume volume :=
    (measurePreserving_splitCoordsEquiv n).symm
  have hmeas_sc : Measurable ((coords (n := n)).symm ∘ (splitCoordsEquiv n).symm) :=
    coords.symm.continuous.measurable.comp (splitCoordsEquiv n).symm.measurable
  rw [volume_def, ← hmp_sc.map_eq,
    Measure.map_map coords.symm.continuous.measurable (splitCoordsEquiv n).symm.measurable,
    Measure.map_map hf hmeas_sc, hconj, ← Measure.map_map hmeas_sc hF.measurable, hF.map_eq]

/-- Lebesgue pushforward `volume` on `QuaternionicHeisenberg n` is left-invariant. -/
instance instIsMulLeftInvariantVolume {n : ℕ} :
    (volume : Measure (QuaternionicHeisenberg n)).IsMulLeftInvariant where
  map_mul_left_eq_self g := by
    let ug : Fin (4 * n) → ℝ := (horizLinearIsometryEquiv n g.horiz).ofLp
    let vg : Fin 3 → ℝ := g.vert.ofLp
    let φ : (Fin (4 * n) → ℝ) → (Fin 3 → ℝ) := fun x ↦
      vg + ((2 : ℝ) • quatIm (quatDot
        ((horizLinearIsometryEquiv n).symm (WithLp.toLp 2 x)) g.horiz)).ofLp
    have hφ : Continuous φ :=
      continuous_const.add <| (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)).comp <|
        (quatIm.continuous.comp <| by
          let d : (Fin (4 * n) → ℝ) → PiLp 2 (fun _ : Fin n ↦ ℍ) :=
            fun x ↦ (horizLinearIsometryEquiv n).symm (WithLp.toLp 2 x)
          have hd : Continuous d :=
            (horizLinearIsometryEquiv n).symm.continuous.comp
              (PiLp.continuous_toLp 2 (fun _ : Fin (4 * n) ↦ ℝ))
          simp_rw [quatDot_def]
          classical
          have hsum : ∀ s : Finset (Fin n), Continuous
              (fun x : Fin (4 * n) → ℝ ↦ ∑ j ∈ s, (d x).ofLp j * star (g.horiz.ofLp j)) :=
            fun s ↦ Finset.induction_on s continuous_const fun a s ha ih ↦ by
              simp_rw [Finset.sum_insert ha]
              exact (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℍ) a).comp hd).mul
                continuous_const).add ih
          exact hsum Finset.univ).const_smul (2 : ℝ)
    refine map_volume_eq_self (continuous_const_mul g).measurable
      (measurePreserving_shear (measurePreserving_add_left volume ug) hφ) ?_
    funext p
    refine QuaternionicHeisenberg.ext ?_ ?_
    · simp only [Function.comp_apply, mul_horiz, splitCoordsEquiv_symm_horiz]
      refine (horizLinearIsometryEquiv n).injective ?_
      simp [ug, map_add]
    · simp only [Function.comp_apply, mul_vert, splitCoordsEquiv_symm_horiz,
        splitCoordsEquiv_symm_vert]
      refine PiLp.ext fun k ↦ ?_
      simp [vg, φ, add_left_comm, add_assoc]

/-- Lebesgue pushforward `volume` on `QuaternionicHeisenberg n` is right-invariant. -/
instance instIsMulRightInvariantVolume {n : ℕ} :
    (volume : Measure (QuaternionicHeisenberg n)).IsMulRightInvariant where
  map_mul_right_eq_self g := by
    let ug : Fin (4 * n) → ℝ := (horizLinearIsometryEquiv n g.horiz).ofLp
    let vg : Fin 3 → ℝ := g.vert.ofLp
    let ψ : (Fin (4 * n) → ℝ) → (Fin 3 → ℝ) := fun x ↦
      vg + ((2 : ℝ) • quatIm (quatDot g.horiz
        ((horizLinearIsometryEquiv n).symm (WithLp.toLp 2 x)))).ofLp
    have hψ : Continuous ψ :=
      continuous_const.add <| (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)).comp <|
        (quatIm.continuous.comp <| by
          let d : (Fin (4 * n) → ℝ) → PiLp 2 (fun _ : Fin n ↦ ℍ) :=
            fun x ↦ (horizLinearIsometryEquiv n).symm (WithLp.toLp 2 x)
          have hd : Continuous d :=
            (horizLinearIsometryEquiv n).symm.continuous.comp
              (PiLp.continuous_toLp 2 (fun _ : Fin (4 * n) ↦ ℝ))
          simp_rw [quatDot_def]
          classical
          have hsum : ∀ s : Finset (Fin n), Continuous
              (fun x : Fin (4 * n) → ℝ ↦ ∑ j ∈ s, g.horiz.ofLp j * star ((d x).ofLp j)) :=
            fun s ↦ Finset.induction_on s continuous_const fun a s ha ih ↦ by
              simp_rw [Finset.sum_insert ha]
              exact (continuous_const.mul
                (continuous_star.comp
                  ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℍ) a).comp hd))).add ih
          exact hsum Finset.univ).const_smul (2 : ℝ)
    refine map_volume_eq_self (continuous_mul_const g).measurable
      (measurePreserving_shear (measurePreserving_add_right volume ug) hψ) ?_
    funext p
    refine QuaternionicHeisenberg.ext ?_ ?_
    · simp only [Function.comp_apply, mul_horiz, splitCoordsEquiv_symm_horiz]
      refine (horizLinearIsometryEquiv n).injective ?_
      simp [ug, map_add]
    · simp only [Function.comp_apply, mul_vert, splitCoordsEquiv_symm_horiz,
        splitCoordsEquiv_symm_vert]
      refine PiLp.ext fun k ↦ ?_
      simp [vg, ψ, add_assoc]

/-- Lebesgue pushforward `volume` on `QuaternionicHeisenberg n` is inversion-invariant. -/
instance instIsInvInvariantVolume {n : ℕ} :
    (volume : Measure (QuaternionicHeisenberg n)).IsInvInvariant where
  inv_eq_self := by
    rw [Measure.inv_def]
    refine map_volume_eq_self continuous_inv.measurable
      ((Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)) ?_
    funext p
    refine QuaternionicHeisenberg.ext ?_ ?_
    · simp only [Function.comp_apply, inv_horiz, splitCoordsEquiv_symm_horiz]
      refine (horizLinearIsometryEquiv n).injective ?_
      simp [map_neg]
    · simp only [Function.comp_apply, inv_vert, splitCoordsEquiv_symm_vert]
      simp

/-- Every singleton in `QuaternionicHeisenberg n` has zero Lebesgue volume. -/
instance instNullSingletonClassVolume {n : ℕ} :
    MeasureTheory.NullSingletonClass (volume : Measure (QuaternionicHeisenberg n)) where
  measure_singleton p := by
    rw [volume_def, Measure.map_apply coords.symm.continuous.measurable (measurableSet_singleton p)]
    have hpre : (coords (n := n)).symm ⁻¹' {p} = {coords p} := by
      ext u; simp [coords.symm_apply_eq]
    rw [hpre]
    have : Nonempty (Fin (4 * n + 3)) := ⟨⟨4 * n, by omega⟩⟩
    exact measure_singleton (coords p)

end CoordinatesAndMeasure

/-! ### 2. `SmoothHomogeneousGroup` and `CarnotGroup` Structures -/

section HomogeneousAndCarnot

private noncomputable def horizCoordCLM (n : ℕ) :
    (Fin (4 * n + 3) → ℝ) →L[ℝ] PiLp 2 (fun _ : Fin n ↦ ℍ) :=
  (horizLinearIsometryEquiv n).symm.toContinuousLinearMap.comp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (4 * n) ↦ ℝ)).symm.toContinuousLinearMap.comp
      (LinearMap.toContinuousLinearMap
        { toFun := fun u k ↦ u ⟨k.val, by omega⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }))

private theorem horizCoordCLM_apply {n : ℕ} (u : Fin (4 * n + 3) → ℝ) :
    horizCoordCLM n u = (coords (n := n).symm u).horiz := by
  dsimp only [horizCoordCLM]
  rw [coords_symm_horiz]
  rfl

private noncomputable def quatDotCLB (n : ℕ) :
    PiLp 2 (fun _ : Fin n ↦ ℍ) →L[ℝ] PiLp 2 (fun _ : Fin n ↦ ℍ) →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ quatDot u v
            map_add' := fun v₁ v₂ ↦ quatDot_add_right u v₁ v₂
            map_smul' := fun r v ↦ quatDot_smul_right r u v }
      map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun v ↦ by
        exact quatDot_add_left u₁ u₂ v
      map_smul' := fun r u ↦ ContinuousLinearMap.ext fun v ↦ by
        exact quatDot_smul_left r u v }

private theorem quatDotCLB_apply {n : ℕ} (u v : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    quatDotCLB n u v = quatDot u v := by
  rfl

/-- `QuaternionicHeisenberg n` is a smooth homogeneous Lie group (`SmoothHomogeneousGroup`) of
topological dimension `4 * n + 3`, dilation weights `(1, ..., 1, 2, 2, 2)`, and homogeneous
dimension `4 * n + 6`. -/
noncomputable instance instSmoothHomogeneousGroup {n : ℕ} :
    SmoothHomogeneousGroup (QuaternionicHeisenberg n) where
  dim := 4 * n + 3
  coords := coords
  coords_one := by
    ext i
    change (if h : i.val < 4 * n then horizLinearIsometryEquiv n (0 : _) ⟨i.val, h⟩
      else (0 : EuclideanSpace ℝ (Fin 3)) ⟨i.val - 4 * n, _⟩) = 0
    split_ifs <;> simp
  weights := fun i ↦ if i.val < 4 * n then 1 else 2
  weights_pos i := by split_ifs <;> norm_num
  dilation_mul_raw {r} _ x y := by
    have hdil : ∀ z : QuaternionicHeisenberg n,
        coords.symm (fun i : Fin (4 * n + 3) ↦
          r ^ (if i.val < 4 * n then (1 : ℝ) else 2) * coords z i) = dilation r z := by
      intro z
      refine coords.injective ?_
      ext i
      rw [coords.apply_symm_apply]
      split_ifs with h
      · have hi : i = ⟨(⟨i.val, h⟩ : Fin (4 * n)).val, by omega⟩ := by ext; rfl
        rw [Real.rpow_one, hi, coords_apply_lt, coords_apply_lt]
        simp [dilation_horiz]
      · let k : Fin 3 := ⟨i.val - 4 * n, by omega⟩
        have hi : i = ⟨4 * n + k.val, by omega⟩ := by ext; dsimp [k]; omega
        rw [Real.rpow_two, hi, coords_apply_add, coords_apply_add]
        simp [dilation_vert]
    rw [hdil x, hdil y, hdil (x * y), map_mul]
  isLeftInvariant_haarMeasure := by
    change (volume : Measure (QuaternionicHeisenberg n)).IsMulLeftInvariant
    infer_instance
  isRightInvariant_haarMeasure := by
    change (volume : Measure (QuaternionicHeisenberg n)).IsMulRightInvariant
    infer_instance
  contDiff_mul_coords := by
    refine contDiff_pi.mpr fun i ↦ ?_
    have hfst : ∀ k : Fin (4 * n + 3),
        ContDiff ℝ ⊤ (fun p : (Fin (4 * n + 3) → ℝ) × (Fin (4 * n + 3) → ℝ) ↦ p.1 k) := fun k ↦
      (contDiff_apply ℝ (fun _ : Fin (4 * n + 3) ↦ ℝ) k).comp contDiff_fst
    have hsnd : ∀ k : Fin (4 * n + 3),
        ContDiff ℝ ⊤ (fun p : (Fin (4 * n + 3) → ℝ) × (Fin (4 * n + 3) → ℝ) ↦ p.2 k) := fun k ↦
      (contDiff_apply ℝ (fun _ : Fin (4 * n + 3) ↦ ℝ) k).comp contDiff_snd
    by_cases h : i.val < 4 * n
    · have hi : i = ⟨(⟨i.val, h⟩ : Fin (4 * n)).val, by omega⟩ := by ext; rfl
      rw [show (fun p : (Fin (4 * n + 3) → ℝ) × (Fin (4 * n + 3) → ℝ) ↦
          coords (coords.symm p.1 * coords.symm p.2) i) = fun p ↦ p.1 i + p.2 i by
        ext p
        rw [hi, coords_apply_lt]
        simp [mul_horiz, map_add, coords_symm_horiz]]
      exact (hfst i).add (hsnd i)
    · let k : Fin 3 := ⟨i.val - 4 * n, by omega⟩
      have hi : i = ⟨4 * n + k.val, by omega⟩ := by ext; dsimp [k]; omega
      have hb_eq : (fun p : (Fin (4 * n + 3) → ℝ) × (Fin (4 * n + 3) → ℝ) ↦
          coords (coords.symm p.1 * coords.symm p.2) i) =
          fun p ↦ p.1 i + p.2 i +
            2 * quatIm (quatDotCLB n (horizCoordCLM n p.2) (horizCoordCLM n p.1)) k := by
        ext p
        rw [hi, coords_apply_add]
        simp only [mul_vert, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, coords_symm_vert,
          horizCoordCLM_apply, quatDotCLB_apply]
      rw [hb_eq]
      have hb_cd : ContDiff ℝ ⊤ (fun p : (Fin (4 * n + 3) → ℝ) × (Fin (4 * n + 3) → ℝ) ↦
          quatDotCLB n (horizCoordCLM n p.2) (horizCoordCLM n p.1)) :=
        ((quatDotCLB n).contDiff.comp ((horizCoordCLM n).contDiff.comp contDiff_snd)).clm_apply
          ((horizCoordCLM n).contDiff.comp contDiff_fst)
      have him_cd : ContDiff ℝ ⊤ (fun p : (Fin (4 * n + 3) → ℝ) × (Fin (4 * n + 3) → ℝ) ↦
          quatIm (quatDotCLB n (horizCoordCLM n p.2) (horizCoordCLM n p.1)) k) :=
        ((EuclideanSpace.proj k).comp quatIm).contDiff.comp hb_cd
      exact ((hfst i).add (hsnd i)).add (contDiff_const.mul him_cd)
  contDiff_inv_coords := by
    refine contDiff_pi.mpr fun i ↦ ?_
    rw [show (fun u : Fin (4 * n + 3) → ℝ ↦ coords (coords.symm u)⁻¹ i) = fun u ↦ -u i by
      ext u
      by_cases h : i.val < 4 * n
      · have hi : i = ⟨(⟨i.val, h⟩ : Fin (4 * n)).val, by omega⟩ := by ext; rfl
        rw [hi, coords_apply_lt]; simp [inv_horiz, map_neg, coords_symm_horiz]
      · have hi : i = ⟨4 * n + (⟨i.val - 4 * n, by omega⟩ : Fin 3).val, by omega⟩ := by
          ext; dsimp; omega
        rw [hi, coords_apply_add]; simp [inv_vert, coords_symm_vert]]
    exact (contDiff_apply ℝ (fun _ : Fin (4 * n + 3) ↦ ℝ) i).neg

@[simp]
theorem dim_eq (n : ℕ) : HomogeneousGroup.dim (QuaternionicHeisenberg n) = 4 * n + 3 := by
  rfl

@[simp]
theorem homDim_eq (n : ℕ) :
    HomogeneousGroup.homDim (QuaternionicHeisenberg n) = 4 * n + 6 := by
  change ∑ i : Fin (4 * n + 3), (if i.val < 4 * n then (1 : ℝ) else 2) = 4 * n + 6
  rw [Fin.sum_univ_add (fun i : Fin (4 * n + 3) ↦ if i.val < 4 * n then (1 : ℝ) else 2)]
  have h1 : (∑ i : Fin (4 * n),
      (if (Fin.castAdd 3 i).val < 4 * n then (1 : ℝ) else 2)) = 4 * n := by
    simp only [Fin.val_castAdd, Fin.is_lt, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat]
  have h2 : (∑ k : Fin 3,
      (if (Fin.natAdd (4 * n) k).val < 4 * n then (1 : ℝ) else 2)) = 6 := by
    simp only [Fin.val_natAdd, show ∀ k : Fin 3, ¬ (4 * n + k.val < 4 * n) from fun _ ↦ by omega,
      ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  change (∑ i : Fin (4 * n),
      (if (Fin.castAdd 3 i).val < 4 * n then (1 : ℝ) else 2)) +
      (∑ k : Fin 3,
      (if (Fin.natAdd (4 * n) k).val < 4 * n then (1 : ℝ) else 2)) = 4 * n + 6
  rw [h1, h2]

/-- The homogeneous-group Haar measure on `QuaternionicHeisenberg n` equals `volume`. -/
theorem haarMeasure_eq_volume {n : ℕ} :
    HomogeneousGroup.haarMeasure (QuaternionicHeisenberg n) = volume := by
  rfl

/-- The homogeneous-group dilation on `QuaternionicHeisenberg n` agrees with
`QuaternionicHeisenberg.dilation` for every `r : ℝ`. -/
theorem homogeneousGroup_dilation_eq {n : ℕ} (r : ℝ) (p : QuaternionicHeisenberg n) :
    HomogeneousGroup.dilation r p = dilation r p := by
  refine coords (n := n).injective ?_
  ext i
  have hc := HomogeneousGroup.coords_dilation r p i
  change HomogeneousGroup.coords (HomogeneousGroup.dilation r p) i = _ at hc
  change HomogeneousGroup.coords (HomogeneousGroup.dilation r p) i = coords (dilation r p) i
  rw [hc]
  change r ^ (if i.val < 4 * n then (1 : ℝ) else 2) * coords p i = coords (dilation r p) i
  by_cases h : i.val < 4 * n
  · have hi : i = ⟨(⟨i.val, h⟩ : Fin (4 * n)).val, by omega⟩ := by ext; rfl
    rw [hi, coords_apply_lt, coords_apply_lt]
    simp [dilation_horiz, Real.rpow_one, h]
  · let k : Fin 3 := ⟨i.val - 4 * n, by omega⟩
    have hi : i = ⟨4 * n + k.val, by omega⟩ := by ext; dsimp [k]; omega
    rw [hi, coords_apply_add, coords_apply_add]
    simp [dilation_vert]

/-- Pushforward of `volume` under a positive dilation `δ_r` scales by `r ^ (-(4 * n + 6))`. -/
theorem map_dilation_volume {n : ℕ} {r : ℝ} (hr : 0 < r) :
    Measure.map (dilation r) (volume : Measure (QuaternionicHeisenberg n)) =
      ENNReal.ofReal (r ^ (-(4 * n + 6 : ℝ))) • volume := by
  rw [show (dilation r : QuaternionicHeisenberg n → QuaternionicHeisenberg n) =
      HomogeneousGroup.dilation r from funext fun p ↦ (homogeneousGroup_dilation_eq r p).symm,
    ← haarMeasure_eq_volume, HomogeneousGroup.map_dilation_haarMeasure hr, homDim_eq]

/-- Image of any set `s ⊆ QuaternionicHeisenberg n` under `δ_r` (`r > 0`) has volume
`r ^ (4 * n + 6) * volume s`. -/
theorem volume_image_dilation {n : ℕ} {r : ℝ} (hr : 0 < r)
    (s : Set (QuaternionicHeisenberg n)) :
    volume (dilation r '' s) = ENNReal.ofReal (r ^ (4 * n + 6 : ℝ)) * volume s := by
  rw [show (dilation r : QuaternionicHeisenberg n → QuaternionicHeisenberg n) =
      HomogeneousGroup.dilation r from funext fun p ↦ (homogeneousGroup_dilation_eq r p).symm,
    ← haarMeasure_eq_volume, HomogeneousGroup.haarMeasure_image_dilation hr, homDim_eq]

/-- Change of variables in the Lebesgue integral under a positive dilation `δ_r`. -/
theorem lintegral_comp_dilation {n : ℕ} {r : ℝ} (hr : 0 < r)
    (f : QuaternionicHeisenberg n → ℝ≥0∞) :
    ∫⁻ p : QuaternionicHeisenberg n, f (dilation r p) =
      ENNReal.ofReal (r ^ (-(4 * n + 6 : ℝ))) * ∫⁻ p : QuaternionicHeisenberg n, f p := by
  simp_rw [← homogeneousGroup_dilation_eq, ← haarMeasure_eq_volume]
  rw [HomogeneousGroup.lintegral_comp_dilation hr, homDim_eq]

/-- Change of variables in the Bochner integral under a positive dilation `δ_r`. -/
theorem integral_comp_dilation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {r : ℝ} (hr : 0 < r) (f : QuaternionicHeisenberg n → E) :
    ∫ p : QuaternionicHeisenberg n, f (dilation r p) =
      r ^ (-(4 * n + 6 : ℝ)) • ∫ p : QuaternionicHeisenberg n, f p := by
  simp_rw [← homogeneousGroup_dilation_eq, ← haarMeasure_eq_volume]
  rw [HomogeneousGroup.integral_comp_dilation hr, homDim_eq]

/-- Real-valued specialization of `integral_comp_dilation`. -/
theorem integral_comp_dilation_real {n : ℕ} {r : ℝ} (hr : 0 < r)
    (f : QuaternionicHeisenberg n → ℝ) :
    ∫ p : QuaternionicHeisenberg n, f (dilation r p) =
      r ^ (-(4 * n + 6 : ℝ)) * ∫ p : QuaternionicHeisenberg n, f p := by
  simpa [smul_eq_mul] using integral_comp_dilation hr f

/-- For every `n ≥ 1` (`[NeZero n]`), `QuaternionicHeisenberg n` is a step-two `CarnotGroup` of
horizontal rank `4 * n` and homogeneous dimension `4 * n + 6`. -/
noncomputable instance instCarnotGroup {n : ℕ} [NeZero n] :
    CarnotGroup (QuaternionicHeisenberg n) where
  step := 2
  step_pos := by omega
  horDim := 4 * n
  horDim_pos := by have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n); omega
  weights_mem_Icc i := by
    change ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧ (if i.val < 4 * n then (1 : ℝ) else 2) = k
    split_ifs
    · exact ⟨1, le_rfl, by omega, by norm_num⟩
    · exact ⟨2, by omega, le_rfl, by norm_num⟩
  dist_mul_left g x y := (isometry_mul_left g).dist_eq x y
  dist_dilation {r} hr x y := by
    rw [homogeneousGroup_dilation_eq, homogeneousGroup_dilation_eq, dist_dilation, abs_of_nonneg hr]
  piOne p := horizLinearIsometryEquiv n p.horiz
  piOne_mul x y := by simp [mul_horiz, map_add]
  piOne_dilation {_} _ x := by
    rw [homogeneousGroup_dilation_eq]
    simp [dilation_horiz]
  lipschitzWith_piOne := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub, norm_horizLinearIsometryEquiv,
      show x.horiz - y.horiz = (y⁻¹ * x).horiz by simp [sub_eq_add_neg, add_comm], dist_eq]
    exact norm_horiz_le_koranyiNorm _
  horizontalEmbed v := ⟨(horizLinearIsometryEquiv n).symm v, 0⟩
  piOne_horizontalEmbed v := by simp
  horizontalEmbed_smul {_} _ v := by
    rw [homogeneousGroup_dilation_eq]
    exact QuaternionicHeisenberg.ext (by simp) (by simp)
  horizontalEmbed_neg v := QuaternionicHeisenberg.ext (by simp) (by simp)
  horizontalEmbed_add_smul a b v := by
    refine QuaternionicHeisenberg.ext ?_ ?_
    · simp [add_smul]
    · simp [mul_vert, quatDot_smul_left, quatDot_smul_right, quatIm_quatDot_self]
  ker_piOne_le_commutator {x} hx := by
    have h0 : x.horiz = 0 := (horizLinearIsometryEquiv n).injective (by simpa using hx)
    exact mem_commutator_iff.mpr h0
  dist_one_horizontalEmbed v := by
    rw [dist_one_left, koranyiNorm_def]
    simp only [norm_horizLinearIsometryEquiv_symm, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [show ‖v‖ ^ 4 = (‖v‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  contDiff_coords_horizontalEmbed := by
    change ContDiff ℝ ⊤ (coords ∘ fun v : EuclideanSpace ℝ (Fin (4 * n)) ↦
      (⟨(horizLinearIsometryEquiv n).symm v, 0⟩ : QuaternionicHeisenberg n))
    refine contDiff_pi.mpr fun i ↦ ?_
    by_cases h : i.val < 4 * n
    · have hi : i = ⟨(⟨i.val, h⟩ : Fin (4 * n)).val, by omega⟩ := by ext; rfl
      rw [show (fun v : EuclideanSpace ℝ (Fin (4 * n)) ↦
          (coords ∘ fun w : EuclideanSpace ℝ (Fin (4 * n)) ↦
            (⟨(horizLinearIsometryEquiv n).symm w, 0⟩ : QuaternionicHeisenberg n)) v i) =
          fun v ↦ v ⟨i.val, h⟩ by
        funext v; change coords ⟨(horizLinearIsometryEquiv n).symm v, 0⟩ i = _
        conv_lhs => rw [hi, coords_apply_lt]
        simp]
      exact (contDiff_apply ℝ (fun _ : Fin (4 * n) ↦ ℝ) ⟨i.val, h⟩).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (4 * n) ↦ ℝ)).contDiff
    · let k : Fin 3 := ⟨i.val - 4 * n, by omega⟩
      have hi : i = ⟨4 * n + k.val, by omega⟩ := by ext; dsimp [k]; omega
      rw [show (fun v : EuclideanSpace ℝ (Fin (4 * n)) ↦
          (coords ∘ fun w : EuclideanSpace ℝ (Fin (4 * n)) ↦
            (⟨(horizLinearIsometryEquiv n).symm w, 0⟩ : QuaternionicHeisenberg n)) v i) =
          fun _ ↦ (0 : ℝ) by
        funext v; change coords ⟨(horizLinearIsometryEquiv n).symm v, 0⟩ i = _
        rw [hi, coords_apply_add]; simp]
      exact contDiff_const

end HomogeneousAndCarnot

/-! ### 3. Quaternionic Homogeneous Quasi-Norms and Explicit Comparisons -/

section QuasiNorms

variable {n : ℕ}

/-- The Korányi–Cygan norm `koranyiNorm` is a homogeneous quasi-norm on
`QuaternionicHeisenberg n`. -/
instance instIsQuasiNormKoranyiNorm :
    HomogeneousGroup.IsQuasiNorm (koranyiNorm : QuaternionicHeisenberg n → ℝ) where
  continuous_norm := by
    have h_eq : (koranyiNorm : QuaternionicHeisenberg n → ℝ) =
        fun p ↦ Real.sqrt (Real.sqrt (‖p.horiz‖ ^ 4 + ‖p.vert‖ ^ 2)) :=
      funext koranyiNorm_def
    rw [h_eq]
    exact (((continuous_horiz.norm.pow 4).add (continuous_vert.norm.pow 2)).sqrt).sqrt
  nonneg := koranyiNorm_nonneg
  norm_inv := koranyiNorm_inv
  norm_dilation {r} hr p := by
    rw [homogeneousGroup_dilation_eq, koranyiNorm_dilation, abs_of_pos hr]
  eq_zero_iff := koranyiNorm_eq_zero_iff

/-- The **Folland–Stein gauge** `|(q, t)|_FS = (‖q‖ ^ 2 + ‖t‖) ^ (1 / 2)` on
`QuaternionicHeisenberg n`. -/
noncomputable def follandSteinGauge (p : QuaternionicHeisenberg n) : ℝ :=
  Real.sqrt (‖p.horiz‖ ^ 2 + ‖p.vert‖)

/-- Definitional unfolding of `QuaternionicHeisenberg.follandSteinGauge`. -/
theorem follandSteinGauge_def (p : QuaternionicHeisenberg n) :
    follandSteinGauge p = Real.sqrt (‖p.horiz‖ ^ 2 + ‖p.vert‖) := by
  rfl

/-- Nonnegativity of `follandSteinGauge`. -/
theorem follandSteinGauge_nonneg (p : QuaternionicHeisenberg n) : 0 ≤ follandSteinGauge p :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem follandSteinGauge_one : follandSteinGauge (1 : QuaternionicHeisenberg n) = 0 := by
  simp [follandSteinGauge_def]

@[simp, grind =]
theorem follandSteinGauge_eq_zero_iff {p : QuaternionicHeisenberg n} :
    follandSteinGauge p = 0 ↔ p = 1 := by
  refine ⟨fun h ↦ ?_, fun hp ↦ hp ▸ follandSteinGauge_one⟩
  have hsq : ‖p.horiz‖ ^ 2 + ‖p.vert‖ = 0 := by
    rw [follandSteinGauge_def, Real.sqrt_eq_zero (by positivity)] at h
    exact h
  have hq : ‖p.horiz‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖p.horiz‖, norm_nonneg p.vert]
  have ht : ‖p.vert‖ = 0 := by
    nlinarith [sq_nonneg ‖p.horiz‖, norm_nonneg p.vert]
  exact QuaternionicHeisenberg.ext
    (norm_eq_zero.mp (sq_eq_zero_iff.mp hq))
    (norm_eq_zero.mp ht)

@[simp, grind =]
theorem follandSteinGauge_inv (p : QuaternionicHeisenberg n) :
    follandSteinGauge p⁻¹ = follandSteinGauge p := by
  simp [follandSteinGauge_def]

/-- Degree-one homogeneity of `follandSteinGauge` under `dilation r`. -/
theorem follandSteinGauge_dilation (r : ℝ) (p : QuaternionicHeisenberg n) :
    follandSteinGauge (dilation r p) = |r| * follandSteinGauge p := by
  have h1 : ‖r • p.horiz‖ ^ 2 + ‖(r ^ 2) • p.vert‖ =
      r ^ 2 * (‖p.horiz‖ ^ 2 + ‖p.vert‖) := by
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, abs_of_nonneg (sq_nonneg r)]
    ring
  rw [follandSteinGauge_def, dilation_horiz, dilation_vert, h1, Real.sqrt_mul (sq_nonneg r),
    Real.sqrt_sq_eq_abs, ← follandSteinGauge_def]

/-- Continuity of `follandSteinGauge`. -/
theorem continuous_follandSteinGauge :
    Continuous (follandSteinGauge : QuaternionicHeisenberg n → ℝ) := by
  have h_eq : (follandSteinGauge : QuaternionicHeisenberg n → ℝ) =
      fun p ↦ Real.sqrt (‖p.horiz‖ ^ 2 + ‖p.vert‖) :=
    funext follandSteinGauge_def
  rw [h_eq]
  exact (((continuous_horiz.norm.pow 2).add continuous_vert.norm)).sqrt

/-- `follandSteinGauge` is a homogeneous quasi-norm on `QuaternionicHeisenberg n`. -/
instance instIsQuasiNormFollandSteinGauge :
    HomogeneousGroup.IsQuasiNorm (follandSteinGauge : QuaternionicHeisenberg n → ℝ) where
  continuous_norm := continuous_follandSteinGauge
  nonneg := follandSteinGauge_nonneg
  norm_inv := follandSteinGauge_inv
  norm_dilation {r} hr p := by
    rw [homogeneousGroup_dilation_eq, follandSteinGauge_dilation, abs_of_pos hr]
  eq_zero_iff := follandSteinGauge_eq_zero_iff

/-- Two-sided equivalence between `koranyiNorm` and `follandSteinGauge`:
`koranyiNorm p ≤ follandSteinGauge p ≤ √2 * koranyiNorm p`. -/
theorem koranyiNorm_le_follandSteinGauge (p : QuaternionicHeisenberg n) :
    koranyiNorm p ≤ follandSteinGauge p := by
  refine le_of_sq_le_sq ?_ (follandSteinGauge_nonneg p)
  rw [koranyiNorm_sq_eq, follandSteinGauge_def, Real.sq_sqrt (by positivity)]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by
    rw [add_pow_two]
    nlinarith [sq_nonneg ‖p.horiz‖, norm_nonneg p.vert]⟩

/-- Upper bound `follandSteinGauge p ≤ √2 * koranyiNorm p`. -/
theorem follandSteinGauge_le_sqrt_two_mul_koranyiNorm (p : QuaternionicHeisenberg n) :
    follandSteinGauge p ≤ Real.sqrt 2 * koranyiNorm p := by
  have hfs2 : follandSteinGauge p ^ 2 = ‖p.horiz‖ ^ 2 + ‖p.vert‖ := by
    rw [follandSteinGauge_def, Real.sq_sqrt (by positivity)]
  have hfs4 : follandSteinGauge p ^ 4 = (‖p.horiz‖ ^ 2 + ‖p.vert‖) ^ 2 := by
    rw [show follandSteinGauge p ^ 4 = (follandSteinGauge p ^ 2) ^ 2 by ring, hfs2]
  have h_amgm : (‖p.horiz‖ ^ 2 + ‖p.vert‖) ^ 2 ≤ 2 * (‖p.horiz‖ ^ 4 + ‖p.vert‖ ^ 2) := by
    nlinarith [sq_nonneg (‖p.horiz‖ ^ 2 - ‖p.vert‖)]
  have hkr4 : (Real.sqrt 2 * koranyiNorm p) ^ 4 = 4 * (‖p.horiz‖ ^ 4 + ‖p.vert‖ ^ 2) := by
    rw [mul_pow, show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring,
      Real.sq_sqrt zero_le_two, koranyiNorm_pow_four]
    ring
  have hpow4 : follandSteinGauge p ^ 4 ≤ (Real.sqrt 2 * koranyiNorm p) ^ 4 := by
    linarith [pow_nonneg (norm_nonneg p.horiz) 4, sq_nonneg ‖p.vert‖]
  exact le_of_pow_le_pow_left₀ (by norm_num)
    (mul_nonneg (Real.sqrt_nonneg _) (koranyiNorm_nonneg p)) hpow4

/-- Quasi-triangle inequality for `follandSteinGauge` with explicit constant `√2`. -/
theorem follandSteinGauge_mul_le (p q : QuaternionicHeisenberg n) :
    follandSteinGauge (p * q) ≤
      Real.sqrt 2 * (follandSteinGauge p + follandSteinGauge q) := by
  calc follandSteinGauge (p * q)
      ≤ Real.sqrt 2 * koranyiNorm (p * q) := follandSteinGauge_le_sqrt_two_mul_koranyiNorm (p * q)
    _ ≤ Real.sqrt 2 * (koranyiNorm p + koranyiNorm q) :=
        mul_le_mul_of_nonneg_left (koranyiNorm_mul_le p q) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt 2 * (follandSteinGauge p + follandSteinGauge q) := by
        gcongr
        · exact koranyiNorm_le_follandSteinGauge p
        · exact koranyiNorm_le_follandSteinGauge q

/-- The **max-type homogeneous norm** `|(q, t)|_max = max ‖q‖ √‖t‖` on
`QuaternionicHeisenberg n`. -/
noncomputable def maxNorm (p : QuaternionicHeisenberg n) : ℝ :=
  max ‖p.horiz‖ (Real.sqrt ‖p.vert‖)

/-- Definitional unfolding of `QuaternionicHeisenberg.maxNorm`. -/
theorem maxNorm_def (p : QuaternionicHeisenberg n) :
    maxNorm p = max ‖p.horiz‖ (Real.sqrt ‖p.vert‖) := by
  rfl

/-- Nonnegativity of `maxNorm`. -/
theorem maxNorm_nonneg (p : QuaternionicHeisenberg n) : 0 ≤ maxNorm p :=
  le_max_of_le_left (norm_nonneg _)

@[simp, grind =]
theorem maxNorm_one : maxNorm (1 : QuaternionicHeisenberg n) = 0 := by
  simp [maxNorm_def]

@[simp, grind =]
theorem maxNorm_eq_zero_iff {p : QuaternionicHeisenberg n} :
    maxNorm p = 0 ↔ p = 1 := by
  refine ⟨fun h ↦ ?_, fun hp ↦ hp ▸ maxNorm_one⟩
  have h1 : ‖p.horiz‖ ≤ 0 := h ▸ le_max_left _ _
  have h2 : Real.sqrt ‖p.vert‖ ≤ 0 := h ▸ le_max_right _ _
  exact QuaternionicHeisenberg.ext
    (norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _)))
    (norm_eq_zero.mp ((Real.sqrt_eq_zero (norm_nonneg _)).mp
      (le_antisymm h2 (Real.sqrt_nonneg _))))

@[simp, grind =]
theorem maxNorm_inv (p : QuaternionicHeisenberg n) : maxNorm p⁻¹ = maxNorm p := by
  simp [maxNorm_def]

/-- Degree-one homogeneity of `maxNorm` under `dilation r`. -/
theorem maxNorm_dilation (r : ℝ) (p : QuaternionicHeisenberg n) :
    maxNorm (dilation r p) = |r| * maxNorm p := by
  rw [maxNorm_def, maxNorm_def, dilation_horiz, dilation_vert, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs, Real.sqrt_mul (sq_nonneg r),
    Real.sqrt_sq_eq_abs, ← mul_max_of_nonneg _ _ (abs_nonneg r)]

/-- Continuity of `maxNorm`. -/
theorem continuous_maxNorm : Continuous (maxNorm : QuaternionicHeisenberg n → ℝ) := by
  have h_eq : (maxNorm : QuaternionicHeisenberg n → ℝ) =
      fun p ↦ max ‖p.horiz‖ (Real.sqrt ‖p.vert‖) :=
    funext maxNorm_def
  rw [h_eq]
  exact continuous_horiz.norm.max continuous_vert.norm.sqrt

/-- `maxNorm` is a homogeneous quasi-norm on `QuaternionicHeisenberg n`. -/
instance instIsQuasiNormMaxNorm :
    HomogeneousGroup.IsQuasiNorm (maxNorm : QuaternionicHeisenberg n → ℝ) where
  continuous_norm := continuous_maxNorm
  nonneg := maxNorm_nonneg
  norm_inv := maxNorm_inv
  norm_dilation {r} hr p := by
    rw [homogeneousGroup_dilation_eq, maxNorm_dilation, abs_of_pos hr]
  eq_zero_iff := maxNorm_eq_zero_iff

/-- Lower comparison `maxNorm p ≤ koranyiNorm p`. -/
theorem maxNorm_le_koranyiNorm (p : QuaternionicHeisenberg n) :
    maxNorm p ≤ koranyiNorm p := by
  rw [maxNorm_def]
  exact max_le (norm_horiz_le_koranyiNorm p)
    ((Real.sqrt_le_sqrt (norm_vert_le_koranyiNorm_sq p)).trans_eq
      (Real.sqrt_sq (koranyiNorm_nonneg p)))

/-- Upper comparison `koranyiNorm p ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * maxNorm p`. -/
theorem koranyiNorm_le_rpow_two_mul_maxNorm (p : QuaternionicHeisenberg n) :
    koranyiNorm p ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * maxNorm p := by
  have hm : 0 ≤ maxNorm p := maxNorm_nonneg p
  have h1 : ‖p.horiz‖ ^ 4 ≤ maxNorm p ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 4
  have h2 : ‖p.vert‖ ^ 2 ≤ maxNorm p ^ 4 := by
    have hrt : Real.sqrt ‖p.vert‖ ≤ maxNorm p := le_max_right _ _
    have hp4 : (Real.sqrt ‖p.vert‖) ^ 4 ≤ maxNorm p ^ 4 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 4
    rwa [show (Real.sqrt ‖p.vert‖) ^ 4 = ((Real.sqrt ‖p.vert‖) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (norm_nonneg _)] at hp4
  have h4 : koranyiNorm p ^ 4 ≤ 2 * maxNorm p ^ 4 := by
    rw [koranyiNorm_pow_four]; linarith
  have hrhs4 : ((2 : ℝ) ^ ((1 : ℝ) / 4) * maxNorm p) ^ 4 = 2 * maxNorm p ^ 4 := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul zero_le_two]
    norm_num
  have hpow : koranyiNorm p ^ 4 ≤ ((2 : ℝ) ^ ((1 : ℝ) / 4) * maxNorm p) ^ 4 := by
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow

/-- Explicit quasi-triangle inequality for `maxNorm`. -/
theorem maxNorm_mul_le (p q : QuaternionicHeisenberg n) :
    maxNorm (p * q) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * (maxNorm p + maxNorm q) := by
  calc maxNorm (p * q)
      ≤ koranyiNorm (p * q) := maxNorm_le_koranyiNorm (p * q)
    _ ≤ koranyiNorm p + koranyiNorm q := koranyiNorm_mul_le p q
    _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * maxNorm p + (2 : ℝ) ^ ((1 : ℝ) / 4) * maxNorm q :=
        add_le_add (koranyiNorm_le_rpow_two_mul_maxNorm p) (koranyiNorm_le_rpow_two_mul_maxNorm q)
    _ = (2 : ℝ) ^ ((1 : ℝ) / 4) * (maxNorm p + maxNorm q) := by ring

/-- The **`α`-homogeneous norm** `|(q, t)|_α = (‖q‖ ^ α + ‖t‖ ^ (α / 2)) ^ (1 / α)` for `α > 0`.
When `α = 4`, this coincides with `koranyiNorm`. -/
noncomputable def alphaNorm (α : ℝ) (p : QuaternionicHeisenberg n) : ℝ :=
  (‖p.horiz‖ ^ α + ‖p.vert‖ ^ (α / 2)) ^ (1 / α)

/-- Definitional unfolding of `QuaternionicHeisenberg.alphaNorm`. -/
theorem alphaNorm_def (α : ℝ) (p : QuaternionicHeisenberg n) :
    alphaNorm α p = (‖p.horiz‖ ^ α + ‖p.vert‖ ^ (α / 2)) ^ (1 / α) := by
  rfl

/-- Nonnegativity of `alphaNorm α`. -/
theorem alphaNorm_nonneg (α : ℝ) (p : QuaternionicHeisenberg n) : 0 ≤ alphaNorm α p :=
  Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- At `α = 4`, `alphaNorm 4` coincides with `koranyiNorm`. -/
theorem alphaNorm_four_eq_koranyiNorm (p : QuaternionicHeisenberg n) :
    alphaNorm 4 p = koranyiNorm p := by
  rw [alphaNorm_def, koranyiNorm_eq_rpow]
  norm_num

@[simp, grind =]
theorem alphaNorm_one {α : ℝ} (hα : 0 < α) :
    alphaNorm α (1 : QuaternionicHeisenberg n) = 0 := by
  rw [alphaNorm_def, one_horiz, one_vert, norm_zero, norm_zero,
    Real.zero_rpow hα.ne', Real.zero_rpow (half_pos hα).ne', add_zero,
    Real.zero_rpow (one_div_pos.mpr hα).ne']

/-- Definiteness of `alphaNorm α` for `α > 0`. -/
theorem alphaNorm_eq_zero_iff {α : ℝ} (hα : 0 < α) {p : QuaternionicHeisenberg n} :
    alphaNorm α p = 0 ↔ p = 1 := by
  refine ⟨fun h ↦ ?_, fun hp ↦ hp ▸ alphaNorm_one hα⟩
  have hnn1 : 0 ≤ ‖p.horiz‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
  have hnn2 : 0 ≤ ‖p.vert‖ ^ (α / 2) := Real.rpow_nonneg (norm_nonneg _) _
  have hsum : ‖p.horiz‖ ^ α + ‖p.vert‖ ^ (α / 2) = 0 := by
    rw [alphaNorm_def, Real.rpow_eq_zero (add_nonneg hnn1 hnn2) (one_div_pos.mpr hα).ne'] at h
    exact h
  have hq : ‖p.horiz‖ ^ α = 0 := by linarith
  have ht : ‖p.vert‖ ^ (α / 2) = 0 := by linarith
  exact QuaternionicHeisenberg.ext
    (norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hα.ne').mp hq))
    (norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) (half_pos hα).ne').mp ht))

@[simp, grind =]
theorem alphaNorm_inv (α : ℝ) (p : QuaternionicHeisenberg n) :
    alphaNorm α p⁻¹ = alphaNorm α p := by
  simp [alphaNorm_def]

/-- Degree-one homogeneity of `alphaNorm α` for `α > 0`. -/
theorem alphaNorm_dilation {α : ℝ} (hα : 0 < α) (r : ℝ) (p : QuaternionicHeisenberg n) :
    alphaNorm α (dilation r p) = |r| * alphaNorm α p := by
  have hr2 : |r ^ 2| = |r| ^ 2 := by rw [abs_pow]
  have hpow : ‖(r ^ 2) • p.vert‖ ^ (α / 2) = |r| ^ α * ‖p.vert‖ ^ (α / 2) := by
    rw [norm_smul, Real.norm_eq_abs, hr2, Real.mul_rpow (sq_nonneg _) (norm_nonneg _),
      ← Real.rpow_natCast |r| 2, ← Real.rpow_mul (abs_nonneg r)]
    ring_nf
  have hqpow : ‖r • p.horiz‖ ^ α = |r| ^ α * ‖p.horiz‖ ^ α := by
    rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg r) (norm_nonneg _)]
  rw [alphaNorm_def, dilation_horiz, dilation_vert, hqpow, hpow, ← mul_add,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg r) _)
      (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)),
    ← Real.rpow_mul (abs_nonneg r), mul_one_div_cancel hα.ne', Real.rpow_one, ← alphaNorm_def]

/-- Continuity of `alphaNorm α` for `α > 0`. -/
theorem continuous_alphaNorm {α : ℝ} (hα : 0 < α) :
    Continuous (alphaNorm (n := n) α) := by
  have h_eq : (alphaNorm (n := n) α) =
      fun p ↦ (‖p.horiz‖ ^ α + ‖p.vert‖ ^ (α / 2)) ^ (1 / α) :=
    funext (alphaNorm_def α)
  rw [h_eq]
  have h1 : Continuous (fun p : QuaternionicHeisenberg n ↦ ‖p.horiz‖ ^ α) :=
    continuous_horiz.norm.rpow_const fun _ ↦ Or.inr hα.le
  have h2 : Continuous (fun p : QuaternionicHeisenberg n ↦ ‖p.vert‖ ^ (α / 2)) :=
    continuous_vert.norm.rpow_const fun _ ↦ Or.inr (half_pos hα).le
  exact (h1.add h2).rpow_const fun _ ↦ Or.inr (one_div_pos.mpr hα).le

/-- For every `α > 0`, `alphaNorm α` is a homogeneous quasi-norm on `QuaternionicHeisenberg n`. -/
theorem isQuasiNorm_alphaNorm {α : ℝ} (hα : 0 < α) :
    HomogeneousGroup.IsQuasiNorm (alphaNorm (n := n) α) where
  continuous_norm := continuous_alphaNorm hα
  nonneg := alphaNorm_nonneg α
  norm_inv := alphaNorm_inv α
  norm_dilation {r} hr p := by
    rw [homogeneousGroup_dilation_eq, alphaNorm_dilation hα, abs_of_pos hr]
  eq_zero_iff := alphaNorm_eq_zero_iff hα

/-- Lower bound `maxNorm p ≤ alphaNorm α p` for all `α > 0`. -/
theorem maxNorm_le_alphaNorm {α : ℝ} (hα : 0 < α) (p : QuaternionicHeisenberg n) :
    maxNorm p ≤ alphaNorm α p := by
  have hq : ‖p.horiz‖ ^ α ≤ ‖p.horiz‖ ^ α + ‖p.vert‖ ^ (α / 2) :=
    le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
  have ht_eq : (Real.sqrt ‖p.vert‖) ^ α = ‖p.vert‖ ^ (α / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (norm_nonneg _), one_div_mul_eq_div]
  have ht : (Real.sqrt ‖p.vert‖) ^ α ≤ ‖p.horiz‖ ^ α + ‖p.vert‖ ^ (α / 2) := by
    rw [ht_eq]
    exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
  have h1 : ‖p.horiz‖ ≤ alphaNorm α p := by
    calc ‖p.horiz‖ = (‖p.horiz‖ ^ α) ^ (1 / α) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hα.ne', Real.rpow_one]
      _ ≤ alphaNorm α p :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hq (one_div_pos.mpr hα).le
  have h2 : Real.sqrt ‖p.vert‖ ≤ alphaNorm α p := by
    calc Real.sqrt ‖p.vert‖ = ((Real.sqrt ‖p.vert‖) ^ α) ^ (1 / α) := by
          rw [← Real.rpow_mul (Real.sqrt_nonneg _), mul_one_div_cancel hα.ne', Real.rpow_one]
      _ ≤ alphaNorm α p :=
          Real.rpow_le_rpow (Real.rpow_nonneg (Real.sqrt_nonneg _) _) ht (one_div_pos.mpr hα).le
  rw [maxNorm_def]
  exact max_le h1 h2

/-- Upper bound `alphaNorm α p ≤ 2 ^ (1 / α) * maxNorm p` for all `α > 0`. -/
theorem alphaNorm_le_rpow_two_mul_maxNorm {α : ℝ} (hα : 0 < α)
    (p : QuaternionicHeisenberg n) :
    alphaNorm α p ≤ (2 : ℝ) ^ (1 / α) * maxNorm p := by
  have hm_nn : 0 ≤ maxNorm p := maxNorm_nonneg p
  have hq : ‖p.horiz‖ ^ α ≤ maxNorm p ^ α :=
    Real.rpow_le_rpow (norm_nonneg _) (le_max_left _ _) hα.le
  have ht_eq : ‖p.vert‖ ^ (α / 2) = (Real.sqrt ‖p.vert‖) ^ α := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (norm_nonneg _), one_div_mul_eq_div]
  have ht : ‖p.vert‖ ^ (α / 2) ≤ maxNorm p ^ α := by
    rw [ht_eq]
    exact Real.rpow_le_rpow (Real.sqrt_nonneg _) (le_max_right _ _) hα.le
  rw [alphaNorm_def]
  calc (‖p.horiz‖ ^ α + ‖p.vert‖ ^ (α / 2)) ^ (1 / α)
      ≤ (2 * maxNorm p ^ α) ^ (1 / α) :=
          Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.rpow_nonneg (norm_nonneg _) _)) (by linarith) (one_div_pos.mpr hα).le
    _ = (2 : ℝ) ^ (1 / α) * (maxNorm p ^ α) ^ (1 / α) :=
          Real.mul_rpow zero_le_two (Real.rpow_nonneg hm_nn _)
    _ = (2 : ℝ) ^ (1 / α) * maxNorm p := by
          rw [← Real.rpow_mul hm_nn, mul_one_div_cancel hα.ne', Real.rpow_one]

/-- Explicit quasi-triangle inequality for `alphaNorm α` (`α > 0`). -/
theorem alphaNorm_mul_le {α : ℝ} (hα : 0 < α) (p q : QuaternionicHeisenberg n) :
    alphaNorm α (p * q) ≤ (2 : ℝ) ^ (1 / α + 1 / 4) * (alphaNorm α p + alphaNorm α q) := by
  have h2pow : (2 : ℝ) ^ (1 / α) * (2 : ℝ) ^ ((1 : ℝ) / 4) = (2 : ℝ) ^ (1 / α + 1 / 4) := by
    rw [← Real.rpow_add zero_lt_two]
  calc alphaNorm α (p * q)
      ≤ (2 : ℝ) ^ (1 / α) * maxNorm (p * q) := alphaNorm_le_rpow_two_mul_maxNorm hα (p * q)
    _ ≤ (2 : ℝ) ^ (1 / α) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (maxNorm p + maxNorm q)) :=
        mul_le_mul_of_nonneg_left (maxNorm_mul_le p q) (Real.rpow_nonneg zero_le_two _)
    _ = (2 : ℝ) ^ (1 / α + 1 / 4) * (maxNorm p + maxNorm q) := by rw [← mul_assoc, h2pow]
    _ ≤ (2 : ℝ) ^ (1 / α + 1 / 4) * (alphaNorm α p + alphaNorm α q) := by
        gcongr
        · exact maxNorm_le_alphaNorm hα p
        · exact maxNorm_le_alphaNorm hα q

/-- The Euclidean **box norm** `‖(q, t)‖_box = √(‖q‖ ^ 2 + ‖t‖ ^ 2)` on
`QuaternionicHeisenberg n`. -/
noncomputable def boxNorm (p : QuaternionicHeisenberg n) : ℝ :=
  Real.sqrt (‖p.horiz‖ ^ 2 + ‖p.vert‖ ^ 2)

/-- Definitional unfolding of `QuaternionicHeisenberg.boxNorm`. -/
theorem boxNorm_def (p : QuaternionicHeisenberg n) :
    boxNorm p = Real.sqrt (‖p.horiz‖ ^ 2 + ‖p.vert‖ ^ 2) := by
  rfl

/-- Nonnegativity of `boxNorm`. -/
theorem boxNorm_nonneg (p : QuaternionicHeisenberg n) : 0 ≤ boxNorm p :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem boxNorm_one : boxNorm (1 : QuaternionicHeisenberg n) = 0 := by
  simp [boxNorm_def]

@[simp, grind =]
theorem boxNorm_eq_zero_iff {p : QuaternionicHeisenberg n} :
    boxNorm p = 0 ↔ p = 1 := by
  refine ⟨fun h ↦ ?_, fun hp ↦ hp ▸ boxNorm_one⟩
  have hsq : ‖p.horiz‖ ^ 2 + ‖p.vert‖ ^ 2 = 0 := by
    rw [boxNorm_def, Real.sqrt_eq_zero (by positivity)] at h
    exact h
  exact QuaternionicHeisenberg.ext
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖p.horiz‖, sq_nonneg ‖p.vert‖])))
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖p.horiz‖, sq_nonneg ‖p.vert‖])))

@[simp, grind =]
theorem boxNorm_inv (p : QuaternionicHeisenberg n) : boxNorm p⁻¹ = boxNorm p := by
  simp [boxNorm_def]

/-- `boxNorm` equals the `L²`-product norm on `(horiz, vert)`. -/
theorem boxNorm_eq_norm_withLp (p : QuaternionicHeisenberg n) :
    boxNorm p = ‖WithLp.toLp 2 (p.horiz, p.vert)‖ := by
  rw [boxNorm_def, WithLp.prod_norm_eq_of_L2]
  rfl

/-- Vector-space Euclidean triangle inequality for `boxNorm` under coordinatewise addition. -/
theorem boxNorm_add_le (p q : QuaternionicHeisenberg n) :
    boxNorm ⟨p.horiz + q.horiz, p.vert + q.vert⟩ ≤ boxNorm p + boxNorm q := by
  rw [boxNorm_eq_norm_withLp, boxNorm_eq_norm_withLp, boxNorm_eq_norm_withLp]
  exact norm_add_le (WithLp.toLp 2 (p.horiz, p.vert)) (WithLp.toLp 2 (q.horiz, q.vert))

/-- Vector-space scalar homogeneity of `boxNorm`. -/
theorem boxNorm_smul (r : ℝ) (p : QuaternionicHeisenberg n) :
    boxNorm ⟨r • p.horiz, r • p.vert⟩ = |r| * boxNorm p := by
  rw [boxNorm_eq_norm_withLp, boxNorm_eq_norm_withLp,
    show (WithLp.toLp 2 (r • p.horiz, r • p.vert) :
      WithLp 2 (PiLp 2 (fun _ : Fin n ↦ ℍ) × EuclideanSpace ℝ (Fin 3))) =
      r • WithLp.toLp 2 (p.horiz, p.vert) by rfl,
    norm_smul, Real.norm_eq_abs]

/-- Exact dilation scaling formula
`boxNorm (dilation r p) = |r| * √(‖p.horiz‖ ^ 2 + r ^ 2 * ‖p.vert‖ ^ 2)`. -/
theorem boxNorm_dilation (r : ℝ) (p : QuaternionicHeisenberg n) :
    boxNorm (dilation r p) = |r| * Real.sqrt (‖p.horiz‖ ^ 2 + r ^ 2 * ‖p.vert‖ ^ 2) := by
  have h1 : ‖r • p.horiz‖ ^ 2 + ‖(r ^ 2) • p.vert‖ ^ 2 =
      r ^ 2 * (‖p.horiz‖ ^ 2 + r ^ 2 * ‖p.vert‖ ^ 2) := by
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [boxNorm_def, dilation_horiz, dilation_vert, h1, Real.sqrt_mul (sq_nonneg r),
    Real.sqrt_sq_eq_abs]

/-- `boxNorm` fails to be homogeneous of degree `1` under parabolic dilations `dilation r`. -/
theorem not_homogeneous_boxNorm :
    ¬ (∀ (r : ℝ), 0 < r → ∀ p : QuaternionicHeisenberg n,
      boxNorm (dilation r p) = r * boxNorm p) := by
  intro h
  let p : QuaternionicHeisenberg n := ⟨0, WithLp.toLp 2 ![0, 0, 1]⟩
  have hp : boxNorm p = 1 := by
    rw [boxNorm_def]
    simp [p, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h2 := h 2 (by norm_num) p
  rw [boxNorm_dilation, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
  have hnorm : ‖p.vert‖ ^ 2 = 1 := by
    simp [p, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hhoriz : ‖p.horiz‖ ^ 2 = 0 := by simp [p]
  rw [hhoriz, hnorm, hp] at h2
  norm_num at h2

/-- `boxNorm` fails to be a homogeneous quasi-norm (`HomogeneousGroup.IsQuasiNorm`). -/
theorem not_isQuasiNorm_boxNorm :
    ¬ HomogeneousGroup.IsQuasiNorm (boxNorm : QuaternionicHeisenberg n → ℝ) := by
  intro h
  refine not_homogeneous_boxNorm (n := n) fun r hr p ↦ ?_
  rw [← homogeneousGroup_dilation_eq]
  exact h.norm_dilation hr p

/-- `boxNorm` is not two-sided equivalent to `koranyiNorm` on `QuaternionicHeisenberg n`. -/
theorem not_equiv_boxNorm_koranyiNorm :
    ¬ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ p : QuaternionicHeisenberg n,
        c₁ * koranyiNorm p ≤ boxNorm p ∧ boxNorm p ≤ c₂ * koranyiNorm p := by
  rintro ⟨_, c₂, _, hc₂, h⟩
  let R : ℝ := max (c₂ + 1) 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let p : QuaternionicHeisenberg n := ⟨0, WithLp.toLp 2 ![0, 0, R ^ 2]⟩
  have hvert : ‖p.vert‖ = R ^ 2 := by
    rw [← Real.sqrt_sq (norm_nonneg p.vert), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add]
    rw [Real.sqrt_sq (sq_nonneg R)]
  have hK : koranyiNorm p = R := by
    rw [koranyiNorm_def]
    simp only [p, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    rw [Real.sqrt_sq (norm_nonneg _), hvert, Real.sqrt_sq hR.le]
  have hB : boxNorm p = R ^ 2 := by
    rw [boxNorm_def]
    simp only [p, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    rw [Real.sqrt_sq (norm_nonneg _), hvert]
  have hup := (h p).2
  rw [hB, hK] at hup
  have hc2R : c₂ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  nlinarith

end QuasiNorms

end QuaternionicHeisenberg
