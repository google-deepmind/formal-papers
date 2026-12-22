module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Analysis.ExteriorPower.Plucker

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Weighted Euclidean Covolumes for Kunrui Yu's Theorem

This module develops the (under standard Lean axioms) Euclidean geometry of sublattices of `ℤ^n`
equipped with positive
diagonal weights `h : Fin n → ℝ`:

1. Explicit unit-ball volume `unitBallVol k = (√π)^k / Γ(k/2 + 1)` with recurrence and sharp
   elementary bounds `2^k ≤ unitBallVol k * k!` and `unitBallVol r ≤ 2^(r - r') * unitBallVol r'`.
2. Weighted Euclidean embedding `weightedEmbed h : (Fin n → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin n)` and
   sublattice covolume `latCovolume h Λ`, with basis-independence, Cauchy–Binet Plücker formula,
   lower bound `δ^k ≤ latCovolume h Λ`, index scaling, existence of `A^rank * covolume` minimizers,
   orthogonal-block Gram factorization, and hyperplane covolume bound.
-/

public section

open BigOperators MeasureTheory Metric Module Set Submodule
open scoped InnerProductSpace

namespace NumberField.YuPadic

section UnitBallVolume

/-- Volume `ω_k = π^{k/2} / Γ(k/2 + 1)` of the unit Euclidean ball in `ℝ^k`. -/
noncomputable def unitBallVol (k : ℕ) : ℝ :=
  (Real.sqrt Real.pi) ^ k / Real.Gamma ((k : ℝ) / 2 + 1)

@[simp]
theorem unitBallVol_zero : unitBallVol 0 = 1 := by
  simp [unitBallVol]

@[simp]
theorem unitBallVol_one : unitBallVol 1 = 2 := by
  rw [unitBallVol, pow_one, Nat.cast_one]
  have hG : Real.Gamma ((1 : ℝ) / 2 + 1) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  rw [hG]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]

theorem unitBallVol_two : unitBallVol 2 = Real.pi := by
  rw [unitBallVol, show ((2 : ℕ) : ℝ) / 2 + 1 = 1 + 1 by norm_num,
    Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, div_one,
    Real.sq_sqrt Real.pi_pos.le]

theorem unitBallVol_pos (k : ℕ) : 0 < unitBallVol k := by
  rw [unitBallVol]
  refine div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) k) ?_
  exact Real.Gamma_pos_of_pos (by positivity)

theorem unitBallVol_add_two (k : ℕ) :
    unitBallVol (k + 2) = 2 * Real.pi / ((k : ℝ) + 2) * unitBallVol k := by
  rw [unitBallVol, unitBallVol, pow_add, Real.sq_sqrt Real.pi_pos.le]
  have harg : (((k + 2 : ℕ) : ℝ) / 2 + 1) = ((k : ℝ) / 2 + 1) + 1 := by push_cast; ring
  rw [harg, Real.Gamma_add_one (by positivity)]
  have hG : Real.Gamma ((k : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hG, hk2]

theorem two_pow_le_unitBallVol_mul_factorial (k : ℕ) :
    (2 : ℝ) ^ k ≤ unitBallVol k * (k.factorial : ℝ) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      have hm := ih m (by omega)
      rw [unitBallVol_add_two, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      have hfac :
          2 * Real.pi / ((m : ℝ) + 2) * unitBallVol m *
            (((m : ℝ) + 1 + 1) * (((m : ℝ) + 1) * (m.factorial : ℝ))) =
          2 * Real.pi * ((m : ℝ) + 1) * (unitBallVol m * (m.factorial : ℝ)) := by
        have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
        rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
        field_simp [hm2]
      rw [hfac, pow_add]
      have hpi4 : (4 : ℝ) ≤ 2 * Real.pi * ((m : ℝ) + 1) := by
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
        nlinarith
      have h2m : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
      calc (2 : ℝ) ^ m * 2 ^ 2 = 4 * (2 : ℝ) ^ m := by ring
        _ ≤ (2 * Real.pi * ((m : ℝ) + 1)) * (unitBallVol m * (m.factorial : ℝ)) :=
          mul_le_mul hpi4 hm h2m (by positivity)

theorem unitBallVol_succ_le_two_mul (k : ℕ) :
    unitBallVol (k + 1) ≤ 2 * unitBallVol k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp
    | 1 =>
      rw [unitBallVol_two, unitBallVol_one]
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      linarith
    | m + 2 =>
      have hm := ih m (by omega)
      rw [show m + 2 + 1 = (m + 1) + 2 from rfl, unitBallVol_add_two (m + 1),
        unitBallVol_add_two m]
      have hdiv : 2 * Real.pi / (((m + 1 : ℕ) : ℝ) + 2) ≤ 2 * Real.pi / ((m : ℝ) + 2) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        push_cast; linarith
      calc 2 * Real.pi / (((m + 1 : ℕ) : ℝ) + 2) * unitBallVol (m + 1)
          ≤ 2 * Real.pi / ((m : ℝ) + 2) * (2 * unitBallVol m) :=
            mul_le_mul hdiv hm (unitBallVol_pos _).le (by positivity)
        _ = 2 * (2 * Real.pi / ((m : ℝ) + 2) * unitBallVol m) := by ring

theorem unitBallVol_le_two_pow_mul {r r' : ℕ} (h : r' ≤ r) :
    unitBallVol r ≤ (2 : ℝ) ^ (r - r') * unitBallVol r' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    calc unitBallVol (r' + (d + 1))
        = unitBallVol (r' + d + 1) := by rw [Nat.add_assoc]
      _ ≤ 2 * unitBallVol (r' + d) := unitBallVol_succ_le_two_mul (r' + d)
      _ ≤ 2 * ((2 : ℝ) ^ d * unitBallVol r') := by gcongr
      _ = (2 : ℝ) ^ (d + 1) * unitBallVol r' := by rw [pow_succ']; ring

theorem volume_real_closedBall_eq_unitBallVol {k : ℕ} (hk : 0 < k) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (closedBall (0 : EuclideanSpace ℝ (Fin k)) R) = unitBallVol k * R ^ k := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [measureReal_def, EuclideanSpace.volume_closedBall, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR,
    ENNReal.toReal_ofReal (by rw [← unitBallVol]; exact (unitBallVol_pos k).le),
    ← unitBallVol, mul_comm]

end UnitBallVolume

section WeightedLattice

variable {n : ℕ}

/-- Weighted Euclidean embedding `x ↦ (h_0 x_0, ..., h_{n-1} x_{n-1})` from `ℤ^n` to `ℝ^n`. -/
noncomputable def weightedEmbed (h : Fin n → ℝ) : (Fin n → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun j ↦ h j * (x j : ℝ)
  map_add' x y := by ext j; simp [mul_add]
  map_smul' c x := by ext j; simp; ring

@[simp]
theorem weightedEmbed_apply (h : Fin n → ℝ) (x : Fin n → ℤ) (j : Fin n) :
    weightedEmbed h x j = h j * (x j : ℝ) := by
  simp [weightedEmbed]

theorem weightedEmbed_injective {h : Fin n → ℝ} (hh : ∀ j, 0 < h j) :
    Function.Injective (weightedEmbed h) := by
  intro x y hxy
  ext j
  have hj := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z j) hxy
  simp only [weightedEmbed_apply] at hj
  have hcast : (x j : ℝ) = (y j : ℝ) := mul_left_cancel₀ (hh j).ne' hj
  exact_mod_cast hcast

theorem norm_weightedEmbed_ge_of_ne_zero {h : Fin n → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hh : ∀ j, δ ≤ h j) {x : Fin n → ℤ} (hx : x ≠ 0) :
    δ ≤ ‖weightedEmbed h x‖ := by
  have hex : ∃ j, x j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  obtain ⟨j, hj⟩ := hex
  have hx1 : (1 : ℝ) ≤ |(x j : ℝ)| := by
    have : (1 : ℤ) ≤ |x j| := Int.one_le_abs hj
    exact_mod_cast this
  have hcomp : |weightedEmbed h x j| ≤ ‖weightedEmbed h x‖ :=
    PiLp.norm_apply_le (weightedEmbed h x) j
  have hhj : 0 ≤ h j := hδ.trans (hh j)
  calc δ = δ * 1 := (mul_one δ).symm
    _ ≤ h j * |(x j : ℝ)| := mul_le_mul (hh j) hx1 zero_le_one hhj
    _ = |h j * (x j : ℝ)| := by rw [abs_mul, abs_of_nonneg hhj]
    _ = |weightedEmbed h x j| := by rw [weightedEmbed_apply]
    _ ≤ ‖weightedEmbed h x‖ := hcomp

theorem linearIndependent_weightedEmbed {h : Fin n → ℝ} (hh : ∀ j, 0 < h j) {ι : Type*}
    {v : ι → Fin n → ℤ} (hv : LinearIndependent ℤ v) :
    LinearIndependent ℝ (fun i ↦ weightedEmbed h (v i)) := by
  rw [linearIndependent_iff']
  intro s g hsum i hi
  let e := s.equivFin
  let w : Fin s.card → Fin n → ℤ := fun a ↦ v (e.symm a).val
  have hwZ : LinearIndependent ℤ w :=
    hv.comp (fun a ↦ (e.symm a).val) fun a b hab ↦ e.symm.injective (Subtype.ext hab)
  have hwR : LinearIndependent ℝ (fun a j ↦ h j * (w a j : ℝ)) := by
    rw [← TauCeti.plucker_ne_zero_iff]
    have hneZ := (TauCeti.plucker_ne_zero_iff w).mpr hwZ
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hneZ
    refine Function.ne_iff.mpr ⟨t, ?_⟩
    have hfac : TauCeti.plucker (fun a j ↦ h j * (w a j : ℝ)) t =
        (∏ k : Fin s.card, h (Set.powersetCard.ofFinEmbEquiv.symm t k)) *
          ((TauCeti.plucker (R := ℤ) w t : ℤ) : ℝ) := by
      rw [TauCeti.plucker_apply, TauCeti.plucker_apply, Int.cast_det]
      exact Matrix.det_mul_row (fun k ↦ h (Set.powersetCard.ofFinEmbEquiv.symm t k))
        (Matrix.of fun a k ↦ (w a (Set.powersetCard.ofFinEmbEquiv.symm t k) : ℝ))
    rw [hfac]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hh _).ne')
      (Int.cast_ne_zero.mpr ht)
  have hsum' : ∑ a : Fin s.card, g (e.symm a).val • (fun j ↦ h j * (w a j : ℝ)) = 0 := by
    ext j
    have hj := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp j) hsum
    rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_zero, Pi.zero_apply] at hj
    have hj' : ∑ k ∈ s, g k * (h j * (v k j : ℝ)) = 0 := by
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hj
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      exact congrArg (g k * ·) (weightedEmbed_apply h (v k) j).symm
    have hbij : ∑ a : Fin s.card, g (e.symm a).val * (h j * (w a j : ℝ)) =
        ∑ k ∈ s, g k * (h j * (v k j : ℝ)) := by
      rw [← Finset.sum_attach s]
      exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbij] using hj'
  have hi0 := Fintype.linearIndependent_iff.mp hwR _ hsum' (e ⟨i, hi⟩)
  simpa using hi0

/-- Real linear span of the weighted image of a sublattice `Λ ≤ ℤ^n`. -/
noncomputable def latSpan (h : Fin n → ℝ) (Λ : Submodule ℤ (Fin n → ℤ)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (weightedEmbed h '' (Λ : Set (Fin n → ℤ)))

theorem mem_latSpan_of_mem {h : Fin n → ℝ} {Λ : Submodule ℤ (Fin n → ℤ)} {x : Fin n → ℤ}
    (hx : x ∈ Λ) : weightedEmbed h x ∈ latSpan h Λ :=
  Submodule.subset_span ⟨x, hx, rfl⟩

theorem latSpan_mono {h : Fin n → ℝ} {Λ₁ Λ₂ : Submodule ℤ (Fin n → ℤ)} (hle : Λ₁ ≤ Λ₂) :
    latSpan h Λ₁ ≤ latSpan h Λ₂ :=
  Submodule.span_mono (Set.image_mono hle)

/-- `ℤ`-basis vectors of `Λ` map to an `ℝ`-basis of `latSpan h Λ`. -/
noncomputable def latSpanBasis {h : Fin n → ℝ} (hh : ∀ j, 0 < h j) (Λ : Submodule ℤ (Fin n → ℤ))
    {ι : Type*} [Fintype ι] (b : Basis ι ℤ Λ) :
    Basis ι ℝ (latSpan h Λ) := by
  refine Basis.mk (v :=
    fun i ↦ ⟨weightedEmbed h (b i : Fin n → ℤ), mem_latSpan_of_mem (b i).property⟩)
    ?_ ?_
  · have hliZ : LinearIndependent ℤ (fun i ↦ (b i : Fin n → ℤ)) :=
      b.linearIndependent.map' Λ.subtype Λ.ker_subtype
    have hliR := linearIndependent_weightedEmbed hh hliZ
    exact LinearIndependent.of_comp (latSpan h Λ).subtype hliR
  · intro ⟨y, hy⟩ _
    have hsub : weightedEmbed h '' (Λ : Set (Fin n → ℤ)) ⊆
        Submodule.span ℝ (Set.range fun i ↦ weightedEmbed h (b i : Fin n → ℤ)) := by
      rintro _ ⟨x, hx, rfl⟩
      have hx' : (⟨x, hx⟩ : Λ) = ∑ i, b.repr ⟨x, hx⟩ i • b i := (b.sum_repr ⟨x, hx⟩).symm
      have hxval : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : Fin n → ℤ) := by
        have h := congrArg Subtype.val hx'
        simpa only [Submodule.coe_sum, SetLike.val_smul] using h
      rw [hxval, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hy' : y ∈ Submodule.span ℝ (Set.range fun i ↦ weightedEmbed h (b i : Fin n → ℤ)) :=
      (Submodule.span_le.mpr hsub) hy
    rw [Submodule.mem_span_range_iff_exists_fun] at hy' ⊢
    obtain ⟨c, hc⟩ := hy'
    exact ⟨c, Subtype.ext (by simpa using hc)⟩

@[simp]
theorem latSpanBasis_apply {h : Fin n → ℝ} (hh : ∀ j, 0 < h j) (Λ : Submodule ℤ (Fin n → ℤ))
    {ι : Type*} [Fintype ι] (b : Basis ι ℤ Λ) (i : ι) :
    ((latSpanBasis hh Λ b i : latSpan h Λ) : EuclideanSpace ℝ (Fin n)) =
      weightedEmbed h (b i : Fin n → ℤ) := by
  simp [latSpanBasis]

theorem finrank_latSpan {h : Fin n → ℝ} (hh : ∀ j, 0 < h j) (Λ : Submodule ℤ (Fin n → ℤ)) :
    Module.finrank ℝ (latSpan h Λ) = Module.finrank ℤ Λ := by
  let b := Free.chooseBasis ℤ Λ
  rw [Module.finrank_eq_card_basis (latSpanBasis hh Λ b), Module.finrank_eq_card_basis b]

/-- Weighted Euclidean covolume of a sublattice `Λ ≤ ℤ^n`, defined via the Gram determinant of a
`ℤ`-basis. -/
noncomputable def latCovolume (h : Fin n → ℝ) (Λ : Submodule ℤ (Fin n → ℤ)) : ℝ :=
  Real.sqrt
    (Matrix.gram ℝ (fun i ↦ weightedEmbed h (Free.chooseBasis ℤ Λ i : Fin n → ℤ))).det

/-- Isometric transport of `Λ ≤ ℤ^n` of rank `k` to a full `ℤ`-lattice in
`EuclideanSpace ℝ (Fin k)`. -/
noncomputable def latIso {h : Fin n → ℝ} (hh : ∀ j, 0 < h j) (Λ : Submodule ℤ (Fin n → ℤ)) :
    latSpan h Λ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℤ Λ)) :=
  ((stdOrthonormalBasis ℝ (latSpan h Λ)).reindex (finCongr (finrank_latSpan hh Λ))).repr

/-- Realized full `ℤ`-lattice in `EuclideanSpace ℝ (Fin (finrank ℤ Λ))` isometric to `Λ`. -/
noncomputable def latRealize {h : Fin n → ℝ} (hh : ∀ j, 0 < h j) (Λ : Submodule ℤ (Fin n → ℤ)) :
    Submodule ℤ (EuclideanSpace ℝ (Fin (Module.finrank ℤ Λ))) :=
  Submodule.span ℤ (Set.range fun i ↦
    latIso hh Λ ⟨weightedEmbed h (Free.chooseBasis ℤ Λ i : Fin n → ℤ),
      mem_latSpan_of_mem (Free.chooseBasis ℤ Λ i).property⟩)

/-- Canonical `ℤ`-linear isometry from `Λ` onto `latRealize hh Λ`. -/
noncomputable def latRealizeMap {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) :
    Λ →ₗ[ℤ] EuclideanSpace ℝ (Fin (Module.finrank ℤ Λ)) where
  toFun x := latIso hh Λ ⟨weightedEmbed h (x : Fin n → ℤ), mem_latSpan_of_mem x.property⟩
  map_add' x y := by
    have : (⟨weightedEmbed h ((x + y : Λ) : Fin n → ℤ), mem_latSpan_of_mem (x + y).property⟩ :
        latSpan h Λ) =
        ⟨weightedEmbed h (x : Fin n → ℤ), mem_latSpan_of_mem x.property⟩ +
          ⟨weightedEmbed h (y : Fin n → ℤ), mem_latSpan_of_mem y.property⟩ := by
      ext; simp
    rw [this, map_add]
  map_smul' c x := by
    have : (⟨weightedEmbed h ((c • x : Λ) : Fin n → ℤ), mem_latSpan_of_mem (c • x).property⟩ :
        latSpan h Λ) =
        (c : ℝ) • ⟨weightedEmbed h (x : Fin n → ℤ), mem_latSpan_of_mem x.property⟩ := by
      ext j
      simp [mul_left_comm]
    rw [this, map_smul, Int.cast_smul_eq_zsmul]
    rfl

theorem latRealizeMap_eq_latIso {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) (x : Λ) :
    latRealizeMap hh Λ x =
      latIso hh Λ ⟨weightedEmbed h (x : Fin n → ℤ), mem_latSpan_of_mem x.property⟩ := by rfl

theorem norm_latRealizeMap {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) (x : Λ) :
    ‖latRealizeMap hh Λ x‖ = ‖weightedEmbed h (x : Fin n → ℤ)‖ := by
  simp [latRealizeMap]

theorem inner_latRealizeMap {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) (x y : Λ) :
    ⟪latRealizeMap hh Λ x, latRealizeMap hh Λ y⟫_ℝ =
      ⟪weightedEmbed h (x : Fin n → ℤ), weightedEmbed h (y : Fin n → ℤ)⟫_ℝ := by
  simp [latRealizeMap]

theorem latRealizeMap_injective {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) :
    Function.Injective (latRealizeMap hh Λ) := by
  intro x y hxy
  have h1 := (latIso hh Λ).injective hxy
  have h2 : weightedEmbed h (x : Fin n → ℤ) = weightedEmbed h (y : Fin n → ℤ) :=
    congrArg Subtype.val h1
  exact Subtype.ext (weightedEmbed_injective hh h2)

theorem range_latRealizeMap {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) :
    LinearMap.range (latRealizeMap hh Λ) = latRealize hh Λ := by
  let b := Free.chooseBasis ℤ Λ
  ext z
  simp only [LinearMap.mem_range, latRealize]
  constructor
  · rintro ⟨x, rfl⟩
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro hz
    refine Submodule.span_induction (fun y hy ↦ ?_) ⟨0, map_zero _⟩
      (fun _ _ _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩)
      (fun c _ _ ⟨x, hx⟩ ↦ ⟨c • x, by rw [map_smul, hx]⟩) hz
    rcases hy with ⟨i, rfl⟩
    exact ⟨b i, rfl⟩

/-- `ℝ`-basis of `EuclideanSpace ℝ (Fin (finrank ℤ Λ))` formed by any `ℤ`-basis of `Λ`. -/
noncomputable def latRealizeRealBasis {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) {ι : Type*} [Fintype ι] (b : Basis ι ℤ Λ) :
    Basis ι ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℤ Λ))) :=
  (latSpanBasis hh Λ b).map (latIso hh Λ).toLinearEquiv

theorem latRealizeRealBasis_apply {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) {ι : Type*} [Fintype ι] (b : Basis ι ℤ Λ) (i : ι) :
    latRealizeRealBasis hh Λ b i = latRealizeMap hh Λ (b i) := by
  change latIso hh Λ (latSpanBasis hh Λ b i) =
    latIso hh Λ ⟨weightedEmbed h (b i : Fin n → ℤ), mem_latSpan_of_mem (b i).property⟩
  congr 1
  exact Subtype.ext (latSpanBasis_apply hh Λ b i)

theorem latRealize_eq_span_basis {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) {ι : Type*} [Fintype ι] (b : Basis ι ℤ Λ) :
    latRealize hh Λ = Submodule.span ℤ (Set.range (latRealizeRealBasis hh Λ b)) := by
  rw [← range_latRealizeMap hh Λ]
  ext z
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, latRealizeRealBasis_apply hh Λ b i⟩)
  · intro hz
    refine Submodule.span_induction (fun y hy ↦ ?_) ⟨0, map_zero _⟩
      (fun _ _ _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩)
      (fun c _ _ ⟨x, hx⟩ ↦ ⟨c • x, by rw [map_smul, hx]⟩) hz
    rcases hy with ⟨i, rfl⟩
    exact ⟨b i, (latRealizeRealBasis_apply hh Λ b i).symm⟩

theorem discreteTopology_latRealize {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) :
    DiscreteTopology (latRealize hh Λ) := by
  rw [latRealize_eq_span_basis hh Λ (Free.chooseBasis ℤ Λ)]
  infer_instance

theorem isZLattice_latRealize {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) [DiscreteTopology (latRealize hh Λ)] :
    IsZLattice ℝ (latRealize hh Λ) :=
  ⟨by rw [latRealize_eq_span_basis hh Λ (Free.chooseBasis ℤ Λ)]; exact ZSpan.span_top _⟩

private theorem covolume_latRealize_sq_eq_det_gram {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) [DiscreteTopology (latRealize hh Λ)]
    [IsZLattice ℝ (latRealize hh Λ)] {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Basis κ ℤ Λ) :
    ZLattice.covolume (latRealize hh Λ) ^ 2 =
      (Matrix.gram ℝ (fun i ↦ weightedEmbed h (c i : Fin n → ℤ))).det := by
  let e : Λ ≃ₗ[ℤ] latRealize hh Λ :=
    (LinearEquiv.ofInjective (latRealizeMap hh Λ) (latRealizeMap_injective hh Λ)).trans
      (LinearEquiv.ofEq _ _ (range_latRealizeMap hh Λ))
  have hcov := ZLattice.covolume_sq_eq_det_gram (latRealize hh Λ) (c.map e)
  rw [hcov]
  congr 1
  ext i j
  simp only [Matrix.gram_apply, Basis.map_apply, e, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply]
  exact inner_latRealizeMap hh Λ (c i) (c j)

theorem latCovolume_sq_eq_det_gram {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ Λ) :
    latCovolume h Λ ^ 2 =
      (Matrix.gram ℝ (fun i ↦ weightedEmbed h (b i : Fin n → ℤ))).det := by
  let _ : DiscreteTopology (latRealize hh Λ) := discreteTopology_latRealize hh Λ
  let _ : IsZLattice ℝ (latRealize hh Λ) := isZLattice_latRealize hh Λ
  have h0 := covolume_latRealize_sq_eq_det_gram hh Λ (Free.chooseBasis ℤ Λ)
  have h1 := covolume_latRealize_sq_eq_det_gram hh Λ b
  have hnonneg : 0 ≤ (Matrix.gram ℝ (fun i ↦
      weightedEmbed h (Free.chooseBasis ℤ Λ i : Fin n → ℤ))).det := by
    rw [← h0]; positivity
  rw [latCovolume, Real.sq_sqrt hnonneg, ← h0, h1]

theorem covolume_latRealize_eq_latCovolume {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) [DiscreteTopology (latRealize hh Λ)]
    [IsZLattice ℝ (latRealize hh Λ)] :
    ZLattice.covolume (latRealize hh Λ) = latCovolume h Λ := by
  let b := Free.chooseBasis ℤ Λ
  have hsq : ZLattice.covolume (latRealize hh Λ) ^ 2 = latCovolume h Λ ^ 2 := by
    rw [covolume_latRealize_sq_eq_det_gram hh Λ b, latCovolume_sq_eq_det_gram hh Λ b]
  have hpos1 : 0 ≤ ZLattice.covolume (latRealize hh Λ) := (ZLattice.covolume_pos _ _).le
  have hpos2 : 0 ≤ latCovolume h Λ := Real.sqrt_nonneg _
  nlinarith

theorem latCovolume_pos {h : Fin n → ℝ} (hh : ∀ j, 0 < h j) (Λ : Submodule ℤ (Fin n → ℤ)) :
    0 < latCovolume h Λ := by
  let _ : DiscreteTopology (latRealize hh Λ) := discreteTopology_latRealize hh Λ
  let _ : IsZLattice ℝ (latRealize hh Λ) := isZLattice_latRealize hh Λ
  rw [← covolume_latRealize_eq_latCovolume hh Λ]
  exact ZLattice.covolume_pos _ _

theorem latCovolume_bot {h : Fin n → ℝ} (hh : ∀ j, 0 < h j) :
    latCovolume h (⊥ : Submodule ℤ (Fin n → ℤ)) = 1 := by
  let b : Basis (Fin 0) ℤ (⊥ : Submodule ℤ (Fin n → ℤ)) :=
    Basis.empty (⊥ : Submodule ℤ (Fin n → ℤ))
  have hsq := latCovolume_sq_eq_det_gram hh ⊥ b
  simp only [Matrix.det_isEmpty] at hsq
  have hpos := latCovolume_pos hh (⊥ : Submodule ℤ (Fin n → ℤ))
  nlinarith

theorem latCovolume_top {h : Fin n → ℝ} (hh : ∀ j, 0 < h j) :
    latCovolume h (⊤ : Submodule ℤ (Fin n → ℤ)) = ∏ j, h j := by
  let b : Basis (Fin n) ℤ (⊤ : Submodule ℤ (Fin n → ℤ)) :=
    (Pi.basisFun ℤ (Fin n)).map Submodule.topEquiv.symm
  have hsq := latCovolume_sq_eq_det_gram hh ⊤ b
  have hdiag : Matrix.gram ℝ (fun i ↦ weightedEmbed h (b i : Fin n → ℤ)) =
      Matrix.diagonal (fun i ↦ h i ^ 2) := by
    ext i j
    simp only [Matrix.gram_apply, Matrix.diagonal_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, weightedEmbed_apply, b, Basis.map_apply, Pi.basisFun_apply,
      Submodule.topEquiv_symm_apply_coe, Pi.single_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
      simp [sq]
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]
  have hprod : ∏ i : Fin n, h i ^ 2 = (∏ i : Fin n, h i) ^ 2 := Finset.prod_pow _ _ _
  rw [hdiag, Matrix.det_diagonal, hprod] at hsq
  have hpos1 := latCovolume_pos hh (⊤ : Submodule ℤ (Fin n → ℤ))
  have hpos2 : 0 < ∏ j, h j := Finset.prod_pos fun j _ ↦ hh j
  nlinarith

theorem latCovolume_sq_eq_sum_plucker {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) {k : ℕ} (b : Basis (Fin k) ℤ Λ) :
    latCovolume h Λ ^ 2 =
      ∑ s : Set.powersetCard (Fin n) k,
        (∏ t : Fin k, h (Set.powersetCard.ofFinEmbEquiv.symm s t) ^ 2) *
          ((TauCeti.plucker (R := ℤ) (fun i ↦ (b i : Fin n → ℤ)) s : ℤ) : ℝ) ^ 2 := by
  rw [latCovolume_sq_eq_det_gram hh Λ b]
  have hcb := TauCeti.sum_norm_plucker_sq_eq_re_det_gram (𝕜 := ℝ)
    (fun i : Fin k ↦ fun j : Fin n ↦ h j * ((b i : Fin n → ℤ) j : ℝ))
  simp only [RCLike.re_to_real, Real.norm_eq_abs, sq_abs] at hcb
  have hgram_eq :
      Matrix.gram ℝ (fun i ↦ weightedEmbed h (b i : Fin n → ℤ)) =
        Matrix.gram ℝ (fun i : Fin k ↦
          WithLp.toLp 2 (fun j : Fin n ↦ h j * ((b i : Fin n → ℤ) j : ℝ))) := by
    ext i j
    simp only [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      weightedEmbed_apply]
  rw [hgram_eq, ← hcb]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hfac : TauCeti.plucker (fun i : Fin k ↦ fun j : Fin n ↦ h j * ((b i : Fin n → ℤ) j : ℝ)) s =
      (∏ t : Fin k, h (Set.powersetCard.ofFinEmbEquiv.symm s t)) *
        ((TauCeti.plucker (R := ℤ) (fun i ↦ (b i : Fin n → ℤ)) s : ℤ) : ℝ) := by
    rw [TauCeti.plucker_apply, TauCeti.plucker_apply, Int.cast_det]
    exact Matrix.det_mul_row (fun j ↦ h (Set.powersetCard.ofFinEmbEquiv.symm s j))
      (Matrix.of fun i j ↦ ((b i : Fin n → ℤ) (Set.powersetCard.ofFinEmbEquiv.symm s j) : ℝ))
  rw [hfac, mul_pow, Finset.prod_pow]

theorem pow_le_latCovolume {h : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) (hh : ∀ j, δ ≤ h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) :
    δ ^ Module.finrank ℤ Λ ≤ latCovolume h Λ := by
  have hhpos : ∀ j, 0 < h j := fun j ↦ lt_of_lt_of_le hδ (hh j)
  set k := Module.finrank ℤ Λ
  let b : Basis (Fin k) ℤ Λ :=
    (Free.chooseBasis ℤ Λ).reindex
      (Fintype.equivFinOfCardEq (Module.finrank_eq_card_chooseBasisIndex ℤ Λ).symm)
  have hcb := latCovolume_sq_eq_sum_plucker hhpos Λ b
  have hli : LinearIndependent ℤ (fun i ↦ (b i : Fin n → ℤ)) :=
    b.linearIndependent.map' Λ.subtype Λ.ker_subtype
  have hne : TauCeti.plucker (R := ℤ) (fun i ↦ (b i : Fin n → ℤ)) ≠ 0 :=
    (TauCeti.plucker_ne_zero_iff _).mpr hli
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hne
  have hge1 :
      (1 : ℝ) ≤ ((TauCeti.plucker (R := ℤ) (fun i ↦ (b i : Fin n → ℤ)) s₀ : ℤ) : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ |TauCeti.plucker (R := ℤ) (fun i ↦ (b i : Fin n → ℤ)) s₀| :=
      Int.one_le_abs hs₀
    have h1R :
        (1 : ℝ) ≤ |((TauCeti.plucker (R := ℤ) (fun i ↦ (b i : Fin n → ℤ)) s₀ : ℤ) : ℝ)| := by
      exact_mod_cast h1
    nlinarith [sq_abs ((TauCeti.plucker (R := ℤ) (fun i ↦ (b i : Fin n → ℤ)) s₀ : ℤ) : ℝ)]
  have hprod : (δ ^ k) ^ 2 ≤ ∏ t : Fin k, h (Set.powersetCard.ofFinEmbEquiv.symm s₀ t) ^ 2 := by
    calc (δ ^ k) ^ 2 = (δ ^ 2) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]
      _ = ∏ _t : Fin k, δ ^ 2 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ t : Fin k, h (Set.powersetCard.ofFinEmbEquiv.symm s₀ t) ^ 2 := by
        gcongr; exact hh _
  have hsq : (δ ^ k) ^ 2 ≤ latCovolume h Λ ^ 2 := by
    rw [hcb]
    calc (δ ^ k) ^ 2
        ≤ (∏ t : Fin k, h (Set.powersetCard.ofFinEmbEquiv.symm s₀ t) ^ 2) * 1 := by
          rw [mul_one]; exact hprod
      _ ≤ (∏ t : Fin k, h (Set.powersetCard.ofFinEmbEquiv.symm s₀ t) ^ 2) *
            ((TauCeti.plucker (R := ℤ) (fun i ↦ (b i : Fin n → ℤ)) s₀ : ℤ) : ℝ) ^ 2 := by
          gcongr
      _ ≤ ∑ s : Set.powersetCard (Fin n) k,
            (∏ t : Fin k, h (Set.powersetCard.ofFinEmbEquiv.symm s t) ^ 2) *
              ((TauCeti.plucker (R := ℤ) (fun i ↦ (b i : Fin n → ℤ)) s : ℤ) : ℝ) ^ 2 :=
          Finset.single_le_sum (f := fun s : Set.powersetCard (Fin n) k ↦
            (∏ t : Fin k, h (Set.powersetCard.ofFinEmbEquiv.symm s t) ^ 2) *
              ((TauCeti.plucker (R := ℤ) (fun i ↦ (b i : Fin n → ℤ)) s : ℤ) : ℝ) ^ 2)
            (fun s _ ↦ by positivity) (Finset.mem_univ s₀)
  have hpos1 : 0 ≤ δ ^ k := by positivity
  have hpos2 : 0 ≤ latCovolume h Λ := (latCovolume_pos hhpos Λ).le
  nlinarith

theorem latCovolume_eq_relIndex_mul {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    {Λ₁ Λ₂ : Submodule ℤ (Fin n → ℤ)} (hle : Λ₁ ≤ Λ₂)
    (hrk : Module.finrank ℤ Λ₁ = Module.finrank ℤ Λ₂) :
    latCovolume h Λ₁ = (Λ₁.toAddSubgroup.relIndex Λ₂.toAddSubgroup : ℝ) * latCovolume h Λ₂ := by
  let _ : DiscreteTopology (latRealize hh Λ₂) := discreteTopology_latRealize hh Λ₂
  let _ : IsZLattice ℝ (latRealize hh Λ₂) := isZLattice_latRealize hh Λ₂
  let incl : Λ₁ →ₗ[ℤ] Λ₂ := Submodule.inclusion hle
  let φ := (latRealizeMap hh Λ₂).comp incl
  let L₁ := LinearMap.range φ
  have hL₁_le : L₁ ≤ latRealize hh Λ₂ := by
    rw [← range_latRealizeMap hh Λ₂]
    rintro _ ⟨x, rfl⟩
    exact ⟨incl x, rfl⟩
  have hdisc1 : DiscreteTopology L₁ :=
    DiscreteTopology.of_continuous_injective (continuous_inclusion hL₁_le)
      (Set.inclusion_injective hL₁_le)
  have hspan1 :
      Submodule.span ℝ (L₁ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℤ Λ₂)))) = ⊤ := by
    let b₁ := Free.chooseBasis ℤ Λ₁
    have hli : LinearIndependent ℝ (fun i ↦ φ (b₁ i)) := by
      have hli0 : LinearIndependent ℝ (fun i ↦ weightedEmbed h (b₁ i : Fin n → ℤ)) :=
        linearIndependent_weightedEmbed hh (b₁.linearIndependent.map' Λ₁.subtype Λ₁.ker_subtype)
      have hliW : LinearIndependent ℝ (fun i ↦
          (⟨weightedEmbed h (b₁ i : Fin n → ℤ), mem_latSpan_of_mem (hle (b₁ i).property)⟩ :
            latSpan h Λ₂)) :=
        LinearIndependent.of_comp (latSpan h Λ₂).subtype hli0
      exact hliW.map' (latIso hh Λ₂).toLinearEquiv.toLinearMap (latIso hh Λ₂).toLinearEquiv.ker
    have hcard : Fintype.card (Free.ChooseBasisIndex ℤ Λ₁) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℤ Λ₂))) := by
      rw [← Module.finrank_eq_card_chooseBasisIndex, hrk, finrank_euclideanSpace_fin]
    have htop : Submodule.span ℝ (Set.range fun i ↦ φ (b₁ i)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, hcard])
    rw [eq_top_iff, ← htop]
    exact Submodule.span_mono (Set.range_subset_iff.mpr fun i ↦ ⟨b₁ i, rfl⟩)
  let _ : IsZLattice ℝ L₁ := ⟨hspan1⟩
  have hcov1 : ZLattice.covolume L₁ = latCovolume h Λ₁ := by
    let b₁ := Free.chooseBasis ℤ Λ₁
    have hφinj : Function.Injective φ :=
      (latRealizeMap_injective hh Λ₂).comp (Submodule.inclusion_injective hle)
    let e₁ : Λ₁ ≃ₗ[ℤ] L₁ := LinearEquiv.ofInjective φ hφinj
    have hsq : ZLattice.covolume L₁ ^ 2 = latCovolume h Λ₁ ^ 2 := by
      rw [latCovolume_sq_eq_det_gram hh Λ₁ b₁, ZLattice.covolume_sq_eq_det_gram L₁ (b₁.map e₁)]
      congr 1
      ext i j
      simp only [Matrix.gram_apply, Basis.map_apply, e₁, φ]
      exact inner_latRealizeMap hh Λ₂ (incl (b₁ i)) (incl (b₁ j))
    have hpos1 : 0 ≤ ZLattice.covolume L₁ := (ZLattice.covolume_pos _ _).le
    have hpos2 : 0 ≤ latCovolume h Λ₁ := (latCovolume_pos hh Λ₁).le
    nlinarith
  have hrel := ZLattice.covolume_div_covolume_eq_relIndex' L₁ (latRealize hh Λ₂) hL₁_le
  have hrel_eq : L₁.toAddSubgroup.relIndex (latRealize hh Λ₂).toAddSubgroup =
      Λ₁.toAddSubgroup.relIndex Λ₂.toAddSubgroup := by
    let e : Λ₂.toAddSubgroup ≃+ (latRealize hh Λ₂).toAddSubgroup :=
      ((LinearEquiv.ofInjective (latRealizeMap hh Λ₂) (latRealizeMap_injective hh Λ₂)).trans
        (LinearEquiv.ofEq _ _ (range_latRealizeMap hh Λ₂))).toAddEquiv
    have hmap : L₁.toAddSubgroup.comap (latRealize hh Λ₂).toAddSubgroup.subtype =
        (Λ₁.toAddSubgroup.comap Λ₂.toAddSubgroup.subtype).map e.toAddMonoidHom := by
      ext ⟨z, hz⟩
      simp only [AddSubgroup.mem_comap, AddSubgroup.coe_subtype, AddSubgroup.mem_map,
        AddEquiv.coe_toAddMonoidHom]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨⟨(x : Fin n → ℤ), hle x.property⟩, x.property, rfl⟩
      · rintro ⟨⟨x, hx2⟩, hx1, hxz⟩
        refine ⟨⟨x, hx1⟩, ?_⟩
        exact congrArg Subtype.val hxz
    have hidx1 : L₁.toAddSubgroup.relIndex (latRealize hh Λ₂).toAddSubgroup =
        (L₁.toAddSubgroup.comap (latRealize hh Λ₂).toAddSubgroup.subtype).index := rfl
    have hidx2 : Λ₁.toAddSubgroup.relIndex Λ₂.toAddSubgroup =
        (Λ₁.toAddSubgroup.comap Λ₂.toAddSubgroup.subtype).index := rfl
    rw [hidx1, hidx2, hmap]
    exact AddSubgroup.index_map_equiv _ e
  rw [hcov1, covolume_latRealize_eq_latCovolume hh Λ₂, hrel_eq] at hrel
  exact (div_eq_iff (latCovolume_pos hh Λ₂).ne').mp hrel

/-- Existence of a sublattice `Λ₀ ∈ S` minimizing `A^(rank Λ) * latCovolume h Λ`. -/
theorem exists_min_weighted_covolume {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    {A : ℝ} (hA : 0 < A) (S : Set (Submodule ℤ (Fin n → ℤ))) (hS : S.Nonempty) :
    ∃ Λ₀ ∈ S, ∀ Λ ∈ S,
      A ^ Module.finrank ℤ Λ₀ * latCovolume h Λ₀ ≤ A ^ Module.finrank ℤ Λ * latCovolume h Λ := by
  obtain ⟨Λ_init, hΛ_init⟩ := hS
  let f : Submodule ℤ (Fin n → ℤ) → ℝ := fun Λ ↦ A ^ Module.finrank ℤ Λ * latCovolume h Λ
  set C : ℝ := f Λ_init
  let T : Set ℝ := f '' {Λ ∈ S | f Λ ≤ C}
  have hT_nonempty : T.Nonempty := ⟨C, Λ_init, ⟨hΛ_init, le_rfl⟩, rfl⟩
  -- Find a positive lower bound `δ` for all weights `h j`.
  obtain ⟨δ, hδpos, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ j : Fin n, δ ≤ h j := by
    by_cases hn : n = 0
    · exact ⟨1, one_pos, fun j ↦ (hn ▸ j).elim0⟩
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      refine ⟨Finset.univ.inf' hne h, ?_, fun j ↦ Finset.inf'_le h (Finset.mem_univ j)⟩
      exact (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hh j
  -- Show `T` is finite by bounding the integer Plücker tuples for each rank `k ≤ n`.
  have hT_finite : T.Finite := by
    let valOfPlucker : (k : ℕ) → (Set.powersetCard (Fin n) k → ℤ) → ℝ := fun k m ↦
      A ^ k * Real.sqrt (∑ s : Set.powersetCard (Fin n) k,
        (∏ t : Fin k, h (Set.powersetCard.ofFinEmbEquiv.symm s t) ^ 2) * (m s : ℝ) ^ 2)
    let bound (k : ℕ) : ℤ := ⌈C / (A ^ k * δ ^ k)⌉ + 1
    let box (k : ℕ) : Set (Set.powersetCard (Fin n) k → ℤ) :=
      Set.pi Set.univ fun _ ↦ Set.Icc (-bound k) (bound k)
    have hbox_fin : ∀ k : ℕ, (box k).Finite := fun k ↦
      Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
    have hsub : T ⊆ ⋃ k ∈ Finset.range (n + 1), valOfPlucker k '' box k := by
      rintro _ ⟨Λ, ⟨_, hfΛ⟩, rfl⟩
      set k := Module.finrank ℤ Λ
      have hkn : k < n + 1 := by
        have hle : k ≤ Module.finrank ℤ (Fin n → ℤ) := Submodule.finrank_le Λ
        rw [Module.finrank_fin_fun] at hle
        omega
      refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hkn, ?_⟩
      let b : Basis (Fin k) ℤ Λ :=
        (Free.chooseBasis ℤ Λ).reindex
          (Fintype.equivFinOfCardEq (Module.finrank_eq_card_chooseBasisIndex ℤ Λ).symm)
      let m : Set.powersetCard (Fin n) k → ℤ :=
        TauCeti.plucker (R := ℤ) (fun i ↦ (b i : Fin n → ℤ))
      refine ⟨m, ?_, ?_⟩
      · intro s _
        have hcb := latCovolume_sq_eq_sum_plucker hh Λ b
        have hsingle : (∏ t : Fin k, h (Set.powersetCard.ofFinEmbEquiv.symm s t) ^ 2) *
            (m s : ℝ) ^ 2 ≤ latCovolume h Λ ^ 2 := by
          rw [hcb]
          exact Finset.single_le_sum (f := fun s' : Set.powersetCard (Fin n) k ↦
            (∏ t : Fin k, h (Set.powersetCard.ofFinEmbEquiv.symm s' t) ^ 2) *
              (m s' : ℝ) ^ 2) (fun s' _ ↦ by positivity) (Finset.mem_univ s)
        have hprod : (δ ^ k) ^ 2 ≤
            ∏ t : Fin k, h (Set.powersetCard.ofFinEmbEquiv.symm s t) ^ 2 := by
          calc (δ ^ k) ^ 2 = (δ ^ 2) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]
            _ = ∏ _t : Fin k, δ ^ 2 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            _ ≤ ∏ t : Fin k, h (Set.powersetCard.ofFinEmbEquiv.symm s t) ^ 2 := by
              gcongr; exact hδle _
        have hms : (δ ^ k * |(m s : ℝ)|) ^ 2 ≤ latCovolume h Λ ^ 2 := by
          calc (δ ^ k * |(m s : ℝ)|) ^ 2 = (δ ^ k) ^ 2 * (m s : ℝ) ^ 2 := by rw [mul_pow, sq_abs]
            _ ≤ (∏ t : Fin k, h (Set.powersetCard.ofFinEmbEquiv.symm s t) ^ 2) * (m s : ℝ) ^ 2 :=
              by gcongr
            _ ≤ latCovolume h Λ ^ 2 := hsingle
        have hms1 : δ ^ k * |(m s : ℝ)| ≤ latCovolume h Λ := by
          have h1 : 0 ≤ δ ^ k * |(m s : ℝ)| := by positivity
          have h2 : 0 ≤ latCovolume h Λ := (latCovolume_pos hh Λ).le
          nlinarith
        have hms2 : |(m s : ℝ)| ≤ C / (A ^ k * δ ^ k) := by
          rw [le_div_iff₀ (by positivity)]
          have hmul : A ^ k * (δ ^ k * |(m s : ℝ)|) ≤ A ^ k * latCovolume h Λ :=
            mul_le_mul_of_nonneg_left hms1 (by positivity)
          have hf' : A ^ k * latCovolume h Λ ≤ C := hfΛ
          linarith
        have hceil : |(m s : ℝ)| ≤ (bound k : ℝ) := by
          have h1 : C / (A ^ k * δ ^ k) ≤ (⌈C / (A ^ k * δ ^ k)⌉ : ℝ) := Int.le_ceil _
          have h2 : (bound k : ℝ) = (⌈C / (A ^ k * δ ^ k)⌉ : ℝ) + 1 := by simp [bound]
          linarith
        have habsZ : |m s| ≤ bound k := by exact_mod_cast hceil
        exact abs_le.mp habsZ
      · simp only [valOfPlucker, f, m, k]
        rw [← latCovolume_sq_eq_sum_plucker hh Λ b, Real.sqrt_sq (latCovolume_pos hh Λ).le]
    exact ((Finset.finite_toSet (Finset.range (n + 1))).biUnion fun k _ ↦
      (hbox_fin k).image (valOfPlucker k)).subset hsub
  obtain ⟨y, hyT, hymin⟩ : ∃ y ∈ T, ∀ z ∈ T, y ≤ z := by
    let Tf := hT_finite.toFinset
    have hTf : Tf.Nonempty := by simpa [Tf] using hT_nonempty
    refine ⟨Tf.min' hTf, hT_finite.mem_toFinset.mp (Finset.min'_mem Tf hTf), fun z hz ↦ ?_⟩
    exact Finset.min'_le Tf z (hT_finite.mem_toFinset.mpr hz)
  rcases hyT with ⟨Λ₀, ⟨hΛ₀S, hΛ₀C⟩, hyΛ₀⟩
  refine ⟨Λ₀, hΛ₀S, fun Λ hΛS ↦ ?_⟩
  change f Λ₀ ≤ f Λ
  by_cases hle : f Λ ≤ C
  · rw [hyΛ₀]
    exact hymin (f Λ) ⟨Λ, ⟨hΛS, hle⟩, rfl⟩
  · exact hΛ₀C.trans (le_of_not_ge hle)

/-- Orthogonal-block Gram determinant factorization for a linearly independent split family. -/
theorem det_gram_sumElim_eq_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (v₁ : ι₁ → E) (v₂ : ι₂ → E)
    (hli : LinearIndependent ℝ (Sum.elim v₁ v₂)) :
    let W₁ := Submodule.span ℝ (Set.range v₁)
    (Matrix.gram ℝ (Sum.elim v₁ v₂)).det =
      (Matrix.gram ℝ v₁).det *
        (Matrix.gram ℝ (fun j ↦ v₂ j - W₁.starProjection (v₂ j))).det := by
  intro W₁
  let W := Submodule.span ℝ (Set.range (Sum.elim v₁ v₂))
  let W₂ : Submodule ℝ E := W ⊓ W₁ᗮ
  have hli1 : LinearIndependent ℝ v₁ := hli.comp Sum.inl Sum.inl_injective
  have hdim1 : Module.finrank ℝ W₁ = Fintype.card ι₁ := by
    rw [finrank_span_eq_card hli1]
  have hdimW : Module.finrank ℝ W = Fintype.card ι₁ + Fintype.card ι₂ := by
    rw [finrank_span_eq_card hli, Fintype.card_sum]
  have hW₁_le : W₁ ≤ W :=
    Submodule.span_mono (Set.range_subset_iff.mpr fun i ↦ ⟨Sum.inl i, rfl⟩)
  have hW_eq : W₁ ⊔ W₂ = W := by
    refine le_antisymm (sup_le hW₁_le inf_le_left) fun x hx ↦ ?_
    have hproj : W₁.starProjection x ∈ W₁ := Submodule.starProjection_apply_mem W₁ x
    have horth : x - W₁.starProjection x ∈ W₁ᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have hmemW : x - W₁.starProjection x ∈ W := W.sub_mem hx (hW₁_le hproj)
    have hsum : x = W₁.starProjection x + (x - W₁.starProjection x) := by abel
    rw [hsum]
    exact Submodule.add_mem_sup hproj ⟨hmemW, horth⟩
  have hdisj : Disjoint W₁ W₂ := by
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hx1 hx2.2)
  have hdim2 : Module.finrank ℝ W₂ = Fintype.card ι₂ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    rw [hW_eq, hdisj.eq_bot, finrank_bot, add_zero, hdim1, hdimW] at h
    omega
  let e₁ : OrthonormalBasis ι₁ ℝ W₁ :=
    (stdOrthonormalBasis ℝ W₁).reindex (Fintype.equivOfCardEq (by simp [hdim1]))
  let e₂ : OrthonormalBasis ι₂ ℝ W₂ :=
    (stdOrthonormalBasis ℝ W₂).reindex (Fintype.equivOfCardEq (by simp [hdim2]))
  let emb1 : W₁ →ₗ[ℝ] W := Submodule.inclusion hW₁_le
  let emb2 : W₂ →ₗ[ℝ] W := Submodule.inclusion inf_le_left
  have hortho : Orthonormal ℝ (Sum.elim (fun i ↦ emb1 (e₁ i)) (fun j ↦ emb2 (e₂ j))) := by
    rw [orthonormal_iff_ite]
    rintro (i | j) (i' | j')
    · change ⟪(e₁ i : E), (e₁ i' : E)⟫_ℝ = _
      simpa using (orthonormal_iff_ite.mp e₁.orthonormal) i i'
    · change ⟪(e₁ i : E), (e₂ j' : E)⟫_ℝ = _
      simp only [Sum.inl_ne_inr, ↓reduceIte]
      exact Submodule.inner_right_of_mem_orthogonal (e₁ i).property (e₂ j').property.2
    · change ⟪(e₂ j : E), (e₁ i' : E)⟫_ℝ = _
      simp only [Sum.inr_ne_inl, ↓reduceIte]
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (e₁ i').property (e₂ j).property.2
    · change ⟪(e₂ j : E), (e₂ j' : E)⟫_ℝ = _
      simpa using (orthonormal_iff_ite.mp e₂.orthonormal) j j'
  let e : OrthonormalBasis (ι₁ ⊕ ι₂) ℝ W :=
    OrthonormalBasis.mkOfOrthogonalEqBot hortho (by
      rw [Submodule.orthogonal_eq_bot_iff]
      refine le_antisymm le_top ?_
      rintro ⟨x, hx⟩ _
      rw [← hW_eq, Submodule.mem_sup] at hx
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hx
      have hy₁' : (⟨y₁, hW₁_le hy₁⟩ : W) ∈ Submodule.span ℝ (Set.range (Sum.elim
          (fun i ↦ emb1 (e₁ i)) (fun j ↦ emb2 (e₂ j)))) := by
        have hrepr := (e₁.toBasis.sum_repr ⟨y₁, hy₁⟩).symm
        have hmap := congrArg emb1 hrepr
        rw [map_sum] at hmap
        change emb1 ⟨y₁, hy₁⟩ ∈ _
        rw [hmap]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
      have hy₂' : (⟨y₂, hy₂.1⟩ : W) ∈ Submodule.span ℝ (Set.range (Sum.elim
          (fun i ↦ emb1 (e₁ i)) (fun j ↦ emb2 (e₂ j)))) := by
        have hrepr := (e₂.toBasis.sum_repr ⟨y₂, hy₂⟩).symm
        have hmap := congrArg emb2 hrepr
        rw [map_sum] at hmap
        change emb2 ⟨y₂, hy₂⟩ ∈ _
        rw [hmap]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
      exact Submodule.add_mem _ hy₁' hy₂')
  let u : ι₁ ⊕ ι₂ → W := Sum.elim
    (fun i ↦ ⟨v₁ i, Submodule.subset_span ⟨Sum.inl i, rfl⟩⟩)
    (fun j ↦ ⟨v₂ j, Submodule.subset_span ⟨Sum.inr j, rfl⟩⟩)
  let u₁ : ι₁ → W₁ := fun i ↦ ⟨v₁ i, Submodule.subset_span ⟨i, rfl⟩⟩
  let u₂ : ι₂ → W₂ := fun j ↦ ⟨v₂ j - W₁.starProjection (v₂ j),
    ⟨W.sub_mem (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
      (hW₁_le (Submodule.starProjection_apply_mem W₁ (v₂ j))),
      Submodule.sub_starProjection_mem_orthogonal (v₂ j)⟩⟩
  have hgramW : Matrix.gram ℝ (Sum.elim v₁ v₂) = Matrix.gram ℝ u := by
    ext (i | j) (i' | j') <;> rfl
  have hgram1 : Matrix.gram ℝ v₁ = Matrix.gram ℝ u₁ := by ext i j; rfl
  have hgram2 : Matrix.gram ℝ (fun j ↦ v₂ j - W₁.starProjection (v₂ j)) = Matrix.gram ℝ u₂ := by
    ext i j; rfl
  rw [hgramW, hgram1, hgram2, e.det_gram_eq_norm_det_sq u, e₁.det_gram_eq_norm_det_sq u₁,
    e₂.det_gram_eq_norm_det_sq u₂]
  have hmat : e.toBasis.toMatrix u =
      Matrix.fromBlocks (e₁.toBasis.toMatrix u₁)
        (Matrix.of fun i j ↦ ⟪(e₁ i : E), v₂ j⟫_ℝ) 0 (e₂.toBasis.toMatrix u₂) := by
    ext (i | j) (i' | j')
    · simp only [Module.Basis.toMatrix_apply, Matrix.fromBlocks_apply₁₁,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, e,
        OrthonormalBasis.coe_of_orthogonal_eq_bot_mk, Sum.elim_inl]
      rfl
    · simp only [Module.Basis.toMatrix_apply, Matrix.fromBlocks_apply₁₂,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, e,
        OrthonormalBasis.coe_of_orthogonal_eq_bot_mk, Sum.elim_inl, Matrix.of_apply]
      rfl
    · simp only [Module.Basis.toMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, e,
        OrthonormalBasis.coe_of_orthogonal_eq_bot_mk, Sum.elim_inr]
      change ⟪(e₂ j : E), v₁ i'⟫_ℝ = 0
      rw [real_inner_comm]
      have hv1 : v₁ i' ∈ W₁ := Submodule.subset_span ⟨i', rfl⟩
      exact Submodule.inner_right_of_mem_orthogonal hv1 (e₂ j).property.2
    · simp only [Module.Basis.toMatrix_apply, Matrix.fromBlocks_apply₂₂,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, e,
        OrthonormalBasis.coe_of_orthogonal_eq_bot_mk, Sum.elim_inr]
      change ⟪(e₂ j : E), v₂ j'⟫_ℝ = ⟪(e₂ j : E), v₂ j' - W₁.starProjection (v₂ j')⟫_ℝ
      rw [inner_sub_right]
      have h0 : ⟪(e₂ j : E), (W₁.starProjection (v₂ j') : E)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem W₁ _)
          (e₂ j).property.2
      rw [h0, sub_zero]
  rw [Module.Basis.det_apply, Module.Basis.det_apply, Module.Basis.det_apply, hmat,
    Matrix.det_fromBlocks_zero₂₁, norm_mul]
  simp [mul_pow]

/-- Covolume bound for the hyperplane `ker(x ↦ ∑ j, x_j w_j) ≤ ℤ^n`. -/
theorem latCovolume_ker_linearForm_le {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (w : Fin n → ℤ) (hw : w ≠ 0) :
    let φ : (Fin n → ℤ) →ₗ[ℤ] ℤ :=
      { toFun := fun x ↦ ∑ j, x j * w j
        map_add' := fun x y ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by simp [Finset.mul_sum, mul_assoc] }
    Module.finrank ℤ (LinearMap.ker φ) + 1 = n ∧
      latCovolume h (LinearMap.ker φ) ≤
        Real.sqrt (∑ j, ((w j : ℝ) / h j) ^ 2) * ∏ j, h j := by
  intro φ
  have hφ_ne : LinearMap.range φ ≠ ⊥ := by
    have hex : ∃ j, w j ≠ 0 := by
      by_contra h0; push Not at h0; exact hw (funext h0)
    obtain ⟨j, hj⟩ := hex
    intro hbot
    have hmem : φ (Pi.single j 1) ∈ (⊥ : Submodule ℤ ℤ) := hbot ▸ ⟨Pi.single j 1, rfl⟩
    have hval : φ (Pi.single j 1) = w j := by
      simp [φ, Pi.single_apply]
    rw [Submodule.mem_bot, hval] at hmem
    exact hj hmem
  -- The range of `φ` is a nonzero ideal of `ℤ`, hence generated by some `g₀ > 0`.
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (LinearMap.range φ : Ideal ℤ)
  have hg_ne : g ≠ 0 := by
    intro h0; rw [h0, Submodule.span_singleton_eq_bot.mpr rfl] at hg; exact hφ_ne hg
  set g₀ : ℤ := |g|
  have hg₀_pos : 0 < g₀ := abs_pos.mpr hg_ne
  have hg₀_mem : g₀ ∈ LinearMap.range φ := by
    change g₀ ∈ (LinearMap.range φ : Ideal ℤ)
    rw [hg, Ideal.mem_span_singleton]
    exact (dvd_abs g g).mpr dvd_rfl
  obtain ⟨x₀, hx₀⟩ := hg₀_mem
  have hdvd : ∀ x : Fin n → ℤ, g₀ ∣ φ x := by
    intro x
    have hx : φ x ∈ (LinearMap.range φ : Ideal ℤ) := ⟨x, rfl⟩
    rw [hg, Ideal.mem_span_singleton] at hx
    exact (abs_dvd g (φ x)).mpr hx
  -- Every `x : Fin n → ℤ` decomposes uniquely as `y + c • x₀` with `y ∈ ker φ`.
  let H := LinearMap.ker φ
  let bH := Free.chooseBasis ℤ H
  let B : Basis (Free.ChooseBasisIndex ℤ H ⊕ Unit) ℤ (⊤ : Submodule ℤ (Fin n → ℤ)) := by
    refine Basis.mk (v := Sum.elim (fun i ↦ ⟨(bH i : Fin n → ℤ), trivial⟩)
        (fun _ ↦ ⟨x₀, trivial⟩)) ?_ ?_
    · rw [linearIndependent_iff']
      intro s c hc
      have hsumZ : ∑ a ∈ s, c a • (Sum.elim (fun i ↦ (bH i : Fin n → ℤ)) (fun _ ↦ x₀) a) = 0 := by
        have h := congrArg Subtype.val hc
        simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] at h
        refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans h
        rcases a with i | ⟨⟩ <;> rfl
      have hφsum := congrArg φ hsumZ
      rw [map_zero, map_sum] at hφsum
      have hunit : (if Sum.inr () ∈ s then c (Sum.inr ()) else 0) * g₀ = 0 := by
        conv_rhs => rw [← hφsum]
        by_cases hu : Sum.inr () ∈ s
        · simp only [hu, ↓reduceIte]
          rw [Finset.sum_eq_single (Sum.inr ())]
          · simp only [Sum.elim_inr, map_zsmul, smul_eq_mul, hx₀]
          · rintro (i | ⟨⟩) _ hne
            · simp only [Sum.elim_inl, map_zsmul, LinearMap.mem_ker.mp (bH i).property, smul_zero]
            · exact (hne rfl).elim
          · intro hnot; exact (hnot hu).elim
        · simp only [hu, ↓reduceIte, zero_mul]
          symm
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          rcases a with i | ⟨⟩
          · simp only [Sum.elim_inl, map_zsmul, LinearMap.mem_ker.mp (bH i).property, smul_zero]
          · exact (hu ha).elim
      have hcU : ∀ u : Unit, Sum.inr u ∈ s → c (Sum.inr u) = 0 := by
        intro ⟨⟩ hu
        simp only [hu, ↓reduceIte] at hunit
        exact (mul_eq_zero.mp hunit).resolve_right hg₀_pos.ne'
      have hsumH : ∑ a ∈ s.filter (fun x ↦ x.isLeft),
          c a • (Sum.elim (fun i ↦ (bH i : Fin n → ℤ)) (fun _ ↦ x₀) a) = 0 := by
        rw [← hsumZ]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnot ↦ ?_
        rcases a with i | ⟨⟩
        · exact (hnot (Finset.mem_filter.mpr ⟨ha, rfl⟩)).elim
        · simp [hcU () ha]
      have hliH : LinearIndependent ℤ (fun i ↦ (bH i : Fin n → ℤ)) :=
        bH.linearIndependent.map' H.subtype H.ker_subtype
      intro a ha
      rcases a with i | ⟨⟩
      · let t : Finset (Free.ChooseBasisIndex ℤ H) :=
          s.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective)
        have hsumt : ∑ j ∈ t, c (Sum.inl j) • (bH j : Fin n → ℤ) = 0 := by
          rw [← hsumH]
          refine Finset.sum_nbij' (fun j ↦ Sum.inl j)
            (fun a ↦ match a with | Sum.inl j => j | Sum.inr _ => i) ?_ ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Sum.isLeft_inl, and_true]
            exact Finset.mem_preimage.mp hj
          · intro a ha'
            rcases a with j | ⟨⟩
            · exact Finset.mem_preimage.mpr (Finset.mem_filter.mp ha').1
            · simp at ha'
          · intro j _; rfl
          · intro a ha'
            rcases a with j | ⟨⟩
            · rfl
            · simp at ha'
          · intro j _; rfl
        exact (linearIndependent_iff'.mp hliH) t (fun j ↦ c (Sum.inl j)) hsumt i
          (Finset.mem_preimage.mpr ha)
      · exact hcU () ha
    · rintro ⟨x, _⟩ _
      obtain ⟨q, hq⟩ := hdvd x
      have hy : x - q • x₀ ∈ H := by
        change φ (x - q • x₀) = 0
        rw [map_sub, map_zsmul, hx₀, hq, smul_eq_mul, mul_comm, sub_self]
      have hy_repr : (⟨x - q • x₀, hy⟩ : H) = ∑ i, bH.repr ⟨x - q • x₀, hy⟩ i • bH i :=
        (bH.sum_repr ⟨x - q • x₀, hy⟩).symm
      have hx_eq : (⟨x, trivial⟩ : (⊤ : Submodule ℤ (Fin n → ℤ))) =
          (∑ i, bH.repr ⟨x - q • x₀, hy⟩ i •
            (⟨(bH i : Fin n → ℤ), trivial⟩ : (⊤ : Submodule ℤ (Fin n → ℤ)))) +
            q • (⟨x₀, trivial⟩ : (⊤ : Submodule ℤ (Fin n → ℤ))) := by
        ext j
        have hval := congrArg (fun z : H ↦ (z : Fin n → ℤ) j) hy_repr
        simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hval ⊢
        linarith
      rw [hx_eq]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (), rfl⟩))
  have hrk : Module.finrank ℤ H + 1 = n := by
    have hcard := Module.finrank_eq_card_basis B
    have htop : Module.finrank ℤ (⊤ : Submodule ℤ (Fin n → ℤ)) = n := by
      rw [finrank_top, Module.finrank_fin_fun]
    rw [htop, Fintype.card_sum, Fintype.card_unit,
      ← Module.finrank_eq_card_chooseBasisIndex] at hcard
    exact hcard.symm
  refine ⟨hrk, ?_⟩
  -- Apply `det_gram_sumElim_eq_mul` to `B`.
  have hBval : (fun a ↦ weightedEmbed h (B a : Fin n → ℤ)) =
      Sum.elim (fun i ↦ weightedEmbed h (bH i : Fin n → ℤ)) (fun _ ↦ weightedEmbed h x₀) := by
    ext (i | ⟨⟩) j <;> simp [B]
  have hliB : LinearIndependent ℝ (Sum.elim (fun i ↦ weightedEmbed h (bH i : Fin n → ℤ))
      (fun _ : Unit ↦ weightedEmbed h x₀)) := by
    rw [← hBval]
    exact linearIndependent_weightedEmbed hh (B.linearIndependent.map' (⊤ : Submodule _ _).subtype
      (⊤ : Submodule _ _).ker_subtype)
  have hfac := det_gram_sumElim_eq_mul
    (fun i ↦ weightedEmbed h (bH i : Fin n → ℤ)) (fun _ : Unit ↦ weightedEmbed h x₀) hliB
  have htop_sq : (∏ j, h j) ^ 2 =
      (Matrix.gram ℝ (Sum.elim (fun i ↦ weightedEmbed h (bH i : Fin n → ℤ))
        (fun _ : Unit ↦ weightedEmbed h x₀))).det := by
    rw [← hBval, ← latCovolume_sq_eq_det_gram hh ⊤ B, latCovolume_top hh]
  have hH_sq : latCovolume h H ^ 2 =
      (Matrix.gram ℝ (fun i ↦ weightedEmbed h (bH i : Fin n → ℤ))).det :=
    latCovolume_sq_eq_det_gram hh H bH
  set W₁ := Submodule.span ℝ (Set.range fun i ↦ weightedEmbed h (bH i : Fin n → ℤ))
  set y_perp : EuclideanSpace ℝ (Fin n) :=
    weightedEmbed h x₀ - W₁.starProjection (weightedEmbed h x₀)
  have hdet1 : (Matrix.gram ℝ (fun _ : Unit ↦ y_perp)).det = ‖y_perp‖ ^ 2 := by
    rw [Matrix.det_unique]
    simp [Matrix.gram_apply]
  dsimp only at hfac
  rw [← htop_sq, ← hH_sq] at hfac
  change (∏ j, h j) ^ 2 = latCovolume h H ^ 2 * (Matrix.gram ℝ (fun _ : Unit ↦ y_perp)).det at hfac
  rw [hdet1] at hfac
  -- Bound `‖y_perp‖` from below via `u = (w_j / h_j)` orthogonal to `W₁`.
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ (w j : ℝ) / h j
  have hu_orth : u ∈ W₁ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_left, h1, h2, add_zero])
      (fun c _ _ h1 ↦ by rw [inner_smul_left, h1, mul_zero]) hz
    rcases hy with ⟨i, rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, weightedEmbed_apply, u]
    have hsimp : ∑ j : Fin n, ((w j : ℝ) / h j) * (h j * ((bH i : Fin n → ℤ) j : ℝ)) =
        ∑ j : Fin n, ((bH i : Fin n → ℤ) j : ℝ) * (w j : ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hhj := (hh j).ne'
      field_simp [hhj]
    rw [hsimp]
    have h0 : φ (bH i : Fin n → ℤ) = 0 := (bH i).property
    have h0R : (∑ j : Fin n, ((bH i : Fin n → ℤ) j : ℝ) * (w j : ℝ)) = 0 := by
      exact_mod_cast h0
    exact h0R
  have hinner : ⟪u, y_perp⟫_ℝ = (g₀ : ℝ) := by
    rw [inner_sub_right]
    have hproj0 :
        ⟪u, (W₁.starProjection (weightedEmbed h x₀) : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem W₁ _)
        hu_orth
    rw [hproj0, sub_zero, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, weightedEmbed_apply, u]
    have hsimp : ∑ j : Fin n, (h j * (x₀ j : ℝ)) * ((w j : ℝ) / h j) =
        ∑ j : Fin n, (x₀ j : ℝ) * (w j : ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hhj := (hh j).ne'
      field_simp [hhj]
    rw [hsimp]
    exact_mod_cast hx₀
  have hcs : (g₀ : ℝ) ≤ ‖u‖ * ‖y_perp‖ := by
    have h1 : (g₀ : ℝ) = |⟪u, y_perp⟫_ℝ| := by
      rw [hinner, abs_of_pos (by exact_mod_cast hg₀_pos)]
    rw [h1]
    exact abs_real_inner_le_norm u y_perp
  have hg1 : (1 : ℝ) ≤ (g₀ : ℝ) := by exact_mod_cast hg₀_pos
  have hu_norm : ‖u‖ = Real.sqrt (∑ j, ((w j : ℝ) / h j) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [u, div_pow, sq_abs]
  have hy_ge : 1 ≤ ‖u‖ * ‖y_perp‖ := hg1.trans hcs
  have hsq_le : latCovolume h H ^ 2 ≤ (‖u‖ * ∏ j, h j) ^ 2 := by
    have h1 : latCovolume h H ^ 2 * 1 ≤ latCovolume h H ^ 2 * (‖u‖ * ‖y_perp‖) ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      nlinarith
    have h2 : latCovolume h H ^ 2 * (‖u‖ * ‖y_perp‖) ^ 2 =
        ‖u‖ ^ 2 * (latCovolume h H ^ 2 * ‖y_perp‖ ^ 2) := by ring
    rw [mul_one, h2, ← hfac, ← mul_pow] at h1
    exact h1
  have hpos1 : 0 ≤ latCovolume h H := (latCovolume_pos hh H).le
  have hpos2 : 0 ≤ ‖u‖ * ∏ j, h j :=
    mul_nonneg (norm_nonneg u) (Finset.prod_nonneg fun j _ ↦ (hh j).le)
  rw [← hu_norm]
  nlinarith

end WeightedLattice

end NumberField.YuPadic
