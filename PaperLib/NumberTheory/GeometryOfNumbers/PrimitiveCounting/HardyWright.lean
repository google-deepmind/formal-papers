module

public import PaperLib.NumberTheory.GeometryOfNumbers.PrimitiveCounting.GaussDirichlet
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.Algebra.Module.Primitive.Matrix
public import TauCeti.Algebra.Module.Primitive.Rational
public import TauCeti.Algebra.Module.Primitive.SingleRelation
public import TauCeti.Algebra.Module.Primitive.Submodule
public import TauCeti.Algebra.Module.Primitive.TensorProduct

import PaperLib.RingTheory.Frobenius.HilbertKunz.LatticeCount
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Hardy--Wright Primitive Lattice-Point Asymptotics via Möbius Inversion

This module defines the set `ZLattice.primitiveSet L` of primitive vectors of a `ℤ`-submodule,
proves unique radial factorization into a positive integer multiple of a primitive vector,
establishes finite-sum and `tsum` Möbius inversion identities via the discrete systole, proves
Hardy--Wright's `ζ(d)⁻¹` asymptotic density for primitive lattice vectors when `d ≥ 2`, and
gives concrete `d = 2, 4` witnesses and hypothesis-sharpness counterexamples.

## Main declarations

- **Möbius Dirichlet series (`ArithmeticFunction`)**:
  `ArithmeticFunction.hasSum_moebius_div_pow_natCast`,
  `ArithmeticFunction.tsum_moebius_div_pow_natCast`.
- **Primitive lattice vectors & inversion (`ZLattice`)**: `ZLattice.primitiveSet`,
  `ZLattice.mem_primitiveSet_iff_forall_nsmul`, `ZLattice.mem_primitiveSet_iff_gcd_eq_one`,
  `ZLattice.existsUnique_nsmul_mem_primitiveSet`, `ZLattice.exists_pos_forall_mem_ne_zero_le_norm`,
  `ZLattice.ncard_diff_zero_inter_smul_eq_sum_primitiveSet`,
  `ZLattice.ncard_primitiveSet_inter_smul_eq_sum_moebius`,
  `ZLattice.ncard_primitiveSet_inter_smul_eq_tsum_moebius`.
- **Hardy--Wright primitive asymptotics (`ZLattice`)**:
  `ZLattice.tendsto_ncard_primitiveSet_inter_smul_div_pow`,
  `ZLattice.tendsto_ncard_primitiveSet_inter_smul_div_pow_two`,
  `ZLattice.tendsto_ncard_primitiveSet_inter_smul_div_pow_four`.
- **Witnesses & sharpness**: `ZLattice.stdCoordLattice`, `ZLattice.covolume_stdCoordLattice`,
  `ZLattice.tendsto_ncard_primitiveSet_stdCoordLattice_two`,
  `ZLattice.tendsto_ncard_primitiveSet_stdCoordLattice_four`,
  `ZLattice.not_tendsto_ncard_primitiveSet_rationalSliceUnitSquare`,
  `ZLattice.finite_primitiveSet_stdCoordLattice_one`,
  `ZLattice.not_tendsto_ncard_diff_zero_stdCoordLattice_zero`.

## References

* Jayadev S. Athreya, David Aulicino, Harry Richman, *Counting Tripods on the Torus*,
  arXiv:2111.01891 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace ArithmeticFunction

open scoped LSeries.notation Moebius

/-- For every integer `d ≥ 2`, the Dirichlet series `∑' k : ℕ, μ k / (k : ℝ) ^ d` converges
summably to `(riemannZeta (d : ℂ)).re⁻¹`. -/
theorem hasSum_moebius_div_pow_natCast {d : ℕ} (hd : 2 ≤ d) :
    HasSum (fun k : ℕ ↦ (moebius k : ℝ) / (k : ℝ) ^ d) (riemannZeta (d : ℂ)).re⁻¹ := by
  have hd_real : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hd_re : 1 < ((d : ℂ)).re := by simpa using hd_real
  have hLval : LSeries ↗μ (d : ℂ) = (riemannZeta (d : ℂ))⁻¹ :=
    eq_inv_of_mul_eq_one_right <|
      (LSeries_zeta_eq_riemannZeta hd_re).symm ▸ LSeries_zeta_mul_Lseries_moebius hd_re
  have hre_hasSum := Complex.reCLM.hasSum (LSeriesSummable_moebius_iff.mpr hd_re).LSeriesHasSum
  rw [hLval] at hre_hasSum
  have him : (riemannZeta (d : ℂ)).im = 0 := by
    simpa using riemannZeta_im_eq_zero_of_one_lt hd_real
  have hpos : 0 < (riemannZeta (d : ℂ)).re := by
    simpa using riemannZeta_re_pos_of_one_lt hd_real
  have hinv_re : ((riemannZeta (d : ℂ))⁻¹).re = (riemannZeta (d : ℂ)).re⁻¹ := by
    rw [Complex.inv_re, Complex.normSq_apply, him, mul_zero, add_zero,
      div_mul_cancel_left₀ hpos.ne']
  have hfun : (fun k : ℕ ↦ (LSeries.term ↗μ (d : ℂ) k).re) =
      fun k : ℕ ↦ (moebius k : ℝ) / (k : ℝ) ^ d := by
    funext k; rcases eq_or_ne k 0 with rfl | hk
    · simp [LSeries.term]
    · simp only [LSeries.term_of_ne_zero hk, Complex.cpow_natCast]
      rw [show ((moebius k : ℤ) : ℂ) / (k : ℂ) ^ d =
        (((moebius k : ℝ) / (k : ℝ) ^ d : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  simpa only [Complex.reCLM_apply, hfun, hinv_re] using hre_hasSum

/-- Closed-form `tsum` evaluation `∑' k : ℕ, μ k / (k : ℝ) ^ d = (riemannZeta d).re⁻¹` (`d ≥ 2`). -/
theorem tsum_moebius_div_pow_natCast {d : ℕ} (hd : 2 ≤ d) :
    (∑' k : ℕ, (moebius k : ℝ) / (k : ℝ) ^ d) = (riemannZeta (d : ℂ)).re⁻¹ :=
  (hasSum_moebius_div_pow_natCast hd).tsum_eq

end ArithmeticFunction

namespace ZLattice

open Filter MeasureTheory
open scoped Pointwise Topology

section PrimitiveSet

variable {E : Type*} [AddCommGroup E]

/-- The set of primitive vectors of a `ℤ`-submodule `L : Submodule ℤ E`: elements `v ∈ L` that are
primitive in `L` in the sense of `TauCeti.IsPrimitive`. -/
def primitiveSet (L : Submodule ℤ E) : Set E :=
  {v : E | ∃ h : v ∈ L, TauCeti.IsPrimitive (⟨v, h⟩ : L)}

/-- Definitional formula for `ZLattice.primitiveSet`. -/
lemma primitiveSet_def (L : Submodule ℤ E) :
    primitiveSet L = {v : E | ∃ h : v ∈ L, TauCeti.IsPrimitive (⟨v, h⟩ : L)} := rfl

/-- Membership characterization for `ZLattice.primitiveSet`. -/
lemma mem_primitiveSet_iff {L : Submodule ℤ E} {v : E} :
    v ∈ primitiveSet L ↔ ∃ h : v ∈ L, TauCeti.IsPrimitive (⟨v, h⟩ : L) := Iff.rfl

/-- Every primitive vector of `L` belongs to `L`. -/
theorem primitiveSet_subset (L : Submodule ℤ E) :
    primitiveSet L ⊆ (L : Set E) := fun _ ⟨h, _⟩ ↦ h

/-- Every primitive vector of `L` is nonzero and belongs to `L`. -/
theorem primitiveSet_subset_diff_zero (L : Submodule ℤ E) :
    primitiveSet L ⊆ (L : Set E) \ {0} := fun _ ⟨hv, hp⟩ ↦
  ⟨hv, fun h0 ↦ by subst h0; exact TauCeti.not_isPrimitive_zero hp⟩

/-- The zero vector never belongs to `ZLattice.primitiveSet L`. -/
@[simp]
lemma zero_notMem_primitiveSet (L : Submodule ℤ E) :
    (0 : E) ∉ primitiveSet L := fun h ↦ (primitiveSet_subset_diff_zero L h).2 rfl

/-- Negation preserves membership in `ZLattice.primitiveSet L`. -/
@[simp]
lemma neg_mem_primitiveSet_iff {L : Submodule ℤ E} {v : E} :
    -v ∈ primitiveSet L ↔ v ∈ primitiveSet L := by
  refine ⟨fun ⟨hv, hprim⟩ ↦ ?_, fun ⟨hv, hprim⟩ ↦ ⟨L.neg_mem hv, hprim.neg⟩⟩
  have hv' : v ∈ L := by simpa using L.neg_mem hv
  exact ⟨hv', (Subtype.ext (neg_neg v) : (-⟨-v, hv⟩ : L) = ⟨v, hv'⟩) ▸ hprim.neg⟩

/-- `ZLattice.primitiveSet` commutes with `ℤ`-linear equivalences. -/
theorem primitiveSet_map_linearEquiv {F : Type*} [AddCommGroup F]
    (L : Submodule ℤ E) (φ : E ≃ₗ[ℤ] F) :
    primitiveSet (L.map (φ : E →ₗ[ℤ] F)) = φ '' primitiveSet L := by
  let eL : L ≃ₗ[ℤ] L.map (φ : E →ₗ[ℤ] F) := Submodule.equivMapOfInjective _ φ.injective L
  ext w; constructor
  · rintro ⟨⟨x, hxL, rfl⟩, hprim⟩; exact ⟨x, ⟨hxL, (LinearEquiv.isPrimitive_iff eL).mp hprim⟩, rfl⟩
  · rintro ⟨x, ⟨hxL, hprim⟩, rfl⟩; exact ⟨⟨x, hxL, rfl⟩, (LinearEquiv.isPrimitive_iff eL).mpr hprim⟩

/-- `ZLattice.primitiveSet` commutes with nonzero real scalar dilation. -/
theorem primitiveSet_smul [Module ℝ E] (L : Submodule ℤ E) {c : ℝ} (hc : c ≠ 0) :
    primitiveSet (L.map (((c • LinearMap.id : E →ₗ[ℝ] E)).restrictScalars ℤ)) =
      c • primitiveSet L := by
  let φ : E ≃ₗ[ℤ] E :=
    { toFun := fun x ↦ c • x, invFun := fun x ↦ c⁻¹ • x,
      left_inv := fun x ↦ by simp [hc], right_inv := fun x ↦ by simp [hc],
      map_add' := fun x y ↦ smul_add c x y,
      map_smul' := fun n x ↦ by
        simp only [RingHom.id_apply, ← Int.cast_smul_eq_zsmul ℝ, smul_comm c (n : ℝ) x] }
  have hmap : L.map (((c • LinearMap.id : E →ₗ[ℝ] E)).restrictScalars ℤ) =
      L.map (φ : E →ₗ[ℤ] E) := by ext x; simp [φ]
  rw [hmap, primitiveSet_map_linearEquiv]; ext x; simp [Set.mem_smul_set, φ]

/-- In a free `ℤ`-module `L`, `v ∈ primitiveSet L` holds iff `v ∈ L \ {0}` and `v` is not a
nontrivial natural multiple of any element of `L`. -/
theorem mem_primitiveSet_iff_forall_nsmul {L : Submodule ℤ E} [Module.Free ℤ L] {v : E} :
    v ∈ primitiveSet L ↔ v ∈ L ∧ v ≠ 0 ∧ ∀ (k : ℕ) (w : E), w ∈ L → v = k • w → k = 1 := by
  constructor
  · rintro ⟨hv, hprim⟩
    exact ⟨hv, fun h ↦ hprim.ne_zero (Subtype.ext h),
      fun k w hw hvw ↦ hprim.eq_one_of_eq_nsmul (Subtype.ext hvw : (⟨v, hv⟩ : L) = k • ⟨w, hw⟩)⟩
  · rintro ⟨hv, hv0, hmax⟩
    obtain ⟨d, w, hd, hprim, hdw⟩ := TauCeti.exists_eq_zsmul_isPrimitive
      (fun h ↦ hv0 (congrArg Subtype.val h) : (⟨v, hv⟩ : L) ≠ 0)
    lift d to ℕ using hd.le; rw [natCast_zsmul] at hdw
    have hk : d = 1 := hmax d w.val w.property (congrArg Subtype.val hdw)
    subst hk; rw [one_nsmul] at hdw; exact ⟨hv, hdw ▸ hprim⟩

/-- Coordinate-GCD characterization: given a finite `ℤ`-basis `b : Basis ι ℤ L`,
`v ∈ primitiveSet L` iff `v ∈ L` and the GCD of its coordinates in `b` is `1`. -/
theorem mem_primitiveSet_iff_gcd_eq_one {L : Submodule ℤ E} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℤ L) {v : E} :
    v ∈ primitiveSet L ↔
      ∃ h : v ∈ L, Finset.univ.gcd (fun i : ι ↦ b.repr ⟨v, h⟩ i) = (1 : ℤ) := by
  constructor
  · rintro ⟨hv, hprim⟩
    obtain ⟨f, hf⟩ := TauCeti.isPrimitive_def.mp hprim
    refine ⟨hv, Int.eq_one_of_dvd_one Finset.Int.finsetGcd_nonneg ?_⟩
    have h1 : ∑ i : ι, b.repr ⟨v, hv⟩ i * f (b i) = 1 := by
      have hfsum := congrArg f (b.sum_repr ⟨v, hv⟩)
      rw [map_sum] at hfsum; simp_rw [LinearMap.map_smul, smul_eq_mul] at hfsum
      exact hfsum.trans hf
    exact h1 ▸ Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (Finset.gcd_dvd (Finset.mem_univ i)) _
  · rintro ⟨hv, hgcd⟩
    refine ⟨hv, TauCeti.isPrimitive_def.mpr ?_⟩
    obtain ⟨a, ha⟩ := Finset.gcd_eq_sum_mul Finset.univ (fun i : ι ↦ b.repr ⟨v, hv⟩ i)
    rw [hgcd] at ha
    exact ⟨∑ i : ι, a i • b.coord i, by simpa [smul_eq_mul, mul_comm] using ha.symm⟩

/-- **Unique radial primitive factorization**: in a free `ℤ`-submodule `L` of a real vector space,
every `v ∈ (L : Set E) \ {0}` factors uniquely as `v = k • w` with `1 ≤ k` and
`w ∈ primitiveSet L`. -/
theorem existsUnique_nsmul_mem_primitiveSet [Module ℝ E] {L : Submodule ℤ E} [Module.Free ℤ L]
    {v : E} (hv : v ∈ (L : Set E) \ {0}) :
    ∃! p : ℕ × E, 1 ≤ p.1 ∧ p.2 ∈ primitiveSet L ∧ v = p.1 • p.2 := by
  obtain ⟨d, w, hd, hw_prim, hdw⟩ := TauCeti.exists_eq_zsmul_isPrimitive
    (fun h ↦ hv.2 (congrArg Subtype.val h) : (⟨v, hv.1⟩ : L) ≠ 0)
  lift d to ℕ using hd.le; rw [natCast_zsmul] at hdw
  refine ⟨⟨d, w.val⟩, ⟨by exact_mod_cast hd, ⟨w.property, hw_prim⟩, congrArg Subtype.val hdw⟩, ?_⟩
  rintro ⟨k, u⟩ ⟨hk1, ⟨huL, hu_prim⟩, hku⟩
  have hEq : d • w = k • ⟨u, huL⟩ := Subtype.ext ((congrArg Subtype.val hdw).symm.trans hku)
  obtain ⟨f₁, hf₁⟩ := TauCeti.isPrimitive_def.mp hw_prim
  obtain ⟨f₂, hf₂⟩ := TauCeti.isPrimitive_def.mp hu_prim
  have h1 : (d : ℤ) = (k : ℤ) * f₁ ⟨u, huL⟩ := by
    have hf := congrArg f₁ hEq
    rwa [map_nsmul, map_nsmul, hf₁, nsmul_eq_mul, mul_one, nsmul_eq_mul] at hf
  have h2 : (d : ℤ) * f₂ w = (k : ℤ) := by
    have hf := congrArg f₂ hEq
    rwa [map_nsmul, map_nsmul, hf₂, nsmul_eq_mul, nsmul_eq_mul, mul_one] at hf
  have hdk : d = k := Nat.dvd_antisymm
    (Int.natCast_dvd_natCast.mp ⟨f₂ w, h2.symm⟩) (Int.natCast_dvd_natCast.mp ⟨f₁ ⟨u, huL⟩, h1⟩)
  subst hdk
  have hsmul : (d : ℝ) • w.val = (d : ℝ) • u := by
    simpa [← Nat.cast_smul_eq_nsmul ℝ] using congrArg Subtype.val hEq
  exact Prod.ext rfl (smul_right_injective E (Nat.cast_ne_zero.mpr (by omega)) hsmul).symm

end PrimitiveSet

section MoebiusInversion

/-- Every discrete `ℤ`-submodule `L` of a normed additive group has a positive minimal nonzero
vector length (systole) `r₀ > 0`. -/
theorem exists_pos_forall_mem_ne_zero_le_norm
    {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E) [DiscreteTopology L] :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ v ∈ L, v ≠ 0 → r₀ ≤ ‖v‖ := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_singleton_iff.mp (isOpen_discrete ({0} : Set L))
  refine ⟨r₀, hr₀, fun v hvL hv0 ↦ ?_⟩; by_contra! hlt
  exact hv0 (congrArg Subtype.val
    (hball ⟨v, hvL⟩ (by simpa [Metric.mem_ball, dist_zero_right] using hlt)))

private lemma ncard_diff_zero_inter_smul_eq_zero_of_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : Submodule ℤ E) {P : Set E} {B₀ r₀ r : ℝ}
    (hPB : P ⊆ Metric.closedBall 0 B₀) (hsyst : ∀ v ∈ L, v ≠ 0 → r₀ ≤ ‖v‖) (hr0 : 0 ≤ r)
    (hr : r * B₀ < r₀) : (((L : Set E) \ {0}) ∩ r • P).ncard = 0 := by
  have hempty : ((L : Set E) \ {0}) ∩ r • P = ∅ := by
    ext v; simp only [Set.mem_inter_iff, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff,
      Set.mem_smul_set, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨hvL, hv0⟩ ⟨p, hp, rfl⟩
    have hpB : ‖p‖ ≤ B₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hPB hp
    have hnorm : ‖r • p‖ ≤ r * B₀ := by
      rw [norm_smul, Real.norm_of_nonneg hr0]; exact mul_le_mul_of_nonneg_left hpB hr0
    exact absurd ((hsyst (r • p) hvL hv0).trans hnorm) (not_le_of_gt hr)
  rw [hempty, Set.ncard_empty]

private lemma nsmul_mem_diff_zero_of_primitive {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : Submodule ℤ E} {k : ℕ} {w : E} (hk : 1 ≤ k) (hw : w ∈ primitiveSet L) :
    k • w ∈ (L : Set E) \ {0} := by
  refine ⟨L.nsmul_mem (primitiveSet_subset L hw) k, fun h0 ↦ ?_⟩
  have h0' : (k : ℝ) • w = 0 := by simpa [← Nat.cast_smul_eq_nsmul ℝ] using h0
  rcases smul_eq_zero.mp h0' with hk0 | hw0
  · exact (by exact_mod_cast hk : (0 : ℝ) < k).ne' hk0
  · exact (primitiveSet_subset_diff_zero L hw).2 hw0

/-- **Radial partition identity**: for any discrete `ℤ`-submodule `L` of a finite-dimensional real
normed space with systole `r₀ > 0` and `P ⊆ Metric.closedBall 0 B₀`, for `R ≥ 0` and
`⌊R * B₀ / r₀⌋₊ ≤ M`,
`(((L : Set E) \ {0}) ∩ R • P).ncard = ∑ k ∈ Finset.Icc 1 M, (primitiveSet L ∩ (R / k) • P).ncard`.
-/
theorem ncard_diff_zero_inter_smul_eq_sum_primitiveSet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] {P : Set E} (hB : Bornology.IsBounded P)
    {B₀ r₀ R : ℝ} (hr₀ : 0 < r₀) (hPB : P ⊆ Metric.closedBall 0 B₀)
    (hsyst : ∀ v ∈ L, v ≠ 0 → r₀ ≤ ‖v‖) (hR : 0 ≤ R) {M : ℕ} (hM : ⌊R * B₀ / r₀⌋₊ ≤ M) :
    (((L : Set E) \ {0}) ∩ R • P).ncard =
      ∑ k ∈ Finset.Icc 1 M, (primitiveSet L ∩ (R / (k : ℝ)) • P).ncard := by
  classical
  have hall_fin : (((L : Set E) \ {0}) ∩ R • P).Finite :=
    (finite_inter_smul_of_isBounded L hB R).subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
  have hprim_fin : ∀ k : ℕ, (primitiveSet L ∩ (R / (k : ℝ)) • P).Finite := fun k ↦
    (finite_inter_smul_of_isBounded L hB (R / (k : ℝ))).subset
      (Set.inter_subset_inter_left _ (primitiveSet_subset L))
  simp_rw [fun k ↦ Set.ncard_eq_toFinset_card _ (hprim_fin k)]
  rw [Set.ncard_eq_toFinset_card _ hall_fin, ← Finset.card_sigma]; symm
  refine Finset.card_bij (fun p _ ↦ p.1 • p.2) ?_ ?_ ?_
  · rintro ⟨k, w⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Set.Finite.mem_toFinset, Set.mem_inter_iff]
      at hp ⊢
    obtain ⟨⟨hk1, _⟩, hw_prim, p, hpP, hpw⟩ := hp
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    refine ⟨nsmul_mem_diff_zero_of_primitive hk1 hw_prim, ⟨p, hpP, ?_⟩⟩
    dsimp only at hpw
    calc R • p = (k : ℝ) • ((R / (k : ℝ)) • p) := by rw [smul_smul, mul_div_cancel₀ _ hk_pos.ne']
      _ = k • w := by rw [hpw, Nat.cast_smul_eq_nsmul ℝ]
  · rintro ⟨k₁, w₁⟩ hp₁ ⟨k₂, w₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Set.Finite.mem_toFinset, Set.mem_inter_iff]
      at hp₁ hp₂
    have huniq := (existsUnique_nsmul_mem_primitiveSet
      (nsmul_mem_diff_zero_of_primitive hp₁.1.1 hp₁.2.1)).unique (y₁ := (k₁, w₁)) (y₂ := (k₂, w₂))
      ⟨hp₁.1.1, hp₁.2.1, rfl⟩ ⟨hp₂.1.1, hp₂.2.1, heq⟩
    rcases Prod.mk.inj huniq with ⟨rfl, rfl⟩; rfl
  · intro v hv
    simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff] at hv
    obtain ⟨hvL0, p, hpP, rfl⟩ := hv
    obtain ⟨⟨k, w⟩, ⟨hk1, hw_prim, hvw⟩, _⟩ := existsUnique_nsmul_mem_primitiveSet hvL0
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hw_smul : w ∈ (R / (k : ℝ)) • P := by
      refine ⟨p, hpP, ?_⟩
      have h1 : (k : ℝ) • w = R • p := by simpa [Nat.cast_smul_eq_nsmul ℝ] using hvw.symm
      simpa [smul_smul, hk_pos.ne', div_eq_inv_mul, mul_comm R (k : ℝ)⁻¹] using
        (congrArg (fun x ↦ (k : ℝ)⁻¹ • x) h1).symm
    have hpB : ‖p‖ ≤ B₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hPB hpP
    have hnorm_kw : (k : ℝ) * ‖w‖ ≤ R * B₀ := by
      calc (k : ℝ) * ‖w‖ = ‖k • w‖ := by
            rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg hk_pos.le]
        _ = ‖R • p‖ := by rw [← hvw]
        _ ≤ R * B₀ := by
            rw [norm_smul, Real.norm_of_nonneg hR]; exact mul_le_mul_of_nonneg_left hpB hR
    have hk_le_floor : k ≤ ⌊R * B₀ / r₀⌋₊ := Nat.le_floor <| by
      rw [le_div_iff₀ hr₀]
      exact (mul_le_mul_of_nonneg_left (hsyst w (primitiveSet_subset L hw_prim)
        (primitiveSet_subset_diff_zero L hw_prim).2) hk_pos.le).trans hnorm_kw
    refine ⟨⟨k, w⟩, ?_, hvw.symm⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, Set.Finite.mem_toFinset, Set.mem_inter_iff]
    exact ⟨⟨hk1, hk_le_floor.trans hM⟩, hw_prim, hw_smul⟩

private lemma moebius_sum_divisors_eq_ite (m : ℕ) :
    (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)) = if m = 1 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  have h1 : ((ArithmeticFunction.moebius * ArithmeticFunction.zeta : ArithmeticFunction ℤ) m : ℝ) =
      ((1 : ArithmeticFunction ℤ) m : ℝ) := by rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rw [ArithmeticFunction.coe_mul_zeta_apply, Int.cast_sum] at h1
  rw [h1, ArithmeticFunction.one_apply]; split_ifs <;> simp

private lemma sum_moebius_mul_sum_Icc {N : ℕ} (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℝ) *
        ∑ j ∈ Finset.Icc 1 (N / k), g (k * j) =
      if 1 ≤ N then g 1 else 0 := by
  split_ifs with hN1
  · have hpair :
        ∑ m ∈ Finset.Icc 1 N, (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)) * g m =
          ∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℝ) *
            ∑ j ∈ Finset.Icc 1 (N / k), g (k * j) := by
      calc ∑ m ∈ Finset.Icc 1 N, (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)) * g m
          = ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * g m :=
              Finset.sum_congr rfl fun m _ ↦ Finset.sum_mul _ _ _
        _ = ∑ p ∈ (Finset.Icc 1 N).sigma (fun m ↦ m.divisors),
              (ArithmeticFunction.moebius p.2 : ℝ) * g p.1 := by rw [Finset.sum_sigma]
        _ = ∑ q ∈ (Finset.Icc 1 N).sigma (fun k ↦ Finset.Icc 1 (N / k)),
              (ArithmeticFunction.moebius q.1 : ℝ) * g (q.1 * q.2) := by
              refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
              · rintro ⟨m, d⟩ hp
                simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
                obtain ⟨⟨_, hmN⟩, ⟨hd_dvd, hm0⟩⟩ := hp
                have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h ↦ hm0 (by simpa [h] using hd_dvd)
                have hd_le_m : d ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd_dvd
                exact ⟨⟨by omega, hd_le_m.trans hmN⟩,
                  ⟨Nat.div_pos hd_le_m hd_pos, Nat.div_le_div_right hmN⟩⟩
              · rintro ⟨m₁, d₁⟩ hp₁ ⟨m₂, d₂⟩ hp₂ heq
                simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
                obtain ⟨rfl, hdiv_eq⟩ := Sigma.mk.inj_iff.mp heq
                have hdiv : d₁ * (m₁ / d₁) = d₁ * (m₂ / d₁) := by rw [eq_of_heq hdiv_eq]
                rw [Nat.mul_div_cancel' hp₁.2.1, Nat.mul_div_cancel' hp₂.2.1] at hdiv
                exact Sigma.ext hdiv HEq.rfl
              · rintro ⟨k, j⟩ hq
                simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq ⊢
                obtain ⟨⟨hk1, _⟩, ⟨hj1, hjNk⟩⟩ := hq
                refine ⟨⟨k * j, k⟩, ⟨⟨by nlinarith, (Nat.mul_le_mul_left k hjNk).trans
                  (Nat.mul_div_le N k)⟩, ⟨⟨j, rfl⟩, by positivity⟩⟩, ?_⟩
                simp [Nat.mul_div_right _ hk1]
              · rintro ⟨m, d⟩ hp; simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
                rw [Nat.mul_div_cancel' hp.2.1]
        _ = ∑ k ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (N / k),
              (ArithmeticFunction.moebius k : ℝ) * g (k * j) := Finset.sum_sigma _ _ _
        _ = ∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℝ) *
              ∑ j ∈ Finset.Icc 1 (N / k), g (k * j) :=
              Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    rw [← hpair]
    have hcongr : ∀ m ∈ Finset.Icc 1 N,
        (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)) * g m = if m = 1 then g 1 else 0 :=
      fun m _ ↦ by rw [moebius_sum_divisors_eq_ite m]; split_ifs with hm <;> simp [hm]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' (Finset.Icc 1 N) 1]
    simp [Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩]
  · have hN0 : N = 0 := by omega
    subst hN0; simp

/-- **Finite-sum Möbius inversion for primitive lattice-point counts**: given a discrete
`ℤ`-submodule `L` with systole `r₀ > 0`, `P ⊆ Metric.closedBall 0 B₀` (`0 ≤ B₀`), and `0 ≤ R`,
the count `((primitiveSet L ∩ R • P).ncard : ℝ)` equals
`∑ k ∈ Finset.Icc 1 ⌊R * B₀ / r₀⌋₊, μ k * (((L \ {0}) ∩ (R / k) • P).ncard : ℝ)`. -/
theorem ncard_primitiveSet_inter_smul_eq_sum_moebius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L]
    {P : Set E} (hB : Bornology.IsBounded P) {B₀ r₀ R : ℝ} (hB₀ : 0 ≤ B₀) (hr₀ : 0 < r₀)
    (hPB : P ⊆ Metric.closedBall 0 B₀) (hsyst : ∀ v ∈ L, v ≠ 0 → r₀ ≤ ‖v‖) (hR : 0 ≤ R) :
    ((primitiveSet L ∩ R • P).ncard : ℝ) =
      ∑ k ∈ Finset.Icc 1 ⌊R * B₀ / r₀⌋₊, (ArithmeticFunction.moebius k : ℝ) *
        ((((L : Set E) \ {0}) ∩ (R / (k : ℝ)) • P).ncard : ℝ) := by
  let N : ℕ := ⌊R * B₀ / r₀⌋₊
  let g : ℕ → ℝ := fun m ↦ ((primitiveSet L ∩ (R / (m : ℝ)) • P).ncard : ℝ)
  have hrad : ∀ k ∈ Finset.Icc 1 N,
      ((((L : Set E) \ {0}) ∩ (R / (k : ℝ)) • P).ncard : ℝ) =
        ∑ j ∈ Finset.Icc 1 (N / k), g (k * j) := by
    intro k hk; have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hk_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    have hfloor_le : ⌊(R / (k : ℝ)) * B₀ / r₀⌋₊ ≤ N / k := by
      rw [Nat.le_div_iff_mul_le hk_pos]; refine Nat.le_floor ?_; rw [le_div_iff₀ hr₀, Nat.cast_mul]
      have hle := (le_div_iff₀ hr₀).mp <|
        Nat.floor_le (div_nonneg (mul_nonneg (div_nonneg hR hk_real.le) hB₀) hr₀.le)
      calc ((⌊(R / (k : ℝ)) * B₀ / r₀⌋₊ : ℝ) * (k : ℝ)) * r₀
          = ((⌊(R / (k : ℝ)) * B₀ / r₀⌋₊ : ℝ) * r₀) * (k : ℝ) := by ring
        _ ≤ ((R / (k : ℝ)) * B₀) * (k : ℝ) := mul_le_mul_of_nonneg_right hle hk_real.le
        _ = R * B₀ := by field_simp [hk_real.ne']
    rw [ncard_diff_zero_inter_smul_eq_sum_primitiveSet L hB hr₀ hPB hsyst
      (div_nonneg hR hk_real.le) hfloor_le, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [g, Nat.cast_mul, div_div]
  have hrhs : ∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℝ) *
      ((((L : Set E) \ {0}) ∩ (R / (k : ℝ)) • P).ncard : ℝ) = if 1 ≤ N then g 1 else 0 :=
    (Finset.sum_congr rfl fun k hk ↦ by rw [hrad k hk]).trans (sum_moebius_mul_sum_Icc g)
  rw [hrhs]; split_ifs with hN1
  · simp [g]
  · have hlt : R * B₀ < r₀ := (div_lt_one hr₀).mp (Nat.floor_eq_zero.mp (by omega))
    have hzero : (primitiveSet L ∩ R • P).ncard = 0 := Nat.eq_zero_of_le_zero <|
      (Set.ncard_le_ncard (Set.inter_subset_inter_left _ (primitiveSet_subset_diff_zero L))
        ((finite_inter_smul_of_isBounded L hB R).subset
          (Set.inter_subset_inter_left _ Set.sdiff_subset))).trans_eq
        (ncard_diff_zero_inter_smul_eq_zero_of_lt L hPB hsyst hR hlt)
    rw [hzero, Nat.cast_zero]

/-- **Canonical `tsum` Möbius inversion identity**: for any discrete `ℤ`-submodule `L` of a
finite-dimensional real normed space, bounded `P : Set E`, and `R ≥ 0`,
`((primitiveSet L ∩ R • P).ncard : ℝ) = ∑' k, μ k * ((((L \ {0}) ∩ (R / k) • P).ncard : ℝ))`. -/
theorem ncard_primitiveSet_inter_smul_eq_tsum_moebius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L]
    {P : Set E} (hB : Bornology.IsBounded P) {R : ℝ} (hR : 0 ≤ R) :
    ((primitiveSet L ∩ R • P).ncard : ℝ) =
      ∑' k : ℕ, (ArithmeticFunction.moebius k : ℝ) *
        ((((L : Set E) \ {0}) ∩ (R / (k : ℝ)) • P).ncard : ℝ) := by
  obtain ⟨r₀, hr₀, hsyst⟩ := exists_pos_forall_mem_ne_zero_le_norm L
  obtain ⟨M₀, hM₀⟩ := hB.subset_closedBall (0 : E)
  let B₀ : ℝ := max M₀ 1
  have hB₀ : 0 ≤ B₀ := (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_right M₀ 1)
  have hPB : P ⊆ Metric.closedBall 0 B₀ :=
    hM₀.trans (Metric.closedBall_subset_closedBall (le_max_left M₀ 1))
  rw [ncard_primitiveSet_inter_smul_eq_sum_moebius L hB hB₀ hr₀ hPB hsyst hR]
  symm; refine tsum_eq_sum fun k hk_not_mem ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hk_gt : ⌊R * B₀ / r₀⌋₊ < k := by
      by_contra! hle; exact hk_not_mem (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hk0, hle⟩)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have hlt : (R / (k : ℝ)) * B₀ < r₀ := by
      have h2 : R * B₀ < (k : ℝ) * r₀ := (div_lt_iff₀ hr₀).mp (Nat.lt_of_floor_lt hk_gt)
      calc (R / (k : ℝ)) * B₀ = (R * B₀) / (k : ℝ) := by ring
        _ < ((k : ℝ) * r₀) / (k : ℝ) := div_lt_div_of_pos_right h2 hk_pos
        _ = r₀ := mul_div_cancel_left₀ r₀ hk_pos.ne'
    rw [ncard_diff_zero_inter_smul_eq_zero_of_lt L hPB hsyst (div_nonneg hR hk_pos.le) hlt]; simp

end MoebiusInversion

section PrimitiveAsymptotics

private lemma exists_uniform_pow_bound_diff_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {P : Set E} (hB : Bornology.IsBounded P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
      ((((L : Set E) \ {0}) ∩ r • P).ncard : ℝ) ≤ C * r ^ Module.finrank ℝ E := by
  let d := Module.finrank ℝ E
  obtain ⟨r₀, hr₀, hsyst⟩ := exists_pos_forall_mem_ne_zero_le_norm L
  obtain ⟨M₀, hM₀⟩ := hB.subset_closedBall (0 : E)
  let B₀ : ℝ := max M₀ 1
  have hB₀ : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hPB : P ⊆ Metric.closedBall 0 B₀ :=
    hM₀.trans (Metric.closedBall_subset_closedBall (le_max_left M₀ 1))
  obtain ⟨C₀, hbig⟩ := (ZLattice.ncard_closedBall_inter_isBigO L).bound
  rw [Filter.eventually_atTop] at hbig; obtain ⟨t₀, ht₀⟩ := hbig
  let T : ℝ := max t₀ (max r₀ 1)
  let C₁ : ℝ := max (max C₀ 0) (((Metric.closedBall (0 : E) T ∩ (L : Set E)).ncard : ℝ) / r₀ ^ d)
  have hC₁_nonneg : 0 ≤ C₁ := le_trans (le_max_right C₀ 0) (le_max_left _ _)
  have hball_bound : ∀ s : ℝ, 0 ≤ s →
      ((((L : Set E) \ {0}) ∩ Metric.closedBall (0 : E) s).ncard : ℝ) ≤ C₁ * s ^ d := by
    intro s hs; rcases lt_or_ge s r₀ with hrs | hrs
    · have hempty : ((L : Set E) \ {0}) ∩ Metric.closedBall (0 : E) s = ∅ := by
        ext v; simp only [Set.mem_inter_iff, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff,
          Metric.mem_closedBall, dist_zero_right, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨hvL, hv0⟩ hle; exact absurd ((hsyst v hvL hv0).trans hle) (not_le_of_gt hrs)
      rw [hempty, Set.ncard_empty, Nat.cast_zero]; exact mul_nonneg hC₁_nonneg (pow_nonneg hs d)
    · rcases le_or_gt T s with hsT | hsT
      · have hpos_s : 0 < s := lt_of_lt_of_le hr₀ hrs
        have hle1 : ((Metric.closedBall (0 : E) s ∩ (L : Set E)).ncard : ℝ) ≤ C₀ * s ^ d := by
          have hb := ht₀ s ((le_max_left t₀ _).trans hsT)
          rwa [Real.norm_of_nonneg (Nat.cast_nonneg _),
            Real.norm_of_nonneg (pow_nonneg hpos_s.le _)] at hb
        have hsub1 : ((L : Set E) \ {0}) ∩ Metric.closedBall (0 : E) s ⊆
            Metric.closedBall (0 : E) s ∩ (L : Set E) := fun _ hx ↦ ⟨hx.2, hx.1.1⟩
        have hcast : ((((L : Set E) \ {0}) ∩ Metric.closedBall (0 : E) s).ncard : ℝ) ≤
            ((Metric.closedBall (0 : E) s ∩ (L : Set E)).ncard : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard hsub1 (finite_closedBall_inter_lattice L s)
        exact hcast.trans <| hle1.trans <|
          mul_le_mul_of_nonneg_right ((le_max_left C₀ 0).trans (le_max_left _ _)) (pow_nonneg hs d)
      · have hsub2 : ((L : Set E) \ {0}) ∩ Metric.closedBall (0 : E) s ⊆
            Metric.closedBall (0 : E) T ∩ (L : Set E) :=
          fun _ hx ↦ ⟨Metric.closedBall_subset_closedBall hsT.le hx.2, hx.1.1⟩
        have hcast : ((((L : Set E) \ {0}) ∩ Metric.closedBall (0 : E) s).ncard : ℝ) ≤
            ((Metric.closedBall (0 : E) T ∩ (L : Set E)).ncard : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard hsub2 (finite_closedBall_inter_lattice L T)
        have hrpow_pos : 0 < r₀ ^ d := pow_pos hr₀ d
        calc ((((L : Set E) \ {0}) ∩ Metric.closedBall (0 : E) s).ncard : ℝ)
            ≤ ((Metric.closedBall (0 : E) T ∩ (L : Set E)).ncard : ℝ) := hcast
          _ = (((Metric.closedBall (0 : E) T ∩ (L : Set E)).ncard : ℝ) / r₀ ^ d) * r₀ ^ d :=
              (div_mul_cancel₀ _ hrpow_pos.ne').symm
          _ ≤ (((Metric.closedBall (0 : E) T ∩ (L : Set E)).ncard : ℝ) / r₀ ^ d) * s ^ d :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀.le hrs d)
                (div_nonneg (Nat.cast_nonneg _) hrpow_pos.le)
          _ ≤ C₁ * s ^ d := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hs d)
  refine ⟨C₁ * B₀ ^ d, mul_nonneg hC₁_nonneg (pow_nonneg hB₀.le d), fun r hr ↦ ?_⟩
  have hsub : ((L : Set E) \ {0}) ∩ r • P ⊆
      ((L : Set E) \ {0}) ∩ Metric.closedBall (0 : E) (r * B₀) := by
    rintro v ⟨hv, p, hpP, rfl⟩; refine ⟨hv, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr]
    have hpB : ‖p‖ ≤ B₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hPB hpP
    exact mul_le_mul_of_nonneg_left hpB hr
  have hcast : ((((L : Set E) \ {0}) ∩ r • P).ncard : ℝ) ≤
      ((((L : Set E) \ {0}) ∩ Metric.closedBall (0 : E) (r * B₀)).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub
      ((finite_closedBall_inter_lattice L (r * B₀)).subset fun _ hx ↦ ⟨hx.2, hx.1.1⟩)
  exact hcast.trans <| (hball_bound (r * B₀) (mul_nonneg hr hB₀.le)).trans_eq <| by ring

/-- **Hardy--Wright primitive lattice-point counting asymptotics**: for any full `ℤ`-lattice
`L : Submodule ℤ E` in dimension `d = Module.finrank ℝ E ≥ 2`, Haar measure `μ`, and bounded
`P : Set E` with `μ (frontier P) = 0`, `((primitiveSet L ∩ R • P).ncard : ℝ) / R ^ d` converges to
`(riemannZeta (d : ℂ)).re⁻¹ * (μ.real P / ZLattice.covolume L μ)` as `R → +∞`. -/
theorem tendsto_ncard_primitiveSet_inter_smul_div_pow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hd : 2 ≤ Module.finrank ℝ E) (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {P : Set E} (hB : Bornology.IsBounded P) (hF : μ (frontier P) = 0) :
    Tendsto (fun R : ℝ ↦ ((primitiveSet L ∩ R • P).ncard : ℝ) / R ^ Module.finrank ℝ E)
      atTop
      (𝓝 ((riemannZeta (Module.finrank ℝ E : ℂ)).re⁻¹ *
        (μ.real P / ZLattice.covolume L μ))) := by
  let d := Module.finrank ℝ E
  have hd1 : 1 ≤ d := by omega
  have hd_ne : d ≠ 0 := by omega
  obtain ⟨C, hC_nonneg, hC_bound⟩ := exists_uniform_pow_bound_diff_zero L hB
  let f : ℝ → ℕ → ℝ := fun R k ↦ (ArithmeticFunction.moebius k : ℝ) *
    ((((L : Set E) \ {0}) ∩ (R / (k : ℝ)) • P).ncard : ℝ) / R ^ d
  let g : ℕ → ℝ := fun k ↦
    ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ d) * (μ.real P / ZLattice.covolume L μ)
  let bound : ℕ → ℝ := fun k ↦ C * ((1 : ℝ) / (k : ℝ) ^ d)
  have hsum_bound : Summable bound :=
    (Real.summable_one_div_nat_pow.mpr (by omega : 1 < d)).mul_left C
  have hlim_k : ∀ k : ℕ, Tendsto (fun R : ℝ ↦ f R k) atTop (𝓝 (g k)) := by
    intro k; rcases eq_or_ne k 0 with rfl | hk0
    · simp [f, g]
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have hdiv : Tendsto (fun R : ℝ ↦ R / (k : ℝ)) atTop atTop := tendsto_atTop.mpr fun B ↦
        eventually_atTop.mpr ⟨B * (k : ℝ), fun R hRB ↦ (le_div_iff₀ hk_pos).mpr hRB⟩
      have hall_k : Tendsto (fun R : ℝ ↦
            ((((L : Set E) \ {0}) ∩ (R / (k : ℝ)) • P).ncard : ℝ) / (R / (k : ℝ)) ^ d)
          atTop (𝓝 (μ.real P / ZLattice.covolume L μ)) :=
        (tendsto_ncard_diff_zero_inter_smul_div_pow L hd1 μ hB hF).comp hdiv
      refine (hall_k.const_mul ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ d)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      dsimp only [f]; rw [div_pow]; field_simp [pow_ne_zero d hk_pos.ne', pow_ne_zero d hR.ne']
  have hdom : ∀ᶠ R : ℝ in atTop, ∀ k : ℕ, ‖f R k‖ ≤ bound k := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [f, bound, hd_ne]
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have hmu_le : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have hncard_le : ((((L : Set E) \ {0}) ∩ (R / (k : ℝ)) • P).ncard : ℝ) ≤
          C * (R / (k : ℝ)) ^ d := hC_bound (R / (k : ℝ)) (div_nonneg hR.le hk_pos.le)
      have hcard_nn : 0 ≤ ((((L : Set E) \ {0}) ∩ (R / (k : ℝ)) • P).ncard : ℝ) :=
        Nat.cast_nonneg _
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hcard_nn, abs_of_pos (pow_pos hR d)]
      calc |(ArithmeticFunction.moebius k : ℝ)| *
            ((((L : Set E) \ {0}) ∩ (R / (k : ℝ)) • P).ncard : ℝ) / R ^ d
          ≤ 1 * (C * (R / (k : ℝ)) ^ d) / R ^ d := by gcongr
        _ = bound k := by
            dsimp only [bound]; rw [div_pow]
            field_simp [pow_ne_zero d hk_pos.ne', pow_ne_zero d hR.ne']
  have htsum_lim := tendsto_tsum_of_dominated_convergence hsum_bound hlim_k hdom
  have hsum_g :
      (∑' k : ℕ, g k) = (riemannZeta (d : ℂ)).re⁻¹ * (μ.real P / ZLattice.covolume L μ) := by
    dsimp only [g]; rw [tsum_mul_right, ArithmeticFunction.tsum_moebius_div_pow_natCast hd]
  rw [hsum_g] at htsum_lim
  refine htsum_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  dsimp only [f]; rw [ncard_primitiveSet_inter_smul_eq_tsum_moebius L hB hR.le, tsum_div_const]

/-- Two-dimensional specialization (`Module.finrank ℝ E = 2`): density is `6 / Real.pi ^ 2`. -/
theorem tendsto_ncard_primitiveSet_inter_smul_div_pow_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hdim : Module.finrank ℝ E = 2) (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {P : Set E} (hB : Bornology.IsBounded P) (hF : μ (frontier P) = 0) :
    Tendsto (fun R : ℝ ↦ ((primitiveSet L ∩ R • P).ncard : ℝ) / R ^ 2)
      atTop (𝓝 ((6 / Real.pi ^ 2) * (μ.real P / ZLattice.covolume L μ))) := by
  have hlim := tendsto_ncard_primitiveSet_inter_smul_div_pow L (by omega) μ hB hF
  have hzeta2 : (riemannZeta 2).re⁻¹ = 6 / Real.pi ^ 2 := by
    rw [riemannZeta_two, show ((Real.pi : ℂ) ^ 2 / 6) = (((Real.pi ^ 2 / 6 : ℝ) : ℂ)) from by
      push_cast; rfl, Complex.ofReal_re, inv_div]
  simpa [hdim, hzeta2] using hlim

/-- Four-dimensional specialization (`Module.finrank ℝ E = 4`): density is `90 / Real.pi ^ 4`. -/
theorem tendsto_ncard_primitiveSet_inter_smul_div_pow_four
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hdim : Module.finrank ℝ E = 4) (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {P : Set E} (hB : Bornology.IsBounded P) (hF : μ (frontier P) = 0) :
    Tendsto (fun R : ℝ ↦ ((primitiveSet L ∩ R • P).ncard : ℝ) / R ^ 4)
      atTop (𝓝 ((90 / Real.pi ^ 4) * (μ.real P / ZLattice.covolume L μ))) := by
  have hlim := tendsto_ncard_primitiveSet_inter_smul_div_pow L (by omega) μ hB hF
  have hzeta4 : (riemannZeta 4).re⁻¹ = 90 / Real.pi ^ 4 := by
    rw [riemannZeta_four, show ((Real.pi : ℂ) ^ 4 / 90) = (((Real.pi ^ 4 / 90 : ℝ) : ℂ)) from by
      push_cast; rfl, Complex.ofReal_re, inv_div]
  simpa [hdim, hzeta4] using hlim

end PrimitiveAsymptotics

section StdCoordLattice

/-- The standard coordinate integer lattice `ℤ ^ d` inside `Fin d → ℝ`. -/
def stdCoordLattice (d : ℕ) : Submodule ℤ (Fin d → ℝ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))

/-- Definitional formula for `ZLattice.stdCoordLattice`. -/
lemma stdCoordLattice_def (d : ℕ) :
    stdCoordLattice d = Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d))) := rfl

/-- Discrete topology on `ZLattice.stdCoordLattice d`. -/
instance instDiscreteTopologyStdCoordLattice (d : ℕ) :
    DiscreteTopology (stdCoordLattice d) := by rw [stdCoordLattice_def]; infer_instance

/-- `ZLattice.stdCoordLattice d` is a full `ℤ`-lattice in `Fin d → ℝ`. -/
instance instIsZLatticeStdCoordLattice (d : ℕ) :
    IsZLattice ℝ (stdCoordLattice d) :=
  ⟨by rw [stdCoordLattice_def]; exact ZSpan.span_top (Pi.basisFun ℝ (Fin d))⟩

/-- Membership characterization for `ZLattice.stdCoordLattice d`: `x` lies in `ℤ ^ d` iff every
coordinate `x i` is an integer. -/
@[simp, grind =]
lemma mem_stdCoordLattice_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ stdCoordLattice d ↔ ∀ i : Fin d, ∃ m : ℤ, x i = m := by
  rw [stdCoordLattice_def, (Pi.basisFun ℝ (Fin d)).mem_span_iff_repr_mem ℤ]
  exact forall_congr' fun i ↦ ⟨fun ⟨m, hm⟩ ↦ ⟨m, by simpa using hm.symm⟩,
    fun ⟨m, hm⟩ ↦ ⟨m, by simpa using hm.symm⟩⟩

/-- The covolume of `ZLattice.stdCoordLattice d` with respect to Lebesgue `volume` is `1`. -/
@[simp]
theorem covolume_stdCoordLattice (d : ℕ) :
    ZLattice.covolume (stdCoordLattice d) volume = 1 := by
  have hfund : IsAddFundamentalDomain (stdCoordLattice d)
      (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin d))) volume := by
    rw [stdCoordLattice_def]; exact ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ (Fin d)) volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain (stdCoordLattice d) volume hfund,
    ZSpan.fundamentalDomain_pi_basisFun, Measure.real, volume_pi_pi]; simp [Real.volume_Ico]

private noncomputable def stdCoordEquiv (d : ℕ) : (Fin d → ℤ) ≃ₗ[ℤ] stdCoordLattice d where
  toFun u := ⟨fun i ↦ (u i : ℝ), mem_stdCoordLattice_iff.mpr fun i ↦ ⟨u i, rfl⟩⟩
  invFun v i := Classical.choose (mem_stdCoordLattice_iff.mp v.property i)
  left_inv u := by
    ext i; rw [← Int.cast_inj (α := ℝ)]
    exact (Classical.choose_spec
      (mem_stdCoordLattice_iff.mp (mem_stdCoordLattice_iff.mpr fun j ↦ ⟨u j, rfl⟩) i)).symm
  right_inv v := by ext i; exact (Classical.choose_spec
      (mem_stdCoordLattice_iff.mp v.property i)).symm
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

private noncomputable def stdCoordBasis (d : ℕ) : Module.Basis (Fin d) ℤ (stdCoordLattice d) :=
  (Pi.basisFun ℤ (Fin d)).map (stdCoordEquiv d)

private lemma stdCoordBasis_repr_apply {d : ℕ} (x : stdCoordLattice d) (i : Fin d) :
    ((stdCoordBasis d).repr x i : ℝ) = (x : Fin d → ℝ) i := by
  have h1 : (stdCoordEquiv d ((stdCoordEquiv d).symm x) : Fin d → ℝ) i = (x : Fin d → ℝ) i :=
    congrArg (fun y : stdCoordLattice d ↦ (y : Fin d → ℝ) i) ((stdCoordEquiv d).apply_symm_apply x)
  simpa [stdCoordBasis, stdCoordEquiv] using h1

/-- Coordinate-GCD characterization of `primitiveSet (stdCoordLattice d)`. -/
theorem mem_primitiveSet_stdCoordLattice_iff {d : ℕ} {v : Fin d → ℝ} :
    v ∈ primitiveSet (stdCoordLattice d) ↔
      ∃ u : Fin d → ℤ, (∀ i, v i = (u i : ℝ)) ∧ Finset.univ.gcd u = (1 : ℤ) := by
  rw [mem_primitiveSet_iff_gcd_eq_one (stdCoordBasis d)]; constructor
  · rintro ⟨hv, hgcd⟩
    exact ⟨fun i ↦ (stdCoordBasis d).repr ⟨v, hv⟩ i,
      fun i ↦ (stdCoordBasis_repr_apply ⟨v, hv⟩ i).symm, hgcd⟩
  · rintro ⟨u, huv, hgcd⟩
    have hv : v ∈ stdCoordLattice d := mem_stdCoordLattice_iff.mpr fun i ↦ ⟨u i, huv i⟩
    have hrepr : (fun i ↦ (stdCoordBasis d).repr ⟨v, hv⟩ i) = u := by
      ext i; exact_mod_cast (stdCoordBasis_repr_apply ⟨v, hv⟩ i).trans (huv i)
    exact ⟨hv, hrepr ▸ hgcd⟩

/-- Planar coprime-coordinate characterization of `primitiveSet (stdCoordLattice 2)`. -/
theorem mem_primitiveSet_stdCoordLattice_two_iff {v : Fin 2 → ℝ} :
    v ∈ primitiveSet (stdCoordLattice 2) ↔
      ∃ a b : ℤ, v 0 = (a : ℝ) ∧ v 1 = (b : ℝ) ∧ Nat.Coprime a.natAbs b.natAbs := by
  rw [mem_primitiveSet_stdCoordLattice_iff]; constructor
  · rintro ⟨u, hu, hgcd⟩
    refine ⟨u 0, u 1, hu 0, hu 1, Nat.coprime_iff_gcd_eq_one.mpr ?_⟩
    have hdvd : (Nat.gcd (u 0).natAbs (u 1).natAbs : ℤ) ∣ Finset.univ.gcd u :=
      Finset.dvd_gcd fun i _ ↦ by
        fin_cases i
        · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
        · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    rw [hgcd] at hdvd; exact_mod_cast Int.eq_one_of_dvd_one (Nat.cast_nonneg _) hdvd
  · rintro ⟨a, b, hv0, hv1, hcop⟩
    refine ⟨![a, b], fun i ↦ by fin_cases i <;> [exact hv0; exact hv1], ?_⟩
    have hg0 : (Finset.univ.gcd ![a, b]).natAbs ∣ a.natAbs :=
      Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (Finset.mem_univ (0 : Fin 2)))
    have hg1 : (Finset.univ.gcd ![a, b]).natAbs ∣ b.natAbs :=
      Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (Finset.mem_univ (1 : Fin 2)))
    have hg_nat : (Finset.univ.gcd ![a, b]).natAbs = 1 :=
      Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hg0 hg1)
    have hnn : 0 ≤ Finset.univ.gcd ![a, b] := Finset.Int.finsetGcd_nonneg
    omega

/-- Positive primitive vector witness in `ℤ²`: `(1, 1) ∈ primitiveSet (stdCoordLattice 2)`. -/
theorem one_mem_primitiveSet_stdCoordLattice_two :
    (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ primitiveSet (stdCoordLattice 2) :=
  mem_primitiveSet_stdCoordLattice_two_iff.mpr ⟨1, 1, by simp, by simp, Nat.coprime_one_left 1⟩

/-- Non-primitive nonzero vector witness in `ℤ²`: `(2, 2) ∈ ℤ² \ {0}` and
`(2, 2) ∉ primitiveSet (stdCoordLattice 2)`. -/
theorem two_notMem_primitiveSet_stdCoordLattice_two :
    (fun _ : Fin 2 ↦ (2 : ℝ)) ∈ (stdCoordLattice 2 : Set (Fin 2 → ℝ)) \ {0} ∧
      (fun _ : Fin 2 ↦ (2 : ℝ)) ∉ primitiveSet (stdCoordLattice 2) := by
  refine ⟨⟨mem_stdCoordLattice_iff.mpr fun _ ↦ ⟨2, by norm_num⟩, fun h ↦ ?_⟩, ?_⟩
  · have h0 := congrArg (fun f : Fin 2 → ℝ ↦ f 0) h; norm_num at h0
  · rw [mem_primitiveSet_stdCoordLattice_two_iff]
    rintro ⟨a, b, ha, hb, hcop⟩
    have ha2 : a = 2 := by exact_mod_cast ha.symm
    have hb2 : b = 2 := by exact_mod_cast hb.symm
    subst ha2 hb2; norm_num at hcop

/-- **Concrete `d = 2` primitive counting witness**: primitive density in `R • [0, 1)^2` is
`6 / Real.pi ^ 2`. -/
theorem tendsto_ncard_primitiveSet_stdCoordLattice_two :
    Tendsto (fun R : ℝ ↦ ((primitiveSet (stdCoordLattice 2) ∩
        R • (Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1)).ncard : ℝ) / R ^ 2)
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  have h := tendsto_ncard_primitiveSet_inter_smul_div_pow_two (stdCoordLattice 2)
    (by simp) volume (PaperLib.MeasureTheory.isBounded_unitCube 2)
    (PaperLib.MeasureTheory.volume_frontier_unitCube 2)
  simpa [PaperLib.MeasureTheory.volume_real_pi_Ico_zero_one 2, covolume_stdCoordLattice 2] using h

/-- **Concrete `d = 4` primitive counting witness**: primitive density in `R • [0, 1)^4` is
`90 / Real.pi ^ 4`. -/
theorem tendsto_ncard_primitiveSet_stdCoordLattice_four :
    Tendsto (fun R : ℝ ↦ ((primitiveSet (stdCoordLattice 4) ∩
        R • (Set.univ.pi fun _ : Fin 4 ↦ Set.Ico (0 : ℝ) 1)).ncard : ℝ) / R ^ 4)
      atTop (𝓝 (90 / Real.pi ^ 4)) := by
  have h := tendsto_ncard_primitiveSet_inter_smul_div_pow_four (stdCoordLattice 4)
    (by simp) volume (PaperLib.MeasureTheory.isBounded_unitCube 4)
    (PaperLib.MeasureTheory.volume_frontier_unitCube 4)
  simpa [PaperLib.MeasureTheory.volume_real_pi_Ico_zero_one 4, covolume_stdCoordLattice 4] using h

private lemma inter_natCast_smul_rationalSliceUnitSquare {q : ℕ} (hq : 0 < q) :
    (stdCoordLattice 2 : Set (Fin 2 → ℝ)) ∩
        (q : ℝ) • {x : Fin 2 → ℝ | (∀ i, x i ∈ Set.Ico (0 : ℝ) 1) ∧ ∃ r : ℚ, x 0 = (r : ℝ)} =
      (stdCoordLattice 2 : Set (Fin 2 → ℝ)) ∩
        (q : ℝ) • (Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  ext v; simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_smul_set]; constructor
  · rintro ⟨hv, p, hp, rfl⟩; exact ⟨hv, p, fun i _ ↦ hp.1 i, rfl⟩
  · rintro ⟨hv, p, hp, rfl⟩
    refine ⟨hv, p, ⟨fun i ↦ hp i (Set.mem_univ i), ?_⟩, rfl⟩
    obtain ⟨m, hm⟩ := mem_stdCoordLattice_iff.mp hv 0
    refine ⟨(m : ℚ) / (q : ℚ), ?_⟩
    have hm' : (q : ℝ) * p 0 = (m : ℝ) := by simpa using hm
    calc p 0 = (m : ℝ) / (q : ℝ) := eq_div_of_mul_eq hqpos.ne' (mul_comm (q : ℝ) (p 0) ▸ hm')
      _ = (((m : ℚ) / (q : ℚ) : ℚ) : ℝ) := by push_cast; rfl

/-- **Hypothesis-sharpness witness (`μ (frontier P) = 0`)**: the rational-slice unit square has
volume `0`, yet its normalized primitive count along `q : ℕ → ℝ` tends to `6 / Real.pi ^ 2 ≠ 0`. -/
theorem not_tendsto_ncard_primitiveSet_rationalSliceUnitSquare :
    ¬ Tendsto (fun R : ℝ ↦
          ((primitiveSet (stdCoordLattice 2) ∩
              R • {x : Fin 2 → ℝ | (∀ i, x i ∈ Set.Ico (0 : ℝ) 1) ∧ ∃ r : ℚ, x 0 = (r : ℝ)}).ncard
            : ℝ) / R ^ 2)
        atTop (𝓝 ((riemannZeta ((Module.finrank ℝ (Fin 2 → ℝ) : ℕ) : ℂ)).re⁻¹ *
          (volume.real
              {x : Fin 2 → ℝ | (∀ i, x i ∈ Set.Ico (0 : ℝ) 1) ∧ ∃ r : ℚ, x 0 = (r : ℝ)} /
            ZLattice.covolume (stdCoordLattice 2) volume))) := by
  intro h
  rw [PaperLib.MeasureTheory.volume_real_rationalSliceUnitSquare_eq_zero, zero_div, mul_zero] at h
  have hlim_pos :=
    tendsto_ncard_primitiveSet_stdCoordLattice_two.comp tendsto_natCast_atTop_atTop
  have hlim_slice : Tendsto (fun q : ℕ ↦
        ((primitiveSet (stdCoordLattice 2) ∩
            (q : ℝ) • {x : Fin 2 → ℝ | (∀ i, x i ∈ Set.Ico (0 : ℝ) 1) ∧ ∃ r : ℚ, x 0 = (r : ℝ)}
          ).ncard : ℝ) / (q : ℝ) ^ 2)
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
    refine hlim_pos.congr' ?_; filter_upwards [eventually_ge_atTop 1] with q hq
    have heq_set : primitiveSet (stdCoordLattice 2) ∩
          (q : ℝ) • {x : Fin 2 → ℝ | (∀ i, x i ∈ Set.Ico (0 : ℝ) 1) ∧ ∃ r : ℚ, x 0 = (r : ℝ)} =
        primitiveSet (stdCoordLattice 2) ∩
          (q : ℝ) • (Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1) := by
      ext v
      have hmem := congrArg (fun S : Set (Fin 2 → ℝ) ↦ v ∈ S)
        (inter_natCast_smul_rationalSliceUnitSquare (lt_of_lt_of_le Nat.zero_lt_one hq))
      simp only [Set.mem_inter_iff, SetLike.mem_coe, eq_iff_iff] at hmem ⊢
      exact ⟨fun ⟨hv, hvr⟩ ↦ ⟨hv, (hmem.mp ⟨primitiveSet_subset _ hv, hvr⟩).2⟩,
        fun ⟨hv, hvu⟩ ↦ ⟨hv, (hmem.mpr ⟨primitiveSet_subset _ hv, hvu⟩).2⟩⟩
    dsimp only [Function.comp_apply]; rw [heq_set]
  have h0_eq : (0 : ℝ) = 6 / Real.pi ^ 2 :=
    tendsto_nhds_unique (h.comp tendsto_natCast_atTop_atTop) hlim_slice
  have hpos : (0 : ℝ) < 6 / Real.pi ^ 2 := div_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)
  linarith

/-- Full-lattice sharpness witness for `μ (frontier P) = 0` on the rational-slice unit square. -/
theorem not_tendsto_ncard_inter_smul_rationalSliceUnitSquare :
    ¬ Tendsto (fun R : ℝ ↦
          (((stdCoordLattice 2 : Set (Fin 2 → ℝ)) ∩
              R • {x : Fin 2 → ℝ | (∀ i, x i ∈ Set.Ico (0 : ℝ) 1) ∧ ∃ r : ℚ, x 0 = (r : ℝ)}).ncard
            : ℝ) / R ^ 2)
        atTop (𝓝 (volume.real
            {x : Fin 2 → ℝ | (∀ i, x i ∈ Set.Ico (0 : ℝ) 1) ∧ ∃ r : ℚ, x 0 = (r : ℝ)} /
          covolume (stdCoordLattice 2) volume)) := by
  intro h; rw [PaperLib.MeasureTheory.volume_real_rationalSliceUnitSquare_eq_zero, zero_div] at h
  have hfull : Tendsto (fun q : ℕ ↦ (((stdCoordLattice 2 : Set (Fin 2 → ℝ)) ∩
          (q : ℝ) • (Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1)).ncard : ℝ) / (q : ℝ) ^ 2)
      atTop (𝓝 1) := by
    have hbase := (tendsto_ncard_inter_smul_div_pow (stdCoordLattice 2) volume
      (PaperLib.MeasureTheory.isBounded_unitCube 2)
      (PaperLib.MeasureTheory.volume_frontier_unitCube 2)).comp
      tendsto_natCast_atTop_atTop
    simpa [PaperLib.MeasureTheory.volume_real_pi_Ico_zero_one 2, covolume_stdCoordLattice 2,
      Function.comp_def] using hbase
  have hslice : Tendsto (fun q : ℕ ↦ (((stdCoordLattice 2 : Set (Fin 2 → ℝ)) ∩
          (q : ℝ) • {x : Fin 2 → ℝ | (∀ i, x i ∈ Set.Ico (0 : ℝ) 1) ∧ ∃ r : ℚ, x 0 = (r : ℝ)}
        ).ncard : ℝ) / (q : ℝ) ^ 2) atTop (𝓝 1) := by
    refine hfull.congr' ?_; filter_upwards [eventually_ge_atTop 1] with q hq
    rw [inter_natCast_smul_rationalSliceUnitSquare (lt_of_lt_of_le Nat.zero_lt_one hq)]
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique (h.comp tendsto_natCast_atTop_atTop) hslice
  norm_num at h01

end StdCoordLattice

/-- **Dimension sharpness (`2 ≤ finrank ℝ E`)**: in dimension `1`, `primitiveSet (ℤ)` has only
the two vectors `±1`. -/
theorem finite_primitiveSet_stdCoordLattice_one :
    primitiveSet (stdCoordLattice 1) =
      {fun _ : Fin 1 ↦ (1 : ℝ), fun _ : Fin 1 ↦ (-1 : ℝ)} := by
  ext v; rw [mem_primitiveSet_stdCoordLattice_iff]
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  constructor
  · rintro ⟨u, hu, hgcd⟩
    rw [huniv, Finset.gcd_singleton, ← Int.abs_eq_normalize, abs_eq zero_le_one] at hgcd
    rcases hgcd with h1 | hm1
    · left; ext i; fin_cases i; simp [hu 0, h1]
    · right; ext i; fin_cases i; simp [hu 0, hm1]
  · rintro (rfl | rfl)
    · refine ⟨fun _ ↦ 1, fun _ ↦ by simp, ?_⟩
      rw [huniv, Finset.gcd_singleton, ← Int.abs_eq_normalize]; norm_num
    · refine ⟨fun _ ↦ -1, fun _ ↦ by simp, ?_⟩
      rw [huniv, Finset.gcd_singleton, ← Int.abs_eq_normalize]; norm_num

/-- On `Fin 1 → ℝ` (`dim = 1 < 2`), the primitive density in `R • [0, 1)` tends to `0`. -/
theorem tendsto_ncard_primitiveSet_stdCoordLattice_one :
    Tendsto (fun R : ℝ ↦ ((primitiveSet (stdCoordLattice 1) ∩
          R • (Set.univ.pi fun _ : Fin 1 ↦ Set.Ico (0 : ℝ) 1)).ncard : ℝ) / R ^ 1)
      atTop (𝓝 0) := by
  have hle : ∀ᶠ R : ℝ in atTop, ((primitiveSet (stdCoordLattice 1) ∩
        R • (Set.univ.pi fun _ : Fin 1 ↦ Set.Ico (0 : ℝ) 1)).ncard : ℝ) / R ^ 1 ≤ 2 / R := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hfin : (primitiveSet (stdCoordLattice 1)).Finite := by
      rw [finite_primitiveSet_stdCoordLattice_one]; exact (Set.finite_singleton _).insert _
    have hcard : (primitiveSet (stdCoordLattice 1) ∩
        R • (Set.univ.pi fun _ : Fin 1 ↦ Set.Ico (0 : ℝ) 1)).ncard ≤ 2 := by
      refine (Set.ncard_le_ncard Set.inter_subset_left hfin).trans ?_
      rw [finite_primitiveSet_stdCoordLattice_one]; exact (Set.ncard_insert_le _ _).trans (by simp)
    rw [pow_one]; exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hR.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_id) ?_ hle
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact div_nonneg (Nat.cast_nonneg _) (pow_pos hR 1).le

/-- **Dimension sharpness (`1 ≤ finrank ℝ E`)**: in dimension `0`, `(ℤ⁰ \ {0})` is empty so the
normalized punctured count is `0 ≠ 1`. -/
theorem not_tendsto_ncard_diff_zero_stdCoordLattice_zero :
    ¬ Tendsto (fun R : ℝ ↦ ((((stdCoordLattice 0 : Set (Fin 0 → ℝ)) \ {0}) ∩
            R • (Set.univ : Set (Fin 0 → ℝ))).ncard : ℝ) / R ^ Module.finrank ℝ (Fin 0 → ℝ))
        atTop (𝓝 (volume.real (Set.univ : Set (Fin 0 → ℝ)) /
          covolume (stdCoordLattice 0) volume)) := by
  intro h
  have hsub : ((stdCoordLattice 0 : Set (Fin 0 → ℝ)) \ {0}) = ∅ := by
    ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
      not_and, not_not]; exact fun _ ↦ Subsingleton.elim x 0
  have h0 : Tendsto (fun R : ℝ ↦ ((((stdCoordLattice 0 : Set (Fin 0 → ℝ)) \ {0}) ∩
          R • (Set.univ : Set (Fin 0 → ℝ))).ncard : ℝ) / R ^ Module.finrank ℝ (Fin 0 → ℝ))
      atTop (𝓝 0) := by
    simp only [hsub, Set.empty_inter, Set.ncard_empty, Nat.cast_zero, zero_div]
    exact tendsto_const_nhds
  have hvol : volume.real (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
    rw [Measure.real, show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi fun _ ↦ Set.univ from by
      ext x; simp, volume_pi_pi]; simp
  rw [hvol, covolume_stdCoordLattice 0, div_one] at h
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique h0 h
  norm_num at h01

end ZLattice

end
