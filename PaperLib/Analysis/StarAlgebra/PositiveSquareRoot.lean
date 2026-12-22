/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StarAlgebra.ShiraliFord

/-!
# Commutative Bicommutant and Unconditional Positive Square Roots

This module develops inverse-closed commutative bicommutants, canonical positive self-adjoint
square roots, and equality of Pták and spectral radii modulo the Jacobson radical in unital
complex Hermitian Banach `⋆`-algebras **without** assuming `[ContinuousStar A]`:

1. **Inverse-closed commutative bicommutant** (`Subalgebra.bicommutant`,
   `Subalgebra.CommBicommutant`, `Subalgebra.spectrum_coe_bicommutant_eq`): closed,
   inverse-closed, spectrum-preserving commutative Banach algebra wrapper for the bicommutant of
   any pairwise commuting subset.
2. **Unconditional positive self-adjoint square root** (`StarAlgebra.posSqrt`,
   `StarAlgebra.posSqrt_mul_self`, `StarAlgebra.isUnit_posSqrt`,
   `StarAlgebra.commute_posSqrt_of_commute`, `StarAlgebra.isSelfAdjoint_posSqrt`,
   `StarAlgebra.mem_spectralPosCone_posSqrt`, `StarAlgebra.eq_posSqrt_of_sq_eq`,
   `StarAlgebra.existsUnique_posSqrt`): unique self-adjoint positive square root for any
   `H ∈ spectralPosCone A` without continuity of `star`.
3. **Normal-modulo-radical spectral radius coincidence**
   (`StarAlgebra.ptakRadius_eq_gelfandRadius_of_star_mul_sub_mul_star_mem_jacobson`,
   `StarAlgebra.ennreal_ofReal_ptakRadius_of_star_mul_sub_mul_star_mem_jacobson`): `ptakRadius x =
   gelfandRadius x` whenever `star x * x - x * star x ∈ Ring.jacobson A`.

## References

* Rudi Brits, Muhammad Hassen, Cheick Toure, *The Multiplicative Kowalski-Slodkowski Theorem for
  Hermitian Algebras*, arXiv:2509.03663 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped ENNReal NNReal

namespace Subalgebra

section Bicommutant

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- The bicommutant `centralizer ℂ (centralizer ℂ S : Set A)` of a subset `S : Set A` as a
unital `ℂ`-subalgebra of `A`. -/
def bicommutant (S : Set A) : Subalgebra ℂ A :=
  Subalgebra.centralizer ℂ (Subalgebra.centralizer ℂ S : Set A)

@[simp, grind =] theorem mem_bicommutant_iff {S : Set A} {x : A} :
    x ∈ bicommutant S ↔ ∀ g ∈ Subalgebra.centralizer ℂ S, g * x = x * g := by
  rw [bicommutant, Subalgebra.mem_centralizer_iff]
  rfl

theorem subset_bicommutant {S : Set A} (_hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a) :
    S ⊆ (bicommutant S : Set A) := by
  intro a ha
  rw [SetLike.mem_coe, mem_bicommutant_iff]
  intro g hg
  rw [Subalgebra.mem_centralizer_iff] at hg
  exact (hg a ha).symm

theorem bicommutant_le_centralizer {S : Set A} (hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a) :
    bicommutant S ≤ Subalgebra.centralizer ℂ S := by
  intro x hx
  rw [Subalgebra.mem_centralizer_iff]
  intro y hy
  have hy_mem : y ∈ Subalgebra.centralizer ℂ S := by
    rw [Subalgebra.mem_centralizer_iff]
    intro a ha
    exact hS a ha y hy
  exact mem_bicommutant_iff.mp hx y hy_mem

theorem commute_of_mem_bicommutant {S : Set A} (hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a)
    {x y : A} (hx : x ∈ bicommutant S) (hy : y ∈ bicommutant S) : x * y = y * x :=
  (mem_bicommutant_iff.mp hy) x (bicommutant_le_centralizer hS hx)

theorem isClosed_bicommutant (S : Set A) : IsClosed (bicommutant S : Set A) := by
  have heq : (bicommutant S : Set A) =
      ⋂ g ∈ (Subalgebra.centralizer ℂ S : Set A), {x : A | g * x = x * g} := by
    ext x
    simp only [SetLike.mem_coe, mem_bicommutant_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact isClosed_biInter fun g _ ↦
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

/-- `bicommutant S` is inverse-closed in `A`: `x : bicommutant S` is a unit in `bicommutant S` iff
`(x : A)` is a unit in `A`. -/
@[simp, grind =] theorem isUnit_coe_bicommutant_iff (S : Set A) (x : bicommutant S) :
    IsUnit x ↔ IsUnit (x : A) := by
  refine ⟨fun h ↦ h.map (bicommutant S).val, ?_⟩
  rintro ⟨u, hu⟩
  have hinv_mem : (↑u⁻¹ : A) ∈ bicommutant S := by
    rw [mem_bicommutant_iff]
    intro g hg
    have hgu : g * (u : A) = (u : A) * g := hu ▸ mem_bicommutant_iff.mp x.property g hg
    calc g * (↑u⁻¹ : A) = (↑u⁻¹ : A) * ((u : A) * g) * (↑u⁻¹ : A) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (↑u⁻¹ : A) * (g * (u : A)) * (↑u⁻¹ : A) := by rw [hgu]
      _ = (↑u⁻¹ : A) * g := by simp only [mul_assoc, Units.mul_inv, mul_one]
  exact ⟨⟨x, ⟨↑u⁻¹, hinv_mem⟩, Subtype.ext (by simp [← hu]), Subtype.ext (by simp [← hu])⟩, rfl⟩

/-- `bicommutant S` preserves complex spectra: `spectrum ℂ (x : A) = spectrum ℂ x` for all
`x : bicommutant S`. -/
@[simp, grind =] theorem spectrum_coe_bicommutant_eq (S : Set A) (x : bicommutant S) :
    spectrum ℂ (x : A) = spectrum ℂ x := by
  ext z
  simp only [spectrum.mem_iff]
  have hval : algebraMap ℂ A z - (x : A) =
      ((algebraMap ℂ (bicommutant S) z - x : bicommutant S) : A) :=
    rfl
  rw [hval, ← isUnit_coe_bicommutant_iff S]

/-- Diamond-free commutative Banach algebra wrapper for `bicommutant S` on a pairwise
commuting set `S : Set A`. -/
@[ext]
structure CommBicommutant {S : Set A} (hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a) where
  /-- Construct an element of `CommBicommutant hS`. -/
  mk ::
  /-- Underlying element in `A`. -/
  val : A
  /-- Membership in `bicommutant S`. -/
  mem : val ∈ bicommutant S

namespace CommBicommutant

section CommInstances

variable {S : Set A} {hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a}

instance instAddCommGroup : AddCommGroup (CommBicommutant hS) where
  zero := ⟨0, (bicommutant S).zero_mem⟩
  add x y := ⟨x.val + y.val, (bicommutant S).add_mem x.mem y.mem⟩
  neg x := ⟨-x.val, (bicommutant S).neg_mem x.mem⟩
  sub x y := ⟨x.val - y.val, (bicommutant S).sub_mem x.mem y.mem⟩
  add_assoc _ _ _ := CommBicommutant.ext (add_assoc _ _ _)
  zero_add _ := CommBicommutant.ext (zero_add _)
  add_zero _ := CommBicommutant.ext (add_zero _)
  nsmul n x := ⟨n • x.val, (bicommutant S).nsmul_mem x.mem n⟩
  nsmul_zero _ := CommBicommutant.ext (zero_nsmul _)
  nsmul_succ n _ := CommBicommutant.ext (succ_nsmul _ n)
  zsmul n x := ⟨n • x.val, (bicommutant S).zsmul_mem x.mem n⟩
  zsmul_zero' _ := CommBicommutant.ext (zero_zsmul _)
  zsmul_succ' n x := CommBicommutant.ext (by
    change Int.ofNat n.succ • x.val = Int.ofNat n • x.val + x.val
    simp only [Int.ofNat_eq_natCast, natCast_zsmul, succ_nsmul])
  zsmul_neg' n x := CommBicommutant.ext (by
    change Int.negSucc n • x.val = -(Int.ofNat n.succ • x.val)
    rw [negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul])
  neg_add_cancel _ := CommBicommutant.ext (neg_add_cancel _)
  add_comm _ _ := CommBicommutant.ext (add_comm _ _)
  sub_eq_add_neg _ _ := CommBicommutant.ext (sub_eq_add_neg _ _)

@[simp, grind =] theorem val_zero : (0 : CommBicommutant hS).val = 0 := rfl

@[simp, grind =] theorem val_add (x y : CommBicommutant hS) :
    (x + y).val = x.val + y.val := rfl

@[simp, grind =] theorem val_neg (x : CommBicommutant hS) : (-x).val = -x.val := rfl

@[simp, grind =] theorem val_sub (x y : CommBicommutant hS) :
    (x - y).val = x.val - y.val := rfl

instance instCommRing : CommRing (CommBicommutant hS) where
  one := ⟨1, (bicommutant S).one_mem⟩
  mul x y := ⟨x.val * y.val, (bicommutant S).mul_mem x.mem y.mem⟩
  natCast n := ⟨n, (bicommutant S).natCast_mem n⟩
  intCast n := ⟨n, (bicommutant S).intCast_mem n⟩
  left_distrib _ _ _ := CommBicommutant.ext (left_distrib _ _ _)
  right_distrib _ _ _ := CommBicommutant.ext (right_distrib _ _ _)
  zero_mul _ := CommBicommutant.ext (zero_mul _)
  mul_zero _ := CommBicommutant.ext (mul_zero _)
  mul_assoc _ _ _ := CommBicommutant.ext (mul_assoc _ _ _)
  one_mul _ := CommBicommutant.ext (one_mul _)
  mul_one _ := CommBicommutant.ext (mul_one _)
  npow n x := ⟨x.val ^ n, (bicommutant S).pow_mem x.mem n⟩
  npow_zero _ := CommBicommutant.ext (pow_zero _)
  npow_succ n x := CommBicommutant.ext (pow_succ x.val n)
  natCast_zero := CommBicommutant.ext Nat.cast_zero
  natCast_succ n := CommBicommutant.ext (Nat.cast_succ n)
  intCast_ofNat n := CommBicommutant.ext (Int.cast_natCast n)
  intCast_negSucc n := CommBicommutant.ext (Int.cast_negSucc n)
  mul_comm x y := CommBicommutant.ext (commute_of_mem_bicommutant hS x.mem y.mem)

@[simp, grind =] theorem val_one : (1 : CommBicommutant hS).val = 1 := rfl

@[simp, grind =] theorem val_mul (x y : CommBicommutant hS) :
    (x * y).val = x.val * y.val := rfl

@[simp, grind =] theorem val_pow (x : CommBicommutant hS) (n : ℕ) :
    (x ^ n).val = x.val ^ n := rfl

noncomputable instance instNormedCommRing : NormedCommRing (CommBicommutant hS) where
  __ := instCommRing
  norm x := ‖x.val‖
  dist x y := dist x.val y.val
  dist_self _ := dist_self _
  dist_comm _ _ := dist_comm _ _
  dist_triangle _ _ _ := dist_triangle _ _ _
  eq_of_dist_eq_zero h := CommBicommutant.ext (eq_of_dist_eq_zero h)
  dist_eq x y := by
    change dist x.val y.val = ‖(-x + y).val‖
    rw [val_add, val_neg, dist_eq_norm_neg_add]
  norm_mul_le x y := by
    change ‖(x * y).val‖ ≤ ‖x.val‖ * ‖y.val‖
    rw [val_mul]
    exact norm_mul_le _ _

@[simp, grind =] theorem norm_def (x : CommBicommutant hS) : ‖x‖ = ‖x.val‖ := rfl

instance instCompleteSpace [CompleteSpace A] : CompleteSpace (CommBicommutant hS) :=
  Metric.complete_of_cauchySeq_tendsto fun f hf ↦ by
    have hf' : CauchySeq (fun n ↦ (f n).val) :=
      Metric.cauchySeq_iff.mpr fun ε hε ↦ Metric.cauchySeq_iff.mp hf ε hε
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hf'
    have hx_mem : x ∈ bicommutant S :=
      (isClosed_bicommutant S).mem_of_tendsto hx (.of_forall fun n ↦ (f n).mem)
    refine ⟨⟨x, hx_mem⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    exact Metric.tendsto_atTop.mp hx ε hε

instance instSMulComplex : SMul ℂ (CommBicommutant hS) where
  smul c x := ⟨c • x.val, (bicommutant S).smul_mem x.mem c⟩

@[simp, grind =] theorem val_smul (c : ℂ) (x : CommBicommutant hS) :
    (c • x).val = c • x.val := rfl

noncomputable instance instAlgebraComplex : Algebra ℂ (CommBicommutant hS) where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun c ↦ ⟨algebraMap ℂ A c, (bicommutant S).algebraMap_mem c⟩
      map_one' := CommBicommutant.ext (map_one _)
      map_mul' _ _ := CommBicommutant.ext (map_mul _ _ _)
      map_zero' := CommBicommutant.ext (map_zero _)
      map_add' _ _ := CommBicommutant.ext (map_add _ _ _) }
  commutes' _ _ := CommBicommutant.ext (Algebra.commutes _ _)
  smul_def' _ _ := CommBicommutant.ext (Algebra.smul_def _ _)

@[simp, grind =] theorem val_algebraMap (c : ℂ) :
    (algebraMap ℂ (CommBicommutant hS) c).val = algebraMap ℂ A c := rfl

noncomputable instance instNormedAlgebra : NormedAlgebra ℂ (CommBicommutant hS) where
  toAlgebra := instAlgebraComplex
  norm_smul_le c x := by
    rw [norm_def, norm_def, val_smul]
    exact norm_smul_le c x.val

@[simp, grind =] theorem isUnit_iff (x : CommBicommutant hS) : IsUnit x ↔ IsUnit x.val := by
  rw [← isUnit_coe_bicommutant_iff S ⟨x.val, x.mem⟩]
  constructor
  · rintro ⟨⟨a, b, hab, hba⟩, rfl⟩
    exact ⟨⟨⟨a.val, a.mem⟩, ⟨b.val, b.mem⟩,
      Subtype.ext (congrArg val hab), Subtype.ext (congrArg val hba)⟩, rfl⟩
  · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, hab, hba⟩, h⟩
    have hx : x = ⟨a, ha⟩ := CommBicommutant.ext (congrArg Subtype.val h).symm
    rw [hx]
    exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩,
      CommBicommutant.ext (congrArg Subtype.val hab),
      CommBicommutant.ext (congrArg Subtype.val hba)⟩, rfl⟩

@[simp, grind =] theorem spectrum_eq (x : CommBicommutant hS) :
    spectrum ℂ x = spectrum ℂ x.val := by
  ext z
  rw [spectrum.mem_iff, spectrum.mem_iff, isUnit_iff, val_sub, val_algebraMap]

theorem isSelfAdjoint_bicommutant_of_star_mem [StarRing A]
    (hS_star : ∀ a ∈ S, star a ∈ bicommutant S) {x : A} (hx : x ∈ bicommutant S) :
    star x ∈ bicommutant S := by
  rw [mem_bicommutant_iff]
  intro g hg
  have hsg : star g ∈ Subalgebra.centralizer ℂ S := by
    rw [Subalgebra.mem_centralizer_iff]
    intro a ha
    have ha_star : g * star a = star a * g := (mem_bicommutant_iff.mp (hS_star a ha)) g hg
    have hst := congrArg star ha_star
    simpa only [star_mul, star_star] using hst
  have hxg : star g * x = x * star g := (mem_bicommutant_iff.mp hx) (star g) hsg
  have hst := congrArg star hxg
  simpa only [star_mul, star_star] using hst.symm

end CommInstances

end CommBicommutant

end Bicommutant

end Subalgebra

namespace StarAlgebra

section PositiveSquareRoot

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [StarModule ℂ A] [IsHermitianStarAlgebra A]

omit [StarModule ℂ A] [IsHermitianStarAlgebra A] in
private noncomputable def posSqrtScale {H : A} (_hH : H ∈ spectralPosCone A) : ℝ := by
  classical
  exact if _ : Nontrivial A then
    ((spectrum.isCompact (𝕜 := ℂ) H).exists_isMaxOn (spectrum.nonempty H)
      Complex.continuous_re.continuousOn).choose.re + 1
  else 1

omit [StarModule ℂ A] [IsHermitianStarAlgebra A] in
private lemma posSqrtScale_pos {H : A} (hH : H ∈ spectralPosCone A) : 0 < posSqrtScale hH := by
  classical
  dsimp only [posSqrtScale]
  split_ifs with hnt
  · obtain ⟨hz, _⟩ :=
      ((spectrum.isCompact (𝕜 := ℂ) H).exists_isMaxOn (spectrum.nonempty H)
        Complex.continuous_re.continuousOn).choose_spec
    linarith [(hH.2 _ hz).2]
  · exact zero_lt_one

omit [StarModule ℂ A] [IsHermitianStarAlgebra A] in
private lemma spectralRadius_one_sub_inv_scale_smul_lt_one {H : A} (hH : H ∈ spectralPosCone A) :
    spectralRadius ℂ (1 - (posSqrtScale hH)⁻¹ • H) < 1 := by
  classical
  set C := posSqrtScale hH
  have hC : 0 < C := posSqrtScale_pos hH
  set h : A := 1 - C⁻¹ • H
  by_cases hnt : Nontrivial A
  · set z_max := ((spectrum.isCompact (𝕜 := ℂ) H).exists_isMaxOn (spectrum.nonempty H)
      Complex.continuous_re.continuousOn).choose
    have hz_max_spec := ((spectrum.isCompact (𝕜 := ℂ) H).exists_isMaxOn (spectrum.nonempty H)
      Complex.continuous_re.continuousOn).choose_spec
    have hC_eq : C = z_max.re + 1 := by dsimp only [C, posSqrtScale]; split_ifs; rfl
    refine spectrum.spectralRadius_lt_of_forall_lt h fun μ hμ ↦ ?_
    have hp : h = Polynomial.aeval H (1 - Polynomial.C ((C : ℂ)⁻¹) * Polynomial.X) := by
      have hc : C⁻¹ • H = ((C : ℂ)⁻¹) • H := by rw [← Complex.ofReal_inv, Complex.coe_smul]
      rw [map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        ← Algebra.smul_def, ← hc]
    rw [hp, spectrum.map_polynomial_aeval] at hμ
    obtain ⟨z, hz, rfl⟩ := hμ
    dsimp only
    rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    obtain ⟨hz_im, hz_pos⟩ := hH.2 z hz
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hz_im)
    have hz_le : z.re ≤ z_max.re := isMaxOn_iff.mp hz_max_spec.2 z hz
    have heval : (1 : ℂ) - (C : ℂ)⁻¹ * z = ((1 - C⁻¹ * z.re : ℝ) : ℂ) := by
      nth_rw 1 [hz_eq]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    rw [eNorm_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_one, coe_nnNorm, heval, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    have hdiv_pos : 0 < C⁻¹ * z.re := mul_pos (inv_pos.mpr hC) hz_pos
    have hdiv_lt : C⁻¹ * z.re < 1 := (inv_mul_lt_one₀ hC).mpr (by linarith)
    constructor <;> linarith
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [Subsingleton.elim h 0, spectralRadius_zero]
    norm_num

/-- Canonical positive self-adjoint square root `posSqrt H` of any strictly positive element
`H ∈ spectralPosCone A`, constructed without `[ContinuousStar A]`. -/
@[no_expose] noncomputable def posSqrt {H : A} (hH : H ∈ spectralPosCone A) : A :=
  √(posSqrtScale hH) • fordSqrt (1 - (posSqrtScale hH)⁻¹ • H)

omit [StarModule ℂ A] [IsHermitianStarAlgebra A] in
theorem posSqrt_mul_self {H : A} (hH : H ∈ spectralPosCone A) :
    posSqrt hH * posSqrt hH = H := by
  set C := posSqrtScale hH
  have hC : 0 < C := posSqrtScale_pos hH
  have hr := spectralRadius_one_sub_inv_scale_smul_lt_one hH
  calc posSqrt hH * posSqrt hH
      = (√C * √C) • (fordSqrt (1 - C⁻¹ • H) * fordSqrt (1 - C⁻¹ • H)) := by
          rw [posSqrt, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    _ = C • (1 - (1 - C⁻¹ • H)) := by rw [Real.mul_self_sqrt hC.le, fordSqrt_mul_self hr]
    _ = C • (C⁻¹ • H) := by simp
    _ = H := by rw [smul_smul, mul_inv_cancel₀ hC.ne', one_smul]

omit [StarModule ℂ A] [IsHermitianStarAlgebra A] in
theorem isUnit_posSqrt {H : A} (hH : H ∈ spectralPosCone A) : IsUnit (posSqrt hH) := by
  have hC : 0 < posSqrtScale hH := posSqrtScale_pos hH
  have hr := spectralRadius_one_sub_inv_scale_smul_lt_one hH
  have hne : ((√(posSqrtScale hH) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hC).ne'
  rw [posSqrt, ← Complex.coe_smul]
  exact (isUnit_fordSqrt hr).smul (Units.mk0 _ hne)

omit [StarModule ℂ A] [IsHermitianStarAlgebra A] in
theorem commute_posSqrt_of_commute {H : A} (hH : H ∈ spectralPosCone A) {y : A}
    (hHy : Commute H y) : Commute (posSqrt hH) y := by
  have hhy : Commute (1 - (posSqrtScale hH)⁻¹ • H) y :=
    (Commute.one_left y).sub_left (hHy.smul_left _)
  rw [posSqrt, ← Complex.coe_smul]
  exact (commute_fordSqrt_of_commute hhy).smul_left _

omit [IsHermitianStarAlgebra A] in
/-- Self-adjointness `IsSelfAdjoint (posSqrt hH)` without `[ContinuousStar A]`. -/
theorem isSelfAdjoint_posSqrt {H : A} (hH : H ∈ spectralPosCone A) :
    IsSelfAdjoint (posSqrt hH) := by
  set w := posSqrt hH
  set u := star w
  have hu_sq : u * u = H := by
    change star w * star w = H
    rw [← star_mul, posSqrt_mul_self hH, hH.1.star_eq]
  have hHu : Commute H u := by
    rw [← hu_sq]
    exact (Commute.refl u).mul_left (Commute.refl u)
  have hwu : Commute w u := commute_posSqrt_of_commute hH hHu
  have hdiff_mul : (w - u) * (w + u) = 0 := by
    calc (w - u) * (w + u) = w * w + w * u - u * w - u * u := by noncomm_ring
      _ = w * w - u * u := by rw [hwu.eq]; abel
      _ = 0 := by rw [posSqrt_mul_self hH, hu_sq, sub_self]
  set π := JacobsonQuotient.mkStarAlgHom (A := A)
  have hπH : π H ∈ spectralPosCone (JacobsonQuotient A) := by
    refine ⟨hH.1.map π, fun z hz ↦ ?_⟩
    rw [JacobsonQuotient.coe_mkStarAlgHom, JacobsonQuotient.spectrum_mkRingHom_eq] at hz
    exact hH.2 z hz
  have hπ_eq : π w = √(posSqrtScale hH) • fordSqrt (1 - (posSqrtScale hH)⁻¹ • π H) := by
    set C := posSqrtScale hH
    have htend : Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.range N, fordCoeff n • (1 - C⁻¹ • H) ^ n)
        atTop (𝓝 (fordSqrt (1 - C⁻¹ • H))) := by
      rw [fordSqrt_def]
      exact (summable_fordSqrt_term
        (spectralRadius_one_sub_inv_scale_smul_lt_one hH)).hasSum.tendsto_sum_nat
    have hcont : Continuous fun x : A ↦ √C • π x :=
      (continuous_const_smul _).comp JacobsonQuotient.continuous_mkStarAlgHom
    have htend_B := hcont.tendsto _ |>.comp htend
    have heq_in : (1 : JacobsonQuotient A) - C⁻¹ • π H = π (1 - C⁻¹ • H) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, ← map_one π, ← map_smul, ← map_sub]
    have hrad_B : spectralRadius ℂ ((1 : JacobsonQuotient A) - C⁻¹ • π H) < 1 := by
      rw [heq_in, JacobsonQuotient.coe_mkStarAlgHom, spectralRadius,
        JacobsonQuotient.quasispectrum_mkRingHom_eq]
      exact spectralRadius_one_sub_inv_scale_smul_lt_one hH
    have htend_B2 : Tendsto
        (fun N : ℕ ↦ √C •
          ∑ n ∈ Finset.range N, fordCoeff n • ((1 : JacobsonQuotient A) - C⁻¹ • π H) ^ n)
        atTop (𝓝 (√C • fordSqrt (1 - C⁻¹ • π H))) := by
      rw [fordSqrt_def]
      exact (continuous_const_smul _).tendsto _ |>.comp
        (summable_fordSqrt_term hrad_B).hasSum.tendsto_sum_nat
    have hπw_eq : √C • π (fordSqrt (1 - C⁻¹ • H)) = π w := by
      change √C • π (fordSqrt (1 - C⁻¹ • H)) = π (√C • fordSqrt (1 - C⁻¹ • H))
      rw [← Complex.coe_smul (√C) (π _), ← Complex.coe_smul (√C) (fordSqrt _), map_smul]
    rw [hπw_eq] at htend_B
    have htend_B' : Tendsto
        (fun N : ℕ ↦ √C •
          ∑ n ∈ Finset.range N, fordCoeff n • ((1 : JacobsonQuotient A) - C⁻¹ • π H) ^ n)
        atTop (𝓝 (π w)) := by
      refine htend_B.congr fun N ↦ ?_
      dsimp only [Function.comp_def]
      rw [map_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Complex.coe_smul (fordCoeff n) ((1 - C⁻¹ • H) ^ n), map_smul, map_pow, heq_in,
        Complex.coe_smul (fordCoeff n) (π (1 - C⁻¹ • H) ^ n)]
    exact tendsto_nhds_unique htend_B' htend_B2
  have hπ_sa : IsSelfAdjoint (π w) := by
    rw [hπ_eq]
    refine IsSelfAdjoint.smul (star_trivial _) (isSelfAdjoint_fordSqrt ?_)
    exact (IsSelfAdjoint.one _).sub (IsSelfAdjoint.smul (star_trivial _) hπH.1)
  have hπ_sum : π (w + u) = (2 : ℂ) • π w := by
    rw [map_add, show u = star w from rfl, map_star, hπ_sa.star_eq, two_smul]
  have hunit_sum : IsUnit (w + u) := by
    rw [← JacobsonQuotient.isUnit_mkRingHom_iff]
    change IsUnit (π (w + u))
    rw [hπ_sum]
    exact ((isUnit_posSqrt hH).map π.toRingHom).smul (Units.mk0 (2 : ℂ) two_ne_zero)
  exact (sub_eq_zero.mp (hunit_sum.mul_left_eq_zero.mp hdiff_mul)).symm

omit [IsHermitianStarAlgebra A] in
theorem star_posSqrt_mul_self {H : A} (hH : H ∈ spectralPosCone A) :
    star (posSqrt hH) * posSqrt hH = H := by
  rw [(isSelfAdjoint_posSqrt hH).star_eq, posSqrt_mul_self hH]

/-- `posSqrt hH` has strictly positive real spectrum (`posSqrt hH ∈ spectralPosCone A`). -/
theorem mem_spectralPosCone_posSqrt {H : A} (hH : H ∈ spectralPosCone A) :
    posSqrt hH ∈ spectralPosCone A := by
  refine ⟨isSelfAdjoint_posSqrt hH, fun z hz ↦ ?_⟩
  have him := IsHermitianStarAlgebra.im_eq_zero_of_isSelfAdjoint (isSelfAdjoint_posSqrt hH) z hz
  refine ⟨him, ?_⟩
  have hsq_mem : z ^ 2 ∈ spectrum ℂ H := by
    rw [← posSqrt_mul_self hH, ← sq]
    exact spectrum.pow_mem_pow (posSqrt hH) 2 hz
  have hsq_pos := (hH.2 (z ^ 2) hsq_mem).2
  have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
  have hsq_re : (z ^ 2).re = z.re ^ 2 := by rw [hz_eq]; norm_cast
  rw [hsq_re] at hsq_pos
  rcases lt_trichotomy z.re 0 with hlt | heq | hgt
  · exfalso
    set C := posSqrtScale hH
    have hC : 0 < C := posSqrtScale_pos hH
    set h : A := 1 - C⁻¹ • H
    have hr := spectralRadius_one_sub_inv_scale_smul_lt_one hH
    have hford_mem : ((z.re / √C : ℝ) : ℂ) ∈ spectrum ℂ (fordSqrt h) := by
      have hid : posSqrt hH = ((√C : ℝ) : ℂ) • fordSqrt h := by
        rw [posSqrt, ← Complex.coe_smul]
      have hne : ((√C : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hC).ne'
      have hsm := (spectrum.smul_mem_smul_iff (a := fordSqrt h)
        (r := Units.mk0 ((√C : ℝ) : ℂ) hne) (s := ((z.re / √C : ℝ) : ℂ))).mp
      have hunit_eq : Units.mk0 ((√C : ℝ) : ℂ) hne • ((z.re / √C : ℝ) : ℂ) = z := by
        change ((√C : ℝ) : ℂ) * ((z.re / √C : ℝ) : ℂ) = z
        rw [← Complex.ofReal_mul, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hC).ne', ← hz_eq]
      rw [hunit_eq, Units.smul_def, Units.val_mk0, ← hid] at hsm
      exact hsm hz
    set S : Set A := {h}
    have hS : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
      rintro x rfl y rfl; rfl
    have hh_mem : h ∈ Subalgebra.bicommutant S :=
      Subalgebra.subset_bicommutant hS (Set.mem_singleton h)
    have hford_mem_B : fordSqrt h ∈ Subalgebra.bicommutant S := by
      have htend : Tendsto
          (fun N : ℕ ↦ ∑ n ∈ Finset.range N, fordCoeff n • h ^ n)
          atTop (𝓝 (fordSqrt h)) := by
        rw [fordSqrt_def]
        exact (summable_fordSqrt_term hr).hasSum.tendsto_sum_nat
      refine (Subalgebra.isClosed_bicommutant S).mem_of_tendsto htend (.of_forall fun N ↦ ?_)
      exact (Subalgebra.bicommutant S).sum_mem fun n _ ↦
        (Subalgebra.bicommutant S).smul_mem ((Subalgebra.bicommutant S).pow_mem hh_mem n) _
    let hB : Subalgebra.CommBicommutant hS := ⟨h, hh_mem⟩
    let fB : Subalgebra.CommBicommutant hS := ⟨fordSqrt h, hford_mem_B⟩
    have hf_spec : ((z.re / √C : ℝ) : ℂ) ∈ spectrum ℂ fB := by
      rw [Subalgebra.CommBicommutant.spectrum_eq]
      exact hford_mem
    obtain ⟨χ, hχ⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hf_spec
    have hχ_cont : Continuous χ := map_continuous χ
    have hsum_B : HasSum (fun n : ℕ ↦ fordCoeff n • hB ^ n) fB := by
      have hnorm_sum : Summable (fun n : ℕ ↦ ‖fordCoeff n • hB ^ n‖) :=
        (summable_norm_fordSqrt_term hr).congr fun n ↦ rfl
      have hval : ∀ n : ℕ, (∑ k ∈ Finset.range n, fordCoeff k • hB ^ k).val =
          ∑ k ∈ Finset.range n, fordCoeff k • h ^ k := by
        intro n
        induction n with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, Subalgebra.CommBicommutant.val_add, ih,
            Finset.sum_range_succ]
          rfl
      have ht1 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, fordCoeff n • hB ^ n) atTop
          (𝓝 fB) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have ht0 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, fordCoeff n • h ^ n) atTop
            (𝓝 (fordSqrt h)) := by
          rw [fordSqrt_def]
          exact (summable_fordSqrt_term hr).hasSum.tendsto_sum_nat
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht0 ε hε
        refine ⟨N, fun n hn ↦ ?_⟩
        change dist (∑ k ∈ Finset.range n, fordCoeff k • hB ^ k).val fB.val < ε
        rw [hval n]
        exact hN n hn
      exact (hasSum_iff_tendsto_nat_of_summable_norm hnorm_sum).mpr ht1
    have hχ_series : HasSum (fun n : ℕ ↦ (fordCoeff n : ℂ) * χ hB ^ n) (χ fB) := by
      let χRing : Subalgebra.CommBicommutant hS →+* ℂ :=
        { toFun := χ, map_one' := map_one χ, map_mul' := map_mul χ,
          map_zero' := map_zero χ, map_add' := map_add χ }
      have h1 := hsum_B.map χRing hχ_cont
      refine h1.congr_fun fun n ↦ ?_
      dsimp only [Function.comp_def, χRing, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [← Complex.coe_smul, map_smul, smul_eq_mul, map_pow]
    have hχ_h_norm : ‖χ hB‖ < 1 := by
      have hmem_h : χ hB ∈ spectrum ℂ h := by
        rw [← Subalgebra.CommBicommutant.spectrum_eq hB]
        exact WeakDual.CharacterSpace.mem_spectrum_iff_exists.mpr ⟨χ, rfl⟩
      have hle : (‖χ hB‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ h :=
        le_iSup_of_le (χ hB) (le_iSup_of_le (spectrum_subset_quasispectrum ℂ h hmem_h) le_rfl)
      have hlt' : (‖χ hB‖₊ : ℝ≥0∞) < 1 := hle.trans_lt hr
      exact_mod_cast ENNReal.coe_lt_one_iff.mp hlt'
    have hχ_h_real : (χ hB).im = 0 := by
      have hmem_h : χ hB ∈ spectrum ℂ h := by
        rw [← Subalgebra.CommBicommutant.spectrum_eq hB]
        exact WeakDual.CharacterSpace.mem_spectrum_iff_exists.mpr ⟨χ, rfl⟩
      have hh_sa : IsSelfAdjoint h :=
        (IsSelfAdjoint.one A).sub (IsSelfAdjoint.smul (star_trivial C⁻¹) hH.1)
      exact IsHermitianStarAlgebra.im_eq_zero_of_isSelfAdjoint hh_sa (χ hB) hmem_h
    set t : ℝ := (χ hB).re
    have ht_eq : χ hB = (t : ℂ) := Complex.ext rfl (by simpa using hχ_h_real)
    have ht_abs : |t| < 1 := by
      simpa only [ht_eq, Complex.norm_real, Real.norm_eq_abs] using hχ_h_norm
    have htail_sum :
        HasSum (fun k : ℕ ↦ (fordCoeff (k + 1) : ℂ) * (t : ℂ) ^ (k + 1)) (χ fB - 1) := by
      have h2 := (hasSum_nat_add_iff' 1).mpr (ht_eq ▸ hχ_series)
      simp only [Finset.sum_range_one, pow_zero, mul_one, fordCoeff_zero, Complex.ofReal_one] at h2
      exact h2
    have htail_bound : ‖χ fB - 1‖ < 1 := by
      have hnorm_sum : Summable (fun k : ℕ ↦ ‖(fordCoeff (k + 1) : ℂ) * (t : ℂ) ^ (k + 1)‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          (summable_abs_fordCoeff.comp_injective Nat.succ_injective)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
          Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg t) ht_abs.le)
      have hle_sum := norm_tsum_le_tsum_norm hnorm_sum
      rw [htail_sum.tsum_eq] at hle_sum
      have hterm0 : ‖(fordCoeff 1 : ℂ) * (t : ℂ) ^ 1‖ < -fordCoeff 1 := by
        simp only [fordCoeff_one, pow_one, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [ht_abs]
      have hterm_le : ∀ k : ℕ, ‖(fordCoeff (k + 1) : ℂ) * (t : ℂ) ^ (k + 1)‖ ≤
          -fordCoeff (k + 1) := by
        intro k
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_neg (fordCoeff_succ_neg k)]
        exact mul_le_of_le_one_right (neg_pos.mpr (fordCoeff_succ_neg k)).le
          (pow_le_one₀ (abs_nonneg t) ht_abs.le)
      have hstrict : (∑' k : ℕ, ‖(fordCoeff (k + 1) : ℂ) * (t : ℂ) ^ (k + 1)‖) <
          ∑' k : ℕ, -fordCoeff (k + 1) := by
        have hs1 := hnorm_sum.tsum_eq_zero_add
        have hcongr : ∀ k : ℕ, (fun n ↦ |fordCoeff n|) (k + 1) = -fordCoeff (k + 1) :=
          fun k ↦ abs_of_neg (fordCoeff_succ_neg k)
        have hs2 := ((summable_abs_fordCoeff.comp_injective Nat.succ_injective).congr
          hcongr).tsum_eq_zero_add
        have htail_le : (∑' k : ℕ, ‖(fordCoeff (k + 1 + 1) : ℂ) * (t : ℂ) ^ (k + 1 + 1)‖) ≤
            ∑' k : ℕ, -fordCoeff (k + 1 + 1) :=
          Summable.tsum_le_tsum (fun k ↦ hterm_le (k + 1))
            ((summable_nat_add_iff 1).mpr hnorm_sum)
            ((summable_nat_add_iff 1).mpr ((summable_abs_fordCoeff.comp_injective
              Nat.succ_injective).congr hcongr))
        linarith
      exact hle_sum.trans_lt (hstrict.trans_eq tsum_neg_fordCoeff_succ)
    have hsub_eq : χ fB - 1 = ((z.re / √C - 1 : ℝ) : ℂ) := by
      rw [hχ, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    rw [hsub_eq, Complex.norm_real, Real.norm_eq_abs, abs_lt] at htail_bound
    have hdiv_neg : z.re / √C < 0 := div_neg_of_neg_of_pos hlt (Real.sqrt_pos.mpr hC)
    linarith
  · exfalso; rw [heq] at hsq_pos; norm_num at hsq_pos
  · exact hgt

/-- **Uniqueness of the positive square root**: any element `w : A` satisfying `w * w = H` and
`∀ z ∈ spectrum ℂ w, z.im = 0 ∧ 0 < z.re` coincides with `posSqrt hH`. -/
theorem eq_posSqrt_of_sq_eq {H : A} (hH : H ∈ spectralPosCone A) {w : A} (hw_sq : w * w = H)
    (hw_pos : ∀ z ∈ spectrum ℂ w, z.im = 0 ∧ 0 < z.re) :
    w = posSqrt hH := by
  set y := posSqrt hH
  have hHw : Commute H w := by
    rw [← hw_sq]
    exact (Commute.refl w).mul_left (Commute.refl w)
  have hyw : Commute y w := commute_posSqrt_of_commute hH hHw
  set S : Set A := {y, w}
  have hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a := by
    rintro a (rfl | rfl) b (rfl | rfl)
    · rfl
    · exact hyw.eq
    · exact hyw.eq.symm
    · rfl
  let yB : Subalgebra.CommBicommutant hS := ⟨y, Subalgebra.subset_bicommutant hS (by simp [S])⟩
  let wB : Subalgebra.CommBicommutant hS := ⟨w, Subalgebra.subset_bicommutant hS (by simp [S])⟩
  have hunit_sum : IsUnit (y + w) := by
    have hunit_iff : IsUnit (y + w) ↔ IsUnit (yB + wB) :=
      (Subalgebra.CommBicommutant.isUnit_iff (yB + wB)).symm
    rw [hunit_iff, ← spectrum.zero_notMem_iff (R := ℂ)]
    intro h0
    obtain ⟨χ, hχ⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp h0
    have hy_mem : χ yB ∈ spectrum ℂ y := by
      rw [← Subalgebra.CommBicommutant.spectrum_eq yB]
      exact WeakDual.CharacterSpace.mem_spectrum_iff_exists.mpr ⟨χ, rfl⟩
    have hw_mem : χ wB ∈ spectrum ℂ w := by
      rw [← Subalgebra.CommBicommutant.spectrum_eq wB]
      exact WeakDual.CharacterSpace.mem_spectrum_iff_exists.mpr ⟨χ, rfl⟩
    have hy_re := ((mem_spectralPosCone_posSqrt hH).2 _ hy_mem).2
    have hw_re := (hw_pos _ hw_mem).2
    have hadd_re : (χ (yB + wB)).re = (χ yB).re + (χ wB).re := by
      rw [map_add, Complex.add_re]
    rw [hχ, Complex.zero_re] at hadd_re
    linarith
  have hdiff_mul : (w - y) * (y + w) = 0 := by
    calc (w - y) * (y + w) = w * y + w * w - y * y - y * w := by noncomm_ring
      _ = w * w - y * y := by rw [hyw.eq]; abel
      _ = 0 := by rw [hw_sq, posSqrt_mul_self hH, sub_self]
  exact sub_eq_zero.mp (hunit_sum.mul_left_eq_zero.mp hdiff_mul)

/-- Existence and uniqueness of the positive self-adjoint square root of any `H ∈ spectralPosCone A`
without `[ContinuousStar A]`. -/
theorem existsUnique_posSqrt {H : A} (hH : H ∈ spectralPosCone A) :
    ∃! w : A, IsSelfAdjoint w ∧ w ∈ spectralPosCone A ∧ w * w = H :=
  ⟨posSqrt hH, ⟨isSelfAdjoint_posSqrt hH, mem_spectralPosCone_posSqrt hH, posSqrt_mul_self hH⟩,
    fun _ ⟨_, hw_pos, hw_sq⟩ ↦ eq_posSqrt_of_sq_eq hH hw_sq hw_pos.2⟩

/-! ### Normal-modulo-radical equality of Pták and spectral radii -/

private lemma iSup_quasispectrum_eq_spectralRadius {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] (b : B) :
    (⨆ k ∈ quasispectrum ℂ b, (‖k‖₊ : ℝ≥0∞)) = spectralRadius ℂ b := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun k hk ↦ ?_
    rw [quasispectrum_eq_spectrum_union_zero] at hk
    rcases hk with hk | rfl
    · exact le_iSup_of_le k (le_iSup_of_le (spectrum_subset_quasispectrum ℂ b hk) le_rfl)
    · simp
  · exact iSup₂_le fun k hk ↦ le_iSup_of_le k (le_iSup_of_le hk le_rfl)

private lemma continuousStar_norm_bound {B : Type*} [NormedRing B] [StarRing B]
    [NormedAlgebra ℂ B] [ContinuousStar B] [StarModule ℂ B] :
    ∃ C : ℝ, 0 < C ∧ ∀ x : B, ‖star x‖ ≤ C * ‖x‖ := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (continuous_star.continuousAt (x := (0 : B))) 1 zero_lt_one
  refine ⟨2 / δ, by positivity, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set c : ℝ := (δ / 2) / ‖x‖
    have hc_pos : 0 < c := by positivity
    have hcx_norm : dist ((c : ℂ) • x) 0 < δ := by
      rw [dist_zero_right, Complex.coe_smul, norm_smul, Real.norm_of_nonneg hc_pos.le]
      simp only [c]
      rw [div_mul_cancel₀ _ hx_pos.ne']
      linarith
    have hstar_lt : ‖star ((c : ℂ) • x)‖ < 1 := by
      simpa only [star_zero, dist_zero_right] using hδ hcx_norm
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, Complex.coe_smul,
      norm_smul, Real.norm_of_nonneg hc_pos.le] at hstar_lt
    have h1 : c * ‖star x‖ ≤ 1 := hstar_lt.le
    calc ‖star x‖ = c⁻¹ * (c * ‖star x‖) := by rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
      _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_pos.le)
      _ = (2 / δ) * ‖x‖ := by rw [mul_one]; dsimp only [c]; field_simp

private lemma ptakRadius_eq_gelfandRadius_of_normal_with_continuousStar {B : Type*} [NormedRing B]
    [StarRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [ContinuousStar B] [StarModule ℂ B]
    [IsHermitianStarAlgebra B] {y : B} (hy : star y * y = y * star y) :
    ptakRadius y = gelfandRadius y := by
  refine le_antisymm ?_ ?_
  · have hpow_comm : Commute (star y) y := hy
    have hptak_pow : ∀ n : ℕ, ptakRadius (y ^ (2 ^ n)) = ptakRadius y ^ (2 ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ n _ =>
        have hsq_eq : star (y ^ (2 ^ (n + 1))) * (y ^ (2 ^ (n + 1))) =
            (star y * y) ^ (2 ^ (n + 1)) := by
          rw [star_pow, ← hpow_comm.mul_pow]
        have hp2 : ptakRadius (y ^ (2 ^ (n + 1))) ^ 2 = ptakRadius y ^ (2 * 2 ^ (n + 1)) := by
          have hsa_pow : IsSelfAdjoint ((star y * y) ^ (2 ^ (n + 1))) :=
            (IsSelfAdjoint.star_mul_self y).pow (2 ^ (n + 1))
          rw [sq_ptakRadius, hsq_eq, ← ptakRadius_eq_of_isSelfAdjoint hsa_pow]
          have hgr_pow : gelfandRadius ((star y * y) ^ (2 ^ (n + 1))) =
              gelfandRadius (star y * y) ^ (2 ^ (n + 1)) :=
            gelfandRadius_pow_of_ne_zero (star y * y) (pow_ne_zero _ two_ne_zero)
          have hbase : ENNReal.ofReal (gelfandRadius (star y * y)) =
              ENNReal.ofReal (ptakRadius y ^ 2) := by
            rw [← spectrum.spectralRadius_eq_gelfandRadius, ennreal_ofReal_sq_ptakRadius]
          have hbase_r : gelfandRadius (star y * y) = ptakRadius y ^ 2 :=
            (ENNReal.ofReal_eq_ofReal_iff (gelfandRadius_nonneg _) (sq_nonneg _)).mp hbase
          have h1 : ENNReal.ofReal (ptakRadius ((star y * y) ^ (2 ^ (n + 1)))) =
              ENNReal.ofReal (ptakRadius y ^ (2 * 2 ^ (n + 1))) := by
            rw [ennreal_ofReal_ptakRadius_of_isSelfAdjoint hsa_pow,
              spectrum.spectralRadius_eq_gelfandRadius, hgr_pow, hbase_r, ← pow_mul,
              mul_comm 2 (2 ^ (n + 1))]
          exact (ENNReal.ofReal_eq_ofReal_iff (ptakRadius_nonneg _)
            (pow_nonneg (ptakRadius_nonneg y) _)).mp h1
        rw [mul_comm 2 (2 ^ (n + 1)), pow_mul] at hp2
        exact (sq_eq_sq₀ (ptakRadius_nonneg _) (pow_nonneg (ptakRadius_nonneg y) _)).mp hp2
    obtain ⟨C, hC_pos, hC⟩ := continuousStar_norm_bound (B := B)
    have hbound : ∀ n : ℕ,
        ptakRadius y ≤ C ^ (((2 * (2 ^ n : ℕ) : ℕ) : ℝ)⁻¹) *
          ‖y ^ (2 ^ n)‖ ^ (((2 ^ n : ℕ) : ℝ)⁻¹) := by
      intro n
      set m : ℕ := 2 ^ n
      have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
      have hsq : ptakRadius y ^ (2 * m) ≤ C * ‖y ^ m‖ ^ 2 := by
        calc ptakRadius y ^ (2 * m)
            = (ptakRadius y ^ m) ^ 2 := by rw [mul_comm 2 m, pow_mul]
          _ = ptakRadius (y ^ m) ^ 2 := by rw [hptak_pow n]
          _ ≤ ‖star (y ^ m) * y ^ m‖ := sq_ptakRadius_le_norm_star_mul_self (y ^ m)
          _ ≤ ‖star (y ^ m)‖ * ‖y ^ m‖ := norm_mul_le _ _
          _ ≤ (C * ‖y ^ m‖) * ‖y ^ m‖ :=
                mul_le_mul_of_nonneg_right (hC (y ^ m)) (norm_nonneg _)
          _ = C * ‖y ^ m‖ ^ 2 := by ring
      calc ptakRadius y
          = (ptakRadius y ^ (2 * m)) ^ (((2 * m : ℕ) : ℝ)⁻¹) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (ptakRadius_nonneg y),
                mul_inv_cancel₀ h2m_pos.ne', Real.rpow_one]
        _ ≤ (C * ‖y ^ m‖ ^ 2) ^ (((2 * m : ℕ) : ℝ)⁻¹) :=
              Real.rpow_le_rpow (pow_nonneg (ptakRadius_nonneg y) _) hsq
                (inv_nonneg.mpr h2m_pos.le)
        _ = C ^ (((2 * m : ℕ) : ℝ)⁻¹) * (‖y ^ m‖ ^ 2) ^ (((2 * m : ℕ) : ℝ)⁻¹) :=
              Real.mul_rpow hC_pos.le (sq_nonneg _)
        _ = C ^ (((2 * m : ℕ) : ℝ)⁻¹) * ‖y ^ m‖ ^ (((m : ℕ) : ℝ)⁻¹) := by
              congr 1
              have hexp : ((2 : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ)⁻¹) = ((m : ℕ) : ℝ)⁻¹ := by
                push_cast; field_simp
              rw [← Real.rpow_natCast ‖y ^ m‖ 2, ← Real.rpow_mul (norm_nonneg _), hexp]
    have h2n : Tendsto (fun n : ℕ ↦ (2 ^ n : ℕ)) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have ht1 : Tendsto (fun n : ℕ ↦ C ^ (((2 * (2 ^ n : ℕ) : ℕ) : ℝ)⁻¹)) atTop (𝓝 1) := by
      have hexp : Tendsto (fun n : ℕ ↦ (((2 * (2 ^ n : ℕ) : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
        refine tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ?_)
        exact tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left _ two_pos) h2n
      have hcomp : Tendsto (fun n : ℕ ↦ C ^ (((2 * (2 ^ n : ℕ) : ℕ) : ℝ)⁻¹))
          atTop (𝓝 (C ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow hC_pos.ne').tendsto.comp hexp
      rwa [Real.rpow_zero] at hcomp
    have ht2 : Tendsto (fun n : ℕ ↦ ‖y ^ (2 ^ n)‖ ^ (((2 ^ n : ℕ) : ℝ)⁻¹)) atTop
        (𝓝 (gelfandRadius y)) := by
      have hcomp := (tendsto_gelfandRadius y).comp h2n
      simpa only [Function.comp_def, one_div] using hcomp
    simpa only [one_mul] using le_of_tendsto_of_tendsto tendsto_const_nhds (ht1.mul ht2)
      (.of_forall hbound)
  · have h1 := IsHermitianStarAlgebra.spectralRadius_le_ofReal_ptakRadius y
    rw [spectrum.spectralRadius_eq_gelfandRadius,
      ENNReal.ofReal_le_ofReal_iff (ptakRadius_nonneg y)] at h1
    exact h1

end PositiveSquareRoot

/-- **Normal-modulo-radical spectral radius coincidence**: if `x : A` in a unital Hermitian
complex Banach `⋆`-algebra satisfies `star x * x - x * star x ∈ Ring.jacobson A`, then
`ptakRadius x = gelfandRadius x` (`ENNReal.ofReal (ptakRadius x) = spectralRadius ℂ x`). -/
theorem ptakRadius_eq_gelfandRadius_of_star_mul_sub_mul_star_mem_jacobson {A : Type*}
    [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A]
    [IsHermitianStarAlgebra A] {x : A} (hx : star x * x - x * star x ∈ Ring.jacobson A) :
    ptakRadius x = gelfandRadius x := by
  set π := JacobsonQuotient.mkStarAlgHom (A := A)
  have hnorm : star (π x) * π x = π x * star (π x) := by
    rw [← map_star, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
    exact JacobsonQuotient.mkRingHom_eq_zero_iff.mpr hx
  have h1 := ptakRadius_eq_gelfandRadius_of_normal_with_continuousStar hnorm
  rw [JacobsonQuotient.ptakRadius_mkStarAlgHom] at h1
  have hr : ENNReal.ofReal (gelfandRadius (π x)) = ENNReal.ofReal (gelfandRadius x) := by
    rw [← spectrum.spectralRadius_eq_gelfandRadius, ← spectrum.spectralRadius_eq_gelfandRadius,
      ← iSup_quasispectrum_eq_spectralRadius (π x), ← iSup_quasispectrum_eq_spectralRadius x,
      JacobsonQuotient.coe_mkStarAlgHom, JacobsonQuotient.quasispectrum_mkRingHom_eq]
  rw [ENNReal.ofReal_eq_ofReal_iff (gelfandRadius_nonneg _) (gelfandRadius_nonneg _)] at hr
  exact h1.trans hr

theorem ennreal_ofReal_ptakRadius_of_star_mul_sub_mul_star_mem_jacobson {A : Type*}
    [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A]
    [IsHermitianStarAlgebra A] {x : A} (hx : star x * x - x * star x ∈ Ring.jacobson A) :
    ENNReal.ofReal (ptakRadius x) = spectralRadius ℂ x := by
  rw [ptakRadius_eq_gelfandRadius_of_star_mul_sub_mul_star_mem_jacobson hx,
    spectrum.spectralRadius_eq_gelfandRadius]

end StarAlgebra
end
