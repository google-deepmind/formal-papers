/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.NonSymmetricJohn
public import PaperLib.LinearAlgebra.SesquilinearForm.PosDef
public import PaperLib.RingTheory.DiscreteValuationRing.NonarchimedeanNorm.Basic

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Multiplicative Seminorm Distance, Hermitian Ellipsoids, and Submultiplicative Rays

Finite-dimensional seminorm comparison geometry, symmetric John ellipsoid inclusions, orthogonal
Hermitian ellipsoid approximations, basis-independent submultiplicative rays of complex norms
induced by additive non-Archimedean norms, bilinear submultiplicativity, and concrete witnesses on
`Fin 2 → ℂ`.

## Main declarations

* `Convex.IsAffineJohnPosition.subset_closedBall_sqrt_finrank_of_symm`,
  `Convex.exists_linearEquiv_isAffineJohnPosition_of_symm`: symmetric John ellipsoid inclusion.
* `Seminorm.IsDefinite`, `Seminorm.supDist`, `Seminorm.exists_pos_le_le`,
  `Seminorm.hermitianBasisForm`, `Seminorm.hermitianBasisSeminorm`,
  `Seminorm.exists_hermitian_seminorm_le`: multiplicative gap and Hermitian ellipsoid approximation.
* `Seminorm.nonarchRay`, `Seminorm.nonarchRay_le_sum_mul`, `Seminorm.le_nonarchRay`,
  `Seminorm.supDist_nonarchRay_le`, `Seminorm.nonarchRay_mul_le`,
  `Seminorm.exists_nonarchRay_mul_gt_of_neg`: submultiplicative ray of norms, Hermitian ray
  comparison, and bilinear submultiplicativity.
* `Seminorm.exists_isDefinite_and_not_isDefinite_finTwo`,
  `Seminorm.supDist_std_anisotropicDiagFinTwo`,
  `Seminorm.nonarchRay_l1SeminormFinTwo_apply`: concrete `[Nontrivial]` witnesses on `Fin 2 → ℂ`.

## References

* Siarhei Finski, *Geometry at the infinity of the space of positive metrics: test
  configurations, geodesic rays and chordal distances*, arXiv:2305.15300 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Module Set Topology
open scoped ComplexOrder InnerProductSpace NNReal Pointwise RealInnerProductSpace

/-! ### Section 1: Symmetric John Ellipsoid Bound -/

namespace Convex
section SymmetricJohn
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Symmetric John ellipsoid inclusion**: every centrally symmetric compact convex body `K` in
affine John position in `E` lies in `Metric.closedBall (0 : E) (Real.sqrt (Module.finrank ℝ E))`. -/
theorem IsAffineJohnPosition.subset_closedBall_sqrt_finrank_of_symm {K : Set E}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK : IsAffineJohnPosition K)
    (hK_symm : ∀ x ∈ K, -x ∈ K) :
    K ⊆ Metric.closedBall (0 : E) (Real.sqrt (Module.finrank ℝ E)) := by
  obtain ⟨_, u, c, hu, hc, hcsum, hid, _⟩ :=
    hK.exists_sum_rankOne_eq_id_and_sum_eq_zero hK_conv hK_comp
  intro x hx; rw [mem_closedBall_zero_iff]
  have hsq : ‖x‖ ^ 2 = ∑ i, c i * ⟪x, u i⟫_ℝ ^ 2 := by
    have h := congrArg (fun A : E →L[ℝ] E ↦ ⟪x, A x⟫_ℝ) hid
    simp only [_root_.sum_apply, _root_.smul_apply, rankOne_apply, ContinuousLinearMap.id_apply,
      inner_sum, inner_smul_right, real_inner_self_eq_norm_sq] at h
    exact h.symm.trans (Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (u i) x]; ring)
  have hneg (i) : -1 ≤ ⟪x, u i⟫_ℝ :=
    neg_le.mp (by simpa [inner_neg_left] using (hu i).2 (-x) (hK_symm x hx))
  have hbd : ∑ i, c i * ⟪x, u i⟫_ℝ ^ 2 ≤ ∑ i, c i := Finset.sum_le_sum fun i _ ↦
    mul_le_of_le_one_right (hc i).le ((sq_abs _).symm.trans_le
      (pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨hneg i, (hu i).2 x hx⟩)))
  exact Real.le_sqrt_of_sq_le (hsq.le.trans (hbd.trans_eq hcsum))

/-- Every centrally symmetric compact convex body `K` with nonempty interior in `E` can be placed
into affine John position by a linear equivalence `T : E ≃ₗ[ℝ] E`. -/
theorem exists_linearEquiv_isAffineJohnPosition_of_symm {K : Set E}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_int : (interior K).Nonempty)
    (hK_symm : ∀ x ∈ K, -x ∈ K) : ∃ T : E ≃ₗ[ℝ] E, IsAffineJohnPosition (T '' K) := by
  obtain ⟨e, he⟩ := exists_affineEquiv_isAffineJohnPosition hK_comp hK_int
  have he_eq (z : E) : e z = e.linear z + e 0 := by
    simpa [vadd_eq_add, add_comm] using e.map_vadd 0 z
  have hes_eq (z : E) : e.symm z = e.linear.symm z + e.symm 0 := by
    simpa [vadd_eq_add, add_comm] using e.symm.map_vadd 0 z
  refine ⟨e.linear, ⟨fun y hy ↦ ?_, fun S v hmaps ↦ ?_⟩⟩
  · obtain ⟨x₁, hx₁, hxy₁⟩ := he.closedBall_subset hy
    obtain ⟨x₂, hx₂, hxy₂⟩ :=
      he.closedBall_subset (by simpa [mem_closedBall_zero_iff] using hy : -y ∈ _)
    have hmid : e.linear.symm y = (1 / 2 : ℝ) • e.symm y + (1 / 2 : ℝ) • (-e.symm (-y)) := by
      rw [hes_eq y, hes_eq (-y), map_neg]; module
    exact ⟨e.linear.symm y, hmid ▸ hK_conv (by simpa [← hxy₁] using hx₁)
      (hK_symm _ (by simpa [← hxy₂] using hx₂)) (by norm_num) (by norm_num) (by norm_num),
      e.linear.apply_symm_apply y⟩
  · exact he.abs_det_le_one (v := v + e 0) fun x hx ↦
      let ⟨z, hz, hzx⟩ := hmaps hx; ⟨z, hz, by rw [he_eq z, hzx, add_assoc]⟩

end SymmetricJohn
end Convex

/-! ### Section 2: Definite Seminorms, Multiplicative Gap, and Ellipsoid Comparison -/

namespace Seminorm

section InfHelpers

private lemma mul_sInf_le_of_forall {S : Set ℝ} (hS : S.Nonempty) {a b : ℝ} (ha : 0 ≤ a)
    (hle : ∀ r ∈ S, b ≤ a * r) : b ≤ a * sInf S := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain ⟨r₀, hr₀⟩ := hS; simpa using hle r₀ hr₀
  · rw [← div_le_iff₀' ha_pos]; exact le_csInf hS fun r hr ↦ (div_le_iff₀' ha_pos).mpr (hle r hr)

private lemma sInf_add_sInf_le {S₁ S₂ : Set ℝ} (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) {b : ℝ}
    (hle : ∀ r₁ ∈ S₁, ∀ r₂ ∈ S₂, b ≤ r₁ + r₂) : b ≤ sInf S₁ + sInf S₂ := by
  have h : b - sInf S₁ ≤ sInf S₂ := le_csInf h₂ fun r₂ hr₂ ↦ sub_le_iff_le_add'.mpr
    (sub_le_iff_le_add.mp (le_csInf h₁ fun r₁ hr₁ ↦ sub_le_iff_le_add.mpr (hle r₁ hr₁ r₂ hr₂)))
  linarith

private lemma mul_sInf_mul_sInf_le {S₁ S₂ : Set ℝ} (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty)
    (hnn₁ : ∀ r ∈ S₁, 0 ≤ r) (hnn₂ : ∀ r ∈ S₂, 0 ≤ r) {C b : ℝ} (hC : 0 ≤ C)
    (hle : ∀ r₁ ∈ S₁, ∀ r₂ ∈ S₂, b ≤ C * r₁ * r₂) : b ≤ C * sInf S₁ * sInf S₂ :=
  mul_sInf_le_of_forall h₂ (mul_nonneg hC (Real.sInf_nonneg hnn₁)) fun r₂ hr₂ ↦
    (mul_sInf_le_of_forall h₁ (mul_nonneg hC (hnn₂ r₂ hr₂)) fun r₁ hr₁ ↦
      (hle r₁ hr₁ r₂ hr₂).trans_eq (by ring)).trans_eq (by ring)

private lemma sqrt_sum_sq_le_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) : Real.sqrt (∑ i ∈ s, g i ^ 2) ≤ ∑ i ∈ s, g i := by
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg hg, ?_⟩; classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hga := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ i ∈ s, 0 ≤ g i := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum := Finset.sum_nonneg hgs; nlinarith [ih hgs]

private lemma seminorm_sum_le {𝕜 V ι : Type*} [SeminormedRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (N : Seminorm 𝕜 V) (s : Finset ι) (f : ι → V) : N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical exact Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) s f

private lemma abs_seminorm_sub_le {𝕜 V : Type*} [SeminormedRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (N : Seminorm 𝕜 V) (x y : V) : |N x - N y| ≤ N (x - y) :=
  abs_sub_le_iff.mpr ⟨by simpa using map_add_le_add N (x - y) y, by
    have h := map_add_le_add N (y - x) x
    rw [sub_add_cancel, ← neg_sub x y, map_neg_eq_map] at h; linarith⟩

end InfHelpers

section Definite
variable {𝕜 V : Type*} [SeminormedRing 𝕜] [AddGroup V] [SMul 𝕜 V]

/-- A seminorm `N` is **definite** if `N v = 0` implies `v = 0`. -/
@[expose] def IsDefinite (N : Seminorm 𝕜 V) : Prop := ∀ v, N v = 0 → v = 0

/-- Definitional unfolding of `Seminorm.IsDefinite`. -/
theorem isDefinite_def (N : Seminorm 𝕜 V) : N.IsDefinite ↔ ∀ v, N v = 0 → v = 0 := Iff.rfl

/-- Characterization of `Seminorm.IsDefinite`. -/
@[simp, grind =]
theorem isDefinite_iff (N : Seminorm 𝕜 V) : N.IsDefinite ↔ ∀ v, N v = 0 → v = 0 := Iff.rfl

/-- A definite seminorm is strictly positive on every nonzero vector. -/
theorem IsDefinite.pos_of_ne_zero {N : Seminorm 𝕜 V} (hN : N.IsDefinite) {v : V} (hv : v ≠ 0) :
    0 < N v := lt_of_le_of_ne (apply_nonneg N v) fun hz ↦ hv (hN v hz.symm)

/-- A definite seminorm is nonzero on every nonzero vector. -/
theorem IsDefinite.ne_zero_of_ne_zero {N : Seminorm 𝕜 V} (hN : N.IsDefinite) {v : V}
    (hv : v ≠ 0) : N v ≠ 0 := (hN.pos_of_ne_zero hv).ne'

end Definite

section DefiniteModule
variable {𝕜 V : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- For a definite seminorm `N`, `N v = 0` holds if and only if `v = 0`. -/
theorem IsDefinite.eq_zero_iff {N : Seminorm 𝕜 V} (hN : N.IsDefinite) {v : V} :
    N v = 0 ↔ v = 0 := ⟨hN v, fun hv ↦ by simp [hv]⟩

/-- Scaling a definite seminorm by a strictly positive scalar preserves definiteness. -/
theorem IsDefinite.smul_of_pos {N : Seminorm 𝕜 V} (hN : N.IsDefinite) {c : ℝ≥0} (hc : 0 < c) :
    (c • N).IsDefinite := fun v hv ↦ by
  rw [smul_apply, NNReal.smul_def, smul_eq_mul, mul_eq_zero] at hv
  exact hN v (hv.resolve_left (NNReal.coe_ne_zero.mpr hc.ne'))

end DefiniteModule

/-- The ambient norm seminorm `normSeminorm 𝕜 E` on any normed space is definite. -/
theorem isDefinite_normSeminorm (𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] : (normSeminorm 𝕜 E).IsDefinite := fun _ hv ↦ norm_eq_zero.mp hv

section SupDistBasic
variable {𝕜 V : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The **multiplicative gap** `supDist N₀ N₁` between two seminorms `N₀, N₁ : Seminorm 𝕜 V`. -/
@[expose] noncomputable def supDist (N₀ N₁ : Seminorm 𝕜 V) : ℝ :=
  sSup {r : ℝ | ∃ v : V, v ≠ 0 ∧ r = |Real.log (N₁ v / N₀ v)|}

/-- Definitional unfolding of `Seminorm.supDist`. -/
theorem supDist_def (N₀ N₁ : Seminorm 𝕜 V) :
    supDist N₀ N₁ = sSup {r : ℝ | ∃ v : V, v ≠ 0 ∧ r = |Real.log (N₁ v / N₀ v)|} := rfl

/-- `supDist N₀ N₁` is always nonnegative. -/
theorem supDist_nonneg (N₀ N₁ : Seminorm 𝕜 V) : 0 ≤ supDist N₀ N₁ :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _

/-- The multiplicative gap from a seminorm to itself vanishes. -/
@[simp] theorem supDist_self (N : Seminorm 𝕜 V) : supDist N N = 0 :=
  le_antisymm (Real.sSup_le (fun _ ⟨v, _, hr⟩ ↦ hr ▸ by by_cases hv : N v = 0 <;> simp [hv])
    le_rfl) (supDist_nonneg N N)

/-- Symmetry of the multiplicative gap: `supDist N₀ N₁ = supDist N₁ N₀`. -/
theorem supDist_comm (N₀ N₁ : Seminorm 𝕜 V) : supDist N₀ N₁ = supDist N₁ N₀ := by
  refine congrArg sSup (Set.ext fun r ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ ?_)
  by_cases h0 : N₀ v = 0
  · simp [h0]
  · by_cases h1 : N₁ v = 0
    · simp [h1]
    · rw [Real.log_div h1 h0, Real.log_div h0 h1, ← neg_sub, abs_neg]

end SupDistBasic

section SupDistFiniteDim
variable {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]

private lemma exists_pos_le_le_finFun (N : Seminorm 𝕜 V) (hN : N.IsDefinite) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ v : V,
      c * ‖(Module.finBasis 𝕜 V).equivFun v‖ ≤ N v ∧
        N v ≤ C * ‖(Module.finBasis 𝕜 V).equivFun v‖ := by
  let b := Module.finBasis 𝕜 V; let e := b.equivFun; let C : ℝ := (∑ i, N (b i)) + 1
  have hC_pos : 0 < C :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ apply_nonneg N (b i)) one_pos
  have hupper (v : V) : N v ≤ C * ‖e v‖ := calc
    N v = N (∑ i, e v i • b i) := by simp_rw [e, Module.Basis.equivFun_apply, b.sum_repr v]
      _ ≤ ∑ i, N (e v i • b i) := seminorm_sum_le N Finset.univ _
      _ = ∑ i, ‖e v i‖ * N (b i) := Finset.sum_congr rfl fun _ _ ↦ map_smul_eq_mul N _ _
      _ ≤ ∑ i, ‖e v‖ * N (b i) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (norm_le_pi_norm (e v) i) (apply_nonneg N (b i))
      _ ≤ C * ‖e v‖ := by
        rw [← Finset.mul_sum, mul_comm]
        exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨1, C, one_pos, hC_pos, fun v ↦ ⟨by rw [Subsingleton.elim v 0]; simp, hupper v⟩⟩
  · have hn_pos : 0 < Module.finrank 𝕜 V := Module.finrank_pos
    let f : (Fin (Module.finrank 𝕜 V) → 𝕜) → ℝ := fun x ↦ N (e.symm x)
    have hcont : Continuous f := (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C hC_pos.le]
      exact (abs_seminorm_sub_le N _ _).trans
        (by rw [← map_sub]; simpa using hupper (e.symm (x - y)))).continuous
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      (isCompact_sphere (0 : Fin (Module.finrank 𝕜 V) → 𝕜) 1).exists_isMinOn
        ⟨Pi.single ⟨0, hn_pos⟩ 1, by simp [Pi.norm_single]⟩ hcont.continuousOn
    have hx₀_ne : e.symm x₀ ≠ 0 := fun h ↦ by
      have hn : ‖x₀‖ = 1 := mem_sphere_zero_iff_norm.mp hx₀_mem
      have : x₀ = 0 := by simpa using congrArg e h
      rw [this, norm_zero] at hn; norm_num at hn
    refine ⟨f x₀, C, hN.pos_of_ne_zero hx₀_ne, hC_pos, fun v ↦ ⟨?_, hupper v⟩⟩
    by_cases hv : v = 0
    · subst hv; simp
    · have hev_pos : 0 < ‖e v‖ := norm_pos_iff.mpr (e.map_ne_zero_iff.mpr hv)
      have hmin : f x₀ ≤ f (((‖e v‖ : 𝕜)⁻¹) • e v) := hx₀_min (by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, RCLike.norm_of_nonneg hev_pos.le,
          inv_mul_cancel₀ hev_pos.ne'])
      have hfu : f (((‖e v‖ : 𝕜)⁻¹) • e v) = N v / ‖e v‖ := by
        change N (e.symm (((‖e v‖ : 𝕜)⁻¹) • e v)) = N v / ‖e v‖
        rw [map_smul, e.symm_apply_apply, map_smul_eq_mul, norm_inv,
          RCLike.norm_of_nonneg hev_pos.le, inv_mul_eq_div]
      exact (le_div_iff₀ hev_pos).mp (hmin.trans_eq hfu)

/-- **Finite-dimensional norm equivalence**: any two definite seminorms on `V` are comparable
up to positive constants. -/
theorem exists_pos_le_le {N₀ N₁ : Seminorm 𝕜 V} (h₀ : N₀.IsDefinite) (h₁ : N₁.IsDefinite) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ v : V, c * N₀ v ≤ N₁ v ∧ N₁ v ≤ C * N₀ v := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hle₀⟩ := exists_pos_le_le_finFun N₀ h₀
  obtain ⟨c₁, C₁, hc₁, hC₁, hle₁⟩ := exists_pos_le_le_finFun N₁ h₁
  refine ⟨c₁ / C₀, C₁ / c₀, div_pos hc₁ hC₀, div_pos hC₁ hc₀, fun v ↦
    ⟨((mul_le_mul_of_nonneg_left (hle₀ v).2 (div_pos hc₁ hC₀).le).trans_eq
      (by field_simp)).trans (hle₁ v).1,
     (hle₁ v).2.trans ((by field_simp : C₁ * ‖(Module.finBasis 𝕜 V).equivFun v‖ =
       (C₁ / c₀) * (c₀ * ‖(Module.finBasis 𝕜 V).equivFun v‖)).le.trans
       (mul_le_mul_of_nonneg_left (hle₀ v).1 (div_pos hC₁ hc₀).le))⟩⟩

/-- The ratio set defining `supDist N₀ N₁` is bounded above for definite finite-dimensional
seminorms. -/
theorem bddAbove_supDist_set {N₀ N₁ : Seminorm 𝕜 V} (h₀ : N₀.IsDefinite) (h₁ : N₁.IsDefinite) :
    BddAbove {r : ℝ | ∃ v : V, v ≠ 0 ∧ r = |Real.log (N₁ v / N₀ v)|} := by
  obtain ⟨c, C, hc, _, hle⟩ := exists_pos_le_le h₀ h₁
  refine ⟨max |Real.log c| |Real.log C|, fun r ⟨v, hv, hr⟩ ↦ ?_⟩; subst hr
  have hn0 := h₀.pos_of_ne_zero hv
  have hlo := Real.log_le_log hc ((le_div_iff₀ hn0).mpr (hle v).1)
  have hhi := Real.log_le_log (div_pos (h₁.pos_of_ne_zero hv) hn0) ((div_le_iff₀ hn0).mpr (hle v).2)
  exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log C|],
    by linarith [le_abs_self (Real.log C), le_max_right |Real.log c| |Real.log C|]⟩

/-- Upper multiplicative comparison `N₁ v ≤ Real.exp (supDist N₀ N₁) * N₀ v`. -/
theorem le_exp_supDist_mul {N₀ N₁ : Seminorm 𝕜 V} (h₀ : N₀.IsDefinite) (h₁ : N₁.IsDefinite)
    (v : V) : N₁ v ≤ Real.exp (supDist N₀ N₁) * N₀ v := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hn0 := h₀.pos_of_ne_zero hv
    exact (div_le_iff₀ hn0).mp ((Real.exp_log (div_pos (h₁.pos_of_ne_zero hv) hn0)).symm.trans_le
      (Real.exp_le_exp.mpr (abs_le.mp (le_csSup (bddAbove_supDist_set h₀ h₁) ⟨v, hv, rfl⟩)).2))

/-- Lower multiplicative comparison `Real.exp (-supDist N₀ N₁) * N₀ v ≤ N₁ v`. -/
theorem exp_neg_supDist_mul_le {N₀ N₁ : Seminorm 𝕜 V} (h₀ : N₀.IsDefinite) (h₁ : N₁.IsDefinite)
    (v : V) : Real.exp (-supDist N₀ N₁) * N₀ v ≤ N₁ v := by
  have h := le_exp_supDist_mul h₁ h₀ v; rw [supDist_comm N₁ N₀] at h
  have h2 := mul_le_mul_of_nonneg_left h (Real.exp_pos (-supDist N₀ N₁)).le
  rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h2

/-- Characterization of `supDist N₀ N₁ ≤ C` (`0 ≤ C`) as two-sided exponential comparison. -/
theorem supDist_le_iff {N₀ N₁ : Seminorm 𝕜 V} (h₀ : N₀.IsDefinite) (h₁ : N₁.IsDefinite)
    {C : ℝ} (hC : 0 ≤ C) : supDist N₀ N₁ ≤ C ↔
      ∀ v : V, Real.exp (-C) * N₀ v ≤ N₁ v ∧ N₁ v ≤ Real.exp C * N₀ v := by
  refine ⟨fun h v ↦ ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg h))
      (apply_nonneg N₀ v)).trans (exp_neg_supDist_mul_le h₀ h₁ v),
    (le_exp_supDist_mul h₀ h₁ v).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (apply_nonneg N₀ v))⟩, fun h ↦ ?_⟩
  rcases subsingleton_or_nontrivial V with hV | hV
  · have hempty : {r : ℝ | ∃ v : V, v ≠ 0 ∧ r = |Real.log (N₁ v / N₀ v)|} = ∅ := by
      ext r; simp [Subsingleton.elim _ (0 : V)]
    rw [supDist_def, hempty, Real.sSup_empty]; exact hC
  · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    refine csSup_le ⟨|Real.log (N₁ v₀ / N₀ v₀)|, v₀, hv₀, rfl⟩ fun r ⟨v, hv, hr⟩ ↦ hr ▸ ?_
    have hn0 := h₀.pos_of_ne_zero hv; have hn1 := h₁.pos_of_ne_zero hv
    exact abs_le.mpr
      ⟨by simpa [Real.log_exp] using
          Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ hn0).mpr (h v).1),
       by simpa [Real.log_exp] using
          Real.log_le_log (div_pos hn1 hn0) ((div_le_iff₀ hn0).mpr (h v).2)⟩

/-- Triangle inequality for `supDist` on definite finite-dimensional seminorms. -/
theorem supDist_triangle {N₀ N₁ N₂ : Seminorm 𝕜 V} (h₀ : N₀.IsDefinite) (h₁ : N₁.IsDefinite)
    (h₂ : N₂.IsDefinite) : supDist N₀ N₂ ≤ supDist N₀ N₁ + supDist N₁ N₂ :=
  (supDist_le_iff h₀ h₂ (add_nonneg (supDist_nonneg N₀ N₁) (supDist_nonneg N₁ N₂))).mpr fun v ↦
    ⟨by rw [neg_add, Real.exp_add, mul_comm (Real.exp (-supDist N₀ N₁)), mul_assoc]
        exact (mul_le_mul_of_nonneg_left (exp_neg_supDist_mul_le h₀ h₁ v)
          (Real.exp_pos _).le).trans (exp_neg_supDist_mul_le h₁ h₂ v),
     (le_exp_supDist_mul h₁ h₂ v).trans (mul_le_mul_of_nonneg_left
        (le_exp_supDist_mul h₀ h₁ v) (Real.exp_pos _).le) |>.trans_eq (by rw [Real.exp_add]; ring)⟩

/-- Definiteness of the multiplicative metric: `supDist N₀ N₁ = 0 ↔ N₀ = N₁`. -/
theorem supDist_eq_zero_iff {N₀ N₁ : Seminorm 𝕜 V} (h₀ : N₀.IsDefinite) (h₁ : N₁.IsDefinite) :
    supDist N₀ N₁ = 0 ↔ N₀ = N₁ :=
  ⟨fun hz ↦ ext fun v ↦ le_antisymm (by simpa [hz] using exp_neg_supDist_mul_le h₀ h₁ v)
      (by simpa [hz] using le_exp_supDist_mul h₀ h₁ v), fun heq ↦ by subst heq; simp⟩

end SupDistFiniteDim

/-! ### Section 3: Orthogonal-Basis Hermitian Forms and John Ellipsoid Comparison -/

section HermitianEllipsoid
section BasisForm
variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]

/-- The diagonal Hermitian sesquilinear form on `V` making a finite basis `b` orthogonal with
basis norms `|w i|`. -/
@[expose] def hermitianBasisForm (b : Module.Basis ι ℂ V) (w : ι → ℝ) : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun x y ↦ ∑ i : ι, ((w i ^ 2 : ℝ) : ℂ) * star (b.repr x i) * b.repr y i)
    (fun _ _ _ ↦ by simp only [map_add, FunLike.coe_add, Pi.add_apply, star_add,
      ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by simp only [LinearEquiv.map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      star_mul, starRingEnd_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by simp only [map_add, FunLike.coe_add, Pi.add_apply,
      ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by simp only [LinearEquiv.map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Evaluation formula for `Seminorm.hermitianBasisForm`. -/
@[simp, grind =]
theorem hermitianBasisForm_apply (b : Module.Basis ι ℂ V) (w : ι → ℝ) (x y : V) :
    hermitianBasisForm b w x y =
      ∑ i : ι, ((w i ^ 2 : ℝ) : ℂ) * star (b.repr x i) * b.repr y i := rfl

private lemma hermitianBasis_diag_eq (b : Module.Basis ι ℂ V) (w : ι → ℝ) (x : V) :
    hermitianBasisForm b w x x = ((∑ i : ι, (w i * ‖b.repr x i‖) ^ 2 : ℝ) : ℂ) := by
  rw [hermitianBasisForm_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_assoc, Complex.star_def, Complex.conj_mul']; push_cast; ring

/-- `hermitianBasisForm b w` is always positive semidefinite. -/
theorem isPosSemidef_hermitianBasisForm (b : Module.Basis ι ℂ V) (w : ι → ℝ) :
    (hermitianBasisForm b w).IsPosSemidef where
  isSymm := ⟨fun _ _ ↦ by
    simp only [hermitianBasisForm_apply, starRingEnd_apply, map_sum, star_mul, star_star]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.star_def, Complex.conj_ofReal]; ring⟩
  isNonneg := ⟨fun x ↦ by
    rw [hermitianBasis_diag_eq]
    exact RCLike.ofReal_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩

/-- `hermitianBasisForm b w` is positive definite whenever all basis weights `w i` are nonzero. -/
theorem isPosDef_hermitianBasisForm (b : Module.Basis ι ℂ V) {w : ι → ℝ} (hw : ∀ i, w i ≠ 0) :
    (hermitianBasisForm b w).IsPosDef := by
  refine LinearMap.isPosDef_iff_isPosSemidef_and_eq_zero.mpr
    ⟨isPosSemidef_hermitianBasisForm b w, fun x hx ↦ ?_⟩
  rw [hermitianBasis_diag_eq, Complex.ofReal_eq_zero] at hx
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hx
  exact b.repr.injective (Finsupp.ext fun i ↦ by
    simpa using norm_eq_zero.mp
      ((mul_eq_zero.mp (sq_eq_zero_iff.mp (hzero i (Finset.mem_univ i)))).resolve_left (hw i)))

/-- The orthogonal-basis Hermitian seminorm on `V` associated with `b` and weights `w`. -/
@[expose] def hermitianBasisSeminorm (b : Module.Basis ι ℂ V) (w : ι → ℝ) : Seminorm ℂ V :=
  (isPosSemidef_hermitianBasisForm b w).sesqSeminorm

/-- Definitional unfolding of `Seminorm.hermitianBasisSeminorm`. -/
theorem hermitianBasisSeminorm_def (b : Module.Basis ι ℂ V) (w : ι → ℝ) :
    hermitianBasisSeminorm b w = (isPosSemidef_hermitianBasisForm b w).sesqSeminorm := rfl

/-- Pointwise evaluation formula for `Seminorm.hermitianBasisSeminorm`. -/
@[simp, grind =]
theorem hermitianBasisSeminorm_apply (b : Module.Basis ι ℂ V) (w : ι → ℝ) (x : V) :
    hermitianBasisSeminorm b w x = Real.sqrt (∑ i : ι, (w i * ‖b.repr x i‖) ^ 2) := by
  rw [hermitianBasisSeminorm_def, LinearMap.IsPosSemidef.sesqSeminorm_apply,
    hermitianBasis_diag_eq, RCLike.re_to_complex, Complex.ofReal_re]

/-- Squared evaluation formula for `Seminorm.hermitianBasisSeminorm`. -/
theorem hermitianBasisSeminorm_sq (b : Module.Basis ι ℂ V) (w : ι → ℝ) (x : V) :
    hermitianBasisSeminorm b w x ^ 2 = ∑ i : ι, (w i * ‖b.repr x i‖) ^ 2 := by
  rw [hermitianBasisSeminorm_apply, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Evaluation of `hermitianBasisSeminorm b w` on a basis vector `b i` when `0 ≤ w i`. -/
theorem hermitianBasisSeminorm_apply_basis (b : Module.Basis ι ℂ V) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (i : ι) : hermitianBasisSeminorm b w (b i) = w i := by
  classical
  rw [hermitianBasisSeminorm_apply, Finset.sum_eq_single i]
  · simp [Real.sqrt_sq (hw i)]
  · intro j _ hji; simp [b.repr_self, Ne.symm hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- `hermitianBasisSeminorm b w` is definite whenever all basis weights `w i` are nonzero. -/
theorem isDefinite_hermitianBasisSeminorm (b : Module.Basis ι ℂ V) {w : ι → ℝ} (hw : ∀ i, w i ≠ 0) :
    (hermitianBasisSeminorm b w).IsDefinite := fun _ hx ↦
  (isPosSemidef_hermitianBasisForm b w).sesqSeminorm_eq_zero_iff_eq_zero_of_isPosDef
    (isPosDef_hermitianBasisForm b hw) |>.mp hx

end BasisForm

private theorem exists_real_john_norm_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (p : Seminorm ℝ E) (hp : p.IsDefinite) :
    ∃ T : E ≃ₗ[ℝ] E, ∀ x : E, p x ≤ ‖T x‖ ∧ ‖T x‖ ≤ Real.sqrt (Module.finrank ℝ E) * p x := by
  obtain ⟨c, C, hc, hC, hle⟩ := exists_pos_le_le hp (isDefinite_normSeminorm ℝ E)
  let K : Set E := {x : E | p x ≤ 1}
  have hK_conv : Convex ℝ K := fun x hx y hy a b ha hb hab ↦
    (map_add_le_add p _ _).trans <| by
      simp only [map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      nlinarith [show p x ≤ 1 from hx, show p y ≤ 1 from hy]
  have hK_closed : IsClosed K := isClosed_le ((LipschitzWith.of_dist_le_mul (K := (1 / c).toNNReal)
    fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal (1 / c) (by positivity),
        one_div, inv_mul_eq_div]
      exact (abs_seminorm_sub_le p x y).trans ((le_div_iff₀' hc).mpr (hle (x - y)).1)).continuous)
    continuous_const
  have hK_bdd : Bornology.IsBounded K := (isBounded_iff_subset_closedBall (0 : E)).mpr
    ⟨C, fun x hx ↦ mem_closedBall_zero_iff.mpr ((hle x).2.trans (mul_le_of_le_one_right hC.le hx))⟩
  have hK_int : (interior K).Nonempty := ⟨0, mem_interior.mpr ⟨Metric.ball (0 : E) c, fun x hx ↦
    le_of_mul_le_mul_left ((hle x).1.trans ((mem_ball_zero_iff.mp hx).le.trans (mul_one c).ge)) hc,
    isOpen_ball, Metric.mem_ball_self hc⟩⟩
  have hK_symm : ∀ x ∈ K, -x ∈ K := fun x hx ↦ by simpa [K] using hx
  have hK_comp : IsCompact K := isCompact_of_isClosed_isBounded hK_closed hK_bdd
  obtain ⟨T, hT_john⟩ :=
    Convex.exists_linearEquiv_isAffineJohnPosition_of_symm hK_conv hK_comp hK_int hK_symm
  have hTK_sub := hT_john.subset_closedBall_sqrt_finrank_of_symm
    (hK_conv.linear_image T.toLinearMap)
    (hK_comp.image T.toLinearMap.continuous_of_finiteDimensional)
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, hK_symm x hx, map_neg T x⟩)
  refine ⟨T, fun x ↦ ⟨?_, ?_⟩⟩
  · by_cases hx : x = 0
    · subst hx; simp
    · have hTx : 0 < ‖T x‖ := norm_pos_iff.mpr (T.map_ne_zero_iff.mpr hx)
      obtain ⟨y, hyK, hy_eq⟩ := hT_john.closedBall_subset (mem_closedBall_zero_iff.mpr (by
        rw [norm_smul (‖T x‖⁻¹ : ℝ) (T x), Real.norm_of_nonneg (inv_nonneg.mpr hTx.le),
          inv_mul_cancel₀ hTx.ne']))
      have hy_val : y = ‖T x‖⁻¹ • x := T.injective (by rw [hy_eq, map_smul])
      change p y ≤ 1 at hyK
      rwa [hy_val, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hTx.le),
        inv_mul_le_iff₀ hTx, mul_one] at hyK
  · by_cases hx : x = 0
    · subst hx; simp
    · have hpx : 0 < p x := hp.pos_of_ne_zero hx
      have hxK : (p x)⁻¹ • x ∈ K := by
        change p ((p x)⁻¹ • x) ≤ 1
        rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpx.le), inv_mul_cancel₀ hpx.ne']
      have hmem := mem_closedBall_zero_iff.mp (hTK_sub ⟨_, hxK, rfl⟩)
      rwa [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpx.le),
        inv_mul_le_iff₀ hpx, mul_comm] at hmem

private noncomputable def complexifyInnerForm {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Ψ : V ≃ₗ[ℝ] E) : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
  let g (u v : V) : ℝ := ⟪Ψ u, Ψ v⟫_ℝ
  let raw (u v : V) : ℂ := ((g u v + g ((Complex.I : ℂ) • u) ((Complex.I : ℂ) • v) : ℝ) : ℂ) +
    Complex.I * ((g ((Complex.I : ℂ) • u) v - g u ((Complex.I : ℂ) • v) : ℝ) : ℂ)
  have hII (u : V) : (Complex.I : ℂ) • ((Complex.I : ℂ) • u) = -u := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hICom (r : ℝ) (u : V) : (Complex.I : ℂ) • (r • u) = r • ((Complex.I : ℂ) • u) := by
    change (Complex.I : ℂ) • ((r : ℂ) • u) = (r : ℂ) • ((Complex.I : ℂ) • u)
    rw [smul_smul, mul_comm, ← smul_smul]
  have haddL (u₁ u₂ v : V) : raw (u₁ + u₂) v = raw u₁ v + raw u₂ v := by
    apply Complex.ext <;> simp [raw, g, smul_add, map_add, inner_add_left] <;> ring
  have haddR (u v₁ v₂ : V) : raw u (v₁ + v₂) = raw u v₁ + raw u v₂ := by
    apply Complex.ext <;> simp [raw, g, smul_add, map_add, inner_add_right] <;> ring
  have hrL (r : ℝ) (u v : V) : raw ((r : ℂ) • u) v = (r : ℂ) * raw u v := by
    apply Complex.ext <;> simp [raw, g, hICom, show (r : ℂ) • u = r • u from rfl,
      map_smul, inner_smul_left] <;> ring
  have hrR (r : ℝ) (u v : V) : raw u ((r : ℂ) • v) = (r : ℂ) * raw u v := by
    apply Complex.ext <;> simp [raw, g, hICom, show (r : ℂ) • v = r • v from rfl,
      map_smul, inner_smul_right] <;> ring
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) raw haddL
    (fun c u v ↦ by
      have hIL : raw ((Complex.I : ℂ) • u) v = -Complex.I * raw u v := by
        apply Complex.ext <;> simp [raw, hII, g, inner_neg_left] <;> ring
      conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul]
      rw [haddL, hrL, hrL, hIL]; apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im])
    haddR (fun c u v ↦ by
      have hIR : raw u ((Complex.I : ℂ) • v) = Complex.I * raw u v := by
        apply Complex.ext <;> simp [raw, hII, g, inner_neg_right] <;> ring
      conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul]
      rw [haddR, hrR, hrR, hIR]; apply Complex.ext <;> simp; ring)

private lemma complexifyInnerForm_apply_self {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Ψ : V ≃ₗ[ℝ] E) (v : V) :
    complexifyInnerForm Ψ v v = ((‖Ψ v‖ ^ 2 + ‖Ψ ((Complex.I : ℂ) • v)‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [complexifyInnerForm, real_inner_comm (Ψ v)]

private lemma isPosDef_complexifyInnerForm {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Ψ : V ≃ₗ[ℝ] E) :
    (complexifyInnerForm Ψ).IsPosDef := by
  refine ⟨⟨fun u v ↦ Complex.ext ?_ ?_⟩, fun v hv ↦ ?_⟩
  · change (starRingEnd ℂ (complexifyInnerForm Ψ u v)).re = (complexifyInnerForm Ψ v u).re
    simp [complexifyInnerForm, real_inner_comm (Ψ u) (Ψ v),
      real_inner_comm (Ψ ((Complex.I : ℂ) • u)) (Ψ ((Complex.I : ℂ) • v))]
  · change (starRingEnd ℂ (complexifyInnerForm Ψ u v)).im = (complexifyInnerForm Ψ v u).im
    simp [complexifyInnerForm, real_inner_comm (Ψ ((Complex.I : ℂ) • u)) (Ψ v),
      real_inner_comm (Ψ u) (Ψ ((Complex.I : ℂ) • v))]
  · rw [complexifyInnerForm_apply_self, RCLike.pos_iff]
    simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨add_pos_of_pos_of_nonneg
      (sq_pos_of_pos (norm_pos_iff.mpr (Ψ.map_ne_zero_iff.mpr hv))) (sq_nonneg _), trivial⟩

/-- **Hermitian ellipsoid comparison**: for any definite complex seminorm `N` on a nontrivial
finite-dimensional complex space `V`, there exists `B` (`hB : B.IsPosDef`) whose induced seminorm
`H := hB.isPosSemidef.sesqSeminorm` satisfies `H ≤ N`,
`N ≤ (Real.sqrt (2 * Module.finrank ℂ V)).toNNReal • H`, and
`supDist N H ≤ (1 / 2) * Real.log (2 * Module.finrank ℂ V)`. -/
theorem exists_hermitian_seminorm_le {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (N : Seminorm ℂ V) (hN : N.IsDefinite) :
    ∃ (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : B.IsPosDef),
      hB.isPosSemidef.sesqSeminorm ≤ N ∧
      N ≤ (Real.sqrt (2 * Module.finrank ℂ V)).toNNReal • hB.isPosSemidef.sesqSeminorm ∧
      supDist N hB.isPosSemidef.sesqSeminorm ≤ (1 / 2) * Real.log (2 * Module.finrank ℂ V) := by
  let n := Module.finrank ℂ V; have hn_pos : 0 < n := Module.finrank_pos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  let E := EuclideanSpace ℝ (Fin (2 * n))
  let φ₀ : V ≃ₗ[ℝ] E :=
    LinearEquiv.ofFinrankEq V E (by rw [finrank_real_of_complex V, finrank_euclideanSpace_fin])
  let p : Seminorm ℝ E := (N.restrictScalars ℝ).comp φ₀.symm.toLinearMap
  have hp : p.IsDefinite := fun x hx ↦ φ₀.symm.map_eq_zero_iff.mp (hN (φ₀.symm x) hx)
  obtain ⟨T, hT⟩ := exists_real_john_norm_bounds p hp
  let Ψ : V ≃ₗ[ℝ] E := φ₀.trans T
  have hΨ (v : V) : N v ≤ ‖Ψ v‖ ∧ ‖Ψ v‖ ≤ Real.sqrt (2 * (n : ℝ)) * N v := by
    have h := hT (φ₀ v); rw [finrank_euclideanSpace_fin, Nat.cast_mul, Nat.cast_ofNat] at h
    simpa [p, Ψ] using h
  let α : ℝ := 1 / (4 * (n : ℝ)); have hα_pos : 0 < α := by positivity
  let B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ := (α : ℂ) • complexifyInnerForm Ψ
  have hB : B.IsPosDef := (isPosDef_complexifyInnerForm Ψ).smul_of_pos
    (RCLike.ofReal_pos.mpr hα_pos) (Complex.conj_ofReal α)
  let H := hB.isPosSemidef.sesqSeminorm
  have hH_sq (v : V) : H v ^ 2 = α * (‖Ψ v‖ ^ 2 + ‖Ψ ((Complex.I : ℂ) • v)‖ ^ 2) := by
    rw [hB.isPosSemidef.sesqSeminorm_sq]; change RCLike.re ((α : ℂ) * complexifyInnerForm Ψ v v) = _
    rw [complexifyInnerForm_apply_self, ← Complex.ofReal_mul]; exact RCLike.ofReal_re _
  have hΨI (v : V) : N v ≤ ‖Ψ ((Complex.I : ℂ) • v)‖ ∧
      ‖Ψ ((Complex.I : ℂ) • v)‖ ≤ Real.sqrt (2 * (n : ℝ)) * N v := by
    have h := hΨ ((Complex.I : ℂ) • v); rwa [map_smul_eq_mul, Complex.norm_I, one_mul] at h
  have hH_le : H ≤ N := fun v ↦ by
    have h1 := (pow_le_pow_left₀ (norm_nonneg _) (hΨ v).2 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (by positivity)])
    have h2 := (pow_le_pow_left₀ (norm_nonneg _) (hΨI v).2 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (by positivity)])
    have hsq_le : H v ^ 2 ≤ N v ^ 2 := by
      rw [hH_sq v]
      exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hα_pos.le).trans_eq
        (by dsimp [α]; field_simp [hn_ne]; ring)
    exact (abs_le_of_sq_le_sq' hsq_le (apply_nonneg N v)).2
  have hN_le : N ≤ (Real.sqrt (2 * n)).toNNReal • H := fun v ↦ by
    rw [smul_apply, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    have h1 := pow_le_pow_left₀ (apply_nonneg N v) (hΨ v).1 2
    have h2 := pow_le_pow_left₀ (apply_nonneg N v) (hΨI v).1 2
    have hsq_le : N v ^ 2 ≤ (Real.sqrt (2 * (n : ℝ)) * H v) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hH_sq v]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hα_pos.le)
        (by positivity : 0 ≤ 2 * (n : ℝ))).trans_eq' (by dsimp [α]; field_simp [hn_ne]; ring)
    exact (abs_le_of_sq_le_sq' hsq_le (mul_nonneg (Real.sqrt_nonneg _) (apply_nonneg H v))).2
  have hH_def : H.IsDefinite := fun _ hv ↦
    (hB.isPosSemidef.sesqSeminorm_eq_zero_iff_eq_zero_of_isPosDef hB).mp hv
  have hC_nn : 0 ≤ (1 / 2 : ℝ) * Real.log (2 * (n : ℝ)) := mul_nonneg (by norm_num)
    (Real.log_nonneg (by linarith [show (1 : ℝ) ≤ n from Nat.one_le_cast.mpr hn_pos]))
  have hexpC : Real.exp ((1 / 2 : ℝ) * Real.log (2 * (n : ℝ))) = Real.sqrt (2 * (n : ℝ)) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by positivity), Real.sqrt_eq_rpow]
  refine ⟨B, hB, hH_le, hN_le, (supDist_le_iff hN hH_def hC_nn).mpr fun v ↦ ?_⟩
  have hup := hN_le v
  rw [smul_apply, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
    ← hexpC] at hup
  exact ⟨(mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le).trans_eq
      (by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]),
    (hH_le v).trans (le_mul_of_one_le_left (apply_nonneg N v) (Real.one_le_exp hC_nn))⟩

end HermitianEllipsoid

/-! ### Section 4: Submultiplicative Ray of Norms -/

section NonarchRay
section NonarchRayBasic
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private lemma rayWeight_nonneg (N : Seminorm ℂ V)
    (χ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V) (t : ℝ) (v : V) :
    0 ≤ Real.exp (-t * (χ v).untopD 0) * N v := mul_nonneg (Real.exp_pos _).le (apply_nonneg N v)

private lemma exp_neg_mul_untopD_le {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    (χ₁ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V₁)
    (χ₂ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V₂) {u : V₁} {v : V₂}
    (hu : u ≠ 0) (hv : v ≠ 0) (h : χ₁ u ≤ χ₂ v) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t * (χ₂ v).untopD 0) ≤ Real.exp (-t * (χ₁ u).untopD 0) := by
  lift χ₁ u to ℝ using (χ₁.map_ne_top_iff.mpr hu) with a
  lift χ₂ v to ℝ using (χ₂.map_ne_top_iff.mpr hv) with b
  have hab : a ≤ b := WithTop.coe_le_coe.mp h
  simp only [WithTop.untopD_coe]; exact Real.exp_le_exp.mpr (by nlinarith)

private lemma bddBelow_raySet (N : Seminorm ℂ V)
    (χ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V) (t : ℝ) (v : V) :
    BddBelow {r : ℝ | ∃ (n : ℕ) (f : Fin n → V), v = ∑ i, f i ∧
      r = ∑ i, Real.exp (-t * (χ (f i)).untopD 0) * N (f i)} :=
  ⟨0, by rintro r ⟨n, f, -, rfl⟩; exact Finset.sum_nonneg fun i _ ↦ rayWeight_nonneg N χ t (f i)⟩

private lemma raySet_nonempty (N : Seminorm ℂ V)
    (χ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V) (t : ℝ) (v : V) :
    {r : ℝ | ∃ (n : ℕ) (f : Fin n → V), v = ∑ i, f i ∧
      r = ∑ i, Real.exp (-t * (χ (f i)).untopD 0) * N (f i)}.Nonempty :=
  ⟨_, 1, fun _ ↦ v, by simp, rfl⟩

/-- The basis-independent **submultiplicative ray of norms** `nonarchRay N χ t` associated with
a complex seminorm `N`, an additive non-Archimedean norm `χ`, and time `t : ℝ`. -/
@[expose] noncomputable def nonarchRay (N : Seminorm ℂ V)
    (χ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V) (t : ℝ) : Seminorm ℂ V :=
  let S (w : V) : Set ℝ := {r : ℝ | ∃ (n : ℕ) (f : Fin n → V), w = ∑ i, f i ∧
    r = ∑ i, Real.exp (-t * (χ (f i)).untopD 0) * N (f i)}
  let hnn (w : V) : ∀ r ∈ S w, 0 ≤ r := by
    rintro r ⟨n, f, -, rfl⟩
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.exp_pos _).le (apply_nonneg N (f i))
  let hne (w : V) : (S w).Nonempty := ⟨_, 1, fun _ ↦ w, by simp, rfl⟩
  Seminorm.ofSMulLE (fun v ↦ sInf (S v))
    (le_antisymm (csInf_le ⟨0, hnn 0⟩ ⟨0, Fin.elim0, by simp, by simp⟩) (Real.sInf_nonneg (hnn 0)))
    (fun u v ↦ by
      refine sInf_add_sInf_le (hne u) (hne v) ?_
      rintro _ ⟨n₁, f₁, rfl, rfl⟩ _ ⟨n₂, f₂, rfl, rfl⟩
      exact (csInf_le ⟨0, hnn _⟩
        ⟨n₁ + n₂, Fin.append f₁ f₂, by simp [Fin.sum_univ_add], rfl⟩).trans_eq
        (by simp [Fin.sum_univ_add]))
    (fun c v ↦ by
      refine mul_sInf_le_of_forall (hne v) (norm_nonneg c) ?_
      rintro _ ⟨n, f, rfl, rfl⟩
      refine (csInf_le ⟨0, hnn _⟩ ⟨n, fun i ↦ c • f i, by simp [Finset.smul_sum], rfl⟩).trans_eq ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hc : c = 0
      · subst hc; simp
      · by_cases hfi : f i = 0
        · simp [hfi]
        · simp [χ.map_smul, hc, map_smul_eq_mul]; ring)

/-- Definitional unfolding of `Seminorm.nonarchRay`. -/
theorem nonarchRay_def (N : Seminorm ℂ V)
    (χ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V) (t : ℝ) (v : V) :
    nonarchRay N χ t v = sInf {r : ℝ | ∃ (n : ℕ) (f : Fin n → V), v = ∑ i, f i ∧
      r = ∑ i, Real.exp (-t * (χ (f i)).untopD 0) * N (f i)} := rfl

/-- Upper bound on `nonarchRay N χ t v` from any finite decomposition `v = ∑ i, f i`. -/
theorem nonarchRay_le_sum_mul (N : Seminorm ℂ V)
    (χ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V) (t : ℝ)
    {v : V} {n : ℕ} (f : Fin n → V) (hv : v = ∑ i, f i) :
    nonarchRay N χ t v ≤ ∑ i, Real.exp (-t * (χ (f i)).untopD 0) * N (f i) :=
  csInf_le (bddBelow_raySet N χ t v) ⟨n, f, hv, rfl⟩

/-- Lower bound criterion for `nonarchRay`: to show `r ≤ nonarchRay N χ t v`, it suffices to bound
every finite decomposition `v = ∑ i, f i`. -/
theorem le_nonarchRay (N : Seminorm ℂ V)
    (χ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V) (t : ℝ) {v : V} {r : ℝ}
    (hr : ∀ (n : ℕ) (f : Fin n → V), v = ∑ i, f i →
      r ≤ ∑ i, Real.exp (-t * (χ (f i)).untopD 0) * N (f i)) :
    r ≤ nonarchRay N χ t v :=
  le_csInf (raySet_nonempty N χ t v) fun _ ⟨n, f, hv, h⟩ ↦ h ▸ hr n f hv

/-- Single-term upper bound `nonarchRay N χ t v ≤ Real.exp (-t * (χ v).untopD 0) * N v`. -/
theorem nonarchRay_apply_le (N : Seminorm ℂ V)
    (χ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V) (t : ℝ) (v : V) :
    nonarchRay N χ t v ≤ Real.exp (-t * (χ v).untopD 0) * N v := by
  simpa using nonarchRay_le_sum_mul N χ t (fun _ : Fin 1 ↦ v) (by simp)

/-- At `t = 0`, `nonarchRay N χ 0 = N`. -/
@[simp] theorem nonarchRay_zero_time (N : Seminorm ℂ V)
    (χ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V) :
    nonarchRay N χ 0 = N := by
  refine ext fun v ↦ le_antisymm (by simpa using nonarchRay_apply_le N χ 0 v) ?_
  refine le_nonarchRay N χ 0 fun n f hfv ↦ ?_
  simp_rw [neg_zero, zero_mul, Real.exp_zero, one_mul, hfv]
  exact seminorm_sum_le N Finset.univ f

private lemma untopD_le_of_ne_zero {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    (χ₁ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V₁)
    (χ₂ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V₂) {u : V₁} {v : V₂}
    (hu : u ≠ 0) (hv : v ≠ 0) (h : χ₁ u ≤ χ₂ v) : (χ₁ u).untopD 0 ≤ (χ₂ v).untopD 0 := by
  lift χ₁ u to ℝ using (χ₁.map_ne_top_iff.mpr hu) with a
  lift χ₂ v to ℝ using (χ₂.map_ne_top_iff.mpr hv) with b; simpa using h

/-- Antitonicity of `nonarchRay N χ t` in `χ` for `0 ≤ t`. -/
theorem nonarchRay_mono_nonarch (N : Seminorm ℂ V)
    {χ₁ χ₂ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V}
    (hχ : ∀ v : V, χ₁ v ≤ χ₂ v) {t : ℝ} (ht : 0 ≤ t) :
    nonarchRay N χ₂ t ≤ nonarchRay N χ₁ t := fun v ↦ by
  refine le_nonarchRay N χ₁ t fun n f hv ↦
    (nonarchRay_le_sum_mul N χ₂ t f hv).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  by_cases hi : f i = 0
  · simp [hi]
  · exact mul_le_mul_of_nonneg_right (exp_neg_mul_untopD_le χ₁ χ₂ hi hi (hχ (f i)) ht)
      (apply_nonneg N (f i))

/-- On a finite-dimensional complex space, `nonarchRay N χ t` preserves definiteness for all
`t : ℝ`. -/
theorem IsDefinite.nonarchRay [FiniteDimensional ℂ V] {N : Seminorm ℂ V} (hN : N.IsDefinite)
    (χ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V) (t : ℝ) :
    (Seminorm.nonarchRay N χ t).IsDefinite := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · intro v _; exact Subsingleton.elim v 0
  · obtain ⟨b, hb⟩ := χ.exists_diagonalizes_trivAddVal; let n := Module.finrank ℂ V
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp Module.finrank_pos
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ |(χ (b i)).untopD 0|)
    have hlow : ∀ v : V, Real.exp (-|t| * M) * N v ≤ Seminorm.nonarchRay N χ t v := fun v ↦ by
      refine le_nonarchRay N χ t fun m f hfv ↦ ?_; rw [hfv]
      refine ((mul_le_mul_of_nonneg_left (seminorm_sum_le N Finset.univ f)
        (Real.exp_pos _).le).trans_eq (Finset.mul_sum _ _ _)).trans
        (Finset.sum_le_sum fun j _ ↦ ?_)
      by_cases hj : f j = 0
      · simp [hj]
      · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, b.repr (f j) i₀ ≠ 0 := by
          by_contra hall; push Not at hall
          exact hj (b.repr.injective (Finsupp.ext fun i ↦ by simp [hall i]))
        have hle_bi : χ (f j) ≤ χ (b i₀) := by
          rw [hb (f j)]; exact (NonarchimedeanNorm.iInf_withTop_le _ i₀).trans_eq
            (by rw [NonarchimedeanNorm.trivAddVal_of_ne_zero hi₀, zero_add])
        have hm_le : ⨅ i : Fin n, χ (b i) ≤ χ (f j) := by
          rw [hb (f j)]; exact (NonarchimedeanNorm.le_iInf_withTop_iff _ _).mpr fun i ↦
            le_trans (NonarchimedeanNorm.iInf_withTop_le _ i)
              (le_add_of_nonneg_left (NonarchimedeanNorm.trivAddVal_nonneg _))
        obtain ⟨i₁, hi₁⟩ := NonarchimedeanNorm.exists_eq_iInf_withTop (fun i : Fin n ↦ χ (b i))
        have hlo_a := untopD_le_of_ne_zero χ χ (b.ne_zero i₁) hj (hi₁ ▸ hm_le)
        have hhi_a := untopD_le_of_ne_zero χ χ hj (b.ne_zero i₀) hle_bi
        have habs2 : |(χ (f j)).untopD 0| ≤ M := abs_le.mpr
          ⟨by linarith [neg_abs_le ((χ (b i₁)).untopD 0),
              Finset.le_sup' (fun i : Fin n ↦ |(χ (b i)).untopD 0|) (Finset.mem_univ i₁)],
           by linarith [le_abs_self ((χ (b i₀)).untopD 0),
              Finset.le_sup' (fun i : Fin n ↦ |(χ (b i)).untopD 0|) (Finset.mem_univ i₀)]⟩
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
          nlinarith [le_abs_self (t * (χ (f j)).untopD 0), neg_abs_le (t * (χ (f j)).untopD 0),
            abs_mul t ((χ (f j)).untopD 0), abs_nonneg t])) (apply_nonneg N (f j))
    exact fun v hv ↦ hN v (le_antisymm (nonpos_of_mul_nonpos_right (hv ▸ hlow v) (Real.exp_pos _))
      (apply_nonneg N v))

/-- **Hermitian comparison for submultiplicative rays (general basis weights)**:
if `b : Module.Basis (Fin n) ℂ V` (`0 < n`) diagonalizes `χ`, `H := hermitianBasisSeminorm b w`,
and `H_t := hermitianBasisSeminorm b (fun i ↦ exp (-t * (χ (b i)).untopD 0) * w i)`, then for
`t ≥ 0`: `supDist (nonarchRay N χ t) H_t ≤ supDist N H + Real.log n`. -/
theorem supDist_nonarchRay_hermitianBasis_le [FiniteDimensional ℂ V] {n : ℕ} (hn : 0 < n)
    (b : Module.Basis (Fin n) ℂ V) (N : Seminorm ℂ V) (hN : N.IsDefinite)
    (χ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V) (hχ : χ.Diagonalizes b)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) {t : ℝ} (ht : 0 ≤ t) :
    supDist (nonarchRay N χ t)
      (hermitianBasisSeminorm b (fun i ↦ Real.exp (-t * (χ (b i)).untopD 0) * w i)) ≤
      supDist N (hermitianBasisSeminorm b w) + Real.log n := by
  let H := hermitianBasisSeminorm b w
  let α : Fin n → ℝ := fun i ↦ Real.exp (-t * (χ (b i)).untopD 0)
  let H_t := hermitianBasisSeminorm b (fun i ↦ α i * w i)
  have hH_def : H.IsDefinite := isDefinite_hermitianBasisSeminorm b fun i ↦ (hw i).ne'
  have hHt_def : H_t.IsDefinite :=
    isDefinite_hermitianBasisSeminorm b fun i ↦ mul_ne_zero (Real.exp_pos _).ne' (hw i).ne'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC_nn : 0 ≤ supDist N H + Real.log n :=
    add_nonneg (supDist_nonneg N H) (Real.log_nonneg (Nat.one_le_cast.mpr hn))
  have hexp_eq : Real.exp (supDist N H + Real.log n) = Real.exp (supDist N H) * n := by
    rw [Real.exp_add, Real.exp_log hn_pos]
  rw [supDist_le_iff (hN.nonarchRay χ t) hHt_def hC_nn]; intro v; refine ⟨?_, ?_⟩
  · rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), hexp_eq]
    have hray_le :=
      nonarchRay_le_sum_mul N χ t (fun i : Fin n ↦ b.repr v i • b i) (b.sum_repr v).symm
    have hterm_eq (i : Fin n) :
        Real.exp (-t * (χ (b.repr v i • b i)).untopD 0) * N (b.repr v i • b i) =
          α i * ‖b.repr v i‖ * N (b i) := by
      by_cases hvi : b.repr v i = 0
      · simp [hvi]
      · simp [α, χ.map_smul, hvi, map_smul_eq_mul]; ring
    simp_rw [hterm_eq] at hray_le
    have hN_bi (i : Fin n) : N (b i) ≤ Real.exp (supDist N H) * w i := by
      have h := le_exp_supDist_mul hH_def hN (b i)
      rwa [supDist_comm H N, hermitianBasisSeminorm_apply_basis b (fun j ↦ (hw j).le) i] at h
    have hcs : (∑ i : Fin n, α i * w i * ‖b.repr v i‖) ^ 2 ≤ H_t v ^ 2 * (n : ℝ) := by
      rw [show H_t v ^ 2 = ∑ i : Fin n, (α i * w i * ‖b.repr v i‖) ^ 2 from
        hermitianBasisSeminorm_sq b (fun i ↦ α i * w i) v]
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin n ↦ α i * w i * ‖b.repr v i‖) (fun _ : Fin n ↦ (1 : ℝ))
    have hsqrt_le : ∑ i : Fin n, α i * w i * ‖b.repr v i‖ ≤ H_t v * Real.sqrt n := by
      rw [← Real.sqrt_sq (mul_nonneg (apply_nonneg H_t v) (Real.sqrt_nonneg n)), mul_pow,
        Real.sq_sqrt hn_pos.le]
      exact (Real.sqrt_le_sqrt hcs).trans_eq' (Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (hw i).le) (norm_nonneg _)))
    have hsqrt_n : Real.sqrt n ≤ n :=
      Real.sqrt_le_iff.mpr ⟨hn_pos.le, le_self_pow₀ (Nat.one_le_cast.mpr hn) (by norm_num)⟩
    calc nonarchRay N χ t v ≤ ∑ i : Fin n, α i * ‖b.repr v i‖ * N (b i) := hray_le
      _ ≤ ∑ i : Fin n, α i * ‖b.repr v i‖ * (Real.exp (supDist N H) * w i) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hN_bi i) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      _ = Real.exp (supDist N H) * ∑ i : Fin n, α i * w i * ‖b.repr v i‖ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ Real.exp (supDist N H) * (H_t v * n) :=
          mul_le_mul_of_nonneg_left (hsqrt_le.trans (mul_le_mul_of_nonneg_left hsqrt_n
            (apply_nonneg H_t v))) (Real.exp_pos _).le
      _ = Real.exp (supDist N H) * n * H_t v := by ring
  · rw [hexp_eq, nonarchRay_def]
    refine mul_sInf_le_of_forall (raySet_nonempty N χ t v)
      (mul_nonneg (Real.exp_pos _).le hn_pos.le) fun r ⟨m, f, hfv, hr⟩ ↦ hr ▸ hfv ▸ ?_
    have hHt_sum : H_t (∑ j, f j) ≤ ∑ i : Fin n, α i * w i * ‖b.repr (∑ j, f j) i‖ := by
      rw [hermitianBasisSeminorm_apply]
      simpa [mul_assoc] using sqrt_sum_sq_le_sum Finset.univ
        (fun i ↦ α i * w i * ‖b.repr (∑ j, f j) i‖)
        (fun i _ ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (hw i).le) (norm_nonneg _))
    have hrepr_tri : ∑ i : Fin n, α i * w i * ‖b.repr (∑ j, f j) i‖ ≤
        ∑ j : Fin m, ∑ i : Fin n, α i * w i * ‖b.repr (f j) i‖ := by
      rw [Finset.sum_comm]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [map_sum, sum_apply, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mul_nonneg (Real.exp_pos _).le (hw i).le)
    refine (hHt_sum.trans hrepr_tri).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : f j = 0
    · simp [hj]
    · have hterm_le (i : Fin n) : α i * w i * ‖b.repr (f j) i‖ ≤
          Real.exp (supDist N H) * (Real.exp (-t * (χ (f j)).untopD 0) * N (f j)) := by
        by_cases hji : b.repr (f j) i = 0
        · simp only [hji, norm_zero, mul_zero]
          exact mul_nonneg (Real.exp_pos _).le (rayWeight_nonneg N χ t (f j))
        · have hχ_le : χ (f j) ≤ χ (b i) := by
            rw [hχ (f j)]; exact (NonarchimedeanNorm.iInf_withTop_le _ i).trans_eq
              (by rw [NonarchimedeanNorm.trivAddVal_of_ne_zero hji, zero_add])
          have hwi_le : w i * ‖b.repr (f j) i‖ ≤ H (f j) := (abs_le_of_sq_le_sq' (by
            rw [hermitianBasisSeminorm_sq]
            exact Finset.single_le_sum (fun x _ ↦ sq_nonneg (w x * ‖b.repr (f j) x‖))
              (Finset.mem_univ i)) (apply_nonneg H (f j))).2
          exact ((mul_le_mul (exp_neg_mul_untopD_le χ χ hj (b.ne_zero i) hχ_le ht)
            (hwi_le.trans (le_exp_supDist_mul hN hH_def (f j)))
            (mul_nonneg (hw i).le (norm_nonneg _)) (Real.exp_pos _).le).trans_eq'
            (by ring)).trans_eq (by ring)
      exact (Finset.sum_le_sum fun i _ ↦ hterm_le i).trans_eq (by simp; ring)

/-- **Hermitian comparison for submultiplicative rays (orthonormal basis)**:
`supDist (nonarchRay N χ t) H_t ≤ supDist N (hermitianBasisSeminorm b (fun _ ↦ 1)) + Real.log n`. -/
theorem supDist_nonarchRay_le [FiniteDimensional ℂ V] {n : ℕ} (hn : 0 < n)
    (b : Module.Basis (Fin n) ℂ V) (N : Seminorm ℂ V) (hN : N.IsDefinite)
    (χ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V) (hχ : χ.Diagonalizes b)
    {t : ℝ} (ht : 0 ≤ t) : supDist (nonarchRay N χ t)
      (hermitianBasisSeminorm b (fun i ↦ Real.exp (-t * (χ (b i)).untopD 0))) ≤
      supDist N (hermitianBasisSeminorm b (fun _ ↦ 1)) + Real.log n := by
  simpa using supDist_nonarchRay_hermitianBasis_le hn b N hN χ hχ (fun _ ↦ 1) (fun _ ↦ one_pos) ht

end NonarchRayBasic

/-- **Bilinear submultiplicativity of `nonarchRay`**: for `0 ≤ t`,
`nonarchRay N₃ χ₃ t (μ x y) ≤ C * nonarchRay N₁ χ₁ t x * nonarchRay N₂ χ₂ t y`. -/
theorem nonarchRay_mul_le {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃]
    (N₁ : Seminorm ℂ V₁) (N₂ : Seminorm ℂ V₂) (N₃ : Seminorm ℂ V₃)
    (χ₁ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V₁)
    (χ₂ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V₂)
    (χ₃ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V₃)
    (μ : V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] V₃) {C : ℝ} (hC : 0 ≤ C)
    (hN : ∀ x y, N₃ (μ x y) ≤ C * N₁ x * N₂ y) (hχ : ∀ x y, χ₁ x + χ₂ y ≤ χ₃ (μ x y))
    {t : ℝ} (ht : 0 ≤ t) (x : V₁) (y : V₂) :
    nonarchRay N₃ χ₃ t (μ x y) ≤ C * nonarchRay N₁ χ₁ t x * nonarchRay N₂ χ₂ t y := by
  rw [nonarchRay_def N₁, nonarchRay_def N₂]
  refine mul_sInf_mul_sInf_le (raySet_nonempty N₁ χ₁ t x) (raySet_nonempty N₂ χ₂ t y)
    (fun r ⟨n, f, _, hr⟩ ↦ hr ▸ Finset.sum_nonneg fun i _ ↦ rayWeight_nonneg N₁ χ₁ t (f i))
    (fun r ⟨n, f, _, hr⟩ ↦ hr ▸ Finset.sum_nonneg fun i _ ↦ rayWeight_nonneg N₂ χ₂ t (f i)) hC ?_
  rintro r₁ ⟨n₁, f₁, rfl, rfl⟩ r₂ ⟨n₂, f₂, rfl, rfl⟩
  let e : Fin n₁ × Fin n₂ ≃ Fin (n₁ * n₂) := finProdFinEquiv
  let g : Fin (n₁ * n₂) → V₃ := fun k ↦ μ (f₁ (e.symm k).1) (f₂ (e.symm k).2)
  have hsum : μ (∑ i, f₁ i) (∑ j, f₂ j) = ∑ k, g k := by
    simp_rw [map_sum, LinearMap.sum_apply]; rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    exact (Equiv.sum_comp e.symm _).symm
  have hterm (i : Fin n₁) (j : Fin n₂) :
      Real.exp (-t * (χ₃ (μ (f₁ i) (f₂ j))).untopD 0) * N₃ (μ (f₁ i) (f₂ j)) ≤
        C * (Real.exp (-t * (χ₁ (f₁ i)).untopD 0) * N₁ (f₁ i)) *
          (Real.exp (-t * (χ₂ (f₂ j)).untopD 0) * N₂ (f₂ j)) := by
    by_cases hij : μ (f₁ i) (f₂ j) = 0
    · rw [hij, map_zero N₃, mul_zero]
      exact mul_nonneg (mul_nonneg hC (rayWeight_nonneg N₁ χ₁ t (f₁ i)))
        (rayWeight_nonneg N₂ χ₂ t (f₂ j))
    · have hi0 : f₁ i ≠ 0 := fun h0 ↦ hij (by simp [h0])
      have hj0 : f₂ j ≠ 0 := fun h0 ↦ hij (by simp [h0])
      have hexp : Real.exp (-t * (χ₃ (μ (f₁ i) (f₂ j))).untopD 0) ≤
          Real.exp (-t * (χ₁ (f₁ i)).untopD 0) * Real.exp (-t * (χ₂ (f₂ j)).untopD 0) := by
        rw [← Real.exp_add]; have hle := hχ (f₁ i) (f₂ j)
        lift χ₁ (f₁ i) to ℝ using (χ₁.map_ne_top_iff.mpr hi0) with a
        lift χ₂ (f₂ j) to ℝ using (χ₂.map_ne_top_iff.mpr hj0) with b
        lift χ₃ (μ (f₁ i) (f₂ j)) to ℝ using (χ₃.map_ne_top_iff.mpr hij) with c
        rw [← WithTop.coe_add, WithTop.coe_le_coe] at hle
        simp only [WithTop.untopD_coe]; exact Real.exp_le_exp.mpr (by nlinarith)
      exact (mul_le_mul hexp (hN (f₁ i) (f₂ j)) (apply_nonneg N₃ _)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans_eq (by ring)
  refine (nonarchRay_le_sum_mul N₃ χ₃ t g hsum).trans ?_
  rw [show (∑ k : Fin (n₁ * n₂), Real.exp (-t * (χ₃ (g k)).untopD 0) * N₃ (g k)) =
      ∑ i : Fin n₁, ∑ j : Fin n₂,
        Real.exp (-t * (χ₃ (μ (f₁ i) (f₂ j))).untopD 0) * N₃ (μ (f₁ i) (f₂ j)) by
    rw [← Fintype.sum_prod_type']; exact Equiv.sum_comp e.symm (fun p : Fin n₁ × Fin n₂ ↦
      Real.exp (-t * (χ₃ (μ (f₁ p.1) (f₂ p.2))).untopD 0) * N₃ (μ (f₁ p.1) (f₂ p.2)))]
  exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j).trans_eq
    (by simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, ← Finset.mul_sum])

/-- Sharpness witness for `t ≥ 0` in `nonarchRay_mul_le`: when `t < 0`, bilinear
submultiplicativity can fail. -/
theorem exists_nonarchRay_mul_gt_of_neg :
    ∃ (N : Seminorm ℂ ℂ)
      (χ₁ χ₃ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) ℂ) (t : ℝ), t < 0 ∧
      (∀ x y : ℂ, N (x * y) ≤ 1 * N x * N y) ∧ (∀ x y : ℂ, χ₁ x + χ₁ y ≤ χ₃ (x * y)) ∧
      1 * nonarchRay N χ₁ t 1 * nonarchRay N χ₁ t 1 < nonarchRay N χ₃ t (1 * 1) := by
  let N := normSeminorm ℂ ℂ; let b := Module.Basis.singleton Unit ℂ
  let χ₁ := NonarchimedeanNorm.trivial ℂ ℂ
  let χ₃ := NonarchimedeanNorm.ofBasis (NonarchimedeanNorm.trivAddVal ℂ) b (fun _ ↦ 1)
  refine ⟨N, χ₁, χ₃, -1, by norm_num, fun x y ↦ by simp [N], fun x y ↦ ?_, ?_⟩
  · by_cases hx : x = 0 <;> by_cases hy : y = 0
    · simp [hx]
    · simp [hx]
    · simp [hy]
    · rw [NonarchimedeanNorm.trivial_of_ne_zero hx, NonarchimedeanNorm.trivial_of_ne_zero hy,
        NonarchimedeanNorm.ofBasis_def]
      simp [b, NonarchimedeanNorm.trivAddVal_of_ne_zero (mul_ne_zero hx hy)]
  · have hle1 : nonarchRay N χ₁ (-1) 1 ≤ 1 := by
      have hχ1 : χ₁ 1 = 0 := NonarchimedeanNorm.trivial_of_ne_zero one_ne_zero
      simpa [N, hχ1] using nonarchRay_apply_le N χ₁ (-1) 1
    have hge3 : Real.exp 1 ≤ nonarchRay N χ₃ (-1) (1 * 1) := by
      refine le_nonarchRay N χ₃ (-1) fun m f hsum ↦ ?_
      have hterm (i : Fin m) : Real.exp 1 * ‖f i‖ ≤
          Real.exp (-(-1 : ℝ) * (χ₃ (f i)).untopD 0) * N (f i) := by
        by_cases hi : f i = 0
        · simp [hi]
        · have hχi : χ₃ (f i) = 1 := by rw [NonarchimedeanNorm.ofBasis_def]; simp [b, hi]
          simp [hχi, N]
      calc Real.exp 1 = Real.exp 1 * ‖∑ i, f i‖ := by rw [← hsum]; simp
        _ ≤ ∑ i, Real.exp 1 * ‖f i‖ := (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
            (Real.exp_pos _).le).trans_eq (Finset.mul_sum _ _ _)
        _ ≤ ∑ i, Real.exp (-(-1 : ℝ) * (χ₃ (f i)).untopD 0) * N (f i) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
    have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    have hnn1 : 0 ≤ nonarchRay N χ₁ (-1) 1 := apply_nonneg _ _
    nlinarith

end NonarchRay

/-! ### Section 5: Concrete `[Nontrivial]` Witnesses on `Fin 2 → ℂ` -/

section ConcreteWitnesses

/-- Non-vacuity and non-tautology summary on `Fin 2 → ℂ`: existence of both a definite seminorm
and a degenerate seminorm. -/
theorem exists_isDefinite_and_not_isDefinite_finTwo :
    (∃ N : Seminorm ℂ (Fin 2 → ℂ), N.IsDefinite) ∧
      (∃ N : Seminorm ℂ (Fin 2 → ℂ), ¬ N.IsDefinite) :=
  ⟨⟨LinearMap.isPosDef_stdHermitianFinTwo.isPosSemidef.sesqSeminorm, fun _ hx ↦
    (LinearMap.isPosDef_stdHermitianFinTwo.isPosSemidef.sesqSeminorm_eq_zero_iff_eq_zero_of_isPosDef
      LinearMap.isPosDef_stdHermitianFinTwo).mp hx⟩,
    ⟨LinearMap.isPosSemidef_rankOneHermitianFinTwo.sesqSeminorm, fun hdef ↦ by
      have h1 := congr_fun
        (hdef ![0, 1] (by rw [LinearMap.IsPosSemidef.sesqSeminorm_apply]; simp)) 1
      norm_num at h1⟩⟩

/-- Anisotropic diagonal Hermitian seminorm `x ↦ √(‖x 0‖ ^ 2 + (2 * ‖x 1‖) ^ 2)` on
`Fin 2 → ℂ`. -/
@[expose] def anisotropicDiagFinTwo : Seminorm ℂ (Fin 2 → ℂ) :=
  hermitianBasisSeminorm (Pi.basisFun ℂ (Fin 2)) ![1, 2]

/-- Explicit multiplicative distance witness: `supDist` between the standard Euclidean norm and
`anisotropicDiagFinTwo` on `Fin 2 → ℂ` equals `Real.log 2`. -/
theorem supDist_std_anisotropicDiagFinTwo :
    supDist LinearMap.isPosDef_stdHermitianFinTwo.isPosSemidef.sesqSeminorm
      anisotropicDiagFinTwo = Real.log 2 := by
  let N₀ := LinearMap.isPosDef_stdHermitianFinTwo.isPosSemidef.sesqSeminorm
  have hN₀_def : N₀.IsDefinite := fun _ hx ↦
    (LinearMap.isPosDef_stdHermitianFinTwo.isPosSemidef.sesqSeminorm_eq_zero_iff_eq_zero_of_isPosDef
      LinearMap.isPosDef_stdHermitianFinTwo).mp hx
  have hN₁_def : anisotropicDiagFinTwo.IsDefinite :=
    isDefinite_hermitianBasisSeminorm (Pi.basisFun ℂ (Fin 2)) fun i ↦ by fin_cases i <;> norm_num
  have hN₀_eq : ∀ x : Fin 2 → ℂ, N₀ x = Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := fun x ↦ by
    rw [LinearMap.IsPosSemidef.sesqSeminorm_apply, LinearMap.stdHermitianFinTwo_apply,
      Complex.star_def, Complex.conj_mul', Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_pow, ← Complex.ofReal_add, RCLike.re_to_complex, Complex.ofReal_re]
  have hN₁_eq : ∀ x : Fin 2 → ℂ,
      anisotropicDiagFinTwo x = Real.sqrt (‖x 0‖ ^ 2 + 4 * ‖x 1‖ ^ 2) := fun x ↦ by
    rw [anisotropicDiagFinTwo, hermitianBasisSeminorm_apply, Fin.sum_univ_two]
    simp only [Pi.basisFun_repr, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]; congr 1; ring
  refine le_antisymm ?_ ?_
  · rw [supDist_le_iff hN₀_def hN₁_def (Real.log_nonneg one_le_two),
      Real.exp_neg, Real.exp_log two_pos]
    intro x; rw [hN₀_eq, hN₁_eq]
    refine ⟨(inv_mul_le_iff₀ two_pos).mpr (Real.sqrt_le_iff.mpr ⟨by positivity, by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]⟩),
      Real.sqrt_le_iff.mpr ⟨by positivity, by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg ‖x 0‖]⟩⟩
  · have hmem := le_csSup (bddAbove_supDist_set hN₀_def hN₁_def)
      ⟨![0, 1], fun h ↦ by simpa using congr_fun h 1, rfl⟩
    have hval0 : N₀ ![0, 1] = 1 := by rw [hN₀_eq]; norm_num
    have hval1 : anisotropicDiagFinTwo ![0, 1] = 2 := by
      rw [hN₁_eq]; norm_num [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp]
    change Real.log 2 ≤ supDist N₀ anisotropicDiagFinTwo
    rwa [hval0, hval1, div_one, abs_of_nonneg (Real.log_nonneg one_le_two)] at hmem

/-- The `ℓ¹` seminorm `x ↦ ‖x 0‖ + ‖x 1‖` on `Fin 2 → ℂ`. -/
@[expose] def l1SeminormFinTwo : Seminorm ℂ (Fin 2 → ℂ) :=
  Seminorm.of (fun x : Fin 2 → ℂ ↦ ‖x 0‖ + ‖x 1‖)
    (fun x y ↦ (add_le_add (norm_add_le (x 0) (y 0)) (norm_add_le (x 1) (y 1))).trans_eq (by ring))
    (fun c x ↦ by simp only [Pi.smul_apply, smul_eq_mul, norm_mul]; ring)

/-- Closed-form evaluation of `nonarchRay` on `Fin 2 → ℂ` for `l1SeminormFinTwo` and weights
`(0, 1)`: `nonarchRay l1SeminormFinTwo χ t x = ‖x 0‖ + Real.exp (-t) * ‖x 1‖` for all `t ≥ 0`. -/
theorem nonarchRay_l1SeminormFinTwo_apply {t : ℝ} (ht : 0 ≤ t) (x : Fin 2 → ℂ) :
    nonarchRay l1SeminormFinTwo
      (NonarchimedeanNorm.ofBasis (NonarchimedeanNorm.trivAddVal ℂ) (Pi.basisFun ℂ (Fin 2)) ![0, 1])
      t x = ‖x 0‖ + Real.exp (-t) * ‖x 1‖ := by
  let b := Pi.basisFun ℂ (Fin 2)
  let χ := NonarchimedeanNorm.ofBasis (NonarchimedeanNorm.trivAddVal ℂ) b ![0, 1]
  have hl1 : ∀ y : Fin 2 → ℂ, l1SeminormFinTwo y = ‖y 0‖ + ‖y 1‖ := fun _ ↦ rfl
  have hχ_b (i : Fin 2) : χ (b i) = (![0, 1] : Fin 2 → ℝ) i := by
    rw [NonarchimedeanNorm.ofBasis_def]
    exact le_antisymm ((NonarchimedeanNorm.iInf_withTop_le _ i).trans_eq (by simp [b]))
      (le_ciInf fun j ↦ by fin_cases i <;> fin_cases j <;> simp [b])
  refine le_antisymm ?_ ?_
  · have hle := nonarchRay_le_sum_mul l1SeminormFinTwo χ t (fun i : Fin 2 ↦ x i • b i)
      (b.sum_repr x).symm
    rw [Fin.sum_univ_two] at hle
    have hterm (i : Fin 2) : Real.exp (-t * (χ (x i • b i)).untopD 0) *
        l1SeminormFinTwo (x i • b i) = Real.exp (-t * (![0, 1] : Fin 2 → ℝ) i) * ‖x i‖ := by
      by_cases hi : x i = 0
      · simp [hi]
      · have hχi : χ (x i • b i) = (![0, 1] : Fin 2 → ℝ) i := by
          rw [χ.map_smul, NonarchimedeanNorm.trivAddVal_of_ne_zero hi, zero_add, hχ_b i]
        rw [hχi, WithTop.untopD_coe, hl1]; fin_cases i <;> simp [b]
    exact hle.trans_eq (by rw [hterm 0, hterm 1]; simp)
  · refine le_nonarchRay l1SeminormFinTwo χ t fun m f hfx ↦ ?_; rw [hfx]
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hterm (j : Fin m) : ‖f j 0‖ + Real.exp (-t) * ‖f j 1‖ ≤
        Real.exp (-t * (χ (f j)).untopD 0) * l1SeminormFinTwo (f j) := by
      by_cases hj : f j = 0
      · simp [hj]
      · have huntop (c : ℝ) (hc : χ (f j) ≤ (c : WithTop ℝ)) : (χ (f j)).untopD 0 ≤ c := by
          lift χ (f j) to ℝ using (χ.map_ne_top_iff.mpr hj) with a; simpa using hc
        by_cases hj0 : f j 0 = 0
        · have hj1 : f j 1 ≠ 0 := fun h1 ↦ hj (by ext i; fin_cases i <;> simp [hj0, h1])
          have hχ_le := huntop 1 (by
            rw [NonarchimedeanNorm.ofBasis_def]
            exact (NonarchimedeanNorm.iInf_withTop_le _ 1).trans_eq (by simp [b, hj1]))
          rw [hj0, norm_zero, zero_add]
          rw [show l1SeminormFinTwo (f j) = ‖f j 1‖ by rw [hl1]; simp [hj0]]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)
        · have hχ_le := huntop 0 (by
            rw [NonarchimedeanNorm.ofBasis_def]
            exact (NonarchimedeanNorm.iInf_withTop_le _ 0).trans_eq (by simp [b, hj0]))
          have h1 : ‖f j 0‖ + Real.exp (-t) * ‖f j 1‖ ≤ l1SeminormFinTwo (f j) := by
            rw [hl1]; linarith [mul_le_mul_of_nonneg_right hexp_le (norm_nonneg (f j 1))]
          exact h1.trans (le_mul_of_one_le_left (apply_nonneg _ _) (Real.one_le_exp (by nlinarith)))
    exact (add_le_add (by simpa using norm_sum_le Finset.univ (fun j ↦ f j 0))
      (mul_le_mul_of_nonneg_left (by simpa using norm_sum_le Finset.univ (fun j ↦ f j 1))
        (Real.exp_pos _).le)).trans ((by rw [Finset.mul_sum, ← Finset.sum_add_distrib] :
      (∑ j, ‖f j 0‖) + Real.exp (-t) * ∑ j, ‖f j 1‖ = ∑ j, (‖f j 0‖ + Real.exp (-t) * ‖f j 1‖)
      ).le.trans (Finset.sum_le_sum fun j _ ↦ hterm j))

end ConcreteWitnesses

end Seminorm
