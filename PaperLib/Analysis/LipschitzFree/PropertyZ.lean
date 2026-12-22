module

public import PaperLib.Analysis.LipschitzFree.Duality
public import TauCeti.Topology.MetricSpace.Length

import PaperLib.Geometry.Metric.HopfRinow
import TauCeti.Topology.MetricSpace.Ekeland
import TauCeti.Topology.Path.Variation

/-!
# Metric Property `(Z)` and Length-Space Characterizations via `LD2P`

This module introduces **Property `(Z)`** (`Metric.HasPropertyZ`) of Ivakhno--Kadets--Werner on
pseudometric and metric spaces, proves its equivalence with the length-space property
(`TauCeti.IsLengthSpace`) on complete metric spaces via Ekeland's variational principle and the
Menger--Aronszajn approximate-midpoint criterion, and proves that the local diameter-two property
(`PaperLib.NormedSpace.HasLD2P`) of a Lipschitz-free Banach space `LipschitzFree M p₀` forces the
underlying metric space to satisfy Property `(Z)`.

## Main declarations

* `Metric.HasPropertyZ`, `Metric.hasPropertyZ_def`, `Metric.hasPropertyZ_iff`,
  `Metric.hasPropertyZ_of_subsingleton`: Property `(Z)` on pseudometric spaces.
* `TauCeti.IsLengthSpace.hasPropertyZ`: every metric length space satisfies `Metric.HasPropertyZ`.
* `TauCeti.isLengthSpace_of_hasPropertyZ`: every complete metric space satisfying
  `Metric.HasPropertyZ` is a length space.
* `NormedSpace.hasPropertyZ_of_hasLD2P_lipschitzFree`: if `LipschitzFree M p₀` has
  `PaperLib.NormedSpace.HasLD2P`, then `M` satisfies `Metric.HasPropertyZ`.
* `TauCeti.isLengthSpace_of_hasLD2P_lipschitzFree`: on a complete metric space `M`,
  `PaperLib.NormedSpace.HasLD2P (LipschitzFree M p₀)` implies `TauCeti.IsLengthSpace M`.
* `Metric.hasPropertyZ_real`, `Metric.not_hasPropertyZ_int`, `Metric.hasPropertyZ_punit`,
  `NormedSpace.not_hasLD2P_lipschitzFree_int`: positive, negative, and subsingleton witnesses.

## References

* Jaan Kristjan Kaasik, *A note on attaining diameter two properties in Lipschitz-free spaces*,
  arXiv:2604.05569 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped Topology unitInterval ENNReal

section PropertyZ

namespace Metric

/-- A pseudometric space `M` satisfies **Property `(Z)`** (Ivakhno--Kadets--Werner) if for every
pair of distinct points `x, y : M` and every `ε > 0`, there exists `z : M` distinct from both `x`
and `y` such that `dist x z + dist z y ≤ dist x y + ε * min (dist x z) (dist z y)`. -/
def HasPropertyZ (M : Type*) [PseudoMetricSpace M] : Prop :=
  ∀ x y : M, x ≠ y → ∀ ε : ℝ, 0 < ε →
    ∃ z : M, z ≠ x ∧ z ≠ y ∧ dist x z + dist z y ≤ dist x y + ε * min (dist x z) (dist z y)

/-- Definitional equality for `Metric.HasPropertyZ`. -/
theorem hasPropertyZ_def (M : Type*) [PseudoMetricSpace M] :
    HasPropertyZ M =
      (∀ x y : M, x ≠ y → ∀ ε : ℝ, 0 < ε →
        ∃ z : M, z ≠ x ∧ z ≠ y ∧
          dist x z + dist z y ≤ dist x y + ε * min (dist x z) (dist z y)) :=
  rfl

/-- Unfolding equivalence for `Metric.HasPropertyZ`. -/
@[simp, grind =]
theorem hasPropertyZ_iff (M : Type*) [PseudoMetricSpace M] :
    HasPropertyZ M ↔
      ∀ x y : M, x ≠ y → ∀ ε : ℝ, 0 < ε →
        ∃ z : M, z ≠ x ∧ z ≠ y ∧
          dist x z + dist z y ≤ dist x y + ε * min (dist x z) (dist z y) :=
  Iff.rfl

/-- Subsingleton pseudometric spaces vacuously satisfy `Metric.HasPropertyZ`. -/
theorem hasPropertyZ_of_subsingleton (M : Type*) [PseudoMetricSpace M] [Subsingleton M] :
    HasPropertyZ M := fun x y hxy _ _ ↦
  False.elim (hxy (Subsingleton.elim x y))

end Metric

namespace TauCeti

/-- Every metric length space satisfies Property `(Z)`. -/
theorem IsLengthSpace.hasPropertyZ {M : Type*} [MetricSpace M] [TauCeti.IsLengthSpace M] :
    Metric.HasPropertyZ M := by
  intro x y hxy ε hε
  have hd : 0 < dist x y := dist_pos.mpr hxy
  let η : ℝ := min ε 1 * dist x y / 4
  have hη : 0 < η := by positivity
  obtain ⟨γ, hγ, hlen⟩ := TauCeti.IsLengthSpace.exists_eVariationOn_lt_ofReal (x := x) (y := y)
    (r := dist x y + η) (by linarith)
  let φ : ℝ → ℝ := fun t ↦ dist x (γ t)
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    (continuous_const.dist continuous_id).comp_continuousOn hγ.continuousOn
  have hφ0 : φ 0 = 0 := by simp [φ, hγ.source]
  have hφ1 : φ 1 = dist x y := by simp [φ, hγ.target]
  have hmem : dist x y / 2 ∈ Icc (φ 0) (φ 1) := by
    rw [hφ0, hφ1]
    exact ⟨by positivity, half_le_self hd.le⟩
  obtain ⟨t, ht_icc, ht_eq⟩ := intermediate_value_Icc zero_le_one hφ_cont hmem
  let z : M := γ t
  have hxz : dist x z = dist x y / 2 := ht_eq
  have hzy_ge : dist x y / 2 ≤ dist z y := by
    have htri := dist_triangle x z y
    linarith
  have hxz_pos : 0 < dist x z := by linarith
  have hzy_pos : 0 < dist z y := lt_of_lt_of_le (by linarith) hzy_ge
  have hzx : z ≠ x := fun h ↦ by rw [h, dist_self] at hxz_pos; exact hxz_pos.ne' rfl
  have hzy : z ≠ y := fun h ↦ by rw [h, dist_self] at hzy_pos; exact hzy_pos.ne' rfl
  have hvar_split : eVariationOn γ (Icc 0 t) + eVariationOn γ (Icc t 1) =
      eVariationOn γ (Icc 0 1) := by
    have h := eVariationOn.Icc_add_Icc γ (s := Icc 0 1) ht_icc.1 ht_icc.2 (mem_Icc.mpr ht_icc)
    rwa [inter_eq_right.mpr (Icc_subset_Icc le_rfl ht_icc.2),
      inter_eq_right.mpr (Icc_subset_Icc ht_icc.1 le_rfl), inter_self] at h
  have hed1 : edist x z ≤ eVariationOn γ (Icc 0 t) := by
    simpa only [hγ.source] using
      eVariationOn.edist_le γ (left_mem_Icc.mpr ht_icc.1) (right_mem_Icc.mpr ht_icc.1)
  have hed2 : edist z y ≤ eVariationOn γ (Icc t 1) := by
    simpa only [hγ.target] using
      eVariationOn.edist_le γ (left_mem_Icc.mpr ht_icc.2) (right_mem_Icc.mpr ht_icc.2)
  have hsum_ed : edist x z + edist z y < ENNReal.ofReal (dist x y + η) :=
    ((add_le_add hed1 hed2).trans_eq hvar_split).trans_lt hlen
  have hof : ENNReal.ofReal (dist x z + dist z y) < ENNReal.ofReal (dist x y + η) := by
    rwa [ENNReal.ofReal_add dist_nonneg dist_nonneg, ← edist_dist, ← edist_dist]
  have hsum_lt : dist x z + dist z y < dist x y + η :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hof
  have hmin : dist x y / 2 ≤ min (dist x z) (dist z y) := le_min hxz.ge hzy_ge
  have hη_le : η ≤ ε * min (dist x z) (dist z y) := by
    calc
      η = (min ε 1 / 2) * (dist x y / 2) := by dsimp [η]; ring
      _ ≤ ε * (dist x y / 2) :=
        mul_le_mul_of_nonneg_right (by linarith [min_le_left ε 1]) (by positivity)
      _ ≤ ε * min (dist x z) (dist z y) := mul_le_mul_of_nonneg_left hmin hε.le
  exact ⟨z, hzx, hzy, by linarith⟩

/-- Every complete metric space satisfying Property `(Z)` is a length space. -/
theorem isLengthSpace_of_hasPropertyZ {M : Type*} [MetricSpace M] [CompleteSpace M]
    (hZ : Metric.HasPropertyZ M) : TauCeti.IsLengthSpace M := by
  rw [TauCeti.isLengthSpace_iff_exists_isApproxMidpoint]
  intro x₀ y₀ ε hε
  rcases eq_or_ne x₀ y₀ with rfl | hxy
  · exact ⟨x₀, by simp [Metric.isApproxMidpoint_iff, hε.le]⟩
  by_contra hnot_mid
  have hd : 0 < dist x₀ y₀ := dist_pos.mpr hxy
  let d : ℝ := dist x₀ y₀
  let S_set : Set (M × M) :=
    { pq : M × M | dist x₀ pq.1 ≤ d / 2 + ε / 2 ∧ dist y₀ pq.2 ≤ d / 2 + ε / 2 }
  have hS_closed : IsClosed S_set :=
    (isClosed_le (continuous_const.dist continuous_fst) continuous_const).inter
      (isClosed_le (continuous_const.dist continuous_snd) continuous_const)
  have hS_comp : CompleteSpace S_set := hS_closed.completeSpace_coe
  let c : ℝ := min (1 / 4 : ℝ) (ε / (4 * d))
  have hc_pos : 0 < c := lt_min (by norm_num) (div_pos hε (by positivity))
  have hc_le_quarter : c ≤ 1 / 4 := min_le_left _ _
  have hcd_le : c * d ≤ ε / 4 := by
    have hd_ne : d ≠ 0 := hd.ne'
    calc
      c * d ≤ (ε / (4 * d)) * d := mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le
      _ = ε / 4 := by field_simp [hd_ne]
  let β : ℝ := c / 4
  have hβ_pos : 0 < β := by positivity
  let φ : S_set → ℝ :=
      fun pq ↦ (1 + c) * dist pq.val.1 pq.val.2 + dist x₀ pq.val.1 + dist pq.val.2 y₀
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_bdd : BddBelow (range φ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨⟨p, q⟩, _⟩, rfl⟩
    dsimp [φ]
    positivity
  let x₀y₀ : S_set :=
    ⟨(x₀, y₀), ⟨by rw [dist_self]; positivity, by rw [dist_self]; positivity⟩⟩
  obtain ⟨⟨⟨p, q⟩, hpqS⟩, hE_start, hE_min⟩ :=
    hφ_cont.lowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist hφ_bdd hβ_pos x₀y₀
  have hφ_x₀y₀ : φ x₀y₀ = (1 + c) * d := by simp [φ, x₀y₀, d]
  have hφ_pq_le : φ ⟨(p, q), hpqS⟩ ≤ (1 + c) * d := by
    have hnonneg : 0 ≤ β * dist (⟨(p, q), hpqS⟩ : S_set) x₀y₀ :=
      mul_nonneg hβ_pos.le dist_nonneg
    linarith [hE_start, hφ_x₀y₀]
  have htri_d : d ≤ dist x₀ p + dist p q + dist q y₀ := dist_triangle4 x₀ p q y₀
  have hpq_le_d : dist p q ≤ d := by
    have h1 : c * dist p q + (dist x₀ p + dist p q + dist q y₀) ≤ (1 + c) * d := by
      dsimp [φ] at hφ_pq_le
      linarith
    have h2 : c * dist p q ≤ c * d := by linarith
    exact le_of_mul_le_mul_left h2 hc_pos
  have hpq_ne : p ≠ q := by
    intro hEq
    subst hEq
    exact hnot_mid ⟨p, Metric.isApproxMidpoint_iff.mpr
      ⟨by linarith [hpqS.1], by rw [dist_comm p y₀]; linarith [hpqS.2]⟩⟩
  obtain ⟨z, hzp, hzq, hz_ineq⟩ := hZ p q hpq_ne β hβ_pos
  have hmin_le : min (dist p z) (dist z q) ≤ dist p q := by
    have h2 : (2 - β) * min (dist p z) (dist z q) ≤ dist p q := by
      linarith [min_le_left (dist p z) (dist z q), min_le_right (dist p z) (dist z q)]
    have hβ_le : β ≤ 1 / 16 := by dsimp [β]; linarith
    have hmin_nonneg : 0 ≤ min (dist p z) (dist z q) := le_min dist_nonneg dist_nonneg
    nlinarith
  have hz_sum_lt : dist x₀ z + dist z y₀ ≤ d + ε / 4 := by
    have hxz_tri : dist x₀ z ≤ dist x₀ p + dist p z := dist_triangle x₀ p z
    have hzy_tri : dist z y₀ ≤ dist z q + dist q y₀ := dist_triangle z q y₀
    have hβ_le_c : β ≤ c := by dsimp [β]; linarith
    have hbound : dist x₀ p + dist p q + dist q y₀ + c * dist p q ≤ (1 + c) * d := by
      dsimp [φ] at hφ_pq_le
      linarith
    have hprod : β * min (dist p z) (dist z q) ≤ c * dist p q :=
      mul_le_mul hβ_le_c hmin_le (le_min dist_nonneg dist_nonneg) hc_pos.le
    calc
      dist x₀ z + dist z y₀
          ≤ dist x₀ p + (dist p z + dist z q) + dist q y₀ := by linarith
      _ ≤ dist x₀ p + (dist p q + β * min (dist p z) (dist z q)) + dist q y₀ := by linarith
      _ ≤ dist x₀ p + (dist p q + c * dist p q) + dist q y₀ := by linarith
      _ ≤ (1 + c) * d := by linarith
      _ = d + c * d := by ring
      _ ≤ d + ε / 4 := by linarith
  have hz_side : dist x₀ z ≤ d / 2 + ε / 2 ∨ dist y₀ z ≤ d / 2 + ε / 2 := by
    by_contra hboth
    push Not at hboth
    rw [dist_comm y₀ z] at hboth
    linarith
  rcases hz_side with hzx_le | hzy_le
  · let zq : S_set := ⟨(z, q), ⟨hzx_le, hpqS.2⟩⟩
    have hz_ne : zq ≠ ⟨(p, q), hpqS⟩ := fun h ↦
      hzp (congrArg (fun u : S_set ↦ u.val.1) h)
    have hlt := hE_min zq hz_ne
    have hdist_eq : dist zq ⟨(p, q), hpqS⟩ = dist z p := by
      change max (dist z p) (dist q q) = dist z p
      rw [dist_self]
      exact max_eq_left dist_nonneg
    rw [hdist_eq] at hlt
    have hxz_tri : dist x₀ z ≤ dist x₀ p + dist p z := dist_triangle x₀ p z
    have hcancel : (1 + c) * dist p q < (1 + c) * dist z q + (1 + β) * dist p z := by
      dsimp [φ, zq] at hlt
      rw [dist_comm z p] at hlt
      linarith
    have hZ_z : (1 - β) * dist p z + dist z q ≤ dist p q := by
      have hmin : min (dist p z) (dist z q) ≤ dist p z := min_le_left _ _
      nlinarith
    have hmul : (1 + c) * ((1 - β) * dist p z + dist z q) ≤ (1 + c) * dist p q :=
      mul_le_mul_of_nonneg_left hZ_z (by linarith)
    have hpz_pos : 0 < dist p z := dist_pos.mpr hzp.symm
    have hcoeff : (1 + c) * (1 - β) < 1 + β := by
      have h1 : (1 + c) * (1 - β) * dist p z < (1 + β) * dist p z := by linarith
      exact lt_of_mul_lt_mul_right h1 hpz_pos.le
    dsimp [β] at hcoeff
    nlinarith
  · let pz : S_set := ⟨(p, z), ⟨hpqS.1, hzy_le⟩⟩
    have hz_ne : pz ≠ ⟨(p, q), hpqS⟩ := fun h ↦
      hzq (congrArg (fun u : S_set ↦ u.val.2) h)
    have hlt := hE_min pz hz_ne
    have hdist_eq : dist pz ⟨(p, q), hpqS⟩ = dist z q := by
      change max (dist p p) (dist z q) = dist z q
      rw [dist_self]
      exact max_eq_right dist_nonneg
    rw [hdist_eq] at hlt
    have hzy_tri : dist z y₀ ≤ dist z q + dist q y₀ := dist_triangle z q y₀
    have hcancel : (1 + c) * dist p q < (1 + c) * dist p z + (1 + β) * dist z q := by
      dsimp [φ, pz] at hlt
      linarith
    have hZ_z : dist p z + (1 - β) * dist z q ≤ dist p q := by
      have hmin : min (dist p z) (dist z q) ≤ dist z q := min_le_right _ _
      nlinarith
    have hmul : (1 + c) * (dist p z + (1 - β) * dist z q) ≤ (1 + c) * dist p q :=
      mul_le_mul_of_nonneg_left hZ_z (by linarith)
    have hzq_pos : 0 < dist z q := dist_pos.mpr hzq
    have hcoeff : (1 + c) * (1 - β) < 1 + β := by
      have h1 : (1 + c) * (1 - β) * dist z q < (1 + β) * dist z q := by linarith
      exact lt_of_mul_lt_mul_right h1 hzq_pos.le
    dsimp [β] at hcoeff
    nlinarith

end TauCeti

end PropertyZ

section LD2PToPropertyZ

namespace NormedSpace

private lemma norm_molecule_sub_molecule_le {M : Type*} [MetricSpace M] (p₀ : M)
    {u v x y : M} (huv : u ≠ v) (hxy : x ≠ y) :
    ‖LipschitzFree.molecule p₀ u v - LipschitzFree.molecule p₀ x y‖ ≤
      2 * (dist u x + dist v y) / dist x y := by
  have huv_pos : 0 < dist u v := dist_pos.mpr huv
  have hxy_pos : 0 < dist x y := dist_pos.mpr hxy
  let d : ℝ := dist x y
  let duv : ℝ := dist u v
  have hd_pos : 0 < d := hxy_pos
  have hduv_pos : 0 < duv := huv_pos
  have hsplit :
      LipschitzFree.molecule p₀ u v - LipschitzFree.molecule p₀ x y =
        (duv⁻¹ - d⁻¹) • (LipschitzFree.dirac p₀ u - LipschitzFree.dirac p₀ v) +
          d⁻¹ • ((LipschitzFree.dirac p₀ u - LipschitzFree.dirac p₀ x) -
            (LipschitzFree.dirac p₀ v - LipschitzFree.dirac p₀ y)) := by
    dsimp [d, duv]
    rw [LipschitzFree.molecule_def, LipschitzFree.molecule_def, sub_smul, smul_sub, smul_sub,
      smul_sub, smul_sub, smul_sub, smul_sub]
    abel
  have hnorm1 :
      ‖(duv⁻¹ - d⁻¹) • (LipschitzFree.dirac p₀ u - LipschitzFree.dirac p₀ v)‖ ≤
        (dist u x + dist v y) / d := by
    rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm, LipschitzFree.dist_dirac]
    have hmul_eq : |duv⁻¹ - d⁻¹| * duv = |d - duv| / d := by
      have hid : (duv⁻¹ - d⁻¹) * duv = (d - duv) / d := by
        field_simp [hduv_pos.ne', hd_pos.ne']
      calc
        |duv⁻¹ - d⁻¹| * duv = |duv⁻¹ - d⁻¹| * |duv| := by rw [abs_of_pos hduv_pos]
        _ = |(duv⁻¹ - d⁻¹) * duv| := (abs_mul _ _).symm
        _ = |(d - duv) / d| := by rw [hid]
        _ = |d - duv| / |d| := abs_div _ _
        _ = |d - duv| / d := by rw [abs_of_pos hd_pos]
    have hdiff : |d - duv| ≤ dist u x + dist v y := by
      have h1 : d ≤ dist x u + duv + dist v y := dist_triangle4 x u v y
      have h2 : duv ≤ dist u x + d + dist y v := dist_triangle4 u x y v
      rw [dist_comm x u] at h1
      rw [dist_comm y v] at h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    change |duv⁻¹ - d⁻¹| * duv ≤ (dist u x + dist v y) / d
    rw [hmul_eq]
    exact div_le_div_of_nonneg_right hdiff hd_pos.le
  have hnorm2 :
      ‖d⁻¹ • ((LipschitzFree.dirac p₀ u - LipschitzFree.dirac p₀ x) -
          (LipschitzFree.dirac p₀ v - LipschitzFree.dirac p₀ y))‖ ≤
        (dist u x + dist v y) / d := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), inv_mul_eq_div]
    have htri :
        ‖(LipschitzFree.dirac p₀ u - LipschitzFree.dirac p₀ x) -
            (LipschitzFree.dirac p₀ v - LipschitzFree.dirac p₀ y)‖ ≤
          dist u x + dist v y := by
      calc
        ‖(LipschitzFree.dirac p₀ u - LipschitzFree.dirac p₀ x) -
              (LipschitzFree.dirac p₀ v - LipschitzFree.dirac p₀ y)‖
            ≤ ‖LipschitzFree.dirac p₀ u - LipschitzFree.dirac p₀ x‖ +
              ‖LipschitzFree.dirac p₀ v - LipschitzFree.dirac p₀ y‖ := norm_sub_le _ _
        _ = dist u x + dist v y := by
              rw [← dist_eq_norm, ← dist_eq_norm, LipschitzFree.dist_dirac,
                LipschitzFree.dist_dirac]
    exact div_le_div_of_nonneg_right htri hd_pos.le
  calc
    ‖LipschitzFree.molecule p₀ u v - LipschitzFree.molecule p₀ x y‖
        ≤ ‖(duv⁻¹ - d⁻¹) • (LipschitzFree.dirac p₀ u - LipschitzFree.dirac p₀ v)‖ +
          ‖d⁻¹ • ((LipschitzFree.dirac p₀ u - LipschitzFree.dirac p₀ x) -
            (LipschitzFree.dirac p₀ v - LipschitzFree.dirac p₀ y))‖ := by
              rw [hsplit]; exact norm_add_le _ _
    _ ≤ (dist u x + dist v y) / d + (dist u x + dist v y) / d := add_le_add hnorm1 hnorm2
    _ = 2 * (dist u x + dist v y) / d := by ring

private lemma dist_other_ge_of_not_propertyZ_aux {M : Type*} [MetricSpace M] {a b z : M}
    (hab : a ≠ b) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hfail : ∀ w : M, w ≠ a → w ≠ b →
      dist a b + ε * min (dist a w) (dist w b) < dist a w + dist w b)
    (hz_ball : (1 - ε / 10) * dist z a < dist a b / 2) :
    dist z a ≤ dist z b ∧ dist a b - (1 - ε) * dist z a ≤ dist z b := by
  let lam : ℝ := 1 - ε / 10
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith
  have hdab : 0 < dist a b := dist_pos.mpr hab
  have hz_ball_lam : lam * dist z a < dist a b / 2 := hz_ball
  have hz_le : dist z a ≤ dist z b := by
    by_contra hlt
    push Not at hlt
    have hzb_ball : lam * dist z b < dist a b / 2 :=
      (mul_lt_mul_of_pos_left hlt hlam_pos).trans hz_ball_lam
    have hza_ne : z ≠ a := by
      intro hza_eq
      rw [hza_eq, dist_self] at hlt
      linarith [dist_nonneg (x := a) (y := b)]
    have hzb_ne : z ≠ b := by
      intro hzb_eq
      have hba : lam * dist b a < dist a b / 2 := hzb_eq ▸ hz_ball_lam
      rw [dist_comm b a] at hba
      have hlam_ge : (9 / 10 : ℝ) ≤ lam := by dsimp [lam]; linarith
      have hm := mul_le_mul_of_nonneg_right hlam_ge hdab.le
      linarith
    have hz_fail := hfail z hza_ne hzb_ne
    have hlt_az : dist z b ≤ dist a z := by rw [dist_comm a z]; exact hlt.le
    rw [min_eq_right hlt_az, dist_comm a z] at hz_fail
    have hsum_lam : lam * (dist z a + dist z b) < dist a b := by
      calc
        lam * (dist z a + dist z b) = lam * dist z a + lam * dist z b := mul_add _ _ _
        _ < dist a b / 2 + dist a b / 2 := add_lt_add hz_ball_lam hzb_ball
        _ = dist a b := add_halves _
    have h1 : lam * (dist a b + ε * dist z b) < lam * (dist z a + dist z b) :=
      mul_lt_mul_of_pos_left hz_fail hlam_pos
    have htri : dist a b ≤ dist z a + dist z b := by
      rw [dist_comm z a]; exact dist_triangle a z b
    have hzb_ge : (2 / 5 : ℝ) * dist a b ≤ dist z b := by
      have hza_lt : dist z a < (5 / 9 : ℝ) * dist a b := by
        have hlam_ge : (9 / 10 : ℝ) ≤ lam := by dsimp [lam]; linarith
        have hm := mul_le_mul_of_nonneg_right hlam_ge (dist_nonneg (x := z) (y := a))
        linarith [hz_ball_lam, hm]
      linarith
    have hmul_ε : ε * ((2 / 5 : ℝ) * dist a b) ≤ ε * dist z b :=
      mul_le_mul_of_nonneg_left hzb_ge hε0.le
    have hmul_lam : lam * (dist a b + ε * ((2 / 5 : ℝ) * dist a b)) ≤
        lam * (dist a b + ε * dist z b) :=
      mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le
    have hid : lam * (dist a b + ε * ((2 / 5 : ℝ) * dist a b)) =
        dist a b + ((3 / 10 : ℝ) * ε - ε ^ 2 / 25) * dist a b := by
      dsimp [lam]; ring
    have hpos_rem : 0 ≤ ((3 / 10 : ℝ) * ε - ε ^ 2 / 25) * dist a b := by
      have hsq : ε ^ 2 ≤ ε := by
        calc
          ε ^ 2 = ε * ε := sq ε
          _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hε1 hε0.le
          _ = ε := mul_one ε
      exact mul_nonneg (by linarith) hdab.le
    linarith
  refine ⟨hz_le, ?_⟩
  rcases eq_or_ne z a with rfl | hza
  · simp
  · have hzb_ne : z ≠ b := by
      intro hzb_eq
      have hba : dist b a ≤ 0 := by simpa [hzb_eq] using hz_le
      rw [dist_comm b a] at hba
      linarith
    have hz_fail := hfail z hza hzb_ne
    have hz_le' : dist a z ≤ dist z b := by rw [dist_comm a z]; exact hz_le
    rw [min_eq_left hz_le', dist_comm a z] at hz_fail
    linarith

private lemma neg_of_not_propertyZ_one_lip {M : Type*} [MetricSpace M] {x y : M} (hxy : x ≠ y)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hfail : ∀ z : M, z ≠ x → z ≠ y →
      dist x y + ε * min (dist x z) (dist z y) < dist x z + dist z y) :
    let d : ℝ := dist x y
    let lam : ℝ := 1 - ε / 10
    let f₀ : M → ℝ := fun z ↦ max 0 (d / 2 - lam * dist z x) - max 0 (d / 2 - lam * dist z y)
    (∀ u v : M, |f₀ u - f₀ v| ≤ dist u v) ∧
    (∀ u v : M, u ≠ v →
      lam * dist u x < d / 2 → lam * dist v y < d / 2 →
      (dist u v)⁻¹ * (f₀ u - f₀ v) ≤ 1 - (ε / 10) * (dist u x + dist v y) / dist u v) ∧
    (∀ u v : M, u ≠ v →
      ¬ (lam * dist u x < d / 2 ∧ lam * dist v y < d / 2) →
      (dist u v)⁻¹ * (f₀ u - f₀ v) ≤ lam) := by
  intro d lam f₀
  have hd : 0 < d := dist_pos.mpr hxy
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith
  have hlam_lt : lam < 1 := by dsimp [lam]; linarith
  have hlam_le : lam ≤ 1 := hlam_lt.le
  let fPlus : M → ℝ := fun z ↦ max 0 (d / 2 - lam * dist z x)
  let fMinus : M → ℝ := fun z ↦ max 0 (d / 2 - lam * dist z y)
  have hfPlus_nonneg : ∀ z, 0 ≤ fPlus z := fun z ↦ le_max_left _ _
  have hfMinus_nonneg : ∀ z, 0 ≤ fMinus z := fun z ↦ le_max_left _ _
  have hfPlus_lip : ∀ u v : M, |fPlus u - fPlus v| ≤ lam * dist u v := fun u v ↦ by
    have h1 : |(d / 2 - lam * dist u x) - (d / 2 - lam * dist v x)| ≤ lam * dist u v := by
      have heq : (d / 2 - lam * dist u x) - (d / 2 - lam * dist v x) =
          lam * (dist v x - dist u x) := by ring
      rw [heq, abs_mul, abs_of_pos hlam_pos]
      exact mul_le_mul_of_nonneg_left ((abs_dist_sub_le v u x).trans_eq (dist_comm v u))
        hlam_pos.le
    change |max 0 (d / 2 - lam * dist u x) - max 0 (d / 2 - lam * dist v x)| ≤ lam * dist u v
    rw [max_comm 0 (d / 2 - lam * dist u x), max_comm 0 (d / 2 - lam * dist v x)]
    exact (abs_max_sub_max_le_abs (d / 2 - lam * dist u x) (d / 2 - lam * dist v x) 0).trans h1
  have hfMinus_lip : ∀ u v : M, |fMinus u - fMinus v| ≤ lam * dist u v := fun u v ↦ by
    have h1 : |(d / 2 - lam * dist u y) - (d / 2 - lam * dist v y)| ≤ lam * dist u v := by
      have heq : (d / 2 - lam * dist u y) - (d / 2 - lam * dist v y) =
          lam * (dist v y - dist u y) := by ring
      rw [heq, abs_mul, abs_of_pos hlam_pos]
      exact mul_le_mul_of_nonneg_left ((abs_dist_sub_le v u y).trans_eq (dist_comm v u))
        hlam_pos.le
    change |max 0 (d / 2 - lam * dist u y) - max 0 (d / 2 - lam * dist v y)| ≤ lam * dist u v
    rw [max_comm 0 (d / 2 - lam * dist u y), max_comm 0 (d / 2 - lam * dist v y)]
    exact (abs_max_sub_max_le_abs (d / 2 - lam * dist u y) (d / 2 - lam * dist v y) 0).trans h1
  have hsupp_x : ∀ z : M, lam * dist z x < d / 2 → fMinus z = 0 := fun z hz ↦ by
    have hzy_est : d - (1 - ε) * dist z x ≤ dist z y :=
      (dist_other_ge_of_not_propertyZ_aux hxy hε0 hε1 hfail hz).2
    have hmul1 : (1 - ε) * (lam * dist z x) ≤ (1 - ε) * (d / 2) :=
      mul_le_mul_of_nonneg_left hz.le (by linarith)
    have hmul2 : lam * (d - (1 - ε) * dist z x) ≤ lam * dist z y :=
      mul_le_mul_of_nonneg_left hzy_est hlam_pos.le
    have hid1 : lam * (d - (1 - ε) * dist z x) = lam * d - (1 - ε) * (lam * dist z x) := by ring
    have hid2 : lam * d - (1 - ε) * (d / 2) = d / 2 + (2 / 5 : ℝ) * (ε * d) := by
      dsimp [lam]; ring
    have hεd_nonneg : 0 ≤ ε * d := mul_nonneg hε0.le hd.le
    exact max_eq_left (by linarith)
  have hsupp_y : ∀ z : M, lam * dist z y < d / 2 → fPlus z = 0 := fun z hz ↦ by
    have hfail_symm : ∀ w : M, w ≠ y → w ≠ x →
        dist y x + ε * min (dist y w) (dist w x) < dist y w + dist w x := fun w hwy hwx ↦ by
      rw [dist_comm y x, dist_comm y w, dist_comm w x, min_comm, add_comm (dist w y) (dist x w)]
      exact hfail w hwx hwy
    have hz' : lam * dist z y < dist y x / 2 := by simpa [dist_comm y x] using hz
    have hzx_est : d - (1 - ε) * dist z y ≤ dist z x := by
      simpa [d, dist_comm y x] using
        (dist_other_ge_of_not_propertyZ_aux hxy.symm hε0 hε1 hfail_symm hz').2
    have hmul1 : (1 - ε) * (lam * dist z y) ≤ (1 - ε) * (d / 2) :=
      mul_le_mul_of_nonneg_left hz.le (by linarith)
    have hmul2 : lam * (d - (1 - ε) * dist z y) ≤ lam * dist z x :=
      mul_le_mul_of_nonneg_left hzx_est hlam_pos.le
    have hid1 : lam * (d - (1 - ε) * dist z y) = lam * d - (1 - ε) * (lam * dist z y) := by ring
    have hid2 : lam * d - (1 - ε) * (d / 2) = d / 2 + (2 / 5 : ℝ) * (ε * d) := by
      dsimp [lam]; ring
    have hεd_nonneg : 0 ≤ ε * d := mul_nonneg hε0.le hd.le
    exact max_eq_left (by linarith)
  have hcross_bound : ∀ u v : M, lam * dist u x < d / 2 → lam * dist v y < d / 2 →
      f₀ u - f₀ v ≤ dist u v - (ε / 10) * (dist u x + dist v y) := by
    intro u v hu hv
    have hu_minus : fMinus u = 0 := hsupp_x u hu
    have hv_plus : fPlus v = 0 := hsupp_y v hv
    have hu_plus : fPlus u = d / 2 - lam * dist u x := max_eq_right (by linarith)
    have hv_minus : fMinus v = d / 2 - lam * dist v y := max_eq_right (by linarith)
    have hmain1 : f₀ u - f₀ v = d - lam * (dist u x + dist v y) := by
      change (fPlus u - fMinus u) - (fPlus v - fMinus v) = d - lam * (dist u x + dist v y)
      rw [hu_minus, hv_plus, hu_plus, hv_minus]
      ring
    have hfail_symm : ∀ w : M, w ≠ y → w ≠ x →
        dist y x + ε * min (dist y w) (dist w x) < dist y w + dist w x := fun w hwy hwx ↦ by
      rw [dist_comm y x, dist_comm y w, dist_comm w x, min_comm, add_comm (dist w y) (dist x w)]
      exact hfail w hwx hwy
    have hu_est := (dist_other_ge_of_not_propertyZ_aux hxy hε0 hε1 hfail hu).2
    have hv_est := (dist_other_ge_of_not_propertyZ_aux hxy.symm hε0 hε1 hfail_symm (by
      simpa [dist_comm y x] using hv)).2
    rw [dist_comm y x] at hv_est
    have htri1 : dist u y ≤ dist u v + dist v y := dist_triangle u v y
    have htri2 : dist v x ≤ dist u v + dist u x := by
      rw [dist_comm u v]; exact dist_triangle v u x
    have hduv_ge : d - (1 - ε / 2) * (dist u x + dist v y) ≤ dist u v := by linarith
    have hsum_nonneg : 0 ≤ dist u x + dist v y := add_nonneg dist_nonneg dist_nonneg
    have h310 : 0 ≤ (3 * ε / 10) * (dist u x + dist v y) :=
      mul_nonneg (by positivity) hsum_nonneg
    have hid : d - lam * (dist u x + dist v y) =
        d - (1 - ε / 2) * (dist u x + dist v y) -
          (ε / 10) * (dist u x + dist v y) - (3 * ε / 10) * (dist u x + dist v y) := by
      dsimp [lam]; ring
    linarith
  have hnoncross_lip : ∀ u v : M,
      ¬ (lam * dist u x < d / 2 ∧ lam * dist v y < d / 2) →
      f₀ u - f₀ v ≤ lam * dist u v := by
    intro u v hnot
    by_cases hu : lam * dist u x < d / 2
    · have hv : ¬ (lam * dist v y < d / 2) := fun hv' ↦ hnot ⟨hu, hv'⟩
      have hu_minus : fMinus u = 0 := hsupp_x u hu
      have hv_minus : fMinus v = 0 := max_eq_left (by linarith [not_lt.mp hv])
      have hdiff : f₀ u - f₀ v = fPlus u - fPlus v := by
        change (fPlus u - fMinus u) - (fPlus v - fMinus v) = fPlus u - fPlus v
        rw [hu_minus, hv_minus]; ring
      rw [hdiff]
      exact (le_abs_self _).trans (hfPlus_lip u v)
    · have hu_plus : fPlus u = 0 := max_eq_left (by linarith [not_lt.mp hu])
      by_cases hv : lam * dist v y < d / 2
      · have hv_plus : fPlus v = 0 := hsupp_y v hv
        have hdiff : f₀ u - f₀ v = fMinus v - fMinus u := by
          change (fPlus u - fMinus u) - (fPlus v - fMinus v) = fMinus v - fMinus u
          rw [hu_plus, hv_plus]; ring
        rw [hdiff]
        exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact hfMinus_lip u v)
      · have hv_minus : fMinus v = 0 := max_eq_left (by linarith [not_lt.mp hv])
        change (fPlus u - fMinus u) - (fPlus v - fMinus v) ≤ lam * dist u v
        rw [hu_plus, hv_minus]
        have h1 : 0 - fMinus u - (fPlus v - 0) ≤ 0 := by
          linarith [hfMinus_nonneg u, hfPlus_nonneg v]
        exact h1.trans (mul_nonneg hlam_pos.le dist_nonneg)
  have hmain_lip : ∀ u v : M, |f₀ u - f₀ v| ≤ dist u v := by
    intro u v
    rw [abs_le]
    have hupper : ∀ a b : M, f₀ a - f₀ b ≤ dist a b := fun a b ↦ by
      by_cases hcross : lam * dist a x < d / 2 ∧ lam * dist b y < d / 2
      · exact (hcross_bound a b hcross.1 hcross.2).trans (by
          linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ ε / 10)
            (add_nonneg (dist_nonneg (x := a) (y := x)) (dist_nonneg (x := b) (y := y)))])
      · exact (hnoncross_lip a b hcross).trans (mul_le_of_le_one_left dist_nonneg hlam_le)
    refine ⟨?_, hupper u v⟩
    have hvu := hupper v u
    rw [dist_comm v u] at hvu
    linarith
  refine ⟨hmain_lip, fun u v huv hu hv ↦ ?_, fun u v huv hnot ↦ ?_⟩
  · have hpos : 0 < dist u v := dist_pos.mpr huv
    have hcross := hcross_bound u v hu hv
    have hmul : (dist u v)⁻¹ * (f₀ u - f₀ v) ≤
        (dist u v)⁻¹ * (dist u v - (ε / 10) * (dist u x + dist v y)) :=
      mul_le_mul_of_nonneg_left hcross (inv_pos.mpr hpos).le
    have hid : (dist u v)⁻¹ * (dist u v - (ε / 10) * (dist u x + dist v y)) =
        1 - (ε / 10) * (dist u x + dist v y) / dist u v := by
      field_simp [hpos.ne']
    exact hmul.trans_eq hid
  · have hpos : 0 < dist u v := dist_pos.mpr huv
    have hle := hnoncross_lip u v hnot
    have hmul : (dist u v)⁻¹ * (f₀ u - f₀ v) ≤ (dist u v)⁻¹ * (lam * dist u v) :=
      mul_le_mul_of_nonneg_left hle (inv_pos.mpr hpos).le
    have hlam_inv : (dist u v)⁻¹ * (lam * dist u v) = lam := by
      rw [mul_left_comm, inv_mul_cancel₀ hpos.ne', mul_one]
    exact hmul.trans_eq hlam_inv

/-- If `LipschitzFree M p₀` has `PaperLib.NormedSpace.HasLD2P`, then `M` satisfies
`Metric.HasPropertyZ`. -/
theorem hasPropertyZ_of_hasLD2P_lipschitzFree {M : Type*} [MetricSpace M] (p₀ : M)
    (hLD2P : PaperLib.NormedSpace.HasLD2P (LipschitzFree M p₀)) : Metric.HasPropertyZ M := by
  classical
  by_contra hnotZ
  rw [Metric.hasPropertyZ_iff] at hnotZ
  push Not at hnotZ
  obtain ⟨x, y, hxy, ε₀, hε₀_pos, hfail₀⟩ := hnotZ
  let ε : ℝ := min ε₀ 1
  have hε_pos : 0 < ε := lt_min hε₀_pos zero_lt_one
  have hε_le : ε ≤ 1 := min_le_right _ _
  have hfail : ∀ z : M, z ≠ x → z ≠ y →
      dist x y + ε * min (dist x z) (dist z y) < dist x z + dist z y := by
    intro z hzx hzy
    have h1 := hfail₀ z hzx hzy
    have hmin_nonneg : 0 ≤ min (dist x z) (dist z y) := le_min dist_nonneg dist_nonneg
    have h2 : ε * min (dist x z) (dist z y) ≤ ε₀ * min (dist x z) (dist z y) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hmin_nonneg
    linarith
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have hNontriv : Nontrivial M := ⟨⟨x, y, hxy⟩⟩
  let d : ℝ := dist x y
  let lam : ℝ := 1 - ε / 10
  let f₀ : M → ℝ := fun z ↦ max 0 (d / 2 - lam * dist z x) - max 0 (d / 2 - lam * dist z y)
  obtain ⟨hf₀_lip, hcross_mol, hnoncross_mol⟩ :=
    neg_of_not_propertyZ_one_lip hxy hε_pos hε_le hfail
  let f : LipZeroMap M p₀ ℝ := LipZeroMap.mkOfIsLipschitz (fun z ↦ f₀ z - f₀ p₀)
    (Metric.isLipschitz_iff_exists_real.mpr ⟨1, zero_le_one, fun u v ↦ by
      rw [one_mul, Real.dist_eq, show (f₀ u - f₀ p₀) - (f₀ v - f₀ p₀) = f₀ u - f₀ v by ring]
      exact hf₀_lip u v⟩)
    (sub_self _)
  have hf_norm_le : ‖f‖ ≤ 1 := (LipZeroMap.norm_le_iff zero_le_one).mpr fun u v ↦ by
    rw [one_mul, Real.norm_eq_abs]
    simp only [f, LipZeroMap.coe_mkOfIsLipschitz]
    rw [show (f₀ u - f₀ p₀) - (f₀ v - f₀ p₀) = f₀ u - f₀ v by ring]
    exact hf₀_lip u v
  have hf_xy : f x - f y = d := by
    simp only [f, LipZeroMap.coe_mkOfIsLipschitz]
    have hlam_ge : (9 / 10 : ℝ) ≤ lam := by dsimp [lam]; linarith
    have hlam_d : d / 2 ≤ lam * d := by
      have h1 : (9 / 10 : ℝ) * d ≤ lam * d := mul_le_mul_of_nonneg_right hlam_ge hd.le
      linarith
    have hx_val : f₀ x = d / 2 := by
      have h1 : d / 2 - lam * dist x y ≤ 0 := by dsimp [d] at hlam_d; linarith
      simp [f₀, dist_self, max_eq_right (by positivity : (0 : ℝ) ≤ d / 2), max_eq_left h1]
    have hy_val : f₀ y = -(d / 2) := by
      have h1 : d / 2 - lam * dist y x ≤ 0 := by rw [dist_comm y x]; dsimp [d] at hlam_d; linarith
      simp [f₀, dist_self, max_eq_right (by positivity : (0 : ℝ) ≤ d / 2), max_eq_left h1]
    rw [show (f₀ x - f₀ p₀) - (f₀ y - f₀ p₀) = f₀ x - f₀ y by ring, hx_val, hy_val]
    ring
  have hf_norm_ge : 1 ≤ ‖f‖ :=
    LipZeroMap.le_norm_of_mul_dist_le hd (by rw [Real.norm_eq_abs, hf_xy, abs_of_pos hd]; simp)
  have hf_norm : ‖f‖ = 1 := le_antisymm hf_norm_le hf_norm_ge
  let xStar : StrongDual ℝ (LipschitzFree M p₀) := (LipschitzFree.dualEquiv M p₀).symm f
  have hxStar_sphere : xStar ∈ Metric.sphere (0 : StrongDual ℝ (LipschitzFree M p₀)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    simpa [xStar] using hf_norm
  have hxStar_norm : ‖xStar‖ = 1 := by simpa [Metric.mem_sphere] using hxStar_sphere
  let β : ℝ := ε / 480
  have hβ_pos : 0 < β := by positivity
  have hβ_lt : β < ε / 10 := by dsimp [β]; linarith
  let α : ℝ := β / 16
  have hα_pos : 0 < α := by positivity
  have hmol_close : ∀ u v : M, u ≠ v →
      1 - β < xStar (LipschitzFree.molecule p₀ u v) →
      ‖LipschitzFree.molecule p₀ u v - LipschitzFree.molecule p₀ x y‖ ≤ 1 / 8 := by
    intro u v huv hval
    have hval' : 1 - β < (dist u v)⁻¹ * (f₀ u - f₀ v) := by
      rw [show xStar (LipschitzFree.molecule p₀ u v) = (dist u v)⁻¹ * (f u - f v) from
        LipschitzFree.dualEquiv_symm_molecule p₀ f u v] at hval
      simpa [f, LipZeroMap.coe_mkOfIsLipschitz] using hval
    have hu_lt : lam * dist u x < d / 2 := by
      by_contra hnot
      have hle := hnoncross_mol u v huv fun h ↦ hnot h.1
      dsimp [lam] at hle
      linarith
    have hv_lt : lam * dist v y < d / 2 := by
      by_contra hnot
      have hle := hnoncross_mol u v huv fun h ↦ hnot h.2
      dsimp [lam] at hle
      linarith
    have hcross := hcross_mol u v huv hu_lt hv_lt
    have hratio : (ε / 10) * (dist u x + dist v y) / dist u v < β := by linarith
    have hduv_pos : 0 < dist u v := dist_pos.mpr huv
    have hduv_le : dist u v ≤ 3 * d := by
      have hlam_ge : (9 / 10 : ℝ) ≤ lam := by dsimp [lam]; linarith
      have hux_mul : (9 / 10 : ℝ) * dist u x ≤ lam * dist u x :=
        mul_le_mul_of_nonneg_right hlam_ge dist_nonneg
      have hvy_mul : (9 / 10 : ℝ) * dist v y ≤ lam * dist v y :=
        mul_le_mul_of_nonneg_right hlam_ge dist_nonneg
      have hux_le : dist u x ≤ d := by linarith
      have hvy_le : dist v y ≤ d := by linarith
      have htri : dist u v ≤ dist u x + d + dist y v := dist_triangle4 u x y v
      rw [dist_comm y v] at htri
      linarith
    have hsum_uv : (ε / 10) * (dist u x + dist v y) < β * dist u v := by
      rwa [div_lt_iff₀ hduv_pos] at hratio
    have hsum_d : dist u x + dist v y ≤ 30 * β / ε * d := by
      have h1 : (ε / 10) * (dist u x + dist v y) ≤ 3 * β * d := by
        have hβd : β * dist u v ≤ β * (3 * d) :=
          mul_le_mul_of_nonneg_left hduv_le hβ_pos.le
        linarith
      have h2 : dist u x + dist v y ≤ (3 * β * d) / (ε / 10) :=
        (le_div_iff₀' (by positivity)).mpr h1
      calc
        dist u x + dist v y ≤ (3 * β * d) / (ε / 10) := h2
        _ = 30 * β / ε * d := by ring
    have hβ_bd : 30 * β / ε = 1 / 16 := by dsimp [β]; field_simp [hε_pos.ne']; norm_num
    have hd_ne : d ≠ 0 := hd.ne'
    have hclose := norm_molecule_sub_molecule_le p₀ huv hxy
    calc
      ‖LipschitzFree.molecule p₀ u v - LipschitzFree.molecule p₀ x y‖
          ≤ 2 * (dist u x + dist v y) / d := hclose
      _ ≤ 2 * (30 * β / ε * d) / d :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_d (by norm_num)) hd.le
      _ = 2 * (30 * β / ε) := by field_simp [hd_ne]
      _ = 1 / 8 := by rw [hβ_bd]; norm_num
  have hslice_near : ∀ μ ∈ PaperLib.NormedSpace.slice xStar α,
      ‖μ - LipschitzFree.molecule p₀ x y‖ < 1 / 2 := by
    intro μ hμ
    rw [PaperLib.NormedSpace.mem_slice_iff] at hμ
    obtain ⟨hμ_norm, hμ_val⟩ := hμ
    let δ : ℝ := min (1 / 8 : ℝ) ((xStar μ - (1 - α)) / 4)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
    obtain ⟨μ₀, hμ₀_span, hμ₀_ball⟩ := Metric.mem_closure_iff.mp
      ((LipschitzFree.dense_span_range_dirac p₀).closure_eq ▸ Set.mem_univ μ) δ hδ_pos
    have hμ₀_dist : ‖μ - μ₀‖ < δ := by simpa [dist_eq_norm] using hμ₀_ball
    have hμ₀_norm_le : ‖μ₀‖ ≤ 1 + δ := by
      calc
        ‖μ₀‖ = ‖μ - (μ - μ₀)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖μ‖ + ‖μ - μ₀‖ := norm_sub_le _ _
        _ ≤ 1 + δ := add_le_add hμ_norm hμ₀_dist.le
    let μ₁ : LipschitzFree M p₀ := (1 + δ)⁻¹ • μ₀
    have hμ₁_span : μ₁ ∈ Submodule.span ℝ (Set.range (LipschitzFree.dirac p₀)) :=
      Submodule.smul_mem _ _ hμ₀_span
    have h1δ_pos : 0 < 1 + δ := by linarith
    have hμ₁_norm : ‖μ₁‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1δ_pos.le)]
      calc
        (1 + δ)⁻¹ * ‖μ₀‖ ≤ (1 + δ)⁻¹ * (1 + δ) :=
          mul_le_mul_of_nonneg_left hμ₀_norm_le (inv_nonneg.mpr h1δ_pos.le)
        _ = 1 := inv_mul_cancel₀ h1δ_pos.ne'
    have hμ₀_μ₁_dist : ‖μ₀ - μ₁‖ ≤ δ := by
      have h1 : (1 : ℝ) - (1 + δ)⁻¹ = δ / (1 + δ) := by
        field_simp [h1δ_pos.ne']; ring
      have hid : μ₀ - μ₁ = (δ / (1 + δ)) • μ₀ := by
        calc
          μ₀ - μ₁ = (1 : ℝ) • μ₀ - (1 + δ)⁻¹ • μ₀ := by rw [one_smul]
          _ = ((1 : ℝ) - (1 + δ)⁻¹) • μ₀ := (sub_smul _ _ _).symm
          _ = (δ / (1 + δ)) • μ₀ := by rw [h1]
      rw [hid, norm_smul, Real.norm_of_nonneg (div_nonneg hδ_pos.le h1δ_pos.le)]
      calc
        δ / (1 + δ) * ‖μ₀‖ ≤ δ / (1 + δ) * (1 + δ) :=
          mul_le_mul_of_nonneg_left hμ₀_norm_le (div_nonneg hδ_pos.le h1δ_pos.le)
        _ = δ := div_mul_cancel₀ _ h1δ_pos.ne'
    have hμ₁_dist : ‖μ - μ₁‖ < 2 * δ := by
      calc
        ‖μ - μ₁‖ = ‖(μ - μ₀) + (μ₀ - μ₁)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖μ - μ₀‖ + ‖μ₀ - μ₁‖ := norm_add_le _ _
        _ < δ + δ := by linarith
        _ = 2 * δ := by ring
    have hxStar_μ₁ : 1 - α < xStar μ₁ := by
      have hdiff : |xStar μ - xStar μ₁| < 2 * δ := by
        calc
          |xStar μ - xStar μ₁| = ‖xStar (μ - μ₁)‖ := by rw [← map_sub, Real.norm_eq_abs]
          _ ≤ ‖xStar‖ * ‖μ - μ₁‖ := xStar.le_opNorm _
          _ = ‖μ - μ₁‖ := by rw [hxStar_norm, one_mul]
          _ < 2 * δ := hμ₁_dist
      have hδ_val : 2 * δ ≤ (xStar μ - (1 - α)) / 2 := by
        linarith [min_le_right (1 / 8 : ℝ) ((xStar μ - (1 - α)) / 4)]
      linarith [(abs_le.mp hdiff.le).2]
    have hμ₁_hull :=
      LipschitzFree.mem_convexHull_molecules_of_mem_span_norm_le_one p₀ hμ₁_span hμ₁_norm
    obtain ⟨ι, _, w, m, hw0, hw1, hm_mem, hm_eq⟩ :=
      mem_convexHull_iff_exists_fintype.mp hμ₁_hull
    let G : Finset ι := Finset.univ.filter fun i ↦ 1 - β < xStar (m i)
    let B : Finset ι := Finset.univ.filter fun i ↦ xStar (m i) ≤ 1 - β
    have hGB_disj : Disjoint G B := by
      rw [Finset.disjoint_left]
      intro i hiG hiB
      rw [Finset.mem_filter] at hiG hiB
      linarith
    have hGB_union : G ∪ B = Finset.univ := by
      ext i
      simp [G, B, lt_or_ge]
    have hm_norm : ∀ i, ‖m i‖ ≤ 1 := fun i ↦ by
      obtain ⟨p, q, _, hm_i⟩ := hm_mem i
      rw [hm_i]
      exact LipschitzFree.norm_molecule_le_one p₀ p q
    have hxStar_m_le : ∀ i, xStar (m i) ≤ 1 := fun i ↦ by
      calc
        xStar (m i) ≤ |xStar (m i)| := le_abs_self _
        _ ≤ ‖xStar‖ * ‖m i‖ := xStar.le_opNorm _
        _ ≤ 1 * 1 := mul_le_mul hxStar_norm.le (hm_norm i) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hsum_w : (∑ i ∈ G, w i) + (∑ i ∈ B, w i) = 1 := by
      rw [← Finset.sum_union hGB_disj, hGB_union, hw1]
    have hxStar_sum : xStar μ₁ = ∑ i, w i * xStar (m i) := by
      rw [← hm_eq, map_sum]
      simp only [map_smul, smul_eq_mul]
    have hB_sum_lt : ∑ i ∈ B, w i < 1 / 16 := by
      have hG_bound : ∑ i ∈ G, w i * xStar (m i) ≤ ∑ i ∈ G, w i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have := mul_le_mul_of_nonneg_left (hxStar_m_le i) (hw0 i)
        simpa using this
      have hB_bound : ∑ i ∈ B, w i * xStar (m i) ≤ ∑ i ∈ B, w i * (1 - β) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2 (hw0 i)
      have hsplit : ∑ i, w i * xStar (m i) =
          (∑ i ∈ G, w i * xStar (m i)) + (∑ i ∈ B, w i * xStar (m i)) := by
        rw [← Finset.sum_union hGB_disj, hGB_union]
      have h1 : 1 - α < (∑ i ∈ G, w i) + (∑ i ∈ B, w i) * (1 - β) := by
        rw [← Finset.sum_mul] at hB_bound
        linarith
      have h2 : β * ∑ i ∈ B, w i < α := by linarith
      have hdiv : ∑ i ∈ B, w i < α / β := (lt_div_iff₀' hβ_pos).mpr h2
      have hαβ : α / β = 1 / 16 := by dsimp [α]; field_simp [hβ_pos.ne']
      rwa [hαβ] at hdiv
    have hμ₁_close : ‖μ₁ - LipschitzFree.molecule p₀ x y‖ < 1 / 4 := by
      have hdiff_sum : μ₁ - LipschitzFree.molecule p₀ x y =
          ∑ i, w i • (m i - LipschitzFree.molecule p₀ x y) := by
        calc
          μ₁ - LipschitzFree.molecule p₀ x y
              = (∑ i, w i • m i) - (∑ i, w i) • LipschitzFree.molecule p₀ x y := by
                  rw [hm_eq, hw1, one_smul]
          _ = ∑ i, (w i • m i - w i • LipschitzFree.molecule p₀ x y) := by
              rw [Finset.sum_smul, Finset.sum_sub_distrib]
          _ = ∑ i, w i • (m i - LipschitzFree.molecule p₀ x y) := by simp_rw [smul_sub]
      have hnorm_sum : ‖μ₁ - LipschitzFree.molecule p₀ x y‖ ≤
          (∑ i ∈ G, w i * ‖m i - LipschitzFree.molecule p₀ x y‖) +
            (∑ i ∈ B, w i * ‖m i - LipschitzFree.molecule p₀ x y‖) := by
        rw [hdiff_sum]
        calc
          ‖∑ i, w i • (m i - LipschitzFree.molecule p₀ x y)‖
              ≤ ∑ i, ‖w i • (m i - LipschitzFree.molecule p₀ x y)‖ := norm_sum_le _ _
          _ = ∑ i, w i * ‖m i - LipschitzFree.molecule p₀ x y‖ :=
              Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hw0 i)]
          _ = (∑ i ∈ G, w i * ‖m i - LipschitzFree.molecule p₀ x y‖) +
              (∑ i ∈ B, w i * ‖m i - LipschitzFree.molecule p₀ x y‖) := by
                rw [← Finset.sum_union hGB_disj, hGB_union]
      have hG_est :
          ∑ i ∈ G, w i * ‖m i - LipschitzFree.molecule p₀ x y‖ ≤
            (1 / 8 : ℝ) * ∑ i ∈ G, w i := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        obtain ⟨u, v, huv, hmuv⟩ := hm_mem i
        have hclose : ‖m i - LipschitzFree.molecule p₀ x y‖ ≤ 1 / 8 := by
          rw [hmuv]
          refine hmol_close u v huv ?_
          rw [← hmuv]
          exact (Finset.mem_filter.mp hi).2
        rw [mul_comm (1 / 8 : ℝ) (w i)]
        exact mul_le_mul_of_nonneg_left hclose (hw0 i)
      have hB_est :
          ∑ i ∈ B, w i * ‖m i - LipschitzFree.molecule p₀ x y‖ ≤ 2 * ∑ i ∈ B, w i := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle2 : ‖m i - LipschitzFree.molecule p₀ x y‖ ≤ 2 := by
          calc
            ‖m i - LipschitzFree.molecule p₀ x y‖
                ≤ ‖m i‖ + ‖LipschitzFree.molecule p₀ x y‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add (hm_norm i) (LipschitzFree.norm_molecule_le_one p₀ x y)
            _ = 2 := by norm_num
        rw [mul_comm (2 : ℝ) (w i)]
        exact mul_le_mul_of_nonneg_left hle2 (hw0 i)
      have hG_sum_le : ∑ i ∈ G, w i ≤ 1 := by
        have : 0 ≤ ∑ i ∈ B, w i := Finset.sum_nonneg fun i _ ↦ hw0 i
        linarith
      linarith
    have h2δ_le : 2 * δ ≤ 1 / 4 := by
      linarith [min_le_left (1 / 8 : ℝ) ((xStar μ - (1 - α)) / 4)]
    calc
      ‖μ - LipschitzFree.molecule p₀ x y‖
          ≤ ‖μ - μ₁‖ + ‖μ₁ - LipschitzFree.molecule p₀ x y‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < 2 * δ + 1 / 4 := add_lt_add hμ₁_dist hμ₁_close
      _ ≤ 1 / 4 + 1 / 4 := by linarith
      _ = 1 / 2 := by norm_num
  obtain ⟨μ, hμ, ν, hν, hdist⟩ :=
    (PaperLib.NormedSpace.hasLD2P_iff_forall_lt.mp hLD2P) xStar hxStar_sphere α hα_pos 1
      zero_lt_one
  have h1 := hslice_near μ hμ
  have h2 := hslice_near ν hν
  have htri :
      ‖μ - ν‖ ≤ ‖μ - LipschitzFree.molecule p₀ x y‖ + ‖ν - LipschitzFree.molecule p₀ x y‖ := by
    have heq := norm_sub_le_norm_sub_add_norm_sub μ (LipschitzFree.molecule p₀ x y) ν
    rw [norm_sub_rev (LipschitzFree.molecule p₀ x y) ν] at heq
    exact heq
  linarith

end NormedSpace

namespace TauCeti

/-- On a complete metric space `M`, if `LipschitzFree M p₀` has `PaperLib.NormedSpace.HasLD2P`,
then `M` is a length space. -/
theorem isLengthSpace_of_hasLD2P_lipschitzFree {M : Type*} [MetricSpace M] [CompleteSpace M]
    (p₀ : M) (hLD2P : PaperLib.NormedSpace.HasLD2P (LipschitzFree M p₀)) :
    TauCeti.IsLengthSpace M :=
  TauCeti.isLengthSpace_of_hasPropertyZ (NormedSpace.hasPropertyZ_of_hasLD2P_lipschitzFree p₀ hLD2P)

end TauCeti

end LD2PToPropertyZ

section Witnesses

namespace Metric

/-- Concrete positive witness: `ℝ` satisfies `Metric.HasPropertyZ`. -/
theorem hasPropertyZ_real : HasPropertyZ ℝ :=
  TauCeti.IsLengthSpace.hasPropertyZ

/-- Concrete negative witness: `ℤ` does not satisfy `Metric.HasPropertyZ`. -/
theorem not_hasPropertyZ_int : ¬ HasPropertyZ ℤ := by
  intro hZ
  obtain ⟨z, hz0, hz1, hz_ineq⟩ := hZ (0 : ℤ) 1 (by decide) (1 / 2) (by norm_num)
  rw [Int.dist_eq, Int.dist_eq, Int.dist_eq] at hz_ineq
  simp only [Int.cast_zero, Int.cast_one, zero_sub, abs_neg, abs_one] at hz_ineq
  let zr : ℝ := (z : ℝ)
  change |zr| + |zr - 1| ≤ 1 + 1 / 2 * min |zr| |zr - 1| at hz_ineq
  have hz_int : z ≤ -1 ∨ 2 ≤ z := by omega
  rcases hz_int with hneg | hpos
  · have hz_le : zr ≤ -1 := by dsimp [zr]; exact_mod_cast hneg
    have h1 : |zr| = -zr := abs_of_nonpos (by linarith)
    have h2 : |zr - 1| = -(zr - 1) := abs_of_nonpos (by linarith)
    rw [h1, h2] at hz_ineq
    have hmin : min (-zr) (-(zr - 1)) = -zr := min_eq_left (by linarith)
    rw [hmin] at hz_ineq
    linarith
  · have hz_ge : 2 ≤ zr := by dsimp [zr]; exact_mod_cast hpos
    have h1 : |zr| = zr := abs_of_nonneg (by linarith)
    have h2 : |zr - 1| = zr - 1 := abs_of_nonneg (by linarith)
    rw [h1, h2] at hz_ineq
    have hmin : min zr (zr - 1) = zr - 1 := min_eq_right (by linarith)
    rw [hmin] at hz_ineq
    linarith

/-- Concrete degenerate witness: `PUnit` satisfies `Metric.HasPropertyZ`. -/
theorem hasPropertyZ_punit : HasPropertyZ PUnit :=
  hasPropertyZ_of_subsingleton PUnit

end Metric

namespace NormedSpace

/-- Concrete negative witness: `LipschitzFree ℤ (0 : ℤ)` does not satisfy
`PaperLib.NormedSpace.HasLD2P`. -/
theorem not_hasLD2P_lipschitzFree_int :
    ¬ PaperLib.NormedSpace.HasLD2P (LipschitzFree ℤ (0 : ℤ)) := fun h ↦
  Metric.not_hasPropertyZ_int (hasPropertyZ_of_hasLD2P_lipschitzFree (0 : ℤ) h)

end NormedSpace

end Witnesses
