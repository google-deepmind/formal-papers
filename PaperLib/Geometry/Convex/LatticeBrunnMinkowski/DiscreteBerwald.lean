module

public import PaperLib.Geometry.Convex.LatticeBrunnMinkowski.Basic
public import PaperLib.Geometry.IsotropicConvex.Berwald.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

/-!
# Discrete Brunn–Minkowski, Diamond Envelope, and Discrete Berwald Inequality

This module proves the discrete Brunn–Minkowski inequality of
Iglesias–Yepes Nicolàs–Zvavitch (`Convex.discrete_brunn_minkowski` and its finite-family convex
combination extension `Convex.discrete_brunn_minkowski_finset`), together with sharpness and
tightness witnesses, defines the diamond envelope `Convex.diamondEnvelope` (`f^◇`), and proves
the discrete Berwald inequality of Alonso-Gutiérrez–Lucas–Yepes Nicolàs (`Convex.discrete_berwald`
and `Convex.discrete_berwald_sum`) with a concrete 1D tent-function witness.

All theorems are proved under standard Lean axioms.

## Main declarations

- **Discrete Brunn–Minkowski inequality**: `Convex.discrete_brunn_minkowski`,
  `Convex.discrete_brunn_minkowski_of_le`, `Convex.discrete_brunn_minkowski_finset`,
  `Convex.discrete_brunn_minkowski_sharpness_no_cube`,
  `Convex.discrete_brunn_minkowski_tight_unitInterval`.
- **Diamond envelope and discrete Berwald inequality**: `Convex.diamondEnvelope`,
  `Convex.diamondEnvelope_def`, `Convex.diamondEnvelope_nonneg`,
  `Convex.le_diamondEnvelope_of_mem`, `Convex.diamondEnvelope_eq_zero_of_notMem_add`,
  `Convex.lt_diamondEnvelope_iff_mem_add`,
  `Convex.volume_real_Ici_inter_superlevel_add_eq_diamondEnvelope`, `Convex.discrete_berwald`,
  `Convex.discrete_berwald_sum`, `Convex.discrete_berwald_tent_witness`.

## References

* David Alonso-Gutiérrez, Eduardo Lucas, Javier Martín Goñi, *A discrete approach to Zhang's
  projection inequality*, arXiv:2509.14986 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace Convex

/-! ### Discrete Brunn–Minkowski inequality -/

section DiscreteBrunnMinkowski

private theorem mem_vadd_sub_iff {E : Type*} [AddCommGroup E] {a x : E} {S : Set E} :
    x ∈ a +ᵥ S ↔ x - a ∈ S := by
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]

private theorem volumeReal_smul_eucl {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    volume.real (r • S) = r ^ n * volume.real S := by
  simpa [finrank_euclideanSpace_fin] using volumeReal_smul_nonneg hr S

private def openHalfCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, |x i| < (1 / 2 : ℝ)}

private theorem zero_mem_openHalfCube (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ openHalfCube n := fun _ ↦ by
  change |(0 : ℝ)| < 1 / 2; norm_num

private theorem measurableSet_openHalfCube (n : ℕ) :
    MeasurableSet (openHalfCube n) := by
  rw [show openHalfCube n = ⋂ i : Fin n,
      (EuclideanSpace.proj i) ⁻¹' Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) from by
    ext x; simp [openHalfCube, abs_lt]]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ioo.preimage (EuclideanSpace.proj i).continuous.measurable

private theorem volume_openHalfCube (n : ℕ) :
    volume (openHalfCube n) = 1 := by
  have hpre : openHalfCube n = (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
      Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
    ext x; simp only [openHalfCube, mem_ofPred_eq, mem_preimage, mem_univ_pi, abs_lt]; rfl
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Ioo, sub_neg_eq_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    ENNReal.ofReal_one, Finset.prod_const_one]

private theorem openHalfCube_subset_halfOpenUnitCube (n : ℕ) :
    openHalfCube n ⊆ halfOpenUnitCube n := fun _ hx i ↦ by
  have h := abs_lt.mp (hx i)
  exact ⟨h.1.le, h.2⟩

private theorem convex_openHalfCube (n : ℕ) : Convex ℝ (openHalfCube n) := by
  intro x hx y hy a b ha hb hab i
  calc |(a • x + b • y) i| = |a * x i + b * y i| := rfl
    _ ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * (1 / 2) + b * (1 / 2) := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1
        simpa using hy i
      · have h1 : a * |x i| < a * (1 / 2) := mul_lt_mul_of_pos_left (hx i) ha'
        have h2 : b * |y i| ≤ b * (1 / 2) := mul_le_mul_of_nonneg_left (hy i).le hb
        linarith
    _ = 1 / 2 := by linarith

private theorem openHalfCube_sub_mem_openSymmUnitCube {n : ℕ}
    {h₁ h₂ : EuclideanSpace ℝ (Fin n)} (hh₁ : h₁ ∈ openHalfCube n) (hh₂ : h₂ ∈ openHalfCube n) :
    h₁ - h₂ ∈ openSymmUnitCube n := fun i ↦ by
  have h1 := hh₁ i
  have h2 := hh₂ i
  change |h₁ i - h₂ i| < 1
  calc |h₁ i - h₂ i| ≤ |h₁ i| + |h₂ i| := abs_sub _ _
    _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
    _ = 1 := by norm_num

private theorem pairwise_disjoint_vadd_openHalfCube (n : ℕ) :
    Pairwise (fun z w : Fin n → ℤ ↦
      Disjoint (intVecToEuclidean n z +ᵥ openHalfCube n)
        (intVecToEuclidean n w +ᵥ openHalfCube n)) := by
  intro z w hzw
  exact (pairwise_disjoint_vadd_halfOpenUnitCube n hzw).mono
    (Set.vadd_set_mono (openHalfCube_subset_halfOpenUnitCube n))
    (Set.vadd_set_mono (openHalfCube_subset_halfOpenUnitCube n))

private theorem volume_compl_iUnion_vadd_openHalfCube (n : ℕ) :
    volume (⋃ z : Fin n → ℤ, intVecToEuclidean n z +ᵥ openHalfCube n)ᶜ = 0 := by
  let H : Fin n × ℤ → Set (EuclideanSpace ℝ (Fin n)) := fun ⟨i, k⟩ ↦
    {x | x i = (k : ℝ) + 1 / 2}
  have hsub : (⋃ z : Fin n → ℤ, intVecToEuclidean n z +ᵥ openHalfCube n)ᶜ ⊆
      ⋃ p : Fin n × ℤ, H p := by
    intro x hx
    rw [Set.mem_compl_iff, Set.mem_iUnion] at hx
    let z := floorCell n x
    have hz := sub_intVecToEuclidean_floorCell_mem_halfOpenUnitCube x
    have hnot : x - intVecToEuclidean n z ∉ openHalfCube n := fun h ↦
      hx ⟨z, mem_vadd_sub_iff.mpr h⟩
    simp only [openHalfCube, mem_ofPred_eq, not_forall, not_lt] at hnot
    obtain ⟨i, hi⟩ := hnot
    have hzi := hz i
    have hdiff : x i - (z i : ℝ) < 1 / 2 := hzi.2
    have hdiff_ge : -(1 / 2 : ℝ) ≤ x i - (z i : ℝ) := hzi.1
    have hi' : 1 / 2 ≤ |x i - (z i : ℝ)| := hi
    have heq : x i - (z i : ℝ) = -(1 / 2 : ℝ) := by
      rcases le_abs.mp hi' with hpos | hneg
      · exact absurd hpos (not_le.mpr hdiff)
      · linarith
    refine Set.mem_iUnion.mpr ⟨(i, z i - 1), ?_⟩
    change x i = ((z i - 1 : ℤ) : ℝ) + 1 / 2
    push_cast
    linarith
  have hH_zero : ∀ p : Fin n × ℤ, volume (H p) = 0 := fun ⟨i, k⟩ ↦ by
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      LinearMap.ker (EuclideanSpace.projₗ i : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
    have hV_ne : V ≠ ⊤ := by
      intro htop
      let e := EuclideanSpace.single i (1 : ℝ)
      have he : e ∈ V := htop ▸ Submodule.mem_top
      have h0 : (EuclideanSpace.projₗ i) e = 0 := he
      simp [e] at h0
    let v0 : EuclideanSpace ℝ (Fin n) := ((k : ℝ) + 1 / 2) • EuclideanSpace.single i (1 : ℝ)
    have hHeq : H (i, k) = v0 +ᵥ (V : Set (EuclideanSpace ℝ (Fin n))) := by
      ext x
      simp only [H, mem_ofPred_eq, mem_vadd_set_iff_neg_vadd_mem, SetLike.mem_coe,
        LinearMap.mem_ker, vadd_eq_add, map_add, map_neg, PiLp.projₗ_apply, v0, V]
      have hneg : (-v0) i = -((k : ℝ) + 1 / 2) := by
        have hv0i : v0 i = (k : ℝ) + 1 / 2 := by simp [v0]
        change -(v0 i) = -((k : ℝ) + 1 / 2)
        rw [hv0i]
      change x i = (k : ℝ) + 1 / 2 ↔ (-v0) i + x i = 0
      rw [hneg]
      constructor <;> intro h <;> linarith
    rw [hHeq, measure_vadd, Measure.addHaar_submodule volume V hV_ne]
  exact measure_mono_null hsub (measure_iUnion_null hH_zero)

private theorem volume_real_le_latticePointCount_of_openHalfCube_inter {n : ℕ}
    {W A : Set (EuclideanSpace ℝ (Fin n))} (hAb : Bornology.IsBounded A)
    (hinter : ∀ z : Fin n → ℤ,
      (W ∩ (intVecToEuclidean n z +ᵥ openHalfCube n)).Nonempty → intVecToEuclidean n z ∈ A) :
    volume.real W ≤ (latticePointCount n A : ℝ) := by
  have hfin := finite_preimage_intVecToEuclidean_of_isBounded hAb
  rw [latticePointCount_def, Set.ncard_eq_toFinset_card _ hfin]
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ z ∈ hfin.toFinset, intVecToEuclidean n z +ᵥ openHalfCube n
  have hW_sub_ae : W ≤ᵐ[volume] (U : Set (EuclideanSpace ℝ (Fin n))) := by
    have hae : ∀ᵐ x ∂volume, x ∈ ⋃ z : Fin n → ℤ, intVecToEuclidean n z +ᵥ openHalfCube n := by
      rw [ae_iff]
      have hnull := volume_compl_iUnion_vadd_openHalfCube n
      exact measure_mono_null (fun _ hx ↦ hx) hnull
    filter_upwards [hae] with x hx hWx
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion₂.mpr ⟨z, ?_, hz⟩
    rw [Set.Finite.mem_toFinset, mem_preimage]
    exact hinter z ⟨x, hWx, hz⟩
  have hU_vol : volume U = (hfin.toFinset.card : ℝ≥0∞) := by
    rw [measure_biUnion_finset (fun z _ w _ hzw ↦ pairwise_disjoint_vadd_openHalfCube n hzw)
      (fun z _ ↦ (measurableSet_openHalfCube n).const_vadd _)]
    simp [measure_vadd, volume_openHalfCube]
  have hle : volume W ≤ (hfin.toFinset.card : ℝ≥0∞) :=
    (measure_mono_ae hW_sub_ae).trans_eq hU_vol
  simpa [measureReal_def] using ENNReal.toReal_mono (ENNReal.natCast_ne_top hfin.toFinset.card) hle

private theorem latticePointCount_smul_add_singleton_bound {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) {K' L' : Set (EuclideanSpace ℝ (Fin n))} (hK'ne : K'.Nonempty)
    (hK'b : Bornology.IsBounded K') (hL'b : Bornology.IsBounded L') :
    t * (latticePointCount n L' : ℝ) ^ (1 / (n : ℝ)) ≤
      (latticePointCount n ((1 - t) • K' + t • L' + openSymmUnitCube n) : ℝ) ^ (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  by_cases hGL' : latticePointCount n L' = 0
  · simp only [hGL', Nat.cast_zero, Real.zero_rpow hn_pos.ne', mul_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsum_bdd' : Bornology.IsBounded ((1 - t) • K' + t • L' + openSymmUnitCube n) :=
    ((hK'b.smul₀ (1 - t)).add (hL'b.smul₀ t)).add (isBounded_openSymmUnitCube n)
  let H := openHalfCube n
  have hH_meas : MeasurableSet H := measurableSet_openHalfCube n
  have hfinL := finite_preimage_intVecToEuclidean_of_isBounded hL'b
  obtain ⟨x₀, hx₀⟩ := hK'ne
  let B_L : Set (EuclideanSpace ℝ (Fin n)) := ⋃ z ∈ hfinL.toFinset, intVecToEuclidean n z +ᵥ H
  have hBL_vol : volume.real B_L = (latticePointCount n L' : ℝ) := by
    rw [measureReal_def, measure_biUnion_finset
      (fun _ _ _ _ h ↦ pairwise_disjoint_vadd_openHalfCube n h) (fun _ _ ↦ hH_meas.const_vadd _)]
    simp [measure_vadd, volume_openHalfCube, latticePointCount_def,
      Set.ncard_eq_toFinset_card _ hfinL]
  let W : Set (EuclideanSpace ℝ (Fin n)) := ((1 - t) • x₀) +ᵥ (t • B_L)
  have hW_vol : volume.real W = t ^ n * (latticePointCount n L' : ℝ) := by
    rw [measureReal_def, measure_vadd, ← measureReal_def, volumeReal_smul_eucl ht0.le,
      hBL_vol]
  have hW_le : volume.real W ≤
      (latticePointCount n ((1 - t) • K' + t • L' + openSymmUnitCube n) : ℝ) := by
    refine volume_real_le_latticePointCount_of_openHalfCube_inter hsum_bdd' fun z ⟨w, hwW, hwz⟩ ↦ ?_
    rw [mem_vadd_sub_iff] at hwW
    obtain ⟨u, huBL, hut_eq⟩ := Set.mem_smul_set.mp hwW
    obtain ⟨z₂, hz₂, hz₂_mem⟩ := Set.mem_iUnion₂.mp huBL
    rw [Set.Finite.mem_toFinset, mem_preimage] at hz₂
    rw [mem_vadd_sub_iff] at hz₂_mem hwz
    let h₁ : EuclideanSpace ℝ (Fin n) := u - intVecToEuclidean n z₂
    let h₂ : EuclideanSpace ℝ (Fin n) := w - intVecToEuclidean n z
    have hdiff_mem : t • h₁ - h₂ ∈ openSymmUnitCube n := fun i ↦ by
      change |t * h₁ i - h₂ i| < 1
      calc |t * h₁ i - h₂ i| ≤ |t * h₁ i| + |h₂ i| := abs_sub _ _
        _ = t * |h₁ i| + |h₂ i| := by rw [abs_mul, abs_of_nonneg ht0.le]
        _ < t * (1 / 2) + (1 / 2) := by
            linarith [mul_lt_mul_of_pos_left (hz₂_mem i) ht0, hwz i]
        _ < 1 := by linarith
    refine ⟨(1 - t) • x₀ + t • intVecToEuclidean n z₂,
      ⟨(1 - t) • x₀, smul_mem_smul_set hx₀, t • intVecToEuclidean n z₂,
        smul_mem_smul_set hz₂, rfl⟩,
      t • h₁ - h₂, hdiff_mem, ?_⟩
    dsimp [h₁, h₂]; rw [smul_sub, (hut_eq : t • u = w - (1 - t) • x₀)]; abel
  rw [hW_vol] at hW_le
  have hrpow := Real.rpow_le_rpow (by positivity) hW_le hn_pos.le
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  rwa [Real.mul_rpow (pow_nonneg ht0.le n) (Nat.cast_nonneg _), ← Real.rpow_natCast t n,
    ← Real.rpow_mul ht0.le, mul_one_div_cancel hn_ne, Real.rpow_one] at hrpow

/-- **Discrete Brunn–Minkowski inequality** (Iglesias–Yepes Nicolàs–Zvavitch 2020, Theorem 2.1):
for `n ≥ 1`, `0 < lam < 1`, and nonempty bounded sets `K, L ⊆ EuclideanSpace ℝ (Fin n)`,
`(1 - lam) * G_n(K)^(1/n) + lam * G_n(L)^(1/n) ≤ G_n((1 - lam)•K + lam•L + (-1,1)^n)^(1/n)`. -/
theorem discrete_brunn_minkowski {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hKne : K.Nonempty) (hKb : Bornology.IsBounded K)
    (hLne : L.Nonempty) (hLb : Bornology.IsBounded L) :
    (1 - lam) * (latticePointCount n K : ℝ) ^ (1 / (n : ℝ)) +
      lam * (latticePointCount n L : ℝ) ^ (1 / (n : ℝ)) ≤
      (latticePointCount n ((1 - lam) • K + lam • L + openSymmUnitCube n) : ℝ) ^
        (1 / (n : ℝ)) := by
  have hn_ne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hfin_dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    simpa [finrank_euclideanSpace_fin] using hn_ne
  have hsum_bdd : Bornology.IsBounded ((1 - lam) • K + lam • L + openSymmUnitCube n) :=
    ((hKb.smul₀ (1 - lam)).add (hLb.smul₀ lam)).add (isBounded_openSymmUnitCube n)
  have hinv : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)⁻¹ = 1 / (n : ℝ) := by simp
  by_cases hGK : latticePointCount n K = 0
  · simp only [hGK, Nat.cast_zero, Real.zero_rpow (by positivity : (1 : ℝ) / (n : ℝ) ≠ 0),
      mul_zero, zero_add]
    exact latticePointCount_smul_add_singleton_bound hn hlam0 hlam1 hKne hKb hLb
  by_cases hGL : latticePointCount n L = 0
  · simp only [hGL, Nat.cast_zero, Real.zero_rpow (by positivity : (1 : ℝ) / (n : ℝ) ≠ 0),
      mul_zero, add_zero]
    rw [← show (1 - (1 - lam)) • L + (1 - lam) • K + openSymmUnitCube n =
        (1 - lam) • K + lam • L + openSymmUnitCube n by
      rw [sub_sub_cancel, add_comm ((1 - lam) • K)]]
    exact latticePointCount_smul_add_singleton_bound hn (sub_pos.mpr hlam1) (by linarith)
      hLne hLb hKb
  let H := openHalfCube n
  have hH_meas : MeasurableSet H := measurableSet_openHalfCube n
  have hfinK := finite_preimage_intVecToEuclidean_of_isBounded hKb
  have hfinL := finite_preimage_intVecToEuclidean_of_isBounded hLb
  let B_K : Set (EuclideanSpace ℝ (Fin n)) := ⋃ z ∈ hfinK.toFinset, intVecToEuclidean n z +ᵥ H
  let B_L : Set (EuclideanSpace ℝ (Fin n)) := ⋃ z ∈ hfinL.toFinset, intVecToEuclidean n z +ᵥ H
  have hBL_meas : MeasurableSet B_L := Finset.measurableSet_biUnion _ fun _ _ ↦ hH_meas.const_vadd _
  have hBK_ne : B_K.Nonempty := by
    obtain ⟨z, hz⟩ := (latticePointCount_pos_iff hKb).mp (Nat.pos_of_ne_zero hGK)
    exact ⟨intVecToEuclidean n z, Set.mem_iUnion₂.mpr ⟨z, (Set.Finite.mem_toFinset _).mpr hz,
      ⟨0, zero_mem_openHalfCube n, add_zero _⟩⟩⟩
  have hBL_ne : B_L.Nonempty := by
    obtain ⟨z, hz⟩ := (latticePointCount_pos_iff hLb).mp (Nat.pos_of_ne_zero hGL)
    exact ⟨intVecToEuclidean n z, Set.mem_iUnion₂.mpr ⟨z, (Set.Finite.mem_toFinset _).mpr hz,
      ⟨0, zero_mem_openHalfCube n, add_zero _⟩⟩⟩
  have hBK_vol : volume.real B_K = (latticePointCount n K : ℝ) := by
    rw [measureReal_def, measure_biUnion_finset
      (fun _ _ _ _ h ↦ pairwise_disjoint_vadd_openHalfCube n h) (fun _ _ ↦ hH_meas.const_vadd _)]
    simp [measure_vadd, volume_openHalfCube, latticePointCount_def,
      Set.ncard_eq_toFinset_card _ hfinK]
  have hBL_vol : volume.real B_L = (latticePointCount n L : ℝ) := by
    rw [measureReal_def, measure_biUnion_finset
      (fun _ _ _ _ h ↦ pairwise_disjoint_vadd_openHalfCube n h) (fun _ _ ↦ hH_meas.const_vadd _)]
    simp [measure_vadd, volume_openHalfCube, latticePointCount_def,
      Set.ncard_eq_toFinset_card _ hfinL]
  let W : Set (EuclideanSpace ℝ (Fin n)) := (1 - lam) • B_K + lam • B_L
  have hW_fin : volume W ≠ ∞ := by
    have hH_bdd : Bornology.IsBounded H :=
      (isBounded_openSymmUnitCube n).subset fun _ hx i ↦ by linarith [hx i]
    have hBK_bdd : Bornology.IsBounded B_K :=
      (Bornology.isBounded_biUnion_finset hfinK.toFinset).mpr fun _ _ ↦ hH_bdd.vadd _
    have hBL_bdd : Bornology.IsBounded B_L :=
      (Bornology.isBounded_biUnion_finset hfinL.toFinset).mpr fun _ _ ↦ hH_bdd.vadd _
    exact ((hBK_bdd.smul₀ (1 - lam)).add (hBL_bdd.smul₀ lam)).measure_lt_top.ne
  have hBM := TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le hfin_dim hBK_ne
    hBL_ne hBL_meas.nullMeasurableSet
    (sub_nonneg.mpr hlam1.le) hlam0.le hW_fin
  rw [hinv, hBK_vol, hBL_vol] at hBM
  have hW_le : volume.real W ≤
      (latticePointCount n ((1 - lam) • K + lam • L + openSymmUnitCube n) : ℝ) := by
    refine volume_real_le_latticePointCount_of_openHalfCube_inter hsum_bdd fun z ⟨w, hwW, hwz⟩ ↦ ?_
    obtain ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, hw_eq⟩ := Set.mem_add.mp hwW
    obtain ⟨z₁, hz₁, hz₁_mem⟩ := Set.mem_iUnion₂.mp hx₁
    obtain ⟨z₂, hz₂, hz₂_mem⟩ := Set.mem_iUnion₂.mp hx₂
    rw [Set.Finite.mem_toFinset, mem_preimage] at hz₁ hz₂
    rw [mem_vadd_sub_iff] at hz₁_mem hz₂_mem hwz
    let h₁ : EuclideanSpace ℝ (Fin n) := x₁ - intVecToEuclidean n z₁
    let h₂ : EuclideanSpace ℝ (Fin n) := x₂ - intVecToEuclidean n z₂
    let h₃ : EuclideanSpace ℝ (Fin n) := w - intVecToEuclidean n z
    have hdiff_mem : ((1 - lam) • h₁ + lam • h₂) - h₃ ∈ openSymmUnitCube n :=
      openHalfCube_sub_mem_openSymmUnitCube (convex_openHalfCube n hz₁_mem hz₂_mem
        (sub_nonneg.mpr hlam1.le) hlam0.le (by ring)) hwz
    refine ⟨(1 - lam) • intVecToEuclidean n z₁ + lam • intVecToEuclidean n z₂,
      ⟨(1 - lam) • intVecToEuclidean n z₁, smul_mem_smul_set hz₁,
        lam • intVecToEuclidean n z₂, smul_mem_smul_set hz₂, rfl⟩,
      ((1 - lam) • h₁ + lam • h₂) - h₃, hdiff_mem, ?_⟩
    dsimp [h₁, h₂, h₃]; rw [smul_sub, smul_sub, ← hw_eq]; abel
  exact hBM.trans (Real.rpow_le_rpow measureReal_nonneg hW_le (by positivity))

/-- Endpoint-inclusive **discrete Brunn–Minkowski inequality** for `0 ≤ lam ≤ 1`. -/
theorem discrete_brunn_minkowski_of_le {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hKne : K.Nonempty) (hKb : Bornology.IsBounded K)
    (hLne : L.Nonempty) (hLb : Bornology.IsBounded L) :
    (1 - lam) * (latticePointCount n K : ℝ) ^ (1 / (n : ℝ)) +
      lam * (latticePointCount n L : ℝ) ^ (1 / (n : ℝ)) ≤
      (latticePointCount n ((1 - lam) • K + lam • L + openSymmUnitCube n) : ℝ) ^
        (1 / (n : ℝ)) := by
  rcases eq_or_lt_of_le hlam0 with rfl | h0
  · simp only [sub_zero, one_mul, zero_mul, add_zero]
    have hsub : K ⊆ (1 : ℝ) • K + (0 : ℝ) • L + openSymmUnitCube n := by
      rw [show (0 : ℝ) • L = {0} by ext y; simp [hLne], one_smul]
      exact fun x hx ↦ ⟨x, ⟨x, hx, 0, Set.mem_singleton 0, add_zero x⟩,
        0, zero_mem_openSymmUnitCube n, add_zero x⟩
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (latticePointCount_mono hsub
      (((hKb.smul₀ 1).add (hLb.smul₀ 0)).add (isBounded_openSymmUnitCube n)))) (by positivity)
  rcases eq_or_lt_of_le hlam1 with rfl | h1
  · simp only [sub_self, zero_mul, zero_add, one_mul]
    have hsub : L ⊆ (0 : ℝ) • K + (1 : ℝ) • L + openSymmUnitCube n := by
      rw [show (0 : ℝ) • K = {0} by ext y; simp [hKne], one_smul]
      exact fun x hx ↦ ⟨x, ⟨0, Set.mem_singleton 0, x, hx, zero_add x⟩,
        0, zero_mem_openSymmUnitCube n, add_zero x⟩
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (latticePointCount_mono hsub
      (((hKb.smul₀ 0).add (hLb.smul₀ 1)).add (isBounded_openSymmUnitCube n)))) (by positivity)
  exact discrete_brunn_minkowski hn h0 h1 hKne hKb hLne hLb

private theorem isOpen_openHalfCube (n : ℕ) : IsOpen (openHalfCube n) :=
  (show openHalfCube n = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | |x i| < 1 / 2} from by
    ext x; simp [openHalfCube]) ▸ isOpen_iInter_of_finite fun i ↦
    isOpen_lt (continuous_abs.comp (EuclideanSpace.proj i).continuous) continuous_const

private theorem brunn_minkowski_finset {ι : Type*} {n : ℕ} (hn : 1 ≤ n)
    {t : Finset ι} (ht : t.Nonempty) {c : ι → ℝ} (hc : ∀ i ∈ t, 0 < c i)
    {U : ι → Set (EuclideanSpace ℝ (Fin n))} (hUne : ∀ i ∈ t, (U i).Nonempty)
    (hUo : ∀ i ∈ t, IsOpen (U i)) (hUb : ∀ i ∈ t, Bornology.IsBounded (U i)) :
    IsOpen (∑ i ∈ t, c i • U i) ∧ Bornology.IsBounded (∑ i ∈ t, c i • U i) ∧
      (∑ i ∈ t, c i • U i).Nonempty ∧
      ∑ i ∈ t, c i * (volume.real (U i)) ^ (1 / (n : ℝ)) ≤
        (volume.real (∑ i ∈ t, c i • U i)) ^ (1 / (n : ℝ)) := by
  have hn_ne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hfin_dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≠ 0 := by simpa using hn_ne
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a =>
    have hca := hc a (Finset.mem_singleton_self a); simp only [Finset.sum_singleton]
    refine ⟨(hUo a (Finset.mem_singleton_self a)).smul₀ hca.ne',
      (hUb a (Finset.mem_singleton_self a)).smul₀ (c a),
      (hUne a (Finset.mem_singleton_self a)).smul_set, le_of_eq ?_⟩
    rw [volumeReal_smul_eucl hca.le, Real.mul_rpow (pow_nonneg hca.le n) measureReal_nonneg,
      ← Real.rpow_natCast (c a) n, ← Real.rpow_mul hca.le,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hn_ne), Real.rpow_one]
  | cons a s ha _ ih =>
    have ha_mem : a ∈ s.cons a ha := Finset.mem_cons_self a s
    obtain ⟨hSo, hSb, hSne, hSbm⟩ := ih (fun i hi ↦ hc i (Finset.mem_cons_of_mem hi))
      (fun i hi ↦ hUne i (Finset.mem_cons_of_mem hi)) (fun i hi ↦ hUo i (Finset.mem_cons_of_mem hi))
      (fun i hi ↦ hUb i (Finset.mem_cons_of_mem hi))
    simp only [Finset.sum_cons]; have hsum_bdd := ((hUb a ha_mem).smul₀ (c a)).add hSb
    refine ⟨hSo.add_left, hsum_bdd, (hUne a ha_mem).smul_set.add hSne, ?_⟩
    have hBM := TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le hfin_dim
      (hUne a ha_mem) hSne
      hSo.measurableSet.nullMeasurableSet (hc a ha_mem).le zero_le_one
      (by simpa only [one_smul] using hsum_bdd.measure_lt_top.ne)
    simp only [finrank_euclideanSpace_fin, ← one_div, one_mul, one_smul] at hBM; linarith

/-- **Finite-family discrete Brunn–Minkowski inequality**: for `n ≥ 1`, a nonempty finite index set
`s`, positive weights `w` on `s` summing to `1`, and nonempty bounded sets `A i ⊆ ℝ^n`,
`∑ i ∈ s, w i * G_n(A i)^(1/n) ≤ G_n((∑ i ∈ s, w i • A i) + (-1, 1)^n)^(1/n)`.
Only a single unit-cube offset `+ openSymmUnitCube n` is required regardless of `s.card`. -/
theorem discrete_brunn_minkowski_finset {ι : Type*} {n : ℕ} (hn : 1 ≤ n)
    {s : Finset ι} (hs : s.Nonempty) {w : ι → ℝ} (hw_pos : ∀ i ∈ s, 0 < w i)
    (hw_sum : ∑ i ∈ s, w i = 1) {A : ι → Set (EuclideanSpace ℝ (Fin n))}
    (hAne : ∀ i ∈ s, (A i).Nonempty) (hAb : ∀ i ∈ s, Bornology.IsBounded (A i)) :
    ∑ i ∈ s, w i * (latticePointCount n (A i) : ℝ) ^ (1 / (n : ℝ)) ≤
      (latticePointCount n ((∑ i ∈ s, w i • A i) + openSymmUnitCube n) : ℝ) ^
        (1 / (n : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hsum_bdd : Bornology.IsBounded ((∑ i ∈ s, w i • A i) + openSymmUnitCube n) := by
    refine Bornology.IsBounded.add ?_ (isBounded_openSymmUnitCube n); clear hw_pos hw_sum hAne
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simpa using (hAb a (Finset.mem_singleton_self a)).smul₀ (w a)
    | cons a t _ _ ih =>
      rw [Finset.sum_cons]; exact ((hAb a (Finset.mem_cons_self a t)).smul₀ (w a)).add
        (ih fun i hi ↦ hAb i (Finset.mem_cons_of_mem hi))
  let s_pos : Finset ι := s.filter fun i ↦ 0 < latticePointCount n (A i)
  have hs_sub : s_pos ⊆ s := Finset.filter_subset _ s
  rcases s_pos.eq_empty_or_nonempty with hs_empty | hs_pos
  · rw [Finset.sum_eq_zero fun i hi ↦ by
      rw [Nat.eq_zero_of_not_pos fun hp ↦ Finset.notMem_empty i (hs_empty ▸ Finset.mem_filter.mpr
        ⟨hi, hp⟩), Nat.cast_zero, Real.zero_rpow hn_pos.ne', mul_zero]]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  let B : ι → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦
    ⋃ z ∈ intVecToEuclidean n ⁻¹' A i, intVecToEuclidean n z +ᵥ openHalfCube n
  have hB_eq : ∀ i (hi : i ∈ s), B i =
      ⋃ z ∈ (finite_preimage_intVecToEuclidean_of_isBounded (hAb i hi)).toFinset,
        intVecToEuclidean n z +ᵥ openHalfCube n := fun i hi ↦ by
    ext x; simp [B, Set.Finite.mem_toFinset]
  let x₀ : ι → EuclideanSpace ℝ (Fin n) := fun i ↦ if hi : i ∈ s then (hAne i hi).some else 0
  have hx₀ : ∀ i ∈ s, x₀ i ∈ A i := fun i hi ↦ by simpa [x₀, hi] using (hAne i hi).some_mem
  let shift : EuclideanSpace ℝ (Fin n) := ∑ i ∈ s \ s_pos, w i • x₀ i
  have hBM := (brunn_minkowski_finset hn hs_pos (U := B)
    (fun i hi ↦ hw_pos i (Finset.mem_filter.mp hi).1)
    (fun i hi ↦ by
      obtain ⟨his, hpos⟩ := Finset.mem_filter.mp hi
      obtain ⟨z, hz⟩ := (latticePointCount_pos_iff (hAb i his)).mp hpos
      exact ⟨intVecToEuclidean n z,
        Set.mem_iUnion₂.mpr ⟨z, hz, ⟨0, zero_mem_openHalfCube n, add_zero _⟩⟩⟩)
    (fun _ _ ↦ isOpen_biUnion fun _ _ ↦ (isOpen_openHalfCube n).vadd _)
    (fun i hi ↦ (hB_eq i (Finset.mem_filter.mp hi).1) ▸
      (Bornology.isBounded_biUnion_finset _).mpr fun _ _ ↦
        ((isBounded_openSymmUnitCube n).subset fun _ hx j ↦ by linarith [hx j]).vadd _)).2.2.2
  have hW_le : volume.real (shift +ᵥ ∑ i ∈ s_pos, w i • B i) ≤
      (latticePointCount n ((∑ i ∈ s, w i • A i) + openSymmUnitCube n) : ℝ) := by
    refine volume_real_le_latticePointCount_of_openHalfCube_inter hsum_bdd fun z ⟨u, huW, huz⟩ ↦ ?_
    rw [mem_vadd_sub_iff] at huW huz
    obtain ⟨g, hg, hg_sum⟩ := (Set.mem_finsetSum s_pos (fun i ↦ w i • B i) (u - shift)).mp huW
    have hdecomp : ∀ i : ι, ∃ a h : EuclideanSpace ℝ (Fin n),
        (i ∈ s → a ∈ A i ∧ h ∈ openHalfCube n) ∧
        (i ∈ s_pos → w i • (a + h) = g i) ∧ (i ∉ s_pos → w i • (a + h) = w i • x₀ i) := fun i ↦ by
      by_cases hip : i ∈ s_pos
      · obtain ⟨p, hpB, hgp⟩ := Set.mem_smul_set.mp (hg hip)
        obtain ⟨zi, hzi, hpz⟩ := Set.mem_iUnion₂.mp hpB
        exact ⟨intVecToEuclidean n zi, p - intVecToEuclidean n zi,
          fun _ ↦ ⟨hzi, mem_vadd_sub_iff.mp hpz⟩, fun _ ↦ by rwa [add_sub_cancel],
          fun h ↦ absurd hip h⟩
      · exact ⟨x₀ i, 0, fun hi ↦ ⟨hx₀ i hi, zero_mem_openHalfCube n⟩,
          fun h ↦ absurd h hip, fun _ ↦ by rw [add_zero]⟩
    choose a h hmem hpos hneg using hdecomp
    have hsum_eq : (∑ i ∈ s, w i • a i) + (∑ i ∈ s, w i • h i) = u := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sdiff hs_sub,
        show ∑ i ∈ s \ s_pos, (w i • a i + w i • h i) = shift from Finset.sum_congr rfl fun i hi ↦
          by rw [← smul_add, hneg i (Finset.mem_sdiff.mp hi).2],
        show ∑ i ∈ s_pos, (w i • a i + w i • h i) = u - shift from
          (Finset.sum_congr rfl fun i hi ↦ by rw [← smul_add, hpos i hi]).trans hg_sum,
        add_sub_cancel]
    refine ⟨∑ i ∈ s, w i • a i,
      Set.finsetSum_mem_finsetSum s (fun i ↦ w i • A i) (fun i ↦ w i • a i) fun i hi ↦
        smul_mem_smul_set (hmem i hi).1,
      (∑ i ∈ s, w i • h i) - (u - intVecToEuclidean n z),
      openHalfCube_sub_mem_openSymmUnitCube ((convex_openHalfCube n).sum_mem
        (fun i hi ↦ (hw_pos i hi).le) hw_sum fun i hi ↦ (hmem i hi).2) huz, ?_⟩
    dsimp only; rw [← add_sub_assoc, hsum_eq, sub_sub_cancel]
  rw [measureReal_def, measure_vadd, ← measureReal_def] at hW_le
  have hrest : ∑ i ∈ s \ s_pos, w i * (latticePointCount n (A i) : ℝ) ^ (1 / (n : ℝ)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Nat.eq_zero_of_not_pos fun hp ↦ (Finset.mem_sdiff.mp hi).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hp⟩),
        Nat.cast_zero, Real.zero_rpow hn_pos.ne', mul_zero]
  rw [← Finset.sum_sdiff hs_sub, hrest, zero_add]
  refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans_le
    (hBM.trans (Real.rpow_le_rpow measureReal_nonneg hW_le hn_pos.le))
  congr 2; have his := (Finset.mem_filter.mp hi).1
  rw [hB_eq i his, measureReal_def, measure_biUnion_finset
    (fun _ _ _ _ h ↦ pairwise_disjoint_vadd_openHalfCube n h)
    (fun _ _ ↦ (measurableSet_openHalfCube n).const_vadd _)]
  simp [measure_vadd, volume_openHalfCube, latticePointCount_def,
    Set.ncard_eq_toFinset_card _ (finite_preimage_intVecToEuclidean_of_isBounded (hAb i his))]

/-- **Sharpness witness for discrete Brunn–Minkowski**: dropping the `+ openSymmUnitCube n`
offset causes the inequality to fail in dimension `1`, e.g. for `K = {0}`, `L = {1}`, and
`lam = 1 / 2`. -/
theorem discrete_brunn_minkowski_sharpness_no_cube :
    let K : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let L : Set (EuclideanSpace ℝ (Fin 1)) := {intVecToEuclidean 1 (fun _ ↦ 1)}
    latticePointCount 1 K = 1 ∧ latticePointCount 1 L = 1 ∧
      latticePointCount 1 ((1 / 2 : ℝ) • K + (1 / 2 : ℝ) • L) = 0 ∧
      ((latticePointCount 1 ((1 / 2 : ℝ) • K + (1 / 2 : ℝ) • L) : ℝ) ^ (1 / (1 : ℝ)) <
        (1 - (1 / 2 : ℝ)) * (latticePointCount 1 K : ℝ) ^ (1 / (1 : ℝ)) +
          (1 / 2 : ℝ) * (latticePointCount 1 L : ℝ) ^ (1 / (1 : ℝ))) := by
  intro K L
  have hK : latticePointCount 1 K = 1 := latticePointCount_singleton_zero 1
  have hL : latticePointCount 1 L = 1 := latticePointCount_singleton_intVecToEuclidean 1 _
  have hsum : (1 / 2 : ℝ) • K + (1 / 2 : ℝ) • L =
      {(1 / 2 : ℝ) • intVecToEuclidean 1 (fun _ ↦ 1)} := by ext x; simp [K, L]
  have h0 : latticePointCount 1 ((1 / 2 : ℝ) • K + (1 / 2 : ℝ) • L) = 0 := by
    rw [hsum, latticePointCount_def]
    have hempty : intVecToEuclidean 1 ⁻¹' {(1 / 2 : ℝ) • intVecToEuclidean 1 (fun _ ↦ 1)} = ∅ := by
      ext z; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro h
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
      simp only [intVecToEuclidean_apply, PiLp.smul_apply, smul_eq_mul] at h0
      norm_num at h0
      have h2 : 2 * z 0 = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (z 0 : ℤ) = 1)
      omega
    rw [hempty, Set.ncard_empty]
  refine ⟨hK, hL, h0, ?_⟩; rw [hK, hL, h0]; norm_num

/-- **Tightness witness for discrete Brunn–Minkowski**: for `K = L = [0, 1]` in dimension `1` and
`lam = 1 / 2`, `G_1(K) = 2` and `G_1((1/2)•K + (1/2)•K + C_1) = 2`, showing exact equality. -/
theorem discrete_brunn_minkowski_tight_unitInterval :
    let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
    latticePointCount 1 K = 2 ∧
      latticePointCount 1 ((1 / 2 : ℝ) • K + (1 / 2 : ℝ) • K + openSymmUnitCube 1) = 2 := by
  intro K
  have hK_pre : intVecToEuclidean 1 ⁻¹' K = {(fun _ ↦ 0), (fun _ ↦ 1)} := by
    ext z; simp only [mem_preimage, mem_ofPred_eq, intVecToEuclidean_apply, Set.mem_Icc,
      mem_insert_iff, mem_singleton_iff, K]
    constructor
    · intro ⟨h0, h1⟩
      have hz0 : 0 ≤ z 0 := by exact_mod_cast h0
      have hz1 : z 0 ≤ 1 := by exact_mod_cast h1
      rcases (by omega : z 0 = 0 ∨ z 0 = 1) with h | h <;>
        [left; right] <;> funext i <;> fin_cases i <;> exact h
    · rintro (rfl | rfl) <;> norm_num
  have hK : latticePointCount 1 K = 2 := by
    rw [latticePointCount_def, hK_pre, Set.ncard_pair (by decide)]
  have hconv : (1 / 2 : ℝ) • K + (1 / 2 : ℝ) • K = K := by
    ext x; simp only [Set.mem_add, Set.mem_smul_set, K, mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith [ha.1, hb.1], by nlinarith [ha.2, hb.2]⟩
    · intro hx; exact ⟨(1 / 2 : ℝ) • x, ⟨x, hx, rfl⟩, (1 / 2 : ℝ) • x, ⟨x, hx, rfl⟩, by module⟩
  have hKC_pre : intVecToEuclidean 1 ⁻¹' (K + openSymmUnitCube 1) =
      {(fun _ ↦ (0 : ℤ)), (fun _ ↦ (1 : ℤ))} := by
    ext z; simp only [mem_preimage, Set.mem_add, K, mem_ofPred_eq, Set.mem_Icc,
      mem_openSymmUnitCube_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, u, hu, hzu⟩
      have h0 : x 0 + u 0 = (z 0 : ℝ) := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hzu
      have hu0 := abs_lt.mp (hu 0)
      have hz_lt : (-1 : ℝ) < (z 0 : ℝ) := by linarith [hx.1, hu0.1]
      have hz_gt : (z 0 : ℝ) < 2 := by linarith [hx.2, hu0.2]
      have h1 : (-1 : ℤ) < z 0 := Int.cast_lt.mp (by simpa using hz_lt)
      have h2 : z 0 < 2 := Int.cast_lt.mp (by simpa using hz_gt)
      rcases (by omega : z 0 = 0 ∨ z 0 = 1) with h | h <;>
        [left; right] <;> funext i <;> fin_cases i <;> exact h
    · rintro (rfl | rfl)
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, 0, zero_mem_openSymmUnitCube 1, by ext i; simp⟩
      · exact ⟨intVecToEuclidean 1 (fun _ ↦ 1), ⟨by simp, by simp⟩,
          0, zero_mem_openSymmUnitCube 1, by ext i; simp⟩
  rw [hconv]; exact ⟨hK, by rw [latticePointCount_def, hKC_pre, Set.ncard_pair (by decide)]⟩

end DiscreteBrunnMinkowski

/-! ### Diamond envelope `f^◇` and discrete Berwald inequality -/

section DiamondEnvelope

/-- The diamond envelope `f^◇` of `f : EuclideanSpace ℝ (Fin n) → ℝ` with respect to `K`,
defined as `sSup ((fun u ↦ K.indicator f (x + u)) '' openSymmUnitCube n)`. -/
@[expose] noncomputable def diamondEnvelope {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun u ↦ K.indicator f (x + u)) '' openSymmUnitCube n)

theorem diamondEnvelope_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    diamondEnvelope K f x = sSup ((fun u ↦ K.indicator f (x + u)) '' openSymmUnitCube n) := rfl

private theorem bddAbove_diamondEnvelope_image {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf_bdd : BddAbove (f '' K))
    (x : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun u ↦ K.indicator f (x + u)) '' openSymmUnitCube n) := by
  obtain ⟨M, hM⟩ := hf_bdd; refine ⟨max M 0, ?_⟩
  rintro _ ⟨u, _, rfl⟩; dsimp only
  by_cases hxu : x + u ∈ K
  · rw [Set.indicator_of_mem hxu]; exact (hM (Set.mem_image_of_mem f hxu)).trans (le_max_left M 0)
  · rw [Set.indicator_of_notMem hxu]; exact le_max_right M 0

/-- If `f ≥ 0` on `K` and `f` is bounded above on `K`, then `diamondEnvelope K f x ≥ 0`. -/
theorem diamondEnvelope_nonneg {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf0 : ∀ x ∈ K, 0 ≤ f x)
    (hf_bdd : BddAbove (f '' K)) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ diamondEnvelope K f x :=
  (Set.indicator_nonneg hf0 x).trans (le_csSup (bddAbove_diamondEnvelope_image K f hf_bdd x)
    ⟨0, zero_mem_openSymmUnitCube n, by simp⟩)

/-- For `x ∈ K`, `f x ≤ diamondEnvelope K f x` whenever `f` is bounded above on `K`. -/
theorem le_diamondEnvelope_of_mem {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_bdd : BddAbove (f '' K))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) :
    f x ≤ diamondEnvelope K f x :=
  le_csSup (bddAbove_diamondEnvelope_image K f hf_bdd x)
    ⟨0, zero_mem_openSymmUnitCube n, by simp [hx]⟩

/-- Outside `K + openSymmUnitCube n`, `diamondEnvelope K f` vanishes identically. -/
theorem diamondEnvelope_eq_zero_of_notMem_add {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ K + openSymmUnitCube n) : diamondEnvelope K f x = 0 := by
  have heq : (fun u ↦ K.indicator f (x + u)) '' openSymmUnitCube n = {0} := by
    ext r; simp only [mem_image, mem_singleton_iff]; constructor
    · rintro ⟨u, hu, rfl⟩
      by_cases hxu : x + u ∈ K
      · exact False.elim (hx ⟨x + u, hxu, -u, (neg_openSymmUnitCube n ▸ Set.neg_mem_neg.mpr hu :
          -u ∈ openSymmUnitCube n), by abel_nf⟩)
      · exact Set.indicator_of_notMem hxu f
    · rintro rfl
      refine ⟨0, zero_mem_openSymmUnitCube n, ?_⟩
      by_cases hxK : x ∈ K
      · exact False.elim (hx ⟨x, hxK, 0, zero_mem_openSymmUnitCube n, add_zero x⟩)
      · simpa using Set.indicator_of_notMem hxK f
  rw [diamondEnvelope_def, heq, csSup_singleton]

/-- Strict superlevel characterization of `diamondEnvelope`: for `t ≥ 0` (when `f` is bounded
above on `K`), `t < diamondEnvelope K f x ↔ x ∈ {y ∈ K | t < f y} + openSymmUnitCube n`. -/
theorem lt_diamondEnvelope_iff_mem_add {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_bdd : BddAbove (f '' K)) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin n)) :
    t < diamondEnvelope K f x ↔ x ∈ {y ∈ K | t < f y} + openSymmUnitCube n := by
  rw [diamondEnvelope_def, lt_csSup_iff (bddAbove_diamondEnvelope_image K f hf_bdd x)
    ⟨K.indicator f x, 0, zero_mem_openSymmUnitCube n, by simp⟩]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, htu⟩; dsimp only at htu
    have hxu : x + u ∈ K := by
      by_contra hnot; rw [Set.indicator_of_notMem hnot] at htu; linarith
    rw [Set.indicator_of_mem hxu] at htu
    exact ⟨x + u, ⟨hxu, htu⟩, -u, (neg_openSymmUnitCube n ▸ Set.neg_mem_neg.mpr hu :
      -u ∈ openSymmUnitCube n), by abel_nf⟩
  · rintro ⟨y, ⟨hyK, hty⟩, u, hu, hyu⟩
    refine ⟨f y, ⟨-u, (neg_openSymmUnitCube n ▸ Set.neg_mem_neg.mpr hu :
      -u ∈ openSymmUnitCube n), ?_⟩, hty⟩
    have hxy : x + -u = y := by rw [← (hyu : y + u = x), add_assoc, add_neg_cancel, add_zero]
    dsimp only; rw [hxy, Set.indicator_of_mem hyK]

/-- Exact hypograph-slice volume formula: for any `x` (when `f ≥ 0` and bounded above on `K`),
the 1D Lebesgue volume of `{t : ℝ | 0 ≤ t ∧ x ∈ {y ∈ K | t ≤ f y} + openSymmUnitCube n}` equals
`diamondEnvelope K f x`. -/
theorem volume_real_Ici_inter_superlevel_add_eq_diamondEnvelope {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf0 : ∀ x ∈ K, 0 ≤ f x) (hf_bdd : BddAbove (f '' K)) (x : EuclideanSpace ℝ (Fin n)) :
    volume.real {t : ℝ | 0 ≤ t ∧ x ∈ {y ∈ K | t ≤ f y} + openSymmUnitCube n} =
      diamondEnvelope K f x := by
  set I : Set ℝ := {t : ℝ | 0 ≤ t ∧ x ∈ {y ∈ K | t ≤ f y} + openSymmUnitCube n}
  have hI_sub : I ⊆ Set.Icc 0 (diamondEnvelope K f x) := by
    rintro t ⟨ht0, y, ⟨hyK, hty⟩, u, hu, hyu⟩
    have hyx : x + -u = y := by rw [← (hyu : y + u = x), add_assoc, add_neg_cancel, add_zero]
    exact ⟨ht0, hty.trans (le_csSup (bddAbove_diamondEnvelope_image K f hf_bdd x)
      ⟨-u, (neg_openSymmUnitCube n ▸ Set.neg_mem_neg.mpr hu : -u ∈ openSymmUnitCube n),
        by dsimp only; rw [hyx, Set.indicator_of_mem hyK]⟩)⟩
  have hIoo_sub : Set.Ioo 0 (diamondEnvelope K f x) ⊆ I := by
    intro t ⟨ht0, htd⟩
    obtain ⟨y, ⟨hyK, hty⟩, u, hu, hyu⟩ :=
      (lt_diamondEnvelope_iff_mem_add hf_bdd ht0.le x).mp htd
    exact ⟨ht0.le, y, ⟨hyK, hty.le⟩, u, hu, hyu⟩
  have hlo : volume (Set.Ioo 0 (diamondEnvelope K f x)) ≤ volume I := measure_mono hIoo_sub
  have hhi : volume I ≤ volume (Set.Icc 0 (diamondEnvelope K f x)) := measure_mono hI_sub
  rw [Real.volume_Ioo, sub_zero] at hlo; rw [Real.volume_Icc, sub_zero] at hhi
  rw [measureReal_def, le_antisymm hhi hlo,
    ENNReal.toReal_ofReal (diamondEnvelope_nonneg hf0 hf_bdd x)]

private theorem integral_Ioc_rpow_mul_indicator_lt {M r : ℝ} (_hM : 0 < M) (hr : 0 < r)
    {a : ℝ} (ha0 : 0 ≤ a) (haM : a ≤ M) :
    ∫ t in Ioc (0 : ℝ) M, r * t ^ (r - 1) * (if t < a then (1 : ℝ) else 0) = a ^ r := by
  have hint_eq : ∀ {b : ℝ}, 0 ≤ b →
      ∫ t in Ioc (0 : ℝ) b, r * t ^ (r - 1) = b ^ r := fun {b} hb ↦ by
    rw [← intervalIntegral.integral_of_le hb, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < r - 1)), sub_add_cancel, Real.zero_rpow hr.ne',
      sub_zero]
    field_simp [hr.ne']
  have hfn_eq : (fun t : ℝ ↦ r * t ^ (r - 1) * (if t < a then (1 : ℝ) else 0)) =
      (Iio a).indicator (fun t : ℝ ↦ r * t ^ (r - 1)) := by
    ext t; by_cases h : t < a <;> simp [h]
  rw [hfn_eq, setIntegral_indicator measurableSet_Iio]
  rcases ha0.eq_or_lt with rfl | ha_pos
  · have he : Ioc (0 : ℝ) M ∩ Iio 0 = ∅ := by
      ext t; simp only [mem_inter_iff, mem_Iio, mem_empty_iff_false, iff_false]
      rintro ⟨⟨h0, _⟩, h1⟩; linarith
    rw [he, setIntegral_empty, Real.zero_rpow hr.ne']
  · have he : Ioc (0 : ℝ) M ∩ Iio a = Ioo 0 a := by
      ext t; simp only [mem_inter_iff, mem_Iio]
      exact ⟨fun ⟨⟨h0, _⟩, hta⟩ ↦ ⟨h0, hta⟩, fun ⟨h0, hta⟩ ↦ ⟨⟨h0, hta.le.trans haM⟩, hta⟩⟩
    rw [he, setIntegral_congr_set Ioo_ae_eq_Ioc, hint_eq ha0]

private theorem sum_rpow_eq_integral_Ioc_latticePointCount {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAb : Bornology.IsBounded A)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg0 : ∀ x ∈ A, 0 ≤ g x) {M r : ℝ} (hM : 0 < M)
    (hr : 0 < r) (hgM : ∀ x ∈ A, g x ≤ M) :
    ∫ x in A, g x ^ r ∂(latticeMeasure n) =
      ∫ t in Ioc (0 : ℝ) M, r * t ^ (r - 1) * (latticePointCount n {x ∈ A | t < g x} : ℝ) := by
  have hfin := finite_preimage_intVecToEuclidean_of_isBounded hAb
  rw [setIntegral_latticeMeasure_eq_sum hfin]
  have hint_z : ∀ z ∈ hfin.toFinset,
      IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1) *
        (if t < g (intVecToEuclidean n z) then (1 : ℝ) else 0)) (Ioc 0 M) := by
    intro z _
    have hwt : IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1)) (Ioc 0 M) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hM.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := M) (r := r - 1)
          (by linarith))).const_mul r
    have hm : AEStronglyMeasurable (fun t : ℝ ↦ r * t ^ (r - 1) *
        (if t < g (intVecToEuclidean n z) then (1 : ℝ) else 0)) (volume.restrict (Ioc 0 M)) := by
      refine (Measurable.aestronglyMeasurable ?_)
      exact (measurable_const.mul (measurable_id.pow_const _)).mul
        ((measurable_const.ite (measurableSet_Iio : MeasurableSet (Iio _)) measurable_const))
    refine hwt.mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htn : 0 ≤ r * t ^ (r - 1) := mul_nonneg hr.le (Real.rpow_nonneg ht.1.le _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg htn]
    split_ifs <;> simp [htn]
  have hsum_int :
      ∑ z ∈ hfin.toFinset, (g (intVecToEuclidean n z)) ^ r =
      ∑ z ∈ hfin.toFinset, ∫ t in Ioc (0 : ℝ) M, r * t ^ (r - 1) *
        (if t < g (intVecToEuclidean n z) then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzA : intVecToEuclidean n z ∈ A := by simpa [Set.Finite.mem_toFinset] using hz
    exact (integral_Ioc_rpow_mul_indicator_lt hM hr (hg0 _ hzA) (hgM _ hzA)).symm
  have hsum_int_sum :
      ∀ s : Finset (Fin n → ℤ),
        (∀ z ∈ s, IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1) *
          (if t < g (intVecToEuclidean n z) then (1 : ℝ) else 0)) (Ioc 0 M)) →
        IntegrableOn (fun t : ℝ ↦ ∑ z ∈ s, r * t ^ (r - 1) *
          (if t < g (intVecToEuclidean n z) then (1 : ℝ) else 0)) (Ioc 0 M) ∧
        ∑ z ∈ s, ∫ t in Ioc (0 : ℝ) M, r * t ^ (r - 1) *
          (if t < g (intVecToEuclidean n z) then (1 : ℝ) else 0) =
        ∫ t in Ioc (0 : ℝ) M, ∑ z ∈ s, r * t ^ (r - 1) *
          (if t < g (intVecToEuclidean n z) then (1 : ℝ) else 0) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro _; simp
    | cons a s ha ih =>
      intro hs
      obtain ⟨hint_s, hsum_s⟩ := ih fun z hz ↦ hs z (Finset.mem_cons_of_mem hz)
      have ha_int := hs a (Finset.mem_cons_self _ _)
      refine ⟨(ha_int.add hint_s).congr_fun
        (fun t _ ↦ by rw [Finset.sum_cons]; rfl) measurableSet_Ioc, ?_⟩
      rw [Finset.sum_cons, hsum_s, ← integral_add ha_int hint_s]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      rw [Finset.sum_cons]
  rw [hsum_int, (hsum_int_sum _ hint_z).2]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  have hpre_sub : intVecToEuclidean n ⁻¹' {x ∈ A | t < g x} =
      (hfin.toFinset.filter fun z ↦ t < g (intVecToEuclidean n z) : Finset (Fin n → ℤ)) := by
    ext z; simp [Set.Finite.mem_toFinset]
  rw [latticePointCount_def, hpre_sub, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private theorem latticePointCount_superlevel_cross_bm {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : Convex ℝ K) (hKb : Bornology.IsBounded K)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_nn : ∀ x ∈ K, 0 ≤ f x) (hf_conc : ConcaveOn ℝ K f)
    {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t) (hts : t < s)
    (hSne : {x ∈ K | s < f x}.Nonempty) :
    (1 - t / s) * (latticePointCount n K : ℝ) ^ (1 / (n : ℝ)) +
      (t / s) * (latticePointCount n {x ∈ K | s < f x} : ℝ) ^ (1 / (n : ℝ)) ≤
      (latticePointCount n ({x ∈ K | t < f x} + openSymmUnitCube n) : ℝ) ^ (1 / (n : ℝ)) := by
  have hKne : K.Nonempty := ⟨hSne.some, hSne.some_mem.1⟩
  have hSb : Bornology.IsBounded {x ∈ K | s < f x} := hKb.subset fun _ h ↦ h.1
  have hlam0 : 0 < t / s := div_pos ht0 hs0
  have hlam1 : t / s < 1 := (div_lt_one hs0).mpr hts
  have hBM := discrete_brunn_minkowski hn hlam0 hlam1 hKne hKb hSne hSb
  have hsub : (1 - t / s) • K + (t / s) • {x ∈ K | s < f x} ⊆ {x ∈ K | t < f x} := by
    rintro _ ⟨_, ⟨x, hxK, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨hKc hxK hy.1 (sub_nonneg.mpr hlam1.le) hlam0.le (sub_add_cancel 1 (t / s)), ?_⟩
    have h1 : t = (1 - t / s) * 0 + (t / s) * s := by field_simp [hs0.ne']; ring
    have h2 : (1 - t / s) * 0 + (t / s) * s < (1 - t / s) * f x + (t / s) * f y := by
      have ha : 0 ≤ (1 - t / s) * f x := mul_nonneg (sub_nonneg.mpr hlam1.le) (hf_nn x hxK)
      have hb : (t / s) * s < (t / s) * f y := mul_lt_mul_of_pos_left hy.2 hlam0
      linarith
    have h3 : (1 - t / s) * f x + (t / s) * f y ≤ f ((1 - t / s) • x + (t / s) • y) := by
      simpa only [smul_eq_mul] using
        hf_conc.2 hxK hy.1 (sub_nonneg.mpr hlam1.le) hlam0.le (sub_add_cancel 1 (t / s))
    rw [← h1] at h2
    exact h2.trans_le h3
  have hsub_add := Set.add_subset_add hsub (Subset.refl (openSymmUnitCube n))
  have hTb : Bornology.IsBounded {x ∈ K | t < f x} := hKb.subset fun _ h ↦ h.1
  have hbdd : Bornology.IsBounded ({x ∈ K | t < f x} + openSymmUnitCube n) :=
    hTb.add (isBounded_openSymmUnitCube n)
  exact hBM.trans (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (latticePointCount_mono hsub_add hbdd)) (by positivity))

private theorem integral_Ioc_rpow_mul_cone_eq (n : ℕ) {r m : ℝ} (hr : 0 < r) (hm : 0 < m) :
    realBinom n r * ∫ t in Ioc (0 : ℝ) m, r * t ^ (r - 1) * (1 - t / m) ^ n = m ^ r := by
  have hcone := realBinom_mul_integral_scaled_cone n hr hm
  have hIoc : ∫ t in Ioi (0 : ℝ),
      (Icc (0 : ℝ) m).indicator (fun t ↦ r * t ^ (r - 1) * (1 - t / m) ^ n) t =
      ∫ t in Ioc (0 : ℝ) m, r * t ^ (r - 1) * (1 - t / m) ^ n := by
    rw [setIntegral_indicator measurableSet_Icc]
    refine setIntegral_congr_set (EventuallyEqSet.of_eq ?_)
    ext t; simp only [mem_inter_iff, mem_Ioi]
    exact ⟨fun ⟨ht0, _, htm⟩ ↦ ⟨ht0, htm⟩, fun ⟨ht0, htm⟩ ↦ ⟨ht0, ht0.le, htm⟩⟩
  rwa [hIoc] at hcone

private theorem integrableOn_Ioc_rpow_mul_antitone {r b C : ℝ} (hr : 0 < r) (hb : 0 ≤ b)
    (_hC : 0 ≤ C) {φ : ℝ → ℝ} (hφ_anti : Antitone φ) (hφ_nn : ∀ t ∈ Ioc (0 : ℝ) b, 0 ≤ φ t)
    (hφ_le : ∀ t ∈ Ioc (0 : ℝ) b, φ t ≤ C) :
    IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1) * φ t) (Ioc 0 b) := by
  have hwt : IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1)) (Ioc 0 b) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := b) (r := r - 1)
        (by linarith))).const_mul r
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ r * t ^ (r - 1) * φ t) (volume.restrict (Ioc 0 b)) :=
    ((measurable_const.mul (measurable_id.pow_const _)).mul hφ_anti.measurable).aestronglyMeasurable
  refine (hwt.const_mul C).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have htn : 0 ≤ r * t ^ (r - 1) := mul_nonneg hr.le (Real.rpow_nonneg ht.1.le _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg htn, abs_of_nonneg (hφ_nn t ht)]
  exact (mul_le_mul_of_nonneg_left (hφ_le t ht) htn).trans_eq (mul_comm _ _)

private theorem integral_q_le_of_crossing_dom {p q M m t₀ : ℝ} (hp : 0 < p) (hpq : p < q)
    (hM : 0 < M) (hmM : M ≤ m) (ht₀0 : 0 ≤ t₀) (ht₀M : t₀ ≤ M)
    {φ φd ψ : ℝ → ℝ}
    (hφ_le_φd : ∀ t ∈ Ioc (0 : ℝ) M, φ t ≤ φd t)
    (hint_φdp : IntegrableOn (fun t : ℝ ↦ p * t ^ (p - 1) * φd t) (Ioc 0 M))
    (hint_ψp : IntegrableOn (fun t : ℝ ↦ p * t ^ (p - 1) * ψ t) (Ioc 0 m))
    (hint_φq : IntegrableOn (fun t : ℝ ↦ q * t ^ (q - 1) * φ t) (Ioc 0 M))
    (hint_ψq : IntegrableOn (fun t : ℝ ↦ q * t ^ (q - 1) * ψ t) (Ioc 0 m))
    (h_eq_p : ∫ t in Ioc (0 : ℝ) M, p * t ^ (p - 1) * φd t =
      ∫ t in Ioc (0 : ℝ) m, p * t ^ (p - 1) * ψ t)
    (h_below : ∀ t ∈ Ioo (0 : ℝ) t₀, ψ t ≤ φd t)
    (h_above : ∀ t ∈ Ioo t₀ M, φ t ≤ ψ t)
    (h_ψ_nn : ∀ t ∈ Ioc (0 : ℝ) m, 0 ≤ ψ t) :
    ∫ t in Ioc (0 : ℝ) M, q * t ^ (q - 1) * φ t ≤
      ∫ t in Ioc (0 : ℝ) m, q * t ^ (q - 1) * ψ t := by
  have hm : 0 < m := hM.trans_le hmM
  have hq : 0 < q := hp.trans hpq
  let Φ : ℝ → ℝ := (Ioc (0 : ℝ) M).indicator φ
  let Φd : ℝ → ℝ := (Ioc (0 : ℝ) M).indicator φd
  have hinter : Ioc (0 : ℝ) m ∩ Ioc (0 : ℝ) M = Ioc (0 : ℝ) M :=
    inter_eq_right.mpr (Ioc_subset_Ioc_right hmM)
  have hext : ∀ {r : ℝ} {g : ℝ → ℝ},
      IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1) * g t) (Ioc 0 M) →
      IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1) * (Ioc (0 : ℝ) M).indicator g t) (Ioc 0 m) ∧
        ∫ t in Ioc (0 : ℝ) m, r * t ^ (r - 1) * (Ioc (0 : ℝ) M).indicator g t =
          ∫ t in Ioc (0 : ℝ) M, r * t ^ (r - 1) * g t := fun {r g} hint ↦ by
    have hfun : (fun t : ℝ ↦ r * t ^ (r - 1) * (Ioc (0 : ℝ) M).indicator g t) =
        (Ioc (0 : ℝ) M).indicator (fun t : ℝ ↦ r * t ^ (r - 1) * g t) := by
      ext t; by_cases ht : t ∈ Ioc (0 : ℝ) M <;> simp [ht]
    rw [hfun]
    have hint_m : IntegrableOn
        ((Ioc (0 : ℝ) M).indicator (fun t : ℝ ↦ r * t ^ (r - 1) * g t)) (Ioc 0 m) := by
      rw [← integrable_indicator_iff measurableSet_Ioc, indicator_indicator, hinter]
      exact (integrable_indicator_iff measurableSet_Ioc).mpr hint
    refine ⟨hint_m, ?_⟩
    rw [setIntegral_indicator measurableSet_Ioc, hinter]
  obtain ⟨hΦdp_int, hΦdp_eq⟩ := hext hint_φdp
  obtain ⟨hΦq_int, hΦq_eq⟩ := hext hint_φq
  rw [← hΦq_eq]
  have hdiff_p0 : ∫ t in Ioc (0 : ℝ) m, p * t ^ (p - 1) * (Φd t - ψ t) = 0 := by
    have hsub : (fun t ↦ p * t ^ (p - 1) * (Φd t - ψ t)) =
        fun t ↦ p * t ^ (p - 1) * Φd t - p * t ^ (p - 1) * ψ t := funext fun _ ↦ by ring
    rw [hsub, integral_sub hΦdp_int hint_ψp, hΦdp_eq, h_eq_p, sub_self]
  have hae_ne : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) m)), t ≠ t₀ ∧ t ≠ M := by
    rw [ae_iff]
    have hsub : {t : ℝ | ¬(t ≠ t₀ ∧ t ≠ M)} ⊆ {t₀} ∪ {M} := fun t ht ↦ by
      simp only [mem_ofPred_eq, mem_union, mem_singleton_iff, not_and_or, not_not] at ht ⊢
      exact ht
    exact measure_mono_null hsub (measure_union_null (measure_singleton t₀) (measure_singleton M))
  have h_above_ae : ∀ t ∈ Ioc (0 : ℝ) m, t ≠ t₀ → t ≠ M → t₀ < t → Φ t ≤ ψ t := by
    intro t ht _ htM hlt
    by_cases htM_le : t ≤ M
    · rw [show Φ t = φ t from indicator_of_mem (Set.mem_Ioc.mpr ⟨ht.1, htM_le⟩) φ]
      exact h_above t ⟨hlt, lt_of_le_of_ne htM_le htM⟩
    · rw [show Φ t = 0 from indicator_of_notMem (fun (h : t ∈ Ioc (0 : ℝ) M) ↦ htM_le h.2) φ]
      exact h_ψ_nn t ht
  have hΦ_le_Φd : ∀ t ∈ Ioc (0 : ℝ) m, Φ t ≤ Φd t := fun t ht ↦ by
    by_cases htM_le : t ≤ M
    · rw [show Φ t = φ t from indicator_of_mem (Set.mem_Ioc.mpr ⟨ht.1, htM_le⟩) φ,
        show Φd t = φd t from indicator_of_mem (Set.mem_Ioc.mpr ⟨ht.1, htM_le⟩) φd]
      exact hφ_le_φd t ⟨ht.1, htM_le⟩
    · rw [show Φ t = 0 from indicator_of_notMem (fun (h : t ∈ Ioc (0 : ℝ) M) ↦ htM_le h.2) φ,
        show Φd t = 0 from indicator_of_notMem (fun (h : t ∈ Ioc (0 : ℝ) M) ↦ htM_le h.2) φd]
  rcases ht₀0.eq_or_lt with rfl | ht₀_pos
  · have hae_le : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) m)),
        q * t ^ (q - 1) * Φ t ≤ q * t ^ (q - 1) * ψ t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ne] with t ht hne
      exact mul_le_mul_of_nonneg_left (h_above_ae t ht hne.1 hne.2 ht.1)
        (mul_nonneg hq.le (Real.rpow_nonneg ht.1.le _))
    exact integral_mono_ae hΦq_int hint_ψq hae_le
  · set c : ℝ := (q / p) * t₀ ^ (q - p)
    have hc : 0 ≤ c := by positivity
    have hdiff_le : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) m)),
        q * t ^ (q - 1) * (Φ t - ψ t) ≤ c * (p * t ^ (p - 1) * (Φd t - ψ t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ne] with t ht hne
      rcases lt_or_gt_of_ne hne.1 with hlt | hgt
      · have hΦdt : Φd t = φd t := indicator_of_mem (Set.mem_Ioc.mpr ⟨ht.1, hlt.le.trans ht₀M⟩) φd
        have hfn : 0 ≤ Φd t - ψ t := sub_nonneg.mpr (hΦdt ▸ h_below t ⟨ht.1, hlt⟩)
        have hpow : t ^ (q - 1) ≤ t₀ ^ (q - p) * t ^ (p - 1) := by
          rw [show t ^ (q - 1) = t ^ (q - p) * t ^ (p - 1) by
            rw [← Real.rpow_add ht.1]; congr 1; ring]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow ht.1.le hlt.le (sub_nonneg.mpr hpq.le))
            (Real.rpow_nonneg ht.1.le _)
        have hce : q * (t₀ ^ (q - p) * t ^ (p - 1)) = c * (p * t ^ (p - 1)) := by
          dsimp [c]; field_simp [hp.ne']
        have hfac : q * t ^ (q - 1) ≤ c * (p * t ^ (p - 1)) :=
          (mul_le_mul_of_nonneg_left hpow hq.le).trans_eq hce
        have h1 : q * t ^ (q - 1) * (Φ t - ψ t) ≤ q * t ^ (q - 1) * (Φd t - ψ t) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right (hΦ_le_Φd t ht) _)
            (mul_nonneg hq.le (Real.rpow_nonneg ht.1.le _))
        exact h1.trans ((mul_le_mul_of_nonneg_right hfac hfn).trans_eq (mul_assoc _ _ _))
      · have hfn : Φ t - ψ t ≤ 0 := sub_nonpos.mpr (h_above_ae t ht hne.1 hne.2 hgt)
        have hpow : t₀ ^ (q - p) * t ^ (p - 1) ≤ t ^ (q - 1) := by
          rw [show t ^ (q - 1) = t ^ (q - p) * t ^ (p - 1) by
            rw [← Real.rpow_add ht.1]; congr 1; ring]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow ht₀_pos.le hgt.le (sub_nonneg.mpr hpq.le))
            (Real.rpow_nonneg ht.1.le _)
        have hce : c * (p * t ^ (p - 1)) = q * (t₀ ^ (q - p) * t ^ (p - 1)) := by
          dsimp [c]; field_simp [hp.ne']
        have hfac : c * (p * t ^ (p - 1)) ≤ q * t ^ (q - 1) :=
          hce.symm ▸ mul_le_mul_of_nonneg_left hpow hq.le
        have h1 : q * t ^ (q - 1) * (Φ t - ψ t) ≤ c * (p * t ^ (p - 1)) * (Φ t - ψ t) := by
          nlinarith
        have h2 : c * (p * t ^ (p - 1)) * (Φ t - ψ t) ≤
            c * (p * t ^ (p - 1)) * (Φd t - ψ t) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right (hΦ_le_Φd t ht) _)
            (mul_nonneg hc (mul_nonneg hp.le (Real.rpow_nonneg ht.1.le _)))
        exact (h1.trans h2).trans_eq (mul_assoc _ _ _)
    have hint_dp : IntegrableOn (fun t ↦ c * (p * t ^ (p - 1) * (Φd t - ψ t))) (Ioc 0 m) :=
      ((hΦdp_int.sub hint_ψp).congr (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ ↦ by
        simp only [Pi.sub_apply]; ring)).const_mul c
    have hint_dq : IntegrableOn (fun t ↦ q * t ^ (q - 1) * (Φ t - ψ t)) (Ioc 0 m) :=
      (hΦq_int.sub hint_ψq).congr (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ ↦ by
        simp only [Pi.sub_apply]; ring)
    have hle_int := integral_mono_ae hint_dq hint_dp hdiff_le
    rw [integral_const_mul, hdiff_p0, mul_zero] at hle_int
    have hsub : (fun t ↦ q * t ^ (q - 1) * (Φ t - ψ t)) =
        fun t ↦ q * t ^ (q - 1) * Φ t - q * t ^ (q - 1) * ψ t := funext fun _ ↦ by ring
    rwa [hsub, integral_sub hΦq_int hint_ψq, sub_nonpos] at hle_int

private theorem integrableOn_Ioc_rpow_mul_cone (n : ℕ) {r b C : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hC : 0 ≤ C) :
    IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1) * (C * (1 - t / b) ^ n)) (Ioc 0 b) := by
  have hwt : IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1)) (Ioc 0 b) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := b) (r := r - 1)
        (by linarith))).const_mul r
  have hm : AEStronglyMeasurable
      (fun t : ℝ ↦ r * t ^ (r - 1) * (C * (1 - t / b) ^ n)) (volume.restrict (Ioc 0 b)) :=
    ((measurable_const.mul (measurable_id.pow_const _)).mul
      (measurable_const.mul ((measurable_const.sub (measurable_id.div_const b)).pow_const n))
      ).aestronglyMeasurable
  refine (hwt.const_mul C).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have htn : 0 ≤ r * t ^ (r - 1) := mul_nonneg hr.le (Real.rpow_nonneg ht.1.le _)
  have h1t0 : 0 ≤ 1 - t / b := sub_nonneg.mpr ((div_le_one hb).mpr ht.2)
  have h1t1 : 1 - t / b ≤ 1 := sub_le_self 1 (div_pos ht.1 hb).le
  have hpow : (1 - t / b) ^ n ≤ 1 := pow_le_one₀ h1t0 h1t1
  have hnn : 0 ≤ C * (1 - t / b) ^ n := mul_nonneg hC (pow_nonneg h1t0 n)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg htn, abs_of_nonneg hnn]
  calc r * t ^ (r - 1) * (C * (1 - t / b) ^ n)
      ≤ r * t ^ (r - 1) * (C * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC) htn
    _ = C * (r * t ^ (r - 1)) := by ring

/-- **Discrete Berwald inequality** (Alonso-Gutiérrez–Lucas–Yepes Nicolàs, Theorem 1.4):
for a convex bounded set `K ⊆ EuclideanSpace ℝ (Fin n)` containing `0`, a nonnegative concave
function `f : EuclideanSpace ℝ (Fin n) → ℝ` on `K` attaining its maximum on `K` at `0`, and
`0 < p < q`,
`(binom(n+q, n) / G_n(K) * ∫ x in K, f x ^ q ∂(latticeMeasure n)) ^ q⁻¹ ≤
  (binom(n+p, n) / G_n(K) * ∫ x in K + C_n, (f^◇) x ^ p ∂(latticeMeasure n)) ^ p⁻¹`. -/
theorem discrete_berwald {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKc : Convex ℝ K) (hKb : Bornology.IsBounded K)
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_nn : ∀ x ∈ K, 0 ≤ f x)
    (hf_conc : ConcaveOn ℝ K f) (hf_max : ∀ x ∈ K, f x ≤ f 0)
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    (realBinom n q * (latticePointCount n K : ℝ)⁻¹ *
      ∫ x in K, f x ^ q ∂(latticeMeasure n)) ^ q⁻¹ ≤
      (realBinom n p * (latticePointCount n K : ℝ)⁻¹ *
        ∫ x in K + openSymmUnitCube n,
          diamondEnvelope K f x ^ p ∂(latticeMeasure n)) ^ p⁻¹ := by
  have hq : 0 < q := hp.trans hpq
  have hf_bdd : BddAbove (f '' K) := ⟨f 0, fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ hf_max x hx⟩
  have hKCb : Bornology.IsBounded (K + openSymmUnitCube n) :=
    hKb.add (isBounded_openSymmUnitCube n)
  have hGK_ge1 : (1 : ℝ) ≤ (latticePointCount n K : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt ((latticePointCount_pos_iff hKb).mpr ⟨0, by simpa using h0K⟩)
  have hGK_pos : (0 : ℝ) < (latticePointCount n K : ℝ) := by linarith
  have hRHS_nn : 0 ≤ realBinom n p * (latticePointCount n K : ℝ)⁻¹ *
      ∫ x in K + openSymmUnitCube n, diamondEnvelope K f x ^ p ∂(latticeMeasure n) := by
    refine mul_nonneg (mul_nonneg (realBinom_nonneg n (by linarith)) (inv_nonneg.mpr hGK_pos.le)) ?_
    rw [setIntegral_latticeMeasure_eq_sum (finite_preimage_intVecToEuclidean_of_isBounded hKCb)]
    exact Finset.sum_nonneg fun z _ ↦ Real.rpow_nonneg (diamondEnvelope_nonneg hf_nn hf_bdd _) _
  rcases (hf_nn 0 h0K).eq_or_lt with hM0 | hM
  · have h_zero : ∫ x in K, f x ^ q ∂(latticeMeasure n) = 0 := by
      rw [setIntegral_latticeMeasure_eq_sum (finite_preimage_intVecToEuclidean_of_isBounded hKb)]
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      have hzK : intVecToEuclidean n z ∈ K := by simpa [Set.Finite.mem_toFinset] using hz
      have hfz : f (intVecToEuclidean n z) = 0 :=
        le_antisymm ((hf_max _ hzK).trans hM0.symm.le) (hf_nn _ hzK)
      simp [hfz, Real.zero_rpow hq.ne']
    rw [h_zero, mul_zero, Real.zero_rpow (inv_ne_zero hq.ne')]
    exact Real.rpow_nonneg hRHS_nn _
  rcases eq_or_ne n 0 with rfl | hn0
  · have hfinK := finite_preimage_intVecToEuclidean_of_isBounded hKb
    have hfinKC := finite_preimage_intVecToEuclidean_of_isBounded hKCb
    have hK_int : ∫ x in K, f x ^ q ∂(latticeMeasure 0) = f 0 ^ q := by
      rw [setIntegral_latticeMeasure_eq_sum hfinK]
      have hfs : hfinK.toFinset = {0} := by
        ext z; simp only [Set.Finite.mem_toFinset, mem_preimage, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim z 0, fun h ↦ by rw [h, map_zero]; exact h0K⟩
      rw [hfs, Finset.sum_singleton, map_zero]
    have hKC_int : ∫ x in K + openSymmUnitCube 0,
        diamondEnvelope K f x ^ p ∂(latticeMeasure 0) = diamondEnvelope K f 0 ^ p := by
      rw [setIntegral_latticeMeasure_eq_sum hfinKC]
      have h0KC : (0 : EuclideanSpace ℝ (Fin 0)) ∈ K + openSymmUnitCube 0 :=
        ⟨0, h0K, 0, zero_mem_openSymmUnitCube 0, add_zero 0⟩
      have hfs : hfinKC.toFinset = {0} := by
        ext z; simp only [Set.Finite.mem_toFinset, mem_preimage, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim z 0, fun h ↦ by rw [h, map_zero]; exact h0KC⟩
      rw [hfs, Finset.sum_singleton, map_zero]
    have hGK1 : latticePointCount 0 K = 1 := by
      rw [latticePointCount_def, show intVecToEuclidean 0 ⁻¹' K = {0} by
        ext z; simp only [mem_preimage, mem_singleton_iff]
        exact ⟨fun _ ↦ Subsingleton.elim z 0, fun h ↦ by rw [h, map_zero]; exact h0K⟩,
        Set.ncard_singleton]
    rw [hK_int, hKC_int, hGK1, Nat.cast_one, inv_one, realBinom_zero, realBinom_zero]
    simp only [one_mul, mul_one]
    rw [← Real.rpow_mul hM.le, mul_inv_cancel₀ hq.ne', Real.rpow_one,
      ← Real.rpow_mul (diamondEnvelope_nonneg hf_nn hf_bdd 0), mul_inv_cancel₀ hp.ne',
      Real.rpow_one]
    exact le_diamondEnvelope_of_mem hf_bdd h0K
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set M : ℝ := f 0
  have hdiam_le : ∀ x ∈ K + openSymmUnitCube n, diamondEnvelope K f x ≤ M := fun x _ ↦ by
    refine csSup_le ⟨K.indicator f x, 0, zero_mem_openSymmUnitCube n, by simp⟩ ?_
    rintro _ ⟨u, _, rfl⟩; dsimp only
    by_cases hxu : x + u ∈ K
    · rw [Set.indicator_of_mem hxu]; exact hf_max _ hxu
    · rw [Set.indicator_of_notMem hxu]; exact hM.le
  have hSb : ∀ t : ℝ, Bornology.IsBounded {x ∈ K | t < f x} := fun t ↦
    hKb.subset fun _ h ↦ h.1
  set φ : ℝ → ℝ := fun t ↦ (latticePointCount n {x ∈ K | t < f x} : ℝ)
  set φd : ℝ → ℝ := fun t ↦ (latticePointCount n ({x ∈ K | t < f x} + openSymmUnitCube n) : ℝ)
  have hφ_anti : Antitone φ := fun s t hst ↦ Nat.cast_le.mpr
    (latticePointCount_mono (fun _ hx ↦ ⟨hx.1, hst.trans_lt hx.2⟩) (hSb s))
  have hφd_anti : Antitone φd := fun s t hst ↦ Nat.cast_le.mpr
    (latticePointCount_mono (Set.add_subset_add (fun _ hx ↦ ⟨hx.1, hst.trans_lt hx.2⟩) Subset.rfl)
      ((hSb s).add (isBounded_openSymmUnitCube n)))
  have hφ_le_φd : ∀ t : ℝ, φ t ≤ φd t := fun t ↦ Nat.cast_le.mpr
    (latticePointCount_mono (fun x hx ↦ ⟨x, hx, 0, zero_mem_openSymmUnitCube n, add_zero x⟩)
      ((hSb t).add (isBounded_openSymmUnitCube n)))
  have hφd_sub_eq : ∀ t : ℝ, 0 ≤ t →
      {x ∈ K + openSymmUnitCube n | t < diamondEnvelope K f x} =
        {y ∈ K | t < f y} + openSymmUnitCube n := fun t ht ↦ by
    ext x; simp only [mem_ofPred_eq, lt_diamondEnvelope_iff_mem_add hf_bdd ht x]
    exact ⟨fun h ↦ h.2, fun h ↦
      ⟨Set.add_subset_add (show {y ∈ K | t < f y} ⊆ K from fun _ hy ↦ hy.1) Subset.rfl h, h⟩⟩
  have h_lhs_cake : ∫ x in K, f x ^ q ∂(latticeMeasure n) =
      ∫ t in Ioc (0 : ℝ) M, q * t ^ (q - 1) * φ t :=
    sum_rpow_eq_integral_Ioc_latticePointCount hKb hf_nn hM hq hf_max
  have h_rhs_cake : ∫ x in K + openSymmUnitCube n, diamondEnvelope K f x ^ p ∂(latticeMeasure n) =
      ∫ t in Ioc (0 : ℝ) M, p * t ^ (p - 1) * φd t := by
    rw [sum_rpow_eq_integral_Ioc_latticePointCount hKCb
      (fun x _ ↦ diamondEnvelope_nonneg hf_nn hf_bdd x) hM hp hdiam_le]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hφd_sub_eq t ht.1.le]
  set GK : ℝ := (latticePointCount n K : ℝ)
  set m : ℝ := (realBinom n p * GK⁻¹ * ∫ t in Ioc (0 : ℝ) M, p * t ^ (p - 1) * φd t) ^ p⁻¹
  have h_rhs_eq_m : (realBinom n p * GK⁻¹ *
      ∫ x in K + openSymmUnitCube n, diamondEnvelope K f x ^ p ∂(latticeMeasure n)) ^ p⁻¹ = m := by
    rw [h_rhs_cake]
  rw [h_rhs_eq_m]
  have hint_φq : IntegrableOn (fun t : ℝ ↦ q * t ^ (q - 1) * φ t) (Ioc 0 M) :=
    integrableOn_Ioc_rpow_mul_antitone hq hM.le hGK_pos.le hφ_anti
      (fun _ _ ↦ Nat.cast_nonneg _)
      (fun _ _ ↦ Nat.cast_le.mpr (latticePointCount_mono (fun _ h ↦ h.1) hKb))
  have hint_φdp : IntegrableOn (fun t : ℝ ↦ p * t ^ (p - 1) * φd t) (Ioc 0 M) :=
    integrableOn_Ioc_rpow_mul_antitone hp hM.le (Nat.cast_nonneg _) hφd_anti
      (fun _ _ ↦ Nat.cast_nonneg _)
      (fun _ _ ↦ Nat.cast_le.mpr (latticePointCount_mono
        (Set.add_subset_add (fun _ h ↦ h.1) Subset.rfl) hKCb))
  have hmM : M ≤ m := by
    have hcone_le : ∀ t ∈ Ioo (0 : ℝ) M, GK * (1 - t / M) ^ n ≤ φd t := fun t ⟨ht0, htM⟩ ↦ by
      have hrpow_le : ∀ s ∈ Ioo t M, (1 - t / s) * GK ^ (1 / (n : ℝ)) ≤ φd t ^ (1 / (n : ℝ)) := by
        intro s ⟨hts, hsM⟩
        have hs0 : 0 < s := ht0.trans hts
        have hSne : {x ∈ K | s < f x}.Nonempty := ⟨0, h0K, hsM⟩
        have hbm := latticePointCount_superlevel_cross_bm hn hKc hKb hf_nn hf_conc hs0 ht0 hts hSne
        have hnonneg : 0 ≤ (t / s) * φ s ^ (1 / (n : ℝ)) :=
          mul_nonneg (div_pos ht0 hs0).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        linarith
      have ht_lim : Tendsto (fun s : ℝ ↦ (1 - t / s) * GK ^ (1 / (n : ℝ)))
          (𝓝[<] M) (𝓝 ((1 - t / M) * GK ^ (1 / (n : ℝ)))) :=
        ((tendsto_const_nhds.sub (tendsto_const_nhds.div tendsto_id hM.ne')).mul_const _).mono_left
          nhdsWithin_le_nhds
      have h_ev : ∀ᶠ s in 𝓝[<] M, (1 - t / s) * GK ^ (1 / (n : ℝ)) ≤ φd t ^ (1 / (n : ℝ)) := by
        filter_upwards [Ioo_mem_nhdsLT htM] with s hs
        exact hrpow_le s hs
      have hrpow_M : (1 - t / M) * GK ^ (1 / (n : ℝ)) ≤ φd t ^ (1 / (n : ℝ)) :=
        le_of_tendsto ht_lim h_ev
      have h1tM : 0 ≤ 1 - t / M := sub_nonneg.mpr ((div_le_one hM).mpr htM.le)
      have hpow_n := Real.rpow_le_rpow (mul_nonneg h1tM (Real.rpow_nonneg hGK_pos.le _))
        hrpow_M hn_pos.le
      rw [Real.mul_rpow h1tM (Real.rpow_nonneg hGK_pos.le _),
        ← Real.rpow_mul hGK_pos.le, one_div_mul_cancel hn_pos.ne', Real.rpow_one,
        ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hn_pos.ne', Real.rpow_one,
        Real.rpow_natCast (1 - t / M) n] at hpow_n
      linarith
    have hint_cone_M := integrableOn_Ioc_rpow_mul_cone n hp hM hGK_pos.le
    have hae_le : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) M)),
        p * t ^ (p - 1) * (GK * (1 - t / M) ^ n) ≤ p * t ^ (p - 1) * φd t := by
      have hae_ne : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) M)), t ≠ M := by
        rw [ae_iff]
        exact measure_mono_null (fun t ht ↦ by simpa using ht) (measure_singleton M)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ne] with t ht htM
      exact mul_le_mul_of_nonneg_left (hcone_le t ⟨ht.1, lt_of_le_of_ne ht.2 htM⟩)
        (mul_nonneg hp.le (Real.rpow_nonneg ht.1.le _))
    have hint_le := integral_mono_ae hint_cone_M hint_φdp hae_le
    have hbin_pos : 0 < realBinom n p := realBinom_pos n (by linarith)
    have hcone_M : ∫ t in Ioc (0 : ℝ) M, p * t ^ (p - 1) * (1 - t / M) ^ n =
        M ^ p / realBinom n p :=
      (eq_div_iff hbin_pos.ne').mpr
        (by rw [mul_comm]; exact integral_Ioc_rpow_mul_cone_eq n hp hM)
    have hcone_eq : ∫ t in Ioc (0 : ℝ) M, p * t ^ (p - 1) * (GK * (1 - t / M) ^ n) =
        GK * M ^ p / realBinom n p := by
      have hpull : ∫ t in Ioc (0 : ℝ) M, p * t ^ (p - 1) * (GK * (1 - t / M) ^ n) =
          GK * ∫ t in Ioc (0 : ℝ) M, p * t ^ (p - 1) * (1 - t / M) ^ n := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
      rw [hpull, hcone_M, mul_div_assoc]
    rw [hcone_eq] at hint_le
    have hMp_le_mp :
        M ^ p ≤ realBinom n p * GK⁻¹ * ∫ t in Ioc (0 : ℝ) M, p * t ^ (p - 1) * φd t := by
      calc M ^ p = realBinom n p * GK⁻¹ * (GK * M ^ p / realBinom n p) := by
            field_simp [hbin_pos.ne', hGK_pos.ne']
        _ ≤ realBinom n p * GK⁻¹ * ∫ t in Ioc (0 : ℝ) M, p * t ^ (p - 1) * φd t :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hM.le p) hMp_le_mp (inv_nonneg.mpr hp.le)
    rwa [← Real.rpow_mul hM.le, mul_inv_cancel₀ hp.ne', Real.rpow_one] at hrpow
  have hm_pos : 0 < m := hM.trans_le hmM
  let ψ : ℝ → ℝ := fun t ↦ GK * (1 - t / m) ^ n
  have hψ_nn : ∀ t ∈ Ioc (0 : ℝ) m, 0 ≤ ψ t := fun t ht ↦
    mul_nonneg hGK_pos.le (pow_nonneg (sub_nonneg.mpr ((div_le_one hm_pos).mpr ht.2)) n)
  have hint_ψp : IntegrableOn (fun t : ℝ ↦ p * t ^ (p - 1) * ψ t) (Ioc 0 m) :=
    integrableOn_Ioc_rpow_mul_cone n hp hm_pos hGK_pos.le
  have hint_ψq : IntegrableOn (fun t : ℝ ↦ q * t ^ (q - 1) * ψ t) (Ioc 0 m) :=
    integrableOn_Ioc_rpow_mul_cone n hq hm_pos hGK_pos.le
  have h_eq_p : ∫ t in Ioc (0 : ℝ) M, p * t ^ (p - 1) * φd t =
      ∫ t in Ioc (0 : ℝ) m, p * t ^ (p - 1) * ψ t := by
    have hpull : ∫ t in Ioc (0 : ℝ) m, p * t ^ (p - 1) * ψ t =
        GK * ∫ t in Ioc (0 : ℝ) m, p * t ^ (p - 1) * (1 - t / m) ^ n := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
    have hbin_pos : 0 < realBinom n p := realBinom_pos n (by linarith)
    have hcone_m : ∫ t in Ioc (0 : ℝ) m, p * t ^ (p - 1) * (1 - t / m) ^ n =
        m ^ p / realBinom n p :=
      (eq_div_iff hbin_pos.ne').mpr
        (by rw [mul_comm]; exact integral_Ioc_rpow_mul_cone_eq n hp hm_pos)
    have hm_pow : m ^ p = realBinom n p * GK⁻¹ * ∫ t in Ioc (0 : ℝ) M, p * t ^ (p - 1) * φd t := by
      dsimp [m]
      rw [← Real.rpow_mul (by
        refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_)
        exact mul_nonneg (mul_nonneg hp.le (Real.rpow_nonneg ht.1.le _)) (Nat.cast_nonneg _)),
        inv_mul_cancel₀ hp.ne', Real.rpow_one]
    rw [hpull, hcone_m]
    calc ∫ t in Ioc (0 : ℝ) M, p * t ^ (p - 1) * φd t
        = GK * (realBinom n p)⁻¹ *
            (realBinom n p * GK⁻¹ * ∫ t in Ioc (0 : ℝ) M, p * t ^ (p - 1) * φd t) := by
          field_simp [hbin_pos.ne', hGK_pos.ne']
      _ = GK * (realBinom n p)⁻¹ * m ^ p := by rw [hm_pow]
      _ = GK * (m ^ p / realBinom n p) := by ring
  let S : Set ℝ := {t ∈ Ioo (0 : ℝ) M | ψ t < φ t}
  have hS_bdd : BddAbove S := ⟨M, fun _ h ↦ h.1.2.le⟩
  have h_int_q_le : ∫ t in Ioc (0 : ℝ) M, q * t ^ (q - 1) * φ t ≤
      ∫ t in Ioc (0 : ℝ) m, q * t ^ (q - 1) * ψ t := by
    by_cases hSne : S.Nonempty
    · set t₀ : ℝ := sSup S
      have ht₀0 : 0 ≤ t₀ := le_trans (hSne.some_mem.1.1.le) (le_csSup hS_bdd hSne.some_mem)
      have ht₀M : t₀ ≤ M := csSup_le hSne fun _ h ↦ h.1.2.le
      refine integral_q_le_of_crossing_dom hp hpq hM hmM ht₀0 ht₀M
        (fun t _ ↦ hφ_le_φd t) hint_φdp hint_ψp hint_φq hint_ψq h_eq_p ?_ ?_ hψ_nn
      · intro t ⟨ht0, htt₀⟩
        obtain ⟨s, hs, hts⟩ := (lt_csSup_iff hS_bdd hSne).mp htt₀
        have hsM : s < M := hs.1.2
        have hs0 : 0 < s := ht0.trans hts
        have hψs_nn : 0 ≤ ψ s := hψ_nn s ⟨hs0, hsM.le.trans hmM⟩
        have hφs_pos : 0 < φ s := hψs_nn.trans_lt hs.2
        have hSne_f : {x ∈ K | s < f x}.Nonempty := by
          obtain ⟨z, hz⟩ := (latticePointCount_pos_iff (hSb s)).mp (Nat.cast_pos.mp hφs_pos)
          exact ⟨intVecToEuclidean n z, hz⟩
        have hbm :=
          latticePointCount_superlevel_cross_bm hn hKc hKb hf_nn hf_conc hs0 ht0 hts hSne_f
        have hψs_lt : ψ s ^ (1 / (n : ℝ)) < φ s ^ (1 / (n : ℝ)) :=
          Real.rpow_lt_rpow hψs_nn hs.2 (by positivity)
        have hψ_eval : ∀ u ∈ Ioc (0 : ℝ) m, ψ u ^ (1 / (n : ℝ)) =
            GK ^ (1 / (n : ℝ)) * (1 - u / m) := fun u hu ↦ by
          have h1u : 0 ≤ 1 - u / m := sub_nonneg.mpr ((div_le_one hm_pos).mpr hu.2)
          dsimp [ψ]
          rw [Real.mul_rpow hGK_pos.le (pow_nonneg h1u n), ← Real.rpow_natCast (1 - u / m) n,
            ← Real.rpow_mul h1u, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
        have hbm_lin : (1 - t / s) * GK ^ (1 / (n : ℝ)) + (t / s) * ψ s ^ (1 / (n : ℝ)) ≤
            φd t ^ (1 / (n : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hψs_lt.le (div_pos ht0 hs0).le
          linarith
        rw [hψ_eval s ⟨hs0, hsM.le.trans hmM⟩] at hbm_lin
        have hcomb : (1 - t / s) * GK ^ (1 / (n : ℝ)) +
            (t / s) * (GK ^ (1 / (n : ℝ)) * (1 - s / m)) =
            GK ^ (1 / (n : ℝ)) * (1 - t / m) := by
          field_simp [hs0.ne', hm_pos.ne']; ring
        have ht_mem : t ∈ Ioc (0 : ℝ) m := ⟨ht0, (hts.trans hsM).le.trans hmM⟩
        rw [hcomb, ← hψ_eval t ht_mem] at hbm_lin
        have hpow_n := Real.rpow_le_rpow (Real.rpow_nonneg (hψ_nn t ht_mem) _) hbm_lin hn_pos.le
        rwa [← Real.rpow_mul (hψ_nn t ht_mem), one_div_mul_cancel hn_pos.ne', Real.rpow_one,
          ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hn_pos.ne',
          Real.rpow_one] at hpow_n
      · intro t ⟨htt₀, htM⟩
        by_contra hnot; push Not at hnot
        have htS : t ∈ S := ⟨⟨ht₀0.trans_lt htt₀, htM⟩, hnot⟩
        exact absurd (le_csSup hS_bdd htS) (not_le.mpr htt₀)
    · rw [Set.not_nonempty_iff_eq_empty] at hSne
      refine integral_q_le_of_crossing_dom hp hpq hM hmM le_rfl hM.le
        (fun t _ ↦ hφ_le_φd t) hint_φdp hint_ψp hint_φq hint_ψq h_eq_p
        (fun _ ⟨h0, h1⟩ ↦ absurd (h0.trans h1) (lt_irrefl 0)) ?_ hψ_nn
      intro t ht
      by_contra hnot; push Not at hnot
      have htS : t ∈ S := ⟨ht, hnot⟩
      rw [hSne] at htS; exact htS
  have h_rhs_q_eq : ∫ t in Ioc (0 : ℝ) m, q * t ^ (q - 1) * ψ t =
      GK * m ^ q / realBinom n q := by
    have hpull : ∫ t in Ioc (0 : ℝ) m, q * t ^ (q - 1) * ψ t =
        GK * ∫ t in Ioc (0 : ℝ) m, q * t ^ (q - 1) * (1 - t / m) ^ n := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
    have hbin_pos : 0 < realBinom n q := realBinom_pos n (by linarith)
    have hcone_qm : ∫ t in Ioc (0 : ℝ) m, q * t ^ (q - 1) * (1 - t / m) ^ n =
        m ^ q / realBinom n q :=
      (eq_div_iff hbin_pos.ne').mpr
        (by rw [mul_comm]; exact integral_Ioc_rpow_mul_cone_eq n hq hm_pos)
    rw [hpull, hcone_qm, mul_div_assoc]
  rw [h_lhs_cake]
  have hbin_q_pos : 0 < realBinom n q := realBinom_pos n (by linarith)
  have h_lhs_le_mq :
      realBinom n q * GK⁻¹ * ∫ t in Ioc (0 : ℝ) M, q * t ^ (q - 1) * φ t ≤ m ^ q := by
    calc realBinom n q * GK⁻¹ * ∫ t in Ioc (0 : ℝ) M, q * t ^ (q - 1) * φ t
        ≤ realBinom n q * GK⁻¹ * ∫ t in Ioc (0 : ℝ) m, q * t ^ (q - 1) * ψ t :=
          mul_le_mul_of_nonneg_left h_int_q_le (by positivity)
      _ = realBinom n q * GK⁻¹ * (GK * m ^ q / realBinom n q) := by rw [h_rhs_q_eq]
      _ = m ^ q := by field_simp [hbin_q_pos.ne', hGK_pos.ne']
  have h_lhs_nn : 0 ≤ realBinom n q * GK⁻¹ * ∫ t in Ioc (0 : ℝ) M, q * t ^ (q - 1) * φ t := by
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_)
    exact mul_nonneg (mul_nonneg hq.le (Real.rpow_nonneg ht.1.le _)) (Nat.cast_nonneg _)
  have hpow_qinv := Real.rpow_le_rpow h_lhs_nn h_lhs_le_mq (inv_nonneg.mpr hq.le)
  rwa [← Real.rpow_mul hm_pos.le, mul_inv_cancel₀ hq.ne', Real.rpow_one] at hpow_qinv

/-- Finite-sum form of the **discrete Berwald inequality** (`Convex.discrete_berwald`), written
directly over the finite lattice intersections `K ∩ ℤ^n` and `(K + C_n) ∩ ℤ^n`. -/
theorem discrete_berwald_sum {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKc : Convex ℝ K) (hKb : Bornology.IsBounded K)
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_nn : ∀ x ∈ K, 0 ≤ f x)
    (hf_conc : ConcaveOn ℝ K f) (hf_max : ∀ x ∈ K, f x ≤ f 0)
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    let hfinK := finite_preimage_intVecToEuclidean_of_isBounded hKb
    let hfinKC := finite_preimage_intVecToEuclidean_of_isBounded
      (hKb.add (isBounded_openSymmUnitCube n))
    (realBinom n q * (latticePointCount n K : ℝ)⁻¹ *
      ∑ z ∈ hfinK.toFinset, f (intVecToEuclidean n z) ^ q) ^ q⁻¹ ≤
      (realBinom n p * (latticePointCount n K : ℝ)⁻¹ *
        ∑ z ∈ hfinKC.toFinset, diamondEnvelope K f (intVecToEuclidean n z) ^ p) ^ p⁻¹ := by
  intro hfinK hfinKC
  rw [← setIntegral_latticeMeasure_eq_sum hfinK (fun x ↦ f x ^ q),
    ← setIntegral_latticeMeasure_eq_sum hfinKC (fun x ↦ diamondEnvelope K f x ^ p)]
  exact discrete_berwald hKc hKb h0K hf_nn hf_conc hf_max hp hpq

/-- **One-dimensional tent-function witness for discrete Berwald** (`K = [-1, 1]`,
`f x = 1 - |x 0|`, `p = 1`, `q = 2`): `G_1(K) = 3`, the `q = 2` moment equals `1`, the naive `p = 1`
moment without `diamondEnvelope` equals `2 / 3 < 1` (showing that `f^◇` on `K + C_1` is strictly
necessary), and the `diamondEnvelope` RHS equals `2 ≥ 1`. -/
theorem discrete_berwald_tent_witness :
    let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | |x 0| ≤ 1}
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - |x 0|
    latticePointCount 1 K = 3 ∧
      (realBinom 1 2 * (latticePointCount 1 K : ℝ)⁻¹ *
        ∫ x in K, f x ^ (2 : ℝ) ∂(latticeMeasure 1)) ^ (2 : ℝ)⁻¹ = 1 ∧
      (realBinom 1 1 * (latticePointCount 1 K : ℝ)⁻¹ *
        ∫ x in K, f x ^ (1 : ℝ) ∂(latticeMeasure 1)) ^ (1 : ℝ)⁻¹ = 2 / 3 ∧
      (realBinom 1 1 * (latticePointCount 1 K : ℝ)⁻¹ *
        ∫ x in K + openSymmUnitCube 1,
          diamondEnvelope K f x ^ (1 : ℝ) ∂(latticeMeasure 1)) ^ (1 : ℝ)⁻¹ = 2 := by
  intro K f
  let zN : Fin 1 → ℤ := fun _ ↦ -1
  let z0 : Fin 1 → ℤ := fun _ ↦ 0
  let zP : Fin 1 → ℤ := fun _ ↦ 1
  have hK_eq : K = symmUnitCube 1 := by
    ext x; simp only [K, mem_ofPred_eq, mem_symmUnitCube_iff]
    exact ⟨fun h i ↦ by fin_cases i; exact h, fun h ↦ h 0⟩
  have hKb : Bornology.IsBounded K := hK_eq ▸ (isConvexBody_symmUnitCube 1).isBounded
  have hKCb : Bornology.IsBounded (K + openSymmUnitCube 1) :=
    hKb.add (isBounded_openSymmUnitCube 1)
  have hpreK : intVecToEuclidean 1 ⁻¹' K = {zN, z0, zP} := by
    ext z; simp only [mem_preimage, mem_ofPred_eq, intVecToEuclidean_apply, mem_insert_iff,
      mem_singleton_iff, K]
    constructor
    · intro h
      have h1 : -1 ≤ z 0 ∧ z 0 ≤ 1 := abs_le.mp <| by
        exact_mod_cast (by simpa [Int.cast_abs] using h : ((|z 0| : ℤ) : ℝ) ≤ (1 : ℤ))
      have hval : z 0 = -1 ∨ z 0 = 0 ∨ z 0 = 1 := by omega
      rcases hval with h' | h' | h' <;>
        [left; right; right] <;> [skip; left; right] <;>
        funext i <;> fin_cases i <;> exact h'
    · rintro (rfl | rfl | rfl) <;> norm_num [zN, z0, zP]
  have hpreKC : intVecToEuclidean 1 ⁻¹' (K + openSymmUnitCube 1) = {zN, z0, zP} := by
    ext z; simp only [mem_preimage, Set.mem_add, K, mem_ofPred_eq, mem_openSymmUnitCube_iff,
      mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, u, hu, hzu⟩
      have h0 : x 0 + u 0 = (z 0 : ℝ) := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hzu
      have hlt : |(z 0 : ℝ)| < 2 := by
        rw [← h0]; exact (abs_add_le _ _).trans_lt (by linarith [hx, hu 0])
      have h2 : -2 < z 0 ∧ z 0 < 2 := abs_lt.mp <| by
        exact_mod_cast (by simpa [Int.cast_abs] using hlt : ((|z 0| : ℤ) : ℝ) < (2 : ℤ))
      have hval : z 0 = -1 ∨ z 0 = 0 ∨ z 0 = 1 := by omega
      rcases hval with h' | h' | h' <;>
        [left; right; right] <;> [skip; left; right] <;>
        funext i <;> fin_cases i <;> exact h'
    · intro hz
      have hzK : intVecToEuclidean 1 z ∈ K := by
        rw [← mem_preimage, hpreK]; exact hz
      exact ⟨intVecToEuclidean 1 z, hzK, 0, zero_mem_openSymmUnitCube 1, add_zero _⟩
  have hfinK := finite_preimage_intVecToEuclidean_of_isBounded hKb
  have hfinKC := finite_preimage_intVecToEuclidean_of_isBounded hKCb
  have htoK : hfinK.toFinset = {zN, z0, zP} := by
    ext z; simp [hpreK]
  have htoKC : hfinKC.toFinset = {zN, z0, zP} := by
    ext z; simp [hpreKC]
  have hzN0 : zN ∉ ({z0, zP} : Finset (Fin 1 → ℤ)) := by decide
  have hz0P : z0 ∉ ({zP} : Finset (Fin 1 → ℤ)) := by decide
  have hGK : latticePointCount 1 K = 3 := by
    rw [latticePointCount_def, hpreK, Set.ncard_insert_of_notMem (by decide),
      Set.ncard_pair (by decide)]
  have hf_bdd : BddAbove (f '' K) := ⟨1, fun _ ⟨_, _, hfx⟩ ↦ hfx ▸ sub_le_self 1 (abs_nonneg _)⟩
  have hdiam_le1 : ∀ x, diamondEnvelope K f x ≤ 1 := fun x ↦ by
    refine csSup_le ⟨K.indicator f x, 0, zero_mem_openSymmUnitCube 1, by simp⟩ ?_
    rintro _ ⟨u, _, rfl⟩; dsimp only
    by_cases hxu : x + u ∈ K
    · rw [Set.indicator_of_mem hxu]; exact sub_le_self 1 (abs_nonneg _)
    · rw [Set.indicator_of_notMem hxu]; exact zero_le_one
  have hdiam_ge1 : ∀ {z : Fin 1 → ℤ}, (z = zN ∨ z = z0 ∨ z = zP) →
      1 ≤ diamondEnvelope K f (intVecToEuclidean 1 z) := fun {z} hz ↦ by
    by_contra hlt; push Not at hlt
    set r : ℝ := diamondEnvelope K f (intVecToEuclidean 1 z)
    set ε : ℝ := min (1 / 2) ((1 - r) / 2)
    have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
    have hε12 : ε ≤ 1 / 2 := min_le_left _ _
    have hεr : ε < 1 - r := (min_le_right _ _).trans_lt (by linarith)
    have hlt_sup : ∀ u ∈ openSymmUnitCube 1,
        K.indicator f (intVecToEuclidean 1 z + u) ≤ r := fun u hu ↦
      le_csSup (bddAbove_diamondEnvelope_image K f hf_bdd _) ⟨u, hu, rfl⟩
    rcases hz with rfl | rfl | rfl
    · let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1 - ε)
      have hu : u ∈ openSymmUnitCube 1 := fun i ↦ by
        fin_cases i; change |1 - ε| < 1; rw [abs_of_nonneg (by linarith)]; linarith
      have hxu : intVecToEuclidean 1 zN + u ∈ K := by
        change |((zN 0 : ℝ) + (1 - ε))| ≤ 1
        simp only [zN, Int.cast_neg, Int.cast_one]
        rw [show (-1 : ℝ) + (1 - ε) = -ε by ring, abs_neg, abs_of_pos hε0]; linarith
      have hle := hlt_sup u hu
      rw [Set.indicator_of_mem hxu] at hle
      have hval : f (intVecToEuclidean 1 zN + u) = 1 - ε := by
        change 1 - |((zN 0 : ℝ) + (1 - ε))| = 1 - ε
        simp only [zN, Int.cast_neg, Int.cast_one]
        rw [show (-1 : ℝ) + (1 - ε) = -ε by ring, abs_neg, abs_of_pos hε0]
      linarith
    · have hle := hlt_sup 0 (zero_mem_openSymmUnitCube 1)
      have h0K : intVecToEuclidean 1 z0 + 0 ∈ K := by norm_num [K, z0]
      rw [Set.indicator_of_mem h0K] at hle
      have hval : f (intVecToEuclidean 1 z0 + 0) = 1 := by norm_num [f, z0]
      linarith
    · let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ -(1 - ε))
      have hu : u ∈ openSymmUnitCube 1 := fun i ↦ by
        fin_cases i; change |-(1 - ε)| < 1; rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
      have hxu : intVecToEuclidean 1 zP + u ∈ K := by
        change |((zP 0 : ℝ) + -(1 - ε))| ≤ 1
        simp only [zP, Int.cast_one]
        rw [show (1 : ℝ) + -(1 - ε) = ε by ring, abs_of_pos hε0]; linarith
      have hle := hlt_sup u hu
      rw [Set.indicator_of_mem hxu] at hle
      have hval : f (intVecToEuclidean 1 zP + u) = 1 - ε := by
        change 1 - |((zP 0 : ℝ) + -(1 - ε))| = 1 - ε
        simp only [zP, Int.cast_one]
        rw [show (1 : ℝ) + -(1 - ε) = ε by ring, abs_of_pos hε0]
      linarith
  have hdiam_N : diamondEnvelope K f (intVecToEuclidean 1 zN) = 1 :=
    le_antisymm (hdiam_le1 _) (hdiam_ge1 (Or.inl rfl))
  have hdiam_0 : diamondEnvelope K f (intVecToEuclidean 1 z0) = 1 :=
    le_antisymm (hdiam_le1 _) (hdiam_ge1 (Or.inr (Or.inl rfl)))
  have hdiam_P : diamondEnvelope K f (intVecToEuclidean 1 zP) = 1 :=
    le_antisymm (hdiam_le1 _) (hdiam_ge1 (Or.inr (Or.inr rfl)))
  have hfN : f (intVecToEuclidean 1 zN) = 0 := by norm_num [f, zN]
  have hf0 : f (intVecToEuclidean 1 z0) = 1 := by norm_num [f, z0]
  have hfP : f (intVecToEuclidean 1 zP) = 0 := by norm_num [f, zP]
  have h_sum_q : ∫ x in K, f x ^ (2 : ℝ) ∂(latticeMeasure 1) = 1 := by
    rw [setIntegral_latticeMeasure_eq_sum hfinK, htoK, Finset.sum_insert hzN0,
      Finset.sum_insert hz0P, Finset.sum_singleton, hfN, hf0, hfP]
    norm_num
  have h_sum_p_naive : ∫ x in K, f x ^ (1 : ℝ) ∂(latticeMeasure 1) = 1 := by
    rw [setIntegral_latticeMeasure_eq_sum hfinK, htoK, Finset.sum_insert hzN0,
      Finset.sum_insert hz0P, Finset.sum_singleton, hfN, hf0, hfP]
    norm_num
  have h_sum_p_diam : ∫ x in K + openSymmUnitCube 1,
      diamondEnvelope K f x ^ (1 : ℝ) ∂(latticeMeasure 1) = 3 := by
    rw [setIntegral_latticeMeasure_eq_sum hfinKC, htoKC, Finset.sum_insert hzN0,
      Finset.sum_insert hz0P, Finset.sum_singleton, hdiam_N, hdiam_0, hdiam_P]
    norm_num
  have hbin2 : realBinom 1 (2 : ℝ) = 3 := by
    simpa [show ((2 : ℕ) : ℝ) = 2 by norm_num] using realBinom_natCast 1 2
  refine ⟨hGK, ?_, ?_, ?_⟩
  · rw [hGK, h_sum_q, hbin2]; norm_num
  · rw [hGK, h_sum_p_naive, realBinom_one]; norm_num
  · rw [hGK, h_sum_p_diam, realBinom_one]; norm_num

end DiamondEnvelope

end Convex
