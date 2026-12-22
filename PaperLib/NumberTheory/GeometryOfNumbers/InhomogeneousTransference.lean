module

public import PaperLib.MeasureTheory.Group.TorusSumset

import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Cassels's Inhomogeneous Transference Theorem for Linear Forms

This module formalizes Cassels's inhomogeneous transference theorem for systems of real linear
forms (Cassels, *An Introduction to Diophantine Approximation*, 1957, Chapter V, Theorem V):
given a nonsingular `ι × ι` real matrix `M` that is homogeneously admissible for the unit
sup-norm cube—meaning every nonzero integer vector `u : ι → ℤ` satisfies
`1 ≤ |(M *ᵥ u) i|` for some coordinate `i`—we first prove the homogeneous determinant lower
bound `1 ≤ |M.det|` and then show that every real target vector `b : ι → ℝ` admits an integer
vector `u : ι → ℤ` such that
`|(M *ᵥ u) i - b i| < ((⌊|M.det|⌋₊ : ℝ) + 1) / 2 ≤ (|M.det| + 1) / 2` for every `i : ι`.

The proof embeds the open parallelepiped `S = {x | ∀ i, |(M *ᵥ x) i| < 1 / 2}` injectively into
the unit torus `Fin d → UnitAddCircle` (after reindexing `ι ≃ Fin d`), identifies its torus
volume `volume (π '' S) = volume S = ENNReal.ofReal |M.det|⁻¹` via `UnitAddTorus.lintegral_preimage`
and integer-lattice periodicity, applies the iterated Macbeath–Kemperman torus sumset inequality
`MeasureTheory.measure_real_iterAddSet_ge_min_of_isOpen_torus` with `k = ⌊|M.det|⌋₊`, and finds
an intersection between `A` and a target translate of `iterAddSet k A`.

## Main declarations

- `Matrix.one_le_abs_det_of_forall_int_ne_zero`: homogeneous cube-admissibility for a nonsingular
  matrix on a finite index type implies `1 ≤ |M.det|`.
- `Matrix.exists_int_abs_mulVec_sub_lt_floor_det`: sharp floor form of Cassels's inhomogeneous
  transference theorem, giving `|(M *ᵥ u) i - b i| < ((⌊|M.det|⌋₊ : ℝ) + 1) / 2`.
- `Matrix.exists_int_abs_mulVec_sub_lt`: Cassels (1957), Chapter V, Theorem V, giving
  `|(M *ᵥ u) i - b i| < (|M.det| + 1) / 2`.
- `Matrix.exists_int_abs_mulVec_sub_lt_diag_witness`: diagonal `2 × 2` witness
  `Matrix.diagonal ![1, 3]` demonstrating linear dependence on `|M.det|` at `b = ![0, 3 / 2]`.
- `Matrix.not_exists_int_abs_mulVec_sub_lt_without_hom_hyp`: `Matrix.diagonal ![1 / 4, 4]` shows
  the homogeneous admissibility hypothesis cannot be omitted.
- `Matrix.not_exists_int_abs_mulVec_sub_lt_singular_witness`: `Matrix.diagonal ![1, 0]` shows
  the nonsingularity hypothesis `M.det ≠ 0` cannot be omitted.

## References

* Mumtaz Hussain, Benjamin Ward, *Weighted twisted inhomogeneous Diophantine approximation*,
  arXiv:2307.13210 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace Matrix

/-! ### 1. Torus projection, fundamental cube, and iterated box bounds -/

section Helpers

private lemma intCastVec_injective {ι : Type*} :
    Function.Injective (fun (z : ι → ℤ) i ↦ (z i : ℝ)) :=
  fun _ _ h ↦ funext fun i ↦ Int.cast_injective (congrFun h i)

private lemma mem_iterAddSet_unitCube_lt {d : ℕ} :
    ∀ {k : ℕ}, 1 ≤ k →
      ∀ x ∈ MeasureTheory.iterAddSet k (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)),
        ∀ i : Fin d, |x i| < (k : ℝ) / 2
  | 0, hk, _, _, _ => (Nat.not_succ_le_zero 0 hk).elim
  | 1, _, x, hx, i => by
    rw [MeasureTheory.iterAddSet_one] at hx
    have hxi := hx i (Set.mem_univ i)
    rw [Set.mem_Ioo] at hxi
    exact abs_lt.mpr ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  | k + 2, _, x, hx, i => by
    rw [MeasureTheory.iterAddSet_succ] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp hx
    have hyi := mem_iterAddSet_unitCube_lt (Nat.le_add_left 1 k) y hy i
    have hzi : |z i| < 1 / 2 := by
      have hzm := hz i (Set.mem_univ i)
      rw [Set.mem_Ioo] at hzm
      exact abs_lt.mpr ⟨by linarith [hzm.1], by linarith [hzm.2]⟩
    calc |(y + z) i|
        = |y i + z i| := rfl
      _ ≤ |y i| + |z i| := abs_add_le _ _
      _ < ((k + 1 : ℕ) : ℝ) / 2 + 1 / 2 := add_lt_add hyi hzi
      _ = ((k + 2 : ℕ) : ℝ) / 2 := by
        push_cast
        ring

private lemma iterAddSet_image_addMonoidHom {α β : Type*} [AddMonoid α] [AddMonoid β]
    (f : α →+ β) (s : Set α) :
    ∀ k : ℕ, MeasureTheory.iterAddSet k (f '' s) = f '' MeasureTheory.iterAddSet k s
  | 0 => by
    simp [MeasureTheory.iterAddSet_zero]
  | k + 1 => by
    rw [MeasureTheory.iterAddSet_succ, iterAddSet_image_addMonoidHom f s k,
      MeasureTheory.iterAddSet_succ]
    ext y
    simp only [Set.mem_add, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, Set.add_mem_add ha hb, map_add f a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, (map_add f a b).symm⟩

private lemma isOpenMap_torusProj (d : ℕ) :
    IsOpenMap (fun (x : Fin d → ℝ) (i : Fin d) ↦ (x i : UnitAddCircle)) := by
  have h1 : IsOpenMap ((↑) : ℝ → UnitAddCircle) :=
    QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap
  have hpi : IsOpenMap (Pi.map fun _ : Fin d ↦ ((↑) : ℝ → UnitAddCircle)) :=
    IsOpenMap.piMap (fun _ ↦ h1) (Filter.Eventually.of_forall fun _ ↦ Quotient.mk_surjective)
  exact hpi

private lemma torusProj_eq_iff {d : ℕ} (x y : Fin d → ℝ) :
    (fun i ↦ (x i : UnitAddCircle)) = (fun i ↦ (y i : UnitAddCircle)) ↔
      ∃ k : Fin d → ℤ, x - y = fun i ↦ (k i : ℝ) := by
  constructor
  · intro h
    have hcoord : ∀ i : Fin d, ∃ k : ℤ, x i - y i = (k : ℝ) := by
      intro i
      have hi : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_sub, sub_eq_zero]
        exact congrFun h i
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hi
      exact ⟨k, by simpa using hk.symm⟩
    exact ⟨fun i ↦ Classical.choose (hcoord i), funext fun i ↦ Classical.choose_spec (hcoord i)⟩
  · rintro ⟨k, hk⟩
    ext i
    have hxi : x i = y i + (k i : ℝ) := by
      have hi : x i - y i = (k i : ℝ) := congrFun hk i
      linarith
    rw [hxi, AddCircle.coe_add]
    have hk0 : ((k i : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k i, by simp⟩
    rw [hk0, add_zero]

private lemma volume_torusProj_image_eq {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS_open : IsOpen S)
    (hS_inj : Set.InjOn (fun (x : Fin d → ℝ) (i : Fin d) ↦ (x i : UnitAddCircle)) S) :
    volume ((fun (x : Fin d → ℝ) (i : Fin d) ↦ (x i : UnitAddCircle)) '' S) = volume S := by
  let π : (Fin d → ℝ) → (Fin d → UnitAddCircle) := fun x i ↦ (x i : UnitAddCircle)
  let A : Set (Fin d → UnitAddCircle) := π '' S
  have hA_open : IsOpen A := (isOpenMap_torusProj d) S hS_open
  have hvolU : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hvol_pi :
      (volume : Measure (Fin d → UnitAddCircle)) =
        Measure.pi (fun _ : Fin d ↦ AddCircle.haarAddCircle) := by
    change Measure.pi (fun _ : Fin d ↦ (volume : Measure UnitAddCircle)) = _
    simp only [hvolU]
  have hvolA :
      volume A =
        ∫⁻ x : Fin d → ℝ in {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Set.Ioc (0 : ℝ) (0 + 1)},
          A.indicator (1 : (Fin d → UnitAddCircle) → ℝ≥0∞) (π x) := by
    rw [← lintegral_indicator_one hA_open.measurableSet, hvol_pi]
    exact UnitAddTorus.lintegral_preimage
      (A.indicator (1 : (Fin d → UnitAddCircle) → ℝ≥0∞)) (fun _ ↦ 0)
  have hsum_ind : ∀ x : Fin d → ℝ,
      A.indicator (1 : (Fin d → UnitAddCircle) → ℝ≥0∞) (π x) =
        ∑' k : Fin d → ℤ,
          S.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) (x + fun i ↦ (k i : ℝ)) := by
    intro x
    by_cases hxA : π x ∈ A
    · rw [Set.indicator_of_mem hxA, Pi.one_apply]
      obtain ⟨s, hsS, hsx⟩ := hxA
      obtain ⟨k₀, hk₀⟩ := (torusProj_eq_iff s x).mp hsx
      have hs_eq : x + (fun i ↦ (k₀ i : ℝ)) = s := by
        ext i
        have hi : s i - x i = (k₀ i : ℝ) := congrFun hk₀ i
        change x i + (k₀ i : ℝ) = s i
        linarith
      have huniq : ∀ k : Fin d → ℤ,
          S.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) (x + fun i ↦ (k i : ℝ)) =
            if k = k₀ then 1 else 0 := by
        intro k
        split_ifs with hk
        · subst hk
          rw [hs_eq, Set.indicator_of_mem hsS, Pi.one_apply]
        · apply Set.indicator_of_notMem
          intro hkS
          have hπ_eq : π (x + fun i ↦ (k i : ℝ)) = π s := by
            rw [hsx]
            change (fun i ↦ ((x + fun j ↦ (k j : ℝ)) i : UnitAddCircle)) =
              (fun i ↦ (x i : UnitAddCircle))
            exact (torusProj_eq_iff (x + fun i ↦ (k i : ℝ)) x).mpr ⟨k, by ext i; simp⟩
          have heq_vec := hS_inj hkS hsS hπ_eq
          rw [← hs_eq] at heq_vec
          apply hk
          exact intCastVec_injective (add_left_cancel heq_vec)
      simp_rw [huniq]
      rw [tsum_ite_eq]
    · rw [Set.indicator_of_notMem hxA]
      symm
      refine tsum_eq_zero_iff.mpr fun k ↦ ?_
      apply Set.indicator_of_notMem
      intro hkS
      apply hxA
      refine ⟨x + fun i ↦ (k i : ℝ), hkS, ?_⟩
      change (fun i ↦ ((x + fun j ↦ (k j : ℝ)) i : UnitAddCircle)) =
        (fun i ↦ (x i : UnitAddCircle))
      exact (torusProj_eq_iff (x + fun i ↦ (k i : ℝ)) x).mpr ⟨k, by ext i; simp⟩
  let F : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Set.Ioc (0 : ℝ) (0 + 1)}
  let c : (Fin d → ℤ) → (Fin d → ℝ) := fun k i ↦ (k i : ℝ)
  have hF_meas : MeasurableSet F := by
    have hF_eq : F = Set.univ.pi fun _ : Fin d ↦ Set.Ioc (0 : ℝ) (0 + 1) := by
      ext x
      simp [F]
    rw [hF_eq]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hshifts_meas : ∀ k : Fin d → ℤ, MeasurableSet ((fun x ↦ x + c k) '' F) := by
    intro k
    have himg : (fun x : Fin d → ℝ ↦ x + c k) '' F = (fun x ↦ x - c k) ⁻¹' F := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
      · intro hy
        exact ⟨y - c k, hy, sub_add_cancel y (c k)⟩
    rw [himg]
    exact hF_meas.preimage (measurable_id.sub measurable_const)
  have hshifts_disj :
      Pairwise (Function.onFun Disjoint fun k : Fin d → ℤ ↦ (fun x ↦ x + c k) '' F) := by
    intro k₁ k₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hx_eq⟩
    apply hne
    ext i
    have hi1 : x₁ i ∈ Set.Ioc (0 : ℝ) (0 + 1) := hx₁ i
    have hi2 : x₂ i ∈ Set.Ioc (0 : ℝ) (0 + 1) := hx₂ i
    have hsum : x₂ i + (k₂ i : ℝ) = x₁ i + (k₁ i : ℝ) := congrFun hx_eq i
    have h12 : x₂ i + (k₂ i - k₁ i : ℤ) • (1 : ℝ) = x₁ i := by
      simp only [zsmul_eq_mul, mul_one, Int.cast_sub]
      linarith
    have hmem1 : x₂ i + (k₂ i - k₁ i : ℤ) • (1 : ℝ) ∈ Set.Ioc (0 : ℝ) (0 + 1) := by
      rw [h12]
      simpa using hi1
    have hmem2 : x₂ i + (0 : ℤ) • (1 : ℝ) ∈ Set.Ioc (0 : ℝ) (0 + 1) := by
      simpa using hi2
    have hu := (existsUnique_add_zsmul_mem_Ioc zero_lt_one (x₂ i) 0).unique hmem1 hmem2
    omega
  have hshifts_union : ⋃ k : Fin d → ℤ, (fun x ↦ x + c k) '' F = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    have hcoord : ∀ i : Fin d, ∃ m : ℤ, y i + m • (1 : ℝ) ∈ Set.Ioc (0 : ℝ) (0 + 1) :=
      fun i ↦ (existsUnique_add_zsmul_mem_Ioc zero_lt_one (y i) 0).exists
    let m : Fin d → ℤ := fun i ↦ Classical.choose (hcoord i)
    refine ⟨-m, fun i ↦ y i + (m i) • (1 : ℝ), fun i ↦ Classical.choose_spec (hcoord i), ?_⟩
    ext i
    simp [c, m, zsmul_eq_mul]
  have hind_meas : ∀ k : Fin d → ℤ,
      Measurable (fun x : Fin d → ℝ ↦ S.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) (x + c k)) := by
    intro k
    exact ((measurable_indicator_const_iff 1).mpr hS_open.measurableSet).comp
      (measurable_id.add measurable_const)
  rw [hvolA]
  calc ∫⁻ x in F, A.indicator (1 : (Fin d → UnitAddCircle) → ℝ≥0∞) (π x)
      = ∫⁻ x in F, ∑' k : Fin d → ℤ, S.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) (x + c k) :=
        setLIntegral_congr_fun hF_meas fun x _ ↦ hsum_ind x
    _ = ∑' k : Fin d → ℤ, ∫⁻ x in F, S.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) (x + c k) :=
        lintegral_tsum fun k ↦ (hind_meas k).aemeasurable
    _ = ∑' k : Fin d → ℤ, ∫⁻ y in (fun x ↦ x + c k) '' F,
          S.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) y := by
        refine tsum_congr fun k ↦ ?_
        have hmp := measurePreserving_add_right (volume : Measure (Fin d → ℝ)) (c k)
        exact hmp.setLIntegral_comp_emb
          (measurableEmbedding_addRight (c k)) (S.indicator (1 : (Fin d → ℝ) → ℝ≥0∞)) F
    _ = ∫⁻ y in ⋃ k : Fin d → ℤ, (fun x ↦ x + c k) '' F,
          S.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) y :=
        (lintegral_iUnion hshifts_meas hshifts_disj _).symm
    _ = ∫⁻ y : Fin d → ℝ, S.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) y := by
        rw [hshifts_union, Measure.restrict_univ]
    _ = volume S := lintegral_indicator_one hS_open.measurableSet

private lemma injOn_torusProj_of_forall_int_ne_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (hhom : ∀ u : Fin d → ℤ, u ≠ 0 → ∃ i : Fin d, 1 ≤ |(M *ᵥ (fun j ↦ (u j : ℝ))) i|) :
    Set.InjOn (fun (x : Fin d → ℝ) (i : Fin d) ↦ (x i : UnitAddCircle))
      (M.mulVecLin ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2))) := by
  intro x hx y hy hxy
  obtain ⟨u, hu⟩ := (torusProj_eq_iff x y).mp hxy
  by_cases hu0 : u = 0
  · subst hu0
    have hzero : x - y = 0 := by
      ext i
      simpa using congrFun hu i
    exact sub_eq_zero.mp hzero
  · obtain ⟨i, hi⟩ := hhom u hu0
    have hTxy : (M *ᵥ (fun j ↦ (u j : ℝ))) i = (M *ᵥ x) i - (M *ᵥ y) i := by
      have hu_vec : (fun j ↦ (u j : ℝ)) = x - y := hu.symm
      rw [hu_vec, mulVec_sub, Pi.sub_apply]
    have hxi : |(M *ᵥ x) i| < 1 / 2 := by
      have hxm := hx i (Set.mem_univ i)
      rw [Set.mem_Ioo, Matrix.mulVecLin_apply] at hxm
      exact abs_lt.mpr ⟨by linarith [hxm.1], by linarith [hxm.2]⟩
    have hyi : |(M *ᵥ y) i| < 1 / 2 := by
      have hym := hy i (Set.mem_univ i)
      rw [Set.mem_Ioo, Matrix.mulVecLin_apply] at hym
      exact abs_lt.mpr ⟨by linarith [hym.1], by linarith [hym.2]⟩
    have hlt : |(M *ᵥ (fun j ↦ (u j : ℝ))) i| < 1 := by
      calc |(M *ᵥ (fun j ↦ (u j : ℝ))) i|
          = |(M *ᵥ x) i - (M *ᵥ y) i| := by rw [hTxy]
        _ ≤ |(M *ᵥ x) i| + |(M *ᵥ y) i| := abs_sub _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add hxi hyi
        _ = 1 := by norm_num
    exact absurd (hi.trans_lt hlt) (lt_irrefl _)

private lemma volume_preimage_unitCube {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (hdet : M.det ≠ 0) :
    volume (M.mulVecLin ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2))) =
        ENNReal.ofReal |M.det|⁻¹ := by
  let Q : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)
  have hQ_vol : volume Q = 1 := by
    dsimp [Q]
    rw [volume_pi_pi, Real.volume_Ioo]
    norm_num
  have hdet_lin : LinearMap.det M.mulVecLin ≠ 0 := by
    rw [Matrix.det_mulVecLin]
    exact hdet
  rw [Measure.addHaar_preimage_linearMap (volume : Measure (Fin d → ℝ)) hdet_lin Q, hQ_vol,
    mul_one, Matrix.det_mulVecLin, abs_inv]

private lemma submatrix_mulVec_comp {ι : Type*} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) (M : Matrix ι ι ℝ) (v : Fin (Fintype.card ι) → ℝ) :
    (M.submatrix e.symm e.symm) *ᵥ v = (M *ᵥ (v ∘ e)) ∘ e.symm := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  simpa using e.symm.sum_comp (fun k ↦ M (e.symm i) k * v (e k))

private lemma forall_int_ne_zero_submatrix {ι : Type*} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) {M : Matrix ι ι ℝ}
    (hhom : ∀ u : ι → ℤ, u ≠ 0 → ∃ i : ι, 1 ≤ |(M *ᵥ (fun j ↦ (u j : ℝ))) i|) :
    ∀ u : Fin (Fintype.card ι) → ℤ, u ≠ 0 →
      ∃ i : Fin (Fintype.card ι), 1 ≤ |((M.submatrix e.symm e.symm) *ᵥ (fun j ↦ (u j : ℝ))) i| := by
  intro u hu
  have hu_ι : u ∘ e ≠ 0 := by
    intro h0
    apply hu
    ext j
    simpa using congrFun h0 (e.symm j)
  obtain ⟨k, hk⟩ := hhom (u ∘ e) hu_ι
  refine ⟨e k, ?_⟩
  have hmul :
      ((M.submatrix e.symm e.symm) *ᵥ (fun j ↦ (u j : ℝ))) (e k) =
        (M *ᵥ (fun j ↦ ((u ∘ e) j : ℝ))) k := by
    simpa [Function.comp_def] using
      congrFun (submatrix_mulVec_comp e M (fun j ↦ (u j : ℝ))) (e k)
  rwa [hmul]

private noncomputable def torusProjHom (d : ℕ) :
    (Fin d → ℝ) →+ (Fin d → UnitAddCircle) where
  toFun x i := (x i : UnitAddCircle)
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma torusImage_unitCube_props {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (hdet : M.det ≠ 0)
    (hhom : ∀ u : Fin d → ℤ, u ≠ 0 → ∃ i : Fin d, 1 ≤ |(M *ᵥ (fun j ↦ (u j : ℝ))) i|) :
    let Q : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)
    let S : Set (Fin d → ℝ) := M.mulVecLin ⁻¹' Q
    let A : Set (Fin d → UnitAddCircle) := torusProjHom d '' S
    IsOpen A ∧ A.Nonempty ∧ volume A = ENNReal.ofReal |M.det|⁻¹ := by
  intro Q S A
  have hQ_open : IsOpen Q := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hS_open : IsOpen S := hQ_open.preimage (LinearMap.continuous_of_finiteDimensional _)
  have hS_ne : S.Nonempty := by
    refine ⟨0, ?_⟩
    intro i _
    simp [Set.mem_Ioo]
    norm_num
  have hS_inj := injOn_torusProj_of_forall_int_ne_zero M hhom
  have hA_open : IsOpen A := (isOpenMap_torusProj d) S hS_open
  have hA_ne : A.Nonempty := hS_ne.image (torusProjHom d)
  have hvolA : volume A = ENNReal.ofReal |M.det|⁻¹ := by
    dsimp only [A, torusProjHom]
    change volume ((fun x i ↦ (x i : UnitAddCircle)) '' S) = ENNReal.ofReal |M.det|⁻¹
    rw [volume_torusProj_image_eq hS_open hS_inj, volume_preimage_unitCube M hdet]
  exact ⟨hA_open, hA_ne, hvolA⟩

end Helpers

/-! ### 2. Homogeneous determinant bound and Cassels's inhomogeneous transference theorem -/

section MainTheorems

/-- **Homogeneous admissibility determinant lower bound**: if `M : Matrix ι ι ℝ` is a nonsingular
square matrix on a finite index type `ι` such that every nonzero integer vector
`u : ι → ℤ` satisfies `1 ≤ |(M *ᵥ (fun j ↦ (u j : ℝ))) i|` for some `i : ι`, then
`1 ≤ |M.det|`. -/
theorem one_le_abs_det_of_forall_int_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hdet : M.det ≠ 0)
    (hhom : ∀ u : ι → ℤ, u ≠ 0 → ∃ i : ι, 1 ≤ |(M *ᵥ (fun j ↦ (u j : ℝ))) i|) :
    1 ≤ |M.det| := by
  let d : ℕ := Fintype.card ι
  let e : ι ≃ Fin d := Fintype.equivFin ι
  let M' : Matrix (Fin d) (Fin d) ℝ := M.submatrix e.symm e.symm
  have hdet_eq : M'.det = M.det := Matrix.det_submatrix_equiv_self e.symm M
  have hdet' : M'.det ≠ 0 := by rwa [hdet_eq]
  have hhom' := forall_int_ne_zero_submatrix e hhom
  obtain ⟨_, _, hvolA⟩ := torusImage_unitCube_props M' hdet' hhom'
  rw [hdet_eq] at hvolA
  have hprobU : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨UnitAddCircle.measure_univ⟩
  have hprob : IsProbabilityMeasure (volume : Measure (Fin d → UnitAddCircle)) := inferInstance
  have hA_le :
      volume (torusProjHom d ''
        (M'.mulVecLin ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)))) ≤
        1 :=
    (measure_mono (Set.subset_univ _)).trans measure_univ.le
  rw [hvolA, ← ENNReal.ofReal_one] at hA_le
  have hinv_le : |M.det|⁻¹ ≤ 1 := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hA_le
  have hpos : 0 < |M.det| := abs_pos.mpr hdet
  exact (inv_le_one_iff₀.mp hinv_le).resolve_left (by linarith)

/-- **Cassels's inhomogeneous transference theorem (floor form)**: let `M : Matrix ι ι ℝ` be a
nonsingular square matrix on a finite index type `ι` such that every nonzero integer vector
`u : ι → ℤ` satisfies `1 ≤ |(M *ᵥ (fun j ↦ (u j : ℝ))) i|` for some `i : ι`. Then for every
target vector `b : ι → ℝ`, there exists `u : ι → ℤ` such that
`|(M *ᵥ (fun j ↦ (u j : ℝ))) i - b i| < ((⌊|M.det|⌋₊ : ℝ) + 1) / 2` for all `i : ι`. -/
theorem exists_int_abs_mulVec_sub_lt_floor_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hdet : M.det ≠ 0)
    (hhom : ∀ u : ι → ℤ, u ≠ 0 → ∃ i : ι, 1 ≤ |(M *ᵥ (fun j ↦ (u j : ℝ))) i|)
    (b : ι → ℝ) :
    ∃ u : ι → ℤ, ∀ i : ι, |(M *ᵥ (fun j ↦ (u j : ℝ))) i - b i| < ((⌊|M.det|⌋₊ : ℝ) + 1) / 2 := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · exact ⟨0, fun i ↦ isEmptyElim i⟩
  have h1_det : 1 ≤ |M.det| := one_le_abs_det_of_forall_int_ne_zero M hdet hhom
  let k : ℕ := ⌊|M.det|⌋₊
  have hk_ge : 1 ≤ k := Nat.floor_pos.mpr h1_det
  let d : ℕ := Fintype.card ι
  let e : ι ≃ Fin d := Fintype.equivFin ι
  let M' : Matrix (Fin d) (Fin d) ℝ := M.submatrix e.symm e.symm
  have hdet_eq : M'.det = M.det := Matrix.det_submatrix_equiv_self e.symm M
  have hdet' : M'.det ≠ 0 := by rwa [hdet_eq]
  have hhom' := forall_int_ne_zero_submatrix e hhom
  let Q : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)
  let T_lin : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := M'.mulVecLin
  have hdet_lin : LinearMap.det T_lin ≠ 0 := by
    rw [Matrix.det_mulVecLin]
    exact hdet'
  let T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := T_lin.equivOfDetNeZero hdet_lin
  let S : Set (Fin d → ℝ) := T_lin ⁻¹' Q
  let π : (Fin d → ℝ) →+ (Fin d → UnitAddCircle) := torusProjHom d
  let A : Set (Fin d → UnitAddCircle) := π '' S
  obtain ⟨hA_open, hA_ne, hvolA_enn⟩ := torusImage_unitCube_props M' hdet' hhom'
  rw [hdet_eq] at hvolA_enn
  have hvolA_real : volume.real A = |M.det|⁻¹ := by
    rw [Measure.real, hvolA_enn, ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _))]
  have hsumset := MeasureTheory.measure_real_iterAddSet_ge_min_of_isOpen_torus hk_ge hA_open hA_ne
  have hk_mul_le : (k : ℝ) * volume.real A ≤ 1 := by
    rw [hvolA_real]
    have hk_le_det : (k : ℝ) ≤ |M.det| := Nat.floor_le (abs_nonneg M.det)
    have hpos : 0 < |M.det| := abs_pos.mpr hdet
    calc (k : ℝ) * |M.det|⁻¹
        ≤ |M.det| * |M.det|⁻¹ := mul_le_mul_of_nonneg_right hk_le_det (by positivity)
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  rw [min_eq_right hk_mul_le] at hsumset
  have hsum_gt_one : 1 < volume.real A + volume.real (MeasureTheory.iterAddSet k A) := by
    have hlt_det : |M.det| < (k : ℝ) + 1 := Nat.lt_floor_add_one |M.det|
    have hpos : 0 < |M.det| := abs_pos.mpr hdet
    have hadd_gt : 1 < (1 + (k : ℝ)) * |M.det|⁻¹ := by
      have h1 : |M.det| * |M.det|⁻¹ < ((k : ℝ) + 1) * |M.det|⁻¹ :=
        mul_lt_mul_of_pos_right hlt_det (inv_pos.mpr hpos)
      rw [mul_inv_cancel₀ hpos.ne', add_comm (k : ℝ) 1] at h1
      exact h1
    calc 1 < (1 + (k : ℝ)) * |M.det|⁻¹ := hadd_gt
      _ = volume.real A + (k : ℝ) * volume.real A := by
        rw [hvolA_real]
        ring
      _ ≤ volume.real A + volume.real (MeasureTheory.iterAddSet k A) := by
        gcongr
  let b' : Fin d → ℝ := b ∘ e.symm
  let y_b : Fin d → ℝ := T.symm b'
  let B : Set (Fin d → UnitAddCircle) := π y_b +ᵥ MeasureTheory.iterAddSet k A
  have hprobU : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨UnitAddCircle.measure_univ⟩
  have hprob : IsProbabilityMeasure (volume : Measure (Fin d → UnitAddCircle)) := inferInstance
  have hvolB_real : volume.real B = volume.real (MeasureTheory.iterAddSet k A) := by
    dsimp [B]
    rw [Measure.real, measure_vadd, ← Measure.real]
  have hB_open : IsOpen B := (isOpen_iterAddSet hk_ge hA_open).vadd (π y_b)
  have hAB_ne : (A ∩ B).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro h_empty
    have hdisj : Disjoint A B := Set.disjoint_iff_inter_eq_empty.mpr h_empty
    have hunion_enn : volume A + volume B = volume (A ∪ B) :=
      (measure_union hdisj hB_open.measurableSet).symm
    have hunion_le_enn : volume A + volume B ≤ 1 := by
      rw [hunion_enn]
      calc volume (A ∪ B)
          ≤ volume (Set.univ : Set (Fin d → UnitAddCircle)) := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have hunion_le_real : volume.real A + volume.real B ≤ 1 := by
      rw [Measure.real, Measure.real, ← ENNReal.toReal_add (measure_ne_top volume A)
        (measure_ne_top volume B)]
      calc (volume A + volume B).toReal
          ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hunion_le_enn
        _ = 1 := ENNReal.toReal_one
    linarith [hvolB_real]
  obtain ⟨z, hzA, hzB⟩ := hAB_ne
  obtain ⟨s₁, hs₁S, hs₁z⟩ := hzA
  obtain ⟨w, hw_iter, hwz⟩ := Set.mem_vadd_set.mp hzB
  have hw_img : w ∈ π '' MeasureTheory.iterAddSet k S := by
    rwa [← iterAddSet_image_addMonoidHom π S k]
  obtain ⟨s₂, hs₂S, hs₂w⟩ := hw_img
  have hπ_eq : π (y_b + s₂) = π s₁ := by
    have hadd : π y_b + w = z := hwz
    rw [map_add, hs₂w, hadd, hs₁z]
  obtain ⟨u', hu'⟩ := (torusProj_eq_iff (y_b + s₂) s₁).mp hπ_eq
  let u : ι → ℤ := u' ∘ e
  refine ⟨u, fun i ↦ ?_⟩
  have hTu_sub : (M *ᵥ (fun j ↦ (u j : ℝ))) i - b i = (T_lin s₂) (e i) - (T_lin s₁) (e i) := by
    have hmul : (M *ᵥ (fun j ↦ (u j : ℝ))) i = (M' *ᵥ (fun j ↦ (u' j : ℝ))) (e i) := by
      simpa [M', u, Function.comp_def] using
        (congrFun (submatrix_mulVec_comp e M (fun j ↦ (u' j : ℝ))) (e i)).symm
    have hu_vec : (fun j ↦ (u' j : ℝ)) = y_b + s₂ - s₁ := hu'.symm
    have hT_vec : T_lin (fun j ↦ (u' j : ℝ)) = b' + T_lin s₂ - T_lin s₁ := by
      rw [hu_vec, map_sub, map_add]
      have hTy : T_lin y_b = b' := T.apply_symm_apply b'
      rw [hTy]
    have hb_eq : b i = b' (e i) := by simp [b']
    rw [hmul, ← Matrix.mulVecLin_apply, hT_vec, hb_eq]
    simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  have hs₁_bd : |(T_lin s₁) (e i)| < 1 / 2 := by
    have hs₁m := hs₁S (e i) (Set.mem_univ (e i))
    rw [Set.mem_Ioo] at hs₁m
    exact abs_lt.mpr ⟨by linarith [hs₁m.1], by linarith [hs₁m.2]⟩
  have hs₂_iterQ : T_lin s₂ ∈ MeasureTheory.iterAddSet k Q := by
    have himg : T_lin '' S ⊆ Q := Set.image_preimage_subset T_lin Q
    have himg_k : T_lin '' MeasureTheory.iterAddSet k S ⊆ MeasureTheory.iterAddSet k Q := by
      change ⇑T_lin.toAddMonoidHom '' MeasureTheory.iterAddSet k S ⊆ MeasureTheory.iterAddSet k Q
      rw [← iterAddSet_image_addMonoidHom T_lin.toAddMonoidHom S k]
      exact MeasureTheory.iterAddSet_mono himg k
    exact himg_k ⟨s₂, hs₂S, rfl⟩
  have hs₂_bd : |(T_lin s₂) (e i)| < (k : ℝ) / 2 :=
    mem_iterAddSet_unitCube_lt hk_ge (T_lin s₂) hs₂_iterQ (e i)
  calc |(M *ᵥ (fun j ↦ (u j : ℝ))) i - b i|
      = |(T_lin s₂) (e i) - (T_lin s₁) (e i)| := by rw [hTu_sub]
    _ ≤ |(T_lin s₂) (e i)| + |(T_lin s₁) (e i)| := abs_sub _ _
    _ < (k : ℝ) / 2 + 1 / 2 := add_lt_add hs₂_bd hs₁_bd
    _ = ((⌊|M.det|⌋₊ : ℝ) + 1) / 2 := by
      dsimp [k]
      ring

/-- **Cassels's inhomogeneous transference theorem** (Cassels 1957, Chapter V, Theorem V):
let `M : Matrix ι ι ℝ` be a nonsingular square matrix on a finite index type `ι` such that every
nonzero integer vector `u : ι → ℤ` satisfies `1 ≤ |(M *ᵥ (fun j ↦ (u j : ℝ))) i|` for some
`i : ι`. Then for every target vector `b : ι → ℝ`, there exists `u : ι → ℤ` such that
`|(M *ᵥ (fun j ↦ (u j : ℝ))) i - b i| < (|M.det| + 1) / 2` for every `i : ι`. -/
theorem exists_int_abs_mulVec_sub_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hdet : M.det ≠ 0)
    (hhom : ∀ u : ι → ℤ, u ≠ 0 → ∃ i : ι, 1 ≤ |(M *ᵥ (fun j ↦ (u j : ℝ))) i|)
    (b : ι → ℝ) :
    ∃ u : ι → ℤ, ∀ i : ι, |(M *ᵥ (fun j ↦ (u j : ℝ))) i - b i| < (|M.det| + 1) / 2 := by
  obtain ⟨u, hu⟩ := exists_int_abs_mulVec_sub_lt_floor_det M hdet hhom b
  have hfloor : (⌊|M.det|⌋₊ : ℝ) ≤ |M.det| := Nat.floor_le (abs_nonneg M.det)
  exact ⟨u, fun i ↦ (hu i).trans_le (by linarith)⟩

end MainTheorems

/-! ### 3. Concrete optimality and hypothesis-sharpness witnesses -/

section Witnesses

private lemma int_sub_half_abs_ge_half (z : ℤ) : (1 / 2 : ℝ) ≤ |(z : ℝ) - 1 / 2| := by
  rcases le_or_gt z 0 with hz | hz
  · have hz' : (z : ℝ) ≤ 0 := Int.cast_nonpos.mpr hz
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hz1 : (1 : ℤ) ≤ z := hz
    have hz' : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Positive `2 × 2` diagonal witness `M = Matrix.diagonal ![1, 3]` (`|M.det| = 3`): `M`
satisfies homogeneous unit-cube admissibility, Cassels's theorem produces an integer vector within
`< 2` at every target `c`, and at `b = ![0, 3 / 2]` every integer vector `u` has supremum error
at least `3 / 2` (attained at `u = 0`), illustrating linear growth in `|M.det|`. -/
theorem exists_int_abs_mulVec_sub_lt_diag_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]
    let b : Fin 2 → ℝ := ![0, 3 / 2]
    M.det = 3 ∧ M.det ≠ 0 ∧
      (∀ u : Fin 2 → ℤ, u ≠ 0 → ∃ i : Fin 2, 1 ≤ |(M *ᵥ (fun j ↦ (u j : ℝ))) i|) ∧
      (∀ c : Fin 2 → ℝ, ∃ u : Fin 2 → ℤ, ∀ i : Fin 2,
        |(M *ᵥ (fun j ↦ (u j : ℝ))) i - c i| < 2) ∧
      (∀ u : Fin 2 → ℤ,
        3 / 2 ≤ max |(M *ᵥ (fun j ↦ (u j : ℝ))) 0 - b 0|
          |(M *ᵥ (fun j ↦ (u j : ℝ))) 1 - b 1|) ∧
      (∃ u : Fin 2 → ℤ,
        max |(M *ᵥ (fun j ↦ (u j : ℝ))) 0 - b 0|
          |(M *ᵥ (fun j ↦ (u j : ℝ))) 1 - b 1| = 3 / 2) := by
  intro M b
  have hdet : M.det = 3 := by
    dsimp [M]
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  have hdet0 : M.det ≠ 0 := by rw [hdet]; norm_num
  have hhom : ∀ u : Fin 2 → ℤ, u ≠ 0 → ∃ i : Fin 2, 1 ≤ |(M *ᵥ (fun j ↦ (u j : ℝ))) i| := by
    intro u hu
    by_cases hu0 : u 0 = 0
    · have hu1 : u 1 ≠ 0 := by
        intro h1
        apply hu
        ext i
        fin_cases i <;> assumption
      refine ⟨1, ?_⟩
      have hmul : (M *ᵥ (fun j ↦ (u j : ℝ))) 1 = 3 * (u 1 : ℝ) := by
        simp [M, Matrix.mulVec_diagonal]
      rw [hmul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have h1_le : (1 : ℝ) ≤ |(u 1 : ℝ)| := by exact_mod_cast Int.one_le_abs hu1
      nlinarith
    · refine ⟨0, ?_⟩
      have hmul : (M *ᵥ (fun j ↦ (u j : ℝ))) 0 = (u 0 : ℝ) := by
        simp [M, Matrix.mulVec_diagonal]
      rw [hmul]
      exact_mod_cast Int.one_le_abs hu0
  have hcassels : ∀ c : Fin 2 → ℝ, ∃ u : Fin 2 → ℤ, ∀ i : Fin 2,
      |(M *ᵥ (fun j ↦ (u j : ℝ))) i - c i| < 2 := by
    intro c
    obtain ⟨u, hu⟩ := exists_int_abs_mulVec_sub_lt M hdet0 hhom c
    refine ⟨u, fun i ↦ ?_⟩
    have hui := hu i
    rw [hdet] at hui
    norm_num at hui
    exact hui
  have hlower : ∀ u : Fin 2 → ℤ,
      3 / 2 ≤ max |(M *ᵥ (fun j ↦ (u j : ℝ))) 0 - b 0|
        |(M *ᵥ (fun j ↦ (u j : ℝ))) 1 - b 1| := by
    intro u
    refine le_max_of_le_right ?_
    have hmul : (M *ᵥ (fun j ↦ (u j : ℝ))) 1 - b 1 = 3 * ((u 1 : ℝ) - 1 / 2) := by
      simp [M, b, Matrix.mulVec_diagonal]
      ring
    rw [hmul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    nlinarith [int_sub_half_abs_ge_half (u 1)]
  have hattain : ∃ u : Fin 2 → ℤ,
      max |(M *ᵥ (fun j ↦ (u j : ℝ))) 0 - b 0|
        |(M *ᵥ (fun j ↦ (u j : ℝ))) 1 - b 1| = 3 / 2 := by
    refine ⟨0, ?_⟩
    simp [M, b, Matrix.mulVec_diagonal]
    norm_num
  exact ⟨hdet, hdet0, hhom, hcassels, hlower, hattain⟩

/-- Sharpness witness for homogeneous admissibility: the `2 × 2` matrix
`M = Matrix.diagonal ![1 / 4, 4]` satisfies `M.det = 1 ≠ 0`, violates homogeneous unit-cube
admissibility at `u = ![1, 0]`, and for `b = ![0, 2]` no integer vector `u` satisfies
`∀ i, |(M *ᵥ u) i - b i| < (|M.det| + 1) / 2 = 1`. -/
theorem not_exists_int_abs_mulVec_sub_lt_without_hom_hyp :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 4, 4]
    let b : Fin 2 → ℝ := ![0, 2]
    M.det = 1 ∧ M.det ≠ 0 ∧
      (∃ u : Fin 2 → ℤ, u ≠ 0 ∧ ∀ i : Fin 2, |(M *ᵥ (fun j ↦ (u j : ℝ))) i| < 1) ∧
      (∀ u : Fin 2 → ℤ, ∃ i : Fin 2, (|M.det| + 1) / 2 ≤ |(M *ᵥ (fun j ↦ (u j : ℝ))) i - b i|) ∧
      ¬ ∃ u : Fin 2 → ℤ, ∀ i : Fin 2, |(M *ᵥ (fun j ↦ (u j : ℝ))) i - b i| < (|M.det| + 1) / 2 := by
  intro M b
  have hdet : M.det = 1 := by
    dsimp [M]
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  have hdet0 : M.det ≠ 0 := by rw [hdet]; norm_num
  have hnot_hom : ∃ u : Fin 2 → ℤ, u ≠ 0 ∧ ∀ i : Fin 2, |(M *ᵥ (fun j ↦ (u j : ℝ))) i| < 1 := by
    refine ⟨![1, 0], ?_, ?_⟩
    · intro h0
      have h00 : (![1, 0] : Fin 2 → ℤ) 0 = 0 := congrFun h0 0
      simp at h00
    · intro i
      fin_cases i
      · simp [M, Matrix.mulVec_diagonal]
        norm_num
      · simp [M, Matrix.mulVec_diagonal]
  have hlower : ∀ u : Fin 2 → ℤ, ∃ i : Fin 2,
      (|M.det| + 1) / 2 ≤ |(M *ᵥ (fun j ↦ (u j : ℝ))) i - b i| := by
    intro u
    refine ⟨1, ?_⟩
    have hmul : (M *ᵥ (fun j ↦ (u j : ℝ))) 1 - b 1 = 4 * ((u 1 : ℝ) - 1 / 2) := by
      simp [M, b, Matrix.mulVec_diagonal]
      ring
    rw [hdet, hmul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num
    nlinarith [int_sub_half_abs_ge_half (u 1)]
  have hneg : ¬ ∃ u : Fin 2 → ℤ, ∀ i : Fin 2,
      |(M *ᵥ (fun j ↦ (u j : ℝ))) i - b i| < (|M.det| + 1) / 2 := by
    rintro ⟨u, hu⟩
    obtain ⟨i, hi⟩ := hlower u
    exact absurd (hi.trans_lt (hu i)) (lt_irrefl _)
  exact ⟨hdet, hdet0, hnot_hom, hlower, hneg⟩

/-- Sharpness witness for nonsingularity: the singular `2 × 2` matrix
`M = Matrix.diagonal ![1, 0]` has `M.det = 0`, and for `b = ![0, 2]` no integer vector `u`
satisfies `∀ i, |(M *ᵥ u) i - b i| < (|M.det| + 1) / 2 = 1 / 2`. -/
theorem not_exists_int_abs_mulVec_sub_lt_singular_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let b : Fin 2 → ℝ := ![0, 2]
    M.det = 0 ∧
      ¬ ∃ u : Fin 2 → ℤ, ∀ i : Fin 2,
        |(M *ᵥ (fun j ↦ (u j : ℝ))) i - b i| < (|M.det| + 1) / 2 := by
  intro M b
  have hdet : M.det = 0 := by
    dsimp [M]
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  have hneg : ¬ ∃ u : Fin 2 → ℤ, ∀ i : Fin 2,
      |(M *ᵥ (fun j ↦ (u j : ℝ))) i - b i| < (|M.det| + 1) / 2 := by
    rintro ⟨u, hu⟩
    have hu1 := hu 1
    rw [hdet] at hu1
    simp [M, b, Matrix.mulVec_diagonal] at hu1
    norm_num at hu1
  exact ⟨hdet, hneg⟩

end Witnesses

end Matrix
