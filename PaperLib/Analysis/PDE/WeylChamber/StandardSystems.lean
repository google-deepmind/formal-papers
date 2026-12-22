module

public import PaperLib.Analysis.PDE.WeylChamber.Kernel
public import Mathlib.Data.ZMod.Basic

/-!
# Standard Orthogonal and Planar Dihedral Root Systems

This module constructs standard orthogonal root systems `R_{d,k}` (`orthogonalRootSystem`) cutting
out partial orthants `orthogonalChamber d k` with factored 1D Gaussian heat kernels, and planar
dihedral root systems `I_2(m)` (`dihedralRootSystem`) cutting out wedges `dihedralChamber m` of
angle `π / m`, with Weyl group enumerations and sign characters for `I_2(3)` and `I_2(4)`.

## Main declarations

* Orthogonal: `WeylChamber.orthogonalRootSystem`, `WeylChamber.orthogonalSeparatingVec`,
  `WeylChamber.orthogonalChamber`, `WeylChamber.orthogonalSignFlip`,
  `WeylChamber.orthogonalWeylEquiv`, `WeylChamber.orthogonalSignChar`,
  `WeylChamber.weylEtaHeatKernel_orthogonal_eq_prod`,
  `WeylChamber.weylEtaHeatKernel_orthogonal_eq_prod_gaussian`,
  `WeylChamber.weylEtaHeatKernel_orthogonal_eq_mul_heatKernel`.
* Dihedral: `WeylChamber.planarUnitVec`, `WeylChamber.planarRotation`,
  `WeylChamber.planarReflection`, `WeylChamber.dihedralRootSystem`, `WeylChamber.dihedralAxisVec`,
  `WeylChamber.dihedralSimpleRoot1`, `WeylChamber.dihedralSimpleRoot2`,
  `WeylChamber.dihedralChamber`, `WeylChamber.dihedralWeylEquiv`,
  `WeylChamber.weylEtaHeatKernel_dihedral_eq_sum`,
  `WeylChamber.dihedralThree_signChar_eq_triv_or_det`, `WeylChamber.dihedralFourSignN1`,
  `WeylChamber.dihedralFourSignN2`, `WeylChamber.dihedralFour_signChar_classification`,
  `WeylChamber.weylEtaHeatKernel_dihedralFourSignN1`,
  `WeylChamber.weylEtaHeatKernel_dihedralFourSignN2`.

## References

* Krzysztof Stempak, *Genuinely sharp estimates for heat kernels on some planar cones being Weyl
  chambers*, arXiv:2401.03957 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section
noncomputable section

namespace WeylChamber

open InnerProductSpace Module Real Set Submodule
open scoped NNReal RealInnerProductSpace Topology

section SharedHelpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem isFiniteEuclideanRootSystem_of_unit_roots {R : Set E} (hfin : R.Finite)
    (hnorm : ∀ α ∈ R, ‖α‖ = 1) (hneg : ∀ α ∈ R, -α ∈ R)
    (hrefl : ∀ α ∈ R, ∀ β ∈ R, weylReflection α β ∈ R) : IsFiniteEuclideanRootSystem R := by
  refine ⟨hfin, fun h0 ↦ by simpa using hnorm 0 h0, fun α hα ↦ ?_, fun α hα ↦ ?_⟩
  · ext β; simp only [Set.mem_inter_iff, SetLike.mem_coe, Submodule.mem_span_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hβ, c, hc⟩ ↦ ?_, fun h ↦ ?_⟩
    · subst hc; have h1 := hnorm (c • α) hβ
      rw [norm_smul, Real.norm_eq_abs, hnorm α hα, mul_one] at h1
      rcases (abs_eq (by positivity : (0 : ℝ) ≤ 1)).mp h1 with rfl | rfl <;> simp
    · rcases h with rfl | rfl; exacts [⟨hα, 1, one_smul ℝ _⟩, ⟨hneg _ hα, -1, by simp⟩]
  · exact Subset.antisymm (Set.image_subset_iff.mpr fun β hβ ↦ hrefl α hα β hβ) fun β hβ ↦
      ⟨weylReflection α β, hrefl α hα β hβ, weylReflection_weylReflection α β⟩

private theorem weylGroup_hom_ext_of_generators {G : Type*} [Group G] {R S : Set E} (hS : S ⊆ R)
    (hgen : Subgroup.closure (weylReflection '' S) = weylGroup R) {f₁ f₂ : weylGroup R →* G}
    (heq : ∀ α (hα : α ∈ S), f₁ ⟨weylReflection α, weylReflection_mem_weylGroup (hS hα)⟩ =
      f₂ ⟨weylReflection α, weylReflection_mem_weylGroup (hS hα)⟩) : f₁ = f₂ := by
  let K : Subgroup (E ≃ₗᵢ[ℝ] E) :=
    { carrier := {u | ∃ hu : u ∈ weylGroup R, f₁ ⟨u, hu⟩ = f₂ ⟨u, hu⟩}
      one_mem' := ⟨one_mem _, by change f₁ 1 = f₂ 1; simp⟩
      mul_mem' := fun ⟨hu, h1⟩ ⟨hv, h2⟩ ↦ ⟨mul_mem hu hv, by
        change f₁ (⟨_, hu⟩ * ⟨_, hv⟩) = f₂ (⟨_, hu⟩ * ⟨_, hv⟩); rw [map_mul, map_mul, h1, h2]⟩
      inv_mem' := fun ⟨hu, h1⟩ ↦ ⟨inv_mem hu, by
        change f₁ (⟨_, hu⟩⁻¹) = f₂ (⟨_, hu⟩⁻¹); rw [map_inv, map_inv, h1]⟩ }
  have hle : weylGroup R ≤ K := by
    rw [← hgen, Subgroup.closure_le]
    rintro _ ⟨α, hα, rfl⟩; exact ⟨weylReflection_mem_weylGroup (hS hα), heq α hα⟩
  exact MonoidHom.ext fun g ↦ (hle g.property).2

private theorem euclidean_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i : Fin n, (x i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq]
private theorem euclidean_inner_eq {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫_ℝ = ∑ i : Fin n, x i * y i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
private theorem units_int_sq_coe (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
private def boolEquivUnitsInt : Bool ≃ ℤˣ :=
  ⟨fun b ↦ if b then -1 else 1, fun u ↦ decide (u = -1), fun b ↦ by cases b <;> decide,
    fun u ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> decide⟩
end SharedHelpers

section OrthogonalRootSystem

/-- The standard orthogonal root system `R_{d,k} ⊆ ℝ^d` consisting of `±e_j` (`d - k ≤ j.1`). -/
def orthogonalRootSystem (d k : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ∃ j : Fin d, d - k ≤ j.val ∧
    (v = EuclideanSpace.single j (1 : ℝ) ∨ v = -EuclideanSpace.single j (1 : ℝ))}
theorem orthogonalRootSystem_def (d k : ℕ) : orthogonalRootSystem d k = {v | ∃ j : Fin d,
    d - k ≤ j.val ∧ (v = EuclideanSpace.single j (1 : ℝ) ∨ v = -EuclideanSpace.single j (1 : ℝ))} :=
  rfl
@[simp, grind =] theorem mem_orthogonalRootSystem_iff {d k : ℕ} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ orthogonalRootSystem d k ↔ ∃ j : Fin d, d - k ≤ j.val ∧
      (v = EuclideanSpace.single j (1 : ℝ) ∨ v = -EuclideanSpace.single j (1 : ℝ)) := Iff.rfl
@[simp] theorem orthogonalRootSystem_zero_right (d : ℕ) : orthogonalRootSystem d 0 = ∅ := by
  ext v; simp only [mem_orthogonalRootSystem_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨j, hj, _⟩; omega
theorem single_mem_orthogonalRootSystem {d k : ℕ} {j : Fin d} (hj : d - k ≤ j.val) :
    EuclideanSpace.single j (1 : ℝ) ∈ orthogonalRootSystem d k := ⟨j, hj, Or.inl rfl⟩
theorem neg_single_mem_orthogonalRootSystem {d k : ℕ} {j : Fin d} (hj : d - k ≤ j.val) :
    -EuclideanSpace.single j (1 : ℝ) ∈ orthogonalRootSystem d k := ⟨j, hj, Or.inr rfl⟩
private theorem single_coord_apply {d : ℕ} (j i : Fin d) (c : ℝ) :
    (EuclideanSpace.single j c) i = if i = j then c else 0 := by simp [EuclideanSpace.single]
private theorem weylReflection_single_apply {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    weylReflection (EuclideanSpace.single j (1 : ℝ)) x i = if i = j then -x i else x i := by
  rw [weylReflection_apply, show ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 by simp, one_pow, div_one,
    EuclideanSpace.inner_single_left]
  simp only [starRingEnd_apply, star_one, one_mul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    single_coord_apply]; split_ifs with hij <;> [subst hij; skip] <;> ring

/-- For every `d, k : ℕ`, `orthogonalRootSystem d k` is a finite Euclidean root system. -/
theorem isFiniteEuclideanRootSystem_orthogonalRootSystem (d k : ℕ) :
    IsFiniteEuclideanRootSystem (orthogonalRootSystem d k) := by
  refine isFiniteEuclideanRootSystem_of_unit_roots ?_ (by rintro v ⟨j, _, rfl | rfl⟩ <;> simp)
    (by rintro v ⟨j, hj, rfl | rfl⟩; exacts [⟨j, hj, Or.inr rfl⟩, ⟨j, hj, Or.inl (neg_neg _)⟩]) ?_
  · refine ((Set.finite_range fun j : Fin d ↦ EuclideanSpace.single j (1 : ℝ)).union
      (Set.finite_range fun j : Fin d ↦ -EuclideanSpace.single j (1 : ℝ))).subset ?_
    rintro v ⟨j, _, rfl | rfl⟩; exacts [Or.inl ⟨j, rfl⟩, Or.inr ⟨j, rfl⟩]
  · rintro α ⟨i, _, hα⟩ β ⟨j, hj, hβ⟩
    rw [show weylReflection α = weylReflection (EuclideanSpace.single i (1 : ℝ)) by
      rcases hα with rfl | rfl <;> simp]
    have himg : weylReflection (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) =
        if j = i then -EuclideanSpace.single j (1 : ℝ) else EuclideanSpace.single j (1 : ℝ) := by
      ext l; rw [weylReflection_single_apply]; by_cases hji : j = i
      · subst hji; by_cases hlj : l = j <;> simp [hlj]
      · by_cases hli : l = i <;> [subst hli; skip]
        exacts [by simp [hji, show l ≠ j from fun h ↦ hji h.symm], by simp [hji, hli]]
    rcases hβ with rfl | rfl <;> [rw [himg]; rw [map_neg, himg]]
    · split_ifs <;> [exact ⟨j, hj, Or.inr rfl⟩; exact ⟨j, hj, Or.inl rfl⟩]
    · split_ifs <;> [exact ⟨j, hj, Or.inl (neg_neg _)⟩; exact ⟨j, hj, Or.inr rfl⟩]

/-- The canonical all-ones separating vector `(1, …, 1) ∈ ℝ^d` for `orthogonalRootSystem d k`. -/
def orthogonalSeparatingVec (d _k : ℕ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ 1
theorem orthogonalSeparatingVec_def (d k : ℕ) :
    orthogonalSeparatingVec d k = WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)) := rfl
@[simp, grind =] theorem orthogonalSeparatingVec_apply (d k : ℕ) (j : Fin d) :
    orthogonalSeparatingVec d k j = 1 := rfl
theorem orthogonalSeparatingVec_notMem_weylWallUnion (d k : ℕ) :
    orthogonalSeparatingVec d k ∉ weylWallUnion (orthogonalRootSystem d k) := by
  rw [mem_weylWallUnion_iff]; rintro ⟨v, ⟨j, _, rfl | rfl⟩, hv⟩ <;>
    simp [EuclideanSpace.inner_single_right] at hv

/-- The partial-orthant open Weyl chamber `{x ∈ ℝ^d | ∀ j, d - k ≤ j.1 → 0 < x j}`. -/
def orthogonalChamber (d k : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, d - k ≤ j.val → 0 < x j}
theorem orthogonalChamber_def (d k : ℕ) :
    orthogonalChamber d k = {x | ∀ j : Fin d, d - k ≤ j.val → 0 < x j} := rfl
@[simp, grind =] theorem mem_orthogonalChamber_iff {d k : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ orthogonalChamber d k ↔ ∀ j : Fin d, d - k ≤ j.val → 0 < x j := Iff.rfl
theorem posRoots_orthogonalRootSystem (d k : ℕ) :
    posRoots (orthogonalRootSystem d k) (orthogonalSeparatingVec d k) =
      {v | ∃ j : Fin d, d - k ≤ j.val ∧ v = EuclideanSpace.single j (1 : ℝ)} := by
  ext v; simp only [mem_posRoots_iff, mem_orthogonalRootSystem_iff, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨j, hj, h⟩ ↦ ⟨⟨j, hj, Or.inl h⟩, by simp [h, EuclideanSpace.inner_single_left]⟩⟩
  rintro ⟨⟨j, hj, rfl | rfl⟩, hpos⟩
  exacts [⟨j, hj, rfl⟩, by simp [EuclideanSpace.inner_single_left] at hpos; linarith]
theorem weylSimpleRoots_orthogonalRootSystem (d k : ℕ) :
    weylSimpleRoots (orthogonalRootSystem d k) (orthogonalSeparatingVec d k) =
      posRoots (orthogonalRootSystem d k) (orthogonalSeparatingVec d k) := by
  refine Subset.antisymm weylSimpleRoots_subset_posRoots fun α hα ↦ ⟨hα, fun hspan ↦ ?_⟩
  rcases (posRoots_orthogonalRootSystem d k ▸ hα) with ⟨j, _, rfl⟩
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  have hzero : ∀ w ∈ Submodule.span NNReal
      (posRoots (orthogonalRootSystem d k) (orthogonalSeparatingVec d k) \ {e}),
      ⟪w, e⟫_ℝ = 0 := fun w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem β hβ =>
      rcases (posRoots_orthogonalRootSystem d k ▸ hβ.1) with ⟨i, _, rfl⟩
      rw [EuclideanSpace.inner_single_left]; simp [e, show j ≠ i from fun h ↦ hβ.2 (h ▸ rfl)]
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [inner_add_left, ih1, ih2, add_zero]
    | smul r _ _ ih => rw [NNReal.smul_def, real_inner_smul_left, ih, mul_zero]
  have h1 := hzero e hspan; simp [e] at h1
theorem weylChamber_orthogonalRootSystem (d k : ℕ) :
    weylChamber (orthogonalRootSystem d k) (orthogonalSeparatingVec d k) =
      orthogonalChamber d k := by
  ext x; simp only [mem_weylChamber_iff, posRoots_orthogonalRootSystem, Set.mem_ofPred_eq,
    mem_orthogonalChamber_iff]
  exact ⟨fun hx j hj ↦ by simpa [EuclideanSpace.inner_single_right] using hx _ ⟨j, hj, rfl⟩,
    fun hx v ⟨j, hj, hv⟩ ↦ by subst hv; simpa [EuclideanSpace.inner_single_right] using hx j hj⟩
theorem closure_orthogonalChamber (d k : ℕ) :
    closure (orthogonalChamber d k) = {x | ∀ j : Fin d, d - k ≤ j.val → 0 ≤ x j} := by
  rw [← weylChamber_orthogonalRootSystem d k, closure_weylChamber_eq]
  ext x; simp only [posRoots_orthogonalRootSystem, Set.mem_ofPred_eq]
  exact ⟨fun hx j hj ↦ by simpa [EuclideanSpace.inner_single_right] using hx _ ⟨j, hj, rfl⟩,
    fun hx v ⟨j, hj, hv⟩ ↦ by subst hv; simpa [EuclideanSpace.inner_single_right] using hx j hj⟩

/-- Orthogonal coordinate sign-flip isometry flipping coordinate `j` (`d - k ≤ j.1`) by
`ε ⟨j.1 - (d - k), _⟩` and fixing `j.1 < d - k`. -/
def orthogonalSignFlip {d k : ℕ} (hk : k ≤ d) (ε : Fin k → ℤˣ) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 fun j : Fin d ↦
    if hj : d - k ≤ j.val then ((ε ⟨j.val - (d - k), by omega⟩ : ℤ) : ℝ) * x j else x j
  invFun x := WithLp.toLp 2 fun j : Fin d ↦
    if hj : d - k ≤ j.val then ((ε ⟨j.val - (d - k), by omega⟩ : ℤ) : ℝ) * x j else x j
  map_add' x y := by ext j; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext j; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
  left_inv x := by
    ext j; dsimp only; split_ifs with hj <;> [rw [← mul_assoc, units_int_sq_coe, one_mul]; rfl]
  right_inv x := by
    ext j; dsimp only; split_ifs with hj <;> [rw [← mul_assoc, units_int_sq_coe, one_mul]; rfl]
  norm_map' x := by
    let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j : Fin d ↦
      if hj : d - k ≤ j.val then ((ε ⟨j.val - (d - k), by omega⟩ : ℤ) : ℝ) * x j else x j
    change ‖y‖ = ‖x‖
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, euclidean_inner_eq, euclidean_inner_eq]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [y]; split_ifs with hj
    exacts [by linear_combination (x j * x j) * units_int_sq_coe (ε ⟨j.val - (d - k), by omega⟩),
      rfl]
theorem orthogonalSignFlip_def {d k : ℕ} (hk : k ≤ d) (ε : Fin k → ℤˣ)
    (x : EuclideanSpace ℝ (Fin d)) : orthogonalSignFlip hk ε x = WithLp.toLp 2 fun j : Fin d ↦
      if hj : d - k ≤ j.val then ((ε ⟨j.val - (d - k), by omega⟩ : ℤ) : ℝ) * x j else x j := rfl
@[simp, grind =] theorem orthogonalSignFlip_apply {d k : ℕ} (hk : k ≤ d) (ε : Fin k → ℤˣ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) : orthogonalSignFlip hk ε x j =
      if hj : d - k ≤ j.val then ((ε ⟨j.val - (d - k), by omega⟩ : ℤ) : ℝ) * x j else x j := rfl
@[simp] theorem orthogonalSignFlip_one {d k : ℕ} (hk : k ≤ d) :
    orthogonalSignFlip hk 1 = 1 := by ext x j; simp [orthogonalSignFlip_apply]
theorem orthogonalSignFlip_mul {d k : ℕ} (hk : k ≤ d) (ε₁ ε₂ : Fin k → ℤˣ) :
    orthogonalSignFlip hk (ε₁ * ε₂) = orthogonalSignFlip hk ε₁ * orthogonalSignFlip hk ε₂ := by
  ext x j; change orthogonalSignFlip hk (ε₁ * ε₂) x j =
    orthogonalSignFlip hk ε₁ (orthogonalSignFlip hk ε₂ x) j
  simp only [orthogonalSignFlip_apply, Pi.mul_apply, Units.val_mul, Int.cast_mul]
  split_ifs <;> ring
theorem orthogonalSignFlip_injective {d k : ℕ} (hk : k ≤ d) :
    Function.Injective (orthogonalSignFlip hk) := fun ε₁ ε₂ h ↦ funext fun i ↦ by
  have hj := congr_fun (congr_arg WithLp.ofLp
    (DFunLike.congr_fun h (orthogonalSeparatingVec d k))) ⟨d - k + i.val, by omega⟩
  have hge : d - k ≤ (⟨d - k + i.val, by omega⟩ : Fin d).val := by dsimp; omega
  have hsub : (⟨(⟨d - k + i.val, by omega⟩ : Fin d).val - (d - k), by omega⟩ : Fin k) = i :=
    Fin.ext (by dsimp; omega)
  simp only [orthogonalSignFlip_apply, hge, ↓reduceDIte, hsub, orthogonalSeparatingVec_apply,
    mul_one] at hj
  exact Units.ext (Int.cast_injective hj)
theorem orthogonalSignFlip_update_neg_one {d k : ℕ} (hk : k ≤ d) (i : Fin k) :
    orthogonalSignFlip hk (Function.update 1 i (-1 : ℤˣ)) =
      weylReflection (EuclideanSpace.single ⟨d - k + i.val, by omega⟩ (1 : ℝ)) := by
  ext x j; rw [orthogonalSignFlip_apply, weylReflection_single_apply]
  by_cases hji : j = ⟨d - k + i.val, by omega⟩
  · subst hji; simp [show d - k ≤ (⟨d - k + i.val, by omega⟩ : Fin d).val by simp]
  · simp only [hji, ↓reduceIte]; split_ifs with hj <;> [skip; rfl]
    simp [Function.update_of_ne (show (⟨j.val - (d - k), by omega⟩ : Fin k) ≠ i from
      fun heq ↦ hji (Fin.ext (by have := congr_arg Fin.val heq; dsimp at this ⊢; omega)))]
theorem orthogonalSignFlip_mem_weylGroup {d k : ℕ} (hk : k ≤ d) (ε : Fin k → ℤˣ) :
    orthogonalSignFlip hk ε ∈ weylGroup (orthogonalRootSystem d k) := by
  classical
  let s : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ ε i = -1)
  let hom : (Fin k → ℤˣ) →* EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ⟨⟨orthogonalSignFlip hk, orthogonalSignFlip_one hk⟩, orthogonalSignFlip_mul hk⟩
  change hom ε ∈ weylGroup (orthogonalRootSystem d k)
  rw [show ε = ∏ i ∈ s, Function.update (1 : Fin k → ℤˣ) i (-1) by
    funext i; rw [Finset.prod_apply]; by_cases hi : ε i = -1
    · rw [Finset.prod_eq_single i (fun j _ hji ↦ by simp [Function.update_of_ne hji.symm])
        (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) hnot)]; simp [hi]
    · rcases Int.units_eq_one_or (ε i) with h1 | hneg1 <;> [skip; exact absurd hneg1 hi]
      rw [h1, eq_comm]; exact Finset.prod_eq_one fun j hj ↦ by
        simp [Function.update_of_ne (fun h : i = j ↦ hi (h ▸ (Finset.mem_filter.mp hj).2))]]
  suffices ∀ t : Finset (Fin k), hom (∏ i ∈ t, Function.update (1 : Fin k → ℤˣ) i (-1)) ∈
      weylGroup (orthogonalRootSystem d k) from this s
  intro t; induction t using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, map_mul]; refine Subgroup.mul_mem _ ?_ ih
    change orthogonalSignFlip hk (Function.update 1 a (-1)) ∈ weylGroup (orthogonalRootSystem d k)
    rw [orthogonalSignFlip_update_neg_one]
    exact weylReflection_mem_weylGroup (single_mem_orthogonalRootSystem (by simp))
theorem orthogonalSignFlip_bijective {d k : ℕ} (hk : k ≤ d) :
    Function.Bijective (fun ε : Fin k → ℤˣ ↦ (⟨orthogonalSignFlip hk ε,
      orthogonalSignFlip_mem_weylGroup hk ε⟩ : weylGroup (orthogonalRootSystem d k))) := by
  refine ⟨fun ε₁ ε₂ h ↦ orthogonalSignFlip_injective hk (congr_arg Subtype.val h), fun g ↦ ?_⟩
  let S : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :=
    { carrier := Set.range (orthogonalSignFlip hk)
      one_mem' := ⟨1, orthogonalSignFlip_one hk⟩
      mul_mem' := fun ⟨ε₁, h₁⟩ ⟨ε₂, h₂⟩ ↦ ⟨ε₁ * ε₂, by rw [orthogonalSignFlip_mul, h₁, h₂]⟩
      inv_mem' := fun ⟨ε, hε⟩ ↦ ⟨ε, by
        subst hε; symm; refine inv_eq_of_mul_eq_one_right ?_
        rw [← orthogonalSignFlip_mul, ← orthogonalSignFlip_one hk]
        congr 1; funext i; rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]⟩ }
  have hle : weylGroup (orthogonalRootSystem d k) ≤ S := by
    rw [weylGroup_def, Subgroup.closure_le]; rintro _ ⟨v, ⟨j, hj, hmem⟩, rfl⟩
    rw [show weylReflection v = weylReflection (EuclideanSpace.single j (1 : ℝ)) by
      rcases hmem with rfl | rfl <;> simp]
    exact ⟨Function.update 1 ⟨j.val - (d - k), by omega⟩ (-1), by
      rw [orthogonalSignFlip_update_neg_one]; congr 2; ext; dsimp; omega⟩
  rcases hle g.property with ⟨ε, hε⟩; exact ⟨ε, Subtype.ext hε⟩
/-- Group isomorphism `(Fin k → ℤˣ) ≃* weylGroup (orthogonalRootSystem d k)` for `k ≤ d`. -/
def orthogonalWeylEquiv {d k : ℕ} (hk : k ≤ d) :
    (Fin k → ℤˣ) ≃* weylGroup (orthogonalRootSystem d k) :=
  { Equiv.ofBijective _ (orthogonalSignFlip_bijective hk) with
    map_mul' := fun ε₁ ε₂ ↦ Subtype.ext (orthogonalSignFlip_mul hk ε₁ ε₂) }
@[simp] theorem coe_orthogonalWeylEquiv_apply {d k : ℕ} (hk : k ≤ d) (ε : Fin k → ℤˣ) :
    (orthogonalWeylEquiv hk ε : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) =
      orthogonalSignFlip hk ε := rfl
theorem natCard_weylGroup_orthogonalRootSystem {d k : ℕ} (hk : k ≤ d) :
    Nat.card ↥(weylGroup (orthogonalRootSystem d k)) = 2 ^ k := by
  rw [← Nat.card_congr ((Equiv.arrowCongr (Equiv.refl (Fin k)) boolEquivUnitsInt).trans
    (orthogonalWeylEquiv hk).toEquiv)]; simp
/-- Boundary sign character on `weylGroup (orthogonalRootSystem d k)` indexed by
`η : Fin k → ZMod 2`, sending coordinate reflection `j` to `(-1) ^ (η j).val`. -/
def orthogonalSignChar {d k : ℕ} (hk : k ≤ d) (η : Fin k → ZMod 2) :
    weylGroup (orthogonalRootSystem d k) →* ℤˣ :=
  MonoidHom.comp ⟨⟨fun ε : Fin k → ℤˣ ↦ ∏ j : Fin k, (ε j) ^ (η j).val, by simp⟩,
    fun _ _ ↦ by simp only [Pi.mul_apply, mul_pow, Finset.prod_mul_distrib]⟩
    (orthogonalWeylEquiv hk).symm.toMonoidHom
theorem orthogonalSignChar_def {d k : ℕ} (hk : k ≤ d) (η : Fin k → ZMod 2)
    (g : weylGroup (orthogonalRootSystem d k)) : orthogonalSignChar hk η g =
      ∏ j : Fin k, ((orthogonalWeylEquiv hk).symm g j) ^ (η j).val := rfl
@[simp, grind =] theorem orthogonalSignChar_orthogonalWeylEquiv {d k : ℕ} (hk : k ≤ d)
    (η : Fin k → ZMod 2) (ε : Fin k → ℤˣ) :
    orthogonalSignChar hk η (orthogonalWeylEquiv hk ε) = ∏ j : Fin k, (ε j) ^ (η j).val := by
  simp [orthogonalSignChar_def]
theorem orthogonalSignChar_weylReflection {d k : ℕ} (hk : k ≤ d)
    (η : Fin k → ZMod 2) (j : Fin k) :
    orthogonalSignChar hk η
      ⟨weylReflection (EuclideanSpace.single ⟨d - k + j.val, by omega⟩ (1 : ℝ)),
        weylReflection_mem_weylGroup (single_mem_orthogonalRootSystem (by simp))⟩ =
      (-1 : ℤˣ) ^ (η j).val := by
  rw [show (⟨weylReflection (EuclideanSpace.single ⟨d - k + j.val, by omega⟩ (1 : ℝ)),
      weylReflection_mem_weylGroup (single_mem_orthogonalRootSystem (by simp))⟩ :
      weylGroup (orthogonalRootSystem d k)) =
      orthogonalWeylEquiv hk (Function.update 1 j (-1 : ℤˣ)) from
    Subtype.ext (orthogonalSignFlip_update_neg_one hk j).symm,
    orthogonalSignChar_orthogonalWeylEquiv, Finset.prod_eq_single j
      (fun i _ hij ↦ by simp [Function.update_of_ne hij])
      (fun hnot ↦ absurd (Finset.mem_univ j) hnot)]; simp
@[simp] theorem orthogonalSignChar_zero {d k : ℕ} (hk : k ≤ d) :
    orthogonalSignChar hk 0 = weylSignTriv (orthogonalRootSystem d k) := by
  ext g; simp [orthogonalSignChar_def]
@[simp] theorem orthogonalSignChar_one {d k : ℕ} (hk : k ≤ d) :
    orthogonalSignChar hk (fun _ ↦ 1) = weylSignDet (orthogonalRootSystem d k) := by
  have hR := isFiniteEuclideanRootSystem_orthogonalRootSystem d k
  refine weylGroup_hom_ext_of_generators Subset.rfl (weylGroup_def _).symm
    fun α ⟨l, hl, hmem⟩ ↦ ?_
  rw [weylSignDet_weylReflection hR ⟨l, hl, hmem⟩, show (⟨weylReflection α,
      weylReflection_mem_weylGroup ⟨l, hl, hmem⟩⟩ : weylGroup (orthogonalRootSystem d k)) =
      ⟨weylReflection (EuclideanSpace.single ⟨d - k + (l.val - (d - k)), by omega⟩ (1 : ℝ)),
        weylReflection_mem_weylGroup (single_mem_orthogonalRootSystem (by simp))⟩ from
    Subtype.ext (by
      dsimp; rw [show (⟨d - k + (l.val - (d - k)), by omega⟩ : Fin d) = l by ext; dsimp; omega]
      rcases hmem with rfl | rfl <;> simp),
    orthogonalSignChar_weylReflection hk (fun _ ↦ (1 : ZMod 2)) ⟨l.val - (d - k), by omega⟩]; decide
theorem heatKernel_fin_one_single (t u : ℝ) :
    TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) u) =
      (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 2 / (4 * t)) := by
  rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]; simp
private theorem fin_sum_split {d k : ℕ} (hk : k ≤ d) (f : Fin d → ℝ) : ∑ l : Fin d, f l =
    (∑ i : Fin (d - k), f ⟨i.val, by omega⟩) + ∑ j : Fin k, f ⟨d - k + j.val, by omega⟩ := by
  rw [← Equiv.sum_comp ((finSumFinEquiv (m := d - k) (n := k)).trans (finCongr (by omega))),
    Fintype.sum_sum_type]; rfl
private theorem fin_prod_split {d k : ℕ} (hk : k ≤ d) (f : Fin d → ℝ) : ∏ l : Fin d, f l =
    (∏ i : Fin (d - k), f ⟨i.val, by omega⟩) * ∏ j : Fin k, f ⟨d - k + j.val, by omega⟩ := by
  rw [← Equiv.prod_comp ((finSumFinEquiv (m := d - k) (n := k)).trans (finCongr (by omega))),
    Fintype.prod_sum_type]; rfl
/-- Factored Gaussian identity for `weylEtaHeatKernel` on `orthogonalRootSystem d k` (`0 < t`). -/
theorem weylEtaHeatKernel_orthogonal_eq_mul_heatKernel {d k : ℕ} (hk : k ≤ d)
    (η : Fin k → ZMod 2) {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    weylEtaHeatKernel (orthogonalRootSystem d k) (orthogonalSignChar hk η) t x y =
      TauCeti.heatKernel t (x - y) * ∏ j : Fin k, (1 + (-1 : ℝ) ^ (η j).val *
        Real.exp (-(x ⟨d - k + j.val, by omega⟩ * y ⟨d - k + j.val, by omega⟩) / t)) := by
  let c (j : Fin k) : ℝ := -(x ⟨d - k + j.val, by omega⟩ * y ⟨d - k + j.val, by omega⟩) / t
  change _ = TauCeti.heatKernel t (x - y) *
    ∏ j : Fin k, (1 + (-1 : ℝ) ^ (η j).val * Real.exp (c j))
  rw [weylEtaHeatKernel_def, ← (orthogonalWeylEquiv hk).toEquiv.tsum_eq, tsum_fintype]
  have hterm (ε : Fin k → ℤˣ) :
      ((orthogonalSignChar hk η (orthogonalWeylEquiv hk ε) : ℤ) : ℝ) *
        TauCeti.heatKernel t ((orthogonalWeylEquiv hk ε).val x - y) =
      TauCeti.heatKernel t (x - y) *
        ∏ j : Fin k, (((ε j : ℤ) : ℝ) ^ (η j).val * if ε j = 1 then 1 else Real.exp (c j)) := by
    rw [orthogonalSignChar_orthogonalWeylEquiv, coe_orthogonalWeylEquiv_apply,
      TauCeti.heatKernel_apply, TauCeti.heatKernel_apply]
    have hnorm : ‖orthogonalSignFlip hk ε x - y‖ ^ 2 - ‖x - y‖ ^ 2 = ∑ j : Fin k,
        (if ε j = 1 then (0 : ℝ) else 4 * x ⟨d - k + j.val, by omega⟩ *
          y ⟨d - k + j.val, by omega⟩) := by
      rw [euclidean_norm_sq, euclidean_norm_sq, fin_sum_split hk, fin_sum_split hk,
        add_sub_add_comm, sub_eq_zero.mpr (Finset.sum_congr rfl fun i _ ↦ by
          simp [orthogonalSignFlip_apply, show ¬ d - k ≤ i.val by omega]), zero_add,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hge : d - k ≤ (⟨d - k + j.val, by omega⟩ : Fin d).val := by dsimp; omega
      have hsub : (⟨(⟨d - k + j.val, by omega⟩ : Fin d).val - (d - k), by omega⟩ : Fin k) = j :=
        Fin.ext (by dsimp; omega)
      simp only [PiLp.sub_apply, orthogonalSignFlip_apply, hge, ↓reduceDIte, hsub]
      rcases Int.units_eq_one_or (ε j) with h | h <;>
        simp [h, show (-1 : ℤˣ) ≠ 1 by decide]; ring
    have hexp : -‖orthogonalSignFlip hk ε x - y‖ ^ 2 / (4 * t) =
        -‖x - y‖ ^ 2 / (4 * t) + ∑ j : Fin k, (if ε j = 1 then (0 : ℝ) else c j) := by
      rw [show -‖orthogonalSignFlip hk ε x - y‖ ^ 2 / (4 * t) = -‖x - y‖ ^ 2 / (4 * t) -
        (‖orthogonalSignFlip hk ε x - y‖ ^ 2 - ‖x - y‖ ^ 2) / (4 * t) by ring, hnorm,
        Finset.sum_div, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      refine congr_arg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
      split_ifs
      · ring
      · dsimp [c]; have := ht.ne'; field_simp
    rw [hexp, Real.exp_add, Real.exp_sum]
    let φ : ℤˣ →* ℝ := ⟨⟨fun u ↦ ((u : ℤ) : ℝ), by norm_num⟩, fun _ _ ↦ by push_cast; rfl⟩
    have hsign : (((∏ j : Fin k, (ε j) ^ (η j).val : ℤˣ) : ℤ) : ℝ) =
        ∏ j : Fin k, (((ε j : ℤ) : ℝ) ^ (η j).val) := by
      change φ (∏ j : Fin k, (ε j) ^ (η j).val) = _; rw [map_prod]; simp [φ, map_pow]
    have hprod_eq : (∏ j : Fin k, (((ε j : ℤ) : ℝ) ^ (η j).val)) *
        (∏ j : Fin k, Real.exp (if ε j = 1 then 0 else c j)) =
        ∏ j : Fin k, (((ε j : ℤ) : ℝ) ^ (η j).val * if ε j = 1 then 1 else Real.exp (c j)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by by_cases hε : ε j = 1 <;> simp [hε]
    rw [hsign, ← hprod_eq]; ring
  rw [show (∑ b : Fin k → ℤˣ, ((orthogonalSignChar hk η ((orthogonalWeylEquiv hk).toEquiv b) :
        ℤ) : ℝ) * TauCeti.heatKernel t (((orthogonalWeylEquiv hk).toEquiv b).val x - y)) =
      ∑ ε : Fin k → ℤˣ, TauCeti.heatKernel t (x - y) *
        ∏ j : Fin k, (((ε j : ℤ) : ℝ) ^ (η j).val * if ε j = 1 then 1 else Real.exp (c j)) from
    Finset.sum_congr rfl fun ε _ ↦ hterm ε, ← Finset.mul_sum]; congr 1
  rw [← Fintype.prod_sum (fun (j : Fin k) (u : ℤˣ) ↦
    (((u : ℤ) : ℝ) ^ (η j).val * if u = 1 then 1 else Real.exp (c j)))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← boolEquivUnitsInt.sum_comp, Fintype.sum_bool, show boolEquivUnitsInt false = 1 from rfl,
    show boolEquivUnitsInt true = -1 from rfl]
  simp only [↓reduceIte, show (-1 : ℤˣ) ≠ 1 by decide, Units.val_one, Int.cast_one, one_pow,
    one_mul, Units.val_neg, Int.cast_neg]; ring
/-- Explicit 1D Gaussian product formula for `weylEtaHeatKernel` on `orthogonalRootSystem d k`. -/
theorem weylEtaHeatKernel_orthogonal_eq_prod_gaussian {d k : ℕ} (hk : k ≤ d)
    (η : Fin k → ZMod 2) {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    weylEtaHeatKernel (orthogonalRootSystem d k) (orthogonalSignChar hk η) t x y =
      (∏ i : Fin (d - k), (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(x ⟨i.val, by omega⟩ - y ⟨i.val, by omega⟩) ^ 2 / (4 * t))) *
      ∏ j : Fin k, ((4 * Real.pi * t) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(x ⟨d - k + j.val, by omega⟩ - y ⟨d - k + j.val, by omega⟩) ^ 2 / (4 * t)) +
        (-1 : ℝ) ^ (η j).val * ((4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * Real.exp
          (-(x ⟨d - k + j.val, by omega⟩ + y ⟨d - k + j.val, by omega⟩) ^ 2 / (4 * t)))) := by
  rw [weylEtaHeatKernel_orthogonal_eq_mul_heatKernel hk η ht x y]
  have hfree : TauCeti.heatKernel t (x - y) = ∏ l : Fin d,
      (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * Real.exp (-((x - y) l) ^ 2 / (4 * t)) := by
    rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, euclidean_norm_sq,
      show ((4 * Real.pi * t) ^ (-(1 : ℝ) / 2)) ^ d = (4 * Real.pi * t) ^ (-(d : ℝ) / 2) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring]
    congr 2; rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [hfree, fin_prod_split hk, mul_assoc]; congr 1
  rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  set a := x ⟨d - k + j.val, by omega⟩; set b := y ⟨d - k + j.val, by omega⟩
  simp only [PiLp.sub_apply]
  rw [← show Real.exp (-(a - b) ^ 2 / (4 * t)) * Real.exp (-(a * b) / t) =
    Real.exp (-(a + b) ^ 2 / (4 * t)) by
      rw [← Real.exp_add]; congr 1; have := ht.ne'; field_simp; ring]; ring
/-- 1D `TauCeti.heatKernel` product formula for `weylEtaHeatKernel` on
`orthogonalRootSystem d k`. -/
theorem weylEtaHeatKernel_orthogonal_eq_prod {d k : ℕ} (hk : k ≤ d)
    (η : Fin k → ZMod 2) {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    weylEtaHeatKernel (orthogonalRootSystem d k) (orthogonalSignChar hk η) t x y =
      (∏ i : Fin (d - k), TauCeti.heatKernel t
        (EuclideanSpace.single (0 : Fin 1) (x ⟨i.val, by omega⟩ - y ⟨i.val, by omega⟩))) *
      ∏ j : Fin k, (TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1)
          (x ⟨d - k + j.val, by omega⟩ - y ⟨d - k + j.val, by omega⟩)) +
        (-1 : ℝ) ^ (η j).val * TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1)
          (x ⟨d - k + j.val, by omega⟩ + y ⟨d - k + j.val, by omega⟩))) := by
  simp_rw [heatKernel_fin_one_single]
  exact weylEtaHeatKernel_orthogonal_eq_prod_gaussian hk η ht x y
end OrthogonalRootSystem

section PlanarDihedral
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private theorem fin_two_ext {x y : E₂} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption
private theorem fin_two_inner (x y : E₂) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [euclidean_inner_eq, Fin.sum_univ_two]

/-- Planar unit vector `u(θ) = (cos θ, sin θ) ∈ ℝ^2`. -/
def planarUnitVec (θ : ℝ) : E₂ := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
theorem planarUnitVec_def (θ : ℝ) :
    planarUnitVec θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := rfl
@[simp, grind =] theorem planarUnitVec_apply_zero (θ : ℝ) : planarUnitVec θ 0 = Real.cos θ := rfl
@[simp, grind =] theorem planarUnitVec_apply_one (θ : ℝ) : planarUnitVec θ 1 = Real.sin θ := rfl
@[simp] theorem norm_planarUnitVec (θ : ℝ) : ‖planarUnitVec θ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, fin_two_inner, planarUnitVec_apply_zero, planarUnitVec_apply_one,
    show Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 by
      simpa [sq] using Real.cos_sq_add_sin_sq θ, Real.sqrt_one]
theorem planarUnitVec_ne_zero (θ : ℝ) : planarUnitVec θ ≠ 0 := fun h0 ↦ by
  have := norm_planarUnitVec θ; simp [h0] at this
@[simp, grind =] theorem inner_planarUnitVec (α β : ℝ) :
    ⟪planarUnitVec α, planarUnitVec β⟫_ℝ = Real.cos (α - β) := by
  rw [fin_two_inner, planarUnitVec_apply_zero, planarUnitVec_apply_one, planarUnitVec_apply_zero,
    planarUnitVec_apply_one, Real.cos_sub]
@[simp] theorem neg_planarUnitVec (θ : ℝ) : -planarUnitVec θ = planarUnitVec (θ + Real.pi) :=
  fin_two_ext (by simp [Real.cos_add_pi]) (by simp [Real.sin_add_pi])
theorem planarUnitVec_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    planarUnitVec (θ + (k : ℝ) * (2 * Real.pi)) = planarUnitVec θ :=
  fin_two_ext (by simp) (by simp)
theorem weylReflection_planarUnitVec (α β : ℝ) :
    weylReflection (planarUnitVec α) (planarUnitVec β) = -planarUnitVec (2 * α - β) := by
  rw [weylReflection_apply, norm_planarUnitVec, one_pow, div_one, inner_planarUnitVec]
  refine fin_two_ext ?_ ?_ <;> simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.neg_apply, planarUnitVec_apply_zero, planarUnitVec_apply_one]
  · rw [show 2 * α - β = (α + α) - β by ring, Real.cos_sub, Real.cos_sub, Real.cos_add,
      Real.sin_add]; linear_combination Real.cos β * (Real.cos_sq_add_sin_sq α).symm
  · rw [show 2 * α - β = (α + α) - β by ring, Real.cos_sub, Real.sin_sub, Real.sin_add,
      Real.cos_add]; linear_combination Real.sin β * (Real.cos_sq_add_sin_sq α).symm
theorem weylReflection_planarUnitVec_eq_add_pi (α β : ℝ) :
    weylReflection (planarUnitVec α) (planarUnitVec β) = planarUnitVec (2 * α - β + Real.pi) := by
  rw [weylReflection_planarUnitVec, neg_planarUnitVec]

/-- Counterclockwise rotation by angle `θ` on `EuclideanSpace ℝ (Fin 2)` (`det = 1`). -/
def planarRotation (θ : ℝ) : E₂ ≃ₗᵢ[ℝ] E₂ where
  toFun x := WithLp.toLp 2
    ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1]
  invFun x := WithLp.toLp 2
    ![Real.cos θ * x 0 + Real.sin θ * x 1, -Real.sin θ * x 0 + Real.cos θ * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by
    exact fin_two_ext (by dsimp; linear_combination x 0 * Real.cos_sq_add_sin_sq θ)
      (by dsimp; linear_combination x 1 * Real.cos_sq_add_sin_sq θ)
  right_inv x := by
    exact fin_two_ext (by dsimp; linear_combination x 0 * Real.cos_sq_add_sin_sq θ)
      (by dsimp; linear_combination x 1 * Real.cos_sq_add_sin_sq θ)
  norm_map' x := by
    let y : E₂ := WithLp.toLp 2
      ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1]
    change ‖y‖ = ‖x‖; rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, fin_two_inner,
      fin_two_inner]; congr 1; dsimp [y]
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ
theorem planarRotation_def (θ : ℝ) (x : E₂) : planarRotation θ x = WithLp.toLp 2
    ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1] := rfl
@[simp, grind =] theorem planarRotation_apply_zero (θ : ℝ) (x : E₂) :
    planarRotation θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := rfl
@[simp, grind =] theorem planarRotation_apply_one (θ : ℝ) (x : E₂) :
    planarRotation θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := rfl
@[simp] theorem planarRotation_zero : planarRotation 0 = 1 := by ext x i; fin_cases i <;> simp
theorem planarRotation_add (α β : ℝ) :
    planarRotation (α + β) = planarRotation α * planarRotation β := by
  ext x i; change planarRotation (α + β) x i = planarRotation α (planarRotation β x) i
  fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring
@[simp] theorem planarRotation_inv (θ : ℝ) : (planarRotation θ)⁻¹ = planarRotation (-θ) :=
  inv_eq_of_mul_eq_one_right <| by rw [← planarRotation_add, add_neg_cancel, planarRotation_zero]
theorem planarRotation_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    planarRotation (θ + (k : ℝ) * (2 * Real.pi)) = planarRotation θ := by
  ext x i; fin_cases i <;> simp
@[simp] theorem planarRotation_planarUnitVec (θ φ : ℝ) :
    planarRotation θ (planarUnitVec φ) = planarUnitVec (θ + φ) :=
  fin_two_ext (by simp [Real.cos_add]) (by simp [Real.sin_add])

/-- Orthogonal reflection across the line spanned by `planarUnitVec θ` at angle `θ`
(`= weylReflection (planarUnitVec (θ + π / 2))`, `det = -1`). -/
def planarReflection (θ : ℝ) : E₂ ≃ₗᵢ[ℝ] E₂ := weylReflection (planarUnitVec (θ + Real.pi / 2))
theorem planarReflection_def (θ : ℝ) :
    planarReflection θ = weylReflection (planarUnitVec (θ + Real.pi / 2)) := rfl
@[simp, grind =] theorem planarReflection_apply_zero (θ : ℝ) (x : E₂) :
    planarReflection θ x 0 = Real.cos (2 * θ) * x 0 + Real.sin (2 * θ) * x 1 := by
  rw [planarReflection_def, weylReflection_apply, norm_planarUnitVec, one_pow, div_one,
    fin_two_inner, Real.sin_two_mul, show Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 by
      rw [two_mul, Real.cos_add]; ring]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    planarUnitVec_apply_zero, planarUnitVec_apply_one, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]; linear_combination x 0 * (Real.cos_sq_add_sin_sq θ).symm
@[simp, grind =] theorem planarReflection_apply_one (θ : ℝ) (x : E₂) :
    planarReflection θ x 1 = Real.sin (2 * θ) * x 0 - Real.cos (2 * θ) * x 1 := by
  rw [planarReflection_def, weylReflection_apply, norm_planarUnitVec, one_pow, div_one,
    fin_two_inner, Real.sin_two_mul, show Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 by
      rw [two_mul, Real.cos_add]; ring]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    planarUnitVec_apply_zero, planarUnitVec_apply_one, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]; linear_combination x 1 * (Real.cos_sq_add_sin_sq θ).symm
theorem weylReflection_planarUnitVec_eq_planarReflection (α : ℝ) :
    weylReflection (planarUnitVec α) = planarReflection (α + Real.pi / 2) := by
  rw [planarReflection_def, show α + Real.pi / 2 + Real.pi / 2 = α + Real.pi by ring,
    ← neg_planarUnitVec, weylReflection_neg]
theorem planarReflection_add_int_mul_pi (θ : ℝ) (k : ℤ) :
    planarReflection (θ + (k : ℝ) * Real.pi) = planarReflection θ := by
  ext x i; have h : 2 * (θ + (k : ℝ) * Real.pi) = 2 * θ + (k : ℝ) * (2 * Real.pi) := by ring
  fin_cases i <;> simp [h]
@[simp] theorem planarReflection_inv (θ : ℝ) : (planarReflection θ)⁻¹ = planarReflection θ :=
  weylReflection_inv _
theorem planarReflection_mul_planarReflection (α β : ℝ) :
    planarReflection α * planarReflection β = planarRotation (2 * (α - β)) := by
  ext x i; change planarReflection α (planarReflection β x) i = planarRotation (2 * (α - β)) x i
  fin_cases i <;> simp [show 2 * (α - β) = 2 * α - 2 * β by ring, Real.cos_sub, Real.sin_sub] <;>
    ring
theorem planarRotation_mul_planarReflection (α β : ℝ) :
    planarRotation α * planarReflection β = planarReflection (β + α / 2) := by
  ext x i; change planarRotation α (planarReflection β x) i = planarReflection (β + α / 2) x i
  fin_cases i <;> simp [show 2 * (β + α / 2) = α + 2 * β by ring, Real.cos_add, Real.sin_add] <;>
    ring
theorem planarReflection_mul_planarRotation (α β : ℝ) :
    planarReflection α * planarRotation β = planarReflection (α - β / 2) := by
  ext x i; change planarReflection α (planarRotation β x) i = planarReflection (α - β / 2) x i
  fin_cases i <;> simp [show 2 * (α - β / 2) = 2 * α - β by ring, Real.cos_sub, Real.sin_sub] <;>
    ring
@[simp] theorem det_planarReflection (θ : ℝ) :
    LinearMap.det (planarReflection θ).toLinearEquiv.toLinearMap = -1 :=
  det_weylReflection (planarUnitVec_ne_zero _)
@[simp] theorem det_planarRotation (θ : ℝ) :
    LinearMap.det (planarRotation θ).toLinearEquiv.toLinearMap = 1 := by
  rw [show planarRotation θ = planarReflection (θ / 2) * planarReflection 0 by
    rw [planarReflection_mul_planarReflection]; congr 1; ring]
  change LinearMap.det ((planarReflection (θ / 2)).toLinearEquiv.toLinearMap.comp
    (planarReflection 0).toLinearEquiv.toLinearMap) = 1
  rw [LinearMap.det_comp, det_planarReflection, det_planarReflection]; norm_num

/-- Standard planar dihedral root system `I_2(m) ⊆ ℝ^2` (`∅` when `m = 0`). -/
def dihedralRootSystem (m : ℕ) : Set E₂ :=
  if m = 0 then ∅ else {v | ∃ j < 2 * m, v = planarUnitVec (Real.pi * (j : ℝ) / (m : ℝ))}
theorem dihedralRootSystem_def (m : ℕ) : dihedralRootSystem m = if m = 0 then ∅
    else {v | ∃ j < 2 * m, v = planarUnitVec (Real.pi * (j : ℝ) / (m : ℝ))} := rfl
@[simp] theorem dihedralRootSystem_zero : dihedralRootSystem 0 = ∅ := rfl
theorem dihedralRootSystem_of_one_le {m : ℕ} (hm : 1 ≤ m) : dihedralRootSystem m =
    {v | ∃ j < 2 * m, v = planarUnitVec (Real.pi * (j : ℝ) / (m : ℝ))} := by
  simp [dihedralRootSystem_def, show m ≠ 0 by omega]
@[simp, grind =] theorem mem_dihedralRootSystem_iff {m : ℕ} {v : E₂} :
    v ∈ dihedralRootSystem m ↔
      m ≠ 0 ∧ ∃ j < 2 * m, v = planarUnitVec (Real.pi * (j : ℝ) / (m : ℝ)) := by
  by_cases hm : m = 0 <;> simp [dihedralRootSystem_def, hm]
private theorem planarUnitVec_int_div_mem_dihedralRootSystem {m : ℕ} (hm : 1 ≤ m) (z : ℤ) :
    planarUnitVec (Real.pi * (z : ℝ) / (m : ℝ)) ∈ dihedralRootSystem m := by
  have hm2 : (0 : ℤ) < 2 * (m : ℤ) := by omega
  let r : ℕ := (z % (2 * (m : ℤ))).toNat
  have hr_coe : (r : ℤ) = z % (2 * (m : ℤ)) := Int.toNat_of_nonneg (Int.emod_nonneg z hm2.ne')
  have hr_lt := Int.emod_lt_of_pos z hm2
  have hz_eq : (z : ℝ) = (2 * (m : ℝ)) * ((z / (2 * (m : ℤ)) : ℤ) : ℝ) + (r : ℝ) := by
    have hdiv := (Int.mul_ediv_add_emod z (2 * (m : ℤ))).symm
    rw [← hr_coe] at hdiv; exact_mod_cast hdiv
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  exact mem_dihedralRootSystem_iff.mpr ⟨by omega, r, by omega, by
    rw [show Real.pi * (z : ℝ) / (m : ℝ) = Real.pi * (r : ℝ) / (m : ℝ) +
      ((z / (2 * (m : ℤ)) : ℤ) : ℝ) * (2 * Real.pi) by rw [hz_eq]; field_simp; ring,
      planarUnitVec_add_int_mul_two_pi]⟩
/-- For `1 ≤ m`, `dihedralRootSystem m` is a finite Euclidean root system. -/
theorem isFiniteEuclideanRootSystem_dihedralRootSystem {m : ℕ} (hm : 1 ≤ m) :
    IsFiniteEuclideanRootSystem (dihedralRootSystem m) := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  refine isFiniteEuclideanRootSystem_of_unit_roots
    ((Set.finite_range fun j : Fin (2 * m) ↦
      planarUnitVec (Real.pi * (j.val : ℝ) / (m : ℝ))).subset fun v hv ↦ by
        rcases mem_dihedralRootSystem_iff.mp hv with ⟨_, j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩)
    (fun v hv ↦ by rcases mem_dihedralRootSystem_iff.mp hv with ⟨_, _, _, rfl⟩; simp) ?_ ?_
  · intro v hv; rcases mem_dihedralRootSystem_iff.mp hv with ⟨_, j, _, rfl⟩
    rw [neg_planarUnitVec, show Real.pi * (j : ℝ) / (m : ℝ) + Real.pi =
      Real.pi * (((j : ℤ) + (m : ℤ) : ℤ) : ℝ) / (m : ℝ) by push_cast; field_simp]
    exact planarUnitVec_int_div_mem_dihedralRootSystem hm _
  · intro α hα β hβ
    rcases mem_dihedralRootSystem_iff.mp hα with ⟨_, i, _, rfl⟩
    rcases mem_dihedralRootSystem_iff.mp hβ with ⟨_, j, _, rfl⟩
    rw [weylReflection_planarUnitVec_eq_add_pi,
      show 2 * (Real.pi * (i : ℝ) / (m : ℝ)) - Real.pi * (j : ℝ) / (m : ℝ) + Real.pi =
        Real.pi * ((2 * (i : ℤ) - (j : ℤ) + (m : ℤ) : ℤ) : ℝ) / (m : ℝ) by push_cast; field_simp]
    exact planarUnitVec_int_div_mem_dihedralRootSystem hm _

/-- Symmetry-axis separating vector `dihedralAxisVec m` (`u(π / (2m))` for `m` even,
`u(0) = (1, 0)` for `m` odd). -/
def dihedralAxisVec (m : ℕ) : E₂ :=
  if Even m then planarUnitVec (Real.pi / (2 * (m : ℝ))) else planarUnitVec 0
theorem dihedralAxisVec_def (m : ℕ) : dihedralAxisVec m =
    if Even m then planarUnitVec (Real.pi / (2 * (m : ℝ))) else planarUnitVec 0 := rfl
private theorem dihedralAxisVec_of_even {m : ℕ} (h : Even m) :
    dihedralAxisVec m = planarUnitVec (Real.pi / (2 * (m : ℝ))) := by
  simp [dihedralAxisVec_def, h]
private theorem dihedralAxisVec_of_not_even {m : ℕ} (h : ¬ Even m) :
    dihedralAxisVec m = planarUnitVec 0 := by simp [dihedralAxisVec_def, h]
@[simp] theorem norm_dihedralAxisVec (m : ℕ) : ‖dihedralAxisVec m‖ = 1 := by
  rw [dihedralAxisVec_def]; split_ifs <;> exact norm_planarUnitVec _
theorem dihedralAxisVec_notMem_weylWallUnion {m : ℕ} (hm : 1 ≤ m) :
    dihedralAxisVec m ∉ weylWallUnion (dihedralRootSystem m) := by
  rw [mem_weylWallUnion_iff]; rintro ⟨v, hv, h0⟩
  rcases mem_dihedralRootSystem_iff.mp hv with ⟨_, j, _, rfl⟩
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  by_cases heven : Even m
  · rw [dihedralAxisVec_of_even heven, inner_planarUnitVec, Real.cos_eq_zero_iff] at h0
    rcases h0 with ⟨k, hk⟩; rcases heven with ⟨r, rfl⟩
    have hlin : (1 : ℝ) - 2 * (j : ℝ) = (2 * (k : ℝ) + 1) * ((r + r : ℕ) : ℝ) := by
      have : ((r + r : ℕ) : ℝ) ≠ 0 := hm0; field_simp at hk ⊢; nlinarith
    have hint : 1 - 2 * (j : ℤ) = 2 * ((2 * k + 1) * (r : ℤ)) := mod_cast (by
      push_cast at hlin; linarith : (1 : ℝ) - 2 * (j : ℝ) = 2 * ((2 * (k : ℝ) + 1) * (r : ℝ)))
    omega
  · rw [dihedralAxisVec_of_not_even heven, inner_planarUnitVec, zero_sub, Real.cos_neg,
      Real.cos_eq_zero_iff] at h0
    rcases h0 with ⟨k, hk⟩; rcases Nat.not_even_iff_odd.mp heven with ⟨r, rfl⟩
    have hlin : 2 * (j : ℝ) = (2 * (k : ℝ) + 1) * ((2 * r + 1 : ℕ) : ℝ) := by
      have : ((2 * r + 1 : ℕ) : ℝ) ≠ 0 := hm0; field_simp at hk ⊢; nlinarith
    have hint : 2 * (j : ℤ) = 2 * (2 * k * (r : ℤ) + k + (r : ℤ)) + 1 := mod_cast (by
      push_cast at hlin; linarith :
        2 * (j : ℝ) = 2 * (2 * (k : ℝ) * (r : ℝ) + (k : ℝ) + (r : ℝ)) + 1)
    omega
/-- First distinguished simple root `v₁` of `dihedralRootSystem m` (`dihedralAxisVec m`). -/
def dihedralSimpleRoot1 (m : ℕ) : E₂ :=
  if m = 1 then WithLp.toLp 2 ![1, 0] else if Even m then WithLp.toLp 2 ![0, 1]
  else WithLp.toLp 2 ![Real.sin (Real.pi / (2 * (m : ℝ))), Real.cos (Real.pi / (2 * (m : ℝ)))]
/-- Second distinguished simple root `v₂` of `dihedralRootSystem m` (`m ≥ 2`). -/
def dihedralSimpleRoot2 (m : ℕ) : E₂ :=
  if Even m then WithLp.toLp 2 ![Real.sin (Real.pi / (m : ℝ)), -Real.cos (Real.pi / (m : ℝ))]
  else WithLp.toLp 2 ![Real.sin (Real.pi / (2 * (m : ℝ))), -Real.cos (Real.pi / (2 * (m : ℝ)))]
/-- Distinguished fundamental open Weyl chamber of `dihedralRootSystem m`. -/
def dihedralChamber (m : ℕ) : Set E₂ := weylChamber (dihedralRootSystem m) (dihedralAxisVec m)
theorem dihedralChamber_def (m : ℕ) :
    dihedralChamber m = weylChamber (dihedralRootSystem m) (dihedralAxisVec m) := rfl
private theorem span_singleton_orth {v w : E₂} (hvw : ⟪v, w⟫_ℝ = 0)
    {z : E₂} (hz : z ∈ Submodule.span NNReal {v}) : ⟪z, w⟫_ℝ = 0 := by
  induction hz using Submodule.span_induction with
  | mem y hy => rw [Set.mem_singleton_iff.mp hy]; exact hvw
  | zero => simp
  | add _ _ _ _ ih1 ih2 => rw [inner_add_left, ih1, ih2, add_zero]
  | smul r _ _ ih => rw [NNReal.smul_def, real_inner_smul_left, ih, mul_zero]
private theorem pair_eq_weylSimpleRoots_of_det_pos {R : Set E₂}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ v₁ v₂ : E₂} (hx₀ : x₀ ∉ weylWallUnion R)
    (hv₁ : v₁ ∈ posRoots R x₀) (hv₂ : v₂ ∈ posRoots R x₀) (hdet : 0 < v₁ 1 * v₂ 0 - v₁ 0 * v₂ 1)
    (hcone : ∀ u ∈ posRoots R x₀, 0 ≤ -u 0 * v₂ 1 + u 1 * v₂ 0 ∧ 0 ≤ u 0 * v₁ 1 - u 1 * v₁ 0) :
    weylSimpleRoots R x₀ = {v₁, v₂} := by
  symm; rw [eq_weylSimpleRoots_iff hR hx₀]
  refine ⟨fun u hu ↦ by rcases hu with rfl | rfl <;> assumption, fun u hu ↦ ?_,
    fun S' hS' hspan' ↦ Subset.antisymm hS' fun u hu ↦ ?_⟩
  · set D := v₁ 1 * v₂ 0 - v₁ 0 * v₂ 1
    have hinv : (v₁ 1 * v₂ 0 - v₁ 0 * v₂ 1) * D⁻¹ = 1 := mul_inv_cancel₀ hdet.ne'
    obtain ⟨ha_num, hb_num⟩ := hcone u hu
    let a : ℝ := (-u 0 * v₂ 1 + u 1 * v₂ 0) / D; let b : ℝ := (u 0 * v₁ 1 - u 1 * v₁ 0) / D
    rw [show u = (⟨a, div_nonneg ha_num hdet.le⟩ : ℝ≥0) • v₁ +
        (⟨b, div_nonneg hb_num hdet.le⟩ : ℝ≥0) • v₂ from fin_two_ext
      (by simp [a, b, div_eq_mul_inv]; linear_combination u 0 * hinv.symm)
      (by simp [a, b, div_eq_mul_inv]; linear_combination u 1 * hinv.symm)]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
  · rcases hu with rfl | rfl
    · by_contra hv₁S'
      have h0 := span_singleton_orth (w := WithLp.toLp 2 ![-v₂ 1, v₂ 0])
        (by rw [fin_two_inner]; dsimp; ring) (Submodule.span_mono
          (fun y hy ↦ (hS' hy).resolve_left fun h ↦ hv₁S' (h ▸ hy)) (hspan' hv₁))
      rw [fin_two_inner] at h0; dsimp at h0; linarith
    · by_contra hv₂S'
      have h0 := span_singleton_orth (w := WithLp.toLp 2 ![v₁ 1, -v₁ 0])
        (by rw [fin_two_inner]; dsimp; ring) (Submodule.span_mono
          (fun y hy ↦ (hS' hy).resolve_right fun h ↦ hv₂S' (h ▸ hy)) (hspan' hv₂))
      rw [fin_two_inner] at h0; dsimp at h0; linarith
theorem weylSimpleRoots_dihedralRootSystem_one :
    weylSimpleRoots (dihedralRootSystem 1) (dihedralAxisVec 1) = {dihedralSimpleRoot1 1} := by
  have hpos : posRoots (dihedralRootSystem 1) (dihedralAxisVec 1) = {dihedralSimpleRoot1 1} := by
    ext v; simp only [mem_posRoots_iff, mem_dihedralRootSystem_iff, Nat.mul_one,
      dihedralAxisVec_def, show ¬ Even 1 by decide, ↓reduceIte, Set.mem_singleton_iff,
      dihedralSimpleRoot1]
    refine ⟨fun ⟨⟨_, j, hj, hv⟩, hinner⟩ ↦ ?_, fun hv ↦ ?_⟩
    · subst hv; interval_cases j; exacts [fin_two_ext (by simp) (by simp),
        by simp [inner_planarUnitVec] at hinner; linarith]
    · subst hv; rw [show (WithLp.toLp 2 ![1, 0] : E₂) =
        planarUnitVec (Real.pi * ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) from
        fin_two_ext (by simp) (by simp)]; exact ⟨⟨by decide, 0, by omega, rfl⟩, by simp⟩
  ext v; simp only [mem_weylSimpleRoots_iff, hpos, Set.mem_singleton_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩; subst h
  rw [Set.sdiff_self, Submodule.span_empty, Submodule.mem_bot]; intro h0
  have := congr_fun (congr_arg WithLp.ofLp h0) 0; simp [dihedralSimpleRoot1] at this
private theorem planarUnitVec_shift_two_m {m : ℕ} (hm0 : (0 : ℝ) < m) (j : ℕ)
    (P : Prop) [Decidable P] :
    let k : ℤ := if P then (j : ℤ) else (j : ℤ) - 2 * (m : ℤ)
    planarUnitVec (Real.pi * (j : ℝ) / (m : ℝ)) =
      planarUnitVec (Real.pi * (k : ℝ) / (m : ℝ)) := by
  intro k; by_cases hP : P <;> [simp [k, hP]; skip]; have := hm0.ne'
  rw [show Real.pi * (j : ℝ) / (m : ℝ) = Real.pi * (k : ℝ) / (m : ℝ) +
    ((1 : ℤ) : ℝ) * (2 * Real.pi) by simp only [k, hP, ↓reduceIte]; push_cast; field_simp; ring,
    planarUnitVec_add_int_mul_two_pi]
private theorem not_cos_pos_of_Icc {θ : ℝ} (h1 : -(3 * Real.pi / 2) ≤ θ)
    (h2 : θ ≤ -(Real.pi / 2)) (hc : 0 < Real.cos θ) : False := by
  have h := Real.cos_nonneg_of_mem_Icc (x := θ + Real.pi) ⟨by linarith, by linarith⟩
  rw [Real.cos_add_pi] at h; linarith
/-- For `2 ≤ m`, `weylSimpleRoots (dihedralRootSystem m) (dihedralAxisVec m)` is
`{dihedralSimpleRoot1 m, dihedralSimpleRoot2 m}`. -/
theorem weylSimpleRoots_dihedralRootSystem_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    weylSimpleRoots (dihedralRootSystem m) (dihedralAxisVec m) =
      {dihedralSimpleRoot1 m, dihedralSimpleRoot2 m} := by
  have hm1 : 1 ≤ m := by omega
  have hm_ne1 : m ≠ 1 := by omega
  have hm0 : (0 : ℝ) < m := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := hm0.ne'
  let θ₀ : ℝ := if Even m then Real.pi / (2 * (m : ℝ)) else 0
  let α : ℝ := θ₀ + Real.pi / 2 - Real.pi / (2 * (m : ℝ))
  let β : ℝ := θ₀ - Real.pi / 2 + Real.pi / (2 * (m : ℝ))
  have hx₀_eq : dihedralAxisVec m = planarUnitVec θ₀ := by
    simp only [dihedralAxisVec_def, θ₀]; split_ifs <;> rfl
  have hroots : (dihedralSimpleRoot1 m = planarUnitVec α ∧ planarUnitVec α ∈ dihedralRootSystem m) ∧
      (dihedralSimpleRoot2 m = planarUnitVec β ∧ planarUnitVec β ∈ dihedralRootSystem m) := by
    by_cases hev : Even m
    · rcases hev with ⟨r, hr⟩; have hev' : Even m := ⟨r, hr⟩
      have hm_eq : (m : ℝ) = 2 * (r : ℝ) := by subst hr; push_cast; ring
      have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      have hα : α = Real.pi / 2 := by simp only [α, θ₀, hev', ↓reduceIte]; ring
      have hβ : β = Real.pi / (m : ℝ) - Real.pi / 2 := by
        simp only [β, θ₀, hev', ↓reduceIte]; field_simp; ring
      refine ⟨⟨fin_two_ext (by simp [dihedralSimpleRoot1, hm_ne1, hev', hα])
          (by simp [dihedralSimpleRoot1, hm_ne1, hev', hα]), ?_⟩,
        ⟨fin_two_ext (by simp [dihedralSimpleRoot2, hev', hβ, Real.cos_sub_pi_div_two])
          (by simp [dihedralSimpleRoot2, hev', hβ, Real.sin_sub_pi_div_two]), ?_⟩⟩
      · rw [hα, show Real.pi / 2 = Real.pi * ((r : ℤ) : ℝ) / (m : ℝ) by
          push_cast; rw [hm_eq]; field_simp]
        exact planarUnitVec_int_div_mem_dihedralRootSystem hm1 r
      · rw [hβ, show Real.pi / (m : ℝ) - Real.pi / 2 =
          Real.pi * ((1 - (r : ℤ) : ℤ) : ℝ) / (m : ℝ) by push_cast; rw [hm_eq]; field_simp]
        exact planarUnitVec_int_div_mem_dihedralRootSystem hm1 (1 - r)
    · rcases Nat.not_even_iff_odd.mp hev with ⟨r, hr⟩
      have hm_eq : (m : ℝ) = 2 * (r : ℝ) + 1 := by subst hr; push_cast; ring
      have hα : α = Real.pi / 2 - Real.pi / (2 * (m : ℝ)) := by simp [α, θ₀, hev]
      have hβ : β = Real.pi / (2 * (m : ℝ)) - Real.pi / 2 := by simp [β, θ₀, hev]; ring
      refine ⟨⟨fin_two_ext (by simp [dihedralSimpleRoot1, hm_ne1, hev, hα, Real.cos_pi_div_two_sub])
          (by simp [dihedralSimpleRoot1, hm_ne1, hev, hα, Real.sin_pi_div_two_sub]), ?_⟩,
        ⟨fin_two_ext (by simp [dihedralSimpleRoot2, hev, hβ, Real.cos_sub_pi_div_two])
          (by simp [dihedralSimpleRoot2, hev, hβ, Real.sin_sub_pi_div_two]), ?_⟩⟩
      · rw [hα, show Real.pi / 2 - Real.pi / (2 * (m : ℝ)) = Real.pi * ((r : ℤ) : ℝ) / (m : ℝ) by
          push_cast; rw [hm_eq]; field_simp; ring]
        exact planarUnitVec_int_div_mem_dihedralRootSystem hm1 r
      · rw [hβ, show Real.pi / (2 * (m : ℝ)) - Real.pi / 2 =
          Real.pi * ((-(r : ℤ) : ℤ) : ℝ) / (m : ℝ) by push_cast; rw [hm_eq]; field_simp; ring]
        exact planarUnitVec_int_div_mem_dihedralRootSystem hm1 (-r)
  obtain ⟨⟨hv₁_eq, hv₁_R⟩, ⟨hv₂_eq, hv₂_R⟩⟩ := hroots
  have hsin2 : 0 < Real.sin (Real.pi / (2 * (m : ℝ))) := Real.sin_pos_of_pos_of_lt_pi
    (by positivity) (div_lt_self Real.pi_pos (by have : (2 : ℝ) ≤ m := mod_cast hm; linarith))
  refine pair_eq_weylSimpleRoots_of_det_pos (isFiniteEuclideanRootSystem_dihedralRootSystem hm1)
    (dihedralAxisVec_notMem_weylWallUnion hm1) ?_ ?_ ?_ ?_
  · rw [hv₁_eq, hx₀_eq, mem_posRoots_iff, inner_planarUnitVec,
      show α - θ₀ = Real.pi / 2 - Real.pi / (2 * (m : ℝ)) by dsimp [α]; ring,
      Real.cos_pi_div_two_sub]; exact ⟨hv₁_R, hsin2⟩
  · rw [hv₂_eq, hx₀_eq, mem_posRoots_iff, inner_planarUnitVec,
      show β - θ₀ = -(Real.pi / 2 - Real.pi / (2 * (m : ℝ))) by dsimp [β]; ring,
      Real.cos_neg, Real.cos_pi_div_two_sub]; exact ⟨hv₂_R, hsin2⟩
  · rw [hv₁_eq, hv₂_eq, planarUnitVec_apply_zero, planarUnitVec_apply_one,
      planarUnitVec_apply_zero, planarUnitVec_apply_one, ← Real.sin_sub,
      show α - β = Real.pi - Real.pi / (m : ℝ) by dsimp [α, β]; field_simp; ring, Real.sin_pi_sub]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (div_lt_self Real.pi_pos (mod_cast (by omega : 1 < m)))
  · rintro u ⟨hu, hpos⟩; rcases mem_dihedralRootSystem_iff.mp hu with ⟨_, j, hj, rfl⟩
    let s : ℤ := if 2 * j ≤ m then (j : ℤ) else (j : ℤ) - 2 * (m : ℤ)
    let N : ℤ := if Even m then 2 * s - 1 else 2 * s
    rw [planarUnitVec_shift_two_m hm0 j (2 * j ≤ m)] at hpos ⊢
    have hφ : Real.pi * (s : ℝ) / (m : ℝ) - θ₀ = (N : ℝ) * (Real.pi / (2 * (m : ℝ))) := by
      dsimp [N, θ₀]; split_ifs
      · push_cast; field_simp
      · push_cast; field_simp; ring
    have hN_gt : -3 * (m : ℝ) ≤ (N : ℝ) := mod_cast (by dsimp [N, s]; split_ifs <;> omega :
      -3 * (m : ℤ) ≤ N)
    have hN_hi : (N : ℝ) ≤ (m : ℝ) - 1 := mod_cast (by
      by_cases hev : Even m
      · rcases hev with ⟨r, hr⟩; have h : Even m := ⟨r, hr⟩
        simp only [N, s, h, ↓reduceIte]; split_ifs <;> omega
      · rcases Nat.not_even_iff_odd.mp hev with ⟨r, hr⟩
        simp only [N, s, hev, ↓reduceIte]; split_ifs <;> omega : N ≤ (m : ℤ) - 1)
    have hN_lo : -(m : ℝ) + 1 ≤ (N : ℝ) := mod_cast (by
      by_contra! hlt; have hle : (N : ℝ) ≤ -(m : ℝ) := mod_cast (by omega : N ≤ -(m : ℤ))
      rw [hx₀_eq, inner_planarUnitVec, hφ] at hpos
      exact not_cos_pos_of_Icc (by field_simp; nlinarith [Real.pi_pos])
        (by field_simp; nlinarith [Real.pi_pos]) hpos : -(m : ℤ) + 1 ≤ N)
    rw [hv₁_eq, hv₂_eq]; simp only [planarUnitVec_apply_zero, planarUnitVec_apply_one]
    rw [show -Real.cos (Real.pi * (s : ℝ) / (m : ℝ)) * Real.sin β +
        Real.sin (Real.pi * (s : ℝ) / (m : ℝ)) * Real.cos β =
        Real.cos ((1 - (N : ℝ)) * (Real.pi / (2 * (m : ℝ)))) by
          rw [show -Real.cos (Real.pi * (s : ℝ) / (m : ℝ)) * Real.sin β +
              Real.sin (Real.pi * (s : ℝ) / (m : ℝ)) * Real.cos β =
              Real.sin (Real.pi * (s : ℝ) / (m : ℝ) - β) by
                rw [Real.sin_sub (Real.pi * (s : ℝ) / (m : ℝ)) β]; ring,
            show Real.pi * (s : ℝ) / (m : ℝ) - β =
              Real.pi / 2 - (1 - (N : ℝ)) * (Real.pi / (2 * (m : ℝ))) by
              dsimp [β]; linear_combination hφ,
            Real.sin_pi_div_two_sub],
      show Real.cos (Real.pi * (s : ℝ) / (m : ℝ)) * Real.sin α -
        Real.sin (Real.pi * (s : ℝ) / (m : ℝ)) * Real.cos α =
        Real.cos (((N : ℝ) + 1) * (Real.pi / (2 * (m : ℝ)))) by
          rw [show Real.cos (Real.pi * (s : ℝ) / (m : ℝ)) * Real.sin α -
              Real.sin (Real.pi * (s : ℝ) / (m : ℝ)) * Real.cos α =
              Real.sin (α - Real.pi * (s : ℝ) / (m : ℝ)) by
                rw [Real.sin_sub α (Real.pi * (s : ℝ) / (m : ℝ))]; ring,
            show α - Real.pi * (s : ℝ) / (m : ℝ) =
              Real.pi / 2 - ((N : ℝ) + 1) * (Real.pi / (2 * (m : ℝ))) by
              dsimp [α]; linear_combination -hφ,
            Real.sin_pi_div_two_sub]]
    refine ⟨Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩, Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩⟩ <;>
      (field_simp; nlinarith [Real.pi_pos])
theorem mem_dihedralChamber_even_iff {m : ℕ} (hm : 2 ≤ m) (heven : Even m) {x : E₂} :
    x ∈ dihedralChamber m ↔
      0 < x 1 ∧ 0 < x 0 * Real.sin (Real.pi / (m : ℝ)) - x 1 * Real.cos (Real.pi / (m : ℝ)) := by
  have hm1 : 1 ≤ m := by omega
  rw [dihedralChamber_def, mem_weylChamber_iff_weylSimpleRoots
    (isFiniteEuclideanRootSystem_dihedralRootSystem hm1)
    (dihedralAxisVec_notMem_weylWallUnion hm1), weylSimpleRoots_dihedralRootSystem_of_two_le hm]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    fin_two_inner, dihedralSimpleRoot1, dihedralSimpleRoot2, show m ≠ 1 by omega, heven,
    ↓reduceIte]; dsimp; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
theorem mem_dihedralChamber_odd_iff {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {x : E₂} :
    x ∈ dihedralChamber m ↔ |x 1| * Real.cos (Real.pi / (2 * (m : ℝ))) <
      x 0 * Real.sin (Real.pi / (2 * (m : ℝ))) := by
  have hm1 : 1 ≤ m := by omega
  have hneven : ¬ Even m := Nat.not_even_iff_odd.mpr hodd
  rw [dihedralChamber_def, mem_weylChamber_iff_weylSimpleRoots
    (isFiniteEuclideanRootSystem_dihedralRootSystem hm1)
    (dihedralAxisVec_notMem_weylWallUnion hm1),
    weylSimpleRoots_dihedralRootSystem_of_two_le (by omega)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    fin_two_inner, dihedralSimpleRoot1, dihedralSimpleRoot2, show m ≠ 1 by omega, hneven,
    ↓reduceIte]; dsimp
  have hm3 : (3 : ℝ) ≤ m := mod_cast hm
  have hc : 0 < Real.cos (Real.pi / (2 * (m : ℝ))) := Real.cos_pos_of_mem_Ioo
    ⟨by field_simp; nlinarith [Real.pi_pos], by field_simp; nlinarith [Real.pi_pos]⟩
  set c := Real.cos (Real.pi / (2 * (m : ℝ))); set s := Real.sin (Real.pi / (2 * (m : ℝ)))
  rw [show |x 1| * c < x 0 * s ↔ -(x 0 * s) < x 1 * c ∧ x 1 * c < x 0 * s by
    rw [← abs_of_pos hc, ← abs_mul, abs_lt, abs_of_pos hc]]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
@[simp, grind =] theorem mem_dihedralChamber_one_iff {x : E₂} :
    x ∈ dihedralChamber 1 ↔ 0 < x 0 := by
  rw [dihedralChamber_def, mem_weylChamber_iff_weylSimpleRoots
    (isFiniteEuclideanRootSystem_dihedralRootSystem le_rfl)
    (dihedralAxisVec_notMem_weylWallUnion le_rfl), weylSimpleRoots_dihedralRootSystem_one]
  simp [fin_two_inner, dihedralSimpleRoot1]
@[simp, grind =] theorem mem_dihedralChamber_two_iff {x : E₂} :
    x ∈ dihedralChamber 2 ↔ 0 < x 0 ∧ 0 < x 1 := by
  rw [mem_dihedralChamber_even_iff (by decide) (by decide)]; simp [and_comm]
@[simp, grind =] theorem mem_dihedralChamber_three_iff {x : E₂} :
    x ∈ dihedralChamber 3 ↔ |x 1| < (Real.sqrt 3)⁻¹ * x 0 := by
  rw [mem_dihedralChamber_odd_iff (by decide) (by decide),
    show Real.pi / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 6 by push_cast; ring,
    Real.cos_pi_div_six, Real.sin_pi_div_six]
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact ⟨fun h ↦ by rw [inv_mul_eq_div, lt_div_iff₀ hs3]; linarith,
    fun h ↦ by rw [inv_mul_eq_div, lt_div_iff₀ hs3] at h; linarith⟩
@[simp, grind =] theorem mem_dihedralChamber_four_iff {x : E₂} :
    x ∈ dihedralChamber 4 ↔ 0 < x 1 ∧ x 1 < x 0 := by
  rw [mem_dihedralChamber_even_iff (by decide) (by decide),
    show Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 4 by push_cast; rfl,
    Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hs2 : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith [mul_pos (sub_pos.mpr h) hs2]⟩
theorem smul_planarUnitVec_mem_dihedralChamber_even_iff {m : ℕ} (hm : 2 ≤ m) (heven : Even m)
    {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    ρ • planarUnitVec θ ∈ dihedralChamber m ↔ 0 < θ ∧ θ < Real.pi / (m : ℝ) := by
  rw [mem_dihedralChamber_even_iff hm heven]
  simp only [PiLp.smul_apply, smul_eq_mul, planarUnitVec_apply_zero, planarUnitVec_apply_one]
  rw [show ρ * Real.cos θ * Real.sin (Real.pi / (m : ℝ)) -
      ρ * Real.sin θ * Real.cos (Real.pi / (m : ℝ)) =
      ρ * Real.sin (Real.pi / (m : ℝ) - θ) by rw [Real.sin_sub]; ring,
    mul_pos_iff_of_pos_left hρ, mul_pos_iff_of_pos_left hρ]
  have hpi_div_lt : Real.pi / (m : ℝ) < Real.pi :=
    div_lt_self Real.pi_pos (mod_cast (by omega : 1 < m))
  refine ⟨fun ⟨hsin1, hsin2⟩ ↦ ?_, fun ⟨h0, hlt⟩ ↦ ⟨Real.sin_pos_of_pos_of_lt_pi h0
    (hlt.trans hpi_div_lt), Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) (by linarith)⟩⟩
  have hθ_pos : 0 < θ := by
    by_contra! hle; rcases hle.eq_or_lt with rfl | hneg <;> [simp at hsin1; skip]
    linarith [Real.sin_neg θ ▸ Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -θ)
      (by linarith [hθ.1])]
  have hθ_lt_pi : θ < Real.pi := hθ.2.lt_of_ne fun heq ↦ by subst heq; simp at hsin1
  refine ⟨hθ_pos, ?_⟩; by_contra! hge; rcases hge.eq_or_lt with heq | hgt
  · rw [heq, sub_self, Real.sin_zero] at hsin2; exact lt_irrefl 0 hsin2
  · have hns := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < θ - Real.pi / (m : ℝ))
      (by linarith [(by positivity : 0 < Real.pi / (m : ℝ))])
    rw [show Real.pi / (m : ℝ) - θ = -(θ - Real.pi / (m : ℝ)) by ring, Real.sin_neg] at hsin2
    linarith
private theorem abs_sin_eq_sin_abs_of_le_pi {θ : ℝ} (h1 : -Real.pi ≤ θ) (h2 : θ ≤ Real.pi) :
    |Real.sin θ| = Real.sin |θ| := by
  rcases le_or_gt 0 θ with h0 | h0
  · rw [abs_of_nonneg h0]; exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 h2)
  · rw [abs_of_neg h0, show Real.sin θ = -Real.sin (-θ) by rw [Real.sin_neg, neg_neg], abs_neg]
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
theorem smul_planarUnitVec_mem_dihedralChamber_odd_iff {m : ℕ} (_hm : 1 ≤ m) (hodd : Odd m)
    {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    ρ • planarUnitVec θ ∈ dihedralChamber m ↔ |θ| < Real.pi / (2 * (m : ℝ)) := by
  have hθ_ne_pi (hc : 0 < Real.cos θ) : |θ| < Real.pi := by
    rcases le_or_gt 0 θ with h0 | h0
    · rw [abs_of_nonneg h0]; exact hθ.2.lt_of_ne fun heq ↦ by subst heq; norm_num at hc
    · rw [abs_of_neg h0]; linarith [hθ.1]
  by_cases hm1 : m = 1
  · subst hm1; simp only [mem_dihedralChamber_one_iff, PiLp.smul_apply, smul_eq_mul,
      planarUnitVec_apply_zero, mul_pos_iff_of_pos_left hρ, Nat.cast_one, mul_one]
    refine ⟨fun hcos ↦ ?_, fun habs ↦ Real.cos_pos_of_mem_Ioo (abs_lt.mp habs)⟩
    by_contra! hge; have := hθ_ne_pi hcos
    linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos]),
      Real.cos_abs θ ▸ hcos]
  · have hm3 : 3 ≤ m := by rcases hodd with ⟨r, rfl⟩; omega
    rw [mem_dihedralChamber_odd_iff hm3 hodd]; simp only [PiLp.smul_apply, smul_eq_mul,
      planarUnitVec_apply_zero, planarUnitVec_apply_one, abs_mul, abs_of_pos hρ]
    set ψ := Real.pi / (2 * (m : ℝ)); have hm3' : (3 : ℝ) ≤ m := mod_cast hm3
    have hψ_pos : 0 < ψ := by positivity
    have hψ_lt : ψ < Real.pi / 2 := by dsimp [ψ]; field_simp; nlinarith [Real.pi_pos]
    have hsinψ : 0 < Real.sin ψ :=
      Real.sin_pos_of_pos_of_lt_pi hψ_pos (by linarith [Real.pi_pos])
    have hsin_abs := abs_sin_eq_sin_abs_of_le_pi hθ.1.le hθ.2
    have hcos_abs : Real.cos θ = Real.cos |θ| := (Real.cos_abs θ).symm
    refine ⟨fun hineq ↦ ?_, fun habs ↦ ?_⟩
    · have hcpos : 0 < Real.cos θ := by
        have hle := lt_of_le_of_lt (mul_nonneg (by positivity : 0 ≤ ρ * |Real.sin θ|)
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hψ_lt⟩).le) hineq
        nlinarith [mul_pos hρ hsinψ]
      have habs_lt := hθ_ne_pi hcpos; rw [hsin_abs, hcos_abs] at hineq
      have hsin_sub : Real.sin (|θ| - ψ) < 0 := by
        nlinarith [(by rw [Real.sin_sub]; linarith : ρ * Real.sin (|θ| - ψ) < 0)]
      by_contra! hge; rcases hge.eq_or_lt with heq | hgt
      · rw [heq, sub_self, Real.sin_zero] at hsin_sub; exact lt_irrefl 0 hsin_sub
      · linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < |θ| - ψ) (by linarith)]
    · have hpos_sin := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < ψ - |θ|)
        (by linarith [abs_nonneg θ, Real.pi_pos])
      rw [Real.sin_sub] at hpos_sin; rw [hsin_abs, hcos_abs]; nlinarith [mul_pos hρ hpos_sin]

private def modFin {m : ℕ} (hm : 1 ≤ m) (z : ℤ) : Fin m :=
  ⟨(z % (m : ℤ)).toNat, by
    have hm0 : (0 : ℤ) < m := by omega
    have := Int.emod_nonneg z hm0.ne'; have := Int.emod_lt_of_pos z hm0; omega⟩
private theorem int_cast_modFin {m : ℕ} (hm : 1 ≤ m) (z : ℤ) :
    (z : ℝ) = (m : ℝ) * ((z / (m : ℤ) : ℤ) : ℝ) + ((modFin hm z : Fin m) : ℝ) := by
  have hm0 : (0 : ℤ) < m := by omega
  have hdiv := (Int.mul_ediv_add_emod z (m : ℤ)).symm
  rw [← Int.toNat_of_nonneg (Int.emod_nonneg z hm0.ne')] at hdiv; exact_mod_cast hdiv
private theorem planarRotation_int_eq_modFin {m : ℕ} (hm : 1 ≤ m) (z : ℤ) :
    planarRotation (2 * Real.pi * (z : ℝ) / (m : ℝ)) =
      planarRotation (2 * Real.pi * ((modFin hm z : Fin m) : ℝ) / (m : ℝ)) := by
  have : (m : ℝ) ≠ 0 := by positivity
  rw [show 2 * Real.pi * (z : ℝ) / (m : ℝ) = 2 * Real.pi * ((modFin hm z : Fin m) : ℝ) / (m : ℝ) +
      ((z / (m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by rw [int_cast_modFin hm z]; field_simp; ring,
    planarRotation_add_int_mul_two_pi]
private theorem planarReflection_int_eq_modFin {m : ℕ} (hm : 1 ≤ m) (z : ℤ) :
    planarReflection (Real.pi * (z : ℝ) / (m : ℝ) + Real.pi / 2) =
      planarReflection (Real.pi * ((modFin hm z : Fin m) : ℝ) / (m : ℝ) + Real.pi / 2) := by
  have : (m : ℝ) ≠ 0 := by positivity
  rw [show Real.pi * (z : ℝ) / (m : ℝ) + Real.pi / 2 =
      (Real.pi * ((modFin hm z : Fin m) : ℝ) / (m : ℝ) + Real.pi / 2) +
        ((z / (m : ℤ) : ℤ) : ℝ) * Real.pi by rw [int_cast_modFin hm z]; field_simp; ring,
    planarReflection_add_int_mul_pi]
private def dihedralElem (m : ℕ) : Bool × Fin m → E₂ ≃ₗᵢ[ℝ] E₂
  | (false, k) => planarRotation (2 * Real.pi * (k : ℝ) / (m : ℝ))
  | (true, k) => planarReflection (Real.pi * (k : ℝ) / (m : ℝ) + Real.pi / 2)
private theorem dihedralElem_mul {m : ℕ} (hm : 1 ≤ m) (b₁ b₂ : Bool) (i j : Fin m) :
    dihedralElem m (b₁, i) * dihedralElem m (b₂, j) = dihedralElem m (bne b₁ b₂,
      modFin hm (if b₁ then (i.val : ℤ) - (j.val : ℤ) else (i.val : ℤ) + (j.val : ℤ))) := by
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  cases b₁ <;> cases b₂
  · change planarRotation _ * planarRotation _ = planarRotation _
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← planarRotation_add, ← planarRotation_int_eq_modFin hm ((i.val : ℤ) + (j.val : ℤ))]
    congr 1; push_cast; ring
  · change planarRotation _ * planarReflection _ = planarReflection _
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [planarRotation_mul_planarReflection,
      ← planarReflection_int_eq_modFin hm ((i.val : ℤ) + (j.val : ℤ))]
    congr 1; push_cast; ring
  · change planarReflection _ * planarRotation _ = planarReflection _
    simp only [↓reduceIte]
    rw [planarReflection_mul_planarRotation,
      ← planarReflection_int_eq_modFin hm ((i.val : ℤ) - (j.val : ℤ))]
    congr 1; push_cast; ring
  · change planarReflection _ * planarReflection _ = planarRotation _
    simp only [↓reduceIte]
    rw [planarReflection_mul_planarReflection,
      ← planarRotation_int_eq_modFin hm ((i.val : ℤ) - (j.val : ℤ))]
    congr 1; push_cast; ring
theorem planarReflection_mem_weylGroup_dihedral {m : ℕ} (hm : 1 ≤ m) (k : Fin m) :
    planarReflection (Real.pi * (k : ℝ) / (m : ℝ) + Real.pi / 2) ∈
      weylGroup (dihedralRootSystem m) := by
  rw [← weylReflection_planarUnitVec_eq_planarReflection]
  exact weylReflection_mem_weylGroup
    (mem_dihedralRootSystem_iff.mpr ⟨by omega, k.val, by omega, rfl⟩)
theorem planarRotation_mem_weylGroup_dihedral {m : ℕ} (hm : 1 ≤ m) (k : Fin m) :
    planarRotation (2 * Real.pi * (k : ℝ) / (m : ℝ)) ∈ weylGroup (dihedralRootSystem m) := by
  rw [show planarRotation (2 * Real.pi * (k : ℝ) / (m : ℝ)) =
      planarReflection (Real.pi * (k : ℝ) / (m : ℝ) + Real.pi / 2) *
        planarReflection (Real.pi * ((⟨0, hm⟩ : Fin m) : ℝ) / (m : ℝ) + Real.pi / 2) by
    rw [planarReflection_mul_planarReflection]; congr 1; simp; ring]
  exact mul_mem (planarReflection_mem_weylGroup_dihedral hm k)
    (planarReflection_mem_weylGroup_dihedral hm ⟨0, hm⟩)
theorem weylGroup_dihedralRootSystem_eq {m : ℕ} (hm : 1 ≤ m) :
    (weylGroup (dihedralRootSystem m) : Set (E₂ ≃ₗᵢ[ℝ] E₂)) =
      (Set.range fun k : Fin m ↦ planarRotation (2 * Real.pi * (k : ℝ) / (m : ℝ))) ∪
      (Set.range fun k : Fin m ↦
        planarReflection (Real.pi * (k : ℝ) / (m : ℝ) + Real.pi / 2)) := by
  refine Subset.antisymm ?_ (by rintro g (⟨k, rfl⟩ | ⟨k, rfl⟩); exacts
    [planarRotation_mem_weylGroup_dihedral hm k, planarReflection_mem_weylGroup_dihedral hm k])
  rw [show (Set.range fun k : Fin m ↦ planarRotation (2 * Real.pi * (k : ℝ) / (m : ℝ))) ∪
      (Set.range fun k : Fin m ↦ planarReflection (Real.pi * (k : ℝ) / (m : ℝ) + Real.pi / 2)) =
      Set.range (dihedralElem m) by
    ext g; simp [Set.mem_range, Prod.exists, Bool.exists_bool, dihedralElem, or_comm]]
  let S : Subgroup (E₂ ≃ₗᵢ[ℝ] E₂) :=
    { carrier := Set.range (dihedralElem m)
      one_mem' := ⟨(false, ⟨0, hm⟩), by simp [dihedralElem]⟩
      mul_mem' := by
        rintro _ _ ⟨⟨b₁, i⟩, rfl⟩ ⟨⟨b₂, j⟩, rfl⟩; exact ⟨_, (dihedralElem_mul hm b₁ b₂ i j).symm⟩
      inv_mem' := by
        rintro _ ⟨⟨b, i⟩, rfl⟩; cases b <;> [skip; exact ⟨(true, i), planarReflection_inv _⟩]
        refine ⟨(false, modFin hm (-(i.val : ℤ))), ?_⟩; dsimp [dihedralElem]
        rw [planarRotation_inv, ← planarRotation_int_eq_modFin hm (-(i.val : ℤ))]
        congr 1; push_cast; ring }
  have hle : weylGroup (dihedralRootSystem m) ≤ S := by
    rw [weylGroup_def, Subgroup.closure_le]; rintro _ ⟨v, hv, rfl⟩
    rcases mem_dihedralRootSystem_iff.mp hv with ⟨_, j, _, rfl⟩
    rw [weylReflection_planarUnitVec_eq_planarReflection]
    exact ⟨(true, modFin hm (j : ℤ)), (planarReflection_int_eq_modFin hm (j : ℤ)).symm⟩
  exact hle
theorem dihedralWeylFun_bijective {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (fun p : Bool × Fin m ↦
      (if p.1 then ⟨planarReflection (Real.pi * (p.2 : ℝ) / (m : ℝ) + Real.pi / 2),
          planarReflection_mem_weylGroup_dihedral hm p.2⟩
      else ⟨planarRotation (2 * Real.pi * (p.2 : ℝ) / (m : ℝ)),
          planarRotation_mem_weylGroup_dihedral hm p.2⟩ :
        weylGroup (dihedralRootSystem m))) := by
  have hrot_inj : Function.Injective
      (fun k : Fin m ↦ planarRotation (2 * Real.pi * (k : ℝ) / (m : ℝ))) := fun i j hij ↦ by
    have hu := DFunLike.congr_fun hij (planarUnitVec 0)
    simp only [planarRotation_planarUnitVec, add_zero] at hu
    have hcos : Real.cos (2 * Real.pi * (i : ℝ) / (m : ℝ) -
        2 * Real.pi * (j : ℝ) / (m : ℝ)) = 1 := by
      rw [← inner_planarUnitVec, hu, inner_planarUnitVec, sub_self, Real.cos_zero]
    have hi_lt : (i : ℝ) < m := mod_cast i.isLt; have hj_lt : (j : ℝ) < m := mod_cast j.isLt
    have hm0 : (0 : ℝ) < m := by positivity
    have hfac : (2 * Real.pi / (m : ℝ)) * ((i : ℝ) - (j : ℝ)) = 0 := by
      linear_combination (Real.cos_eq_one_iff_of_lt_of_lt (by field_simp; nlinarith [Real.pi_pos])
        (by field_simp; nlinarith [Real.pi_pos])).mp hcos
    exact Fin.ext (Nat.cast_injective
      (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (by positivity))))
  have hdet_ne (a b : ℝ) : planarRotation a ≠ planarReflection b := fun h ↦ by
    have hd := congr_arg (fun u : E₂ ≃ₗᵢ[ℝ] E₂ ↦ LinearMap.det u.toLinearEquiv.toLinearMap) h
    simp only [det_planarRotation, det_planarReflection] at hd; norm_num at hd
  refine ⟨?_, fun g ↦ ?_⟩
  · rintro ⟨b₁, i⟩ ⟨b₂, j⟩ heq; have hval := congr_arg Subtype.val heq
    cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hval
    · exact Prod.ext rfl (hrot_inj hval)
    · exact absurd hval (hdet_ne _ _)
    · exact absurd hval.symm (hdet_ne _ _)
    · have hmul := congr_arg (· * planarReflection (Real.pi / 2)) hval
      rw [planarReflection_mul_planarReflection, planarReflection_mul_planarReflection,
        show 2 * (Real.pi * (i : ℝ) / (m : ℝ) + Real.pi / 2 - Real.pi / 2) =
          2 * Real.pi * (i : ℝ) / (m : ℝ) by ring,
        show 2 * (Real.pi * (j : ℝ) / (m : ℝ) + Real.pi / 2 - Real.pi / 2) =
          2 * Real.pi * (j : ℝ) / (m : ℝ) by ring] at hmul
      exact Prod.ext rfl (hrot_inj hmul)
  · have hg : (g.val : E₂ ≃ₗᵢ[ℝ] E₂) ∈ (weylGroup (dihedralRootSystem m) : Set _) := g.property
    rw [weylGroup_dihedralRootSystem_eq hm] at hg; rcases hg with ⟨k, hk⟩ | ⟨k, hk⟩
    exacts [⟨(false, k), Subtype.ext hk⟩, ⟨(true, k), Subtype.ext hk⟩]
/-- Explicit equivalence `Bool × Fin m ≃ weylGroup (dihedralRootSystem m)` (`1 ≤ m`). -/
def dihedralWeylEquiv {m : ℕ} (hm : 1 ≤ m) : Bool × Fin m ≃ weylGroup (dihedralRootSystem m) :=
  Equiv.ofBijective _ (dihedralWeylFun_bijective hm)
@[simp] theorem coe_dihedralWeylEquiv_false {m : ℕ} (hm : 1 ≤ m) (k : Fin m) :
    (dihedralWeylEquiv hm (false, k) : E₂ ≃ₗᵢ[ℝ] E₂) =
      planarRotation (2 * Real.pi * (k : ℝ) / (m : ℝ)) := rfl
@[simp] theorem coe_dihedralWeylEquiv_true {m : ℕ} (hm : 1 ≤ m) (k : Fin m) :
    (dihedralWeylEquiv hm (true, k) : E₂ ≃ₗᵢ[ℝ] E₂) =
      planarReflection (Real.pi * (k : ℝ) / (m : ℝ) + Real.pi / 2) := rfl
@[simp] theorem dihedralWeylEquiv_symm_rotation {m : ℕ} (hm : 1 ≤ m) (k : Fin m) :
    (dihedralWeylEquiv hm).symm ⟨planarRotation (2 * Real.pi * (k : ℝ) / (m : ℝ)),
      planarRotation_mem_weylGroup_dihedral hm k⟩ = (false, k) :=
  (dihedralWeylEquiv hm).symm_apply_apply (false, k)
@[simp] theorem dihedralWeylEquiv_symm_reflection {m : ℕ} (hm : 1 ≤ m) (k : Fin m) :
    (dihedralWeylEquiv hm).symm ⟨planarReflection (Real.pi * (k : ℝ) / (m : ℝ) + Real.pi / 2),
      planarReflection_mem_weylGroup_dihedral hm k⟩ = (true, k) :=
  (dihedralWeylEquiv hm).symm_apply_apply (true, k)
theorem natCard_weylGroup_dihedralRootSystem {m : ℕ} (hm : 1 ≤ m) :
    Nat.card ↥(weylGroup (dihedralRootSystem m)) = 2 * m := by
  rw [← Nat.card_congr (dihedralWeylEquiv hm)]; simp
/-- Explicit sum decomposition of `weylEtaHeatKernel` on `dihedralRootSystem m` (`1 ≤ m`). -/
theorem weylEtaHeatKernel_dihedral_eq_sum {m : ℕ} (hm : 1 ≤ m)
    (η : weylGroup (dihedralRootSystem m) →* ℤˣ) (t : ℝ) (x y : E₂) :
    weylEtaHeatKernel (dihedralRootSystem m) η t x y =
      (∑ k : Fin m, ((η ⟨planarRotation (2 * Real.pi * (k : ℝ) / (m : ℝ)),
          planarRotation_mem_weylGroup_dihedral hm k⟩ : ℤ) : ℝ) *
        TauCeti.heatKernel t (planarRotation (2 * Real.pi * (k : ℝ) / (m : ℝ)) x - y)) +
      ∑ k : Fin m, ((η ⟨planarReflection (Real.pi * (k : ℝ) / (m : ℝ) + Real.pi / 2),
          planarReflection_mem_weylGroup_dihedral hm k⟩ : ℤ) : ℝ) *
        TauCeti.heatKernel t
          (planarReflection (Real.pi * (k : ℝ) / (m : ℝ) + Real.pi / 2) x - y) := by
  rw [weylEtaHeatKernel_def, ← (dihedralWeylEquiv hm).tsum_eq, tsum_fintype,
    Fintype.sum_prod_type, Fintype.sum_bool, add_comm]; rfl
private theorem dihedralSimpleRoot1_mem {m : ℕ} (hm : 2 ≤ m) :
    dihedralSimpleRoot1 m ∈ dihedralRootSystem m :=
  weylSimpleRoots_subset (x₀ := dihedralAxisVec m)
    (weylSimpleRoots_dihedralRootSystem_of_two_le hm ▸ Or.inl rfl)
private theorem dihedralSimpleRoot2_mem {m : ℕ} (hm : 2 ≤ m) :
    dihedralSimpleRoot2 m ∈ dihedralRootSystem m :=
  weylSimpleRoots_subset (x₀ := dihedralAxisVec m)
    (weylSimpleRoots_dihedralRootSystem_of_two_le hm ▸ Or.inr rfl)
private theorem dihedral_hom_ext_simpleRoots {m : ℕ} (hm : 2 ≤ m)
    {f₁ f₂ : weylGroup (dihedralRootSystem m) →* ℤˣ}
    (h1 : f₁ ⟨_, weylReflection_mem_weylGroup (dihedralSimpleRoot1_mem hm)⟩ =
      f₂ ⟨_, weylReflection_mem_weylGroup (dihedralSimpleRoot1_mem hm)⟩)
    (h2 : f₁ ⟨_, weylReflection_mem_weylGroup (dihedralSimpleRoot2_mem hm)⟩ =
      f₂ ⟨_, weylReflection_mem_weylGroup (dihedralSimpleRoot2_mem hm)⟩) : f₁ = f₂ := by
  have hm1 : 1 ≤ m := by omega
  refine weylGroup_hom_ext_of_generators (S := {dihedralSimpleRoot1 m, dihedralSimpleRoot2 m})
    (by rintro u (rfl | rfl); exacts [dihedralSimpleRoot1_mem hm, dihedralSimpleRoot2_mem hm])
    (weylSimpleRoots_dihedralRootSystem_of_two_le hm ▸ closure_weylSimpleRoots_eq_weylGroup
      (isFiniteEuclideanRootSystem_dihedralRootSystem hm1)
      (dihedralAxisVec_notMem_weylWallUnion hm1)) ?_
  rintro u (rfl | rfl); exacts [h1, h2]
theorem weylSignTriv_dihedralThree_ne_weylSignDet :
    weylSignTriv (dihedralRootSystem 3) ≠ weylSignDet (dihedralRootSystem 3) := fun h ↦ by
  have h0 : planarUnitVec 0 ∈ dihedralRootSystem 3 :=
    mem_dihedralRootSystem_iff.mpr ⟨by decide, 0, by omega, by simp⟩
  have heval := DFunLike.congr_fun h ⟨_, weylReflection_mem_weylGroup h0⟩
  rw [weylSignTriv_apply, weylSignDet_weylReflection
    (isFiniteEuclideanRootSystem_dihedralRootSystem (by decide)) h0] at heval
  exact absurd heval (by decide)
/-- Every sign character on `weylGroup (dihedralRootSystem 3)` is `weylSignTriv` or
`weylSignDet`. -/
theorem dihedralThree_signChar_eq_triv_or_det (η : weylGroup (dihedralRootSystem 3) →* ℤˣ) :
    η = weylSignTriv (dihedralRootSystem 3) ∨ η = weylSignDet (dihedralRootSystem 3) := by
  have hm2 : 2 ≤ 3 := by decide
  have hR := isFiniteEuclideanRootSystem_dihedralRootSystem (by decide : 1 ≤ 3)
  let σ₁ : weylGroup (dihedralRootSystem 3) :=
    ⟨_, weylReflection_mem_weylGroup (dihedralSimpleRoot1_mem hm2)⟩
  let σ₂ : weylGroup (dihedralRootSystem 3) :=
    ⟨_, weylReflection_mem_weylGroup (dihedralSimpleRoot2_mem hm2)⟩
  have hprod : σ₁.val * σ₂.val = planarRotation (4 * Real.pi / 3) := by
    have hang : Real.pi / (2 * 3) = Real.pi / 6 := by ring
    change weylReflection (dihedralSimpleRoot1 3) * weylReflection (dihedralSimpleRoot2 3) = _
    rw [show dihedralSimpleRoot1 3 = planarUnitVec (Real.pi / 3) from
        fin_two_ext (by simp [dihedralSimpleRoot1, show ¬ Even 3 by decide, hang])
          (by simp [dihedralSimpleRoot1, show ¬ Even 3 by decide, hang]),
      show dihedralSimpleRoot2 3 = planarUnitVec (-(Real.pi / 3)) from
        fin_two_ext (by simp [dihedralSimpleRoot2, show ¬ Even 3 by decide, hang])
          (by simp [dihedralSimpleRoot2, show ¬ Even 3 by decide, hang]),
      weylReflection_planarUnitVec_eq_planarReflection,
      weylReflection_planarUnitVec_eq_planarReflection, planarReflection_mul_planarReflection]
    congr 1; ring
  have hpow3 : (σ₁ * σ₂) ^ 3 = 1 := Subtype.ext <| by
    change (σ₁.val * σ₂.val) ^ 3 = 1
    rw [hprod, pow_three, ← planarRotation_add, ← planarRotation_add,
      show 4 * Real.pi / 3 + (4 * Real.pi / 3 + 4 * Real.pi / 3) =
        0 + ((2 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      planarRotation_add_int_mul_two_pi, planarRotation_zero]
  have hη_mul : η σ₁ * η σ₂ = 1 :=
    (Int.units_eq_one_or (η σ₁ * η σ₂)).resolve_right fun hneg1 ↦ by
      have h3 : (η σ₁ * η σ₂) ^ 3 = 1 := by rw [← map_mul, ← map_pow, hpow3, map_one]
      rw [hneg1] at h3; exact absurd h3 (by decide)
  rcases Int.units_eq_one_or (η σ₁) with hσ₁ | hσ₁
  · exact Or.inl (dihedral_hom_ext_simpleRoots hm2 hσ₁
      (by rw [hσ₁, one_mul] at hη_mul; exact hη_mul))
  · exact Or.inr (dihedral_hom_ext_simpleRoots hm2
      ((weylSignDet_weylReflection hR (dihedralSimpleRoot1_mem hm2)).symm ▸ hσ₁)
      ((weylSignDet_weylReflection hR (dihedralSimpleRoot2_mem hm2)).symm ▸
        (Int.units_eq_one_or (η σ₂)).resolve_left fun h2 ↦
          absurd (by rw [hσ₁, h2] at hη_mul; exact hη_mul) (by decide)))
local notation "W₄" => weylGroup (dihedralRootSystem 4)
private theorem coe_dihedralWeylEquiv_eq_dihedralElem {m : ℕ} (hm : 1 ≤ m) (p : Bool × Fin m) :
    (dihedralWeylEquiv hm p : E₂ ≃ₗᵢ[ℝ] E₂) = dihedralElem m p := by
  rcases p with ⟨b, k⟩; cases b <;> simp [dihedralElem]
private theorem dihedralFour_mul_parity (p₁ p₂ : Bool × Fin 4) :
    let hm : 1 ≤ 4 := by decide
    (-1 : ℤˣ) ^ ((dihedralWeylEquiv hm).symm
      (dihedralWeylEquiv hm p₁ * dihedralWeylEquiv hm p₂)).2.val =
      (-1 : ℤˣ) ^ p₁.2.val * (-1 : ℤˣ) ^ p₂.2.val := by
  intro hm; rcases p₁ with ⟨b₁, i⟩; rcases p₂ with ⟨b₂, j⟩
  have hmul : dihedralWeylEquiv hm (b₁, i) * dihedralWeylEquiv hm (b₂, j) = dihedralWeylEquiv hm
      (bne b₁ b₂, modFin hm (if b₁ then (i.val : ℤ) - (j.val : ℤ) else (i.val : ℤ) +
          (j.val : ℤ))) :=
    Subtype.ext <| by
      change (dihedralWeylEquiv hm (b₁, i) : E₂ ≃ₗᵢ[ℝ] E₂) * (dihedralWeylEquiv hm (b₂, j)).val = _
      rw [coe_dihedralWeylEquiv_eq_dihedralElem, coe_dihedralWeylEquiv_eq_dihedralElem,
        coe_dihedralWeylEquiv_eq_dihedralElem, dihedralElem_mul hm]
  rw [hmul, Equiv.symm_apply_apply]; clear hmul; dsimp only
  cases b₁ <;> fin_cases i <;> fin_cases j <;> decide
/-- Mixed boundary sign character `η_{N1}` on `weylGroup (dihedralRootSystem 4)` (`+1` on
`{x₁=0}`, `-1` on `{x₀=x₁}`). -/
def dihedralFourSignN1 : W₄ →* ℤˣ where
  toFun g := (-1 : ℤˣ) ^ ((dihedralWeylEquiv (by decide : 1 ≤ 4)).symm g).2.val
  map_one' := by
    rw [show (1 : W₄) = dihedralWeylEquiv (by decide : 1 ≤ 4) (false, ⟨0, by decide⟩) from
      Subtype.ext (by simp [coe_dihedralWeylEquiv_false]), Equiv.symm_apply_apply]; rfl
  map_mul' g₁ g₂ := by
    let hm : 1 ≤ 4 := by decide
    obtain ⟨p₁, rfl⟩ := (dihedralWeylEquiv hm).surjective g₁
    obtain ⟨p₂, rfl⟩ := (dihedralWeylEquiv hm).surjective g₂
    simpa [Equiv.symm_apply_apply] using dihedralFour_mul_parity p₁ p₂
/-- Complementary mixed boundary sign character `η_{N2} = det * η_{N1}` on
`weylGroup (dihedralRootSystem 4)` (`-1` on `{x₁=0}`, `+1` on `{x₀=x₁}`). -/
def dihedralFourSignN2 : W₄ →* ℤˣ where
  toFun g := weylSignDet (dihedralRootSystem 4) g * dihedralFourSignN1 g
  map_one' := by simp
  map_mul' _ _ := by rw [map_mul, map_mul]; ac_rfl
theorem dihedralFourSignN2_apply (g : W₄) :
    dihedralFourSignN2 g = weylSignDet (dihedralRootSystem 4) g * dihedralFourSignN1 g := rfl
@[simp] theorem dihedralFourSignN1_rotation (k : Fin 4)
    (hp : planarRotation (2 * Real.pi * (k : ℝ) / 4) ∈ weylGroup (dihedralRootSystem 4)) :
    dihedralFourSignN1 ⟨planarRotation (2 * Real.pi * (k : ℝ) / 4), hp⟩ = (-1 : ℤˣ) ^ k.val := by
  rw [show (⟨planarRotation (2 * Real.pi * (k : ℝ) / 4), hp⟩ : W₄) =
    ⟨planarRotation (2 * Real.pi * (k : ℝ) / ((4 : ℕ) : ℝ)),
      planarRotation_mem_weylGroup_dihedral (by decide) k⟩ from Subtype.ext (by norm_num)]
  change (-1 : ℤˣ) ^ ((dihedralWeylEquiv (by decide : 1 ≤ 4)).symm _).2.val = _
  rw [dihedralWeylEquiv_symm_rotation]
@[simp] theorem dihedralFourSignN1_reflection (k : Fin 4)
    (hp : planarReflection (Real.pi * (k : ℝ) / 4 + Real.pi / 2) ∈
      weylGroup (dihedralRootSystem 4)) :
    dihedralFourSignN1 ⟨planarReflection (Real.pi * (k : ℝ) / 4 + Real.pi / 2), hp⟩ =
      (-1 : ℤˣ) ^ k.val := by
  rw [show (⟨planarReflection (Real.pi * (k : ℝ) / 4 + Real.pi / 2), hp⟩ : W₄) =
    ⟨planarReflection (Real.pi * (k : ℝ) / ((4 : ℕ) : ℝ) + Real.pi / 2),
      planarReflection_mem_weylGroup_dihedral (by decide) k⟩ from Subtype.ext (by norm_num)]
  change (-1 : ℤˣ) ^ ((dihedralWeylEquiv (by decide : 1 ≤ 4)).symm _).2.val = _
  rw [dihedralWeylEquiv_symm_reflection]
@[simp] theorem dihedralFourSignN2_rotation (k : Fin 4)
    (hp : planarRotation (2 * Real.pi * (k : ℝ) / 4) ∈ weylGroup (dihedralRootSystem 4)) :
    dihedralFourSignN2 ⟨planarRotation (2 * Real.pi * (k : ℝ) / 4), hp⟩ = (-1 : ℤˣ) ^ k.val := by
  simp [dihedralFourSignN2_apply, weylSignDet_def]
@[simp] theorem dihedralFourSignN2_reflection (k : Fin 4)
    (hp : planarReflection (Real.pi * (k : ℝ) / 4 + Real.pi / 2) ∈
      weylGroup (dihedralRootSystem 4)) :
    dihedralFourSignN2 ⟨planarReflection (Real.pi * (k : ℝ) / 4 + Real.pi / 2), hp⟩ =
      -((-1 : ℤˣ) ^ k.val) := by
  simp [dihedralFourSignN2_apply, weylSignDet_def, show (-1 : ℝ) ≠ 1 by norm_num]
theorem dihedralSimpleRoot1_four_mem : dihedralSimpleRoot1 4 ∈ dihedralRootSystem 4 :=
  dihedralSimpleRoot1_mem (by decide)
theorem dihedralSimpleRoot2_four_mem : dihedralSimpleRoot2 4 ∈ dihedralRootSystem 4 :=
  dihedralSimpleRoot2_mem (by decide)
private theorem weylReflection_dihedralSimpleRoot1_four_eq :
    weylReflection (dihedralSimpleRoot1 4) =
      planarReflection (Real.pi * ((⟨2, by decide⟩ : Fin 4) : ℝ) / 4 + Real.pi / 2) := by
  rw [show dihedralSimpleRoot1 4 = planarUnitVec (Real.pi / 2) from
    fin_two_ext (by simp [dihedralSimpleRoot1, show Even 4 by decide])
      (by simp [dihedralSimpleRoot1, show Even 4 by decide]),
    weylReflection_planarUnitVec_eq_planarReflection]; congr 1; push_cast; ring
private theorem weylReflection_dihedralSimpleRoot2_four_eq :
    weylReflection (dihedralSimpleRoot2 4) =
      planarReflection (Real.pi * ((⟨3, by decide⟩ : Fin 4) : ℝ) / 4 + Real.pi / 2) := by
  have hcos : Real.cos (3 * Real.pi / 4) = -Real.cos (Real.pi / 4) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub]
  have hsin : Real.sin (3 * Real.pi / 4) = Real.sin (Real.pi / 4) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub]
  rw [show dihedralSimpleRoot2 4 = -planarUnitVec (3 * Real.pi / 4) from
    fin_two_ext (by simp [dihedralSimpleRoot2, show Even 4 by decide, hcos])
      (by simp [dihedralSimpleRoot2, show Even 4 by decide, hsin]),
    weylReflection_neg, weylReflection_planarUnitVec_eq_planarReflection]
  congr 1; push_cast; ring
@[simp] theorem dihedralFourSignN1_simpleRoot1 :
    dihedralFourSignN1 ⟨weylReflection (dihedralSimpleRoot1 4),
      weylReflection_mem_weylGroup dihedralSimpleRoot1_four_mem⟩ = 1 := by
  have hm : planarReflection (Real.pi * ((⟨2, by decide⟩ : Fin 4) : ℝ) / 4 + Real.pi / 2) ∈
      weylGroup (dihedralRootSystem 4) := by
    simpa using planarReflection_mem_weylGroup_dihedral (m := 4) (by decide) ⟨2, by decide⟩
  rw [show (⟨_, weylReflection_mem_weylGroup dihedralSimpleRoot1_four_mem⟩ : W₄) = ⟨_, hm⟩ from
    Subtype.ext weylReflection_dihedralSimpleRoot1_four_eq, dihedralFourSignN1_reflection]; decide
@[simp] theorem dihedralFourSignN1_simpleRoot2 :
    dihedralFourSignN1 ⟨weylReflection (dihedralSimpleRoot2 4),
      weylReflection_mem_weylGroup dihedralSimpleRoot2_four_mem⟩ = -1 := by
  have hm : planarReflection (Real.pi * ((⟨3, by decide⟩ : Fin 4) : ℝ) / 4 + Real.pi / 2) ∈
      weylGroup (dihedralRootSystem 4) := by
    simpa using planarReflection_mem_weylGroup_dihedral (m := 4) (by decide) ⟨3, by decide⟩
  rw [show (⟨_, weylReflection_mem_weylGroup dihedralSimpleRoot2_four_mem⟩ : W₄) = ⟨_, hm⟩ from
    Subtype.ext weylReflection_dihedralSimpleRoot2_four_eq, dihedralFourSignN1_reflection]; decide
@[simp] theorem dihedralFourSignN2_simpleRoot1 :
    dihedralFourSignN2 ⟨weylReflection (dihedralSimpleRoot1 4),
      weylReflection_mem_weylGroup dihedralSimpleRoot1_four_mem⟩ = -1 := by
  rw [dihedralFourSignN2_apply, weylSignDet_weylReflection
    (isFiniteEuclideanRootSystem_dihedralRootSystem (by decide)) dihedralSimpleRoot1_four_mem,
    dihedralFourSignN1_simpleRoot1, mul_one]
@[simp] theorem dihedralFourSignN2_simpleRoot2 :
    dihedralFourSignN2 ⟨weylReflection (dihedralSimpleRoot2 4),
      weylReflection_mem_weylGroup dihedralSimpleRoot2_four_mem⟩ = 1 := by
  rw [dihedralFourSignN2_apply, weylSignDet_weylReflection
    (isFiniteEuclideanRootSystem_dihedralRootSystem (by decide)) dihedralSimpleRoot2_four_mem,
    dihedralFourSignN1_simpleRoot2]; decide
theorem dihedralFour_signChars_pairwise_distinct :
    List.Pairwise (· ≠ ·) [weylSignTriv (dihedralRootSystem 4),
      weylSignDet (dihedralRootSystem 4), dihedralFourSignN1, dihedralFourSignN2] := by
  have hR := isFiniteEuclideanRootSystem_dihedralRootSystem (by decide : 1 ≤ 4)
  let σ₁ : W₄ := ⟨_, weylReflection_mem_weylGroup dihedralSimpleRoot1_four_mem⟩
  let σ₂ : W₄ := ⟨_, weylReflection_mem_weylGroup dihedralSimpleRoot2_four_mem⟩
  have hdet1 := weylSignDet_weylReflection hR dihedralSimpleRoot1_four_mem
  have hdet2 := weylSignDet_weylReflection hR dihedralSimpleRoot2_four_mem
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
  exact ⟨⟨fun h ↦ by have := DFunLike.congr_fun h σ₁; simp [σ₁, hdet1] at this,
    fun h ↦ by have := DFunLike.congr_fun h σ₂; simp [σ₂] at this,
    fun h ↦ by have := DFunLike.congr_fun h σ₁; simp [σ₁] at this⟩,
    ⟨fun h ↦ by have := DFunLike.congr_fun h σ₁; simp [σ₁, hdet1] at this,
    fun h ↦ by have := DFunLike.congr_fun h σ₂; simp [σ₂, hdet2] at this⟩,
    fun h ↦ by have := DFunLike.congr_fun h σ₁; simp [σ₁] at this⟩
/-- Complete classification of boundary sign characters on `weylGroup (dihedralRootSystem 4)`. -/
theorem dihedralFour_signChar_classification (η : W₄ →* ℤˣ) :
    η = weylSignTriv (dihedralRootSystem 4) ∨ η = weylSignDet (dihedralRootSystem 4) ∨
      η = dihedralFourSignN1 ∨ η = dihedralFourSignN2 := by
  have hm2 : 2 ≤ 4 := by decide
  have hR := isFiniteEuclideanRootSystem_dihedralRootSystem (by decide : 1 ≤ 4)
  let σ₁ : W₄ := ⟨_, weylReflection_mem_weylGroup dihedralSimpleRoot1_four_mem⟩
  let σ₂ : W₄ := ⟨_, weylReflection_mem_weylGroup dihedralSimpleRoot2_four_mem⟩
  rcases Int.units_eq_one_or (η σ₁) with h1 | h1 <;>
    rcases Int.units_eq_one_or (η σ₂) with h2 | h2
  · exact Or.inl (dihedral_hom_ext_simpleRoots hm2 h1 h2)
  · exact Or.inr (Or.inr (Or.inl (dihedral_hom_ext_simpleRoots hm2
      (dihedralFourSignN1_simpleRoot1.symm ▸ h1) (dihedralFourSignN1_simpleRoot2.symm ▸ h2))))
  · exact Or.inr (Or.inr (Or.inr (dihedral_hom_ext_simpleRoots hm2
      (dihedralFourSignN2_simpleRoot1.symm ▸ h1) (dihedralFourSignN2_simpleRoot2.symm ▸ h2))))
  · exact Or.inr (Or.inl (dihedral_hom_ext_simpleRoots hm2
      ((weylSignDet_weylReflection hR dihedralSimpleRoot1_four_mem).symm ▸ h1)
      ((weylSignDet_weylReflection hR dihedralSimpleRoot2_four_mem).symm ▸ h2)))
theorem dihedralFour_rot_eval (x : E₂) :
    planarRotation (2 * Real.pi * 0 / 4) x = WithLp.toLp 2 ![x 0, x 1] ∧
    planarRotation (2 * Real.pi * 1 / 4) x = WithLp.toLp 2 ![-x 1, x 0] ∧
    planarRotation (2 * Real.pi * 2 / 4) x = WithLp.toLp 2 ![-x 0, -x 1] ∧
    planarRotation (2 * Real.pi * 3 / 4) x = WithLp.toLp 2 ![x 1, -x 0] :=
  ⟨by rw [show 2 * Real.pi * 0 / 4 = 0 by ring]; exact fin_two_ext (by simp) (by simp),
   by rw [show 2 * Real.pi * 1 / 4 = Real.pi / 2 by ring]; exact fin_two_ext (by simp) (by simp),
   by rw [show 2 * Real.pi * 2 / 4 = Real.pi by ring]; exact fin_two_ext (by simp) (by simp),
   by rw [show 2 * Real.pi * 3 / 4 = Real.pi / 2 + Real.pi by ring]
      exact fin_two_ext (by simp [Real.cos_add_pi, Real.sin_add_pi])
        (by simp [Real.cos_add_pi, Real.sin_add_pi])⟩
theorem dihedralFour_refl_eval (x : E₂) :
    planarReflection (Real.pi * 0 / 4 + Real.pi / 2) x = WithLp.toLp 2 ![-x 0, x 1] ∧
    planarReflection (Real.pi * 1 / 4 + Real.pi / 2) x = WithLp.toLp 2 ![-x 1, -x 0] ∧
    planarReflection (Real.pi * 2 / 4 + Real.pi / 2) x = WithLp.toLp 2 ![x 0, -x 1] ∧
    planarReflection (Real.pi * 3 / 4 + Real.pi / 2) x = WithLp.toLp 2 ![x 1, x 0] := by
  have h0 : 2 * (Real.pi * 0 / 4 + Real.pi / 2) = Real.pi := by ring
  have h1 : 2 * (Real.pi * 1 / 4 + Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
  have h2 : 2 * (Real.pi * 2 / 4 + Real.pi / 2) = 0 + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  have h3 : 2 * (Real.pi * 3 / 4 + Real.pi / 2) = Real.pi / 2 + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  exact ⟨fin_two_ext (by rw [planarReflection_apply_zero, h0]; simp)
      (by rw [planarReflection_apply_one, h0]; simp),
    fin_two_ext (by rw [planarReflection_apply_zero, h1]; simp [Real.cos_add_pi])
      (by rw [planarReflection_apply_one, h1]; simp [Real.cos_add_pi, Real.sin_add_pi]),
    fin_two_ext (by rw [planarReflection_apply_zero, h2]; simp)
      (by rw [planarReflection_apply_one, h2]; simp),
    fin_two_ext (by rw [planarReflection_apply_zero, h3]; simp)
      (by rw [planarReflection_apply_one, h3]; simp)⟩
private theorem dihedralFour_rot_sub (k : Fin 4) :
    (⟨planarRotation (2 * Real.pi * (k : ℝ) / ((4 : ℕ) : ℝ)),
      planarRotation_mem_weylGroup_dihedral (by decide) k⟩ : W₄) =
    ⟨planarRotation (2 * Real.pi * (k : ℝ) / 4),
      by simpa using planarRotation_mem_weylGroup_dihedral (m := 4) (by decide) k⟩ :=
  Subtype.ext (by norm_num)
private theorem dihedralFour_refl_sub (k : Fin 4) :
    (⟨planarReflection (Real.pi * (k : ℝ) / ((4 : ℕ) : ℝ) + Real.pi / 2),
      planarReflection_mem_weylGroup_dihedral (by decide) k⟩ : W₄) =
    ⟨planarReflection (Real.pi * (k : ℝ) / 4 + Real.pi / 2),
      by simpa using planarReflection_mem_weylGroup_dihedral (m := 4) (by decide) k⟩ :=
  Subtype.ext (by norm_num)
/-- Explicit 8-term reflection-principle expansion of `weylEtaHeatKernel` for
`dihedralFourSignN1`. -/
theorem weylEtaHeatKernel_dihedralFourSignN1 (t : ℝ) (x y : E₂) :
    weylEtaHeatKernel (dihedralRootSystem 4) dihedralFourSignN1 t x y =
      (TauCeti.heatKernel t (WithLp.toLp 2 ![x 0, x 1] - y) +
        TauCeti.heatKernel t (WithLp.toLp 2 ![-x 0, x 1] - y) +
        TauCeti.heatKernel t (WithLp.toLp 2 ![x 0, -x 1] - y) +
        TauCeti.heatKernel t (WithLp.toLp 2 ![-x 0, -x 1] - y)) -
      (TauCeti.heatKernel t (WithLp.toLp 2 ![x 1, x 0] - y) +
        TauCeti.heatKernel t (WithLp.toLp 2 ![-x 1, x 0] - y) +
        TauCeti.heatKernel t (WithLp.toLp 2 ![x 1, -x 0] - y) +
        TauCeti.heatKernel t (WithLp.toLp 2 ![-x 1, -x 0] - y)) := by
  rw [weylEtaHeatKernel_dihedral_eq_sum (by decide : 1 ≤ 4)]
  simp_rw [dihedralFour_rot_sub, dihedralFour_refl_sub]
  obtain ⟨hr0, hr1, hr2, hr3⟩ := dihedralFour_rot_eval x
  obtain ⟨hs0, hs1, hs2, hs3⟩ := dihedralFour_refl_eval x
  simp only [Fin.sum_univ_four, dihedralFourSignN1_rotation, dihedralFourSignN1_reflection,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hr0, hr1, hr2, hr3, hs0, hs1, hs2, hs3]
  norm_num; ring
/-- Explicit 8-term reflection-principle expansion of `weylEtaHeatKernel` for
`dihedralFourSignN2`. -/
theorem weylEtaHeatKernel_dihedralFourSignN2 (t : ℝ) (x y : E₂) :
    weylEtaHeatKernel (dihedralRootSystem 4) dihedralFourSignN2 t x y =
      (TauCeti.heatKernel t (WithLp.toLp 2 ![x 0, x 1] - y) +
        TauCeti.heatKernel t (WithLp.toLp 2 ![-x 0, -x 1] - y) +
        TauCeti.heatKernel t (WithLp.toLp 2 ![x 1, x 0] - y) +
        TauCeti.heatKernel t (WithLp.toLp 2 ![-x 1, -x 0] - y)) -
      (TauCeti.heatKernel t (WithLp.toLp 2 ![-x 0, x 1] - y) +
        TauCeti.heatKernel t (WithLp.toLp 2 ![x 0, -x 1] - y) +
        TauCeti.heatKernel t (WithLp.toLp 2 ![-x 1, x 0] - y) +
        TauCeti.heatKernel t (WithLp.toLp 2 ![x 1, -x 0] - y)) := by
  rw [weylEtaHeatKernel_dihedral_eq_sum (by decide : 1 ≤ 4)]
  simp_rw [dihedralFour_rot_sub, dihedralFour_refl_sub]
  obtain ⟨hr0, hr1, hr2, hr3⟩ := dihedralFour_rot_eval x
  obtain ⟨hs0, hs1, hs2, hs3⟩ := dihedralFour_refl_eval x
  simp only [Fin.sum_univ_four, dihedralFourSignN2_rotation, dihedralFourSignN2_reflection,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hr0, hr1, hr2, hr3, hs0, hs1, hs2, hs3]
  norm_num; ring
end PlanarDihedral
end WeylChamber
