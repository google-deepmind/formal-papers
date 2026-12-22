module

public import PaperLib.Geometry.Building.LatticeBuilding
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Serre's Tree Theorem for the Bruhat–Tits Lattice Building of `PGL_2(K)`

Over a DVR `𝒪` with fraction field `K` and uniformizer `π : 𝒪` (`Irreducible π`), proves Serre's
theorem (*Trees*, Ch. II §1, Theorem 1) for `BruhatTits.vertexGraph` at `n = 2`: canonical Smith
form & `invariantDist`, unique parent and neighbor dichotomy, `SimpleGraph.IsTree` and
`dist = invariantDist`, `(q + 1)`-regularity via `ℙ¹(𝓀) ≃ Option 𝓀`, isometric `stdApartment`,
and `p`-adic witnesses over `(ℤ_[p], ℚ_[p])`.

## References

* Malors Espinosa, Zander Karaganis, *Impacted Buildings for GL(2)*, arXiv:2601.08365 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Matrix
open scoped Pointwise

namespace BruhatTits

universe u v

/-! ### 0. Uniformizer units and diagonal `π`-power matrices -/

section DiagPow

/-- An irreducible element `π` of an integral domain `𝒪` maps to a unit in its fraction field. -/
theorem isUnit_algebraMap_of_irreducible {𝒪 : Type u} {K : Type v} [CommRing 𝒪] [IsDomain 𝒪]
    [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] {π : 𝒪} (hπ : Irreducible π) :
    IsUnit (algebraMap 𝒪 K π) :=
  Ne.isUnit fun h0 ↦ hπ.ne_zero (IsFractionRing.injective 𝒪 K (by simpa using h0))

private def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![a, b], ![c, d]]

private theorem mat2_det {R : Type*} [CommRing R] (a b c d : R) :
    (mat2 a b c d).det = a * d - b * c := by simp [mat2, Matrix.det_fin_two]

private theorem mat2_mulVec {R : Type*} [CommSemiring R] (a b c d x y : R) :
    mat2 a b c d *ᵥ ![x, y] = ![a * x + b * y, c * x + d * y] := by
  ext i; fin_cases i <;> simp [mat2, Matrix.mulVec, dotProduct]

private theorem mat2_apply {R : Type*} (a b c d : R) (i j : Fin 2) :
    mat2 a b c d i j =
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem mat2_map {R S : Type*} (f : R → S) (a b c d : R) :
    (mat2 a b c d).map f = mat2 (f a) (f b) (f c) (f d) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem mat2_mul {R : Type*} [NonUnitalNonAssocSemiring R] (a b c d e f g h : R) :
    mat2 a b c d * mat2 e f g h =
      mat2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2_apply, Matrix.mul_apply, Fin.sum_univ_two]

private theorem mat2_inj {R : Type*} {a b c d e f g h : R}
    (h00 : a = e) (h01 : b = f) (h10 : c = g) (h11 : d = h) :
    mat2 a b c d = mat2 e f g h := by subst_vars; rfl

private theorem scalar_eq_mat2 {R : Type*} [CommRing R] (c : Rˣ) :
    (GeneralLinearGroup.scalar (Fin 2) c : Matrix (Fin 2) (Fin 2) R) = mat2 (c : R) 0 0 c := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, mat2_apply]

private noncomputable def gl2 {R : Type*} [CommRing R] (a b c d : R)
    (h : IsUnit (a * d - b * c)) : GL (Fin 2) R :=
  Matrix.nonsingInvUnit (mat2 a b c d) (by simpa [mat2_det] using h)

private theorem gl2_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a b c d : R) (h : IsUnit (a * d - b * c)) :
    (GeneralLinearGroup.map f (gl2 a b c d h) : Matrix (Fin 2) (Fin 2) S) =
      mat2 (f a) (f b) (f c) (f d) := by
  change (mat2 a b c d).map f = _; exact mat2_map f a b c d

variable {𝒪 : Type u} {K : Type v} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]

/-- The diagonal matrix `diag(1, π^m)` in `GL (Fin 2) K` for `m : ℤ`. -/
noncomputable def diagOneZPow (π : 𝒪) (hπ_unit : IsUnit (algebraMap 𝒪 K π)) (m : ℤ) :
    GL (Fin 2) K := GeneralLinearGroup.diagonal ![(1 : Kˣ), hπ_unit.unit ^ m]

theorem diagOneZPow_def (π : 𝒪) (hπ_unit : IsUnit (algebraMap 𝒪 K π)) (m : ℤ) :
    diagOneZPow π hπ_unit m = GeneralLinearGroup.diagonal ![(1 : Kˣ), hπ_unit.unit ^ m] := by rfl

@[simp]
theorem diagOneZPow_coe (π : 𝒪) (hπ_unit : IsUnit (algebraMap 𝒪 K π)) (m : ℤ) :
    (diagOneZPow π hπ_unit m : Matrix (Fin 2) (Fin 2) K) =
      Matrix.diagonal ![(1 : K), (algebraMap 𝒪 K π) ^ m] := by
  rw [diagOneZPow_def, GeneralLinearGroup.coe_diagonal_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem diagOneZPow_eq_mat2 (π : 𝒪) (hπ_unit : IsUnit (algebraMap 𝒪 K π)) (m : ℤ) :
    (diagOneZPow π hπ_unit m : Matrix (Fin 2) (Fin 2) K) =
      mat2 1 0 0 ((algebraMap 𝒪 K π) ^ m) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2_apply]

@[simp]
theorem diagOneZPow_zero (π : 𝒪) (hπ_unit : IsUnit (algebraMap 𝒪 K π)) :
    diagOneZPow π hπ_unit 0 = 1 := by
  rw [diagOneZPow_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.coe_diagonal_apply_apply]

@[simp]
theorem diagOneZPow_add (π : 𝒪) (hπ_unit : IsUnit (algebraMap 𝒪 K π)) (i j : ℤ) :
    diagOneZPow π hπ_unit (i + j) = diagOneZPow π hπ_unit i * diagOneZPow π hπ_unit j := by
  rw [diagOneZPow_def, diagOneZPow_def, diagOneZPow_def, ← map_mul]
  congr 1; ext k; fin_cases k <;> simp [_root_.zpow_add]

@[simp]
theorem diagOneZPow_inv (π : 𝒪) (hπ_unit : IsUnit (algebraMap 𝒪 K π)) (m : ℤ) :
    (diagOneZPow π hπ_unit m)⁻¹ = diagOneZPow π hπ_unit (-m) := by
  apply inv_eq_of_mul_eq_one_right; rw [← diagOneZPow_add, add_neg_cancel, diagOneZPow_zero]

private def vec2 (a b : 𝒪) : Fin 2 → K := ![algebraMap 𝒪 K a, algebraMap 𝒪 K b]

private theorem vec2_smul (r a b : 𝒪) :
    vec2 (K := K) (r * a) (r * b) = r • vec2 (K := K) a b := by
  ext i; fin_cases i <;> simp [vec2, Algebra.smul_def]

private theorem vec2_mem_std (a b : 𝒪) : vec2 (K := K) a b ∈ stdLattice 𝒪 K 2 := fun i ↦ by
  fin_cases i <;> simp [vec2]

private theorem vec_eq_vec2 {v : Fin 2 → K} (hv : v ∈ stdLattice 𝒪 K 2) :
    ∃ a b : 𝒪, v = vec2 a b :=
  ⟨(hv 0).choose, (hv 1).choose, by
    ext i; fin_cases i <;> simp [vec2, (hv 0).choose_spec, (hv 1).choose_spec]⟩

private theorem vec2_basis_mem {L : FullRankLattice 𝒪 K 2} {a b c d : 𝒪}
    (h₁ : vec2 (K := K) a b ∈ L.toSubmodule) (h₂ : vec2 (K := K) c d ∈ L.toSubmodule)
    (x y : 𝒪) : vec2 (K := K) (x * a + y * c) (x * b + y * d) ∈ L.toSubmodule := by
  have hv : vec2 (K := K) (x * a + y * c) (x * b + y * d) = x • vec2 a b + y • vec2 c d := by
    ext i; fin_cases i <;> simp [vec2, Algebra.smul_def]
  rw [hv]; exact L.toSubmodule.add_mem (L.toSubmodule.smul_mem x h₁) (L.toSubmodule.smul_mem y h₂)

private theorem pi_smul_vec2_mem {π : 𝒪} {L : FullRankLattice 𝒪 K 2}
    (h : π • (stdLattice 𝒪 K 2).toSubmodule ≤ L.toSubmodule) (a b : 𝒪) :
    vec2 (K := K) (π * a) (π * b) ∈ L.toSubmodule := by
  simpa [← vec2_smul] using
    h (Submodule.smul_mem_pointwise_smul (vec2 (K := K) a b) π _ (vec2_mem_std a b))

private theorem diagOneZPow_smul_stdLattice_le (π : 𝒪) (hπu : IsUnit (algebraMap 𝒪 K π))
    (k : ℕ) : diagOneZPow π hπu (k : ℤ) • stdLattice 𝒪 K 2 ≤ stdLattice 𝒪 K 2 := by
  rw [smul_stdLattice_le_stdLattice_iff]; intro i j; fin_cases i <;> fin_cases j <;>
    [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩; exact ⟨0, by simp⟩; exact ⟨π ^ k, by simp⟩]

end DiagPow

/-! ### 1. Normalized sublattice canonical form and `invariantDist` -/

section CanonicalForm

variable {𝒪 : Type u} {K : Type v} [CommRing 𝒪] [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]

private theorem vec2_mem_pi_smul_iff (π a b : 𝒪) :
    vec2 (K := K) a b ∈ π • (stdLattice 𝒪 K 2).toSubmodule ↔ π ∣ a ∧ π ∣ b := by
  rw [Submodule.mem_smul_pointwise_iff_exists]; constructor
  · rintro ⟨u, hu, huv⟩; obtain ⟨q₀, q₁, rfl⟩ := vec_eq_vec2 hu; rw [← vec2_smul] at huv
    exact ⟨⟨q₀, (IsFractionRing.injective 𝒪 K (by simpa [vec2] using congrFun huv 0)).symm⟩,
      ⟨q₁, (IsFractionRing.injective 𝒪 K (by simpa [vec2] using congrFun huv 1)).symm⟩⟩
  · rintro ⟨⟨q₀, rfl⟩, ⟨q₁, rfl⟩⟩
    exact ⟨vec2 q₀ q₁, vec2_mem_std q₀ q₁, (vec2_smul π q₀ q₁).symm⟩

private theorem vec2_mem_diagOneZPow_iff {π : 𝒪} (hπu : IsUnit (algebraMap 𝒪 K π))
    (k : ℕ) (a b : 𝒪) :
    vec2 (K := K) a b ∈ diagOneZPow π hπu (k : ℤ) • stdLattice 𝒪 K 2 ↔ π ^ k ∣ b := by
  rw [mem_smul_fullRankLattice_iff]; constructor
  · intro h; obtain ⟨q, hq⟩ := h 1
    simp only [diagOneZPow_inv, diagOneZPow_coe, Matrix.mulVec_diagonal, vec2, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, _root_.zpow_neg, zpow_natCast] at hq
    exact ⟨q, IsFractionRing.injective 𝒪 K
      (by rw [map_mul, map_pow, hq, mul_inv_cancel_left₀ (pow_ne_zero k hπu.ne_zero)])⟩
  · rintro ⟨q, rfl⟩ i; fin_cases i
    · exact ⟨a, by simp [Matrix.mulVec_diagonal, vec2]⟩
    · exact ⟨q, by simp [Matrix.mulVec_diagonal, vec2, _root_.zpow_neg,
        inv_mul_cancel_left₀ (pow_ne_zero k hπu.ne_zero)]⟩

private theorem gl_map_smul_stdLattice (u : GL (Fin 2) 𝒪) :
    GeneralLinearGroup.map (algebraMap 𝒪 K) u • stdLattice 𝒪 K 2 = stdLattice 𝒪 K 2 :=
  MulAction.mem_stabilizer_iff.1
    ((mem_stabilizer_stdLattice_iff_exists_gl_fractionRing (𝒪₀ := 𝒪) (K₀ := K)).2 ⟨u, rfl⟩)

private theorem gl_map_preserves_primitive (u : GL (Fin 2) 𝒪) (π : 𝒪)
    {L : FullRankLattice 𝒪 K 2} (hL : ¬ (L.toSubmodule ≤ π • (stdLattice 𝒪 K 2).toSubmodule)) :
    ¬ ((GeneralLinearGroup.map (algebraMap 𝒪 K) u • L).toSubmodule ≤
      π • (stdLattice 𝒪 K 2).toSubmodule) := by
  intro hle; apply hL
  have hin : (GeneralLinearGroup.map (algebraMap 𝒪 K) u⁻¹ •
      (GeneralLinearGroup.map (algebraMap 𝒪 K) u • L)).toSubmodule ≤
      π • (stdLattice 𝒪 K 2).toSubmodule := by
    rw [← gl_map_smul_stdLattice u⁻¹, smul_toSubmodule_eq]
    exact Submodule.map_mono (by simpa [gl_map_smul_stdLattice] using hle)
  rwa [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at hin

private theorem mem_stabilizer_std_of_vertex_eq {v} {g₁ g₂ : GL (Fin 2) K}
    (h₁ : g₁ • LatticeVertex.mk (stdLattice 𝒪 K 2) = v)
    (h₂ : g₂ • LatticeVertex.mk (stdLattice 𝒪 K 2) = v) :
    ∃ (c : Kˣ) (u : GL (Fin 2) 𝒪),
      GeneralLinearGroup.scalar (Fin 2) c * (g₁⁻¹ * g₂) =
        GeneralLinearGroup.map (algebraMap 𝒪 K) u := by
  have hstab : (g₁⁻¹ * g₂) • LatticeVertex.mk (stdLattice 𝒪 K 2) =
      LatticeVertex.mk (stdLattice 𝒪 K 2) := by rw [mul_smul, h₂, ← h₁, inv_smul_smul]
  rcases LatticeVertex.mk_eq_mk_iff.1 (by simpa using hstab) with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  simpa [eq_comm, MulAction.mem_stabilizer_iff, mul_smul, hc] using
    (mem_stabilizer_stdLattice_iff_exists_gl_fractionRing (𝒪₀ := 𝒪) (K₀ := K)).1
      (MulAction.mem_stabilizer_iff.2 (by rw [mul_smul, hc]))

variable [IsDomain 𝒪]

private theorem not_diagOneZPow_smul_stdLattice_le_pi (π : 𝒪) (hπ : Irreducible π) (k : ℕ) :
    ¬ ((diagOneZPow π (isUnit_algebraMap_of_irreducible (K := K) hπ) (k : ℤ) •
        stdLattice 𝒪 K 2).toSubmodule ≤ π • (stdLattice 𝒪 K 2).toSubmodule) := by
  intro hle
  have h10 : vec2 (𝒪 := 𝒪) (K := K) 1 0 ∈
      (diagOneZPow π (isUnit_algebraMap_of_irreducible (K := K) hπ) (k : ℤ) •
        stdLattice 𝒪 K 2).toSubmodule := by
    rw [FullRankLattice.mem_toSubmodule_iff, vec2_mem_diagOneZPow_iff]; exact dvd_zero _
  exact hπ.not_isUnit (isUnit_of_dvd_one ((vec2_mem_pi_smul_iff (K := K) π 1 0).1 (hle h10)).1)

variable [IsDiscreteValuationRing 𝒪]

private theorem dvd_iff_not_isUnit {π : 𝒪} (hπ : Irreducible π) (a : 𝒪) : π ∣ a ↔ ¬ IsUnit a := by
  rw [← Ideal.mem_span_singleton, ← hπ.maximalIdeal_eq, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]

private theorem exists_primitive_vec2 {π : 𝒪} (hπ : Irreducible π) {L : FullRankLattice 𝒪 K 2}
    (hle : L ≤ stdLattice 𝒪 K 2)
    (hprim : ¬ (L.toSubmodule ≤ π • (stdLattice 𝒪 K 2).toSubmodule)) :
    ∃ a b : 𝒪, vec2 (K := K) a b ∈ L.toSubmodule ∧ (IsUnit a ∨ IsUnit b) := by
  obtain ⟨v, hvL, hvnot⟩ : ∃ v ∈ L.toSubmodule, v ∉ π • (stdLattice 𝒪 K 2).toSubmodule := by
    by_contra h; push Not at h; exact hprim h
  obtain ⟨a, b, rfl⟩ := vec_eq_vec2 (hle hvL)
  refine ⟨a, b, hvL, ?_⟩; by_contra h; push Not at h
  exact hvnot ((vec2_mem_pi_smul_iff π a b).2
    ⟨(dvd_iff_not_isUnit hπ a).2 h.1, (dvd_iff_not_isUnit hπ b).2 h.2⟩)

/-- Every full-rank `𝒪`-lattice in `K^2` is homothetic to a primitive sublattice
`L' ≤ stdLattice 𝒪 K 2` (`¬ (L'.toSubmodule ≤ π • (stdLattice 𝒪 K 2).toSubmodule)`). -/
theorem exists_homothetic_primitive_le_stdLattice {π : 𝒪} (hπ : Irreducible π)
    (L : FullRankLattice 𝒪 K 2) :
    ∃ L' : FullRankLattice 𝒪 K 2, Homothetic L L' ∧ L' ≤ stdLattice 𝒪 K 2 ∧
      ¬ (L'.toSubmodule ≤ π • (stdLattice 𝒪 K 2).toSubmodule) := by
  classical
  obtain ⟨g, rfl⟩ := exists_smul_stdLattice L
  let S := Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ (g : Matrix (Fin 2) (Fin 2) K) p.1 p.2 ≠ 0
  have hSne : S.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have hg0 : (g : Matrix (Fin 2) (Fin 2) K) = 0 := Matrix.ext fun i j ↦ by
      by_contra hne; exact Finset.notMem_empty (i, j) (h ▸ Finset.mem_filter.2 ⟨by simp, hne⟩)
    have h1 : (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
      rw [← Units.val_one, ← mul_inv_cancel g, Units.val_mul, hg0, Matrix.zero_mul]
    exact one_ne_zero (congrFun (congrFun h1 0) 0)
  choose exp uc hexp using fun p (hp : p ∈ S) ↦
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ (Finset.mem_filter.1 hp).2
  let f : Fin 2 × Fin 2 → ℤ := fun p ↦ if hp : p ∈ S then exp p hp else 0
  obtain ⟨p₀, hp₀, hp₀_min⟩ := S.exists_min_image f hSne
  have hπu := isUnit_algebraMap_of_irreducible (K := K) hπ; let c : Kˣ := hπu.unit ^ (-f p₀)
  have hcK : (c : K) = (algebraMap 𝒪 K π) ^ (-f p₀) := by simp [c, IsUnit.unit_spec]
  refine ⟨GeneralLinearGroup.scalar (Fin 2) c • (g • stdLattice 𝒪 K 2), ⟨c, rfl⟩, ?_, ?_⟩
  · rw [← mul_smul, smul_stdLattice_le_stdLattice_iff]; intro i j
    by_cases h0 : (g : Matrix (Fin 2) (Fin 2) K) i j = 0
    · exact ⟨0, by simp [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, h0]⟩
    · have hij : (i, j) ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩
      have hle : f p₀ ≤ exp (i, j) hij := by simpa [f, hij] using hp₀_min (i, j) hij
      refine ⟨(uc (i, j) hij : 𝒪) * π ^ (exp (i, j) hij - f p₀).toNat, ?_⟩
      simp only [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        Matrix.diagonal_mul, map_mul, map_pow]
      rw [hexp (i, j) hij, Units.smul_def, Algebra.smul_def, mul_left_comm, hcK, ← zpow_natCast,
        Int.toNat_of_nonneg (sub_nonneg.2 hle), ← zpow_add₀ hπu.ne_zero]
      congr 2; ring
  · intro hle
    let w : Fin 2 → K := (c : K) • ((g : Matrix (Fin 2) (Fin 2) K) *ᵥ Pi.single p₀.2 (1 : K))
    have hw_mem :
        w ∈ (GeneralLinearGroup.scalar (Fin 2) c • (g • stdLattice 𝒪 K 2)).toSubmodule := by
      rw [FullRankLattice.mem_toSubmodule_iff, mem_scalar_smul_fullRankLattice_iff,
        mem_smul_fullRankLattice_iff_exists]
      exact ⟨Pi.single p₀.2 (1 : K), single_one_mem_stdSubmodule p₀.2,
        by simp [w, smul_smul, Units.val_inv_eq_inv_val]⟩
    rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 (hle hw_mem) with ⟨u, hu, huw⟩
    obtain ⟨a₀, a₁, rfl⟩ := vec_eq_vec2 hu
    have hw_mul : w p₀.1 = algebraMap 𝒪 K (uc p₀ hp₀ : 𝒪) := by
      simp only [w, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply]
      rw [hexp p₀ hp₀, Units.smul_def, Algebra.smul_def, mul_left_comm, hcK,
        show f p₀ = exp p₀ hp₀ from dite_eq_left hp₀, ← zpow_add₀ hπu.ne_zero, neg_add_cancel,
        zpow_zero, mul_one]
    have hpi : algebraMap 𝒪 K (π * ![a₀, a₁] p₀.1) = algebraMap 𝒪 K (uc p₀ hp₀ : 𝒪) := by
      rw [← hw_mul, ← congrFun huw p₀.1, Pi.smul_apply, Algebra.smul_def, map_mul]
      congr 1; generalize p₀.1 = i₀; fin_cases i₀ <;> rfl
    exact hπ.not_isUnit (isUnit_of_dvd_unit
      ⟨![a₀, a₁] p₀.1, (IsFractionRing.injective 𝒪 K hpi).symm⟩ (uc p₀ hp₀).isUnit)

/-- Canonical Smith-type form of a primitive sublattice of `stdLattice 𝒪 K 2`: if
`L' ≤ stdLattice 𝒪 K 2` and `¬ (L'.toSubmodule ≤ π • (stdLattice 𝒪 K 2).toSubmodule)`, then
`L' = (map u * diag(1, π^k)) • stdLattice 𝒪 K 2` for some `u : GL (Fin 2) 𝒪` and `k : ℕ`. -/
theorem eq_map_mul_diagOneZPow_of_primitive {π : 𝒪} (hπ : Irreducible π)
    {L' : FullRankLattice 𝒪 K 2} (hle : L' ≤ stdLattice 𝒪 K 2)
    (hprim : ¬ (L'.toSubmodule ≤ π • (stdLattice 𝒪 K 2).toSubmodule)) :
    ∃ (u : GL (Fin 2) 𝒪) (k : ℕ),
      L' = (GeneralLinearGroup.map (algebraMap 𝒪 K) u *
        diagOneZPow π (isUnit_algebraMap_of_irreducible (K := K) hπ) k) • stdLattice 𝒪 K 2 := by
  obtain ⟨a, b, hvL, hcase⟩ := exists_primitive_vec2 hπ hle hprim
  obtain ⟨u, hu⟩ : ∃ u : GL (Fin 2) 𝒪, (u : Matrix (Fin 2) (Fin 2) 𝒪) *ᵥ ![1, 0] = ![a, b] := by
    rcases hcase with ha | hb
    · refine ⟨gl2 a 0 b 1 (by simpa using ha), ?_⟩
      change mat2 a 0 b 1 *ᵥ ![1, 0] = ![a, b]; rw [mat2_mulVec]; simp
    · refine ⟨gl2 a 1 b 0 (by simpa using hb.neg), ?_⟩
      change mat2 a 1 b 0 *ᵥ ![1, 0] = ![a, b]; rw [mat2_mulVec]; simp
  let gu := GeneralLinearGroup.map (algebraMap 𝒪 K) u; let M : FullRankLattice 𝒪 K 2 := gu⁻¹ • L'
  have hM_le : M ≤ stdLattice 𝒪 K 2 := (smul_fullRankLattice_le_iff gu⁻¹).2 hle |>.trans_eq
    (by simpa [gu, map_inv] using gl_map_smul_stdLattice (𝒪 := 𝒪) (K := K) u⁻¹)
  have he0_M : vec2 (𝒪 := 𝒪) (K := K) 1 0 ∈ M.toSubmodule := by
    rw [FullRankLattice.mem_toSubmodule_iff, mem_smul_fullRankLattice_iff, inv_inv]
    have hgu : (gu : Matrix (Fin 2) (Fin 2) K) *ᵥ vec2 (𝒪 := 𝒪) (K := K) 1 0 = vec2 a b := by
      ext i; have hm : ((gu : Matrix (Fin 2) (Fin 2) K) *ᵥ vec2 (𝒪 := 𝒪) (K := K) 1 0) i =
          algebraMap 𝒪 K (((u : Matrix (Fin 2) (Fin 2) 𝒪) *ᵥ ![1, 0]) i) := by
        fin_cases i <;> simp [gu, vec2, Matrix.mulVec, dotProduct]
      rw [hm, congrFun hu i]; fin_cases i <;> rfl
    rwa [hgu]
  let I : Ideal 𝒪 :=
    { carrier := {y : 𝒪 | vec2 (𝒪 := 𝒪) (K := K) 0 y ∈ M}
      zero_mem' := by
        have h0 : vec2 (𝒪 := 𝒪) (K := K) 0 0 = 0 := by ext i; fin_cases i <;> simp [vec2]
        change vec2 (K := K) 0 0 ∈ M; rw [h0]; exact M.toSubmodule.zero_mem
      add_mem' := fun h₁ h₂ ↦ by
        change vec2 (K := K) 0 (_ + _) ∈ M; simpa using vec2_basis_mem (L := M) h₁ h₂ 1 1
      smul_mem' := fun r {y} h ↦ by
        change vec2 (K := K) 0 (r * y) ∈ M; simpa using vec2_basis_mem (L := M) h h r 0 }
  have hI_ne_bot : I ≠ ⊥ := by
    obtain ⟨h, hh⟩ := exists_smul_stdLattice M
    let w : Fin 2 → K := (h⁻¹ : GL (Fin 2) K).val *ᵥ ![0, 1]
    obtain ⟨n₀, d₀, hd₀, h0⟩ := IsFractionRing.div_surjective 𝒪 (w 0)
    obtain ⟨n₁, d₁, hd₁, h1⟩ := IsFractionRing.div_surjective 𝒪 (w 1)
    have hd₀_ne := mem_nonZeroDivisors_iff_ne_zero.1 hd₀
    have hd₁_ne := mem_nonZeroDivisors_iff_ne_zero.1 hd₁
    have hd0K : algebraMap 𝒪 K d₀ ≠ 0 := by simpa using (IsFractionRing.injective 𝒪 K).ne hd₀_ne
    have hd1K : algebraMap 𝒪 K d₁ ≠ 0 := by simpa using (IsFractionRing.injective 𝒪 K).ne hd₁_ne
    have hdw0 : (algebraMap 𝒪 K (d₀ * d₁) • w) 0 = algebraMap 𝒪 K (n₀ * d₁) := by
      rw [Pi.smul_apply, smul_eq_mul, ← h0]; simp only [map_mul]; field_simp [hd0K]
    have hdw1 : (algebraMap 𝒪 K (d₀ * d₁) • w) 1 = algebraMap 𝒪 K (n₁ * d₀) := by
      rw [Pi.smul_apply, smul_eq_mul, ← h1]; simp only [map_mul]; field_simp [hd1K]
    have hd_mem : vec2 (𝒪 := 𝒪) (K := K) 0 (d₀ * d₁) ∈ M := by
      rw [← hh, mem_smul_fullRankLattice_iff, show (h⁻¹ : GL (Fin 2) K).val *ᵥ
          vec2 (𝒪 := 𝒪) (K := K) 0 (d₀ * d₁) = algebraMap 𝒪 K (d₀ * d₁) • w from by
        rw [← Matrix.mulVec_smul]; congr 1; ext i; fin_cases i <;> simp [vec2]]
      intro i; fin_cases i <;> [exact ⟨n₀ * d₁, hdw0.symm⟩; exact ⟨n₁ * d₀, hdw1.symm⟩]
    exact fun hbot ↦ mul_ne_zero hd₀_ne hd₁_ne (Ideal.mem_bot.1 (hbot ▸ hd_mem))
  obtain ⟨k, hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI_ne_bot hπ
  have hπu := isUnit_algebraMap_of_irreducible (K := K) hπ
  have hM_eq : M = diagOneZPow π hπu k • stdLattice 𝒪 K 2 := by
    ext x; constructor
    · intro hx; obtain ⟨x₀, x₁, rfl⟩ := vec_eq_vec2 (hM_le hx)
      have hx1_I : x₁ ∈ I := by
        change vec2 (K := K) 0 x₁ ∈ M; simpa using vec2_basis_mem (L := M) hx he0_M 1 (-x₀)
      exact (vec2_mem_diagOneZPow_iff hπu k x₀ x₁).2 ((hk ▸ Ideal.mem_span_singleton).1 hx1_I)
    · intro hx; obtain ⟨x₀, x₁, rfl⟩ := vec_eq_vec2 ((diagOneZPow_smul_stdLattice_le π hπu k) hx)
      have hx1_I : x₁ ∈ I :=
        (hk ▸ Ideal.mem_span_singleton).2 ((vec2_mem_diagOneZPow_iff hπu k x₀ x₁).1 hx)
      simpa using vec2_basis_mem (L := M) he0_M hx1_I x₀ 1
  exact ⟨u, k, by rw [← smul_inv_smul gu L', show gu⁻¹ • L' = M from rfl, hM_eq, ← mul_smul]⟩

/-- Two homothetic primitive sublattices of `stdLattice 𝒪 K 2` are equal. -/
theorem eq_of_homothetic_of_primitive {π : 𝒪} (hπ : Irreducible π)
    {L₁ L₂ : FullRankLattice 𝒪 K 2} (hL₁le : L₁ ≤ stdLattice 𝒪 K 2)
    (hL₁prim : ¬ (L₁.toSubmodule ≤ π • (stdLattice 𝒪 K 2).toSubmodule))
    (hL₂le : L₂ ≤ stdLattice 𝒪 K 2)
    (hL₂prim : ¬ (L₂.toSubmodule ≤ π • (stdLattice 𝒪 K 2).toSubmodule))
    (hhom : Homothetic L₁ L₂) : L₁ = L₂ := by
  have nonpos_of : ∀ {A B : FullRankLattice 𝒪 K 2} {c : Kˣ} {m : ℤ} {u : 𝒪ˣ},
      GeneralLinearGroup.scalar (Fin 2) c • A = B →
      (c : K) = algebraMap 𝒪 K (u : 𝒪) * (algebraMap 𝒪 K π) ^ m →
      A ≤ stdLattice 𝒪 K 2 → ¬ (B.toSubmodule ≤ π • (stdLattice 𝒪 K 2).toSubmodule) → m ≤ 0 := by
    intro A B c m u hc hcu hAle hBprim; by_contra hm_pos
    obtain ⟨n', hn⟩ : ∃ n' : ℕ, m = (n' + 1 : ℕ) := ⟨(m - 1).toNat, by omega⟩
    apply hBprim; intro v hv
    rcases (mem_smul_fullRankLattice_iff_exists.1 (hc ▸ hv)) with ⟨w, hw, rfl⟩
    have hsc : ((GeneralLinearGroup.scalar (Fin 2) c : GL (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) *ᵥ w = (c : K) • w := by
      ext i; simp [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    have hpow : (c : K) = algebraMap 𝒪 K π * algebraMap 𝒪 K ((u : 𝒪) * π ^ n') := by
      rw [hcu, hn, zpow_natCast, pow_succ', map_mul, map_pow]; ring
    rw [hsc, hpow, mul_smul, algebraMap_smul (R := 𝒪) K, algebraMap_smul (R := 𝒪) K]
    exact Submodule.smul_mem_pointwise_smul _ π _
      ((stdLattice 𝒪 K 2).toSubmodule.smul_mem _ (hAle hw))
  rcases hhom with ⟨c, hc⟩
  obtain ⟨m, u, hcu⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ c.ne_zero
  rw [Units.smul_def, Algebra.smul_def] at hcu
  have hpiu := isUnit_algebraMap_of_irreducible (K := K) hπ
  have hm_nonpos : m ≤ 0 := nonpos_of hc hcu hL₁le hL₂prim
  have hc_sym : GeneralLinearGroup.scalar (Fin 2) c⁻¹ • L₂ = L₁ := by
    rw [← hc, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  have hcinv_u : (↑c⁻¹ : K) = algebraMap 𝒪 K ((u⁻¹ : 𝒪ˣ) : 𝒪) * (algebraMap 𝒪 K π) ^ (-m) := by
    rw [Units.val_inv_eq_inv_val]; apply inv_eq_of_mul_eq_one_right
    rw [hcu, mul_mul_mul_comm, ← map_mul, Units.mul_inv, map_one, ← zpow_add₀ hpiu.ne_zero,
      add_neg_cancel, zpow_zero, mul_one]
  have hm_nonneg : 0 ≤ m := by have := nonpos_of hc_sym hcinv_u hL₂le hL₁prim; omega
  have hcinv_eq : (↑c⁻¹ : K) = algebraMap 𝒪 K ((u⁻¹ : 𝒪ˣ) : 𝒪) := by
    simpa [le_antisymm hm_nonpos hm_nonneg] using hcinv_u
  rw [← hc]; ext v; rw [mem_scalar_smul_fullRankLattice_iff]; constructor
  · intro hv; rw [hcinv_eq, algebraMap_smul (R := 𝒪) K]; exact L₁.toSubmodule.smul_mem _ hv
  · intro hv; rw [← show (u : 𝒪) • ((↑c⁻¹ : K) • v) = v by
      rw [hcinv_eq, algebraMap_smul (R := 𝒪) K, smul_smul, Units.mul_inv, one_smul]]
    exact L₁.toSubmodule.smul_mem (u : 𝒪) hv

/-- Uniqueness of the invariant factor exponent `k : ℕ` in the canonical form of a primitive
sublattice. -/
theorem eq_of_map_mul_diagOneZPow_eq {π : 𝒪} (hπ : Irreducible π)
    {u₁ u₂ : GL (Fin 2) 𝒪} {k₁ k₂ : ℕ}
    (h : (GeneralLinearGroup.map (algebraMap 𝒪 K) u₁ *
        diagOneZPow π (isUnit_algebraMap_of_irreducible (K := K) hπ) k₁) • stdLattice 𝒪 K 2 =
      (GeneralLinearGroup.map (algebraMap 𝒪 K) u₂ *
        diagOneZPow π (isUnit_algebraMap_of_irreducible (K := K) hπ) k₂) • stdLattice 𝒪 K 2) :
    k₁ = k₂ := by
  let g₁ := GeneralLinearGroup.map (algebraMap 𝒪 K) u₁ *
    diagOneZPow π (isUnit_algebraMap_of_irreducible (K := K) hπ) k₁
  let g₂ := GeneralLinearGroup.map (algebraMap 𝒪 K) u₂ *
    diagOneZPow π (isUnit_algebraMap_of_irreducible (K := K) hπ) k₂
  obtain ⟨w, hw⟩ :=
    (mem_stabilizer_stdLattice_iff_exists_gl_fractionRing (𝒪₀ := 𝒪) (K₀ := K)).1
      (MulAction.mem_stabilizer_iff.2 (by rw [mul_smul, ← h, inv_smul_smul]))
  have hdet := congrArg (fun x : GL (Fin 2) K ↦ Matrix.det (x : Matrix (Fin 2) (Fin 2) K))
    (show g₁ * GeneralLinearGroup.map (algebraMap 𝒪 K) w = g₂ by rw [hw, mul_inv_cancel_left])
  have hdet_gl : ∀ z : GL (Fin 2) 𝒪,
      Matrix.det ((GeneralLinearGroup.map (algebraMap 𝒪 K) z : GL (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) =
        algebraMap 𝒪 K ((Matrix.GeneralLinearGroup.det z : 𝒪ˣ) : 𝒪) := fun z ↦ by
    change Matrix.det ((algebraMap 𝒪 K).mapMatrix (z : Matrix (Fin 2) (Fin 2) 𝒪)) = _
    rw [← RingHom.map_det]; rfl
  have hdet_d : ∀ k : ℕ,
      Matrix.det ((diagOneZPow π (isUnit_algebraMap_of_irreducible (K := K) hπ) (k : ℤ) :
        GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = algebraMap 𝒪 K (π ^ k) := fun k ↦ by
    rw [diagOneZPow_coe, Matrix.det_diagonal, Fin.prod_univ_two]; simp
  simp only [g₁, g₂, Units.val_mul, Matrix.det_mul, hdet_gl, hdet_d] at hdet
  exact IsDiscreteValuationRing.unit_mul_pow_congr_pow hπ hπ
    (Matrix.GeneralLinearGroup.det u₁ * Matrix.GeneralLinearGroup.det w)
    (Matrix.GeneralLinearGroup.det u₂) k₁ k₂
    (IsFractionRing.injective 𝒪 K
      (by simpa [map_mul, mul_assoc, mul_left_comm, mul_comm] using hdet))

private theorem exists_invariantDist (π : 𝒪) (hπ : Irreducible π)
    (v₁ v₂ : LatticeVertex 𝒪 K 2) :
    ∃ (k : ℕ) (g : GL (Fin 2) K),
      g • LatticeVertex.mk (stdLattice 𝒪 K 2) = v₁ ∧
      g • LatticeVertex.mk
        (diagOneZPow π (isUnit_algebraMap_of_irreducible (K := K) hπ) k • stdLattice 𝒪 K 2) =
        v₂ := by
  obtain ⟨g₀, hg₀⟩ :=
    MulAction.exists_smul_eq (GL (Fin 2) K) (LatticeVertex.mk (stdLattice 𝒪 K 2)) v₁
  obtain ⟨L₂, hL₂⟩ := LatticeVertex.mk_surjective (g₀⁻¹ • v₂)
  obtain ⟨L', hhom, hle, hprim⟩ := exists_homothetic_primitive_le_stdLattice hπ L₂
  obtain ⟨u, k, rfl⟩ := eq_map_mul_diagOneZPow_of_primitive hπ hle hprim
  exact ⟨k, g₀ * GeneralLinearGroup.map (algebraMap 𝒪 K) u,
    by rw [mul_smul, LatticeVertex.smul_mk, gl_map_smul_stdLattice, hg₀],
    by rw [mul_smul, LatticeVertex.smul_mk, ← mul_smul, ← LatticeVertex.mk_eq_mk_iff.2 hhom,
      hL₂, smul_inv_smul]⟩

/-- The **invariant factor distance** between `v₁, v₂ : LatticeVertex 𝒪 K 2` over a DVR `𝒪` with
uniformizer `π`: the unique `k : ℕ` with `(v₁, v₂)` in the `GL_2(K)`-orbit of
`([stdLattice 𝒪 K 2], [diag(1, π^k) • stdLattice 𝒪 K 2])`. -/
noncomputable def invariantDist (π : 𝒪) (hπ : Irreducible π) (v₁ v₂ : LatticeVertex 𝒪 K 2) : ℕ :=
  Classical.choose (exists_invariantDist π hπ v₁ v₂)

theorem invariantDist_spec (π : 𝒪) (hπ : Irreducible π) (v₁ v₂ : LatticeVertex 𝒪 K 2) :
    ∃ g : GL (Fin 2) K,
      g • LatticeVertex.mk (stdLattice 𝒪 K 2) = v₁ ∧
      g • LatticeVertex.mk
        (diagOneZPow π (isUnit_algebraMap_of_irreducible (K := K) hπ) (invariantDist π hπ v₁ v₂) •
          stdLattice 𝒪 K 2) = v₂ :=
  Classical.choose_spec (exists_invariantDist π hπ v₁ v₂)

private theorem invariantDist_unique {π : 𝒪} (hπ : Irreducible π) {v₁ v₂ : LatticeVertex 𝒪 K 2}
    {k₁ k₂ : ℕ}
    (h₁ : ∃ g : GL (Fin 2) K, g • LatticeVertex.mk (stdLattice 𝒪 K 2) = v₁ ∧
      g • LatticeVertex.mk
        (diagOneZPow π (isUnit_algebraMap_of_irreducible (K := K) hπ) k₁ • stdLattice 𝒪 K 2) = v₂)
    (h₂ : ∃ g : GL (Fin 2) K, g • LatticeVertex.mk (stdLattice 𝒪 K 2) = v₁ ∧
      g • LatticeVertex.mk
        (diagOneZPow π (isUnit_algebraMap_of_irreducible (K := K) hπ) k₂ • stdLattice 𝒪 K 2) =
        v₂) : k₁ = k₂ := by
  rcases h₁ with ⟨g₁, rfl, h₁v₂⟩; rcases h₂ with ⟨g₂, hg₂v₁, hg₂v₂⟩
  obtain ⟨c, u, hu⟩ := mem_stabilizer_std_of_vertex_eq rfl hg₂v₁
  have hπu := isUnit_algebraMap_of_irreducible (K := K) hπ
  have hL₂_hom : Homothetic (diagOneZPow π hπu k₁ • stdLattice 𝒪 K 2)
      ((GeneralLinearGroup.map (algebraMap 𝒪 K) u * diagOneZPow π hπu k₂) •
        stdLattice 𝒪 K 2) := by
    rw [← LatticeVertex.mk_eq_mk_iff]
    calc LatticeVertex.mk (diagOneZPow π hπu k₁ • stdLattice 𝒪 K 2)
        = (g₁⁻¹ * g₂) • LatticeVertex.mk (diagOneZPow π hπu k₂ • stdLattice 𝒪 K 2) := by
          rw [mul_smul, hg₂v₂, ← h₁v₂, inv_smul_smul]
      _ = LatticeVertex.mk ((GeneralLinearGroup.scalar (Fin 2) c * (g₁⁻¹ * g₂)) •
            (diagOneZPow π hπu k₂ • stdLattice 𝒪 K 2)) := by
          rw [LatticeVertex.smul_mk, ← LatticeVertex.mk_scalar_smul c, ← mul_smul]
      _ = _ := by rw [hu, mul_smul]
  have hle₂ : (GeneralLinearGroup.map (algebraMap 𝒪 K) u * diagOneZPow π hπu k₂) •
      stdLattice 𝒪 K 2 ≤ stdLattice 𝒪 K 2 := by
    rw [mul_smul]; exact ((smul_fullRankLattice_le_iff _).2
      (diagOneZPow_smul_stdLattice_le π _ k₂)).trans_eq (gl_map_smul_stdLattice u)
  have hprim₂ : ¬ (((GeneralLinearGroup.map (algebraMap 𝒪 K) u * diagOneZPow π hπu k₂) •
      stdLattice 𝒪 K 2).toSubmodule ≤ π • (stdLattice 𝒪 K 2).toSubmodule) := by
    rw [mul_smul]
    exact gl_map_preserves_primitive u π (not_diagOneZPow_smul_stdLattice_le_pi π hπ k₂)
  have h_eq : (GeneralLinearGroup.map (algebraMap 𝒪 K) (1 : GL (Fin 2) 𝒪) *
        diagOneZPow π hπu k₁) • stdLattice 𝒪 K 2 =
      (GeneralLinearGroup.map (algebraMap 𝒪 K) u * diagOneZPow π hπu k₂) •
        stdLattice 𝒪 K 2 := by
    rw [map_one, one_mul]
    exact eq_of_homothetic_of_primitive hπ (diagOneZPow_smul_stdLattice_le π _ k₁)
      (not_diagOneZPow_smul_stdLattice_le_pi π hπ k₁) hle₂ hprim₂ hL₂_hom
  exact eq_of_map_mul_diagOneZPow_eq hπ h_eq

theorem invariantDist_eq_iff (π : 𝒪) (hπ : Irreducible π) (v₁ v₂ : LatticeVertex 𝒪 K 2)
    (k : ℕ) :
    invariantDist π hπ v₁ v₂ = k ↔
      ∃ g : GL (Fin 2) K, g • LatticeVertex.mk (stdLattice 𝒪 K 2) = v₁ ∧
        g • LatticeVertex.mk (diagOneZPow π (isUnit_algebraMap_of_irreducible (K := K) hπ) k •
          stdLattice 𝒪 K 2) = v₂ :=
  ⟨by rintro rfl; exact invariantDist_spec π hπ v₁ v₂,
   fun hk ↦ invariantDist_unique hπ (invariantDist_spec π hπ v₁ v₂) hk⟩

@[simp]
theorem invariantDist_smul (π : 𝒪) (hπ : Irreducible π) (g : GL (Fin 2) K)
    (v₁ v₂ : LatticeVertex 𝒪 K 2) :
    invariantDist π hπ (g • v₁) (g • v₂) = invariantDist π hπ v₁ v₂ := by
  rw [invariantDist_eq_iff]; obtain ⟨h, hh₁, hh₂⟩ := invariantDist_spec π hπ v₁ v₂
  exact ⟨g * h, by rw [mul_smul, hh₁], by rw [mul_smul, hh₂]⟩

theorem invariantDist_symm (π : 𝒪) (hπ : Irreducible π) (v₁ v₂ : LatticeVertex 𝒪 K 2) :
    invariantDist π hπ v₁ v₂ = invariantDist π hπ v₂ v₁ := by
  symm; rw [invariantDist_eq_iff]; obtain ⟨g, hg₁, hg₂⟩ := invariantDist_spec π hπ v₁ v₂
  have hπu := isUnit_algebraMap_of_irreducible (K := K) hπ; let k := invariantDist π hπ v₁ v₂
  let swap := gl2 (0 : 𝒪) 1 1 0 (by simp)
  have hconj : diagOneZPow π hπu k * GeneralLinearGroup.map (algebraMap 𝒪 K) swap *
        diagOneZPow π hπu k =
      GeneralLinearGroup.scalar (Fin 2) (hπu.unit ^ k) *
        GeneralLinearGroup.map (algebraMap 𝒪 K) swap := by
    have hsw : (GeneralLinearGroup.map (algebraMap 𝒪 K) swap : Matrix (Fin 2) (Fin 2) K) =
        mat2 0 1 1 0 := by simp only [swap, gl2_map, map_zero, map_one]
    ext1; simp only [Units.val_mul, diagOneZPow_eq_mat2, hsw, scalar_eq_mat2,
      Units.val_pow_eq_pow_val, IsUnit.unit_spec, zpow_natCast, mat2_mul, mul_one, one_mul,
      mul_zero, zero_mul, add_zero, zero_add]
  exact ⟨g * diagOneZPow π hπu k * GeneralLinearGroup.map (algebraMap 𝒪 K) swap,
    by rw [mul_smul, mul_smul, LatticeVertex.smul_mk, gl_map_smul_stdLattice,
      LatticeVertex.smul_mk, hg₂],
    by rw [mul_assoc g, mul_smul, LatticeVertex.smul_mk, ← mul_smul, hconj, mul_smul,
      LatticeVertex.mk_scalar_smul, gl_map_smul_stdLattice, hg₁]⟩

@[simp]
theorem invariantDist_self (π : 𝒪) (hπ : Irreducible π) (v : LatticeVertex 𝒪 K 2) :
    invariantDist π hπ v v = 0 := by
  rw [invariantDist_eq_iff]
  obtain ⟨g, hg⟩ :=
    MulAction.exists_smul_eq (GL (Fin 2) K) (LatticeVertex.mk (stdLattice 𝒪 K 2)) v
  exact ⟨g, hg, by simpa using hg⟩

@[simp]
theorem invariantDist_eq_zero_iff (π : 𝒪) (hπ : Irreducible π) (v₁ v₂ : LatticeVertex 𝒪 K 2) :
    invariantDist π hπ v₁ v₂ = 0 ↔ v₁ = v₂ :=
  ⟨fun h0 ↦ by
    obtain ⟨g, hg₁, hg₂⟩ := (invariantDist_eq_iff π hπ v₁ v₂ 0).1 h0; simpa [hg₁] using hg₂,
   by rintro rfl; exact invariantDist_self π hπ v₁⟩

@[simp]
theorem invariantDist_std_diagOneZPow (π : 𝒪) (hπ : Irreducible π) (k : ℕ) :
    invariantDist π hπ (LatticeVertex.mk (stdLattice 𝒪 K 2))
      (LatticeVertex.mk (diagOneZPow π (isUnit_algebraMap_of_irreducible (K := K) hπ) k •
        stdLattice 𝒪 K 2)) = k := by
  rw [invariantDist_eq_iff]; exact ⟨1, one_smul _ _, one_smul _ _⟩

end CanonicalForm

/-! ### 2. Parent uniqueness and neighbor distance dichotomy -/

section ParentUniqueness

variable {𝒪 : Type u} {K : Type v} [CommRing 𝒪] [IsDomain 𝒪] [Field K] [Algebra 𝒪 K]
  [IsFractionRing 𝒪 K]

private theorem exists_sandwiched_of_isAdjacent_std {π : 𝒪} (hπ : Irreducible π)
    {w : LatticeVertex 𝒪 K 2} (hadj : IsAdjacent π (LatticeVertex.mk (stdLattice 𝒪 K 2)) w) :
    ∃ L : FullRankLattice 𝒪 K 2, LatticeVertex.mk L = w ∧
      π • (stdLattice 𝒪 K 2).toSubmodule ≤ L.toSubmodule ∧ L ≤ stdLattice 𝒪 K 2 ∧
      ¬ (L.toSubmodule ≤ π • (stdLattice 𝒪 K 2).toSubmodule) := by
  have hπu := isUnit_algebraMap_of_irreducible (K := K) hπ
  rcases hadj with ⟨hne, L₁, L₂, hL₁, hL₂, hπL, hL⟩
  rcases LatticeVertex.mk_eq_mk_iff.1 hL₁.symm with ⟨c, rfl⟩
  let L := GeneralLinearGroup.scalar (Fin 2) c⁻¹ • L₂
  have hL_mk : LatticeVertex.mk L = w := (LatticeVertex.mk_scalar_smul c⁻¹ L₂).trans hL₂
  have hsub1 : π • (stdLattice 𝒪 K 2).toSubmodule ≤ L.toSubmodule := by
    rintro x hx; rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx with ⟨y, hy, rfl⟩
    have hy' : (c : K) • y ∈
        (GeneralLinearGroup.scalar (Fin 2) c • stdLattice 𝒪 K 2).toSubmodule := by
      rw [FullRankLattice.mem_toSubmodule_iff, mem_scalar_smul_fullRankLattice_iff]
      simpa [Units.val_inv_eq_inv_val, smul_smul, inv_mul_cancel₀ c.ne_zero] using hy
    have hpi := hπL (Submodule.smul_mem_pointwise_smul _ π _ hy')
    rw [FullRankLattice.mem_toSubmodule_iff, ← algebraMap_smul (R := 𝒪) K π ((c : K) • y),
      smul_comm] at hpi
    rw [FullRankLattice.mem_toSubmodule_iff, mem_scalar_smul_fullRankLattice_iff,
      ← algebraMap_smul (R := 𝒪) K π y]
    simpa [Units.val_inv_eq_inv_val, smul_smul, inv_mul_cancel₀ c.ne_zero] using hpi
  have hsub2 : L ≤ stdLattice 𝒪 K 2 :=
    (smul_fullRankLattice_le_iff (GeneralLinearGroup.scalar (Fin 2) c)).1
      (by simpa [L, ← mul_smul, ← map_mul] using FullRankLattice.toSubmodule_le_iff.1 hL)
  refine ⟨L, hL_mk, hsub1, hsub2, fun hle ↦ hne ?_⟩
  have hLeq : L = GeneralLinearGroup.scalar (Fin 2) hπu.unit • stdLattice 𝒪 K 2 :=
    FullRankLattice.toSubmodule_injective
      ((le_antisymm hle hsub1).trans (toSubmodule_scalar_smul_eq_smul π hπu.unit rfl _).symm)
  rw [← hL_mk, hLeq, LatticeVertex.mk_scalar_smul]

variable [IsDiscreteValuationRing 𝒪]

/-- Over a DVR `𝒪` with uniformizer `π`, two Bruhat–Tits vertices in `LatticeVertex 𝒪 K 2` are
`π`-adjacent iff their invariant factor distance is `1`. -/
theorem isAdjacent_iff_invariantDist_eq_one {π : 𝒪} (hπ : Irreducible π)
    {v₁ v₂ : LatticeVertex 𝒪 K 2} :
    IsAdjacent π v₁ v₂ ↔ invariantDist π hπ v₁ v₂ = 1 := by
  have hπu := isUnit_algebraMap_of_irreducible (K := K) hπ; constructor
  · intro hadj; obtain ⟨g, hg₁, hg₂⟩ := invariantDist_spec π hπ v₁ v₂
    have hadj0 : IsAdjacent π (LatticeVertex.mk (stdLattice 𝒪 K 2))
        (LatticeVertex.mk (diagOneZPow π hπu (invariantDist π hπ v₁ v₂) • stdLattice 𝒪 K 2)) := by
      rwa [← isAdjacent_smul_iff π g, hg₁, hg₂]
    obtain ⟨L₂', hL₂', hsub1, hsub2, hprim2⟩ := exists_sandwiched_of_isAdjacent_std hπ hadj0
    have hL₂'_eq := eq_of_homothetic_of_primitive hπ hsub2 hprim2
      (diagOneZPow_smul_stdLattice_le π _ _) (not_diagOneZPow_smul_stdLattice_le_pi π hπ _)
      (LatticeVertex.mk_eq_mk_iff.1 hL₂')
    have h0π : vec2 (𝒪 := 𝒪) (K := K) 0 π ∈
        (diagOneZPow π hπu (invariantDist π hπ v₁ v₂) • stdLattice 𝒪 K 2).toSubmodule := by
      rw [← hL₂'_eq]; simpa using pi_smul_vec2_mem hsub1 0 1
    rcases (vec2_mem_diagOneZPow_iff hπu _ 0 π).1 h0π with ⟨r, hr⟩
    have hk_ne_0 : invariantDist π hπ v₁ v₂ ≠ 0 := fun h0 ↦ hadj0.ne (by rw [h0]; simp)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne_0; rw [hm] at hr ⊢
    have hm0 : m = 0 := by
      by_contra hm_ne; rw [pow_succ', mul_assoc] at hr
      have h1 : π ^ m * r = 1 := mul_left_cancel₀ hπ.ne_zero (by simpa [mul_assoc] using hr.symm)
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne; rw [pow_succ', mul_assoc] at h1
      exact hπ.not_isUnit (isUnit_of_dvd_one ⟨π ^ m' * r, h1.symm⟩)
    simp [hm0]
  · intro h1; obtain ⟨g, rfl, hg₂⟩ := (invariantDist_eq_iff π hπ v₁ v₂ 1).1 h1
    rw [← hg₂, isAdjacent_smul_iff]
    refine ⟨fun heq ↦ by
      have h01 := invariantDist_std_diagOneZPow (𝒪 := 𝒪) (K := K) π hπ 1
      rw [← heq, invariantDist_self] at h01; omega,
      stdLattice 𝒪 K 2, diagOneZPow π hπu (1 : ℕ) • stdLattice 𝒪 K 2, rfl, rfl, ?_,
      FullRankLattice.toSubmodule_le_iff.2 (diagOneZPow_smul_stdLattice_le π hπu 1)⟩
    intro x hx; rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx with ⟨u, hu, rfl⟩
    obtain ⟨a, b, rfl⟩ := vec_eq_vec2 hu
    rw [← vec2_smul, FullRankLattice.mem_toSubmodule_iff, vec2_mem_diagOneZPow_iff]
    exact ⟨b, by simp⟩

private theorem adj_diagOneZPow_characterization {π : 𝒪} (hπ : Irreducible π) (k : ℕ)
    (hk : 1 ≤ k) {w : LatticeVertex 𝒪 K 2}
    (hadj : IsAdjacent π (LatticeVertex.mk
      (diagOneZPow π (isUnit_algebraMap_of_irreducible (K := K) hπ) k • stdLattice 𝒪 K 2)) w) :
    (w = LatticeVertex.mk (diagOneZPow π (isUnit_algebraMap_of_irreducible (K := K) hπ)
        (k - 1 : ℕ) • stdLattice 𝒪 K 2) ∧
      invariantDist π hπ (LatticeVertex.mk (stdLattice 𝒪 K 2)) w = k - 1) ∨
      invariantDist π hπ (LatticeVertex.mk (stdLattice 𝒪 K 2)) w = k + 1 := by
  have hπu := isUnit_algebraMap_of_irreducible (K := K) hπ
  obtain ⟨h, hh₁, hh₂⟩ := (invariantDist_eq_iff π hπ _ w 1).1
    ((isAdjacent_iff_invariantDist_eq_one hπ).1 hadj)
  obtain ⟨c, u, hu⟩ := mem_stabilizer_std_of_vertex_eq (one_smul (GL (Fin 2) K) _)
    (show ((diagOneZPow π hπu k)⁻¹ * h) • LatticeVertex.mk (stdLattice 𝒪 K 2) =
      LatticeVertex.mk (stdLattice 𝒪 K 2) by
        rw [mul_smul, hh₁, ← LatticeVertex.smul_mk, inv_smul_smul])
  let M := diagOneZPow π hπu k * GeneralLinearGroup.map (algebraMap 𝒪 K) u * diagOneZPow π hπu 1
  have hw_eq : w = LatticeVertex.mk (M • stdLattice 𝒪 K 2) := by
    simp only [inv_one, one_mul] at hu
    calc w = h • LatticeVertex.mk (diagOneZPow π hπu 1 • stdLattice 𝒪 K 2) := hh₂.symm
      _ = diagOneZPow π hπu k • (((diagOneZPow π hπu k)⁻¹ * h) •
            LatticeVertex.mk (diagOneZPow π hπu 1 • stdLattice 𝒪 K 2)) := by
          rw [← mul_smul, mul_inv_cancel_left]
      _ = diagOneZPow π hπu k • LatticeVertex.mk ((GeneralLinearGroup.scalar (Fin 2) c *
            ((diagOneZPow π hπu k)⁻¹ * h)) • (diagOneZPow π hπu 1 • stdLattice 𝒪 K 2)) := by
          congr 1; rw [LatticeVertex.smul_mk, ← LatticeVertex.mk_scalar_smul c, ← mul_smul]
      _ = LatticeVertex.mk (M • stdLattice 𝒪 K 2) := by
          rw [hu, ← mul_smul, LatticeVertex.smul_mk, ← mul_smul, ← mul_assoc]
  let A : Matrix (Fin 2) (Fin 2) 𝒪 := u
  have huM : (GeneralLinearGroup.map (algebraMap 𝒪 K) u : Matrix (Fin 2) (Fin 2) K) =
      mat2 (algebraMap 𝒪 K (A 0 0)) (algebraMap 𝒪 K (A 0 1))
        (algebraMap 𝒪 K (A 1 0)) (algebraMap 𝒪 K (A 1 1)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, GeneralLinearGroup.map, mat2_apply]
  rw [hw_eq]; by_cases ha : IsUnit (A 0 0)
  · right; let ainv : 𝒪 := (ha.unit⁻¹ : 𝒪ˣ)
    have hV : IsUnit (A 0 0 * ((Matrix.GeneralLinearGroup.det u : 𝒪ˣ) * ainv) -
        0 * (π ^ k * A 1 0)) := by
      rw [zero_mul, sub_zero, mul_left_comm, show A 0 0 * ainv = 1 by simp [ainv, A], mul_one]
      exact (Matrix.GeneralLinearGroup.det u).isUnit
    let vGL := gl2 (A 0 0) 0 (π ^ k * A 1 0) ((Matrix.GeneralLinearGroup.det u : 𝒪ˣ) * ainv) hV
    let wGL := gl2 1 (ainv * A 0 1 * π) 0 1 (by simp)
    have hM_fac : M = GeneralLinearGroup.map (algebraMap 𝒪 K) vGL *
        diagOneZPow π hπu (k + 1 : ℕ) * GeneralLinearGroup.map (algebraMap 𝒪 K) wGL := by
      have haK : algebraMap 𝒪 K (A 0 0) ≠ 0 := (ha.map (algebraMap 𝒪 K)).ne_zero
      ext1; simp only [M, vGL, wGL, Units.val_mul, diagOneZPow_eq_mat2, huM, gl2_map,
        zpow_natCast, zpow_one, mat2_mul, map_mul, map_pow, map_zero, map_one]
      apply mat2_inj
      · ring
      · simp only [ainv, map_units_inv, IsUnit.unit_spec]; field_simp [haK]; ring
      · ring
      · simp only [ainv, map_units_inv, IsUnit.unit_spec, GeneralLinearGroup.val_det_apply,
          Matrix.det_fin_two, map_sub, map_mul]; field_simp [haK]; dsimp only [A]; ring
    have hM_lat : LatticeVertex.mk (M • stdLattice 𝒪 K 2) =
        GeneralLinearGroup.map (algebraMap 𝒪 K) vGL •
          LatticeVertex.mk (diagOneZPow π hπu (k + 1 : ℕ) • stdLattice 𝒪 K 2) := by
      rw [hM_fac, mul_smul, mul_smul, gl_map_smul_stdLattice, LatticeVertex.smul_mk]
    rw [hM_lat]; nth_rw 1 [← gl_map_smul_stdLattice (𝒪 := 𝒪) (K := K) vGL]
    rw [← LatticeVertex.smul_mk, invariantDist_smul, invariantDist_std_diagOneZPow]
  · left; rcases (dvd_iff_not_isUnit hπ _).2 ha with ⟨a', ha'⟩; let k1 : ℕ := k - 1
    have hdet_W₀ : IsUnit (a' * (A 1 1 * π) - A 0 1 * A 1 0) := by
      rw [show a' * (A 1 1 * π) - A 0 1 * A 1 0 = A.det by
        rw [Matrix.det_fin_two, ha']; ring]
      exact (Matrix.GeneralLinearGroup.det u).isUnit
    let w₀ := gl2 a' (A 0 1) (A 1 0) (A 1 1 * π) hdet_W₀
    have hM_fac : M = GeneralLinearGroup.scalar (Fin 2) hπu.unit *
        (diagOneZPow π hπu (k1 : ℤ) * GeneralLinearGroup.map (algebraMap 𝒪 K) w₀) := by
      have hpow : (algebraMap 𝒪 K π) ^ (k : ℤ) =
          algebraMap 𝒪 K π * (algebraMap 𝒪 K π) ^ (k1 : ℤ) := by
        rw [show (k : ℤ) = 1 + (k1 : ℤ) by omega, zpow_add₀ hπu.ne_zero, zpow_one]
      ext1; simp only [M, w₀, Units.val_mul, scalar_eq_mat2, diagOneZPow_eq_mat2, huM, gl2_map,
        zpow_one, mat2_mul, IsUnit.unit_spec, ha', map_mul, hpow]
      apply mat2_inj <;> ring
    have hM_lat : LatticeVertex.mk (M • stdLattice 𝒪 K 2) =
        LatticeVertex.mk (diagOneZPow π hπu (k1 : ℕ) • stdLattice 𝒪 K 2) := by
      rw [hM_fac, mul_smul, LatticeVertex.mk_scalar_smul, mul_smul, gl_map_smul_stdLattice]
    exact ⟨hM_lat, by rw [hM_lat, invariantDist_std_diagOneZPow]⟩

/-- Every vertex `v` at positive invariant distance `k ≥ 1` from `v₀` has a unique neighbor `w`
with `invariantDist π hπ v₀ w = k - 1`. -/
theorem existsUnique_parent_of_invariantDist_pos {π : 𝒪} (hπ : Irreducible π)
    {v₀ v : LatticeVertex 𝒪 K 2} (hk : 0 < invariantDist π hπ v₀ v) :
    ∃! w : LatticeVertex 𝒪 K 2,
      IsAdjacent π v w ∧ invariantDist π hπ v₀ w = invariantDist π hπ v₀ v - 1 := by
  obtain ⟨g, hg₁, hg₂⟩ := invariantDist_spec π hπ v₀ v
  have hπu := isUnit_algebraMap_of_irreducible (K := K) hπ; let k := invariantDist π hπ v₀ v
  refine ⟨g • LatticeVertex.mk (diagOneZPow π hπu (k - 1 : ℕ) • stdLattice 𝒪 K 2), ⟨?_, ?_⟩, ?_⟩
  · rw [← hg₂, isAdjacent_smul_iff, isAdjacent_iff_invariantDist_eq_one hπ]
    have hdiag : diagOneZPow π hπu (k : ℤ) =
        diagOneZPow π hπu ((k - 1 : ℕ) : ℤ) * diagOneZPow π hπu (1 : ℕ) := by
      rw [← diagOneZPow_add]; congr 1; dsimp [k]; omega
    rw [show LatticeVertex.mk (diagOneZPow π hπu k • stdLattice 𝒪 K 2) =
        diagOneZPow π hπu ((k - 1 : ℕ) : ℤ) •
          LatticeVertex.mk (diagOneZPow π hπu (1 : ℕ) • stdLattice 𝒪 K 2) by
        rw [LatticeVertex.smul_mk, ← mul_smul, ← hdiag],
      show LatticeVertex.mk (diagOneZPow π hπu (k - 1 : ℕ) • stdLattice 𝒪 K 2) =
        diagOneZPow π hπu ((k - 1 : ℕ) : ℤ) • LatticeVertex.mk (stdLattice 𝒪 K 2) by
        rw [LatticeVertex.smul_mk],
      invariantDist_smul, invariantDist_symm, invariantDist_std_diagOneZPow]
  · nth_rw 1 [← hg₁]; rw [invariantDist_smul, invariantDist_std_diagOneZPow]
  · rintro w ⟨hadj, hw_dist⟩
    have hadj' : IsAdjacent π (LatticeVertex.mk (diagOneZPow π hπu k • stdLattice 𝒪 K 2))
        (g⁻¹ • w) := by rwa [← isAdjacent_smul_iff π g, smul_inv_smul, hg₂]
    rcases adj_diagOneZPow_characterization hπ k hk hadj' with ⟨hgw, _⟩ | hplus
    · rw [← hgw, smul_inv_smul]
    · have hw1 : invariantDist π hπ v₀ w = k + 1 := by
        rw [← invariantDist_smul π hπ g⁻¹ v₀ w, ← hg₁, inv_smul_smul]; exact hplus
      omega

/-- Every neighbor `w` of `v` with `invariantDist π hπ v₀ v = k ≥ 1` has distance `k - 1` or
`k + 1` from `v₀`. -/
theorem invariantDist_neighbor_cases {π : 𝒪} (hπ : Irreducible π)
    {v₀ v w : LatticeVertex 𝒪 K 2} (hk : 0 < invariantDist π hπ v₀ v)
    (hadj : IsAdjacent π v w) :
    invariantDist π hπ v₀ w = invariantDist π hπ v₀ v - 1 ∨
      invariantDist π hπ v₀ w = invariantDist π hπ v₀ v + 1 := by
  obtain ⟨g, hg₁, hg₂⟩ := invariantDist_spec π hπ v₀ v
  have hadj' : IsAdjacent π (LatticeVertex.mk
      (diagOneZPow π (isUnit_algebraMap_of_irreducible (K := K) hπ) (invariantDist π hπ v₀ v) •
        stdLattice 𝒪 K 2)) (g⁻¹ • w) := by rwa [← isAdjacent_smul_iff π g, smul_inv_smul, hg₂]
  rw [show invariantDist π hπ v₀ w = invariantDist π hπ (LatticeVertex.mk (stdLattice 𝒪 K 2))
    (g⁻¹ • w) by rw [← invariantDist_smul π hπ g⁻¹ v₀ w, ← hg₁, inv_smul_smul]]
  rcases adj_diagOneZPow_characterization hπ _ hk hadj' with ⟨_, hsub⟩ | hadd
  · exact Or.inl hsub
  · exact Or.inr hadd

/-- Every neighbor `w` of `v` with distance `≠ k - 1` from `v₀` has distance `k + 1`. -/
theorem invariantDist_neighbor_eq_add_one_of_ne {π : 𝒪} (hπ : Irreducible π)
    {v₀ v w : LatticeVertex 𝒪 K 2} (hk : 0 < invariantDist π hπ v₀ v)
    (hadj : IsAdjacent π v w) (hne : invariantDist π hπ v₀ w ≠ invariantDist π hπ v₀ v - 1) :
    invariantDist π hπ v₀ w = invariantDist π hπ v₀ v + 1 :=
  (invariantDist_neighbor_cases hπ hk hadj).resolve_left hne

end ParentUniqueness

/-! ### 3. Serre's Tree Theorem and Distance Formula -/

section SerreTree

variable {𝒪 : Type u} {K : Type v}

/-- `GL (Fin n) K` acts on `vertexGraph π hπ_unit` by graph automorphisms. -/
def smulGraphIso [CommRing 𝒪] [CommRing K] [Algebra 𝒪 K] {n : ℕ} (π : 𝒪)
    (hπ_unit : IsUnit (algebraMap 𝒪 K π)) (g : GL (Fin n) K) :
    vertexGraph (K := K) (n := n) π hπ_unit ≃g vertexGraph (K := K) (n := n) π hπ_unit where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := isAdjacent_smul_iff π g

/-- Graph distance on `vertexGraph` is `GL (Fin n) K`-invariant. -/
theorem dist_smul [CommRing 𝒪] [CommRing K] [Algebra 𝒪 K] {n : ℕ} (π : 𝒪)
    (hπ_unit : IsUnit (algebraMap 𝒪 K π)) (g : GL (Fin n) K) (v₁ v₂ : LatticeVertex 𝒪 K n) :
    (vertexGraph (K := K) (n := n) π hπ_unit).dist (g • v₁) (g • v₂) =
      (vertexGraph (K := K) (n := n) π hπ_unit).dist v₁ v₂ :=
  (smulGraphIso π hπ_unit g).dist_eq v₁ v₂

variable [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]

private theorem exists_walk_of_invariantDist_eq {π : 𝒪} (hπ : Irreducible π) :
    ∀ (k : ℕ) (v₁ v₂ : LatticeVertex 𝒪 K 2), invariantDist π hπ v₁ v₂ = k →
      ∃ p : (vertexGraph (K := K) (n := 2) π (isUnit_algebraMap_of_irreducible hπ)).Walk v₁ v₂,
        p.length = k
  | 0, v₁, v₂, h0 => by
    have heq := (invariantDist_eq_zero_iff π hπ v₁ v₂).1 h0; subst heq; exact ⟨.nil, rfl⟩
  | m + 1, v₁, v₂, hm => by
    obtain ⟨w, ⟨hadj, _⟩, _⟩ :=
      existsUnique_parent_of_invariantDist_pos hπ (by omega : 0 < invariantDist π hπ v₁ v₂)
    obtain ⟨p, hp⟩ := exists_walk_of_invariantDist_eq hπ m v₁ w (by omega)
    exact ⟨p.concat ((vertexGraph_adj_iff _).2 (hadj.symm (isUnit_algebraMap_of_irreducible hπ))),
      by simp [hp]⟩

/-- The Bruhat–Tits vertex graph of `PGL_2(K)` over a DVR is connected. -/
theorem vertexGraph_connected {π : 𝒪} (hπ : Irreducible π) :
    (vertexGraph (K := K) (n := 2) π (isUnit_algebraMap_of_irreducible hπ)).Connected :=
  { preconnected := fun v₁ v₂ ↦
      ⟨(exists_walk_of_invariantDist_eq hπ (invariantDist π hπ v₁ v₂) v₁ v₂ rfl).choose⟩
    nonempty := ⟨LatticeVertex.mk (stdLattice 𝒪 K 2)⟩ }

/-- The Bruhat–Tits vertex graph of `PGL_2(K)` over a DVR is acyclic. -/
theorem vertexGraph_isAcyclic {π : 𝒪} (hπ : Irreducible π) :
    (vertexGraph (K := K) (n := 2) π (isUnit_algebraMap_of_irreducible hπ)).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]; intro u c hc
  have hlen3 : 3 ≤ c.length := (SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length.1 hc).2
  obtain ⟨i, hi_mem, hi_max⟩ := (Finset.range c.length).exists_max_image
    (fun j ↦ invariantDist π hπ u (c.getVert j)) ⟨0, Finset.mem_range.2 (by omega)⟩
  have hi_lt : i < c.length := Finset.mem_range.1 hi_mem
  have hdist1 : invariantDist π hπ u (c.getVert 1) = 1 := by
    rw [← isAdjacent_iff_invariantDist_eq_one hπ]
    simpa [vertexGraph_adj_iff] using c.adj_getVert_succ (by omega : 0 < c.length)
  have hi_pos : 0 < invariantDist π hπ u (c.getVert i) := by
    have := hi_max 1 (Finset.mem_range.2 (by omega)); omega
  have hi_ne_0 : i ≠ 0 := fun h0 ↦ by subst h0; simp at hi_pos
  have hadj₁ : IsAdjacent π (c.getVert i) (c.getVert (i - 1)) := by
    have hadj := c.adj_getVert_succ (by omega : i - 1 < c.length)
    rw [show (i - 1) + 1 = i by omega] at hadj; exact (vertexGraph_adj_iff _).1 hadj.symm
  have hadj₂ : IsAdjacent π (c.getVert i) (c.getVert (i + 1)) :=
    (vertexGraph_adj_iff _).1 (c.adj_getVert_succ hi_lt)
  have hle₁ := hi_max (i - 1) (Finset.mem_range.2 (by omega))
  have hle₂ : invariantDist π hπ u (c.getVert (i + 1)) ≤ invariantDist π hπ u (c.getVert i) := by
    by_cases hlast : i + 1 < c.length
    · exact hi_max (i + 1) (Finset.mem_range.2 hlast)
    · rw [show c.getVert (i + 1) = u by simp [show i + 1 = c.length by omega],
        invariantDist_self]; omega
  have hw₁ :
      invariantDist π hπ u (c.getVert (i - 1)) = invariantDist π hπ u (c.getVert i) - 1 := by
    rcases invariantDist_neighbor_cases hπ hi_pos hadj₁ with h | h <;> [exact h; omega]
  have hw₂ :
      invariantDist π hπ u (c.getVert (i + 1)) = invariantDist π hπ u (c.getVert i) - 1 := by
    rcases invariantDist_neighbor_cases hπ hi_pos hadj₂ with h | h <;> [exact h; omega]
  obtain ⟨_, _, hp_uniq⟩ := existsUnique_parent_of_invariantDist_pos hπ hi_pos
  exact hc.getVert_sub_one_ne_getVert_add_one hi_lt.le
    ((hp_uniq _ ⟨hadj₁, hw₁⟩).trans (hp_uniq _ ⟨hadj₂, hw₂⟩).symm)

/-- **Serre's Tree Theorem**: the Bruhat–Tits vertex graph of `PGL_2(K)` over a DVR is a tree. -/
theorem vertexGraph_isTree {π : 𝒪} (hπ : Irreducible π) :
    (vertexGraph (K := K) (n := 2) π (isUnit_algebraMap_of_irreducible hπ)).IsTree :=
  ⟨vertexGraph_connected hπ, vertexGraph_isAcyclic hπ⟩

private theorem invariantDist_le_walk_length {π : 𝒪} (hπ : Irreducible π) :
    ∀ {v₁ v₂ : LatticeVertex 𝒪 K 2}
      (p : (vertexGraph (K := K) (n := 2) π (isUnit_algebraMap_of_irreducible hπ)).Walk v₁ v₂),
      invariantDist π hπ v₁ v₂ ≤ p.length
  | _, _, .nil => by simp
  | u, v₂, @SimpleGraph.Walk.cons _ _ _ w _ hadj q => by
    have hq := invariantDist_le_walk_length hπ q
    have hadj' : IsAdjacent π w u := (vertexGraph_adj_iff _).1 hadj.symm
    have htri : invariantDist π hπ v₂ u ≤ invariantDist π hπ v₂ w + 1 := by
      by_cases h0 : invariantDist π hπ v₂ w = 0
      · have hvw := (invariantDist_eq_zero_iff π hπ v₂ w).1 h0; subst hvw
        have h1 := (isAdjacent_iff_invariantDist_eq_one hπ).1 hadj'
        rw [invariantDist_self]; omega
      · rcases invariantDist_neighbor_cases hπ (Nat.pos_of_ne_zero h0) hadj' with h | h <;> omega
    have := invariantDist_symm π hπ u v₂; have := invariantDist_symm π hπ w v₂
    simp only [SimpleGraph.Walk.length_cons]; omega

/-- Graph distance in the Bruhat–Tits tree equals the invariant factor distance. -/
theorem dist_vertexGraph_eq_invariantDist {π : 𝒪} (hπ : Irreducible π)
    {hπ_unit : IsUnit (algebraMap 𝒪 K π)} (v₁ v₂ : LatticeVertex 𝒪 K 2) :
    (vertexGraph (K := K) (n := 2) π hπ_unit).dist v₁ v₂ = invariantDist π hπ v₁ v₂ := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_of_invariantDist_eq hπ (invariantDist π hπ v₁ v₂) v₁ v₂ rfl
    exact (SimpleGraph.dist_le p).trans_eq hp
  · obtain ⟨p, _, hp⟩ := (vertexGraph_connected hπ).exists_path_of_dist v₁ v₂
    simpa [hp] using invariantDist_le_walk_length hπ p

end SerreTree

/-! ### 4. Neighbor bijection with `ℙ¹(𝓀)`, local finiteness, and `(q + 1)`-regularity -/

section Regularity

variable {𝒪 : Type u} {K : Type v} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]

private noncomputable def affineLineGL (π : 𝒪) (hπ_unit : IsUnit (algebraMap 𝒪 K π)) (a : 𝒪) :
    GL (Fin 2) K :=
  gl2 (algebraMap 𝒪 K π) (algebraMap 𝒪 K a) 0 1 (by simpa using hπ_unit)

private theorem affineLineGL_le_std (π : 𝒪) (hπ_unit : IsUnit (algebraMap 𝒪 K π)) (a : 𝒪) :
    affineLineGL π hπ_unit a • stdLattice 𝒪 K 2 ≤ stdLattice 𝒪 K 2 := by
  rw [smul_stdLattice_le_stdLattice_iff]; intro i j; fin_cases i <;> fin_cases j <;>
    [exact ⟨π, rfl⟩; exact ⟨a, rfl⟩; exact ⟨0, map_zero _⟩; exact ⟨1, map_one _⟩]

variable [IsFractionRing 𝒪 K]

private theorem vec2_mem_affineLineGL_iff {π : 𝒪} (hπ_unit : IsUnit (algebraMap 𝒪 K π))
    (a x y : 𝒪) :
    vec2 (K := K) x y ∈ affineLineGL π hπ_unit a • stdLattice 𝒪 K 2 ↔ π ∣ x - y * a := by
  rw [mem_smul_fullRankLattice_iff_exists]; constructor
  · rintro ⟨u, hu, huv⟩; obtain ⟨q, r, rfl⟩ := vec_eq_vec2 hu
    change mat2 (algebraMap 𝒪 K π) (algebraMap 𝒪 K a) 0 1 *ᵥ
      ![algebraMap 𝒪 K q, algebraMap 𝒪 K r] = ![algebraMap 𝒪 K x, algebraMap 𝒪 K y] at huv
    rw [mat2_mulVec] at huv
    have h0 : π * q + a * r = x :=
      IsFractionRing.injective 𝒪 K (by simpa [map_mul, map_add] using congrFun huv 0)
    have h1 : r = y := IsFractionRing.injective 𝒪 K (by simpa using congrFun huv 1)
    exact ⟨q, by rw [← h1, ← h0]; ring⟩
  · rintro ⟨q, hq⟩; refine ⟨vec2 q y, vec2_mem_std q y, ?_⟩
    change mat2 (algebraMap 𝒪 K π) (algebraMap 𝒪 K a) 0 1 *ᵥ
      ![algebraMap 𝒪 K q, algebraMap 𝒪 K y] = ![algebraMap 𝒪 K x, algebraMap 𝒪 K y]
    rw [mat2_mulVec, ← map_mul, ← map_mul, ← map_add,
      show π * q + a * y = x by rw [← hq]; ring]
    simp

variable [IsDomain 𝒪]

private theorem not_affineLineGL_lattice_le_pi (π : 𝒪) (hπ : Irreducible π) (a : 𝒪) :
    ¬ ((affineLineGL π (isUnit_algebraMap_of_irreducible (K := K) hπ) a •
        stdLattice 𝒪 K 2).toSubmodule ≤ π • (stdLattice 𝒪 K 2).toSubmodule) := by
  intro hle
  have ha1 : vec2 (K := K) a 1 ∈
      (affineLineGL π (isUnit_algebraMap_of_irreducible (K := K) hπ) a •
        stdLattice 𝒪 K 2).toSubmodule := by
    rw [FullRankLattice.mem_toSubmodule_iff, vec2_mem_affineLineGL_iff]; simp
  exact hπ.not_isUnit (isUnit_of_dvd_one ((vec2_mem_pi_smul_iff π a 1).1 (hle ha1)).2)

variable [IsDiscreteValuationRing 𝒪]

private theorem isAdjacent_std_affineLineGL (π : 𝒪) (hπ : Irreducible π) (a : 𝒪) :
    IsAdjacent π (LatticeVertex.mk (stdLattice 𝒪 K 2))
      (LatticeVertex.mk (affineLineGL π (isUnit_algebraMap_of_irreducible (K := K) hπ) a •
        stdLattice 𝒪 K 2)) := by
  have hπu := isUnit_algebraMap_of_irreducible (K := K) hπ
  refine ⟨fun heq ↦ ?_, stdLattice 𝒪 K 2, affineLineGL π hπu a • stdLattice 𝒪 K 2, rfl, rfl,
    ?_, affineLineGL_le_std π hπu a⟩
  · have hL := eq_of_homothetic_of_primitive hπ le_rfl
      (by simpa using not_diagOneZPow_smul_stdLattice_le_pi (𝒪 := 𝒪) (K := K) π hπ 0)
      (affineLineGL_le_std π hπu a) (not_affineLineGL_lattice_le_pi π hπ a)
      (LatticeVertex.mk_eq_mk_iff.1 heq)
    have h10 : vec2 (𝒪 := 𝒪) (K := K) 1 0 ∈ affineLineGL π hπu a • stdLattice 𝒪 K 2 :=
      hL ▸ vec2_mem_std 1 0
    exact hπ.not_isUnit
      (isUnit_of_dvd_one (by simpa using (vec2_mem_affineLineGL_iff hπu a 1 0).1 h10))
  · intro z hz; rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hz with ⟨u, hu, rfl⟩
    obtain ⟨x, y, rfl⟩ := vec_eq_vec2 hu
    rw [← vec2_smul, FullRankLattice.mem_toSubmodule_iff, vec2_mem_affineLineGL_iff]
    exact ⟨x - y * a, by ring⟩

private theorem affineLineGL_ne_diagOne {π : 𝒪} (hπ : Irreducible π) (a : 𝒪) :
    LatticeVertex.mk (diagOneZPow π (isUnit_algebraMap_of_irreducible (K := K) hπ) (1 : ℕ) •
        stdLattice 𝒪 K 2) ≠
      LatticeVertex.mk (affineLineGL π (isUnit_algebraMap_of_irreducible (K := K) hπ) a •
        stdLattice 𝒪 K 2) := by
  have hπu := isUnit_algebraMap_of_irreducible (K := K) hπ; intro heq
  have hL := eq_of_homothetic_of_primitive hπ
    (diagOneZPow_smul_stdLattice_le π hπu 1) (not_diagOneZPow_smul_stdLattice_le_pi π hπ 1)
    (affineLineGL_le_std π hπu a) (not_affineLineGL_lattice_le_pi π hπ a)
    (LatticeVertex.mk_eq_mk_iff.1 heq)
  have hmem : vec2 (K := K) a 1 ∈ diagOneZPow π hπu (1 : ℕ) • stdLattice 𝒪 K 2 := by
    rw [hL, vec2_mem_affineLineGL_iff]; simp
  exact hπ.not_isUnit
    (isUnit_of_dvd_one (by simpa using (vec2_mem_diagOneZPow_iff hπu 1 a 1).1 hmem))

private noncomputable def neighborFromOption (π : 𝒪) (hπ : Irreducible π)
    (hπ_unit : IsUnit (algebraMap 𝒪 K π)) :
    Option (IsLocalRing.ResidueField 𝒪) →
      (vertexGraph (K := K) (n := 2) π hπ_unit).neighborSet (LatticeVertex.mk (stdLattice 𝒪 K 2))
  | none => ⟨LatticeVertex.mk (diagOneZPow π hπ_unit (1 : ℕ) • stdLattice 𝒪 K 2), by
      rw [SimpleGraph.mem_neighborSet, vertexGraph_adj_iff,
        isAdjacent_iff_invariantDist_eq_one hπ, invariantDist_std_diagOneZPow]⟩
  | some x => let a := Function.surjInv IsLocalRing.residue_surjective x
      ⟨LatticeVertex.mk (affineLineGL π hπ_unit a • stdLattice 𝒪 K 2),
        isAdjacent_std_affineLineGL π hπ a⟩

private theorem neighborFromOption_bijective (π : 𝒪) (hπ : Irreducible π)
    (hπ_unit : IsUnit (algebraMap 𝒪 K π)) :
    Function.Bijective (neighborFromOption (K := K) π hπ hπ_unit) := by
  have hpi_eq : hπ_unit = isUnit_algebraMap_of_irreducible (K := K) hπ := rfl
  subst hpi_eq; have hπu := isUnit_algebraMap_of_irreducible (K := K) hπ; constructor
  · intro x₁ x₂ hx
    have hmk : (neighborFromOption (K := K) π hπ hπu x₁).val =
        (neighborFromOption (K := K) π hπ hπu x₂).val := congrArg Subtype.val hx
    rcases x₁ with _ | a <;> rcases x₂ with _ | b
    · rfl
    · exact False.elim (affineLineGL_ne_diagOne hπ _ hmk)
    · exact False.elim (affineLineGL_ne_diagOne hπ _ hmk.symm)
    · congr 1
      let a' := Function.surjInv IsLocalRing.residue_surjective a
      let b' := Function.surjInv IsLocalRing.residue_surjective b
      have hL := eq_of_homothetic_of_primitive hπ
        (affineLineGL_le_std π hπu a') (not_affineLineGL_lattice_le_pi π hπ a')
        (affineLineGL_le_std π hπu b') (not_affineLineGL_lattice_le_pi π hπ b')
        (LatticeVertex.mk_eq_mk_iff.1 hmk)
      have hmem : vec2 (K := K) a' 1 ∈ affineLineGL π hπu b' • stdLattice 𝒪 K 2 := by
        rw [← hL, vec2_mem_affineLineGL_iff]; simp
      have hres : IsLocalRing.residue 𝒪 (a' - b') = 0 := by
        rw [IsLocalRing.residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
        simpa using (vec2_mem_affineLineGL_iff hπu b' a' 1).1 hmem
      rw [map_sub, sub_eq_zero] at hres
      simpa [a', b', Function.surjInv_eq IsLocalRing.residue_surjective] using hres
  · rintro ⟨w, hw⟩; rw [SimpleGraph.mem_neighborSet, vertexGraph_adj_iff] at hw
    obtain ⟨L, hL_mk, hsub1, hsub2, hprim⟩ := exists_sandwiched_of_isAdjacent_std hπ hw
    have hL_ne : L ≠ stdLattice 𝒪 K 2 := fun h ↦ hw.ne (by rw [← hL_mk, h])
    by_cases hall : ∀ a b : 𝒪, vec2 (K := K) a b ∈ L → π ∣ b
    · refine ⟨none, Subtype.ext ?_⟩
      change LatticeVertex.mk (diagOneZPow π hπu (1 : ℕ) • stdLattice 𝒪 K 2) = w
      rw [← hL_mk, LatticeVertex.mk_eq_mk_iff]; refine ⟨1, ?_⟩; rw [map_one, one_smul]
      apply le_antisymm
      · obtain ⟨v, hvL, hvnot⟩ : ∃ v ∈ L.toSubmodule, v ∉ π • (stdLattice 𝒪 K 2).toSubmodule := by
          by_contra h; push Not at h; exact hprim h
        obtain ⟨a, b, rfl⟩ := vec_eq_vec2 (hsub2 hvL); rcases hall a b hvL with ⟨q, rfl⟩
        have ha_u : IsUnit a := by
          by_contra hn; exact hvnot ((vec2_mem_pi_smul_iff π a (π * q)).2
            ⟨(dvd_iff_not_isUnit hπ a).2 hn, ⟨q, rfl⟩⟩)
        have h0π : vec2 (𝒪 := 𝒪) (K := K) 0 π ∈ L.toSubmodule := by
          simpa using pi_smul_vec2_mem hsub1 0 1
        have h10 : vec2 (𝒪 := 𝒪) (K := K) 1 0 ∈ L.toSubmodule := by
          have ha0 : vec2 (K := K) a 0 ∈ L.toSubmodule := by
            simpa [mul_comm q π] using vec2_basis_mem (L := L) hvL h0π 1 (-q)
          simpa [← vec2_smul, Units.smul_def] using
            L.toSubmodule.smul_mem (ha_u.unit⁻¹ : 𝒪ˣ).val ha0
        intro x hx
        obtain ⟨x₀, x₁, rfl⟩ := vec_eq_vec2 ((diagOneZPow_smul_stdLattice_le π hπu 1) hx)
        rcases (vec2_mem_diagOneZPow_iff hπu 1 x₀ x₁).1 hx with ⟨k, rfl⟩
        simpa [pow_one, mul_comm π k] using vec2_basis_mem (L := L) h10 h0π x₀ k
      · intro x hx; obtain ⟨a, b, rfl⟩ := vec_eq_vec2 (hsub2 hx)
        rw [FullRankLattice.mem_toSubmodule_iff, vec2_mem_diagOneZPow_iff]
        simpa using hall a b hx
    · push Not at hall; rcases hall with ⟨a, b, hab, hb_not⟩
      have hb_u : IsUnit b := by by_contra hn; exact hb_not ((dvd_iff_not_isUnit hπ b).2 hn)
      let a' : 𝒪 := (hb_u.unit⁻¹ : 𝒪ˣ) * a; let x := IsLocalRing.residue 𝒪 a'
      let a_lift := Function.surjInv IsLocalRing.residue_surjective x
      refine ⟨some x, Subtype.ext ?_⟩
      change LatticeVertex.mk (affineLineGL π hπu a_lift • stdLattice 𝒪 K 2) = w
      rw [← hL_mk, LatticeVertex.mk_eq_mk_iff]; refine ⟨1, ?_⟩; rw [map_one, one_smul]
      have ha1 : vec2 (K := K) a' 1 ∈ L.toSubmodule := by
        simpa [← vec2_smul, Units.smul_def, a'] using
          L.toSubmodule.smul_mem (hb_u.unit⁻¹ : 𝒪ˣ).val hab
      have hπ0 : vec2 (𝒪 := 𝒪) (K := K) π 0 ∈ L.toSubmodule := by
        simpa using pi_smul_vec2_mem hsub1 1 0
      have hdiff : IsLocalRing.residue 𝒪 (a' - a_lift) = 0 := by
        rw [map_sub, Function.surjInv_eq IsLocalRing.residue_surjective, sub_self]
      rw [IsLocalRing.residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hdiff
      rcases hdiff with ⟨r, hr⟩
      have halift : vec2 (K := K) a_lift 1 ∈ L.toSubmodule := by
        simpa [show a' + -(r * π) = a_lift by rw [mul_comm r π, ← hr]; ring]
          using vec2_basis_mem (L := L) ha1 hπ0 1 (-r)
      apply le_antisymm
      · intro z hz; obtain ⟨z₀, z₁, rfl⟩ := vec_eq_vec2 ((affineLineGL_le_std π hπu a_lift) hz)
        rcases (vec2_mem_affineLineGL_iff hπu a_lift z₀ z₁).1 hz with ⟨q, hq⟩
        simpa [show q * π + z₁ * a_lift = z₀ by rw [mul_comm q π, ← hq]; ring]
          using vec2_basis_mem (L := L) hπ0 halift q z₁
      · intro z hz; obtain ⟨z₀, z₁, rfl⟩ := vec_eq_vec2 (hsub2 hz)
        rw [FullRankLattice.mem_toSubmodule_iff, vec2_mem_affineLineGL_iff]; by_contra hnot
        have hu : IsUnit (z₀ - z₁ * a_lift) := by
          by_contra hn; exact hnot ((dvd_iff_not_isUnit hπ _).2 hn)
        have hrem : vec2 (K := K) (z₀ - z₁ * a_lift) 0 ∈ L.toSubmodule := by
          simpa [sub_eq_add_neg] using vec2_basis_mem (L := L) hz halift 1 (-z₁)
        have h10 : vec2 (𝒪 := 𝒪) (K := K) 1 0 ∈ L.toSubmodule := by
          simpa [← vec2_smul, Units.smul_def] using L.toSubmodule.smul_mem (hu.unit⁻¹ : 𝒪ˣ).val hrem
        have h01 : vec2 (𝒪 := 𝒪) (K := K) 0 1 ∈ L.toSubmodule := by
          simpa [sub_eq_add_neg] using vec2_basis_mem (L := L) halift h10 1 (-a_lift)
        refine hL_ne (le_antisymm hsub2 fun y hy ↦ ?_); obtain ⟨y₀, y₁, rfl⟩ := vec_eq_vec2 hy
        simpa using vec2_basis_mem (L := L) h10 h01 y₀ y₁

/-- Canonical bijection between the neighbor set of `[stdLattice 𝒪 K 2]` and `ℙ¹(𝓀)`. -/
noncomputable def neighborSetStdEquivOptionResidueField (π : 𝒪) (hπ : Irreducible π)
    (hπ_unit : IsUnit (algebraMap 𝒪 K π) := isUnit_algebraMap_of_irreducible hπ) :
    (vertexGraph (K := K) (n := 2) π hπ_unit).neighborSet (LatticeVertex.mk (stdLattice 𝒪 K 2)) ≃
      Option (IsLocalRing.ResidueField 𝒪) :=
  (Equiv.ofBijective (neighborFromOption (K := K) π hπ hπ_unit)
    (neighborFromOption_bijective π hπ hπ_unit)).symm

private noncomputable def neighborSetEquivOptionResidueField (π : 𝒪) (hπ : Irreducible π)
    (hπ_unit : IsUnit (algebraMap 𝒪 K π)) (v : LatticeVertex 𝒪 K 2) :
    (vertexGraph (K := K) (n := 2) π hπ_unit).neighborSet v ≃
      Option (IsLocalRing.ResidueField 𝒪) :=
  let g := Classical.choose
    (MulAction.exists_smul_eq (GL (Fin 2) K) (LatticeVertex.mk (stdLattice 𝒪 K 2)) v)
  have hg := Classical.choose_spec
    (MulAction.exists_smul_eq (GL (Fin 2) K) (LatticeVertex.mk (stdLattice 𝒪 K 2)) v)
  let e : (vertexGraph (K := K) (n := 2) π hπ_unit).neighborSet v ≃
      (vertexGraph (K := K) (n := 2) π hπ_unit).neighborSet
        (LatticeVertex.mk (stdLattice 𝒪 K 2)) :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨g⁻¹ • w, by
        rw [SimpleGraph.mem_neighborSet, vertexGraph_adj_iff] at hw ⊢
        rwa [← isAdjacent_smul_iff π g, smul_inv_smul, hg]⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨g • w, by
        rw [SimpleGraph.mem_neighborSet, vertexGraph_adj_iff] at hw ⊢
        rwa [← hg, isAdjacent_smul_iff]⟩
      left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (smul_inv_smul g w)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (inv_smul_smul g w) }
  e.trans (neighborSetStdEquivOptionResidueField π hπ hπ_unit)

/-- Local finiteness of `vertexGraph` when `IsLocalRing.ResidueField 𝒪` is finite. -/
@[instance_reducible] noncomputable def locallyFiniteVertexGraph (π : 𝒪) (hπ : Irreducible π)
    (hπ_unit : IsUnit (algebraMap 𝒪 K π) := isUnit_algebraMap_of_irreducible hπ)
    [Finite (IsLocalRing.ResidueField 𝒪)] :
    (vertexGraph (K := K) (n := 2) π hπ_unit).LocallyFinite := fun v ↦
  let _ : Finite ((vertexGraph (K := K) (n := 2) π hπ_unit).neighborSet v) :=
    (neighborSetEquivOptionResidueField π hπ hπ_unit v).finite_iff.2 inferInstance
  Fintype.ofFinite _

/-- Scoped `LocallyFinite` instance for `BruhatTits.vertexGraph` when `[Fact (Irreducible π)]`
and `[Finite (IsLocalRing.ResidueField 𝒪)]`. -/
noncomputable scoped instance instLocallyFiniteVertexGraph
    {π : 𝒪} [Fact (Irreducible π)] [Finite (IsLocalRing.ResidueField 𝒪)] :
    (vertexGraph (K := K) (n := 2) π
      (isUnit_algebraMap_of_irreducible Fact.out)).LocallyFinite :=
  locallyFiniteVertexGraph π Fact.out

/-- Every vertex of `vertexGraph` over a DVR with finite residue field `𝓀` has degree
`Nat.card 𝓀 + 1`. -/
theorem degree_vertexGraph_eq (π : 𝒪) (hπ : Irreducible π)
    {hπ_unit : IsUnit (algebraMap 𝒪 K π)} [Finite (IsLocalRing.ResidueField 𝒪)]
    [hLF : (vertexGraph (K := K) (n := 2) π hπ_unit).LocallyFinite]
    (v : LatticeVertex 𝒪 K 2) :
    (vertexGraph (K := K) (n := 2) π hπ_unit).degree v =
      Nat.card (IsLocalRing.ResidueField 𝒪) + 1 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    Nat.card_congr (neighborSetEquivOptionResidueField π hπ hπ_unit v), Finite.card_option]

/-- **Regularity Theorem**: when `IsLocalRing.ResidueField 𝒪` is finite of cardinality `q`,
`BruhatTits.vertexGraph` is regular of degree `q + 1`. -/
theorem vertexGraph_isRegularOfDegree (π : 𝒪) (hπ : Irreducible π)
    {hπ_unit : IsUnit (algebraMap 𝒪 K π)} [Finite (IsLocalRing.ResidueField 𝒪)]
    [hLF : (vertexGraph (K := K) (n := 2) π hπ_unit).LocallyFinite] :
    (vertexGraph (K := K) (n := 2) π hπ_unit).IsRegularOfDegree
      (Nat.card (IsLocalRing.ResidueField 𝒪) + 1) :=
  fun v ↦ degree_vertexGraph_eq π hπ v

end Regularity

/-! ### 5. The standard apartment -/

section StandardApartment

variable {𝒪 : Type u} {K : Type v} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]

/-- The **standard apartment** in `LatticeVertex 𝒪 K 2`,
`m ↦ [diag(1, π^m) • stdLattice 𝒪 K 2]`. -/
noncomputable def stdApartment (π : 𝒪) (hπ_unit : IsUnit (algebraMap 𝒪 K π)) (m : ℤ) :
    LatticeVertex 𝒪 K 2 :=
  LatticeVertex.mk (diagOneZPow π hπ_unit m • stdLattice 𝒪 K 2)

@[simp]
theorem stdApartment_apply (π : 𝒪) (hπ_unit : IsUnit (algebraMap 𝒪 K π)) (m : ℤ) :
    stdApartment π hπ_unit m =
      LatticeVertex.mk (diagOneZPow π hπ_unit m • stdLattice 𝒪 K 2) := by rfl

variable [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsFractionRing 𝒪 K]

/-- `stdApartment` embeds `(ℤ, |i - j|)` isometrically into `vertexGraph`. -/
theorem dist_stdApartment {π : 𝒪} (hπ : Irreducible π) {hπ_unit : IsUnit (algebraMap 𝒪 K π)}
    (i j : ℤ) :
    (vertexGraph (K := K) (n := 2) π hπ_unit).dist
        (stdApartment π hπ_unit i) (stdApartment π hπ_unit j) = (i - j).natAbs := by
  have hpi_eq : hπ_unit = isUnit_algebraMap_of_irreducible (K := K) hπ := rfl; subst hpi_eq
  let hπu := isUnit_algebraMap_of_irreducible (K := K) hπ
  let G := vertexGraph (K := K) (n := 2) π hπu; let apt := stdApartment (𝒪 := 𝒪) (K := K) π hπu
  suffices h : ∀ a b : ℤ, a ≤ b → G.dist (apt a) (apt b) = (a - b).natAbs by
    rcases le_total i j with hij | hji
    · exact h i j hij
    · rw [SimpleGraph.dist_comm, h j i hji, ← Int.natAbs_neg, neg_sub]
  intro a b hab; let k : ℕ := (b - a).natAbs
  have hk : (k : ℤ) = b - a := Int.natAbs_of_nonneg (sub_nonneg.2 hab)
  have hdist : G.dist (apt a) (apt b) = G.dist (LatticeVertex.mk (stdLattice 𝒪 K 2))
      (LatticeVertex.mk (diagOneZPow π hπu k • stdLattice 𝒪 K 2)) := by
    rw [← dist_smul (𝒪 := 𝒪) (K := K) π hπu (diagOneZPow π hπu (-a)) (apt a) (apt b)]; congr 1
    · simp [apt, stdApartment_apply, ← mul_smul, ← diagOneZPow_add]
    · simp [apt, stdApartment_apply, ← mul_smul, ← diagOneZPow_add, hk, neg_add_eq_sub]
  rw [hdist, dist_vertexGraph_eq_invariantDist hπ, invariantDist_std_diagOneZPow]; omega

/-- `stdApartment` is injective. -/
theorem stdApartment_injective {π : 𝒪} (hπ : Irreducible π)
    {hπ_unit : IsUnit (algebraMap 𝒪 K π)} :
    Function.Injective (stdApartment (𝒪 := 𝒪) (K := K) π hπ_unit) := fun i j hij ↦ by
  have hd : (vertexGraph (K := K) (n := 2) π hπ_unit).dist
      (stdApartment π hπ_unit i) (stdApartment π hπ_unit j) = 0 := by
    rw [hij, SimpleGraph.dist_self]
  rw [dist_stdApartment hπ] at hd; omega

/-- Consecutive vertices along `stdApartment` are `π`-adjacent. -/
theorem isAdjacent_stdApartment_add_one {π : 𝒪} (hπ : Irreducible π)
    {hπ_unit : IsUnit (algebraMap 𝒪 K π)} (m : ℤ) :
    IsAdjacent π (stdApartment (𝒪 := 𝒪) (K := K) π hπ_unit m)
      (stdApartment (𝒪 := 𝒪) (K := K) π hπ_unit (m + 1)) := by
  rw [← vertexGraph_adj_iff hπ_unit, ← SimpleGraph.dist_eq_one_iff_adj, dist_stdApartment hπ]
  omega

end StandardApartment

/-! ### 6. Concrete `p`-adic witnesses over `ℤ_[p]` and `ℚ_[p]` -/

section PadicWitnesses

/-- Scoped `LocallyFinite` instance for the `p`-adic Bruhat–Tits graph of `PGL_2(ℚ_[p])`. -/
noncomputable scoped instance instLocallyFinitePadicVertexGraph (p : ℕ) [Fact p.Prime] :
    (vertexGraph (K := ℚ_[p]) (n := 2) (p : ℤ_[p])
      (isUnit_algebraMap_of_irreducible (PadicInt.irreducible_p (p := p)))).LocallyFinite :=
  let _ : Finite (IsLocalRing.ResidueField ℤ_[p]) :=
    (PadicInt.residueField (p := p)).toEquiv.finite_iff.2 inferInstance
  locallyFiniteVertexGraph (p : ℤ_[p]) (PadicInt.irreducible_p (p := p))

/-- For every prime `p`, the Bruhat–Tits graph of `PGL_2(ℚ_[p])` with uniformizer `(p : ℤ_[p])`
is a tree. -/
theorem padic_vertexGraph_isTree (p : ℕ) [Fact p.Prime] :
    (vertexGraph (K := ℚ_[p]) (n := 2) (p : ℤ_[p])
      (isUnit_algebraMap_of_irreducible (PadicInt.irreducible_p (p := p)))).IsTree :=
  vertexGraph_isTree (PadicInt.irreducible_p (p := p))

/-- For every prime `p`, the Bruhat–Tits tree of `PGL_2(ℚ_[p])` is `(p + 1)`-regular. -/
theorem padic_vertexGraph_isRegularOfDegree (p : ℕ) [Fact p.Prime] :
    (vertexGraph (K := ℚ_[p]) (n := 2) (p : ℤ_[p])
      (isUnit_algebraMap_of_irreducible (PadicInt.irreducible_p (p := p)))).IsRegularOfDegree
      (p + 1) := by
  let _ : Finite (IsLocalRing.ResidueField ℤ_[p]) :=
    (PadicInt.residueField (p := p)).toEquiv.finite_iff.2 inferInstance
  have hcard : Nat.card (IsLocalRing.ResidueField ℤ_[p]) = p := by
    rw [Nat.card_congr (PadicInt.residueField (p := p)).toEquiv, Nat.card_zmod]
  simpa [hcard] using
    vertexGraph_isRegularOfDegree (K := ℚ_[p]) (p : ℤ_[p]) (PadicInt.irreducible_p (p := p))

/-- Concrete `p = 2` witnesses over `(ℤ_[2], ℚ_[2])`: `vertexGraph` is a `3`-regular tree,
`stdApartment 0` and `stdApartment 1` are `2`-adjacent, and `stdApartment 0` and `stdApartment 2`
have distance `2`. -/
theorem padicTwo_serreTree_witnesses :
    (vertexGraph (K := ℚ_[2]) (n := 2) ((2 : ℕ) : ℤ_[2])
      (isUnit_algebraMap_of_irreducible (PadicInt.irreducible_p (p := 2)))).IsTree ∧
      (vertexGraph (K := ℚ_[2]) (n := 2) ((2 : ℕ) : ℤ_[2])
        (isUnit_algebraMap_of_irreducible (PadicInt.irreducible_p (p := 2)))).IsRegularOfDegree
        3 ∧
      IsAdjacent ((2 : ℕ) : ℤ_[2])
        (stdApartment (K := ℚ_[2]) ((2 : ℕ) : ℤ_[2])
          (isUnit_algebraMap_of_irreducible (PadicInt.irreducible_p (p := 2))) 0)
        (stdApartment (K := ℚ_[2]) ((2 : ℕ) : ℤ_[2])
          (isUnit_algebraMap_of_irreducible (PadicInt.irreducible_p (p := 2))) 1) ∧
      (vertexGraph (K := ℚ_[2]) (n := 2) ((2 : ℕ) : ℤ_[2])
        (isUnit_algebraMap_of_irreducible (PadicInt.irreducible_p (p := 2)))).dist
        (stdApartment (K := ℚ_[2]) ((2 : ℕ) : ℤ_[2])
          (isUnit_algebraMap_of_irreducible (PadicInt.irreducible_p (p := 2))) 0)
        (stdApartment (K := ℚ_[2]) ((2 : ℕ) : ℤ_[2])
          (isUnit_algebraMap_of_irreducible (PadicInt.irreducible_p (p := 2))) 2) = 2 := by
  refine ⟨padic_vertexGraph_isTree 2, padic_vertexGraph_isRegularOfDegree 2, ?_, ?_⟩
  · simpa using isAdjacent_stdApartment_add_one (K := ℚ_[2]) (PadicInt.irreducible_p (p := 2))
      (hπ_unit := isUnit_algebraMap_of_irreducible (PadicInt.irreducible_p (p := 2))) 0
  · rw [dist_stdApartment (K := ℚ_[2]) (PadicInt.irreducible_p (p := 2))]; decide

end PadicWitnesses

end BruhatTits
