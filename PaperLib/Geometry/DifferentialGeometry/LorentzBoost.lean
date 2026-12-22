module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Exterior Skew-Endomorphisms, Null-Pair Lorentz Boosts, and Bianchi Holonomy

This module develops the bilinear-algebraic and projective-quadric machinery for exterior
skew-endomorphisms, unipotent isotropic gauge transformations, null-pair Lorentz boosts, and
Bianchi four-point and isotropic-finite zero-curvature holonomy identities:

1. **Exterior skew-endomorphisms and unipotent gauge isometries**: For a symmetric bilinear form
   `B : LinearMap.BilinForm R V`, the `R`-linear map
   `B.wedgeSkewEndo : ExteriorAlgebra R V →ₗ[R] (V →ₗ[R] V)` sends a bivector `ι u * ι v` to
   `y ↦ B y u • v - B y v • u`, taking values in `B`-skew-adjoint endomorphisms, commuting with
   `B`-isometries, squaring to zero on totally isotropic bivectors, and generating unipotent
   `B`-isometries `B.unipotentGauge ω t = LinearMap.id + t • B.wedgeSkewEndo ω`.
2. **Null lines and Lorentz boosts**: For a symmetric bilinear form `B : LinearMap.BilinForm K V`
   over a field `K` and two non-orthogonal `B`-isotropic lines `L, L' : Projectivization K V`,
   `B.lorentzBoost L L' lam : V →ₗ[K] V` scales `L'` by `lam`, scales `L` by `lam⁻¹`, and fixes
   `(L ⊔ L')ᗮ`, forming a `B`-isometry groupoid equivariant under orthogonal transformations.
3. **Bianchi four-point and isotropic-finite holonomy**: Exact zero-curvature holonomy identities
   and uniqueness theorems for four non-orthogonal null lines `(Lᵢ, Lⱼ, Lₖ, Lₗ)` with distinct
   nonzero spectral parameters `(m₁, m₂)` and for mixed isotropic-finite Darboux quadrilaterals.

## Main declarations

- `LinearMap.BilinForm.wedgeSkewAlt`, `LinearMap.BilinForm.wedgeSkewEndo`,
  `LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι`,
  `LinearMap.BilinForm.wedgeSkewEndo_skew`, `LinearMap.BilinForm.wedgeSkewEndo_conj_isometry`,
  `LinearMap.BilinForm.wedgeSkewEndo_comp_of_isotropic`,
  `LinearMap.BilinForm.wedgeSkewEndo_comm_of_isotropic`,
  `LinearMap.BilinForm.wedgeSkewEndo_sq_eq_zero_of_totallyIsotropic`,
  `LinearMap.BilinForm.unipotentGauge`, `LinearMap.BilinForm.unipotentGauge_comp`,
  `LinearMap.BilinForm.unipotentGauge_isometry`
- `LinearMap.BilinForm.IsNullLine`, `LinearMap.BilinForm.NotOrthoLines`,
  `LinearMap.BilinForm.mapLine`, `LinearMap.BilinForm.lorentzBoost`,
  `LinearMap.BilinForm.lorentzBoost_apply_of_reps`, `LinearMap.BilinForm.lorentzBoost_apply_left`,
  `LinearMap.BilinForm.lorentzBoost_apply_right`, `LinearMap.BilinForm.lorentzBoost_apply_perp`,
  `LinearMap.BilinForm.lorentzBoost_one`, `LinearMap.BilinForm.lorentzBoost_comp`,
  `LinearMap.BilinForm.lorentzBoost_symm_inv`, `LinearMap.BilinForm.lorentzBoost_isometry`,
  `LinearMap.BilinForm.lorentzBoost_conj_isometry`
- `LinearMap.BilinForm.bianchiFourPoint_holonomy`, `LinearMap.BilinForm.bianchiFourPoint_unique`,
  `LinearMap.BilinForm.isotropicFinite_holonomy`

## References

* Joseph Cho, Mason Pember, Wayne Rossman, *Special cases of the discretization principle via
  permutability*, arXiv:2603.21870 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Module Projectivization

namespace LinearMap.BilinForm

section CommRing

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

/-- The alternating bilinear map `(u, v) ↦ (y ↦ B y u • v - B y v • u)` attached to a bilinear
form `B : LinearMap.BilinForm R V`. -/
def wedgeSkewAlt (B : LinearMap.BilinForm R V) : V [⋀^Fin 2]→ₗ[R] (V →ₗ[R] V) where
  toFun v := (B.flip (v 0)).smulRight (v 1) - (B.flip (v 1)).smulRight (v 0)
  map_update_add' := by
    intro _ m i x y
    fin_cases i <;> ext z <;>
      simp [LinearMap.sub_apply, LinearMap.smulRight_apply,
        map_add, add_smul, smul_add] <;> module
  map_update_smul' := by
    intro _ m i c x
    fin_cases i <;> ext z <;>
      simp [LinearMap.sub_apply, LinearMap.smulRight_apply,
        map_smul, smul_eq_mul, mul_smul] <;> module
  map_eq_zero_of_eq' := by
    intro v i j hij hne
    fin_cases i <;> fin_cases j <;> simp_all

/-- Evaluation of `B.wedgeSkewAlt` on two vectors `u, v : V` and `y : V`. -/
@[simp]
theorem wedgeSkewAlt_apply (B : LinearMap.BilinForm R V) (u v y : V) :
    B.wedgeSkewAlt ![u, v] y = B y u • v - B y v • u := by
  simp [wedgeSkewAlt]

private def wedgeSkewAltFamily (B : LinearMap.BilinForm R V) :
    ∀ i : ℕ, V [⋀^Fin i]→ₗ[R] (V →ₗ[R] V)
  | 2 => B.wedgeSkewAlt
  | _ => 0

/-- The exterior skew-endomorphism homomorphism `Φ_B : ⋀^* V →ₗ[R] End_R(V)` induced on degree `2`
by `u ∧ v ↦ (y ↦ B y u • v - B y v • u)` and vanishing in all other degrees. -/
def wedgeSkewEndo (B : LinearMap.BilinForm R V) : ExteriorAlgebra R V →ₗ[R] (V →ₗ[R] V) :=
  ExteriorAlgebra.liftAlternating B.wedgeSkewAltFamily

/-- Evaluation of `B.wedgeSkewEndo` on a pure bivector `ι R u * ι R v`. -/
@[simp]
theorem wedgeSkewEndo_ι_mul_ι (B : LinearMap.BilinForm R V) (u v y : V) :
    B.wedgeSkewEndo (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) y = B y u • v - B y v • u := by
  have h : ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v =
      ExteriorAlgebra.ιMulti R 2 ![u, v] := by
    rw [ExteriorAlgebra.ιMulti_apply]
    simp [List.ofFn_succ]
  rw [h, wedgeSkewEndo, ExteriorAlgebra.liftAlternating_apply_ιMulti]
  rfl

private theorem wedgeSkewEndo_ι_mul_ι_mul_ι (B : LinearMap.BilinForm R V) (m n p : V)
    (z : ExteriorAlgebra R V) :
    B.wedgeSkewEndo
      (ExteriorAlgebra.ι R m * (ExteriorAlgebra.ι R n * (ExteriorAlgebra.ι R p * z))) = 0 := by
  rw [wedgeSkewEndo, ExteriorAlgebra.liftAlternating_ι_mul, ExteriorAlgebra.liftAlternating_ι_mul,
    ExteriorAlgebra.liftAlternating_ι_mul]
  have hfn : (fun i : ℕ ↦
      (((B.wedgeSkewAltFamily (i + 3)).curryLeft m).curryLeft n).curryLeft p) = 0 := by
    ext i : 1
    cases i <;> rfl
  rw [hfn]
  simp

/-- Every endomorphism in the image of `B.wedgeSkewEndo` is `B`-skew-adjoint when `B` is
symmetric. -/
theorem wedgeSkewEndo_skew (B : LinearMap.BilinForm R V) (hB : B.IsSymm)
    (ω : ExteriorAlgebra R V) (x y : V) :
    B (B.wedgeSkewEndo ω x) y + B x (B.wedgeSkewEndo ω y) = 0 := by
  induction ω using CliffordAlgebra.left_induction with
  | algebraMap r =>
    have h0 : B.wedgeSkewEndo (algebraMap R (ExteriorAlgebra R V) r) = 0 := by
      simp [wedgeSkewEndo, wedgeSkewAltFamily]
    simp [h0]
  | add ω₁ ω₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply]
    linear_combination ih₁ + ih₂
  | ι_mul ω m ih =>
    clear ih
    induction ω using CliffordAlgebra.left_induction with
    | algebraMap r =>
      have h1 : B.wedgeSkewEndo (ExteriorAlgebra.ι R m * algebraMap R (ExteriorAlgebra R V) r) =
          0 := by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul]
        simp [wedgeSkewEndo, wedgeSkewAltFamily]
      simp [h1]
    | add ω₁ ω₂ ih₁ ih₂ =>
      simp only [mul_add, map_add, LinearMap.add_apply]
      linear_combination ih₁ + ih₂
    | ι_mul ω' n ih =>
      clear ih
      induction ω' using CliffordAlgebra.left_induction with
      | algebraMap r =>
        have hmul : ExteriorAlgebra.ι R m * (ExteriorAlgebra.ι R n * algebraMap R _ r) =
            r • (ExteriorAlgebra.ι R m * ExteriorAlgebra.ι R n) := by
          rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, mul_smul_comm]
        rw [hmul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul]
        simp only [wedgeSkewEndo_ι_mul_ι, map_sub, map_smul, LinearMap.sub_apply,
          LinearMap.smul_apply, smul_eq_mul]
        rw [hB.eq x m, hB.eq x n, hB.eq y m, hB.eq y n]
        ring
      | add ω₁ ω₂ ih₁ ih₂ =>
        simp only [mul_add, map_add, LinearMap.add_apply]
        linear_combination ih₁ + ih₂
      | ι_mul ω'' p _ =>
        simp [wedgeSkewEndo_ι_mul_ι_mul_ι]

/-- Orthogonal equivariance of `B.wedgeSkewEndo` on pure bivectors under a `B`-isometry
`g : V ≃ₗ[R] V`. -/
theorem wedgeSkewEndo_conj_isometry (B : LinearMap.BilinForm R V) (g : V ≃ₗ[R] V)
    (hg : ∀ x y, B (g x) (g y) = B x y) (u v : V) :
    g.toLinearMap ∘ₗ B.wedgeSkewEndo (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) ∘ₗ
        g.symm.toLinearMap =
      B.wedgeSkewEndo (ExteriorAlgebra.ι R (g u) * ExteriorAlgebra.ι R (g v)) := by
  ext y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, wedgeSkewEndo_ι_mul_ι, map_sub,
    map_smul]
  have h1 : B (g.symm y) u = B y (g u) := by
    simpa [LinearEquiv.apply_symm_apply] using (hg (g.symm y) u).symm
  have h2 : B (g.symm y) v = B y (g v) := by
    simpa [LinearEquiv.apply_symm_apply] using (hg (g.symm y) v).symm
  rw [h1, h2]

/-- Composition formula for `B.wedgeSkewEndo` along a common isotropic vector `u` with two
vectors `w₁, w₂` orthogonal to `u`. -/
theorem wedgeSkewEndo_comp_of_isotropic (B : LinearMap.BilinForm R V) (hB : B.IsSymm)
    {u w₁ w₂ : V} (hu : B u u = 0) (hw₁ : B u w₁ = 0) (hw₂ : B u w₂ = 0) (y : V) :
    B.wedgeSkewEndo (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R w₁)
        (B.wedgeSkewEndo (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R w₂) y) =
      -(B w₁ w₂ * B y u) • u := by
  simp only [wedgeSkewEndo_ι_mul_ι, map_sub, map_smul]
  rw [hu, hw₁, hB.eq w₂ u, hw₂, hB.eq w₂ w₁]
  simp only [zero_smul, sub_zero, zero_sub, smul_neg, smul_smul]
  module

/-- Commutativity of `B.wedgeSkewEndo (ι u * ι w₁)` and `B.wedgeSkewEndo (ι u * ι w₂)` when
`u` is `B`-isotropic and `w₁, w₂` are `B`-orthogonal to `u`. -/
theorem wedgeSkewEndo_comm_of_isotropic (B : LinearMap.BilinForm R V) (hB : B.IsSymm)
    {u w₁ w₂ : V} (hu : B u u = 0) (hw₁ : B u w₁ = 0) (hw₂ : B u w₂ = 0) :
    B.wedgeSkewEndo (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R w₁) ∘ₗ
        B.wedgeSkewEndo (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R w₂) =
      B.wedgeSkewEndo (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R w₂) ∘ₗ
        B.wedgeSkewEndo (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R w₁) := by
  ext y
  simp only [LinearMap.comp_apply]
  rw [wedgeSkewEndo_comp_of_isotropic B hB hu hw₁ hw₂ y,
    wedgeSkewEndo_comp_of_isotropic B hB hu hw₂ hw₁ y, hB.eq w₁ w₂]

/-- Nilpotency `(Φ_B(ι u * ι v))² = 0` when `u` and `v` span a totally `B`-isotropic
subspace. -/
theorem wedgeSkewEndo_sq_eq_zero_of_totallyIsotropic (B : LinearMap.BilinForm R V) (hB : B.IsSymm)
    {u v : V} (hu : B u u = 0) (hv : B v v = 0) (huv : B u v = 0) :
    B.wedgeSkewEndo (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) ∘ₗ
        B.wedgeSkewEndo (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) = 0 := by
  ext y
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  rw [wedgeSkewEndo_comp_of_isotropic B hB hu huv huv y, hv, zero_mul, neg_zero, zero_smul]

/-- The unipotent gauge endomorphism `U_ω(t) = id + t • Φ_B(ω)` attached to a bivector `ω` and
scalar `t`. -/
@[expose] def unipotentGauge (B : LinearMap.BilinForm R V) (ω : ExteriorAlgebra R V)
    (t : R) : V →ₗ[R] V :=
  LinearMap.id + t • B.wedgeSkewEndo ω

/-- Evaluation of `B.unipotentGauge ω t` on a vector `y`. -/
theorem unipotentGauge_apply (B : LinearMap.BilinForm R V) (ω : ExteriorAlgebra R V)
    (t : R) (y : V) :
    B.unipotentGauge ω t y = y + t • B.wedgeSkewEndo ω y :=
  rfl

/-- Evaluation of `B.unipotentGauge ω t` at `t = 0`. -/
@[simp]
theorem unipotentGauge_zero (B : LinearMap.BilinForm R V) (ω : ExteriorAlgebra R V) :
    B.unipotentGauge ω 0 = LinearMap.id := by
  simp [unipotentGauge]

/-- Additive group law `U_ω(s) ∘ₗ U_ω(t) = U_ω(s + t)` when `(Φ_B(ω))² = 0`. -/
theorem unipotentGauge_comp (B : LinearMap.BilinForm R V) {ω : ExteriorAlgebra R V}
    (hsq : B.wedgeSkewEndo ω ∘ₗ B.wedgeSkewEndo ω = 0) (s t : R) :
    B.unipotentGauge ω s ∘ₗ B.unipotentGauge ω t = B.unipotentGauge ω (s + t) := by
  ext y
  have hsq_y : B.wedgeSkewEndo ω (B.wedgeSkewEndo ω y) = 0 :=
    LinearMap.congr_fun hsq y
  simp only [unipotentGauge, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.smul_apply, map_add, map_smul, hsq_y, smul_zero, add_zero]
  module

/-- Every unipotent gauge endomorphism `U_ω(t)` with `(Φ_B(ω))² = 0` preserves the symmetric
bilinear form `B`. -/
theorem unipotentGauge_isometry (B : LinearMap.BilinForm R V) (hB : B.IsSymm)
    {ω : ExteriorAlgebra R V} (hsq : B.wedgeSkewEndo ω ∘ₗ B.wedgeSkewEndo ω = 0)
    (t : R) (x y : V) :
    B (B.unipotentGauge ω t x) (B.unipotentGauge ω t y) = B x y := by
  have hskew : B (B.wedgeSkewEndo ω x) y + B x (B.wedgeSkewEndo ω y) = 0 :=
    B.wedgeSkewEndo_skew hB ω x y
  have hsq_y : B.wedgeSkewEndo ω (B.wedgeSkewEndo ω y) = 0 :=
    LinearMap.congr_fun hsq y
  have hquad : B (B.wedgeSkewEndo ω x) (B.wedgeSkewEndo ω y) = 0 := by
    have h0 := B.wedgeSkewEndo_skew hB ω x (B.wedgeSkewEndo ω y)
    rw [hsq_y, map_zero, add_zero] at h0
    exact h0
  simp only [unipotentGauge, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
    map_add, map_smul, smul_eq_mul, hquad, mul_zero, add_zero]
  linear_combination t * hskew

end CommRing

section Field

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

private theorem submodule_eq_span_rep (L : Projectivization K V) :
    L.submodule = K ∙ L.rep := by
  conv_lhs => rw [← L.mk_rep]
  exact Projectivization.submodule_mk L.rep L.rep_ne_zero

private theorem rep_mem_submodule (L : Projectivization K V) :
    L.rep ∈ L.submodule := by
  rw [submodule_eq_span_rep]
  exact Submodule.mem_span_singleton_self L.rep

/-- A projective point `L : Projectivization K V` is a `B`-null line if `B` vanishes identically
on the corresponding `1`-dimensional subspace `L.submodule`. -/
def IsNullLine (B : LinearMap.BilinForm K V) (L : Projectivization K V) : Prop :=
  ∀ v : V, v ∈ L.submodule → B v v = 0

/-- Characterization of `B.IsNullLine` in terms of any nonzero generator `v`. -/
theorem isNullLine_iff_of_mem {B : LinearMap.BilinForm K V} {L : Projectivization K V}
    {v : V} (hv : v ∈ L.submodule) (hv0 : v ≠ 0) :
    B.IsNullLine L ↔ B v v = 0 := by
  constructor
  · intro hL
    exact hL v hv
  · intro hvv w hw
    have hspan : L.submodule = K ∙ v := by
      have hmk : Projectivization.mk K v hv0 = L := by
        rw [← L.mk_rep, Projectivization.mk_eq_mk_iff']
        have hmem : v ∈ K ∙ L.rep := by
          simpa [submodule_eq_span_rep] using hv
        exact Submodule.mem_span_singleton.mp hmem
      rw [← hmk]
      exact Projectivization.submodule_mk v hv0
    rw [hspan, Submodule.mem_span_singleton] at hw
    rcases hw with ⟨c, rfl⟩
    simp [hvv]

/-- Characterization of `B.IsNullLine (Projectivization.mk K v hv)` via `B v v = 0`. -/
@[simp]
theorem isNullLine_mk_iff (B : LinearMap.BilinForm K V) (v : V) (hv : v ≠ 0) :
    B.IsNullLine (Projectivization.mk K v hv) ↔ B v v = 0 :=
  isNullLine_iff_of_mem
    (by rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self v) hv

/-- Two projective lines `L, L' : Projectivization K V` are non-orthogonal with respect to `B`
if `B` does not vanish identically on `L.submodule × L'.submodule`. -/
def NotOrthoLines (B : LinearMap.BilinForm K V) (L L' : Projectivization K V) : Prop :=
  ∃ v ∈ L.submodule, ∃ v' ∈ L'.submodule, B v v' ≠ 0

/-- Symmetry of `B.NotOrthoLines` when `B` is symmetric. -/
theorem NotOrthoLines.symm {B : LinearMap.BilinForm K V} (hB : B.IsSymm)
    {L L' : Projectivization K V} (h : B.NotOrthoLines L L') :
    B.NotOrthoLines L' L := by
  rcases h with ⟨v, hv, v', hv', hne⟩
  refine ⟨v', hv', v, hv, ?_⟩
  rwa [hB.eq]

/-- Characterization of `B.NotOrthoLines L L'` in terms of any nonzero representatives. -/
theorem notOrthoLines_iff_of_mem {B : LinearMap.BilinForm K V} {L L' : Projectivization K V}
    {v : V} (hv : v ∈ L.submodule) (hv0 : v ≠ 0)
    {v' : V} (hv' : v' ∈ L'.submodule) (hv'0 : v' ≠ 0) :
    B.NotOrthoLines L L' ↔ B v v' ≠ 0 := by
  have hspanL : L.submodule = K ∙ v := by
    have hmk : Projectivization.mk K v hv0 = L := by
      rw [← L.mk_rep, Projectivization.mk_eq_mk_iff']
      exact Submodule.mem_span_singleton.mp (by simpa [submodule_eq_span_rep] using hv)
    rw [← hmk]
    exact Projectivization.submodule_mk v hv0
  have hspanL' : L'.submodule = K ∙ v' := by
    have hmk : Projectivization.mk K v' hv'0 = L' := by
      rw [← L'.mk_rep, Projectivization.mk_eq_mk_iff']
      exact Submodule.mem_span_singleton.mp (by simpa [submodule_eq_span_rep] using hv')
    rw [← hmk]
    exact Projectivization.submodule_mk v' hv'0
  constructor
  · rintro ⟨w, hw, w', hw', hne⟩
    rw [hspanL, Submodule.mem_span_singleton] at hw
    rw [hspanL', Submodule.mem_span_singleton] at hw'
    rcases hw with ⟨a, rfl⟩
    rcases hw' with ⟨b, rfl⟩
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, not_or] at hne
    exact hne.2.2
  · intro hne
    exact ⟨v, hv, v', hv', hne⟩

/-- Pushforward of a projective line `L : Projectivization K V` along a linear map `T : V →ₗ[K] V`
that does not annihilate `L.rep`. -/
def mapLine (T : V →ₗ[K] V) (L : Projectivization K V) (hT : T L.rep ≠ 0) :
    Projectivization K V :=
  Projectivization.mk K (T L.rep) hT

/-- `mapLine T L hT` agrees with `Projectivization.mk K (T v) hTv` for any nonzero `v ∈ L`. -/
theorem mapLine_eq_mk {T : V →ₗ[K] V} {L : Projectivization K V} {hT : T L.rep ≠ 0}
    {v : V} (hv : v ∈ L.submodule) (hTv : T v ≠ 0) :
    mapLine T L hT = Projectivization.mk K (T v) hTv := by
  rw [mapLine, Projectivization.mk_eq_mk_iff']
  have hmem : v ∈ K ∙ L.rep := by
    simpa [submodule_eq_span_rep] using hv
  rcases Submodule.mem_span_singleton.mp hmem with ⟨a, rfl⟩
  have ha : a ≠ 0 := by
    rintro rfl
    exact hTv (by simp)
  exact ⟨a⁻¹, by rw [map_smul, inv_smul_smul₀ ha]⟩

/-- The raw vector-level Lorentz boost formula on representatives `v, v' : V`. -/
def lorentzBoostVec (B : LinearMap.BilinForm K V) (v v' : V) (lam : K) : V →ₗ[K] V where
  toFun y :=
    y + ((lam⁻¹ - 1) * (B y v' / B v v')) • v + ((lam - 1) * (B y v / B v v')) • v'
  map_add' x y := by
    simp only [map_add, LinearMap.add_apply, add_div, mul_add, add_smul]
    module
  map_smul' c x := by
    have h1 : B (c • x) v' = c * B x v' := by simp
    have h2 : B (c • x) v = c * B x v := by simp
    simp only [h1, h2, RingHom.id_apply, smul_add, smul_smul, div_eq_mul_inv, mul_left_comm,
      mul_assoc]

/-- Representative independence of `lorentzBoostVec` under nonzero rescalings of `v` and `v'`. -/
theorem lorentzBoostVec_scale (B : LinearMap.BilinForm K V) (v v' : V) (lam a b : K)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    B.lorentzBoostVec (a • v) (b • v') lam = B.lorentzBoostVec v v' lam := by
  ext y
  simp only [lorentzBoostVec, LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply,
    smul_eq_mul, smul_smul]
  congr 1
  · congr 1
    field_simp [ha, hb]
  · field_simp [ha, hb]

/-- The null-pair Lorentz boost `Γ_L^{L'}(lam) : V →ₗ[K] V` attached to a pair of projective
lines `L, L' : Projectivization K V` and scalar `lam : K`. When `L` and `L'` are non-orthogonal
null lines, it scales `L'` by `lam`, scales `L` by `lam⁻¹`, and fixes `(L ⊔ L')ᗮ`. -/
def lorentzBoost (B : LinearMap.BilinForm K V) (L L' : Projectivization K V) (lam : K) :
    V →ₗ[K] V :=
  B.lorentzBoostVec L.rep L'.rep lam

/-- Explicit formula for `B.lorentzBoost L L' lam y` in terms of any nonzero representatives
`v ∈ L.submodule` and `v' ∈ L'.submodule`. -/
theorem lorentzBoost_apply_of_reps (B : LinearMap.BilinForm K V) {L L' : Projectivization K V}
    {v : V} (hv : v ∈ L.submodule) (hv0 : v ≠ 0)
    {v' : V} (hv' : v' ∈ L'.submodule) (hv'0 : v' ≠ 0) (lam : K) (y : V) :
    B.lorentzBoost L L' lam y =
      y + ((lam⁻¹ - 1) * (B y v' / B v v')) • v + ((lam - 1) * (B y v / B v v')) • v' := by
  have hmem1 : v ∈ K ∙ L.rep := by
    simpa [submodule_eq_span_rep] using hv
  have hmem2 : v' ∈ K ∙ L'.rep := by
    simpa [submodule_eq_span_rep] using hv'
  rcases Submodule.mem_span_singleton.mp hmem1 with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp hmem2 with ⟨b, rfl⟩
  have ha : a ≠ 0 := by
    rintro rfl
    exact hv0 (zero_smul K _)
  have hb : b ≠ 0 := by
    rintro rfl
    exact hv'0 (zero_smul K _)
  have hsc := B.lorentzBoostVec_scale L.rep L'.rep lam a b ha hb
  exact (LinearMap.congr_fun hsc y).symm

/-- `B.lorentzBoost L L' lam` scales any generator `v ∈ L` by `lam⁻¹`. -/
theorem lorentzBoost_apply_left (B : LinearMap.BilinForm K V) {L L' : Projectivization K V}
    (hL : B.IsNullLine L) (hno : B.NotOrthoLines L L')
    {v : V} (hv : v ∈ L.submodule) (lam : K) :
    B.lorentzBoost L L' lam v = lam⁻¹ • v := by
  by_cases hv0 : v = 0
  · subst hv0; simp
  · have hrep0 : L'.rep ≠ 0 := L'.rep_ne_zero
    have hrep_mem : L'.rep ∈ L'.submodule := rep_mem_submodule L'
    have hBvv : B v v = 0 := hL v hv
    have hBvv' : B v L'.rep ≠ 0 :=
      (notOrthoLines_iff_of_mem hv hv0 hrep_mem hrep0).mp hno
    rw [B.lorentzBoost_apply_of_reps hv hv0 hrep_mem hrep0 lam v, hBvv, zero_div, mul_zero,
      zero_smul, add_zero, div_self hBvv', mul_one]
    module

/-- `B.lorentzBoost L L' lam` scales any generator `v' ∈ L'` by `lam`. -/
theorem lorentzBoost_apply_right (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    {L L' : Projectivization K V}
    (hL' : B.IsNullLine L') (hno : B.NotOrthoLines L L')
    {v' : V} (hv' : v' ∈ L'.submodule) (lam : K) :
    B.lorentzBoost L L' lam v' = lam • v' := by
  by_cases hv'0 : v' = 0
  · subst hv'0; simp
  · have hrep0 : L.rep ≠ 0 := L.rep_ne_zero
    have hrep_mem : L.rep ∈ L.submodule := rep_mem_submodule L
    have hBv'v' : B v' v' = 0 := hL' v' hv'
    have hBrepv' : B L.rep v' ≠ 0 :=
      (notOrthoLines_iff_of_mem hrep_mem hrep0 hv' hv'0).mp hno
    rw [B.lorentzBoost_apply_of_reps hrep_mem hrep0 hv' hv'0 lam v', hBv'v', zero_div, mul_zero,
      zero_smul, add_zero, hB.eq v' L.rep, div_self hBrepv', mul_one]
    module

/-- `B.lorentzBoost L L' lam` fixes every vector `w` orthogonal to both `L` and `L'`. -/
theorem lorentzBoost_apply_perp (B : LinearMap.BilinForm K V) {L L' : Projectivization K V}
    {w : V} (hwL : ∀ v ∈ L.submodule, B w v = 0) (hwL' : ∀ v' ∈ L'.submodule, B w v' = 0)
    (lam : K) :
    B.lorentzBoost L L' lam w = w := by
  simp [lorentzBoost, lorentzBoostVec, hwL L.rep (rep_mem_submodule L),
    hwL' L'.rep (rep_mem_submodule L')]

/-- `B.lorentzBoost L L' 1 = LinearMap.id`. -/
@[simp]
theorem lorentzBoost_one (B : LinearMap.BilinForm K V) (L L' : Projectivization K V) :
    B.lorentzBoost L L' 1 = LinearMap.id := by
  ext y
  simp [lorentzBoost, lorentzBoostVec]

/-- Multiplicative law `Γ_L^{L'}(lam) ∘ₗ Γ_L^{L'}(μ) = Γ_L^{L'}(lam * μ)` for non-orthogonal
null lines `L, L'` and nonzero parameters `lam, μ`. -/
theorem lorentzBoost_comp (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    {L L' : Projectivization K V} (hL : B.IsNullLine L) (hL' : B.IsNullLine L')
    (hno : B.NotOrthoLines L L') {lam μ : K} (hlam : lam ≠ 0) (hμ : μ ≠ 0) :
    B.lorentzBoost L L' lam ∘ₗ B.lorentzBoost L L' μ = B.lorentzBoost L L' (lam * μ) := by
  ext y
  have hv_mem : L.rep ∈ L.submodule := rep_mem_submodule L
  have hv'_mem : L'.rep ∈ L'.submodule := rep_mem_submodule L'
  have hvv : B L.rep L.rep = 0 := hL L.rep hv_mem
  have hv'v' : B L'.rep L'.rep = 0 := hL' L'.rep hv'_mem
  have hvv' : B L.rep L'.rep ≠ 0 :=
    (notOrthoLines_iff_of_mem hv_mem L.rep_ne_zero hv'_mem L'.rep_ne_zero).mp hno
  have hv'v : B L'.rep L.rep = B L.rep L'.rep := hB.eq L'.rep L.rep
  simp only [LinearMap.comp_apply, lorentzBoost, lorentzBoostVec, LinearMap.coe_mk, AddHom.coe_mk,
    map_add, map_smul, hvv, hv'v', hv'v, div_self hvv', zero_div, mul_zero, mul_one,
    zero_smul, add_zero]
  have h3 : (B y L'.rep / B L.rep L'.rep) * ((lam⁻¹ - 1) + (μ⁻¹ - 1) * (1 + (lam⁻¹ - 1))) =
      ((lam * μ)⁻¹ - 1) * (B y L'.rep / B L.rep L'.rep) := by
    field_simp [hlam, hμ, hvv']
    ring
  have h4 : (B y L.rep / B L.rep L'.rep) * ((lam - 1) + (μ - 1) * (1 + (lam - 1))) =
      (lam * μ - 1) * (B y L.rep / B L.rep L'.rep) := by
    field_simp [hlam, hμ, hvv']
    ring
  calc
    _ = y + ((B y L'.rep / B L.rep L'.rep) * ((lam⁻¹ - 1) + (μ⁻¹ - 1) * (1 + (lam⁻¹ - 1)))) •
          L.rep +
        ((B y L.rep / B L.rep L'.rep) * ((lam - 1) + (μ - 1) * (1 + (lam - 1)))) • L'.rep := by
          module
    _ = y + (((lam * μ)⁻¹ - 1) * (B y L'.rep / B L.rep L'.rep)) • L.rep +
          ((lam * μ - 1) * (B y L.rep / B L.rep L'.rep)) • L'.rep := by
          rw [h3, h4]

/-- Pair-reversal law `Γ_{L'}^L(lam) = Γ_L^{L'}(lam⁻¹)` when `B` is symmetric. -/
theorem lorentzBoost_symm_inv (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (L L' : Projectivization K V) (lam : K) :
    B.lorentzBoost L' L lam = B.lorentzBoost L L' lam⁻¹ := by
  ext y
  simp only [lorentzBoost, lorentzBoostVec, LinearMap.coe_mk, AddHom.coe_mk, inv_inv,
    hB.eq L'.rep L.rep]
  module

/-- Every null-pair Lorentz boost `Γ_L^{L'}(lam)` (`lam ≠ 0`) preserves the symmetric bilinear
form `B`. -/
theorem lorentzBoost_isometry (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    {L L' : Projectivization K V} (hL : B.IsNullLine L) (hL' : B.IsNullLine L')
    (hno : B.NotOrthoLines L L') {lam : K} (hlam : lam ≠ 0) (x y : V) :
    B (B.lorentzBoost L L' lam x) (B.lorentzBoost L L' lam y) = B x y := by
  have hv_mem : L.rep ∈ L.submodule := rep_mem_submodule L
  have hv'_mem : L'.rep ∈ L'.submodule := rep_mem_submodule L'
  have hvv : B L.rep L.rep = 0 := hL L.rep hv_mem
  have hv'v' : B L'.rep L'.rep = 0 := hL' L'.rep hv'_mem
  have hvv' : B L.rep L'.rep ≠ 0 :=
    (notOrthoLines_iff_of_mem hv_mem L.rep_ne_zero hv'_mem L'.rep_ne_zero).mp hno
  have hv'v : B L'.rep L.rep = B L.rep L'.rep := hB.eq L'.rep L.rep
  have hyv : B L.rep y = B y L.rep := hB.eq L.rep y
  have hyv' : B L'.rep y = B y L'.rep := hB.eq L'.rep y
  simp only [lorentzBoost, lorentzBoostVec, LinearMap.coe_mk, AddHom.coe_mk,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hvv, hv'v', hv'v, hyv, hyv']
  field_simp [hlam, hvv']
  ring

/-- Orthogonal equivariance `g ∘ₗ Γ_L^{L'}(lam) ∘ₗ g⁻¹ = Γ_{g(L)}^{g(L')}(lam)` under any
`B`-isometry `g : V ≃ₗ[K] V`. -/
theorem lorentzBoost_conj_isometry (B : LinearMap.BilinForm K V) (g : V ≃ₗ[K] V)
    (hg : ∀ x y, B (g x) (g y) = B x y) (L L' : Projectivization K V) (lam : K) :
    g.toLinearMap ∘ₗ B.lorentzBoost L L' lam ∘ₗ g.symm.toLinearMap =
      B.lorentzBoost
        (mapLine g.toLinearMap L (g.map_ne_zero_iff.mpr L.rep_ne_zero))
        (mapLine g.toLinearMap L' (g.map_ne_zero_iff.mpr L'.rep_ne_zero)) lam := by
  have hgL :
      g L.rep ∈ (mapLine g.toLinearMap L (g.map_ne_zero_iff.mpr L.rep_ne_zero)).submodule := by
    rw [mapLine, Projectivization.submodule_mk]
    exact Submodule.mem_span_singleton_self _
  have hgL' :
      g L'.rep ∈ (mapLine g.toLinearMap L' (g.map_ne_zero_iff.mpr L'.rep_ne_zero)).submodule := by
    rw [mapLine, Projectivization.submodule_mk]
    exact Submodule.mem_span_singleton_self _
  ext y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap,
    B.lorentzBoost_apply_of_reps hgL (g.map_ne_zero_iff.mpr L.rep_ne_zero)
      hgL' (g.map_ne_zero_iff.mpr L'.rep_ne_zero) lam y]
  simp only [lorentzBoost, lorentzBoostVec, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul]
  have h1 : B (g.symm y) L'.rep = B y (g L'.rep) := by
    simpa [LinearEquiv.apply_symm_apply] using (hg (g.symm y) L'.rep).symm
  have h2 : B (g.symm y) L.rep = B y (g L.rep) := by
    simpa [LinearEquiv.apply_symm_apply] using (hg (g.symm y) L.rep).symm
  rw [h1, h2, hg L.rep L'.rep, LinearEquiv.apply_symm_apply]

/-- **Bianchi four-point flat-holonomy theorem**: Given pairwise non-orthogonal null lines
`Lᵢ, Lⱼ, Lₗ : Projectivization K V` and distinct nonzero spectral parameters `m₁, m₂ : K`, the
fourth null line `Lₖ := Γ_{Lᵢ}^{Lⱼ}(1 - m₂ / m₁)(Lₗ)` satisfies `Lₖ = Γ_{Lᵢ}^{Lₗ}(1 - m₁ / m₂)(Lⱼ)`,
is non-orthogonal to `Lᵢ, Lⱼ, Lₗ`, and yields the exact zero-curvature holonomy identity
`Γ_{Lⱼ}^{Lₖ}(1 - t / m₂) ∘ₗ Γ_{Lᵢ}^{Lⱼ}(1 - t / m₁) =`
`Γ_{Lₗ}^{Lₖ}(1 - t / m₁) ∘ₗ Γ_{Lᵢ}^{Lₗ}(1 - t / m₂)`
for all `t ≠ m₁, m₂`. -/
theorem bianchiFourPoint_holonomy (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    {Lᵢ Lⱼ Lₗ : Projectivization K V}
    (hLᵢ : B.IsNullLine Lᵢ) (hLⱼ : B.IsNullLine Lⱼ) (hLₗ : B.IsNullLine Lₗ)
    (hij : B.NotOrthoLines Lᵢ Lⱼ) (hil : B.NotOrthoLines Lᵢ Lₗ) (hjl : B.NotOrthoLines Lⱼ Lₗ)
    {m₁ m₂ : K} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hm₁₂ : m₁ ≠ m₂) :
    let T₁₂ := B.lorentzBoost Lᵢ Lⱼ (1 - m₂ / m₁)
    have hT₁₂ : T₁₂ Lₗ.rep ≠ 0 := by
      intro h0
      have hlam12 : 1 - m₂ / m₁ ≠ 0 :=
        sub_ne_zero.mpr (fun heq => hm₁₂ ((div_eq_one_iff_eq hm₁).mp heq.symm).symm)
      have hiso := B.lorentzBoost_isometry hB hLᵢ hLⱼ hij hlam12 Lₗ.rep Lᵢ.rep
      rw [h0, map_zero] at hiso
      have hil_rep : B Lᵢ.rep Lₗ.rep ≠ 0 :=
        (notOrthoLines_iff_of_mem (rep_mem_submodule Lᵢ) Lᵢ.rep_ne_zero
          (rep_mem_submodule Lₗ) Lₗ.rep_ne_zero).mp hil
      exact hil_rep (hB.eq Lᵢ.rep Lₗ.rep ▸ hiso.symm)
    let Lₖ := mapLine T₁₂ Lₗ hT₁₂
    B.IsNullLine Lₖ ∧
    B.NotOrthoLines Lⱼ Lₖ ∧
    B.NotOrthoLines Lₗ Lₖ ∧
    B.NotOrthoLines Lᵢ Lₖ ∧
    (∃ hT₂₁ : B.lorentzBoost Lᵢ Lₗ (1 - m₁ / m₂) Lⱼ.rep ≠ 0,
      Lₖ = mapLine (B.lorentzBoost Lᵢ Lₗ (1 - m₁ / m₂)) Lⱼ hT₂₁) ∧
    ∀ t : K, t ≠ m₁ → t ≠ m₂ →
      B.lorentzBoost Lⱼ Lₖ (1 - t / m₂) ∘ₗ B.lorentzBoost Lᵢ Lⱼ (1 - t / m₁) =
        B.lorentzBoost Lₗ Lₖ (1 - t / m₁) ∘ₗ B.lorentzBoost Lᵢ Lₗ (1 - t / m₂) := by
  intro T₁₂ hT₁₂ Lₖ
  set vᵢ := Lᵢ.rep
  have hvᵢ_mem : vᵢ ∈ Lᵢ.submodule := rep_mem_submodule Lᵢ
  have hrepⱼ_mem : Lⱼ.rep ∈ Lⱼ.submodule := rep_mem_submodule Lⱼ
  have hrepₗ_mem : Lₗ.rep ∈ Lₗ.submodule := rep_mem_submodule Lₗ
  have hBij_rep : B vᵢ Lⱼ.rep ≠ 0 :=
    (notOrthoLines_iff_of_mem hvᵢ_mem Lᵢ.rep_ne_zero hrepⱼ_mem Lⱼ.rep_ne_zero).mp hij
  have hBil_rep : B vᵢ Lₗ.rep ≠ 0 :=
    (notOrthoLines_iff_of_mem hvᵢ_mem Lᵢ.rep_ne_zero hrepₗ_mem Lₗ.rep_ne_zero).mp hil
  set vⱼ : V := (B vᵢ Lⱼ.rep)⁻¹ • Lⱼ.rep
  set vₗ : V := (B vᵢ Lₗ.rep)⁻¹ • Lₗ.rep
  have hvⱼ_mem : vⱼ ∈ Lⱼ.submodule := Submodule.smul_mem _ _ hrepⱼ_mem
  have hvₗ_mem : vₗ ∈ Lₗ.submodule := Submodule.smul_mem _ _ hrepₗ_mem
  have hvⱼ0 : vⱼ ≠ 0 := smul_ne_zero (inv_ne_zero hBij_rep) Lⱼ.rep_ne_zero
  have hvₗ0 : vₗ ≠ 0 := smul_ne_zero (inv_ne_zero hBil_rep) Lₗ.rep_ne_zero
  have hBij : B vᵢ vⱼ = 1 := by
    simp only [vⱼ, map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hBij_rep
  have hBil : B vᵢ vₗ = 1 := by
    simp only [vₗ, map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hBil_rep
  have hBji : B vⱼ vᵢ = 1 := hB.eq vⱼ vᵢ ▸ hBij
  have hBli : B vₗ vᵢ = 1 := hB.eq vₗ vᵢ ▸ hBil
  have hBii : B vᵢ vᵢ = 0 := hLᵢ vᵢ hvᵢ_mem
  have hBjj : B vⱼ vⱼ = 0 := hLⱼ vⱼ hvⱼ_mem
  have hBll : B vₗ vₗ = 0 := hLₗ vₗ hvₗ_mem
  set c : K := B vⱼ vₗ
  have hc : c ≠ 0 := (notOrthoLines_iff_of_mem hvⱼ_mem hvⱼ0 hvₗ_mem hvₗ0).mp hjl
  have hBlj : B vₗ vⱼ = c := hB.eq vₗ vⱼ
  set wk : V :=
    (m₁ * m₂ * c) • vᵢ + (m₂ * (m₂ - m₁)) • vⱼ + (m₁ * (m₁ - m₂)) • vₗ
  have hm₁₂' : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr hm₁₂
  have hm₂₁' : m₂ - m₁ ≠ 0 := sub_ne_zero.mpr hm₁₂.symm
  have hT₁₂_vl : T₁₂ vₗ = vₗ + (m₂ * c / (m₁ - m₂)) • vᵢ - (m₂ / m₁) • vⱼ := by
    dsimp [T₁₂]
    rw [B.lorentzBoost_apply_of_reps hvᵢ_mem Lᵢ.rep_ne_zero hvⱼ_mem hvⱼ0 (1 - m₂ / m₁) vₗ,
      hBij, hBlj, hBli, div_one, div_one]
    have h1 : ((1 - m₂ / m₁)⁻¹ - 1) * c = m₂ * c / (m₁ - m₂) := by
      field_simp [hm₁, hm₁₂']
      ring
    have h2 : ((1 - m₂ / m₁) - 1) * 1 = -(m₂ / m₁) := by
      field_simp [hm₁]
      ring
    rw [h1, h2]
    module
  have hwk_eq : (m₁ * (m₁ - m₂)) • T₁₂ vₗ = wk := by
    rw [hT₁₂_vl]
    simp only [wk, smul_sub, smul_add, smul_smul]
    have h1 : m₁ * (m₁ - m₂) * (m₂ * c / (m₁ - m₂)) = m₁ * m₂ * c := by
      field_simp [hm₁₂']
    have h2 : -(m₁ * (m₁ - m₂) * (m₂ / m₁)) = m₂ * (m₂ - m₁) := by
      field_simp [hm₁]
      ring
    rw [sub_eq_add_neg, h1, ← neg_smul, h2]
    module
  have hwk_ne : wk ≠ 0 := by
    rw [← hwk_eq]
    refine smul_ne_zero (mul_ne_zero hm₁ hm₁₂') ?_
    intro h0
    have hmem : vₗ ∈ K ∙ Lₗ.rep := by
      simpa [submodule_eq_span_rep] using hvₗ_mem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨a, ha⟩
    have ha0 : a ≠ 0 := by rintro rfl; exact hvₗ0 (by simp [← ha])
    rw [← ha, map_smul, smul_eq_zero] at h0
    rcases h0 with rfl | hrep0
    · exact ha0 rfl
    · exact hT₁₂ hrep0
  have hLk_eq_wk : Lₖ = Projectivization.mk K wk hwk_ne := by
    have hTvl_ne : T₁₂ vₗ ≠ 0 := by
      intro h0
      rw [h0, smul_zero] at hwk_eq
      exact hwk_ne hwk_eq.symm
    dsimp only [Lₖ]
    rw [mapLine_eq_mk hvₗ_mem hTvl_ne, Projectivization.mk_eq_mk_iff']
    exact ⟨(m₁ * (m₁ - m₂))⁻¹, by rw [← hwk_eq, inv_smul_smul₀ (mul_ne_zero hm₁ hm₁₂')]⟩
  have hwk_mem : wk ∈ Lₖ.submodule := by
    rw [hLk_eq_wk, Projectivization.submodule_mk]
    exact Submodule.mem_span_singleton_self wk
  have hBwk_vi : B wk vᵢ = (m₁ - m₂) ^ 2 := by
    simp only [wk, B.add_left, B.smul_left, hBii, hBji, hBli]
    ring
  have hBvi_wk : B vᵢ wk = (m₁ - m₂) ^ 2 := hB.eq vᵢ wk ▸ hBwk_vi
  have hBwk_vj : B wk vⱼ = m₁ ^ 2 * c := by
    simp only [wk, B.add_left, B.smul_left, hBij, hBjj, hBlj]
    ring
  have hBvj_wk : B vⱼ wk = m₁ ^ 2 * c := hB.eq vⱼ wk ▸ hBwk_vj
  have hBwk_vl : B wk vₗ = m₂ ^ 2 * c := by
    simp only [wk, B.add_left, B.smul_left, hBil, hBll, c]
    ring
  have hBvl_wk : B vₗ wk = m₂ ^ 2 * c := hB.eq vₗ wk ▸ hBwk_vl
  have hBwk_wk : B wk wk = 0 := by
    simp only [wk, B.add_left, B.smul_left, B.add_right, B.smul_right,
      hBii, hBjj, hBll, hBij, hBji, hBil, hBli, hBlj, c]
    ring
  have hLk_null : B.IsNullLine Lₖ :=
    (isNullLine_iff_of_mem hwk_mem hwk_ne).mpr hBwk_wk
  have hjk : B.NotOrthoLines Lⱼ Lₖ :=
    (notOrthoLines_iff_of_mem hvⱼ_mem hvⱼ0 hwk_mem hwk_ne).mpr (by
      rw [hBvj_wk]
      exact mul_ne_zero (pow_ne_zero 2 hm₁) hc)
  have hlk : B.NotOrthoLines Lₗ Lₖ :=
    (notOrthoLines_iff_of_mem hvₗ_mem hvₗ0 hwk_mem hwk_ne).mpr (by
      rw [hBvl_wk]
      exact mul_ne_zero (pow_ne_zero 2 hm₂) hc)
  have hik : B.NotOrthoLines Lᵢ Lₖ :=
    (notOrthoLines_iff_of_mem hvᵢ_mem Lᵢ.rep_ne_zero hwk_mem hwk_ne).mpr (by
      rw [hBvi_wk]
      exact pow_ne_zero 2 hm₁₂')
  set T₂₁ := B.lorentzBoost Lᵢ Lₗ (1 - m₁ / m₂)
  have hT₂₁_vj : T₂₁ vⱼ = vⱼ + (m₁ * c / (m₂ - m₁)) • vᵢ - (m₁ / m₂) • vₗ := by
    dsimp [T₂₁]
    rw [B.lorentzBoost_apply_of_reps hvᵢ_mem Lᵢ.rep_ne_zero hvₗ_mem hvₗ0 (1 - m₁ / m₂) vⱼ,
      hBil, hBji, div_one, div_one]
    have h1 : ((1 - m₁ / m₂)⁻¹ - 1) * B vⱼ vₗ = m₁ * c / (m₂ - m₁) := by
      dsimp [c]
      field_simp [hm₂, hm₂₁']
      ring
    have h2 : ((1 - m₁ / m₂) - 1) * 1 = -(m₁ / m₂) := by
      field_simp [hm₂]
      ring
    rw [h1, h2]
    module
  have hwk_eq2 : (m₂ * (m₂ - m₁)) • T₂₁ vⱼ = wk := by
    rw [hT₂₁_vj]
    simp only [wk, smul_sub, smul_add, smul_smul]
    have h1 : m₂ * (m₂ - m₁) * (m₁ * c / (m₂ - m₁)) = m₁ * m₂ * c := by
      field_simp [hm₂₁']
    have h2 : -(m₂ * (m₂ - m₁) * (m₁ / m₂)) = m₁ * (m₁ - m₂) := by
      field_simp [hm₂]
      ring
    rw [sub_eq_add_neg, h1, ← neg_smul, h2]
    module
  have hT₂₁_vj_ne : T₂₁ vⱼ ≠ 0 := by
    intro h0
    rw [h0, smul_zero] at hwk_eq2
    exact hwk_ne hwk_eq2.symm
  have hT₂₁_rep : T₂₁ Lⱼ.rep ≠ 0 := by
    intro h0
    have hmem : vⱼ ∈ K ∙ Lⱼ.rep := by
      simpa [submodule_eq_span_rep] using hvⱼ_mem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨a, ha⟩
    rw [← ha, map_smul, h0, smul_zero] at hT₂₁_vj_ne
    exact hT₂₁_vj_ne rfl
  have hLk_symm : Lₖ = mapLine T₂₁ Lⱼ hT₂₁_rep := by
    rw [hLk_eq_wk, mapLine_eq_mk hvⱼ_mem hT₂₁_vj_ne, Projectivization.mk_eq_mk_iff']
    exact ⟨m₂ * (m₂ - m₁), hwk_eq2⟩
  refine ⟨hLk_null, hjk, hlk, hik, ⟨hT₂₁_rep, hLk_symm⟩, ?_⟩
  have hpath : ∀ (L₁ L₂ : Projectivization K V) (v₁ v₂ : V) (hv₁ : v₁ ∈ L₁.submodule)
      (hv₁0 : v₁ ≠ 0) (hv₂ : v₂ ∈ L₂.submodule) (hv₂0 : v₂ ≠ 0) (p₁ p₂ : K)
      (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₁₂ : p₁ ≠ p₂)
      (hB11 : B v₁ v₁ = 0) (hBi1 : B vᵢ v₁ = 1)
      (hB12 : B v₁ v₂ = c) (hBvi_p : B vᵢ wk = (p₁ - p₂) ^ 2)
      (hBwk1 : B wk v₁ = p₁ ^ 2 * c) (hBwk2 : B wk v₂ = p₂ ^ 2 * c)
      (hwk_decomp : wk = (p₁ * p₂ * c) • vᵢ + (p₂ * (p₂ - p₁)) • v₁ + (p₁ * (p₁ - p₂)) • v₂)
      (t : K) (ht₁ : t ≠ p₁) (ht₂ : t ≠ p₂) (y : V),
      B.lorentzBoost L₁ Lₖ (1 - t / p₂) (B.lorentzBoost Lᵢ L₁ (1 - t / p₁) y) =
        y + (t * (p₁ - p₂) / (p₁ * (p₂ - t) * c) * B y v₂) • v₁ -
          (t * (p₁ - p₂) / (p₂ * (p₁ - t) * c) * B y v₁) • v₂ := by
    intro L₁ L₂ v₁ v₂ hv₁ hv₁0 hv₂ hv₂0 p₁ p₂ hp₁ hp₂ hp₁₂ hB11 hBi1 hB12 hBvi_p hBwk1 hBwk2
      hwk_decomp t ht₁ ht₂ y
    have hB1wk : B v₁ wk = p₁ ^ 2 * c := hB.eq v₁ wk ▸ hBwk1
    have hB2wk : B v₂ wk = p₂ ^ 2 * c := hB.eq v₂ wk ▸ hBwk2
    have hBywk : B y wk =
        p₁ * p₂ * c * B y vᵢ + p₂ * (p₂ - p₁) * B y v₁ + p₁ * (p₁ - p₂) * B y v₂ := by
      rw [hwk_decomp]
      simp only [map_add, map_smul, smul_eq_mul]
    set y₁ := B.lorentzBoost Lᵢ L₁ (1 - t / p₁) y
    have hy₁ : y₁ =
        y + (t / (p₁ - t) * B y v₁) • vᵢ - (t / p₁ * B y vᵢ) • v₁ := by
      dsimp [y₁]
      rw [B.lorentzBoost_apply_of_reps hvᵢ_mem Lᵢ.rep_ne_zero hv₁ hv₁0 (1 - t / p₁) y,
        hBi1, div_one, div_one]
      have ha : (1 - t / p₁)⁻¹ - 1 = t / (p₁ - t) := by
        field_simp [hp₁, sub_ne_zero.mpr ht₁.symm]
        ring
      have hb : (1 - t / p₁) - 1 = -(t / p₁) := by
        field_simp [hp₁]
        ring
      rw [ha, hb]
      module
    have hp₁t : p₁ - t ≠ 0 := sub_ne_zero.mpr ht₁.symm
    have hp₂t : p₂ - t ≠ 0 := sub_ne_zero.mpr ht₂.symm
    have hBy₁_v₁ : B y₁ v₁ = p₁ / (p₁ - t) * B y v₁ := by
      rw [hy₁]
      simp only [B.sub_left, B.add_left, B.smul_left, hBi1, hB11]
      field_simp [hp₁t]
      ring
    have hBy₁_wk : B y₁ wk =
        p₁ * ((p₂ - t) * c * B y vᵢ - (p₁ - p₂) * (p₂ - t) / (p₁ - t) * B y v₁ +
          (p₁ - p₂) * B y v₂) := by
      rw [hy₁, B.sub_left, B.add_left, B.smul_left, B.smul_left, hBywk, hBvi_p, hB1wk]
      field_simp [hp₁t]
      ring
    rw [B.lorentzBoost_apply_of_reps hv₁ hv₁0 hwk_mem hwk_ne (1 - t / p₂) y₁,
      hB1wk, hBy₁_wk, hBy₁_v₁, hy₁, hwk_decomp]
    have ha₂ : (1 - t / p₂)⁻¹ - 1 = t / (p₂ - t) := by
      field_simp [hp₂, hp₂t]
      ring
    have hb₂ : (1 - t / p₂) - 1 = -(t / p₂) := by
      field_simp [hp₂]
      ring
    rw [ha₂, hb₂]
    simp only [smul_add, smul_smul]
    have hcoeff_vi :
        t / (p₁ - t) * B y v₁ -
          t / p₂ * (p₁ / (p₁ - t) * B y v₁ / (p₁ ^ 2 * c)) * (p₁ * p₂ * c) = 0 := by
      field_simp [hp₁, hp₂, hp₂t, hp₁t, hc]
      ring
    have hcoeff_v₁ :
        -(t / p₁ * B y vᵢ) +
          t / (p₂ - t) *
            (p₁ * ((p₂ - t) * c * B y vᵢ - (p₁ - p₂) * (p₂ - t) / (p₁ - t) * B y v₁ +
              (p₁ - p₂) * B y v₂) / (p₁ ^ 2 * c)) -
          t / p₂ * (p₁ / (p₁ - t) * B y v₁ / (p₁ ^ 2 * c)) * (p₂ * (p₂ - p₁)) =
        t * (p₁ - p₂) / (p₁ * (p₂ - t) * c) * B y v₂ := by
      field_simp [hp₁, hp₂, hp₂t, hp₁t, hc]
      ring
    have hcoeff_v₂ :
        -(t / p₂ * (p₁ / (p₁ - t) * B y v₁ / (p₁ ^ 2 * c)) * (p₁ * (p₁ - p₂))) =
        -(t * (p₁ - p₂) / (p₂ * (p₁ - t) * c) * B y v₁) := by
      field_simp [hp₁, hp₂, hp₂t, hp₁t, hc]
    calc
      y + (t / (p₁ - t) * B y v₁) • vᵢ - (t / p₁ * B y vᵢ) • v₁ +
          (t / (p₂ - t) *
            (p₁ * ((p₂ - t) * c * B y vᵢ - (p₁ - p₂) * (p₂ - t) / (p₁ - t) * B y v₁ +
              (p₁ - p₂) * B y v₂) / (p₁ ^ 2 * c))) • v₁ +
          ((-(t / p₂) * (p₁ / (p₁ - t) * B y v₁ / (p₁ ^ 2 * c)) * (p₁ * p₂ * c)) • vᵢ +
            (-(t / p₂) * (p₁ / (p₁ - t) * B y v₁ / (p₁ ^ 2 * c)) * (p₂ * (p₂ - p₁))) • v₁ +
            (-(t / p₂) * (p₁ / (p₁ - t) * B y v₁ / (p₁ ^ 2 * c)) * (p₁ * (p₁ - p₂))) • v₂)
        = y +
            (t / (p₁ - t) * B y v₁ -
              t / p₂ * (p₁ / (p₁ - t) * B y v₁ / (p₁ ^ 2 * c)) * (p₁ * p₂ * c)) • vᵢ +
            (-(t / p₁ * B y vᵢ) +
              t / (p₂ - t) *
                (p₁ * ((p₂ - t) * c * B y vᵢ - (p₁ - p₂) * (p₂ - t) / (p₁ - t) * B y v₁ +
                  (p₁ - p₂) * B y v₂) / (p₁ ^ 2 * c)) -
              t / p₂ * (p₁ / (p₁ - t) * B y v₁ / (p₁ ^ 2 * c)) * (p₂ * (p₂ - p₁))) • v₁ +
            (-(t / p₂ * (p₁ / (p₁ - t) * B y v₁ / (p₁ ^ 2 * c)) * (p₁ * (p₁ - p₂)))) • v₂ := by
          module
      _ = y + (t * (p₁ - p₂) / (p₁ * (p₂ - t) * c) * B y v₂) • v₁ -
            (t * (p₁ - p₂) / (p₂ * (p₁ - t) * c) * B y v₁) • v₂ := by
          rw [hcoeff_vi, hcoeff_v₁, hcoeff_v₂, zero_smul, add_zero]
          module
  intro t ht₁ ht₂
  ext y
  simp only [LinearMap.comp_apply]
  have hL := hpath Lⱼ Lₗ vⱼ vₗ hvⱼ_mem hvⱼ0 hvₗ_mem hvₗ0 m₁ m₂ hm₁ hm₂ hm₁₂ hBjj hBij
    rfl hBvi_wk hBwk_vj hBwk_vl rfl t ht₁ ht₂ y
  have hR := hpath Lₗ Lⱼ vₗ vⱼ hvₗ_mem hvₗ0 hvⱼ_mem hvⱼ0 m₂ m₁ hm₂ hm₁ hm₁₂.symm hBll hBil
    hBlj (by rw [hBvi_wk]; ring) hBwk_vl hBwk_vj (by simp only [wk]; module) t ht₂ ht₁ y
  rw [hL, hR]
  have hs1 : t * (m₁ - m₂) / (m₁ * (m₂ - t) * c) = -(t * (m₂ - m₁) / (m₁ * (m₂ - t) * c)) := by
    field_simp [hm₁, sub_ne_zero.mpr ht₂.symm, hc]
    ring
  have hs2 : t * (m₁ - m₂) / (m₂ * (m₁ - t) * c) = -(t * (m₂ - m₁) / (m₂ * (m₁ - t) * c)) := by
    field_simp [hm₂, sub_ne_zero.mpr ht₁.symm, hc]
    ring
  rw [hs1, hs2]
  module

/-- **Uniqueness in Bianchi four-point flat-holonomy**: When `(2 : K) ≠ 0`, any null line `Lₖ'`
non-orthogonal to `Lⱼ` and `Lₗ` satisfying the four-point boost equality at some
`t ∉ {0, m₁, m₂}` coincides with `Γ_{Lᵢ}^{Lⱼ}(1 - m₂ / m₁)(Lₗ)`. -/
theorem bianchiFourPoint_unique (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (h2 : (2 : K) ≠ 0)
    {Lᵢ Lⱼ Lₗ Lₖ' : Projectivization K V}
    (hLᵢ : B.IsNullLine Lᵢ) (hLⱼ : B.IsNullLine Lⱼ) (hLₗ : B.IsNullLine Lₗ)
    (hLₖ' : B.IsNullLine Lₖ')
    (hij : B.NotOrthoLines Lᵢ Lⱼ) (hil : B.NotOrthoLines Lᵢ Lₗ) (hjl : B.NotOrthoLines Lⱼ Lₗ)
    (hjk' : B.NotOrthoLines Lⱼ Lₖ') (hlk' : B.NotOrthoLines Lₗ Lₖ')
    {m₁ m₂ t : K} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hm₁₂ : m₁ ≠ m₂)
    (ht0 : t ≠ 0) (ht₁ : t ≠ m₁) (ht₂ : t ≠ m₂)
    (hflat : B.lorentzBoost Lⱼ Lₖ' (1 - t / m₂) ∘ₗ B.lorentzBoost Lᵢ Lⱼ (1 - t / m₁) =
      B.lorentzBoost Lₗ Lₖ' (1 - t / m₁) ∘ₗ B.lorentzBoost Lᵢ Lₗ (1 - t / m₂)) :
    ∃ hT₁₂ : B.lorentzBoost Lᵢ Lⱼ (1 - m₂ / m₁) Lₗ.rep ≠ 0,
      Lₖ' = mapLine (B.lorentzBoost Lᵢ Lⱼ (1 - m₂ / m₁)) Lₗ hT₁₂ := by
  set T₁₂ := B.lorentzBoost Lᵢ Lⱼ (1 - m₂ / m₁)
  have hT₁₂ : T₁₂ Lₗ.rep ≠ 0 := by
    intro h0
    have hlam12 : 1 - m₂ / m₁ ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hm₁₂ ((div_eq_one_iff_eq hm₁).mp h.symm).symm)
    have hiso := B.lorentzBoost_isometry hB hLᵢ hLⱼ hij hlam12 Lₗ.rep Lᵢ.rep
    rw [h0, map_zero] at hiso
    have hil_rep : B Lᵢ.rep Lₗ.rep ≠ 0 :=
      (notOrthoLines_iff_of_mem (rep_mem_submodule Lᵢ) Lᵢ.rep_ne_zero
        (rep_mem_submodule Lₗ) Lₗ.rep_ne_zero).mp hil
    exact hil_rep (hB.eq Lᵢ.rep Lₗ.rep ▸ hiso.symm)
  refine ⟨hT₁₂, ?_⟩
  set vᵢ := Lᵢ.rep
  have hvᵢ_mem : vᵢ ∈ Lᵢ.submodule := rep_mem_submodule Lᵢ
  have hrepⱼ_mem : Lⱼ.rep ∈ Lⱼ.submodule := rep_mem_submodule Lⱼ
  have hrepₗ_mem : Lₗ.rep ∈ Lₗ.submodule := rep_mem_submodule Lₗ
  have hBij_rep : B vᵢ Lⱼ.rep ≠ 0 :=
    (notOrthoLines_iff_of_mem hvᵢ_mem Lᵢ.rep_ne_zero hrepⱼ_mem Lⱼ.rep_ne_zero).mp hij
  have hBil_rep : B vᵢ Lₗ.rep ≠ 0 :=
    (notOrthoLines_iff_of_mem hvᵢ_mem Lᵢ.rep_ne_zero hrepₗ_mem Lₗ.rep_ne_zero).mp hil
  set vⱼ : V := (B vᵢ Lⱼ.rep)⁻¹ • Lⱼ.rep
  set vₗ : V := (B vᵢ Lₗ.rep)⁻¹ • Lₗ.rep
  have hvⱼ_mem : vⱼ ∈ Lⱼ.submodule := Submodule.smul_mem _ _ hrepⱼ_mem
  have hvₗ_mem : vₗ ∈ Lₗ.submodule := Submodule.smul_mem _ _ hrepₗ_mem
  have hvⱼ0 : vⱼ ≠ 0 := smul_ne_zero (inv_ne_zero hBij_rep) Lⱼ.rep_ne_zero
  have hvₗ0 : vₗ ≠ 0 := smul_ne_zero (inv_ne_zero hBil_rep) Lₗ.rep_ne_zero
  have hBij : B vᵢ vⱼ = 1 := by
    simp only [vⱼ, map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hBij_rep
  have hBil : B vᵢ vₗ = 1 := by
    simp only [vₗ, map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hBil_rep
  have hBji : B vⱼ vᵢ = 1 := hB.eq vⱼ vᵢ ▸ hBij
  have hBli : B vₗ vᵢ = 1 := hB.eq vₗ vᵢ ▸ hBil
  have hBii : B vᵢ vᵢ = 0 := hLᵢ vᵢ hvᵢ_mem
  have hBjj : B vⱼ vⱼ = 0 := hLⱼ vⱼ hvⱼ_mem
  have hBll : B vₗ vₗ = 0 := hLₗ vₗ hvₗ_mem
  set c : K := B vⱼ vₗ
  have hc : c ≠ 0 := (notOrthoLines_iff_of_mem hvⱼ_mem hvⱼ0 hvₗ_mem hvₗ0).mp hjl
  have hBlj : B vₗ vⱼ = c := hB.eq vₗ vⱼ
  set wk : V := (m₁ * m₂ * c) • vᵢ + (m₂ * (m₂ - m₁)) • vⱼ + (m₁ * (m₁ - m₂)) • vₗ
  have hm₁₂' : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr hm₁₂
  have hp₁t : m₁ - t ≠ 0 := sub_ne_zero.mpr ht₁.symm
  have hp₂t : m₂ - t ≠ 0 := sub_ne_zero.mpr ht₂.symm
  have hlam₁ : 1 - t / m₁ ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ ht₁ ((div_eq_one_iff_eq hm₁).mp h.symm))
  have hlam₂ : 1 - t / m₂ ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ ht₂ ((div_eq_one_iff_eq hm₂).mp h.symm))
  set vk' : V := Lₖ'.rep
  have hvk'_mem : vk' ∈ Lₖ'.submodule := rep_mem_submodule Lₖ'
  have hvk'_ne : vk' ≠ 0 := Lₖ'.rep_ne_zero
  have hBvk'_vk' : B vk' vk' = 0 := hLₖ' vk' hvk'_mem
  have hBvk'_vj : B vk' vⱼ ≠ 0 :=
    hB.eq vk' vⱼ ▸ (notOrthoLines_iff_of_mem hvⱼ_mem hvⱼ0 hvk'_mem hvk'_ne).mp hjk'
  have hBvk'_vl : B vk' vₗ ≠ 0 :=
    hB.eq vk' vₗ ▸ (notOrthoLines_iff_of_mem hvₗ_mem hvₗ0 hvk'_mem hvk'_ne).mp hlk'
  have hinv_eq :
      B.lorentzBoost Lᵢ Lⱼ (1 - t / m₁)⁻¹ (B.lorentzBoost Lⱼ Lₖ' (1 - t / m₂)⁻¹ vk') =
        B.lorentzBoost Lᵢ Lₗ (1 - t / m₂)⁻¹ (B.lorentzBoost Lₗ Lₖ' (1 - t / m₁)⁻¹ vk') := by
    have hcomp_inv :
        ∀ x : V,
          B.lorentzBoost Lᵢ Lⱼ (1 - t / m₁)⁻¹
            (B.lorentzBoost Lⱼ Lₖ' (1 - t / m₂)⁻¹
              (B.lorentzBoost Lⱼ Lₖ' (1 - t / m₂) (B.lorentzBoost Lᵢ Lⱼ (1 - t / m₁) x))) = x := by
      intro x
      calc
        B.lorentzBoost Lᵢ Lⱼ (1 - t / m₁)⁻¹
            (B.lorentzBoost Lⱼ Lₖ' (1 - t / m₂)⁻¹
              (B.lorentzBoost Lⱼ Lₖ' (1 - t / m₂) (B.lorentzBoost Lᵢ Lⱼ (1 - t / m₁) x)))
          = B.lorentzBoost Lᵢ Lⱼ (1 - t / m₁)⁻¹
              ((B.lorentzBoost Lⱼ Lₖ' (1 - t / m₂)⁻¹ ∘ₗ B.lorentzBoost Lⱼ Lₖ' (1 - t / m₂))
                (B.lorentzBoost Lᵢ Lⱼ (1 - t / m₁) x)) := rfl
        _ = (B.lorentzBoost Lᵢ Lⱼ (1 - t / m₁)⁻¹ ∘ₗ B.lorentzBoost Lᵢ Lⱼ (1 - t / m₁)) x := by
            rw [B.lorentzBoost_comp hB hLⱼ hLₖ' hjk' (inv_ne_zero hlam₂) hlam₂,
              inv_mul_cancel₀ hlam₂, lorentzBoost_one, LinearMap.id_apply]
            rfl
        _ = x := by
            rw [B.lorentzBoost_comp hB hLᵢ hLⱼ hij (inv_ne_zero hlam₁) hlam₁,
              inv_mul_cancel₀ hlam₁, lorentzBoost_one, LinearMap.id_apply]
    have h1 := hcomp_inv
      (B.lorentzBoost Lᵢ Lₗ (1 - t / m₂)⁻¹ (B.lorentzBoost Lₗ Lₖ' (1 - t / m₁)⁻¹ vk'))
    have hinner :
        B.lorentzBoost Lⱼ Lₖ' (1 - t / m₂) (B.lorentzBoost Lᵢ Lⱼ (1 - t / m₁)
          (B.lorentzBoost Lᵢ Lₗ (1 - t / m₂)⁻¹
            (B.lorentzBoost Lₗ Lₖ' (1 - t / m₁)⁻¹ vk'))) = vk' := by
      calc
        B.lorentzBoost Lⱼ Lₖ' (1 - t / m₂) (B.lorentzBoost Lᵢ Lⱼ (1 - t / m₁)
            (B.lorentzBoost Lᵢ Lₗ (1 - t / m₂)⁻¹ (B.lorentzBoost Lₗ Lₖ' (1 - t / m₁)⁻¹ vk')))
          = (B.lorentzBoost Lⱼ Lₖ' (1 - t / m₂) ∘ₗ B.lorentzBoost Lᵢ Lⱼ (1 - t / m₁))
              (B.lorentzBoost Lᵢ Lₗ (1 - t / m₂)⁻¹
                (B.lorentzBoost Lₗ Lₖ' (1 - t / m₁)⁻¹ vk')) := rfl
        _ = (B.lorentzBoost Lₗ Lₖ' (1 - t / m₁) ∘ₗ B.lorentzBoost Lᵢ Lₗ (1 - t / m₂))
              (B.lorentzBoost Lᵢ Lₗ (1 - t / m₂)⁻¹ (B.lorentzBoost Lₗ Lₖ' (1 - t / m₁)⁻¹ vk')) := by
            rw [hflat]
        _ = B.lorentzBoost Lₗ Lₖ' (1 - t / m₁)
              ((B.lorentzBoost Lᵢ Lₗ (1 - t / m₂) ∘ₗ B.lorentzBoost Lᵢ Lₗ (1 - t / m₂)⁻¹)
                (B.lorentzBoost Lₗ Lₖ' (1 - t / m₁)⁻¹ vk')) := rfl
        _ = (B.lorentzBoost Lₗ Lₖ' (1 - t / m₁) ∘ₗ B.lorentzBoost Lₗ Lₖ' (1 - t / m₁)⁻¹) vk' := by
            rw [B.lorentzBoost_comp hB hLᵢ hLₗ hil hlam₂ (inv_ne_zero hlam₂),
              mul_inv_cancel₀ hlam₂, lorentzBoost_one, LinearMap.id_apply]
            rfl
        _ = vk' := by
            rw [B.lorentzBoost_comp hB hLₗ hLₖ' hlk' hlam₁ (inv_ne_zero hlam₁),
              mul_inv_cancel₀ hlam₁, lorentzBoost_one, LinearMap.id_apply]
    rw [hinner] at h1
    exact h1
  rw [B.lorentzBoost_apply_right hB hLₖ' hjk' hvk'_mem (1 - t / m₂)⁻¹,
    B.lorentzBoost_apply_right hB hLₖ' hlk' hvk'_mem (1 - t / m₁)⁻¹,
    map_smul, map_smul,
    B.lorentzBoost_apply_of_reps hvᵢ_mem Lᵢ.rep_ne_zero hvⱼ_mem hvⱼ0 (1 - t / m₁)⁻¹ vk',
    B.lorentzBoost_apply_of_reps hvᵢ_mem Lᵢ.rep_ne_zero hvₗ_mem hvₗ0 (1 - t / m₂)⁻¹ vk',
    hBij, hBil] at hinv_eq
  simp only [div_one, inv_inv] at hinv_eq
  have hvk'_decomp :
      (m₁ - m₂) • vk' =
        ((m₂ * (m₁ - t) / m₁) * B vk' vⱼ - (m₁ * (m₂ - t) / m₂) * B vk' vₗ) • vᵢ -
          (m₂ * B vk' vᵢ) • vⱼ + (m₁ * B vk' vᵢ) • vₗ := by
    have hsmul := congrArg (fun z : V ↦ ((m₁ - t) * (m₂ - t) / t) • z) hinv_eq
    simp only [smul_add, smul_smul] at hsmul
    have ha3 : (m₁ - t) * (m₂ - t) / t * ((1 - t / m₂)⁻¹ * (((1 - t / m₁)⁻¹ - 1) * B vk' vᵢ)) =
        m₂ * B vk' vᵢ := by
      field_simp [hm₁, hm₂, ht0, hlam₁, hlam₂]
      ring
    have hb3 : (m₁ - t) * (m₂ - t) / t * ((1 - t / m₁)⁻¹ * (((1 - t / m₂)⁻¹ - 1) * B vk' vᵢ)) =
        m₁ * B vk' vᵢ := by
      field_simp [hm₁, hm₂, ht0, hlam₁, hlam₂]
      ring
    have ha1_sub :
        (m₁ - t) * (m₂ - t) / t * (1 - t / m₂)⁻¹ -
          (m₁ - t) * (m₂ - t) / t * (1 - t / m₁)⁻¹ = m₁ - m₂ := by
      field_simp [hm₁, hm₂, ht0, hlam₁, hlam₂]
      ring
    have hcoeff_vi2 :
        (m₁ - t) * (m₂ - t) / t * ((1 - t / m₂)⁻¹ * ((1 - t / m₁ - 1) * B vk' vⱼ)) -
          (m₁ - t) * (m₂ - t) / t * ((1 - t / m₁)⁻¹ * ((1 - t / m₂ - 1) * B vk' vₗ)) =
        -((m₂ * (m₁ - t) / m₁) * B vk' vⱼ - (m₁ * (m₂ - t) / m₂) * B vk' vₗ) := by
      field_simp [hm₁, hm₂, ht0, hlam₁, hlam₂]
      ring
    have hdiff :
        ((m₁ - t) * (m₂ - t) / t * (1 - t / m₂)⁻¹ -
          (m₁ - t) * (m₂ - t) / t * (1 - t / m₁)⁻¹) • vk' +
        ((m₁ - t) * (m₂ - t) / t * ((1 - t / m₂)⁻¹ * ((1 - t / m₁ - 1) * B vk' vⱼ)) -
          (m₁ - t) * (m₂ - t) / t * ((1 - t / m₁)⁻¹ * ((1 - t / m₂ - 1) * B vk' vₗ))) • vᵢ +
        ((m₁ - t) * (m₂ - t) / t *
          ((1 - t / m₂)⁻¹ * (((1 - t / m₁)⁻¹ - 1) * B vk' vᵢ))) • vⱼ -
        ((m₁ - t) * (m₂ - t) / t *
          ((1 - t / m₁)⁻¹ * (((1 - t / m₂)⁻¹ - 1) * B vk' vᵢ))) • vₗ = 0 := by
      calc
        _ = ((m₁ - t) * (m₂ - t) / t * (1 - t / m₂)⁻¹) • vk' +
              ((m₁ - t) * (m₂ - t) / t * ((1 - t / m₂)⁻¹ * ((1 - t / m₁ - 1) * B vk' vⱼ))) •
                vᵢ +
              ((m₁ - t) * (m₂ - t) / t *
                ((1 - t / m₂)⁻¹ * (((1 - t / m₁)⁻¹ - 1) * B vk' vᵢ))) • vⱼ -
            (((m₁ - t) * (m₂ - t) / t * (1 - t / m₁)⁻¹) • vk' +
              ((m₁ - t) * (m₂ - t) / t * ((1 - t / m₁)⁻¹ * ((1 - t / m₂ - 1) * B vk' vₗ))) •
                vᵢ +
              ((m₁ - t) * (m₂ - t) / t *
                ((1 - t / m₁)⁻¹ * (((1 - t / m₂)⁻¹ - 1) * B vk' vᵢ))) • vₗ) := by
          module
        _ = 0 := by
          rw [hsmul, sub_self]
    rw [ha1_sub, hcoeff_vi2, ha3, hb3] at hdiff
    calc
      (m₁ - m₂) • vk'
        = ((m₁ - m₂) • vk' +
            (-((m₂ * (m₁ - t) / m₁) * B vk' vⱼ - (m₁ * (m₂ - t) / m₂) * B vk' vₗ)) • vᵢ +
            (m₂ * B vk' vᵢ) • vⱼ - (m₁ * B vk' vᵢ) • vₗ) +
          (((m₂ * (m₁ - t) / m₁) * B vk' vⱼ - (m₁ * (m₂ - t) / m₂) * B vk' vₗ) • vᵢ -
            (m₂ * B vk' vᵢ) • vⱼ + (m₁ * B vk' vᵢ) • vₗ) := by
        module
      _ = 0 + (((m₂ * (m₁ - t) / m₁) * B vk' vⱼ - (m₁ * (m₂ - t) / m₂) * B vk' vₗ) • vᵢ -
            (m₂ * B vk' vᵢ) • vⱼ + (m₁ * B vk' vᵢ) • vₗ) := by
        rw [hdiff]
      _ = ((m₂ * (m₁ - t) / m₁) * B vk' vⱼ - (m₁ * (m₂ - t) / m₂) * B vk' vₗ) • vᵢ -
            (m₂ * B vk' vᵢ) • vⱼ + (m₁ * B vk' vᵢ) • vₗ := by
        module
  have hBvk'_vi : B vk' vᵢ ≠ 0 := by
    intro h0
    have hvk'_span_i : (m₁ - m₂) • vk' =
        ((m₂ * (m₁ - t) / m₁) * B vk' vⱼ - (m₁ * (m₂ - t) / m₂) * B vk' vₗ) • vᵢ := by
      rw [hvk'_decomp, h0]
      simp
    have hLk'_eq_Li : Lₖ' = Lᵢ := by
      have hmk : Projectivization.mk K vk' hvk'_ne = Projectivization.mk K vᵢ Lᵢ.rep_ne_zero := by
        rw [Projectivization.mk_eq_mk_iff']
        refine ⟨(m₁ - m₂)⁻¹ *
          ((m₂ * (m₁ - t) / m₁) * B vk' vⱼ - (m₁ * (m₂ - t) / m₂) * B vk' vₗ), ?_⟩
        rw [mul_smul, ← hvk'_span_i, inv_smul_smul₀ hm₁₂']
      simpa [vk', vᵢ] using hmk
    have hflat' := hflat
    rw [hLk'_eq_Li] at hflat'
    have hflat_vj := LinearMap.congr_fun hflat' vⱼ
    simp only [LinearMap.comp_apply] at hflat_vj
    have hLHS : B.lorentzBoost Lⱼ Lᵢ (1 - t / m₂) (B.lorentzBoost Lᵢ Lⱼ (1 - t / m₁) vⱼ) =
        ((1 - t / m₁) * (1 - t / m₂)⁻¹) • vⱼ := by
      rw [B.lorentzBoost_apply_right hB hLⱼ hij hvⱼ_mem (1 - t / m₁), map_smul,
        B.lorentzBoost_apply_left hLⱼ (hij.symm hB) hvⱼ_mem (1 - t / m₂), smul_smul, mul_comm]
    have hRHS : B.lorentzBoost Lₗ Lᵢ (1 - t / m₁) (B.lorentzBoost Lᵢ Lₗ (1 - t / m₂) vⱼ) =
        vⱼ + (t * (m₁ - m₂) / (m₁ * (m₂ - t)) * c) • vᵢ +
          (t * (m₂ - m₁) / (m₂ * (m₁ - t))) • vₗ := by
      have hstep1 : B.lorentzBoost Lᵢ Lₗ (1 - t / m₂) vⱼ =
          vⱼ + (((1 - t / m₂)⁻¹ - 1) * c) • vᵢ + ((1 - t / m₂) - 1) • vₗ := by
        rw [B.lorentzBoost_apply_of_reps hvᵢ_mem Lᵢ.rep_ne_zero hvₗ_mem hvₗ0 (1 - t / m₂) vⱼ,
          hBil, hBji, div_one, div_one, mul_one]
      rw [hstep1, map_add, map_add,
        LinearMap.map_smul (B.lorentzBoost Lₗ Lᵢ (1 - t / m₁)) _ vᵢ,
        LinearMap.map_smul (B.lorentzBoost Lₗ Lᵢ (1 - t / m₁)) _ vₗ,
        B.lorentzBoost_apply_right hB hLᵢ (hil.symm hB) hvᵢ_mem (1 - t / m₁),
        B.lorentzBoost_apply_left hLₗ (hil.symm hB) hvₗ_mem (1 - t / m₁),
        B.lorentzBoost_apply_of_reps hvₗ_mem hvₗ0 hvᵢ_mem Lᵢ.rep_ne_zero (1 - t / m₁) vⱼ,
        hBli, hBji, div_one, div_one]
      have ha1 : ((1 - t / m₁)⁻¹ - 1) * 1 = t / (m₁ - t) := by
        field_simp [hm₁, hp₁t]; ring
      have ha2 : ((1 - t / m₁) - 1) * c = -(t / m₁ * c) := by
        field_simp [hm₁]; ring
      have ha3 : ((1 - t / m₂)⁻¹ - 1) * c = t / (m₂ - t) * c := by
        field_simp [hm₂, hp₂t]; ring
      have ha4 : (1 - t / m₂) - 1 = -(t / m₂) := by
        field_simp [hm₂]; ring
      rw [ha1, ha2, ha3, ha4]
      simp only [smul_smul]
      have hc_vi : t / (m₂ - t) * c * (1 - t / m₁) - t / m₁ * c =
          t * (m₁ - m₂) / (m₁ * (m₂ - t)) * c := by
        field_simp [hm₁, hm₂, hp₂t]; ring
      have hc_vl : t / (m₁ - t) - t / m₂ * (1 - t / m₁)⁻¹ =
          t * (m₂ - m₁) / (m₂ * (m₁ - t)) := by
        field_simp [hm₁, hm₂, hp₁t]
      calc
        _ = vⱼ + (t / (m₂ - t) * c * (1 - t / m₁) - t / m₁ * c) • vᵢ +
              (t / (m₁ - t) - t / m₂ * (1 - t / m₁)⁻¹) • vₗ := by
            module
        _ = vⱼ + (t * (m₁ - m₂) / (m₁ * (m₂ - t)) * c) • vᵢ +
              (t * (m₂ - m₁) / (m₂ * (m₁ - t))) • vₗ := by
            rw [hc_vi, hc_vl]
    rw [hLHS, hRHS] at hflat_vj
    have hpair_j := congrArg (fun z : V ↦ B z vⱼ) hflat_vj
    simp only [B.add_left, B.smul_left, hBjj, hBij, hBlj, mul_zero, zero_add] at hpair_j
    have hlin : t * (m₁ - m₂) / (m₁ * (m₂ - t)) * c +
        t * (m₂ - m₁) / (m₂ * (m₁ - t)) * c = 0 := by
      linear_combination -hpair_j
    have hquad_t : t ^ 2 * (m₁ - m₂) ^ 2 * c = 0 := by
      have hmul := congrArg (fun x : K ↦ x * (m₁ * (m₂ - t) * (m₂ * (m₁ - t)))) hlin
      simp only [zero_mul] at hmul
      have hident :
          (t * (m₁ - m₂) / (m₁ * (m₂ - t)) * c + t * (m₂ - m₁) / (m₂ * (m₁ - t)) * c) *
            (m₁ * (m₂ - t) * (m₂ * (m₁ - t))) = t ^ 2 * (m₁ - m₂) ^ 2 * c := by
        field_simp [hm₁, hm₂, hp₁t, hp₂t]
        ring
      rwa [hident] at hmul
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 2 hm₁₂')) hc hquad_t
  set s : K := (m₁ - m₂) ^ 2 / B vk' vᵢ
  have hs : s ≠ 0 := div_ne_zero (pow_ne_zero 2 hm₁₂') hBvk'_vi
  set w' : V := s • vk'
  set α : K := (m₁ - m₂) / B vk' vᵢ *
    ((m₂ * (m₁ - t) / m₁) * B vk' vⱼ - (m₁ * (m₂ - t) / m₂) * B vk' vₗ)
  set u₀ : V := (m₂ * (m₂ - m₁)) • vⱼ + (m₁ * (m₁ - m₂)) • vₗ
  have hw'_eq : w' = α • vᵢ + u₀ := by
    have h1 : w' = ((m₁ - m₂) / B vk' vᵢ) • ((m₁ - m₂) • vk') := by
      simp only [w', s, smul_smul]
      congr 1
      field_simp [hBvk'_vi]
    rw [h1, hvk'_decomp]
    simp only [α, u₀, smul_add, smul_sub, smul_smul]
    have hcj : (m₁ - m₂) / B vk' vᵢ * (m₂ * B vk' vᵢ) = -(m₂ * (m₂ - m₁)) := by
      field_simp [hBvk'_vi]
      ring
    have hcl : (m₁ - m₂) / B vk' vᵢ * (m₁ * B vk' vᵢ) = m₁ * (m₁ - m₂) := by
      field_simp [hBvk'_vi]
    rw [hcj, hcl]
    module
  have hBvi_u₀ : B vᵢ u₀ = (m₁ - m₂) ^ 2 := by
    simp only [u₀, B.add_right, B.smul_right, hBij, hBil]
    ring
  have hBu₀_vi : B u₀ vᵢ = (m₁ - m₂) ^ 2 := hB.eq u₀ vᵢ ▸ hBvi_u₀
  have hBu₀_u₀ : B u₀ u₀ = -(2 * m₁ * m₂ * (m₁ - m₂) ^ 2 * c) := by
    simp only [u₀, B.add_left, B.smul_left, B.add_right, B.smul_right, hBjj, hBll, hBlj, c]
    ring
  have hBw'_w' : B w' w' = 0 := by
    simp only [w', B.smul_left, B.smul_right, hBvk'_vk', mul_zero]
  rw [hw'_eq] at hBw'_w'
  simp only [B.add_left, B.smul_left, B.add_right, B.smul_right,
    hBii, hBvi_u₀, hBu₀_vi, hBu₀_u₀] at hBw'_w'
  have hα_eq : α = m₁ * m₂ * c := by
    have hfac : 2 * (m₁ - m₂) ^ 2 * (α - m₁ * m₂ * c) = 0 := by
      linear_combination hBw'_w'
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exfalso
      exact mul_ne_zero h2 (pow_ne_zero 2 hm₁₂') h0
    · exact sub_eq_zero.mp h0
  have hw'_wk : w' = wk := by
    rw [hw'_eq, hα_eq]
    simp only [wk, u₀]
    module
  have hTvl_ne : T₁₂ vₗ ≠ 0 := by
    intro h0
    have hmem : vₗ ∈ K ∙ Lₗ.rep := by
      simpa [submodule_eq_span_rep] using hvₗ_mem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨a, ha⟩
    have h0' : a • T₁₂ Lₗ.rep = 0 := by
      simpa only [← ha, map_smul] using h0
    rcases smul_eq_zero.mp h0' with ha0 | hT0
    · exact hvₗ0 (by simp [← ha, ha0])
    · exact hT₁₂ hT0
  have hwk_eq_Tvl : (m₁ * (m₁ - m₂)) • T₁₂ vₗ = wk := by
    dsimp [T₁₂]
    rw [B.lorentzBoost_apply_of_reps hvᵢ_mem Lᵢ.rep_ne_zero hvⱼ_mem hvⱼ0 (1 - m₂ / m₁) vₗ,
      hBij, hBlj, hBli, div_one, div_one]
    simp only [wk, smul_add, smul_smul]
    have c1 : m₁ * (m₁ - m₂) * (((1 - m₂ / m₁)⁻¹ - 1) * c) = m₁ * m₂ * c := by
      field_simp [hm₁, hm₁₂']
      ring
    have c2 : m₁ * (m₁ - m₂) * (((1 - m₂ / m₁) - 1) * 1) = m₂ * (m₂ - m₁) := by
      field_simp [hm₁]
      ring
    rw [c1, c2]
    module
  rw [mapLine_eq_mk hvₗ_mem hTvl_ne]
  have hmk_vk' : Lₖ' = Projectivization.mk K vk' hvk'_ne := (Lₖ'.mk_rep).symm
  rw [hmk_vk', Projectivization.mk_eq_mk_iff']
  refine ⟨s⁻¹ * (m₁ * (m₁ - m₂)), ?_⟩
  rw [mul_smul, hwk_eq_Tvl, ← hw'_wk]
  simp only [w', inv_smul_smul₀ hs]

/-- **Isotropic-finite holonomy theorem**: Given distinct orthogonal null lines `LPos, LNeg` with
nonzero representatives `vPos ∈ LPos`, `vNeg ∈ LNeg` (`B vPos vNeg = 0`), a null line `LhatPos`
non-orthogonal to both `LPos` and `LNeg` with nonzero representative `vhatPos`, and `μ ≠ 0`, setting
`vhatNeg := (id + μ • Φ_B(ι vPos * ι vNeg)) vhatPos`, the line `LhatNeg := K ∙ vhatNeg` is a null
line distinct from and orthogonal to `LhatPos`, non-orthogonal to `LNeg` and `LPos`, and with
`tauHat := (μ ^ 2 * B vhatPos vPos * B vhatPos vNeg)⁻¹ • (ι vhatPos * ι vhatNeg)`, the
gauge-compatibility identity
`Γ_{LNeg}^{LhatNeg}(1 - t / μ) ∘ₗ U_{ι vPos * ι vNeg}(t) =`
`U_{tauHat}(t) ∘ₗ Γ_{LPos}^{LhatPos}(1 - t / μ)`
holds for all `t ≠ μ`. -/
theorem isotropicFinite_holonomy (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    {LPos LNeg LhatPos : Projectivization K V}
    (hLne : LPos ≠ LNeg)
    (hLPos : B.IsNullLine LPos) (hLNeg : B.IsNullLine LNeg) (hLhatPos : B.IsNullLine LhatPos)
    {vPos vNeg vhatPos : V}
    (hvPos : vPos ∈ LPos.submodule) (hvPos0 : vPos ≠ 0)
    (hvNeg : vNeg ∈ LNeg.submodule) (hvNeg0 : vNeg ≠ 0)
    (hvhatPos : vhatPos ∈ LhatPos.submodule) (hvhatPos0 : vhatPos ≠ 0)
    (hortho : B vPos vNeg = 0)
    (hnoPos : B.NotOrthoLines LPos LhatPos) (hnoNeg : B.NotOrthoLines LNeg LhatPos)
    {μ : K} (hμ : μ ≠ 0) :
    let τ : ExteriorAlgebra K V := ExteriorAlgebra.ι K vPos * ExteriorAlgebra.ι K vNeg
    let vhatNeg : V := B.unipotentGauge τ μ vhatPos
    have hvhatNeg0 : vhatNeg ≠ 0 := by
      intro h0
      have hiso := B.unipotentGauge_isometry hB
        (B.wedgeSkewEndo_sq_eq_zero_of_totallyIsotropic hB
          (hLPos vPos hvPos) (hLNeg vNeg hvNeg) hortho)
        μ vhatPos vPos
      dsimp only [vhatNeg] at h0
      rw [h0, map_zero] at hiso
      have ha : B vPos vhatPos ≠ 0 :=
        (notOrthoLines_iff_of_mem hvPos hvPos0 hvhatPos hvhatPos0).mp hnoPos
      exact ha (hB.eq vPos vhatPos ▸ hiso.symm)
    let LhatNeg := Projectivization.mk K vhatNeg hvhatNeg0
    let tauHat : ExteriorAlgebra K V :=
      (μ ^ 2 * B vhatPos vPos * B vhatPos vNeg)⁻¹ •
        (ExteriorAlgebra.ι K vhatPos * ExteriorAlgebra.ι K vhatNeg)
    B.IsNullLine LhatNeg ∧
    LhatPos ≠ LhatNeg ∧
    B vhatPos vhatNeg = 0 ∧
    B.NotOrthoLines LNeg LhatNeg ∧
    B.NotOrthoLines LPos LhatNeg ∧
    ∀ t : K, t ≠ μ →
      B.lorentzBoost LNeg LhatNeg (1 - t / μ) ∘ₗ B.unipotentGauge τ t =
        B.unipotentGauge tauHat t ∘ₗ B.lorentzBoost LPos LhatPos (1 - t / μ) := by
  intro τ vhatNeg hvhatNeg0 LhatNeg tauHat
  set a : K := B vhatPos vPos
  set b : K := B vhatPos vNeg
  have ha : a ≠ 0 := by
    intro h0
    exact (notOrthoLines_iff_of_mem hvPos hvPos0 hvhatPos hvhatPos0).mp hnoPos
      ((hB.eq vPos vhatPos).trans h0)
  have hb : b ≠ 0 := by
    intro h0
    exact (notOrthoLines_iff_of_mem hvNeg hvNeg0 hvhatPos hvhatPos0).mp hnoNeg
      ((hB.eq vNeg vhatPos).trans h0)
  have hvPos2 : B vPos vPos = 0 := hLPos vPos hvPos
  have hvNeg2 : B vNeg vNeg = 0 := hLNeg vNeg hvNeg
  have hvNegPos : B vNeg vPos = 0 := hB.eq vNeg vPos ▸ hortho
  have hvhatPos2 : B vhatPos vhatPos = 0 := hLhatPos vhatPos hvhatPos
  have hτ_sq : B.wedgeSkewEndo τ ∘ₗ B.wedgeSkewEndo τ = 0 :=
    B.wedgeSkewEndo_sq_eq_zero_of_totallyIsotropic hB hvPos2 hvNeg2 hortho
  have hvhatNeg_eq : vhatNeg = vhatPos + (μ * a) • vNeg - (μ * b) • vPos := by
    simp only [vhatNeg, unipotentGauge, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.smul_apply, τ, wedgeSkewEndo_ι_mul_ι, smul_sub, smul_smul, a, b]
    module
  have hBvhatNeg2 : B vhatNeg vhatNeg = 0 :=
    (B.unipotentGauge_isometry hB hτ_sq μ vhatPos vhatPos).trans hvhatPos2
  have hBvhatPos_vhatNeg : B vhatPos vhatNeg = 0 := by
    rw [hvhatNeg_eq]
    simp only [B.add_right, B.sub_right, B.smul_right, hvhatPos2, a, b]
    ring
  have hBvhatNeg_vNeg : B vhatNeg vNeg = b := by
    rw [hvhatNeg_eq]
    simp only [B.add_left, B.sub_left, B.smul_left, hvNeg2, hortho, b]
    ring
  have hBvNeg_vhatNeg : B vNeg vhatNeg = b := hB.eq vNeg vhatNeg ▸ hBvhatNeg_vNeg
  have hBvhatNeg_vPos : B vhatNeg vPos = a := by
    rw [hvhatNeg_eq]
    simp only [B.add_left, B.sub_left, B.smul_left, hvPos2, hvNegPos, a]
    ring
  have hBvPos_vhatNeg : B vPos vhatNeg = a := hB.eq vPos vhatNeg ▸ hBvhatNeg_vPos
  have hvhatNeg_mem : vhatNeg ∈ LhatNeg.submodule := by
    rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self vhatNeg
  have hne_lines : LhatPos ≠ LhatNeg := by
    intro heq
    have hmem : vhatNeg ∈ LhatPos.submodule := heq ▸ hvhatNeg_mem
    have hmkHat : Projectivization.mk K vhatPos hvhatPos0 = LhatPos := by
      rw [← LhatPos.mk_rep, Projectivization.mk_eq_mk_iff']
      exact Submodule.mem_span_singleton.mp (by simpa [submodule_eq_span_rep] using hvhatPos)
    have hsp : LhatPos.submodule = K ∙ vhatPos := by
      rw [← hmkHat, Projectivization.submodule_mk]
    rw [hsp, Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc_eq⟩
    have hc_pair : B vhatNeg vPos = c * a := by
      rw [← hc_eq, B.smul_left]
    rw [hBvhatNeg_vPos] at hc_pair
    have hc1 : c = 1 := mul_right_cancel₀ ha (hc_pair.symm.trans (one_mul a).symm)
    rw [hc1, one_smul] at hc_eq
    have hdiff : (μ * a) • vNeg - (μ * b) • vPos = 0 := by
      calc
        (μ * a) • vNeg - (μ * b) • vPos
          = (vhatPos + (μ * a) • vNeg - (μ * b) • vPos) - vhatPos := by module
        _ = vhatNeg - vhatPos := by rw [hvhatNeg_eq]
        _ = 0 := sub_eq_zero.mpr hc_eq.symm
    have hvNeg_span : vNeg = ((μ * b) * (μ * a)⁻¹) • vPos := by
      have h1 : (μ * a) • vNeg = (μ * b) • vPos := sub_eq_zero.mp hdiff
      calc
        vNeg = ((μ * a)⁻¹ * (μ * a)) • vNeg := by
          rw [inv_mul_cancel₀ (mul_ne_zero hμ ha), one_smul]
        _ = (μ * a)⁻¹ • ((μ * a) • vNeg) := by rw [mul_smul]
        _ = (μ * a)⁻¹ • ((μ * b) • vPos) := by rw [h1]
        _ = ((μ * b) * (μ * a)⁻¹) • vPos := by rw [smul_smul, mul_comm]
    apply hLne
    have hmkPos : Projectivization.mk K vPos hvPos0 = LPos := by
      rw [← LPos.mk_rep, Projectivization.mk_eq_mk_iff']
      exact Submodule.mem_span_singleton.mp (by simpa [submodule_eq_span_rep] using hvPos)
    have hmkNeg : Projectivization.mk K vNeg hvNeg0 = LNeg := by
      rw [← LNeg.mk_rep, Projectivization.mk_eq_mk_iff']
      exact Submodule.mem_span_singleton.mp (by simpa [submodule_eq_span_rep] using hvNeg)
    rw [← hmkNeg, ← hmkPos, Projectivization.mk_eq_mk_iff']
    refine ⟨(μ * a) * (μ * b)⁻¹, ?_⟩
    have h1 : (μ * a) • vNeg = (μ * b) • vPos := sub_eq_zero.mp hdiff
    calc
      ((μ * a) * (μ * b)⁻¹) • vNeg = (μ * b)⁻¹ • ((μ * a) • vNeg) := by
        rw [mul_comm, mul_smul]
      _ = (μ * b)⁻¹ • ((μ * b) • vPos) := by rw [h1]
      _ = vPos := inv_smul_smul₀ (mul_ne_zero hμ hb) vPos
  refine ⟨(isNullLine_iff_of_mem hvhatNeg_mem hvhatNeg0).mpr hBvhatNeg2, hne_lines,
    hBvhatPos_vhatNeg,
    (notOrthoLines_iff_of_mem hvNeg hvNeg0 hvhatNeg_mem hvhatNeg0).mpr (hBvNeg_vhatNeg.symm ▸ hb),
    (notOrthoLines_iff_of_mem hvPos hvPos0 hvhatNeg_mem hvhatNeg0).mpr
      (hBvPos_vhatNeg.symm ▸ ha), ?_⟩
  intro t htμ
  have hμt : μ - t ≠ 0 := sub_ne_zero.mpr htμ.symm
  ext z
  simp only [LinearMap.comp_apply]
  set ξPos : K := B z vPos
  set ξNeg : K := B z vNeg
  set ξhatPos : K := B z vhatPos
  set z₁ : V := B.unipotentGauge τ t z
  have hz₁ : z₁ = z + (t * ξPos) • vNeg - (t * ξNeg) • vPos := by
    simp only [z₁, unipotentGauge, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
      τ, wedgeSkewEndo_ι_mul_ι, ξPos, ξNeg, smul_sub, smul_smul]
    module
  have hBz₁_vNeg : B z₁ vNeg = ξNeg := by
    rw [hz₁]
    simp only [B.sub_left, B.add_left, B.smul_left, hvNeg2, hortho, ξNeg]
    ring
  have hBz₁_vhatNeg : B z₁ vhatNeg = ξhatPos + (μ - t) * (a * ξNeg - b * ξPos) := by
    rw [hz₁, hvhatNeg_eq]
    simp only [B.sub_left, B.add_left, B.smul_left, B.sub_right, B.add_right, B.smul_right,
      hvPos2, hvNeg2, hortho, hvNegPos, hB.eq vNeg vhatPos, hB.eq vPos vhatPos,
      ξPos, ξNeg, ξhatPos, a, b]
    ring
  have hLHS :
      B.lorentzBoost LNeg LhatNeg (1 - t / μ) z₁ =
        z + (t / ((μ - t) * b) * ξhatPos) • vNeg - (t / (μ * b) * ξNeg) • vhatPos := by
    rw [B.lorentzBoost_apply_of_reps hvNeg hvNeg0 hvhatNeg_mem hvhatNeg0 (1 - t / μ) z₁,
      hBvNeg_vhatNeg, hBz₁_vNeg, hBz₁_vhatNeg, hz₁, hvhatNeg_eq]
    have ha1 : (1 - t / μ)⁻¹ - 1 = t / (μ - t) := by
      field_simp [hμ, hμt]; ring
    have ha2 : (1 - t / μ) - 1 = -(t / μ) := by
      field_simp [hμ]; ring
    rw [ha1, ha2]
    simp only [smul_add, smul_sub, smul_smul]
    have cvNeg :
        t * ξPos + t / (μ - t) * ((ξhatPos + (μ - t) * (a * ξNeg - b * ξPos)) / b) -
          t / μ * (ξNeg / b) * (μ * a) =
        t / ((μ - t) * b) * ξhatPos := by
      field_simp [hμ, hμt, hb]
      ring
    have cvPos :
        -(t * ξNeg) - -(t / μ * (ξNeg / b) * (μ * b)) = 0 := by
      field_simp [hμ, hb]
      ring
    calc
      _ = z +
            (t * ξPos + t / (μ - t) * ((ξhatPos + (μ - t) * (a * ξNeg - b * ξPos)) / b) -
              t / μ * (ξNeg / b) * (μ * a)) • vNeg +
            (-(t * ξNeg) - -(t / μ * (ξNeg / b) * (μ * b))) • vPos -
            (t / μ * (ξNeg / b)) • vhatPos := by
          module
      _ = z + (t / ((μ - t) * b) * ξhatPos) • vNeg - (t / (μ * b) * ξNeg) • vhatPos := by
          rw [cvNeg, cvPos, zero_smul, add_zero]
          have c3 : t / μ * (ξNeg / b) = t / (μ * b) * ξNeg := by
            field_simp [hμ, hb]
          rw [c3]
  set z₀ : V := B.lorentzBoost LPos LhatPos (1 - t / μ) z
  have hz₀ : z₀ = z + (t / ((μ - t) * a) * ξhatPos) • vPos - (t / (μ * a) * ξPos) • vhatPos := by
    dsimp [z₀]
    rw [B.lorentzBoost_apply_of_reps hvPos hvPos0 hvhatPos hvhatPos0 (1 - t / μ) z,
      hB.eq vPos vhatPos]
    have ha1 : (1 - t / μ)⁻¹ - 1 = t / (μ - t) := by
      field_simp [hμ, hμt]; ring
    have ha2 : (1 - t / μ) - 1 = -(t / μ) := by
      field_simp [hμ]; ring
    rw [ha1, ha2]
    have c1 : t / (μ - t) * (ξhatPos / a) = t / ((μ - t) * a) * ξhatPos := by
      field_simp [hμt, ha]
    have c2 : -(t / μ) * (ξPos / a) = -(t / (μ * a) * ξPos) := by
      field_simp [hμ, ha]
    rw [c1, c2]
    module
  have hBz₀_vhatPos : B z₀ vhatPos = μ / (μ - t) * ξhatPos := by
    rw [hz₀, B.sub_left, B.add_left, B.smul_left, B.smul_left, hvhatPos2, hB.eq vPos vhatPos]
    field_simp [hμt, ha]
    ring
  have hBz₀_vhatNeg : B z₀ vhatNeg = μ / (μ - t) * ξhatPos + μ * (a * ξNeg - b * ξPos) := by
    rw [hz₀, hvhatNeg_eq]
    rw [B.sub_left, B.add_left, B.smul_left, B.smul_left,
      B.sub_right, B.add_right, B.smul_right, B.smul_right,
      B.sub_right, B.add_right, B.smul_right, B.smul_right,
      B.sub_right, B.add_right, B.smul_right, B.smul_right,
      hvPos2, hvhatPos2, hortho, hB.eq vPos vhatPos]
    field_simp [hμt, ha]
    dsimp only [a, b, ξPos, ξNeg, ξhatPos]
    ring
  have hRHS :
      B.unipotentGauge tauHat t z₀ =
        z + (t / ((μ - t) * b) * ξhatPos) • vNeg - (t / (μ * b) * ξNeg) • vhatPos := by
    have htauHat :
        B.unipotentGauge tauHat t z₀ =
          z₀ + (t * ((μ ^ 2 * a * b)⁻¹ * (μ / (μ - t) * ξhatPos))) • vhatNeg -
            (t * ((μ ^ 2 * a * b)⁻¹ * (μ / (μ - t) * ξhatPos + μ * (a * ξNeg - b * ξPos)))) •
              vhatPos := by
      simp only [unipotentGauge, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
        tauHat, map_smul, wedgeSkewEndo_ι_mul_ι, hBz₀_vhatPos, hBz₀_vhatNeg]
      module
    rw [htauHat, hz₀, hvhatNeg_eq]
    simp only [smul_add, smul_sub, smul_smul]
    have c_vPos :
        t / ((μ - t) * a) * ξhatPos +
          t * ((μ ^ 2 * a * b)⁻¹ * (μ / (μ - t) * ξhatPos)) * (-(μ * b)) = 0 := by
      field_simp [hμ, hμt, ha, hb]
      ring
    have c_vNeg :
        t * ((μ ^ 2 * a * b)⁻¹ * (μ / (μ - t) * ξhatPos)) * (μ * a) =
          t / ((μ - t) * b) * ξhatPos := by
      field_simp [hμ, hμt, ha, hb]
    have c_vhatPos :
        -(t / (μ * a) * ξPos) +
          t * ((μ ^ 2 * a * b)⁻¹ * (μ / (μ - t) * ξhatPos)) -
          t * ((μ ^ 2 * a * b)⁻¹ * (μ / (μ - t) * ξhatPos + μ * (a * ξNeg - b * ξPos))) =
        -(t / (μ * b) * ξNeg) := by
      field_simp [hμ, hμt, ha, hb]
      ring
    calc
      _ = (t / ((μ - t) * a) * ξhatPos +
            t * ((μ ^ 2 * a * b)⁻¹ * (μ / (μ - t) * ξhatPos)) * (-(μ * b))) • vPos +
          (t * ((μ ^ 2 * a * b)⁻¹ * (μ / (μ - t) * ξhatPos)) * (μ * a)) • vNeg +
          z +
          (-(t / (μ * a) * ξPos) +
            t * ((μ ^ 2 * a * b)⁻¹ * (μ / (μ - t) * ξhatPos)) -
            t * ((μ ^ 2 * a * b)⁻¹ * (μ / (μ - t) * ξhatPos + μ * (a * ξNeg - b * ξPos)))) •
            vhatPos := by
          module
      _ = z + (t / ((μ - t) * b) * ξhatPos) • vNeg - (t / (μ * b) * ξNeg) • vhatPos := by
          rw [c_vPos, c_vNeg, c_vhatPos, zero_smul, zero_add]
          module
  rw [hLHS, hRHS]

end Field

end LinearMap.BilinForm
