module

public import PaperLib.Geometry.Building.LatticeBuilding
public import TauCeti.LinearAlgebra.Matrix.SesquilinearForm

import Mathlib.Data.Rat.Defs
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hermitian Lattice Duality, Unitary Tree Vertex Types, and Factor-Swap Non-Conjugacy

Building on `PaperLib.Geometry.Building.LatticeBuilding` and
`TauCeti.LinearAlgebra.Matrix.SesquilinearForm`, this module develops Hermitian duality on
full-rank `𝒪`-lattices, Type 1 (self-dual / hyperspecial) versus Type 2 (strictly sandwiched
subdual) vertices of the Bruhat–Tits building of a unitary group `U(σ, H)` / `SU(σ, H)`, and
factor-swap non-conjugacy across a product of two places:

1. **Hermitian pairing and unitary groups** (`BruhatTits.hermitianPairing`,
   `BruhatTits.sigmaTransposeGL`, `BruhatTits.unitaryGroup`, `BruhatTits.specialUnitaryGroup`):
   defines `⟨u, v⟩_{σ, H} = (σ ∘ u) ⬝ᵥ (H *ᵥ v)`, `U(σ, H) ≤ GL (Fin n) K`, and
   `SU(σ, H) ≤ GL (Fin n) K`, proving pairing invariance under `unitaryGroup σ H`.
2. **Hermitian dual lattices and vertex involution** (`BruhatTits.dualSubmodule`,
   `BruhatTits.dualLattice`, `BruhatTits.vertexDual`): proves the closed-form matrix formula
   `(g • stdLattice)♯ = (H⁻¹ * ((g.map σ)ᵀ)⁻¹) • stdLattice` without Noetherian or PID hypotheses,
   involutive duality `(L♯)♯ = L` when `σ² = id` and `(H.map σ)ᵀ = H`, `U(σ, H)`-equivariance,
   homothety covariance `(c • L)♯ = σ(c)⁻¹ • L♯`, and `π`-adjacency preservation by `vertexDual`.
3. **Type 1 and Type 2 vertices and unconditional disjointness** (`BruhatTits.IsSelfDualVertex`,
   `BruhatTits.IsStrictSubdualVertex`, `BruhatTits.not_isSelfDualVertex_and_isStrictSubdualVertex`):
   proves `U(σ, H)`-invariance of both vertex types, disjointness over any integral domain `𝒪` with
   fraction field `K` at any irreducible element `π : 𝒪`, and sharp determinant criteria for
   `stdLattice 𝒪 K n` (`H ∈ GL_n(𝒪)` yields Type 1, whereas `π • H = M` with `det M = u * π` for
   `n ≥ 2` yields Type 2).
4. **Product factor-swap automorphism and local parahoric non-conjugacy**
   (`BruhatTits.factorSwapEquiv`, `BruhatTits.exists_conj_prod_map_factorSwapEquiv_iff`,
   `BruhatTits.not_exists_conj_prod_stabilizer_specialUnitaryGroup_factorSwap`): characterizes when
   `P₁ × P₂` is conjugate in `G₁ × G₂` to its factor-swapped subgroup and specializes to Type 1
   versus Type 2 vertex stabilizers in `specialUnitaryGroup`.
5. **Concrete `[Nontrivial]` witnesses** over `(ℤ, ℚ)` at `n = 3, π = 3` separating `H₁ = 1`
   (Type 1) from `H₂ = diag(1, 1/3, 1/3)` (Type 2) and separating factor-swap conjugacy on
   `SO(3, ℚ) × SO(3, ℚ)`.

## Main declarations

* `BruhatTits.hermitianPairing`, `BruhatTits.sigmaTransposeGL`, `BruhatTits.unitaryGroup`,
  `BruhatTits.specialUnitaryGroup`: `σ`-sesquilinear pairing and unitary / special unitary
  subgroups of `GL (Fin n) K`.
* `BruhatTits.dualSubmodule`, `BruhatTits.dualLattice`, `BruhatTits.dualLattice_smul_stdLattice`,
  `BruhatTits.dualLattice_dualLattice`, `BruhatTits.dualLattice_smul_of_mem_unitaryGroup`,
  `BruhatTits.dualLattice_scalar_smul`, `BruhatTits.vertexDual`: Hermitian dual lattices, closed
  matrix formula, involution, unitary equivariance, and descended vertex involution.
* `BruhatTits.IsSelfDualVertex`, `BruhatTits.IsStrictSubdualVertex`,
  `BruhatTits.not_isSelfDualVertex_and_isStrictSubdualVertex`,
  `BruhatTits.isSelfDualVertex_stdLattice_of_exists_gl`,
  `BruhatTits.isStrictSubdualVertex_stdLattice_of_scaled_det_eq_unit_mul`: Type 1 and Type 2
  vertices, disjointness, and integral determinant criteria.
* `BruhatTits.factorSwapEquiv`, `BruhatTits.exists_conj_prod_map_factorSwapEquiv_iff`,
  `BruhatTits.not_exists_conj_prod_map_factorSwapEquiv`,
  `BruhatTits.not_exists_conj_prod_stabilizer_specialUnitaryGroup_factorSwap`: product factor-swap
  automorphism and non-conjugacy of swapped parahoric stabilizers.
* `BruhatTits.isSelfDualVertex_stdLattice_intRat_three_one`,
  `BruhatTits.isStrictSubdualVertex_stdLattice_intRat_three_diag`,
  `BruhatTits.instNontrivialSpecialUnitaryGroupIntRatThreeOne`,
  `BruhatTits.exists_conj_and_not_conj_factorSwapEquiv_specialUnitaryGroup`: `[Nontrivial]`
  witnesses over `(ℤ, ℚ)` at `n = 3, π = 3`.

## References

* Matthew Stover, *Algebraic fundamental groups of fake projective planes*, arXiv:2205.13991
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix
open scoped Pointwise

namespace BruhatTits

/-! ### 1. Hermitian pairing, unitary group, and special unitary group -/

section UnitaryGroup

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The **`σ`-sesquilinear pairing** `(σ ∘ u) ⬝ᵥ (H *ᵥ v) = ∑ i, ∑ j, σ (u i) * H i j * v j`
attached to a ring endomorphism `σ : K →+* K` and Gram matrix `H : Matrix (Fin n) (Fin n) K`. -/
def hermitianPairing (σ : K →+* K) (H : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) : K :=
  (σ ∘ u) ⬝ᵥ (H *ᵥ v)

theorem hermitianPairing_def (σ : K →+* K) (H : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) :
    hermitianPairing σ H u v = (σ ∘ u) ⬝ᵥ (H *ᵥ v) := rfl

/-- Explicit double-sum expansion of `hermitianPairing σ H u v`. -/
theorem hermitianPairing_eq_sum (σ : K →+* K) (H : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) :
    hermitianPairing σ H u v = ∑ i : Fin n, ∑ j : Fin n, σ (u i) * H i j * v j := by
  simp [hermitianPairing_def, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

@[simp]
theorem hermitianPairing_zero_left (σ : K →+* K) (H : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    hermitianPairing σ H 0 v = 0 := by
  have h0 : (σ ∘ (0 : Fin n → K)) = 0 := funext fun _ ↦ map_zero σ
  rw [hermitianPairing_def, h0, zero_dotProduct]

@[simp]
theorem hermitianPairing_zero_right (σ : K →+* K) (H : Matrix (Fin n) (Fin n) K) (u : Fin n → K) :
    hermitianPairing σ H u 0 = 0 := by
  rw [hermitianPairing_def, Matrix.mulVec_zero, dotProduct_zero]

@[simp]
theorem hermitianPairing_add_left (σ : K →+* K) (H : Matrix (Fin n) (Fin n) K)
    (u₁ u₂ v : Fin n → K) :
    hermitianPairing σ H (u₁ + u₂) v =
      hermitianPairing σ H u₁ v + hermitianPairing σ H u₂ v :=
  Matrix.comp_add_dotProduct_mulVec u₁ u₂ v

@[simp]
theorem hermitianPairing_add_right (σ : K →+* K) (H : Matrix (Fin n) (Fin n) K)
    (u v₁ v₂ : Fin n → K) :
    hermitianPairing σ H u (v₁ + v₂) =
      hermitianPairing σ H u v₁ + hermitianPairing σ H u v₂ := by
  rw [hermitianPairing_def, Matrix.mulVec_add, dotProduct_add]
  rfl

@[simp]
theorem hermitianPairing_smul_left (σ : K →+* K) (H : Matrix (Fin n) (Fin n) K) (c : K)
    (u v : Fin n → K) :
    hermitianPairing σ H (c • u) v = σ c * hermitianPairing σ H u v := by
  have hc : (σ ∘ (c • u)) = σ c • (σ ∘ u) := funext fun i ↦ map_mul σ c (u i)
  rw [hermitianPairing_def, hc, smul_dotProduct, smul_eq_mul]
  rfl

@[simp]
theorem hermitianPairing_smul_right (σ : K →+* K) (H : Matrix (Fin n) (Fin n) K) (c : K)
    (u v : Fin n → K) :
    hermitianPairing σ H u (c • v) = c * hermitianPairing σ H u v := by
  rw [hermitianPairing_def, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  rfl

/-- Hermitian symmetry `σ ⟨u, v⟩ = ⟨v, u⟩` when `σ` is involutive and `(H.map σ)ᵀ = H`. -/
theorem apply_hermitianPairing {σ : K →+* K} (hσ : Function.Involutive σ)
    {H : Matrix (Fin n) (Fin n) K} (hH_herm : (H.map σ)ᵀ = H) (u v : Fin n → K) :
    σ (hermitianPairing σ H u v) = hermitianPairing σ H v u := by
  have h1 : (H.map σ)ᵀ = (1 : K) • H := by rw [one_smul, hH_herm]
  simpa [hermitianPairing_def] using Matrix.apply_comp_dotProduct_mulVec hσ h1 u v

/-- The `σ`-conjugate transpose `(g.1.map σ)ᵀ` as an element of `GL (Fin n) K`. -/
def sigmaTransposeGL (σ : K →+* K) (g : GL (Fin n) K) : GL (Fin n) K :=
  (GeneralLinearGroup.transposeMulEquiv (Fin n) (GeneralLinearGroup.map σ g)).unop

theorem sigmaTransposeGL_def (σ : K →+* K) (g : GL (Fin n) K) :
    sigmaTransposeGL σ g =
      (GeneralLinearGroup.transposeMulEquiv (Fin n) (GeneralLinearGroup.map σ g)).unop := rfl

@[simp]
theorem coe_sigmaTransposeGL (σ : K →+* K) (g : GL (Fin n) K) :
    (sigmaTransposeGL σ g : Matrix (Fin n) (Fin n) K) =
      ((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ := rfl

private theorem map_one_transpose (σ : K →+* K) :
    ((1 : Matrix (Fin n) (Fin n) K).map σ)ᵀ = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

@[simp]
theorem sigmaTransposeGL_one (σ : K →+* K) :
    sigmaTransposeGL σ (1 : GL (Fin n) K) = 1 := by
  ext i j
  exact congrFun (congrFun (map_one_transpose (n := n) σ) i) j

theorem sigmaTransposeGL_mul (σ : K →+* K) (g h : GL (Fin n) K) :
    sigmaTransposeGL σ (g * h) = sigmaTransposeGL σ h * sigmaTransposeGL σ g := by
  rw [sigmaTransposeGL_def, map_mul, map_mul, MulOpposite.unop_mul]
  rfl

@[simp]
theorem sigmaTransposeGL_inv (σ : K →+* K) (g : GL (Fin n) K) :
    sigmaTransposeGL σ g⁻¹ = (sigmaTransposeGL σ g)⁻¹ := by
  rw [sigmaTransposeGL_def, map_inv, map_inv, MulOpposite.unop_inv]
  rfl

theorem sigmaTransposeGL_sigmaTransposeGL {σ : K →+* K} (hσ : Function.Involutive σ)
    (g : GL (Fin n) K) : sigmaTransposeGL σ (sigmaTransposeGL σ g) = g := by
  ext i j
  exact hσ (g i j)

/-- The **unitary group** `U(σ, H) ≤ GL (Fin n) K` of invertible matrices satisfying
`((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * (g : Matrix (Fin n) (Fin n) K) = H`. -/
def unitaryGroup (σ : K →+* K) (H : Matrix (Fin n) (Fin n) K) : Subgroup (GL (Fin n) K) where
  carrier :=
    {g : GL (Fin n) K |
      ((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * (g : Matrix (Fin n) (Fin n) K) = H}
  one_mem' := by
    change ((1 : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * 1 = H
    rw [map_one_transpose, Matrix.one_mul, Matrix.mul_one]
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, Units.val_mul] at hg hh ⊢
    rw [Matrix.map_mul, Matrix.transpose_mul]
    calc
      ((h : Matrix (Fin n) (Fin n) K).map σ)ᵀ * ((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H *
          ((g : Matrix (Fin n) (Fin n) K) * (h : Matrix (Fin n) (Fin n) K)) =
        ((h : Matrix (Fin n) (Fin n) K).map σ)ᵀ *
          (((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * (g : Matrix (Fin n) (Fin n) K)) *
            (h : Matrix (Fin n) (Fin n) K) := by
          simp only [Matrix.mul_assoc]
      _ = H := by rw [hg, hh]
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have hleft :
        ((g⁻¹ : GL (Fin n) K).val.map σ)ᵀ * ((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.mul_inv]
      exact map_one_transpose σ
    calc
      ((g⁻¹ : GL (Fin n) K).val.map σ)ᵀ * H * (g⁻¹ : GL (Fin n) K).val =
        ((g⁻¹ : GL (Fin n) K).val.map σ)ᵀ *
          (((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * (g : Matrix (Fin n) (Fin n) K)) *
            (g⁻¹ : GL (Fin n) K).val := by
          nth_rw 1 [← hg]
      _ = (((g⁻¹ : GL (Fin n) K).val.map σ)ᵀ * ((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ) * H *
          ((g : Matrix (Fin n) (Fin n) K) * (g⁻¹ : GL (Fin n) K).val) := by
          simp only [Matrix.mul_assoc]
      _ = H := by rw [hleft, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]

theorem unitaryGroup_def (σ : K →+* K) (H : Matrix (Fin n) (Fin n) K) :
    (unitaryGroup σ H : Set (GL (Fin n) K)) =
      {g : GL (Fin n) K |
        ((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * (g : Matrix (Fin n) (Fin n) K) = H} := rfl

@[simp, grind =]
theorem mem_unitaryGroup_iff {σ : K →+* K} {H : Matrix (Fin n) (Fin n) K} {g : GL (Fin n) K} :
    g ∈ unitaryGroup σ H ↔
      ((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * (g : Matrix (Fin n) (Fin n) K) = H := Iff.rfl

/-- Elements of `unitaryGroup σ H` preserve `hermitianPairing σ H`. -/
theorem hermitianPairing_mulVec_of_mem_unitaryGroup {σ : K →+* K} {H : Matrix (Fin n) (Fin n) K}
    {g : GL (Fin n) K} (hg : g ∈ unitaryGroup σ H) (u v : Fin n → K) :
    hermitianPairing σ H ((g : Matrix (Fin n) (Fin n) K) *ᵥ u)
      ((g : Matrix (Fin n) (Fin n) K) *ᵥ v) = hermitianPairing σ H u v :=
  Matrix.comp_mulVec_dotProduct_mulVec_mulVec hg u v

/-- The **special unitary group** `SU(σ, H) = {g ∈ U(σ, H) | det g = 1}`. -/
def specialUnitaryGroup (σ : K →+* K) (H : Matrix (Fin n) (Fin n) K) : Subgroup (GL (Fin n) K) where
  carrier := {g | g ∈ unitaryGroup σ H ∧ (g : Matrix (Fin n) (Fin n) K).det = 1}
  one_mem' := ⟨(unitaryGroup σ H).one_mem, Matrix.det_one⟩
  mul_mem' {g h} hg hh :=
    ⟨(unitaryGroup σ H).mul_mem hg.1 hh.1,
      by rw [Units.val_mul, Matrix.det_mul, hg.2, hh.2, mul_one]⟩
  inv_mem' {g} hg := by
    refine ⟨(unitaryGroup σ H).inv_mem hg.1, ?_⟩
    have hmul : (g : Matrix (Fin n) (Fin n) K).det * ((g⁻¹ : GL (Fin n) K).val).det = 1 := by
      rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
    rwa [hg.2, one_mul] at hmul

theorem specialUnitaryGroup_def (σ : K →+* K) (H : Matrix (Fin n) (Fin n) K) :
    (specialUnitaryGroup σ H : Set (GL (Fin n) K)) =
      {g | g ∈ unitaryGroup σ H ∧ (g : Matrix (Fin n) (Fin n) K).det = 1} := rfl

@[simp, grind =]
theorem mem_specialUnitaryGroup_iff {σ : K →+* K} {H : Matrix (Fin n) (Fin n) K}
    {g : GL (Fin n) K} :
    g ∈ specialUnitaryGroup σ H ↔
      g ∈ unitaryGroup σ H ∧ (g : Matrix (Fin n) (Fin n) K).det = 1 := Iff.rfl

theorem specialUnitaryGroup_le_unitaryGroup (σ : K →+* K) (H : Matrix (Fin n) (Fin n) K) :
    specialUnitaryGroup σ H ≤ unitaryGroup σ H :=
  fun _ hg ↦ hg.1

/-- Elements of `specialUnitaryGroup σ H` preserve `hermitianPairing σ H`. -/
theorem hermitianPairing_mulVec_of_mem_specialUnitaryGroup {σ : K →+* K}
    {H : Matrix (Fin n) (Fin n) K} {g : GL (Fin n) K} (hg : g ∈ specialUnitaryGroup σ H)
    (u v : Fin n → K) :
    hermitianPairing σ H ((g : Matrix (Fin n) (Fin n) K) *ᵥ u)
      ((g : Matrix (Fin n) (Fin n) K) *ᵥ v) = hermitianPairing σ H u v :=
  hermitianPairing_mulVec_of_mem_unitaryGroup hg.1 u v

end UnitaryGroup

/-! ### 2. Hermitian dual lattices and vertex duality -/

section DualLattice

variable {𝒪 K : Type*} [CommRing 𝒪] [CommRing K] [Algebra 𝒪 K] {n : ℕ}

variable (𝒪) in
/-- The **Hermitian dual submodule** `M♯ = {v | ∀ u ∈ M, ⟨u, v⟩_{σ, H} ∈ range (algebraMap 𝒪 K)}`
of an `𝒪`-submodule `M ≤ Fin n → K`. -/
def dualSubmodule (σ : K →+* K) (H : Matrix (Fin n) (Fin n) K)
    (M : Submodule 𝒪 (Fin n → K)) : Submodule 𝒪 (Fin n → K) where
  carrier := {v | ∀ u ∈ M, hermitianPairing σ H u v ∈ Set.range (algebraMap 𝒪 K)}
  add_mem' {v₁ v₂} hv₁ hv₂ u hu := by
    rw [hermitianPairing_add_right]
    rcases hv₁ u hu with ⟨a, ha⟩
    rcases hv₂ u hu with ⟨b, hb⟩
    exact ⟨a + b, by rw [map_add, ha, hb]⟩
  zero_mem' u _ := ⟨0, by rw [hermitianPairing_zero_right, map_zero]⟩
  smul_mem' r v hv u hu := by
    rw [← algebraMap_smul K r v, hermitianPairing_smul_right]
    rcases hv u hu with ⟨a, ha⟩
    exact ⟨r * a, by rw [map_mul, ha]⟩

theorem dualSubmodule_def (σ : K →+* K) (H : Matrix (Fin n) (Fin n) K)
    (M : Submodule 𝒪 (Fin n → K)) :
    (dualSubmodule 𝒪 σ H M : Set (Fin n → K)) =
      {v | ∀ u ∈ M, hermitianPairing σ H u v ∈ Set.range (algebraMap 𝒪 K)} := rfl

@[simp, grind =]
theorem mem_dualSubmodule_iff {σ : K →+* K} {H : Matrix (Fin n) (Fin n) K}
    {M : Submodule 𝒪 (Fin n → K)} {v : Fin n → K} :
    v ∈ dualSubmodule 𝒪 σ H M ↔
      ∀ u ∈ M, hermitianPairing σ H u v ∈ Set.range (algebraMap 𝒪 K) := Iff.rfl

theorem dualSubmodule_antitone (σ : K →+* K) (H : Matrix (Fin n) (Fin n) K)
    {M₁ M₂ : Submodule 𝒪 (Fin n → K)} (h : M₁ ≤ M₂) :
    dualSubmodule 𝒪 σ H M₂ ≤ dualSubmodule 𝒪 σ H M₁ :=
  fun _ hv u hu ↦ hv u (h hu)

/-- Matrix membership criterion for `dualSubmodule 𝒪 σ H (g • stdLattice 𝒪 K n).toSubmodule`. -/
theorem mem_dualSubmodule_smul_stdLattice_iff {σ : K →+* K}
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    (H : Matrix (Fin n) (Fin n) K) (g : GL (Fin n) K) (v : Fin n → K) :
    v ∈ dualSubmodule 𝒪 σ H (g • stdLattice 𝒪 K n).toSubmodule ↔
      (((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H) *ᵥ v ∈ stdSubmodule 𝒪 K n := by
  have hpair : ∀ x : Fin n → K,
      hermitianPairing σ H ((g : Matrix (Fin n) (Fin n) K) *ᵥ x) v =
        (σ ∘ x) ⬝ᵥ ((((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H) *ᵥ v) := by
    intro x
    rw [hermitianPairing_def, (funext (σ.map_mulVec (g : Matrix (Fin n) (Fin n) K) x) :
      σ ∘ ((g : Matrix (Fin n) (Fin n) K) *ᵥ x) = _), ← Matrix.vecMul_transpose,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
  rw [mem_dualSubmodule_iff, mem_stdSubmodule_iff]
  constructor
  · intro hv i
    have hi : (g : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single i (1 : K) ∈
        (g • stdLattice 𝒪 K n).toSubmodule := by
      rw [FullRankLattice.mem_toSubmodule_iff, mem_smul_fullRankLattice_iff_exists]
      exact ⟨Pi.single i 1, single_one_mem_stdSubmodule i, rfl⟩
    have hvi := hv _ hi
    rw [hpair] at hvi
    have hsingle : (σ ∘ Pi.single i (1 : K)) = Pi.single i (1 : K) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    rwa [hsingle, single_one_dotProduct] at hvi
  · intro hw u hu
    rw [FullRankLattice.mem_toSubmodule_iff, mem_smul_fullRankLattice_iff_exists] at hu
    rcases hu with ⟨x, hx, rfl⟩
    rw [hpair]
    change ∑ i : Fin n, σ (x i) * ((((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H) *ᵥ v) i ∈
      (algebraMap 𝒪 K).range
    refine Subring.sum_mem (algebraMap 𝒪 K).range fun i _ ↦ ?_
    rcases hx i with ⟨a, ha⟩
    refine Subring.mul_mem (algebraMap 𝒪 K).range ?_ (hw i)
    rw [← ha]
    exact hσ_int a

/-- Closed-form matrix identity for `dualSubmodule` on `g • stdLattice 𝒪 K n`. -/
theorem dualSubmodule_smul_stdLattice {σ : K →+* K}
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH : IsUnit H.det) (g : GL (Fin n) K) :
    dualSubmodule 𝒪 σ H (g • stdLattice 𝒪 K n).toSubmodule =
      (((GeneralLinearGroup.mk'' H hH)⁻¹ * (sigmaTransposeGL σ g)⁻¹) •
        stdLattice 𝒪 K n).toSubmodule := by
  ext v
  rw [mem_dualSubmodule_smul_stdLattice_iff hσ_int H g v, FullRankLattice.mem_toSubmodule_iff,
    mem_smul_fullRankLattice_iff, _root_.mul_inv_rev, inv_inv, inv_inv,
    GeneralLinearGroup.coe_mul, coe_sigmaTransposeGL]
  rfl

/-- The **Hermitian dual full-rank `𝒪`-lattice** `L♯` of `L : FullRankLattice 𝒪 K n` when `σ`
preserves `range (algebraMap 𝒪 K)` and `IsUnit H.det`. -/
def dualLattice {σ : K →+* K}
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH : IsUnit H.det) (L : FullRankLattice 𝒪 K n) :
    FullRankLattice 𝒪 K n where
  toSubmodule := dualSubmodule 𝒪 σ H L.toSubmodule
  exists_gl' := by
    rcases exists_smul_stdLattice L with ⟨g, rfl⟩
    refine ⟨(GeneralLinearGroup.mk'' H hH)⁻¹ * (sigmaTransposeGL σ g)⁻¹, ?_⟩
    rw [dualSubmodule_smul_stdLattice hσ_int hH g, toSubmodule_smul_fullRankLattice,
      toSubmodule_stdLattice]

theorem dualLattice_def {σ : K →+* K}
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH : IsUnit H.det) (L : FullRankLattice 𝒪 K n) :
    (dualLattice hσ_int hH L).toSubmodule = dualSubmodule 𝒪 σ H L.toSubmodule := rfl

@[simp]
theorem toSubmodule_dualLattice {σ : K →+* K}
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH : IsUnit H.det) (L : FullRankLattice 𝒪 K n) :
    (dualLattice hσ_int hH L).toSubmodule = dualSubmodule 𝒪 σ H L.toSubmodule := rfl

@[simp, grind =]
theorem mem_dualLattice_iff {σ : K →+* K}
    {hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K)}
    {H : Matrix (Fin n) (Fin n) K} {hH : IsUnit H.det} {L : FullRankLattice 𝒪 K n}
    {v : Fin n → K} :
    v ∈ dualLattice hσ_int hH L ↔
      ∀ u ∈ L, hermitianPairing σ H u v ∈ Set.range (algebraMap 𝒪 K) := Iff.rfl

/-- Explicit matrix formula `(g • stdLattice)♯ = (H⁻¹ * ((g.map σ)ᵀ)⁻¹) • stdLattice`. -/
theorem dualLattice_smul_stdLattice {σ : K →+* K}
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH : IsUnit H.det) (g : GL (Fin n) K) :
    dualLattice hσ_int hH (g • stdLattice 𝒪 K n) =
      ((GeneralLinearGroup.mk'' H hH)⁻¹ * (sigmaTransposeGL σ g)⁻¹) • stdLattice 𝒪 K n :=
  FullRankLattice.toSubmodule_injective (dualSubmodule_smul_stdLattice hσ_int hH g)

/-- Closed-form Hermitian dual of `stdLattice 𝒪 K n`: `stdLattice♯ = H⁻¹ • stdLattice`. -/
theorem dualLattice_stdLattice {σ : K →+* K}
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH : IsUnit H.det) :
    dualLattice hσ_int hH (stdLattice 𝒪 K n) =
      (GeneralLinearGroup.mk'' H hH)⁻¹ • stdLattice 𝒪 K n := by
  have h := dualLattice_smul_stdLattice hσ_int hH 1
  simpa using h

/-- Hermitian lattice duality is an involution `(L♯)♯ = L` whenever `σ` is involutive and `H` is
`σ`-Hermitian (`(H.map σ)ᵀ = H`). -/
theorem dualLattice_dualLattice {σ : K →+* K} (hσ : Function.Involutive σ)
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH_herm : (H.map σ)ᵀ = H) (hH : IsUnit H.det)
    (L : FullRankLattice 𝒪 K n) :
    dualLattice hσ_int hH (dualLattice hσ_int hH L) = L := by
  rcases exists_smul_stdLattice L with ⟨g, rfl⟩
  let H_gl := GeneralLinearGroup.mk'' H hH
  have hH_tr : sigmaTransposeGL σ H_gl = H_gl := by
    ext i j
    exact congrFun (congrFun hH_herm i) j
  rw [dualLattice_smul_stdLattice hσ_int hH g, dualLattice_smul_stdLattice hσ_int hH]
  congr 1
  rw [sigmaTransposeGL_mul, sigmaTransposeGL_inv, sigmaTransposeGL_inv, hH_tr,
    sigmaTransposeGL_sigmaTransposeGL hσ g, _root_.mul_inv_rev, inv_inv, inv_inv, ← mul_assoc,
    inv_mul_cancel, one_mul]

/-- Under involutive `σ` and `σ`-Hermitian `H`, `dualLattice` reverses lattice inclusion. -/
theorem dualLattice_le_dualLattice_iff {σ : K →+* K} (hσ : Function.Involutive σ)
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH_herm : (H.map σ)ᵀ = H) (hH : IsUnit H.det)
    {L₁ L₂ : FullRankLattice 𝒪 K n} :
    dualLattice hσ_int hH L₁ ≤ dualLattice hσ_int hH L₂ ↔ L₂ ≤ L₁ := by
  refine ⟨fun h ↦ ?_, fun h ↦ dualSubmodule_antitone σ H h⟩
  have h' := dualSubmodule_antitone σ H h
  rw [← toSubmodule_dualLattice hσ_int hH, ← toSubmodule_dualLattice hσ_int hH,
    FullRankLattice.toSubmodule_le_iff, dualLattice_dualLattice hσ hσ_int hH_herm hH,
    dualLattice_dualLattice hσ hσ_int hH_herm hH] at h'
  exact h'

/-- `unitaryGroup σ H`-equivariance of `dualLattice`: `(g • L)♯ = g • L♯` for `g ∈ U(σ, H)`. -/
theorem dualLattice_smul_of_mem_unitaryGroup {σ : K →+* K}
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH : IsUnit H.det) {g : GL (Fin n) K}
    (hg : g ∈ unitaryGroup σ H) (L : FullRankLattice 𝒪 K n) :
    dualLattice hσ_int hH (g • L) = g • dualLattice hσ_int hH L := by
  ext v
  rw [mem_dualLattice_iff, mem_smul_fullRankLattice_iff, mem_dualLattice_iff]
  constructor
  · intro hv u hu
    have hgu : (g : Matrix (Fin n) (Fin n) K) *ᵥ u ∈ g • L :=
      mem_smul_fullRankLattice_iff_exists.2 ⟨u, hu, rfl⟩
    have hv' := hv _ hgu
    have hgv : (g : Matrix (Fin n) (Fin n) K) *ᵥ ((g⁻¹ : GL (Fin n) K).val *ᵥ v) = v := by
      simp [Matrix.mulVec_mulVec]
    rwa [← hgv, hermitianPairing_mulVec_of_mem_unitaryGroup hg] at hv'
  · intro hv u hu
    rw [mem_smul_fullRankLattice_iff_exists] at hu
    rcases hu with ⟨x, hx, rfl⟩
    have hgv : (g : Matrix (Fin n) (Fin n) K) *ᵥ ((g⁻¹ : GL (Fin n) K).val *ᵥ v) = v := by
      simp [Matrix.mulVec_mulVec]
    rw [← hgv, hermitianPairing_mulVec_of_mem_unitaryGroup hg]
    exact hv x hx

/-- Homothety covariance of `dualLattice`: `(c • L)♯ = σ(c)⁻¹ • L♯`. -/
theorem dualLattice_scalar_smul {σ : K →+* K}
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH : IsUnit H.det) (c : Kˣ) (L : FullRankLattice 𝒪 K n) :
    dualLattice hσ_int hH (GeneralLinearGroup.scalar (Fin n) c • L) =
      GeneralLinearGroup.scalar (Fin n) (Units.map σ.toMonoidHom c)⁻¹ •
        dualLattice hσ_int hH L := by
  ext v
  rw [mem_dualLattice_iff, mem_scalar_smul_fullRankLattice_iff, inv_inv, mem_dualLattice_iff]
  constructor
  · intro hv u hu
    have hcu : (c : K) • u ∈ GeneralLinearGroup.scalar (Fin n) c • L := by
      rw [mem_scalar_smul_fullRankLattice_iff, smul_smul, Units.inv_mul, one_smul]
      exact hu
    simpa [Units.coe_map] using hv _ hcu
  · intro hv u hu
    rw [mem_scalar_smul_fullRankLattice_iff] at hu
    have hu' := hv _ hu
    rw [hermitianPairing_smul_right, hermitianPairing_smul_left, Units.coe_map] at hu'
    change σ (c : K) * (σ (↑c⁻¹ : K) * hermitianPairing σ H u v) ∈
      Set.range (algebraMap 𝒪 K) at hu'
    rwa [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul] at hu'

/-- `dualLattice` preserves `Homothetic`. -/
theorem homothetic_dualLattice {σ : K →+* K}
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH : IsUnit H.det) {L₁ L₂ : FullRankLattice 𝒪 K n}
    (h : Homothetic L₁ L₂) :
    Homothetic (dualLattice hσ_int hH L₁) (dualLattice hσ_int hH L₂) := by
  rw [homothetic_def] at h ⊢
  rcases h with ⟨c, rfl⟩
  exact ⟨(Units.map σ.toMonoidHom c)⁻¹, (dualLattice_scalar_smul hσ_int hH c L₁).symm⟩

/-- The **Hermitian vertex duality involution** `[L] ↦ [L♯]` on `LatticeVertex 𝒪 K n`. -/
noncomputable def vertexDual {σ : K →+* K} (hσ : Function.Involutive σ)
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH_herm : (H.map σ)ᵀ = H) (hH : IsUnit H.det) :
    LatticeVertex 𝒪 K n ≃ LatticeVertex 𝒪 K n where
  toFun := Quotient.map' (dualLattice hσ_int hH) fun _ _ h ↦ homothetic_dualLattice hσ_int hH h
  invFun := Quotient.map' (dualLattice hσ_int hH) fun _ _ h ↦ homothetic_dualLattice hσ_int hH h
  left_inv v := Quotient.inductionOn v fun L ↦
    congrArg LatticeVertex.mk (dualLattice_dualLattice hσ hσ_int hH_herm hH L)
  right_inv v := Quotient.inductionOn v fun L ↦
    congrArg LatticeVertex.mk (dualLattice_dualLattice hσ hσ_int hH_herm hH L)

theorem vertexDual_def {σ : K →+* K} (hσ : Function.Involutive σ)
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH_herm : (H.map σ)ᵀ = H) (hH : IsUnit H.det)
    (L : FullRankLattice 𝒪 K n) :
    vertexDual hσ hσ_int hH_herm hH (LatticeVertex.mk L) =
      LatticeVertex.mk (dualLattice hσ_int hH L) := rfl

@[simp, grind =]
theorem vertexDual_mk {σ : K →+* K} (hσ : Function.Involutive σ)
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH_herm : (H.map σ)ᵀ = H) (hH : IsUnit H.det)
    (L : FullRankLattice 𝒪 K n) :
    vertexDual hσ hσ_int hH_herm hH (LatticeVertex.mk L) =
      LatticeVertex.mk (dualLattice hσ_int hH L) := rfl

@[simp]
theorem vertexDual_symm {σ : K →+* K} (hσ : Function.Involutive σ)
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH_herm : (H.map σ)ᵀ = H) (hH : IsUnit H.det) :
    (vertexDual hσ hσ_int hH_herm hH (𝒪 := 𝒪) (n := n)).symm =
      vertexDual hσ hσ_int hH_herm hH := rfl

@[simp]
theorem vertexDual_apply_apply {σ : K →+* K} (hσ : Function.Involutive σ)
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH_herm : (H.map σ)ᵀ = H) (hH : IsUnit H.det)
    (v : LatticeVertex 𝒪 K n) :
    vertexDual hσ hσ_int hH_herm hH (vertexDual hσ hσ_int hH_herm hH v) = v :=
  (vertexDual hσ hσ_int hH_herm hH).symm_apply_apply v

/-- `vertexDual` commutes with the action of `unitaryGroup σ H` on `LatticeVertex 𝒪 K n`. -/
theorem vertexDual_smul_of_mem_unitaryGroup {σ : K →+* K} (hσ : Function.Involutive σ)
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH_herm : (H.map σ)ᵀ = H) (hH : IsUnit H.det)
    {g : GL (Fin n) K} (hg : g ∈ unitaryGroup σ H) (v : LatticeVertex 𝒪 K n) :
    vertexDual hσ hσ_int hH_herm hH (g • v) = g • vertexDual hσ hσ_int hH_herm hH v := by
  obtain ⟨L, rfl⟩ := LatticeVertex.mk_surjective v
  rw [LatticeVertex.smul_mk, vertexDual_mk, vertexDual_mk, LatticeVertex.smul_mk,
    dualLattice_smul_of_mem_unitaryGroup hσ_int hH hg L]

/-- When `algebraMap 𝒪 K π` is a `σ`-fixed unit in `K`, `vertexDual` preserves `IsAdjacent π`. -/
theorem isAdjacent_vertexDual_iff {σ : K →+* K} (hσ : Function.Involutive σ)
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH_herm : (H.map σ)ᵀ = H) (hH : IsUnit H.det)
    {π : 𝒪} (hπ : IsUnit (algebraMap 𝒪 K π)) (hσπ : σ (algebraMap 𝒪 K π) = algebraMap 𝒪 K π)
    {v₁ v₂ : LatticeVertex 𝒪 K n} :
    IsAdjacent π (vertexDual hσ hσ_int hH_herm hH v₁) (vertexDual hσ hσ_int hH_herm hH v₂) ↔
      IsAdjacent π v₁ v₂ := by
  let e := vertexDual hσ hσ_int hH_herm hH (𝒪 := 𝒪) (n := n)
  have forward :
      ∀ {x₁ x₂ : LatticeVertex 𝒪 K n}, IsAdjacent π x₁ x₂ → IsAdjacent π (e x₁) (e x₂) := by
    intro x₁ x₂ hx
    rw [isAdjacent_def] at hx
    rcases hx with ⟨hne, L₁, L₂, rfl, rfl, hπL, hL⟩
    let c := hπ.unit
    have hc_map : Units.map σ.toMonoidHom c = c := Units.ext hσπ
    have hπ_eq : π • L₁.toSubmodule = (GeneralLinearGroup.scalar (Fin n) c • L₁).toSubmodule :=
      (toSubmodule_scalar_smul_eq_smul π c rfl L₁).symm
    have hdual_hi : dualLattice hσ_int hH L₁ ≤ dualLattice hσ_int hH L₂ :=
      dualSubmodule_antitone σ H hL
    have hdual_lo :
        dualLattice hσ_int hH L₂ ≤
          GeneralLinearGroup.scalar (Fin n) c⁻¹ • dualLattice hσ_int hH L₁ := by
      have h1 : dualLattice hσ_int hH L₂ ≤
          dualLattice hσ_int hH (GeneralLinearGroup.scalar (Fin n) c • L₁) := by
        refine dualSubmodule_antitone σ H ?_
        rwa [← hπ_eq]
      rwa [dualLattice_scalar_smul hσ_int hH c L₁, hc_map] at h1
    refine (IsAdjacent.symm hπ ?_)
    rw [isAdjacent_def]
    refine ⟨fun h ↦ hne.symm (e.injective h), dualLattice hσ_int hH L₂,
      dualLattice hσ_int hH L₁, rfl, rfl, ?_, ?_⟩
    · rw [← toSubmodule_scalar_smul_eq_smul π c rfl (dualLattice hσ_int hH L₂),
        FullRankLattice.toSubmodule_le_iff,
        ← smul_fullRankLattice_le_iff (GeneralLinearGroup.scalar (Fin n) c⁻¹),
        ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
      exact hdual_lo
    · rw [FullRankLattice.toSubmodule_le_iff]
      exact hdual_hi
  exact ⟨fun h ↦ by simpa [e] using forward h, forward⟩

end DualLattice

/-! ### 3. Type 1 and Type 2 vertices, disjointness, and determinant criteria -/

section VertexTypes

variable {𝒪 K : Type*} [CommRing 𝒪] [CommRing K] [Algebra 𝒪 K] {n : ℕ}

/-- A **Type 1 (self-dual / hyperspecial) vertex** of `LatticeVertex 𝒪 K n` for `(σ, H)` is a
homothety class admitting a self-dual full-rank lattice representative `L♯ = L`. -/
def IsSelfDualVertex {σ : K →+* K}
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH : IsUnit H.det) (v : LatticeVertex 𝒪 K n) : Prop :=
  ∃ L : FullRankLattice 𝒪 K n, LatticeVertex.mk L = v ∧ dualLattice hσ_int hH L = L

theorem isSelfDualVertex_def {σ : K →+* K}
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH : IsUnit H.det) (v : LatticeVertex 𝒪 K n) :
    IsSelfDualVertex hσ_int hH v =
      (∃ L : FullRankLattice 𝒪 K n, LatticeVertex.mk L = v ∧ dualLattice hσ_int hH L = L) := rfl

theorem IsSelfDualVertex.vertexDual_eq {σ : K →+* K} (hσ : Function.Involutive σ)
    {hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K)}
    {H : Matrix (Fin n) (Fin n) K} (hH_herm : (H.map σ)ᵀ = H) {hH : IsUnit H.det}
    {v : LatticeVertex 𝒪 K n} (hv : IsSelfDualVertex hσ_int hH v) :
    vertexDual hσ hσ_int hH_herm hH v = v := by
  rcases hv with ⟨L, rfl, hL⟩
  rw [vertexDual_mk, hL]

/-- A **Type 2 (strict subdual) vertex** of `LatticeVertex 𝒪 K n` relative to `π : 𝒪` is a
homothety class admitting a representative `L` with strict inclusions `π • L < L♯ < L`. -/
def IsStrictSubdualVertex {σ : K →+* K}
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH : IsUnit H.det) (π : 𝒪) (v : LatticeVertex 𝒪 K n) : Prop :=
  ∃ L : FullRankLattice 𝒪 K n,
    LatticeVertex.mk L = v ∧
      π • L.toSubmodule < (dualLattice hσ_int hH L).toSubmodule ∧
      (dualLattice hσ_int hH L).toSubmodule < L.toSubmodule

theorem isStrictSubdualVertex_def {σ : K →+* K}
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH : IsUnit H.det) (π : 𝒪) (v : LatticeVertex 𝒪 K n) :
    IsStrictSubdualVertex hσ_int hH π v =
      (∃ L : FullRankLattice 𝒪 K n,
        LatticeVertex.mk L = v ∧
          π • L.toSubmodule < (dualLattice hσ_int hH L).toSubmodule ∧
          (dualLattice hσ_int hH L).toSubmodule < L.toSubmodule) := rfl

/-- `IsSelfDualVertex` is invariant under `unitaryGroup σ H`. -/
theorem isSelfDualVertex_smul_iff_of_mem_unitaryGroup {σ : K →+* K}
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH : IsUnit H.det) {g : GL (Fin n) K}
    (hg : g ∈ unitaryGroup σ H) {v : LatticeVertex 𝒪 K n} :
    IsSelfDualVertex hσ_int hH (g • v) ↔ IsSelfDualVertex hσ_int hH v := by
  have forward : ∀ {G : GL (Fin n) K}, G ∈ unitaryGroup σ H → ∀ {x : LatticeVertex 𝒪 K n},
      IsSelfDualVertex hσ_int hH x → IsSelfDualVertex hσ_int hH (G • x) := by
    rintro G hG _ ⟨L, rfl, hL⟩
    exact ⟨G • L, rfl, by rw [dualLattice_smul_of_mem_unitaryGroup hσ_int hH hG L, hL]⟩
  exact ⟨fun h ↦ by simpa using forward ((unitaryGroup σ H).inv_mem hg) h, forward hg⟩

/-- `IsStrictSubdualVertex` is invariant under `unitaryGroup σ H`. -/
theorem isStrictSubdualVertex_smul_iff_of_mem_unitaryGroup {σ : K →+* K}
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH : IsUnit H.det) (π : 𝒪) {g : GL (Fin n) K}
    (hg : g ∈ unitaryGroup σ H) {v : LatticeVertex 𝒪 K n} :
    IsStrictSubdualVertex hσ_int hH π (g • v) ↔ IsStrictSubdualVertex hσ_int hH π v := by
  have forward : ∀ {G : GL (Fin n) K}, G ∈ unitaryGroup σ H → ∀ {x : LatticeVertex 𝒪 K n},
      IsStrictSubdualVertex hσ_int hH π x → IsStrictSubdualVertex hσ_int hH π (G • x) := by
    rintro G hG _ ⟨L, rfl, hlo, hhi⟩
    refine ⟨G • L, rfl, ?_, ?_⟩
    · rw [dualLattice_smul_of_mem_unitaryGroup hσ_int hH hG L, smul_toSubmodule_eq,
        toSubmodule_smul_fullRankLattice]
      let hEquiv : (Fin n → K) ≃ₗ[𝒪] (Fin n → K) :=
        { toLinearMap := (Matrix.mulVecLin (G : Matrix (Fin n) (Fin n) K)).restrictScalars 𝒪
          invFun := (Matrix.mulVecLin (G⁻¹ : GL (Fin n) K).val).restrictScalars 𝒪
          left_inv := fun x ↦ by simp [Matrix.mulVec_mulVec]
          right_inv := fun x ↦ by simp [Matrix.mulVec_mulVec] }
      have hlt := (Submodule.orderIsoMapComap hEquiv).lt_iff_lt.2 hlo
      rwa [Submodule.orderIsoMapComap_apply, Submodule.orderIsoMapComap_apply] at hlt
    · rw [dualLattice_smul_of_mem_unitaryGroup hσ_int hH hG L, FullRankLattice.toSubmodule_lt_iff,
        smul_fullRankLattice_lt_iff]
      exact hhi
  exact ⟨fun h ↦ by simpa using forward ((unitaryGroup σ H).inv_mem hg) h, forward hg⟩

/-- **Disjointness of Type 1 and Type 2 vertices**: over an integral domain `𝒪` with fraction field
`K`, at any irreducible element `π : 𝒪`, no vertex in `LatticeVertex 𝒪 K n` is simultaneously
Type 1 (`IsSelfDualVertex`) and Type 2 (`IsStrictSubdualVertex π`). -/
theorem not_isSelfDualVertex_and_isStrictSubdualVertex
    {𝒪₀ K₀ : Type*} [CommRing 𝒪₀] [Field K₀] [Algebra 𝒪₀ K₀]
    [IsFractionRing 𝒪₀ K₀] {σ : K₀ →+* K₀}
    (hσ_int : ∀ a : 𝒪₀, σ (algebraMap 𝒪₀ K₀ a) ∈ Set.range (algebraMap 𝒪₀ K₀))
    {H : Matrix (Fin n) (Fin n) K₀} (hH : IsUnit H.det) {π : 𝒪₀} (hπ : Irreducible π)
    {v : LatticeVertex 𝒪₀ K₀ n} (h₁ : IsSelfDualVertex hσ_int hH v) :
    ¬ IsStrictSubdualVertex hσ_int hH π v := by
  rintro ⟨L₂, rfl, hlo, hhi⟩
  rcases h₁ with ⟨L₁, hmk, hL₁⟩
  rcases LatticeVertex.mk_eq_mk_iff.1 hmk with ⟨c, rfl⟩
  cases n with
  | zero =>
    have hsub : Subsingleton (Submodule 𝒪₀ (Fin 0 → K₀)) := by
      refine ⟨fun A B ↦ le_antisymm (fun x _ ↦ ?_) (fun x _ ↦ ?_)⟩
      · rw [Subsingleton.elim x 0]; exact B.zero_mem
      · rw [Subsingleton.elim x 0]; exact A.zero_mem
    exact hhi.ne (Subsingleton.elim _ _)
  | succ m =>
    let d : K₀ˣ := (Units.map σ.toMonoidHom c)⁻¹ * c⁻¹
    have hdual_L₂ :
        dualLattice hσ_int hH (GeneralLinearGroup.scalar (Fin (m + 1)) c • L₁) =
          GeneralLinearGroup.scalar (Fin (m + 1)) d •
            (GeneralLinearGroup.scalar (Fin (m + 1)) c • L₁) := by
      rw [dualLattice_scalar_smul hσ_int hH c L₁, hL₁, ← mul_smul, ← map_mul]
      simp [d, mul_assoc]
    rw [hdual_L₂] at hlo hhi
    rcases exists_smul_stdLattice (GeneralLinearGroup.scalar (Fin (m + 1)) c • L₁) with ⟨g, hg⟩
    rw [← hg] at hlo hhi
    have hhi_std :
        GeneralLinearGroup.scalar (Fin (m + 1)) d • stdLattice 𝒪₀ K₀ (m + 1) <
          stdLattice 𝒪₀ K₀ (m + 1) := by
      rw [FullRankLattice.toSubmodule_lt_iff, ← mul_smul, GeneralLinearGroup.scalar_commute,
        mul_smul, smul_fullRankLattice_lt_iff] at hhi
      exact hhi
    have hlo_std :
        π • (stdLattice 𝒪₀ K₀ (m + 1)).toSubmodule <
          (GeneralLinearGroup.scalar (Fin (m + 1)) d • stdLattice 𝒪₀ K₀ (m + 1)).toSubmodule := by
      have hcomm :
          GeneralLinearGroup.scalar (Fin (m + 1)) d • (g • stdLattice 𝒪₀ K₀ (m + 1)) =
            g • (GeneralLinearGroup.scalar (Fin (m + 1)) d • stdLattice 𝒪₀ K₀ (m + 1)) := by
        rw [← mul_smul, GeneralLinearGroup.scalar_commute, mul_smul]
      rw [hcomm, smul_toSubmodule_eq, toSubmodule_smul_fullRankLattice] at hlo
      let hEquiv : (Fin (m + 1) → K₀) ≃ₗ[𝒪₀] (Fin (m + 1) → K₀) :=
        { toLinearMap :=
            (Matrix.mulVecLin (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K₀)).restrictScalars 𝒪₀
          invFun := (Matrix.mulVecLin (g⁻¹ : GL (Fin (m + 1)) K₀).val).restrictScalars 𝒪₀
          left_inv := fun x ↦ by simp [Matrix.mulVec_mulVec]
          right_inv := fun x ↦ by simp [Matrix.mulVec_mulVec] }
      refine (Submodule.orderIsoMapComap hEquiv).lt_iff_lt.1 ?_
      rw [Submodule.orderIsoMapComap_apply, Submodule.orderIsoMapComap_apply]
      exact hlo
    let e₀ : Fin (m + 1) → K₀ := Pi.single 0 1
    have hde₀ : (d : K₀) • e₀ ∈
        GeneralLinearGroup.scalar (Fin (m + 1)) d • stdLattice 𝒪₀ K₀ (m + 1) := by
      rw [mem_scalar_smul_fullRankLattice_iff, smul_smul, Units.inv_mul, one_smul]
      exact single_one_mem_stdSubmodule 0
    rcases (hhi_std.le hde₀) 0 with ⟨a, ha⟩
    have hd_eq : (d : K₀) = algebraMap 𝒪₀ K₀ a := by simpa [e₀] using ha.symm
    have hsub_eq :
        (GeneralLinearGroup.scalar (Fin (m + 1)) d • stdLattice 𝒪₀ K₀ (m + 1)).toSubmodule =
          a • (stdLattice 𝒪₀ K₀ (m + 1)).toSubmodule :=
      toSubmodule_scalar_smul_eq_smul a d hd_eq (stdLattice 𝒪₀ K₀ (m + 1))
    have hπe₀ : π • e₀ ∈ π • (stdLattice 𝒪₀ K₀ (m + 1)).toSubmodule :=
      Submodule.smul_mem_pointwise_smul e₀ π _ (single_one_mem_stdSubmodule 0)
    have hπ_in_a : π • e₀ ∈ a • (stdLattice 𝒪₀ K₀ (m + 1)).toSubmodule := by
      rw [← hsub_eq]
      exact hlo_std.le hπe₀
    rw [Submodule.mem_smul_pointwise_iff_exists] at hπ_in_a
    rcases hπ_in_a with ⟨y, hy, hay⟩
    rcases hy 0 with ⟨b, hb⟩
    have hab_K : algebraMap 𝒪₀ K₀ (a * b) = algebraMap 𝒪₀ K₀ π := by
      have h0 := congrFun hay 0
      simpa [e₀, Algebra.smul_def, ← hb, map_mul] using h0
    have hab : π = a * b := (IsFractionRing.injective 𝒪₀ K₀ hab_K).symm
    rcases hπ.isUnit_or_isUnit hab with ha_unit | hb_unit
    · rcases ha_unit with ⟨ua, rfl⟩
      refine hhi_std.not_ge ?_
      rw [← FullRankLattice.toSubmodule_le_iff, hsub_eq]
      intro x hx
      have hx' : (↑ua⁻¹ : 𝒪₀) • x ∈ (stdLattice 𝒪₀ K₀ (m + 1)).toSubmodule :=
        Submodule.smul_mem _ _ hx
      simpa [smul_smul] using Submodule.smul_mem_pointwise_smul _ (ua : 𝒪₀) _ hx'
    · rcases hb_unit with ⟨ub, rfl⟩
      have ha_π : a = π * (↑ub⁻¹ : 𝒪₀) := by
        rw [hab, mul_assoc, Units.mul_inv, mul_one]
      refine hlo_std.not_ge ?_
      rw [hsub_eq, ha_π]
      rintro _ ⟨x, hx, rfl⟩
      change (π * (↑ub⁻¹ : 𝒪₀)) • x ∈ π • (stdLattice 𝒪₀ K₀ (m + 1)).toSubmodule
      rw [mul_smul]
      exact Submodule.smul_mem_pointwise_smul ((↑ub⁻¹ : 𝒪₀) • x) π _ (Submodule.smul_mem _ _ hx)

/-- No element of `unitaryGroup σ H` can carry a Type 1 vertex to a Type 2 vertex at an irreducible
element `π : 𝒪`. -/
theorem smul_ne_of_isSelfDualVertex_of_isStrictSubdualVertex
    {𝒪₀ K₀ : Type*} [CommRing 𝒪₀] [Field K₀] [Algebra 𝒪₀ K₀]
    [IsFractionRing 𝒪₀ K₀] {σ : K₀ →+* K₀}
    (hσ_int : ∀ a : 𝒪₀, σ (algebraMap 𝒪₀ K₀ a) ∈ Set.range (algebraMap 𝒪₀ K₀))
    {H : Matrix (Fin n) (Fin n) K₀} (hH : IsUnit H.det) {π : 𝒪₀} (hπ : Irreducible π)
    {v₁ v₂ : LatticeVertex 𝒪₀ K₀ n} (hv₁ : IsSelfDualVertex hσ_int hH v₁)
    (hv₂ : IsStrictSubdualVertex hσ_int hH π v₂) {g : GL (Fin n) K₀}
    (hg : g ∈ unitaryGroup σ H) : g • v₁ ≠ v₂ := by
  intro heq
  have hv₁' : IsSelfDualVertex hσ_int hH v₂ := by
    rw [← heq]
    exact (isSelfDualVertex_smul_iff_of_mem_unitaryGroup hσ_int hH hg).2 hv₁
  exact not_isSelfDualVertex_and_isStrictSubdualVertex hσ_int hH hπ hv₁' hv₂

/-- If `H` is the image of `u : GL (Fin n) 𝒪`, then `stdLattice 𝒪 K n` is self-dual (`L₀♯ = L₀`). -/
theorem dualLattice_stdLattice_eq_of_exists_gl {σ : K →+* K}
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH : IsUnit H.det)
    (hu : ∃ u : GL (Fin n) 𝒪,
      (GeneralLinearGroup.map (algebraMap 𝒪 K) u : Matrix (Fin n) (Fin n) K) = H) :
    dualLattice hσ_int hH (stdLattice 𝒪 K n) = stdLattice 𝒪 K n := by
  rcases hu with ⟨u, hu⟩
  have hmk : GeneralLinearGroup.mk'' H hH = GeneralLinearGroup.map (algebraMap 𝒪 K) u := by
    ext i j
    exact (congrFun (congrFun hu i) j).symm
  rw [dualLattice_stdLattice hσ_int hH, hmk, ← map_inv]
  change GeneralLinearGroup.map (algebraMap 𝒪 K) u⁻¹ ∈
    MulAction.stabilizer (GL (Fin n) K) (stdLattice 𝒪 K n)
  rw [mem_stabilizer_stdLattice_iff]
  refine ⟨fun i j ↦ ⟨(u⁻¹ : GL (Fin n) 𝒪) i j, rfl⟩, fun i j ↦ ⟨u i j, ?_⟩⟩
  rw [← map_inv, inv_inv]
  rfl

/-- If `H` is the image of an element of `GL (Fin n) 𝒪`, then `[stdLattice 𝒪 K n]` is a Type 1
vertex. -/
theorem isSelfDualVertex_stdLattice_of_exists_gl {σ : K →+* K}
    (hσ_int : ∀ a : 𝒪, σ (algebraMap 𝒪 K a) ∈ Set.range (algebraMap 𝒪 K))
    {H : Matrix (Fin n) (Fin n) K} (hH : IsUnit H.det)
    (hu : ∃ u : GL (Fin n) 𝒪,
      (GeneralLinearGroup.map (algebraMap 𝒪 K) u : Matrix (Fin n) (Fin n) K) = H) :
    IsSelfDualVertex hσ_int hH (LatticeVertex.mk (stdLattice 𝒪 K n)) :=
  ⟨stdLattice 𝒪 K n, rfl, dualLattice_stdLattice_eq_of_exists_gl hσ_int hH hu⟩

/-- If `π • H` is the image of `M : Matrix (Fin n) (Fin n) 𝒪` with `M.det = ↑u * π` (`u : 𝒪ˣ`,
`π ≠ 0`) over an integral domain `𝒪` with fraction field `K`, then `IsUnit H.det`. -/
theorem isUnit_det_of_scaled_det_eq_unit_mul
    {𝒪₀ K₀ : Type*} [CommRing 𝒪₀] [IsDomain 𝒪₀] [Field K₀] [Algebra 𝒪₀ K₀]
    [IsFractionRing 𝒪₀ K₀] {H : Matrix (Fin n) (Fin n) K₀} {π : 𝒪₀} (hπ0 : π ≠ 0) (u : 𝒪₀ˣ)
    {M : Matrix (Fin n) (Fin n) 𝒪₀} (hM_eq : M.map (algebraMap 𝒪₀ K₀) = algebraMap 𝒪₀ K₀ π • H)
    (hM_det : M.det = ↑u * π) : IsUnit H.det := by
  have hinj := IsFractionRing.injective 𝒪₀ K₀
  have hπK : algebraMap 𝒪₀ K₀ π ≠ 0 := fun h ↦ hπ0 (hinj (h.trans (map_zero _).symm))
  have huK : algebraMap 𝒪₀ K₀ (↑u : 𝒪₀) ≠ 0 :=
    fun h ↦ u.ne_zero (hinj (h.trans (map_zero _).symm))
  have hdet_ne : (M.map (algebraMap 𝒪₀ K₀)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hM_det, map_mul]
    exact mul_ne_zero huK hπK
  rw [hM_eq, Matrix.det_smul, Fintype.card_fin] at hdet_ne
  exact Ne.isUnit (right_ne_zero_of_mul hdet_ne)

/-- **Integral determinant criterion for Type 2 vertices**: if `2 ≤ n`, `π : 𝒪` is a nonzero
nonunit, and `algebraMap 𝒪 K π • H = M.map (algebraMap 𝒪 K)` where `M.det = ↑u * π` (`u : 𝒪ˣ`), then
`[stdLattice 𝒪 K n]` is a Type 2 vertex relative to `π`. -/
theorem isStrictSubdualVertex_stdLattice_of_scaled_det_eq_unit_mul
    {𝒪₀ K₀ : Type*} [CommRing 𝒪₀] [IsDomain 𝒪₀] [Field K₀] [Algebra 𝒪₀ K₀]
    [IsFractionRing 𝒪₀ K₀] {σ : K₀ →+* K₀}
    (hσ_int : ∀ a : 𝒪₀, σ (algebraMap 𝒪₀ K₀ a) ∈ Set.range (algebraMap 𝒪₀ K₀))
    (hn : 2 ≤ n) {H : Matrix (Fin n) (Fin n) K₀} {π : 𝒪₀} (hπ0 : π ≠ 0) (hπ_nu : ¬ IsUnit π)
    (u : 𝒪₀ˣ) {M : Matrix (Fin n) (Fin n) 𝒪₀}
    (hM_eq : M.map (algebraMap 𝒪₀ K₀) = algebraMap 𝒪₀ K₀ π • H) (hM_det : M.det = ↑u * π)
    (hH : IsUnit H.det) :
    IsStrictSubdualVertex hσ_int hH π (LatticeVertex.mk (stdLattice 𝒪₀ K₀ n)) := by
  have hinj := IsFractionRing.injective 𝒪₀ K₀
  have : FaithfulSMul 𝒪₀ K₀ := (faithfulSMul_iff_algebraMap_injective 𝒪₀ K₀).2 hinj
  have hπK : algebraMap 𝒪₀ K₀ π ≠ 0 := fun h ↦ hπ0 (hinj (h.trans (map_zero _).symm))
  let N : Matrix (Fin n) (Fin n) 𝒪₀ := (↑u⁻¹ : 𝒪₀) • M.adjugate
  have hMN : M * N = π • (1 : Matrix (Fin n) (Fin n) 𝒪₀) := by
    dsimp [N]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hM_det, ← mul_assoc, Units.inv_mul,
      one_mul]
  have hNM : N * M = π • (1 : Matrix (Fin n) (Fin n) 𝒪₀) := by
    dsimp [N]
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hM_det, ← mul_assoc, Units.inv_mul,
      one_mul]
  let NK : Matrix (Fin n) (Fin n) K₀ := N.map (algebraMap 𝒪₀ K₀)
  have hHNK : H * NK = 1 := by
    have hmap := congrArg (Matrix.map · (algebraMap 𝒪₀ K₀)) hMN
    rw [Matrix.map_mul, hM_eq, Matrix.smul_mul] at hmap
    ext i j
    apply mul_left_cancel₀ hπK
    have hij := congrFun (congrFun hmap i) j
    change algebraMap 𝒪₀ K₀ π * (H * NK) i j =
      algebraMap 𝒪₀ K₀ (π * (1 : Matrix (Fin n) (Fin n) 𝒪₀) i j) at hij
    by_cases h : i = j
    · subst h
      rw [Matrix.one_apply_eq, mul_one] at hij
      rw [Matrix.one_apply_eq, mul_one]
      exact hij
    · rw [Matrix.one_apply_ne h, mul_zero, map_zero] at hij
      rw [Matrix.one_apply_ne h, mul_zero]
      exact hij
  let H_gl := GeneralLinearGroup.mk'' H hH
  have hHinv_val : (H_gl⁻¹ : GL (Fin n) K₀).val = NK := by
    have hmul : (H_gl : Matrix (Fin n) (Fin n) K₀) * NK = 1 := hHNK
    calc
      (H_gl⁻¹ : GL (Fin n) K₀).val =
          (H_gl⁻¹ : GL (Fin n) K₀).val * ((H_gl : Matrix (Fin n) (Fin n) K₀) * NK) := by
        rw [hmul, Matrix.mul_one]
      _ = ((H_gl⁻¹ : GL (Fin n) K₀).val * (H_gl : Matrix (Fin n) (Fin n) K₀)) * NK := by
        rw [Matrix.mul_assoc]
      _ = NK := by rw [Units.inv_mul, Matrix.one_mul]
  let c_π : K₀ˣ := Units.mk0 (algebraMap 𝒪₀ K₀ π) hπK
  have hc_mul :
      ((H_gl * GeneralLinearGroup.scalar (Fin n) c_π : GL (Fin n) K₀) :
        Matrix (Fin n) (Fin n) K₀) = M.map (algebraMap 𝒪₀ K₀) := by
    ext i j
    have hij := (congrFun (congrFun hM_eq i) j).symm
    simpa [H_gl, c_π, Algebra.smul_def, Matrix.mul_diagonal, mul_comm] using hij
  refine ⟨stdLattice 𝒪₀ K₀ n, rfl, ?_, ?_⟩
  · rw [dualLattice_stdLattice hσ_int hH,
      ← toSubmodule_scalar_smul_eq_smul π c_π rfl (stdLattice 𝒪₀ K₀ n),
      FullRankLattice.toSubmodule_lt_iff]
    refine lt_of_le_of_ne ?_ ?_
    · rw [← smul_fullRankLattice_le_iff H_gl, smul_inv_smul, ← mul_smul,
        smul_stdLattice_le_stdLattice_iff, hc_mul]
      intro i j
      exact ⟨M i j, rfl⟩
    · intro heq
      have hstab :
          H_gl * GeneralLinearGroup.scalar (Fin n) c_π ∈
            MulAction.stabilizer (GL (Fin n) K₀) (stdLattice 𝒪₀ K₀ n) := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, heq, smul_inv_smul]
      rcases (mem_stabilizer_stdLattice_iff_exists_gl.1 hstab) with ⟨w, hw⟩
      have hwM : (w : Matrix (Fin n) (Fin n) 𝒪₀) = M := by
        ext i j
        apply hinj
        have hij := congrFun (congrFun
          (congrArg (fun x : GL (Fin n) K₀ ↦ (x : Matrix (Fin n) (Fin n) K₀)) hw) i) j
        rwa [hc_mul] at hij
      have hM_unit : IsUnit M.det := by
        rw [← hwM]
        exact (GeneralLinearGroup.det w).isUnit
      rw [hM_det] at hM_unit
      exact hπ_nu (isUnit_of_mul_isUnit_right hM_unit)
  · rw [dualLattice_stdLattice hσ_int hH, FullRankLattice.toSubmodule_lt_iff]
    refine lt_of_le_of_ne ?_ ?_
    · rw [smul_stdLattice_le_stdLattice_iff, hHinv_val]
      intro i j
      exact ⟨N i j, rfl⟩
    · intro heq
      have hstab : H_gl⁻¹ ∈ MulAction.stabilizer (GL (Fin n) K₀) (stdLattice 𝒪₀ K₀ n) := heq
      rcases (mem_stabilizer_stdLattice_iff_exists_gl.1 hstab) with ⟨w, hw⟩
      have hwN : (w : Matrix (Fin n) (Fin n) 𝒪₀) = N := by
        ext i j
        apply hinj
        have hij := congrFun (congrFun
          (congrArg (fun x : GL (Fin n) K₀ ↦ (x : Matrix (Fin n) (Fin n) K₀)) hw) i) j
        rwa [hHinv_val] at hij
      have hN_unit : IsUnit N.det := by
        rw [← hwN]
        exact (GeneralLinearGroup.det w).isUnit
      have hdet_MN : M.det * N.det = π ^ n := by
        have hd := congrArg Matrix.det hMN
        simpa [Matrix.det_smul, Fintype.card_fin] using hd
      have hpow_split : π ^ n = π * π ^ (n - 1) := by
        conv_lhs => rw [← Nat.add_sub_of_le (by omega : 1 ≤ n), pow_add, pow_one]
      have huN : ↑u * N.det = π ^ (n - 1) := by
        apply mul_left_cancel₀ hπ0
        calc
          π * (↑u * N.det) = (↑u * π) * N.det := by ring
          _ = M.det * N.det := by rw [← hM_det]
          _ = π ^ n := hdet_MN
          _ = π * π ^ (n - 1) := hpow_split
      have hpow_unit : IsUnit (π ^ (n - 1)) := by
        rw [← huN]
        exact u.isUnit.mul hN_unit
      exact hπ_nu ((isUnit_pow_iff (by omega : n - 1 ≠ 0)).1 hpow_unit)

end VertexTypes

/-! ### 4. Product factor-swap automorphism and non-conjugacy across two places -/

section FactorSwap

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

/-- The **factor-swap group automorphism** `G₁ × G₂ ≃* G₁ × G₂` attached to `φ : G₁ ≃* G₂`,
sending `(g₁, g₂) ↦ (φ.symm g₂, φ g₁)`. -/
def factorSwapEquiv (φ : G₁ ≃* G₂) : G₁ × G₂ ≃* G₁ × G₂ where
  toFun p := (φ.symm p.2, φ p.1)
  invFun p := (φ.symm p.2, φ p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_mul' p q := by ext <;> simp

theorem factorSwapEquiv_def (φ : G₁ ≃* G₂) (p : G₁ × G₂) :
    factorSwapEquiv φ p = (φ.symm p.2, φ p.1) := rfl

@[simp, grind =]
theorem factorSwapEquiv_apply (φ : G₁ ≃* G₂) (g₁ : G₁) (g₂ : G₂) :
    factorSwapEquiv φ (g₁, g₂) = (φ.symm g₂, φ g₁) := rfl

@[simp]
theorem factorSwapEquiv_symm (φ : G₁ ≃* G₂) :
    (factorSwapEquiv φ).symm = factorSwapEquiv φ := rfl

@[simp]
theorem factorSwapEquiv_apply_apply (φ : G₁ ≃* G₂) (p : G₁ × G₂) :
    factorSwapEquiv φ (factorSwapEquiv φ p) = p :=
  (factorSwapEquiv φ).symm_apply_apply p

@[simp]
theorem factorSwapEquiv_refl :
    factorSwapEquiv (MulEquiv.refl G₁) = MulEquiv.prodComm := rfl

/-- Image of a product subgroup `P₁.prod P₂` under `factorSwapEquiv φ`. -/
theorem map_prod_factorSwapEquiv (φ : G₁ ≃* G₂) (P₁ : Subgroup G₁) (P₂ : Subgroup G₂) :
    (P₁.prod P₂).map (factorSwapEquiv φ).toMonoidHom =
      (P₂.map φ.symm.toMonoidHom).prod (P₁.map φ.toMonoidHom) := by
  ext ⟨x₁, x₂⟩
  simp only [Subgroup.mem_map, Subgroup.mem_prod, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, heq⟩
    rw [factorSwapEquiv_apply, Prod.mk.injEq] at heq
    exact ⟨⟨a₂, ha₂, heq.1⟩, ⟨a₁, ha₁, heq.2⟩⟩
  · rintro ⟨⟨a₂, ha₂, rfl⟩, ⟨a₁, ha₁, rfl⟩⟩
    exact ⟨(a₁, a₂), ⟨ha₁, ha₂⟩, rfl⟩

/-- Conjugating `P₁.prod P₂` by `(x₁, x₂)` conjugates each factor separately. -/
theorem map_prod_conj (P₁ : Subgroup G₁) (P₂ : Subgroup G₂) (x : G₁ × G₂) :
    (P₁.prod P₂).map (MulAut.conj x).toMonoidHom =
      (P₁.map (MulAut.conj x.1).toMonoidHom).prod (P₂.map (MulAut.conj x.2).toMonoidHom) := by
  ext ⟨y₁, y₂⟩
  simp only [Subgroup.mem_map, Subgroup.mem_prod, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, heq⟩
    exact ⟨⟨a₁, ha₁, congrArg Prod.fst heq⟩, ⟨a₂, ha₂, congrArg Prod.snd heq⟩⟩
  · rintro ⟨⟨a₁, ha₁, rfl⟩, ⟨a₂, ha₂, rfl⟩⟩
    exact ⟨(a₁, a₂), ⟨ha₁, ha₂⟩, rfl⟩

/-- Two product subgroups `A₁.prod A₂` and `B₁.prod B₂` are conjugate in `G₁ × G₂` if and only if
`A₁` is conjugate to `B₁` in `G₁` and `A₂` is conjugate to `B₂` in `G₂`. -/
theorem exists_conj_prod_eq_prod_iff (A₁ B₁ : Subgroup G₁) (A₂ B₂ : Subgroup G₂) :
    (∃ x : G₁ × G₂, (A₁.prod A₂).map (MulAut.conj x).toMonoidHom = B₁.prod B₂) ↔
      (∃ g₁ : G₁, A₁.map (MulAut.conj g₁).toMonoidHom = B₁) ∧
        (∃ g₂ : G₂, A₂.map (MulAut.conj g₂).toMonoidHom = B₂) := by
  constructor
  · rintro ⟨⟨g₁, g₂⟩, hx⟩
    rw [map_prod_conj] at hx
    refine ⟨⟨g₁, ?_⟩, ⟨g₂, ?_⟩⟩
    · ext a
      have h := Subgroup.ext_iff.1 hx (a, 1)
      simpa [Subgroup.mem_prod] using h
    · ext b
      have h := Subgroup.ext_iff.1 hx (1, b)
      simpa [Subgroup.mem_prod] using h
  · rintro ⟨⟨g₁, rfl⟩, ⟨g₂, rfl⟩⟩
    exact ⟨(g₁, g₂), map_prod_conj A₁ A₂ (g₁, g₂)⟩

/-- `P₁.prod P₂` is conjugate in `G₁ × G₂` to its `factorSwapEquiv φ`-image if and only if
`φ(P₁)` is conjugate to `P₂` in `G₂`. -/
theorem exists_conj_prod_map_factorSwapEquiv_iff (φ : G₁ ≃* G₂) (P₁ : Subgroup G₁)
    (P₂ : Subgroup G₂) :
    (∃ x : G₁ × G₂,
        (P₁.prod P₂).map (MulAut.conj x).toMonoidHom =
          (P₁.prod P₂).map (factorSwapEquiv φ).toMonoidHom) ↔
      ∃ g₂ : G₂, (P₁.map φ.toMonoidHom).map (MulAut.conj g₂).toMonoidHom = P₂ := by
  rw [map_prod_factorSwapEquiv, exists_conj_prod_eq_prod_iff]
  constructor
  · rintro ⟨-, g₂, hg₂⟩
    refine ⟨g₂⁻¹, ?_⟩
    ext x
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, inv_inv, ← hg₂,
      Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    simp [mul_assoc]
  · rintro ⟨g₂, hg₂⟩
    refine ⟨⟨φ.symm g₂, ?_⟩, ⟨g₂⁻¹, ?_⟩⟩
    · ext x
      rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply,
        Subgroup.mem_map_equiv (f := φ.symm), MulEquiv.symm_symm, ← hg₂,
        Subgroup.mem_map_equiv, MulAut.conj_symm_apply, Subgroup.mem_map_equiv]
      simp [map_mul, map_inv]
    · ext x
      rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, inv_inv, ← hg₂,
        Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
      simp [mul_assoc]

/-- If `φ(P₁)` is not conjugate to `P₂` in `G₂`, then `P₁.prod P₂` is not conjugate in `G₁ × G₂` to
`(P₁.prod P₂).map (factorSwapEquiv φ).toMonoidHom`. -/
theorem not_exists_conj_prod_map_factorSwapEquiv (φ : G₁ ≃* G₂) {P₁ : Subgroup G₁}
    {P₂ : Subgroup G₂}
    (h : ¬ ∃ g₂ : G₂, (P₁.map φ.toMonoidHom).map (MulAut.conj g₂).toMonoidHom = P₂) :
    ¬ ∃ x : G₁ × G₂,
      (P₁.prod P₂).map (MulAut.conj x).toMonoidHom =
        (P₁.prod P₂).map (factorSwapEquiv φ).toMonoidHom :=
  fun hx ↦ h ((exists_conj_prod_map_factorSwapEquiv_iff φ P₁ P₂).1 hx)

/-- At two places, if `φ : SU(σ₁, H₁) ≃* SU(σ₂, H₂)` intertwines a vertex map `Ψ` carrying a Type 1
vertex `v₁` to a Type 1 vertex `Ψ v₁`, while `P₂ = Stab_{SU(σ₂, H₂)}(v₂)` fixes no Type 1 vertex,
then `φ(Stab_{SU(σ₁, H₁)}(v₁))` is not conjugate to `P₂` in `SU(σ₂, H₂)`. -/
theorem not_exists_conj_stabilizer_specialUnitaryGroup_of_typeOne_of_typeTwo
    {𝒪₁ K₁ 𝒪₂ K₂ : Type*} [CommRing 𝒪₁] [CommRing K₁] [Algebra 𝒪₁ K₁]
    [CommRing 𝒪₂] [CommRing K₂] [Algebra 𝒪₂ K₂] {n : ℕ}
    {σ₁ : K₁ →+* K₁} {σ₂ : K₂ →+* K₂}
    (hσ₂_int : ∀ a : 𝒪₂, σ₂ (algebraMap 𝒪₂ K₂ a) ∈ Set.range (algebraMap 𝒪₂ K₂))
    {H₁ : Matrix (Fin n) (Fin n) K₁} {H₂ : Matrix (Fin n) (Fin n) K₂} (hH₂ : IsUnit H₂.det)
    (φ : specialUnitaryGroup σ₁ H₁ ≃* specialUnitaryGroup σ₂ H₂)
    (Ψ : LatticeVertex 𝒪₁ K₁ n → LatticeVertex 𝒪₂ K₂ n)
    (hΨ_eqv : ∀ (g : specialUnitaryGroup σ₁ H₁) (v : LatticeVertex 𝒪₁ K₁ n),
      Ψ (g • v) = φ g • Ψ v)
    {v₁ : LatticeVertex 𝒪₁ K₁ n} (hv₁ : IsSelfDualVertex hσ₂_int hH₂ (Ψ v₁))
    {v₂ : LatticeVertex 𝒪₂ K₂ n}
    (hP₂ : ∀ w : LatticeVertex 𝒪₂ K₂ n, IsSelfDualVertex hσ₂_int hH₂ w →
      ¬ MulAction.stabilizer (specialUnitaryGroup σ₂ H₂) v₂ ≤
        MulAction.stabilizer (specialUnitaryGroup σ₂ H₂) w) :
    ¬ ∃ g₂ : specialUnitaryGroup σ₂ H₂,
      ((MulAction.stabilizer (specialUnitaryGroup σ₁ H₁) v₁).map φ.toMonoidHom).map
        (MulAut.conj g₂).toMonoidHom =
          MulAction.stabilizer (specialUnitaryGroup σ₂ H₂) v₂ := by
  rintro ⟨g₂, hg₂⟩
  have hle₁ :
      (MulAction.stabilizer (specialUnitaryGroup σ₁ H₁) v₁).map φ.toMonoidHom ≤
        MulAction.stabilizer (specialUnitaryGroup σ₂ H₂) (Ψ v₁) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff] at hx
    rw [MulAction.mem_stabilizer_iff]
    change φ x • Ψ v₁ = Ψ v₁
    rw [← hΨ_eqv, hx]
  have hle₂ :
      MulAction.stabilizer (specialUnitaryGroup σ₂ H₂) v₂ ≤
        MulAction.stabilizer (specialUnitaryGroup σ₂ H₂) (g₂ • Ψ v₁) := by
    rw [← hg₂, stabilizer_vertex_smul]
    exact Subgroup.map_mono hle₁
  have htype₁ : IsSelfDualVertex hσ₂_int hH₂ (g₂ • Ψ v₁) :=
    (isSelfDualVertex_smul_iff_of_mem_unitaryGroup hσ₂_int hH₂ g₂.property.1).2 hv₁
  exact hP₂ (g₂ • Ψ v₁) htype₁ hle₂

/-- Factor-swap non-conjugacy for product stabilizers `P₁ × P₂ ≤ SU(σ₁, H₁) × SU(σ₂, H₂)` when
`Ψ v₁` is Type 1 and `P₂` fixes no Type 1 vertex. -/
theorem not_exists_conj_prod_stabilizer_specialUnitaryGroup_factorSwap
    {𝒪₁ K₁ 𝒪₂ K₂ : Type*} [CommRing 𝒪₁] [CommRing K₁] [Algebra 𝒪₁ K₁]
    [CommRing 𝒪₂] [CommRing K₂] [Algebra 𝒪₂ K₂] {n : ℕ}
    {σ₁ : K₁ →+* K₁} {σ₂ : K₂ →+* K₂}
    (hσ₂_int : ∀ a : 𝒪₂, σ₂ (algebraMap 𝒪₂ K₂ a) ∈ Set.range (algebraMap 𝒪₂ K₂))
    {H₁ : Matrix (Fin n) (Fin n) K₁} {H₂ : Matrix (Fin n) (Fin n) K₂} (hH₂ : IsUnit H₂.det)
    (φ : specialUnitaryGroup σ₁ H₁ ≃* specialUnitaryGroup σ₂ H₂)
    (Ψ : LatticeVertex 𝒪₁ K₁ n → LatticeVertex 𝒪₂ K₂ n)
    (hΨ_eqv : ∀ (g : specialUnitaryGroup σ₁ H₁) (v : LatticeVertex 𝒪₁ K₁ n),
      Ψ (g • v) = φ g • Ψ v)
    {v₁ : LatticeVertex 𝒪₁ K₁ n} (hv₁ : IsSelfDualVertex hσ₂_int hH₂ (Ψ v₁))
    {v₂ : LatticeVertex 𝒪₂ K₂ n}
    (hP₂ : ∀ w : LatticeVertex 𝒪₂ K₂ n, IsSelfDualVertex hσ₂_int hH₂ w →
      ¬ MulAction.stabilizer (specialUnitaryGroup σ₂ H₂) v₂ ≤
        MulAction.stabilizer (specialUnitaryGroup σ₂ H₂) w) :
    let P₁ := MulAction.stabilizer (specialUnitaryGroup σ₁ H₁) v₁
    let P₂ := MulAction.stabilizer (specialUnitaryGroup σ₂ H₂) v₂
    ¬ ∃ x : specialUnitaryGroup σ₁ H₁ × specialUnitaryGroup σ₂ H₂,
      (P₁.prod P₂).map (MulAut.conj x).toMonoidHom =
        (P₁.prod P₂).map (factorSwapEquiv φ).toMonoidHom :=
  not_exists_conj_prod_map_factorSwapEquiv φ
    (not_exists_conj_stabilizer_specialUnitaryGroup_of_typeOne_of_typeTwo hσ₂_int hH₂ φ Ψ hΨ_eqv
      hv₁ hP₂)

/-- Sharp specialization when `v₂` is a Type 2 vertex at an irreducible prime `π₂ : 𝒪₂` and is the
unique vertex fixed by `Stab_{SU(σ₂, H₂)}(v₂)`: `P₁ × P₂` is not conjugate to its factor-swapped
subgroup in `SU(σ₁, H₁) × SU(σ₂, H₂)`. -/
theorem not_exists_conj_prod_stabilizer_specialUnitaryGroup_factorSwap_of_unique_fixed
    {𝒪₁ K₁ 𝒪₂ K₂ : Type*} [CommRing 𝒪₁] [CommRing K₁] [Algebra 𝒪₁ K₁]
    [CommRing 𝒪₂] [Field K₂] [Algebra 𝒪₂ K₂] [IsFractionRing 𝒪₂ K₂] {n : ℕ}
    {σ₁ : K₁ →+* K₁} {σ₂ : K₂ →+* K₂}
    (hσ₂_int : ∀ a : 𝒪₂, σ₂ (algebraMap 𝒪₂ K₂ a) ∈ Set.range (algebraMap 𝒪₂ K₂))
    {H₁ : Matrix (Fin n) (Fin n) K₁} {H₂ : Matrix (Fin n) (Fin n) K₂} (hH₂ : IsUnit H₂.det)
    {π₂ : 𝒪₂} (hπ₂ : Irreducible π₂)
    (φ : specialUnitaryGroup σ₁ H₁ ≃* specialUnitaryGroup σ₂ H₂)
    (Ψ : LatticeVertex 𝒪₁ K₁ n → LatticeVertex 𝒪₂ K₂ n)
    (hΨ_eqv : ∀ (g : specialUnitaryGroup σ₁ H₁) (v : LatticeVertex 𝒪₁ K₁ n),
      Ψ (g • v) = φ g • Ψ v)
    {v₁ : LatticeVertex 𝒪₁ K₁ n} (hv₁ : IsSelfDualVertex hσ₂_int hH₂ (Ψ v₁))
    {v₂ : LatticeVertex 𝒪₂ K₂ n} (hv₂ : IsStrictSubdualVertex hσ₂_int hH₂ π₂ v₂)
    (huniq : ∀ w : LatticeVertex 𝒪₂ K₂ n,
      MulAction.stabilizer (specialUnitaryGroup σ₂ H₂) v₂ ≤
        MulAction.stabilizer (specialUnitaryGroup σ₂ H₂) w → w = v₂) :
    let P₁ := MulAction.stabilizer (specialUnitaryGroup σ₁ H₁) v₁
    let P₂ := MulAction.stabilizer (specialUnitaryGroup σ₂ H₂) v₂
    ¬ ∃ x : specialUnitaryGroup σ₁ H₁ × specialUnitaryGroup σ₂ H₂,
      (P₁.prod P₂).map (MulAut.conj x).toMonoidHom =
        (P₁.prod P₂).map (factorSwapEquiv φ).toMonoidHom := by
  refine not_exists_conj_prod_stabilizer_specialUnitaryGroup_factorSwap hσ₂_int hH₂ φ Ψ hΨ_eqv hv₁
    fun w hw hle ↦ ?_
  have hw_eq := huniq w hle
  subst hw_eq
  exact not_isSelfDualVertex_and_isStrictSubdualVertex hσ₂_int hH₂ hπ₂ hw hv₂

end FactorSwap

/-! ### 5. Concrete `[Nontrivial]` witnesses over `(ℤ, ℚ)` at `n = 3, π = 3` -/

section Witnesses

private theorem irreducible_three_int : Irreducible (3 : ℤ) :=
  (Int.prime_iff_natAbs_prime.2 (by decide)).irreducible

/-- Over `(ℤ, ℚ)` at `n = 3` and `π = 3` with `σ = id` and `H₁ = 1`, `[ℤ³]` is a Type 1 vertex and
not a Type 2 vertex. -/
theorem isSelfDualVertex_stdLattice_intRat_three_one :
    let H₁ : Matrix (Fin 3) (Fin 3) ℚ := 1
    have hH₁ : IsUnit H₁.det := by simp [H₁]
    IsSelfDualVertex (σ := RingHom.id ℚ) (fun a : ℤ ↦ ⟨a, rfl⟩) hH₁
        (LatticeVertex.mk (stdLattice ℤ ℚ 3)) ∧
      ¬ IsStrictSubdualVertex (σ := RingHom.id ℚ) (fun a : ℤ ↦ ⟨a, rfl⟩) hH₁ (3 : ℤ)
        (LatticeVertex.mk (stdLattice ℤ ℚ 3)) := by
  intro H₁ hH₁
  have h1 :
      IsSelfDualVertex (σ := RingHom.id ℚ) (fun a : ℤ ↦ ⟨a, rfl⟩) hH₁
        (LatticeVertex.mk (stdLattice ℤ ℚ 3)) :=
    isSelfDualVertex_stdLattice_of_exists_gl (σ := RingHom.id ℚ) (fun a : ℤ ↦ ⟨a, rfl⟩) hH₁
      ⟨1, by rw [map_one]; rfl⟩
  exact ⟨h1, not_isSelfDualVertex_and_isStrictSubdualVertex (σ := RingHom.id ℚ)
    (fun a : ℤ ↦ ⟨a, rfl⟩) hH₁ irreducible_three_int h1⟩

/-- Over `(ℤ, ℚ)` at `n = 3` and `π = 3` with `σ = id` and `H₂ = diag(1, 1/3, 1/3)`, `[ℤ³]` is a
Type 2 vertex relative to `3` and not a Type 1 vertex. -/
theorem isStrictSubdualVertex_stdLattice_intRat_three_diag :
    let H₂ : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![(1 : ℚ), 1 / 3, 1 / 3]
    have hH₂ : IsUnit H₂.det := by norm_num [H₂, Matrix.det_diagonal, Fin.prod_univ_three]
    IsStrictSubdualVertex (σ := RingHom.id ℚ) (fun a : ℤ ↦ ⟨a, rfl⟩) hH₂ (3 : ℤ)
        (LatticeVertex.mk (stdLattice ℤ ℚ 3)) ∧
      ¬ IsSelfDualVertex (σ := RingHom.id ℚ) (fun a : ℤ ↦ ⟨a, rfl⟩) hH₂
        (LatticeVertex.mk (stdLattice ℤ ℚ 3)) := by
  intro H₂ hH₂
  let M : Matrix (Fin 3) (Fin 3) ℤ := Matrix.diagonal ![(3 : ℤ), 1, 1]
  have hM_eq : M.map (algebraMap ℤ ℚ) = algebraMap ℤ ℚ (3 : ℤ) • H₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [M, H₂, Matrix.diagonal]
  have hM_det : M.det = ↑(1 : ℤˣ) * (3 : ℤ) := by
    simp [M, Matrix.det_diagonal, Fin.prod_univ_three]
  have h2 :
      IsStrictSubdualVertex (σ := RingHom.id ℚ) (fun a : ℤ ↦ ⟨a, rfl⟩) hH₂ (3 : ℤ)
        (LatticeVertex.mk (stdLattice ℤ ℚ 3)) :=
    isStrictSubdualVertex_stdLattice_of_scaled_det_eq_unit_mul (σ := RingHom.id ℚ)
      (fun a : ℤ ↦ ⟨a, rfl⟩) (by decide) (by decide) irreducible_three_int.not_isUnit 1 hM_eq
      hM_det hH₂
  exact ⟨h2, fun h1 ↦
    not_isSelfDualVertex_and_isStrictSubdualVertex (σ := RingHom.id ℚ) (fun a : ℤ ↦ ⟨a, rfl⟩) hH₂
      irreducible_three_int h1 h2⟩

private def halfTurnFinThreeRat :
    specialUnitaryGroup (RingHom.id ℚ) (1 : Matrix (Fin 3) (Fin 3) ℚ) :=
  ⟨⟨Matrix.diagonal ![(-1 : ℚ), -1, 1], Matrix.diagonal ![(-1 : ℚ), -1, 1], by
      rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> norm_num, by
      rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> norm_num⟩, by
    refine ⟨?_, ?_⟩
    · change ((Matrix.diagonal ![(-1 : ℚ), -1, 1]).map (RingHom.id ℚ))ᵀ * 1 *
        Matrix.diagonal ![(-1 : ℚ), -1, 1] = 1
      have hmap :
          (Matrix.diagonal ![(-1 : ℚ), -1, 1]).map (RingHom.id ℚ) =
            Matrix.diagonal ![(-1 : ℚ), -1, 1] := rfl
      rw [hmap, Matrix.diagonal_transpose, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
    · simp [Matrix.det_diagonal, Fin.prod_univ_three]⟩

/-- `specialUnitaryGroup (RingHom.id ℚ) (1 : Matrix (Fin 3) (Fin 3) ℚ)` (`SO(3, ℚ)`) is
`[Nontrivial]`. -/
instance instNontrivialSpecialUnitaryGroupIntRatThreeOne :
    Nontrivial (specialUnitaryGroup (RingHom.id ℚ) (1 : Matrix (Fin 3) (Fin 3) ℚ)) := by
  refine ⟨⟨halfTurnFinThreeRat, 1, ?_⟩⟩
  intro h
  have h00 := congrFun (congrFun (congrArg (fun x ↦ (x.val : Matrix (Fin 3) (Fin 3) ℚ)) h) 0) 0
  norm_num [halfTurnFinThreeRat] at h00

/-- Positive and negative `[Nontrivial]` witnesses for `factorSwapEquiv` conjugacy on
`SO(3, ℚ) × SO(3, ℚ)`. -/
theorem exists_conj_and_not_conj_factorSwapEquiv_specialUnitaryGroup :
    let G := specialUnitaryGroup (RingHom.id ℚ) (1 : Matrix (Fin 3) (Fin 3) ℚ)
    let φ := MulEquiv.refl G
    (∃ P₁ P₂ : Subgroup G, P₁ ≠ ⊥ ∧
      ∃ x : G × G,
        (P₁.prod P₂).map (MulAut.conj x).toMonoidHom =
          (P₁.prod P₂).map (factorSwapEquiv φ).toMonoidHom) ∧
      (∃ P₁ P₂ : Subgroup G, P₁ ≠ ⊥ ∧
        ¬ ∃ x : G × G,
          (P₁.prod P₂).map (MulAut.conj x).toMonoidHom =
            (P₁.prod P₂).map (factorSwapEquiv φ).toMonoidHom) := by
  intro G φ
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have htop : (⊤ : Subgroup G) ≠ ⊥ := by
    intro h
    exact hg (Subgroup.mem_bot.1 (h ▸ Subgroup.mem_top g))
  refine ⟨⟨⊤, ⊤, htop, ?_⟩, ⟨⊤, ⊥, htop, ?_⟩⟩
  · rw [exists_conj_prod_map_factorSwapEquiv_iff]
    refine ⟨1, ?_⟩
    ext x
    simp [φ]
  · refine not_exists_conj_prod_map_factorSwapEquiv φ ?_
    rintro ⟨g₂, hg₂⟩
    have hmem : (1 : G) = g := by
      have hg_in : g ∈ ((⊤ : Subgroup G).map φ.toMonoidHom).map (MulAut.conj g₂).toMonoidHom := by
        simp [φ]
      rw [hg₂, Subgroup.mem_bot] at hg_in
      exact hg_in.symm
    exact hg hmem.symm

end Witnesses

end BruhatTits
