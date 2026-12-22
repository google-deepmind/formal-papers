module

public import PaperLib.Algebra.Bialgebra.SweedlerFour
public import PaperLib.RingTheory.TensorProduct.YangBaxter
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

import TauCeti.Algebra.HopfAlgebra.InverseAntipode

/-!
# Quasitriangular Hopf Algebras, Quantum Yang–Baxter Operators, and Drinfeld Elements

Over a commutative semiring $R$ and an $R$-Hopf algebra $H$ with antipode $S$, this module develops
Drinfeld's theory of quasitriangular and triangular Hopf algebras, Quantum Yang–Baxter operators,
and Drinfeld elements:
1. **Universal $R$-matrices and Drinfeld elements**: `IsUniversalRMatrix`, `IsTriangularRMatrix`,
   `drinfeldElem` ($a \otimes b \mapsto S(b)a$), and `drinfeldInvElem` ($bS^2(a)$).
2. **Counit and antipode laws**: left/right counitality, $(S \otimes \mathrm{id})(\mathcal{R}) =
   \mathcal{R}^{-1}$, $(\mathrm{id} \otimes S)(\mathcal{R}^{-1}) = \mathcal{R}$, and $S \otimes S$
   invariance.
3. **Quantum Yang–Baxter and braid operators**: $\mathcal{R}_{12}\mathcal{R}_{13}\mathcal{R}_{23} =
   \mathcal{R}_{23}\mathcal{R}_{13}\mathcal{R}_{12}$, `rMatrixConjAlgEquiv` (`IsYangBaxter`), and
   $\tau_{H, H} \circ \mathrm{Ad}(\mathcal{R})$ (`IsBraided`).
4. **Drinfeld unit and antipode bijectivity**: `drinfeldUnit`, $S^2(h) = uhu^{-1}$, and bijectivity
   of $S$.
5. **Triangular specialization and witnesses**: cocommutative $1 \otimes 1$, Sweedler's $H_4(R)$
   $R$-matrix $\mathcal{R}_0$ ($u(\mathcal{R}_0) = g$), and non-vacuity / separation witnesses.

## Main declarations

- `HopfAlgebra.IsUniversalRMatrix`, `HopfAlgebra.IsTriangularRMatrix`, `HopfAlgebra.drinfeldElem`,
  `HopfAlgebra.drinfeldInvElem`, `HopfAlgebra.drinfeldUnit`.
- `HopfAlgebra.lid_counit_rTensor`, `HopfAlgebra.rid_counit_lTensor`,
  `HopfAlgebra.antipode_rTensor`, `HopfAlgebra.antipode_lTensor_inv`,
  `HopfAlgebra.map_antipode_antipode`, `HopfAlgebra.include12_mul_include13_mul_include23`,
  `HopfAlgebra.rMatrixConjAlgEquiv`, `HopfAlgebra.isBraided_comm_comp_rMatrixConjAlgEquiv`.
- `HopfAlgebra.antipode_antipode_eq_conj_drinfeldUnit`,
  `HopfAlgebra.bijective_antipode_of_isUniversalRMatrix`,
  `HopfAlgebra.SweedlerFour.universalRMatrix`,
  `HopfAlgebra.exists_isUniversalRMatrix_and_not_isTriangularRMatrix`.
-/

@[expose] public section
open Coalgebra TensorProduct
open PaperLib.Algebra.TensorProduct
  (includeFirst include12 include13 include23
   include12_tmul include13_tmul include23_tmul includeThird includeThird_apply
   commute_include12_includeThird commute_includeFirst_include23 commute_include13_includeSecond)
namespace HopfAlgebra

/-! ### 1. Universal $R$-matrices, triangularity, and Drinfeld elements -/

/-- A universal $R$-matrix (quasitriangular structure) on an $R$-Hopf algebra $H$. -/
class IsUniversalRMatrix (R : Type*) {H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
    (𝓡 : (H ⊗[R] H)ˣ) : Prop where
  /-- Almost-cocommutativity: $\tau_{H, H}(\Delta(h))\mathcal{R} = \mathcal{R}\Delta(h)$. -/
  comm_comul_mul : ∀ h : H, Algebra.TensorProduct.comm R H H (comul h) * (𝓡 : H ⊗[R] H) =
    (𝓡 : H ⊗[R] H) * comul h
  /-- First hexagon axiom in $H \otimes_R (H \otimes_R H)$ ($\mathcal{R}_{13}\mathcal{R}_{23}$). -/
  assoc_comul_rTensor : TensorProduct.assoc R H H H ((comul (R := R)).rTensor H (𝓡 : H ⊗[R] H)) =
    include13 H (𝓡 : H ⊗[R] H) *
      include23 H (𝓡 : H ⊗[R] H)
  /-- Second hexagon axiom in $H \otimes_R (H \otimes_R H)$ ($\mathcal{R}_{13}\mathcal{R}_{12}$). -/
  comul_lTensor : (comul (R := R)).lTensor H (𝓡 : H ⊗[R] H) =
    include13 H (𝓡 : H ⊗[R] H) *
      include12 H (𝓡 : H ⊗[R] H)

/-- A triangular universal $R$-matrix ($\tau_{H, H}(\mathcal{R})\mathcal{R} = 1$). -/
class IsTriangularRMatrix (R : Type*) {H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
    (𝓡 : (H ⊗[R] H)ˣ) : Prop extends IsUniversalRMatrix R 𝓡 where
  /-- Triangularity: $\tau_{H, H}(\mathcal{R}) \cdot \mathcal{R} = 1$ in $H \otimes_R H$. -/
  comm_mul_self : Algebra.TensorProduct.comm R H H (𝓡 : H ⊗[R] H) * (𝓡 : H ⊗[R] H) = 1

/-- Basis-free $R$-linear contraction $H \otimes_R H \to H$ sending $a \otimes b \mapsto S(b)a$. -/
def drinfeldElemMap (R H : Type*) [CommSemiring R] [Semiring H] [HopfAlgebra R H] :
    H ⊗[R] H →ₗ[R] H := (LinearMap.mul' R H).comp
  ((TensorProduct.comm R H H).toLinearMap.comp (TensorProduct.map LinearMap.id (antipode R)))

/-- Basis-free $R$-linear map $H \otimes_R H \to H$ sending $a \otimes b \mapsto b S^2(a)$. -/
def drinfeldInvElemMap (R H : Type*) [CommSemiring R] [Semiring H] [HopfAlgebra R H] :
    H ⊗[R] H →ₗ[R] H := (LinearMap.mul' R H).comp ((TensorProduct.comm R H H).toLinearMap.comp
  (TensorProduct.map (antipode R ∘ₗ antipode R) LinearMap.id))

/-- The Drinfeld element $u(\mathcal{R}) = \sum_i S(b_i)a_i \in H$ of $\mathcal{R}$. -/
def drinfeldElem (R : Type*) {H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
    (𝓡 : (H ⊗[R] H)ˣ) : H := drinfeldElemMap R H (𝓡 : H ⊗[R] H)

/-- The companion element $v(\mathcal{R}) = \sum_i b_i S^2(a_i) \in H$ of $\mathcal{R}$. -/
def drinfeldInvElem (R : Type*) {H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
    (𝓡 : (H ⊗[R] H)ˣ) : H := drinfeldInvElemMap R H (𝓡 : H ⊗[R] H)

section BasicAPI
variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
/-- Equational characterization of `HopfAlgebra.IsUniversalRMatrix`. -/
@[grind =] theorem isUniversalRMatrix_iff (𝓡 : (H ⊗[R] H)ˣ) : IsUniversalRMatrix R 𝓡 ↔
    (∀ h : H, Algebra.TensorProduct.comm R H H (comul h) * (𝓡 : H ⊗[R] H) =
      (𝓡 : H ⊗[R] H) * comul h) ∧
    TensorProduct.assoc R H H H ((comul (R := R)).rTensor H (𝓡 : H ⊗[R] H)) =
      include13 H (𝓡 : H ⊗[R] H) *
        include23 H (𝓡 : H ⊗[R] H) ∧
    (comul (R := R)).lTensor H (𝓡 : H ⊗[R] H) = include13 H (𝓡 : H ⊗[R] H) *
      include12 H (𝓡 : H ⊗[R] H) :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Conjugation form: $\tau_{H, H}(\Delta(h)) = \mathcal{R}\Delta(h)\mathcal{R}^{-1}$. -/
theorem comm_comul_eq_conj (𝓡 : (H ⊗[R] H)ˣ) [IsUniversalRMatrix R 𝓡] (h : H) :
    Algebra.TensorProduct.comm R H H (comul h) = (𝓡 : H ⊗[R] H) * comul h * (↑𝓡⁻¹ : H ⊗[R] H) := by
  rw [← IsUniversalRMatrix.comm_comul_mul (R := R) (𝓡 := 𝓡) h, mul_assoc, Units.mul_inv, mul_one]

/-- Equational characterization of `HopfAlgebra.IsTriangularRMatrix`. -/
@[grind =] theorem isTriangularRMatrix_iff (𝓡 : (H ⊗[R] H)ˣ) : IsTriangularRMatrix R 𝓡 ↔
    IsUniversalRMatrix R 𝓡 ∧ Algebra.TensorProduct.comm R H H (𝓡 : H ⊗[R] H) * (𝓡 : H ⊗[R] H) = 1 :=
  ⟨fun h ↦ ⟨h.toIsUniversalRMatrix, h.comm_mul_self⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsUniversalRMatrix := h₁, comm_mul_self := h₂ }⟩

/-- Equational unfolding of `HopfAlgebra.drinfeldElemMap`. -/
theorem drinfeldElemMap_def : drinfeldElemMap R H = (LinearMap.mul' R H).comp
    ((TensorProduct.comm R H H).toLinearMap.comp (TensorProduct.map LinearMap.id (antipode R))) :=
  rfl

/-- Pure-tensor action of `HopfAlgebra.drinfeldElemMap`: $a \otimes b \mapsto S(b)a$. -/
@[simp, grind =] theorem drinfeldElemMap_tmul (a b : H) :
    drinfeldElemMap R H (a ⊗ₜ[R] b) = antipode R b * a := rfl

/-- Equational unfolding of `HopfAlgebra.drinfeldInvElemMap`. -/
theorem drinfeldInvElemMap_def : drinfeldInvElemMap R H = (LinearMap.mul' R H).comp
    ((TensorProduct.comm R H H).toLinearMap.comp
      (TensorProduct.map (antipode R ∘ₗ antipode R) LinearMap.id)) := rfl

/-- Pure-tensor action of `HopfAlgebra.drinfeldInvElemMap`: $a \otimes b \mapsto b S^2(a)$. -/
@[simp, grind =] theorem drinfeldInvElemMap_tmul (a b : H) :
    drinfeldInvElemMap R H (a ⊗ₜ[R] b) = b * antipode R (antipode R a) := rfl

/-- Equational unfolding of `HopfAlgebra.drinfeldElem`. -/
theorem drinfeldElem_def (𝓡 : (H ⊗[R] H)ˣ) : drinfeldElem R 𝓡 = drinfeldElemMap R H 𝓡 := rfl

/-- Equational unfolding of `HopfAlgebra.drinfeldInvElem`. -/
theorem drinfeldInvElem_def (𝓡 : (H ⊗[R] H)ˣ) : drinfeldInvElem R 𝓡 = drinfeldInvElemMap R H 𝓡 :=
  rfl
end BasicAPI

/-! ### 2. Counit and antipode laws for universal $R$-matrices -/

section CounitAndAntipode
private def counitLeftAlgHom (R H : Type*) [CommSemiring R] [Semiring H] [HopfAlgebra R H] :
    H ⊗[R] (H ⊗[R] H) →ₐ[R] H ⊗[R] H := (Algebra.TensorProduct.lid R (H ⊗[R] H)).toAlgHom.comp
  (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R H) (AlgHom.id R (H ⊗[R] H)))

private def counitRightAlgHom (R H : Type*) [CommSemiring R] [Semiring H] [HopfAlgebra R H] :
    H ⊗[R] (H ⊗[R] H) →ₐ[R] H ⊗[R] H :=
  (Algebra.TensorProduct.map (AlgHom.id R H) (Algebra.TensorProduct.rid R R H).toAlgHom).comp
    (Algebra.TensorProduct.map (AlgHom.id R H)
      (Algebra.TensorProduct.map (AlgHom.id R H) (Bialgebra.counitAlgHom R H)))

private def sMulLeftMap (R H : Type*) [CommSemiring R] [Semiring H] [HopfAlgebra R H] :
    H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] H :=
  ((LinearMap.mul' R H).rTensor H).comp ((TensorProduct.assoc R H H H).symm.toLinearMap.comp
    (TensorProduct.map (antipode R) LinearMap.id))

private def sMulRightMap (R H : Type*) [CommSemiring R] [Semiring H] [HopfAlgebra R H] :
    H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] H := TensorProduct.map (antipode R)
  ((LinearMap.mul' R H).comp (TensorProduct.map LinearMap.id (antipode R)))

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
private lemma sMulLeftMap_tmul (x y z : H) :
    sMulLeftMap R H (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = (antipode R x * y) ⊗ₜ[R] z := rfl

private lemma sMulRightMap_tmul (x y z : H) :
    sMulRightMap R H (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = antipode R x ⊗ₜ[R] (y * antipode R z) := rfl

private lemma assoc_comul_tmul (p q : H) : TensorProduct.assoc R H H H (comul (R := R) p ⊗ₜ[R] q) =
    include12 H (comul (R := R) p) *
      includeThird R H H q :=
  TensorProduct.inductionOn (comul (R := R) p) (fun _ _ ↦ by simp)
    (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, add_mul, hx, hy])

private lemma rTensor_contract {M : Type*} [AddCommMonoid M] [Module R M]
    (Φ : H ⊗[R] (H ⊗[R] H) →ₗ[R] M) (ψ : H ⊗[R] H →ₗ[R] H) (τ : H → H → M)
    (hadd : ∀ u₁ u₂ b, τ (u₁ + u₂) b = τ u₁ b + τ u₂ b)
    (htmul : ∀ p q b, Φ (p ⊗ₜ[R] (q ⊗ₜ[R] b)) = τ (ψ (p ⊗ₜ[R] q)) b) (a b : H) :
    Φ (TensorProduct.assoc R H H H (comul (R := R) a ⊗ₜ[R] b)) = τ (ψ (comul (R := R) a)) b :=
  TensorProduct.inductionOn (comul (R := R) a) (fun p q ↦ htmul p q b)
    (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hadd, hx, hy])

private lemma lTensor_contract {M : Type*} [AddCommMonoid M] [Module R M]
    (Φ : H ⊗[R] (H ⊗[R] H) →ₗ[R] M) (ψ : H ⊗[R] H →ₗ[R] H) (τ : H → H → M)
    (hadd : ∀ a v₁ v₂, τ a (v₁ + v₂) = τ a v₁ + τ a v₂)
    (htmul : ∀ a p q, Φ (a ⊗ₜ[R] (p ⊗ₜ[R] q)) = τ a (ψ (p ⊗ₜ[R] q))) (a b : H) :
    Φ (a ⊗ₜ[R] comul (R := R) b) = τ a (ψ (comul (R := R) b)) :=
  TensorProduct.inductionOn (comul (R := R) b) (fun p q ↦ htmul a p q)
    (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hadd, hx, hy])

private lemma include_bilin {M : Type*} [Semiring M] [Module R M] (Φ : H ⊗[R] (H ⊗[R] H) →ₗ[R] M)
    (ι₁ ι₂ : H ⊗[R] H →ₐ[R] H ⊗[R] (H ⊗[R] H)) (L₁ L₂ : H ⊗[R] H →ₗ[R] M)
    (ht : ∀ a b c d, Φ (ι₁ (a ⊗ₜ[R] b) * ι₂ (c ⊗ₜ[R] d)) = L₁ (a ⊗ₜ[R] b) * L₂ (c ⊗ₜ[R] d))
    (z₁ z₂ : H ⊗[R] H) : Φ (ι₁ z₁ * ι₂ z₂) = L₁ z₁ * L₂ z₂ :=
  TensorProduct.inductionOn z₁ (fun a b ↦ TensorProduct.inductionOn z₂ (fun c d ↦ ht a b c d)
    fun _ _ hx hy ↦ by rw [map_add, mul_add, map_add, map_add, mul_add, hx, hy])
    fun _ _ hx hy ↦ by rw [map_add, add_mul, map_add, map_add, add_mul, hx, hy]

variable (𝓡 : (H ⊗[R] H)ˣ) [IsUniversalRMatrix R 𝓡]

/-- Left counitality: $\mathrm{lid}_{R, H}((\varepsilon \otimes \mathrm{id})(\mathcal{R})) = 1$. -/
@[simp] theorem lid_counit_rTensor :
    TensorProduct.lid R H ((Coalgebra.counit (R := R)).rTensor H (𝓡 : H ⊗[R] H)) = 1 := by
  set e₁ : H := TensorProduct.lid R H ((counit (R := R)).rTensor H (𝓡 : H ⊗[R] H))
  have hL (z : H ⊗[R] H) :
      counitLeftAlgHom R H (TensorProduct.assoc R H H H ((comul (R := R)).rTensor H z)) = z :=
    TensorProduct.inductionOn z (fun a b ↦ by
      change (counitLeftAlgHom R H).toLinearMap (TensorProduct.assoc R H H H (comul a ⊗ₜ[R] b)) = _
      rw [rTensor_contract (counitLeftAlgHom R H).toLinearMap
        ((TensorProduct.lid R H).toLinearMap ∘ₗ (counit (R := R)).rTensor H) (· ⊗ₜ[R] ·)
        (fun _ _ _ ↦ add_tmul _ _ _) (fun _ _ _ ↦ rfl), LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul,
          one_smul])
      fun _ _ hx hy ↦ by simp only [map_add, hx, hy]
  have h13 (z : H ⊗[R] H) : counitLeftAlgHom R H (include13 H z) =
      1 ⊗ₜ[R] TensorProduct.lid R H ((counit (R := R)).rTensor H z) :=
    TensorProduct.inductionOn z (fun a b ↦ by
      change counit (R := R) a • ((1 : H) ⊗ₜ[R] b) = 1 ⊗ₜ[R] (counit (R := R) a • b)
      rw [tmul_smul]) fun _ _ hx hy ↦ by simp only [map_add, tmul_add, hx, hy]
  have h23 (z : H ⊗[R] H) : counitLeftAlgHom R H (include23 H z) = z :=
    TensorProduct.inductionOn z (fun a b ↦ by
      change counit (R := R) (1 : H) • (a ⊗ₜ[R] b) = a ⊗ₜ[R] b; rw [Bialgebra.counit_one, one_smul])
      fun _ _ hx hy ↦ by simp only [map_add, hx, hy]
  have hhex := congrArg (counitLeftAlgHom R H)
    (IsUniversalRMatrix.assoc_comul_rTensor (R := R) (𝓡 := 𝓡))
  rw [hL, map_mul, h13, h23] at hhex
  have hmul : (1 : H) ⊗ₜ[R] e₁ = 1 := by
    rw [← mul_one ((1 : H) ⊗ₜ[R] e₁), ← Units.mul_inv 𝓡, ← mul_assoc, ← hhex, Units.mul_inv]
  simpa only [Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, Bialgebra.counit_one,
    TensorProduct.lid_tmul, one_smul] using
    congrArg (fun w : H ⊗[R] H ↦ TensorProduct.lid R H ((counit (R := R)).rTensor H w)) hmul

/-- Right counitality: $\mathrm{rid}_{R, H}((\mathrm{id} \otimes \varepsilon)(\mathcal{R})) = 1$. -/
@[simp] theorem rid_counit_lTensor :
    TensorProduct.rid R H ((Coalgebra.counit (R := R)).lTensor H (𝓡 : H ⊗[R] H)) = 1 := by
  set e₂ : H := TensorProduct.rid R H ((counit (R := R)).lTensor H (𝓡 : H ⊗[R] H))
  have hR (z : H ⊗[R] H) : counitRightAlgHom R H ((comul (R := R)).lTensor H z) = z :=
    TensorProduct.inductionOn z (fun a b ↦ by
      change (counitRightAlgHom R H).toLinearMap (a ⊗ₜ[R] comul b) = a ⊗ₜ[R] b
      rw [lTensor_contract (counitRightAlgHom R H).toLinearMap
        ((TensorProduct.rid R H).toLinearMap ∘ₗ (counit (R := R)).lTensor H) (· ⊗ₜ[R] ·)
        (fun _ _ _ ↦ tmul_add _ _ _) (fun _ _ _ ↦ rfl), LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul,
          one_smul])
      fun _ _ hx hy ↦ by simp only [map_add, hx, hy]
  have h13 (z : H ⊗[R] H) : counitRightAlgHom R H (include13 H z) =
      TensorProduct.rid R H ((counit (R := R)).lTensor H z) ⊗ₜ[R] 1 :=
    TensorProduct.inductionOn z (fun a b ↦ by
      change a ⊗ₜ[R] (counit (R := R) b • (1 : H)) = (counit (R := R) b • a) ⊗ₜ[R] 1
      rw [tmul_smul, smul_tmul']) fun _ _ hx hy ↦ by simp only [map_add, add_tmul, hx, hy]
  have h12 (z : H ⊗[R] H) : counitRightAlgHom R H (include12 H z) = z :=
    TensorProduct.inductionOn z (fun a b ↦ by
      change a ⊗ₜ[R] (counit (R := R) (1 : H) • b) = a ⊗ₜ[R] b; rw [Bialgebra.counit_one, one_smul])
      fun _ _ hx hy ↦ by simp only [map_add, hx, hy]
  have hhex := congrArg (counitRightAlgHom R H) (IsUniversalRMatrix.comul_lTensor (R := R) (𝓡 := 𝓡))
  rw [hR, map_mul, h13, h12] at hhex
  have hmul : e₂ ⊗ₜ[R] (1 : H) = 1 := by
    rw [← mul_one (e₂ ⊗ₜ[R] (1 : H)), ← Units.mul_inv 𝓡, ← mul_assoc, ← hhex, Units.mul_inv]
  simpa only [Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul, Bialgebra.counit_one,
    TensorProduct.rid_tmul, one_smul] using
    congrArg (fun w : H ⊗[R] H ↦ TensorProduct.rid R H ((counit (R := R)).lTensor H w)) hmul

/-- First antipode law: $(S \otimes \mathrm{id}_H)(\mathcal{R}) = \mathcal{R}^{-1}$. -/
@[simp] theorem antipode_rTensor : (antipode R).rTensor H (𝓡 : H ⊗[R] H) = (↑𝓡⁻¹ : H ⊗[R] H) := by
  have hLHS (z : H ⊗[R] H) :
      sMulLeftMap R H (TensorProduct.assoc R H H H ((comul (R := R)).rTensor H z)) =
        1 ⊗ₜ[R] TensorProduct.lid R H ((counit (R := R)).rTensor H z) :=
    TensorProduct.inductionOn z (fun a b ↦ by
      change sMulLeftMap R H (TensorProduct.assoc R H H H (comul a ⊗ₜ[R] b)) =
        1 ⊗ₜ[R] (counit (R := R) a • b)
      rw [rTensor_contract (sMulLeftMap R H) (LinearMap.mul' R H ∘ₗ (antipode R).rTensor H)
        (· ⊗ₜ[R] ·) (fun _ _ _ ↦ add_tmul _ _ _) (fun _ _ _ ↦ rfl), LinearMap.comp_apply,
        mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one, smul_tmul, tmul_smul])
      fun _ _ hx hy ↦ by simp only [map_add, tmul_add, hx, hy]
  have hRHS := include_bilin (sMulLeftMap R H) (include13 H)
    (include23 H) ((antipode R).rTensor H) LinearMap.id (fun a b c d ↦ by
      simp only [include13_tmul, include23_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, sMulLeftMap_tmul,
        LinearMap.rTensor_tmul, LinearMap.id_apply]) (𝓡 : H ⊗[R] H) (𝓡 : H ⊗[R] H)
  have hhex := congrArg (sMulLeftMap R H)
    (IsUniversalRMatrix.assoc_comul_rTensor (R := R) (𝓡 := 𝓡))
  rw [hLHS, lid_counit_rTensor (R := R) 𝓡, ← Algebra.TensorProduct.one_def, hRHS,
    LinearMap.id_apply] at hhex
  rw [← mul_one ((antipode R).rTensor H (𝓡 : H ⊗[R] H)), ← Units.mul_inv 𝓡, ← mul_assoc, ← hhex,
    one_mul]

/-- Diagonal antipode invariance: $(S \otimes S)(\mathcal{R}) = \mathcal{R}$ in $H \otimes_R H$. -/
@[simp] theorem map_antipode_antipode :
    TensorProduct.map (antipode R) (antipode R) (𝓡 : H ⊗[R] H) = (𝓡 : H ⊗[R] H) := by
  have hLHS (z : H ⊗[R] H) : sMulRightMap R H ((comul (R := R)).lTensor H z) =
      antipode R (TensorProduct.rid R H ((counit (R := R)).lTensor H z)) ⊗ₜ[R] 1 :=
    TensorProduct.inductionOn z (fun a b ↦ by
      change sMulRightMap R H (a ⊗ₜ[R] comul b) = antipode R (counit (R := R) b • a) ⊗ₜ[R] 1
      rw [lTensor_contract (sMulRightMap R H) (LinearMap.mul' R H ∘ₗ (antipode R).lTensor H)
        (antipode R · ⊗ₜ[R] ·) (fun _ _ _ ↦ tmul_add _ _ _) (fun _ _ _ ↦ rfl),
        LinearMap.comp_apply, mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one,
        tmul_smul, map_smul, smul_tmul']) fun _ _ hx hy ↦ by simp only [map_add, add_tmul, hx, hy]
  let opL : H ⊗[R] H →ₗ[R] (H ⊗[R] H)ᵐᵒᵖ := (MulOpposite.opLinearEquiv R).toLinearMap
  have hRHS := congrArg MulOpposite.unop <| include_bilin (opL.comp (sMulRightMap R H))
    (include13 H) (include12 H)
    (opL.comp (TensorProduct.map (antipode R) (antipode R))) (opL.comp ((antipode R).rTensor H))
    (fun a b c d ↦ MulOpposite.unop_inj.mp <| by
      change sMulRightMap R H (include13 H (a ⊗ₜ[R] b) *
        include12 H (c ⊗ₜ[R] d)) =
        (antipode R).rTensor H (c ⊗ₜ[R] d) * TensorProduct.map (antipode R) (antipode R) (a ⊗ₜ[R] b)
      simp only [include13_tmul, include12_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, sMulRightMap_tmul,
        antipode_mul_antidistrib, LinearMap.rTensor_tmul, TensorProduct.map_tmul])
    (𝓡 : H ⊗[R] H) (𝓡 : H ⊗[R] H)
  change sMulRightMap R H _ =
    (antipode R).rTensor H (𝓡 : H ⊗[R] H) * TensorProduct.map (antipode R) (antipode R) _ at hRHS
  have hhex := congrArg (sMulRightMap R H) (IsUniversalRMatrix.comul_lTensor (R := R) (𝓡 := 𝓡))
  rw [hLHS, rid_counit_lTensor (R := R) 𝓡, antipode_one, ← Algebra.TensorProduct.one_def, hRHS,
    antipode_rTensor (R := R) 𝓡] at hhex
  rw [← one_mul (TensorProduct.map (antipode R) (antipode R) (𝓡 : H ⊗[R] H)), ← Units.mul_inv 𝓡,
    mul_assoc, ← hhex, mul_one]

/-- Second antipode law: $(\mathrm{id}_H \otimes S)(\mathcal{R}^{-1}) = \mathcal{R}$. -/
@[simp] theorem antipode_lTensor_inv : (antipode R).lTensor H (↑𝓡⁻¹ : H ⊗[R] H) = 𝓡 := by
  rw [← antipode_rTensor (R := R) 𝓡]
  exact (LinearMap.congr_fun (by ext a b; rfl : ((antipode R).lTensor H).comp
    ((antipode R).rTensor H) = TensorProduct.map (antipode R) (antipode R)) _).trans
    (map_antipode_antipode 𝓡)

/-- Diagonal squared-antipode invariance: $(S^2 \otimes S^2)(\mathcal{R}) = \mathcal{R}$. -/
@[simp] theorem map_antipode_sq :
    TensorProduct.map (antipode R ∘ₗ antipode R) (antipode R ∘ₗ antipode R) (𝓡 : H ⊗[R] H) = 𝓡 := by
  rw [TensorProduct.map_comp, LinearMap.comp_apply, map_antipode_antipode, map_antipode_antipode]

/-! ### 3. Quantum Yang–Baxter Equation and braided conjugation operators -/

/-- Drinfeld's Quantum Yang–Baxter Equation:
$\mathcal{R}_{12}\mathcal{R}_{13}\mathcal{R}_{23} =
\mathcal{R}_{23}\mathcal{R}_{13}\mathcal{R}_{12}$. -/
theorem include12_mul_include13_mul_include23 :
    include12 H (𝓡 : H ⊗[R] H) *
        include13 H (𝓡 : H ⊗[R] H) *
        include23 H (𝓡 : H ⊗[R] H) =
      include23 H (𝓡 : H ⊗[R] H) *
        include13 H (𝓡 : H ⊗[R] H) *
        include12 H (𝓡 : H ⊗[R] H) := by
  let τ₁₂ := PaperLib.AlgHom.leg12 H (Algebra.TensorProduct.comm R H H).toAlgHom
  have hswap13 : τ₁₂ (include13 H (𝓡 : H ⊗[R] H)) =
      include23 H (𝓡 : H ⊗[R] H) :=
    DFunLike.congr_fun (Algebra.TensorProduct.ext (AlgHom.ext fun _ ↦ rfl) (AlgHom.ext fun _ ↦ rfl)
      : τ₁₂.comp (include13 H) = include23 H) _
  have hswap23 : τ₁₂ (include23 H (𝓡 : H ⊗[R] H)) =
      include13 H (𝓡 : H ⊗[R] H) :=
    DFunLike.congr_fun (Algebra.TensorProduct.ext (AlgHom.ext fun _ ↦ rfl) (AlgHom.ext fun _ ↦ rfl)
      : τ₁₂.comp (include23 H) = include13 H) _
  have hcop (z : H ⊗[R] H) :
      τ₁₂ (TensorProduct.assoc R H H H ((comul (R := R)).rTensor H z)) *
          include12 H (𝓡 : H ⊗[R] H) =
        include12 H (𝓡 : H ⊗[R] H) *
          TensorProduct.assoc R H H H ((comul (R := R)).rTensor H z) :=
    TensorProduct.inductionOn z (fun p q ↦ by
      have hL : τ₁₂ (TensorProduct.assoc R H H H (comul (R := R) p ⊗ₜ[R] q)) =
          include12 H (Algebra.TensorProduct.comm R H H (comul (R := R) p)) *
            includeThird R H H q :=
        TensorProduct.inductionOn (comul (R := R) p) (fun _ _ ↦ by simp [τ₁₂])
          (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, add_mul, hx, hy])
      change τ₁₂ (TensorProduct.assoc R H H H (comul (R := R) p ⊗ₜ[R] q)) * _ =
        _ * TensorProduct.assoc R H H H (comul (R := R) p ⊗ₜ[R] q)
      rw [hL, assoc_comul_tmul, mul_assoc,
        (commute_include12_includeThird _ q).symm.eq, ← mul_assoc,
        ← map_mul, IsUniversalRMatrix.comm_comul_mul (R := R) (𝓡 := 𝓡) p, map_mul, mul_assoc])
      fun _ _ hx hy ↦ by simp only [map_add, add_mul, mul_add, hx, hy]
  have hR := hcop (𝓡 : H ⊗[R] H)
  rw [IsUniversalRMatrix.assoc_comul_rTensor (R := R) (𝓡 := 𝓡), map_mul, hswap13, hswap23,
    ← mul_assoc] at hR; exact hR.symm

/-- Unit-group form of Drinfeld's Quantum Yang–Baxter Equation. -/
theorem include12Units_mul_include13Units_mul_include23Units :
    Units.map (include12 H (R := R)).toMonoidHom 𝓡 *
        Units.map (include13 H (R := R)).toMonoidHom 𝓡 *
        Units.map (include23 H (R := R) (B := H) (C := H)).toMonoidHom 𝓡 =
      Units.map (include23 H (R := R) (B := H) (C := H)).toMonoidHom 𝓡 *
        Units.map (include13 H (R := R)).toMonoidHom 𝓡 *
        Units.map (include12 H (R := R)).toMonoidHom 𝓡 :=
  Units.ext (include12_mul_include13_mul_include23 𝓡)
end CounitAndAntipode

section QuantumYangBaxter
/-- Inner conjugation $R$-algebra automorphism $\mathrm{Ad}(\mathcal{R})$ of $H \otimes_R H$ sending
$z \mapsto \mathcal{R}\,z\,\mathcal{R}^{-1}$. -/
def rMatrixConjAlgEquiv (R : Type*) {H : Type*} [CommSemiring R] [Semiring H] [Algebra R H]
    (𝓡 : (H ⊗[R] H)ˣ) : (H ⊗[R] H) ≃ₐ[R] (H ⊗[R] H) where
  toFun z := (𝓡 : H ⊗[R] H) * z * (↑𝓡⁻¹ : H ⊗[R] H)
  invFun z := (↑𝓡⁻¹ : H ⊗[R] H) * z * (𝓡 : H ⊗[R] H)
  left_inv z := by
    simp only [mul_assoc]; rw [← mul_assoc (↑𝓡⁻¹ : H ⊗[R] H), Units.inv_mul, one_mul, mul_one]
  right_inv z := by
    simp only [mul_assoc]; rw [← mul_assoc (𝓡 : H ⊗[R] H), Units.mul_inv, one_mul, mul_one]
  map_mul' x y := by
    calc (𝓡 : H ⊗[R] H) * (x * y) * (↑𝓡⁻¹ : H ⊗[R] H)
      _ = ((𝓡 : H ⊗[R] H) * x) * ((↑𝓡⁻¹ : H ⊗[R] H) * 𝓡) * y * ↑𝓡⁻¹ := by
          rw [Units.inv_mul, mul_one]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  map_add' x y := by rw [mul_add, add_mul]
  map_smul' r z := by rw [mul_smul_comm, smul_mul_assoc]

private def conjAlgHom (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (u : Aˣ) : A →ₐ[R] A where
  toFun z := (u : A) * z * (↑u⁻¹ : A)
  map_one' := by rw [mul_one, Units.mul_inv]
  map_mul' x y := by
    calc (u : A) * (x * y) * (↑u⁻¹ : A)
      _ = ((u : A) * x) * ((↑u⁻¹ : A) * u) * y * ↑u⁻¹ := by
          rw [Units.inv_mul, mul_one]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  map_zero' := by rw [mul_zero, zero_mul]
  map_add' x y := by rw [mul_add, add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one,
      Units.mul_inv]

section AlgebraOnly
variable {R H : Type*} [CommSemiring R] [Semiring H] [Algebra R H]
/-- Elementwise evaluation of `HopfAlgebra.rMatrixConjAlgEquiv`. -/
@[simp, grind =] theorem rMatrixConjAlgEquiv_apply (𝓡 : (H ⊗[R] H)ˣ) (z : H ⊗[R] H) :
    rMatrixConjAlgEquiv R 𝓡 z = (𝓡 : H ⊗[R] H) * z * (↑𝓡⁻¹ : H ⊗[R] H) := rfl

/-- The inverse of `HopfAlgebra.rMatrixConjAlgEquiv R 𝓡` is conjugation by `𝓡⁻¹`. -/
@[simp, grind =] theorem rMatrixConjAlgEquiv_symm (𝓡 : (H ⊗[R] H)ˣ) :
    (rMatrixConjAlgEquiv R 𝓡).symm = rMatrixConjAlgEquiv R 𝓡⁻¹ := rfl

/-- Explicit inverse evaluation of `HopfAlgebra.rMatrixConjAlgEquiv`. -/
theorem rMatrixConjAlgEquiv_symm_apply (𝓡 : (H ⊗[R] H)ˣ) (z : H ⊗[R] H) :
    (rMatrixConjAlgEquiv R 𝓡).symm z = (↑𝓡⁻¹ : H ⊗[R] H) * z * (𝓡 : H ⊗[R] H) := rfl

/-- Conjugation by `1` is the identity algebra equivalence. -/
@[simp, grind =] theorem rMatrixConjAlgEquiv_one :
    rMatrixConjAlgEquiv R (1 : (H ⊗[R] H)ˣ) = AlgEquiv.refl := by ext z; simp

/-- Conjugation by a product of units composes the corresponding algebra automorphisms. -/
theorem rMatrixConjAlgEquiv_mul (𝓡₁ 𝓡₂ : (H ⊗[R] H)ˣ) : rMatrixConjAlgEquiv R (𝓡₁ * 𝓡₂) =
    (rMatrixConjAlgEquiv R 𝓡₂).trans (rMatrixConjAlgEquiv R 𝓡₁) := by
  ext z; simp only [rMatrixConjAlgEquiv_apply, AlgEquiv.trans_apply, Units.val_mul, mul_inv_rev]
  simp only [mul_assoc]

private lemma conjAlgHom_comp {A : Type*} [Semiring A] [Algebra R A] (u v : Aˣ) :
    (conjAlgHom R u).comp (conjAlgHom R v) = conjAlgHom R (u * v) := AlgHom.ext fun z ↦ by
  change (u : A) * ((v : A) * z * (↑v⁻¹ : A)) * (↑u⁻¹ : A) = (↑(u * v) : A) * z * ↑(u * v)⁻¹
  rw [Units.val_mul, mul_inv_rev, Units.val_mul]; simp only [mul_assoc]

private lemma conjAlgHom_comp_of_comm {A B : Type*} [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] (u : Bˣ) (ι : A →ₐ[R] B) (hcomm : ∀ a, Commute (u : B) (ι a)) :
    (conjAlgHom R u).comp ι = ι := AlgHom.ext fun a ↦ by
  change (u : B) * ι a * (↑u⁻¹ : B) = ι a; rw [(hcomm a).eq, mul_assoc, Units.mul_inv, mul_one]

private lemma conjAlgHom_intertwine (𝓡 : (H ⊗[R] H)ˣ)
    (ι : H ⊗[R] H →ₐ[R] H ⊗[R] (H ⊗[R] H)) :
    (conjAlgHom R (Units.map ι.toMonoidHom 𝓡)).comp ι = ι.comp (rMatrixConjAlgEquiv R 𝓡).toAlgHom :=
  AlgHom.ext fun z ↦ by
    change ι 𝓡 * ι z * ι (↑𝓡⁻¹) = ι ((𝓡 : H ⊗[R] H) * z * ↑𝓡⁻¹); rw [map_mul, map_mul]

private lemma rMatrixConj_leg12_eq (𝓡 : (H ⊗[R] H)ˣ) :
    PaperLib.AlgHom.leg12 H (rMatrixConjAlgEquiv R 𝓡).toAlgHom =
    conjAlgHom R (Units.map (include12 H (R := R)).toMonoidHom 𝓡) :=
  PaperLib.AlgHom.eq_of_comp_include12_and_includeThird
    ((PaperLib.AlgHom.leg12_comp_include12 _).trans (conjAlgHom_intertwine 𝓡 _).symm)
    ((PaperLib.AlgHom.leg12_comp_includeThird _).trans
      (conjAlgHom_comp_of_comm _ _ (commute_include12_includeThird _)).symm)

private lemma rMatrixConj_leg23_eq (𝓡 : (H ⊗[R] H)ˣ) :
    PaperLib.AlgHom.leg23 H (rMatrixConjAlgEquiv R 𝓡).toAlgHom =
    conjAlgHom R
      (Units.map (include23 H (R := R) (B := H) (C := H)).toMonoidHom 𝓡) :=
  Algebra.TensorProduct.ext
    ((PaperLib.AlgHom.leg23_comp_includeFirst _).trans
      (conjAlgHom_comp_of_comm _ (includeFirst R H H) fun a ↦
        (commute_includeFirst_include23 (R := R) (B := H) (C := H)
          a (𝓡 : H ⊗[R] H)).symm).symm)
    ((PaperLib.AlgHom.leg23_comp_include23 _).trans
      (conjAlgHom_intertwine 𝓡 (include23 H (R := R) (B := H) (C := H))).symm)

private lemma rMatrixConj_leg13_eq (𝓡 : (H ⊗[R] H)ˣ) :
    PaperLib.AlgHom.leg13 H (rMatrixConjAlgEquiv R 𝓡).toAlgHom =
    conjAlgHom R (Units.map (include13 H (R := R)).toMonoidHom 𝓡) :=
  PaperLib.AlgHom.eq_of_comp_include13_and_includeSecond
    ((PaperLib.AlgHom.leg13_comp_include13 _).trans (conjAlgHom_intertwine 𝓡 _).symm)
    ((PaperLib.AlgHom.leg13_comp_includeSecond _).trans
      (conjAlgHom_comp_of_comm _ _ (commute_include13_includeSecond _)).symm)
end AlgebraOnly

section HopfBraid
variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  (𝓡 : (H ⊗[R] H)ˣ) [IsUniversalRMatrix R 𝓡]
/-- Conjugation $\mathrm{Ad}(\mathcal{R})$ satisfies the algebraic Yang–Baxter equation. -/
theorem isYangBaxter_rMatrixConjAlgEquiv :
    PaperLib.AlgHom.IsYangBaxter (rMatrixConjAlgEquiv R 𝓡).toAlgHom := by
  rw [PaperLib.AlgHom.isYangBaxter_iff, rMatrixConj_leg12_eq, rMatrixConj_leg13_eq,
    rMatrixConj_leg23_eq, conjAlgHom_comp, conjAlgHom_comp, conjAlgHom_comp, conjAlgHom_comp,
    include12Units_mul_include13Units_mul_include23Units 𝓡]

/-- Flip composed with $\mathrm{Ad}(\mathcal{R})$ satisfies the algebraic braid equation. -/
theorem isBraided_comm_comp_rMatrixConjAlgEquiv :
    PaperLib.AlgHom.IsBraided ((Algebra.TensorProduct.comm R H H).toAlgHom.comp
      (rMatrixConjAlgEquiv R 𝓡).toAlgHom) :=
  (PaperLib.AlgHom.isBraided_comm_comp_iff_isYangBaxter _).mpr (isYangBaxter_rMatrixConjAlgEquiv 𝓡)
end HopfBraid
end QuantumYangBaxter

/-! ### 4. Drinfeld unit and inner square of the antipode -/

section DrinfeldUnit
private def drinfeldTripleMap (R H : Type*) [CommSemiring R] [Semiring H] [HopfAlgebra R H] :
    H ⊗[R] (H ⊗[R] H) →ₗ[R] H := (LinearMap.mul' R H).comp ((TensorProduct.comm R H H).toLinearMap
  ∘ₗ TensorProduct.map (drinfeldElemMap R H) (antipode R ∘ₗ antipode R)
  ∘ₗ (TensorProduct.assoc R H H H).symm.toLinearMap)

private def drinfeldInvTripleMap (R H : Type*) [CommSemiring R] [Semiring H] [HopfAlgebra R H] :
    H ⊗[R] (H ⊗[R] H) →ₗ[R] H := (LinearMap.mul' R H).comp
  ((TensorProduct.map LinearMap.id (drinfeldElemMap R H)).comp
    (Algebra.TensorProduct.leftComm R H H H).toLinearMap)

section DrinfeldUnitLemmas
variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
private lemma drinfeldTripleMap_tmul (x y z : H) :
    drinfeldTripleMap R H (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = antipode R (antipode R z) * (antipode R y * x) :=
  rfl

private lemma drinfeldInvTripleMap_tmul (x y z : H) :
    drinfeldInvTripleMap R H (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = y * (antipode R z * x) := rfl
variable (𝓡 : (H ⊗[R] H)ˣ) [IsUniversalRMatrix R 𝓡]

/-- Drinfeld's intertwining identity: $S^2(h)\,u(\mathcal{R}) = u(\mathcal{R})\,h$. -/
theorem antipode_antipode_mul_drinfeldElem (h : H) :
    antipode R (antipode R h) * drinfeldElem R 𝓡 = drinfeldElem R 𝓡 * h := by
  let F := (drinfeldTripleMap R H).comp (LinearMap.mulLeft R (include12 H 𝓡))
  have hL_step (t : H ⊗[R] H) : F (TensorProduct.assoc R H H H ((comul (R := R)).rTensor H t)) =
      LinearMap.mul' R H (TensorProduct.map (antipode R ∘ₗ antipode R)
        (LinearMap.smulRight (counit (R := R)) (drinfeldElem R 𝓡))
        (TensorProduct.comm R H H t)) :=
    TensorProduct.inductionOn t (fun p q ↦ by
      change drinfeldTripleMap R H (include12 H (𝓡 : H ⊗[R] H) *
        TensorProduct.assoc R H H H (comul (R := R) p ⊗ₜ[R] q)) =
        antipode R (antipode R q) * (counit (R := R) p • drinfeldElem R 𝓡)
      rw [assoc_comul_tmul, ← mul_assoc, ← map_mul,
        ← IsUniversalRMatrix.comm_comul_mul (R := R) (𝓡 := 𝓡) p]
      have hL_R (z : H ⊗[R] H) : drinfeldTripleMap R H (include12 H
          (Algebra.TensorProduct.comm R H H (comul (R := R) p) * z) *
          includeThird R H H q) =
          antipode R (antipode R q) * (counit (R := R) p • drinfeldElemMap R H z) :=
        TensorProduct.inductionOn z (fun a b ↦ by
          have hw : drinfeldTripleMap R H (include12 H
              (Algebra.TensorProduct.comm R H H (comul (R := R) p) * (a ⊗ₜ[R] b)) *
              includeThird R H H q) = antipode R (antipode R q) *
                (antipode R b * (LinearMap.mul' R H ((antipode R).rTensor H (comul p)) * a)) :=
            TensorProduct.inductionOn (comul (R := R) p) (fun u v ↦ by
              simp only [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.tmul_mul_tmul,
                include12_tmul, includeThird_apply,
                mul_one, one_mul, drinfeldTripleMap_tmul, antipode_mul_antidistrib,
                LinearMap.rTensor_tmul, LinearMap.mul'_apply, mul_assoc])
              fun _ _ hx hy ↦ by simp only [map_add, add_mul, mul_add, hx, hy]
          rw [hw, mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
            one_mul, Algebra.mul_smul_comm, drinfeldElemMap_tmul]) fun _ _ hx hy ↦ by
          rw [mul_add, map_add, add_mul, map_add, map_add, smul_add, mul_add, hx, hy]
      exact hL_R (𝓡 : H ⊗[R] H)) fun _ _ hx hy ↦ by simp only [map_add, hx, hy]
  have hR_step (t : H ⊗[R] H) : F ((comul (R := R)).lTensor H t) =
      drinfeldElem R 𝓡 * TensorProduct.rid R H ((counit (R := R)).lTensor H t) :=
    TensorProduct.inductionOn t (fun p q ↦ by
      change drinfeldTripleMap R H
        (include12 H (𝓡 : H ⊗[R] H) * (p ⊗ₜ[R] comul (R := R) q)) =
        drinfeldElem R 𝓡 * TensorProduct.rid R H (p ⊗ₜ[R] counit (R := R) q)
      rw [TensorProduct.rid_tmul]
      have hR_R (z : H ⊗[R] H) :
          drinfeldTripleMap R H (include12 H z * (p ⊗ₜ[R] comul (R := R) q)) =
            drinfeldElemMap R H z * (counit (R := R) q • p) :=
        TensorProduct.inductionOn z (fun a b ↦ by
          have hw : drinfeldTripleMap R H
              (include12 H (a ⊗ₜ[R] b) * (p ⊗ₜ[R] comul (R := R) q)) =
              antipode R (LinearMap.mul' R H ((antipode R).lTensor H (comul (R := R) q))) *
                (antipode R b * (a * p)) :=
            TensorProduct.inductionOn (comul (R := R) q) (fun u v ↦ by
              simp only [include12_tmul, Algebra.TensorProduct.tmul_mul_tmul,
                one_mul, drinfeldTripleMap_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
                antipode_mul_antidistrib, mul_assoc])
              fun _ _ hx hy ↦ by simp only [tmul_add, mul_add, map_add, add_mul, hx, hy]
          rw [hw, mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one, map_smul,
            antipode_one, smul_mul_assoc, one_mul, drinfeldElemMap_tmul, mul_assoc,
            ← Algebra.mul_smul_comm, ← Algebra.mul_smul_comm])
          fun _ _ hx hy ↦ by rw [map_add, add_mul, map_add, map_add, add_mul, hx, hy]
      exact hR_R (𝓡 : H ⊗[R] H)) fun _ _ hx hy ↦ by simp only [map_add, mul_add, hx, hy]
  have hco := congrArg F (Coalgebra.coassoc_apply (R := R) h)
  rw [hL_step, hR_step, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul] at hco
  have hcounit : LinearMap.mul' R H (TensorProduct.map (antipode R ∘ₗ antipode R)
      (LinearMap.smulRight (counit (R := R)) (drinfeldElem R 𝓡))
      (TensorProduct.comm R H H (comul (R := R) h))) =
      antipode R (antipode R (TensorProduct.lid R H ((counit (R := R)).rTensor H (comul h)))) *
        drinfeldElem R 𝓡 :=
    TensorProduct.inductionOn (comul (R := R) h) (fun p q ↦ by
      simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul, LinearMap.comp_apply,
        LinearMap.smulRight_apply, LinearMap.mul'_apply, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc])
      fun _ _ hx hy ↦ by simp only [map_add, add_mul, hx, hy]
  rw [hcounit, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul] at hco; exact hco

/-- Left-inverse identity $v(\mathcal{R})\,u(\mathcal{R}) = 1_H$. -/
@[simp] theorem drinfeldInvElem_mul_drinfeldElem : drinfeldInvElem R 𝓡 * drinfeldElem R 𝓡 = 1 := by
  have hLHS (z : H ⊗[R] H) : drinfeldInvTripleMap R H ((comul (R := R)).lTensor H z) =
      TensorProduct.rid R H ((counit (R := R)).lTensor H z) :=
    TensorProduct.inductionOn z (fun a b ↦ by
      change drinfeldInvTripleMap R H (a ⊗ₜ[R] comul b) = counit (R := R) b • a
      rw [lTensor_contract (drinfeldInvTripleMap R H)
        (LinearMap.mul' R H ∘ₗ (antipode R).lTensor H) (fun x y ↦ y * x)
        (fun _ _ _ ↦ add_mul _ _ _)
        (fun _ _ _ ↦ by simp [drinfeldInvTripleMap_tmul, mul_assoc]), LinearMap.comp_apply,
        mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul])
      fun _ _ hx hy ↦ by simp only [map_add, hx, hy]
  have hRHS (z₁ z₂ : H ⊗[R] H) : drinfeldInvTripleMap R H (include13 H z₁ *
      include12 H z₂) = LinearMap.mul' R H (TensorProduct.map LinearMap.id
        (LinearMap.mulLeft R (drinfeldElemMap R H z₁)) (TensorProduct.comm R H H z₂)) :=
    TensorProduct.inductionOn z₁ (fun a b ↦ TensorProduct.inductionOn z₂ (fun c d ↦ by
      simp only [include13_tmul, include12_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, drinfeldInvTripleMap_tmul,
        TensorProduct.comm_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.mulLeft_apply, LinearMap.mul'_apply, drinfeldElemMap_tmul, mul_assoc])
      fun _ _ hx hy ↦ by simp only [map_add, mul_add, hx, hy]) fun x y hx hy ↦ by
      have hlin (u v : H) (t : H ⊗[R] H) :
          LinearMap.mul' R H (TensorProduct.map LinearMap.id (LinearMap.mulLeft R (u + v)) t) =
          LinearMap.mul' R H (TensorProduct.map LinearMap.id (LinearMap.mulLeft R u) t) +
          LinearMap.mul' R H (TensorProduct.map LinearMap.id (LinearMap.mulLeft R v) t) :=
        TensorProduct.inductionOn t (fun p q ↦ by
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mulLeft_apply,
            LinearMap.mul'_apply, add_mul, mul_add])
          fun _ _ hp hq ↦ by simp only [map_add, hp, hq, add_add_add_comm]
      simp only [map_add, add_mul, hx, hy, hlin]
  have hstep (z : H ⊗[R] H) :
      LinearMap.mul' R H (TensorProduct.map LinearMap.id (LinearMap.mulLeft R (drinfeldElem R 𝓡))
        (TensorProduct.comm R H H z)) = drinfeldInvElemMap R H z * drinfeldElem R 𝓡 :=
    TensorProduct.inductionOn z (fun c d ↦ by
      simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.mulLeft_apply, LinearMap.mul'_apply, drinfeldInvElemMap_tmul]
      rw [← antipode_antipode_mul_drinfeldElem 𝓡 c, mul_assoc])
      fun _ _ hx hy ↦ by simp only [map_add, add_mul, hx, hy]
  have hhex := congrArg (drinfeldInvTripleMap R H)
    (IsUniversalRMatrix.comul_lTensor (R := R) (𝓡 := 𝓡))
  rw [hLHS, rid_counit_lTensor (R := R) 𝓡, hRHS] at hhex
  change _ = LinearMap.mul' R H (TensorProduct.map LinearMap.id
    (LinearMap.mulLeft R (drinfeldElem R 𝓡)) (TensorProduct.comm R H H (𝓡 : H ⊗[R] H))) at hhex
  rw [hstep] at hhex; exact hhex.symm

/-- The square of the antipode fixes $v(\mathcal{R})$: $S^2(v(\mathcal{R})) = v(\mathcal{R})$. -/
@[simp] theorem antipode_antipode_drinfeldInvElem :
    antipode R (antipode R (drinfeldInvElem R 𝓡)) = drinfeldInvElem R 𝓡 := by
  have hcomm (z : H ⊗[R] H) : antipode R (antipode R (drinfeldInvElemMap R H z)) =
      drinfeldInvElemMap R H
        (TensorProduct.map (antipode R ∘ₗ antipode R) (antipode R ∘ₗ antipode R) z) :=
    TensorProduct.inductionOn z (fun a b ↦ by
      simp only [drinfeldInvElemMap_tmul, TensorProduct.map_tmul, LinearMap.comp_apply,
        antipode_mul_antidistrib]) fun _ _ hx hy ↦ by simp only [map_add, hx, hy]
  rw [drinfeldInvElem_def, hcomm, map_antipode_sq]

/-- Right-inverse identity $u(\mathcal{R})\,v(\mathcal{R}) = 1_H$. -/
@[simp] theorem drinfeldElem_mul_drinfeldInvElem : drinfeldElem R 𝓡 * drinfeldInvElem R 𝓡 = 1 := by
  rw [← antipode_antipode_mul_drinfeldElem 𝓡 (drinfeldInvElem R 𝓡),
    antipode_antipode_drinfeldInvElem, drinfeldInvElem_mul_drinfeldElem]
end DrinfeldUnitLemmas

/-- The Drinfeld unit $u(\mathcal{R}) \in H^\times$ with inverse $v(\mathcal{R})$. -/
def drinfeldUnit (R : Type*) {H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
    (𝓡 : (H ⊗[R] H)ˣ) [IsUniversalRMatrix R 𝓡] : Hˣ := ⟨drinfeldElem R 𝓡, drinfeldInvElem R 𝓡,
  drinfeldElem_mul_drinfeldInvElem 𝓡, drinfeldInvElem_mul_drinfeldElem 𝓡⟩

section DrinfeldUnitConsequences
variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  (𝓡 : (H ⊗[R] H)ˣ) [IsUniversalRMatrix R 𝓡]
/-- Equational unfolding of `HopfAlgebra.drinfeldUnit`. -/
theorem drinfeldUnit_def : drinfeldUnit R 𝓡 = ⟨drinfeldElem R 𝓡, drinfeldInvElem R 𝓡,
    drinfeldElem_mul_drinfeldInvElem 𝓡, drinfeldInvElem_mul_drinfeldElem 𝓡⟩ := rfl

/-- Underlying value of `HopfAlgebra.drinfeldUnit`. -/
@[simp, grind =] theorem val_drinfeldUnit : (drinfeldUnit R 𝓡 : H) = drinfeldElem R 𝓡 := rfl

/-- Underlying value of `(HopfAlgebra.drinfeldUnit R 𝓡)⁻¹`. -/
@[simp, grind =] theorem val_inv_drinfeldUnit :
    (↑(drinfeldUnit R 𝓡)⁻¹ : H) = drinfeldInvElem R 𝓡 := rfl

/-- The square of the antipode fixes $u(\mathcal{R})$: $S^2(u(\mathcal{R})) = u(\mathcal{R})$. -/
@[simp] theorem antipode_antipode_drinfeldElem :
    antipode R (antipode R (drinfeldElem R 𝓡)) = drinfeldElem R 𝓡 := by
  rw [← mul_one (antipode R (antipode R (drinfeldElem R 𝓡))),
    ← drinfeldElem_mul_drinfeldInvElem 𝓡, ← mul_assoc, antipode_antipode_mul_drinfeldElem,
    mul_assoc, drinfeldElem_mul_drinfeldInvElem, mul_one]

/-- The counit evaluates to $1$ on $u(\mathcal{R})$. -/
@[simp] theorem counit_drinfeldElem : counit (R := R) (drinfeldElem R 𝓡) = 1 := by
  have hc (z : H ⊗[R] H) : counit (R := R) (drinfeldElemMap R H z) =
      counit (R := R) (TensorProduct.lid R H ((counit (R := R)).rTensor H z)) :=
    TensorProduct.inductionOn z (fun a b ↦ by
      simp only [drinfeldElemMap_tmul, Bialgebra.counit_mul, counit_antipode,
        LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_mul, mul_comm])
      fun _ _ hx hy ↦ by simp only [map_add, hx, hy]
  rw [drinfeldElem_def, hc, lid_counit_rTensor, Bialgebra.counit_one]

/-- The counit evaluates to $1$ on $v(\mathcal{R})$. -/
@[simp] theorem counit_drinfeldInvElem : counit (R := R) (drinfeldInvElem R 𝓡) = 1 := by
  simpa only [Bialgebra.counit_mul, counit_drinfeldElem, mul_one, Bialgebra.counit_one] using
    congrArg (counit (R := R)) (drinfeldInvElem_mul_drinfeldElem (R := R) 𝓡)

/-- Drinfeld's inner-automorphism formula: $S^2(h) = u(\mathcal{R})\,h\,u(\mathcal{R})^{-1}$. -/
theorem antipode_antipode_eq_conj_drinfeldUnit (h : H) :
    antipode R (antipode R h) = (drinfeldUnit R 𝓡 : H) * h * (↑(drinfeldUnit R 𝓡)⁻¹ : H) := by
  simp only [val_drinfeldUnit, val_inv_drinfeldUnit]
  rw [← antipode_antipode_mul_drinfeldElem, mul_assoc, drinfeldElem_mul_drinfeldInvElem, mul_one]
end DrinfeldUnitConsequences

/-- Radford–Drinfeld theorem: the antipode of any quasitriangular Hopf algebra is bijective. -/
theorem bijective_antipode_of_isUniversalRMatrix {R H : Type*} [CommSemiring R] [Semiring H]
    [HopfAlgebra R H] (𝓡 : (H ⊗[R] H)ˣ) [IsUniversalRMatrix R 𝓡] :
    Function.Bijective (antipode R : H → H) :=
  TauCeti.HopfAlgebra.antipode_bijective_of_antipode_antipode
    (g := drinfeldUnit R 𝓡) (antipode_antipode_eq_conj_drinfeldUnit 𝓡)
end DrinfeldUnit

/-! ### 5. Cocommutative specialization, Sweedler's $H_4$ $R$-matrix, and separation witnesses -/

section Cocommutative
variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
/-- The Drinfeld element of the trivial unit $1 \in (H \otimes_R H)^\times$ is $1_H$. -/
@[simp, grind =] theorem drinfeldElem_one : drinfeldElem R (1 : (H ⊗[R] H)ˣ) = 1 := by
  change drinfeldElemMap R H (1 ⊗ₜ[R] 1) = 1; simp

/-- The companion Drinfeld element of the trivial unit $1 \in (H \otimes_R H)^\times$ is $1_H$. -/
@[simp, grind =] theorem drinfeldInvElem_one : drinfeldInvElem R (1 : (H ⊗[R] H)ˣ) = 1 := by
  change drinfeldInvElemMap R H (1 ⊗ₜ[R] 1) = 1; simp

/-- Every cocommutative $R$-Hopf algebra carries the triangular $R$-matrix $1 \otimes 1$. -/
instance instIsTriangularRMatrixOne [Coalgebra.IsCocomm R H] :
    IsTriangularRMatrix R (1 : (H ⊗[R] H)ˣ) where
  comm_comul_mul h := by
    have hc : Algebra.TensorProduct.comm R H H (comul h) = comul h := Coalgebra.comm_comul R h
    rw [Units.val_one, hc, mul_one, one_mul]
  assoc_comul_rTensor := by simp [Units.val_one, Algebra.TensorProduct.one_def]
  comul_lTensor := by simp [Units.val_one, Algebra.TensorProduct.one_def]
  comm_mul_self := by simp [Units.val_one]

/-- Every cocommutative $R$-Hopf algebra carries the trivial universal $R$-matrix $1 \otimes 1$. -/
theorem isUniversalRMatrix_one [Coalgebra.IsCocomm R H] :
    IsUniversalRMatrix R (1 : (H ⊗[R] H)ˣ) := inferInstance
end Cocommutative

section InvolutionRMatrix
variable {R H : Type*} [CommRing R] [Ring H] [HopfAlgebra R H]
private lemma invFour_mul_self {g₁ g₂ : H} (hsq₁ : g₁ * g₁ = 1) (hsq₂ : g₂ * g₂ = 1) :
    ((1 : H) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] g₂ + g₁ ⊗ₜ[R] 1 - g₁ ⊗ₜ[R] g₂) *
      ((1 : H) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] g₂ + g₁ ⊗ₜ[R] 1 - g₁ ⊗ₜ[R] g₂) = (4 : R) • (1 : H ⊗[R] H) := by
  simp only [add_mul, mul_add, sub_mul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, hsq₁, hsq₂, Algebra.TensorProduct.one_def]
  rw [show (4 : R) = 1 + 1 + 1 + 1 by norm_num]; simp only [add_smul, one_smul]; abel

private lemma invFour_hexagons [Invertible (2 : R)] {g₁ g₂ : H}
    (hg₁ : comul (R := R) g₁ = g₁ ⊗ₜ[R] g₁) (hg₂ : comul (R := R) g₂ = g₂ ⊗ₜ[R] g₂)
    (hsq₁ : g₁ * g₁ = 1) (hsq₂ : g₂ * g₂ = 1) :
    let u : H ⊗[R] H := ⅟(2 : R) • ((1 : H) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] g₂ + g₁ ⊗ₜ[R] 1 - g₁ ⊗ₜ[R] g₂)
    TensorProduct.assoc R H H H ((comul (R := R)).rTensor H u) =
      include13 H u * include23 H u ∧
    (comul (R := R)).lTensor H u =
      include13 H u * include12 H u := by
  let c : H ⊗[R] H := (1 : H) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] g₂ + g₁ ⊗ₜ[R] 1 - g₁ ⊗ₜ[R] g₂
  have hc₁ : (2 : R) • TensorProduct.assoc R H H H ((comul (R := R)).rTensor H c) =
      include13 H c * include23 H c := by
    simp only [c, map_add, map_sub, LinearMap.rTensor_tmul, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def, hg₁, TensorProduct.assoc_tmul,
      include13_tmul, include23_tmul, add_mul, mul_add,
      sub_mul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hsq₂]
    rw [show (2 : R) = 1 + 1 by norm_num, add_smul, one_smul]; abel
  have hc₂ : (2 : R) • (comul (R := R)).lTensor H c =
      include13 H c * include12 H c := by
    simp only [c, map_add, map_sub, LinearMap.lTensor_tmul, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def, hg₂, include13_tmul,
      include12_tmul, add_mul, mul_add, sub_mul, mul_sub,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hsq₁]
    rw [show (2 : R) = 1 + 1 by norm_num, add_smul, one_smul]; abel
  intro u; refine ⟨?_, ?_⟩
  · change TensorProduct.assoc R H H H ((comul (R := R)).rTensor H (⅟(2 : R) • c)) =
      include13 H (⅟(2 : R) • c) *
        include23 H (⅟(2 : R) • c)
    rw [map_smul, map_smul, map_smul, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← hc₁, smul_smul, mul_assoc, invOf_mul_self, mul_one]
  · change (comul (R := R)).lTensor H (⅟(2 : R) • c) =
      include13 H (⅟(2 : R) • c) *
        include12 H (⅟(2 : R) • c)
    rw [map_smul, map_smul, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← hc₂, smul_smul, mul_assoc, invOf_mul_self, mul_one]
end InvolutionRMatrix

namespace SweedlerFour
section UniversalRMatrixDef
variable (R : Type*) [CommRing R] [Invertible (2 : R)]
private lemma invOf_two_sq_mul_four : ⅟(2 : R) * ⅟(2 : R) * 4 = 1 := by
  calc ⅟(2 : R) * ⅟(2 : R) * 4 = (⅟(2 : R) * 2) * (⅟(2 : R) * 2) := by ring
    _ = 1 := by rw [invOf_mul_self, mul_one]

/-- Sweedler's non-trivial involutive universal $R$-matrix
$\mathcal{R}_0 = \frac{1}{2}(1 \otimes 1 + 1 \otimes g + g \otimes 1 - g \otimes g)$ on $H_4(R)$. -/
def universalRMatrix : (SweedlerFour R ⊗[R] SweedlerFour R)ˣ :=
  let u : SweedlerFour R ⊗[R] SweedlerFour R :=
    ⅟(2 : R) • ((1 : SweedlerFour R) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] (g : SweedlerFour R) +
      (g : SweedlerFour R) ⊗ₜ[R] 1 - (g : SweedlerFour R) ⊗ₜ[R] g)
  have hu : u * u = 1 := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, invFour_mul_self g_mul_g g_mul_g, smul_smul,
      invOf_two_sq_mul_four, one_smul]
  ⟨u, u, hu, hu⟩
end UniversalRMatrixDef

section UniversalRMatrix
variable {R : Type*} [CommRing R]
/-- Over any nontrivial commutative ring $R$, $1 \in (H_4(R) \otimes_R H_4(R))^\times$ is not a
universal $R$-matrix on Sweedler's four-dimensional Hopf algebra $H_4(R)$. -/
theorem not_isUniversalRMatrix_one [Nontrivial R] :
    ¬ IsUniversalRMatrix R (1 : (SweedlerFour R ⊗[R] SweedlerFour R)ˣ) := by
  intro h; have hx := h.comm_comul_mul (x : SweedlerFour R)
  rw [Units.val_one, mul_one, one_mul] at hx; exact comm_comul_x_ne_comul_x hx

/-- Negative witness: $1 \otimes 1$ is not a universal $R$-matrix on $H_4(\mathbb{Q})$. -/
theorem not_isUniversalRMatrix_one_rat :
    ¬ IsUniversalRMatrix ℚ (1 : (SweedlerFour ℚ ⊗[ℚ] SweedlerFour ℚ)ˣ) :=
  not_isUniversalRMatrix_one

variable [Invertible (2 : R)]
/-- Underlying tensor value of `HopfAlgebra.SweedlerFour.universalRMatrix`. -/
@[simp, grind =] theorem val_universalRMatrix :
    (universalRMatrix R : SweedlerFour R ⊗[R] SweedlerFour R) =
    ⅟(2 : R) • ((1 : SweedlerFour R) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] (g : SweedlerFour R) +
      (g : SweedlerFour R) ⊗ₜ[R] 1 - (g : SweedlerFour R) ⊗ₜ[R] g) := rfl

/-- Underlying tensor value of `(HopfAlgebra.SweedlerFour.universalRMatrix R)⁻¹`. -/
@[simp, grind =] theorem val_inv_universalRMatrix :
    (↑(universalRMatrix R)⁻¹ : SweedlerFour R ⊗[R] SweedlerFour R) =
    ⅟(2 : R) • ((1 : SweedlerFour R) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] (g : SweedlerFour R) +
      (g : SweedlerFour R) ⊗ₜ[R] 1 - (g : SweedlerFour R) ⊗ₜ[R] g) := rfl

/-- `HopfAlgebra.SweedlerFour.universalRMatrix R` is a triangular universal $R$-matrix on
$H_4(R)$. -/
instance instIsTriangularRMatrixUniversalRMatrix :
    IsTriangularRMatrix R (universalRMatrix R) where
  comm_comul_mul h := by
    let core : SweedlerFour R ⊗[R] SweedlerFour R :=
      (1 : SweedlerFour R) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] (g : SweedlerFour R) +
        (g : SweedlerFour R) ⊗ₜ[R] 1 - (g : SweedlerFour R) ⊗ₜ[R] g
    refine LinearMap.congr_fun
      (f := (LinearMap.mulRight R (universalRMatrix R : SweedlerFour R ⊗[R] SweedlerFour R)).comp
        ((Algebra.TensorProduct.comm R _ _).toLinearMap.comp (comul (R := R))))
      (g := (LinearMap.mulLeft R (universalRMatrix R : SweedlerFour R ⊗[R] SweedlerFour R)).comp
        (comul (R := R)))
      (linearMap_ext ?_ ?_ ?_ ?_) h
    · change Algebra.TensorProduct.comm R _ _ (comul (R := R) (1 : SweedlerFour R)) *
          (universalRMatrix R : SweedlerFour R ⊗[R] SweedlerFour R) =
          (universalRMatrix R : SweedlerFour R ⊗[R] SweedlerFour R) * comul (R := R) 1
      rw [Bialgebra.comul_one, map_one, one_mul, mul_one]
    · change Algebra.TensorProduct.comm R _ _ (comul (R := R) (g : SweedlerFour R)) *
          (⅟(2 : R) • core) = (⅟(2 : R) • core) * comul (R := R) (g : SweedlerFour R)
      rw [comul_g, Algebra.TensorProduct.comm_tmul, mul_smul_comm, smul_mul_assoc]; congr 1
      simp only [core, add_mul, mul_add, sub_mul, mul_sub,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, g_mul_g]
    · change Algebra.TensorProduct.comm R _ _ (comul (R := R) (x : SweedlerFour R)) *
          (⅟(2 : R) • core) = (⅟(2 : R) • core) * comul (R := R) (x : SweedlerFour R)
      rw [comul_x, map_add, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul,
        mul_smul_comm, smul_mul_assoc]; congr 1
      simp only [core, add_mul, mul_add, sub_mul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one, g_mul_g, g_mul_x, x_mul_g, tmul_neg, neg_tmul]; abel
    · change Algebra.TensorProduct.comm R _ _ (comul (R := R) (gx : SweedlerFour R)) *
          (⅟(2 : R) • core) = (⅟(2 : R) • core) * comul (R := R) (gx : SweedlerFour R)
      rw [comul_gx, map_add, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul,
        mul_smul_comm, smul_mul_assoc]; congr 1
      simp only [core, add_mul, mul_add, sub_mul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one, g_mul_g, g_mul_gx, gx_mul_g, tmul_neg, neg_tmul]; abel
  assoc_comul_rTensor := (invFour_hexagons comul_g comul_g g_mul_g g_mul_g).1
  comul_lTensor := (invFour_hexagons comul_g comul_g g_mul_g g_mul_g).2
  comm_mul_self := by
    have hcomm : Algebra.TensorProduct.comm R (SweedlerFour R) (SweedlerFour R)
        (universalRMatrix R : SweedlerFour R ⊗[R] SweedlerFour R) = universalRMatrix R := by
      rw [val_universalRMatrix, map_smul]; congr 1
      simp only [map_add, map_sub, Algebra.TensorProduct.comm_tmul]; abel
    rw [hcomm]; exact Units.mul_inv (universalRMatrix R)

/-- `HopfAlgebra.SweedlerFour.universalRMatrix R` is a universal $R$-matrix on $H_4(R)$. -/
theorem isUniversalRMatrix_universalRMatrix :
    IsUniversalRMatrix R (universalRMatrix R) := inferInstance

/-- Over any nontrivial commutative ring $R$ with $2 \in R^\times$, Sweedler's universal $R$-matrix
is non-trivial: $(\mathcal{R}_0 : H_4(R) \otimes_R H_4(R)) \neq 1$. -/
theorem universalRMatrix_val_ne_one [Nontrivial R] :
    (universalRMatrix R : SweedlerFour R ⊗[R] SweedlerFour R) ≠ 1 := by
  intro h
  have hφ := congrArg ((TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map c1Hom cgHom) h
  rw [val_universalRMatrix, Algebra.TensorProduct.one_def] at hφ
  simp only [map_smul, map_add, map_sub, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, c1Hom_apply, cgHom_apply,
    one_c1, one_cg, g_c1, g_cg, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add, sub_zero] at hφ
  have h2 := congrArg (· * (2 : R)) hφ
  simp only [invOf_mul_self, zero_mul] at h2; exact one_ne_zero h2

/-- Unit-inequality form of `HopfAlgebra.SweedlerFour.universalRMatrix_val_ne_one`. -/
theorem universalRMatrix_ne_one [Nontrivial R] : universalRMatrix R ≠ 1 :=
  fun h ↦ universalRMatrix_val_ne_one (congrArg Units.val h)

/-- The Drinfeld element of `HopfAlgebra.SweedlerFour.universalRMatrix R` is $g \in H_4(R)$. -/
@[simp, grind =] theorem drinfeldElem_universalRMatrix :
    drinfeldElem R (universalRMatrix R) = (g : SweedlerFour R) := by
  rw [drinfeldElem_def, val_universalRMatrix, map_smul]
  simp only [map_add, map_sub, drinfeldElemMap_tmul, antipode_one, antipode_g,
    one_mul, mul_one, g_mul_g]
  have hg : (1 : SweedlerFour R) + g + g - 1 = (2 : R) • (g : SweedlerFour R) := by
    ext <;> simp; ring
  rw [hg, smul_smul, invOf_mul_self, one_smul]
end UniversalRMatrix
end SweedlerFour

section SeparationWitness
private abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)

private abbrev HV4 := MonoidAlgebra ℚ V4

private noncomputable def v4g : HV4 := MonoidAlgebra.of ℚ V4 (Multiplicative.ofAdd (1, 0))

private noncomputable def v4h : HV4 := MonoidAlgebra.of ℚ V4 (Multiplicative.ofAdd (0, 1))

private lemma v4g_mul_self : v4g * v4g = 1 := by simp only [v4g, ← map_mul, ← ofAdd_add]; rfl

private lemma v4h_mul_self : v4h * v4h = 1 := by simp only [v4h, ← map_mul, ← ofAdd_add]; rfl

private def zmod2Sign (x : ZMod 2) : ℚ := if x = 0 then 1 else -1

private lemma zmod2Sign_add (x y : ZMod 2) : zmod2Sign (x + y) = zmod2Sign x * zmod2Sign y := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  fin_cases x <;> fin_cases y
  · change zmod2Sign (0 + 0) = zmod2Sign 0 * zmod2Sign 0; simp [zmod2Sign]
  · change zmod2Sign (0 + 1) = zmod2Sign 0 * zmod2Sign 1; simp [zmod2Sign, h10]
  · change zmod2Sign (1 + 0) = zmod2Sign 1 * zmod2Sign 0; simp [zmod2Sign, h10]
  · change zmod2Sign (1 + 1) = zmod2Sign 1 * zmod2Sign 1; simp [zmod2Sign, h11, h10]

/-- Separation witness on $\mathbb{Q}[\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}]$: there
exists a quasitriangular universal $R$-matrix that is not triangular (`IsUniversalRMatrix` is
strictly weaker than `IsTriangularRMatrix`). -/
theorem exists_isUniversalRMatrix_and_not_isTriangularRMatrix :
    ∃ 𝓡 : (MonoidAlgebra ℚ (Multiplicative (ZMod 2 × ZMod 2)) ⊗[ℚ]
        MonoidAlgebra ℚ (Multiplicative (ZMod 2 × ZMod 2)))ˣ,
      IsUniversalRMatrix ℚ 𝓡 ∧ ¬ IsTriangularRMatrix ℚ 𝓡 := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let c : HV4 ⊗[ℚ] HV4 := (1 : HV4) ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] v4h + v4g ⊗ₜ[ℚ] 1 - v4g ⊗ₜ[ℚ] v4h
  have hmul : (⅟(2 : ℚ) • c) * (⅟(2 : ℚ) • c) = 1 := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, invFour_mul_self v4g_mul_self v4h_mul_self,
      smul_smul, show (⅟(2 : ℚ) : ℚ) = 2⁻¹ from invOf_eq_right_inv (by norm_num)]; norm_num
  let 𝓡 : (HV4 ⊗[ℚ] HV4)ˣ := ⟨⅟(2 : ℚ) • c, ⅟(2 : ℚ) • c, hmul, hmul⟩
  have hcg : comul (R := ℚ) v4g = v4g ⊗ₜ[ℚ] v4g := by simp [v4g]
  have hch : comul (R := ℚ) v4h = v4h ⊗ₜ[ℚ] v4h := by simp [v4h]
  have hhex := invFour_hexagons hcg hch v4g_mul_self v4h_mul_self
  refine ⟨𝓡, ⟨fun a ↦ ?_, hhex.1, hhex.2⟩, fun htri ↦ ?_⟩
  · have hc : Algebra.TensorProduct.comm ℚ HV4 HV4 (comul (R := ℚ) a) = comul (R := ℚ) a :=
      Coalgebra.comm_comul ℚ a
    rw [hc, mul_comm]
  · have heq : Algebra.TensorProduct.comm ℚ HV4 HV4 (𝓡 : HV4 ⊗[ℚ] HV4) = 𝓡 := by
      rw [← mul_one (Algebra.TensorProduct.comm ℚ HV4 HV4 (𝓡 : HV4 ⊗[ℚ] HV4)),
        ← Units.mul_inv 𝓡, ← mul_assoc, htri.comm_mul_self, one_mul]; rfl
    let χ₁ : HV4 →ₐ[ℚ] ℚ := MonoidAlgebra.lift ℚ ℚ V4
      ⟨⟨fun m ↦ zmod2Sign (Multiplicative.toAdd m).1, rfl⟩,
        fun a b ↦ zmod2Sign_add (Multiplicative.toAdd a).1 (Multiplicative.toAdd b).1⟩
    let χ₂ : HV4 →ₐ[ℚ] ℚ := MonoidAlgebra.lift ℚ ℚ V4
      ⟨⟨fun m ↦ zmod2Sign (Multiplicative.toAdd m).2, rfl⟩,
        fun a b ↦ zmod2Sign_add (Multiplicative.toAdd a).2 (Multiplicative.toAdd b).2⟩
    let φ : HV4 ⊗[ℚ] HV4 →ₐ[ℚ] ℚ := Algebra.TensorProduct.productMap χ₁ χ₂
    have hφ := congrArg φ heq
    change φ (Algebra.TensorProduct.comm ℚ HV4 HV4 (⅟(2 : ℚ) • c)) = φ (⅟(2 : ℚ) • c) at hφ
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h1g : χ₁ v4g = -1 := by simp [χ₁, v4g, zmod2Sign, h10]
    have h1h : χ₁ v4h = 1 := by simp [χ₁, v4h, zmod2Sign]
    have h2g : χ₂ v4g = 1 := by simp [χ₂, v4g, zmod2Sign]
    have h2h : χ₂ v4h = -1 := by simp [χ₂, v4h, zmod2Sign, h10]
    have h2i : (⅟(2 : ℚ) : ℚ) = 2⁻¹ := invOf_eq_right_inv (by norm_num)
    have hLHS : φ (Algebra.TensorProduct.comm ℚ HV4 HV4 (⅟(2 : ℚ) • c)) = 1 := by
      simp only [φ, c, map_smul, map_add, map_sub, Algebra.TensorProduct.comm_tmul,
        Algebra.TensorProduct.productMap_apply_tmul, map_one, h1h, h2g, smul_eq_mul, h2i]; norm_num
    have hRHS : φ (⅟(2 : ℚ) • c) = -1 := by
      simp only [φ, c, map_smul, map_add, map_sub, Algebra.TensorProduct.productMap_apply_tmul,
        map_one, h1g, h2h, smul_eq_mul, h2i]; norm_num
    rw [hLHS, hRHS] at hφ; norm_num at hφ
end SeparationWitness
end HopfAlgebra
