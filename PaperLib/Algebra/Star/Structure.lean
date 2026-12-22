module

public import PaperLib.Algebra.Star.VeryProper
public import TauCeti.Algebra.Quaternion.Basic

import PaperLib.Algebra.DivisionRing.FrobeniusReal
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# Structure Theorem for Very Proper $*$-Algebras and Weighted Frobenius Inner Products

Wedderburn--Artin $*$-algebra structure theorem for finite-dimensional very proper unital
$*$-algebras over $\mathbb{R}$ and $\mathbb{C}$, commutative specializations, and weighted
Frobenius inner-product representations for adjoint-compatible inner products (Ambrose--Ingelstam).

## Main declarations

* `StarAlgebra.RealDivKind`, `StarAlgebra.RealDivKind.Carrier`: real division $*$-algebra kinds
  ($\mathbb{R}$, $\mathbb{C}$, $\mathbb{H}[\mathbb{R}]$) with canonical instances.
* `StarAlgebra.exists_starAlgEquiv_pi_matrix_real`, `exists_starAlgEquiv_pi_matrix_complex`:
  Wedderburn--Artin $*$-isomorphism to $\prod_\rho \mathrm{M}_{d_\rho}(D_\rho)$.
* `StarAlgebra.comm_block_size_eq_one_and_ne_quaternion`, `comm_block_size_eq_one_complex`,
  `exists_starAlgEquiv_pi_real_or_complex_of_comm`, `exists_starAlgEquiv_pi_complex_of_comm`.
* `StarAlgebra.exists_pos_weights_inner_eq_real`, `exists_pos_weights_frobenius_inner_eq_real`,
  `exists_pos_weights_inner_eq_complex`, `exists_pos_weights_frobenius_inner_eq_complex`,
  `exists_starAlgEquiv_and_pos_weights_real`, `exists_starAlgEquiv_and_pos_weights_complex`,
  `isAdjointInnerProduct_of_weighted_frobenius_real`, `_complex`.
* `StarAlgebra.quaternion_not_comm_witness`, `matrix_two_real_not_comm_witness`.
-/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace Matrix Quaternion
open PaperLib (IsVeryProperStar)
open PaperLib.StarAlgebra (IsAdjointInnerProduct)

namespace StarAlgebra

/-! ### Canonical real division $*$-algebra block kinds -/

/-- The three associative real division $*$-algebra types (`ℝ`, `ℂ`, `ℍ[ℝ]`). -/
inductive RealDivKind : Type
  | real | complex | quaternion
  deriving DecidableEq

/-- Carrier type of each real division $*$-algebra kind (`ℝ`, `ℂ`, or `ℍ[ℝ]`). -/
abbrev RealDivKind.Carrier : RealDivKind → Type
  | .real => ℝ | .complex => ℂ | .quaternion => ℍ[ℝ]

namespace RealDivKind

/-- `RealDivKind` has three elements: `.real`, `.complex`, `.quaternion`. -/
instance instFintype : Fintype RealDivKind :=
  ⟨{.real, .complex, .quaternion}, fun x ↦ by cases x <;> simp⟩

/-- Canonical `NormedDivisionRing` instance on `k.Carrier` (`ℝ`, `ℂ`, or `ℍ[ℝ]`). -/
noncomputable instance instNormedDivisionRingCarrier (k : RealDivKind) :
    NormedDivisionRing k.Carrier := by cases k <;> exact inferInstance

/-- Canonical `InnerProductSpace ℝ` instance on `k.Carrier`. -/
noncomputable instance instInnerProductSpaceRealCarrier (k : RealDivKind) :
    InnerProductSpace ℝ k.Carrier := by cases k <;> exact inferInstance

/-- Canonical `SMulCommClass ℝ` instance on `k.Carrier`. -/
instance instSMulCommClassRealCarrier (k : RealDivKind) :
    SMulCommClass ℝ k.Carrier k.Carrier := by cases k <;> exact inferInstance

/-- Canonical `IsScalarTower ℝ` instance on `k.Carrier`. -/
instance instIsScalarTowerRealCarrier (k : RealDivKind) :
    IsScalarTower ℝ k.Carrier k.Carrier := by cases k <;> exact inferInstance

/-- Canonical `Algebra ℝ` instance on `k.Carrier`, sharing `instInnerProductSpaceRealCarrier`. -/
noncomputable instance instAlgebraRealCarrier (k : RealDivKind) : Algebra ℝ k.Carrier :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

/-- Canonical `Module.Finite ℝ` instance on `k.Carrier`. -/
instance instModuleFiniteRealCarrier (k : RealDivKind) : Module.Finite ℝ k.Carrier := by
  cases k <;> exact inferInstance

/-- Canonical `StarRing` instance on `k.Carrier`. -/
noncomputable instance instStarRingCarrier (k : RealDivKind) : StarRing k.Carrier := by
  cases k <;> exact inferInstance

/-- Canonical `StarModule ℝ` instance on `k.Carrier`. -/
instance instStarModuleRealCarrier (k : RealDivKind) : StarModule ℝ k.Carrier := by
  cases k <;> exact inferInstance

/-- Canonical `IsVeryProperStar` instance on `k.Carrier`. -/
instance instIsVeryProperStarCarrier (k : RealDivKind) : IsVeryProperStar k.Carrier := by
  cases k <;> exact inferInstance

/-- Canonical `IsAdjointInnerProduct ℝ` instance on `k.Carrier`. -/
instance instIsAdjointInnerProductRealCarrier (k : RealDivKind) :
    IsAdjointInnerProduct ℝ k.Carrier := by cases k <;> exact inferInstance

end RealDivKind

/-! ### Central idempotent splitting and simple very proper $*$-algebras -/

section InternalStructure

private lemma starAlgEquiv_ext {F A B : Type*} [Ring A] [Ring B] [SMul F A] [SMul F B]
    [StarRing A] [StarRing B] (π : A ≃⋆ₐ[F] B) {x y : A} (h : π x = π y) : x = y := by
  simpa using congrArg π.symm h

private lemma central_idempotent_matrix_eq_zero_or_one {n : ℕ} [NeZero n] {D : Type*}
    [DivisionRing D] {M : Matrix (Fin n) (Fin n) D}
    (hcomm : ∀ X : Matrix (Fin n) (Fin n) D, M * X = X * M) (hidem : M * M = M) :
    M = 0 ∨ M = 1 := by
  have hoff (i j : Fin n) (hij : i ≠ j) : M i j = 0 :=
    Matrix.row_eq_zero_of_commute_single (i := j) (hcomm _).symm hij.symm
  have hdiag (i j : Fin n) : M i i = M j j := by
    simpa [Matrix.mul_single_apply_same, Matrix.single_mul_apply_same] using
      congrFun (congrFun (hcomm (Matrix.single i j (1 : D))) i) j
  set c : D := M 0 0
  have hM : M = Matrix.diagonal (fun _ ↦ c) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [c, hdiag i 0]
    · simp [hij, hoff i j hij]
  have hc2 : c * c = c := by
    have h0 := congrFun (congrFun hidem 0) 0
    rw [hM, Matrix.diagonal_mul_diagonal] at h0; simpa [c] using h0
  rcases (mul_eq_zero.mp (show c * (c - 1) = 0 by rw [mul_sub, mul_one, hc2, sub_self])).imp_right
      sub_eq_zero.mp with hc0 | hc1
  · left; ext i j; rw [hM]; by_cases hij : i = j <;> simp [hij, hc0]
  · right; ext i j; rw [hM]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, hc1]

section PiBlocks

variable {F K : Type*} [Field F] [Ring K] [Algebra F K] {ℓ : ℕ} {D : Fin ℓ → Type*}
  {m : Fin ℓ → ℕ} [∀ ρ, DivisionRing (D ρ)] [∀ ρ, Algebra F (D ρ)]
  (ψ : K ≃ₐ[F] ∀ ρ : Fin ℓ, Matrix (Fin (m ρ)) (Fin (m ρ)) (D ρ))

private lemma pi_single_one_mul (ρ : Fin ℓ) (M : Matrix (Fin (m ρ)) (Fin (m ρ)) (D ρ)) :
    ψ.symm (Pi.single ρ 1) * ψ.symm (Pi.single ρ M) = ψ.symm (Pi.single ρ M) ∧
    ψ.symm (Pi.single ρ M) * ψ.symm (Pi.single ρ 1) = ψ.symm (Pi.single ρ M) := by
  constructor <;> · apply ψ.injective; funext τ
                    simp only [map_mul, Pi.mul_apply, AlgEquiv.apply_symm_apply]
                    by_cases h : τ = ρ; · subst h; simp
                    · simp [Pi.single_eq_of_ne h]

private lemma pi_single_one_idem (ρ : Fin ℓ) : IsIdempotentElem (ψ.symm (Pi.single ρ 1)) :=
  (pi_single_one_mul ψ ρ 1).1

private lemma pi_single_one_central (ρ : Fin ℓ) (x : K) :
    ψ.symm (Pi.single ρ 1) * x = x * ψ.symm (Pi.single ρ 1) := by
  apply ψ.injective; funext τ; simp only [map_mul, Pi.mul_apply, AlgEquiv.apply_symm_apply]
  by_cases h : τ = ρ; · subst h; simp
  · simp [Pi.single_eq_of_ne h]

private lemma pi_single_one_orth {σ τ : Fin ℓ} (h : σ ≠ τ) :
    ψ.symm (Pi.single σ 1) * ψ.symm (Pi.single τ 1) = 0 := by
  apply ψ.injective; funext ν
  simp only [map_mul, Pi.mul_apply, AlgEquiv.apply_symm_apply, map_zero, Pi.zero_apply]
  by_cases h1 : ν = σ; · subst h1; simp [Pi.single_eq_of_ne h]
  · simp [Pi.single_eq_of_ne h1]

private lemma star_central_block_idempotent_eq_self [StarRing K] [IsVeryProperStar K]
    (hm : ∀ ρ, NeZero (m ρ)) (ρ : Fin ℓ) :
    star (ψ.symm (Pi.single ρ 1)) = ψ.symm (Pi.single ρ 1) := by
  have _ : IsProperStar K := IsVeryProperStar.toIsProperStar K
  let e : Fin ℓ → K := fun σ ↦ ψ.symm (Pi.single σ 1)
  have he_ne (σ : Fin ℓ) : e σ ≠ 0 := fun h0 ↦ by
    have _ := hm σ; have h := congrFun (congrFun (congrFun (congrArg ψ h0) σ) 0) 0; simp [e] at h
  have hsc (σ τ : Fin ℓ) : ψ (star (e σ)) τ = 0 ∨ ψ (star (e σ)) τ = 1 := by
    have _ := hm τ
    refine central_idempotent_matrix_eq_zero_or_one (fun X ↦ ?_) ?_
    · have hc := congrArg star (pi_single_one_central ψ σ (star (ψ.symm (Pi.single τ X))))
      simp only [star_mul, star_star] at hc; simpa using (congrFun (congrArg ψ hc) τ).symm
    · have hid : star (e σ) * star (e σ) = star (e σ) := by
        rw [← star_mul, (pi_single_one_idem ψ σ).eq]
      simpa using congrFun (congrArg ψ hid) τ
  apply ψ.injective; funext τ; simp only [AlgEquiv.apply_symm_apply]
  by_cases h : τ = ρ
  · subst h; rw [Pi.single_eq_same]
    refine (hsc τ τ).resolve_left fun h0 ↦ he_ne τ
      (IsProperStar.eq_zero_of_star_mul_self_eq_zero (by
        apply ψ.injective; funext ν; simp only [map_mul, Pi.mul_apply, map_zero, Pi.zero_apply]
        by_cases hν : ν = τ; · subst hν; rw [h0, zero_mul]
        · simp [e, Pi.single_eq_of_ne hν]))
  · rw [Pi.single_eq_of_ne h]
    refine (hsc ρ τ).resolve_right fun h1 ↦ he_ne τ
      (IsProperStar.eq_zero_of_star_mul_self_eq_zero ?_)
    have hmul : e τ * star (e ρ) = e τ := by
      apply ψ.injective; funext ν; simp only [map_mul, Pi.mul_apply]
      by_cases hν : ν = τ; · subst hν; rw [h1, mul_one]
      · simp [e, Pi.single_eq_of_ne hν]
    have hms : e ρ * star (e τ) = star (e τ) := by
      simpa [star_mul, star_star] using congrArg star hmul
    rw [← pi_single_one_central ψ τ, ← hms, ← mul_assoc, pi_single_one_orth ψ h, zero_mul]

private lemma block_corner_algEquiv (ρ : Fin ℓ)
    (he : IsIdempotentElem (ψ.symm (Pi.single ρ 1))) :
    Nonempty (he.Corner ≃ₐ[F] Matrix (Fin (m ρ)) (Fin (m ρ)) (D ρ)) :=
  ⟨{ toFun := fun x ↦ ψ x.val ρ
     invFun := fun M ↦ ⟨ψ.symm (Pi.single ρ M),
       (Subsemigroup.mem_corner_iff he).2 (pi_single_one_mul ψ ρ M)⟩
     left_inv := fun x ↦ Subtype.ext (by
       apply ψ.injective; funext τ; simp only [AlgEquiv.apply_symm_apply]
       have hx := congrFun (congrArg ψ (he.corner_val_mul x)) τ
       simp only [map_mul, Pi.mul_apply, AlgEquiv.apply_symm_apply] at hx
       by_cases h : τ = ρ; · subst h; simp
       · rw [Pi.single_eq_of_ne h]; simpa [Pi.single_eq_of_ne h] using hx)
     right_inv := fun _ ↦ by simp
     map_mul' := fun x y ↦ by
       change ψ (x.val * y.val) ρ = ψ x.val ρ * ψ y.val ρ; rw [map_mul]; rfl
     map_add' := fun x y ↦ by
       change ψ (x.val + y.val) ρ = ψ x.val ρ + ψ y.val ρ; rw [map_add]; rfl
     map_smul' := fun r x ↦ by
       change ψ (r • x.val) ρ = r • ψ x.val ρ
       rw [map_smul, Pi.smul_apply] }⟩

end PiBlocks

private lemma exists_selfAdjoint_minimal_idempotent {F A D' : Type*} [Field F] [Ring A]
    [Algebra F A] [StarRing A] [IsVeryProperStar A] [DivisionRing D'] [Algebra F D']
    {n : ℕ} [NeZero n] (φ : A ≃ₐ[F] Matrix (Fin n) (Fin n) D') :
    let p₀ : A := φ.symm (Matrix.single (0 : Fin n) 0 1)
    ∃ p : A, p ≠ 0 ∧ IsIdempotentElem p ∧ star p = p ∧
      p₀ * p = p₀ ∧ p * p₀ = p := by
  have _ : IsProperStar A := IsVeryProperStar.toIsProperStar A
  intro p₀
  have hp₀_idem : p₀ * p₀ = p₀ := by apply φ.injective; simp [p₀]
  have hp₀_ne : p₀ ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrFun (congrArg φ h0) 0) 0; simp [p₀] at h
  have hcorner (x : A) : p₀ * x * p₀ = φ.symm (Matrix.single (0 : Fin n) 0 (φ x 0 0)) := by
    apply φ.injective; simp [p₀]
  set b : A := p₀ * star p₀ * p₀
  have hb_ne : b ≠ 0 := fun hb0 ↦ hp₀_ne (IsProperStar.eq_zero_of_star_mul_self_eq_zero
    (IsProperStar.eq_zero_of_star_mul_self_eq_zero (by
      calc star (star p₀ * p₀) * (star p₀ * p₀) = star p₀ * b := by
              simp only [b, star_mul, star_star, mul_assoc]
        _ = 0 := by rw [hb0, mul_zero])))
  have hb_abs : p₀ * b * p₀ = b := by
    calc p₀ * b * p₀ = (p₀ * p₀) * star p₀ * (p₀ * p₀) := by simp only [b, mul_assoc]
      _ = b := by rw [hp₀_idem]
  have hb00_ne : φ b 0 0 ≠ 0 := fun h0 ↦
    hb_ne (by rw [← hb_abs, hcorner b, h0, Matrix.single_zero, map_zero])
  set c : A := φ.symm (Matrix.single (0 : Fin n) 0 (φ b 0 0)⁻¹)
  have hp₀_c : p₀ * c = c := by apply φ.injective; simp [p₀, c]
  have hbc : b * c = p₀ := by
    apply φ.injective; rw [map_mul, hb_abs.symm.trans (hcorner b)]
    simp [p₀, c, mul_inv_cancel₀ hb00_ne]
  set p : A := star p₀ * c * p₀
  have hsp₀_p : star p₀ * p = p := by simp only [p, ← mul_assoc, ← star_mul, hp₀_idem]
  have hright (x : A) (hx : x * p₀ = x) : x * p = x := by
    calc x * p = (x * p₀) * (star p₀ * (p₀ * c) * p₀) := by rw [hx, hp₀_c]
      _ = x * ((b * c) * p₀) := by simp only [b, mul_assoc]
      _ = x := by rw [hbc, hp₀_idem, hx]
  have hsp_p : star p * p = star p :=
    hright (star p) (by simpa [star_mul, star_star] using congrArg star hsp₀_p)
  have hstar_p : star p = p :=
    hsp_p.symm.trans (by simpa [star_mul, star_star] using congrArg star hsp_p)
  have hp₀p : p₀ * p = p₀ := hright p₀ hp₀_idem
  exact ⟨p, fun hp0 ↦ hp₀_ne (by rw [← hp₀p, hp0, mul_zero]),
    by simpa [IsIdempotentElem, hstar_p] using hsp_p, hstar_p, hp₀p,
    by simp only [p, mul_assoc, hp₀_idem]⟩

@[instance_reducible]
private def cornerStarRing {A : Type*} [Ring A] [StarRing A] {p : A} (hp : IsIdempotentElem p)
    (hsp : star p = p) : StarRing hp.Corner where
  star x := ⟨star x.val, (Subsemigroup.mem_corner_iff hp).2
    ⟨by have h := congrArg star (hp.corner_val_mul x); rwa [star_mul, hsp] at h,
     by have h := congrArg star (hp.mul_corner_val x); rwa [star_mul, hsp] at h⟩⟩
  star_involutive x := Subtype.ext (star_star x.val)
  star_mul x y := Subtype.ext (star_mul x.val y.val)
  star_add x y := Subtype.ext (star_add x.val y.val)

private lemma corner_props {F A : Type*} [Field F] [StarRing F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [StarRing A] [StarModule F A] [IsVeryProperStar A]
    {p : A} (hp : IsIdempotentElem p) (hsp : star p = p) :
    let _ := cornerStarRing hp hsp
    StarModule F hp.Corner ∧ IsVeryProperStar hp.Corner ∧ FiniteDimensional F hp.Corner := by
  let _ := cornerStarRing hp hsp
  refine ⟨⟨fun c x ↦ Subtype.ext (star_smul c x.val)⟩,
    PaperLib.isVeryProperStar_of_injective_starRingHom
      { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
        map_mul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl : hp.Corner →⋆ₙ+* A }
      Subtype.val_injective,
    FiniteDimensional.of_injective
      { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl :
        hp.Corner →ₗ[F] A } Subtype.val_injective⟩

@[instance_reducible]
private noncomputable def cornerDivisionRing {F A D' : Type*} [Field F] [Ring A] [Algebra F A]
    [DivisionRing D'] [Algebra F D'] {n : ℕ} [NeZero n]
    (φ : A ≃ₐ[F] Matrix (Fin n) (Fin n) D') {p : A} (hp_ne : p ≠ 0) (hp : IsIdempotentElem p)
    (hp₀p : φ.symm (Matrix.single (0 : Fin n) 0 1) * p =
      φ.symm (Matrix.single (0 : Fin n) 0 1))
    (hpp₀ : p * φ.symm (Matrix.single (0 : Fin n) 0 1) = p) : DivisionRing hp.Corner := by
  classical
  set p₀ : A := φ.symm (Matrix.single (0 : Fin n) 0 1)
  have hp₀_idem : p₀ * p₀ = p₀ := by apply φ.injective; simp [p₀]
  have hxp₀ (x : hp.Corner) : x.val * p₀ = x.val := by
    rw [← hp.corner_val_mul x, mul_assoc, hpp₀]
  have hsingle_p (d : D') :
      φ.symm (Matrix.single (0 : Fin n) 0 d) * p = φ.symm (Matrix.single (0 : Fin n) 0 d) := by
    rw [← show φ.symm (Matrix.single (0 : Fin n) 0 d) * p₀ =
      φ.symm (Matrix.single (0 : Fin n) 0 d) by apply φ.injective; simp [p₀], mul_assoc, hp₀p]
  have hp₀_x (x : hp.Corner) :
      p₀ * x.val = φ.symm (Matrix.single (0 : Fin n) 0 (φ (p₀ * x.val) 0 0)) := by
    apply φ.injective
    rw [← show p₀ * (p₀ * x.val) * p₀ = p₀ * x.val by
      rw [← mul_assoc p₀, hp₀_idem, mul_assoc, hxp₀]]
    simp [p₀]
  let eD : hp.Corner ≃+* D' :=
    { toFun := fun x ↦ φ (p₀ * x.val) 0 0
      invFun := fun d ↦ ⟨p * φ.symm (Matrix.single (0 : Fin n) 0 d),
        (Subsemigroup.mem_corner_iff hp).2
          ⟨by rw [← mul_assoc, hp.eq], by rw [mul_assoc, hsingle_p]⟩⟩
      left_inv := fun x ↦ Subtype.ext (by
        change p * φ.symm (Matrix.single (0 : Fin n) 0 (φ (p₀ * x.val) 0 0)) = x.val
        rw [← hp₀_x x, ← mul_assoc, hpp₀, hp.mul_corner_val])
      right_inv := fun d ↦ by
        change φ (p₀ * (p * φ.symm (Matrix.single (0 : Fin n) 0 d))) 0 0 = d
        rw [← mul_assoc, hp₀p]; simp [p₀]
      map_mul' := fun x y ↦ by
        have hm : p₀ * (x.val * y.val) = (p₀ * x.val) * (p₀ * y.val) := by
          conv_lhs => rw [← hxp₀ x]
          simp only [mul_assoc]
        change φ (p₀ * (x.val * y.val)) 0 0 = φ (p₀ * x.val) 0 0 * φ (p₀ * y.val) 0 0
        rw [hm, hp₀_x x, hp₀_x y, ← map_mul]; simp
      map_add' := fun x y ↦ by
        change φ (p₀ * (x.val + y.val)) 0 0 = φ (p₀ * x.val) 0 0 + φ (p₀ * y.val) 0 0
        rw [mul_add, map_add]; rfl }
  exact
    { (inferInstance : Ring hp.Corner) with
      inv := fun x ↦ eD.symm (eD x)⁻¹
      mul_inv_cancel := fun x hx ↦ by
        apply eD.injective; rw [map_mul, eD.apply_symm_apply, map_one]
        exact mul_inv_cancel₀ fun h0 ↦ hx (eD.injective (h0.trans (map_zero eD).symm))
      inv_zero := by simp [map_zero]
      nnqsmul := _, qsmul := _
      exists_pair_ne := ⟨1, 0, fun h ↦ hp_ne (congrArg Subtype.val h)⟩ }

private lemma exists_starAlgEquiv_matrix_of_cornerEquiv {F A D' D : Type*} [RCLike F] [Ring A]
    [Algebra F A] [FiniteDimensional F A] [StarRing A] [StarModule F A] [IsVeryProperStar A]
    [DivisionRing D'] [Algebra F D'] {n : ℕ}
    (φ : A ≃ₐ[F] Matrix (Fin n) (Fin n) D') {p : A} (hp_ne : p ≠ 0) (hp : IsIdempotentElem p)
    (hsp : star p = p) [DivisionRing D] [Algebra F D] [StarRing D]
    (hself : ∀ z : D, star z = z → ∃ r : ℝ, z = algebraMap ℝ F r • (1 : D))
    (θ : let _ := cornerStarRing hp hsp; hp.Corner ≃⋆ₐ[F] D) :
    ∃ d : ℕ, 0 < d ∧ Nonempty (A ≃⋆ₐ[F] Matrix (Fin d) (Fin d) D) := by
  classical
  let _ := cornerStarRing hp hsp
  have _ : IsProperStar A := IsVeryProperStar.toIsProperStar A
  have hnorm (u : A) (hup : u * p = u) (hu_ne : u ≠ 0) :
      ∃ c : F, star c = c ∧ c ≠ 0 ∧ star (c • u) * (c • u) = p := by
    let uu : hp.Corner := ⟨star u * u, (Subsemigroup.mem_corner_iff hp).2
      ⟨by rw [← hsp, ← mul_assoc, ← star_mul, hup], by rw [mul_assoc, hup]⟩⟩
    obtain ⟨r, hr⟩ := hself (θ uu) (by
      rw [← map_star]; exact congrArg θ (Subtype.ext (by
        change star (star u * u) = star u * u; rw [star_mul, star_star])))
    have huu_eq : star u * u = (algebraMap ℝ F r) • p :=
      congrArg Subtype.val (show uu = (algebraMap ℝ F r) • (1 : hp.Corner) by
        simpa [map_smul, map_one] using congrArg θ.symm hr)
    have hr_pos : 0 < r := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [map_zero, zero_smul] at huu_eq
        exact hu_ne (IsProperStar.eq_zero_of_star_mul_self_eq_zero huu_eq)
      · let a : A := algebraMap ℝ F (Real.sqrt (-r)) • p
        have hsum : ∑ i : Fin 2, star (![a, u] i) * ![a, u] i = 0 := by
          rw [Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, a, star_smul, RCLike.star_def,
            RCLike.conj_ofReal, hsp, smul_mul_smul_comm, hp.eq, huu_eq, ← map_mul,
            Real.mul_self_sqrt (by linarith : 0 ≤ -r), map_neg, neg_smul, neg_add_cancel]
        exact hu_ne (IsVeryProperStar.eq_zero_of_sum_star_mul_self_eq_zero ![a, u] hsum 1)
    set t : ℝ := (Real.sqrt r)⁻¹
    refine ⟨algebraMap ℝ F t, by rw [RCLike.star_def, RCLike.conj_ofReal], fun h0 ↦
      inv_ne_zero (Real.sqrt_pos.mpr hr_pos).ne'
        ((map_eq_zero_iff (algebraMap ℝ F) (RingHom.injective _)).mp h0), ?_⟩
    rw [star_smul, RCLike.star_def, RCLike.conj_ofReal, smul_mul_smul_comm, huu_eq, smul_smul,
      ← map_mul, ← map_mul, show t * t * r = 1 by
        simp only [t, ← mul_inv, Real.mul_self_sqrt hr_pos.le, inv_mul_cancel₀ hr_pos.ne'],
      map_one, one_smul]
  let P (k : ℕ) : Prop :=
    ∃ e : Fin k → A, (∀ i, e i * p = e i) ∧
      (∀ i j, star (e i) * e j = if i = j then p else 0)
  have hP0 : P 0 := ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have hbound : ∀ k, P k → k ≤ Module.finrank F A := fun k ⟨e, _, horth⟩ ↦ by
    have hli : LinearIndependent F e := by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have hmul := congrArg (fun x ↦ star (e i) * x) hg
      rw [Finset.mul_sum, mul_zero, Finset.sum_eq_single i] at hmul
      · rw [mul_smul_comm, horth i i, ite_eq_left rfl] at hmul
        exact (smul_eq_zero.mp hmul).resolve_right hp_ne
      · intro j _ hji; rw [mul_smul_comm, horth i j, ite_eq_right hji.symm, smul_zero]
      · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
    simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
  let d : ℕ := Nat.findGreatest P (Module.finrank F A)
  obtain ⟨e, hep, horth⟩ := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax (w : A) (hwp : w * p = w) (hwo : ∀ i : Fin d, star (e i) * w = 0) : w = 0 := by
    by_contra hw_ne
    obtain ⟨c, hsc, _, hcu⟩ := hnorm w hwp hw_ne
    let e' : Fin (d + 1) → A := Fin.snoc e (c • w)
    have hPsucc : P (d + 1) := by
      refine ⟨e', fun i ↦ Fin.lastCases (by simp [e', hwp])
        (fun k ↦ by simp [e', hep k]) i, fun i j ↦ ?_⟩
      refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
      · simpa [e'] using hcu
      · intro k
        have h : star w * e k = 0 := by simpa [star_mul, star_star] using congrArg star (hwo k)
        simp [e', (Fin.castSucc_lt_last k).ne', star_smul, hsc, h]
      · intro k; simp [e', (Fin.castSucc_lt_last k).ne, hwo k]
      · intro k l; simp [e', horth l k]
    exact absurd (Nat.le_findGreatest (hbound (d + 1) hPsucc) hPsucc) (by omega)
  have hd_pos : 0 < d := by
    by_contra h0; exact hp_ne (hmax p hp.eq fun i ↦ absurd i.isLt (by omega))
  have hres : ∑ i : Fin d, e i * star (e i) = 1 := by
    have hcomp (u : A) (hup : u * p = u) : u = ∑ i : Fin d, e i * (star (e i) * u) := by
      set w : A := u - ∑ i : Fin d, e i * (star (e i) * u)
      refine sub_eq_zero.mp (hmax w (by simp only [w, sub_mul, hup, Finset.sum_mul, mul_assoc])
        fun j ↦ ?_)
      simp only [w, mul_sub, Finset.mul_sum]; rw [Finset.sum_eq_single j]
      · rw [← mul_assoc (star (e j)), horth j j, ite_eq_left rfl, ← mul_assoc, ← hsp,
          ← star_mul, hep j, sub_self]
      · intro i _ hij; rw [← mul_assoc (star (e j)), horth j i, ite_eq_right hij.symm, zero_mul]
      · exact fun hj ↦ (hj (Finset.mem_univ j)).elim
    set q : A := 1 - ∑ i : Fin d, e i * star (e i)
    have hqxp (x : A) : q * x * p = 0 := by
      have h1 := hcomp (x * p) (by rw [mul_assoc, hp.eq])
      simp only [q, sub_mul, one_mul, Finset.sum_mul, mul_assoc]; rw [← h1, sub_self]
    have hex : ∃ r s : Fin n, φ p r s ≠ 0 := by
      by_contra hall; push Not at hall
      exact hp_ne (φ.injective ((Matrix.ext fun r s ↦ hall r s).trans (map_zero φ).symm))
    obtain ⟨r, s, hrs⟩ := hex
    refine (sub_eq_zero.mp (φ.injective (Matrix.ext fun a b ↦ ?_))).symm
    rw [map_zero, Matrix.zero_apply]
    have hx := congrFun (congrFun (congrArg φ (hqxp (φ.symm (Matrix.single b r (1 : D'))))) a) s
    simp only [map_mul, AlgEquiv.apply_symm_apply, map_zero, Matrix.zero_apply] at hx
    have hmul : (φ q * Matrix.single b r (1 : D') * φ p) a s = φ q a b * φ p r s := by
      rw [Matrix.mul_apply, Finset.sum_eq_single r]
      · rw [Matrix.mul_single_apply_same, mul_one]
      · intro k _ hkr; rw [Matrix.mul_single_apply_of_ne (hbj := hkr), zero_mul]
      · exact fun hr ↦ (hr (Finset.mem_univ r)).elim
    rw [hmul] at hx; exact (mul_eq_zero.mp hx).resolve_right hrs
  have hpe_star (i : Fin d) : p * star (e i) = star (e i) := by rw [← hsp, ← star_mul, hep i]
  let entry (a : A) (i j : Fin d) : hp.Corner :=
    ⟨star (e i) * a * e j, (Subsemigroup.mem_corner_iff hp).2
      ⟨by rw [← mul_assoc, ← mul_assoc, hpe_star i], by rw [mul_assoc, hep j]⟩⟩
  refine ⟨d, hd_pos, ⟨{
    toFun := fun a ↦ Matrix.of fun i j ↦ θ (entry a i j)
    invFun := fun M ↦ ∑ i : Fin d, ∑ j : Fin d, e i * (θ.symm (M i j)).val * star (e j)
    left_inv := fun a ↦ by
      simp only [Matrix.of_apply, StarAlgEquiv.symm_apply_apply]
      change ∑ i : Fin d, ∑ j : Fin d, e i * (star (e i) * a * e j) * star (e j) = a
      have hi (i : Fin d) :
          ∑ j : Fin d, e i * (star (e i) * a * e j) * star (e j) = e i * star (e i) * a := by
        simpa only [Finset.mul_sum, mul_assoc, mul_one] using
          congrArg (e i * star (e i) * a * ·) hres
      simp_rw [hi]; rw [← Finset.sum_mul, hres, one_mul]
    right_inv := fun M ↦ by
      ext i j; simp only [Matrix.of_apply]
      suffices hval : entry (∑ k, ∑ l, e k * (θ.symm (M k l)).val * star (e l)) i j =
          θ.symm (M i j) by rw [hval, StarAlgEquiv.apply_symm_apply]
      apply Subtype.ext
      change star (e i) * (∑ k, ∑ l, e k * (θ.symm (M k l)).val * star (e l)) * e j =
        (θ.symm (M i j)).val
      have hterm (k l : Fin d) (x : A) : star (e i) * (e k * x * star (e l)) * e j =
          (star (e i) * e k) * x * (star (e l) * e j) := by simp only [mul_assoc]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i]
      · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j]
        · rw [hterm]; simp [horth, hp.mul_corner_val, hp.corner_val_mul]
        · exact fun l _ hlj ↦ by rw [hterm]; simp [horth l j, hlj]
        · exact fun hj ↦ (hj (Finset.mem_univ j)).elim
      · intro k _ hki; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_eq_zero fun l _ ↦ by rw [hterm]; simp [horth i k, hki.symm]
      · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
    map_mul' := fun a b ↦ by
      ext i j; simp only [Matrix.of_apply, Matrix.mul_apply, ← map_mul, ← map_sum]
      congr 1; apply Subtype.ext
      have hsum_val (s : Finset (Fin d)) (g : Fin d → hp.Corner) :
          (∑ k ∈ s, g k).val = ∑ k ∈ s, (g k).val := by
        induction s using Finset.induction_on with
        | empty => rfl
        | insert x s hx ih =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx]; exact congrArg ((g x).val + ·) ih
      change star (e i) * (a * b) * e j = (∑ k : Fin d, entry a i k * entry b k j).val
      rw [hsum_val]
      have h1 : star (e i) * a * (∑ k : Fin d, e k * star (e k)) * b * e j =
          star (e i) * (a * b) * e j := by rw [hres, mul_one]; simp only [mul_assoc]
      rw [← h1, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by
        change star (e i) * a * (e k * star (e k)) * b * e j =
          (entry a i k).val * (entry b k j).val
        simp only [entry, mul_assoc]
    map_add' := fun a b ↦ by
      ext i j; simp only [Matrix.of_apply, Matrix.add_apply, ← map_add]
      congr 1; apply Subtype.ext
      change star (e i) * (a + b) * e j = star (e i) * a * e j + star (e i) * b * e j
      rw [mul_add, add_mul]
    map_smul' := fun c a ↦ by
      ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, ← map_smul]
      congr 1; apply Subtype.ext
      change star (e i) * (c • a) * e j = c • (star (e i) * a * e j)
      rw [mul_smul_comm, smul_mul_assoc]
    map_star' := fun a ↦ by
      ext i j
      simp only [Matrix.of_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        ← map_star]
      congr 1; exact Subtype.ext (by
        change star (e i) * star a * e j = star (star (e j) * a * e i)
        rw [star_mul, star_mul, star_star, mul_assoc]) }⟩⟩

private lemma selfAdjoint_realDivKind_eq_smul_one (k : RealDivKind) (z : k.Carrier)
    (hz : star z = z) : ∃ r : ℝ, z = r • (1 : k.Carrier) := by
  cases k with
  | real => exact ⟨z, by simp⟩
  | complex =>
    have him : z.im = 0 := by
      have h := congrArg Complex.im hz; simp only [Complex.star_def, Complex.conj_im] at h; linarith
    exact ⟨z.re, Complex.ext (by simp) (by simpa using him)⟩
  | quaternion =>
    refine ⟨z.re, ?_⟩
    have hI : z.imI = 0 := by have h := congrArg QuaternionAlgebra.imI hz; simp at h; linarith
    have hJ : z.imJ = 0 := by have h := congrArg QuaternionAlgebra.imJ hz; simp at h; linarith
    have hK : z.imK = 0 := by have h := congrArg QuaternionAlgebra.imK hz; simp at h; linarith
    ext <;> simp [hI, hJ, hK]

private noncomputable def starAlgEquivPiOfBlocks {F K : Type*} [Field F] [Ring K]
    [Algebra F K] [StarRing K] {ℓ : ℕ} {D : Fin ℓ → Type*} {m : Fin ℓ → ℕ}
    {B : Fin ℓ → Type*} [∀ ρ, DivisionRing (D ρ)] [∀ ρ, Algebra F (D ρ)]
    [∀ ρ, Ring (B ρ)] [∀ ρ, Algebra F (B ρ)] [∀ ρ, StarRing (B ρ)]
    (ψ : K ≃ₐ[F] ∀ ρ : Fin ℓ, Matrix (Fin (m ρ)) (Fin (m ρ)) (D ρ))
    (he : ∀ ρ, IsIdempotentElem (ψ.symm (Pi.single ρ 1)))
    (hse : ∀ ρ, star (ψ.symm (Pi.single ρ 1)) = ψ.symm (Pi.single ρ 1))
    (φB : ∀ ρ : Fin ℓ,
      let _ := cornerStarRing (he ρ) (hse ρ); (he ρ).Corner ≃⋆ₐ[F] B ρ) :
    K ≃⋆ₐ[F] ∀ ρ : Fin ℓ, B ρ := by
  let e : Fin ℓ → K := fun ρ ↦ ψ.symm (Pi.single ρ 1)
  have he_sum : ∑ ρ : Fin ℓ, e ρ = 1 := by
    apply ψ.injective; funext τ
    rw [map_sum, Finset.sum_apply, map_one, Pi.one_apply, Finset.sum_eq_single τ]
    · simp [e]
    · intro ρ _ hρ; simp [e, Pi.single_eq_of_ne (Ne.symm hρ)]
    · exact fun h ↦ (h (Finset.mem_univ τ)).elim
  let proj (ρ : Fin ℓ) (x : K) : (he ρ).Corner :=
    ⟨x * e ρ, (Subsemigroup.mem_corner_iff (he ρ)).2
      ⟨by rw [← mul_assoc, pi_single_one_central ψ ρ x, mul_assoc, (he ρ).eq],
       by rw [mul_assoc, (he ρ).eq]⟩⟩
  let φinv (ρ : Fin ℓ) (b : B ρ) : (he ρ).Corner :=
    let _ := cornerStarRing (he ρ) (hse ρ); (φB ρ).symm b
  exact
    { toFun := fun x ρ ↦ φB ρ (proj ρ x)
      invFun := fun f ↦ ∑ ρ : Fin ℓ, (φinv ρ (f ρ)).val
      left_inv := fun x ↦ by
        have ht (ρ : Fin ℓ) : (φinv ρ (φB ρ (proj ρ x))).val = x * e ρ := by
          let _ := cornerStarRing (he ρ) (hse ρ)
          exact congrArg Subtype.val ((φB ρ).symm_apply_apply (proj ρ x))
        simp_rw [ht]; rw [← Finset.mul_sum, he_sum, mul_one]
      right_inv := fun f ↦ by
        funext ρ; let _ := cornerStarRing (he ρ) (hse ρ)
        have hp : proj ρ (∑ σ : Fin ℓ, (φinv σ (f σ)).val) = φinv ρ (f ρ) := by
          apply Subtype.ext
          change (∑ σ : Fin ℓ, (φinv σ (f σ)).val) * e ρ = (φinv ρ (f ρ)).val
          rw [Finset.sum_mul, Finset.sum_eq_single ρ]
          · exact (he ρ).corner_val_mul _
          · intro σ _ hσ
            rw [← (he σ).corner_val_mul (φinv σ (f σ)), mul_assoc, pi_single_one_orth ψ hσ,
              mul_zero]
          · exact fun h ↦ (h (Finset.mem_univ ρ)).elim
        change φB ρ (proj ρ (∑ σ : Fin ℓ, (φinv σ (f σ)).val)) = f ρ
        rw [hp]; exact (φB ρ).apply_symm_apply (f ρ)
      map_mul' := fun x y ↦ by
        funext ρ; let _ := cornerStarRing (he ρ) (hse ρ)
        change φB ρ (proj ρ (x * y)) = φB ρ (proj ρ x) * φB ρ (proj ρ y)
        rw [← map_mul (φB ρ)]; congr 1; apply Subtype.ext
        change x * y * e ρ = x * e ρ * (y * e ρ)
        calc x * y * e ρ = x * (y * e ρ) * e ρ := by
              rw [← mul_assoc, mul_assoc (x * y), (he ρ).eq]
          _ = x * (e ρ * y) * e ρ := by rw [pi_single_one_central ψ ρ y]
          _ = x * e ρ * (y * e ρ) := by simp only [mul_assoc]
      map_add' := fun x y ↦ by
        funext ρ; let _ := cornerStarRing (he ρ) (hse ρ)
        change φB ρ (proj ρ (x + y)) = φB ρ (proj ρ x) + φB ρ (proj ρ y)
        rw [← map_add (φB ρ)]; congr 1; exact Subtype.ext (add_mul x y (e ρ))
      map_smul' := fun r x ↦ by
        funext ρ; let _ := cornerStarRing (he ρ) (hse ρ)
        change φB ρ (proj ρ (r • x)) = r • φB ρ (proj ρ x)
        rw [← map_smul (φB ρ)]; congr 1; exact Subtype.ext (smul_mul_assoc r x (e ρ))
      map_star' := fun x ↦ by
        funext ρ; let _ := cornerStarRing (he ρ) (hse ρ)
        change φB ρ (proj ρ (star x)) = star (φB ρ (proj ρ x))
        rw [← map_star (φB ρ)]; congr 1; exact Subtype.ext (by
          change star x * e ρ = star (x * e ρ)
          rw [star_mul, hse ρ, pi_single_one_central ψ ρ (star x)]) }

end InternalStructure

/-! ### Main structure theorems for finite-dimensional very proper $*$-algebras -/

section StructureTheorems

/-- **Structure theorem for finite-dimensional very proper real $*$-algebras**: every
finite-dimensional unital very proper $*$-algebra over $\mathbb{R}$ is $*$-isomorphic to a finite
product of full matrix algebras $\mathrm{M}_{d_\rho}(D_\rho)$ ($d_\rho > 0$,
$D_\rho \in \{\mathbb{R}, \mathbb{C}, \mathbb{H}[\mathbb{R}]\}$) with conjugate transpose. -/
theorem exists_starAlgEquiv_pi_matrix_real (K : Type*) [Ring K] [Algebra ℝ K]
    [FiniteDimensional ℝ K] [StarRing K] [StarModule ℝ K] [IsVeryProperStar K] :
    ∃ (ℓ : ℕ) (d : Fin ℓ → ℕ) (kind : Fin ℓ → RealDivKind), (∀ ρ, 0 < d ρ) ∧
      Nonempty (K ≃⋆ₐ[ℝ] ∀ ρ : Fin ℓ,
        Matrix (Fin (d ρ)) (Fin (d ρ)) (kind ρ).Carrier) := by
  have _ : IsSemisimpleRing K := IsVeryProperStar.isSemisimpleRing ℝ K
  obtain ⟨ℓ, D, m, _, _, _, hm, ⟨ψ⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite ℝ K
  have he := fun ρ ↦ pi_single_one_idem ψ ρ
  have hse := fun ρ ↦ star_central_block_idempotent_eq_self ψ hm ρ
  have hblock : ∀ ρ : Fin ℓ, ∃ (d : ℕ) (k : RealDivKind), 0 < d ∧
      let _ := cornerStarRing (he ρ) (hse ρ)
      Nonempty ((he ρ).Corner ≃⋆ₐ[ℝ] Matrix (Fin d) (Fin d) k.Carrier) := fun ρ ↦ by
    let _ := cornerStarRing (he ρ) (hse ρ)
    obtain ⟨_, _, _⟩ := corner_props (F := ℝ) (he ρ) (hse ρ); have _ := hm ρ
    obtain ⟨φρ⟩ := block_corner_algEquiv ψ ρ (he ρ)
    obtain ⟨p, hp_ne, hp, hsp, hp₀p, hpp₀⟩ := exists_selfAdjoint_minimal_idempotent φρ
    let _ : DivisionRing hp.Corner := cornerDivisionRing φρ hp_ne hp hp₀p hpp₀
    let _ : StarRing hp.Corner := cornerStarRing hp hsp
    obtain ⟨_, _, _⟩ := corner_props (F := ℝ) hp hsp
    have htwo (a b : hp.Corner) (hab : star a * a + star b * b = 0) : a = 0 ∧ b = 0 := by
      have hsum : ∑ i : Fin 2, star (![a, b] i) * ![a, b] i = 0 := by
        simpa [Fin.sum_univ_two] using hab
      exact ⟨IsVeryProperStar.eq_zero_of_sum_star_mul_self_eq_zero ![a, b] hsum 0,
        IsVeryProperStar.eq_zero_of_sum_star_mul_self_eq_zero ![a, b] hsum 1⟩
    rcases DivisionRing.exists_starAlgEquiv_real_complex_or_quaternion hp.Corner htwo with
      hR | hC | hH
    · obtain ⟨θ⟩ := hR
      obtain ⟨d, hd, h⟩ := exists_starAlgEquiv_matrix_of_cornerEquiv φρ hp_ne hp hsp
        (selfAdjoint_realDivKind_eq_smul_one .real) θ
      exact ⟨d, .real, hd, h⟩
    · obtain ⟨θ⟩ := hC
      obtain ⟨d, hd, h⟩ := exists_starAlgEquiv_matrix_of_cornerEquiv φρ hp_ne hp hsp
        (selfAdjoint_realDivKind_eq_smul_one .complex) θ
      exact ⟨d, .complex, hd, h⟩
    · obtain ⟨θ⟩ := hH
      obtain ⟨d, hd, h⟩ := exists_starAlgEquiv_matrix_of_cornerEquiv φρ hp_ne hp hsp
        (selfAdjoint_realDivKind_eq_smul_one .quaternion) θ
      exact ⟨d, .quaternion, hd, h⟩
  choose d kind hd hφ using hblock
  exact ⟨ℓ, d, kind, hd,
    ⟨starAlgEquivPiOfBlocks ψ he hse fun ρ ↦ Classical.choice (hφ ρ)⟩⟩

/-- **Structure theorem for finite-dimensional very proper complex $*$-algebras**: every
finite-dimensional unital very proper $*$-algebra over $\mathbb{C}$ is $*$-isomorphic to a finite
product of complex matrix algebras $\mathrm{M}_{d_\rho}(\mathbb{C})$ ($d_\rho > 0$) with conjugate
transpose. -/
theorem exists_starAlgEquiv_pi_matrix_complex (K : Type*) [Ring K] [Algebra ℂ K]
    [FiniteDimensional ℂ K] [StarRing K] [StarModule ℂ K] [IsVeryProperStar K] :
    ∃ (ℓ : ℕ) (d : Fin ℓ → ℕ), (∀ ρ, 0 < d ρ) ∧
      Nonempty (K ≃⋆ₐ[ℂ] ∀ ρ : Fin ℓ, Matrix (Fin (d ρ)) (Fin (d ρ)) ℂ) := by
  have _ : IsSemisimpleRing K := IsVeryProperStar.isSemisimpleRing ℂ K
  obtain ⟨ℓ, D, m, _, _, _, hm, ⟨ψ⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite ℂ K
  have he := fun ρ ↦ pi_single_one_idem ψ ρ
  have hse := fun ρ ↦ star_central_block_idempotent_eq_self ψ hm ρ
  have hblock : ∀ ρ : Fin ℓ, ∃ d : ℕ, 0 < d ∧
      let _ := cornerStarRing (he ρ) (hse ρ)
      Nonempty ((he ρ).Corner ≃⋆ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ) := fun ρ ↦ by
    let _ := cornerStarRing (he ρ) (hse ρ)
    obtain ⟨_, _, _⟩ := corner_props (F := ℂ) (he ρ) (hse ρ); have _ := hm ρ
    obtain ⟨φρ⟩ := block_corner_algEquiv ψ ρ (he ρ)
    obtain ⟨p, hp_ne, hp, hsp, hp₀p, hpp₀⟩ := exists_selfAdjoint_minimal_idempotent φρ
    let _ : DivisionRing hp.Corner := cornerDivisionRing φρ hp_ne hp hp₀p hpp₀
    let _ : StarRing hp.Corner := cornerStarRing hp hsp
    obtain ⟨_, _, _⟩ := corner_props (F := ℂ) hp hsp
    obtain ⟨θ⟩ := DivisionRing.exists_starAlgEquiv_complex hp.Corner
    exact exists_starAlgEquiv_matrix_of_cornerEquiv φρ hp_ne hp hsp (fun z hz ↦ by
      obtain ⟨r, hr⟩ := selfAdjoint_realDivKind_eq_smul_one .complex z hz
      exact ⟨r, by simpa [Complex.real_smul] using hr⟩) θ
  choose d hd hφ using hblock
  exact ⟨ℓ, d, hd,
    ⟨starAlgEquivPiOfBlocks ψ he hse fun ρ ↦ Classical.choice (hφ ρ)⟩⟩

/-! ### Commutative specializations -/

private lemma matrix_comm_forces_size_one {d : ℕ} {R : Type*} [Ring R] [Nontrivial R]
    (hd : 0 < d) (hcomm : ∀ A B : Matrix (Fin d) (Fin d) R, A * B = B * A) : d = 1 := by
  by_contra hne
  let i₀ : Fin d := ⟨0, hd⟩; let i₁ : Fin d := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := fun h ↦ zero_ne_one (congrArg Fin.val h)
  have hc := congrFun (congrFun (hcomm (Matrix.single i₀ i₁ (1 : R))
    (Matrix.single i₁ i₀ (1 : R))) i₀) i₀
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same] at hc
  simp [Matrix.single, hi.symm] at hc

/-- In any real structure $*$-isomorphism of a commutative real $*$-algebra with $d_\rho > 0$,
every block has size $d_\rho = 1$ and $D_\rho \ne \mathbb{H}[\mathbb{R}]$. -/
theorem comm_block_size_eq_one_and_ne_quaternion {K : Type*} [Ring K] [Algebra ℝ K] [StarRing K]
    {ℓ : ℕ} {d : Fin ℓ → ℕ} {kind : Fin ℓ → RealDivKind} (hd : ∀ ρ, 0 < d ρ)
    (π : K ≃⋆ₐ[ℝ] ∀ ρ : Fin ℓ, Matrix (Fin (d ρ)) (Fin (d ρ)) (kind ρ).Carrier)
    (hcomm : ∀ a b : K, a * b = b * a) (ρ : Fin ℓ) : d ρ = 1 ∧ kind ρ ≠ .quaternion := by
  have hbc : ∀ A B : Matrix (Fin (d ρ)) (Fin (d ρ)) (kind ρ).Carrier, A * B = B * A :=
    fun A B ↦ by
      simpa only [map_mul, Pi.mul_apply, StarAlgEquiv.apply_symm_apply, Pi.single_eq_same] using
        congrFun (congrArg π (hcomm (π.symm (Pi.single ρ A)) (π.symm (Pi.single ρ B)))) ρ
  refine ⟨matrix_comm_forces_size_one (hd ρ) hbc, fun hq ↦ ?_⟩
  let i₀ : Fin (d ρ) := ⟨0, hd ρ⟩
  have hH_blk : ∀ A B : Matrix (Fin (d ρ)) (Fin (d ρ)) ℍ[ℝ], A * B = B * A := by
    rw [hq] at hbc; exact hbc
  have hH (a b : ℍ[ℝ]) : a * b = b * a := by
    have h := congrFun
      (congrFun (hH_blk (Matrix.single i₀ i₀ a) (Matrix.single i₀ i₀ b)) i₀) i₀
    rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same] at h
    simpa [Matrix.single] using h
  have hbad := congrArg QuaternionAlgebra.imK (hH ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩)
  norm_num at hbad

/-- In any complex structure $*$-isomorphism of a commutative complex $*$-algebra with
$d_\rho > 0$, every block has size $d_\rho = 1$. -/
theorem comm_block_size_eq_one_complex {K : Type*} [Ring K] [Algebra ℂ K] [StarRing K]
    {ℓ : ℕ} {d : Fin ℓ → ℕ} (hd : ∀ ρ, 0 < d ρ)
    (π : K ≃⋆ₐ[ℂ] ∀ ρ : Fin ℓ, Matrix (Fin (d ρ)) (Fin (d ρ)) ℂ)
    (hcomm : ∀ a b : K, a * b = b * a) (ρ : Fin ℓ) : d ρ = 1 :=
  matrix_comm_forces_size_one (R := ℂ) (hd ρ) fun A B ↦ by
    simpa only [map_mul, Pi.mul_apply, StarAlgEquiv.apply_symm_apply, Pi.single_eq_same] using
      congrFun (congrArg π (hcomm (π.symm (Pi.single ρ A)) (π.symm (Pi.single ρ B)))) ρ

private def piMatrixFinOneStarAlgEquiv (F : Type*) [CommSemiring F] {ℓ : ℕ}
    {d : Fin ℓ → ℕ} (R : Fin ℓ → Type*) [∀ ρ, Semiring (R ρ)]
    [∀ ρ, Algebra F (R ρ)] [∀ ρ, StarRing (R ρ)] (hd : ∀ ρ, d ρ = 1) :
    (∀ ρ : Fin ℓ, Matrix (Fin (d ρ)) (Fin (d ρ)) (R ρ)) ≃⋆ₐ[F] (∀ ρ, R ρ) where
  toFun f ρ := f ρ ⟨0, by rw [hd ρ]; omega⟩ ⟨0, by rw [hd ρ]; omega⟩
  invFun g ρ _ _ := g ρ
  left_inv f := funext fun ρ ↦ Matrix.ext fun i j ↦ by
    have h0 (x : Fin (d ρ)) : x = ⟨0, by rw [hd ρ]; omega⟩ :=
      Fin.ext (by have := x.isLt; have := hd ρ; omega)
    rw [h0 i, h0 j]
  right_inv _ := rfl
  map_mul' f g := funext fun ρ ↦ by
    simp only [Pi.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single ⟨0, by rw [hd ρ]; omega⟩]
    · exact fun k _ hk ↦ (hk (Fin.ext (by have := k.isLt; have := hd ρ; omega))).elim
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- Every finite-dimensional commutative very proper real $*$-algebra is $*$-isomorphic to a
finite product of copies of $\mathbb{R}$ and $\mathbb{C}$. -/
theorem exists_starAlgEquiv_pi_real_or_complex_of_comm (K : Type*) [CommRing K] [Algebra ℝ K]
    [FiniteDimensional ℝ K] [StarRing K] [StarModule ℝ K] [IsVeryProperStar K] :
    ∃ (ℓ : ℕ) (kind : Fin ℓ → RealDivKind), (∀ ρ, kind ρ ≠ .quaternion) ∧
      Nonempty (K ≃⋆ₐ[ℝ] ∀ ρ : Fin ℓ, (kind ρ).Carrier) := by
  obtain ⟨ℓ, d, kind, hd, ⟨π⟩⟩ := exists_starAlgEquiv_pi_matrix_real K
  have hcd := fun ρ ↦ comm_block_size_eq_one_and_ne_quaternion hd π mul_comm ρ
  exact ⟨ℓ, kind, fun ρ ↦ (hcd ρ).2,
    ⟨π.trans (piMatrixFinOneStarAlgEquiv ℝ (fun ρ ↦ (kind ρ).Carrier)
      fun ρ ↦ (hcd ρ).1)⟩⟩

/-- Every finite-dimensional commutative very proper complex $*$-algebra is $*$-isomorphic to
`Fin ℓ → ℂ` with entrywise complex conjugation. -/
theorem exists_starAlgEquiv_pi_complex_of_comm (K : Type*) [CommRing K] [Algebra ℂ K]
    [FiniteDimensional ℂ K] [StarRing K] [StarModule ℂ K] [IsVeryProperStar K] :
    ∃ ℓ : ℕ, Nonempty (K ≃⋆ₐ[ℂ] (Fin ℓ → ℂ)) := by
  obtain ⟨ℓ, d, hd, ⟨π⟩⟩ := exists_starAlgEquiv_pi_matrix_complex K
  exact ⟨ℓ, ⟨π.trans (piMatrixFinOneStarAlgEquiv ℂ (fun _ ↦ ℂ)
    fun ρ ↦ comm_block_size_eq_one_complex hd π mul_comm ρ)⟩⟩

end StructureTheorems

/-! ### Weighted Frobenius inner product representation (Ambrose--Ingelstam) -/

section WeightedFrobeniusInner

section PiMatrixHelpers

variable {F K : Type*} [Ring K] [SMul F K] [StarRing K] {ℓ : ℕ} {d : Fin ℓ → ℕ}
  {D : Fin ℓ → Type*} [∀ ρ, Ring (D ρ)] [∀ ρ, SMul F (D ρ)] [∀ ρ, StarRing (D ρ)]

private lemma pi_single_matrix_single_star
    (π : K ≃⋆ₐ[F] ∀ ρ : Fin ℓ, Matrix (Fin (d ρ)) (Fin (d ρ)) (D ρ))
    (ρ : Fin ℓ) (i j : Fin (d ρ)) (x : D ρ) :
    star (π.symm (Pi.single ρ (Matrix.single i j x))) =
      π.symm (Pi.single ρ (Matrix.single j i (star x))) := by
  apply starAlgEquiv_ext π; funext τ
  simp only [map_star, Pi.star_apply, StarAlgEquiv.apply_symm_apply]
  by_cases h : τ = ρ
  · subst h; simp only [Pi.single_eq_same]; ext r s
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.single,
      Matrix.of_apply]
    split_ifs <;> simp_all
  · simp [Pi.single_eq_of_ne h]

private lemma pi_single_matrix_single_ne_zero [∀ ρ, Nontrivial (D ρ)]
    (π : K ≃⋆ₐ[F] ∀ ρ : Fin ℓ, Matrix (Fin (d ρ)) (Fin (d ρ)) (D ρ))
    (ρ : Fin ℓ) (i : Fin (d ρ)) :
    π.symm (Pi.single ρ (Matrix.single i i (1 : D ρ))) ≠ 0 := fun h0 ↦ by
  have h := congrFun (congrFun (congrFun (congrArg π h0) ρ) i) i; simp [Matrix.single] at h

private lemma pi_matrix_decomp
    (π : K ≃⋆ₐ[F] ∀ ρ : Fin ℓ, Matrix (Fin (d ρ)) (Fin (d ρ)) (D ρ)) (a : K) :
    a = ∑ ρ : Fin ℓ, ∑ i : Fin (d ρ), ∑ j : Fin (d ρ),
      π.symm (Pi.single ρ (Matrix.single i j (π a ρ i j))) := by
  apply starAlgEquiv_ext π; funext ρ; ext i j
  rw [map_sum, Finset.sum_apply, Matrix.sum_apply, Finset.sum_eq_single ρ]
  · rw [map_sum, Finset.sum_apply, Matrix.sum_apply, Finset.sum_eq_single i]
    · rw [map_sum, Finset.sum_apply, Matrix.sum_apply, Finset.sum_eq_single j]
      · simp [Matrix.single]
      · exact fun l _ hlj ↦ by simp [Matrix.single, hlj]
      · exact fun h ↦ (h (Finset.mem_univ j)).elim
    · intro k _ hki; rw [map_sum, Finset.sum_apply, Matrix.sum_apply]
      exact Finset.sum_eq_zero fun l _ ↦ by simp [Matrix.single, hki]
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  · intro σ _ hσ; rw [map_sum, Finset.sum_apply, Matrix.sum_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [map_sum, Finset.sum_apply, Matrix.sum_apply]
      exact Finset.sum_eq_zero fun l _ ↦ by
        rw [π.apply_symm_apply, Pi.single_eq_of_ne (Ne.symm hσ)]; rfl
  · exact fun h ↦ (h (Finset.mem_univ ρ)).elim

end PiMatrixHelpers

private lemma pi_single_matrix_single_smul {F K : Type*} [CommSemiring F] [Ring K] [SMul F K]
    [StarRing K] {ℓ : ℕ} {d : Fin ℓ → ℕ} {D : Fin ℓ → Type*} [∀ ρ, Ring (D ρ)]
    [∀ ρ, Module F (D ρ)] [∀ ρ, StarRing (D ρ)]
    (π : K ≃⋆ₐ[F] ∀ ρ : Fin ℓ, Matrix (Fin (d ρ)) (Fin (d ρ)) (D ρ))
    (ρ : Fin ℓ) (i j : Fin (d ρ)) (c : F) (x : D ρ) :
    π.symm (Pi.single ρ (Matrix.single i j (c • x))) =
      c • π.symm (Pi.single ρ (Matrix.single i j x)) := by
  rw [← map_smul, ← Pi.single_smul]; congr 2; ext r s
  simp only [Matrix.smul_apply, Matrix.single, Matrix.of_apply]; split_ifs <;> simp

private lemma adjoint_inner_block_reduction {𝕜 K : Type*} [RCLike 𝕜] [NormedRing K]
    [StarRing K] [InnerProductSpace 𝕜 K] [IsAdjointInnerProduct 𝕜 K]
    {ℓ : ℕ} {d : Fin ℓ → ℕ} {D : Fin ℓ → Type*}
    [∀ ρ, Ring (D ρ)] [∀ ρ, SMul 𝕜 (D ρ)] [∀ ρ, StarRing (D ρ)]
    (hd : ∀ ρ, 0 < d ρ)
    (π : K ≃⋆ₐ[𝕜] ∀ ρ : Fin ℓ, Matrix (Fin (d ρ)) (Fin (d ρ)) (D ρ)) (a b : K) :
    ⟪a, b⟫_𝕜 = ∑ ρ : Fin ℓ, ∑ i : Fin (d ρ), ∑ j : Fin (d ρ),
      ⟪π.symm (Pi.single ρ (Matrix.single ⟨0, hd ρ⟩ ⟨0, hd ρ⟩ (1 : D ρ))),
       π.symm (Pi.single ρ (Matrix.single ⟨0, hd ρ⟩ ⟨0, hd ρ⟩
         (star (π a ρ i j) * π b ρ i j)))⟫_𝕜 := by
  let E (ρ : Fin ℓ) (i j : Fin (d ρ)) (x : D ρ) : K :=
    π.symm (Pi.single ρ (Matrix.single i j x))
  have hE_mul (ρ : Fin ℓ) (i j k : Fin (d ρ)) (x y : D ρ) :
      E ρ i j x * E ρ j k y = E ρ i k (x * y) := by
    apply starAlgEquiv_ext π; funext τ
    simp only [E, map_mul, Pi.mul_apply, StarAlgEquiv.apply_symm_apply]
    by_cases h : τ = ρ
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have hE_mul_ne_idx (ρ : Fin ℓ) (i j k l : Fin (d ρ)) (x y : D ρ) (hjk : j ≠ k) :
      E ρ i j x * E ρ k l y = 0 := by
    apply starAlgEquiv_ext π; funext τ
    simp only [E, map_mul, Pi.mul_apply, StarAlgEquiv.apply_symm_apply, map_zero, Pi.zero_apply]
    by_cases h : τ = ρ
    · subst h; simp only [Pi.single_eq_same]; ext r s
      simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun t _ ↦ by
        by_cases h1 : j = t <;> by_cases h2 : k = t <;> simp_all
    · simp [Pi.single_eq_of_ne h]
  have hE_mul_ne_blk {ρ σ : Fin ℓ} (i j : Fin (d ρ)) (k l : Fin (d σ))
      (x : D ρ) (y : D σ) (hne : ρ ≠ σ) : E ρ i j x * E σ k l y = 0 := by
    apply starAlgEquiv_ext π; funext τ
    simp only [E, map_mul, Pi.mul_apply, StarAlgEquiv.apply_symm_apply, map_zero, Pi.zero_apply]
    by_cases h : τ = ρ
    · subst h; simp [Pi.single_eq_of_ne hne]
    · simp [Pi.single_eq_of_ne h]
  have hE_star (ρ : Fin ℓ) (i j : Fin (d ρ)) (x : D ρ) :
      star (E ρ i j x) = E ρ j i (star x) := pi_single_matrix_single_star π ρ i j x
  have hE_orth_blk {ρ σ : Fin ℓ} (i j : Fin (d ρ)) (k l : Fin (d σ))
      (x : D ρ) (y : D σ) (hne : ρ ≠ σ) : ⟪E ρ i j x, E σ k l y⟫_𝕜 = 0 := by
    rw [show E ρ i j x = E ρ i i 1 * E ρ i j x by rw [hE_mul, one_mul],
      IsAdjointInnerProduct.inner_mul_left, hE_star, star_one, hE_mul_ne_blk _ _ _ _ _ _ hne,
      inner_zero_right]
  have hE_orth_idx (ρ : Fin ℓ) (i j k l : Fin (d ρ)) (x y : D ρ) (hne : i ≠ k ∨ j ≠ l) :
      ⟪E ρ i j x, E ρ k l y⟫_𝕜 = 0 := by
    rcases hne with hik | hjl
    · rw [show E ρ i j x = E ρ i i 1 * E ρ i j x by rw [hE_mul, one_mul],
        IsAdjointInnerProduct.inner_mul_left, hE_star, star_one,
        hE_mul_ne_idx _ _ _ _ _ _ _ hik, inner_zero_right]
    · rw [show E ρ i j x = E ρ i j x * E ρ j j 1 by rw [hE_mul, mul_one],
        IsAdjointInnerProduct.inner_mul_right, hE_star, star_one,
        hE_mul_ne_idx _ _ _ _ _ _ _ hjl.symm, inner_zero_right]
  have hE_diag (ρ : Fin ℓ) (i j : Fin (d ρ)) (x y : D ρ) :
      ⟪E ρ i j x, E ρ i j y⟫_𝕜 =
      ⟪E ρ ⟨0, hd ρ⟩ ⟨0, hd ρ⟩ 1,
       E ρ ⟨0, hd ρ⟩ ⟨0, hd ρ⟩ (star x * y)⟫_𝕜 := by
    set z₀ : Fin (d ρ) := ⟨0, hd ρ⟩
    rw [show E ρ i j x = E ρ i z₀ 1 * (E ρ z₀ z₀ x * E ρ z₀ j 1) by
        rw [← mul_assoc, hE_mul, one_mul, hE_mul, mul_one],
      IsAdjointInnerProduct.inner_mul_left, hE_star, star_one, hE_mul ρ z₀ i j 1 y, one_mul,
      IsAdjointInnerProduct.inner_mul_right, hE_star, star_one, hE_mul ρ z₀ j z₀ y 1, mul_one,
      show E ρ z₀ z₀ x = E ρ z₀ z₀ x * E ρ z₀ z₀ 1 by rw [hE_mul, mul_one],
      IsAdjointInnerProduct.inner_mul_left, hE_star, hE_mul]
  conv_lhs => rw [pi_matrix_decomp π a, pi_matrix_decomp π b]
  simp_rw [sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single ρ]
  · rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · exact hE_diag ρ i j (π a ρ i j) (π b ρ i j)
      · exact fun l _ hlj ↦ hE_orth_idx ρ i j i l _ _ (Or.inr hlj.symm)
      · exact fun h ↦ (h (Finset.mem_univ j)).elim
    · exact fun k _ hki ↦
        Finset.sum_eq_zero fun l _ ↦ hE_orth_idx ρ i j k l _ _ (Or.inl hki.symm)
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  · exact fun σ _ hσ ↦ Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦
      hE_orth_blk i j k l _ _ hσ.symm
  · exact fun h ↦ (h (Finset.mem_univ ρ)).elim

private lemma real_entry_inner_eq_weight_mul {K : Type*} [NormedRing K] [StarRing K]
    [InnerProductSpace ℝ K] [IsAdjointInnerProduct ℝ K]
    (k : RealDivKind) (E : k.Carrier → K)
    (hadd : ∀ u v, E (u + v) = E u + E v)
    (hsmul : ∀ (r : ℝ) (u : k.Carrier), E (r • u) = r • E u)
    (hneg : ∀ u, E (-u) = -E u) (hstar : ∀ z : k.Carrier, star (E z) = E (star z))
    (x y : k.Carrier) : ⟪E 1, E (star x * y)⟫_ℝ = ‖E 1‖ ^ 2 * ⟪x, y⟫_ℝ := by
  have hskew (w : k.Carrier) (hw : star w = -w) : ⟪E 1, E w⟫_ℝ = 0 := by
    have h1 : ⟪E 1, E w⟫_ℝ = -⟪E 1, E w⟫_ℝ := by
      calc ⟪E 1, E w⟫_ℝ = ⟪star (E w), star (E 1)⟫_ℝ :=
              (IsAdjointInnerProduct.inner_star_star (𝕜 := ℝ) (E w) (E 1)).symm
        _ = ⟪E (-w), E 1⟫_ℝ := by rw [hstar, hstar, hw, star_one]
        _ = -⟪E 1, E w⟫_ℝ := by rw [hneg, inner_neg_left, real_inner_comm]
    linarith
  cases k with
  | real =>
    have h : E (star x * y) = (x * y) • E 1 := by rw [star_trivial, ← hsmul]; simp [smul_eq_mul]
    rw [h, inner_smul_right, real_inner_self_eq_norm_sq, RCLike.inner_apply]; simp; ring
  | complex =>
    set z : ℂ := star x * y
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
    have hI : ⟪E 1, E Complex.I⟫_ℝ = 0 := hskew Complex.I (by simp)
    have hre : z.re = ⟪x, y⟫_ℝ := by
      simp only [z, Complex.inner, Complex.mul_re, RCLike.star_def, Complex.conj_re,
        Complex.conj_im]; ring
    conv_lhs => rw [hz]
    rw [hadd, hsmul, hsmul, inner_add_right, inner_smul_right, inner_smul_right, hI, mul_zero,
      add_zero, real_inner_self_eq_norm_sq, mul_comm, hre]
  | quaternion =>
    set q : ℍ[ℝ] := star x * y
    have hq : q = q.re • (1 : ℍ[ℝ]) + q.imI • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) +
        q.imJ • (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) +
        q.imK • (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) := by ext <;> simp
    have hI : ⟪E 1, E ⟨0, 1, 0, 0⟩⟫_ℝ = 0 := hskew _ (by ext <;> simp)
    have hJ : ⟪E 1, E ⟨0, 0, 1, 0⟩⟫_ℝ = 0 := hskew _ (by ext <;> simp)
    have hK : ⟪E 1, E ⟨0, 0, 0, 1⟩⟫_ℝ = 0 := hskew _ (by ext <;> simp)
    have hre : q.re = ⟪x, y⟫_ℝ := by
      simp only [q, Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star,
        Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]; ring
    conv_lhs => rw [hq]
    rw [← hre]
    simp only [hadd, hsmul, inner_add_right, inner_smul_right, hI, hJ, hK,
      real_inner_self_eq_norm_sq]; ring

/-- **Weighted Frobenius inner product representation (real case, entrywise form)**:
for any real adjoint-compatible inner product on a $*$-algebra $K$ with structure $*$-isomorphism
$\pi$, there exist weights $c_\rho > 0$ such that
$\langle a, b \rangle = \sum_\rho c_\rho \sum_{i, j} \langle \pi_\rho(a)_{ij},
\pi_\rho(b)_{ij} \rangle$. -/
theorem exists_pos_weights_inner_eq_real {K : Type*} [NormedRing K] [StarRing K]
    [InnerProductSpace ℝ K] [IsAdjointInnerProduct ℝ K]
    {ℓ : ℕ} {d : Fin ℓ → ℕ} {kind : Fin ℓ → RealDivKind} (hd : ∀ ρ, 0 < d ρ)
    (π : K ≃⋆ₐ[ℝ] ∀ ρ : Fin ℓ, Matrix (Fin (d ρ)) (Fin (d ρ)) (kind ρ).Carrier) :
    ∃ c : Fin ℓ → ℝ, (∀ ρ, 0 < c ρ) ∧ ∀ a b : K, ⟪a, b⟫_ℝ = ∑ ρ : Fin ℓ,
      c ρ * ∑ i : Fin (d ρ), ∑ j : Fin (d ρ), ⟪π a ρ i j, π b ρ i j⟫_ℝ := by
  let E (ρ : Fin ℓ) (x : (kind ρ).Carrier) : K :=
    π.symm (Pi.single ρ (Matrix.single ⟨0, hd ρ⟩ ⟨0, hd ρ⟩ x))
  refine ⟨fun ρ ↦ ‖E ρ 1‖ ^ 2, fun ρ ↦ sq_pos_of_pos (norm_pos_iff.mpr
    (pi_single_matrix_single_ne_zero π ρ ⟨0, hd ρ⟩)), fun a b ↦ ?_⟩
  rw [adjoint_inner_block_reduction hd π a b]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact real_entry_inner_eq_weight_mul (kind ρ) (E ρ)
    (fun u v ↦ by simp only [E, Matrix.single_add, Pi.single_add, map_add])
    (fun r u ↦ pi_single_matrix_single_smul π ρ ⟨0, hd ρ⟩ ⟨0, hd ρ⟩ r u)
    (fun u ↦ by simpa [neg_one_smul] using
      pi_single_matrix_single_smul π ρ ⟨0, hd ρ⟩ ⟨0, hd ρ⟩ (-1 : ℝ) u)
    (fun z ↦ pi_single_matrix_single_star π ρ ⟨0, hd ρ⟩ ⟨0, hd ρ⟩ z)
    (π a ρ i j) (π b ρ i j)

/-- **Weighted Frobenius inner product and norm-squared representation (real case)**:
under `Matrix.Norms.Frobenius`, $\langle a, b \rangle = \sum_\rho c_\rho \langle \pi_\rho(a),
\pi_\rho(b) \rangle$ and $\|a\|^2 = \sum_\rho c_\rho \|\pi_\rho(a)\|^2$ with $c_\rho > 0$. -/
theorem exists_pos_weights_frobenius_inner_eq_real {K : Type*} [NormedRing K] [StarRing K]
    [InnerProductSpace ℝ K] [IsAdjointInnerProduct ℝ K]
    {ℓ : ℕ} {d : Fin ℓ → ℕ} {kind : Fin ℓ → RealDivKind} (hd : ∀ ρ, 0 < d ρ)
    (π : K ≃⋆ₐ[ℝ] ∀ ρ : Fin ℓ, Matrix (Fin (d ρ)) (Fin (d ρ)) (kind ρ).Carrier) :
    open scoped Matrix.Norms.Frobenius in
    ∃ c : Fin ℓ → ℝ, (∀ ρ, 0 < c ρ) ∧
      (∀ a b : K, ⟪a, b⟫_ℝ = ∑ ρ : Fin ℓ, c ρ * ⟪π a ρ, π b ρ⟫_ℝ) ∧
      (∀ a : K, ‖a‖ ^ 2 = ∑ ρ : Fin ℓ, c ρ * ‖π a ρ‖ ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨c, hc, hinner⟩ := exists_pos_weights_inner_eq_real hd π
  have hfrob (a b : K) : ⟪a, b⟫_ℝ = ∑ ρ : Fin ℓ, c ρ * ⟪π a ρ, π b ρ⟫_ℝ := by
    simpa only [Matrix.frobenius_inner_def] using hinner a b
  exact ⟨c, hc, hfrob, fun a ↦ by simpa only [real_inner_self_eq_norm_sq] using hfrob a a⟩

/-- **Weighted Frobenius inner product representation (complex case, entrywise form)**:
for any complex adjoint-compatible inner product on a $*$-algebra $K$ with structure $*$-isomorphism
$\pi$, there exist real weights $c_\rho > 0$ such that
$\langle a, b \rangle = \sum_\rho c_\rho \sum_{i, j} \langle \pi_\rho(a)_{ij},
\pi_\rho(b)_{ij} \rangle$. -/
theorem exists_pos_weights_inner_eq_complex {K : Type*} [NormedRing K] [StarRing K]
    [InnerProductSpace ℂ K] [IsAdjointInnerProduct ℂ K]
    {ℓ : ℕ} {d : Fin ℓ → ℕ} (hd : ∀ ρ, 0 < d ρ)
    (π : K ≃⋆ₐ[ℂ] ∀ ρ : Fin ℓ, Matrix (Fin (d ρ)) (Fin (d ρ)) ℂ) :
    ∃ c : Fin ℓ → ℝ, (∀ ρ, 0 < c ρ) ∧ ∀ a b : K, ⟪a, b⟫_ℂ = ∑ ρ : Fin ℓ,
      (c ρ : ℂ) * ∑ i : Fin (d ρ), ∑ j : Fin (d ρ),
        ⟪π a ρ i j, π b ρ i j⟫_ℂ := by
  let e0 (ρ : Fin ℓ) : K :=
    π.symm (Pi.single ρ (Matrix.single ⟨0, hd ρ⟩ ⟨0, hd ρ⟩ (1 : ℂ)))
  refine ⟨fun ρ ↦ ‖e0 ρ‖ ^ 2, fun ρ ↦ sq_pos_of_pos (norm_pos_iff.mpr
    (pi_single_matrix_single_ne_zero π ρ ⟨0, hd ρ⟩)), fun a b ↦ ?_⟩
  rw [adjoint_inner_block_reduction hd π a b]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsm := pi_single_matrix_single_smul π ρ ⟨0, hd ρ⟩ ⟨0, hd ρ⟩
    (star (π a ρ i j) * π b ρ i j) (1 : ℂ)
  rw [smul_eq_mul, mul_one] at hsm
  rw [hsm, inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.inner_apply', RCLike.star_def]
  change (starRingEnd ℂ) (π a ρ i j) * π b ρ i j * (‖e0 ρ‖ : ℂ) ^ 2 =
    (‖e0 ρ‖ ^ 2 : ℝ) * ((starRingEnd ℂ) (π a ρ i j) * π b ρ i j)
  push_cast; ring

/-- **Weighted Frobenius inner product and norm-squared representation (complex case)**:
under `Matrix.Norms.Frobenius`, $\langle a, b \rangle = \sum_\rho c_\rho \langle \pi_\rho(a),
\pi_\rho(b) \rangle$ and $\|a\|^2 = \sum_\rho c_\rho \|\pi_\rho(a)\|^2$ with $c_\rho > 0$. -/
theorem exists_pos_weights_frobenius_inner_eq_complex {K : Type*} [NormedRing K] [StarRing K]
    [InnerProductSpace ℂ K] [IsAdjointInnerProduct ℂ K]
    {ℓ : ℕ} {d : Fin ℓ → ℕ} (hd : ∀ ρ, 0 < d ρ)
    (π : K ≃⋆ₐ[ℂ] ∀ ρ : Fin ℓ, Matrix (Fin (d ρ)) (Fin (d ρ)) ℂ) :
    open scoped Matrix.Norms.Frobenius in
    ∃ c : Fin ℓ → ℝ, (∀ ρ, 0 < c ρ) ∧
      (∀ a b : K, ⟪a, b⟫_ℂ =
        ∑ ρ : Fin ℓ, (c ρ : ℂ) * ⟪π a ρ, π b ρ⟫_ℂ) ∧
      (∀ a : K, ‖a‖ ^ 2 = ∑ ρ : Fin ℓ, c ρ * ‖π a ρ‖ ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨c, hc, hinner⟩ := exists_pos_weights_inner_eq_complex hd π
  have hfrob (a b : K) : ⟪a, b⟫_ℂ =
      ∑ ρ : Fin ℓ, (c ρ : ℂ) * ⟪π a ρ, π b ρ⟫_ℂ := by
    simpa only [Matrix.frobenius_inner_def] using hinner a b
  refine ⟨c, hc, hfrob, fun a ↦ ?_⟩
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) a, hfrob a a, map_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (π a ρ)]
  change ((c ρ : ℂ) * ⟪π a ρ, π a ρ⟫_ℂ).re = c ρ * (⟪π a ρ, π a ρ⟫_ℂ).re
  simp [Complex.mul_re]

/-- **Combined structure and weighted Frobenius inner product theorem (real case)**:
every finite-dimensional real normed $*$-algebra with an adjoint-compatible inner product admits a
structure $*$-isomorphism $\pi$ and positive weights $c_\rho > 0$ representing the inner product
and squared norm as weighted block Frobenius sums. -/
theorem exists_starAlgEquiv_and_pos_weights_real (K : Type*) [NormedRing K] [StarRing K]
    [InnerProductSpace ℝ K] [SMulCommClass ℝ K K] [IsScalarTower ℝ K K]
    [FiniteDimensional ℝ K] [StarModule ℝ K] [IsAdjointInnerProduct ℝ K] :
    open scoped Matrix.Norms.Frobenius in
    ∃ (ℓ : ℕ) (d : Fin ℓ → ℕ) (kind : Fin ℓ → RealDivKind)
      (π : K ≃⋆ₐ[ℝ] ∀ ρ : Fin ℓ, Matrix (Fin (d ρ)) (Fin (d ρ)) (kind ρ).Carrier)
      (c : Fin ℓ → ℝ), (∀ ρ, 0 < d ρ) ∧ (∀ ρ, 0 < c ρ) ∧
      (∀ a b : K, ⟪a, b⟫_ℝ = ∑ ρ : Fin ℓ, c ρ * ⟪π a ρ, π b ρ⟫_ℝ) ∧
      (∀ a : K, ‖a‖ ^ 2 = ∑ ρ : Fin ℓ, c ρ * ‖π a ρ‖ ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  let _ : Algebra ℝ K := Algebra.ofModule smul_mul_assoc mul_smul_comm
  have _ : IsVeryProperStar K := IsAdjointInnerProduct.isVeryProperStar ℝ K
  obtain ⟨ℓ, d, kind, hd, ⟨π⟩⟩ := exists_starAlgEquiv_pi_matrix_real K
  obtain ⟨c, hc, hinner, hnorm⟩ := exists_pos_weights_frobenius_inner_eq_real hd π
  exact ⟨ℓ, d, kind, π, c, hd, hc, hinner, hnorm⟩

/-- **Combined structure and weighted Frobenius inner product theorem (complex case)**:
every finite-dimensional complex normed $*$-algebra with an adjoint-compatible inner product admits
a structure $*$-isomorphism $\pi$ and positive real weights $c_\rho > 0$ representing the inner
product and squared norm as weighted block Frobenius sums. -/
theorem exists_starAlgEquiv_and_pos_weights_complex (K : Type*) [NormedRing K] [StarRing K]
    [InnerProductSpace ℂ K] [SMulCommClass ℂ K K] [IsScalarTower ℂ K K]
    [FiniteDimensional ℂ K] [StarModule ℂ K] [IsAdjointInnerProduct ℂ K] :
    open scoped Matrix.Norms.Frobenius in
    ∃ (ℓ : ℕ) (d : Fin ℓ → ℕ)
      (π : K ≃⋆ₐ[ℂ] ∀ ρ : Fin ℓ, Matrix (Fin (d ρ)) (Fin (d ρ)) ℂ)
      (c : Fin ℓ → ℝ), (∀ ρ, 0 < d ρ) ∧ (∀ ρ, 0 < c ρ) ∧
      (∀ a b : K, ⟪a, b⟫_ℂ =
        ∑ ρ : Fin ℓ, (c ρ : ℂ) * ⟪π a ρ, π b ρ⟫_ℂ) ∧
      (∀ a : K, ‖a‖ ^ 2 = ∑ ρ : Fin ℓ, c ρ * ‖π a ρ‖ ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  let _ : Algebra ℂ K := Algebra.ofModule smul_mul_assoc mul_smul_comm
  have _ : IsVeryProperStar K := IsAdjointInnerProduct.isVeryProperStar ℂ K
  obtain ⟨ℓ, d, hd, ⟨π⟩⟩ := exists_starAlgEquiv_pi_matrix_complex K
  obtain ⟨c, hc, hinner, hnorm⟩ := exists_pos_weights_frobenius_inner_eq_complex hd π
  exact ⟨ℓ, d, π, c, hd, hc, hinner, hnorm⟩

private lemma isAdjointInnerProduct_of_weighted_frobenius {𝕜 K : Type*} [RCLike 𝕜]
    [NormedRing K] [StarRing K] [InnerProductSpace 𝕜 K] {ℓ : ℕ} {d : Fin ℓ → ℕ}
    {D : Fin ℓ → Type*} [∀ ρ, NormedRing (D ρ)] [∀ ρ, StarRing (D ρ)]
    [∀ ρ, InnerProductSpace 𝕜 (D ρ)] [∀ ρ, IsAdjointInnerProduct 𝕜 (D ρ)]
    (π : K ≃⋆ₐ[𝕜] ∀ ρ : Fin ℓ, Matrix (Fin (d ρ)) (Fin (d ρ)) (D ρ))
    (c : Fin ℓ → 𝕜) (hinner : ∀ a b : K, ⟪a, b⟫_𝕜 = ∑ ρ : Fin ℓ,
      c ρ * ∑ i : Fin (d ρ), ∑ j : Fin (d ρ), ⟪π a ρ i j, π b ρ i j⟫_𝕜) :
    IsAdjointInnerProduct 𝕜 K := by
  open scoped Matrix.Norms.Frobenius in
  refine ⟨fun a b x ↦ ?_, fun a b x ↦ ?_⟩
  · rw [hinner (a * b) x, hinner b (star a * x)]
    refine Finset.sum_congr rfl fun ρ _ ↦ congrArg (c ρ * ·) ?_
    simpa only [Matrix.frobenius_inner_def, map_mul, map_star, Pi.mul_apply, Pi.star_apply,
      Matrix.star_eq_conjTranspose] using
      PaperLib.Matrix.frobenius_inner_mul_left (𝕜 := 𝕜) (π a ρ) (π b ρ) (π x ρ)
  · rw [hinner (b * a) x, hinner b (x * star a)]
    refine Finset.sum_congr rfl fun ρ _ ↦ congrArg (c ρ * ·) ?_
    simpa only [Matrix.frobenius_inner_def, map_mul, map_star, Pi.mul_apply, Pi.star_apply,
      Matrix.star_eq_conjTranspose] using
      PaperLib.Matrix.frobenius_inner_mul_right (𝕜 := 𝕜) (π b ρ) (π a ρ) (π x ρ)

/-- **Converse (real case)**: any real inner product represented as a weighted sum of block
Frobenius inner products via a $*$-algebra equivalence $\pi$ satisfies
`IsAdjointInnerProduct ℝ K`. -/
theorem isAdjointInnerProduct_of_weighted_frobenius_real {K : Type*} [NormedRing K] [StarRing K]
    [InnerProductSpace ℝ K] {ℓ : ℕ} {d : Fin ℓ → ℕ} {kind : Fin ℓ → RealDivKind}
    (π : K ≃⋆ₐ[ℝ] ∀ ρ : Fin ℓ, Matrix (Fin (d ρ)) (Fin (d ρ)) (kind ρ).Carrier)
    (c : Fin ℓ → ℝ) (hinner : ∀ a b : K, ⟪a, b⟫_ℝ = ∑ ρ : Fin ℓ,
      c ρ * ∑ i : Fin (d ρ), ∑ j : Fin (d ρ), ⟪π a ρ i j, π b ρ i j⟫_ℝ) :
    IsAdjointInnerProduct ℝ K :=
  isAdjointInnerProduct_of_weighted_frobenius π c hinner

/-- **Converse (complex case)**: any complex inner product represented as a weighted sum of block
Frobenius inner products via a $*$-algebra equivalence $\pi$ satisfies
`IsAdjointInnerProduct ℂ K`. -/
theorem isAdjointInnerProduct_of_weighted_frobenius_complex {K : Type*} [NormedRing K]
    [StarRing K] [InnerProductSpace ℂ K] {ℓ : ℕ} {d : Fin ℓ → ℕ}
    (π : K ≃⋆ₐ[ℂ] ∀ ρ : Fin ℓ, Matrix (Fin (d ρ)) (Fin (d ρ)) ℂ)
    (c : Fin ℓ → ℝ) (hinner : ∀ a b : K, ⟪a, b⟫_ℂ = ∑ ρ : Fin ℓ,
      (c ρ : ℂ) * ∑ i : Fin (d ρ), ∑ j : Fin (d ρ), ⟪π a ρ i j, π b ρ i j⟫_ℂ) :
    IsAdjointInnerProduct ℂ K :=
  isAdjointInnerProduct_of_weighted_frobenius π (fun ρ ↦ (c ρ : ℂ)) hinner

end WeightedFrobeniusInner

/-! ### Nontriviality and sharpness witnesses -/

section Witnesses

/-- Sharpness witness: $\mathbb{H}[\mathbb{R}]$ is a finite-dimensional very proper real
$*$-algebra that is noncommutative, showing the quaternionic block kind cannot be omitted from
`StarAlgebra.exists_starAlgEquiv_pi_matrix_real`. -/
theorem quaternion_not_comm_witness :
    IsVeryProperStar ℍ[ℝ] ∧ ¬ (∀ a b : ℍ[ℝ], a * b = b * a) := by
  refine ⟨inferInstance, fun hcomm ↦ ?_⟩
  have h := congrArg QuaternionAlgebra.imK (hcomm ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩)
  norm_num at h

/-- Sharpness witness: $\mathrm{M}_2(\mathbb{R})$ is a finite-dimensional very proper real
$*$-algebra that is noncommutative, showing block sizes $d_\rho > 1$ occur in
`StarAlgebra.exists_starAlgEquiv_pi_matrix_real`. -/
theorem matrix_two_real_not_comm_witness :
    IsVeryProperStar (Matrix (Fin 2) (Fin 2) ℝ) ∧
      ¬ (∀ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B = B * A) := by
  refine ⟨inferInstance, fun hcomm ↦ ?_⟩
  have h := matrix_comm_forces_size_one (d := 2) (R := ℝ) (by norm_num) hcomm
  norm_num at h

end Witnesses

end StarAlgebra
