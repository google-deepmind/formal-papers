module

public import TauCeti.Algebra.Algebra.CyclicQuotient
public import TauCeti.Algebra.Algebra.Frobenius.Matrix
public import TauCeti.Algebra.Algebra.OuterAut

/-!
# Frobenius Functionals, Unit Twists, and Outer Invariance of the Nakayama Automorphism

This module develops the structural permanence, unit classification, and Nakayama outer-automorphism
theory of Frobenius and symmetric Frobenius functionals (`LinearMap.IsFrobeniusFunctional`,
`LinearMap.IsSymmetricFrobeniusFunctional`, and `LinearMap.IsFrobeniusFunctional.nakayamaAut` from
`TauCeti.Algebra.Algebra.Frobenius.Basic`):

1. **Transport, direct products, unit twists, and tracial descent**: equivalence of Frobenius and
   symmetric Frobenius functionals under `k`-algebra isomorphisms `e : A ≃ₐ[k] B`, across direct
   product copairings `φ.coprod ψ : A × B →ₗ[k] k`, and under left and right multiplication by units
   `u : Aˣ` over arbitrary commutative semirings; the central-unit criterion
   `(φ ∘ₗ LinearMap.mulLeft k (u : A)).IsSymmetricFrobeniusFunctional ↔ u ∈ Subalgebra.center k A`
   for symmetric Frobenius functionals over commutative rings; and the commutator-kernel
   characterization `φ.IsSymmetricFrobeniusFunctional ↔ TauCeti.commutatorSubmodule k A ≤ ker φ`.
2. **Finite-dimensional unit classification and the relative twist unit**: over a field `k` for a
   finite-dimensional `k`-algebra `A` carrying a Frobenius functional `φ`, left (or right)
   multiplication by `c : A` preserves the Frobenius property if and only if `IsUnit c`, and any two
   Frobenius functionals `φ, ψ` are related by a unique unit `hφ.twistUnit hψ : Aˣ` satisfying
   `ψ x = φ ((hφ.twistUnit hψ : A) * x)` for all `x : A`.
3. **Nakayama transformation law, center invariance, outer uniqueness, and symmetric algebras**:
   pointwise invariance `hφ.nakayamaAut z = z` on `Subalgebra.center k A`, transport naturality
   along `e : A ≃ₐ[k] B` and `A × B`, the exact unit-twist identity
   `(hφ.comp_mulLeft_unit u).nakayamaAut = hφ.nakayamaAut * Ad_u = Ad_{ν(u)} * hφ.nakayamaAut`,
   well-definedness of the canonical outer class of `hφ.nakayamaAut` in `TauCeti.OuterAlgAut k A`
   independent of the choice of Frobenius functional, and the inner-automorphism criterion
   `(∃ ψ, ψ.IsSymmetricFrobeniusFunctional) ↔ hφ.nakayamaAut ∈ TauCeti.innerAlgAut k A`.
4. **Explicit non-symmetric matrix witnesses**: on `Matrix (Fin 2) (Fin 2) ℚ`, twisting the matrix
   trace by the unipotent shear unit `1 + E₀₁` produces a Frobenius functional that is not symmetric
   whose Nakayama automorphism is nontrivial yet inner, whereas `0` is not a Frobenius functional.

## Main declarations

* `LinearMap.isFrobeniusFunctional_comp_algEquiv_symm_iff`,
  `LinearMap.isSymmetricFrobeniusFunctional_comp_algEquiv_symm_iff`: transport of Frobenius and
  symmetric Frobenius functionals along `e : A ≃ₐ[k] B`.
* `LinearMap.isFrobeniusFunctional_coprod_iff`,
  `LinearMap.isSymmetricFrobeniusFunctional_coprod_iff`: Frobenius and symmetric Frobenius criteria
  for `φ.coprod ψ : A × B →ₗ[k] k`.
* `LinearMap.isFrobeniusFunctional_comp_mulLeft_unit_iff`,
  `LinearMap.isFrobeniusFunctional_comp_mulRight_unit_iff`,
  `LinearMap.IsSymmetricFrobeniusFunctional.comp_mulLeft_unit_iff_mem_center`,
  `LinearMap.IsFrobeniusFunctional.isSymmetricFrobeniusFunctional_iff_commutatorSubmodule_le_ker`:
  invariance under unit twists, central-unit symmetry characterization, and commutator-kernel
  characterization.
* `LinearMap.IsFrobeniusFunctional.isFrobeniusFunctional_comp_mulLeft_iff_isUnit`,
  `LinearMap.IsFrobeniusFunctional.twistUnit`,
  `LinearMap.IsFrobeniusFunctional.existsUnique_unit_of_isFrobeniusFunctional`,
  `LinearMap.IsFrobeniusFunctional.existsUnique_unit_comp_mulLeft_eq`: unit classification of
  Frobenius functionals on finite-dimensional algebras.
* `LinearMap.IsFrobeniusFunctional.nakayamaAut_apply_of_mem_center`,
  `LinearMap.IsFrobeniusFunctional.nakayamaAut_comp_algEquiv_symm`,
  `LinearMap.IsFrobeniusFunctional.nakayamaAut_coprod`,
  `LinearMap.IsFrobeniusFunctional.nakayamaAut_comp_mulLeft_unit`: center invariance, transport,
  direct-product decomposition, and unit-twist formula for the Nakayama automorphism.
* `LinearMap.IsFrobeniusFunctional.nakayamaAut_mul_inv_mem_innerAlgAut`,
  `LinearMap.IsFrobeniusFunctional.inv_mul_nakayamaAut_mem_innerAlgAut`,
  `LinearMap.IsFrobeniusFunctional.nakayamaAut_outerAlgAut_eq`,
  `LinearMap.IsFrobeniusFunctional.exists_isSymmetricFrobeniusFunctional_iff_mem_innerAlgAut`,
  `LinearMap.IsFrobeniusFunctional.exists_isSymmetricFrobeniusFunctional_iff_outerAlgAut_eq_one`:
  intrinsic outer class of the Nakayama automorphism and inner-automorphism criterion for existence
  of a symmetric Frobenius functional.
* `Matrix.shearUnitFinTwoRat`, `Matrix.shearTraceFinTwoRat`,
  `Matrix.isFrobeniusFunctional_shearTraceFinTwoRat`,
  `Matrix.not_isSymmetricFrobeniusFunctional_shearTraceFinTwoRat`,
  `Matrix.nakayamaAut_shearTraceFinTwoRat_ne_one`,
  `Matrix.nakayamaAut_shearTraceFinTwoRat_mem_innerAlgAut`,
  `Matrix.not_isFrobeniusFunctional_zero_finTwo_rat`: concrete witnesses on
  `Matrix (Fin 2) (Fin 2) ℚ`.

## References

* Andrea Taccani, *Integral trace duality and the Witt filtration on Lubin--Tate space*,
  arXiv:2610.18246 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace LinearMap

/-! ### Transport, direct products, unit twists, and tracial descent -/

section ZeroAndUnits

variable {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]

/-- On any nontrivial `k`-algebra `A`, the zero linear functional is not a Frobenius functional. -/
@[simp]
theorem not_isFrobeniusFunctional_zero [Nontrivial A] :
    ¬ (0 : A →ₗ[k] k).IsFrobeniusFunctional := fun h ↦
  one_ne_zero (h.eq_zero_of_forall_left (a := (1 : A)) fun _ ↦ rfl)

/-- On any nontrivial `k`-algebra `A`, the zero linear functional is not a symmetric Frobenius
functional. -/
@[simp]
theorem not_isSymmetricFrobeniusFunctional_zero [Nontrivial A] :
    ¬ (0 : A →ₗ[k] k).IsSymmetricFrobeniusFunctional := fun h ↦
  not_isFrobeniusFunctional_zero h.isFrobeniusFunctional

/-- A symmetric Frobenius functional on `A` induces a symmetric Frobenius functional on `Aᵐᵒᵖ`
through `MulOpposite.unop`. -/
theorem IsSymmetricFrobeniusFunctional.op {φ : A →ₗ[k] k}
    (hφ : φ.IsSymmetricFrobeniusFunctional) :
    (φ ∘ₗ (MulOpposite.opLinearEquiv k (M := A)).symm.toLinearMap).IsSymmetricFrobeniusFunctional
    where
  isFrobeniusFunctional := hφ.isFrobeniusFunctional.op
  apply_mul_comm a b := by simpa using hφ.apply_mul_comm b.unop a.unop

/-- Left-twisting a linear functional by a unit `u : Aˣ` yields a Frobenius functional if and only
if the original functional is Frobenius. -/
@[simp, grind =]
theorem isFrobeniusFunctional_comp_mulLeft_unit_iff (u : Aˣ) (φ : A →ₗ[k] k) :
    (φ ∘ₗ LinearMap.mulLeft k (u : A)).IsFrobeniusFunctional ↔ φ.IsFrobeniusFunctional := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_mulLeft_unit u⟩
  have h' := h.comp_mulLeft_unit u⁻¹
  have heq : (φ ∘ₗ LinearMap.mulLeft k (u : A)) ∘ₗ LinearMap.mulLeft k (↑u⁻¹ : A) = φ := by
    ext x
    simp [← mul_assoc]
  rwa [heq] at h'

/-- Right-twisting a Frobenius functional by a unit `u : Aˣ` yields a Frobenius functional. -/
theorem IsFrobeniusFunctional.comp_mulRight_unit {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (u : Aˣ) :
    (φ ∘ₗ LinearMap.mulRight k (u : A)).IsFrobeniusFunctional := by
  refine isFrobeniusFunctional_iff.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · refine hφ.eq_zero_of_forall_left fun c ↦ ?_
    simpa [mul_assoc] using ha (c * (↑u⁻¹ : A))
  · have hbu : b * (u : A) = 0 := hφ.eq_zero_of_forall_right fun a ↦ by
      simpa [mul_assoc] using hb a
    simpa [mul_assoc] using congrArg (· * (↑u⁻¹ : A)) hbu

/-- Right-twisting a linear functional by a unit `u : Aˣ` yields a Frobenius functional if and only
if the original functional is Frobenius. -/
@[simp, grind =]
theorem isFrobeniusFunctional_comp_mulRight_unit_iff (u : Aˣ) (φ : A →ₗ[k] k) :
    (φ ∘ₗ LinearMap.mulRight k (u : A)).IsFrobeniusFunctional ↔ φ.IsFrobeniusFunctional := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_mulRight_unit u⟩
  have h' := h.comp_mulRight_unit u⁻¹
  have heq : (φ ∘ₗ LinearMap.mulRight k (u : A)) ∘ₗ LinearMap.mulRight k (↑u⁻¹ : A) = φ := by
    ext x
    simp [mul_assoc]
  rwa [heq] at h'

/-- Left-twisting a symmetric Frobenius functional by a central unit yields a symmetric Frobenius
functional. -/
theorem IsSymmetricFrobeniusFunctional.comp_mulLeft_unit_of_mem_center {φ : A →ₗ[k] k}
    (hφ : φ.IsSymmetricFrobeniusFunctional) {u : Aˣ} (hu : (u : A) ∈ Subalgebra.center k A) :
    (φ ∘ₗ LinearMap.mulLeft k (u : A)).IsSymmetricFrobeniusFunctional where
  isFrobeniusFunctional := hφ.isFrobeniusFunctional.comp_mulLeft_unit u
  apply_mul_comm a b := by
    simp only [coe_comp, Function.comp_apply, mulLeft_apply]
    calc
      φ ((u : A) * (a * b)) = φ (((u : A) * a) * b) := by rw [mul_assoc]
      _ = φ (b * ((u : A) * a)) := hφ.apply_mul_comm _ b
      _ = φ (b * (a * (u : A))) := by rw [Subalgebra.mem_center_iff.mp hu a]
      _ = φ ((b * a) * (u : A)) := by rw [mul_assoc]
      _ = φ ((u : A) * (b * a)) := hφ.apply_mul_comm _ _

/-- Right-twisting a symmetric Frobenius functional by a central unit yields a symmetric Frobenius
functional. -/
theorem IsSymmetricFrobeniusFunctional.comp_mulRight_unit_of_mem_center {φ : A →ₗ[k] k}
    (hφ : φ.IsSymmetricFrobeniusFunctional) {u : Aˣ} (hu : (u : A) ∈ Subalgebra.center k A) :
    (φ ∘ₗ LinearMap.mulRight k (u : A)).IsSymmetricFrobeniusFunctional where
  isFrobeniusFunctional := hφ.isFrobeniusFunctional.comp_mulRight_unit u
  apply_mul_comm a b := by
    simp only [coe_comp, Function.comp_apply, mulRight_apply]
    calc
      φ ((a * b) * (u : A)) = φ ((u : A) * (a * b)) := hφ.apply_mul_comm _ _
      _ = φ (((u : A) * a) * b) := by rw [mul_assoc]
      _ = φ (b * ((u : A) * a)) := hφ.apply_mul_comm _ b
      _ = φ (b * (a * (u : A))) := by rw [Subalgebra.mem_center_iff.mp hu a]
      _ = φ ((b * a) * (u : A)) := by rw [mul_assoc]

end ZeroAndUnits

section TransportAndProd

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Semiring B] [Algebra k A] [Algebra k B]

/-- Transporting a Frobenius functional `φ : A →ₗ[k] k` along `e : A ≃ₐ[k] B` produces a Frobenius
functional `φ ∘ₗ e.symm.toLinearMap` on `B`. -/
theorem IsFrobeniusFunctional.comp_algEquiv_symm {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (e : A ≃ₐ[k] B) :
    (φ ∘ₗ e.symm.toLinearMap).IsFrobeniusFunctional := by
  refine isFrobeniusFunctional_iff.mpr ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · refine e.symm.injective ?_
    rw [map_zero]
    refine hφ.eq_zero_of_forall_left fun b ↦ ?_
    simpa using hx (e b)
  · refine e.symm.injective ?_
    rw [map_zero]
    refine hφ.eq_zero_of_forall_right fun a ↦ ?_
    simpa using hy (e a)

/-- Pulling back a Frobenius functional `ψ : B →ₗ[k] k` along `e : A ≃ₐ[k] B` produces a Frobenius
functional `ψ ∘ₗ e.toLinearMap` on `A`. -/
theorem IsFrobeniusFunctional.comp_algEquiv {ψ : B →ₗ[k] k}
    (hψ : ψ.IsFrobeniusFunctional) (e : A ≃ₐ[k] B) :
    (ψ ∘ₗ e.toLinearMap).IsFrobeniusFunctional :=
  hψ.comp_algEquiv_symm e.symm

/-- For an algebra equivalence `e : A ≃ₐ[k] B`, `φ ∘ₗ e.symm.toLinearMap` is a Frobenius functional
on `B` if and only if `φ` is a Frobenius functional on `A`. -/
@[simp, grind =]
theorem isFrobeniusFunctional_comp_algEquiv_symm_iff (e : A ≃ₐ[k] B) (φ : A →ₗ[k] k) :
    (φ ∘ₗ e.symm.toLinearMap).IsFrobeniusFunctional ↔ φ.IsFrobeniusFunctional := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_algEquiv_symm e⟩
  have h' := h.comp_algEquiv_symm e.symm
  have heq : (φ ∘ₗ e.symm.toLinearMap) ∘ₗ e.toLinearMap = φ := by
    ext a
    simp
  exact heq ▸ h'

/-- For an algebra equivalence `e : A ≃ₐ[k] B`, `ψ ∘ₗ e.toLinearMap` is a Frobenius functional on
`A` if and only if `ψ` is a Frobenius functional on `B`. -/
theorem isFrobeniusFunctional_comp_algEquiv_iff (e : A ≃ₐ[k] B) (ψ : B →ₗ[k] k) :
    (ψ ∘ₗ e.toLinearMap).IsFrobeniusFunctional ↔ ψ.IsFrobeniusFunctional :=
  isFrobeniusFunctional_comp_algEquiv_symm_iff e.symm ψ

/-- Transporting a symmetric Frobenius functional `φ : A →ₗ[k] k` along `e : A ≃ₐ[k] B` produces a
symmetric Frobenius functional on `B`. -/
theorem IsSymmetricFrobeniusFunctional.comp_algEquiv_symm {φ : A →ₗ[k] k}
    (hφ : φ.IsSymmetricFrobeniusFunctional) (e : A ≃ₐ[k] B) :
    (φ ∘ₗ e.symm.toLinearMap).IsSymmetricFrobeniusFunctional where
  isFrobeniusFunctional := hφ.isFrobeniusFunctional.comp_algEquiv_symm e
  apply_mul_comm x y := by simpa using hφ.apply_mul_comm (e.symm x) (e.symm y)

/-- Pulling back a symmetric Frobenius functional `ψ : B →ₗ[k] k` along `e : A ≃ₐ[k] B` produces a
symmetric Frobenius functional on `A`. -/
theorem IsSymmetricFrobeniusFunctional.comp_algEquiv {ψ : B →ₗ[k] k}
    (hψ : ψ.IsSymmetricFrobeniusFunctional) (e : A ≃ₐ[k] B) :
    (ψ ∘ₗ e.toLinearMap).IsSymmetricFrobeniusFunctional :=
  hψ.comp_algEquiv_symm e.symm

/-- For an algebra equivalence `e : A ≃ₐ[k] B`, `φ ∘ₗ e.symm.toLinearMap` is a symmetric Frobenius
functional on `B` if and only if `φ` is a symmetric Frobenius functional on `A`. -/
@[simp, grind =]
theorem isSymmetricFrobeniusFunctional_comp_algEquiv_symm_iff
    (e : A ≃ₐ[k] B) (φ : A →ₗ[k] k) :
    (φ ∘ₗ e.symm.toLinearMap).IsSymmetricFrobeniusFunctional ↔
      φ.IsSymmetricFrobeniusFunctional := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_algEquiv_symm e⟩
  have h' := h.comp_algEquiv_symm e.symm
  have heq : (φ ∘ₗ e.symm.toLinearMap) ∘ₗ e.toLinearMap = φ := by
    ext a
    simp
  exact heq ▸ h'

/-- For an algebra equivalence `e : A ≃ₐ[k] B`, `ψ ∘ₗ e.toLinearMap` is a symmetric Frobenius
functional on `A` if and only if `ψ` is a symmetric Frobenius functional on `B`. -/
theorem isSymmetricFrobeniusFunctional_comp_algEquiv_iff (e : A ≃ₐ[k] B) (ψ : B →ₗ[k] k) :
    (ψ ∘ₗ e.toLinearMap).IsSymmetricFrobeniusFunctional ↔ ψ.IsSymmetricFrobeniusFunctional :=
  isSymmetricFrobeniusFunctional_comp_algEquiv_symm_iff e.symm ψ

/-- The copairing `φ.coprod ψ : A × B →ₗ[k] k` of two Frobenius functionals is a Frobenius
functional on the direct product algebra `A × B`. -/
theorem IsFrobeniusFunctional.coprod {φ : A →ₗ[k] k} {ψ : B →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (hψ : ψ.IsFrobeniusFunctional) :
    (φ.coprod ψ).IsFrobeniusFunctional := by
  refine isFrobeniusFunctional_iff.mpr ⟨fun x hx ↦ Prod.ext ?_ ?_, fun y hy ↦ Prod.ext ?_ ?_⟩
  · refine hφ.eq_zero_of_forall_left fun a₂ ↦ ?_
    simpa using hx (a₂, 0)
  · refine hψ.eq_zero_of_forall_left fun b₂ ↦ ?_
    simpa using hx (0, b₂)
  · refine hφ.eq_zero_of_forall_right fun a₁ ↦ ?_
    simpa using hy (a₁, 0)
  · refine hψ.eq_zero_of_forall_right fun b₁ ↦ ?_
    simpa using hy (0, b₁)

/-- On a direct product `A × B` of `k`-algebras, `φ.coprod ψ` is a Frobenius functional if and only
if both `φ` and `ψ` are Frobenius functionals. -/
@[simp, grind =]
theorem isFrobeniusFunctional_coprod_iff {φ : A →ₗ[k] k} {ψ : B →ₗ[k] k} :
    (φ.coprod ψ).IsFrobeniusFunctional ↔ φ.IsFrobeniusFunctional ∧ ψ.IsFrobeniusFunctional := by
  refine ⟨fun h ↦ ⟨isFrobeniusFunctional_iff.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩,
    isFrobeniusFunctional_iff.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩, fun ⟨hφ, hψ⟩ ↦ hφ.coprod hψ⟩
  · exact congrArg Prod.fst <| h.eq_zero_of_forall_left (a := (a, 0)) fun y ↦ by simpa using ha y.1
  · exact congrArg Prod.fst <| h.eq_zero_of_forall_right (b := (b, 0)) fun x ↦ by simpa using hb x.1
  · exact congrArg Prod.snd <| h.eq_zero_of_forall_left (a := (0, a)) fun y ↦ by simpa using ha y.2
  · exact congrArg Prod.snd <| h.eq_zero_of_forall_right (b := (0, b)) fun x ↦ by simpa using hb x.2

/-- The copairing `φ.coprod ψ : A × B →ₗ[k] k` of two symmetric Frobenius functionals is a
symmetric Frobenius functional on `A × B`. -/
theorem IsSymmetricFrobeniusFunctional.coprod {φ : A →ₗ[k] k} {ψ : B →ₗ[k] k}
    (hφ : φ.IsSymmetricFrobeniusFunctional) (hψ : ψ.IsSymmetricFrobeniusFunctional) :
    (φ.coprod ψ).IsSymmetricFrobeniusFunctional where
  isFrobeniusFunctional := hφ.isFrobeniusFunctional.coprod hψ.isFrobeniusFunctional
  apply_mul_comm x y := by
    simp [hφ.apply_mul_comm x.1 y.1, hψ.apply_mul_comm x.2 y.2]

/-- On a direct product `A × B` of `k`-algebras, `φ.coprod ψ` is a symmetric Frobenius functional
if and only if both `φ` and `ψ` are symmetric Frobenius functionals. -/
@[simp, grind =]
theorem isSymmetricFrobeniusFunctional_coprod_iff {φ : A →ₗ[k] k} {ψ : B →ₗ[k] k} :
    (φ.coprod ψ).IsSymmetricFrobeniusFunctional ↔
      φ.IsSymmetricFrobeniusFunctional ∧ ψ.IsSymmetricFrobeniusFunctional := by
  refine ⟨fun h ↦ ?_, fun ⟨hφ, hψ⟩ ↦ hφ.coprod hψ⟩
  obtain ⟨hφ, hψ⟩ := isFrobeniusFunctional_coprod_iff.mp h.isFrobeniusFunctional
  refine ⟨⟨hφ, fun a₁ a₂ ↦ ?_⟩, ⟨hψ, fun b₁ b₂ ↦ ?_⟩⟩
  · simpa using h.apply_mul_comm (a₁, 0) (a₂, 0)
  · simpa using h.apply_mul_comm (0, b₁) (0, b₂)

end TransportAndProd

section CommRing

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- Two elements pairing identically from the left against a Frobenius functional over a
commutative ring are equal. -/
theorem IsFrobeniusFunctional.eq_of_forall_apply_mul_eq_left {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) {x y : A} (h : ∀ b, φ (x * b) = φ (y * b)) : x = y :=
  sub_eq_zero.mp <| hφ.eq_zero_of_forall_left fun b ↦ by rw [sub_mul, map_sub, h, sub_self]

/-- Over a commutative ring `k`, given a symmetric Frobenius functional `φ` on `A` and a unit
`u : Aˣ`, the left-twisted functional `φ ∘ₗ LinearMap.mulLeft k (u : A)` is symmetric if and only
if `u` belongs to the center `Subalgebra.center k A`. -/
theorem IsSymmetricFrobeniusFunctional.comp_mulLeft_unit_iff_mem_center {φ : A →ₗ[k] k}
    (hφ : φ.IsSymmetricFrobeniusFunctional) (u : Aˣ) :
    (φ ∘ₗ LinearMap.mulLeft k (u : A)).IsSymmetricFrobeniusFunctional ↔
      (u : A) ∈ Subalgebra.center k A := by
  refine ⟨fun hu ↦ Subalgebra.mem_center_iff.mpr fun a ↦ ?_,
    fun hu ↦ hφ.comp_mulLeft_unit_of_mem_center hu⟩
  refine hφ.isFrobeniusFunctional.eq_of_forall_apply_mul_eq fun b ↦ ?_
  calc
    φ (b * (a * (u : A))) = φ ((a * (u : A)) * b) := hφ.apply_mul_comm b _
    _ = φ (a * ((u : A) * b)) := by rw [mul_assoc]
    _ = φ (((u : A) * b) * a) := hφ.apply_mul_comm a _
    _ = (φ ∘ₗ LinearMap.mulLeft k (u : A)) (b * a) := by simp [mul_assoc]
    _ = (φ ∘ₗ LinearMap.mulLeft k (u : A)) (a * b) := hu.apply_mul_comm b a
    _ = φ (((u : A) * a) * b) := by simp [mul_assoc]
    _ = φ (b * ((u : A) * a)) := hφ.apply_mul_comm _ b

/-- Over a commutative ring `k`, given a symmetric Frobenius functional `φ` on `A` and a unit
`u : Aˣ`, the right-twisted functional `φ ∘ₗ LinearMap.mulRight k (u : A)` is symmetric if and only
if `u` belongs to the center `Subalgebra.center k A`. -/
theorem IsSymmetricFrobeniusFunctional.comp_mulRight_unit_iff_mem_center {φ : A →ₗ[k] k}
    (hφ : φ.IsSymmetricFrobeniusFunctional) (u : Aˣ) :
    (φ ∘ₗ LinearMap.mulRight k (u : A)).IsSymmetricFrobeniusFunctional ↔
      (u : A) ∈ Subalgebra.center k A := by
  have heq : φ ∘ₗ LinearMap.mulRight k (u : A) = φ ∘ₗ LinearMap.mulLeft k (u : A) := by
    ext x
    simpa using hφ.apply_mul_comm x (u : A)
  rw [heq, hφ.comp_mulLeft_unit_iff_mem_center]

/-- Over a commutative ring `k`, a Frobenius functional `φ : A →ₗ[k] k` is symmetric if and only if
it vanishes on the commutator submodule `TauCeti.commutatorSubmodule k A`. -/
theorem IsFrobeniusFunctional.isSymmetricFrobeniusFunctional_iff_commutatorSubmodule_le_ker
    {φ : A →ₗ[k] k} (hφ : φ.IsFrobeniusFunctional) :
    φ.IsSymmetricFrobeniusFunctional ↔ TauCeti.commutatorSubmodule k A ≤ LinearMap.ker φ :=
  ⟨fun h ↦ (TauCeti.commutatorSubmodule_le_ker_iff φ).mpr h.apply_mul_comm,
    fun h ↦ ⟨hφ, (TauCeti.commutatorSubmodule_le_ker_iff φ).mp h⟩⟩

/-- Over a commutative ring `k`, a linear functional `φ : A →ₗ[k] k` is a symmetric Frobenius
functional if and only if it is a Frobenius functional whose kernel contains
`TauCeti.commutatorSubmodule k A`. -/
theorem isSymmetricFrobeniusFunctional_iff_commutatorSubmodule_le_ker (φ : A →ₗ[k] k) :
    φ.IsSymmetricFrobeniusFunctional ↔
      φ.IsFrobeniusFunctional ∧ TauCeti.commutatorSubmodule k A ≤ LinearMap.ker φ :=
  ⟨fun h ↦ ⟨h.isFrobeniusFunctional,
      (h.isFrobeniusFunctional.isSymmetricFrobeniusFunctional_iff_commutatorSubmodule_le_ker).mp h⟩,
    fun ⟨hφ, hker⟩ ↦ hφ.isSymmetricFrobeniusFunctional_iff_commutatorSubmodule_le_ker.mpr hker⟩

end CommRing

/-! ### Finite-dimensional unit classification and the relative twist unit -/

section UnitClassification

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- Given a Frobenius functional `φ` on a finite-dimensional `k`-algebra `A`, the left-multiplied
functional `x ↦ φ (c * x)` is a Frobenius functional if and only if `c` is a unit of `A`. -/
theorem IsFrobeniusFunctional.isFrobeniusFunctional_comp_mulLeft_iff_isUnit {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (c : A) :
    (φ ∘ₗ LinearMap.mulLeft k c).IsFrobeniusFunctional ↔ IsUnit c := by
  refine ⟨fun hψ ↦ ?_, ?_⟩
  · have hinj : Function.Injective (LinearMap.mulLeft k c) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro a ha
      have hca : c * a = 0 := LinearMap.mem_ker.mp ha
      refine hψ.eq_zero_of_forall_left fun b ↦ ?_
      simp [← mul_assoc, hca]
    have hsurj : Function.Surjective (LinearMap.mulLeft k c) :=
      LinearMap.injective_iff_surjective.mp hinj
    obtain ⟨d, hcd⟩ := hsurj 1
    change c * d = 1 at hcd
    have hdc : d * c = 1 := by
      refine sub_eq_zero.mp <| hinj ?_
      change c * (d * c - 1) = c * 0
      rw [mul_sub, ← mul_assoc, hcd, one_mul, mul_one, sub_self, mul_zero]
    exact ⟨⟨c, d, hcd, hdc⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    exact hφ.comp_mulLeft_unit u

/-- Given a Frobenius functional `φ` on a finite-dimensional `k`-algebra `A`, the right-multiplied
functional `x ↦ φ (x * c)` is a Frobenius functional if and only if `c` is a unit of `A`. -/
theorem IsFrobeniusFunctional.isFrobeniusFunctional_comp_mulRight_iff_isUnit {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (c : A) :
    (φ ∘ₗ LinearMap.mulRight k c).IsFrobeniusFunctional ↔ IsUnit c := by
  refine ⟨fun hψ ↦ ?_, ?_⟩
  · have hinj : Function.Injective (LinearMap.mulRight k c) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro b hb
      have hbc : b * c = 0 := LinearMap.mem_ker.mp hb
      refine hψ.eq_zero_of_forall_right fun a ↦ ?_
      simp [mul_assoc, hbc]
    have hsurj : Function.Surjective (LinearMap.mulRight k c) :=
      LinearMap.injective_iff_surjective.mp hinj
    obtain ⟨d, hdc⟩ := hsurj 1
    change d * c = 1 at hdc
    have hcd : c * d = 1 := by
      refine sub_eq_zero.mp <| hinj ?_
      change (c * d - 1) * c = 0 * c
      rw [sub_mul, mul_assoc, hdc, mul_one, one_mul, sub_self, zero_mul]
    exact ⟨⟨c, d, hcd, hdc⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    exact hφ.comp_mulRight_unit u

/-- Given two Frobenius functionals `φ` and `ψ` on a finite-dimensional `k`-algebra `A`,
`hφ.twistUnit hψ : Aˣ` is the unique unit `u` of `A` such that `ψ x = φ (u * x)` for all `x : A`. -/
noncomputable def IsFrobeniusFunctional.twistUnit {φ ψ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (hψ : ψ.IsFrobeniusFunctional) : Aˣ :=
  ((hφ.isFrobeniusFunctional_comp_mulLeft_iff_isUnit (hφ.toDualEquiv.symm ψ)).mp
    (by
      have heq : φ ∘ₗ LinearMap.mulLeft k (hφ.toDualEquiv.symm ψ) = ψ := by
        ext x
        rw [coe_comp, Function.comp_apply, mulLeft_apply, ← hφ.toDualEquiv_apply_apply,
          hφ.toDualEquiv.apply_symm_apply]
      rwa [heq])).unit

/-- The underlying algebra element of `hφ.twistUnit hψ` is `hφ.toDualEquiv.symm ψ`. -/
theorem IsFrobeniusFunctional.twistUnit_def {φ ψ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (hψ : ψ.IsFrobeniusFunctional) :
    (hφ.twistUnit hψ : A) = hφ.toDualEquiv.symm ψ := by
  exact IsUnit.unit_spec _

/-- Evaluating `φ` after left multiplication by `hφ.twistUnit hψ` recovers `ψ`. -/
@[simp, grind =]
theorem IsFrobeniusFunctional.twistUnit_spec {φ ψ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (hψ : ψ.IsFrobeniusFunctional) (x : A) :
    φ ((hφ.twistUnit hψ : A) * x) = ψ x := by
  rw [hφ.twistUnit_def, ← hφ.toDualEquiv_apply_apply, hφ.toDualEquiv.apply_symm_apply]

/-- Composing `φ` with left multiplication by `hφ.twistUnit hψ` recovers `ψ` as a linear map. -/
@[simp, grind =]
theorem IsFrobeniusFunctional.comp_mulLeft_twistUnit {φ ψ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (hψ : ψ.IsFrobeniusFunctional) :
    φ ∘ₗ LinearMap.mulLeft k (hφ.twistUnit hψ : A) = ψ := by
  ext x
  exact hφ.twistUnit_spec hψ x

/-- Uniqueness of `hφ.twistUnit hψ`: any unit `u : Aˣ` satisfying `ψ x = φ (u * x)` for all `x`
equals `hφ.twistUnit hψ`. -/
theorem IsFrobeniusFunctional.eq_twistUnit {φ ψ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (hψ : ψ.IsFrobeniusFunctional) {u : Aˣ}
    (hu : ∀ x : A, ψ x = φ ((u : A) * x)) : u = hφ.twistUnit hψ := by
  apply Units.ext
  refine hφ.eq_of_forall_apply_mul_eq_left fun x ↦ ?_
  rw [← hu x, hφ.twistUnit_spec hψ x]

/-- A unit `u : Aˣ` satisfies `ψ x = φ (u * x)` for all `x : A` if and only if
`u = hφ.twistUnit hψ`. -/
theorem IsFrobeniusFunctional.eq_twistUnit_iff {φ ψ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (hψ : ψ.IsFrobeniusFunctional) (u : Aˣ) :
    (∀ x : A, ψ x = φ ((u : A) * x)) ↔ u = hφ.twistUnit hψ :=
  ⟨hφ.eq_twistUnit hψ, fun h x ↦ by rw [h, hφ.twistUnit_spec]⟩

/-- The relative twist unit from a Frobenius functional to itself is `1`. -/
@[simp, grind =]
theorem IsFrobeniusFunctional.twistUnit_self {φ : A →ₗ[k] k} (hφ : φ.IsFrobeniusFunctional) :
    hφ.twistUnit hφ = 1 :=
  (hφ.eq_twistUnit hφ fun x ↦ by simp).symm

/-- The relative twist unit from `φ` to `φ ∘ₗ LinearMap.mulLeft k (u : A)` is `u`. -/
@[simp, grind =]
theorem IsFrobeniusFunctional.twistUnit_comp_mulLeft_unit {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (u : Aˣ) :
    hφ.twistUnit (hφ.comp_mulLeft_unit u) = u :=
  (hφ.eq_twistUnit (hφ.comp_mulLeft_unit u) fun _ ↦ rfl).symm

/-- Cocycle multiplicativity of `twistUnit` across three Frobenius functionals. -/
theorem IsFrobeniusFunctional.twistUnit_mul_twistUnit {φ ψ χ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (hψ : ψ.IsFrobeniusFunctional)
    (hχ : χ.IsFrobeniusFunctional) :
    hφ.twistUnit hψ * hψ.twistUnit hχ = hφ.twistUnit hχ := by
  refine hφ.eq_twistUnit hχ fun x ↦ ?_
  rw [Units.val_mul, mul_assoc, hφ.twistUnit_spec hψ, hψ.twistUnit_spec hχ]

/-- Swapping the order of two Frobenius functionals inverts their relative twist unit. -/
theorem IsFrobeniusFunctional.twistUnit_symm {φ ψ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (hψ : ψ.IsFrobeniusFunctional) :
    hψ.twistUnit hφ = (hφ.twistUnit hψ)⁻¹ :=
  mul_eq_one_iff_eq_inv'.mp <| by rw [hφ.twistUnit_mul_twistUnit hψ hφ, hφ.twistUnit_self]

/-- Any two Frobenius functionals `φ, ψ` on a finite-dimensional `k`-algebra `A` differ on the left
by a unique unit `u : Aˣ` pointwise (`∀ x, ψ x = φ (u * x)`). -/
theorem IsFrobeniusFunctional.existsUnique_unit_of_isFrobeniusFunctional {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) {ψ : A →ₗ[k] k} (hψ : ψ.IsFrobeniusFunctional) :
    ∃! u : Aˣ, ∀ x : A, ψ x = φ ((u : A) * x) :=
  ⟨hφ.twistUnit hψ, fun x ↦ (hφ.twistUnit_spec hψ x).symm, fun _ hu ↦ hφ.eq_twistUnit hψ hu⟩

/-- Bundled linear-map form of unit classification: for any two Frobenius functionals `φ, ψ` on a
finite-dimensional `k`-algebra `A`, there exists a unique unit `u : Aˣ` such that
`ψ = φ ∘ₗ LinearMap.mulLeft k (u : A)`. -/
theorem IsFrobeniusFunctional.existsUnique_unit_comp_mulLeft_eq {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) {ψ : A →ₗ[k] k} (hψ : ψ.IsFrobeniusFunctional) :
    ∃! u : Aˣ, ψ = φ ∘ₗ LinearMap.mulLeft k (u : A) :=
  ⟨hφ.twistUnit hψ, (hφ.comp_mulLeft_twistUnit hψ).symm,
    fun _ hu ↦ hφ.eq_twistUnit hψ fun x ↦ LinearMap.congr_fun hu x⟩

end UnitClassification

/-! ### Nakayama transformation law, center invariance, outer uniqueness, and symmetry -/

section NakayamaTransport

variable {k A B : Type*} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [FiniteDimensional k A] [FiniteDimensional k B]

/-- Transport naturality of the Nakayama automorphism along an algebra isomorphism
`e : A ≃ₐ[k] B`: the Nakayama automorphism of `φ ∘ₗ e.symm.toLinearMap` is `e ∘ ν_φ ∘ e⁻¹`. -/
theorem IsFrobeniusFunctional.nakayamaAut_comp_algEquiv_symm {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (e : A ≃ₐ[k] B) :
    (hφ.comp_algEquiv_symm e).nakayamaAut = e.symm.trans (hφ.nakayamaAut.trans e) := by
  ext x
  exact congrFun ((hφ.comp_algEquiv_symm e).coe_nakayamaAut_eq
    (σ := ⇑(e.symm.trans (hφ.nakayamaAut.trans e))) fun x y ↦ by
      simp [map_mul, hφ.apply_mul_nakayamaAut]) x

/-- Pointwise evaluation of the Nakayama automorphism of `φ ∘ₗ e.symm.toLinearMap`. -/
@[simp, grind =]
theorem IsFrobeniusFunctional.nakayamaAut_comp_algEquiv_symm_apply {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (e : A ≃ₐ[k] B) (x : B) :
    (hφ.comp_algEquiv_symm e).nakayamaAut x = e (hφ.nakayamaAut (e.symm x)) := by
  rw [hφ.nakayamaAut_comp_algEquiv_symm e]
  rfl

/-- The Nakayama automorphism of the direct-product copairing `φ.coprod ψ` on `A × B` is the
componentwise product `hφ.nakayamaAut.prodCongr hψ.nakayamaAut`. -/
theorem IsFrobeniusFunctional.nakayamaAut_coprod {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) {ψ : B →ₗ[k] k} (hψ : ψ.IsFrobeniusFunctional) :
    (hφ.coprod hψ).nakayamaAut = hφ.nakayamaAut.prodCongr hψ.nakayamaAut := by
  ext x <;>
  · have h := congrFun ((hφ.coprod hψ).coe_nakayamaAut_eq
      (σ := ⇑(hφ.nakayamaAut.prodCongr hψ.nakayamaAut)) fun p q ↦ by
        simp [hφ.apply_mul_nakayamaAut, hψ.apply_mul_nakayamaAut]) x
    exact congrArg _ h

/-- Pointwise evaluation of the Nakayama automorphism of `φ.coprod ψ` on `A × B`. -/
@[simp, grind =]
theorem IsFrobeniusFunctional.nakayamaAut_coprod_apply {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) {ψ : B →ₗ[k] k} (hψ : ψ.IsFrobeniusFunctional) (x : A × B) :
    (hφ.coprod hψ).nakayamaAut x = (hφ.nakayamaAut x.1, hψ.nakayamaAut x.2) := by
  rw [hφ.nakayamaAut_coprod hψ]
  rfl

end NakayamaTransport

section NakayamaOuter

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- Equal Frobenius functionals determine equal Nakayama automorphisms. -/
theorem IsFrobeniusFunctional.nakayamaAut_congr {φ ψ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (hψ : ψ.IsFrobeniusFunctional) (h : φ = ψ) :
    hφ.nakayamaAut = hψ.nakayamaAut := by
  subst h
  rfl

/-- The Nakayama automorphism of any Frobenius functional fixes every element of the center
`Subalgebra.center k A` pointwise. -/
theorem IsFrobeniusFunctional.nakayamaAut_apply_of_mem_center {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) {z : A} (hz : z ∈ Subalgebra.center k A) :
    hφ.nakayamaAut z = z :=
  hφ.eq_of_forall_apply_mul_eq fun b ↦ by
    rw [hφ.apply_mul_nakayamaAut, Subalgebra.mem_center_iff.mp hz b]

/-- Pointwise unit-twist transformation law for the Nakayama automorphism: left-twisting `φ` by a
unit `u : Aˣ` precomposes `hφ.nakayamaAut` with conjugation `a ↦ u * a * u⁻¹`. -/
@[simp, grind =]
theorem IsFrobeniusFunctional.nakayamaAut_comp_mulLeft_unit_apply {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (u : Aˣ) (a : A) :
    (hφ.comp_mulLeft_unit u).nakayamaAut a = hφ.nakayamaAut ((u : A) * a * (↑u⁻¹ : A)) :=
  congrFun ((hφ.comp_mulLeft_unit u).coe_nakayamaAut_eq
    (σ := fun x ↦ hφ.nakayamaAut ((u : A) * x * (↑u⁻¹ : A))) fun x y ↦ by
      simp only [coe_comp, Function.comp_apply, mulLeft_apply]
      calc
        φ ((u : A) * (y * hφ.nakayamaAut ((u : A) * x * (↑u⁻¹ : A)))) =
            φ (((u : A) * y) * hφ.nakayamaAut ((u : A) * x * (↑u⁻¹ : A))) := by
          rw [mul_assoc (u : A) y]
        _ = φ (((u : A) * x * (↑u⁻¹ : A)) * ((u : A) * y)) :=
            hφ.apply_mul_nakayamaAut _ ((u : A) * y)
        _ = φ ((u : A) * (x * y)) := by
            congr 1
            rw [mul_assoc ((u : A) * x) (↑u⁻¹ : A), ← mul_assoc (↑u⁻¹ : A) (u : A) y,
              Units.inv_mul, one_mul, mul_assoc]) a

/-- Equivalent postcomposed pointwise form of the Nakayama unit-twist transformation law:
`(hφ.comp_mulLeft_unit u).nakayamaAut a = ν(u) * ν(a) * ν(u)⁻¹`. -/
theorem IsFrobeniusFunctional.nakayamaAut_comp_mulLeft_unit_apply_eq_map_mul {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (u : Aˣ) (a : A) :
    (hφ.comp_mulLeft_unit u).nakayamaAut a =
      (Units.map hφ.nakayamaAut.toMonoidHom u : A) * hφ.nakayamaAut a *
        (↑(Units.map hφ.nakayamaAut.toMonoidHom u)⁻¹ : A) := by
  rw [hφ.nakayamaAut_comp_mulLeft_unit_apply, map_mul, map_mul]
  simp

/-- Bundled unit-twist transformation law in `A ≃ₐ[k] A`: left-twisting `φ` by `u : Aˣ` multiplies
`hφ.nakayamaAut` on the right by the inner automorphism `Ad_u`. -/
theorem IsFrobeniusFunctional.nakayamaAut_comp_mulLeft_unit {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (u : Aˣ) :
    (hφ.comp_mulLeft_unit u).nakayamaAut =
      hφ.nakayamaAut * MulSemiringAction.toAlgAut (ConjAct Aˣ) k A (ConjAct.toConjAct u) := by
  ext a
  rw [hφ.nakayamaAut_comp_mulLeft_unit_apply]
  simp [AlgEquiv.mul_apply, ConjAct.units_smul_def]

/-- Equivalent bundled unit-twist transformation law in `A ≃ₐ[k] A`: left-twisting `φ` by `u : Aˣ`
multiplies `hφ.nakayamaAut` on the left by `Ad_{ν(u)}`. -/
theorem IsFrobeniusFunctional.nakayamaAut_comp_mulLeft_unit_eq_conj_mul {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (u : Aˣ) :
    (hφ.comp_mulLeft_unit u).nakayamaAut =
      MulSemiringAction.toAlgAut (ConjAct Aˣ) k A
        (ConjAct.toConjAct (Units.map hφ.nakayamaAut.toMonoidHom u)) * hφ.nakayamaAut := by
  ext a
  rw [hφ.nakayamaAut_comp_mulLeft_unit_apply_eq_map_mul]
  simp [AlgEquiv.mul_apply, ConjAct.units_smul_def]

/-- For any two Frobenius functionals `φ, ψ` on `A`, `hψ.nakayamaAut` equals `hφ.nakayamaAut`
composed on the right with conjugation by `hφ.twistUnit hψ`. -/
theorem IsFrobeniusFunctional.nakayamaAut_eq_mul_twistUnit {φ ψ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (hψ : ψ.IsFrobeniusFunctional) :
    hψ.nakayamaAut =
      hφ.nakayamaAut *
        MulSemiringAction.toAlgAut (ConjAct Aˣ) k A (ConjAct.toConjAct (hφ.twistUnit hψ)) := by
  rw [hψ.nakayamaAut_congr (hφ.comp_mulLeft_unit (hφ.twistUnit hψ))
      (hφ.comp_mulLeft_twistUnit hψ).symm,
    hφ.nakayamaAut_comp_mulLeft_unit]

/-- For any two Frobenius functionals `φ, ψ` on `A`, `hψ.nakayamaAut` equals conjugation by
`hφ.nakayamaAut (hφ.twistUnit hψ)` composed on the right with `hφ.nakayamaAut`. -/
theorem IsFrobeniusFunctional.nakayamaAut_eq_conj_twistUnit_mul {φ ψ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (hψ : ψ.IsFrobeniusFunctional) :
    hψ.nakayamaAut =
      MulSemiringAction.toAlgAut (ConjAct Aˣ) k A
        (ConjAct.toConjAct (Units.map hφ.nakayamaAut.toMonoidHom (hφ.twistUnit hψ))) *
          hφ.nakayamaAut := by
  rw [hψ.nakayamaAut_congr (hφ.comp_mulLeft_unit (hφ.twistUnit hψ))
      (hφ.comp_mulLeft_twistUnit hψ).symm,
    hφ.nakayamaAut_comp_mulLeft_unit_eq_conj_mul]

/-- For any two Frobenius functionals `φ, ψ` on `A`, the ratio
`hψ.nakayamaAut * (hφ.nakayamaAut)⁻¹` is an inner algebra automorphism. -/
theorem IsFrobeniusFunctional.nakayamaAut_mul_inv_mem_innerAlgAut {φ ψ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (hψ : ψ.IsFrobeniusFunctional) :
    hψ.nakayamaAut * (hφ.nakayamaAut)⁻¹ ∈ TauCeti.innerAlgAut k A := by
  rw [hφ.nakayamaAut_eq_conj_twistUnit_mul hψ, mul_inv_cancel_right]
  exact (TauCeti.mem_innerAlgAut_iff k A _).mpr
    ⟨Units.map hφ.nakayamaAut.toMonoidHom (hφ.twistUnit hψ),
      fun x ↦ by simp [ConjAct.units_smul_def]⟩

/-- For any two Frobenius functionals `φ, ψ` on `A`, the ratio
`(hφ.nakayamaAut)⁻¹ * hψ.nakayamaAut` is an inner algebra automorphism. -/
theorem IsFrobeniusFunctional.inv_mul_nakayamaAut_mem_innerAlgAut {φ ψ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (hψ : ψ.IsFrobeniusFunctional) :
    (hφ.nakayamaAut)⁻¹ * hψ.nakayamaAut ∈ TauCeti.innerAlgAut k A := by
  rw [hφ.nakayamaAut_eq_mul_twistUnit hψ, inv_mul_cancel_left]
  exact (TauCeti.mem_innerAlgAut_iff k A _).mpr
    ⟨hφ.twistUnit hψ, fun x ↦ by simp [ConjAct.units_smul_def]⟩

/-- **Outer invariance of the Nakayama automorphism**: any two Frobenius functionals `φ, ψ` on a
finite-dimensional `k`-algebra `A` determine the exact same class in `TauCeti.OuterAlgAut k A`. -/
theorem IsFrobeniusFunctional.nakayamaAut_outerAlgAut_eq {φ ψ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (hψ : ψ.IsFrobeniusFunctional) :
    (QuotientGroup.mk hψ.nakayamaAut : TauCeti.OuterAlgAut k A) =
      QuotientGroup.mk hφ.nakayamaAut :=
  QuotientGroup.eq.mpr (hψ.inv_mul_nakayamaAut_mem_innerAlgAut hφ)

/-- For a Frobenius functional `φ` and a unit `u : Aˣ`, the left-twisted functional
`φ ∘ₗ LinearMap.mulLeft k (u : A)` is symmetric if and only if `hφ.nakayamaAut` equals conjugation
by `u⁻¹`. -/
theorem IsFrobeniusFunctional.isSymmetricFrobeniusFunctional_comp_mulLeft_unit_iff
    {φ : A →ₗ[k] k} (hφ : φ.IsFrobeniusFunctional) (u : Aˣ) :
    (φ ∘ₗ LinearMap.mulLeft k (u : A)).IsSymmetricFrobeniusFunctional ↔
      ∀ a : A, hφ.nakayamaAut a = (↑u⁻¹ : A) * a * (u : A) := by
  refine ⟨fun hs a ↦ ?_, fun hu ↦ ⟨hφ.comp_mulLeft_unit u, ?_⟩⟩
  · have h1 := hs.nakayamaAut_eq_refl
    have h2 : (hφ.comp_mulLeft_unit u).nakayamaAut ((↑u⁻¹ : A) * a * (u : A)) =
        (↑u⁻¹ : A) * a * (u : A) := by
      rw [h1]
      rfl
    rw [hφ.nakayamaAut_comp_mulLeft_unit_apply] at h2
    have hcancel : (u : A) * ((↑u⁻¹ : A) * a * (u : A)) * (↑u⁻¹ : A) = a := by
      calc
        (u : A) * ((↑u⁻¹ : A) * a * (u : A)) * (↑u⁻¹ : A) =
            ((u : A) * (↑u⁻¹ : A)) * a * ((u : A) * (↑u⁻¹ : A)) := by simp only [mul_assoc]
        _ = a := by simp
    rwa [hcancel] at h2
  · refine ((hφ.comp_mulLeft_unit u).nakayamaAut_eq_refl_iff).mp <| AlgEquiv.ext fun a ↦ ?_
    rw [hφ.nakayamaAut_comp_mulLeft_unit_apply, hu]
    calc
      (↑u⁻¹ : A) * ((u : A) * a * (↑u⁻¹ : A)) * (u : A) =
          ((↑u⁻¹ : A) * (u : A)) * a * ((↑u⁻¹ : A) * (u : A)) := by simp only [mul_assoc]
      _ = a := by simp

/-- **Inner-automorphism criterion for symmetric algebras**: given a Frobenius functional `φ` on a
finite-dimensional `k`-algebra `A`, `A` admits a symmetric Frobenius functional if and only if
`hφ.nakayamaAut ∈ TauCeti.innerAlgAut k A`. -/
theorem IsFrobeniusFunctional.exists_isSymmetricFrobeniusFunctional_iff_mem_innerAlgAut
    {φ : A →ₗ[k] k} (hφ : φ.IsFrobeniusFunctional) :
    (∃ ψ : A →ₗ[k] k, ψ.IsSymmetricFrobeniusFunctional) ↔
      hφ.nakayamaAut ∈ TauCeti.innerAlgAut k A := by
  refine ⟨fun ⟨ψ, hψ⟩ ↦ ?_, fun h_in ↦ ?_⟩
  · have hmem := hψ.isFrobeniusFunctional.inv_mul_nakayamaAut_mem_innerAlgAut hφ
    rw [hψ.nakayamaAut_eq_refl, show (AlgEquiv.refl : A ≃ₐ[k] A) = 1 from rfl, inv_one,
      one_mul] at hmem
    exact hmem
  · obtain ⟨v, hv⟩ := (TauCeti.mem_innerAlgAut_iff k A hφ.nakayamaAut).mp h_in
    refine ⟨φ ∘ₗ LinearMap.mulLeft k (↑v⁻¹ : A),
      (hφ.isSymmetricFrobeniusFunctional_comp_mulLeft_unit_iff v⁻¹).mpr fun a ↦ ?_⟩
    simpa using hv a

/-- Equivalent outer-automorphism formulation: given a Frobenius functional `φ` on a
finite-dimensional `k`-algebra `A`, `A` admits a symmetric Frobenius functional if and only if the
class of `hφ.nakayamaAut` in `TauCeti.OuterAlgAut k A` is trivial. -/
theorem IsFrobeniusFunctional.exists_isSymmetricFrobeniusFunctional_iff_outerAlgAut_eq_one
    {φ : A →ₗ[k] k} (hφ : φ.IsFrobeniusFunctional) :
    (∃ ψ : A →ₗ[k] k, ψ.IsSymmetricFrobeniusFunctional) ↔
      (QuotientGroup.mk hφ.nakayamaAut : TauCeti.OuterAlgAut k A) = 1 := by
  rw [hφ.exists_isSymmetricFrobeniusFunctional_iff_mem_innerAlgAut, QuotientGroup.eq_one_iff]

end NakayamaOuter

end LinearMap

/-! ### Explicit non-symmetric Frobenius witness on `Matrix (Fin 2) (Fin 2) ℚ` -/

namespace Matrix

/-- The unipotent upper-triangular shear unit `1 + E₀₁` in `(Matrix (Fin 2) (Fin 2) ℚ)ˣ`, with
explicit inverse `1 - E₀₁`. -/
def shearUnitFinTwoRat : (Matrix (Fin 2) (Fin 2) ℚ)ˣ where
  val := 1 + Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)
  inv := 1 - Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)
  val_inv := by
    have hsq :
        Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) *
          Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) = 0 :=
      Matrix.single_mul_single_of_ne (1 : ℚ) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (by decide) 1
    rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hsq, sub_zero, sub_add_cancel]
  inv_val := by
    have hsq :
        Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) *
          Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) = 0 :=
      Matrix.single_mul_single_of_ne (1 : ℚ) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (by decide) 1
    rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hsq, add_zero, add_sub_cancel_right]

/-- Underlying matrix formula for `Matrix.shearUnitFinTwoRat`. -/
@[simp, grind =]
theorem val_shearUnitFinTwoRat :
    (shearUnitFinTwoRat : Matrix (Fin 2) (Fin 2) ℚ) =
      1 + Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) := by
  rfl

/-- Explicit matrix formula for the inverse of `Matrix.shearUnitFinTwoRat` in
`Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem val_inv_shearUnitFinTwoRat :
    (↑shearUnitFinTwoRat⁻¹ : Matrix (Fin 2) (Fin 2) ℚ) =
      1 - Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) := by
  rfl

/-- The shear matrix `1 + E₀₁` does not belong to the center of `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem shearUnitFinTwoRat_notMem_center :
    (shearUnitFinTwoRat : Matrix (Fin 2) (Fin 2) ℚ) ∉
      Subalgebra.center ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  intro hmem
  have hcomm := Subalgebra.mem_center_iff.mp hmem (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ))
  rw [val_shearUnitFinTwoRat, mul_add, add_mul, mul_one, one_mul,
    Matrix.single_mul_single_same, mul_one,
    Matrix.single_mul_single_of_ne (1 : ℚ) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (by decide) 1,
    add_zero] at hcomm
  have h01 := congrFun (congrFun hcomm 0) 1
  simp at h01

/-- The shear-twisted trace functional `X ↦ tr ((1 + E₀₁) * X)` on `Matrix (Fin 2) (Fin 2) ℚ`. -/
def shearTraceFinTwoRat : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ :=
  Matrix.traceLinearMap (Fin 2) ℚ ℚ ∘ₗ
    LinearMap.mulLeft ℚ (shearUnitFinTwoRat : Matrix (Fin 2) (Fin 2) ℚ)

/-- Definitional expansion of `Matrix.shearTraceFinTwoRat`. -/
theorem shearTraceFinTwoRat_def :
    shearTraceFinTwoRat =
      Matrix.traceLinearMap (Fin 2) ℚ ℚ ∘ₗ
        LinearMap.mulLeft ℚ (shearUnitFinTwoRat : Matrix (Fin 2) (Fin 2) ℚ) := by
  rfl

/-- Pointwise trace evaluation `tr ((1 + E₀₁) * X)` of `Matrix.shearTraceFinTwoRat`. -/
@[simp, grind =]
theorem shearTraceFinTwoRat_apply (X : Matrix (Fin 2) (Fin 2) ℚ) :
    shearTraceFinTwoRat X =
      ((1 + Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) * X).trace := by
  rfl

/-- The shear-twisted trace `Matrix.shearTraceFinTwoRat` is a Frobenius functional on
`Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem isFrobeniusFunctional_shearTraceFinTwoRat :
    shearTraceFinTwoRat.IsFrobeniusFunctional := by
  rw [shearTraceFinTwoRat_def]
  exact (isSymmetricFrobeniusFunctional_traceLinearMap (Fin 2)
    (k := ℚ)).isFrobeniusFunctional.comp_mulLeft_unit shearUnitFinTwoRat

/-- The shear-twisted trace `Matrix.shearTraceFinTwoRat` is not a symmetric Frobenius functional. -/
theorem not_isSymmetricFrobeniusFunctional_shearTraceFinTwoRat :
    ¬ shearTraceFinTwoRat.IsSymmetricFrobeniusFunctional := by
  rw [shearTraceFinTwoRat_def,
    (isSymmetricFrobeniusFunctional_traceLinearMap (Fin 2)
      (k := ℚ)).comp_mulLeft_unit_iff_mem_center]
  exact shearUnitFinTwoRat_notMem_center

/-- The Nakayama automorphism of `Matrix.shearTraceFinTwoRat` is inner conjugation by
`Matrix.shearUnitFinTwoRat`. -/
theorem nakayamaAut_shearTraceFinTwoRat :
    isFrobeniusFunctional_shearTraceFinTwoRat.nakayamaAut =
      MulSemiringAction.toAlgAut (ConjAct (Matrix (Fin 2) (Fin 2) ℚ)ˣ) ℚ
        (Matrix (Fin 2) (Fin 2) ℚ) (ConjAct.toConjAct shearUnitFinTwoRat) := by
  have hsym := isSymmetricFrobeniusFunctional_traceLinearMap (Fin 2) (k := ℚ)
  have h := hsym.isFrobeniusFunctional.nakayamaAut_comp_mulLeft_unit shearUnitFinTwoRat
  rw [hsym.nakayamaAut_eq_refl,
    show (AlgEquiv.refl : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) = 1 from rfl,
    one_mul] at h
  have hcongr := isFrobeniusFunctional_shearTraceFinTwoRat.nakayamaAut_congr
    (hsym.isFrobeniusFunctional.comp_mulLeft_unit shearUnitFinTwoRat) shearTraceFinTwoRat_def
  exact hcongr.trans h

/-- The Nakayama automorphism of `Matrix.shearTraceFinTwoRat` is not the identity automorphism. -/
theorem nakayamaAut_shearTraceFinTwoRat_ne_one :
    (isFrobeniusFunctional_shearTraceFinTwoRat.nakayamaAut :
      Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) ≠ 1 := by
  intro hone
  exact not_isSymmetricFrobeniusFunctional_shearTraceFinTwoRat
    ⟨isFrobeniusFunctional_shearTraceFinTwoRat,
      isFrobeniusFunctional_shearTraceFinTwoRat.nakayamaAut_eq_refl_iff.mp hone⟩

/-- The Nakayama automorphism of `Matrix.shearTraceFinTwoRat` belongs to
`TauCeti.innerAlgAut ℚ (Matrix (Fin 2) (Fin 2) ℚ)`. -/
theorem nakayamaAut_shearTraceFinTwoRat_mem_innerAlgAut :
    isFrobeniusFunctional_shearTraceFinTwoRat.nakayamaAut ∈
      TauCeti.innerAlgAut ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  have hsym := isSymmetricFrobeniusFunctional_traceLinearMap (Fin 2) (k := ℚ)
  exact isFrobeniusFunctional_shearTraceFinTwoRat
    |>.exists_isSymmetricFrobeniusFunctional_iff_mem_innerAlgAut.mp ⟨_, hsym⟩

/-- Relative to `Matrix.traceLinearMap (Fin 2) ℚ ℚ`, the unique twist unit of
`Matrix.shearTraceFinTwoRat` is `Matrix.shearUnitFinTwoRat`. -/
theorem twistUnit_traceLinearMap_shearTraceFinTwoRat :
    (isSymmetricFrobeniusFunctional_traceLinearMap (Fin 2) (k := ℚ)).isFrobeniusFunctional.twistUnit
      isFrobeniusFunctional_shearTraceFinTwoRat = shearUnitFinTwoRat := by
  refine ((isSymmetricFrobeniusFunctional_traceLinearMap (Fin 2)
    (k := ℚ)).isFrobeniusFunctional.eq_twistUnit isFrobeniusFunctional_shearTraceFinTwoRat
    fun X ↦ ?_).symm
  rw [shearTraceFinTwoRat_def]
  rfl

/-- The zero linear functional on `Matrix (Fin 2) (Fin 2) ℚ` is not a Frobenius functional. -/
theorem not_isFrobeniusFunctional_zero_finTwo_rat :
    ¬ (0 : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ).IsFrobeniusFunctional :=
  LinearMap.not_isFrobeniusFunctional_zero

/-- Combined non-vacuity and separation witness on `Matrix (Fin 2) (Fin 2) ℚ`: exhibits a symmetric
Frobenius functional, a Frobenius functional that is not symmetric (with nontrivial inner Nakayama
automorphism), and a non-Frobenius linear functional. -/
theorem exists_frobenius_not_symmetric_and_not_frobenius_finTwo_rat :
    (∃ φ : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ, φ.IsSymmetricFrobeniusFunctional) ∧
      (∃ ψ : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ,
        ∃ hψ : ψ.IsFrobeniusFunctional,
          ¬ ψ.IsSymmetricFrobeniusFunctional ∧
            hψ.nakayamaAut ≠ 1 ∧
              hψ.nakayamaAut ∈ TauCeti.innerAlgAut ℚ (Matrix (Fin 2) (Fin 2) ℚ)) ∧
      (∃ χ : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ, ¬ χ.IsFrobeniusFunctional) :=
  ⟨⟨Matrix.traceLinearMap (Fin 2) ℚ ℚ,
      isSymmetricFrobeniusFunctional_traceLinearMap (Fin 2) (k := ℚ)⟩,
    ⟨shearTraceFinTwoRat, isFrobeniusFunctional_shearTraceFinTwoRat,
      not_isSymmetricFrobeniusFunctional_shearTraceFinTwoRat,
      nakayamaAut_shearTraceFinTwoRat_ne_one,
      nakayamaAut_shearTraceFinTwoRat_mem_innerAlgAut⟩,
    ⟨0, not_isFrobeniusFunctional_zero_finTwo_rat⟩⟩

end Matrix
