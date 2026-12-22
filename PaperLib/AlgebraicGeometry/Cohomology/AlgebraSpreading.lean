module

public import PaperLib.AlgebraicGeometry.Analytification.Projective
public import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange

import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
import Mathlib.RingTheory.Localization.Free
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion

/-!
# Algebraic Spreading-Out Toolkit and Base Change of Projective Quotients

This module provides the commutative-algebra spreading-out toolkit for finitely generated
`ℤ`-subalgebras of a characteristic-zero field `k`, together with base change and standard-chart
identifications for closed subschemes `Proj (R[X₀, …, Xₙ] ⧸ I) ↪ projectiveSpace R n`.

## Main declarations

* `AlgebraicGeometry.isNoetherianRing_of_fg`, `AlgebraicGeometry.flat_field_of_subalgebra`,
  `AlgebraicGeometry.exists_smul_eq_zero_of_tmul_eq_zero`: Noetherianity, flatness into `k`, and
  annihilation of tensors vanishing over `k` for finitely generated `ℤ`-subalgebras of `k`.
* `AlgebraicGeometry.exists_adjoinInv`, `AlgebraicGeometry.exists_adjoin_finset`,
  `AlgebraicGeometry.exists_sup_subalgebra`: adjoining inverses and finite subsets inside `k`
  with explicit `Algebra` and `IsScalarTower` witnesses.
* `AlgebraicGeometry.exists_smooth_subalgebra`,
  `AlgebraicGeometry.exists_free_tensor_of_moduleFinite`,
  `AlgebraicGeometry.exists_algEquiv_baseChange_of_field`: generic smoothness over `ℤ`, generic
  freeness of finite modules, and spreading-out of `k`-algebra isomorphisms.
* `AlgebraicGeometry.homogeneousIdealBaseChange`, `AlgebraicGeometry.projectiveSpaceBaseChange`,
  `AlgebraicGeometry.projQuotientBaseChange`, `AlgebraicGeometry.isPullback_projQuotientBaseChange`:
  base change of homogeneous ideals and projective quotient schemes.
* `AlgebraicGeometry.projQuotClosedImm`,
  `AlgebraicGeometry.projectiveSpaceChartCommRingIso`,
  `AlgebraicGeometry.projQuotClosedImm_ker_comap_chartIso`,
  `AlgebraicGeometry.basicOpen_chartIso_dehomogenize_X`: canonical closed immersion, explicit
  standard-chart ring identifications, and kernel computation for `projQuotClosedImm I`.
-/

public section

open CategoryTheory Limits Opposite HomogeneousLocalization
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

section SubalgebraToolkit

variable {k : Type u} [Field k]

/-- A finitely generated `ℤ`-subalgebra of `k` is Noetherian. -/
theorem isNoetherianRing_of_fg {A : Subalgebra ℤ k} (hA : A.FG) : IsNoetherianRing A := by
  have _ : Algebra.FiniteType ℤ A := (Subalgebra.fg_iff_finiteType A).mp hA
  exact Algebra.FiniteType.isNoetherianRing ℤ A

/-- A finitely generated `ℤ`-subalgebra of `k` is of finite presentation over `ℤ`. -/
theorem finitePresentation_of_fg {A : Subalgebra ℤ k} (hA : A.FG) :
    Algebra.FinitePresentation ℤ A := by
  have _ : Algebra.FiniteType ℤ A := (Subalgebra.fg_iff_finiteType A).mp hA
  exact Algebra.FinitePresentation.of_finiteType.mp inferInstance

private noncomputable def fractionRingToField (A : Subalgebra ℤ k) : FractionRing A →+* k :=
  IsLocalization.lift (M := nonZeroDivisors A) (g := algebraMap A k) fun y ↦
    isUnit_iff_ne_zero.mpr fun h ↦ nonZeroDivisors.ne_zero y.property (Subtype.ext h)

/-- The inclusion of any `ℤ`-subalgebra `A ⊆ k` into the field `k` is flat. -/
theorem flat_field_of_subalgebra (A : Subalgebra ℤ k) : Module.Flat A k := by
  let K := FractionRing A
  let _ : Algebra K k := (fractionRingToField A).toAlgebra
  have _ : IsScalarTower A K k := IsScalarTower.of_algebraMap_eq fun a ↦
    (IsLocalization.lift_eq (M := nonZeroDivisors A) (g := algebraMap A k) _ a).symm
  have _ : Module.Free K k := Module.Free.of_divisionRing K k
  have _ : Module.Flat K k := Module.Flat.of_free
  exact Module.Flat.trans A K k

/-- If `1 ⊗ₜ m = 0` in `k ⊗[A] M` for a `ℤ`-subalgebra `A ⊆ k`, then some nonzero element of `A`
annihilates `m`. -/
theorem exists_smul_eq_zero_of_tmul_eq_zero (A : Subalgebra ℤ k) {M : Type u} [AddCommGroup M]
    [Module A M] {m : M} (hm : (1 : k) ⊗ₜ[A] m = 0) :
    ∃ s : A, s ≠ 0 ∧ s • m = 0 := by
  let K := FractionRing A
  have hK0 : (1 : K) ⊗ₜ[A] m = 0 := by
    let _ : Algebra K k := (fractionRingToField A).toAlgebra
    have _ : IsScalarTower A K k := IsScalarTower.of_algebraMap_eq fun a ↦
      (IsLocalization.lift_eq (M := nonZeroDivisors A) (g := algebraMap A k) _ a).symm
    let e := TensorProduct.AlgebraTensorModule.cancelBaseChange A K k k M
    have he : e (1 ⊗ₜ[K] ((1 : K) ⊗ₜ[A] m)) = 0 := by
      rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def, mul_one,
        map_one]
      exact hm
    have ht0 : (1 : k) ⊗ₜ[K] ((1 : K) ⊗ₜ[A] m) = 0 :=
      e.injective (he.trans (LinearEquiv.map_zero e).symm)
    obtain ⟨φ, hφ⟩ := (Algebra.linearMap K k).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (algebraMap K k).injective)
    have hφ1 : φ 1 = 1 := by
      have h := LinearMap.congr_fun hφ 1
      change φ (algebraMap K k 1) = 1 at h
      rwa [map_one] at h
    have h0 : (TensorProduct.lid K (K ⊗[A] M))
        ((φ.rTensor (K ⊗[A] M)) ((1 : k) ⊗ₜ[K] ((1 : K) ⊗ₜ[A] m))) = 0 := by
      rw [ht0, LinearMap.map_zero, LinearEquiv.map_zero]
    rw [LinearMap.rTensor_tmul, hφ1, TensorProduct.lid_tmul, one_smul] at h0
    exact h0
  have hloc : LocalizedModule.mk m (1 : nonZeroDivisors A) = 0 := by
    let eL := LocalizedModule.equivTensorProduct (nonZeroDivisors A) M
    let eK := IsLocalization.algEquiv (nonZeroDivisors A) (Localization (nonZeroDivisors A)) K
    let eT : Localization (nonZeroDivisors A) ⊗[A] M ≃ₗ[A] K ⊗[A] M :=
      TensorProduct.congr (eK.toLinearEquiv.restrictScalars A) (LinearEquiv.refl A M)
    apply eL.injective
    apply eT.injective
    rw [LinearEquiv.map_zero, LinearEquiv.map_zero]
    have h1 : eL (LocalizedModule.mk m (1 : nonZeroDivisors A)) =
        (1 : Localization (nonZeroDivisors A)) ⊗ₜ[A] m := by
      rw [LocalizedModule.equivTensorProduct_apply_mk]
      congr 1
      exact (Localization.mk_one_eq_algebraMap 1).trans (map_one _)
    rw [h1]
    change eK 1 ⊗ₜ[A] m = 0
    rw [map_one]
    exact hK0
  rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hloc
  obtain ⟨u, hu⟩ := hloc
  refine ⟨u.val, nonZeroDivisors.ne_zero u.property, ?_⟩
  change u.val • (1 : nonZeroDivisors A).val • m = u.val • (1 : nonZeroDivisors A).val • 0 at hu
  rw [Submonoid.coe_one, one_smul, one_smul, smul_zero] at hu
  exact hu

/-- Adjoining the inverse of `f : A` inside `k` yields a finitely generated `ℤ`-subalgebra of `k`
which is the localization of `A` away from `f`. -/
theorem exists_adjoinInv (A : Subalgebra ℤ k) (hA : A.FG) {f : A} (hf : f ≠ 0) :
    ∃ (B : Subalgebra ℤ k) (_ : Algebra A B) (_ : IsScalarTower ℤ A B)
      (_ : IsScalarTower A B k), B.FG ∧ IsLocalization.Away f B := by
  let B : Subalgebra ℤ k := A ⊔ Algebra.adjoin ℤ {(f : k)⁻¹}
  have hAB : A ≤ B := le_sup_left
  let _ : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  have htowerZ : IsScalarTower ℤ A B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have htowerk : IsScalarTower A B k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hB_fg : B.FG := hA.sup ⟨{(f : k)⁻¹}, by simp⟩
  have hfinv_mem : (f : k)⁻¹ ∈ B :=
    le_iff_mem_imp_mem.mp le_sup_right (Algebra.subset_adjoin (Set.mem_singleton _))
  have hf_ne : (f : k) ≠ 0 := fun h ↦ hf (Subtype.ext h)
  have hloc : IsLocalization.Away f B := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, n, rfl⟩
      have hu : IsUnit (algebraMap A B f) :=
        isUnit_iff_exists_inv.mpr ⟨⟨(f : k)⁻¹, hfinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hf_ne)⟩
      simpa only [map_pow] using hu.pow n
    · intro b
      let S : Subalgebra ℤ k :=
        { carrier := {x : k | ∃ n : ℕ, (f : k) ^ n * x ∈ A}
          mul_mem' := fun {x y} ⟨n, hn⟩ ⟨m, hm⟩ ↦ ⟨n + m, by
            rw [show (f : k) ^ (n + m) * (x * y) = ((f : k) ^ n * x) * ((f : k) ^ m * y) by
              rw [pow_add]; ring]; exact A.mul_mem hn hm⟩
          one_mem' := ⟨0, by simp⟩
          add_mem' := fun {x y} ⟨n, hn⟩ ⟨m, hm⟩ ↦ ⟨n + m, by
            rw [show (f : k) ^ (n + m) * (x + y) =
              (f : k) ^ m * ((f : k) ^ n * x) + (f : k) ^ n * ((f : k) ^ m * y) by
              rw [pow_add]; ring]
            exact A.add_mem (A.mul_mem (A.pow_mem f.property m) hn)
              (A.mul_mem (A.pow_mem f.property n) hm)⟩
          zero_mem' := ⟨0, by simp⟩
          algebraMap_mem' := fun _ ↦ ⟨0, by simp⟩ }
      have hBS : B ≤ S := sup_le (fun x hx ↦ ⟨0, by simpa using hx⟩)
        (Algebra.adjoin_le fun x hx ↦ by
          rw [Set.mem_singleton_iff.mp hx]; exact ⟨1, by simp [mul_inv_cancel₀ hf_ne]⟩)
      obtain ⟨n, hn⟩ := hBS b.property
      refine ⟨⟨⟨(f : k) ^ n * (b : k), hn⟩, ⟨f ^ n, n, rfl⟩⟩, Subtype.ext ?_⟩
      change (b : k) * (f : k) ^ n = (f : k) ^ n * (b : k); ring
    · intro x y hxy
      exact ⟨1, by
        rw [Submonoid.coe_one, one_mul, one_mul]
        exact Subtype.ext (congrArg (fun z : B ↦ (z : k)) hxy)⟩
  exact ⟨B, inferInstance, htowerZ, htowerk, hB_fg, hloc⟩

/-- Adjoining a finite set of elements of `k` to a finitely generated `ℤ`-subalgebra `A ⊆ k`. -/
theorem exists_adjoin_finset (A : Subalgebra ℤ k) (hA : A.FG) (s : Finset k) :
    ∃ (B : Subalgebra ℤ k) (_ : Algebra A B) (_ : IsScalarTower ℤ A B)
      (_ : IsScalarTower A B k), B.FG ∧ ∀ x ∈ s, x ∈ B := by
  let B : Subalgebra ℤ k := A ⊔ Algebra.adjoin ℤ (s : Set k)
  let _ : Algebra A B := (Subalgebra.inclusion (le_sup_left : A ≤ B)).toRingHom.toAlgebra
  refine ⟨B, inferInstance, IsScalarTower.of_algebraMap_eq fun _ ↦ rfl,
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl, hA.sup ⟨s, rfl⟩,
    fun x hx ↦ le_iff_mem_imp_mem.mp le_sup_right (Algebra.subset_adjoin hx)⟩

/-- Given two finitely generated `ℤ`-subalgebras `A₁, A₂ ⊆ k`, their join `A₁ ⊔ A₂` is finitely
generated and receives algebra inclusions from both compatible with `k`. -/
theorem exists_sup_subalgebra (A₁ A₂ : Subalgebra ℤ k) (hA₁ : A₁.FG) (hA₂ : A₂.FG) :
    ∃ (B : Subalgebra ℤ k) (_ : Algebra A₁ B) (_ : Algebra A₂ B)
      (_ : IsScalarTower ℤ A₁ B) (_ : IsScalarTower ℤ A₂ B)
      (_ : IsScalarTower A₁ B k) (_ : IsScalarTower A₂ B k), B.FG := by
  let B : Subalgebra ℤ k := A₁ ⊔ A₂
  let _ : Algebra A₁ B := (Subalgebra.inclusion (le_sup_left : A₁ ≤ B)).toRingHom.toAlgebra
  let _ : Algebra A₂ B := (Subalgebra.inclusion (le_sup_right : A₂ ≤ B)).toRingHom.toAlgebra
  exact ⟨B, inferInstance, inferInstance,
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl, IsScalarTower.of_algebraMap_eq fun _ ↦ rfl,
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl, IsScalarTower.of_algebraMap_eq fun _ ↦ rfl,
    hA₁.sup hA₂⟩

/-- Every finitely generated `ℤ`-subalgebra `A ⊆ k` becomes smooth over `ℤ` after inverting a
single nonzero element of `A`. -/
theorem exists_smooth_subalgebra [CharZero k] (A : Subalgebra ℤ k) (hA : A.FG) :
    ∃ (B : Subalgebra ℤ k) (_ : Algebra A B) (_ : IsScalarTower ℤ A B)
      (_ : IsScalarTower A B k),
      B.FG ∧ Algebra.Smooth ℤ B ∧ ∃ f : A, f ≠ 0 ∧ IsLocalization.Away f B := by
  have _ : IsNoetherianRing A := isNoetherianRing_of_fg hA
  have _ : Algebra.FiniteType ℤ A := (Subalgebra.fg_iff_finiteType A).mp hA
  have _ : Algebra.FinitePresentation ℤ A := finitePresentation_of_fg hA
  have _ : CharZero (FractionRing A) := charZero_of_injective_algebraMap <| by
    rw [IsScalarTower.algebraMap_eq ℤ A (FractionRing A)]
    exact (IsFractionRing.injective A (FractionRing A)).comp (algebraMap ℤ A).injective_int
  have hsmooth_K : Algebra.FormallySmooth ℤ (FractionRing A) := by
    have _ := IsScalarTower.of_algebraMap_eq (R := ℤ) (S := ℚ) (A := FractionRing A) fun n ↦ by
      rw [eq_intCast, eq_intCast, map_intCast]
    have _ : Algebra.EssFiniteType A (FractionRing A) :=
      Algebra.EssFiniteType.of_isLocalization (FractionRing A) (nonZeroDivisors A)
    have _ : Algebra.EssFiniteType ℤ (FractionRing A) := Algebra.EssFiniteType.comp ℤ A _
    have _ : Algebra.EssFiniteType ℚ (FractionRing A) := Algebra.EssFiniteType.of_comp ℤ ℚ _
    have _ : Algebra.FormallySmooth ℤ ℚ :=
      Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors ℤ)
    have _ : Algebra.FormallySmooth ℚ (FractionRing A) := Algebra.FormallySmooth.of_perfectField
    exact Algebra.FormallySmooth.comp ℤ ℚ (FractionRing A)
  have hprime_eq : (⊥ : Ideal A).primeCompl = nonZeroDivisors A := by
    ext x; simp [Ideal.primeCompl, mem_nonZeroDivisors_iff_ne_zero]
  have _ : IsLocalization (⊥ : Ideal A).primeCompl (FractionRing A) := by
    rw [hprime_eq]; infer_instance
  have hsmooth_at : Algebra.IsSmoothAt ℤ (⊥ : Ideal A) :=
    Algebra.FormallySmooth.of_equiv <| (IsLocalization.algEquiv (⊥ : Ideal A).primeCompl
      (FractionRing A) (Localization.AtPrime (⊥ : Ideal A))).restrictScalars ℤ
  obtain ⟨f, hf_notMem, hsmooth_loc⟩ := Algebra.IsSmoothAt.exists_notMem_smooth ℤ (⊥ : Ideal A)
  have hf : f ≠ 0 := by simpa using hf_notMem
  obtain ⟨B, _, _, _, hB_fg, hB_loc⟩ := exists_adjoinInv A hA hf
  let eB := (IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f) B).restrictScalars ℤ
  exact ⟨B, inferInstance, inferInstance, inferInstance, hB_fg, Algebra.Smooth.of_equiv eB,
    f, hf, hB_loc⟩

private theorem moduleFree_of_ringEquiv_semilinear {R S M N : Type u} [CommRing R] [CommRing S]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N] (e : R ≃+* S) (f : M ≃+ N)
    (hsmul : ∀ (r : R) (m : M), f (r • m) = e r • f m) [Module.Free R M] : Module.Free S N := by
  let b := Module.Free.chooseBasis R M
  let eF := Finsupp.mapRange.addEquiv e.toAddEquiv (ι := Module.Free.ChooseBasisIndex R M)
  let eRepr : N ≃ₗ[S] Module.Free.ChooseBasisIndex R M →₀ S :=
    { toFun := fun z ↦ eF (b.repr (f.symm z))
      map_add' := fun _ _ ↦ by rw [AddEquiv.map_add, map_add, map_add]
      map_smul' := fun s z ↦ by
        obtain ⟨r, rfl⟩ := e.surjective s
        have hsymm : f.symm (e r • z) = r • f.symm z :=
          f.injective (by rw [f.apply_symm_apply, hsmul, f.apply_symm_apply])
        ext i; rw [hsymm, map_smul, RingHom.id_apply]
        change e (r • b.repr (f.symm z) i) = e r * e (b.repr (f.symm z) i)
        rw [smul_eq_mul, map_mul]
      invFun := fun v ↦ f (b.repr.symm (eF.symm v))
      left_inv := fun _ ↦ by
        dsimp only
        rw [AddEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, AddEquiv.apply_symm_apply]
      right_inv := fun _ ↦ by
        dsimp only
        rw [AddEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] }
  exact Module.Free.of_basis (Module.Basis.ofRepr eRepr)

private theorem moduleFree_tensor_of_algEquiv {A R S M : Type u} [CommRing A] [CommRing R]
    [CommRing S] [Algebra A R] [Algebra A S] [AddCommGroup M] [Module A M] (e : R ≃ₐ[A] S)
    [Module.Free R (R ⊗[A] M)] : Module.Free S (S ⊗[A] M) := by
  let eTens : R ⊗[A] M ≃ₗ[A] S ⊗[A] M :=
    TensorProduct.congr (e.toLinearEquiv.restrictScalars A) (LinearEquiv.refl A M)
  exact moduleFree_of_ringEquiv_semilinear e.toRingEquiv eTens.toAddEquiv fun c x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul r m =>
      change eTens ((c * r) ⊗ₜ[A] m) = e c • eTens (r ⊗ₜ[A] m)
      rw [TensorProduct.congr_tmul, TensorProduct.congr_tmul, TensorProduct.smul_tmul', smul_eq_mul]
      congr 1; exact map_mul e c r
    | add x y hx hy => rw [smul_add, AddEquiv.map_add, AddEquiv.map_add, smul_add, hx, hy]

/-- Generic freeness: for any finitely generated module `M` over a finitely generated
`ℤ`-subalgebra `A ⊆ k`, inverting a single nonzero element of `A` makes `B ⊗[A] M` free over `B`. -/
theorem exists_free_tensor_of_moduleFinite (A : Subalgebra ℤ k) (hA : A.FG) (M : Type u)
    [AddCommGroup M] [Module A M] [Module.Finite A M] :
    ∃ (B : Subalgebra ℤ k) (_ : Algebra A B) (_ : IsScalarTower ℤ A B)
      (_ : IsScalarTower A B k),
      B.FG ∧ (∃ f : A, f ≠ 0 ∧ IsLocalization.Away f B) ∧ Module.Free B (B ⊗[A] M) := by
  have _ : IsNoetherianRing A := isNoetherianRing_of_fg hA
  have _ : Module.FinitePresentation A M := Module.finitePresentation_of_finite A M
  let S := nonZeroDivisors A
  let K := FractionRing A
  have _ : Module.Free K (K ⊗[A] M) := Module.Free.of_divisionRing K (K ⊗[A] M)
  let eK := IsLocalization.algEquiv S (Localization S) K
  let eM : LocalizedModule S M ≃ₗ[A] K ⊗[A] M :=
    (LocalizedModule.equivTensorProduct S M).restrictScalars A ≪≫ₗ
      TensorProduct.congr (eK.toLinearEquiv.restrictScalars A) (LinearEquiv.refl A M)
  let locMap : M →ₗ[A] K ⊗[A] M := eM.toLinearMap.comp (LocalizedModule.mkLinearMap S M)
  have _ : IsLocalizedModule S locMap :=
    IsLocalizedModule.of_linearEquiv S (LocalizedModule.mkLinearMap S M) eM
  obtain ⟨f, hfS, hfree_loc, _⟩ :=
    Module.FinitePresentation.exists_free_localizedModule_powers S locMap K
  have hf : f ≠ 0 := nonZeroDivisors.ne_zero hfS
  obtain ⟨B, _, _, _, hB_fg, hB_loc⟩ := exists_adjoinInv A hA hf
  let eB := IsLocalization.algEquiv (Submonoid.powers f) (Localization (.powers f)) B
  let eLoc : LocalizedModule.Away f M ≃ₗ[Localization (.powers f)]
      Localization (.powers f) ⊗[A] M :=
    LocalizedModule.equivTensorProduct (Submonoid.powers f) M
  have _ : Module.Free (Localization (.powers f)) (Localization (.powers f) ⊗[A] M) :=
    Module.Free.of_equiv eLoc
  exact ⟨B, inferInstance, inferInstance, inferInstance, hB_fg, ⟨f, hf, hB_loc⟩,
    moduleFree_tensor_of_algEquiv eB⟩

/-- The `A`-algebra map into `B` preserves the coercion to `k` under `IsScalarTower A B k`. -/
theorem subalgebra_coe_algebraMap {A B : Subalgebra ℤ k} [Algebra A B]
    [IsScalarTower A B k] (a : A) : ((algebraMap A B a : B) : k) = (a : k) :=
  (IsScalarTower.algebraMap_apply A B k a).symm

private theorem tensorMap_comp_baseChange {A A₁ B C : Type u} [CommRing A] [CommRing A₁]
    [CommRing B] [CommRing C] [Algebra A A₁] [Algebra A B] [Algebra A₁ B] [Algebra A C]
    [IsScalarTower A A₁ B] [Algebra A k] [Algebra A₁ k] [Algebra B k]
    [IsScalarTower A A₁ k] [IsScalarTower A B k] [IsScalarTower A₁ B k] (w : A₁ ⊗[A] C) :
    Algebra.TensorProduct.map (Algebra.ofId B k) (AlgHom.id A C)
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ B) (AlgHom.id A C) w) =
    Algebra.TensorProduct.map (Algebra.ofId A₁ k) (AlgHom.id A C) w := by
  induction w using TensorProduct.inductionOn with
  | tmul a c =>
    simp only [Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom',
      Algebra.ofId_apply, AlgHom.id_apply, ← IsScalarTower.algebraMap_apply A₁ B k]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

private theorem exists_sup_subalgebra_over (A A₁ A₂ : Subalgebra ℤ k) [Algebra A A₁] [Algebra A A₂]
    [IsScalarTower A A₁ k] [IsScalarTower A A₂ k] (hA₁ : A₁.FG) (hA₂ : A₂.FG) :
    ∃ (B : Subalgebra ℤ k) (_ : Algebra A B) (_ : Algebra A₁ B) (_ : Algebra A₂ B)
      (_ : IsScalarTower A A₁ B) (_ : IsScalarTower A A₂ B)
      (_ : IsScalarTower ℤ A B) (_ : IsScalarTower A B k)
      (_ : IsScalarTower A₁ B k) (_ : IsScalarTower A₂ B k), B.FG := by
  obtain ⟨B, _, _, _, _, _, _, hB_fg⟩ := exists_sup_subalgebra A₁ A₂ hA₁ hA₂
  have hAB_le : A ≤ B := fun a ha ↦ by
    have h1 : ((algebraMap A₁ B (algebraMap A A₁ ⟨a, ha⟩) : B) : k) = a := by
      rw [subalgebra_coe_algebraMap, subalgebra_coe_algebraMap]
    exact h1 ▸ (algebraMap A₁ B (algebraMap A A₁ ⟨a, ha⟩)).property
  let _ : Algebra A B := (Subalgebra.inclusion hAB_le).toRingHom.toAlgebra
  refine ⟨B, inferInstance, inferInstance, inferInstance,
    IsScalarTower.of_algebraMap_eq fun a ↦ Subtype.ext <| by
      change (a : k) = ((algebraMap A₁ B (algebraMap A A₁ a) : B) : k)
      rw [subalgebra_coe_algebraMap, subalgebra_coe_algebraMap],
    IsScalarTower.of_algebraMap_eq fun a ↦ Subtype.ext <| by
      change (a : k) = ((algebraMap A₂ B (algebraMap A A₂ a) : B) : k)
      rw [subalgebra_coe_algebraMap, subalgebra_coe_algebraMap],
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl, IsScalarTower.of_algebraMap_eq fun _ ↦ rfl,
    inferInstance, inferInstance, hB_fg⟩

private theorem exists_subalgebra_lift_tmul (A : Subalgebra ℤ k) (hA : A.FG)
    {C : Type u} [CommRing C] [Algebra A C] (z : k ⊗[A] C) :
    ∃ (A₁ : Subalgebra ℤ k) (_ : Algebra A A₁) (_ : IsScalarTower ℤ A A₁)
      (_ : IsScalarTower A A₁ k) (w : A₁ ⊗[A] C),
      A₁.FG ∧ Algebra.TensorProduct.map (Algebra.ofId A₁ k) (AlgHom.id A C) w = z := by
  induction z using TensorProduct.inductionOn with
  | tmul c y =>
    obtain ⟨A₁, _, _, _, hfg, hc⟩ := exists_adjoin_finset A hA {c}
    exact ⟨A₁, inferInstance, inferInstance, inferInstance,
      ⟨c, hc c (Finset.mem_singleton_self c)⟩ ⊗ₜ[A] y, hfg, by simp⟩
  | add x y hx hy =>
    obtain ⟨A₁, _, _, _, w₁, hfg₁, hw₁⟩ := hx
    obtain ⟨A₂, _, _, _, w₂, hfg₂, hw₂⟩ := hy
    obtain ⟨B, _, _, _, _, _, _, _, _, _, hB_fg⟩ := exists_sup_subalgebra_over A A₁ A₂ hfg₁ hfg₂
    refine ⟨B, inferInstance, inferInstance, inferInstance,
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ B) (AlgHom.id A C) w₁ +
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₂ B) (AlgHom.id A C) w₂, hB_fg, ?_⟩
    rw [map_add, ← hw₁, ← hw₂]
    exact congrArg₂ (· + ·) (tensorMap_comp_baseChange w₁) (tensorMap_comp_baseChange w₂)

/-- Lifts a finite family in `k ⊗[A] C` to `A₁ ⊗[A] C` over a finitely generated `A₁ ⊆ k`. -/
theorem exists_subalgebra_lift_fin_tmul (A : Subalgebra ℤ k) (hA : A.FG)
    {C : Type u} [CommRing C] [Algebra A C] :
    ∀ (n : ℕ) (z : Fin n → k ⊗[A] C),
      ∃ (A₁ : Subalgebra ℤ k) (_ : Algebra A A₁) (_ : IsScalarTower ℤ A A₁)
        (_ : IsScalarTower A A₁ k) (w : Fin n → A₁ ⊗[A] C),
        A₁.FG ∧ ∀ i, Algebra.TensorProduct.map (Algebra.ofId A₁ k) (AlgHom.id A C) (w i) = z i
  | 0, _ => ⟨A, inferInstance, inferInstance, inferInstance, Fin.elim0, hA, fun i ↦ i.elim0⟩
  | n + 1, z => by
    obtain ⟨A₁, _, _, _, w₀, hfg₁, hw₀⟩ :=
      exists_subalgebra_lift_fin_tmul A hA n (fun i ↦ z i.castSucc)
    obtain ⟨A₂, _, _, _, wl, hfg₂, hwl⟩ := exists_subalgebra_lift_tmul A hA (z (Fin.last n))
    obtain ⟨B, _, _, _, _, _, _, _, _, _, hB_fg⟩ := exists_sup_subalgebra_over A A₁ A₂ hfg₁ hfg₂
    let w : Fin (n + 1) → B ⊗[A] C := Fin.snoc
      (fun i ↦ Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ B) (AlgHom.id A C) (w₀ i))
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₂ B) (AlgHom.id A C) wl)
    refine ⟨B, inferInstance, inferInstance, inferInstance, w, hB_fg,
      fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
    · dsimp only [w]; rw [Fin.snoc_last, ← hwl]; exact tensorMap_comp_baseChange wl
    · dsimp only [w]; rw [Fin.snoc_castSucc, ← hw₀ j]; exact tensorMap_comp_baseChange (w₀ j)

/-- Any element of `A₁ ⊗[A] C` vanishing in `k ⊗[A] C` is annihilated by a nonzero `u : A₁`. -/
theorem exists_smul_eq_zero_of_baseChange_eq_zero {A A₁ : Subalgebra ℤ k} [Algebra A A₁]
    [IsScalarTower A A₁ k] {C : Type u} [CommRing C] [Algebra A C] {w : A₁ ⊗[A] C}
    (hw : Algebra.TensorProduct.map (Algebra.ofId A₁ k) (AlgHom.id A C) w = 0) :
    ∃ u : A₁, u ≠ 0 ∧ u • w = 0 := by
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange A A₁ k k C
  have heq : ∀ z : A₁ ⊗[A] C, e ((1 : k) ⊗ₜ[A₁] z) =
      Algebra.TensorProduct.map (Algebra.ofId A₁ k) (AlgHom.id A C) z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a c =>
      rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def, mul_one,
        Algebra.TensorProduct.map_tmul, Algebra.ofId_apply, AlgHom.id_apply]
    | add x y hx hy => rw [TensorProduct.tmul_add, LinearEquiv.map_add, map_add, hx, hy]
  exact exists_smul_eq_zero_of_tmul_eq_zero A₁ <|
    e.injective (by rw [LinearEquiv.map_zero, heq w, hw])

/-- Base-change map `A₁ ⊗[A] C → A₂ ⊗[A] C` is semilinear along `algebraMap A₁ A₂`. -/
theorem tensorMap_smul_eq {A A₁ A₂ C : Type u} [CommRing A] [CommRing A₁] [CommRing A₂]
    [CommRing C] [Algebra A A₁] [Algebra A A₂] [Algebra A₁ A₂] [IsScalarTower A A₁ A₂]
    [Algebra A C] (u : A₁) (z : A₁ ⊗[A] C) :
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ A₂) (AlgHom.id A C) (u • z) =
      algebraMap A₁ A₂ u •
        Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ A₂) (AlgHom.id A C) z := by
  induction z using TensorProduct.inductionOn with
  | tmul a c =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, TensorProduct.smul_tmul', smul_eq_mul,
      IsScalarTower.coe_toAlgHom', AlgHom.id_apply, map_mul]
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

/-- Adjoins `f⁻¹` to `A₁ ⊆ k`, preserving the tower over `A` and finite generation over `ℤ`. -/
theorem exists_adjoinInv_over (A A₁ : Subalgebra ℤ k) [Algebra A A₁]
    [IsScalarTower A A₁ k] (hA₁ : A₁.FG) {f : A₁} (hf : f ≠ 0) :
    ∃ (A₂ : Subalgebra ℤ k) (_ : Algebra A A₂) (_ : Algebra A₁ A₂) (_ : IsScalarTower A A₁ A₂)
      (_ : IsScalarTower ℤ A A₂) (_ : IsScalarTower A A₂ k) (_ : IsScalarTower A₁ A₂ k),
      A₂.FG ∧ IsUnit (algebraMap A₁ A₂ f) := by
  obtain ⟨A₂, _, _, _, hfg₂, _⟩ := exists_adjoinInv A₁ hA₁ hf
  let _ : Algebra A A₂ := ((algebraMap A₁ A₂).comp (algebraMap A A₁)).toAlgebra
  have hAA₁₂ : IsScalarTower A A₁ A₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hZA₂ : IsScalarTower ℤ A A₂ := IsScalarTower.of_algebraMap_eq fun n ↦ Subtype.ext <| by
    change ((algebraMap ℤ A₂ n : A₂) : k) =
      ((algebraMap A₁ A₂ (algebraMap A A₁ (algebraMap ℤ A n)) : A₂) : k)
    rw [subalgebra_coe_algebraMap, subalgebra_coe_algebraMap]; simp
  have hA₂k : IsScalarTower A A₂ k := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change (a : k) = ((algebraMap A₁ A₂ (algebraMap A A₁ a) : A₂) : k)
    rw [subalgebra_coe_algebraMap, subalgebra_coe_algebraMap]
  exact ⟨A₂, inferInstance, inferInstance, hAA₁₂, hZA₂, hA₂k, inferInstance, hfg₂,
    IsLocalization.Away.algebraMap_isUnit (S := A₂) f⟩

private theorem aeval_baseChange_eq_map {A A₁ B C : Type u} [CommRing A] [CommRing A₁]
    [CommRing B] [CommRing C] [Algebra A A₁] [Algebra A B] [Algebra A C] [Algebra A k]
    [Algebra A₁ k] [IsScalarTower A A₁ k] {n : ℕ} (gen : Fin n → B) (w : Fin n → A₁ ⊗[A] C)
    (φ : k ⊗[A] B →ₐ[k] k ⊗[A] C)
    (hw : ∀ i, Algebra.TensorProduct.map (Algebra.ofId A₁ k) (AlgHom.id A C) (w i) =
      φ (1 ⊗ₜ[A] gen i)) (p : MvPolynomial (Fin n) A) :
    Algebra.TensorProduct.map (Algebra.ofId A₁ k) (AlgHom.id A C) (MvPolynomial.aeval w p) =
      φ (1 ⊗ₜ[A] MvPolynomial.aeval gen p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h1 : (1 : k) ⊗ₜ[A] algebraMap A B a = algebraMap A k a ⊗ₜ[A] (1 : B) := by
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        Algebra.smul_def, mul_one]
    have h2 : algebraMap A k a ⊗ₜ[A] (1 : B) = algebraMap k (k ⊗[A] B) (algebraMap A k a) :=
      (Algebra.TensorProduct.algebraMap_apply (algebraMap A k a)).symm
    simp only [MvPolynomial.aeval_C, Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.map_tmul, Algebra.ofId_apply, map_one]
    rw [h1, h2, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]
    congr 1
    exact (IsScalarTower.algebraMap_apply A A₁ k a).symm
  | add p q hp hq => rw [map_add, map_add, map_add, TensorProduct.tmul_add, map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    rw [show (1 : k) ⊗ₜ[A] (MvPolynomial.aeval gen p * gen i) =
        (1 ⊗ₜ[A] MvPolynomial.aeval gen p) * (1 ⊗ₜ[A] gen i) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul], map_mul, ← hp, ← hw i]

private noncomputable def liftTensorAlgHomOfKerLe {A A₂ B C : Type u} [CommRing A] [CommRing A₂]
    [CommRing B] [CommRing C] [Algebra A A₂] [Algebra A B] [Algebra A C] {n : ℕ}
    (π : MvPolynomial (Fin n) A →ₐ[A] B) (hsurj : Function.Surjective π)
    (F₂ : MvPolynomial (Fin n) A →ₐ[A] A₂ ⊗[A] C)
    (hker_le : RingHom.ker π.toRingHom ≤ RingHom.ker F₂.toRingHom) :
    A₂ ⊗[A] B →ₐ[A₂] A₂ ⊗[A] C :=
  Algebra.TensorProduct.lift (Algebra.ofId A₂ (A₂ ⊗[A] C))
    (AlgHom.liftOfSurjective π hsurj F₂ hker_le) fun _ _ ↦ Commute.all _ _

private theorem liftTensorAlgHomOfKerLe_tmul_map {A A₂ B C : Type u} [CommRing A] [CommRing A₂]
    [CommRing B] [CommRing C] [Algebra A A₂] [Algebra A B] [Algebra A C] {n : ℕ}
    (π : MvPolynomial (Fin n) A →ₐ[A] B) (hsurj : Function.Surjective π)
    (F₂ : MvPolynomial (Fin n) A →ₐ[A] A₂ ⊗[A] C)
    (hker_le : RingHom.ker π.toRingHom ≤ RingHom.ker F₂.toRingHom) (p : MvPolynomial (Fin n) A) :
    liftTensorAlgHomOfKerLe π hsurj F₂ hker_le (1 ⊗ₜ[A] π p) = F₂ p := by
  dsimp only [liftTensorAlgHomOfKerLe]
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.liftOfSurjective_apply]

private theorem exists_algHom_lift_of_mvPolynomial {A A₁ : Subalgebra ℤ k} [Algebra A A₁]
    [IsScalarTower A A₁ k] (hA₁ : A₁.FG) {B C : Type u} [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] {n : ℕ} (π : MvPolynomial (Fin n) A →ₐ[A] B)
    (hsurj : Function.Surjective π) (G : Finset (MvPolynomial (Fin n) A))
    (hG : Ideal.span (G : Set (MvPolynomial (Fin n) A)) = RingHom.ker π.toRingHom)
    (F₁ : MvPolynomial (Fin n) A →ₐ[A] A₁ ⊗[A] C) (φ : k ⊗[A] B →ₐ[k] k ⊗[A] C)
    (hF₁_k : ∀ p, Algebra.TensorProduct.map (Algebra.ofId A₁ k) (AlgHom.id A C) (F₁ p) =
      φ (1 ⊗ₜ[A] π p)) :
    ∃ (A₂ : Subalgebra ℤ k) (_ : Algebra A A₂) (_ : IsScalarTower ℤ A A₂)
      (_ : IsScalarTower A A₂ k) (ψ : A₂ ⊗[A] B →ₐ[A₂] A₂ ⊗[A] C),
      A₂.FG ∧
        ∀ b : B, Algebra.TensorProduct.map (Algebra.ofId A₂ k) (AlgHom.id A C) (ψ (1 ⊗ₜ[A] b)) =
          φ (1 ⊗ₜ[A] b) := by
  classical
  have hkill : ∀ p ∈ G, ∃ u : A₁, u ≠ 0 ∧ u • F₁ p = 0 := fun p hp ↦ by
    have hpker : π p = 0 := by
      change p ∈ RingHom.ker π.toRingHom; rw [← hG]; exact Ideal.subset_span hp
    refine exists_smul_eq_zero_of_baseChange_eq_zero ?_
    rw [hF₁_k p, hpker, TensorProduct.tmul_zero, map_zero]
  choose u hu_ne hu_kill using hkill
  obtain ⟨fprod, hfprod_eq⟩ : ∃ x : A₁, x = G.attach.prod fun p ↦ u p.val p.property := ⟨_, rfl⟩
  have hfprod_ne : fprod ≠ 0 :=
      hfprod_eq ▸ Finset.prod_ne_zero_iff.mpr fun p _ ↦ hu_ne p.val p.property
  obtain ⟨A₂, _, _, _, _, _, _, hfg₂, hunit_f⟩ := exists_adjoinInv_over A A₁ hA₁ hfprod_ne
  let inc : A₁ ⊗[A] C →ₐ[A] A₂ ⊗[A] C :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ A₂) (AlgHom.id A C)
  let F₂ : MvPolynomial (Fin n) A →ₐ[A] A₂ ⊗[A] C := inc.comp F₁
  have hker_le : RingHom.ker π.toRingHom ≤ RingHom.ker F₂.toRingHom := by
    rw [← hG, Ideal.span_le]
    intro p hp; change inc (F₁ p) = 0
    have hdiv : u p hp ∣ fprod :=
      hfprod_eq ▸ Finset.dvd_prod_of_mem (fun q : {x // x ∈ G} ↦ u q.val q.property)
        (Finset.mem_attach G ⟨p, hp⟩)
    have hunit_u : IsUnit (algebraMap A₁ A₂ (u p hp)) :=
      isUnit_of_dvd_unit (map_dvd (algebraMap A₁ A₂) hdiv) hunit_f
    have hsmul0 : algebraMap A₁ A₂ (u p hp) • inc (F₁ p) = 0 :=
      (tensorMap_smul_eq (A := A) (A₁ := A₁) (A₂ := A₂) (C := C) (u p hp) (F₁ p)).symm.trans
        (by rw [hu_kill p hp, map_zero])
    exact (hunit_u.smul_eq_zero).mp hsmul0
  refine ⟨A₂, inferInstance, inferInstance, inferInstance,
    liftTensorAlgHomOfKerLe π hsurj F₂ hker_le, hfg₂, fun b ↦ ?_⟩
  obtain ⟨p, rfl⟩ := hsurj b
  rw [liftTensorAlgHomOfKerLe_tmul_map π hsurj F₂ hker_le p]
  exact (tensorMap_comp_baseChange (A := A) (A₁ := A₁) (B := A₂) (C := C) (F₁ p)).trans (hF₁_k p)

private theorem exists_algHom_baseChange_of_field (A : Subalgebra ℤ k) (hA : A.FG)
    {B C : Type u} [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
    [Algebra.FiniteType A B]
    (φ : k ⊗[A] B →ₐ[k] k ⊗[A] C) :
    ∃ (A' : Subalgebra ℤ k) (_ : Algebra A A') (_ : IsScalarTower ℤ A A')
      (_ : IsScalarTower A A' k) (ψ : A' ⊗[A] B →ₐ[A'] A' ⊗[A] C),
      A'.FG ∧
        ∀ b : B, Algebra.TensorProduct.map (Algebra.ofId A' k) (AlgHom.id A C) (ψ (1 ⊗ₜ[A] b)) =
          φ (1 ⊗ₜ[A] b) := by
  classical
  have _ : IsNoetherianRing A := isNoetherianRing_of_fg hA
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType A B›.out
  let n := s.card
  let gen : Fin n → B := fun i ↦ (s.equivFin.symm i).val
  let π : MvPolynomial (Fin n) A →ₐ[A] B := MvPolynomial.aeval gen
  have hsurj : Function.Surjective π := by
    rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range, eq_top_iff, ← hs]
    refine Algebra.adjoin_le fun b hb ↦ Algebra.subset_adjoin ?_
    refine ⟨s.equivFin ⟨b, hb⟩, ?_⟩
    simp [gen]
  obtain ⟨A₁, _, _, _, w, hfg₁, hw⟩ :=
    exists_subalgebra_lift_fin_tmul A hA n (fun i ↦ φ (1 ⊗ₜ[A] gen i))
  have _ : IsNoetherianRing (MvPolynomial (Fin n) A) := inferInstance
  obtain ⟨G, hG⟩ := Ideal.fg_of_isNoetherianRing (RingHom.ker π.toRingHom)
  exact exists_algHom_lift_of_mvPolynomial hfg₁ π hsurj G hG (MvPolynomial.aeval w) φ
    (aeval_baseChange_eq_map gen w φ hw)

private noncomputable def tensorBaseChangeLift {A A₁ A₂ B C : Type u} [CommRing A] [CommRing A₁]
    [CommRing A₂] [CommRing B] [CommRing C] [Algebra A A₁] [Algebra A A₂] [Algebra A₁ A₂]
    [IsScalarTower A A₁ A₂] [Algebra A B] [Algebra A C] (ψ : A₁ ⊗[A] B →ₐ[A₁] A₁ ⊗[A] C) :
    A₂ ⊗[A] B →ₐ[A₂] A₂ ⊗[A] C :=
  Algebra.TensorProduct.lift (Algebra.ofId A₂ (A₂ ⊗[A] C))
    ((Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ A₂) (AlgHom.id A C)).comp
      ((ψ.restrictScalars A).comp Algebra.TensorProduct.includeRight))
    fun _ _ ↦ Commute.all _ _

private theorem tensorBaseChangeLift_comp_inc {A A₁ A₂ B C : Type u} [CommRing A] [CommRing A₁]
    [CommRing A₂] [CommRing B] [CommRing C] [Algebra A A₁] [Algebra A A₂] [Algebra A₁ A₂]
    [IsScalarTower A A₁ A₂] [Algebra A B] [Algebra A C] (ψ : A₁ ⊗[A] B →ₐ[A₁] A₁ ⊗[A] C)
    (z : A₁ ⊗[A] B) :
    tensorBaseChangeLift ψ
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ A₂) (AlgHom.id A B) z) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ A₂) (AlgHom.id A C) (ψ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    have h1 : ψ (a ⊗ₜ[A] b) = (a ⊗ₜ[A] (1 : C)) * ψ (1 ⊗ₜ[A] b) := by
      rw [show a ⊗ₜ[A] b = a • ((1 : A₁) ⊗ₜ[A] b) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul,
        Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
    have h2 : tensorBaseChangeLift ψ
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ A₂) (AlgHom.id A B) (a ⊗ₜ[A] b)) =
        (algebraMap A₁ A₂ a ⊗ₜ[A] (1 : C)) *
          Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ A₂) (AlgHom.id A C)
            (ψ (1 ⊗ₜ[A] b)) := by
      rw [Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.id_apply]
      dsimp only [tensorBaseChangeLift]
      rw [Algebra.TensorProduct.lift_tmul]
      rfl
    rw [h1, map_mul, h2]; rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem tensorBaseChangeLift_baseChange_eq {A A₁ A₃ B C : Type u} [CommRing A]
    [CommRing A₁] [CommRing A₃] [CommRing B] [CommRing C] [Algebra A A₁] [Algebra A A₃]
    [Algebra A₁ A₃] [IsScalarTower A A₁ A₃] [Algebra A B] [Algebra A C] [Algebra A k]
    [Algebra A₁ k] [Algebra A₃ k] [IsScalarTower A A₁ k] [IsScalarTower A A₃ k]
    [IsScalarTower A₁ A₃ k] (ψ : A₁ ⊗[A] B →ₐ[A₁] A₁ ⊗[A] C) (e : k ⊗[A] B →ₐ[k] k ⊗[A] C)
    (hψ : ∀ b : B,
      Algebra.TensorProduct.map (Algebra.ofId A₁ k) (AlgHom.id A C) (ψ (1 ⊗ₜ[A] b)) =
        e (1 ⊗ₜ[A] b)) (z : A₃ ⊗[A] B) :
    Algebra.TensorProduct.map (Algebra.ofId A₃ k) (AlgHom.id A C) (tensorBaseChangeLift ψ z) =
      e (Algebra.TensorProduct.map (Algebra.ofId A₃ k) (AlgHom.id A B) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    have h1 : tensorBaseChangeLift ψ (a ⊗ₜ[A] b) =
        (a ⊗ₜ[A] (1 : C)) *
          Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ A₃) (AlgHom.id A C)
            (ψ (1 ⊗ₜ[A] b)) := by
      dsimp only [tensorBaseChangeLift]
      rw [Algebra.TensorProduct.lift_tmul]
      rfl
    rw [h1, map_mul, tensorMap_comp_baseChange (ψ (1 ⊗ₜ[A] b)), hψ b]
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, Algebra.ofId_apply,
      AlgHom.id_apply, AlgHom.id_apply]
    rw [show (algebraMap A₃ k a) ⊗ₜ[A] b = (algebraMap A₃ k a) • ((1 : k) ⊗ₜ[A] b) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, Algebra.smul_def,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem tensorComp_eq_id_of_kill {A A₃ A₄ B C : Type u} [CommRing A] [CommRing A₃]
    [CommRing A₄] [CommRing B] [CommRing C] [Algebra A A₃] [Algebra A A₄] [Algebra A₃ A₄]
    [IsScalarTower A A₃ A₄] [Algebra A B] [Algebra A C]
    (ψ₃ : A₃ ⊗[A] B →ₐ[A₃] A₃ ⊗[A] C) (χ₃ : A₃ ⊗[A] C →ₐ[A₃] A₃ ⊗[A] B)
    (sB : Finset B) (hsB : Algebra.adjoin A (sB : Set B) = ⊤)
    (hkill : ∀ x ∈ sB, ∃ u : A₃, IsUnit (algebraMap A₃ A₄ u) ∧
      u • (χ₃ (ψ₃ (1 ⊗ₜ[A] x)) - 1 ⊗ₜ[A] x) = 0) :
    (tensorBaseChangeLift (A₂ := A₄) χ₃).comp (tensorBaseChangeLift (A₂ := A₄) ψ₃) =
      AlgHom.id A₄ (A₄ ⊗[A] B) := by
  let ψ₄ := tensorBaseChangeLift (A₂ := A₄) ψ₃
  let χ₄ := tensorBaseChangeLift (A₂ := A₄) χ₃
  let incB : A₃ ⊗[A] B →ₐ[A] A₄ ⊗[A] B :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₃ A₄) (AlgHom.id A B)
  apply Algebra.TensorProduct.ext'
  intro a b
  have h1 : (χ₄.comp ψ₄) (a ⊗ₜ[A] b) = a • χ₄ (ψ₄ (1 ⊗ₜ[A] b)) := by
    rw [show a ⊗ₜ[A] b = a • ((1 : A₄) ⊗ₜ[A] b) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul]
    rfl
  rw [h1, AlgHom.id_apply, show a ⊗ₜ[A] b = a • ((1 : A₄) ⊗ₜ[A] b) by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
  congr 1
  have hb_mem : b ∈ Algebra.adjoin A (sB : Set B) := hsB ▸ Algebra.mem_top
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hb_mem
  · intro x hx
    obtain ⟨u, hunit_u, hu_kill⟩ := hkill x hx
    have hsmul0 : algebraMap A₃ A₄ u • incB (χ₃ (ψ₃ (1 ⊗ₜ[A] x)) - 1 ⊗ₜ[A] x) = 0 := by
      rw [← tensorMap_smul_eq u, hu_kill, map_zero]
    have hdiff0 : incB (χ₃ (ψ₃ (1 ⊗ₜ[A] x)) - 1 ⊗ₜ[A] x) = 0 := (hunit_u.smul_eq_zero).mp hsmul0
    rw [map_sub] at hdiff0
    have heq := sub_eq_zero.mp hdiff0
    have hinc1 : incB (1 ⊗ₜ[A] x) = (1 : A₄) ⊗ₜ[A] x := by
      rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
    calc χ₄ (ψ₄ ((1 : A₄) ⊗ₜ[A] x))
        = χ₄ (ψ₄ (incB (1 ⊗ₜ[A] x))) := by rw [hinc1]
      _ = incB (χ₃ (ψ₃ (1 ⊗ₜ[A] x))) := by
          rw [tensorBaseChangeLift_comp_inc ψ₃, tensorBaseChangeLift_comp_inc χ₃]
      _ = incB (1 ⊗ₜ[A] x) := heq
      _ = (1 : A₄) ⊗ₜ[A] x := hinc1
  · intro r
    have halg : (1 : A₄) ⊗ₜ[A] algebraMap A B r =
        algebraMap A₄ (A₄ ⊗[A] B) (algebraMap A A₄ r) := by
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        Algebra.smul_def, mul_one, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
    rw [halg, AlgHom.commutes, AlgHom.commutes]
  · intro x y _ _ hx hy
    rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  · intro x y _ _ hx hy
    rw [show (1 : A₄) ⊗ₜ[A] (x * y) = ((1 : A₄) ⊗ₜ[A] x) * ((1 : A₄) ⊗ₜ[A] y) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul], map_mul, map_mul, hx, hy]

private theorem exists_algEquiv_of_tensorHoms (A A₃ : Subalgebra ℤ k) [Algebra A A₃]
    [IsScalarTower A A₃ k] (hfg₃ : A₃.FG) {B C : Type u} [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra.FiniteType A B] [Algebra.FiniteType A C]
    (e : k ⊗[A] B ≃ₐ[k] k ⊗[A] C)
    (ψ₃ : A₃ ⊗[A] B →ₐ[A₃] A₃ ⊗[A] C) (χ₃ : A₃ ⊗[A] C →ₐ[A₃] A₃ ⊗[A] B)
    (hψ₃_k : ∀ z, Algebra.TensorProduct.map (Algebra.ofId A₃ k) (AlgHom.id A C) (ψ₃ z) =
      e.toAlgHom (Algebra.TensorProduct.map (Algebra.ofId A₃ k) (AlgHom.id A B) z))
    (hχ₃_k : ∀ z, Algebra.TensorProduct.map (Algebra.ofId A₃ k) (AlgHom.id A B) (χ₃ z) =
      e.symm.toAlgHom (Algebra.TensorProduct.map (Algebra.ofId A₃ k) (AlgHom.id A C) z)) :
    ∃ (A' : Subalgebra ℤ k) (_ : Algebra A A') (_ : IsScalarTower ℤ A A')
      (_ : IsScalarTower A A' k),
      A'.FG ∧ Nonempty (A' ⊗[A] B ≃ₐ[A'] A' ⊗[A] C) := by
  classical
  obtain ⟨sB, hsB⟩ := ‹Algebra.FiniteType A B›.out
  obtain ⟨sC, hsC⟩ := ‹Algebra.FiniteType A C›.out
  have hkillB : ∀ b ∈ sB, ∃ u : A₃, u ≠ 0 ∧ u • (χ₃ (ψ₃ (1 ⊗ₜ[A] b)) - 1 ⊗ₜ[A] b) = 0 :=
    fun b _ ↦ exists_smul_eq_zero_of_baseChange_eq_zero <| by
      rw [map_sub, hχ₃_k, hψ₃_k]
      simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply, sub_self]
  have hkillC : ∀ c ∈ sC, ∃ v : A₃, v ≠ 0 ∧ v • (ψ₃ (χ₃ (1 ⊗ₜ[A] c)) - 1 ⊗ₜ[A] c) = 0 :=
    fun c _ ↦ exists_smul_eq_zero_of_baseChange_eq_zero <| by
      rw [map_sub, hψ₃_k, hχ₃_k]
      simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply, sub_self]
  choose uB huB_ne huB_kill using hkillB
  choose uC huC_ne huC_kill using hkillC
  let fprod : A₃ :=
    (sB.attach.prod fun b ↦ uB b.val b.property) * (sC.attach.prod fun c ↦ uC c.val c.property)
  have hfprod_ne : fprod ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun b _ ↦ huB_ne b.val b.property)
    (Finset.prod_ne_zero_iff.mpr fun c _ ↦ huC_ne c.val c.property)
  obtain ⟨A₄, _, _, _, _, _, _, hfg₄, hunit_f⟩ := exists_adjoinInv_over A A₃ hfg₃ hfprod_ne
  have hleft := tensorComp_eq_id_of_kill (A₄ := A₄) ψ₃ χ₃ sB hsB fun x hx ↦
    ⟨uB x hx, isUnit_of_dvd_unit (map_dvd (algebraMap A₃ A₄)
      (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun q : {y // y ∈ sB} ↦ uB q.val q.property)
        (Finset.mem_attach sB ⟨x, hx⟩)) _)) hunit_f, huB_kill x hx⟩
  have hright := tensorComp_eq_id_of_kill (A₄ := A₄) χ₃ ψ₃ sC hsC fun x hx ↦
    ⟨uC x hx, isUnit_of_dvd_unit (map_dvd (algebraMap A₃ A₄)
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : {y // y ∈ sC} ↦ uC q.val q.property)
        (Finset.mem_attach sC ⟨x, hx⟩)) _)) hunit_f, huC_kill x hx⟩
  exact ⟨A₄, inferInstance, inferInstance, inferInstance, hfg₄,
    ⟨AlgEquiv.ofAlgHom (tensorBaseChangeLift ψ₃) (tensorBaseChangeLift χ₃) hright hleft⟩⟩

/-- Spreading out an isomorphism of `k`-algebras `k ⊗[A] B ≃ₐ[k] k ⊗[A] C` between finite-type
`A`-algebras to a finitely generated `ℤ`-subalgebra `A' ⊆ k` containing `A`. -/
theorem exists_algEquiv_baseChange_of_field (A : Subalgebra ℤ k) (hA : A.FG)
    {B C : Type u} [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
    [Algebra.FiniteType A B] [Algebra.FiniteType A C]
    (e : k ⊗[A] B ≃ₐ[k] k ⊗[A] C) :
    ∃ (A' : Subalgebra ℤ k) (_ : Algebra A A') (_ : IsScalarTower ℤ A A')
      (_ : IsScalarTower A A' k),
      A'.FG ∧ Nonempty (A' ⊗[A] B ≃ₐ[A'] A' ⊗[A] C) := by
  obtain ⟨A₁, _, _, _, ψ₁, hfg₁, hψ₁⟩ := exists_algHom_baseChange_of_field A hA e.toAlgHom
  obtain ⟨A₂, _, _, _, χ₁, hfg₂, hχ₁⟩ := exists_algHom_baseChange_of_field A hA e.symm.toAlgHom
  obtain ⟨A₃, _, _, _, _, _, _, _, _, _, hfg₃⟩ := exists_sup_subalgebra_over A A₁ A₂ hfg₁ hfg₂
  exact exists_algEquiv_of_tensorHoms A A₃ hfg₃ e
    (tensorBaseChangeLift ψ₁) (tensorBaseChangeLift χ₁)
    (tensorBaseChangeLift_baseChange_eq (A₃ := A₃) ψ₁ e.toAlgHom hψ₁)
    (tensorBaseChangeLift_baseChange_eq (A₃ := A₃) χ₁ e.symm.toAlgHom hχ₁)

end SubalgebraToolkit

section ProjectiveQuotientBaseChange

private noncomputable abbrev botHomIdeal (R : Type u) [CommRing R] (n : ℕ) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) := ⊥

private noncomputable def quotientBotToQuotientGradedHom {R : Type u} [CommRing R] {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    (botHomIdeal R n).quotientGrading →+*ᵍ I.quotientGrading where
  toRingHom := Ideal.quotientMap I.toIdeal (RingHom.id _) bot_le
  map_mem {_ x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    rw [Ideal.quotientMap_mk]; exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hp

private theorem quotientBotToQuotientGradedHom_mk {R : Type u} [CommRing R] {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    (p : MvPolynomial (Fin (n + 1)) R) :
    quotientBotToQuotientGradedHom I (Ideal.Quotient.mk (botHomIdeal R n).toIdeal p) =
      Ideal.Quotient.mk I.toIdeal p :=
  Ideal.quotientMap_mk (H := bot_le)

private theorem quotientBotToQuotientGradedHom_surjective {R : Type u} [CommRing R] {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    Function.Surjective (quotientBotToQuotientGradedHom I) := fun y ↦ by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk (botHomIdeal R n).toIdeal p, quotientBotToQuotientGradedHom_mk I p⟩

/-- The canonical closed immersion `Proj I.quotientGrading ⟶ projectiveSpace R n` induced by the
graded quotient map `R[X₀, …, Xₙ] ⧸ ⊥ →+*ᵍ R[X₀, …, Xₙ] ⧸ I`. -/
noncomputable def projQuotClosedImm {R : Type u} [CommRing R] {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    Proj I.quotientGrading ⟶ projectiveSpace R n :=
  Proj.map (quotientBotToQuotientGradedHom I)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (quotientBotToQuotientGradedHom_surjective I))

/-- `projQuotClosedImm I` is a closed immersion. -/
instance instIsClosedImmersionProjQuotientClosedImmersion {R : Type u} [CommRing R] {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    IsClosedImmersion (projQuotClosedImm I) :=
  Proj.isClosedImmersion_map (quotientBotToQuotientGradedHom I) _
    (quotientBotToQuotientGradedHom_surjective I)

/-- `projQuotClosedImm I` is a morphism over `Spec R`. -/
instance instIsOverProjQuotientClosedImmersion {R : Type u} [CommRing R] {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    (projQuotClosedImm I).IsOver (Spec (.of R)) where
  comp_over := by
    rw [over_projectiveSpace, HomogeneousIdeal.over_proj_quotientGrading]
    exact Proj.map_toSpecCoeff (botHomIdeal R n).quotientGrading
      (quotientBotToQuotientGradedHom I) _ fun r ↦
        Subtype.ext (quotientBotToQuotientGradedHom_mk I (MvPolynomial.C r))

/-- Preimage of the `i`-th standard basic open under `projQuotClosedImm I`. -/
@[simp]
theorem projQuotClosedImm_preimage_projectiveSpaceBasicOpen {R : Type u} [CommRing R]
    {n : ℕ} (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    (i : Fin (n + 1)) :
    projQuotClosedImm I ⁻¹ᵁ projectiveSpaceBasicOpen R n i =
      Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)) := by
  rw [projectiveSpaceBasicOpen_def]
  exact (Proj.map_preimage_basicOpen _ _ _).trans
    (congrArg (Proj.basicOpen I.quotientGrading)
      (quotientBotToQuotientGradedHom_mk I (MvPolynomial.X i)))

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- Coefficient base change on `MvPolynomial (Fin (n + 1))` as a graded ring homomorphism. -/
@[expose] noncomputable def mvPolynomialMapGradedHom (n : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S where
  toRingHom := MvPolynomial.map (algebraMap R S)
  map_mem hp := (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    (((MvPolynomial.mem_homogeneousSubmodule _ _).mp hp).map (algebraMap R S))

/-- Evaluation of `mvPolynomialMapGradedHom R S n` on a polynomial. -/
@[simp]
theorem mvPolynomialMapGradedHom_apply (n : ℕ) (p : MvPolynomial (Fin (n + 1)) R) :
    mvPolynomialMapGradedHom R S n p = MvPolynomial.map (algebraMap R S) p := rfl

/-- Base change of a homogeneous ideal `I ⊆ R[X₀, …, Xₙ]` along `algebraMap R S`. -/
@[expose] noncomputable def homogeneousIdealBaseChange {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S) :=
  I.map (mvPolynomialMapGradedHom R S n)

/-- Underlying ideal of `homogeneousIdealBaseChange R S I`. -/
@[simp]
theorem toIdeal_homogeneousIdealBaseChange {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    (homogeneousIdealBaseChange R S I).toIdeal =
      I.toIdeal.map (MvPolynomial.map (algebraMap R S)) := rfl

/-- Base change of the zero homogeneous ideal is `⊥`. -/
@[simp]
theorem homogeneousIdealBaseChange_bot (n : ℕ) :
    homogeneousIdealBaseChange R S
        (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) = ⊥ :=
  HomogeneousIdeal.ext Ideal.map_bot

/-- Transitivity of `homogeneousIdealBaseChange` along a scalar tower `R → S → T`. -/
theorem homogeneousIdealBaseChange_comp {T : Type u} [CommRing T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    homogeneousIdealBaseChange S T (homogeneousIdealBaseChange R S I) =
      homogeneousIdealBaseChange R T I := by
  apply HomogeneousIdeal.ext
  rw [toIdeal_homogeneousIdealBaseChange, toIdeal_homogeneousIdealBaseChange,
    toIdeal_homogeneousIdealBaseChange, Ideal.map_map]
  have hcomp : (MvPolynomial.map (σ := Fin (n + 1)) (algebraMap S T)).comp
        (MvPolynomial.map (algebraMap R S)) = MvPolynomial.map (algebraMap R T) := by
    ext p <;> simp [IsScalarTower.algebraMap_apply R S T]
  rw [hcomp]

private theorem le_comap_homogeneousIdealBaseChange {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    I.toIdeal ≤ Ideal.comap (MvPolynomial.map (algebraMap R S))
      (homogeneousIdealBaseChange R S I).toIdeal := by
  rw [toIdeal_homogeneousIdealBaseChange]; exact Ideal.le_comap_map

private noncomputable def quotientBaseChangeGradedHom {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    I.quotientGrading →+*ᵍ (homogeneousIdealBaseChange R S I).quotientGrading where
  toRingHom := Ideal.quotientMap (homogeneousIdealBaseChange R S I).toIdeal
    (MvPolynomial.map (algebraMap R S)) (le_comap_homogeneousIdealBaseChange R S I)
  map_mem {_ x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    rw [Ideal.quotientMap_mk]
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
      ((mvPolynomialMapGradedHom R S n).map_mem hp)

private theorem quotientBaseChangeGradedHom_mk {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    (p : MvPolynomial (Fin (n + 1)) R) :
    quotientBaseChangeGradedHom R S I (Ideal.Quotient.mk I.toIdeal p) =
      Ideal.Quotient.mk (homogeneousIdealBaseChange R S I).toIdeal
        (MvPolynomial.map (algebraMap R S) p) :=
  Ideal.quotientMap_mk (H := le_comap_homogeneousIdealBaseChange R S I)

private theorem quotientBaseChangeGradedHom_algebraMap {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) (r : R) :
    quotientBaseChangeGradedHom R S I (algebraMap R _ r) = algebraMap R _ r := by
  change quotientBaseChangeGradedHom R S I (Ideal.Quotient.mk I.toIdeal (MvPolynomial.C r)) =
    Ideal.Quotient.mk (homogeneousIdealBaseChange R S I).toIdeal
      (MvPolynomial.C (algebraMap R S r))
  rw [quotientBaseChangeGradedHom_mk, MvPolynomial.map_C]

private theorem isBaseChange_quotientBaseChangeGradedHom {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    IsBaseChange S
      ({ toRingHom := (quotientBaseChangeGradedHom R S I).toRingHom
         commutes' := quotientBaseChangeGradedHom_algebraMap R S I } :
        _ →ₐ[R] _).toLinearMap := by
  let e₁ := Algebra.TensorProduct.tensorQuotientEquiv (R := R) S (MvPolynomial (Fin (n + 1)) R)
    S I.toIdeal
  let e₂ := MvPolynomial.algebraTensorAlgEquiv (σ := Fin (n + 1)) R S
  have hmap : (homogeneousIdealBaseChange R S I).toIdeal =
      Ideal.map e₂.toRingHom
        (Ideal.map (Algebra.TensorProduct.includeRight (R := R) (A := S)
          (B := MvPolynomial (Fin (n + 1)) R)).toRingHom I.toIdeal) := by
    rw [Ideal.map_map, toIdeal_homogeneousIdealBaseChange]; congr 1
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
    · rw [MvPolynomial.map_C]
      change MvPolynomial.C (algebraMap R S r) = e₂ ((1 : S) ⊗ₜ[R] MvPolynomial.C r)
      rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, MvPolynomial.map_C]
    · rw [MvPolynomial.map_X]
      change MvPolynomial.X j = e₂ ((1 : S) ⊗ₜ[R] MvPolynomial.X j)
      rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, MvPolynomial.map_X]
  let e₃ := Ideal.quotientEquivAlg (R₁ := S) _ _ e₂ hmap
  refine IsTensorProduct.of_equiv ((e₁.trans e₃).toLinearEquiv.restrictScalars R) fun s x ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change e₃ (e₁ (s ⊗ₜ[R] Ideal.Quotient.mk I.toIdeal p)) =
    s • quotientBaseChangeGradedHom R S I (Ideal.Quotient.mk I.toIdeal p)
  rw [quotientBaseChangeGradedHom_mk]
  change Ideal.Quotient.mk _ (e₂ (s ⊗ₜ[R] p)) = _
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul]; rfl

/-- Base-change morphism
`Proj (homogeneousIdealBaseChange R S I).quotientGrading ⟶ Proj I.quotientGrading`. -/
noncomputable def projQuotientBaseChange {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    Proj (homogeneousIdealBaseChange R S I).quotientGrading ⟶ Proj I.quotientGrading :=
  Proj.map (quotientBaseChangeGradedHom R S I)
    (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange _ _
      (quotientBaseChangeGradedHom_algebraMap R S I)
      (isBaseChange_quotientBaseChangeGradedHom R S I))

/-- Base change of `Proj (R[X₀, …, Xₙ] ⧸ I)` along `Spec S ⟶ Spec R` is cartesian. -/
theorem isPullback_projQuotientBaseChange {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    IsPullback (projQuotientBaseChange R S I)
      (Proj (homogeneousIdealBaseChange R S I).quotientGrading ↘ Spec (.of S))
      (Proj I.quotientGrading ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  Proj.isPullback_map_of_isBaseChange I.quotientGrading (quotientBaseChangeGradedHom R S I)
    (quotientBaseChangeGradedHom_algebraMap R S I) (isBaseChange_quotientBaseChangeGradedHom R S I)

/-- The graded ring homomorphism inducing `projectiveSpaceBaseChange R S n`. -/
noncomputable def projectiveSpaceBaseChangeGradedHom (n : ℕ) :
    (⊥ : HomogeneousIdeal
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).quotientGrading →+*ᵍ
      (⊥ : HomogeneousIdeal
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S)).quotientGrading where
  toRingHom := Ideal.quotientMap (botHomIdeal S n).toIdeal
    (MvPolynomial.map (algebraMap R S)) bot_le
  map_mem {_ x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    rw [Ideal.quotientMap_mk]
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
      ((mvPolynomialMapGradedHom R S n).map_mem hp)

/-- Evaluation of `projectiveSpaceBaseChangeGradedHom R S n` on a quotient class. -/
theorem projectiveSpaceBaseChangeGradedHom_mk (n : ℕ) (p : MvPolynomial (Fin (n + 1)) R) :
    projectiveSpaceBaseChangeGradedHom R S n
        (Ideal.Quotient.mk
          (⊥ : HomogeneousIdeal
            (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).toIdeal p) =
      Ideal.Quotient.mk
        (⊥ : HomogeneousIdeal
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S)).toIdeal
        (MvPolynomial.map (algebraMap R S) p) :=
  Ideal.quotientMap_mk (H := bot_le)

private theorem projectiveSpaceBaseChangeGradedHom_algebraMap (n : ℕ) (r : R) :
    projectiveSpaceBaseChangeGradedHom R S n (algebraMap R _ r) = algebraMap R _ r := by
  change projectiveSpaceBaseChangeGradedHom R S n
      (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.C r)) =
    Ideal.Quotient.mk (botHomIdeal S n).toIdeal (MvPolynomial.C (algebraMap R S r))
  rw [projectiveSpaceBaseChangeGradedHom_mk, MvPolynomial.map_C]

private theorem isBaseChange_projectiveSpaceBaseChangeGradedHom (n : ℕ) :
    IsBaseChange S
      ({ toRingHom := (projectiveSpaceBaseChangeGradedHom R S n).toRingHom
         commutes' := projectiveSpaceBaseChangeGradedHom_algebraMap R S n } :
        _ →ₐ[R] _).toLinearMap := by
  let e₁ := Algebra.TensorProduct.tensorQuotientEquiv (R := R) S (MvPolynomial (Fin (n + 1)) R)
    S (botHomIdeal R n).toIdeal
  let e₂ := MvPolynomial.algebraTensorAlgEquiv (σ := Fin (n + 1)) R S
  have hmap : (botHomIdeal S n).toIdeal =
      Ideal.map e₂.toRingHom
        (Ideal.map (Algebra.TensorProduct.includeRight (R := R) (A := S)
          (B := MvPolynomial (Fin (n + 1)) R)).toRingHom (botHomIdeal R n).toIdeal) := by
    change (⊥ : Ideal _) = Ideal.map _ (Ideal.map _ ⊥); rw [Ideal.map_bot, Ideal.map_bot]
  let e₃ := Ideal.quotientEquivAlg (R₁ := S) _ _ e₂ hmap
  refine IsTensorProduct.of_equiv ((e₁.trans e₃).toLinearEquiv.restrictScalars R) fun s x ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change e₃ (e₁ (s ⊗ₜ[R] Ideal.Quotient.mk (botHomIdeal R n).toIdeal p)) =
    s • projectiveSpaceBaseChangeGradedHom R S n
      (Ideal.Quotient.mk (botHomIdeal R n).toIdeal p)
  rw [projectiveSpaceBaseChangeGradedHom_mk]
  change Ideal.Quotient.mk _ (e₂ (s ⊗ₜ[R] p)) = _
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul]; rfl

/-- The irrelevant-ideal containment for `projectiveSpaceBaseChangeGradedHom R S n`. -/
theorem irrelevant_le_map_projectiveSpaceBaseChangeGradedHom (n : ℕ) :
    HomogeneousIdeal.irrelevant
        (⊥ : HomogeneousIdeal
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S)).quotientGrading ≤
      (HomogeneousIdeal.irrelevant
        (⊥ : HomogeneousIdeal
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).quotientGrading).map
        (projectiveSpaceBaseChangeGradedHom R S n) :=
  HomogeneousIdeal.irrelevant_le_map_of_isBaseChange _ _
    (projectiveSpaceBaseChangeGradedHom_algebraMap R S n)
    (isBaseChange_projectiveSpaceBaseChangeGradedHom R S n)

/-- Base-change morphism `projectiveSpace S n ⟶ projectiveSpace R n`. -/
@[expose] noncomputable def projectiveSpaceBaseChange (n : ℕ) :
    projectiveSpace S n ⟶ projectiveSpace R n :=
  Proj.map (projectiveSpaceBaseChangeGradedHom R S n)
    (irrelevant_le_map_projectiveSpaceBaseChangeGradedHom R S n)

/-- `projectiveSpaceBaseChange R S n` is induced by `projectiveSpaceBaseChangeGradedHom R S n`. -/
theorem projectiveSpaceBaseChange_eq_projMap (n : ℕ) :
    projectiveSpaceBaseChange R S n =
      Proj.map (projectiveSpaceBaseChangeGradedHom R S n)
        (irrelevant_le_map_projectiveSpaceBaseChangeGradedHom R S n) :=
  rfl

/-- Base change of projective space `projectiveSpace S n ⟶ projectiveSpace R n` is cartesian. -/
theorem isPullback_projectiveSpaceBaseChange (n : ℕ) :
    IsPullback (projectiveSpaceBaseChange R S n)
      (projectiveSpace S n ↘ Spec (.of S))
      (projectiveSpace R n ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  Proj.isPullback_map_of_isBaseChange _ (projectiveSpaceBaseChangeGradedHom R S n)
    (projectiveSpaceBaseChangeGradedHom_algebraMap R S n)
    (isBaseChange_projectiveSpaceBaseChangeGradedHom R S n)

/-- The canonical closed immersions `projQuotClosedImm` commute with base change. -/
@[reassoc]
theorem projQuotientBaseChange_comp_projQuotClosedImm {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    projQuotientBaseChange R S I ≫ projQuotClosedImm I =
      projQuotClosedImm (homogeneousIdealBaseChange R S I) ≫
        projectiveSpaceBaseChange R S n := by
  change Proj.map _ _ ≫ Proj.map _ _ = Proj.map _ _ ≫ Proj.map _ _
  rw [← Proj.map_comp, ← Proj.map_comp]; refine Proj.map_congr ?_ _ _
  ext x; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change quotientBaseChangeGradedHom R S I (quotientBotToQuotientGradedHom I
      (Ideal.Quotient.mk (botHomIdeal R n).toIdeal p)) =
    quotientBotToQuotientGradedHom (homogeneousIdealBaseChange R S I)
      (projectiveSpaceBaseChangeGradedHom R S n (Ideal.Quotient.mk (botHomIdeal R n).toIdeal p))
  rw [quotientBotToQuotientGradedHom_mk, quotientBaseChangeGradedHom_mk,
    projectiveSpaceBaseChangeGradedHom_mk, quotientBotToQuotientGradedHom_mk]

/-- Preimage of the standard basic open `D₊(Zᵢ)` under `projectiveSpaceBaseChange` is `D₊(Zᵢ)`. -/
@[simp]
theorem projectiveSpaceBaseChange_preimage_basicOpen (n : ℕ) (i : Fin (n + 1)) :
    projectiveSpaceBaseChange R S n ⁻¹ᵁ projectiveSpaceBasicOpen R n i =
      projectiveSpaceBasicOpen S n i := by
  change Proj.map (projectiveSpaceBaseChangeGradedHom R S n) _ ⁻¹ᵁ
    Proj.basicOpen (botHomIdeal R n).quotientGrading
      (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X i)) = _
  rw [Proj.map_preimage_basicOpen, projectiveSpaceBaseChangeGradedHom_mk, MvPolynomial.map_X]
  rfl

end ProjectiveQuotientBaseChange

section StandardChartIdentifications

variable (R : Type u) [CommRing R]

private noncomputable def awayCast {A : Type u} [CommRing A] [Algebra R A]
    {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {x y : A} (h : x = y) :
    Away 𝒜 x ≃+* Away 𝒜 y := h ▸ RingEquiv.refl _

private theorem away_mk_eq_of_eq {A : Type u} [CommRing A] [Algebra R A]
    {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {d : ℕ} {x y : A} (hxy : x = y)
    (hx : x ∈ 𝒜 d) (hy : y ∈ 𝒜 d) (n : ℕ) {a b : A} (hab : a = b)
    (ha : a ∈ 𝒜 (n • d)) (hb : b ∈ 𝒜 (n • d)) :
    awayCast R hxy (Away.mk 𝒜 hx n a ha) = Away.mk 𝒜 hy n b hb := by subst hxy; subst hab; rfl

private theorem awayCast_algebraMap {A : Type u} [CommRing A] [Algebra R A]
    {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {x y : A} (h : x = y) (r : R) :
    awayCast R h (algebraMap R (Away 𝒜 x) r) = algebraMap R (Away 𝒜 y) r := by subst h; rfl

private theorem awayCast_comp_awayι {A : Type u} [CommRing A] [Algebra R A]
    {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {x y : A} (h : x = y) {d : ℕ}
    (hx : x ∈ 𝒜 d) (hd : 0 < d) :
    Spec.map (CommRingCat.ofHom (awayCast R (𝒜 := 𝒜) h).toRingHom) ≫
      Proj.awayι 𝒜 x hx hd = Proj.awayι 𝒜 y (h ▸ hx) hd := by
  subst h; change Spec.map (𝟙 _) ≫ _ = _; simp

private theorem topIso_hom_comp_appLE {X Y : Scheme.{u}} (f : Y ⟶ X) (U : X.Opens) (V : Y.Opens)
    (hV : V ≤ f ⁻¹ᵁ U) :
    U.topIso.hom ≫ f.appLE U V hV = (f.resLE U V hV).appTop ≫ V.topIso.hom :=
  (arrowResLEAppIso f U V hV).hom.w

/-- The canonical isomorphism `MvPolynomial (Fin n) R ≅ Γ(ℙⁿ_R, D₊(Zᵢ))` induced by
`projectiveSpaceChartIsoSpec R n i`. -/
@[expose]
noncomputable def projectiveSpaceChartCommRingIso (n : ℕ) (i : Fin (n + 1)) :
    CommRingCat.of (MvPolynomial (Fin n) R) ≅
      Γ(projectiveSpace R n, projectiveSpaceBasicOpen R n i) :=
  (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) R))).symm ≪≫
    Scheme.Γ.mapIso (projectiveSpaceChartIsoSpec R n i).op ≪≫
    (projectiveSpaceBasicOpen R n i).topIso

private theorem projectiveSpaceChartCommRingIso_hom (n : ℕ) (i : Fin (n + 1)) :
    (projectiveSpaceChartCommRingIso R n i).hom =
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) R))).inv ≫
        (projectiveSpaceChartIsoSpec R n i).hom.appTop ≫
        (projectiveSpaceBasicOpen R n i).topIso.hom := rfl

private theorem projectiveSpaceChartCommRingIso_hom_eq (n : ℕ) (i : Fin (n + 1)) :
    (projectiveSpaceChartCommRingIso R n i).hom =
      CommRingCat.ofHom (chartAwayEquivMvPolynomial R n i).symm.toRingHom ≫
        Proj.awayToSection (botHomIdeal R n).quotientGrading
          (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X i)) := by
  let I := botHomIdeal R n
  change (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) R))).inv ≫
    ((Proj.basicOpenIsoSpec I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))
        (I.mk_X_mem_quotientGrading i) Nat.one_pos).hom ≫
      Spec.map (CommRingCat.ofHom (chartAwayEquivMvPolynomial R n i).symm.toRingHom)).appTop ≫
    (Proj.basicOpen I.quotientGrading
      (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))).topIso.hom = _
  rw [Scheme.Hom.comp_appTop, Category.assoc, ← Scheme.ΓSpecIso_inv_naturality_assoc,
    Scheme.Hom.appTop, Proj.basicOpenIsoSpec_hom, Proj.basicOpenToSpec_app_top]
  simp only [Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl

/-- If the restriction of `f : Y ⟶ projectiveSpace R n` to `V ≤ f⁻¹ D₊(Zᵢ)` composed with
`projectiveSpaceChartIsoSpec R n i` equals `V.toSpecΓ ≫ Spec.map α`, then `α` is
`(projectiveSpaceChartCommRingIso R n i).hom ≫ f.appLE (D₊(Zᵢ)) V hV`. -/
theorem chartCommRingIso_comp_appLE_of_resLE {n : ℕ} {Y : Scheme.{u}}
    (f : Y ⟶ projectiveSpace R n) (i : Fin (n + 1)) (V : Y.Opens)
    (hV : V ≤ f ⁻¹ᵁ projectiveSpaceBasicOpen R n i)
    (α : CommRingCat.of (MvPolynomial (Fin n) R) ⟶ Γ(Y, V))
    (h : f.resLE (projectiveSpaceBasicOpen R n i) V hV ≫ (projectiveSpaceChartIsoSpec R n i).hom =
      V.toSpecΓ ≫ Spec.map α) :
    (projectiveSpaceChartCommRingIso R n i).hom ≫
      f.appLE (projectiveSpaceBasicOpen R n i) V hV = α := by
  have happ := congrArg (fun g : (V : Scheme.{u}) ⟶ Spec (.of (MvPolynomial (Fin n) R)) ↦
    (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) R))).inv ≫ g.appTop ≫ V.topIso.hom) h
  simp only [Scheme.Hom.comp_appTop, Category.assoc] at happ
  rw [← Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.Opens.toSpecΓ_appTop, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at happ
  rw [← happ, projectiveSpaceChartCommRingIso_hom, Category.assoc, Category.assoc,
    topIso_hom_comp_appLE]

/-- The `i`-th standard chart of `Proj I.quotientGrading` is isomorphic over `Spec R` to
`Spec (R[Y₀, …, Yₙ₋₁] ⧸ I|_{Xᵢ = 1})`. -/
noncomputable def projQuotientGradingChartIsoSpec {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) (i : Fin (n + 1)) :
    (Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)) :
      Scheme.{u}) ≅
      Spec (.of (MvPolynomial (Fin n) R ⧸
        I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) i)))) :=
  Proj.basicOpenIsoSpec I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))
    (I.mk_X_mem_quotientGrading i) Nat.one_pos ≪≫
    Scheme.Spec.mapIso (I.awayEquivDehomogenize i).symm.toRingEquiv.toCommRingCatIso.op

/-- `projQuotientGradingChartIsoSpec` is a morphism over `Spec R`. -/
instance instIsOverProjQuotientGradingChartIsoSpecHom {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) (i : Fin (n + 1)) :
    (projQuotientGradingChartIsoSpec R I i).hom.IsOver (Spec (.of R)) where
  comp_over := by
    rw [← Iso.eq_inv_comp]; symm
    dsimp only [projQuotientGradingChartIsoSpec, Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv]
    have hinv :
        Scheme.Spec.map (I.awayEquivDehomogenize i).symm.toRingEquiv.toCommRingCatIso.op.inv =
        Spec.map (CommRingCat.ofHom (I.awayEquivDehomogenize i).toRingHom) := rfl
    rw [hinv, Category.assoc]
    change Spec.map (CommRingCat.ofHom (I.awayEquivDehomogenize i).toRingHom) ≫
      (Proj.basicOpenIsoSpec I.quotientGrading _ _ _).inv ≫
      ((Proj.basicOpen I.quotientGrading _).ι ≫ Proj.toSpecCoeff I.quotientGrading) = _
    rw [Proj.basicOpenIsoSpec_inv_ι_assoc, Proj.awayι_toSpecCoeff, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, specOverSpec_over]
    exact congrArg Spec.map (CommRingCat.hom_ext
      (RingHom.ext (I.awayEquivDehomogenize i).commutes))

private theorem projQuotientGrading_chartRing {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) (i : Fin (n + 1)) :
    (I.awayEquivDehomogenize i).toRingHom.comp
      ((awayCast R (quotientBotToQuotientGradedHom_mk I (MvPolynomial.X i))).toRingHom.comp
        ((Away.map (quotientBotToQuotientGradedHom I)
            (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X i))).comp
          (chartAwayEquivMvPolynomial R n i).symm.toRingHom)) =
      Ideal.Quotient.mk
        (I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) i))) := by
  let I₀ := botHomIdeal R n; let F := quotientBotToQuotientGradedHom I
  let x₀ := Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.X i)
  have hFx : F x₀ = Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i) :=
    quotientBotToQuotientGradedHom_mk I (MvPolynomial.X i)
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
  · change I.awayEquivDehomogenize i (awayCast R hFx (Away.map F x₀
      ((chartAwayEquivMvPolynomial R n i).symm (MvPolynomial.C r)))) =
      Ideal.Quotient.mk _ (MvPolynomial.C r)
    have hsymm : (chartAwayEquivMvPolynomial R n i).symm (MvPolynomial.C r) =
        algebraMap R _ r := (chartAwayEquivMvPolynomial R n i).injective <| by
      rw [AlgEquiv.apply_symm_apply, AlgEquiv.commutes]; rfl
    have hmap_r : Away.map F x₀ (algebraMap R (Away I₀.quotientGrading x₀) r) =
        algebraMap R (Away I.quotientGrading (F x₀)) r := by
      apply HomogeneousLocalization.val_injective
      have hmem :
          Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.C r) ∈ I₀.quotientGrading (0 • 1) := by
        rw [zero_smul]
        exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (MvPolynomial.isHomogeneous_C _ r)
      have hmk : algebraMap R (Away I₀.quotientGrading x₀) r =
          Away.mk I₀.quotientGrading (I₀.mk_X_mem_quotientGrading i) 0 _ hmem := by
        apply HomogeneousLocalization.val_injective; rw [Away.val_mk]
        change (algebraMap (I₀.quotientGrading 0) (Away I₀.quotientGrading x₀)
          (algebraMap R (I₀.quotientGrading 0) r)).val = _
        simp only [HomogeneousLocalization.algebraMap_eq, HomogeneousLocalization.fromZeroRingHom]
        exact congrArg (Localization.mk _) (Subtype.ext (pow_zero _).symm)
      rw [hmk, Away.map_mk, Away.val_mk]
      change Localization.mk (F (Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.C r))) _ =
        (algebraMap (I.quotientGrading 0) (Away I.quotientGrading (F x₀))
          (algebraMap R (I.quotientGrading 0) r)).val
      simp only [HomogeneousLocalization.algebraMap_eq, HomogeneousLocalization.fromZeroRingHom]
      exact congrArg (fun a ↦ Localization.mk a _)
        (quotientBotToQuotientGradedHom_mk I (MvPolynomial.C r))
    rw [hsymm, hmap_r, awayCast_algebraMap, AlgEquiv.commutes]; rfl
  · change I.awayEquivDehomogenize i (awayCast R hFx (Away.map F x₀
      ((chartAwayEquivMvPolynomial R n i).symm (MvPolynomial.X j)))) =
      Ideal.Quotient.mk _ (MvPolynomial.X j)
    have hmem0 : Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.X (i.succAbove j)) ∈
        I₀.quotientGrading (1 • 1) := by
      rw [one_smul]; exact I₀.mk_X_mem_quotientGrading (i.succAbove j)
    have hmemI : Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (i.succAbove j)) ∈
        I.quotientGrading (1 • 1) := by
      rw [one_smul]; exact I.mk_X_mem_quotientGrading (i.succAbove j)
    have hsymm : (chartAwayEquivMvPolynomial R n i).symm (MvPolynomial.X j) =
        Away.mk I₀.quotientGrading (I₀.mk_X_mem_quotientGrading i) 1
          (Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.X (i.succAbove j))) hmem0 :=
      (chartAwayEquivMvPolynomial R n i).injective <| by
        rw [AlgEquiv.apply_symm_apply, chartAwayEquivMvPolynomial_mk, TauCeti.dehomogenize_X,
          Fin.insertNth_apply_succAbove]
    rw [hsymm, Away.map_mk,
      away_mk_eq_of_eq R hFx (F.map_mem (I₀.mk_X_mem_quotientGrading i))
        (I.mk_X_mem_quotientGrading i) 1
        (quotientBotToQuotientGradedHom_mk I (MvPolynomial.X (i.succAbove j)))
        (F.map_mem hmem0) hmemI,
      HomogeneousIdeal.awayEquivDehomogenize_mk, TauCeti.dehomogenize_X,
      Fin.insertNth_apply_succAbove]

/-- On chart `D₊(Zᵢ)`, `projQuotClosedImm I` corresponds to the dehomogenized quotient
map. -/
theorem projQuotientGrading_resLE_chartIso {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) (i : Fin (n + 1)) :
    (projQuotClosedImm I).resLE (projectiveSpaceBasicOpen R n i)
        (Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)))
        (projQuotClosedImm_preimage_projectiveSpaceBasicOpen I i).ge ≫
      (projectiveSpaceChartIsoSpec R n i).hom =
      (projQuotientGradingChartIsoSpec R I i).hom ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) i))))) := by
  let I₀ := botHomIdeal R n
  let F := quotientBotToQuotientGradedHom I
  have hF : HomogeneousIdeal.irrelevant I.quotientGrading ≤
      (HomogeneousIdeal.irrelevant I₀.quotientGrading).map F :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective F (quotientBotToQuotientGradedHom_surjective I)
  let x₀ := Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.X i)
  let y₀ := Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)
  have hFx : F x₀ = y₀ := quotientBotToQuotientGradedHom_mk I (MvPolynomial.X i)
  let U := projectiveSpaceBasicOpen R n i
  let V := Proj.basicOpen I.quotientGrading y₀
  have hpre : projQuotClosedImm I ⁻¹ᵁ U = V :=
    projQuotClosedImm_preimage_projectiveSpaceBasicOpen I i
  let iso₀ : (U : Scheme.{u}) ≅ Spec (.of (Away I₀.quotientGrading x₀)) :=
    Proj.basicOpenIsoSpec I₀.quotientGrading x₀ (I₀.mk_X_mem_quotientGrading i) Nat.one_pos
  let awayι₀ : Spec (.of (Away I₀.quotientGrading x₀)) ⟶ projectiveSpace R n :=
    Proj.awayι I₀.quotientGrading x₀ (I₀.mk_X_mem_quotientGrading i) Nat.one_pos
  have _ : Mono awayι₀ :=
    inferInstanceAs (Mono (Proj.awayι I₀.quotientGrading x₀ _ Nat.one_pos))
  have hkey : (Proj.basicOpenIsoSpec I.quotientGrading y₀
      (I.mk_X_mem_quotientGrading i) Nat.one_pos).inv ≫
      (projQuotClosedImm I).resLE U V hpre.ge ≫ iso₀.hom =
      Spec.map (CommRingCat.ofHom ((awayCast R hFx).toRingHom.comp (Away.map F x₀))) := by
    rw [← cancel_mono awayι₀, CommRingCat.ofHom_comp, Spec.map_comp]
    have hι₀ : iso₀.inv ≫ U.ι = awayι₀ :=
      Proj.basicOpenIsoSpec_inv_ι I₀.quotientGrading x₀ (I₀.mk_X_mem_quotientGrading i) Nat.one_pos
    have hlhs : ((Proj.basicOpenIsoSpec I.quotientGrading y₀
          (I.mk_X_mem_quotientGrading i) Nat.one_pos).inv ≫
        (projQuotClosedImm I).resLE U V hpre.ge ≫ iso₀.hom) ≫ awayι₀ =
        Proj.awayι I.quotientGrading y₀ (I.mk_X_mem_quotientGrading i) Nat.one_pos ≫
          projQuotClosedImm I := by
      rw [← hι₀, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
        Scheme.Hom.resLE_comp_ι, ← Category.assoc, Proj.basicOpenIsoSpec_inv_ι]
    have hrhs : Spec.map (CommRingCat.ofHom (awayCast R hFx).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Away.map F x₀)) ≫ awayι₀ =
        Proj.awayι I.quotientGrading y₀ (I.mk_X_mem_quotientGrading i) Nat.one_pos ≫
          projQuotClosedImm I := by
      have h1 : Spec.map (CommRingCat.ofHom (awayCast R hFx).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (Away.map F x₀)) ≫
          Proj.awayι I₀.quotientGrading x₀ (I₀.mk_X_mem_quotientGrading i) Nat.one_pos =
          Proj.awayι I.quotientGrading y₀ (I.mk_X_mem_quotientGrading i) Nat.one_pos ≫
            Proj.map F hF := by
        rw [← Proj.awayι_comp_map F hF Nat.one_pos x₀ (I₀.mk_X_mem_quotientGrading i),
          ← Category.assoc, awayCast_comp_awayι R hFx (F.map_mem (I₀.mk_X_mem_quotientGrading i))
            Nat.one_pos]
      exact h1.trans (congrArg (Proj.awayι _ _ _ _ ≫ ·) (Proj.map_congr rfl _ _))
    rw [hlhs, Category.assoc, hrhs]
  have hkey_assoc : ∀ {Z : Scheme.{u}} (g : Spec (.of (Away I₀.quotientGrading x₀)) ⟶ Z),
      (Proj.basicOpenIsoSpec I.quotientGrading y₀
        (I.mk_X_mem_quotientGrading i) Nat.one_pos).inv ≫
        (projQuotClosedImm I).resLE U V hpre.ge ≫ iso₀.hom ≫ g =
      Spec.map (CommRingCat.ofHom ((awayCast R hFx).toRingHom.comp (Away.map F x₀))) ≫ g := by
    intro Z g
    rw [← Category.assoc ((projQuotClosedImm I).resLE U V hpre.ge), ← Category.assoc,
      hkey]
  have hchart₀ : (projectiveSpaceChartIsoSpec R n i).hom =
      iso₀.hom ≫ Spec.map (CommRingCat.ofHom (chartAwayEquivMvPolynomial R n i).symm.toRingHom) :=
    rfl
  have hchartI : (projQuotientGradingChartIsoSpec R I i).inv =
      Spec.map (CommRingCat.ofHom (I.awayEquivDehomogenize i).toRingHom) ≫
        (Proj.basicOpenIsoSpec I.quotientGrading y₀
          (I.mk_X_mem_quotientGrading i) Nat.one_pos).inv :=
    rfl
  rw [← Iso.inv_comp_eq, hchart₀, hchartI, Category.assoc, hkey_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    RingHom.comp_assoc, projQuotientGrading_chartRing]

private theorem comap_ker_ideal_of_resLE_chartIso {X Y : Scheme.{u}} (f : Y ⟶ X) [QuasiCompact f]
    {A B : Type u} [CommRing A] [CommRing B] (U : X.affineOpens) (V : Y.Opens)
    (hpre : f ⁻¹ᵁ U.val = V) (eU : (U.val : Scheme.{u}) ≅ Spec (.of A))
    (eV : (V : Scheme.{u}) ≅ Spec (.of B)) (q : A →+* B)
    (h : f.resLE U.val V hpre.ge ≫ eU.hom = eV.hom ≫ Spec.map (CommRingCat.ofHom q)) :
    (f.ker.ideal U).comap
        ((Scheme.ΓSpecIso (.of A)).inv ≫ eU.hom.appTop ≫ U.val.topIso.hom).hom =
      RingHom.ker q := by
  have h1 := congrArg (fun g : (V : Scheme.{u}) ⟶ Spec (.of A) ↦
    (Scheme.ΓSpecIso (.of A)).inv ≫ g.appTop ≫ V.topIso.hom) h
  simp only [Scheme.Hom.comp_appTop, Category.assoc] at h1
  rw [← Scheme.ΓSpecIso_inv_naturality_assoc, ← topIso_hom_comp_appLE] at h1
  have hre : f.appLE U.val V hpre.ge ≫ Y.presheaf.map (eqToIso hpre).op.hom = f.app U.val := by
    rw [Scheme.Hom.appLE, Category.assoc, ← Functor.map_comp]
    have h0 : (homOfLE hpre.ge).op ≫ (eqToIso hpre).op.hom = 𝟙 (Opposite.op (f ⁻¹ᵁ U.val)) :=
      Subsingleton.elim _ _
    rw [h0, CategoryTheory.Functor.map_id, Category.comp_id]
  have happ : ((Scheme.ΓSpecIso (.of A)).inv ≫ eU.hom.appTop ≫ U.val.topIso.hom) ≫ f.app U.val =
      CommRingCat.ofHom q ≫ ((Scheme.ΓSpecIso (.of B)).inv ≫ eV.hom.appTop ≫ V.topIso.hom ≫
        Y.presheaf.map (eqToIso hpre).op.hom) := by
    rw [← hre]
    have h1' := congrArg (· ≫ Y.presheaf.map (eqToIso hpre).op.hom) h1
    simp only [Category.assoc] at h1' ⊢
    exact h1'
  have _ : IsIso eV.hom.appTop := ⟨eV.inv.appTop,
    by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop],
    by rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]⟩
  let ψ : CommRingCat.of B ⟶ Γ(Y, f ⁻¹ᵁ U.val) := (Scheme.ΓSpecIso (.of B)).inv ≫ eV.hom.appTop ≫
    V.topIso.hom ≫ Y.presheaf.map (eqToIso hpre).op.hom
  ext p
  rw [Ideal.mem_comap, Scheme.Hom.ker_apply, RingHom.mem_ker, RingHom.mem_ker,
    ← RingHom.comp_apply, ← CommRingCat.hom_comp, happ, CommRingCat.hom_comp, RingHom.comp_apply]
  exact map_eq_zero_iff ψ.hom (ConcreteCategory.bijective_of_isIso ψ).1

/-- On the `i`-th standard chart of `ℙⁿ_R`, the kernel ideal of `projQuotClosedImm I`
pulled back along `projectiveSpaceChartCommRingIso R n i` is `I|_{Xᵢ = 1}`. -/
theorem projQuotClosedImm_ker_comap_chartIso {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) (i : Fin (n + 1)) :
    ((projQuotClosedImm I).ker.ideal
        ⟨projectiveSpaceBasicOpen R n i, isAffineOpen_projectiveSpaceBasicOpen R n i⟩).comap
      (projectiveSpaceChartCommRingIso R n i).hom.hom =
      I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) i)) := by
  rw [projectiveSpaceChartCommRingIso_hom,
    ← Ideal.mk_ker
      (I := I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) i)))]
  exact comap_ker_ideal_of_resLE_chartIso (projQuotClosedImm I)
    ⟨projectiveSpaceBasicOpen R n i, isAffineOpen_projectiveSpaceBasicOpen R n i⟩
    (Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)))
    (projQuotClosedImm_preimage_projectiveSpaceBasicOpen I i)
    (projectiveSpaceChartIsoSpec R n i) (projQuotientGradingChartIsoSpec R I i)
    (Ideal.Quotient.mk
      (I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) i))))
    (projQuotientGrading_resLE_chartIso R I i)

/-- On `projectiveSpace R n`, the basic open of `dehomogenize i (X j)` in chart `D₊(Zᵢ)` is
`D₊(Zᵢ) ⊓ D₊(Zⱼ)`. -/
theorem basicOpen_chartIso_dehomogenize_X (n : ℕ) (i j : Fin (n + 1)) :
    (projectiveSpace R n).basicOpen
        ((projectiveSpaceChartCommRingIso R n i).hom
          (TauCeti.dehomogenize i (MvPolynomial.X j))) =
      projectiveSpaceBasicOpen R n i ⊓ projectiveSpaceBasicOpen R n j := by
  let I₀ := botHomIdeal R n
  have hmemj : Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.X j) ∈ I₀.quotientGrading (1 • 1) := by
    rw [one_smul]; exact I₀.mk_X_mem_quotientGrading j
  have hsymm :
      (chartAwayEquivMvPolynomial R n i).symm (TauCeti.dehomogenize i (MvPolynomial.X j)) =
      Away.mk I₀.quotientGrading (I₀.mk_X_mem_quotientGrading i) 1
        (Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.X j)) hmemj := by
    apply (chartAwayEquivMvPolynomial R n i).injective
    rw [AlgEquiv.apply_symm_apply, chartAwayEquivMvPolynomial_mk]
  have hsec : (projectiveSpaceChartCommRingIso R n i).hom
      (TauCeti.dehomogenize i (MvPolynomial.X j)) =
      Proj.awayToSection I₀.quotientGrading (Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.X i))
        (Away.mk I₀.quotientGrading (I₀.mk_X_mem_quotientGrading i) 1
          (Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.X j)) hmemj) := by
    rw [projectiveSpaceChartCommRingIso_hom_eq]
    change Proj.awayToSection I₀.quotientGrading _
      ((chartAwayEquivMvPolynomial R n i).symm (TauCeti.dehomogenize i (MvPolynomial.X j))) = _
    rw [hsymm]
  change (Proj I₀.quotientGrading).basicOpen
      ((projectiveSpaceChartCommRingIso R n i).hom
        (TauCeti.dehomogenize i (MvPolynomial.X j))) =
    Proj.basicOpen I₀.quotientGrading (Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.X i)) ⊓
      Proj.basicOpen I₀.quotientGrading (Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.X j))
  rw [hsec]
  exact (Proj.basicOpen_awayToSection_mk (I₀.mk_X_mem_quotientGrading i) 1 _ hmemj).trans
    (Proj.basicOpen_mul _ _ _)

private theorem proj_section_ext {A : Type u} [CommRing A] [Algebra R A]
    {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {U : (Proj 𝒜).Opens}
    {s t : Γ(Proj 𝒜, U)} (h : ∀ p : U, (s.val p).val = (t.val p).val) : s = t :=
  Subtype.ext (funext fun p ↦ by apply HomogeneousLocalization.val_injective; exact h p)

private theorem proj_section_val_mul {A : Type u} [CommRing A] [Algebra R A]
    {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {U : (Proj 𝒜).Opens}
    (s t : Γ(Proj 𝒜, U)) (p : U) :
    ((s * t).val p).val = (s.val p).val * (t.val p).val :=
  HomogeneousLocalization.val_mul (s.val p) (t.val p)

private theorem proj_section_val_pow {A : Type u} [CommRing A] [Algebra R A]
    {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {U : (Proj 𝒜).Opens}
    (s : Γ(Proj 𝒜, U)) (m : ℕ) (p : U) :
    ((s ^ m).val p).val = (s.val p).val ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; exact HomogeneousLocalization.val_one (𝒜 := 𝒜)
  | succ k ih => rw [pow_succ, pow_succ, proj_section_val_mul, ih]

private theorem proj_awayToSection_overlap_eq {A : Type u} [CommRing A] [Algebra R A]
    {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {x y a : A} {m : ℕ}
    (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1) (hy1 : y ∈ 𝒜 (1 • 1)) (ha : a ∈ 𝒜 (m • 1)) :
    (Proj 𝒜).presheaf.map
        (homOfLE (inf_le_left : Proj.basicOpen 𝒜 x ⊓ Proj.basicOpen 𝒜 y ≤
          Proj.basicOpen 𝒜 x)).op
        (Proj.awayToSection 𝒜 x (Away.mk 𝒜 hx m a ha)) =
      ((Proj 𝒜).presheaf.map
        (homOfLE (inf_le_left : Proj.basicOpen 𝒜 x ⊓ Proj.basicOpen 𝒜 y ≤
          Proj.basicOpen 𝒜 x)).op
        (Proj.awayToSection 𝒜 x (Away.mk 𝒜 hx 1 y hy1))) ^ m *
      (Proj 𝒜).presheaf.map
        (homOfLE (inf_le_right : Proj.basicOpen 𝒜 x ⊓ Proj.basicOpen 𝒜 y ≤
          Proj.basicOpen 𝒜 y)).op
        (Proj.awayToSection 𝒜 y (Away.mk 𝒜 hy m a ha)) := by
  apply proj_section_ext R
  intro p
  have _ := p.val.isPrime
  have h1 : (((Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
      Proj.basicOpen 𝒜 x ⊓ Proj.basicOpen 𝒜 y ≤ Proj.basicOpen 𝒜 x)).op
      (Proj.awayToSection 𝒜 x (Away.mk 𝒜 hx m a ha))).val p).val =
      Localization.mk a ⟨x ^ m, fun h ↦ p.property.1 (p.val.isPrime.mem_of_pow_mem m h)⟩ := rfl
  have h2 : (((Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
      Proj.basicOpen 𝒜 x ⊓ Proj.basicOpen 𝒜 y ≤ Proj.basicOpen 𝒜 x)).op
      (Proj.awayToSection 𝒜 x (Away.mk 𝒜 hx 1 y hy1))).val p).val =
      Localization.mk y ⟨x ^ 1, fun h ↦ p.property.1 (p.val.isPrime.mem_of_pow_mem 1 h)⟩ := rfl
  have h3 : (((Proj 𝒜).presheaf.map (homOfLE (inf_le_right :
      Proj.basicOpen 𝒜 x ⊓ Proj.basicOpen 𝒜 y ≤ Proj.basicOpen 𝒜 y)).op
      (Proj.awayToSection 𝒜 y (Away.mk 𝒜 hy m a ha))).val p).val =
      Localization.mk a ⟨y ^ m, fun h ↦ p.property.2 (p.val.isPrime.mem_of_pow_mem m h)⟩ := rfl
  rw [proj_section_val_mul, proj_section_val_pow, h1, h2, h3, Localization.mk_pow,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, pow_one, Submonoid.coe_mul, SubmonoidClass.coe_pow]
  ring

/-- Transition identity on the chart overlap `D₊(Zᵢ) ⊓ D₊(Zⱼ)` for a homogeneous polynomial `p`
of degree `m`: `p|_{Xᵢ = 1} = (Xⱼ|_{Xᵢ = 1}) ^ m * p|_{Xⱼ = 1}`. -/
theorem presheaf_map_chartIso_dehomogenize_of_isHomogeneous {n m : ℕ}
    (i j : Fin (n + 1)) {p : MvPolynomial (Fin (n + 1)) R} (hp : p.IsHomogeneous m) :
    (projectiveSpace R n).presheaf.map
        (homOfLE (inf_le_left : projectiveSpaceBasicOpen R n i ⊓ projectiveSpaceBasicOpen R n j ≤
          projectiveSpaceBasicOpen R n i)).op
        ((projectiveSpaceChartCommRingIso R n i).hom (TauCeti.dehomogenize i p)) =
      ((projectiveSpace R n).presheaf.map
        (homOfLE (inf_le_left : projectiveSpaceBasicOpen R n i ⊓ projectiveSpaceBasicOpen R n j ≤
          projectiveSpaceBasicOpen R n i)).op
        ((projectiveSpaceChartCommRingIso R n i).hom
          (TauCeti.dehomogenize i (MvPolynomial.X j)))) ^ m *
      (projectiveSpace R n).presheaf.map
        (homOfLE (inf_le_right : projectiveSpaceBasicOpen R n i ⊓ projectiveSpaceBasicOpen R n j ≤
          projectiveSpaceBasicOpen R n j)).op
        ((projectiveSpaceChartCommRingIso R n j).hom (TauCeti.dehomogenize j p)) := by
  let I₀ := botHomIdeal R n
  have hp_mem : Ideal.Quotient.mk I₀.toIdeal p ∈ I₀.quotientGrading (m • 1) := by
    rw [smul_eq_mul, mul_one]
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
      ((MvPolynomial.mem_homogeneousSubmodule m p).mpr hp)
  have hmemj : Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.X j) ∈ I₀.quotientGrading (1 • 1) := by
    rw [one_smul]; exact I₀.mk_X_mem_quotientGrading j
  have hsec (r : Fin (n + 1)) {d : ℕ} (q : MvPolynomial (Fin (n + 1)) R)
      (hq : Ideal.Quotient.mk I₀.toIdeal q ∈ I₀.quotientGrading (d • 1)) :
      (projectiveSpaceChartCommRingIso R n r).hom (TauCeti.dehomogenize r q) =
        Proj.awayToSection I₀.quotientGrading (Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.X r))
          (Away.mk I₀.quotientGrading (I₀.mk_X_mem_quotientGrading r) d
            (Ideal.Quotient.mk I₀.toIdeal q) hq) := by
    rw [projectiveSpaceChartCommRingIso_hom_eq]
    have hsymm : (chartAwayEquivMvPolynomial R n r).symm (TauCeti.dehomogenize r q) =
        Away.mk I₀.quotientGrading (I₀.mk_X_mem_quotientGrading r) d
          (Ideal.Quotient.mk I₀.toIdeal q) hq :=
      (chartAwayEquivMvPolynomial R n r).injective <| by
        rw [AlgEquiv.apply_symm_apply, chartAwayEquivMvPolynomial_mk]
    change Proj.awayToSection I₀.quotientGrading _
      ((chartAwayEquivMvPolynomial R n r).symm (TauCeti.dehomogenize r q)) = _
    rw [hsymm]
  rw [hsec i p hp_mem, hsec j p hp_mem, hsec i (MvPolynomial.X j) hmemj]
  exact proj_awayToSection_overlap_eq R (I₀.mk_X_mem_quotientGrading i)
    (I₀.mk_X_mem_quotientGrading j) hmemj hp_mem

end StandardChartIdentifications

end AlgebraicGeometry
