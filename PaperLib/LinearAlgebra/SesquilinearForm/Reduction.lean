module

public import PaperLib.LinearAlgebra.BilinearForm.Adjoint
public import TauCeti.LinearAlgebra.SesquilinearForm.LaurentSpecialization
public import TauCeti.LinearAlgebra.SesquilinearForm.NumericalQuotient.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.SymplecticNormal

/-!
# Numerical Quotient Rank Duality, Sesquilinear Coisotropic Reduction, and Laurent Specialization

This module connects left and right numerical quotients of asymmetric sesquilinear pairings to
orthogonal codimension, Marsden--Weinstein--Meyer subquotient reduction of reflexive sesquilinear
maps, and specialization of $q$-sesquilinear forms over Laurent polynomial rings $R[T; T^{-1}]$.

## Main declarations

* `LinearMap.IsRefl.leftRadical_eq_rightRadical`,
  `LinearMap.IsRefl.nondegenerate_iff_separatingLeft_sesq`,
  `LinearMap.IsRefl.nondegenerate_iff_separatingRight_sesq`,
  `LinearMap.IsRefl.leftEquivRightNumericalQuotient`, `LinearMap.IsRefl.reflNumericalForm`,
  `LinearMap.IsRefl.numericalPairing_leftEquivRightNumericalQuotient`,
  `LinearMap.IsRefl.isRefl_reflNumericalForm`, `LinearMap.IsRefl.nondegenerate_reflNumericalForm`,
  `LinearMap.IsAlt.isAlt_reflNumericalForm`, `LinearMap.IsSymm.isSymm_reflNumericalForm`,
  `LinearMap.IsNonneg.isNonneg_reflNumericalForm`,
  `LinearMap.IsPosSemidef.isPosSemidef_reflNumericalForm`: reflexive radical equality, one-sided
  nondegeneracy equivalences for general sesquilinear maps, canonical left-to-right numerical
  quotient equivalence, and descended reflexive numerical quotient form.
* `LinearMap.nondegenerate_upperTriBilinFinTwo`, `LinearMap.leftRadical_upperTriBilinFinTwo`,
  `LinearMap.rightRadical_upperTriBilinFinTwo`, `LinearMap.not_isRefl_upperTriBilinFinTwo`,
  `LinearMap.exists_leftRadical_eq_rightRadical_and_not_isRefl`,
  `LinearMap.exists_leftRadical_eq_rightRadical_and_not_isRefl_rat`: sharpness counterexamples via
  `LinearMap.BilinForm.upperTriBilinFinTwo` on `Fin 2 → R` (`ℤ`, `ℚ`) showing
  `leftRadical B = rightRadical B` does not imply `B.IsRefl`.
* `TauCeti.finrank_leftNumericalQuotient_eq_finrank_rightNumericalQuotient`,
  `TauCeti.finrank_add_finrank_rightRadical_eq`: asymmetric numerical rank equality
  $\dim_K(L / \mathrm{rad}_L(b)) = \dim_K(M / \mathrm{rad}_R(b))$ and
  $\dim_K L + \dim_K \mathrm{rad}_R(b) = \dim_K M + \dim_K \mathrm{rad}_L(b)$, plus an asymmetric
  conjugate-linear witness on `(Fin 2 → ℂ) × (Fin 3 → ℂ)`.
* `Submodule.finrank_add_finrank_orthogonalBilin_sesq`,
  `Submodule.orthogonalBilin_flip_orthogonalBilin_sesq`,
  `LinearMap.IsRefl.orthogonalBilin_orthogonalBilin_sesq`: sesquilinear orthogonal codimension
  identity $\dim_K W + \dim_K W^\perp = \dim_K V$ and double-orthogonal involutions.
* `LinearMap.SesqReduced`, `LinearMap.sesqReducedMk`, `LinearMap.IsRefl.sesqReducedForm`,
  `LinearMap.IsRefl.nondegenerate_sesqReducedForm`,
  `LinearMap.finrank_sesqReduced_add_finrank_add_finrank_inf`,
  `LinearMap.finrank_sesqReduced_add_two_mul_finrank_of_isotropic`,
  `LinearMap.subsingleton_sesqReduced_iff_of_isotropic`,
  `LinearMap.eq_orthogonalBilin_iff_isotropic_and_two_mul_finrank`: Marsden--Weinstein--Meyer
  sesquilinear subquotient reduction $W^\perp / (W \cap W^\perp)$, nondegeneracy for arbitrary
  subspaces $W$, dimension formulas, Lagrangian characterization, and `Fin 2 → ℂ` witnesses.
* `LinearMap.map_mk_leftRadical_le_leftRadical_laurentSpecialize`,
  `LinearMap.map_mk_rightRadical_le_rightRadical_laurentSpecialize`,
  `LinearMap.laurentSpecializeLeftNumericalMap`, `LinearMap.laurentSpecializeRightNumericalMap`,
  `LinearMap.laurentSpecialize_swap_of_invert_eq`, `LinearMap.IsSymm.isSymm_laurentSpecialize`,
  `LinearMap.isSymm_laurentSpecialize_one_of_odd_shift`,
  `LinearMap.laurentSpecialize_neg_one_swap_of_odd_shift`: radical inclusions, surjective numerical
  quotient maps, and $q$-shifted parity symmetry under Laurent specialization, with `ℤ[T; T⁻¹]`
  witnesses.
-/

@[expose] public section

/-! ### Section 1: Reflexive Numerical Quotients, Sharpness, and Asymmetric Rank Equality -/

namespace LinearMap
section ReflexiveRadicals

variable {R S M Q : Type*} [CommSemiring R] [CommSemiring S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid Q] [Module S Q]
  {σ₁ σ₂ : R →+* S} {B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] Q}

/-- For a reflexive $(\sigma_1, \sigma_2)$-sesquilinear map $B$, its left and right radicals
coincide (`TauCeti.leftRadical B = TauCeti.rightRadical B`). -/
theorem IsRefl.leftRadical_eq_rightRadical (hB : B.IsRefl) :
    TauCeti.leftRadical B = TauCeti.rightRadical B := by ext x; simp [hB.eq_iff]

/-- For a reflexive $(\sigma_1, \sigma_2)$-sesquilinear map $B$, nondegeneracy is equivalent to
left-separation (`B.SeparatingLeft`). -/
theorem IsRefl.nondegenerate_iff_separatingLeft_sesq (hB : B.IsRefl) :
    B.Nondegenerate ↔ B.SeparatingLeft :=
  ⟨And.left, fun hL ↦ ⟨hL, fun y hy ↦ hL y fun x ↦ hB.eq_zero (hy x)⟩⟩

/-- For a reflexive $(\sigma_1, \sigma_2)$-sesquilinear map $B$, nondegeneracy is equivalent to
right-separation (`B.SeparatingRight`). -/
theorem IsRefl.nondegenerate_iff_separatingRight_sesq (hB : B.IsRefl) :
    B.Nondegenerate ↔ B.SeparatingRight :=
  ⟨And.right, fun hR ↦ ⟨fun x hx ↦ hR x fun y ↦ hB.eq_zero (hx y), hR⟩⟩

end ReflexiveRadicals
section ReflexiveQuotient

variable {R S M Q : Type*} [CommRing R] [CommRing S]
  [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module S Q]
  {σ₁ σ₂ : R →+* S} {B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] Q}

/-- For a reflexive $(\sigma_1, \sigma_2)$-sesquilinear map $B$, the identity map on $M$ descends
to an $R$-linear isomorphism `LeftNumericalQuotient B ≃ₗ[R] RightNumericalQuotient B`. -/
def IsRefl.leftEquivRightNumericalQuotient (hB : B.IsRefl) :
    TauCeti.LeftNumericalQuotient B ≃ₗ[R] TauCeti.RightNumericalQuotient B :=
  Submodule.quotEquivOfEq (TauCeti.leftRadical B) (TauCeti.rightRadical B)
    hB.leftRadical_eq_rightRadical

/-- Unfolding lemma for `IsRefl.leftEquivRightNumericalQuotient`. -/
theorem IsRefl.leftEquivRightNumericalQuotient_def (hB : B.IsRefl) :
    hB.leftEquivRightNumericalQuotient =
      Submodule.quotEquivOfEq (TauCeti.leftRadical B) (TauCeti.rightRadical B)
        hB.leftRadical_eq_rightRadical := rfl

/-- `IsRefl.leftEquivRightNumericalQuotient` sends the left quotient class of $x$ to its right
quotient class. -/
@[simp, grind =] theorem IsRefl.leftEquivRightNumericalQuotient_mk (hB : B.IsRefl) (x : M) :
    hB.leftEquivRightNumericalQuotient (TauCeti.leftNumericalQuotientMk B x) =
      TauCeti.rightNumericalQuotientMk B x := by
  rw [leftEquivRightNumericalQuotient_def, TauCeti.leftNumericalQuotientMk_apply,
    TauCeti.rightNumericalQuotientMk_apply, Submodule.quotEquivOfEq_mk]

/-- The inverse of `IsRefl.leftEquivRightNumericalQuotient` sends the right quotient class of $x$ to
its left quotient class. -/
@[simp, grind =] theorem IsRefl.leftEquivRightNumericalQuotient_symm_mk (hB : B.IsRefl) (x : M) :
    hB.leftEquivRightNumericalQuotient.symm (TauCeti.rightNumericalQuotientMk B x) =
      TauCeti.leftNumericalQuotientMk B x := by
  rw [LinearEquiv.symm_apply_eq, leftEquivRightNumericalQuotient_mk]

/-- The **reflexive numerical quotient form** $B_{\mathrm{num}}$ descended from a reflexive
$(\sigma_1, \sigma_2)$-sesquilinear map $B$ onto `TauCeti.LeftNumericalQuotient B`. -/
def IsRefl.reflNumericalForm (hB : B.IsRefl) :
    TauCeti.LeftNumericalQuotient B →ₛₗ[σ₁] TauCeti.LeftNumericalQuotient B →ₛₗ[σ₂] Q :=
  IsRefl.liftQ₂ B (TauCeti.leftRadical B) hB fun x hx ↦
    LinearMap.mem_ker.mpr <| LinearMap.ext <| (TauCeti.mem_leftRadical_iff B x).mp hx

/-- Unfolding lemma for `IsRefl.reflNumericalForm`. -/
theorem IsRefl.reflNumericalForm_def (hB : B.IsRefl) :
    hB.reflNumericalForm = IsRefl.liftQ₂ B (TauCeti.leftRadical B) hB (fun x hx ↦
      LinearMap.mem_ker.mpr <| LinearMap.ext <| (TauCeti.mem_leftRadical_iff B x).mp hx) := rfl

/-- Evaluation of `IsRefl.reflNumericalForm` on quotient classes equals `B x y`. -/
@[simp, grind =] theorem IsRefl.reflNumericalForm_mk (hB : B.IsRefl) (x y : M) :
    hB.reflNumericalForm (TauCeti.leftNumericalQuotientMk B x)
        (TauCeti.leftNumericalQuotientMk B y) = B x y := by
  rw [reflNumericalForm_def, TauCeti.leftNumericalQuotientMk_apply,
    TauCeti.leftNumericalQuotientMk_apply, LinearMap.liftQ₂_mk]

/-- Compatibility of `IsRefl.reflNumericalForm` with `TauCeti.numericalPairing` along
`IsRefl.leftEquivRightNumericalQuotient`. -/
theorem IsRefl.numericalPairing_leftEquivRightNumericalQuotient (hB : B.IsRefl)
    (u v : TauCeti.LeftNumericalQuotient B) :
    TauCeti.numericalPairing B u (hB.leftEquivRightNumericalQuotient v) =
      hB.reflNumericalForm u v := by
  obtain ⟨x, rfl⟩ := TauCeti.leftNumericalQuotientMk_surjective B u
  obtain ⟨y, rfl⟩ := TauCeti.leftNumericalQuotientMk_surjective B v; simp

/-- The reflexive numerical quotient form of a reflexive sesquilinear map is reflexive. -/
theorem IsRefl.isRefl_reflNumericalForm (hB : B.IsRefl) :
    hB.reflNumericalForm.IsRefl := fun u v huv ↦ by
  obtain ⟨x, rfl⟩ := TauCeti.leftNumericalQuotientMk_surjective B u
  obtain ⟨y, rfl⟩ := TauCeti.leftNumericalQuotientMk_surjective B v
  rw [reflNumericalForm_mk] at huv ⊢; exact hB x y huv

/-- The reflexive numerical quotient form of any reflexive sesquilinear map is nondegenerate. -/
theorem IsRefl.nondegenerate_reflNumericalForm (hB : B.IsRefl) :
    hB.reflNumericalForm.Nondegenerate := by
  refine ⟨fun u hu ↦ TauCeti.numericalPairing_separatingLeft B u fun w ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨w', rfl⟩ := hB.leftEquivRightNumericalQuotient.surjective w
    rw [numericalPairing_leftEquivRightNumericalQuotient]; exact hu w'
  · apply hB.leftEquivRightNumericalQuotient.injective; rw [map_zero]
    refine TauCeti.numericalPairing_separatingRight B _ fun u ↦ ?_
    rw [numericalPairing_leftEquivRightNumericalQuotient]; exact hv u

/-- If $B$ is alternating, its reflexive numerical quotient form is alternating. -/
theorem IsAlt.isAlt_reflNumericalForm (hB : B.IsAlt) :
    hB.isRefl.reflNumericalForm.IsAlt := fun u ↦ by
  obtain ⟨x, rfl⟩ := TauCeti.leftNumericalQuotientMk_surjective B u; simpa using hB x

end ReflexiveQuotient
section ScalarReflexiveQuotient

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If $B$ is $\sigma$-symmetric, its reflexive numerical quotient form is $\sigma$-symmetric. -/
theorem IsSymm.isSymm_reflNumericalForm {σ : R →+* R} {B : M →ₛₗ[σ] M →ₗ[R] R}
    (hB : B.IsSymm) : hB.isRefl.reflNumericalForm.IsSymm where
  eq u v := by
    obtain ⟨x, rfl⟩ := TauCeti.leftNumericalQuotientMk_surjective B u
    obtain ⟨y, rfl⟩ := TauCeti.leftNumericalQuotientMk_surjective B v; simpa using hB.eq x y

/-- If $B$ is reflexive and nonnegative, its reflexive numerical quotient form is nonnegative. -/
theorem IsNonneg.isNonneg_reflNumericalForm [LE R] {σ₁ σ₂ : R →+* R}
    {B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] R} (hB : B.IsRefl) (hnn : B.IsNonneg) :
    hB.reflNumericalForm.IsNonneg where
  nonneg u := by
    obtain ⟨x, rfl⟩ := TauCeti.leftNumericalQuotientMk_surjective B u; simpa using hnn.nonneg x

/-- If $B$ is positive semidefinite, its reflexive numerical quotient form is positive
semidefinite. -/
theorem IsPosSemidef.isPosSemidef_reflNumericalForm [LE R] {σ : R →+* R}
    {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsPosSemidef) :
    hB.isSymm.isRefl.reflNumericalForm.IsPosSemidef :=
  ⟨hB.isSymm.isSymm_reflNumericalForm, hB.isNonneg.isNonneg_reflNumericalForm hB.isSymm.isRefl⟩

end ScalarReflexiveQuotient
section RadicalSharpness

/-- Over any commutative ring $R$, `BilinForm.upperTriBilinFinTwo R` is nondegenerate (from its
perfect-pairing instance). -/
theorem nondegenerate_upperTriBilinFinTwo (R : Type*) [CommRing R] :
    (BilinForm.upperTriBilinFinTwo R).Nondegenerate :=
  (BilinForm.instIsPerfPairUpperTriBilinFinTwo (R := R)).nondegenerate

/-- The left radical of `BilinForm.upperTriBilinFinTwo R` on `Fin 2 → R` is trivial over any
commutative ring. -/
@[simp] theorem leftRadical_upperTriBilinFinTwo (R : Type*) [CommRing R] :
    TauCeti.leftRadical (BilinForm.upperTriBilinFinTwo R) = ⊥ :=
  (TauCeti.separatingLeft_iff_leftRadical_eq_bot _).mp (nondegenerate_upperTriBilinFinTwo R).1

/-- The right radical of `BilinForm.upperTriBilinFinTwo R` on `Fin 2 → R` is trivial over any
commutative ring. -/
@[simp] theorem rightRadical_upperTriBilinFinTwo (R : Type*) [CommRing R] :
    TauCeti.rightRadical (BilinForm.upperTriBilinFinTwo R) = ⊥ :=
  (TauCeti.separatingRight_iff_rightRadical_eq_bot _).mp (nondegenerate_upperTriBilinFinTwo R).2

/-- Over any nontrivial commutative ring $R$, `BilinForm.upperTriBilinFinTwo R` is not reflexive. -/
theorem not_isRefl_upperTriBilinFinTwo (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ (BilinForm.upperTriBilinFinTwo R).IsRefl := fun hrefl ↦ by
  have h10 : BilinForm.upperTriBilinFinTwo R ![1, 0] ![0, 1] = 0 :=
    hrefl ![0, 1] ![1, 0] (by simp)
  simp at h10

/-- **Radical equality does not imply reflexivity (`ℤ` witness)**: there exists a nondegenerate
`ℤ`-bilinear form on `Fin 2 → ℤ` whose left and right radicals coincide (`= ⊥`), yet which is not
reflexive. -/
theorem exists_leftRadical_eq_rightRadical_and_not_isRefl :
    ∃ B : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℤ,
      B.Nondegenerate ∧ TauCeti.leftRadical B = TauCeti.rightRadical B ∧ ¬ B.IsRefl :=
  ⟨BilinForm.upperTriBilinFinTwo ℤ, nondegenerate_upperTriBilinFinTwo ℤ,
    by rw [leftRadical_upperTriBilinFinTwo, rightRadical_upperTriBilinFinTwo],
    not_isRefl_upperTriBilinFinTwo ℤ⟩

/-- **Radical equality does not imply reflexivity (`ℚ` witness)**: there exists a nondegenerate
`ℚ`-bilinear form on `Fin 2 → ℚ` with `TauCeti.leftRadical B = TauCeti.rightRadical B` (`= ⊥`) and
`¬ B.IsRefl`. -/
theorem exists_leftRadical_eq_rightRadical_and_not_isRefl_rat :
    ∃ B : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ,
      B.Nondegenerate ∧ TauCeti.leftRadical B = TauCeti.rightRadical B ∧ ¬ B.IsRefl :=
  ⟨BilinForm.upperTriBilinFinTwo ℚ, nondegenerate_upperTriBilinFinTwo ℚ,
    by rw [leftRadical_upperTriBilinFinTwo, rightRadical_upperTriBilinFinTwo],
    not_isRefl_upperTriBilinFinTwo ℚ⟩

end RadicalSharpness
end LinearMap

namespace TauCeti

/-- **Asymmetric numerical rank equality**: for any $(\sigma, \mathrm{id}_K)$-sesquilinear pairing
$b \colon L \times M \to K$ between finite-dimensional vector spaces over a field $K$ with
automorphism $\sigma$, $\dim_K(L / \mathrm{rad}_L(b)) = \dim_K(M / \mathrm{rad}_R(b))$. -/
theorem finrank_leftNumericalQuotient_eq_finrank_rightNumericalQuotient
    {K L M : Type*} [Field K] {σ σ' : K →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommGroup L] [Module K L] [FiniteDimensional K L]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] (b : L →ₛₗ[σ] M →ₗ[K] K) :
    Module.finrank K (LeftNumericalQuotient b) = Module.finrank K (RightNumericalQuotient b) := by
  let eL := Module.finBasis K (LeftNumericalQuotient b)
  let eR := Module.finBasis K (RightNumericalQuotient b)
  let ψL : LeftNumericalQuotient b →ₗ[K] Fin (Module.finrank K (RightNumericalQuotient b)) → K :=
    { toFun u j := σ' (numericalPairing b u (eR j))
      map_add' u₁ u₂ := by ext j; simp
      map_smul' c u := by
        ext j
        change σ' (numericalPairing b (c • u) (eR j)) = c * σ' (numericalPairing b u (eR j))
        rw [LinearMap.map_smulₛₗ₂, smul_eq_mul, map_mul, RingHomInvPair.comp_apply_eq₂] }
  have hψL_inj : Function.Injective ψL := (injective_iff_map_eq_zero ψL).mpr fun u hu ↦ by
    have hpair : (numericalPairing b u : RightNumericalQuotient b →ₗ[K] K) = 0 :=
      eR.ext fun j ↦ by
        have hj : σ' (numericalPairing b u (eR j)) = 0 := congrFun hu j
        simpa using congrArg σ hj
    exact numericalPairing_separatingLeft b u fun v ↦ LinearMap.congr_fun hpair v
  let ψR : RightNumericalQuotient b →ₗ[K] Fin (Module.finrank K (LeftNumericalQuotient b)) → K :=
    LinearMap.pi fun i ↦ numericalPairing b (eL i)
  have hψR_inj : Function.Injective ψR := (injective_iff_map_eq_zero ψR).mpr fun v hv ↦ by
    refine numericalPairing_separatingRight b v fun u ↦ ?_
    obtain ⟨c, rfl⟩ := eL.repr.symm.surjective u
    rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      LinearMap.map_sum₂]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : numericalPairing b (eL i) v = 0 := congrFun hv i; simp [hi]
  exact le_antisymm (by simpa using LinearMap.finrank_le_finrank_of_injective hψL_inj)
    (by simpa using LinearMap.finrank_le_finrank_of_injective hψR_inj)

/-- **Radical-dimension balance** for any $(\sigma, \mathrm{id}_K)$-sesquilinear pairing
$b \colon L \times M \to K$ of finite-dimensional spaces over a field $K$ with automorphism
$\sigma$: $\dim_K L + \dim_K \mathrm{rad}_R(b) = \dim_K M + \dim_K \mathrm{rad}_L(b)$. -/
theorem finrank_add_finrank_rightRadical_eq
    {K L M : Type*} [Field K] {σ σ' : K →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommGroup L] [Module K L] [FiniteDimensional K L]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] (b : L →ₛₗ[σ] M →ₗ[K] K) :
    Module.finrank K L + Module.finrank K (rightRadical b) =
      Module.finrank K M + Module.finrank K (leftRadical b) := by
  have hL := Submodule.finrank_quotient_add_finrank (leftRadical b)
  have hR := Submodule.finrank_quotient_add_finrank (rightRadical b)
  have hQ := finrank_leftNumericalQuotient_eq_finrank_rightNumericalQuotient (σ' := σ') b
  change Module.finrank K (LeftNumericalQuotient b) + Module.finrank K (leftRadical b) =
    Module.finrank K L at hL
  change Module.finrank K (RightNumericalQuotient b) + Module.finrank K (rightRadical b) =
    Module.finrank K M at hR; omega

private def complexAsymRankOnePairing : (Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun x y ↦ star (x 0) * y 0)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, star_add]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, star_mul, starRingEnd_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)

private lemma finrank_ker_proj_zero {n : ℕ} :
    Module.finrank ℂ (LinearMap.ker (LinearMap.proj (R := ℂ)
      (φ := fun _ : Fin (n + 1) ↦ ℂ) 0)) = n := by
  have hsurj : Function.Surjective
      (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) ↦ ℂ) 0) :=
    fun z ↦ ⟨Fin.cons z 0, by simp⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) ↦ ℂ) 0)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at hrn; omega

/-- **Non-vacuity witness for asymmetric numerical rank equality**: there exists a conjugate-linear
pairing $b \colon \mathbb{C}^2 \times \mathbb{C}^3 \to \mathbb{C}$ between spaces of unequal
dimension ($2 \neq 3$) whose left and right radicals have distinct positive dimensions ($1 \neq 2$),
while both numerical quotients have equal positive dimension $1$. -/
theorem exists_asymmetric_complex_numericalQuotient_finrank_eq :
    ∃ b : (Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] ℂ,
      Module.finrank ℂ (Fin 2 → ℂ) ≠ Module.finrank ℂ (Fin 3 → ℂ) ∧
      Module.finrank ℂ (leftRadical b) = 1 ∧ Module.finrank ℂ (rightRadical b) = 2 ∧
      Module.finrank ℂ (LeftNumericalQuotient b) = 1 ∧
      Module.finrank ℂ (RightNumericalQuotient b) = 1 := by
  have hradL : leftRadical complexAsymRankOnePairing =
      LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0) := by
    ext x; simp only [mem_leftRadical_iff, LinearMap.mem_ker, LinearMap.proj_apply]
    refine ⟨fun hx ↦ ?_, fun hx0 y ↦ by change star (x 0) * y 0 = 0; rw [hx0, star_zero, zero_mul]⟩
    have h1 : star (x 0) * 1 = 0 := hx ![1, 0, 0]; exact star_eq_zero.mp (by simpa using h1)
  have hradR : rightRadical complexAsymRankOnePairing =
      LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 0) := by
    ext y; simp only [mem_rightRadical_iff, LinearMap.mem_ker, LinearMap.proj_apply]
    refine ⟨fun hy ↦ ?_, fun hy0 x ↦ by change star (x 0) * y 0 = 0; rw [hy0, mul_zero]⟩
    have h1 : star (1 : ℂ) * y 0 = 0 := hy ![1, 0]; simpa using h1
  have hdimL : Module.finrank ℂ (leftRadical complexAsymRankOnePairing) = 1 :=
    hradL ▸ finrank_ker_proj_zero
  have hdimR : Module.finrank ℂ (rightRadical complexAsymRankOnePairing) = 2 :=
    hradR ▸ finrank_ker_proj_zero
  have hQL : Module.finrank ℂ (LeftNumericalQuotient complexAsymRankOnePairing) = 1 := by
    have hL := Submodule.finrank_quotient_add_finrank (leftRadical complexAsymRankOnePairing)
    change Module.finrank ℂ (LeftNumericalQuotient complexAsymRankOnePairing) +
      Module.finrank ℂ (leftRadical complexAsymRankOnePairing) =
      Module.finrank ℂ (Fin 2 → ℂ) at hL
    rw [hdimL, Module.finrank_fin_fun] at hL; omega
  exact ⟨complexAsymRankOnePairing, by simp, hdimL, hdimR, hQL,
    (finrank_leftNumericalQuotient_eq_finrank_rightNumericalQuotient (σ' := starRingEnd ℂ)
      complexAsymRankOnePairing).symm.trans hQL⟩

end TauCeti

/-! ### Section 2: Sesquilinear Orthogonal Involution and Coisotropic Subquotient Reduction -/

namespace Submodule

/-- **Sesquilinear orthogonal codimension identity**: for a nondegenerate $\sigma$-sesquilinear
form $B \colon V \times V \to K$ on a finite-dimensional vector space $V$ over a field $K$ with
automorphism $\sigma$, $\dim_K W + \dim_K W^\perp = \dim_K V$ for every subspace $W \le V$. -/
theorem finrank_add_finrank_orthogonalBilin_sesq
    {K V : Type*} [Field K] {σ σ' : K →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : V →ₛₗ[σ] V →ₗ[K] K} (hB : B.Nondegenerate) (W : Submodule K V) :
    Module.finrank K W + Module.finrank K (W.orthogonalBilin B) = Module.finrank K V := by
  let BW : W →ₛₗ[σ] V →ₗ[K] K := B.comp W.subtype
  have hleft : TauCeti.leftRadical BW = ⊥ := by
    rw [eq_bot_iff]; intro w hw; rw [Submodule.mem_bot]
    exact Subtype.ext (hB.1 w.val fun v ↦ (TauCeti.mem_leftRadical_iff BW w).mp hw v)
  have hright : TauCeti.rightRadical BW = W.orthogonalBilin B := by ext v; simp [BW]
  have hdim := TauCeti.finrank_add_finrank_rightRadical_eq (σ' := σ') BW
  rwa [hleft, hright, finrank_bot, add_zero] at hdim

/-- **Asymmetric sesquilinear double-orthogonal involution**: for a nondegenerate
$\sigma$-sesquilinear form $B \colon V \times V \to K$ on a finite-dimensional vector space $V$
over a field $K$ with automorphism $\sigma$,
$(W^\perp)^{\perp_{B^{\mathrm{flip}}}} = W$ for every subspace $W \le V$. -/
@[simp] theorem orthogonalBilin_flip_orthogonalBilin_sesq
    {K V : Type*} [Field K] {σ σ' : K →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : V →ₛₗ[σ] V →ₗ[K] K} (hB : B.Nondegenerate) (W : Submodule K V) :
    (W.orthogonalBilin B).orthogonalBilin B.flip = W := by
  let BU : V →ₛₗ[σ] W.orthogonalBilin B →ₗ[K] K := B.compl₂ (W.orthogonalBilin B).subtype
  have hright : TauCeti.rightRadical BU = ⊥ := by
    rw [eq_bot_iff]; intro u hu; rw [Submodule.mem_bot]
    exact Subtype.ext (hB.2 u.val fun v ↦ (TauCeti.mem_rightRadical_iff BU u).mp hu v)
  have hleft : TauCeti.leftRadical BU = (W.orthogonalBilin B).orthogonalBilin B.flip := by
    ext x; simp [BU]
  have hdim := TauCeti.finrank_add_finrank_rightRadical_eq (σ' := σ') BU
  rw [hright, hleft, finrank_bot, add_zero] at hdim
  have horth := finrank_add_finrank_orthogonalBilin_sesq (σ' := σ') hB W
  exact (eq_of_le_of_finrank_eq le_orthogonalBilin_flip_orthogonalBilin (by omega)).symm

end Submodule

namespace LinearMap

/-- **Reflexive sesquilinear double-orthogonal involution**: for a reflexive nondegenerate
$\sigma$-sesquilinear form $B \colon V \times V \to K$ on a finite-dimensional vector space $V$
over a field $K$ with automorphism $\sigma$, $(W^\perp)^\perp = W$ for every subspace $W \le V$. -/
theorem IsRefl.orthogonalBilin_orthogonalBilin_sesq
    {K V : Type*} [Field K] {σ σ' : K →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : V →ₛₗ[σ] V →ₗ[K] K} (hrefl : B.IsRefl) (hB : B.Nondegenerate) (W : Submodule K V) :
    (W.orthogonalBilin B).orthogonalBilin B = W := by
  have heq : (W.orthogonalBilin B).orthogonalBilin B =
      (W.orthogonalBilin B).orthogonalBilin B.flip := by ext x; simp [hrefl.eq_iff]
  rw [heq, Submodule.orthogonalBilin_flip_orthogonalBilin_sesq (σ' := σ') hB W]

section SesqReducedCommRing

variable {R S M Q : Type*} [CommRing R] [CommRing S]
  [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module S Q] {σ₁ σ₂ : R →+* S}

/-- The **sesquilinear reduced space** $\mathrm{Red}_B(W) := W^\perp / (W \cap W^\perp)$ of a
submodule $W \le M$ with respect to a $(\sigma_1, \sigma_2)$-sesquilinear map $B$, extending
`LinearMap.SymplecticNormal` from bilinear to general sesquilinear maps. -/
abbrev SesqReduced (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] Q) (W : Submodule R M) : Type _ :=
  W.orthogonalBilin B ⧸ W.comap (W.orthogonalBilin B).subtype

/-- The canonical $R$-linear quotient projection $W^\perp \to \mathrm{Red}_B(W)$. -/
def sesqReducedMk (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] Q) (W : Submodule R M) :
    W.orthogonalBilin B →ₗ[R] SesqReduced B W := (W.comap (W.orthogonalBilin B).subtype).mkQ

/-- Unfolding lemma for `sesqReducedMk`. -/
theorem sesqReducedMk_def (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] Q) (W : Submodule R M) :
    sesqReducedMk B W = (W.comap (W.orthogonalBilin B).subtype).mkQ := rfl

/-- Evaluation of `sesqReducedMk B W` sends $u \in W^\perp$ to its quotient class. -/
theorem sesqReducedMk_apply (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] Q) (W : Submodule R M)
    (u : W.orthogonalBilin B) : sesqReducedMk B W u = Submodule.Quotient.mk u := rfl

/-- The canonical quotient projection `sesqReducedMk B W` is surjective. -/
theorem sesqReducedMk_surjective (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] Q) (W : Submodule R M) :
    Function.Surjective (sesqReducedMk B W) := Submodule.mkQ_surjective _

/-- A vector `u : W.orthogonalBilin B` vanishes in `SesqReduced B W` if and only if
`(u : M) ∈ W`. -/
@[simp, grind =] theorem sesqReducedMk_eq_zero_iff {B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] Q} {W : Submodule R M}
    (u : W.orthogonalBilin B) : sesqReducedMk B W u = 0 ↔ (u : M) ∈ W := by
  rw [sesqReducedMk_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.coe_subtype]

/-- The **sesquilinear reduced form** $B_{\mathrm{red}, W}([u], [v]) := B(u, v)$ descended from a
reflexive $(\sigma_1, \sigma_2)$-sesquilinear map $B$ onto `LinearMap.SesqReduced B W`. -/
def IsRefl.sesqReducedForm {B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] Q} (hB : B.IsRefl) (W : Submodule R M) :
    SesqReduced B W →ₛₗ[σ₁] SesqReduced B W →ₛₗ[σ₂] Q :=
  IsRefl.liftQ₂ (B.domRestrict₁₂ (W.orthogonalBilin B) (W.orthogonalBilin B))
    (W.comap (W.orthogonalBilin B).subtype) (hB.domRestrict (W.orthogonalBilin B))
    (fun w hw ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun u ↦ u.property w hw)

/-- Unfolding lemma for `IsRefl.sesqReducedForm`. -/
theorem IsRefl.sesqReducedForm_def {B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] Q} (hB : B.IsRefl)
    (W : Submodule R M) :
    hB.sesqReducedForm W =
      IsRefl.liftQ₂ (B.domRestrict₁₂ (W.orthogonalBilin B) (W.orthogonalBilin B))
        (W.comap (W.orthogonalBilin B).subtype) (hB.domRestrict (W.orthogonalBilin B))
        (fun w hw ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun u ↦ u.property w hw) := rfl

/-- Evaluation of `IsRefl.sesqReducedForm` on `Submodule.Quotient.mk` representatives equals
`B u v`. -/
@[simp, grind =] theorem IsRefl.sesqReducedForm_mk {B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] Q} (hB : B.IsRefl)
    (W : Submodule R M) (u v : W.orthogonalBilin B) :
    hB.sesqReducedForm W (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) = B u v := rfl

/-- Evaluation of `IsRefl.sesqReducedForm` on `sesqReducedMk` classes equals `B u v`. -/
@[simp, grind =] theorem IsRefl.sesqReducedForm_sesqReducedMk {B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] Q}
    (hB : B.IsRefl) (W : Submodule R M) (u v : W.orthogonalBilin B) :
    hB.sesqReducedForm W (sesqReducedMk B W u) (sesqReducedMk B W v) = B u v := rfl

/-- The sesquilinear reduced form of a reflexive sesquilinear map is reflexive. -/
theorem IsRefl.isRefl_sesqReducedForm {B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] Q} (hB : B.IsRefl)
    (W : Submodule R M) : (hB.sesqReducedForm W).IsRefl := fun x y hxy ↦ by
  induction x using Submodule.Quotient.induction_on with
  | H u => induction y using Submodule.Quotient.induction_on with | H v => exact hB u v hxy

/-- The sesquilinear reduced form of an alternating sesquilinear map is alternating. -/
theorem IsAlt.isAlt_sesqReducedForm {B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] Q} (hB : B.IsAlt)
    (W : Submodule R M) : (hB.isRefl.sesqReducedForm W).IsAlt := fun x ↦ by
  induction x using Submodule.Quotient.induction_on with | H u => simpa using hB u

end SesqReducedCommRing

/-- When $\sigma_1 = \sigma_2 = \mathrm{id}_R$, `LinearMap.SesqReduced` coincides definitionally
with `LinearMap.SymplecticNormal`. -/
theorem sesqReduced_eq_symplecticNormal {R M Q : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]
    (B : M →ₗ[R] M →ₗ[R] Q) (W : Submodule R M) : SesqReduced B W = SymplecticNormal B W := rfl

/-- The sesquilinear reduced form of a $\sigma$-symmetric form is $\sigma$-symmetric. -/
theorem IsSymm.isSymm_sesqReducedForm {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {σ : R →+* R} {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsSymm) (W : Submodule R M) :
    (hB.isRefl.sesqReducedForm W).IsSymm where
  eq x y := by
    induction x using Submodule.Quotient.induction_on with
    | H u => induction y using Submodule.Quotient.induction_on with | H v => simpa using hB.eq u v

private def infSubtypeEquivComap {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (W U : Submodule R M) : ↥(W ⊓ U) ≃ₗ[R] W.comap U.subtype :=
  (Submodule.comapSubtypeEquivOfLe (inf_le_right : W ⊓ U ≤ U)).symm.trans
    (LinearEquiv.ofEq ((W ⊓ U).comap U.subtype) (W.comap U.subtype) (by
      ext x; exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, x.property⟩⟩))

/-- **Nondegeneracy of Marsden--Weinstein--Meyer sesquilinear reduction**: for any reflexive
nondegenerate $\sigma$-sesquilinear form $B \colon V \times V \to K$ on a finite-dimensional
vector space $V$ over a field $K$ with automorphism $\sigma$, and *every* subspace $W \le V$,
the reduced form `hB.sesqReducedForm W` on $W^\perp / (W \cap W^\perp)$ is nondegenerate. -/
theorem IsRefl.nondegenerate_sesqReducedForm
    {K V : Type*} [Field K] {σ σ' : K →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : V →ₛₗ[σ] V →ₗ[K] K} (hB : B.IsRefl) (hnd : B.Nondegenerate) (W : Submodule K V) :
    (hB.sesqReducedForm W).Nondegenerate := by
  refine (hB.isRefl_sesqReducedForm W).nondegenerate_iff_separatingLeft_sesq.mpr fun x hx ↦ ?_
  induction x using Submodule.Quotient.induction_on with
  | H u =>
    have hu : (u : V) ∈ (W.orthogonalBilin B).orthogonalBilin B := fun v hv ↦
      hB u v (by simpa using hx (Submodule.Quotient.mk ⟨v, hv⟩))
    rw [hB.orthogonalBilin_orthogonalBilin_sesq (σ' := σ') hnd W] at hu; simpa using hu

/-- **General dimension formula for sesquilinear subquotient reduction**: for any nondegenerate
$\sigma$-sesquilinear form $B \colon V \times V \to K$ on finite-dimensional $V$ over a field $K$
with automorphism $\sigma$ and any subspace $W \le V$,
$\dim_K \mathrm{Red}_B(W) + \dim_K W + \dim_K(W \cap W^\perp) = \dim_K V$. -/
theorem finrank_sesqReduced_add_finrank_add_finrank_inf
    {K V : Type*} [Field K] {σ σ' : K →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : V →ₛₗ[σ] V →ₗ[K] K} (hB : B.Nondegenerate) (W : Submodule K V) :
    Module.finrank K (SesqReduced B W) + Module.finrank K W +
        Module.finrank K ↥(W ⊓ W.orthogonalBilin B) = Module.finrank K V := by
  have hquot : Module.finrank K (SesqReduced B W) +
      Module.finrank K (W.comap (W.orthogonalBilin B).subtype) =
      Module.finrank K (W.orthogonalBilin B) := Submodule.finrank_quotient_add_finrank _
  have hinf := LinearEquiv.finrank_eq (infSubtypeEquivComap W (W.orthogonalBilin B))
  have horth := Submodule.finrank_add_finrank_orthogonalBilin_sesq (σ' := σ') hB W; omega

/-- **Isotropic dimension formula for sesquilinear reduction**: if $W \le W^\perp$ is isotropic
for a nondegenerate $\sigma$-sesquilinear form $B$ on finite-dimensional $V$, then
$\dim_K \mathrm{Red}_B(W) + 2 \dim_K W = \dim_K V$. -/
theorem finrank_sesqReduced_add_two_mul_finrank_of_isotropic
    {K V : Type*} [Field K] {σ σ' : K →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : V →ₛₗ[σ] V →ₗ[K] K} (hB : B.Nondegenerate) {W : Submodule K V}
    (hW : W ≤ W.orthogonalBilin B) :
    Module.finrank K (SesqReduced B W) + 2 * Module.finrank K W = Module.finrank K V := by
  have hgen := finrank_sesqReduced_add_finrank_add_finrank_inf (σ' := σ') hB W
  rw [inf_eq_left.mpr hW] at hgen; omega

/-- For an isotropic subspace $W \le W^\perp$ under a nondegenerate $\sigma$-sesquilinear form $B$,
`SesqReduced B W` is subsingleton if and only if $2 \dim_K W = \dim_K V$. -/
theorem subsingleton_sesqReduced_iff_of_isotropic
    {K V : Type*} [Field K] {σ σ' : K →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : V →ₛₗ[σ] V →ₗ[K] K} (hB : B.Nondegenerate) {W : Submodule K V}
    (hW : W ≤ W.orthogonalBilin B) :
    Subsingleton (SesqReduced B W) ↔ 2 * Module.finrank K W = Module.finrank K V := by
  rw [← Module.finrank_zero_iff (R := K),
    ← finrank_sesqReduced_add_two_mul_finrank_of_isotropic (σ' := σ') hB hW]; omega

/-- **Lagrangian dimension characterization**: for any nondegenerate $\sigma$-sesquilinear form $B$
on finite-dimensional $V$ over a field $K$ with automorphism $\sigma$, a subspace $W \le V$ is
Lagrangian ($W = W^\perp$) if and only if $W \le W^\perp$ and $2 \dim_K W = \dim_K V$. -/
theorem eq_orthogonalBilin_iff_isotropic_and_two_mul_finrank
    {K V : Type*} [Field K] {σ σ' : K →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : V →ₛₗ[σ] V →ₗ[K] K} (hB : B.Nondegenerate) (W : Submodule K V) :
    W = W.orthogonalBilin B ↔
      W ≤ W.orthogonalBilin B ∧ 2 * Module.finrank K W = Module.finrank K V := by
  have horth := Submodule.finrank_add_finrank_orthogonalBilin_sesq (σ' := σ') hB W
  exact ⟨fun h ↦ ⟨h.le, by rw [← h] at horth; omega⟩,
    fun ⟨hW, hdim⟩ ↦ Submodule.eq_of_le_of_finrank_eq hW (by omega)⟩

section ComplexHermitianReductionWitness

private def complexHyperbolicHermitian : (Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun x y ↦ star (x 0) * y 1 + star (x 1) * y 0)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, star_add]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, star_mul, starRingEnd_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)

private lemma isSymm_complexHyperbolicHermitian : complexHyperbolicHermitian.IsSymm where
  eq x y := by
    change star (star (x 0) * y 1 + star (x 1) * y 0) = star (y 0) * x 1 + star (y 1) * x 0
    rw [star_add, star_mul, star_mul, star_star, star_star, add_comm]

private lemma nondegenerate_complexHyperbolicHermitian :
    complexHyperbolicHermitian.Nondegenerate :=
  isSymm_complexHyperbolicHermitian.isRefl.nondegenerate_iff_separatingLeft_sesq.mpr fun x hx ↦ by
    have h0 : star (x 0) = 0 := by simpa [complexHyperbolicHermitian] using hx ![0, 1]
    have h1 : star (x 1) = 0 := by simpa [complexHyperbolicHermitian] using hx ![1, 0]
    ext i; fin_cases i
    · exact star_eq_zero.mp h0
    · exact star_eq_zero.mp h1

/-- **Non-vacuity and non-tautology witness on `Fin 2 → ℂ`**: the split Hermitian form on
`Fin 2 → ℂ` is $\sigma$-symmetric and nondegenerate, admits a nonzero Lagrangian line
$W_1 = \mathbb{C}(1, 0)$ with subsingleton `SesqReduced B W₁`, and admits an anisotropic
non-Lagrangian line $W_2 = \mathbb{C}(1, 1)$ whose reduced space `SesqReduced B W₂` has positive
dimension $1$ with nondegenerate reduced form. -/
theorem exists_complex_hermitian_lagrangian_and_nonlagrangian_reduction :
    ∃ (B : (Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
      (hB : B.IsSymm) (W₁ W₂ : Submodule ℂ (Fin 2 → ℂ)),
      B.Nondegenerate ∧ W₁ ≠ ⊥ ∧ W₁ = W₁.orthogonalBilin B ∧ Subsingleton (SesqReduced B W₁) ∧
      W₂ ≠ ⊥ ∧ ¬ (W₂ ≤ W₂.orthogonalBilin B) ∧ Module.finrank ℂ (SesqReduced B W₂) = 1 ∧
      (hB.isRefl.sesqReducedForm W₂).Nondegenerate := by
  let e₀ : Fin 2 → ℂ := ![1, 0]
  let v₁ : Fin 2 → ℂ := ![1, 1]
  let W₁ : Submodule ℂ (Fin 2 → ℂ) := ℂ ∙ e₀
  let W₂ : Submodule ℂ (Fin 2 → ℂ) := ℂ ∙ v₁
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun h 0
  have hv₁_ne : v₁ ≠ 0 := fun h ↦ by simpa [v₁] using congrFun h 0
  have hW₁_iso : W₁ ≤ W₁.orthogonalBilin complexHyperbolicHermitian := by
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonalBilin]
    intro x hx; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp [complexHyperbolicHermitian, e₀]
  have hW₁_dim : 2 * Module.finrank ℂ W₁ = Module.finrank ℂ (Fin 2 → ℂ) := by
    rw [finrank_span_singleton he₀_ne, Module.finrank_fin_fun]
  have hv₁_self : complexHyperbolicHermitian v₁ v₁ ≠ 0 := by
    change star (1 : ℂ) * 1 + star (1 : ℂ) * 1 ≠ 0; norm_num
  have hW₂_red_dim : Module.finrank ℂ (SesqReduced complexHyperbolicHermitian W₂) = 1 := by
    have hgen := finrank_sesqReduced_add_finrank_add_finrank_inf (σ' := starRingEnd ℂ)
      nondegenerate_complexHyperbolicHermitian W₂
    rw [span_singleton_inf_orthogonal_eq_bot complexHyperbolicHermitian v₁ hv₁_self, finrank_bot,
      finrank_span_singleton hv₁_ne, Module.finrank_fin_fun] at hgen; omega
  exact ⟨complexHyperbolicHermitian, isSymm_complexHyperbolicHermitian, W₁, W₂,
    nondegenerate_complexHyperbolicHermitian, Submodule.span_singleton_eq_bot.not.mpr he₀_ne,
    (eq_orthogonalBilin_iff_isotropic_and_two_mul_finrank (σ' := starRingEnd ℂ)
      nondegenerate_complexHyperbolicHermitian W₁).mpr ⟨hW₁_iso, hW₁_dim⟩,
    (subsingleton_sesqReduced_iff_of_isotropic (σ' := starRingEnd ℂ)
      nondegenerate_complexHyperbolicHermitian hW₁_iso).mpr hW₁_dim,
    Submodule.span_singleton_eq_bot.not.mpr hv₁_ne,
    fun h ↦ hv₁_self (h (Submodule.mem_span_singleton_self v₁) v₁
      (Submodule.mem_span_singleton_self v₁)), hW₂_red_dim,
    isSymm_complexHyperbolicHermitian.isRefl.nondegenerate_sesqReducedForm (σ' := starRingEnd ℂ)
      nondegenerate_complexHyperbolicHermitian W₂⟩

end ComplexHermitianReductionWitness
end LinearMap

/-! ### Section 3: Laurent Specialization Radicals, Numerical Maps, and Parity Symmetry -/

namespace LinearMap
open LaurentPolynomial TauCeti TauCeti.LaurentSpecialization
section LaurentRadicalsAndQuotients

variable {R : Type*} [CommRing R] {ε₁ ε₂ : Rˣ}
  {N₁ N₂ : Type*} [AddCommGroup N₁] [Module R[T;T⁻¹] N₁] [Module R N₁]
  [IsScalarTower R R[T;T⁻¹] N₁] [AddCommGroup N₂] [Module R[T;T⁻¹] N₂] [Module R N₂]
  [IsScalarTower R R[T;T⁻¹] N₂]

/-- The specialization map `LaurentSpecialization.mk ε₁` pulls back the left radical of
`b.laurentSpecialize hε` to a submodule containing `(TauCeti.leftRadical b).restrictScalars R`. -/
theorem leftRadical_restrictScalars_le_comap_laurentSpecialize
    (b : N₁ →ₛₗ[(invert (R := R)).toRingEquiv.toRingHom] N₂ →ₗ[R[T;T⁻¹]] R[T;T⁻¹])
    (hε : ε₁⁻¹ = ε₂) :
    (TauCeti.leftRadical b).restrictScalars R ≤
      (TauCeti.leftRadical (b.laurentSpecialize hε)).comap
        ((LaurentSpecialization.mk ε₁).restrictScalars R) := fun x hx ↦ by
  rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, TauCeti.mem_leftRadical_iff]
  intro v; obtain ⟨y, rfl⟩ := LaurentSpecialization.mk_surjective ε₂ v
  rw [laurentSpecialize_mk_mk, (TauCeti.mem_leftRadical_iff b x).mp hx y, map_zero]

/-- The specialization map `LaurentSpecialization.mk ε₂` pulls back the right radical of
`b.laurentSpecialize hε` to a submodule containing `(TauCeti.rightRadical b).restrictScalars R`. -/
theorem rightRadical_restrictScalars_le_comap_laurentSpecialize
    (b : N₁ →ₛₗ[(invert (R := R)).toRingEquiv.toRingHom] N₂ →ₗ[R[T;T⁻¹]] R[T;T⁻¹])
    (hε : ε₁⁻¹ = ε₂) :
    (TauCeti.rightRadical b).restrictScalars R ≤
      (TauCeti.rightRadical (b.laurentSpecialize hε)).comap
        ((LaurentSpecialization.mk ε₂).restrictScalars R) := fun y hy ↦ by
  rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, TauCeti.mem_rightRadical_iff]
  intro u; obtain ⟨x, rfl⟩ := LaurentSpecialization.mk_surjective ε₁ u
  rw [laurentSpecialize_mk_mk, (TauCeti.mem_rightRadical_iff b y).mp hy x, map_zero]

/-- **Left radical inclusion under Laurent specialization**: `LaurentSpecialization.mk ε₁` carries
`TauCeti.leftRadical b` into `TauCeti.leftRadical (b.laurentSpecialize hε)`. -/
theorem map_mk_leftRadical_le_leftRadical_laurentSpecialize
    (b : N₁ →ₛₗ[(invert (R := R)).toRingEquiv.toRingHom] N₂ →ₗ[R[T;T⁻¹]] R[T;T⁻¹])
    (hε : ε₁⁻¹ = ε₂) :
    ((TauCeti.leftRadical b).restrictScalars R).map
        ((LaurentSpecialization.mk ε₁).restrictScalars R) ≤
      TauCeti.leftRadical (b.laurentSpecialize hε) :=
  Submodule.map_le_iff_le_comap.mpr (leftRadical_restrictScalars_le_comap_laurentSpecialize b hε)

/-- **Right radical inclusion under Laurent specialization**: `LaurentSpecialization.mk ε₂` carries
`TauCeti.rightRadical b` into `TauCeti.rightRadical (b.laurentSpecialize hε)`. -/
theorem map_mk_rightRadical_le_rightRadical_laurentSpecialize
    (b : N₁ →ₛₗ[(invert (R := R)).toRingEquiv.toRingHom] N₂ →ₗ[R[T;T⁻¹]] R[T;T⁻¹])
    (hε : ε₁⁻¹ = ε₂) :
    ((TauCeti.rightRadical b).restrictScalars R).map
        ((LaurentSpecialization.mk ε₂).restrictScalars R) ≤
      TauCeti.rightRadical (b.laurentSpecialize hε) :=
  Submodule.map_le_iff_le_comap.mpr (rightRadical_restrictScalars_le_comap_laurentSpecialize b hε)

/-- The canonical $R$-linear comparison map from `TauCeti.LeftNumericalQuotient b` to
`TauCeti.LeftNumericalQuotient (b.laurentSpecialize hε)` induced by
`LaurentSpecialization.mk ε₁`. -/
noncomputable def laurentSpecializeLeftNumericalMap
    (b : N₁ →ₛₗ[(invert (R := R)).toRingEquiv.toRingHom] N₂ →ₗ[R[T;T⁻¹]] R[T;T⁻¹])
    (hε : ε₁⁻¹ = ε₂) :
    TauCeti.LeftNumericalQuotient b →ₗ[R]
      TauCeti.LeftNumericalQuotient (b.laurentSpecialize hε) :=
  (((TauCeti.leftRadical b).restrictScalars R).mapQ
    (TauCeti.leftRadical (b.laurentSpecialize hε))
    ((LaurentSpecialization.mk ε₁).restrictScalars R)
    (leftRadical_restrictScalars_le_comap_laurentSpecialize b hε)).comp
    (Submodule.Quotient.restrictScalarsEquiv R (TauCeti.leftRadical b)).symm.toLinearMap

/-- Unfolding lemma for `laurentSpecializeLeftNumericalMap`. -/
theorem laurentSpecializeLeftNumericalMap_def
    (b : N₁ →ₛₗ[(invert (R := R)).toRingEquiv.toRingHom] N₂ →ₗ[R[T;T⁻¹]] R[T;T⁻¹])
    (hε : ε₁⁻¹ = ε₂) :
    b.laurentSpecializeLeftNumericalMap hε =
      (((TauCeti.leftRadical b).restrictScalars R).mapQ
        (TauCeti.leftRadical (b.laurentSpecialize hε))
        ((LaurentSpecialization.mk ε₁).restrictScalars R)
        (leftRadical_restrictScalars_le_comap_laurentSpecialize b hε)).comp
        (Submodule.Quotient.restrictScalarsEquiv R (TauCeti.leftRadical b)).symm.toLinearMap := rfl

/-- `laurentSpecializeLeftNumericalMap` maps the left numerical quotient class of $x$ to the left
numerical quotient class of `LaurentSpecialization.mk ε₁ x`. -/
@[simp, grind =] theorem laurentSpecializeLeftNumericalMap_mk
    (b : N₁ →ₛₗ[(invert (R := R)).toRingEquiv.toRingHom] N₂ →ₗ[R[T;T⁻¹]] R[T;T⁻¹])
    (hε : ε₁⁻¹ = ε₂) (x : N₁) :
    b.laurentSpecializeLeftNumericalMap hε (TauCeti.leftNumericalQuotientMk b x) =
      TauCeti.leftNumericalQuotientMk (b.laurentSpecialize hε)
        (LaurentSpecialization.mk ε₁ x) := by
  rw [laurentSpecializeLeftNumericalMap_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TauCeti.leftNumericalQuotientMk_apply, Submodule.Quotient.restrictScalarsEquiv_symm_mk,
    Submodule.mapQ_apply, LinearMap.restrictScalars_apply, TauCeti.leftNumericalQuotientMk_apply]

/-- The comparison map `laurentSpecializeLeftNumericalMap` on left numerical quotients is
surjective. -/
theorem laurentSpecializeLeftNumericalMap_surjective
    (b : N₁ →ₛₗ[(invert (R := R)).toRingEquiv.toRingHom] N₂ →ₗ[R[T;T⁻¹]] R[T;T⁻¹])
    (hε : ε₁⁻¹ = ε₂) :
    Function.Surjective (b.laurentSpecializeLeftNumericalMap hε) := fun q ↦ by
  obtain ⟨u, rfl⟩ := TauCeti.leftNumericalQuotientMk_surjective (b.laurentSpecialize hε) q
  obtain ⟨x, rfl⟩ := LaurentSpecialization.mk_surjective ε₁ u
  exact ⟨TauCeti.leftNumericalQuotientMk b x, b.laurentSpecializeLeftNumericalMap_mk hε x⟩

/-- The canonical $R$-linear comparison map from `TauCeti.RightNumericalQuotient b` to
`TauCeti.RightNumericalQuotient (b.laurentSpecialize hε)` induced by
`LaurentSpecialization.mk ε₂`. -/
noncomputable def laurentSpecializeRightNumericalMap
    (b : N₁ →ₛₗ[(invert (R := R)).toRingEquiv.toRingHom] N₂ →ₗ[R[T;T⁻¹]] R[T;T⁻¹])
    (hε : ε₁⁻¹ = ε₂) :
    TauCeti.RightNumericalQuotient b →ₗ[R]
      TauCeti.RightNumericalQuotient (b.laurentSpecialize hε) :=
  (((TauCeti.rightRadical b).restrictScalars R).mapQ
    (TauCeti.rightRadical (b.laurentSpecialize hε))
    ((LaurentSpecialization.mk ε₂).restrictScalars R)
    (rightRadical_restrictScalars_le_comap_laurentSpecialize b hε)).comp
    (Submodule.Quotient.restrictScalarsEquiv R (TauCeti.rightRadical b)).symm.toLinearMap

/-- Unfolding lemma for `laurentSpecializeRightNumericalMap`. -/
theorem laurentSpecializeRightNumericalMap_def
    (b : N₁ →ₛₗ[(invert (R := R)).toRingEquiv.toRingHom] N₂ →ₗ[R[T;T⁻¹]] R[T;T⁻¹])
    (hε : ε₁⁻¹ = ε₂) :
    b.laurentSpecializeRightNumericalMap hε =
      (((TauCeti.rightRadical b).restrictScalars R).mapQ
        (TauCeti.rightRadical (b.laurentSpecialize hε))
        ((LaurentSpecialization.mk ε₂).restrictScalars R)
        (rightRadical_restrictScalars_le_comap_laurentSpecialize b hε)).comp
        (Submodule.Quotient.restrictScalarsEquiv R (TauCeti.rightRadical b)).symm.toLinearMap := rfl

/-- `laurentSpecializeRightNumericalMap` maps the right numerical quotient class of $y$ to the
right numerical quotient class of `LaurentSpecialization.mk ε₂ y`. -/
@[simp, grind =] theorem laurentSpecializeRightNumericalMap_mk
    (b : N₁ →ₛₗ[(invert (R := R)).toRingEquiv.toRingHom] N₂ →ₗ[R[T;T⁻¹]] R[T;T⁻¹])
    (hε : ε₁⁻¹ = ε₂) (y : N₂) :
    b.laurentSpecializeRightNumericalMap hε (TauCeti.rightNumericalQuotientMk b y) =
      TauCeti.rightNumericalQuotientMk (b.laurentSpecialize hε)
        (LaurentSpecialization.mk ε₂ y) := by
  rw [laurentSpecializeRightNumericalMap_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TauCeti.rightNumericalQuotientMk_apply, Submodule.Quotient.restrictScalarsEquiv_symm_mk,
    Submodule.mapQ_apply, LinearMap.restrictScalars_apply, TauCeti.rightNumericalQuotientMk_apply]

/-- The comparison map `laurentSpecializeRightNumericalMap` on right numerical quotients is
surjective. -/
theorem laurentSpecializeRightNumericalMap_surjective
    (b : N₁ →ₛₗ[(invert (R := R)).toRingEquiv.toRingHom] N₂ →ₗ[R[T;T⁻¹]] R[T;T⁻¹])
    (hε : ε₁⁻¹ = ε₂) :
    Function.Surjective (b.laurentSpecializeRightNumericalMap hε) := fun q ↦ by
  obtain ⟨v, rfl⟩ := TauCeti.rightNumericalQuotientMk_surjective (b.laurentSpecialize hε) q
  obtain ⟨y, rfl⟩ := LaurentSpecialization.mk_surjective ε₂ v
  exact ⟨TauCeti.rightNumericalQuotientMk b y, b.laurentSpecializeRightNumericalMap_mk hε y⟩

end LaurentRadicalsAndQuotients
section LaurentParitySymmetry

variable {R : Type*} [CommRing R] {ε : Rˣ}
  {N : Type*} [AddCommGroup N] [Module R[T;T⁻¹] N] [Module R N] [IsScalarTower R R[T;T⁻¹] N]

/-- **Shifted symmetry specialization law**: if $\varepsilon^{-1} = \varepsilon$ in $R^\times$ and
$b \colon N \times N \to R[T; T^{-1}]$ satisfies the $q$-shifted $\delta$-Hermitian relation
`invert (b x y) = algebraMap R R[T;T⁻¹] δ * T k * b y x`, then its specialization at $\varepsilon$
satisfies `b.laurentSpecialize hε u v = δ * ↑(ε ^ k) * b.laurentSpecialize hε v u`. -/
theorem laurentSpecialize_swap_of_invert_eq
    (b : N →ₛₗ[(invert (R := R)).toRingEquiv.toRingHom] N →ₗ[R[T;T⁻¹]] R[T;T⁻¹])
    (hε : ε⁻¹ = ε) {δ : R} {k : ℤ}
    (hb : ∀ x y : N, invert (b x y) = algebraMap R R[T;T⁻¹] δ * T k * b y x)
    (u v : LaurentSpecialization ε N) :
    b.laurentSpecialize hε u v = δ * ((ε ^ k : Rˣ) : R) * b.laurentSpecialize hε v u := by
  obtain ⟨x, rfl⟩ := LaurentSpecialization.mk_surjective ε u
  obtain ⟨y, rfl⟩ := LaurentSpecialization.mk_surjective ε v
  have hinv : laurentEval ε (invert (b x y)) = laurentEval ε (b x y) := by
    rw [laurentEval_invert, hε]
  rw [laurentSpecialize_mk_mk, laurentSpecialize_mk_mk, ← hinv, hb x y, map_mul, map_mul,
    AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, laurentEval_T]

/-- Specializing an `invert`-symmetric ($q$-Hermitian) form $b$ at any involutive unit $\varepsilon$
($\varepsilon^{-1} = \varepsilon$) produces a symmetric $R$-bilinear form. -/
theorem IsSymm.isSymm_laurentSpecialize
    {b : N →ₛₗ[(invert (R := R)).toRingEquiv.toRingHom] N →ₗ[R[T;T⁻¹]] R[T;T⁻¹]}
    (hb : b.IsSymm) (hε : ε⁻¹ = ε) : (b.laurentSpecialize hε).IsSymm where
  eq u v := by
    have hswap := laurentSpecialize_swap_of_invert_eq b hε (δ := 1) (k := 0) (fun x y ↦ by
      have heq : invert (b x y) = b y x := hb.eq x y
      rw [heq, map_one, T_zero, mul_one, one_mul]) v u
    simpa using hswap.symm

/-- **Odd-shift symmetry at $\varepsilon = 1$**: if `invert (b x y) = T (2 * m + 1) * b y x` for
all $x, y \in N$, then the specialization of $b$ at $\varepsilon = 1$ is symmetric. -/
theorem isSymm_laurentSpecialize_one_of_odd_shift
    (b : N →ₛₗ[(invert (R := R)).toRingEquiv.toRingHom] N →ₗ[R[T;T⁻¹]] R[T;T⁻¹])
    {m : ℤ} (hb : ∀ x y : N, invert (b x y) = T (2 * m + 1) * b y x) :
    (b.laurentSpecialize (inv_one : (1 : Rˣ)⁻¹ = 1)).IsSymm where
  eq u v := by
    have hswap := laurentSpecialize_swap_of_invert_eq b (inv_one : (1 : Rˣ)⁻¹ = 1)
      (δ := 1) (k := 2 * m + 1) (fun x y ↦ by rw [hb x y, map_one, one_mul]) v u
    simpa using hswap.symm

/-- **Odd-shift skew-symmetry at $\varepsilon = -1$**: if `invert (b x y) = T (2 * m + 1) * b y x`
for all $x, y \in N$, then the specialization of $b$ at $\varepsilon = -1$ satisfies
`b_{-1, -1} u v = -b_{-1, -1} v u` for all $u, v$. -/
theorem laurentSpecialize_neg_one_swap_of_odd_shift
    (b : N →ₛₗ[(invert (R := R)).toRingEquiv.toRingHom] N →ₗ[R[T;T⁻¹]] R[T;T⁻¹])
    {m : ℤ} (hb : ∀ x y : N, invert (b x y) = T (2 * m + 1) * b y x)
    (u v : LaurentSpecialization (-1 : Rˣ) N) :
    b.laurentSpecialize (inv_neg_one : (-1 : Rˣ)⁻¹ = -1) u v =
      -b.laurentSpecialize (inv_neg_one : (-1 : Rˣ)⁻¹ = -1) v u := by
  have hswap := laurentSpecialize_swap_of_invert_eq b (inv_neg_one : (-1 : Rˣ)⁻¹ = -1)
    (δ := 1) (k := 2 * m + 1) (fun x y ↦ by rw [hb x y, map_one, one_mul]) u v
  have hpow : (((-1 : Rˣ) ^ (2 * m + 1) : Rˣ) : R) = -1 := by
    rw [zpow_add, zpow_one, zpow_mul, Units.val_mul, Units.val_neg, Units.val_one]
    have hsq : ((-1 : Rˣ) ^ (2 : ℤ)) = 1 := by ext; simp
    rw [hsq, one_zpow, Units.val_one, one_mul]
  rw [hswap, one_mul, hpow, neg_one_mul]

end LaurentParitySymmetry
section LaurentWitness

/-- Concrete odd-shifted $q$-Hermitian form on `Fin 2 → ℤ[T;T⁻¹]` defined by
$(x, y) \mapsto \iota(x_0)\, y_1\, T^{-1} + \iota(x_1)\, y_0$, satisfying
$\iota(b(x, y)) = T^1\, b(y, x)$. -/
noncomputable def oddShiftLaurentFinTwo :
    (Fin 2 → ℤ[T;T⁻¹]) →ₛₗ[(invert (R := ℤ)).toRingEquiv.toRingHom]
      (Fin 2 → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  LinearMap.mk₂'ₛₗ (invert (R := ℤ)).toRingEquiv.toRingHom (RingHom.id ℤ[T;T⁻¹])
    (fun x y ↦ invert (x 0) * y 1 * T (-1) + invert (x 1) * y 0)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, map_add]; ring)
    (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, AlgEquiv.coe_toRingEquiv]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)

/-- Pointwise evaluation formula for `oddShiftLaurentFinTwo`. -/
@[simp, grind =] theorem oddShiftLaurentFinTwo_apply (x y : Fin 2 → ℤ[T;T⁻¹]) :
    oddShiftLaurentFinTwo x y = invert (x 0) * y 1 * T (-1) + invert (x 1) * y 0 := rfl

/-- `oddShiftLaurentFinTwo` obeys the odd-shift law `invert (b x y) = T 1 * b y x` ($m = 0$). -/
theorem oddShiftLaurentFinTwo_invert_eq (x y : Fin 2 → ℤ[T;T⁻¹]) :
    invert (oddShiftLaurentFinTwo x y) = T 1 * oddShiftLaurentFinTwo y x := by
  rw [oddShiftLaurentFinTwo_apply, oddShiftLaurentFinTwo_apply, map_add, map_mul, map_mul,
    map_mul, involutive_invert (x 0), involutive_invert (x 1), invert_T, neg_neg, mul_add,
    show T 1 * (invert (y 0) * x 1 * T (-1)) = invert (y 0) * x 1 * (T 1 * T (-1)) by ring,
    ← T_add, add_neg_cancel, T_zero, mul_one]; ring

/-- **Non-vacuity and parity-flip witness over `ℤ[T;T⁻¹]`**: `oddShiftLaurentFinTwo` satisfies
$\iota(b(x, y)) = T^{2 \cdot 0 + 1} b(y, x)$, specializes at $\varepsilon = 1$ to a nonzero
symmetric `ℤ`-bilinear form, and specializes at $\varepsilon = -1$ to a nonzero skew-symmetric
(and non-symmetric) `ℤ`-bilinear form. -/
theorem exists_nontrivial_odd_shift_laurentSpecialize_parity :
    ∃ b : (Fin 2 → ℤ[T;T⁻¹]) →ₛₗ[(invert (R := ℤ)).toRingEquiv.toRingHom]
        (Fin 2 → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹],
      (∀ x y, invert (b x y) = T (2 * 0 + 1) * b y x) ∧
      (b.laurentSpecialize (inv_one : (1 : ℤˣ)⁻¹ = 1)).IsSymm ∧
      b.laurentSpecialize (inv_one : (1 : ℤˣ)⁻¹ = 1) ≠ 0 ∧
      (∀ u v, b.laurentSpecialize (inv_neg_one : (-1 : ℤˣ)⁻¹ = -1) u v =
        -b.laurentSpecialize (inv_neg_one : (-1 : ℤˣ)⁻¹ = -1) v u) ∧
      ¬ (b.laurentSpecialize (inv_neg_one : (-1 : ℤˣ)⁻¹ = -1)).IsSymm := by
  have hb :
      ∀ x y, invert (oddShiftLaurentFinTwo x y) = T (2 * 0 + 1) * oddShiftLaurentFinTwo y x :=
    fun x y ↦ by simpa using oddShiftLaurentFinTwo_invert_eq x y
  refine ⟨oddShiftLaurentFinTwo, hb,
    isSymm_laurentSpecialize_one_of_odd_shift oddShiftLaurentFinTwo hb, ?_,
    laurentSpecialize_neg_one_swap_of_odd_shift oddShiftLaurentFinTwo hb, ?_⟩
  · intro h0
    have hval : oddShiftLaurentFinTwo.laurentSpecialize (inv_one : (1 : ℤˣ)⁻¹ = 1)
        (LaurentSpecialization.mk (1 : ℤˣ) ![1, 0])
        (LaurentSpecialization.mk (1 : ℤˣ) ![0, 1]) = 0 := by rw [h0]; rfl
    rw [laurentSpecialize_mk_mk, oddShiftLaurentFinTwo_apply] at hval; simp at hval
  · intro hsymm
    have heq := hsymm.eq (LaurentSpecialization.mk (-1 : ℤˣ) ![1, 0])
      (LaurentSpecialization.mk (-1 : ℤˣ) ![0, 1])
    rw [RingHom.id_apply, laurentSpecialize_mk_mk, laurentSpecialize_mk_mk,
      oddShiftLaurentFinTwo_apply, oddShiftLaurentFinTwo_apply] at heq; simp at heq

end LaurentWitness
end LinearMap
