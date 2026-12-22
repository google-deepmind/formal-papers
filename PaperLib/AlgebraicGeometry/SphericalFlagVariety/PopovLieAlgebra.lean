module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovChevalley
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Comodule
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Differential
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.Representation.Kernel
public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Differential
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
public import TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup
public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.Algebra.Lie.Killing.EndSubalgebra
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.Tangent
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.Tangent
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Killing

import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.RingTheory.Nilpotent.Exp.Basic

/-!
# Lie Algebras of Chevalley Group Schemes in Characteristic Zero

Over a characteristic-zero field $K$ (and algebraically closed $K$ for the main tangent Lie algebra
identification), this module develops the faithful matrix Lie algebra representation of a split
semisimple Chevalley datum $D$ and identifies the tangent Lie algebra
$\mathrm{Lie}(G_{D, K}) \subseteq \mathfrak{gl}_{D.\mathrm{dim}}(K)$ of the base-changed Chevalley
group scheme $G_{D, K}$ with the image `lieImage D K` of $K \otimes_{\mathbb{Q}} \mathfrak{g}_t$.
(The adjoint action and standard parabolic Lie subalgebras live in `PopovParabolicLie`.)

## Main declarations

- `det_exp_eq_one_of_isNilpotent`, `linearMap_det_expSum_eq_one_of_pow_eq_zero`: nilpotent
  exponential matrices and endomorphisms have determinant `1`.
- `rootCoord`, `parabolicRoots`, `chevalleyLieBasis`: simple-root coordinates, parabolic root sets,
  and the rational Chevalley basis of `t.lieAlgebra ht`.
- `ratBasis`, `lieRepRat`, `lieRepMatrix`, `lieRepMatrix_injective`: faithful matrix Lie algebra
  representations of `t.lieAlgebra ht` and `K ⊗[ℚ] t.lieAlgebra ht`.
- `coe_rootSubgroupPoints_eq_exp`: matrix exponential formula for Chevalley root subgroup points.
- `lieImage`, `lieImageEquiv`, `lieImageEnd`, `instIsKillingLieImageEnd`:
  faithful image of `K ⊗[ℚ] t.lieAlgebra ht` in matrices and endomorphisms, carrying `IsKilling`.
- `conj_mem_lieImage`, `map_tangentLieEquivMatrix_chevalleyHopfIdeal`: conjugation invariance under
  `D.points K` and identification of `Lie(G_{D, K})` with `lieImage D K`.
-/

public section

open CategoryTheory WithConv TauCeti.DynkinType TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct Matrix

universe u

namespace TauCeti.PopovProof

/-! ### Determinant of Nilpotent Exponentials -/

section NilpotentDet

/-- The determinant of the exponential of a nilpotent matrix over a characteristic-zero field is
`1`. -/
theorem det_exp_eq_one_of_isNilpotent {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : IsNilpotent A) :
    (IsNilpotent.exp A).det = 1 := by
  obtain ⟨k, hk⟩ := hA
  let B : Matrix (Fin n) (Fin n) (Polynomial K) :=
    (Polynomial.X : Polynomial K) • A.map Polynomial.C
  have hBpow : ∀ m : ℕ,
      B ^ m = (Polynomial.X : Polynomial K) ^ m • (A ^ m).map Polynomial.C := fun m ↦ by
    induction m with
    | zero => ext i j; simp [Matrix.one_apply]
    | succ m ih =>
      rw [pow_succ, pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ,
        ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, RingHom.mapMatrix_apply]
  have hBk : B ^ k = 0 := by rw [hBpow k, hk]; simp
  have hB : IsNilpotent B := ⟨k, hBk⟩
  let u := TauCeti.nilpotentExpUnit hB
  have hu_det : IsUnit u.val.det :=
    isUnit_iff_exists_inv.mpr ⟨u.inv.det, by rw [← Matrix.det_mul, u.val_inv, Matrix.det_one]⟩
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp hu_det
  have heval (t : K) :
      (Polynomial.evalRingHom t).mapMatrix (IsNilpotent.exp B) = IsNilpotent.exp (t • A) := by
    have htAk : (t • A) ^ k = 0 := by rw [smul_pow, hk, smul_zero]
    rw [IsNilpotent.exp_eq_sum hBk, IsNilpotent.exp_eq_sum htAk, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsmul : (Polynomial.evalRingHom t).mapMatrix (((m.factorial : ℚ)⁻¹ : ℚ) • B ^ m) =
        ((m.factorial : ℚ)⁻¹ : ℚ) • ((Polynomial.evalRingHom t).mapMatrix (B ^ m)) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply]
      rw [← algebraMap_smul K ((m.factorial : ℚ)⁻¹), ← algebraMap_smul K ((m.factorial : ℚ)⁻¹),
        Polynomial.smul_eq_C_mul, smul_eq_mul, map_mul, Polynomial.coe_evalRingHom,
        Polynomial.eval_C]
    rw [hsmul, hBpow m]; congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_pow,
      Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, smul_eq_mul]
  have h0 : r = 1 := by
    have h := congrArg (Polynomial.evalRingHom (0 : K)) hr
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_C, ← Polynomial.coe_evalRingHom,
      RingHom.map_det, TauCeti.coe_nilpotentExpUnit, heval 0, zero_smul, IsNilpotent.exp_zero,
      Matrix.det_one] at h
    exact h
  have h1 := congrArg (Polynomial.evalRingHom (1 : K)) hr
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_C, ← Polynomial.coe_evalRingHom, h0,
    RingHom.map_det, TauCeti.coe_nilpotentExpUnit, heval 1, one_smul] at h1
  exact h1.symm

/-- The determinant of the truncated exponential of a nilpotent endomorphism of a
finite-dimensional vector space over a characteristic-zero field is `1`. -/
theorem linearMap_det_expSum_eq_one_of_pow_eq_zero {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {f : Module.End K V} {k : ℕ} (hk : f ^ k = 0) :
    LinearMap.det (∑ m ∈ Finset.range k, ((m.factorial : K)⁻¹) • f ^ m) = 1 := by
  let b := Module.finBasis K V
  let e : Module.End K V ≃ₐ[K] Matrix (Fin (Module.finrank K V)) (Fin (Module.finrank K V)) K :=
    LinearMap.toMatrixAlgEquiv b
  have hefk : e f ^ k = 0 := by rw [← map_pow, hk, map_zero]
  have he_exp : e (∑ m ∈ Finset.range k, ((m.factorial : K)⁻¹) • f ^ m) =
      IsNilpotent.exp (e f) := by
    rw [IsNilpotent.exp_eq_sum hefk, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, map_pow]
    ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Rat.smul_def]; push_cast; rfl
  rw [← LinearMap.det_toMatrix b]
  exact (congrArg Matrix.det he_exp).trans (det_exp_eq_one_of_isNilpotent ⟨k, hefk⟩)

end NilpotentDet

/-! ### Root Coordinates and Chevalley Lie Basis -/

section RootCoordsAndLieBasis

variable (t : DynkinType) (ht : t.Valid)

/-- The `i`-th simple-root coordinate of a root `γ` in the pinned rational root system. -/
noncomputable def rootCoord (γ : Fin t.numRoots) (i : Fin t.rank) : ℤ :=
  (t.rationalBase ht).toWeightBasisInt.repr ((t.rationalRootSystem ht).rootSpanMem ℤ γ)
    (t.simpleSupportEquiv ht i)

/-- Every root is the `ℤ`-linear combination of simple roots with coefficients `rootCoord`. -/
theorem root_eq_sum_rootCoord (γ : Fin t.numRoots) :
    (t.rationalRootSystem ht).root γ =
      ∑ i : Fin t.rank, (rootCoord t ht γ i : ℚ) •
        (t.rationalRootSystem ht).root (t.simpleIndex ht i) := by
  have hsum := congrArg Subtype.val
    ((t.rationalBase ht).toWeightBasisInt.sum_repr ((t.rationalRootSystem ht).rootSpanMem ℤ γ))
  rw [Submodule.coe_sum] at hsum
  change ∑ i : (t.rationalBase ht).support,
      (((t.rationalBase ht).toWeightBasisInt.repr
        ((t.rationalRootSystem ht).rootSpanMem ℤ γ) i : ℤ) •
        ((t.rationalBase ht).toWeightBasisInt i : Fin t.rank → ℚ)) =
      (t.rationalRootSystem ht).root γ at hsum
  rw [← hsum]
  refine (Fintype.sum_equiv (t.simpleSupportEquiv ht) _ _ fun i ↦ ?_).symm
  simp only [rootCoord, RootPairing.Base.coe_toWeightBasisInt_apply, coe_simpleSupportEquiv]
  rw [Int.cast_smul_eq_zsmul ℚ]

/-- Simple-root coordinates are uniquely determined by expressing a root as a `ℚ`-linear
combination of the simple roots. -/
theorem rootCoord_eq_of_root_eq_sum {γ : Fin t.numRoots} {f : Fin t.rank → ℤ}
    (hf : (t.rationalRootSystem ht).root γ =
      ∑ i : Fin t.rank, (f i : ℚ) • (t.rationalRootSystem ht).root (t.simpleIndex ht i))
    (i : Fin t.rank) :
    rootCoord t ht γ i = f i := by
  have hli : LinearIndependent ℚ (fun j : Fin t.rank ↦
      (t.rationalRootSystem ht).root (t.simpleIndex ht j)) := by
    have hcomp : (fun j : Fin t.rank ↦ (t.rationalRootSystem ht).root (t.simpleIndex ht j)) =
        (fun s : (t.rationalBase ht).support ↦ (t.rationalRootSystem ht).root s.val) ∘
          (t.simpleSupportEquiv ht) := by
      ext j; simp [coe_simpleSupportEquiv]
    rw [hcomp]
    exact (t.rationalBase ht).linearIndepOn_root.comp _ (t.simpleSupportEquiv ht).injective
  have heq := (root_eq_sum_rootCoord t ht γ).symm.trans hf
  have hq : (rootCoord t ht γ i : ℚ) = (f i : ℚ) :=
    Fintype.linearIndependent_iffₛ.mp hli (fun j ↦ (rootCoord t ht γ j : ℚ))
      (fun j ↦ (f j : ℚ)) heq i
  exact_mod_cast hq

/-- The `j`-th simple-root coordinate of simple root `i` is `1` if `i = j` and `0` otherwise. -/
@[simp]
theorem rootCoord_simpleIndex (i j : Fin t.rank) :
    rootCoord t ht (t.simpleIndex ht i) j = if i = j then 1 else 0 :=
  rootCoord_eq_of_root_eq_sum t ht (f := fun k ↦ if i = k then 1 else 0) (by simp) j

/-- Negating a root via `reflectionPerm γ γ` negates each of its simple-root coordinates. -/
@[simp]
theorem rootCoord_reflectionPerm_self (γ : Fin t.numRoots) (i : Fin t.rank) :
    rootCoord t ht ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ) i =
      -rootCoord t ht γ i := by
  refine rootCoord_eq_of_root_eq_sum t ht (f := fun j ↦ -rootCoord t ht γ j) ?_ i
  rw [← reflectionPerm_rationalRootSystem, RootPairing.root_reflectionPerm,
    RootPairing.reflection_apply_self, root_eq_sum_rootCoord t ht γ, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Simple-root coordinates are additive on sums of roots. -/
theorem rootCoord_add {α β γ : Fin t.numRoots}
    (h : (t.rationalRootSystem ht).root γ =
      (t.rationalRootSystem ht).root α + (t.rationalRootSystem ht).root β)
    (i : Fin t.rank) :
    rootCoord t ht γ i = rootCoord t ht α i + rootCoord t ht β i := by
  refine rootCoord_eq_of_root_eq_sum t ht (f := fun j ↦ rootCoord t ht α j + rootCoord t ht β j)
    ?_ i
  rw [h, root_eq_sum_rootCoord t ht α, root_eq_sum_rootCoord t ht β, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by push_cast; rw [add_smul]

/-- The height of a root equals the sum of its simple-root coordinates. -/
theorem height_eq_sum_rootCoord (γ : Fin t.numRoots) :
    (t.rationalBase ht).height γ = ∑ i : Fin t.rank, rootCoord t ht γ i := by
  let g : Fin t.numRoots → ℤ := fun k ↦
    if hk : k ∈ (t.rationalBase ht).support then
      rootCoord t ht γ ((t.simpleSupportEquiv ht).symm ⟨k, hk⟩)
    else 0
  have hg (i : Fin t.rank) : g (t.simpleIndex ht i) = rootCoord t ht γ i := by
    have hmem : t.simpleIndex ht i ∈ (t.rationalBase ht).support :=
      coe_simpleSupportEquiv t ht i ▸ (t.simpleSupportEquiv ht i).property
    have hsymm : (t.simpleSupportEquiv ht).symm ⟨t.simpleIndex ht i, hmem⟩ = i := by
      rw [show (⟨t.simpleIndex ht i, hmem⟩ : (t.rationalBase ht).support) =
        t.simpleSupportEquiv ht i from Subtype.ext (coe_simpleSupportEquiv t ht i).symm,
        Equiv.symm_apply_apply]
    simp only [g, hmem, ↓reduceDIte, hsymm]
  have hroot : (t.rationalRootSystem ht).root γ =
      ∑ k ∈ (t.rationalBase ht).support, g k • (t.rationalRootSystem ht).root k := by
    rw [root_eq_sum_rootCoord t ht γ, ← Finset.sum_coe_sort (t.rationalBase ht).support]
    refine Fintype.sum_equiv (t.simpleSupportEquiv ht) _ _ fun i ↦ ?_
    rw [coe_simpleSupportEquiv, hg i, Int.cast_smul_eq_zsmul ℚ]
  rw [(t.rationalBase ht).height_eq_sum hroot, ← Finset.sum_coe_sort (t.rationalBase ht).support]
  exact (Fintype.sum_equiv (t.simpleSupportEquiv ht) _ _ fun i ↦ by
    rw [coe_simpleSupportEquiv, hg i]).symm

/-- Every simple-root coordinate of a positive root is nonnegative. -/
theorem rootCoord_nonneg_of_isPos {γ : Fin t.numRoots} (hγ : (t.rationalBase ht).IsPos γ)
    (i : Fin t.rank) : 0 ≤ rootCoord t ht γ i := by
  obtain ⟨f, -, hf_pos | hf_neg⟩ := (t.rationalBase ht).exists_root_eq_sum_nat_or_neg γ
  · have hEq : (t.rationalRootSystem ht).root γ =
        ∑ j : Fin t.rank, ((f (t.simpleIndex ht j) : ℤ) : ℚ) •
          (t.rationalRootSystem ht).root (t.simpleIndex ht j) := by
      rw [hf_pos, ← Finset.sum_coe_sort (t.rationalBase ht).support]
      exact (Fintype.sum_equiv (t.simpleSupportEquiv ht) _ _ fun j ↦ by
        simp only [coe_simpleSupportEquiv, Int.cast_natCast]; rw [Nat.cast_smul_eq_nsmul ℚ]).symm
    rw [rootCoord_eq_of_root_eq_sum t ht hEq i]; exact Int.natCast_nonneg _
  · have hEq : (t.rationalRootSystem ht).root γ =
        ∑ j : Fin t.rank, (-(f (t.simpleIndex ht j) : ℤ) : ℚ) •
          (t.rationalRootSystem ht).root (t.simpleIndex ht j) := by
      rw [hf_neg, ← Finset.sum_coe_sort (t.rationalBase ht).support, ← Finset.sum_neg_distrib]
      exact (Fintype.sum_equiv (t.simpleSupportEquiv ht) _ _ fun j ↦ by
        simp only [coe_simpleSupportEquiv]
        rw [neg_smul, Int.cast_natCast, Nat.cast_smul_eq_nsmul ℚ]).symm
    have hneg : (t.rationalBase ht).height γ ≤ 0 := by
      rw [height_eq_sum_rootCoord]
      exact Finset.sum_nonpos fun j _ ↦ by
        rw [rootCoord_eq_of_root_eq_sum t ht hEq j]
        exact Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)
    have hpos : 0 < (t.rationalBase ht).height γ := (RootPairing.Base.isPos_iff _).mp hγ
    omega

/-- Every simple-root coordinate of a negative root is nonpositive. -/
theorem rootCoord_nonpos_of_not_isPos {γ : Fin t.numRoots} (hγ : ¬(t.rationalBase ht).IsPos γ)
    (i : Fin t.rank) : rootCoord t ht γ i ≤ 0 := by
  have hpos : (t.rationalBase ht).IsPos ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ) := by
    rw [← reflectionPerm_rationalRootSystem]
    exact ((t.rationalBase ht).isPos_iff.not.mp hγ |> fun h ↦
      (RootPairing.Base.IsPos.or_neg (t.rationalBase ht) γ).resolve_left
        (by rwa [RootPairing.Base.isPos_iff]))
  have h := rootCoord_nonneg_of_isPos t ht hpos i
  rw [rootCoord_reflectionPerm_self] at h
  omega

/-- The set of roots of the standard parabolic subalgebra `𝔭_J`: all positive roots together with
those negative roots supported in `J`, equivalently roots with nonnegative coordinates outside
`J`. -/
def parabolicRoots (J : Set (Fin t.rank)) : Set (Fin t.numRoots) :=
  {γ | ∀ i, i ∉ J → 0 ≤ rootCoord t ht γ i}

/-- Membership characterization for `parabolicRoots`. -/
theorem mem_parabolicRoots {J : Set (Fin t.rank)} {γ : Fin t.numRoots} :
    γ ∈ parabolicRoots t ht J ↔ ∀ i, i ∉ J → 0 ≤ rootCoord t ht γ i :=
  Iff.rfl

/-- Every positive root belongs to `parabolicRoots t ht J`. -/
theorem mem_parabolicRoots_of_isPos {J : Set (Fin t.rank)} {γ : Fin t.numRoots}
    (hγ : (t.rationalBase ht).IsPos γ) : γ ∈ parabolicRoots t ht J :=
  fun i _ ↦ rootCoord_nonneg_of_isPos t ht hγ i

/-- For `i ∈ J`, the negative simple root `t.negSimpleIndex ht i` lies in `parabolicRoots`. -/
theorem negSimpleIndex_mem_parabolicRoots {J : Set (Fin t.rank)} {i : Fin t.rank} (hi : i ∈ J) :
    t.negSimpleIndex ht i ∈ parabolicRoots t ht J := by
  intro j hj
  rw [negSimpleIndex_def, rootCoord_reflectionPerm_self, rootCoord_simpleIndex]
  split_ifs with hij
  · exact absurd (hij ▸ hi) hj
  · simp

/-- The standard Chevalley basis of `t.lieAlgebra ht` over `ℚ`, indexed by
`Fin t.rank ⊕ Fin t.numRoots`: the Cartan generators `h i` and the root vectors
`t.chevalleySystem ht γ`. -/
noncomputable def chevalleyLieBasis :
    Module.Basis (Fin t.rank ⊕ Fin t.numRoots) ℚ (t.lieAlgebra ht) := by
  let v : Fin t.rank ⊕ Fin t.numRoots → t.lieAlgebra ht :=
    Sum.elim (t.lieBasis ht).h (t.chevalleySystem ht)
  have hne : ∀ γ : Fin t.numRoots, t.chevalleySystem ht γ ≠ 0 :=
    fun γ ↦ (t.isSl2Triple_chevalleySystem ht γ).e_ne_zero
  have hroot_span (γ : Fin t.numRoots) :
      (LieAlgebra.rootSpace (t.cartanSubalgebra ht)
        (t.rootEquiv ht γ : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) :
          Submodule ℚ (t.lieAlgebra ht)) = Submodule.span ℚ {t.chevalleySystem ht γ} :=
    LieAlgebra.IsKilling.toSubmodule_rootSpace_eq_span _
      (LieSubalgebra.isNonZero_coe_root _) _ (hne γ) (t.chevalleySystem_mem_rootSpace ht γ)
  have hli : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (∑ i : Fin t.rank, c (.inl i) • (t.lieBasis ht).h i) +
        ∑ γ : Fin t.numRoots, c (.inr γ) • t.chevalleySystem ht γ = 0 := by
      simpa [v, Fintype.sum_sum_type] using hc
    let w : Option (Fin t.numRoots) → (t.cartanSubalgebra ht → ℚ)
      | none => 0
      | some γ =>
        (t.rootEquiv ht γ : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht))
    have hw_inj : Function.Injective w := by
      rintro (_ | γ) (_ | δ) h
      · rfl
      · exact absurd h.symm (LieSubalgebra.isNonZero_coe_root (t.rootEquiv ht δ))
      · exact absurd h (LieSubalgebra.isNonZero_coe_root (t.rootEquiv ht γ))
      · exact congrArg some ((t.rootEquiv ht).injective (Subtype.ext (DFunLike.coe_injective h)))
    have hindep : iSupIndep (fun a : Option (Fin t.numRoots) ↦
        LieModule.genWeightSpace (t.lieAlgebra ht) (w a)) :=
      (LieModule.iSupIndep_genWeightSpace ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)).comp hw_inj
    let f : Option (Fin t.numRoots) → t.lieAlgebra ht
      | none => ∑ i : Fin t.rank, c (.inl i) • (t.lieBasis ht).h i
      | some γ => c (.inr γ) • t.chevalleySystem ht γ
    have hf_mem : ∀ a, f a ∈ LieModule.genWeightSpace (t.lieAlgebra ht) (w a) := by
      rintro (_ | γ)
      · exact LieAlgebra.toLieSubmodule_le_rootSpace_zero ℚ (t.lieAlgebra ht)
          (t.cartanSubalgebra ht) (Submodule.sum_mem (t.cartanSubalgebra ht).toSubmodule fun i _ ↦
            Submodule.smul_mem _ _ (by rw [← coe_cartanBasis]; exact (t.cartanBasis ht i).property))
      · exact (LieModule.genWeightSpace (t.lieAlgebra ht) (w (some γ))).smul_mem _
          (t.chevalleySystem_mem_rootSpace ht γ)
    have hf_sum : ∑ a : Option (Fin t.numRoots), f a = 0 := by
      simpa [f, Fintype.sum_option] using hsum
    have hf_zero (a : Option (Fin t.numRoots)) : f a = 0 := by
      have hdisj : Disjoint (LieModule.genWeightSpace (t.lieAlgebra ht) (w a))
          (⨆ b ∈ ({a}ᶜ : Set (Option (Fin t.numRoots))),
            LieModule.genWeightSpace (t.lieAlgebra ht) (w b)) :=
        hindep.disjoint_biSup (by simp)
      have hneg : f a = -∑ b ∈ Finset.univ.erase a, f b := eq_neg_of_add_eq_zero_left
        (hf_sum ▸ Finset.add_sum_erase Finset.univ f (Finset.mem_univ a))
      have hmem2 : f a ∈ ⨆ b ∈ ({a}ᶜ : Set (Option (Fin t.numRoots))),
          LieModule.genWeightSpace (t.lieAlgebra ht) (w b) := by
        rw [hneg]
        refine neg_mem (sum_mem fun b hb ↦ ?_)
        exact (le_biSup (fun c ↦ LieModule.genWeightSpace (t.lieAlgebra ht) (w c))
          (Finset.ne_of_mem_erase hb : b ∈ ({a}ᶜ : Set (Option (Fin t.numRoots))))) (hf_mem b)
      exact (LieSubmodule.mem_bot _).mp (hdisj.le_bot ⟨hf_mem a, hmem2⟩)
    rintro (i | γ)
    · have h0 : ∑ j : Fin t.rank, c (.inl j) • t.cartanBasis ht j = 0 :=
        Subtype.ext (by simpa [f] using hf_zero none)
      exact Fintype.linearIndependent_iff.mp (t.cartanBasis ht).linearIndependent _ h0 i
    · exact (smul_eq_zero.mp (hf_zero (some γ))).resolve_right (hne γ)
  have hspan : ⊤ ≤ Submodule.span ℚ (Set.range v) := by
    have htop := congrArg LieSubmodule.toSubmodule
      (LieAlgebra.cartan_sup_iSup_rootSpace_eq_top (H := t.cartanSubalgebra ht)
        (L := t.lieAlgebra ht))
    rw [LieSubmodule.top_toSubmodule, LieSubmodule.sup_toSubmodule] at htop
    rw [← htop]
    refine sup_le ?_ ?_
    · intro x hx
      have hx' : (⟨x, hx⟩ : t.cartanSubalgebra ht) ∈
          Submodule.span ℚ (Set.range (t.cartanBasis ht)) := by
        rw [(t.cartanBasis ht).span_eq]; trivial
      have hmap := Submodule.mem_map_of_mem (f := (t.cartanSubalgebra ht).toSubmodule.subtype) hx'
      rw [Submodule.map_span] at hmap
      exact Submodule.span_mono (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨.inl i, by simp [v]⟩) hmap
    · simp_rw [LieSubmodule.iSup_toSubmodule]
      refine iSup₂_le fun α hα ↦ ?_
      have hα_root : α ∈ (t.cartanSubalgebra ht).root := by simpa using hα
      let γ := (t.rootEquiv ht).symm ⟨α, hα_root⟩
      have hαeq : (t.rootEquiv ht γ :
          LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) = α :=
        congrArg Subtype.val ((t.rootEquiv ht).apply_symm_apply ⟨α, hα_root⟩)
      rw [← hαeq]
      change (LieAlgebra.rootSpace (t.cartanSubalgebra ht)
        (t.rootEquiv ht γ : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) :
          Submodule ℚ (t.lieAlgebra ht)) ≤ Submodule.span ℚ (Set.range v)
      rw [hroot_span γ, Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨.inr γ, rfl⟩
  exact Module.Basis.mk hli hspan

/-- On `.inl i`, `chevalleyLieBasis` evaluates to the Cartan generator `(t.lieBasis ht).h i`. -/
@[simp]
theorem chevalleyLieBasis_inl (i : Fin t.rank) :
    chevalleyLieBasis t ht (.inl i) = (t.lieBasis ht).h i := by
  simp [chevalleyLieBasis]

/-- On `.inr γ`, `chevalleyLieBasis` evaluates to the root vector `t.chevalleySystem ht γ`. -/
@[simp]
theorem chevalleyLieBasis_inr (γ : Fin t.numRoots) :
    chevalleyLieBasis t ht (.inr γ) = t.chevalleySystem ht γ := by
  simp [chevalleyLieBasis]

end RootCoordsAndLieBasis

/-! ### Matrix Representation and Exponential Formula for a Chevalley Datum -/

section DatumLieRep

attribute [local instance 100] LieRing.ofAssociativeRing

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- The weight basis of `D.lattice` viewed as a `ℚ`-basis of `D.carrier`. -/
noncomputable def ratBasis : Module.Basis (Fin D.dim) ℚ D.carrier := by
  have hliZ : LinearIndependent ℤ (fun j : Fin D.dim ↦ (D.basis j : D.carrier)) :=
    D.basis.linearIndependent.map' D.lattice.toIntSubmodule.subtype (Submodule.ker_subtype _)
  have hliQ : LinearIndependent ℚ (fun j : Fin D.dim ↦ (D.basis j : D.carrier)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp hliZ
  have hspan :
      ⊤ ≤ Submodule.span ℚ (Set.range fun j : Fin D.dim ↦ (D.basis j : D.carrier)) := by
    rw [← D.span_lattice_eq_top, Submodule.span_le]
    intro m hm
    have hsum :
        ∑ j : Fin D.dim, (D.basis.repr ⟨m, hm⟩ j : ℤ) • (D.basis j : D.carrier) = m := by
      have h := congrArg D.lattice.subtype (D.basis.sum_repr ⟨m, hm⟩)
      simpa only [map_sum, map_zsmul, AddSubgroup.coe_subtype] using h
    rw [← hsum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [← Int.cast_smul_eq_zsmul ℚ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact Module.Basis.mk hliQ hspan

/-- Evaluating `ratBasis D` at `j` recovers the coerced lattice basis vector `D.basis j`. -/
@[simp]
theorem ratBasis_apply (j : Fin D.dim) :
    ratBasis D j = (D.basis j : D.carrier) := by
  simp [ratBasis]

/-- The rational faithful matrix representation of `t.lieAlgebra ht` associated to a Chevalley
datum in its weight basis. -/
noncomputable def lieRepRat :
    t.lieAlgebra ht →ₗ⁅ℚ⁆ Matrix (Fin D.dim) (Fin D.dim) ℚ where
  toFun x := LinearMap.toMatrix (ratBasis D) (ratBasis D)
    (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ x))
  map_add' x y := by simp
  map_smul' r x := by simp
  map_lie' {x y} := by
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul, map_sub,
      LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, LieRing.of_associative_ring_bracket]

/-- The rational matrix Lie algebra representation `lieRepRat D` is injective. -/
theorem lieRepRat_injective : Function.Injective (lieRepRat D) :=
  fun _ _ hxy ↦ D.injective_representation_ι
    ((LinearMap.toMatrix (ratBasis D) (ratBasis D)).injective hxy)

/-- The `K`-linear faithful matrix Lie algebra representation of `K ⊗[ℚ] t.lieAlgebra ht`
associated to a Chevalley datum `D`. -/
noncomputable def lieRepMatrix (K : Type u) [Field K] [CharZero K] :
    K ⊗[ℚ] t.lieAlgebra ht →ₗ⁅K⁆ Matrix (Fin D.dim) (Fin D.dim) K :=
  LieHom.liftBaseChange K
    { toFun := fun x ↦ (lieRepRat D x).map (algebraMap ℚ K)
      map_add' := fun x y ↦ by rw [map_add, Matrix.map_add _ (map_add _)]
      map_smul' := fun r x ↦ by ext i j; simp [Rat.smul_def]
      map_lie' := fun {x y} ↦ by
        rw [LieHom.map_lie, LieRing.of_associative_ring_bracket,
          LieRing.of_associative_ring_bracket, ← RingHom.mapMatrix_apply, map_sub, map_mul,
          map_mul]
        rfl }

/-- Value of `lieRepMatrix D K` on a pure tensor `c ⊗ₜ[ℚ] x`. -/
@[simp]
theorem lieRepMatrix_tmul (K : Type u) [Field K] [CharZero K] (c : K) (x : t.lieAlgebra ht) :
    lieRepMatrix D K (c ⊗ₜ[ℚ] x) = c • (lieRepRat D x).map (algebraMap ℚ K) := by
  simp [lieRepMatrix, LieHom.liftBaseChange_tmul]

/-- Value of `lieRepMatrix D K` on `1 ⊗ₜ[ℚ] x`. -/
theorem lieRepMatrix_one_tmul (K : Type u) [Field K] [CharZero K] (x : t.lieAlgebra ht) :
    lieRepMatrix D K (1 ⊗ₜ[ℚ] x) = (lieRepRat D x).map (algebraMap ℚ K) := by
  simp

/-- The scalar-extended matrix representation `lieRepMatrix D K` is injective. -/
theorem lieRepMatrix_injective (K : Type u) [Field K] [CharZero K] :
    Function.Injective (lieRepMatrix D K) := by
  let bL := chevalleyLieBasis t ht
  let bK := bL.baseChange K
  intro z w hzw
  have h0 : lieRepMatrix D K (z - w) = 0 := by rw [map_sub, hzw, sub_self]
  suffices z - w = 0 from sub_eq_zero.mp this
  let u := z - w
  have hu : u = ∑ idx, (bK.repr u idx) • (1 ⊗ₜ[ℚ] bL idx) := by
    simpa [bK, Module.Basis.baseChange_apply] using (bK.sum_repr u).symm
  have hmat : ∑ idx, (bK.repr u idx) • (lieRepRat D (bL idx)).map (algebraMap ℚ K) = 0 := by
    have h := congrArg (lieRepMatrix D K) hu
    rw [show lieRepMatrix D K u = 0 from h0, map_sum] at h
    simpa only [map_smul, lieRepMatrix_one_tmul] using h.symm
  have hliQ : LinearIndependent ℚ (fun idx ↦ lieRepRat D (bL idx)) :=
    bL.linearIndependent.map' (lieRepRat D).toLinearMap
      (LinearMap.ker_eq_bot.mpr (lieRepRat_injective D))
  let φ : (Fin t.rank ⊕ Fin t.numRoots → ℚ) →ₗ[ℚ] Matrix (Fin D.dim) (Fin D.dim) ℚ :=
    Fintype.linearCombination ℚ (fun idx ↦ lieRepRat D (bL idx))
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective φ
    (LinearMap.ker_eq_bot.mpr hliQ.fintypeLinearCombination_injective)
  have hψ_entry (M : Matrix (Fin D.dim) (Fin D.dim) ℚ) (idx : Fin t.rank ⊕ Fin t.numRoots) :
      ψ M idx = ∑ r : Fin D.dim, ∑ s : Fin D.dim,
        ψ (Matrix.single r s (1 : ℚ)) idx * M r s := by
    have hM : M = ∑ r : Fin D.dim, ∑ s : Fin D.dim, M r s • Matrix.single r s (1 : ℚ) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · exact fun s _ hsj ↦ by simp [hsj]
        · exact fun h ↦ absurd (Finset.mem_univ j) h
      · exact fun r _ hri ↦ Finset.sum_eq_zero fun s _ ↦ by simp [hri]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    conv_lhs => rw [hM]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hkron (idx j : Fin t.rank ⊕ Fin t.numRoots) :
      ∑ r : Fin D.dim, ∑ s : Fin D.dim,
        ψ (Matrix.single r s (1 : ℚ)) idx * lieRepRat D (bL j) r s =
        if j = idx then (1 : ℚ) else 0 := by
    have h1 : φ (Pi.single j (1 : ℚ)) = lieRepRat D (bL j) := by
      simp [φ, Fintype.linearCombination_apply, Pi.single_apply]
    have h2 : ψ (lieRepRat D (bL j)) idx =
        (Pi.single j (1 : ℚ) : Fin t.rank ⊕ Fin t.numRoots → ℚ) idx := by
      rw [← h1, ← LinearMap.comp_apply, hψ, LinearMap.id_apply]
    rw [← hψ_entry, h2, Pi.single_apply]
    by_cases hji : j = idx
    · subst hji; simp
    · simp [hji, Ne.symm hji]
  have hcoeff (idx : Fin t.rank ⊕ Fin t.numRoots) : bK.repr u idx = 0 := by
    have h1 : ∑ r : Fin D.dim, ∑ s : Fin D.dim,
        algebraMap ℚ K (ψ (Matrix.single r s (1 : ℚ)) idx) *
          (∑ j, bK.repr u j • (lieRepRat D (bL j)).map (algebraMap ℚ K)) r s = 0 := by
      rw [hmat]; simp
    have h2 : ∑ r : Fin D.dim, ∑ s : Fin D.dim,
        algebraMap ℚ K (ψ (Matrix.single r s (1 : ℚ)) idx) *
          (∑ j, bK.repr u j • (lieRepRat D (bL j)).map (algebraMap ℚ K)) r s =
        bK.repr u idx := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        Finset.mul_sum]
      trans ∑ j, bK.repr u j *
        algebraMap ℚ K (∑ r : Fin D.dim, ∑ s : Fin D.dim,
          ψ (Matrix.single r s (1 : ℚ)) idx * lieRepRat D (bL j) r s)
      · rw [Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [map_mul]; ring
      · simp_rw [hkron]; simp
    exact h2.symm.trans h1
  change u = 0; rw [hu]; simp [hcoeff]

/-- The matrix of a Cartan generator `h i` is the diagonal matrix of weights `D.weight j i`. -/
theorem lieRepMatrix_h (K : Type u) [Field K] [CharZero K] (i : Fin t.rank) :
    lieRepMatrix D K (1 ⊗ₜ[ℚ] (t.lieBasis ht).h i) =
      Matrix.diagonal (fun j : Fin D.dim ↦ (D.weight j i : K)) := by
  rw [lieRepMatrix_one_tmul]
  ext r s
  rw [Matrix.map_apply, lieRepRat, LieHom.coe_mk, LinearMap.toMatrix_apply, ratBasis_apply,
    (isCartanWeightVector_iff _ _).mp (D.isCartanWeightVector_basis s) i, map_smul,
    smul_apply, smul_eq_mul, ← ratBasis_apply, (ratBasis D).repr_self,
    Finsupp.single_apply, Matrix.diagonal_apply]
  by_cases hrs : r = s
  · subst hrs; simp
  · simp [hrs]

/-- If an endomorphism `f` of `D.carrier` restricts to an endomorphism `g` of `D.lattice`, then its
matrix in `ratBasis D` is the integer matrix of `g` in `D.basis` cast to `ℚ`. -/
theorem toMatrix_ratBasis_eq_map_int {f : Module.End ℚ D.carrier} {g : Module.End ℤ D.lattice}
    (hfg : ∀ v : D.lattice, (g v : D.carrier) = f (v : D.carrier)) :
    LinearMap.toMatrix (ratBasis D) (ratBasis D) f =
      (LinearMap.toMatrix D.basis D.basis g).map (Int.cast : ℤ → ℚ) := by
  ext r s
  rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, ratBasis_apply,
    ← hfg (D.basis s)]
  have hsum :
      ∑ j : Fin D.dim, (D.basis.repr (g (D.basis s)) j : ℤ) • (D.basis j : D.carrier) =
        (g (D.basis s) : D.carrier) := by
    have h := congrArg D.lattice.subtype (D.basis.sum_repr (g (D.basis s)))
    simpa only [map_sum, map_zsmul, AddSubgroup.coe_subtype] using h
  rw [← hsum, map_sum, FunLike.coe_sum, Finset.sum_apply]
  have hterm (j : Fin D.dim) :
      (ratBasis D).repr ((D.basis.repr (g (D.basis s)) j : ℤ) • (D.basis j : D.carrier)) r =
        if r = j then (D.basis.repr (g (D.basis s)) j : ℚ) else 0 := by
    rw [← Int.cast_smul_eq_zsmul ℚ, map_smul, smul_apply, smul_eq_mul,
      ← ratBasis_apply, (ratBasis D).repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  simp_rw [hterm]; simp

/-- The matrix of a Chevalley root vector `e_γ` in `lieRepMatrix D K` is the cast of its integral
Kostant root operator matrix. -/
theorem lieRepMatrix_chevalleySystem (K : Type u) [Field K] [CharZero K] (γ : Fin t.numRoots) :
    lieRepMatrix D K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) =
      (LinearMap.toMatrix D.basis D.basis
        (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
          D.representation D.lattice
          (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
            D.representation_mem_lattice D.isNilpotent_representation_rootGenerator) γ)).map
        (Int.cast : ℤ → K) := by
  rw [lieRepMatrix_one_tmul, lieRepRat, LieHom.coe_mk,
    toMatrix_ratBasis_eq_map_int D (fun v ↦
      coe_kostantRootOperator_apply (t.chevalleySystem ht) (t.lieBasis ht).h
        D.representation D.lattice
        (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
          D.representation_mem_lattice D.isNilpotent_representation_rootGenerator) γ v)]
  ext r s; simp

/-- The matrix of a simple root generator `rootGenerator s` in `lieRepMatrix D K` is the cast of
its integral Kostant root operator matrix. -/
theorem lieRepMatrix_rootGenerator (K : Type u) [Field K] [CharZero K]
    (s : Fin t.rank ⊕ Fin t.rank) :
    lieRepMatrix D K (1 ⊗ₜ[ℚ] (t.lieBasis ht).rootGenerator s) =
      (LinearMap.toMatrix D.basis D.basis
        (kostantRootOperator (t.lieBasis ht).rootGenerator
          (t.lieBasis ht).h D.representation D.lattice D.representation_mem_lattice s)).map
        (Int.cast : ℤ → K) := by
  rw [lieRepMatrix_one_tmul, lieRepRat, LieHom.coe_mk,
    toMatrix_ratBasis_eq_map_int D (fun v ↦
      coe_kostantRootOperator_apply (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
        D.representation D.lattice D.representation_mem_lattice s v)]
  ext r s'; simp

/-- The matrix of `D.rootSubgroupPoints γ K (ofAdd u)` is the matrix exponential
`exp (u • lieRepMatrix D K (1 ⊗ₜ e_γ))`. -/
theorem coe_rootSubgroupPoints_eq_exp (K : Type u) [Field K] [CharZero K]
    (γ : Fin t.numRoots) (u : K) :
    ((D.rootSubgroupPoints γ K (Multiplicative.ofAdd u) :
        Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) =
      IsNilpotent.exp (u • lieRepMatrix D K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ)) := by
  let x : Module.End ℚ D.carrier :=
    D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht γ))
  have hxnil : IsNilpotent x :=
    isNilpotent_apply_ι_chevalleySystem D.representation
      D.isNilpotent_representation_rootGenerator γ
  have hM : ∀ (n : ℕ) (v : D.carrier), v ∈ D.lattice →
      TauCeti.Associative.dividedPower n x v ∈ D.lattice :=
    fun n _ hv ↦ dividedPower_apply_mem_of_kostantForm_apply_mem
      (t.chevalleySystem ht) (t.lieBasis ht).h D.representation
      (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
        D.representation_mem_lattice D.isNilpotent_representation_rootGenerator) γ n hv
  have hMdiv (n : ℕ) :
      LinearMap.toMatrix (D.basis.baseChange K) (D.basis.baseChange K)
          ((TauCeti.integralDividedPower x D.lattice n (fun _ hv ↦ hM n _ hv)).baseChange K) =
        ((n.factorial : ℚ)⁻¹ : ℚ) •
          (lieRepMatrix D K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ)) ^ n := by
    let T := TauCeti.integralDividedPower x D.lattice n (fun _ hv ↦ hM n _ hv)
    have hbase : LinearMap.toMatrix (D.basis.baseChange K) (D.basis.baseChange K)
          (T.baseChange K) = (LinearMap.toMatrix D.basis D.basis T).map (Int.cast : ℤ → K) := by
      ext r s
      rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
        Module.Basis.baseChange_apply, LinearMap.baseChange_tmul]
      conv_lhs =>
        rw [(D.basis.sum_repr (T (D.basis s))).symm, TensorProduct.tmul_sum, map_sum,
          FunLike.coe_sum, Finset.sum_apply]
      have hterm (j : Fin D.dim) :
          (D.basis.baseChange K).repr
              ((1 : K) ⊗ₜ[ℤ] ((D.basis.repr (T (D.basis s)) j : ℤ) • D.basis j)) r =
            if r = j then (D.basis.repr (T (D.basis s)) j : K) else 0 := by
        rw [TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul K, map_smul, smul_apply,
          smul_eq_mul, ← Module.Basis.baseChange_apply, (D.basis.baseChange K).repr_self,
          Finsupp.single_apply]
        split_ifs <;> simp
      simp_rw [hterm]; simp
    have hrat : (LinearMap.toMatrix D.basis D.basis T).map (Int.cast : ℤ → ℚ) =
        ((n.factorial : ℚ)⁻¹ : ℚ) • (lieRepRat D (t.chevalleySystem ht γ)) ^ n := by
      rw [← toMatrix_ratBasis_eq_map_int D (f := ((n.factorial : ℚ)⁻¹ : ℚ) • x ^ n) fun v ↦ by
        rw [TauCeti.coe_integralDividedPower_apply, TauCeti.Associative.dividedPower_def,
          Module.End.smul_def, LinearMap.smul_apply]]
      rw [map_smul]; congr 1
      change LinearMap.toMatrixAlgEquiv (ratBasis D) (x ^ n) =
        (LinearMap.toMatrixAlgEquiv (ratBasis D) x) ^ n
      exact map_pow _ _ _
    change LinearMap.toMatrix (D.basis.baseChange K) (D.basis.baseChange K) (T.baseChange K) = _
    rw [hbase, lieRepMatrix_one_tmul]
    ext r s
    have hrs := congrFun (congrFun hrat r) s
    simp only [Matrix.map_apply, Matrix.smul_apply] at hrs ⊢
    have hpow : ((lieRepRat D (t.chevalleySystem ht γ)).map (algebraMap ℚ K) ^ n) r s =
        algebraMap ℚ K (((lieRepRat D (t.chevalleySystem ht γ)) ^ n) r s) := by
      rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [hpow, Rat.smul_def, ← map_ratCast (algebraMap ℚ K), ← map_mul, ← Rat.smul_def, ← hrs]
    simp
  have hpowk : (u • lieRepMatrix D K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ)) ^
      nilpotencyClass x = 0 := by
    have hratk : lieRepRat D (t.chevalleySystem ht γ) ^ nilpotencyClass x = 0 := by
      change (LinearMap.toMatrixAlgEquiv (ratBasis D) x) ^ nilpotencyClass x = 0
      rw [← map_pow, pow_nilpotencyClass hxnil, map_zero]
    rw [smul_pow, lieRepMatrix_one_tmul, ← RingHom.mapMatrix_apply, ← map_pow, hratk, map_zero,
      smul_zero]
  rw [D.coe_rootSubgroupPoints, Units.coe_map]
  change LinearMap.toMatrix (D.basis.baseChange K) (D.basis.baseChange K)
    ((chevalleyRootSubgroup D.representation D.lattice D.representation_mem_lattice
      D.isNilpotent_representation_rootGenerator γ (CommAlgCat.of ℤ K)
      (Multiplicative.ofAdd u) :
        (Module.End K (K ⊗[ℤ] D.lattice))ˣ) : Module.End K (K ⊗[ℤ] D.lattice)) = _
  rw [chevalleyRootSubgroup_val, toAdd_ofAdd,
    TauCeti.baseChangeExp_of_pow_eq_zero _ _ _ (pow_nilpotencyClass hxnil), map_sum,
    IsNilpotent.exp_eq_sum hpowk]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [map_smul, hMdiv n, smul_pow, smul_comm]

/-- Every Chevalley root vector has nilpotent image under `lieRepMatrix D K`. -/
theorem isNilpotent_lieRepMatrix_chevalleySystem (K : Type u) [Field K] [CharZero K]
    (γ : Fin t.numRoots) :
    IsNilpotent (lieRepMatrix D K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ)) := by
  obtain ⟨k, hk⟩ := isNilpotent_apply_ι_chevalleySystem D.representation
    D.isNilpotent_representation_rootGenerator γ
  refine ⟨k, ?_⟩
  have hratk : lieRepRat D (t.chevalleySystem ht γ) ^ k = 0 := by
    change (LinearMap.toMatrixAlgEquiv (ratBasis D) _) ^ k = 0
    rw [← map_pow, hk, map_zero]
  rw [lieRepMatrix_one_tmul, ← RingHom.mapMatrix_apply, ← map_pow, hratk, map_zero]

/-- The Lie subalgebra image of `K ⊗[ℚ] t.lieAlgebra ht` inside
`Matrix (Fin D.dim) (Fin D.dim) K`. -/
noncomputable abbrev lieImage (K : Type u) [Field K] [CharZero K] :
    LieSubalgebra K (Matrix (Fin D.dim) (Fin D.dim) K) :=
  (lieRepMatrix D K).range

/-- The Lie equivalence between `K ⊗[ℚ] t.lieAlgebra ht` and `lieImage D K`. -/
noncomputable def lieImageEquiv (K : Type u) [Field K] [CharZero K] :
    (K ⊗[ℚ] t.lieAlgebra ht) ≃ₗ⁅K⁆ lieImage D K :=
  LieEquiv.ofBijective ((lieRepMatrix D K).rangeRestrict)
    ⟨fun _ _ h ↦ lieRepMatrix_injective D K (congrArg Subtype.val h),
     fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩

/-- Coercing `lieImageEquiv D K x` to a matrix recovers `lieRepMatrix D K x`. -/
@[simp]
theorem coe_lieImageEquiv_apply (K : Type u) [Field K] [CharZero K]
    (x : K ⊗[ℚ] t.lieAlgebra ht) :
    (lieImageEquiv D K x : Matrix (Fin D.dim) (Fin D.dim) K) = lieRepMatrix D K x := by
  rfl

/-- The Lie subalgebra image of `K ⊗[ℚ] t.lieAlgebra ht` inside
`Module.End K (Fin D.dim → K)`. -/
noncomputable abbrev lieImageEnd (K : Type u) [Field K] [CharZero K] :
    LieSubalgebra K (Module.End K (Fin D.dim → K)) :=
  (lieImage D K).map (Matrix.toLinAlgEquiv' (R := K) (n := Fin D.dim)).toLieEquiv.toLieHom

/-- `lieImageEnd D K` is a Killing Lie algebra (via `lieImageEquiv D K` and
`Matrix.toLinAlgEquiv'`). -/
instance instIsKillingLieImageEnd (K : Type u) [Field K] [CharZero K] :
    LieAlgebra.IsKilling K (lieImageEnd D K) := by
  let eLin : Matrix (Fin D.dim) (Fin D.dim) K ≃ₗ⁅K⁆ Module.End K (Fin D.dim → K) :=
    (Matrix.toLinAlgEquiv' (R := K) (n := Fin D.dim)).toLieEquiv
  let e1 : (K ⊗[ℚ] t.lieAlgebra ht) ≃ₗ⁅K⁆ lieImage D K := lieImageEquiv D K
  let f2 : lieImage D K →ₗ⁅K⁆ lieImageEnd D K :=
    { toFun := fun x ↦ ⟨eLin x.val, ⟨x.val, x.property, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (map_add eLin x.val y.val)
      map_smul' := fun r x ↦ Subtype.ext (map_smul eLin r x.val)
      map_lie' := fun {x y} ↦ Subtype.ext (LieEquiv.map_lie eLin x.val y.val) }
  let e2 : lieImage D K ≃ₗ⁅K⁆ lieImageEnd D K :=
    LieEquiv.ofBijective f2
      ⟨fun _ _ h ↦ Subtype.ext (eLin.injective (congrArg Subtype.val h)),
       fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
  have _ : LieAlgebra.IsKilling K (t.lieAlgebraBaseChange ht K) :=
    t.instIsKillingLieAlgebraBaseChange ht K
  exact ((t.lieAlgebraBaseChangeEquiv ht K).symm.trans (e1.trans e2)).isKilling

end DatumLieRep

/-! ### Tangent Lie Algebra of `G_{D, K}` -/

section ChevalleyLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]

omit [IsAlgClosed K] in
/-- Extending scalars preserves a Lie-generating set of a rational Lie algebra. -/
theorem lieSpan_one_tmul_eq_top {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s : Set L} (hs : LieSubalgebra.lieSpan ℚ L s = ⊤) :
    LieSubalgebra.lieSpan K (K ⊗[ℚ] L) ((fun x : L ↦ (1 : K) ⊗ₜ[ℚ] x) '' s) = ⊤ := by
  let M := LieSubalgebra.lieSpan K (K ⊗[ℚ] L) ((fun x : L ↦ (1 : K) ⊗ₜ[ℚ] x) '' s)
  have hmem (x : L) : (1 : K) ⊗ₜ[ℚ] x ∈ M := by
    have hx : x ∈ LieSubalgebra.lieSpan ℚ L s := by rw [hs]; trivial
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem y hy => exact LieSubalgebra.subset_lieSpan ⟨y, hy, rfl⟩
    | zero => simp
    | add y z _ _ ihy ihz => rw [TensorProduct.tmul_add]; exact M.add_mem ihy ihz
    | smul r y _ ihy =>
      rw [TensorProduct.tmul_smul, ← algebraMap_smul K r ((1 : K) ⊗ₜ[ℚ] y)]
      exact M.smul_mem _ ihy
    | lie y z _ _ ihy ihz =>
      rw [show (1 : K) ⊗ₜ[ℚ] ⁅y, z⁆ = ⁅(1 : K) ⊗ₜ[ℚ] y, (1 : K) ⊗ₜ[ℚ] z⁆ from by
        simp [LieAlgebra.ExtendScalars.bracket_tmul]]
      exact M.lie_mem ihy ihz
  rw [eq_top_iff]
  intro z _
  induction z using TensorProduct.inductionOn with
  | tmul c x =>
    rw [show c ⊗ₜ[ℚ] x = c • ((1 : K) ⊗ₜ[ℚ] x) from by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    exact M.smul_mem c (hmem x)
  | add a b ha hb => exact M.add_mem (ha trivial) (hb trivial)

omit [IsAlgClosed K] [CharZero K] in
/-- A subspace preserved by an endomorphism `f` is preserved by its truncated exponential. -/
private theorem expSum_mem_of_forall_mem {V : Type*} [AddCommGroup V] [Module K V]
    {W : Submodule K V} {f : Module.End K V} (k : ℕ)
    (hW : ∀ w ∈ W, f w ∈ W) {w : V} (hw : w ∈ W) :
    (∑ m ∈ Finset.range k, ((m.factorial : K)⁻¹) • f ^ m) w ∈ W := by
  have hpow (m : ℕ) : (f ^ m) w ∈ W := by
    induction m with
    | zero => simpa using hw
    | succ m ih => rw [pow_succ', mul_apply_eq_comp]; exact hW _ ih
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (hpow m)

/-- The matrix of a point of `D.points K` preserves every `lieImageEnd D K`-submodule of
`Fin D.dim → K`. -/
private theorem mulVec_mem_of_lieSubmodule
    (W : LieSubmodule K (lieImageEnd D K) (Fin D.dim → K))
    (g : D.points K) {w : Fin D.dim → K} (hw : w ∈ W) :
    ((g : Matrix.GeneralLinearGroup (Fin D.dim) K) :
      Matrix (Fin D.dim) (Fin D.dim) K) *ᵥ w ∈ W := by
  let S : Subgroup (D.points K) :=
    { carrier := {g | (∀ v ∈ W, ((g : Matrix.GeneralLinearGroup (Fin D.dim) K) :
          Matrix (Fin D.dim) (Fin D.dim) K) *ᵥ v ∈ W) ∧
        (∀ v ∈ W, ((g⁻¹ : Matrix.GeneralLinearGroup (Fin D.dim) K) :
          Matrix (Fin D.dim) (Fin D.dim) K) *ᵥ v ∈ W)}
      one_mem' := ⟨fun v hv ↦ by simpa using hv, fun v hv ↦ by simpa using hv⟩
      mul_mem' := fun {a b} ha hb ↦
        ⟨fun v hv ↦ by simpa [Matrix.mulVec_mulVec] using ha.1 _ (hb.1 v hv),
         fun v hv ↦ by simpa [mul_inv_rev, Matrix.mulVec_mulVec] using hb.2 _ (ha.2 v hv)⟩
      inv_mem' := fun {a} ha ↦ ⟨ha.2, by simpa using ha.1⟩ }
  have hgen (γ : Fin t.numRoots) (u : Multiplicative K) : D.rootSubgroupPoints γ K u ∈ S := by
    have hstep (r : K) (v : Fin D.dim → K) (hv : v ∈ W) :
        ((D.rootSubgroupPoints γ K (Multiplicative.ofAdd r) :
          Matrix.GeneralLinearGroup (Fin D.dim) K) :
            Matrix (Fin D.dim) (Fin D.dim) K) *ᵥ v ∈ W := by
      rw [coe_rootSubgroupPoints_eq_exp]
      let A := r • lieRepMatrix D K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ)
      let f : Module.End K (Fin D.dim → K) := Matrix.toLin' A
      obtain ⟨k, hk⟩ := (isNilpotent_lieRepMatrix_chevalleySystem D K γ).smul r
      have hfexp : Matrix.toLin' (IsNilpotent.exp A) =
          ∑ m ∈ Finset.range k, ((m.factorial : K)⁻¹) • f ^ m := by
        rw [IsNilpotent.exp_eq_sum hk, map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hsmul : ((m.factorial : ℚ)⁻¹ : ℚ) • A ^ m = ((m.factorial : K)⁻¹) • A ^ m := by
          ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Rat.smul_def]; push_cast; rfl
        rw [hsmul, map_smul]; congr 1
        change Matrix.toLinAlgEquiv' (A ^ m) = (Matrix.toLinAlgEquiv' A) ^ m
        exact map_pow _ _ _
      change Matrix.toLin' (IsNilpotent.exp A) v ∈ W
      rw [hfexp]
      refine expSum_mem_of_forall_mem K k (fun y hy ↦ ?_) hv
      have hAmem : A ∈ lieImage D K :=
        ⟨r ⊗ₜ[ℚ] t.chevalleySystem ht γ, by
          change lieRepMatrix D K (r ⊗ₜ[ℚ] t.chevalleySystem ht γ) = A
          rw [lieRepMatrix_tmul, ← lieRepMatrix_one_tmul]⟩
      exact W.lie_mem (x := ⟨f, ⟨A, hAmem, rfl⟩⟩) hy
    refine ⟨fun v hv ↦ hstep (Multiplicative.toAdd u) v hv, fun v hv ↦ ?_⟩
    have hinv : (D.rootSubgroupPoints γ K u)⁻¹ =
        D.rootSubgroupPoints γ K (Multiplicative.ofAdd (-Multiplicative.toAdd u)) := by
      rw [← map_inv]; rfl
    change ((↑(D.rootSubgroupPoints γ K u)⁻¹ : Matrix.GeneralLinearGroup (Fin D.dim) K) :
      Matrix (Fin D.dim) (Fin D.dim) K) *ᵥ v ∈ W
    rw [hinv]
    exact hstep (-Multiplicative.toAdd u) v hv
  have hS : (⊤ : Subgroup (D.points K)) ≤ S := by
    rw [D.points_eq_closure_simpleRootSubgroup K, Subgroup.closure_le]
    rintro _ ⟨_, ⟨i, rfl⟩, ⟨u, rfl⟩ | ⟨u, rfl⟩⟩
    · exact hgen (t.simpleIndex ht i) u
    · exact hgen (t.negSimpleIndex ht i) u
  exact (hS (Subgroup.mem_top g)).1 w hw

/-- Every element of `D.points K` acts with determinant `1` on every `lieImageEnd D K`-submodule
of `Fin D.dim → K`. -/
private theorem det_restrict_mulVec_eq_one
    (W : LieSubmodule K (lieImageEnd D K) (Fin D.dim → K)) (g : D.points K) :
    LinearMap.det ((Matrix.toLin' ((g : Matrix.GeneralLinearGroup (Fin D.dim) K) :
      Matrix (Fin D.dim) (Fin D.dim) K)).restrict (p := W.toSubmodule)
      (fun _ hw ↦ mulVec_mem_of_lieSubmodule D K W g hw)) = 1 := by
  let Ws : Submodule K (Fin D.dim → K) := W.toSubmodule
  let act : D.points K →* Module.End K Ws :=
    { toFun := fun x ↦ (Matrix.toLin' ((x : Matrix.GeneralLinearGroup (Fin D.dim) K) :
          Matrix (Fin D.dim) (Fin D.dim) K)).restrict (p := Ws)
          (fun w hw ↦ mulVec_mem_of_lieSubmodule D K W x hw)
      map_one' := by apply LinearMap.ext; rintro ⟨w, hw⟩; apply Subtype.ext; simp
      map_mul' := fun a b ↦ by
        apply LinearMap.ext; rintro ⟨w, hw⟩; apply Subtype.ext
        exact (Matrix.mulVec_mulVec w _ _).symm }
  let kerDet : Subgroup (D.points K) :=
    { carrier := {x | LinearMap.det (act x) = 1}
      one_mem' := by change LinearMap.det (act 1) = 1; rw [map_one, map_one]
      mul_mem' := fun {a b} ha hb ↦ by
        change LinearMap.det (act (a * b)) = 1; rw [map_mul, map_mul, ha, hb, mul_one]
      inv_mem' := fun {a} ha ↦ by
        change LinearMap.det (act a⁻¹) = 1
        have h1 : LinearMap.det (act a) * LinearMap.det (act a⁻¹) = 1 := by
          rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
        rwa [ha, one_mul] at h1 }
  suffices htop : (⊤ : Subgroup (D.points K)) ≤ kerDet from htop (Subgroup.mem_top g)
  rw [D.points_eq_closure_simpleRootSubgroup K, Subgroup.closure_le]
  have hgen (γ : Fin t.numRoots) (u : Multiplicative K) :
      D.rootSubgroupPoints γ K u ∈ kerDet := by
    change LinearMap.det (act (D.rootSubgroupPoints γ K u)) = 1
    let r := Multiplicative.toAdd u
    let A := r • lieRepMatrix D K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ)
    let f : Module.End K (Fin D.dim → K) := Matrix.toLin' A
    have hW : ∀ w ∈ Ws, f w ∈ Ws := fun w hw ↦ by
      have hAmem : A ∈ lieImage D K :=
        ⟨r ⊗ₜ[ℚ] t.chevalleySystem ht γ, by
          change lieRepMatrix D K (r ⊗ₜ[ℚ] t.chevalleySystem ht γ) = A
          rw [lieRepMatrix_tmul, ← lieRepMatrix_one_tmul]⟩
      exact W.lie_mem (x := ⟨f, ⟨A, hAmem, rfl⟩⟩) hw
    let fW : Module.End K Ws := f.restrict hW
    obtain ⟨k, hk⟩ := (isNilpotent_lieRepMatrix_chevalleySystem D K γ).smul r
    have hfk : f ^ k = 0 := by
      change (Matrix.toLinAlgEquiv' A) ^ k = 0; rw [← map_pow, hk, map_zero]
    have hfWk : fW ^ k = 0 := by
      apply LinearMap.ext; rintro ⟨w, hw⟩; apply Subtype.ext
      have hpow (m : ℕ) : ((fW ^ m) ⟨w, hw⟩ : Fin D.dim → K) = (f ^ m) w := by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
          exact congrArg f ih
      rw [hpow k, hfk]; rfl
    have heq : act (D.rootSubgroupPoints γ K u) =
        ∑ m ∈ Finset.range k, ((m.factorial : K)⁻¹) • fW ^ m := by
      apply LinearMap.ext; rintro ⟨w, hw⟩; apply Subtype.ext
      change ((D.rootSubgroupPoints γ K (Multiplicative.ofAdd r) :
          Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) *ᵥ w =
        ((∑ m ∈ Finset.range k, ((m.factorial : K)⁻¹) • fW ^ m) ⟨w, hw⟩ : Fin D.dim → K)
      rw [coe_rootSubgroupPoints_eq_exp, IsNilpotent.exp_eq_sum hk, LinearMap.sum_apply,
        Submodule.coe_sum, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [LinearMap.smul_apply, SetLike.val_smul, Matrix.smul_mulVec]
      have hsmul : (((m.factorial : ℚ)⁻¹ : ℚ) • ((A ^ m) *ᵥ w)) =
          ((m.factorial : K)⁻¹) • ((A ^ m) *ᵥ w) := by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, Rat.smul_def]; push_cast; rfl
      rw [hsmul]; congr 1
      have hpow (n : ℕ) : ((fW ^ n) ⟨w, hw⟩ : Fin D.dim → K) = (A ^ n) *ᵥ w := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', pow_succ', mul_apply_eq_comp, ← Matrix.mulVec_mulVec]
          exact congrArg (A *ᵥ ·) ih
      exact (hpow m).symm
    rw [heq]
    exact linearMap_det_expSum_eq_one_of_pow_eq_zero hfWk
  rintro _ ⟨_, ⟨i, rfl⟩, ⟨u, rfl⟩ | ⟨u, rfl⟩⟩
  · exact hgen (t.simpleIndex ht i) u
  · exact hgen (t.negSimpleIndex ht i) u

/-- Conjugation by any element of `D.points K` preserves `lieImage D K`. -/
theorem conj_mem_lieImage (g : D.points K) {M : Matrix (Fin D.dim) (Fin D.dim) K}
    (hM : M ∈ lieImage D K) :
    ((g : Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) * M *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) ∈
      lieImage D K := by
  let S : Subgroup (D.points K) :=
    { carrier := {x |
        (∀ N ∈ lieImage D K,
          ((x : Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) *
            N * ((x⁻¹ : Matrix.GeneralLinearGroup (Fin D.dim) K) :
              Matrix (Fin D.dim) (Fin D.dim) K) ∈ lieImage D K) ∧
        (∀ N ∈ lieImage D K,
          ((x⁻¹ : Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) *
            N * ((x : Matrix.GeneralLinearGroup (Fin D.dim) K) :
              Matrix (Fin D.dim) (Fin D.dim) K) ∈ lieImage D K)}
      one_mem' := ⟨fun N hN ↦ by simpa using hN, fun N hN ↦ by simpa using hN⟩
      mul_mem' := fun {a b} ha hb ↦
        ⟨fun N hN ↦ by simpa [mul_inv_rev, Matrix.mul_assoc] using ha.1 _ (hb.1 N hN),
         fun N hN ↦ by simpa [mul_inv_rev, Matrix.mul_assoc] using hb.2 _ (ha.2 N hN)⟩
      inv_mem' := fun {a} ha ↦ ⟨ha.2, by simpa using ha.1⟩ }
  have hstep (γ : Fin t.numRoots) (r : K) {N : Matrix (Fin D.dim) (Fin D.dim) K}
      (hN : N ∈ lieImage D K) :
      ((D.rootSubgroupPoints γ K (Multiplicative.ofAdd r) :
          Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) * N *
        (((D.rootSubgroupPoints γ K (Multiplicative.ofAdd r))⁻¹ :
          Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) ∈
        lieImage D K := by
    let A := r • lieRepMatrix D K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ)
    have hAnil : IsNilpotent A := (isNilpotent_lieRepMatrix_chevalleySystem D K γ).smul r
    have hinv : ((D.rootSubgroupPoints γ K (Multiplicative.ofAdd r))⁻¹ : D.points K) =
        D.rootSubgroupPoints γ K (Multiplicative.ofAdd (-r)) := by rw [← map_inv]; rfl
    have hinv_mat :
        (((D.rootSubgroupPoints γ K (Multiplicative.ofAdd r))⁻¹ :
          Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) =
        IsNilpotent.exp (-A) := by
      change ((↑((D.rootSubgroupPoints γ K (Multiplicative.ofAdd r))⁻¹ : D.points K) :
        Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) = _
      rw [hinv, coe_rootSubgroupPoints_eq_exp, neg_smul]
    rw [coe_rootSubgroupPoints_eq_exp, hinv_mat,
      ← TauCeti.expAd_apply_eq_exp_mul_exp_neg (K := K) hAnil]
    obtain ⟨k, hk⟩ :=
      (LieAlgebra.ad_nilpotent_of_nilpotent (R := K) hAnil).exists_pow_apply_eq_zero N
    rw [TauCeti.expAd_apply_eq_sum (K := K) _ hk]
    refine Submodule.sum_mem (lieImage D K).toSubmodule fun m hm ↦ ?_
    rw [← algebraMap_smul K ((m.factorial : ℚ)⁻¹)]
    refine (lieImage D K).smul_mem _ ?_
    have hAmem : A ∈ lieImage D K :=
      ⟨r ⊗ₜ[ℚ] t.chevalleySystem ht γ, by
        change lieRepMatrix D K (r ⊗ₜ[ℚ] t.chevalleySystem ht γ) = A
        rw [lieRepMatrix_tmul, ← lieRepMatrix_one_tmul]⟩
    clear hm hk
    induction m with
    | zero => simpa using hN
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
      exact (lieImage D K).lie_mem hAmem ih
  have hgen (γ : Fin t.numRoots) (u : Multiplicative K) : D.rootSubgroupPoints γ K u ∈ S := by
    refine ⟨fun N hN ↦ hstep γ (Multiplicative.toAdd u) hN, fun N hN ↦ ?_⟩
    have hinv : (D.rootSubgroupPoints γ K u)⁻¹ =
        D.rootSubgroupPoints γ K (Multiplicative.ofAdd (-Multiplicative.toAdd u)) := by
      rw [← map_inv]; rfl
    have h := hstep γ (-Multiplicative.toAdd u) hN
    have hinv_eq : ((D.rootSubgroupPoints γ K (Multiplicative.ofAdd (-Multiplicative.toAdd u)) :
          Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) =
        (((D.rootSubgroupPoints γ K u)⁻¹ : Matrix.GeneralLinearGroup (Fin D.dim) K) :
          Matrix (Fin D.dim) (Fin D.dim) K) := by rw [← hinv]; rfl
    have hinv2_eq :
        ((((D.rootSubgroupPoints γ K (Multiplicative.ofAdd (-Multiplicative.toAdd u)))⁻¹ :
          Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)) =
        ((D.rootSubgroupPoints γ K u : Matrix.GeneralLinearGroup (Fin D.dim) K) :
          Matrix (Fin D.dim) (Fin D.dim) K) := by
      have h2 : (D.rootSubgroupPoints γ K (Multiplicative.ofAdd (-Multiplicative.toAdd u)))⁻¹ =
          D.rootSubgroupPoints γ K u := by rw [← hinv, inv_inv]
      change ((↑((D.rootSubgroupPoints γ K
          (Multiplicative.ofAdd (-Multiplicative.toAdd u)))⁻¹ : D.points K) :
        Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) = _
      rw [h2]
    rwa [hinv_eq, hinv2_eq] at h
  have hS : (⊤ : Subgroup (D.points K)) ≤ S := by
    rw [D.points_eq_closure_simpleRootSubgroup K, Subgroup.closure_le]
    rintro _ ⟨_, ⟨i, rfl⟩, ⟨u, rfl⟩ | ⟨u, rfl⟩⟩
    · exact hgen (t.simpleIndex ht i) u
    · exact hgen (t.negSimpleIndex ht i) u
  exact (hS (Subgroup.mem_top g)).1 M hM

/-- The corestricted standard `D.chevalleyHopfAlgebra K`-comodule structure on `Fin D.dim → K`. -/
private noncomputable abbrev chevalleyStdComodule :
    Comodule K (D.chevalleyHopfAlgebra K) (Fin D.dim → K) :=
  GeneralLinear.corestrictStandardComodule K D.dim
    (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra K D.dim)
      (D.chevalleyHopfIdeal K)).hom

/-- Every `lieImageEnd D K`-submodule of `Fin D.dim → K` has trivial stabilizer Hopf ideal in
`D.chevalleyHopfAlgebra K`. -/
private theorem lieSubmodule_stabilizerHopfIdeal_eq_bot
    (W : LieSubmodule K (lieImageEnd D K) (Fin D.dim → K)) :
    let _ : Comodule K (D.chevalleyHopfAlgebra K) (Fin D.dim → K) := chevalleyStdComodule D K
    W.toSubmodule.stabilizerHopfIdeal (D.chevalleyHopfAlgebra K) = ⊥ := by
  let _ : Comodule K (D.chevalleyHopfAlgebra K) (Fin D.dim → K) := chevalleyStdComodule D K
  dsimp only
  refine le_antisymm ?_ bot_le
  rw [← HopfIdeal.vanishingIdeal_top (k := K) (H := D.chevalleyHopfAlgebra K)]
  refine (HopfIdeal.le_vanishingIdeal_iff ⊤ _).mpr fun q _ ↦ ?_
  rw [Submodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff]
  have hact (v : Fin D.dim → K) :
      Comodule.basePointsRepresentation (H := D.chevalleyHopfAlgebra K) (Fin D.dim → K) q v =
        ((D.chevalleyPointsMulEquiv K q : Matrix.GeneralLinearGroup (Fin D.dim) K) :
          Matrix (Fin D.dim) (Fin D.dim) K) *ᵥ v := by
    let _ : Comodule K (GeneralLinear.coordinateHopfAlgebra K D.dim) (Fin D.dim → K) :=
      GeneralLinear.standardComodule K D.dim
    rw [Comodule.basePointsRepresentation_corestrict _ q,
      GeneralLinear.basePointsRepresentation_eq_mulVec]
    have hcoe := D.coe_chevalleyPointsMulEquiv K q
    change _ = ((D.chevalleyPointsMulEquiv K q : D.points K).val :
      Matrix (Fin D.dim) (Fin D.dim) K) *ᵥ v
    rw [hcoe, GeneralLinear.pointsMulEquiv_apply]; rfl
  apply le_antisymm
  · rintro _ ⟨w, hw, rfl⟩
    rw [hact]
    exact mulVec_mem_of_lieSubmodule D K W (D.chevalleyPointsMulEquiv K q) hw
  · intro w hw
    refine ⟨((D.chevalleyPointsMulEquiv K q)⁻¹.val : Matrix (Fin D.dim) (Fin D.dim) K) *ᵥ w,
      mulVec_mem_of_lieSubmodule D K W (D.chevalleyPointsMulEquiv K q)⁻¹ hw, ?_⟩
    rw [hact, Matrix.mulVec_mulVec]; simp

omit [IsAlgClosed K] [CharZero K] in
/-- The differential of a tangent derivation `dQ` of `D.chevalleyHopfAlgebra K` on the corestricted
standard comodule equals left multiplication by its tangent matrix. -/
private theorem differential_corestrictStandardComodule_eq_toLin'
    (dQ : Derivation K (D.chevalleyHopfAlgebra K)
      (Bialgebra.CounitAlgebra K (D.chevalleyHopfAlgebra K) K)) :
    let _ : Comodule K (D.chevalleyHopfAlgebra K) (Fin D.dim → K) := chevalleyStdComodule D K
    Comodule.differential (R := K) (H := D.chevalleyHopfAlgebra K) (M := Fin D.dim → K) dQ =
      Matrix.toLin' (GeneralLinear.tangentMatrix D.dim
        (HopfIdeal.quotientLieHom (D.chevalleyHopfIdeal K) dQ)) := by
  let _ : Comodule K (D.chevalleyHopfAlgebra K) (Fin D.dim → K) := chevalleyStdComodule D K
  dsimp only
  have h1 : Comodule.differential (R := K) (H := D.chevalleyHopfAlgebra K)
        (M := Fin D.dim → K) dQ =
      (let _ : Comodule K (GeneralLinear.coordinateHopfAlgebra K D.dim) (Fin D.dim → K) :=
        GeneralLinear.standardComodule K D.dim
       Comodule.differential (R := K) (H := GeneralLinear.coordinateHopfAlgebra K D.dim)
         (M := Fin D.dim → K) (HopfIdeal.quotientLieHom (D.chevalleyHopfIdeal K) dQ)) := by
    let _ : Comodule K (GeneralLinear.coordinateHopfAlgebra K D.dim) (Fin D.dim → K) :=
      GeneralLinear.standardComodule K D.dim
    apply LinearMap.ext; intro v
    rw [HopfIdeal.quotientLieHom_apply]
    exact Comodule.differential_corestrict (Fin D.dim → K)
      (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra K D.dim)
        (D.chevalleyHopfIdeal K)).hom dQ v
  rw [h1]
  let _ : Comodule K (GeneralLinear.coordinateHopfAlgebra K D.dim) (Fin D.dim → K) :=
    GeneralLinear.standardComodule K D.dim
  have h2 := Derivation.tangentMatrix_comp_coordinateBialgHom
    (HopfIdeal.quotientLieHom (D.chevalleyHopfIdeal K) dQ) (Pi.basisFun K (Fin D.dim))
  rw [GeneralLinear.coordinateBialgHom_basisFun, derivationComp_id] at h2
  apply (LinearMap.toMatrix (Pi.basisFun K (Fin D.dim)) (Pi.basisFun K (Fin D.dim))).injective
  rw [← h2]
  exact (Matrix.toMatrix'_mulVecLin _).symm

/-- The tangent matrix of any derivation of `D.chevalleyHopfAlgebra K` acts with trace zero on
every invariant `lieImageEnd D K`-submodule. -/
private theorem trace_restrict_tangentMatrix_eq_zero
    (dQ : Derivation K (D.chevalleyHopfAlgebra K)
      (Bialgebra.CounitAlgebra K (D.chevalleyHopfAlgebra K) K))
    (W : LieSubmodule K (lieImageEnd D K) (Fin D.dim → K))
    (hinv : ∀ w ∈ W, Matrix.toLin' (GeneralLinear.tangentMatrix D.dim
      (HopfIdeal.quotientLieHom (D.chevalleyHopfIdeal K) dQ)) w ∈ W) :
    LinearMap.trace K W.toSubmodule
      ((Matrix.toLin' (GeneralLinear.tangentMatrix D.dim
        (HopfIdeal.quotientLieHom (D.chevalleyHopfIdeal K) dQ))).restrict (p := W.toSubmodule)
        hinv) = 0 := by
  let _ : Comodule K (D.chevalleyHopfAlgebra K) (Fin D.dim → K) := chevalleyStdComodule D K
  let Wsub : Subcomodule K (D.chevalleyHopfAlgebra K) (Fin D.dim → K) :=
    ⟨W.toSubmodule,
      (W.toSubmodule.stabilizerHopfIdeal_eq_bot_iff (H := D.chevalleyHopfAlgebra K)).mp
        (lieSubmodule_stabilizerHopfIdeal_eq_bot D K W)⟩
  let m := Module.finrank K Wsub
  let bW : Module.Basis (Fin m) K Wsub := Module.finBasis K Wsub
  let φW : GeneralLinear.coordinateHopfAlgebra K m →ₐc[K] D.chevalleyHopfAlgebra K :=
    Comodule.coordinateBialgHom (H := D.chevalleyHopfAlgebra K) bW
  have hdet_one : φW (GeneralLinear.determinantGroupLike K m :
      GeneralLinear.coordinateHopfAlgebra K m) = 1 := by
    apply TauCeti.eq_of_forall_algHom_apply_eq (k := K) (K := K)
    intro q
    rw [map_one]
    let qC : WithConv (D.chevalleyHopfAlgebra K →ₐ[K] K) := toConv q
    have hpt : q (φW (GeneralLinear.determinantGroupLike K m :
          GeneralLinear.coordinateHopfAlgebra K m)) =
        (GeneralLinear.pointsMulEquiv m (toConv (q.comp φW.toAlgHom)) :
          Matrix (Fin m) (Fin m) K).det := by
      simpa [GeneralLinear.pointsMulEquiv_apply] using
        GeneralLinear.point_apply_determinantGroupLike K m (toConv (q.comp φW.toAlgHom))
    rw [hpt, AlgHom.pointsMulEquiv_comp_coordinateBialgHom]
    have hmat : (Comodule.coefficientMatrix (C := D.chevalleyHopfAlgebra K) bW).map q =
        LinearMap.toMatrix bW bW
          (Comodule.basePointsRepresentation (H := D.chevalleyHopfAlgebra K) Wsub qC) := by
      ext r s
      rw [Matrix.map_apply, Comodule.coefficientMatrix_apply, LinearMap.toMatrix_apply]
      exact Comodule.apply_matrixCoefficient qC (bW.coord r) (bW s)
    rw [hmat, LinearMap.det_toMatrix]
    have hres : Comodule.basePointsRepresentation (H := D.chevalleyHopfAlgebra K) Wsub qC =
        (Matrix.toLin' ((D.chevalleyPointsMulEquiv K qC :
          Matrix.GeneralLinearGroup (Fin D.dim) K) :
            Matrix (Fin D.dim) (Fin D.dim) K)).restrict (p := W.toSubmodule)
          (fun w hw ↦
            mulVec_mem_of_lieSubmodule D K W (D.chevalleyPointsMulEquiv K qC) hw) := by
      let _ : Comodule K (GeneralLinear.coordinateHopfAlgebra K D.dim) (Fin D.dim → K) :=
        GeneralLinear.standardComodule K D.dim
      apply LinearMap.ext; rintro ⟨w, hw⟩; apply Subtype.ext
      rw [Subcomodule.coe_basePointsRepresentation Wsub qC ⟨w, hw⟩,
        Comodule.basePointsRepresentation_corestrict _ qC,
        GeneralLinear.basePointsRepresentation_eq_mulVec]
      change _ = ((D.chevalleyPointsMulEquiv K qC : D.points K).val :
        Matrix (Fin D.dim) (Fin D.dim) K) *ᵥ w
      rw [D.coe_chevalleyPointsMulEquiv K qC, GeneralLinear.pointsMulEquiv_apply]; rfl
    rw [hres]
    exact det_restrict_mulVec_eq_one D K W (D.chevalleyPointsMulEquiv K qC)
  have htr_zero : Matrix.trace (GeneralLinear.tangentMatrix m (derivationComp φW dQ)) = 0 := by
    have htr := GeneralLinear.trace_tangentMatrix (R := K) (B := K) m (derivationComp φW dQ)
    have h := congrArg dQ hdet_one
    rw [Derivation.map_one_eq_zero] at h
    have hder : (derivationComp φW dQ)
        (GeneralLinear.determinantGroupLike K m : GeneralLinear.coordinateHopfAlgebra K m) = 0 := by
      apply (Bialgebra.CounitAlgebra.algEquivSelf K _ K).injective
      rw [algEquivSelf_derivationComp_apply]
      change (Bialgebra.CounitAlgebra.algEquivSelf K _ K)
        (dQ (φW (GeneralLinear.determinantGroupLike K m :
          GeneralLinear.coordinateHopfAlgebra K m))) = _
      rw [h, map_zero, map_zero]
    rw [htr, hder]; rfl
  rw [Derivation.tangentMatrix_comp_coordinateBialgHom dQ bW,
    ← LinearMap.trace_eq_matrix_trace K bW] at htr_zero
  have hdiffW : Comodule.differential (R := K) (H := D.chevalleyHopfAlgebra K) (M := Wsub) dQ =
      (Matrix.toLin' (GeneralLinear.tangentMatrix D.dim
        (HopfIdeal.quotientLieHom (D.chevalleyHopfIdeal K) dQ))).restrict (p := W.toSubmodule)
        hinv := by
    apply LinearMap.ext; rintro ⟨w, hw⟩; apply Subtype.ext
    have hsub := Comodule.Hom.map_differential (Subcomodule.subtype Wsub) dQ ⟨w, hw⟩
    simp only [Subcomodule.subtype_apply] at hsub
    rw [hsub, differential_corestrictStandardComodule_eq_toLin' D K dQ]; rfl
  rwa [hdiffW] at htr_zero

/-- The tangent matrix of any derivation of `D.chevalleyHopfAlgebra K` normalizes
`lieImageEnd D K`. -/
private theorem normalizes_lieImageEnd_of_derivation
    (dQ : Derivation K (D.chevalleyHopfAlgebra K)
      (Bialgebra.CounitAlgebra K (D.chevalleyHopfAlgebra K) K)) :
    ∀ z ∈ lieImageEnd D K,
      ⁅Matrix.toLin' (GeneralLinear.tangentMatrix D.dim
        (HopfIdeal.quotientLieHom (D.chevalleyHopfIdeal K) dQ)), z⁆ ∈ lieImageEnd D K := by
  let Q := D.chevalleyHopfAlgebra K
  let π := CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra K D.dim)
    (D.chevalleyHopfIdeal K)
  let Vadj := Module.Dual K (Bialgebra.CotangentSpace K
    (GeneralLinear.coordinateHopfAlgebra K D.dim))
  let _ : Comodule K (GeneralLinear.coordinateHopfAlgebra K D.dim) Vadj :=
    Derivation.adjointComodule (R := K) (H := GeneralLinear.coordinateHopfAlgebra K D.dim)
  let _ : Comodule K Q Vadj := Comodule.Corestrict π.hom.toCoalgHom
  let Lcot : Submodule K Vadj :=
    (lieImage D K).toSubmodule.comap GeneralLinear.cotangentDualMatrixEquiv.toLinearMap
  have hLcot_stab : Lcot.stabilizerHopfIdeal Q = ⊥ := by
    refine le_antisymm ?_ bot_le
    rw [← HopfIdeal.vanishingIdeal_top (k := K) (H := Q)]
    refine (HopfIdeal.le_vanishingIdeal_iff ⊤ _).mpr fun q _ ↦ ?_
    rw [Submodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff]
    have hact (v : Vadj) :
        GeneralLinear.cotangentDualMatrixEquiv
            (Comodule.basePointsRepresentation (H := Q) Vadj q v) =
          ((D.chevalleyPointsMulEquiv K q : Matrix.GeneralLinearGroup (Fin D.dim) K) :
            Matrix (Fin D.dim) (Fin D.dim) K) *
            GeneralLinear.cotangentDualMatrixEquiv v *
            (((D.chevalleyPointsMulEquiv K q)⁻¹ : Matrix.GeneralLinearGroup (Fin D.dim) K) :
              Matrix (Fin D.dim) (Fin D.dim) K) := by
      let g := BialgHom.mapDomain π.hom q
      have hg : GeneralLinear.pointsMulEquiv D.dim g =
          (D.chevalleyPointsMulEquiv K q : Matrix.GeneralLinearGroup (Fin D.dim) K) :=
        (D.coe_chevalleyPointsMulEquiv K q).symm
      have h1 := GeneralLinear.tangentMatrix_adjointComodule_endOfPoint
        (k := K) (A := K) (n := D.dim) g (1 ⊗ₜ[K] v)
      rw [GeneralLinear.tangentMatrix_tangentScalarExtensionEquiv_one_tmul, hg] at h1
      have h2 : Comodule.endOfPoint Vadj g.ofConv (1 ⊗ₜ[K] v) =
          (1 : K) ⊗ₜ[K] Comodule.basePointsRepresentation (H := Q) Vadj q v := by
        rw [Comodule.basePointsRepresentation_corestrict π.hom q, Comodule.endOfPoint_tmul,
          one_smul, Comodule.endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation]
      rw [h2, GeneralLinear.tangentMatrix_tangentScalarExtensionEquiv_one_tmul] at h1
      exact h1
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      change GeneralLinear.cotangentDualMatrixEquiv _ ∈ lieImage D K
      rw [hact]
      exact conj_mem_lieImage D K (D.chevalleyPointsMulEquiv K q) hv
    · intro v hv
      let g := D.chevalleyPointsMulEquiv K q
      let gM : Matrix (Fin D.dim) (Fin D.dim) K :=
        (g : Matrix.GeneralLinearGroup (Fin D.dim) K)
      let gInvM : Matrix (Fin D.dim) (Fin D.dim) K :=
        (g⁻¹ : Matrix.GeneralLinearGroup (Fin D.dim) K)
      let w : Vadj := GeneralLinear.cotangentDualMatrixEquiv.symm
        (gInvM * GeneralLinear.cotangentDualMatrixEquiv v * gM)
      refine ⟨w, ?_, ?_⟩
      · change GeneralLinear.cotangentDualMatrixEquiv w ∈ lieImage D K
        rw [LinearEquiv.apply_symm_apply]
        have h' := conj_mem_lieImage D K g⁻¹ hv
        rwa [Subgroup.coe_inv, inv_inv] at h'
      · apply GeneralLinear.cotangentDualMatrixEquiv.injective
        rw [hact, LinearEquiv.apply_symm_apply]
        have hmul : gM * gInvM = 1 := Units.mul_inv (g : Matrix.GeneralLinearGroup (Fin D.dim) K)
        change gM * (gInvM * GeneralLinear.cotangentDualMatrixEquiv v * gM) * gInvM = _
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hmul, Matrix.one_mul, Matrix.mul_assoc,
          hmul, Matrix.mul_one]
  have hmem : dQ ∈ (Lcot.stabilizerHopfIdeal Q).lieSubalgebra (B := K) := by
    rw [hLcot_stab, HopfIdeal.lieSubalgebra_bot]; trivial
  have hdiff := (Lcot.mem_lieSubalgebra_stabilizerHopfIdeal_iff dQ).mp hmem
  rintro _ ⟨M, hM, rfl⟩
  let v : Vadj := GeneralLinear.cotangentDualMatrixEquiv.symm M
  have hv : v ∈ Lcot := by
    change GeneralLinear.cotangentDualMatrixEquiv v ∈ lieImage D K
    simpa [v] using hM
  have hdv := hdiff v hv
  have hbr := TauCeti.differential_corestrict_adjointComodule (D.chevalleyHopfIdeal K) dQ v
  change Comodule.differential (R := K) (H := Q) dQ v ∈ Lcot at hdv
  rw [hbr] at hdv
  change GeneralLinear.cotangentDualMatrixEquiv _ ∈ lieImage D K at hdv
  rw [GeneralLinear.cotangentDualMatrixEquiv_lie] at hdv
  have hXeq : GeneralLinear.cotangentDualMatrixEquiv
      ((Derivation.cotangentDualLieEquiv (R := K)
        (H := GeneralLinear.coordinateHopfAlgebra K D.dim)).symm
        (HopfIdeal.quotientLieHom (D.chevalleyHopfIdeal K) dQ)) =
      GeneralLinear.tangentMatrix D.dim
        (HopfIdeal.quotientLieHom (D.chevalleyHopfIdeal K) dQ) := by
    rw [GeneralLinear.cotangentDualMatrixEquiv_apply,
      ← Derivation.cotangentDualLieEquiv_apply, LieEquiv.apply_symm_apply]
  rw [hXeq, LinearEquiv.apply_symm_apply] at hdv
  refine ⟨_, hdv, ?_⟩
  rw [← LieRing.of_associative_ring_bracket]
  exact (Matrix.toLinAlgEquiv' (R := K) (n := Fin D.dim)).toLieEquiv.map_lie _ _

/-- **The tangent Lie algebra of `G_{D, K}` is `lieImage D K`.** -/
theorem map_tangentLieEquivMatrix_chevalleyHopfIdeal :
    ((D.chevalleyHopfIdeal K).lieSubalgebra (B := K)).map
        (GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim).toLieHom =
      lieImage D K := by
  let L_G := ((D.chevalleyHopfIdeal K).lieSubalgebra (B := K)).map
    (GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim).toLieHom
  apply le_antisymm
  · rintro X ⟨d, hd, rfl⟩
    change GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim d ∈ lieImage D K
    rw [GeneralLinear.tangentLieEquivMatrix_apply]
    let dQ := (HopfIdeal.quotientLieEquiv (B := K) (D.chevalleyHopfIdeal K)).symm ⟨d, hd⟩
    have hdQ : HopfIdeal.quotientLieHom (D.chevalleyHopfIdeal K) dQ = d := by
      rw [← HopfIdeal.quotientLieEquiv_apply_coe, LieEquiv.apply_symm_apply]
    rw [← hdQ]
    let y : Module.End K (Fin D.dim → K) := Matrix.toLin'
      (GeneralLinear.tangentMatrix D.dim (HopfIdeal.quotientLieHom (D.chevalleyHopfIdeal K) dQ))
    suffices hy : y ∈ lieImageEnd D K by
      obtain ⟨M, hM, hMy⟩ := hy
      exact ((Matrix.toLinAlgEquiv' (R := K) (n := Fin D.dim)).toLieEquiv.injective hMy.symm) ▸ hM
    have hinv :
        ∀ W : LieSubmodule K (lieImageEnd D K) (Fin D.dim → K), ∀ w ∈ W, y w ∈ W := by
      intro W w hw
      let _ : Comodule K (D.chevalleyHopfAlgebra K) (Fin D.dim → K) := chevalleyStdComodule D K
      have hmem : dQ ∈ (W.toSubmodule.stabilizerHopfIdeal (D.chevalleyHopfAlgebra K)).lieSubalgebra
          (B := K) := by
        rw [lieSubmodule_stabilizerHopfIdeal_eq_bot D K W, HopfIdeal.lieSubalgebra_bot]; trivial
      have hd := (W.toSubmodule.mem_lieSubalgebra_stabilizerHopfIdeal_iff dQ).mp hmem w hw
      change Matrix.toLin' _ w ∈ W
      rwa [← differential_corestrictStandardComodule_eq_toLin' D K dQ]
    have htr : ∀ W : LieSubmodule K (lieImageEnd D K) (Fin D.dim → K),
        LinearMap.trace K W (y.restrict (hinv W)) = 0 := fun W ↦
      trace_restrict_tangentMatrix_eq_zero D K dQ W (hinv W)
    exact LieSubalgebra.mem_of_forall_lie_mem (lieImageEnd D K) y
      (normalizes_lieImageEnd_of_derivation D K dQ) hinv htr
  · -- Lower bound `lieImage D K ≤ L_G`: generated by the simple root differentials.
    have htop := lieSpan_one_tmul_eq_top K (t.lieSpan_lieBasis_e_union_f_eq_top ht)
    rw [lieImage, LieHom.range_eq_map, ← htop, LieSubalgebra.map_lieSpan,
      LieSubalgebra.lieSpan_le]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hgen (s : Fin t.rank ⊕ Fin t.rank) :
        lieRepMatrix D K (1 ⊗ₜ[ℚ] (t.lieBasis ht).rootGenerator s) ∈ L_G := by
      let f := kostantRootSubgroupGeneralLinearBaseChangeCoordinateMap
        (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation D.lattice
        D.representation_mem_lattice s (D.isNilpotent_representation_rootGenerator s) D.basis K
      let d1 : Derivation K (AdditiveGroup.coordinateHopfAlgebra K)
          (Bialgebra.CounitAlgebra K (AdditiveGroup.coordinateHopfAlgebra K) K) :=
        (AdditiveGroup.gaTangentLinearEquiv (R := K) (B := K)).symm 1
      let d : Derivation K (GeneralLinear.coordinateHopfAlgebra K D.dim)
          (Bialgebra.CounitAlgebra K (GeneralLinear.coordinateHopfAlgebra K D.dim) K) :=
        derivationComp (B := K) f.hom d1
      have hd_mem : d ∈ (D.chevalleyHopfIdeal K).lieSubalgebra (B := K) := by
        rw [HopfIdeal.mem_lieSubalgebra_iff]
        intro a ha
        have hker : (D.chevalleyHopfIdeal K).toIdeal ≤ RingHom.ker f.hom.toAlgHom.toRingHom :=
          D.chevalleyHopfIdeal_toIdeal_le_ker_rootSubgroup K s
        have hfa : f.hom a = 0 := hker ha
        apply (Bialgebra.CounitAlgebra.algEquivSelf K _ K).injective
        rw [algEquivSelf_derivationComp_apply]
        change (Bialgebra.CounitAlgebra.algEquivSelf K _ K) (d1 (f.hom a)) = _
        rw [hfa, map_zero, map_zero, map_zero]
      refine ⟨d, hd_mem, ?_⟩
      change GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim d = _
      rw [GeneralLinear.tangentLieEquivMatrix_apply]
      dsimp only [d]
      rw [tangentMatrix_derivationComp_kostantRootSubgroupGeneralLinearBaseChangeCoordinateMap,
        LinearEquiv.apply_symm_apply, one_smul, lieRepMatrix_rootGenerator]
    change lieRepMatrix D K (1 ⊗ₜ[ℚ] x) ∈ L_G
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simpa only [LieAlgebra.Basis.rootGenerator_inl] using hgen (.inl i)
    · simpa only [LieAlgebra.Basis.rootGenerator_inr] using hgen (.inr i)

end ChevalleyLieAlgebra

end TauCeti.PopovProof
